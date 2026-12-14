import OMAStatements.S_mo_337798

open scoped BigOperators
open Polynomial OMA.S_mo_337798

namespace OMA.P_mo_337798

/-! ### Section 1: Gaussian binomial coefficients and finite Grassmannians -/

lemma q0 (Q d : ℕ) : qBinom Q d 0 = 1 := by
  cases d <;> rfl

lemma q1 (Q : ℕ) : ∀ d k : ℕ, d < k → qBinom Q d k = 0
  | _, 0, h => absurd h (Nat.not_lt_zero _)
  | 0, k + 1, _ => rfl
  | d + 1, k + 1, h => by
    simp only [qBinom]
    rw [q1 Q d (k + 1) (by omega), q1 Q d k (by omega)]
    ring

lemma q2 (Q : ℕ) : ∀ d : ℕ, qBinom Q d d = 1
  | 0 => rfl
  | d + 1 => by
    simp only [qBinom]
    rw [q1 Q d (d + 1) (Nat.lt_succ_self d), q2 Q d]
    ring

lemma q3 (Q : ℕ) (k : ℕ) : qBinom Q 1 k = if k ≤ 1 then 1 else 0 := by
  match k with
  | 0 => simp [qBinom]
  | 1 => simp [qBinom]
  | k + 2 =>
    rw [q1 Q 1 (k + 2) (by omega)]
    simp

lemma q4 (Q d k : ℕ) :
    ∏ i ∈ Finset.range (k + 1), ((Q : ℤ) ^ (d + 1) - (Q : ℤ) ^ i) =
      ((Q : ℤ) ^ (d + 1) - 1) * (Q : ℤ) ^ k *
        ∏ i ∈ Finset.range k, ((Q : ℤ) ^ d - (Q : ℤ) ^ i) := by
  rw [Finset.prod_range_succ']
  simp only [pow_zero]
  have hfac : ∀ i ∈ Finset.range k,
      ((Q : ℤ) ^ (d + 1) - (Q : ℤ) ^ (i + 1)) = (Q : ℤ) * ((Q : ℤ) ^ d - (Q : ℤ) ^ i) := by
    intro i _
    rw [pow_succ', pow_succ', mul_sub]
  rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  ring

lemma q5 (Q : ℕ) : ∀ d k : ℕ,
    (qBinom Q d k : ℤ) * ∏ i ∈ Finset.range k, ((Q : ℤ) ^ k - (Q : ℤ) ^ i) =
      ∏ i ∈ Finset.range k, ((Q : ℤ) ^ d - (Q : ℤ) ^ i)
  | d, 0 => by simp [q0]
  | 0, k + 1 => by
    simp only [qBinom, Nat.cast_zero, zero_mul]
    symm
    refine Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.zero_lt_succ k)) ?_
    simp
  | d + 1, k + 1 => by
    simp only [qBinom, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
    rw [add_mul, mul_assoc, q5 Q d (k + 1)]
    rw [q4 Q k k]
    have h2 : (qBinom Q d k : ℤ) * (((Q : ℤ) ^ (k + 1) - 1) * (Q : ℤ) ^ k *
        ∏ i ∈ Finset.range k, ((Q : ℤ) ^ k - (Q : ℤ) ^ i)) =
        ((Q : ℤ) ^ (k + 1) - 1) * (Q : ℤ) ^ k *
        ∏ i ∈ Finset.range k, ((Q : ℤ) ^ d - (Q : ℤ) ^ i) := by
      have ih := q5 Q d k
      calc _ = ((Q : ℤ) ^ (k + 1) - 1) * (Q : ℤ) ^ k *
                ((qBinom Q d k : ℤ) * ∏ i ∈ Finset.range k, ((Q : ℤ) ^ k - (Q : ℤ) ^ i)) := by ring
        _ = _ := by rw [ih]
    rw [h2, Finset.prod_range_succ, q4 Q d k]
    ring

lemma q6 (Q d k : ℕ) (hQ : 1 ≤ Q) (hk : k ≤ d) :
    qBinom Q d k * ∏ i ∈ Finset.range k, (Q ^ k - Q ^ i) =
      ∏ i ∈ Finset.range k, (Q ^ d - Q ^ i) := by
  apply Int.ofNat.inj
  change ((qBinom Q d k * ∏ i ∈ Finset.range k, (Q ^ k - Q ^ i) : ℕ) : ℤ) =
    ((∏ i ∈ Finset.range k, (Q ^ d - Q ^ i) : ℕ) : ℤ)
  push_cast
  have h1 : ∀ i ∈ Finset.range k, ((Q ^ k - Q ^ i : ℕ) : ℤ) = (Q : ℤ) ^ k - (Q : ℤ) ^ i := by
    intro i hi
    have hik : i ≤ k := le_of_lt (Finset.mem_range.mp hi)
    rw [Nat.cast_sub (Nat.pow_le_pow_right hQ hik)]
    push_cast; rfl
  have h2 : ∀ i ∈ Finset.range k, ((Q ^ d - Q ^ i : ℕ) : ℤ) = (Q : ℤ) ^ d - (Q : ℤ) ^ i := by
    intro i hi
    have hid : i ≤ d := le_trans (le_of_lt (Finset.mem_range.mp hi)) hk
    rw [Nat.cast_sub (Nat.pow_le_pow_right hQ hid)]
    push_cast; rfl
  rw [Finset.prod_congr rfl h1, Finset.prod_congr rfl h2]
  exact q5 Q d k

lemma q7 {Q k : ℕ} (hQ : 1 < Q) :
    0 < ∏ i ∈ Finset.range k, (Q ^ k - Q ^ i) := by
  refine Finset.prod_pos fun i hi => ?_
  exact Nat.sub_pos_of_lt (Nat.pow_lt_pow_right hQ (Finset.mem_range.mp hi))

lemma q8 (Q d a b : ℕ) (hQ : 1 < Q) (hba : b ≤ a) (had : a ≤ d) :
    qBinom Q d a * qBinom Q a b = qBinom Q d b * qBinom Q (d - b) (a - b) := by
  apply Int.ofNat.inj
  change ((qBinom Q d a * qBinom Q a b : ℕ) : ℤ) =
    ((qBinom Q d b * qBinom Q (d - b) (a - b) : ℕ) : ℤ)
  have hpa : (∏ i ∈ Finset.range a, ((Q : ℤ) ^ a - (Q : ℤ) ^ i)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
    have hlt : (Q : ℤ) ^ i < (Q : ℤ) ^ a := by
      exact_mod_cast Nat.pow_lt_pow_right hQ (Finset.mem_range.mp hi)
    linarith
  have hpb : (∏ i ∈ Finset.range b, ((Q : ℤ) ^ b - (Q : ℤ) ^ i)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
    have hlt : (Q : ℤ) ^ i < (Q : ℤ) ^ b := by
      exact_mod_cast Nat.pow_lt_pow_right hQ (Finset.mem_range.mp hi)
    linarith
  have hsplit : ∀ m : ℕ, b ≤ m →
      ∏ i ∈ Finset.range a, ((Q : ℤ) ^ m - (Q : ℤ) ^ i) =
        (∏ i ∈ Finset.range b, ((Q : ℤ) ^ m - (Q : ℤ) ^ i)) *
        (Q : ℤ) ^ (b * (a - b)) *
        (∏ i ∈ Finset.range (a - b), ((Q : ℤ) ^ (m - b) - (Q : ℤ) ^ i)) := by
    intro m hbm
    have ha : b + (a - b) = a := Nat.add_sub_cancel' hba
    conv_lhs => rw [← ha]
    rw [Finset.prod_range_add]
    have hfac : ∀ i ∈ Finset.range (a - b),
        ((Q : ℤ) ^ m - (Q : ℤ) ^ (b + i)) =
          (Q : ℤ) ^ b * ((Q : ℤ) ^ (m - b) - (Q : ℤ) ^ i) := by
      intro i _
      rw [mul_sub, ← pow_add, ← pow_add, Nat.add_sub_cancel' hbm]
    rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
      ← pow_mul]
    ring
  have hLHS : ((qBinom Q d a * qBinom Q a b : ℕ) : ℤ) *
      (∏ i ∈ Finset.range a, ((Q : ℤ) ^ a - (Q : ℤ) ^ i)) *
      (∏ i ∈ Finset.range b, ((Q : ℤ) ^ b - (Q : ℤ) ^ i)) =
      (∏ i ∈ Finset.range a, ((Q : ℤ) ^ d - (Q : ℤ) ^ i)) *
      (∏ i ∈ Finset.range b, ((Q : ℤ) ^ a - (Q : ℤ) ^ i)) := by
    push_cast
    calc _ = ((qBinom Q d a : ℤ) * ∏ i ∈ Finset.range a, ((Q : ℤ) ^ a - (Q : ℤ) ^ i)) *
              ((qBinom Q a b : ℤ) * ∏ i ∈ Finset.range b, ((Q : ℤ) ^ b - (Q : ℤ) ^ i)) := by ring
      _ = _ := by rw [q5 Q d a, q5 Q a b]
  have hRHS : ((qBinom Q d b * qBinom Q (d - b) (a - b) : ℕ) : ℤ) *
      (∏ i ∈ Finset.range a, ((Q : ℤ) ^ a - (Q : ℤ) ^ i)) *
      (∏ i ∈ Finset.range b, ((Q : ℤ) ^ b - (Q : ℤ) ^ i)) =
      (∏ i ∈ Finset.range a, ((Q : ℤ) ^ d - (Q : ℤ) ^ i)) *
      (∏ i ∈ Finset.range b, ((Q : ℤ) ^ a - (Q : ℤ) ^ i)) := by
    push_cast
    rw [hsplit a hba, hsplit d (le_trans hba had)]
    calc _ = ((qBinom Q d b : ℤ) * ∏ i ∈ Finset.range b, ((Q : ℤ) ^ b - (Q : ℤ) ^ i)) *
              ((qBinom Q (d - b) (a - b) : ℤ) *
                ∏ i ∈ Finset.range (a - b), ((Q : ℤ) ^ (a - b) - (Q : ℤ) ^ i)) *
              ((Q : ℤ) ^ (b * (a - b)) * ∏ i ∈ Finset.range b, ((Q : ℤ) ^ a - (Q : ℤ) ^ i)) := by ring
      _ = (∏ i ∈ Finset.range b, ((Q : ℤ) ^ d - (Q : ℤ) ^ i)) *
          (∏ i ∈ Finset.range (a - b), ((Q : ℤ) ^ (d - b) - (Q : ℤ) ^ i)) *
          ((Q : ℤ) ^ (b * (a - b)) * ∏ i ∈ Finset.range b, ((Q : ℤ) ^ a - (Q : ℤ) ^ i)) := by
            rw [q5 Q d b, q5 Q (d - b) (a - b)]
      _ = _ := by ring
  have heq : ((qBinom Q d a * qBinom Q a b : ℕ) : ℤ) *
      ((∏ i ∈ Finset.range a, ((Q : ℤ) ^ a - (Q : ℤ) ^ i)) *
        (∏ i ∈ Finset.range b, ((Q : ℤ) ^ b - (Q : ℤ) ^ i))) =
      ((qBinom Q d b * qBinom Q (d - b) (a - b) : ℕ) : ℤ) *
      ((∏ i ∈ Finset.range a, ((Q : ℤ) ^ a - (Q : ℤ) ^ i)) *
        (∏ i ∈ Finset.range b, ((Q : ℤ) ^ b - (Q : ℤ) ^ i))) := by
    rw [← mul_assoc, hLHS, ← mul_assoc, hRHS]
  exact mul_right_cancel₀ (mul_ne_zero hpa hpb) heq

lemma q9 {K V : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [Finite V] (k : ℕ) :
    Nat.card { W : Submodule K V // Module.finrank K W = k } =
      qBinom (Fintype.card K) (Module.finrank K V) k := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  set Q := Fintype.card K
  set d := Module.finrank K V
  have hQ : 1 < Q := Fintype.one_lt_card
  by_cases hk : k ≤ d
  · have hprod_pos : 0 < ∏ i ∈ Finset.range k, (Q ^ k - Q ^ i) := q7 hQ
    apply Nat.eq_of_mul_eq_mul_right hprod_pos
    rw [q6 Q d k (le_of_lt hQ) hk]
    let f : { s : Fin k → V // LinearIndependent K s } →
        { W : Submodule K V // Module.finrank K W = k } :=
      fun s => ⟨Submodule.span K (Set.range s.1), by
        rw [finrank_span_eq_card s.2, Fintype.card_fin]⟩
    have htotal : Nat.card { s : Fin k → V // LinearIndependent K s } =
        ∏ i ∈ Finset.range k, (Q ^ d - Q ^ i) := by
      rw [card_linearIndependent hk]
      exact Fin.prod_univ_eq_prod_range (fun i => Q ^ d - Q ^ i) k
    rw [← htotal]
    let _ : Fintype { W : Submodule K V // Module.finrank K W = k } := Fintype.ofFinite _
    let _ : Fintype { s : Fin k → V // LinearIndependent K s } := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    have hfib : ∀ W : { W : Submodule K V // Module.finrank K W = k },
        Fintype.card { s : { s : Fin k → V // LinearIndependent K s } // f s = W } =
          ∏ i ∈ Finset.range k, (Q ^ k - Q ^ i) := by
      intro W
      have e : { s : { s : Fin k → V // LinearIndependent K s } // f s = W } ≃
          { s : Fin k → W.1 // LinearIndependent K s } :=
        { toFun := fun ⟨⟨s, hs⟩, hfs⟩ =>
            ⟨fun i => ⟨s i, by
              have hmem : s i ∈ Submodule.span K (Set.range s) :=
                Submodule.subset_span ⟨i, rfl⟩
              have hEq : Submodule.span K (Set.range s) = W.1 := congrArg Subtype.val hfs
              rwa [← hEq]⟩,
             by
              exact LinearIndependent.of_comp W.1.subtype hs⟩
          invFun := fun ⟨s, hs⟩ =>
            ⟨⟨W.1.subtype ∘ s, hs.map' W.1.subtype W.1.ker_subtype⟩, by
              apply Subtype.ext
              dsimp only [f]
              have hle : Submodule.span K (Set.range (W.1.subtype ∘ s)) ≤ W.1 := by
                rw [Submodule.span_le]
                rintro _ ⟨i, rfl⟩
                exact (s i).2
              apply Submodule.eq_of_le_of_finrank_eq hle
              rw [finrank_span_eq_card (hs.map' W.1.subtype W.1.ker_subtype),
                Fintype.card_fin, W.2]⟩
          left_inv := fun ⟨⟨s, hs⟩, hfs⟩ => by ext i; rfl
          right_inv := fun ⟨s, hs⟩ => by ext i; rfl }
      rw [Fintype.card_congr e, ← Nat.card_eq_fintype_card]
      have hcard := card_linearIndependent (K := K) (V := W.1) (k := k) (le_of_eq W.2.symm)
      rw [W.2] at hcard
      rw [hcard]
      exact Fin.prod_univ_eq_prod_range (fun i => Q ^ k - Q ^ i) k
    have hsum := Fintype.card_congr (Equiv.sigmaFiberEquiv f)
    rw [← hsum, Fintype.card_sigma]
    simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  · have hlt : d < k := Nat.lt_of_not_ge hk
    rw [q1 Q d k hlt]
    have _ : IsEmpty { W : Submodule K V // Module.finrank K W = k } := ⟨fun W => by
      have hle : Module.finrank K W.1 ≤ d := Submodule.finrank_le W.1
      omega⟩
    simp

lemma q10 {K V : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [Finite V] (A : Submodule K V) (b : ℕ) :
    Nat.card { B : Submodule K V // B ≤ A ∧ Module.finrank K B = b } =
      qBinom (Fintype.card K) (Module.finrank K A) b := by
  have e : { B : Submodule K V // B ≤ A ∧ Module.finrank K B = b } ≃
      { U : Submodule K A // Module.finrank K U = b } :=
    { toFun := fun B =>
        ⟨B.1.comap A.subtype, by
          have eB : B.1.comap A.subtype ≃ₗ[K] B.1 :=
            { toFun := fun x => ⟨x.1.1, x.2⟩
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl
              invFun := fun y => ⟨⟨y.1, B.2.1 y.2⟩, y.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          rw [eB.finrank_eq, B.2.2]⟩
      invFun := fun U =>
        ⟨U.1.map A.subtype, by
          refine ⟨Submodule.map_subtype_le A U.1, ?_⟩
          rw [Submodule.finrank_map_subtype_eq, U.2]⟩
      left_inv := fun B => by
        apply Subtype.ext
        dsimp only
        rw [Submodule.map_comap_subtype, inf_eq_right.mpr B.2.1]
      right_inv := fun U => by
        apply Subtype.ext
        exact Submodule.comap_map_eq_self (by simp) }
  rw [Nat.card_congr e, q9]

/-! ### Section 2: Submodules of `(F[X] / (f^a))^d` and Birkhoff's generating polynomial -/

section ChainRing

variable {F : Type*} [Field F]

/-- Quotient ring `F[X] / (f ^ a)` as an `F[X]`-module and `F`-algebra. -/
abbrev q11 (f : F[X]) (a : ℕ) : Type _ :=
  F[X] ⧸ Ideal.span ({f ^ a} : Set F[X])

/-- Free module `(F[X] / (f ^ a))^d` of rank `d` over `F[X] / (f ^ a)`. -/
abbrev q12 (f : F[X]) (d a : ℕ) : Type _ :=
  Fin d → q11 f a

/-- Coordinatewise projection `(F[X] / (f^(a+1)))^d →ₗ[F[X]] (F[X] / (f^a))^d`. -/
noncomputable def q13 (f : F[X]) (d a : ℕ) :
    q12 f d (a + 1) →ₗ[F[X]] q12 f d a where
  toFun x i :=
    Ideal.Quotient.factor
      (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow f (Nat.le_succ a))) (x i)
  map_add' x y := by ext i; exact map_add _ (x i) (y i)
  map_smul' r x := by
    ext i
    dsimp only [Pi.smul_apply, RingHom.id_apply]
    have : r • x i = Ideal.Quotient.mk _ r * x i := rfl
    rw [this, map_mul]
    rfl

lemma q14 (f : F[X]) (d a : ℕ) : Function.Surjective (q13 f d a) := by
  intro y
  have h : ∀ i, ∃ z : q11 f (a + 1),
      Ideal.Quotient.factor
        (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow f (Nat.le_succ a))) z = y i :=
    fun i => Ideal.Quotient.factor_surjective _ (y i)
  choose z hz using h
  exact ⟨z, funext hz⟩

/-- Inclusion of `F[X] / (f)` into `F[X] / (f^(a+1))` via multiplication by `f ^ a`. -/
noncomputable def q15 (f : F[X]) (a : ℕ) :
    q11 f 1 →ₗ[F[X]] q11 f (a + 1) :=
  Submodule.liftQ (Ideal.span ({f ^ 1} : Set F[X]))
    ({ toFun := fun g => Ideal.Quotient.mk (Ideal.span ({f ^ (a + 1)} : Set F[X])) (f ^ a * g)
       map_add' := fun g₁ g₂ => by rw [mul_add, map_add]
       map_smul' := fun r g => by
         change Ideal.Quotient.mk _ (f ^ a * (r * g)) =
           Ideal.Quotient.mk _ r * Ideal.Quotient.mk _ (f ^ a * g)
         rw [← map_mul]; congr 1; ring } : F[X] →ₗ[F[X]] q11 f (a + 1))
    (by
      intro g hg
      rw [LinearMap.mem_ker]
      rw [pow_one, Ideal.mem_span_singleton] at hg
      obtain ⟨h, rfl⟩ := hg
      change Ideal.Quotient.mk (Ideal.span ({f ^ (a + 1)} : Set F[X])) (f ^ a * (f * h)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact ⟨h, by rw [pow_succ]; ring⟩)

noncomputable def q16 (f : F[X]) (d a : ℕ) :
    q12 f d 1 →ₗ[F[X]] q12 f d (a + 1) where
  toFun v i := q15 f a (v i)
  map_add' u v := by ext i; exact map_add _ (u i) (v i)
  map_smul' r v := by ext i; exact map_smul _ r (v i)

lemma q17 (f : F[X]) (a : ℕ) (g : F[X]) :
    q15 f a (Ideal.Quotient.mk _ g) = Ideal.Quotient.mk _ (f ^ a * g) := rfl

lemma q18 (f : F[X]) (d a : ℕ) (v : q12 f d 1) (i : Fin d) :
    q16 f d a v i = q15 f a (v i) := rfl

lemma q19 (f : F[X]) (x : q11 f 1) :
    q15 f 0 x = x := by
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [q17, pow_zero, one_mul]

lemma q20 (f : F[X]) (d : ℕ) :
    q16 f d 0 = LinearMap.id :=
  LinearMap.ext fun v => funext fun i => q19 f (v i)

lemma q21 {f : F[X]} (hf : f ≠ 0) (a : ℕ) :
    Function.Injective (q15 f a) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [q17, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hx
  obtain ⟨h, hh⟩ := hx
  rw [Ideal.Quotient.eq_zero_iff_mem, pow_one, Ideal.mem_span_singleton]
  refine ⟨h, ?_⟩
  have hpow : f ^ a ≠ 0 := pow_ne_zero a hf
  apply mul_left_cancel₀ hpow
  rw [hh, pow_succ]
  ring

lemma q22 {f : F[X]} (hf : f ≠ 0) (d a : ℕ) :
    Function.Injective (q16 f d a) := by
  intro u v huv
  ext i
  exact q21 hf a (congrFun huv i)

lemma q23 (f : F[X]) (d a : ℕ) :
    LinearMap.range (q16 f d a) = LinearMap.ker (q13 f d a) := by
  ext x
  simp only [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨v, rfl⟩
    ext i
    obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (v i)
    dsimp only [q13, q16, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← hg, q17]
    change Ideal.Quotient.mk (Ideal.span ({f ^ a} : Set F[X])) (f ^ a * g) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨g, rfl⟩
  · intro hx
    have hcoord : ∀ i, ∃ g : F[X], x i = Ideal.Quotient.mk _ (f ^ a * g) := by
      intro i
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (x i)
      have hxi : Ideal.Quotient.mk (Ideal.span ({f ^ a} : Set F[X])) r = 0 := by
        have := congrFun hx i
        dsimp only [q13, LinearMap.coe_mk, AddHom.coe_mk] at this
        rw [← hr] at this
        exact this
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hxi
      obtain ⟨g, rfl⟩ := hxi
      exact ⟨g, hr.symm⟩
    choose g hg using hcoord
    refine ⟨fun i => Ideal.Quotient.mk _ (g i), ?_⟩
    ext i
    rw [hg i, q18, q17]

lemma q24 {f : F[X]} (hf : f ≠ 0) (d a : ℕ)
    (x : q12 f d (a + 1)) :
    f • x = 0 ↔ x ∈ LinearMap.range (q16 f d a) := by
  rw [q23, LinearMap.mem_ker]
  constructor
  · intro hfx
    ext i
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (x i)
    have hi := congrFun hfx i
    rw [Pi.smul_apply, ← hr] at hi
    change Ideal.Quotient.mk (Ideal.span ({f ^ (a + 1)} : Set F[X])) (f * r) = 0 at hi
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hi
    obtain ⟨h, hh⟩ := hi
    dsimp only [q13, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← hr]
    change Ideal.Quotient.mk (Ideal.span ({f ^ a} : Set F[X])) r = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    refine ⟨h, ?_⟩
    apply mul_left_cancel₀ hf
    rw [hh, pow_succ']
    ring
  · intro hx
    ext i
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (x i)
    have hi := congrFun hx i
    dsimp only [q13, LinearMap.coe_mk, AddHom.coe_mk] at hi
    rw [← hr] at hi
    change Ideal.Quotient.mk (Ideal.span ({f ^ a} : Set F[X])) r = 0 at hi
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hi
    obtain ⟨h, rfl⟩ := hi
    rw [Pi.smul_apply, ← hr]
    change Ideal.Quotient.mk (Ideal.span ({f ^ (a + 1)} : Set F[X])) (f * (f ^ a * h)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨h, by rw [pow_succ']; ring⟩

lemma q25 (f : F[X]) (d a : ℕ)
    (y : q12 f d (a + 1 + 1)) (v : q12 f d 1)
    (hy : q13 f d (a + 1) y = q16 f d a v) :
    f • y = q16 f d (a + 1) v := by
  ext i
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (y i)
  obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (v i)
  have hi := congrFun hy i
  dsimp only [q13, q16, LinearMap.coe_mk, AddHom.coe_mk] at hi
  rw [← hr, ← hg, q17] at hi
  change Ideal.Quotient.mk (Ideal.span ({f ^ (a + 1)} : Set F[X])) r =
    Ideal.Quotient.mk (Ideal.span ({f ^ (a + 1)} : Set F[X])) (f ^ a * g) at hi
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at hi
  obtain ⟨h, hh⟩ := hi
  rw [Pi.smul_apply, ← hr, q18, ← hg, q17]
  change Ideal.Quotient.mk (Ideal.span ({f ^ (a + 1 + 1)} : Set F[X])) (f * r) =
    Ideal.Quotient.mk (Ideal.span ({f ^ (a + 1 + 1)} : Set F[X])) (f ^ (a + 1) * g)
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
  refine ⟨h, ?_⟩
  have hr_eq : r = f ^ a * g + f ^ (a + 1) * h := eq_add_of_sub_eq' hh
  rw [hr_eq, mul_add, pow_succ', pow_succ']
  ring

/-- Canonical `F`-linear equivalence `q11 f 1 ≃ₗ[F] AdjoinRoot f`. -/
noncomputable def q26 (f : F[X]) : q11 f 1 ≃ₗ[F] AdjoinRoot f :=
  let toF : q11 f 1 → AdjoinRoot f :=
    Ideal.Quotient.lift (Ideal.span ({f ^ 1} : Set F[X])) (AdjoinRoot.mk f) fun r hr => by
      rw [pow_one] at hr
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr hr
  let invF : AdjoinRoot f → q11 f 1 :=
    Ideal.Quotient.lift (Ideal.span ({f} : Set F[X]))
      (Ideal.Quotient.mk (Ideal.span ({f ^ 1} : Set F[X]))) fun r hr => by
      rw [Ideal.Quotient.eq_zero_iff_mem, pow_one]
      exact hr
  { toFun := toF
    map_add' := fun x y => by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact map_add (AdjoinRoot.mk f) r s
    map_smul' := fun c x => by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
      change AdjoinRoot.mk f (c • r) = c • AdjoinRoot.mk f r
      rw [Algebra.smul_def, Algebra.smul_def, map_mul]
      rfl
    invFun := invF
    left_inv := fun x => by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x; rfl
    right_inv := fun x => by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x; rfl }

lemma q27 {f : F[X]} (hf : f.Monic) :
    Module.finrank F (q11 f 1) = f.natDegree := by
  rw [(q26 f).finrank_eq]
  have hf0 : f ≠ 0 := hf.ne_zero
  rw [(AdjoinRoot.powerBasis hf0).finrank, AdjoinRoot.powerBasis_dim hf0]

lemma q28 [Fintype F] {f : F[X]} (hf : f.Monic) :
    ∀ a : ℕ, Finite (q11 f a) ∧ Module.finrank F (q11 f a) = a * f.natDegree
  | 0 => by
    have htop : Ideal.span ({f ^ 0} : Set F[X]) = ⊤ := by simp
    have _ : Subsingleton (q11 f 0) := by
      refine ⟨fun x y => ?_⟩
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [Ideal.Quotient.eq, htop]
      trivial
    exact ⟨Finite.of_subsingleton, by rw [Module.finrank_zero_of_subsingleton, zero_mul]⟩
  | a + 1 => by
    obtain ⟨hfin_a, hdim_a⟩ := q28 hf a
    have h1 : Finite (q11 f 1) := by
      have _ : Module.Finite F (AdjoinRoot f) := (AdjoinRoot.powerBasis hf.ne_zero).finite
      have _ : FiniteDimensional F (q11 f 1) :=
        Module.Finite.equiv (q26 f).symm
      exact Module.finite_of_finite F
    let p : q11 f (a + 1) →ₗ[F] q11 f a :=
      { toFun := Ideal.Quotient.factor
          (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow f (Nat.le_succ a)))
        map_add' := fun x y => map_add _ x y
        map_smul' := fun c x => by
          obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ x
          rfl }
    have hp_surj : Function.Surjective p :=
      Ideal.Quotient.factor_surjective
        (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow f (Nat.le_succ a)))
    let inc : q11 f 1 →ₗ[F] q11 f (a + 1) := (q15 f a).restrictScalars F
    have hker : LinearMap.ker p = LinearMap.range inc := by
      ext x
      simp only [LinearMap.mem_ker, LinearMap.mem_range]
      constructor
      · intro hx
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
        change Ideal.Quotient.mk (Ideal.span ({f ^ a} : Set F[X])) r = 0 at hx
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hx
        obtain ⟨g, rfl⟩ := hx
        exact ⟨Ideal.Quotient.mk _ g, rfl⟩
      · rintro ⟨v, rfl⟩
        obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective v
        change Ideal.Quotient.mk (Ideal.span ({f ^ a} : Set F[X])) (f ^ a * g) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        exact ⟨g, rfl⟩
    have hinc_inj : Function.Injective inc := q21 hf.ne_zero a
    have eKer : LinearMap.ker p ≃ₗ[F] q11 f 1 := by
      rw [hker]
      exact (LinearEquiv.ofInjective inc hinc_inj).symm
    have hfin_ker : Finite (LinearMap.ker p) := Finite.of_equiv _ eKer.toEquiv.symm
    have eQuot : (q11 f (a + 1) ⧸ LinearMap.ker p) ≃ₗ[F] q11 f a :=
      p.quotKerEquivOfSurjective hp_surj
    have hfin_quot : Finite (q11 f (a + 1) ⧸ LinearMap.ker p) :=
      Finite.of_equiv _ eQuot.toEquiv.symm
    have hfin_next : Finite (q11 f (a + 1)) := by
      have _ : Module.Finite F (LinearMap.ker p) := Module.Finite.of_finite
      have _ : Module.Finite F (q11 f (a + 1) ⧸ LinearMap.ker p) := Module.Finite.of_finite
      have _ : Module.Finite F (q11 f (a + 1)) := Module.Finite.of_submodule_quotient (LinearMap.ker p)
      exact Module.finite_of_finite F
    have hrn := LinearMap.finrank_range_add_finrank_ker p
    rw [LinearMap.range_eq_top.mpr hp_surj, finrank_top, eKer.finrank_eq,
      q27 hf, hdim_a] at hrn
    exact ⟨hfin_next, by rw [← hrn]; ring⟩

/-- The socle `F[X]`-submodule of `W ≤ (F[X]/(f^(a+1)))^d`, pulled back to `(F[X]/(f))^d`. -/
noncomputable def q29 (f : F[X]) (d a : ℕ) (W : Submodule F[X] (q12 f d (a + 1))) :
    Submodule F[X] (q12 f d 1) :=
  W.comap (q16 f d a)

lemma q30 (f : F[X]) (d : ℕ) (W : Submodule F[X] (q12 f d 1)) :
    q29 f d 0 W = W := by
  simp [q29, q20]

lemma q31 (f : F[X]) (d b : ℕ) (W : Submodule F[X] (q12 f d (b + 1 + 1))) :
    q29 f d b (W.map (q13 f d (b + 1))) ≤ q29 f d (b + 1) W := by
  intro v hv
  simp only [q29, Submodule.mem_comap, Submodule.mem_map] at hv ⊢
  obtain ⟨y, hyW, hyproj⟩ := hv
  have hfy : f • y = q16 f d (b + 1) v := q25 f d b y v hyproj
  rw [← hfy]
  exact W.smul_mem f hyW

/-- Abstract order isomorphism from `F[X]`-submodules of `(F[X]/(f))^d` to `K`-subspaces of `Fin d → K`,
given a ring equiv `q11 f 1 ≃+* K` compatible with `F`. Parameterizing over an abstract field `K`
keeps kernel type-checking instant (avoiding unfolding `AdjoinRoot f`). -/
private lemma q32 [Fintype F] {f : F[X]} (hf_monic : f.Monic) (hf_irr : Irreducible f)
    (d : ℕ) (K : Type*) [Field K] [Fintype K]
    (eK : q11 f 1 ≃+* K) (hcardK : Fintype.card K = Fintype.card F ^ f.natDegree) :
    (∀ V₀ : Submodule F[X] (q12 f d 1),
      f.natDegree ∣ Module.finrank F V₀ ∧ Module.finrank F V₀ / f.natDegree ≤ d) ∧
    (∀ c₀ : ℕ,
      Nat.card { V₀ : Submodule F[X] (q12 f d 1) // Module.finrank F V₀ / f.natDegree = c₀ } =
        qBinom (Fintype.card F ^ f.natDegree) d c₀) ∧
    (∀ (V₀ : Submodule F[X] (q12 f d 1)) (c₁ : ℕ),
      Nat.card { V₁ : Submodule F[X] (q12 f d 1) //
          V₁ ≤ V₀ ∧ Module.finrank F V₁ / f.natDegree = c₁ } =
        qBinom (Fintype.card F ^ f.natDegree) (Module.finrank F V₀ / f.natDegree) c₁) := by
  have _ : Finite (q11 f 1) := (q28 hf_monic 1).1
  have hdeg_pos : 0 < f.natDegree := hf_irr.natDegree_pos
  let e : q12 f d 1 ≃ (Fin d → K) := Equiv.piCongrRight fun _ => eK.toEquiv
  have he_add : ∀ u v : q12 f d 1, e (u + v) = e u + e v := fun u v =>
    funext fun i => map_add eK (u i) (v i)
  have he_zero : e 0 = 0 := funext fun _ => map_zero eK
  have he_smul : ∀ (r : F[X]) (v : q12 f d 1),
      e (r • v) = eK (Ideal.Quotient.mk _ r) • e v := fun r v =>
    funext fun i => by
      change eK (Ideal.Quotient.mk _ r * v i) = eK (Ideal.Quotient.mk _ r) * eK (v i)
      exact map_mul eK _ _
  let iso : Submodule F[X] (q12 f d 1) ≃o Submodule K (Fin d → K) :=
    { toFun := fun V =>
        { carrier := e '' (V : Set (q12 f d 1))
          add_mem' := by
            rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
            exact ⟨u + v, V.add_mem hu hv, he_add u v⟩
          zero_mem' := ⟨0, V.zero_mem, he_zero⟩
          smul_mem' := by
            rintro c _ ⟨v, hv, rfl⟩
            obtain ⟨x, rfl⟩ := eK.surjective c
            obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
            exact ⟨r • v, V.smul_mem r hv, he_smul r v⟩ }
      invFun := fun U =>
        { carrier := e ⁻¹' (U : Set (Fin d → K))
          add_mem' := fun hu hv => by show e (_ + _) ∈ U; rw [he_add]; exact U.add_mem hu hv
          zero_mem' := by show e 0 ∈ U; rw [he_zero]; exact U.zero_mem
          smul_mem' := fun r v hv => by
            show e (r • v) ∈ U; rw [he_smul]; exact U.smul_mem _ hv }
      left_inv := fun V => by
        ext v
        change e v ∈ e '' (V : Set (q12 f d 1)) ↔ v ∈ V
        exact e.injective.mem_set_image
      right_inv := fun U => by
        ext u
        change u ∈ e '' (e ⁻¹' (U : Set (Fin d → K))) ↔ u ∈ U
        simp [e.surjective.image_preimage]
      map_rel_iff' := fun {V₁ V₂} => by
        change (e '' (V₁ : Set (q12 f d 1))) ⊆ (e '' (V₂ : Set (q12 f d 1))) ↔
          (V₁ : Set (q12 f d 1)) ⊆ (V₂ : Set (q12 f d 1))
        exact Set.image_subset_image_iff e.injective }
  have hdim : ∀ V : Submodule F[X] (q12 f d 1),
      Module.finrank F V = f.natDegree * Module.finrank K (iso V) := by
    intro V
    have eV : V ≃ iso V :=
      { toFun := fun v => ⟨e v.1, ⟨v.1, v.2, rfl⟩⟩
        invFun := fun u => ⟨e.symm u.1, by
          obtain ⟨v, hv, hve⟩ := u.2
          have : e.symm u.1 = v := by rw [← hve, e.symm_apply_apply]
          rwa [this]⟩
        left_inv := fun v => Subtype.ext (e.symm_apply_apply v.1)
        right_inv := fun u => Subtype.ext (e.apply_symm_apply u.1) }
    have _ : Finite V := Subtype.finite
    have _ : Finite (iso V) := Subtype.finite
    let _ : Fintype V := Fintype.ofFinite _
    let _ : Fintype (iso V) := Fintype.ofFinite _
    have hcard_eq : Fintype.card V = Fintype.card (iso V) := Fintype.card_congr eV
    have hcardV : Fintype.card V = Fintype.card F ^ Module.finrank F V :=
      Module.card_eq_pow_finrank (K := F) (V := V)
    have hcardIso : Fintype.card (iso V) = Fintype.card K ^ Module.finrank K (iso V) :=
      Module.card_eq_pow_finrank (K := K) (V := iso V)
    rw [hcardV, hcardIso, hcardK, ← pow_mul] at hcard_eq
    have hF1 : 1 < Fintype.card F := Fintype.one_lt_card
    exact Nat.pow_right_injective (by omega) hcard_eq
  refine ⟨?_, ?_, ?_⟩
  · intro V₀
    rw [hdim V₀, Nat.mul_div_cancel_left _ hdeg_pos]
    refine ⟨dvd_mul_right _ _, ?_⟩
    have hle := Submodule.finrank_le (iso V₀)
    simpa [Module.finrank_pi_fintype] using hle
  · intro c₀
    have eSub :
        { V₀ : Submodule F[X] (q12 f d 1) // Module.finrank F V₀ / f.natDegree = c₀ } ≃
        { B : Submodule K (Fin d → K) // Module.finrank K B = c₀ } :=
      { toFun := fun ⟨V₀, hV₀⟩ =>
          ⟨iso V₀, by rw [hdim V₀, Nat.mul_div_cancel_left _ hdeg_pos] at hV₀; exact hV₀⟩
        invFun := fun ⟨B, hB⟩ =>
          ⟨iso.symm B, by
            rw [hdim, OrderIso.apply_symm_apply, Nat.mul_div_cancel_left _ hdeg_pos, hB]⟩
        left_inv := fun ⟨V₀, _⟩ => Subtype.ext (iso.symm_apply_apply V₀)
        right_inv := fun ⟨B, _⟩ => Subtype.ext (iso.apply_symm_apply B) }
    rw [Nat.card_congr eSub, q9, hcardK]
    simp
  · intro V₀ c₁
    have hdimV0 : Module.finrank K (iso V₀) = Module.finrank F V₀ / f.natDegree := by
      rw [hdim V₀, Nat.mul_div_cancel_left _ hdeg_pos]
    have eSub :
        { V₁ : Submodule F[X] (q12 f d 1) //
            V₁ ≤ V₀ ∧ Module.finrank F V₁ / f.natDegree = c₁ } ≃
        { B : Submodule K (Fin d → K) // B ≤ iso V₀ ∧ Module.finrank K B = c₁ } :=
      { toFun := fun ⟨V₁, hle, hV₁⟩ =>
          ⟨iso V₁, iso.monotone hle, by
            rw [hdim V₁, Nat.mul_div_cancel_left _ hdeg_pos] at hV₁; exact hV₁⟩
        invFun := fun ⟨B, hBle, hB⟩ =>
          ⟨iso.symm B, iso.symm.monotone hBle |> fun h => by simpa using h, by
            rw [hdim, OrderIso.apply_symm_apply, Nat.mul_div_cancel_left _ hdeg_pos, hB]⟩
        left_inv := fun ⟨V₁, _, _⟩ => Subtype.ext (iso.symm_apply_apply V₁)
        right_inv := fun ⟨B, _, _⟩ => Subtype.ext (iso.apply_symm_apply B) }
    rw [Nat.card_congr eSub, q10, hcardK, hdimV0]

/-- Instantiates `q32` once at `K = AdjoinRoot f`. -/
lemma q33 [Fintype F] {f : F[X]} (hf_monic : f.Monic) (hf_irr : Irreducible f)
    (d : ℕ) :
    (∀ V₀ : Submodule F[X] (q12 f d 1),
      f.natDegree ∣ Module.finrank F V₀ ∧ Module.finrank F V₀ / f.natDegree ≤ d) ∧
    (∀ c₀ : ℕ,
      Nat.card { V₀ : Submodule F[X] (q12 f d 1) // Module.finrank F V₀ / f.natDegree = c₀ } =
        qBinom (Fintype.card F ^ f.natDegree) d c₀) ∧
    (∀ (V₀ : Submodule F[X] (q12 f d 1)) (c₁ : ℕ),
      Nat.card { V₁ : Submodule F[X] (q12 f d 1) //
          V₁ ≤ V₀ ∧ Module.finrank F V₁ / f.natDegree = c₁ } =
        qBinom (Fintype.card F ^ f.natDegree) (Module.finrank F V₀ / f.natDegree) c₁) := by
  have _ : Fact (Irreducible f) := ⟨hf_irr⟩
  have _ : Module.Finite F (AdjoinRoot f) := (AdjoinRoot.powerBasis hf_monic.ne_zero).finite
  have _ : Finite (AdjoinRoot f) := Module.finite_of_finite F
  let _ : Fintype (AdjoinRoot f) := Fintype.ofFinite _
  let f1 : q11 f 1 →+* AdjoinRoot f :=
    Ideal.Quotient.factor (le_of_eq (show Ideal.span ({f ^ 1} : Set F[X]) = Ideal.span ({f} : Set F[X]) by rw [pow_one]))
  let f2 : AdjoinRoot f →+* q11 f 1 :=
    Ideal.Quotient.factor (le_of_eq (show Ideal.span ({f} : Set F[X]) = Ideal.span ({f ^ 1} : Set F[X]) by rw [pow_one]))
  let eK : q11 f 1 ≃+* AdjoinRoot f :=
    { toFun := f1
      invFun := f2
      left_inv := fun x => by obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x; rfl
      right_inv := fun x => by obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x; rfl
      map_mul' := f1.map_mul'
      map_add' := f1.map_add' }
  have hcardK : Fintype.card (AdjoinRoot f) = Fintype.card F ^ f.natDegree := by
    rw [Module.card_eq_pow_finrank (K := F) (V := AdjoinRoot f),
      (AdjoinRoot.powerBasis hf_monic.ne_zero).finrank,
      AdjoinRoot.powerBasis_dim hf_monic.ne_zero]
  exact q32 hf_monic hf_irr d (AdjoinRoot f) eK hcardK

lemma q34 [Fintype F] {f : F[X]} (hf_monic : f.Monic) (d a : ℕ)
    (W : Submodule F[X] (q12 f d (a + 1))) :
    Module.finrank F W =
      Module.finrank F (W.map (q13 f d a)) + Module.finrank F (q29 f d a W) := by
  classical
  have _ : Finite (q11 f (a + 1)) := (q28 hf_monic (a + 1)).1
  have _ : Finite (q11 f a) := (q28 hf_monic a).1
  have _ : Finite (q11 f 1) := (q28 hf_monic 1).1
  have _ : Finite W := Subtype.finite
  have _ : Finite (W.map (q13 f d a)) := Subtype.finite
  have _ : Finite (q29 f d a W) := Subtype.finite
  let _ : Fintype W := Fintype.ofFinite _
  let _ : Fintype (W.map (q13 f d a)) := Fintype.ofFinite _
  let _ : Fintype (q29 f d a W) := Fintype.ofFinite _
  have hcard_mul : Fintype.card W =
      Fintype.card (W.map (q13 f d a)) * Fintype.card (q29 f d a W) := by
    let pW : W → W.map (q13 f d a) := fun x => ⟨q13 f d a x.1, ⟨x.1, x.2, rfl⟩⟩
    have hfib : ∀ y : W.map (q13 f d a),
        Nonempty ({ x : W // pW x = y } ≃ q29 f d a W) := by
      rintro ⟨y, x₀, hx₀W, rfl⟩
      have e : { x : W // pW x = ⟨q13 f d a x₀, ⟨x₀, hx₀W, rfl⟩⟩ } ≃ q29 f d a W :=
        Equiv.symm (Equiv.ofBijective
          (fun v : q29 f d a W =>
            ⟨⟨x₀ + q16 f d a v.1, W.add_mem hx₀W v.2⟩, by
              apply Subtype.ext
              change q13 f d a (x₀ + q16 f d a v.1) = q13 f d a x₀
              have h0 : q13 f d a (q16 f d a v.1) = 0 := by
                have : q16 f d a v.1 ∈ LinearMap.ker (q13 f d a) := by
                  rw [← q23]; exact ⟨v.1, rfl⟩
                exact LinearMap.mem_ker.mp this
              rw [map_add, h0, add_zero]⟩)
          ⟨fun u v huv => by
            apply Subtype.ext
            have h1 : x₀ + q16 f d a u.1 = x₀ + q16 f d a v.1 :=
              congrArg (fun z => z.1.1) huv
            exact q22 hf_monic.ne_zero d a (add_left_cancel h1),
           fun ⟨⟨x, hxW⟩, hpx⟩ => by
            have hker : q13 f d a (x - x₀) = 0 := by
              rw [map_sub, sub_eq_zero]
              exact congrArg Subtype.val hpx
            have hmem : x - x₀ ∈ LinearMap.range (q16 f d a) := by
              rw [q23]; exact hker
            obtain ⟨v, hv⟩ := hmem
            have hv_soc : v ∈ q29 f d a W := by
              show q16 f d a v ∈ W
              rw [hv]; exact W.sub_mem hxW hx₀W
            refine ⟨⟨v, hv_soc⟩, ?_⟩
            apply Subtype.ext; apply Subtype.ext
            show x₀ + q16 f d a v = x
            rw [hv, add_sub_cancel]⟩)
      exact ⟨e⟩
    rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv pW), Fintype.card_sigma]
    have hcard_fib : ∀ y : W.map (q13 f d a),
        Fintype.card { x : W // pW x = y } = Fintype.card (q29 f d a W) := fun y =>
      Fintype.card_congr (hfib y).some
    simp_rw [hcard_fib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have h1 := Module.card_eq_pow_finrank (K := F) (V := W)
  have h2 := Module.card_eq_pow_finrank (K := F) (V := W.map (q13 f d a))
  have h3 := Module.card_eq_pow_finrank (K := F) (V := q29 f d a W)
  rw [h1, h2, h3, ← pow_add] at hcard_mul
  have hF1 : 1 < Fintype.card F := Fintype.one_lt_card
  exact Nat.pow_right_injective (by omega) hcard_mul

/-- Preimage `proj⁻¹(W')` inside `q12 f d (b + 1 + 1)`. -/
noncomputable def q35 (f : F[X]) (d b : ℕ)
    (W' : Submodule F[X] (q12 f d (b + 1))) : Submodule F[X] (q12 f d (b + 1 + 1)) :=
  W'.comap (q13 f d (b + 1))

/-- Base socle `ι(V₀)` inside `q12 f d (b + 1 + 1)`. -/
noncomputable def q36 (f : F[X]) (d b : ℕ)
    (V₀ : Submodule F[X] (q12 f d 1)) : Submodule F[X] (q12 f d (b + 1 + 1)) :=
  V₀.map (q16 f d (b + 1))

/-- Base socle pulled back into `q35`. -/
noncomputable def q37 (f : F[X]) (d b : ℕ)
    (W' : Submodule F[X] (q12 f d (b + 1)))
    (V₀ : Submodule F[X] (q12 f d 1)) : Submodule F[X] (q35 f d b W') :=
  (q36 f d b V₀).comap (q35 f d b W').subtype

/-- Quotient module `E = proj⁻¹(W') / ι(V₀)`. -/
abbrev q38 (f : F[X]) (d b : ℕ)
    (W' : Submodule F[X] (q12 f d (b + 1)))
    (V₀ : Submodule F[X] (q12 f d 1)) : Type _ :=
  q35 f d b W' ⧸ q37 f d b W' V₀

/-- Projection `proj⁻¹(W') →ₗ[F[X]] W'`. -/
noncomputable def q39 (f : F[X]) (d b : ℕ)
    (W' : Submodule F[X] (q12 f d (b + 1))) :
    q35 f d b W' →ₗ[F[X]] W' :=
  LinearMap.codRestrict W' ((q13 f d (b + 1)).domRestrict (q35 f d b W'))
    fun x => x.2

lemma q40 (f : F[X]) (d b : ℕ)
    (W' : Submodule F[X] (q12 f d (b + 1)))
    (V₀ : Submodule F[X] (q12 f d 1)) :
    q37 f d b W' V₀ ≤ LinearMap.ker (q39 f d b W') := by
  rintro ⟨x, hxP⟩ ⟨v, _, rfl⟩
  rw [LinearMap.mem_ker]; apply Subtype.ext
  change q13 f d (b + 1) (q16 f d (b + 1) v) = 0
  have : q16 f d (b + 1) v ∈ LinearMap.ker (q13 f d (b + 1)) := by
    rw [← q23]; exact ⟨v, rfl⟩
  exact LinearMap.mem_ker.mp this

/-- Induced projection `pE : E →ₗ[F[X]] W'`. -/
noncomputable def q41 (f : F[X]) (d b : ℕ)
    (W' : Submodule F[X] (q12 f d (b + 1)))
    (V₀ : Submodule F[X] (q12 f d 1)) :
    q38 f d b W' V₀ →ₗ[F[X]] W' :=
  (q37 f d b W' V₀).liftQ (q39 f d b W')
    (q40 f d b W' V₀)

/-- General module-theoretic bijection between lifts `W ≤ M` with `π(W) = W'` and
`ι⁻¹(W) = V₀` and `R`-linear sections of `(π⁻¹(W') / ι(V₀)) → W'`. Proved for abstract
`R`-modules to keep kernel checking instant. -/
private lemma q42 {R M N K : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup K] [Module R K]
    (π : M →ₗ[R] N) (ι : K →ₗ[R] M)
    (hι : Function.Injective ι) (hker : LinearMap.range ι = LinearMap.ker π)
    (W' : Submodule R N) (V₀ : Submodule R K)
    (hSP_ker : (V₀.map ι).comap (W'.comap π).subtype ≤
      LinearMap.ker (LinearMap.codRestrict W' (π.domRestrict (W'.comap π)) fun x => x.2)) :
    Nonempty
      ({ W : Submodule R M // W.map π = W' ∧ W.comap ι = V₀ } ≃
       { s : W' →ₗ[R] ((W'.comap π) ⧸ (V₀.map ι).comap (W'.comap π).subtype) //
          (((V₀.map ι).comap (W'.comap π).subtype).liftQ
            (LinearMap.codRestrict W' (π.domRestrict (W'.comap π)) fun x => x.2) hSP_ker).comp s =
            LinearMap.id }) := by
  let P : Submodule R M := W'.comap π
  let S : Submodule R M := V₀.map ι
  let S_in_P : Submodule R P := S.comap P.subtype
  let pP : P →ₗ[R] W' := LinearMap.codRestrict W' (π.domRestrict P) fun x => x.2
  let pE : (P ⧸ S_in_P) →ₗ[R] W' := S_in_P.liftQ pP hSP_ker
  have hπ_ι : ∀ v : K, π (ι v) = 0 := fun v => by
    have : ι v ∈ LinearMap.ker π := by rw [← hker]; exact ⟨v, rfl⟩
    exact LinearMap.mem_ker.mp this
  have hSP : S ≤ P := by
    rintro _ ⟨v, _, rfl⟩
    change π (ι v) ∈ W'
    rw [hπ_ι v]; exact W'.zero_mem
  let ofSec :
      { s : W' →ₗ[R] (P ⧸ S_in_P) // pE.comp s = LinearMap.id } →
      { W : Submodule R M // W.map π = W' ∧ W.comap ι = V₀ } :=
    fun ⟨s, hs⟩ =>
      ⟨((LinearMap.range s).comap S_in_P.mkQ).map P.subtype, by
        constructor
        · ext y
          constructor
          · rintro ⟨x, ⟨⟨x', hx'P⟩, _, rfl⟩, rfl⟩
            exact hx'P
          · intro hy
            obtain ⟨⟨x, hxP⟩, hxmk⟩ := Submodule.Quotient.mk_surjective S_in_P (s ⟨y, hy⟩)
            refine ⟨x, ⟨⟨x, hxP⟩, ?_, rfl⟩, ?_⟩
            · change Submodule.Quotient.mk ⟨x, hxP⟩ ∈ LinearMap.range s
              rw [hxmk]; exact ⟨⟨y, hy⟩, rfl⟩
            · have h1 : pE (s ⟨y, hy⟩) = ⟨y, hy⟩ := LinearMap.congr_fun hs ⟨y, hy⟩
              rw [← hxmk] at h1
              exact congrArg Subtype.val h1
        · ext v
          simp only [Submodule.mem_comap]
          constructor
          · rintro ⟨⟨x, hxP⟩, ⟨w, hws⟩, hxEq⟩
            dsimp only [Submodule.coe_subtype] at hxEq
            subst hxEq
            have hw0 : w = 0 := by
              have h1 : pE (s w) = w := LinearMap.congr_fun hs w
              rw [← h1]
              have hsw : s w = Submodule.Quotient.mk ⟨ι v, hxP⟩ := hws
              rw [hsw]
              apply Subtype.ext
              exact hπ_ι v
            rw [hw0, map_zero] at hws
            have hmemS : (⟨ι v, hxP⟩ : P) ∈ S_in_P :=
              (Submodule.Quotient.mk_eq_zero S_in_P).mp hws.symm
            obtain ⟨v', hv', hvEq⟩ := hmemS
            have := hι hvEq
            rwa [← this]
          · intro hv
            have hvP : ι v ∈ P := hSP ⟨v, hv, rfl⟩
            refine ⟨⟨ι v, hvP⟩, ?_, rfl⟩
            change Submodule.Quotient.mk ⟨ι v, hvP⟩ ∈ LinearMap.range s
            have h0 : (Submodule.Quotient.mk ⟨ι v, hvP⟩ : P ⧸ S_in_P) = 0 :=
              (Submodule.Quotient.mk_eq_zero S_in_P).mpr ⟨v, hv, rfl⟩
            rw [h0]
            exact (LinearMap.range s).zero_mem⟩
  have hbij : Function.Bijective ofSec := by
    constructor
    · rintro ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ hEq
      have hW : ((LinearMap.range s₁).comap S_in_P.mkQ).map P.subtype =
          ((LinearMap.range s₂).comap S_in_P.mkQ).map P.subtype := congrArg Subtype.val hEq
      apply Subtype.ext
      apply LinearMap.ext
      intro w
      obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective S_in_P (s₁ w)
      have hy1 : y.1 ∈ ((LinearMap.range s₁).comap S_in_P.mkQ).map P.subtype :=
        ⟨y, by change Submodule.Quotient.mk y ∈ LinearMap.range s₁; rw [hy]; exact ⟨w, rfl⟩, rfl⟩
      rw [hW] at hy1
      obtain ⟨y', hy'2, hyEq⟩ := hy1
      have hyy' : y' = y := Subtype.ext hyEq
      rw [hyy'] at hy'2
      obtain ⟨w', hw'⟩ := hy'2
      have hww' : w' = w := by
        have h1 : pE (s₁ w) = w := LinearMap.congr_fun hs₁ w
        have h2 : pE (s₂ w') = w' := LinearMap.congr_fun hs₂ w'
        have heq_y : s₂ w' = s₁ w := hw'.trans hy
        rw [← h2, heq_y, h1]
      exact hy.symm.trans (hw'.symm.trans (congrArg s₂ hww'))
    · rintro ⟨W, hmap, hsoc⟩
      have hWP : W ≤ P := fun x hx => by
        show π x ∈ W'; rw [← hmap]; exact ⟨x, hx, rfl⟩
      have hSW : S ≤ W := by
        rintro _ ⟨v, hv, rfl⟩; rw [← hsoc] at hv; exact hv
      let Wbar : Submodule R (P ⧸ S_in_P) := (W.comap P.subtype).map S_in_P.mkQ
      have hpE_bij : Function.Bijective (pE.domRestrict Wbar) := by
        constructor
        · rw [injective_iff_map_eq_zero]
          rintro ⟨z, hz⟩ hz0
          apply Subtype.ext
          obtain ⟨⟨x, hxP⟩, hxW, rfl⟩ := hz
          have hkerx : π x = 0 := congrArg Subtype.val hz0
          have hmemR : x ∈ LinearMap.range ι := by rw [hker]; exact hkerx
          obtain ⟨v, rfl⟩ := hmemR
          have hv : v ∈ V₀ := by rw [← hsoc]; exact hxW
          exact (Submodule.Quotient.mk_eq_zero S_in_P).mpr ⟨v, hv, rfl⟩
        · intro w
          have hw : w.1 ∈ W.map π := hmap.symm ▸ w.2
          obtain ⟨x, hxW, hxw⟩ := hw
          refine ⟨⟨Submodule.Quotient.mk ⟨x, hWP hxW⟩, ⟨⟨x, hWP hxW⟩, hxW, rfl⟩⟩, ?_⟩
          apply Subtype.ext; exact hxw
      let eWbar : Wbar ≃ₗ[R] W' := LinearEquiv.ofBijective (pE.domRestrict Wbar) hpE_bij
      let s : W' →ₗ[R] (P ⧸ S_in_P) := Wbar.subtype.comp eWbar.symm.toLinearMap
      have hs : pE.comp s = LinearMap.id := LinearMap.ext fun w => eWbar.apply_symm_apply w
      refine ⟨⟨s, hs⟩, Subtype.ext ?_⟩
      ext x
      constructor
      · rintro ⟨⟨x', hx'P⟩, ⟨w, hw⟩, rfl⟩
        have hmemWbar : S_in_P.mkQ ⟨x', hx'P⟩ ∈ Wbar := by
          rw [← hw]; exact (eWbar.symm w).2
        obtain ⟨⟨z, hzP⟩, hzW, hzmk⟩ := hmemWbar
        have hdiff : (⟨x', hx'P⟩ : P) - ⟨z, hzP⟩ ∈ S_in_P :=
          (Submodule.Quotient.eq S_in_P).mp hzmk.symm
        change x' ∈ W
        have hx_eq : x' = (x' - z) + z := (sub_add_cancel x' z).symm
        rw [hx_eq]
        exact W.add_mem (hSW hdiff) hzW
      · intro hxW
        refine ⟨⟨x, hWP hxW⟩, ?_, rfl⟩
        change S_in_P.mkQ ⟨x, hWP hxW⟩ ∈ LinearMap.range s
        let z : Wbar := ⟨S_in_P.mkQ ⟨x, hWP hxW⟩, ⟨⟨x, hWP hxW⟩, hxW, rfl⟩⟩
        refine ⟨eWbar z, ?_⟩
        change (eWbar.symm (eWbar z)).1 = z.1
        rw [eWbar.symm_apply_apply]
  exact ⟨(Equiv.ofBijective ofSec hbij).symm⟩

/-- Helper 1 for `q49`: lifts correspond bijectively to `F[X]`-linear sections. -/
private lemma q43 {f : F[X]} (hf : f ≠ 0) (d b : ℕ)
    (W' : Submodule F[X] (q12 f d (b + 1)))
    (V₀ : Submodule F[X] (q12 f d 1)) :
    Nonempty
      ({ W : Submodule F[X] (q12 f d (b + 1 + 1)) //
          W.map (q13 f d (b + 1)) = W' ∧ q29 f d (b + 1) W = V₀ } ≃
       { s : W' →ₗ[F[X]] q38 f d b W' V₀ //
          (q41 f d b W' V₀).comp s = LinearMap.id }) :=
  q42 (q13 f d (b + 1)) (q16 f d (b + 1))
    (q22 hf d (b + 1)) (q23 f d (b + 1))
    W' V₀ (q40 f d b W' V₀)

/-- Helper 2 for `q49`: existence of an `F[X]`-linear section when `socle(W') ≤ V₀`. -/
private lemma q44 [Fintype F] {f : F[X]} (hf_monic : f.Monic)
    (hf_irr : Irreducible f) (d b : ℕ)
    (W' : Submodule F[X] (q12 f d (b + 1)))
    (V₀ : Submodule F[X] (q12 f d 1))
    (hle : q29 f d b W' ≤ V₀) :
    ∃ s₀ : W' →ₗ[F[X]] q38 f d b W' V₀,
      (q41 f d b W' V₀).comp s₀ = LinearMap.id := by
  let P := q35 f d b W'
  let S := q36 f d b V₀
  let S_in_P := q37 f d b W' V₀
  let pP := q39 f d b W'
  let pE := q41 f d b W' V₀
  have _ : Finite (q11 f (b + 1)) := (q28 hf_monic (b + 1)).1
  have _ : Finite W' := Subtype.finite
  have _ : Module.Finite F[X] W' := Module.Finite.of_finite
  have hW'tor : Module.IsTorsion' W' (Submonoid.powers f) := by
    intro w
    refine ⟨⟨f ^ (b + 1), ⟨b + 1, rfl⟩⟩, ?_⟩
    apply Subtype.ext
    ext i
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (w.1 i)
    change Ideal.Quotient.mk (Ideal.span ({f ^ (b + 1)} : Set F[X])) (f ^ (b + 1)) * w.1 i = 0
    rw [← hr, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨r, rfl⟩
  obtain ⟨m, e, ⟨iso⟩⟩ := Module.torsion_by_prime_power_decomposition hf_irr hW'tor
  let Q : Fin m → Type _ := fun i => F[X] ⧸ (F[X] ∙ f ^ e i)
  let wgen : Fin m → W' := fun j =>
    iso.symm (DirectSum.lof F[X] (Fin m) Q j (Submodule.Quotient.mk (1 : F[X])))
  have hlift : ∀ j : Fin m, ∃ y : P, pP y = wgen j := fun j => by
    obtain ⟨y, hy⟩ := q14 f d (b + 1) (wgen j).1
    have hyP : y ∈ P := by show q13 f d (b + 1) y ∈ W'; rw [hy]; exact (wgen j).2
    exact ⟨⟨y, hyP⟩, Subtype.ext hy⟩
  let ygen : Fin m → P := fun j => if e j = 0 then 0 else Classical.choose (hlift j)
  have hygen : ∀ j : Fin m, pP (ygen j) = wgen j := by
    intro j
    dsimp only [ygen]
    split_ifs with he0
    · rw [map_zero]
      symm
      dsimp only [wgen]
      have h10 : (Submodule.Quotient.mk (1 : F[X]) : Q j) = 0 := by
        rw [Submodule.Quotient.mk_eq_zero, he0, pow_zero]
        exact Submodule.subset_span rfl
      rw [h10, map_zero, map_zero]
    · exact Classical.choose_spec (hlift j)
  have hkill : ∀ j : Fin m,
      (f ^ e j) • (Submodule.Quotient.mk (ygen j) : q38 f d b W' V₀) = 0 := by
    intro j
    have hw0 : (f ^ e j) • wgen j = 0 := by
      dsimp only [wgen]
      rw [← map_smul, ← map_smul]
      have h0 : (f ^ e j) • (Submodule.Quotient.mk (1 : F[X]) : Q j) = 0 := by
        rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero]
        exact Submodule.subset_span rfl
      rw [h0, map_zero, map_zero]
    rcases Nat.eq_zero_or_pos (e j) with he0 | hepos
    · simp only [ygen, he0, ↓reduceIte, pow_zero, one_smul]
      exact Submodule.Quotient.mk_zero _
    · obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hepos.ne'
      rw [ht] at hw0 ⊢
      have hfw : f • ((f ^ t) • (wgen j).1) = 0 := by
        rw [smul_smul, ← pow_succ']
        exact congrArg Subtype.val hw0
      have hmemR : (f ^ t) • (wgen j).1 ∈ LinearMap.range (q16 f d b) :=
        (q24 hf_monic.ne_zero d b _).mp hfw
      obtain ⟨v, hv⟩ := hmemR
      have hv_soc : v ∈ q29 f d b W' := by
        show q16 f d b v ∈ W'
        rw [hv]
        exact W'.smul_mem (f ^ t) (wgen j).2
      have hproj : q13 f d (b + 1) ((f ^ t) • (ygen j).1) = q16 f d b v := by
        rw [map_smul, hv]
        exact congrArg (fun z => (f ^ t) • z.1) (hygen j)
      have hfy : f • ((f ^ t) • (ygen j).1) = q16 f d (b + 1) v :=
        q25 f d b _ v hproj
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      show ((f ^ (t + 1)) • (ygen j).1) ∈ S
      have hpow_smul : (f ^ (t + 1)) • (ygen j).1 = f • ((f ^ t) • (ygen j).1) := by
        have hmul : f ^ (t + 1) = f * f ^ t := pow_succ' f t
        rw [hmul, mul_smul]
      rw [hpow_smul, hfy]
      exact ⟨v, hle hv_soc, rfl⟩
  let compMap : ∀ j : Fin m, Q j →ₗ[F[X]] q38 f d b W' V₀ :=
    fun j => Submodule.liftQ (F[X] ∙ f ^ e j)
      (LinearMap.toSpanSingleton F[X] (q38 f d b W' V₀) (Submodule.Quotient.mk (ygen j)))
      (by
        intro r hr
        rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
        rw [Submodule.mem_span_singleton] at hr
        obtain ⟨q, rfl⟩ := hr
        rw [smul_eq_mul, mul_smul, hkill j, smul_zero])
  let s₀ : W' →ₗ[F[X]] q38 f d b W' V₀ :=
    (DirectSum.toModule F[X] (Fin m) (q38 f d b W' V₀) compMap).comp iso.toLinearMap
  refine ⟨s₀, ?_⟩
  have hcomp_ds : pE.comp (DirectSum.toModule F[X] (Fin m) (q38 f d b W' V₀) compMap) =
      iso.symm.toLinearMap := by
    apply DirectSum.linearMap_ext
    intro j
    apply Submodule.linearMap_qext (F[X] ∙ f ^ e j)
    apply LinearMap.ext
    intro r
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
      DirectSum.toModule_lof, LinearEquiv.coe_toLinearMap]
    have hcomp_r : compMap j (Submodule.Quotient.mk r) =
        r • (Submodule.Quotient.mk (ygen j) : q38 f d b W' V₀) := rfl
    rw [hcomp_r, map_smul]
    have h1 : pE (Submodule.Quotient.mk (ygen j)) = wgen j := hygen j
    rw [h1]
    dsimp only [wgen]
    rw [← map_smul, ← map_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  apply LinearMap.ext
  intro w
  change pE ((DirectSum.toModule F[X] (Fin m) (q38 f d b W' V₀) compMap) (iso w)) = w
  have := LinearMap.congr_fun hcomp_ds (iso w)
  simpa only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap,
    iso.symm_apply_apply] using this

/-- Helper: `finrank F` of the `f`-torsion kernel in a cyclic module `F[X] ⧸ (f^e)`. -/
private lemma q45 [Fintype F] {f : F[X]} (hf_monic : f.Monic) (e : ℕ) :
    Module.finrank F
      (LinearMap.ker ((LinearMap.lsmul F[X] (F[X] ⧸ (F[X] ∙ f ^ e)) f).restrictScalars F)) =
      if e = 0 then 0 else f.natDegree := by
  let Q := F[X] ⧸ (F[X] ∙ f ^ e)
  let fMulQ : Q →ₗ[F] Q := (LinearMap.lsmul F[X] Q f).restrictScalars F
  split_ifs with he0
  · have _ : Subsingleton Q := by
      refine ⟨fun x y => ?_⟩
      obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      rw [Submodule.Quotient.eq, he0, pow_zero]
      exact Submodule.mem_span_singleton.mpr ⟨r - s, by simp⟩
    have _ : Subsingleton (LinearMap.ker fMulQ) := inferInstance
    exact Module.finrank_zero_of_subsingleton
  · obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero he0
    have hEqSpan : (F[X] ∙ f ^ e) = Ideal.span ({f ^ (t + 1)} : Set F[X]) := by rw [ht]
    let eQ : Q ≃ₗ[F[X]] q11 f (t + 1) := Submodule.quotEquivOfEq _ _ hEqSpan
    let ι : q11 f 1 →ₗ[F] LinearMap.ker fMulQ :=
      { toFun := fun x =>
          ⟨eQ.symm (q15 f t x), by
            rw [LinearMap.mem_ker]
            change f • eQ.symm (q15 f t x) = 0
            rw [← map_smul]
            have hzero : f • q15 f t x = 0 := by
              obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
              change Ideal.Quotient.mk (Ideal.span ({f ^ (t + 1)} : Set F[X])) (f * (f ^ t * g)) = 0
              rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
              exact ⟨g, by rw [pow_succ']; ring⟩
            rw [hzero, map_zero]⟩
        map_add' := fun x y => Subtype.ext (by simp)
        map_smul' := fun c x => Subtype.ext (by
          exact ((eQ.symm.toLinearMap.comp (q15 f t)).restrictScalars F).map_smul c x) }
    have hι_bij : Function.Bijective ι := by
      constructor
      · intro x y hxy
        exact q21 hf_monic.ne_zero t (eQ.symm.injective (congrArg Subtype.val hxy))
      · rintro ⟨z, hz⟩
        have hfz : f • eQ z = 0 := by rw [← map_smul]; exact (congrArg eQ hz).trans (map_zero eQ)
        obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (eQ z)
        rw [← hr] at hfz
        change Ideal.Quotient.mk (Ideal.span ({f ^ (t + 1)} : Set F[X])) (f * r) = 0 at hfz
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hfz
        obtain ⟨g, hg⟩ := hfz
        have hr_eq : r = f ^ t * g := mul_left_cancel₀ hf_monic.ne_zero (by rw [hg, pow_succ']; ring)
        refine ⟨Ideal.Quotient.mk _ g, ?_⟩
        apply Subtype.ext
        apply eQ.injective
        dsimp only [ι, LinearMap.coe_mk, AddHom.coe_mk]
        rw [eQ.apply_symm_apply, ← hr, hr_eq, q17]
    rw [← (LinearEquiv.ofBijective ι hι_bij).finrank_eq, q27 hf_monic]

/-- Abstract Hom-count for a finite `f`-primary `F[X]`-module `W'` into a finite `U` killed by `f`. -/
private lemma q46 [Fintype F] {f : F[X]} (hf_monic : f.Monic)
    (hf_irr : Irreducible f) {W' U : Type*} [AddCommGroup W'] [Module F W'] [Module F[X] W']
    [IsScalarTower F F[X] W'] [Finite W'] [AddCommGroup U] [Module F[X] U] [Finite U]
    (hf_kill_U : ∀ u : U, f • u = 0)
    (hW'tor : Module.IsTorsion' W' (Submonoid.powers f)) :
    Nat.card (W' →ₗ[F[X]] U) =
      (Nat.card U) ^
        (Module.finrank F (LinearMap.ker ((LinearMap.lsmul F[X] W' f).restrictScalars F)) /
          f.natDegree) := by
  classical
  have _ : Module.Finite F[X] W' := Module.Finite.of_finite
  obtain ⟨m, e, ⟨iso⟩⟩ := Module.torsion_by_prime_power_decomposition hf_irr hW'tor
  let Q : Fin m → Type _ := fun i => F[X] ⧸ (F[X] ∙ f ^ e i)
  have eHomPi : (W' →ₗ[F[X]] U) ≃ (∀ i : Fin m, Q i →ₗ[F[X]] U) :=
    { toFun := fun ψ i => (ψ.comp iso.symm.toLinearMap).comp (DirectSum.lof F[X] (Fin m) Q i)
      invFun := fun g => (DirectSum.toModule F[X] (Fin m) U g).comp iso.toLinearMap
      left_inv := fun ψ => by
        apply LinearMap.ext; intro w
        have hcomp : (DirectSum.toModule F[X] (Fin m) U
            (fun i => (ψ.comp iso.symm.toLinearMap).comp (DirectSum.lof F[X] (Fin m) Q i))) =
            ψ.comp iso.symm.toLinearMap := by
          apply DirectSum.linearMap_ext; intro i
          apply LinearMap.ext; intro x; simp
        change (DirectSum.toModule _ _ _ _) (iso w) = ψ w
        rw [hcomp]; simp
      right_inv := fun g => by
        funext i; apply LinearMap.ext; intro x; simp }
  have hcard_summand : ∀ i : Fin m,
      Nat.card (Q i →ₗ[F[X]] U) = if e i = 0 then 1 else Nat.card U := by
    intro i
    split_ifs with he0
    · have _ : Subsingleton (Q i) := by
        refine ⟨fun x y => ?_⟩
        obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        rw [Submodule.Quotient.eq, he0, pow_zero]
        exact Submodule.mem_span_singleton.mpr ⟨r - s, by simp⟩
      have _ : Subsingleton (Q i →ₗ[F[X]] U) := ⟨fun a b => LinearMap.ext fun x => by
        rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
      exact Nat.card_unique
    · have eEv : (Q i →ₗ[F[X]] U) ≃ U :=
        { toFun := fun g => g (Submodule.Quotient.mk (1 : F[X]))
          invFun := fun u => Submodule.liftQ (F[X] ∙ f ^ e i)
            (LinearMap.toSpanSingleton F[X] U u)
            (by
              intro r hr
              rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
              rw [Submodule.mem_span_singleton] at hr
              obtain ⟨q, rfl⟩ := hr
              obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero he0
              have hmul : q • f ^ e i = (q * f ^ t) * f := by
                rw [ht, smul_eq_mul, pow_succ, mul_assoc]
              rw [hmul, mul_smul, hf_kill_U, smul_zero])
          left_inv := fun g => by
            apply Submodule.linearMap_qext (F[X] ∙ f ^ e i)
            apply LinearMap.ext; intro r
            simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
              Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply]
            rw [← map_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
          right_inv := fun u => one_smul F[X] u }
      exact Nat.card_congr eEv
  have hcard_hom : Nat.card (W' →ₗ[F[X]] U) =
      (Nat.card U) ^ (Finset.univ.filter (fun i : Fin m => e i ≠ 0)).card := by
    rw [Nat.card_congr eHomPi, Nat.card_pi]
    simp_rw [hcard_summand]
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  let fMulW : W' →ₗ[F] W' := (LinearMap.lsmul F[X] W' f).restrictScalars F
  let fMulQ : ∀ i : Fin m, Q i →ₗ[F] Q i := fun i => (LinearMap.lsmul F[X] (Q i) f).restrictScalars F
  have eKerDS : LinearMap.ker fMulW ≃ₗ[F] (∀ i : Fin m, LinearMap.ker (fMulQ i)) :=
    { toFun := fun ⟨w, hw⟩ i =>
        ⟨iso w i, by
          rw [LinearMap.mem_ker]
          have h1 : f • iso w = 0 := by rw [← map_smul]; exact (congrArg iso hw).trans (map_zero iso)
          have h2 := DFunLike.congr_fun h1 i
          change f • (iso w i) = 0 at h2
          exact h2⟩
      map_add' := fun _ _ => funext fun _ => Subtype.ext (by simp)
      map_smul' := fun c ⟨w, _⟩ => funext fun i => Subtype.ext (by
        change (iso (c • w)) i = c • (iso w) i
        rw [← algebraMap_smul F[X] c w, map_smul]
        change (C c • iso w) i = c • (iso w) i
        rw [← algebraMap_smul F[X] c (iso w i)]
        rfl)
      invFun := fun g =>
        ⟨iso.symm (DFinsupp.equivFunOnFintype.symm (fun i => (g i).1)), by
          rw [LinearMap.mem_ker]
          change f • iso.symm _ = 0
          rw [← map_smul]
          convert map_zero iso.symm
          ext i
          rw [DirectSum.smul_apply]
          have hval : (DFinsupp.equivFunOnFintype.symm (fun i => (g i).1)) i = (g i).1 :=
            congrFun (DFinsupp.equivFunOnFintype.apply_symm_apply (fun i => (g i).1)) i
          rw [hval]
          exact (g i).2⟩
      left_inv := fun ⟨w, _⟩ => by
        apply Subtype.ext
        dsimp only
        have : DFinsupp.equivFunOnFintype.symm (fun i => iso w i) = iso w := by ext i; rfl
        rw [this, iso.symm_apply_apply]
      right_inv := fun g => by
        funext i; apply Subtype.ext; dsimp only; rw [iso.apply_symm_apply]; rfl }
  have _ : ∀ i : Fin m, Finite (LinearMap.ker (fMulQ i)) := fun i => by
    have hEqSpan : (F[X] ∙ f ^ e i) = Ideal.span ({f ^ e i} : Set F[X]) := rfl
    have _ : Finite (q11 f (e i)) := (q28 hf_monic (e i)).1
    have _ : Finite (Q i) := Finite.of_equiv _ (Submodule.quotEquivOfEq _ _ hEqSpan).toEquiv.symm
    exact Subtype.finite
  have _ : ∀ i : Fin m, Module.Finite F (LinearMap.ker (fMulQ i)) := fun _ => Module.Finite.of_finite
  have _ : ∀ i : Fin m, Module.Free F (LinearMap.ker (fMulQ i)) := fun _ => Module.Free.of_divisionRing F _
  have hcnt : (Finset.univ.filter (fun i : Fin m => e i ≠ 0)).card * f.natDegree =
      Module.finrank F (LinearMap.ker fMulW) := by
    rw [eKerDS.finrank_eq, Module.finrank_pi_fintype]
    have hdim : ∀ i : Fin m, Module.finrank F (LinearMap.ker (fMulQ i)) =
        if e i = 0 then 0 else f.natDegree := fun i => q45 hf_monic (e i)
    simp_rw [hdim, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul]
  rw [hcard_hom, ← hcnt, Nat.mul_div_cancel _ hf_irr.natDegree_pos]

/-- Helper 3 for `q49`: cardinality of `W' →ₗ[F[X]] (q12 f d 1 ⧸ V₀)`. -/
private lemma q47 [Fintype F] {f : F[X]} (hf_monic : f.Monic)
    (hf_irr : Irreducible f) (d b : ℕ)
    (W' : Submodule F[X] (q12 f d (b + 1)))
    (V₀ : Submodule F[X] (q12 f d 1)) :
    Nat.card (W' →ₗ[F[X]] (q12 f d 1 ⧸ V₀)) =
      (Fintype.card F ^ f.natDegree) ^
        ((Module.finrank F (q29 f d b W') / f.natDegree) *
          (d - Module.finrank F V₀ / f.natDegree)) := by
  classical
  have _ : Finite (q11 f (b + 1)) := (q28 hf_monic (b + 1)).1
  have _ : Finite (q11 f 1) := (q28 hf_monic 1).1
  have _ : Finite W' := Subtype.finite
  let U := q12 f d 1 ⧸ V₀
  have _ : Finite U := Finite.of_surjective _ (Submodule.Quotient.mk_surjective V₀)
  have hf_kill_U : ∀ u : U, f • u = 0 := by
    intro u
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective V₀ u
    rw [← Submodule.Quotient.mk_smul]
    have hfv : f • v = 0 := by
      ext i
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (v i)
      rw [Pi.smul_apply, ← hr]
      change Ideal.Quotient.mk (Ideal.span ({f ^ 1} : Set F[X])) (f * r) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, pow_one, Ideal.mem_span_singleton]
      exact ⟨r, rfl⟩
    rw [hfv, Submodule.Quotient.mk_zero]
  have hW'tor : Module.IsTorsion' W' (Submonoid.powers f) := by
    intro w
    refine ⟨⟨f ^ (b + 1), ⟨b + 1, rfl⟩⟩, ?_⟩
    apply Subtype.ext; ext i
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (w.1 i)
    change Ideal.Quotient.mk (Ideal.span ({f ^ (b + 1)} : Set F[X])) (f ^ (b + 1)) * w.1 i = 0
    rw [← hr, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨r, rfl⟩
  rw [q46 hf_monic hf_irr hf_kill_U hW'tor]
  let fMulW : W' →ₗ[F] W' := (LinearMap.lsmul F[X] W' f).restrictScalars F
  have eKerSoc : q29 f d b W' ≃ LinearMap.ker fMulW :=
    Equiv.ofBijective
      (fun v =>
        ⟨⟨q16 f d b v.1, v.2⟩,
          Subtype.ext ((q24 hf_monic.ne_zero d b _).mpr ⟨v.1, rfl⟩)⟩)
      ⟨fun u v huv => Subtype.ext (q22 hf_monic.ne_zero d b
          (congrArg (fun z => z.1.1) huv)),
       fun ⟨⟨x, hxW'⟩, hxker⟩ => by
         obtain ⟨v, rfl⟩ := (q24 hf_monic.ne_zero d b x).mp
           (congrArg Subtype.val hxker)
         exact ⟨⟨v, hxW'⟩, rfl⟩⟩
  have hfinrank_soc : Module.finrank F (LinearMap.ker fMulW) = Module.finrank F (q29 f d b W') := by
    let _ : Fintype (q29 f d b W') := Fintype.ofFinite _
    let _ : Fintype (LinearMap.ker fMulW) := Fintype.ofFinite _
    apply Nat.pow_right_injective (Fintype.one_lt_card (α := F))
    dsimp only
    rw [← Module.card_eq_pow_finrank (K := F) (V := LinearMap.ker fMulW),
      ← Module.card_eq_pow_finrank (K := F) (V := q29 f d b W'),
      ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact (Nat.card_congr eKerSoc).symm
  rw [hfinrank_soc]
  -- Compute Nat.card U = (card F ^ f.natDegree) ^ (d - finrank F V₀ / f.natDegree) via Lagrange
  have hdeg_pos : 0 < f.natDegree := hf_irr.natDegree_pos
  have ⟨hV0_dvd, hV0_le⟩ := (q33 hf_monic hf_irr d).1 V₀
  have hcard_amb : Nat.card (q12 f d 1) = (Fintype.card F ^ f.natDegree) ^ d := by
    let _ : Fintype (q11 f 1) := Fintype.ofFinite _
    rw [Nat.card_pi, Finset.prod_const, Finset.card_fin, Nat.card_eq_fintype_card,
      Module.card_eq_pow_finrank (K := F) (V := q11 f 1), q27 hf_monic]
  have hcard_V0 : Nat.card V₀ = (Fintype.card F ^ f.natDegree) ^ (Module.finrank F V₀ / f.natDegree) := by
    let _ : Fintype V₀ := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card (α := V₀), Module.card_eq_pow_finrank (K := F) (V := V₀),
      ← pow_mul, Nat.mul_div_cancel' hV0_dvd]
  have hmul_card : Nat.card U * Nat.card V₀ = Nat.card (q12 f d 1) := by
    rw [mul_comm]
    exact (Submodule.card_eq_card_quotient_mul_card V₀).symm
  have hcard_U : Nat.card U = (Fintype.card F ^ f.natDegree) ^ (d - Module.finrank F V₀ / f.natDegree) := by
    have hpos : 0 < Nat.card V₀ := by
      rw [hcard_V0]; exact pow_pos (pow_pos Fintype.card_pos _) _
    apply mul_right_cancel₀ hpos.ne'
    rw [hmul_card, hcard_amb, hcard_V0, ← pow_add, Nat.sub_add_cancel hV0_le]
  rw [hcard_U, ← pow_mul, mul_comm]

/-- General cardinality reduction: given a section `s₀`, lifts `W` with `π(W) = W'` and
`ι⁻¹(W) = V₀` have the same cardinality as `W' →ₗ[R] (K ⧸ V₀)`. -/
private lemma q48 {R M N K : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup K] [Module R K]
    (π : M →ₗ[R] N) (ι : K →ₗ[R] M)
    (hι : Function.Injective ι) (hker : LinearMap.range ι = LinearMap.ker π)
    (W' : Submodule R N) (V₀ : Submodule R K)
    (hSP_ker : (V₀.map ι).comap (W'.comap π).subtype ≤
      LinearMap.ker (LinearMap.codRestrict W' (π.domRestrict (W'.comap π)) fun x => x.2))
    (hs₀_ex : ∃ s₀ : W' →ₗ[R] ((W'.comap π) ⧸ (V₀.map ι).comap (W'.comap π).subtype),
      (((V₀.map ι).comap (W'.comap π).subtype).liftQ
        (LinearMap.codRestrict W' (π.domRestrict (W'.comap π)) fun x => x.2) hSP_ker).comp s₀ =
        LinearMap.id) :
    Nat.card { W : Submodule R M // W.map π = W' ∧ W.comap ι = V₀ } =
      Nat.card (W' →ₗ[R] (K ⧸ V₀)) := by
  let P : Submodule R M := W'.comap π
  let S : Submodule R M := V₀.map ι
  let S_in_P : Submodule R P := S.comap P.subtype
  let pP : P →ₗ[R] W' := LinearMap.codRestrict W' (π.domRestrict P) fun x => x.2
  let pE : (P ⧸ S_in_P) →ₗ[R] W' := S_in_P.liftQ pP hSP_ker
  have hπ_ι : ∀ v : K, π (ι v) = 0 := fun v => by
    have : ι v ∈ LinearMap.ker π := by rw [← hker]; exact ⟨v, rfl⟩
    exact LinearMap.mem_ker.mp this
  obtain ⟨eLiftSec⟩ := q42 π ι hι hker W' V₀ hSP_ker
  obtain ⟨s₀, hs₀⟩ := hs₀_ex
  have eSecHom : { s : W' →ₗ[R] (P ⧸ S_in_P) // pE.comp s = LinearMap.id } ≃
      (W' →ₗ[R] LinearMap.ker pE) :=
    { toFun := fun ⟨s, hs⟩ =>
        LinearMap.codRestrict (LinearMap.ker pE) (s - s₀) fun w => by
          rw [LinearMap.mem_ker, LinearMap.sub_apply, map_sub]
          have h1 := LinearMap.congr_fun hs w
          have h2 := LinearMap.congr_fun hs₀ w
          simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_apply] at h1 h2
          rw [h1, h2, sub_self]
      invFun := fun ψ =>
        ⟨s₀ + (LinearMap.ker pE).subtype.comp ψ, LinearMap.ext fun w => by
          simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.add_apply,
            Submodule.coe_subtype, map_add, LinearMap.id_apply]
          have h0 : pE (ψ w).1 = 0 := (ψ w).2
          have h2 := LinearMap.congr_fun hs₀ w
          simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_apply] at h2
          rw [h0, add_zero, h2]⟩
      left_inv := fun ⟨s, _⟩ => by apply Subtype.ext; ext w; simp
      right_inv := fun ψ => by ext w; simp }
  let ιP : K →ₗ[R] P :=
    LinearMap.codRestrict P ι fun v => by
      change π (ι v) ∈ W'
      rw [hπ_ι v]; exact W'.zero_mem
  let ιKer : K →ₗ[R] LinearMap.ker pE :=
    LinearMap.codRestrict (LinearMap.ker pE) (S_in_P.mkQ.comp ιP) fun v => by
      rw [LinearMap.mem_ker]; apply Subtype.ext
      exact hπ_ι v
  have hιKer_ker : LinearMap.ker ιKer = V₀ := by
    ext v
    constructor
    · intro hv
      have h0 : (Submodule.Quotient.mk (ιP v) : P ⧸ S_in_P) = 0 := congrArg Subtype.val hv
      have hmem : ιP v ∈ S_in_P := (Submodule.Quotient.mk_eq_zero S_in_P).mp h0
      obtain ⟨v', hv', hvEq⟩ := hmem
      have := hι hvEq
      rwa [← this]
    · intro hv
      rw [LinearMap.mem_ker]
      apply Subtype.ext
      exact (Submodule.Quotient.mk_eq_zero S_in_P).mpr ⟨v, hv, rfl⟩
  have hιKer_surj : Function.Surjective ιKer := by
    rintro ⟨z, hz⟩
    obtain ⟨⟨x, hxP⟩, rfl⟩ := Submodule.Quotient.mk_surjective S_in_P z
    have hkerx : π x = 0 := congrArg Subtype.val hz
    have hmem : x ∈ LinearMap.range ι := by rw [hker]; exact hkerx
    obtain ⟨v, rfl⟩ := hmem
    exact ⟨v, Subtype.ext rfl⟩
  let eKerU : (K ⧸ V₀) ≃ₗ[R] LinearMap.ker pE :=
    (Submodule.quotEquivOfEq V₀ (LinearMap.ker ιKer) hιKer_ker.symm).trans
      (ιKer.quotKerEquivOfSurjective hιKer_surj)
  have eHomCongr : (W' →ₗ[R] LinearMap.ker pE) ≃ (W' →ₗ[R] (K ⧸ V₀)) :=
    { toFun := fun ψ => eKerU.symm.toLinearMap.comp ψ
      invFun := fun φ => eKerU.toLinearMap.comp φ
      left_inv := fun ψ => LinearMap.ext fun w => eKerU.apply_symm_apply (ψ w)
      right_inv := fun φ => LinearMap.ext fun w => eKerU.symm_apply_apply (φ w) }
  exact Nat.card_congr (eLiftSec.trans (eSecHom.trans eHomCongr))

/-- Number of lifts `W ≤ (F[X]/(f^(b+2)))^d` with given projection `W'` and socle `V₀ ≥ socle(W')`. -/
lemma q49 [Fintype F] {f : F[X]} (hf_monic : f.Monic) (hf_irr : Irreducible f)
    (d b : ℕ) (W' : Submodule F[X] (q12 f d (b + 1)))
    (V₀ : Submodule F[X] (q12 f d 1)) (hle : q29 f d b W' ≤ V₀) :
    Nat.card { W : Submodule F[X] (q12 f d (b + 1 + 1)) //
        W.map (q13 f d (b + 1)) = W' ∧ q29 f d (b + 1) W = V₀ } =
      (Fintype.card F ^ f.natDegree) ^
        ((Module.finrank F (q29 f d b W') / f.natDegree) *
          (d - Module.finrank F V₀ / f.natDegree)) := by
  change Nat.card { W : Submodule F[X] (q12 f d (b + 1 + 1)) //
      W.map (q13 f d (b + 1)) = W' ∧ W.comap (q16 f d (b + 1)) = V₀ } = _
  rw [q48 (q13 f d (b + 1)) (q16 f d (b + 1))
    (q22 hf_monic.ne_zero d (b + 1)) (q23 f d (b + 1))
    W' V₀ (q40 f d b W' V₀)
    (q44 hf_monic hf_irr d b W' V₀ hle)]
  exact q47 hf_monic hf_irr d b W' V₀

/-- Telescoping identity for `q`-binomial products along an antitone sequence `t : Fin (b+1) → Fin (d+1)`. -/
lemma q50 {Q d : ℕ} (hQ : 1 < Q) :
    ∀ (b : ℕ) (t : Fin (b + 1) → Fin (d + 1)), Antitone t →
      qBinom Q d (t 0).val *
        (∏ j : Fin b, qBinom Q (t j.castSucc).val (t j.succ).val) =
      ∏ j : Fin (b + 1),
        let next : ℕ := if h : j.val + 1 < b + 1 then (t ⟨j.val + 1, h⟩).val else 0
        qBinom Q (d - next) ((t j).val - next)
  | 0, t, _ => by
    simp
  | b + 1, t, ht => by
    let t' : Fin (b + 1) → Fin (d + 1) := fun j => t j.succ
    have ht' : Antitone t' := fun i j hij => ht (Fin.succ_le_succ_iff.mpr hij)
    have h01 : (t' 0).val ≤ (t 0).val := by
      have : (0 : Fin (b + 1 + 1)) ≤ (0 : Fin (b + 1)).succ := Fin.zero_le _
      exact ht this
    have h0d : (t 0).val ≤ d := Nat.lt_succ_iff.mp (t 0).isLt
    rw [Fin.prod_univ_succ (f := fun j : Fin (b + 1) => qBinom Q (t j.castSucc).val (t j.succ).val)]
    have hstep : qBinom Q d (t 0).val * qBinom Q (t 0).val (t' 0).val =
        qBinom Q (d - (t' 0).val) ((t 0).val - (t' 0).val) * qBinom Q d (t' 0).val := by
      rw [q8 Q d (t 0).val (t' 0).val hQ h01 h0d, mul_comm]
    have hLHS : qBinom Q d (t 0).val *
        (qBinom Q (t (0 : Fin (b + 1)).castSucc).val (t (0 : Fin (b + 1)).succ).val *
          ∏ j : Fin b, qBinom Q (t j.succ.castSucc).val (t j.succ.succ).val) =
        qBinom Q (d - (t' 0).val) ((t 0).val - (t' 0).val) *
          (qBinom Q d (t' 0).val * ∏ j : Fin b, qBinom Q (t' j.castSucc).val (t' j.succ).val) := by
      have hcast0 : (0 : Fin (b + 1)).castSucc = (0 : Fin (b + 1 + 1)) := rfl
      have hsucc0 : (0 : Fin (b + 1)).succ = (0 : Fin (b + 1)).succ := rfl
      have htail : ∀ j : Fin b, t j.succ.castSucc = t' j.castSucc := fun j => rfl
      simp_rw [hcast0, htail]
      calc qBinom Q d (t 0).val * (qBinom Q (t 0).val (t' 0).val *
              ∏ j : Fin b, qBinom Q (t' j.castSucc).val (t' j.succ).val)
          = (qBinom Q d (t 0).val * qBinom Q (t 0).val (t' 0).val) *
              ∏ j : Fin b, qBinom Q (t' j.castSucc).val (t' j.succ).val := by ring
        _ = _ := by rw [hstep]; ring
    rw [hLHS, q50 hQ b t' ht']
    conv_rhs => rw [Fin.prod_univ_succ]
    refine congrArg₂ (· * ·) ?_ ?_
    · have hlt : (0 : Fin (b + 1 + 1)).val + 1 < b + 1 + 1 := by simp
      simp only [hlt, ↓reduceDIte]
      rfl
    · refine Finset.prod_congr rfl fun j _ => ?_
      have hiff : j.succ.val + 1 < b + 1 + 1 ↔ j.val + 1 < b + 1 := by
        simp only [Fin.val_succ]; omega
      by_cases hj : j.val + 1 < b + 1
      · have hj' : j.succ.val + 1 < b + 1 + 1 := hiff.mpr hj
        simp only [hj, hj', ↓reduceDIte]
        rfl
      · have hj' : ¬ (j.succ.val + 1 < b + 1 + 1) := fun h => hj (hiff.mp h)
        simp only [hj, hj', ↓reduceDIte]
        rfl

/-- Generating polynomial `∑_{W ∈ S} X^(finrank F W)` for a finite set `S` of `F[X]`-submodules
of an `F`-vector space `M`. Uses `Set.Finite` (in `Prop`) to avoid `Fintype` instance diamonds. -/
noncomputable def q51 (F : Type*) [Field F] {M : Type*} [AddCommGroup M]
    [Module F M] [Module F[X] M] [IsScalarTower F F[X] M] (S : Set (Submodule F[X] M)) : Polynomial ℕ :=
  open Classical in
  if h : S.Finite then
    ∑ W ∈ h.toFinset, (Polynomial.X : Polynomial ℕ) ^ Module.finrank F W
  else 0

lemma q52 {F : Type*} [Field F] {M : Type*} [AddCommGroup M]
    [Module F M] [Module F[X] M] [IsScalarTower F F[X] M] {S : Set (Submodule F[X] M)} (hS : S.Finite) :
    q51 F S = ∑ W ∈ hS.toFinset, (Polynomial.X : Polynomial ℕ) ^ Module.finrank F W := by
  classical
  unfold q51
  rw [dif_pos hS]

/-- Combinatorial generating polynomial `G_{d, b+1}(Q, δ; c₀)` for antitone tuples
`t : Fin (b+1) → Fin (d+1)` starting at `t 0 = c₀`. -/
noncomputable def q53 (d b Q δ c₀ : ℕ) : Polynomial ℕ :=
  open Classical in
  ∑ t ∈ Finset.univ.filter (fun t : Fin (b + 1) → Fin (d + 1) => Antitone t ∧ (t 0).val = c₀),
    Polynomial.C
      (∏ j : Fin b,
        Q ^ ((t j.succ).val * (d - (t j.castSucc).val)) *
          qBinom Q (t j.castSucc).val (t j.succ).val) *
    (Polynomial.X : Polynomial ℕ) ^ (δ * ∑ j : Fin (b + 1), (t j).val)

lemma q54 (d Q δ c₀ : ℕ) (hc₀ : c₀ ≤ d) :
    q53 d 0 Q δ c₀ = (Polynomial.X : Polynomial ℕ) ^ (δ * c₀) := by
  classical
  unfold q53
  let t₀ : Fin 1 → Fin (d + 1) := fun _ => ⟨c₀, Nat.lt_succ_of_le hc₀⟩
  have hfilt : Finset.univ.filter (fun t : Fin 1 → Fin (d + 1) => Antitone t ∧ (t 0).val = c₀) =
      {t₀} := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro ⟨_, h0⟩; funext i; rw [Subsingleton.elim i 0]; exact Fin.ext h0
    · rintro rfl; exact ⟨fun _ _ _ => le_of_eq (by simp [t₀]), rfl⟩
  rw [hfilt, Finset.sum_singleton]
  simp [t₀]

lemma q55 (d b Q δ c₀ : ℕ) (hc₀ : c₀ ≤ d) :
    q53 d (b + 1) Q δ c₀ =
      ∑ c₁ ∈ Finset.range (c₀ + 1),
        Polynomial.C (Q ^ (c₁ * (d - c₀)) * qBinom Q c₀ c₁) *
          (Polynomial.X : Polynomial ℕ) ^ (δ * c₀) * q53 d b Q δ c₁ := by
  classical
  unfold q53
  conv_rhs => arg 2; ext c₁; rw [Finset.mul_sum]
  rw [Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun t => ⟨(t (0 : Fin (b + 1)).succ).val, fun j => t j.succ⟩)
    (fun p => Fin.cons ⟨c₀, Nat.lt_succ_of_le hc₀⟩ p.2)
    ?_ ?_ ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, fun i j hij => ht.1 (Fin.succ_le_succ_iff.mpr hij), trivial⟩
    have h01 : (t (0 : Fin (b + 1)).succ).val ≤ (t 0).val := ht.1 (Fin.zero_le _)
    omega
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, rfl⟩
    intro i j hij
    revert hij
    refine Fin.cases ?_ (fun i' => ?_) i
    · refine Fin.cases (fun _ => le_refl _) (fun j' _ => ?_) j
      · simp only [Fin.cons_zero, Fin.cons_succ]
        have h1 : (p.2 j').val ≤ (p.2 0).val := hp.2.1 (Fin.zero_le j')
        show (p.2 j').val ≤ c₀
        omega
    · refine Fin.cases (fun h => absurd h (by simp)) (fun j' h => ?_) j
      · simp only [Fin.cons_succ]
        exact hp.2.1 (Fin.succ_le_succ_iff.mp h)
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    funext i
    refine Fin.cases ?_ (fun j => by simp) i
    simp only [Fin.cons_zero]
    exact Fin.ext ht.2.symm
  · rintro ⟨c₁, t'⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact Sigma.ext (by simpa using hp.2.2) (heq_of_eq (by funext j; simp))
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ, ht.2]
    have hcast0 : (0 : Fin (b + 1)).castSucc = 0 := rfl
    rw [hcast0, ht.2, mul_add, pow_add, map_mul]
    have h1 : ∀ j : Fin b, t j.succ.castSucc = t j.castSucc.succ := fun _ => rfl
    simp_rw [h1]
    ring

lemma q56 {d b Q δ : ℕ} (hQ : 1 < Q) :
    (∑ c₀ ∈ Finset.range (d + 1), Polynomial.C (qBinom Q d c₀) * q53 d b Q δ c₀) =
      (chainSubmodulePoly d (b + 1) Q).comp ((Polynomial.X : Polynomial ℕ) ^ δ) := by
  classical
  unfold q53
  conv_lhs => arg 2; ext c₀; rw [Finset.mul_sum]
  have hcollapse := Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ.filter (fun t : Fin (b + 1) → Fin (d + 1) => Antitone t))
    (t := Finset.range (d + 1))
    (g := fun t => (t 0).val)
    (f := fun t =>
      Polynomial.C (qBinom Q d (t 0).val) *
        (Polynomial.C
          (∏ j : Fin b,
            Q ^ ((t j.succ).val * (d - (t j.castSucc).val)) *
              qBinom Q (t j.castSucc).val (t j.succ).val) *
        (Polynomial.X : Polynomial ℕ) ^ (δ * ∑ j : Fin (b + 1), (t j).val)))
    (fun t _ => Finset.mem_range.mpr (t 0).isLt)
  have hLHS :
      (∑ c₀ ∈ Finset.range (d + 1),
        ∑ t ∈ Finset.univ.filter (fun t : Fin (b + 1) → Fin (d + 1) => Antitone t ∧ (t 0).val = c₀),
          Polynomial.C (qBinom Q d c₀) *
            (Polynomial.C
              (∏ j : Fin b,
                Q ^ ((t j.succ).val * (d - (t j.castSucc).val)) *
                  qBinom Q (t j.castSucc).val (t j.succ).val) *
            (Polynomial.X : Polynomial ℕ) ^ (δ * ∑ j : Fin (b + 1), (t j).val))) =
      ∑ t ∈ Finset.univ.filter (fun t : Fin (b + 1) → Fin (d + 1) => Antitone t),
        Polynomial.C (qBinom Q d (t 0).val) *
          (Polynomial.C
            (∏ j : Fin b,
              Q ^ ((t j.succ).val * (d - (t j.castSucc).val)) *
                qBinom Q (t j.castSucc).val (t j.succ).val) *
          (Polynomial.X : Polynomial ℕ) ^ (δ * ∑ j : Fin (b + 1), (t j).val)) := by
    rw [← hcollapse]
    refine Finset.sum_congr rfl fun c₀ _ => ?_
    have hfeq :
        Finset.univ.filter (fun t : Fin (b + 1) → Fin (d + 1) => Antitone t ∧ (t 0).val = c₀) =
        (Finset.univ.filter (fun t : Fin (b + 1) → Fin (d + 1) => Antitone t)).filter
          (fun t => (t 0).val = c₀) := by ext t; simp
    rw [hfeq]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [(Finset.mem_filter.mp ht).2]
  rw [hLHS]
  unfold chainSubmodulePoly
  rw [Polynomial.sum_comp]
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht_anti : Antitone t := (Finset.mem_filter.mp ht).2
  rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_pow_comp, ← pow_mul, ← mul_assoc, ← map_mul]
  congr 2
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have hQprod :
      (∏ j : Fin b, Q ^ ((t j.succ).val * (d - (t j.castSucc).val))) =
      ∏ j : Fin (b + 1),
        Q ^ ((if h : j.val + 1 < b + 1 then (t ⟨j.val + 1, h⟩).val else 0) * (d - (t j).val)) := by
    rw [Fin.prod_univ_castSucc]
    have hlast : ¬ ((Fin.last b).val + 1 < b + 1) := by simp
    simp only [hlast, ↓reduceDIte, zero_mul, pow_zero, mul_one]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hj : j.castSucc.val + 1 < b + 1 := by simp [j.isLt]
    simp only [hj, ↓reduceDIte]
    rfl
  rw [← mul_assoc, mul_comm (qBinom Q d (t 0).val), mul_assoc,
    q50 hQ b t ht_anti, hQprod]

lemma q57 [Fintype F] {f : F[X]} (hf_monic : f.Monic) (hf_irr : Irreducible f)
    (d c₀ : ℕ) :
    Nat.card { V₀ : Submodule F[X] (q12 f d 1) // Module.finrank F V₀ / f.natDegree = c₀ } =
      qBinom (Fintype.card F ^ f.natDegree) d c₀ :=
  (q33 hf_monic hf_irr d).2.1 c₀

lemma q58 [Fintype F] {f : F[X]} (hf_monic : f.Monic) (hf_irr : Irreducible f)
    (d : ℕ) (V₀ : Submodule F[X] (q12 f d 1)) (c₁ : ℕ) :
    Nat.card { V₁ : Submodule F[X] (q12 f d 1) //
        V₁ ≤ V₀ ∧ Module.finrank F V₁ / f.natDegree = c₁ } =
      qBinom (Fintype.card F ^ f.natDegree) (Module.finrank F V₀ / f.natDegree) c₁ :=
  (q33 hf_monic hf_irr d).2.2 V₀ c₁

/-- Abstract combinatorial fiber-summation step for `q60`, free of
`q12`/`q11` instances so kernel checking is instant. -/
private lemma q59 {A B C : Type*} [Finite A] [Finite B] [Finite C]
    (d b Q δ : ℕ) (proj : A → B) (socA : A → C) (socB : B → C)
    (leC : C → C → Prop) (dimA : A → ℕ) (dimB : B → ℕ) (rkC : C → ℕ) (V₀ : C)
    (hV0_le : rkC V₀ ≤ d)
    (hproj_le : ∀ W : A, socA W = V₀ → leC (socB (proj W)) V₀)
    (hdim : ∀ W : A, socA W = V₀ → dimA W = dimB (proj W) + δ * rkC V₀)
    (hlift : ∀ W' : B, leC (socB W') V₀ →
      Nat.card { W : A // proj W = W' ∧ socA W = V₀ } = Q ^ (rkC (socB W') * (d - rkC V₀)))
    (hih : ∀ V₁ : C,
      (∑ W' ∈ (Set.toFinite { W' : B | socB W' = V₁ }).toFinset,
        (Polynomial.X : Polynomial ℕ) ^ dimB W') = q53 d b Q δ (rkC V₁))
    (hrk_mono : ∀ V₁ : C, leC V₁ V₀ → rkC V₁ ≤ rkC V₀)
    (hcardV : ∀ c₁ : ℕ,
      Nat.card { V₁ : C // leC V₁ V₀ ∧ rkC V₁ = c₁ } = qBinom Q (rkC V₀) c₁) :
    (∑ W ∈ (Set.toFinite { W : A | socA W = V₀ }).toFinset,
      (Polynomial.X : Polynomial ℕ) ^ dimA W) =
      q53 d (b + 1) Q δ (rkC V₀) := by
  classical
  set c₀ := rkC V₀
  have hFin2 : ({ W : A | socA W = V₀ }).Finite := Set.toFinite _
  have hFin1 : ({ W' : B | leC (socB W') V₀ }).Finite := Set.toFinite _
  have hFinV : ({ V₁ : C | leC V₁ V₀ }).Finite := Set.toFinite _
  rw [q55 d b Q δ c₀ hV0_le]
  have hpart1 := Finset.sum_fiberwise_of_maps_to
    (s := hFin2.toFinset) (t := hFin1.toFinset)
    (g := proj) (f := fun W => (Polynomial.X : Polynomial ℕ) ^ dimA W)
    (fun W hW => by
      rw [Set.Finite.mem_toFinset] at hW ⊢
      exact hproj_le W hW)
  rw [← hpart1]
  have hstep1 :
      (∑ W' ∈ hFin1.toFinset,
        ∑ W ∈ hFin2.toFinset.filter (fun W => proj W = W'),
          (Polynomial.X : Polynomial ℕ) ^ dimA W) =
      ∑ W' ∈ hFin1.toFinset,
        Polynomial.C (Q ^ (rkC (socB W') * (d - c₀))) *
          (Polynomial.X : Polynomial ℕ) ^ (dimB W' + δ * c₀) := by
    refine Finset.sum_congr rfl fun W' hW' => ?_
    have hle : leC (socB W') V₀ := (Set.Finite.mem_toFinset hFin1).mp hW'
    have hconst : ∀ W ∈ hFin2.toFinset.filter (fun W => proj W = W'),
        (Polynomial.X : Polynomial ℕ) ^ dimA W =
          (Polynomial.X : Polynomial ℕ) ^ (dimB W' + δ * c₀) := by
      intro W hW
      rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hW
      rw [hdim W hW.1, hW.2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, ← C_eq_natCast]
    congr 2
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    have e : { W // W ∈ hFin2.toFinset.filter (fun W => proj W = W') } ≃
        { W : A // proj W = W' ∧ socA W = V₀ } :=
      { toFun := fun ⟨W, hW⟩ => by
          rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hW; exact ⟨W, hW.2, hW.1⟩
        invFun := fun ⟨W, h1, h2⟩ =>
          ⟨W, by rw [Finset.mem_filter, Set.Finite.mem_toFinset]; exact ⟨h2, h1⟩⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    rw [Nat.card_congr e]
    exact hlift W' hle
  rw [hstep1]
  have hpart2 := Finset.sum_fiberwise_of_maps_to
    (s := hFin1.toFinset) (t := hFinV.toFinset)
    (g := socB)
    (f := fun W' =>
      Polynomial.C (Q ^ (rkC (socB W') * (d - c₀))) *
        (Polynomial.X : Polynomial ℕ) ^ (dimB W' + δ * c₀))
    (fun W' hW' => by rw [Set.Finite.mem_toFinset] at hW' ⊢; exact hW')
  rw [← hpart2]
  have hstep2 :
      (∑ V₁ ∈ hFinV.toFinset,
        ∑ W' ∈ hFin1.toFinset.filter (fun W' => socB W' = V₁),
          Polynomial.C (Q ^ (rkC (socB W') * (d - c₀))) *
            (Polynomial.X : Polynomial ℕ) ^ (dimB W' + δ * c₀)) =
      ∑ V₁ ∈ hFinV.toFinset,
        Polynomial.C (Q ^ (rkC V₁ * (d - c₀))) *
          (Polynomial.X : Polynomial ℕ) ^ (δ * c₀) *
          q53 d b Q δ (rkC V₁) := by
    refine Finset.sum_congr rfl fun V₁ hV₁ => ?_
    have hle : leC V₁ V₀ := (Set.Finite.mem_toFinset hFinV).mp hV₁
    have hFinV1 : ({ W' : B | socB W' = V₁ }).Finite := Set.toFinite _
    have hfilt : hFin1.toFinset.filter (fun W' => socB W' = V₁) = hFinV1.toFinset := by
      ext W'; simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hle, h⟩⟩
    rw [hfilt]
    have hrew : ∀ W' ∈ hFinV1.toFinset,
        Polynomial.C (Q ^ (rkC (socB W') * (d - c₀))) *
          (Polynomial.X : Polynomial ℕ) ^ (dimB W' + δ * c₀) =
        (Polynomial.C (Q ^ (rkC V₁ * (d - c₀))) *
          (Polynomial.X : Polynomial ℕ) ^ (δ * c₀)) *
          (Polynomial.X : Polynomial ℕ) ^ dimB W' := by
      intro W' hW'
      have hEq : socB W' = V₁ := (Set.Finite.mem_toFinset hFinV1).mp hW'
      rw [hEq, pow_add]; ring
    rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum, hih V₁]
  rw [hstep2]
  have hpart3 := Finset.sum_fiberwise_of_maps_to
    (s := hFinV.toFinset) (t := Finset.range (c₀ + 1))
    (g := rkC)
    (f := fun V₁ =>
      Polynomial.C (Q ^ (rkC V₁ * (d - c₀))) *
        (Polynomial.X : Polynomial ℕ) ^ (δ * c₀) *
        q53 d b Q δ (rkC V₁))
    (fun V₁ hV₁ => by
      rw [Finset.mem_range, Nat.lt_succ_iff]
      exact hrk_mono V₁ ((Set.Finite.mem_toFinset hFinV).mp hV₁))
  rw [← hpart3]
  refine Finset.sum_congr rfl fun c₁ _ => ?_
  have hconst : ∀ V₁ ∈ hFinV.toFinset.filter (fun V₁ => rkC V₁ = c₁),
      Polynomial.C (Q ^ (rkC V₁ * (d - c₀))) *
        (Polynomial.X : Polynomial ℕ) ^ (δ * c₀) *
        q53 d b Q δ (rkC V₁) =
      Polynomial.C (Q ^ (c₁ * (d - c₀))) * (Polynomial.X : Polynomial ℕ) ^ (δ * c₀) *
        q53 d b Q δ c₁ := by
    intro V₁ hV₁; rw [(Finset.mem_filter.mp hV₁).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, ← C_eq_natCast]
  have hcardV1 : (hFinV.toFinset.filter (fun V₁ => rkC V₁ = c₁)).card = qBinom Q c₀ c₁ := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    have e : { V₁ // V₁ ∈ hFinV.toFinset.filter (fun V₁ => rkC V₁ = c₁) } ≃
        { V₁ : C // leC V₁ V₀ ∧ rkC V₁ = c₁ } :=
      { toFun := fun ⟨V₁, hV₁⟩ => by
          rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hV₁; exact ⟨V₁, hV₁.1, hV₁.2⟩
        invFun := fun ⟨V₁, h1, h2⟩ =>
          ⟨V₁, by rw [Finset.mem_filter, Set.Finite.mem_toFinset]; exact ⟨h1, h2⟩⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    rw [Nat.card_congr e]
    exact hcardV c₁
  rw [hcardV1, map_mul]
  simp only [Nat.cast_id]
  ring

/-- Generating polynomial of submodules of `(F[X]/(f^(b+1)))^d` with fixed socle `V₀`. -/
lemma q60 [Fintype F] {f : F[X]} (hf_monic : f.Monic) (hf_irr : Irreducible f)
    (d : ℕ) :
    ∀ (b : ℕ) (V₀ : Submodule F[X] (q12 f d 1)),
      q51 F { W : Submodule F[X] (q12 f d (b + 1)) | q29 f d b W = V₀ } =
        q53 d b (Fintype.card F ^ f.natDegree) f.natDegree
          (Module.finrank F V₀ / f.natDegree) := by
  classical
  intro b
  induction b with
  | zero =>
    intro V₀
    have ⟨hdvd, hV0_le⟩ := (q33 hf_monic hf_irr d).1 V₀
    have hV0_dim : Module.finrank F V₀ = f.natDegree * (Module.finrank F V₀ / f.natDegree) :=
      (Nat.mul_div_cancel' hdvd).symm
    have hS : { W : Submodule F[X] (q12 f d 1) | q29 f d 0 W = V₀ } = {V₀} := by
      ext W; simp [q30]
    rw [hS, q52 (Set.finite_singleton V₀), Set.Finite.toFinset_singleton,
      Finset.sum_singleton, q54 _ _ _ _ hV0_le, ← hV0_dim]
  | succ b ih =>
    intro V₀
    have ⟨hdvd, hV0_le⟩ := (q33 hf_monic hf_irr d).1 V₀
    have _ : Finite (q11 f (b + 1 + 1)) := (q28 hf_monic (b + 1 + 1)).1
    have _ : Finite (q11 f (b + 1)) := (q28 hf_monic (b + 1)).1
    have _ : Finite (q11 f 1) := (q28 hf_monic 1).1
    have hFin2 : ({ W : Submodule F[X] (q12 f d (b + 1 + 1)) | q29 f d (b + 1) W = V₀ }).Finite :=
      Set.toFinite _
    rw [q52 hFin2]
    exact q59 d b (Fintype.card F ^ f.natDegree) f.natDegree
      (fun W => W.map (q13 f d (b + 1))) (q29 f d (b + 1)) (q29 f d b)
      (· ≤ ·) (fun W => Module.finrank F W) (fun W' => Module.finrank F W')
      (fun V => Module.finrank F V / f.natDegree) V₀ hV0_le
      (fun W hW => by rw [← hW]; exact q31 f d b W)
      (fun W hW => by
        rw [q34 hf_monic d (b + 1) W, hW, Nat.mul_div_cancel' hdvd])
      (fun W' hle => q49 hf_monic hf_irr d b W' V₀ hle)
      (fun V₁ => by
        rw [← q52 (Set.toFinite _)]
        exact ih V₁)
      (fun V₁ hle => Nat.div_le_div_right (Submodule.finrank_mono (R := F)
        (s := V₁.restrictScalars F) (t := V₀.restrictScalars F) hle))
      (fun c₁ => q58 hf_monic hf_irr d V₀ c₁)

/-- Main theorem of Section 2: the generating polynomial counting all `F[X]`-submodules of
`(F[X]/(f^a))^d` by `F`-dimension equals `(chainSubmodulePoly d a (|F|^deg f)).comp (X ^ deg f)`. -/
lemma q61 [Fintype F] {f : F[X]} (hf_monic : f.Monic)
    (hf_irr : Irreducible f) (d a : ℕ) (ha : 0 < a) :
    q51 F (Set.univ : Set (Submodule F[X] (q12 f d a))) =
      (chainSubmodulePoly d a (Fintype.card F ^ f.natDegree)).comp
        ((Polynomial.X : Polynomial ℕ) ^ f.natDegree) := by
  classical
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  have hdeg_pos : 0 < f.natDegree := hf_irr.natDegree_pos
  have _ : Finite (q11 f (b + 1)) := (q28 hf_monic (b + 1)).1
  have _ : Finite (q11 f 1) := (q28 hf_monic 1).1
  set Q := Fintype.card F ^ f.natDegree
  set δ := f.natDegree
  have hQ : 1 < Q := one_lt_pow₀ Fintype.one_lt_card hdeg_pos.ne'
  have hFinAll : (Set.univ : Set (Submodule F[X] (q12 f d (b + 1)))).Finite := Set.toFinite _
  have hFinSoc : (Set.univ : Set (Submodule F[X] (q12 f d 1))).Finite := Set.toFinite _
  rw [q52 hFinAll, ← q56 (d := d) (b := b) (δ := δ) hQ]
  have hpart1 := Finset.sum_fiberwise_of_maps_to
    (s := hFinAll.toFinset) (t := hFinSoc.toFinset)
    (g := fun W => q29 f d b W)
    (f := fun W => (Polynomial.X : Polynomial ℕ) ^ Module.finrank F W)
    (fun _ _ => (Set.Finite.mem_toFinset hFinSoc).mpr trivial)
  rw [← hpart1]
  have hbySoc : ∀ V₀ ∈ hFinSoc.toFinset,
      (∑ W ∈ hFinAll.toFinset.filter (fun W => q29 f d b W = V₀),
        (Polynomial.X : Polynomial ℕ) ^ Module.finrank F W) =
      q53 d b Q δ (Module.finrank F V₀ / δ) := by
    intro V₀ _
    have hFV0 : ({ W : Submodule F[X] (q12 f d (b + 1)) | q29 f d b W = V₀ }).Finite :=
      Set.toFinite _
    have heq : hFinAll.toFinset.filter (fun W => q29 f d b W = V₀) = hFV0.toFinset := by
      ext W; simp
    rw [heq, ← q52 hFV0]
    exact q60 hf_monic hf_irr d b V₀
  rw [Finset.sum_congr rfl hbySoc]
  have hpart2 := Finset.sum_fiberwise_of_maps_to
    (s := hFinSoc.toFinset) (t := Finset.range (d + 1))
    (g := fun V₀ => Module.finrank F V₀ / δ)
    (f := fun V₀ => q53 d b Q δ (Module.finrank F V₀ / δ))
    (fun V₀ _ => by
      rw [Finset.mem_range, Nat.lt_succ_iff]
      exact ((q33 hf_monic hf_irr d).1 V₀).2)
  rw [← hpart2]
  refine Finset.sum_congr rfl fun c₀ _ => ?_
  have hconst : ∀ V₀ ∈ hFinSoc.toFinset.filter
        (fun (V₀ : Submodule F[X] (q12 f d 1)) => Module.finrank F V₀ / δ = c₀),
      q53 d b Q δ (Module.finrank F V₀ / δ) = q53 d b Q δ c₀ := by
    intro V₀ hV₀; rw [(Finset.mem_filter.mp hV₀).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, ← C_eq_natCast]
  congr 2
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  have e : { V₀ // V₀ ∈ hFinSoc.toFinset.filter
        (fun (V₀ : Submodule F[X] (q12 f d 1)) => Module.finrank F V₀ / δ = c₀) } ≃
      { V₀ : Submodule F[X] (q12 f d 1) // Module.finrank F V₀ / δ = c₀ } :=
    { toFun := fun ⟨V₀, hV₀⟩ => ⟨V₀, (Finset.mem_filter.mp hV₀).2⟩
      invFun := fun ⟨V₀, hV₀⟩ => ⟨V₀, by rw [Finset.mem_filter, Set.Finite.mem_toFinset]; exact ⟨trivial, hV₀⟩⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  rw [Nat.card_congr e]
  exact q57 hf_monic hf_irr d c₀

end ChainRing

/-! ## Section 3: Cyclic shift order, module isomorphism, CRT splitting, and exact fixed-point count -/

section FixedPoints

open Polynomial

/-- Coordinate formula for the `r`-th power of the cyclic shift when `r ≤ n`. -/
lemma q62 (F : Type*) [Field F] {n : ℕ} (hn : 0 < n) (ε : Fˣ) :
    ∀ (r : ℕ) (hr : r ≤ n) (v : Fin n → F) (i : Fin n),
      ((cyclicShiftLinearEquiv F hn ε) ^ r) v i =
        if h : i.val + r < n then v ⟨i.val + r, h⟩
        else (ε : F) * v ⟨i.val + r - n, by omega⟩
  | 0, _, v, i => by
    simp [i.isLt]
  | r + 1, hr, v, i => by
    rw [pow_succ']
    change (if h : i.val + 1 < n then ((cyclicShiftLinearEquiv F hn ε) ^ r) v ⟨i.val + 1, h⟩
      else (ε : F) * ((cyclicShiftLinearEquiv F hn ε) ^ r) v ⟨0, hn⟩) = _
    by_cases h1 : i.val + 1 < n
    · simp only [h1, ↓reduceDIte]
      rw [q62 F hn ε r (by omega)]
      by_cases h2 : i.val + (r + 1) < n
      · have h2' : i.val + 1 + r < n := by omega
        simp only [h2, h2', ↓reduceDIte]
        congr 1; exact Fin.ext (show i.val + 1 + r = i.val + (r + 1) by omega)
      · have h2' : ¬ (i.val + 1 + r < n) := by omega
        simp only [h2, h2', ↓reduceDIte]
        congr 2; exact Fin.ext (show i.val + 1 + r - n = i.val + (r + 1) - n by omega)
    · have hnot : ¬ (i.val + (r + 1) < n) := by omega
      simp only [h1, hnot, ↓reduceDIte]
      rw [q62 F hn ε r (by omega)]
      have h0r : (0 : ℕ) + r < n := by omega
      simp only [h0r, ↓reduceDIte]
      congr 2; exact Fin.ext (show 0 + r = i.val + (r + 1) - n by omega)

/-- The `n`-th power of the cyclic shift is scalar multiplication by `ε`. -/
lemma q63 (F : Type*) [Field F] {n : ℕ} (hn : 0 < n) (ε : Fˣ)
    (v : Fin n → F) :
    ((cyclicShiftLinearEquiv F hn ε) ^ n) v = (ε : F) • v := by
  ext i
  rw [q62 F hn ε n le_rfl v i]
  have hnot : ¬ (i.val + n < n) := by omega
  simp only [hnot, ↓reduceDIte, Pi.smul_apply, smul_eq_mul]
  congr 2
  exact Fin.ext (show i.val + n - n = i.val by omega)

/-- The `r`-th power of `cyclicShiftOnGr` acts by mapping subspaces under `T^r`. -/
lemma q64 (F : Type*) [Field F] (k : ℕ) {n : ℕ} (hn : 0 < n) (ε : Fˣ) :
    ∀ (r : ℕ) (W : Grassmannian F k n),
      (((cyclicShiftOnGr F k hn ε) ^ r) W).1 =
        W.1.map ((cyclicShiftLinearEquiv F hn ε) ^ r).toLinearMap
  | 0, W => by
    simp
  | r + 1, W => by
    rw [pow_succ', Equiv.Perm.mul_apply, pow_succ']
    change (((cyclicShiftOnGr F k hn ε) ^ r) W).1.map (cyclicShiftLinearEquiv F hn ε).toLinearMap = _
    rw [q64 F k hn ε r W, ← Submodule.map_comp]
    rfl

/-- The `n`-th power of `cyclicShiftOnGr` is the identity permutation. -/
lemma q65 (F : Type*) [Field F] (k : ℕ) {n : ℕ} (hn : 0 < n) (ε : Fˣ) :
    (cyclicShiftOnGr F k hn ε) ^ n = 1 := by
  ext W : 1
  apply Subtype.ext
  rw [q64 F k hn ε n W, Equiv.Perm.one_apply]
  ext x
  simp only [Submodule.mem_map, LinearEquiv.coe_coe, q63]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact W.1.smul_mem (ε : F) hw
  · intro hx
    refine ⟨((ε⁻¹ : Fˣ) : F) • x, W.1.smul_mem ((ε⁻¹ : Fˣ) : F) hx, ?_⟩
    rw [smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]

/-- For any permutation `σ` with `σ ^ n = 1`, `Fix(σ ^ r) = Fix(σ ^ gcd(r, n))`. -/
lemma q66 {α : Type*} [Fintype α] {n : ℕ} (σ : Equiv.Perm α)
    (hσn : σ ^ n = 1) (r : ℕ) :
    fixedPoints (σ ^ r) = fixedPoints (σ ^ Nat.gcd r n) := by
  have hpow_fix : ∀ (τ : Equiv.Perm α) (x : α), τ x = x → ∀ m : ℕ, (τ ^ m) x = x := by
    intro τ x hx m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hx]
  have hzpow_fix : ∀ (τ : Equiv.Perm α) (x : α), τ x = x → ∀ z : ℤ, (τ ^ z) x = x := by
    intro τ x hx z
    cases z with
    | ofNat m => simpa using hpow_fix τ x hx m
    | negSucc m =>
      rw [zpow_negSucc]
      have hinv : τ⁻¹ x = x := by
        calc τ⁻¹ x = τ⁻¹ (τ x) := by rw [hx]
          _ = x := by simp
      rw [← inv_pow]
      exact hpow_fix τ⁻¹ x hinv (m + 1)
  classical
  ext x
  simp only [fixedPoints, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hfix
    have hbez : (Nat.gcd r n : ℤ) = (r : ℤ) * Nat.gcdA r n + (n : ℤ) * Nat.gcdB r n :=
      Nat.gcd_eq_gcd_ab r n
    have hpow : σ ^ (Nat.gcd r n) =
        ((σ ^ r) ^ (Nat.gcdA r n)) * ((σ ^ n) ^ (Nat.gcdB r n)) := by
      rw [← zpow_natCast σ (Nat.gcd r n), hbez, zpow_add, zpow_mul, zpow_mul,
        zpow_natCast, zpow_natCast]
    rw [hpow, hσn, one_zpow, mul_one]
    exact hzpow_fix (σ ^ r) x hfix (Nat.gcdA r n)
  · intro hfix
    obtain ⟨t, ht⟩ := Nat.gcd_dvd_left r n
    rw [ht, pow_mul]
    exact hpow_fix (σ ^ Nat.gcd r n) x hfix t

/-- `X^m - C ε` is monic of degree `m` when `0 < m`. -/
private lemma q67 {F : Type*} [Field F] {m : ℕ} (hm : 0 < m) (c : F) :
    ((Polynomial.X : F[X]) ^ m - Polynomial.C c).Monic := by
  refine Polynomial.monic_X_pow_sub ?_
  calc (Polynomial.C c).degree ≤ 0 := Polynomial.degree_C_le
    _ < (m : WithBot ℕ) := WithBot.coe_lt_coe.mpr hm

private lemma q68 {F : Type*} [Field F] {m : ℕ} (hm : 0 < m) (c : F) :
    ((Polynomial.X : F[X]) ^ m - Polynomial.C c).natDegree = m := by
  have hlt : (Polynomial.C c).natDegree < ((Polynomial.X : F[X]) ^ m).natDegree := by
    simp [hm]
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]

/-- Explicit `F`-linear map `(Fin n → F) →ₗ[F] q12 (X^m - C ε) d 1` intertwining
`(cyclicShiftLinearEquiv F hn ε) ^ d` with multiplication by `X`. -/
noncomputable def q69 (F : Type*) [Field F] {n d m : ℕ} (hdm : d * m = n) (ε : Fˣ) :
    (Fin n → F) →ₗ[F] q12 ((Polynomial.X : F[X]) ^ m - Polynomial.C (ε : F)) d 1 where
  toFun v j :=
    Ideal.Quotient.mk (Ideal.span ({((Polynomial.X : F[X]) ^ m - Polynomial.C (ε : F)) ^ 1} : Set F[X]))
      (∑ t : Fin m,
        Polynomial.C (v ⟨j.val + (m - 1 - t.val) * d, by
          have hj : j.val < d := j.isLt
          have ht : m - 1 - t.val < m := by omega
          have hmul : (m - 1 - t.val) * d + d ≤ m * d := by
            rw [← Nat.succ_mul]
            exact Nat.mul_le_mul_right d ht
          have hdm' : m * d = n := by rw [mul_comm]; exact hdm
          omega⟩) * (Polynomial.X : F[X]) ^ t.val)
  map_add' u v := by
    ext j
    simp only [Pi.add_apply]
    rw [← map_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun t _ => by simp [add_mul]
  map_smul' c v := by
    ext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [← algebraMap_smul F[X] c _]
    change Ideal.Quotient.mk _ _ =
      Ideal.Quotient.mk _ (Polynomial.C c) * Ideal.Quotient.mk _ _
    rw [← map_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_mul, mul_assoc]

private lemma q70 (F : Type*) [Field F] {n d m : ℕ} (hm : 0 < m)
    (hdm : d * m = n) (ε : Fˣ) :
    Function.Injective (q69 F hdm ε) := by
  set g : F[X] := (Polynomial.X : F[X]) ^ m - Polynomial.C (ε : F)
  have hg_monic : g.Monic := q67 hm (ε : F)
  have hg_deg : g.natDegree = m := q68 hm (ε : F)
  rw [injective_iff_map_eq_zero]
  intro v hv
  ext i
  have hd_pos : 0 < d := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp at hdm; exact absurd i.isLt (by omega)
    · exact hd
  let j : Fin d := ⟨i.val % d, Nat.mod_lt _ hd_pos⟩
  have hq_lt : i.val / d < m := by
    have : i.val < d * m := hdm.symm ▸ i.isLt
    exact Nat.div_lt_of_lt_mul this
  let t : Fin m := ⟨m - 1 - i.val / d, lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hm Nat.one_pos)⟩
  let Pj : F[X] := ∑ s : Fin m,
    Polynomial.C (v ⟨j.val + (m - 1 - s.val) * d, by
      have hj : j.val < d := j.isLt
      have hs : m - 1 - s.val < m := by omega
      have hmul : (m - 1 - s.val) * d + d ≤ m * d := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right d hs
      have hdm' : m * d = n := by rw [mul_comm]; exact hdm
      omega⟩) * (Polynomial.X : F[X]) ^ s.val
  have hPj_mem : Pj ∈ Ideal.span ({g ^ 1} : Set F[X]) := by
    have hvj := congrFun hv j
    exact (Ideal.Quotient.eq_zero_iff_mem).mp hvj
  rw [pow_one, Ideal.mem_span_singleton] at hPj_mem
  have hPj_coeff_ge : ∀ k, m ≤ k → Pj.coeff k = 0 := by
    intro k hk
    simp only [Pj, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    refine Finset.sum_eq_zero fun s _ => ?_
    have hne : k ≠ s.val := by omega
    simp [hne]
  have hPj_zero : Pj = 0 := by
    by_contra hne
    obtain ⟨r, hr⟩ := hPj_mem
    have hr_ne : r ≠ 0 := fun h0 => hne (by rw [hr, h0, mul_zero])
    have hdeg_le : m ≤ Pj.natDegree := by
      rw [← hg_deg, hr, hg_monic.natDegree_mul' hr_ne]; omega
    exact Polynomial.leadingCoeff_ne_zero.mpr hne (hPj_coeff_ge Pj.natDegree hdeg_le)
  have hcoeff := congrArg (fun p => Polynomial.coeff p t.val) hPj_zero
  rw [Polynomial.coeff_zero] at hcoeff
  have hcoeff_sum : Polynomial.coeff Pj t.val = v i := by
    simp only [Pj, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single t]
    · simp only [↓reduceIte, mul_one]
      congr 1
      apply Fin.ext
      change i.val % d + (m - 1 - (m - 1 - i.val / d)) * d = i.val
      have hsub : m - 1 - (m - 1 - i.val / d) = i.val / d := by
        have hle : i.val / d ≤ m - 1 := Nat.le_sub_one_of_lt hq_lt
        exact Nat.sub_sub_self hle
      rw [hsub, mul_comm, Nat.mod_add_div]
    · intro s _ hst
      have hne : t.val ≠ s.val := fun h => hst (Fin.ext h.symm)
      simp [hne]
    · intro ht; exact absurd (Finset.mem_univ t) ht
  rw [hcoeff_sum] at hcoeff
  exact hcoeff

/-- `F`-linear equivalence `(Fin n → F) ≃ₗ[F] q12 (X^m - C ε) d 1`. -/
noncomputable def q71 (F : Type*) [Field F] [Fintype F] {n d m : ℕ}
    (hm : 0 < m) (hdm : d * m = n) (ε : Fˣ) :
    (Fin n → F) ≃ₗ[F] q12 ((Polynomial.X : F[X]) ^ m - Polynomial.C (ε : F)) d 1 := by
  set g : F[X] := (Polynomial.X : F[X]) ^ m - Polynomial.C (ε : F)
  have hg_monic : g.Monic := q67 hm (ε : F)
  have _ : Finite (q11 g 1) := (q28 hg_monic 1).1
  have _ : Module.Finite F (q11 g 1) := Module.Finite.of_finite
  have hfin_eq : Module.finrank F (Fin n → F) = Module.finrank F (q12 g d 1) := by
    rw [Module.finrank_fin_fun, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_fin,
      smul_eq_mul, q27 hg_monic, q68 hm (ε : F), hdm]
  have hinj := q70 F hm hdm ε
  have hsurj : Function.Surjective (q69 F hdm ε) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hinj
  exact LinearEquiv.ofBijective (q69 F hdm ε) ⟨hinj, hsurj⟩

/-- `q71` intertwines `T^d` with multiplication by `X`. -/
lemma q72 (F : Type*) [Field F] [Fintype F] {n d m : ℕ}
    (hn : 0 < n) (hm : 0 < m) (hdm : d * m = n) (ε : Fˣ) (v : Fin n → F) :
    q71 F hm hdm ε (((cyclicShiftLinearEquiv F hn ε) ^ d) v) =
      (Polynomial.X : F[X]) • q71 F hm hdm ε v := by
  set g : F[X] := (Polynomial.X : F[X]) ^ m - Polynomial.C (ε : F)
  have hd_le : d ≤ n := by
    calc d = d * 1 := (mul_one d).symm
      _ ≤ d * m := Nat.mul_le_mul_left d hm
      _ = n := hdm
  ext j
  change Ideal.Quotient.mk (Ideal.span ({g ^ 1} : Set F[X])) _ =
    Ideal.Quotient.mk (Ideal.span ({g ^ 1} : Set F[X])) Polynomial.X *
      Ideal.Quotient.mk (Ideal.span ({g ^ 1} : Set F[X])) _
  rw [← map_mul, Ideal.Quotient.eq, pow_one, Ideal.mem_span_singleton]
  -- Show LHS poly - X * RHS poly = - C (v j_0) * (X^m - C ε)
  let c : Fin m → F := fun t =>
    v ⟨j.val + (m - 1 - t.val) * d, by
      have hj : j.val < d := j.isLt
      have ht : m - 1 - t.val < m := by omega
      have hmul : (m - 1 - t.val) * d + d ≤ m * d := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right d ht
      have hdm' : m * d = n := by rw [mul_comm]; exact hdm
      omega⟩
  refine ⟨- Polynomial.C (v ⟨j.val, by omega⟩), ?_⟩
  have hLHS_coeff : ∀ k : ℕ,
      Polynomial.coeff
        (∑ t : Fin m,
          Polynomial.C (((cyclicShiftLinearEquiv F hn ε) ^ d) v
            ⟨j.val + (m - 1 - t.val) * d, by
              have hj : j.val < d := j.isLt
              have ht : m - 1 - t.val < m := by omega
              have hmul : (m - 1 - t.val) * d + d ≤ m * d := by
                rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right d ht
              have hdm' : m * d = n := by rw [mul_comm]; exact hdm
              omega⟩) * (Polynomial.X : F[X]) ^ t.val) k =
        if hk : k < m then
          ((cyclicShiftLinearEquiv F hn ε) ^ d) v
            ⟨j.val + (m - 1 - k) * d, by
              have hj : j.val < d := j.isLt
              have hmul : (m - 1 - k) * d + d ≤ m * d := by
                rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right d (by omega)
              have hdm' : m * d = n := by rw [mul_comm]; exact hdm
              omega⟩
        else 0 := by
    intro k
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs with hk
    · rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin m)]
      · simp
      · intro t _ htk
        have hne : k ≠ t.val := fun h => htk (Fin.ext h.symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · refine Finset.sum_eq_zero fun t _ => ?_
      have hne : k ≠ t.val := by omega
      simp [hne]
  have hRHS_coeff : ∀ k : ℕ,
      Polynomial.coeff
        (∑ t : Fin m,
          Polynomial.C (v ⟨j.val + (m - 1 - t.val) * d, by
            have hj : j.val < d := j.isLt
            have ht : m - 1 - t.val < m := by omega
            have hmul : (m - 1 - t.val) * d + d ≤ m * d := by
              rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right d ht
            have hdm' : m * d = n := by rw [mul_comm]; exact hdm
            omega⟩) * (Polynomial.X : F[X]) ^ t.val) k =
        if hk : k < m then
          v ⟨j.val + (m - 1 - k) * d, by
            have hj : j.val < d := j.isLt
            have hmul : (m - 1 - k) * d + d ≤ m * d := by
              rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right d (by omega)
            have hdm' : m * d = n := by rw [mul_comm]; exact hdm
            omega⟩
        else 0 := by
    intro k
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs with hk
    · rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin m)]
      · simp
      · intro t _ htk
        have hne : k ≠ t.val := fun h => htk (Fin.ext h.symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · refine Finset.sum_eq_zero fun t _ => ?_
      have hne : k ≠ t.val := by omega
      simp [hne]
  apply Polynomial.ext
  intro k
  have hfac : g * (- Polynomial.C (v ⟨j.val, by omega⟩)) =
      Polynomial.C ((ε : F) * v ⟨j.val, by omega⟩) -
        Polynomial.C (v ⟨j.val, by omega⟩) * (Polynomial.X : F[X]) ^ m := by
    simp only [g, map_mul]; ring
  rw [hfac, Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_C,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hLHS_coeff]
  cases k with
  | zero =>
    rw [Polynomial.coeff_X_mul_zero, sub_zero, dif_pos hm]
    rw [q62 F hn ε d hd_le]
    have hnot : ¬ (j.val + (m - 1 - 0) * d + d < n) := by
      have h1 : (m - 1 - 0) * d + d = m * d := by
        rw [Nat.sub_zero, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hm]
      have hdm' : m * d = n := by rw [mul_comm]; exact hdm
      omega
    have hmne : (0 : ℕ) ≠ m := hm.ne
    simp only [hnot, ↓reduceDIte, ↓reduceIte, hmne, mul_zero, sub_zero]
    congr 2
    apply Fin.ext
    dsimp only
    have h1 : (m - 1 - 0) * d + d = n := by
      rw [Nat.sub_zero, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hm, mul_comm]
      exact hdm
    omega
  | succ s =>
    rw [Polynomial.coeff_X_mul, hRHS_coeff]
    have hsne0 : ¬ (s + 1 = 0) := Nat.succ_ne_zero s
    simp only [hsne0, ↓reduceIte, zero_sub]
    by_cases h1 : s + 1 < m
    · have hs : s < m := by omega
      have hne : ¬ (s + 1 = m) := by omega
      simp only [h1, hs, hne, ↓reduceDIte, ↓reduceIte, mul_zero, neg_zero]
      rw [q62 F hn ε d hd_le]
      have hlt : j.val + (m - 1 - (s + 1)) * d + d < n := by
        have hstep : (m - 1 - (s + 1)) * d + d = (m - 1 - s) * d := by
          rw [← Nat.succ_mul]; congr 1; omega
        have hdm' : m * d = n := by rw [mul_comm]; exact hdm
        have hle : (m - 1 - s) * d + d ≤ m * d := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right d (by omega)
        have hj : j.val < d := j.isLt
        omega
      simp only [hlt, ↓reduceDIte]
      have hidx : (⟨j.val + (m - 1 - (s + 1)) * d + d, hlt⟩ : Fin n) =
          ⟨j.val + (m - 1 - s) * d, by
            have hdm' : m * d = n := by rw [mul_comm]; exact hdm
            have hle : (m - 1 - s) * d + d ≤ m * d := by
              rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right d (by omega)
            have hj : j.val < d := j.isLt
            omega⟩ := by
        apply Fin.ext
        change j.val + (m - 1 - (s + 1)) * d + d = j.val + (m - 1 - s) * d
        have hstep : (m - 1 - (s + 1)) * d + d = (m - 1 - s) * d := by
          rw [← Nat.succ_mul]; congr 1; omega
        omega
      rw [hidx, sub_self]
    · by_cases h2 : s + 1 = m
      · have hs : s < m := by omega
        rw [dif_neg h1, dif_pos hs, if_pos h2]
        simp only [zero_sub, mul_one]
        congr 2
        apply Fin.ext
        change j.val + (m - 1 - s) * d = j.val
        have hsub0 : m - 1 - s = 0 := by omega
        simp [hsub0]
      · have hs : ¬ (s < m) := by omega
        simp [h1, hs, h2]

/-- Coefficient extraction for `q51`. -/
lemma q73 {F : Type*} [Field F] {M : Type*} [AddCommGroup M]
    [Module F M] [Module F[X] M] [IsScalarTower F F[X] M]
    {S : Set (Submodule F[X] M)} (hS : S.Finite) (k : ℕ) :
    (q51 F S).coeff k =
      (hS.toFinset.filter (fun (W : Submodule F[X] M) => Module.finrank F W = k)).card := by
  classical
  rw [q52 hS, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_X_pow]
  rw [Finset.sum_boole]
  simp only [Nat.cast_id]
  congr 1
  ext W
  simp [eq_comm]

/-- Counting `k`-planes fixed by `T^d` equals the `X^k` coefficient of `q51`
on `q12 (X^m - C ε) d 1`. -/
lemma q74 (F : Type*) [Field F] [Fintype F]
    {n d m : ℕ} (k : ℕ) (hn : 0 < n) (hm : 0 < m) (hdm : d * m = n) (ε : Fˣ) :
    (fixedPoints ((cyclicShiftOnGr F k hn ε) ^ d)).card =
      (q51 F
        (Set.univ : Set (Submodule F[X] (q12 ((Polynomial.X : F[X]) ^ m - Polynomial.C (ε : F)) d 1)))).coeff k := by
  classical
  set g : F[X] := (Polynomial.X : F[X]) ^ m - Polynomial.C (ε : F)
  have hg_monic : g.Monic := q67 hm (ε : F)
  have _ : Finite (q11 g 1) := (q28 hg_monic 1).1
  have hFin : (Set.univ : Set (Submodule F[X] (q12 g d 1))).Finite := Set.toFinite _
  rw [q73 hFin k]
  let e := q71 F hm hdm ε
  let Td := (cyclicShiftLinearEquiv F hn ε) ^ d
  have he_Td : ∀ v : Fin n → F, e (Td v) = (Polynomial.X : F[X]) • e v :=
    q72 F hn hm hdm ε
  have he_Td_symm : ∀ x : q12 g d 1, Td (e.symm x) = e.symm ((Polynomial.X : F[X]) • x) := by
    intro x
    apply e.injective
    rw [he_Td, e.apply_symm_apply, e.apply_symm_apply]
  -- Bijection between fixed Grassmannian elements and k-dimensional F[X]-submodules
  let toSub : { W : Grassmannian F k n // ((cyclicShiftOnGr F k hn ε) ^ d) W = W } →
      { U : Submodule F[X] (q12 g d 1) // Module.finrank F U = k } := fun ⟨⟨W, hWdim⟩, hfix⟩ =>
    have hWmap : W.map Td.toLinearMap = W := by
      have := congrArg Subtype.val hfix
      rwa [q64] at this
    have hsmul : ∀ (p : F[X]) (x : q12 g d 1), x ∈ W.map e.toLinearMap →
        p • x ∈ W.map e.toLinearMap := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p q ihp ihq =>
        intro x hx
        rw [add_smul]
        exact (W.map e.toLinearMap).add_mem (ihp x hx) (ihq x hx)
      | monomial s c =>
        intro x hx
        have hsmulX : ∀ r : ℕ, ∀ y ∈ W.map e.toLinearMap,
            ((Polynomial.X : F[X]) ^ r) • y ∈ W.map e.toLinearMap := by
          intro r
          induction r with
          | zero => intro y hy; simpa using hy
          | succ r ihr =>
            intro y hy
            have hyr := ihr y hy
            obtain ⟨v, hvW, hvEq⟩ := hyr
            have hmulX : (Polynomial.X : F[X]) ^ (r + 1) = Polynomial.X * (Polynomial.X : F[X]) ^ r :=
              pow_succ' _ _
            rw [hmulX, mul_smul, ← hvEq]
            change Polynomial.X • e v ∈ W.map e.toLinearMap
            rw [← he_Td]
            refine ⟨Td v, ?_, rfl⟩
            rw [← hWmap]
            exact ⟨v, hvW, rfl⟩
        have hmon : Polynomial.monomial s c = Polynomial.C c * (Polynomial.X : F[X]) ^ s := by
          rw [Polynomial.C_mul_X_pow_eq_monomial]
        rw [hmon, mul_smul]
        have hx' := hsmulX s x hx
        have hC : Polynomial.C c • ((Polynomial.X : F[X]) ^ s • x) =
            c • ((Polynomial.X : F[X]) ^ s • x) := algebraMap_smul F[X] c _
        rw [hC]
        exact (W.map e.toLinearMap).smul_mem c hx'
    let U : Submodule F[X] (q12 g d 1) :=
      { carrier := (W.map e.toLinearMap : Set (q12 g d 1))
        add_mem' := fun hx hy => (W.map e.toLinearMap).add_mem hx hy
        zero_mem' := (W.map e.toLinearMap).zero_mem
        smul_mem' := fun p _ hx => hsmul p _ hx }
    ⟨U, by
      let _ : Fintype W := Fintype.ofFinite _
      let _ : Fintype U := Fintype.ofFinite _
      have eWU : W ≃ U :=
        { toFun := fun v => ⟨e v.1, ⟨v.1, v.2, rfl⟩⟩
          invFun := fun u => ⟨e.symm u.1, by
            obtain ⟨v, hv, hve⟩ := u.2
            have : e.symm u.1 = v := by rw [← hve]; exact e.symm_apply_apply v
            rwa [this]⟩
          left_inv := fun v => Subtype.ext (e.symm_apply_apply v.1)
          right_inv := fun u => Subtype.ext (e.apply_symm_apply u.1) }
      apply Nat.pow_right_injective (Fintype.one_lt_card (α := F))
      dsimp only
      rw [← hWdim, ← Module.card_eq_pow_finrank (K := F) (V := U),
        ← Module.card_eq_pow_finrank (K := F) (V := W),
        ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
      exact (Nat.card_congr eWU).symm⟩
  let ofSub : { U : Submodule F[X] (q12 g d 1) // Module.finrank F U = k } →
      { W : Grassmannian F k n // ((cyclicShiftOnGr F k hn ε) ^ d) W = W } := fun ⟨U, hUdim⟩ =>
    let W : Submodule F (Fin n → F) := (U.restrictScalars F).map e.symm.toLinearMap
    have hWdim : Module.finrank F W = k := by
      rw [LinearEquiv.finrank_map_eq]
      exact hUdim
    have hle : W.map Td.toLinearMap ≤ W := by
      rintro _ ⟨v, ⟨u, huU, rfl⟩, rfl⟩
      refine ⟨(Polynomial.X : F[X]) • u, U.smul_mem Polynomial.X huU, ?_⟩
      exact (he_Td_symm u).symm
    have hWfix : W.map Td.toLinearMap = W :=
      Submodule.eq_of_le_of_finrank_eq hle (LinearEquiv.finrank_map_eq Td W)
    ⟨⟨W, hWdim⟩, Subtype.ext (by rw [q64]; exact hWfix)⟩
  have eFix : { W : Grassmannian F k n // ((cyclicShiftOnGr F k hn ε) ^ d) W = W } ≃
      { U : Submodule F[X] (q12 g d 1) // Module.finrank F U = k } :=
    { toFun := toSub
      invFun := ofSub
      left_inv := fun ⟨⟨W, _⟩, _⟩ => by
        apply Subtype.ext; apply Subtype.ext
        ext v
        simp only [ofSub, toSub, Submodule.mem_map, Submodule.restrictScalars_mem,
          LinearEquiv.coe_coe]
        constructor
        · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
          change e.symm (e w) ∈ W
          rwa [e.symm_apply_apply]
        · intro hv
          exact ⟨e v, ⟨v, hv, rfl⟩, e.symm_apply_apply v⟩
      right_inv := fun ⟨U, _⟩ => by
        apply Subtype.ext
        ext x
        simp only [toSub, ofSub]
        change x ∈ ((U.restrictScalars F).map e.symm.toLinearMap).map e.toLinearMap ↔ x ∈ U
        simp only [Submodule.mem_map, Submodule.restrictScalars_mem, LinearEquiv.coe_coe]
        constructor
        · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
          change e (e.symm u) ∈ U
          rwa [e.apply_symm_apply]
        · intro hx
          exact ⟨e.symm x, ⟨x, hx, rfl⟩, e.apply_symm_apply x⟩ }
  rw [← Fintype.card_coe, ← Fintype.card_coe, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  have eL : { W // W ∈ fixedPoints ((cyclicShiftOnGr F k hn ε) ^ d) } ≃
      { W : Grassmannian F k n // ((cyclicShiftOnGr F k hn ε) ^ d) W = W } :=
    { toFun := fun ⟨W, hW⟩ => ⟨W, by simp only [fixedPoints, Finset.mem_filter] at hW; exact hW.2⟩
      invFun := fun ⟨W, hW⟩ => ⟨W, by simp only [fixedPoints, Finset.mem_filter]; exact ⟨Finset.mem_univ W, hW⟩⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have eR : { U // U ∈ hFin.toFinset.filter (fun (U : Submodule F[X] (q12 g d 1)) => Module.finrank F U = k) } ≃
      { U : Submodule F[X] (q12 g d 1) // Module.finrank F U = k } :=
    { toFun := fun ⟨U, hU⟩ => ⟨U, (Finset.mem_filter.mp hU).2⟩
      invFun := fun ⟨U, hU⟩ =>
        ⟨U, Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset hFin).mpr trivial, hU⟩⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  exact Nat.card_congr (eL.trans (eFix.trans eR.symm))

/-- An `F[X]`-linear equivalence between finite `F`-vector spaces preserves `q51 F univ`. -/
lemma q75 {F : Type*} [Field F] [Fintype F]
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module F M₁] [Module F[X] M₁] [IsScalarTower F F[X] M₁]
    [Finite M₁] [AddCommGroup M₂] [Module F M₂] [Module F[X] M₂] [IsScalarTower F F[X] M₂]
    [Finite M₂] (e : M₁ ≃ₗ[F[X]] M₂) :
    q51 F (Set.univ : Set (Submodule F[X] M₁)) =
      q51 F (Set.univ : Set (Submodule F[X] M₂)) := by
  classical
  have hF1 : (Set.univ : Set (Submodule F[X] M₁)).Finite := Set.toFinite _
  have hF2 : (Set.univ : Set (Submodule F[X] M₂)).Finite := Set.toFinite _
  rw [q52 hF1, q52 hF2]
  refine Finset.sum_nbij'
    (fun W => W.map e.toLinearMap)
    (fun U => U.map e.symm.toLinearMap)
    (fun _ _ => (Set.Finite.mem_toFinset hF2).mpr trivial)
    (fun _ _ => (Set.Finite.mem_toFinset hF1).mpr trivial)
    (fun W _ => by
      ext x; simp only [Submodule.mem_map, LinearEquiv.coe_coe]
      constructor
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; rwa [e.symm_apply_apply]
      · intro hx; exact ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩)
    (fun U _ => by
      ext y; simp only [Submodule.mem_map, LinearEquiv.coe_coe]
      constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; rwa [e.apply_symm_apply]
      · intro hy; exact ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩)
    (fun W _ => ?_)
  congr 1
  let _ : Fintype W := Fintype.ofFinite _
  let _ : Fintype (W.map e.toLinearMap) := Fintype.ofFinite _
  have eW : W ≃ W.map e.toLinearMap :=
    { toFun := fun x => ⟨e x.1, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y => ⟨e.symm y.1, by
        obtain ⟨x, hx, hxe⟩ := y.2
        have : e.symm y.1 = x := by rw [← hxe]; exact e.symm_apply_apply x
        rwa [this]⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1) }
  apply Nat.pow_right_injective (Fintype.one_lt_card (α := F))
  dsimp only
  rw [← Module.card_eq_pow_finrank (K := F) (V := W),
    ← Module.card_eq_pow_finrank (K := F) (V := W.map e.toLinearMap),
    ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr eW

private lemma q76 {R : Type*} [CommRing R] {a b : R}
    (h : IsCoprime a b) :
    IsCoprime (Ideal.span ({a} : Set R)) (Ideal.span ({b} : Set R)) := by
  rw [Ideal.isCoprime_iff_exists]
  obtain ⟨u, v, huv⟩ := h
  exact ⟨u * a, Ideal.mem_span_singleton.mpr ⟨u, mul_comm _ _⟩,
    v * b, Ideal.mem_span_singleton.mpr ⟨v, mul_comm _ _⟩, huv⟩

/-- Submodule splitting for a finite product of `F[X]`-modules annihilated by pairwise coprime
polynomials: `q51 F univ` factors as the product of `q51 F univ` on each factor. -/
lemma q77 {F : Type*} [Field F] [Fintype F]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module F (M i)] [∀ i, Module F[X] (M i)]
    [∀ i, IsScalarTower F F[X] (M i)] [∀ i, Finite (M i)]
    (g : ι → F[X]) (hcop : Pairwise (fun i j => IsCoprime (g i) (g j)))
    (hkill : ∀ i (x : M i), g i • x = 0) :
    q51 F (Set.univ : Set (Submodule F[X] (∀ i, M i))) =
      ∏ i : ι, q51 F (Set.univ : Set (Submodule F[X] (M i))) := by
  classical
  have hIcop : Pairwise (Function.onFun IsCoprime fun i => Ideal.span ({g i} : Set F[X])) := by
    intro i j hij
    exact q76 (hcop hij)
  -- Orthogonal idempotent lifts in F[X] via CRT
  have hidem : ∀ i₀ : ι, ∃ e : F[X],
      (e - 1 ∈ Ideal.span ({g i₀} : Set F[X])) ∧
      (∀ j : ι, j ≠ i₀ → e ∈ Ideal.span ({g j} : Set F[X])) := by
    intro i₀
    obtain ⟨e, he⟩ := Ideal.exists_forall_sub_mem_ideal hIcop
      (fun j => if j = i₀ then (1 : F[X]) else 0)
    refine ⟨e, ?_, ?_⟩
    · simpa using he i₀
    · intro j hj
      simpa [hj] using he j
  have hkill_mem : ∀ i (r : F[X]), r ∈ Ideal.span ({g i} : Set F[X]) → ∀ x : M i, r • x = 0 := by
    intro i r hr x
    rw [Ideal.mem_span_singleton] at hr
    obtain ⟨q, rfl⟩ := hr
    rw [mul_comm, mul_smul, hkill i x, smul_zero]
  -- Every submodule W of ∀ i, M i equals Submodule.pi Set.univ (fun i => W.map (proj i))
  have hW_eq_pi : ∀ W : Submodule F[X] (∀ i, M i),
      Submodule.pi Set.univ (fun i => W.map (LinearMap.proj i)) = W := by
    intro W
    apply le_antisymm
    · intro x hx
      have hcomp : ∀ i : ι, ∃ w ∈ W, w i = x i := fun i => hx i trivial
      choose w hwW hwx using hcomp
      choose e he1 he0 using hidem
      have hx_sum : x = ∑ i₀ : ι, e i₀ • w i₀ := by
        ext j
        rw [Finset.sum_apply, Finset.sum_eq_single j]
        · rw [Pi.smul_apply, hwx j]
          have hsub : (e j - 1) • x j = 0 := hkill_mem j _ (he1 j) (x j)
          rw [sub_smul, one_smul, sub_eq_zero] at hsub
          exact hsub.symm
        · intro i₀ _ hi₀j
          rw [Pi.smul_apply]
          exact hkill_mem j _ (he0 i₀ j hi₀j.symm) (w i₀ j)
        · intro h; exact absurd (Finset.mem_univ j) h
      rw [hx_sum]
      exact W.sum_mem fun i₀ _ => W.smul_mem (e i₀) (hwW i₀)
    · intro x hx i _
      exact ⟨x, hx, rfl⟩
  have hmap_pi : ∀ (U : ∀ i, Submodule F[X] (M i)) (i : ι),
      (Submodule.pi Set.univ U).map (LinearMap.proj i) = U i := by
    intro U i
    apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩; exact hx i trivial
    · intro y hy
      refine ⟨Function.update 0 i y, ?_, by simp⟩
      intro j _
      by_cases hji : j = i
      · subst hji; simpa using hy
      · simp [hji]
  let _ : ∀ i : ι, Fintype (Submodule F[X] (M i)) := fun _ => Fintype.ofFinite _
  have hFinAll : (Set.univ : Set (Submodule F[X] (∀ i, M i))).Finite := Set.toFinite _
  have hFinI : ∀ i : ι, (Set.univ : Set (Submodule F[X] (M i))).Finite := fun _ => Set.toFinite _
  rw [q52 hFinAll]
  have htoUniv : ∀ i : ι, (hFinI i).toFinset = Finset.univ := fun i => by ext U; simp
  simp_rw [fun i => q52 (hFinI i), htoUniv]
  rw [Fintype.prod_sum]
  refine Finset.sum_nbij'
    (fun W i => W.map (LinearMap.proj i))
    (fun U => Submodule.pi Set.univ U)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ => (Set.Finite.mem_toFinset hFinAll).mpr trivial)
    (fun W _ => hW_eq_pi W)
    (fun U _ => funext fun i => hmap_pi U i)
    (fun W _ => ?_)
  rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  -- Prove finrank F W = ∑ i, finrank F (W.map (proj i)) via Nat.card
  let _ : Fintype W := Fintype.ofFinite _
  let _ : ∀ i, Fintype (W.map (LinearMap.proj i)) := fun _ => Fintype.ofFinite _
  have eW : W ≃ ∀ i : ι, W.map (LinearMap.proj i) :=
    { toFun := fun x i => ⟨x.1 i, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y => ⟨fun i => (y i).1, by
        have hmem : (fun i => (y i).1) ∈ Submodule.pi Set.univ (fun i => W.map (LinearMap.proj i)) :=
          fun i _ => (y i).2
        exact (Set.ext_iff.mp (congrArg SetLike.coe (hW_eq_pi W)) _).mp hmem⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  apply Nat.pow_right_injective (Fintype.one_lt_card (α := F))
  dsimp only
  rw [← Finset.prod_pow_eq_pow_sum]
  have hcard_each : ∀ i : ι,
      Fintype.card F ^ Module.finrank F (W.map (LinearMap.proj i)) =
        Nat.card (W.map (LinearMap.proj i)) := fun i => by
    rw [Nat.card_eq_fintype_card,
      Module.card_eq_pow_finrank (K := F) (V := W.map (LinearMap.proj i))]
  simp_rw [hcard_each]
  rw [← Nat.card_pi, ← Nat.card_congr eW, Nat.card_eq_fintype_card,
    Module.card_eq_pow_finrank (K := F) (V := W)]

/-- CRT splitting of `q12 ((∏ f ∈ S, f) ^ a) d 1` into `∏ f ∈ S, q12 f d a`. -/
lemma q78 {F : Type*} [Field F] [Fintype F] [DecidableEq F[X]]
    (S : Finset F[X]) (hcop : (S : Set F[X]).Pairwise IsCoprime)
    (hmon : ∀ f ∈ S, f.Monic) (d a : ℕ) :
    q51 F (Set.univ : Set (Submodule F[X] (q12 ((∏ f ∈ S, f) ^ a) d 1))) =
      ∏ f ∈ S, q51 F (Set.univ : Set (Submodule F[X] (q12 f d a))) := by
  classical
  set P := (∏ f ∈ S, f) ^ a
  have hP_monic : P.Monic := (Polynomial.monic_prod_of_monic S _ hmon).pow a
  have _ : Finite (q11 P 1) := (q28 hP_monic 1).1
  have _ : ∀ f : S, Finite (q11 f.1 a) := fun f => (q28 (hmon f.1 f.2) a).1
  have hP_eq : P ^ 1 = ∏ f ∈ S, f ^ a := by rw [pow_one, Finset.prod_pow]
  have hcop_pow : Pairwise (fun (f₁ f₂ : S) => IsCoprime (f₁.1 ^ a) (f₂.1 ^ a)) := by
    intro f₁ f₂ hne
    exact (hcop f₁.2 f₂.2 (fun h => hne (Subtype.ext h))).pow
  have hSpanEq : Ideal.span ({P ^ 1} : Set F[X]) = ⨅ f : S, Ideal.span ({f.1 ^ a} : Set F[X]) := by
    ext x
    rw [hP_eq, Ideal.mem_span_singleton, Ideal.mem_iInf]
    simp only [Ideal.mem_span_singleton, Subtype.forall]
    suffices ∀ (T : Finset F[X]), (T : Set F[X]).Pairwise IsCoprime →
        ((∏ f ∈ T, f ^ a) ∣ x ↔ ∀ f ∈ T, f ^ a ∣ x) from this S hcop
    intro T hT
    induction T using Finset.induction_on with
    | empty => simp
    | insert f s hfs ih =>
      rw [Finset.prod_insert hfs]
      have hcop_s : (s : Set F[X]).Pairwise IsCoprime :=
        hT.mono (by intro y hy; exact Finset.mem_insert_of_mem hy)
      have hf_cop : IsCoprime (f ^ a) (∏ g ∈ s, g ^ a) :=
        IsCoprime.prod_right fun g hg =>
          (hT (Finset.mem_coe.mpr (Finset.mem_insert_self f s))
            (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hg))
            (fun h => hfs (h ▸ hg))).pow
      have hmul_iff : (f ^ a * ∏ g ∈ s, g ^ a) ∣ x ↔ f ^ a ∣ x ∧ (∏ g ∈ s, g ^ a) ∣ x := by
        constructor
        · intro h; exact ⟨(dvd_mul_right _ _).trans h, (dvd_mul_left _ _).trans h⟩
        · rintro ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩
          obtain ⟨u, v, huv⟩ := hf_cop
          refine ⟨u * k₂ + v * k₁, ?_⟩
          calc x = (u * f ^ a + v * ∏ g ∈ s, g ^ a) * x := by rw [huv, one_mul]
            _ = u * f ^ a * ((∏ g ∈ s, g ^ a) * k₂) + v * (∏ g ∈ s, g ^ a) * (f ^ a * k₁) := by
              rw [← hk₂, ← hk₁]; ring
            _ = (f ^ a * ∏ g ∈ s, g ^ a) * (u * k₂ + v * k₁) := by ring
      rw [hmul_iff, ih hcop_s]
      simp only [Finset.mem_insert, forall_eq_or_imp]
  have hIcop : Pairwise (Function.onFun IsCoprime fun f : S => Ideal.span ({f.1 ^ a} : Set F[X])) := by
    intro f₁ f₂ hne
    exact q76 (hcop_pow hne)
  let eRing : q11 P 1 ≃+* (∀ f : S, q11 f.1 a) :=
    (Ideal.quotEquivOfEq hSpanEq).trans
      (Ideal.quotientInfRingEquivPiQuotient (fun f : S => Ideal.span ({f.1 ^ a} : Set F[X])) hIcop)
  have heRing_mk : ∀ (r : F[X]) (f : S),
      eRing (Ideal.Quotient.mk _ r) f = Ideal.Quotient.mk (Ideal.span ({f.1 ^ a} : Set F[X])) r := by
    intro r f; rfl
  let eMod : q12 P d 1 ≃ₗ[F[X]] (∀ f : S, q12 f.1 d a) :=
    { toFun := fun v f j => eRing (v j) f
      map_add' := fun u v => by ext f j; simp [eRing.map_add]
      map_smul' := fun r v => by
        ext f j
        change eRing (Ideal.Quotient.mk _ r * v j) f =
          Ideal.Quotient.mk _ r * eRing (v j) f
        rw [eRing.map_mul, Pi.mul_apply, heRing_mk]
      invFun := fun w j => eRing.symm (fun f => w f j)
      left_inv := fun v => by ext j; exact eRing.symm_apply_apply (v j)
      right_inv := fun w => by ext f j; exact congrFun (eRing.apply_symm_apply (fun f => w f j)) f }
  rw [q75 eMod]
  have hkill : ∀ (f : S) (x : q12 f.1 d a), (f.1 ^ a) • x = 0 := by
    intro f x
    ext j
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (x j)
    change Ideal.Quotient.mk (Ideal.span ({f.1 ^ a} : Set F[X])) (f.1 ^ a) * x j = 0
    rw [← hr, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨r, rfl⟩
  rw [q77 (fun f : S => q12 f.1 d a) (fun f : S => f.1 ^ a) hcop_pow hkill]
  exact Finset.prod_coe_sort S
    (fun f => q51 F (Set.univ : Set (Submodule F[X] (q12 f d a))))

/-- Sign simplification: `(shiftSign F k twisted : F)` equals `-1` iff `isNeg = true`, else `1`. -/
private lemma q79 (F : Type*) [Field F] (k : ℕ) (twisted : Bool) :
    (shiftSign F k twisted : F) =
      if twisted && decide (Even k ∧ ringChar F ≠ 2) then -1 else 1 := by
  cases twisted with
  | false => simp [shiftSign]
  | true =>
    simp only [shiftSign, ↓reduceIte, Bool.true_and, Units.val_pow_eq_pow_val, Units.val_neg,
      Units.val_one]
    by_cases hk : Even k
    · obtain ⟨t, rfl⟩ := hk
      have hpow : (-1 : F) ^ (t + t + 1) = -1 := by
        rw [pow_succ, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
      rw [hpow]
      by_cases h2 : ringChar F = 2
      · simp only [Even.add_self, h2, ne_eq, not_true_eq_false, and_false, decide_false,
          Bool.false_eq_true, ↓reduceIte]
        have hchar2 : CharP F 2 := h2 ▸ ringChar.charP F
        have h20 : (2 : F) = 0 := CharP.cast_eq_zero F 2
        have h11 : (1 : F) + 1 = 0 := by norm_cast
        exact neg_eq_iff_add_eq_zero.mpr h11
      · simp [Even.add_self, h2]
    · have hodd : Odd k := Nat.not_even_iff_odd.mp hk
      obtain ⟨t, rfl⟩ := hodd
      have hpow : (-1 : F) ^ (2 * t + 1 + 1) = 1 := by
        have : 2 * t + 1 + 1 = 2 * (t + 1) := by ring
        rw [this, pow_mul, neg_one_sq, one_pow]
      rw [hpow]
      simp [hk]

/-- Factorization of `X ^ m' - C ε` into cyclotomic polynomials. -/
private lemma q80 (F : Type*) [Field F] {m' : ℕ} (hm' : 0 < m')
    (isNeg : Bool) :
    (Polynomial.X : F[X]) ^ m' - Polynomial.C (if isNeg then (-1 : F) else 1) =
      ∏ u ∈ (if isNeg then (2 * m').divisors.filter (fun u => ¬ u ∣ m') else m'.divisors),
        Polynomial.cyclotomic u F := by
  cases isNeg with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, map_one]
    exact (Polynomial.prod_cyclotomic_eq_X_pow_sub_one hm' F).symm
  | true =>
    simp only [↓reduceIte, map_neg, map_one, sub_neg_eq_add]
    have h2m : 0 < 2 * m' := by omega
    have hprod2 := Polynomial.prod_cyclotomic_eq_X_pow_sub_one h2m F
    have hprod1 := Polynomial.prod_cyclotomic_eq_X_pow_sub_one hm' F
    have hsplit : (2 * m').divisors.filter (fun u => u ∣ m') = m'.divisors := by
      ext u
      simp only [Finset.mem_filter, Nat.mem_divisors]
      constructor
      · intro ⟨⟨_, _⟩, hd⟩; exact ⟨hd, hm'.ne'⟩
      · intro ⟨hd, _⟩; exact ⟨⟨dvd_mul_of_dvd_right hd 2, h2m.ne'⟩, hd⟩
    have hpart := (Finset.prod_filter_mul_prod_filter_not (2 * m').divisors (fun u => u ∣ m')
      (fun u => Polynomial.cyclotomic u F))
    rw [hsplit, hprod1, hprod2] at hpart
    have hfactor : (Polynomial.X : F[X]) ^ (2 * m') - 1 =
        ((Polynomial.X : F[X]) ^ m' - 1) * ((Polynomial.X : F[X]) ^ m' + 1) := by
      have : (Polynomial.X : F[X]) ^ (2 * m') = ((Polynomial.X : F[X]) ^ m') ^ 2 := by
        rw [mul_comm, pow_mul]
      rw [this]; ring
    rw [hfactor] at hpart
    have hne : (Polynomial.X : F[X]) ^ m' - 1 ≠ 0 :=
      (q67 hm' (1 : F)).ne_zero
    exact (mul_left_cancel₀ hne hpart).symm

/-- `X ^ m' - C (±1)` is squarefree whenever `ringChar F` is coprime to `m'`. -/
private lemma q81 (F : Type*) [Field F] {m' : ℕ} (hm' : 0 < m')
    (hcop : (ringChar F).Coprime m') (c : F) (hc : c ≠ 0) :
    Squarefree ((Polynomial.X : F[X]) ^ m' - Polynomial.C c) := by
  apply Polynomial.Separable.squarefree
  unfold Polynomial.Separable
  have hm'_ne : (m' : F) ≠ 0 := by
    intro h0
    have hdvd : ringChar F ∣ m' := (ringChar.spec F m').mp h0
    have h1 : ringChar F ∣ 1 := by
      rw [← hcop.gcd_eq_one]
      exact Nat.dvd_gcd dvd_rfl hdvd
    have hchar_eq : ringChar F = 1 := Nat.dvd_one.mp h1
    have := CharP.ringChar_ne_one (R := F)
    exact this hchar_eq
  have hderiv : Polynomial.derivative ((Polynomial.X : F[X]) ^ m' - Polynomial.C c) =
      Polynomial.C (m' : F) * (Polynomial.X : F[X]) ^ (m' - 1) := by
    rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C, sub_zero]
  rw [hderiv]
  refine ⟨- Polynomial.C c⁻¹, Polynomial.C (c⁻¹ * (m' : F)⁻¹) * Polynomial.X, ?_⟩
  have hX : Polynomial.X * (Polynomial.X : F[X]) ^ (m' - 1) = (Polynomial.X : F[X]) ^ m' := by
    rw [← pow_succ', Nat.sub_add_cancel hm']
  calc - Polynomial.C c⁻¹ * ((Polynomial.X : F[X]) ^ m' - Polynomial.C c) +
        Polynomial.C (c⁻¹ * (m' : F)⁻¹) * Polynomial.X *
          (Polynomial.C (m' : F) * (Polynomial.X : F[X]) ^ (m' - 1))
      = - Polynomial.C c⁻¹ * (Polynomial.X : F[X]) ^ m' + Polynomial.C (c⁻¹ * c) +
          Polynomial.C (c⁻¹ * (m' : F)⁻¹ * (m' : F)) *
            (Polynomial.X * (Polynomial.X : F[X]) ^ (m' - 1)) := by
        simp only [map_mul]; ring
    _ = - Polynomial.C c⁻¹ * (Polynomial.X : F[X]) ^ m' + 1 +
          Polynomial.C c⁻¹ * (Polynomial.X : F[X]) ^ m' := by
        rw [hX, inv_mul_cancel₀ hc, mul_assoc, inv_mul_cancel₀ hm'_ne, mul_one, map_one]
    _ = 1 := by ring

/-- Exact fixed-point count for every finite field, `n ≥ 1`, `k ≤ n`, twisted/untwisted shift,
and every power `r : ℕ`. -/
theorem q82 (F : Type*) [Field F] [Fintype F]
    (n k : ℕ) (hn : 0 < n) (twisted : Bool) (r : ℕ) :
    let σ := cyclicShiftOnGr F k hn (shiftSign F k twisted)
    let isNeg := twisted && decide (Even k ∧ ringChar F ≠ 2)
    (fixedPoints (σ ^ r)).card =
      (fixedPointPoly (Fintype.card F) (ringChar F) n (Nat.gcd r n) isNeg).coeff k := by
  classical
  intro σ isNeg
  set ε := shiftSign F k twisted
  set d := Nat.gcd r n
  set m := n / d
  set p := ringChar F
  set e := m.factorization p
  set a := p ^ e
  set m' := m / a
  set q := Fintype.card F
  have hσn : σ ^ n = 1 := q65 F k hn ε
  rw [q66 σ hσn r]
  have hd_dvd : d ∣ n := Nat.gcd_dvd_right r n
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right r hn
  have hdm : d * m = n := Nat.mul_div_cancel' hd_dvd
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
    · rw [hm0, mul_zero] at hdm; omega
    · exact hm_pos
  have _ : CharP F p := ringChar.charP F
  obtain ⟨fExp, hp_prime, hq_eq⟩ := FiniteField.card F p
  have _ : Fact p.Prime := ⟨hp_prime⟩
  have ha_pos : 0 < a := pow_pos hp_prime.pos e
  have ha_dvd : a ∣ m := Nat.ordProj_dvd m p
  have hm'a : m' * a = m := Nat.div_mul_cancel ha_dvd
  have hm'_pos : 0 < m' := by
    rcases Nat.eq_zero_or_pos m' with h0 | hpos
    · rw [h0, zero_mul] at hm'a; omega
    · exact hpos
  have hp_cop_m' : p.Coprime m' := Nat.coprime_ordCompl hp_prime hm_pos.ne'
  -- Step 1: Translate fixed points to submodules of q12 (X^m - C ε) d 1
  rw [q74 F k hn hm_pos hdm ε]
  -- Step 2: Frobenius identity X^m - C ε = (X^m' - C ε)^a
  have hε_val : (ε : F) = if isNeg then -1 else 1 := q79 F k twisted
  have hε_pow : (ε : F) ^ a = (ε : F) := by
    rw [hε_val]
    cases hneg : isNeg with
    | false => simp
    | true =>
      simp only [↓reduceIte]
      have hp_ne2 : p ≠ 2 := by
        have hcond : twisted = true ∧ (Even k ∧ p ≠ 2) := by
          simpa [isNeg] using hneg
        exact hcond.2.2
      have hp_odd : Odd p := hp_prime.odd_of_ne_two hp_ne2
      have ha_odd : Odd a := hp_odd.pow
      exact ha_odd.neg_one_pow
  set h : F[X] := (Polynomial.X : F[X]) ^ m' - Polynomial.C (ε : F)
  have hFrob : (Polynomial.X : F[X]) ^ m - Polynomial.C (ε : F) = h ^ a := by
    have _ : CharP F[X] p := Polynomial.charP
    calc (Polynomial.X : F[X]) ^ m - Polynomial.C (ε : F)
        = ((Polynomial.X : F[X]) ^ m') ^ (p ^ e) - (Polynomial.C (ε : F)) ^ (p ^ e) := by
          rw [← pow_mul, ← map_pow, hm'a, hε_pow]
      _ = ((Polynomial.X : F[X]) ^ m' - Polynomial.C (ε : F)) ^ (p ^ e) :=
          (sub_pow_char_pow _ _ e).symm
  -- Step 3: Factor h into pairwise coprime monic irreducibles S = (normalizedFactors h).toFinset
  have hh_monic : h.Monic := q67 hm'_pos (ε : F)
  have hh_ne : h ≠ 0 := hh_monic.ne_zero
  have hh_sqf : Squarefree h := q81 F hm'_pos hp_cop_m' (ε : F) ε.ne_zero
  let nf := UniqueFactorizationMonoid.normalizedFactors h
  have hnf_nodup : nf.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro g
    by_contra hgt
    push Not at hgt
    have hg_mem : g ∈ nf := Multiset.count_pos.mp (by omega)
    have hle : ({g, g} : Multiset F[X]) ≤ nf := by
      rw [Multiset.le_iff_count]
      intro r
      by_cases hrg : r = g
      · subst hrg
        have : Multiset.count r ({r, r} : Multiset F[X]) = 2 := by simp
        omega
      · have : Multiset.count r ({g, g} : Multiset F[X]) = 0 := by simp [hrg]
        omega
    have hdvd : g * g ∣ h := by
      have h1 : ({g, g} : Multiset F[X]).prod ∣ nf.prod := Multiset.prod_dvd_prod_of_le hle
      have h2 := (UniqueFactorizationMonoid.prod_normalizedFactors hh_ne).dvd
      simpa using h1.trans h2
    exact (UniqueFactorizationMonoid.prime_of_normalized_factor g hg_mem).not_isUnit (hh_sqf g hdvd)
  let S : Finset F[X] := nf.toFinset
  have hnf_monic : ∀ f ∈ nf, f.Monic := by
    intro f hf
    have hnorm : normalize f = f := UniqueFactorizationMonoid.normalize_normalized_factor f hf
    have hne : f ≠ 0 := (UniqueFactorizationMonoid.irreducible_of_normalized_factor f hf).ne_zero
    rw [← hnorm]
    exact Polynomial.monic_normalize hne
  have hS_monic : ∀ f ∈ S, f.Monic := fun f hf => hnf_monic f (Multiset.mem_toFinset.mp hf)
  have hS_irr : ∀ f ∈ S, Irreducible f := by
    intro f hf
    exact UniqueFactorizationMonoid.irreducible_of_normalized_factor f (Multiset.mem_toFinset.mp hf)
  have hS_cop : (S : Set F[X]).Pairwise IsCoprime := by
    intro f₁ hf₁ f₂ hf₂ hne
    have hirr₁ := hS_irr f₁ hf₁
    have hirr₂ := hS_irr f₂ hf₂
    have hmon₁ := hS_monic f₁ hf₁
    have hmon₂ := hS_monic f₂ hf₂
    exact hirr₁.coprime_iff_not_dvd.mpr fun hdvd => by
      obtain ⟨c, hc⟩ := hdvd
      rcases hirr₂.isUnit_or_isUnit hc with h1 | h2
      · exact hirr₁.not_isUnit h1
      · have hass : Associated f₁ f₂ := ⟨h2.unit, by rw [hc, IsUnit.unit_spec]⟩
        exact hne (Polynomial.eq_of_monic_of_associated hmon₁ hmon₂ hass)
  have hh_prod : ∏ f ∈ S, f = h := by
    have hprod_eq : ∏ f ∈ S, f = nf.prod := by
      rw [Finset.prod_eq_multiset_prod, Multiset.map_id', Multiset.toFinset_val,
        Multiset.dedup_eq_self.mpr hnf_nodup]
    rw [hprod_eq]
    have hmon_prod : nf.prod.Monic := by
      simpa using Polynomial.monic_multiset_prod_of_monic nf id hnf_monic
    exact Polynomial.eq_of_monic_of_associated hmon_prod hh_monic
      (UniqueFactorizationMonoid.prod_normalizedFactors hh_ne)
  -- Step 4: Apply CRT splitting + Section 2 Birkhoff formula on each irreducible factor
  have hgen_eq :
      q51 F (Set.univ : Set (Submodule F[X] (q12 ((Polynomial.X : F[X]) ^ m - Polynomial.C (ε : F)) d 1))) =
        ∏ f ∈ S, (chainSubmodulePoly d a (q ^ f.natDegree)).comp ((Polynomial.X : Polynomial ℕ) ^ f.natDegree) := by
    have hrew : (Polynomial.X : F[X]) ^ m - Polynomial.C (ε : F) = (∏ f ∈ S, f) ^ a := by
      rw [hFrob, hh_prod]
    rw [hrew, q78 S hS_cop hS_monic d a]
    refine Finset.prod_congr rfl fun f hf => ?_
    exact q61 (hS_monic f hf) (hS_irr f hf) d a ha_pos
  -- Step 5: Group S = biUnion over u ∈ us of (normalizedFactors (cyclotomic u F)).toFinset
  set us : Finset ℕ := if isNeg then (2 * m').divisors.filter (fun u => ¬ u ∣ m') else m'.divisors
  have hh_cyc : h = ∏ u ∈ us, Polynomial.cyclotomic u F := by
    rw [show h = (Polynomial.X : F[X]) ^ m' - Polynomial.C (if isNeg then (-1 : F) else 1) by
      simp only [h, hε_val]]
    exact q80 F hm'_pos isNeg
  have hnf_sum : nf = ∑ u ∈ us, UniqueFactorizationMonoid.normalizedFactors (Polynomial.cyclotomic u F) := by
    change UniqueFactorizationMonoid.normalizedFactors h = _
    rw [hh_cyc]
    suffices ∀ s : Finset ℕ,
        UniqueFactorizationMonoid.normalizedFactors (∏ u ∈ s, Polynomial.cyclotomic u F) =
          ∑ u ∈ s, UniqueFactorizationMonoid.normalizedFactors (Polynomial.cyclotomic u F) from this us
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert u t hut ih =>
      rw [Finset.prod_insert hut, Finset.sum_insert hut]
      have hne_u : Polynomial.cyclotomic u F ≠ 0 := Polynomial.cyclotomic_ne_zero u F
      have hne_t : ∏ v ∈ t, Polynomial.cyclotomic v F ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun v _ => Polynomial.cyclotomic_ne_zero v F
      rw [UniqueFactorizationMonoid.normalizedFactors_mul hne_u hne_t, ih]
  have hdisj : (us : Set ℕ).PairwiseDisjoint
      (fun u => (UniqueFactorizationMonoid.normalizedFactors (Polynomial.cyclotomic u F)).toFinset) := by
    intro u₁ hu₁ u₂ hu₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro g hg₁ hg₂
    rw [Multiset.mem_toFinset] at hg₁ hg₂
    have hcount_ge : 2 ≤ Multiset.count g nf := by
      rw [hnf_sum, Multiset.count_sum']
      have h1 : 1 ≤ Multiset.count g (UniqueFactorizationMonoid.normalizedFactors (Polynomial.cyclotomic u₁ F)) :=
        Multiset.count_pos.mpr hg₁
      have h2 : 1 ≤ Multiset.count g (UniqueFactorizationMonoid.normalizedFactors (Polynomial.cyclotomic u₂ F)) :=
        Multiset.count_pos.mpr hg₂
      have hsub : ({u₁, u₂} : Finset ℕ) ⊆ us := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hsum_le := Finset.sum_le_sum_of_subset hsub
        (f := fun u => Multiset.count g (UniqueFactorizationMonoid.normalizedFactors (Polynomial.cyclotomic u F)))
      rw [Finset.sum_pair hne] at hsum_le
      omega
    have hcount_le := (Multiset.nodup_iff_count_le_one.mp hnf_nodup) g
    omega
  have hS_biUnion : S = us.biUnion (fun u =>
      (UniqueFactorizationMonoid.normalizedFactors (Polynomial.cyclotomic u F)).toFinset) := by
    ext g
    simp only [S, Multiset.mem_toFinset, Finset.mem_biUnion, hnf_sum, Multiset.mem_sum]
  have hp_cop_u : ∀ u ∈ us, p.Coprime u := by
    intro u hu
    cases hneg : isNeg with
    | false =>
      simp only [us, hneg, Bool.false_eq_true, ↓reduceIte, Nat.mem_divisors] at hu
      exact hp_cop_m'.coprime_dvd_right hu.1
    | true =>
      simp only [us, hneg, ↓reduceIte, Finset.mem_filter, Nat.mem_divisors] at hu
      have hp_ne2 : p ≠ 2 := by
        have hcond : twisted = true ∧ (Even k ∧ p ≠ 2) := by simpa [isNeg] using hneg
        exact hcond.2.2
      have hp_cop2 : p.Coprime 2 := (Nat.Prime.coprime_iff_not_dvd hp_prime).mpr (fun hd =>
        hp_ne2 ((Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_two).mp hd))
      exact (hp_cop2.mul_right hp_cop_m').coprime_dvd_right hu.1.1
  -- Step 6: Evaluate product over each cyclotomic factor set using Polynomial.Factorization lemmas
  have hpoly_eq :
      q51 F (Set.univ : Set (Submodule F[X] (q12 ((Polynomial.X : F[X]) ^ m - Polynomial.C (ε : F)) d 1))) =
        fixedPointPoly q p n d isNeg := by
    rw [hgen_eq, hS_biUnion, Finset.prod_biUnion hdisj]
    unfold fixedPointPoly
    dsimp only
    refine Finset.prod_congr rfl fun u hu => ?_
    have hcop_u : p.Coprime u := hp_cop_u u hu
    have hord_eq : orderOf (ZMod.unitOfCoprime (p ^ (fExp : ℕ)) (hcop_u.pow_left fExp)) =
        orderOf (q : ZMod u) := by
      rw [← orderOf_units, ZMod.coe_unitOfCoprime, ← hq_eq]
    have hconst : ∀ g ∈ (UniqueFactorizationMonoid.normalizedFactors (Polynomial.cyclotomic u F)).toFinset,
        (chainSubmodulePoly d a (q ^ g.natDegree)).comp ((Polynomial.X : Polynomial ℕ) ^ g.natDegree) =
        (chainSubmodulePoly d a (q ^ orderOf (q : ZMod u))).comp
          ((Polynomial.X : Polynomial ℕ) ^ orderOf (q : ZMod u)) := by
      intro g hg
      have hdeg := Polynomial.natDegree_of_mem_normalizedFactors_cyclotomic hq_eq hcop_u
        (Multiset.mem_toFinset.mp hg)
      rw [hdeg, hord_eq]
    rw [Finset.prod_congr rfl hconst, Finset.prod_const]
    have hcard := Polynomial.normalizedFactors_cyclotomic_card hq_eq hcop_u
    rw [hcard, hord_eq]
  rw [hpoly_eq]

end FixedPoints

/-! ## Section 4: Orbit structure via Möbius inversion and fixed-field cyclic sieving -/

section OrbitsAndCSP

open Polynomial

private lemma q83 {α : Type*} (σ : Equiv.Perm α) (x : α) {a b : ℕ}
    (ha : (σ ^ a) x = x) (hab : a ∣ b) : (σ ^ b) x = x := by
  obtain ⟨t, rfl⟩ := hab
  rw [pow_mul]
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, ha]

/-- Minimal positive period of `x` under a permutation `σ` with `σ ^ n = 1`. -/
private lemma q84 {α : Type*} [Fintype α] {n : ℕ} (σ : Equiv.Perm α)
    (hn : 0 < n) (hσn : σ ^ n = 1) (x : α) :
    0 < (orbitOf σ n x).card ∧
    (orbitOf σ n x).card ∣ n ∧
    (∀ r : ℕ, (σ ^ r) x = x ↔ (orbitOf σ n x).card ∣ r) ∧
    (∀ y : α, y ∈ orbitOf σ n x ↔ orbitOf σ n y = orbitOf σ n x) := by
  classical
  have hex : ∃ m : ℕ, 0 < m ∧ (σ ^ m) x = x := ⟨n, hn, by simp [hσn]⟩
  let ℓ := Nat.find hex
  have hℓ_spec : 0 < ℓ ∧ (σ ^ ℓ) x = x := Nat.find_spec hex
  have hℓ_pos : 0 < ℓ := hℓ_spec.1
  have hℓ_fix : (σ ^ ℓ) x = x := hℓ_spec.2
  have hfix_iff : ∀ r : ℕ, (σ ^ r) x = x ↔ ℓ ∣ r := by
    intro r
    constructor
    · intro hr
      have hdiv : r = ℓ * (r / ℓ) + r % ℓ := (Nat.div_add_mod r ℓ).symm
      have hrem_fix : (σ ^ (r % ℓ)) x = x := by
        have h1 : (σ ^ r) x = (σ ^ (r % ℓ)) ((σ ^ (ℓ * (r / ℓ))) x) := by
          conv_lhs => rw [hdiv, add_comm, pow_add, Equiv.Perm.mul_apply]
        rw [q83 σ x hℓ_fix (dvd_mul_right ℓ (r / ℓ))] at h1
        exact h1.symm.trans hr
      have hlt : r % ℓ < ℓ := Nat.mod_lt r hℓ_pos
      have h0 : r % ℓ = 0 := by
        by_contra hne
        exact Nat.find_min hex hlt ⟨Nat.pos_of_ne_zero hne, hrem_fix⟩
      exact Nat.dvd_of_mod_eq_zero h0
    · intro h
      exact q83 σ x hℓ_fix h
  have hℓ_dvd_n : ℓ ∣ n := (hfix_iff n).mp (by simp [hσn])
  have hℓ_le_n : ℓ ≤ n := Nat.le_of_dvd hn hℓ_dvd_n
  have hpow_mod : ∀ r : ℕ, (σ ^ r) x = (σ ^ (r % ℓ)) x := by
    intro r
    have hdiv : r = r % ℓ + ℓ * (r / ℓ) := by rw [add_comm]; exact (Nat.div_add_mod r ℓ).symm
    conv_lhs => rw [hdiv, pow_add, Equiv.Perm.mul_apply]
    rw [q83 σ x hℓ_fix (dvd_mul_right ℓ (r / ℓ))]
  have hpow_eq_iff : ∀ a b : ℕ, a < ℓ → b < ℓ → ((σ ^ a) x = (σ ^ b) x ↔ a = b) := by
    intro a b ha hb
    constructor
    · intro hab
      wlog hle : b ≤ a generalizing a b
      · exact (this b a hb ha hab.symm (le_of_not_ge hle)).symm
      have hdiff : (σ ^ (a - b)) x = x := by
        apply (σ ^ b).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hle]
        exact hab
      have hdvd : ℓ ∣ (a - b) := (hfix_iff (a - b)).mp hdiff
      have h0 : a - b = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
      omega
    · rintro rfl; rfl
  have horb_eq : orbitOf σ n x = (Finset.range ℓ).image (fun r => (σ ^ r) x) := by
    ext y
    simp only [orbitOf, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨r, _, rfl⟩
      exact ⟨r % ℓ, Nat.mod_lt r hℓ_pos, (hpow_mod r).symm⟩
    · rintro ⟨r, hr, rfl⟩
      exact ⟨r, lt_of_lt_of_le hr hℓ_le_n, rfl⟩
  have hcard : (orbitOf σ n x).card = ℓ := by
    rw [horb_eq, Finset.card_image_of_injOn]
    · simp
    · intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_range] at ha hb
      exact (hpow_eq_iff a b ha hb).mp hab
  refine ⟨hcard ▸ hℓ_pos, hcard ▸ hℓ_dvd_n, fun r => by rw [hcard]; exact hfix_iff r, ?_⟩
  intro y
  constructor
  · intro hy
    simp only [orbitOf, Finset.mem_image, Finset.mem_range] at hy
    obtain ⟨r₀, _, rfl⟩ := hy
    ext z
    simp only [orbitOf, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨r, _, rfl⟩
      refine ⟨(r + r₀) % n, Nat.mod_lt _ hn, ?_⟩
      have hdiv : r + r₀ = (r + r₀) % n + n * ((r + r₀) / n) := by
        rw [add_comm ((r + r₀) % n)]; exact (Nat.div_add_mod _ _).symm
      rw [← Equiv.Perm.mul_apply, ← pow_add]
      conv_rhs => rw [hdiv, pow_add, Equiv.Perm.mul_apply]
      rw [q83 σ x (by simp [hσn]) (dvd_mul_right n _)]
    · rintro ⟨r, _, rfl⟩
      have hrem : (r + (n - r₀ % n)) % n < n := Nat.mod_lt _ hn
      refine ⟨(r + (n - r₀ % n)) % n, hrem, ?_⟩
      rw [← Equiv.Perm.mul_apply, ← pow_add]
      have hmod_eq : ((r + (n - r₀ % n)) % n + r₀) % n = r % n := by
        have hr0_lt : r₀ % n < n := Nat.mod_lt r₀ hn
        calc ((r + (n - r₀ % n)) % n + r₀) % n
            = (r + (n - r₀ % n) + r₀) % n := Nat.mod_add_mod _ _ _
          _ = (r + (n - r₀ % n) + r₀ % n) % n := (Nat.add_mod_mod _ _ _).symm
          _ = (r + n) % n := by congr 1; omega
          _ = r % n := Nat.add_mod_right r n
      have hpow_n : ∀ m : ℕ, (σ ^ m) x = (σ ^ (m % n)) x := fun m => by
        have hd : m = m % n + n * (m / n) := by rw [add_comm (m % n)]; exact (Nat.div_add_mod m n).symm
        conv_lhs => rw [hd, pow_add, Equiv.Perm.mul_apply]
        rw [q83 σ x (by simp [hσn]) (dvd_mul_right n _)]
      rw [hpow_n, hmod_eq, ← hpow_n]
  · intro heq
    rw [← heq]
    simp only [orbitOf, Finset.mem_image, Finset.mem_range]
    exact ⟨0, hn, by simp⟩

/-- Fixed-point count as a sum over orbit sizes dividing `d`. -/
lemma q85 {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (σ : Equiv.Perm α) (hn : 0 < n) (hσn : σ ^ n = 1) (d : ℕ) :
    (fixedPoints (σ ^ d)).card =
      ∑ o ∈ (Finset.univ.image (orbitOf σ n)).filter (fun o => o.card ∣ d), o.card := by
  classical
  have hbiUnion : fixedPoints (σ ^ d) =
      ((Finset.univ.image (orbitOf σ n)).filter (fun o => o.card ∣ d)).biUnion id := by
    ext x
    simp only [fixedPoints, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_image, id_eq]
    constructor
    · intro hfix
      refine ⟨orbitOf σ n x, ⟨⟨x, rfl⟩, ?_⟩, ?_⟩
      · exact ((q84 σ hn hσn x).2.2.1 d).mp hfix
      · exact ((q84 σ hn hσn x).2.2.2 x).mpr rfl
    · rintro ⟨o, ⟨⟨y, rfl⟩, hdvd⟩, hxo⟩
      have heq : orbitOf σ n x = orbitOf σ n y :=
        ((q84 σ hn hσn y).2.2.2 x).mp hxo
      rw [← heq] at hdvd
      exact ((q84 σ hn hσn x).2.2.1 d).mpr hdvd
  have hdisj : (((Finset.univ.image (orbitOf σ n)).filter (fun o => o.card ∣ d)) : Set (Finset α)).PairwiseDisjoint id := by
    rintro o₁ ho₁ o₂ ho₂ hne
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at ho₁ ho₂
    obtain ⟨⟨x₁, rfl⟩, _⟩ := ho₁
    obtain ⟨⟨x₂, rfl⟩, _⟩ := ho₂
    dsimp only [Function.onFun, id_eq]
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    have h1 := ((q84 σ hn hσn x₁).2.2.2 z).mp hz₁
    have h2 := ((q84 σ hn hσn x₂).2.2.2 z).mp hz₂
    exact hne (h1.symm.trans h2)
  rw [hbiUnion, Finset.card_biUnion hdisj]
  rfl

/-- Exact orbit counts via Möbius inversion (Part 2 of `main`). -/
lemma q86 {α : Type*} [Fintype α] {n : ℕ} (σ : Equiv.Perm α)
    (hn : 0 < n) (hσn : σ ^ n = 1) (ℓ : ℕ) (hndvd : ¬ ℓ ∣ n) :
    (orbitsOfSize σ n ℓ).card = 0 := by
  classical
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro o ho
  simp only [orbitsOfSize, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at ho
  obtain ⟨⟨x, rfl⟩, hcard⟩ := ho
  exact hndvd (hcard ▸ (q84 σ hn hσn x).2.1)

lemma q87 {α : Type*} [Fintype α] {n : ℕ} (σ : Equiv.Perm α)
    (hn : 0 < n) (hσn : σ ^ n = 1) (ℓ : ℕ) (hℓ : ℓ ∣ n) :
    ((ℓ * (orbitsOfSize σ n ℓ).card : ℕ) : ℤ) =
      ∑ d ∈ ℓ.divisors,
        (ArithmeticFunction.moebius (ℓ / d) : ℤ) * ((fixedPoints (σ ^ d)).card : ℤ) := by
  classical
  let f : ℕ → ℤ := fun m => ((m * (orbitsOfSize σ n m).card : ℕ) : ℤ)
  let g : ℕ → ℤ := fun d => ((fixedPoints (σ ^ d)).card : ℤ)
  have hsum : ∀ d > 0, d ∣ n → (∑ i ∈ d.divisors, f i) = g d := by
    intro d hd_pos _
    dsimp only [f, g]
    rw [← Nat.cast_sum, q85 σ hn hσn d]
    congr 1
    have hpart := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ.image (orbitOf σ n)).filter (fun o => o.card ∣ d))
      (t := d.divisors)
      (g := Finset.card)
      (f := Finset.card)
      (fun o ho => by
        rw [Nat.mem_divisors]
        exact ⟨(Finset.mem_filter.mp ho).2, hd_pos.ne'⟩)
    rw [← hpart]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm_dvd : m ∣ d := (Nat.mem_divisors.mp hm).1
    have hfilt : ((Finset.univ.image (orbitOf σ n)).filter (fun o => o.card ∣ d)).filter
        (fun o => o.card = m) = orbitsOfSize σ n m := by
      ext o
      simp only [orbitsOfSize, Finset.mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ hm_dvd⟩, h.2⟩⟩
    rw [hfilt]
    have hconst : ∀ o ∈ orbitsOfSize σ n m, o.card = m :=
      fun o ho => (Finset.mem_filter.mp ho).2
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  have hmob := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq_on (R := ℤ)
    {d : ℕ | d ∣ n} (fun _ _ h1 h2 => h1.trans h2)).mp hsum
  have hℓ_pos : 0 < ℓ := Nat.pos_of_dvd_of_pos hℓ hn
  have hres := (hmob ℓ hℓ_pos hℓ).symm
  dsimp only [f, g] at hres
  rw [hres]
  refine Finset.sum_nbij' (fun x => x.2) (fun d => (ℓ / d, d)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [Nat.mem_divisorsAntidiagonal] at hx
    rw [Nat.mem_divisors]
    exact ⟨⟨x.1, by rw [mul_comm]; exact hx.1.symm⟩, hℓ_pos.ne'⟩
  · intro d hd
    rw [Nat.mem_divisors] at hd
    rw [Nat.mem_divisorsAntidiagonal]
    exact ⟨Nat.div_mul_cancel hd.1, hℓ_pos.ne'⟩
  · intro x hx
    rw [Nat.mem_divisorsAntidiagonal] at hx
    ext
    · dsimp only
      have hx2_pos : 0 < x.2 := by
        rcases Nat.eq_zero_or_pos x.2 with h0 | hp
        · rw [h0, mul_zero] at hx; exact absurd hx.1.symm hℓ_pos.ne'
        · exact hp
      rw [← hx.1, Nat.mul_div_cancel _ hx2_pos]
    · rfl
  · intro d _; rfl
  · intro x hx
    rw [Nat.mem_divisorsAntidiagonal] at hx
    have hx2_pos : 0 < x.2 := by
      rcases Nat.eq_zero_or_pos x.2 with h0 | hp
      · rw [h0, mul_zero] at hx; exact absurd hx.1.symm hℓ_pos.ne'
      · exact hp
    have hx1 : x.1 = ℓ / x.2 := by rw [← hx.1, Nat.mul_div_cancel _ hx2_pos]
    rw [hx1]
    simp only [Int.cast_id]

/-- Positive fixed-field cyclic sieving phenomenon (Part 3 of `main`). -/
lemma q88 {α : Type*} [Fintype α] {n : ℕ} (σ : Equiv.Perm α)
    (hn : 0 < n) (hσn : σ ^ n = 1) :
    ∃! f : Polynomial ℕ,
      (∀ j : ℕ, n ≤ j → f.coeff j = 0) ∧
      ∀ (ζ : ℂ), IsPrimitiveRoot ζ n → ∀ r : ℕ,
        (f.map (algebraMap ℕ ℂ)).eval (ζ ^ r) = ((fixedPoints (σ ^ r)).card : ℂ) := by
  classical
  let f : Polynomial ℕ :=
    ∑ o ∈ Finset.univ.image (orbitOf σ n),
      ∑ j ∈ Finset.range o.card, (Polynomial.X : Polynomial ℕ) ^ (j * (n / o.card))
  refine ⟨f, ⟨?_, ?_⟩, ?_⟩
  · intro j hj
    simp only [f, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow]
    refine Finset.sum_eq_zero fun o ho => Finset.sum_eq_zero fun i hi => ?_
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at ho
    obtain ⟨x, rfl⟩ := ho
    have hcard_dvd := (q84 σ hn hσn x).2.1
    rw [Finset.mem_range] at hi
    have hlt : i * (n / (orbitOf σ n x).card) < n := by
      have hmul : (orbitOf σ n x).card * (n / (orbitOf σ n x).card) = n :=
        Nat.mul_div_cancel' hcard_dvd
      have hdiv_pos : 0 < n / (orbitOf σ n x).card := by
        rcases Nat.eq_zero_or_pos (n / (orbitOf σ n x).card) with h0 | hp
        · rw [h0, mul_zero] at hmul; omega
        · exact hp
      calc i * (n / (orbitOf σ n x).card)
          < (orbitOf σ n x).card * (n / (orbitOf σ n x).card) :=
            Nat.mul_lt_mul_of_pos_right hi hdiv_pos
        _ = n := hmul
    have hne : j ≠ i * (n / (orbitOf σ n x).card) := by omega
    simp [hne]
  · intro ζ hζ r
    rw [q85 σ hn hσn r, Nat.cast_sum]
    simp only [f, Polynomial.map_sum, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X]
    rw [Finset.sum_filter (s := Finset.univ.image (orbitOf σ n)) (p := fun o => o.card ∣ r)]
    refine Finset.sum_congr rfl fun o ho => ?_
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at ho
    obtain ⟨x, rfl⟩ := ho
    set ℓ := (orbitOf σ n x).card
    have hℓ_pos : 0 < ℓ := (q84 σ hn hσn x).1
    have hℓ_dvd : ℓ ∣ n := (q84 σ hn hσn x).2.1
    set m := n / ℓ
    have hℓm : ℓ * m = n := Nat.mul_div_cancel' hℓ_dvd
    have hm_pos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h0 | hp
      · rw [h0, mul_zero] at hℓm; omega
      · exact hp
    set w : ℂ := ζ ^ (r * m)
    have hterm : ∀ j : ℕ, (ζ ^ r) ^ (j * m) = w ^ j := fun j => by
      simp only [w, ← pow_mul]
      congr 1; ring
    simp_rw [hterm]
    by_cases hdiv : ℓ ∣ r
    · simp only [hdiv, ↓reduceIte]
      have hw1 : w = 1 := by
        obtain ⟨t, rfl⟩ := hdiv
        have hrm : ℓ * t * m = n * t := by rw [← hℓm]; ring
        have hw_eq : w = ζ ^ (n * t) := by simp only [w, hrm]
        rw [hw_eq, pow_mul, hζ.pow_eq_one, one_pow]
      simp [hw1]
    · simp only [hdiv, ↓reduceIte]
      have hw_ne1 : w ≠ 1 := by
        intro hw1
        have hndvd : n ∣ r * m := (hζ.pow_eq_one_iff_dvd _).mp hw1
        rw [← hℓm] at hndvd
        exact hdiv (Nat.dvd_of_mul_dvd_mul_right hm_pos hndvd)
      have hw_pow : w ^ ℓ = 1 := by
        simp only [w, ← pow_mul]
        have hrml : r * m * ℓ = n * r := by rw [← hℓm]; ring
        rw [hrml, pow_mul, hζ.pow_eq_one, one_pow]
      have hgeom : (w - 1) * (∑ j ∈ Finset.range ℓ, w ^ j) = 0 := by
        rw [mul_comm, geom_sum_mul, hw_pow, sub_self]
      exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hw_ne1)
  · intro g ⟨hg_deg, hg_eval⟩
    have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / n)) n :=
      Complex.isPrimitiveRoot_exp n hn.ne'
    set ζ := Complex.exp (2 * Real.pi * Complex.I / n)
    set D : Polynomial ℂ := g.map (algebraMap ℕ ℂ) - f.map (algebraMap ℕ ℂ)
    have hD_coeff : ∀ j : ℕ, n ≤ j → D.coeff j = 0 := by
      intro j hj
      simp only [D, Polynomial.coeff_sub, Polynomial.coeff_map]
      have hf_zero : f.coeff j = 0 := by
        simp only [f, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow]
        refine Finset.sum_eq_zero fun o ho => Finset.sum_eq_zero fun i hi => ?_
        simp only [Finset.mem_image, Finset.mem_univ, true_and] at ho
        obtain ⟨x, rfl⟩ := ho
        have hcard_dvd := (q84 σ hn hσn x).2.1
        rw [Finset.mem_range] at hi
        have hmul : (orbitOf σ n x).card * (n / (orbitOf σ n x).card) = n :=
          Nat.mul_div_cancel' hcard_dvd
        have hdiv_pos : 0 < n / (orbitOf σ n x).card := by
          rcases Nat.eq_zero_or_pos (n / (orbitOf σ n x).card) with h0 | hp
          · rw [h0, mul_zero] at hmul; omega
          · exact hp
        have hlt : i * (n / (orbitOf σ n x).card) < n := by
          calc i * (n / (orbitOf σ n x).card)
              < (orbitOf σ n x).card * (n / (orbitOf σ n x).card) :=
                Nat.mul_lt_mul_of_pos_right hi hdiv_pos
            _ = n := hmul
        have hne : j ≠ i * (n / (orbitOf σ n x).card) := by omega
        simp [hne]
      rw [hg_deg j hj, hf_zero, map_zero, sub_self]
    have hD_eval : ∀ r : ℕ, D.eval (ζ ^ r) = 0 := by
      intro r
      simp only [D, Polynomial.eval_sub]
      rw [hg_eval ζ hζ r]
      -- Also evaluate f at ζ^r using the proof above:
      have hf_ev : (f.map (algebraMap ℕ ℂ)).eval (ζ ^ r) = ((fixedPoints (σ ^ r)).card : ℂ) := by
        rw [q85 σ hn hσn r, Nat.cast_sum]
        simp only [f, Polynomial.map_sum, Polynomial.map_pow, Polynomial.map_X,
          Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X]
        rw [Finset.sum_filter (s := Finset.univ.image (orbitOf σ n)) (p := fun o => o.card ∣ r)]
        refine Finset.sum_congr rfl fun o ho => ?_
        simp only [Finset.mem_image, Finset.mem_univ, true_and] at ho
        obtain ⟨x, rfl⟩ := ho
        set ℓ := (orbitOf σ n x).card
        have hℓ_dvd : ℓ ∣ n := (q84 σ hn hσn x).2.1
        set m := n / ℓ
        have hℓm : ℓ * m = n := Nat.mul_div_cancel' hℓ_dvd
        have hm_pos : 0 < m := by
          rcases Nat.eq_zero_or_pos m with h0 | hp
          · rw [h0, mul_zero] at hℓm; omega
          · exact hp
        set w : ℂ := ζ ^ (r * m)
        have hterm : ∀ j : ℕ, (ζ ^ r) ^ (j * m) = w ^ j := fun j => by
          simp only [w, ← pow_mul]; congr 1; ring
        simp_rw [hterm]
        by_cases hdiv : ℓ ∣ r
        · simp only [hdiv, ↓reduceIte]
          have hw1 : w = 1 := by
            obtain ⟨t, rfl⟩ := hdiv
            have hrm : ℓ * t * m = n * t := by rw [← hℓm]; ring
            have hw_eq : w = ζ ^ (n * t) := by simp only [w, hrm]
            rw [hw_eq, pow_mul, hζ.pow_eq_one, one_pow]
          simp [hw1]
        · simp only [hdiv, ↓reduceIte]
          have hw_ne1 : w ≠ 1 := by
            intro hw1
            have hndvd : n ∣ r * m := (hζ.pow_eq_one_iff_dvd _).mp hw1
            rw [← hℓm] at hndvd
            exact hdiv (Nat.dvd_of_mul_dvd_mul_right hm_pos hndvd)
          have hw_pow : w ^ ℓ = 1 := by
            simp only [w, ← pow_mul]
            have hrml : r * m * ℓ = n * r := by rw [← hℓm]; ring
            rw [hrml, pow_mul, hζ.pow_eq_one, one_pow]
          have hgeom : (w - 1) * (∑ j ∈ Finset.range ℓ, w ^ j) = 0 := by
            rw [mul_comm, geom_sum_mul, hw_pow, sub_self]
          exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hw_ne1)
      rw [hf_ev, sub_self]
    have hD_zero : D = 0 := by
      by_contra hne
      have hdeg_lt : D.natDegree < n := by
        by_contra hge
        push Not at hge
        exact Polynomial.leadingCoeff_ne_zero.mpr hne (hD_coeff D.natDegree hge)
      let R : Finset ℂ := (Finset.range n).image (fun r => ζ ^ r)
      have hR_card : R.card = n := by
        rw [Finset.card_image_of_injOn]
        · simp
        · intro a ha b hb hab
          exact hζ.injOn_pow ha hb hab
      have hR_sub : R.val ⊆ D.roots := by
        intro z hz
        rw [Finset.mem_val, Finset.mem_image] at hz
        obtain ⟨r, _, rfl⟩ := hz
        exact (Polynomial.mem_roots hne).mpr (hD_eval r)
      have hle_card : R.card ≤ D.roots.card := by
        have hnodup : R.val.Nodup := R.nodup
        have hle_ms : R.val ≤ D.roots := (Multiset.le_iff_subset hnodup).mpr hR_sub
        exact Multiset.card_le_card hle_ms
      have hroots_le : D.roots.card ≤ D.natDegree := Polynomial.card_roots' D
      omega
    apply Polynomial.ext
    intro j
    have hcoeff0 := congrArg (fun p => p.coeff j) hD_zero
    simp only [D, Polynomial.coeff_sub, Polynomial.coeff_map, Polynomial.coeff_zero,
      sub_eq_zero] at hcoeff0
    exact Nat.cast_injective hcoeff0

end OrbitsAndCSP

/-! ## Section 5: Nonexistence of universal bivariate CSP polynomials (Part 4 of `main`) -/

section NoBivarCSP

open Polynomial

/-- A polynomial over a field `K` (or `ℂ`) that vanishes on infinitely many distinct points is `0`. -/
private lemma q89 {K : Type*} [Field K] {h : Polynomial K}
    {f : ℕ → K} (hf_inj : Function.Injective f) (hroots : ∀ j : ℕ, h.eval (f j) = 0) :
    h = 0 := by
  classical
  by_contra hne
  let R : Finset K := (Finset.range (h.natDegree + 1)).image f
  have hR_card : R.card = h.natDegree + 1 := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_range]
  have hR_sub : R.val ⊆ h.roots := by
    intro z hz
    rw [Finset.mem_val, Finset.mem_image] at hz
    obtain ⟨j, _, rfl⟩ := hz
    exact (Polynomial.mem_roots hne).mpr (hroots j)
  have hle : R.card ≤ h.roots.card :=
    Multiset.card_le_card ((Multiset.le_iff_subset R.nodup).mpr hR_sub)
  have hbd : h.roots.card ≤ h.natDegree := Polynomial.card_roots' h
  omega

/-- Helper: `chainSubmodulePoly 1 a Q = ∑ s ∈ Finset.range (a + 1), X ^ s`. -/
private lemma q90 (a Q : ℕ) :
    chainSubmodulePoly 1 a Q = ∑ s ∈ Finset.range (a + 1), (Polynomial.X : Polynomial ℕ) ^ s := by
  classical
  unfold chainSubmodulePoly
  refine Finset.sum_nbij'
    (fun c => ∑ j : Fin a, (c j).val)
    (fun s j => if j.val < s then ⟨1, by omega⟩ else ⟨0, by omega⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro c _
    rw [Finset.mem_range, Nat.lt_succ_iff]
    calc ∑ j : Fin a, (c j).val ≤ ∑ _j : Fin a, 1 :=
          Finset.sum_le_sum fun j _ => Nat.lt_succ_iff.mp (c j).isLt
      _ = a := by simp
  · intro s _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro i j hij
    have : i.val ≤ j.val := hij
    simp only [Fin.le_iff_val_le_val]
    split_ifs <;> simp
    omega
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    set s := ∑ j : Fin a, (c j).val
    -- Since c : Fin a → Fin 2 is antitone, c j = 1 iff j < s
    have hones : (Finset.univ.filter (fun j : Fin a => (c j).val = 1)).card = s := by
      have hsum : s = ∑ j : Fin a, if (c j).val = 1 then 1 else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hlt : (c j).val < 2 := (c j).isLt
        split_ifs <;> omega
      rw [hsum, Finset.sum_boole]
      simp
    have hprefix : ∀ j : Fin a, (c j).val = 1 ↔ j.val < s := by
      intro j
      constructor
      · intro hj1
        have hsub : (Finset.univ.filter (fun i : Fin a => i.val ≤ j.val)) ⊆
            Finset.univ.filter (fun i : Fin a => (c i).val = 1) := by
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          have hge : (c j).val ≤ (c i).val := hc hi
          have hlt : (c i).val < 2 := (c i).isLt
          omega
        have hcard_le := Finset.card_le_card hsub
        rw [hones] at hcard_le
        have hcard_pre : (Finset.univ.filter (fun i : Fin a => i.val ≤ j.val)).card = j.val + 1 := by
          have e : { i : Fin a // i.val ≤ j.val } ≃ Fin (j.val + 1) :=
            { toFun := fun i => ⟨i.1.val, Nat.lt_succ_of_le i.2⟩
              invFun := fun k => ⟨⟨k.val, lt_of_lt_of_le k.isLt (Nat.succ_le_of_lt j.isLt)⟩,
                Nat.lt_succ_iff.mp k.isLt⟩
              left_inv := fun ⟨_, _⟩ => Subtype.ext (Fin.ext rfl)
              right_inv := fun _ => Fin.ext rfl }
          rw [← Fintype.card_coe]
          have hcoe : { i // i ∈ Finset.univ.filter (fun i : Fin a => i.val ≤ j.val) } ≃
              { i : Fin a // i.val ≤ j.val } :=
            { toFun := fun ⟨i, hi⟩ => ⟨i, (Finset.mem_filter.mp hi).2⟩
              invFun := fun ⟨i, hi⟩ => ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
              left_inv := fun ⟨_, _⟩ => rfl
              right_inv := fun ⟨_, _⟩ => rfl }
          rw [Fintype.card_congr (hcoe.trans e), Fintype.card_fin]
        omega
      · intro hjlt
        by_contra hne1
        have hj0 : (c j).val = 0 := by have := (c j).isLt; omega
        have hsub : (Finset.univ.filter (fun i : Fin a => (c i).val = 1)) ⊆
            Finset.univ.filter (fun i : Fin a => i.val < j.val) := by
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          by_contra hge
          push Not at hge
          have hle : (c i).val ≤ (c j).val := hc hge
          omega
        have hcard_le := Finset.card_le_card hsub
        rw [hones] at hcard_le
        have hcard_pre : (Finset.univ.filter (fun i : Fin a => i.val < j.val)).card = j.val := by
          have e : { i : Fin a // i.val < j.val } ≃ Fin j.val :=
            { toFun := fun i => ⟨i.1.val, i.2⟩
              invFun := fun k => ⟨⟨k.val, lt_trans k.isLt j.isLt⟩, k.isLt⟩
              left_inv := fun ⟨_, _⟩ => Subtype.ext (Fin.ext rfl)
              right_inv := fun _ => Fin.ext rfl }
          rw [← Fintype.card_coe]
          have hcoe : { i // i ∈ Finset.univ.filter (fun i : Fin a => i.val < j.val) } ≃
              { i : Fin a // i.val < j.val } :=
            { toFun := fun ⟨i, hi⟩ => ⟨i, (Finset.mem_filter.mp hi).2⟩
              invFun := fun ⟨i, hi⟩ => ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
              left_inv := fun ⟨_, _⟩ => rfl
              right_inv := fun ⟨_, _⟩ => rfl }
          rw [Fintype.card_congr (hcoe.trans e), Fintype.card_fin]
        omega
    funext j
    apply Fin.ext
    by_cases hlt : j.val < s
    · simp only [hlt, ↓reduceIte]
      exact ((hprefix j).mpr hlt).symm
    · simp only [hlt, ↓reduceIte]
      have hne1 : (c j).val ≠ 1 := fun h => hlt ((hprefix j).mp h)
      have hlt2 : (c j).val < 2 := (c j).isLt
      omega
  · intro s hs
    rw [Finset.mem_range, Nat.lt_succ_iff] at hs
    have hsum : (∑ j : Fin a, (if j.val < s then (⟨1, by omega⟩ : Fin 2) else ⟨0, by omega⟩).val) =
        ∑ j : Fin a, if j.val < s then 1 else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> rfl
    rw [hsum, Finset.sum_boole]
    simp only [Nat.cast_id]
    have e : { j // j ∈ Finset.univ.filter (fun j : Fin a => j.val < s) } ≃ Fin s :=
      { toFun := fun ⟨j, hj⟩ => ⟨j.val, (Finset.mem_filter.mp hj).2⟩
        invFun := fun k => ⟨⟨k.val, lt_of_lt_of_le k.isLt hs⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩⟩
        left_inv := fun ⟨_, _⟩ => Subtype.ext (Fin.ext rfl)
        right_inv := fun _ => Fin.ext rfl }
    rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_fin]
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    have hprod1 : (∏ j : Fin a,
        let next : ℕ := if h : j.val + 1 < a then (c ⟨j.val + 1, h⟩).val else 0
        Q ^ (next * (1 - (c j).val)) * qBinom Q (1 - next) ((c j).val - next)) = 1 := by
      refine Finset.prod_eq_one fun j _ => ?_
      dsimp only
      have hcj : (c j).val < 2 := (c j).isLt
      by_cases hj : j.val + 1 < a
      · simp only [hj, ↓reduceDIte]
        have hle : (c ⟨j.val + 1, hj⟩).val ≤ (c j).val := hc (Nat.le_succ j.val)
        have h01 : (c j).val = 0 ∨ (c j).val = 1 := by omega
        rcases h01 with h0 | h1
        · have hnext : (c ⟨j.val + 1, hj⟩).val = 0 := by omega
          simp [h0, hnext, q0]
        · have hnext : (c ⟨j.val + 1, hj⟩).val = 0 ∨ (c ⟨j.val + 1, hj⟩).val = 1 := by omega
          rcases hnext with hn0 | hn1
          · simp [h1, hn0, q2]
          · simp [h1, hn1, q0]
      · simp only [hj, ↓reduceDIte, zero_mul, pow_zero, one_mul, Nat.sub_zero]
        have h01 : (c j).val = 0 ∨ (c j).val = 1 := by omega
        rcases h01 with h0 | h1
        · simp [h0, q0]
        · simp [h1, q2]
    rw [hprod1, map_one, one_mul]

/-- Helper: `chainSubmodulePoly d 1 Q = ∑ j ∈ Finset.range (d + 1), C (qBinom Q d j) * X ^ j`. -/
private lemma q91 (d Q : ℕ) :
    chainSubmodulePoly d 1 Q =
      ∑ j ∈ Finset.range (d + 1), Polynomial.C (qBinom Q d j) * (Polynomial.X : Polynomial ℕ) ^ j := by
  classical
  unfold chainSubmodulePoly
  refine Finset.sum_nbij'
    (fun c => (c 0).val)
    (fun j _ => ⟨min j d, Nat.lt_succ_of_le (Nat.min_le_right j d)⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro c _; exact Finset.mem_range.mpr (c 0).isLt
  · intro j hj
    rw [Finset.mem_range] at hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro a b _
    rw [Subsingleton.elim a b]
  · intro c _
    funext i
    rw [Subsingleton.elim i 0]
    apply Fin.ext
    exact Nat.min_eq_left (Nat.lt_succ_iff.mp (c 0).isLt)
  · intro j hj
    rw [Finset.mem_range, Nat.lt_succ_iff] at hj
    exact Nat.min_eq_left hj
  · intro c _
    simp

/-- Helper: `∑ u ∈ us, Nat.totient u = m'` for both `isNeg = false` and `isNeg = true`. -/
private lemma q92 (m' : ℕ) (hm' : 0 < m') (isNeg : Bool) :
    (∑ u ∈ (if isNeg then (2 * m').divisors.filter (fun u => ¬ u ∣ m') else m'.divisors),
      Nat.totient u) = m' := by
  cases isNeg with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact Nat.sum_totient m'
  | true =>
    simp only [↓reduceIte]
    have hsplit : (2 * m').divisors.filter (fun u => u ∣ m') = m'.divisors := by
      ext u
      simp only [Finset.mem_filter, Nat.mem_divisors]
      constructor
      · intro ⟨_, hd⟩; exact ⟨hd, hm'.ne'⟩
      · intro ⟨hd, _⟩; exact ⟨⟨dvd_mul_of_dvd_right hd 2, by omega⟩, hd⟩
    have hadd := Finset.sum_filter_add_sum_filter_not (2 * m').divisors (fun u => u ∣ m') Nat.totient
    rw [hsplit, Nat.sum_totient m', Nat.sum_totient (2 * m')] at hadd
    omega

/-- Helper: if `u ∣ q - 1` (and `0 < q`, `0 < u`), then `orderOf (q : ZMod u) = 1`. -/
private lemma q93 {q u : ℕ} (hq : 0 < q) (hdvd : u ∣ q - 1) :
    orderOf (q : ZMod u) = 1 := by
  have hq1 : (q : ZMod u) = 1 := by
    have hmodeq : q ≡ 1 [MOD u] := ((Nat.modEq_iff_dvd' hq).mpr hdvd).symm
    simpa using (ZMod.natCast_eq_natCast_iff q 1 u).mpr hmodeq
  rw [hq1, orderOf_one]

/-- Helper: for `2 ≤ a`, `1 ≤ k < a`, `1 < Nat.choose a k`. -/
private lemma q94 {a k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < a) :
    1 < Nat.choose a k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [Nat.choose_succ_succ]
  have h1 : 1 ≤ Nat.choose m j := Nat.choose_pos (by omega)
  have h2 : 1 ≤ Nat.choose m j.succ := Nat.choose_pos (by omega)
  omega

/-- Key inequality for Part (4a): for `a ≥ 2`, `n' ≥ 1`, `1 ≤ k < a * n'`,
`((∑ s ∈ range (a+1), X^s) ^ n').coeff k < Nat.choose (a * n') k`. -/
private lemma q95 {a : ℕ} (ha : 2 ≤ a) :
    ∀ n' : ℕ, 1 ≤ n' →
      (∀ k : ℕ, ((∑ s ∈ Finset.range (a + 1), (Polynomial.X : Polynomial ℕ) ^ s) ^ n').coeff k ≤
        Nat.choose (a * n') k) ∧
      (∀ k : ℕ, 1 ≤ k → k < a * n' →
        ((∑ s ∈ Finset.range (a + 1), (Polynomial.X : Polynomial ℕ) ^ s) ^ n').coeff k <
          Nat.choose (a * n') k) := by
  set A : Polynomial ℕ := ∑ s ∈ Finset.range (a + 1), (Polynomial.X : Polynomial ℕ) ^ s
  have hA_coeff : ∀ s : ℕ, A.coeff s = if s ≤ a then 1 else 0 := by
    intro s
    simp only [A, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow]
    by_cases hs : s ≤ a
    · simp only [hs, ↓reduceIte]
      rw [Finset.sum_eq_single s]
      · simp
      · intro i _ his; simp [his.symm]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hs)) h
    · simp only [hs, ↓reduceIte]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_range] at hi
      have hne : s ≠ i := by omega
      simp [hne]
  have hB_coeff : ∀ (m k : ℕ), (((1 : Polynomial ℕ) + Polynomial.X) ^ m).coeff k = Nat.choose m k := by
    intro m k
    rw [add_comm, add_pow]
    simp only [one_pow, mul_one, Polynomial.finsetSum_coeff, Polynomial.coeff_mul_natCast,
      Polynomial.coeff_X_pow]
    by_cases hk : k ≤ m
    · rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hik; simp [hik.symm]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) h
    · rw [Nat.choose_eq_zero_of_lt (by omega)]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_range] at hi
      have hne : k ≠ i := by omega
      simp [hne]
  have hA_le_B1 : ∀ s : ℕ, A.coeff s ≤ (((1 : Polynomial ℕ) + Polynomial.X) ^ a).coeff s := by
    intro s
    rw [hA_coeff, hB_coeff]
    split_ifs with hs
    · exact Nat.choose_pos hs
    · exact Nat.zero_le _
  intro n' hn'
  induction n' with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp only [zero_add, pow_one, mul_one]
      refine ⟨fun k => by rw [← hB_coeff]; exact hA_le_B1 k, fun k hk1 hk2 => ?_⟩
      rw [hA_coeff, if_pos (le_of_lt hk2)]
      exact q94 hk1 hk2
    · obtain ⟨ih_le, ih_lt⟩ := ih hm_pos
      have hpowA : A ^ (m + 1) = A ^ m * A := pow_succ A m
      have hpowB : ((1 : Polynomial ℕ) + Polynomial.X) ^ (a * (m + 1)) =
          ((1 : Polynomial ℕ) + Polynomial.X) ^ (a * m) * ((1 : Polynomial ℕ) + Polynomial.X) ^ a := by
        rw [mul_add, mul_one, pow_add]
      have hle_all : ∀ k : ℕ, (A ^ (m + 1)).coeff k ≤ Nat.choose (a * (m + 1)) k := by
        intro k
        rw [← hB_coeff, hpowA, hpowB, Polynomial.coeff_mul, Polynomial.coeff_mul]
        refine Finset.sum_le_sum fun x _ => ?_
        exact Nat.mul_le_mul (by rw [hB_coeff]; exact ih_le x.1) (hA_le_B1 x.2)
      refine ⟨hle_all, fun k hk1 hk2 => ?_⟩
      rw [← hB_coeff, hpowA, hpowB, Polynomial.coeff_mul, Polynomial.coeff_mul]
      refine Finset.sum_lt_sum
        (fun x _ => Nat.mul_le_mul (by rw [hB_coeff]; exact ih_le x.1) (hA_le_B1 x.2)) ?_
      by_cases hka : k < a
      · refine ⟨(0, k), Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add k), ?_⟩
        have hA0 : (A ^ m).coeff 0 = 1 := by
          rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow,
            ← Polynomial.coeff_zero_eq_eval_zero, hA_coeff]
          simp
        have hB0 : (((1 : Polynomial ℕ) + Polynomial.X) ^ (a * m)).coeff 0 = 1 := by
          rw [hB_coeff, Nat.choose_zero_right]
        rw [hA0, hB0, one_mul, one_mul, hA_coeff, if_pos (le_of_lt hka), hB_coeff]
        exact q94 hk1 hka
      · by_cases hkeq : k = a
        · refine ⟨(1, a - 1), Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega), ?_⟩
          have hA1_pos : 0 < (A ^ m).coeff 1 := by
            have h1 : ∀ t : ℕ, 1 ≤ t → 0 < (A ^ t).coeff 1 := by
              intro t ht
              induction t with
              | zero => omega
              | succ r ihr =>
                rcases Nat.eq_zero_or_pos r with rfl | hr
                · rw [zero_add, pow_one, hA_coeff, if_pos (by omega)]; exact Nat.zero_lt_one
                · rw [pow_succ, Polynomial.coeff_mul]
                  have hmem : (1, 0) ∈ Finset.HasAntidiagonal.antidiagonal 1 :=
                    Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
                  have hge := Finset.single_le_sum (f := fun x : ℕ × ℕ => (A ^ r).coeff x.1 * A.coeff x.2)
                    (fun _ _ => Nat.zero_le _) hmem
                  have h0 : A.coeff 0 = 1 := by rw [hA_coeff]; simp
                  rw [h0, mul_one] at hge
                  exact lt_of_lt_of_le (ihr hr) hge
            exact h1 m hm_pos
          have hle1 : (A ^ m).coeff 1 ≤ (((1 : Polynomial ℕ) + Polynomial.X) ^ (a * m)).coeff 1 := by
            rw [hB_coeff]; exact ih_le 1
          have hlt2 : A.coeff (a - 1) < (((1 : Polynomial ℕ) + Polynomial.X) ^ a).coeff (a - 1) := by
            rw [hA_coeff, if_pos (Nat.sub_le a 1), hB_coeff]
            exact q94 (by omega) (by omega)
          exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hle1)
            (Nat.mul_lt_mul_of_pos_left hlt2 (lt_of_lt_of_le hA1_pos hle1))
        · refine ⟨(k - a, a), Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega), ?_⟩
          have hAa : A.coeff a = 1 := by rw [hA_coeff]; simp
          have hBa : (((1 : Polynomial ℕ) + Polynomial.X) ^ a).coeff a = 1 := by
            rw [hB_coeff, Nat.choose_self]
          rw [hAa, hBa, mul_one, mul_one, hB_coeff]
          exact ih_lt (k - a) (by omega) (by
            have : a * (m + 1) = a * m + a := by ring
            omega)

/-- Part (4a) of `main`: no universal bivariate polynomial `P ∈ ℂ[q][t]`. -/
theorem q96 (n k : ℕ) (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hk2 : k < n)
    (twisted : Bool) (ζ : ℂ) :
    ¬ ∃ P : Polynomial (Polynomial ℂ),
      ∀ (F : Type) [Field F] [Fintype F] (r : ℕ),
        evalBivarC P (Fintype.card F : ℂ) (ζ ^ r) =
          ((fixedPoints (cyclicShiftOnGr F k (Nat.lt_of_lt_of_le Nat.zero_lt_two hn)
            (shiftSign F k twisted) ^ r)).card : ℂ) := by
  classical
  rintro ⟨P, hP⟩
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_two hn
  -- Define H(q) = evalBivarC P q ζ ∈ ℂ[q]
  let H : Polynomial ℂ := ∑ i ∈ P.support, Polynomial.C (ζ ^ i) * P.coeff i
  have hH_eval : ∀ q : ℂ, H.eval q = evalBivarC P q ζ := by
    intro q
    simp only [H, evalBivarC, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
    rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_comm]
  -- Family 1: prime ℓ > 2*n, F_j = GaloisField ℓ ((j + 1) * φ(2n))
  obtain ⟨ℓ, hℓ_ge, hℓ_prime⟩ := Nat.exists_infinite_primes (2 * n + 1)
  have _ : Fact ℓ.Prime := ⟨hℓ_prime⟩
  have hℓ_cop : ℓ.Coprime (2 * n) :=
    (Nat.Prime.coprime_iff_not_dvd hℓ_prime).mpr fun hd => by
      have hle := Nat.le_of_dvd (by omega) hd; omega
  have hφ_pos : 0 < Nat.totient (2 * n) := Nat.totient_pos.mpr (by omega)
  have hH_fam1 : ∀ j : ℕ, H.eval ((ℓ ^ ((j + 1) * Nat.totient (2 * n)) : ℕ) : ℂ) =
      (Nat.choose n k : ℂ) := by
    intro j
    set e := (j + 1) * Nat.totient (2 * n)
    have he_ne : e ≠ 0 := Nat.mul_ne_zero (Nat.succ_ne_zero j) hφ_pos.ne'
    let F := GaloisField ℓ e
    let _ : Fintype F := Fintype.ofFinite F
    have hcard : Fintype.card F = ℓ ^ e := by
      rw [← Nat.card_eq_fintype_card]; exact GaloisField.card ℓ e he_ne
    have hchar : ringChar F = ℓ := ringChar.eq_iff.mpr (inferInstance : CharP F ℓ)
    have hspec := hP F 1
    rw [pow_one, ← hH_eval, hcard] at hspec
    rw [hspec, q82 F n k hn_pos twisted 1]
    congr 1
    rw [hcard, hchar, Nat.gcd_one_left]
    unfold fixedPointPoly
    dsimp only
    rw [Nat.div_one]
    have hfac0 : n.factorization ℓ = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun hd => by
        have hle := Nat.le_of_dvd hn_pos hd; omega
    simp only [hfac0, pow_zero, Nat.div_one]
    have hmod : (ℓ ^ e) ≡ 1 [MOD 2 * n] := by
      change ℓ ^ ((j + 1) * Nat.totient (2 * n)) ≡ 1 [MOD 2 * n]
      rw [mul_comm (j + 1), pow_mul]
      simpa using (Nat.ModEq.pow_totient hℓ_cop).pow (j + 1)
    have hdvd_sub : 2 * n ∣ ℓ ^ e - 1 :=
      (Nat.modEq_iff_dvd' (pow_pos hℓ_prime.pos e)).mp hmod.symm
    set isNeg := twisted && decide (Even k ∧ ℓ ≠ 2)
    set us := if isNeg then (2 * n).divisors.filter (fun u => ¬ u ∣ n) else n.divisors
    have hord1 : ∀ u ∈ us, orderOf ((ℓ ^ e : ℕ) : ZMod u) = 1 := by
      intro u hu
      have hu_dvd : u ∣ 2 * n := by
        cases hneg : isNeg with
        | false =>
          simp only [us, hneg, Bool.false_eq_true, ↓reduceIte, Nat.mem_divisors] at hu
          exact dvd_mul_of_dvd_right hu.1 2
        | true =>
          simp only [us, hneg, ↓reduceIte, Finset.mem_filter, Nat.mem_divisors] at hu
          exact hu.1.1
      exact q93 (pow_pos hℓ_prime.pos e) (hu_dvd.trans hdvd_sub)
    have hterm : ∀ u ∈ us,
        ((chainSubmodulePoly 1 1 ((ℓ ^ e) ^ orderOf ((ℓ ^ e : ℕ) : ZMod u))).comp
          ((Polynomial.X : Polynomial ℕ) ^ orderOf ((ℓ ^ e : ℕ) : ZMod u))) ^
          (Nat.totient u / orderOf ((ℓ ^ e : ℕ) : ZMod u)) =
        (1 + (Polynomial.X : Polynomial ℕ)) ^ Nat.totient u := by
      intro u hu
      rw [hord1 u hu, pow_one, pow_one, Nat.div_one, Polynomial.comp_X, q90]
      simp [Finset.sum_range_succ]
    rw [Finset.prod_congr rfl hterm, Finset.prod_pow_eq_pow_sum, q92 n hn_pos isNeg]
    -- Coefficient of X^k in (1 + X)^n is Nat.choose n k
    rw [add_comm, add_pow]
    simp only [one_pow, mul_one, Polynomial.finsetSum_coeff, Polynomial.coeff_mul_natCast,
      Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hik; simp [hik.symm]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (le_of_lt hk2))) h
  -- Deduce H = C (Nat.choose n k : ℂ)
  have hH_const : H = Polynomial.C (Nat.choose n k : ℂ) := by
    have hsub0 : H - Polynomial.C (Nat.choose n k : ℂ) = 0 := by
      refine q89
        (f := fun j : ℕ => ((ℓ ^ ((j + 1) * Nat.totient (2 * n)) : ℕ) : ℂ)) ?_ ?_
      · intro j₁ j₂ heq
        have hnat : ℓ ^ ((j₁ + 1) * Nat.totient (2 * n)) = ℓ ^ ((j₂ + 1) * Nat.totient (2 * n)) :=
          Nat.cast_injective heq
        have hexp := Nat.pow_right_injective hℓ_prime.one_lt hnat
        have := Nat.eq_of_mul_eq_mul_right hφ_pos hexp
        omega
      · intro j
        rw [Polynomial.eval_sub, Polynomial.eval_C, hH_fam1 j, sub_self]
    exact sub_eq_zero.mp hsub0
  -- Single field in characteristic p ∣ n contradicts H = C (Nat.choose n k)
  obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  have _ : Fact p.Prime := ⟨hp_prime⟩
  set e₀ := n.factorization p
  have he₀_pos : 0 < e₀ := Nat.Prime.factorization_pos_of_dvd hp_prime hn_pos.ne' hp_dvd
  set a := p ^ e₀
  have ha_ge2 : 2 ≤ a := by
    calc 2 ≤ p := hp_prime.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ e₀ := Nat.pow_le_pow_right hp_prime.pos he₀_pos
  have ha_dvd : a ∣ n := Nat.ordProj_dvd n p
  set n' := n / a
  have han' : a * n' = n := Nat.mul_div_cancel' ha_dvd
  have hn'_pos : 0 < n' := by
    rcases Nat.eq_zero_or_pos n' with h0 | hp
    · rw [h0, mul_zero] at han'; omega
    · exact hp
  have hp_cop_n' : p.Coprime n' := Nat.coprime_ordCompl hp_prime hn_pos.ne'
  set M := if p = 2 then n' else 2 * n'
  have hM_pos : 0 < M := by
    dsimp only [M]; split_ifs <;> omega
  have hp_cop_M : p.Coprime M := by
    dsimp only [M]
    split_ifs with hp2
    · exact hp_cop_n'
    · have hp_cop2 : p.Coprime 2 := (Nat.Prime.coprime_iff_not_dvd hp_prime).mpr fun hd =>
        hp2 ((Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_two).mp hd)
      exact hp_cop2.mul_right hp_cop_n'
  have hφM_pos : 0 < Nat.totient M := Nat.totient_pos.mpr hM_pos
  let F' := GaloisField p (Nat.totient M)
  let _ : Fintype F' := Fintype.ofFinite F'
  have hcard' : Fintype.card F' = p ^ Nat.totient M := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p (Nat.totient M) hφM_pos.ne'
  have hchar' : ringChar F' = p := ringChar.eq_iff.mpr (inferInstance : CharP F' p)
  have hspec' := hP F' 1
  rw [pow_one, ← hH_eval, hH_const, Polynomial.eval_C,
    q82 F' n k hn_pos twisted 1,
    hcard', hchar', Nat.gcd_one_left] at hspec'
  have hnat_eq : Nat.choose n k =
      (fixedPointPoly (p ^ Nat.totient M) p n 1 (twisted && decide (Even k ∧ p ≠ 2))).coeff k :=
    Nat.cast_injective hspec'
  have hfp_eq :
      fixedPointPoly (p ^ Nat.totient M) p n 1 (twisted && decide (Even k ∧ p ≠ 2)) =
        (∑ s ∈ Finset.range (a + 1), (Polynomial.X : Polynomial ℕ) ^ s) ^ n' := by
    unfold fixedPointPoly
    dsimp only
    rw [Nat.div_one]
    have hmodM : p ^ Nat.totient M ≡ 1 [MOD M] := Nat.ModEq.pow_totient hp_cop_M
    have hdvd_subM : M ∣ p ^ Nat.totient M - 1 :=
      (Nat.modEq_iff_dvd' (pow_pos hp_prime.pos _)).mp hmodM.symm
    set isNeg' := twisted && decide (Even k ∧ p ≠ 2)
    set us' := if isNeg' then (2 * n').divisors.filter (fun u => ¬ u ∣ n') else n'.divisors
    have hord1' : ∀ u ∈ us', orderOf ((p ^ Nat.totient M : ℕ) : ZMod u) = 1 := by
      intro u hu
      have hu_dvd_M : u ∣ M := by
        cases hneg : isNeg' with
        | false =>
          simp only [us', hneg, Bool.false_eq_true, ↓reduceIte, Nat.mem_divisors] at hu
          dsimp only [M]; split_ifs
          · exact hu.1
          · exact dvd_mul_of_dvd_right hu.1 2
        | true =>
          simp only [us', hneg, ↓reduceIte, Finset.mem_filter, Nat.mem_divisors] at hu
          have hp_ne2 : p ≠ 2 := by
            have : twisted = true ∧ (Even k ∧ p ≠ 2) := by simpa [isNeg'] using hneg
            exact this.2.2
          simp only [M, hp_ne2, ↓reduceIte]
          exact hu.1.1
      exact q93 (pow_pos hp_prime.pos _) (hu_dvd_M.trans hdvd_subM)
    have hterm' : ∀ u ∈ us',
        ((chainSubmodulePoly 1 a ((p ^ Nat.totient M) ^ orderOf ((p ^ Nat.totient M : ℕ) : ZMod u))).comp
          ((Polynomial.X : Polynomial ℕ) ^ orderOf ((p ^ Nat.totient M : ℕ) : ZMod u))) ^
          (Nat.totient u / orderOf ((p ^ Nat.totient M : ℕ) : ZMod u)) =
        (∑ s ∈ Finset.range (a + 1), (Polynomial.X : Polynomial ℕ) ^ s) ^ Nat.totient u := by
      intro u hu
      rw [hord1' u hu, pow_one, pow_one, Nat.div_one, Polynomial.comp_X, q90]
    rw [Finset.prod_congr rfl hterm', Finset.prod_pow_eq_pow_sum, q92 n' hn'_pos isNeg']
  rw [hfp_eq] at hnat_eq
  have hlt := (q95 ha_ge2 n' hn'_pos).2 k hk1 (han'.symm ▸ hk2)
  rw [han'] at hlt
  omega

/-- Gaussian polynomial `[m choose j]_q ∈ ℤ[q]`. -/
noncomputable def q97 : ℕ → ℕ → Polynomial ℤ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | m + 1, j + 1 => Polynomial.X ^ (j + 1) * q97 m (j + 1) + q97 m j

private lemma q98 : ∀ m j : ℕ, m < j → q97 m j = 0
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | m + 1, j + 1, h => by
    simp only [q97]
    rw [q98 m (j + 1) (by omega),
      q98 m j (by omega)]
    simp

private lemma q99 (q : ℕ) :
    ∀ m j : ℕ, (q97 m j).eval (q : ℤ) = (qBinom q m j : ℤ)
  | _, 0 => by simp [q97, qBinom]
  | 0, _ + 1 => by simp [q97, qBinom]
  | m + 1, j + 1 => by
    simp only [q97, qBinom, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, q99]
    push_cast; ring

private lemma q100 :
    ∀ (m j : ℕ), j ≤ m →
      (q97 m j).natDegree = j * (m - j) ∧ (q97 m j).leadingCoeff = 1
  | m, 0, _ => by simp [q97]
  | 0, j + 1, h => absurd h (by omega)
  | m + 1, j + 1, h => by
    simp only [q97]
    by_cases hjm : j = m
    · subst hjm
      rw [q98 j (j + 1) (Nat.lt_succ_self j), mul_zero, zero_add]
      have ⟨hd, hl⟩ := q100 j j le_rfl
      simp [hd, hl]
    · have hj1 : j + 1 ≤ m := by omega
      have hj0 : j ≤ m := by omega
      obtain ⟨hd1, hl1⟩ := q100 m (j + 1) hj1
      obtain ⟨hd0, hl0⟩ := q100 m j hj0
      have hne1 : q97 m (j + 1) ≠ 0 := fun h0 => by
        rw [h0, Polynomial.leadingCoeff_zero] at hl1; exact zero_ne_one hl1
      have hne0 : q97 m j ≠ 0 := fun h0 => by
        rw [h0, Polynomial.leadingCoeff_zero] at hl0; exact zero_ne_one hl0
      have hX_monic : ((Polynomial.X : Polynomial ℤ) ^ (j + 1)).Monic := Polynomial.monic_X_pow (j + 1)
      have hdeg_lhs : ((Polynomial.X : Polynomial ℤ) ^ (j + 1) * q97 m (j + 1)).natDegree =
          (j + 1) * (m - j) := by
        rw [hX_monic.natDegree_mul' hne1, Polynomial.natDegree_X_pow, hd1]
        have hsub : m - j = 1 + (m - (j + 1)) := by omega
        rw [hsub]; ring
      have hlc_lhs : ((Polynomial.X : Polynomial ℤ) ^ (j + 1) * q97 m (j + 1)).leadingCoeff = 1 := by
        rw [Polynomial.leadingCoeff_mul, hX_monic.leadingCoeff, hl1, one_mul]
      have hlt_deg : (q97 m j).natDegree <
          ((Polynomial.X : Polynomial ℤ) ^ (j + 1) * q97 m (j + 1)).natDegree := by
        rw [hd0, hdeg_lhs]
        have hmj : 0 < m - j := by omega
        nlinarith
      have hsub_eq : m + 1 - (j + 1) = m - j := by omega
      refine ⟨?_, ?_⟩
      · rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt_deg, hdeg_lhs, hsub_eq]
      · rw [Polynomial.leadingCoeff_add_of_degree_lt' (Polynomial.degree_lt_degree hlt_deg), hlc_lhs]

/-- Cauchy-Schwarz degree bound on coefficients of `(∑ s ≤ d, [d choose s]_q * Y^s) ^ t`. -/
private lemma q101 (d : ℕ) :
    ∀ (t : ℕ), 1 ≤ t → ∀ (r M : ℕ),
      (((∑ s ∈ Finset.range (d + 1),
          Polynomial.C (q97 d s) * (Polynomial.X : Polynomial (Polynomial ℤ)) ^ s) ^ t).coeff r).coeff M ≠ 0 →
        r ≤ t * d ∧ t * M ≤ r * (t * d - r) := by
  set B : Polynomial (Polynomial ℤ) :=
    ∑ s ∈ Finset.range (d + 1),
      Polynomial.C (q97 d s) * (Polynomial.X : Polynomial (Polynomial ℤ)) ^ s
  have hB_coeff : ∀ r : ℕ, B.coeff r = if r ≤ d then q97 d r else 0 := by
    intro r
    simp only [B, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hr : r ≤ d
    · simp only [hr, ↓reduceIte]
      rw [Finset.sum_eq_single r]
      · simp
      · intro s _ hsr; simp [hsr.symm]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)) h
    · simp only [hr, ↓reduceIte]
      refine Finset.sum_eq_zero fun s hs => ?_
      rw [Finset.mem_range] at hs
      have hne : r ≠ s := by omega
      simp [hne]
  intro t ht
  induction t with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · intro r M hne
      simp only [zero_add, pow_one, one_mul] at hne ⊢
      rw [hB_coeff] at hne
      by_cases hrd : r ≤ d
      · rw [if_pos hrd] at hne
        have hle_deg : M ≤ (q97 d r).natDegree := Polynomial.le_natDegree_of_ne_zero hne
        rw [(q100 d r hrd).1] at hle_deg
        exact ⟨hrd, hle_deg⟩
      · rw [if_neg hrd, Polynomial.coeff_zero] at hne
        exact absurd rfl hne
    · intro r M hne
      rw [pow_succ, Polynomial.coeff_mul, Polynomial.finsetSum_coeff] at hne
      obtain ⟨⟨r₁, r₂⟩, hmem_r, hterm_r⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hmem_r
      rw [Polynomial.coeff_mul] at hterm_r
      obtain ⟨⟨M₁, M₂⟩, hmem_M, hterm_M⟩ := Finset.exists_ne_zero_of_sum_ne_zero hterm_r
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hmem_M
      have hne1 : ((B ^ m).coeff r₁).coeff M₁ ≠ 0 := left_ne_zero_of_mul hterm_M
      have hne2 : (B.coeff r₂).coeff M₂ ≠ 0 := right_ne_zero_of_mul hterm_M
      obtain ⟨hr₁_le, hM₁_le⟩ := ih hm_pos r₁ M₁ hne1
      rw [hB_coeff] at hne2
      have hr₂_le : r₂ ≤ d := by
        by_contra hgt; rw [if_neg hgt, Polynomial.coeff_zero] at hne2; exact hne2 rfl
      rw [if_pos hr₂_le] at hne2
      have hM₂_le : M₂ ≤ r₂ * (d - r₂) := by
        have := Polynomial.le_natDegree_of_ne_zero hne2
        rwa [(q100 d r₂ hr₂_le).1] at this
      have hr_le : r ≤ (m + 1) * d := by
        have : (m + 1) * d = m * d + d := by ring
        omega
      refine ⟨hr_le, ?_⟩
      -- Pure integer Cauchy-Schwarz: t * [(t+1)(M₁+M₂) ≤ (r₁+r₂)((t+1)d - (r₁+r₂))]
      zify [hr_le, hr₁_le, hr₂_le] at hM₁_le hM₂_le ⊢
      have hcs : (0 : ℤ) ≤ ((r₁ : ℤ) - (m : ℤ) * (r₂ : ℤ)) ^ 2 := sq_nonneg _
      have hm_zpos : (0 : ℤ) < (m : ℤ) := Nat.cast_pos.mpr hm_pos
      have hr_z : (r : ℤ) = (r₁ : ℤ) + (r₂ : ℤ) := by exact_mod_cast hmem_r.symm
      have hM_z : (M : ℤ) = (M₁ : ℤ) + (M₂ : ℤ) := by exact_mod_cast hmem_M.symm
      rw [hr_z, hM_z]
      have h1 : ((m : ℤ) + 1) * ((m : ℤ) * (M₁ : ℤ)) ≤
          ((m : ℤ) + 1) * ((r₁ : ℤ) * ((m : ℤ) * (d : ℤ) - (r₁ : ℤ))) :=
        mul_le_mul_of_nonneg_left hM₁_le (by positivity)
      have h2 : (m : ℤ) * ((m : ℤ) + 1) * (M₂ : ℤ) ≤
          (m : ℤ) * ((m : ℤ) + 1) * ((r₂ : ℤ) * ((d : ℤ) - (r₂ : ℤ))) :=
        mul_le_mul_of_nonneg_left hM₂_le (by positivity)
      have hid : (m : ℤ) * (((r₁ : ℤ) + (r₂ : ℤ)) * (((m : ℤ) + 1) * (d : ℤ) - ((r₁ : ℤ) + (r₂ : ℤ)))) -
          (((m : ℤ) + 1) * ((r₁ : ℤ) * ((m : ℤ) * (d : ℤ) - (r₁ : ℤ))) +
            (m : ℤ) * ((m : ℤ) + 1) * ((r₂ : ℤ) * ((d : ℤ) - (r₂ : ℤ)))) =
          ((r₁ : ℤ) - (m : ℤ) * (r₂ : ℤ)) ^ 2 := by ring
      have hmul : (m : ℤ) * (((m : ℤ) + 1) * ((M₁ : ℤ) + (M₂ : ℤ))) ≤
          (m : ℤ) * (((r₁ : ℤ) + (r₂ : ℤ)) * (((m : ℤ) + 1) * (d : ℤ) - ((r₁ : ℤ) + (r₂ : ℤ)))) := by
        linarith
      exact le_of_mul_le_mul_left hmul hm_zpos

/-- Part (4b) of `main`: no universal bivariate integer polynomial `P ∈ ℤ[q][t]`, even
restricted to split fields with `2 * n ∣ |F| - 1`. -/
theorem q102 (n k : ℕ) (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hk2 : k < n)
    (twisted : Bool) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ n) :
    ¬ ∃ P : Polynomial (Polynomial ℤ),
      ∀ (F : Type) [Field F] [Fintype F],
        (2 * n ∣ Fintype.card F - 1) →
        ∀ r : ℕ,
          evalBivarZ P (Fintype.card F : ℂ) (ζ ^ r) =
            ((fixedPoints (cyclicShiftOnGr F k (Nat.lt_of_lt_of_le Nat.zero_lt_two hn)
              (shiftSign F k twisted) ^ r)).card : ℂ) := by
  classical
  rintro ⟨P, hP⟩
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_two hn
  obtain ⟨ℓ, hℓ_prime, hℓ_dvd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  set d := n / ℓ
  have hℓd : ℓ * d = n := Nat.mul_div_cancel' hℓ_dvd
  have hd_pos : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h0 | hp
    · rw [h0, mul_zero] at hℓd; omega
    · exact hp
  set ζ' : ℂ := ζ ^ d
  have hζ' : IsPrimitiveRoot ζ' ℓ := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨by simp only [ζ', ← pow_mul, mul_comm d ℓ, hℓd, hζ.pow_eq_one], fun t ht => ?_⟩
    simp only [ζ', ← pow_mul] at ht
    have hndvd : n ∣ d * t := (hζ.pow_eq_one_iff_dvd _).mp ht
    rw [← hℓd, mul_comm ℓ d] at hndvd
    exact Nat.dvd_of_mul_dvd_mul_left hd_pos hndvd
  -- Prime p > 2 * n to construct infinitely many split fields F_j with 2*n ∣ |F_j| - 1
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (2 * n + 1)
  have _ : Fact p.Prime := ⟨hp_prime⟩
  have hp_cop : p.Coprime (2 * n) :=
    (Nat.Prime.coprime_iff_not_dvd hp_prime).mpr fun hd => by
      have hle := Nat.le_of_dvd (by omega) hd; omega
  have hφ_pos : 0 < Nat.totient (2 * n) := Nat.totient_pos.mpr (by omega)
  have hsplit_field : ∀ j : ℕ,
      let e := (j + 1) * Nat.totient (2 * n)
      let F := GaloisField p e
      let _ : Fintype F := Fintype.ofFinite F
      Fintype.card F = p ^ e ∧ ringChar F = p ∧ 2 * n ∣ Fintype.card F - 1 := by
    intro j
    set e := (j + 1) * Nat.totient (2 * n)
    have he_ne : e ≠ 0 := Nat.mul_ne_zero (Nat.succ_ne_zero j) hφ_pos.ne'
    let F := GaloisField p e
    let _ : Fintype F := Fintype.ofFinite F
    have hcard : Fintype.card F = p ^ e := by
      rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p e he_ne
    have hchar : ringChar F = p := ringChar.eq_iff.mpr (inferInstance : CharP F p)
    have hmod : p ^ e ≡ 1 [MOD 2 * n] := by
      change p ^ ((j + 1) * Nat.totient (2 * n)) ≡ 1 [MOD 2 * n]
      rw [mul_comm (j + 1), pow_mul]
      simpa using (Nat.ModEq.pow_totient hp_cop).pow (j + 1)
    have hdvd : 2 * n ∣ Fintype.card F - 1 := by
      rw [hcard]; exact (Nat.modEq_iff_dvd' (pow_pos hp_prime.pos e)).mp hmod.symm
    exact ⟨hcard, hchar, hdvd⟩
  -- Helper: evalBivarZ P q t = (∑ i ∈ P.support, C (t^i) * (P.coeff i).map ℤ→ℂ).eval q
  have hevalBivarZ : ∀ (q t : ℂ),
      evalBivarZ P q t =
        (∑ i ∈ P.support, Polynomial.C (t ^ i) * (P.coeff i).map (Int.castRingHom ℂ)).eval q := by
    intro q t
    simp only [evalBivarZ, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
    rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.eval_map, mul_comm]
    rfl
  -- At r = 0: H₁(q) = ∑ i ∈ P.support, P.coeff i = q97 n k
  let H₁ : Polynomial ℤ := ∑ i ∈ P.support, P.coeff i
  have hH₁_eq : H₁ = q97 n k := by
    have hmap_eq : H₁.map (Int.castRingHom ℂ) = (q97 n k).map (Int.castRingHom ℂ) := by
      apply sub_eq_zero.mp
      refine q89
        (f := fun j : ℕ => ((p ^ ((j + 1) * Nat.totient (2 * n)) : ℕ) : ℂ)) ?_ ?_
      · intro j₁ j₂ heq
        have hnat : p ^ ((j₁ + 1) * Nat.totient (2 * n)) = p ^ ((j₂ + 1) * Nat.totient (2 * n)) :=
          Nat.cast_injective heq
        have hexp := Nat.pow_right_injective hp_prime.one_lt hnat
        have := Nat.eq_of_mul_eq_mul_right hφ_pos hexp
        omega
      · intro j
        obtain ⟨hcard, hchar, hdvd⟩ := hsplit_field j
        set e := (j + 1) * Nat.totient (2 * n)
        let F := GaloisField p e
        let _ : Fintype F := Fintype.ofFinite F
        have hspec := hP F hdvd 0
        rw [pow_zero, hevalBivarZ, hcard] at hspec
        have hLHS : (H₁.map (Int.castRingHom ℂ)).eval ((p ^ e : ℕ) : ℂ) =
            (∑ i ∈ P.support, Polynomial.C ((1 : ℂ) ^ i) * (P.coeff i).map (Int.castRingHom ℂ)).eval
              ((p ^ e : ℕ) : ℂ) := by
          simp [H₁, Polynomial.map_sum]
        rw [Polynomial.eval_sub, hLHS, hspec,
          q82 F n k hn_pos twisted 0,
          hcard, hchar, Nat.gcd_zero_left]
        have hfp0 : (fixedPointPoly (p ^ e) p n n (twisted && decide (Even k ∧ p ≠ 2))).coeff k =
            qBinom (p ^ e) n k := by
          unfold fixedPointPoly
          dsimp only
          rw [Nat.div_self hn_pos, Nat.factorization_one, Finsupp.coe_zero, Pi.zero_apply,
            pow_zero, Nat.div_one]
          set isNeg := twisted && decide (Even k ∧ p ≠ 2)
          set us := if isNeg then (2 * 1).divisors.filter (fun u => ¬ u ∣ 1) else (1 : ℕ).divisors
          have hord1 : ∀ u ∈ us, orderOf ((p ^ e : ℕ) : ZMod u) = 1 := by
            intro u hu
            have hu_dvd : u ∣ 2 * n := by
              cases hneg : isNeg with
              | false =>
                simp only [us, hneg, Bool.false_eq_true, ↓reduceIte, Nat.divisors_one,
                  Finset.mem_singleton] at hu
                subst hu; exact one_dvd _
              | true =>
                simp only [us, hneg, ↓reduceIte, mul_one, Finset.mem_filter, Nat.mem_divisors] at hu
                exact hu.1.1.trans (dvd_mul_right 2 n)
            exact q93 (pow_pos hp_prime.pos e)
              (hu_dvd.trans (hcard ▸ hdvd))
          have hterm : ∀ u ∈ us,
              ((chainSubmodulePoly n 1 ((p ^ e) ^ orderOf ((p ^ e : ℕ) : ZMod u))).comp
                ((Polynomial.X : Polynomial ℕ) ^ orderOf ((p ^ e : ℕ) : ZMod u))) ^
                (Nat.totient u / orderOf ((p ^ e : ℕ) : ZMod u)) =
              (chainSubmodulePoly n 1 (p ^ e)) ^ Nat.totient u := by
            intro u hu
            rw [hord1 u hu, pow_one, pow_one, Nat.div_one, Polynomial.comp_X]
          rw [Finset.prod_congr rfl hterm, Finset.prod_pow_eq_pow_sum,
            q92 1 Nat.one_pos isNeg, pow_one, q91]
          simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          rw [Finset.sum_eq_single k]
          · simp
          · intro i _ hik; simp [hik.symm]
          · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (le_of_lt hk2))) h
        rw [hfp0]
        have hRHS : ((q97 n k).map (Int.castRingHom ℂ)).eval ((p ^ e : ℕ) : ℂ) =
            (qBinom (p ^ e) n k : ℂ) := by
          rw [Polynomial.eval_map]
          have hhom := Polynomial.hom_eval₂ (q97 n k) (RingHom.id ℤ) (Int.castRingHom ℂ) ((p ^ e : ℕ) : ℤ)
          rw [RingHom.comp_id] at hhom
          change Polynomial.eval₂ (Int.castRingHom ℂ) ((Int.castRingHom ℂ) ((p ^ e : ℕ) : ℤ)) (q97 n k) = _
          rw [← hhom]
          change (Int.castRingHom ℂ) ((q97 n k).eval ((p ^ e : ℕ) : ℤ)) = _
          rw [q99]
          simp
        rw [hRHS, sub_self]
    apply Polynomial.ext
    intro j
    have := congrArg (fun f => f.coeff j) hmap_eq
    simp only [Polynomial.coeff_map, eq_intCast] at this
    exact Int.cast_injective this
  -- At r = d: H₂(q) = ∑ i ∈ P.support, C (ζ'^i) * (P.coeff i).map ℤ→ℂ = S.map ℤ→ℂ
  let S_poly : Polynomial (Polynomial ℤ) :=
    (∑ s ∈ Finset.range (d + 1),
      Polynomial.C (q97 d s) * (Polynomial.X : Polynomial (Polynomial ℤ)) ^ s) ^ ℓ
  let S : Polynomial ℤ := S_poly.coeff k
  let H₂ : Polynomial ℂ :=
    ∑ i ∈ P.support, Polynomial.C (ζ' ^ i) * (P.coeff i).map (Int.castRingHom ℂ)
  have hH₂_eq : H₂ = S.map (Int.castRingHom ℂ) := by
    apply sub_eq_zero.mp
    refine q89
      (f := fun j : ℕ => ((p ^ ((j + 1) * Nat.totient (2 * n)) : ℕ) : ℂ)) ?_ ?_
    · intro j₁ j₂ heq
      have hnat : p ^ ((j₁ + 1) * Nat.totient (2 * n)) = p ^ ((j₂ + 1) * Nat.totient (2 * n)) :=
        Nat.cast_injective heq
      have hexp := Nat.pow_right_injective hp_prime.one_lt hnat
      have := Nat.eq_of_mul_eq_mul_right hφ_pos hexp
      omega
    · intro j
      obtain ⟨hcard, hchar, hdvd⟩ := hsplit_field j
      set e := (j + 1) * Nat.totient (2 * n)
      let F := GaloisField p e
      let _ : Fintype F := Fintype.ofFinite F
      have hspec := hP F hdvd d
      rw [hevalBivarZ, hcard] at hspec
      rw [Polynomial.eval_sub]
      change H₂.eval ((p ^ e : ℕ) : ℂ) - (S.map (Int.castRingHom ℂ)).eval ((p ^ e : ℕ) : ℂ) = 0
      rw [hspec, q82 F n k hn_pos twisted d,
        hcard, hchar]
      have hgcd_dn : Nat.gcd d n = d := Nat.gcd_eq_left ⟨ℓ, by rw [mul_comm]; exact hℓd.symm⟩
      rw [hgcd_dn]
      have hnd : n / d = ℓ := by rw [← hℓd, Nat.mul_div_cancel _ hd_pos]
      have hfp_d : fixedPointPoly (p ^ e) p n d (twisted && decide (Even k ∧ p ≠ 2)) =
          (chainSubmodulePoly d 1 (p ^ e)) ^ ℓ := by
        unfold fixedPointPoly
        dsimp only
        rw [hnd]
        have hfac0 : ℓ.factorization p = 0 :=
          Nat.factorization_eq_zero_of_not_dvd fun hd => by
            have hle1 := Nat.le_of_dvd hℓ_prime.pos hd
            have hle2 := Nat.le_of_dvd hn_pos hℓ_dvd
            omega
        simp only [hfac0, pow_zero, Nat.div_one]
        set isNeg := twisted && decide (Even k ∧ p ≠ 2)
        set us := if isNeg then (2 * ℓ).divisors.filter (fun u => ¬ u ∣ ℓ) else ℓ.divisors
        have hord1 : ∀ u ∈ us, orderOf ((p ^ e : ℕ) : ZMod u) = 1 := by
          intro u hu
          have hu_dvd : u ∣ 2 * n := by
            cases hneg : isNeg with
            | false =>
              simp only [us, hneg, Bool.false_eq_true, ↓reduceIte, Nat.mem_divisors] at hu
              exact (hu.1.trans hℓ_dvd).trans (dvd_mul_left n 2)
            | true =>
              simp only [us, hneg, ↓reduceIte, Finset.mem_filter, Nat.mem_divisors] at hu
              exact hu.1.1.trans (Nat.mul_dvd_mul_left 2 hℓ_dvd)
          exact q93 (pow_pos hp_prime.pos e)
            (hu_dvd.trans (hcard ▸ hdvd))
        have hterm : ∀ u ∈ us,
            ((chainSubmodulePoly d 1 ((p ^ e) ^ orderOf ((p ^ e : ℕ) : ZMod u))).comp
              ((Polynomial.X : Polynomial ℕ) ^ orderOf ((p ^ e : ℕ) : ZMod u))) ^
              (Nat.totient u / orderOf ((p ^ e : ℕ) : ZMod u)) =
            (chainSubmodulePoly d 1 (p ^ e)) ^ Nat.totient u := by
          intro u hu
          rw [hord1 u hu, pow_one, pow_one, Nat.div_one, Polynomial.comp_X]
        rw [Finset.prod_congr rfl hterm, Finset.prod_pow_eq_pow_sum,
          q92 ℓ hℓ_prime.pos isNeg]
      rw [hfp_d]
      -- Show (S.map ℤ→ℂ).eval (p^e) = (((chainSubmodulePoly d 1 (p^e))^ℓ).coeff k : ℂ)
      have hS_eval : (S.map (Int.castRingHom ℂ)).eval ((p ^ e : ℕ) : ℂ) =
          ((((chainSubmodulePoly d 1 (p ^ e)) ^ ℓ).coeff k : ℕ) : ℂ) := by
        let φ : Polynomial ℤ →+* ℂ := Polynomial.eval₂RingHom (Int.castRingHom ℂ) ((p ^ e : ℕ) : ℂ)
        have hφ_S : φ S = (S.map (Int.castRingHom ℂ)).eval ((p ^ e : ℕ) : ℂ) := by
          simp [φ, Polynomial.eval_map]
        rw [← hφ_S]
        have hcoeff_map : φ S = (S_poly.map φ).coeff k := by
          simp [S, Polynomial.coeff_map]
        rw [hcoeff_map]
        have hSpoly_map : S_poly.map φ =
            ((chainSubmodulePoly d 1 (p ^ e)) ^ ℓ).map (Nat.castRingHom ℂ) := by
          simp only [S_poly, Polynomial.map_pow, Polynomial.map_sum, Polynomial.map_mul,
            Polynomial.map_C, Polynomial.map_X, q91]
          congr 1
          refine Finset.sum_congr rfl fun s _ => ?_
          congr 1
          have hφ_eval : φ (q97 d s) = (qBinom (p ^ e) d s : ℂ) := by
            have hhom := Polynomial.hom_eval₂ (q97 d s) (RingHom.id ℤ) (Int.castRingHom ℂ) ((p ^ e : ℕ) : ℤ)
            rw [RingHom.comp_id] at hhom
            change Polynomial.eval₂ (Int.castRingHom ℂ) ((Int.castRingHom ℂ) ((p ^ e : ℕ) : ℤ)) (q97 d s) = _
            rw [← hhom]
            change (Int.castRingHom ℂ) ((q97 d s).eval ((p ^ e : ℕ) : ℤ)) = _
            rw [q99]
            simp
          rw [hφ_eval]
          simp
        rw [hSpoly_map, Polynomial.coeff_map]
        simp
      rw [hS_eval, sub_self]
  -- Extract top coefficient M₀ = k * (n - k) into univariate g ∈ ℤ[t]
  set M₀ := k * (n - k)
  let g : Polynomial ℤ := ∑ i ∈ P.support, Polynomial.monomial i ((P.coeff i).coeff M₀)
  have hg_eval1 : g.eval 1 = 1 := by
    have h1 : g.eval 1 = H₁.coeff M₀ := by
      simp only [g, H₁, Polynomial.eval_finsetSum, Polynomial.eval_monomial, one_pow, mul_one,
        Polynomial.finsetSum_coeff]
    rw [h1, hH₁_eq]
    have ⟨hdeg, hlc⟩ := q100 n k (le_of_lt hk2)
    change (q97 n k).coeff (k * (n - k)) = 1
    rw [← hdeg]
    exact hlc
  have hg_eval_zeta : (g.map (Int.castRingHom ℂ)).eval ζ' = 0 := by
    have h2 : (g.map (Int.castRingHom ℂ)).eval ζ' = H₂.coeff M₀ := by
      simp only [g, H₂, Polynomial.map_sum, Polynomial.map_monomial, Polynomial.eval_finsetSum,
        Polynomial.eval_monomial, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
        Polynomial.coeff_map, eq_intCast]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [h2, hH₂_eq, Polynomial.coeff_map, eq_intCast]
    have hS0 : S.coeff M₀ = 0 := by
      by_contra hne
      have hbd := (q101 d ℓ hℓ_prime.one_le k M₀ hne).2
      rw [hℓd] at hbd
      have hM0_eq : k * (n - k) = M₀ := rfl
      rw [hM0_eq] at hbd
      have hM0_pos : 0 < M₀ := Nat.mul_pos hk1 (Nat.sub_pos_of_lt hk2)
      have hℓ_ge2 : 2 ≤ ℓ := hℓ_prime.two_le
      nlinarith
    simp [hS0]
  -- cyclotomic ℓ ℤ = minpoly ℤ ζ' ∣ g in ℤ[t]
  have hdvd_g : Polynomial.cyclotomic ℓ ℤ ∣ g := by
    rw [Polynomial.cyclotomic_eq_minpoly hζ' hℓ_prime.pos]
    apply minpoly.isIntegrallyClosed_dvd (hζ'.isIntegral hℓ_prime.pos)
    simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using hg_eval_zeta
  -- Evaluate at 1: ℓ ∣ 1, contradiction!
  obtain ⟨q_poly, hq_poly⟩ := hdvd_g
  have hev := congrArg (fun f : Polynomial ℤ => f.eval 1) hq_poly
  rw [hg_eval1, Polynomial.eval_mul] at hev
  have hcyc1 : (Polynomial.cyclotomic ℓ ℤ).eval 1 = (ℓ : ℤ) := by
    have _ : Fact ℓ.Prime := ⟨hℓ_prime⟩
    rw [Polynomial.cyclotomic_prime ℤ ℓ]
    simp [Polynomial.eval_finsetSum]
  rw [hcyc1] at hev
  have hℓ_dvd1 : (ℓ : ℤ) ∣ 1 := ⟨q_poly.eval 1, hev⟩
  have hℓ_le1 : ℓ ≤ 1 := by
    have := Int.le_of_dvd one_pos hℓ_dvd1
    exact_mod_cast this
  exact absurd hℓ_le1 (not_le_of_gt hℓ_prime.one_lt)

end NoBivarCSP

end OMA.P_mo_337798

theorem OMA.solution : type_of% @OMA.S_mo_337798.main := by
  constructor
  · intro F _ _ n k hn hk twisted
    dsimp only
    set σ := OMA.S_mo_337798.cyclicShiftOnGr F k hn (OMA.S_mo_337798.shiftSign F k twisted)
    set isNeg := twisted && decide (Even k ∧ ringChar F ≠ 2)
    have hσn : σ ^ n = 1 := OMA.P_mo_337798.q65 F k hn _
    have hfix : ∀ r : ℕ,
        (OMA.S_mo_337798.fixedPoints (σ ^ r)).card =
          (OMA.S_mo_337798.fixedPointPoly (Fintype.card F) (ringChar F) n (Nat.gcd r n) isNeg).coeff k :=
      fun r => OMA.P_mo_337798.q82 F n k hn twisted r
    refine ⟨hσn, hfix, ?_, ?_, ?_⟩
    · exact fun ℓ hndvd => OMA.P_mo_337798.q86 σ hn hσn ℓ hndvd
    · intro ℓ hℓ
      rw [OMA.P_mo_337798.q87 σ hn hσn ℓ hℓ]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd_dvd_n : d ∣ n := (Nat.mem_divisors.mp hd).1.trans hℓ
      rw [hfix d, Nat.gcd_eq_left hd_dvd_n]
    · exact OMA.P_mo_337798.q88 σ hn hσn
  · intro n k hn hk1 hk2 twisted ζ hζ
    exact ⟨OMA.P_mo_337798.q96 n k hn hk1 hk2 twisted ζ,
      OMA.P_mo_337798.q102 n k hn hk1 hk2 twisted ζ hζ⟩
