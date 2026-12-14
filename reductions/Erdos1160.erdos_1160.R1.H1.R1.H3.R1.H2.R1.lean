import OMAReductions.R_Erdos1160_erdos_1160_R1_H1_R1_H3_R1
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.Ring

-- Reduction Erdos1160.erdos_1160.R1.H1.R1.H3.R1.H2.R1 of step Erdos1160.erdos_1160.R1.H1.R1.H3.R1.H2
-- Credit: @wojcik-kacper

/-!
# Reduction Erdos1160.erdos_1160.R1.H1.R1.H3.R1.H2.R1 of Erdos1160.erdos_1160.R1.H1.R1.H3.R1.H2

1. Unconditionally proves `5 ≤ g (2 ^ m)` for every `m ≥ 4` (via the five pairwise
   non-isomorphic abelian groups of order `16`: `C_16`, `C_8 × C_2`, `C_4 × C_4`,
   `C_4 × C_2 × C_2`, and `C_2^4`, lifted by Lovász cancellation `g_le_g_two_mul`).
2. Unconditionally proves `g (p ^ 3) ≤ 5` for every odd prime `p`:
   - `3` abelian isomorphism types (`C_{p^3}`, `C_{p^2} × C_p`, `C_p^3`),
   - `2` non-abelian isomorphism types (exponent `p` Heisenberg group over `F_p`, and exponent `p^2`
     semidirect product `C_{p^2} ⋊ C_p`), using `|Z(G)| = p`, nilpotency class 2, and the
     power-`p` homomorphism `g ↦ g^p` for odd `p`.
   Combined with `5 ≤ g (2 ^ m)`, this unconditionally discharges all prime-cube orders `n = p ^ 3`
   across all `m ≥ 5` and eliminates `m = 5` completely (since `27 = 3 ^ 3` was the sole remaining
   odd order in `(16, 32)`).
3. Splits the remaining composite solvable odd orders in `6 ≤ m < 300` into:
   - `H1`: intermediate solvable Pantelidakis regime `190 ≤ m < 300`,
   - `H2`: small-exponent solvable odd orders `6 ≤ m < 190` with primes, prime squares,
     all semiprimes `p * q`, and all prime cubes `p ^ 3` excluded.
-/

open scoped commutatorElement

namespace OMA.R_Erdos1160_erdos_1160_R1_H1_R1_H3_R1_H2_R1

def H1 : Prop :=
  ∀ n m : ℕ, 190 ≤ m → m < 300 → Odd n → 2 ^ (m - 1) < n → n < 2 ^ m →
    (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = n ∧ Group.IsSolvable G}).ncard ≤ Erdos1160.g (2 ^ m)

def H2 : Prop :=
  ∀ n m : ℕ, 6 ≤ m → m < 190 → Odd n → ¬ n.Prime →
    (∀ p : ℕ, p.Prime → n ≠ p ^ 2) →
    (∀ p q : ℕ, p.Prime → q.Prime → p < q → n ≠ p * q) →
    (∀ p : ℕ, p.Prime → n ≠ p ^ 3) →
    2 ^ (m - 1) < n → n < 2 ^ m →
    (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = n ∧ Group.IsSolvable G}).ncard ≤ Erdos1160.g (2 ^ m)

lemma not_mulEquiv_of_pow_prop {G H : Type*} [Group G] [Group H] (k : ℕ)
    (hG : ¬ ∀ x : G, x ^ k = 1) (hH : ∀ y : H, y ^ k = 1) : ¬ Nonempty (G ≃* H) := by
  rintro ⟨e⟩
  apply hG
  intro x
  apply e.injective
  rw [map_pow, map_one]
  exact hH (e x)

lemma not_mulEquiv_of_card_sq_one {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    (hne : Nat.card {x : G // x ^ 2 = 1} ≠ Nat.card {y : H // y ^ 2 = 1}) :
    ¬ Nonempty (G ≃* H) := by
  rintro ⟨e⟩
  apply hne
  refine Nat.card_congr
    { toFun := fun x => ⟨e x.1, by rw [← map_pow, x.2, map_one]⟩
      invFun := fun y => ⟨e.symm y.1, by rw [← map_pow, y.2, map_one]⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1) }

lemma five_le_g_sixteen : 5 ≤ Erdos1160.g 16 := by
  classical
  let G₁ : FiniteGrp.{0} := FiniteGrp.of (Multiplicative (ZMod 16))
  let G₂ : FiniteGrp.{0} := FiniteGrp.of (Multiplicative (ZMod 8 × ZMod 2))
  let G₃ : FiniteGrp.{0} := FiniteGrp.of (Multiplicative (ZMod 4 × ZMod 4))
  let G₄ : FiniteGrp.{0} := FiniteGrp.of (Multiplicative (ZMod 4 × ZMod 2 × ZMod 2))
  let G₅ : FiniteGrp.{0} := FiniteGrp.of (Multiplicative (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2))
  let c₁ := Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) G₁
  let c₂ := Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) G₂
  let c₃ := Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) G₃
  let c₄ := Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) G₄
  let c₅ := Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) G₅
  have hc₁ : Nat.card G₁ = 16 := by
    change Nat.card (Multiplicative (ZMod 16)) = 16
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hc₂ : Nat.card G₂ = 16 := by
    change Nat.card (Multiplicative (ZMod 8 × ZMod 2)) = 16
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
  have hc₃ : Nat.card G₃ = 16 := by
    change Nat.card (Multiplicative (ZMod 4 × ZMod 4)) = 16
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod]
  have hc₄ : Nat.card G₄ = 16 := by
    change Nat.card (Multiplicative (ZMod 4 × ZMod 2 × ZMod 2)) = 16
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_prod,
      Nat.card_zmod, Nat.card_zmod]
  have hc₅ : Nat.card G₅ = 16 := by
    change Nat.card (Multiplicative (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2)) = 16
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_prod, Nat.card_prod,
      Nat.card_zmod]
  have hex8_1 : ¬ ∀ x : G₁, x ^ 8 = 1 := by
    intro h
    have h1 : (Multiplicative.ofAdd (1 : ZMod 16)) ^ 8 = 1 := h (Multiplicative.ofAdd (1 : ZMod 16))
    have h8 : 8 • (1 : ZMod 16) = 0 := Multiplicative.ofAdd.injective h1
    revert h8
    decide
  have hex8_2 : ∀ x : G₂, x ^ 8 = 1 := fun x => by
    change Multiplicative.ofAdd (8 • (Multiplicative.toAdd x : ZMod 8 × ZMod 2)) =
      Multiplicative.ofAdd (0 : ZMod 8 × ZMod 2)
    congr 1
    rcases (Multiplicative.toAdd x : ZMod 8 × ZMod 2) with ⟨a, b⟩
    apply Prod.ext
    · change (8 • a : ZMod 8) = 0
      rw [nsmul_eq_mul, show ((8 : ℕ) : ZMod 8) = 0 by decide, zero_mul]
    · change (8 • b : ZMod 2) = 0
      rw [nsmul_eq_mul, show ((8 : ℕ) : ZMod 2) = 0 by decide, zero_mul]
  have hex4_2 : ¬ ∀ x : G₂, x ^ 4 = 1 := by
    intro h
    have h1 : (Multiplicative.ofAdd ((1, 0) : ZMod 8 × ZMod 2)) ^ 4 = 1 :=
      h (Multiplicative.ofAdd ((1, 0) : ZMod 8 × ZMod 2))
    have h4 : 4 • ((1, 0) : ZMod 8 × ZMod 2) = 0 := Multiplicative.ofAdd.injective h1
    have h4a : (4 : ZMod 8) = 0 := by simpa using congr_arg Prod.fst h4
    revert h4a
    decide
  have hex4_3 : ∀ x : G₃, x ^ 4 = 1 := fun x => by
    change Multiplicative.ofAdd (4 • (Multiplicative.toAdd x : ZMod 4 × ZMod 4)) =
      Multiplicative.ofAdd (0 : ZMod 4 × ZMod 4)
    congr 1
    rcases (Multiplicative.toAdd x : ZMod 4 × ZMod 4) with ⟨a, b⟩
    apply Prod.ext
    · change (4 • a : ZMod 4) = 0; rw [nsmul_eq_mul, show ((4 : ℕ) : ZMod 4) = 0 by decide, zero_mul]
    · change (4 • b : ZMod 4) = 0; rw [nsmul_eq_mul, show ((4 : ℕ) : ZMod 4) = 0 by decide, zero_mul]
  have hex4_4 : ∀ x : G₄, x ^ 4 = 1 := fun x => by
    change Multiplicative.ofAdd (4 • (Multiplicative.toAdd x : ZMod 4 × ZMod 2 × ZMod 2)) =
      Multiplicative.ofAdd (0 : ZMod 4 × ZMod 2 × ZMod 2)
    congr 1
    rcases (Multiplicative.toAdd x : ZMod 4 × ZMod 2 × ZMod 2) with ⟨a, b, c⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change (4 • a : ZMod 4) = 0; rw [nsmul_eq_mul, show ((4 : ℕ) : ZMod 4) = 0 by decide, zero_mul]
    · change (4 • b : ZMod 2) = 0; rw [nsmul_eq_mul, show ((4 : ℕ) : ZMod 2) = 0 by decide, zero_mul]
    · change (4 • c : ZMod 2) = 0; rw [nsmul_eq_mul, show ((4 : ℕ) : ZMod 2) = 0 by decide, zero_mul]
  have hex2_3 : ¬ ∀ x : G₃, x ^ 2 = 1 := by
    intro h
    have h1 : (Multiplicative.ofAdd ((1, 0) : ZMod 4 × ZMod 4)) ^ 2 = 1 :=
      h (Multiplicative.ofAdd ((1, 0) : ZMod 4 × ZMod 4))
    have h2 : 2 • ((1, 0) : ZMod 4 × ZMod 4) = 0 := Multiplicative.ofAdd.injective h1
    have h2a : (2 : ZMod 4) = 0 := by simpa using congr_arg Prod.fst h2
    revert h2a
    decide
  have hex2_4 : ¬ ∀ x : G₄, x ^ 2 = 1 := by
    intro h
    have h1 : (Multiplicative.ofAdd ((1, 0, 0) : ZMod 4 × ZMod 2 × ZMod 2)) ^ 2 = 1 :=
      h (Multiplicative.ofAdd ((1, 0, 0) : ZMod 4 × ZMod 2 × ZMod 2))
    have h2 : 2 • ((1, 0, 0) : ZMod 4 × ZMod 2 × ZMod 2) = 0 := Multiplicative.ofAdd.injective h1
    have h2a : (2 : ZMod 4) = 0 := by simpa using congr_arg Prod.fst h2
    revert h2a
    decide
  have hex2_5 : ∀ x : G₅, x ^ 2 = 1 := fun x => by
    change Multiplicative.ofAdd (2 • (Multiplicative.toAdd x : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2)) =
      Multiplicative.ofAdd (0 : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2)
    congr 1
    rcases (Multiplicative.toAdd x : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) with ⟨a, b, c, d⟩
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · change (2 • a : ZMod 2) = 0; rw [nsmul_eq_mul, show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_mul]
    · change (2 • b : ZMod 2) = 0; rw [nsmul_eq_mul, show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_mul]
    · change (2 • c : ZMod 2) = 0; rw [nsmul_eq_mul, show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_mul]
    · change (2 • d : ZMod 2) = 0; rw [nsmul_eq_mul, show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_mul]
  have hex8_3 : ∀ x : G₃, x ^ 8 = 1 := fun x => by
    rw [show (8 : ℕ) = 4 * 2 by decide, pow_mul, hex4_3 x, one_pow]
  have hex8_4 : ∀ x : G₄, x ^ 8 = 1 := fun x => by
    rw [show (8 : ℕ) = 4 * 2 by decide, pow_mul, hex4_4 x, one_pow]
  have hex8_5 : ∀ x : G₅, x ^ 8 = 1 := fun x => by
    rw [show (8 : ℕ) = 2 * 4 by decide, pow_mul, hex2_5 x, one_pow]
  have hex4_5 : ∀ x : G₅, x ^ 4 = 1 := fun x => by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hex2_5 x, one_pow]
  have hz4_2smul : ∀ u : ZMod 4, 2 • u = 0 ↔ u = 0 ∨ u = 2 := by decide
  have hz4_2ne0 : (2 : ZMod 4) ≠ 0 := by decide
  have hz4_2mul : 2 • (2 : ZMod 4) = 0 := by decide
  have hsq3 : Nat.card {x : G₃ // x ^ 2 = 1} = 4 := by
    let e : {x : G₃ // x ^ 2 = 1} ≃ Fin 2 × Fin 2 :=
      { toFun := fun x =>
          (if (Multiplicative.toAdd x.1 : ZMod 4 × ZMod 4).1 = 0 then 0 else 1,
           if (Multiplicative.toAdd x.1 : ZMod 4 × ZMod 4).2 = 0 then 0 else 1)
        invFun := fun i =>
          ⟨Multiplicative.ofAdd
            (if i.1 = 0 then (0 : ZMod 4) else 2, if i.2 = 0 then (0 : ZMod 4) else 2), by
            change Multiplicative.ofAdd
              (2 • (if i.1 = 0 then (0 : ZMod 4) else 2, if i.2 = 0 then (0 : ZMod 4) else 2)) =
              Multiplicative.ofAdd (0 : ZMod 4 × ZMod 4)
            congr 1
            apply Prod.ext
            · change 2 • (if i.1 = 0 then (0 : ZMod 4) else 2) = 0
              split_ifs <;> simp [hz4_2mul]
            · change 2 • (if i.2 = 0 then (0 : ZMod 4) else 2) = 0
              split_ifs <;> simp [hz4_2mul]⟩
        left_inv := fun x => by
          apply Subtype.ext
          apply Multiplicative.toAdd.injective
          have hx : 2 • (Multiplicative.toAdd x.1 : ZMod 4 × ZMod 4) = 0 :=
            Multiplicative.ofAdd.injective x.2
          have ha := (hz4_2smul (Multiplicative.toAdd x.1 : ZMod 4 × ZMod 4).1).mp (congr_arg Prod.fst hx)
          have hb := (hz4_2smul (Multiplicative.toAdd x.1 : ZMod 4 × ZMod 4).2).mp (congr_arg Prod.snd hx)
          apply Prod.ext
          · change (if (if (Multiplicative.toAdd x.1 : ZMod 4 × ZMod 4).1 = 0 then (0 : Fin 2) else 1) = 0 then (0 : ZMod 4) else 2) = (Multiplicative.toAdd x.1 : ZMod 4 × ZMod 4).1
            rcases ha with ha | ha <;> simp [ha, hz4_2ne0]
          · change (if (if (Multiplicative.toAdd x.1 : ZMod 4 × ZMod 4).2 = 0 then (0 : Fin 2) else 1) = 0 then (0 : ZMod 4) else 2) = (Multiplicative.toAdd x.1 : ZMod 4 × ZMod 4).2
            rcases hb with hb | hb <;> simp [hb, hz4_2ne0]
        right_inv := fun ⟨i₁, i₂⟩ => by
          change (if (if i₁ = 0 then (0 : ZMod 4) else 2) = 0 then (0 : Fin 2) else 1,
            if (if i₂ = 0 then (0 : ZMod 4) else 2) = 0 then (0 : Fin 2) else 1) = (i₁, i₂)
          fin_cases i₁ <;> fin_cases i₂ <;> simp [hz4_2ne0] }
    rw [Nat.card_congr e, Nat.card_prod, Nat.card_fin]
  have hsq4 : Nat.card {x : G₄ // x ^ 2 = 1} = 8 := by
    let e : {x : G₄ // x ^ 2 = 1} ≃ Fin 2 × ZMod 2 × ZMod 2 :=
      { toFun := fun x =>
          (if (Multiplicative.toAdd x.1 : ZMod 4 × ZMod 2 × ZMod 2).1 = 0 then 0 else 1,
           (Multiplicative.toAdd x.1 : ZMod 4 × ZMod 2 × ZMod 2).2)
        invFun := fun i =>
          ⟨Multiplicative.ofAdd (if i.1 = 0 then (0 : ZMod 4) else 2, i.2), by
            rcases i with ⟨i₁, b, c⟩
            change Multiplicative.ofAdd (2 • ((if i₁ = 0 then (0 : ZMod 4) else 2), b, c)) =
              Multiplicative.ofAdd (0 : ZMod 4 × ZMod 2 × ZMod 2)
            congr 1
            refine Prod.ext ?_ (Prod.ext ?_ ?_)
            · change 2 • (if i₁ = 0 then (0 : ZMod 4) else 2) = 0
              split_ifs <;> simp [hz4_2mul]
            · change (2 • b : ZMod 2) = 0; rw [nsmul_eq_mul, show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_mul]
            · change (2 • c : ZMod 2) = 0; rw [nsmul_eq_mul, show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_mul]⟩
        left_inv := fun x => by
          apply Subtype.ext
          apply Multiplicative.toAdd.injective
          have hx : 2 • (Multiplicative.toAdd x.1 : ZMod 4 × ZMod 2 × ZMod 2) = 0 :=
            Multiplicative.ofAdd.injective x.2
          have ha := (hz4_2smul (Multiplicative.toAdd x.1 : ZMod 4 × ZMod 2 × ZMod 2).1).mp (congr_arg Prod.fst hx)
          apply Prod.ext
          · change (if (if (Multiplicative.toAdd x.1 : ZMod 4 × ZMod 2 × ZMod 2).1 = 0 then (0 : Fin 2) else 1) = 0 then (0 : ZMod 4) else 2) = (Multiplicative.toAdd x.1 : ZMod 4 × ZMod 2 × ZMod 2).1
            rcases ha with ha | ha <;> simp [ha, hz4_2ne0]
          · rfl
        right_inv := fun ⟨i₁, b, c⟩ => by
          change (if (if i₁ = 0 then (0 : ZMod 4) else 2) = 0 then (0 : Fin 2) else 1, (b, c)) = (i₁, b, c)
          fin_cases i₁ <;> simp [hz4_2ne0] }
    rw [Nat.card_congr e, Nat.card_prod, Nat.card_prod, Nat.card_fin, Nat.card_zmod]
  have ne_iso {A B : FiniteGrp.{0}} (h : ¬ Nonempty (A ≃* B)) :
      Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) A ≠
        Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) B := fun heq =>
    h (OMA.R_Erdos1160_erdos_1160_R1.mulEquiv_of_finiteGrp_iso (Quotient.exact heq).some)
  have h12 : c₁ ≠ c₂ := ne_iso (not_mulEquiv_of_pow_prop 8 hex8_1 hex8_2)
  have h13 : c₁ ≠ c₃ := ne_iso (not_mulEquiv_of_pow_prop 8 hex8_1 hex8_3)
  have h14 : c₁ ≠ c₄ := ne_iso (not_mulEquiv_of_pow_prop 8 hex8_1 hex8_4)
  have h15 : c₁ ≠ c₅ := ne_iso (not_mulEquiv_of_pow_prop 8 hex8_1 hex8_5)
  have h23 : c₂ ≠ c₃ := ne_iso (not_mulEquiv_of_pow_prop 4 hex4_2 hex4_3)
  have h24 : c₂ ≠ c₄ := ne_iso (not_mulEquiv_of_pow_prop 4 hex4_2 hex4_4)
  have h25 : c₂ ≠ c₅ := ne_iso (not_mulEquiv_of_pow_prop 4 hex4_2 hex4_5)
  have h34 : c₃ ≠ c₄ := ne_iso (not_mulEquiv_of_card_sq_one (by rw [hsq3, hsq4]; decide))
  have h35 : c₃ ≠ c₅ := ne_iso (not_mulEquiv_of_pow_prop 2 hex2_3 hex2_5)
  have h45 : c₄ ≠ c₅ := ne_iso (not_mulEquiv_of_pow_prop 2 hex2_4 hex2_5)
  have hsub : ({c₁, c₂, c₃, c₄, c₅} : Set _) ⊆
      Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
        {G : FiniteGrp.{0} | Nat.card G = 16} := by
    intro c hc
    rcases Set.mem_insert_iff.mp hc with rfl | hc
    · exact ⟨G₁, hc₁, rfl⟩
    rcases Set.mem_insert_iff.mp hc with rfl | hc
    · exact ⟨G₂, hc₂, rfl⟩
    rcases Set.mem_insert_iff.mp hc with rfl | hc
    · exact ⟨G₃, hc₃, rfl⟩
    rcases Set.mem_insert_iff.mp hc with rfl | hc
    · exact ⟨G₄, hc₄, rfl⟩
    rw [Set.mem_singleton_iff.mp hc]
    exact ⟨G₅, hc₅, rfl⟩
  have hcard5 : ({c₁, c₂, c₃, c₄, c₅} : Set _).ncard = 5 := by
    rw [Set.ncard_insert_of_notMem (by simp [h12, h13, h14, h15]),
      Set.ncard_insert_of_notMem (by simp [h23, h24, h25]),
      Set.ncard_insert_of_notMem (by simp [h34, h35]),
      Set.ncard_pair h45]
  rw [← hcard5]
  exact Set.ncard_le_ncard hsub (OMA.R_Erdos1160_erdos_1160_R1.finite_groups_of_order 16)

lemma five_le_g_two_pow {m : ℕ} (hm : 4 ≤ m) : 5 ≤ Erdos1160.g (2 ^ m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction k with
  | zero => simpa using five_le_g_sixteen
  | succ k ih =>
    have hstep : Erdos1160.g (2 ^ (4 + k)) ≤ Erdos1160.g (2 * 2 ^ (4 + k)) :=
      OMA.R_Erdos1160_erdos_1160_R1.g_le_g_two_mul (2 ^ (4 + k))
    have hpow : 2 * 2 ^ (4 + k) = 2 ^ (4 + (k + 1)) := by
      rw [← pow_succ', Nat.add_assoc]
    rw [← hpow]
    exact (ih (by omega)).trans hstep

lemma pow_mul_of_commutator_center {G : Type*} [Group G]
    (hcomm : ∀ a b : G, ⁅a, b⁆ ∈ Subgroup.center G) (a b : G) :
    ∀ k : ℕ, (a * b) ^ k = a ^ k * b ^ k * ⁅b, a⁆ ^ (k * (k - 1) / 2) := by
  have h1 : b * a = ⁅b, a⁆ * a * b := by
    rw [commutatorElement_def]
    group
  have hba_step : ∀ j : ℕ, b ^ j * a = ⁅b, a⁆ ^ j * a * b ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hcent : ⁅b, a⁆ ∈ Subgroup.center G := hcomm b a
      have hcomm_j : b * ⁅b, a⁆ ^ j = ⁅b, a⁆ ^ j * b :=
        Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ hcent j) b
      calc b ^ (j + 1) * a
          = b * (b ^ j * a) := by rw [pow_succ', mul_assoc]
        _ = b * (⁅b, a⁆ ^ j * a * b ^ j) := by rw [ih]
        _ = (b * ⁅b, a⁆ ^ j) * a * b ^ j := by group
        _ = ⁅b, a⁆ ^ j * (b * a) * b ^ j := by rw [hcomm_j]; group
        _ = ⁅b, a⁆ ^ j * (⁅b, a⁆ * a * b) * b ^ j := by rw [h1]
        _ = (⁅b, a⁆ ^ j * ⁅b, a⁆) * a * (b * b ^ j) := by group
        _ = ⁅b, a⁆ ^ (j + 1) * a * b ^ (j + 1) := by rw [← pow_succ, ← pow_succ']
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hcent : ⁅b, a⁆ ∈ Subgroup.center G := hcomm b a
    have hdiv : k * (k - 1) / 2 + k = (k + 1) * k / 2 := by
      have hid : k * (k - 1) + 2 * k = (k + 1) * k := by
        cases k with
        | zero => simp
        | succ k => simp; ring
      rw [← hid, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
    have hc_ab : ⁅b, a⁆ ^ (k * (k - 1) / 2) * (a * b) =
        (a * b) * ⁅b, a⁆ ^ (k * (k - 1) / 2) :=
      (Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ hcent (k * (k - 1) / 2)) (a * b)).symm
    have hca : a * ⁅b, a⁆ ^ k = ⁅b, a⁆ ^ k * a :=
      Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ hcent k) a
    have hcb : ⁅b, a⁆ ^ k * b ^ (k + 1) = b ^ (k + 1) * ⁅b, a⁆ ^ k :=
      (Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ hcent k) (b ^ (k + 1))).symm
    have hcz : ⁅b, a⁆ ^ k * ⁅b, a⁆ ^ (k * (k - 1) / 2) =
        ⁅b, a⁆ ^ (k * (k - 1) / 2) * ⁅b, a⁆ ^ k :=
      Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ hcent (k * (k - 1) / 2)) (⁅b, a⁆ ^ k)
    calc (a * b) ^ (k + 1)
        = (a * b) ^ k * (a * b) := by rw [pow_succ]
      _ = (a ^ k * b ^ k * ⁅b, a⁆ ^ (k * (k - 1) / 2)) * (a * b) := by rw [ih]
      _ = a ^ k * b ^ k * (⁅b, a⁆ ^ (k * (k - 1) / 2) * (a * b)) := by group
      _ = a ^ k * (b ^ k * a) * b * ⁅b, a⁆ ^ (k * (k - 1) / 2) := by rw [hc_ab]; group
      _ = a ^ k * (⁅b, a⁆ ^ k * a * b ^ k) * b * ⁅b, a⁆ ^ (k * (k - 1) / 2) := by rw [hba_step k]
      _ = a ^ k * (⁅b, a⁆ ^ k * a) * (b ^ k * b) * ⁅b, a⁆ ^ (k * (k - 1) / 2) := by group
      _ = a ^ k * (a * ⁅b, a⁆ ^ k) * b ^ (k + 1) * ⁅b, a⁆ ^ (k * (k - 1) / 2) := by
          rw [← hca, pow_succ b k]
      _ = a ^ (k + 1) * (⁅b, a⁆ ^ k * b ^ (k + 1)) * ⁅b, a⁆ ^ (k * (k - 1) / 2) := by
          rw [pow_succ a k]; group
      _ = a ^ (k + 1) * b ^ (k + 1) * (⁅b, a⁆ ^ k * ⁅b, a⁆ ^ (k * (k - 1) / 2)) := by
          rw [hcb]; group
      _ = a ^ (k + 1) * b ^ (k + 1) * (⁅b, a⁆ ^ (k * (k - 1) / 2) * ⁅b, a⁆ ^ k) := by rw [hcz]
      _ = a ^ (k + 1) * b ^ (k + 1) * ⁅b, a⁆ ^ (k * (k - 1) / 2 + k) := by rw [← pow_add]
      _ = a ^ (k + 1) * b ^ (k + 1) * ⁅b, a⁆ ^ ((k + 1) * k / 2) := by rw [hdiv]

lemma abelian_prime_cube_ncard {p : ℕ} (hp : p.Prime) :
    (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = p ^ 3 ∧ ∀ a b : G, a * b = b * a}).ncard ≤ 3 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let M₁ : FiniteGrp.{0} := FiniteGrp.of (Multiplicative (ZMod (p ^ 3)))
  let M₂ : FiniteGrp.{0} := FiniteGrp.of (Multiplicative (ZMod (p ^ 2)) × Multiplicative (ZMod p))
  let M₃ : FiniteGrp.{0} :=
    FiniteGrp.of (Multiplicative (ZMod p) × Multiplicative (ZMod p) × Multiplicative (ZMod p))
  let c₁ := Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) M₁
  let c₂ := Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) M₂
  let c₃ := Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) M₃
  have hsub : Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = p ^ 3 ∧ ∀ a b : G, a * b = b * a} ⊆ {c₁, c₂, c₃} := by
    rintro _ ⟨G, ⟨hG, hab⟩, rfl⟩
    by_cases hcyc : IsCyclic G
    · left
      apply Quotient.sound
      have e : Multiplicative (ZMod (p ^ 3)) ≃* G := hG ▸ zmodCyclicMulEquiv hcyc
      exact OMA.R_Erdos1160_erdos_1160_R1.finiteGrp_iso_of_mulEquiv e.symm
    right
    let _ : CommGroup G := { (inferInstance : Group G) with mul_comm := hab }
    let _ : Fintype G := Fintype.ofFinite G
    have hno_p3 : ∀ g : G, orderOf g ≠ p ^ 3 := by
      intro g hord
      apply hcyc
      rw [isCyclic_iff_exists_zpowers_eq_top]
      exact ⟨g, Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hord, hG])⟩
    by_cases hex_p2 : ∃ x : G, orderOf x = p ^ 2
    · left
      apply Quotient.sound
      obtain ⟨x, hx⟩ := hex_p2
      have hcardX : Nat.card (Subgroup.zpowers x) = p ^ 2 := by rw [Nat.card_zpowers, hx]
      have hXne_top : Subgroup.zpowers x ≠ ⊤ := by
        intro htop
        have heq : p ^ 2 = p ^ 3 := by rw [← hcardX, htop, Subgroup.card_top, hG]
        have hp_gt := hp.one_lt
        nlinarith [pow_two p, pow_succ p 2]
      obtain ⟨y₀, hy₀X⟩ : ∃ y₀ : G, y₀ ∉ Subgroup.zpowers x := by
        by_contra! hall
        exact hXne_top (by ext g; simp [hall g])
      have hy₀_ord : orderOf y₀ ∣ p ^ 3 := hG ▸ orderOf_dvd_natCard y₀
      have hq_card : Nat.card (G ⧸ Subgroup.zpowers x) = p := by
        have hm := (Subgroup.zpowers x).card_mul_index
        rw [hG, hcardX, show p ^ 3 = p ^ 2 * p by ring] at hm
        have hind : (Subgroup.zpowers x).index = p :=
          Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) hm
        rwa [← Subgroup.index_eq_card]
      have hyp_mem : y₀ ^ p ∈ Subgroup.zpowers x := by
        rw [← QuotientGroup.eq_one_iff]
        let _ : Fintype (G ⧸ Subgroup.zpowers x) := Fintype.ofFinite _
        have h : (QuotientGroup.mk y₀ : G ⧸ Subgroup.zpowers x) ^ p = 1 := by
          rw [← hq_card, Nat.card_eq_fintype_card]
          exact pow_card_eq_one
        simpa using h
      let gX : Fin (p ^ 2) → Subgroup.zpowers x :=
        fun j => ⟨x ^ (j : ℕ), Subgroup.pow_mem _ (Subgroup.mem_zpowers x) _⟩
      have hgX_bij : Function.Bijective gX := by
        let _ : Fintype (Subgroup.zpowers x) := Fintype.ofFinite _
        rw [Fintype.bijective_iff_injective_and_card]
        refine ⟨fun j₁ j₂ hj => OMA.R_Erdos1160_erdos_1160_R1_H1_R1_H3_R1.fin_pow_injective
          hx (Subtype.ext_iff.mp hj), ?_⟩
        rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hcardX]
      obtain ⟨k, hk_sub⟩ := hgX_bij.2 ⟨y₀ ^ p, hyp_mem⟩
      have hk : x ^ (k : ℕ) = y₀ ^ p := Subtype.ext_iff.mp hk_sub
      have hpk : p ∣ (k : ℕ) := by
        by_contra hnd
        have hcop : Nat.Coprime (p ^ 2) (k : ℕ) := (hp.coprime_iff_not_dvd.mpr hnd).pow_left 2
        have hxp : orderOf (x ^ (k : ℕ)) = p ^ 2 := by
          rw [orderOf_pow, hx, hcop, Nat.div_one]
        have hyp2 : (y₀ ^ p) ^ p ≠ 1 := by
          rw [← hk]
          intro h1
          have hdvd := orderOf_dvd_of_pow_eq_one h1
          rw [hxp] at hdvd
          have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos hdvd
          have hp_gt := hp.one_lt
          nlinarith
        have hord_y : orderOf y₀ = p ^ 3 := by
          rcases (Nat.dvd_prime_pow hp).mp hy₀_ord with ⟨i, hi, he⟩
          have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
          rcases hi_cases with rfl | rfl | rfl | rfl
          · exfalso; apply hyp2; rw [show y₀ = 1 from orderOf_eq_one_iff.mp (by simpa using he), one_pow, one_pow]
          · exfalso; apply hyp2; have hy1 : y₀ ^ p = 1 := by rw [← pow_one p, ← he]; exact pow_orderOf_eq_one y₀
            rw [hy1, one_pow]
          · exfalso; apply hyp2; rw [← pow_mul, ← sq, ← he, pow_orderOf_eq_one]
          · exact he
        exact hno_p3 y₀ hord_y
      obtain ⟨c, hc_eq⟩ := hpk
      let y : G := y₀ * (x ^ c)⁻¹
      have hyX : y ∉ Subgroup.zpowers x := fun h => by
        have : y₀ ∈ Subgroup.zpowers x := by
          have := Subgroup.mul_mem _ h (Subgroup.pow_mem _ (Subgroup.mem_zpowers x) c)
          simpa [y, mul_assoc] using this
        exact hy₀X this
      have hyp1 : y ^ p = 1 := by
        dsimp [y]
        rw [mul_pow, inv_pow, ← pow_mul, mul_comm c p, ← hc_eq, hk, mul_inv_cancel]
      have hy1 : y ≠ 1 := fun h => hyX (h ▸ Subgroup.one_mem _)
      have hy_ord : orderOf y = p := by
        rcases hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hyp1) with h1 | hp'
        · exact False.elim (hy1 (orderOf_eq_one_iff.mp h1))
        · exact hp'
      have hcardY : Nat.card (Subgroup.zpowers y) = p := by rw [Nat.card_zpowers, hy_ord]
      have hinf : Subgroup.zpowers x ⊓ Subgroup.zpowers y = ⊥ := by
        have hdvd : Nat.card ↥(Subgroup.zpowers x ⊓ Subgroup.zpowers y) ∣ p :=
          hcardY ▸ Subgroup.card_dvd_of_le inf_le_right
        rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp'
        · exact Subgroup.eq_bot_of_card_eq _ h1
        · have heqY : Subgroup.zpowers x ⊓ Subgroup.zpowers y = Subgroup.zpowers y :=
            Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [hp', hcardY])
          exact False.elim (hyX ((heqY ▸ inf_le_left) (Subgroup.mem_zpowers y)))
      have eX : Multiplicative (ZMod (p ^ 2)) ≃* Subgroup.zpowers x :=
        hcardX ▸ zmodCyclicMulEquiv inferInstance
      have eY : Multiplicative (ZMod p) ≃* Subgroup.zpowers y :=
        hcardY ▸ zmodCyclicMulEquiv inferInstance
      let φ : Multiplicative (ZMod (p ^ 2)) × Multiplicative (ZMod p) →* G :=
        ((Subgroup.zpowers x).subtype.comp eX.toMonoidHom).coprod
          ((Subgroup.zpowers y).subtype.comp eY.toMonoidHom)
      have hinj : Function.Injective φ := by
        rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
        rintro ⟨u, v⟩ huv
        rw [MonoidHom.mem_ker] at huv
        change (eX u : G) * (eY v : G) = 1 at huv
        have heq_inv : (eX u : G) = ((eY v : G))⁻¹ := eq_inv_of_mul_eq_one_left huv
        have hmem : (eX u : G) ∈ Subgroup.zpowers x ⊓ Subgroup.zpowers y :=
          ⟨(eX u).2, heq_inv ▸ Subgroup.inv_mem _ (eY v).2⟩
        rw [hinf, Subgroup.mem_bot] at hmem
        have hu1 : u = 1 := eX.injective (by ext; simpa using hmem)
        subst hu1
        simp only [map_one, Subgroup.coe_one, one_mul] at huv
        have hv1 : v = 1 := eY.injective (by ext; simpa using huv)
        subst hv1
        rfl
      have hbij : Function.Bijective φ := by
        let _ : Fintype (Multiplicative (ZMod (p ^ 2)) × Multiplicative (ZMod p)) :=
          Fintype.ofFinite _
        rw [Fintype.bijective_iff_injective_and_card]
        refine ⟨hinj, ?_⟩
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hG,
          Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_congr Multiplicative.toAdd,
          Nat.card_zmod, Nat.card_zmod]
        ring
      exact OMA.R_Erdos1160_erdos_1160_R1.finiteGrp_iso_of_mulEquiv (MulEquiv.ofBijective φ hbij).symm
    · right
      rw [Set.mem_singleton_iff]
      apply Quotient.sound
      push Not at hex_p2
      have hord_of_ne : ∀ g : G, g ≠ 1 → orderOf g = p := fun g hg => by
        have hd : orderOf g ∣ p ^ 3 := hG ▸ orderOf_dvd_natCard g
        rcases (Nat.dvd_prime_pow hp).mp hd with ⟨i, hi, he⟩
        have hle : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
        rcases hle with rfl | rfl | rfl | rfl
        · exact False.elim (hg (orderOf_eq_one_iff.mp (by simpa using he)))
        · simpa using he
        · exact False.elim (hex_p2 g (by simpa using he))
        · exact False.elim (hno_p3 g he)
      have hnt : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp
        (by rw [hG]; exact one_lt_pow₀ hp.one_lt (by decide))
      obtain ⟨a, ha1⟩ := exists_ne (1 : G)
      have ha_ord : orderOf a = p := hord_of_ne a ha1
      have hcardA : Nat.card (Subgroup.zpowers a) = p := by rw [Nat.card_zpowers, ha_ord]
      have hAne_top : Subgroup.zpowers a ≠ ⊤ := fun htop => by
        have hc : p = p ^ 3 := by
          calc p = Nat.card (Subgroup.zpowers a) := hcardA.symm
            _ = Nat.card (⊤ : Subgroup G) := by rw [htop]
            _ = p ^ 3 := by rw [Subgroup.card_top, hG]
        have hp_gt := hp.one_lt
        nlinarith [pow_two p, pow_succ p 2]
      obtain ⟨b, hbA⟩ : ∃ b : G, b ∉ Subgroup.zpowers a := by
        by_contra! hall; exact hAne_top (by ext g; simp [hall g])
      have hb1 : b ≠ 1 := fun h => hbA (h ▸ Subgroup.one_mem _)
      have hb_ord : orderOf b = p := hord_of_ne b hb1
      have hcardB : Nat.card (Subgroup.zpowers b) = p := by rw [Nat.card_zpowers, hb_ord]
      have hinfAB : Subgroup.zpowers a ⊓ Subgroup.zpowers b = ⊥ := by
        have hdvd : Nat.card ↥(Subgroup.zpowers a ⊓ Subgroup.zpowers b) ∣ p :=
          hcardB ▸ Subgroup.card_dvd_of_le inf_le_right
        rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp'
        · exact Subgroup.eq_bot_of_card_eq _ h1
        · have heqB : Subgroup.zpowers a ⊓ Subgroup.zpowers b = Subgroup.zpowers b :=
            Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [hp', hcardB])
          exact False.elim (hbA ((heqB ▸ inf_le_left) (Subgroup.mem_zpowers b)))
      have eA : Multiplicative (ZMod p) ≃* Subgroup.zpowers a :=
        hcardA ▸ zmodCyclicMulEquiv inferInstance
      have eB : Multiplicative (ZMod p) ≃* Subgroup.zpowers b :=
        hcardB ▸ zmodCyclicMulEquiv inferInstance
      let φAB : Multiplicative (ZMod p) × Multiplicative (ZMod p) →* G :=
        ((Subgroup.zpowers a).subtype.comp eA.toMonoidHom).coprod
          ((Subgroup.zpowers b).subtype.comp eB.toMonoidHom)
      have hinjAB : Function.Injective φAB := by
        rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
        rintro ⟨u, v⟩ huv
        rw [MonoidHom.mem_ker] at huv
        change (eA u : G) * (eB v : G) = 1 at huv
        have hmem : (eA u : G) ∈ Subgroup.zpowers a ⊓ Subgroup.zpowers b :=
          ⟨(eA u).2, eq_inv_of_mul_eq_one_left huv ▸ Subgroup.inv_mem _ (eB v).2⟩
        rw [hinfAB, Subgroup.mem_bot] at hmem
        have hu1 : u = 1 := eA.injective (by ext; simpa using hmem)
        subst hu1
        simp only [map_one, Subgroup.coe_one, one_mul] at huv
        have hv1 : v = 1 := eB.injective (by ext; simpa using huv)
        subst hv1
        rfl
      let H := φAB.range
      have hcardH : Nat.card H = p ^ 2 := by
        have hc := Nat.card_congr (MonoidHom.ofInjective hinjAB).toEquiv
        rw [Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, ← sq] at hc
        exact hc.symm
      have hHne_top : H ≠ ⊤ := fun htop => by
        have hc : p ^ 2 = p ^ 3 := by
          calc p ^ 2 = Nat.card H := hcardH.symm
            _ = Nat.card (⊤ : Subgroup G) := by rw [htop]
            _ = p ^ 3 := by rw [Subgroup.card_top, hG]
        have hp_gt := hp.one_lt
        nlinarith [pow_two p, pow_succ p 2]
      obtain ⟨c, hcH⟩ : ∃ c : G, c ∉ H := by
        by_contra! hall; exact hHne_top (by ext g; simp [hall g])
      have hc1 : c ≠ 1 := fun h => hcH (h ▸ Subgroup.one_mem _)
      have hc_ord : orderOf c = p := hord_of_ne c hc1
      have hcardC : Nat.card (Subgroup.zpowers c) = p := by rw [Nat.card_zpowers, hc_ord]
      have hinfHC : H ⊓ Subgroup.zpowers c = ⊥ := by
        have hdvd : Nat.card ↥(H ⊓ Subgroup.zpowers c) ∣ p :=
          hcardC ▸ Subgroup.card_dvd_of_le inf_le_right
        rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp'
        · exact Subgroup.eq_bot_of_card_eq _ h1
        · have heqC : H ⊓ Subgroup.zpowers c = Subgroup.zpowers c :=
            Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [hp', hcardC])
          exact False.elim (hcH ((heqC ▸ inf_le_left) (Subgroup.mem_zpowers c)))
      have eC : Multiplicative (ZMod p) ≃* Subgroup.zpowers c :=
        hcardC ▸ zmodCyclicMulEquiv inferInstance
      let φ : Multiplicative (ZMod p) × Multiplicative (ZMod p) × Multiplicative (ZMod p) →* G :=
        { toFun := fun z => φAB (z.1, z.2.1) * (eC z.2.2 : G)
          map_one' := by
            change φAB 1 * (eC 1 : G) = 1
            rw [map_one, map_one, Subgroup.coe_one, mul_one]
          map_mul' := fun z₁ z₂ => by
            simp only [Prod.fst_mul, Prod.snd_mul, map_mul, Subgroup.coe_mul]
            change φAB (z₁.1 * z₂.1, z₁.2.1 * z₂.2.1) * ((eC z₁.2.2 : G) * (eC z₂.2.2 : G)) = _
            have hpm : φAB (z₁.1 * z₂.1, z₁.2.1 * z₂.2.1) = φAB (z₁.1, z₁.2.1) * φAB (z₂.1, z₂.2.1) := by
              rw [← φAB.map_mul]; rfl
            rw [hpm]
            ac_rfl }
      have hinj : Function.Injective φ := by
        rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
        rintro ⟨u, v, w⟩ huv
        rw [MonoidHom.mem_ker] at huv
        change φAB (u, v) * (eC w : G) = 1 at huv
        have hmem : φAB (u, v) ∈ H ⊓ Subgroup.zpowers c :=
          ⟨⟨(u, v), rfl⟩, eq_inv_of_mul_eq_one_left huv ▸ Subgroup.inv_mem _ (eC w).2⟩
        rw [hinfHC, Subgroup.mem_bot] at hmem
        have huv1 : (u, v) = (1, 1) := hinjAB (by change φAB (u, v) = φAB 1; rw [φAB.map_one]; exact hmem)
        rcases Prod.ext_iff.mp huv1 with ⟨rfl, rfl⟩
        have hw0 : φAB 1 * (eC w : G) = 1 := huv
        rw [map_one, one_mul] at hw0
        have hw1 : w = 1 := eC.injective (by ext; simpa using hw0)
        subst hw1
        rfl
      have hbij : Function.Bijective φ := by
        let _ : Fintype (Multiplicative (ZMod p) × Multiplicative (ZMod p) × Multiplicative (ZMod p)) :=
          Fintype.ofFinite _
        rw [Fintype.bijective_iff_injective_and_card]
        refine ⟨hinj, ?_⟩
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hG,
          Nat.card_prod, Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
        ring
      exact OMA.R_Erdos1160_erdos_1160_R1.finiteGrp_iso_of_mulEquiv (MulEquiv.ofBijective φ hbij).symm
  exact (Set.ncard_le_ncard hsub (Set.toFinite {c₁, c₂, c₃})).trans
    ((Set.ncard_insert_le c₁ {c₂, c₃}).trans
      (Nat.add_le_add_right ((Set.ncard_insert_le c₂ {c₃}).trans (by simp)) 1))

lemma nonabelian_p3_center_card {p : ℕ} (hp : p.Prime) {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = p ^ 3) (hnc : ¬ ∀ a b : G, a * b = b * a) :
    Nat.card (Subgroup.center G) = p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk0, hk⟩ := IsPGroup.card_center_eq_prime_pow hG (by decide : 0 < 3)
  have hdvd : Nat.card (Subgroup.center G) ∣ p ^ 3 :=
    hG ▸ (Subgroup.center G).card_subgroup_dvd_card
  rw [hk] at hdvd
  have hk_le : k ≤ 3 := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd
  have hk1 : k = 1 := by
    by_contra hk_ne
    rcases (by omega : k = 2 ∨ k = 3) with rfl | rfl
    · have hidx : Nat.card (G ⧸ Subgroup.center G) = p := by
        have hm := (Subgroup.center G).card_mul_index
        rw [hG, hk, show p ^ 3 = p ^ 2 * p by ring] at hm
        rw [← Subgroup.index_eq_card]
        exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) hm
      let _ : IsCyclic (G ⧸ Subgroup.center G) := isCyclic_of_prime_card hidx
      let _ : CommGroup G := commGroupOfCyclicCenterQuotient
        (QuotientGroup.mk' (Subgroup.center G)) (QuotientGroup.ker_mk' _).le
      exact hnc mul_comm
    · have htop : Subgroup.center G = ⊤ :=
        Subgroup.eq_top_of_card_eq _ (by rw [hk, hG])
      exact hnc fun a b => (Subgroup.mem_center_iff.mp (htop ▸ Subgroup.mem_top a) b).symm
  rw [hk, hk1, pow_one]

lemma nonabelian_p3_quotient_exp_p {p : ℕ} (hp : p.Prime) {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = p ^ 3) (hnc : ¬ ∀ a b : G, a * b = b * a) :
    (∀ g : G, g ^ p ∈ Subgroup.center G) ∧ (∀ a b : G, ⁅a, b⁆ ∈ Subgroup.center G) := by
  have : Fact p.Prime := ⟨hp⟩
  have hcz : Nat.card (Subgroup.center G) = p := nonabelian_p3_center_card hp hG hnc
  have hqc : Nat.card (G ⧸ Subgroup.center G) = p ^ 2 := by
    have hm := (Subgroup.center G).card_mul_index
    rw [hG, hcz, show p ^ 3 = p * p ^ 2 by ring] at hm
    rw [← Subgroup.index_eq_card]
    exact Nat.eq_of_mul_eq_mul_left hp.pos hm
  have hq_notsub : ¬ IsCyclic (G ⧸ Subgroup.center G) := by
    intro hcyc
    let _ : CommGroup G := commGroupOfCyclicCenterQuotient
      (QuotientGroup.mk' (Subgroup.center G)) (QuotientGroup.ker_mk' _).le
    exact hnc mul_comm
  have hq_comm : IsMulCommutative (G ⧸ Subgroup.center G) :=
    IsPGroup.isMulCommutative_of_card_eq_prime_sq hqc
  have hpow : ∀ q : G ⧸ Subgroup.center G, q ^ p = 1 := by
    intro q
    have hd : orderOf q ∣ p ^ 2 := hqc ▸ orderOf_dvd_natCard q
    rcases (Nat.dvd_prime_pow hp).mp hd with ⟨i, hi, he⟩
    have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi_cases with rfl | rfl | rfl
    · have hq1 : q = 1 := orderOf_eq_one_iff.mp (by simpa using he)
      rw [hq1, one_pow]
    · have hq_p : orderOf q = p := by simpa using he
      rw [← hq_p, pow_orderOf_eq_one]
    · exfalso
      apply hq_notsub
      rw [isCyclic_iff_exists_zpowers_eq_top]
      exact ⟨q, Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, he, hqc])⟩
  refine ⟨fun g => ?_, fun a b => ?_⟩
  · rw [← QuotientGroup.eq_one_iff]
    exact hpow (QuotientGroup.mk g)
  · rw [← QuotientGroup.eq_one_iff]
    let q₁ : G ⧸ Subgroup.center G := QuotientGroup.mk a
    let q₂ : G ⧸ Subgroup.center G := QuotientGroup.mk b
    change ⁅q₁, q₂⁆ = 1
    rw [commutatorElement_def, hq_comm.is_comm.comm q₁ q₂]
    group

lemma nonabelian_p3_pow_hom {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = p ^ 3) (hnc : ¬ ∀ a b : G, a * b = b * a) :
    ∀ a b : G, (a * b) ^ p = a ^ p * b ^ p := by
  have hcz : Nat.card (Subgroup.center G) = p := nonabelian_p3_center_card hp hG hnc
  have hcomm := (nonabelian_p3_quotient_exp_p hp hG hnc).2
  intro a b
  rw [pow_mul_of_commutator_center hcomm]
  have hdvd2 : p ∣ p * (p - 1) / 2 := by
    obtain ⟨t, rfl⟩ := hodd
    refine ⟨t, ?_⟩
    have hid : (2 * t + 1) * (2 * t + 1 - 1) = (2 * t + 1) * t * 2 := by
      have ht : 2 * t + 1 - 1 = 2 * t := by omega
      rw [ht]; ring
    rw [hid, Nat.mul_div_cancel _ (by decide : 0 < 2)]
  obtain ⟨m, hm⟩ := hdvd2
  have hzp : ⁅b, a⁆ ^ p = 1 := by
    let _ : Fintype (Subgroup.center G) := Fintype.ofFinite _
    have h1 : (⟨⁅b, a⁆, hcomm b a⟩ : Subgroup.center G) ^ p = 1 := by
      rw [← hcz, Nat.card_eq_fintype_card]
      exact pow_card_eq_one
    exact Subtype.ext_iff.mp h1
  rw [hm, pow_mul, hzp, one_pow, mul_one]

lemma nonabelian_p3_exp_p_witness {p : ℕ} (hp : p.Prime) {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = p ^ 3) (hnc : ¬ ∀ a b : G, a * b = b * a) (hexp : ∀ g : G, g ^ p = 1) :
    ∃ x y z : G, orderOf x = p ∧ orderOf y = p ∧ orderOf z = p ∧
      z ∈ Subgroup.center G ∧ y * x = x * y * z ∧
      Function.Bijective (fun w : Fin p × Fin p × Fin p =>
        x ^ (w.1 : ℕ) * y ^ (w.2.1 : ℕ) * z ^ (w.2.2 : ℕ)) := by
  have hcz := nonabelian_p3_center_card hp hG hnc
  have hcomm := (nonabelian_p3_quotient_exp_p hp hG hnc).2
  have hZne_top : Subgroup.center G ≠ ⊤ := fun htop =>
    hnc fun a b => (Subgroup.mem_center_iff.mp (htop ▸ Subgroup.mem_top a) b).symm
  obtain ⟨x, hxZ⟩ : ∃ x : G, x ∉ Subgroup.center G := by
    by_contra! hall; exact hZne_top (by ext g; simp [hall g])
  have hx1 : x ≠ 1 := fun h => hxZ (h ▸ Subgroup.one_mem _)
  have hx_ord : orderOf x = p := by
    rcases hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one (hexp x)) with h1 | hp'
    · exact False.elim (hx1 (orderOf_eq_one_iff.mp h1))
    · exact hp'
  let H : Subgroup G := Subgroup.zpowers x ⊔ Subgroup.center G
  have hinfXZ : Subgroup.zpowers x ⊓ Subgroup.center G = ⊥ := by
    have hcardX : Nat.card (Subgroup.zpowers x) = p := by rw [Nat.card_zpowers, hx_ord]
    have hd : Nat.card ↥(Subgroup.zpowers x ⊓ Subgroup.center G) ∣ p :=
      hcardX ▸ Subgroup.card_dvd_of_le inf_le_left
    rcases hp.eq_one_or_self_of_dvd _ hd with h1 | hp'
    · exact Subgroup.eq_bot_of_card_eq _ h1
    · have heq : Subgroup.zpowers x ⊓ Subgroup.center G = Subgroup.zpowers x :=
        Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [hp', hcardX])
      exact False.elim (hxZ ((heq ▸ inf_le_right) (Subgroup.mem_zpowers x)))
  have hcardH : Nat.card H = p ^ 2 := by
    let φ : Subgroup.zpowers x × Subgroup.center G →* G :=
      { toFun := fun z => (z.1 : G) * (z.2 : G)
        map_one' := by simp
        map_mul' := fun a b => by
          have ha2b1 : (a.2 : G) * (b.1 : G) = (b.1 : G) * (a.2 : G) :=
            (Subgroup.mem_center_iff.mp a.2.2 (b.1 : G)).symm
          change ((a.1 : G) * (b.1 : G)) * ((a.2 : G) * (b.2 : G)) =
            ((a.1 : G) * (a.2 : G)) * ((b.1 : G) * (b.2 : G))
          calc ((a.1 : G) * (b.1 : G)) * ((a.2 : G) * (b.2 : G))
              = (a.1 : G) * ((b.1 : G) * (a.2 : G)) * (b.2 : G) := by group
            _ = (a.1 : G) * ((a.2 : G) * (b.1 : G)) * (b.2 : G) := by rw [← ha2b1]
            _ = ((a.1 : G) * (a.2 : G)) * ((b.1 : G) * (b.2 : G)) := by group }
    have hrange : φ.range = H := le_antisymm
      (by rintro _ ⟨⟨u, v⟩, rfl⟩; exact H.mul_mem (Subgroup.mem_sup_left u.2) (Subgroup.mem_sup_right v.2))
      (sup_le (fun u hu => ⟨(⟨u, hu⟩, 1), by simp [φ]⟩)
        (fun v hv => ⟨(1, ⟨v, hv⟩), by simp [φ]⟩))
    have hinj : Function.Injective φ := by
      rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
      rintro ⟨u, v⟩ huv
      rw [MonoidHom.mem_ker] at huv
      change (u : G) * (v : G) = 1 at huv
      have hmem : (u : G) ∈ Subgroup.zpowers x ⊓ Subgroup.center G :=
        ⟨u.2, eq_inv_of_mul_eq_one_left huv ▸ Subgroup.inv_mem _ v.2⟩
      rw [hinfXZ, Subgroup.mem_bot] at hmem
      have hu1 : u = 1 := Subtype.ext hmem
      subst hu1
      simp only [OneMemClass.coe_one, one_mul] at huv
      exact Prod.ext rfl (Subtype.ext huv)
    have hc := Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv
    rw [Nat.card_prod, Nat.card_zpowers, hx_ord, hcz, ← sq] at hc
    rw [← hrange]
    exact hc.symm
  have hHne_top : H ≠ ⊤ := fun htop => by
    have hc : p ^ 2 = p ^ 3 := by
      calc p ^ 2 = Nat.card H := hcardH.symm
        _ = Nat.card (⊤ : Subgroup G) := by rw [htop]
        _ = p ^ 3 := by rw [Subgroup.card_top, hG]
    have hp_gt := hp.one_lt
    nlinarith [pow_two p, pow_succ p 2]
  obtain ⟨y, hyH⟩ : ∃ y : G, y ∉ H := by
    by_contra! hall; exact hHne_top (by ext g; simp [hall g])
  have hy1 : y ≠ 1 := fun h => hyH (h ▸ Subgroup.one_mem _)
  have hy_ord : orderOf y = p := by
    rcases hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one (hexp y)) with h1 | hp'
    · exact False.elim (hy1 (orderOf_eq_one_iff.mp h1))
    · exact hp'
  let z : G := ⁅y, x⁆
  have hzZ : z ∈ Subgroup.center G := hcomm y x
  have hyx : y * x = x * y * z := by
    have h1 : z * (x * y) = y * x := by dsimp [z]; rw [commutatorElement_def]; group
    calc y * x = z * (x * y) := h1.symm
      _ = x * y * z := (Subgroup.mem_center_iff.mp hzZ (x * y)).symm
  have hz1 : z ≠ 1 := by
    intro h1
    apply hxZ
    have hcomm_xy : x * y = y * x := by rw [hyx, h1, mul_one]
    have htop : H ⊔ Subgroup.zpowers y = ⊤ := by
      have hle_sup : Nat.card H ≤ Nat.card ↥(H ⊔ Subgroup.zpowers y) :=
        Subgroup.card_le_of_le le_sup_left
      have hne_sup : Nat.card H ≠ Nat.card ↥(H ⊔ Subgroup.zpowers y) := fun heq => by
        have hEq : H = H ⊔ Subgroup.zpowers y :=
          Subgroup.eq_of_le_of_card_ge le_sup_left (by rw [heq])
        have hle : Subgroup.zpowers y ≤ H := by rw [hEq]; exact le_sup_right
        exact hyH (hle (Subgroup.mem_zpowers y))
      have hdvd : Nat.card ↥(H ⊔ Subgroup.zpowers y) ∣ p ^ 3 :=
        hG ▸ (H ⊔ Subgroup.zpowers y).card_subgroup_dvd_card
      have hle_strict : p ^ 2 < Nat.card ↥(H ⊔ Subgroup.zpowers y) := by
        rw [← hcardH]
        exact lt_of_le_of_ne hle_sup hne_sup
      rcases (Nat.dvd_prime_pow hp).mp hdvd with ⟨i, hi, he⟩
      have hi3 : i = 3 := by
        by_contra hi_ne
        have hpow_le : p ^ i ≤ p ^ 2 := Nat.pow_le_pow_right hp.pos (by omega)
        omega
      exact Subgroup.eq_top_of_card_eq _ (by rw [he, hi3, hG])
    rw [Subgroup.mem_center_iff]
    intro g
    have hmem : g ∈ Subgroup.centralizer {x} := by
      have hsub_top : (⊤ : Subgroup G) ≤ Subgroup.centralizer {x} := by
        rw [← htop]
        refine sup_le (sup_le ?_ ?_) ?_
        · rw [Subgroup.zpowers_le, Subgroup.mem_centralizer_iff]
          intro a ha; rw [Set.mem_singleton_iff.mp ha]
        · intro c hc a ha
          rw [Set.mem_singleton_iff.mp ha]
          exact Subgroup.mem_center_iff.mp hc x
        · rw [Subgroup.zpowers_le, Subgroup.mem_centralizer_iff]
          intro a ha; rw [Set.mem_singleton_iff.mp ha]; exact hcomm_xy
      exact hsub_top (Subgroup.mem_top g)
    exact (Subgroup.mem_centralizer_iff.mp hmem x rfl).symm
  have hz_ord : orderOf z = p := by
    rcases hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one (hexp z)) with h1 | hp'
    · exact False.elim (hz1 (orderOf_eq_one_iff.mp h1))
    · exact hp'
  have hinj : Function.Injective (fun w : Fin p × Fin p × Fin p =>
      x ^ (w.1 : ℕ) * y ^ (w.2.1 : ℕ) * z ^ (w.2.2 : ℕ)) := by
    intro w₁ w₂ heq
    dsimp only at heq
    have hcy : Subgroup.zpowers y ⊓ H = ⊥ := by
      have hcardY : Nat.card (Subgroup.zpowers y) = p := by rw [Nat.card_zpowers, hy_ord]
      have hd : Nat.card ↥(Subgroup.zpowers y ⊓ H) ∣ p :=
        hcardY ▸ Subgroup.card_dvd_of_le inf_le_left
      rcases hp.eq_one_or_self_of_dvd _ hd with h1 | hp'
      · exact Subgroup.eq_bot_of_card_eq _ h1
      · have heqY : Subgroup.zpowers y ⊓ H = Subgroup.zpowers y :=
          Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [hp', hcardY])
        exact False.elim (hyH ((heqY ▸ inf_le_right) (Subgroup.mem_zpowers y)))
    have hb : y ^ (w₁.2.1 : ℕ) * (y ^ (w₂.2.1 : ℕ))⁻¹ ∈ H := by
      have hmem_z : z ^ (w₂.2.2 : ℕ) * (z ^ (w₁.2.2 : ℕ))⁻¹ ∈ H :=
        Subgroup.mem_sup_right (Subgroup.mul_mem _ (Subgroup.pow_mem _ hzZ _)
          (Subgroup.inv_mem _ (Subgroup.pow_mem _ hzZ _)))
      have hmem_x : (x ^ (w₁.1 : ℕ))⁻¹ * x ^ (w₂.1 : ℕ) ∈ H :=
        Subgroup.mem_sup_left (Subgroup.mul_mem _
          (Subgroup.inv_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers x) _))
          (Subgroup.pow_mem _ (Subgroup.mem_zpowers x) _))
      have hcz1 : y ^ (w₂.2.1 : ℕ) * (z ^ (w₁.2.2 : ℕ))⁻¹ =
          (z ^ (w₁.2.2 : ℕ))⁻¹ * y ^ (w₂.2.1 : ℕ) :=
        Subgroup.mem_center_iff.mp (Subgroup.inv_mem _ (Subgroup.pow_mem _ hzZ _)) _
      have hcz2 : y ^ (w₂.2.1 : ℕ) * z ^ (w₂.2.2 : ℕ) =
          z ^ (w₂.2.2 : ℕ) * y ^ (w₂.2.1 : ℕ) :=
        Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ hzZ _) _
      have hrel : y ^ (w₁.2.1 : ℕ) * (y ^ (w₂.2.1 : ℕ))⁻¹ =
          ((x ^ (w₁.1 : ℕ))⁻¹ * x ^ (w₂.1 : ℕ)) *
          (z ^ (w₂.2.2 : ℕ) * (z ^ (w₁.2.2 : ℕ))⁻¹) := by
        calc y ^ (w₁.2.1 : ℕ) * (y ^ (w₂.2.1 : ℕ))⁻¹
            = (x ^ (w₁.1 : ℕ))⁻¹ * (x ^ (w₁.1 : ℕ) * y ^ (w₁.2.1 : ℕ) * z ^ (w₁.2.2 : ℕ)) *
                (z ^ (w₁.2.2 : ℕ))⁻¹ * (y ^ (w₂.2.1 : ℕ))⁻¹ := by group
          _ = (x ^ (w₁.1 : ℕ))⁻¹ * (x ^ (w₂.1 : ℕ) * y ^ (w₂.2.1 : ℕ) * z ^ (w₂.2.2 : ℕ)) *
                (z ^ (w₁.2.2 : ℕ))⁻¹ * (y ^ (w₂.2.1 : ℕ))⁻¹ := by rw [heq]
          _ = ((x ^ (w₁.1 : ℕ))⁻¹ * x ^ (w₂.1 : ℕ)) *
                ((y ^ (w₂.2.1 : ℕ) * z ^ (w₂.2.2 : ℕ)) * (z ^ (w₁.2.2 : ℕ))⁻¹ *
                  (y ^ (w₂.2.1 : ℕ))⁻¹) := by group
          _ = ((x ^ (w₁.1 : ℕ))⁻¹ * x ^ (w₂.1 : ℕ)) *
                (z ^ (w₂.2.2 : ℕ) * (y ^ (w₂.2.1 : ℕ) * (z ^ (w₁.2.2 : ℕ))⁻¹) *
                  (y ^ (w₂.2.1 : ℕ))⁻¹) := by rw [hcz2]; group
          _ = ((x ^ (w₁.1 : ℕ))⁻¹ * x ^ (w₂.1 : ℕ)) *
                (z ^ (w₂.2.2 : ℕ) * (z ^ (w₁.2.2 : ℕ))⁻¹) := by rw [hcz1]; group
      rw [hrel]
      exact H.mul_mem hmem_x hmem_z
    have hy_eq : y ^ (w₁.2.1 : ℕ) = y ^ (w₂.2.1 : ℕ) := by
      have hmemY : y ^ (w₁.2.1 : ℕ) * (y ^ (w₂.2.1 : ℕ))⁻¹ ∈ Subgroup.zpowers y ⊓ H :=
        ⟨Subgroup.mul_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers y) _)
          (Subgroup.inv_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers y) _)), hb⟩
      rw [hcy, Subgroup.mem_bot] at hmemY
      calc y ^ (w₁.2.1 : ℕ)
          = (y ^ (w₁.2.1 : ℕ) * (y ^ (w₂.2.1 : ℕ))⁻¹) * y ^ (w₂.2.1 : ℕ) := by group
        _ = y ^ (w₂.2.1 : ℕ) := by rw [hmemY, one_mul]
    have hw21 : w₁.2.1 = w₂.2.1 :=
      OMA.R_Erdos1160_erdos_1160_R1_H1_R1_H3_R1.fin_pow_injective hy_ord hy_eq
    rw [hw21] at heq
    have hxa : (x ^ (w₂.1 : ℕ))⁻¹ * x ^ (w₁.1 : ℕ) ∈ Subgroup.zpowers x ⊓ Subgroup.center G := by
      refine ⟨Subgroup.mul_mem _
        (Subgroup.inv_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers x) _))
        (Subgroup.pow_mem _ (Subgroup.mem_zpowers x) _), ?_⟩
      have hmem_zz : z ^ (w₂.2.2 : ℕ) * (z ^ (w₁.2.2 : ℕ))⁻¹ ∈ Subgroup.center G :=
        Subgroup.mul_mem _ (Subgroup.pow_mem _ hzZ _) (Subgroup.inv_mem _ (Subgroup.pow_mem _ hzZ _))
      have hcz1 : y ^ (w₂.2.1 : ℕ) * (z ^ (w₁.2.2 : ℕ))⁻¹ =
          (z ^ (w₁.2.2 : ℕ))⁻¹ * y ^ (w₂.2.1 : ℕ) :=
        Subgroup.mem_center_iff.mp (Subgroup.inv_mem _ (Subgroup.pow_mem _ hzZ _)) _
      have hcz2 : y ^ (w₂.2.1 : ℕ) * z ^ (w₂.2.2 : ℕ) =
          z ^ (w₂.2.2 : ℕ) * y ^ (w₂.2.1 : ℕ) :=
        Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ hzZ _) _
      have hrel_x : (x ^ (w₂.1 : ℕ))⁻¹ * x ^ (w₁.1 : ℕ) =
          z ^ (w₂.2.2 : ℕ) * (z ^ (w₁.2.2 : ℕ))⁻¹ := by
        calc (x ^ (w₂.1 : ℕ))⁻¹ * x ^ (w₁.1 : ℕ)
            = (x ^ (w₂.1 : ℕ))⁻¹ * (x ^ (w₁.1 : ℕ) * y ^ (w₂.2.1 : ℕ) * z ^ (w₁.2.2 : ℕ)) *
                (z ^ (w₁.2.2 : ℕ))⁻¹ * (y ^ (w₂.2.1 : ℕ))⁻¹ := by group
          _ = (x ^ (w₂.1 : ℕ))⁻¹ * (x ^ (w₂.1 : ℕ) * y ^ (w₂.2.1 : ℕ) * z ^ (w₂.2.2 : ℕ)) *
                (z ^ (w₁.2.2 : ℕ))⁻¹ * (y ^ (w₂.2.1 : ℕ))⁻¹ := by rw [heq]
          _ = (y ^ (w₂.2.1 : ℕ) * z ^ (w₂.2.2 : ℕ)) * (z ^ (w₁.2.2 : ℕ))⁻¹ *
                (y ^ (w₂.2.1 : ℕ))⁻¹ := by group
          _ = z ^ (w₂.2.2 : ℕ) * (y ^ (w₂.2.1 : ℕ) * (z ^ (w₁.2.2 : ℕ))⁻¹) *
                (y ^ (w₂.2.1 : ℕ))⁻¹ := by rw [hcz2]; group
          _ = z ^ (w₂.2.2 : ℕ) * (z ^ (w₁.2.2 : ℕ))⁻¹ := by rw [hcz1]; group
      rwa [hrel_x]
    rw [hinfXZ, Subgroup.mem_bot] at hxa
    have hx_eq : x ^ (w₁.1 : ℕ) = x ^ (w₂.1 : ℕ) := by
      calc x ^ (w₁.1 : ℕ)
          = x ^ (w₂.1 : ℕ) * ((x ^ (w₂.1 : ℕ))⁻¹ * x ^ (w₁.1 : ℕ)) := by group
        _ = x ^ (w₂.1 : ℕ) := by rw [hxa, mul_one]
    have hw1 : w₁.1 = w₂.1 :=
      OMA.R_Erdos1160_erdos_1160_R1_H1_R1_H3_R1.fin_pow_injective hx_ord hx_eq
    rw [hw1] at heq
    have hz_eq : z ^ (w₁.2.2 : ℕ) = z ^ (w₂.2.2 : ℕ) := mul_left_cancel heq
    have hw22 : w₁.2.2 = w₂.2.2 :=
      OMA.R_Erdos1160_erdos_1160_R1_H1_R1_H3_R1.fin_pow_injective hz_ord hz_eq
    exact Prod.ext hw1 (Prod.ext hw21 hw22)
  have hbij : Function.Bijective (fun w : Fin p × Fin p × Fin p =>
      x ^ (w.1 : ℕ) * y ^ (w.2.1 : ℕ) * z ^ (w.2.2 : ℕ)) := by
    let _ : Fintype G := Fintype.ofFinite G
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hinj, ?_⟩
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, ← Nat.card_eq_fintype_card, hG]
    ring
  exact ⟨x, y, z, hx_ord, hy_ord, hz_ord, hzZ, hyx, hbij⟩

lemma heisen_swap {G : Type*} [Group G] {x y z : G}
    (hzZ : z ∈ Subgroup.center G) (hyx : y * x = x * y * z) :
    ∀ b a : ℕ, y ^ b * x ^ a = x ^ a * y ^ b * z ^ (b * a) := by
  have h1 : ∀ a : ℕ, y * x ^ a = x ^ a * y * z ^ a := by
    intro a
    induction a with
    | zero => simp
    | succ a ih =>
      have hcz : z ^ a * x = x * z ^ a := (Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ hzZ a) x).symm
      calc y * x ^ (a + 1)
          = (y * x ^ a) * x := by rw [pow_succ, ← mul_assoc]
        _ = (x ^ a * y * z ^ a) * x := by rw [ih]
        _ = x ^ a * (y * x) * z ^ a := by rw [mul_assoc (x ^ a * y), hcz]; group
        _ = x ^ a * (x * y * z) * z ^ a := by rw [hyx]
        _ = x ^ (a + 1) * y * z ^ (a + 1) := by
            rw [pow_succ x a, pow_succ' z a]; group
  intro b
  induction b with
  | zero => intro a; simp
  | succ b ih =>
    intro a
    have hcy : z ^ (b * a) * y = y * z ^ (b * a) :=
      (Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ hzZ (b * a)) y).symm
    have hcz2 : z ^ (b * a) * z ^ a = z ^ ((b + 1) * a) := by
      rw [← pow_add]; congr 1; ring
    calc y ^ (b + 1) * x ^ a
        = y ^ b * (y * x ^ a) := by rw [pow_succ, mul_assoc]
      _ = y ^ b * (x ^ a * y * z ^ a) := by rw [h1 a]
      _ = (y ^ b * x ^ a) * y * z ^ a := by group
      _ = (x ^ a * y ^ b * z ^ (b * a)) * y * z ^ a := by rw [ih a]
      _ = x ^ a * (y ^ b * y) * (z ^ (b * a) * z ^ a) := by
          calc (x ^ a * y ^ b * z ^ (b * a)) * y * z ^ a
              = x ^ a * y ^ b * (z ^ (b * a) * y) * z ^ a := by group
            _ = x ^ a * y ^ b * (y * z ^ (b * a)) * z ^ a := by rw [hcy]
            _ = x ^ a * (y ^ b * y) * (z ^ (b * a) * z ^ a) := by group
      _ = x ^ a * y ^ (b + 1) * z ^ ((b + 1) * a) := by
          rw [pow_succ y b, hcz2]

lemma heisen_mul {p : ℕ} {G : Type*} [Group G] {x y z : G}
    (hzZ : z ∈ Subgroup.center G) (hyx : y * x = x * y * z)
    (w₁ w₂ : Fin p × Fin p × Fin p) :
    (x ^ (w₁.1 : ℕ) * y ^ (w₁.2.1 : ℕ) * z ^ (w₁.2.2 : ℕ)) *
      (x ^ (w₂.1 : ℕ) * y ^ (w₂.2.1 : ℕ) * z ^ (w₂.2.2 : ℕ)) =
      x ^ ((w₁.1 : ℕ) + (w₂.1 : ℕ)) * y ^ ((w₁.2.1 : ℕ) + (w₂.2.1 : ℕ)) *
        z ^ ((w₁.2.2 : ℕ) + (w₂.2.2 : ℕ) + (w₁.2.1 : ℕ) * (w₂.1 : ℕ)) := by
  have hc₁ : (x ^ (w₂.1 : ℕ) * y ^ (w₂.2.1 : ℕ)) * z ^ (w₁.2.2 : ℕ) =
      z ^ (w₁.2.2 : ℕ) * (x ^ (w₂.1 : ℕ) * y ^ (w₂.2.1 : ℕ)) :=
    Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ hzZ (w₁.2.2 : ℕ))
      (x ^ (w₂.1 : ℕ) * y ^ (w₂.2.1 : ℕ))
  have hc₂ : y ^ (w₂.2.1 : ℕ) * z ^ ((w₁.2.1 : ℕ) * (w₂.1 : ℕ)) =
      z ^ ((w₁.2.1 : ℕ) * (w₂.1 : ℕ)) * y ^ (w₂.2.1 : ℕ) :=
    Subgroup.mem_center_iff.mp
      (Subgroup.pow_mem _ hzZ ((w₁.2.1 : ℕ) * (w₂.1 : ℕ))) (y ^ (w₂.2.1 : ℕ))
  calc (x ^ (w₁.1 : ℕ) * y ^ (w₁.2.1 : ℕ) * z ^ (w₁.2.2 : ℕ)) *
        (x ^ (w₂.1 : ℕ) * y ^ (w₂.2.1 : ℕ) * z ^ (w₂.2.2 : ℕ))
      = x ^ (w₁.1 : ℕ) * (y ^ (w₁.2.1 : ℕ) * (z ^ (w₁.2.2 : ℕ) * (x ^ (w₂.1 : ℕ) * y ^ (w₂.2.1 : ℕ)))) *
          z ^ (w₂.2.2 : ℕ) := by group
    _ = x ^ (w₁.1 : ℕ) * ((y ^ (w₁.2.1 : ℕ) * x ^ (w₂.1 : ℕ)) * y ^ (w₂.2.1 : ℕ)) *
          (z ^ (w₁.2.2 : ℕ) * z ^ (w₂.2.2 : ℕ)) := by rw [← hc₁]; group
    _ = x ^ (w₁.1 : ℕ) * ((x ^ (w₂.1 : ℕ) * y ^ (w₁.2.1 : ℕ) * z ^ ((w₁.2.1 : ℕ) * (w₂.1 : ℕ))) *
          y ^ (w₂.2.1 : ℕ)) * (z ^ (w₁.2.2 : ℕ) * z ^ (w₂.2.2 : ℕ)) := by
          rw [heisen_swap hzZ hyx (w₁.2.1 : ℕ) (w₂.1 : ℕ)]
    _ = (x ^ (w₁.1 : ℕ) * x ^ (w₂.1 : ℕ)) * (y ^ (w₁.2.1 : ℕ) * (z ^ ((w₁.2.1 : ℕ) * (w₂.1 : ℕ)) *
          y ^ (w₂.2.1 : ℕ))) * (z ^ (w₁.2.2 : ℕ) * z ^ (w₂.2.2 : ℕ)) := by group
    _ = (x ^ (w₁.1 : ℕ) * x ^ (w₂.1 : ℕ)) * (y ^ (w₁.2.1 : ℕ) * y ^ (w₂.2.1 : ℕ)) *
          (z ^ (w₁.2.2 : ℕ) * z ^ (w₂.2.2 : ℕ) * z ^ ((w₁.2.1 : ℕ) * (w₂.1 : ℕ))) := by
          rw [← hc₂]; group
    _ = x ^ ((w₁.1 : ℕ) + (w₂.1 : ℕ)) * y ^ ((w₁.2.1 : ℕ) + (w₂.2.1 : ℕ)) *
          z ^ ((w₁.2.2 : ℕ) + (w₂.2.2 : ℕ) + (w₁.2.1 : ℕ) * (w₂.1 : ℕ)) := by
          rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]

lemma nonabelian_p3_exp_p_equiv {p : ℕ} (hp : p.Prime)
    {G₁ G₂ : Type*} [Group G₁] [Finite G₁] [Group G₂] [Finite G₂]
    (hG₁ : Nat.card G₁ = p ^ 3) (hnc₁ : ¬ ∀ a b : G₁, a * b = b * a)
    (hexp₁ : ∀ g : G₁, g ^ p = 1)
    (hG₂ : Nat.card G₂ = p ^ 3) (hnc₂ : ¬ ∀ a b : G₂, a * b = b * a)
    (hexp₂ : ∀ g : G₂, g ^ p = 1) :
    Nonempty (G₁ ≃* G₂) := by
  obtain ⟨x₁, y₁, z₁, hx₁, hy₁, hz₁, hzZ₁, hyx₁, hb₁⟩ :=
    nonabelian_p3_exp_p_witness hp hG₁ hnc₁ hexp₁
  obtain ⟨x₂, y₂, z₂, hx₂, hy₂, hz₂, hzZ₂, hyx₂, hb₂⟩ :=
    nonabelian_p3_exp_p_witness hp hG₂ hnc₂ hexp₂
  let f₁ : Fin p × Fin p × Fin p → G₁ := fun w => x₁ ^ (w.1 : ℕ) * y₁ ^ (w.2.1 : ℕ) * z₁ ^ (w.2.2 : ℕ)
  let f₂ : Fin p × Fin p × Fin p → G₂ := fun w => x₂ ^ (w.1 : ℕ) * y₂ ^ (w.2.1 : ℕ) * z₂ ^ (w.2.2 : ℕ)
  let e₁ : Fin p × Fin p × Fin p ≃ G₁ := Equiv.ofBijective f₁ hb₁
  let e₂ : Fin p × Fin p × Fin p ≃ G₂ := Equiv.ofBijective f₂ hb₂
  let ψ : G₁ ≃ G₂ := e₁.symm.trans e₂
  have hψ_fin : ∀ w : Fin p × Fin p × Fin p, ψ (f₁ w) = f₂ w := fun w => by
    change e₂ (e₁.symm (e₁ w)) = f₂ w
    rw [e₁.symm_apply_apply]
    rfl
  have hψ_nat : ∀ a b c : ℕ, ψ (x₁ ^ a * y₁ ^ b * z₁ ^ c) = x₂ ^ a * y₂ ^ b * z₂ ^ c := fun a b c => by
    let w : Fin p × Fin p × Fin p :=
      (⟨a % p, Nat.mod_lt a hp.pos⟩, ⟨b % p, Nat.mod_lt b hp.pos⟩, ⟨c % p, Nat.mod_lt c hp.pos⟩)
    have h₁ : x₁ ^ a * y₁ ^ b * z₁ ^ c = f₁ w := by
      dsimp [f₁, w]
      rw [OMA.R_Erdos1160_erdos_1160_R1_H1_R1_H3_R1.pow_eq_pow_mod_orderOf x₁ a,
        OMA.R_Erdos1160_erdos_1160_R1_H1_R1_H3_R1.pow_eq_pow_mod_orderOf y₁ b,
        OMA.R_Erdos1160_erdos_1160_R1_H1_R1_H3_R1.pow_eq_pow_mod_orderOf z₁ c, hx₁, hy₁, hz₁]
    have h₂ : x₂ ^ a * y₂ ^ b * z₂ ^ c = f₂ w := by
      dsimp [f₂, w]
      rw [OMA.R_Erdos1160_erdos_1160_R1_H1_R1_H3_R1.pow_eq_pow_mod_orderOf x₂ a,
        OMA.R_Erdos1160_erdos_1160_R1_H1_R1_H3_R1.pow_eq_pow_mod_orderOf y₂ b,
        OMA.R_Erdos1160_erdos_1160_R1_H1_R1_H3_R1.pow_eq_pow_mod_orderOf z₂ c, hx₂, hy₂, hz₂]
    rw [h₁, h₂, hψ_fin]
  refine ⟨MulEquiv.mk ψ (fun g h => by
    obtain ⟨w₁, rfl⟩ := hb₁.2 g
    obtain ⟨w₂, rfl⟩ := hb₁.2 h
    change ψ (f₁ w₁ * f₁ w₂) = ψ (f₁ w₁) * ψ (f₁ w₂)
    rw [hψ_fin w₁, hψ_fin w₂]
    dsimp only [f₁, f₂]
    rw [heisen_mul hzZ₁ hyx₁ w₁ w₂, heisen_mul hzZ₂ hyx₂ w₁ w₂, hψ_nat])⟩

lemma nonabelian_p3_exp_p2_witness {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    {G : Type*} [Group G] [Finite G] (hG : Nat.card G = p ^ 3)
    (hnc : ¬ ∀ a b : G, a * b = b * a) (hnot : ¬ ∀ g : G, g ^ p = 1) :
    ∃ x y : G, orderOf y = p ∧ orderOf x = p ^ 2 ∧
      Subgroup.zpowers y ⊓ Subgroup.zpowers x = ⊥ ∧ y * x = x ^ (1 + p) * y := by
  have : Fact p.Prime := ⟨hp⟩
  have hcz := nonabelian_p3_center_card hp hG hnc
  have hq := nonabelian_p3_quotient_exp_p hp hG hnc
  have hhom := nonabelian_p3_pow_hom hp hodd hG hnc
  obtain ⟨x, hx⟩ : ∃ x : G, x ^ p ≠ 1 := by simpa only [not_forall] using hnot
  have hxpZ : x ^ p ∈ Subgroup.center G := hq.1 x
  have hxp_ord : orderOf (x ^ p) = p := by
    have hxp_p : (x ^ p) ^ p = 1 := by
      let _ : Fintype (Subgroup.center G) := Fintype.ofFinite _
      let zc : Subgroup.center G := ⟨x ^ p, hxpZ⟩
      have h1 : zc ^ Nat.card (Subgroup.center G) = 1 := by
        rw [Nat.card_eq_fintype_card]
        exact pow_card_eq_one
      rw [hcz] at h1
      exact Subtype.ext_iff.mp h1
    rcases hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hxp_p) with h1 | hp'
    · exact False.elim (hx (orderOf_eq_one_iff.mp h1))
    · exact hp'
  have hx_ord : orderOf x = p ^ 2 := by
    have hd : orderOf x ∣ p ^ 3 := hG ▸ orderOf_dvd_natCard x
    rcases (Nat.dvd_prime_pow hp).mp hd with ⟨i, hi, he⟩
    have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hi_cases with rfl | rfl | rfl | rfl
    · exfalso; apply hx; rw [show x = 1 from orderOf_eq_one_iff.mp (by simpa using he), one_pow]
    · exfalso; apply hx; rw [← pow_orderOf_eq_one x, he, pow_one]
    · exact he
    · exfalso; apply hnc
      have htop : Subgroup.zpowers x = ⊤ :=
        Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, he, hG])
      have _ : IsCyclic G := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨x, htop⟩
      let _ := IsCyclic.commGroup (α := G)
      exact fun a b => mul_comm a b
  have hZ_eq : Subgroup.center G = Subgroup.zpowers (x ^ p) :=
    (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hxpZ)
      (by rw [Nat.card_zpowers, hxp_ord, hcz])).symm
  let φ : G →* Subgroup.center G :=
    { toFun := fun g => ⟨g ^ p, hq.1 g⟩
      map_one' := Subtype.ext (one_pow p)
      map_mul' := fun a b => Subtype.ext (hhom a b) }
  have hrange_top : φ.range = ⊤ := by
    have hne : φ.range ≠ ⊥ := fun hb => by
      have hm : φ x ∈ φ.range := ⟨x, rfl⟩
      rw [hb, Subgroup.mem_bot] at hm
      exact hx (Subtype.ext_iff.mp hm)
    have hd : Nat.card φ.range ∣ p := hcz ▸ φ.range.card_subgroup_dvd_card
    rcases hp.eq_one_or_self_of_dvd _ hd with h1 | hp'
    · exact False.elim (hne (Subgroup.eq_bot_of_card_eq _ h1))
    · exact Subgroup.eq_top_of_card_eq _ (by rw [hp', hcz])
  have hcard_ker : Nat.card φ.ker = p ^ 2 := by
    have he : Nat.card (G ⧸ φ.ker) = Nat.card φ.range :=
      Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
    rw [hrange_top, Subgroup.card_top, hcz, ← Subgroup.index_eq_card] at he
    have hm := φ.ker.card_mul_index
    rw [he, hG, show p ^ 3 = p ^ 2 * p by ring] at hm
    exact Nat.eq_of_mul_eq_mul_right hp.pos hm
  have hcardX : Nat.card (Subgroup.zpowers x) = p ^ 2 := by rw [Nat.card_zpowers, hx_ord]
  have hker_ne : φ.ker ≠ Subgroup.zpowers x := fun heq => by
    have hxker : x ∈ φ.ker := heq ▸ Subgroup.mem_zpowers x
    exact hx (Subtype.ext_iff.mp (MonoidHom.mem_ker.mp hxker))
  obtain ⟨y₀, hy₀_ker, hy₀X⟩ : ∃ y₀ : G, y₀ ∈ φ.ker ∧ y₀ ∉ Subgroup.zpowers x := by
    by_contra! hall
    have hle : φ.ker ≤ Subgroup.zpowers x := fun g hg => hall g hg
    exact hker_ne (Subgroup.eq_of_le_of_card_ge hle (by rw [hcard_ker, hcardX]))
  have hy₀p : y₀ ^ p = 1 := Subtype.ext_iff.mp (MonoidHom.mem_ker.mp hy₀_ker)
  have hy₀1 : y₀ ≠ 1 := fun h => hy₀X (h ▸ Subgroup.one_mem _)
  have hy₀_ord : orderOf y₀ = p := by
    rcases hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hy₀p) with h1 | hp'
    · exact False.elim (hy₀1 (orderOf_eq_one_iff.mp h1))
    · exact hp'
  have hcomm_mem : ⁅y₀, x⁆ ∈ Subgroup.zpowers (x ^ p) := hZ_eq ▸ hq.2 y₀ x
  have hcomm_ne : ⁅y₀, x⁆ ≠ 1 := by
    intro h1
    apply hnc
    have hcomm_xy : y₀ * x = x * y₀ := by
      have h : ⁅y₀, x⁆ * (x * y₀) = y₀ * x := by rw [commutatorElement_def]; group
      rw [h1, one_mul] at h
      exact h.symm
    have htop : Subgroup.zpowers x ⊔ Subgroup.zpowers y₀ = ⊤ := by
      have hle_sup : Nat.card (Subgroup.zpowers x) ≤ Nat.card ↥(Subgroup.zpowers x ⊔ Subgroup.zpowers y₀) :=
        Subgroup.card_le_of_le le_sup_left
      have hne_sup : Nat.card (Subgroup.zpowers x) ≠ Nat.card ↥(Subgroup.zpowers x ⊔ Subgroup.zpowers y₀) :=
        fun heq => by
          have hEq : Subgroup.zpowers x = Subgroup.zpowers x ⊔ Subgroup.zpowers y₀ :=
            Subgroup.eq_of_le_of_card_ge le_sup_left (by rw [heq])
          have hle : Subgroup.zpowers y₀ ≤ Subgroup.zpowers x := by rw [hEq]; exact le_sup_right
          exact hy₀X (hle (Subgroup.mem_zpowers y₀))
      have hd : Nat.card ↥(Subgroup.zpowers x ⊔ Subgroup.zpowers y₀) ∣ p ^ 3 :=
        hG ▸ (Subgroup.zpowers x ⊔ Subgroup.zpowers y₀).card_subgroup_dvd_card
      have hgt : p ^ 2 < Nat.card ↥(Subgroup.zpowers x ⊔ Subgroup.zpowers y₀) := by
        rw [← hcardX]; exact lt_of_le_of_ne hle_sup hne_sup
      rcases (Nat.dvd_prime_pow hp).mp hd with ⟨i, hi, he⟩
      have hi3 : i = 3 := by
        by_contra hi_ne
        have hpow_le : p ^ i ≤ p ^ 2 := Nat.pow_le_pow_right hp.pos (by omega)
        omega
      exact Subgroup.eq_top_of_card_eq _ (by rw [he, hi3, hG])
    have hxc : x ∈ Subgroup.center G := by
      rw [Subgroup.mem_center_iff]
      intro g
      have hmem : g ∈ Subgroup.centralizer {x} := by
        have hsub_top : (⊤ : Subgroup G) ≤ Subgroup.centralizer {x} := by
          rw [← htop]
          refine sup_le ?_ ?_
          · rw [Subgroup.zpowers_le, Subgroup.mem_centralizer_iff]
            intro a ha; rw [Set.mem_singleton_iff.mp ha]
          · rw [Subgroup.zpowers_le, Subgroup.mem_centralizer_iff]
            intro a ha; rw [Set.mem_singleton_iff.mp ha]; exact hcomm_xy.symm
        exact hsub_top (Subgroup.mem_top g)
      exact (Subgroup.mem_centralizer_iff.mp hmem x rfl).symm
    have hyc : y₀ ∈ Subgroup.center G := by
      rw [Subgroup.mem_center_iff]
      intro g
      have hmem : g ∈ Subgroup.centralizer {y₀} := by
        have hsub_top : (⊤ : Subgroup G) ≤ Subgroup.centralizer {y₀} := by
          rw [← htop]
          refine sup_le ?_ ?_
          · rw [Subgroup.zpowers_le, Subgroup.mem_centralizer_iff]
            intro a ha; rw [Set.mem_singleton_iff.mp ha]; exact hcomm_xy
          · rw [Subgroup.zpowers_le, Subgroup.mem_centralizer_iff]
            intro a ha; rw [Set.mem_singleton_iff.mp ha]
        exact hsub_top (Subgroup.mem_top g)
      exact (Subgroup.mem_centralizer_iff.mp hmem y₀ rfl).symm
    have hZtop : (⊤ : Subgroup G) ≤ Subgroup.center G := by
      rw [← htop]
      exact sup_le (Subgroup.zpowers_le.mpr hxc) (Subgroup.zpowers_le.mpr hyc)
    exact fun a b => Subgroup.mem_center_iff.mp (hZtop (Subgroup.mem_top b)) a
  let gP : Fin p → Subgroup.zpowers (x ^ p) :=
    fun j => ⟨(x ^ p) ^ (j : ℕ), Subgroup.pow_mem _ (Subgroup.mem_zpowers (x ^ p)) _⟩
  have hgP_bij : Function.Bijective gP := by
    let _ : Fintype (Subgroup.zpowers (x ^ p)) := Fintype.ofFinite _
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun j₁ j₂ hj => OMA.R_Erdos1160_erdos_1160_R1_H1_R1_H3_R1.fin_pow_injective
      hxp_ord (Subtype.ext_iff.mp hj), ?_⟩
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_zpowers, hxp_ord]
  obtain ⟨c, hc⟩ := hgP_bij.2 ⟨⁅y₀, x⁆, hcomm_mem⟩
  have hc_eq : (x ^ p) ^ (c : ℕ) = ⁅y₀, x⁆ := Subtype.ext_iff.mp hc
  have hc0 : (c : ℕ) ≠ 0 := fun hz => by
    apply hcomm_ne
    rw [← hc_eq, hz, pow_zero]
  have hcz_ne : ((c : ℕ) : ZMod p) ≠ 0 := by
    intro hz
    have hd : p ∣ (c : ℕ) := (ZMod.natCast_eq_zero_iff (c : ℕ) p).mp hz
    have hle : p ≤ (c : ℕ) := Nat.le_of_dvd (Nat.pos_of_ne_zero hc0) hd
    exact absurd hle (not_le.mpr c.isLt)
  let k : ℕ := (((c : ℕ) : ZMod p)⁻¹).val
  have hkp : k < p := ZMod.val_lt _
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with hz | hpos
    · exfalso
      have hkzero : (((c : ℕ) : ZMod p)⁻¹) = 0 := by
        rw [← ZMod.natCast_zmod_val (((c : ℕ) : ZMod p)⁻¹)]
        change (k : ZMod p) = 0
        rw [hz, Nat.cast_zero]
      exact inv_ne_zero hcz_ne hkzero
    · exact hpos
  have hkc_mod : (k * (c : ℕ)) % p = 1 := by
    have hz : ((k * (c : ℕ) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      push_cast
      dsimp [k]
      rw [ZMod.natCast_zmod_val, inv_mul_cancel₀ hcz_ne]
    have hm := (ZMod.natCast_eq_natCast_iff (k * (c : ℕ)) 1 p).mp hz
    dsimp [Nat.ModEq] at hm
    rwa [Nat.mod_eq_of_lt hp.one_lt] at hm
  let y : G := y₀ ^ k
  have hy1 : y ≠ 1 := by
    intro h1
    have hd : p ∣ k := hy₀_ord ▸ orderOf_dvd_of_pow_eq_one h1
    exact absurd (Nat.le_of_dvd hk0 hd) (not_le.mpr hkp)
  have hy_ord : orderOf y = p := by
    have hd : orderOf y ∣ p := orderOf_dvd_of_pow_eq_one (by
      dsimp [y]; rw [← pow_mul, Nat.mul_comm, pow_mul, hy₀p, one_pow])
    rcases hp.eq_one_or_self_of_dvd _ hd with h1 | hp'
    · exact False.elim (hy1 (orderOf_eq_one_iff.mp h1))
    · exact hp'
  have hzY : Subgroup.zpowers y = Subgroup.zpowers y₀ :=
    Subgroup.eq_of_le_of_card_ge
      (Subgroup.zpowers_le.mpr (Subgroup.pow_mem _ (Subgroup.mem_zpowers y₀) k))
      (by rw [Nat.card_zpowers, Nat.card_zpowers, hy_ord, hy₀_ord])
  have hinf : Subgroup.zpowers y ⊓ Subgroup.zpowers x = ⊥ := by
    rw [hzY]
    have hcardY₀ : Nat.card (Subgroup.zpowers y₀) = p := by rw [Nat.card_zpowers, hy₀_ord]
    have hd : Nat.card ↥(Subgroup.zpowers y₀ ⊓ Subgroup.zpowers x) ∣ p :=
      hcardY₀ ▸ Subgroup.card_dvd_of_le inf_le_left
    rcases hp.eq_one_or_self_of_dvd _ hd with h1 | hp'
    · exact Subgroup.eq_bot_of_card_eq _ h1
    · have heqY : Subgroup.zpowers y₀ ⊓ Subgroup.zpowers x = Subgroup.zpowers y₀ :=
        Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [hp', hcardY₀])
      exact False.elim (hy₀X ((heqY ▸ inf_le_right) (Subgroup.mem_zpowers y₀)))
  have hy₀x : y₀ * x = x ^ (1 + (c : ℕ) * p) * y₀ := by
    have h : ⁅y₀, x⁆ * x * y₀ = y₀ * x := by rw [commutatorElement_def]; group
    rw [← h, ← hc_eq, ← pow_mul, show p * (c : ℕ) = (c : ℕ) * p by ring]
    rw [show x ^ ((c : ℕ) * p) * x * y₀ = (x ^ ((c : ℕ) * p) * x) * y₀ by group]
    rw [← pow_succ, add_comm ((c : ℕ) * p) 1]
  have hy₀jx : ∀ j : ℕ, y₀ ^ j * x = x ^ (1 + j * (c : ℕ) * p) * y₀ ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hcent : x ^ (j * (c : ℕ) * p) ∈ Subgroup.center G := by
        rw [show j * (c : ℕ) * p = p * (j * (c : ℕ)) by ring, pow_mul]
        exact Subgroup.pow_mem _ hxpZ _
      have hsplit : x ^ (1 + j * (c : ℕ) * p) = x * x ^ (j * (c : ℕ) * p) := by
        rw [pow_add, pow_one]
      have heq_exp : 1 + (c : ℕ) * p + j * (c : ℕ) * p = 1 + (j + 1) * (c : ℕ) * p := by ring
      calc y₀ ^ (j + 1) * x
          = y₀ * (y₀ ^ j * x) := by rw [pow_succ', mul_assoc]
        _ = y₀ * ((x * x ^ (j * (c : ℕ) * p)) * y₀ ^ j) := by rw [ih, hsplit]
        _ = (y₀ * x) * x ^ (j * (c : ℕ) * p) * y₀ ^ j := by group
        _ = (x ^ (1 + (c : ℕ) * p) * y₀) * x ^ (j * (c : ℕ) * p) * y₀ ^ j := by rw [hy₀x]
        _ = x ^ (1 + (c : ℕ) * p) * (y₀ * x ^ (j * (c : ℕ) * p)) * y₀ ^ j := by group
        _ = x ^ (1 + (c : ℕ) * p) * (x ^ (j * (c : ℕ) * p) * y₀) * y₀ ^ j := by
            rw [Subgroup.mem_center_iff.mp hcent y₀]
        _ = (x ^ (1 + (c : ℕ) * p) * x ^ (j * (c : ℕ) * p)) * (y₀ * y₀ ^ j) := by group
        _ = x ^ (1 + (c : ℕ) * p + j * (c : ℕ) * p) * y₀ ^ (j + 1) := by
            rw [← pow_add, ← pow_succ']
        _ = x ^ (1 + (j + 1) * (c : ℕ) * p) * y₀ ^ (j + 1) := by rw [heq_exp]
  have hyx : y * x = x ^ (1 + p) * y := by
    dsimp [y]
    rw [hy₀jx k]
    have hdiv : k * (c : ℕ) = p * (k * (c : ℕ) / p) + 1 := by
      have hm := (Nat.div_add_mod (k * (c : ℕ)) p).symm
      rw [hkc_mod] at hm
      exact hm
    have hexp_eq : 1 + k * (c : ℕ) * p = 1 + p + p ^ 2 * (k * (c : ℕ) / p) := by
      conv_lhs => rw [hdiv]
      ring
    have hxp2 : x ^ (p ^ 2) = 1 := hx_ord ▸ pow_orderOf_eq_one x
    rw [hexp_eq, pow_add, pow_mul, hxp2, one_pow, mul_one]
  exact ⟨x, y, hy_ord, hx_ord, hinf, hyx⟩

lemma nonabelian_p3_exp_p2_equiv {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    {G₁ G₂ : Type*} [Group G₁] [Finite G₁] [Group G₂] [Finite G₂]
    (hG₁ : Nat.card G₁ = p ^ 3) (hnc₁ : ¬ ∀ a b : G₁, a * b = b * a)
    (hnot_p₁ : ¬ ∀ g : G₁, g ^ p = 1)
    (hG₂ : Nat.card G₂ = p ^ 3) (hnc₂ : ¬ ∀ a b : G₂, a * b = b * a)
    (hnot_p₂ : ¬ ∀ g : G₂, g ^ p = 1) :
    Nonempty (G₁ ≃* G₂) := by
  obtain ⟨x₁, y₁, hy₁, hx₁, hinf₁, hrel₁⟩ := nonabelian_p3_exp_p2_witness hp hodd hG₁ hnc₁ hnot_p₁
  obtain ⟨x₂, y₂, hy₂, hx₂, hinf₂, hrel₂⟩ := nonabelian_p3_exp_p2_witness hp hodd hG₂ hnc₂ hnot_p₂
  exact OMA.R_Erdos1160_erdos_1160_R1_H1_R1_H3_R1.mulEquiv_of_same_rel hp.pos (pow_pos hp.pos 2)
    (by rw [hG₁]; ring) hy₁ hx₁ hinf₁ hrel₁ (by rw [hG₂]; ring) hy₂ hx₂ hinf₂ hrel₂

lemma g_prime_cube_le_five {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    Erdos1160.g (p ^ 3) ≤ 5 := by
  classical
  let S_ab : Set FiniteGrp.{0} :=
    {G : FiniteGrp.{0} | Nat.card G = p ^ 3 ∧ ∀ a b : G, a * b = b * a}
  let S_non_p : Set FiniteGrp.{0} :=
    {G : FiniteGrp.{0} | Nat.card G = p ^ 3 ∧ (¬ ∀ a b : G, a * b = b * a) ∧ ∀ g : G, g ^ p = 1}
  let S_non_p2 : Set FiniteGrp.{0} :=
    {G : FiniteGrp.{0} | Nat.card G = p ^ 3 ∧ (¬ ∀ a b : G, a * b = b * a) ∧ ¬ ∀ g : G, g ^ p = 1}
  have hunion : {G : FiniteGrp.{0} | Nat.card G = p ^ 3} = S_ab ∪ (S_non_p ∪ S_non_p2) := by
    ext G
    simp only [Set.mem_ofPred_eq, Set.mem_union, S_ab, S_non_p, S_non_p2]
    by_cases hab : ∀ a b : G, a * b = b * a
    · tauto
    · by_cases hexp : ∀ g : G, g ^ p = 1 <;> tauto
  have h1 : (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) '' S_ab).ncard ≤ 3 :=
    abelian_prime_cube_ncard hp
  have h2 :
      (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) '' S_non_p).ncard ≤ 1 := by
    by_cases hne : S_non_p.Nonempty
    · obtain ⟨G₀, hG₀⟩ := hne
      let c₀ := Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) G₀
      have hsub : Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) '' S_non_p ⊆ {c₀} := by
        rintro _ ⟨G, hG, rfl⟩
        rw [Set.mem_singleton_iff]
        apply Quotient.sound
        obtain ⟨e⟩ := nonabelian_p3_exp_p_equiv hp hG.1 hG.2.1 hG.2.2 hG₀.1 hG₀.2.1 hG₀.2.2
        exact OMA.R_Erdos1160_erdos_1160_R1.finiteGrp_iso_of_mulEquiv e
      exact (Set.ncard_le_ncard hsub (Set.finite_singleton c₀)).trans (by simp)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty, Set.ncard_empty]
      omega
  have h3 :
      (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) '' S_non_p2).ncard ≤ 1 := by
    by_cases hne : S_non_p2.Nonempty
    · obtain ⟨G₀, hG₀⟩ := hne
      let c₀ := Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) G₀
      have hsub : Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) '' S_non_p2 ⊆ {c₀} := by
        rintro _ ⟨G, hG, rfl⟩
        rw [Set.mem_singleton_iff]
        apply Quotient.sound
        obtain ⟨e⟩ := nonabelian_p3_exp_p2_equiv hp hodd hG.1 hG.2.1 hG.2.2 hG₀.1 hG₀.2.1 hG₀.2.2
        exact OMA.R_Erdos1160_erdos_1160_R1.finiteGrp_iso_of_mulEquiv e
      exact (Set.ncard_le_ncard hsub (Set.finite_singleton c₀)).trans (by simp)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty, Set.ncard_empty]
      omega
  change (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = p ^ 3}).ncard ≤ 5
  rw [hunion, Set.image_union, Set.image_union]
  have hu1 := Set.ncard_union_le
    (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) '' S_ab)
    (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) '' S_non_p ∪
      Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) '' S_non_p2)
  have hu2 := Set.ncard_union_le
    (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) '' S_non_p)
    (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) '' S_non_p2)
  omega

theorem main : H1 → H2 → OMA.R_Erdos1160_erdos_1160_R1_H1_R1_H3_R1.H2 := by
  intro h190 hsmall n m hm5 hm300 hodd hpr hsq hsemi hgt hlt
  by_cases hm190 : 190 ≤ m
  · exact h190 n m hm190 hm300 hodd hgt hlt
  · have hm190' : m < 190 := Nat.lt_of_not_ge hm190
    by_cases hcube : ∃ p : ℕ, p.Prime ∧ n = p ^ 3
    · obtain ⟨p, hp, rfl⟩ := hcube
      have hp_odd : Odd p := by
        by_contra hev
        rw [Nat.not_odd_iff_even] at hev
        have hpe := hev.pow_of_ne_zero (by decide : 3 ≠ 0)
        exact absurd hodd (Nat.not_odd_iff_even.mpr hpe)
      have hsub : (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
          {G : FiniteGrp.{0} | Nat.card G = p ^ 3 ∧ Group.IsSolvable G}).ncard ≤
          Erdos1160.g (p ^ 3) :=
        Set.ncard_le_ncard (Set.image_mono (fun _ h => h.1))
          (OMA.R_Erdos1160_erdos_1160_R1.finite_groups_of_order (p ^ 3))
      have hg5 : 5 ≤ Erdos1160.g (2 ^ m) := five_le_g_two_pow (by omega)
      exact hsub.trans ((g_prime_cube_le_five hp hp_odd).trans hg5)
    · by_cases hm6 : 6 ≤ m
      · exact hsmall n m hm6 hm190' hodd hpr hsq hsemi
          (fun p hp heq => hcube ⟨p, hp, heq⟩) hgt hlt
      · exfalso
        have hm_eq5 : m = 5 := by omega
        subst hm_eq5
        obtain ⟨k, rfl⟩ := hodd
        have hcases : 2 * k + 1 = 17 ∨ 2 * k + 1 = 19 ∨ 2 * k + 1 = 21 ∨ 2 * k + 1 = 23 ∨
            2 * k + 1 = 25 ∨ 2 * k + 1 = 27 ∨ 2 * k + 1 = 29 ∨ 2 * k + 1 = 31 := by
          omega
        rcases hcases with h | h | h | h | h | h | h | h <;> rw [h] at hpr hsq hsemi hcube
        · exact hpr (by decide)
        · exact hpr (by decide)
        · exact hsemi 3 7 (by decide) (by decide) (by decide) (by decide)
        · exact hpr (by decide)
        · exact hsq 5 (by decide) (by decide)
        · exact hcube ⟨3, by decide, by decide⟩
        · exact hpr (by decide)
        · exact hpr (by decide)

end OMA.R_Erdos1160_erdos_1160_R1_H1_R1_H3_R1_H2_R1
