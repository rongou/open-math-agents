import Mathlib.Data.Nat.Prime.Defs

namespace OMA.S_mo_451848

/-!
# Unique Prime Above `℘` in Conductor Orders `𝒪_F + ℘^s 𝒪_E` and Canonical Torsion Submodules

Formalization of MathOverflow 451848:
"Canonicality of submodule with respect to reduction"

For a commutative ring extension `R_F ⊆ R_E` (modeling `𝒪_F ⊆ 𝒪_E`), a prime
ideal `℘ ⊆ R_F`, and a conductor level `s ≥ 1`, let `𝒪_s = R_F + ℘^s R_E` and
`𝔮_s = ℘ + ℘^s R_E`. We establish:

1. **Order & Prime Ideal Structure**:
   - `𝒪_s = R_F + ℘^s R_E` is a subring of `R_E` containing `R_F` and `℘^s R_E`;
   - Whenever `℘^s R_E ∩ R_F ⊆ ℘`, `𝔮_s = ℘ + ℘^s R_E` is a prime ideal of `𝒪_s`
     with contraction `𝔮_s ∩ R_F = ℘` (and is maximal in `𝒪_s` whenever `℘` is
     maximal in `R_F`).
2. **Uniqueness of the Prime Above `℘` in `𝒪_s` (`s ≥ 1`)**:
   - Every prime ideal `𝒬` of `𝒪_s` lying over `℘` (`𝒬 ∩ R_F = ℘`) satisfies
     `𝒬 = 𝔮_s = ℘ + ℘^s R_E`;
   - Consequently, for every prime ideal `𝔭` of `R_E` lying over `℘`, its
     contraction is `𝔭 ∩ 𝒪_s = 𝔮_s`, independent of the choice of `𝔭` above `℘`.
3. **Independence and Structure of the Torsion Submodule `A_s[𝔭 ∩ 𝒪_s]`**:
   - For any `𝒪_s`-module `A_s`, `A_s[𝔭 ∩ 𝒪_s] = A_s[𝔮_s] = A_s[℘] ∩ A_s[℘^s R_E]`
     is an `𝒪_s`-submodule independent of the choice of prime `𝔭` of `R_E` above `℘`.
4. **Split-Prime Local Model (`ℤ ↪ ℤ × ℤ`, `℘ = pℤ`): Exact `s = 0` vs. `s ≥ 1` Dichotomy**:
   - For every prime `p`, `𝔭₁ = pℤ × ℤ` and `𝔭₂ = ℤ × pℤ` are two distinct
     primes of `ℤ × ℤ` lying over `pℤ`;
   - At `s = 0` (maximal order `𝒪_0 = ℤ × ℤ`), the torsion submodules of
     `A_0 = (ℤ/pℤ) × (ℤ/pℤ)` satisfy `A_0[𝔭₁] ≠ A_0[𝔭₂]`;
   - At every `s ≥ 1`, `𝒪_s = {(x, y) | p^s ∣ (x - y)}` collapses both primes
     to the unique prime `𝔮_s = 𝔭₁ ∩ 𝒪_s = 𝔭₂ ∩ 𝒪_s`, and on `A_s = 𝒪_s / p𝒪_s`
     the canonical submodule `A_s[𝔮_s]` is proper and nonzero (containing
     `(p^s, 0) mod p𝒪_s ≠ 0` and excluding `(1, 1) mod p𝒪_s`).
-/

theorem main :
    -- Parts 1-3: General commutative ring extension R_F ⊆ R_E, prime ℘ ⊆ R_F, conductor s ≥ 1
    (∀ (R : Type) (zero one : R) (add mul : R → R → R) (neg : R → R),
      (∀ x y z, add (add x y) z = add x (add y z)) →
      (∀ x y, add x y = add y x) →
      (∀ x, add zero x = x) →
      (∀ x, add (neg x) x = zero) →
      (∀ x y z, mul (mul x y) z = mul x (mul y z)) →
      (∀ x y, mul x y = mul y x) →
      (∀ x, mul one x = x) →
      (∀ x y z, mul x (add y z) = add (mul x y) (mul x z)) →
      let sumR : ℕ → (ℕ → R) → R := fun n f =>
        Nat.rec zero (fun k acc => add acc (f k)) n
      let prodR : ℕ → (ℕ → R) → R := fun n f =>
        Nat.rec one (fun k acc => mul acc (f k)) n
      ∀ (RF wp : R → Prop),
        RF one →
        (∀ a b, RF a → RF b → RF (add a b)) →
        (∀ a, RF a → RF (neg a)) →
        (∀ a b, RF a → RF b → RF (mul a b)) →
        (∀ a, wp a → RF a) →
        wp zero →
        (∀ a b, wp a → wp b → wp (add a b)) →
        (∀ a, wp a → wp (neg a)) →
        (∀ a b, RF a → wp b → wp (mul a b)) →
        ¬ wp one →
        (∀ a b, RF a → RF b → wp (mul a b) → wp a ∨ wp b) →
        let wpProd : ℕ → R → Prop := fun s x =>
          ∃ (f : ℕ → R) (e : R), (∀ i, i < s → wp (f i)) ∧ x = mul (prodR s f) e
        let wpPowE : ℕ → R → Prop := fun s x =>
          ∃ (n : ℕ) (t : ℕ → R), (∀ i, i < n → wpProd s (t i)) ∧ x = sumR n t
        let Os : ℕ → R → Prop := fun s x =>
          ∃ a b, RF a ∧ wpPowE s b ∧ x = add a b
        let qs : ℕ → R → Prop := fun s x =>
          ∃ a b, wp a ∧ wpPowE s b ∧ x = add a b
        ∀ s : ℕ, 1 ≤ s →
          (∀ a, RF a → wpPowE s a → wp a) →
          -- Part 1: Os s is a subring and qs s is a prime (resp. maximal) ideal lying over wp
          ((Os s one ∧
            (∀ x y, Os s x → Os s y → Os s (add x y)) ∧
            (∀ x, Os s x → Os s (neg x)) ∧
            (∀ x y, Os s x → Os s y → Os s (mul x y)) ∧
            (∀ a, RF a → Os s a) ∧
            (∀ b, wpPowE s b → Os s b)) ∧
           ((∀ x, qs s x → Os s x) ∧
            qs s zero ∧
            (∀ x y, qs s x → qs s y → qs s (add x y)) ∧
            (∀ x, qs s x → qs s (neg x)) ∧
            (∀ x y, Os s x → qs s y → qs s (mul x y)) ∧
            (∀ a, RF a → (qs s a ↔ wp a)) ∧
            ¬ qs s one ∧
            (∀ x y, Os s x → Os s y → qs s (mul x y) → qs s x ∨ qs s y)) ∧
           ((∀ a, RF a → ¬ wp a → ∃ b c, RF b ∧ wp c ∧ add (mul a b) c = one) →
            (∀ x, Os s x → ¬ qs s x → ∃ y z, Os s y ∧ qs s z ∧ add (mul x y) z = one))) ∧
          -- Part 2: Uniqueness of the prime ideal above wp in Os s, and contraction P ∩ Os s = qs s
          ((∀ Q : R → Prop,
              (∀ x, Q x → Os s x) →
              (∀ x y, Q x → Q y → Q (add x y)) →
              (∀ x, Q x → Q (neg x)) →
              (∀ x y, Os s x → Q y → Q (mul x y)) →
              (∀ x y, Os s x → Os s y → Q (mul x y) → Q x ∨ Q y) →
              (∀ a, RF a → (Q a ↔ wp a)) →
              ∀ x, Q x ↔ qs s x) ∧
           (∀ P : R → Prop,
              (∀ x y, P x → P y → P (add x y)) →
              (∀ x, P x → P (neg x)) →
              (∀ x y, P y → P (mul x y)) →
              (∀ x y, P (mul x y) → P x ∨ P y) →
              (∀ a, RF a → (P a ↔ wp a)) →
              ∀ x, (P x ∧ Os s x) ↔ qs s x)) ∧
          -- Part 3: Torsion submodule A_s[P ∩ Os s] = A_s[qs s] is independent of P
          (∀ (M : Type) (mzero : M) (madd : M → M → M) (smul : R → M → M),
            madd mzero mzero = mzero →
            (∀ r, Os s r → smul r mzero = mzero) →
            (∀ r m1 m2, Os s r → smul r (madd m1 m2) = madd (smul r m1) (smul r m2)) →
            (∀ r1 r2 m, Os s r1 → Os s r2 → smul (add r1 r2) m = madd (smul r1 m) (smul r2 m)) →
            (∀ r1 r2 m, Os s r1 → Os s r2 → smul (mul r1 r2) m = smul r1 (smul r2 m)) →
            let tors : (R → Prop) → M → Prop := fun I m => ∀ r, I r → smul r m = mzero
            (∀ m, tors (qs s) m ↔ (tors wp m ∧ tors (wpPowE s) m)) ∧
            tors (qs s) mzero ∧
            (∀ m1 m2, tors (qs s) m1 → tors (qs s) m2 → tors (qs s) (madd m1 m2)) ∧
            (∀ r m, Os s r → tors (qs s) m → tors (qs s) (smul r m)) ∧
            (∀ P1 P2 : R → Prop,
              (∀ x y, P1 x → P1 y → P1 (add x y)) →
              (∀ x, P1 x → P1 (neg x)) → (∀ x y, P1 y → P1 (mul x y)) →
              (∀ x y, P1 (mul x y) → P1 x ∨ P1 y) → (∀ a, RF a → (P1 a ↔ wp a)) →
              (∀ x y, P2 x → P2 y → P2 (add x y)) →
              (∀ x, P2 x → P2 (neg x)) → (∀ x y, P2 y → P2 (mul x y)) →
              (∀ x y, P2 (mul x y) → P2 x ∨ P2 y) → (∀ a, RF a → (P2 a ↔ wp a)) →
              ∀ m, tors (fun r => P1 r ∧ Os s r) m ↔ tors (fun r => P2 r ∧ Os s r) m))) ∧
    -- Part 4: Concrete split-prime local model ℤ ↪ ℤ × ℤ, ℘ = pℤ (s = 0 vs. s ≥ 1 dichotomy)
    (∀ p : ℕ, Nat.Prime p →
      let p1 : ℤ × ℤ → Prop := fun z => (p : ℤ) ∣ z.1
      let p2 : ℤ × ℤ → Prop := fun z => (p : ℤ) ∣ z.2
      let OsZ : ℕ → ℤ × ℤ → Prop := fun s z => ((p ^ s : ℕ) : ℤ) ∣ (z.1 - z.2)
      let qsZ : ℕ → ℤ × ℤ → Prop := fun s z =>
        OsZ s z ∧ (p : ℤ) ∣ z.1 ∧ (p : ℤ) ∣ z.2
      let pOsZ : ℕ → ℤ × ℤ → Prop := fun s z =>
        ∃ u : ℤ × ℤ, OsZ s u ∧ z = ((p : ℤ) * u.1, (p : ℤ) * u.2)
      -- Two distinct primes above pℤ in ℤ × ℤ
      (∃ z : ℤ × ℤ, p1 z ∧ ¬ p2 z) ∧
      -- At s = 0, A_0 = (ℤ/pℤ) × (ℤ/pℤ) has A_0[p1] ≠ A_0[p2]
      (∃ v : ℤ × ℤ,
        (∀ r : ℤ × ℤ, p1 r → (p : ℤ) ∣ (r.1 * v.1) ∧ (p : ℤ) ∣ (r.2 * v.2)) ∧
        ¬ (∀ r : ℤ × ℤ, p2 r → (p : ℤ) ∣ (r.1 * v.1) ∧ (p : ℤ) ∣ (r.2 * v.2))) ∧
      -- At every s ≥ 1, p1 ∩ OsZ s = p2 ∩ OsZ s = qsZ s, and A_s[qsZ s] is proper and nonzero
      (∀ s : ℕ, 1 ≤ s →
        (∀ z : ℤ × ℤ, (p1 z ∧ OsZ s z) ↔ qsZ s z) ∧
        (∀ z : ℤ × ℤ, (p2 z ∧ OsZ s z) ↔ qsZ s z) ∧
        OsZ s (((p ^ s : ℕ) : ℤ), 0) ∧
        ¬ pOsZ s (((p ^ s : ℕ) : ℤ), 0) ∧
        (∀ r : ℤ × ℤ, qsZ s r →
          pOsZ s (r.1 * ((p ^ s : ℕ) : ℤ), r.2 * 0)) ∧
        OsZ s (1, 1) ∧
        ¬ (∀ r : ℤ × ℤ, qsZ s r → pOsZ s (r.1 * 1, r.2 * 1)))) := by
  sorry

end OMA.S_mo_451848
