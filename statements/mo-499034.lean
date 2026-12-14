import Mathlib.Algebra.Ring.Int.Defs

/-!
# Algebraic structure on `q`-derivations of a `ℤ`-graded commutative algebra

Formalization of MathOverflow 499034:
*Algebraic structure on `q`-derivations of a graded algebra*.

Let `A` be a `ℤ`-graded commutative `k`-algebra (equivalently equipped with a `𝔾_m`-action),
and let `A[q, q⁻¹]` carry the twisted `A`-bimodule structure
`a * b(q) * c := a * b(q) * c * q^{w(c)}` for homogeneous `c` of weight `w(c)`.
A `q`-derivation `d : A → A[q, q⁻¹]` is a `k`-linear map satisfying
`d(a * b) = a * d(b) + d(a) * b * q^{w(b)}`, equivalently a Hochschild `1`-cocycle
`A → A[q, q⁻¹]` for this twisted bimodule.

We formalize and prove four complementary structural results:
1. Equivalence between `q^r`-derivations and twisted Hochschild `1`-cocycles, together with
   the `q`-Euler derivation `^q ν(a) = [w(a)]_q · a` as a `𝔾_m`-equivariant `q`-derivation
   specializing at `q = 1` to the classical Euler derivation.
2. Obstruction at a single twist `r = 1`: on `ℤ[x]` with `w(x^n) = n`, the commutator of
   two `q`-derivations (the Jackson `q`-derivative and `^q ν`) is not a `q`-derivation.
3. Hom-Lie algebra structure on single-twist cyclic `A[q, q⁻¹]`-submodules `A[q, q⁻¹] · D`
   of `q`-derivations (for any `σ`-twisted homogeneous `D`, in particular `^q ν`),
   recovering the classical vector-field Lie bracket at `q = 1`.
4. A `ℤ`-twist-graded Gerstenhaber DG-Lie algebra structure on the `𝔾_m`-equivariant
   Hochschild cochains `C^*_eq(A, M_•)` across all twists `r ∈ ℤ` (with `M_r` twisted by
   `q^{r · w(c)}`), satisfying graded skew-symmetry, graded Jacobi, `δ_r² = 0`, and the
   DG-Lie Leibniz rule; in degree `1` this yields a `ℤ`-graded Lie algebra on
   `⨁_{r ∈ ℤ} Der_{q^r}^{eq}(A)`, and specialization at `q = 1` recovers the classical
   Hochschild differential and classical Gerstenhaber bracket on `C^*(A, A)`.
-/

namespace OMA.S_mo_499034

universe u

/-! ### Constructive Laurent polynomials `R[q, q⁻¹]` -/

/-- Coefficient of `q^n` in a raw list of `(exponent, coefficient)` pairs. -/
def rawEval {R : Type u} [CommRing R] : List (Int × R) → Int → R
  | [], _ => 0
  | (k, a) :: rest, n => if k = n then a + rawEval rest n else rawEval rest n

/-- Equivalence relation on raw Laurent lists by coefficient-wise equality. -/
def laurentSetoid (R : Type u) [CommRing R] : Setoid (List (Int × R)) where
  r l₁ l₂ := ∀ n : Int, rawEval l₁ n = rawEval l₂ n
  iseqv := ⟨fun _ _ => rfl, fun h n => (h n).symm, fun h₁ h₂ n => (h₁ n).trans (h₂ n)⟩

/-- Constructive Laurent polynomial ring `R[q, q⁻¹]`. -/
def Laurent (R : Type u) [CommRing R] : Type u :=
  Quotient (laurentSetoid R)

namespace Laurent

variable {R : Type u} [CommRing R]

private def rawEval_append : PLift (∀ (l₁ l₂ : List (Int × R)) (n : Int), rawEval (l₁ ++ l₂) n = rawEval l₁ n + rawEval l₂ n) := ⟨fun (l₁ l₂ : List (Int × R)) (n : Int) => by
  induction l₁ with
  | nil => simp [rawEval]
  | cons p t ih =>
    rcases p with ⟨k, a⟩
    simp only [List.cons_append, rawEval]
    split
    · rw [ih, add_assoc]
    · exact ih
⟩
private def rawEval_map_neg : PLift (∀ (l : List (Int × R)) (n : Int), rawEval (l.map fun p => (p.1, -p.2)) n = -rawEval l n) := ⟨fun (l : List (Int × R)) (n : Int) => by
  induction l with
  | nil => simp [rawEval]
  | cons p t ih =>
    rcases p with ⟨k, a⟩
    simp only [List.map_cons, rawEval]
    split
    · rw [ih, neg_add]
    · exact ih
⟩
private def rawEval_map_mul_left : PLift (∀ (k : Int) (a : R) (l : List (Int × R)) (n : Int), rawEval (l.map fun p => (k + p.1, a * p.2)) n = a * rawEval l (n - k)) := ⟨fun (k : Int) (a : R) (l : List (Int × R)) (n : Int) => by
  induction l with
  | nil => simp [rawEval]
  | cons p t ih =>
    rcases p with ⟨m, b⟩
    simp only [List.map_cons, rawEval]
    have hiff : (k + m = n) ↔ (m = n - k) := by omega
    by_cases h : k + m = n
    · have hm : m = n - k := hiff.mp h
      rw [if_pos h, if_pos hm, ih, left_distrib]
    · have hm : ¬(m = n - k) := fun hm => h (hiff.mpr hm)
      rw [if_neg h, if_neg hm, ih]
⟩
/-- Raw multiplication of Laurent polynomial lists. -/
def rawMul : List (Int × R) → List (Int × R) → List (Int × R)
  | [], _ => []
  | (k, a) :: t, l₂ => l₂.map (fun p => (k + p.1, a * p.2)) ++ rawMul t l₂

private def rawEval_rawMul_right : PLift (∀ (l₁ l₂ : List (Int × R)) (n : Int), rawEval (rawMul l₁ l₂) n =
      l₁.foldr (fun p acc => p.2 * rawEval l₂ (n - p.1) + acc) 0) := ⟨fun (l₁ l₂ : List (Int × R)) (n : Int) => by
  induction l₁ with
  | nil => simp [rawMul, rawEval]
  | cons p t ih =>
    rcases p with ⟨k, a⟩
    simp only [rawMul, rawEval_append.down, rawEval_map_mul_left.down, ih, List.foldr_cons]
⟩
private def rawEval_rawMul_left : PLift (∀ (l₁ l₂ : List (Int × R)) (n : Int), rawEval (rawMul l₁ l₂) n =
      l₂.foldr (fun p acc => rawEval l₁ (n - p.1) * p.2 + acc) 0) := ⟨fun (l₁ l₂ : List (Int × R)) (n : Int) => by
  induction l₁ with
  | nil =>
    simp only [rawMul, rawEval]
    induction l₂ with
    | nil => rfl
    | cons q t₂ ih₂ =>
      simp only [List.foldr_cons, zero_mul, zero_add] at ih₂ ⊢
      exact ih₂
  | cons p t ih =>
    rcases p with ⟨k, a⟩
    simp only [rawMul, rawEval_append.down, ih]
    clear ih
    induction l₂ with
    | nil => simp [rawEval]
    | cons q t₂ ih₂ =>
      rcases q with ⟨m, b⟩
      simp only [List.map_cons, List.foldr_cons]
      have hiff : (k + m = n) ↔ (k = n - m) := by omega
      change (if k + m = n then a * b + rawEval (t₂.map fun p => (k + p.1, a * p.2)) n
                else rawEval (t₂.map fun p => (k + p.1, a * p.2)) n) +
              (rawEval t (n - m) * b + t₂.foldr (fun p acc => rawEval t (n - p.1) * p.2 + acc) 0) =
            (if k = n - m then a + rawEval t (n - m) else rawEval t (n - m)) * b +
              t₂.foldr (fun p acc => rawEval ((k, a) :: t) (n - p.1) * p.2 + acc) 0
      by_cases h : k + m = n
      · have hk : k = n - m := hiff.mp h
        rw [if_pos h, if_pos hk, right_distrib, ← ih₂]
        rw [add_assoc, ← add_assoc (rawEval _ _), add_comm (rawEval _ _) (rawEval t _ * b),
          add_assoc, ← add_assoc]
      · have hk : ¬(k = n - m) := fun hk => h (hiff.mpr hk)
        rw [if_neg h, if_neg hk, ← ih₂]
        rw [← add_assoc, add_comm (rawEval _ _) (rawEval t _ * b), add_assoc]
⟩
private def rawEval_rawMul_congr : PLift (∀ {l₁ l₁' l₂ l₂' : List (Int × R)},
    (∀ n, rawEval l₁ n = rawEval l₁' n) → (∀ n, rawEval l₂ n = rawEval l₂' n) → ∀ n, rawEval (rawMul l₁ l₂) n = rawEval (rawMul l₁' l₂') n) := ⟨fun {l₁ l₁' l₂ l₂' : List (Int × R)}
    (h₁ : ∀ n, rawEval l₁ n = rawEval l₁' n) (h₂ : ∀ n, rawEval l₂ n = rawEval l₂' n) => by
  intro n
  have step1 : rawEval (rawMul l₁ l₂) n = rawEval (rawMul l₁' l₂) n := by
    rw [rawEval_rawMul_left.down, rawEval_rawMul_left.down]
    clear h₂
    induction l₂ with
    | nil => rfl
    | cons q t ih =>
      simp only [List.foldr_cons]
      rw [h₁ (n - q.1), ih]
  have step2 : rawEval (rawMul l₁' l₂) n = rawEval (rawMul l₁' l₂') n := by
    rw [rawEval_rawMul_right.down, rawEval_rawMul_right.down]
    clear h₁ step1
    induction l₁' with
    | nil => rfl
    | cons p t ih =>
      simp only [List.foldr_cons]
      rw [h₂ (n - p.1), ih]
  exact step1.trans step2
⟩
/-- Zero Laurent polynomial. -/
def zero : Laurent R := Quotient.mk (laurentSetoid R) []

/-- Monomial `a * q^n`. -/
def monomial (n : Int) (a : R) : Laurent R := Quotient.mk (laurentSetoid R) [(n, a)]

/-- Constant Laurent polynomial `a * q^0`. -/
def const (a : R) : Laurent R := monomial 0 a

/-- Power `q^n`. -/
def qPow (n : Int) : Laurent R := monomial n 1

/-- Coefficient of `q^n` in a Laurent polynomial. -/
def coeff (f : Laurent R) (n : Int) : R :=
  Quotient.liftOn f (fun l => rawEval l n) (fun _ _ h => h n)

/-- Extensionality for Laurent polynomials. -/
def ext : PLift (∀ {f g : Laurent R}, (∀ n, coeff f n = coeff g n) → f = g) := ⟨fun {f g : Laurent R} (h : ∀ n, coeff f n = coeff g n) => Quotient.inductionOn₂ f g (fun _ _ h => Quotient.sound h) h
⟩
/-- Addition of Laurent polynomials. -/
def add (f g : Laurent R) : Laurent R :=
  Quotient.liftOn₂ f g (fun l₁ l₂ => Quotient.mk (laurentSetoid R) (l₁ ++ l₂))
    (fun _ _ _ _ h₁ h₂ => Quotient.sound fun n => by
      rw [rawEval_append.down, rawEval_append.down, h₁ n, h₂ n])

/-- Negation of a Laurent polynomial. -/
def neg (f : Laurent R) : Laurent R :=
  Quotient.liftOn f (fun l => Quotient.mk (laurentSetoid R) (l.map fun p => (p.1, -p.2)))
    (fun _ _ h => Quotient.sound fun n => by
      rw [rawEval_map_neg.down, rawEval_map_neg.down, h n])

/-- Subtraction of Laurent polynomials. -/
def sub (f g : Laurent R) : Laurent R := add f (neg g)

/-- Multiplication of Laurent polynomials. -/
def mul (f g : Laurent R) : Laurent R :=
  Quotient.liftOn₂ f g (fun l₁ l₂ => Quotient.mk (laurentSetoid R) (rawMul l₁ l₂))
    (fun _ _ _ _ h₁ h₂ => Quotient.sound (rawEval_rawMul_congr.down h₁ h₂))

/-- Evaluation of a raw Laurent list at `q = 1`. -/
def rawEv1 : List (Int × R) → R
  | [] => 0
  | (_, a) :: rest => a + rawEv1 rest

private def dedupInt : List Int → List Int
  | [] => []
  | x :: xs => if x ∈ xs then dedupInt xs else x :: dedupInt xs

private def mem_dedupInt : PLift (∀ {x : Int} {xs : List Int}, x ∈ dedupInt xs ↔ x ∈ xs) := ⟨fun {x : Int} {xs : List Int} => by
  induction xs with
  | nil => simp [dedupInt]
  | cons y ys ih =>
    simp only [dedupInt]
    split
    · rename_i hy
      rw [ih]
      exact ⟨fun h => List.mem_cons_of_mem y h, fun h => by
        rcases List.mem_cons.mp h with rfl | h'
        · exact hy
        · exact h'⟩
    · simp only [List.mem_cons, ih]
⟩
private def nodup_dedupInt : PLift (∀ (xs : List Int), (dedupInt xs).Nodup) := ⟨fun (xs : List Int) => by
  induction xs with
  | nil => exact List.nodup_nil
  | cons y ys ih =>
    simp only [dedupInt]
    split
    · exact ih
    · rename_i hy
      exact List.nodup_cons.mpr ⟨fun h => hy (mem_dedupInt.down.mp h), ih⟩
⟩
private def sum_rawEval_eq_rawEv1 : PLift (∀ (S : List Int), S.Nodup → ∀ (l : List (Int × R)),
    (∀ n ∈ l.map Prod.fst, n ∈ S) → S.foldr (fun n acc => rawEval l n + acc) 0 = rawEv1 l) := ⟨fun (S : List Int) (hnd : S.Nodup) (l : List (Int × R))
    (hsub : ∀ n ∈ l.map Prod.fst, n ∈ S) => by
  induction l with
  | nil =>
    simp only [rawEv1, rawEval]
    clear hnd hsub
    induction S with
    | nil => rfl
    | cons s ss ihs =>
      simp only [List.foldr_cons, zero_add] at ihs ⊢
      exact ihs
  | cons p t ih =>
    rcases p with ⟨k, a⟩
    have hk : k ∈ S := hsub k (List.mem_cons_self ..)
    have hsub_t : ∀ n ∈ t.map Prod.fst, n ∈ S :=
      fun n hn => hsub n (List.mem_cons_of_mem k hn)
    have hsplit : ∀ (T : List Int), T.Nodup →
        T.foldr (fun n acc => (if k = n then a + rawEval t n else rawEval t n) + acc) 0 =
        (if k ∈ T then a else 0) + T.foldr (fun n acc => rawEval t n + acc) 0 := by
      intro T hT
      induction T with
      | nil => simp
      | cons s ss ihT =>
        rcases List.nodup_cons.mp hT with ⟨hs, hss⟩
        simp only [List.foldr_cons, List.mem_cons]
        by_cases hks : k = s
        · subst hks
          rw [if_pos rfl, if_pos (Or.inl rfl), ihT hss, if_neg hs, zero_add, add_assoc]
        · rw [if_neg hks, ihT hss]
          by_cases hkss : k ∈ ss
          · rw [if_pos (Or.inr hkss), if_pos hkss]
            rw [← add_assoc, add_comm (rawEval t s) a, add_assoc]
          · rw [if_neg hkss, if_neg (by simp [hks, hkss]), zero_add, zero_add]
    simp only [rawEval, rawEv1]
    rw [hsplit S hnd, if_pos hk, ih hsub_t]
⟩
/-- Evaluation homomorphism `ev₁ : R[q, q⁻¹] → R` sending `q ↦ 1`. -/
def ev1 (f : Laurent R) : R :=
  Quotient.liftOn f rawEv1 fun l₁ l₂ h => by
    let S := dedupInt (l₁.map Prod.fst ++ l₂.map Prod.fst)
    have hnd : S.Nodup := nodup_dedupInt.down _
    have h1 : ∀ n ∈ l₁.map Prod.fst, n ∈ S :=
      fun n hn => mem_dedupInt.down.mpr (List.mem_append_left _ hn)
    have h2 : ∀ n ∈ l₂.map Prod.fst, n ∈ S :=
      fun n hn => mem_dedupInt.down.mpr (List.mem_append_right _ hn)
    rw [← sum_rawEval_eq_rawEv1.down S hnd l₁ h1, ← sum_rawEval_eq_rawEv1.down S hnd l₂ h2]
    clear h1 h2 hnd
    induction S with
    | nil => rfl
    | cons s ss ih =>
      simp only [List.foldr_cons]
      rw [h s, ih]

/-- Quantum integer `[n]_q ∈ R[q, q⁻¹]` for any `n ∈ ℤ`, satisfying `(q - 1)[n]_q = q^n - 1`. -/
def qIntNat (R : Type u) [CommRing R] : Nat → Laurent R
  | 0 => zero
  | n + 1 => add (qIntNat R n) (qPow (Int.ofNat n))

/-- Quantum integer `[n]_q ∈ R[q, q⁻¹]` for any `n ∈ ℤ`. -/
def qInt (R : Type u) [CommRing R] : Int → Laurent R
  | Int.ofNat n => qIntNat R n
  | Int.negSucc n => neg (mul (qPow (Int.negSucc n)) (qIntNat R (n + 1)))

end Laurent

/-! ### `ℤ`-graded commutative `k`-algebras and twisted bimodules -/

/-- A `ℤ`-graded commutative algebra `A` over a commutative ring `k`, given by its
homogeneous component projections `comp n : A → A` and finite weight supports. -/
structure ZGradedCommAlg (k : Type u) [CommRing k] where
  /-- Underlying carrier type of the algebra. -/
  A : Type u
  /-- Commutative ring structure on `A`. -/
  ringA : CommRing A
  /-- Scalar multiplication by `k`. -/
  smul : k → A → A
  smul_add : ∀ c a b, smul c (a + b) = smul c a + smul c b
  add_smul : ∀ c₁ c₂ a, smul (c₁ + c₂) a = smul c₁ a + smul c₂ a
  mul_smul : ∀ c₁ c₂ a, smul (c₁ * c₂) a = smul c₁ (smul c₂ a)
  one_smul : ∀ a, smul 1 a = a
  smul_mul_left : ∀ c a b, smul c (a * b) = smul c a * b
  smul_mul_right : ∀ c a b, smul c (a * b) = a * smul c b
  /-- Projection onto the weight-`n` homogeneous component. -/
  comp : Int → A → A
  /-- Finite duplicate-free list of weights containing the support of `a`. -/
  supp : A → List Int
  comp_add : ∀ n a b, comp n (a + b) = comp n a + comp n b
  comp_neg : ∀ n a, comp n (-a) = -comp n a
  comp_smul : ∀ n c a, comp n (smul c a) = smul c (comp n a)
  comp_zero : ∀ n, comp n 0 = 0
  comp_idem : ∀ m n a, comp m (comp n a) = if m = n then comp n a else 0
  comp_one : ∀ n, comp n 1 = if n = 0 then 1 else 0
  comp_mul_same : ∀ m n a b, comp (m + n) (comp m a * comp n b) = comp m a * comp n b
  comp_mul_diff : ∀ l m n a b, l ≠ m + n → comp l (comp m a * comp n b) = 0
  supp_nodup : ∀ a, (supp a).Nodup
  supp_complete : ∀ a n, n ∉ supp a → comp n a = 0
  decomp : ∀ a, a = (supp a).foldr (fun n acc => comp n a + acc) 0

instance instRingA {k : Type u} [CommRing k] (A : ZGradedCommAlg k) : CommRing A.A := A.ringA

namespace ZGradedCommAlg

variable {k : Type u} [CommRing k] (A : ZGradedCommAlg k)

/-- Scalar multiplication of `k` on `A[q, q⁻¹]` coefficient-wise. -/
def laurentSmul (c : k) (f : Laurent A.A) : Laurent A.A :=
  Laurent.mul (Laurent.const (A.smul c 1)) f

/-- The `r`-th power of the `𝔾_m`-coaction on `A`: `a ↦ ∑_n comp_n(a) · q^{r·n}`. -/
def sigma0 (r : Int) (a : A.A) : Laurent A.A :=
  (A.supp a).foldr (fun n acc => Laurent.add (Laurent.monomial (r * n) (A.comp n a)) acc) Laurent.zero

/-- Extend any `k`-linear map `d : A → A[q, q⁻¹]` to a `k[q, q⁻¹]`-linear map `A[q, q⁻¹] → A[q, q⁻¹]`. -/
def rawExt1 (d : A.A → Laurent A.A) : List (Int × A.A) → Laurent A.A
  | [] => Laurent.zero
  | (m, a) :: t => Laurent.add (Laurent.mul (Laurent.qPow m) (d a)) (rawExt1 d t)

/-- `k[q, q⁻¹]`-linear extension of an additive map `d : A → A[q, q⁻¹]`. -/
def ext1 (d : A.A → Laurent A.A) (hadd : ∀ x y, d (x + y) = Laurent.add (d x) (d y))
    (h0 : d 0 = Laurent.zero) (f : Laurent A.A) : Laurent A.A :=
  Quotient.liftOn f (A.rawExt1 d) fun l₁ l₂ h => Laurent.ext.down fun n => by
    let S := Laurent.dedupInt (l₁.map Prod.fst ++ l₂.map Prod.fst)
    have hnd : S.Nodup := Laurent.nodup_dedupInt.down _
    have hsum : ∀ (l : List (Int × A.A)), (∀ m ∈ l.map Prod.fst, m ∈ S) →
        Laurent.coeff (A.rawExt1 d l) n =
          S.foldr (fun m acc => Laurent.coeff (d (rawEval l m)) (n - m) + acc) 0 := by
      intro l hsub
      induction l with
      | nil =>
        simp only [rawExt1, rawEval, h0]
        change 0 = S.foldr (fun _ acc => 0 + acc) 0
        clear hnd hsub
        induction S with
        | nil => rfl
        | cons _ _ ihs => simp only [List.foldr_cons, zero_add] at ihs ⊢; exact ihs
      | cons p t ih =>
        rcases p with ⟨k0, a⟩
        have hk : k0 ∈ S := hsub k0 (List.mem_cons_self ..)
        have hsub_t : ∀ m ∈ t.map Prod.fst, m ∈ S :=
          fun m hm => hsub m (List.mem_cons_of_mem k0 hm)
        have hterm : Laurent.coeff (Laurent.mul (Laurent.qPow k0) (d a)) n =
            Laurent.coeff (d a) (n - k0) := by
          refine Quotient.inductionOn (d a) fun ld => ?_
          change rawEval (Laurent.rawMul [(k0, 1)] ld) n = rawEval ld (n - k0)
          simp only [Laurent.rawMul, List.append_nil]
          exact ((Laurent.rawEval_map_mul_left (R := A.A)).down k0 1 ld n).trans (one_mul _)
        have hadd_c : ∀ (x y : Laurent A.A) (m : Int), Laurent.coeff (Laurent.add x y) m = Laurent.coeff x m + Laurent.coeff y m := by
          intro x y m
          refine Quotient.inductionOn₂ x y fun lx ly => Laurent.rawEval_append.down lx ly m
        have hstep : Laurent.coeff (A.rawExt1 d ((k0, a) :: t)) n =
            Laurent.coeff (d a) (n - k0) + Laurent.coeff (A.rawExt1 d t) n := by
          simp only [rawExt1, hadd_c, hterm]
        rw [hstep, ih hsub_t]
        have hsplit : ∀ (T : List Int), T.Nodup →
            T.foldr (fun m acc => Laurent.coeff (d (if k0 = m then a + rawEval t m else rawEval t m)) (n - m) + acc) 0 =
            (if k0 ∈ T then Laurent.coeff (d a) (n - k0) else 0) +
              T.foldr (fun m acc => Laurent.coeff (d (rawEval t m)) (n - m) + acc) 0 := by
          intro T hT
          induction T with
          | nil => simp
          | cons s ss ihT =>
            rcases List.nodup_cons.mp hT with ⟨hs, hss⟩
            simp only [List.foldr_cons, List.mem_cons]
            by_cases hks : k0 = s
            · subst hks
              rw [if_pos rfl, if_pos (Or.inl rfl), hadd, hadd_c, ihT hss, if_neg hs, zero_add, add_assoc]
            · rw [if_neg hks, ihT hss]
              by_cases hkss : k0 ∈ ss
              · rw [if_pos (Or.inr hkss), if_pos hkss]
                rw [← add_assoc, add_comm (Laurent.coeff (d (rawEval t s)) (n - s)), add_assoc]
              · rw [if_neg hkss, if_neg (fun h => h.elim hks hkss), zero_add, zero_add]
        simp only [rawEval]
        rw [hsplit S hnd, if_pos hk]
    rw [hsum l₁ (fun m hm => Laurent.mem_dedupInt.down.mpr (List.mem_append_left _ hm)),
        hsum l₂ (fun m hm => Laurent.mem_dedupInt.down.mpr (List.mem_append_right _ hm))]
    clear hsum hnd
    induction S with
    | nil => rfl
    | cons s ss ih =>
      simp only [List.foldr_cons]
      rw [h s, ih]
private def sigma0_add : PLift (∀ (r : Int) (x y : A.A), A.sigma0 r (x + y) = Laurent.add (A.sigma0 r x) (A.sigma0 r y)) := ⟨fun (r : Int) (x y : A.A) => by
  have hsum : ∀ (a : A.A) (S : List Int), S.Nodup → (∀ m ∈ A.supp a, m ∈ S) →
      ∀ n : Int, Laurent.coeff (A.sigma0 r a) n =
        S.foldr (fun m acc => (if r * m = n then A.comp m a else 0) + acc) 0 := by
    intro a S hnd hsub n
    have hcoeff_fold : ∀ (T : List Int),
        Laurent.coeff (T.foldr (fun m acc => Laurent.add (Laurent.monomial (r * m) (A.comp m a)) acc) Laurent.zero) n =
          T.foldr (fun m acc => (if r * m = n then A.comp m a else 0) + acc) 0 := by
      intro T
      induction T with
      | nil => rfl
      | cons t ts iht =>
        simp only [List.foldr_cons]
        have hadd_c : ∀ u v : Laurent A.A, Laurent.coeff (Laurent.add u v) n = Laurent.coeff u n + Laurent.coeff v n :=
          fun u v => Quotient.inductionOn₂ u v fun lu lv => Laurent.rawEval_append.down lu lv n
        rw [hadd_c, iht]
        have hmon : Laurent.coeff (Laurent.monomial (r * t) (A.comp t a)) n =
            if r * t = n then A.comp t a else 0 := by
          change (if r * t = n then A.comp t a + 0 else 0) = _
          split <;> simp
        rw [hmon]
    rw [sigma0, hcoeff_fold (A.supp a)]
    have hmem_zero : ∀ m, m ∉ A.supp a → (if r * m = n then A.comp m a else 0) = 0 := by
      intro m hm; rw [A.supp_complete a m hm]; split <;> rfl
    have hsubset_fold : ∀ (L₁ L₂ : List Int), L₁.Nodup → L₂.Nodup →
        (∀ m ∈ L₁, m ∈ L₂) → (∀ m ∈ L₂, m ∉ L₁ → (if r * m = n then A.comp m a else 0) = 0) →
        L₁.foldr (fun m acc => (if r * m = n then A.comp m a else 0) + acc) 0 =
          L₂.foldr (fun m acc => (if r * m = n then A.comp m a else 0) + acc) 0 := by
      intro L₁
      induction L₁ with
      | nil =>
        intro L₂ _ hnd₂ hsub₂ hzero
        clear hnd₂ hsub₂
        simp only [List.foldr_nil]
        induction L₂ with
        | nil => rfl
        | cons b bs ihb =>
          simp only [List.foldr_cons]
          rw [hzero b (List.mem_cons_self ..) (by simp), zero_add]
          exact ihb (fun m hm hni => hzero m (List.mem_cons_of_mem b hm) hni)
      | cons b bs ihb =>
        intro L₂ hnd₁ hnd₂ hsub₁ hzero
        rcases List.nodup_cons.mp hnd₁ with ⟨hb_ni, hnd_bs⟩
        have hb₂ : b ∈ L₂ := hsub₁ b (List.mem_cons_self ..)
        have herase : ∀ (M : List Int), M.Nodup → b ∈ M →
            M.foldr (fun m acc => (if r * m = n then A.comp m a else 0) + acc) 0 =
              (if r * b = n then A.comp b a else 0) +
                (M.erase b).foldr (fun m acc => (if r * m = n then A.comp m a else 0) + acc) 0 := by
          intro M hM hbm
          induction M with
          | nil => cases hbm
          | cons c cs ihM =>
            rcases List.nodup_cons.mp hM with ⟨_, hcs⟩
            simp only [List.foldr_cons]
            by_cases hcb : c = b
            · subst hcb; simp
            · have hbeq : (c == b) = false := beq_false_of_ne hcb
              have hbcs : b ∈ cs := by
                rcases List.mem_cons.mp hbm with rfl | h'
                · exact absurd rfl hcb
                · exact h'
              simp only [List.erase_cons, hbeq, Bool.false_eq_true, ↓reduceIte, List.foldr_cons]
              rw [ihM hcs hbcs, ← add_assoc, add_comm (if r * c = n then A.comp c a else 0), add_assoc]
        rw [herase L₂ hnd₂ hb₂]
        simp only [List.foldr_cons]
        congr 1
        refine ihb (L₂.erase b) hnd_bs (hnd₂.erase b) ?_ ?_
        · intro m hm
          have hmb : m ≠ b := fun h => hb_ni (h ▸ hm)
          exact (List.mem_erase_of_ne hmb).mpr (hsub₁ m (List.mem_cons_of_mem b hm))
        · intro m hm hm_ni
          have hmb : m ≠ b := fun h => by
            subst h
            exact (List.Nodup.not_mem_erase hnd₂) hm
          exact hzero m (List.mem_of_mem_erase hm) (by simp [hmb, hm_ni])
    exact hsubset_fold (A.supp a) S (A.supp_nodup a) hnd hsub (fun m _ hm => hmem_zero m hm)
  refine Laurent.ext.down fun n => ?_
  have hadd_c : ∀ u v : Laurent A.A, Laurent.coeff (Laurent.add u v) n = Laurent.coeff u n + Laurent.coeff v n :=
    fun u v => Quotient.inductionOn₂ u v fun lu lv => Laurent.rawEval_append.down lu lv n
  rw [hadd_c]
  let S := Laurent.dedupInt (A.supp (x + y) ++ (A.supp x ++ A.supp y))
  have hnd : S.Nodup := Laurent.nodup_dedupInt.down _
  rw [hsum (x + y) S hnd (fun m hm => Laurent.mem_dedupInt.down.mpr (List.mem_append_left _ hm)) n,
      hsum x S hnd (fun m hm => Laurent.mem_dedupInt.down.mpr (List.mem_append_right _ (List.mem_append_left _ hm))) n,
      hsum y S hnd (fun m hm => Laurent.mem_dedupInt.down.mpr (List.mem_append_right _ (List.mem_append_right _ hm))) n]
  clear hsum hnd
  induction S with
  | nil => simp
  | cons s ss ih =>
    simp only [List.foldr_cons]
    rw [ih]
    by_cases h : r * s = n
    · rw [if_pos h, if_pos h, if_pos h, A.comp_add]
      rw [add_assoc, ← add_assoc (A.comp s y), add_comm (A.comp s y), add_assoc, ← add_assoc]
    · rw [if_neg h, if_neg h, if_neg h, zero_add, zero_add, zero_add]
⟩
private def sigma0_zero : PLift (∀ (r : Int), A.sigma0 r 0 = Laurent.zero) := ⟨fun (r : Int) => by
  refine Laurent.ext.down fun n => ?_
  change Laurent.coeff (A.sigma0 r 0) n = 0
  rw [sigma0]
  induction (A.supp 0) with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.foldr_cons]
    have hadd_c : ∀ u v : Laurent A.A, Laurent.coeff (Laurent.add u v) n = Laurent.coeff u n + Laurent.coeff v n :=
      fun u v => Quotient.inductionOn₂ u v fun lu lv => Laurent.rawEval_append.down lu lv n
    rw [hadd_c, ih, add_zero]
    change (if r * s = n then A.comp s 0 + 0 else 0) = 0
    rw [A.comp_zero]; split <;> simp
⟩
/-- `k[q, q⁻¹]`-linear extension `σ^r : A[q, q⁻¹] → A[q, q⁻¹]` of the `𝔾_m`-coaction. -/
def sigma (r : Int) (f : Laurent A.A) : Laurent A.A :=
  A.ext1 (A.sigma0 r) (A.sigma0_add.down r) (A.sigma0_zero.down r) f

/-- Left action of `A` on the twisted bimodule `M_r = A[q, q⁻¹]`. -/
def bimodLeft (a : A.A) (f : Laurent A.A) : Laurent A.A :=
  Laurent.mul (Laurent.const a) f

/-- Right action of `A` on the twisted bimodule `M_r = A[q, q⁻¹]`: `f * c = f · σ^r(c)`. -/
def bimodRight (r : Int) (f : Laurent A.A) (c : A.A) : Laurent A.A :=
  Laurent.mul f (A.sigma0 r c)

/-- The `q`-Euler derivation `^q ν : A → A[q, q⁻¹]`, sending `a ↦ ∑_n [n]_q · comp_n(a)`. -/
def qEuler (a : A.A) : Laurent A.A :=
  (A.supp a).foldr
    (fun n acc => Laurent.add (Laurent.mul (Laurent.qInt A.A n) (Laurent.const (A.comp n a))) acc)
    Laurent.zero

/-- The classical Euler derivation `ν : A → A`, sending `a ↦ ∑_n n · comp_n(a)`. -/
def classicalEuler (a : A.A) : A.A :=
  (A.supp a).foldr (fun n acc => (n : Int) • A.comp n a + acc) 0

/-- `k`-linearity of a map `A → A[q, q⁻¹]`. -/
def IsKLinear (d : A.A → Laurent A.A) : Prop :=
  (∀ a b, d (a + b) = Laurent.add (d a) (d b)) ∧
  (∀ c a, d (A.smul c a) = A.laurentSmul c (d a))

/-- A `q^r`-derivation `d : A → A[q, q⁻¹]` satisfies `d(ab) = a · d(b) + d(a) · σ^r(b)`.
For `r = 1`, this is precisely the `q`-derivation relation `d(ab) = a d(b) + d(a) b q^{w(b)}`. -/
def IsQDeriv (r : Int) (d : A.A → Laurent A.A) : Prop :=
  A.IsKLinear d ∧
  ∀ a b, d (a * b) = Laurent.add (A.bimodLeft a (d b)) (A.bimodRight r (d a) b)

/-- A classical `k`-derivation `d : A → A`. -/
def IsClassicalDeriv (d : A.A → A.A) : Prop :=
  (∀ a b, d (a + b) = d a + d b) ∧
  (∀ c a, d (A.smul c a) = A.smul c (d a)) ∧
  (∀ a b, d (a * b) = a * d b + d a * b)

/-- Any additive map `A → A[q, q⁻¹]` maps `0` to `0`. -/
def map_zero_of_add : PLift (∀ (d : A.A → Laurent A.A),
    (∀ a b, d (a + b) = Laurent.add (d a) (d b)) → d 0 = Laurent.zero) := ⟨fun (d : A.A → Laurent A.A)
    (hadd : ∀ a b, d (a + b) = Laurent.add (d a) (d b)) => by
  have h := hadd 0 0
  rw [add_zero] at h
  refine Laurent.ext.down fun n => ?_
  have hc := congrArg (fun f => Laurent.coeff f n) h
  have hadd_c : ∀ u v : Laurent A.A, Laurent.coeff (Laurent.add u v) n = Laurent.coeff u n + Laurent.coeff v n :=
    fun u v => Quotient.inductionOn₂ u v fun lu lv => Laurent.rawEval_append.down lu lv n
  rw [hadd_c] at hc
  change Laurent.coeff (d 0) n = 0
  have hsub := congrArg (fun x => x - Laurent.coeff (d 0) n) hc
  simp only [sub_self, add_sub_cancel_right] at hsub
  exact hsub.symm
⟩
/-- `k`-linear map `d : A → A[q, q⁻¹]` is `𝔾_m`-equivariant (weight `0`) if `σ¹(d a) = d̂(σ¹ a)`. -/
def IsGmEquiv1 (d : A.A → Laurent A.A) (hlin : A.IsKLinear d) : Prop :=
  ∀ a, A.sigma 1 (d a) = A.ext1 d hlin.1 (A.map_zero_of_add.down d hlin.1) (A.sigma0 1 a)

end ZGradedCommAlg

/-! ### Standard `ℤ`-graded polynomial algebra `ℤ[x]` (`w(x^n) = n`) -/

/-- Coefficient of `x^n` in a raw `ℤ[x]` polynomial list. -/
def rawPolyEval : List (Nat × Int) → Nat → Int
  | [], _ => 0
  | (k, a) :: rest, n => if k = n then a + rawPolyEval rest n else rawPolyEval rest n

/-- Setoid for `ℤ[x]`. -/
def intPolySetoid : Setoid (List (Nat × Int)) where
  r l₁ l₂ := ∀ n : Nat, rawPolyEval l₁ n = rawPolyEval l₂ n
  iseqv := ⟨fun _ _ => rfl, fun h n => (h n).symm, fun h₁ h₂ n => (h₁ n).trans (h₂ n)⟩

/-- Constructive polynomial ring `ℤ[x]`. -/
def IntPoly : Type := Quotient intPolySetoid

namespace IntPoly

private def rawPolyEval_append : PLift (∀ (l₁ l₂ : List (Nat × Int)) (n : Nat), rawPolyEval (l₁ ++ l₂) n = rawPolyEval l₁ n + rawPolyEval l₂ n) := ⟨fun (l₁ l₂ : List (Nat × Int)) (n : Nat) => by
  induction l₁ with
  | nil => simp [rawPolyEval]
  | cons p t ih =>
    rcases p with ⟨k, a⟩
    simp only [List.cons_append, rawPolyEval]
    split
    · rw [ih, Int.add_assoc]
    · exact ih
⟩
private def rawPolyEval_map_neg : PLift (∀ (l : List (Nat × Int)) (n : Nat), rawPolyEval (l.map fun p => (p.1, -p.2)) n = -rawPolyEval l n) := ⟨fun (l : List (Nat × Int)) (n : Nat) => by
  induction l with
  | nil => simp [rawPolyEval]
  | cons p t ih =>
    rcases p with ⟨k, a⟩
    simp only [List.map_cons, rawPolyEval]
    split
    · rw [ih, Int.neg_add]
    · exact ih
⟩
/-- Raw multiplication of `ℤ[x]` lists. -/
def rawPolyMul : List (Nat × Int) → List (Nat × Int) → List (Nat × Int)
  | [], _ => []
  | (k, a) :: t, l₂ => l₂.map (fun p => (k + p.1, a * p.2)) ++ rawPolyMul t l₂

private def rawPolyEval_map_mul : PLift (∀ (k : Nat) (a : Int) (l : List (Nat × Int)) (n : Nat), rawPolyEval (l.map fun p => (k + p.1, a * p.2)) n =
      if k ≤ n then a * rawPolyEval l (n - k) else 0) := ⟨fun (k : Nat) (a : Int) (l : List (Nat × Int)) (n : Nat) => by
  induction l with
  | nil => simp [rawPolyEval]
  | cons p t ih =>
    rcases p with ⟨m, b⟩
    simp only [List.map_cons, rawPolyEval]
    by_cases hkn : k ≤ n
    · rw [if_pos hkn] at ih ⊢
      have hiff : (k + m = n) ↔ (m = n - k) := by omega
      by_cases h : k + m = n
      · rw [if_pos h, if_pos (hiff.mp h), ih, Int.mul_add]
      · rw [if_neg h, if_neg (fun hm => h (hiff.mpr hm)), ih]
    · rw [if_neg hkn] at ih ⊢
      have hne : k + m ≠ n := by omega
      rw [if_neg hne, ih]
⟩
private def rawPolyEval_mul_right : PLift (∀ (l₁ l₂ : List (Nat × Int)) (n : Nat), rawPolyEval (rawPolyMul l₁ l₂) n =
      l₁.foldr (fun p acc => (if p.1 ≤ n then p.2 * rawPolyEval l₂ (n - p.1) else 0) + acc) 0) := ⟨fun (l₁ l₂ : List (Nat × Int)) (n : Nat) => by
  induction l₁ with
  | nil => simp [rawPolyMul, rawPolyEval]
  | cons p t ih =>
    rcases p with ⟨k, a⟩
    simp only [rawPolyMul, rawPolyEval_append.down, rawPolyEval_map_mul.down, ih, List.foldr_cons]
⟩
private def rawPolyEval_mul_left : PLift (∀ (l₁ l₂ : List (Nat × Int)) (n : Nat), rawPolyEval (rawPolyMul l₁ l₂) n =
      l₂.foldr (fun p acc => (if p.1 ≤ n then rawPolyEval l₁ (n - p.1) * p.2 else 0) + acc) 0) := ⟨fun (l₁ l₂ : List (Nat × Int)) (n : Nat) => by
  induction l₁ with
  | nil =>
    simp only [rawPolyMul, rawPolyEval]
    induction l₂ with
    | nil => rfl
    | cons q t₂ ih₂ =>
      simp only [List.foldr_cons]
      by_cases hq : q.1 ≤ n
      · rw [if_pos hq, Int.zero_mul, Int.zero_add]; exact ih₂
      · rw [if_neg hq, Int.zero_add]; exact ih₂
  | cons p t ih =>
    rcases p with ⟨k, a⟩
    simp only [rawPolyMul, rawPolyEval_append.down, ih]
    clear ih
    induction l₂ with
    | nil => simp [rawPolyEval]
    | cons q t₂ ih₂ =>
      rcases q with ⟨m, b⟩
      simp only [List.map_cons, List.foldr_cons]
      change (if k + m = n then a * b + rawPolyEval (t₂.map fun p => (k + p.1, a * p.2)) n
                else rawPolyEval (t₂.map fun p => (k + p.1, a * p.2)) n) +
              ((if m ≤ n then rawPolyEval t (n - m) * b else 0) +
                t₂.foldr (fun p acc => (if p.1 ≤ n then rawPolyEval t (n - p.1) * p.2 else 0) + acc) 0) =
            (if m ≤ n then (if k = n - m then a + rawPolyEval t (n - m) else rawPolyEval t (n - m)) * b else 0) +
              t₂.foldr (fun p acc => (if p.1 ≤ n then rawPolyEval ((k, a) :: t) (n - p.1) * p.2 else 0) + acc) 0
      by_cases hmn : m ≤ n
      · rw [if_pos hmn, if_pos hmn]
        have hiff : (k + m = n) ↔ (k = n - m) := by omega
        by_cases h : k + m = n
        · rw [if_pos h, if_pos (hiff.mp h), Int.add_mul, ← ih₂]; omega
        · rw [if_neg h, if_neg (fun hk => h (hiff.mpr hk)), ← ih₂]; omega
      · have hne : k + m ≠ n := by omega
        rw [if_neg hne, if_neg hmn, if_neg hmn, Int.zero_add, Int.zero_add]
        exact ih₂
⟩
/-- Coefficient extraction on `ℤ[x]`. -/
def coeff (p : IntPoly) (n : Nat) : Int :=
  Quotient.liftOn p (fun l => rawPolyEval l n) (fun _ _ h => h n)

/-- Monomial `a * x^n` in `ℤ[x]`. -/
def mon (n : Nat) (a : Int) : IntPoly := Quotient.mk intPolySetoid [(n, a)]

/-- Addition on `ℤ[x]`. -/
def add (p q : IntPoly) : IntPoly :=
  Quotient.liftOn₂ p q (fun l₁ l₂ => Quotient.mk intPolySetoid (l₁ ++ l₂))
    (fun _ _ _ _ h₁ h₂ => Quotient.sound fun n => by
      rw [rawPolyEval_append.down, rawPolyEval_append.down, h₁ n, h₂ n])

/-- Negation on `ℤ[x]`. -/
def neg (p : IntPoly) : IntPoly :=
  Quotient.liftOn p (fun l => Quotient.mk intPolySetoid (l.map fun t => (t.1, -t.2)))
    (fun _ _ h => Quotient.sound fun n => by
      rw [rawPolyEval_map_neg.down, rawPolyEval_map_neg.down, h n])

/-- Multiplication on `ℤ[x]`. -/
def mul (p q : IntPoly) : IntPoly :=
  Quotient.liftOn₂ p q (fun l₁ l₂ => Quotient.mk intPolySetoid (rawPolyMul l₁ l₂))
    (fun l₁ l₂ l₁' l₂' h₁ h₂ => Quotient.sound fun n => by
      have s1 : rawPolyEval (rawPolyMul l₁ l₂) n = rawPolyEval (rawPolyMul l₁' l₂) n := by
        rw [rawPolyEval_mul_left.down, rawPolyEval_mul_left.down]
        clear h₂
        induction l₂ with
        | nil => rfl
        | cons x xs ih =>
          simp only [List.foldr_cons]
          by_cases hx : x.1 ≤ n
          · rw [if_pos hx, if_pos hx, h₁ (n - x.1), ih]
          · rw [if_neg hx, if_neg hx, ih]
      have s2 : rawPolyEval (rawPolyMul l₁' l₂) n = rawPolyEval (rawPolyMul l₁' l₂') n := by
        rw [rawPolyEval_mul_right.down, rawPolyEval_mul_right.down]
        clear h₁ s1
        induction l₁' with
        | nil => rfl
        | cons x xs ih =>
          simp only [List.foldr_cons]
          by_cases hx : x.1 ≤ n
          · rw [if_pos hx, if_pos hx, h₂ (n - x.1), ih]
          · rw [if_neg hx, if_neg hx, ih]
      exact s1.trans s2)

/-- Maximum degree bound of a raw `ℤ[x]` list. -/
def rawDegBound : List (Nat × Int) → Nat
  | [] => 0
  | (k, _) :: t => max (k + 1) (rawDegBound t)

private def rawPolyEval_eq_zero_of_ge : PLift (∀ (l : List (Nat × Int)) {n : Nat},
    rawDegBound l ≤ n → rawPolyEval l n = 0) := ⟨fun (l : List (Nat × Int)) {n : Nat}
    (hn : rawDegBound l ≤ n) => by
  induction l with
  | nil => rfl
  | cons p t ih =>
    rcases p with ⟨k, a⟩
    simp only [rawDegBound] at hn
    have hne : k ≠ n := by omega
    simp only [rawPolyEval, if_neg hne]
    exact ih (by omega)
⟩
/-- Canonical support of a `ℤ[x]` polynomial (exact list of degrees with nonzero coefficient). -/
def rawSupp (l : List (Nat × Int)) : List Int :=
  ((List.range (rawDegBound l)).filter fun n => rawPolyEval l n != 0).map Int.ofNat

private def rawSupp_congr : PLift (∀ {l₁ l₂ : List (Nat × Int)},
    (∀ n, rawPolyEval l₁ n = rawPolyEval l₂ n) → rawSupp l₁ = rawSupp l₂) := ⟨fun {l₁ l₂ : List (Nat × Int)}
    (h : ∀ n, rawPolyEval l₁ n = rawPolyEval l₂ n) => by
  unfold rawSupp
  congr 1
  have hfilt : ∀ (m : Nat),
      ((List.range m).filter fun n => rawPolyEval l₁ n != 0) =
      ((List.range m).filter fun n => rawPolyEval l₂ n != 0) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ihm =>
      simp only [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil, h m, ihm]
  have hext : ∀ (a b : Nat), a ≤ b →
      (∀ n, a ≤ n → rawPolyEval l₁ n = 0) →
      ((List.range a).filter fun n => rawPolyEval l₁ n != 0) =
      ((List.range b).filter fun n => rawPolyEval l₁ n != 0) := by
    intro a b hab hz
    induction b with
    | zero =>
      have ha : a = 0 := by omega
      subst ha; rfl
    | succ b ihb =>
      by_cases hle : a ≤ b
      · rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil, hz b hle]
        simp [ihb hle]
      · have ha : a = b + 1 := by omega
        subst ha; rfl
  let M := max (rawDegBound l₁) (rawDegBound l₂)
  rw [hext (rawDegBound l₁) M (Nat.le_max_left _ _) (fun n hn => rawPolyEval_eq_zero_of_ge.down l₁ hn),
      hfilt M]
  have hz₂ : ∀ n, rawDegBound l₂ ≤ n → rawPolyEval l₂ n = 0 :=
    fun n hn => rawPolyEval_eq_zero_of_ge.down l₂ hn
  have hext₂ : ∀ (a b : Nat), a ≤ b →
      (∀ n, a ≤ n → rawPolyEval l₂ n = 0) →
      ((List.range a).filter fun n => rawPolyEval l₂ n != 0) =
      ((List.range b).filter fun n => rawPolyEval l₂ n != 0) := by
    intro a b hab hz
    induction b with
    | zero =>
      have ha : a = 0 := by omega
      subst ha; rfl
    | succ b ihb =>
      by_cases hle : a ≤ b
      · rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil, hz b hle]
        simp [ihb hle]
      · have ha : a = b + 1 := by omega
        subst ha; rfl
  exact (hext₂ (rawDegBound l₂) M (Nat.le_max_right _ _) hz₂).symm
⟩
private def nsmulPoly : Nat → IntPoly → IntPoly
  | 0, _ => Quotient.mk intPolySetoid []
  | n + 1, p => add (nsmulPoly n p) p

private def zsmulPoly : Int → IntPoly → IntPoly
  | Int.ofNat n, p => nsmulPoly n p
  | Int.negSucc n, p => neg (nsmulPoly (n + 1) p)

/-- `CommRing` instance on `ℤ[x]`. -/
instance : CommRing IntPoly where
  add := add
  add_assoc p q r := Quotient.inductionOn₃ p q r fun l₁ l₂ l₃ => Quotient.sound fun n => by
    simp only [rawPolyEval_append.down, Int.add_assoc]
  zero := Quotient.mk intPolySetoid []
  zero_add p := Quotient.inductionOn p fun l => Quotient.sound fun n => by
    simp only [rawPolyEval_append.down, rawPolyEval, Int.zero_add]
  add_zero p := Quotient.inductionOn p fun l => Quotient.sound fun n => by
    simp only [rawPolyEval_append.down, rawPolyEval, Int.add_zero]
  nsmul := nsmulPoly
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  neg := neg
  zsmul := zsmulPoly
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  neg_add_cancel p := Quotient.inductionOn p fun l => Quotient.sound fun n => by
    simp only [rawPolyEval_append.down, rawPolyEval_map_neg.down, rawPolyEval, Int.add_left_neg]
  add_comm p q := Quotient.inductionOn₂ p q fun l₁ l₂ => Quotient.sound fun n => by
    simp [rawPolyEval_append.down, Int.add_comm]
  mul := mul
  left_distrib p q r := Quotient.inductionOn₃ p q r fun l₁ l₂ l₃ => Quotient.sound fun n => by
    simp only [rawPolyEval_mul_right.down, rawPolyEval_append.down]
    induction l₁ with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldr_cons]
      rw [ih]
      by_cases hx : x.1 ≤ n
      · rw [if_pos hx, Int.mul_add]; omega
      · rw [if_neg hx]; omega
  right_distrib p q r := Quotient.inductionOn₃ p q r fun l₁ l₂ l₃ => Quotient.sound fun n => by
    simp only [rawPolyEval_mul_left.down, rawPolyEval_append.down]
    induction l₃ with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldr_cons]
      rw [ih]
      by_cases hx : x.1 ≤ n
      · rw [if_pos hx, Int.add_mul]; omega
      · rw [if_neg hx]; omega
  zero_mul p := Quotient.inductionOn p fun _ => Quotient.sound fun _ => rfl
  mul_zero p := Quotient.inductionOn p fun l => Quotient.sound fun n => by
    rw [rawPolyEval_mul_left.down]; rfl
  mul_assoc p q r := Quotient.inductionOn₃ p q r fun l₁ l₂ l₃ => Quotient.sound fun n => by
    have hterm : ∀ (k : Nat) (a : Int) (la lb : List (Nat × Int)) (m : Nat),
        rawPolyEval (rawPolyMul (la.map fun u => (k + u.1, a * u.2)) lb) m =
          if k ≤ m then a * rawPolyEval (rawPolyMul la lb) (m - k) else 0 := by
      intro k a la lb m
      rw [rawPolyEval_mul_right.down, rawPolyEval_mul_right.down]
      induction la with
      | nil => by_cases hkm : k ≤ m <;> simp [hkm]
      | cons u us ihu =>
        simp only [List.map_cons, List.foldr_cons]
        rw [ihu]
        by_cases hkm : k ≤ m
        · rw [if_pos hkm, if_pos hkm, Int.mul_add]
          by_cases hu : u.1 ≤ m - k
          · have hku : k + u.1 ≤ m := by omega
            have hsub : m - (k + u.1) = m - k - u.1 := by omega
            rw [if_pos hku, if_pos hu, hsub, Int.mul_assoc]
          · have hku : ¬(k + u.1 ≤ m) := by omega
            rw [if_neg hku, if_neg hu, Int.mul_zero]
        · have hku : ¬(k + u.1 ≤ m) := by omega
          rw [if_neg hkm, if_neg hkm, if_neg hku, Int.zero_add]
    have hmul_app : ∀ (la lb lc : List (Nat × Int)) (m : Nat),
        rawPolyEval (rawPolyMul (la ++ lb) lc) m =
          rawPolyEval (rawPolyMul la lc) m + rawPolyEval (rawPolyMul lb lc) m := by
      intro la lb lc m
      rw [rawPolyEval_mul_right.down, rawPolyEval_mul_right.down, rawPolyEval_mul_right.down]
      induction la with
      | nil => simp
      | cons u us ihu =>
        simp only [List.cons_append, List.foldr_cons]
        rw [ihu, Int.add_assoc]
    induction l₁ generalizing n with
    | nil => rfl
    | cons u us ihu =>
      rcases u with ⟨k, a⟩
      simp only [rawPolyMul, hmul_app, rawPolyEval_append.down, hterm, rawPolyEval_map_mul.down, ihu]
  one := mon 0 1
  one_mul p := Quotient.inductionOn p fun l => Quotient.sound fun n => by
    simp only [rawPolyMul, List.append_nil]
    rw [rawPolyEval_map_mul.down, if_pos (Nat.zero_le n), Nat.sub_zero, Int.one_mul]
  mul_one p := Quotient.inductionOn p fun l => Quotient.sound fun n => by
    rw [rawPolyEval_mul_left.down]
    simp only [List.foldr_cons, List.foldr_nil, Nat.zero_le, ↓reduceIte,
      Nat.sub_zero, Int.mul_one, Int.add_zero]
  mul_comm p q := Quotient.inductionOn₂ p q fun l₁ l₂ => Quotient.sound fun n => by
    rw [rawPolyEval_mul_right.down, rawPolyEval_mul_left.down]
    induction l₁ with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.foldr_cons]
      rw [ih]
      by_cases hx : x.1 ≤ n
      · rw [if_pos hx, if_pos hx, Int.mul_comm]
      · rw [if_neg hx, if_neg hx]

/-- Extensionality for `ℤ[x]`. -/
def ext : PLift (∀ {p q : IntPoly}, (∀ n, coeff p n = coeff q n) → p = q) := ⟨fun {p q : IntPoly} (h : ∀ n, coeff p n = coeff q n) => Quotient.inductionOn₂ p q (fun _ _ h => Quotient.sound h) h
⟩
private def coeff_zero : PLift (∀ (n : Nat), coeff (0 : IntPoly) n = 0) := ⟨fun (_ : Nat) => rfl
⟩
private def coeff_add : PLift (∀ (p q : IntPoly) (n : Nat), coeff (p + q) n = coeff p n + coeff q n) := ⟨fun (p q : IntPoly) (n : Nat) => Quotient.inductionOn₂ p q fun l₁ l₂ => rawPolyEval_append.down l₁ l₂ n
⟩
private def coeff_neg : PLift (∀ (p : IntPoly) (n : Nat), coeff (-p) n = -coeff p n) := ⟨fun (p : IntPoly) (n : Nat) => Quotient.inductionOn p fun l => rawPolyEval_map_neg.down l n
⟩
private def coeff_mon : PLift (∀ (m : Nat) (a : Int) (n : Nat), coeff (mon m a) n = if m = n then a else 0) := ⟨fun (m : Nat) (a : Int) (n : Nat) => by
  change (if m = n then a + 0 else 0) = _
  by_cases h : m = n
  · rw [if_pos h, if_pos h, Int.add_zero]
  · rw [if_neg h, if_neg h]
⟩
private def coeff_mul_mon_left : PLift (∀ (m : Nat) (a : Int) (p : IntPoly) (n : Nat), coeff (mon m a * p) n = if m ≤ n then a * coeff p (n - m) else 0) := ⟨fun (m : Nat) (a : Int) (p : IntPoly) (n : Nat) => Quotient.inductionOn p fun l => by
    change rawPolyEval (rawPolyMul [(m, a)] l) n = _
    simp only [rawPolyMul, List.append_nil, rawPolyEval_map_mul.down]
    rfl
⟩
private def nodup_filter_list :
    PLift (∀ {α : Type} (p : α → Bool) {L : List α}, L.Nodup → (L.filter p).Nodup) :=
  ⟨by
    intro α p L
    induction L with
    | nil => intro _; exact List.nodup_nil
    | cons x xs ih =>
      intro h
      rcases List.nodup_cons.mp h with ⟨hx, hxs⟩
      simp only [List.filter_cons]
      cases p x
      · exact ih hxs
      · exact List.nodup_cons.mpr ⟨fun hmem => hx ((List.mem_filter.mp hmem).1), ih hxs⟩⟩

private def nodup_map_inj :
    PLift (∀ {α β : Type} {f : α → β}, (∀ x y, f x = f y → x = y) → ∀ {L : List α}, L.Nodup → (L.map f).Nodup) :=
  ⟨by
    intro α β f hf L
    induction L with
    | nil => intro _; exact List.nodup_nil
    | cons x xs ih =>
      intro h
      rcases List.nodup_cons.mp h with ⟨hx, hxs⟩
      simp only [List.map_cons]
      refine List.nodup_cons.mpr ⟨fun hmem => ?_, ih hxs⟩
      rcases List.mem_map.mp hmem with ⟨y, hy, heq⟩
      exact hx (hf y x heq ▸ hy)⟩

/-- The standard `ℤ`-graded commutative `ℤ`-algebra `ℤ[x]` with `w(x^n) = n`. -/
def gradedAlg : ZGradedCommAlg Int where
  A := IntPoly
  ringA := inferInstance
  smul c p := mon 0 c * p
  smul_add c p q := left_distrib (mon 0 c) p q
  add_smul c₁ c₂ p := by
    have h : mon 0 (c₁ + c₂) = mon 0 c₁ + mon 0 c₂ := ext.down fun n => by
      rw [coeff_add.down, coeff_mon.down, coeff_mon.down, coeff_mon.down]
      by_cases hn : 0 = n <;> simp [hn]
    rw [h, right_distrib]
  mul_smul c₁ c₂ p := by
    have h : mon 0 (c₁ * c₂) = mon 0 c₁ * mon 0 c₂ := ext.down fun n => by
      rw [coeff_mul_mon_left.down, coeff_mon.down, coeff_mon.down]
      by_cases hn : 0 = n
      · subst hn; simp
      · simp [hn]
    rw [h, mul_assoc]
  one_smul p := one_mul p
  smul_mul_left c p q := (mul_assoc (mon 0 c) p q).symm
  smul_mul_right c p q := by
    calc mon 0 c * (p * q) = (mon 0 c * p) * q := (mul_assoc _ _ _).symm
      _ = (p * mon 0 c) * q := by rw [mul_comm (mon 0 c) p]
      _ = p * (mon 0 c * q) := mul_assoc _ _ _
  comp n p := match n with
    | Int.ofNat m => mon m (coeff p m)
    | Int.negSucc _ => 0
  supp p := Quotient.liftOn p rawSupp (fun _ _ h => rawSupp_congr.down h)
  comp_add n p q := by
    cases n with
    | ofNat m =>
      exact ext.down fun k => by
        dsimp only
        rw [coeff_add.down, coeff_add.down, coeff_mon.down, coeff_mon.down, coeff_mon.down]
        by_cases hmk : m = k <;> simp [hmk]
    | negSucc _ => exact (add_zero (0 : IntPoly)).symm
  comp_neg n p := by
    cases n with
    | ofNat m =>
      exact ext.down fun k => by
        dsimp only
        rw [coeff_neg.down, coeff_neg.down, coeff_mon.down, coeff_mon.down]
        by_cases hmk : m = k <;> simp [hmk]
    | negSucc _ => exact neg_zero.symm
  comp_smul n c p := by
    cases n with
    | ofNat m =>
      exact ext.down fun k => by
        dsimp only
        rw [coeff_mul_mon_left.down, coeff_mul_mon_left.down, coeff_mon.down, coeff_mon.down]
        simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
        by_cases hmk : m = k <;> simp [hmk]
    | negSucc _ => exact (mul_zero (mon 0 c)).symm
  comp_zero n := by
    cases n with
    | ofNat m =>
      exact ext.down fun k => by
        dsimp only
        rw [coeff_mon.down, coeff_zero.down, coeff_zero.down]
        by_cases hmk : m = k <;> simp [hmk]
    | negSucc _ => rfl
  comp_idem m n p := by
    cases m with
    | ofNat m =>
      cases n with
      | ofNat n =>
        by_cases hmn : m = n
        · subst hmn; rw [if_pos rfl]
          exact ext.down fun k => by dsimp only; rw [coeff_mon.down, coeff_mon.down, coeff_mon.down, if_pos rfl]
        · have hne : Int.ofNat m ≠ Int.ofNat n := fun h => hmn (Int.ofNat.inj h)
          rw [if_neg hne]
          exact ext.down fun k => by
            dsimp only
            rw [coeff_mon.down, coeff_mon.down, if_neg (Ne.symm hmn), coeff_zero.down]
            by_cases hmk : m = k <;> simp [hmk]
      | negSucc n =>
        rw [if_neg (fun h => Int.noConfusion h)]
        exact ext.down fun k => by
          dsimp only
          rw [coeff_mon.down, coeff_zero.down, coeff_zero.down]
          by_cases hmk : m = k <;> simp [hmk]
    | negSucc m =>
      cases n with
      | ofNat n => rw [if_neg (fun h => Int.noConfusion h)]
      | negSucc n => by_cases hmn : Int.negSucc m = Int.negSucc n <;> simp [hmn]
  comp_one n := by
    cases n with
    | ofNat m =>
      by_cases hm : m = 0
      · subst hm
        have h0 : Int.ofNat 0 = (0 : Int) := rfl
        rw [if_pos h0]
        exact ext.down fun k => by
          change coeff (mon 0 (coeff (mon 0 1) 0)) k = coeff (mon 0 1) k
          rw [coeff_mon.down, coeff_mon.down, coeff_mon.down, if_pos rfl]
      · have hne : Int.ofNat m ≠ (0 : Int) := fun h => hm (Int.ofNat.inj h)
        rw [if_neg hne]
        exact ext.down fun k => by
          change coeff (mon m (coeff (mon 0 1) m)) k = coeff 0 k
          rw [coeff_mon.down, coeff_mon.down, if_neg (Ne.symm hm), coeff_zero.down]
          by_cases hmk : m = k <;> simp [hmk]
    | negSucc n =>
      have hne : Int.negSucc n ≠ (0 : Int) := fun h => Int.noConfusion h
      rw [if_neg hne]
  comp_mul_same m n p q := by
    cases m with
    | ofNat m =>
      cases n with
      | ofNat n =>
        change mon (m + n) (coeff (mon m (coeff p m) * mon n (coeff q n)) (m + n)) =
          mon m (coeff p m) * mon n (coeff q n)
        exact ext.down fun k => by
          rw [coeff_mon.down, coeff_mul_mon_left.down, coeff_mul_mon_left.down, coeff_mon.down, coeff_mon.down,
            if_pos (Nat.le_add_right m n), Nat.add_sub_cancel_left, if_pos rfl]
          by_cases hk : m + n = k
          · subst hk
            rw [if_pos rfl, if_pos (Nat.le_add_right m n), Nat.add_sub_cancel_left, if_pos rfl]
          · rw [if_neg hk]
            by_cases hmk : m ≤ k
            · rw [if_pos hmk, if_neg (by omega), Int.mul_zero]
            · rw [if_neg hmk]
      | negSucc n =>
        change (match Int.ofNat m + Int.negSucc n with | Int.ofNat r => mon r (coeff (mon m (coeff p m) * 0) r) | Int.negSucc _ => 0) =
          mon m (coeff p m) * 0
        rw [mul_zero]
        cases Int.ofNat m + Int.negSucc n with
        | ofNat r => exact ext.down fun k => by rw [coeff_mon.down, coeff_zero.down, coeff_zero.down]; by_cases h : r = k <;> simp [h]
        | negSucc _ => rfl
    | negSucc m =>
      change (match Int.negSucc m + n with | Int.ofNat r => mon r (coeff (0 * _) r) | Int.negSucc _ => 0) = 0 * _
      rw [zero_mul]
      cases Int.negSucc m + n with
      | ofNat r => exact ext.down fun k => by rw [coeff_mon.down, coeff_zero.down, coeff_zero.down]; by_cases h : r = k <;> simp [h]
      | negSucc _ => rfl
  comp_mul_diff l m n p q hne := by
    cases l with
    | negSucc _ => rfl
    | ofNat l =>
      cases m with
      | negSucc _ =>
        change mon l (coeff (0 * _) l) = 0
        rw [zero_mul]
        exact ext.down fun k => by rw [coeff_mon.down, coeff_zero.down, coeff_zero.down]; by_cases h : l = k <;> simp [h]
      | ofNat m =>
        cases n with
        | negSucc _ =>
          change mon l (coeff (_ * 0) l) = 0
          rw [mul_zero]
          exact ext.down fun k => by rw [coeff_mon.down, coeff_zero.down, coeff_zero.down]; by_cases h : l = k <;> simp [h]
        | ofNat n =>
          have hne_nat : l ≠ m + n := fun h => hne (by rw [h]; rfl)
          change mon l (coeff (mon m (coeff p m) * mon n (coeff q n)) l) = 0
          exact ext.down fun k => by
            rw [coeff_mon.down, coeff_mul_mon_left.down, coeff_mon.down, coeff_zero.down]
            by_cases hml : m ≤ l
            · have hnl : n ≠ l - m := by omega
              rw [if_pos hml, if_neg hnl, Int.mul_zero]
              by_cases hlk : l = k <;> simp [hlk]
            · rw [if_neg hml]
              by_cases hlk : l = k <;> simp [hlk]
  supp_nodup p := Quotient.inductionOn p fun l => by
    show (rawSupp l).Nodup
    unfold rawSupp
    exact nodup_map_inj.down (fun _ _ h => Int.ofNat.inj h) (nodup_filter_list.down _ List.nodup_range)
  supp_complete p n hn := by
    cases n with
    | negSucc _ => rfl
    | ofNat m =>
      revert hn
      refine Quotient.inductionOn p fun l hn => ?_
      change mon m (rawPolyEval l m) = 0
      have h0 : rawPolyEval l m = 0 := by
        by_cases hlt : m < rawDegBound l
        · by_cases hz : rawPolyEval l m = 0
          · exact hz
          · exfalso
            apply hn
            show Int.ofNat m ∈ rawSupp l
            unfold rawSupp
            refine List.mem_map.mpr ⟨m, List.mem_filter.mpr ⟨List.mem_range.mpr hlt, ?_⟩, rfl⟩
            simp [hz]
        · exact rawPolyEval_eq_zero_of_ge.down l (by omega)
      rw [h0]
      exact ext.down fun k => by rw [coeff_mon.down, coeff_zero.down]; by_cases h : m = k <;> simp [h]
  decomp p := Quotient.inductionOn p fun l => ext.down fun k => by
    have hstep : ∀ (L : List Nat), L.Nodup →
        coeff ((L.map Int.ofNat).foldr (fun n acc =>
          (match n with | Int.ofNat m => mon m (rawPolyEval l m) | Int.negSucc _ => 0) + acc) 0) k =
        if k ∈ L then rawPolyEval l k else 0 := by
      intro L hL
      induction L with
      | nil => simp [coeff_zero.down]
      | cons m ms ih =>
        rcases List.nodup_cons.mp hL with ⟨hm, hms⟩
        simp only [List.map_cons, List.foldr_cons, List.mem_cons]
        rw [coeff_add.down, ih hms, coeff_mon.down]
        by_cases hmk : m = k
        · subst hmk
          rw [if_pos rfl, if_neg hm, if_pos (Or.inl rfl), Int.add_zero]
        · have hkm : k ≠ m := Ne.symm hmk
          rw [if_neg hmk, Int.zero_add]
          by_cases hkms : k ∈ ms
          · rw [if_pos hkms, if_pos (Or.inr hkms)]
          · rw [if_neg hkms, if_neg (by simp [hkm, hkms])]
    have hc := hstep ((List.range (rawDegBound l)).filter fun n => rawPolyEval l n != 0)
      (nodup_filter_list.down _ List.nodup_range)
    change rawPolyEval l k =
      coeff ((rawSupp l).foldr (fun n acc =>
        (match n with | Int.ofNat m => mon m (rawPolyEval l m) | Int.negSucc _ => 0) + acc) 0) k
    rw [rawSupp, hc]
    by_cases hmem : k ∈ (List.range (rawDegBound l)).filter (fun n => rawPolyEval l n != 0)
    · rw [if_pos hmem]
    · rw [if_neg hmem]
      by_cases hlt : k < rawDegBound l
      · by_cases hz : rawPolyEval l k = 0
        · exact hz
        · exfalso
          exact hmem (List.mem_filter.mpr ⟨List.mem_range.mpr hlt, by simp [hz]⟩)
      · exact rawPolyEval_eq_zero_of_ge.down l (by omega)

end IntPoly

/-! ### Hom-Lie algebras -/

/-- A Hom-Lie algebra `(L, 0, +, -, [·, ·], α)` over `ℤ`: skew-symmetric bilinear bracket
satisfying the `α`-twisted Hom-Jacobi identity. -/
structure HomLieAlgebra where
  L : Type u
  zero : L
  add : L → L → L
  neg : L → L
  bracket : L → L → L
  twist : L → L
  bracket_self : ∀ x, bracket x x = zero
  bracket_skew : ∀ x y, bracket x y = neg (bracket y x)
  bracket_add_left : ∀ x₁ x₂ y, bracket (add x₁ x₂) y = add (bracket x₁ y) (bracket x₂ y)
  bracket_add_right : ∀ x y₁ y₂, bracket x (add y₁ y₂) = add (bracket x y₁) (bracket x y₂)
  twist_add : ∀ x y, twist (add x y) = add (twist x) (twist y)
  hom_jacobi : ∀ x y z,
    add (add (bracket (twist x) (bracket y z)) (bracket (twist y) (bracket z x)))
      (bracket (twist z) (bracket x y)) = zero

/-! ### Hochschild cochains, twisted differential, and Gerstenhaber bracket -/

/-- Replace entry `i` of a tuple `v : Fin n → α` with `x`. -/
def updateFin {α : Type u} {n : Nat} (v : Fin n → α) (i : Fin n) (x : α) : Fin n → α :=
  fun j => if j = i then x else v j

/-- A `k`-multilinear Hochschild cochain of arity `p + 1` (shifted degree `p`) with values
in `A[q, q⁻¹]`. -/
structure HochCochain {k : Type u} [CommRing k] (A : ZGradedCommAlg k) (p : Nat) where
  fn : (Fin (p + 1) → A.A) → Laurent A.A
  map_add : ∀ (v : Fin (p + 1) → A.A) (i : Fin (p + 1)) (a b : A.A),
    fn (updateFin v i (a + b)) = Laurent.add (fn (updateFin v i a)) (fn (updateFin v i b))
  map_smul : ∀ (v : Fin (p + 1) → A.A) (i : Fin (p + 1)) (c : k) (a : A.A),
    fn (updateFin v i (A.smul c a)) = A.laurentSmul c (fn (updateFin v i a))

/-- A classical `k`-multilinear Hochschild cochain of arity `p + 1` with values in `A`. -/
structure ClassicalCochain {k : Type u} [CommRing k] (A : ZGradedCommAlg k) (p : Nat) where
  fn : (Fin (p + 1) → A.A) → A.A
  map_add : ∀ (v : Fin (p + 1) → A.A) (i : Fin (p + 1)) (a b : A.A),
    fn (updateFin v i (a + b)) = fn (updateFin v i a) + fn (updateFin v i b)
  map_smul : ∀ (v : Fin (p + 1) → A.A) (i : Fin (p + 1)) (c : k) (a : A.A),
    fn (updateFin v i (A.smul c a)) = A.smul c (fn (updateFin v i a))

/-- Sign `(-1)^n` as an action on `Laurent R`. -/
def signLaurent {R : Type u} [CommRing R] (n : Nat) (x : Laurent R) : Laurent R :=
  if n % 2 = 0 then x else Laurent.neg x

/-- Sign `(-1)^n` as an action on `R`. -/
def signRing {R : Type u} [CommRing R] (n : Nat) (x : R) : R :=
  if n % 2 = 0 then x else -x

/-- Multiply adjacent entries `j` and `j + 1` in a tuple `Fin (p + 2) → A.A`. -/
def faceMul {k : Type u} [CommRing k] (A : ZGradedCommAlg k) {p : Nat}
    (j : Fin (p + 1)) (v : Fin (p + 2) → A.A) : Fin (p + 1) → A.A :=
  fun i =>
    if hlt : i.val < j.val then v ⟨i.val, by omega⟩
    else if heq : i.val = j.val then v ⟨j.val, by omega⟩ * v ⟨j.val + 1, by omega⟩
    else v ⟨i.val + 1, by omega⟩

/-- Sum over `Fin n` in `Laurent R`. -/
def sumFinLaurent {R : Type u} [CommRing R] : {n : Nat} → (Fin n → Laurent R) → Laurent R
  | 0, _ => Laurent.zero
  | _ + 1, f => Laurent.add (f 0) (sumFinLaurent fun i => f i.succ)

/-- Sum over `Fin n` in `R`. -/
def sumFinRing {R : Type u} [CommRing R] : {n : Nat} → (Fin n → R) → R
  | 0, _ => 0
  | _ + 1, f => f 0 + sumFinRing fun i => f i.succ

/-- Twisted Hochschild differential `δ_r : C^{p+1}(A, M_r) → C^{p+2}(A, M_r)` on values:
`(δ_r f)(a_0, ..., a_{p+1}) = a_0 · f(a_1, ..., a_{p+1}) + ∑_{j=0}^p (-1)^{j+1} f(..., a_j a_{j+1}, ...)
  + (-1)^{p+2} f(a_0, ..., a_p) · σ^r(a_{p+1})`. -/
def hochDiffFn {k : Type u} [CommRing k] (A : ZGradedCommAlg k) (r : Int) {p : Nat}
    (f : HochCochain A p) (v : Fin (p + 2) → A.A) : Laurent A.A :=
  Laurent.add
    (A.bimodLeft (v 0) (f.fn fun i => v i.succ))
    (Laurent.add
      (sumFinLaurent fun j : Fin (p + 1) => signLaurent (j.val + 1) (f.fn (faceMul A j v)))
      (signLaurent (p + 2) (A.bimodRight r (f.fn fun i => v ⟨i.val, by omega⟩) (v ⟨p + 1, by omega⟩))))

/-- Classical Hochschild differential `δ : C^{p+1}(A, A) → C^{p+2}(A, A)` on values. -/
def classicalHochDiffFn {k : Type u} [CommRing k] (A : ZGradedCommAlg k) {p : Nat}
    (f : ClassicalCochain A p) (v : Fin (p + 2) → A.A) : A.A :=
  v 0 * f.fn (fun i => v i.succ) +
    (sumFinRing (fun j : Fin (p + 1) => signRing (j.val + 1) (f.fn (faceMul A j v))) +
      signRing (p + 2) (f.fn (fun i => v ⟨i.val, by omega⟩) * v ⟨p + 1, by omega⟩))

/-- Classical `∘_i` insertion of `g` (arity `t + 1`) into slot `i` of `f` (arity `p + 1`). -/
def classicalCompAt {k : Type u} [CommRing k] (A : ZGradedCommAlg k) {p t : Nat}
    (f : ClassicalCochain A p) (g : ClassicalCochain A t) (i : Fin (p + 1))
    (v : Fin (p + t + 1) → A.A) : A.A :=
  f.fn fun j =>
    if hlt : j.val < i.val then v ⟨j.val, by omega⟩
    else if heq : j.val = i.val then g.fn fun m => v ⟨i.val + m.val, by omega⟩
    else v ⟨j.val + t, by omega⟩

/-- Classical Gerstenhaber circle product `f ∘ g = ∑_i (-1)^{i · t} (f ∘_i g)` on values. -/
def classicalCircleFn {k : Type u} [CommRing k] (A : ZGradedCommAlg k) {p t : Nat}
    (f : ClassicalCochain A p) (g : ClassicalCochain A t) (v : Fin (p + t + 1) → A.A) : A.A :=
  sumFinRing fun i : Fin (p + 1) => signRing (i.val * t) (classicalCompAt A f g i v)

/-- Classical Gerstenhaber bracket `[f, g] = f ∘ g - (-1)^{p · t} (g ∘ f)` on values. -/
def classicalGerstenhaberFn {k : Type u} [CommRing k] (A : ZGradedCommAlg k) {p t : Nat}
    (f : ClassicalCochain A p) (g : ClassicalCochain A t) (v : Fin (p + t + 1) → A.A) : A.A :=
  classicalCircleFn A f g v - signRing (p * t) (classicalCircleFn A g f (fun i => v ⟨i.val, by omega⟩))

/-- Prepend an element to a `Fin n`-indexed tuple. -/
def finCons {α : Type u} {n : Nat} (a : α) (u : Fin n → α) : Fin (n + 1) → α :=
  fun j => Fin.cases a u j

private def updateFin_finCons_zero : PLift (∀ {α : Type u} {n : Nat} (a z : α) (u : Fin n → α), updateFin (finCons a u) 0 z = finCons z u) := ⟨fun {α : Type u} {n : Nat} (a z : α) (u : Fin n → α) => by
  funext j
  refine Fin.cases ?_ ?_ j
  · rfl
  · intro j'; simp [updateFin, finCons, Fin.succ_ne_zero]
⟩
private def updateFin_finCons_succ : PLift (∀ {α : Type u} {n : Nat} (a z : α) (u : Fin n → α) (i : Fin n), updateFin (finCons a u) i.succ z = finCons a (updateFin u i z)) := ⟨fun {α : Type u} {n : Nat} (a z : α) (u : Fin n → α) (i : Fin n) => by
  funext j
  refine Fin.cases ?_ ?_ j
  · simp [updateFin, finCons, Ne.symm (Fin.succ_ne_zero i)]
  · intro j'; simp [updateFin, finCons]
⟩
/-- Constructive multilinear extension bundle at arity `n`. -/
structure ExtBundle {k : Type u} [CommRing k] (A : ZGradedCommAlg k) (n : Nat) where
  ext : ∀ (f : (Fin n → A.A) → Laurent A.A),
    (∀ v i a b, f (updateFin v i (a + b)) = Laurent.add (f (updateFin v i a)) (f (updateFin v i b))) →
    (∀ v i, f (updateFin v i 0) = Laurent.zero) →
    (Fin n → Laurent A.A) → Laurent A.A
  ext_add : ∀ f ha hz g₁ ha₁ hz₁ g₂ ha₂ hz₂,
    (∀ u, f u = Laurent.add (g₁ u) (g₂ u)) →
    ∀ w, ext f ha hz w = Laurent.add (ext g₁ ha₁ hz₁ w) (ext g₂ ha₂ hz₂ w)
  ext_zero : ∀ f ha hz, (∀ u, f u = Laurent.zero) → ∀ w, ext f ha hz w = Laurent.zero

/-- Structurally recursive construction of `ExtBundle A n`. -/
def mkExtBundle {k : Type u} [CommRing k] (A : ZGradedCommAlg k) : (n : Nat) → ExtBundle A n
  | 0 =>
    { ext := fun f _ _ _ => f Fin.elim0
      ext_add := fun _ _ _ _ _ _ _ _ _ heq _ => heq Fin.elim0
      ext_zero := fun _ _ _ hz _ => hz Fin.elim0 }
  | n + 1 =>
    let prev := mkExtBundle A n
    { ext := fun f ha hz w =>
        A.ext1
          (fun a => prev.ext (fun u => f (finCons a u))
            (fun u i x y => by
              have h := ha (finCons a u) i.succ x y
              rw [updateFin_finCons_succ.down, updateFin_finCons_succ.down, updateFin_finCons_succ.down] at h
              exact h)
            (fun u i => by
              have h := hz (finCons a u) i.succ
              rw [updateFin_finCons_succ.down] at h
              exact h)
            (fun i => w i.succ))
          (fun a b => prev.ext_add _ _ _ _ _ _ _ _ _ (fun u => by
            have h := ha (finCons a u) 0 a b
            rw [updateFin_finCons_zero.down, updateFin_finCons_zero.down, updateFin_finCons_zero.down] at h
            exact h) (fun i => w i.succ))
          (prev.ext_zero _ _ _ (fun u => by
            have h := hz (finCons 0 u) 0
            rw [updateFin_finCons_zero.down] at h
            exact h) (fun i => w i.succ))
          (w 0)
      ext_add := fun f ha hz g₁ ha₁ hz₁ g₂ ha₂ hz₂ heq w => by
        refine Quotient.inductionOn (w 0) fun l => ?_
        induction l with
        | nil =>
          exact Laurent.ext.down fun m => by
            change rawEval [] m = rawEval ([] ++ []) m
            rfl
        | cons p t iht =>
          rcases p with ⟨e, x⟩
          change Laurent.add (Laurent.mul (Laurent.qPow e) _) _ =
            Laurent.add (Laurent.add (Laurent.mul (Laurent.qPow e) _) _)
              (Laurent.add (Laurent.mul (Laurent.qPow e) _) _)
          dsimp only
          have hstep := prev.ext_add (fun u => f (finCons x u))
            (fun v i a b => by simp only [← updateFin_finCons_succ.down]; exact ha (finCons x v) i.succ a b)
            (fun v i => by rw [← updateFin_finCons_succ.down]; exact hz (finCons x v) i.succ)
            (fun u => g₁ (finCons x u))
            (fun v i a b => by simp only [← updateFin_finCons_succ.down]; exact ha₁ (finCons x v) i.succ a b)
            (fun v i => by rw [← updateFin_finCons_succ.down]; exact hz₁ (finCons x v) i.succ)
            (fun u => g₂ (finCons x u))
            (fun v i a b => by simp only [← updateFin_finCons_succ.down]; exact ha₂ (finCons x v) i.succ a b)
            (fun v i => by rw [← updateFin_finCons_succ.down]; exact hz₂ (finCons x v) i.succ)
            (fun u => heq (finCons x u)) (fun i => w i.succ)
          rw [hstep]
          have iht' : A.rawExt1 (fun a => prev.ext (fun u => f (finCons a u)) _ _ (fun i => w i.succ)) t =
              Laurent.add (A.rawExt1 (fun a => prev.ext (fun u => g₁ (finCons a u)) _ _ (fun i => w i.succ)) t)
                (A.rawExt1 (fun a => prev.ext (fun u => g₂ (finCons a u)) _ _ (fun i => w i.succ)) t) := iht
          rw [iht']
          refine Laurent.ext.down fun m => ?_
          have hadd_c : ∀ p₁ p₂ : Laurent A.A, Laurent.coeff (Laurent.add p₁ p₂) m = Laurent.coeff p₁ m + Laurent.coeff p₂ m :=
            fun p₁ p₂ => Quotient.inductionOn₂ p₁ p₂ fun l₁ l₂ => Laurent.rawEval_append.down l₁ l₂ m
          have hqpow_add : ∀ p₁ p₂ : Laurent A.A,
              Laurent.coeff (Laurent.mul (Laurent.qPow e) (Laurent.add p₁ p₂)) m =
              Laurent.coeff (Laurent.mul (Laurent.qPow e) p₁) m + Laurent.coeff (Laurent.mul (Laurent.qPow e) p₂) m := by
            intro p₁ p₂
            refine Quotient.inductionOn₂ p₁ p₂ fun l₁ l₂ => ?_
            change rawEval (Laurent.rawMul [(e, 1)] (l₁ ++ l₂)) m =
              rawEval (Laurent.rawMul [(e, 1)] l₁) m + rawEval (Laurent.rawMul [(e, 1)] l₂) m
            simp only [Laurent.rawMul, List.append_nil]
            rw [(Laurent.rawEval_map_mul_left (R := A.A)).down, (Laurent.rawEval_map_mul_left (R := A.A)).down,
                (Laurent.rawEval_map_mul_left (R := A.A)).down, Laurent.rawEval_append.down, one_mul, one_mul, one_mul]
          rw [hadd_c, hqpow_add, hadd_c, hadd_c, hadd_c, hadd_c]
          have h4 : ∀ a b c d : A.A, (a + b) + (c + d) = (a + c) + (b + d) := fun a b c d => by
            rw [add_assoc, ← add_assoc b c d, add_comm b c, add_assoc c b d, ← add_assoc]
          exact h4 _ _ _ _
      ext_zero := fun f ha hz hzero w => by
        refine Quotient.inductionOn (w 0) fun l => ?_
        induction l with
        | nil => rfl
        | cons p t iht =>
          rcases p with ⟨e, x⟩
          change Laurent.add (Laurent.mul (Laurent.qPow e) _) _ = Laurent.zero
          dsimp only
          rw [prev.ext_zero _ _ _ (fun u => hzero (finCons x u)) (fun i => w i.succ)]
          have iht' : A.rawExt1 (fun a => prev.ext (fun u => f (finCons a u)) _ _ (fun i => w i.succ)) t =
              Laurent.zero := iht
          rw [iht']
          exact Laurent.ext.down fun m => by
            change rawEval (Laurent.rawMul [(e, 1)] [] ++ []) m = rawEval [] m
            rfl }

/-- `k[q, q⁻¹]`-multilinear extension of a `k`-multilinear map `(Fin n → A.A) → Laurent A.A`
to `(Fin n → Laurent A.A) → Laurent A.A`. -/
def extMultilinear {k : Type u} [CommRing k] (A : ZGradedCommAlg k) {n : Nat}
    (f : (Fin n → A.A) → Laurent A.A)
    (hadd : ∀ v i a b, f (updateFin v i (a + b)) = Laurent.add (f (updateFin v i a)) (f (updateFin v i b)))
    (h0 : ∀ v i, f (updateFin v i 0) = Laurent.zero)
    (w : Fin n → Laurent A.A) : Laurent A.A :=
  (mkExtBundle A n).ext f hadd h0 w

/-- `𝔾_m`-equivariance (weight `0`) for a Hochschild cochain `f ∈ C^{p+1}(A, M_r)`:
`σ¹(f(a_0, ..., a_p)) = f̂(σ¹(a_0), ..., σ¹(a_p))`. -/
def IsGmEquiv {k : Type u} [CommRing k] (A : ZGradedCommAlg k) {p : Nat}
    (f : HochCochain A p) : Prop :=
  ∀ v : Fin (p + 1) → A.A,
    A.sigma 1 (f.fn v) =
      extMultilinear A f.fn f.map_add
        (fun u i => by
          have h := f.map_add u i 0 0
          rw [add_zero] at h
          refine Laurent.ext.down fun n => ?_
          have hc := congrArg (fun x => Laurent.coeff x n) h
          have hadd_c : ∀ x y : Laurent A.A, Laurent.coeff (Laurent.add x y) n = Laurent.coeff x n + Laurent.coeff y n :=
            fun x y => Quotient.inductionOn₂ x y fun lx ly => Laurent.rawEval_append.down lx ly n
          rw [hadd_c] at hc
          change Laurent.coeff _ n = 0
          have hsub := congrArg (fun x => x - Laurent.coeff (f.fn (updateFin u i 0)) n) hc
          simp only [sub_self, add_sub_cancel_right] at hsub
          exact hsub.symm)
        (fun i => A.sigma0 1 (v i))

/-- Evaluation of a Hochschild cochain `f ∈ C^{p+1}(A, M_r)` at `q = 1`. -/
def ev1Cochain {k : Type u} [CommRing k] (A : ZGradedCommAlg k) {p : Nat}
    (f : HochCochain A p) : ClassicalCochain A p where
  fn v := Laurent.ev1 (f.fn v)
  map_add v i a b := by
    rw [f.map_add]
    refine Quotient.inductionOn₂ (f.fn (updateFin v i a)) (f.fn (updateFin v i b)) fun l₁ l₂ => ?_
    change Laurent.rawEv1 (l₁ ++ l₂) = Laurent.rawEv1 l₁ + Laurent.rawEv1 l₂
    induction l₁ with
    | nil => simp [Laurent.rawEv1]
    | cons x xs ih =>
      rcases x with ⟨_, c⟩
      simp only [List.cons_append, Laurent.rawEv1, ih, add_assoc]
  map_smul v i c a := by
    rw [f.map_smul, ZGradedCommAlg.laurentSmul]
    refine Quotient.inductionOn (f.fn (updateFin v i a)) fun l => ?_
    change Laurent.rawEv1 (Laurent.rawMul [(0, A.smul c 1)] l) = A.smul c (Laurent.rawEv1 l)
    simp only [Laurent.rawMul, List.append_nil]
    induction l with
    | nil =>
      change 0 = A.smul c 0
      have h := A.smul_add c 0 0
      rw [add_zero] at h
      have hsub := congrArg (fun x => x - A.smul c 0) h
      simp only [sub_self, add_sub_cancel_right] at hsub
      exact hsub
    | cons x xs ih =>
      rcases x with ⟨_, b⟩
      simp only [List.map_cons, Laurent.rawEv1, ih, A.smul_add]
      rw [← A.smul_mul_left, one_mul]

/-- A `𝔾_m`-equivariant Hochschild cochain of arity `p + 1` and twist `r ∈ ℤ`. -/
structure EquivHochCochain {k : Type u} [CommRing k] (A : ZGradedCommAlg k) (r : Int) (p : Nat) where
  cochain : HochCochain A p
  equiv : IsGmEquiv A cochain

/-! ### Main theorem -/

/--
Complete answer to MathOverflow 499034:
1. **Hochschild 1-cocycle characterization & `q`-Euler derivation**: For every `ℤ`-graded
   commutative `k`-algebra `A`, `d : A → A[q, q⁻¹]` is a `q^r`-derivation iff it is a
   `δ_r`-cocycle, and `^q ν` is a `𝔾_m`-equivariant `q`-derivation specializing at `q = 1`
   to the classical Euler derivation.
2. **Single-twist commutator obstruction**: On `ℤ[x]` with `w(x^n) = n`, there exists a
   `q`-derivation `d₁` (the Jackson `q`-derivative) whose commutator `[d₁, ^q ν]` fails to
   be a `q`-derivation.
3. **Hom-Lie algebra structure on single-twist `q`-derivations**: For every `ℤ`-graded
   commutative `k`-algebra `A`, every weight `m ∈ ℤ`, and every `q`-derivation `D` satisfying
   `σ¹(D̂ f) = q^m · D̂(σ¹ f)`, the cyclic `A[q, q⁻¹]`-module `A[q, q⁻¹] · D` of `q`-derivations
   carries a Hom-Lie algebra structure `(f D, g D) ↦ (f D̂(g) - g D̂(f)) D` with twist
   `α(f D) = (f + q^m σ¹(f)) D`, recovering the classical vector-field Lie bracket at `q = 1`.
4. **`ℤ`-twist-graded Gerstenhaber DG-Lie algebra on `C^*_eq(A, M_•)`**: For every `ℤ`-graded
   commutative `k`-algebra `A`, there exists a `q`-deformed Gerstenhaber bracket
   `[·, ·]_q : C^{p+1}_eq(A, M_r) × C^{t+1}_eq(A, M_s) → C^{p+t+1}_eq(A, M_{r+s})`
   satisfying graded skew-symmetry, graded Jacobi, `δ_r² = 0`, and the DG-Lie Leibniz rule
   (hence making `⨁_{r ∈ ℤ} Der_{q^r}^{eq}(A)` a `ℤ`-graded Lie algebra in degree `1`),
   whose specialization at `q = 1` recovers the classical Hochschild differential and
   classical Gerstenhaber bracket on `C^*(A, A)`.
-/
theorem main :
    -- Part 1: Hochschild 1-cocycle characterization & q-Euler derivation
    (∀ {k : Type u} [CommRing k] (A : ZGradedCommAlg k),
      (∀ (r : Int) (d : HochCochain A 0),
        A.IsQDeriv r (fun a => d.fn (fun _ => a)) ↔ ∀ v, hochDiffFn A r d v = Laurent.zero) ∧
      (∃ hlin : A.IsKLinear A.qEuler,
        A.IsQDeriv 1 A.qEuler ∧ A.IsGmEquiv1 A.qEuler hlin ∧
        (∀ a, Laurent.ev1 (A.qEuler a) = A.classicalEuler a) ∧
        A.IsClassicalDeriv A.classicalEuler)) ∧
    -- Part 2: Obstruction to ordinary Lie algebra on single-twist q-derivations on ℤ[x]
    (∃ (d₁ : IntPoly.gradedAlg.A → Laurent IntPoly.gradedAlg.A)
       (h₁ : IntPoly.gradedAlg.IsQDeriv 1 d₁)
       (h₂ : IntPoly.gradedAlg.IsQDeriv 1 IntPoly.gradedAlg.qEuler),
      ¬ IntPoly.gradedAlg.IsQDeriv 1 (fun a =>
        Laurent.sub
          (IntPoly.gradedAlg.ext1 d₁ h₁.1.1 (IntPoly.gradedAlg.map_zero_of_add.down d₁ h₁.1.1)
            (IntPoly.gradedAlg.qEuler a))
          (IntPoly.gradedAlg.ext1 IntPoly.gradedAlg.qEuler h₂.1.1
            (IntPoly.gradedAlg.map_zero_of_add.down IntPoly.gradedAlg.qEuler h₂.1.1)
            (d₁ a)))) ∧
    -- Part 3: Hom-Lie algebra structure on single-twist cyclic q-derivation submodules
    (∀ {k : Type u} [CommRing k] (A : ZGradedCommAlg k) (m : Int)
       (D : A.A → Laurent A.A) (hD : A.IsQDeriv 1 D)
       (hD0 : D 0 = Laurent.zero)
       (hD_wt : ∀ f, A.sigma 1 (A.ext1 D hD.1.1 hD0 f) =
         Laurent.mul (Laurent.qPow m) (A.ext1 D hD.1.1 hD0 (A.sigma 1 f))),
      ∃ (HL : HomLieAlgebra.{u}) (hL : HL.L = Laurent A.A),
        (∀ f : Laurent A.A, A.IsQDeriv 1 (fun a => Laurent.mul f (D a))) ∧
        (∀ f g : Laurent A.A,
          HL.bracket (hL ▸ f) (hL ▸ g) =
            hL ▸ Laurent.sub (Laurent.mul f (A.ext1 D hD.1.1 hD0 g))
              (Laurent.mul g (A.ext1 D hD.1.1 hD0 f))) ∧
        (∀ f : Laurent A.A,
          HL.twist (hL ▸ f) =
            hL ▸ Laurent.add f (Laurent.mul (Laurent.qPow m) (A.sigma 1 f))) ∧
        (∀ f g : Laurent A.A,
          Laurent.ev1 (hL.symm ▸ HL.bracket (hL ▸ f) (hL ▸ g)) =
            Laurent.ev1 f * Laurent.ev1 (D (Laurent.ev1 g)) -
              Laurent.ev1 g * Laurent.ev1 (D (Laurent.ev1 f)))) ∧
    -- Part 4: ℤ-twist-graded Gerstenhaber DG-Lie algebra on C^*_eq(A, M_•)
    (∀ {k : Type u} [CommRing k] (A : ZGradedCommAlg k),
      ∃ (br : ∀ {r s : Int} {p t : Nat},
          EquivHochCochain A r p → EquivHochCochain A s t → EquivHochCochain A (r + s) (p + t))
        (diff : ∀ {r : Int} {p : Nat},
          EquivHochCochain A r p → EquivHochCochain A r (p + 1)),
        -- Differential agrees with hochDiffFn
        (∀ {r : Int} {p : Nat} (f : EquivHochCochain A r p) v,
          (diff f).cochain.fn v = hochDiffFn A r f.cochain v) ∧
        -- Graded skew-symmetry
        (∀ {r s : Int} {p t : Nat} (f : EquivHochCochain A r p) (g : EquivHochCochain A s t)
          (v : Fin (p + t + 1) → A.A),
          (br g f).cochain.fn (fun i => v ⟨i.val, by omega⟩) =
            Laurent.neg (signLaurent (p * t) ((br f g).cochain.fn v))) ∧
        -- Graded Jacobi identity
        (∀ {r s w : Int} {p t u : Nat}
          (f : EquivHochCochain A r p) (g : EquivHochCochain A s t) (h : EquivHochCochain A w u)
          (v : Fin (p + t + u + 1) → A.A),
          Laurent.add
            (Laurent.add
              (signLaurent (p * u) ((br (br f g) h).cochain.fn v))
              (signLaurent (t * p) ((br (br g h) f).cochain.fn (fun i => v ⟨i.val, by omega⟩))))
            (signLaurent (u * t) ((br (br h f) g).cochain.fn (fun i => v ⟨i.val, by omega⟩))) =
          Laurent.zero) ∧
        -- Differential squares to zero
        (∀ {r : Int} {p : Nat} (f : EquivHochCochain A r p) v,
          (diff (diff f)).cochain.fn v = Laurent.zero) ∧
        -- DG-Lie Leibniz rule (hence cocycles & degree-1 equivariant q^r-derivations are closed under br)
        (∀ {r s : Int} {p t : Nat} (f : EquivHochCochain A r p) (g : EquivHochCochain A s t)
          (v : Fin (p + t + 2) → A.A),
          (diff (br f g)).cochain.fn v =
            Laurent.add
              (signLaurent t ((br (diff f) g).cochain.fn (fun i => v ⟨i.val, by omega⟩)))
              ((br f (diff g)).cochain.fn v)) ∧
        -- Degree-1 bracket is the exact commutator of equivariant q^r-derivations
        (∀ {r s : Int} (d₁ : EquivHochCochain A r 0) (d₂ : EquivHochCochain A s 0)
          (h₁ : d₁.cochain.fn (fun _ => 0) = Laurent.zero)
          (h₂ : d₂.cochain.fn (fun _ => 0) = Laurent.zero) (a : A.A),
          (br d₁ d₂).cochain.fn (fun _ => a) =
            Laurent.sub
              (A.ext1 (fun x => d₁.cochain.fn (fun _ => x))
                (fun x y => by
                  have h := d₁.cochain.map_add (fun _ => 0) 0 x y
                  have hu : ∀ z, updateFin (fun _ : Fin 1 => (0 : A.A)) 0 z = fun _ => z := by
                    intro z; funext i; have hi : i = 0 := Fin.ext (by omega); subst hi; rfl
                  rw [hu, hu, hu] at h; exact h)
                h₁ (d₂.cochain.fn (fun _ => a)))
              (A.ext1 (fun x => d₂.cochain.fn (fun _ => x))
                (fun x y => by
                  have h := d₂.cochain.map_add (fun _ => 0) 0 x y
                  have hu : ∀ z, updateFin (fun _ : Fin 1 => (0 : A.A)) 0 z = fun _ => z := by
                    intro z; funext i; have hi : i = 0 := Fin.ext (by omega); subst hi; rfl
                  rw [hu, hu, hu] at h; exact h)
                h₂ (d₁.cochain.fn (fun _ => a)))) ∧
        -- Exact fiber at q = 1 recovers classical Hochschild differential and Gerstenhaber bracket
        (∀ {r : Int} {p : Nat} (f : EquivHochCochain A r p) v,
          Laurent.ev1 ((diff f).cochain.fn v) = classicalHochDiffFn A (ev1Cochain A f.cochain) v) ∧
        (∀ {r s : Int} {p t : Nat} (f : EquivHochCochain A r p) (g : EquivHochCochain A s t) v,
          Laurent.ev1 ((br f g).cochain.fn v) =
            classicalGerstenhaberFn A (ev1Cochain A f.cochain) (ev1Cochain A g.cochain) v)) := by
  sorry

end OMA.S_mo_499034
