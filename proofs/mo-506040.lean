import OMAStatements.S_mo_506040

/-!
# Proof of MathOverflow 506040: Sets which inductively define themselves (with just `+`)

Constructive proof (`[propext, Quot.sound]`, zero `Classical.choice`) of all seven parts
of `OMA.S_mo_506040.main`:
1. Uniqueness of the set witnessed by a finite theory `S`, and constructive Gödel
   decoding `decodeTheory (encodeTheory S) = S`.
2. Cantor diagonalization showing `¬ IsInductivelySelfDefining diagSet`.
3. Every finite subset `fun n => n ∈ L` is inductively self-defining.
4. Every arithmetic progression `{a + d * k}` (`d ≥ 1`) is inductively self-defining.
5. Powers of two `{2^k}` is inductively self-defining.
6. Perfect squares `{k^2}` is inductively self-defining via Noah Schweber's additive
   consecutive-difference theory and first-order induction in arbitrary models of `S⋆`.
7. Concrete non-degenerate positive and negative witnesses.
-/

namespace OMA.P_mo_506040

open OMA.S_mo_506040

/-! ## Section 1: Constructive Cantor Pairing & Gödel Decoding -/

private lemma tri_ge (k : Nat) : k ≤ tri k := by
  induction k with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    dsimp only [tri]
    omega

private lemma pair_ge_left (a b : Nat) : a ≤ pair a b := by
  dsimp only [pair]
  have h := tri_ge (a + b)
  omega

private lemma pair_ge_right (a b : Nat) : b ≤ pair a b := by
  dsimp only [pair]
  omega

private lemma unpair_pair (a b : Nat) : unpair (pair a b) = (a, b) := by
  have aux : ∀ s b a : Nat, a + b = s → unpair (pair a b) = (a, b) := by
    intro s
    induction s with
    | zero =>
      intro b a h
      have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst ha; subst hb; rfl
    | succ s ihs =>
      intro b
      induction b with
      | zero =>
        intro a h
        have ha : a = s + 1 := by omega
        subst ha
        have hstep : pair (s + 1) 0 = pair 0 s + 1 := by
          dsimp only [pair]
          have h1 : s + 1 + 0 = s + 1 := by omega
          have h2 : 0 + s = s := by omega
          rw [h1, h2]
          dsimp only [tri]
          omega
        rw [hstep]
        dsimp only [unpair]
        rw [ihs s 0 (by omega)]
      | succ b ihb =>
        intro a h
        have hstep : pair a (b + 1) = pair (a + 1) b + 1 := by
          dsimp only [pair]
          have h1 : a + (b + 1) = a + 1 + b := by omega
          rw [h1]; omega
        rw [hstep]
        dsimp only [unpair]
        rw [ihb (a + 1) (by omega)]
  exact aux (a + b) b a rfl

private lemma decodeTerm_encodeTerm (t : Term) :
    ∀ fuel : Nat, encodeTerm t < fuel → decodeTerm fuel (encodeTerm t) = some t := by
  induction t with
  | zero =>
    intro fuel hf
    cases fuel with
    | zero => omega
    | succ f => rfl
  | one =>
    intro fuel hf
    cases fuel with
    | zero => omega
    | succ f => rfl
  | var i =>
    intro fuel hf
    cases fuel with
    | zero => omega
    | succ f =>
      dsimp only [encodeTerm, decodeTerm]
      have hmod : (4 * i + 2) % 4 = 2 := by rw [Nat.mul_add_mod]
      have hdiv : (4 * i + 2) / 4 = i := by rw [Nat.mul_add_div (by decide : 0 < 4)]; rfl
      rw [hmod, hdiv]; rfl
  | add t₁ t₂ ih₁ ih₂ =>
    intro fuel hf
    cases fuel with
    | zero => omega
    | succ f =>
      dsimp only [encodeTerm, decodeTerm]
      have hmod : (4 * pair (encodeTerm t₁) (encodeTerm t₂) + 3) % 4 = 3 := by rw [Nat.mul_add_mod]
      have hdiv : (4 * pair (encodeTerm t₁) (encodeTerm t₂) + 3) / 4 =
          pair (encodeTerm t₁) (encodeTerm t₂) := by rw [Nat.mul_add_div (by decide : 0 < 4)]; exact Nat.add_zero _
      rw [hmod, hdiv, unpair_pair]
      have hp1 : encodeTerm t₁ ≤ pair (encodeTerm t₁) (encodeTerm t₂) := pair_ge_left _ _
      have hp2 : encodeTerm t₂ ≤ pair (encodeTerm t₁) (encodeTerm t₂) := pair_ge_right _ _
      dsimp only [encodeTerm] at hf
      rw [ih₁ f (by omega), ih₂ f (by omega)]; rfl

private lemma decodeFormula_encodeFormula (φ : Formula) :
    ∀ fuel : Nat, encodeFormula φ < fuel → decodeFormula fuel (encodeFormula φ) = some φ := by
  induction φ with
  | bot =>
    intro fuel hf
    cases fuel with
    | zero => omega
    | succ f => rfl
  | eq t₁ t₂ =>
    intro fuel hf
    cases fuel with
    | zero => omega
    | succ f =>
      dsimp only [encodeFormula, decodeFormula]
      have hmod : (10 * pair (encodeTerm t₁) (encodeTerm t₂) + 1) % 10 = 1 := by rw [Nat.mul_add_mod]
      have hdiv : (10 * pair (encodeTerm t₁) (encodeTerm t₂) + 1) / 10 =
          pair (encodeTerm t₁) (encodeTerm t₂) := by rw [Nat.mul_add_div (by decide : 0 < 10)]; exact Nat.add_zero _
      rw [hmod, hdiv, unpair_pair]
      rw [decodeTerm_encodeTerm t₁ _ (Nat.lt_succ_self _),
          decodeTerm_encodeTerm t₂ _ (Nat.lt_succ_self _)]; rfl
  | atomU t =>
    intro fuel hf
    cases fuel with
    | zero => omega
    | succ f =>
      dsimp only [encodeFormula, decodeFormula]
      have hmod : (10 * encodeTerm t + 2) % 10 = 2 := by rw [Nat.mul_add_mod]
      have hdiv : (10 * encodeTerm t + 2) / 10 = encodeTerm t := by rw [Nat.mul_add_div (by decide : 0 < 10)]; exact Nat.add_zero _
      rw [hmod, hdiv, decodeTerm_encodeTerm t _ (Nat.lt_succ_self _)]
      rfl
  | atomV t =>
    intro fuel hf
    cases fuel with
    | zero => omega
    | succ f =>
      dsimp only [encodeFormula, decodeFormula]
      have hmod : (10 * encodeTerm t + 3) % 10 = 3 := by rw [Nat.mul_add_mod]
      have hdiv : (10 * encodeTerm t + 3) / 10 = encodeTerm t := by rw [Nat.mul_add_div (by decide : 0 < 10)]; exact Nat.add_zero _
      rw [hmod, hdiv, decodeTerm_encodeTerm t _ (Nat.lt_succ_self _)]
      rfl
  | not ψ ih =>
    intro fuel hf
    cases fuel with
    | zero => omega
    | succ f =>
      dsimp only [encodeFormula, decodeFormula]
      have hmod : (10 * encodeFormula ψ + 4) % 10 = 4 := by rw [Nat.mul_add_mod]
      have hdiv : (10 * encodeFormula ψ + 4) / 10 = encodeFormula ψ := by rw [Nat.mul_add_div (by decide : 0 < 10)]; exact Nat.add_zero _
      dsimp only [encodeFormula] at hf
      rw [hmod, hdiv, ih f (by omega)]
      rfl
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    intro fuel hf
    cases fuel with
    | zero => omega
    | succ f =>
      dsimp only [encodeFormula, decodeFormula]
      have hmod : (10 * pair (encodeFormula ψ₁) (encodeFormula ψ₂) + 5) % 10 = 5 := by rw [Nat.mul_add_mod]
      have hdiv : (10 * pair (encodeFormula ψ₁) (encodeFormula ψ₂) + 5) / 10 =
          pair (encodeFormula ψ₁) (encodeFormula ψ₂) := by rw [Nat.mul_add_div (by decide : 0 < 10)]; exact Nat.add_zero _
      have hp1 := pair_ge_left (encodeFormula ψ₁) (encodeFormula ψ₂)
      have hp2 := pair_ge_right (encodeFormula ψ₁) (encodeFormula ψ₂)
      dsimp only [encodeFormula] at hf
      rw [hmod, hdiv, unpair_pair, ih₁ f (by omega), ih₂ f (by omega)]; rfl
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    intro fuel hf
    cases fuel with
    | zero => omega
    | succ f =>
      dsimp only [encodeFormula, decodeFormula]
      have hmod : (10 * pair (encodeFormula ψ₁) (encodeFormula ψ₂) + 6) % 10 = 6 := by rw [Nat.mul_add_mod]
      have hdiv : (10 * pair (encodeFormula ψ₁) (encodeFormula ψ₂) + 6) / 10 =
          pair (encodeFormula ψ₁) (encodeFormula ψ₂) := by rw [Nat.mul_add_div (by decide : 0 < 10)]; exact Nat.add_zero _
      have hp1 := pair_ge_left (encodeFormula ψ₁) (encodeFormula ψ₂)
      have hp2 := pair_ge_right (encodeFormula ψ₁) (encodeFormula ψ₂)
      dsimp only [encodeFormula] at hf
      rw [hmod, hdiv, unpair_pair, ih₁ f (by omega), ih₂ f (by omega)]; rfl
  | imp ψ₁ ψ₂ ih₁ ih₂ =>
    intro fuel hf
    cases fuel with
    | zero => omega
    | succ f =>
      dsimp only [encodeFormula, decodeFormula]
      have hmod : (10 * pair (encodeFormula ψ₁) (encodeFormula ψ₂) + 7) % 10 = 7 := by rw [Nat.mul_add_mod]
      have hdiv : (10 * pair (encodeFormula ψ₁) (encodeFormula ψ₂) + 7) / 10 =
          pair (encodeFormula ψ₁) (encodeFormula ψ₂) := by rw [Nat.mul_add_div (by decide : 0 < 10)]; exact Nat.add_zero _
      have hp1 := pair_ge_left (encodeFormula ψ₁) (encodeFormula ψ₂)
      have hp2 := pair_ge_right (encodeFormula ψ₁) (encodeFormula ψ₂)
      dsimp only [encodeFormula] at hf
      rw [hmod, hdiv, unpair_pair, ih₁ f (by omega), ih₂ f (by omega)]; rfl
  | all ψ ih =>
    intro fuel hf
    cases fuel with
    | zero => omega
    | succ f =>
      dsimp only [encodeFormula, decodeFormula]
      have hmod : (10 * encodeFormula ψ + 8) % 10 = 8 := by rw [Nat.mul_add_mod]
      have hdiv : (10 * encodeFormula ψ + 8) / 10 = encodeFormula ψ := by rw [Nat.mul_add_div (by decide : 0 < 10)]; exact Nat.add_zero _
      dsimp only [encodeFormula] at hf
      rw [hmod, hdiv, ih f (by omega)]
      rfl
  | ex ψ ih =>
    intro fuel hf
    cases fuel with
    | zero => omega
    | succ f =>
      dsimp only [encodeFormula, decodeFormula]
      have hmod : (10 * encodeFormula ψ + 9) % 10 = 9 := by rw [Nat.mul_add_mod]
      have hdiv : (10 * encodeFormula ψ + 9) / 10 = encodeFormula ψ := by rw [Nat.mul_add_div (by decide : 0 < 10)]; exact Nat.add_zero _
      dsimp only [encodeFormula] at hf
      rw [hmod, hdiv, ih f (by omega)]
      rfl

private lemma decodeTheoryAux_encodeTheory (S : List Formula) :
    ∀ fuel : Nat, encodeTheory S < fuel → decodeTheoryAux fuel (encodeTheory S) = some S := by
  induction S with
  | nil =>
    intro fuel hf
    cases fuel with
    | zero => omega
    | succ f => rfl
  | cons φ rest ih =>
    intro fuel hf
    cases fuel with
    | zero => omega
    | succ f =>
      dsimp only [encodeTheory, decodeTheoryAux]
      rw [unpair_pair]
      have hp2 := pair_ge_right (encodeFormula φ) (encodeTheory rest)
      dsimp only [encodeTheory] at hf
      rw [decodeFormula_encodeFormula φ _ (Nat.lt_succ_self _), ih f (by omega)]

private theorem decodeTheory_encodeTheory (S : List Formula) :
    decodeTheory (encodeTheory S) = S := by
  dsimp only [decodeTheory]
  rw [decodeTheoryAux_encodeTheory S (encodeTheory S + 1) (Nat.lt_succ_self _)]
  rfl

/-! ## Section 2: Uniqueness & Cantor Diagonalization Barrier -/

private theorem witness_unique (A B : Nat → Prop) (S : List Formula)
    (hA : IsIndSelfDefWitness A S) (hB : IsIndSelfDefWitness B S) :
    ∀ n : Nat, A n ↔ B n := by
  intro n
  exact (hA.2.2.1 n).1.trans (hB.2.2.1 n).1.symm

private theorem not_isIndSelfDef_diagSet : ¬ IsInductivelySelfDefining diagSet := by
  rintro ⟨S, hW⟩
  let k := encodeTheory S
  have hdec : decodeTheory k = S := decodeTheory_encodeTheory S
  have hiff : diagSet k ↔ ∀ M : AddUVStruct, Models S M → ∀ ρ, Sat M ρ (.atomU (numeral k)) :=
    (hW.2.2.1 k).1
  dsimp only [diagSet] at hiff
  rw [hdec] at hiff
  have hnot : ¬ (∀ M : AddUVStruct, Models S M → ∀ ρ, Sat M ρ (.atomU (numeral k))) :=
    fun hp => hiff.mpr hp hp
  exact hnot (hiff.mp hnot)

/-! ## Section 3: Base Additive Arithmetic & Order Theory in Arbitrary Models -/

/-- The 7 first-order base axioms for `(M; 0, 1, +)`. -/
private structure BaseAdd (M : AddUVStruct) : Prop where
  add_assoc : ∀ x y z : M.Carrier, M.add (M.add x y) z = M.add x (M.add y z)
  add_comm : ∀ x y : M.Carrier, M.add x y = M.add y x
  add_zero : ∀ x : M.Carrier, M.add x M.zero = x
  add_cancel : ∀ x y z : M.Carrier, M.add x z = M.add y z → x = y
  zero_ne_succ : ∀ x : M.Carrier, M.add x M.one ≠ M.zero
  zero_or_succ : ∀ x : M.Carrier, x = M.zero ∨ ∃ y : M.Carrier, x = M.add y M.one
  order_total : ∀ x y : M.Carrier,
    (∃ d : M.Carrier, M.add x d = y) ∨ (∃ d : M.Carrier, M.add y d = x)

/-- Shift free De Bruijn variables in a term up by `k`. -/
private def shiftTerm (k : Nat) : Term → Term
  | .var i => .var (i + k)
  | .zero => .zero
  | .one => .one
  | .add t₁ t₂ => .add (shiftTerm k t₁) (shiftTerm k t₂)

private lemma evalTerm_shift1 (M : AddUVStruct) (x : M.Carrier) (ρ : Nat → M.Carrier) (t : Term) :
    evalTerm M (consEnv x ρ) (shiftTerm 1 t) = evalTerm M ρ t := by
  induction t with
  | var i => rfl
  | zero => rfl
  | one => rfl
  | add t₁ t₂ ih₁ ih₂ =>
    dsimp only [shiftTerm, evalTerm]
    rw [ih₁, ih₂]

/-- Formula expressing `t₁ ≤ t₂` (`∃ d, t₁ + d = t₂`). -/
private def fLe (t₁ t₂ : Term) : Formula :=
  .ex (.eq (.add (shiftTerm 1 t₁) (.var 0)) (shiftTerm 1 t₂))

/-- Formula expressing `t₁ < t₂` (`∃ d, t₁ + (d + 1) = t₂`). -/
private def fLt (t₁ t₂ : Term) : Formula :=
  .ex (.eq (.add (shiftTerm 1 t₁) (.add (.var 0) .one)) (shiftTerm 1 t₂))

/-- Formula expressing `φ ↔ ψ`. -/
private def fIff (φ ψ : Formula) : Formula :=
  .and (.imp φ ψ) (.imp ψ φ)

/-- Order relation `x ≤ y` in an `AddUVStruct`. -/
private def mLe (M : AddUVStruct) (x y : M.Carrier) : Prop :=
  ∃ d : M.Carrier, M.add x d = y

/-- Strict order relation `x < y` in an `AddUVStruct`. -/
private def mLt (M : AddUVStruct) (x y : M.Carrier) : Prop :=
  ∃ d : M.Carrier, M.add x (M.add d M.one) = y

private lemma sat_fLe (M : AddUVStruct) (ρ : Nat → M.Carrier) (t₁ t₂ : Term) :
    Sat M ρ (fLe t₁ t₂) ↔ mLe M (evalTerm M ρ t₁) (evalTerm M ρ t₂) := by
  dsimp only [fLe, Sat, mLe, evalTerm, consEnv]
  constructor
  · rintro ⟨d, hd⟩; rw [evalTerm_shift1, evalTerm_shift1] at hd; exact ⟨d, hd⟩
  · rintro ⟨d, hd⟩; exact ⟨d, by rw [evalTerm_shift1, evalTerm_shift1]; exact hd⟩

private lemma sat_fLt (M : AddUVStruct) (ρ : Nat → M.Carrier) (t₁ t₂ : Term) :
    Sat M ρ (fLt t₁ t₂) ↔ mLt M (evalTerm M ρ t₁) (evalTerm M ρ t₂) := by
  dsimp only [fLt, Sat, mLt, evalTerm, consEnv]
  constructor
  · rintro ⟨d, hd⟩; rw [evalTerm_shift1, evalTerm_shift1] at hd; exact ⟨d, hd⟩
  · rintro ⟨d, hd⟩; exact ⟨d, by rw [evalTerm_shift1, evalTerm_shift1]; exact hd⟩

private lemma fLe_usesOnlyU (t₁ t₂ : Term) : UsesOnlyU (fLe t₁ t₂) := trivial
private lemma fLt_usesOnlyU (t₁ t₂ : Term) : UsesOnlyU (fLt t₁ t₂) := trivial

/-- The finite list of 7 base additive arithmetic axioms in `{0, 1, +}`. -/
private def baseAddAxioms : List Formula :=
  [ -- add_assoc: ∀ x y z, (x + y) + z = x + (y + z)
    .all (.all (.all (.eq (.add (.add (.var 2) (.var 1)) (.var 0))
                          (.add (.var 2) (.add (.var 1) (.var 0)))))),
    -- add_comm: ∀ x y, x + y = y + x
    .all (.all (.eq (.add (.var 1) (.var 0)) (.add (.var 0) (.var 1)))),
    -- add_zero: ∀ x, x + 0 = x
    .all (.eq (.add (.var 0) .zero) (.var 0)),
    -- add_cancel: ∀ x y z, x + z = y + z → x = y
    .all (.all (.all (.imp (.eq (.add (.var 2) (.var 0)) (.add (.var 1) (.var 0)))
                           (.eq (.var 2) (.var 1))))),
    -- zero_ne_succ: ∀ x, ¬ (x + 1 = 0)
    .all (.not (.eq (.add (.var 0) .one) .zero)),
    -- zero_or_succ: ∀ x, x = 0 ∨ ∃ y, x = y + 1
    .all (.or (.eq (.var 0) .zero) (.ex (.eq (.var 1) (.add (.var 0) .one)))),
    -- order_total: ∀ x y, x ≤ y ∨ y ≤ x
    .all (.all (.or (fLe (.var 1) (.var 0)) (fLe (.var 0) (.var 1))))
  ]

private lemma baseAddAxioms_usesOnlyU : ∀ φ ∈ baseAddAxioms, UsesOnlyU φ := by
  intro φ hφ
  simp only [baseAddAxioms, List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial

private lemma baseAddAxioms_std (A B : Nat → Prop) :
    Models baseAddAxioms (stdStruct A B) := by
  intro φ hφ ρ
  simp only [baseAddAxioms, List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro x y z; exact Nat.add_assoc x y z
  · intro x y; exact Nat.add_comm x y
  · intro x; exact Nat.add_zero x
  · intro x y z h; exact Nat.add_right_cancel h
  · intro x; exact Nat.succ_ne_zero x
  · intro x
    cases x with
    | zero => exact Or.inl rfl
    | succ y => exact Or.inr ⟨y, rfl⟩
  · intro (x : Nat) (y : Nat)
    dsimp only [Sat, fLe, shiftTerm, evalTerm, consEnv, stdStruct]
    cases Nat.le_or_ge x y with
    | inl h => exact Or.inl ⟨y - x, Nat.add_sub_of_le h⟩
    | inr h => exact Or.inr ⟨x - y, Nat.add_sub_of_le h⟩

private lemma baseAdd_of_models {M : AddUVStruct} (hM : Models baseAddAxioms M) :
    BaseAdd M where
  add_assoc := hM _ List.mem_cons_self (fun _ => M.zero)
  add_comm := hM _ (List.mem_cons_of_mem _ List.mem_cons_self) (fun _ => M.zero)
  add_zero := hM _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) (fun _ => M.zero)
  add_cancel := hM _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) (fun _ => M.zero)
  zero_ne_succ := hM _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))) (fun _ => M.zero)
  zero_or_succ := hM _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))) (fun _ => M.zero)
  order_total := by
    intro x y
    have h := hM _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))) (fun _ => M.zero) x y
    exact h

/-- Evaluate numeral `n` in `M`. -/
private def evalNum (M : AddUVStruct) : Nat → M.Carrier
  | 0 => M.zero
  | n + 1 => M.add (evalNum M n) M.one

private lemma evalTerm_numeral (M : AddUVStruct) (ρ : Nat → M.Carrier) (n : Nat) :
    evalTerm M ρ (numeral n) = evalNum M n := by
  induction n with
  | zero => rfl
  | succ n ih => dsimp only [numeral, evalTerm, evalNum]; rw [ih]

private lemma evalNum_std (A B : Nat → Prop) (n : Nat) :
    evalNum (stdStruct A B) n = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun x : Nat => x + 1) ih

private lemma base_zero_add {M : AddUVStruct} (B : BaseAdd M) (x : M.Carrier) :
    M.add M.zero x = x := by
  rw [B.add_comm, B.add_zero]

private lemma base_add_cancel_left {M : AddUVStruct} (B : BaseAdd M) {x y z : M.Carrier}
    (h : M.add z x = M.add z y) : x = y := by
  rw [B.add_comm z x, B.add_comm z y] at h
  exact B.add_cancel x y z h

private lemma base_mLt_irrefl {M : AddUVStruct} (B : BaseAdd M) (x : M.Carrier) :
    ¬ mLt M x x := by
  rintro ⟨d, hd⟩
  have h1 : M.add x (M.add d M.one) = M.add x M.zero := by rw [hd, B.add_zero]
  exact B.zero_ne_succ d (base_add_cancel_left B h1)

private lemma base_mLt_trans {M : AddUVStruct} (B : BaseAdd M) {x y z : M.Carrier}
    (h1 : mLt M x y) (h2 : mLt M y z) : mLt M x z := by
  rcases h1 with ⟨d1, rfl⟩
  rcases h2 with ⟨d2, rfl⟩
  refine ⟨M.add (M.add d1 M.one) d2, ?_⟩
  rw [B.add_assoc (M.add d1 M.one) d2 M.one, ← B.add_assoc x (M.add d1 M.one)]

private lemma base_mLe_trans {M : AddUVStruct} (B : BaseAdd M) {x y z : M.Carrier}
    (h1 : mLe M x y) (h2 : mLe M y z) : mLe M x z := by
  rcases h1 with ⟨d1, rfl⟩
  rcases h2 with ⟨d2, rfl⟩
  exact ⟨M.add d1 d2, (B.add_assoc _ _ _).symm⟩

private lemma base_mLt_of_le_of_lt {M : AddUVStruct} (B : BaseAdd M) {x y z : M.Carrier}
    (h1 : mLe M x y) (h2 : mLt M y z) : mLt M x z := by
  rcases h1 with ⟨d1, rfl⟩
  rcases h2 with ⟨d2, rfl⟩
  refine ⟨M.add d1 d2, ?_⟩
  rw [B.add_assoc, B.add_assoc]

private lemma base_mLt_of_lt_of_le {M : AddUVStruct} (B : BaseAdd M) {x y z : M.Carrier}
    (h1 : mLt M x y) (h2 : mLe M y z) : mLt M x z := by
  rcases h1 with ⟨d1, rfl⟩
  rcases h2 with ⟨d2, rfl⟩
  refine ⟨M.add d1 d2, ?_⟩
  rw [B.add_assoc x (M.add d1 M.one) d2, B.add_assoc d1 M.one d2, B.add_comm M.one d2, ← B.add_assoc d1 d2 M.one]

private lemma base_mLe_of_lt {M : AddUVStruct} (_B : BaseAdd M) {x y : M.Carrier}
    (h : mLt M x y) : mLe M x y := by
  rcases h with ⟨d, rfl⟩
  exact ⟨M.add d M.one, rfl⟩

private lemma base_mLe_iff_lt_or_eq {M : AddUVStruct} (B : BaseAdd M) {x y : M.Carrier}
    (h : mLe M x y) : mLt M x y ∨ x = y := by
  rcases h with ⟨d, rfl⟩
  rcases B.zero_or_succ d with rfl | ⟨d', rfl⟩
  · exact Or.inr (B.add_zero x).symm
  · exact Or.inl ⟨d', rfl⟩

private lemma base_mLt_succ_iff_le {M : AddUVStruct} (B : BaseAdd M) (x y : M.Carrier) :
    mLt M x (M.add y M.one) ↔ mLe M x y := by
  constructor
  · rintro ⟨d, hd⟩
    rw [← B.add_assoc] at hd
    exact ⟨d, B.add_cancel _ _ _ hd⟩
  · rintro ⟨d, rfl⟩
    exact ⟨d, (B.add_assoc _ _ _).symm⟩

private lemma base_mLt_self_succ {M : AddUVStruct} (B : BaseAdd M) (x : M.Carrier) :
    mLt M x (M.add x M.one) :=
  ⟨M.zero, by rw [base_zero_add B]⟩

private lemma base_not_mLt_zero {M : AddUVStruct} (B : BaseAdd M) (x : M.Carrier) :
    ¬ mLt M x M.zero := by
  rintro ⟨d, hd⟩
  rw [← B.add_assoc] at hd
  exact B.zero_ne_succ (M.add x d) hd

private lemma base_not_between_succ {M : AddUVStruct} (B : BaseAdd M) (x z : M.Carrier) :
    ¬ (mLt M x z ∧ mLt M z (M.add x M.one)) := by
  rintro ⟨h1, h2⟩
  have hle : mLe M z x := (base_mLt_succ_iff_le B z x).mp h2
  exact base_mLt_irrefl B x (base_mLt_of_lt_of_le B h1 hle)

private lemma base_evalNum_add {M : AddUVStruct} (B : BaseAdd M) (a b : Nat) :
    M.add (evalNum M a) (evalNum M b) = evalNum M (a + b) := by
  induction b with
  | zero => exact B.add_zero (evalNum M a)
  | succ b ih =>
    dsimp only [evalNum]
    rw [← B.add_assoc, ih]
    rfl

private lemma base_evalNum_le {M : AddUVStruct} (B : BaseAdd M) {a b : Nat} (h : a ≤ b) :
    mLe M (evalNum M a) (evalNum M b) := by
  refine ⟨evalNum M (b - a), ?_⟩
  rw [base_evalNum_add B, Nat.add_sub_of_le h]

private lemma base_evalNum_lt {M : AddUVStruct} (B : BaseAdd M) {a b : Nat} (h : a < b) :
    mLt M (evalNum M a) (evalNum M b) := by
  refine ⟨evalNum M (b - a - 1), ?_⟩
  have h1 : M.add (evalNum M (b - a - 1)) M.one = evalNum M (b - a - 1 + 1) := rfl
  rw [h1, base_evalNum_add B]
  congr 1
  omega

private lemma base_mLt_evalNum_cases {M : AddUVStruct} (B : BaseAdd M) :
    ∀ (n : Nat) (x : M.Carrier), mLt M x (evalNum M n) → ∃ k : Nat, k < n ∧ x = evalNum M k := by
  intro n
  induction n with
  | zero =>
    intro x hx
    exact absurd hx (base_not_mLt_zero B x)
  | succ n ih =>
    intro x hx
    have hle : mLe M x (evalNum M n) := (base_mLt_succ_iff_le B x (evalNum M n)).mp hx
    rcases base_mLe_iff_lt_or_eq B hle with hlt | rfl
    · rcases ih x hlt with ⟨k, hk, rfl⟩
      exact ⟨k, Nat.lt_succ_of_lt hk, rfl⟩
    · exact ⟨n, Nat.lt_succ_self n, rfl⟩

private lemma models_append {S₁ S₂ : List Formula} {M : AddUVStruct} :
    Models (S₁ ++ S₂) M ↔ Models S₁ M ∧ Models S₂ M := by
  constructor
  · intro h
    exact ⟨fun φ hφ => h φ (List.mem_append_left S₂ hφ),
           fun φ hφ => h φ (List.mem_append_right S₁ hφ)⟩
  · rintro ⟨h1, h2⟩ φ hφ
    rcases List.mem_append.mp hφ with h | h
    · exact h1 φ h
    · exact h2 φ h

/-- Helper to build `IsIndSelfDefWitness` from standard model, numeral soundness, and inductive uniqueness. -/
private lemma mk_indSelfDefWitness (A : Nat → Prop) (S : List Formula)
    (hOnlyU : ∀ φ ∈ S, UsesOnlyU φ)
    (hStd : Models S (stdStruct A (fun _ => False)))
    (hDecPos : ∀ n, A n → ∀ M, Models S M → M.U (evalNum M n))
    (hDecNeg : ∀ n, ¬ A n → ∀ M, Models S M → ¬ M.U (evalNum M n))
    (hUniq : ∀ M, Models S M → Models (S.map swapUV) M → SatisfiesFullInduction M →
      ∀ x : M.Carrier, M.U x ↔ M.V x) :
    IsIndSelfDefWitness A S := by
  refine ⟨hOnlyU, hStd, ?_, hUniq⟩
  intro n
  constructor
  · constructor
    · intro hAn M hM ρ
      dsimp only [Sat]
      rw [evalTerm_numeral]
      exact hDecPos n hAn M hM
    · intro hAll
      have h := hAll (stdStruct A (fun _ => False)) hStd (fun _ => (stdStruct A (fun _ => False)).zero)
      dsimp only [Sat] at h
      rw [evalTerm_numeral, evalNum_std] at h
      exact h
  · constructor
    · intro hnAn M hM ρ
      dsimp only [Sat]
      rw [evalTerm_numeral]
      exact hDecNeg n hnAn M hM
    · intro hAll
      have h := hAll (stdStruct A (fun _ => False)) hStd (fun _ => (stdStruct A (fun _ => False)).zero)
      dsimp only [Sat] at h
      rw [evalTerm_numeral, evalNum_std] at h
      exact h

/-! ## Section 4: Part (3) Every Finite Subset of `ℕ` is Inductively Self-Defining -/

private def memNatDec : Nat → List Nat → Bool
  | _, [] => false
  | n, a :: L => (n == a) || memNatDec n L

private lemma memNatDec_true_iff (n : Nat) (L : List Nat) :
    memNatDec n L = true ↔ n ∈ L := by
  induction L with
  | nil => exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
  | cons a L ih =>
    dsimp only [memNatDec]
    cases heq : (n == a) with
    | true =>
      have hna : n = a := beq_iff_eq.mp heq
      subst hna
      exact ⟨fun _ => List.mem_cons_self, fun _ => rfl⟩
    | false =>
      have hne : n ≠ a := fun h => by subst h; rw [beq_self_eq_true] at heq; exact Bool.noConfusion heq
      exact ⟨fun h => List.mem_cons_of_mem a (ih.mp h),
             fun h => by
               rcases List.mem_cons.mp h with rfl | h2
               · exact absurd rfl hne
               · exact ih.mpr h2⟩

private def listBound : List Nat → Nat
  | [] => 0
  | a :: L => Nat.max (a + 1) (listBound L)

private lemma lt_listBound {L : List Nat} {n : Nat} (hn : n ∈ L) : n < listBound L := by
  induction L with
  | nil => cases hn
  | cons a L ih =>
    dsimp only [listBound]
    rcases List.mem_cons.mp hn with rfl | h
    · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (ih h) (Nat.le_max_right _ _)

private def finiteBelowAxioms (L : List Nat) : Nat → List Formula
  | 0 => []
  | k + 1 =>
    (if memNatDec k L then .atomU (numeral k) else .not (.atomU (numeral k))) ::
      finiteBelowAxioms L k

private def finiteTheory (L : List Nat) : List Formula :=
  baseAddAxioms ++
  (.all (.imp (fLe (numeral (listBound L)) (.var 0)) (.not (.atomU (.var 0))))) ::
  finiteBelowAxioms L (listBound L)

private lemma finiteBelow_usesOnlyU (L : List Nat) (b : Nat) :
    ∀ φ ∈ finiteBelowAxioms L b, UsesOnlyU φ := by
  induction b with
  | zero => intro φ h; cases h
  | succ k ih =>
    intro φ h
    rcases List.mem_cons.mp h with rfl | hrest
    · split <;> trivial
    · exact ih φ hrest

private lemma finiteBelow_std (L : List Nat) (b : Nat) :
    Models (finiteBelowAxioms L b) (stdStruct (fun n => n ∈ L) (fun _ => False)) := by
  induction b with
  | zero => intro φ h; cases h
  | succ k ih =>
    intro φ h ρ
    rcases List.mem_cons.mp h with rfl | hrest
    · cases hdec : memNatDec k L
      · simp only [Bool.false_eq_true, ↓reduceIte, Sat]
        rw [evalTerm_numeral, evalNum_std]
        intro hmem
        have := (memNatDec_true_iff k L).mpr hmem
        rw [hdec] at this
        cases this
      · simp only [↓reduceIte, Sat]
        rw [evalTerm_numeral, evalNum_std]
        exact (memNatDec_true_iff k L).mp hdec
    · exact ih φ hrest ρ

private lemma finiteBelow_dec (L : List Nat) (b : Nat) (M : AddUVStruct)
    (hM : Models (finiteBelowAxioms L b) M) :
    ∀ k < b, (k ∈ L → M.U (evalNum M k)) ∧ (k ∉ L → ¬ M.U (evalNum M k)) := by
  induction b with
  | zero => intro k hk; omega
  | succ m ih =>
    intro k hk
    have hhead := hM _ (List.mem_cons_self) (fun _ => M.zero)
    have htail : Models (finiteBelowAxioms L m) M :=
      fun φ hφ => hM φ (List.mem_cons_of_mem _ hφ)
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with
    | inl hlt => exact ih htail k hlt
    | inr heq =>
      subst heq
      cases hdec : memNatDec k L
      · simp only [hdec, Bool.false_eq_true, ↓reduceIte, Sat] at hhead
        rw [evalTerm_numeral] at hhead
        refine ⟨fun hmem => ?_, fun _ => hhead⟩
        have := (memNatDec_true_iff k L).mpr hmem
        rw [hdec] at this; cases this
      · simp only [hdec, ↓reduceIte, Sat] at hhead
        rw [evalTerm_numeral] at hhead
        refine ⟨fun _ => hhead, fun hnmem => ?_⟩
        exact absurd ((memNatDec_true_iff k L).mp hdec) hnmem

private lemma finiteBelow_decV (L : List Nat) (b : Nat) (M : AddUVStruct)
    (hM : Models ((finiteBelowAxioms L b).map swapUV) M) :
    ∀ k < b, (k ∈ L → M.V (evalNum M k)) ∧ (k ∉ L → ¬ M.V (evalNum M k)) := by
  induction b with
  | zero => intro k hk; omega
  | succ m ih =>
    intro k hk
    have hhead := hM _ (List.mem_cons_self) (fun _ => M.zero)
    have htail : Models ((finiteBelowAxioms L m).map swapUV) M :=
      fun φ hφ => hM φ (List.mem_cons_of_mem _ hφ)
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with
    | inl hlt => exact ih htail k hlt
    | inr heq =>
      subst heq
      cases hdec : memNatDec k L
      · simp only [hdec, Bool.false_eq_true, ↓reduceIte, swapUV, Sat] at hhead
        rw [evalTerm_numeral] at hhead
        refine ⟨fun hmem => ?_, fun _ => hhead⟩
        have := (memNatDec_true_iff k L).mpr hmem
        rw [hdec] at this; cases this
      · simp only [hdec, ↓reduceIte, swapUV, Sat] at hhead
        rw [evalTerm_numeral] at hhead
        refine ⟨fun _ => hhead, fun hnmem => ?_⟩
        exact absurd ((memNatDec_true_iff k L).mp hdec) hnmem

private theorem finite_isIndSelfDef (L : List Nat) :
    IsInductivelySelfDefining (fun n => n ∈ L) := by
  refine ⟨finiteTheory L, mk_indSelfDefWitness (fun n => n ∈ L) (finiteTheory L) ?_ ?_ ?_ ?_ ?_⟩
  · intro φ hφ
    rcases List.mem_append.mp hφ with h1 | h2
    · exact baseAddAxioms_usesOnlyU φ h1
    · rcases List.mem_cons.mp h2 with rfl | h3
      · trivial
      · exact finiteBelow_usesOnlyU L (listBound L) φ h3
  · dsimp only [finiteTheory]; rw [models_append]
    refine ⟨baseAddAxioms_std _ _, ?_⟩
    intro φ hφ ρ
    rcases List.mem_cons.mp hφ with rfl | h3
    · intro (x : Nat) hx
      rw [sat_fLe] at hx
      dsimp only [evalTerm, consEnv, mLe] at hx
      rw [evalTerm_numeral, evalNum_std] at hx
      rcases hx with ⟨(d : Nat), hd⟩
      change listBound L + d = x at hd
      intro hmem
      dsimp only [Sat, evalTerm, consEnv] at hmem
      have hlt := lt_listBound hmem
      omega
    · exact finiteBelow_std L (listBound L) φ h3 ρ
  · intro n hn M hM
    rcases models_append.mp hM with ⟨_, hrest⟩
    have hbel : Models (finiteBelowAxioms L (listBound L)) M :=
      fun φ hφ => hrest φ (List.mem_cons_of_mem _ hφ)
    exact (finiteBelow_dec L (listBound L) M hbel n (lt_listBound hn)).1 hn
  · intro n hn M hM
    rcases models_append.mp hM with ⟨hbase, hrest⟩
    have B := baseAdd_of_models hbase
    cases Nat.lt_or_ge n (listBound L) with
    | inl hlt =>
      have hbel : Models (finiteBelowAxioms L (listBound L)) M :=
        fun φ hφ => hrest φ (List.mem_cons_of_mem _ hφ)
      exact (finiteBelow_dec L (listBound L) M hbel n hlt).2 hn
    | inr hge =>
      have habove := hrest _ (List.mem_cons_self) (fun _ => M.zero) (evalNum M n)
      apply habove
      rw [sat_fLe]
      dsimp only [evalTerm, consEnv]
      rw [evalTerm_numeral]
      exact base_evalNum_le B hge
  · intro M hMU hMV _ x
    rcases models_append.mp hMU with ⟨hbase, hrestU⟩
    have B := baseAdd_of_models hbase
    have hrestV : Models ((.all (.imp (fLe (numeral (listBound L)) (.var 0)) (.not (.atomU (.var 0)))) ::
        finiteBelowAxioms L (listBound L)).map swapUV) M := by
      intro φ hφ
      rcases List.mem_map.mp hφ with ⟨ψ, hψ, rfl⟩
      exact hMV (swapUV ψ) (List.mem_map_of_mem (f := swapUV) (List.mem_append_right _ hψ))
    rcases B.order_total x (evalNum M (listBound L)) with hle | hge
    · rcases base_mLe_iff_lt_or_eq B hle with hlt | rfl
      · rcases base_mLt_evalNum_cases B (listBound L) x hlt with ⟨k, hk, rfl⟩
        have hbelU : Models (finiteBelowAxioms L (listBound L)) M :=
          fun φ hφ => hrestU φ (List.mem_cons_of_mem _ hφ)
        have hbelV : Models ((finiteBelowAxioms L (listBound L)).map swapUV) M :=
          fun φ hφ => hrestV φ (List.mem_cons_of_mem _ hφ)
        cases hdec : memNatDec k L
        · have hnmem : k ∉ L := fun hm => by
            have := (memNatDec_true_iff k L).mpr hm; rw [hdec] at this; cases this
          exact ⟨fun h => absurd h ((finiteBelow_dec L _ M hbelU k hk).2 hnmem),
                 fun h => absurd h ((finiteBelow_decV L _ M hbelV k hk).2 hnmem)⟩
        · have hmem : k ∈ L := (memNatDec_true_iff k L).mp hdec
          exact ⟨fun _ => (finiteBelow_decV L _ M hbelV k hk).1 hmem,
                 fun _ => (finiteBelow_dec L _ M hbelU k hk).1 hmem⟩
      · have hnotU : ¬ M.U (evalNum M (listBound L)) := by
          apply hrestU _ (List.mem_cons_self) (fun _ => M.zero) (evalNum M (listBound L))
          rw [sat_fLe]; dsimp only [evalTerm, consEnv]; rw [evalTerm_numeral]
          exact ⟨M.zero, B.add_zero _⟩
        have hnotV : ¬ M.V (evalNum M (listBound L)) := by
          have hv := hrestV _ (List.mem_cons_self) (fun _ => M.zero) (evalNum M (listBound L))
          apply hv
          dsimp only [swapUV, fLe, Sat, shiftTerm, evalTerm, consEnv]
          refine ⟨M.zero, ?_⟩
          rw [evalTerm_shift1, evalTerm_numeral, B.add_zero]
        exact ⟨fun h => absurd h hnotU, fun h => absurd h hnotV⟩
    · have hnotU : ¬ M.U x := by
        apply hrestU _ (List.mem_cons_self) (fun _ => M.zero) x
        rw [sat_fLe]; dsimp only [evalTerm, consEnv]; rw [evalTerm_numeral]
        exact hge
      have hnotV : ¬ M.V x := by
        have hv := hrestV _ (List.mem_cons_self) (fun _ => M.zero) x
        apply hv
        dsimp only [swapUV, fLe, Sat, shiftTerm, evalTerm, consEnv]
        rcases hge with ⟨d, hd⟩
        refine ⟨d, ?_⟩
        rw [evalTerm_shift1, evalTerm_numeral]
        exact hd
      exact ⟨fun h => absurd h hnotU, fun h => absurd h hnotV⟩

/-! ## Section 5: Part (4) Every Arithmetic Progression `{a + d * k}` (`d ≥ 1`) -/

private lemma sat_swap_fLt (M : AddUVStruct) (ρ : Nat → M.Carrier) (t₁ t₂ : Term) :
    Sat M ρ (swapUV (fLt t₁ t₂)) ↔ mLt M (evalTerm M ρ t₁) (evalTerm M ρ t₂) := by
  exact sat_fLt M ρ t₁ t₂

private def apTheory (a d : Nat) : List Formula :=
  baseAddAxioms ++
  [ -- belowZero: ∀ x, x < a → ¬ U(x)
    .all (.imp (fLt (.var 0) (numeral a)) (.not (.atomU (.var 0)))),
    -- startIn: U(a)
    .atomU (numeral a),
    -- stepAx: ∀ x, U(x) → U(x + d) ∧ ∀ z, (x < z ∧ z < x + d) → ¬ U(z)
    .all (.imp (.atomU (.var 0))
      (.and (.atomU (.add (.var 0) (numeral d)))
            (.all (.imp (.and (fLt (.var 1) (.var 0))
                              (fLt (.var 0) (.add (.var 1) (numeral d))))
                        (.not (.atomU (.var 0)))))))
  ]

private lemma apTheory_usesOnlyU (a d : Nat) : ∀ φ ∈ apTheory a d, UsesOnlyU φ := by
  intro φ hφ
  rcases List.mem_append.mp hφ with h1 | h2
  · exact baseAddAxioms_usesOnlyU φ h1
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
    rcases h2 with rfl | rfl | rfl <;> trivial

private lemma apTheory_extractU {a d : Nat} {M : AddUVStruct} (hM : Models (apTheory a d) M) :
    BaseAdd M ∧
    (∀ x, mLt M x (evalNum M a) → ¬ M.U x) ∧
    M.U (evalNum M a) ∧
    (∀ x, M.U x → M.U (M.add x (evalNum M d)) ∧
      ∀ z, mLt M x z → mLt M z (M.add x (evalNum M d)) → ¬ M.U z) := by
  rcases models_append.mp hM with ⟨hbase, hrest⟩
  refine ⟨baseAdd_of_models hbase, ?_, ?_, ?_⟩
  · intro x hx
    have h := hrest _ List.mem_cons_self (fun _ => M.zero) x
    apply h
    rw [sat_fLt]; dsimp only [evalTerm, consEnv]; rw [evalTerm_numeral]; exact hx
  · have h := hrest _ (List.mem_cons_of_mem _ List.mem_cons_self) (fun _ => M.zero)
    dsimp only [Sat] at h; rw [evalTerm_numeral] at h; exact h
  · intro x hx
    have h := hrest _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) (fun _ => M.zero) x hx
    rcases h with ⟨h1, h2⟩
    dsimp only [Sat, evalTerm, consEnv] at h1
    rw [evalTerm_numeral] at h1
    refine ⟨h1, fun z hxz hzd => ?_⟩
    apply h2 z
    constructor
    · rw [sat_fLt]; exact hxz
    · rw [sat_fLt]; dsimp only [evalTerm, consEnv]; rw [evalTerm_numeral]; exact hzd

private lemma apTheory_extractV {a d : Nat} {M : AddUVStruct}
    (hM : Models ((apTheory a d).map swapUV) M) :
    (∀ x, mLt M x (evalNum M a) → ¬ M.V x) ∧
    M.V (evalNum M a) ∧
    (∀ x, M.V x → M.V (M.add x (evalNum M d)) ∧
      ∀ z, mLt M x z → mLt M z (M.add x (evalNum M d)) → ¬ M.V z) := by
  have h1 := hM _ (List.mem_map_of_mem (f := swapUV) (List.mem_append_right _ (List.mem_cons_self))) (fun _ => M.zero)
  have h2 := hM _ (List.mem_map_of_mem (f := swapUV) (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self)))) (fun _ => M.zero)
  have h3 := hM _ (List.mem_map_of_mem (f := swapUV) (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))) (fun _ => M.zero)
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    apply h1 x
    rw [sat_swap_fLt]; dsimp only [evalTerm, consEnv]; rw [evalTerm_numeral]; exact hx
  · dsimp only [swapUV, Sat] at h2; rw [evalTerm_numeral] at h2; exact h2
  · intro x hx
    rcases h3 x hx with ⟨hs1, hs2⟩
    dsimp only [swapUV, Sat, evalTerm, consEnv] at hs1
    rw [evalTerm_numeral] at hs1
    refine ⟨hs1, fun z hxz hzd => ?_⟩
    apply hs2 z
    constructor
    · rw [sat_swap_fLt]; exact hxz
    · rw [sat_swap_fLt]; dsimp only [evalTerm, consEnv]; rw [evalTerm_numeral]; exact hzd

/-- Induction formula for arithmetic progressions:
`φ(n) := (∀ k < n, U(k) ↔ V(k)) ∧ (a < n → ∃ m < n, U(m) ∧ ∀ z, m < z < n → ¬ U(z))`. -/
private def apIndFormula (a : Nat) : Formula :=
  .and
    (.all (.imp (fLt (.var 0) (.var 1)) (fIff (.atomU (.var 0)) (.atomV (.var 0)))))
    (.imp (fLt (numeral a) (.var 0))
      (.ex (.and (fLt (.var 0) (.var 1))
        (.and (.atomU (.var 0))
              (.all (.imp (.and (fLt (.var 1) (.var 0)) (fLt (.var 0) (.var 2)))
                          (.not (.atomU (.var 0)))))))))

private lemma sat_apIndFormula (a : Nat) (M : AddUVStruct) (n : M.Carrier) (ρ : Nat → M.Carrier) :
    Sat M (consEnv n ρ) (apIndFormula a) ↔
      (∀ k, mLt M k n → (M.U k ↔ M.V k)) ∧
      (mLt M (evalNum M a) n →
        ∃ m, mLt M m n ∧ M.U m ∧ ∀ z, mLt M m z → mLt M z n → ¬ M.U z) := by
  dsimp only [apIndFormula, Sat, fIff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun k hk => ?_, fun ha => ?_⟩
    · have := h1 k ((sat_fLt M _ _ _).mpr hk)
      exact ⟨this.1, this.2⟩
    · have ha' : Sat M (consEnv n ρ) (fLt (numeral a) (.var 0)) := by
        rw [sat_fLt]; dsimp only [evalTerm, consEnv]; rw [evalTerm_numeral]; exact ha
      rcases h2 ha' with ⟨m, hm1, hm2, hm3⟩
      refine ⟨m, (sat_fLt M _ _ _).mp hm1, hm2, fun z h1z h2z => ?_⟩
      exact hm3 z ⟨(sat_fLt M _ _ _).mpr h1z, (sat_fLt M _ _ _).mpr h2z⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun k hk => ?_, fun ha => ?_⟩
    · have h := h1 k ((sat_fLt M _ _ _).mp hk)
      exact ⟨h.mp, h.mpr⟩
    · have ha' : mLt M (evalNum M a) n := by
        have := (sat_fLt M _ _ _).mp ha
        dsimp only [evalTerm, consEnv] at this
        rw [evalTerm_numeral] at this
        exact this
      rcases h2 ha' with ⟨m, hm1, hm2, hm3⟩
      refine ⟨m, (sat_fLt M _ _ _).mpr hm1, hm2, fun z ⟨hz1, hz2⟩ => ?_⟩
      exact hm3 z ((sat_fLt M _ _ _).mp hz1) ((sat_fLt M _ _ _).mp hz2)

private theorem arithProg_isIndSelfDef (a d : Nat) (hd : 1 ≤ d) :
    IsInductivelySelfDefining (fun n => ∃ k : Nat, n = a + d * k) := by
  refine ⟨apTheory a d, mk_indSelfDefWitness (fun n => ∃ k : Nat, n = a + d * k) (apTheory a d)
    (apTheory_usesOnlyU a d) ?_ ?_ ?_ ?_⟩
  · -- Standard model
    dsimp only [apTheory]; rw [models_append]
    refine ⟨baseAddAxioms_std _ _, ?_⟩
    intro φ hφ ρ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl | rfl
    · intro (x : Nat) hx
      rw [sat_fLt] at hx
      dsimp only [evalTerm, consEnv, mLt] at hx
      rw [evalTerm_numeral, evalNum_std] at hx
      rcases hx with ⟨(t : Nat), ht⟩
      change x + (t + 1) = a at ht
      rintro ⟨k, rfl⟩
      omega
    · dsimp only [Sat]
      rw [evalTerm_numeral, evalNum_std]
      exact ⟨0, by omega⟩
    · intro (x : Nat) hx
      dsimp only [Sat, evalTerm, consEnv] at hx ⊢
      rcases hx with ⟨k, rfl⟩
      rw [evalTerm_numeral, evalNum_std]
      refine ⟨⟨k + 1, by rw [Nat.mul_succ]; change a + d * k + d = a + (d * k + d); omega⟩, ?_⟩
      intro (z : Nat) ⟨hz1, hz2⟩
      rw [sat_fLt] at hz1 hz2
      dsimp only [evalTerm, consEnv, mLt] at hz1 hz2
      rw [evalTerm_numeral, evalNum_std] at hz2
      rcases hz1 with ⟨(t1 : Nat), ht1⟩
      rcases hz2 with ⟨(t2 : Nat), ht2⟩
      change a + d * k + (t1 + 1) = z at ht1
      change z + (t2 + 1) = a + d * k + d at ht2
      rintro ⟨j, rfl⟩
      have hlt1 : k < j := by
        cases Nat.lt_or_ge k j with
        | inl h => exact h
        | inr h =>
          have hmul : d * j ≤ d * k := Nat.mul_le_mul_left d h
          omega
      have hge1 : k + 1 ≤ j := hlt1
      have hmul2 : d * (k + 1) ≤ d * j := Nat.mul_le_mul_left d hge1
      rw [Nat.mul_succ] at hmul2
      omega
  · -- Numeral positive decision
    intro n hn M hM
    rcases hn with ⟨k, rfl⟩
    rcases apTheory_extractU hM with ⟨B, _, hstart, hstep⟩
    induction k with
    | zero =>
      have h0 : a + d * 0 = a := by omega
      rw [h0]; exact hstart
    | succ k ih =>
      have h1 : a + d * (k + 1) = (a + d * k) + d := by rw [Nat.mul_succ]; omega
      rw [h1, ← base_evalNum_add B]
      exact (hstep _ ih).1
  · -- Numeral negative decision
    intro n hn M hM
    rcases apTheory_extractU hM with ⟨B, hbelow, hstart, hstep⟩
    have hchain : ∀ k : Nat, M.U (evalNum M (a + d * k)) ∧
        ∀ z : M.Carrier, mLt M (evalNum M (a + d * k)) z →
          mLt M z (evalNum M (a + d * (k + 1))) → ¬ M.U z := by
      intro k
      induction k with
      | zero =>
        have h0 : a + d * 0 = a := by omega
        have h1 : a + d * 1 = a + d := by omega
        rw [h0, h1, ← base_evalNum_add B]
        exact ⟨hstart, (hstep _ hstart).2⟩
      | succ k ih =>
        have h1 : a + d * (k + 1) = (a + d * k) + d := by rw [Nat.mul_succ]; omega
        have h2 : a + d * (k + 1 + 1) = (a + d * (k + 1)) + d := by rw [Nat.mul_succ]; omega
        have hu : M.U (evalNum M (a + d * (k + 1))) := by
          rw [h1, ← base_evalNum_add B]; exact (hstep _ ih.1).1
        rw [h2, ← base_evalNum_add B (a + d * (k + 1)) d]
        exact ⟨hu, (hstep _ hu).2⟩
    cases Nat.lt_or_ge n a with
    | inl hlt => exact hbelow _ (base_evalNum_lt B hlt)
    | inr hge =>
      let k := (n - a) / d
      let r := (n - a) % d
      have hdiv : d * k + r = n - a := Nat.div_add_mod (n - a) d
      have hrlt : r < d := Nat.mod_lt (n - a) (by omega)
      have hrpos : 0 < r := by
        cases Nat.eq_zero_or_pos r with
        | inl hr0 =>
          exfalso; apply hn; refine ⟨k, ?_⟩; omega
        | inr hrp => exact hrp
      have hlt1 : a + d * k < n := by omega
      have hlt2 : n < a + d * (k + 1) := by rw [Nat.mul_succ]; omega
      exact (hchain k).2 (evalNum M n) (base_evalNum_lt B hlt1) (base_evalNum_lt B hlt2)
  · -- Inductive uniqueness in arbitrary models of S⋆
    intro M hMU hMV hInd
    rcases apTheory_extractU hMU with ⟨B, hbelowU, hstartU, hstepU⟩
    rcases apTheory_extractV hMV with ⟨hbelowV, hstartV, hstepV⟩
    have hd_pos : mLt M M.zero (evalNum M d) := base_evalNum_lt B (a := 0) hd
    have hadd_d_gt : ∀ m : M.Carrier, mLt M m (M.add m (evalNum M d)) := by
      intro m
      rcases hd_pos with ⟨d', hd'⟩
      rw [base_zero_add B] at hd'
      exact ⟨d', by rw [← hd']⟩
    have hAll : ∀ n : M.Carrier, Sat M (consEnv n (fun _ => M.zero)) (apIndFormula a) := by
      apply hInd (apIndFormula a) (fun _ => M.zero)
      · rw [sat_apIndFormula]
        exact ⟨fun k hk => absurd hk (base_not_mLt_zero B k),
               fun ha => absurd ha (base_not_mLt_zero B _)⟩
      · intro n ihn
        rw [sat_apIndFormula] at ihn ⊢
        rcases ihn with ⟨hEq, hMax⟩
        have hstepUV : (M.U n ↔ M.V n) ∧
            (mLt M (evalNum M a) (M.add n M.one) →
              ∃ m, mLt M m (M.add n M.one) ∧ M.U m ∧
                ∀ z, mLt M m z → mLt M z (M.add n M.one) → ¬ M.U z) := by
          rcases B.order_total n (evalNum M a) with hle | hge
          · rcases base_mLe_iff_lt_or_eq B hle with hlt | rfl
            · refine ⟨⟨fun h => absurd h (hbelowU n hlt), fun h => absurd h (hbelowV n hlt)⟩, ?_⟩
              intro ha1
              have hle2 := (base_mLt_succ_iff_le B (evalNum M a) n).mp ha1
              exact absurd (base_mLt_of_lt_of_le B hlt hle2) (base_mLt_irrefl B n)
            · refine ⟨⟨fun _ => hstartV, fun _ => hstartU⟩, fun _ => ?_⟩
              exact ⟨evalNum M a, base_mLt_self_succ B _, hstartU,
                     fun z h1 h2 => absurd ⟨h1, h2⟩ (base_not_between_succ B _ z)⟩
          · rcases base_mLe_iff_lt_or_eq B hge with hlt | hEqA
            · rcases hMax hlt with ⟨m, hmn, hmU, hgap⟩
              have hmV : M.V m := (hEq m hmn).mp hmU
              rcases hstepU m hmU with ⟨hmdU, hgapU⟩
              rcases hstepV m hmV with ⟨hmdV, hgapV⟩
              have hn_le_md : mLe M n (M.add m (evalNum M d)) := by
                rcases B.order_total n (M.add m (evalNum M d)) with h1 | h2
                · exact h1
                · rcases base_mLe_iff_lt_or_eq B h2 with hmd_lt | hmd_eq
                  · exact absurd hmdU (hgap _ (hadd_d_gt m) hmd_lt)
                  · exact ⟨M.zero, by rw [B.add_zero, hmd_eq]⟩
              rcases base_mLe_iff_lt_or_eq B hn_le_md with hn_lt | rfl
              · refine ⟨⟨fun h => absurd h (hgapU n hmn hn_lt),
                         fun h => absurd h (hgapV n hmn hn_lt)⟩, fun _ => ?_⟩
                refine ⟨m, base_mLt_trans B hmn (base_mLt_self_succ B n), hmU, fun z hmz hzn1 => ?_⟩
                have hzn := (base_mLt_succ_iff_le B z n).mp hzn1
                rcases base_mLe_iff_lt_or_eq B hzn with hltz | rfl
                · exact hgap z hmz hltz
                · exact hgapU _ hmn hn_lt
              · refine ⟨⟨fun _ => hmdV, fun _ => hmdU⟩, fun _ => ?_⟩
                exact ⟨M.add m (evalNum M d), base_mLt_self_succ B _, hmdU,
                       fun z h1 h2 => absurd ⟨h1, h2⟩ (base_not_between_succ B _ z)⟩
            · rw [← hEqA]
              refine ⟨⟨fun _ => hstartV, fun _ => hstartU⟩, fun _ => ?_⟩
              exact ⟨evalNum M a, base_mLt_self_succ B _, hstartU,
                     fun z h1 h2 => absurd ⟨h1, h2⟩ (base_not_between_succ B _ z)⟩
        refine ⟨fun k hk => ?_, hstepUV.2⟩
        have hle := (base_mLt_succ_iff_le B k n).mp hk
        rcases base_mLe_iff_lt_or_eq B hle with hlt | rfl
        · exact hEq k hlt
        · exact hstepUV.1
    intro x
    have h := (sat_apIndFormula a M (M.add x M.one) (fun _ => M.zero)).mp (hAll (M.add x M.one))
    exact h.1 x (base_mLt_self_succ B x)

/-! ## Section 6: Part (5) Powers of Two `{2^k}` is Inductively Self-Defining -/

private def pow2Theory : List Formula :=
  baseAddAxioms ++
  [ -- zeroNotIn: ¬ U(0)
    .not (.atomU .zero),
    -- oneIn: U(1)
    .atomU .one,
    -- stepAx: ∀ x, U(x) → U(x + x) ∧ ∀ z, (x < z ∧ z < x + x) → ¬ U(z)
    .all (.imp (.atomU (.var 0))
      (.and (.atomU (.add (.var 0) (.var 0)))
            (.all (.imp (.and (fLt (.var 1) (.var 0))
                              (fLt (.var 0) (.add (.var 1) (.var 1))))
                        (.not (.atomU (.var 0)))))))
  ]

private lemma pow2Theory_usesOnlyU : ∀ φ ∈ pow2Theory, UsesOnlyU φ := by
  intro φ hφ
  rcases List.mem_append.mp hφ with h1 | h2
  · exact baseAddAxioms_usesOnlyU φ h1
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
    rcases h2 with rfl | rfl | rfl <;> trivial

private lemma pow2Theory_extractU {M : AddUVStruct} (hM : Models pow2Theory M) :
    BaseAdd M ∧
    ¬ M.U M.zero ∧
    M.U M.one ∧
    (∀ x, M.U x → M.U (M.add x x) ∧
      ∀ z, mLt M x z → mLt M z (M.add x x) → ¬ M.U z) := by
  rcases models_append.mp hM with ⟨hbase, hrest⟩
  refine ⟨baseAdd_of_models hbase,
          hrest _ List.mem_cons_self (fun _ => M.zero),
          hrest _ (List.mem_cons_of_mem _ List.mem_cons_self) (fun _ => M.zero),
          fun x hx => ?_⟩
  rcases hrest _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) (fun _ => M.zero) x hx with ⟨h1, h2⟩
  refine ⟨h1, fun z h1z h2z => h2 z ⟨(sat_fLt M _ _ _).mpr h1z, (sat_fLt M _ _ _).mpr h2z⟩⟩

private lemma pow2Theory_extractV {M : AddUVStruct} (hM : Models (pow2Theory.map swapUV) M) :
    ¬ M.V M.zero ∧
    M.V M.one ∧
    (∀ x, M.V x → M.V (M.add x x) ∧
      ∀ z, mLt M x z → mLt M z (M.add x x) → ¬ M.V z) := by
  have h0 := hM _ (List.mem_map_of_mem (f := swapUV) (List.mem_append_right _ (List.mem_cons_self))) (fun _ => M.zero)
  have h1 := hM _ (List.mem_map_of_mem (f := swapUV) (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self)))) (fun _ => M.zero)
  have h2 := hM _ (List.mem_map_of_mem (f := swapUV) (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))) (fun _ => M.zero)
  refine ⟨h0, h1, fun x hx => ?_⟩
  rcases h2 x hx with ⟨hs1, hs2⟩
  refine ⟨hs1, fun z h1z h2z => hs2 z ⟨(sat_swap_fLt M _ _ _).mpr h1z, (sat_swap_fLt M _ _ _).mpr h2z⟩⟩

private lemma pow2_pos (k : Nat) : 0 < 2 ^ k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih => rw [Nat.pow_succ]; omega

private lemma pow2_bracket (n : Nat) (hn : 1 ≤ n) :
    ∃ k : Nat, 2 ^ k ≤ n ∧ n < 2 ^ (k + 1) := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => exact ⟨0, by decide, by decide⟩
    | succ m' =>
      rcases ih (by omega) with ⟨k, hle, hlt⟩
      cases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hlt) with
      | inl hlt2 => exact ⟨k, by omega, hlt2⟩
      | inr heq =>
        refine ⟨k + 1, by omega, ?_⟩
        rw [Nat.pow_succ]
        have hpos : 0 < 2 ^ (k + 1) := pow2_pos _
        omega

private lemma pow2_mono_lt {a b : Nat} (h : a < b) : 2 ^ a < 2 ^ b := by
  induction b with
  | zero => omega
  | succ b ih =>
    rw [Nat.pow_succ]
    have hpos : 0 < 2 ^ b := pow2_pos _
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with
    | inl hlt => have := ih hlt; omega
    | inr heq => subst heq; omega

private theorem pow2_isIndSelfDef :
    IsInductivelySelfDefining (fun n => ∃ k : Nat, n = 2 ^ k) := by
  refine ⟨pow2Theory, mk_indSelfDefWitness (fun n => ∃ k : Nat, n = 2 ^ k) pow2Theory
    pow2Theory_usesOnlyU ?_ ?_ ?_ ?_⟩
  · -- Standard model
    dsimp only [pow2Theory]; rw [models_append]
    refine ⟨baseAddAxioms_std _ _, ?_⟩
    intro φ hφ ρ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl | rfl
    · rintro ⟨k, hk⟩
      change 0 = 2 ^ k at hk
      have hpos : 0 < 2 ^ k := pow2_pos _
      omega
    · exact ⟨0, rfl⟩
    · intro (x : Nat) hx
      dsimp only [Sat, evalTerm, consEnv] at hx ⊢
      rcases hx with ⟨k, rfl⟩
      refine ⟨⟨k + 1, by rw [Nat.pow_succ]; change 2 ^ k + 2 ^ k = 2 ^ k * 2; omega⟩, ?_⟩
      intro (z : Nat) ⟨hz1, hz2⟩
      rw [sat_fLt] at hz1 hz2
      dsimp only [evalTerm, consEnv, mLt] at hz1 hz2
      rcases hz1 with ⟨(t1 : Nat), ht1⟩
      rcases hz2 with ⟨(t2 : Nat), ht2⟩
      change 2 ^ k + (t1 + 1) = z at ht1
      change z + (t2 + 1) = 2 ^ k + 2 ^ k at ht2
      rintro ⟨j, rfl⟩
      have hkj : k < j := by
        cases Nat.lt_or_ge k j with
        | inl h => exact h
        | inr h =>
          cases Nat.lt_or_eq_of_le h with
          | inl hlt => have := pow2_mono_lt hlt; omega
          | inr heq => subst heq; omega
      have hj1 : k + 1 ≤ j := hkj
      have hle : 2 ^ (k + 1) ≤ 2 ^ j := by
        cases Nat.lt_or_eq_of_le hj1 with
        | inl hlt => exact Nat.le_of_lt (pow2_mono_lt hlt)
        | inr heq => subst heq; exact Nat.le_refl _
      rw [Nat.pow_succ] at hle
      omega
  · -- Numeral positive decision
    intro n hn M hM
    rcases hn with ⟨k, rfl⟩
    rcases pow2Theory_extractU hM with ⟨B, _, h1, hstep⟩
    induction k with
    | zero =>
      dsimp only [Nat.pow_zero, evalNum]
      rw [base_zero_add B]; exact h1
    | succ k ih =>
      have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
      rw [h2, ← base_evalNum_add B]
      exact (hstep _ ih).1
  · -- Numeral negative decision
    intro n hn M hM
    rcases pow2Theory_extractU hM with ⟨B, h0, h1, hstep⟩
    have hchain : ∀ k : Nat, M.U (evalNum M (2 ^ k)) ∧
        ∀ z : M.Carrier, mLt M (evalNum M (2 ^ k)) z →
          mLt M z (evalNum M (2 ^ (k + 1))) → ¬ M.U z := by
      intro k
      induction k with
      | zero =>
        have h1' : evalNum M (2 ^ 0) = M.one := by dsimp only [Nat.pow_zero, evalNum]; exact base_zero_add B _
        have h2' : evalNum M (2 ^ 1) = M.add M.one M.one := by
          have : 2 ^ 1 = 1 + 1 := rfl
          rw [this, ← base_evalNum_add B]
          have h10 : evalNum M 1 = M.one := by dsimp only [evalNum]; exact base_zero_add B _
          rw [h10]
        rw [h1', h2']
        exact ⟨h1, (hstep M.one h1).2⟩
      | succ k ih =>
        have h2a : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
        have h2b : 2 ^ (k + 1 + 1) = 2 ^ (k + 1) + 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
        have hu : M.U (evalNum M (2 ^ (k + 1))) := by
          rw [h2a, ← base_evalNum_add B]; exact (hstep _ ih.1).1
        rw [h2b, ← base_evalNum_add B]
        exact ⟨hu, (hstep _ hu).2⟩
    cases n with
    | zero => exact h0
    | succ n' =>
      rcases pow2_bracket (n' + 1) (by omega) with ⟨k, hle, hlt⟩
      have hstrict : 2 ^ k < n' + 1 := by
        cases Nat.lt_or_eq_of_le hle with
        | inl h => exact h
        | inr heq => exact absurd ⟨k, heq.symm⟩ hn
      exact (hchain k).2 (evalNum M (n' + 1)) (base_evalNum_lt B hstrict) (base_evalNum_lt B hlt)
  · -- Inductive uniqueness in arbitrary models of S⋆ (reusing apIndFormula 1!)
    intro M hMU hMV hInd
    rcases pow2Theory_extractU hMU with ⟨B, h0U, h1U, hstepU⟩
    rcases pow2Theory_extractV hMV with ⟨h0V, h1V, hstepV⟩
    have hone_eq : evalNum M 1 = M.one := base_zero_add B M.one
    have hAll : ∀ n : M.Carrier, Sat M (consEnv n (fun _ => M.zero)) (apIndFormula 1) := by
      apply hInd (apIndFormula 1) (fun _ => M.zero)
      · rw [sat_apIndFormula]
        exact ⟨fun k hk => absurd hk (base_not_mLt_zero B k),
               fun ha => absurd ha (base_not_mLt_zero B _)⟩
      · intro n ihn
        rw [sat_apIndFormula] at ihn ⊢
        rcases ihn with ⟨hEq, hMax⟩
        have hstepUV : (M.U n ↔ M.V n) ∧
            (mLt M (evalNum M 1) (M.add n M.one) →
              ∃ m, mLt M m (M.add n M.one) ∧ M.U m ∧
                ∀ z, mLt M m z → mLt M z (M.add n M.one) → ¬ M.U z) := by
          rcases B.zero_or_succ n with rfl | ⟨n', rfl⟩
          · refine ⟨⟨fun h => absurd h h0U, fun h => absurd h h0V⟩, fun h1 => ?_⟩
            rw [hone_eq, base_zero_add B] at h1
            exact absurd h1 (base_mLt_irrefl B M.one)
          · rcases B.zero_or_succ n' with rfl | ⟨n'', rfl⟩
            · rw [base_zero_add B]
              refine ⟨⟨fun _ => h1V, fun _ => h1U⟩, fun _ => ?_⟩
              exact ⟨M.one, base_mLt_self_succ B M.one, h1U,
                     fun z h1 h2 => absurd ⟨h1, h2⟩ (base_not_between_succ B M.one z)⟩
            · have h1lt : mLt M (evalNum M 1) (M.add (M.add n'' M.one) M.one) := by
                rw [hone_eq]
                refine ⟨n'', ?_⟩
                rw [B.add_comm M.one, B.add_assoc, B.add_comm M.one M.one]
              rcases hMax h1lt with ⟨m, hmn, hmU, hgap⟩
              have hmV : M.V m := (hEq m hmn).mp hmU
              rcases hstepU m hmU with ⟨hmmU, hgapU⟩
              rcases hstepV m hmV with ⟨hmmV, hgapV⟩
              have hm_pos : mLt M m (M.add m m) := by
                rcases B.zero_or_succ m with rfl | ⟨m', rfl⟩
                · exact absurd hmU h0U
                · exact ⟨m', rfl⟩
              have hn_le : mLe M (M.add (M.add n'' M.one) M.one) (M.add m m) := by
                rcases B.order_total (M.add (M.add n'' M.one) M.one) (M.add m m) with h1 | h2
                · exact h1
                · rcases base_mLe_iff_lt_or_eq B h2 with hlt | heq
                  · exact absurd hmmU (hgap _ hm_pos hlt)
                  · exact ⟨M.zero, by rw [B.add_zero, heq]⟩
              rcases base_mLe_iff_lt_or_eq B hn_le with hn_lt | hn_eq
              · refine ⟨⟨fun h => absurd h (hgapU _ hmn hn_lt),
                         fun h => absurd h (hgapV _ hmn hn_lt)⟩, fun _ => ?_⟩
                refine ⟨m, base_mLt_trans B hmn (base_mLt_self_succ B _), hmU, fun z hmz hzn1 => ?_⟩
                have hzn := (base_mLt_succ_iff_le B z _).mp hzn1
                rcases base_mLe_iff_lt_or_eq B hzn with hltz | rfl
                · exact hgap z hmz hltz
                · exact hgapU _ hmn hn_lt
              · rw [hn_eq]
                refine ⟨⟨fun _ => hmmV, fun _ => hmmU⟩, fun _ => ?_⟩
                exact ⟨M.add m m, base_mLt_self_succ B _, hmmU,
                       fun z h1 h2 => absurd ⟨h1, h2⟩ (base_not_between_succ B _ z)⟩
        refine ⟨fun k hk => ?_, hstepUV.2⟩
        have hle := (base_mLt_succ_iff_le B k n).mp hk
        rcases base_mLe_iff_lt_or_eq B hle with hlt | rfl
        · exact hEq k hlt
        · exact hstepUV.1
    intro x
    have h := (sat_apIndFormula 1 M (M.add x M.one) (fun _ => M.zero)).mp (hAll (M.add x M.one))
    exact h.1 x (base_mLt_self_succ B x)

/-! ## Section 7: Part (6) Perfect Squares `{k^2}` (Noah Schweber's Canonical Example) -/

/-- Finite `{0, 1, +, U}`-theory for perfect squares `{k^2 : k ∈ ℕ}`:
- `0 ∈ U`, `1 ∈ U`;
- If `0 < d`, `x ∈ U`, `x + d ∈ U`, and no `z ∈ (x, x + d)` is in `U`, then
  `x + d + d + 2 ∈ U` and no `z ∈ (x + d, x + d + d + 2)` is in `U`. -/
private def sqTheory : List Formula :=
  baseAddAxioms ++
  [ .atomU .zero,
    .atomU .one,
    .all (.all (.imp
      (.and (fLt .zero (.var 0))
        (.and (.atomU (.var 1))
          (.and (.atomU (.add (.var 1) (.var 0)))
                (.all (.imp (.and (fLt (.var 2) (.var 0))
                                  (fLt (.var 0) (.add (.var 2) (.var 1))))
                            (.not (.atomU (.var 0))))))))
      (.and (.atomU (.add (.add (.add (.var 1) (.var 0)) (.var 0)) (numeral 2)))
            (.all (.imp (.and (fLt (.add (.var 2) (.var 1)) (.var 0))
                              (fLt (.var 0) (.add (.add (.add (.var 2) (.var 1)) (.var 1)) (numeral 2))))
                        (.not (.atomU (.var 0))))))))
  ]

private lemma sqTheory_usesOnlyU : ∀ φ ∈ sqTheory, UsesOnlyU φ := by
  intro φ hφ
  rcases List.mem_append.mp hφ with h1 | h2
  · exact baseAddAxioms_usesOnlyU φ h1
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
    rcases h2 with rfl | rfl | rfl <;> trivial

private lemma sqTheory_extractU {M : AddUVStruct} (hM : Models sqTheory M) :
    BaseAdd M ∧
    M.U M.zero ∧
    M.U M.one ∧
    (∀ x d : M.Carrier,
      mLt M M.zero d →
      M.U x →
      M.U (M.add x d) →
      (∀ z, mLt M x z → mLt M z (M.add x d) → ¬ M.U z) →
      M.U (M.add (M.add (M.add x d) d) (evalNum M 2)) ∧
      (∀ z, mLt M (M.add x d) z → mLt M z (M.add (M.add (M.add x d) d) (evalNum M 2)) → ¬ M.U z)) := by
  rcases models_append.mp hM with ⟨hbase, hrest⟩
  refine ⟨baseAdd_of_models hbase,
          hrest _ List.mem_cons_self (fun _ => M.zero),
          hrest _ (List.mem_cons_of_mem _ List.mem_cons_self) (fun _ => M.zero),
          fun x d hd hx hxd hgap => ?_⟩
  have h := hrest _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) (fun _ => M.zero) x d
    ⟨(sat_fLt M _ _ _).mpr hd, hx, hxd,
     fun z ⟨h1z, h2z⟩ => hgap z ((sat_fLt M _ _ _).mp h1z) ((sat_fLt M _ _ _).mp h2z)⟩
  rcases h with ⟨hnext, hgap2⟩
  dsimp only [Sat, evalTerm, consEnv] at hnext
  rw [evalTerm_numeral] at hnext
  refine ⟨hnext, fun z h1z h2z => ?_⟩
  apply hgap2 z
  constructor
  · rw [sat_fLt]; exact h1z
  · rw [sat_fLt]; dsimp only [evalTerm, consEnv]; rw [evalTerm_numeral]; exact h2z

private lemma sqTheory_extractV {M : AddUVStruct} (hM : Models (sqTheory.map swapUV) M) :
    M.V M.zero ∧
    M.V M.one ∧
    (∀ x d : M.Carrier,
      mLt M M.zero d →
      M.V x →
      M.V (M.add x d) →
      (∀ z, mLt M x z → mLt M z (M.add x d) → ¬ M.V z) →
      M.V (M.add (M.add (M.add x d) d) (evalNum M 2)) ∧
      (∀ z, mLt M (M.add x d) z → mLt M z (M.add (M.add (M.add x d) d) (evalNum M 2)) → ¬ M.V z)) := by
  have h0 := hM _ (List.mem_map_of_mem (f := swapUV) (List.mem_append_right _ (List.mem_cons_self))) (fun _ => M.zero)
  have h1 := hM _ (List.mem_map_of_mem (f := swapUV) (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self)))) (fun _ => M.zero)
  have h2 := hM _ (List.mem_map_of_mem (f := swapUV) (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))) (fun _ => M.zero)
  refine ⟨h0, h1, fun x d hd hx hxd hgap => ?_⟩
  have h := h2 x d
    ⟨(sat_swap_fLt M _ _ _).mpr hd, hx, hxd,
     fun z ⟨h1z, h2z⟩ => hgap z ((sat_swap_fLt M _ _ _).mp h1z) ((sat_swap_fLt M _ _ _).mp h2z)⟩
  rcases h with ⟨hnext, hgap2⟩
  dsimp only [swapUV, Sat, evalTerm, consEnv] at hnext
  rw [evalTerm_numeral] at hnext
  refine ⟨hnext, fun z h1z h2z => ?_⟩
  apply hgap2 z
  constructor
  · rw [sat_swap_fLt]; exact h1z
  · rw [sat_swap_fLt]; dsimp only [evalTerm, consEnv]; rw [evalTerm_numeral]; exact h2z

/-- Induction formula for perfect squares:
`φ(n) := (∀ k < n, U(k) ↔ V(k)) ∧
         (2 ≤ n → ∃ x d, 0 < d ∧ x + d < n ∧ U(x) ∧ U(x + d) ∧
           (∀ z, x < z < x + d → ¬ U(z)) ∧ (∀ z, x + d < z < n → ¬ U(z)))`. -/
private def sqIndFormula : Formula :=
  .and
    (.all (.imp (fLt (.var 0) (.var 1)) (fIff (.atomU (.var 0)) (.atomV (.var 0)))))
    (.imp (fLe (numeral 2) (.var 0))
      (.ex (.ex
        (.and (fLt .zero (.var 0))
          (.and (fLt (.add (.var 1) (.var 0)) (.var 2))
            (.and (.atomU (.var 1))
              (.and (.atomU (.add (.var 1) (.var 0)))
                (.and (.all (.imp (.and (fLt (.var 2) (.var 0))
                                        (fLt (.var 0) (.add (.var 2) (.var 1))))
                                  (.not (.atomU (.var 0)))))
                      (.all (.imp (.and (fLt (.add (.var 2) (.var 1)) (.var 0))
                                        (fLt (.var 0) (.var 3)))
                                  (.not (.atomU (.var 0)))))))))))))

private lemma sat_sqIndFormula (M : AddUVStruct) (n : M.Carrier) (ρ : Nat → M.Carrier) :
    Sat M (consEnv n ρ) sqIndFormula ↔
      (∀ k, mLt M k n → (M.U k ↔ M.V k)) ∧
      (mLe M (evalNum M 2) n →
        ∃ x d, mLt M M.zero d ∧ mLt M (M.add x d) n ∧ M.U x ∧ M.U (M.add x d) ∧
          (∀ z, mLt M x z → mLt M z (M.add x d) → ¬ M.U z) ∧
          (∀ z, mLt M (M.add x d) z → mLt M z n → ¬ M.U z)) := by
  dsimp only [sqIndFormula, Sat, fIff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun k hk => ?_, fun h2n => ?_⟩
    · have := h1 k ((sat_fLt M _ _ _).mpr hk)
      exact ⟨this.1, this.2⟩
    · have h2n' : Sat M (consEnv n ρ) (fLe (numeral 2) (.var 0)) := by
        rw [sat_fLe]; dsimp only [evalTerm, consEnv]; rw [evalTerm_numeral]; exact h2n
      rcases h2 h2n' with ⟨x, d, hd, hxdn, hx, hxd, hg1, hg2⟩
      refine ⟨x, d, (sat_fLt M _ _ _).mp hd, (sat_fLt M _ _ _).mp hxdn, hx, hxd,
              fun z h1z h2z => hg1 z ⟨(sat_fLt M _ _ _).mpr h1z, (sat_fLt M _ _ _).mpr h2z⟩,
              fun z h1z h2z => hg2 z ⟨(sat_fLt M _ _ _).mpr h1z, (sat_fLt M _ _ _).mpr h2z⟩⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun k hk => ?_, fun h2n => ?_⟩
    · have h := h1 k ((sat_fLt M _ _ _).mp hk)
      exact ⟨h.mp, h.mpr⟩
    · have h2n' : mLe M (evalNum M 2) n := by
        have := (sat_fLe M _ _ _).mp h2n
        dsimp only [evalTerm, consEnv] at this
        rw [evalTerm_numeral] at this
        exact this
      rcases h2 h2n' with ⟨x, d, hd, hxdn, hx, hxd, hg1, hg2⟩
      refine ⟨x, d, (sat_fLt M _ _ _).mpr hd, (sat_fLt M _ _ _).mpr hxdn, hx, hxd,
              fun z ⟨h1z, h2z⟩ => hg1 z ((sat_fLt M _ _ _).mp h1z) ((sat_fLt M _ _ _).mp h2z),
              fun z ⟨h1z, h2z⟩ => hg2 z ((sat_fLt M _ _ _).mp h1z) ((sat_fLt M _ _ _).mp h2z)⟩

private lemma sq_succ (k : Nat) : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega

private lemma sq_bracket (n : Nat) :
    ∃ k : Nat, k * k ≤ n ∧ n < (k + 1) * (k + 1) := by
  induction n with
  | zero => exact ⟨0, by decide, by decide⟩
  | succ m ih =>
    rcases ih with ⟨k, hle, hlt⟩
    cases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hlt) with
    | inl hlt2 => exact ⟨k, by omega, hlt2⟩
    | inr heq =>
      refine ⟨k + 1, by omega, ?_⟩
      have h1 := sq_succ (k + 1)
      omega

private lemma sq_mono_lt {a b : Nat} (h : a < b) : a * a < b * b := by
  have h1 : a * a ≤ a * b := Nat.mul_le_mul_left a (Nat.le_of_lt h)
  have h2 : a * b < b * b := Nat.mul_lt_mul_of_pos_right h (by omega)
  exact Nat.lt_of_le_of_lt h1 h2

private lemma sq_chain {M : AddUVStruct} (hM : Models sqTheory M) :
    ∀ k : Nat,
      M.U (evalNum M (k * k)) ∧
      M.U (evalNum M ((k + 1) * (k + 1))) ∧
      ∀ z : M.Carrier, mLt M (evalNum M (k * k)) z →
        mLt M z (evalNum M ((k + 1) * (k + 1))) → ¬ M.U z := by
  rcases sqTheory_extractU hM with ⟨B, h0, h1, hstep⟩
  intro k
  induction k with
  | zero =>
    have h00 : evalNum M (0 * 0) = M.zero := rfl
    have h11 : evalNum M (1 * 1) = M.one := base_zero_add B M.one
    rw [h00, h11]
    refine ⟨h0, h1, fun z h1z h2z => ?_⟩
    rw [← base_zero_add B M.one] at h2z
    exact absurd ⟨h1z, h2z⟩ (base_not_between_succ B M.zero z)
  | succ k ih =>
    rcases ih with ⟨hk, hk1, hgap⟩
    have hd_pos : mLt M M.zero (evalNum M (2 * k + 1)) := base_evalNum_lt B (a := 0) (by omega)
    have hxd_eq : M.add (evalNum M (k * k)) (evalNum M (2 * k + 1)) = evalNum M ((k + 1) * (k + 1)) := by
      rw [base_evalNum_add B]
      congr 1
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
    have hnext_eq :
        M.add (M.add (M.add (evalNum M (k * k)) (evalNum M (2 * k + 1))) (evalNum M (2 * k + 1)))
              (evalNum M 2) =
        evalNum M ((k + 1 + 1) * (k + 1 + 1)) := by
      rw [hxd_eq, base_evalNum_add B, base_evalNum_add B]
      congr 1
      rw [sq_succ (k + 1), sq_succ k]; omega
    have hres := hstep (evalNum M (k * k)) (evalNum M (2 * k + 1)) hd_pos hk
      (by rw [hxd_eq]; exact hk1)
      (by rw [hxd_eq]; exact hgap)
    rw [hnext_eq, hxd_eq] at hres
    exact ⟨hk1, hres.1, hres.2⟩

private theorem squares_isIndSelfDef :
    IsInductivelySelfDefining (fun n => ∃ k : Nat, n = k * k) := by
  refine ⟨sqTheory, mk_indSelfDefWitness (fun n => ∃ k : Nat, n = k * k) sqTheory
    sqTheory_usesOnlyU ?_ ?_ ?_ ?_⟩
  · -- Standard model
    dsimp only [sqTheory]; rw [models_append]
    refine ⟨baseAddAxioms_std _ _, ?_⟩
    intro φ hφ ρ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · intro (x : Nat) (d : Nat) ⟨hd, hx, hm, hgap⟩
      rw [sat_fLt] at hd
      dsimp only [Sat, evalTerm, consEnv, mLt] at hd hx hm
      rcases hx with ⟨k, rfl⟩
      rcases hm with ⟨m, hm⟩
      rcases hd with ⟨(d' : Nat), hd'⟩
      change 0 + (d' + 1) = d at hd'
      change k * k + d = m * m at hm
      have hkm : k < m := by
        cases Nat.lt_or_ge k m with
        | inl h => exact h
        | inr h =>
          cases Nat.lt_or_eq_of_le h with
          | inl hlt => have := sq_mono_lt hlt; omega
          | inr heq => subst heq; omega
      have hmeq : m = k + 1 := by
        cases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hkm) with
        | inr heq => exact heq.symm
        | inl hlt =>
          exfalso
          have h1 : k * k < (k + 1) * (k + 1) := sq_mono_lt (Nat.lt_succ_self k)
          have h2 : (k + 1) * (k + 1) < m * m := sq_mono_lt hlt
          apply hgap ((k + 1) * (k + 1))
          · constructor
            · rw [sat_fLt]; dsimp only [evalTerm, consEnv, mLt]
              refine ⟨(k + 1) * (k + 1) - k * k - 1, ?_⟩
              change k * k + ((k + 1) * (k + 1) - k * k - 1 + 1) = (k + 1) * (k + 1)
              omega
            · rw [sat_fLt]; dsimp only [evalTerm, consEnv, mLt]
              refine ⟨m * m - (k + 1) * (k + 1) - 1, ?_⟩
              change (k + 1) * (k + 1) + (m * m - (k + 1) * (k + 1) - 1 + 1) = k * k + d
              omega
          · exact ⟨k + 1, rfl⟩
      subst hmeq
      have hdeq : d = 2 * k + 1 := by
        have hsq := sq_succ k; omega
      have hnext_eq : k * k + d + d + 2 = (k + 2) * (k + 2) := by
        have h1 := sq_succ k
        have h2 : (k + 2) * (k + 2) = (k + 1) * (k + 1) + 2 * (k + 1) + 1 := sq_succ (k + 1)
        omega
      dsimp only [Sat, evalTerm, consEnv]
      rw [evalTerm_numeral, evalNum_std]
      refine ⟨⟨k + 2, hnext_eq⟩, ?_⟩
      intro (z : Nat) ⟨hz1, hz2⟩
      rw [sat_fLt] at hz1 hz2
      dsimp only [evalTerm, consEnv, mLt] at hz1 hz2
      rw [evalTerm_numeral, evalNum_std] at hz2
      rcases hz1 with ⟨(t1 : Nat), ht1⟩
      rcases hz2 with ⟨(t2 : Nat), ht2⟩
      change k * k + d + (t1 + 1) = z at ht1
      change z + (t2 + 1) = k * k + d + d + 2 at ht2
      rintro ⟨j, rfl⟩
      have hj1 : k + 1 < j := by
        cases Nat.lt_or_ge (k + 1) j with
        | inl h => exact h
        | inr h =>
          cases Nat.lt_or_eq_of_le h with
          | inl hlt => have := sq_mono_lt hlt; omega
          | inr heq => subst heq; omega
      have hj2 : k + 2 ≤ j := hj1
      have hle : (k + 2) * (k + 2) ≤ j * j := by
        cases Nat.lt_or_eq_of_le hj2 with
        | inl hlt => exact Nat.le_of_lt (sq_mono_lt hlt)
        | inr heq => subst heq; exact Nat.le_refl _
      omega
  · -- Numeral positive decision
    intro n hn M hM
    rcases hn with ⟨k, rfl⟩
    exact (sq_chain hM k).1
  · -- Numeral negative decision
    intro n hn M hM
    rcases sqTheory_extractU hM with ⟨B, _, _, _⟩
    rcases sq_bracket n with ⟨k, hle, hlt⟩
    have hstrict : k * k < n := by
      cases Nat.lt_or_eq_of_le hle with
      | inl h => exact h
      | inr heq => exact absurd ⟨k, heq.symm⟩ hn
    exact (sq_chain hM k).2.2 (evalNum M n) (base_evalNum_lt B hstrict) (base_evalNum_lt B hlt)
  · -- Inductive uniqueness in arbitrary models of S⋆
    intro M hMU hMV hInd
    rcases sqTheory_extractU hMU with ⟨B, h0U, h1U, hstepU⟩
    rcases sqTheory_extractV hMV with ⟨h0V, h1V, hstepV⟩
    have h2eq : evalNum M 2 = M.add M.one M.one := by
      dsimp only [evalNum]; rw [base_zero_add B]
    have hAll : ∀ n : M.Carrier, Sat M (consEnv n (fun _ => M.zero)) sqIndFormula := by
      apply hInd sqIndFormula (fun _ => M.zero)
      · rw [sat_sqIndFormula]
        refine ⟨fun k hk => absurd hk (base_not_mLt_zero B k), fun h20 => ?_⟩
        rcases h20 with ⟨t, ht⟩
        rw [h2eq, B.add_assoc, B.add_comm M.one t, ← B.add_assoc] at ht
        exact absurd ht (B.zero_ne_succ _)
      · intro n ihn
        rw [sat_sqIndFormula] at ihn ⊢
        rcases ihn with ⟨hEq, hMax⟩
        have hstepUV : (M.U n ↔ M.V n) ∧
            (mLe M (evalNum M 2) (M.add n M.one) →
              ∃ x d, mLt M M.zero d ∧ mLt M (M.add x d) (M.add n M.one) ∧
                M.U x ∧ M.U (M.add x d) ∧
                (∀ z, mLt M x z → mLt M z (M.add x d) → ¬ M.U z) ∧
                (∀ z, mLt M (M.add x d) z → mLt M z (M.add n M.one) → ¬ M.U z)) := by
          rcases B.zero_or_succ n with rfl | ⟨n', rfl⟩
          · refine ⟨⟨fun _ => h0V, fun _ => h0U⟩, fun h21 => ?_⟩
            rcases h21 with ⟨t, ht⟩
            rw [h2eq, base_zero_add B, B.add_assoc, B.add_comm M.one t, ← B.add_assoc] at ht
            have h1 := B.add_cancel (M.add M.one t) M.zero M.one (by rw [ht, base_zero_add B])
            rw [B.add_comm] at h1
            exact absurd h1 (B.zero_ne_succ t)
          · rcases B.zero_or_succ n' with rfl | ⟨n'', rfl⟩
            · rw [base_zero_add B]
              refine ⟨⟨fun _ => h1V, fun _ => h1U⟩, fun _ => ?_⟩
              refine ⟨M.zero, M.one, ⟨M.zero, by rw [base_zero_add B, base_zero_add B]⟩,
                      ?_, h0U, ?_, ?_, ?_⟩
              · rw [base_zero_add B]; exact base_mLt_self_succ B M.one
              · rw [base_zero_add B]; exact h1U
              · intro z hz1 hz2
                rw [base_zero_add B] at hz2
                have hz2' : mLt M z (M.add M.zero M.one) := by rw [base_zero_add B]; exact hz2
                exact absurd ⟨hz1, hz2'⟩ (base_not_between_succ B M.zero z)
              · intro z hz1 hz2
                rw [base_zero_add B] at hz1
                exact absurd ⟨hz1, hz2⟩ (base_not_between_succ B M.one z)
            · have h2le : mLe M (evalNum M 2) (M.add (M.add n'' M.one) M.one) := by
                rw [h2eq]
                refine ⟨n'', ?_⟩
                rw [B.add_comm (M.add M.one M.one), B.add_assoc]
              rcases hMax h2le with ⟨x, d, hd_pos, hxd_lt, hxU, hxdU, hgap1, hgap2⟩
              have hx_lt : mLt M x (M.add (M.add n'' M.one) M.one) := by
                have hx_lt_xd : mLt M x (M.add x d) := by
                  rcases hd_pos with ⟨d', hd'⟩
                  rw [base_zero_add B] at hd'
                  exact ⟨d', by rw [← hd']⟩
                exact base_mLt_trans B hx_lt_xd hxd_lt
              have hxV : M.V x := (hEq x hx_lt).mp hxU
              have hxdV : M.V (M.add x d) := (hEq (M.add x d) hxd_lt).mp hxdU
              have hgap1V : ∀ z, mLt M x z → mLt M z (M.add x d) → ¬ M.V z := by
                intro z hz1 hz2 hzV
                have hz_lt : mLt M z (M.add (M.add n'' M.one) M.one) := base_mLt_trans B hz2 hxd_lt
                exact hgap1 z hz1 hz2 ((hEq z hz_lt).mpr hzV)
              rcases hstepU x d hd_pos hxU hxdU hgap1 with ⟨hwU, hgapWU⟩
              rcases hstepV x d hd_pos hxV hxdV hgap1V with ⟨hwV, hgapWV⟩
              let y := M.add x d
              let w := M.add (M.add y d) (evalNum M 2)
              have hy_lt_w : mLt M y w := by
                refine ⟨M.add d M.one, ?_⟩
                dsimp only [w]
                rw [h2eq, ← B.add_assoc, ← B.add_assoc, B.add_assoc (M.add y d) M.one M.one]
              have hn_le_w : mLe M (M.add (M.add n'' M.one) M.one) w := by
                rcases B.order_total (M.add (M.add n'' M.one) M.one) w with h1 | h2
                · exact h1
                · rcases base_mLe_iff_lt_or_eq B h2 with hw_lt | hw_eq
                  · exact absurd hwU (hgap2 w hy_lt_w hw_lt)
                  · exact ⟨M.zero, by rw [B.add_zero, hw_eq]⟩
              rcases base_mLe_iff_lt_or_eq B hn_le_w with hn_lt | hn_eq
              · refine ⟨⟨fun h => absurd h (hgapWU _ hxd_lt hn_lt),
                         fun h => absurd h (hgapWV _ hxd_lt hn_lt)⟩, fun _ => ?_⟩
                refine ⟨x, d, hd_pos, base_mLt_trans B hxd_lt (base_mLt_self_succ B _),
                        hxU, hxdU, hgap1, fun z h1z h2z => ?_⟩
                have hle := (base_mLt_succ_iff_le B z _).mp h2z
                rcases base_mLe_iff_lt_or_eq B hle with hltz | rfl
                · exact hgap2 z h1z hltz
                · exact hgapWU _ hxd_lt hn_lt
              · rw [hn_eq]
                refine ⟨⟨fun _ => hwV, fun _ => hwU⟩, fun _ => ?_⟩
                refine ⟨y, M.add d (evalNum M 2), ?_, ?_, hxdU, ?_, ?_, ?_⟩
                · refine ⟨M.add d M.one, ?_⟩
                  rw [base_zero_add B, h2eq, B.add_assoc]
                · rw [← B.add_assoc]; exact base_mLt_self_succ B w
                · rw [← B.add_assoc]; exact hwU
                · intro z hz1 hz2
                  rw [← B.add_assoc] at hz2
                  exact hgapWU z hz1 hz2
                · intro z hz1 hz2
                  rw [← B.add_assoc] at hz1
                  exact absurd ⟨hz1, hz2⟩ (base_not_between_succ B w z)
        refine ⟨fun k hk => ?_, hstepUV.2⟩
        have hle := (base_mLt_succ_iff_le B k n).mp hk
        rcases base_mLe_iff_lt_or_eq B hle with hlt | rfl
        · exact hEq k hlt
        · exact hstepUV.1
    intro x
    have h := (sat_sqIndFormula M (M.add x M.one) (fun _ => M.zero)).mp (hAll (M.add x M.one))
    exact h.1 x (base_mLt_self_succ B x)

/-! ## Section 8: Final Solution Assembly -/

end OMA.P_mo_506040

open OMA.S_mo_506040 OMA.P_mo_506040 in
theorem OMA.solution : type_of% @OMA.S_mo_506040.main := by
  have hEven : IsInductivelySelfDefining (fun n => ∃ k : Nat, n = 2 * k) := by
    have heq : (fun n => ∃ k : Nat, n = 2 * k) = (fun n => ∃ k : Nat, n = 0 + 2 * k) := by
      funext n; exact propext ⟨fun ⟨k, h⟩ => ⟨k, by omega⟩, fun ⟨k, h⟩ => ⟨k, by omega⟩⟩
    rw [heq]
    exact arithProg_isIndSelfDef 0 2 (by decide)
  exact ⟨⟨witness_unique, decodeTheory_encodeTheory⟩,
         not_isIndSelfDef_diagSet,
         finite_isIndSelfDef,
         arithProg_isIndSelfDef,
         pow2_isIndSelfDef,
         squares_isIndSelfDef,
         ⟨squares_isIndSelfDef, pow2_isIndSelfDef, hEven, finite_isIndSelfDef [0, 2, 5],
          not_isIndSelfDef_diagSet⟩⟩
