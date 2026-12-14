import OMAStatements.S_mo_467220
import Mathlib.Logic.Equiv.Defs

open OMA.S_mo_467220

/-!
# Proof for MathOverflow #467220
1. **Exponential-size NP-complete subclass of 3-SAT**:
   For `nVars v = v + 16 * v ^ 3`, we fix a universal 3-CNF skeleton of `2 * (8 * v ^ 3)` Tseitin
   implication clauses (`¬y_j ∨ l1 ∨ z_j`, `¬z_j ∨ l2 ∨ l3`) over all `8 * v ^ 3` possible ordered
   3-clauses `C_j` on `v` variables, and vary only `8 * v ^ 3` unit selector clauses
   `(y_j ∨ y_j ∨ y_j)` vs `(¬y_j ∨ ¬y_j ∨ ¬y_j)`.
   - On `n = nVars v` variables there are `2 ^ (8 * v ^ 3) ≤ 2 ^ n` formulas in the class (and `0`
     for all other `n`), giving at most `2 ^ n` formulas per variable count `n`.
   - Membership is decidable in linear time by extracting the selector bitmask and comparing with
     the canonical formula.
   - Any `v`-variable 3-CNF formula reduces equisatisfiably to a formula in the class with
     `v + 16 * v ^ 3` variables and `24 * v ^ 3` clauses.
2. **Fixed-window 3-SAT is in P**:
   By induction on `k ≤ n`, `dpTable w φ k mask = true` iff `mask < 2 ^ w` and there is an
   assignment matching `mask` on the sliding window `{k - w, ..., k - 1}` that satisfies all
   clauses with `maxVar c < k`. At `k = n`, this yields `windowedDP w φ = true ↔ Satisfiable φ`.
-/

namespace OMA.P_mo_467220

/-! ## Section 1: Bitmask utilities -/

private theorem two_pow_pos (k : Nat) : 0 < 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih => simp only [Nat.pow_succ]; omega

private theorem two_pow_mono {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => simp only [Nat.pow_succ]; omega

private def buildMask : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | k + 1, f => buildMask k f + if f k then 2 ^ k else 0

private theorem buildMask_lt (k : Nat) (f : Nat → Bool) : buildMask k f < 2 ^ k := by
  induction k with
  | zero => simp [buildMask]
  | succ k ih =>
    simp only [buildMask, Nat.pow_succ]
    cases f k <;> simp <;> omega

private theorem getBit_buildMask (k : Nat) (f : Nat → Bool) {j : Nat} (hj : j < k) :
    getBit (buildMask k f) j = f j := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [buildMask]
    by_cases hjk : j < k
    · have hk_eq : k = j + (k - j) := by omega
      have hpow : 2 ^ k = 2 ^ j * 2 ^ (k - j) := by rw [← Nat.pow_add, ← hk_eq]
      have hsub_pos : 0 < k - j := by omega
      have heven : 2 ^ (k - j) % 2 = 0 := by
        obtain ⟨m, hm⟩ : ∃ m, k - j = m + 1 := ⟨k - j - 1, by omega⟩
        rw [hm, Nat.pow_succ]; omega
      cases hfk : f k
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact ih hjk
      · simp only [↓reduceIte]
        have hdiv : (buildMask k f + 2 ^ k) / 2 ^ j = buildMask k f / 2 ^ j + 2 ^ (k - j) := by
          rw [hpow, Nat.mul_comm (2 ^ j) (2 ^ (k - j)), Nat.add_mul_div_right _ _ (two_pow_pos j)]
        have hmod : (buildMask k f + 2 ^ k) / 2 ^ j % 2 = buildMask k f / 2 ^ j % 2 := by
          rw [hdiv]; omega
        unfold getBit at *
        rw [hmod]
        exact ih hjk
    · have hjeq : j = k := by omega
      subst hjeq
      have hlt := buildMask_lt j f
      unfold getBit
      cases hfj : f j
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        have : buildMask j f / 2 ^ j = 0 := Nat.div_eq_of_lt hlt
        rw [this]; decide
      · simp only [↓reduceIte]
        have hdiv : (buildMask j f + 2 ^ j) / 2 ^ j = 1 := by
          rw [Nat.add_div_right _ (two_pow_pos j), Nat.div_eq_of_lt hlt]
        rw [hdiv]; decide

private theorem mask_eq_of_getBit {k m1 m2 : Nat} (h1 : m1 < 2 ^ k) (h2 : m2 < 2 ^ k)
    (hbit : ∀ j < k, getBit m1 j = getBit m2 j) : m1 = m2 := by
  induction k generalizing m1 m2 with
  | zero => simp at h1 h2; omega
  | succ k ih =>
    have hq1 : m1 / 2 < 2 ^ k := by
      rw [Nat.pow_succ] at h1; omega
    have hq2 : m2 / 2 < 2 ^ k := by
      rw [Nat.pow_succ] at h2; omega
    have h0 := hbit 0 (Nat.zero_lt_succ k)
    unfold getBit at h0
    simp only [Nat.pow_zero, Nat.div_one] at h0
    have hmod : m1 % 2 = m2 % 2 := by
      have hm1 : m1 % 2 = 0 ∨ m1 % 2 = 1 := by omega
      have hm2 : m2 % 2 = 0 ∨ m2 % 2 = 1 := by omega
      rcases hm1 with a | a <;> rcases hm2 with b | b <;> simp [a, b] at h0 ⊢
    have hqeq : m1 / 2 = m2 / 2 := by
      apply ih hq1 hq2
      intro j hj
      have hsucc := hbit (j + 1) (Nat.succ_lt_succ hj)
      unfold getBit at hsucc ⊢
      have hd1 : m1 / 2 / 2 ^ j = m1 / 2 ^ (j + 1) := by
        rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
      have hd2 : m2 / 2 / 2 ^ j = m2 / 2 ^ (j + 1) := by
        rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
      rw [hd1, hd2]; exact hsucc
    omega

/-! ## Section 2: Part 1 — Exponential-size NP-complete subclass of 3-SAT -/

private def nVars (v : Nat) : Nat := v + 16 * v ^ 3

private theorem nVars_strictMono {a b : Nat} (h : a < b) : nVars a < nVars b := by
  unfold nVars
  have h2 : a ^ 3 ≤ b ^ 3 := Nat.pow_le_pow_left (Nat.le_of_lt h) 3
  omega

private theorem nVars_inj {a b : Nat} (h : nVars a = nVars b) : a = b := by
  rcases Nat.lt_trichotomy a b with hlt | heq | hgt
  · exact absurd h (Nat.ne_of_lt (nVars_strictMono hlt))
  · exact heq
  · exact absurd h.symm (Nat.ne_of_lt (nVars_strictMono hgt))

private def findVAux (n : Nat) : Nat → Option Nat
  | 0 => if nVars 0 == n then some 0 else none
  | k + 1 => if nVars (k + 1) == n then some (k + 1) else findVAux n k

private def findV (n : Nat) : Option Nat := findVAux n n

private theorem findVAux_sound {n k v : Nat} (h : findVAux n k = some v) : nVars v = n := by
  induction k with
  | zero =>
    simp only [findVAux] at h
    split at h
    · rename_i heq
      have hv : v = 0 := by cases h; rfl
      subst hv; exact beq_iff_eq.mp heq
    · cases h
  | succ k ih =>
    simp only [findVAux] at h
    split at h
    · rename_i heq
      have hv : v = k + 1 := by cases h; rfl
      subst hv; exact beq_iff_eq.mp heq
    · exact ih h

private theorem findVAux_complete {n k v : Nat} (hvk : v ≤ k) (h : nVars v = n) :
    findVAux n k = some v := by
  induction k with
  | zero =>
    have hv0 : v = 0 := by omega
    subst hv0
    simp only [findVAux, h, beq_self_eq_true, ↓reduceIte]
  | succ k ih =>
    simp only [findVAux]
    by_cases hv : v = k + 1
    · subst hv; simp [h]
    · have hne : (nVars (k + 1) == n) = false := by
        rw [beq_eq_false_iff_ne]
        intro heq
        exact hv (nVars_inj (h.trans heq.symm))
      rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih (by omega)

private theorem findV_iff {n v : Nat} : findV n = some v ↔ nVars v = n := by
  constructor
  · exact findVAux_sound
  · intro h
    have hvn : v ≤ n := by unfold nVars at h; omega
    exact findVAux_complete hvn h

/-- Encode a literal over `Fin v` into `{0, ..., 2*v - 1}`. -/
private def encodeLit {v : Nat} (l : Lit v) : Nat :=
  2 * l.var.val + if l.pos then 1 else 0

private theorem encodeLit_lt {v : Nat} (l : Lit v) : encodeLit l < 2 * v := by
  unfold encodeLit
  cases l.pos <;> simp <;> omega

private def decodeLit (v : Nat) (hv : 0 < v) (code : Nat) : Lit v :=
  ⟨⟨(code / 2) % v, Nat.mod_lt _ hv⟩, code % 2 == 1⟩

private theorem decodeLit_encodeLit {v : Nat} (hv : 0 < v) (l : Lit v) :
    decodeLit v hv (encodeLit l) = l := by
  cases l with
  | mk var pos =>
    unfold decodeLit encodeLit
    cases pos <;> simp only [↓reduceIte, Bool.false_eq_true, Nat.add_zero]
    · congr 1
      · apply Fin.ext; simp only; rw [Nat.mul_div_right _ (by omega), Nat.mod_eq_of_lt var.isLt]
      · simp
    · congr 1
      · apply Fin.ext; simp only
        have : (2 * var.val + 1) / 2 = var.val := by omega
        rw [this, Nat.mod_eq_of_lt var.isLt]
      · have : (2 * var.val + 1) % 2 = 1 := by omega
        simp [this]

/-- Encode a 3-clause over `Fin v` into `{0, ..., 8 * v ^ 3 - 1}`. -/
private def encodeClause {v : Nat} (c : Clause3 v) : Nat :=
  let B := 2 * v
  encodeLit c.l1 + B * (encodeLit c.l2 + B * encodeLit c.l3)

private theorem encodeClause_lt {v : Nat} (c : Clause3 v) : encodeClause c < 8 * v ^ 3 := by
  unfold encodeClause
  have h1 := encodeLit_lt c.l1
  have h2 := encodeLit_lt c.l2
  have h3 := encodeLit_lt c.l3
  have hB3 : (2 * v) * ((2 * v) * (2 * v)) = 8 * v ^ 3 := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; grind
  have hstep1 : encodeLit c.l2 + 2 * v * encodeLit c.l3 < (2 * v) * (2 * v) := by
    have : 2 * v * encodeLit c.l3 + 2 * v ≤ 2 * v * (2 * v) := by
      have hle : encodeLit c.l3 + 1 ≤ 2 * v := h3
      calc 2 * v * encodeLit c.l3 + 2 * v
          = 2 * v * (encodeLit c.l3 + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ ≤ 2 * v * (2 * v) := Nat.mul_le_mul_left _ hle
    omega
  have hstep2 : encodeLit c.l1 + 2 * v * (encodeLit c.l2 + 2 * v * encodeLit c.l3) <
      (2 * v) * ((2 * v) * (2 * v)) := by
    have : 2 * v * (encodeLit c.l2 + 2 * v * encodeLit c.l3) + 2 * v ≤
        2 * v * ((2 * v) * (2 * v)) := by
      have heq : 2 * v * (encodeLit c.l2 + 2 * v * encodeLit c.l3) + 2 * v =
          2 * v * ((encodeLit c.l2 + 2 * v * encodeLit c.l3) + 1) := by grind
      rw [heq]
      exact Nat.mul_le_mul_left _ hstep1
    omega
  dsimp only; omega

private def decodeClause (v : Nat) (hv : 0 < v) (j : Nat) : Clause3 v :=
  let B := 2 * v
  ⟨decodeLit v hv (j % B), decodeLit v hv ((j / B) % B), decodeLit v hv ((j / (B * B)) % B)⟩

private theorem decodeClause_encodeClause {v : Nat} (hv : 0 < v) (c : Clause3 v) :
    decodeClause v hv (encodeClause c) = c := by
  unfold decodeClause encodeClause
  have hB : 0 < 2 * v := by omega
  have h1 := encodeLit_lt c.l1
  have h2 := encodeLit_lt c.l2
  have h3 := encodeLit_lt c.l3
  have hm1 : (encodeLit c.l1 + 2 * v * (encodeLit c.l2 + 2 * v * encodeLit c.l3)) % (2 * v) =
      encodeLit c.l1 := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
  have hd1 : (encodeLit c.l1 + 2 * v * (encodeLit c.l2 + 2 * v * encodeLit c.l3)) / (2 * v) =
      encodeLit c.l2 + 2 * v * encodeLit c.l3 := by
    rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt h1, Nat.zero_add]
  have hm2 : (encodeLit c.l2 + 2 * v * encodeLit c.l3) % (2 * v) = encodeLit c.l2 := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]
  have hd2 : (encodeLit c.l1 + 2 * v * (encodeLit c.l2 + 2 * v * encodeLit c.l3)) /
      (2 * v * (2 * v)) = encodeLit c.l3 := by
    rw [← Nat.div_div_eq_div_mul, hd1, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt h2, Nat.zero_add]
  have hm3 : encodeLit c.l3 % (2 * v) = encodeLit c.l3 := Nat.mod_eq_of_lt h3
  cases c with
  | mk l1 l2 l3 =>
    simp only [hm1, hd1, hm2, hd2, hm3]
    rw [decodeLit_encodeLit hv l1, decodeLit_encodeLit hv l2, decodeLit_encodeLit hv l3]

private def liftLit (v : Nat) (l : Lit v) : Lit (nVars v) :=
  ⟨⟨l.var.val, by unfold nVars; omega⟩, l.pos⟩

private def blockClauses (v : Nat) (mask : Nat) (j : Nat) (hj : j < 8 * v ^ 3) :
    List (Clause3 (nVars v)) :=
  have hv : 0 < v := by
    by_contra h
    have hv0 : v = 0 := by omega
    subst hv0; simp at hj
  let c := decodeClause v hv j
  let y : Fin (nVars v) := ⟨v + j, by unfold nVars; omega⟩
  let z : Fin (nVars v) := ⟨v + 8 * v ^ 3 + j, by unfold nVars; omega⟩
  let b := getBit mask j
  let sel : Clause3 (nVars v) := ⟨⟨y, b⟩, ⟨y, b⟩, ⟨y, b⟩⟩
  let t1 : Clause3 (nVars v) := ⟨⟨y, false⟩, liftLit v c.l1, ⟨z, true⟩⟩
  let t2 : Clause3 (nVars v) := ⟨⟨z, false⟩, liftLit v c.l2, liftLit v c.l3⟩
  [sel, t1, t2]

private def buildClausesAux (v : Nat) (mask : Nat) : (k : Nat) → k ≤ 8 * v ^ 3 → CNF3 (nVars v)
  | 0, _ => []
  | k + 1, hk =>
      blockClauses v mask k (by omega) ++ buildClausesAux v mask k (by omega)

private def buildFormula (v : Nat) (mask : Nat) : CNF3 (nVars v) :=
  buildClausesAux v mask (8 * v ^ 3) (Nat.le_refl _)

private theorem buildClausesAux_length (v mask k : Nat) (hk : k ≤ 8 * v ^ 3) :
    (buildClausesAux v mask k hk).length = 3 * k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [buildClausesAux, blockClauses, List.length_append, List.length_cons, List.length_nil]
    rw [ih (by omega)]; omega

private theorem buildFormula_length (v mask : Nat) :
    (buildFormula v mask).length = 24 * v ^ 3 := by
  unfold buildFormula
  rw [buildClausesAux_length]; omega

private def extractBits : ∀ {n : Nat}, CNF3 n → Nat → (Nat → Bool)
  | _, c :: _ :: _ :: rest, k + 1 =>
      fun j => if j == k then c.l1.pos else extractBits rest k j
  | _, _, _ => fun _ => false

private theorem extractBits_buildClausesAux (v mask k : Nat) (hk : k ≤ 8 * v ^ 3)
    {j : Nat} (hj : j < k) :
    extractBits (buildClausesAux v mask k hk) k j = getBit mask j := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [buildClausesAux, blockClauses, List.cons_append, List.nil_append, extractBits]
    by_cases hjk : j = k
    · subst hjk; simp
    · have hne : (j == k) = false := beq_eq_false_iff_ne.mpr hjk
      rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih (by omega) (by omega)

private def extractMask (v : Nat) (φ : CNF3 (nVars v)) : Nat :=
  buildMask (8 * v ^ 3) (extractBits φ (8 * v ^ 3))

private theorem extractMask_buildFormula (v mask : Nat) (hm : mask < 2 ^ (8 * v ^ 3)) :
    extractMask v (buildFormula v mask) = mask := by
  apply mask_eq_of_getBit (buildMask_lt _ _) hm
  intro j hj
  unfold buildFormula
  rw [getBit_buildMask _ _ hj]
  exact extractBits_buildClausesAux v mask (8 * v ^ 3) (Nat.le_refl _) hj

private def InClass (n : Nat) (φ : CNF3 n) : Prop :=
  ∃ v : Nat, ∃ h : nVars v = n, ∃ mask : Nat, mask < 2 ^ (8 * v ^ 3) ∧ φ = h ▸ buildFormula v mask

private def decideClass (n : Nat) (φ : CNF3 n) : Bool :=
  match hf : findV n with
  | none => false
  | some v =>
      let h : nVars v = n := findV_iff.mp hf
      h.rec (motive := fun m _ => CNF3 m → Bool)
        (fun φ' => decide (φ' = buildFormula v (extractMask v φ'))) φ

private theorem decideClass_iff (n : Nat) (φ : CNF3 n) :
    decideClass n φ = true ↔ InClass n φ := by
  unfold decideClass
  split
  · rename_i hf
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨v, hv, _, _, _⟩
    have := findV_iff.mpr hv
    rw [hf] at this; cases this
  · rename_i v hf
    have hv : nVars v = n := findV_iff.mp hf
    subst hv
    simp only [decide_eq_true_eq]
    constructor
    · intro heq
      exact ⟨v, rfl, extractMask v φ, buildMask_lt _ _, heq⟩
    · rintro ⟨v', hv', mask, hm, hφ⟩
      have hvv' : v' = v := nVars_inj hv'
      subst v'
      simp only at hφ
      rw [hφ, extractMask_buildFormula v mask hm]

private def maskOfCNF (v : Nat) (φ : CNF3 v) : Nat :=
  if hv : 0 < v then
    buildMask (8 * v ^ 3) (fun j => φ.contains (decodeClause v hv j))
  else
    0

private theorem maskOfCNF_lt (v : Nat) (φ : CNF3 v) : maskOfCNF v φ < 2 ^ (8 * v ^ 3) := by
  unfold maskOfCNF
  split
  · exact buildMask_lt _ _
  · exact two_pow_pos _

private theorem getBit_maskOfCNF {v : Nat} (hv : 0 < v) (φ : CNF3 v) {j : Nat}
    (hj : j < 8 * v ^ 3) :
    getBit (maskOfCNF v φ) j = φ.contains (decodeClause v hv j) := by
  unfold maskOfCNF
  rw [dif_pos hv]
  exact getBit_buildMask _ _ hj

private def reduce (v : Nat) (φ : CNF3 v) : CNF3 (nVars v) :=
  buildFormula v (maskOfCNF v φ)

private theorem evalCNF_buildClausesAux (v mask k : Nat) (hk : k ≤ 8 * v ^ 3)
    (β : Fin (nVars v) → Bool) :
    evalCNF β (buildClausesAux v mask k hk) = true ↔
      ∀ j (hj : j < k),
        evalCNF β (blockClauses v mask j (by omega)) = true := by
  induction k with
  | zero =>
    simp [buildClausesAux, evalCNF]
  | succ k ih =>
    simp only [buildClausesAux, evalCNF, List.all_append, Bool.and_eq_true] at ih ⊢
    rw [ih (by omega)]
    constructor
    · rintro ⟨hlast, hrest⟩ j hj
      by_cases hjk : j = k
      · subst hjk; exact hlast
      · exact hrest j (by omega)
    · intro hall
      exact ⟨hall k (Nat.lt_succ_self k), fun j hj => hall j (Nat.lt_succ_of_lt hj)⟩

private theorem evalLit_lift {v : Nat} (α : Fin v → Bool) (β : Fin (nVars v) → Bool)
    (hagree : ∀ i : Fin v, β ⟨i.val, by unfold nVars; omega⟩ = α i) (l : Lit v) :
    evalLit β (liftLit v l) = evalLit α l := by
  unfold evalLit liftLit
  simp only [hagree l.var]

private theorem reduce_equisat (v : Nat) (φ : CNF3 v) :
    Satisfiable φ ↔ Satisfiable (reduce v φ) := by
  by_cases hv : 0 < v
  · constructor
    · rintro ⟨α, hα⟩
      let mask := maskOfCNF v φ
      let β : Fin (nVars v) → Bool := fun idx =>
        if h1 : idx.val < v then
          α ⟨idx.val, h1⟩
        else if h2 : idx.val < v + 8 * v ^ 3 then
          getBit mask (idx.val - v)
        else
          let j := idx.val - (v + 8 * v ^ 3)
          getBit mask j && !(evalLit α (decodeClause v hv j).l1)
      refine ⟨β, ?_⟩
      unfold reduce buildFormula
      rw [evalCNF_buildClausesAux]
      intro j hj
      have hagree : ∀ i : Fin v, β ⟨i.val, by unfold nVars; omega⟩ = α i := by
        intro i; simp [β, i.isLt]
      have hy : β ⟨v + j, by unfold nVars; omega⟩ = getBit mask j := by
        have h1 : ¬ (v + j < v) := by omega
        have h2 : v + j < v + 8 * v ^ 3 := by omega
        have hsub : v + j - v = j := by omega
        simp [β, h1, h2, hsub]
      have hz : β ⟨v + 8 * v ^ 3 + j, by unfold nVars; omega⟩ =
          (getBit mask j && !(evalLit α (decodeClause v hv j).l1)) := by
        have h1 : ¬ (v + 8 * v ^ 3 + j < v) := by omega
        have h2 : ¬ (v + 8 * v ^ 3 + j < v + 8 * v ^ 3) := by omega
        have hsub : v + 8 * v ^ 3 + j - (v + 8 * v ^ 3) = j := by omega
        simp [β, h1, h2, hsub]
      simp only [blockClauses, evalCNF, List.all_cons, List.all_nil, Bool.and_true,
        Bool.and_eq_true]
      refine ⟨?_, ?_, ?_⟩
      · -- sel clause
        simp only [evalClause, evalLit, hy]
        cases getBit mask j <;> simp
      · -- t1 clause: ¬y_j ∨ l1 ∨ z_j
        unfold evalClause
        rw [evalLit_lift α β hagree]
        simp only [evalLit, hy, hz, Bool.false_eq_true, ↓reduceIte]
        cases getBit mask j <;> cases evalLit α (decodeClause v hv j).l1 <;> simp
      · -- t2 clause: ¬z_j ∨ l2 ∨ l3
        unfold evalClause
        rw [evalLit_lift α β hagree, evalLit_lift α β hagree]
        change (!β ⟨v + 8 * v ^ 3 + j, by unfold nVars; omega⟩ ||
            evalLit α (decodeClause v hv j).l2 || evalLit α (decodeClause v hv j).l3) = true
        rw [hz]
        cases hb : getBit mask j
        · simp
        · cases hl1 : evalLit α (decodeClause v hv j).l1
          · have hcont : φ.contains (decodeClause v hv j) = true := by
              rw [← getBit_maskOfCNF hv φ hj]; exact hb
            have hmem : decodeClause v hv j ∈ φ := List.contains_iff_mem.mp hcont
            have hsat : evalClause α (decodeClause v hv j) = true :=
              List.all_eq_true.mp hα _ hmem
            unfold evalClause at hsat
            rw [hl1] at hsat
            simpa using hsat
          · simp
    · rintro ⟨β, hβ⟩
      let α : Fin v → Bool := fun i => β ⟨i.val, by unfold nVars; omega⟩
      refine ⟨α, ?_⟩
      unfold evalCNF
      rw [List.all_eq_true]
      intro c hc
      have hagree : ∀ i : Fin v, β ⟨i.val, by unfold nVars; omega⟩ = α i := fun _ => rfl
      unfold reduce buildFormula at hβ
      rw [evalCNF_buildClausesAux] at hβ
      let j := encodeClause c
      have hj : j < 8 * v ^ 3 := encodeClause_lt c
      have hdec : decodeClause v hv j = c := decodeClause_encodeClause hv c
      have hbit : getBit (maskOfCNF v φ) j = true := by
        rw [getBit_maskOfCNF hv φ hj, hdec]
        exact List.contains_iff_mem.mpr hc
      have hblk := hβ j hj
      simp only [blockClauses, evalCNF, List.all_cons, List.all_nil, Bool.and_true,
        Bool.and_eq_true] at hblk
      rcases hblk with ⟨hsel, ht1, ht2⟩
      simp only [evalClause, evalLit, hbit, ↓reduceIte, Bool.or_self] at hsel
      unfold evalClause at ht1 ht2
      rw [evalLit_lift α β hagree] at ht1
      rw [evalLit_lift α β hagree, evalLit_lift α β hagree] at ht2
      change (!β ⟨v + j, by unfold nVars; omega⟩ || evalLit α (decodeClause v hv j).l1 ||
          β ⟨v + 8 * v ^ 3 + j, by unfold nVars; omega⟩) = true at ht1
      change (!β ⟨v + 8 * v ^ 3 + j, by unfold nVars; omega⟩ ||
          evalLit α (decodeClause v hv j).l2 || evalLit α (decodeClause v hv j).l3) = true at ht2
      rw [hsel, hdec, Bool.not_true, Bool.false_or] at ht1
      rw [hdec] at ht2
      unfold evalClause
      cases hz : β ⟨v + 8 * v ^ 3 + j, by unfold nVars; omega⟩
      · rw [hz, Bool.or_false] at ht1
        simp [ht1]
      · rw [hz, Bool.not_true, Bool.false_or, Bool.or_eq_true] at ht2
        rcases ht2 with h2 | h3
        · simp [h2]
        · simp [h3]
  · have hv0 : v = 0 := by omega
    subst hv0
    have hφ : φ = [] := by
      cases φ with
      | nil => rfl
      | cons c _ => exact c.l1.var.elim0
    subst hφ
    constructor
    · intro _; exact ⟨fun i => i.elim0, rfl⟩
    · intro _; exact ⟨fun i => i.elim0, rfl⟩

/-! ## Section 3: Part 2 — Linear-pass DP for fixed-window 3-SAT -/

private theorem anyBelow_iff (m : Nat) (f : Nat → Bool) :
    anyBelow m f = true ↔ ∃ x < m, f x = true := by
  induction m with
  | zero =>
    simp [anyBelow]
  | succ m ih =>
    simp only [anyBelow, Bool.or_eq_true, ih]
    constructor
    · rintro (hm | ⟨x, hx, hfx⟩)
      · exact ⟨m, Nat.lt_succ_self m, hm⟩
      · exact ⟨x, Nat.lt_succ_of_lt hx, hfx⟩
    · rintro ⟨x, hx, hfx⟩
      by_cases hxm : x = m
      · left; subst hxm; exact hfx
      · right; exact ⟨x, by omega, hfx⟩

private theorem getBit_nextMask_zero {w mask : Nat} (hw : 0 < w) (b : Bool) :
    getBit (nextMask w mask b) 0 = b := by
  unfold getBit nextMask
  simp only [Nat.pow_zero, Nat.div_one]
  obtain ⟨w', rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
  have h2dvd : 2 ∣ 2 ^ (w' + 1) := by
    rw [Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
  rw [Nat.mod_mod_of_dvd _ h2dvd]
  cases b <;> simp

private theorem getBit_nextMask_succ {w mask d : Nat} (hd : d + 1 < w) (b : Bool) :
    getBit (nextMask w mask b) (d + 1) = getBit mask d := by
  unfold getBit nextMask
  have hsub : w = (d + 2) + (w - (d + 2)) := by omega
  have hpow : 2 ^ w = 2 ^ (d + 2) * 2 ^ (w - (d + 2)) := by
    rw [← Nat.pow_add, ← hsub]
  have hdvd : 2 ^ (d + 2) ∣ 2 ^ w := ⟨2 ^ (w - (d + 2)), hpow⟩
  have hdiv_mod : ∀ X : Nat, (X % 2 ^ w) / 2 ^ (d + 1) % 2 = (X / 2 ^ (d + 1)) % 2 := by
    intro X
    have hq := Nat.div_add_mod X (2 ^ w)
    have hmul : 2 ^ w = 2 ^ (d + 1) * (2 * 2 ^ (w - (d + 2))) := by
      rw [hpow, Nat.pow_succ, Nat.mul_assoc]
    have h1 : X / 2 ^ (d + 1) =
        X % 2 ^ w / 2 ^ (d + 1) + (X / 2 ^ w) * (2 * 2 ^ (w - (d + 2))) := by
      have hq' : X = X % 2 ^ w + (X / 2 ^ w * (2 * 2 ^ (w - (d + 2)))) * 2 ^ (d + 1) := by
        calc X = 2 ^ w * (X / 2 ^ w) + X % 2 ^ w := hq.symm
          _ = X % 2 ^ w + 2 ^ w * (X / 2 ^ w) := Nat.add_comm _ _
          _ = X % 2 ^ w + (X / 2 ^ w * (2 * 2 ^ (w - (d + 2)))) * 2 ^ (d + 1) := by
              rw [hmul]; grind
      calc X / 2 ^ (d + 1)
          = (X % 2 ^ w + (X / 2 ^ w * (2 * 2 ^ (w - (d + 2)))) * 2 ^ (d + 1)) / 2 ^ (d + 1) := by
              rw [← hq']
        _ = X % 2 ^ w / 2 ^ (d + 1) + X / 2 ^ w * (2 * 2 ^ (w - (d + 2))) :=
              Nat.add_mul_div_right _ _ (two_pow_pos (d + 1))
    rw [h1]
    have hev : (X / 2 ^ w * (2 * 2 ^ (w - (d + 2)))) % 2 = 0 := by
      have h2m : X / 2 ^ w * (2 * 2 ^ (w - (d + 2))) = 2 * (X / 2 ^ w * 2 ^ (w - (d + 2))) := by
        grind
      rw [h2m]; omega
    omega
  rw [hdiv_mod]
  have hdiv2 : (2 * mask + if b then 1 else 0) / 2 ^ (d + 1) = mask / 2 ^ d := by
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ d) 2, ← Nat.div_div_eq_div_mul]
    have h2 : (2 * mask + if b then 1 else 0) / 2 = mask := by
      cases b <;> simp <;> omega
    rw [h2]
  rw [hdiv2]

private theorem evalLitWin_eq {n w k mask : Nat} {b : Bool} {α : Fin n → Bool}
    (hk : k < n)
    (hwin : ∀ d, d < w → d < k → α ⟨k - 1 - d, by omega⟩ = getBit mask d)
    (hb : α ⟨k, hk⟩ = b)
    (l : Lit n) (hle : l.var.val ≤ k) (hspan : k - l.var.val ≤ w) :
    evalLitWin k mask b l = evalLit α l := by
  unfold evalLitWin evalLit
  by_cases heq : l.var.val = k
  · have hfin : l.var = ⟨k, hk⟩ := Fin.ext heq
    rw [hfin]; simp [hb]
  · have hne : (l.var.val == k) = false := beq_eq_false_iff_ne.mpr heq
    have hd_lt_w : k - 1 - l.var.val < w := by omega
    have hd_lt_k : k - 1 - l.var.val < k := by omega
    have hidx := hwin (k - 1 - l.var.val) hd_lt_w hd_lt_k
    have hfin : (⟨k - 1 - (k - 1 - l.var.val), by omega⟩ : Fin n) = l.var := by
      apply Fin.ext; simp only; omega
    rw [hfin] at hidx
    simp [hne, hidx]

private theorem evalClauseWin_eq {n w k mask : Nat} {b : Bool} {α : Fin n → Bool}
    (hk : k < n)
    (hwin : ∀ d, d < w → d < k → α ⟨k - 1 - d, by omega⟩ = getBit mask d)
    (hb : α ⟨k, hk⟩ = b)
    (c : Clause3 n) (hmax : maxVar c = k) (hspan : maxVar c - minVar c ≤ w) :
    evalClauseWin k mask b c = evalClause α c := by
  unfold evalClauseWin evalClause
  unfold maxVar at hmax hspan
  unfold minVar at hspan
  have h1 : evalLitWin k mask b c.l1 = evalLit α c.l1 :=
    evalLitWin_eq hk hwin hb c.l1 (by omega) (by omega)
  have h2 : evalLitWin k mask b c.l2 = evalLit α c.l2 :=
    evalLitWin_eq hk hwin hb c.l2 (by omega) (by omega)
  have h3 : evalLitWin k mask b c.l3 = evalLit α c.l3 :=
    evalLitWin_eq hk hwin hb c.l3 (by omega) (by omega)
  rw [h1, h2, h3]

private theorem dpTable_spec {n : Nat} (w : Nat) (φ : CNF3 n) (hw : IsWindowed w φ)
    (k : Nat) (hk : k ≤ n) (mask : Nat) :
    dpTable w φ k mask = true ↔
      mask < 2 ^ w ∧
      ∃ α : Fin n → Bool,
        (∀ d, d < w → (_ : d < k) → α ⟨k - 1 - d, by omega⟩ = getBit mask d) ∧
        (∀ c ∈ φ, maxVar c < k → evalClause α c = true) := by
  induction k generalizing mask with
  | zero =>
    simp only [dpTable, decide_eq_true_eq]
    constructor
    · intro hlt
      exact ⟨hlt, fun _ => false, fun d _ h0 => absurd h0 (Nat.not_lt_zero d), fun c _ h0 => absurd h0 (Nat.not_lt_zero _)⟩
    · rintro ⟨hlt, _⟩; exact hlt
  | succ k ih =>
    simp only [dpTable, Bool.and_eq_true, decide_eq_true_eq, anyBelow_iff, Bool.or_eq_true,
      beq_iff_eq]
    constructor
    · rintro ⟨hmlt, prevM, hprev_lt, hdp, hstep⟩
      have hih := (ih (by omega) prevM).mp hdp
      rcases hih with ⟨_, α, hwin, hsat⟩
      have hbranch : ∃ b : Bool, nextMask w prevM b = mask ∧ checkClausesAt φ k prevM b = true := by
        rcases hstep with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨false, h1, h2⟩
        · exact ⟨true, h1, h2⟩
      rcases hbranch with ⟨b, hnext, hchk⟩
      let α' : Fin n → Bool := fun i => if i.val = k then b else α i
      refine ⟨hmlt, α', ?_, ?_⟩
      · intro d hdw hdk
        cases d with
        | zero =>
          have hbit0 : getBit mask 0 = b := by
            rw [← hnext]; exact getBit_nextMask_zero (by omega) b
          simp [α', hbit0]
        | succ d' =>
          have hsub : k + 1 - 1 - (d' + 1) = k - 1 - d' := by omega
          have hne : k - 1 - d' ≠ k := by omega
          have hbit : getBit mask (d' + 1) = getBit prevM d' := by
            rw [← hnext]; exact getBit_nextMask_succ hdw b
          have hprev := hwin d' (by omega) (by omega)
          have hfin : (⟨k + 1 - 1 - (d' + 1), by omega⟩ : Fin n) = ⟨k - 1 - d', by omega⟩ := by
            apply Fin.ext; simp only; omega
          rw [hfin, hbit]
          simp [α', hne, hprev]
      · intro c hc hmax
        by_cases hlt : maxVar c < k
        · have hagree_c : evalClause α' c = evalClause α c := by
            unfold maxVar at hlt
            unfold evalClause evalLit
            have h1 : α' c.l1.var = α c.l1.var := by simp [α']; omega
            have h2 : α' c.l2.var = α c.l2.var := by simp [α']; omega
            have h3 : α' c.l3.var = α c.l3.var := by simp [α']; omega
            rw [h1, h2, h3]
          rw [hagree_c]; exact hsat c hc hlt
        · have heq : maxVar c = k := by omega
          have hwin' : ∀ d, d < w → d < k → α' ⟨k - 1 - d, by omega⟩ = getBit prevM d := by
            intro d hdw hdk
            have hne : k - 1 - d ≠ k := by omega
            simp [α', hne, hwin d hdw hdk]
          have hb' : α' ⟨k, by omega⟩ = b := by simp [α']
          have hcw := evalClauseWin_eq (by omega) hwin' hb' c heq (hw c hc)
          rw [← hcw]
          have hall := List.all_eq_true.mp hchk c hc
          simpa [heq] using hall
    · rintro ⟨hmlt, α, hwin, hsat⟩
      refine ⟨hmlt, ?_⟩
      let b : Bool := α ⟨k, by omega⟩
      let prevF : Nat → Bool := fun d =>
        if hdk : d < k then α ⟨k - 1 - d, by omega⟩
        else if d + 1 < w then getBit mask (d + 1)
        else false
      let prevM := buildMask w prevF
      have hprev_lt : prevM < 2 ^ w := buildMask_lt w prevF
      have hprev_win : ∀ d, d < w → d < k → α ⟨k - 1 - d, by omega⟩ = getBit prevM d := by
        intro d hdw hdk
        rw [getBit_buildMask w prevF hdw]
        simp [prevF, hdk]
      have hdp : dpTable w φ k prevM = true := by
        rw [ih (by omega) prevM]
        exact ⟨hprev_lt, α, hprev_win, fun c hc hlt => hsat c hc (Nat.lt_succ_of_lt hlt)⟩
      have hnext : nextMask w prevM b = mask := by
        have hlt_next : nextMask w prevM b < 2 ^ w := Nat.mod_lt _ (two_pow_pos w)
        apply mask_eq_of_getBit hlt_next hmlt
        intro d hdw
        cases d with
        | zero =>
          rw [getBit_nextMask_zero (by omega) b]
          have h0 := hwin 0 hdw (Nat.zero_lt_succ k)
          have hfin : (⟨k + 1 - 1 - 0, by omega⟩ : Fin n) = ⟨k, by omega⟩ := by
            apply Fin.ext; simp only; omega
          rw [hfin] at h0
          exact h0
        | succ d' =>
          rw [getBit_nextMask_succ hdw b, getBit_buildMask w prevF (by omega)]
          by_cases hdk : d' < k
          · simp only [prevF, hdk, ↓reduceDIte]
            have h1 := hwin (d' + 1) hdw (by omega)
            have hfin : (⟨k + 1 - 1 - (d' + 1), by omega⟩ : Fin n) = ⟨k - 1 - d', by omega⟩ := by
              apply Fin.ext; simp only; omega
            rw [hfin] at h1
            exact h1
          · simp [prevF, hdk, hdw]
      have hchk : checkClausesAt φ k prevM b = true := by
        unfold checkClausesAt
        rw [List.all_eq_true]
        intro c hc
        by_cases heq : maxVar c = k
        · simp only [heq, beq_self_eq_true, ↓reduceIte]
          rw [evalClauseWin_eq (by omega) hprev_win rfl c heq (hw c hc)]
          exact hsat c hc (by omega)
        · have hne : (maxVar c == k) = false := beq_eq_false_iff_ne.mpr heq
          simp [hne]
      refine ⟨prevM, hprev_lt, hdp, ?_⟩
      cases hb : b
      · left; exact ⟨hb ▸ hnext, hb ▸ hchk⟩
      · right; exact ⟨hb ▸ hnext, hb ▸ hchk⟩

private theorem windowedDP_correct (w n : Nat) (φ : CNF3 n) (hw : IsWindowed w φ) :
    windowedDP w φ = true ↔ Satisfiable φ := by
  unfold windowedDP Satisfiable
  rw [anyBelow_iff]
  constructor
  · rintro ⟨mask, _, hdp⟩
    rcases (dpTable_spec w φ hw n (Nat.le_refl n) mask).mp hdp with ⟨_, α, _, hsat⟩
    refine ⟨α, ?_⟩
    unfold evalCNF
    rw [List.all_eq_true]
    intro c hc
    apply hsat c hc
    unfold maxVar
    have h1 := c.l1.var.isLt
    have h2 := c.l2.var.isLt
    have h3 := c.l3.var.isLt
    omega
  · rintro ⟨α, hα⟩
    let f : Nat → Bool := fun d => if hdn : d < n then α ⟨n - 1 - d, by omega⟩ else false
    let mask := buildMask w f
    refine ⟨mask, buildMask_lt w f, ?_⟩
    rw [dpTable_spec w φ hw n (Nat.le_refl n) mask]
    refine ⟨buildMask_lt w f, α, ?_, ?_⟩
    · intro d hdw hdn
      rw [getBit_buildMask w f hdw]
      simp [f, hdn]
    · intro c hc _
      exact List.all_eq_true.mp hα c hc

end OMA.P_mo_467220

open OMA.P_mo_467220 in
theorem OMA.solution : type_of% @OMA.S_mo_467220.main := by
  refine ⟨?_, windowedDP_correct⟩
  refine ⟨InClass, decideClass, 3, 24, nVars, reduce, decideClass_iff, ?_, ?_, ?_, reduce_equisat, ?_⟩
  · intro v
    unfold nVars
    have hpow : v ^ 3 ≤ (v + 1) ^ 3 :=
      Nat.pow_le_pow_left (Nat.le_succ v) 3
    have hv1 : v ≤ (v + 1) ^ 3 := by
      have : v + 1 ≤ (v + 1) ^ 3 := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
        have : 1 ≤ (v + 1) * (v + 1) := Nat.mul_pos (Nat.succ_pos v) (Nat.succ_pos v)
        calc v + 1 = 1 * (v + 1) := (Nat.one_mul _).symm
          _ ≤ (v + 1) * (v + 1) * (v + 1) := Nat.mul_le_mul_right _ this
      omega
    omega
  · intro v φ
    unfold reduce
    rw [buildFormula_length]
    have hpow : v ^ 3 ≤ (v + 1) ^ 3 := Nat.pow_le_pow_left (Nat.le_succ v) 3
    omega
  · intro v φ
    exact ⟨v, rfl, maskOfCNF v φ, maskOfCNF_lt v φ, rfl⟩
  · intro n
    cases hf : findV n with
    | none =>
      refine ⟨fun _ => none, ?_⟩
      rintro φ ⟨v, hv, _, _, _⟩
      have := findV_iff.mpr hv
      rw [hf] at this; cases this
    | some v =>
      have hv : nVars v = n := findV_iff.mp hf
      subst hv
      refine ⟨fun idx =>
        if idx.val < 2 ^ (8 * v ^ 3) then some (buildFormula v idx.val) else none, ?_⟩
      rintro φ ⟨v', hv', mask, hm, hφ⟩
      have hvv' : v' = v := nVars_inj hv'
      subst v'
      simp only at hφ
      have hle : 8 * v ^ 3 ≤ nVars v := by unfold nVars; omega
      have hpow : 2 ^ (8 * v ^ 3) ≤ 2 ^ nVars v := two_pow_mono hle
      refine ⟨⟨mask, Nat.lt_of_lt_of_le hm hpow⟩, ?_⟩
      simp [hm, hφ]
