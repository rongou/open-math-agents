import OMAReductions.R_ComplexityTheory_NP_ne_coNP_R1_H2_R1

/-!
# Baseline polynomial-time proof systems for inhabited `coNP` languages

For any `L ∈ coNP` witnessed by a polynomial-time verifier `R` for `Lᶜ` with
witness length bound `p : Polynomial ℕ`, and any `a : List Bool` with `L a = true`,
we construct an explicit `FinTM2` computing the Cook–Reckhow brute-force padded
proof system `F₀ : List Bool → List Bool`:

* On input `v`, parse `undelimit v`. If `none`, output `a`.
* If `undelimit v = some (x, pad)`, compute a unary budget of exact length
  `B = p.eval x.length` and enumerate all bitstrings `w` of length `≤ B`,
  consuming one bit of `pad` per candidate and invoking the embedded verifier
  machine for `R (x, w)` on each candidate.
* If `pad` runs out or any `w` satisfies `R (x, w) = true`, output `a`; if all
  `2 ^ (B + 1) - 1` candidates return `false`, output `x`.

Because each iteration consumes one bit of `pad`, the loop executes at most
`v.length` times, and each iteration takes time polynomial in `v.length`,
yielding `IsPolyTime F₀` and `∀ x, L x = true ↔ ∃ v, F₀ v = x`.
-/

namespace OMA.P_ComplexityTheory_NP_ne_coNP_R1_H2_R1_H1

open ComplexityTheory BitstringEncoding Turing

/- ### Section 1: Generic step-relation and polynomial monotonicity helpers -/

private lemma rIn_refl {α : Type} {f : α → Option α} (a : α) :
    ∃ n ≤ 0, (flip bind f)^[n] (some a) = some a :=
  ⟨0, le_rfl, rfl⟩

private lemma rIn_single {α : Type} {f : α → Option α} {a b : α} (h : f a = some b) :
    ∃ n ≤ 1, (flip bind f)^[n] (some a) = some b :=
  ⟨1, le_rfl, h⟩

private lemma rIn_trans {α : Type} {f : α → Option α} {a b : α} {c : Option α} {m₁ m₂ : ℕ}
    (h₁ : ∃ n ≤ m₁, (flip bind f)^[n] (some a) = some b)
    (h₂ : ∃ n ≤ m₂, (flip bind f)^[n] (some b) = c) :
    ∃ n ≤ m₁ + m₂, (flip bind f)^[n] (some a) = c := by
  obtain ⟨n₁, hn₁, e₁⟩ := h₁
  obtain ⟨n₂, hn₂, e₂⟩ := h₂
  refine ⟨n₂ + n₁, by omega, ?_⟩
  rw [Function.iterate_add_apply, e₁, e₂]

private lemma rIn_mono {α : Type} {f : α → Option α} {a : α} {b : Option α} {m m' : ℕ}
    (h : ∃ n ≤ m, (flip bind f)^[n] (some a) = b) (hm : m ≤ m') :
    ∃ n ≤ m', (flip bind f)^[n] (some a) = b := by
  obtain ⟨n, hn, e⟩ := h
  exact ⟨n, hn.trans hm, e⟩

private lemma eval_mono (q : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : q.eval a ≤ q.eval b := by
  induction q using Polynomial.induction_on' with
  | add p r hp hr =>
    simp only [Polynomial.eval_add]
    exact Nat.add_le_add hp hr
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)

private lemma poly_eval_eq_sum (p : Polynomial ℕ) (n : ℕ) :
    p.eval n = ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * n ^ i := by
  rw [Polynomial.eval_eq_sum_range]

/- ### Section 2: Bitstring encoding and binary enumeration lemmas -/

private lemma bitEncode_list_nil : bitEncode ([] : List Bool) = [] := rfl

private lemma bitEncode_list_cons (b : Bool) (l : List Bool) :
    bitEncode (b :: l) = true :: b :: false :: bitEncode l := rfl

private lemma bitEncode_bool (b : Bool) : bitEncode b = [b] := rfl

private lemma bitEncode_pair (x w : List Bool) :
    bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl

private lemma delimit_bitEncode_nil : delimit (bitEncode ([] : List Bool)) = [false] := rfl

private lemma delimit_bitEncode_cons (b : Bool) (l : List Bool) :
    delimit (bitEncode (b :: l)) =
      true :: true :: true :: b :: true :: false :: delimit (bitEncode l) := rfl

private lemma bitEncode_pair_length (x w : List Bool) :
    (bitEncode (x, w)).length = 6 * x.length + 3 * w.length + 1 := by
  rw [bitEncode_pair, List.length_append, length_delimit,
    OMA.R_ComplexityTheory_NP_ne_coNP_R1.word_encoding_length,
    OMA.R_ComplexityTheory_NP_ne_coNP_R1.word_encoding_length]
  omega

private lemma undelimit_length_le_aux (N : ℕ) :
    ∀ {v x pad : List Bool}, v.length ≤ N → undelimit v = some (x, pad) →
    x.length + pad.length ≤ v.length := by
  induction N with
  | zero =>
    intro v x pad hv h
    have hv0 : v = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hv)
    subst hv0; simp [undelimit] at h
  | succ N ih =>
    intro v x pad hv h
    cases v with
    | nil => simp [undelimit] at h
    | cons a t =>
      cases a with
      | false =>
        simp [undelimit] at h
        rcases h with ⟨rfl, rfl⟩
        simp
      | true =>
        cases t with
        | nil => simp [undelimit] at h
        | cons b rest =>
          simp only [undelimit, Option.map_eq_some_iff] at h
          rcases h with ⟨⟨x', pad'⟩, hrest, hpair⟩
          rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
          have hih := ih (by simp only [List.length_cons] at hv; omega) hrest
          simp only [List.length_cons] at *
          omega

private lemma undelimit_length_le {v x pad : List Bool} (h : undelimit v = some (x, pad)) :
    x.length + pad.length ≤ v.length :=
  undelimit_length_le_aux v.length le_rfl h

private def bitsToNat : List Bool → ℕ
  | [] => 0
  | b :: t => (if b then 1 else 0) + 2 * bitsToNat t

private def natToBits : ℕ → ℕ → List Bool
  | 0, _ => []
  | k + 1, m => (m % 2 == 1) :: natToBits k (m / 2)

private lemma natToBits_length (k m : ℕ) : (natToBits k m).length = k := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih => simp [natToBits, ih]

private lemma natToBits_zero (k : ℕ) : natToBits k 0 = List.replicate k false := by
  induction k with
  | zero => rfl
  | succ k ih => simp [natToBits, ih, List.replicate_succ]

private lemma bitsToNat_lt (w : List Bool) : bitsToNat w < 2 ^ w.length := by
  induction w with
  | nil => simp [bitsToNat]
  | cons b t ih =>
    cases b <;> simp [bitsToNat, pow_succ] <;> omega

private lemma natToBits_bitsToNat (w : List Bool) : natToBits w.length (bitsToNat w) = w := by
  induction w with
  | nil => rfl
  | cons b t ih =>
    cases b
    · simp only [List.length_cons, bitsToNat, Bool.false_eq_true, ↓reduceIte, zero_add, natToBits]
      have h1 : (2 * bitsToNat t) % 2 = 0 := by omega
      have h2 : (2 * bitsToNat t) / 2 = bitsToNat t := by omega
      simp [h1, h2, ih]
    · simp only [List.length_cons, bitsToNat, ↓reduceIte, natToBits]
      have h1 : (1 + 2 * bitsToNat t) % 2 = 1 := by omega
      have h2 : (1 + 2 * bitsToNat t) / 2 = bitsToNat t := by omega
      simp [h1, h2, ih]

private def nextBin : List Bool → Option (List Bool)
  | [] => none
  | false :: t => some (true :: t)
  | true :: t => (nextBin t).map (false :: ·)

private lemma nextBin_natToBits_lt (k m : ℕ) (hm : m + 1 < 2 ^ k) :
    nextBin (natToBits k m) = some (natToBits k (m + 1)) := by
  induction k generalizing m with
  | zero => simp at hm
  | succ k ih =>
    by_cases hpar : m % 2 = 0
    · have h1 : (m % 2 == 1) = false := by simp [hpar]
      have h2 : ((m + 1) % 2 == 1) = true := by
        have : (m + 1) % 2 = 1 := by omega
        simp [this]
      have h3 : (m + 1) / 2 = m / 2 := by omega
      simp [natToBits, h1, h2, h3, nextBin]
    · have hm1 : m % 2 = 1 := by omega
      have h1 : (m % 2 == 1) = true := by simp [hm1]
      have h2 : ((m + 1) % 2 == 1) = false := by
        have : (m + 1) % 2 = 0 := by omega
        simp [this]
      have h3 : (m + 1) / 2 = m / 2 + 1 := by omega
      have hlt : m / 2 + 1 < 2 ^ k := by
        rw [pow_succ'] at hm
        omega
      simp [natToBits, h1, h2, h3, nextBin, ih (m / 2) hlt]

private lemma nextBin_natToBits_max (k : ℕ) :
    natToBits k (2 ^ k - 1) = List.replicate k true := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hodd : (2 ^ (k + 1) - 1) % 2 = 1 := by
      rw [pow_succ']
      omega
    have hdiv : (2 ^ (k + 1) - 1) / 2 = 2 ^ k - 1 := by
      rw [pow_succ']
      omega
    simp [natToBits, hodd, hdiv, ih, List.replicate_succ]

/- ### Section 3: Explicit `FinTM2` construction for the brute-force padded proof system -/

section Machine

variable (p : Polynomial ℕ)
variable (R : List Bool × List Bool → Bool)
variable (M : TM2ComputableInPolyTime
  (BitstringEncoding.toEncoding (α := List Bool × List Bool)).encode
  (BitstringEncoding.toEncoding (α := Bool)).encode R)
variable (a : List Bool)

private abbrev D (p : Polynomial ℕ) : ℕ := p.natDegree

/-- Controller stack names (`Fin 6`) plus the embedded verifier's stacks. -/
private abbrev K_N (M : TM2ComputableInPolyTime
    (BitstringEncoding.toEncoding (α := List Bool × List Bool)).encode
    (BitstringEncoding.toEncoding (α := Bool)).encode R) : Type :=
  Fin 6 ⊕ M.tm.K

private abbrev kIO : K_N R M := Sum.inl 0
private abbrev kX : K_N R M := Sum.inl 1
private abbrev kW : K_N R M := Sum.inl 2
private abbrev kREM : K_N R M := Sum.inl 3
private abbrev kU : K_N R M := Sum.inl 4
private abbrev kS : K_N R M := Sum.inl 5

private abbrev G_N (R : List Bool × List Bool → Bool)
    (M : TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding (α := List Bool × List Bool)).encode
      (BitstringEncoding.toEncoding (α := Bool)).encode R) : K_N R M → Type :=
  fun k => Sum.casesOn (motive := fun _ => Type) k (fun _ => Bool) (fun mk => M.tm.Γ mk)

/-- Fixed controller labels (17 states). -/
private inductive FixedLbl : Type
  | parse | drainS | loopStart | encW | restW | encX | restX | afterM
  | incW | pourU | okIO | okU | okWriteX | failIO | failX | failW | failRem
  deriving DecidableEq

private def fixedLblEquiv : FixedLbl ≃ Fin 17 where
  toFun
    | .parse => 0 | .drainS => 1 | .loopStart => 2 | .encW => 3 | .restW => 4
    | .encX => 5 | .restX => 6 | .afterM => 7 | .incW => 8 | .pourU => 9
    | .okIO => 10 | .okU => 11 | .okWriteX => 12 | .failIO => 13 | .failX => 14
    | .failW => 15 | .failRem => 16
  invFun i := match i.1 with
    | 0 => .parse | 1 => .drainS | 2 => .loopStart | 3 => .encW | 4 => .restW
    | 5 => .encX | 6 => .restX | 7 => .afterM | 8 => .incW | 9 => .pourU
    | 10 => .okIO | 11 => .okU | 12 => .okWriteX | 13 => .failIO | 14 => .failX
    | 15 => .failW | _ => .failRem
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

private abbrev lParse : FixedLbl := .parse
private abbrev lDrainS : FixedLbl := .drainS
private abbrev lLoopStart : FixedLbl := .loopStart
private abbrev lEncW : FixedLbl := .encW
private abbrev lRestW : FixedLbl := .restW
private abbrev lEncX : FixedLbl := .encX
private abbrev lRestX : FixedLbl := .restX
private abbrev lAfterM : FixedLbl := .afterM
private abbrev lIncW : FixedLbl := .incW
private abbrev lPourU : FixedLbl := .pourU
private abbrev lOkIO : FixedLbl := .okIO
private abbrev lOkU : FixedLbl := .okU
private abbrev lOkWriteX : FixedLbl := .okWriteX
private abbrev lFailIO : FixedLbl := .failIO
private abbrev lFailX : FixedLbl := .failX
private abbrev lFailW : FixedLbl := .failW
private abbrev lFailRem : FixedLbl := .failRem

private inductive PolyPh : Type
  | addC | mulOuter | copyX | restX
  deriving DecidableEq

private def polyPhEquiv : PolyPh ≃ Fin 4 where
  toFun
    | .addC => 0 | .mulOuter => 1 | .copyX => 2 | .restX => 3
  invFun i := match i.1 with
    | 0 => .addC | 1 => .mulOuter | 2 => .copyX | _ => .restX
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- All machine labels: fixed controller labels, polynomial-eval loop labels, and `M`'s labels. -/
private abbrev Λ_N (p : Polynomial ℕ) (R : List Bool × List Bool → Bool)
    (M : TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding (α := List Bool × List Bool)).encode
      (BitstringEncoding.toEncoding (α := Bool)).encode R) : Type :=
  (FixedLbl ⊕ (Fin (p.natDegree + 1) × PolyPh)) ⊕ M.tm.Λ

private abbrev σ_N (R : List Bool × List Bool → Bool)
    (M : TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding (α := List Bool × List Bool)).encode
      (BitstringEncoding.toEncoding (α := Bool)).encode R) : Type :=
  Option Bool × M.tm.σ

private def pushTrues (c : ℕ) (q : TM2.Stmt (G_N R M) (Λ_N p R M) (σ_N R M)) :
    TM2.Stmt (G_N R M) (Λ_N p R M) (σ_N R M) :=
  match c with
  | 0 => q
  | c + 1 => TM2.Stmt.push (kREM R M) (fun _ => true) (pushTrues c q)

private def writeOut (u : List Bool) : TM2.Stmt (G_N R M) (Λ_N p R M) (σ_N R M) :=
  u.foldr (fun d st => TM2.Stmt.push (kIO R M) (fun _ => d) st) TM2.Stmt.halt

private def liftStmt :
    TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ → TM2.Stmt (G_N R M) (Λ_N p R M) (σ_N R M)
  | .push k f q => TM2.Stmt.push (Sum.inr k) (fun v => f v.2) (liftStmt q)
  | .peek k f q => TM2.Stmt.peek (Sum.inr k) (fun v o => (v.1, f v.2 o)) (liftStmt q)
  | .pop k f q => TM2.Stmt.pop (Sum.inr k) (fun v o => (v.1, f v.2 o)) (liftStmt q)
  | .load afn q => TM2.Stmt.load (fun v => (v.1, afn v.2)) (liftStmt q)
  | .branch f q₁ q₂ => TM2.Stmt.branch (fun v => f v.2) (liftStmt q₁) (liftStmt q₂)
  | .goto f => TM2.Stmt.goto (fun v => Sum.inr (f v.2))
  | .halt => TM2.Stmt.goto (fun _ => Sum.inl (Sum.inl lAfterM))

private def prog : Λ_N p R M → TM2.Stmt (G_N R M) (Λ_N p R M) (σ_N R M)
  | Sum.inr l => liftStmt p R M (M.tm.m l)
  | Sum.inl (Sum.inr (i, .addC)) =>
    TM2.Stmt.pop (kU R M) (fun v o => (o, v.2)) <|
      TM2.Stmt.branch (fun v => v.1.isSome)
        (TM2.Stmt.push (kS R M) (fun _ => true) <|
          pushTrues p R M (p.coeff i.1) <|
            TM2.Stmt.goto fun _ => Sum.inl (Sum.inr (i, .addC)))
        (if i.1 < p.natDegree then
          TM2.Stmt.goto fun _ => Sum.inl (Sum.inr (i, .mulOuter))
        else
          TM2.Stmt.goto fun _ => Sum.inl (Sum.inl lDrainS))
  | Sum.inl (Sum.inr (i, .mulOuter)) =>
    TM2.Stmt.pop (kS R M) (fun v o => (o, v.2)) <|
      TM2.Stmt.branch (fun v => v.1.isSome)
        (TM2.Stmt.goto fun _ => Sum.inl (Sum.inr (i, .copyX)))
        (if h : i.1 < p.natDegree then
          TM2.Stmt.goto fun _ => Sum.inl (Sum.inr (⟨i.1 + 1, by omega⟩, .addC))
        else
          TM2.Stmt.goto fun _ => Sum.inl (Sum.inl lDrainS))
  | Sum.inl (Sum.inr (i, .copyX)) =>
    TM2.Stmt.pop (kX R M) (fun v o => (o, v.2)) <|
      TM2.Stmt.branch (fun v => v.1.isSome)
        (TM2.Stmt.push (kW R M) (fun v => v.1.getD false) <|
          TM2.Stmt.push (kU R M) (fun _ => true) <|
            TM2.Stmt.goto fun _ => Sum.inl (Sum.inr (i, .copyX)))
        (TM2.Stmt.goto fun _ => Sum.inl (Sum.inr (i, .restX)))
  | Sum.inl (Sum.inr (i, .restX)) =>
    TM2.Stmt.pop (kW R M) (fun v o => (o, v.2)) <|
      TM2.Stmt.branch (fun v => v.1.isSome)
        (TM2.Stmt.push (kX R M) (fun v => v.1.getD false) <|
          TM2.Stmt.goto fun _ => Sum.inl (Sum.inr (i, .restX)))
        (TM2.Stmt.goto fun _ => Sum.inl (Sum.inr (i, .mulOuter)))
  | Sum.inl (Sum.inl .parse) =>
    TM2.Stmt.pop (kIO R M) (fun v o => (o, v.2)) <|
      TM2.Stmt.branch (fun v => v.1.isSome)
        (TM2.Stmt.pop (kIO R M) (fun v o => (o, v.2)) <|
          TM2.Stmt.pop (kIO R M) (fun v _ => v) <|
            TM2.Stmt.branch (fun v => v.1 == some true)
              (TM2.Stmt.pop (kIO R M) (fun v o => (o, v.2)) <|
                TM2.Stmt.branch (fun v => v.1.isSome)
                  (TM2.Stmt.pop (kIO R M) (fun v o => (o, v.2)) <|
                    TM2.Stmt.pop (kIO R M) (fun v _ => v) <|
                      TM2.Stmt.push (kX R M) (fun v => v.1.getD false) <|
                        TM2.Stmt.goto fun _ => Sum.inl (Sum.inl lParse))
                  (TM2.Stmt.goto fun _ => Sum.inl (Sum.inl lFailIO)))
              (TM2.Stmt.push (kU R M) (fun _ => true) <|
                TM2.Stmt.goto fun _ => Sum.inl (Sum.inr (⟨0, Nat.succ_pos _⟩, .addC))))
        (TM2.Stmt.goto fun _ => Sum.inl (Sum.inl lFailIO))
  | Sum.inl (Sum.inl .drainS) =>
    TM2.Stmt.pop (kS R M) (fun v o => (o, v.2)) <|
      TM2.Stmt.branch (fun v => v.1.isSome)
        (TM2.Stmt.goto fun _ => Sum.inl (Sum.inl lDrainS))
        (TM2.Stmt.goto fun _ => Sum.inl (Sum.inl lLoopStart))
  | Sum.inl (Sum.inl .loopStart) =>
    TM2.Stmt.pop (kIO R M) (fun v o => (o, v.2)) <|
      TM2.Stmt.branch (fun v => v.1.isSome)
        (TM2.Stmt.pop (kIO R M) (fun v _ => v) <|
          TM2.Stmt.pop (kIO R M) (fun v _ => v) <|
            TM2.Stmt.goto fun _ => Sum.inl (Sum.inl lEncW))
        (TM2.Stmt.goto fun _ => Sum.inl (Sum.inl lFailIO))
  | Sum.inl (Sum.inl .encW) =>
    TM2.Stmt.pop (kW R M) (fun v o => (o, v.2)) <|
      TM2.Stmt.branch (fun v => v.1.isSome)
        (TM2.Stmt.push (kS R M) (fun v => v.1.getD false) <|
          TM2.Stmt.push (Sum.inr M.tm.k₀) (fun _ => M.inputAlphabet.symm false) <|
            TM2.Stmt.push (Sum.inr M.tm.k₀) (fun v => M.inputAlphabet.symm (v.1.getD false)) <|
              TM2.Stmt.push (Sum.inr M.tm.k₀) (fun _ => M.inputAlphabet.symm true) <|
                TM2.Stmt.goto fun _ => Sum.inl (Sum.inl lEncW))
        (TM2.Stmt.push (Sum.inr M.tm.k₀) (fun _ => M.inputAlphabet.symm false) <|
          TM2.Stmt.goto fun _ => Sum.inl (Sum.inl lRestW))
  | Sum.inl (Sum.inl .restW) =>
    TM2.Stmt.pop (kS R M) (fun v o => (o, v.2)) <|
      TM2.Stmt.branch (fun v => v.1.isSome)
        (TM2.Stmt.push (kW R M) (fun v => v.1.getD false) <|
          TM2.Stmt.goto fun _ => Sum.inl (Sum.inl lRestW))
        (TM2.Stmt.goto fun _ => Sum.inl (Sum.inl lEncX))
  | Sum.inl (Sum.inl .encX) =>
    TM2.Stmt.pop (kX R M) (fun v o => (o, v.2)) <|
      TM2.Stmt.branch (fun v => v.1.isSome)
        (TM2.Stmt.push (kS R M) (fun v => v.1.getD false) <|
          TM2.Stmt.push (Sum.inr M.tm.k₀) (fun _ => M.inputAlphabet.symm false) <|
            TM2.Stmt.push (Sum.inr M.tm.k₀) (fun _ => M.inputAlphabet.symm true) <|
              TM2.Stmt.push (Sum.inr M.tm.k₀) (fun v => M.inputAlphabet.symm (v.1.getD false)) <|
                TM2.Stmt.push (Sum.inr M.tm.k₀) (fun _ => M.inputAlphabet.symm true) <|
                  TM2.Stmt.push (Sum.inr M.tm.k₀) (fun _ => M.inputAlphabet.symm true) <|
                    TM2.Stmt.push (Sum.inr M.tm.k₀) (fun _ => M.inputAlphabet.symm true) <|
                      TM2.Stmt.goto fun _ => Sum.inl (Sum.inl lEncX))
        (TM2.Stmt.goto fun _ => Sum.inl (Sum.inl lRestX))
  | Sum.inl (Sum.inl .restX) =>
    TM2.Stmt.pop (kS R M) (fun v o => (o, v.2)) <|
      TM2.Stmt.branch (fun v => v.1.isSome)
        (TM2.Stmt.push (kX R M) (fun v => v.1.getD false) <|
          TM2.Stmt.goto fun _ => Sum.inl (Sum.inl lRestX))
        (TM2.Stmt.goto fun _ => Sum.inr M.tm.main)
  | Sum.inl (Sum.inl .afterM) =>
    TM2.Stmt.pop (Sum.inr M.tm.k₁) (fun _ o => (o.map M.outputAlphabet, M.tm.initialState)) <|
      TM2.Stmt.branch (fun v => v.1 == some true)
        (TM2.Stmt.goto fun _ => Sum.inl (Sum.inl lFailIO))
        (TM2.Stmt.goto fun _ => Sum.inl (Sum.inl lIncW))
  | Sum.inl (Sum.inl .incW) =>
    TM2.Stmt.pop (kW R M) (fun v o => (o, v.2)) <|
      TM2.Stmt.branch (fun v => v.1.isSome)
        (TM2.Stmt.branch (fun v => v.1 == some true)
          (TM2.Stmt.push (kU R M) (fun _ => false) <|
            TM2.Stmt.goto fun _ => Sum.inl (Sum.inl lIncW))
          (TM2.Stmt.push (kW R M) (fun _ => true) <|
            TM2.Stmt.goto fun _ => Sum.inl (Sum.inl lPourU)))
        (TM2.Stmt.pop (kREM R M) (fun v o => (o, v.2)) <|
          TM2.Stmt.branch (fun v => v.1.isSome)
            (TM2.Stmt.push (kU R M) (fun _ => false) <|
              TM2.Stmt.goto fun _ => Sum.inl (Sum.inl lPourU))
            (TM2.Stmt.goto fun _ => Sum.inl (Sum.inl lOkIO)))
  | Sum.inl (Sum.inl .pourU) =>
    TM2.Stmt.pop (kU R M) (fun v o => (o, v.2)) <|
      TM2.Stmt.branch (fun v => v.1.isSome)
        (TM2.Stmt.push (kW R M) (fun v => v.1.getD false) <|
          TM2.Stmt.goto fun _ => Sum.inl (Sum.inl lPourU))
        (TM2.Stmt.goto fun _ => Sum.inl (Sum.inl lLoopStart))
  | Sum.inl (Sum.inl .okIO) =>
    TM2.Stmt.pop (kIO R M) (fun v o => (o, v.2)) <|
      TM2.Stmt.branch (fun v => v.1.isSome)
        (TM2.Stmt.goto fun _ => Sum.inl (Sum.inl lOkIO))
        (TM2.Stmt.goto fun _ => Sum.inl (Sum.inl lOkU))
  | Sum.inl (Sum.inl .okU) =>
    TM2.Stmt.pop (kU R M) (fun v o => (o, v.2)) <|
      TM2.Stmt.branch (fun v => v.1.isSome)
        (TM2.Stmt.goto fun _ => Sum.inl (Sum.inl lOkU))
        (TM2.Stmt.goto fun _ => Sum.inl (Sum.inl lOkWriteX))
  | Sum.inl (Sum.inl .okWriteX) =>
    TM2.Stmt.pop (kX R M) (fun v o => (o, v.2)) <|
      TM2.Stmt.branch (fun v => v.1.isSome)
        (TM2.Stmt.push (kIO R M) (fun _ => false) <|
          TM2.Stmt.push (kIO R M) (fun v => v.1.getD false) <|
            TM2.Stmt.push (kIO R M) (fun _ => true) <|
              TM2.Stmt.goto fun _ => Sum.inl (Sum.inl lOkWriteX))
        TM2.Stmt.halt
  | Sum.inl (Sum.inl .failIO) =>
    TM2.Stmt.pop (kIO R M) (fun v o => (o, v.2)) <|
      TM2.Stmt.branch (fun v => v.1.isSome)
        (TM2.Stmt.goto fun _ => Sum.inl (Sum.inl lFailIO))
        (TM2.Stmt.goto fun _ => Sum.inl (Sum.inl lFailX))
  | Sum.inl (Sum.inl .failX) =>
    TM2.Stmt.pop (kX R M) (fun v o => (o, v.2)) <|
      TM2.Stmt.branch (fun v => v.1.isSome)
        (TM2.Stmt.goto fun _ => Sum.inl (Sum.inl lFailX))
        (TM2.Stmt.goto fun _ => Sum.inl (Sum.inl lFailW))
  | Sum.inl (Sum.inl .failW) =>
    TM2.Stmt.pop (kW R M) (fun v o => (o, v.2)) <|
      TM2.Stmt.branch (fun v => v.1.isSome)
        (TM2.Stmt.goto fun _ => Sum.inl (Sum.inl lFailW))
        (TM2.Stmt.goto fun _ => Sum.inl (Sum.inl lFailRem))
  | Sum.inl (Sum.inl .failRem) =>
    TM2.Stmt.pop (kREM R M) (fun v o => (o, v.2)) <|
      TM2.Stmt.branch (fun v => v.1.isSome)
        (TM2.Stmt.goto fun _ => Sum.inl (Sum.inl lFailRem))
        (writeOut p R M (bitEncode a).reverse)

private abbrev tmN : FinTM2 :=
  letI : Fintype FixedLbl := Fintype.ofEquiv (Fin 17) fixedLblEquiv.symm
  letI : Fintype PolyPh := Fintype.ofEquiv (Fin 4) polyPhEquiv.symm
  letI : Fintype M.tm.K := M.tm.kFin
  letI : Fintype M.tm.Λ := M.tm.ΛFin
  letI : Fintype M.tm.σ := M.tm.σFin
  letI : DecidableEq M.tm.K := M.tm.kDecidableEq
  { K := K_N R M
    k₀ := kIO R M
    k₁ := kIO R M
    Γ := G_N R M
    Λ := Λ_N p R M
    main := Sum.inl (Sum.inl lParse)
    σ := σ_N R M
    initialState := (none, M.tm.initialState)
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := prog p R M a }

/- ### Section 4: Stack helpers and simulation lemmas -/

private def empM : ∀ k : M.tm.K, List (M.tm.Γ k) := fun _ => []

private def mkStk (io x w rem u s : List Bool) (S : ∀ k : M.tm.K, List (M.tm.Γ k)) :
    ∀ k : K_N R M, List (G_N R M k)
  | Sum.inl 0 => io
  | Sum.inl 1 => x
  | Sum.inl 2 => w
  | Sum.inl 3 => rem
  | Sum.inl 4 => u
  | Sum.inl 5 => s
  | Sum.inr k => S k

private def mkCfg (lbl : Option (Λ_N p R M)) (reg : Option Bool) (mv : M.tm.σ)
    (io x w rem u s : List Bool) (S : ∀ k : M.tm.K, List (M.tm.Γ k)) :
    (tmN p R M a).Cfg :=
  ⟨lbl, (reg, mv), mkStk R M io x w rem u s S⟩

private lemma upd_io {inst : DecidableEq (K_N R M)} (io x w rem u s io' : List Bool)
    (S : ∀ k, List (M.tm.Γ k)) :
    @Function.update (K_N R M) (fun k => List (G_N R M k)) inst
      (mkStk R M io x w rem u s S) (kIO R M) io' =
      mkStk R M io' x w rem u s S := by
  funext k; rcases k with j | k
  · fin_cases j <;> simp [Function.update, mkStk]
  · simp [Function.update, mkStk]

private lemma upd_x {inst : DecidableEq (K_N R M)} (io x w rem u s x' : List Bool)
    (S : ∀ k, List (M.tm.Γ k)) :
    @Function.update (K_N R M) (fun k => List (G_N R M k)) inst
      (mkStk R M io x w rem u s S) (kX R M) x' =
      mkStk R M io x' w rem u s S := by
  funext k; rcases k with j | k
  · fin_cases j <;> simp [Function.update, mkStk]
  · simp [Function.update, mkStk]

private lemma upd_w {inst : DecidableEq (K_N R M)} (io x w rem u s w' : List Bool)
    (S : ∀ k, List (M.tm.Γ k)) :
    @Function.update (K_N R M) (fun k => List (G_N R M k)) inst
      (mkStk R M io x w rem u s S) (kW R M) w' =
      mkStk R M io x w' rem u s S := by
  funext k; rcases k with j | k
  · fin_cases j <;> simp [Function.update, mkStk]
  · simp [Function.update, mkStk]

private lemma upd_rem {inst : DecidableEq (K_N R M)} (io x w rem u s rem' : List Bool)
    (S : ∀ k, List (M.tm.Γ k)) :
    @Function.update (K_N R M) (fun k => List (G_N R M k)) inst
      (mkStk R M io x w rem u s S) (kREM R M) rem' =
      mkStk R M io x w rem' u s S := by
  funext k; rcases k with j | k
  · fin_cases j <;> simp [Function.update, mkStk]
  · simp [Function.update, mkStk]

private lemma upd_u {inst : DecidableEq (K_N R M)} (io x w rem u s u' : List Bool)
    (S : ∀ k, List (M.tm.Γ k)) :
    @Function.update (K_N R M) (fun k => List (G_N R M k)) inst
      (mkStk R M io x w rem u s S) (kU R M) u' =
      mkStk R M io x w rem u' s S := by
  funext k; rcases k with j | k
  · fin_cases j <;> simp [Function.update, mkStk]
  · simp [Function.update, mkStk]

private lemma upd_s {inst : DecidableEq (K_N R M)} (io x w rem u s s' : List Bool)
    (S : ∀ k, List (M.tm.Γ k)) :
    @Function.update (K_N R M) (fun k => List (G_N R M k)) inst
      (mkStk R M io x w rem u s S) (kS R M) s' =
      mkStk R M io x w rem u s' S := by
  funext k; rcases k with j | k
  · fin_cases j <;> simp [Function.update, mkStk]
  · simp [Function.update, mkStk]

private lemma upd_sub {inst : DecidableEq (K_N R M)} {instM : DecidableEq M.tm.K}
    (io x w rem u s : List Bool) (S : ∀ k, List (M.tm.Γ k))
    (k₀ : M.tm.K) (val : List (M.tm.Γ k₀)) :
    @Function.update (K_N R M) (fun k => List (G_N R M k)) inst
      (mkStk R M io x w rem u s S) (Sum.inr k₀) val =
      mkStk R M io x w rem u s (@Function.update M.tm.K (fun k => List (M.tm.Γ k)) instM S k₀ val) := by
  funext k; rcases k with j | k
  · fin_cases j <;> simp [mkStk, Function.update]
  · by_cases hk : k = k₀
    · subst hk; simp [mkStk, Function.update]
    · simp [mkStk, Function.update, hk]

private lemma initList_eq (s : List Bool) :
    initList (tmN p R M a) s =
      mkCfg p R M a (some (Sum.inl (Sum.inl lParse))) none M.tm.initialState s [] [] [] [] [] (empM R M) := by
  cases h : initList (tmN p R M a) s with
  | mk l v stk =>
    have hl : l = some (Sum.inl (Sum.inl lParse)) := by
      simpa [initList, tmN] using (congrArg TM2.Cfg.l h).symm
    have hv : v = (none, M.tm.initialState) := by
      simpa [initList, tmN] using (congrArg TM2.Cfg.var h).symm
    have hstk : stk = mkStk R M s [] [] [] [] [] (empM R M) := by
      funext k
      have hk := (congrFun (congrArg TM2.Cfg.stk h) k).symm
      rcases k with j | k
      · fin_cases j
        · simp only [initList, tmN, mkStk] at hk ⊢; exact hk
        · simpa [initList, tmN, mkStk] using hk
        · simpa [initList, tmN, mkStk] using hk
        · simpa [initList, tmN, mkStk] using hk
        · simpa [initList, tmN, mkStk] using hk
        · simpa [initList, tmN, mkStk] using hk
      · simpa [initList, tmN, mkStk, empM] using hk
    subst hl; subst hv; subst hstk; rfl

private lemma haltList_eq (s : List Bool) :
    haltList (tmN p R M a) s =
      mkCfg p R M a none none M.tm.initialState s [] [] [] [] [] (empM R M) := by
  cases h : haltList (tmN p R M a) s with
  | mk l v stk =>
    have hl : l = none := by
      simpa [haltList, tmN] using (congrArg TM2.Cfg.l h).symm
    have hv : v = (none, M.tm.initialState) := by
      simpa [haltList, tmN] using (congrArg TM2.Cfg.var h).symm
    have hstk : stk = mkStk R M s [] [] [] [] [] (empM R M) := by
      funext k
      have hk := (congrFun (congrArg TM2.Cfg.stk h) k).symm
      rcases k with j | k
      · fin_cases j
        · simp only [haltList, tmN, mkStk] at hk ⊢; exact hk
        · simpa [haltList, tmN, mkStk] using hk
        · simpa [haltList, tmN, mkStk] using hk
        · simpa [haltList, tmN, mkStk] using hk
        · simpa [haltList, tmN, mkStk] using hk
        · simpa [haltList, tmN, mkStk] using hk
      · simpa [haltList, tmN, mkStk, empM] using hk
    subst hl; subst hv; subst hstk; rfl

private lemma stepAux_pushTrues {inst : DecidableEq (K_N R M)} (c : ℕ)
    (q : TM2.Stmt (G_N R M) (Λ_N p R M) (σ_N R M))
    (v : σ_N R M) (io x w rem u s : List Bool) (S : ∀ k, List (M.tm.Γ k)) :
    @TM2.stepAux (K_N R M) (G_N R M) (Λ_N p R M) (σ_N R M) inst
      (pushTrues p R M c q) v (mkStk R M io x w rem u s S) =
      @TM2.stepAux (K_N R M) (G_N R M) (Λ_N p R M) (σ_N R M) inst
        q v (mkStk R M io x w (List.replicate c true ++ rem) u s S) := by
  induction c generalizing rem with
  | zero => rfl
  | succ c ih =>
    simp only [pushTrues, TM2.stepAux, mkStk, upd_rem, ih]
    rw [List.replicate_succ', List.append_assoc, List.singleton_append]

private lemma stepAux_writeOut {inst : DecidableEq (K_N R M)} (u : List Bool) (v : σ_N R M)
    (io x w rem uu s : List Bool) (S : ∀ k, List (M.tm.Γ k)) :
    @TM2.stepAux (K_N R M) (G_N R M) (Λ_N p R M) (σ_N R M) inst
      (writeOut p R M u) v (mkStk R M io x w rem uu s S) =
      ⟨none, v, mkStk R M (u.reverse ++ io) x w rem uu s S⟩ := by
  induction u generalizing io with
  | nil => rfl
  | cons d t ih =>
    simp only [writeOut, List.foldr_cons, TM2.stepAux, mkStk, upd_io]
    change @TM2.stepAux (K_N R M) (G_N R M) (Λ_N p R M) (σ_N R M) inst
      (writeOut p R M t) v (mkStk R M (d :: io) x w rem uu s S) = _
    rw [ih (d :: io), List.reverse_cons, List.append_assoc, List.singleton_append]

private def liftCfg (io x w rem u s : List Bool) (reg : Option Bool) (c : M.tm.Cfg) :
    (tmN p R M a).Cfg :=
  mkCfg p R M a
    (some (match c.l with | some l => Sum.inr l | none => Sum.inl (Sum.inl lAfterM)))
    reg c.var io x w rem u s c.stk

private lemma lift_stepAux [DecidableEq (K_N R M)] [DecidableEq M.tm.K]
    (q : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ)
    (io x w rem u s : List Bool) (reg : Option Bool)
    (mv : M.tm.σ) (S : ∀ k, List (M.tm.Γ k)) :
    TM2.stepAux (liftStmt p R M q) (reg, mv) (mkStk R M io x w rem u s S) =
      liftCfg p R M a io x w rem u s reg (TM2.stepAux q mv S) := by
  induction q generalizing mv S with
  | push k f q ih =>
    simp only [liftStmt, TM2.stepAux, mkStk, upd_sub]
    exact ih mv (Function.update S k (f mv :: S k))
  | peek k f q ih =>
    simp only [liftStmt, TM2.stepAux, mkStk]
    exact ih (f mv (S k).head?) S
  | pop k f q ih =>
    simp only [liftStmt, TM2.stepAux, mkStk, upd_sub]
    exact ih (f mv (S k).head?) (Function.update S k (S k).tail)
  | load f q ih =>
    simp only [liftStmt, TM2.stepAux]
    exact ih (f mv) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    cases hf : f mv <;> simp only [liftStmt, TM2.stepAux, hf, Bool.cond_false, Bool.cond_true]
    · exact ih₂ mv S
    · exact ih₁ mv S
  | goto f =>
    simp only [liftStmt, TM2.stepAux, liftCfg, mkCfg]
  | halt =>
    simp only [liftStmt, TM2.stepAux, liftCfg, mkCfg]

private lemma lift_run (io x w rem u s : List Bool) (reg : Option Bool)
    (n : ℕ) (c d : M.tm.Cfg)
    (h : (flip bind M.tm.step)^[n] (some c) = some d) :
    (flip bind (tmN p R M a).step)^[n] (some (liftCfg p R M a io x w rem u s reg c)) =
      some (liftCfg p R M a io x w rem u s reg d) := by
  let _ : DecidableEq M.tm.K := M.tm.kDecidableEq
  induction n generalizing c with
  | zero =>
    change some c = some d at h
    cases Option.some.inj h
    rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    simp only [flip, Option.bind_eq_bind, Option.bind_some] at h ⊢
    cases hc : c.l with
    | none =>
      have hstep : M.tm.step c = none := by
        cases c; simp [FinTM2.step, TM2.step] at hc ⊢; subst hc; rfl
      rw [hstep] at h
      have hnone : ∀ k, (flip Option.bind M.tm.step)^[k] none = none := fun k => by
        induction k with
        | zero => rfl
        | succ k ihk => rw [Function.iterate_succ_apply]; exact ihk
      rw [hnone] at h
      cases h
    | some l =>
      have hstepM : M.tm.step c = some (TM2.stepAux (M.tm.m l) c.var c.stk) := by
        cases c; simp only at hc; subst hc; rfl
      have hstepN : (tmN p R M a).step (liftCfg p R M a io x w rem u s reg c) =
          some (liftCfg p R M a io x w rem u s reg (TM2.stepAux (M.tm.m l) c.var c.stk)) := by
        dsimp only [liftCfg, mkCfg, FinTM2.step, TM2.step, tmN]
        rw [hc]
        dsimp only [prog]
        exact congrArg some (lift_stepAux p R M a (M.tm.m l) io x w rem u s reg c.var c.stk)
      rw [hstepM] at h
      rw [hstepN]
      exact ih _ h

/- ### Section 5: Phase 1, Phase 2, Phase 3, and Phase 4 execution lemmas -/

private lemma drain_io_ok (reg : Option Bool) (io x u : List Bool) :
    ∃ n ≤ io.length + 1,
      (flip bind (tmN p R M a).step)^[n]
        (some (mkCfg p R M a (some (Sum.inl (Sum.inl lOkIO))) reg M.tm.initialState io x [] [] u [] (empM R M))) =
      some (mkCfg p R M a (some (Sum.inl (Sum.inl lOkU))) none M.tm.initialState [] x [] [] u [] (empM R M)) := by
  induction io generalizing reg with
  | nil =>
    refine rIn_single ?_
    simp [FinTM2.step, TM2.step, TM2.stepAux, tmN, prog, mkCfg, mkStk, upd_io]; rfl
  | cons b io ih =>
    have h1 : (tmN p R M a).step
        (mkCfg p R M a (some (Sum.inl (Sum.inl lOkIO))) reg M.tm.initialState (b :: io) x [] [] u [] (empM R M)) =
        some (mkCfg p R M a (some (Sum.inl (Sum.inl lOkIO))) (some b) M.tm.initialState io x [] [] u [] (empM R M)) := by
      simp [FinTM2.step, TM2.step, TM2.stepAux, tmN, prog, mkCfg, mkStk, upd_io]; rfl
    exact rIn_mono (rIn_trans (rIn_single h1) (ih (some b))) (by simp; omega)

private lemma drain_u_ok (reg : Option Bool) (x u : List Bool) :
    ∃ n ≤ u.length + 1,
      (flip bind (tmN p R M a).step)^[n]
        (some (mkCfg p R M a (some (Sum.inl (Sum.inl lOkU))) reg M.tm.initialState [] x [] [] u [] (empM R M))) =
      some (mkCfg p R M a (some (Sum.inl (Sum.inl lOkWriteX))) none M.tm.initialState [] x [] [] [] [] (empM R M)) := by
  induction u generalizing reg with
  | nil =>
    refine rIn_single ?_
    simp [FinTM2.step, TM2.step, TM2.stepAux, tmN, prog, mkCfg, mkStk, upd_u]; rfl
  | cons b u ih =>
    have h1 : (tmN p R M a).step
        (mkCfg p R M a (some (Sum.inl (Sum.inl lOkU))) reg M.tm.initialState [] x [] [] (b :: u) [] (empM R M)) =
        some (mkCfg p R M a (some (Sum.inl (Sum.inl lOkU))) (some b) M.tm.initialState [] x [] [] u [] (empM R M)) := by
      simp [FinTM2.step, TM2.step, TM2.stepAux, tmN, prog, mkCfg, mkStk, upd_u]; rfl
    exact rIn_mono (rIn_trans (rIn_single h1) (ih (some b))) (by simp; omega)

private lemma write_x_ok (reg : Option Bool) (acc x : List Bool) :
    ∃ n ≤ x.length + 1,
      (flip bind (tmN p R M a).step)^[n]
        (some (mkCfg p R M a (some (Sum.inl (Sum.inl lOkWriteX))) reg M.tm.initialState acc x [] [] [] [] (empM R M))) =
      some (haltList (tmN p R M a) (bitEncode x.reverse ++ acc)) := by
  induction x generalizing reg acc with
  | nil =>
    rw [List.reverse_nil, bitEncode_list_nil, List.nil_append, haltList_eq]
    refine rIn_single ?_
    simp [FinTM2.step, TM2.step, TM2.stepAux, tmN, prog, mkCfg, mkStk, upd_x]; rfl
  | cons b t ih =>
    have h1 : (tmN p R M a).step
        (mkCfg p R M a (some (Sum.inl (Sum.inl lOkWriteX))) reg M.tm.initialState acc (b :: t) [] [] [] [] (empM R M)) =
        some (mkCfg p R M a (some (Sum.inl (Sum.inl lOkWriteX))) (some b) M.tm.initialState
          (true :: b :: false :: acc) t [] [] [] [] (empM R M)) := by
      simp [FinTM2.step, TM2.step, TM2.stepAux, tmN, prog, mkCfg, mkStk, upd_x, upd_io]; rfl
    have h2 := ih (some b) (true :: b :: false :: acc)
    have henc : bitEncode (b :: t).reverse ++ acc = bitEncode t.reverse ++ (true :: b :: false :: acc) := by
      rw [List.reverse_cons]
      have hcat : ∀ l₁ l₂ : List Bool, bitEncode (l₁ ++ l₂) = bitEncode l₁ ++ bitEncode l₂ := fun l₁ l₂ => by
        induction l₁ with
        | nil => rfl
        | cons c rest ihr => simp [bitEncode_list_cons, ihr]
      rw [hcat, List.append_assoc]
      rfl
    rw [henc]
    exact rIn_mono (rIn_trans (rIn_single h1) h2) (by simp; omega)

private lemma ok_run (reg : Option Bool) (io x u : List Bool) :
    ∃ n ≤ io.length + u.length + x.length + 3,
      (flip bind (tmN p R M a).step)^[n]
        (some (mkCfg p R M a (some (Sum.inl (Sum.inl lOkIO))) reg M.tm.initialState io x [] [] u [] (empM R M))) =
      some (haltList (tmN p R M a) (bitEncode x.reverse)) := by
  have h1 := drain_io_ok p R M a reg io x u
  have h2 := drain_u_ok p R M a none x u
  have h3 := write_x_ok p R M a none [] x
  simp only [List.append_nil] at h3
  exact rIn_mono (rIn_trans (rIn_trans h1 h2) h3) (by omega)

private lemma fail_run (reg : Option Bool) (io x w rem : List Bool) :
    ∃ n ≤ io.length + x.length + w.length + rem.length + 4,
      (flip bind (tmN p R M a).step)^[n]
        (some (mkCfg p R M a (some (Sum.inl (Sum.inl lFailIO))) reg M.tm.initialState io x w rem [] [] (empM R M))) =
      some (haltList (tmN p R M a) (bitEncode a)) := by
  have hio : ∀ r l, ∃ n ≤ l.length + 1,
      (flip bind (tmN p R M a).step)^[n]
        (some (mkCfg p R M a (some (Sum.inl (Sum.inl lFailIO))) r M.tm.initialState l x w rem [] [] (empM R M))) =
      some (mkCfg p R M a (some (Sum.inl (Sum.inl lFailX))) none M.tm.initialState [] x w rem [] [] (empM R M)) := by
    intro r l
    induction l generalizing r with
    | nil =>
      refine rIn_single ?_
      simp [FinTM2.step, TM2.step, TM2.stepAux, tmN, prog, mkCfg, mkStk, upd_io]; rfl
    | cons b t ih =>
      have hs : (tmN p R M a).step
          (mkCfg p R M a (some (Sum.inl (Sum.inl lFailIO))) r M.tm.initialState (b :: t) x w rem [] [] (empM R M)) =
          some (mkCfg p R M a (some (Sum.inl (Sum.inl lFailIO))) (some b) M.tm.initialState t x w rem [] [] (empM R M)) := by
        simp [FinTM2.step, TM2.step, TM2.stepAux, tmN, prog, mkCfg, mkStk, upd_io]; rfl
      exact rIn_mono (rIn_trans (rIn_single hs) (ih (some b))) (by simp; omega)
  have hx : ∀ r l, ∃ n ≤ l.length + 1,
      (flip bind (tmN p R M a).step)^[n]
        (some (mkCfg p R M a (some (Sum.inl (Sum.inl lFailX))) r M.tm.initialState [] l w rem [] [] (empM R M))) =
      some (mkCfg p R M a (some (Sum.inl (Sum.inl lFailW))) none M.tm.initialState [] [] w rem [] [] (empM R M)) := by
    intro r l
    induction l generalizing r with
    | nil =>
      refine rIn_single ?_
      simp [FinTM2.step, TM2.step, TM2.stepAux, tmN, prog, mkCfg, mkStk, upd_x]; rfl
    | cons b t ih =>
      have hs : (tmN p R M a).step
          (mkCfg p R M a (some (Sum.inl (Sum.inl lFailX))) r M.tm.initialState [] (b :: t) w rem [] [] (empM R M)) =
          some (mkCfg p R M a (some (Sum.inl (Sum.inl lFailX))) (some b) M.tm.initialState [] t w rem [] [] (empM R M)) := by
        simp [FinTM2.step, TM2.step, TM2.stepAux, tmN, prog, mkCfg, mkStk, upd_x]; rfl
      exact rIn_mono (rIn_trans (rIn_single hs) (ih (some b))) (by simp; omega)
  have hw : ∀ r l, ∃ n ≤ l.length + 1,
      (flip bind (tmN p R M a).step)^[n]
        (some (mkCfg p R M a (some (Sum.inl (Sum.inl lFailW))) r M.tm.initialState [] [] l rem [] [] (empM R M))) =
      some (mkCfg p R M a (some (Sum.inl (Sum.inl lFailRem))) none M.tm.initialState [] [] [] rem [] [] (empM R M)) := by
    intro r l
    induction l generalizing r with
    | nil =>
      refine rIn_single ?_
      simp [FinTM2.step, TM2.step, TM2.stepAux, tmN, prog, mkCfg, mkStk, upd_w]; rfl
    | cons b t ih =>
      have hs : (tmN p R M a).step
          (mkCfg p R M a (some (Sum.inl (Sum.inl lFailW))) r M.tm.initialState [] [] (b :: t) rem [] [] (empM R M)) =
          some (mkCfg p R M a (some (Sum.inl (Sum.inl lFailW))) (some b) M.tm.initialState [] [] t rem [] [] (empM R M)) := by
        simp [FinTM2.step, TM2.step, TM2.stepAux, tmN, prog, mkCfg, mkStk, upd_w]; rfl
      exact rIn_mono (rIn_trans (rIn_single hs) (ih (some b))) (by simp; omega)
  have hrem : ∀ r l, ∃ n ≤ l.length + 1,
      (flip bind (tmN p R M a).step)^[n]
        (some (mkCfg p R M a (some (Sum.inl (Sum.inl lFailRem))) r M.tm.initialState [] [] [] l [] [] (empM R M))) =
      some (haltList (tmN p R M a) (bitEncode a)) := by
    intro r l
    induction l generalizing r with
    | nil =>
      rw [haltList_eq]
      refine rIn_single ?_
      simp only [FinTM2.step, TM2.step, tmN, prog, mkCfg, TM2.stepAux, mkStk,
        List.head?_nil, List.tail_nil, upd_rem, Option.isSome_none, Bool.cond_false]
      rw [stepAux_writeOut, List.reverse_reverse, List.append_nil]
      rfl
    | cons b t ih =>
      have hs : (tmN p R M a).step
          (mkCfg p R M a (some (Sum.inl (Sum.inl lFailRem))) r M.tm.initialState [] [] [] (b :: t) [] [] (empM R M)) =
          some (mkCfg p R M a (some (Sum.inl (Sum.inl lFailRem))) (some b) M.tm.initialState [] [] [] t [] [] (empM R M)) := by
        simp [FinTM2.step, TM2.step, TM2.stepAux, tmN, prog, mkCfg, mkStk, upd_rem]; rfl
      exact rIn_mono (rIn_trans (rIn_single hs) (ih (some b))) (by simp; omega)
  exact rIn_mono (rIn_trans (rIn_trans (rIn_trans (hio reg io) (hx none x)) (hw none w)) (hrem none rem)) (by omega)

private lemma parse_run_aux (N : ℕ) :
    ∀ (v acc : List Bool) (reg : Option Bool), v.length ≤ N →
    match undelimit v with
    | none =>
      ∃ x' : List Bool, x'.length ≤ acc.length + v.length ∧
        ∃ n ≤ v.length + 1,
          (flip bind (tmN p R M a).step)^[n]
            (some (mkCfg p R M a (some (Sum.inl (Sum.inl lParse))) reg M.tm.initialState
              (bitEncode v) acc [] [] [] [] (empM R M))) =
          some (mkCfg p R M a (some (Sum.inl (Sum.inl lFailIO))) none M.tm.initialState
            [] x' [] [] [] [] (empM R M))
    | some (x, pad) =>
      ∃ r : Option Bool, ∃ n ≤ v.length + 1,
        (flip bind (tmN p R M a).step)^[n]
          (some (mkCfg p R M a (some (Sum.inl (Sum.inl lParse))) reg M.tm.initialState
            (bitEncode v) acc [] [] [] [] (empM R M))) =
        some (mkCfg p R M a (some (Sum.inl (Sum.inr (⟨0, Nat.succ_pos _⟩, .addC)))) r M.tm.initialState
          (bitEncode pad) (x.reverse ++ acc) [] [] [true] [] (empM R M)) := by
  induction N with
  | zero =>
    intro v acc reg hv
    have hv0 : v = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hv)
    subst hv0
    simp only [undelimit]
    refine ⟨acc, by omega, rIn_single ?_⟩
    simp [FinTM2.step, TM2.step, TM2.stepAux, tmN, prog, mkCfg, mkStk, bitEncode_list_nil, upd_io]; rfl
  | succ N ih =>
    intro v acc reg hv
    cases v with
    | nil =>
      simp only [undelimit]
      refine ⟨acc, by omega, rIn_single ?_⟩
      simp [FinTM2.step, TM2.step, TM2.stepAux, tmN, prog, mkCfg, mkStk, bitEncode_list_nil, upd_io]; rfl
    | cons b rest =>
      cases b with
      | false =>
        simp only [undelimit, List.reverse_nil, List.nil_append]
        refine ⟨some false, rIn_mono (rIn_single ?_) (by simp)⟩
        simp [FinTM2.step, TM2.step, TM2.stepAux, tmN, prog, mkCfg, mkStk, bitEncode_list_cons, upd_io, upd_u]; rfl
      | true =>
        cases rest with
        | nil =>
          simp only [undelimit]
          refine ⟨acc, by simp, rIn_mono (rIn_single ?_) (by simp)⟩
          simp [FinTM2.step, TM2.step, TM2.stepAux, tmN, prog, mkCfg, mkStk, bitEncode_list_cons, bitEncode_list_nil, upd_io]; rfl
        | cons c tail =>
          have hstep : (tmN p R M a).step
              (mkCfg p R M a (some (Sum.inl (Sum.inl lParse))) reg M.tm.initialState
                (bitEncode (true :: c :: tail)) acc [] [] [] [] (empM R M)) =
              some (mkCfg p R M a (some (Sum.inl (Sum.inl lParse))) (some c) M.tm.initialState
                (bitEncode tail) (c :: acc) [] [] [] [] (empM R M)) := by
            simp [FinTM2.step, TM2.step, TM2.stepAux, tmN, prog, mkCfg, mkStk, bitEncode_list_cons, upd_io, upd_x]; rfl
          have hlen : tail.length ≤ N := by simp only [List.length_cons] at hv; omega
          have hrec := ih tail (c :: acc) (some c) hlen
          simp only [undelimit]
          cases hu : undelimit tail with
          | none =>
            rw [hu] at hrec
            obtain ⟨x', hx', hrun⟩ := hrec
            refine ⟨x', by simp only [List.length_cons] at hx' ⊢; omega,
              rIn_mono (rIn_trans (rIn_single hstep) hrun) (by simp; omega)⟩
          | some pair =>
            obtain ⟨x, pad⟩ := pair
            rw [hu] at hrec
            obtain ⟨r, hrun⟩ := hrec
            simp only [Option.map_some]
            have hrev : (c :: x).reverse ++ acc = x.reverse ++ (c :: acc) := by
              rw [List.reverse_cons, List.append_assoc, List.singleton_append]
            rw [hrev]
            exact ⟨r, rIn_mono (rIn_trans (rIn_single hstep) hrun) (by simp; omega)⟩

private lemma addCoeff_run (i : Fin (p.natDegree + 1)) (reg : Option Bool)
    (io x rem u s : List Bool) :
    ∃ n ≤ u.length + 1,
      (flip bind (tmN p R M a).step)^[n]
        (some (mkCfg p R M a (some (Sum.inl (Sum.inr (i, .addC)))) reg M.tm.initialState io x [] rem u s (empM R M))) =
      some (mkCfg p R M a
        (some (if i.1 < p.natDegree then Sum.inl (Sum.inr (i, .mulOuter)) else Sum.inl (Sum.inl lDrainS)))
        none M.tm.initialState io x []
        (List.replicate (p.coeff i.1 * u.length) true ++ rem)
        [] (List.replicate u.length true ++ s) (empM R M)) := by
  induction u generalizing reg rem s with
  | nil =>
    simp only [List.length_nil, mul_zero, List.replicate_zero, List.nil_append]
    refine rIn_single ?_
    by_cases hlt : i.1 < p.natDegree
    · simp [FinTM2.step, TM2.step, TM2.stepAux, tmN, prog, mkCfg, mkStk, upd_u, hlt]; rfl
    · simp [FinTM2.step, TM2.step, TM2.stepAux, tmN, prog, mkCfg, mkStk, upd_u, hlt]; rfl
  | cons b t ih =>
    have h1 : (tmN p R M a).step
        (mkCfg p R M a (some (Sum.inl (Sum.inr (i, .addC)))) reg M.tm.initialState io x [] rem (b :: t) s (empM R M)) =
        some (mkCfg p R M a (some (Sum.inl (Sum.inr (i, .addC)))) (some b) M.tm.initialState io x []
          (List.replicate (p.coeff i.1) true ++ rem) t (true :: s) (empM R M)) := by
      simp only [FinTM2.step, TM2.step, tmN, prog, mkCfg, TM2.stepAux, mkStk,
        List.head?_cons, List.tail_cons, upd_u, Option.isSome_some, Bool.cond_true, upd_s]
      rw [stepAux_pushTrues]
      rfl
    have h2 := ih (some b) (List.replicate (p.coeff i.1) true ++ rem) (true :: s)
    have hrem_eq : List.replicate (p.coeff i.1 * t.length) true ++ (List.replicate (p.coeff i.1) true ++ rem) =
        List.replicate (p.coeff i.1 * (b :: t).length) true ++ rem := by
      rw [← List.append_assoc, ← List.replicate_add, List.length_cons, Nat.mul_succ]
    have hs_eq : List.replicate t.length true ++ (true :: s) = List.replicate (b :: t).length true ++ s := by
      rw [List.length_cons, ← List.singleton_append, ← List.append_assoc,
        show [true] = List.replicate 1 true from rfl, ← List.replicate_add]
    rw [hrem_eq, hs_eq] at h2
    exact rIn_mono (rIn_trans (rIn_single h1) h2) (by simp; omega)

private lemma copyX_run (i : Fin (p.natDegree + 1)) (reg : Option Bool)
    (io x w rem u s : List Bool) :
    ∃ n ≤ x.length + 1,
      (flip bind (tmN p R M a).step)^[n]
        (some (mkCfg p R M a (some (Sum.inl (Sum.inr (i, .copyX)))) reg M.tm.initialState io x w rem u s (empM R M))) =
      some (mkCfg p R M a (some (Sum.inl (Sum.inr (i, .restX)))) none M.tm.initialState io [] (x.reverse ++ w) rem
        (List.replicate x.length true ++ u) s (empM R M)) := by
  induction x generalizing reg w u with
  | nil =>
    simp only [List.reverse_nil, List.nil_append, List.length_nil, List.replicate_zero]
    refine rIn_single ?_
    simp [FinTM2.step, TM2.step, TM2.stepAux, tmN, prog, mkCfg, mkStk, upd_x]; rfl
  | cons b t ih =>
    have h1 : (tmN p R M a).step
        (mkCfg p R M a (some (Sum.inl (Sum.inr (i, .copyX)))) reg M.tm.initialState io (b :: t) w rem u s (empM R M)) =
        some (mkCfg p R M a (some (Sum.inl (Sum.inr (i, .copyX)))) (some b) M.tm.initialState io t (b :: w) rem
          (true :: u) s (empM R M)) := by
      simp [FinTM2.step, TM2.step, TM2.stepAux, tmN, prog, mkCfg, mkStk, upd_x, upd_w, upd_u]; rfl
    have h2 := ih (some b) (b :: w) (true :: u)
    have hw_eq : t.reverse ++ (b :: w) = (b :: t).reverse ++ w := by
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    have hu_eq : List.replicate t.length true ++ (true :: u) = List.replicate (b :: t).length true ++ u := by
      rw [List.length_cons, ← List.singleton_append, ← List.append_assoc,
        show [true] = List.replicate 1 true from rfl, ← List.replicate_add]
    rw [hw_eq, hu_eq] at h2
    exact rIn_mono (rIn_trans (rIn_single h1) h2) (by simp; omega)

private lemma restoreX_run (i : Fin (p.natDegree + 1)) (reg : Option Bool)
    (io x w rem u s : List Bool) :
    ∃ n ≤ w.length + 1,
      (flip bind (tmN p R M a).step)^[n]
        (some (mkCfg p R M a (some (Sum.inl (Sum.inr (i, .restX)))) reg M.tm.initialState io x w rem u s (empM R M))) =
      some (mkCfg p R M a (some (Sum.inl (Sum.inr (i, .mulOuter)))) none M.tm.initialState io (w.reverse ++ x) [] rem u s (empM R M)) := by
  induction w generalizing reg x with
  | nil =>
    simp only [List.reverse_nil, List.nil_append]
    refine rIn_single ?_
    simp [FinTM2.step, TM2.step, TM2.stepAux, tmN, prog, mkCfg, mkStk, upd_w]; rfl
  | cons b t ih =>
    have h1 : (tmN p R M a).step
        (mkCfg p R M a (some (Sum.inl (Sum.inr (i, .restX)))) reg M.tm.initialState io x (b :: t) rem u s (empM R M)) =
        some (mkCfg p R M a (some (Sum.inl (Sum.inr (i, .restX)))) (some b) M.tm.initialState io (b :: x) t rem u s (empM R M)) := by
      simp [FinTM2.step, TM2.step, TM2.stepAux, tmN, prog, mkCfg, mkStk, upd_w, upd_x]; rfl
    have h2 := ih (some b) (b :: x)
    have hx_eq : t.reverse ++ (b :: x) = (b :: t).reverse ++ x := by
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    rw [hx_eq] at h2
    exact rIn_mono (rIn_trans (rIn_single h1) h2) (by simp; omega)

private lemma mulN_run (i : Fin (p.natDegree + 1)) (hlt : i.1 < p.natDegree) (reg : Option Bool)
    (io x rem u s : List Bool) :
    ∃ n ≤ s.length * (2 * x.length + 3) + 1,
      (flip bind (tmN p R M a).step)^[n]
        (some (mkCfg p R M a (some (Sum.inl (Sum.inr (i, .mulOuter)))) reg M.tm.initialState io x [] rem u s (empM R M))) =
      some (mkCfg p R M a (some (Sum.inl (Sum.inr (⟨i.1 + 1, by omega⟩, .addC)))) none M.tm.initialState
        io x [] rem (List.replicate (s.length * x.length) true ++ u) [] (empM R M)) := by
  induction s generalizing reg u with
  | nil =>
    simp only [List.length_nil, zero_mul, List.replicate_zero, List.nil_append]
    refine rIn_single ?_
    simp [FinTM2.step, TM2.step, TM2.stepAux, tmN, prog, mkCfg, mkStk, upd_s, hlt]; rfl
  | cons b t ih =>
    have h1 : (tmN p R M a).step
        (mkCfg p R M a (some (Sum.inl (Sum.inr (i, .mulOuter)))) reg M.tm.initialState io x [] rem u (b :: t) (empM R M)) =
        some (mkCfg p R M a (some (Sum.inl (Sum.inr (i, .copyX)))) (some b) M.tm.initialState io x [] rem u t (empM R M)) := by
      simp [FinTM2.step, TM2.step, TM2.stepAux, tmN, prog, mkCfg, mkStk, upd_s]; rfl
    have h2 := copyX_run p R M a i (some b) io x [] rem u t
    simp only [List.append_nil] at h2
    have h3 := restoreX_run p R M a i none io [] x.reverse rem (List.replicate x.length true ++ u) t
    simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h3
    have h4 := ih none (List.replicate x.length true ++ u)
    have hu_eq : List.replicate (t.length * x.length) true ++ (List.replicate x.length true ++ u) =
        List.replicate ((b :: t).length * x.length) true ++ u := by
      rw [← List.append_assoc, ← List.replicate_add, List.length_cons, Nat.succ_mul]
    rw [hu_eq] at h4
    exact rIn_mono (rIn_trans (rIn_trans (rIn_trans (rIn_single h1) h2) h3) h4) (by
      simp only [List.length_cons]; nlinarith)

private lemma poly_loop_run (io x : List Bool) :
    ∀ (stepsLeft : ℕ) (k : ℕ) (hk : k + stepsLeft = p.natDegree) (reg : Option Bool),
    ∃ n ≤ (stepsLeft + 1) * ((x.length + 1) ^ p.natDegree * (2 * x.length + 4) + 2),
      (flip bind (tmN p R M a).step)^[n]
        (some (mkCfg p R M a (some (Sum.inl (Sum.inr (⟨k, by omega⟩, .addC)))) reg M.tm.initialState
          io x [] (List.replicate (∑ j ∈ Finset.range k, p.coeff j * x.length ^ j) true)
          (List.replicate (x.length ^ k) true) [] (empM R M))) =
      some (mkCfg p R M a (some (Sum.inl (Sum.inl lDrainS))) none M.tm.initialState
        io x [] (List.replicate (p.eval x.length) true)
        [] (List.replicate (x.length ^ p.natDegree) true) (empM R M)) := by
  intro stepsLeft
  induction stepsLeft with
  | zero =>
    intro k hk reg
    have hk_eq : k = p.natDegree := by omega
    subst hk_eq
    have h1 := addCoeff_run p R M a ⟨p.natDegree, Nat.lt_succ_self _⟩ reg io x
      (List.replicate (∑ j ∈ Finset.range p.natDegree, p.coeff j * x.length ^ j) true)
      (List.replicate (x.length ^ p.natDegree) true) []
    simp only [lt_irrefl, ↓reduceIte, List.length_replicate, List.append_nil] at h1
    have hrem : List.replicate (p.coeff p.natDegree * x.length ^ p.natDegree) true ++
        List.replicate (∑ j ∈ Finset.range p.natDegree, p.coeff j * x.length ^ j) true =
        List.replicate (p.eval x.length) true := by
      rw [← List.replicate_add, add_comm, ← Finset.sum_range_succ, ← poly_eval_eq_sum]
    rw [hrem] at h1
    have hpow : x.length ^ p.natDegree ≤ (x.length + 1) ^ p.natDegree :=
      Nat.pow_le_pow_left (Nat.le_succ _) _
    have h1le : 1 ≤ (x.length + 1) ^ p.natDegree := Nat.one_le_pow _ _ (Nat.succ_pos _)
    exact rIn_mono h1 (by nlinarith)
  | succ stepsLeft ih =>
    intro k hk reg
    have hlt : k < p.natDegree := by omega
    have h1 := addCoeff_run p R M a ⟨k, by omega⟩ reg io x
      (List.replicate (∑ j ∈ Finset.range k, p.coeff j * x.length ^ j) true)
      (List.replicate (x.length ^ k) true) []
    simp only [hlt, ↓reduceIte, List.length_replicate, List.append_nil] at h1
    have hrem : List.replicate (p.coeff k * x.length ^ k) true ++
        List.replicate (∑ j ∈ Finset.range k, p.coeff j * x.length ^ j) true =
        List.replicate (∑ j ∈ Finset.range (k + 1), p.coeff j * x.length ^ j) true := by
      rw [← List.replicate_add, add_comm, ← Finset.sum_range_succ]
    rw [hrem] at h1
    have h2 := mulN_run p R M a ⟨k, by omega⟩ hlt none io x
      (List.replicate (∑ j ∈ Finset.range (k + 1), p.coeff j * x.length ^ j) true)
      [] (List.replicate (x.length ^ k) true)
    simp only [List.length_replicate, List.append_nil, ← pow_succ] at h2
    have h3 := ih (k + 1) (by omega) none
    have hpow : x.length ^ k ≤ (x.length + 1) ^ p.natDegree :=
      (Nat.pow_le_pow_left (Nat.le_succ _) k).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
    exact rIn_mono (rIn_trans (rIn_trans h1 h2) h3) (by nlinarith)

private lemma drainS_run (reg : Option Bool) (io x rem s : List Bool) :
    ∃ n ≤ s.length + 1,
      (flip bind (tmN p R M a).step)^[n]
        (some (mkCfg p R M a (some (Sum.inl (Sum.inl lDrainS))) reg M.tm.initialState io x [] rem [] s (empM R M))) =
      some (mkCfg p R M a (some (Sum.inl (Sum.inl lLoopStart))) none M.tm.initialState io x [] rem [] [] (empM R M)) := by
  induction s generalizing reg with
  | nil =>
    refine rIn_single ?_
    simp [FinTM2.step, TM2.step, TM2.stepAux, tmN, prog, mkCfg, mkStk, upd_s]; rfl
  | cons b t ih =>
    have h1 : (tmN p R M a).step
        (mkCfg p R M a (some (Sum.inl (Sum.inl lDrainS))) reg M.tm.initialState io x [] rem [] (b :: t) (empM R M)) =
        some (mkCfg p R M a (some (Sum.inl (Sum.inl lDrainS))) (some b) M.tm.initialState io x [] rem [] t (empM R M)) := by
      simp [FinTM2.step, TM2.step, TM2.stepAux, tmN, prog, mkCfg, mkStk, upd_s]; rfl
    exact rIn_mono (rIn_trans (rIn_single h1) (ih (some b))) (by simp; omega)

private lemma encW_run (reg : Option Bool) (io x w rem s : List Bool) (acc : List Bool) :
    ∃ n ≤ w.length + 1,
      (flip bind (tmN p R M a).step)^[n]
        (some (mkCfg p R M a (some (Sum.inl (Sum.inl lEncW))) reg M.tm.initialState io x w rem [] s
          (Function.update (empM R M) M.tm.k₀ (acc.map M.inputAlphabet.symm)))) =
      some (mkCfg p R M a (some (Sum.inl (Sum.inl lRestW))) none M.tm.initialState io x [] rem [] (w.reverse ++ s)
        (Function.update (empM R M) M.tm.k₀ ((false :: (bitEncode w.reverse ++ acc)).map M.inputAlphabet.symm))) := by
  let _ : DecidableEq M.tm.K := M.tm.kDecidableEq
  induction w generalizing reg s acc with
  | nil =>
    simp only [List.reverse_nil, List.nil_append, bitEncode_list_nil]
    refine rIn_single ?_
    simp only [FinTM2.step, TM2.step, tmN, prog, mkCfg, TM2.stepAux, mkStk,
      List.head?_nil, List.tail_nil, upd_w, Option.isSome_none,
      Bool.cond_false, upd_sub, Function.update_self, Function.update_idem, List.map_cons]
    rfl
  | cons b t ih =>
    have h1 : (tmN p R M a).step
        (mkCfg p R M a (some (Sum.inl (Sum.inl lEncW))) reg M.tm.initialState io x (b :: t) rem [] s
          (Function.update (empM R M) M.tm.k₀ (acc.map M.inputAlphabet.symm))) =
        some (mkCfg p R M a (some (Sum.inl (Sum.inl lEncW))) (some b) M.tm.initialState io x t rem [] (b :: s)
          (Function.update (empM R M) M.tm.k₀ ((true :: b :: false :: acc).map M.inputAlphabet.symm))) := by
      simp only [FinTM2.step, TM2.step, tmN, prog, mkCfg, TM2.stepAux, mkStk,
        List.head?_cons, List.tail_cons, upd_w, Option.isSome_some,
        Bool.cond_true, Option.getD_some, upd_s, upd_sub, Function.update_self, Function.update_idem,
        List.map_cons]
      rfl
    have h2 := ih (some b) (b :: s) (true :: b :: false :: acc)
    have hs_eq : t.reverse ++ (b :: s) = (b :: t).reverse ++ s := by
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    have henc : bitEncode t.reverse ++ (true :: b :: false :: acc) = bitEncode (b :: t).reverse ++ acc := by
      rw [List.reverse_cons]
      have hcat : ∀ l₁ l₂ : List Bool, bitEncode (l₁ ++ l₂) = bitEncode l₁ ++ bitEncode l₂ := fun l₁ l₂ => by
        induction l₁ with
        | nil => rfl
        | cons c rest ihr => simp [bitEncode_list_cons, ihr]
      rw [hcat, List.append_assoc]
      rfl
    rw [hs_eq, henc] at h2
    exact rIn_mono (rIn_trans (rIn_single h1) h2) (by simp; omega)

private lemma restW_run (reg : Option Bool) (io x w rem s : List Bool) (S : ∀ k, List (M.tm.Γ k)) :
    ∃ n ≤ s.length + 1,
      (flip bind (tmN p R M a).step)^[n]
        (some (mkCfg p R M a (some (Sum.inl (Sum.inl lRestW))) reg M.tm.initialState io x w rem [] s S)) =
      some (mkCfg p R M a (some (Sum.inl (Sum.inl lEncX))) none M.tm.initialState io x (s.reverse ++ w) rem [] [] S) := by
  induction s generalizing reg w with
  | nil =>
    simp only [List.reverse_nil, List.nil_append]
    refine rIn_single ?_
    simp [FinTM2.step, TM2.step, TM2.stepAux, tmN, prog, mkCfg, mkStk, upd_s]; rfl
  | cons b t ih =>
    have h1 : (tmN p R M a).step
        (mkCfg p R M a (some (Sum.inl (Sum.inl lRestW))) reg M.tm.initialState io x w rem [] (b :: t) S) =
        some (mkCfg p R M a (some (Sum.inl (Sum.inl lRestW))) (some b) M.tm.initialState io x (b :: w) rem [] t S) := by
      simp [FinTM2.step, TM2.step, TM2.stepAux, tmN, prog, mkCfg, mkStk, upd_s, upd_w]; rfl
    have h2 := ih (some b) (b :: w)
    have hw_eq : t.reverse ++ (b :: w) = (b :: t).reverse ++ w := by
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    rw [hw_eq] at h2
    exact rIn_mono (rIn_trans (rIn_single h1) h2) (by simp; omega)

private def delimitBody : List Bool → List Bool
  | [] => []
  | b :: l => true :: true :: true :: b :: true :: false :: delimitBody l

private lemma delimitBody_append (l₁ l₂ : List Bool) :
    delimitBody (l₁ ++ l₂) = delimitBody l₁ ++ delimitBody l₂ := by
  induction l₁ with
  | nil => rfl
  | cons b t ih => simp [delimitBody, ih]

private lemma delimit_bitEncode_eq (l : List Bool) :
    delimit (bitEncode l) = delimitBody l ++ [false] := by
  induction l with
  | nil => rfl
  | cons b t ih => simp [delimit_bitEncode_cons, delimitBody, ih]

private lemma encX_run (reg : Option Bool) (io x w rem s : List Bool) (acc : List Bool) :
    ∃ n ≤ x.length + 1,
      (flip bind (tmN p R M a).step)^[n]
        (some (mkCfg p R M a (some (Sum.inl (Sum.inl lEncX))) reg M.tm.initialState io x w rem [] s
          (Function.update (empM R M) M.tm.k₀ (acc.map M.inputAlphabet.symm)))) =
      some (mkCfg p R M a (some (Sum.inl (Sum.inl lRestX))) none M.tm.initialState io [] w rem [] (x.reverse ++ s)
        (Function.update (empM R M) M.tm.k₀ ((delimitBody x.reverse ++ acc).map M.inputAlphabet.symm))) := by
  induction x generalizing reg s acc with
  | nil =>
    simp only [List.reverse_nil, List.nil_append, delimitBody]
    refine rIn_single ?_
    simp [FinTM2.step, TM2.step, TM2.stepAux, tmN, prog, mkCfg, mkStk, upd_x]; rfl
  | cons b t ih =>
    have h1 : (tmN p R M a).step
        (mkCfg p R M a (some (Sum.inl (Sum.inl lEncX))) reg M.tm.initialState io (b :: t) w rem [] s
          (Function.update (empM R M) M.tm.k₀ (acc.map M.inputAlphabet.symm))) =
        some (mkCfg p R M a (some (Sum.inl (Sum.inl lEncX))) (some b) M.tm.initialState io t w rem [] (b :: s)
          (Function.update (empM R M) M.tm.k₀
            ((true :: true :: true :: b :: true :: false :: acc).map M.inputAlphabet.symm))) := by
      let _ : DecidableEq M.tm.K := M.tm.kDecidableEq
      simp only [FinTM2.step, TM2.step, tmN, prog, mkCfg, TM2.stepAux, mkStk,
        List.head?_cons, List.tail_cons, upd_x, Option.isSome_some,
        Bool.cond_true, Option.getD_some, upd_s, upd_sub, Function.update_self, Function.update_idem,
        List.map_cons]
      rfl
    have h2 := ih (some b) (b :: s) (true :: true :: true :: b :: true :: false :: acc)
    have hs_eq : t.reverse ++ (b :: s) = (b :: t).reverse ++ s := by
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    have henc : delimitBody t.reverse ++ (true :: true :: true :: b :: true :: false :: acc) =
        delimitBody (b :: t).reverse ++ acc := by
      rw [List.reverse_cons, delimitBody_append, List.append_assoc]
      rfl
    rw [hs_eq, henc] at h2
    exact rIn_mono (rIn_trans (rIn_single h1) h2) (by simp; omega)

private lemma restX_run (reg : Option Bool) (io x w rem s : List Bool) (S : ∀ k, List (M.tm.Γ k)) :
    ∃ n ≤ s.length + 1,
      (flip bind (tmN p R M a).step)^[n]
        (some (mkCfg p R M a (some (Sum.inl (Sum.inl lRestX))) reg M.tm.initialState io x w rem [] s S)) =
      some (mkCfg p R M a (some (Sum.inr M.tm.main)) none M.tm.initialState io (s.reverse ++ x) w rem [] [] S) := by
  induction s generalizing reg x with
  | nil =>
    simp only [List.reverse_nil, List.nil_append]
    refine rIn_single ?_
    simp [FinTM2.step, TM2.step, TM2.stepAux, tmN, prog, mkCfg, mkStk, upd_s]; rfl
  | cons b t ih =>
    have h1 : (tmN p R M a).step
        (mkCfg p R M a (some (Sum.inl (Sum.inl lRestX))) reg M.tm.initialState io x w rem [] (b :: t) S) =
        some (mkCfg p R M a (some (Sum.inl (Sum.inl lRestX))) (some b) M.tm.initialState io (b :: x) w rem [] t S) := by
      simp [FinTM2.step, TM2.step, TM2.stepAux, tmN, prog, mkCfg, mkStk, upd_s, upd_x]; rfl
    have h2 := ih (some b) (b :: x)
    have hx_eq : t.reverse ++ (b :: x) = (b :: t).reverse ++ x := by
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    rw [hx_eq] at h2
    exact rIn_mono (rIn_trans (rIn_single h1) h2) (by simp; omega)

private lemma callM_run (reg : Option Bool) (io x w rem : List Bool) :
    ∃ r : Option Bool, ∃ n ≤ 2 * w.length + 2 * x.length +
        M.time.eval (bitEncode (x.reverse, w.reverse)).length + 5,
      (flip bind (tmN p R M a).step)^[n]
        (some (mkCfg p R M a (some (Sum.inl (Sum.inl lEncW))) reg M.tm.initialState io x w rem [] [] (empM R M))) =
      some (mkCfg p R M a
        (some (if R (x.reverse, w.reverse) then Sum.inl (Sum.inl lFailIO) else Sum.inl (Sum.inl lIncW)))
        r M.tm.initialState io x w rem [] [] (empM R M)) := by
  have hemp : empM R M = Function.update (empM R M) M.tm.k₀ ([].map M.inputAlphabet.symm) := by
    let _ : DecidableEq M.tm.K := M.tm.kDecidableEq
    funext k
    by_cases hk : k = M.tm.k₀
    · subst hk; simp [empM, Function.update]
    · simp [empM, Function.update, hk]
  have h1 := encW_run p R M a reg io x w rem [] []
  rw [← hemp] at h1
  simp only [List.append_nil] at h1
  have h2 := restW_run p R M a none io x [] rem w.reverse
    (Function.update (empM R M) M.tm.k₀ ((false :: bitEncode w.reverse).map M.inputAlphabet.symm))
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h2
  have h3 := encX_run p R M a none io x w rem [] (false :: bitEncode w.reverse)
  simp only [List.append_nil] at h3
  have henc_pair : delimitBody x.reverse ++ (false :: bitEncode w.reverse) =
      bitEncode (x.reverse, w.reverse) := by
    rw [bitEncode_pair, delimit_bitEncode_eq, List.append_assoc, List.singleton_append]
  rw [henc_pair] at h3
  have h4 := restX_run p R M a none io [] w rem x.reverse
    (Function.update (empM R M) M.tm.k₀ ((bitEncode (x.reverse, w.reverse)).map M.inputAlphabet.symm))
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h4
  -- Match initial configuration of embedded verifier M
  have hinit_stk : Function.update (empM R M) M.tm.k₀
      ((bitEncode (x.reverse, w.reverse)).map M.inputAlphabet.symm) =
      (initList M.tm ((bitEncode (x.reverse, w.reverse)).map M.inputAlphabet.symm)).stk := by
    let _ : DecidableEq M.tm.K := M.tm.kDecidableEq
    funext k
    by_cases hk : k = M.tm.k₀
    · subst hk; simp [initList, Function.update]
    · simp [initList, empM, Function.update, hk]
  obtain ⟨⟨nM, hnM⟩, htM⟩ := M.outputsFun (x.reverse, w.reverse)
  have h5_raw := lift_run p R M a io x w rem [] [] none nM _ _ hnM
  have h5 : ∃ n ≤ M.time.eval (bitEncode (x.reverse, w.reverse)).length,
      (flip bind (tmN p R M a).step)^[n]
        (some (mkCfg p R M a (some (Sum.inr M.tm.main)) none M.tm.initialState io x w rem [] []
          (Function.update (empM R M) M.tm.k₀ ((bitEncode (x.reverse, w.reverse)).map M.inputAlphabet.symm)))) =
      some (mkCfg p R M a (some (Sum.inl (Sum.inl lAfterM))) none M.tm.initialState io x w rem [] []
        (haltList M.tm ((bitEncode (R (x.reverse, w.reverse))).map M.outputAlphabet.symm)).stk) := by
    refine ⟨nM, htM, ?_⟩
    rw [hinit_stk]
    exact h5_raw
  have hhalt_pop :
      (haltList M.tm ((bitEncode (R (x.reverse, w.reverse))).map M.outputAlphabet.symm)).stk M.tm.k₁ =
        [M.outputAlphabet.symm (R (x.reverse, w.reverse))] := by
    simp [haltList, bitEncode_bool]
  have hhalt_clear :
      Function.update
        (haltList M.tm ((bitEncode (R (x.reverse, w.reverse))).map M.outputAlphabet.symm)).stk
        M.tm.k₁ [] = empM R M := by
    let _ : DecidableEq M.tm.K := M.tm.kDecidableEq
    funext k
    by_cases hk : k = M.tm.k₁
    · subst hk; simp [empM, Function.update]
    · simp [haltList, empM, Function.update, hk]
  have h6 : (tmN p R M a).step
      (mkCfg p R M a (some (Sum.inl (Sum.inl lAfterM))) none M.tm.initialState io x w rem [] []
        (haltList M.tm ((bitEncode (R (x.reverse, w.reverse))).map M.outputAlphabet.symm)).stk) =
      some (mkCfg p R M a
        (some (if R (x.reverse, w.reverse) then Sum.inl (Sum.inl lFailIO) else Sum.inl (Sum.inl lIncW)))
        (some (R (x.reverse, w.reverse))) M.tm.initialState io x w rem [] [] (empM R M)) := by
    simp only [FinTM2.step, TM2.step, tmN, prog, mkCfg, TM2.stepAux, mkStk,
      hhalt_pop, List.head?_cons, List.tail_cons, Option.map_some, Equiv.apply_symm_apply,
      upd_sub, hhalt_clear]
    cases R (x.reverse, w.reverse) <;> rfl
  exact ⟨some (R (x.reverse, w.reverse)),
    rIn_mono (rIn_trans (rIn_trans (rIn_trans (rIn_trans (rIn_trans h1 h2) h3) h4) h5) (rIn_single h6))
      (by omega)⟩

private lemma pourU_run (reg : Option Bool) (io x w rem u : List Bool) :
    ∃ n ≤ u.length + 1,
      (flip bind (tmN p R M a).step)^[n]
        (some (mkCfg p R M a (some (Sum.inl (Sum.inl lPourU))) reg M.tm.initialState io x w rem u [] (empM R M))) =
      some (mkCfg p R M a (some (Sum.inl (Sum.inl lLoopStart))) none M.tm.initialState
        io x (u.reverse ++ w) rem [] [] (empM R M)) := by
  induction u generalizing reg w with
  | nil =>
    simp only [List.reverse_nil, List.nil_append]
    refine rIn_single ?_
    simp [FinTM2.step, TM2.step, TM2.stepAux, tmN, prog, mkCfg, mkStk, upd_u]; rfl
  | cons b t ih =>
    have h1 : (tmN p R M a).step
        (mkCfg p R M a (some (Sum.inl (Sum.inl lPourU))) reg M.tm.initialState io x w rem (b :: t) [] (empM R M)) =
        some (mkCfg p R M a (some (Sum.inl (Sum.inl lPourU))) (some b) M.tm.initialState io x (b :: w) rem t [] (empM R M)) := by
      simp [FinTM2.step, TM2.step, TM2.stepAux, tmN, prog, mkCfg, mkStk, upd_u, upd_w]; rfl
    have h2 := ih (some b) (b :: w)
    have hw_eq : t.reverse ++ (b :: w) = (b :: t).reverse ++ w := by
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    rw [hw_eq] at h2
    exact rIn_mono (rIn_trans (rIn_single h1) h2) (by simp; omega)

private lemma incW_run_aux (reg : Option Bool) (io x w rem : List Bool) (t : ℕ) :
    match nextBin w with
    | some w' =>
      ∃ n ≤ 2 * w.length + t + 2,
        (flip bind (tmN p R M a).step)^[n]
          (some (mkCfg p R M a (some (Sum.inl (Sum.inl lIncW))) reg M.tm.initialState
            io x w rem (List.replicate t false) [] (empM R M))) =
        some (mkCfg p R M a (some (Sum.inl (Sum.inl lLoopStart))) none M.tm.initialState
          io x (List.replicate t false ++ w') rem [] [] (empM R M))
    | none =>
      match rem with
      | _ :: rem' =>
        ∃ n ≤ 2 * w.length + t + 3,
          (flip bind (tmN p R M a).step)^[n]
            (some (mkCfg p R M a (some (Sum.inl (Sum.inl lIncW))) reg M.tm.initialState
              io x w rem (List.replicate t false) [] (empM R M))) =
          some (mkCfg p R M a (some (Sum.inl (Sum.inl lLoopStart))) none M.tm.initialState
            io x (List.replicate (w.length + t + 1) false) rem' [] [] (empM R M))
      | [] =>
        ∃ n ≤ w.length + 1,
          (flip bind (tmN p R M a).step)^[n]
            (some (mkCfg p R M a (some (Sum.inl (Sum.inl lIncW))) reg M.tm.initialState
              io x w [] (List.replicate t false) [] (empM R M))) =
          some (mkCfg p R M a (some (Sum.inl (Sum.inl lOkIO))) none M.tm.initialState
            io x [] [] (List.replicate (w.length + t) false) [] (empM R M)) := by
  induction w generalizing reg t with
  | nil =>
    simp only [nextBin, List.length_nil, zero_add]
    cases rem with
    | nil =>
      refine rIn_single ?_
      simp [FinTM2.step, TM2.step, TM2.stepAux, tmN, prog, mkCfg, mkStk, upd_w, upd_rem]; rfl
    | cons r rem' =>
      have h1 : (tmN p R M a).step
          (mkCfg p R M a (some (Sum.inl (Sum.inl lIncW))) reg M.tm.initialState
            io x [] (r :: rem') (List.replicate t false) [] (empM R M)) =
          some (mkCfg p R M a (some (Sum.inl (Sum.inl lPourU))) (some r) M.tm.initialState
            io x [] rem' (false :: List.replicate t false) [] (empM R M)) := by
        simp [FinTM2.step, TM2.step, TM2.stepAux, tmN, prog, mkCfg, mkStk, upd_w, upd_rem, upd_u]; rfl
      have h2 := pourU_run p R M a (some r) io x [] rem' (false :: List.replicate t false)
      have hrep : (false :: List.replicate t false).reverse ++ [] = List.replicate (t + 1) false := by
        rw [List.append_nil, ← List.replicate_succ, List.reverse_replicate]
      rw [hrep] at h2
      exact rIn_mono (rIn_trans (rIn_single h1) h2) (by simp; omega)
  | cons b rest ih =>
    cases b with
    | false =>
      simp only [nextBin]
      have h1 : (tmN p R M a).step
          (mkCfg p R M a (some (Sum.inl (Sum.inl lIncW))) reg M.tm.initialState
            io x (false :: rest) rem (List.replicate t false) [] (empM R M)) =
          some (mkCfg p R M a (some (Sum.inl (Sum.inl lPourU))) (some false) M.tm.initialState
            io x (true :: rest) rem (List.replicate t false) [] (empM R M)) := by
        simp [FinTM2.step, TM2.step, TM2.stepAux, tmN, prog, mkCfg, mkStk, upd_w]; rfl
      have h2 := pourU_run p R M a (some false) io x (true :: rest) rem (List.replicate t false)
      rw [List.reverse_replicate] at h2
      exact rIn_mono (rIn_trans (rIn_single h1) h2) (by simp; omega)
    | true =>
      have h1 : (tmN p R M a).step
          (mkCfg p R M a (some (Sum.inl (Sum.inl lIncW))) reg M.tm.initialState
            io x (true :: rest) rem (List.replicate t false) [] (empM R M)) =
          some (mkCfg p R M a (some (Sum.inl (Sum.inl lIncW))) (some true) M.tm.initialState
            io x rest rem (List.replicate (t + 1) false) [] (empM R M)) := by
        rw [List.replicate_succ]
        simp [FinTM2.step, TM2.step, TM2.stepAux, tmN, prog, mkCfg, mkStk, upd_w, upd_u]; rfl
      have hrec := ih (some true) (t + 1)
      simp only [nextBin]
      cases hnb : nextBin rest with
      | some w' =>
        rw [hnb] at hrec
        dsimp only at hrec
        simp only [Option.map_some]
        have hrep : List.replicate (t + 1) false ++ w' = List.replicate t false ++ (false :: w') := by
          rw [List.replicate_succ', List.append_assoc, List.singleton_append]
        rw [hrep] at hrec
        exact rIn_mono (rIn_trans (rIn_single h1) hrec) (by simp; omega)
      | none =>
        rw [hnb] at hrec
        dsimp only at hrec
        simp only [Option.map_none]
        cases rem with
        | nil =>
          have hlen : rest.length + (t + 1) = (true :: rest).length + t := by simp; omega
          rw [hlen] at hrec
          exact rIn_mono (rIn_trans (rIn_single h1) hrec) (by simp; omega)
        | cons r rem' =>
          have hlen : rest.length + (t + 1) + 1 = (true :: rest).length + t + 1 := by simp; omega
          rw [hlen] at hrec
          exact rIn_mono (rIn_trans (rIn_single h1) hrec) (by simp; omega)

open Classical in
private lemma loop_run (x₀ : List Bool) (L_v : ℕ)
    (hxL : x₀.length ≤ L_v) :
    let B := p.eval x₀.length
    let Q_in : Polynomial ℕ := 6 * Polynomial.X + 3 * p + 1
    let stepCost := (M.time.comp Q_in).eval L_v + 4 * p.eval L_v + 2 * L_v + 12
    ∀ (remIter : ℕ), 1 ≤ remIter →
    ∀ (k m : ℕ) (hk : k ≤ B) (hm : m < 2 ^ k)
      (hrem : remIter = (2 ^ (B + 1) - 1) - ((2 ^ k - 1) + m))
      (pad : List Bool) (reg : Option Bool),
      let bad := ∃ k' m', k' ≤ B ∧ m' < 2 ^ k' ∧
        (2 ^ k - 1) + m ≤ (2 ^ k' - 1) + m' ∧ R (x₀, (natToBits k' m').reverse) = true
      ∃ n ≤ pad.length * stepCost + (3 * pad.length + x₀.length + B + 6),
        (flip bind (tmN p R M a).step)^[n]
          (some (mkCfg p R M a (some (Sum.inl (Sum.inl lLoopStart))) reg M.tm.initialState
            (bitEncode pad) x₀.reverse (natToBits k m) (List.replicate (B - k) true) [] [] (empM R M))) =
        some (haltList (tmN p R M a) (bitEncode (if bad ∨ pad.length < remIter then a else x₀))) := by
  intro B Q_in stepCost remIter
  induction remIter with
  | zero => intro h; omega
  | succ remIter ih =>
    intro _ k m hk hm hrem pad reg
    dsimp only
    have hBL : B ≤ p.eval L_v := eval_mono p hxL
    cases pad with
    | nil =>
      have hcond : (∃ k' m', k' ≤ B ∧ m' < 2 ^ k' ∧
          (2 ^ k - 1) + m ≤ (2 ^ k' - 1) + m' ∧ R (x₀, (natToBits k' m').reverse) = true) ∨
          ([] : List Bool).length < remIter + 1 := Or.inr (by simp)
      rw [if_pos hcond]
      have h1 : (tmN p R M a).step
          (mkCfg p R M a (some (Sum.inl (Sum.inl lLoopStart))) reg M.tm.initialState
            (bitEncode ([] : List Bool)) x₀.reverse (natToBits k m) (List.replicate (B - k) true) [] [] (empM R M)) =
          some (mkCfg p R M a (some (Sum.inl (Sum.inl lFailIO))) none M.tm.initialState
            [] x₀.reverse (natToBits k m) (List.replicate (B - k) true) [] [] (empM R M)) := by
        simp [FinTM2.step, TM2.step, TM2.stepAux, tmN, prog, mkCfg, mkStk, bitEncode_list_nil, upd_io]; rfl
      have h2 := fail_run p R M a none [] x₀.reverse (natToBits k m) (List.replicate (B - k) true)
      simp only [List.length_nil, List.length_reverse, natToBits_length, List.length_replicate] at h2
      exact rIn_mono (rIn_trans (rIn_single h1) h2) (by omega)
    | cons pb pad' =>
      have hpop : (tmN p R M a).step
          (mkCfg p R M a (some (Sum.inl (Sum.inl lLoopStart))) reg M.tm.initialState
            (bitEncode (pb :: pad')) x₀.reverse (natToBits k m) (List.replicate (B - k) true) [] [] (empM R M)) =
          some (mkCfg p R M a (some (Sum.inl (Sum.inl lEncW))) (some true) M.tm.initialState
            (bitEncode pad') x₀.reverse (natToBits k m) (List.replicate (B - k) true) [] [] (empM R M)) := by
        simp [FinTM2.step, TM2.step, TM2.stepAux, tmN, prog, mkCfg, mkStk, bitEncode_list_cons, upd_io]; rfl
      -- Note callM_run expects reg = none, wait: callM_run actually works for any reg, let's check:
      -- Wait: in hpop we had reg = some true, let's check callM_run!
      have hcall := callM_run p R M a (some true) (bitEncode pad') x₀.reverse (natToBits k m) (List.replicate (B - k) true)
      obtain ⟨rc, hcall⟩ := hcall
      simp only [List.reverse_reverse, List.length_reverse, natToBits_length] at hcall
      have henc_len : (bitEncode (x₀, (natToBits k m).reverse)).length ≤ Q_in.eval L_v := by
        rw [bitEncode_pair_length, List.length_reverse, natToBits_length]
        dsimp only [Q_in]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
          Polynomial.eval_one, Polynomial.eval_ofNat]
        omega
      have hM_bound : M.time.eval (bitEncode (x₀, (natToBits k m).reverse)).length ≤
          (M.time.comp Q_in).eval L_v := by
        rw [Polynomial.eval_comp]
        exact eval_mono M.time henc_len
      by_cases hR : R (x₀, (natToBits k m).reverse) = true
      · simp only [hR, ↓reduceIte] at hcall
        have hbad : (∃ k' m', k' ≤ B ∧ m' < 2 ^ k' ∧
            (2 ^ k - 1) + m ≤ (2 ^ k' - 1) + m' ∧ R (x₀, (natToBits k' m').reverse) = true) ∨
            (pb :: pad').length < remIter + 1 :=
          Or.inl ⟨k, m, hk, hm, le_rfl, hR⟩
        rw [if_pos hbad]
        have hfail := fail_run p R M a rc (bitEncode pad') x₀.reverse (natToBits k m) (List.replicate (B - k) true)
        simp only [OMA.R_ComplexityTheory_NP_ne_coNP_R1.word_encoding_length, List.length_reverse,
          natToBits_length, List.length_replicate] at hfail
        have hkB : k + (B - k) = B := Nat.add_sub_of_le hk
        exact rIn_mono (rIn_trans (rIn_trans (rIn_single hpop) hcall) hfail) (by
          simp only [List.length_cons, stepCost]
          nlinarith)
      · have hR : R (x₀, (natToBits k m).reverse) = false := Bool.eq_false_iff.mpr hR
        simp only [hR, Bool.false_eq_true, ↓reduceIte] at hcall
        have hinc := incW_run_aux p R M a rc (bitEncode pad') x₀.reverse (natToBits k m)
          (List.replicate (B - k) true) 0
        simp only [List.replicate_zero, List.nil_append, add_zero, natToBits_length] at hinc
        by_cases hmlt : m + 1 < 2 ^ k
        · -- Advance m -> m + 1 at same length k
          have hnb := nextBin_natToBits_lt k m hmlt
          rw [hnb] at hinc
          dsimp only at hinc
          have hrem_pos : 1 ≤ remIter := by
            have hpow : 2 ^ k ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) hk
            have hpow2 : 2 ^ (B + 1) = 2 * 2 ^ B := by rw [pow_succ']
            omega
          have hih := ih hrem_pos k (m + 1) hk hmlt (by omega) pad' none
          have hcond_eq :
              ((∃ k' m', k' ≤ B ∧ m' < 2 ^ k' ∧
                  (2 ^ k - 1) + m ≤ (2 ^ k' - 1) + m' ∧ R (x₀, (natToBits k' m').reverse) = true) ∨
                (pb :: pad').length < remIter + 1) ↔
              ((∃ k' m', k' ≤ B ∧ m' < 2 ^ k' ∧
                  (2 ^ k - 1) + (m + 1) ≤ (2 ^ k' - 1) + m' ∧ R (x₀, (natToBits k' m').reverse) = true) ∨
                pad'.length < remIter) := by
            simp only [List.length_cons, Nat.add_lt_add_iff_right]
            constructor
            · rintro (⟨k', m', hk', hm', hle, hR'⟩ | hlt)
              · left
                refine ⟨k', m', hk', hm', ?_, hR'⟩
                by_contra hlt'
                have heq_pos : (2 ^ k - 1) + m = (2 ^ k' - 1) + m' := by omega
                have hk_eq : k' = k := by
                  by_contra hne
                  rcases lt_or_gt_of_ne hne with h1 | h1
                  · have hp1 : 2 ^ (k' + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
                    have hp2 : 2 ^ (k' + 1) = 2 * 2 ^ k' := by rw [pow_succ']
                    omega
                  · have hp1 : 2 ^ (k + 1) ≤ 2 ^ k' := Nat.pow_le_pow_right (by omega) (by omega)
                    have hp2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
                    omega
                subst hk_eq
                have hm_eq : m' = m := by omega
                subst hm_eq
                rw [hR] at hR'; cases hR'
              · exact Or.inr hlt
            · rintro (⟨k', m', hk', hm', hle, hR'⟩ | hlt)
              · exact Or.inl ⟨k', m', hk', hm', by omega, hR'⟩
              · exact Or.inr hlt
          simp only [hcond_eq]
          exact rIn_mono (rIn_trans (rIn_trans (rIn_trans (rIn_single hpop) hcall) hinc) hih) (by
            simp only [List.length_cons, stepCost]
            nlinarith)
        · -- m = 2 ^ k - 1: nextBin returns none
          have hm_eq : m = 2 ^ k - 1 := by omega
          have hrep_true : natToBits k m = List.replicate k true := by
            rw [hm_eq, nextBin_natToBits_max]
          have hnb_none : nextBin (natToBits k m) = none := by
            rw [hrep_true]
            have hrep_none : ∀ j : ℕ, nextBin (List.replicate j true) = none := by
              intro j
              induction j with
              | zero => rfl
              | succ j ihj => simp [List.replicate_succ, nextBin, ihj]
            exact hrep_none k
          rw [hnb_none] at hinc
          by_cases hklt : k < B
          · -- Advance k -> k + 1, m -> 0
            have hrem_split : List.replicate (B - k) true = true :: List.replicate (B - (k + 1)) true := by
              rw [show B - k = (B - (k + 1)) + 1 by omega, List.replicate_succ]
            rw [hrem_split] at hinc hcall hpop
            dsimp only at hinc
            have hrem_pos : 1 ≤ remIter := by
              have hpow : 2 ^ (k + 1) ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) (by omega)
              have hpow2 : 2 ^ (B + 1) = 2 * 2 ^ B := by rw [pow_succ']
              have hpow3 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
              omega
            have hpos_next : (2 ^ (k + 1) - 1) + 0 = (2 ^ k - 1) + m + 1 := by
              have hpow3 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
              have hpow0 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
              omega
            have hih := ih hrem_pos (k + 1) 0 (by omega) (by positivity) (by omega) pad' none
            rw [natToBits_zero] at hih
            rw [hrem_split]
            have hcond_eq :
                ((∃ k' m', k' ≤ B ∧ m' < 2 ^ k' ∧
                    (2 ^ k - 1) + m ≤ (2 ^ k' - 1) + m' ∧ R (x₀, (natToBits k' m').reverse) = true) ∨
                  (pb :: pad').length < remIter + 1) ↔
                ((∃ k' m', k' ≤ B ∧ m' < 2 ^ k' ∧
                    (2 ^ (k + 1) - 1) + 0 ≤ (2 ^ k' - 1) + m' ∧ R (x₀, (natToBits k' m').reverse) = true) ∨
                  pad'.length < remIter) := by
              simp only [List.length_cons, Nat.add_lt_add_iff_right]
              constructor
              · rintro (⟨k', m', hk', hm', hle, hR'⟩ | hlt)
                · left
                  refine ⟨k', m', hk', hm', ?_, hR'⟩
                  by_contra hlt'
                  have heq_pos : (2 ^ k - 1) + m = (2 ^ k' - 1) + m' := by omega
                  have hk_eq : k' = k := by
                    by_contra hne
                    rcases lt_or_gt_of_ne hne with h1 | h1
                    · have hp1 : 2 ^ (k' + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
                      have hp2 : 2 ^ (k' + 1) = 2 * 2 ^ k' := by rw [pow_succ']
                      omega
                    · have hp1 : 2 ^ (k + 1) ≤ 2 ^ k' := Nat.pow_le_pow_right (by omega) (by omega)
                      have hp2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
                      omega
                  subst hk_eq
                  have hm_eq' : m' = m := by omega
                  subst hm_eq'
                  rw [hR] at hR'; cases hR'
                · exact Or.inr hlt
              · rintro (⟨k', m', hk', hm', hle, hR'⟩ | hlt)
                · exact Or.inl ⟨k', m', hk', hm', by omega, hR'⟩
                · exact Or.inr hlt
            simp only [hcond_eq]
            exact rIn_mono (rIn_trans (rIn_trans (rIn_trans (rIn_single hpop) hcall) hinc) hih) (by
              simp only [List.length_cons, stepCost]
              nlinarith)
          · -- k = B and m = 2 ^ B - 1: final candidate passed!
            have hk_eq : k = B := by omega
            have h2k : 2 ^ k = 2 ^ B := by rw [hk_eq]
            have hrem0 : B - k = 0 := by omega
            rw [hrem0, List.replicate_zero] at hinc hcall hpop ⊢
            dsimp only at hinc
            have hremIter0 : remIter = 0 := by
              have hpow2 : 2 ^ (B + 1) = 2 * 2 ^ B := by rw [pow_succ']
              have hpow0 : 1 ≤ 2 ^ B := Nat.one_le_two_pow
              omega
            have hnot_cond : ¬ ((∃ k' m', k' ≤ B ∧ m' < 2 ^ k' ∧
                (2 ^ k - 1) + m ≤ (2 ^ k' - 1) + m' ∧ R (x₀, (natToBits k' m').reverse) = true) ∨
                (pb :: pad').length < remIter + 1) := by
              rintro (⟨k', m', hk', hm', hle, hR'⟩ | hlt)
              · have hk'_eq : k' = B := by
                  by_contra hne
                  have hlt' : k' < B := by omega
                  have hp1 : 2 ^ (k' + 1) ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) (by omega)
                  have hp2 : 2 ^ (k' + 1) = 2 * 2 ^ k' := by rw [pow_succ']
                  omega
                subst hk'_eq
                have hm'_eq : m' = m := by omega
                subst hm'_eq
                have hkk : k = B := hk_eq
                subst hkk
                rw [hR] at hR'; cases hR'
              · simp only [List.length_cons] at hlt; omega
            rw [if_neg hnot_cond]
            have hok := ok_run p R M a none (bitEncode pad') x₀.reverse (List.replicate k false)
            simp only [OMA.R_ComplexityTheory_NP_ne_coNP_R1.word_encoding_length, List.length_replicate,
              List.length_reverse, List.reverse_reverse] at hok
            exact rIn_mono (rIn_trans (rIn_trans (rIn_trans (rIn_single hpop) hcall) hinc) hok) (by
              simp only [List.length_cons, stepCost]
              nlinarith)

end Machine

end OMA.P_ComplexityTheory_NP_ne_coNP_R1_H2_R1_H1

theorem OMA.solution : OMA.R_ComplexityTheory_NP_ne_coNP_R1_H2_R1.H1 := by
  classical
  open ComplexityTheory BitstringEncoding Turing OMA.P_ComplexityTheory_NP_ne_coNP_R1_H2_R1_H1 in
  intro L a hL_co ha
  obtain ⟨p, R, hR_poly, hspec⟩ := hL_co
  obtain ⟨M⟩ := hR_poly
  have hL_iff : ∀ x : List Bool, L x = true ↔ ∀ w : List Bool, w.length ≤ p.eval x.length → R (x, w) = false := by
    intro x
    have hcomp : (Lᶜ) x = !(L x) := rfl
    have hs := hspec x
    rw [hcomp] at hs
    cases hLx : L x with
    | true =>
      rw [hLx] at hs
      simp only [Bool.not_true, Bool.false_eq_true, false_iff, not_exists, not_and] at hs
      simp only [true_iff]
      intro w hw
      have hne := hs w hw
      cases hRw : R (x, w) <;> simp_all
    | false =>
      rw [hLx] at hs
      simp only [Bool.not_false, true_iff] at hs
      simp only [Bool.false_eq_true, false_iff, not_forall]
      obtain ⟨w, hw, hRw⟩ := hs
      exact ⟨w, hw, by rw [hRw]; decide⟩
  let F₀ : List Bool → List Bool := fun v =>
    match undelimit v with
    | none => a
    | some (x, pad) =>
      if (∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) = true) ∨
          pad.length < 2 ^ (p.eval x.length + 1) - 1 then a
      else x
  refine ⟨F₀, ?_, ?_⟩
  · -- Prove IsPolyTime F₀ via tmN p R M a
    let d := p.natDegree
    let Q_in : Polynomial ℕ := 6 * Polynomial.X + 3 * p + 1
    let stepPoly : Polynomial ℕ := M.time.comp Q_in + 4 * p + 2 * Polynomial.X + 12
    let phase2Poly : Polynomial ℕ :=
      Polynomial.C (d + 1) * ((Polynomial.X + 1) ^ d * (2 * Polynomial.X + 4) + 2) +
        (Polynomial.X + 1) ^ d + 1
    let totalPoly : Polynomial ℕ :=
      Polynomial.X + 1 + phase2Poly + Polynomial.X * stepPoly + (4 * Polynomial.X + p + 10)
    refine ⟨{
      tm := tmN p R M a
      inputAlphabet := Equiv.refl Bool
      outputAlphabet := Equiv.refl Bool
      time := totalPoly
      outputsFun := fun v => by
        change StateTransition.EvalsToInTime (tmN p R M a).step
          (initList (tmN p R M a) ((bitEncode v).map (Equiv.refl Bool).symm))
          (some (haltList (tmN p R M a) ((bitEncode (F₀ v)).map (Equiv.refl Bool).symm)))
          (totalPoly.eval (bitEncode v).length)
        simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id]
        set L_v := (bitEncode v).length
        have hvL : v.length ≤ L_v := by
          dsimp only [L_v]
          rw [OMA.R_ComplexityTheory_NP_ne_coNP_R1.word_encoding_length]
          omega
        have hparse := parse_run_aux p R M a v.length v [] none le_rfl
        simp only [List.length_nil, zero_add, List.append_nil] at hparse
        rw [initList_eq]
        have hex : ∃ n ≤ totalPoly.eval L_v,
            (flip bind (tmN p R M a).step)^[n]
              (some (mkCfg p R M a (some (Sum.inl (Sum.inl lParse))) none M.tm.initialState
                (bitEncode v) [] [] [] [] [] (empM R M))) =
            some (haltList (tmN p R M a) (bitEncode (F₀ v))) := by
          dsimp only [F₀]
          cases hu : undelimit v with
          | none =>
            rw [hu] at hparse
            obtain ⟨x', hx', h1⟩ := hparse
            have h2 := fail_run p R M a none [] x' [] []
            simp only [List.length_nil, add_zero, zero_add] at h2
            refine rIn_mono (rIn_trans h1 h2) ?_
            dsimp only [totalPoly]
            simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
              Polynomial.eval_ofNat, Polynomial.eval_one]
            omega
          | some pair =>
            obtain ⟨x, pad⟩ := pair
            rw [hu] at hparse
            obtain ⟨r1, h1⟩ := hparse
            have hlen_xp := undelimit_length_le hu
            have hxL : x.length ≤ L_v := by omega
            have hpadL : pad.length ≤ L_v := by omega
            have h2 := poly_loop_run p R M a (bitEncode pad) x.reverse d 0 (by omega) r1
            simp only [Finset.range_zero, Finset.sum_empty, List.replicate_zero, pow_zero,
              List.replicate_one, List.length_reverse] at h2
            have h3 := drainS_run p R M a none (bitEncode pad) x.reverse
              (List.replicate (p.eval x.length) true) (List.replicate (x.length ^ d) true)
            simp only [List.length_replicate] at h3
            have hrem_pos : 1 ≤ 2 ^ (p.eval x.length + 1) - 1 := by
              have : 2 ≤ 2 ^ (p.eval x.length + 1) := by
                rw [pow_succ']
                have := @Nat.one_le_two_pow (p.eval x.length)
                omega
              omega
            have h4 := loop_run p R M a x L_v hxL (2 ^ (p.eval x.length + 1) - 1) hrem_pos
              0 0 (Nat.zero_le _) (by norm_num) (by simp) pad none
            simp only [natToBits, Nat.sub_zero, pow_zero, Nat.sub_self, zero_add] at h4
            have hbad_iff :
                (∃ k' m', k' ≤ p.eval x.length ∧ m' < 2 ^ k' ∧
                    0 ≤ 2 ^ k' - 1 + m' ∧ R (x, (natToBits k' m').reverse) = true) ↔
                (∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) = true) := by
              constructor
              · rintro ⟨k', m', hk', _, _, hR'⟩
                exact ⟨(natToBits k' m').reverse, by rw [List.length_reverse, natToBits_length]; exact hk', hR'⟩
              · rintro ⟨w, hw, hRw⟩
                refine ⟨w.length, bitsToNat w.reverse, hw, ?_, Nat.zero_le _, ?_⟩
                · simpa [List.length_reverse] using bitsToNat_lt w.reverse
                · have hnb := natToBits_bitsToNat w.reverse
                  rw [List.length_reverse] at hnb
                  rw [hnb, List.reverse_reverse]
                  exact hRw
            simp only [hbad_iff] at h4
            refine rIn_mono (rIn_trans (rIn_trans (rIn_trans h1 h2) h3) h4) ?_
            have hpxL : p.eval x.length ≤ p.eval L_v := eval_mono p hxL
            have hpowL : (x.length + 1) ^ d ≤ (L_v + 1) ^ d := Nat.pow_le_pow_left (by omega) d
            have hxpowL : x.length ^ d ≤ (L_v + 1) ^ d := Nat.pow_le_pow_left (by omega) d
            have hstep_eq : stepPoly.eval L_v =
                (M.time.comp (6 * Polynomial.X + 3 * p + 1)).eval L_v + 4 * p.eval L_v + 2 * L_v + 12 := by
              dsimp only [stepPoly, Q_in]
              simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
                Polynomial.eval_ofNat]
            have hph2_le : (d + 1) * ((x.length + 1) ^ d * (2 * x.length + 4) + 2) + (x.length ^ d + 1) ≤
                phase2Poly.eval L_v := by
              dsimp only [phase2Poly]
              simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
                Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
              have hm1 : (x.length + 1) ^ d * (2 * x.length + 4) ≤ (L_v + 1) ^ d * (2 * L_v + 4) :=
                Nat.mul_le_mul hpowL (by omega)
              have hm2 : (d + 1) * ((x.length + 1) ^ d * (2 * x.length + 4) + 2) ≤
                  (d + 1) * ((L_v + 1) ^ d * (2 * L_v + 4) + 2) :=
                Nat.mul_le_mul_left _ (by omega)
              omega
            have hloop_le : pad.length * stepPoly.eval L_v ≤ L_v * stepPoly.eval L_v :=
              Nat.mul_le_mul_right _ hpadL
            dsimp only [totalPoly]
            simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
              Polynomial.eval_one, Polynomial.eval_ofNat]
            rw [← hstep_eq]
            dsimp only [d] at *
            omega
        exact Classical.choice (by
          obtain ⟨n, hle, he⟩ := hex
          exact ⟨⟨⟨n, he⟩, hle⟩⟩)
    }⟩
  · -- Prove soundness and completeness of F₀
    intro x
    constructor
    · intro hx
      have hall := (hL_iff x).mp hx
      refine ⟨delimit x ++ List.replicate (2 ^ (p.eval x.length + 1)) false, ?_⟩
      dsimp only [F₀]
      rw [undelimit_delimit]
      dsimp only
      have hnot : ¬ ((∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) = true) ∨
          (List.replicate (2 ^ (p.eval x.length + 1)) false).length < 2 ^ (p.eval x.length + 1) - 1) := by
        rintro (⟨w, hw, hRw⟩ | hlt)
        · rw [hall w hw] at hRw; cases hRw
        · rw [List.length_replicate] at hlt
          have h1 : 1 ≤ 2 ^ (p.eval x.length + 1) := Nat.one_le_two_pow
          omega
      rw [if_neg hnot]
    · rintro ⟨v, rfl⟩
      dsimp only [F₀]
      cases hu : undelimit v with
      | none => exact ha
      | some pair =>
        obtain ⟨x, pad⟩ := pair
        dsimp only
        by_cases hc : (∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) = true) ∨
            pad.length < 2 ^ (p.eval x.length + 1) - 1
        · rw [if_pos hc]; exact ha
        · rw [if_neg hc]
          rw [hL_iff]
          intro w hw
          cases hRw : R (x, w) with
          | false => rfl
          | true => exact absurd (Or.inl ⟨w, hw, hRw⟩) hc


