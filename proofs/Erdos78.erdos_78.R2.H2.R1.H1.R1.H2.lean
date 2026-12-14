import OMAReductions.R_Erdos78_erdos_78_R2_H2_R1_H1_R1

/-!
# Polynomial-time seed search and decoder compiler for Erdős problem 78 (`R2.H2.R1.H1.R1.H2`)

Given polynomial-time Turing machines for `test : List Bool × ℕ → Bool` and
`decode : ℕ × (List Bool × ℕ × ℕ) → Bool` and a fixed exponent `e : ℕ`, we construct a
polynomial-time `FinTM2` computing `adj (xs, u, v)` as follows:
1. Scan `delimit (bitEncode xs)` on the input stack, preserving its exact reversal in `xsRev`
   while initializing an `e`-digit base-`xs.length` unary odometer (`rem i`, `done i` for `i : Fin e`).
2. Iterate `q = 0, 1, ..., xs.length ^ e - 1` using the unary odometer paired with a binary
   counter `qStk` (`encodeNat q` incremented via `succBits`). On each tick, copy
   `bitEncode (xs, q)` onto `T.k₀`, simulate `T`, and pop its single output bit from `T.k₁`
   (which empties all stacks of `T` since `haltList` clears all other stacks).
3. At the first passing `q`, clear the odometer stacks, write
   `bitEncode (q, (xs, u, v)) = delimit (encodeNat q) ++ delimit (bitEncode xs) ++ bitEncode (u, v)`
   onto `D.k₀`, and simulate `D`. If no `q < xs.length ^ e` passes, clear all auxiliary stacks
   and output `false`.
-/

namespace OMA.P_Erdos78_R2_H2_R1_H1_R1_H2

open Turing Computability ComplexityTheory BitstringEncoding

/- ## Section 1: Reachability, polynomial monotonicity, binary increment, and seed search -/

private def RIn {α : Type} (f : α → Option α) (a : α) (b : Option α) (m : ℕ) : Prop :=
  ∃ n ≤ m, (flip bind f)^[n] (some a) = b

private lemma RIn.refl {α : Type} {f : α → Option α} (a : α) : RIn f a (some a) 0 :=
  ⟨0, le_rfl, rfl⟩

private lemma RIn.single {α : Type} {f : α → Option α} {a b : α} (h : f a = some b) :
    RIn f a (some b) 1 :=
  ⟨1, le_rfl, h⟩

private lemma RIn.trans {α : Type} {f : α → Option α} {a b : α} {c : Option α} {m₁ m₂ : ℕ}
    (h₁ : RIn f a (some b) m₁) (h₂ : RIn f b c m₂) : RIn f a c (m₁ + m₂) := by
  obtain ⟨n₁, hn₁, e₁⟩ := h₁
  obtain ⟨n₂, hn₂, e₂⟩ := h₂
  refine ⟨n₂ + n₁, by omega, ?_⟩
  rw [Function.iterate_add_apply, e₁, e₂]

private lemma RIn.mono {α : Type} {f : α → Option α} {a : α} {b : Option α} {m m' : ℕ}
    (h : RIn f a b m) (hm : m ≤ m') : RIn f a b m' := by
  obtain ⟨n, hn, e⟩ := h
  exact ⟨n, hn.trans hm, e⟩

private lemma eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval_add]; exact Nat.add_le_add hp hq
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

private def succBits : List Bool → List Bool
  | [] => [true]
  | false :: bs => true :: bs
  | true :: bs => false :: succBits bs

private lemma succBits_encodePosNum : ∀ p : PosNum, succBits (encodePosNum p) = encodePosNum p.succ
  | .one => rfl
  | .bit0 _ => rfl
  | .bit1 p => by simp [encodePosNum, PosNum.succ, succBits, succBits_encodePosNum p]

private lemma succBits_encodeNum : ∀ m : Num, succBits (encodeNum m) = encodeNum m.succ
  | 0 => rfl
  | .pos p => succBits_encodePosNum p

private lemma succBits_encodeNat (n : ℕ) : succBits (encodeNat n) = encodeNat (n + 1) := by
  unfold encodeNat
  rw [Nat.cast_succ, Num.add_one, succBits_encodeNum]

private lemma length_succBits_le (bs : List Bool) : (succBits bs).length ≤ bs.length + 1 := by
  induction bs with
  | nil => simp [succBits]
  | cons b bs ih =>
    cases b <;> simp [succBits]
    omega

private lemma length_encodeNat_le (n : ℕ) : (encodeNat n).length ≤ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← succBits_encodeNat]
    exact (length_succBits_le _).trans (by omega)

private lemma delimit_bitEncode_cons (b : Bool) (s rest : List Bool) :
    delimit (bitEncode (b :: s)) ++ rest =
      true :: true :: true :: b :: true :: false :: (delimit (bitEncode s) ++ rest) :=
  rfl

private lemma delimit_bitEncode_nil (rest : List Bool) :
    delimit (bitEncode ([] : List Bool)) ++ rest = false :: rest :=
  rfl

private lemma length_bitEncode_list_bool (s : List Bool) : (bitEncode s).length = 3 * s.length := by
  change (((s.map bitEncode).map delimit).flatten).length = 3 * s.length
  induction s with
  | nil => rfl
  | cons b s ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append]
    rw [ih]
    have hb : (delimit (bitEncode b)).length = 3 := rfl
    rw [hb, List.length_cons]
    omega

private def findSeedFrom (test : List Bool × ℕ → Bool) (xs : List Bool) (q : ℕ) : ℕ → Option ℕ
  | 0 => none
  | rem + 1 => if test (xs, q) then some q else findSeedFrom test xs (q + 1) rem

private def findSeed (e : ℕ) (test : List Bool × ℕ → Bool) (xs : List Bool) : Option ℕ :=
  findSeedFrom test xs 0 (xs.length ^ e)

private def adjFn (e : ℕ) (test : List Bool × ℕ → Bool)
    (decode : ℕ × (List Bool × ℕ × ℕ) → Bool) (p : List Bool × ℕ × ℕ) : Bool :=
  match findSeed e test p.1 with
  | some q => decode (q, p)
  | none => false

private lemma findSeedFrom_some {test : List Bool × ℕ → Bool} {xs : List Bool} {q rem q' : ℕ}
    (h : findSeedFrom test xs q rem = some q') :
    q ≤ q' ∧ q' < q + rem ∧ test (xs, q') = true := by
  induction rem generalizing q with
  | zero => simp [findSeedFrom] at h
  | succ rem ih =>
    simp only [findSeedFrom] at h
    cases ht : test (xs, q) with
    | true =>
      rw [ht] at h
      simp only [↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨le_rfl, by omega, ht⟩
    | false =>
      rw [ht] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨h1, h2, h3⟩ := ih h
      exact ⟨by omega, by omega, h3⟩

private lemma findSeedFrom_none {test : List Bool × ℕ → Bool} {xs : List Bool} {q rem : ℕ}
    (h : findSeedFrom test xs q rem = none) :
    ∀ q', q ≤ q' → q' < q + rem → test (xs, q') = false := by
  induction rem generalizing q with
  | zero => intro q' h1 h2; omega
  | succ rem ih =>
    simp only [findSeedFrom] at h
    cases ht : test (xs, q) with
    | true => rw [ht] at h; simp at h
    | false =>
      rw [ht] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      intro q' h1 h2
      rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
      · exact ht
      · exact ih h q' (by omega) (by omega)

/- ## Section 2: Base-`n` odometer arithmetic -/

private def OdomAt (e n k : ℕ) (rm dn : Fin e → List Bool) : Prop :=
  ∀ i : Fin e, (dn i).length = (k / n ^ i.val) % n ∧ (rm i).length = n - 1 - (k / n ^ i.val) % n

private def OdomCarry (e n k j : ℕ) (rm dn : Fin e → List Bool) : Prop :=
  (∀ i : Fin e, i.val < j → dn i = [] ∧ (rm i).length = n - 1) ∧
  (∀ i : Fin e, j ≤ i.val →
    (dn i).length = (k / n ^ i.val) % n ∧ (rm i).length = n - 1 - (k / n ^ i.val) % n)

private lemma odom_init (e n : ℕ) :
    OdomAt e n 0 (fun _ => List.replicate (n - 1) true) (fun _ => []) := by
  intro _
  simp

private lemma odomAt_to_carry0 {e n k : ℕ} {rm dn : Fin e → List Bool} (h : OdomAt e n k rm dn) :
    OdomCarry e n k 0 rm dn :=
  ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), fun i _ => h i⟩

private lemma odom_carry_succ {n k j : ℕ} (hn : 1 ≤ n)
    (hmod : k % n ^ j = n ^ j - 1) (hdig : (k / n ^ j) % n = n - 1) :
    k % n ^ (j + 1) = n ^ (j + 1) - 1 := by
  have hpow : 1 ≤ n ^ j := Nat.one_le_pow j n hn
  have hpow1 : 1 ≤ n ^ (j + 1) := Nat.one_le_pow (j + 1) n hn
  have hk : k + 1 = (k / n ^ j + 1) * n ^ j := by
    have hdiv := Nat.div_add_mod k (n ^ j)
    rw [hmod] at hdiv
    rw [Nat.add_mul, one_mul, mul_comm (k / n ^ j)]
    omega
  have hq : k / n ^ j + 1 = (k / n ^ j / n + 1) * n := by
    have hdiv := Nat.div_add_mod (k / n ^ j) n
    rw [hdig] at hdiv
    rw [Nat.add_mul, one_mul, mul_comm (k / n ^ j / n)]
    omega
  have hmul : k + 1 = (k / n ^ j / n + 1) * n ^ (j + 1) := by
    rw [hk, hq, pow_succ]
    ring
  have h1 : k = (k / n ^ j / n) * n ^ (j + 1) + (n ^ (j + 1) - 1) := by
    rw [Nat.add_mul, one_mul] at hmul
    omega
  conv_lhs => rw [h1]
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]

private lemma odom_carry_absorb_lt {n k j i : ℕ} (hn : 1 ≤ n)
    (hmod : k % n ^ j = n ^ j - 1) (hij : i < j) :
    ((k + 1) / n ^ i) % n = 0 := by
  have hpow : 1 ≤ n ^ j := Nat.one_le_pow j n hn
  have hk : k + 1 = (k / n ^ j + 1) * n ^ j := by
    have hdiv := Nat.div_add_mod k (n ^ j)
    rw [hmod] at hdiv
    rw [Nat.add_mul, one_mul, mul_comm (k / n ^ j)]
    omega
  have hsplit : n ^ j = n ^ (j - i - 1) * n * n ^ i := by
    rw [← pow_succ, ← pow_add]
    congr 1
    omega
  rw [hk, hsplit, ← mul_assoc, Nat.mul_div_cancel _ (Nat.pow_pos hn), ← mul_assoc]
  exact Nat.mul_mod_left _ n

private lemma odom_carry_absorb_eq {n k j : ℕ} (hn : 1 ≤ n)
    (hmod : k % n ^ j = n ^ j - 1) (hdig : (k / n ^ j) % n < n - 1) :
    ((k + 1) / n ^ j) % n = (k / n ^ j) % n + 1 := by
  have hpow : 1 ≤ n ^ j := Nat.one_le_pow j n hn
  have hk : k + 1 = (k / n ^ j + 1) * n ^ j := by
    have hdiv := Nat.div_add_mod k (n ^ j)
    rw [hmod] at hdiv
    rw [Nat.add_mul, one_mul, mul_comm (k / n ^ j)]
    omega
  rw [hk, Nat.mul_div_cancel _ (Nat.pow_pos hn)]
  have hdiv := Nat.div_add_mod (k / n ^ j) n
  have h1 : k / n ^ j + 1 = n * (k / n ^ j / n) + ((k / n ^ j) % n + 1) := by omega
  rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

private lemma odom_carry_absorb_gt {n k j i : ℕ} (hn : 1 ≤ n)
    (hmod : k % n ^ j = n ^ j - 1) (hdig : (k / n ^ j) % n < n - 1) (hji : j < i) :
    ((k + 1) / n ^ i) % n = (k / n ^ i) % n := by
  have hpow : 1 ≤ n ^ j := Nat.one_le_pow j n hn
  have hk : k + 1 = (k / n ^ j + 1) * n ^ j := by
    have hdiv := Nat.div_add_mod k (n ^ j)
    rw [hmod] at hdiv
    rw [Nat.add_mul, one_mul, mul_comm (k / n ^ j)]
    omega
  have hstep : (k + 1) / n ^ (j + 1) = k / n ^ (j + 1) := by
    rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    rw [hk, Nat.mul_div_cancel _ (Nat.pow_pos hn)]
    have hdiv := Nat.div_add_mod (k / n ^ j) n
    have h1 : k / n ^ j + 1 = n * (k / n ^ j / n) + ((k / n ^ j) % n + 1) := by omega
    have hlt : ((k / n ^ j) % n + 1) / n = 0 := Nat.div_eq_of_lt (by omega)
    rw [h1, Nat.mul_add_div hn, hlt, add_zero]
  have hsplit : n ^ i = n ^ (j + 1) * n ^ (i - (j + 1)) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hsplit, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hstep]

private lemma odom_overflow_eq {e n k : ℕ} (hn : 1 ≤ n) (hk : k < n ^ e)
    (hmod : k % n ^ e = n ^ e - 1) : k + 1 = n ^ e := by
  have hpow : 1 ≤ n ^ e := Nat.one_le_pow e n hn
  rw [Nat.mod_eq_of_lt hk] at hmod
  omega

private lemma odom_no_overflow_lt {e n k j : ℕ} (hn : 1 ≤ n) (hj : j < e) (hk : k < n ^ e)
    (hdig : (k / n ^ j) % n < n - 1) : k + 1 < n ^ e := by
  by_contra hge
  have hkeq : k = n ^ e - 1 := by omega
  have hpowj : 1 ≤ n ^ j := Nat.one_le_pow j n hn
  have hpowe : n ^ e = n ^ (e - j - 1) * n * n ^ j := by
    rw [← pow_succ, ← pow_add]
    congr 1
    omega
  have hq : k / n ^ j = n ^ (e - j - 1) * n - 1 := by
    have hpos : 1 ≤ n ^ (e - j - 1) * n := Nat.mul_pos (Nat.pow_pos hn) hn
    have h1 : k = n ^ j * (n ^ (e - j - 1) * n - 1) + (n ^ j - 1) := by
      rw [hkeq, hpowe, mul_comm (n ^ j), Nat.sub_mul, one_mul]
      have h2 : n ^ j ≤ n ^ (e - j - 1) * n * n ^ j :=
        Nat.le_mul_of_pos_left _ hpos
      omega
    rw [h1, Nat.mul_add_div (Nat.pow_pos hn), Nat.div_eq_of_lt (by omega), add_zero]
  have hpos2 : 1 ≤ n ^ (e - j - 1) := Nat.one_le_pow _ n hn
  have h2 : n ^ (e - j - 1) * n - 1 = (n ^ (e - j - 1) - 1) * n + (n - 1) := by
    rw [Nat.sub_mul, one_mul]
    have h3 : n ≤ n ^ (e - j - 1) * n := Nat.le_mul_of_pos_left _ hpos2
    omega
  rw [hq, h2, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)] at hdig
  omega

/- ## Section 3: Machine architecture -/

private inductive Aux (e : ℕ)
  | inp
  | xsRev
  | qStk
  | tmp
  | rem (i : Fin e)
  | done (i : Fin e)
  deriving DecidableEq

private def auxEquiv (e : ℕ) : Aux e ≃ Fin 4 ⊕ Fin e ⊕ Fin e where
  toFun
    | .inp => .inl 0
    | .xsRev => .inl 1
    | .qStk => .inl 2
    | .tmp => .inl 3
    | .rem i => .inr (.inl i)
    | .done i => .inr (.inr i)
  invFun
    | .inl i =>
      match i.val with
      | 0 => .inp
      | 1 => .xsRev
      | 2 => .qStk
      | _ => .tmp
    | .inr (.inl i) => .rem i
    | .inr (.inr i) => .done i
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with i | i | i
    · fin_cases i <;> rfl
    · rfl
    · rfl

private instance instFintypeAux (e : ℕ) : Fintype (Aux e) :=
  Fintype.ofEquiv _ (auxEquiv e).symm

private inductive Ph (e : ℕ)
  | parseXs
  | qToTmp
  | tmpToQTest
  | xsToTmpTest
  | tmpToXs
  | checkTest
  | incQ
  | incQRestore
  | inpToTmp
  | tmpToDecUV
  | xsToDec
  | qToTmpDec
  | tmpToDecQ
  | failDrainQ
  | failDrainXs
  | failDrainInp
  | stepOdom (i : Fin e)
  | refillOdom (i : Fin e)
  | clearRem (i : Fin e)
  | clearDone (i : Fin e)
  deriving DecidableEq

private def phEquiv (e : ℕ) : Ph e ≃ Fin 16 ⊕ Fin e ⊕ Fin e ⊕ Fin e ⊕ Fin e where
  toFun
    | .parseXs => .inl 0
    | .qToTmp => .inl 1
    | .tmpToQTest => .inl 2
    | .xsToTmpTest => .inl 3
    | .tmpToXs => .inl 4
    | .checkTest => .inl 5
    | .incQ => .inl 6
    | .incQRestore => .inl 7
    | .inpToTmp => .inl 8
    | .tmpToDecUV => .inl 9
    | .xsToDec => .inl 10
    | .qToTmpDec => .inl 11
    | .tmpToDecQ => .inl 12
    | .failDrainQ => .inl 13
    | .failDrainXs => .inl 14
    | .failDrainInp => .inl 15
    | .stepOdom i => .inr (.inl i)
    | .refillOdom i => .inr (.inr (.inl i))
    | .clearRem i => .inr (.inr (.inr (.inl i)))
    | .clearDone i => .inr (.inr (.inr (.inr i)))
  invFun
    | .inl i =>
      match i.val with
      | 0 => .parseXs
      | 1 => .qToTmp
      | 2 => .tmpToQTest
      | 3 => .xsToTmpTest
      | 4 => .tmpToXs
      | 5 => .checkTest
      | 6 => .incQ
      | 7 => .incQRestore
      | 8 => .inpToTmp
      | 9 => .tmpToDecUV
      | 10 => .xsToDec
      | 11 => .qToTmpDec
      | 12 => .tmpToDecQ
      | 13 => .failDrainQ
      | 14 => .failDrainXs
      | _ => .failDrainInp
    | .inr (.inl i) => .stepOdom i
    | .inr (.inr (.inl i)) => .refillOdom i
    | .inr (.inr (.inr (.inl i))) => .clearRem i
    | .inr (.inr (.inr (.inr i))) => .clearDone i
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with i | i | i | i | i
    · fin_cases i <;> rfl
    · rfl
    · rfl
    · rfl
    · rfl

private instance instFintypePh (e : ℕ) : Fintype (Ph e) :=
  Fintype.ofEquiv _ (phEquiv e).symm

private abbrev Reg := Option Bool × Bool

private def defaultReg : Reg := (none, false)

section Machine

variable (e : ℕ)
variable {test : List Bool × ℕ → Bool}
variable {decode : ℕ × (List Bool × ℕ × ℕ) → Bool}
variable (hT : TM2ComputableInPolyTime bitEncode bitEncode test)
variable (hD : TM2ComputableInPolyTime bitEncode bitEncode decode)

private abbrev K (e : ℕ) (T D : FinTM2) : Type := Aux e ⊕ T.K ⊕ D.K

private abbrev G (e : ℕ) (T D : FinTM2) : K e T D → Type
  | .inl _ => Bool
  | .inr (.inl k) => T.Γ k
  | .inr (.inr k) => D.Γ k

private abbrev L (e : ℕ) (T D : FinTM2) : Type := Ph e ⊕ T.Λ ⊕ D.Λ

private abbrev V (T D : FinTM2) : Type := T.σ × D.σ × Reg

private abbrev St (e : ℕ) (T D : FinTM2) : Type := TM2.Stmt (G e T D) (L e T D) (V T D)

private abbrev StkT (T : FinTM2) := ∀ k : T.K, List (T.Γ k)
private abbrev StkD (D : FinTM2) := ∀ k : D.K, List (D.Γ k)

private def nilS (M : FinTM2) : ∀ k : M.K, List (M.Γ k) := fun _ => []

private def oneS (M : FinTM2) (k : M.K) (xs : List (M.Γ k)) : ∀ j : M.K, List (M.Γ j) :=
  fun j => @dite (List (M.Γ j)) (j = k) (M.kDecidableEq j k)
    (fun h => by rw [h]; exact xs) (fun _ => [])

private lemma oneS_at (M : FinTM2) (k : M.K) (xs : List (M.Γ k)) : oneS M k xs k = xs := by
  simp [oneS]

private lemma oneS_nil (M : FinTM2) (k : M.K) : oneS M k [] = nilS M := by
  funext j
  by_cases h : j = k
  · subst h; simp [oneS, nilS]
  · simp [oneS, nilS, h]

private lemma update_oneS (M : FinTM2) (k : M.K) (xs ys : List (M.Γ k)) :
    Function.update (oneS M k xs) k ys = oneS M k ys := by
  funext j
  by_cases h : j = k
  · subst h; simp [oneS]
  · simp [Function.update_of_ne, h, oneS]

private lemma initList_stk (M : FinTM2) (xs : List (M.Γ M.k₀)) :
    (initList M xs).stk = oneS M M.k₀ xs := by
  funext j
  by_cases h : j = M.k₀
  · subst h; simp [initList, oneS]
  · simp [initList, oneS, h]

private lemma haltList_stk (M : FinTM2) (xs : List (M.Γ M.k₁)) :
    (haltList M xs).stk = oneS M M.k₁ xs := by
  funext j
  by_cases h : j = M.k₁
  · subst h; simp [haltList, oneS]
  · simp [haltList, oneS, h]

private def setOpt {T D : FinTM2} (v : V T D) (o : Option Bool) : V T D :=
  (v.1, v.2.1, o, v.2.2.2)

private def setReg {T D : FinTM2} (v : V T D) (r : Reg) : V T D :=
  (v.1, v.2.1, r)

private def getOpt {T D : FinTM2} (v : V T D) : Option Bool := v.2.2.1
private def getFlag {T D : FinTM2} (v : V T D) : Bool := v.2.2.2
private def optBit {T D : FinTM2} (v : V T D) : Bool := v.2.2.1.getD false

private def resetGoto {e : ℕ} {T D : FinTM2} (l : L e T D) : St e T D :=
  .load (fun v => setReg v defaultReg) (.goto fun _ => l)

private def liftT (e : ℕ) (T D : FinTM2) : TM2.Stmt T.Γ T.Λ T.σ → St e T D
  | .push k f q => .push (.inr (.inl k)) (fun v => f v.1) (liftT e T D q)
  | .peek k f q => .peek (.inr (.inl k)) (fun v o => (f v.1 o, v.2)) (liftT e T D q)
  | .pop k f q => .pop (.inr (.inl k)) (fun v o => (f v.1 o, v.2)) (liftT e T D q)
  | .load a q => .load (fun v => (a v.1, v.2)) (liftT e T D q)
  | .branch f q₁ q₂ => .branch (fun v => f v.1) (liftT e T D q₁) (liftT e T D q₂)
  | .goto f => .goto (fun v => .inr (.inl (f v.1)))
  | .halt => .goto (fun _ => .inl .checkTest)

private def liftD (e : ℕ) (T D : FinTM2) : TM2.Stmt D.Γ D.Λ D.σ → St e T D
  | .push k f q => .push (.inr (.inr k)) (fun v => f v.2.1) (liftD e T D q)
  | .peek k f q => .peek (.inr (.inr k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (liftD e T D q)
  | .pop k f q => .pop (.inr (.inr k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (liftD e T D q)
  | .load a q => .load (fun v => (v.1, a v.2.1, v.2.2)) (liftD e T D q)
  | .branch f q₁ q₂ => .branch (fun v => f v.2.1) (liftD e T D q₁) (liftD e T D q₂)
  | .goto f => .goto (fun v => .inr (.inr (f v.2.1)))
  | .halt => .halt

private def pushAllRem (e : ℕ) (T D : FinTM2) : (k : ℕ) → k ≤ e → St e T D → St e T D
  | 0, _, q => q
  | k + 1, hk, q =>
    .push (.inl (.rem ⟨k, hk⟩)) (fun _ => true)
      (pushAllRem e T D k (Nat.le_of_succ_le hk) q)

private def controlPh : Ph e → St e hT.tm hD.tm
  | .parseXs =>
    .pop (.inl .inp) setOpt <|
      .branch (fun v => getOpt v == some true)
        (.push (.inl .xsRev) (fun _ => true) <|
         .pop (.inl .inp) setOpt <|
         .push (.inl .xsRev) optBit <|
         .pop (.inl .inp) setOpt <|
         .push (.inl .xsRev) optBit <|
         .pop (.inl .inp) setOpt <|
         .push (.inl .xsRev) optBit <|
         .pop (.inl .inp) setOpt <|
         .push (.inl .xsRev) optBit <|
         .pop (.inl .inp) setOpt <|
         .push (.inl .xsRev) optBit <|
         .branch getFlag
           (pushAllRem e hT.tm hD.tm e le_rfl
             (.load (fun v => setReg v (none, true)) (.goto fun _ => .inl .parseXs)))
           (.load (fun v => setReg v (none, true)) (.goto fun _ => .inl .parseXs)))
        (.push (.inl .xsRev) (fun _ => false) <|
          if 0 < e then
            .branch getFlag (resetGoto (.inl .qToTmp)) (resetGoto (.inl .failDrainQ))
          else
            resetGoto (.inl .qToTmp))
  | .qToTmp =>
    .pop (.inl .qStk) setOpt <|
      .branch (fun v => (getOpt v).isSome)
        (.push (.inl .tmp) optBit (resetGoto (.inl .qToTmp)))
        (resetGoto (.inl .tmpToQTest))
  | .tmpToQTest =>
    .pop (.inl .tmp) setOpt <|
      .branch (fun v => (getOpt v).isSome)
        (.push (.inl .qStk) optBit <|
         .push (.inr (.inl hT.tm.k₀)) (fun v => hT.inputAlphabet.symm (optBit v))
           (resetGoto (.inl .tmpToQTest)))
        (resetGoto (.inl .xsToTmpTest))
  | .xsToTmpTest =>
    .pop (.inl .xsRev) setOpt <|
      .branch (fun v => (getOpt v).isSome)
        (.push (.inl .tmp) optBit <|
         .push (.inr (.inl hT.tm.k₀)) (fun v => hT.inputAlphabet.symm (optBit v))
           (resetGoto (.inl .xsToTmpTest)))
        (resetGoto (.inl .tmpToXs))
  | .tmpToXs =>
    .pop (.inl .tmp) setOpt <|
      .branch (fun v => (getOpt v).isSome)
        (.push (.inl .xsRev) optBit (resetGoto (.inl .tmpToXs)))
        (resetGoto (.inr (.inl hT.tm.main)))
  | .checkTest =>
    .pop (.inr (.inl hT.tm.k₁)) (fun v o => setOpt v (o.map hT.outputAlphabet)) <|
      .branch (fun v => getOpt v == some true)
        (if h : 0 < e then
          .load (fun v => setReg v (none, true)) (.goto fun _ => .inl (.clearRem ⟨0, h⟩))
         else
          resetGoto (.inl .inpToTmp))
        (if h : 0 < e then
          resetGoto (.inl (.stepOdom ⟨0, h⟩))
         else
          resetGoto (.inl .failDrainQ))
  | .stepOdom i =>
    .pop (.inl (.rem i)) setOpt <|
      .branch (fun v => (getOpt v).isSome)
        (.push (.inl (.done i)) optBit (resetGoto (.inl .incQ)))
        (resetGoto (.inl (.refillOdom i)))
  | .refillOdom i =>
    .pop (.inl (.done i)) setOpt <|
      .branch (fun v => (getOpt v).isSome)
        (.push (.inl (.rem i)) optBit (resetGoto (.inl (.refillOdom i))))
        (if h : i.val + 1 < e then
          resetGoto (.inl (.stepOdom ⟨i.val + 1, h⟩))
         else
          resetGoto (.inl (.clearRem ⟨0, Nat.zero_lt_of_lt i.isLt⟩)))
  | .incQ =>
    .pop (.inl .qStk) setOpt <|
      .branch (fun v => getOpt v == some true)
        (.push (.inl .tmp) (fun _ => false) (resetGoto (.inl .incQ)))
        (.push (.inl .qStk) (fun _ => true) (resetGoto (.inl .incQRestore)))
  | .incQRestore =>
    .pop (.inl .tmp) setOpt <|
      .branch (fun v => (getOpt v).isSome)
        (.push (.inl .qStk) optBit (resetGoto (.inl .incQRestore)))
        (resetGoto (.inl .qToTmp))
  | .clearRem i =>
    .pop (.inl (.rem i)) setOpt <|
      .branch (fun v => (getOpt v).isSome)
        (.load (fun v => setOpt v none) (.goto fun _ => .inl (.clearRem i)))
        (.load (fun v => setOpt v none) (.goto fun _ => .inl (.clearDone i)))
  | .clearDone i =>
    .pop (.inl (.done i)) setOpt <|
      .branch (fun v => (getOpt v).isSome)
        (.load (fun v => setOpt v none) (.goto fun _ => .inl (.clearDone i)))
        (if h : i.val + 1 < e then
          .load (fun v => setOpt v none) (.goto fun _ => .inl (.clearRem ⟨i.val + 1, h⟩))
         else
          .branch getFlag
            (resetGoto (.inl .inpToTmp))
            (resetGoto (.inl .failDrainQ)))
  | .inpToTmp =>
    .pop (.inl .inp) setOpt <|
      .branch (fun v => (getOpt v).isSome)
        (.push (.inl .tmp) optBit (resetGoto (.inl .inpToTmp)))
        (resetGoto (.inl .tmpToDecUV))
  | .tmpToDecUV =>
    .pop (.inl .tmp) setOpt <|
      .branch (fun v => (getOpt v).isSome)
        (.push (.inr (.inr hD.tm.k₀)) (fun v => hD.inputAlphabet.symm (optBit v))
          (resetGoto (.inl .tmpToDecUV)))
        (resetGoto (.inl .xsToDec))
  | .xsToDec =>
    .pop (.inl .xsRev) setOpt <|
      .branch (fun v => (getOpt v).isSome)
        (.push (.inr (.inr hD.tm.k₀)) (fun v => hD.inputAlphabet.symm (optBit v))
          (resetGoto (.inl .xsToDec)))
        (resetGoto (.inl .qToTmpDec))
  | .qToTmpDec =>
    .pop (.inl .qStk) setOpt <|
      .branch (fun v => (getOpt v).isSome)
        (.push (.inl .tmp) optBit (resetGoto (.inl .qToTmpDec)))
        (.push (.inr (.inr hD.tm.k₀)) (fun _ => hD.inputAlphabet.symm false)
          (resetGoto (.inl .tmpToDecQ)))
  | .tmpToDecQ =>
    .pop (.inl .tmp) setOpt <|
      .branch (fun v => (getOpt v).isSome)
        (.push (.inr (.inr hD.tm.k₀)) (fun v => hD.inputAlphabet.symm (optBit v)) <|
         .push (.inr (.inr hD.tm.k₀)) (fun _ => hD.inputAlphabet.symm true)
           (resetGoto (.inl .tmpToDecQ)))
        (resetGoto (.inr (.inr hD.tm.main)))
  | .failDrainQ =>
    .pop (.inl .qStk) setOpt <|
      .branch (fun v => (getOpt v).isSome)
        (resetGoto (.inl .failDrainQ))
        (resetGoto (.inl .failDrainXs))
  | .failDrainXs =>
    .pop (.inl .xsRev) setOpt <|
      .branch (fun v => (getOpt v).isSome)
        (resetGoto (.inl .failDrainXs))
        (resetGoto (.inl .failDrainInp))
  | .failDrainInp =>
    .pop (.inl .inp) setOpt <|
      .branch (fun v => (getOpt v).isSome)
        (resetGoto (.inl .failDrainInp))
        (.push (.inr (.inr hD.tm.k₁)) (fun _ => hD.outputAlphabet.symm false) <|
          .load (fun v => setReg v defaultReg) .halt)

private def prog : L e hT.tm hD.tm → St e hT.tm hD.tm
  | .inl ph => controlPh e hT hD ph
  | .inr (.inl l) => liftT e hT.tm hD.tm (hT.tm.m l)
  | .inr (.inr l) => liftD e hT.tm hD.tm (hD.tm.m l)

private def machine : FinTM2 :=
  letI := hT.tm.kDecidableEq
  letI := hD.tm.kDecidableEq
  letI := hT.tm.kFin
  letI := hD.tm.kFin
  letI := hT.tm.ΛFin
  letI := hD.tm.ΛFin
  letI := hT.tm.σFin
  letI := hD.tm.σFin
  { K := K e hT.tm hD.tm
    k₀ := .inl .inp
    k₁ := .inr (.inr hD.tm.k₁)
    Γ := G e hT.tm hD.tm
    Λ := L e hT.tm hD.tm
    main := .inl .parseXs
    σ := V hT.tm hD.tm
    initialState := (hT.tm.initialState, hD.tm.initialState, defaultReg)
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := prog e hT hD }

/- ## Section 4: Stack representation, update/step helpers, and submachine embeddings -/

private def mkStk (i xs q t : List Bool) (rm dn : Fin e → List Bool)
    (ST : StkT hT.tm) (SD : StkD hD.tm) : ∀ k : K e hT.tm hD.tm, List (G e hT.tm hD.tm k)
  | .inl .inp => i
  | .inl .xsRev => xs
  | .inl .qStk => q
  | .inl .tmp => t
  | .inl (.rem j) => rm j
  | .inl (.done j) => dn j
  | .inr (.inl k) => ST k
  | .inr (.inr k) => SD k

private def mkV (r : Reg) : V hT.tm hD.tm :=
  (hT.tm.initialState, hD.tm.initialState, r)

private def CC (ph : Ph e) (r : Reg) (i xs q t : List Bool) (rm dn : Fin e → List Bool)
    (ST : StkT hT.tm) (SD : StkD hD.tm) : (machine e hT hD).Cfg :=
  ⟨some (.inl ph), mkV hT hD r, mkStk e hT hD i xs q t rm dn ST SD⟩

private lemma step_CC (ph : Ph e) (r : Reg) (i xs q t : List Bool) (rm dn : Fin e → List Bool)
    (ST : StkT hT.tm) (SD : StkD hD.tm) :
    (machine e hT hD).step (CC e hT hD ph r i xs q t rm dn ST SD) =
      some (TM2.stepAux (controlPh e hT hD ph) (mkV hT hD r)
        (mkStk e hT hD i xs q t rm dn ST SD)) :=
  rfl

private lemma upd_inp (i xs q t i' : List Bool) (rm dn : Fin e → List Bool)
    (ST : StkT hT.tm) (SD : StkD hD.tm) :
    Function.update (mkStk e hT hD i xs q t rm dn ST SD) (.inl .inp) i' =
      mkStk e hT hD i' xs q t rm dn ST SD := by
  funext k; rcases k with (_ | _ | _ | _ | _ | _) | k | k <;> simp [Function.update, mkStk]

private lemma upd_xsRev (i xs q t xs' : List Bool) (rm dn : Fin e → List Bool)
    (ST : StkT hT.tm) (SD : StkD hD.tm) :
    Function.update (mkStk e hT hD i xs q t rm dn ST SD) (.inl .xsRev) xs' =
      mkStk e hT hD i xs' q t rm dn ST SD := by
  funext k; rcases k with (_ | _ | _ | _ | _ | _) | k | k <;> simp [Function.update, mkStk]

private lemma upd_qStk (i xs q t q' : List Bool) (rm dn : Fin e → List Bool)
    (ST : StkT hT.tm) (SD : StkD hD.tm) :
    Function.update (mkStk e hT hD i xs q t rm dn ST SD) (.inl .qStk) q' =
      mkStk e hT hD i xs q' t rm dn ST SD := by
  funext k; rcases k with (_ | _ | _ | _ | _ | _) | k | k <;> simp [Function.update, mkStk]

private lemma upd_tmp (i xs q t t' : List Bool) (rm dn : Fin e → List Bool)
    (ST : StkT hT.tm) (SD : StkD hD.tm) :
    Function.update (mkStk e hT hD i xs q t rm dn ST SD) (.inl .tmp) t' =
      mkStk e hT hD i xs q t' rm dn ST SD := by
  funext k; rcases k with (_ | _ | _ | _ | _ | _) | k | k <;> simp [Function.update, mkStk]

private lemma upd_rem (i xs q t : List Bool) (rm dn : Fin e → List Bool)
    (ST : StkT hT.tm) (SD : StkD hD.tm) (j : Fin e) (v : List Bool) :
    Function.update (mkStk e hT hD i xs q t rm dn ST SD) (.inl (.rem j)) v =
      mkStk e hT hD i xs q t (Function.update rm j v) dn ST SD := by
  funext k
  rcases k with (_ | _ | _ | _ | j' | _) | k | k
  · simp [Function.update, mkStk]
  · simp [Function.update, mkStk]
  · simp [Function.update, mkStk]
  · simp [Function.update, mkStk]
  · by_cases h : j' = j
    · subst h; simp [Function.update, mkStk]
    · simp [Function.update, mkStk, h]
  · simp [Function.update, mkStk]
  · simp [Function.update, mkStk]
  · simp [Function.update, mkStk]

private lemma upd_done (i xs q t : List Bool) (rm dn : Fin e → List Bool)
    (ST : StkT hT.tm) (SD : StkD hD.tm) (j : Fin e) (v : List Bool) :
    Function.update (mkStk e hT hD i xs q t rm dn ST SD) (.inl (.done j)) v =
      mkStk e hT hD i xs q t rm (Function.update dn j v) ST SD := by
  funext k
  rcases k with (_ | _ | _ | _ | _ | j') | k | k
  · simp [Function.update, mkStk]
  · simp [Function.update, mkStk]
  · simp [Function.update, mkStk]
  · simp [Function.update, mkStk]
  · simp [Function.update, mkStk]
  · by_cases h : j' = j
    · subst h; simp [Function.update, mkStk]
    · simp [Function.update, mkStk, h]
  · simp [Function.update, mkStk]
  · simp [Function.update, mkStk]

private lemma upd_T (i xs q t : List Bool) (rm dn : Fin e → List Bool)
    (ST : StkT hT.tm) (SD : StkD hD.tm) (k : hT.tm.K) (v : List (hT.tm.Γ k)) :
    Function.update (mkStk e hT hD i xs q t rm dn ST SD) (.inr (.inl k)) v =
      mkStk e hT hD i xs q t rm dn (Function.update ST k v) SD := by
  funext j
  rcases j with j | j | j
  · have hne : (Sum.inl j : K e hT.tm hD.tm) ≠ .inr (.inl k) := by intro h; cases h
    rw [Function.update_of_ne hne]; cases j <;> rfl
  · by_cases h : j = k
    · subst h
      change Function.update (mkStk e hT hD i xs q t rm dn ST SD) (.inr (.inl j)) v (.inr (.inl j)) =
        Function.update ST j v j
      rw [Function.update_self, Function.update_self]
    · have hne : (Sum.inr (.inl j) : K e hT.tm hD.tm) ≠ .inr (.inl k) :=
        fun he => h (Sum.inl.inj (Sum.inr.inj he))
      change Function.update (mkStk e hT hD i xs q t rm dn ST SD) (.inr (.inl k)) v (.inr (.inl j)) =
        Function.update ST k v j
      rw [Function.update_of_ne hne, Function.update_of_ne h]; rfl
  · have hne : (Sum.inr (.inr j) : K e hT.tm hD.tm) ≠ .inr (.inl k) := by intro h; cases h
    rw [Function.update_of_ne hne]; rfl

private lemma upd_D (i xs q t : List Bool) (rm dn : Fin e → List Bool)
    (ST : StkT hT.tm) (SD : StkD hD.tm) (k : hD.tm.K) (v : List (hD.tm.Γ k)) :
    Function.update (mkStk e hT hD i xs q t rm dn ST SD) (.inr (.inr k)) v =
      mkStk e hT hD i xs q t rm dn ST (Function.update SD k v) := by
  funext j
  rcases j with j | j | j
  · have hne : (Sum.inl j : K e hT.tm hD.tm) ≠ .inr (.inr k) := by intro h; cases h
    rw [Function.update_of_ne hne]; cases j <;> rfl
  · have hne : (Sum.inr (.inl j) : K e hT.tm hD.tm) ≠ .inr (.inr k) := by intro h; cases h
    rw [Function.update_of_ne hne]; rfl
  · by_cases h : j = k
    · subst h
      change Function.update (mkStk e hT hD i xs q t rm dn ST SD) (.inr (.inr j)) v (.inr (.inr j)) =
        Function.update SD j v j
      rw [Function.update_self, Function.update_self]
    · have hne : (Sum.inr (.inr j) : K e hT.tm hD.tm) ≠ .inr (.inr k) :=
        fun he => h (Sum.inr.inj (Sum.inr.inj he))
      change Function.update (mkStk e hT hD i xs q t rm dn ST SD) (.inr (.inr k)) v (.inr (.inr j)) =
        Function.update SD k v j
      rw [Function.update_of_ne hne, Function.update_of_ne h]; rfl

private lemma eval_popInp (fn : V hT.tm hD.tm → Option Bool → V hT.tm hD.tm)
    (st : St e hT.tm hD.tm) (v : V hT.tm hD.tm) (i xs q t : List Bool)
    (rm dn : Fin e → List Bool) (ST : StkT hT.tm) (SD : StkD hD.tm) :
    TM2.stepAux (.pop (.inl .inp) fn st) v (mkStk e hT hD i xs q t rm dn ST SD) =
      TM2.stepAux st (fn v i.head?) (mkStk e hT hD i.tail xs q t rm dn ST SD) := by
  change TM2.stepAux st (fn v i.head?)
    (Function.update (mkStk e hT hD i xs q t rm dn ST SD) (.inl .inp) i.tail) = _
  exact congrArg (TM2.stepAux st (fn v i.head?)) (upd_inp e hT hD i xs q t i.tail rm dn ST SD)

private lemma eval_popXsRev (fn : V hT.tm hD.tm → Option Bool → V hT.tm hD.tm)
    (st : St e hT.tm hD.tm) (v : V hT.tm hD.tm) (i xs q t : List Bool)
    (rm dn : Fin e → List Bool) (ST : StkT hT.tm) (SD : StkD hD.tm) :
    TM2.stepAux (.pop (.inl .xsRev) fn st) v (mkStk e hT hD i xs q t rm dn ST SD) =
      TM2.stepAux st (fn v xs.head?) (mkStk e hT hD i xs.tail q t rm dn ST SD) := by
  change TM2.stepAux st (fn v xs.head?)
    (Function.update (mkStk e hT hD i xs q t rm dn ST SD) (.inl .xsRev) xs.tail) = _
  exact congrArg (TM2.stepAux st (fn v xs.head?)) (upd_xsRev e hT hD i xs q t xs.tail rm dn ST SD)

private lemma eval_popQStk (fn : V hT.tm hD.tm → Option Bool → V hT.tm hD.tm)
    (st : St e hT.tm hD.tm) (v : V hT.tm hD.tm) (i xs q t : List Bool)
    (rm dn : Fin e → List Bool) (ST : StkT hT.tm) (SD : StkD hD.tm) :
    TM2.stepAux (.pop (.inl .qStk) fn st) v (mkStk e hT hD i xs q t rm dn ST SD) =
      TM2.stepAux st (fn v q.head?) (mkStk e hT hD i xs q.tail t rm dn ST SD) := by
  change TM2.stepAux st (fn v q.head?)
    (Function.update (mkStk e hT hD i xs q t rm dn ST SD) (.inl .qStk) q.tail) = _
  exact congrArg (TM2.stepAux st (fn v q.head?)) (upd_qStk e hT hD i xs q t q.tail rm dn ST SD)

private lemma eval_popTmp (fn : V hT.tm hD.tm → Option Bool → V hT.tm hD.tm)
    (st : St e hT.tm hD.tm) (v : V hT.tm hD.tm) (i xs q t : List Bool)
    (rm dn : Fin e → List Bool) (ST : StkT hT.tm) (SD : StkD hD.tm) :
    TM2.stepAux (.pop (.inl .tmp) fn st) v (mkStk e hT hD i xs q t rm dn ST SD) =
      TM2.stepAux st (fn v t.head?) (mkStk e hT hD i xs q t.tail rm dn ST SD) := by
  change TM2.stepAux st (fn v t.head?)
    (Function.update (mkStk e hT hD i xs q t rm dn ST SD) (.inl .tmp) t.tail) = _
  exact congrArg (TM2.stepAux st (fn v t.head?)) (upd_tmp e hT hD i xs q t t.tail rm dn ST SD)

private lemma eval_popRem (j : Fin e) (fn : V hT.tm hD.tm → Option Bool → V hT.tm hD.tm)
    (st : St e hT.tm hD.tm) (v : V hT.tm hD.tm) (i xs q t : List Bool)
    (rm dn : Fin e → List Bool) (ST : StkT hT.tm) (SD : StkD hD.tm) :
    TM2.stepAux (.pop (.inl (.rem j)) fn st) v (mkStk e hT hD i xs q t rm dn ST SD) =
      TM2.stepAux st (fn v (rm j).head?)
        (mkStk e hT hD i xs q t (Function.update rm j (rm j).tail) dn ST SD) := by
  change TM2.stepAux st (fn v (rm j).head?)
    (Function.update (mkStk e hT hD i xs q t rm dn ST SD) (.inl (.rem j)) (rm j).tail) = _
  exact congrArg (TM2.stepAux st (fn v (rm j).head?))
    (upd_rem e hT hD i xs q t rm dn ST SD j (rm j).tail)

private lemma eval_popDone (j : Fin e) (fn : V hT.tm hD.tm → Option Bool → V hT.tm hD.tm)
    (st : St e hT.tm hD.tm) (v : V hT.tm hD.tm) (i xs q t : List Bool)
    (rm dn : Fin e → List Bool) (ST : StkT hT.tm) (SD : StkD hD.tm) :
    TM2.stepAux (.pop (.inl (.done j)) fn st) v (mkStk e hT hD i xs q t rm dn ST SD) =
      TM2.stepAux st (fn v (dn j).head?)
        (mkStk e hT hD i xs q t rm (Function.update dn j (dn j).tail) ST SD) := by
  change TM2.stepAux st (fn v (dn j).head?)
    (Function.update (mkStk e hT hD i xs q t rm dn ST SD) (.inl (.done j)) (dn j).tail) = _
  exact congrArg (TM2.stepAux st (fn v (dn j).head?))
    (upd_done e hT hD i xs q t rm dn ST SD j (dn j).tail)

private lemma eval_popT (k : hT.tm.K) (fn : V hT.tm hD.tm → Option (hT.tm.Γ k) → V hT.tm hD.tm)
    (st : St e hT.tm hD.tm) (v : V hT.tm hD.tm) (i xs q t : List Bool)
    (rm dn : Fin e → List Bool) (ST : StkT hT.tm) (SD : StkD hD.tm) :
    TM2.stepAux (.pop (.inr (.inl k)) fn st) v (mkStk e hT hD i xs q t rm dn ST SD) =
      TM2.stepAux st (fn v (ST k).head?)
        (mkStk e hT hD i xs q t rm dn (Function.update ST k (ST k).tail) SD) := by
  change TM2.stepAux st (fn v (ST k).head?)
    (Function.update (mkStk e hT hD i xs q t rm dn ST SD) (.inr (.inl k)) (ST k).tail) = _
  exact congrArg (TM2.stepAux st (fn v (ST k).head?))
    (upd_T e hT hD i xs q t rm dn ST SD k (ST k).tail)

private lemma eval_pushXsRev (fn : V hT.tm hD.tm → Bool)
    (st : St e hT.tm hD.tm) (v : V hT.tm hD.tm) (i xs q t : List Bool)
    (rm dn : Fin e → List Bool) (ST : StkT hT.tm) (SD : StkD hD.tm) :
    TM2.stepAux (.push (.inl .xsRev) fn st) v (mkStk e hT hD i xs q t rm dn ST SD) =
      TM2.stepAux st v (mkStk e hT hD i (fn v :: xs) q t rm dn ST SD) := by
  change TM2.stepAux st v
    (Function.update (mkStk e hT hD i xs q t rm dn ST SD) (.inl .xsRev) (fn v :: xs)) = _
  exact congrArg (TM2.stepAux st v) (upd_xsRev e hT hD i xs q t (fn v :: xs) rm dn ST SD)

private lemma eval_pushQStk (fn : V hT.tm hD.tm → Bool)
    (st : St e hT.tm hD.tm) (v : V hT.tm hD.tm) (i xs q t : List Bool)
    (rm dn : Fin e → List Bool) (ST : StkT hT.tm) (SD : StkD hD.tm) :
    TM2.stepAux (.push (.inl .qStk) fn st) v (mkStk e hT hD i xs q t rm dn ST SD) =
      TM2.stepAux st v (mkStk e hT hD i xs (fn v :: q) t rm dn ST SD) := by
  change TM2.stepAux st v
    (Function.update (mkStk e hT hD i xs q t rm dn ST SD) (.inl .qStk) (fn v :: q)) = _
  exact congrArg (TM2.stepAux st v) (upd_qStk e hT hD i xs q t (fn v :: q) rm dn ST SD)

private lemma eval_pushTmp (fn : V hT.tm hD.tm → Bool)
    (st : St e hT.tm hD.tm) (v : V hT.tm hD.tm) (i xs q t : List Bool)
    (rm dn : Fin e → List Bool) (ST : StkT hT.tm) (SD : StkD hD.tm) :
    TM2.stepAux (.push (.inl .tmp) fn st) v (mkStk e hT hD i xs q t rm dn ST SD) =
      TM2.stepAux st v (mkStk e hT hD i xs q (fn v :: t) rm dn ST SD) := by
  change TM2.stepAux st v
    (Function.update (mkStk e hT hD i xs q t rm dn ST SD) (.inl .tmp) (fn v :: t)) = _
  exact congrArg (TM2.stepAux st v) (upd_tmp e hT hD i xs q t (fn v :: t) rm dn ST SD)

private lemma eval_pushRem (j : Fin e) (fn : V hT.tm hD.tm → Bool)
    (st : St e hT.tm hD.tm) (v : V hT.tm hD.tm) (i xs q t : List Bool)
    (rm dn : Fin e → List Bool) (ST : StkT hT.tm) (SD : StkD hD.tm) :
    TM2.stepAux (.push (.inl (.rem j)) fn st) v (mkStk e hT hD i xs q t rm dn ST SD) =
      TM2.stepAux st v (mkStk e hT hD i xs q t (Function.update rm j (fn v :: rm j)) dn ST SD) := by
  change TM2.stepAux st v
    (Function.update (mkStk e hT hD i xs q t rm dn ST SD) (.inl (.rem j)) (fn v :: rm j)) = _
  exact congrArg (TM2.stepAux st v)
    (upd_rem e hT hD i xs q t rm dn ST SD j (fn v :: rm j))

private lemma eval_pushDone (j : Fin e) (fn : V hT.tm hD.tm → Bool)
    (st : St e hT.tm hD.tm) (v : V hT.tm hD.tm) (i xs q t : List Bool)
    (rm dn : Fin e → List Bool) (ST : StkT hT.tm) (SD : StkD hD.tm) :
    TM2.stepAux (.push (.inl (.done j)) fn st) v (mkStk e hT hD i xs q t rm dn ST SD) =
      TM2.stepAux st v (mkStk e hT hD i xs q t rm (Function.update dn j (fn v :: dn j)) ST SD) := by
  change TM2.stepAux st v
    (Function.update (mkStk e hT hD i xs q t rm dn ST SD) (.inl (.done j)) (fn v :: dn j)) = _
  exact congrArg (TM2.stepAux st v)
    (upd_done e hT hD i xs q t rm dn ST SD j (fn v :: dn j))

private lemma eval_pushT (k : hT.tm.K) (fn : V hT.tm hD.tm → hT.tm.Γ k)
    (st : St e hT.tm hD.tm) (v : V hT.tm hD.tm) (i xs q t : List Bool)
    (rm dn : Fin e → List Bool) (ST : StkT hT.tm) (SD : StkD hD.tm) :
    TM2.stepAux (.push (.inr (.inl k)) fn st) v (mkStk e hT hD i xs q t rm dn ST SD) =
      TM2.stepAux st v (mkStk e hT hD i xs q t rm dn (Function.update ST k (fn v :: ST k)) SD) := by
  change TM2.stepAux st v
    (Function.update (mkStk e hT hD i xs q t rm dn ST SD) (.inr (.inl k)) (fn v :: ST k)) = _
  exact congrArg (TM2.stepAux st v)
    (upd_T e hT hD i xs q t rm dn ST SD k (fn v :: ST k))

private lemma eval_pushD (k : hD.tm.K) (fn : V hT.tm hD.tm → hD.tm.Γ k)
    (st : St e hT.tm hD.tm) (v : V hT.tm hD.tm) (i xs q t : List Bool)
    (rm dn : Fin e → List Bool) (ST : StkT hT.tm) (SD : StkD hD.tm) :
    TM2.stepAux (.push (.inr (.inr k)) fn st) v (mkStk e hT hD i xs q t rm dn ST SD) =
      TM2.stepAux st v (mkStk e hT hD i xs q t rm dn ST (Function.update SD k (fn v :: SD k))) := by
  change TM2.stepAux st v
    (Function.update (mkStk e hT hD i xs q t rm dn ST SD) (.inr (.inr k)) (fn v :: SD k)) = _
  exact congrArg (TM2.stepAux st v)
    (upd_D e hT hD i xs q t rm dn ST SD k (fn v :: SD k))

private lemma eval_load (fn : V hT.tm hD.tm → V hT.tm hD.tm) (st : St e hT.tm hD.tm)
    (v : V hT.tm hD.tm) (i xs q t : List Bool) (rm dn : Fin e → List Bool)
    (ST : StkT hT.tm) (SD : StkD hD.tm) :
    TM2.stepAux (.load fn st) v (mkStk e hT hD i xs q t rm dn ST SD) =
      TM2.stepAux st (fn v) (mkStk e hT hD i xs q t rm dn ST SD) :=
  rfl

private lemma eval_branch (fn : V hT.tm hD.tm → Bool) (q₁ q₂ : St e hT.tm hD.tm)
    (v : V hT.tm hD.tm) (i xs q t : List Bool) (rm dn : Fin e → List Bool)
    (ST : StkT hT.tm) (SD : StkD hD.tm) :
    TM2.stepAux (.branch fn q₁ q₂) v (mkStk e hT hD i xs q t rm dn ST SD) =
      cond (fn v) (TM2.stepAux q₁ v (mkStk e hT hD i xs q t rm dn ST SD))
        (TM2.stepAux q₂ v (mkStk e hT hD i xs q t rm dn ST SD)) :=
  rfl

private lemma eval_goto (fn : V hT.tm hD.tm → L e hT.tm hD.tm) (v : V hT.tm hD.tm)
    (i xs q t : List Bool) (rm dn : Fin e → List Bool) (ST : StkT hT.tm) (SD : StkD hD.tm) :
    TM2.stepAux (.goto fn) v (mkStk e hT hD i xs q t rm dn ST SD) =
      ⟨some (fn v), v, mkStk e hT hD i xs q t rm dn ST SD⟩ :=
  rfl

private lemma eval_halt (v : V hT.tm hD.tm) (i xs q t : List Bool)
    (rm dn : Fin e → List Bool) (ST : StkT hT.tm) (SD : StkD hD.tm) :
    TM2.stepAux (.halt : St e hT.tm hD.tm) v (mkStk e hT hD i xs q t rm dn ST SD) =
      ⟨none, v, mkStk e hT hD i xs q t rm dn ST SD⟩ :=
  rfl

private def embT (i xs q t : List Bool) (rm dn : Fin e → List Bool) (SD : StkD hD.tm)
    (c : hT.tm.Cfg) : (machine e hT hD).Cfg :=
  ⟨match c.l with | some l => some (.inr (.inl l)) | none => some (.inl .checkTest),
   (c.var, hD.tm.initialState, defaultReg),
   mkStk e hT hD i xs q t rm dn c.stk SD⟩

private def embD (c : hD.tm.Cfg) : (machine e hT hD).Cfg :=
  ⟨c.l.map (fun l => .inr (.inr l)),
   (hT.tm.initialState, c.var, defaultReg),
   mkStk e hT hD [] [] [] [] (fun _ => []) (fun _ => []) (nilS hT.tm) c.stk⟩

private lemma liftT_correct (i xs q t : List Bool) (rm dn : Fin e → List Bool) (SD : StkD hD.tm)
    (st : TM2.Stmt hT.tm.Γ hT.tm.Λ hT.tm.σ) (v : hT.tm.σ) (ST : StkT hT.tm) :
    TM2.stepAux (liftT e hT.tm hD.tm st) (v, hD.tm.initialState, defaultReg)
      (mkStk e hT hD i xs q t rm dn ST SD) =
      embT e hT hD i xs q t rm dn SD (TM2.stepAux st v ST) := by
  induction st generalizing v ST with
  | push k fn st ih =>
    simp only [liftT, TM2.stepAux]
    rw [← ih v (Function.update ST k (fn v :: ST k))]
    exact congrArg (TM2.stepAux (liftT e hT.tm hD.tm st) (v, hD.tm.initialState, defaultReg))
      (upd_T e hT hD i xs q t rm dn ST SD k (fn v :: ST k))
  | peek k fn st ih => exact ih _ _
  | pop k fn st ih =>
    simp only [liftT, TM2.stepAux]
    rw [← ih (fn v (ST k).head?) (Function.update ST k (ST k).tail)]
    exact congrArg
      (TM2.stepAux (liftT e hT.tm hD.tm st) (fn v (ST k).head?, hD.tm.initialState, defaultReg))
      (upd_T e hT hD i xs q t rm dn ST SD k (ST k).tail)
  | load fn st ih => exact ih _ _
  | branch fn q₁ q₂ ih₁ ih₂ =>
    simp only [liftT, TM2.stepAux]
    cases fn v
    · simp only [cond_false]; exact ih₂ _ _
    · simp only [cond_true]; exact ih₁ _ _
  | goto fn => rfl
  | halt => rfl

private lemma liftD_correct (st : TM2.Stmt hD.tm.Γ hD.tm.Λ hD.tm.σ) (v : hD.tm.σ)
    (SD : StkD hD.tm) :
    TM2.stepAux (liftD e hT.tm hD.tm st) (hT.tm.initialState, v, defaultReg)
      (mkStk e hT hD [] [] [] [] (fun _ => []) (fun _ => []) (nilS hT.tm) SD) =
      embD e hT hD (TM2.stepAux st v SD) := by
  induction st generalizing v SD with
  | push k fn st ih =>
    simp only [liftD, TM2.stepAux]
    rw [← ih v (Function.update SD k (fn v :: SD k))]
    exact congrArg (TM2.stepAux (liftD e hT.tm hD.tm st) (hT.tm.initialState, v, defaultReg))
      (upd_D e hT hD [] [] [] [] (fun _ => []) (fun _ => []) (nilS hT.tm) SD k (fn v :: SD k))
  | peek k fn st ih => exact ih _ _
  | pop k fn st ih =>
    simp only [liftD, TM2.stepAux]
    rw [← ih (fn v (SD k).head?) (Function.update SD k (SD k).tail)]
    exact congrArg
      (TM2.stepAux (liftD e hT.tm hD.tm st) (hT.tm.initialState, fn v (SD k).head?, defaultReg))
      (upd_D e hT hD [] [] [] [] (fun _ => []) (fun _ => []) (nilS hT.tm) SD k (SD k).tail)
  | load fn st ih => exact ih _ _
  | branch fn q₁ q₂ ih₁ ih₂ =>
    simp only [liftD, TM2.stepAux]
    cases fn v
    · simp only [cond_false]; exact ih₂ _ _
    · simp only [cond_true]; exact ih₁ _ _
  | goto fn => rfl
  | halt => rfl

private lemma simT_steps (i xs q t : List Bool) (rm dn : Fin e → List Bool) (SD : StkD hD.tm)
    (n : ℕ) (c d : hT.tm.Cfg) (h : (flip bind hT.tm.step)^[n] (some c) = some d) :
    (flip bind (machine e hT hD).step)^[n] (some (embT e hT hD i xs q t rm dn SD c)) =
      some (embT e hT hD i xs q t rm dn SD d) := by
  induction n generalizing d with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h
    subst h; rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at h ⊢
    cases hm : (flip bind hT.tm.step)^[n] (some c) with
    | none => rw [hm] at h; cases h
    | some cm =>
      rw [hm] at h
      rw [ih cm hm]
      rcases cm with ⟨l, v, ST⟩
      cases l with
      | none => cases h
      | some lbl =>
        change some (TM2.stepAux (hT.tm.m lbl) v ST) = some d at h
        injection h with h; subst h
        exact congrArg some (liftT_correct e hT hD i xs q t rm dn SD (hT.tm.m lbl) v ST)

private lemma simD_steps (n : ℕ) (c d : hD.tm.Cfg)
    (h : (flip bind hD.tm.step)^[n] (some c) = some d) :
    (flip bind (machine e hT hD).step)^[n] (some (embD e hT hD c)) =
      some (embD e hT hD d) := by
  induction n generalizing d with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h
    subst h; rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at h ⊢
    cases hm : (flip bind hD.tm.step)^[n] (some c) with
    | none => rw [hm] at h; cases h
    | some cm =>
      rw [hm] at h
      rw [ih cm hm]
      rcases cm with ⟨l, v, SD⟩
      cases l with
      | none => cases h
      | some lbl =>
        change some (TM2.stepAux (hD.tm.m lbl) v SD) = some d at h
        injection h with h; subst h
        exact congrArg some (liftD_correct e hT hD (hD.tm.m lbl) v SD)

private lemma simT_run (i xs q t : List Bool) (rm dn : Fin e → List Bool) (SD : StkD hD.tm)
    {s : List (hT.tm.Γ hT.tm.k₀)} {out : List (hT.tm.Γ hT.tm.k₁)} {bound : ℕ}
    (h : TM2OutputsInTime hT.tm s (some out) bound) :
    RIn (machine e hT hD).step
      (embT e hT hD i xs q t rm dn SD (initList hT.tm s))
      (some (embT e hT hD i xs q t rm dn SD (haltList hT.tm out))) bound := by
  obtain ⟨⟨steps, hsteps⟩, hle⟩ := h
  exact ⟨steps, hle, simT_steps e hT hD i xs q t rm dn SD steps _ _ hsteps⟩

private lemma haltList_embD (out : List (hD.tm.Γ hD.tm.k₁)) :
    embD e hT hD (haltList hD.tm out) = haltList (machine e hT hD) out := by
  simp only [embD, haltList]
  congr 1
  funext k
  rcases k with k | k | k
  · split
    · rename_i h; cases h
    · cases k <;> rfl
  · split
    · rename_i h; cases h
    · rfl
  · by_cases hk : k = hD.tm.k₁
    · subst hk
      simp only [mkStk]
      split
      · split
        · rfl
        · rename_i hne; exact absurd rfl hne
      · rename_i hne; exact absurd trivial hne
    · simp only [mkStk]
      split
      · rename_i h; exact absurd h hk
      · split
        · rename_i h; exact absurd (Sum.inr.inj (Sum.inr.inj h)) hk
        · rfl

private lemma simD_run {s : List (hD.tm.Γ hD.tm.k₀)} {out : List (hD.tm.Γ hD.tm.k₁)} {bound : ℕ}
    (h : TM2OutputsInTime hD.tm s (some out) bound) :
    RIn (machine e hT hD).step
      (embD e hT hD (initList hD.tm s))
      (some (haltList (machine e hT hD) out)) bound := by
  obtain ⟨⟨steps, hsteps⟩, hle⟩ := h
  refine ⟨steps, hle, ?_⟩
  rw [simD_steps e hT hD steps _ _ hsteps, haltList_embD]

private lemma initList_machine (l : List Bool) :
    initList (machine e hT hD) l =
      CC e hT hD .parseXs defaultReg l [] [] [] (fun _ => []) (fun _ => [])
        (nilS hT.tm) (nilS hD.tm) := by
  simp only [initList, CC, mkV]
  congr 1
  funext k
  rcases k with (_ | _ | _ | _ | _ | _) | k | k
  · split
    · rfl
    · rename_i h; exact absurd rfl h
  · split
    · rename_i h; cases h
    · rfl
  · split
    · rename_i h; cases h
    · rfl
  · split
    · rename_i h; cases h
    · rfl
  · split
    · rename_i h; cases h
    · rfl
  · split
    · rename_i h; cases h
    · rfl
  · split
    · rename_i h; cases h
    · rfl
  · split
    · rename_i h; cases h
    · rfl

/- ## Section 5: Phase execution lemmas -/

private lemma pushAllRem_stepAux (k : ℕ) (hk : k ≤ e) (st : St e hT.tm hD.tm)
    (v : V hT.tm hD.tm) (i xs q t : List Bool) (rm dn : Fin e → List Bool)
    (ST : StkT hT.tm) (SD : StkD hD.tm) :
    TM2.stepAux (pushAllRem e hT.tm hD.tm k hk st) v (mkStk e hT hD i xs q t rm dn ST SD) =
      TM2.stepAux st v
        (mkStk e hT hD i xs q t (fun j => if j.val < k then true :: rm j else rm j) dn ST SD) := by
  induction k generalizing rm with
  | zero =>
    simp only [pushAllRem, Nat.not_lt_zero, ↓reduceIte]
  | succ k ih =>
    simp only [pushAllRem, eval_pushRem]
    rw [ih (Nat.le_of_succ_le hk)]
    congr 2
    funext j
    by_cases hlt : j.val < k
    · have hne : j ≠ ⟨k, hk⟩ := fun he => by
        have hval : j.val = k := congrArg Fin.val he
        omega
      have hlt' : j.val < k + 1 := by omega
      simp [hlt, hlt', Function.update_of_ne hne]
    · by_cases heq : j.val = k
      · have hjeq : j = ⟨k, hk⟩ := Fin.ext heq
        subst hjeq
        simp
      · have hne : j ≠ ⟨k, hk⟩ := fun he => heq (congrArg Fin.val he)
        have hlt' : ¬ j.val < k + 1 := by omega
        simp [hlt, hlt', Function.update_of_ne hne]

private lemma pushAllRem_full (st : St e hT.tm hD.tm)
    (v : V hT.tm hD.tm) (i xs q t : List Bool) (rm dn : Fin e → List Bool)
    (ST : StkT hT.tm) (SD : StkD hD.tm) :
    TM2.stepAux (pushAllRem e hT.tm hD.tm e le_rfl st) v (mkStk e hT hD i xs q t rm dn ST SD) =
      TM2.stepAux st v (mkStk e hT hD i xs q t (fun j => true :: rm j) dn ST SD) := by
  rw [pushAllRem_stepAux]
  congr 2
  funext j
  simp [j.isLt]

private lemma parseXs_run (flag : Bool) (s rest xsRev : List Bool) (rm : Fin e → List Bool) :
    RIn (machine e hT hD).step
      (CC e hT hD .parseXs (none, flag) (delimit (bitEncode s) ++ rest) xsRev [] []
        rm (fun _ => []) (nilS hT.tm) (nilS hD.tm))
      (some (CC e hT hD
        (if 0 < e then (if (flag || decide (0 < s.length)) then .qToTmp else .failDrainQ) else .qToTmp)
        defaultReg rest ((delimit (bitEncode s)).reverse ++ xsRev) [] []
        (fun j => List.replicate (if flag then s.length else s.length - 1) true ++ rm j)
        (fun _ => []) (nilS hT.tm) (nilS hD.tm)))
      (s.length + 1) := by
  induction s generalizing flag xsRev rm with
  | nil =>
    rw [delimit_bitEncode_nil]
    have hstep : RIn (machine e hT hD).step
        (CC e hT hD .parseXs (none, flag) (false :: rest) xsRev [] []
          rm (fun _ => []) (nilS hT.tm) (nilS hD.tm))
        (some (CC e hT hD
          (if 0 < e then (if flag then .qToTmp else .failDrainQ) else .qToTmp)
          defaultReg rest (false :: xsRev) [] [] rm (fun _ => []) (nilS hT.tm) (nilS hD.tm))) 1 := by
      refine RIn.single ?_
      rw [step_CC]
      have hneq : ((some false : Option Bool) == some true) = false := rfl
      by_cases he : 0 < e <;> cases flag <;>
        (simp only [controlPh, he, ↓reduceIte, Bool.false_eq_true, resetGoto, eval_popInp,
          eval_pushXsRev, eval_branch, eval_load, eval_goto, setOpt, setReg, getOpt, getFlag,
          mkV, CC, defaultReg, List.head?, List.tail, cond_true, cond_false, hneq]; rfl)
    have hnil_rev : (delimit (bitEncode ([] : List Bool))).reverse ++ xsRev = false :: xsRev := rfl
    have hnil_rm : (fun j : Fin e =>
        List.replicate (if flag then ([] : List Bool).length else ([] : List Bool).length - 1) true ++
          rm j) = rm := by
      funext j; cases flag <;> rfl
    rw [hnil_rev, hnil_rm]
    simpa [List.length_nil] using hstep
  | cons b s ih =>
    rw [delimit_bitEncode_cons]
    cases flag with
    | false =>
      have h1 : RIn (machine e hT hD).step
          (CC e hT hD .parseXs (none, false)
            (true :: true :: true :: b :: true :: false :: (delimit (bitEncode s) ++ rest))
            xsRev [] [] rm (fun _ => []) (nilS hT.tm) (nilS hD.tm))
          (some (CC e hT hD .parseXs (none, true)
            (delimit (bitEncode s) ++ rest)
            (false :: true :: b :: true :: true :: true :: xsRev) [] []
            rm (fun _ => []) (nilS hT.tm) (nilS hD.tm))) 1 := by
        refine RIn.single ?_
        rw [step_CC]
        simp only [controlPh, eval_popInp, eval_pushXsRev, eval_branch, eval_load, eval_goto,
          setOpt, setReg, getOpt, getFlag, optBit, mkV, CC,
          List.head?, List.tail, Option.getD, cond_true, cond_false, beq_self_eq_true]
        rfl
      have h2 := ih true (false :: true :: b :: true :: true :: true :: xsRev) rm
      have hrev : (delimit (bitEncode s)).reverse ++ (false :: true :: b :: true :: true :: true :: xsRev) =
          (delimit (bitEncode (b :: s))).reverse ++ xsRev := by
        change (delimit (bitEncode s)).reverse ++
            ([true, true, true, b, true, false].reverse ++ xsRev) =
          ([true, true, true, b, true, false] ++ delimit (bitEncode s)).reverse ++ xsRev
        rw [List.reverse_append, List.append_assoc]
      rw [hrev] at h2
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h1.trans h2
    | true =>
      have h1 : RIn (machine e hT hD).step
          (CC e hT hD .parseXs (none, true)
            (true :: true :: true :: b :: true :: false :: (delimit (bitEncode s) ++ rest))
            xsRev [] [] rm (fun _ => []) (nilS hT.tm) (nilS hD.tm))
          (some (CC e hT hD .parseXs (none, true)
            (delimit (bitEncode s) ++ rest)
            (false :: true :: b :: true :: true :: true :: xsRev) [] []
            (fun j => true :: rm j) (fun _ => []) (nilS hT.tm) (nilS hD.tm))) 1 := by
        refine RIn.single ?_
        rw [step_CC]
        simp only [controlPh, eval_popInp, eval_pushXsRev, eval_branch, eval_load, eval_goto,
          pushAllRem_full, setOpt, setReg, getOpt, getFlag, optBit, mkV, CC,
          List.head?, List.tail, Option.getD, cond_true, beq_self_eq_true]
        rfl
      have h2 := ih true (false :: true :: b :: true :: true :: true :: xsRev) (fun j => true :: rm j)
      simp only [↓reduceIte] at h2
      have hrev : (delimit (bitEncode s)).reverse ++ (false :: true :: b :: true :: true :: true :: xsRev) =
          (delimit (bitEncode (b :: s))).reverse ++ xsRev := by
        change (delimit (bitEncode s)).reverse ++
            ([true, true, true, b, true, false].reverse ++ xsRev) =
          ([true, true, true, b, true, false] ++ delimit (bitEncode s)).reverse ++ xsRev
        rw [List.reverse_append, List.append_assoc]
      have hrm : (fun j => List.replicate s.length true ++ (true :: rm j)) =
          (fun j => List.replicate (b :: s).length true ++ rm j) := by
        funext j
        rw [List.length_cons, List.replicate_succ', List.append_assoc]
        rfl
      rw [hrev, hrm] at h2
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h1.trans h2

private lemma qToTmp_run (i xs q t : List Bool) (rm dn : Fin e → List Bool) :
    RIn (machine e hT hD).step
      (CC e hT hD .qToTmp defaultReg i xs q t rm dn (nilS hT.tm) (nilS hD.tm))
      (some (CC e hT hD .tmpToQTest defaultReg i xs [] (q.reverse ++ t) rm dn
        (nilS hT.tm) (nilS hD.tm))) (q.length + 1) := by
  induction q generalizing t with
  | nil =>
    refine RIn.single ?_
    rw [step_CC]
    simp only [controlPh, resetGoto, eval_popQStk, eval_branch, eval_load, eval_goto,
      setOpt, setReg, getOpt, mkV, CC, defaultReg, List.head?, List.tail, Option.isSome, cond_false,
      List.reverse_nil, List.nil_append]
    rfl
  | cons b q ih =>
    have h1 : RIn (machine e hT hD).step
        (CC e hT hD .qToTmp defaultReg i xs (b :: q) t rm dn (nilS hT.tm) (nilS hD.tm))
        (some (CC e hT hD .qToTmp defaultReg i xs q (b :: t) rm dn (nilS hT.tm) (nilS hD.tm))) 1 := by
      refine RIn.single ?_
      rw [step_CC]
      simp only [controlPh, resetGoto, eval_popQStk, eval_pushTmp, eval_branch, eval_load, eval_goto,
        setOpt, setReg, getOpt, optBit, mkV, CC, defaultReg,
        List.head?, List.tail, Option.isSome, Option.getD, cond_true]
      rfl
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using h1.trans (ih (b :: t))

private lemma tmpToQTest_run (i xs q t : List Bool) (rm dn : Fin e → List Bool)
    (acc : List (hT.tm.Γ hT.tm.k₀)) :
    RIn (machine e hT hD).step
      (CC e hT hD .tmpToQTest defaultReg i xs q t rm dn (oneS hT.tm hT.tm.k₀ acc) (nilS hD.tm))
      (some (CC e hT hD .xsToTmpTest defaultReg i xs (t.reverse ++ q) [] rm dn
        (oneS hT.tm hT.tm.k₀ (t.reverse.map hT.inputAlphabet.symm ++ acc)) (nilS hD.tm)))
      (t.length + 1) := by
  induction t generalizing q acc with
  | nil =>
    refine RIn.single ?_
    rw [step_CC]
    simp only [controlPh, resetGoto, eval_popTmp, eval_branch, eval_load, eval_goto,
      setOpt, setReg, getOpt, mkV, CC, defaultReg, List.head?, List.tail, Option.isSome, cond_false,
      List.reverse_nil, List.map_nil, List.nil_append]
    rfl
  | cons b t ih =>
    have h1 : RIn (machine e hT hD).step
        (CC e hT hD .tmpToQTest defaultReg i xs q (b :: t) rm dn
          (oneS hT.tm hT.tm.k₀ acc) (nilS hD.tm))
        (some (CC e hT hD .tmpToQTest defaultReg i xs (b :: q) t rm dn
          (oneS hT.tm hT.tm.k₀ (hT.inputAlphabet.symm b :: acc)) (nilS hD.tm))) 1 := by
      refine RIn.single ?_
      rw [step_CC]
      simp only [controlPh, resetGoto, eval_popTmp, eval_pushQStk, eval_pushT, eval_branch,
        eval_load, eval_goto, setOpt, setReg, getOpt, optBit, mkV, CC, defaultReg,
        oneS_at, update_oneS, List.head?, List.tail, Option.isSome, Option.getD, cond_true]
      rfl
    simpa [List.reverse_cons, List.map_append, List.append_assoc, Nat.add_comm] using
      h1.trans (ih (b :: q) (hT.inputAlphabet.symm b :: acc))

private lemma xsToTmpTest_run (i xs q t : List Bool) (rm dn : Fin e → List Bool)
    (acc : List (hT.tm.Γ hT.tm.k₀)) :
    RIn (machine e hT hD).step
      (CC e hT hD .xsToTmpTest defaultReg i xs q t rm dn (oneS hT.tm hT.tm.k₀ acc) (nilS hD.tm))
      (some (CC e hT hD .tmpToXs defaultReg i [] q (xs.reverse ++ t) rm dn
        (oneS hT.tm hT.tm.k₀ (xs.reverse.map hT.inputAlphabet.symm ++ acc)) (nilS hD.tm)))
      (xs.length + 1) := by
  induction xs generalizing t acc with
  | nil =>
    refine RIn.single ?_
    rw [step_CC]
    simp only [controlPh, resetGoto, eval_popXsRev, eval_branch, eval_load, eval_goto,
      setOpt, setReg, getOpt, mkV, CC, defaultReg, List.head?, List.tail, Option.isSome, cond_false,
      List.reverse_nil, List.map_nil, List.nil_append]
    rfl
  | cons b xs ih =>
    have h1 : RIn (machine e hT hD).step
        (CC e hT hD .xsToTmpTest defaultReg i (b :: xs) q t rm dn
          (oneS hT.tm hT.tm.k₀ acc) (nilS hD.tm))
        (some (CC e hT hD .xsToTmpTest defaultReg i xs q (b :: t) rm dn
          (oneS hT.tm hT.tm.k₀ (hT.inputAlphabet.symm b :: acc)) (nilS hD.tm))) 1 := by
      refine RIn.single ?_
      rw [step_CC]
      simp only [controlPh, resetGoto, eval_popXsRev, eval_pushTmp, eval_pushT, eval_branch,
        eval_load, eval_goto, setOpt, setReg, getOpt, optBit, mkV, CC, defaultReg,
        oneS_at, update_oneS, List.head?, List.tail, Option.isSome, Option.getD, cond_true]
      rfl
    simpa [List.reverse_cons, List.map_append, List.append_assoc, Nat.add_comm] using
      h1.trans (ih (b :: t) (hT.inputAlphabet.symm b :: acc))

private lemma tmpToXs_run (i xs q t : List Bool) (rm dn : Fin e → List Bool)
    (ST : StkT hT.tm) :
    RIn (machine e hT hD).step
      (CC e hT hD .tmpToXs defaultReg i xs q t rm dn ST (nilS hD.tm))
      (some ⟨some (.inr (.inl hT.tm.main)), mkV hT hD defaultReg,
        mkStk e hT hD i (t.reverse ++ xs) q [] rm dn ST (nilS hD.tm)⟩) (t.length + 1) := by
  induction t generalizing xs with
  | nil =>
    refine RIn.single ?_
    rw [step_CC]
    simp only [controlPh, resetGoto, eval_popTmp, eval_branch, eval_load, eval_goto,
      setOpt, setReg, getOpt, mkV, defaultReg, List.head?, List.tail, Option.isSome, cond_false,
      List.reverse_nil, List.nil_append]
    rfl
  | cons b t ih =>
    have h1 : RIn (machine e hT hD).step
        (CC e hT hD .tmpToXs defaultReg i xs q (b :: t) rm dn ST (nilS hD.tm))
        (some (CC e hT hD .tmpToXs defaultReg i (b :: xs) q t rm dn ST (nilS hD.tm))) 1 := by
      refine RIn.single ?_
      rw [step_CC]
      simp only [controlPh, resetGoto, eval_popTmp, eval_pushXsRev, eval_branch, eval_load,
        eval_goto, setOpt, setReg, getOpt, optBit, mkV, CC, defaultReg,
        List.head?, List.tail, Option.isSome, Option.getD, cond_true]
      rfl
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using h1.trans (ih (b :: xs))

private lemma loadTest_run (i l q : List Bool) (rm dn : Fin e → List Bool) :
    RIn (machine e hT hD).step
      (CC e hT hD .qToTmp defaultReg i l.reverse q [] rm dn (nilS hT.tm) (nilS hD.tm))
      (some (embT e hT hD i l.reverse q [] rm dn (nilS hD.tm)
        (initList hT.tm ((l ++ q).map hT.inputAlphabet.symm))))
      (2 * q.length + 2 * l.length + 4) := by
  have h1 := qToTmp_run e hT hD i l.reverse q [] rm dn
  have h2 := tmpToQTest_run e hT hD i l.reverse [] q.reverse rm dn []
  have h3 := xsToTmpTest_run e hT hD i l.reverse q [] rm dn (q.map hT.inputAlphabet.symm)
  have h4 := tmpToXs_run e hT hD i [] q l rm dn
    (oneS hT.tm hT.tm.k₀ ((l ++ q).map hT.inputAlphabet.symm))
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse, oneS_nil] at h1 h2 h3 h4
  rw [← List.map_append] at h3
  have h5 := ((h1.trans h2).trans h3).trans h4
  have hemb : (⟨some (.inr (.inl hT.tm.main)), mkV hT hD defaultReg,
      mkStk e hT hD i l.reverse q [] rm dn
        (oneS hT.tm hT.tm.k₀ ((l ++ q).map hT.inputAlphabet.symm)) (nilS hD.tm)⟩ :
      (machine e hT hD).Cfg) =
    embT e hT hD i l.reverse q [] rm dn (nilS hD.tm)
      (initList hT.tm ((l ++ q).map hT.inputAlphabet.symm)) := by
    rw [embT, initList_stk]
    rfl
  rw [hemb] at h5
  exact h5.mono (by omega)

private lemma checkTest_true (i xs q : List Bool) (rm dn : Fin e → List Bool) :
    RIn (machine e hT hD).step
      (embT e hT hD i xs q [] rm dn (nilS hD.tm)
        (haltList hT.tm [hT.outputAlphabet.symm true]))
      (some (if h : 0 < e then
        CC e hT hD (.clearRem ⟨0, h⟩) (none, true) i xs q [] rm dn (nilS hT.tm) (nilS hD.tm)
       else
        CC e hT hD .inpToTmp defaultReg i xs q [] rm dn (nilS hT.tm) (nilS hD.tm))) 1 := by
  refine RIn.single ?_
  have heq : embT e hT hD i xs q [] rm dn (nilS hD.tm)
      (haltList hT.tm [hT.outputAlphabet.symm true]) =
      CC e hT hD .checkTest defaultReg i xs q [] rm dn
        (oneS hT.tm hT.tm.k₁ [hT.outputAlphabet.symm true]) (nilS hD.tm) := by
    rw [embT, haltList_stk]
    rfl
  rw [heq, step_CC]
  by_cases h : 0 < e <;>
    (simp only [h, ↓reduceDIte, controlPh, resetGoto, eval_popT, eval_branch, eval_load, eval_goto,
      setOpt, setReg, getOpt, mkV, CC, defaultReg, oneS_at, update_oneS, oneS_nil,
      List.head?, List.tail, Option.map, Equiv.apply_symm_apply, beq_self_eq_true, cond_true]; rfl)

private lemma checkTest_false (i xs q : List Bool) (rm dn : Fin e → List Bool) :
    RIn (machine e hT hD).step
      (embT e hT hD i xs q [] rm dn (nilS hD.tm)
        (haltList hT.tm [hT.outputAlphabet.symm false]))
      (some (if h : 0 < e then
        CC e hT hD (.stepOdom ⟨0, h⟩) defaultReg i xs q [] rm dn (nilS hT.tm) (nilS hD.tm)
       else
        CC e hT hD .failDrainQ defaultReg i xs q [] rm dn (nilS hT.tm) (nilS hD.tm))) 1 := by
  refine RIn.single ?_
  have heq : embT e hT hD i xs q [] rm dn (nilS hD.tm)
      (haltList hT.tm [hT.outputAlphabet.symm false]) =
      CC e hT hD .checkTest defaultReg i xs q [] rm dn
        (oneS hT.tm hT.tm.k₁ [hT.outputAlphabet.symm false]) (nilS hD.tm) := by
    rw [embT, haltList_stk]
    rfl
  rw [heq, step_CC]
  have hneq : ((some false : Option Bool) == some true) = false := rfl
  by_cases h : 0 < e <;>
    (simp only [h, ↓reduceDIte, controlPh, resetGoto, eval_popT, eval_branch, eval_load, eval_goto,
      setOpt, setReg, getOpt, mkV, CC, defaultReg, oneS_at, update_oneS, oneS_nil,
      List.head?, List.tail, Option.map, Equiv.apply_symm_apply, hneq, cond_false]; rfl)

private lemma refillOdom_run (idx : Fin e) (i xs q : List Bool) (rm dn : Fin e → List Bool) :
    RIn (machine e hT hD).step
      (CC e hT hD (.refillOdom idx) defaultReg i xs q [] rm dn (nilS hT.tm) (nilS hD.tm))
      (some (CC e hT hD
        (if h : idx.val + 1 < e then .stepOdom ⟨idx.val + 1, h⟩
         else .clearRem ⟨0, Nat.zero_lt_of_lt idx.isLt⟩)
        defaultReg i xs q []
        (Function.update rm idx ((dn idx).reverse ++ rm idx))
        (Function.update dn idx []) (nilS hT.tm) (nilS hD.tm)))
      ((dn idx).length + 1) := by
  suffices ∀ (d r : List Bool) (rm dn : Fin e → List Bool),
      dn idx = d → rm idx = r →
      RIn (machine e hT hD).step
        (CC e hT hD (.refillOdom idx) defaultReg i xs q [] rm dn (nilS hT.tm) (nilS hD.tm))
        (some (CC e hT hD
          (if h : idx.val + 1 < e then .stepOdom ⟨idx.val + 1, h⟩
           else .clearRem ⟨0, Nat.zero_lt_of_lt idx.isLt⟩)
          defaultReg i xs q []
          (Function.update rm idx (d.reverse ++ r))
          (Function.update dn idx []) (nilS hT.tm) (nilS hD.tm)))
        (d.length + 1) by
    exact this (dn idx) (rm idx) rm dn rfl rfl
  intro d
  induction d with
  | nil =>
    intro r rm dn hd hr
    have hupd_rm : Function.update rm idx ([] ++ r) = rm := by
      simp [← hr]
    have hupd_dn : Function.update dn idx [] = dn := by
      simp [← hd]
    rw [List.reverse_nil, hupd_rm, hupd_dn]
    refine RIn.single ?_
    rw [step_CC]
    by_cases h : idx.val + 1 < e <;>
      (simp only [h, ↓reduceDIte, controlPh, resetGoto, eval_popDone, eval_branch, eval_load,
        eval_goto, setOpt, setReg, getOpt, mkV, CC, defaultReg, hd, hupd_dn,
        List.head?, List.tail, Option.isSome, cond_false]; rfl)
  | cons b d ih =>
    intro r rm dn hd hr
    have h1 : RIn (machine e hT hD).step
        (CC e hT hD (.refillOdom idx) defaultReg i xs q [] rm dn (nilS hT.tm) (nilS hD.tm))
        (some (CC e hT hD (.refillOdom idx) defaultReg i xs q []
          (Function.update rm idx (b :: r)) (Function.update dn idx d)
          (nilS hT.tm) (nilS hD.tm))) 1 := by
      refine RIn.single ?_
      rw [step_CC]
      simp only [controlPh, resetGoto, eval_popDone, eval_pushRem, eval_branch, eval_load,
        eval_goto, setOpt, setReg, getOpt, optBit, mkV, CC, defaultReg, hd, hr,
        List.head?, List.tail, Option.isSome, Option.getD, cond_true]
      rfl
    have h2 := ih (b :: r) (Function.update rm idx (b :: r)) (Function.update dn idx d)
      (Function.update_self idx d dn) (Function.update_self idx (b :: r) rm)
    simp only [Function.update_idem] at h2
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using h1.trans h2

private lemma stepOdom_run {n k : ℕ} (he : 0 < e) (hn : 1 ≤ n) (hk : k < n ^ e)
    (i xs q : List Bool) (d j : ℕ) (hje : j + (d + 1) = e)
    (hmod : k % n ^ j = n ^ j - 1) (rm dn : Fin e → List Bool)
    (hcarry : OdomCarry e n k j rm dn) :
    (k + 1 < n ^ e →
      ∃ rm' dn', OdomAt e n (k + 1) rm' dn' ∧
        RIn (machine e hT hD).step
          (CC e hT hD (.stepOdom ⟨j, by omega⟩) defaultReg i xs q [] rm dn
            (nilS hT.tm) (nilS hD.tm))
          (some (CC e hT hD .incQ defaultReg i xs q [] rm' dn' (nilS hT.tm) (nilS hD.tm)))
          ((d + 1) * (n + 1))) ∧
    (k + 1 = n ^ e →
      ∃ rm', (∀ m : Fin e, (rm' m).length = n - 1) ∧
        RIn (machine e hT hD).step
          (CC e hT hD (.stepOdom ⟨j, by omega⟩) defaultReg i xs q [] rm dn
            (nilS hT.tm) (nilS hD.tm))
          (some (CC e hT hD (.clearRem ⟨0, he⟩) defaultReg i xs q [] rm' (fun _ => [])
            (nilS hT.tm) (nilS hD.tm)))
          ((d + 1) * (n + 1))) := by
  induction d generalizing j rm dn with
  | zero =>
    have hj : j < e := by omega
    let idx : Fin e := ⟨j, hj⟩
    have hidx_val : idx.val = j := rfl
    have hidx := hcarry.2 idx (by omega)
    rw [hidx_val] at hidx
    cases hrm : rm idx with
    | cons b r' =>
      have hdig : (k / n ^ j) % n < n - 1 := by
        rw [hrm, List.length_cons] at hidx
        omega
      have hlt : k + 1 < n ^ e := odom_no_overflow_lt hn hj hk hdig
      constructor
      · intro _
        refine ⟨Function.update rm idx r', Function.update dn idx (b :: dn idx), ?_, ?_⟩
        · intro m
          by_cases hm1 : m.val < j
          · have hne : m ≠ idx := fun h => by
              have hval : m.val = j := congrArg Fin.val h
              omega
            have hlt_dig := odom_carry_absorb_lt hn hmod hm1
            have h0 := hcarry.1 m hm1
            simp [Function.update_of_ne hne, hlt_dig, h0.1, h0.2]
          · by_cases hm2 : m.val = j
            · have hmeq : m = idx := Fin.ext hm2
              subst hmeq
              have heq_dig := odom_carry_absorb_eq hn hmod hdig
              rw [hrm, List.length_cons] at hidx
              simp only [Function.update_self, List.length_cons, hidx_val, heq_dig]
              exact ⟨by omega, by omega⟩
            · have hne : m ≠ idx := fun h => hm2 (congrArg Fin.val h)
              have hgt : j < m.val := by omega
              have hgt_dig := odom_carry_absorb_gt hn hmod hdig hgt
              have hm_old := hcarry.2 m (by omega)
              simp only [Function.update_of_ne hne, hgt_dig]
              exact hm_old
        · refine (RIn.single ?_).mono (by omega)
          change (machine e hT hD).step
            (CC e hT hD (.stepOdom idx) defaultReg i xs q [] rm dn (nilS hT.tm) (nilS hD.tm)) = _
          rw [step_CC]
          simp only [controlPh, resetGoto, eval_popRem, eval_pushDone, eval_branch, eval_load,
            eval_goto, setOpt, setReg, getOpt, optBit, mkV, CC, defaultReg, hrm,
            List.head?, List.tail, Option.isSome, Option.getD, cond_true]
          rfl
      · intro heq; omega
    | nil =>
      have hdig : (k / n ^ j) % n = n - 1 := by
        rw [hrm, List.length_nil] at hidx
        have hlt_n : (k / n ^ j) % n < n := Nat.mod_lt _ hn
        omega
      have hmod1 : k % n ^ (j + 1) = n ^ (j + 1) - 1 := odom_carry_succ hn hmod hdig
      have hjeq : j + 1 = e := by omega
      rw [hjeq] at hmod1
      have hkeq : k + 1 = n ^ e := odom_overflow_eq hn hk hmod1
      constructor
      · intro hlt; omega
      · intro _
        have h1 : RIn (machine e hT hD).step
            (CC e hT hD (.stepOdom idx) defaultReg i xs q [] rm dn (nilS hT.tm) (nilS hD.tm))
            (some (CC e hT hD (.refillOdom idx) defaultReg i xs q [] rm dn
              (nilS hT.tm) (nilS hD.tm))) 1 := by
          refine RIn.single ?_
          rw [step_CC]
          have hupd : Function.update rm idx [] = rm := by simp [← hrm]
          simp only [controlPh, resetGoto, eval_popRem, eval_branch, eval_load, eval_goto,
            setOpt, setReg, getOpt, mkV, CC, defaultReg, hrm, hupd,
            List.head?, List.tail, Option.isSome, cond_false]
          rfl
        have h2 := refillOdom_run e hT hD idx i xs q rm dn
        have hnotlt : ¬ (idx.val + 1 < e) := by omega
        simp only [hnotlt, ↓reduceDIte, hrm, List.append_nil] at h2
        have hdn_all : Function.update dn idx [] = fun _ => [] := by
          funext m
          by_cases hm : m = idx
          · subst hm; simp
          · have hmlt : m.val < j := by
              have hne : m.val ≠ j := fun h => hm (Fin.ext h)
              omega
            rw [Function.update_of_ne hm]
            exact (hcarry.1 m hmlt).1
        rw [hdn_all] at h2
        refine ⟨Function.update rm idx (dn idx).reverse, ?_, ?_⟩
        · intro m
          by_cases hm : m = idx
          · subst hm; simp [hidx.1, hdig]
          · have hmlt : m.val < j := by
              have hne : m.val ≠ j := fun h => hm (Fin.ext h)
              omega
            rw [Function.update_of_ne hm]
            exact (hcarry.1 m hmlt).2
        · exact (h1.trans h2).mono (by rw [hidx.1, hdig]; omega)
  | succ d ih =>
    have hj : j < e := by omega
    let idx : Fin e := ⟨j, hj⟩
    have hidx_val : idx.val = j := rfl
    have hidx := hcarry.2 idx (by omega)
    rw [hidx_val] at hidx
    cases hrm : rm idx with
    | cons b r' =>
      have hdig : (k / n ^ j) % n < n - 1 := by
        rw [hrm, List.length_cons] at hidx
        omega
      have hlt : k + 1 < n ^ e := odom_no_overflow_lt hn hj hk hdig
      constructor
      · intro _
        refine ⟨Function.update rm idx r', Function.update dn idx (b :: dn idx), ?_, ?_⟩
        · intro m
          by_cases hm1 : m.val < j
          · have hne : m ≠ idx := fun h => by
              have hval : m.val = j := congrArg Fin.val h
              omega
            have hlt_dig := odom_carry_absorb_lt hn hmod hm1
            have h0 := hcarry.1 m hm1
            simp [Function.update_of_ne hne, hlt_dig, h0.1, h0.2]
          · by_cases hm2 : m.val = j
            · have hmeq : m = idx := Fin.ext hm2
              subst hmeq
              have heq_dig := odom_carry_absorb_eq hn hmod hdig
              rw [hrm, List.length_cons] at hidx
              simp only [Function.update_self, List.length_cons, hidx_val, heq_dig]
              exact ⟨by omega, by omega⟩
            · have hne : m ≠ idx := fun h => hm2 (congrArg Fin.val h)
              have hgt : j < m.val := by omega
              have hgt_dig := odom_carry_absorb_gt hn hmod hdig hgt
              have hm_old := hcarry.2 m (by omega)
              simp only [Function.update_of_ne hne, hgt_dig]
              exact hm_old
        · refine (RIn.single ?_).mono (by nlinarith)
          change (machine e hT hD).step
            (CC e hT hD (.stepOdom idx) defaultReg i xs q [] rm dn (nilS hT.tm) (nilS hD.tm)) = _
          rw [step_CC]
          simp only [controlPh, resetGoto, eval_popRem, eval_pushDone, eval_branch, eval_load,
            eval_goto, setOpt, setReg, getOpt, optBit, mkV, CC, defaultReg, hrm,
            List.head?, List.tail, Option.isSome, Option.getD, cond_true]
          rfl
      · intro heq; omega
    | nil =>
      have hdig : (k / n ^ j) % n = n - 1 := by
        rw [hrm, List.length_nil] at hidx
        have hlt_n : (k / n ^ j) % n < n := Nat.mod_lt _ hn
        omega
      have hmod1 : k % n ^ (j + 1) = n ^ (j + 1) - 1 := odom_carry_succ hn hmod hdig
      have h1 : RIn (machine e hT hD).step
          (CC e hT hD (.stepOdom idx) defaultReg i xs q [] rm dn (nilS hT.tm) (nilS hD.tm))
          (some (CC e hT hD (.refillOdom idx) defaultReg i xs q [] rm dn
            (nilS hT.tm) (nilS hD.tm))) 1 := by
        refine RIn.single ?_
        rw [step_CC]
        have hupd : Function.update rm idx [] = rm := by simp [← hrm]
        simp only [controlPh, resetGoto, eval_popRem, eval_branch, eval_load, eval_goto,
          setOpt, setReg, getOpt, mkV, CC, defaultReg, hrm, hupd,
          List.head?, List.tail, Option.isSome, cond_false]
        rfl
      have h2 := refillOdom_run e hT hD idx i xs q rm dn
      have hnext : idx.val + 1 < e := by omega
      simp only [hnext, ↓reduceDIte, hrm, List.append_nil] at h2
      have hcarry' : OdomCarry e n k (j + 1)
          (Function.update rm idx (dn idx).reverse) (Function.update dn idx []) := by
        constructor
        · intro m hm
          by_cases hmeq : m = idx
          · subst hmeq; simp [hidx.1, hdig]
          · have hmlt : m.val < j := by
              have hne : m.val ≠ j := fun h => hmeq (Fin.ext h)
              omega
            rw [Function.update_of_ne hmeq, Function.update_of_ne hmeq]
            exact hcarry.1 m hmlt
        · intro m hm
          have hne : m ≠ idx := fun h => by
            have hval : m.val = j := congrArg Fin.val h
            omega
          rw [Function.update_of_ne hne, Function.update_of_ne hne]
          exact hcarry.2 m (by omega)
      have hih := ih (j + 1) (by omega) hmod1
        (Function.update rm idx (dn idx).reverse) (Function.update dn idx []) hcarry'
      have h12 := (h1.trans h2).mono (by rw [hidx.1, hdig]; omega : 1 + ((dn idx).length + 1) ≤ n + 1)
      constructor
      · intro hlt
        obtain ⟨rm', dn', ho', hr'⟩ := hih.1 hlt
        exact ⟨rm', dn', ho', (h12.trans hr').mono (by ring_nf; omega)⟩
      · intro heq
        obtain ⟨rm', hlen', hr'⟩ := hih.2 heq
        exact ⟨rm', hlen', (h12.trans hr').mono (by ring_nf; omega)⟩

private lemma incQRestore_run (i xs q t : List Bool) (rm dn : Fin e → List Bool) :
    RIn (machine e hT hD).step
      (CC e hT hD .incQRestore defaultReg i xs q t rm dn (nilS hT.tm) (nilS hD.tm))
      (some (CC e hT hD .qToTmp defaultReg i xs (t.reverse ++ q) [] rm dn
        (nilS hT.tm) (nilS hD.tm))) (t.length + 1) := by
  induction t generalizing q with
  | nil =>
    refine RIn.single ?_
    rw [step_CC]
    simp only [controlPh, resetGoto, eval_popTmp, eval_branch, eval_load, eval_goto,
      setOpt, setReg, getOpt, mkV, CC, defaultReg, List.head?, List.tail, Option.isSome, cond_false,
      List.reverse_nil, List.nil_append]
    rfl
  | cons b t ih =>
    have h1 : RIn (machine e hT hD).step
        (CC e hT hD .incQRestore defaultReg i xs q (b :: t) rm dn (nilS hT.tm) (nilS hD.tm))
        (some (CC e hT hD .incQRestore defaultReg i xs (b :: q) t rm dn
          (nilS hT.tm) (nilS hD.tm))) 1 := by
      refine RIn.single ?_
      rw [step_CC]
      simp only [controlPh, resetGoto, eval_popTmp, eval_pushQStk, eval_branch, eval_load, eval_goto,
        setOpt, setReg, getOpt, optBit, mkV, CC, defaultReg,
        List.head?, List.tail, Option.isSome, Option.getD, cond_true]
      rfl
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using h1.trans (ih (b :: q))

private lemma incQ_run (i xs q t : List Bool) (rm dn : Fin e → List Bool) :
    RIn (machine e hT hD).step
      (CC e hT hD .incQ defaultReg i xs q t rm dn (nilS hT.tm) (nilS hD.tm))
      (some (CC e hT hD .qToTmp defaultReg i xs (t.reverse ++ succBits q) [] rm dn
        (nilS hT.tm) (nilS hD.tm))) (2 * q.length + t.length + 2) := by
  induction q generalizing t with
  | nil =>
    have h1 : RIn (machine e hT hD).step
        (CC e hT hD .incQ defaultReg i xs [] t rm dn (nilS hT.tm) (nilS hD.tm))
        (some (CC e hT hD .incQRestore defaultReg i xs [true] t rm dn
          (nilS hT.tm) (nilS hD.tm))) 1 := by
      refine RIn.single ?_
      rw [step_CC]
      have hneq : ((none : Option Bool) == some true) = false := rfl
      simp only [controlPh, resetGoto, eval_popQStk, eval_pushQStk, eval_branch, eval_load,
        eval_goto, setOpt, setReg, getOpt, mkV, CC, defaultReg,
        List.head?, List.tail, hneq, cond_false]
      rfl
    exact (h1.trans (incQRestore_run e hT hD i xs [true] t rm dn)).mono (by simp; omega)
  | cons b q ih =>
    cases b with
    | false =>
      have h1 : RIn (machine e hT hD).step
          (CC e hT hD .incQ defaultReg i xs (false :: q) t rm dn (nilS hT.tm) (nilS hD.tm))
          (some (CC e hT hD .incQRestore defaultReg i xs (true :: q) t rm dn
            (nilS hT.tm) (nilS hD.tm))) 1 := by
        refine RIn.single ?_
        rw [step_CC]
        have hneq : ((some false : Option Bool) == some true) = false := rfl
        simp only [controlPh, resetGoto, eval_popQStk, eval_pushQStk, eval_branch, eval_load,
          eval_goto, setOpt, setReg, getOpt, mkV, CC, defaultReg,
          List.head?, List.tail, hneq, cond_false]
        rfl
      exact (h1.trans (incQRestore_run e hT hD i xs (true :: q) t rm dn)).mono
        (by simp; omega)
    | true =>
      have h1 : RIn (machine e hT hD).step
          (CC e hT hD .incQ defaultReg i xs (true :: q) t rm dn (nilS hT.tm) (nilS hD.tm))
          (some (CC e hT hD .incQ defaultReg i xs q (false :: t) rm dn
            (nilS hT.tm) (nilS hD.tm))) 1 := by
        refine RIn.single ?_
        rw [step_CC]
        simp only [controlPh, resetGoto, eval_popQStk, eval_pushTmp, eval_branch, eval_load,
          eval_goto, setOpt, setReg, getOpt, mkV, CC, defaultReg,
          List.head?, List.tail, beq_self_eq_true, cond_true]
        rfl
      have h2 := ih (false :: t)
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at h2
      exact (h1.trans h2).mono (by simp; omega)

private lemma clearRem_run (idx : Fin e) (flag : Bool) (i xs q : List Bool)
    (rm dn : Fin e → List Bool) :
    RIn (machine e hT hD).step
      (CC e hT hD (.clearRem idx) (none, flag) i xs q [] rm dn (nilS hT.tm) (nilS hD.tm))
      (some (CC e hT hD (.clearDone idx) (none, flag) i xs q []
        (Function.update rm idx []) dn (nilS hT.tm) (nilS hD.tm)))
      ((rm idx).length + 1) := by
  suffices ∀ (r : List Bool) (rm : Fin e → List Bool), rm idx = r →
      RIn (machine e hT hD).step
        (CC e hT hD (.clearRem idx) (none, flag) i xs q [] rm dn (nilS hT.tm) (nilS hD.tm))
        (some (CC e hT hD (.clearDone idx) (none, flag) i xs q []
          (Function.update rm idx []) dn (nilS hT.tm) (nilS hD.tm)))
        (r.length + 1) by
    exact this (rm idx) rm rfl
  intro r
  induction r with
  | nil =>
    intro rm hr
    have hupd : Function.update rm idx [] = rm := by simp [← hr]
    rw [hupd]
    refine RIn.single ?_
    rw [step_CC]
    simp only [controlPh, eval_popRem, eval_branch, eval_load, eval_goto,
      setOpt, getOpt, mkV, CC, hr, hupd, List.head?, List.tail, Option.isSome, cond_false]
    rfl
  | cons b r ih =>
    intro rm hr
    have h1 : RIn (machine e hT hD).step
        (CC e hT hD (.clearRem idx) (none, flag) i xs q [] rm dn (nilS hT.tm) (nilS hD.tm))
        (some (CC e hT hD (.clearRem idx) (none, flag) i xs q []
          (Function.update rm idx r) dn (nilS hT.tm) (nilS hD.tm))) 1 := by
      refine RIn.single ?_
      rw [step_CC]
      simp only [controlPh, eval_popRem, eval_branch, eval_load, eval_goto,
        setOpt, getOpt, mkV, CC, hr, List.head?, List.tail, Option.isSome, cond_true]
      rfl
    have h2 := ih (Function.update rm idx r) (Function.update_self idx r rm)
    simp only [Function.update_idem] at h2
    simpa [Nat.add_comm] using h1.trans h2

private lemma clearDone_run (idx : Fin e) (flag : Bool) (i xs q : List Bool)
    (rm dn : Fin e → List Bool) :
    RIn (machine e hT hD).step
      (CC e hT hD (.clearDone idx) (none, flag) i xs q [] rm dn (nilS hT.tm) (nilS hD.tm))
      (some (if h : idx.val + 1 < e then
        CC e hT hD (.clearRem ⟨idx.val + 1, h⟩) (none, flag) i xs q []
          rm (Function.update dn idx []) (nilS hT.tm) (nilS hD.tm)
       else
        CC e hT hD (if flag then .inpToTmp else .failDrainQ) defaultReg i xs q []
          rm (Function.update dn idx []) (nilS hT.tm) (nilS hD.tm)))
      ((dn idx).length + 1) := by
  suffices ∀ (d : List Bool) (dn : Fin e → List Bool), dn idx = d →
      RIn (machine e hT hD).step
        (CC e hT hD (.clearDone idx) (none, flag) i xs q [] rm dn (nilS hT.tm) (nilS hD.tm))
        (some (if h : idx.val + 1 < e then
          CC e hT hD (.clearRem ⟨idx.val + 1, h⟩) (none, flag) i xs q []
            rm (Function.update dn idx []) (nilS hT.tm) (nilS hD.tm)
         else
          CC e hT hD (if flag then .inpToTmp else .failDrainQ) defaultReg i xs q []
            rm (Function.update dn idx []) (nilS hT.tm) (nilS hD.tm)))
        (d.length + 1) by
    exact this (dn idx) dn rfl
  intro d
  induction d with
  | nil =>
    intro dn hd
    have hupd : Function.update dn idx [] = dn := by simp [← hd]
    rw [hupd]
    refine RIn.single ?_
    rw [step_CC]
    by_cases h : idx.val + 1 < e <;> cases flag <;>
      (simp only [h, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true, controlPh, resetGoto,
        eval_popDone, eval_branch, eval_load, eval_goto,
        setOpt, setReg, getOpt, getFlag, mkV, CC, defaultReg, hd, hupd,
        List.head?, List.tail, Option.isSome, cond_true, cond_false]; rfl)
  | cons b d ih =>
    intro dn hd
    have h1 : RIn (machine e hT hD).step
        (CC e hT hD (.clearDone idx) (none, flag) i xs q [] rm dn (nilS hT.tm) (nilS hD.tm))
        (some (CC e hT hD (.clearDone idx) (none, flag) i xs q []
          rm (Function.update dn idx d) (nilS hT.tm) (nilS hD.tm))) 1 := by
      refine RIn.single ?_
      rw [step_CC]
      simp only [controlPh, eval_popDone, eval_branch, eval_load, eval_goto,
        setOpt, getOpt, mkV, CC, hd, List.head?, List.tail, Option.isSome, cond_true]
      rfl
    have h2 := ih (Function.update dn idx d) (Function.update_self idx d dn)
    simp only [Function.update_idem] at h2
    simpa [Nat.add_comm] using h1.trans h2

private lemma clearOdomFrom_run {n : ℕ} (flag : Bool) (i xs q : List Bool)
    (d j : ℕ) (hje : j + (d + 1) = e) (rm dn : Fin e → List Bool)
    (hpre : ∀ m : Fin e, m.val < j → rm m = [] ∧ dn m = [])
    (hbnd : ∀ m : Fin e, (rm m).length + (dn m).length ≤ n) :
    RIn (machine e hT hD).step
      (CC e hT hD (.clearRem ⟨j, by omega⟩) (none, flag) i xs q [] rm dn
        (nilS hT.tm) (nilS hD.tm))
      (some (CC e hT hD (if flag then .inpToTmp else .failDrainQ) defaultReg i xs q []
        (fun _ => []) (fun _ => []) (nilS hT.tm) (nilS hD.tm)))
      ((d + 1) * (n + 2)) := by
  induction d generalizing j rm dn with
  | zero =>
    let idx : Fin e := ⟨j, by omega⟩
    have hidx_val : idx.val = j := rfl
    have h1 := clearRem_run e hT hD idx flag i xs q rm dn
    have h2 := clearDone_run e hT hD idx flag i xs q (Function.update rm idx []) dn
    have hnot : ¬ (idx.val + 1 < e) := by omega
    simp only [hnot, ↓reduceDIte] at h2
    have hrm_all : Function.update rm idx [] = fun _ => [] := by
      funext m
      by_cases hm : m = idx
      · subst hm; simp
      · have hmlt : m.val < j := by
          have hne : m.val ≠ j := fun h => hm (Fin.ext h)
          omega
        rw [Function.update_of_ne hm]; exact (hpre m hmlt).1
    have hdn_all : Function.update dn idx [] = fun _ => [] := by
      funext m
      by_cases hm : m = idx
      · subst hm; simp
      · have hmlt : m.val < j := by
          have hne : m.val ≠ j := fun h => hm (Fin.ext h)
          omega
        rw [Function.update_of_ne hm]; exact (hpre m hmlt).2
    have h12 := h1.trans h2
    rw [hrm_all, hdn_all] at h12
    have hb := hbnd idx
    exact h12.mono (by omega)
  | succ d ih =>
    let idx : Fin e := ⟨j, by omega⟩
    have hidx_val : idx.val = j := rfl
    have h1 := clearRem_run e hT hD idx flag i xs q rm dn
    have h2 := clearDone_run e hT hD idx flag i xs q (Function.update rm idx []) dn
    have hnext : idx.val + 1 < e := by omega
    simp only [hnext, ↓reduceDIte] at h2
    have hpre' : ∀ m : Fin e, m.val < j + 1 →
        Function.update rm idx [] m = [] ∧ Function.update dn idx [] m = [] := by
      intro m hm
      by_cases hmeq : m = idx
      · subst hmeq; simp
      · have hmlt : m.val < j := by
          have hne : m.val ≠ j := fun h => hmeq (Fin.ext h)
          omega
        rw [Function.update_of_ne hmeq, Function.update_of_ne hmeq]
        exact hpre m hmlt
    have hbnd' : ∀ m : Fin e,
        (Function.update rm idx [] m).length + (Function.update dn idx [] m).length ≤ n := by
      intro m
      by_cases hmeq : m = idx
      · subst hmeq; simp
      · rw [Function.update_of_ne hmeq, Function.update_of_ne hmeq]; exact hbnd m
    have h3 := ih (j + 1) (by omega) (Function.update rm idx []) (Function.update dn idx [])
      hpre' hbnd'
    have hb := hbnd idx
    exact ((h1.trans h2).trans h3).mono (by ring_nf; omega)

private lemma inpToTmp_run (i xs q t : List Bool) :
    RIn (machine e hT hD).step
      (CC e hT hD .inpToTmp defaultReg i xs q t (fun _ => []) (fun _ => [])
        (nilS hT.tm) (nilS hD.tm))
      (some (CC e hT hD .tmpToDecUV defaultReg [] xs q (i.reverse ++ t)
        (fun _ => []) (fun _ => []) (nilS hT.tm) (nilS hD.tm))) (i.length + 1) := by
  induction i generalizing t with
  | nil =>
    refine RIn.single ?_
    rw [step_CC]
    simp only [controlPh, resetGoto, eval_popInp, eval_branch, eval_load, eval_goto,
      setOpt, setReg, getOpt, mkV, CC, defaultReg, List.head?, List.tail, Option.isSome, cond_false,
      List.reverse_nil, List.nil_append]
    rfl
  | cons b i ih =>
    have h1 : RIn (machine e hT hD).step
        (CC e hT hD .inpToTmp defaultReg (b :: i) xs q t (fun _ => []) (fun _ => [])
          (nilS hT.tm) (nilS hD.tm))
        (some (CC e hT hD .inpToTmp defaultReg i xs q (b :: t) (fun _ => []) (fun _ => [])
          (nilS hT.tm) (nilS hD.tm))) 1 := by
      refine RIn.single ?_
      rw [step_CC]
      simp only [controlPh, resetGoto, eval_popInp, eval_pushTmp, eval_branch, eval_load, eval_goto,
        setOpt, setReg, getOpt, optBit, mkV, CC, defaultReg,
        List.head?, List.tail, Option.isSome, Option.getD, cond_true]
      rfl
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using h1.trans (ih (b :: t))

private lemma tmpToDecUV_run (xs q t : List Bool) (acc : List (hD.tm.Γ hD.tm.k₀)) :
    RIn (machine e hT hD).step
      (CC e hT hD .tmpToDecUV defaultReg [] xs q t (fun _ => []) (fun _ => [])
        (nilS hT.tm) (oneS hD.tm hD.tm.k₀ acc))
      (some (CC e hT hD .xsToDec defaultReg [] xs q [] (fun _ => []) (fun _ => [])
        (nilS hT.tm) (oneS hD.tm hD.tm.k₀ (t.reverse.map hD.inputAlphabet.symm ++ acc))))
      (t.length + 1) := by
  induction t generalizing acc with
  | nil =>
    refine RIn.single ?_
    rw [step_CC]
    simp only [controlPh, resetGoto, eval_popTmp, eval_branch, eval_load, eval_goto,
      setOpt, setReg, getOpt, mkV, CC, defaultReg, List.head?, List.tail, Option.isSome, cond_false,
      List.reverse_nil, List.map_nil, List.nil_append]
    rfl
  | cons b t ih =>
    have h1 : RIn (machine e hT hD).step
        (CC e hT hD .tmpToDecUV defaultReg [] xs q (b :: t) (fun _ => []) (fun _ => [])
          (nilS hT.tm) (oneS hD.tm hD.tm.k₀ acc))
        (some (CC e hT hD .tmpToDecUV defaultReg [] xs q t (fun _ => []) (fun _ => [])
          (nilS hT.tm) (oneS hD.tm hD.tm.k₀ (hD.inputAlphabet.symm b :: acc)))) 1 := by
      refine RIn.single ?_
      rw [step_CC]
      simp only [controlPh, resetGoto, eval_popTmp, eval_pushD, eval_branch, eval_load, eval_goto,
        setOpt, setReg, getOpt, optBit, mkV, CC, defaultReg, oneS_at, update_oneS,
        List.head?, List.tail, Option.isSome, Option.getD, cond_true]
      rfl
    simpa [List.reverse_cons, List.map_append, List.append_assoc, Nat.add_comm] using
      h1.trans (ih (hD.inputAlphabet.symm b :: acc))

private lemma xsToDec_run (xs q : List Bool) (acc : List (hD.tm.Γ hD.tm.k₀)) :
    RIn (machine e hT hD).step
      (CC e hT hD .xsToDec defaultReg [] xs q [] (fun _ => []) (fun _ => [])
        (nilS hT.tm) (oneS hD.tm hD.tm.k₀ acc))
      (some (CC e hT hD .qToTmpDec defaultReg [] [] q [] (fun _ => []) (fun _ => [])
        (nilS hT.tm) (oneS hD.tm hD.tm.k₀ (xs.reverse.map hD.inputAlphabet.symm ++ acc))))
      (xs.length + 1) := by
  induction xs generalizing acc with
  | nil =>
    refine RIn.single ?_
    rw [step_CC]
    simp only [controlPh, resetGoto, eval_popXsRev, eval_branch, eval_load, eval_goto,
      setOpt, setReg, getOpt, mkV, CC, defaultReg, List.head?, List.tail, Option.isSome, cond_false,
      List.reverse_nil, List.map_nil, List.nil_append]
    rfl
  | cons b xs ih =>
    have h1 : RIn (machine e hT hD).step
        (CC e hT hD .xsToDec defaultReg [] (b :: xs) q [] (fun _ => []) (fun _ => [])
          (nilS hT.tm) (oneS hD.tm hD.tm.k₀ acc))
        (some (CC e hT hD .xsToDec defaultReg [] xs q [] (fun _ => []) (fun _ => [])
          (nilS hT.tm) (oneS hD.tm hD.tm.k₀ (hD.inputAlphabet.symm b :: acc)))) 1 := by
      refine RIn.single ?_
      rw [step_CC]
      simp only [controlPh, resetGoto, eval_popXsRev, eval_pushD, eval_branch, eval_load, eval_goto,
        setOpt, setReg, getOpt, optBit, mkV, CC, defaultReg, oneS_at, update_oneS,
        List.head?, List.tail, Option.isSome, Option.getD, cond_true]
      rfl
    simpa [List.reverse_cons, List.map_append, List.append_assoc, Nat.add_comm] using
      h1.trans (ih (hD.inputAlphabet.symm b :: acc))

private lemma qToTmpDec_run (q t : List Bool) (acc : List (hD.tm.Γ hD.tm.k₀)) :
    RIn (machine e hT hD).step
      (CC e hT hD .qToTmpDec defaultReg [] [] q t (fun _ => []) (fun _ => [])
        (nilS hT.tm) (oneS hD.tm hD.tm.k₀ acc))
      (some (CC e hT hD .tmpToDecQ defaultReg [] [] [] (q.reverse ++ t)
        (fun _ => []) (fun _ => []) (nilS hT.tm)
        (oneS hD.tm hD.tm.k₀ (hD.inputAlphabet.symm false :: acc))))
      (q.length + 1) := by
  induction q generalizing t with
  | nil =>
    refine RIn.single ?_
    rw [step_CC]
    simp only [controlPh, resetGoto, eval_popQStk, eval_pushD, eval_branch, eval_load, eval_goto,
      setOpt, setReg, getOpt, mkV, CC, defaultReg, oneS_at, update_oneS,
      List.head?, List.tail, Option.isSome, cond_false, List.reverse_nil, List.nil_append]
    rfl
  | cons b q ih =>
    have h1 : RIn (machine e hT hD).step
        (CC e hT hD .qToTmpDec defaultReg [] [] (b :: q) t (fun _ => []) (fun _ => [])
          (nilS hT.tm) (oneS hD.tm hD.tm.k₀ acc))
        (some (CC e hT hD .qToTmpDec defaultReg [] [] q (b :: t) (fun _ => []) (fun _ => [])
          (nilS hT.tm) (oneS hD.tm hD.tm.k₀ acc))) 1 := by
      refine RIn.single ?_
      rw [step_CC]
      simp only [controlPh, resetGoto, eval_popQStk, eval_pushTmp, eval_branch, eval_load, eval_goto,
        setOpt, setReg, getOpt, optBit, mkV, CC, defaultReg,
        List.head?, List.tail, Option.isSome, Option.getD, cond_true]
      rfl
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using h1.trans (ih (b :: t))

private lemma tmpToDecQ_run (t acc tail : List Bool) :
    RIn (machine e hT hD).step
      (CC e hT hD .tmpToDecQ defaultReg [] [] [] t (fun _ => []) (fun _ => [])
        (nilS hT.tm) (oneS hD.tm hD.tm.k₀ ((delimit acc ++ tail).map hD.inputAlphabet.symm)))
      (some (embD e hT hD
        (initList hD.tm ((delimit (t.reverse ++ acc) ++ tail).map hD.inputAlphabet.symm))))
      (t.length + 1) := by
  induction t generalizing acc with
  | nil =>
    refine RIn.single ?_
    rw [step_CC]
    have hemb : (⟨some (.inr (.inr hD.tm.main)), mkV hT hD defaultReg,
        mkStk e hT hD [] [] [] [] (fun _ => []) (fun _ => []) (nilS hT.tm)
          (oneS hD.tm hD.tm.k₀ ((delimit acc ++ tail).map hD.inputAlphabet.symm))⟩ :
        (machine e hT hD).Cfg) =
      embD e hT hD (initList hD.tm ((delimit acc ++ tail).map hD.inputAlphabet.symm)) := by
      rw [embD, initList_stk]
      rfl
    simp only [controlPh, resetGoto, eval_popTmp, eval_branch, eval_load, eval_goto,
      setOpt, setReg, getOpt, mkV, defaultReg, List.head?, List.tail, Option.isSome, cond_false,
      List.reverse_nil, List.nil_append]
    exact congrArg some hemb
  | cons b t ih =>
    have h1 : RIn (machine e hT hD).step
        (CC e hT hD .tmpToDecQ defaultReg [] [] [] (b :: t) (fun _ => []) (fun _ => [])
          (nilS hT.tm) (oneS hD.tm hD.tm.k₀ ((delimit acc ++ tail).map hD.inputAlphabet.symm)))
        (some (CC e hT hD .tmpToDecQ defaultReg [] [] [] t (fun _ => []) (fun _ => [])
          (nilS hT.tm)
          (oneS hD.tm hD.tm.k₀ ((delimit (b :: acc) ++ tail).map hD.inputAlphabet.symm)))) 1 := by
      refine RIn.single ?_
      rw [step_CC]
      simp only [controlPh, resetGoto, eval_popTmp, eval_pushD, eval_branch, eval_load, eval_goto,
        setOpt, setReg, getOpt, optBit, mkV, CC, defaultReg, oneS_at, update_oneS, delimit,
        List.head?, List.tail, Option.isSome, Option.getD, cond_true, List.cons_append, List.map_cons]
      rfl
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using h1.trans (ih (b :: acc))

private lemma prepDec_run (uv l qBits : List Bool) :
    RIn (machine e hT hD).step
      (CC e hT hD .inpToTmp defaultReg uv l.reverse qBits [] (fun _ => []) (fun _ => [])
        (nilS hT.tm) (nilS hD.tm))
      (some (embD e hT hD
        (initList hD.tm ((delimit qBits ++ (l ++ uv)).map hD.inputAlphabet.symm))))
      (2 * uv.length + l.length + 2 * qBits.length + 5) := by
  have h1 := inpToTmp_run e hT hD uv l.reverse qBits []
  have h2 := tmpToDecUV_run e hT hD l.reverse qBits uv.reverse []
  have h3 := xsToDec_run e hT hD l.reverse qBits (uv.map hD.inputAlphabet.symm)
  have h4 := qToTmpDec_run e hT hD qBits [] ((l ++ uv).map hD.inputAlphabet.symm)
  have h5 := tmpToDecQ_run e hT hD qBits.reverse [] (l ++ uv)
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse, oneS_nil] at h1 h2 h3 h4 h5
  rw [← List.map_append] at h3
  have h4' : RIn (machine e hT hD).step
      (CC e hT hD .qToTmpDec defaultReg [] [] qBits [] (fun _ => []) (fun _ => [])
        (nilS hT.tm) (oneS hD.tm hD.tm.k₀ ((l ++ uv).map hD.inputAlphabet.symm)))
      (some (CC e hT hD .tmpToDecQ defaultReg [] [] [] qBits.reverse (fun _ => []) (fun _ => [])
        (nilS hT.tm)
        (oneS hD.tm hD.tm.k₀ ((delimit [] ++ (l ++ uv)).map hD.inputAlphabet.symm))))
      (qBits.length + 1) := by
    simpa [delimit] using h4
  exact ((((h1.trans h2).trans h3).trans h4').trans h5).mono (by omega)

private lemma failDrainQ_run (i xs q : List Bool) :
    RIn (machine e hT hD).step
      (CC e hT hD .failDrainQ defaultReg i xs q [] (fun _ => []) (fun _ => [])
        (nilS hT.tm) (nilS hD.tm))
      (some (CC e hT hD .failDrainXs defaultReg i xs [] [] (fun _ => []) (fun _ => [])
        (nilS hT.tm) (nilS hD.tm))) (q.length + 1) := by
  induction q with
  | nil =>
    refine RIn.single ?_
    rw [step_CC]
    simp only [controlPh, resetGoto, eval_popQStk, eval_branch, eval_load, eval_goto,
      setOpt, setReg, getOpt, mkV, CC, defaultReg, List.head?, List.tail, Option.isSome, cond_false]
    rfl
  | cons b q ih =>
    have h1 : RIn (machine e hT hD).step
        (CC e hT hD .failDrainQ defaultReg i xs (b :: q) [] (fun _ => []) (fun _ => [])
          (nilS hT.tm) (nilS hD.tm))
        (some (CC e hT hD .failDrainQ defaultReg i xs q [] (fun _ => []) (fun _ => [])
          (nilS hT.tm) (nilS hD.tm))) 1 := by
      refine RIn.single ?_
      rw [step_CC]
      simp only [controlPh, resetGoto, eval_popQStk, eval_branch, eval_load, eval_goto,
        setOpt, setReg, getOpt, mkV, CC, defaultReg, List.head?, List.tail, Option.isSome, cond_true]
      rfl
    simpa [Nat.add_comm] using h1.trans ih

private lemma failDrainXs_run (i xs : List Bool) :
    RIn (machine e hT hD).step
      (CC e hT hD .failDrainXs defaultReg i xs [] [] (fun _ => []) (fun _ => [])
        (nilS hT.tm) (nilS hD.tm))
      (some (CC e hT hD .failDrainInp defaultReg i [] [] [] (fun _ => []) (fun _ => [])
        (nilS hT.tm) (nilS hD.tm))) (xs.length + 1) := by
  induction xs with
  | nil =>
    refine RIn.single ?_
    rw [step_CC]
    simp only [controlPh, resetGoto, eval_popXsRev, eval_branch, eval_load, eval_goto,
      setOpt, setReg, getOpt, mkV, CC, defaultReg, List.head?, List.tail, Option.isSome, cond_false]
    rfl
  | cons b xs ih =>
    have h1 : RIn (machine e hT hD).step
        (CC e hT hD .failDrainXs defaultReg i (b :: xs) [] [] (fun _ => []) (fun _ => [])
          (nilS hT.tm) (nilS hD.tm))
        (some (CC e hT hD .failDrainXs defaultReg i xs [] [] (fun _ => []) (fun _ => [])
          (nilS hT.tm) (nilS hD.tm))) 1 := by
      refine RIn.single ?_
      rw [step_CC]
      simp only [controlPh, resetGoto, eval_popXsRev, eval_branch, eval_load, eval_goto,
        setOpt, setReg, getOpt, mkV, CC, defaultReg, List.head?, List.tail, Option.isSome, cond_true]
      rfl
    simpa [Nat.add_comm] using h1.trans ih

private lemma failDrainInp_run (i : List Bool) :
    RIn (machine e hT hD).step
      (CC e hT hD .failDrainInp defaultReg i [] [] [] (fun _ => []) (fun _ => [])
        (nilS hT.tm) (nilS hD.tm))
      (some (haltList (machine e hT hD) [hD.outputAlphabet.symm false])) (i.length + 1) := by
  induction i with
  | nil =>
    refine RIn.single ?_
    rw [step_CC]
    have hhalt : (⟨none, mkV hT hD defaultReg,
        mkStk e hT hD [] [] [] [] (fun _ => []) (fun _ => []) (nilS hT.tm)
          (Function.update (nilS hD.tm) hD.tm.k₁ [hD.outputAlphabet.symm false])⟩ :
        (machine e hT hD).Cfg) =
      haltList (machine e hT hD) [hD.outputAlphabet.symm false] := by
      rw [← oneS_nil hD.tm hD.tm.k₁, update_oneS, ← haltList_stk]
      exact haltList_embD e hT hD [hD.outputAlphabet.symm false]
    simp only [controlPh, eval_popInp, eval_pushD, eval_branch, eval_load, eval_halt,
      setOpt, setReg, getOpt, mkV, defaultReg, List.head?, List.tail, Option.isSome, cond_false]
    exact congrArg some hhalt
  | cons b i ih =>
    have h1 : RIn (machine e hT hD).step
        (CC e hT hD .failDrainInp defaultReg (b :: i) [] [] [] (fun _ => []) (fun _ => [])
          (nilS hT.tm) (nilS hD.tm))
        (some (CC e hT hD .failDrainInp defaultReg i [] [] [] (fun _ => []) (fun _ => [])
          (nilS hT.tm) (nilS hD.tm))) 1 := by
      refine RIn.single ?_
      rw [step_CC]
      simp only [controlPh, resetGoto, eval_popInp, eval_branch, eval_load, eval_goto,
        setOpt, setReg, getOpt, mkV, CC, defaultReg, List.head?, List.tail, Option.isSome, cond_true]
      rfl
    simpa [Nat.add_comm] using h1.trans ih

private lemma failDrain_run (i xs q : List Bool) :
    RIn (machine e hT hD).step
      (CC e hT hD .failDrainQ defaultReg i xs q [] (fun _ => []) (fun _ => [])
        (nilS hT.tm) (nilS hD.tm))
      (some (haltList (machine e hT hD) [hD.outputAlphabet.symm false]))
      (q.length + xs.length + i.length + 3) := by
  exact ((failDrainQ_run e hT hD i xs q).trans (failDrainXs_run e hT hD i xs)).trans
    (failDrainInp_run e hT hD i) |>.mono (by omega)

/- ## Section 6: Search loop induction and polynomial-time machine assembly -/

private def iterBound (L : ℕ) : ℕ :=
  4 * L ^ e + (e + 2) * L + (e + 7) + hT.time.eval (L + L ^ e)

private def postBound (L : ℕ) : ℕ :=
  2 * L ^ e + (e + 3) * L + (2 * e + 5) + hD.time.eval (2 * L ^ e + L + 1)

private lemma searchLoop_run (xs : List Bool) (u v : ℕ) :
    let l := delimit (bitEncode xs)
    let uv := bitEncode (u, v)
    let L := (bitEncode (xs, u, v)).length
    ∀ (rem q : ℕ) (rm dn : Fin e → List Bool),
      q + (rem + 1) = xs.length ^ e →
      OdomAt e xs.length q rm dn →
      RIn (machine e hT hD).step
        (CC e hT hD .qToTmp defaultReg uv l.reverse (encodeNat q) [] rm dn
          (nilS hT.tm) (nilS hD.tm))
        (some (haltList (machine e hT hD)
          [hD.outputAlphabet.symm
            (match findSeedFrom test xs q (rem + 1) with
             | some q' => decode (q', (xs, u, v))
             | none => false)]))
        ((rem + 1) * iterBound e hT L + postBound e hD L) := by
  intro l uv L rem
  have hL : L = l.length + uv.length := by
    change (l ++ uv).length = l.length + uv.length
    exact List.length_append
  have hl_len : l.length = 6 * xs.length + 1 := by
    simp [l, length_delimit, length_bitEncode_list_bool]; omega
  have hxs_le : xs.length ≤ L := by omega
  have hpow_le : xs.length ^ e ≤ L ^ e := Nat.pow_le_pow_left hxs_le e
  have he2L : (e + 2) * L = e * L + 2 * L := by ring
  have he3L : (e + 3) * L = e * L + 3 * L := by ring
  induction rem with
  | zero =>
    intro q rm dn hqsum hodom
    have hq_le : q ≤ L ^ e := by omega
    have hqbits : (encodeNat q).length ≤ L ^ e := (length_encodeNat_le q).trans hq_le
    have hload := loadTest_run e hT hD uv l (encodeNat q) rm dn
    have htest_enc : bitEncode (xs, q) = l ++ encodeNat q := rfl
    have htest_len : (bitEncode (xs, q)).length ≤ L + L ^ e := by
      rw [htest_enc, List.length_append]; omega
    have hT_out := hT.outputsFun (xs, q)
    have hT_run : RIn (machine e hT hD).step
        (embT e hT hD uv l.reverse (encodeNat q) [] rm dn (nilS hD.tm)
          (initList hT.tm ((l ++ encodeNat q).map hT.inputAlphabet.symm)))
        (some (embT e hT hD uv l.reverse (encodeNat q) [] rm dn (nilS hD.tm)
          (haltList hT.tm [hT.outputAlphabet.symm (test (xs, q))])))
        (hT.time.eval (L + L ^ e)) := by
      exact (simT_run e hT hD uv l.reverse (encodeNat q) [] rm dn (nilS hD.tm) hT_out).mono
        (eval_mono hT.time htest_len)
    cases hres : test (xs, q) with
    | true =>
      rw [hres] at hT_run
      have hchk := checkTest_true e hT hD uv l.reverse (encodeNat q) rm dn
      have hdec_enc : bitEncode (q, (xs, u, v)) = delimit (encodeNat q) ++ (l ++ uv) := rfl
      have hdec_len : (bitEncode (q, (xs, u, v))).length ≤ 2 * L ^ e + L + 1 := by
        rw [hdec_enc, List.length_append, length_delimit, List.length_append]; omega
      have hD_out := hD.outputsFun (q, (xs, u, v))
      have hD_run : RIn (machine e hT hD).step
          (embD e hT hD
            (initList hD.tm ((delimit (encodeNat q) ++ (l ++ uv)).map hD.inputAlphabet.symm)))
          (some (haltList (machine e hT hD)
            [hD.outputAlphabet.symm (decode (q, (xs, u, v)))]))
          (hD.time.eval (2 * L ^ e + L + 1)) := by
        exact (simD_run e hT hD hD_out).mono (eval_mono hD.time hdec_len)
      have hprep := prepDec_run e hT hD uv l (encodeNat q)
      have hfind : findSeedFrom test xs q 1 = some q := by simp [findSeedFrom, hres]
      rw [hfind]
      by_cases he : 0 < e
      · simp only [he, ↓reduceDIte] at hchk
        have hclr := clearOdomFrom_run e hT hD (n := xs.length) true uv l.reverse (encodeNat q)
          (e - 1) 0 (by omega) rm dn
          (fun m hm => absurd hm (Nat.not_lt_zero _))
          (fun m => by
            have hm := hodom m
            have hlt : (q / xs.length ^ m.val) % xs.length < xs.length := by
              have hpos : 0 < xs.length := by
                by_contra h0
                have h0' : xs.length = 0 := by omega
                rw [h0', Nat.zero_pow he] at hqsum; omega
              exact Nat.mod_lt _ hpos
            omega)
        simp only [↓reduceIte] at hclr
        have hall := ((((hload.trans hT_run).trans hchk).trans hclr).trans hprep).trans hD_run
        refine hall.mono ?_
        simp only [iterBound, postBound, Nat.sub_add_cancel he]
        have he1 : e * (xs.length + 2) ≤ e * L + 2 * e := by
          have : e * xs.length ≤ e * L := Nat.mul_le_mul_left e hxs_le
          linarith
        omega
      · simp only [he, ↓reduceDIte] at hchk
        have hrm0 : rm = fun _ => [] := funext fun m => absurd m.isLt (by omega)
        have hdn0 : dn = fun _ => [] := funext fun m => absurd m.isLt (by omega)
        rw [hrm0, hdn0] at hchk hload hT_run ⊢
        have hall := (((hload.trans hT_run).trans hchk).trans hprep).trans hD_run
        refine hall.mono ?_
        simp only [iterBound, postBound]
        omega
    | false =>
      rw [hres] at hT_run
      have hchk := checkTest_false e hT hD uv l.reverse (encodeNat q) rm dn
      have hfail := failDrain_run e hT hD uv l.reverse (encodeNat q)
      have hfind : findSeedFrom test xs q 1 = none := by simp [findSeedFrom, hres]
      rw [hfind]
      by_cases he : 0 < e
      · simp only [he, ↓reduceDIte] at hchk
        have hn : 1 ≤ xs.length := by
          by_contra h0
          have h0' : xs.length = 0 := by omega
          rw [h0', Nat.zero_pow he] at hqsum; omega
        have hodom_res := stepOdom_run e hT hD he hn (by omega : q < xs.length ^ e)
          uv l.reverse (encodeNat q) (e - 1) 0 (by omega) (by simp [Nat.mod_one]) rm dn
          (odomAt_to_carry0 hodom)
        obtain ⟨rm', hrm', hstep_odom⟩ := hodom_res.2 (by omega)
        have hclr := clearOdomFrom_run e hT hD (n := xs.length) false uv l.reverse (encodeNat q)
          (e - 1) 0 (by omega) rm' (fun _ => [])
          (fun m hm => absurd hm (Nat.not_lt_zero _))
          (fun m => by rw [hrm' m]; simp)
        simp only [Bool.false_eq_true, ↓reduceIte] at hclr
        have hall := ((((hload.trans hT_run).trans hchk).trans hstep_odom).trans hclr).trans hfail
        refine hall.mono ?_
        simp only [iterBound, postBound, Nat.sub_add_cancel he, List.length_reverse]
        have he1 : e * (xs.length + 1) ≤ e * L + e := by
          have : e * xs.length ≤ e * L := Nat.mul_le_mul_left e hxs_le
          linarith
        have he2 : e * (xs.length + 2) ≤ e * L + 2 * e := by
          have : e * xs.length ≤ e * L := Nat.mul_le_mul_left e hxs_le
          linarith
        omega
      · simp only [he, ↓reduceDIte] at hchk
        have hrm0 : rm = fun _ => [] := funext fun m => absurd m.isLt (by omega)
        have hdn0 : dn = fun _ => [] := funext fun m => absurd m.isLt (by omega)
        rw [hrm0, hdn0] at hchk hload hT_run ⊢
        have hall := ((hload.trans hT_run).trans hchk).trans hfail
        refine hall.mono ?_
        simp only [iterBound, postBound, List.length_reverse]
        omega
  | succ rem ih =>
    intro q rm dn hqsum hodom
    have he : 0 < e := by
      by_contra h0
      have h0' : e = 0 := by omega
      subst h0'
      simp at hqsum
      omega
    have hn : 1 ≤ xs.length := by
      by_contra h0
      have h0' : xs.length = 0 := by omega
      rw [h0', Nat.zero_pow he] at hqsum; omega
    have hq_le : q ≤ L ^ e := by omega
    have hqbits : (encodeNat q).length ≤ L ^ e := (length_encodeNat_le q).trans hq_le
    have hload := loadTest_run e hT hD uv l (encodeNat q) rm dn
    have htest_enc : bitEncode (xs, q) = l ++ encodeNat q := rfl
    have htest_len : (bitEncode (xs, q)).length ≤ L + L ^ e := by
      rw [htest_enc, List.length_append]; omega
    have hT_out := hT.outputsFun (xs, q)
    have hT_run : RIn (machine e hT hD).step
        (embT e hT hD uv l.reverse (encodeNat q) [] rm dn (nilS hD.tm)
          (initList hT.tm ((l ++ encodeNat q).map hT.inputAlphabet.symm)))
        (some (embT e hT hD uv l.reverse (encodeNat q) [] rm dn (nilS hD.tm)
          (haltList hT.tm [hT.outputAlphabet.symm (test (xs, q))])))
        (hT.time.eval (L + L ^ e)) := by
      exact (simT_run e hT hD uv l.reverse (encodeNat q) [] rm dn (nilS hD.tm) hT_out).mono
        (eval_mono hT.time htest_len)
    cases hres : test (xs, q) with
    | true =>
      rw [hres] at hT_run
      have hchk := checkTest_true e hT hD uv l.reverse (encodeNat q) rm dn
      simp only [he, ↓reduceDIte] at hchk
      have hclr := clearOdomFrom_run e hT hD (n := xs.length) true uv l.reverse (encodeNat q)
        (e - 1) 0 (by omega) rm dn
        (fun m hm => absurd hm (Nat.not_lt_zero _))
        (fun m => by
          have hm := hodom m
          have hlt : (q / xs.length ^ m.val) % xs.length < xs.length := Nat.mod_lt _ hn
          omega)
      simp only [↓reduceIte] at hclr
      have hprep := prepDec_run e hT hD uv l (encodeNat q)
      have hdec_enc : bitEncode (q, (xs, u, v)) = delimit (encodeNat q) ++ (l ++ uv) := rfl
      have hdec_len : (bitEncode (q, (xs, u, v))).length ≤ 2 * L ^ e + L + 1 := by
        rw [hdec_enc, List.length_append, length_delimit, List.length_append]; omega
      have hD_out := hD.outputsFun (q, (xs, u, v))
      have hD_run : RIn (machine e hT hD).step
          (embD e hT hD
            (initList hD.tm ((delimit (encodeNat q) ++ (l ++ uv)).map hD.inputAlphabet.symm)))
          (some (haltList (machine e hT hD)
            [hD.outputAlphabet.symm (decode (q, (xs, u, v)))]))
          (hD.time.eval (2 * L ^ e + L + 1)) := by
        exact (simD_run e hT hD hD_out).mono (eval_mono hD.time hdec_len)
      have hfind : findSeedFrom test xs q (rem + 2) = some q := by simp [findSeedFrom, hres]
      rw [hfind]
      have hall := ((((hload.trans hT_run).trans hchk).trans hclr).trans hprep).trans hD_run
      refine hall.mono ?_
      have hge1 : 1 * iterBound e hT L ≤ (rem + 1 + 1) * iterBound e hT L :=
        Nat.mul_le_mul_right _ (by omega)
      simp only [iterBound, postBound, one_mul, Nat.sub_add_cancel he] at hge1 ⊢
      have he2 : e * (xs.length + 2) ≤ e * L + 2 * e := by
        have : e * xs.length ≤ e * L := Nat.mul_le_mul_left e hxs_le
        linarith
      omega
    | false =>
      rw [hres] at hT_run
      have hchk := checkTest_false e hT hD uv l.reverse (encodeNat q) rm dn
      simp only [he, ↓reduceDIte] at hchk
      have hodom_res := stepOdom_run e hT hD he hn (by omega : q < xs.length ^ e)
        uv l.reverse (encodeNat q) (e - 1) 0 (by omega) (by simp [Nat.mod_one]) rm dn
        (odomAt_to_carry0 hodom)
      obtain ⟨rm', dn', hodom', hstep_odom⟩ := hodom_res.1 (by omega)
      have hinc := incQ_run e hT hD uv l.reverse (encodeNat q) [] rm' dn'
      simp only [List.reverse_nil, List.nil_append, List.length_nil, Nat.add_zero,
        succBits_encodeNat] at hinc
      have hrest := ih (q + 1) rm' dn' (by omega) hodom'
      have hfind : findSeedFrom test xs q (rem + 2) = findSeedFrom test xs (q + 1) (rem + 1) := by
        simp [findSeedFrom, hres]
      rw [hfind]
      have hall := ((((hload.trans hT_run).trans hchk).trans hstep_odom).trans hinc).trans hrest
      refine hall.mono ?_
      have hstep_b : (2 * (encodeNat q).length + 2 * l.length + 4) +
          hT.time.eval (L + L ^ e) + 1 + (e - 1 + 1) * (xs.length + 1) +
          (2 * (encodeNat q).length + 2) ≤ iterBound e hT L := by
        simp only [iterBound, Nat.sub_add_cancel he]
        have he1 : e * (xs.length + 1) ≤ e * L + e := by
          have : e * xs.length ≤ e * L := Nat.mul_le_mul_left e hxs_le
          linarith
        omega
      have hrhs : iterBound e hT L + ((rem + 1) * iterBound e hT L + postBound e hD L) =
          (rem + 1 + 1) * iterBound e hT L + postBound e hD L := by ring
      omega

private noncomputable def computeAdj :
    TM2ComputableInPolyTime bitEncode bitEncode (adjFn e test decode) :=
  let pTestIn : Polynomial ℕ := Polynomial.X + Polynomial.X ^ e
  let pDecIn : Polynomial ℕ := Polynomial.C 2 * Polynomial.X ^ e + Polynomial.X + Polynomial.C 1
  let pIter : Polynomial ℕ :=
    Polynomial.C 4 * Polynomial.X ^ e + Polynomial.C (e + 2) * Polynomial.X + Polynomial.C (e + 7) +
      hT.time.comp pTestIn
  let pPost : Polynomial ℕ :=
    Polynomial.C 2 * Polynomial.X ^ e + Polynomial.C (e + 3) * Polynomial.X +
      Polynomial.C (2 * e + 5) + hD.time.comp pDecIn
  let P : Polynomial ℕ := (Polynomial.X + Polynomial.C 1) + Polynomial.X ^ e * pIter + pPost
  { tm := machine e hT hD
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := hD.outputAlphabet
    time := P
    outputsFun := fun p => by
      rcases p with ⟨xs, u, v⟩
      let l := delimit (bitEncode xs)
      let uv := bitEncode (u, v)
      let L := (bitEncode (xs, u, v)).length
      have hL : L = l.length + uv.length := by
        change (l ++ uv).length = l.length + uv.length
        exact List.length_append
      have hl_len : l.length = 6 * xs.length + 1 := by
        simp [l, length_delimit, length_bitEncode_list_bool]; omega
      have hxs_le : xs.length ≤ L := by omega
      have hpow_le : xs.length ^ e ≤ L ^ e := Nat.pow_le_pow_left hxs_le e
      have hP_eval : P.eval L = (L + 1) + L ^ e * iterBound e hT L + postBound e hD L := by
        simp only [P, pIter, pPost, pTestIn, pDecIn, iterBound, postBound,
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_comp]
      have hparse := parseXs_run e hT hD false xs uv [] (fun _ => [])
      simp only [List.append_nil, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hparse
      have hinit : initList (machine e hT hD) (l ++ uv) =
          CC e hT hD .parseXs (none, false) (l ++ uv) [] [] []
            (fun _ => []) (fun _ => []) (nilS hT.tm) (nilS hD.tm) :=
        initList_machine e hT hD (l ++ uv)
      have hrun : RIn (machine e hT hD).step
          (initList (machine e hT hD) (l ++ uv))
          (some (haltList (machine e hT hD) [hD.outputAlphabet.symm (adjFn e test decode (xs, u, v))]))
          (P.eval L) := by
        rw [hinit, hP_eval]
        by_cases hpow : 0 < xs.length ^ e
        · have hcond : (if 0 < e then (if decide (0 < xs.length) then (Ph.qToTmp : Ph e) else .failDrainQ)
              else .qToTmp) = .qToTmp := by
            by_cases he : 0 < e
            · have hxspos : 0 < xs.length := by
                by_contra h0
                have h0' : xs.length = 0 := by omega
                rw [h0', Nat.zero_pow he] at hpow; omega
              simp [he, hxspos]
            · simp [he]
          rw [hcond] at hparse
          have hloop := searchLoop_run e hT hD xs u v (xs.length ^ e - 1) 0
            (fun _ => List.replicate (xs.length - 1) true) (fun _ => [])
            (by omega) (odom_init e xs.length)
          have hfind : findSeedFrom test xs 0 (xs.length ^ e - 1 + 1) = findSeed e test xs := by
            simp only [findSeed, Nat.sub_add_cancel hpow]
          rw [hfind] at hloop
          have hall := hparse.trans hloop
          refine hall.mono ?_
          have hmul : (xs.length ^ e - 1 + 1) * iterBound e hT L ≤ L ^ e * iterBound e hT L := by
            rw [Nat.sub_add_cancel hpow]
            exact Nat.mul_le_mul_right _ hpow_le
          change (xs.length + 1) + ((xs.length ^ e - 1 + 1) * iterBound e hT L + postBound e hD L) ≤
            (L + 1) + L ^ e * iterBound e hT L + postBound e hD L
          omega
        · have hpow0 : xs.length ^ e = 0 := by omega
          have he : 0 < e := by
            by_contra h0
            have h0' : e = 0 := by omega
            rw [h0', pow_zero] at hpow0; omega
          have hxs0 : xs.length = 0 := by
            by_contra h0
            have hpos : 0 < xs.length ^ e := Nat.pow_pos (by omega)
            omega
          have hcond : (if 0 < e then (if decide (0 < xs.length) then (Ph.qToTmp : Ph e) else .failDrainQ)
              else .qToTmp) = .failDrainQ := by
            simp [he, hxs0]
          rw [hcond] at hparse
          have hrm0 : (fun _ : Fin e => List.replicate (xs.length - 1) true) = fun _ => [] := by
            funext _; simp [hxs0]
          rw [hrm0] at hparse
          have hfail := failDrain_run e hT hD uv l.reverse []
          have hadj : adjFn e test decode (xs, u, v) = false := by
            simp [adjFn, findSeed, hpow0, findSeedFrom]
          rw [hadj]
          exact (hparse.trans hfail).mono (by
            have he3L : (e + 3) * L = e * L + 3 * L := by ring
            simp only [postBound, List.length_reverse, List.length_nil, Nat.zero_add]
            omega)
      have key : ∀ inp : List Bool, inp = l ++ uv →
          TM2OutputsInTime (machine e hT hD) inp
            (some (List.map hD.outputAlphabet.invFun (bitEncode (adjFn e test decode (xs, u, v)))))
            (P.eval L) := by
        rintro inp rfl
        exact Classical.choice (by
          obtain ⟨n, hn, hexec⟩ := hrun
          exact ⟨⟨⟨n, hexec⟩, hn⟩⟩)
      have hmap : List.map (Equiv.refl Bool).invFun (bitEncode (xs, u, v)) = l ++ uv := by
        change List.map id (l ++ uv) = l ++ uv
        exact List.map_id _
      exact key _ hmap }

end Machine

end OMA.P_Erdos78_R2_H2_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Erdos78_erdos_78_R2_H2_R1_H1_R1.H2 := by
  intro e test decode ⟨hT⟩ ⟨hD⟩
  refine ⟨OMA.P_Erdos78_R2_H2_R1_H1_R1_H2.adjFn e test decode,
    ⟨OMA.P_Erdos78_R2_H2_R1_H1_R1_H2.computeAdj e hT hD⟩, ?_⟩
  intro n ⟨q, hq, hpass⟩
  cases hfind : OMA.P_Erdos78_R2_H2_R1_H1_R1_H2.findSeed e test (List.replicate n true) with
  | none =>
    have hnone := OMA.P_Erdos78_R2_H2_R1_H1_R1_H2.findSeedFrom_none hfind q (Nat.zero_le _)
      (by simpa using hq)
    rw [hpass] at hnone
    cases hnone
  | some q₀ =>
    obtain ⟨_, hlt, htrue⟩ := OMA.P_Erdos78_R2_H2_R1_H1_R1_H2.findSeedFrom_some hfind
    refine ⟨q₀, by simpa using hlt, htrue, ?_⟩
    intro u v
    simp [OMA.P_Erdos78_R2_H2_R1_H1_R1_H2.adjFn, hfind]
