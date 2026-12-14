import OMAStatements.S_mo_338116

namespace OMA.P_mo_338116

open OMA.S_mo_338116

/-! ### Part 1: Elementary `Rat` inequalities and `finProd` lemmas -/

private theorem rat_sq_nonneg (x : Rat) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have hn : 0 ≤ -x := by grind
    have heq : (-x) * (-x) = x * x := by grind
    rw [← heq]
    exact Rat.mul_nonneg hn hn

private theorem rat_pow_nonneg {x : Rat} (hx : 0 ≤ x) (k : Nat) : 0 ≤ x ^ k := by
  induction k with
  | zero => simp; grind
  | succ k ih =>
    rw [Rat.pow_succ]
    exact Rat.mul_nonneg ih hx

private theorem rat_mul_pow (a b : Rat) (k : Nat) : (a * b) ^ k = a ^ k * b ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_succ, ih]
    grind

private theorem rat_pow_add (a : Rat) (m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_succ, Rat.pow_succ, Rat.pow_succ, ih]
    grind

private theorem rat_pow_two_mul (a : Rat) (k : Nat) : a ^ (2 * k) = (a * a) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : 2 * (k + 1) = 2 * k + 2 := by omega
    have h2 : a ^ 2 = a * a := by
      rw [Rat.pow_succ, Rat.pow_succ]; grind
    rw [h1, rat_pow_add, ih, h2, Rat.pow_succ]

private theorem ratAbs_nonneg (x : Rat) : 0 ≤ ratAbs x := by
  unfold ratAbs
  split <;> grind

private theorem ratAbs_sq (x : Rat) : ratAbs x * ratAbs x = x * x := by
  unfold ratAbs
  split <;> grind

private theorem ratAbs_pow_two_mul (x : Rat) (k : Nat) : (ratAbs x) ^ (2 * k) = x ^ (2 * k) := by
  rw [rat_pow_two_mul, rat_pow_two_mul, ratAbs_sq]

private theorem maxOneAbs_ge_one (x : Rat) : 1 ≤ maxOneAbs x := by
  unfold maxOneAbs
  split <;> grind

private theorem maxOneAbs_nonneg (x : Rat) : 0 ≤ maxOneAbs x := by
  have := maxOneAbs_ge_one x; grind

private theorem maxOneAbs_ge_abs (x : Rat) : ratAbs x ≤ maxOneAbs x := by
  unfold maxOneAbs
  split <;> grind

private theorem rat_mul_le_mul {a b c d : Rat} (hab : a ≤ b) (hcd : c ≤ d)
    (ha : 0 ≤ a) (hd : 0 ≤ d) : a * c ≤ b * d := by
  have h1 : 0 ≤ (b - a) * d := Rat.mul_nonneg (by grind) hd
  have h2 : 0 ≤ a * (d - c) := Rat.mul_nonneg ha (by grind)
  grind

private theorem diff_sq_le (x y : Rat) :
    (x - y) * (x - y) ≤ 4 * (maxOneAbs x * maxOneAbs x) * (maxOneAbs y * maxOneAbs y) := by
  have hmx := maxOneAbs_ge_one x
  have hmy := maxOneAbs_ge_one y
  have hax := maxOneAbs_ge_abs x
  have hay := maxOneAbs_ge_abs y
  have hax0 := ratAbs_nonneg x
  have hay0 := ratAbs_nonneg y
  have h1 : ratAbs x ≤ maxOneAbs x * maxOneAbs y := by
    have := rat_mul_le_mul hax hmy hax0 (by grind)
    grind
  have h2 : ratAbs y ≤ maxOneAbs x * maxOneAbs y := by
    have := rat_mul_le_mul hmx hay (by grind) (by grind)
    grind
  have hsum : ratAbs (x - y) ≤ 2 * (maxOneAbs x * maxOneAbs y) := by
    have htri : ratAbs (x - y) ≤ ratAbs x + ratAbs y := by
      unfold ratAbs; split <;> split <;> split <;> grind
    grind
  have hsq := rat_mul_le_mul hsum hsum (ratAbs_nonneg (x - y))
    (Rat.mul_nonneg (by grind) (Rat.mul_nonneg (maxOneAbs_nonneg x) (maxOneAbs_nonneg y)))
  rw [ratAbs_sq] at hsq
  grind

private theorem finProd_nonneg {n : Nat} {f : Fin n → Rat} (hf : ∀ i, 0 ≤ f i) :
    0 ≤ finProd n f := by
  induction n with
  | zero => simp [finProd]; grind
  | succ n ih =>
    simp only [finProd]
    exact Rat.mul_nonneg (ih (fun i => hf i.castSucc)) (hf ⟨n, Nat.lt_succ_self n⟩)

private theorem finProd_le {n : Nat} {f g : Fin n → Rat}
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) (hle : ∀ i, f i ≤ g i) :
    finProd n f ≤ finProd n g := by
  induction n with
  | zero => simp [finProd]
  | succ n ih =>
    simp only [finProd]
    exact rat_mul_le_mul
      (ih (fun i => hf i.castSucc) (fun i => hg i.castSucc) (fun i => hle i.castSucc))
      (hle ⟨n, Nat.lt_succ_self n⟩)
      (finProd_nonneg (fun i => hf i.castSucc))
      (hg ⟨n, Nat.lt_succ_self n⟩)

private theorem finProd_mul (n : Nat) (f g : Fin n → Rat) :
    finProd n (fun i => f i * g i) = finProd n f * finProd n g := by
  induction n with
  | zero => simp [finProd]
  | succ n ih =>
    simp only [finProd, ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    grind

private theorem finProd_const (n : Nat) (c : Rat) :
    finProd n (fun _ => c) = c ^ n := by
  induction n with
  | zero => simp [finProd]
  | succ n ih =>
    simp only [finProd, ih, Rat.pow_succ]

private theorem finProd_sq (n : Nat) (f : Fin n → Rat) :
    finProd n (fun i => f i * f i) = finProd n f * finProd n f :=
  finProd_mul n f f

private theorem finProd_split {n : Nat} (f : Fin n → Rat) (k : Fin n) :
    finProd n f = f k * finProd n (fun i => if i == k then 1 else f i) := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [finProd]
    by_cases hk : k.val = n
    · have hkeq : k = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hk
      subst hkeq
      have hhead : (fun i : Fin n => if i.castSucc == (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) then 1 else f i.castSucc) =
          (fun i : Fin n => f i.castSucc) := by
        funext i
        have hne : (i.castSucc == (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1))) = false := by
          cases hb : (i.castSucc == (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)))
          · rfl
          · exfalso
            have hv := congrArg Fin.val (eq_of_beq hb)
            have hi := i.isLt
            dsimp at hv
            omega
        simp [hne]
      rw [hhead]
      simp
      grind
    · let k' : Fin n := ⟨k.val, by omega⟩
      have hcast : k'.castSucc = k := Fin.ext rfl
      have htail : ((⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) == k) = false := by
        cases hb : ((⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) == k)
        · rfl
        · exfalso
          have hv := congrArg Fin.val (eq_of_beq hb)
          dsimp at hv
          omega
      have hhead : (fun i : Fin n => if i.castSucc == k then 1 else f i.castSucc) =
          (fun i : Fin n => if i == k' then 1 else f i.castSucc) := by
        funext i
        rw [← hcast]
        by_cases h : i = k'
        · subst h; simp
        · have h1 : (i == k') = false := by
            cases hb : (i == k')
            · rfl
            · exact absurd (eq_of_beq hb) h
          have h2 : (i.castSucc == k'.castSucc) = false := by
            cases hb : (i.castSucc == k'.castSucc)
            · rfl
            · exfalso
              have := congrArg Fin.val (eq_of_beq hb)
              exact h (Fin.ext this)
          simp [h1, h2]
      rw [hhead, htail, ih (fun i => f i.castSucc) k']
      rw [← hcast]
      simp
      grind

/-! ### Part 2: Leading-coefficient cancellation -/

private theorem leading_coeff_cancel :
    ∀ (n : Nat) (a0 : Rat) (α : Fin n → Rat),
      polyDisc n a0 α * (mahlerMeasure n 1 α) ^ (2 * (n - 1)) =
        polyDisc n 1 α * (mahlerMeasure n a0 α) ^ (2 * (n - 1)) := by
  intro n a0 α
  unfold polyDisc mahlerMeasure
  have h1 : ratAbs 1 = 1 := rfl
  have h1p : (1 : Rat) ^ (2 * (n - 1)) = 1 := by
    induction (2 * (n - 1)) with
    | zero => rfl
    | succ k ih => rw [Rat.pow_succ, ih]; grind
  rw [h1, h1p, rat_mul_pow, rat_mul_pow, ratAbs_pow_two_mul]
  grind

/-! ### Part 3: General `n`-root separation inequality -/

private theorem pairProdSq_nonneg (n : Nat) (α : Fin n → Rat) : 0 ≤ pairProdSq n α := by
  induction n with
  | zero => simp [pairProdSq]; grind
  | succ n ih =>
    simp only [pairProdSq]
    exact Rat.mul_nonneg (ih (fun i => α i.castSucc))
      (finProd_nonneg (fun i => rat_sq_nonneg _))

private theorem pairProdSq_bound (n : Nat) (α : Fin n → Rat) :
    pairProdSq n α ≤
      (4 : Rat) ^ (n * (n - 1) / 2) *
        (finProd n (fun i => maxOneAbs (α i))) ^ (2 * (n - 1)) := by
  induction n with
  | zero => simp [pairProdSq, finProd]
  | succ n ih =>
    cases n with
    | zero => simp [pairProdSq, finProd]
    | succ m =>
      let n := m + 1
      let β : Fin n → Rat := fun i => α i.castSucc
      let c := maxOneAbs (α ⟨n, Nat.lt_succ_self n⟩)
      let Mn := finProd n (fun i => maxOneAbs (β i))
      have hMn0 : 0 ≤ Mn := finProd_nonneg (fun i => maxOneAbs_nonneg (β i))
      have hc0 : 0 ≤ c := maxOneAbs_nonneg _
      have hih := ih β
      have htail : finProd n (fun i => (β i - α ⟨n, Nat.lt_succ_self n⟩) * (β i - α ⟨n, Nat.lt_succ_self n⟩)) ≤
          (4 : Rat) ^ n * (Mn * Mn) * c ^ (2 * n) := by
        have hstep := finProd_le
          (f := fun i => (β i - α ⟨n, Nat.lt_succ_self n⟩) * (β i - α ⟨n, Nat.lt_succ_self n⟩))
          (g := fun i => 4 * (maxOneAbs (β i) * maxOneAbs (β i)) * (c * c))
          (fun _ => rat_sq_nonneg _)
          (fun i => Rat.mul_nonneg (Rat.mul_nonneg (by grind) (rat_sq_nonneg _)) (rat_sq_nonneg _))
          (fun i => diff_sq_le (β i) (α ⟨n, Nat.lt_succ_self n⟩))
        have hR : finProd n (fun i => 4 * (maxOneAbs (β i) * maxOneAbs (β i)) * (c * c)) = (4 : Rat) ^ n * (Mn * Mn) * c ^ (2 * n) := by
          rw [finProd_mul, finProd_mul, finProd_const, finProd_sq, finProd_const, ← rat_pow_two_mul]
        rw [hR] at hstep; exact hstep
      have hmul := rat_mul_le_mul hih htail (pairProdSq_nonneg n β)
        (Rat.mul_nonneg (Rat.mul_nonneg (rat_pow_nonneg (by grind) n) (rat_sq_nonneg Mn)) (rat_pow_nonneg hc0 (2 * n)))
      simp only [pairProdSq]
      have hexp : (n + 1) * n / 2 = n * (n - 1) / 2 + n := by
        have h1 : (n + 1) * n = n * (n - 1) + n * 2 := by
          have : n - 1 = m := rfl
          dsimp [n] at *; grind
        rw [h1, Nat.add_mul_div_right _ _ (by omega)]
      have hMpow : (finProd (n + 1) (fun i => maxOneAbs (α i))) ^ (2 * n) =
          Mn ^ (2 * (n - 1)) * (Mn * Mn) * c ^ (2 * n) := by
        simp only [finProd]
        rw [rat_mul_pow]
        have h2n : 2 * n = 2 * (n - 1) + 2 := by dsimp [n]; omega
        have hsq : Mn ^ 2 = Mn * Mn := by rw [Rat.pow_succ, Rat.pow_succ]; grind
        have hL : Mn ^ (2 * n) = Mn ^ (2 * (n - 1)) * (Mn * Mn) := by
          rw [h2n, rat_pow_add, hsq]
        rw [hL]
      have h4pow : (4 : Rat) ^ ((n + 1) * n / 2) = (4 : Rat) ^ (n * (n - 1) / 2) * (4 : Rat) ^ n := by
        rw [hexp, rat_pow_add]
      change pairProdSq n β * finProd n (fun i => (β i - α ⟨n, Nat.lt_succ_self n⟩) * (β i - α ⟨n, Nat.lt_succ_self n⟩)) ≤
        (4 : Rat) ^ ((n + 1) * n / 2) * (finProd (n + 1) (fun i => maxOneAbs (α i))) ^ (2 * n)
      rw [h4pow, hMpow]
      grind

private theorem monic_separation :
    ∀ (n : Nat), 2 ≤ n → ∀ (α : Fin n → Rat) (k l : Fin n), k.val < l.val →
      pairProdSq n α * (maxOneAbs (α k) * maxOneAbs (α k)) * (maxOneAbs (α l) * maxOneAbs (α l)) ≤
        ((4 : Rat) ^ (n * (n - 1) / 2 - 1)) *
          ((α k - α l) * (α k - α l)) * (finProd n (fun i => maxOneAbs (α i))) ^ (2 * (n - 1)) := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => omega
    | succ m =>
      cases m with
      | zero =>
        -- Base case n + 1 = 2
        intro α k l hkl
        have hk0 : k = (0 : Fin 2) := Fin.ext (by have := k.isLt; have := l.isLt; change k.val = 0; omega)
        have hl1 : l = (1 : Fin 2) := Fin.ext (by have := l.isLt; change l.val = 1; omega)
        rw [hk0, hl1]
        have h1 : (2 * (2 - 1) / 2 - 1 : Nat) = 0 := rfl
        have h2 : (2 * (2 - 1) : Nat) = 2 := rfl
        rw [h1, h2]
        simp only [pairProdSq, finProd, Rat.pow_succ, Rat.pow_zero]
        grind
      | succ r =>
        -- Induction step from n' = r + 2 ≥ 2 to n' + 1 = r + 3
        let n' := r + 2
        have hn' : 2 ≤ n' := by omega
        intro α k l hkl
        let β : Fin n' → Rat := fun i => α i.castSucc
        let last : Fin (n' + 1) := ⟨n', Nat.lt_succ_self n'⟩
        let c := maxOneAbs (α last)
        let Mn := finProd n' (fun i => maxOneAbs (β i))
        have hMn0 : 0 ≤ Mn := finProd_nonneg (fun i => maxOneAbs_nonneg (β i))
        have hc0 : 0 ≤ c := maxOneAbs_nonneg _
        have hMpow : (finProd (n' + 1) (fun i => maxOneAbs (α i))) ^ (2 * n') =
            Mn ^ (2 * (n' - 1)) * (Mn * Mn) * c ^ (2 * n') := by
          simp only [finProd]
          rw [rat_mul_pow]
          have h2n : 2 * n' = 2 * (n' - 1) + 2 := by omega
          have hsq : Mn ^ 2 = Mn * Mn := by rw [Rat.pow_succ, Rat.pow_succ]; grind
          have hL : Mn ^ (2 * n') = Mn ^ (2 * (n' - 1)) * (Mn * Mn) := by
            rw [h2n, rat_pow_add, hsq]
          rw [hL]
        by_cases hl : l.val < n'
        · -- Case A: k < l < n'
          let k' : Fin n' := ⟨k.val, by omega⟩
          let l' : Fin n' := ⟨l.val, hl⟩
          have hih := ih hn' β k' l' hkl
          have htail : finProd n' (fun i => (β i - α last) * (β i - α last)) ≤
              (4 : Rat) ^ n' * (Mn * Mn) * c ^ (2 * n') := by
            have hstep := finProd_le
              (f := fun i => (β i - α last) * (β i - α last))
              (g := fun i => 4 * (maxOneAbs (β i) * maxOneAbs (β i)) * (c * c))
              (fun _ => rat_sq_nonneg _)
              (fun i => Rat.mul_nonneg (Rat.mul_nonneg (by grind) (rat_sq_nonneg _)) (rat_sq_nonneg _))
              (fun i => diff_sq_le (β i) (α last))
            have hR : finProd n' (fun i => 4 * (maxOneAbs (β i) * maxOneAbs (β i)) * (c * c)) = (4 : Rat) ^ n' * (Mn * Mn) * c ^ (2 * n') := by
              rw [finProd_mul, finProd_mul, finProd_const, finProd_sq, finProd_const, ← rat_pow_two_mul]
            rw [hR] at hstep; exact hstep
          have hmul := rat_mul_le_mul hih htail
            (Rat.mul_nonneg (Rat.mul_nonneg (pairProdSq_nonneg n' β) (rat_sq_nonneg _)) (rat_sq_nonneg _))
            (Rat.mul_nonneg (Rat.mul_nonneg (rat_pow_nonneg (by grind) n') (rat_sq_nonneg Mn)) (rat_pow_nonneg hc0 (2 * n')))
          have hexp : (n' + 1) * n' / 2 - 1 = (n' * (n' - 1) / 2 - 1) + n' := by
            have h1 : (n' + 1) * n' = n' * (n' - 1) + n' * 2 := by
              have : n' - 1 = r + 1 := by omega
              dsimp [n'] at *; grind
            have hpos : 1 ≤ n' * (n' - 1) / 2 := by
              have hge : 2 * 1 ≤ n' * (n' - 1) := Nat.mul_le_mul (by omega) (by omega)
              omega
            rw [h1, Nat.add_mul_div_right _ _ (by omega)]
            omega
          have h4pow : (4 : Rat) ^ ((n' + 1) * n' / 2 - 1) =
              (4 : Rat) ^ (n' * (n' - 1) / 2 - 1) * (4 : Rat) ^ n' := by
            rw [hexp, rat_pow_add]
          have hkc : k'.castSucc = k := Fin.ext rfl
          have hlc : l'.castSucc = l := Fin.ext rfl
          have hβk : β k' = α k := congrArg α hkc
          have hβl : β l' = α l := congrArg α hlc
          rw [hβk, hβl] at hmul
          change pairProdSq n' β * finProd n' (fun i => (β i - α last) * (β i - α last)) *
              (maxOneAbs (α k) * maxOneAbs (α k)) * (maxOneAbs (α l) * maxOneAbs (α l)) ≤
            (4 : Rat) ^ ((n' + 1) * n' / 2 - 1) * ((α k - α l) * (α k - α l)) *
              (finProd (n' + 1) (fun i => maxOneAbs (α i))) ^ (2 * n')
          rw [h4pow, hMpow]
          grind
        · -- Case B: l = last, k < n'
          have hleq : l = last := Fin.ext (by have := l.isLt; dsimp [last, n'] at *; omega)
          subst hleq
          let k' : Fin n' := ⟨k.val, by omega⟩
          have hkc : k'.castSucc = k := Fin.ext rfl
          have hβk : β k' = α k := congrArg α hkc
          have hp := pairProdSq_bound n' β
          let tailF : Fin n' → Rat := fun i => (β i - α last) * (β i - α last)
          have hsplit := finProd_split tailF k'
          let remF : Fin n' → Rat := fun i => if i == k' then 1 else tailF i
          let remG : Fin n' → Rat := fun i =>
            if i == k' then 1 else 4 * (maxOneAbs (β i) * maxOneAbs (β i)) * (c * c)
          have hrem : finProd n' remF ≤ finProd n' remG := by
            apply finProd_le
            · intro i
              dsimp [remF, tailF]
              split
              · grind
              · exact rat_sq_nonneg _
            · intro i
              dsimp [remG]
              split
              · grind
              · exact Rat.mul_nonneg (Rat.mul_nonneg (by grind) (rat_sq_nonneg _)) (rat_sq_nonneg _)
            · intro i
              dsimp [remF, remG, tailF]
              split
              · grind
              · exact diff_sq_le (β i) (α last)
          have hGsplit : (4 * (maxOneAbs (β k') * maxOneAbs (β k')) * (c * c)) * finProd n' remG =
              (4 : Rat) ^ n' * (Mn * Mn) * c ^ (2 * n') := by
            have hs := finProd_split (fun i : Fin n' => 4 * (maxOneAbs (β i) * maxOneAbs (β i)) * (c * c)) k'
            rw [← hs, finProd_mul, finProd_mul, finProd_const, finProd_sq, finProd_const, ← rat_pow_two_mul]
          have hrem_scaled : finProd n' remF * (maxOneAbs (α k) * maxOneAbs (α k)) * (c * c) ≤
              (4 : Rat) ^ (n' - 1) * (Mn * Mn) * c ^ (2 * n') := by
            have hremG0 : 0 ≤ finProd n' remG := by
              apply finProd_nonneg
              intro i
              dsimp [remG]
              split
              · grind
              · exact Rat.mul_nonneg (Rat.mul_nonneg (by grind) (rat_sq_nonneg _)) (rat_sq_nonneg _)
            have h1 : 4 * (maxOneAbs (α k) * maxOneAbs (α k)) * (c * c) * finProd n' remF ≤
                4 * (maxOneAbs (α k) * maxOneAbs (α k)) * (c * c) * finProd n' remG := by
              have hpos : 0 ≤ 4 * (maxOneAbs (α k) * maxOneAbs (α k)) * (c * c) :=
                Rat.mul_nonneg (Rat.mul_nonneg (by grind) (rat_sq_nonneg _)) (rat_sq_nonneg _)
              exact rat_mul_le_mul Rat.le_refl hrem hpos hremG0
            rw [← hβk, hGsplit] at h1
            rw [hβk] at h1
            have h4 : (4 : Rat) ^ n' = 4 * (4 : Rat) ^ (n' - 1) := by
              have hs : (4 : Rat) ^ ((n' - 1) + 1) = 4 * (4 : Rat) ^ (n' - 1) := by
                rw [Rat.pow_succ]; grind
              have hn'eq : (n' - 1) + 1 = n' := by omega
              rwa [hn'eq] at hs
            rw [h4] at h1
            grind
          have htail_bd : finProd n' tailF * (maxOneAbs (α k) * maxOneAbs (α k)) * (c * c) ≤
              ((α k - α last) * (α k - α last)) * ((4 : Rat) ^ (n' - 1) * (Mn * Mn) * c ^ (2 * n')) := by
            rw [hsplit]
            have hsq0 : 0 ≤ (α k - α last) * (α k - α last) := rat_sq_nonneg _
            have h2 := rat_mul_le_mul Rat.le_refl hrem_scaled hsq0
              (Rat.mul_nonneg (Rat.mul_nonneg (rat_pow_nonneg (by grind) (n' - 1)) (rat_sq_nonneg Mn)) (rat_pow_nonneg hc0 (2 * n')))
            dsimp [tailF] at *
            rw [hβk] at *
            grind
          have hmul := rat_mul_le_mul hp htail_bd (pairProdSq_nonneg n' β)
            (Rat.mul_nonneg (rat_sq_nonneg _)
              (Rat.mul_nonneg (Rat.mul_nonneg (rat_pow_nonneg (by grind) (n' - 1)) (rat_sq_nonneg Mn)) (rat_pow_nonneg hc0 (2 * n'))))
          have hexp : (n' + 1) * n' / 2 - 1 = n' * (n' - 1) / 2 + (n' - 1) := by
            have h1 : (n' + 1) * n' = n' * (n' - 1) + n' * 2 := by
              have : n' - 1 = r + 1 := by omega
              dsimp [n'] at *; grind
            rw [h1, Nat.add_mul_div_right _ _ (by omega)]
            omega
          have h4pow : (4 : Rat) ^ ((n' + 1) * n' / 2 - 1) =
              (4 : Rat) ^ (n' * (n' - 1) / 2) * (4 : Rat) ^ (n' - 1) := by
            rw [hexp, rat_pow_add]
          change pairProdSq n' β * finProd n' tailF *
              (maxOneAbs (α k) * maxOneAbs (α k)) * (c * c) ≤
            (4 : Rat) ^ ((n' + 1) * n' / 2 - 1) * ((α k - α last) * (α k - α last)) *
              (finProd (n' + 1) (fun i => maxOneAbs (α i))) ^ (2 * n')
          rw [h4pow, hMpow]
          grind

private theorem general_separation :
    ∀ (n : Nat), 2 ≤ n → ∀ (a0 : Rat) (α : Fin n → Rat) (k l : Fin n), k.val < l.val →
      polyDisc n a0 α * (maxOneAbs (α k) * maxOneAbs (α k)) * (maxOneAbs (α l) * maxOneAbs (α l)) ≤
        ((4 : Rat) ^ (n * (n - 1) / 2 - 1)) *
          ((α k - α l) * (α k - α l)) * (mahlerMeasure n a0 α) ^ (2 * (n - 1)) ∧
      polyDisc n a0 α ≤
        ((4 : Rat) ^ (n * (n - 1) / 2 - 1)) *
          ((α k - α l) * (α k - α l)) * (mahlerMeasure n a0 α) ^ (2 * (n - 1)) := by
  intro n hn a0 α k l hkl
  have hmon := monic_separation n hn α k l hkl
  have ha0_nonneg : 0 ≤ a0 ^ (2 * (n - 1)) := by
    rw [rat_pow_two_mul]
    exact rat_pow_nonneg (rat_sq_nonneg a0) (n - 1)
  have h1 : polyDisc n a0 α * (maxOneAbs (α k) * maxOneAbs (α k)) * (maxOneAbs (α l) * maxOneAbs (α l)) ≤
      ((4 : Rat) ^ (n * (n - 1) / 2 - 1)) *
        ((α k - α l) * (α k - α l)) * (mahlerMeasure n a0 α) ^ (2 * (n - 1)) := by
    unfold polyDisc mahlerMeasure
    rw [rat_mul_pow, ratAbs_pow_two_mul]
    have hmul := rat_mul_le_mul (a := a0 ^ (2 * (n - 1))) (b := a0 ^ (2 * (n - 1))) Rat.le_refl hmon ha0_nonneg
      (Rat.mul_nonneg (Rat.mul_nonneg (rat_pow_nonneg (by grind) _) (rat_sq_nonneg _))
        (rat_pow_nonneg (finProd_nonneg (fun i => maxOneAbs_nonneg _)) _))
    grind
  refine ⟨h1, ?_⟩
  have hmk : 1 ≤ maxOneAbs (α k) * maxOneAbs (α k) := by
    have := maxOneAbs_ge_one (α k)
    have := rat_mul_le_mul this this (by grind) (by grind)
    grind
  have hml : 1 ≤ maxOneAbs (α l) * maxOneAbs (α l) := by
    have := maxOneAbs_ge_one (α l)
    have := rat_mul_le_mul this this (by grind) (by grind)
    grind
  have hmkl : 1 ≤ (maxOneAbs (α k) * maxOneAbs (α k)) * (maxOneAbs (α l) * maxOneAbs (α l)) := by
    have := rat_mul_le_mul hmk hml (by grind) (by grind)
    grind
  have hd0 : 0 ≤ polyDisc n a0 α := by
    unfold polyDisc
    exact Rat.mul_nonneg ha0_nonneg (pairProdSq_nonneg n α)
  have hle : polyDisc n a0 α ≤
      polyDisc n a0 α * ((maxOneAbs (α k) * maxOneAbs (α k)) * (maxOneAbs (α l) * maxOneAbs (α l))) := by
    have := rat_mul_le_mul (a := polyDisc n a0 α) (b := polyDisc n a0 α) Rat.le_refl hmkl hd0 (by grind)
    grind
  grind

/-! ### Part 4: Strict degree 2 and 3 improvements over Mahler (1964) -/

private theorem deg2_bounds :
    ∀ (a0 : Rat) (α : Fin 2 → Rat),
      polyDisc 2 a0 α ≤ ((α 0 - α 1) * (α 0 - α 1)) * (mahlerMeasure 2 a0 α) ^ 2 ∧
      3 * polyDisc 2 a0 α ≤ (2 : Rat) ^ 4 * ((α 0 - α 1) * (α 0 - α 1)) * (mahlerMeasure 2 a0 α) ^ 2 := by
  intro a0 α
  have h := (general_separation 2 (by omega) a0 α 0 1 (by omega)).2
  have h1 : polyDisc 2 a0 α ≤ ((α 0 - α 1) * (α 0 - α 1)) * (mahlerMeasure 2 a0 α) ^ 2 := by
    have h40 : (4 : Rat) ^ (2 * (2 - 1) / 2 - 1) = 1 := rfl
    have h2e : 2 * (2 - 1) = 2 := rfl
    rw [h40, h2e] at h
    grind
  refine ⟨h1, ?_⟩
  have hrhs0 : 0 ≤ ((α 0 - α 1) * (α 0 - α 1)) * (mahlerMeasure 2 a0 α) ^ 2 :=
    Rat.mul_nonneg (rat_sq_nonneg _)
      (rat_pow_nonneg (Rat.mul_nonneg (ratAbs_nonneg a0) (finProd_nonneg (fun _ => maxOneAbs_nonneg _))) 2)
  have h24 : (2 : Rat) ^ 4 = 16 := rfl
  rw [h24]
  grind

private theorem deg3_bounds :
    ∀ (a0 : Rat) (α : Fin 3 → Rat) (k l : Fin 3), k.val < l.val →
      polyDisc 3 a0 α ≤ 16 * ((α k - α l) * (α k - α l)) * (mahlerMeasure 3 a0 α) ^ 4 ∧
      3 * polyDisc 3 a0 α ≤ (3 : Rat) ^ 5 * ((α k - α l) * (α k - α l)) * (mahlerMeasure 3 a0 α) ^ 4 := by
  intro a0 α k l hkl
  have h := (general_separation 3 (by omega) a0 α k l hkl).2
  have h1 : polyDisc 3 a0 α ≤ 16 * ((α k - α l) * (α k - α l)) * (mahlerMeasure 3 a0 α) ^ 4 := by
    have h42 : (4 : Rat) ^ (3 * (3 - 1) / 2 - 1) = 16 := rfl
    have h4e : 2 * (3 - 1) = 4 := rfl
    rw [h42, h4e] at h
    exact h
  refine ⟨h1, ?_⟩
  have hrhs0 : 0 ≤ ((α k - α l) * (α k - α l)) * (mahlerMeasure 3 a0 α) ^ 4 :=
    Rat.mul_nonneg (rat_sq_nonneg _)
      (rat_pow_nonneg (Rat.mul_nonneg (ratAbs_nonneg a0) (finProd_nonneg (fun _ => maxOneAbs_nonneg _))) 4)
  have h35 : (3 : Rat) ^ 5 = 243 := rfl
  rw [h35]
  grind

/-! ### Part 5: Explicit sharpness family -/

private theorem sharpness_family :
    ∀ m : Nat, 1 ≤ m →
      let a0 : Rat := (m : Rat) * ((m : Rat) + 1)
      let α : Fin 2 → Rat := fun i => if i.val = 0 then (1 : Rat) / (m : Rat) else (1 : Rat) / ((m : Rat) + 1)
      polyDisc 2 a0 α = 1 ∧
      mahlerMeasure 2 a0 α = a0 ∧
      ratAbs (α 0 - α 1) = 1 / mahlerMeasure 2 a0 α := by
  intro m hm
  let a0 : Rat := (m : Rat) * ((m : Rat) + 1)
  let α : Fin 2 → Rat := fun i => if i.val = 0 then (1 : Rat) / (m : Rat) else (1 : Rat) / ((m : Rat) + 1)
  have hmpos : (1 : Rat) ≤ (m : Rat) := by
    exact Rat.natCast_le_natCast.mpr hm
  have hmne : (m : Rat) ≠ 0 := by grind
  have hm1ne : (m : Rat) + 1 ≠ 0 := by grind
  have ha0pos : 0 ≤ a0 := Rat.mul_nonneg (by grind) (by grind)
  have hdiff : α 0 - α 1 = 1 / a0 := by
    dsimp [α, a0]
    grind
  have hdisc : polyDisc 2 a0 α = 1 := by
    simp only [polyDisc, pairProdSq, finProd]
    have h2 : 2 * (2 - 1) = 2 := rfl
    rw [h2, Rat.pow_succ, Rat.pow_succ, Rat.pow_zero]
    have h01 : α (Fin.castSucc ⟨0, by omega⟩) - α ⟨1, by omega⟩ = 1 / a0 := hdiff
    rw [h01]
    have ha0ne : a0 ≠ 0 := by dsimp [a0]; grind
    grind
  have hle1_0 : (1 : Rat) / (m : Rat) ≤ 1 := by
    have h1 : (1 : Rat) ≤ (m : Rat) := hmpos
    have hinv : 0 < (m : Rat)⁻¹ := Rat.inv_pos.mpr (by grind)
    have := rat_mul_le_mul h1 (a := 1) (b := (m : Rat)) (c := (m : Rat)⁻¹) (d := (m : Rat)⁻¹) Rat.le_refl (by grind) (by grind)
    rw [Rat.div_def]
    have hc : (m : Rat) * (m : Rat)⁻¹ = 1 := by grind
    grind
  have hle1_1 : (1 : Rat) / ((m : Rat) + 1) ≤ 1 := by
    have h1 : (1 : Rat) ≤ (m : Rat) + 1 := by grind
    have hinv : 0 < ((m : Rat) + 1)⁻¹ := Rat.inv_pos.mpr (by grind)
    have := rat_mul_le_mul h1 (a := 1) (b := (m : Rat) + 1) (c := ((m : Rat) + 1)⁻¹) (d := ((m : Rat) + 1)⁻¹) Rat.le_refl (by grind) (by grind)
    rw [Rat.div_def]
    have hc : ((m : Rat) + 1) * ((m : Rat) + 1)⁻¹ = 1 := by grind
    grind
  have hge0_0 : 0 ≤ (1 : Rat) / (m : Rat) := by
    rw [Rat.div_def]
    exact Rat.mul_nonneg (by grind) (Rat.le_of_lt (Rat.inv_pos.mpr (by grind)))
  have hge0_1 : 0 ≤ (1 : Rat) / ((m : Rat) + 1) := by
    rw [Rat.div_def]
    exact Rat.mul_nonneg (by grind) (Rat.le_of_lt (Rat.inv_pos.mpr (by grind)))
  have hm0 : maxOneAbs (α 0) = 1 := by
    dsimp [α, maxOneAbs, ratAbs]
    split <;> split <;> grind
  have hm1 : maxOneAbs (α 1) = 1 := by
    dsimp [α, maxOneAbs, ratAbs]
    split <;> split <;> grind
  have hM : mahlerMeasure 2 a0 α = a0 := by
    simp only [mahlerMeasure, finProd]
    have habs : ratAbs a0 = a0 := by unfold ratAbs; split <;> grind
    have h0eq : (Fin.castSucc ⟨0, by omega⟩ : Fin 2) = 0 := rfl
    have h1eq : (⟨1, by omega⟩ : Fin 2) = 1 := rfl
    rw [habs, h0eq, h1eq, hm0, hm1]
    grind
  refine ⟨hdisc, hM, ?_⟩
  rw [hdiff, hM]
  have hinvpos : 0 ≤ 1 / a0 := by
    rw [Rat.div_def]
    have ha0gt : 0 < a0 := Rat.mul_pos (by grind) (by grind)
    exact Rat.mul_nonneg (by grind) (Rat.le_of_lt (Rat.inv_pos.mpr ha0gt))
  unfold ratAbs
  split <;> grind

end OMA.P_mo_338116

open OMA.S_mo_338116 OMA.P_mo_338116 in
theorem OMA.solution : type_of% @OMA.S_mo_338116.main :=
  ⟨leading_coeff_cancel, general_separation, deg2_bounds, deg3_bounds, sharpness_family⟩
