import OMAStatements.S_mo_427720

namespace OMA.P_mo_427720

open OMA.S_mo_427720

/-! ### Section 1: Finite Sums, Coordinate Vectors, Filtering, and Constructive Steinitz Exchange -/

private lemma castSucc_ne_last {n : Nat} (i : Fin n) : i.castSucc ≠ Fin.last n := by
  intro h
  have hval : i.val = n := congrArg Fin.val h
  exact Nat.ne_of_lt i.isLt hval

private lemma finSum_zero {K : Type*} [AddCommMonoid K] {n : Nat} :
    finSum (fun _ : Fin n => (0 : K)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSum, ih, add_zero]

private lemma finSum_congr {K : Type*} [AddCommMonoid K] {n : Nat}
    {f g : Fin n → K} (h : ∀ i, f i = g i) : finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

private lemma finSum_add {K : Type*} [AddCommMonoid K] {n : Nat}
    (f g : Fin n → K) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => simp only [finSum, add_zero]
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    rw [add_assoc, ← add_assoc (finSum (fun i => g i.castSucc)),
      add_comm (finSum (fun i => g i.castSucc)), add_assoc, ← add_assoc]

private lemma finSum_neg {K : Type*} [AddCommGroup K] {n : Nat}
    (f : Fin n → K) :
    - finSum f = finSum (fun i => - f i) := by
  induction n with
  | zero => simp only [finSum, neg_zero]
  | succ n ih =>
    simp only [finSum, neg_add]
    rw [ih (fun i => f i.castSucc)]

private lemma finSum_smul_left {K : Type*} [Semiring K] {n : Nat}
    (c : K) (f : Fin n → K) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction n with
  | zero => simp only [finSum, mul_zero]
  | succ n ih =>
    simp only [finSum, mul_add]
    rw [ih (fun i => f i.castSucc)]

private lemma finSum_smul_right {K : Type*} [Semiring K] {n : Nat}
    (f : Fin n → K) (c : K) :
    finSum (fun i => f i * c) = finSum f * c := by
  induction n with
  | zero => simp only [finSum, zero_mul]
  | succ n ih =>
    simp only [finSum, add_mul]
    rw [ih (fun i => f i.castSucc)]

private lemma finSum_comm {K : Type*} [AddCommMonoid K] {m n : Nat}
    (f : Fin m → Fin n → K) :
    finSum (fun i => finSum (fun j => f i j)) =
      finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero => simp only [finSum, finSum_zero]
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i j => f i.castSucc j), ← finSum_add]

private lemma finSum_ite_eq {K : Type*} [AddCommMonoid K] {n : Nat}
    (i₀ : Fin n) (f : Fin n → K) :
    finSum (fun i : Fin n => if i = i₀ then f i else 0) = f i₀ := by
  induction n with
  | zero => exact Fin.elim0 i₀
  | succ n ih =>
    simp only [finSum]
    refine Fin.lastCases ?_ (fun j => ?_) i₀
    · have h0 : finSum (fun i : Fin n => if i.castSucc = Fin.last n then f i.castSucc else 0) = 0 := by
        rw [finSum_congr (fun i => if_neg (castSucc_ne_last i))]
        exact finSum_zero
      rw [h0, zero_add, if_pos rfl]
    · have h1 : (if Fin.last n = j.castSucc then f (Fin.last n) else (0 : K)) = 0 :=
        if_neg (castSucc_ne_last j).symm
      rw [h1, add_zero]
      have h2 : finSum (fun i : Fin n => if i.castSucc = j.castSucc then f i.castSucc else 0) =
          finSum (fun i : Fin n => if i = j then f i.castSucc else 0) :=
        finSum_congr (fun i => by simp only [Fin.castSucc_inj])
      rw [h2, ih j (fun i => f i.castSucc)]

private lemma finSum_ite_eq' {K : Type*} [AddCommMonoid K] {n : Nat}
    (i₀ : Fin n) (f : Fin n → K) :
    finSum (fun i : Fin n => if i₀ = i then f i else 0) = f i₀ := by
  have h : finSum (fun i : Fin n => if i₀ = i then f i else 0) =
      finSum (fun i : Fin n => if i = i₀ then f i else 0) :=
    finSum_congr (fun i => by simp only [eq_comm])
  rw [h, finSum_ite_eq]

private lemma finSum_const_one {K : Type*} [Semiring K] {n : Nat} :
    finSum (fun _ : Fin n => (1 : K)) = (n : K) := by
  induction n with
  | zero => simp only [finSum, Nat.cast_zero]
  | succ n ih => simp only [finSum, ih, Nat.cast_succ]

private lemma finSum_bool_ite {K : Type*} [Semiring K] {n : Nat}
    (p : Fin n → Bool) :
    finSum (fun i : Fin n => if p i = true then (1 : K) else 0) = (finCount p : K) := by
  induction n with
  | zero => simp only [finSum, finCount, Nat.cast_zero]
  | succ n ih =>
    simp only [finSum, finCount, Nat.cast_add]
    rw [ih (fun i => p i.castSucc)]
    cases p (Fin.last n) <;> simp

private def skipIdx {n : Nat} (p : Fin (n + 1)) (i : Fin n) : Fin (n + 1) :=
  if i.val < p.val then i.castSucc else i.succ

private lemma exists_skipIdx_eq {n : Nat} {p j : Fin (n + 1)} (hj : j ≠ p) :
    ∃ q : Fin n, skipIdx p q = j := by
  by_cases hlt : j.val < p.val
  · refine ⟨⟨j.val, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ p.isLt)⟩, ?_⟩
    apply Fin.ext
    simp only [skipIdx, if_pos hlt, Fin.val_castSucc]
  · have hgt : p.val < j.val :=
      Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (fun heq => hj (Fin.ext heq.symm))
    have hpos : 0 < j.val := Nat.lt_of_le_of_lt (Nat.zero_le _) hgt
    refine ⟨⟨j.val - 1, Nat.sub_lt_right_of_lt_add hpos j.isLt⟩, ?_⟩
    apply Fin.ext
    have hnot : ¬ (j.val - 1 < p.val) := by
      intro hlt'
      have h1 : j.val ≤ p.val := Nat.le_of_lt_succ (by
        have h2 := Nat.add_lt_add_right hlt' 1
        rwa [Nat.sub_add_cancel hpos] at h2)
      exact Nat.not_lt_of_ge h1 hgt
    simp only [skipIdx, if_neg hnot, Fin.val_succ, Nat.sub_add_cancel hpos]

private lemma castSector_rfl {G K : Type*} {d : G → Nat} {g : G}
    (v : Fin (d g) → K) : castSector rfl v = v := rfl

private lemma castSector_castSector {G K : Type*} {d : G → Nat} {g₁ g₂ g₃ : G}
    (h₁ : g₁ = g₂) (h₂ : g₂ = g₃) (v : Fin (d g₁) → K) :
    castSector h₂ (castSector h₁ v) = castSector (h₁.trans h₂) v := by
  subst h₁; subst h₂; rfl

private lemma castSector_add {G K : Type*} [Add K] {d : G → Nat} {g₁ g₂ : G}
    (h : g₁ = g₂) (u v : Fin (d g₁) → K) :
    castSector h (addVec u v) = addVec (castSector h u) (castSector h v) := by
  subst h; rfl

private lemma castSector_smul {G K : Type*} [Mul K] {d : G → Nat} {g₁ g₂ : G}
    (h : g₁ = g₂) (c : K) (v : Fin (d g₁) → K) :
    castSector h (smulVec c v) = smulVec c (castSector h v) := by
  subst h; rfl

private lemma castSector_zero {G K : Type*} [Zero K] {d : G → Nat} {g₁ g₂ : G}
    (h : g₁ = g₂) :
    castSector (d := d) h (fun _ => (0 : K)) = (fun _ => 0) := by
  subst h; rfl

private lemma castSector_eq_iff {G K : Type*} {d : G → Nat} {g₁ g₂ : G}
    (h : g₁ = g₂) (u : Fin (d g₁) → K) (v : Fin (d g₂) → K) :
    castSector h u = v ↔ u = castSector h.symm v := by
  subst h; rfl

private lemma linear_map_zero {K : Type*} [Field K] {m n : Nat}
    (L : (Fin m → K) → (Fin n → K))
    (hsmul : ∀ c v, L (smulVec c v) = smulVec c (L v)) :
    L (fun _ => 0) = (fun _ => 0) := by
  have h0 : (fun _ : Fin m => (0 : K)) = smulVec 0 (fun _ => 0) := by
    funext _; simp only [smulVec, zero_mul]
  rw [h0, hsmul]
  funext _; simp only [smulVec, zero_mul]

private lemma linear_map_finSum {K : Type*} [Field K] {m n k : Nat}
    (L : (Fin m → K) → (Fin n → K))
    (hadd : ∀ u v, L (addVec u v) = addVec (L u) (L v))
    (hsmul : ∀ c v, L (smulVec c v) = smulVec c (L v))
    (f : Fin k → (Fin m → K)) (j : Fin n) :
    L (fun i => finSum (fun r => f r i)) j = finSum (fun r => L (f r) j) := by
  induction k with
  | zero =>
    simp only [finSum]
    rw [linear_map_zero L hsmul]
  | succ k ih =>
    have hsplit : (fun i => finSum (fun r : Fin (k + 1) => f r i)) =
        addVec (fun i => finSum (fun r : Fin k => f r.castSucc i)) (f (Fin.last k)) := by
      funext i; rfl
    rw [hsplit, hadd]
    simp only [addVec, finSum]
    rw [ih (fun r => f r.castSucc)]

private lemma linear_func_finSum {K : Type*} [Field K] {m k : Nat}
    (L : (Fin m → K) → K)
    (hadd : ∀ u v, L (addVec u v) = L u + L v)
    (hsmul : ∀ c v, L (smulVec c v) = c * L v)
    (f : Fin k → (Fin m → K)) :
    L (fun i => finSum (fun r => f r i)) = finSum (fun r => L (f r)) := by
  induction k with
  | zero =>
    simp only [finSum]
    have h0 : (fun _ : Fin m => (0 : K)) = smulVec 0 (fun _ => 0) := by
      funext _; simp only [smulVec, zero_mul]
    rw [h0, hsmul, zero_mul]
  | succ k ih =>
    have hsplit : (fun i => finSum (fun r : Fin (k + 1) => f r i)) =
        addVec (fun i => finSum (fun r : Fin k => f r.castSucc i)) (f (Fin.last k)) := by
      funext i; rfl
    rw [hsplit, hadd]
    simp only [finSum]
    rw [ih (fun r => f r.castSucc)]

private lemma vec_eq_finSum_stdBasis {K : Type*} [Semiring K] {m : Nat}
    (v : Fin m → K) :
    v = fun j => finSum (fun i : Fin m => smulVec (v i) (stdBasis i) j) := by
  funext j
  have h : finSum (fun i : Fin m => smulVec (v i) (stdBasis i) j) =
      finSum (fun i : Fin m => if j = i then v i else 0) :=
    finSum_congr (fun i => by
      simp only [smulVec, stdBasis]
      split
      · rw [mul_one]
      · rw [mul_zero])
  rw [h, finSum_ite_eq']

private lemma linear_func_expand {K : Type*} [Field K] {m : Nat}
    (L : (Fin m → K) → K)
    (hadd : ∀ u v, L (addVec u v) = L u + L v)
    (hsmul : ∀ c v, L (smulVec c v) = c * L v)
    (v : Fin m → K) :
    L v = finSum (fun i : Fin m => v i * L (stdBasis i)) := by
  conv_lhs => rw [vec_eq_finSum_stdBasis v]
  rw [linear_func_finSum L hadd hsmul]
  exact finSum_congr (fun i => by rw [hsmul])

/-- Constructively find an index where a vector is nonzero. -/
private def findNonzeroAux {K : Type*} [Zero K] [DecidableEq K] :
    ∀ {n : Nat} (v : Fin n → K), Option { i : Fin n // v i ≠ 0 }
  | 0, _ => none
  | n + 1, v =>
    if h : v (Fin.last n) = 0 then
      match findNonzeroAux (fun i : Fin n => v i.castSucc) with
      | some ⟨i, hi⟩ => some ⟨i.castSucc, hi⟩
      | none => none
    else
      some ⟨Fin.last n, h⟩

private lemma findNonzeroAux_none {K : Type*} [Zero K] [DecidableEq K] :
    ∀ {n : Nat} (v : Fin n → K), findNonzeroAux v = none → v = fun _ => 0
  | 0, _, _ => funext (fun i => Fin.elim0 i)
  | n + 1, v, h => by
    simp only [findNonzeroAux] at h
    split at h
    · rename_i hlast
      cases hrec : findNonzeroAux (fun i : Fin n => v i.castSucc) with
      | some p => rw [hrec] at h; cases h
      | none =>
        have hprev := findNonzeroAux_none (fun i : Fin n => v i.castSucc) hrec
        funext j
        refine Fin.lastCases hlast (fun i => congrFun hprev i) j
    · cases h

private def findNonzero {K : Type*} [Zero K] [DecidableEq K] {n : Nat}
    (v : Fin n → K) (hv : v ≠ fun _ => 0) : { i : Fin n // v i ≠ 0 } :=
  match h : findNonzeroAux v with
  | some p => p
  | none => False.elim (hv (findNonzeroAux_none v h))

/-- Constructive Gaussian elimination / Steinitz exchange: `k` linearly independent vectors
    in `Fin k → K` span `Fin k → K`. -/
private lemma linIndep_span_of_card_eq {K : Type*} [Field K] [DecidableEq K] :
    ∀ {k : Nat} (v : Fin k → (Fin k → K)),
      (∀ c : Fin k → K, (∀ j : Fin k, finSum (fun i => c i * v i j) = 0) → ∀ i, c i = 0) →
      ∀ w : Fin k → K, ∃ c : Fin k → K, ∀ j : Fin k, w j = finSum (fun i => c i * v i j)
  | 0, _, _, _ => ⟨fun i => Fin.elim0 i, fun j => Fin.elim0 j⟩
  | k + 1, v, hind, w => by
    have hvlast_ne : v (Fin.last k) ≠ fun _ => 0 := by
      intro h0
      have hc : (stdBasis (K := K) (Fin.last k)) (Fin.last k) = 0 :=
        hind (stdBasis (Fin.last k)) (fun j => by
          have h1 : finSum (fun i : Fin (k + 1) => stdBasis (Fin.last k) i * v i j) =
              finSum (fun i : Fin (k + 1) => if i = Fin.last k then v i j else 0) :=
            finSum_congr (fun i => by
              simp only [stdBasis]; split
              · rw [one_mul]
              · rw [zero_mul])
          rw [h1, finSum_ite_eq, congrFun h0 j]) (Fin.last k)
      simp only [stdBasis, ↓reduceIte] at hc
      exact one_ne_zero hc
    let p_pair := findNonzero (v (Fin.last k)) hvlast_ne
    let p : Fin (k + 1) := p_pair.1
    have hp : v (Fin.last k) p ≠ 0 := p_pair.2
    let α : Fin k → K := fun i => v i.castSucc p * (v (Fin.last k) p)⁻¹
    let v' : Fin k → (Fin k → K) := fun i j =>
      v i.castSucc (skipIdx p j) - α i * v (Fin.last k) (skipIdx p j)
    have hind' : ∀ c : Fin k → K, (∀ j : Fin k, finSum (fun i => c i * v' i j) = 0) → ∀ i, c i = 0 := by
      intro c hc
      let c_full : Fin (k + 1) → K :=
        Fin.lastCases (- finSum (fun i => c i * α i)) c
      have hfull : ∀ j : Fin (k + 1), finSum (fun i => c_full i * v i j) = 0 := by
        intro j
        simp only [finSum, c_full, Fin.lastCases_last, Fin.lastCases_castSucc]
        by_cases hj : j = p
        · subst hj
          have h1 : finSum (fun i : Fin k => c i * v i.castSucc p) =
              finSum (fun i : Fin k => c i * α i) * v (Fin.last k) p := by
            rw [← finSum_smul_right]
            exact finSum_congr (fun i => by
              simp only [α, mul_assoc, inv_mul_cancel₀ hp, mul_one])
          rw [h1, neg_mul, add_neg_cancel]
        · obtain ⟨q, hq⟩ := exists_skipIdx_eq hj
          subst hq
          have h0 := hc q
          have hsub : finSum (fun i : Fin k => c i * v' i q) =
              finSum (fun i : Fin k => c i * v i.castSucc (skipIdx p q)) +
              (- finSum (fun i : Fin k => c i * α i)) * v (Fin.last k) (skipIdx p q) := by
            rw [neg_mul, ← finSum_smul_right, finSum_neg, ← finSum_add]
            exact finSum_congr (fun i => by
              simp only [v', sub_eq_add_neg, mul_add, mul_neg, mul_assoc])
          rw [← hsub, h0]
      intro i
      have hi := hind c_full hfull i.castSucc
      simpa only [c_full, Fin.lastCases_castSucc] using hi
    let β : K := w p * (v (Fin.last k) p)⁻¹
    let w' : Fin k → K := fun j => w (skipIdx p j) - β * v (Fin.last k) (skipIdx p j)
    obtain ⟨c', hc'⟩ := linIndep_span_of_card_eq v' hind' w'
    let c_last : K := β - finSum (fun i => c' i * α i)
    refine ⟨Fin.lastCases c_last c', fun j => ?_⟩
    simp only [finSum, Fin.lastCases_last, Fin.lastCases_castSucc]
    by_cases hj : j = p
    · subst hj
      have h1 : finSum (fun i : Fin k => c' i * v i.castSucc p) =
          finSum (fun i : Fin k => c' i * α i) * v (Fin.last k) p := by
        rw [← finSum_smul_right]
        exact finSum_congr (fun i => by
          simp only [α, mul_assoc, inv_mul_cancel₀ hp, mul_one])
      rw [h1, show c_last * v (Fin.last k) p =
          β * v (Fin.last k) p - finSum (fun i : Fin k => c' i * α i) * v (Fin.last k) p by
        simp only [c_last, sub_mul]]
      rw [add_sub_cancel, show β * v (Fin.last k) p = w p by
        simp only [β, mul_assoc, inv_mul_cancel₀ hp, mul_one]]
    · obtain ⟨q, hq⟩ := exists_skipIdx_eq hj
      subst hq
      have hq' := hc' q
      have h2 : finSum (fun i : Fin k => c' i * v' i q) =
          finSum (fun i : Fin k => c' i * v i.castSucc (skipIdx p q)) -
          finSum (fun i : Fin k => c' i * α i) * v (Fin.last k) (skipIdx p q) := by
        rw [sub_eq_add_neg, ← finSum_smul_right, finSum_neg, ← finSum_add]
        exact finSum_congr (fun i => by
          simp only [v', sub_eq_add_neg, mul_add, mul_neg, mul_assoc])
      rw [h2] at hq'
      have h3 : w (skipIdx p q) = w' q + β * v (Fin.last k) (skipIdx p q) := by
        simp only [w', sub_add_cancel]
      rw [h3, hq', show c_last * v (Fin.last k) (skipIdx p q) =
          β * v (Fin.last k) (skipIdx p q) -
          finSum (fun i : Fin k => c' i * α i) * v (Fin.last k) (skipIdx p q) by
        simp only [c_last, sub_mul]]
      rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc, add_comm (-_), ← add_assoc]

private lemma eqRec_fin_inj {a b : Nat} (h : a = b) {x y : Fin a} :
    (h ▸ x : Fin b) = (h ▸ y) ↔ x = y := by
  subst h; rfl

private lemma eqRec_fin_cancel {a b : Nat} (h : a = b) (k : Fin b) :
    (h ▸ (h.symm ▸ k : Fin a) : Fin b) = k := by
  subst h; rfl

/-- Constructive order-preserving bijection `Fin (finCount p) ≃ {x : Fin n // p x = true}`. -/
private def finFilterTo : ∀ {n : Nat} (p : Fin n → Bool),
    Fin (finCount p) → { x : Fin n // p x = true }
  | 0, _, i => Fin.elim0 i
  | n + 1, p, i =>
    if hp : p (Fin.last n) = true then
      let i' : Fin (finCount (fun j : Fin n => p j.castSucc) + 1) :=
        (by simp only [finCount, hp, ↓reduceIte] :
          finCount p = finCount (fun j : Fin n => p j.castSucc) + 1) ▸ i
      Fin.lastCases ⟨Fin.last n, hp⟩
        (fun k =>
          let r := finFilterTo (fun j : Fin n => p j.castSucc) k
          ⟨r.1.castSucc, r.2⟩) i'
    else
      let i' : Fin (finCount (fun j : Fin n => p j.castSucc)) :=
        (by simp only [finCount, if_neg hp, Nat.add_zero] :
          finCount p = finCount (fun j : Fin n => p j.castSucc)) ▸ i
      let r := finFilterTo (fun j : Fin n => p j.castSucc) i'
      ⟨r.1.castSucc, r.2⟩

private lemma finFilterTo_inj : ∀ {n : Nat} (p : Fin n → Bool) {i j : Fin (finCount p)},
    (finFilterTo p i).1 = (finFilterTo p j).1 → i = j
  | 0, _, i, _, _ => Fin.elim0 i
  | n + 1, p, i, j, hij => by
    simp only [finFilterTo] at hij
    split at hij
    · rename_i hp
      have heq : finCount p = finCount (fun k : Fin n => p k.castSucc) + 1 :=
        by simp only [finCount, hp, ↓reduceIte]
      have hsub : ∀ x y : Fin (finCount (fun k : Fin n => p k.castSucc) + 1),
          (Fin.lastCases (motive := fun _ => {z : Fin (n + 1) // p z = true}) ⟨Fin.last n, hp⟩
            (fun k => let r := finFilterTo (fun j => p j.castSucc) k; ⟨r.1.castSucc, r.2⟩) x).1 =
          (Fin.lastCases (motive := fun _ => {z : Fin (n + 1) // p z = true}) ⟨Fin.last n, hp⟩
            (fun k => let r := finFilterTo (fun j => p j.castSucc) k; ⟨r.1.castSucc, r.2⟩) y).1 →
          x = y := by
        intro x y
        induction x using Fin.lastCases with
        | last =>
          induction y using Fin.lastCases with
          | last => intro _; rfl
          | cast b =>
            intro h
            simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at h
            exact False.elim ((castSucc_ne_last _).symm h)
        | cast a =>
          induction y using Fin.lastCases with
          | last =>
            intro h
            simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at h
            exact False.elim (castSucc_ne_last _ h)
          | cast b =>
            intro h
            simp only [Fin.lastCases_castSucc] at h
            have hab := finFilterTo_inj (fun k : Fin n => p k.castSucc) (Fin.castSucc_inj.mp h)
            rw [hab]
      exact (eqRec_fin_inj heq).mp (hsub (heq ▸ i) (heq ▸ j) hij)
    · rename_i hp
      have heq : finCount p = finCount (fun k : Fin n => p k.castSucc) :=
        by simp only [finCount, if_neg hp, Nat.add_zero]
      have hij' := finFilterTo_inj (fun k : Fin n => p k.castSucc) (Fin.castSucc_inj.mp hij)
      exact (eqRec_fin_inj heq).mp hij'

private def finFilterInv : ∀ {n : Nat} (p : Fin n → Bool),
    { x : Fin n // p x = true } → Fin (finCount p)
  | 0, _, ⟨x, _⟩ => Fin.elim0 x
  | n + 1, p, ⟨x, hx⟩ =>
    Fin.lastCases
      (fun hx' : p (Fin.last n) = true =>
        (by simp only [finCount, hx', ↓reduceIte] :
          finCount p = finCount (fun j : Fin n => p j.castSucc) + 1).symm ▸
          Fin.last (finCount (fun j : Fin n => p j.castSucc)))
      (fun y (hy : p y.castSucc = true) =>
        if hp : p (Fin.last n) = true then
          (by simp only [finCount, hp, ↓reduceIte] :
            finCount p = finCount (fun j : Fin n => p j.castSucc) + 1).symm ▸
            (finFilterInv (fun j : Fin n => p j.castSucc) ⟨y, hy⟩).castSucc
        else
          (by simp only [finCount, if_neg hp, Nat.add_zero] :
            finCount p = finCount (fun j : Fin n => p j.castSucc)).symm ▸
            finFilterInv (fun j : Fin n => p j.castSucc) ⟨y, hy⟩)
      x hx

private lemma finFilterTo_finFilterInv : ∀ {n : Nat} (p : Fin n → Bool)
    (x : { y : Fin n // p y = true }),
    finFilterTo p (finFilterInv p x) = x
  | 0, _, ⟨x, _⟩ => Fin.elim0 x
  | n + 1, p, ⟨x, hx⟩ => by
    refine Fin.lastCases ?_ (fun y => ?_) x hx
    · intro hx'
      simp only [finFilterInv, Fin.lastCases_last, finFilterTo, dif_pos hx',
        eqRec_fin_cancel, Fin.lastCases_last]
    · intro hy
      simp only [finFilterInv, Fin.lastCases_castSucc]
      by_cases hp : p (Fin.last n) = true
      · simp only [dif_pos hp, finFilterTo, eqRec_fin_cancel, Fin.lastCases_castSucc]
        have ih := finFilterTo_finFilterInv (fun j : Fin n => p j.castSucc) ⟨y, hy⟩
        exact Subtype.ext (congrArg Fin.castSucc (congrArg Subtype.val ih))
      · simp only [dif_neg hp, finFilterTo, eqRec_fin_cancel]
        have ih := finFilterTo_finFilterInv (fun j : Fin n => p j.castSucc) ⟨y, hy⟩
        exact Subtype.ext (congrArg Fin.castSucc (congrArg Subtype.val ih))

private lemma finFilterInv_finFilterTo {n : Nat} (p : Fin n → Bool) (i : Fin (finCount p)) :
    finFilterInv p (finFilterTo p i) = i :=
  finFilterTo_inj p (congrArg Subtype.val (finFilterTo_finFilterInv p (finFilterTo p i)))

/-! ### Section 2: Part 1 — Structure and Dimension Theorem -/

private lemma mul_zero_left {G K : Type*} [Group G] [Field K]
    (A : CrossedGAlgebra G K) (g h : G) (b : Fin (A.d h) → K) :
    A.mul g h (fun _ => 0) b = fun _ => 0 :=
  linear_map_zero (fun a => A.mul g h a b) (fun c a => A.mul_smul_left g h c a b)

private lemma mul_zero_right {G K : Type*} [Group G] [Field K]
    (A : CrossedGAlgebra G K) (g h : G) (a : Fin (A.d g) → K) :
    A.mul g h a (fun _ => 0) = fun _ => 0 :=
  linear_map_zero (fun b => A.mul g h a b) (fun c b => A.mul_smul_right g h c a b)

private lemma mul_castSector_left {G K : Type*} [Group G] [Field K]
    (A : CrossedGAlgebra G K) {g₁ g₂ : G} (hg : g₁ = g₂) (h : G)
    (a : Fin (A.d g₁) → K) (b : Fin (A.d h) → K) :
    A.mul g₂ h (castSector hg a) b =
      castSector (congrArg (· * h) hg) (A.mul g₁ h a b) := by
  subst hg; rfl

private lemma mul_castSector_right {G K : Type*} [Group G] [Field K]
    (A : CrossedGAlgebra G K) (g : G) {h₁ h₂ : G} (hh : h₁ = h₂)
    (a : Fin (A.d g) → K) (b : Fin (A.d h₁) → K) :
    A.mul g h₂ a (castSector hh b) =
      castSector (congrArg (g * ·) hh) (A.mul g h₁ a b) := by
  subst hh; rfl

private lemma rho_castSector {G K : Type*} [Group G] [Field K]
    (A : CrossedGAlgebra G K) {h₁ h₂ : G} (hh : h₁ = h₂) (g : G)
    (a : Fin (A.d h₁) → K) :
    A.rho h₂ g (castSector hh a) =
      castSector (congrArg (fun x => g⁻¹ * x * g) hh) (A.rho h₁ g a) := by
  subst hh; rfl

private lemma rho_eq_arg {G K : Type*} [Group G] [Field K]
    (A : CrossedGAlgebra G K) (h : G) {g₁ g₂ : G} (hg : g₁ = g₂)
    (a : Fin (A.d h) → K) :
    A.rho h g₁ a = castSector (congrArg (fun z => z⁻¹ * h * z) hg.symm) (A.rho h g₂ a) := by
  subst hg; rfl

private def vecEqDec {K : Type*} [DecidableEq K] :
    ∀ {m : Nat} (u v : Fin m → K), Decidable (u = v)
  | 0, _, _ => isTrue (funext (fun i => Fin.elim0 i))
  | m + 1, u, v =>
    match vecEqDec (fun i : Fin m => u i.castSucc) (fun i : Fin m => v i.castSucc) with
    | isFalse hne => isFalse (fun heq => hne (funext (fun i => congrFun heq i.castSucc)))
    | isTrue heq =>
      if hl : u (Fin.last m) = v (Fin.last m) then
        isTrue (funext (Fin.lastCases hl (fun i => congrFun heq i)))
      else
        isFalse (fun h => hl (congrFun h (Fin.last m)))

private lemma idem_mul_comb {G K : Type*} [Group G] [Field K]
    {A : CrossedGAlgebra G K} {n : Nat} (S : SplitSemisimpleIdempotents A n)
    (x : Fin n) (c : Fin n → K) :
    castSector (mul_one (1 : G))
      (A.mul 1 1 (S.idem x) (fun i => finSum (fun y => c y * S.idem y i))) =
      smulVec (c x) (S.idem x) := by
  funext j
  have hlin := linear_map_finSum
    (fun b => castSector (mul_one (1 : G)) (A.mul 1 1 (S.idem x) b))
    (fun u v => by rw [A.mul_add_right, castSector_add])
    (fun r v => by rw [A.mul_smul_right, castSector_smul])
    (fun y => smulVec (c y) (S.idem y)) j
  simp only [smulVec] at hlin
  rw [hlin]
  have h1 : finSum (fun y => castSector (mul_one (1 : G))
      (A.mul 1 1 (S.idem x) (smulVec (c y) (S.idem y))) j) =
      finSum (fun y => if x = y then c y * S.idem x j else 0) :=
    finSum_congr (fun y => by
      rw [A.mul_smul_right, castSector_smul, S.idem_mul x y]
      simp only [smulVec]
      split
      · rfl
      · rw [mul_zero])
  rw [h1, finSum_ite_eq']
  rfl

private lemma idem_linIndep {G K : Type*} [Group G] [Field K]
    {A : CrossedGAlgebra G K} {n : Nat} (S : SplitSemisimpleIdempotents A n)
    (c : Fin n → K)
    (hc : ∀ i : Fin (A.d 1), finSum (fun y : Fin n => c y * S.idem y i) = 0) :
    ∀ x : Fin n, c x = 0 := by
  intro x
  have h0 : (fun i => finSum (fun y : Fin n => c y * S.idem y i)) = fun _ => 0 :=
    funext hc
  have hm := idem_mul_comb S x c
  rw [h0, mul_zero_right, castSector_zero] at hm
  by_contra hne
  apply S.idem_nonzero x
  funext i
  have hi : c x * S.idem x i = 0 := (congrFun hm i).symm
  exact (mul_eq_zero.mp hi).resolve_left hne

private lemma idem_inj {G K : Type*} [Group G] [Field K]
    {A : CrossedGAlgebra G K} {n : Nat} (S : SplitSemisimpleIdempotents A n)
    {x y : Fin n} (h : S.idem x = S.idem y) : x = y := by
  by_contra hne
  have hm := S.idem_mul x y
  rw [if_neg hne, ← h, S.idem_mul x x, if_pos rfl] at hm
  exact S.idem_nonzero x hm

private lemma idem_eps_ne_zero {G K : Type*} [Group G] [Field K]
    {A : CrossedGAlgebra G K} {n : Nat} (S : SplitSemisimpleIdempotents A n)
    (x : Fin n) : A.eps (S.idem x) ≠ 0 := by
  intro heps
  apply S.idem_nonzero x
  funext i
  rw [← A.snake_left 1 (S.idem x) i]
  have hzero : ∀ k : Fin (A.d 1⁻¹),
      A.eps (castSector (mul_inv_cancel (1 : G)) (A.mul 1 1⁻¹ (S.idem x) (stdBasis k))) = 0 := by
    intro k
    have hinv : (1 : G)⁻¹ = 1 := inv_one
    obtain ⟨c, hc⟩ := S.idem_span (castSector hinv (stdBasis k))
    have hmul : castSector (mul_inv_cancel (1 : G)) (A.mul 1 1⁻¹ (S.idem x) (stdBasis k)) =
        castSector (mul_one (1 : G)) (A.mul 1 1 (S.idem x) (castSector hinv (stdBasis k))) := by
      rw [mul_castSector_right, castSector_castSector]
    rw [hmul, show castSector hinv (stdBasis k) = fun j => finSum (fun y => c y * S.idem y j) from funext hc,
      idem_mul_comb S x c, A.eps_smul, heps, mul_zero]
  rw [finSum_congr (fun k => by rw [hzero k, mul_zero]), finSum_zero]

private lemma rho_one_inv_cancel {G K : Type*} [Group G] [Field K]
    (A : CrossedGAlgebra G K) (g : G) (v : Fin (A.d 1) → K) :
    castSector (by simp : (g⁻¹)⁻¹ * (1 : G) * g⁻¹ = 1)
      (A.rho 1 g⁻¹ (castSector (by simp : g⁻¹ * (1 : G) * g = 1) (A.rho 1 g v))) = v := by
  rw [rho_castSector, castSector_castSector]
  have hmul := A.rho_mul 1 g g⁻¹ v
  have h1 : castSector (by simp : (g * g⁻¹)⁻¹ * (1 : G) * (g * g⁻¹) = 1)
      (A.rho 1 (g * g⁻¹) v) = v := by
    have hgg : g * g⁻¹ = 1 := mul_inv_cancel g
    have hstep := rho_eq_arg A 1 hgg v
    rw [hstep, castSector_castSector]
    exact A.rho_one 1 v
  rw [← hmul, castSector_castSector] at h1
  exact h1

private lemma rho_one_idem_exists_unique {G K : Type*} [Group G] [Field K]
    {A : CrossedGAlgebra G K} {n : Nat} (S : SplitSemisimpleIdempotents A n)
    (g : G) (x : Fin n) :
    ∃ y : Fin n, castSector (by simp : g⁻¹ * (1 : G) * g = 1) (A.rho 1 g (S.idem x)) = S.idem y := by
  let q : Fin (A.d 1) → K :=
    castSector (by simp : g⁻¹ * (1 : G) * g = 1) (A.rho 1 g (S.idem x))
  have hq_idem : castSector (mul_one (1 : G)) (A.mul 1 1 q q) = q := by
    simp only [q]
    rw [mul_castSector_left, mul_castSector_right, castSector_castSector, castSector_castSector]
    have hpm := A.rho_preserves_mul 1 1 g (S.idem x) (S.idem x)
    have h2 : castSector (by simp : (g⁻¹ * (1 : G) * g) * (g⁻¹ * (1 : G) * g) = 1)
        (A.mul (g⁻¹ * 1 * g) (g⁻¹ * 1 * g) (A.rho 1 g (S.idem x)) (A.rho 1 g (S.idem x))) =
        castSector (by simp : g⁻¹ * ((1 : G) * 1) * g = 1)
          (A.rho (1 * 1) g (A.mul 1 1 (S.idem x) (S.idem x))) := by
      rw [← hpm, castSector_castSector]
    rw [h2]
    have hx := S.idem_mul x x
    rw [if_pos rfl] at hx
    have h3 : A.mul 1 1 (S.idem x) (S.idem x) = castSector (mul_one (1 : G)).symm (S.idem x) :=
      (castSector_eq_iff _ _ _).mp hx
    rw [h3, rho_castSector, castSector_castSector]
  have hq_ne : q ≠ fun _ => 0 := by
    intro h0
    have he := A.rho_preserves_eps g (S.idem x)
    change A.eps q = A.eps (S.idem x) at he
    rw [h0] at he
    have he0 : A.eps (fun _ => 0) = 0 := by
      have h0' : (fun _ : Fin (A.d 1) => (0 : K)) = smulVec 0 (fun _ => 0) := by
        funext _; simp only [smulVec, zero_mul]
      rw [h0', A.eps_smul, zero_mul]
    rw [he0] at he
    exact idem_eps_ne_zero S x he.symm
  obtain ⟨c, hc⟩ := S.idem_span q
  have hc_vec : q = fun i => finSum (fun y => c y * S.idem y i) := funext hc
  have hc_idem : ∀ y : Fin n, c y * c y = c y := by
    intro y
    have h1 : castSector (mul_one (1 : G)) (A.mul 1 1 (S.idem y) q) = smulVec (c y) (S.idem y) := by
      rw [hc_vec]; exact idem_mul_comb S y c
    have h2 : castSector (mul_one (1 : G)) (A.mul 1 1 (S.idem y) (castSector (mul_one (1 : G)) (A.mul 1 1 q q))) =
        smulVec (c y * c y) (S.idem y) := by
      rw [mul_castSector_right, castSector_castSector, ← A.mul_assoc 1 1 1 (S.idem y) q q,
        castSector_castSector]
      have h3 : castSector (mul_one (1 : G)) (A.mul 1 1 (castSector (mul_one (1 : G)) (A.mul 1 1 (S.idem y) q)) q) =
          castSector (by simp : ((1 : G) * 1) * 1 = 1) (A.mul (1 * 1) 1 (A.mul 1 1 (S.idem y) q) q) := by
        rw [mul_castSector_left, castSector_castSector]
      rw [← h3, h1, A.mul_smul_left, castSector_smul, h1]
      funext i; simp only [smulVec, mul_assoc]
    rw [hq_idem, h1] at h2
    have hdiff : ∀ i, (c y * c y - c y) * S.idem y i = 0 := by
      intro i
      have hi := congrFun h2 i
      simp only [smulVec] at hi
      rw [sub_mul, hi, sub_self]
    by_contra hne
    apply S.idem_nonzero y
    funext i
    exact (mul_eq_zero.mp (hdiff i)).resolve_left (sub_ne_zero.mpr hne)
  have hex : ∃ y : Fin n, c y = 1 := by
    by_contra hnone
    apply hq_ne
    rw [hc_vec]
    funext i
    have hall : ∀ y : Fin n, c y = 0 := by
      intro y
      have hcy := hc_idem y
      have hfac : c y * (c y - 1) = 0 := by rw [mul_sub, mul_one, hcy, sub_self]
      rcases mul_eq_zero.mp hfac with h0 | h1
      · exact h0
      · exact False.elim (hnone ⟨y, sub_eq_zero.mp h1⟩)
    rw [finSum_congr (fun y => by rw [hall y, zero_mul]), finSum_zero]
  obtain ⟨y, hy⟩ := hex
  have hcy_unique : ∀ z : Fin n, c z = if z = y then 1 else 0 := by
    intro z
    by_cases hzy : z = y
    · subst hzy; rw [if_pos rfl, hy]
    · rw [if_neg hzy]
      by_contra hcz0
      have hcz1 : c z = 1 := by
        have hfac : c z * (c z - 1) = 0 := by rw [mul_sub, mul_one, hc_idem z, sub_self]
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hcz0)
      -- Both idem y and idem z satisfy q * idem = idem, so ρ_{g⁻¹} maps both to idem x!
      have hmap : ∀ u : Fin n, c u = 1 →
          castSector (by simp : (g⁻¹)⁻¹ * (1 : G) * g⁻¹ = 1) (A.rho 1 g⁻¹ (S.idem u)) = S.idem x := by
        intro u hcu
        let e : Fin (A.d 1) → K :=
          castSector (by simp : (g⁻¹)⁻¹ * (1 : G) * g⁻¹ = 1) (A.rho 1 g⁻¹ (S.idem u))
        have hqu : castSector (mul_one (1 : G)) (A.mul 1 1 (S.idem u) q) = S.idem u := by
          rw [hc_vec, idem_mul_comb S u c, hcu]
          funext i; simp only [smulVec, one_mul]
        have hxe : castSector (mul_one (1 : G)) (A.mul 1 1 e (S.idem x)) = e := by
          have hpm := A.rho_preserves_mul 1 1 g⁻¹ (S.idem u) q
          have hl : castSector (mul_one (1 : G)) (A.mul 1 1 e (S.idem x)) =
              castSector (by simp : ((g⁻¹)⁻¹ * (1 : G) * g⁻¹) * ((g⁻¹)⁻¹ * (1 : G) * g⁻¹) = 1)
                (A.mul ((g⁻¹)⁻¹ * 1 * g⁻¹) ((g⁻¹)⁻¹ * 1 * g⁻¹) (A.rho 1 g⁻¹ (S.idem u)) (A.rho 1 g⁻¹ q)) := by
            have hqinv : castSector (by simp : (g⁻¹)⁻¹ * (1 : G) * g⁻¹ = 1) (A.rho 1 g⁻¹ q) = S.idem x :=
              rho_one_inv_cancel A g (S.idem x)
            rw [← hqinv, mul_castSector_left, mul_castSector_right, castSector_castSector, castSector_castSector]
          rw [hl, show castSector (by simp : ((g⁻¹)⁻¹ * (1 : G) * g⁻¹) * ((g⁻¹)⁻¹ * (1 : G) * g⁻¹) = 1)
                (A.mul ((g⁻¹)⁻¹ * 1 * g⁻¹) ((g⁻¹)⁻¹ * 1 * g⁻¹) (A.rho 1 g⁻¹ (S.idem u)) (A.rho 1 g⁻¹ q)) =
              castSector (by simp : (g⁻¹)⁻¹ * ((1 : G) * 1) * g⁻¹ = 1)
                (A.rho (1 * 1) g⁻¹ (A.mul 1 1 (S.idem u) q)) by rw [← hpm, castSector_castSector]]
          have hqu' : A.mul 1 1 (S.idem u) q = castSector (mul_one (1 : G)).symm (S.idem u) :=
            (castSector_eq_iff _ _ _).mp hqu
          rw [hqu', rho_castSector, castSector_castSector]
        -- Since e * idem x = e and V_1 is commutative, idem x * e = e, so e = d • idem x!
        obtain ⟨d, hd⟩ := S.idem_span e
        have he_comm : castSector (mul_one (1 : G)) (A.mul 1 1 (S.idem x) e) = e := by
          have hgc := A.graded_comm 1 1 e (S.idem x)
          have hr := A.rho_one 1 e
          have hr' : A.rho 1 1 e = castSector (by simp : (1 : G) = (1 : G)⁻¹ * 1 * 1) e :=
            (castSector_eq_iff _ _ _).mp hr
          rw [hr', mul_castSector_right] at hgc
          have h4 : castSector (mul_one (1 : G)) (A.mul 1 1 (S.idem x) e) =
              castSector (mul_one (1 : G)) (A.mul 1 1 e (S.idem x)) := by
            have h5 := congrArg (castSector (by simp : (1 : G) * ((1 : G)⁻¹ * 1 * 1) = 1)) hgc.symm
            rw [castSector_castSector, castSector_castSector] at h5
            exact h5
          rw [h4, hxe]
        have he_smul : e = smulVec (d x) (S.idem x) := by
          rw [← he_comm, show e = fun i => finSum (fun w => d w * S.idem w i) from funext hd]
          exact idem_mul_comb S x d
        have hdx_ne : d x ≠ 0 := by
          intro h0
          have he0 : A.eps e = 0 := by
            rw [he_smul, h0, A.eps_smul, zero_mul]
          have heu : A.eps e = A.eps (S.idem u) := A.rho_preserves_eps g⁻¹ (S.idem u)
          rw [he0] at heu
          exact idem_eps_ne_zero S u heu.symm
        have he_idem : castSector (mul_one (1 : G)) (A.mul 1 1 e e) = e := by
          have hpm := A.rho_preserves_mul 1 1 g⁻¹ (S.idem u) (S.idem u)
          simp only [e]
          rw [mul_castSector_left, mul_castSector_right, castSector_castSector, castSector_castSector]
          rw [show castSector (by simp : ((g⁻¹)⁻¹ * (1 : G) * g⁻¹) * ((g⁻¹)⁻¹ * (1 : G) * g⁻¹) = 1)
                (A.mul ((g⁻¹)⁻¹ * 1 * g⁻¹) ((g⁻¹)⁻¹ * 1 * g⁻¹) (A.rho 1 g⁻¹ (S.idem u)) (A.rho 1 g⁻¹ (S.idem u))) =
              castSector (by simp : (g⁻¹)⁻¹ * ((1 : G) * 1) * g⁻¹ = 1)
                (A.rho (1 * 1) g⁻¹ (A.mul 1 1 (S.idem u) (S.idem u))) by rw [← hpm, castSector_castSector]]
          have huu : A.mul 1 1 (S.idem u) (S.idem u) = castSector (mul_one (1 : G)).symm (S.idem u) :=
            (castSector_eq_iff _ _ _).mp (by rw [S.idem_mul u u, if_pos rfl])
          rw [huu, rho_castSector, castSector_castSector]
        rw [he_smul, A.mul_smul_left, A.mul_smul_right, castSector_smul, castSector_smul,
          S.idem_mul x x, if_pos rfl] at he_idem
        have hdx1 : d x = 1 := by
          by_contra hne1
          apply S.idem_nonzero x
          funext i
          have hi := congrFun he_idem i
          simp only [smulVec] at hi
          have hsub : (d x * d x - d x) * S.idem x i = 0 := by
            rw [sub_mul, mul_assoc, hi, sub_self]
          have hfac : d x * d x - d x ≠ 0 := by
            intro h0
            have h1 : d x * (d x - 1) = 0 := by rw [mul_sub, mul_one]; exact h0
            exact hne1 (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hdx_ne))
          exact (mul_eq_zero.mp hsub).resolve_left hfac
        change e = S.idem x
        rw [he_smul, hdx1]
        funext i; simp only [smulVec, one_mul]
      have hyx := hmap y hy
      have hzx := hmap z hcz1
      have heq_e := hyx.trans hzx.symm
      have hinv := congrArg (fun v => castSector (by simp : g⁻¹ * (1 : G) * g = 1) (A.rho 1 g v)) heq_e
      have hcan : ∀ u : Fin n,
          castSector (by simp : g⁻¹ * (1 : G) * g = 1)
            (A.rho 1 g (castSector (by simp : (g⁻¹)⁻¹ * (1 : G) * g⁻¹ = 1) (A.rho 1 g⁻¹ (S.idem u)))) =
          S.idem u := by
        intro u
        have hr := rho_one_inv_cancel A g⁻¹ (S.idem u)
        rw [rho_eq_arg A 1 (inv_inv g) _, castSector_castSector] at hr
        exact hr
      rw [hcan y, hcan z] at hinv
      exact hzy (idem_inj S hinv).symm
  refine ⟨y, ?_⟩
  change q = S.idem y
  rw [hc_vec]
  funext i
  have hf : finSum (fun z => c z * S.idem z i) = finSum (fun z => if z = y then S.idem z i else 0) :=
    finSum_congr (fun z => by rw [hcy_unique z]; by_cases hz : z = y <;> simp [hz])
  rw [hf]
  exact finSum_ite_eq y (fun z => S.idem z i)

/-- Constructively find `y : Fin n` such that `S.idem y = v`, if one exists. -/
private def findIdemAux {G K : Type*} [Group G] [Field K] [DecidableEq K]
    {A : CrossedGAlgebra G K} {n : Nat} (S : SplitSemisimpleIdempotents A n)
    (v : Fin (A.d 1) → K) : ∀ {m : Nat}, (Fin m → Fin n) → Option { y : Fin n // v = S.idem y }
  | 0, _ => none
  | m + 1, f =>
    match vecEqDec v (S.idem (f (Fin.last m))) with
    | isTrue h =>
      some ⟨f (Fin.last m), h⟩
    | isFalse _ =>
      findIdemAux S v (fun i : Fin m => f i.castSucc)

private lemma findIdemAux_none {G K : Type*} [Group G] [Field K] [DecidableEq K]
    {A : CrossedGAlgebra G K} {n : Nat} (S : SplitSemisimpleIdempotents A n)
    (v : Fin (A.d 1) → K) :
    ∀ {m : Nat} (f : Fin m → Fin n), findIdemAux S v f = none → ∀ i : Fin m, v ≠ S.idem (f i)
  | 0, _, _, i => Fin.elim0 i
  | m + 1, f, h, i => by
    simp only [findIdemAux] at h
    cases hdec : vecEqDec v (S.idem (f (Fin.last m))) with
    | isTrue heq => rw [hdec] at h; cases h
    | isFalse hne =>
      rw [hdec] at h
      refine Fin.lastCases hne (fun j => findIdemAux_none S v (fun k => f k.castSucc) h j) i

private def findIdem {G K : Type*} [Group G] [Field K] [DecidableEq K]
    {A : CrossedGAlgebra G K} {n : Nat} (S : SplitSemisimpleIdempotents A n)
    (v : Fin (A.d 1) → K) (hex : ∃ y : Fin n, v = S.idem y) :
    { y : Fin n // v = S.idem y } :=
  match h : findIdemAux S v id with
  | some p => p
  | none =>
    False.elim (by
      obtain ⟨y, hy⟩ := hex
      exact findIdemAux_none S v id h y hy)

/-- Proof of Part 1: Structure and dimension theorem for split semisimple crossed `G`-algebras. -/
private lemma part1_structure_theorem
    (G K : Type) [Group G] [DecidableEq G] [Field K] [DecidableEq K]
    (hchar : CharZeroProp K)
    (A : CrossedGAlgebra G K) (n : Nat) (S : SplitSemisimpleIdempotents A n) :
    ∃ X : FinGSet G n,
      (∀ g x, castSector (by simp : g⁻¹ * (1 : G) * g = 1)
        (A.rho 1 g (S.idem x)) = S.idem (X.act g⁻¹ x)) ∧
      (∀ x, A.eps (S.idem x) ≠ 0) ∧
      (∀ g x, A.eps (S.idem (X.act g x)) = A.eps (S.idem x)) ∧
      (∀ g, A.d g = finCount (fun x => decide (X.act g x = x))) ∧
      (∀ g x, X.act g x ≠ x → ∀ v : Fin (A.d g) → K,
        castSector (one_mul g) (A.mul 1 g (S.idem x) v) = fun _ => 0) ∧
      (∀ g x, X.act g x = x →
        ∃ v : Fin (A.d g) → K,
          v ≠ (fun _ => 0) ∧
          castSector (one_mul g) (A.mul 1 g (S.idem x) v) = v ∧
          ∀ w : Fin (A.d g) → K,
            castSector (one_mul g) (A.mul 1 g (S.idem x) w) = w →
            ∃ c : K, w = smulVec c v) := by
  let actFun : G → Fin n → Fin n := fun g x =>
    (findIdem S (castSector (by simp : (g⁻¹)⁻¹ * (1 : G) * g⁻¹ = 1) (A.rho 1 g⁻¹ (S.idem x)))
      (rho_one_idem_exists_unique S g⁻¹ x)).1
  have hact_spec : ∀ g x,
      castSector (by simp : (g⁻¹)⁻¹ * (1 : G) * g⁻¹ = 1) (A.rho 1 g⁻¹ (S.idem x)) =
        S.idem (actFun g x) := fun g x =>
    (findIdem S (castSector (by simp : (g⁻¹)⁻¹ * (1 : G) * g⁻¹ = 1) (A.rho 1 g⁻¹ (S.idem x)))
      (rho_one_idem_exists_unique S g⁻¹ x)).2
  have hrho_act : ∀ g x,
      castSector (by simp : g⁻¹ * (1 : G) * g = 1) (A.rho 1 g (S.idem x)) =
        S.idem (actFun g⁻¹ x) := by
    intro g x
    have h := hact_spec g⁻¹ x
    rw [rho_eq_arg A 1 (inv_inv g) _, castSector_castSector] at h
    exact h
  let X : FinGSet G n := {
    act := actFun
    one_act := fun x => by
      apply idem_inj S
      rw [← hact_spec 1 x]
      have h2 := rho_eq_arg A 1 (inv_one (G := G)) (S.idem x)
      rw [h2, castSector_castSector]
      exact A.rho_one 1 (S.idem x)
    mul_act := fun g h x => by
      apply idem_inj S
      rw [← hact_spec (g * h) x, ← hact_spec g (actFun h x), ← hact_spec h x,
        rho_castSector, castSector_castSector]
      have hm := A.rho_mul 1 h⁻¹ g⁻¹ (S.idem x)
      have h3 : castSector (by simp : ((g * h)⁻¹)⁻¹ * (1 : G) * (g * h)⁻¹ = 1)
            (A.rho 1 (g * h)⁻¹ (S.idem x)) =
          castSector (by simp : (h⁻¹ * g⁻¹)⁻¹ * (1 : G) * (h⁻¹ * g⁻¹) = 1)
            (A.rho 1 (h⁻¹ * g⁻¹) (S.idem x)) := by
        rw [rho_eq_arg A 1 (mul_inv_rev g h) (S.idem x), castSector_castSector]
      rw [h3, ← hm, castSector_castSector]
  }
  have heps_ne : ∀ x, A.eps (S.idem x) ≠ 0 := fun x => idem_eps_ne_zero S x
  have heps_inv : ∀ g x, A.eps (S.idem (X.act g x)) = A.eps (S.idem x) := by
    intro g x
    rw [← hact_spec g x]
    exact A.rho_preserves_eps g⁻¹ (S.idem x)
  -- Helper projection P_x(v) = idem x * v
  let P : ∀ (g : G) (x : Fin n), (Fin (A.d g) → K) → (Fin (A.d g) → K) :=
    fun g x v => castSector (one_mul g) (A.mul 1 g (S.idem x) v)
  have hP_add : ∀ g x u v, P g x (addVec u v) = addVec (P g x u) (P g x v) := by
    intro g x u v; simp only [P, A.mul_add_right, castSector_add]
  have hP_smul : ∀ g x c v, P g x (smulVec c v) = smulVec c (P g x v) := by
    intro g x c v; simp only [P, A.mul_smul_right, castSector_smul]
  have hP_mul : ∀ g x y v, P g x (P g y v) = if x = y then P g x v else fun _ => 0 := by
    intro g x y v
    simp only [P]
    rw [mul_castSector_right, castSector_castSector, ← A.mul_assoc 1 1 g (S.idem x) (S.idem y) v,
      castSector_castSector]
    have h1 : A.mul 1 1 (S.idem x) (S.idem y) =
        castSector (mul_one (1 : G)).symm (if x = y then S.idem x else fun _ => 0) :=
      (castSector_eq_iff _ _ _).mp (S.idem_mul x y)
    rw [h1, mul_castSector_left, castSector_castSector]
    split
    · rfl
    · rw [mul_zero_left, castSector_zero]
  have hP_sum : ∀ g v i, finSum (fun x : Fin n => P g x v i) = v i := by
    intro g v i
    have hlin := linear_map_finSum
      (fun a => castSector (one_mul g) (A.mul 1 g a v))
      (fun a₁ a₂ => by rw [A.mul_add_left, castSector_add])
      (fun c a => by rw [A.mul_smul_left, castSector_smul])
      (fun x => S.idem x) i
    rw [← hlin, show (fun j => finSum (fun x => S.idem x j)) = A.unit from funext S.idem_sum,
      A.one_mul g v]
  -- Non-fixed fibers vanish
  have hnonfixed : ∀ g x, X.act g x ≠ x → ∀ v : Fin (A.d g) → K, P g x v = fun _ => 0 := by
    intro g x hne v
    have hstep : P g x v = P g (X.act g⁻¹ x) v := by
      -- First: idem x * v = v * rho 1 g (idem x) = v * idem (X.act g⁻¹ x)
      have hgc1 := A.graded_comm 1 g (S.idem x) v
      have hr : A.rho 1 g (S.idem x) =
          castSector (by simp : (1 : G) = g⁻¹ * (1 : G) * g) (S.idem (X.act g⁻¹ x)) :=
        (castSector_eq_iff _ _ _).mp (hrho_act g x)
      rw [hr, mul_castSector_right] at hgc1
      -- Second: v * idem y = idem y * rho g 1 v = idem y * v
      have hgc2 := A.graded_comm g 1 v (S.idem (X.act g⁻¹ x))
      have hr2 : A.rho g 1 v = castSector (by simp : g = (1 : G)⁻¹ * g * 1) v :=
        (castSector_eq_iff _ _ _).mp (A.rho_one g v)
      rw [hr2, mul_castSector_right] at hgc2
      have h1 := congrArg (castSector (by simp : g * (g⁻¹ * (1 : G) * g) = g)) hgc1
      rw [castSector_castSector, castSector_castSector] at h1
      have h2 := congrArg (castSector (by simp : (1 : G) * ((1 : G)⁻¹ * g * 1) = g)) hgc2
      rw [castSector_castSector, castSector_castSector] at h2
      exact h1.trans h2
    have hne' : x ≠ X.act g⁻¹ x := by
      intro heq
      apply hne
      have h1 := congrArg (X.act g) heq
      rw [← X.mul_act, mul_inv_cancel, X.one_act] at h1
      exact h1
    have h2 : P g x v = P g x (P g x v) := by rw [hP_mul, if_pos rfl]
    rw [h2, hstep, hP_mul, if_neg hne']
  -- Torus trace identity at (g, 1, idem x)
  have htrace : ∀ g x,
      finSum (fun i : Fin (A.d g) => P g x (stdBasis i) i) =
        if X.act g x = x then 1 else 0 := by
    intro g x
    have hcomm : g * (1 : G) * g⁻¹ * (1 : G)⁻¹ = 1 := by simp
    have htor := A.torus g 1 (castSector hcomm.symm (S.idem x))
    -- Simplify LHS via snake_left
    have hlhs : finSum (fun i => finSum (fun k =>
        A.eta g i k *
          A.eps (castSector (mul_inv_cancel g)
            (A.mul g g⁻¹
              (castSector (by simp :
                  (g * (1 : G) * g⁻¹ * 1⁻¹) * ((1⁻¹)⁻¹ * g * 1⁻¹) = g)
                (A.mul (g * 1 * g⁻¹ * 1⁻¹) ((1⁻¹)⁻¹ * g * 1⁻¹)
                  (castSector hcomm.symm (S.idem x)) (A.rho g 1⁻¹ (stdBasis i))))
              (stdBasis k))))) =
        finSum (fun i : Fin (A.d g) => P g x (stdBasis i) i) := by
      apply finSum_congr; intro i
      rw [A.snake_left g _ i]
      have hrho1 : A.rho g (1 : G)⁻¹ (stdBasis i) =
          castSector (by simp : g = (1⁻¹)⁻¹ * g * 1⁻¹) (stdBasis i) := by
        rw [rho_eq_arg A g (inv_one (G := G)) (stdBasis i)]
        have hr := (castSector_eq_iff _ _ _).mp (A.rho_one g (stdBasis i))
        rw [hr, castSector_castSector]
      rw [hrho1, mul_castSector_left, mul_castSector_right, castSector_castSector, castSector_castSector]
    -- Simplify RHS via idem_span + snake_right
    have hrhs : finSum (fun j => finSum (fun l =>
        A.eta 1 j l *
          A.eps (castSector (mul_inv_cancel (1 : G))
            (A.mul 1 1⁻¹
              (castSector (by simp : g⁻¹ * ((g * (1 : G) * g⁻¹ * 1⁻¹) * 1) * g = 1)
                (A.rho ((g * 1 * g⁻¹ * 1⁻¹) * 1) g
                  (A.mul (g * 1 * g⁻¹ * 1⁻¹) 1 (castSector hcomm.symm (S.idem x)) (stdBasis j))))
              (stdBasis l))))) =
        if X.act g x = x then 1 else 0 := by
      -- For every j, rho_g(idem x * stdBasis j) = (eps(idem x * stdBasis j) / eps(idem x)) • idem (X.act g⁻¹ x)
      have hterm : ∀ j : Fin (A.d 1),
          castSector (by simp : g⁻¹ * ((g * (1 : G) * g⁻¹ * 1⁻¹) * 1) * g = 1)
            (A.rho ((g * 1 * g⁻¹ * 1⁻¹) * 1) g
              (A.mul (g * 1 * g⁻¹ * 1⁻¹) 1 (castSector hcomm.symm (S.idem x)) (stdBasis j))) =
          smulVec (A.eps (castSector (mul_one (1 : G)) (A.mul 1 1 (S.idem x) (stdBasis j))) *
              (A.eps (S.idem x))⁻¹)
            (S.idem (X.act g⁻¹ x)) := by
        intro j
        obtain ⟨c, hc⟩ := S.idem_span (stdBasis j)
        have hmul1 : castSector (mul_one (1 : G)) (A.mul 1 1 (S.idem x) (stdBasis j)) =
            smulVec (c x) (S.idem x) := by
          rw [show (stdBasis (K := K) j) = fun r => finSum (fun y => c y * S.idem y r) from funext hc]
          exact idem_mul_comb S x c
        have hcx : c x = A.eps (castSector (mul_one (1 : G)) (A.mul 1 1 (S.idem x) (stdBasis j))) *
            (A.eps (S.idem x))⁻¹ := by
          rw [hmul1, A.eps_smul, mul_assoc, mul_inv_cancel₀ (heps_ne x), mul_one]
        rw [mul_castSector_left, rho_castSector, castSector_castSector]
        have hmul2 : A.mul 1 1 (S.idem x) (stdBasis j) =
            castSector (mul_one (1 : G)).symm (smulVec (c x) (S.idem x)) :=
          (castSector_eq_iff _ _ _).mp hmul1
        rw [← hcx, hmul2, rho_castSector, castSector_castSector, A.rho_smul, castSector_smul,
          hrho_act g x]
      have h1 : finSum (fun j => finSum (fun l =>
          A.eta 1 j l *
            A.eps (castSector (mul_inv_cancel (1 : G))
              (A.mul 1 1⁻¹
                (castSector (by simp : g⁻¹ * ((g * (1 : G) * g⁻¹ * 1⁻¹) * 1) * g = 1)
                  (A.rho ((g * 1 * g⁻¹ * 1⁻¹) * 1) g
                    (A.mul (g * 1 * g⁻¹ * 1⁻¹) 1 (castSector hcomm.symm (S.idem x)) (stdBasis j))))
                (stdBasis l))))) =
          (A.eps (S.idem x))⁻¹ *
            finSum (fun l : Fin (A.d 1⁻¹) =>
              A.eps (castSector (mul_inv_cancel (1 : G)) (A.mul 1 1⁻¹ (S.idem (X.act g⁻¹ x)) (stdBasis l))) *
              finSum (fun j : Fin (A.d 1) =>
                A.eta 1 j l *
                  A.eps (castSector (mul_inv_cancel (1 : G))
                    (A.mul 1 1⁻¹ (stdBasis j) (castSector inv_one.symm (S.idem x)))))) := by
        rw [finSum_comm, ← finSum_smul_left]
        apply finSum_congr; intro l
        rw [← finSum_smul_left, ← finSum_smul_left]
        apply finSum_congr; intro j
        rw [hterm j, A.mul_smul_left, castSector_smul, A.eps_smul]
        -- Symmetry of Frobenius pairing on V_1: eps(idem x * stdBasis j) = eps(stdBasis j * idem x)
        have hsym : A.eps (castSector (mul_one (1 : G)) (A.mul 1 1 (S.idem x) (stdBasis j))) =
            A.eps (castSector (mul_inv_cancel (1 : G))
              (A.mul 1 1⁻¹ (stdBasis j) (castSector inv_one.symm (S.idem x)))) := by
          have hs := A.frobenius_symm 1 (stdBasis j) (castSector inv_one.symm (S.idem x))
          rw [hs, mul_castSector_left, castSector_castSector]
        rw [hsym]
        ac_rfl
      rw [h1]
      have h2 : finSum (fun l : Fin (A.d 1⁻¹) =>
            A.eps (castSector (mul_inv_cancel (1 : G)) (A.mul 1 1⁻¹ (S.idem (X.act g⁻¹ x)) (stdBasis l))) *
            finSum (fun j : Fin (A.d 1) =>
              A.eta 1 j l *
                A.eps (castSector (mul_inv_cancel (1 : G))
                  (A.mul 1 1⁻¹ (stdBasis j) (castSector inv_one.symm (S.idem x)))))) =
          A.eps (castSector (mul_one (1 : G)) (A.mul 1 1 (S.idem (X.act g⁻¹ x)) (S.idem x))) := by
        have hsn : finSum (fun l : Fin (A.d 1⁻¹) =>
              A.eps (castSector (mul_inv_cancel (1 : G)) (A.mul 1 1⁻¹ (S.idem (X.act g⁻¹ x)) (stdBasis l))) *
              finSum (fun j : Fin (A.d 1) =>
                A.eta 1 j l *
                  A.eps (castSector (mul_inv_cancel (1 : G))
                    (A.mul 1 1⁻¹ (stdBasis j) (castSector inv_one.symm (S.idem x)))))) =
            finSum (fun l : Fin (A.d 1⁻¹) =>
              (castSector inv_one.symm (S.idem x)) l *
                A.eps (castSector (mul_inv_cancel (1 : G)) (A.mul 1 1⁻¹ (S.idem (X.act g⁻¹ x)) (stdBasis l)))) :=
          finSum_congr (fun l => by
            rw [A.snake_right 1 (castSector inv_one.symm (S.idem x)) l, mul_comm])
        rw [hsn, ← linear_func_expand
          (fun b => A.eps (castSector (mul_inv_cancel (1 : G)) (A.mul 1 1⁻¹ (S.idem (X.act g⁻¹ x)) b)))
          (fun u v => by rw [A.mul_add_right, castSector_add, A.eps_add])
          (fun c v => by rw [A.mul_smul_right, castSector_smul, A.eps_smul])
          (castSector inv_one.symm (S.idem x)),
          mul_castSector_right, castSector_castSector]
      rw [h2, S.idem_mul (X.act g⁻¹ x) x]
      have hiff : X.act g⁻¹ x = x ↔ X.act g x = x := by
        constructor
        · intro h; have h1 := congrArg (X.act g) h; rw [← X.mul_act, mul_inv_cancel, X.one_act] at h1; exact h1.symm
        · intro h; have h1 := congrArg (X.act g⁻¹) h; rw [← X.mul_act, inv_mul_cancel, X.one_act] at h1; exact h1.symm
      by_cases hfx : X.act g x = x
      · rw [if_pos (hiff.mpr hfx), if_pos hfx, hiff.mpr hfx, inv_mul_cancel₀ (heps_ne x)]
      · rw [if_neg (fun h => hfx (hiff.mp h)), if_neg hfx]
        have he0 : A.eps (fun _ => 0) = 0 := by
          have h0' : (fun _ : Fin (A.d 1) => (0 : K)) = smulVec 0 (fun _ => 0) := by
            funext _; simp only [smulVec, zero_mul]
          rw [h0', A.eps_smul, zero_mul]
        rw [he0, mul_zero]
    rw [← hlhs, htor, hrhs]
  -- Dimension count: A.d g = finCount (fun x => decide (X.act g x = x))
  have hdim : ∀ g : G, A.d g = finCount (fun x => decide (X.act g x = x)) := by
    intro g
    apply hchar
    have hsum1 : (A.d g : K) = finSum (fun x : Fin n => finSum (fun i : Fin (A.d g) => P g x (stdBasis i) i)) := by
      rw [finSum_comm, ← finSum_const_one]
      apply finSum_congr; intro i
      rw [hP_sum g (stdBasis i) i]
      simp only [stdBasis, ↓reduceIte]
    have hsum2 : finSum (fun x : Fin n => finSum (fun i : Fin (A.d g) => P g x (stdBasis i) i)) =
        (finCount (fun x => decide (X.act g x = x)) : K) := by
      rw [← finSum_bool_ite (fun x => decide (X.act g x = x))]
      apply finSum_congr; intro x
      rw [htrace g x]
      by_cases hfx : X.act g x = x <;> simp [hfx]
    exact hsum1.trans hsum2
  -- Fixed fibers are 1-dimensional
  have hfixed : ∀ g x, X.act g x = x →
      ∃ v : Fin (A.d g) → K,
        v ≠ (fun _ => 0) ∧
        P g x v = v ∧
        ∀ w : Fin (A.d g) → K, P g x w = w → ∃ c : K, w = smulVec c v := by
    intro g
    let p : Fin n → Bool := fun x => decide (X.act g x = x)
    have hcard : finCount p = A.d g := (hdim g).symm
    let pickVec : ∀ x : Fin n, p x = true → { v : Fin (A.d g) → K // v ≠ (fun _ => 0) ∧ P g x v = v } :=
      fun x hx =>
        let f : Fin (A.d g) → K := fun i => P g x (stdBasis i) i
        have hf : f ≠ fun _ => 0 := by
          intro h0
          have h1 : finSum f = 0 := by rw [h0]; exact finSum_zero
          rw [htrace g x, if_pos (of_decide_eq_true hx)] at h1
          exact one_ne_zero h1
        let idx := findNonzero f hf
        ⟨P g x (stdBasis idx.1),
          fun h0 => idx.2 (congrFun h0 idx.1),
          by rw [hP_mul, if_pos rfl]⟩
    -- Pack the A.d g vectors into Fin (A.d g) → (Fin (A.d g) → K)
    let basis : Fin (A.d g) → (Fin (A.d g) → K) := fun r =>
      let z := finFilterTo p (hcard.symm ▸ r)
      (pickVec z.1 z.2).1
    have hbasis_indep : ∀ c : Fin (A.d g) → K,
        (∀ j : Fin (A.d g), finSum (fun r => c r * basis r j) = 0) → ∀ r, c r = 0 := by
      intro c hc r
      let z := finFilterTo p (hcard.symm ▸ r)
      have happly : P g z.1 (fun j => finSum (fun s => c s * basis s j)) = fun _ => 0 := by
        rw [show (fun j => finSum (fun s => c s * basis s j)) = fun _ => 0 from funext hc]
        exact linear_map_zero (P g z.1) (hP_smul g z.1)
      have hcalc : P g z.1 (fun j => finSum (fun s => c s * basis s j)) = smulVec (c r) (basis r) := by
        funext j
        have hlin := linear_map_finSum (P g z.1) (hP_add g z.1) (hP_smul g z.1)
          (fun s => smulVec (c s) (basis s)) j
        simp only [smulVec] at hlin
        rw [hlin]
        have h1 : finSum (fun s => P g z.1 (smulVec (c s) (basis s)) j) =
            finSum (fun s => if s = r then c s * basis s j else 0) :=
          finSum_congr (fun s => by
            let zs := finFilterTo p (hcard.symm ▸ s)
            rw [hP_smul]
            have hPs : P g z.1 (basis s) = if z.1 = zs.1 then basis s else fun _ => 0 := by
              have hfix : P g zs.1 (basis s) = basis s := (pickVec zs.1 zs.2).2.2
              rw [← hfix, hP_mul]
              split
              · rename_i heq; rw [heq, hfix]
              · rfl
            rw [hPs]
            by_cases hsr : s = r
            · subst hsr
              have hzz : z.1 = zs.1 := rfl
              simp only [if_pos hzz, ↓reduceIte]; rfl
            · have hne : z.1 ≠ zs.1 := by
                intro heq
                have h2 := finFilterTo_inj p heq.symm
                exact hsr ((eqRec_fin_inj hcard.symm).mp h2)
              simp only [if_neg hne, if_neg hsr, smulVec, mul_zero])
        rw [h1, finSum_ite_eq]
        rfl
      rw [hcalc] at happly
      by_contra hcr
      apply (pickVec z.1 z.2).2.1
      funext j
      exact (mul_eq_zero.mp (congrFun happly j)).resolve_left hcr
    intro x hfx
    have hx : p x = true := decide_eq_true hfx
    obtain ⟨r₀, hr₀_eq⟩ : ∃ r₀ : Fin (A.d g), r₀ = hcard ▸ finFilterInv p ⟨x, hx⟩ := ⟨_, rfl⟩
    have hr₀_val : finFilterTo p (hcard.symm ▸ r₀) = ⟨x, hx⟩ := by
      have hc : (hcard.symm ▸ r₀ : Fin (finCount p)) = finFilterInv p ⟨x, hx⟩ := by
        rw [hr₀_eq, eqRec_fin_cancel]
      rw [hc, finFilterTo_finFilterInv]
    have hbr₀ : basis r₀ = (pickVec x hx).1 := by
      change (fun z : { y : Fin n // p y = true } => (pickVec z.1 z.2).1) (finFilterTo p (hcard.symm ▸ r₀)) =
        (fun z : { y : Fin n // p y = true } => (pickVec z.1 z.2).1) ⟨x, hx⟩
      rw [hr₀_val]
    refine ⟨basis r₀, ?_, ?_, ?_⟩
    · rw [hbr₀]; exact (pickVec x hx).2.1
    · rw [hbr₀]; exact (pickVec x hx).2.2
    · intro w hw
      obtain ⟨c, hc⟩ := linIndep_span_of_card_eq basis hbasis_indep w
      refine ⟨c r₀, ?_⟩
      rw [← hw, show w = fun j => finSum (fun s => c s * basis s j) from funext hc]
      funext j
      have hlin := linear_map_finSum (P g x) (hP_add g x) (hP_smul g x)
        (fun s => smulVec (c s) (basis s)) j
      simp only [smulVec] at hlin
      rw [hlin]
      have h1 : finSum (fun s : Fin (A.d g) => P g x (smulVec (c s) (basis s)) j) =
          finSum (fun s : Fin (A.d g) => if s = r₀ then c s * basis s j else 0) :=
        finSum_congr (fun s => by
          let zs := finFilterTo p (hcard.symm ▸ s)
          rw [hP_smul]
          have hPs : P g x (basis s) = if x = zs.1 then basis s else fun _ => 0 := by
            have hfix : P g zs.1 (basis s) = basis s := (pickVec zs.1 zs.2).2.2
            rw [← hfix, hP_mul]
            split
            · rename_i heq; rw [heq, hfix]
            · rfl
          rw [hPs]
          by_cases hsr : s = r₀
          · subst hsr
            have hxz : x = zs.1 := (congrArg Subtype.val hr₀_val).symm
            simp only [if_pos hxz, ↓reduceIte]; rfl
          · have hne : x ≠ zs.1 := by
              intro heq
              have heq' : (finFilterTo p (hcard.symm ▸ r₀)).1 = zs.1 := by
                rw [hr₀_val]; exact heq
              have h2 := finFilterTo_inj p heq'.symm
              exact hsr ((eqRec_fin_inj hcard.symm).mp h2)
            simp only [if_neg hne, if_neg hsr, smulVec, mul_zero])
      rw [h1, finSum_ite_eq]
      rfl
  exact ⟨X, hrho_act, heps_ne, heps_inv, hdim, hnonfixed, hfixed⟩


/-! ### Section 3: Action-Groupoid Construction `mkSplitCrossedAlg` -/

private lemma castSector_apply {G K : Type*} {d : G → Nat} {g₁ g₂ : G} (h : g₁ = g₂)
    (v : Fin (d g₁) → K) (k : Fin (d g₂)) :
    castSector h v k = v (congrArg (fun z => Fin (d z)) h.symm ▸ k) := by
  subst h; rfl

private lemma act_inv_cancel {G : Type*} [Group G] {n : Nat} (X : FinGSet G n) (g : G) (x : Fin n) :
    X.act g⁻¹ (X.act g x) = x := by
  rw [← X.mul_act, inv_mul_cancel, X.one_act]

private lemma act_mul_inv_cancel {G : Type*} [Group G] {n : Nat} (X : FinGSet G n) (g : G) (x : Fin n) :
    X.act g (X.act g⁻¹ x) = x := by
  rw [← X.mul_act, mul_inv_cancel, X.one_act]

private lemma act_inv_fix {G : Type*} [Group G] {n : Nat} (X : FinGSet G n)
    {g : G} {x : Fin n} (h : X.act g x = x) : X.act g⁻¹ x = x := by
  have h1 := congrArg (X.act g⁻¹) h
  rw [act_inv_cancel] at h1
  exact h1.symm

private lemma act_conj_fix {G : Type*} [Group G] {n : Nat} (X : FinGSet G n)
    {h g : G} {y : Fin n} (hy : X.act (g⁻¹ * h * g) y = y) :
    X.act h (X.act g y) = X.act g y := by
  rw [← X.mul_act]
  have h1 : h * g = g * (g⁻¹ * h * g) := by simp only [mul_assoc, mul_inv_cancel_left]
  rw [h1, X.mul_act, hy]

private lemma act_conj_fix_inv {G : Type*} [Group G] {n : Nat} (X : FinGSet G n)
    {h g : G} {x : Fin n} (hx : X.act h x = x) :
    X.act (g⁻¹ * h * g) (X.act g⁻¹ x) = X.act g⁻¹ x := by
  rw [← X.mul_act]
  have h1 : g⁻¹ * h * g * g⁻¹ = g⁻¹ * h := by simp only [mul_assoc, mul_inv_cancel, mul_one]
  rw [h1, X.mul_act, hx]

private def fixPred {G : Type*} [Group G] {n : Nat} (X : FinGSet G n) (g : G) : Fin n → Bool :=
  fun x => decide (X.act g x = x)

private def fixDim {G : Type*} [Group G] {n : Nat} (X : FinGSet G n) (g : G) : Nat :=
  finCount (fixPred X g)

private def fixPt {G : Type*} [Group G] {n : Nat} (X : FinGSet G n) (g : G)
    (i : Fin (fixDim X g)) : Fin n :=
  (finFilterTo (fixPred X g) i).1

private lemma fixPt_spec {G : Type*} [Group G] {n : Nat} (X : FinGSet G n) (g : G)
    (i : Fin (fixDim X g)) : X.act g (fixPt X g i) = fixPt X g i :=
  of_decide_eq_true (finFilterTo (fixPred X g) i).2

private def fixIdx {G : Type*} [Group G] {n : Nat} (X : FinGSet G n) (g : G)
    (x : Fin n) (hx : X.act g x = x) : Fin (fixDim X g) :=
  finFilterInv (fixPred X g) ⟨x, decide_eq_true hx⟩

private lemma fixPt_fixIdx {G : Type*} [Group G] {n : Nat} (X : FinGSet G n) (g : G)
    (x : Fin n) (hx : X.act g x = x) : fixPt X g (fixIdx X g x hx) = x :=
  congrArg Subtype.val (finFilterTo_finFilterInv (fixPred X g) ⟨x, decide_eq_true hx⟩)

private lemma fixIdx_fixPt {G : Type*} [Group G] {n : Nat} (X : FinGSet G n) (g : G)
    (i : Fin (fixDim X g)) (hx : X.act g (fixPt X g i) = fixPt X g i) :
    fixIdx X g (fixPt X g i) hx = i := by
  exact finFilterInv_finFilterTo (fixPred X g) i

private lemma fixPt_inj {G : Type*} [Group G] {n : Nat} (X : FinGSet G n) (g : G)
    {i j : Fin (fixDim X g)} (h : fixPt X g i = fixPt X g j) : i = j :=
  finFilterTo_inj (fixPred X g) h

private lemma fixPt_eq_rec {G : Type*} [Group G] {n : Nat} (X : FinGSet G n)
    {g₁ g₂ : G} (h : g₁ = g₂) (k : Fin (fixDim X g₂)) :
    fixPt X g₁ (congrArg (fun z => Fin (fixDim X z)) h.symm ▸ k) = fixPt X g₂ k := by
  subst h; rfl

private lemma finCount_const_true : ∀ n : Nat, finCount (fun _ : Fin n => true) = n
  | 0 => rfl
  | n + 1 => by simp only [finCount, finCount_const_true n, ↓reduceIte]

private lemma finFilterTo_const_true_val :
    ∀ (n : Nat) (i : Fin (finCount (fun _ : Fin n => true))),
      (finFilterTo (fun _ : Fin n => true) i).1.val = i.val
  | 0, i => Fin.elim0 i
  | n + 1, i => by
    simp only [finFilterTo, ↓reduceDIte]
    refine Fin.lastCases ?_ ?_ i
    · simp only [Fin.lastCases_last, Fin.val_last, finCount_const_true]
    · intro j
      simp only [Fin.lastCases_castSucc, Fin.val_castSucc]
      exact finFilterTo_const_true_val n j

private lemma finFilterTo_const_true (n : Nat) (x : Fin n) :
    (finFilterTo (fun _ : Fin n => true) ((finCount_const_true n).symm ▸ x)).1 = x := by
  apply Fin.ext
  rw [finFilterTo_const_true_val]
  have hval : ∀ {a b : Nat} (h : a = b) (i : Fin a), (h ▸ i : Fin b).val = i.val := by
    intro a b h i; subst h; rfl
  exact hval (finCount_const_true n).symm x

private lemma fixDim_one {G : Type*} [Group G] {n : Nat} (X : FinGSet G n) :
    fixDim X 1 = n := by
  have hp : fixPred X 1 = fun _ => true := by
    funext x; exact decide_eq_true (X.one_act x)
  simp only [fixDim, hp, finCount_const_true]

private lemma fixPt_one_cast {G : Type*} [Group G] {n : Nat} (X : FinGSet G n) (x : Fin n) :
    fixPt X 1 ((fixDim_one X).symm ▸ x) = x := by
  have hp : fixPred X 1 = fun _ => true := by
    funext y; exact decide_eq_true (X.one_act y)
  have hgen : ∀ (p : Fin n → Bool) (h : p = fun _ => true) (hd : finCount p = n),
      (finFilterTo p (hd.symm ▸ x)).1 = x := by
    intro p h hd; subst h; exact finFilterTo_const_true n x
  exact hgen (fixPred X 1) hp (fixDim_one X)

/-- Cocycle symmetry `ω(x, g, g⁻¹) = ω(x, g⁻¹, g)` when `g • x = x`. -/
private lemma cocycle_inv_symm {G K : Type*} [Group G] [Field K] {n : Nat}
    {X : FinGSet G n} (ω : ActionGroupoidCocycle2 G K X)
    {x : Fin n} {g : G} (hx : X.act g x = x) :
    ω.val x g g⁻¹ = ω.val x g⁻¹ g := by
  have hc := ω.cocycle x g g⁻¹ g
  rw [mul_inv_cancel, inv_mul_cancel, ω.val_one_left, ω.val_one_right,
    act_inv_fix X hx, mul_one, one_mul] at hc
  exact hc

/-- Cocycle identity for `rho_mul`. -/
private lemma cocycle_rho_mul {G K : Type*} [Group G] [Field K] {n : Nat}
    {X : FinGSet G n} (ω : ActionGroupoidCocycle2 G K X)
    {x : Fin n} {h g₁ g₂ : G} (hx : X.act h x = x) :
    (ω.val x h g₁ * (ω.val x g₁ (g₁⁻¹ * h * g₁))⁻¹) *
      (ω.val (X.act g₁⁻¹ x) (g₁⁻¹ * h * g₁) g₂ *
        (ω.val (X.act g₁⁻¹ x) g₂ ((g₁ * g₂)⁻¹ * h * (g₁ * g₂)))⁻¹) =
      ω.val x h (g₁ * g₂) * (ω.val x (g₁ * g₂) ((g₁ * g₂)⁻¹ * h * (g₁ * g₂)))⁻¹ := by
  let y := X.act g₁⁻¹ x
  let h' := g₁⁻¹ * h * g₁
  let h'' := (g₁ * g₂)⁻¹ * h * (g₁ * g₂)
  have hc1 := ω.cocycle x h g₁ g₂
  rw [act_inv_fix X hx] at hc1
  have hc2 := ω.cocycle x g₁ h' g₂
  have hg1h' : g₁ * h' = h * g₁ := by simp only [h', mul_assoc, mul_inv_cancel_left]
  rw [hg1h'] at hc2
  have hc3 := ω.cocycle x g₁ g₂ h''
  have hg2h'' : g₂ * h'' = h' * g₂ := by
    simp only [h', h'', mul_inv_rev, mul_assoc, mul_inv_cancel_left]
  rw [hg2h''] at hc3
  have hd1 : ω.val x g₁ h' ≠ 0 := ω.val_ne_zero _ _ _
  have hd2 : ω.val y g₂ h'' ≠ 0 := ω.val_ne_zero _ _ _
  have hd3 : ω.val x (g₁ * g₂) h'' ≠ 0 := ω.val_ne_zero _ _ _
  have hd4 : ω.val x (h * g₁) g₂ ≠ 0 := ω.val_ne_zero _ _ _
  have hd5 : ω.val x g₁ g₂ ≠ 0 := ω.val_ne_zero _ _ _
  have hmain : ω.val x h g₁ * ω.val y h' g₂ * ω.val x (g₁ * g₂) h'' =
      ω.val x h (g₁ * g₂) * ω.val x g₁ h' * ω.val y g₂ h'' := by
    have hprod : (ω.val x h g₁ * ω.val y h' g₂ * ω.val x (g₁ * g₂) h'') *
        (ω.val x (h * g₁) g₂ * ω.val x g₁ g₂) =
        (ω.val x h (g₁ * g₂) * ω.val x g₁ h' * ω.val y g₂ h'') *
        (ω.val x (h * g₁) g₂ * ω.val x g₁ g₂) := by
      calc (ω.val x h g₁ * ω.val y h' g₂ * ω.val x (g₁ * g₂) h'') *
              (ω.val x (h * g₁) g₂ * ω.val x g₁ g₂)
          = (ω.val x h g₁ * ω.val x (h * g₁) g₂) *
              (ω.val x g₁ g₂ * ω.val x (g₁ * g₂) h'') * ω.val y h' g₂ := by ac_rfl
        _ = (ω.val x h (g₁ * g₂) * ω.val x g₁ g₂) *
              (ω.val x g₁ (h' * g₂) * ω.val y g₂ h'') * ω.val y h' g₂ := by rw [hc1, hc3]
        _ = ω.val x h (g₁ * g₂) * ω.val x g₁ g₂ * ω.val y g₂ h'' *
              (ω.val x g₁ (h' * g₂) * ω.val y h' g₂) := by ac_rfl
        _ = ω.val x h (g₁ * g₂) * ω.val x g₁ g₂ * ω.val y g₂ h'' *
              (ω.val x g₁ h' * ω.val x (h * g₁) g₂) := by rw [← hc2]
        _ = (ω.val x h (g₁ * g₂) * ω.val x g₁ h' * ω.val y g₂ h'') *
              (ω.val x (h * g₁) g₂ * ω.val x g₁ g₂) := by ac_rfl
    exact mul_right_cancel₀ (mul_ne_zero hd4 hd5) hprod
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hd1 hd2) hd3)
  calc (ω.val x h g₁ * (ω.val x g₁ h')⁻¹) * (ω.val y h' g₂ * (ω.val y g₂ h'')⁻¹) *
          (ω.val x g₁ h' * ω.val y g₂ h'' * ω.val x (g₁ * g₂) h'')
      = (ω.val x h g₁ * ω.val y h' g₂ * ω.val x (g₁ * g₂) h'') *
          ((ω.val x g₁ h')⁻¹ * ω.val x g₁ h') * ((ω.val y g₂ h'')⁻¹ * ω.val y g₂ h'') := by ac_rfl
    _ = ω.val x h g₁ * ω.val y h' g₂ * ω.val x (g₁ * g₂) h'' := by
          rw [inv_mul_cancel₀ hd1, inv_mul_cancel₀ hd2, mul_one, mul_one]
    _ = ω.val x h (g₁ * g₂) * ω.val x g₁ h' * ω.val y g₂ h'' := hmain
    _ = ω.val x h (g₁ * g₂) * ω.val x g₁ h' * ω.val y g₂ h'' *
          ((ω.val x (g₁ * g₂) h'')⁻¹ * ω.val x (g₁ * g₂) h'') := by
          rw [inv_mul_cancel₀ hd3, mul_one]
    _ = ω.val x h (g₁ * g₂) * (ω.val x (g₁ * g₂) h'')⁻¹ *
          (ω.val x g₁ h' * ω.val y g₂ h'' * ω.val x (g₁ * g₂) h'') := by ac_rfl

/-- Cocycle identity for `rho_preserves_mul`. -/
private lemma cocycle_rho_preserves_mul {G K : Type*} [Group G] [Field K] {n : Nat}
    {X : FinGSet G n} (ω : ActionGroupoidCocycle2 G K X)
    {x : Fin n} {h₁ h₂ g : G} (hx₁ : X.act h₁ x = x) :
    (ω.val x h₁ g * (ω.val x g (g⁻¹ * h₁ * g))⁻¹) *
      (ω.val x h₂ g * (ω.val x g (g⁻¹ * h₂ * g))⁻¹) *
      ω.val (X.act g⁻¹ x) (g⁻¹ * h₁ * g) (g⁻¹ * h₂ * g) =
      ω.val x h₁ h₂ * (ω.val x (h₁ * h₂) g * (ω.val x g (g⁻¹ * (h₁ * h₂) * g))⁻¹) := by
  let y := X.act g⁻¹ x
  let k₁ := g⁻¹ * h₁ * g
  let k₂ := g⁻¹ * h₂ * g
  have hk12 : k₁ * k₂ = g⁻¹ * (h₁ * h₂) * g := by simp only [k₁, k₂, mul_assoc, mul_inv_cancel_left]
  have hc1 := ω.cocycle x h₁ h₂ g
  rw [act_inv_fix X hx₁] at hc1
  have hc2 := ω.cocycle x h₁ g k₂
  have hgk2 : g * k₂ = h₂ * g := by simp only [k₂, mul_assoc, mul_inv_cancel_left]
  rw [hgk2, act_inv_fix X hx₁] at hc2
  have hc3 := ω.cocycle x g k₁ k₂
  have hgk1 : g * k₁ = h₁ * g := by simp only [k₁, mul_assoc, mul_inv_cancel_left]
  rw [hgk1, hk12] at hc3
  have hd1 : ω.val x g k₁ ≠ 0 := ω.val_ne_zero _ _ _
  have hd2 : ω.val x g k₂ ≠ 0 := ω.val_ne_zero _ _ _
  have hd3 : ω.val x g (g⁻¹ * (h₁ * h₂) * g) ≠ 0 := ω.val_ne_zero _ _ _
  have hd4 : ω.val x (h₁ * g) k₂ ≠ 0 := ω.val_ne_zero _ _ _
  have hmain : ω.val x h₁ g * ω.val x h₂ g * ω.val y k₁ k₂ * ω.val x g (g⁻¹ * (h₁ * h₂) * g) =
      ω.val x h₁ h₂ * ω.val x (h₁ * h₂) g * ω.val x g k₁ * ω.val x g k₂ := by
    have hprod : (ω.val x h₁ g * ω.val x h₂ g * ω.val y k₁ k₂ * ω.val x g (g⁻¹ * (h₁ * h₂) * g)) *
        ω.val x (h₁ * g) k₂ =
        (ω.val x h₁ h₂ * ω.val x (h₁ * h₂) g * ω.val x g k₁ * ω.val x g k₂) *
        ω.val x (h₁ * g) k₂ := by
      calc (ω.val x h₁ g * ω.val x h₂ g * ω.val y k₁ k₂ * ω.val x g (g⁻¹ * (h₁ * h₂) * g)) *
              ω.val x (h₁ * g) k₂
          = (ω.val x h₁ g * ω.val x (h₁ * g) k₂) *
              (ω.val x g (g⁻¹ * (h₁ * h₂) * g) * ω.val y k₁ k₂) * ω.val x h₂ g := by ac_rfl
        _ = (ω.val x h₁ (h₂ * g) * ω.val x g k₂) *
              (ω.val x g k₁ * ω.val x (h₁ * g) k₂) * ω.val x h₂ g := by rw [hc2, ← hc3]
        _ = (ω.val x h₁ (h₂ * g) * ω.val x h₂ g) *
              ω.val x g k₁ * ω.val x g k₂ * ω.val x (h₁ * g) k₂ := by ac_rfl
        _ = (ω.val x h₁ h₂ * ω.val x (h₁ * h₂) g) *
              ω.val x g k₁ * ω.val x g k₂ * ω.val x (h₁ * g) k₂ := by rw [← hc1]
    exact mul_right_cancel₀ hd4 hprod
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hd1 hd2) hd3)
  calc (ω.val x h₁ g * (ω.val x g k₁)⁻¹) * (ω.val x h₂ g * (ω.val x g k₂)⁻¹) * ω.val y k₁ k₂ *
          (ω.val x g k₁ * ω.val x g k₂ * ω.val x g (g⁻¹ * (h₁ * h₂) * g))
      = (ω.val x h₁ g * ω.val x h₂ g * ω.val y k₁ k₂ * ω.val x g (g⁻¹ * (h₁ * h₂) * g)) *
          ((ω.val x g k₁)⁻¹ * ω.val x g k₁) * ((ω.val x g k₂)⁻¹ * ω.val x g k₂) := by ac_rfl
    _ = ω.val x h₁ g * ω.val x h₂ g * ω.val y k₁ k₂ * ω.val x g (g⁻¹ * (h₁ * h₂) * g) := by
          rw [inv_mul_cancel₀ hd1, inv_mul_cancel₀ hd2, mul_one, mul_one]
    _ = ω.val x h₁ h₂ * ω.val x (h₁ * h₂) g * ω.val x g k₁ * ω.val x g k₂ := hmain
    _ = ω.val x h₁ h₂ * ω.val x (h₁ * h₂) g * ω.val x g k₁ * ω.val x g k₂ *
          ((ω.val x g (g⁻¹ * (h₁ * h₂) * g))⁻¹ * ω.val x g (g⁻¹ * (h₁ * h₂) * g)) := by
          rw [inv_mul_cancel₀ hd3, mul_one]
    _ = ω.val x h₁ h₂ * (ω.val x (h₁ * h₂) g * (ω.val x g (g⁻¹ * (h₁ * h₂) * g))⁻¹) *
          (ω.val x g k₁ * ω.val x g k₂ * ω.val x g (g⁻¹ * (h₁ * h₂) * g)) := by ac_rfl

/-- Cocycle identity for the torus axiom when `g • x = x` and `h • x = x`. -/
private lemma cocycle_torus {G K : Type*} [Group G] [Field K] {n : Nat}
    {X : FinGSet G n} (ω : ActionGroupoidCocycle2 G K X)
    {x : Fin n} {g h : G} (hg : X.act g x = x) (hh : X.act h x = x) :
    ω.val x (g * h * g⁻¹ * h⁻¹) ((h⁻¹)⁻¹ * g * h⁻¹) *
      (ω.val x g h⁻¹ * (ω.val x h⁻¹ ((h⁻¹)⁻¹ * g * h⁻¹))⁻¹) =
      ω.val x (g * h * g⁻¹ * h⁻¹) h *
        (ω.val x ((g * h * g⁻¹ * h⁻¹) * h) g * (ω.val x g h)⁻¹) := by
  let c := g * h * g⁻¹ * h⁻¹
  let g' := (h⁻¹)⁻¹ * g * h⁻¹
  have hcx : X.act c x = x := by
    simp only [c, X.mul_act, act_inv_fix X hh, act_inv_fix X hg, hh, hg]
  have hg'x : X.act g' x = x := by
    simp only [g', inv_inv, X.mul_act, act_inv_fix X hh, hg, hh]
  -- 5 cocycle identities on Stab_G(x)
  have hc1 := ω.cocycle x c h g
  rw [act_inv_fix X hcx] at hc1
  have hc2 := ω.cocycle x c g' h
  have hcg' : c * g' = g := by simp only [c, g', inv_inv, mul_assoc, inv_mul_cancel_left, mul_inv_cancel, mul_one]
  have hg'h : g' * h = h * g := by simp only [g', inv_inv, mul_assoc, inv_mul_cancel, mul_one]
  rw [hcg', hg'h, act_inv_fix X hcx] at hc2
  have hc3 := ω.cocycle x h h⁻¹ g'
  have hhinvg' : h⁻¹ * g' = g * h⁻¹ := by simp only [g', inv_inv, mul_assoc, inv_mul_cancel_left]
  rw [mul_inv_cancel, ω.val_one_left, mul_one, hhinvg', act_inv_fix X hh] at hc3
  have hc4 := ω.cocycle x h g h⁻¹
  rw [act_inv_fix X hh] at hc4
  have hc5 := ω.cocycle x g' h h⁻¹
  rw [hg'h, mul_inv_cancel, ω.val_one_right, one_mul, act_inv_fix X hg'x] at hc5
  have hd1 : ω.val x h⁻¹ g' ≠ 0 := ω.val_ne_zero _ _ _
  have hd2 : ω.val x g h ≠ 0 := ω.val_ne_zero _ _ _
  have hd3 : ω.val x h (g * h⁻¹) ≠ 0 := ω.val_ne_zero _ _ _
  have hd4 : ω.val x (h * g) h⁻¹ ≠ 0 := ω.val_ne_zero _ _ _
  have hstep : ω.val x g h⁻¹ * ω.val x g' h = ω.val x h g * ω.val x h⁻¹ g' := by
    have hprod : (ω.val x g h⁻¹ * ω.val x g' h) * (ω.val x h (g * h⁻¹) * ω.val x (h * g) h⁻¹) =
        (ω.val x h g * ω.val x h⁻¹ g') * (ω.val x h (g * h⁻¹) * ω.val x (h * g) h⁻¹) := by
      calc (ω.val x g h⁻¹ * ω.val x g' h) * (ω.val x h (g * h⁻¹) * ω.val x (h * g) h⁻¹)
          = (ω.val x h (g * h⁻¹) * ω.val x g h⁻¹) * (ω.val x g' h * ω.val x (h * g) h⁻¹) := by ac_rfl
        _ = (ω.val x h g * ω.val x (h * g) h⁻¹) * (ω.val x h h⁻¹) := by rw [← hc4, hc5]
        _ = (ω.val x h g * ω.val x (h * g) h⁻¹) * (ω.val x h (g * h⁻¹) * ω.val x h⁻¹ g') := by rw [hc3]
        _ = (ω.val x h g * ω.val x h⁻¹ g') * (ω.val x h (g * h⁻¹) * ω.val x (h * g) h⁻¹) := by ac_rfl
    exact mul_right_cancel₀ (mul_ne_zero hd3 hd4) hprod
  have hmain : ω.val x c g' * ω.val x g h⁻¹ * ω.val x g h =
      ω.val x c h * ω.val x (c * h) g * ω.val x h⁻¹ g' := by
    calc ω.val x c g' * ω.val x g h⁻¹ * ω.val x g h
        = (ω.val x c g' * ω.val x g h) * ω.val x g h⁻¹ := by ac_rfl
      _ = (ω.val x c (h * g) * ω.val x g' h) * ω.val x g h⁻¹ := by rw [hc2]
      _ = ω.val x c (h * g) * (ω.val x g h⁻¹ * ω.val x g' h) := by ac_rfl
      _ = ω.val x c (h * g) * (ω.val x h g * ω.val x h⁻¹ g') := by rw [hstep]
      _ = (ω.val x c (h * g) * ω.val x h g) * ω.val x h⁻¹ g' := by ac_rfl
      _ = (ω.val x c h * ω.val x (c * h) g) * ω.val x h⁻¹ g' := by rw [← hc1]
  apply mul_right_cancel₀ (mul_ne_zero hd1 hd2)
  calc ω.val x c g' * (ω.val x g h⁻¹ * (ω.val x h⁻¹ g')⁻¹) * (ω.val x h⁻¹ g' * ω.val x g h)
      = (ω.val x c g' * ω.val x g h⁻¹ * ω.val x g h) * ((ω.val x h⁻¹ g')⁻¹ * ω.val x h⁻¹ g') := by ac_rfl
    _ = ω.val x c g' * ω.val x g h⁻¹ * ω.val x g h := by rw [inv_mul_cancel₀ hd1, mul_one]
    _ = ω.val x c h * ω.val x (c * h) g * ω.val x h⁻¹ g' := hmain
    _ = ω.val x c h * ω.val x (c * h) g * ω.val x h⁻¹ g' * ((ω.val x g h)⁻¹ * ω.val x g h) := by
          rw [inv_mul_cancel₀ hd2, mul_one]
    _ = ω.val x c h * (ω.val x (c * h) g * (ω.val x g h)⁻¹) * (ω.val x h⁻¹ g' * ω.val x g h) := by ac_rfl

/-- Construct the split semisimple crossed `G`-algebra on spectrum `(X, wt)`
    associated to an action-groupoid 2-cocycle `ω ∈ Z^2_G(X, Kˣ)`. -/
private def mkSplitAlg {G K : Type*} [Group G] [Field K] {n : Nat}
    (X : FinGSet G n) (wt : Fin n → K)
    (hwt_ne : ∀ x, wt x ≠ 0) (hwt_inv : ∀ g x, wt (X.act g x) = wt x)
    (ω : ActionGroupoidCocycle2 G K X) : CrossedGAlgebra G K where
  d := fixDim X
  mul g h a b k :=
    let x := fixPt X (g * h) k
    if hg : X.act g x = x then
      if hh : X.act h x = x then
        a (fixIdx X g x hg) * b (fixIdx X h x hh) * ω.val x g h
      else 0
    else 0
  unit := fun _ => 1
  eps a := finSum (fun i => wt (fixPt X 1 i) * a i)
  eta g i k :=
    if fixPt X g i = fixPt X g⁻¹ k then
      (wt (fixPt X g i) * ω.val (fixPt X g i) g g⁻¹)⁻¹
    else 0
  rho h g a k :=
    let y := fixPt X (g⁻¹ * h * g) k
    let x := X.act g y
    let hx : X.act h x = x := act_conj_fix X (fixPt_spec X (g⁻¹ * h * g) k)
    a (fixIdx X h x hx) * (ω.val x h g * (ω.val x g (g⁻¹ * h * g))⁻¹)
  mul_add_left g h a₁ a₂ b := by
    funext k; simp only [addVec]
    split
    · split
      · rw [add_mul, add_mul]
      · rw [add_zero]
    · rw [add_zero]
  mul_smul_left g h c a b := by
    funext k; simp only [smulVec]
    split
    · split
      · ac_rfl
      · rw [mul_zero]
    · rw [mul_zero]
  mul_add_right g h a b₁ b₂ := by
    funext k; simp only [addVec]
    split
    · split
      · rw [mul_add, add_mul]
      · rw [add_zero]
    · rw [add_zero]
  mul_smul_right g h c a b := by
    funext k; simp only [smulVec]
    split
    · split
      · ac_rfl
      · rw [mul_zero]
    · rw [mul_zero]
  mul_assoc g h k a b c := by
    funext m
    rw [castSector_apply]
    dsimp only
    rw [fixPt_eq_rec X (mul_assoc g h k) m]
    generalize fixPt X (g * (h * k)) m = x
    by_cases hg : X.act g x = x
    · by_cases hh : X.act h x = x
      · by_cases hk : X.act k x = x
        · have hgh : X.act (g * h) x = x := by rw [X.mul_act, hh, hg]
          have hhk : X.act (h * k) x = x := by rw [X.mul_act, hk, hh]
          simp only [dif_pos hgh, dif_pos hk, dif_pos hg, dif_pos hhk, fixPt_fixIdx, dif_pos hh]
          have hcoc := ω.cocycle x g h k
          rw [act_inv_fix X hg] at hcoc
          calc a (fixIdx X g x hg) * b (fixIdx X h x hh) * ω.val x g h * c (fixIdx X k x hk) * ω.val x (g * h) k
              = a (fixIdx X g x hg) * b (fixIdx X h x hh) * c (fixIdx X k x hk) *
                  (ω.val x g h * ω.val x (g * h) k) := by ac_rfl
            _ = a (fixIdx X g x hg) * b (fixIdx X h x hh) * c (fixIdx X k x hk) *
                  (ω.val x g (h * k) * ω.val x h k) := by rw [hcoc]
            _ = a (fixIdx X g x hg) * (b (fixIdx X h x hh) * c (fixIdx X k x hk) * ω.val x h k) *
                  ω.val x g (h * k) := by ac_rfl
        · have hnhk : ¬ X.act (h * k) x = x := by
            intro h1; apply hk
            have h2 := congrArg (X.act h⁻¹) h1
            rw [X.mul_act, act_inv_cancel, act_inv_fix X hh] at h2
            exact h2
          simp only [dif_neg hk, dif_pos hg, dif_neg hnhk, dite_eq_right_iff, implies_true]
      · have hngh : ¬ X.act (g * h) x = x := by
          intro h1; apply hh
          have h2 := congrArg (X.act g⁻¹) h1
          rw [X.mul_act, act_inv_cancel, act_inv_fix X hg] at h2
          exact h2
        simp only [dif_neg hngh, dif_pos hg]
        split
        · simp only [fixPt_fixIdx, dif_neg hh, mul_zero, zero_mul]
        · rfl
    · simp only [dif_neg hg]
      split
      · split
        · simp only [fixPt_fixIdx, dif_neg hg, zero_mul]
        · rfl
      · rfl
  one_mul g a := by
    funext k
    rw [castSector_apply]
    rw [fixPt_eq_rec X (one_mul g) k]
    have h1 : X.act 1 (fixPt X g k) = fixPt X g k := X.one_act _
    have hg : X.act g (fixPt X g k) = fixPt X g k := fixPt_spec X g k
    rw [dif_pos h1, dif_pos hg, one_mul, ω.val_one_left, mul_one, fixIdx_fixPt]
  mul_one g a := by
    funext k
    rw [castSector_apply]
    rw [fixPt_eq_rec X (mul_one g) k]
    have hg : X.act g (fixPt X g k) = fixPt X g k := fixPt_spec X g k
    have h1 : X.act 1 (fixPt X g k) = fixPt X g k := X.one_act _
    rw [dif_pos hg, dif_pos h1, mul_one, ω.val_one_right, mul_one, fixIdx_fixPt]
  eps_add a b := by
    rw [← finSum_add]
    exact finSum_congr (fun i => by simp only [addVec, mul_add])
  eps_smul c a := by
    rw [← finSum_smul_left]
    exact finSum_congr (fun i => by simp only [smulVec]; ac_rfl)
  frobenius_symm g a b := by
    dsimp only
    apply finSum_congr; intro i
    rw [castSector_apply, castSector_apply]
    rw [fixPt_eq_rec X (mul_inv_cancel g) i, fixPt_eq_rec X (inv_mul_cancel g) i]
    let x := fixPt X 1 i
    by_cases hg : X.act g x = x
    · have hginv : X.act g⁻¹ x = x := act_inv_fix X hg
      rw [dif_pos hg, dif_pos hginv, dif_pos hginv, dif_pos hg, cocycle_inv_symm ω hg]
      ac_rfl
    · have hnginv : ¬ X.act g⁻¹ x = x := fun h => hg (by
        have h1 := act_inv_fix X h; rwa [inv_inv] at h1)
      rw [dif_neg hg, dif_neg hnginv]
  snake_left g a i := by
    dsimp only
    let x := fixPt X g i
    have hgx : X.act g x = x := fixPt_spec X g i
    have hginvx : X.act g⁻¹ x = x := act_inv_fix X hgx
    let k₀ := fixIdx X g⁻¹ x hginvx
    have hterm : ∀ k : Fin (fixDim X g⁻¹),
        (if x = fixPt X g⁻¹ k then (wt x * ω.val x g g⁻¹)⁻¹ else 0) *
          finSum (fun j => wt (fixPt X 1 j) *
            castSector (mul_inv_cancel g)
              (fun m => if hg : X.act g (fixPt X (g * g⁻¹) m) = fixPt X (g * g⁻¹) m then
                if hh : X.act g⁻¹ (fixPt X (g * g⁻¹) m) = fixPt X (g * g⁻¹) m then
                  a (fixIdx X g (fixPt X (g * g⁻¹) m) hg) *
                    stdBasis k (fixIdx X g⁻¹ (fixPt X (g * g⁻¹) m) hh) *
                    ω.val (fixPt X (g * g⁻¹) m) g g⁻¹
                else 0 else 0) j) =
        if k = k₀ then a i else 0 := by
      intro k
      by_cases hk : k = k₀
      · subst hk
        have hpt : fixPt X g⁻¹ k₀ = x := fixPt_fixIdx X g⁻¹ x hginvx
        rw [if_pos rfl, if_pos hpt.symm]
        have hsum : finSum (fun j : Fin (fixDim X 1) => wt (fixPt X 1 j) *
              castSector (mul_inv_cancel g)
                (fun m => if hg : X.act g (fixPt X (g * g⁻¹) m) = fixPt X (g * g⁻¹) m then
                  if hh : X.act g⁻¹ (fixPt X (g * g⁻¹) m) = fixPt X (g * g⁻¹) m then
                    a (fixIdx X g (fixPt X (g * g⁻¹) m) hg) *
                      stdBasis k₀ (fixIdx X g⁻¹ (fixPt X (g * g⁻¹) m) hh) *
                      ω.val (fixPt X (g * g⁻¹) m) g g⁻¹
                  else 0 else 0) j) =
            wt x * (a i * ω.val x g g⁻¹) := by
          let j₀ := fixIdx X 1 x (X.one_act x)
          have hinner : ∀ j : Fin (fixDim X 1),
              wt (fixPt X 1 j) *
                castSector (mul_inv_cancel g)
                  (fun m => if hg : X.act g (fixPt X (g * g⁻¹) m) = fixPt X (g * g⁻¹) m then
                    if hh : X.act g⁻¹ (fixPt X (g * g⁻¹) m) = fixPt X (g * g⁻¹) m then
                      a (fixIdx X g (fixPt X (g * g⁻¹) m) hg) *
                        stdBasis k₀ (fixIdx X g⁻¹ (fixPt X (g * g⁻¹) m) hh) *
                        ω.val (fixPt X (g * g⁻¹) m) g g⁻¹
                    else 0 else 0) j =
              if j = j₀ then wt x * (a i * ω.val x g g⁻¹) else 0 := by
            intro j
            rw [castSector_apply]
            rw [fixPt_eq_rec X (mul_inv_cancel g) j]
            by_cases hj : j = j₀
            · subst hj
              have hxj : fixPt X 1 j₀ = x := fixPt_fixIdx X 1 x (X.one_act x)
              simp only [hxj, dif_pos hgx, dif_pos hginvx, stdBasis]
              have hk0eq : fixIdx X g⁻¹ x hginvx = k₀ := rfl
              have hi_eq : fixIdx X g x hgx = i := fixIdx_fixPt X g i hgx
              rw [hk0eq, hi_eq, if_pos rfl, if_pos trivial, mul_one]
            · rw [if_neg hj]
              have hne : fixPt X 1 j ≠ x := by
                intro heq; apply hj; apply fixPt_inj X 1
                rw [heq, fixPt_fixIdx]
              split
              · split
                · rename_i hg1 hg2
                  have hkne : fixIdx X g⁻¹ (fixPt X 1 j) hg2 ≠ k₀ := by
                    intro heq; apply hne
                    have h1 := congrArg (fixPt X g⁻¹) heq
                    rw [fixPt_fixIdx, fixPt_fixIdx] at h1; exact h1
                  simp only [stdBasis, if_neg hkne, mul_zero, zero_mul]
                · rw [mul_zero]
              · rw [mul_zero]
          rw [finSum_congr hinner, finSum_ite_eq]
        rw [hsum]
        calc (wt x * ω.val x g g⁻¹)⁻¹ * (wt x * (a i * ω.val x g g⁻¹))
            = ((wt x * ω.val x g g⁻¹)⁻¹ * (wt x * ω.val x g g⁻¹)) * a i := by ac_rfl
          _ = a i := by rw [inv_mul_cancel₀ (mul_ne_zero (hwt_ne x) (ω.val_ne_zero x g g⁻¹)), one_mul]
      · have hne : x ≠ fixPt X g⁻¹ k := by
          intro heq; apply hk; apply fixPt_inj X g⁻¹
          rw [← heq, fixPt_fixIdx]
        rw [if_neg hk, if_neg hne, zero_mul]
    rw [finSum_congr hterm, finSum_ite_eq]
  snake_right g b k := by
    dsimp only
    let x := fixPt X g⁻¹ k
    have hginvx : X.act g⁻¹ x = x := fixPt_spec X g⁻¹ k
    have hgx : X.act g x = x := by
      have h1 := act_inv_fix X hginvx; rwa [inv_inv] at h1
    let i₀ := fixIdx X g x hgx
    have hterm : ∀ i : Fin (fixDim X g),
        (if fixPt X g i = x then (wt (fixPt X g i) * ω.val (fixPt X g i) g g⁻¹)⁻¹ else 0) *
          finSum (fun j => wt (fixPt X 1 j) *
            castSector (mul_inv_cancel g)
              (fun m => if hg : X.act g (fixPt X (g * g⁻¹) m) = fixPt X (g * g⁻¹) m then
                if hh : X.act g⁻¹ (fixPt X (g * g⁻¹) m) = fixPt X (g * g⁻¹) m then
                  stdBasis i (fixIdx X g (fixPt X (g * g⁻¹) m) hg) *
                    b (fixIdx X g⁻¹ (fixPt X (g * g⁻¹) m) hh) *
                    ω.val (fixPt X (g * g⁻¹) m) g g⁻¹
                else 0 else 0) j) =
        if i = i₀ then b k else 0 := by
      intro i
      by_cases hi : i = i₀
      · subst hi
        have hpt : fixPt X g i₀ = x := fixPt_fixIdx X g x hgx
        rw [if_pos rfl, if_pos hpt]
        have hsum : finSum (fun j : Fin (fixDim X 1) => wt (fixPt X 1 j) *
              castSector (mul_inv_cancel g)
                (fun m => if hg : X.act g (fixPt X (g * g⁻¹) m) = fixPt X (g * g⁻¹) m then
                  if hh : X.act g⁻¹ (fixPt X (g * g⁻¹) m) = fixPt X (g * g⁻¹) m then
                    stdBasis i₀ (fixIdx X g (fixPt X (g * g⁻¹) m) hg) *
                      b (fixIdx X g⁻¹ (fixPt X (g * g⁻¹) m) hh) *
                      ω.val (fixPt X (g * g⁻¹) m) g g⁻¹
                  else 0 else 0) j) =
            wt x * (b k * ω.val x g g⁻¹) := by
          let j₀ := fixIdx X 1 x (X.one_act x)
          have hinner : ∀ j : Fin (fixDim X 1),
              wt (fixPt X 1 j) *
                castSector (mul_inv_cancel g)
                  (fun m => if hg : X.act g (fixPt X (g * g⁻¹) m) = fixPt X (g * g⁻¹) m then
                    if hh : X.act g⁻¹ (fixPt X (g * g⁻¹) m) = fixPt X (g * g⁻¹) m then
                      stdBasis i₀ (fixIdx X g (fixPt X (g * g⁻¹) m) hg) *
                        b (fixIdx X g⁻¹ (fixPt X (g * g⁻¹) m) hh) *
                        ω.val (fixPt X (g * g⁻¹) m) g g⁻¹
                    else 0 else 0) j =
              if j = j₀ then wt x * (b k * ω.val x g g⁻¹) else 0 := by
            intro j
            rw [castSector_apply]
            rw [fixPt_eq_rec X (mul_inv_cancel g) j]
            by_cases hj : j = j₀
            · subst hj
              have hxj : fixPt X 1 j₀ = x := fixPt_fixIdx X 1 x (X.one_act x)
              simp only [hxj, dif_pos hgx, dif_pos hginvx, stdBasis]
              have hi0eq : fixIdx X g x hgx = i₀ := rfl
              have hk_eq : fixIdx X g⁻¹ x hginvx = k := fixIdx_fixPt X g⁻¹ k hginvx
              rw [hi0eq, hk_eq, if_pos rfl, if_pos trivial, one_mul]
            · rw [if_neg hj]
              have hne : fixPt X 1 j ≠ x := by
                intro heq; apply hj; apply fixPt_inj X 1
                rw [heq, fixPt_fixIdx]
              split
              · split
                · rename_i hg1 _
                  have hine : fixIdx X g (fixPt X 1 j) hg1 ≠ i₀ := by
                    intro heq; apply hne
                    have h1 := congrArg (fixPt X g) heq
                    rw [fixPt_fixIdx, fixPt_fixIdx] at h1; exact h1
                  simp only [stdBasis, if_neg hine, zero_mul, mul_zero]
                · rw [mul_zero]
              · rw [mul_zero]
          rw [finSum_congr hinner, finSum_ite_eq]
        rw [hsum, hpt]
        calc (wt x * ω.val x g g⁻¹)⁻¹ * (wt x * (b k * ω.val x g g⁻¹))
            = ((wt x * ω.val x g g⁻¹)⁻¹ * (wt x * ω.val x g g⁻¹)) * b k := by ac_rfl
          _ = b k := by rw [inv_mul_cancel₀ (mul_ne_zero (hwt_ne x) (ω.val_ne_zero x g g⁻¹)), one_mul]
      · have hne : fixPt X g i ≠ x := by
          intro heq; apply hi; apply fixPt_inj X g
          rw [heq, fixPt_fixIdx]
        rw [if_neg hi, if_neg hne, zero_mul]
    rw [finSum_congr hterm, finSum_ite_eq]
  rho_add h g a b := by
    funext k; simp only [addVec, add_mul]
  rho_smul h g c a := by
    funext k; simp only [smulVec]; ac_rfl
  rho_one h a := by
    funext k
    rw [castSector_apply]
    dsimp only
    have h1 : (1 : G)⁻¹ * h * 1 = h := by simp
    simp only [fixPt_eq_rec X h1 k, X.one_act, ω.val_one_right, ω.val_one_left, inv_one, mul_one, fixIdx_fixPt]
  rho_mul h g₁ g₂ a := by
    funext k
    rw [castSector_apply]
    dsimp only
    have harg : g₂⁻¹ * (g₁⁻¹ * h * g₁) * g₂ = (g₁ * g₂)⁻¹ * h * (g₁ * g₂) := by
      rw [mul_inv_rev]; simp only [mul_assoc]
    simp only [fixPt_eq_rec X harg k, fixPt_fixIdx, ← X.mul_act, mul_assoc]
    congr 1
    let z := fixPt X ((g₁ * g₂)⁻¹ * h * (g₁ * g₂)) k
    have hxfix : X.act h (X.act (g₁ * g₂) z) = X.act (g₁ * g₂) z :=
      act_conj_fix X (fixPt_spec X ((g₁ * g₂)⁻¹ * h * (g₁ * g₂)) k)
    have hcoc := cocycle_rho_mul ω (g₁ := g₁) (g₂ := g₂) hxfix
    have hyx : X.act g₁⁻¹ (X.act (g₁ * g₂) z) = X.act g₂ z := by
      rw [X.mul_act, act_inv_cancel]
    rw [hyx] at hcoc
    have harg2 : g₂⁻¹ * (g₁⁻¹ * (h * (g₁ * g₂))) = (g₁ * g₂)⁻¹ * (h * (g₁ * g₂)) := by
      rw [mul_inv_rev]; simp only [mul_assoc]
    simp only [mul_assoc] at hcoc ⊢
    rw [harg2]
    exact hcoc
  rho_preserves_mul h₁ h₂ g a b := by
    funext k
    rw [castSector_apply]
    dsimp only
    rw [fixPt_eq_rec X (by simp only [mul_assoc, mul_inv_cancel_left] :
      (g⁻¹ * h₁ * g) * (g⁻¹ * h₂ * g) = g⁻¹ * (h₁ * h₂) * g) k]
    have hiff1 : X.act (g⁻¹ * h₁ * g) (fixPt X (g⁻¹ * (h₁ * h₂) * g) k) = fixPt X (g⁻¹ * (h₁ * h₂) * g) k ↔
        X.act h₁ (X.act g (fixPt X (g⁻¹ * (h₁ * h₂) * g) k)) = X.act g (fixPt X (g⁻¹ * (h₁ * h₂) * g) k) := by
      constructor
      · intro h; exact act_conj_fix X h
      · intro h; have h1 := act_conj_fix_inv X (g := g) h; rwa [act_inv_cancel] at h1
    have hiff2 : X.act (g⁻¹ * h₂ * g) (fixPt X (g⁻¹ * (h₁ * h₂) * g) k) = fixPt X (g⁻¹ * (h₁ * h₂) * g) k ↔
        X.act h₂ (X.act g (fixPt X (g⁻¹ * (h₁ * h₂) * g) k)) = X.act g (fixPt X (g⁻¹ * (h₁ * h₂) * g) k) := by
      constructor
      · intro h; exact act_conj_fix X h
      · intro h; have h1 := act_conj_fix_inv X (g := g) h; rwa [act_inv_cancel] at h1
    by_cases hx1 : X.act h₁ (X.act g (fixPt X (g⁻¹ * (h₁ * h₂) * g) k)) = X.act g (fixPt X (g⁻¹ * (h₁ * h₂) * g) k)
    · by_cases hx2 : X.act h₂ (X.act g (fixPt X (g⁻¹ * (h₁ * h₂) * g) k)) = X.act g (fixPt X (g⁻¹ * (h₁ * h₂) * g) k)
      · have hy1 := hiff1.mpr hx1
        have hy2 := hiff2.mpr hx2
        simp only [dif_pos hy1, dif_pos hy2, fixPt_fixIdx, dif_pos hx1, dif_pos hx2]
        have hcoc := cocycle_rho_preserves_mul ω (h₂ := h₂) (g := g) hx1
        rw [act_inv_cancel] at hcoc
        calc a (fixIdx X h₁ (X.act g (fixPt X (g⁻¹ * (h₁ * h₂) * g) k)) hx1) *
              (ω.val (X.act g (fixPt X (g⁻¹ * (h₁ * h₂) * g) k)) h₁ g *
                (ω.val (X.act g (fixPt X (g⁻¹ * (h₁ * h₂) * g) k)) g (g⁻¹ * h₁ * g))⁻¹) *
              (b (fixIdx X h₂ (X.act g (fixPt X (g⁻¹ * (h₁ * h₂) * g) k)) hx2) *
                (ω.val (X.act g (fixPt X (g⁻¹ * (h₁ * h₂) * g) k)) h₂ g *
                  (ω.val (X.act g (fixPt X (g⁻¹ * (h₁ * h₂) * g) k)) g (g⁻¹ * h₂ * g))⁻¹)) *
              ω.val (fixPt X (g⁻¹ * (h₁ * h₂) * g) k) (g⁻¹ * h₁ * g) (g⁻¹ * h₂ * g)
            = a (fixIdx X h₁ _ hx1) * b (fixIdx X h₂ _ hx2) *
                ((ω.val _ h₁ g * (ω.val _ g (g⁻¹ * h₁ * g))⁻¹) *
                  (ω.val _ h₂ g * (ω.val _ g (g⁻¹ * h₂ * g))⁻¹) *
                  ω.val (fixPt X (g⁻¹ * (h₁ * h₂) * g) k) (g⁻¹ * h₁ * g) (g⁻¹ * h₂ * g)) := by ac_rfl
          _ = a (fixIdx X h₁ _ hx1) * b (fixIdx X h₂ _ hx2) *
                (ω.val _ h₁ h₂ * (ω.val _ (h₁ * h₂) g * (ω.val _ g (g⁻¹ * (h₁ * h₂) * g))⁻¹)) := by rw [hcoc]
          _ = a (fixIdx X h₁ _ hx1) * b (fixIdx X h₂ _ hx2) * ω.val _ h₁ h₂ *
                (ω.val _ (h₁ * h₂) g * (ω.val _ g (g⁻¹ * (h₁ * h₂) * g))⁻¹) := by ac_rfl
      · have hny2 : ¬ X.act (g⁻¹ * h₂ * g) (fixPt X (g⁻¹ * (h₁ * h₂) * g) k) = fixPt X (g⁻¹ * (h₁ * h₂) * g) k :=
          fun h => hx2 (hiff2.mp h)
        simp only [dif_pos (hiff1.mpr hx1), dif_neg hny2, fixPt_fixIdx, dif_pos hx1, dif_neg hx2, zero_mul]
    · have hny1 : ¬ X.act (g⁻¹ * h₁ * g) (fixPt X (g⁻¹ * (h₁ * h₂) * g) k) = fixPt X (g⁻¹ * (h₁ * h₂) * g) k :=
        fun h => hx1 (hiff1.mp h)
      simp only [dif_neg hny1, fixPt_fixIdx, dif_neg hx1, zero_mul]
  rho_preserves_unit g := by
    funext k
    rw [castSector_apply]
    dsimp only
    have h1 : g⁻¹ * (1 : G) * g = 1 := by simp
    have hw : ∀ z, ω.val z g (g⁻¹ * (1 : G) * g) = 1 := fun z => by rw [h1, ω.val_one_right]
    rw [ω.val_one_left, hw, inv_one, mul_one, one_mul]
  rho_preserves_eps g a := by
    dsimp only
    have h1 : g⁻¹ * (1 : G) * g = 1 := by simp
    have hsimp : ∀ i : Fin (fixDim X 1),
        wt (fixPt X 1 i) *
          castSector h1
            (fun k => a (fixIdx X 1 (X.act g (fixPt X (g⁻¹ * 1 * g) k))
              (act_conj_fix X (fixPt_spec X (g⁻¹ * 1 * g) k))) *
              (ω.val (X.act g (fixPt X (g⁻¹ * 1 * g) k)) 1 g *
                (ω.val (X.act g (fixPt X (g⁻¹ * 1 * g) k)) g (g⁻¹ * 1 * g))⁻¹)) i =
        wt (fixPt X 1 (fixIdx X 1 (X.act g (fixPt X 1 i)) (X.one_act _))) *
          a (fixIdx X 1 (X.act g (fixPt X 1 i)) (X.one_act _)) := by
      intro i
      rw [castSector_apply]
      simp only [fixPt_eq_rec X h1 i, ω.val_one_left, mul_one, inv_mul_cancel, ω.val_one_right,
        inv_one, fixPt_fixIdx, hwt_inv g (fixPt X 1 i)]
    rw [finSum_congr hsimp]
    -- Reindex bijection i ↦ fixIdx 1 (X.act g (fixPt 1 i))
    have hperm : ∀ {m : Nat} (f : Fin m → K) (e : Fin m → Fin m) (eInv : Fin m → Fin m)
        (_ : ∀ i, eInv (e i) = i) (_ : ∀ i, e (eInv i) = i),
        finSum (fun i => f (e i)) = finSum f := by
      intro m f e eInv hL hR
      have hstep : ∀ i : Fin m, f (e i) = finSum (fun j : Fin m => if j = e i then f j else 0) :=
        fun i => (finSum_ite_eq (e i) f).symm
      rw [finSum_congr hstep, finSum_comm]
      apply finSum_congr; intro j
      have h2 : finSum (fun i : Fin m => if j = e i then f j else 0) =
          finSum (fun i : Fin m => if i = eInv j then f j else 0) :=
        finSum_congr (fun i => by
          by_cases h : i = eInv j
          · subst h; rw [if_pos rfl, if_pos (hR j).symm]
          · have hne : j ≠ e i := fun heq => h (by rw [← hL i, ← heq])
            rw [if_neg h, if_neg hne])
      rw [h2, finSum_ite_eq]
    exact hperm (fun j => wt (fixPt X 1 j) * a j)
      (fun i => fixIdx X 1 (X.act g (fixPt X 1 i)) (X.one_act _))
      (fun j => fixIdx X 1 (X.act g⁻¹ (fixPt X 1 j)) (X.one_act _))
      (fun i => by apply fixPt_inj X 1; rw [fixPt_fixIdx, fixPt_fixIdx, act_inv_cancel])
      (fun j => by apply fixPt_inj X 1; rw [fixPt_fixIdx, fixPt_fixIdx, act_mul_inv_cancel])
  graded_comm g h a b := by
    funext k
    rw [castSector_apply]
    dsimp only
    rw [fixPt_eq_rec X (by simp only [← mul_assoc, mul_inv_cancel, one_mul] : g * h = h * (h⁻¹ * g * h)) k]
    by_cases hh : X.act h (fixPt X (h * (h⁻¹ * g * h)) k) = fixPt X (h * (h⁻¹ * g * h)) k
    · have hiff : X.act (h⁻¹ * g * h) (fixPt X (h * (h⁻¹ * g * h)) k) = fixPt X (h * (h⁻¹ * g * h)) k ↔
          X.act g (fixPt X (h * (h⁻¹ * g * h)) k) = fixPt X (h * (h⁻¹ * g * h)) k := by
        constructor
        · intro h1; have h2 := act_conj_fix X h1; rwa [hh] at h2
        · intro h1; have h2 := act_conj_fix_inv X (g := h) h1; rwa [act_inv_fix X hh] at h2
      by_cases hg : X.act g (fixPt X (h * (h⁻¹ * g * h)) k) = fixPt X (h * (h⁻¹ * g * h)) k
      · have hconj : X.act (h⁻¹ * g * h) (fixPt X (h * (h⁻¹ * g * h)) k) = fixPt X (h * (h⁻¹ * g * h)) k :=
          hiff.mpr hg
        simp only [dif_pos hg, dif_pos hconj, fixPt_fixIdx, hh]
        calc a (fixIdx X g (fixPt X (h * (h⁻¹ * g * h)) k) hg) *
              b (fixIdx X h (fixPt X (h * (h⁻¹ * g * h)) k) hh) *
              ω.val (fixPt X (h * (h⁻¹ * g * h)) k) g h
            = b (fixIdx X h (fixPt X (h * (h⁻¹ * g * h)) k) hh) *
                a (fixIdx X g (fixPt X (h * (h⁻¹ * g * h)) k) hg) *
                ω.val (fixPt X (h * (h⁻¹ * g * h)) k) g h *
                ((ω.val (fixPt X (h * (h⁻¹ * g * h)) k) h (h⁻¹ * g * h))⁻¹ *
                  ω.val (fixPt X (h * (h⁻¹ * g * h)) k) h (h⁻¹ * g * h)) := by
              rw [inv_mul_cancel₀ (ω.val_ne_zero (fixPt X (h * (h⁻¹ * g * h)) k) h (h⁻¹ * g * h)), mul_one]; ac_rfl
          _ = b (fixIdx X h _ hh) *
                (a (fixIdx X g _ hg) * (ω.val _ g h * (ω.val _ h (h⁻¹ * g * h))⁻¹)) *
                ω.val _ h (h⁻¹ * g * h) := by ac_rfl
      · have hnconj : ¬ X.act (h⁻¹ * g * h) (fixPt X (h * (h⁻¹ * g * h)) k) = fixPt X (h * (h⁻¹ * g * h)) k :=
          fun h1 => hg (hiff.mp h1)
        simp only [dif_neg hg, dif_pos hh, dif_neg hnconj]
    · simp only [dif_neg hh, dite_eq_right_iff, implies_true]
  rho_self g a := by
    funext k
    rw [castSector_apply]
    dsimp only
    have hg : g⁻¹ * g * g = g := by simp
    have hw : ∀ z, ω.val z g g * (ω.val z g (g⁻¹ * g * g))⁻¹ = 1 :=
      fun z => by rw [hg, mul_inv_cancel₀ (ω.val_ne_zero _ _ _)]
    simp only [fixPt_eq_rec X hg k, fixPt_spec X g k, hw, mul_one, fixIdx_fixPt]
  torus g h x := by
    dsimp only
    let c := g * h * g⁻¹ * h⁻¹
    let g' := (h⁻¹)⁻¹ * g * h⁻¹
    -- First simplify LHS: for each i, snake_left picks the i-th coordinate of (x * rho g h⁻¹ (stdBasis i))
    have hlhs : ∀ i : Fin (fixDim X g),
        finSum (fun k : Fin (fixDim X g⁻¹) =>
          (if fixPt X g i = fixPt X g⁻¹ k then (wt (fixPt X g i) * ω.val (fixPt X g i) g g⁻¹)⁻¹ else 0) *
            finSum (fun j : Fin (fixDim X 1) => wt (fixPt X 1 j) *
              castSector (mul_inv_cancel g)
                (fun m => if hg1 : X.act g (fixPt X (g * g⁻¹) m) = fixPt X (g * g⁻¹) m then
                  if hg2 : X.act g⁻¹ (fixPt X (g * g⁻¹) m) = fixPt X (g * g⁻¹) m then
                    (castSector (by simp only [c, g', inv_inv, mul_assoc, inv_mul_cancel_left, mul_one, mul_inv_cancel] : c * g' = g)
                      (fun r => if hc1 : X.act c (fixPt X (c * g') r) = fixPt X (c * g') r then
                        if hc2 : X.act g' (fixPt X (c * g') r) = fixPt X (c * g') r then
                          x (fixIdx X c (fixPt X (c * g') r) hc1) *
                            (stdBasis i (fixIdx X g (X.act h⁻¹ (fixPt X g' (fixIdx X g' (fixPt X (c * g') r) hc2)))
                              (act_conj_fix X (fixPt_spec X g' _))) *
                              (ω.val (X.act h⁻¹ (fixPt X g' (fixIdx X g' (fixPt X (c * g') r) hc2))) g h⁻¹ *
                                (ω.val (X.act h⁻¹ (fixPt X g' (fixIdx X g' (fixPt X (c * g') r) hc2))) h⁻¹ g')⁻¹)) *
                            ω.val (fixPt X (c * g') r) c g'
                        else 0 else 0)) (fixIdx X g (fixPt X (g * g⁻¹) m) hg1) *
                      stdBasis k (fixIdx X g⁻¹ (fixPt X (g * g⁻¹) m) hg2) *
                      ω.val (fixPt X (g * g⁻¹) m) g g⁻¹
                  else 0 else 0) j)) =
        if hh : X.act h (fixPt X g i) = fixPt X g i then
          x (fixIdx X c (fixPt X g i) (by simp only [c, X.mul_act, act_inv_fix X hh, act_inv_fix X (fixPt_spec X g i), hh, fixPt_spec X g i])) *
            (ω.val (fixPt X g i) c g' * (ω.val (fixPt X g i) g h⁻¹ * (ω.val (fixPt X g i) h⁻¹ g')⁻¹))
        else 0 := by
      intro i
      let y := fixPt X g i
      have hgy : X.act g y = y := fixPt_spec X g i
      have hginvy : X.act g⁻¹ y = y := act_inv_fix X hgy
      let k₀ := fixIdx X g⁻¹ y hginvy
      have hsumk : ∀ k : Fin (fixDim X g⁻¹),
          (if y = fixPt X g⁻¹ k then (wt y * ω.val y g g⁻¹)⁻¹ else 0) *
            finSum (fun j : Fin (fixDim X 1) => wt (fixPt X 1 j) *
              castSector (mul_inv_cancel g)
                (fun m => if hg1 : X.act g (fixPt X (g * g⁻¹) m) = fixPt X (g * g⁻¹) m then
                  if hg2 : X.act g⁻¹ (fixPt X (g * g⁻¹) m) = fixPt X (g * g⁻¹) m then
                    (castSector (by simp only [c, g', inv_inv, mul_assoc, inv_mul_cancel_left, mul_one, mul_inv_cancel] : c * g' = g)
                      (fun r => if hc1 : X.act c (fixPt X (c * g') r) = fixPt X (c * g') r then
                        if hc2 : X.act g' (fixPt X (c * g') r) = fixPt X (c * g') r then
                          x (fixIdx X c (fixPt X (c * g') r) hc1) *
                            (stdBasis i (fixIdx X g (X.act h⁻¹ (fixPt X g' (fixIdx X g' (fixPt X (c * g') r) hc2)))
                              (act_conj_fix X (fixPt_spec X g' _))) *
                              (ω.val (X.act h⁻¹ (fixPt X g' (fixIdx X g' (fixPt X (c * g') r) hc2))) g h⁻¹ *
                                (ω.val (X.act h⁻¹ (fixPt X g' (fixIdx X g' (fixPt X (c * g') r) hc2))) h⁻¹ g')⁻¹)) *
                            ω.val (fixPt X (c * g') r) c g'
                        else 0 else 0)) (fixIdx X g (fixPt X (g * g⁻¹) m) hg1) *
                      stdBasis k (fixIdx X g⁻¹ (fixPt X (g * g⁻¹) m) hg2) *
                      ω.val (fixPt X (g * g⁻¹) m) g g⁻¹
                  else 0 else 0) j) =
          if k = k₀ then
            if hh : X.act h y = y then
              x (fixIdx X c y (by simp only [c, X.mul_act, act_inv_fix X hh, hginvy, hh, hgy])) *
                (ω.val y c g' * (ω.val y g h⁻¹ * (ω.val y h⁻¹ g')⁻¹))
            else 0
          else 0 := by
        intro k
        by_cases hk : k = k₀
        · subst hk
          have hptk : fixPt X g⁻¹ k₀ = y := fixPt_fixIdx X g⁻¹ y hginvy
          rw [if_pos rfl, if_pos hptk.symm]
          let j₀ := fixIdx X 1 y (X.one_act y)
          have hsumj : finSum (fun j : Fin (fixDim X 1) => wt (fixPt X 1 j) *
                castSector (mul_inv_cancel g)
                  (fun m => if hg1 : X.act g (fixPt X (g * g⁻¹) m) = fixPt X (g * g⁻¹) m then
                    if hg2 : X.act g⁻¹ (fixPt X (g * g⁻¹) m) = fixPt X (g * g⁻¹) m then
                      (castSector (by simp only [c, g', inv_inv, mul_assoc, inv_mul_cancel_left, mul_one, mul_inv_cancel] : c * g' = g)
                        (fun r => if hc1 : X.act c (fixPt X (c * g') r) = fixPt X (c * g') r then
                          if hc2 : X.act g' (fixPt X (c * g') r) = fixPt X (c * g') r then
                            x (fixIdx X c (fixPt X (c * g') r) hc1) *
                              (stdBasis i (fixIdx X g (X.act h⁻¹ (fixPt X g' (fixIdx X g' (fixPt X (c * g') r) hc2)))
                                (act_conj_fix X (fixPt_spec X g' _))) *
                                (ω.val (X.act h⁻¹ (fixPt X g' (fixIdx X g' (fixPt X (c * g') r) hc2))) g h⁻¹ *
                                  (ω.val (X.act h⁻¹ (fixPt X g' (fixIdx X g' (fixPt X (c * g') r) hc2))) h⁻¹ g')⁻¹)) *
                              ω.val (fixPt X (c * g') r) c g'
                          else 0 else 0)) (fixIdx X g (fixPt X (g * g⁻¹) m) hg1) *
                        stdBasis k₀ (fixIdx X g⁻¹ (fixPt X (g * g⁻¹) m) hg2) *
                        ω.val (fixPt X (g * g⁻¹) m) g g⁻¹
                    else 0 else 0) j) =
              wt y * ω.val y g g⁻¹ *
                (if hh : X.act h y = y then
                  x (fixIdx X c y (by simp only [c, X.mul_act, act_inv_fix X hh, hginvy, hh, hgy])) *
                    (ω.val y c g' * (ω.val y g h⁻¹ * (ω.val y h⁻¹ g')⁻¹))
                else 0) := by
            have hinner : ∀ j : Fin (fixDim X 1),
                wt (fixPt X 1 j) *
                  castSector (mul_inv_cancel g)
                    (fun m => if hg1 : X.act g (fixPt X (g * g⁻¹) m) = fixPt X (g * g⁻¹) m then
                      if hg2 : X.act g⁻¹ (fixPt X (g * g⁻¹) m) = fixPt X (g * g⁻¹) m then
                        (castSector (by simp only [c, g', inv_inv, mul_assoc, inv_mul_cancel_left, mul_one, mul_inv_cancel] : c * g' = g)
                          (fun r => if hc1 : X.act c (fixPt X (c * g') r) = fixPt X (c * g') r then
                            if hc2 : X.act g' (fixPt X (c * g') r) = fixPt X (c * g') r then
                              x (fixIdx X c (fixPt X (c * g') r) hc1) *
                                (stdBasis i (fixIdx X g (X.act h⁻¹ (fixPt X g' (fixIdx X g' (fixPt X (c * g') r) hc2)))
                                  (act_conj_fix X (fixPt_spec X g' _))) *
                                  (ω.val (X.act h⁻¹ (fixPt X g' (fixIdx X g' (fixPt X (c * g') r) hc2))) g h⁻¹ *
                                    (ω.val (X.act h⁻¹ (fixPt X g' (fixIdx X g' (fixPt X (c * g') r) hc2))) h⁻¹ g')⁻¹)) *
                                ω.val (fixPt X (c * g') r) c g'
                            else 0 else 0)) (fixIdx X g (fixPt X (g * g⁻¹) m) hg1) *
                          stdBasis k₀ (fixIdx X g⁻¹ (fixPt X (g * g⁻¹) m) hg2) *
                          ω.val (fixPt X (g * g⁻¹) m) g g⁻¹
                      else 0 else 0) j =
                if j = j₀ then
                  wt y * ω.val y g g⁻¹ *
                    (if hh : X.act h y = y then
                      x (fixIdx X c y (by simp only [c, X.mul_act, act_inv_fix X hh, hginvy, hh, hgy])) *
                        (ω.val y c g' * (ω.val y g h⁻¹ * (ω.val y h⁻¹ g')⁻¹))
                    else 0)
                else 0 := by
              intro j
              rw [castSector_apply]
              rw [fixPt_eq_rec X (mul_inv_cancel g) j]
              by_cases hj : j = j₀
              · subst hj
                have hxj : fixPt X 1 j₀ = y := fixPt_fixIdx X 1 y (X.one_act y)
                rw [if_pos rfl, hxj, dif_pos hgy, dif_pos hginvy]
                have hk0eq : fixIdx X g⁻¹ y hginvy = k₀ := rfl
                rw [hk0eq, stdBasis, if_pos rfl, mul_one, castSector_apply]
                rw [fixPt_eq_rec X (by simp only [c, g', inv_inv, mul_assoc, inv_mul_cancel_left, mul_one, mul_inv_cancel] : c * g' = g),
                  fixPt_fixIdx]
                by_cases hh : X.act h y = y
                · have hcy : X.act c y = y := by simp only [c, X.mul_act, act_inv_fix X hh, hginvy, hh, hgy]
                  have hg'y : X.act g' y = y := by simp only [g', inv_inv, X.mul_act, act_inv_fix X hh, hgy, hh]
                  simp only [dif_pos hcy, dif_pos hg'y, dif_pos hh, fixPt_fixIdx, act_inv_fix X hh, stdBasis]
                  have hi_eq : fixIdx X g y hgy = i := fixIdx_fixPt X g i hgy
                  rw [hi_eq, if_pos rfl, one_mul]
                  ac_rfl
                · rw [dif_neg hh, mul_zero]
                  split
                  · split
                    · rename_i hc1 hc2
                      simp only [fixPt_fixIdx]
                      have hne : fixIdx X g (X.act h⁻¹ y) (act_conj_fix X hc2) ≠ i := by
                        intro heq; apply hh
                        have h1 := congrArg (fixPt X g) heq
                        rw [fixPt_fixIdx] at h1
                        have h2 := congrArg (X.act h) h1
                        rw [act_mul_inv_cancel] at h2
                        exact h2.symm
                      simp only [stdBasis]
                      rw [if_neg hne, zero_mul, mul_zero, zero_mul, zero_mul, mul_zero]
                    · simp only [zero_mul, mul_zero]
                  · simp only [zero_mul, mul_zero]
              · rw [if_neg hj]
                have hne : fixPt X 1 j ≠ y := by
                  intro heq; apply hj; apply fixPt_inj X 1; rw [heq, fixPt_fixIdx]
                split
                · split
                  · rename_i hg1 hg2
                    have hkne : fixIdx X g⁻¹ (fixPt X 1 j) hg2 ≠ k₀ := by
                      intro heq; apply hne
                      have h1 := congrArg (fixPt X g⁻¹) heq
                      rw [fixPt_fixIdx, fixPt_fixIdx] at h1; exact h1
                    simp only [stdBasis, if_neg hkne, mul_zero, zero_mul]
                  · rw [mul_zero]
                · rw [mul_zero]
            rw [finSum_congr hinner, finSum_ite_eq]
          rw [hsumj, ← mul_assoc, inv_mul_cancel₀ (mul_ne_zero (hwt_ne y) (ω.val_ne_zero y g g⁻¹)), one_mul]
        · have hne : y ≠ fixPt X g⁻¹ k := by
            intro heq; apply hk; apply fixPt_inj X g⁻¹; rw [← heq, fixPt_fixIdx]
          rw [if_neg hk, if_neg hne, zero_mul]
      rw [finSum_congr hsumk, finSum_ite_eq]
    -- Similarly simplify RHS
    have hrhs : ∀ j : Fin (fixDim X h),
        finSum (fun l : Fin (fixDim X h⁻¹) =>
          (if fixPt X h j = fixPt X h⁻¹ l then (wt (fixPt X h j) * ω.val (fixPt X h j) h h⁻¹)⁻¹ else 0) *
            finSum (fun m : Fin (fixDim X 1) => wt (fixPt X 1 m) *
              castSector (mul_inv_cancel h)
                (fun r => if hh1 : X.act h (fixPt X (h * h⁻¹) r) = fixPt X (h * h⁻¹) r then
                  if hh2 : X.act h⁻¹ (fixPt X (h * h⁻¹) r) = fixPt X (h * h⁻¹) r then
                    (castSector (by simp only [c, mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left] : g⁻¹ * (c * h) * g = h)
                      (fun s =>
                        (if hc1 : X.act c (X.act g (fixPt X (g⁻¹ * (c * h) * g) s)) = X.act g (fixPt X (g⁻¹ * (c * h) * g) s) then
                          if hc2 : X.act h (X.act g (fixPt X (g⁻¹ * (c * h) * g) s)) = X.act g (fixPt X (g⁻¹ * (c * h) * g) s) then
                            x (fixIdx X c (X.act g (fixPt X (g⁻¹ * (c * h) * g) s)) hc1) *
                              stdBasis j (fixIdx X h (X.act g (fixPt X (g⁻¹ * (c * h) * g) s)) hc2) *
                              ω.val (X.act g (fixPt X (g⁻¹ * (c * h) * g) s)) c h
                          else 0 else 0) *
                        (ω.val (X.act g (fixPt X (g⁻¹ * (c * h) * g) s)) (c * h) g *
                          (ω.val (X.act g (fixPt X (g⁻¹ * (c * h) * g) s)) g (g⁻¹ * (c * h) * g))⁻¹)))
                      (fixIdx X h (fixPt X (h * h⁻¹) r) hh1) *
                      stdBasis l (fixIdx X h⁻¹ (fixPt X (h * h⁻¹) r) hh2) *
                      ω.val (fixPt X (h * h⁻¹) r) h h⁻¹
                  else 0 else 0) m)) =
        if hg : X.act g (fixPt X h j) = fixPt X h j then
          x (fixIdx X c (fixPt X h j) (by simp only [c, X.mul_act, act_inv_fix X (fixPt_spec X h j), act_inv_fix X hg, fixPt_spec X h j, hg])) *
            (ω.val (fixPt X h j) c h * (ω.val (fixPt X h j) (c * h) g * (ω.val (fixPt X h j) g h)⁻¹))
        else 0 := by
      intro j
      let y := fixPt X h j
      have hhy : X.act h y = y := fixPt_spec X h j
      have hhinvy : X.act h⁻¹ y = y := act_inv_fix X hhy
      let l₀ := fixIdx X h⁻¹ y hhinvy
      have hsuml : ∀ l : Fin (fixDim X h⁻¹),
          (if y = fixPt X h⁻¹ l then (wt y * ω.val y h h⁻¹)⁻¹ else 0) *
            finSum (fun m : Fin (fixDim X 1) => wt (fixPt X 1 m) *
              castSector (mul_inv_cancel h)
                (fun r => if hh1 : X.act h (fixPt X (h * h⁻¹) r) = fixPt X (h * h⁻¹) r then
                  if hh2 : X.act h⁻¹ (fixPt X (h * h⁻¹) r) = fixPt X (h * h⁻¹) r then
                    (castSector (by simp only [c, mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left] : g⁻¹ * (c * h) * g = h)
                      (fun s =>
                        (if hc1 : X.act c (X.act g (fixPt X (g⁻¹ * (c * h) * g) s)) = X.act g (fixPt X (g⁻¹ * (c * h) * g) s) then
                          if hc2 : X.act h (X.act g (fixPt X (g⁻¹ * (c * h) * g) s)) = X.act g (fixPt X (g⁻¹ * (c * h) * g) s) then
                            x (fixIdx X c (X.act g (fixPt X (g⁻¹ * (c * h) * g) s)) hc1) *
                              stdBasis j (fixIdx X h (X.act g (fixPt X (g⁻¹ * (c * h) * g) s)) hc2) *
                              ω.val (X.act g (fixPt X (g⁻¹ * (c * h) * g) s)) c h
                          else 0 else 0) *
                        (ω.val (X.act g (fixPt X (g⁻¹ * (c * h) * g) s)) (c * h) g *
                          (ω.val (X.act g (fixPt X (g⁻¹ * (c * h) * g) s)) g (g⁻¹ * (c * h) * g))⁻¹)))
                      (fixIdx X h (fixPt X (h * h⁻¹) r) hh1) *
                      stdBasis l (fixIdx X h⁻¹ (fixPt X (h * h⁻¹) r) hh2) *
                      ω.val (fixPt X (h * h⁻¹) r) h h⁻¹
                  else 0 else 0) m) =
          if l = l₀ then
            if hg : X.act g y = y then
              x (fixIdx X c y (by simp only [c, X.mul_act, hhinvy, act_inv_fix X hg, hhy, hg])) *
                (ω.val y c h * (ω.val y (c * h) g * (ω.val y g h)⁻¹))
            else 0
          else 0 := by
        intro l
        by_cases hl : l = l₀
        · subst hl
          have hptl : fixPt X h⁻¹ l₀ = y := fixPt_fixIdx X h⁻¹ y hhinvy
          rw [if_pos rfl, if_pos hptl.symm]
          let m₀ := fixIdx X 1 y (X.one_act y)
          have hsumm : finSum (fun m : Fin (fixDim X 1) => wt (fixPt X 1 m) *
                castSector (mul_inv_cancel h)
                  (fun r => if hh1 : X.act h (fixPt X (h * h⁻¹) r) = fixPt X (h * h⁻¹) r then
                    if hh2 : X.act h⁻¹ (fixPt X (h * h⁻¹) r) = fixPt X (h * h⁻¹) r then
                      (castSector (by simp only [c, mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left] : g⁻¹ * (c * h) * g = h)
                        (fun s =>
                          (if hc1 : X.act c (X.act g (fixPt X (g⁻¹ * (c * h) * g) s)) = X.act g (fixPt X (g⁻¹ * (c * h) * g) s) then
                            if hc2 : X.act h (X.act g (fixPt X (g⁻¹ * (c * h) * g) s)) = X.act g (fixPt X (g⁻¹ * (c * h) * g) s) then
                              x (fixIdx X c (X.act g (fixPt X (g⁻¹ * (c * h) * g) s)) hc1) *
                                stdBasis j (fixIdx X h (X.act g (fixPt X (g⁻¹ * (c * h) * g) s)) hc2) *
                                ω.val (X.act g (fixPt X (g⁻¹ * (c * h) * g) s)) c h
                            else 0 else 0) *
                          (ω.val (X.act g (fixPt X (g⁻¹ * (c * h) * g) s)) (c * h) g *
                            (ω.val (X.act g (fixPt X (g⁻¹ * (c * h) * g) s)) g (g⁻¹ * (c * h) * g))⁻¹)))
                        (fixIdx X h (fixPt X (h * h⁻¹) r) hh1) *
                        stdBasis l₀ (fixIdx X h⁻¹ (fixPt X (h * h⁻¹) r) hh2) *
                        ω.val (fixPt X (h * h⁻¹) r) h h⁻¹
                    else 0 else 0) m) =
              wt y * ω.val y h h⁻¹ *
                (if hg : X.act g y = y then
                  x (fixIdx X c y (by simp only [c, X.mul_act, hhinvy, act_inv_fix X hg, hhy, hg])) *
                    (ω.val y c h * (ω.val y (c * h) g * (ω.val y g h)⁻¹))
                else 0) := by
            have hinner : ∀ m : Fin (fixDim X 1),
                wt (fixPt X 1 m) *
                  castSector (mul_inv_cancel h)
                    (fun r => if hh1 : X.act h (fixPt X (h * h⁻¹) r) = fixPt X (h * h⁻¹) r then
                      if hh2 : X.act h⁻¹ (fixPt X (h * h⁻¹) r) = fixPt X (h * h⁻¹) r then
                        (castSector (by simp only [c, mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left] : g⁻¹ * (c * h) * g = h)
                          (fun s =>
                            (if hc1 : X.act c (X.act g (fixPt X (g⁻¹ * (c * h) * g) s)) = X.act g (fixPt X (g⁻¹ * (c * h) * g) s) then
                              if hc2 : X.act h (X.act g (fixPt X (g⁻¹ * (c * h) * g) s)) = X.act g (fixPt X (g⁻¹ * (c * h) * g) s) then
                                x (fixIdx X c (X.act g (fixPt X (g⁻¹ * (c * h) * g) s)) hc1) *
                                  stdBasis j (fixIdx X h (X.act g (fixPt X (g⁻¹ * (c * h) * g) s)) hc2) *
                                  ω.val (X.act g (fixPt X (g⁻¹ * (c * h) * g) s)) c h
                              else 0 else 0) *
                            (ω.val (X.act g (fixPt X (g⁻¹ * (c * h) * g) s)) (c * h) g *
                              (ω.val (X.act g (fixPt X (g⁻¹ * (c * h) * g) s)) g (g⁻¹ * (c * h) * g))⁻¹)))
                          (fixIdx X h (fixPt X (h * h⁻¹) r) hh1) *
                          stdBasis l₀ (fixIdx X h⁻¹ (fixPt X (h * h⁻¹) r) hh2) *
                          ω.val (fixPt X (h * h⁻¹) r) h h⁻¹
                      else 0 else 0) m =
                if m = m₀ then
                  wt y * ω.val y h h⁻¹ *
                    (if hg : X.act g y = y then
                      x (fixIdx X c y (by simp only [c, X.mul_act, hhinvy, act_inv_fix X hg, hhy, hg])) *
                        (ω.val y c h * (ω.val y (c * h) g * (ω.val y g h)⁻¹))
                    else 0)
                else 0 := by
              intro m
              rw [castSector_apply]
              rw [fixPt_eq_rec X (mul_inv_cancel h) m]
              by_cases hm : m = m₀
              · subst hm
                have hxm : fixPt X 1 m₀ = y := fixPt_fixIdx X 1 y (X.one_act y)
                rw [if_pos rfl, hxm, dif_pos hhy, dif_pos hhinvy]
                have hl0eq : fixIdx X h⁻¹ y hhinvy = l₀ := rfl
                rw [hl0eq, stdBasis, if_pos rfl, mul_one, castSector_apply]
                have hgh_eq : g⁻¹ * (c * h) * g = h := by
                  simp only [c, mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left]
                rw [fixPt_eq_rec X hgh_eq, fixPt_fixIdx]
                by_cases hg : X.act g y = y
                · have hcy : X.act c y = y := by simp only [c, X.mul_act, hhinvy, act_inv_fix X hg, hhy, hg]
                  simp only [hg, dif_pos hcy, dif_pos hhy, stdBasis, hgh_eq]
                  have hj_eq : fixIdx X h y hhy = j := fixIdx_fixPt X h j hhy
                  rw [hj_eq, if_pos rfl, dif_pos trivial, mul_one]
                  ac_rfl
                · rw [dif_neg hg, mul_zero]
                  split
                  · split
                    · rename_i hc1 hc2
                      have hne : fixIdx X h (X.act g y) hc2 ≠ j := by
                        intro heq; apply hg
                        have h1 := congrArg (fixPt X h) heq
                        rw [fixPt_fixIdx] at h1; exact h1
                      simp only [stdBasis, if_neg hne, mul_zero, zero_mul]
                    · simp only [zero_mul, mul_zero]
                  · simp only [zero_mul, mul_zero]
              · rw [if_neg hm]
                have hne : fixPt X 1 m ≠ y := by
                  intro heq; apply hm; apply fixPt_inj X 1; rw [heq, fixPt_fixIdx]
                split
                · split
                  · rename_i hh1 hh2
                    have hlne : fixIdx X h⁻¹ (fixPt X 1 m) hh2 ≠ l₀ := by
                      intro heq; apply hne
                      have h1 := congrArg (fixPt X h⁻¹) heq
                      rw [fixPt_fixIdx, fixPt_fixIdx] at h1; exact h1
                    simp only [stdBasis, if_neg hlne, mul_zero, zero_mul]
                  · rw [mul_zero]
                · rw [mul_zero]
            rw [finSum_congr hinner, finSum_ite_eq]
          rw [hsumm, ← mul_assoc, inv_mul_cancel₀ (mul_ne_zero (hwt_ne y) (ω.val_ne_zero y h h⁻¹)), one_mul]
        · have hne : y ≠ fixPt X h⁻¹ l := by
            intro heq; apply hl; apply fixPt_inj X h⁻¹; rw [← heq, fixPt_fixIdx]
          rw [if_neg hl, if_neg hne, zero_mul]
      rw [finSum_congr hsuml, finSum_ite_eq]
    have hgoal_rhs :
        (finSum fun j : Fin (fixDim X h) =>
          finSum fun l : Fin (fixDim X h⁻¹) =>
            (if fixPt X h j = fixPt X h⁻¹ l then (wt (fixPt X h j) * ω.val (fixPt X h j) h h⁻¹)⁻¹ else 0) *
              finSum fun m : Fin (fixDim X 1) => wt (fixPt X 1 m) *
                castSector (mul_inv_cancel h)
                  (fun r => if hh1 : X.act h (fixPt X (h * h⁻¹) r) = fixPt X (h * h⁻¹) r then
                    if hh2 : X.act h⁻¹ (fixPt X (h * h⁻¹) r) = fixPt X (h * h⁻¹) r then
                      (castSector (by simp only [c, mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left] : g⁻¹ * (c * h) * g = h)
                        (fun s =>
                          (if hc1 : X.act c (fixPt X (c * h) (fixIdx X (c * h) (X.act g (fixPt X (g⁻¹ * (c * h) * g) s)) (act_conj_fix X (fixPt_spec X (g⁻¹ * (c * h) * g) s)))) =
                              fixPt X (c * h) (fixIdx X (c * h) (X.act g (fixPt X (g⁻¹ * (c * h) * g) s)) (act_conj_fix X (fixPt_spec X (g⁻¹ * (c * h) * g) s))) then
                            if hc2 : X.act h (fixPt X (c * h) (fixIdx X (c * h) (X.act g (fixPt X (g⁻¹ * (c * h) * g) s)) (act_conj_fix X (fixPt_spec X (g⁻¹ * (c * h) * g) s)))) =
                                fixPt X (c * h) (fixIdx X (c * h) (X.act g (fixPt X (g⁻¹ * (c * h) * g) s)) (act_conj_fix X (fixPt_spec X (g⁻¹ * (c * h) * g) s))) then
                              x (fixIdx X c (fixPt X (c * h) (fixIdx X (c * h) (X.act g (fixPt X (g⁻¹ * (c * h) * g) s)) (act_conj_fix X (fixPt_spec X (g⁻¹ * (c * h) * g) s)))) hc1) *
                                stdBasis j (fixIdx X h (fixPt X (c * h) (fixIdx X (c * h) (X.act g (fixPt X (g⁻¹ * (c * h) * g) s)) (act_conj_fix X (fixPt_spec X (g⁻¹ * (c * h) * g) s)))) hc2) *
                                ω.val (fixPt X (c * h) (fixIdx X (c * h) (X.act g (fixPt X (g⁻¹ * (c * h) * g) s)) (act_conj_fix X (fixPt_spec X (g⁻¹ * (c * h) * g) s)))) c h
                            else 0 else 0) *
                          (ω.val (X.act g (fixPt X (g⁻¹ * (c * h) * g) s)) (c * h) g *
                            (ω.val (X.act g (fixPt X (g⁻¹ * (c * h) * g) s)) g (g⁻¹ * (c * h) * g))⁻¹)))
                        (fixIdx X h (fixPt X (h * h⁻¹) r) hh1) *
                        stdBasis l (fixIdx X h⁻¹ (fixPt X (h * h⁻¹) r) hh2) *
                        ω.val (fixPt X (h * h⁻¹) r) h h⁻¹
                    else 0 else 0) m) =
        finSum (fun j : Fin (fixDim X h) =>
          if hg : X.act g (fixPt X h j) = fixPt X h j then
            x (fixIdx X c (fixPt X h j) (by simp only [c, X.mul_act, act_inv_fix X (fixPt_spec X h j), act_inv_fix X hg, fixPt_spec X h j, hg])) *
              (ω.val (fixPt X h j) c h * (ω.val (fixPt X h j) (c * h) g * (ω.val (fixPt X h j) g h)⁻¹))
          else 0) := by
      simp only [fixPt_fixIdx]
      exact finSum_congr hrhs
    rw [finSum_congr hlhs, hgoal_rhs]
    -- Both sums equal the sum over all y : Fin n with g • y = y ∧ h • y = y!
    have hsum_eq : ∀ (p : Fin n → Bool) (f : Fin n → K) (f' : Fin (finCount p) → K),
        (∀ i, f' i = f (finFilterTo p i).1) →
        (∀ y, p y = false → f y = 0) →
        finSum f' = finSum f := by
      intro p f f' hf' hzero
      rw [finSum_congr hf']
      have h1 : ∀ y : Fin n, f y = finSum (fun i : Fin (finCount p) => if (finFilterTo p i).1 = y then f y else 0) := by
        intro y
        cases hp : p y
        · rw [hzero y hp]
          symm
          rw [finSum_congr (fun i => by
            have hne : (finFilterTo p i).1 ≠ y := fun heq => by
              have h2 := (finFilterTo p i).2; rw [heq, hp] at h2; cases h2
            rw [if_neg hne]), finSum_zero]
        · let i₀ := finFilterInv p ⟨y, hp⟩
          have h2 : finSum (fun i : Fin (finCount p) => if (finFilterTo p i).1 = y then f y else 0) =
              finSum (fun i : Fin (finCount p) => if i = i₀ then f y else 0) :=
            finSum_congr (fun i => by
              by_cases hi : i = i₀
              · subst hi
                have h3 : (finFilterTo p i₀).1 = y := congrArg Subtype.val (finFilterTo_finFilterInv p ⟨y, hp⟩)
                rw [if_pos rfl, if_pos h3]
              · have hne : (finFilterTo p i).1 ≠ y := fun heq => hi (by
                  apply finFilterTo_inj p
                  rw [heq, congrArg Subtype.val (finFilterTo_finFilterInv p ⟨y, hp⟩)])
                rw [if_neg hi, if_neg hne])
          rw [h2, finSum_ite_eq]
      conv_rhs => rw [finSum_congr h1]
      rw [finSum_comm]
      apply finSum_congr; intro i
      exact (finSum_ite_eq' (finFilterTo p i).1 f).symm
    let common : Fin n → K := fun y =>
      if hg : X.act g y = y then
        if hh : X.act h y = y then
          x (fixIdx X c y (by simp only [c, X.mul_act, act_inv_fix X hh, act_inv_fix X hg, hh, hg])) *
            (ω.val y c h * (ω.val y (c * h) g * (ω.val y g h)⁻¹))
        else 0
      else 0
    have hL := hsum_eq (fixPred X g) common
      (fun i => if hh : X.act h (fixPt X g i) = fixPt X g i then
        x (fixIdx X c (fixPt X g i) (by simp only [c, X.mul_act, act_inv_fix X hh, act_inv_fix X (fixPt_spec X g i), hh, fixPt_spec X g i])) *
          (ω.val (fixPt X g i) c g' * (ω.val (fixPt X g i) g h⁻¹ * (ω.val (fixPt X g i) h⁻¹ g')⁻¹))
      else 0)
      (fun i => by
        change (if hh : X.act h (fixPt X g i) = fixPt X g i then _ else 0) = common (fixPt X g i)
        simp only [common, dif_pos (fixPt_spec X g i)]
        by_cases hh : X.act h (fixPt X g i) = fixPt X g i
        · rw [dif_pos hh, dif_pos hh, cocycle_torus ω (fixPt_spec X g i) hh]
        · rw [dif_neg hh, dif_neg hh])
      (fun y hy => by
        have hng : ¬ X.act g y = y := of_decide_eq_false hy
        simp only [common, dif_neg hng])
    have hR := hsum_eq (fixPred X h) common
      (fun j => if hg : X.act g (fixPt X h j) = fixPt X h j then
        x (fixIdx X c (fixPt X h j) (by simp only [c, X.mul_act, act_inv_fix X (fixPt_spec X h j), act_inv_fix X hg, fixPt_spec X h j, hg])) *
          (ω.val (fixPt X h j) c h * (ω.val (fixPt X h j) (c * h) g * (ω.val (fixPt X h j) g h)⁻¹))
      else 0)
      (fun j => by
        change (if hg : X.act g (fixPt X h j) = fixPt X h j then _ else 0) = common (fixPt X h j)
        simp only [common]
        by_cases hg : X.act g (fixPt X h j) = fixPt X h j
        · rw [dif_pos hg, dif_pos hg, dif_pos (fixPt_spec X h j)]
        · rw [dif_neg hg, dif_neg hg])
      (fun y hy => by
        have hnh : ¬ X.act h y = y := of_decide_eq_false hy
        simp only [common, dif_neg hnh, dite_eq_right_iff, implies_true])
    exact hL.trans hR.symm

/-- Package `mkSplitAlg` as a `CrossedGAlgebraOnSpectrum X wt`. -/
private def mkSplitCrossedAlg {G K : Type*} [Group G] [Field K] {n : Nat}
    (X : FinGSet G n) (wt : Fin n → K)
    (hwt_ne : ∀ x, wt x ≠ 0) (hwt_inv : ∀ g x, wt (X.act g x) = wt x)
    (ω : ActionGroupoidCocycle2 G K X) : CrossedGAlgebraOnSpectrum X wt where
  alg := mkSplitAlg X wt hwt_ne hwt_inv ω
  d_one := fixDim_one X
  mul_one_basis x y := by
    funext k
    rw [castSector_apply]
    dsimp only [mkSplitAlg]
    rw [fixPt_eq_rec X (by simp : (1 : G) * 1 = 1) k]
    have h1 : X.act 1 (fixPt X 1 k) = fixPt X 1 k := X.one_act _
    rw [dif_pos h1, dif_pos h1, ω.val_one_left, mul_one]
    have hidx : fixIdx X 1 (fixPt X 1 k) h1 = k := fixIdx_fixPt X 1 k h1
    rw [hidx]
    have hcast : ∀ (z : Fin n), ((fixDim_one X).symm ▸ stdBasis (K := K) z : Fin (fixDim X 1) → K) k =
        if fixPt X 1 k = z then 1 else 0 := by
      intro z
      have hgen : ∀ {m : Nat} (hd : m = n) (u : Fin n → K) (j : Fin m),
          (hd.symm ▸ u : Fin m → K) j = u (hd ▸ j) := by
        intro m hd u j; subst hd; rfl
      rw [hgen (fixDim_one X) (stdBasis z) k]
      simp only [stdBasis]
      have hpt : (fixDim_one X ▸ k : Fin n) = fixPt X 1 k := by
        have h2 := fixPt_one_cast X (fixDim_one X ▸ k)
        rw [eqRec_fin_cancel (fixDim_one X).symm k] at h2
        exact h2.symm
      rw [hpt]
    change ((fixDim_one X).symm ▸ stdBasis (K := K) x : Fin (fixDim X 1) → K) k *
        ((fixDim_one X).symm ▸ stdBasis (K := K) y : Fin (fixDim X 1) → K) k =
        (if x = y then ((fixDim_one X).symm ▸ stdBasis (K := K) x : Fin (fixDim X 1) → K) else fun _ => 0) k
    rw [hcast x, hcast y]
    by_cases hxy : x = y
    · subst hxy
      rw [if_pos rfl, hcast x]
      by_cases hkx : fixPt X 1 k = x <;> simp [hkx]
    · rw [if_neg hxy]
      by_cases hkx : fixPt X 1 k = x
      · have hky : fixPt X 1 k ≠ y := fun h => hxy (hkx.symm.trans h)
        rw [if_pos hkx, if_neg hky, mul_zero]
      · rw [if_neg hkx, zero_mul]
  unit_eq x := by
    have hgen : ∀ {m : Nat} (hd : m = n) (u : Fin m → K) (j : Fin n),
        (hd ▸ u : Fin n → K) j = u (hd.symm ▸ j) := by
      intro m hd u j; subst hd; rfl
    change (fixDim_one X ▸ (fun _ : Fin (fixDim X 1) => (1 : K)) : Fin n → K) x = 1
    rw [hgen (fixDim_one X)]
  eps_basis x := by
    dsimp only [mkSplitAlg]
    have hcast : ∀ (i : Fin (fixDim X 1)),
        ((fixDim_one X).symm ▸ stdBasis (K := K) x : Fin (fixDim X 1) → K) i =
        if i = (fixDim_one X).symm ▸ x then 1 else 0 := by
      intro i
      have hgen : ∀ {m : Nat} (hd : m = n) (u : Fin n → K) (j : Fin m),
          (hd.symm ▸ u : Fin m → K) j = u (hd ▸ j) := by
        intro m hd u j; subst hd; rfl
      rw [hgen (fixDim_one X) (stdBasis x) i]
      simp only [stdBasis]
      by_cases h : (fixDim_one X ▸ i : Fin n) = x
      · have hi : i = (fixDim_one X).symm ▸ x := by
          rw [← h, eqRec_fin_cancel]
        rw [if_pos h, if_pos hi]
      · have hi : i ≠ (fixDim_one X).symm ▸ x := fun heq => h (by
          rw [heq, eqRec_fin_cancel])
        rw [if_neg h, if_neg hi]
    have hsum : finSum (fun i : Fin (fixDim X 1) =>
          wt (fixPt X 1 i) * ((fixDim_one X).symm ▸ stdBasis (K := K) x : Fin (fixDim X 1) → K) i) =
        finSum (fun i : Fin (fixDim X 1) =>
          if i = (fixDim_one X).symm ▸ x then wt (fixPt X 1 i) else 0) :=
      finSum_congr (fun i => by
        rw [hcast i]
        by_cases hi : i = (fixDim_one X).symm ▸ x
        · rw [if_pos hi, if_pos hi, mul_one]
        · rw [if_neg hi, if_neg hi, mul_zero])
    exact (hsum.trans (finSum_ite_eq _ _)).trans (congrArg wt (fixPt_one_cast X x))
  rho_one_basis g x := by
    funext k
    rw [castSector_apply]
    dsimp only [mkSplitAlg]
    have h1 : g⁻¹ * (1 : G) * g = 1 := by simp
    have hpt_eq : fixPt X (g⁻¹ * 1 * g) (congrArg (fun z => Fin (fixDim X z)) h1.symm ▸ k) = fixPt X 1 k :=
      fixPt_eq_rec X h1 k
    have hcast : ∀ (z : Fin n) (j : Fin (fixDim X 1)),
        ((fixDim_one X).symm ▸ stdBasis (K := K) z : Fin (fixDim X 1) → K) j =
        if fixPt X 1 j = z then 1 else 0 := by
      intro z j
      have hgen : ∀ {m : Nat} (hd : m = n) (u : Fin n → K) (j : Fin m),
          (hd.symm ▸ u : Fin m → K) j = u (hd ▸ j) := by
        intro m hd u j; subst hd; rfl
      rw [hgen (fixDim_one X) (stdBasis z) j]
      simp only [stdBasis]
      have hpt : (fixDim_one X ▸ j : Fin n) = fixPt X 1 j := by
        have h2 := fixPt_one_cast X (fixDim_one X ▸ j)
        rw [eqRec_fin_cancel (fixDim_one X).symm j] at h2
        exact h2.symm
      rw [hpt]
    have hcast' : ∀ (z : Fin n) (j : Fin (fixDim X 1)),
        ((fixDim_one X).symm ▸ stdBasis (K := K) z : Fin (fixDim X 1) → K) j =
        if fixPt X 1 j = z then 1 else 0 := hcast
    change ((fixDim_one X).symm ▸ stdBasis (K := K) x : Fin (fixDim X 1) → K)
        (fixIdx X 1 (X.act g (fixPt X (g⁻¹ * 1 * g) (congrArg (fun z => Fin (fixDim X z)) h1.symm ▸ k))) _) *
        (ω.val (X.act g (fixPt X (g⁻¹ * 1 * g) (congrArg (fun z => Fin (fixDim X z)) h1.symm ▸ k))) 1 g *
          (ω.val (X.act g (fixPt X (g⁻¹ * 1 * g) (congrArg (fun z => Fin (fixDim X z)) h1.symm ▸ k))) g (g⁻¹ * 1 * g))⁻¹) =
      ((fixDim_one X).symm ▸ stdBasis (K := K) (X.act g⁻¹ x) : Fin (fixDim X 1) → K) k
    simp only [ω.val_one_left, mul_one, inv_mul_cancel, ω.val_one_right, inv_one,
      hcast' x, fixPt_fixIdx, hpt_eq]
    rw [hcast' (X.act g⁻¹ x) k]
    by_cases h : X.act g (fixPt X 1 k) = x
    · have h' : fixPt X 1 k = X.act g⁻¹ x := by
        have h2 := congrArg (X.act g⁻¹) h; rwa [act_inv_cancel] at h2
      rw [if_pos h, if_pos h']
    · have h' : fixPt X 1 k ≠ X.act g⁻¹ x := fun heq => h (by rw [heq, act_mul_inv_cancel])
      rw [if_neg h, if_neg h']


/-! ### Section 3B: Orbit Sections, Shapiro Lemma, and Classification Theorems (Parts 2 & 3) -/

/-- A constructive orbit-representative and section decomposition of a finite `G`-set `X`. -/
private structure OrbitSection {G : Type*} [Group G] {n : Nat} (X : FinGSet G n) where
  rep : Fin n → Fin n
  sec : Fin n → G
  act_sec : ∀ x, X.act (sec x) (rep x) = x
  rep_inv : ∀ g x, rep (X.act g x) = rep x
  sec_rep : ∀ x, sec (rep x) = 1

private lemma OrbitSection.rep_idem {G : Type*} [Group G] {n : Nat} {X : FinGSet G n}
    (OS : OrbitSection X) (x : Fin n) : OS.rep (OS.rep x) = OS.rep x := by
  have h := OS.rep_inv (OS.sec x) (OS.rep x)
  rw [OS.act_sec x] at h
  exact h.symm

/-- The stabilizer element `h(x, g) = s(x)⁻¹ * g * s(g⁻¹ • x) ∈ Stab_G(rep x)`. -/
private def shapiroH {G : Type*} [Group G] {n : Nat} {X : FinGSet G n}
    (OS : OrbitSection X) (x : Fin n) (g : G) : G :=
  (OS.sec x)⁻¹ * g * OS.sec (X.act g⁻¹ x)

private lemma shapiroH_fix {G : Type*} [Group G] {n : Nat} {X : FinGSet G n}
    (OS : OrbitSection X) (x : Fin n) (g : G) :
    X.act (shapiroH OS x g) (OS.rep x) = OS.rep x := by
  simp only [shapiroH, X.mul_act]
  have hr : OS.rep x = OS.rep (X.act g⁻¹ x) := (OS.rep_inv g⁻¹ x).symm
  have h1 : X.act (OS.sec x)⁻¹ x = OS.rep x := by
    have h := congrArg (X.act (OS.sec x)⁻¹) (OS.act_sec x)
    rw [act_inv_cancel] at h; exact h.symm
  rw [hr, OS.act_sec (X.act g⁻¹ x), act_mul_inv_cancel, h1, hr]

private lemma shapiroH_one {G : Type*} [Group G] {n : Nat} {X : FinGSet G n}
    (OS : OrbitSection X) (x : Fin n) : shapiroH OS x 1 = 1 := by
  simp only [shapiroH, inv_one, X.one_act, mul_one, inv_mul_cancel]

private lemma shapiroH_mul {G : Type*} [Group G] {n : Nat} {X : FinGSet G n}
    (OS : OrbitSection X) (x : Fin n) (g₁ g₂ : G) :
    shapiroH OS x (g₁ * g₂) = shapiroH OS x g₁ * shapiroH OS (X.act g₁⁻¹ x) g₂ := by
  simp only [shapiroH, mul_inv_rev, X.mul_act, mul_assoc, mul_inv_cancel_left]

private lemma shapiroH_rep {G : Type*} [Group G] {n : Nat} {X : FinGSet G n}
    (OS : OrbitSection X) {x : Fin n} {g : G} (hx : OS.rep x = x) (hg : X.act g x = x) :
    shapiroH OS x g = g := by
  have hsx : OS.sec x = 1 := by rw [← hx, OS.sec_rep]
  simp only [shapiroH, act_inv_fix X hg, hsx, inv_one, one_mul, mul_one]

/-- Shapiro-projected action-groupoid 2-cocycle associated to `ω` and `OS`. -/
private def shapiroLift {G K : Type*} [Group G] [Field K] {n : Nat} {X : FinGSet G n}
    (OS : OrbitSection X) (ω : ActionGroupoidCocycle2 G K X) :
    ActionGroupoidCocycle2 G K X where
  val x g₁ g₂ := ω.val (OS.rep x) (shapiroH OS x g₁) (shapiroH OS (X.act g₁⁻¹ x) g₂)
  val_ne_zero x g₁ g₂ := ω.val_ne_zero _ _ _
  val_one_left x g := by rw [shapiroH_one, ω.val_one_left]
  val_one_right x g := by rw [shapiroH_one, ω.val_one_right]
  cocycle x g₁ g₂ g₃ := by
    have hc := ω.cocycle (OS.rep x) (shapiroH OS x g₁)
      (shapiroH OS (X.act g₁⁻¹ x) g₂) (shapiroH OS (X.act (g₁ * g₂)⁻¹ x) g₃)
    have hfix : X.act (shapiroH OS x g₁)⁻¹ (OS.rep x) = OS.rep x :=
      act_inv_fix X (shapiroH_fix OS x g₁)
    have hact : X.act g₂⁻¹ (X.act g₁⁻¹ x) = X.act (g₁ * g₂)⁻¹ x := by
      rw [mul_inv_rev, X.mul_act]
    rw [← hact] at hc
    rw [hfix, ← shapiroH_mul OS x g₁ g₂, ← shapiroH_mul OS (X.act g₁⁻¹ x) g₂ g₃] at hc
    have hr : OS.rep (X.act g₁⁻¹ x) = OS.rep x := OS.rep_inv g₁⁻¹ x
    rw [hr, ← hact]
    exact hc

/-- Equivalence relation properties for `ActionGroupoidCohomologous`. -/
private lemma agCohom_refl {G K : Type*} [Group G] [Field K] {n : Nat} {X : FinGSet G n}
    (ω : ActionGroupoidCocycle2 G K X) : ActionGroupoidCohomologous ω ω :=
  ⟨fun _ _ => 1, fun _ _ => one_ne_zero, fun _ => rfl, fun _ _ _ => by rw [mul_one, one_mul, one_mul]⟩

private lemma agCohom_symm {G K : Type*} [Group G] [Field K] {n : Nat} {X : FinGSet G n}
    {ω₁ ω₂ : ActionGroupoidCocycle2 G K X} (h : ActionGroupoidCohomologous ω₁ ω₂) :
    ActionGroupoidCohomologous ω₂ ω₁ := by
  obtain ⟨b, hb_ne, hb1, hrel⟩ := h
  refine ⟨fun x g => (b x g)⁻¹, fun x g => inv_ne_zero (hb_ne x g), fun x => by dsimp only; rw [hb1, inv_one], ?_⟩
  intro x g₁ g₂
  have h1 := hrel x g₁ g₂
  apply mul_right_cancel₀ (mul_ne_zero (hb_ne x (g₁ * g₂)) (mul_ne_zero (hb_ne x g₁) (hb_ne (X.act g₁⁻¹ x) g₂)))
  calc ω₂.val x g₁ g₂ * (b x (g₁ * g₂))⁻¹ * (b x (g₁ * g₂) * (b x g₁ * b (X.act g₁⁻¹ x) g₂))
      = (b x g₁ * b (X.act g₁⁻¹ x) g₂ * ω₂.val x g₁ g₂) * ((b x (g₁ * g₂))⁻¹ * b x (g₁ * g₂)) := by ac_rfl
    _ = (ω₁.val x g₁ g₂ * b x (g₁ * g₂)) * 1 := by rw [← h1, inv_mul_cancel₀ (hb_ne x (g₁ * g₂))]
    _ = ω₁.val x g₁ g₂ * b x (g₁ * g₂) * ((b x g₁)⁻¹ * b x g₁) * ((b (X.act g₁⁻¹ x) g₂)⁻¹ * b (X.act g₁⁻¹ x) g₂) := by
        rw [inv_mul_cancel₀ (hb_ne x g₁), inv_mul_cancel₀ (hb_ne (X.act g₁⁻¹ x) g₂), mul_one, mul_one]
    _ = (b x g₁)⁻¹ * (b (X.act g₁⁻¹ x) g₂)⁻¹ * ω₁.val x g₁ g₂ *
          (b x (g₁ * g₂) * (b x g₁ * b (X.act g₁⁻¹ x) g₂)) := by ac_rfl

private lemma agCohom_trans {G K : Type*} [Group G] [Field K] {n : Nat} {X : FinGSet G n}
    {ω₁ ω₂ ω₃ : ActionGroupoidCocycle2 G K X}
    (h12 : ActionGroupoidCohomologous ω₁ ω₂) (h23 : ActionGroupoidCohomologous ω₂ ω₃) :
    ActionGroupoidCohomologous ω₁ ω₃ := by
  obtain ⟨b₁, hb1_ne, hb1_one, hrel1⟩ := h12
  obtain ⟨b₂, hb2_ne, hb2_one, hrel2⟩ := h23
  refine ⟨fun x g => b₁ x g * b₂ x g, fun x g => mul_ne_zero (hb1_ne x g) (hb2_ne x g),
    fun x => by dsimp only; rw [hb1_one, hb2_one, mul_one], ?_⟩
  intro x g₁ g₂
  calc ω₁.val x g₁ g₂ * (b₁ x (g₁ * g₂) * b₂ x (g₁ * g₂))
      = (ω₁.val x g₁ g₂ * b₁ x (g₁ * g₂)) * b₂ x (g₁ * g₂) := by ac_rfl
    _ = (b₁ x g₁ * b₁ (X.act g₁⁻¹ x) g₂ * ω₂.val x g₁ g₂) * b₂ x (g₁ * g₂) := by rw [hrel1]
    _ = b₁ x g₁ * b₁ (X.act g₁⁻¹ x) g₂ * (ω₂.val x g₁ g₂ * b₂ x (g₁ * g₂)) := by ac_rfl
    _ = b₁ x g₁ * b₁ (X.act g₁⁻¹ x) g₂ * (b₂ x g₁ * b₂ (X.act g₁⁻¹ x) g₂ * ω₃.val x g₁ g₂) := by rw [hrel2]
    _ = b₁ x g₁ * b₂ x g₁ * (b₁ (X.act g₁⁻¹ x) g₂ * b₂ (X.act g₁⁻¹ x) g₂) * ω₃.val x g₁ g₂ := by ac_rfl

/-- Shapiro Cohomology Lemma: every action-groupoid 2-cocycle `ω` is cohomologous to `shapiroLift OS ω`. -/
private lemma shapiro_cohomologous {G K : Type*} [Group G] [Field K] {n : Nat} {X : FinGSet G n}
    (OS : OrbitSection X) (ω : ActionGroupoidCocycle2 G K X) :
    ActionGroupoidCohomologous ω (shapiroLift OS ω) := by
  let β : Fin n → G → K := fun x g =>
    ω.val x g (OS.sec (X.act g⁻¹ x)) * (ω.val x (OS.sec x) (shapiroH OS x g))⁻¹
  refine ⟨β, fun x g => mul_ne_zero (ω.val_ne_zero _ _ _) (inv_ne_zero (ω.val_ne_zero _ _ _)), ?_, ?_⟩
  · intro x
    simp only [β, inv_one, X.one_act, shapiroH_one, ω.val_one_left, ω.val_one_right, inv_one, mul_one]
  · intro x g₁ g₂
    let y := X.act g₁⁻¹ x
    let z := X.act (g₁ * g₂)⁻¹ x
    let sx := OS.sec x
    let sy := OS.sec y
    let sz := OS.sec z
    let h₁ := shapiroH OS x g₁
    let h₂ := shapiroH OS y g₂
    have hyz : X.act g₂⁻¹ y = z := by simp only [y, z, mul_inv_rev, X.mul_act]
    have h12 : shapiroH OS x (g₁ * g₂) = h₁ * h₂ := shapiroH_mul OS x g₁ g₂
    have hgsy : g₁ * sy = sx * h₁ := by simp only [h₁, shapiroH, sx, sy, y, mul_assoc, mul_inv_cancel_left]
    have hgsz : g₂ * sz = sy * h₂ := by
      simp only [h₂, shapiroH, sy, sz, hyz, mul_assoc, mul_inv_cancel_left]
    have hrep : X.act sx⁻¹ x = OS.rep x := by
      have h := congrArg (X.act sx⁻¹) (OS.act_sec x)
      rw [act_inv_cancel] at h
      exact h.symm
    have hc1 := ω.cocycle x g₁ g₂ sz
    have hc2 := ω.cocycle x g₁ sy h₂
    rw [hgsy, ← hgsz] at hc2
    have hc3 := ω.cocycle x sx h₁ h₂
    rw [hrep] at hc3
    have hd1 : ω.val x sx (h₁ * h₂) ≠ 0 := ω.val_ne_zero _ _ _
    have hd2 : ω.val x sx h₁ ≠ 0 := ω.val_ne_zero _ _ _
    have hd3 : ω.val y sy h₂ ≠ 0 := ω.val_ne_zero _ _ _
    have hd4 : ω.val x (sx * h₁) h₂ ≠ 0 := ω.val_ne_zero _ _ _
    have hmain : ω.val x g₁ g₂ * ω.val x (g₁ * g₂) sz * ω.val x sx h₁ * ω.val y sy h₂ =
        ω.val x g₁ sy * ω.val y g₂ sz * ω.val (OS.rep x) h₁ h₂ * ω.val x sx (h₁ * h₂) := by
      have hprod : (ω.val x g₁ g₂ * ω.val x (g₁ * g₂) sz * ω.val x sx h₁ * ω.val y sy h₂) *
          ω.val x (sx * h₁) h₂ =
          (ω.val x g₁ sy * ω.val y g₂ sz * ω.val (OS.rep x) h₁ h₂ * ω.val x sx (h₁ * h₂)) *
          ω.val x (sx * h₁) h₂ := by
        calc (ω.val x g₁ g₂ * ω.val x (g₁ * g₂) sz * ω.val x sx h₁ * ω.val y sy h₂) *
                ω.val x (sx * h₁) h₂
            = (ω.val x g₁ g₂ * ω.val x (g₁ * g₂) sz) * (ω.val x sx h₁ * ω.val x (sx * h₁) h₂) *
                ω.val y sy h₂ := by ac_rfl
          _ = (ω.val x g₁ (g₂ * sz) * ω.val y g₂ sz) * (ω.val x sx (h₁ * h₂) * ω.val (OS.rep x) h₁ h₂) *
                ω.val y sy h₂ := by rw [hc1, hc3]
          _ = (ω.val x g₁ (g₂ * sz) * ω.val y sy h₂) * ω.val y g₂ sz * ω.val (OS.rep x) h₁ h₂ *
                ω.val x sx (h₁ * h₂) := by ac_rfl
          _ = (ω.val x g₁ sy * ω.val x (sx * h₁) h₂) * ω.val y g₂ sz * ω.val (OS.rep x) h₁ h₂ *
                ω.val x sx (h₁ * h₂) := by rw [← hc2]
          _ = (ω.val x g₁ sy * ω.val y g₂ sz * ω.val (OS.rep x) h₁ h₂ * ω.val x sx (h₁ * h₂)) *
                ω.val x (sx * h₁) h₂ := by ac_rfl
      exact mul_right_cancel₀ hd4 hprod
    change ω.val x g₁ g₂ * (ω.val x (g₁ * g₂) sz * (ω.val x sx (shapiroH OS x (g₁ * g₂)))⁻¹) =
      (ω.val x g₁ sy * (ω.val x sx h₁)⁻¹) * (ω.val y g₂ (OS.sec (X.act g₂⁻¹ y)) * (ω.val y sy h₂)⁻¹) *
        ω.val (OS.rep x) h₁ h₂
    rw [h12, hyz]
    apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hd1 hd2) hd3)
    calc ω.val x g₁ g₂ * (ω.val x (g₁ * g₂) sz * (ω.val x sx (h₁ * h₂))⁻¹) *
            (ω.val x sx (h₁ * h₂) * ω.val x sx h₁ * ω.val y sy h₂)
        = (ω.val x g₁ g₂ * ω.val x (g₁ * g₂) sz * ω.val x sx h₁ * ω.val y sy h₂) *
            ((ω.val x sx (h₁ * h₂))⁻¹ * ω.val x sx (h₁ * h₂)) := by ac_rfl
      _ = ω.val x g₁ g₂ * ω.val x (g₁ * g₂) sz * ω.val x sx h₁ * ω.val y sy h₂ := by
          rw [inv_mul_cancel₀ hd1, mul_one]
      _ = ω.val x g₁ sy * ω.val y g₂ sz * ω.val (OS.rep x) h₁ h₂ * ω.val x sx (h₁ * h₂) := hmain
      _ = ω.val x g₁ sy * ω.val y g₂ sz * ω.val (OS.rep x) h₁ h₂ * ω.val x sx (h₁ * h₂) *
            ((ω.val x sx h₁)⁻¹ * ω.val x sx h₁) * ((ω.val y sy h₂)⁻¹ * ω.val y sy h₂) := by
          rw [inv_mul_cancel₀ hd2, inv_mul_cancel₀ hd3, mul_one, mul_one]
      _ = (ω.val x g₁ sy * (ω.val x sx h₁)⁻¹) * (ω.val y g₂ sz * (ω.val y sy h₂)⁻¹) *
            ω.val (OS.rep x) h₁ h₂ * (ω.val x sx (h₁ * h₂) * ω.val x sx h₁ * ω.val y sy h₂) := by ac_rfl

/-- Well-definedness: cohomologous action-groupoid cocycles yield spectrum-equivalent crossed `G`-algebras. -/
private lemma mkSplitCrossedAlg_cohomologous {G K : Type*} [Group G] [Field K] {n : Nat}
    (X : FinGSet G n) (wt : Fin n → K)
    (hwt_ne : ∀ x, wt x ≠ 0) (hwt_inv : ∀ g x, wt (X.act g x) = wt x)
    {ω₁ ω₂ : ActionGroupoidCocycle2 G K X}
    (h : ActionGroupoidCohomologous ω₁ ω₂) :
    SpectrumEquiv (mkSplitCrossedAlg X wt hwt_ne hwt_inv ω₁)
      (mkSplitCrossedAlg X wt hwt_ne hwt_inv ω₂) := by
  obtain ⟨b, hb_ne, hb1, hrel⟩ := h
  let Φ : CrossedGAlgebraIso (mkSplitAlg X wt hwt_ne hwt_inv ω₁) (mkSplitAlg X wt hwt_ne hwt_inv ω₂) := {
    toFun := fun g a i => b (fixPt X g i) g * a i
    invFun := fun g a i => (b (fixPt X g i) g)⁻¹ * a i
    left_inv := fun g a => by
      funext i; dsimp only
      rw [← mul_assoc, inv_mul_cancel₀ (hb_ne _ _), one_mul]
    right_inv := fun g a => by
      funext i; dsimp only
      rw [← mul_assoc, mul_inv_cancel₀ (hb_ne _ _), one_mul]
    map_add := fun g u v => by funext i; simp only [addVec, mul_add]
    map_smul := fun g c v => by funext i; simp only [smulVec]; ac_rfl
    map_mul := fun g h a b' => by
      funext k
      dsimp only [mkSplitAlg]
      by_cases hg : X.act g (fixPt X (g * h) k) = fixPt X (g * h) k
      · by_cases hh : X.act h (fixPt X (g * h) k) = fixPt X (g * h) k
        · simp only [dif_pos hg, dif_pos hh, fixPt_fixIdx]
          have hr := hrel (fixPt X (g * h) k) g h
          rw [act_inv_fix X hg] at hr
          calc b (fixPt X (g * h) k) (g * h) *
                (a (fixIdx X g (fixPt X (g * h) k) hg) * b' (fixIdx X h (fixPt X (g * h) k) hh) *
                  ω₁.val (fixPt X (g * h) k) g h)
              = a (fixIdx X g _ hg) * b' (fixIdx X h _ hh) *
                  (ω₁.val (fixPt X (g * h) k) g h * b (fixPt X (g * h) k) (g * h)) := by ac_rfl
            _ = a (fixIdx X g _ hg) * b' (fixIdx X h _ hh) *
                  (b (fixPt X (g * h) k) g * b (fixPt X (g * h) k) h *
                    ω₂.val (fixPt X (g * h) k) g h) := by rw [hr]
            _ = b (fixPt X (g * h) k) g * a (fixIdx X g _ hg) *
                  (b (fixPt X (g * h) k) h * b' (fixIdx X h _ hh)) *
                  ω₂.val (fixPt X (g * h) k) g h := by ac_rfl
        · simp only [dif_pos hg, dif_neg hh, mul_zero]
      · simp only [dif_neg hg, mul_zero]
    map_unit := by funext i; simp only [mkSplitAlg, hb1, one_mul]
    map_eps := fun a => by
      dsimp only [mkSplitAlg]
      exact finSum_congr (fun i => by rw [hb1, one_mul])
    map_rho := fun h g a => by
      funext k
      dsimp only [mkSplitAlg]
      let y := fixPt X (g⁻¹ * h * g) k
      let x := X.act g y
      have hyx : X.act g⁻¹ x = y := act_inv_cancel X g y
      have hxfix : X.act h x = x := act_conj_fix X (fixPt_spec X (g⁻¹ * h * g) k)
      have h1 := hrel x h g
      rw [act_inv_fix X hxfix] at h1
      have h2 := hrel x g (g⁻¹ * h * g)
      have hghg : g * (g⁻¹ * h * g) = h * g := by simp only [mul_assoc, mul_inv_cancel_left]
      rw [hghg, hyx] at h2
      have hscal : b y (g⁻¹ * h * g) * (ω₁.val x h g * (ω₁.val x g (g⁻¹ * h * g))⁻¹) =
          b x h * (ω₂.val x h g * (ω₂.val x g (g⁻¹ * h * g))⁻¹) := by
        have hd1 : ω₁.val x g (g⁻¹ * h * g) ≠ 0 := ω₁.val_ne_zero _ _ _
        have hd2 : ω₂.val x g (g⁻¹ * h * g) ≠ 0 := ω₂.val_ne_zero _ _ _
        have hd3 : b x (h * g) ≠ 0 := hb_ne _ _
        have hd4 : b x g ≠ 0 := hb_ne _ _
        have hmain : b y (g⁻¹ * h * g) * ω₁.val x h g * ω₂.val x g (g⁻¹ * h * g) =
            b x h * ω₂.val x h g * ω₁.val x g (g⁻¹ * h * g) := by
          have hprod : (b y (g⁻¹ * h * g) * ω₁.val x h g * ω₂.val x g (g⁻¹ * h * g)) *
              (b x (h * g) * b x g) =
              (b x h * ω₂.val x h g * ω₁.val x g (g⁻¹ * h * g)) *
              (b x (h * g) * b x g) := by
            calc (b y (g⁻¹ * h * g) * ω₁.val x h g * ω₂.val x g (g⁻¹ * h * g)) * (b x (h * g) * b x g)
                = (ω₁.val x h g * b x (h * g)) * (b x g * b y (g⁻¹ * h * g) * ω₂.val x g (g⁻¹ * h * g)) := by ac_rfl
              _ = (b x h * b x g * ω₂.val x h g) * (ω₁.val x g (g⁻¹ * h * g) * b x (h * g)) := by rw [h1, ← h2]
              _ = (b x h * ω₂.val x h g * ω₁.val x g (g⁻¹ * h * g)) * (b x (h * g) * b x g) := by ac_rfl
          exact mul_right_cancel₀ (mul_ne_zero hd3 hd4) hprod
        apply mul_right_cancel₀ (mul_ne_zero hd1 hd2)
        calc b y (g⁻¹ * h * g) * (ω₁.val x h g * (ω₁.val x g (g⁻¹ * h * g))⁻¹) *
                (ω₁.val x g (g⁻¹ * h * g) * ω₂.val x g (g⁻¹ * h * g))
            = (b y (g⁻¹ * h * g) * ω₁.val x h g * ω₂.val x g (g⁻¹ * h * g)) *
                ((ω₁.val x g (g⁻¹ * h * g))⁻¹ * ω₁.val x g (g⁻¹ * h * g)) := by ac_rfl
          _ = b y (g⁻¹ * h * g) * ω₁.val x h g * ω₂.val x g (g⁻¹ * h * g) := by
              rw [inv_mul_cancel₀ hd1, mul_one]
          _ = b x h * ω₂.val x h g * ω₁.val x g (g⁻¹ * h * g) := hmain
          _ = b x h * ω₂.val x h g * ω₁.val x g (g⁻¹ * h * g) *
                ((ω₂.val x g (g⁻¹ * h * g))⁻¹ * ω₂.val x g (g⁻¹ * h * g)) := by
              rw [inv_mul_cancel₀ hd2, mul_one]
          _ = b x h * (ω₂.val x h g * (ω₂.val x g (g⁻¹ * h * g))⁻¹) *
                (ω₁.val x g (g⁻¹ * h * g) * ω₂.val x g (g⁻¹ * h * g)) := by ac_rfl
      rw [fixPt_fixIdx]
      calc b y (g⁻¹ * h * g) * (a (fixIdx X h x hxfix) * (ω₁.val x h g * (ω₁.val x g (g⁻¹ * h * g))⁻¹))
          = a (fixIdx X h x hxfix) * (b y (g⁻¹ * h * g) * (ω₁.val x h g * (ω₁.val x g (g⁻¹ * h * g))⁻¹)) := by ac_rfl
        _ = a (fixIdx X h x hxfix) * (b x h * (ω₂.val x h g * (ω₂.val x g (g⁻¹ * h * g))⁻¹)) := by rw [hscal]
        _ = b x h * a (fixIdx X h x hxfix) * (ω₂.val x h g * (ω₂.val x g (g⁻¹ * h * g))⁻¹) := by ac_rfl
  }
  refine ⟨Φ, fun x => ?_⟩
  funext k
  change b (fixPt X 1 k) 1 * ((fixDim_one X).symm ▸ stdBasis (K := K) x : Fin (fixDim X 1) → K) k = _
  rw [hb1, one_mul]; rfl

/-- The canonical map `H^2_G(X, Kˣ) → Quot (SpectrumEquiv (X := X) (wt := wt))`. -/
private def mkSplitMap {G K : Type*} [Group G] [Field K] {n : Nat}
    (X : FinGSet G n) (wt : Fin n → K)
    (hwt_ne : ∀ x, wt x ≠ 0) (hwt_inv : ∀ g x, wt (X.act g x) = wt x) :
    EquivH2 G K X → Quot (SpectrumEquiv (X := X) (wt := wt)) :=
  Quot.lift (fun ω => Quot.mk _ (mkSplitCrossedAlg X wt hwt_ne hwt_inv ω))
    (fun _ _ h => Quot.sound (mkSplitCrossedAlg_cohomologous X wt hwt_ne hwt_inv h))

/-- Equivalence relation properties for `SpectrumEquiv`. -/
private lemma spectrumEquiv_refl {G K : Type*} [Group G] [Field K] {n : Nat}
    {X : FinGSet G n} {wt : Fin n → K} (A : CrossedGAlgebraOnSpectrum X wt) :
    SpectrumEquiv A A :=
  ⟨{ toFun := fun _ v => v
     invFun := fun _ v => v
     left_inv := fun _ _ => rfl
     right_inv := fun _ _ => rfl
     map_add := fun _ _ _ => rfl
     map_smul := fun _ _ _ => rfl
     map_mul := fun _ _ _ _ => rfl
     map_unit := rfl
     map_eps := fun _ => rfl
     map_rho := fun _ _ _ => rfl }, fun _ => rfl⟩

private lemma spectrumEquiv_symm {G K : Type*} [Group G] [Field K] {n : Nat}
    {X : FinGSet G n} {wt : Fin n → K} {A B : CrossedGAlgebraOnSpectrum X wt}
    (h : SpectrumEquiv A B) : SpectrumEquiv B A := by
  obtain ⟨Φ, hΦ⟩ := h
  refine ⟨{
    toFun := Φ.invFun
    invFun := Φ.toFun
    left_inv := Φ.right_inv
    right_inv := Φ.left_inv
    map_add := fun g u v => by
      have h1 := Φ.map_add g (Φ.invFun g u) (Φ.invFun g v)
      rw [Φ.right_inv, Φ.right_inv] at h1
      have h2 := congrArg (Φ.invFun g) h1
      rw [Φ.left_inv] at h2
      exact h2.symm
    map_smul := fun g c v => by
      have h1 := Φ.map_smul g c (Φ.invFun g v)
      rw [Φ.right_inv] at h1
      have h2 := congrArg (Φ.invFun g) h1
      rw [Φ.left_inv] at h2
      exact h2.symm
    map_mul := fun g h a b => by
      have h1 := Φ.map_mul g h (Φ.invFun g a) (Φ.invFun h b)
      rw [Φ.right_inv, Φ.right_inv] at h1
      have h2 := congrArg (Φ.invFun (g * h)) h1
      rw [Φ.left_inv] at h2
      exact h2.symm
    map_unit := by
      have h1 := congrArg (Φ.invFun 1) Φ.map_unit
      rw [Φ.left_inv] at h1
      exact h1.symm
    map_eps := fun a => by
      have h1 := Φ.map_eps (Φ.invFun 1 a)
      rw [Φ.right_inv] at h1
      exact h1.symm
    map_rho := fun h g a => by
      have h1 := Φ.map_rho h g (Φ.invFun h a)
      rw [Φ.right_inv] at h1
      have h2 := congrArg (Φ.invFun (g⁻¹ * h * g)) h1
      rw [Φ.left_inv] at h2
      exact h2.symm
  }, fun x => by
    have h1 := congrArg (Φ.invFun 1) (hΦ x)
    rw [Φ.left_inv] at h1
    exact h1.symm⟩

private lemma spectrumEquiv_trans {G K : Type*} [Group G] [Field K] {n : Nat}
    {X : FinGSet G n} {wt : Fin n → K} {A B C : CrossedGAlgebraOnSpectrum X wt}
    (hAB : SpectrumEquiv A B) (hBC : SpectrumEquiv B C) : SpectrumEquiv A C := by
  obtain ⟨Φ, hΦ⟩ := hAB
  obtain ⟨Ψ, hΨ⟩ := hBC
  refine ⟨{
    toFun := fun g v => Ψ.toFun g (Φ.toFun g v)
    invFun := fun g v => Φ.invFun g (Ψ.invFun g v)
    left_inv := fun g v => by rw [Ψ.left_inv, Φ.left_inv]
    right_inv := fun g v => by rw [Φ.right_inv, Ψ.right_inv]
    map_add := fun g u v => by rw [Φ.map_add, Ψ.map_add]
    map_smul := fun g c v => by rw [Φ.map_smul, Ψ.map_smul]
    map_mul := fun g h a b => by rw [Φ.map_mul, Ψ.map_mul]
    map_unit := by rw [Φ.map_unit, Ψ.map_unit]
    map_eps := fun a => by rw [Ψ.map_eps, Φ.map_eps]
    map_rho := fun h g a => by rw [Φ.map_rho, Ψ.map_rho]
  }, fun x => by dsimp only; rw [hΦ x, hΨ x]⟩

private lemma spectrumEquiv_of_eqvGen {G K : Type*} [Group G] [Field K] {n : Nat}
    {X : FinGSet G n} {wt : Fin n → K} {A B : CrossedGAlgebraOnSpectrum X wt}
    (h : Relation.EqvGen SpectrumEquiv A B) : SpectrumEquiv A B := by
  induction h with
  | rel _ _ hrel => exact hrel
  | refl _ => exact spectrumEquiv_refl _
  | symm _ _ _ ih => exact spectrumEquiv_symm ih
  | trans _ _ _ _ _ ih1 ih2 => exact spectrumEquiv_trans ih1 ih2

private lemma quot_exact {α : Type*} {r : α → α → Prop} {a b : α}
    (h : Quot.mk r a = Quot.mk r b) : Relation.EqvGen r a b := by
  have hlift : Quot.lift (fun x => Relation.EqvGen r a x)
      (fun x y hxy => propext ⟨fun hax => Relation.EqvGen.trans a x y hax (Relation.EqvGen.rel x y hxy),
        fun hay => Relation.EqvGen.trans a y x hay (Relation.EqvGen.symm x y (Relation.EqvGen.rel x y hxy))⟩)
      (Quot.mk r a) =
    Quot.lift (fun x => Relation.EqvGen r a x)
      (fun x y hxy => propext ⟨fun hax => Relation.EqvGen.trans a x y hax (Relation.EqvGen.rel x y hxy),
        fun hay => Relation.EqvGen.trans a y x hay (Relation.EqvGen.symm x y (Relation.EqvGen.rel x y hxy))⟩)
      (Quot.mk r b) := congrArg _ h
  exact hlift.mp (Relation.EqvGen.refl a)

/-- Injectivity of `mkSplitMap` given an `OrbitSection X`. -/
private lemma mkSplitMap_injective {G K : Type*} [Group G] [Field K] {n : Nat}
    (X : FinGSet G n) (wt : Fin n → K)
    (hwt_ne : ∀ x, wt x ≠ 0) (hwt_inv : ∀ g x, wt (X.act g x) = wt x)
    (OS : OrbitSection X) :
    Function.Injective (mkSplitMap X wt hwt_ne hwt_inv) := by
  intro q₁ q₂
  induction q₁ using Quot.ind with
  | _ ω₁ =>
  induction q₂ using Quot.ind with
  | _ ω₂ =>
  intro heq
  have hspec : SpectrumEquiv (mkSplitCrossedAlg X wt hwt_ne hwt_inv ω₁)
      (mkSplitCrossedAlg X wt hwt_ne hwt_inv ω₂) :=
    spectrumEquiv_of_eqvGen (quot_exact heq)
  obtain ⟨Φ, hΦ⟩ := hspec
  -- Extract diagonal scalars c(x, g) on fixed pairs (g • x = x)
  have hdiag : ∀ (g : G) (x : Fin n) (hx : X.act g x = x),
      Φ.toFun g (stdBasis (fixIdx X g x hx)) =
        smulVec (Φ.toFun g (stdBasis (fixIdx X g x hx)) (fixIdx X g x hx))
          (stdBasis (fixIdx X g x hx)) := by
    intro g x hx
    -- Multiply on the left by e_{1, x}: Φ(e_{1, x} * e_{g, x}) = e_{1, x} * Φ(e_{g, x})
    have hmul := Φ.map_mul 1 g ((fixDim_one X).symm ▸ stdBasis (K := K) x : Fin (fixDim X 1) → K) (stdBasis (fixIdx X g x hx))
    have hΦx : Φ.toFun 1 ((fixDim_one X).symm ▸ stdBasis (K := K) x : Fin (fixDim X 1) → K) =
        ((fixDim_one X).symm ▸ stdBasis (K := K) x : Fin (fixDim X 1) → K) := hΦ x
    rw [hΦx] at hmul
    have hcast : ∀ (j : Fin (fixDim X 1)),
        ((fixDim_one X).symm ▸ stdBasis (K := K) x : Fin (fixDim X 1) → K) j =
        if fixPt X 1 j = x then 1 else 0 := by
      intro j
      have hgen : ∀ {m : Nat} (hd : m = n) (u : Fin n → K) (j : Fin m),
          (hd.symm ▸ u : Fin m → K) j = u (hd ▸ j) := by
        intro m hd u j; subst hd; rfl
      rw [hgen (fixDim_one X) (stdBasis x) j]
      simp only [stdBasis]
      have hpt : (fixDim_one X ▸ j : Fin n) = fixPt X 1 j := by
        have h2 := fixPt_one_cast X (fixDim_one X ▸ j)
        rw [eqRec_fin_cancel (fixDim_one X).symm j] at h2
        exact h2.symm
      rw [hpt]
    have hlhs_eq : castSector (d := fixDim X) (one_mul g)
        ((mkSplitAlg X wt hwt_ne hwt_inv ω₁).mul 1 g ((fixDim_one X).symm ▸ stdBasis (K := K) x : Fin (fixDim X 1) → K)
          (stdBasis (fixIdx X g x hx))) = stdBasis (fixIdx X g x hx) := by
      funext (k : Fin (fixDim X g))
      rw [castSector_apply (d := fixDim X) (one_mul g) ((mkSplitAlg X wt hwt_ne hwt_inv ω₁).mul 1 g ((fixDim_one X).symm ▸ stdBasis (K := K) x : Fin (fixDim X 1) → K) (stdBasis (fixIdx X g x hx))) k]
      dsimp only [mkSplitAlg]
      rw [fixPt_eq_rec X (one_mul g) k]
      have h1 : X.act 1 (fixPt X g k) = fixPt X g k := X.one_act _
      have hg : X.act g (fixPt X g k) = fixPt X g k := fixPt_spec X g k
      rw [dif_pos h1, dif_pos hg, hcast, fixPt_fixIdx, fixIdx_fixPt, ω₁.val_one_left, mul_one]
      by_cases hk : k = fixIdx X g x hx
      · subst hk; rw [fixPt_fixIdx, if_pos rfl, stdBasis, if_pos rfl, one_mul]
      · have hne : fixPt X g k ≠ x := fun h => hk (by apply fixPt_inj X g; rw [h, fixPt_fixIdx])
        rw [if_neg hne, zero_mul, stdBasis, if_neg hk]
    have hrhs_eq : ∀ v : Fin (fixDim X g) → K, ∀ k : Fin (fixDim X g),
        castSector (d := fixDim X) (one_mul g)
          ((mkSplitAlg X wt hwt_ne hwt_inv ω₂).mul 1 g ((fixDim_one X).symm ▸ stdBasis (K := K) x : Fin (fixDim X 1) → K) v) k =
          if k = fixIdx X g x hx then v k else 0 := by
      intro v k
      rw [castSector_apply (d := fixDim X) (one_mul g) ((mkSplitAlg X wt hwt_ne hwt_inv ω₂).mul 1 g ((fixDim_one X).symm ▸ stdBasis (K := K) x : Fin (fixDim X 1) → K) v) k]
      dsimp only [mkSplitAlg]
      rw [fixPt_eq_rec X (one_mul g) k]
      have h1 : X.act 1 (fixPt X g k) = fixPt X g k := X.one_act _
      have hg : X.act g (fixPt X g k) = fixPt X g k := fixPt_spec X g k
      rw [dif_pos h1, dif_pos hg, hcast, fixPt_fixIdx, fixIdx_fixPt, ω₂.val_one_left, mul_one]
      by_cases hk : k = fixIdx X g x hx
      · subst hk; rw [fixPt_fixIdx, if_pos rfl, if_pos rfl, one_mul]
      · have hne : fixPt X g k ≠ x := fun h => hk (by apply fixPt_inj X g; rw [h, fixPt_fixIdx])
        rw [if_neg hne, if_neg hk, zero_mul]
    have hmul_cast : Φ.toFun g (stdBasis (fixIdx X g x hx)) =
        castSector (d := fixDim X) (one_mul g)
          ((mkSplitAlg X wt hwt_ne hwt_inv ω₂).mul 1 g ((fixDim_one X).symm ▸ stdBasis (K := K) x : Fin (fixDim X 1) → K)
            (Φ.toFun g (stdBasis (fixIdx X g x hx)))) := by
      have h1 := congrArg (castSector (d := fixDim X) (one_mul g)) hmul
      have hcast_phi : ∀ {g₁ g₂ : G} (hg : g₁ = g₂) (u : Fin (fixDim X g₁) → K),
          castSector (d := fixDim X) hg (Φ.toFun g₁ u) =
          Φ.toFun g₂ (castSector (d := fixDim X) hg u) := by
        intro g₁ g₂ hg u; subst hg; rfl
      have h1' : Φ.toFun g (castSector (d := fixDim X) (one_mul g)
            ((mkSplitAlg X wt hwt_ne hwt_inv ω₁).mul 1 g ((fixDim_one X).symm ▸ stdBasis (K := K) x : Fin (fixDim X 1) → K)
              (stdBasis (fixIdx X g x hx)))) =
          castSector (d := fixDim X) (one_mul g)
            ((mkSplitAlg X wt hwt_ne hwt_inv ω₂).mul 1 g ((fixDim_one X).symm ▸ stdBasis (K := K) x : Fin (fixDim X 1) → K)
              (Φ.toFun g (stdBasis (fixIdx X g x hx)))) :=
        (hcast_phi (one_mul g) _).symm.trans h1
      rw [hlhs_eq] at h1'
      exact h1'
    funext (k : Fin (fixDim X g))
    exact (congrFun hmul_cast k).trans (hrhs_eq _ k) |>.trans (by
      simp only [smulVec, stdBasis]
      by_cases hk : k = fixIdx X g x hx
      · subst hk; rw [if_pos rfl, if_pos rfl, mul_one]
      · rw [if_neg hk, if_neg hk, mul_zero])
  let c : ∀ (x : Fin n) (g : G), X.act g x = x → K := fun x g hx =>
    Φ.toFun g (stdBasis (fixIdx X g x hx)) (fixIdx X g x hx)
  have hc_ne : ∀ x g hx, c x g hx ≠ 0 := by
    intro x g hx h0
    have hphi0 : Φ.toFun g (stdBasis (fixIdx X g x hx)) = fun _ => 0 := by
      rw [hdiag g x hx]
      funext k; simp only [smulVec, c] at *; rw [h0, zero_mul]
    have hinv := Φ.left_inv g (stdBasis (fixIdx X g x hx))
    have hinv0 : Φ.invFun g (fun _ => 0) = fun _ => 0 := by
      have h2 := Φ.map_smul g 0 (fun _ => 0)
      have hz : ∀ {m : Nat} (v : Fin m → K), smulVec (0 : K) v = fun _ => 0 := fun v => by
        funext _; simp only [smulVec, zero_mul]
      rw [hz, hz] at h2
      have h3 := congrArg (Φ.invFun g) h2
      rw [Φ.left_inv] at h3
      exact h3.symm
    rw [hphi0, hinv0] at hinv
    have h1 : (0 : K) = (if fixIdx X g x hx = fixIdx X g x hx then (1 : K) else 0) :=
      congrFun hinv (fixIdx X g x hx)
    rw [if_pos rfl] at h1
    exact one_ne_zero h1.symm
  have hc_one : ∀ x, c x 1 (X.one_act x) = 1 := by
    intro x
    have h1 : Φ.toFun 1 ((fixDim_one X).symm ▸ stdBasis (K := K) x : Fin (fixDim X 1) → K) =
        ((fixDim_one X).symm ▸ stdBasis (K := K) x : Fin (fixDim X 1) → K) := hΦ x
    have hstd : ((fixDim_one X).symm ▸ stdBasis (K := K) x : Fin (fixDim X 1) → K) =
        stdBasis (fixIdx X 1 x (X.one_act x)) := by
      funext k
      have hgen : ∀ {m : Nat} (hd : m = n) (u : Fin n → K) (j : Fin m),
          (hd.symm ▸ u : Fin m → K) j = u (hd ▸ j) := by
        intro m hd u j; subst hd; rfl
      rw [hgen (fixDim_one X) (stdBasis x) k]
      simp only [stdBasis]
      have hpt : (fixDim_one X ▸ k : Fin n) = fixPt X 1 k := by
        have h2 := fixPt_one_cast X (fixDim_one X ▸ k)
        rw [eqRec_fin_cancel (fixDim_one X).symm k] at h2
        exact h2.symm
      rw [hpt]
      by_cases hk : k = fixIdx X 1 x (X.one_act x)
      · subst hk; rw [fixPt_fixIdx, if_pos rfl, if_pos rfl]
      · have hne : fixPt X 1 k ≠ x := fun h => hk (by apply fixPt_inj X 1; rw [h, fixPt_fixIdx])
        rw [if_neg hk, if_neg hne]
    have h2 : Φ.toFun 1 (stdBasis (fixIdx X 1 x (X.one_act x))) = stdBasis (fixIdx X 1 x (X.one_act x)) :=
      hstd ▸ h1
    have h3 := congrFun h2 (fixIdx X 1 x (X.one_act x))
    simp only [stdBasis, ↓reduceIte] at h3
    exact h3
  have hc_mul : ∀ x g₁ g₂ (h1 : X.act g₁ x = x) (h2 : X.act g₂ x = x),
      ω₁.val x g₁ g₂ * c x (g₁ * g₂) (by rw [X.mul_act, h2, h1]) =
        c x g₁ h1 * c x g₂ h2 * ω₂.val x g₁ g₂ := by
    intro x g₁ g₂ h1 h2
    have h12 : X.act (g₁ * g₂) x = x := by rw [X.mul_act, h2, h1]
    have hm := congrFun (Φ.map_mul g₁ g₂ (stdBasis (fixIdx X g₁ x h1)) (stdBasis (fixIdx X g₂ x h2)))
      (fixIdx X (g₁ * g₂) x h12)
    have hlhs : (mkSplitAlg X wt hwt_ne hwt_inv ω₁).mul g₁ g₂
          (stdBasis (fixIdx X g₁ x h1)) (stdBasis (fixIdx X g₂ x h2)) =
        smulVec (ω₁.val x g₁ g₂) (stdBasis (fixIdx X (g₁ * g₂) x h12)) := by
      funext (k : Fin (fixDim X (g₁ * g₂)))
      dsimp only [mkSplitAlg, smulVec, stdBasis]
      by_cases hk : k = fixIdx X (g₁ * g₂) x h12
      · subst hk
        simp only [fixPt_fixIdx, dif_pos h1, dif_pos h2, ↓reduceIte, one_mul, mul_one]
      · have hne : fixPt X (g₁ * g₂) k ≠ x := fun h => hk (by apply fixPt_inj X (g₁ * g₂); rw [h, fixPt_fixIdx])
        rw [if_neg hk, mul_zero]
        by_cases hg1 : X.act g₁ (fixPt X (g₁ * g₂) k) = fixPt X (g₁ * g₂) k
        · rw [dif_pos hg1]
          by_cases hg2 : X.act g₂ (fixPt X (g₁ * g₂) k) = fixPt X (g₁ * g₂) k
          · rw [dif_pos hg2]
            have hne1 : fixIdx X g₁ (fixPt X (g₁ * g₂) k) hg1 ≠ fixIdx X g₁ x h1 := fun heq => hne (by
              have h3 := congrArg (fixPt X g₁) heq; rw [fixPt_fixIdx, fixPt_fixIdx] at h3; exact h3)
            rw [if_neg hne1, zero_mul, zero_mul]
          · rw [dif_neg hg2]
        · rw [dif_neg hg1]
    have hL : Φ.toFun (g₁ * g₂) ((mkSplitAlg X wt hwt_ne hwt_inv ω₁).mul g₁ g₂
          (stdBasis (fixIdx X g₁ x h1)) (stdBasis (fixIdx X g₂ x h2))) (fixIdx X (g₁ * g₂) x h12) =
        ω₁.val x g₁ g₂ * c x (g₁ * g₂) h12 :=
      congrFun ((congrArg (Φ.toFun (g₁ * g₂)) hlhs).trans (Φ.map_smul (g₁ * g₂) _ _)) (fixIdx X (g₁ * g₂) x h12)
    have hR : (mkSplitAlg X wt hwt_ne hwt_inv ω₂).mul g₁ g₂
          (Φ.toFun g₁ (stdBasis (fixIdx X g₁ x h1))) (Φ.toFun g₂ (stdBasis (fixIdx X g₂ x h2)))
          (fixIdx X (g₁ * g₂) x h12) =
        c x g₁ h1 * c x g₂ h2 * ω₂.val x g₁ g₂ := by
      have h1' := congrFun (congrArg (fun u => (mkSplitAlg X wt hwt_ne hwt_inv ω₂).mul g₁ g₂ u
        (Φ.toFun g₂ (stdBasis (fixIdx X g₂ x h2)))) (hdiag g₁ x h1)) (fixIdx X (g₁ * g₂) x h12)
      have h2' := congrFun (congrArg (fun v => (mkSplitAlg X wt hwt_ne hwt_inv ω₂).mul g₁ g₂
        (smulVec (c x g₁ h1) (stdBasis (fixIdx X g₁ x h1))) v) (hdiag g₂ x h2)) (fixIdx X (g₁ * g₂) x h12)
      refine (h1'.trans h2').trans ?_
      dsimp only [mkSplitAlg, smulVec, stdBasis]
      simp only [fixPt_fixIdx, dif_pos h1, dif_pos h2, ↓reduceIte, mul_one]
      rfl
    exact (hL.symm.trans hm).trans hR
  -- Now shapiroLift OS ω₁ ~ shapiroLift OS ω₂ via b(x, g) = c(rep x, shapiroH OS x g)!
  have hshap : ActionGroupoidCohomologous (shapiroLift OS ω₁) (shapiroLift OS ω₂) := by
    refine ⟨fun x g => c (OS.rep x) (shapiroH OS x g) (shapiroH_fix OS x g),
      fun x g => hc_ne _ _ _,
      fun x => by
        have h1 : shapiroH OS x 1 = 1 := shapiroH_one OS x
        have hgen : ∀ (g : G) (hg : g = 1) (hfix : X.act g (OS.rep x) = OS.rep x),
            c (OS.rep x) g hfix = 1 := by
          intro g hg hfix; subst hg; exact hc_one (OS.rep x)
        exact hgen _ h1 _,
      ?_⟩
    intro x g₁ g₂
    have hmul := hc_mul (OS.rep x) (shapiroH OS x g₁) (shapiroH OS (X.act g₁⁻¹ x) g₂)
      (shapiroH_fix OS x g₁) (by rw [← OS.rep_inv g₁⁻¹ x]; exact shapiroH_fix OS (X.act g₁⁻¹ x) g₂)
    have hprod : shapiroH OS x (g₁ * g₂) = shapiroH OS x g₁ * shapiroH OS (X.act g₁⁻¹ x) g₂ :=
      shapiroH_mul OS x g₁ g₂
    have hrep_eq : OS.rep (X.act g₁⁻¹ x) = OS.rep x := OS.rep_inv g₁⁻¹ x
    have hgen_c : ∀ {r₁ r₂ : Fin n} (hr : r₁ = r₂) {g₁' g₂' : G} (hg : g₁' = g₂')
        (h1 : X.act g₁' r₁ = r₁) (h2 : X.act g₂' r₂ = r₂),
        c r₁ g₁' h1 = c r₂ g₂' h2 := by
      intro r₁ r₂ hr g₁' g₂' hg h1 h2; subst hr; subst hg; rfl
    change ω₁.val (OS.rep x) (shapiroH OS x g₁) (shapiroH OS (X.act g₁⁻¹ x) g₂) *
        c (OS.rep x) (shapiroH OS x (g₁ * g₂)) _ =
      c (OS.rep x) (shapiroH OS x g₁) _ * c (OS.rep (X.act g₁⁻¹ x)) (shapiroH OS (X.act g₁⁻¹ x) g₂) _ *
        ω₂.val (OS.rep x) (shapiroH OS x g₁) (shapiroH OS (X.act g₁⁻¹ x) g₂)
    rw [hgen_c rfl hprod _ _, hgen_c hrep_eq rfl _ _]
    exact hmul
  exact Quot.sound (agCohom_trans (shapiro_cohomologous OS ω₁)
    (agCohom_trans hshap (agCohom_symm (shapiro_cohomologous OS ω₂))))

/-- Constructive helper for finding the first nonzero projection of a standard basis vector. -/
private def findStdGo {K : Type*} [Field K] [DecidableEq K] {d : Nat}
    (P : (Fin d → K) → (Fin d → K)) (hP_idem : ∀ v, P (P v) = P v) :
    ∀ (m : Nat), (Fin m → Fin d) →
      Option { v : Fin d → K // v ≠ (fun _ => 0) ∧ P v = v }
  | 0, _ => none
  | m + 1, f =>
    match vecEqDec (P (stdBasis (f (Fin.last m)))) (fun _ => 0) with
    | isFalse hne => some ⟨P (stdBasis (f (Fin.last m))), hne, hP_idem _⟩
    | isTrue _ => findStdGo P hP_idem m (fun i => f i.castSucc)

private lemma findStdGo_none {K : Type*} [Field K] [DecidableEq K] {d : Nat}
    (P : (Fin d → K) → (Fin d → K)) (hP_idem : ∀ v, P (P v) = P v) :
    ∀ (m : Nat) (f : Fin m → Fin d), findStdGo P hP_idem m f = none →
      ∀ i : Fin m, P (stdBasis (f i)) = fun _ => 0
  | 0, _, _, i => Fin.elim0 i
  | m + 1, f, h, i => by
    simp only [findStdGo] at h
    cases hdec : vecEqDec (P (stdBasis (f (Fin.last m)))) (fun _ => 0) with
    | isFalse hne => rw [hdec] at h; cases h
    | isTrue heq =>
      rw [hdec] at h
      exact Fin.lastCases heq (fun j => findStdGo_none P hP_idem m (fun k => f k.castSucc) h j) i

/-- Equivariant fiber basis data extracted from a crossed `G`-algebra on spectrum `(X, wt)`. -/
private structure SurjEquivBasis (G K : Type) [Group G] [Field K] [DecidableEq K]
    {n : Nat} (X : FinGSet G n) (wt : Fin n → K)
    (A : CrossedGAlgebraOnSpectrum X wt) where
  S : SplitSemisimpleIdempotents A.alg n
  hS_idem : ∀ x, S.idem x = A.d_one.symm ▸ stdBasis x
  P : ∀ (g : G), Fin n → (Fin (A.alg.d g) → K) → (Fin (A.alg.d g) → K)
  hP_def : ∀ g x v, P g x v = castSector (one_mul g) (A.alg.mul 1 g (S.idem x) v)
  hP_smul : ∀ g x c v, P g x (smulVec c v) = smulVec c (P g x v)
  hP_mul : ∀ g x y v, P g x (P g y v) = if x = y then P g x v else fun _ => 0
  hnonfixed : ∀ g x, X.act g x ≠ x → ∀ v, P g x v = fun _ => 0
  h1d_span : ∀ (g : G) (x : Fin n), X.act g x = x →
      ∀ (v : Fin (A.alg.d g) → K) (hv_ne : v ≠ fun _ => 0), P g x v = v →
      ∀ (w : Fin (A.alg.d g) → K), P g x w = w →
      w = smulVec (w (findNonzero v hv_ne).1 * (v (findNonzero v hv_ne).1)⁻¹) v
  ω : ActionGroupoidCocycle2 G K X
  eVec : ∀ (g : G) (x : Fin n), X.act g x = x → Fin (A.alg.d g) → K
  heVec_ne : ∀ g x hx, eVec g x hx ≠ fun _ => 0
  heVec_fix : ∀ g x hx, P g x (eVec g x hx) = eVec g x hx
  heVec_one : ∀ x, eVec 1 x (X.one_act x) = S.idem x
  heVec_mul : ∀ g₁ g₂ x (h1 : X.act g₁ x = x) (h2 : X.act g₂ x = x),
      A.alg.mul g₁ g₂ (eVec g₁ x h1) (eVec g₂ x h2) =
        smulVec (ω.val x g₁ g₂) (eVec (g₁ * g₂) x (by rw [X.mul_act, h2, h1]))
  heVec_rho : ∀ h g x (hx : X.act h x = x),
      A.alg.rho h g (eVec h x hx) =
        smulVec (ω.val x h g * (ω.val x g (g⁻¹ * h * g))⁻¹)
          (eVec (g⁻¹ * h * g) (X.act g⁻¹ x) (act_conj_fix_inv X hx))

/-- Construct `SurjEquivBasis` from `A : CrossedGAlgebraOnSpectrum X wt` and `OS : OrbitSection X`. -/
private lemma buildSurjEquivBasis
    (G K : Type) [Group G] [DecidableEq G] [Field K] [DecidableEq K]
    (hchar : CharZeroProp K)
    {n : Nat} (X : FinGSet G n) (wt : Fin n → K)
    (hwt_ne : ∀ x, wt x ≠ 0)
    (OS : OrbitSection X)
    (A : CrossedGAlgebraOnSpectrum X wt) : Nonempty (SurjEquivBasis G K X wt A) := by
  -- Build SplitSemisimpleIdempotents on A.alg
  let S : SplitSemisimpleIdempotents A.alg n := {
    idem := fun x => A.d_one.symm ▸ stdBasis x
    idem_mul := A.mul_one_basis
    idem_sum := fun i => by
      have hgen : ∀ {m : Nat} (hd : m = n) (u : Fin m → K) (hu : ∀ x, (hd ▸ u : Fin n → K) x = 1) (j : Fin m),
          finSum (fun x : Fin n => (hd.symm ▸ stdBasis (K := K) x : Fin m → K) j) = u j := by
        intro m hd u hu j; subst hd; dsimp only at hu ⊢
        have h1 : finSum (fun x : Fin _ => stdBasis (K := K) x j) = 1 := by
          have h2 : finSum (fun x : Fin _ => stdBasis (K := K) x j) =
              finSum (fun x : Fin _ => if j = x then (1 : K) else 0) :=
            finSum_congr (fun x => by simp only [stdBasis])
          rw [h2, finSum_ite_eq' j (fun _ => (1 : K))]
        rw [h1, hu j]
      exact hgen A.d_one A.alg.unit A.unit_eq i
    idem_span := fun v => by
      refine ⟨fun x => (A.d_one ▸ v : Fin n → K) x, fun i => ?_⟩
      have hgen : ∀ {m : Nat} (hd : m = n) (w : Fin m → K) (j : Fin m),
          w j = finSum (fun x : Fin n => (hd ▸ w : Fin n → K) x * (hd.symm ▸ stdBasis (K := K) x : Fin m → K) j) := by
        intro m hd w j; subst hd; dsimp only
        have h1 : finSum (fun x : Fin _ => w x * stdBasis (K := K) x j) =
            finSum (fun x : Fin _ => if j = x then w x else 0) :=
          finSum_congr (fun x => by dsimp only [stdBasis]; by_cases h : j = x <;> simp [h])
        rw [h1, finSum_ite_eq']
      exact hgen A.d_one v i
    idem_nonzero := fun x h0 => by
      have h1 := A.eps_basis x
      rw [h0] at h1
      have h0' : (fun _ : Fin (A.alg.d 1) => (0 : K)) = smulVec 0 (fun _ => 0) := by
        funext _; simp only [smulVec, zero_mul]
      rw [h0', A.alg.eps_smul, zero_mul] at h1
      exact hwt_ne x h1.symm
  }
  obtain ⟨X', hrho', _, _, hdim', hnonfixed', hfixed'⟩ :=
    part1_structure_theorem G K hchar A.alg n S
  -- Show X' = X
  have hXeq : ∀ g x, X'.act g x = X.act g x := by
    intro g x
    apply idem_inj S
    have h12 := (hrho' g⁻¹ x).symm.trans (A.rho_one_basis g⁻¹ x)
    rw [inv_inv] at h12
    exact h12
  have hdim_eq : ∀ g, A.alg.d g = fixDim X g := by
    intro g
    rw [hdim' g]
    simp only [fixDim]
    congr 1; funext x; simp only [fixPred, hXeq g x]
  let P : ∀ (g : G) (x : Fin n), (Fin (A.alg.d g) → K) → (Fin (A.alg.d g) → K) :=
    fun g x v => castSector (one_mul g) (A.alg.mul 1 g (S.idem x) v)
  have hP_smul : ∀ g x c v, P g x (smulVec c v) = smulVec c (P g x v) := by
    intro g x c v; simp only [P, A.alg.mul_smul_right, castSector_smul]
  have hP_mul : ∀ g x y v, P g x (P g y v) = if x = y then P g x v else fun _ => 0 := by
    intro g x y v
    simp only [P]
    rw [mul_castSector_right, castSector_castSector, ← A.alg.mul_assoc 1 1 g (S.idem x) (S.idem y) v,
      castSector_castSector]
    have h1 : A.alg.mul 1 1 (S.idem x) (S.idem y) =
        castSector (mul_one (1 : G)).symm (if x = y then S.idem x else fun _ => 0) :=
      (castSector_eq_iff _ _ _).mp (S.idem_mul x y)
    rw [h1, mul_castSector_left, castSector_castSector]
    split
    · rfl
    · rw [mul_zero_left, castSector_zero]
  -- Constructively pick a nonzero vector in P g x for every g, x with X.act g x = x (with u(x, 1) = S.idem x)
  have hP_fixed_1d : ∀ g x, X.act g x = x →
      ∃ v : Fin (A.alg.d g) → K, v ≠ (fun _ => 0) ∧ P g x v = v ∧
        ∀ w, P g x w = w → ∃ c : K, w = smulVec c v :=
    fun g x hx => hfixed' g x ((hXeq g x).trans hx)
  -- Constructively find nonzero coordinate of any nonzero vector
  have hP_std_exists : ∀ (g : G) (x : Fin n), X.act g x = x →
      ∃ i : Fin (A.alg.d g), P g x (stdBasis i) ≠ fun _ => 0 := by
    intro g x hx
    obtain ⟨v, hv_ne, hv_fix, _⟩ := hP_fixed_1d g x hx
    by_contra hnone
    apply hv_ne
    rw [← hv_fix]
    have hv_exp : v = fun j => finSum (fun i => smulVec (v i) (stdBasis i) j) := by
      funext j
      have h1 : finSum (fun i : Fin (A.alg.d g) => v i * stdBasis i j) =
          finSum (fun i : Fin (A.alg.d g) => if i = j then v i else 0) :=
        finSum_congr (fun i => by simp only [stdBasis]; by_cases h : j = i <;> simp [h, eq_comm])
      dsimp only [smulVec]; rw [h1, finSum_ite_eq]
    funext j
    have hlin := linear_map_finSum (P g x)
      (fun a b => by simp only [P, A.alg.mul_add_right, castSector_add])
      (hP_smul g x) (fun i => smulVec (v i) (stdBasis i)) j
    rw [hv_exp, hlin]
    have hzero_term : ∀ i : Fin (A.alg.d g), P g x (smulVec (v i) (stdBasis i)) j = 0 := by
      intro i
      have hi : P g x (stdBasis i) = fun _ => 0 := by
        cases vecEqDec (P g x (stdBasis i)) (fun _ => 0) with
        | isTrue h => exact h
        | isFalse hne => exact False.elim (hnone ⟨i, hne⟩)
      rw [hP_smul, hi]; exact mul_zero _
    rw [finSum_congr hzero_term, finSum_zero]
  -- Constructive finder for first nonzero P g x (stdBasis i)
  let findStd : ∀ (g : G) (x : Fin n), X.act g x = x →
      { v : Fin (A.alg.d g) → K // v ≠ (fun _ => 0) ∧ P g x v = v } := fun g x hx =>
    if hg1 : g = 1 then
      ⟨castSector hg1.symm (S.idem x),
        fun h0 => S.idem_nonzero x (by
          have h1 := congrArg (castSector hg1) h0
          rw [castSector_castSector, castSector_rfl, castSector_zero] at h1; exact h1),
        by
          subst hg1
          have h1 := S.idem_mul x x
          rw [if_pos rfl] at h1
          exact h1⟩
    else
      match h : findStdGo (P g x) (fun v => by rw [hP_mul, if_pos rfl]) (A.alg.d g) id with
      | some p => p
      | none => False.elim (by
          obtain ⟨i, hi⟩ := hP_std_exists g x hx
          exact hi (findStdGo_none (P g x) (fun v => by rw [hP_mul, if_pos rfl]) (A.alg.d g) id h i))
  -- Helper: any v ≠ 0 in P g x spans P g x (constructively extract scalar)
  have h1d_span : ∀ (g : G) (x : Fin n) (hx : X.act g x = x)
      (v : Fin (A.alg.d g) → K) (hv_ne : v ≠ fun _ => 0) (hv_fix : P g x v = v)
      (w : Fin (A.alg.d g) → K) (hw_fix : P g x w = w),
      w = smulVec (w (findNonzero v hv_ne).1 * (v (findNonzero v hv_ne).1)⁻¹) v := by
    intro g x hx v hv_ne hv_fix w hw_fix
    obtain ⟨v₀, hv0_ne, hv0_fix, hv0_span⟩ := hP_fixed_1d g x hx
    obtain ⟨a, ha⟩ := hv0_span v hv_fix
    obtain ⟨b, hb⟩ := hv0_span w hw_fix
    have ha_ne : a ≠ 0 := fun h0 => hv_ne (by rw [ha, h0]; funext _; simp only [smulVec, zero_mul])
    have hidx : v (findNonzero v hv_ne).1 ≠ 0 := (findNonzero v hv_ne).2
    have hv0i : v₀ (findNonzero v hv_ne).1 ≠ 0 := fun h0 => hidx (by
      have h1 := congrFun ha (findNonzero v hv_ne).1
      simp only [smulVec] at h1
      rw [h1, h0, mul_zero])
    funext j
    have hj_v := congrFun ha j
    have hj_w := congrFun hb j
    have hi_v := congrFun ha (findNonzero v hv_ne).1
    have hi_w := congrFun hb (findNonzero v hv_ne).1
    dsimp only [smulVec] at hj_v hj_w hi_v hi_w ⊢
    rw [hj_w, hj_v, hi_w, hi_v]
    have hscal : b * v₀ (findNonzero v hv_ne).1 * (a * v₀ (findNonzero v hv_ne).1)⁻¹ * a = b := by
      rw [mul_inv]
      calc b * v₀ (findNonzero v hv_ne).1 * (a⁻¹ * (v₀ (findNonzero v hv_ne).1)⁻¹) * a
          = b * (v₀ (findNonzero v hv_ne).1 * (v₀ (findNonzero v hv_ne).1)⁻¹) * (a⁻¹ * a) := by ac_rfl
        _ = b := by rw [mul_inv_cancel₀ hv0i, inv_mul_cancel₀ ha_ne, mul_one, mul_one]
    calc b * v₀ j = (b * v₀ (findNonzero v hv_ne).1 * (a * v₀ (findNonzero v hv_ne).1)⁻¹ * a) * v₀ j := by rw [hscal]
      _ = b * v₀ (findNonzero v hv_ne).1 * (a * v₀ (findNonzero v hv_ne).1)⁻¹ * (a * v₀ j) := by ac_rfl
  -- Equivariant basis vector e(x, g) := ρ_{s(x)⁻¹}(u(rep x, s(x)⁻¹ g s(x)))
  let u : ∀ (r : Fin n) (k : G), X.act k r = r → Fin (A.alg.d k) → K :=
    fun r k hk => (findStd k r hk).1
  have hu_ne : ∀ r k hk, u r k hk ≠ fun _ => 0 := fun r k hk => (findStd k r hk).2.1
  have hu_fix : ∀ r k hk, P k r (u r k hk) = u r k hk := fun r k hk => (findStd k r hk).2.2
  have hu_one : ∀ r, u r 1 (X.one_act r) = S.idem r := fun r => by
    simp only [u, findStd, ↓reduceDIte, castSector]
  -- Helper: ρ_g maps P h x to P (g⁻¹ h g) (g⁻¹ • x)
  have hrho_P : ∀ (h g : G) (x : Fin n) (v : Fin (A.alg.d h) → K),
      P (g⁻¹ * h * g) (X.act g⁻¹ x) (A.alg.rho h g v) = A.alg.rho h g (P h x v) := by
    intro h g x v
    simp only [P]
    have hpm := A.alg.rho_preserves_mul 1 h g (S.idem x) v
    have h1 := A.rho_one_basis g x
    have h1' : A.alg.rho 1 g (S.idem x) =
        castSector (by simp : (1 : G) = g⁻¹ * (1 : G) * g) (S.idem (X.act g⁻¹ x)) :=
      (castSector_eq_iff _ _ _).mp h1
    rw [h1', mul_castSector_left, castSector_castSector] at hpm
    have h2 := congrArg (castSector (by simp : g⁻¹ * ((1 : G) * h) * g = g⁻¹ * h * g)) hpm
    rw [castSector_castSector] at h2
    rw [rho_castSector]
    exact h2
  -- Helper: P g x (a * b) = (P g₁ x a) * b (left-module associativity)
  have hmul_P : ∀ (g₁ g₂ : G) (x : Fin n) (a : Fin (A.alg.d g₁) → K) (b : Fin (A.alg.d g₂) → K),
      P (g₁ * g₂) x (A.alg.mul g₁ g₂ a b) = A.alg.mul g₁ g₂ (P g₁ x a) b := by
    intro g₁ g₂ x a b
    simp only [P]
    rw [mul_castSector_left, ← A.alg.mul_assoc 1 g₁ g₂ (S.idem x) a b, castSector_castSector]
  -- Helper: product of two nonzero fixed-fiber vectors in the same fiber is nonzero!
  have hmul_fiber_ne : ∀ (r : Fin n) (k₁ k₂ : G) (h1 : X.act k₁ r = r) (h2 : X.act k₂ r = r),
      A.alg.mul k₁ k₂ (u r k₁ h1) (u r k₂ h2) ≠ fun _ => 0 := by
    intro r k₁ k₂ h1 h2 hzero
    -- First show u r k₁⁻¹ * u r k₁ ≠ 0 via snake_left
    have hinv_ne : A.alg.mul k₁⁻¹ k₁ (u r k₁⁻¹ (act_inv_fix X h1)) (u r k₁ h1) ≠ fun _ => 0 := by
      intro h0
      apply hu_ne r k₁ h1
      funext i
      rw [← A.alg.snake_left k₁ (u r k₁ h1) i]
      have hterm0 : ∀ j : Fin (A.alg.d k₁⁻¹),
          A.alg.eps (castSector (mul_inv_cancel k₁) (A.alg.mul k₁ k₁⁻¹ (u r k₁ h1) (stdBasis j))) = 0 := by
        intro j
        rw [A.alg.frobenius_symm k₁ (u r k₁ h1) (stdBasis j)]
        -- Replace stdBasis j by P k₁⁻¹ r (stdBasis j)
        have hstep : A.alg.mul k₁⁻¹ k₁ (stdBasis j) (u r k₁ h1) =
            A.alg.mul k₁⁻¹ k₁ (P k₁⁻¹ r (stdBasis j)) (u r k₁ h1) := by
          -- u r k₁ h1 = P k₁ r (u r k₁ h1) = idem r * u
          have hu1 : u r k₁ h1 = P k₁ r (u r k₁ h1) := (hu_fix r k₁ h1).symm
          -- stdBasis j * (idem r * u) = (stdBasis j * idem r) * u = (idem (k₁ • r) * stdBasis j) * u
          have hgc1 := A.alg.graded_comm k₁⁻¹ 1 (stdBasis j) (S.idem r)
          have hr1 := (castSector_eq_iff _ _ _).mp (A.alg.rho_one k₁⁻¹ (stdBasis j))
          rw [hr1, mul_castSector_right] at hgc1
          -- Actually use graded_comm 1 k₁⁻¹ (idem r) (stdBasis j)!
          have hgc2 := A.alg.graded_comm 1 k₁⁻¹ (S.idem r) (stdBasis j)
          have hrb : castSector (by simp : (k₁⁻¹)⁻¹ * (1 : G) * k₁⁻¹ = 1) (A.alg.rho 1 k₁⁻¹ (S.idem r)) = S.idem r := by
            have h0' := A.rho_one_basis k₁⁻¹ r
            have hact : X.act (k₁⁻¹)⁻¹ r = r := by rw [inv_inv]; exact h1
            rw [hact] at h0'
            exact h0'
          have hrb' : A.alg.rho 1 k₁⁻¹ (S.idem r) =
              castSector (by simp : (1 : G) = (k₁⁻¹)⁻¹ * (1 : G) * k₁⁻¹) (S.idem r) :=
            (castSector_eq_iff _ _ _).mp hrb
          rw [hrb', mul_castSector_right] at hgc2
          have hcomm : castSector (mul_one k₁⁻¹) (A.alg.mul k₁⁻¹ 1 (stdBasis j) (S.idem r)) =
              P k₁⁻¹ r (stdBasis j) := by
            have h3 := congrArg (castSector (by simp : k₁⁻¹ * ((k₁⁻¹)⁻¹ * (1 : G) * k₁⁻¹) = k₁⁻¹)) hgc2.symm
            rw [castSector_castSector, castSector_castSector] at h3
            exact h3
          conv_lhs => rw [hu1]
          simp only [P] at hcomm ⊢
          rw [mul_castSector_right, ← A.alg.mul_assoc k₁⁻¹ 1 k₁ (stdBasis j) (S.idem r) (u r k₁ h1)]
          have h3 : A.alg.mul k₁⁻¹ 1 (stdBasis j) (S.idem r) =
              castSector (mul_one k₁⁻¹).symm (castSector (one_mul k₁⁻¹) (A.alg.mul 1 k₁⁻¹ (S.idem r) (stdBasis j))) :=
            (castSector_eq_iff _ _ _).mp hcomm
          rw [h3, mul_castSector_left, castSector_castSector, mul_castSector_left, castSector_castSector]
          rfl
        rw [hstep]
        have hfixP : P k₁⁻¹ r (P k₁⁻¹ r (stdBasis j)) = P k₁⁻¹ r (stdBasis j) := by
          rw [hP_mul, if_pos rfl]
        have hspan := h1d_span k₁⁻¹ r (act_inv_fix X h1) (u r k₁⁻¹ (act_inv_fix X h1))
          (hu_ne r k₁⁻¹ (act_inv_fix X h1)) (hu_fix r k₁⁻¹ (act_inv_fix X h1))
          (P k₁⁻¹ r (stdBasis j)) hfixP
        rw [hspan, A.alg.mul_smul_left, h0]
        have hz : (fun _ : Fin (A.alg.d 1) => (0 : K)) = smulVec 0 (fun _ => 0) := by
          funext _; simp only [smulVec, zero_mul]
        have hprod0 : ∀ c : K, smulVec c (fun _ : Fin (A.alg.d (k₁⁻¹ * k₁)) => (0 : K)) = fun _ => 0 :=
          fun c => by funext _; exact mul_zero c
        rw [hprod0, castSector_zero, hz, A.alg.eps_smul, zero_mul]
      rw [finSum_congr (fun j => by rw [hterm0 j, mul_zero]), finSum_zero]
    -- Now multiply u(k₁⁻¹) * (u(k₁) * u(k₂)) = 0
    have hprod_assoc : A.alg.mul (k₁⁻¹ * k₁) k₂
        (A.alg.mul k₁⁻¹ k₁ (u r k₁⁻¹ (act_inv_fix X h1)) (u r k₁ h1)) (u r k₂ h2) = fun _ => 0 := by
      have ha := A.alg.mul_assoc k₁⁻¹ k₁ k₂ (u r k₁⁻¹ (act_inv_fix X h1)) (u r k₁ h1) (u r k₂ h2)
      rw [hzero, mul_zero_right] at ha
      have h3 := congrArg (castSector (mul_assoc k₁⁻¹ k₁ k₂).symm) ha
      rw [castSector_castSector, castSector_zero] at h3
      exact h3
    have hinv_in_r : P 1 r (castSector (inv_mul_cancel k₁) (A.alg.mul k₁⁻¹ k₁ (u r k₁⁻¹ (act_inv_fix X h1)) (u r k₁ h1))) =
        castSector (inv_mul_cancel k₁) (A.alg.mul k₁⁻¹ k₁ (u r k₁⁻¹ (act_inv_fix X h1)) (u r k₁ h1)) := by
      have hm := hmul_P k₁⁻¹ k₁ r (u r k₁⁻¹ (act_inv_fix X h1)) (u r k₁ h1)
      rw [hu_fix r k₁⁻¹ (act_inv_fix X h1)] at hm
      simp only [P] at hm ⊢
      rw [mul_castSector_right, castSector_castSector]
      have h3 := congrArg (castSector (inv_mul_cancel k₁)) hm
      rw [castSector_castSector] at h3
      exact h3
    have hinv_span := h1d_span 1 r (X.one_act r) (S.idem r) (S.idem_nonzero r)
      (by simp only [P, S.idem_mul r r, ↓reduceIte]) _ hinv_in_r
    let c₀ := castSector (inv_mul_cancel k₁) (A.alg.mul k₁⁻¹ k₁ (u r k₁⁻¹ (act_inv_fix X h1)) (u r k₁ h1))
        (findNonzero (S.idem r) (S.idem_nonzero r)).1 *
      (S.idem r (findNonzero (S.idem r) (S.idem_nonzero r)).1)⁻¹
    have hc0_ne : c₀ ≠ 0 := by
      intro h0
      apply hinv_ne
      have h3 := hinv_span
      change castSector (inv_mul_cancel k₁) (A.alg.mul k₁⁻¹ k₁ (u r k₁⁻¹ (act_inv_fix X h1)) (u r k₁ h1)) =
        smulVec c₀ (S.idem r) at h3
      rw [h0] at h3
      have h4 : smulVec (0 : K) (S.idem r) = fun _ => 0 := by funext _; simp only [smulVec, zero_mul]
      rw [h4] at h3
      have h5 := congrArg (castSector (inv_mul_cancel k₁).symm) h3
      rw [castSector_castSector, castSector_zero] at h5
      exact h5
    have hinv_eq : A.alg.mul k₁⁻¹ k₁ (u r k₁⁻¹ (act_inv_fix X h1)) (u r k₁ h1) =
        castSector (inv_mul_cancel k₁).symm (smulVec c₀ (S.idem r)) :=
      (castSector_eq_iff _ _ _).mp hinv_span
    rw [hinv_eq, mul_castSector_left, A.alg.mul_smul_left, castSector_smul] at hprod_assoc
    have h5 := congrArg (castSector (by simp : (k₁⁻¹ * k₁) * k₂ = k₂)) hprod_assoc
    rw [castSector_smul, castSector_castSector, castSector_zero] at h5
    have h6 : castSector (by simp : (1 : G) * k₂ = k₂) (A.alg.mul 1 k₂ (S.idem r) (u r k₂ h2)) =
        u r k₂ h2 := hu_fix r k₂ h2
    rw [h6] at h5
    apply hu_ne r k₂ h2
    funext i
    exact (mul_eq_zero.mp (congrFun h5 i)).resolve_left hc0_ne
  -- Extract stabilizer 2-cocycle σ(r, k₁, k₂) from u(r, k₁) * u(r, k₂) = σ(r, k₁, k₂) • u(r, k₁ * k₂)
  let σ : ∀ (r : Fin n) (k₁ k₂ : G), X.act k₁ r = r → X.act k₂ r = r → K := fun r k₁ k₂ h1 h2 =>
    let h12 : X.act (k₁ * k₂) r = r := by rw [X.mul_act, h2, h1]
    let idx := (findNonzero (u r (k₁ * k₂) h12) (hu_ne r (k₁ * k₂) h12)).1
    A.alg.mul k₁ k₂ (u r k₁ h1) (u r k₂ h2) idx * (u r (k₁ * k₂) h12 idx)⁻¹
  have hσ_mul : ∀ r k₁ k₂ h1 h2,
      A.alg.mul k₁ k₂ (u r k₁ h1) (u r k₂ h2) =
        smulVec (σ r k₁ k₂ h1 h2) (u r (k₁ * k₂) (by rw [X.mul_act, h2, h1])) := by
    intro r k₁ k₂ h1 h2
    have h12 : X.act (k₁ * k₂) r = r := by rw [X.mul_act, h2, h1]
    have hfix : P (k₁ * k₂) r (A.alg.mul k₁ k₂ (u r k₁ h1) (u r k₂ h2)) =
        A.alg.mul k₁ k₂ (u r k₁ h1) (u r k₂ h2) := by
      rw [hmul_P, hu_fix r k₁ h1]
    exact h1d_span (k₁ * k₂) r h12 (u r (k₁ * k₂) h12) (hu_ne r (k₁ * k₂) h12)
      (hu_fix r (k₁ * k₂) h12) _ hfix
  have hσ_ne : ∀ r k₁ k₂ h1 h2, σ r k₁ k₂ h1 h2 ≠ 0 := by
    intro r k₁ k₂ h1 h2 h0
    apply hmul_fiber_ne r k₁ k₂ h1 h2
    rw [hσ_mul r k₁ k₂ h1 h2, h0]
    funext _; simp only [smulVec, zero_mul]
  have hσ_one_left : ∀ r k hk, σ r 1 k (X.one_act r) hk = 1 := by
    intro r k hk
    have h1 := hσ_mul r 1 k (X.one_act r) hk
    rw [hu_one] at h1
    have h2 := congrArg (castSector (one_mul k)) h1
    rw [castSector_smul] at h2
    have h3 : castSector (one_mul k) (A.alg.mul 1 k (S.idem r) (u r k hk)) = u r k hk := hu_fix r k hk
    rw [h3] at h2
    have h4 : castSector (one_mul k) (u r (1 * k) (by rw [X.mul_act, hk, X.one_act])) = u r k hk := by
      have hgen : ∀ {g₁ g₂ : G} (hg : g₁ = g₂) (h1 : X.act g₁ r = r) (h2 : X.act g₂ r = r),
          castSector hg (u r g₁ h1) = u r g₂ h2 := by
        intro g₁ g₂ hg h1 h2; subst hg; rfl
      exact hgen (one_mul k) (by rw [one_mul]; exact hk) hk
    rw [h4] at h2
    have idx := findNonzero (u r k hk) (hu_ne r k hk)
    have hi := congrFun h2 idx.1
    simp only [smulVec] at hi
    exact mul_right_cancel₀ idx.2 (by rw [one_mul]; exact hi.symm)
  have hσ_one_right : ∀ r k hk, σ r k 1 hk (X.one_act r) = 1 := by
    intro r k hk
    have h1 := hσ_mul r k 1 hk (X.one_act r)
    rw [hu_one] at h1
    -- u(r, k) * S.idem r = S.idem r * rho k 1 (u(r, k)) = S.idem r * u(r, k) = u(r, k)
    have hgc := A.alg.graded_comm k 1 (u r k hk) (S.idem r)
    have hr := (castSector_eq_iff _ _ _).mp (A.alg.rho_one k (u r k hk))
    rw [hr, mul_castSector_right] at hgc
    have h3 := congrArg (castSector (by simp : (1 : G) * ((1 : G)⁻¹ * k * 1) = k)) hgc
    rw [castSector_castSector, castSector_castSector] at h3
    have h4 : castSector (mul_one k) (A.alg.mul k 1 (u r k hk) (S.idem r)) = u r k hk :=
      h3.trans (hu_fix r k hk)
    have h2 := congrArg (castSector (mul_one k)) h1
    rw [h4, castSector_smul] at h2
    have h5 : castSector (mul_one k) (u r (k * 1) (by rw [X.mul_act, X.one_act, hk])) = u r k hk := by
      have hgen : ∀ {g₁ g₂ : G} (hg : g₁ = g₂) (h1 : X.act g₁ r = r) (h2 : X.act g₂ r = r),
          castSector hg (u r g₁ h1) = u r g₂ h2 := by
        intro g₁ g₂ hg h1 h2; subst hg; rfl
      exact hgen (mul_one k) (by rw [mul_one]; exact hk) hk
    rw [h5] at h2
    have idx := findNonzero (u r k hk) (hu_ne r k hk)
    have hi := congrFun h2 idx.1
    simp only [smulVec] at hi
    exact mul_right_cancel₀ idx.2 (by rw [one_mul]; exact hi.symm)
  have hσ_cocycle : ∀ r k₁ k₂ k₃ (h1 : X.act k₁ r = r) (h2 : X.act k₂ r = r) (h3 : X.act k₃ r = r),
      σ r k₁ k₂ h1 h2 * σ r (k₁ * k₂) k₃ (by rw [X.mul_act, h2, h1]) h3 =
        σ r k₁ (k₂ * k₃) h1 (by rw [X.mul_act, h3, h2]) * σ r k₂ k₃ h2 h3 := by
    intro r k₁ k₂ k₃ h1 h2 h3
    let h12 : X.act (k₁ * k₂) r = r := by rw [X.mul_act, h2, h1]
    let h23 : X.act (k₂ * k₃) r = r := by rw [X.mul_act, h3, h2]
    let h123 : X.act (k₁ * (k₂ * k₃)) r = r := by rw [X.mul_act, X.mul_act, h3, h2, h1]
    have ha := A.alg.mul_assoc k₁ k₂ k₃ (u r k₁ h1) (u r k₂ h2) (u r k₃ h3)
    rw [hσ_mul r k₁ k₂ h1 h2, A.alg.mul_smul_left, hσ_mul r (k₁ * k₂) k₃ h12 h3,
      hσ_mul r k₂ k₃ h2 h3, A.alg.mul_smul_right, hσ_mul r k₁ (k₂ * k₃) h1 h23,
      castSector_smul, castSector_smul] at ha
    have hu_eq : castSector (mul_assoc k₁ k₂ k₃)
          (u r ((k₁ * k₂) * k₃) (by rw [X.mul_act, h3, X.mul_act, h2, h1])) =
        u r (k₁ * (k₂ * k₃)) h123 := by
      have hgen : ∀ {g₁ g₂ : G} (hg : g₁ = g₂) (ha1 : X.act g₁ r = r) (ha2 : X.act g₂ r = r),
          castSector hg (u r g₁ ha1) = u r g₂ ha2 := by
        intro g₁ g₂ hg ha1 ha2; subst hg; rfl
      exact hgen (mul_assoc k₁ k₂ k₃) (by rw [X.mul_act, h3, X.mul_act, h2, h1]) h123
    rw [hu_eq] at ha
    have idx := findNonzero (u r (k₁ * (k₂ * k₃)) h123) (hu_ne r (k₁ * (k₂ * k₃)) h123)
    have hi := congrFun ha idx.1
    simp only [smulVec] at hi
    have hi' : (σ r k₁ k₂ h1 h2 * σ r (k₁ * k₂) k₃ h12 h3) * u r (k₁ * (k₂ * k₃)) h123 idx.1 =
        (σ r k₁ (k₂ * k₃) h1 h23 * σ r k₂ k₃ h2 h3) * u r (k₁ * (k₂ * k₃)) h123 idx.1 := by
      calc (σ r k₁ k₂ h1 h2 * σ r (k₁ * k₂) k₃ h12 h3) * u r (k₁ * (k₂ * k₃)) h123 idx.1
          = σ r k₁ k₂ h1 h2 * (σ r (k₁ * k₂) k₃ h12 h3 * u r (k₁ * (k₂ * k₃)) h123 idx.1) := by ac_rfl
        _ = σ r k₂ k₃ h2 h3 * (σ r k₁ (k₂ * k₃) h1 h23 * u r (k₁ * (k₂ * k₃)) h123 idx.1) := hi
        _ = (σ r k₁ (k₂ * k₃) h1 h23 * σ r k₂ k₃ h2 h3) * u r (k₁ * (k₂ * k₃)) h123 idx.1 := by ac_rfl
    exact mul_right_cancel₀ idx.2 hi'
  -- Build the action-groupoid 2-cocycle ω from σ via shapiroH!
  let ω : ActionGroupoidCocycle2 G K X := {
    val := fun x g₁ g₂ =>
      σ (OS.rep x) (shapiroH OS x g₁) (shapiroH OS (X.act g₁⁻¹ x) g₂)
        (shapiroH_fix OS x g₁) (by rw [← OS.rep_inv g₁⁻¹ x]; exact shapiroH_fix OS (X.act g₁⁻¹ x) g₂)
    val_ne_zero := fun x g₁ g₂ => hσ_ne (OS.rep x) (shapiroH OS x g₁) (shapiroH OS (X.act g₁⁻¹ x) g₂) (shapiroH_fix OS x g₁) (by rw [← OS.rep_inv g₁⁻¹ x]; exact shapiroH_fix OS (X.act g₁⁻¹ x) g₂)
    val_one_left := fun x g => by
      have hgen : ∀ (k₁ : G) (hk1 : k₁ = 1) (h1 : X.act k₁ (OS.rep x) = OS.rep x)
          (k₂ : G) (h2 : X.act k₂ (OS.rep x) = OS.rep x), σ (OS.rep x) k₁ k₂ h1 h2 = 1 := by
        intro k₁ hk1 h1 k₂ h2; subst hk1; exact hσ_one_left (OS.rep x) k₂ h2
      exact hgen (shapiroH OS x 1) (shapiroH_one OS x) (shapiroH_fix OS x 1) (shapiroH OS (X.act 1⁻¹ x) g)
        (by rw [← OS.rep_inv 1⁻¹ x]; exact shapiroH_fix OS (X.act 1⁻¹ x) g)
    val_one_right := fun x g => by
      have hgen : ∀ (k₁ : G) (h1 : X.act k₁ (OS.rep x) = OS.rep x)
          (k₂ : G) (hk2 : k₂ = 1) (h2 : X.act k₂ (OS.rep x) = OS.rep x), σ (OS.rep x) k₁ k₂ h1 h2 = 1 := by
        intro k₁ h1 k₂ hk2 h2; subst hk2; exact hσ_one_right (OS.rep x) k₁ h1
      exact hgen (shapiroH OS x g) (shapiroH_fix OS x g) (shapiroH OS (X.act g⁻¹ x) 1) (shapiroH_one OS (X.act g⁻¹ x))
        (by rw [← OS.rep_inv g⁻¹ x]; exact shapiroH_fix OS (X.act g⁻¹ x) 1)
    cocycle := fun x g₁ g₂ g₃ => by
      have hc := hσ_cocycle (OS.rep x) (shapiroH OS x g₁)
        (shapiroH OS (X.act g₁⁻¹ x) g₂) (shapiroH OS (X.act (g₁ * g₂)⁻¹ x) g₃)
        (shapiroH_fix OS x g₁)
        (by rw [← OS.rep_inv g₁⁻¹ x]; exact shapiroH_fix OS (X.act g₁⁻¹ x) g₂)
        (by rw [← OS.rep_inv (g₁ * g₂)⁻¹ x]; exact shapiroH_fix OS (X.act (g₁ * g₂)⁻¹ x) g₃)
      have hgen : ∀ {r₁ r₂ : Fin n} (hr : r₁ = r₂) {a₁ a₂ b₁ b₂ : G}
          (ha : a₁ = a₂) (hb : b₁ = b₂)
          (ha1 : X.act a₁ r₁ = r₁) (hb1 : X.act b₁ r₁ = r₁)
          (ha2 : X.act a₂ r₂ = r₂) (hb2 : X.act b₂ r₂ = r₂),
          σ r₁ a₁ b₁ ha1 hb1 = σ r₂ a₂ b₂ ha2 hb2 := by
        intro r₁ r₂ hr a₁ a₂ b₁ b₂ ha hb ha1 hb1 ha2 hb2
        subst hr; subst ha; subst hb; rfl
      have hm12 := shapiroH_mul OS x g₁ g₂
      have hact : X.act g₂⁻¹ (X.act g₁⁻¹ x) = X.act (g₁ * g₂)⁻¹ x := by rw [mul_inv_rev, X.mul_act]
      have hm23' : shapiroH OS (X.act g₁⁻¹ x) g₂ * shapiroH OS (X.act (g₁ * g₂)⁻¹ x) g₃ =
          shapiroH OS (X.act g₁⁻¹ x) (g₂ * g₃) := by rw [← hact, ← shapiroH_mul OS (X.act g₁⁻¹ x) g₂ g₃]
      have hrep : OS.rep (X.act g₁⁻¹ x) = OS.rep x := OS.rep_inv g₁⁻¹ x
      have hsh3 : shapiroH OS (X.act (g₁ * g₂)⁻¹ x) g₃ = shapiroH OS (X.act g₂⁻¹ (X.act g₁⁻¹ x)) g₃ :=
        congrArg (fun z => shapiroH OS z g₃) hact.symm
      have hf1 : X.act (shapiroH OS x g₁) (OS.rep x) = OS.rep x := shapiroH_fix OS x g₁
      have hf2 : X.act (shapiroH OS (X.act g₁⁻¹ x) g₂) (OS.rep x) = OS.rep x := by
        rw [← OS.rep_inv g₁⁻¹ x]; exact shapiroH_fix OS (X.act g₁⁻¹ x) g₂
      have hf3 : X.act (shapiroH OS (X.act (g₁ * g₂)⁻¹ x) g₃) (OS.rep x) = OS.rep x := by
        rw [← OS.rep_inv (g₁ * g₂)⁻¹ x]; exact shapiroH_fix OS (X.act (g₁ * g₂)⁻¹ x) g₃
      have hf12 : X.act (shapiroH OS x (g₁ * g₂)) (OS.rep x) = OS.rep x := shapiroH_fix OS x (g₁ * g₂)
      have hf23 : X.act (shapiroH OS (X.act g₁⁻¹ x) (g₂ * g₃)) (OS.rep x) = OS.rep x := by
        rw [← OS.rep_inv g₁⁻¹ x]; exact shapiroH_fix OS (X.act g₁⁻¹ x) (g₂ * g₃)
      have hf2' : X.act (shapiroH OS (X.act g₁⁻¹ x) g₂) (OS.rep (X.act g₁⁻¹ x)) = OS.rep (X.act g₁⁻¹ x) :=
        shapiroH_fix OS (X.act g₁⁻¹ x) g₂
      have hf3' : X.act (shapiroH OS (X.act g₂⁻¹ (X.act g₁⁻¹ x)) g₃) (OS.rep (X.act g₁⁻¹ x)) = OS.rep (X.act g₁⁻¹ x) := by
        rw [← OS.rep_inv g₂⁻¹ (X.act g₁⁻¹ x)]; exact shapiroH_fix OS (X.act g₂⁻¹ (X.act g₁⁻¹ x)) g₃
      exact (congrArg (σ (OS.rep x) (shapiroH OS x g₁) (shapiroH OS (X.act g₁⁻¹ x) g₂) hf1 hf2 * ·)
        (hgen rfl hm12 rfl hf12 hf3 (by rw [X.mul_act, hf2, hf1]) hf3)).trans
        (hc.trans (congrArg₂ (· * ·)
          (hgen rfl rfl hm23' hf1 (by rw [X.mul_act, hf3, hf2]) hf1 hf23)
          (hgen hrep.symm rfl hsh3 hf2 hf3 hf2' hf3')))
  }
  -- Equivariant basis vector e(x, g) = ρ_{s(x)⁻¹}(u(rep x, s(x)⁻¹ g s(x)))
  let eVec : ∀ (g : G) (x : Fin n), X.act g x = x → Fin (A.alg.d g) → K := fun g x hx =>
    let r := OS.rep x
    let s := OS.sec x
    let k := s⁻¹ * g * s
    have hk : X.act k r = r := by
      have h1 : k = shapiroH OS x g := by simp only [k, shapiroH, act_inv_fix X hx, s]
      rw [h1]; exact shapiroH_fix OS x g
    castSector (by simp only [k, inv_inv, mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left] :
      (s⁻¹)⁻¹ * k * s⁻¹ = g) (A.alg.rho k s⁻¹ (u r k hk))
  have heVec_ne : ∀ g x hx, eVec g x hx ≠ fun _ => 0 := by
    intro g x hx h0
    have hk : X.act ((OS.sec x)⁻¹ * g * OS.sec x) (OS.rep x) = OS.rep x := by
      have h1 : (OS.sec x)⁻¹ * g * OS.sec x = shapiroH OS x g := by
        simp only [shapiroH, act_inv_fix X hx]
      rw [h1]; exact shapiroH_fix OS x g
    simp only [eVec] at h0
    have h1 := congrArg (castSector (by simp only [inv_inv, mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left] :
      g = (OS.sec x)⁻¹⁻¹ * ((OS.sec x)⁻¹ * g * OS.sec x) * (OS.sec x)⁻¹)) h0
    rw [castSector_castSector, castSector_zero] at h1
    change A.alg.rho ((OS.sec x)⁻¹ * g * OS.sec x) (OS.sec x)⁻¹
      (u (OS.rep x) ((OS.sec x)⁻¹ * g * OS.sec x) hk) = fun _ => 0 at h1
    have h2 := congrArg (A.alg.rho _ (OS.sec x)) h1
    rw [linear_map_zero (A.alg.rho _ (OS.sec x)) (A.alg.rho_smul _ (OS.sec x))] at h2
    have hrm := A.alg.rho_mul ((OS.sec x)⁻¹ * g * OS.sec x) (OS.sec x)⁻¹ (OS.sec x) (u (OS.rep x) ((OS.sec x)⁻¹ * g * OS.sec x) hk)
    rw [h2, castSector_zero] at hrm
    have h3 := congrArg (castSector (by simp : ((OS.sec x)⁻¹ * OS.sec x)⁻¹ * ((OS.sec x)⁻¹ * g * OS.sec x) * ((OS.sec x)⁻¹ * OS.sec x) = (OS.sec x)⁻¹ * g * OS.sec x)) hrm.symm
    rw [castSector_zero, rho_eq_arg A.alg _ (inv_mul_cancel (OS.sec x)) _, castSector_castSector, A.alg.rho_one] at h3
    exact hu_ne (OS.rep x) ((OS.sec x)⁻¹ * g * OS.sec x) hk h3
  have heVec_fix : ∀ g x hx, P g x (eVec g x hx) = eVec g x hx := by
    intro g x hx
    simp only [eVec]
    have harg : (OS.sec x)⁻¹⁻¹ * ((OS.sec x)⁻¹ * g * OS.sec x) * (OS.sec x)⁻¹ = g := by
      simp only [inv_inv, mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left]
    have hk : X.act ((OS.sec x)⁻¹ * g * OS.sec x) (OS.rep x) = OS.rep x := by
      have h1 : (OS.sec x)⁻¹ * g * OS.sec x = shapiroH OS x g := by
        simp only [shapiroH, act_inv_fix X hx]
      rw [h1]; exact shapiroH_fix OS x g
    have h1 := hrho_P ((OS.sec x)⁻¹ * g * OS.sec x) (OS.sec x)⁻¹ (OS.rep x)
      (u (OS.rep x) ((OS.sec x)⁻¹ * g * OS.sec x) hk)
    have hact : X.act (OS.sec x)⁻¹⁻¹ (OS.rep x) = x := by rw [inv_inv]; exact OS.act_sec x
    rw [hu_fix (OS.rep x) ((OS.sec x)⁻¹ * g * OS.sec x) hk, hact] at h1
    simp only [P] at h1 ⊢
    rw [mul_castSector_right, castSector_castSector]
    have h2 := congrArg (castSector harg) h1
    rw [castSector_castSector] at h2
    exact h2
  have heVec_one : ∀ x, eVec 1 x (X.one_act x) = S.idem x := by
    intro x
    simp only [eVec]
    have h1 : (OS.sec x)⁻¹ * (1 : G) * OS.sec x = 1 := by simp
    have hgen : ∀ {k : G} (hk : k = 1) (hfix : X.act k (OS.rep x) = OS.rep x),
        u (OS.rep x) k hfix = castSector hk.symm (S.idem (OS.rep x)) := by
      intro k hk hfix; subst hk; exact hu_one (OS.rep x)
    rw [hgen h1 (by rw [h1]; exact X.one_act (OS.rep x)), rho_castSector, castSector_castSector]
    have hr := A.rho_one_basis (OS.sec x)⁻¹ (OS.rep x)
    have hact : X.act (OS.sec x)⁻¹⁻¹ (OS.rep x) = x := by rw [inv_inv]; exact OS.act_sec x
    rw [hact] at hr
    exact hr
  -- Basis multiplication: eVec(x, g₁) * eVec(x, g₂) = ω(x, g₁, g₂) • eVec(x, g₁ * g₂)
  have heVec_mul : ∀ g₁ g₂ x (h1 : X.act g₁ x = x) (h2 : X.act g₂ x = x),
      A.alg.mul g₁ g₂ (eVec g₁ x h1) (eVec g₂ x h2) =
        smulVec (ω.val x g₁ g₂) (eVec (g₁ * g₂) x (by rw [X.mul_act, h2, h1])) := by
    intro g₁ g₂ x h1 h2
    simp only [eVec]
    rw [mul_castSector_left, mul_castSector_right, castSector_castSector]
    let r := OS.rep x
    let s := OS.sec x
    let k₁ := s⁻¹ * g₁ * s
    let k₂ := s⁻¹ * g₂ * s
    have hk1 : X.act k₁ r = r := by
      have heq : k₁ = shapiroH OS x g₁ := by simp only [k₁, s, shapiroH, act_inv_fix X h1]
      rw [heq]; exact shapiroH_fix OS x g₁
    have hk2 : X.act k₂ r = r := by
      have heq : k₂ = shapiroH OS x g₂ := by simp only [k₂, s, shapiroH, act_inv_fix X h2]
      rw [heq]; exact shapiroH_fix OS x g₂
    have hpm := A.alg.rho_preserves_mul k₁ k₂ s⁻¹ (u r k₁ hk1) (u r k₂ hk2)
    have hstep : castSector (by simp only [k₁, k₂, inv_inv, mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left] :
          (s⁻¹⁻¹ * k₁ * s⁻¹) * (s⁻¹⁻¹ * k₂ * s⁻¹) = g₁ * g₂)
          (A.alg.mul (s⁻¹⁻¹ * k₁ * s⁻¹) (s⁻¹⁻¹ * k₂ * s⁻¹) (A.alg.rho k₁ s⁻¹ (u r k₁ hk1)) (A.alg.rho k₂ s⁻¹ (u r k₂ hk2))) =
        castSector (by simp only [k₁, k₂, inv_inv, mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left] :
          s⁻¹⁻¹ * (k₁ * k₂) * s⁻¹ = g₁ * g₂)
          (A.alg.rho (k₁ * k₂) s⁻¹ (A.alg.mul k₁ k₂ (u r k₁ hk1) (u r k₂ hk2))) := by
      rw [← hpm, castSector_castSector]
    rw [hstep, hσ_mul r k₁ k₂ hk1 hk2, A.alg.rho_smul, castSector_smul]
    have hk12 : k₁ * k₂ = s⁻¹ * (g₁ * g₂) * s := by simp only [k₁, k₂, mul_assoc, mul_inv_cancel_left]
    have hk12_fix : X.act (k₁ * k₂) r = r := by rw [X.mul_act, hk2, hk1]
    have hkg12_fix : X.act (s⁻¹ * (g₁ * g₂) * s) r = r := by rw [← hk12]; exact hk12_fix
    have hu12 : u r (k₁ * k₂) hk12_fix = castSector hk12.symm (u r (s⁻¹ * (g₁ * g₂) * s) hkg12_fix) := by
      have hgen : ∀ {a b : G} (hab : a = b) (ha : X.act a r = r) (hb : X.act b r = r),
          u r a ha = castSector hab.symm (u r b hb) := by
        intro a b hab ha hb; subst hab; rfl
      exact hgen hk12 hk12_fix hkg12_fix
    rw [hu12, rho_castSector, castSector_castSector]
    congr 1
    have hgen : ∀ {a₁ a₂ b₁ b₂ : G} (ha : a₁ = a₂) (hb : b₁ = b₂)
        (ha1 : X.act a₁ r = r) (hb1 : X.act b₁ r = r)
        (ha2 : X.act a₂ r = r) (hb2 : X.act b₂ r = r),
        σ r a₁ b₁ ha1 hb1 = σ r a₂ b₂ ha2 hb2 := by
      intro a₁ a₂ b₁ b₂ ha hb ha1 hb1 ha2 hb2; subst ha; subst hb; rfl
    exact hgen (by simp only [k₁, shapiroH, act_inv_fix X h1, s])
      (by simp only [k₂, shapiroH, act_inv_fix X h1, act_inv_fix X h2, s]) hk1 hk2
      (shapiroH_fix OS x g₁) (by change X.act _ (OS.rep x) = OS.rep x; rw [← OS.rep_inv g₁⁻¹ x]; exact shapiroH_fix OS (X.act g₁⁻¹ x) g₂)
  -- Basis rho: ρ^h_g(eVec(x, h)) = (ω(x, h, g) / ω(x, g, g⁻¹ h g)) • eVec(g⁻¹ • x, g⁻¹ h g)
  have heVec_rho : ∀ h g x (hx : X.act h x = x),
      A.alg.rho h g (eVec h x hx) =
        smulVec (ω.val x h g * (ω.val x g (g⁻¹ * h * g))⁻¹)
          (eVec (g⁻¹ * h * g) (X.act g⁻¹ x) (act_conj_fix_inv X hx)) := by
    intro h g x hx
    let r := OS.rep x
    let sx := OS.sec x
    let y := X.act g⁻¹ x
    let sy := OS.sec y
    have hry : OS.rep y = r := OS.rep_inv g⁻¹ x
    let k := sx⁻¹ * h * sx
    let hg := shapiroH OS x g
    have hk_eq : k = shapiroH OS x h := by simp only [k, shapiroH, act_inv_fix X hx, sx]
    have hkx : X.act k r = r := by rw [hk_eq]; exact shapiroH_fix OS x h
    have hgx : X.act hg r = r := shapiroH_fix OS x g
    have hconj_r : X.act (hg⁻¹ * k * hg) r = r := by
      have h1 := act_conj_fix_inv (g := hg) X hkx
      rw [act_inv_fix X hgx] at h1; exact h1
    -- First compute ρ^k_{hg}(u r k) = (σ(r, k, hg) / σ(r, hg, hg⁻¹ k hg)) • u(r, hg⁻¹ k hg) via graded_comm
    have hrho_u : A.alg.rho k hg (u r k hkx) =
        smulVec (σ r k hg hkx hgx * (σ r hg (hg⁻¹ * k * hg) hgx hconj_r)⁻¹)
          (u r (hg⁻¹ * k * hg) hconj_r) := by
      have hfix_r : P (hg⁻¹ * k * hg) r (A.alg.rho k hg (u r k hkx)) = A.alg.rho k hg (u r k hkx) := by
        have h1 := hrho_P k hg r (u r k hkx)
        rw [hu_fix r k hkx, act_inv_fix X hgx] at h1
        exact h1
      have hspan := h1d_span (hg⁻¹ * k * hg) r hconj_r
        (u r (hg⁻¹ * k * hg) hconj_r) (hu_ne r (hg⁻¹ * k * hg) hconj_r) (hu_fix r (hg⁻¹ * k * hg) hconj_r) _ hfix_r
      let c := A.alg.rho k hg (u r k hkx) (findNonzero (u r (hg⁻¹ * k * hg) hconj_r) (hu_ne r (hg⁻¹ * k * hg) hconj_r)).1 *
        (u r (hg⁻¹ * k * hg) hconj_r (findNonzero (u r (hg⁻¹ * k * hg) hconj_r) (hu_ne r (hg⁻¹ * k * hg) hconj_r)).1)⁻¹
      have hgc := A.alg.graded_comm k hg (u r k hkx) (u r hg hgx)
      rw [hspan] at hgc
      change castSector _ (A.alg.mul k hg (u r k hkx) (u r hg hgx)) =
        A.alg.mul hg (hg⁻¹ * k * hg) (u r hg hgx) (smulVec c (u r (hg⁻¹ * k * hg) hconj_r)) at hgc
      rw [hσ_mul r k hg hkx hgx, castSector_smul, A.alg.mul_smul_right,
        hσ_mul r hg (hg⁻¹ * k * hg) hgx hconj_r] at hgc
      have hkhg : k * hg = hg * (hg⁻¹ * k * hg) := by simp only [← mul_assoc, mul_inv_cancel, one_mul]
      let h_khg : X.act (k * hg) r = r := by rw [X.mul_act, hgx, hkx]
      let h_hgconj : X.act (hg * (hg⁻¹ * k * hg)) r = r := by rw [X.mul_act, hconj_r, hgx]
      have hu_cast : castSector hkhg (u r (k * hg) h_khg) = u r (hg * (hg⁻¹ * k * hg)) h_hgconj := by
        have hgen : ∀ {a b : G} (hab : a = b) (ha : X.act a r = r) (hb : X.act b r = r),
            castSector hab (u r a ha) = u r b hb := by
          intro a b hab ha hb; subst hab; rfl
        exact hgen hkhg h_khg h_hgconj
      rw [hu_cast] at hgc
      have idx := findNonzero (u r (hg * (hg⁻¹ * k * hg)) h_hgconj) (hu_ne r (hg * (hg⁻¹ * k * hg)) h_hgconj)
      have hi := congrFun hgc idx.1
      simp only [smulVec] at hi
      have hc_eq : σ r k hg hkx hgx = c * σ r hg (hg⁻¹ * k * hg) hgx hconj_r := by
        apply mul_right_cancel₀ idx.2
        rw [hi]; ac_rfl
      have hc_val : c = σ r k hg hkx hgx * (σ r hg (hg⁻¹ * k * hg) hgx hconj_r)⁻¹ := by
        rw [hc_eq, mul_assoc, mul_inv_cancel₀ (hσ_ne r hg (hg⁻¹ * k * hg) hgx hconj_r), mul_one]
      rw [← hc_val]
      exact hspan
    -- Now use sx⁻¹ * g = hg * sy⁻¹ to transport ρ_g(eVec h x) = ρ_{sy⁻¹}(ρ_{hg}(u r k))!
    have hdecomp : sx⁻¹ * g = hg * sy⁻¹ := by
      simp only [hg, shapiroH, sx, sy, y, mul_assoc, mul_inv_cancel, mul_one]
    have hconj_eq : hg⁻¹ * k * hg = sy⁻¹ * (g⁻¹ * h * g) * sy := by
      simp only [hg, shapiroH, k, sx, sy, y, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]
    have harg1 : (sx⁻¹ * g)⁻¹ * k * (sx⁻¹ * g) = g⁻¹ * h * g := by
      simp only [k, sx, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]
    have harg2 : g⁻¹ * ((sx⁻¹)⁻¹ * k * sx⁻¹) * g = (sx⁻¹ * g)⁻¹ * k * (sx⁻¹ * g) := by
      rw [mul_inv_rev]; simp only [mul_assoc]
    simp only [eVec]
    rw [rho_castSector, ← castSector_castSector harg2 harg1, A.alg.rho_mul,
      rho_eq_arg A.alg k hdecomp (u r k hkx),
      ← A.alg.rho_mul k hg sy⁻¹ (u r k hkx), hrho_u, A.alg.rho_smul, castSector_smul, castSector_smul,
      castSector_castSector]
    let hconj_y : X.act (sy⁻¹ * (g⁻¹ * h * g) * sy) (OS.rep y) = OS.rep y := by
      rw [hry, ← hconj_eq]; exact hconj_r
    have hu_conj : u r (hg⁻¹ * k * hg) hconj_r =
        castSector hconj_eq.symm (u (OS.rep y) (sy⁻¹ * (g⁻¹ * h * g) * sy) hconj_y) := by
      have hgen : ∀ {r₁ r₂ : Fin n} (hr : r₁ = r₂) {a b : G} (hab : a = b)
          (ha : X.act a r₁ = r₁) (hb : X.act b r₂ = r₂),
          u r₁ a ha = castSector hab.symm (u r₂ b hb) := by
        intro r₁ r₂ hr a b hab ha hb; subst hr; subst hab; rfl
      exact hgen hry.symm hconj_eq hconj_r hconj_y
    rw [hu_conj, rho_castSector, castSector_castSector, castSector_smul, castSector_castSector]
    have hgen_s : ∀ {a₁ a₂ b₁ b₂ : G} (ha : a₁ = a₂) (hb : b₁ = b₂)
        (ha1 : X.act a₁ r = r) (hb1 : X.act b₁ r = r)
        (ha2 : X.act a₂ r = r) (hb2 : X.act b₂ r = r),
        σ r a₁ b₁ ha1 hb1 = σ r a₂ b₂ ha2 hb2 := by
      intro a₁ a₂ b₁ b₂ ha hb ha1 hb1 ha2 hb2; subst ha; subst hb; rfl
    have h1 : σ r k hg hkx hgx = ω.val x h g :=
      hgen_s hk_eq (by simp only [hg, shapiroH, act_inv_fix X hx]) hkx hgx
        (shapiroH_fix OS x h) (by change X.act _ (OS.rep x) = OS.rep x; rw [← OS.rep_inv h⁻¹ x]; exact shapiroH_fix OS (X.act h⁻¹ x) g)
    have h2 : σ r hg (hg⁻¹ * k * hg) hgx hconj_r = ω.val x g (g⁻¹ * h * g) :=
      hgen_s rfl (by
        rw [hconj_eq]
        simp only [shapiroH, sy, y, act_inv_fix X (act_conj_fix_inv X hx)]) hgx hconj_r
        (shapiroH_fix OS x g) (by change X.act _ (OS.rep x) = OS.rep x; rw [← OS.rep_inv g⁻¹ x]; exact shapiroH_fix OS (X.act g⁻¹ x) (g⁻¹ * h * g))
    rw [h1, h2]
  exact ⟨⟨S, fun _ => rfl, P, fun _ _ _ => rfl, hP_smul, hP_mul,
    fun g x hx v => hnonfixed' g x (by rw [hXeq]; exact hx) v,
    h1d_span, ω, eVec, heVec_ne, heVec_fix, heVec_one, heVec_mul, heVec_rho⟩⟩

/-- Construct `SpectrumEquiv (mkSplitCrossedAlg X wt ... D.ω) A` from `D : SurjEquivBasis`. -/
private lemma isoFromSurjEquivBasis
    (G K : Type) [Group G] [Field K] [DecidableEq K]
    {n : Nat} (X : FinGSet G n) (wt : Fin n → K)
    (hwt_ne : ∀ x, wt x ≠ 0) (hwt_inv : ∀ g x, wt (X.act g x) = wt x)
    (A : CrossedGAlgebraOnSpectrum X wt)
    (D : SurjEquivBasis G K X wt A) :
    SpectrumEquiv (mkSplitCrossedAlg X wt hwt_ne hwt_inv D.ω) A := by
  obtain ⟨S, hS_idem, P, hP_def, hP_smul, hP_mul, hnonfixed, h1d_span, ω, eVec, heVec_ne, heVec_fix, heVec_one, heVec_mul, heVec_rho⟩ := D
  -- Define the isomorphism Φ : mkSplitAlg X wt ω ≃ A.alg by Φ(a) = ∑_i a_i • eVec g (fixPt g i)
  let Φto : ∀ g : G, (Fin (fixDim X g) → K) → (Fin (A.alg.d g) → K) := fun g a j =>
    finSum (fun i : Fin (fixDim X g) => a i * eVec g (fixPt X g i) (fixPt_spec X g i) j)
  let Φinv : ∀ g : G, (Fin (A.alg.d g) → K) → (Fin (fixDim X g) → K) := fun g v i =>
    let x := fixPt X g i
    let hx := fixPt_spec X g i
    let idx := (findNonzero (eVec g x hx) (heVec_ne g x hx)).1
    P g x v idx * (eVec g x hx idx)⁻¹
  have hΦ_add : ∀ g u₁ u₂, Φto g (addVec u₁ u₂) = addVec (Φto g u₁) (Φto g u₂) := by
    intro g u₁ u₂; funext j; simp only [Φto, addVec, ← finSum_add]
    exact finSum_congr (fun i => add_mul _ _ _)
  have hΦ_smul : ∀ g c v, Φto g (smulVec c v) = smulVec c (Φto g v) := by
    intro g c v; funext j; simp only [Φto, smulVec, ← finSum_smul_left]
    exact finSum_congr (fun i => by ac_rfl)
  have hΦ_std : ∀ g i, Φto g (stdBasis i) = eVec g (fixPt X g i) (fixPt_spec X g i) := by
    intro g i; funext j; simp only [Φto, stdBasis]
    have h1 : finSum (fun r : Fin (fixDim X g) => (if r = i then 1 else 0) * eVec g (fixPt X g r) (fixPt_spec X g r) j) =
        finSum (fun r : Fin (fixDim X g) => if r = i then eVec g (fixPt X g r) (fixPt_spec X g r) j else 0) :=
      finSum_congr (fun r => by by_cases h : r = i <;> simp [h])
    rw [h1, finSum_ite_eq]
  have hΦ_left : ∀ g a, Φinv g (Φto g a) = a := by
    intro g a; funext i
    let x := fixPt X g i
    let hx := fixPt_spec X g i
    have hP_phi : P g x (Φto g a) = smulVec (a i) (eVec g x hx) := by
      funext j
      have hlin := linear_map_finSum (P g x)
        (fun u₁ u₂ => by simp only [hP_def, A.alg.mul_add_right, castSector_add])
        (hP_smul g x) (fun r => smulVec (a r) (eVec g (fixPt X g r) (fixPt_spec X g r))) j
      simp only [smulVec] at hlin
      change P g x (fun j => finSum (fun r => a r * eVec g (fixPt X g r) (fixPt_spec X g r) j)) j =
        a i * eVec g x hx j
      rw [hlin]
      have h1 : finSum (fun r : Fin (fixDim X g) =>
            P g x (smulVec (a r) (eVec g (fixPt X g r) (fixPt_spec X g r))) j) =
          finSum (fun r : Fin (fixDim X g) => if r = i then a r * eVec g (fixPt X g r) (fixPt_spec X g r) j else 0) :=
        finSum_congr (fun r => by
          rw [hP_smul]
          have hPr : P g x (eVec g (fixPt X g r) (fixPt_spec X g r)) =
              if x = fixPt X g r then eVec g (fixPt X g r) (fixPt_spec X g r) else fun _ => 0 := by
            rw [← heVec_fix g (fixPt X g r) (fixPt_spec X g r), hP_mul]
            by_cases heq : x = fixPt X g r
            · rw [if_pos heq, if_pos heq, heq, heVec_fix]
            · rw [if_neg heq, if_neg heq]
          rw [hPr]
          by_cases hr : r = i
          · subst hr; rw [if_pos rfl, if_pos rfl]; rfl
          · have hne : x ≠ fixPt X g r := fun h => hr (fixPt_inj X g h.symm)
            rw [if_neg hne, if_neg hr]; simp only [smulVec, mul_zero])
      rw [h1, finSum_ite_eq]
    dsimp only [Φinv]
    rw [hP_phi]
    dsimp only [smulVec]
    rw [mul_assoc, mul_inv_cancel₀ (findNonzero (eVec g x hx) (heVec_ne g x hx)).2, mul_one]
  have hΦ_right : ∀ g v, Φto g (Φinv g v) = v := by
    intro g v
    -- First show v = ∑_{x : Fin n} P g x v
    have hP_sum : ∀ j : Fin (A.alg.d g), finSum (fun x : Fin n => P g x v j) = v j := by
      intro j
      have hlin := linear_map_finSum
        (fun a => castSector (one_mul g) (A.alg.mul 1 g a v))
        (fun a₁ a₂ => by rw [A.alg.mul_add_left, castSector_add])
        (fun c a => by rw [A.alg.mul_smul_left, castSector_smul])
        (fun x => S.idem x) j
      simp only [hP_def]
      rw [← hlin, show (fun k => finSum (fun x => S.idem x k)) = A.alg.unit from funext S.idem_sum,
        A.alg.one_mul g v]
    funext j
    rw [← hP_sum j]
    -- Each P g x v is either 0 (if g • x ≠ x) or Φinv g v i • eVec g x (if g • x = x)
    have hterm_eq : ∀ i : Fin (fixDim X g),
        Φinv g v i * eVec g (fixPt X g i) (fixPt_spec X g i) j = P g (fixPt X g i) v j := by
      intro i
      let x := fixPt X g i
      let hx := fixPt_spec X g i
      have hfixP : P g x (P g x v) = P g x v := by rw [hP_mul, if_pos rfl]
      exact (congrFun (h1d_span g x hx (eVec g x hx) (heVec_ne g x hx) (heVec_fix g x hx) (P g x v) hfixP) j).symm
    dsimp only [Φto]
    rw [finSum_congr hterm_eq]
    -- Sum over fixPred X g equals sum over Fin n since non-fixed terms vanish
    have h1 : ∀ x : Fin n, P g x v j =
        finSum (fun i : Fin (fixDim X g) => if fixPt X g i = x then P g x v j else 0) := by
      intro x
      by_cases hx : X.act g x = x
      · let i₀ := fixIdx X g x hx
        have h2 : finSum (fun i : Fin (fixDim X g) => if fixPt X g i = x then P g x v j else 0) =
            finSum (fun i : Fin (fixDim X g) => if i = i₀ then P g x v j else 0) :=
          finSum_congr (fun i => by
            by_cases hi : i = i₀
            · subst hi; rw [if_pos rfl, if_pos (fixPt_fixIdx X g x hx)]
            · have hne : fixPt X g i ≠ x := fun h => hi (by apply fixPt_inj X g; rw [h, fixPt_fixIdx])
              rw [if_neg hi, if_neg hne])
        rw [h2, finSum_ite_eq]
      · have hzero : P g x v = fun _ => 0 := hnonfixed g x hx v
        rw [hzero]
        symm
        rw [finSum_congr (fun i => by
          have hne : fixPt X g i ≠ x := fun h => hx (by rw [← h]; exact fixPt_spec X g i)
          rw [if_neg hne]), finSum_zero]
    conv_rhs => rw [finSum_congr h1]
    rw [finSum_comm]
    apply finSum_congr; intro i
    exact (finSum_ite_eq' (fixPt X g i) (fun x => P g x v j)).symm
  -- Verify Φ is a CrossedGAlgebraIso fixing V_1
  have hΦ_mul : ∀ (g h : G) (a : Fin (fixDim X g) → K) (b : Fin (fixDim X h) → K),
      Φto (g * h) ((mkSplitAlg X wt hwt_ne hwt_inv ω).mul g h a b) =
      A.alg.mul g h (Φto g a) (Φto h b) := by
    intro g h a b
    -- Expand both sides as bilinear combinations of stdBasis i and stdBasis j
    have ha_exp : a = fun r => finSum (fun i => a i * stdBasis i r) := by
      funext r
      have h1 : finSum (fun i : Fin (fixDim X g) => a i * stdBasis i r) =
          finSum (fun i : Fin (fixDim X g) => if r = i then a i else 0) :=
        finSum_congr (fun i => by simp only [stdBasis]; by_cases h' : r = i <;> simp [h'])
      rw [h1, finSum_ite_eq']
    have hb_exp : b = fun r => finSum (fun j => b j * stdBasis j r) := by
      funext r
      have h1 : finSum (fun j : Fin (fixDim X h) => b j * stdBasis j r) =
          finSum (fun j : Fin (fixDim X h) => if r = j then b j else 0) :=
        finSum_congr (fun j => by simp only [stdBasis]; by_cases h' : r = j <;> simp [h'])
      rw [h1, finSum_ite_eq']
    -- Check on basis vectors stdBasis i and stdBasis j!
    have hbasis_mul : ∀ (i : Fin (fixDim X g)) (j : Fin (fixDim X h)),
        Φto (g * h) ((mkSplitAlg X wt hwt_ne hwt_inv ω).mul g h (stdBasis i) (stdBasis j)) =
          A.alg.mul g h (eVec g (fixPt X g i) (fixPt_spec X g i)) (eVec h (fixPt X h j) (fixPt_spec X h j)) := by
      intro i j
      let x := fixPt X g i
      let y := fixPt X h j
      have hgx : X.act g x = x := fixPt_spec X g i
      have hhy : X.act h y = y := fixPt_spec X h j
      by_cases hxy : x = y
      · have hgh : X.act (g * h) x = x := by rw [X.mul_act, hxy, hhy, ← hxy, hgx]
        have hmul_mk : (mkSplitAlg X wt hwt_ne hwt_inv ω).mul g h (stdBasis i) (stdBasis j) =
            smulVec (ω.val x g h) (stdBasis (fixIdx X (g * h) x hgh)) := by
          funext (k : Fin (fixDim X (g * h)))
          dsimp only [mkSplitAlg, smulVec, stdBasis]
          by_cases hk : k = fixIdx X (g * h) x hgh
          · subst hk
            simp only [fixPt_fixIdx, dif_pos hgx, dif_pos (hxy.symm ▸ hhy : X.act h x = x), ↓reduceIte, mul_one]
            have hi : fixIdx X g x hgx = i := fixIdx_fixPt X g i hgx
            have hj : fixIdx X h x (hxy.symm ▸ hhy) = j := by
              apply fixPt_inj X h; rw [fixPt_fixIdx, hxy]
            rw [hi, hj, if_pos rfl, if_pos rfl, one_mul, one_mul]
          · have hne : fixPt X (g * h) k ≠ x := fun he => hk (by apply fixPt_inj X (g * h); rw [he, fixPt_fixIdx])
            rw [if_neg hk, mul_zero]
            by_cases hg1 : X.act g (fixPt X (g * h) k) = fixPt X (g * h) k
            · rw [dif_pos hg1]
              by_cases hh1 : X.act h (fixPt X (g * h) k) = fixPt X (g * h) k
              · rw [dif_pos hh1]
                have hne1 : fixIdx X g (fixPt X (g * h) k) hg1 ≠ i := fun heq => hne (by
                  have h1 := congrArg (fixPt X g) heq; rw [fixPt_fixIdx] at h1; exact h1)
                rw [if_neg hne1, zero_mul, zero_mul]
              · rw [dif_neg hh1]
            · rw [dif_neg hg1]
        rw [hmul_mk, hΦ_smul, hΦ_std]
        have he_eq : eVec h y hhy = eVec h x (hxy.symm ▸ hhy) := by
          have hgen : ∀ {x₁ x₂ : Fin n} (he : x₁ = x₂) (h1 : X.act h x₁ = x₁) (h2 : X.act h x₂ = x₂),
              eVec h x₁ h1 = eVec h x₂ h2 := by intro x₁ x₂ he h1 h2; subst he; rfl
          exact hgen hxy.symm _ _
        have he_gh : eVec (g * h) (fixPt X (g * h) (fixIdx X (g * h) x hgh)) (fixPt_spec X (g * h) _) =
            eVec (g * h) x hgh := by
          have hgen : ∀ {x₁ x₂ : Fin n} (he : x₁ = x₂) (h1 : X.act (g * h) x₁ = x₁) (h2 : X.act (g * h) x₂ = x₂),
              eVec (g * h) x₁ h1 = eVec (g * h) x₂ h2 := by intro x₁ x₂ he h1 h2; subst he; rfl
          exact hgen (fixPt_fixIdx X (g * h) x hgh) _ _
        rw [he_eq, he_gh, heVec_mul g h x hgx (hxy.symm ▸ hhy)]
      · -- x ≠ y: both sides are 0!
        have hmul_mk : (mkSplitAlg X wt hwt_ne hwt_inv ω).mul g h (stdBasis i) (stdBasis j) = fun _ => 0 := by
          funext k; dsimp only [mkSplitAlg]
          split
          · split
            · rename_i hg1 hh1
              by_cases hi : fixIdx X g (fixPt X (g * h) k) hg1 = i
              · have hkx : fixPt X (g * h) k = x := by
                  have h1 := congrArg (fixPt X g) hi; rw [fixPt_fixIdx] at h1; exact h1
                have hnj : fixIdx X h (fixPt X (g * h) k) hh1 ≠ j := fun hj => hxy (by
                  have h1 := congrArg (fixPt X h) hj; rw [fixPt_fixIdx, hkx] at h1; exact h1)
                simp only [stdBasis, if_neg hnj, mul_zero, zero_mul]
              · simp only [stdBasis, if_neg hi, zero_mul]
            · rfl
          · rfl
        rw [hmul_mk, linear_map_zero (Φto (g * h)) (hΦ_smul (g * h))]
        -- RHS: eVec g x * eVec h y = (idem x * eVec g x) * (idem y * eVec h y) = ... = 0
        symm
        -- Also eVec g x * (idem y * eVec h y) = (eVec g x * idem y) * eVec h y, and eVec g x * idem y = idem y * eVec g x
        -- Wait: eVec g x * idem y = idem y * ρ^g_1(eVec g x) = idem y * eVec g x = P g y (eVec g x) = P g y (P g x (eVec g x)) = 0!
        have hgc := A.alg.graded_comm g 1 (eVec g x hgx) (S.idem y)
        have hr1 := (castSector_eq_iff _ _ _).mp (A.alg.rho_one g (eVec g x hgx))
        rw [hr1, mul_castSector_right] at hgc
        have h2 : castSector (mul_one g) (A.alg.mul g 1 (eVec g x hgx) (S.idem y)) = fun _ => 0 := by
          have h3 := congrArg (castSector (by simp : (1 : G) * ((1 : G)⁻¹ * g * 1) = g)) hgc
          rw [castSector_castSector, castSector_castSector] at h3
          rw [h3, ← hP_def]
          rw [← heVec_fix g x hgx, hP_mul, if_neg (Ne.symm hxy)]
        have h3 : A.alg.mul g 1 (eVec g x hgx) (S.idem y) = fun _ => 0 := by
          have h4 := congrArg (castSector (mul_one g).symm) h2
          rw [castSector_castSector, castSector_zero] at h4; exact h4
        rw [← heVec_fix h y hhy]
        simp only [hP_def]
        rw [mul_castSector_right, ← A.alg.mul_assoc g 1 h (eVec g x hgx) (S.idem y) (eVec h y hhy),
          h3, mul_zero_left, castSector_zero, castSector_zero]
    -- Bilinear expansion
    funext m
    have hmul_add_l : ∀ u₁ u₂ : Fin (fixDim X g) → K,
        (mkSplitAlg X wt hwt_ne hwt_inv ω).mul g h (addVec u₁ u₂) b =
        addVec ((mkSplitAlg X wt hwt_ne hwt_inv ω).mul g h u₁ b) ((mkSplitAlg X wt hwt_ne hwt_inv ω).mul g h u₂ b) :=
      fun u₁ u₂ => (mkSplitAlg X wt hwt_ne hwt_inv ω).mul_add_left g h u₁ u₂ b
    have hmul_smul_l : ∀ (c : K) (u : Fin (fixDim X g) → K),
        (mkSplitAlg X wt hwt_ne hwt_inv ω).mul g h (smulVec c u) b =
        smulVec c ((mkSplitAlg X wt hwt_ne hwt_inv ω).mul g h u b) :=
      fun c u => (mkSplitAlg X wt hwt_ne hwt_inv ω).mul_smul_left g h c u b
    have hL1 := linear_map_finSum
      (fun u : Fin (fixDim X g) → K => Φto (g * h) ((mkSplitAlg X wt hwt_ne hwt_inv ω).mul g h u b))
      (fun u₁ u₂ => (congrArg (Φto (g * h)) (hmul_add_l u₁ u₂)).trans (hΦ_add (g * h) _ _))
      (fun c u => (congrArg (Φto (g * h)) (hmul_smul_l c u)).trans (hΦ_smul (g * h) c _))
      (fun i => smulVec (a i) (stdBasis i)) m
    simp only [smulVec] at hL1
    have hR1 := linear_map_finSum
      (fun u : Fin (fixDim X g) → K => A.alg.mul g h (Φto g u) (Φto h b))
      (fun u₁ u₂ => by rw [hΦ_add, A.alg.mul_add_left])
      (fun c u => by rw [hΦ_smul, A.alg.mul_smul_left])
      (fun i => smulVec (a i) (stdBasis i)) m
    simp only [smulVec] at hR1
    conv_lhs => rw [ha_exp]
    conv_rhs => rw [ha_exp]
    rw [hL1, hR1]
    apply finSum_congr; intro i
    have hstep1 : Φto (g * h) ((mkSplitAlg X wt hwt_ne hwt_inv ω).mul g h (smulVec (a i) (stdBasis i)) b) m =
        a i * Φto (g * h) ((mkSplitAlg X wt hwt_ne hwt_inv ω).mul g h (stdBasis i) b) m :=
      congrFun ((congrArg (Φto (g * h)) (hmul_smul_l (a i) (stdBasis i))).trans (hΦ_smul (g * h) (a i) _)) m
    have hstep2 : A.alg.mul g h (Φto g (smulVec (a i) (stdBasis i))) (Φto h b) m =
        a i * A.alg.mul g h (Φto g (stdBasis i)) (Φto h b) m := by
      rw [hΦ_smul, A.alg.mul_smul_left]; rfl
    refine hstep1.trans ((congrArg (a i * ·) ?_).trans hstep2.symm)
    have hmul_add_r : ∀ v₁ v₂ : Fin (fixDim X h) → K,
        (mkSplitAlg X wt hwt_ne hwt_inv ω).mul g h (stdBasis i) (addVec v₁ v₂) =
        addVec ((mkSplitAlg X wt hwt_ne hwt_inv ω).mul g h (stdBasis i) v₁)
          ((mkSplitAlg X wt hwt_ne hwt_inv ω).mul g h (stdBasis i) v₂) :=
      fun v₁ v₂ => (mkSplitAlg X wt hwt_ne hwt_inv ω).mul_add_right g h (stdBasis i) v₁ v₂
    have hmul_smul_r : ∀ (c : K) (v : Fin (fixDim X h) → K),
        (mkSplitAlg X wt hwt_ne hwt_inv ω).mul g h (stdBasis i) (smulVec c v) =
        smulVec c ((mkSplitAlg X wt hwt_ne hwt_inv ω).mul g h (stdBasis i) v) :=
      fun c v => (mkSplitAlg X wt hwt_ne hwt_inv ω).mul_smul_right g h c (stdBasis i) v
    have hL2 := linear_map_finSum
      (fun v : Fin (fixDim X h) → K => Φto (g * h) ((mkSplitAlg X wt hwt_ne hwt_inv ω).mul g h (stdBasis i) v))
      (fun v₁ v₂ => (congrArg (Φto (g * h)) (hmul_add_r v₁ v₂)).trans (hΦ_add (g * h) _ _))
      (fun c v => (congrArg (Φto (g * h)) (hmul_smul_r c v)).trans (hΦ_smul (g * h) c _))
      (fun j => smulVec (b j) (stdBasis j)) m
    simp only [smulVec] at hL2
    have hR2 := linear_map_finSum
      (fun v : Fin (fixDim X h) → K => A.alg.mul g h (Φto g (stdBasis i)) (Φto h v))
      (fun v₁ v₂ => by rw [hΦ_add, A.alg.mul_add_right])
      (fun c v => by rw [hΦ_smul, A.alg.mul_smul_right])
      (fun j => smulVec (b j) (stdBasis j)) m
    simp only [smulVec] at hR2
    refine (congrFun (congrArg (fun v => Φto (g * h) ((mkSplitAlg X wt hwt_ne hwt_inv ω).mul g h (stdBasis i) v)) hb_exp) m).trans ?_
    refine hL2.trans (Eq.trans ?_ (hR2.symm.trans (congrFun (congrArg (fun v => A.alg.mul g h (Φto g (stdBasis i)) (Φto h v)) hb_exp.symm) m)))
    apply finSum_congr; intro j
    have hs1 : Φto (g * h) ((mkSplitAlg X wt hwt_ne hwt_inv ω).mul g h (stdBasis i) (smulVec (b j) (stdBasis j))) m =
        b j * Φto (g * h) ((mkSplitAlg X wt hwt_ne hwt_inv ω).mul g h (stdBasis i) (stdBasis j)) m :=
      congrFun ((congrArg (Φto (g * h)) (hmul_smul_r (b j) (stdBasis j))).trans (hΦ_smul (g * h) (b j) _)) m
    have hs2 : A.alg.mul g h (Φto g (stdBasis i)) (Φto h (smulVec (b j) (stdBasis j))) m =
        b j * A.alg.mul g h (eVec g (fixPt X g i) (fixPt_spec X g i)) (eVec h (fixPt X h j) (fixPt_spec X h j)) m := by
      rw [hΦ_smul, A.alg.mul_smul_right, hΦ_std, hΦ_std]; rfl
    exact hs1.trans ((congrArg (b j * ·) (congrFun (hbasis_mul i j) m)).trans hs2.symm)
  have hΦ_rho : ∀ (h g : G) (a : Fin (fixDim X h) → K),
      Φto (g⁻¹ * h * g) ((mkSplitAlg X wt hwt_ne hwt_inv ω).rho h g a) =
      A.alg.rho h g (Φto h a) := by
    intro h g a
    have ha_exp : a = fun r => finSum (fun i => a i * stdBasis i r) := by
      funext r
      have h1 : finSum (fun i : Fin (fixDim X h) => a i * stdBasis i r) =
          finSum (fun i : Fin (fixDim X h) => if r = i then a i else 0) :=
        finSum_congr (fun i => by simp only [stdBasis]; by_cases h' : r = i <;> simp [h'])
      rw [h1, finSum_ite_eq']
    have hbasis_rho : ∀ i : Fin (fixDim X h),
        Φto (g⁻¹ * h * g) ((mkSplitAlg X wt hwt_ne hwt_inv ω).rho h g (stdBasis i)) =
          A.alg.rho h g (eVec h (fixPt X h i) (fixPt_spec X h i)) := by
      intro i
      let x := fixPt X h i
      have hx : X.act h x = x := fixPt_spec X h i
      let y := X.act g⁻¹ x
      have hy : X.act (g⁻¹ * h * g) y = y := act_conj_fix_inv X hx
      have hrho_mk : (mkSplitAlg X wt hwt_ne hwt_inv ω).rho h g (stdBasis i) =
          smulVec (ω.val x h g * (ω.val x g (g⁻¹ * h * g))⁻¹) (stdBasis (fixIdx X (g⁻¹ * h * g) y hy)) := by
        funext (k : Fin (fixDim X (g⁻¹ * h * g)))
        dsimp only [mkSplitAlg]
        by_cases hk : k = fixIdx X (g⁻¹ * h * g) y hy
        · subst hk
          simp only [fixPt_fixIdx, y, act_mul_inv_cancel, smulVec, stdBasis, ↓reduceIte, mul_one]
          have hi : ∀ h', fixIdx X h x h' = i := fun h' => by
            apply fixPt_inj X h; rw [fixPt_fixIdx]
          rw [hi, if_pos rfl, one_mul]
        · have hne : fixPt X (g⁻¹ * h * g) k ≠ y := fun h1 => hk (by
            apply fixPt_inj X (g⁻¹ * h * g); rw [h1, fixPt_fixIdx])
          have hne_i : fixIdx X h (X.act g (fixPt X (g⁻¹ * h * g) k)) (act_conj_fix X (fixPt_spec X (g⁻¹ * h * g) k)) ≠ i := fun heq => hne (by
            have h1 := congrArg (fixPt X h) heq
            rw [fixPt_fixIdx] at h1
            have h2 := congrArg (X.act g⁻¹) h1
            rw [act_inv_cancel] at h2; exact h2)
          simp only [smulVec, stdBasis, if_neg hk, if_neg hne_i, zero_mul, mul_zero]
      rw [hrho_mk, hΦ_smul, hΦ_std]
      have he_eq : eVec (g⁻¹ * h * g) (fixPt X (g⁻¹ * h * g) (fixIdx X (g⁻¹ * h * g) y hy)) (fixPt_spec X (g⁻¹ * h * g) (fixIdx X (g⁻¹ * h * g) y hy)) =
          eVec (g⁻¹ * h * g) y hy := by
        have hgen : ∀ {z₁ z₂ : Fin n} (hz : z₁ = z₂)
            (h1 : X.act (g⁻¹ * h * g) z₁ = z₁) (h2 : X.act (g⁻¹ * h * g) z₂ = z₂),
            eVec (g⁻¹ * h * g) z₁ h1 = eVec (g⁻¹ * h * g) z₂ h2 := by
          intro z₁ z₂ hz h1 h2; subst hz; rfl
        exact hgen (fixPt_fixIdx X (g⁻¹ * h * g) y hy) _ _
      rw [he_eq, heVec_rho h g x hx]
    funext m
    have hrho_add : ∀ u₁ u₂ : Fin (fixDim X h) → K,
        (mkSplitAlg X wt hwt_ne hwt_inv ω).rho h g (addVec u₁ u₂) =
        addVec ((mkSplitAlg X wt hwt_ne hwt_inv ω).rho h g u₁) ((mkSplitAlg X wt hwt_ne hwt_inv ω).rho h g u₂) :=
      fun u₁ u₂ => (mkSplitAlg X wt hwt_ne hwt_inv ω).rho_add h g u₁ u₂
    have hrho_smul : ∀ (c : K) (u : Fin (fixDim X h) → K),
        (mkSplitAlg X wt hwt_ne hwt_inv ω).rho h g (smulVec c u) =
        smulVec c ((mkSplitAlg X wt hwt_ne hwt_inv ω).rho h g u) :=
      fun c u => (mkSplitAlg X wt hwt_ne hwt_inv ω).rho_smul h g c u
    have hL := linear_map_finSum
      (fun u : Fin (fixDim X h) → K => Φto (g⁻¹ * h * g) ((mkSplitAlg X wt hwt_ne hwt_inv ω).rho h g u))
      (fun u₁ u₂ => (congrArg (Φto (g⁻¹ * h * g)) (hrho_add u₁ u₂)).trans (hΦ_add (g⁻¹ * h * g) _ _))
      (fun c u => (congrArg (Φto (g⁻¹ * h * g)) (hrho_smul c u)).trans (hΦ_smul (g⁻¹ * h * g) c _))
      (fun i => smulVec (a i) (stdBasis i)) m
    simp only [smulVec] at hL
    have hR := linear_map_finSum
      (fun u : Fin (fixDim X h) → K => A.alg.rho h g (Φto h u))
      (fun u₁ u₂ => by rw [hΦ_add, A.alg.rho_add])
      (fun c u => by rw [hΦ_smul, A.alg.rho_smul])
      (fun i => smulVec (a i) (stdBasis i)) m
    simp only [smulVec] at hR
    conv_lhs => rw [ha_exp]
    conv_rhs => rw [ha_exp]
    rw [hL, hR]
    apply finSum_congr; intro i
    have hstep1 : Φto (g⁻¹ * h * g) ((mkSplitAlg X wt hwt_ne hwt_inv ω).rho h g (smulVec (a i) (stdBasis i))) m =
        a i * Φto (g⁻¹ * h * g) ((mkSplitAlg X wt hwt_ne hwt_inv ω).rho h g (stdBasis i)) m :=
      congrFun ((congrArg (Φto (g⁻¹ * h * g)) (hrho_smul (a i) (stdBasis i))).trans (hΦ_smul (g⁻¹ * h * g) (a i) _)) m
    have hstep2 : A.alg.rho h g (Φto h (smulVec (a i) (stdBasis i))) m =
        a i * A.alg.rho h g (eVec h (fixPt X h i) (fixPt_spec X h i)) m := by
      rw [hΦ_smul, A.alg.rho_smul, hΦ_std]; rfl
    exact hstep1.trans ((congrArg (a i * ·) (congrFun (hbasis_rho i) m)).trans hstep2.symm)
  have hΦ_unit : Φto 1 (mkSplitAlg X wt hwt_ne hwt_inv ω).unit = A.alg.unit := by
    funext j
    dsimp only [Φto, mkSplitAlg]
    rw [finSum_congr (fun i => by rw [one_mul, heVec_one])]
    -- Reindex from Fin (fixDim X 1) to Fin n
    have hgen : ∀ {m : Nat} (hd : m = n) (f : Fin m → K) (g : Fin n → K),
        (∀ i : Fin m, f i = g (hd ▸ i)) → finSum f = finSum g := by
      intro m hd f g hfg; subst hd; exact finSum_congr hfg
    have hreidx := hgen (fixDim_one X)
      (fun i => S.idem (fixPt X 1 i) j) (fun x => S.idem x j) (fun i => by
        have hpt : fixPt X 1 i = (fixDim_one X ▸ i : Fin n) := by
          have h2 := fixPt_one_cast X (fixDim_one X ▸ i)
          rw [eqRec_fin_cancel (fixDim_one X).symm i] at h2; exact h2
        rw [hpt])
    rw [hreidx, S.idem_sum j]
  have hΦ_eps : ∀ a, A.alg.eps (Φto 1 a) = (mkSplitAlg X wt hwt_ne hwt_inv ω).eps a := by
    intro a
    have ha_exp : a = fun r => finSum (fun i => a i * stdBasis i r) := by
      funext r
      have h1 : finSum (fun i : Fin (fixDim X 1) => a i * stdBasis i r) =
          finSum (fun i : Fin (fixDim X 1) => if i = r then a i else 0) :=
        finSum_congr (fun i => by simp only [stdBasis]; by_cases h : r = i <;> simp [h, eq_comm])
      rw [h1, finSum_ite_eq]
    have hlin := linear_func_expand (fun u => A.alg.eps (Φto 1 u))
      (fun u₁ u₂ => by rw [hΦ_add, A.alg.eps_add])
      (fun c u => by rw [hΦ_smul, A.alg.eps_smul]) a
    rw [hlin]
    dsimp only [mkSplitAlg]
    apply finSum_congr; intro i
    rw [hΦ_std, heVec_one, hS_idem, A.eps_basis, mul_comm]
  let Φ : CrossedGAlgebraIso (mkSplitAlg X wt hwt_ne hwt_inv ω) A.alg := {
    toFun := Φto
    invFun := Φinv
    left_inv := hΦ_left
    right_inv := hΦ_right
    map_add := hΦ_add
    map_smul := hΦ_smul
    map_mul := hΦ_mul
    map_unit := hΦ_unit
    map_eps := hΦ_eps
    map_rho := hΦ_rho
  }
  refine ⟨Φ, fun x => ?_⟩
  have hstd : ((fixDim_one X).symm ▸ stdBasis (K := K) x : Fin (fixDim X 1) → K) =
      stdBasis (fixIdx X 1 x (X.one_act x)) := by
    funext k
    have hgen : ∀ {m : Nat} (hd : m = n) (u : Fin n → K) (j : Fin m),
        (hd.symm ▸ u : Fin m → K) j = u (hd ▸ j) := by
      intro m hd u j; subst hd; rfl
    rw [hgen (fixDim_one X) (stdBasis x) k]
    simp only [stdBasis]
    have hpt : (fixDim_one X ▸ k : Fin n) = fixPt X 1 k := by
      have h2 := fixPt_one_cast X (fixDim_one X ▸ k)
      rw [eqRec_fin_cancel (fixDim_one X).symm k] at h2; exact h2.symm
    rw [hpt]
    by_cases hk : k = fixIdx X 1 x (X.one_act x)
    · subst hk; rw [fixPt_fixIdx, if_pos rfl, if_pos rfl]
    · have hne : fixPt X 1 k ≠ x := fun h => hk (by apply fixPt_inj X 1; rw [h, fixPt_fixIdx])
      rw [if_neg hk, if_neg hne]
  rw [← hS_idem x]
  change Φto 1 ((fixDim_one X).symm ▸ stdBasis (K := K) x : Fin (fixDim X 1) → K) = S.idem x
  rw [hstd, hΦ_std, heVec_one, fixPt_fixIdx]


/-- Surjectivity of `mkSplitMap` given an `OrbitSection X` and `CharZeroProp K`. -/
private lemma mkSplitMap_surjective
    (G K : Type) [Group G] [DecidableEq G] [Field K] [DecidableEq K]
    (hchar : CharZeroProp K)
    {n : Nat} (X : FinGSet G n) (wt : Fin n → K)
    (hwt_ne : ∀ x, wt x ≠ 0) (hwt_inv : ∀ g x, wt (X.act g x) = wt x)
    (OS : OrbitSection X) :
    Function.Surjective (mkSplitMap X wt hwt_ne hwt_inv) := by
  intro q
  induction q using Quot.ind with
  | _ A =>
    obtain ⟨D⟩ := buildSurjEquivBasis G K hchar X wt hwt_ne OS A
    exact ⟨Quot.mk _ D.ω, Quot.sound (isoFromSurjEquivBasis G K X wt hwt_ne hwt_inv A D)⟩

private def mkOrbitMinPairGo {G : Type*} [Group G] {n : Nat} (X : FinGSet G n) (x : Fin n) :
    ∀ (m : Nat) (f : Fin m → G),
      { p : Fin n × G // X.act p.2 x = p.1 ∧ ∀ i : Fin m, p.1.val ≤ (X.act (f i) x).val }
  | 0, _ => ⟨(x, 1), X.one_act x, fun i => Fin.elim0 i⟩
  | m + 1, f =>
    let prev := mkOrbitMinPairGo X x m (fun i => f i.castSucc)
    let cand := X.act (f (Fin.last m)) x
    if hle : cand.val ≤ prev.1.1.val then
      ⟨(cand, f (Fin.last m)), rfl, Fin.lastCases (Nat.le_refl _) (fun j => Nat.le_trans hle (prev.2.2 j))⟩
    else
      ⟨prev.1, prev.2.1, Fin.lastCases (Nat.le_of_not_le hle) (fun j => prev.2.2 j)⟩

/-- Constructively build an `OrbitSection X` from `FinEnum G` by picking the minimum element in each orbit. -/
private def mkOrbitSectionFromEnum {G : Type*} [Group G] (E : FinEnum G)
    {n : Nat} (X : FinGSet G n) : OrbitSection X := by
  let minPair : (x : Fin n) → { p : Fin n × G // X.act p.2 x = p.1 ∧ ∀ k : Fin E.card, p.1.val ≤ (X.act (E.toFun k) x).val } :=
    fun x => mkOrbitMinPairGo X x E.card E.toFun
  let rep : Fin n → Fin n := fun x => (minPair x).1.1
  let hrep_le : ∀ x g, (rep x).val ≤ (X.act g x).val := fun x g => by
    have h1 := (minPair x).2.2 (E.invFun g)
    rw [E.right_inv g] at h1
    exact h1
  let hrep_inv : ∀ g x, rep (X.act g x) = rep x := fun g x => by
    apply Fin.ext
    apply Nat.le_antisymm
    · have h1 := hrep_le (X.act g x) ((minPair x).1.2 * g⁻¹)
      rw [X.mul_act, act_inv_cancel, (minPair x).2.1] at h1
      exact h1
    · have h1 := hrep_le x ((minPair (X.act g x)).1.2 * g)
      rw [X.mul_act, (minPair (X.act g x)).2.1] at h1
      exact h1
  let sec : Fin n → G := fun x => if rep x = x then 1 else ((minPair x).1.2)⁻¹
  exact {
    rep := rep
    sec := sec
    act_sec := fun x => by
      simp only [sec]
      split
      · rename_i heq; rw [X.one_act, heq]
      · have h1 := (minPair x).2.1
        have h2 := congrArg (X.act ((minPair x).1.2)⁻¹) h1
        rw [act_inv_cancel] at h2
        exact h2.symm
    rep_inv := hrep_inv
    sec_rep := fun x => by
      simp only [sec]
      have hidem : rep (rep x) = rep x := by
        have h := hrep_inv (minPair x).1.2 x
        rw [(minPair x).2.1] at h
        exact h
      rw [if_pos hidem]
  }

/-- Proof of Part 3: General split semisimple classification via `H^2_G(X, Kˣ)`. -/
private lemma part3_general_classification
    (G K : Type) [Group G] [DecidableEq G] [Field K] [DecidableEq K]
    (hchar : CharZeroProp K)
    (E : FinEnum G)
    (n : Nat) (X : FinGSet G n) (wt : Fin n → K)
    (hwt_ne : ∀ x, wt x ≠ 0) (hwt_inv : ∀ g x, wt (X.act g x) = wt x) :
    ∃ f : EquivH2 G K X → Quot (SpectrumEquiv (X := X) (wt := wt)),
      Function.Bijective f := by
  let OS := mkOrbitSectionFromEnum E X
  exact ⟨mkSplitMap X wt hwt_ne hwt_inv,
    mkSplitMap_injective X wt hwt_ne hwt_inv OS,
    mkSplitMap_surjective G K hchar X wt hwt_ne hwt_inv OS⟩

/-- Proof of Part 2: Transitive (simple) classification via `H^2(Stab_G(x₀), Kˣ)`. -/
private lemma part2_transitive_classification
    (G K : Type) [Group G] [DecidableEq G] [Field K] [DecidableEq K]
    (hchar : CharZeroProp K)
    (n : Nat) (X : FinGSet G n) (x₀ : Fin n)
    (sec : Fin n → G) (hsec : ∀ x, X.act (sec x) x₀ = x) (hsec0 : sec x₀ = 1)
    (wt₀ : K) (hwt₀ : wt₀ ≠ 0) :
    ∃ f : GroupH2 (Stabilizer X x₀) K →
        Quot (SpectrumEquiv (X := X) (wt := fun _ => wt₀)),
      Function.Bijective f := by
  let OS : OrbitSection X := {
    rep := fun _ => x₀
    sec := sec
    act_sec := hsec
    rep_inv := fun _ _ => rfl
    sec_rep := fun _ => hsec0
  }
  -- Construct bijection GroupH2 (Stabilizer X x₀) K → EquivH2 G K X
  let toAG : GroupCocycle2 (Stabilizer X x₀) K → ActionGroupoidCocycle2 G K X := fun σ => {
    val := fun x g₁ g₂ =>
      σ.val ⟨shapiroH OS x g₁, shapiroH_fix OS x g₁⟩
            ⟨shapiroH OS (X.act g₁⁻¹ x) g₂, shapiroH_fix OS (X.act g₁⁻¹ x) g₂⟩
    val_ne_zero := fun _ _ _ => σ.val_ne_zero _ _
    val_one_left := fun x g => by
      have h1 : (⟨shapiroH OS x 1, shapiroH_fix OS x 1⟩ : Stabilizer X x₀) = 1 :=
        Subtype.ext (shapiroH_one OS x)
      rw [h1, σ.val_one_left]
    val_one_right := fun x g => by
      have h1 : (⟨shapiroH OS (X.act g⁻¹ x) 1, shapiroH_fix OS (X.act g⁻¹ x) 1⟩ : Stabilizer X x₀) = 1 :=
        Subtype.ext (shapiroH_one OS (X.act g⁻¹ x))
      rw [h1, σ.val_one_right]
    cocycle := fun x g₁ g₂ g₃ => by
      have hc := σ.cocycle ⟨shapiroH OS x g₁, shapiroH_fix OS x g₁⟩
        ⟨shapiroH OS (X.act g₁⁻¹ x) g₂, shapiroH_fix OS (X.act g₁⁻¹ x) g₂⟩
        ⟨shapiroH OS (X.act (g₁ * g₂)⁻¹ x) g₃, shapiroH_fix OS (X.act (g₁ * g₂)⁻¹ x) g₃⟩
      have h12 : (⟨shapiroH OS x g₁, shapiroH_fix OS x g₁⟩ : Stabilizer X x₀) *
          ⟨shapiroH OS (X.act g₁⁻¹ x) g₂, shapiroH_fix OS (X.act g₁⁻¹ x) g₂⟩ =
          ⟨shapiroH OS x (g₁ * g₂), shapiroH_fix OS x (g₁ * g₂)⟩ :=
        Subtype.ext (shapiroH_mul OS x g₁ g₂).symm
      have h23 : (⟨shapiroH OS (X.act g₁⁻¹ x) g₂, shapiroH_fix OS (X.act g₁⁻¹ x) g₂⟩ : Stabilizer X x₀) *
          ⟨shapiroH OS (X.act (g₁ * g₂)⁻¹ x) g₃, shapiroH_fix OS (X.act (g₁ * g₂)⁻¹ x) g₃⟩ =
          ⟨shapiroH OS (X.act g₁⁻¹ x) (g₂ * g₃), shapiroH_fix OS (X.act g₁⁻¹ x) (g₂ * g₃)⟩ := by
        apply Subtype.ext
        have hact : X.act g₂⁻¹ (X.act g₁⁻¹ x) = X.act (g₁ * g₂)⁻¹ x := by rw [mul_inv_rev, X.mul_act]
        change shapiroH OS (X.act g₁⁻¹ x) g₂ * shapiroH OS (X.act (g₁ * g₂)⁻¹ x) g₃ =
          shapiroH OS (X.act g₁⁻¹ x) (g₂ * g₃)
        rw [shapiroH_mul OS (X.act g₁⁻¹ x) g₂ g₃, hact]
      have hact : X.act g₂⁻¹ (X.act g₁⁻¹ x) = X.act (g₁ * g₂)⁻¹ x := by rw [mul_inv_rev, X.mul_act]
      rw [h12, h23] at hc
      have h3 : (⟨shapiroH OS (X.act g₂⁻¹ (X.act g₁⁻¹ x)) g₃, shapiroH_fix OS (X.act g₂⁻¹ (X.act g₁⁻¹ x)) g₃⟩ : Stabilizer X x₀) =
          ⟨shapiroH OS (X.act (g₁ * g₂)⁻¹ x) g₃, shapiroH_fix OS (X.act (g₁ * g₂)⁻¹ x) g₃⟩ :=
        Subtype.ext (by rw [hact])
      rw [h3]
      exact hc
  }
  let toAG_map : GroupH2 (Stabilizer X x₀) K → EquivH2 G K X :=
    Quot.lift (fun σ => Quot.mk _ (toAG σ)) (fun σ₁ σ₂ h => by
      obtain ⟨b, hb_ne, hb1, hrel⟩ := h
      apply Quot.sound
      refine ⟨fun x g => b ⟨shapiroH OS x g, shapiroH_fix OS x g⟩,
        fun _ _ => hb_ne _,
        fun x => by
          have h1 : (⟨shapiroH OS x 1, shapiroH_fix OS x 1⟩ : Stabilizer X x₀) = 1 :=
            Subtype.ext (shapiroH_one OS x)
          dsimp only; rw [h1, hb1],
        fun x g₁ g₂ => ?_⟩
      have h12 : (⟨shapiroH OS x (g₁ * g₂), shapiroH_fix OS x (g₁ * g₂)⟩ : Stabilizer X x₀) =
          ⟨shapiroH OS x g₁, shapiroH_fix OS x g₁⟩ *
            ⟨shapiroH OS (X.act g₁⁻¹ x) g₂, shapiroH_fix OS (X.act g₁⁻¹ x) g₂⟩ :=
        Subtype.ext (shapiroH_mul OS x g₁ g₂)
      dsimp only [toAG]; rw [h12]
      exact hrel _ _)
  let res : ActionGroupoidCocycle2 G K X → GroupCocycle2 (Stabilizer X x₀) K := fun ω => {
    val := fun h₁ h₂ => ω.val x₀ h₁.1 h₂.1
    val_ne_zero := fun _ _ => ω.val_ne_zero _ _ _
    val_one_left := fun h => ω.val_one_left x₀ h.1
    val_one_right := fun h => ω.val_one_right x₀ h.1
    cocycle := fun h₁ h₂ h₃ => by
      have hc := ω.cocycle x₀ h₁.1 h₂.1 h₃.1
      rw [act_inv_fix X h₁.2] at hc
      exact hc
  }
  let res_map : EquivH2 G K X → GroupH2 (Stabilizer X x₀) K :=
    Quot.lift (fun ω => Quot.mk _ (res ω)) (fun ω₁ ω₂ h => by
      obtain ⟨b, hb_ne, hb1, hrel⟩ := h
      apply Quot.sound
      refine ⟨fun h => b x₀ h.1, fun h => hb_ne x₀ h.1, hb1 x₀, fun h₁ h₂ => ?_⟩
      have hr := hrel x₀ h₁.1 h₂.1
      rw [act_inv_fix X h₁.2] at hr
      exact hr)
  have hleft : ∀ q, res_map (toAG_map q) = q := by
    intro q
    induction q using Quot.ind with
    | _ σ =>
      change Quot.mk _ (res (toAG σ)) = Quot.mk _ σ
      have heq : res (toAG σ) = σ := by
        cases σ with
        | mk val vn v1l v1r vc =>
          dsimp only [res, toAG]
          congr 1
          funext h₁ h₂
          have e1 : (⟨shapiroH OS x₀ h₁.1, shapiroH_fix OS x₀ h₁.1⟩ : Stabilizer X x₀) = h₁ :=
            Subtype.ext (shapiroH_rep OS rfl h₁.2)
          have e2 : (⟨shapiroH OS (X.act h₁.1⁻¹ x₀) h₂.1, shapiroH_fix OS (X.act h₁.1⁻¹ x₀) h₂.1⟩ : Stabilizer X x₀) = h₂ :=
            Subtype.ext (by rw [act_inv_fix X h₁.2]; exact shapiroH_rep OS rfl h₂.2)
          rw [e1, e2]
      rw [heq]
  have hright : ∀ q, toAG_map (res_map q) = q := by
    intro q
    induction q using Quot.ind with
    | _ ω =>
      change Quot.mk _ (toAG (res ω)) = Quot.mk _ ω
      have heq : toAG (res ω) = shapiroLift OS ω := rfl
      rw [heq]
      exact Quot.sound (agCohom_symm (shapiro_cohomologous OS ω))
  have htoAG_bij : Function.Bijective toAG_map :=
    ⟨fun a b h => by rw [← hleft a, ← hleft b, h], fun y => ⟨res_map y, hright y⟩⟩
  have hsplit_bij : Function.Bijective (mkSplitMap X (fun _ => wt₀) (fun _ => hwt₀) (fun _ _ => rfl)) :=
    ⟨mkSplitMap_injective X (fun _ => wt₀) (fun _ => hwt₀) (fun _ _ => rfl) OS,
     mkSplitMap_surjective G K hchar X (fun _ => wt₀) (fun _ => hwt₀) (fun _ _ => rfl) OS⟩
  exact ⟨fun q => mkSplitMap X (fun _ => wt₀) (fun _ => hwt₀) (fun _ _ => rfl) (toAG_map q),
    Function.Bijective.comp hsplit_bij htoAG_bij⟩


/-! ### Section 4: Part 4 (Unitary `dim(A_h) = 1` Classification via `H^2(G, U(1))`) -/

private lemma fin1_eq_zero (i : Fin 1) : i = 0 :=
  Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.2))

private lemma u1_ne_zero {K : Type*} [Field K] {I : InvolutiveField K} (z : U1 I) :
    z.1 ≠ 0 := by
  intro hz
  have h := z.2
  rw [hz, zero_mul] at h
  exact zero_ne_one h

private lemma u1_conj_eq_inv {K : Type*} [Field K] {I : InvolutiveField K} (z : U1 I) :
    I.conj z.1 = (z.1)⁻¹ :=
  mul_left_cancel₀ (u1_ne_zero z) (by rw [z.2, mul_inv_cancel₀ (u1_ne_zero z)])

private lemma conj_inv {K : Type*} [Field K] (I : InvolutiveField K) {x : K} (hx : x ≠ 0) :
    I.conj x⁻¹ = (I.conj x)⁻¹ := by
  have h1 : I.conj x * I.conj x⁻¹ = 1 := by
    rw [← I.conj_mul, mul_inv_cancel₀ hx, I.conj_one]
  have hne : I.conj x ≠ 0 := by
    intro h0; rw [h0, zero_mul] at h1; exact zero_ne_one h1
  exact mul_left_cancel₀ hne (by rw [h1, mul_inv_cancel₀ hne])

private lemma castSector_dim1 {G K : Type*} {g₁ g₂ : G} (hg : g₁ = g₂)
    (v : Fin 1 → K) (i : Fin 1) :
    castSector (d := fun _ : G => 1) hg v i = v 0 := by
  subst hg; rw [fin1_eq_zero i]; rfl

private lemma finSum_one {K : Type*} [AddCommMonoid K] (f : Fin 1 → K) :
    finSum f = f 0 := by
  show (0 : K) + f (Fin.last 0) = f 0
  rw [zero_add]; rfl

private lemma ucocycle_inv_symm {G K : Type*} [Group G] [Field K] {I : InvolutiveField K}
    (ω : UnitaryCocycle2 G K I) (g : G) :
    (ω.val g g⁻¹).1 = (ω.val g⁻¹ g).1 := by
  have h := ω.cocycle g g⁻¹ g
  rw [mul_inv_cancel, inv_mul_cancel, ω.val_one_left, ω.val_one_right, mul_one, one_mul] at h
  exact h

private lemma ucocycle_coprod_id {G K : Type*} [Group G] [Field K] {I : InvolutiveField K}
    (ω : UnitaryCocycle2 G K I) (g h : G) :
    ((ω.val h⁻¹ h).1)⁻¹ * (ω.val (g * h) h⁻¹).1 = ((ω.val g h).1)⁻¹ := by
  have hc := ω.cocycle g h h⁻¹
  rw [mul_inv_cancel, ω.val_one_right, one_mul, ucocycle_inv_symm ω h] at hc
  have hne_gh := u1_ne_zero (ω.val g h)
  have hne_hh := u1_ne_zero (ω.val h⁻¹ h)
  apply mul_left_cancel₀ hne_gh
  rw [mul_inv_cancel₀ hne_gh]
  calc (ω.val g h).1 * (((ω.val h⁻¹ h).1)⁻¹ * (ω.val (g * h) h⁻¹).1)
      = ((ω.val h⁻¹ h).1)⁻¹ * ((ω.val g h).1 * (ω.val (g * h) h⁻¹).1) := by ac_rfl
    _ = ((ω.val h⁻¹ h).1)⁻¹ * (ω.val h⁻¹ h).1 := by rw [hc]
    _ = 1 := inv_mul_cancel₀ hne_hh

private def mkUnitaryAlg {G K : Type*} [Group G] [Field K]
    (I : InvolutiveField K) (ω : UnitaryCocycle2 G K I) : CrossedGAlgebra G K where
  d _ := 1
  mul g h a b _ := a 0 * b 0 * (ω.val g h).1
  unit _ := 1
  eps a := a 0
  eta g _ _ := ((ω.val g g⁻¹).1)⁻¹
  rho h g a _ := a 0 * ((ω.val h g).1 * ((ω.val g (g⁻¹ * h * g)).1)⁻¹)
  mul_add_left g h a₁ a₂ b := by
    funext i; simp only [addVec]; rw [add_mul, add_mul]
  mul_smul_left g h c a b := by
    funext i; simp only [smulVec]; ac_rfl
  mul_add_right g h a b₁ b₂ := by
    funext i; simp only [addVec]; rw [mul_add, add_mul]
  mul_smul_right g h c a b := by
    funext i; simp only [smulVec]; ac_rfl
  mul_assoc g h k a b c := by
    funext i
    rw [castSector_dim1]
    have hc := ω.cocycle g h k
    calc a 0 * b 0 * (ω.val g h).1 * c 0 * (ω.val (g * h) k).1
        = a 0 * b 0 * c 0 * ((ω.val g h).1 * (ω.val (g * h) k).1) := by ac_rfl
      _ = a 0 * b 0 * c 0 * ((ω.val g (h * k)).1 * (ω.val h k).1) := by rw [hc]
      _ = a 0 * (b 0 * c 0 * (ω.val h k).1) * (ω.val g (h * k)).1 := by ac_rfl
  one_mul g a := by
    funext i; rw [castSector_dim1, ω.val_one_left, one_mul, mul_one, fin1_eq_zero i]
  mul_one g a := by
    funext i; rw [castSector_dim1, ω.val_one_right, mul_one, mul_one, fin1_eq_zero i]
  eps_add _ _ := rfl
  eps_smul _ _ := rfl
  frobenius_symm g a b := by
    rw [castSector_dim1, castSector_dim1, ucocycle_inv_symm ω g]; ac_rfl
  snake_left g a i := by
    rw [finSum_one, castSector_dim1, stdBasis, if_pos rfl, mul_one, fin1_eq_zero i]
    calc ((ω.val g g⁻¹).1)⁻¹ * (a 0 * (ω.val g g⁻¹).1)
        = (((ω.val g g⁻¹).1)⁻¹ * (ω.val g g⁻¹).1) * a 0 := by ac_rfl
      _ = 1 * a 0 := by rw [inv_mul_cancel₀ (u1_ne_zero (ω.val g g⁻¹))]
      _ = a 0 := one_mul _
  snake_right g b k := by
    rw [finSum_one, castSector_dim1, stdBasis, if_pos rfl, one_mul, fin1_eq_zero k]
    calc ((ω.val g g⁻¹).1)⁻¹ * (b 0 * (ω.val g g⁻¹).1)
        = (((ω.val g g⁻¹).1)⁻¹ * (ω.val g g⁻¹).1) * b 0 := by ac_rfl
      _ = 1 * b 0 := by rw [inv_mul_cancel₀ (u1_ne_zero (ω.val g g⁻¹))]
      _ = b 0 := one_mul _
  rho_add h g a b := by
    funext i; simp only [addVec]; rw [add_mul]
  rho_smul h g c a := by
    funext i; simp only [smulVec]; ac_rfl
  rho_one h a := by
    funext i; rw [castSector_dim1, fin1_eq_zero i, ω.val_one_right, ω.val_one_left, inv_one, mul_one, mul_one]
  rho_mul h g₁ g₂ a := by
    funext i; rw [castSector_dim1]
    have hmul : ((ω.val h g₁).1 * ((ω.val g₁ (g₁⁻¹ * h * g₁)).1)⁻¹) *
          ((ω.val (g₁⁻¹ * h * g₁) g₂).1 * ((ω.val g₂ (g₂⁻¹ * (g₁⁻¹ * h * g₁) * g₂)).1)⁻¹) =
        (ω.val h (g₁ * g₂)).1 * ((ω.val (g₁ * g₂) ((g₁ * g₂)⁻¹ * h * (g₁ * g₂))).1)⁻¹ := by
      let h' := g₁⁻¹ * h * g₁
      let h'' := (g₁ * g₂)⁻¹ * h * (g₁ * g₂)
      have hh'' : g₂⁻¹ * h' * g₂ = h'' := by
        simp only [h', h'', mul_inv_rev, _root_.mul_assoc]
      have hhg1 : h * g₁ = g₁ * h' := by
        simp only [h', ← _root_.mul_assoc, mul_inv_cancel, _root_.one_mul]
      have hh'g2 : h' * g₂ = g₂ * h'' := by
        rw [← hh'']; simp only [← _root_.mul_assoc, mul_inv_cancel, _root_.one_mul]
      have hc1 := ω.cocycle h g₁ g₂
      have hc2 := ω.cocycle g₁ h' g₂
      have hc3 := ω.cocycle g₁ g₂ h''
      rw [hhg1] at hc1
      rw [hh'g2] at hc2
      have hne1 := u1_ne_zero (ω.val g₁ h')
      have hne2 := u1_ne_zero (ω.val g₂ h'')
      have hne3 := u1_ne_zero (ω.val (g₁ * g₂) h'')
      have hne4 := u1_ne_zero (ω.val (g₁ * h') g₂)
      have hne5 := u1_ne_zero (ω.val g₁ (g₂ * h''))
      have hne6 := u1_ne_zero (ω.val g₁ g₂)
      have hmain : (ω.val h g₁).1 * (ω.val h' g₂).1 * (ω.val (g₁ * g₂) h'').1 =
          (ω.val h (g₁ * g₂)).1 * (ω.val g₁ h').1 * (ω.val g₂ h'').1 := by
        apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hne4 hne5) hne6)
        calc ((ω.val h g₁).1 * (ω.val h' g₂).1 * (ω.val (g₁ * g₂) h'').1) *
              (((ω.val (g₁ * h') g₂).1 * (ω.val g₁ (g₂ * h'')).1) * (ω.val g₁ g₂).1)
            = ((ω.val h g₁).1 * (ω.val (g₁ * h') g₂).1) *
              ((ω.val g₁ (g₂ * h'')).1 * (ω.val h' g₂).1) *
              ((ω.val g₁ g₂).1 * (ω.val (g₁ * g₂) h'').1) := by ac_rfl
          _ = ((ω.val h (g₁ * g₂)).1 * (ω.val g₁ g₂).1) *
              ((ω.val g₁ h').1 * (ω.val (g₁ * h') g₂).1) *
              ((ω.val g₁ (g₂ * h'')).1 * (ω.val g₂ h'').1) := by rw [hc1, ← hc2, hc3]
          _ = ((ω.val h (g₁ * g₂)).1 * (ω.val g₁ h').1 * (ω.val g₂ h'').1) *
              (((ω.val (g₁ * h') g₂).1 * (ω.val g₁ (g₂ * h'')).1) * (ω.val g₁ g₂).1) := by ac_rfl
      rw [hh'']
      apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hne1 hne2) hne3)
      calc ((ω.val h g₁).1 * ((ω.val g₁ h').1)⁻¹ * ((ω.val h' g₂).1 * ((ω.val g₂ h'').1)⁻¹)) *
            (((ω.val g₁ h').1 * (ω.val g₂ h'').1) * (ω.val (g₁ * g₂) h'').1)
          = (((ω.val g₁ h').1)⁻¹ * (ω.val g₁ h').1) *
            (((ω.val g₂ h'').1)⁻¹ * (ω.val g₂ h'').1) *
            ((ω.val h g₁).1 * (ω.val h' g₂).1 * (ω.val (g₁ * g₂) h'').1) := by ac_rfl
        _ = 1 * 1 * ((ω.val h (g₁ * g₂)).1 * (ω.val g₁ h').1 * (ω.val g₂ h'').1) := by
            rw [inv_mul_cancel₀ hne1, inv_mul_cancel₀ hne2, hmain]
        _ = (((ω.val (g₁ * g₂) h'').1)⁻¹ * (ω.val (g₁ * g₂) h'').1) *
            ((ω.val h (g₁ * g₂)).1 * (ω.val g₁ h').1 * (ω.val g₂ h'').1) := by
            rw [inv_mul_cancel₀ hne3, one_mul]
        _ = ((ω.val h (g₁ * g₂)).1 * ((ω.val (g₁ * g₂) h'').1)⁻¹) *
            (((ω.val g₁ h').1 * (ω.val g₂ h'').1) * (ω.val (g₁ * g₂) h'').1) := by ac_rfl
    calc a 0 * ((ω.val h g₁).1 * ((ω.val g₁ (g₁⁻¹ * h * g₁)).1)⁻¹) *
          ((ω.val (g₁⁻¹ * h * g₁) g₂).1 * ((ω.val g₂ (g₂⁻¹ * (g₁⁻¹ * h * g₁) * g₂)).1)⁻¹)
        = a 0 * (((ω.val h g₁).1 * ((ω.val g₁ (g₁⁻¹ * h * g₁)).1)⁻¹) *
          ((ω.val (g₁⁻¹ * h * g₁) g₂).1 * ((ω.val g₂ (g₂⁻¹ * (g₁⁻¹ * h * g₁) * g₂)).1)⁻¹)) := by ac_rfl
      _ = a 0 * ((ω.val h (g₁ * g₂)).1 * ((ω.val (g₁ * g₂) ((g₁ * g₂)⁻¹ * h * (g₁ * g₂))).1)⁻¹) := by
          rw [hmul]
  rho_preserves_mul h₁ h₂ g a b := by
    funext i; rw [castSector_dim1]
    let h₁' := g⁻¹ * h₁ * g
    let h₂' := g⁻¹ * h₂ * g
    let h₁₂' := g⁻¹ * (h₁ * h₂) * g
    have hh12' : h₁' * h₂' = h₁₂' := by
      simp only [h₁', h₂', h₁₂', _root_.mul_assoc, mul_inv_cancel_left]
    have hh1g : h₁ * g = g * h₁' := by
      simp only [h₁', ← _root_.mul_assoc, mul_inv_cancel, _root_.one_mul]
    have hh2g : h₂ * g = g * h₂' := by
      simp only [h₂', ← _root_.mul_assoc, mul_inv_cancel, _root_.one_mul]
    have hc1 := ω.cocycle h₁ h₂ g
    have hc2 := ω.cocycle h₁ g h₂'
    have hc3 := ω.cocycle g h₁' h₂'
    rw [hh2g] at hc1
    rw [hh1g] at hc2
    rw [hh12'] at hc3
    have hne1 := u1_ne_zero (ω.val g h₁')
    have hne2 := u1_ne_zero (ω.val g h₂')
    have hne3 := u1_ne_zero (ω.val g h₁₂')
    have hne4 := u1_ne_zero (ω.val h₁ (g * h₂'))
    have hne5 := u1_ne_zero (ω.val (g * h₁') h₂')
    have hmain : (ω.val h₁ g).1 * (ω.val h₂ g).1 * (ω.val h₁' h₂').1 * (ω.val g h₁₂').1 =
        (ω.val h₁ h₂).1 * (ω.val (h₁ * h₂) g).1 * (ω.val g h₁').1 * (ω.val g h₂').1 := by
      apply mul_right_cancel₀ (mul_ne_zero hne4 hne5)
      calc ((ω.val h₁ g).1 * (ω.val h₂ g).1 * (ω.val h₁' h₂').1 * (ω.val g h₁₂').1) *
            ((ω.val h₁ (g * h₂')).1 * (ω.val (g * h₁') h₂').1)
          = ((ω.val h₁ g).1 * (ω.val (g * h₁') h₂').1) *
            ((ω.val g h₁₂').1 * (ω.val h₁' h₂').1) *
            ((ω.val h₁ (g * h₂')).1 * (ω.val h₂ g).1) := by ac_rfl
        _ = ((ω.val h₁ (g * h₂')).1 * (ω.val g h₂').1) *
            ((ω.val g h₁').1 * (ω.val (g * h₁') h₂').1) *
            ((ω.val h₁ h₂).1 * (ω.val (h₁ * h₂) g).1) := by rw [hc2, ← hc3, ← hc1]
        _ = ((ω.val h₁ h₂).1 * (ω.val (h₁ * h₂) g).1 * (ω.val g h₁').1 * (ω.val g h₂').1) *
            ((ω.val h₁ (g * h₂')).1 * (ω.val (g * h₁') h₂').1) := by ac_rfl
    have hscal : ((ω.val h₁ g).1 * ((ω.val g h₁').1)⁻¹) *
          ((ω.val h₂ g).1 * ((ω.val g h₂').1)⁻¹) * (ω.val h₁' h₂').1 =
        (ω.val h₁ h₂).1 * ((ω.val (h₁ * h₂) g).1 * ((ω.val g h₁₂').1)⁻¹) := by
      apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hne1 hne2) hne3)
      calc (((ω.val h₁ g).1 * ((ω.val g h₁').1)⁻¹) *
              ((ω.val h₂ g).1 * ((ω.val g h₂').1)⁻¹) * (ω.val h₁' h₂').1) *
            (((ω.val g h₁').1 * (ω.val g h₂').1) * (ω.val g h₁₂').1)
          = (((ω.val g h₁').1)⁻¹ * (ω.val g h₁').1) *
            (((ω.val g h₂').1)⁻¹ * (ω.val g h₂').1) *
            ((ω.val h₁ g).1 * (ω.val h₂ g).1 * (ω.val h₁' h₂').1 * (ω.val g h₁₂').1) := by ac_rfl
        _ = 1 * 1 * ((ω.val h₁ h₂).1 * (ω.val (h₁ * h₂) g).1 * (ω.val g h₁').1 * (ω.val g h₂').1) := by
            rw [inv_mul_cancel₀ hne1, inv_mul_cancel₀ hne2, hmain]
        _ = (((ω.val g h₁₂').1)⁻¹ * (ω.val g h₁₂').1) *
            ((ω.val h₁ h₂).1 * (ω.val (h₁ * h₂) g).1 * (ω.val g h₁').1 * (ω.val g h₂').1) := by
            rw [inv_mul_cancel₀ hne3, one_mul]
        _ = ((ω.val h₁ h₂).1 * ((ω.val (h₁ * h₂) g).1 * ((ω.val g h₁₂').1)⁻¹)) *
            (((ω.val g h₁').1 * (ω.val g h₂').1) * (ω.val g h₁₂').1) := by ac_rfl
    calc a 0 * ((ω.val h₁ g).1 * ((ω.val g h₁').1)⁻¹) *
          (b 0 * ((ω.val h₂ g).1 * ((ω.val g h₂').1)⁻¹)) * (ω.val h₁' h₂').1
        = a 0 * b 0 * (((ω.val h₁ g).1 * ((ω.val g h₁').1)⁻¹) *
          ((ω.val h₂ g).1 * ((ω.val g h₂').1)⁻¹) * (ω.val h₁' h₂').1) := by ac_rfl
      _ = a 0 * b 0 * ((ω.val h₁ h₂).1 * ((ω.val (h₁ * h₂) g).1 * ((ω.val g h₁₂').1)⁻¹)) := by
          rw [hscal]
      _ = a 0 * b 0 * (ω.val h₁ h₂).1 * ((ω.val (h₁ * h₂) g).1 * ((ω.val g h₁₂').1)⁻¹) := by ac_rfl
  rho_preserves_unit g := by
    funext i; rw [castSector_dim1, ω.val_one_left]
    have h1 : g⁻¹ * (1 : G) * g = 1 := by simp
    rw [h1, ω.val_one_right, inv_one, mul_one, one_mul]
  rho_preserves_eps g a := by
    rw [castSector_dim1, ω.val_one_left]
    have h1 : g⁻¹ * (1 : G) * g = 1 := by simp
    rw [h1, ω.val_one_right, inv_one, mul_one, mul_one]
  graded_comm g h a b := by
    funext i; rw [castSector_dim1]
    have hne := u1_ne_zero (ω.val h (h⁻¹ * g * h))
    calc a 0 * b 0 * (ω.val g h).1
        = a 0 * b 0 * (ω.val g h).1 * (((ω.val h (h⁻¹ * g * h)).1)⁻¹ * (ω.val h (h⁻¹ * g * h)).1) := by
          rw [inv_mul_cancel₀ hne, mul_one]
      _ = b 0 * (a 0 * ((ω.val g h).1 * ((ω.val h (h⁻¹ * g * h)).1)⁻¹)) * (ω.val h (h⁻¹ * g * h)).1 := by
          ac_rfl
  rho_self g a := by
    funext i; rw [castSector_dim1, fin1_eq_zero i]
    have hg : g⁻¹ * g * g = g := by simp
    rw [hg, mul_inv_cancel₀ (u1_ne_zero (ω.val g g)), mul_one]
  torus g h x := by
    simp only [finSum_one, castSector_dim1, stdBasis, ↓reduceIte, mul_one, one_mul]
    have hinv_g : ((ω.val g g⁻¹).1)⁻¹ * (ω.val g g⁻¹).1 = 1 :=
      inv_mul_cancel₀ (u1_ne_zero (ω.val g g⁻¹))
    have hinv_h : ((ω.val h h⁻¹).1)⁻¹ * (ω.val h h⁻¹).1 = 1 :=
      inv_mul_cancel₀ (u1_ne_zero (ω.val h h⁻¹))
    let z := g * h * g⁻¹ * h⁻¹
    have hzh : z * h = g * h * g⁻¹ := by
      simp only [z, _root_.mul_assoc, inv_mul_cancel, _root_.mul_one]
    have hzh_conj : g⁻¹ * (z * h) * g = h := by
      rw [hzh]; simp only [_root_.mul_assoc, inv_mul_cancel_left, inv_mul_cancel, _root_.mul_one]
    have hhinv_conj : (h⁻¹)⁻¹ * g * h⁻¹ = h * g * h⁻¹ := by rw [inv_inv]
    have hscal : (ω.val g h⁻¹).1 * ((ω.val h⁻¹ (h * g * h⁻¹)).1)⁻¹ * (ω.val z (h * g * h⁻¹)).1 =
        (ω.val z h).1 * ((ω.val (g * h * g⁻¹) g).1 * ((ω.val g h).1)⁻¹) := by
      have hc1 := ω.cocycle z h (g * h⁻¹)
      have hc2 := ω.cocycle (g * h * g⁻¹) g h⁻¹
      have hc3 := ω.cocycle g h h⁻¹
      have hc4 := ω.cocycle h⁻¹ h (g * h⁻¹)
      have h1a : h * (g * h⁻¹) = h * g * h⁻¹ := by rw [_root_.mul_assoc]
      have h2a : g * h * g⁻¹ * g = g * h := by
        simp only [_root_.mul_assoc, inv_mul_cancel, _root_.mul_one]
      rw [hzh, h1a] at hc1
      rw [h2a] at hc2
      rw [mul_inv_cancel, ω.val_one_right, one_mul, ucocycle_inv_symm ω h] at hc3
      rw [inv_mul_cancel, ω.val_one_left, mul_one, h1a] at hc4
      have hne_a := u1_ne_zero (ω.val h⁻¹ (h * g * h⁻¹))
      have hne_b := u1_ne_zero (ω.val g h)
      have hne_c := u1_ne_zero (ω.val h (g * h⁻¹))
      have hmain : (ω.val g h⁻¹).1 * (ω.val z (h * g * h⁻¹)).1 * (ω.val g h).1 =
          (ω.val z h).1 * (ω.val (g * h * g⁻¹) g).1 * (ω.val h⁻¹ (h * g * h⁻¹)).1 := by
        apply mul_right_cancel₀ hne_c
        calc ((ω.val g h⁻¹).1 * (ω.val z (h * g * h⁻¹)).1 * (ω.val g h).1) * (ω.val h (g * h⁻¹)).1
            = (ω.val g h⁻¹).1 * ((ω.val z (h * g * h⁻¹)).1 * (ω.val h (g * h⁻¹)).1) * (ω.val g h).1 := by ac_rfl
          _ = (ω.val g h⁻¹).1 * ((ω.val z h).1 * (ω.val (g * h * g⁻¹) (g * h⁻¹)).1) * (ω.val g h).1 := by
              rw [← hc1]
          _ = (ω.val z h).1 * ((ω.val (g * h * g⁻¹) (g * h⁻¹)).1 * (ω.val g h⁻¹).1) * (ω.val g h).1 := by ac_rfl
          _ = (ω.val z h).1 * ((ω.val (g * h * g⁻¹) g).1 * (ω.val (g * h) h⁻¹).1) * (ω.val g h).1 := by
              rw [← hc2]
          _ = (ω.val z h).1 * (ω.val (g * h * g⁻¹) g).1 * ((ω.val g h).1 * (ω.val (g * h) h⁻¹).1) := by ac_rfl
          _ = (ω.val z h).1 * (ω.val (g * h * g⁻¹) g).1 * (ω.val h⁻¹ h).1 := by rw [hc3]
          _ = (ω.val z h).1 * (ω.val (g * h * g⁻¹) g).1 *
              ((ω.val h⁻¹ (h * g * h⁻¹)).1 * (ω.val h (g * h⁻¹)).1) := by rw [hc4]
          _ = ((ω.val z h).1 * (ω.val (g * h * g⁻¹) g).1 * (ω.val h⁻¹ (h * g * h⁻¹)).1) *
              (ω.val h (g * h⁻¹)).1 := by ac_rfl
      apply mul_right_cancel₀ (mul_ne_zero hne_a hne_b)
      calc ((ω.val g h⁻¹).1 * ((ω.val h⁻¹ (h * g * h⁻¹)).1)⁻¹ * (ω.val z (h * g * h⁻¹)).1) *
            ((ω.val h⁻¹ (h * g * h⁻¹)).1 * (ω.val g h).1)
          = (((ω.val h⁻¹ (h * g * h⁻¹)).1)⁻¹ * (ω.val h⁻¹ (h * g * h⁻¹)).1) *
            ((ω.val g h⁻¹).1 * (ω.val z (h * g * h⁻¹)).1 * (ω.val g h).1) := by ac_rfl
        _ = 1 * ((ω.val z h).1 * (ω.val (g * h * g⁻¹) g).1 * (ω.val h⁻¹ (h * g * h⁻¹)).1) := by
            rw [inv_mul_cancel₀ hne_a, hmain]
        _ = (((ω.val g h).1)⁻¹ * (ω.val g h).1) *
            ((ω.val z h).1 * (ω.val (g * h * g⁻¹) g).1 * (ω.val h⁻¹ (h * g * h⁻¹)).1) := by
            rw [inv_mul_cancel₀ hne_b]
        _ = ((ω.val z h).1 * ((ω.val (g * h * g⁻¹) g).1 * ((ω.val g h).1)⁻¹)) *
            ((ω.val h⁻¹ (h * g * h⁻¹)).1 * (ω.val g h).1) := by ac_rfl
    have hL : ((ω.val g g⁻¹).1)⁻¹ *
          (x 0 * ((ω.val g h⁻¹).1 * ((ω.val h⁻¹ ((h⁻¹)⁻¹ * g * h⁻¹)).1)⁻¹) *
            (ω.val z ((h⁻¹)⁻¹ * g * h⁻¹)).1 * (ω.val g g⁻¹).1) =
        x 0 * ((ω.val g h⁻¹).1 * ((ω.val h⁻¹ (h * g * h⁻¹)).1)⁻¹ * (ω.val z (h * g * h⁻¹)).1) := by
      rw [hhinv_conj]
      calc ((ω.val g g⁻¹).1)⁻¹ *
            (x 0 * ((ω.val g h⁻¹).1 * ((ω.val h⁻¹ (h * g * h⁻¹)).1)⁻¹) *
              (ω.val z (h * g * h⁻¹)).1 * (ω.val g g⁻¹).1)
          = (((ω.val g g⁻¹).1)⁻¹ * (ω.val g g⁻¹).1) *
            (x 0 * ((ω.val g h⁻¹).1 * ((ω.val h⁻¹ (h * g * h⁻¹)).1)⁻¹ * (ω.val z (h * g * h⁻¹)).1)) := by ac_rfl
        _ = x 0 * ((ω.val g h⁻¹).1 * ((ω.val h⁻¹ (h * g * h⁻¹)).1)⁻¹ * (ω.val z (h * g * h⁻¹)).1) := by
            rw [hinv_g, one_mul]
    have hR : ((ω.val h h⁻¹).1)⁻¹ *
          (x 0 * (ω.val z h).1 *
            ((ω.val (z * h) g).1 * ((ω.val g (g⁻¹ * (z * h) * g)).1)⁻¹) * (ω.val h h⁻¹).1) =
        x 0 * ((ω.val z h).1 * ((ω.val (g * h * g⁻¹) g).1 * ((ω.val g h).1)⁻¹)) := by
      rw [hzh_conj, hzh]
      calc ((ω.val h h⁻¹).1)⁻¹ *
            (x 0 * (ω.val z h).1 *
              ((ω.val (g * h * g⁻¹) g).1 * ((ω.val g h).1)⁻¹) * (ω.val h h⁻¹).1)
          = (((ω.val h h⁻¹).1)⁻¹ * (ω.val h h⁻¹).1) *
            (x 0 * ((ω.val z h).1 * ((ω.val (g * h * g⁻¹) g).1 * ((ω.val g h).1)⁻¹))) := by ac_rfl
        _ = x 0 * ((ω.val z h).1 * ((ω.val (g * h * g⁻¹) g).1 * ((ω.val g h).1)⁻¹)) := by
            rw [hinv_h, one_mul]
    exact hL.trans (by rw [hscal]; exact hR.symm)

private def mkUnitaryOneDimAlg {G K : Type*} [Group G] [Field K]
    (I : InvolutiveField K) (ω : UnitaryCocycle2 G K I) :
    UnitaryOneDimCrossedGAlgebra G K I where
  alg := mkUnitaryAlg I ω
  dim_one _ := rfl
  eps_unit := rfl
  unit_norm := by
    show finSum (fun _ : Fin 1 => I.conj (1 : K) * 1) = 1
    rw [finSum_one, I.conj_one, mul_one]
  unitary g h i j k := by
    have hi : i = (0 : Fin 1) := fin1_eq_zero i
    have hj : j = (0 : Fin 1) := fin1_eq_zero j
    have hk : k = (0 : Fin 1) := fin1_eq_zero k
    subst hi; subst hj; subst hk
    show ((1 : K) * 1 * (ω.val g h).1) =
      I.conj (finSum (fun p : Fin 1 =>
        ((ω.val h⁻¹ h⁻¹⁻¹).1)⁻¹ *
          (castSector (d := fun _ : G => 1) (mul_inv_cancel_right g h)
            (fun _ => (stdBasis (0 : Fin 1) (0 : Fin 1) : K) * stdBasis p (0 : Fin 1) * (ω.val (g * h) h⁻¹).1)
            (0 : Fin 1))))
    rw [finSum_one, castSector_dim1, inv_inv]
    simp only [stdBasis, ↓reduceIte, one_mul]
    rw [ucocycle_coprod_id ω g h, ← u1_conj_eq_inv (ω.val g h), I.conj_conj]

private lemma unitaryOneDimEquiv_refl {G K : Type*} [Group G] [Field K]
    {I : InvolutiveField K} (A : UnitaryOneDimCrossedGAlgebra G K I) :
    UnitaryOneDimEquiv A A :=
  ⟨{ toFun := fun _ v => v
     invFun := fun _ v => v
     left_inv := fun _ _ => rfl
     right_inv := fun _ _ => rfl
     map_add := fun _ _ _ => rfl
     map_smul := fun _ _ _ => rfl
     map_mul := fun _ _ _ _ => rfl
     map_unit := rfl
     map_eps := fun _ => rfl
     map_rho := fun _ _ _ => rfl },
   fun _ _ _ => rfl⟩

private lemma unitaryOneDimEquiv_symm {G K : Type*} [Group G] [Field K]
    {I : InvolutiveField K} {A B : UnitaryOneDimCrossedGAlgebra G K I}
    (h : UnitaryOneDimEquiv A B) : UnitaryOneDimEquiv B A := by
  obtain ⟨Φ, hU⟩ := h
  refine ⟨{
    toFun := Φ.invFun
    invFun := Φ.toFun
    left_inv := Φ.right_inv
    right_inv := Φ.left_inv
    map_add := fun g u v => by
      have h0 : Φ.toFun g (Φ.invFun g (addVec u v)) =
          Φ.toFun g (addVec (Φ.invFun g u) (Φ.invFun g v)) := by
        rw [Φ.right_inv, Φ.map_add, Φ.right_inv, Φ.right_inv]
      have h1 := congrArg (Φ.invFun g) h0
      rw [Φ.left_inv, Φ.left_inv] at h1
      exact h1
    map_smul := fun g c v => by
      have h0 : Φ.toFun g (Φ.invFun g (smulVec c v)) =
          Φ.toFun g (smulVec c (Φ.invFun g v)) := by
        rw [Φ.right_inv, Φ.map_smul, Φ.right_inv]
      have h1 := congrArg (Φ.invFun g) h0
      rw [Φ.left_inv, Φ.left_inv] at h1
      exact h1
    map_mul := fun g h a b => by
      have h0 : Φ.toFun (g * h) (Φ.invFun (g * h) (B.alg.mul g h a b)) =
          Φ.toFun (g * h) (A.alg.mul g h (Φ.invFun g a) (Φ.invFun h b)) := by
        rw [Φ.right_inv, Φ.map_mul, Φ.right_inv, Φ.right_inv]
      have h1 := congrArg (Φ.invFun (g * h)) h0
      rw [Φ.left_inv, Φ.left_inv] at h1
      exact h1
    map_unit := by
      have h0 : Φ.toFun 1 (Φ.invFun 1 B.alg.unit) = Φ.toFun 1 A.alg.unit := by
        rw [Φ.right_inv, Φ.map_unit]
      have h1 := congrArg (Φ.invFun 1) h0
      rw [Φ.left_inv, Φ.left_inv] at h1
      exact h1
    map_eps := fun a => by
      have h1 := Φ.map_eps (Φ.invFun 1 a)
      rw [Φ.right_inv] at h1
      exact h1.symm
    map_rho := fun h g a => by
      have h0 : Φ.toFun (g⁻¹ * h * g) (Φ.invFun (g⁻¹ * h * g) (B.alg.rho h g a)) =
          Φ.toFun (g⁻¹ * h * g) (A.alg.rho h g (Φ.invFun h a)) := by
        rw [Φ.right_inv, Φ.map_rho, Φ.right_inv]
      have h1 := congrArg (Φ.invFun (g⁻¹ * h * g)) h0
      rw [Φ.left_inv, Φ.left_inv] at h1
      exact h1
  }, fun g u v => ?_⟩
  have h1 := hU g (Φ.invFun g u) (Φ.invFun g v)
  rw [Φ.right_inv, Φ.right_inv] at h1
  exact h1.symm

private lemma unitaryOneDimEquiv_trans {G K : Type*} [Group G] [Field K]
    {I : InvolutiveField K} {A B C : UnitaryOneDimCrossedGAlgebra G K I}
    (h1 : UnitaryOneDimEquiv A B) (h2 : UnitaryOneDimEquiv B C) :
    UnitaryOneDimEquiv A C := by
  obtain ⟨Φ, hU1⟩ := h1
  obtain ⟨Ψ, hU2⟩ := h2
  refine ⟨{
    toFun := fun g v => Ψ.toFun g (Φ.toFun g v)
    invFun := fun g v => Φ.invFun g (Ψ.invFun g v)
    left_inv := fun g v => by rw [Ψ.left_inv, Φ.left_inv]
    right_inv := fun g v => by rw [Φ.right_inv, Ψ.right_inv]
    map_add := fun g u v => by rw [Φ.map_add, Ψ.map_add]
    map_smul := fun g c v => by rw [Φ.map_smul, Ψ.map_smul]
    map_mul := fun g h a b => by rw [Φ.map_mul, Ψ.map_mul]
    map_unit := by rw [Φ.map_unit, Ψ.map_unit]
    map_eps := fun a => by rw [Ψ.map_eps, Φ.map_eps]
    map_rho := fun h g a => by rw [Φ.map_rho, Ψ.map_rho]
  }, fun g u v => by rw [hU2 g (Φ.toFun g u) (Φ.toFun g v), hU1 g u v]⟩

private def mkUnitaryMap {G K : Type*} [Group G] [Field K] (I : InvolutiveField K) :
    UnitaryGroupH2 G K I → Quot (UnitaryOneDimEquiv (G := G) (K := K) (I := I)) :=
  Quot.lift (fun ω => Quot.mk _ (mkUnitaryOneDimAlg I ω)) (fun ω₁ ω₂ h => by
    obtain ⟨b, hb1, hrel⟩ := h
    apply Quot.sound
    refine ⟨{
      toFun := fun g a _ => (b g).1 * a (0 : Fin 1)
      invFun := fun g a _ => ((b g).1)⁻¹ * a (0 : Fin 1)
      left_inv := fun g a => by
        funext i
        have hi : i = (0 : Fin 1) := fin1_eq_zero i
        rw [hi, ← mul_assoc, inv_mul_cancel₀ (u1_ne_zero (b g)), one_mul]
      right_inv := fun g a => by
        funext i
        have hi : i = (0 : Fin 1) := fin1_eq_zero i
        rw [hi, ← mul_assoc, mul_inv_cancel₀ (u1_ne_zero (b g)), one_mul]
      map_add := fun g u v => by
        funext i; simp only [addVec]; rw [mul_add]
      map_smul := fun g c v => by
        funext i; simp only [smulVec]; ac_rfl
      map_mul := fun g h a₁ a₂ => by
        funext i; simp only [mkUnitaryOneDimAlg, mkUnitaryAlg]
        calc (b (g * h)).1 * (a₁ (0 : Fin 1) * a₂ (0 : Fin 1) * (ω₁.val g h).1)
            = a₁ (0 : Fin 1) * a₂ (0 : Fin 1) * ((ω₁.val g h).1 * (b (g * h)).1) := by ac_rfl
          _ = a₁ (0 : Fin 1) * a₂ (0 : Fin 1) * ((b g).1 * (b h).1 * (ω₂.val g h).1) := by rw [hrel g h]
          _ = (b g).1 * a₁ (0 : Fin 1) * ((b h).1 * a₂ (0 : Fin 1)) * (ω₂.val g h).1 := by ac_rfl
      map_unit := by
        funext i; simp only [mkUnitaryOneDimAlg, mkUnitaryAlg]; rw [hb1, mul_one]
      map_eps := fun a => by
        show (b 1).1 * a (0 : Fin 1) = a (0 : Fin 1)
        rw [hb1, one_mul]
      map_rho := fun h g a => by
        funext i; simp only [mkUnitaryOneDimAlg, mkUnitaryAlg]
        let h' := g⁻¹ * h * g
        have hhg : h * g = g * h' := by
          simp only [h', ← _root_.mul_assoc, mul_inv_cancel, _root_.one_mul]
        have hr1 := hrel h g
        have hr2 := hrel g h'
        rw [hhg] at hr1
        have hne_c1 := u1_ne_zero (ω₁.val g h')
        have hne_c2 := u1_ne_zero (ω₂.val g h')
        have hne_bg := u1_ne_zero (b g)
        have hne_bgh := u1_ne_zero (b (g * h'))
        have hscal : (b h').1 * ((ω₁.val h g).1 * ((ω₁.val g h').1)⁻¹) =
            (b h).1 * ((ω₂.val h g).1 * ((ω₂.val g h').1)⁻¹) := by
          apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hne_c1 hne_c2) (mul_ne_zero hne_bg hne_bgh))
          calc ((b h').1 * ((ω₁.val h g).1 * ((ω₁.val g h').1)⁻¹)) *
                (((ω₁.val g h').1 * (ω₂.val g h').1) * ((b g).1 * (b (g * h')).1))
              = (((ω₁.val g h').1)⁻¹ * (ω₁.val g h').1) *
                ((ω₁.val h g).1 * (b (g * h')).1) *
                ((b g).1 * (b h').1 * (ω₂.val g h').1) := by ac_rfl
            _ = 1 * ((b h).1 * (b g).1 * (ω₂.val h g).1) *
                ((ω₁.val g h').1 * (b (g * h')).1) := by
                rw [inv_mul_cancel₀ hne_c1, hr1, ← hr2]
            _ = (((ω₂.val g h').1)⁻¹ * (ω₂.val g h').1) *
                (((b h).1 * (b g).1 * (ω₂.val h g).1) * ((ω₁.val g h').1 * (b (g * h')).1)) := by
                rw [inv_mul_cancel₀ hne_c2]; ac_rfl
            _ = ((b h).1 * ((ω₂.val h g).1 * ((ω₂.val g h').1)⁻¹)) *
                (((ω₁.val g h').1 * (ω₂.val g h').1) * ((b g).1 * (b (g * h')).1)) := by ac_rfl
        calc (b h').1 * (a (0 : Fin 1) * ((ω₁.val h g).1 * ((ω₁.val g h').1)⁻¹))
            = a (0 : Fin 1) * ((b h').1 * ((ω₁.val h g).1 * ((ω₁.val g h').1)⁻¹)) := by ac_rfl
          _ = a (0 : Fin 1) * ((b h).1 * ((ω₂.val h g).1 * ((ω₂.val g h').1)⁻¹)) := by rw [hscal]
          _ = (b h).1 * a (0 : Fin 1) * ((ω₂.val h g).1 * ((ω₂.val g h').1)⁻¹) := by ac_rfl
    }, fun g u v => by
      show finSum (fun _ : Fin 1 => I.conj ((b g).1 * u (0 : Fin 1)) * ((b g).1 * v (0 : Fin 1))) =
        finSum (fun i : Fin 1 => I.conj (u i) * v i)
      rw [finSum_one, finSum_one, I.conj_mul]
      calc I.conj (b g).1 * I.conj (u (0 : Fin 1)) * ((b g).1 * v (0 : Fin 1))
          = ((b g).1 * I.conj (b g).1) * (I.conj (u (0 : Fin 1)) * v (0 : Fin 1)) := by ac_rfl
        _ = 1 * (I.conj (u (0 : Fin 1)) * v (0 : Fin 1)) := by rw [(b g).2]
        _ = I.conj (u (0 : Fin 1)) * v (0 : Fin 1) := one_mul _⟩)

private lemma mkUnitaryMap_injective {G K : Type*} [Group G] [Field K]
    (I : InvolutiveField K) : Function.Injective (mkUnitaryMap (G := G) (K := K) I) := by
  intro q₁ q₂ hq
  induction q₁ using Quot.ind with
  | _ ω₁ =>
    induction q₂ using Quot.ind with
    | _ ω₂ =>
      have heqv_elim : ∀ A B : UnitaryOneDimCrossedGAlgebra G K I, Relation.EqvGen UnitaryOneDimEquiv A B → UnitaryOneDimEquiv A B := by
        intro A B h
        induction h with
        | rel _ _ h => exact h
        | refl x => exact unitaryOneDimEquiv_refl x
        | symm _ _ _ ih => exact unitaryOneDimEquiv_symm ih
        | trans _ _ _ _ _ ih1 ih2 => exact unitaryOneDimEquiv_trans ih1 ih2
      have heq : UnitaryOneDimEquiv (mkUnitaryOneDimAlg I ω₁) (mkUnitaryOneDimAlg I ω₂) :=
        heqv_elim _ _ (quot_exact hq)
      obtain ⟨Φ, hU⟩ := heq
      have hstd_eq : (stdBasis (K := K) (0 : Fin 1)) = (fun _ : Fin 1 => (1 : K)) := by
        funext i; rw [fin1_eq_zero i, stdBasis, if_pos rfl]
      let b : G → U1 I := fun g =>
        ⟨Φ.toFun g (stdBasis (0 : Fin 1)) (0 : Fin 1), by
          have h1 := hU g (stdBasis (0 : Fin 1)) (stdBasis (0 : Fin 1))
          change finSum (fun i : Fin 1 =>
              I.conj (Φ.toFun g (stdBasis (0 : Fin 1)) i) * Φ.toFun g (stdBasis (0 : Fin 1)) i) =
            finSum (fun i : Fin 1 =>
              I.conj (stdBasis (0 : Fin 1) i) * stdBasis (0 : Fin 1) i) at h1
          rw [finSum_one, finSum_one, stdBasis, if_pos rfl, I.conj_one, mul_one] at h1
          rw [mul_comm]; exact h1⟩
      have hb1 : (b 1).1 = 1 := by
        have hstd_unit : (stdBasis (K := K) (0 : Fin 1) : Fin ((mkUnitaryOneDimAlg I ω₁).alg.d 1) → K) =
            (mkUnitaryOneDimAlg I ω₁).alg.unit := hstd_eq
        exact (congrFun (congrArg (Φ.toFun 1) hstd_unit) (0 : Fin 1)).trans (congrFun Φ.map_unit (0 : Fin 1))
      have hrel : ∀ g h, (ω₁.val g h).1 * (b (g * h)).1 = (b g).1 * (b h).1 * (ω₂.val g h).1 := by
        intro g h
        have h1 := congrFun (Φ.map_mul g h (stdBasis (0 : Fin 1)) (stdBasis (0 : Fin 1))) (0 : Fin 1)
        have hsm : (mkUnitaryOneDimAlg I ω₁).alg.mul g h (stdBasis (0 : Fin 1)) (stdBasis (0 : Fin 1)) =
            smulVec (ω₁.val g h).1 (stdBasis (0 : Fin 1)) := by
          funext i
          have hi : i = (0 : Fin 1) := fin1_eq_zero i
          rw [hi]
          simp only [mkUnitaryOneDimAlg, mkUnitaryAlg, smulVec, stdBasis, ↓reduceIte, one_mul, mul_one]
        have h2 := congrFun (congrArg (Φ.toFun (g * h)) hsm) (0 : Fin 1)
        have h3 := congrFun (Φ.map_smul (g * h) (ω₁.val g h).1 (stdBasis (0 : Fin 1))) (0 : Fin 1)
        exact h3.symm.trans (h2.symm.trans h1)
      exact Quot.sound ⟨b, hb1, hrel⟩

private lemma dim1_vec_eq {K : Type*} [Field K] {d : Nat} (hd : d = 1) (v : Fin d → K) :
    v = smulVec (v (hd ▸ (0 : Fin 1))) (hd ▸ stdBasis (0 : Fin 1)) := by
  subst hd
  funext i; rw [fin1_eq_zero i]
  simp only [smulVec, stdBasis, ↓reduceIte, mul_one]

private lemma dim1_inner_eq {K : Type*} [Field K] (I : InvolutiveField K)
    {d : Nat} (hd : d = 1) (u v : Fin d → K) :
    finSum (fun i : Fin d => I.conj (u i) * v i) = I.conj (u (hd ▸ (0 : Fin 1))) * v (hd ▸ (0 : Fin 1)) := by
  subst hd
  rw [finSum_one]

private lemma dim1_finSum_eq {K : Type*} [AddCommMonoid K]
    {d : Nat} (hd : d = 1) (f : Fin d → K) :
    finSum f = f (hd ▸ (0 : Fin 1)) := by
  subst hd
  rw [finSum_one]

private lemma dim1_stdBasis_eq {K : Type*} [Zero K] [One K]
    {d : Nat} (hd : d = 1) :
    (hd ▸ (stdBasis (K := K) (0 : Fin 1)) : Fin d → K) = stdBasis (hd ▸ (0 : Fin 1)) := by
  subst hd; rfl

private lemma mkUnitaryMap_surjective {G K : Type*} [Group G] [Field K]
    (I : InvolutiveField K) : Function.Surjective (mkUnitaryMap (G := G) (K := K) I) := by
  intro q
  induction q using Quot.ind with
  | _ A =>
    let idx0 : ∀ g : G, Fin (A.alg.d g) := fun g => A.dim_one g ▸ (0 : Fin 1)
    let e : ∀ g : G, Fin (A.alg.d g) → K := fun g => A.dim_one g ▸ stdBasis (0 : Fin 1)
    let coord : ∀ g : G, (Fin (A.alg.d g) → K) → K := fun g v => v (idx0 g)
    have hcoord_eq : ∀ g v, v = smulVec (coord g v) (e g) :=
      fun g v => dim1_vec_eq (A.dim_one g) v
    have hcoord_e : ∀ g, coord g (e g) = 1 := by
      intro g
      have h1 := dim1_stdBasis_eq (K := K) (A.dim_one g)
      change (e g) (idx0 g) = 1
      rw [show e g = stdBasis (idx0 g) from h1, stdBasis, if_pos rfl]
    have hcoord_cast : ∀ {g₁ g₂ : G} (hg : g₁ = g₂) (v : Fin (A.alg.d g₁) → K),
        coord g₂ (castSector hg v) = coord g₁ v := by
      intro g₁ g₂ hg v; subst hg; rfl
    let α : K := coord 1 A.alg.unit
    have hα_unit : α * I.conj α = 1 := by
      have h1 := A.unit_norm
      rw [dim1_inner_eq I (A.dim_one 1) A.alg.unit A.alg.unit] at h1
      rw [mul_comm]; exact h1
    have hα_ne : α ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hα_unit; exact zero_ne_one hα_unit
    have hα_conj : I.conj α = α⁻¹ :=
      mul_left_cancel₀ hα_ne (by rw [hα_unit, mul_inv_cancel₀ hα_ne])
    let u : ∀ g : G, Fin (A.alg.d g) → K := fun g => smulVec α (e g)
    have hu_one : u 1 = A.alg.unit := (hcoord_eq 1 A.alg.unit).symm
    have hcoord_u : ∀ g, coord g (u g) = α := by
      intro g; change α * coord g (e g) = α; rw [hcoord_e g, mul_one]
    let M : G → G → K := fun g h => coord (g * h) (A.alg.mul g h (u g) (u h)) * α⁻¹
    have hM_mul : ∀ g h, A.alg.mul g h (u g) (u h) = smulVec (M g h) (u (g * h)) := by
      intro g h
      rw [hcoord_eq (g * h) (A.alg.mul g h (u g) (u h))]
      funext i; simp only [smulVec, u, M]
      calc coord (g * h) (A.alg.mul g h (smulVec α (e g)) (smulVec α (e h))) * e (g * h) i
          = coord (g * h) (A.alg.mul g h (smulVec α (e g)) (smulVec α (e h))) * (α⁻¹ * α) * e (g * h) i := by
            rw [inv_mul_cancel₀ hα_ne, mul_one]
        _ = coord (g * h) (A.alg.mul g h (smulVec α (e g)) (smulVec α (e h))) * α⁻¹ * (α * e (g * h) i) := by ac_rfl
    have hM_one_left : ∀ g, M 1 g = 1 := by
      intro g
      have h1 := A.alg.one_mul g (u g)
      rw [← hu_one, hM_mul 1 g, castSector_smul] at h1
      have h2 := congrArg (coord g) h1
      rw [show coord g (smulVec (M 1 g) (castSector (one_mul g) (u (1 * g)))) =
            M 1 g * coord g (castSector (one_mul g) (u (1 * g))) from rfl,
          hcoord_cast (one_mul g) (u (1 * g)), hcoord_u (1 * g), hcoord_u g] at h2
      exact mul_right_cancel₀ hα_ne (by rw [one_mul]; exact h2)
    have hM_one_right : ∀ g, M g 1 = 1 := by
      intro g
      have h1 := A.alg.mul_one g (u g)
      rw [← hu_one, hM_mul g 1, castSector_smul] at h1
      have h2 := congrArg (coord g) h1
      rw [show coord g (smulVec (M g 1) (castSector (mul_one g) (u (g * 1)))) =
            M g 1 * coord g (castSector (mul_one g) (u (g * 1))) from rfl,
          hcoord_cast (mul_one g) (u (g * 1)), hcoord_u (g * 1), hcoord_u g] at h2
      exact mul_right_cancel₀ hα_ne (by rw [one_mul]; exact h2)
    have hM_cocycle : ∀ g h k, M g h * M (g * h) k = M g (h * k) * M h k := by
      intro g h k
      have h1 := A.alg.mul_assoc g h k (u g) (u h) (u k)
      rw [hM_mul g h, A.alg.mul_smul_left, hM_mul (g * h) k,
          hM_mul h k, A.alg.mul_smul_right, hM_mul g (h * k),
          castSector_smul, castSector_smul] at h1
      have h2 := congrArg (coord (g * (h * k))) h1
      simp only [coord, smulVec] at h2
      have h3 : castSector (mul_assoc g h k) (u (g * h * k)) (idx0 (g * (h * k))) = α := by
        rw [show castSector (mul_assoc g h k) (u (g * h * k)) (idx0 (g * (h * k))) =
              coord (g * (h * k)) (castSector (mul_assoc g h k) (u (g * h * k))) from rfl,
            hcoord_cast (mul_assoc g h k), hcoord_u]
      rw [h3, show u (g * (h * k)) (idx0 (g * (h * k))) = α from hcoord_u _] at h2
      apply mul_right_cancel₀ hα_ne
      calc (M g h * M (g * h) k) * α
          = M g h * (M (g * h) k * α) := by ac_rfl
        _ = M h k * (M g (h * k) * α) := h2
        _ = (M g (h * k) * M h k) * α := by ac_rfl
    let μ : G → G → K := fun g h => coord (g * h) (A.alg.mul g h (e g) (e h))
    have hM_eq_αμ : ∀ g h, M g h = α * μ g h := by
      intro g h
      have h1 : A.alg.mul g h (u g) (u h) = smulVec (α * α) (A.alg.mul g h (e g) (e h)) := by
        simp only [u, A.alg.mul_smul_left, A.alg.mul_smul_right]
        funext i; simp only [smulVec]; ac_rfl
      have h2 : coord (g * h) (A.alg.mul g h (u g) (u h)) = α * α * μ g h := by
        rw [h1]; rfl
      show coord (g * h) (A.alg.mul g h (u g) (u h)) * α⁻¹ = α * μ g h
      rw [h2]
      calc α * α * μ g h * α⁻¹ = (α * α⁻¹) * (α * μ g h) := by ac_rfl
        _ = 1 * (α * μ g h) := by rw [mul_inv_cancel₀ hα_ne]
        _ = α * μ g h := one_mul _
    have heps_e : A.alg.eps (e 1) = α⁻¹ := by
      have h1 : A.alg.eps (u 1) = 1 := by rw [hu_one]; exact A.eps_unit
      change A.alg.eps (smulVec α (e 1)) = 1 at h1
      rw [A.alg.eps_smul] at h1
      exact mul_left_cancel₀ hα_ne (by rw [h1, mul_inv_cancel₀ hα_ne])
    let ηVal : G → K := fun g => A.alg.eta g (idx0 g) (idx0 g⁻¹)
    have hη_eq : ∀ g, ηVal g * M g g⁻¹ = α * α := by
      intro g
      have hsn := A.alg.snake_left g (e g) (idx0 g)
      rw [dim1_finSum_eq (A.dim_one g⁻¹)] at hsn
      have hstd : stdBasis (idx0 g⁻¹) = e g⁻¹ := (dim1_stdBasis_eq (K := K) (A.dim_one g⁻¹)).symm
      rw [hstd] at hsn
      have hmul_e : castSector (mul_inv_cancel g) (A.alg.mul g g⁻¹ (e g) (e g⁻¹)) =
          smulVec (μ g g⁻¹) (e 1) := by
        rw [hcoord_eq 1 (castSector (mul_inv_cancel g) (A.alg.mul g g⁻¹ (e g) (e g⁻¹))),
            hcoord_cast (mul_inv_cancel g)]
      rw [hmul_e, A.alg.eps_smul, heps_e] at hsn
      change ηVal g * (μ g g⁻¹ * α⁻¹) = coord g (e g) at hsn
      rw [hcoord_e g] at hsn
      have h1 : ηVal g * (α⁻¹ * M g g⁻¹) * α⁻¹ = 1 := by
        have hμ : μ g g⁻¹ = α⁻¹ * M g g⁻¹ := by
          rw [hM_eq_αμ, ← mul_assoc, inv_mul_cancel₀ hα_ne, one_mul]
        rw [← hμ]
        calc ηVal g * μ g g⁻¹ * α⁻¹ = ηVal g * (μ g g⁻¹ * α⁻¹) := by ac_rfl
          _ = 1 := hsn
      calc ηVal g * M g g⁻¹
          = (ηVal g * (α⁻¹ * M g g⁻¹) * α⁻¹) * (α * α) := by
            calc ηVal g * M g g⁻¹
                = ηVal g * M g g⁻¹ * (α⁻¹ * α) * (α⁻¹ * α) := by
                  rw [inv_mul_cancel₀ hα_ne, mul_one, mul_one]
              _ = (ηVal g * (α⁻¹ * M g g⁻¹) * α⁻¹) * (α * α) := by ac_rfl
        _ = 1 * (α * α) := by rw [h1]
        _ = α * α := one_mul _
    have hM_inv_ne : ∀ g, M g g⁻¹ ≠ 0 := by
      intro g h0
      have h1 := hη_eq g
      rw [h0, mul_zero] at h1
      exact mul_ne_zero hα_ne hα_ne h1.symm
    have hM_inv_symm : ∀ g, M g g⁻¹ = M g⁻¹ g := by
      intro g
      have hc := hM_cocycle g g⁻¹ g
      rw [mul_inv_cancel, inv_mul_cancel, hM_one_left, hM_one_right, mul_one, one_mul] at hc
      exact hc
    have hM_ne : ∀ g h, M g h ≠ 0 := by
      intro g h h0
      have hc := hM_cocycle g h h⁻¹
      rw [h0, zero_mul, mul_inv_cancel, hM_one_right, one_mul] at hc
      exact hM_inv_ne h hc.symm
    have hM_unit : ∀ g h, M g h * I.conj (M g h) = 1 := by
      intro g h
      have hu := A.unitary g h (idx0 g) (idx0 h) (idx0 (g * h))
      have hstd_g : stdBasis (idx0 g) = e g := (dim1_stdBasis_eq (K := K) (A.dim_one g)).symm
      have hstd_h : stdBasis (idx0 h) = e h := (dim1_stdBasis_eq (K := K) (A.dim_one h)).symm
      have hstd_gh : stdBasis (idx0 (g * h)) = e (g * h) :=
        (dim1_stdBasis_eq (K := K) (A.dim_one (g * h))).symm
      have hstd_hinv : stdBasis (idx0 h⁻¹) = e h⁻¹ :=
        (dim1_stdBasis_eq (K := K) (A.dim_one h⁻¹)).symm
      rw [hstd_g, hstd_h] at hu
      have hcop : coproductEntry A.alg g h (idx0 (g * h)) (idx0 g) (idx0 h) =
          ηVal h⁻¹ * μ (g * h) h⁻¹ := by
        simp only [coproductEntry]
        rw [dim1_finSum_eq (A.dim_one h⁻¹)]
        have hidx_hh : (congrArg (fun x => Fin (A.alg.d x)) (inv_inv h).symm ▸ idx0 h) = idx0 h⁻¹⁻¹ := by
          have hgen : ∀ {x y : G} (hxy : x = y),
              (congrArg (fun z => Fin (A.alg.d z)) hxy.symm ▸ idx0 y) = idx0 x := by
            intro x y hxy; subst hxy; rfl
          exact hgen (inv_inv h)
        rw [hidx_hh, hstd_gh, hstd_hinv]
        exact congrArg (fun v => ηVal h⁻¹ * v)
          (hcoord_cast (mul_inv_cancel_right g h) (A.alg.mul (g * h) h⁻¹ (e (g * h)) (e h⁻¹)))
      rw [hcop] at hu
      have hcop_val : ηVal h⁻¹ * μ (g * h) h⁻¹ = α * (M g h)⁻¹ := by
        have hne_hinv : M h⁻¹ h ≠ 0 := by rw [← hM_inv_symm h]; exact hM_inv_ne h
        have hηh : ηVal h⁻¹ = α * α * (M h⁻¹ h)⁻¹ := by
          have h1 := hη_eq h⁻¹
          rw [inv_inv] at h1
          apply mul_right_cancel₀ hne_hinv
          rw [h1, mul_assoc, inv_mul_cancel₀ hne_hinv, mul_one]
        have hμgh : μ (g * h) h⁻¹ = α⁻¹ * M (g * h) h⁻¹ := by
          rw [hM_eq_αμ, ← mul_assoc, inv_mul_cancel₀ hα_ne, one_mul]
        have hcoc_gh : (M h⁻¹ h)⁻¹ * M (g * h) h⁻¹ = (M g h)⁻¹ := by
          have hc := hM_cocycle g h h⁻¹
          rw [mul_inv_cancel, hM_one_right, one_mul, hM_inv_symm h] at hc
          apply mul_left_cancel₀ (hM_ne g h)
          rw [mul_inv_cancel₀ (hM_ne g h)]
          calc M g h * ((M h⁻¹ h)⁻¹ * M (g * h) h⁻¹)
              = (M h⁻¹ h)⁻¹ * (M g h * M (g * h) h⁻¹) := by ac_rfl
            _ = (M h⁻¹ h)⁻¹ * M h⁻¹ h := by rw [hc]
            _ = 1 := inv_mul_cancel₀ hne_hinv
        rw [hηh, hμgh]
        calc α * α * (M h⁻¹ h)⁻¹ * (α⁻¹ * M (g * h) h⁻¹)
            = (α * α⁻¹) * α * ((M h⁻¹ h)⁻¹ * M (g * h) h⁻¹) := by ac_rfl
          _ = 1 * α * (M g h)⁻¹ := by rw [mul_inv_cancel₀ hα_ne, hcoc_gh]
          _ = α * (M g h)⁻¹ := by rw [one_mul]
      rw [hcop_val, I.conj_mul, hα_conj, conj_inv I (hM_ne g h)] at hu
      have hμ_lhs : A.alg.mul g h (e g) (e h) (idx0 (g * h)) = α⁻¹ * M g h := by
        change μ g h = α⁻¹ * M g h
        rw [hM_eq_αμ, ← mul_assoc, inv_mul_cancel₀ hα_ne, one_mul]
      rw [hμ_lhs] at hu
      have hM_eq_cinv : M g h = (I.conj (M g h))⁻¹ :=
        mul_left_cancel₀ (inv_ne_zero hα_ne) hu
      have hconj_ne : I.conj (M g h) ≠ 0 := by
        intro h0
        have h2 : I.conj (I.conj (M g h)) = 0 := by rw [h0, I.conj_zero]
        rw [I.conj_conj] at h2
        exact hM_ne g h h2
      calc M g h * I.conj (M g h)
          = (I.conj (M g h))⁻¹ * I.conj (M g h) := by rw [← hM_eq_cinv]
        _ = 1 := inv_mul_cancel₀ hconj_ne
    let ω : UnitaryCocycle2 G K I := {
      val := fun g h => ⟨M g h, hM_unit g h⟩
      val_one_left := hM_one_left
      val_one_right := hM_one_right
      cocycle := hM_cocycle
    }
    have hrho_u : ∀ h g, A.alg.rho h g (u h) =
        smulVec (M h g * (M g (g⁻¹ * h * g))⁻¹) (u (g⁻¹ * h * g)) := by
      intro h g
      let c := coord (g⁻¹ * h * g) (A.alg.rho h g (u h)) * α⁻¹
      have hr : A.alg.rho h g (u h) = smulVec c (u (g⁻¹ * h * g)) := by
        rw [hcoord_eq (g⁻¹ * h * g) (A.alg.rho h g (u h))]
        funext i; simp only [smulVec, u, c]
        calc coord (g⁻¹ * h * g) (A.alg.rho h g (smulVec α (e h))) * e (g⁻¹ * h * g) i
            = coord (g⁻¹ * h * g) (A.alg.rho h g (smulVec α (e h))) * (α⁻¹ * α) * e (g⁻¹ * h * g) i := by
              rw [inv_mul_cancel₀ hα_ne, mul_one]
          _ = coord (g⁻¹ * h * g) (A.alg.rho h g (smulVec α (e h))) * α⁻¹ * (α * e (g⁻¹ * h * g) i) := by ac_rfl
      have hgc := A.alg.graded_comm h g (u h) (u g)
      rw [hM_mul h g, hr, A.alg.mul_smul_right, hM_mul g (g⁻¹ * h * g), castSector_smul] at hgc
      have h2 := congrArg (coord (g * (g⁻¹ * h * g))) hgc
      simp only [coord, smulVec] at h2
      have h3 : castSector (by simp only [← _root_.mul_assoc, mul_inv_cancel, _root_.one_mul] :
          h * g = g * (g⁻¹ * h * g)) (u (h * g)) (idx0 (g * (g⁻¹ * h * g))) = α := by
        rw [show castSector (by simp only [← _root_.mul_assoc, mul_inv_cancel, _root_.one_mul] :
              h * g = g * (g⁻¹ * h * g)) (u (h * g)) (idx0 (g * (g⁻¹ * h * g))) =
              coord (g * (g⁻¹ * h * g)) (castSector _ (u (h * g))) from rfl,
            hcoord_cast, hcoord_u]
      rw [h3, show u (g * (g⁻¹ * h * g)) (idx0 (g * (g⁻¹ * h * g))) = α from hcoord_u _] at h2
      have hc_eq : c = M h g * (M g (g⁻¹ * h * g))⁻¹ := by
        apply mul_right_cancel₀ (hM_ne g (g⁻¹ * h * g))
        calc c * M g (g⁻¹ * h * g)
            = M h g := mul_right_cancel₀ hα_ne (by
              calc c * M g (g⁻¹ * h * g) * α = c * (M g (g⁻¹ * h * g) * α) := by ac_rfl
                _ = M h g * α := h2.symm)
          _ = M h g * ((M g (g⁻¹ * h * g))⁻¹ * M g (g⁻¹ * h * g)) := by
              rw [inv_mul_cancel₀ (hM_ne g (g⁻¹ * h * g)), mul_one]
          _ = M h g * (M g (g⁻¹ * h * g))⁻¹ * M g (g⁻¹ * h * g) := by ac_rfl
      rw [hr, hc_eq]
    refine ⟨Quot.mk _ ω, Quot.sound ⟨{
      toFun := fun g a => smulVec (a (0 : Fin 1)) (u g)
      invFun := fun g v _ => coord g v * α⁻¹
      left_inv := fun g a => by
        funext i
        have hi : i = (0 : Fin 1) := fin1_eq_zero i
        rw [hi]
        change a (0 : Fin 1) * coord g (u g) * α⁻¹ = a (0 : Fin 1)
        rw [hcoord_u g, mul_assoc, mul_inv_cancel₀ hα_ne, mul_one]
      right_inv := fun g v => by
        rw [hcoord_eq g v]
        funext i; simp only [smulVec, u]
        have hcv : coord g (smulVec (coord g v) (e g)) = coord g v := by
          change coord g v * coord g (e g) = coord g v
          rw [hcoord_e g, mul_one]
        rw [hcv]
        calc coord g v * α⁻¹ * (α * e g i)
            = coord g v * (α⁻¹ * α) * e g i := by ac_rfl
          _ = coord g v * e g i := by rw [inv_mul_cancel₀ hα_ne, mul_one]
      map_add := fun g a₁ a₂ => by
        funext i; simp only [addVec, smulVec]; rw [add_mul]
      map_smul := fun g c a => by
        funext i; simp only [smulVec]; ac_rfl
      map_mul := fun g h a b => by
        simp only [mkUnitaryOneDimAlg, mkUnitaryAlg, ω,
          A.alg.mul_smul_left, A.alg.mul_smul_right, hM_mul g h]
        funext i; simp only [smulVec]; ac_rfl
      map_unit := by
        simp only [mkUnitaryOneDimAlg, mkUnitaryAlg]
        funext i; simp only [smulVec, one_mul, hu_one]
      map_eps := fun a => by
        show A.alg.eps (smulVec (a (0 : Fin 1)) (u 1)) = a (0 : Fin 1)
        rw [A.alg.eps_smul, hu_one, A.eps_unit, mul_one]
      map_rho := fun h g a => by
        simp only [mkUnitaryOneDimAlg, mkUnitaryAlg, ω, A.alg.rho_smul, hrho_u h g]
        funext i; simp only [smulVec]; ac_rfl
    }, fun g a b => by
      show finSum (fun i : Fin (A.alg.d g) =>
          I.conj (smulVec (a (0 : Fin 1)) (u g) i) * smulVec (b (0 : Fin 1)) (u g) i) =
        finSum (fun i : Fin 1 => I.conj (a i) * b i)
      rw [dim1_inner_eq I (A.dim_one g), finSum_one]
      change I.conj (a (0 : Fin 1) * coord g (u g)) * (b (0 : Fin 1) * coord g (u g)) =
        I.conj (a (0 : Fin 1)) * b (0 : Fin 1)
      rw [hcoord_u g, I.conj_mul]
      calc I.conj (a (0 : Fin 1)) * I.conj α * (b (0 : Fin 1) * α)
          = (α * I.conj α) * (I.conj (a (0 : Fin 1)) * b (0 : Fin 1)) := by ac_rfl
        _ = 1 * (I.conj (a (0 : Fin 1)) * b (0 : Fin 1)) := by rw [hα_unit]
        _ = I.conj (a (0 : Fin 1)) * b (0 : Fin 1) := one_mul _⟩⟩

private theorem part4_unitary_classification
    (G K : Type) [Group G] [DecidableEq G] [Field K] [DecidableEq K]
    (I : InvolutiveField K) :
    ∃ f : UnitaryGroupH2 G K I →
        Quot (UnitaryOneDimEquiv (G := G) (K := K) (I := I)),
      Function.Bijective f :=
  ⟨mkUnitaryMap I, mkUnitaryMap_injective I, mkUnitaryMap_surjective I⟩

/-! ### Section 5: Assembling `OMA.solution` -/

theorem solution_proof : type_of% @OMA.S_mo_427720.main :=
  ⟨fun G K _ _ _ _ hchar A n S => part1_structure_theorem G K hchar A n S,
   fun G K _ _ _ _ hchar n X x₀ sec hsec hsec0 wt₀ hwt₀ =>
     part2_transitive_classification G K hchar n X x₀ sec hsec hsec0 wt₀ hwt₀,
   fun G K _ _ _ _ hchar hEnum n X wt hwt_ne hwt_inv =>
     part3_general_classification G K hchar hEnum n X wt hwt_ne hwt_inv,
   fun G K _ _ _ _ I => part4_unitary_classification G K I⟩

end OMA.P_mo_427720

theorem OMA.solution : type_of% @OMA.S_mo_427720.main :=
  OMA.P_mo_427720.solution_proof
