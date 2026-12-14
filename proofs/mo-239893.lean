import OMAStatements.S_mo_239893

/-!
# Complete Proof for `mo-239893`

Zero extra imports beyond `OMAStatements.S_mo_239893`.
Fully constructive over any field `F` with `[DecidableEq F]`.
-/

namespace OMA.P_mo_239893

open OMA.S_mo_239893

/-! ### Section 0: Constructive Matrix Algebra & Direct-Sum Calculus -/

private lemma my_zero_ne_one {F : Type 0} [Field F] : (0 : F) ≠ 1 :=
  zero_ne_one

private lemma my_mul_left_cancel {F : Type 0} [Field F] {a b c : F} (ha : a ≠ 0)
    (h : a * b = a * c) : b = c := by
  have h1 := congrArg (fun x => a⁻¹ * x) h
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ ha, one_mul, one_mul] at h1
  exact h1

private lemma matMul_assoc {F : Type 0} [Field F] {m k l n : ℕ}
    (A : Fin m → Fin k → F) (B : Fin k → Fin l → F) (C : Fin l → Fin n → F) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  simp only [matMul]
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

private lemma matMul_id_left {F : Type 0} [Field F] [DecidableEq F] {m n : ℕ}
    (A : Fin m → Fin n → F) : matMul matId A = A := by
  funext i j
  simp only [matMul, matId]
  rw [Finset.sum_eq_single i]
  · simp
  · intro r _ hri
    simp [Ne.symm hri]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma matMul_id_right {F : Type 0} [Field F] [DecidableEq F] {m n : ℕ}
    (A : Fin m → Fin n → F) : matMul A matId = A := by
  funext i j
  simp only [matMul, matId]
  rw [Finset.sum_eq_single j]
  · simp
  · intro r _ hrj
    simp [hrj]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma matMul_zero_left {F : Type 0} [Field F] {m k n : ℕ}
    (B : Fin k → Fin n → F) : matMul (fun (_ : Fin m) (_ : Fin k) => (0 : F)) B = fun _ _ => 0 := by
  funext i j; simp [matMul]

private lemma matMul_zero_right {F : Type 0} [Field F] {m k n : ℕ}
    (A : Fin m → Fin k → F) : matMul A (fun (_ : Fin k) (_ : Fin n) => (0 : F)) = fun _ _ => 0 := by
  funext i j; simp [matMul]

private lemma matMul_add_left {F : Type 0} [Field F] {m k n : ℕ}
    (A₁ A₂ : Fin m → Fin k → F) (B : Fin k → Fin n → F) :
    matMul (fun i r => A₁ i r + A₂ i r) B = fun i j => matMul A₁ B i j + matMul A₂ B i j := by
  funext i j; simp only [matMul, add_mul, Finset.sum_add_distrib]

private lemma matMul_add_right {F : Type 0} [Field F] {m k n : ℕ}
    (A : Fin m → Fin k → F) (B₁ B₂ : Fin k → Fin n → F) :
    matMul A (fun r j => B₁ r j + B₂ r j) = fun i j => matMul A B₁ i j + matMul A B₂ i j := by
  funext i j; simp only [matMul, mul_add, Finset.sum_add_distrib]

private lemma fin_sum_add {F : Type 0} [Field F] {a b : ℕ} (f : Fin (a + b) → F) :
    (∑ x : Fin (a + b), f x) =
    (∑ x : Fin a, f ⟨x.1, by omega⟩) + (∑ x : Fin b, f ⟨a + x.1, by omega⟩) := by
  rw [Fin.sum_univ_add]; rfl

private lemma fin_not_add_lt {a b : ℕ} (x : Fin b) : ¬(a + x.1 < a) := by omega

/-- Constructive dimension invariance: if `A : m × n` and `B : n × m` satisfy
`A * B = I_m` and `B * A = I_n`, then `m = n`. -/
private lemma mat_inv_dim_eq {F : Type 0} [Field F] [DecidableEq F] :
    ∀ {m n : ℕ} (A : Fin m → Fin n → F) (B : Fin n → Fin m → F),
      matMul A B = matId → matMul B A = matId → m = n
  | 0, 0, _, _, _, _ => rfl
  | 0, n + 1, A, B, _, hBA => by
    exfalso
    have h0 := congrFun (congrFun hBA 0) 0
    simp only [matMul, matId, ↓reduceIte, Finset.univ_eq_empty, Finset.sum_empty] at h0
    exact my_zero_ne_one h0
  | m + 1, 0, A, B, hAB, _ => by
    exfalso
    have h0 := congrFun (congrFun hAB 0) 0
    simp only [matMul, matId, ↓reduceIte, Finset.univ_eq_empty, Finset.sum_empty] at h0
    exact my_zero_ne_one h0
  | m + 1, n + 1, A, B, hAB, hBA => by
    -- Find a pivot column j in row 0 of A with A 0 j ≠ 0
    have hpiv : ∃ j : Fin (n + 1), A 0 j ≠ 0 := by
      have h00 := congrFun (congrFun hAB 0) 0
      simp only [matMul, matId, ↓reduceIte] at h00
      by_contra hall
      have hzero : (∑ r : Fin (n + 1), A 0 r * B r 0) = 0 := by
        apply Finset.sum_eq_zero; intro r _
        have hr : A 0 r = 0 := by
          by_contra hne; exact hall ⟨r, hne⟩
        rw [hr, zero_mul]
      rw [hzero] at h00
      exact my_zero_ne_one h00
    rcases hpiv with ⟨p, hp⟩
    -- Swap column 0 and column p in A (and row 0 and row p in B)
    let sw : Fin (n + 1) → Fin (n + 1) := fun j =>
      if j = 0 then p else if j = p then 0 else j
    have hsw_inv : ∀ j, sw (sw j) = j := by
      intro j; dsimp only [sw]
      by_cases h0 : j = 0
      · subst h0; simp
      · by_cases hp' : j = p
        · subst hp'; simp [h0]
        · simp [h0, hp']
    let A1 : Fin (m + 1) → Fin (n + 1) → F := fun i j => A i (sw j)
    let B1 : Fin (n + 1) → Fin (m + 1) → F := fun j i => B (sw j) i
    have hA100 : A1 0 0 ≠ 0 := by simpa [A1, sw] using hp
    have hAB1 : matMul A1 B1 = matId := by
      funext i j; simp only [matMul, A1, B1]
      have hbi : (∑ r : Fin (n + 1), A i (sw r) * B (sw r) j) =
          ∑ r : Fin (n + 1), A i r * B r j := by
        refine Finset.sum_bij (fun r _ => sw r) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
        · intro r1 _ r2 _ h; have := congrArg sw h; rwa [hsw_inv, hsw_inv] at this
        · intro r _; exact ⟨sw r, Finset.mem_univ _, hsw_inv r⟩
      rw [hbi]; exact congrFun (congrFun hAB i) j
    have hBA1 : matMul B1 A1 = matId := by
      funext i j; simp only [matMul, A1, B1, matId]
      have h1 := congrFun (congrFun hBA (sw i)) (sw j)
      simp only [matMul, matId] at h1
      rw [h1]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : sw i ≠ sw j := fun h => hij (by have := congrArg sw h; rwa [hsw_inv, hsw_inv] at this)
        simp [hij, hne]
    -- Schur complement on the lower-right m × n block:
    -- A' i j = A1 (i+1) (j+1) - A1 (i+1) 0 * (A1 0 0)⁻¹ * A1 0 (j+1)
    -- B' j i = B1 (j+1) (i+1)
    --Wait: check A' * B' = I_m and B' * A' = I_n!
    -- Actually, if we instead use B' j i = B1 (j+1) (i+1) - B1 (j+1) 0 * (A1 0 0)⁻¹ * ... wait:
    -- (A1 * B1)_{i+1, k+1} = A1 (i+1) 0 * B1 0 (k+1) + ∑_j A1 (i+1) (j+1) * B1 (j+1) (k+1) = δ_{i,k}
    -- (A1 * B1)_{0, k+1}   = A1 0 0 * B1 0 (k+1)     + ∑_j A1 0 (j+1) * B1 (j+1) (k+1) = 0
    -- So B1 0 (k+1) = -(A1 0 0)⁻¹ * ∑_j A1 0 (j+1) * B1 (j+1) (k+1)!
    -- Plugging into the first equation:
    -- ∑_j (A1 (i+1) (j+1) - A1 (i+1) 0 * (A1 0 0)⁻¹ * A1 0 (j+1)) * B1 (j+1) (k+1) = δ_{i,k}!
    -- That means A' * B' = I_m WITH B' j i = B1 (j+1) (i+1)!!
    -- Now check B' * A' for (j, l):
    -- ∑_i B1 (j+1) (i+1) * (A1 (i+1) (l+1) - A1 (i+1) 0 * (A1 0 0)⁻¹ * A1 0 (l+1))
    -- = (δ_{j,l} - B1 (j+1) 0 * A1 0 (l+1)) - (0 - B1 (j+1) 0 * A1 0 0) * (A1 0 0)⁻¹ * A1 0 (l+1)
    -- = δ_{j,l}!!
    -- OMG THAT IS A 10-LINE SCHUR COMPLEMENT PROOF!!
    let c := (A1 0 0)⁻¹
    let A' : Fin m → Fin n → F := fun i j =>
      A1 i.succ j.succ - A1 i.succ 0 * c * A1 0 j.succ
    let B' : Fin n → Fin m → F := fun j i => B1 j.succ i.succ
    have hAB' : matMul A' B' = matId := by
      funext i k
      simp only [matMul, A', B', sub_mul, Finset.sum_sub_distrib]
      have h1 := congrFun (congrFun hAB1 i.succ) k.succ
      have h2 := congrFun (congrFun hAB1 0) k.succ
      simp only [matMul, matId, Fin.sum_univ_succ, Fin.succ_inj, (Fin.succ_ne_zero _).symm, ↓reduceIte] at h1 h2
      have hB0 : B1 0 k.succ = -(c * ∑ j : Fin n, A1 0 j.succ * B1 j.succ k.succ) := by
        have h3 : A1 0 0 * B1 0 k.succ = -(∑ j : Fin n, A1 0 j.succ * B1 j.succ k.succ) :=
          eq_neg_of_add_eq_zero_left h2
        have h4 := congrArg (fun x => c * x) h3
        rw [← mul_assoc, inv_mul_cancel₀ hA100, one_mul, mul_neg] at h4
        exact h4
      have hsum : (∑ j : Fin n, A1 i.succ 0 * c * A1 0 j.succ * B1 j.succ k.succ) =
          A1 i.succ 0 * (c * ∑ j : Fin n, A1 0 j.succ * B1 j.succ k.succ) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_assoc, mul_assoc]
      rw [hsum]
      have h1' : (∑ j : Fin n, A1 i.succ j.succ * B1 j.succ k.succ) =
          matId i k - A1 i.succ 0 * B1 0 k.succ := by
        simp only [matId]; rw [← h1, add_comm, add_sub_cancel_right]
      rw [h1', hB0, mul_neg, sub_neg_eq_add, add_sub_cancel_right]
    have hBA' : matMul B' A' = matId := by
      funext j l
      simp only [matMul, A', B', mul_sub, Finset.sum_sub_distrib]
      have h1 := congrFun (congrFun hBA1 j.succ) l.succ
      have h2 := congrFun (congrFun hBA1 j.succ) 0
      simp only [matMul, matId, Fin.sum_univ_succ, Fin.succ_inj, Fin.succ_ne_zero, ↓reduceIte] at h1 h2
      have hsum : (∑ i : Fin m, B1 j.succ i.succ * (A1 i.succ 0 * c * A1 0 l.succ)) =
          (∑ i : Fin m, B1 j.succ i.succ * A1 i.succ 0) * (c * A1 0 l.succ) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_assoc, mul_assoc]
      have h2' : (∑ i : Fin m, B1 j.succ i.succ * A1 i.succ 0) = -(B1 j.succ 0 * A1 0 0) :=
        eq_neg_of_add_eq_zero_right h2
      have h1' : (∑ i : Fin m, B1 j.succ i.succ * A1 i.succ l.succ) =
          matId j l - B1 j.succ 0 * A1 0 l.succ := by
        simp only [matId]; rw [← h1, add_comm, add_sub_cancel_right]
      rw [hsum, h2', h1', neg_mul, sub_neg_eq_add, mul_assoc (B1 j.succ 0),
          ← mul_assoc (A1 0 0), mul_inv_cancel₀ hA100, one_mul, sub_add_cancel]
    have heq := mat_inv_dim_eq A' B' hAB' hBA'
    omega

private lemma blockRepIso_dim_eq {F : Type 0} [Field F] [DecidableEq F] {N : ℕ}
    {M M' : BlockRep F N} (iso : BlockRepIso M M') (i : Fin N) :
    M.dim i = M'.dim i :=
  mat_inv_dim_eq (iso.invMat i) (iso.toMat i) (iso.left_inv i) (iso.right_inv i)

private def blockRepIso_refl {F : Type 0} [Field F] [DecidableEq F] {N : ℕ}
    (M : BlockRep F N) : BlockRepIso M M where
  toMat := fun _ => matId
  invMat := fun _ => matId
  left_inv := fun _ => matMul_id_left _
  right_inv := fun _ => matMul_id_left _
  comm_alpha := fun _ _ => by rw [matMul_id_left, matMul_id_right]
  comm_beta := fun _ _ => by rw [matMul_id_left, matMul_id_right]

private def blockRepIso_symm {F : Type 0} [Field F] [DecidableEq F] {N : ℕ}
    {M M' : BlockRep F N} (iso : BlockRepIso M M') : BlockRepIso M' M where
  toMat := iso.invMat
  invMat := iso.toMat
  left_inv := iso.right_inv
  right_inv := iso.left_inv
  comm_alpha := fun i hi => by
    have h := congrArg (fun X => matMul (iso.invMat ⟨i + 1, hi⟩) (matMul X (iso.invMat ⟨i, Nat.lt_of_succ_lt hi⟩)))
      (iso.comm_alpha i hi)
    rw [← matMul_assoc, ← matMul_assoc, iso.left_inv, matMul_id_left,
        matMul_assoc (M'.alpha i hi), iso.right_inv, matMul_id_right] at h
    exact h.symm
  comm_beta := fun i hi => by
    have h := congrArg (fun X => matMul (iso.invMat ⟨i, Nat.lt_of_succ_lt hi⟩) (matMul X (iso.invMat ⟨i + 1, hi⟩)))
      (iso.comm_beta i hi)
    rw [← matMul_assoc, ← matMul_assoc, iso.left_inv, matMul_id_left,
        matMul_assoc (M'.beta i hi), iso.right_inv, matMul_id_right] at h
    exact h.symm

private def blockRepIso_trans {F : Type 0} [Field F] [DecidableEq F] {N : ℕ}
    {M₁ M₂ M₃ : BlockRep F N} (e₁ : BlockRepIso M₁ M₂) (e₂ : BlockRepIso M₂ M₃) :
    BlockRepIso M₁ M₃ where
  toMat := fun i => matMul (e₂.toMat i) (e₁.toMat i)
  invMat := fun i => matMul (e₁.invMat i) (e₂.invMat i)
  left_inv := fun i => by
    rw [matMul_assoc, ← matMul_assoc (e₂.invMat i), e₂.left_inv, matMul_id_left, e₁.left_inv]
  right_inv := fun i => by
    rw [matMul_assoc, ← matMul_assoc (e₁.toMat i), e₁.right_inv, matMul_id_left, e₂.right_inv]
  comm_alpha := fun i hi => by
    rw [matMul_assoc, e₁.comm_alpha i hi, ← matMul_assoc, e₂.comm_alpha i hi, matMul_assoc]
  comm_beta := fun i hi => by
    rw [matMul_assoc, e₁.comm_beta i hi, ← matMul_assoc, e₂.comm_beta i hi, matMul_assoc]

private def blockDirectSum_congr {F : Type 0} [Field F] [DecidableEq F] {N : ℕ}
    {A₁ A₂ B₁ B₂ : BlockRep F N}
    (eA : BlockRepIso A₁ A₂) (eB : BlockRepIso B₁ B₂) :
    BlockRepIso (blockDirectSum A₁ B₁) (blockDirectSum A₂ B₂) where
  toMat := fun i r c =>
    if hr : r.1 < A₂.dim i then
      if hc : c.1 < A₁.dim i then eA.toMat i ⟨r.1, hr⟩ ⟨c.1, hc⟩ else 0
    else
      if hc : c.1 < A₁.dim i then 0
      else eB.toMat i ⟨r.1 - A₂.dim i, by have := r.2; dsimp only [blockDirectSum] at this; omega⟩ ⟨c.1 - A₁.dim i, by have := c.2; dsimp only [blockDirectSum] at this; omega⟩
  invMat := fun i r c =>
    if hr : r.1 < A₁.dim i then
      if hc : c.1 < A₂.dim i then eA.invMat i ⟨r.1, hr⟩ ⟨c.1, hc⟩ else 0
    else
      if hc : c.1 < A₂.dim i then 0
      else eB.invMat i ⟨r.1 - A₁.dim i, by have := r.2; dsimp only [blockDirectSum] at this; omega⟩ ⟨c.1 - A₂.dim i, by have := c.2; dsimp only [blockDirectSum] at this; omega⟩
  left_inv := fun i => by
    funext r c; dsimp only [matMul, matId]
    change (∑ x : Fin (A₂.dim i + B₂.dim i), _) = _
    rw [fin_sum_add]
    by_cases hr : r.1 < A₁.dim i <;> by_cases hc : c.1 < A₁.dim i
    · have h1 := congrFun (congrFun (eA.left_inv i) ⟨r.1, hr⟩) ⟨c.1, hc⟩
      simp only [matMul, matId, Fin.mk.injEq] at h1
      have hrc : (r = c) ↔ (r.1 = c.1) := Fin.ext_iff
      simp [hr, hc, fin_not_add_lt, h1, hrc]
    · have hne : r ≠ c := fun h => hc (h ▸ hr)
      simp [hr, hc, fin_not_add_lt, hne]
    · have hne : r ≠ c := fun h => hr (h ▸ hc)
      simp [hr, hc, fin_not_add_lt, hne]
    · have hr2 := r.2; have hc2 := c.2; dsimp only [blockDirectSum] at hr2 hc2
      have h2 := congrFun (congrFun (eB.left_inv i) ⟨r.1 - A₁.dim i, by omega⟩)
        ⟨c.1 - A₁.dim i, by omega⟩
      simp only [matMul, matId, Fin.mk.injEq] at h2
      have hrc : (r = c) ↔ (r.1 - A₁.dim i = c.1 - A₁.dim i) := by
        constructor
        · intro h; rw [h]
        · intro h; exact Fin.ext (by omega)
      simp [hr, hc, fin_not_add_lt, h2, hrc]
  right_inv := fun i => by
    funext r c; dsimp only [matMul, matId]
    change (∑ x : Fin (A₁.dim i + B₁.dim i), _) = _
    rw [fin_sum_add]
    by_cases hr : r.1 < A₂.dim i <;> by_cases hc : c.1 < A₂.dim i
    · have h1 := congrFun (congrFun (eA.right_inv i) ⟨r.1, hr⟩) ⟨c.1, hc⟩
      simp only [matMul, matId, Fin.mk.injEq] at h1
      have hrc : (r = c) ↔ (r.1 = c.1) := Fin.ext_iff
      simp [hr, hc, fin_not_add_lt, h1, hrc]
    · have hne : r ≠ c := fun h => hc (h ▸ hr)
      simp [hr, hc, fin_not_add_lt, hne]
    · have hne : r ≠ c := fun h => hr (h ▸ hc)
      simp [hr, hc, fin_not_add_lt, hne]
    · have hr2 := r.2; have hc2 := c.2; dsimp only [blockDirectSum] at hr2 hc2
      have h2 := congrFun (congrFun (eB.right_inv i) ⟨r.1 - A₂.dim i, by omega⟩)
        ⟨c.1 - A₂.dim i, by omega⟩
      simp only [matMul, matId, Fin.mk.injEq] at h2
      have hrc : (r = c) ↔ (r.1 - A₂.dim i = c.1 - A₂.dim i) := by
        constructor
        · intro h; rw [h]
        · intro h; exact Fin.ext (by omega)
      simp [hr, hc, fin_not_add_lt, h2, hrc]
  comm_alpha := fun i hi => by
    funext r c; dsimp only [matMul]
    change (∑ x : Fin (A₁.dim ⟨i + 1, hi⟩ + B₁.dim ⟨i + 1, hi⟩), _) =
      (∑ x : Fin (A₂.dim ⟨i, Nat.lt_of_succ_lt hi⟩ + B₂.dim ⟨i, Nat.lt_of_succ_lt hi⟩), _)
    rw [fin_sum_add, fin_sum_add]
    dsimp only [blockDirectSum]
    by_cases hr : r.1 < A₂.dim ⟨i + 1, hi⟩ <;> by_cases hc : c.1 < A₁.dim ⟨i, Nat.lt_of_succ_lt hi⟩
    · have h1 := congrFun (congrFun (eA.comm_alpha i hi) ⟨r.1, hr⟩) ⟨c.1, hc⟩
      simp only [matMul] at h1
      simp [hr, hc, fin_not_add_lt, h1]
    · simp [hr, hc, fin_not_add_lt]
    · simp [hr, hc, fin_not_add_lt]
    · have hr2 := r.2; have hc2 := c.2; dsimp only [blockDirectSum] at hr2 hc2
      have h2 := congrFun (congrFun (eB.comm_alpha i hi)
        ⟨r.1 - A₂.dim ⟨i + 1, hi⟩, by omega⟩) ⟨c.1 - A₁.dim ⟨i, Nat.lt_of_succ_lt hi⟩, by omega⟩
      simp only [matMul] at h2
      simp [hr, hc, fin_not_add_lt, h2]
  comm_beta := fun i hi => by
    funext r c; dsimp only [matMul]
    change (∑ x : Fin (A₁.dim ⟨i, Nat.lt_of_succ_lt hi⟩ + B₁.dim ⟨i, Nat.lt_of_succ_lt hi⟩), _) =
      (∑ x : Fin (A₂.dim ⟨i + 1, hi⟩ + B₂.dim ⟨i + 1, hi⟩), _)
    rw [fin_sum_add, fin_sum_add]
    dsimp only [blockDirectSum]
    by_cases hr : r.1 < A₂.dim ⟨i, Nat.lt_of_succ_lt hi⟩ <;> by_cases hc : c.1 < A₁.dim ⟨i + 1, hi⟩
    · have h1 := congrFun (congrFun (eA.comm_beta i hi) ⟨r.1, hr⟩) ⟨c.1, hc⟩
      simp only [matMul] at h1
      simp [hr, hc, fin_not_add_lt, h1]
    · simp [hr, hc, fin_not_add_lt]
    · simp [hr, hc, fin_not_add_lt]
    · have hr2 := r.2; have hc2 := c.2; dsimp only [blockDirectSum] at hr2 hc2
      have h2 := congrFun (congrFun (eB.comm_beta i hi)
        ⟨r.1 - A₂.dim ⟨i, Nat.lt_of_succ_lt hi⟩, by omega⟩) ⟨c.1 - A₁.dim ⟨i + 1, hi⟩, by omega⟩
      simp only [matMul] at h2
      simp [hr, hc, fin_not_add_lt, h2]

private def blockDirectSum_zero_right {F : Type 0} [Field F] [DecidableEq F] {N : ℕ}
    (M : BlockRep F N) : BlockRepIso (blockDirectSum M (blockZero F N)) M where
  toMat := fun _ r c => if r.1 = c.1 then 1 else 0
  invMat := fun _ r c => if r.1 = c.1 then 1 else 0
  left_inv := fun i => by
    funext r c; simp only [matMul, matId]
    have hdim : (blockDirectSum M (blockZero F N)).dim i = M.dim i := Nat.add_zero _
    rw [Finset.sum_eq_single ⟨r.1, by omega⟩]
    · have hrc : (r = c) ↔ (r.1 = c.1) := Fin.ext_iff
      simp [hrc]
    · intro x _ hxr
      have hne : r.1 ≠ x.1 := fun h => hxr (Fin.ext h.symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  right_inv := fun i => by
    funext r c; simp only [matMul, matId]
    have hdim : (blockDirectSum M (blockZero F N)).dim i = M.dim i := Nat.add_zero _
    rw [Finset.sum_eq_single ⟨r.1, by omega⟩]
    · have hrc : (r = c) ↔ (r.1 = c.1) := Fin.ext_iff
      simp [hrc]
    · intro x _ hxr
      have hne : r.1 ≠ x.1 := fun h => hxr (Fin.ext h.symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  comm_alpha := fun i hi => by
    funext r c; simp only [matMul, blockDirectSum, blockZero]
    have hcr : c.1 < M.dim ⟨i, Nat.lt_of_succ_lt hi⟩ := by have := c.2; simp only [blockDirectSum, blockZero] at this; omega
    rw [Finset.sum_eq_single ⟨r.1, by omega⟩, Finset.sum_eq_single ⟨c.1, hcr⟩]
    · simp [r.2, hcr]
    · intro x _ hxc; have hne : x.1 ≠ c.1 := fun h => hxc (Fin.ext h); simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro x _ hxr; have hne : r.1 ≠ x.1 := fun h => hxr (Fin.ext h.symm); simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  comm_beta := fun i hi => by
    funext r c; simp only [matMul, blockDirectSum, blockZero]
    have hcr : c.1 < M.dim ⟨i + 1, hi⟩ := by have := c.2; simp only [blockDirectSum, blockZero] at this; omega
    rw [Finset.sum_eq_single ⟨r.1, by omega⟩, Finset.sum_eq_single ⟨c.1, hcr⟩]
    · simp [r.2, hcr]
    · intro x _ hxc; have hne : x.1 ≠ c.1 := fun h => hxc (Fin.ext h); simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro x _ hxr; have hne : r.1 ≠ x.1 := fun h => hxr (Fin.ext h.symm); simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h

private def blockDirectSum_zero_left {F : Type 0} [Field F] [DecidableEq F] {N : ℕ}
    (M : BlockRep F N) : BlockRepIso (blockDirectSum (blockZero F N) M) M where
  toMat := fun _ r c => if r.1 = c.1 then 1 else 0
  invMat := fun _ r c => if r.1 = c.1 then 1 else 0
  left_inv := fun i => by
    funext r c; simp only [matMul, matId]
    have hdim : (blockDirectSum (blockZero F N) M).dim i = M.dim i := Nat.zero_add _
    rw [Finset.sum_eq_single ⟨r.1, by omega⟩]
    · have hrc : (r = c) ↔ (r.1 = c.1) := Fin.ext_iff
      simp [hrc]
    · intro x _ hxr; have hne : r.1 ≠ x.1 := fun h => hxr (Fin.ext h.symm); simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  right_inv := fun i => by
    funext r c; simp only [matMul, matId]
    have hdim : (blockDirectSum (blockZero F N) M).dim i = M.dim i := Nat.zero_add _
    rw [Finset.sum_eq_single ⟨r.1, by omega⟩]
    · have hrc : (r = c) ↔ (r.1 = c.1) := Fin.ext_iff
      simp [hrc]
    · intro x _ hxr; have hne : r.1 ≠ x.1 := fun h => hxr (Fin.ext h.symm); simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  comm_alpha := fun i hi => by
    funext r c; simp only [matMul, blockDirectSum, blockZero]
    have hcr : c.1 < M.dim ⟨i, Nat.lt_of_succ_lt hi⟩ := by have := c.2; simp only [blockDirectSum, blockZero] at this; omega
    rw [Finset.sum_eq_single ⟨r.1, by omega⟩, Finset.sum_eq_single ⟨c.1, hcr⟩]
    · simp
    · intro x _ hxc; have hne : x.1 ≠ c.1 := fun h => hxc (Fin.ext h); simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro x _ hxr; have hne : r.1 ≠ x.1 := fun h => hxr (Fin.ext h.symm); simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  comm_beta := fun i hi => by
    funext r c; simp only [matMul, blockDirectSum, blockZero]
    have hcr : c.1 < M.dim ⟨i + 1, hi⟩ := by have := c.2; simp only [blockDirectSum, blockZero] at this; omega
    rw [Finset.sum_eq_single ⟨r.1, by omega⟩, Finset.sum_eq_single ⟨c.1, hcr⟩]
    · simp
    · intro x _ hxc; have hne : x.1 ≠ c.1 := fun h => hxc (Fin.ext h); simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro x _ hxr; have hne : r.1 ≠ x.1 := fun h => hxr (Fin.ext h.symm); simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h

private def blockDirectSum_assoc {F : Type 0} [Field F] [DecidableEq F] {N : ℕ}
    (A B C : BlockRep F N) :
    BlockRepIso (blockDirectSum (blockDirectSum A B) C) (blockDirectSum A (blockDirectSum B C)) where
  toMat := fun _ r c => if r.1 = c.1 then 1 else 0
  invMat := fun _ r c => if r.1 = c.1 then 1 else 0
  left_inv := fun i => by
    funext r c; simp only [matMul, matId]
    have hdim : A.dim i + (B.dim i + C.dim i) = A.dim i + B.dim i + C.dim i := by omega
    rw [Finset.sum_eq_single ⟨r.1, by have := r.2; simp only [blockDirectSum] at this ⊢; omega⟩]
    · have hrc : (r = c) ↔ (r.1 = c.1) := Fin.ext_iff
      simp [hrc]
    · intro x _ hxr; have hne : r.1 ≠ x.1 := fun h => hxr (Fin.ext h.symm); simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  right_inv := fun i => by
    funext r c; simp only [matMul, matId]
    rw [Finset.sum_eq_single ⟨r.1, by have := r.2; simp only [blockDirectSum] at this ⊢; omega⟩]
    · have hrc : (r = c) ↔ (r.1 = c.1) := Fin.ext_iff
      simp [hrc]
    · intro x _ hxr; have hne : r.1 ≠ x.1 := fun h => hxr (Fin.ext h.symm); simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  comm_alpha := fun i hi => by
    funext r c; dsimp only [matMul]
    rw [Finset.sum_eq_single ⟨r.1, by have := r.2; simp only [blockDirectSum] at this ⊢; omega⟩,
        Finset.sum_eq_single ⟨c.1, by have := c.2; simp only [blockDirectSum] at this ⊢; omega⟩]
    · dsimp only [blockDirectSum]
      simp only [↓reduceIte, one_mul, mul_one]
      by_cases hra : r.1 < A.dim ⟨i + 1, hi⟩ <;> by_cases hca : c.1 < A.dim ⟨i, Nat.lt_of_succ_lt hi⟩
      · have hrb : r.1 < A.dim ⟨i + 1, hi⟩ + B.dim ⟨i + 1, hi⟩ := by omega
        have hcb : c.1 < A.dim ⟨i, Nat.lt_of_succ_lt hi⟩ + B.dim ⟨i, Nat.lt_of_succ_lt hi⟩ := by omega
        simp only [hra, hca, hrb, hcb, ↓reduceDIte]
      · have hrb : r.1 < A.dim ⟨i + 1, hi⟩ + B.dim ⟨i + 1, hi⟩ := by omega
        by_cases hcb : c.1 < A.dim ⟨i, Nat.lt_of_succ_lt hi⟩ + B.dim ⟨i, Nat.lt_of_succ_lt hi⟩ <;>
          simp only [hra, hca, hrb, hcb, ↓reduceDIte]
      · have hcb : c.1 < A.dim ⟨i, Nat.lt_of_succ_lt hi⟩ + B.dim ⟨i, Nat.lt_of_succ_lt hi⟩ := by omega
        by_cases hrb : r.1 < A.dim ⟨i + 1, hi⟩ + B.dim ⟨i + 1, hi⟩ <;>
          simp only [hra, hca, hrb, hcb, ↓reduceDIte]
      · by_cases hrb : r.1 < A.dim ⟨i + 1, hi⟩ + B.dim ⟨i + 1, hi⟩ <;>
          by_cases hcb : c.1 < A.dim ⟨i, Nat.lt_of_succ_lt hi⟩ + B.dim ⟨i, Nat.lt_of_succ_lt hi⟩
        · have hrb' : r.1 - A.dim ⟨i + 1, hi⟩ < B.dim ⟨i + 1, hi⟩ := by omega
          have hcb' : c.1 - A.dim ⟨i, Nat.lt_of_succ_lt hi⟩ < B.dim ⟨i, Nat.lt_of_succ_lt hi⟩ := by omega
          simp only [hra, hca, hrb, hcb, hrb', hcb', ↓reduceDIte]
        · have hrb' : r.1 - A.dim ⟨i + 1, hi⟩ < B.dim ⟨i + 1, hi⟩ := by omega
          have hcb' : ¬(c.1 - A.dim ⟨i, Nat.lt_of_succ_lt hi⟩ < B.dim ⟨i, Nat.lt_of_succ_lt hi⟩) := by omega
          simp only [hra, hca, hrb, hcb, hrb', hcb', ↓reduceDIte]
        · have hrb' : ¬(r.1 - A.dim ⟨i + 1, hi⟩ < B.dim ⟨i + 1, hi⟩) := by omega
          have hcb' : c.1 - A.dim ⟨i, Nat.lt_of_succ_lt hi⟩ < B.dim ⟨i, Nat.lt_of_succ_lt hi⟩ := by omega
          simp only [hra, hca, hrb, hcb, hrb', hcb', ↓reduceDIte]
        · have hrb' : ¬(r.1 - A.dim ⟨i + 1, hi⟩ < B.dim ⟨i + 1, hi⟩) := by omega
          have hcb' : ¬(c.1 - A.dim ⟨i, Nat.lt_of_succ_lt hi⟩ < B.dim ⟨i, Nat.lt_of_succ_lt hi⟩) := by omega
          simp only [hra, hca, hrb, hcb, hrb', hcb', ↓reduceDIte]
          congr 1; · exact Fin.ext (by dsimp only; omega)
          · exact Fin.ext (by dsimp only; omega)
    · intro x _ hxc; have hne : x.1 ≠ c.1 := fun h => hxc (Fin.ext h); simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro x _ hxr; have hne : r.1 ≠ x.1 := fun h => hxr (Fin.ext h.symm); simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  comm_beta := fun i hi => by
    funext r c; dsimp only [matMul]
    rw [Finset.sum_eq_single ⟨r.1, by have := r.2; simp only [blockDirectSum] at this ⊢; omega⟩,
        Finset.sum_eq_single ⟨c.1, by have := c.2; simp only [blockDirectSum] at this ⊢; omega⟩]
    · dsimp only [blockDirectSum]
      simp only [↓reduceIte, one_mul, mul_one]
      by_cases hra : r.1 < A.dim ⟨i, Nat.lt_of_succ_lt hi⟩ <;> by_cases hca : c.1 < A.dim ⟨i + 1, hi⟩
      · have hrb : r.1 < A.dim ⟨i, Nat.lt_of_succ_lt hi⟩ + B.dim ⟨i, Nat.lt_of_succ_lt hi⟩ := by omega
        have hcb : c.1 < A.dim ⟨i + 1, hi⟩ + B.dim ⟨i + 1, hi⟩ := by omega
        simp only [hra, hca, hrb, hcb, ↓reduceDIte]
      · have hrb : r.1 < A.dim ⟨i, Nat.lt_of_succ_lt hi⟩ + B.dim ⟨i, Nat.lt_of_succ_lt hi⟩ := by omega
        by_cases hcb : c.1 < A.dim ⟨i + 1, hi⟩ + B.dim ⟨i + 1, hi⟩ <;>
          simp only [hra, hca, hrb, hcb, ↓reduceDIte]
      · have hcb : c.1 < A.dim ⟨i + 1, hi⟩ + B.dim ⟨i + 1, hi⟩ := by omega
        by_cases hrb : r.1 < A.dim ⟨i, Nat.lt_of_succ_lt hi⟩ + B.dim ⟨i, Nat.lt_of_succ_lt hi⟩ <;>
          simp only [hra, hca, hrb, hcb, ↓reduceDIte]
      · by_cases hrb : r.1 < A.dim ⟨i, Nat.lt_of_succ_lt hi⟩ + B.dim ⟨i, Nat.lt_of_succ_lt hi⟩ <;>
          by_cases hcb : c.1 < A.dim ⟨i + 1, hi⟩ + B.dim ⟨i + 1, hi⟩
        · have hrb' : r.1 - A.dim ⟨i, Nat.lt_of_succ_lt hi⟩ < B.dim ⟨i, Nat.lt_of_succ_lt hi⟩ := by omega
          have hcb' : c.1 - A.dim ⟨i + 1, hi⟩ < B.dim ⟨i + 1, hi⟩ := by omega
          simp only [hra, hca, hrb, hcb, hrb', hcb', ↓reduceDIte]
        · have hrb' : r.1 - A.dim ⟨i, Nat.lt_of_succ_lt hi⟩ < B.dim ⟨i, Nat.lt_of_succ_lt hi⟩ := by omega
          have hcb' : ¬(c.1 - A.dim ⟨i + 1, hi⟩ < B.dim ⟨i + 1, hi⟩) := by omega
          simp only [hra, hca, hrb, hcb, hrb', hcb', ↓reduceDIte]
        · have hrb' : ¬(r.1 - A.dim ⟨i, Nat.lt_of_succ_lt hi⟩ < B.dim ⟨i, Nat.lt_of_succ_lt hi⟩) := by omega
          have hcb' : c.1 - A.dim ⟨i + 1, hi⟩ < B.dim ⟨i + 1, hi⟩ := by omega
          simp only [hra, hca, hrb, hcb, hrb', hcb', ↓reduceDIte]
        · have hrb' : ¬(r.1 - A.dim ⟨i, Nat.lt_of_succ_lt hi⟩ < B.dim ⟨i, Nat.lt_of_succ_lt hi⟩) := by omega
          have hcb' : ¬(c.1 - A.dim ⟨i + 1, hi⟩ < B.dim ⟨i + 1, hi⟩) := by omega
          simp only [hra, hca, hrb, hcb, hrb', hcb', ↓reduceDIte]
          congr 1; · exact Fin.ext (by dsimp only; omega)
          · exact Fin.ext (by dsimp only; omega)
    · intro x _ hxc; have hne : x.1 ≠ c.1 := fun h => hxc (Fin.ext h); simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro x _ hxr; have hne : r.1 ≠ x.1 := fun h => hxr (Fin.ext h.symm); simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h

private def blockDirectSumList_append {F : Type 0} [Field F] [DecidableEq F] {N : ℕ}
    (L₁ L₂ : List (BlockRep F N)) :
    BlockRepIso (blockDirectSum (blockDirectSumList L₁) (blockDirectSumList L₂))
      (blockDirectSumList (L₁ ++ L₂)) :=
  match L₁ with
  | [] => blockDirectSum_zero_left (blockDirectSumList L₂)
  | M :: Ms =>
    blockRepIso_trans
      (blockDirectSum_assoc M (blockDirectSumList Ms) (blockDirectSumList L₂))
      (blockDirectSum_congr (blockRepIso_refl M) (blockDirectSumList_append Ms L₂))

private def blockZero_of_dim_zero {F : Type 0} [Field F] [DecidableEq F] {N : ℕ}
    (M : BlockRep F N) (h0 : ∀ i : Fin N, M.dim i = 0) :
    BlockRepIso M (blockZero F N) where
  toMat := fun _ r => Fin.elim0 r
  invMat := fun i r => Fin.elim0 (h0 i ▸ r)
  left_inv := fun i => funext fun r => Fin.elim0 (h0 i ▸ r)
  right_inv := fun _ => funext fun r => Fin.elim0 r
  comm_alpha := fun _ _ => funext fun r => Fin.elim0 r
  comm_beta := fun _ _ => funext fun r => Fin.elim0 r

/-! ### Section 1: Part (1) — Indecomposability, Highest Weight, & Pairwise Distinctness -/

private lemma canonRep_hw (F : Type 0) [Field F] (N : ℕ) (m : IndecIdx N) :
    HasHighestWeight (canonRep F N m) (canonHW N m) := by
  cases m with
  | simple k =>
    refine ⟨by simp [canonRep, canonHW], fun j hj => ?_⟩
    have hne : j ≠ k := ne_of_gt hj
    simp [canonRep, hne]
  | zig a b hab =>
    refine ⟨by simp [canonRep, canonHW, le_of_lt hab], fun j hj => ?_⟩
    have hgt : ¬(j.1 ≤ b.1) := by exact not_le.mpr hj
    simp [canonRep, hgt]
  | zag a b hab =>
    refine ⟨by simp [canonRep, canonHW, le_of_lt hab], fun j hj => ?_⟩
    have hgt : ¬(j.1 ≤ b.1) := by exact not_le.mpr hj
    simp [canonRep, hgt]
  | proj p =>
    refine ⟨?_, fun j hj => ?_⟩
    · simp [canonRep, canonHW]
    · have h1 : j.1 ≠ p.1 := by have : p.1 + 1 < j.1 := hj; omega
      have h2 : j.1 ≠ p.1 + 1 := by have : p.1 + 1 < j.1 := hj; omega
      have h3 : j.1 + 1 ≠ p.1 := by have : p.1 + 1 < j.1 := hj; omega
      simp [canonRep, h1, h2, h3]

/-- Helper: an idempotent endomorphism `e` of `M` coming from `M ≅ M₁ ⊕ M₂`. -/
private def projMat {F : Type 0} [Field F] {N : ℕ}
    (M₁ M₂ : BlockRep F N) (i : Fin N) :
    Fin ((blockDirectSum M₁ M₂).dim i) → Fin ((blockDirectSum M₁ M₂).dim i) → F :=
  fun r c => if r = c ∧ r.1 < M₁.dim i then 1 else 0

private def projIdem {F : Type 0} [Field F] [DecidableEq F] {N : ℕ}
    {M M₁ M₂ : BlockRep F N} (iso : BlockRepIso M (blockDirectSum M₁ M₂))
    (i : Fin N) : Fin (M.dim i) → Fin (M.dim i) → F :=
  matMul (iso.invMat i) (matMul (projMat M₁ M₂ i) (iso.toMat i))

private lemma projIdem_sq {F : Type 0} [Field F] [DecidableEq F] {N : ℕ}
    {M M₁ M₂ : BlockRep F N} (iso : BlockRepIso M (blockDirectSum M₁ M₂)) (i : Fin N) :
    matMul (projIdem iso i) (projIdem iso i) = projIdem iso i := by
  have hP2 : matMul (projMat M₁ M₂ i) (projMat M₁ M₂ i) = projMat M₁ M₂ i := by
    funext r c; simp only [matMul, projMat]
    rw [Finset.sum_eq_single r]
    · by_cases hrc : r = c <;> by_cases hr : r.1 < M₁.dim i <;> simp [hrc, hr]
    · intro x _ hxr; simp [Ne.symm hxr]
    · intro h; exact absurd (Finset.mem_univ r) h
  dsimp only [projIdem]
  rw [matMul_assoc (iso.invMat i), ← matMul_assoc (matMul (projMat M₁ M₂ i) (iso.toMat i)),
      matMul_assoc (projMat M₁ M₂ i) (iso.toMat i), iso.right_inv i, matMul_id_right,
      ← matMul_assoc (projMat M₁ M₂ i), hP2]

private lemma projIdem_comm_alpha {F : Type 0} [Field F] [DecidableEq F] {N : ℕ}
    {M M₁ M₂ : BlockRep F N} (iso : BlockRepIso M (blockDirectSum M₁ M₂))
    (i : ℕ) (hi : i + 1 < N) :
    matMul (projIdem iso ⟨i + 1, hi⟩) (M.alpha i hi) =
    matMul (M.alpha i hi) (projIdem iso ⟨i, Nat.lt_of_succ_lt hi⟩) := by
  have hPcomm : matMul (projMat M₁ M₂ ⟨i + 1, hi⟩) ((blockDirectSum M₁ M₂).alpha i hi) =
      matMul ((blockDirectSum M₁ M₂).alpha i hi) (projMat M₁ M₂ ⟨i, Nat.lt_of_succ_lt hi⟩) := by
    funext r c; dsimp only [matMul]
    rw [Finset.sum_eq_single r, Finset.sum_eq_single c]
    · by_cases hr : r.1 < M₁.dim ⟨i + 1, hi⟩ <;> by_cases hc : c.1 < M₁.dim ⟨i, Nat.lt_of_succ_lt hi⟩
      · dsimp only [projMat]; rw [if_pos ⟨rfl, hr⟩, if_pos ⟨rfl, hc⟩, one_mul, mul_one]
      · dsimp only [projMat, blockDirectSum]; simp [hr, hc]
      · dsimp only [projMat, blockDirectSum]; simp [hr, hc]
      · dsimp only [projMat, blockDirectSum]; simp [hr, hc]
    · intro x _ hxc; dsimp only [projMat]; simp [hxc]
    · intro h; exact absurd (Finset.mem_univ c) h
    · intro x _ hxr; dsimp only [projMat]; simp [Ne.symm hxr]
    · intro h; exact absurd (Finset.mem_univ r) h
  dsimp only [projIdem]
  rw [matMul_assoc (iso.invMat ⟨i + 1, hi⟩), matMul_assoc (projMat M₁ M₂ ⟨i + 1, hi⟩), iso.comm_alpha i hi,
      ← matMul_assoc (projMat M₁ M₂ ⟨i + 1, hi⟩), hPcomm, matMul_assoc ((blockDirectSum M₁ M₂).alpha i hi)]
  have hinv := (blockRepIso_symm iso).comm_alpha i hi
  dsimp only [blockRepIso_symm] at hinv
  rw [← matMul_assoc (iso.invMat ⟨i + 1, hi⟩), hinv, matMul_assoc (M.alpha i hi)]

private lemma projIdem_comm_beta {F : Type 0} [Field F] [DecidableEq F] {N : ℕ}
    {M M₁ M₂ : BlockRep F N} (iso : BlockRepIso M (blockDirectSum M₁ M₂))
    (i : ℕ) (hi : i + 1 < N) :
    matMul (projIdem iso ⟨i, Nat.lt_of_succ_lt hi⟩) (M.beta i hi) =
    matMul (M.beta i hi) (projIdem iso ⟨i + 1, hi⟩) := by
  have hPcomm : matMul (projMat M₁ M₂ ⟨i, Nat.lt_of_succ_lt hi⟩) ((blockDirectSum M₁ M₂).beta i hi) =
      matMul ((blockDirectSum M₁ M₂).beta i hi) (projMat M₁ M₂ ⟨i + 1, hi⟩) := by
    funext r c; dsimp only [matMul]
    rw [Finset.sum_eq_single r, Finset.sum_eq_single c]
    · by_cases hr : r.1 < M₁.dim ⟨i, Nat.lt_of_succ_lt hi⟩ <;> by_cases hc : c.1 < M₁.dim ⟨i + 1, hi⟩
      · dsimp only [projMat]; rw [if_pos ⟨rfl, hr⟩, if_pos ⟨rfl, hc⟩, one_mul, mul_one]
      · dsimp only [projMat, blockDirectSum]; simp [hr, hc]
      · dsimp only [projMat, blockDirectSum]; simp [hr, hc]
      · dsimp only [projMat, blockDirectSum]; simp [hr, hc]
    · intro x _ hxc; dsimp only [projMat]; simp [hxc]
    · intro h; exact absurd (Finset.mem_univ c) h
    · intro x _ hxr; dsimp only [projMat]; simp [Ne.symm hxr]
    · intro h; exact absurd (Finset.mem_univ r) h
  dsimp only [projIdem]
  rw [matMul_assoc (iso.invMat ⟨i, Nat.lt_of_succ_lt hi⟩), matMul_assoc (projMat M₁ M₂ ⟨i, Nat.lt_of_succ_lt hi⟩), iso.comm_beta i hi,
      ← matMul_assoc (projMat M₁ M₂ ⟨i, Nat.lt_of_succ_lt hi⟩), hPcomm, matMul_assoc ((blockDirectSum M₁ M₂).beta i hi)]
  have hinv := (blockRepIso_symm iso).comm_beta i hi
  dsimp only [blockRepIso_symm] at hinv
  rw [← matMul_assoc (iso.invMat ⟨i, Nat.lt_of_succ_lt hi⟩), hinv, matMul_assoc (M.beta i hi)]

private lemma projIdem_eq_zero_imp {F : Type 0} [Field F] [DecidableEq F] {N : ℕ}
    {M M₁ M₂ : BlockRep F N} (iso : BlockRepIso M (blockDirectSum M₁ M₂))
    (i : Fin N) (h0 : projIdem iso i = fun _ _ => 0) : M₁.dim i = 0 := by
  by_contra hne
  have hpos : 0 < M₁.dim i := Nat.pos_of_ne_zero hne
  have hP0 : projMat M₁ M₂ i = fun _ _ => 0 := by
    have h1 := congrArg (fun X => matMul (iso.toMat i) (matMul X (iso.invMat i))) h0
    dsimp only [projIdem] at h1
    rw [← matMul_assoc (iso.toMat i), ← matMul_assoc (iso.toMat i), iso.right_inv i, matMul_id_left,
        matMul_assoc (projMat M₁ M₂ i), iso.right_inv i, matMul_id_right,
        matMul_zero_left, matMul_zero_right] at h1
    exact h1
  have h00 := congrFun (congrFun hP0 ⟨0, by dsimp only [blockDirectSum]; omega⟩) ⟨0, by dsimp only [blockDirectSum]; omega⟩
  simp only [projMat, hpos, and_self, ↓reduceIte] at h00
  exact my_zero_ne_one h00.symm

private lemma projIdem_eq_id_imp {F : Type 0} [Field F] [DecidableEq F] {N : ℕ}
    {M M₁ M₂ : BlockRep F N} (iso : BlockRepIso M (blockDirectSum M₁ M₂))
    (i : Fin N) (h1 : projIdem iso i = matId) : M₂.dim i = 0 := by
  by_contra hne
  have hpos : 0 < M₂.dim i := Nat.pos_of_ne_zero hne
  have hPid : projMat M₁ M₂ i = matId := by
    have h2 := congrArg (fun X => matMul (iso.toMat i) (matMul X (iso.invMat i))) h1
    dsimp only [projIdem] at h2
    rw [← matMul_assoc (iso.toMat i), ← matMul_assoc (iso.toMat i), iso.right_inv i, matMul_id_left,
        matMul_assoc (projMat M₁ M₂ i), iso.right_inv i, matMul_id_right,
        matMul_id_left, iso.right_inv i] at h2
    exact h2
  have hxx := congrFun (congrFun hPid ⟨M₁.dim i, by dsimp only [blockDirectSum]; omega⟩) ⟨M₁.dim i, by dsimp only [blockDirectSum]; omega⟩
  simp only [projMat, matId, lt_irrefl, and_false, ↓reduceIte] at hxx
  exact my_zero_ne_one hxx

private lemma field_idem {F : Type 0} [Field F] {c : F} (hc : c * c = c) : c = 0 ∨ c = 1 := by
  by_cases h0 : c = 0
  · exact Or.inl h0
  · exact Or.inr (my_mul_left_cancel h0 (by rw [hc, mul_one]))

private lemma canonRep_indec (F : Type 0) [Field F] [DecidableEq F] (N : ℕ) (m : IndecIdx N) :
    IsIndecomposable (canonRep F N m) := by
  refine ⟨⟨canonHW N m, (canonRep_hw F N m).1⟩, ?_⟩
  rintro M₁ M₂ ⟨iso⟩
  cases m with
  | simple k =>
    have hd : (canonRep F N (.simple k)).dim k = 1 := by simp [canonRep]
    let z : Fin ((canonRep F N (.simple k)).dim k) := ⟨0, by omega⟩
    have hsq : projIdem iso k z z * projIdem iso k z z = projIdem iso k z z := by
      have h := congrFun (congrFun (projIdem_sq iso k) z) z
      simp only [matMul] at h
      have hsum : ∀ {d : ℕ} (hd1 : d = 1) (f : Fin d → F), (∑ x : Fin d, f x) = f ⟨0, by omega⟩ := by
        rintro _ rfl f; exact Fin.sum_univ_one f
      rw [hsum hd] at h
      exact h
    rcases field_idem hsq with hc0 | hc1
    · left; intro j
      apply projIdem_eq_zero_imp iso j
      funext r c
      by_cases hjk : j = k
      · subst hjk
        have hr : r = z := Fin.ext (by have := r.2; omega)
        have hc : c = z := Fin.ext (by have := c.2; omega)
        rw [hr, hc, hc0]
      · have hj0 : (canonRep F N (.simple k)).dim j = 0 := by simp [canonRep, hjk]
        exact Fin.elim0 (hj0 ▸ r)
    · right; intro j
      apply projIdem_eq_id_imp iso j
      funext r c
      by_cases hjk : j = k
      · subst hjk
        have hr : r = z := Fin.ext (by have := r.2; omega)
        have hc : c = z := Fin.ext (by have := c.2; omega)
        rw [hr, hc, hc1]; simp [matId]
      · have hj0 : (canonRep F N (.simple k)).dim j = 0 := by simp [canonRep, hjk]
        exact Fin.elim0 (hj0 ▸ r)
  | zig a b hab =>
    have hsum1 : ∀ {d : ℕ} (hd1 : d = 1) (f : Fin d → F), (∑ x : Fin d, f x) = f ⟨0, by omega⟩ := by
      rintro _ rfl f; exact Fin.sum_univ_one f
    have hda : (canonRep F N (.zig a b hab)).dim a = 1 := by simp [canonRep, le_of_lt hab]
    let c0 : F := projIdem iso a ⟨0, by omega⟩ ⟨0, by omega⟩
    have hsq : c0 * c0 = c0 := by
      have h := congrFun (congrFun (projIdem_sq iso a) ⟨0, by omega⟩) ⟨0, by omega⟩
      simp only [matMul] at h; rw [hsum1 hda] at h; exact h
    have hconst : ∀ (j : ℕ) (hjN : j < N) (hja : a.1 ≤ j) (hjb : j ≤ b.1)
        (hd : 0 < (canonRep F N (.zig a b hab)).dim ⟨j, hjN⟩),
        projIdem iso ⟨j, hjN⟩ ⟨0, hd⟩ ⟨0, hd⟩ = c0 := by
      intro j
      induction j with
      | zero =>
        intro hjN hja _ hd
        have ha0 : a = ⟨0, hjN⟩ := Fin.ext (show a.1 = 0 by omega)
        subst ha0; rfl
      | succ j ih =>
        intro hjN hja hjb hd
        by_cases hjeq : a.1 = j + 1
        · have haeq : a = ⟨j + 1, hjN⟩ := Fin.ext hjeq
          subst haeq; rfl
        · have hj1 : a.1 ≤ j ∧ j ≤ b.1 := by omega
          have hdj : (canonRep F N (.zig a b hab)).dim ⟨j, by omega⟩ = 1 := by simp [canonRep, hj1]
          have hdj1 : (canonRep F N (.zig a b hab)).dim ⟨j + 1, hjN⟩ = 1 := by simp [canonRep, hja, hjb]
          have hprev := ih (by omega) hj1.1 hj1.2 (by omega)
          by_cases hpar : j % 2 = 0
          · have hcomm := congrFun (congrFun (projIdem_comm_alpha iso j hjN)
              ⟨0, by omega⟩) ⟨0, by omega⟩
            simp only [matMul] at hcomm
            rw [hsum1 hdj1, hsum1 hdj] at hcomm
            simp only [canonRep, hpar, ↓reduceIte, mul_one, one_mul] at hcomm
            exact hcomm.trans hprev
          · have hpar1 : j % 2 = 1 := by omega
            have hcomm := congrFun (congrFun (projIdem_comm_beta iso j hjN)
              ⟨0, by omega⟩) ⟨0, by omega⟩
            simp only [matMul] at hcomm
            rw [hsum1 hdj, hsum1 hdj1] at hcomm
            simp only [canonRep, hpar1, ↓reduceIte, mul_one, one_mul] at hcomm
            exact hcomm.symm.trans hprev
    rcases field_idem hsq with hc0 | hc1
    · left; intro j
      apply projIdem_eq_zero_imp iso j
      funext r c
      by_cases hj : a.1 ≤ j.1 ∧ j.1 ≤ b.1
      · have hdj : (canonRep F N (.zig a b hab)).dim j = 1 := by simp [canonRep, hj]
        have hr : r = ⟨0, by omega⟩ := Fin.ext (by have := r.2; omega)
        have hc : c = ⟨0, by omega⟩ := Fin.ext (by have := c.2; omega)
        rw [hr, hc, hconst j.1 j.2 hj.1 hj.2 (by rw [show (⟨j.1, j.2⟩ : Fin N) = j from rfl]; omega), hc0]
      · have hj0 : (canonRep F N (.zig a b hab)).dim j = 0 := by
          dsimp only [canonRep]; rw [if_neg hj]
        exact Fin.elim0 (hj0 ▸ r)
    · right; intro j
      apply projIdem_eq_id_imp iso j
      funext r c
      by_cases hj : a.1 ≤ j.1 ∧ j.1 ≤ b.1
      · have hdj : (canonRep F N (.zig a b hab)).dim j = 1 := by simp [canonRep, hj]
        have hr : r = ⟨0, by omega⟩ := Fin.ext (by have := r.2; omega)
        have hc : c = ⟨0, by omega⟩ := Fin.ext (by have := c.2; omega)
        rw [hr, hc, hconst j.1 j.2 hj.1 hj.2 (by rw [show (⟨j.1, j.2⟩ : Fin N) = j from rfl]; omega), hc1]; simp [matId]
      · have hj0 : (canonRep F N (.zig a b hab)).dim j = 0 := by
          dsimp only [canonRep]; rw [if_neg hj]
        exact Fin.elim0 (hj0 ▸ r)
  | zag a b hab =>
    have hsum1 : ∀ {d : ℕ} (hd1 : d = 1) (f : Fin d → F), (∑ x : Fin d, f x) = f ⟨0, by omega⟩ := by
      rintro _ rfl f; exact Fin.sum_univ_one f
    have hda : (canonRep F N (.zag a b hab)).dim a = 1 := by simp [canonRep, le_of_lt hab]
    let c0 : F := projIdem iso a ⟨0, by omega⟩ ⟨0, by omega⟩
    have hsq : c0 * c0 = c0 := by
      have h := congrFun (congrFun (projIdem_sq iso a) ⟨0, by omega⟩) ⟨0, by omega⟩
      simp only [matMul] at h; rw [hsum1 hda] at h; exact h
    have hconst : ∀ (j : ℕ) (hjN : j < N) (hja : a.1 ≤ j) (hjb : j ≤ b.1)
        (hd : 0 < (canonRep F N (.zag a b hab)).dim ⟨j, hjN⟩),
        projIdem iso ⟨j, hjN⟩ ⟨0, hd⟩ ⟨0, hd⟩ = c0 := by
      intro j
      induction j with
      | zero =>
        intro hjN hja _ hd
        have ha0 : a = ⟨0, hjN⟩ := Fin.ext (show a.1 = 0 by omega)
        subst ha0; rfl
      | succ j ih =>
        intro hjN hja hjb hd
        by_cases hjeq : a.1 = j + 1
        · have haeq : a = ⟨j + 1, hjN⟩ := Fin.ext hjeq
          subst haeq; rfl
        · have hj1 : a.1 ≤ j ∧ j ≤ b.1 := by omega
          have hdj : (canonRep F N (.zag a b hab)).dim ⟨j, by omega⟩ = 1 := by simp [canonRep, hj1]
          have hdj1 : (canonRep F N (.zag a b hab)).dim ⟨j + 1, hjN⟩ = 1 := by simp [canonRep, hja, hjb]
          have hprev := ih (by omega) hj1.1 hj1.2 (by omega)
          by_cases hpar : j % 2 = 1
          · have hcomm := congrFun (congrFun (projIdem_comm_alpha iso j hjN)
              ⟨0, by omega⟩) ⟨0, by omega⟩
            simp only [matMul] at hcomm
            rw [hsum1 hdj1, hsum1 hdj] at hcomm
            simp only [canonRep, hpar, ↓reduceIte, mul_one, one_mul] at hcomm
            exact hcomm.trans hprev
          · have hpar0 : j % 2 = 0 := by omega
            have hcomm := congrFun (congrFun (projIdem_comm_beta iso j hjN)
              ⟨0, by omega⟩) ⟨0, by omega⟩
            simp only [matMul] at hcomm
            rw [hsum1 hdj, hsum1 hdj1] at hcomm
            simp only [canonRep, hpar0, ↓reduceIte, mul_one, one_mul] at hcomm
            exact hcomm.symm.trans hprev
    rcases field_idem hsq with hc0 | hc1
    · left; intro j
      apply projIdem_eq_zero_imp iso j
      funext r c
      by_cases hj : a.1 ≤ j.1 ∧ j.1 ≤ b.1
      · have hdj : (canonRep F N (.zag a b hab)).dim j = 1 := by simp [canonRep, hj]
        have hr : r = ⟨0, by omega⟩ := Fin.ext (by have := r.2; omega)
        have hc : c = ⟨0, by omega⟩ := Fin.ext (by have := c.2; omega)
        rw [hr, hc, hconst j.1 j.2 hj.1 hj.2 (by rw [show (⟨j.1, j.2⟩ : Fin N) = j from rfl]; omega), hc0]
      · have hj0 : (canonRep F N (.zag a b hab)).dim j = 0 := by
          dsimp only [canonRep]; rw [if_neg hj]
        exact Fin.elim0 (hj0 ▸ r)
    · right; intro j
      apply projIdem_eq_id_imp iso j
      funext r c
      by_cases hj : a.1 ≤ j.1 ∧ j.1 ≤ b.1
      · have hdj : (canonRep F N (.zag a b hab)).dim j = 1 := by simp [canonRep, hj]
        have hr : r = ⟨0, by omega⟩ := Fin.ext (by have := r.2; omega)
        have hc : c = ⟨0, by omega⟩ := Fin.ext (by have := c.2; omega)
        rw [hr, hc, hconst j.1 j.2 hj.1 hj.2 (by rw [show (⟨j.1, j.2⟩ : Fin N) = j from rfl]; omega), hc1]; simp [matId]
      · have hj0 : (canonRep F N (.zag a b hab)).dim j = 0 := by
          dsimp only [canonRep]; rw [if_neg hj]
        exact Fin.elim0 (hj0 ▸ r)
  | proj p =>
    have hp1 : p.1 + 1 < N := by omega
    have hsum1 : ∀ {d : ℕ} (hd1 : d = 1) (f : Fin d → F), (∑ x : Fin d, f x) = f ⟨0, by omega⟩ := by
      rintro _ rfl f; exact Fin.sum_univ_one f
    have hsum2 : ∀ {d : ℕ} (hd2 : d = 2) (f : Fin d → F),
        (∑ x : Fin d, f x) = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
      rintro _ rfl f; exact Fin.sum_univ_two f
    have hdp : (canonRep F N (.proj p)).dim ⟨p.1, by omega⟩ = 2 := by simp [canonRep]
    have hdp1 : (canonRep F N (.proj p)).dim ⟨p.1 + 1, hp1⟩ = 1 := by
      simp [canonRep]
    let e := projIdem iso ⟨p.1, by omega⟩
    let c0 : F := projIdem iso ⟨p.1 + 1, hp1⟩ ⟨0, by omega⟩ ⟨0, by omega⟩
    have hc_sq : c0 * c0 = c0 := by
      have h := congrFun (congrFun (projIdem_sq iso ⟨p.1 + 1, hp1⟩) ⟨0, by omega⟩) ⟨0, by omega⟩
      simp only [matMul] at h; rw [hsum1 hdp1] at h; exact h
    -- From comm_alpha at p: e 0 0 = c0 and e 0 1 = 0
    have he00 : e ⟨0, by omega⟩ ⟨0, by omega⟩ = c0 := by
      have h := congrFun (congrFun (projIdem_comm_alpha iso p.1 hp1) ⟨0, by omega⟩) ⟨0, by omega⟩
      simp only [matMul] at h
      rw [hsum1 hdp1, hsum2 hdp] at h
      simp [canonRep] at h
      exact h.symm
    have he01 : e ⟨0, by omega⟩ ⟨1, by omega⟩ = 0 := by
      have h := congrFun (congrFun (projIdem_comm_alpha iso p.1 hp1) ⟨0, by omega⟩) ⟨1, by omega⟩
      simp only [matMul] at h
      rw [hsum1 hdp1, hsum2 hdp] at h
      simp [canonRep] at h
      exact h.symm
    -- From comm_beta at p: e 1 1 = c0
    have he11 : e ⟨1, by omega⟩ ⟨1, by omega⟩ = c0 := by
      have h := congrFun (congrFun (projIdem_comm_beta iso p.1 hp1) ⟨1, by omega⟩) ⟨0, by omega⟩
      simp only [matMul] at h
      rw [hsum2 hdp, hsum1 hdp1] at h
      simp [canonRep] at h
      exact h
    -- From e * e = e at (1, 0): e 1 0 * c0 + c0 * e 1 0 = e 1 0
    have he10_eq : e ⟨1, by omega⟩ ⟨0, by omega⟩ * c0 + c0 * e ⟨1, by omega⟩ ⟨0, by omega⟩ =
        e ⟨1, by omega⟩ ⟨0, by omega⟩ := by
      have h := congrFun (congrFun (projIdem_sq iso ⟨p.1, by omega⟩) ⟨1, by omega⟩) ⟨0, by omega⟩
      simp only [matMul] at h
      rw [hsum2 hdp] at h
      change e ⟨1, by omega⟩ ⟨0, by omega⟩ * e ⟨0, by omega⟩ ⟨0, by omega⟩ +
          e ⟨1, by omega⟩ ⟨1, by omega⟩ * e ⟨1, by omega⟩ ⟨0, by omega⟩ =
          e ⟨1, by omega⟩ ⟨0, by omega⟩ at h
      rw [he00, he11] at h
      exact h
    have he10 : e ⟨1, by omega⟩ ⟨0, by omega⟩ = 0 := by
      rcases field_idem hc_sq with hc0 | hc1
      · rw [hc0, mul_zero, zero_mul, add_zero] at he10_eq; exact he10_eq.symm
      · rw [hc1, mul_one, one_mul] at he10_eq
        have h2 := congrArg (fun x => x - e ⟨1, by omega⟩ ⟨0, by omega⟩) he10_eq
        rw [add_sub_cancel_right, sub_self] at h2; exact h2
    -- If p.1 > 0, projIdem at p.1 - 1 also equals c0
    have hprev : ∀ (q : ℕ) (hqN : q < N) (hq : q + 1 = p.1)
        (hdq0 : 0 < (canonRep F N (.proj p)).dim ⟨q, hqN⟩),
        projIdem iso ⟨q, hqN⟩ ⟨0, hdq0⟩ ⟨0, hdq0⟩ = c0 := by
      intro q hqN hq hdq0
      have hne1 : q ≠ p.1 := by omega
      have hdq : (canonRep F N (.proj p)).dim ⟨q, hqN⟩ = 1 := by simp [canonRep, hne1, hq]
      have hdp' : (canonRep F N (.proj p)).dim ⟨q + 1, by omega⟩ = 2 := by simp [canonRep, hq]
      have h := congrFun (congrFun (projIdem_comm_beta iso q (by omega))
        ⟨0, by omega⟩) ⟨0, by omega⟩
      simp only [matMul] at h
      rw [hsum1 hdq, hsum2 hdp'] at h
      simp [canonRep, hne1, hq] at h
      have he00' : projIdem iso ⟨q + 1, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩ = c0 := by
        have hfin : (⟨q + 1, by omega⟩ : Fin N) = ⟨p.1, by omega⟩ := Fin.ext hq
        have hgen : ∀ (k : Fin N) (hk : k = ⟨p.1, by omega⟩) (h2 : (canonRep F N (.proj p)).dim k = 2),
            projIdem iso k ⟨0, by omega⟩ ⟨0, by omega⟩ = c0 := by
          rintro k rfl _; exact he00
        exact hgen ⟨q + 1, by omega⟩ hfin hdp'
      exact h.trans he00'
    rcases field_idem hc_sq with hc0 | hc1
    · left; intro j
      apply projIdem_eq_zero_imp iso j
      funext r c
      by_cases hj1 : j.1 = p.1
      · have hjeq : j = ⟨p.1, by omega⟩ := Fin.ext hj1
        revert r c; rw [hjeq]; intro r c
        have hr : r = ⟨0, by omega⟩ ∨ r = ⟨1, by omega⟩ := by
          have hr2 : r.1 < 2 := hdp ▸ r.2
          rcases (by omega : r.1 = 0 ∨ r.1 = 1) with h0 | h1
          · exact Or.inl (Fin.ext h0)
          · exact Or.inr (Fin.ext h1)
        have hc : c = ⟨0, by omega⟩ ∨ c = ⟨1, by omega⟩ := by
          have hc2 : c.1 < 2 := hdp ▸ c.2
          rcases (by omega : c.1 = 0 ∨ c.1 = 1) with h0 | h1
          · exact Or.inl (Fin.ext h0)
          · exact Or.inr (Fin.ext h1)
        rcases hr with rfl | rfl <;> rcases hc with rfl | rfl
        · exact he00.trans hc0
        · exact he01
        · exact he10
        · exact he11.trans hc0
      · by_cases hj2 : j.1 = p.1 + 1
        · have hjeq : j = ⟨p.1 + 1, hp1⟩ := Fin.ext hj2
          revert r c; rw [hjeq]; intro r c
          have hr : r = ⟨0, by omega⟩ := Fin.ext (by have := r.2; omega)
          have hc : c = ⟨0, by omega⟩ := Fin.ext (by have := c.2; omega)
          rw [hr, hc]; exact hc0
        · by_cases hj3 : j.1 + 1 = p.1
          · have hdj : (canonRep F N (.proj p)).dim j = 1 := by simp [canonRep, hj1, hj3]
            have hr : r = ⟨0, by omega⟩ := Fin.ext (by have := r.2; omega)
            have hc : c = ⟨0, by omega⟩ := Fin.ext (by have := c.2; omega)
            rw [hr, hc]; exact (hprev j.1 j.2 hj3 (by rw [show (⟨j.1, j.2⟩ : Fin N) = j from rfl]; omega)).trans hc0
          · have hj0 : (canonRep F N (.proj p)).dim j = 0 := by simp [canonRep, hj1, hj2, hj3]
            exact Fin.elim0 (hj0 ▸ r)
    · right; intro j
      apply projIdem_eq_id_imp iso j
      funext r c
      by_cases hj1 : j.1 = p.1
      · have hjeq : j = ⟨p.1, by omega⟩ := Fin.ext hj1
        revert r c; rw [hjeq]; intro r c
        have hr : r = ⟨0, by omega⟩ ∨ r = ⟨1, by omega⟩ := by
          have hr2 : r.1 < 2 := hdp ▸ r.2
          rcases (by omega : r.1 = 0 ∨ r.1 = 1) with h0 | h1
          · exact Or.inl (Fin.ext h0)
          · exact Or.inr (Fin.ext h1)
        have hc : c = ⟨0, by omega⟩ ∨ c = ⟨1, by omega⟩ := by
          have hc2 : c.1 < 2 := hdp ▸ c.2
          rcases (by omega : c.1 = 0 ∨ c.1 = 1) with h0 | h1
          · exact Or.inl (Fin.ext h0)
          · exact Or.inr (Fin.ext h1)
        rcases hr with rfl | rfl <;> rcases hc with rfl | rfl
        · change e _ _ = _; rw [he00, hc1]; simp [matId]
        · change e _ _ = _; rw [he01]; simp [matId]
        · change e _ _ = _; rw [he10]; simp [matId]
        · change e _ _ = _; rw [he11, hc1]; simp [matId]
      · by_cases hj2 : j.1 = p.1 + 1
        · have hjeq : j = ⟨p.1 + 1, hp1⟩ := Fin.ext hj2
          revert r c; rw [hjeq]; intro r c
          have hr : r = ⟨0, by omega⟩ := Fin.ext (by have := r.2; omega)
          have hc : c = ⟨0, by omega⟩ := Fin.ext (by have := c.2; omega)
          rw [hr, hc]; simp [matId, c0, hc1]
        · by_cases hj3 : j.1 + 1 = p.1
          · have hdj : (canonRep F N (.proj p)).dim j = 1 := by simp [canonRep, hj1, hj3]
            have hr : r = ⟨0, by omega⟩ := Fin.ext (by have := r.2; omega)
            have hc : c = ⟨0, by omega⟩ := Fin.ext (by have := c.2; omega)
            rw [hr, hc, hprev j.1 j.2 hj3, hc1]; simp [matId]
          · have hj0 : (canonRep F N (.proj p)).dim j = 0 := by simp [canonRep, hj1, hj2, hj3]
            exact Fin.elim0 (hj0 ▸ r)

private lemma zig_not_iso_zag (F : Type 0) [Field F] [DecidableEq F] (N : ℕ)
    (a₁ b₁ a₂ b₂ : Fin N) (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂)
    (iso : BlockRepIso (canonRep F N (.zig a₁ b₁ hab₁)) (canonRep F N (.zag a₂ b₂ hab₂))) : False := by
  have hdim : ∀ j : Fin N, (canonRep F N (.zig a₁ b₁ hab₁)).dim j =
      (canonRep F N (.zag a₂ b₂ hab₂)).dim j := blockRepIso_dim_eq iso
  have hsum1 : ∀ {d : ℕ} (hd1 : d = 1) (f : Fin d → F), (∑ x : Fin d, f x) = f ⟨0, by omega⟩ := by
    rintro _ rfl f; exact Fin.sum_univ_one f
  have hmem : ∀ j : Fin N, (a₁.1 ≤ j.1 ∧ j.1 ≤ b₁.1) ↔ (a₂.1 ≤ j.1 ∧ j.1 ≤ b₂.1) := by
    intro j; have h := hdim j; dsimp only [canonRep] at h
    by_cases h1 : a₁.1 ≤ j.1 ∧ j.1 ≤ b₁.1 <;> by_cases h2 : a₂.1 ≤ j.1 ∧ j.1 ≤ b₂.1
    · exact ⟨fun _ => h2, fun _ => h1⟩
    · rw [if_pos h1, if_neg h2] at h; omega
    · rw [if_neg h1, if_pos h2] at h; omega
    · exact ⟨fun x => absurd x h1, fun x => absurd x h2⟩
  have haeq : a₁ = a₂ := Fin.ext (by
    have h1 := (hmem a₁).mp ⟨le_rfl, le_of_lt hab₁⟩
    have h2 := (hmem a₂).mpr ⟨le_rfl, le_of_lt hab₂⟩
    omega)
  have hbeq : b₁ = b₂ := Fin.ext (by
    have h1 := (hmem b₁).mp ⟨le_of_lt hab₁, le_rfl⟩
    have h2 := (hmem b₂).mpr ⟨le_of_lt hab₂, le_rfl⟩
    omega)
  subst haeq; subst hbeq
  have ha1N : a₁.1 + 1 < N := by omega
  have hle : a₁.1 + 1 ≤ b₁.1 := hab₁
  have hda : (canonRep F N (.zig a₁ b₁ hab₁)).dim ⟨a₁.1, Nat.lt_of_succ_lt ha1N⟩ = 1 := by
    dsimp only [canonRep]; rw [if_pos ⟨le_rfl, le_of_lt hab₁⟩]
  have hda1 : (canonRep F N (.zig a₁ b₁ hab₁)).dim ⟨a₁.1 + 1, ha1N⟩ = 1 := by
    dsimp only [canonRep]; rw [if_pos ⟨by omega, hle⟩]
  have hda' : (canonRep F N (.zag a₁ b₁ hab₂)).dim ⟨a₁.1, Nat.lt_of_succ_lt ha1N⟩ = 1 := by
    dsimp only [canonRep]; rw [if_pos ⟨le_rfl, le_of_lt hab₁⟩]
  have hda1' : (canonRep F N (.zag a₁ b₁ hab₂)).dim ⟨a₁.1 + 1, ha1N⟩ = 1 := by
    dsimp only [canonRep]; rw [if_pos ⟨by omega, hle⟩]
  by_cases hpar : a₁.1 % 2 = 0
  · have hca := congrFun (congrFun (iso.comm_alpha a₁.1 ha1N) ⟨0, by omega⟩) ⟨0, by omega⟩
    simp only [matMul] at hca
    rw [hsum1 hda1, hsum1 hda'] at hca
    have h1 : (canonRep F N (.zig a₁ b₁ hab₁)).alpha a₁.1 ha1N ⟨0, by omega⟩ ⟨0, by omega⟩ = 1 := by
      dsimp only [canonRep]; rw [if_pos hpar]
    have h0 : (canonRep F N (.zag a₁ b₁ hab₂)).alpha a₁.1 ha1N ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 := by
      dsimp only [canonRep]; rw [if_neg (by omega : ¬(a₁.1 % 2 = 1))]
    rw [h1, h0, mul_one, zero_mul] at hca
    have hinv := congrFun (congrFun (iso.right_inv ⟨a₁.1 + 1, ha1N⟩) ⟨0, by omega⟩) ⟨0, by omega⟩
    simp only [matMul, matId, ↓reduceIte] at hinv
    rw [hsum1 hda1, hca, zero_mul] at hinv
    exact my_zero_ne_one hinv
  · have hpar1 : a₁.1 % 2 = 1 := by omega
    have hcb := congrFun (congrFun (iso.comm_beta a₁.1 ha1N) ⟨0, by omega⟩) ⟨0, by omega⟩
    simp only [matMul] at hcb
    rw [hsum1 hda, hsum1 hda1'] at hcb
    have h1 : (canonRep F N (.zig a₁ b₁ hab₁)).beta a₁.1 ha1N ⟨0, by omega⟩ ⟨0, by omega⟩ = 1 := by
      dsimp only [canonRep]; rw [if_pos hpar1]
    have h0 : (canonRep F N (.zag a₁ b₁ hab₂)).beta a₁.1 ha1N ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 := by
      dsimp only [canonRep]; rw [if_neg (by omega : ¬(a₁.1 % 2 = 0))]
    rw [h1, h0, mul_one, zero_mul] at hcb
    have hinv := congrFun (congrFun (iso.right_inv ⟨a₁.1, Nat.lt_of_succ_lt ha1N⟩) ⟨0, by omega⟩) ⟨0, by omega⟩
    simp only [matMul, matId, ↓reduceIte] at hinv
    rw [hsum1 hda, hcb, zero_mul] at hinv
    exact my_zero_ne_one hinv

private lemma canonRep_inj (F : Type 0) [Field F] [DecidableEq F] (N : ℕ)
    (m₁ m₂ : IndecIdx N) (h : Nonempty (BlockRepIso (canonRep F N m₁) (canonRep F N m₂))) :
    m₁ = m₂ := by
  rcases h with ⟨iso⟩
  have hdim : ∀ j : Fin N, (canonRep F N m₁).dim j = (canonRep F N m₂).dim j :=
    blockRepIso_dim_eq iso
  have hIntervalEq : ∀ (a₁ b₁ a₂ b₂ : Fin N), a₁ < b₁ → a₂ < b₂ →
      (∀ j : Fin N, (if a₁.1 ≤ j.1 ∧ j.1 ≤ b₁.1 then 1 else 0) =
        (if a₂.1 ≤ j.1 ∧ j.1 ≤ b₂.1 then 1 else 0)) → a₁ = a₂ ∧ b₁ = b₂ := by
    intro a₁ b₁ a₂ b₂ hab₁ hab₂ hd
    have hmem : ∀ j : Fin N, (a₁.1 ≤ j.1 ∧ j.1 ≤ b₁.1) ↔ (a₂.1 ≤ j.1 ∧ j.1 ≤ b₂.1) := by
      intro j; have hj := hd j
      by_cases h1 : a₁.1 ≤ j.1 ∧ j.1 ≤ b₁.1 <;> by_cases h2 : a₂.1 ≤ j.1 ∧ j.1 ≤ b₂.1
      · exact ⟨fun _ => h2, fun _ => h1⟩
      · rw [if_pos h1, if_neg h2] at hj; omega
      · rw [if_neg h1, if_pos h2] at hj; omega
      · exact ⟨fun x => absurd x h1, fun x => absurd x h2⟩
    refine ⟨Fin.ext ?_, Fin.ext ?_⟩
    · have h1 := (hmem a₁).mp ⟨le_rfl, le_of_lt hab₁⟩
      have h2 := (hmem a₂).mpr ⟨le_rfl, le_of_lt hab₂⟩; omega
    · have h1 := (hmem b₁).mp ⟨le_of_lt hab₁, le_rfl⟩
      have h2 := (hmem b₂).mpr ⟨le_of_lt hab₂, le_rfl⟩; omega
  have hSimpNeInt : ∀ (k a b : Fin N), a < b →
      (∀ j : Fin N, (if j = k then 1 else 0) = (if a.1 ≤ j.1 ∧ j.1 ≤ b.1 then 1 else 0)) → False := by
    intro k a b hab hd
    have ha := hd a; have hb := hd b
    have hra : (if a.1 ≤ a.1 ∧ a.1 ≤ b.1 then 1 else 0) = 1 := if_pos ⟨le_rfl, le_of_lt hab⟩
    have hrb : (if a.1 ≤ b.1 ∧ b.1 ≤ b.1 then 1 else 0) = 1 := if_pos ⟨le_of_lt hab, le_rfl⟩
    rw [hra] at ha; rw [hrb] at hb
    by_cases h1 : a = k
    · have h2 : b ≠ k := ne_of_gt (h1 ▸ hab); rw [if_neg h2] at hb; omega
    · rw [if_neg h1] at ha; omega
  cases m₁ with
  | simple k₁ =>
    cases m₂ with
    | simple k₂ =>
      have hk := hdim k₁; dsimp only [canonRep] at hk; rw [if_pos rfl] at hk
      by_cases heq : k₁ = k₂; · rw [heq]
      · rw [if_neg heq] at hk; omega
    | zig a₂ b₂ hab₂ => exact absurd (hSimpNeInt k₁ a₂ b₂ hab₂ hdim) id
    | zag a₂ b₂ hab₂ => exact absurd (hSimpNeInt k₁ a₂ b₂ hab₂ hdim) id
    | proj p₂ =>
      have hp := hdim ⟨p₂.1, by omega⟩; dsimp only [canonRep] at hp; rw [if_pos rfl] at hp
      (split_ifs at hp; all_goals omega)
  | zig a₁ b₁ hab₁ =>
    cases m₂ with
    | simple k₂ => exact absurd (hSimpNeInt k₂ a₁ b₁ hab₁ (fun j => (hdim j).symm)) id
    | zig a₂ b₂ hab₂ =>
      rcases hIntervalEq a₁ b₁ a₂ b₂ hab₁ hab₂ hdim with ⟨rfl, rfl⟩; rfl
    | zag a₂ b₂ hab₂ => exact absurd (zig_not_iso_zag F N a₁ b₁ a₂ b₂ hab₁ hab₂ iso) id
    | proj p₂ =>
      have hp := hdim ⟨p₂.1, by omega⟩; dsimp only [canonRep] at hp; rw [if_pos rfl] at hp
      (split_ifs at hp; all_goals omega)
  | zag a₁ b₁ hab₁ =>
    cases m₂ with
    | simple k₂ => exact absurd (hSimpNeInt k₂ a₁ b₁ hab₁ (fun j => (hdim j).symm)) id
    | zig a₂ b₂ hab₂ =>
      exact absurd (zig_not_iso_zag F N a₂ b₂ a₁ b₁ hab₂ hab₁ (blockRepIso_symm iso)) id
    | zag a₂ b₂ hab₂ =>
      rcases hIntervalEq a₁ b₁ a₂ b₂ hab₁ hab₂ hdim with ⟨rfl, rfl⟩; rfl
    | proj p₂ =>
      have hp := hdim ⟨p₂.1, by omega⟩; dsimp only [canonRep] at hp; rw [if_pos rfl] at hp
      (split_ifs at hp; all_goals omega)
  | proj p₁ =>
    cases m₂ with
    | simple k₂ =>
      have hp := hdim ⟨p₁.1, by omega⟩; dsimp only [canonRep] at hp; rw [if_pos rfl] at hp
      (split_ifs at hp; all_goals omega)
    | zig a₂ b₂ hab₂ =>
      have hp := hdim ⟨p₁.1, by omega⟩; dsimp only [canonRep] at hp; rw [if_pos rfl] at hp
      (split_ifs at hp; all_goals omega)
    | zag a₂ b₂ hab₂ =>
      have hp := hdim ⟨p₁.1, by omega⟩; dsimp only [canonRep] at hp; rw [if_pos rfl] at hp
      (split_ifs at hp; all_goals omega)
    | proj p₂ =>
      have hp := hdim ⟨p₁.1, by omega⟩; dsimp only [canonRep] at hp; rw [if_pos rfl] at hp
      by_cases heq : p₁.1 = p₂.1
      · exact congrArg IndecIdx.proj (Fin.ext heq)
      · rw [if_neg heq] at hp; (split_ifs at hp; all_goals omega)

/-! ### Section 2: Parts (3) & (4) — Exact Combinatorial Enumeration -/

private def hwFinset (N : ℕ) (k : Fin N) : Finset (IndecIdx N) :=
  let sSimp : Finset (IndecIdx N) := {.simple k}
  let sZig : Finset (IndecIdx N) :=
    (Finset.univ : Finset (Fin k.1)).image (fun a => IndecIdx.zig ⟨a.1, by omega⟩ k a.2)
  let sZag : Finset (IndecIdx N) :=
    (Finset.univ : Finset (Fin k.1)).image (fun a => IndecIdx.zag ⟨a.1, by omega⟩ k a.2)
  let sProj : Finset (IndecIdx N) :=
    if hk : 0 < k.1 then {.proj ⟨k.1 - 1, by omega⟩} else ∅
  sSimp ∪ sZig ∪ sZag ∪ sProj

private lemma mem_hwFinset (N : ℕ) (k : Fin N) (m : IndecIdx N) :
    m ∈ hwFinset N k ↔ canonHW N m = k := by
  unfold hwFinset
  simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro (((rfl | ⟨a, rfl⟩) | ⟨a, rfl⟩) | hproj)
    · rfl
    · rfl
    · rfl
    · split_ifs at hproj with hk
      · rw [Finset.mem_singleton] at hproj; subst hproj; exact Fin.ext (by simp [canonHW]; omega)
      · simp at hproj
  · intro h
    cases m with
    | simple k' =>
      dsimp only [canonHW] at h; subst h; left; left; left; rfl
    | zig a b hab =>
      dsimp only [canonHW] at h; subst h
      left; left; right; exact ⟨⟨a.1, hab⟩, rfl⟩
    | zag a b hab =>
      dsimp only [canonHW] at h; subst h
      left; right; exact ⟨⟨a.1, hab⟩, rfl⟩
    | proj p =>
      dsimp only [canonHW] at h
      have hk : 0 < k.1 := by have := congrArg Fin.val h; dsimp only at this; omega
      right; simp only [hk, ↓reduceDIte, Finset.mem_singleton]
      exact congrArg IndecIdx.proj (Fin.ext (by have := congrArg Fin.val h; dsimp only at this ⊢; omega))

private lemma card_hwFinset (N : ℕ) (k : Fin N) :
    (hwFinset N k).card = if k.1 = 0 then 1 else 2 * k.1 + 2 := by
  unfold hwFinset
  set sSimp : Finset (IndecIdx N) := {.simple k}
  set sZig : Finset (IndecIdx N) :=
    (Finset.univ : Finset (Fin k.1)).image (fun a => IndecIdx.zig ⟨a.1, by omega⟩ k a.2)
  set sZag : Finset (IndecIdx N) :=
    (Finset.univ : Finset (Fin k.1)).image (fun a => IndecIdx.zag ⟨a.1, by omega⟩ k a.2)
  set sProj : Finset (IndecIdx N) :=
    if hk : 0 < k.1 then {.proj ⟨k.1 - 1, by omega⟩} else ∅
  have hcZig : sZig.card = k.1 := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro a₁ a₂ h
      injection h with h1 _
      exact Fin.ext (congrArg (Fin.val : Fin N → ℕ) h1)
  have hcZag : sZag.card = k.1 := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro a₁ a₂ h
      injection h with h1 _
      exact Fin.ext (congrArg (Fin.val : Fin N → ℕ) h1)
  have hd1 : Disjoint sSimp sZig := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [sSimp, Finset.mem_singleton] at hx1; subst hx1
    simp only [sZig, Finset.mem_image] at hx2
    rcases hx2 with ⟨_, _, h⟩; cases h
  have hd2 : Disjoint (sSimp ∪ sZig) sZag := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [sZag, Finset.mem_image] at hx2
    rcases hx2 with ⟨_, _, rfl⟩
    simp only [Finset.mem_union, sSimp, sZig, Finset.mem_singleton, Finset.mem_image] at hx1
    rcases hx1 with h | ⟨_, _, h⟩ <;> cases h
  have hd3 : Disjoint (sSimp ∪ sZig ∪ sZag) sProj := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    have hpx : ∃ p, x = .proj p := by
      dsimp only [sProj] at hx2; split_ifs at hx2 with hk
      · rw [Finset.mem_singleton] at hx2; exact ⟨_, hx2⟩
      · simp at hx2
    rcases hpx with ⟨p, rfl⟩
    simp only [Finset.mem_union, sSimp, sZig, sZag, Finset.mem_singleton, Finset.mem_image] at hx1
    rcases hx1 with (h | ⟨_, _, h⟩) | ⟨_, _, h⟩ <;> cases h
  rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
      Finset.card_union_of_disjoint hd1, hcZig, hcZag]
  have hcSimp : sSimp.card = 1 := Finset.card_singleton _
  rw [hcSimp]
  by_cases hk0 : k.1 = 0
  · simp [sProj, hk0]
  · have hkpos : 0 < k.1 := by omega
    simp only [sProj, hkpos, ↓reduceDIte, Finset.card_singleton, hk0, ↓reduceIte]
    omega

private lemma part3_counts (N : ℕ) (hN : 1 ≤ N) :
    (∀ k : Fin N, ∃ s : Finset (IndecIdx N),
      (∀ m : IndecIdx N, m ∈ s ↔ canonHW N m = k) ∧
      s.card = if k.1 = 0 then 1 else 2 * k.1 + 2) ∧
    (∃ s : Finset (IndecIdx N),
      (∀ m : IndecIdx N, m ∈ s) ∧ s.card = N ^ 2 + N - 1) := by
  refine ⟨fun k => ⟨hwFinset N k, mem_hwFinset N k, card_hwFinset N k⟩, ?_⟩
  refine ⟨Finset.univ.biUnion (hwFinset N), ?_, ?_⟩
  · intro m
    rw [Finset.mem_biUnion]
    exact ⟨canonHW N m, Finset.mem_univ _, (mem_hwFinset N (canonHW N m) m).mpr rfl⟩
  · rw [Finset.card_biUnion]
    · simp_rw [card_hwFinset]
      have hsum : ∀ M : ℕ, 1 ≤ M →
          (∑ k : Fin M, if k.1 = 0 then 1 else 2 * k.1 + 2) = M ^ 2 + M - 1 := by
        intro M hM
        induction M with
        | zero => omega
        | succ M ih =>
          cases M with
          | zero => simp
          | succ M' =>
            rw [Fin.sum_univ_castSucc]
            have hprev := ih (by omega)
            simp only [Fin.val_castSucc, Fin.val_last] at hprev ⊢
            rw [hprev]
            have hne : M' + 1 ≠ 0 := by omega
            simp only [hne, ↓reduceIte]
            have hsq1 : (M' + 1) ^ 2 = M' * M' + 2 * M' + 1 := by
              rw [Nat.pow_two]; simp [Nat.mul_add, Nat.add_mul]; omega
            have hsq2 : (M' + 1 + 1) ^ 2 = M' * M' + 4 * M' + 4 := by
              rw [Nat.pow_two]; simp [Nat.mul_add, Nat.add_mul]; omega
            rw [hsq1, hsq2]; omega
      exact hsum N hN
    · intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro m hm1 hm2
      rw [mem_hwFinset] at hm1 hm2
      exact hne (hm1.symm.trans hm2)

private lemma part4_root_of_unity :
    (∀ (ℓ lam : ℕ), 2 ≤ ℓ →
      (lam % ℓ = ℓ - 1 → indecCount ℓ lam = 1) ∧
      (lam % ℓ ≠ ℓ - 1 → ∀ N : ℕ, (hN : lam / ℓ < N) →
        ∃ s : Finset (IndecIdx N),
          (∀ m : IndecIdx N, m ∈ s ↔ canonHW N m = ⟨lam / ℓ, hN⟩) ∧
          s.card = indecCount ℓ lam)) ∧
    (List.range 12).map (indecCount 3) = [1, 1, 1, 4, 4, 1, 6, 6, 1, 8, 8, 1] := by
  refine ⟨fun ℓ lam _ => ⟨fun hst => by simp [indecCount, hst], fun hnst N hN => ?_⟩, by decide⟩
  refine ⟨hwFinset N ⟨lam / ℓ, hN⟩, mem_hwFinset N ⟨lam / ℓ, hN⟩, ?_⟩
  rw [card_hwFinset]
  simp [indecCount, hnst]


/-! ### Section 3: Part (2) — Complete Constructive Decomposition -/

/-! #### 3A. Constructive Linear Algebra: Retraction & Kernel Splitting -/

private lemma exists_fin_of_not_forall {n : ℕ} {P : Fin n → Prop} [DecidablePred P]
    (h : ¬ ∀ i : Fin n, ¬ P i) : ∃ i : Fin n, P i := by
  induction n with
  | zero => exact absurd (fun i => Fin.elim0 i) h
  | succ n ih =>
    by_cases h0 : P ⟨0, Nat.zero_lt_succ n⟩
    · exact ⟨⟨0, Nat.zero_lt_succ n⟩, h0⟩
    · have hrest : ¬ ∀ i : Fin n, ¬ P i.succ := by
        intro hall; apply h; intro i
        refine Fin.cases ?_ ?_ i
        · exact h0
        · exact hall
      rcases ih hrest with ⟨i, hi⟩
      exact ⟨i.succ, hi⟩

private lemma fin_forall_exists {N : ℕ} {α : Fin N → Type 0} {P : ∀ i : Fin N, α i → Prop}
    (h : ∀ i : Fin N, ∃ x : α i, P i x) : ∃ f : ∀ i : Fin N, α i, ∀ i : Fin N, P i (f i) := by
  induction N with
  | zero => exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ N ih =>
    rcases h ⟨0, Nat.zero_lt_succ N⟩ with ⟨x0, hx0⟩
    rcases ih (α := fun i => α i.succ) (P := fun i x => P i.succ x) (fun i => h i.succ) with ⟨f, hf⟩
    refine ⟨fun i => Fin.cases x0 f i, fun i => ?_⟩
    exact Fin.cases hx0 hf i

private lemma fin_le_sum {n : ℕ} (f : Fin n → ℕ) (i : Fin n) : f i ≤ ∑ j : Fin n, f j := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    refine Fin.cases ?_ ?_ i
    · exact Nat.le_add_right _ _
    · intro j; exact Nat.le_trans (ih (fun k => f k.succ) j) (Nat.le_add_left _ _)

private lemma split_retract_one {F : Type 0} [Field F] [DecidableEq F] {m : ℕ}
    (u w : Fin m → F) (hwu : (∑ x : Fin m, w x * u x) = 1) :
    1 ≤ m ∧
    ∃ (K : Fin m → Fin (m - 1) → F) (Q : Fin (m - 1) → Fin m → F),
      (∀ j : Fin (m - 1), (∑ x : Fin m, w x * K x j) = 0) ∧
      (∀ j : Fin (m - 1), (∑ x : Fin m, Q j x * u x) = 0) ∧
      matMul Q K = matId ∧
      (∀ r c : Fin m, u r * w c + matMul K Q r c = matId r c) := by
  have hm : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    subst hm0
    simp at hwu
  cases m with
  | zero => omega
  | succ n =>
    refine ⟨hm, ?_⟩
    have hex : ∃ p : Fin (n + 1), u p ≠ 0 := by
      apply exists_fin_of_not_forall
      intro hall
      have h0 : (∑ x : Fin (n + 1), w x * u x) = 0 := by
        apply Finset.sum_eq_zero; intro x _
        have hx : u x = 0 := by
          by_contra hne; exact hall x hne
        rw [hx, mul_zero]
      rw [h0] at hwu; exact my_zero_ne_one hwu
    rcases hex with ⟨p, hup⟩
    let K : Fin (n + 1) → Fin n → F :=
      fun r j => (if r = p.succAbove j then 1 else 0) - u r * w (p.succAbove j)
    let Q : Fin n → Fin (n + 1) → F :=
      fun j c => (if p.succAbove j = c then 1 else 0) - u (p.succAbove j) * (u p)⁻¹ * (if c = p then 1 else 0)
    refine ⟨K, Q, ?_, ?_, ?_, ?_⟩
    · intro j
      dsimp only [K]
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      have h1 : (∑ x : Fin (n + 1), w x * if x = p.succAbove j then (1 : F) else 0) = w (p.succAbove j) := by
        rw [Finset.sum_eq_single (p.succAbove j)]
        · simp
        · intro x _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have h2 : (∑ x : Fin (n + 1), w x * (u x * w (p.succAbove j))) = w (p.succAbove j) := by
        calc (∑ x : Fin (n + 1), w x * (u x * w (p.succAbove j)))
            = (∑ x : Fin (n + 1), (w x * u x) * w (p.succAbove j)) := by
              congr 1; funext x; rw [mul_assoc]
          _ = (∑ x : Fin (n + 1), w x * u x) * w (p.succAbove j) := (Finset.sum_mul ..).symm
          _ = w (p.succAbove j) := by rw [hwu, one_mul]
      rw [h1, h2, sub_self]
    · intro j
      dsimp only [Q]
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      have h1 : (∑ x : Fin (n + 1), (if p.succAbove j = x then (1 : F) else 0) * u x) = u (p.succAbove j) := by
        rw [Finset.sum_eq_single (p.succAbove j)]
        · simp
        · intro x _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have h2 : (∑ x : Fin (n + 1), u (p.succAbove j) * (u p)⁻¹ * (if x = p then (1 : F) else 0) * u x) =
          u (p.succAbove j) := by
        rw [Finset.sum_eq_single p]
        · simp only [↓reduceIte, mul_one, mul_assoc, inv_mul_cancel₀ hup]
        · intro x _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h1, h2, sub_self]
    · funext j k; dsimp only [matMul, matId]
      have hQu : (∑ x : Fin (n + 1), Q j x * u x) = 0 := by
        dsimp only [Q]
        simp_rw [sub_mul, Finset.sum_sub_distrib]
        have h1 : (∑ x : Fin (n + 1), (if p.succAbove j = x then (1 : F) else 0) * u x) = u (p.succAbove j) := by
          rw [Finset.sum_eq_single (p.succAbove j)]
          · simp
          · intro x _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        have h2 : (∑ x : Fin (n + 1), u (p.succAbove j) * (u p)⁻¹ * (if x = p then (1 : F) else 0) * u x) =
            u (p.succAbove j) := by
          rw [Finset.sum_eq_single p]
          · simp only [↓reduceIte, mul_one, mul_assoc, inv_mul_cancel₀ hup]
          · intro x _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [h1, h2, sub_self]
      have hstep : (∑ x : Fin (n + 1), Q j x * K x k) =
          (∑ x : Fin (n + 1), Q j x * if x = p.succAbove k then 1 else 0) -
          (∑ x : Fin (n + 1), Q j x * u x) * w (p.succAbove k) := by
        dsimp only [K]
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        congr 1
        rw [Finset.sum_mul]
        congr 1; funext x; rw [mul_assoc]
      rw [hstep, hQu, zero_mul, sub_zero]
      rw [Finset.sum_eq_single (p.succAbove k)]
      · dsimp only [Q]
        have hne : p.succAbove k ≠ p := Fin.succAbove_ne p k
        simp only [hne, ↓reduceIte, mul_zero, sub_zero, mul_one]
        by_cases hjk : j = k
        · subst hjk; simp
        · have hne2 : p.succAbove j ≠ p.succAbove k := fun h => hjk (Fin.succAbove_right_injective h)
          simp [hne2, hjk]
      · intro x _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro r c; dsimp only [matMul, matId]
      by_cases hcp : c = p
      · rw [hcp]
        have hsum : (∑ x : Fin n, K r x * Q x p) =
            -(∑ x : Fin n, K r x * u (p.succAbove x)) * (u p)⁻¹ := by
          have hterm : ∀ x : Fin n, K r x * Q x p = -(K r x * u (p.succAbove x)) * (u p)⁻¹ := by
            intro x; dsimp only [Q]
            have hne : p.succAbove x ≠ p := Fin.succAbove_ne p x
            simp only [hne, ↓reduceIte, mul_one, zero_sub, mul_neg, neg_mul, mul_assoc]
          calc (∑ x : Fin n, K r x * Q x p)
              = ∑ x : Fin n, -(K r x * u (p.succAbove x)) * (u p)⁻¹ := Finset.sum_congr rfl (fun x _ => hterm x)
            _ = -(∑ x : Fin n, K r x * u (p.succAbove x)) * (u p)⁻¹ := by
                rw [← Finset.sum_mul, Finset.sum_neg_distrib]
        change u r * w p + (∑ x : Fin n, K r x * Q x p) = _
        rw [hsum]
        have hKu : (∑ x : Fin n, K r x * u (p.succAbove x)) =
            (∑ x : Fin n, (if r = p.succAbove x then (1 : F) else 0) * u (p.succAbove x)) -
            u r * (∑ x : Fin n, w (p.succAbove x) * u (p.succAbove x)) := by
          dsimp only [K]
          simp_rw [sub_mul, Finset.sum_sub_distrib]
          congr 1
          rw [Finset.mul_sum]
          congr 1; funext x; rw [mul_assoc]
        rw [hKu]
        have hwsum : (∑ x : Fin n, w (p.succAbove x) * u (p.succAbove x)) = 1 - w p * u p := by
          have htot := Fin.sum_univ_succAbove (fun x => w x * u x) p
          rw [hwu] at htot
          have hsub := congrArg (fun z => z - w p * u p) htot
          simp only [add_sub_cancel_left] at hsub
          exact hsub.symm
        have hrsum : (∑ x : Fin n, (if r = p.succAbove x then (1 : F) else 0) * u (p.succAbove x)) =
            if r = p then 0 else u r := by
          by_cases hrp : r = p
          · rw [hrp, if_pos rfl]
            apply Finset.sum_eq_zero; intro x _
            have hne : p ≠ p.succAbove x := (Fin.succAbove_ne p x).symm
            simp [hne]
          · rw [if_neg hrp]
            obtain ⟨j0, hj0⟩ := Fin.exists_succAbove_eq hrp
            rw [Finset.sum_eq_single j0]
            · rw [hj0]; simp
            · intro x _ hne
              have hne2 : r ≠ p.succAbove x := by
                rw [← hj0]; exact fun h => hne (Fin.succAbove_right_injective h).symm
              simp [hne2]
            · intro h; exact absurd (Finset.mem_univ _) h
        rw [hwsum, hrsum]
        by_cases hrp : r = p
        · rw [hrp]
          simp only [↓reduceIte, zero_sub, neg_neg, mul_sub, mul_one]
          have h1 : u p * (w p * u p) * (u p)⁻¹ = u p * w p := by
            rw [mul_assoc, mul_assoc, mul_inv_cancel₀ hup, mul_one]
          rw [sub_mul, mul_inv_cancel₀ hup, h1]
          rw [add_sub_cancel]
        · simp only [hrp, ↓reduceIte]
          have hsimp : u r - u r * (1 - w p * u p) = u r * w p * u p := by
            rw [mul_sub, mul_one, sub_sub_cancel, mul_assoc]
          rw [hsimp, neg_mul, mul_assoc, mul_inv_cancel₀ hup, mul_one, add_neg_cancel]
      · obtain ⟨j0, hj0⟩ := Fin.exists_succAbove_eq hcp
        change u r * w c + (∑ x : Fin n, K r x * Q x c) = if r = c then 1 else 0
        rw [Finset.sum_eq_single j0]
        · dsimp only [Q, K]
          rw [hj0]
          simp only [hcp, ↓reduceIte, mul_zero, sub_zero, mul_one]
          rw [add_sub_cancel]
        · intro x _ hne
          dsimp only [Q]
          have hne2 : p.succAbove x ≠ c := by
            rw [← hj0]; exact fun h => hne (Fin.succAbove_right_injective h)
          simp [hne2, hcp]
        · intro h; exact absurd (Finset.mem_univ _) h

private lemma split_retract {F : Type 0} [Field F] [DecidableEq F] :
    ∀ (d m : ℕ) (inc : Fin m → Fin d → F) (ret : Fin d → Fin m → F),
      matMul ret inc = matId →
      d ≤ m ∧
      ∃ (K : Fin m → Fin (m - d) → F) (Q : Fin (m - d) → Fin m → F),
        matMul ret K = (fun _ _ => 0) ∧
        matMul Q inc = (fun _ _ => 0) ∧
        matMul Q K = matId ∧
        (∀ r c : Fin m, matMul inc ret r c + matMul K Q r c = matId r c) := by
  intro d
  induction d with
  | zero =>
    intro m inc ret _
    refine ⟨Nat.zero_le m, matId, matId, ?_, ?_, matMul_id_left _, ?_⟩
    · funext r; exact Fin.elim0 r
    · funext _ c; exact Fin.elim0 c
    · intro r c
      have h0 : matMul inc ret r c = 0 := by simp [matMul]
      rw [h0, zero_add, matMul_id_left]
  | succ d ih =>
    intro m inc ret hri
    let u : Fin m → F := fun r => inc r ⟨0, Nat.zero_lt_succ d⟩
    let w : Fin m → F := fun c => ret ⟨0, Nat.zero_lt_succ d⟩ c
    have hwu : (∑ x : Fin m, w x * u x) = 1 := by
      have h00 := congrFun (congrFun hri ⟨0, Nat.zero_lt_succ d⟩) ⟨0, Nat.zero_lt_succ d⟩
      simpa [matMul, matId, u, w] using h00
    rcases split_retract_one u w hwu with ⟨hm1, K₁, Q₁, hwK₁, hQ₁u, hQ₁K₁, hsum₁⟩
    let incT : Fin m → Fin d → F := fun r j => inc r j.succ
    let retT : Fin d → Fin m → F := fun i c => ret i.succ c
    have hretTu : ∀ i : Fin d, (∑ x : Fin m, retT i x * u x) = 0 := by
      intro i
      have h := congrFun (congrFun hri i.succ) ⟨0, Nat.zero_lt_succ d⟩
      have hne : i.succ ≠ ⟨0, Nat.zero_lt_succ d⟩ := Fin.succ_ne_zero i
      simpa [matMul, matId, hne, retT, u] using h
    have hwincT : ∀ j : Fin d, (∑ x : Fin m, w x * incT x j) = 0 := by
      intro j
      have h := congrFun (congrFun hri ⟨0, Nat.zero_lt_succ d⟩) j.succ
      have hne : (0 : Fin (d + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
      simpa [matMul, matId, hne, w, incT] using h
    have hretTincT : matMul retT incT = matId := by
      funext i j
      have h := congrFun (congrFun hri i.succ) j.succ
      simpa [matMul, matId, retT, incT, Fin.succ_inj] using h
    let inc' : Fin (m - 1) → Fin d → F := matMul Q₁ incT
    let ret' : Fin d → Fin (m - 1) → F := matMul retT K₁
    have hri' : matMul ret' inc' = matId := by
      funext i j
      dsimp only [ret', inc']
      rw [matMul_assoc retT, ← matMul_assoc K₁]
      have hKQ : ∀ r c : Fin m, matMul K₁ Q₁ r c = matId r c - u r * w c := by
        intro r c; exact eq_sub_of_add_eq' (hsum₁ r c)
      have hmid : matMul (matMul K₁ Q₁) incT = incT := by
        funext r c
        change (∑ x : Fin m, matMul K₁ Q₁ r x * incT x c) = incT r c
        simp_rw [hKQ, sub_mul, Finset.sum_sub_distrib]
        have h1 : (∑ x : Fin m, matId r x * incT x c) = incT r c := by
          have := congrFun (congrFun (matMul_id_left incT) r) c; exact this
        have h2 : (∑ x : Fin m, u r * w x * incT x c) = 0 := by
          calc (∑ x : Fin m, u r * w x * incT x c)
              = u r * (∑ x : Fin m, w x * incT x c) := by
                rw [Finset.mul_sum]; congr 1; funext x; rw [mul_assoc]
            _ = 0 := by rw [hwincT c, mul_zero]
        rw [h1, h2, sub_zero]
      rw [hmid]; exact congrFun (congrFun hretTincT i) j
    rcases ih (m - 1) inc' ret' hri' with ⟨hdm1, K₂, Q₂, hret'K₂, hQ₂inc', hQ₂K₂, hsum₂⟩
    have hdm : d + 1 ≤ m := by omega
    have hsub : m - 1 - d = m - (d + 1) := by omega
    let K : Fin m → Fin (m - (d + 1)) → F := fun r j => matMul K₁ K₂ r ⟨j.1, by omega⟩
    let Q : Fin (m - (d + 1)) → Fin m → F := fun j c => matMul Q₂ Q₁ ⟨j.1, by omega⟩ c
    refine ⟨hdm, K, Q, ?_, ?_, ?_, ?_⟩
    · funext i j
      refine Fin.cases ?_ ?_ i
      · dsimp only [matMul, K]
        calc (∑ x : Fin m, ret ⟨0, Nat.zero_lt_succ d⟩ x * ∑ y : Fin (m - 1), K₁ x y * K₂ y ⟨j.1, by omega⟩)
            = ∑ y : Fin (m - 1), (∑ x : Fin m, w x * K₁ x y) * K₂ y ⟨j.1, by omega⟩ := by
              simp_rw [Finset.mul_sum, Finset.sum_mul]
              rw [Finset.sum_comm]
              congr 1; funext y; congr 1; funext x; rw [mul_assoc]
          _ = 0 := by simp_rw [hwK₁, zero_mul, Finset.sum_const_zero]
      · intro i'
        have h := congrFun (congrFun hret'K₂ i') ⟨j.1, by omega⟩
        dsimp only [ret'] at h
        rw [matMul_assoc] at h
        exact h
    · funext j i
      refine Fin.cases ?_ ?_ i
      · dsimp only [matMul, Q]
        calc (∑ x : Fin m, (∑ y : Fin (m - 1), Q₂ ⟨j.1, by omega⟩ y * Q₁ y x) * inc x ⟨0, Nat.zero_lt_succ d⟩)
            = ∑ y : Fin (m - 1), Q₂ ⟨j.1, by omega⟩ y * (∑ x : Fin m, Q₁ y x * u x) := by
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              congr 1; funext y; congr 1; funext x; rw [mul_assoc]
          _ = 0 := by simp_rw [hQ₁u, mul_zero, Finset.sum_const_zero]
      · intro i'
        have h := congrFun (congrFun hQ₂inc' ⟨j.1, by omega⟩) i'
        dsimp only [inc'] at h
        rw [← matMul_assoc] at h
        exact h
    · funext r c
      have h : matMul Q K r c = matMul Q₂ (matMul (matMul Q₁ K₁) K₂) ⟨r.1, by omega⟩ ⟨c.1, by omega⟩ := by
        change matMul (matMul Q₂ Q₁) (matMul K₁ K₂) ⟨r.1, by omega⟩ ⟨c.1, by omega⟩ = _
        rw [matMul_assoc Q₂, ← matMul_assoc Q₁]
      rw [h, hQ₁K₁, matMul_id_left, hQ₂K₂]
      simp [matId, Fin.ext_iff]
    · intro r c
      have hinc_ret : matMul inc ret r c = u r * w c + matMul incT retT r c := by
        dsimp only [matMul]; rw [Fin.sum_univ_succ]; rfl
      have hKQ : matMul K Q r c = matMul K₁ (matMul (matMul K₂ Q₂) Q₁) r c := by
        dsimp only [K, Q, matMul]
        have hreindex : (∑ x : Fin (m - (d + 1)),
            (∑ y : Fin (m - 1), K₁ r y * K₂ y ⟨x.1, by omega⟩) *
            (∑ z : Fin (m - 1), Q₂ ⟨x.1, by omega⟩ z * Q₁ z c)) =
          (∑ x : Fin (m - 1 - d),
            (∑ y : Fin (m - 1), K₁ r y * K₂ y x) *
            (∑ z : Fin (m - 1), Q₂ x z * Q₁ z c)) := by
          refine Finset.sum_bij (fun x _ => ⟨x.1, by omega⟩) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
          · intro x₁ _ x₂ _ heq; exact Fin.ext (congrArg (Fin.val : Fin (m - 1 - d) → ℕ) heq)
          · intro y _; exact ⟨⟨y.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
          · intro _ _; rfl
        rw [hreindex]
        calc (∑ x : Fin (m - 1 - d), (∑ y : Fin (m - 1), K₁ r y * K₂ y x) * (∑ z : Fin (m - 1), Q₂ x z * Q₁ z c))
            = ∑ y : Fin (m - 1), K₁ r y * (∑ z : Fin (m - 1), (∑ x : Fin (m - 1 - d), K₂ y x * Q₂ x z) * Q₁ z c) := by
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              congr 1; funext y
              rw [Finset.sum_comm]
              congr 1; funext z
              congr 1; funext x; rw [mul_assoc, mul_assoc]
          _ = matMul K₁ (matMul (matMul K₂ Q₂) Q₁) r c := rfl
      have hK₂Q₂ : ∀ y z : Fin (m - 1), matMul K₂ Q₂ y z = matId y z - matMul inc' ret' y z := by
        intro y z; exact eq_sub_of_add_eq' (hsum₂ y z)
      have hKQ_eval : matMul K₁ (matMul (matMul K₂ Q₂) Q₁) r c =
          matMul K₁ Q₁ r c - matMul incT retT r c := by
        have hsplit : matMul (matMul K₂ Q₂) Q₁ = fun y c => Q₁ y c - matMul (matMul inc' ret') Q₁ y c := by
          funext y z
          change (∑ x : Fin (m - 1), matMul K₂ Q₂ y x * Q₁ x z) = _
          simp_rw [hK₂Q₂, sub_mul, Finset.sum_sub_distrib]
          congr 1
          exact congrFun (congrFun (matMul_id_left Q₁) y) z
        have hstep1 : matMul K₁ (matMul (matMul K₂ Q₂) Q₁) r c =
            matMul K₁ Q₁ r c - matMul K₁ (matMul (matMul inc' ret') Q₁) r c := by
          change (∑ x : Fin (m - 1), K₁ r x * matMul (matMul K₂ Q₂) Q₁ x c) = _
          rw [hsplit]
          simp_rw [mul_sub, Finset.sum_sub_distrib]; rfl
        rw [hstep1]
        congr 1
        -- Show K₁ * (inc' * ret' * Q₁) = incT * retT
        have h1 : matMul K₁ (matMul (matMul inc' ret') Q₁) =
            matMul (matMul (matMul K₁ Q₁) incT) (matMul retT (matMul K₁ Q₁)) := by
          dsimp only [inc', ret']
          calc matMul K₁ (matMul (matMul (matMul Q₁ incT) (matMul retT K₁)) Q₁)
              = matMul K₁ (matMul (matMul Q₁ incT) (matMul (matMul retT K₁) Q₁)) := by rw [matMul_assoc (matMul Q₁ incT)]
            _ = matMul (matMul K₁ (matMul Q₁ incT)) (matMul (matMul retT K₁) Q₁) := (matMul_assoc _ _ _).symm
            _ = matMul (matMul (matMul K₁ Q₁) incT) (matMul retT (matMul K₁ Q₁)) := by rw [← matMul_assoc K₁, matMul_assoc retT]
        have h2 : matMul (matMul K₁ Q₁) incT = incT := by
          funext r' c'
          change (∑ x : Fin m, matMul K₁ Q₁ r' x * incT x c') = incT r' c'
          have hKQ1 : ∀ a b : Fin m, matMul K₁ Q₁ a b = matId a b - u a * w b :=
            fun a b => eq_sub_of_add_eq' (hsum₁ a b)
          simp_rw [hKQ1, sub_mul, Finset.sum_sub_distrib]
          have ha : (∑ x : Fin m, matId r' x * incT x c') = incT r' c' :=
            congrFun (congrFun (matMul_id_left incT) r') c'
          have hb : (∑ x : Fin m, u r' * w x * incT x c') = 0 := by
            calc (∑ x : Fin m, u r' * w x * incT x c')
                = u r' * (∑ x : Fin m, w x * incT x c') := by
                  rw [Finset.mul_sum]; congr 1; funext x; rw [mul_assoc]
              _ = 0 := by rw [hwincT c', mul_zero]
          rw [ha, hb, sub_zero]
        have h3 : matMul retT (matMul K₁ Q₁) = retT := by
          funext r' c'
          change (∑ x : Fin m, retT r' x * matMul K₁ Q₁ x c') = retT r' c'
          have hKQ1 : ∀ a b : Fin m, matMul K₁ Q₁ a b = matId a b - u a * w b :=
            fun a b => eq_sub_of_add_eq' (hsum₁ a b)
          simp_rw [hKQ1, mul_sub, Finset.sum_sub_distrib]
          have ha : (∑ x : Fin m, retT r' x * matId x c') = retT r' c' :=
            congrFun (congrFun (matMul_id_right retT) r') c'
          have hb : (∑ x : Fin m, retT r' x * (u x * w c')) = 0 := by
            calc (∑ x : Fin m, retT r' x * (u x * w c'))
                = (∑ x : Fin m, retT r' x * u x) * w c' := by
                  rw [Finset.sum_mul]; congr 1; funext x; rw [mul_assoc]
              _ = 0 := by rw [hretTu r', zero_mul]
          rw [ha, hb, sub_zero]
        rw [h1, h2, h3]
      rw [hinc_ret, hKQ, hKQ_eval]
      have := hsum₁ r c
      calc u r * w c + matMul incT retT r c + (matMul K₁ Q₁ r c - matMul incT retT r c)
          = u r * w c + (matMul incT retT r c + (matMul K₁ Q₁ r c - matMul incT retT r c)) := by rw [add_assoc]
        _ = u r * w c + matMul K₁ Q₁ r c := by rw [add_sub_cancel]
        _ = matId r c := this

private lemma blockRep_split_retract {F : Type 0} [Field F] [DecidableEq F] {N : ℕ}
    (M₁ M : BlockRep F N)
    (inc : ∀ i : Fin N, Fin (M.dim i) → Fin (M₁.dim i) → F)
    (ret : ∀ i : Fin N, Fin (M₁.dim i) → Fin (M.dim i) → F)
    (hri : ∀ i : Fin N, matMul (ret i) (inc i) = matId)
    (hinc_a : ∀ (i : ℕ) (hi : i + 1 < N),
      matMul (M.alpha i hi) (inc ⟨i, Nat.lt_of_succ_lt hi⟩) =
      matMul (inc ⟨i + 1, hi⟩) (M₁.alpha i hi))
    (hinc_b : ∀ (i : ℕ) (hi : i + 1 < N),
      matMul (M.beta i hi) (inc ⟨i + 1, hi⟩) =
      matMul (inc ⟨i, Nat.lt_of_succ_lt hi⟩) (M₁.beta i hi))
    (hret_a : ∀ (i : ℕ) (hi : i + 1 < N),
      matMul (ret ⟨i + 1, hi⟩) (M.alpha i hi) =
      matMul (M₁.alpha i hi) (ret ⟨i, Nat.lt_of_succ_lt hi⟩))
    (hret_b : ∀ (i : ℕ) (hi : i + 1 < N),
      matMul (ret ⟨i, Nat.lt_of_succ_lt hi⟩) (M.beta i hi) =
      matMul (M₁.beta i hi) (ret ⟨i + 1, hi⟩)) :
    ∃ M₂ : BlockRep F N,
      (∀ i : Fin N, M₂.dim i = M.dim i - M₁.dim i) ∧
      Nonempty (BlockRepIso M (blockDirectSum M₁ M₂)) := by
  have hsplit : ∀ i : Fin N,
      ∃ p : (Fin (M.dim i) → Fin (M.dim i - M₁.dim i) → F) ×
            (Fin (M.dim i - M₁.dim i) → Fin (M.dim i) → F),
        M₁.dim i ≤ M.dim i ∧
        matMul (ret i) p.1 = (fun _ _ => 0) ∧
        matMul p.2 (inc i) = (fun _ _ => 0) ∧
        matMul p.2 p.1 = matId ∧
        (∀ r c : Fin (M.dim i), matMul (inc i) (ret i) r c + matMul p.1 p.2 r c = matId r c) := by
    intro i
    rcases split_retract (M₁.dim i) (M.dim i) (inc i) (ret i) (hri i) with ⟨hle, K, Q, h1, h2, h3, h4⟩
    exact ⟨⟨K, Q⟩, hle, h1, h2, h3, h4⟩
  rcases fin_forall_exists hsplit with ⟨KQ, hKQ⟩
  let K := fun i => (KQ i).1
  let Q := fun i => (KQ i).2
  have hle : ∀ i, M₁.dim i ≤ M.dim i := fun i => (hKQ i).1
  have hretK : ∀ i, matMul (ret i) (K i) = fun _ _ => 0 := fun i => (hKQ i).2.1
  have hQinc : ∀ i, matMul (Q i) (inc i) = fun _ _ => 0 := fun i => (hKQ i).2.2.1
  have hQK : ∀ i, matMul (Q i) (K i) = matId := fun i => (hKQ i).2.2.2.1
  have hsum : ∀ i r c, matMul (inc i) (ret i) r c + matMul (K i) (Q i) r c = matId r c :=
    fun i => (hKQ i).2.2.2.2
  have hKQ_sub : ∀ i r c, matMul (K i) (Q i) r c = matId r c - matMul (inc i) (ret i) r c :=
    fun i r c => eq_sub_of_add_eq' (hsum i r c)
  have hQaK : ∀ (i : ℕ) (hi : i + 1 < N),
      matMul (matMul (Q ⟨i + 1, hi⟩) (M.alpha i hi)) (matMul (K ⟨i, Nat.lt_of_succ_lt hi⟩) (Q ⟨i, Nat.lt_of_succ_lt hi⟩)) =
      matMul (Q ⟨i + 1, hi⟩) (M.alpha i hi) := by
    intro i hi; funext r c
    change (∑ x : Fin (M.dim ⟨i, Nat.lt_of_succ_lt hi⟩),
        matMul (Q ⟨i + 1, hi⟩) (M.alpha i hi) r x * matMul (K ⟨i, Nat.lt_of_succ_lt hi⟩) (Q ⟨i, Nat.lt_of_succ_lt hi⟩) x c) = _
    simp_rw [hKQ_sub, mul_sub, Finset.sum_sub_distrib]
    have h1 : (∑ x : Fin (M.dim ⟨i, Nat.lt_of_succ_lt hi⟩),
        matMul (Q ⟨i + 1, hi⟩) (M.alpha i hi) r x * matId x c) =
        matMul (Q ⟨i + 1, hi⟩) (M.alpha i hi) r c :=
      congrFun (congrFun (matMul_id_right (matMul (Q ⟨i + 1, hi⟩) (M.alpha i hi))) r) c
    have h2 : matMul (matMul (Q ⟨i + 1, hi⟩) (M.alpha i hi)) (matMul (inc ⟨i, Nat.lt_of_succ_lt hi⟩) (ret ⟨i, Nat.lt_of_succ_lt hi⟩)) =
        fun _ _ => 0 := by
      rw [← matMul_assoc (matMul (Q ⟨i + 1, hi⟩) (M.alpha i hi)), matMul_assoc (Q ⟨i + 1, hi⟩),
          hinc_a i hi, ← matMul_assoc (Q ⟨i + 1, hi⟩), hQinc ⟨i + 1, hi⟩, matMul_zero_left, matMul_zero_left]
    have h2' : (∑ x : Fin (M.dim ⟨i, Nat.lt_of_succ_lt hi⟩),
        matMul (Q ⟨i + 1, hi⟩) (M.alpha i hi) r x * matMul (inc ⟨i, Nat.lt_of_succ_lt hi⟩) (ret ⟨i, Nat.lt_of_succ_lt hi⟩) x c) = 0 :=
      congrFun (congrFun h2 r) c
    rw [h1, h2', sub_zero]
  have hQbK : ∀ (i : ℕ) (hi : i + 1 < N),
      matMul (matMul (Q ⟨i, Nat.lt_of_succ_lt hi⟩) (M.beta i hi)) (matMul (K ⟨i + 1, hi⟩) (Q ⟨i + 1, hi⟩)) =
      matMul (Q ⟨i, Nat.lt_of_succ_lt hi⟩) (M.beta i hi) := by
    intro i hi; funext r c
    change (∑ x : Fin (M.dim ⟨i + 1, hi⟩),
        matMul (Q ⟨i, Nat.lt_of_succ_lt hi⟩) (M.beta i hi) r x * matMul (K ⟨i + 1, hi⟩) (Q ⟨i + 1, hi⟩) x c) = _
    simp_rw [hKQ_sub, mul_sub, Finset.sum_sub_distrib]
    have h1 : (∑ x : Fin (M.dim ⟨i + 1, hi⟩),
        matMul (Q ⟨i, Nat.lt_of_succ_lt hi⟩) (M.beta i hi) r x * matId x c) =
        matMul (Q ⟨i, Nat.lt_of_succ_lt hi⟩) (M.beta i hi) r c :=
      congrFun (congrFun (matMul_id_right (matMul (Q ⟨i, Nat.lt_of_succ_lt hi⟩) (M.beta i hi))) r) c
    have h2 : matMul (matMul (Q ⟨i, Nat.lt_of_succ_lt hi⟩) (M.beta i hi)) (matMul (inc ⟨i + 1, hi⟩) (ret ⟨i + 1, hi⟩)) =
        fun _ _ => 0 := by
      rw [← matMul_assoc (matMul (Q ⟨i, Nat.lt_of_succ_lt hi⟩) (M.beta i hi)), matMul_assoc (Q ⟨i, Nat.lt_of_succ_lt hi⟩),
          hinc_b i hi, ← matMul_assoc (Q ⟨i, Nat.lt_of_succ_lt hi⟩), hQinc ⟨i, Nat.lt_of_succ_lt hi⟩, matMul_zero_left, matMul_zero_left]
    have h2' : (∑ x : Fin (M.dim ⟨i + 1, hi⟩),
        matMul (Q ⟨i, Nat.lt_of_succ_lt hi⟩) (M.beta i hi) r x * matMul (inc ⟨i + 1, hi⟩) (ret ⟨i + 1, hi⟩) x c) = 0 :=
      congrFun (congrFun h2 r) c
    rw [h1, h2', sub_zero]
  let M₂ : BlockRep F N :=
    { dim := fun i => M.dim i - M₁.dim i
      alpha := fun i hi => matMul (matMul (Q ⟨i + 1, hi⟩) (M.alpha i hi)) (K ⟨i, Nat.lt_of_succ_lt hi⟩)
      beta := fun i hi => matMul (matMul (Q ⟨i, Nat.lt_of_succ_lt hi⟩) (M.beta i hi)) (K ⟨i + 1, hi⟩)
      alpha_alpha := fun i hi => by
        calc matMul (matMul (matMul (Q ⟨i + 1 + 1, hi⟩) (M.alpha (i + 1) hi)) (K ⟨i + 1, Nat.lt_of_succ_lt hi⟩))
              (matMul (matMul (Q ⟨i + 1, Nat.lt_of_succ_lt hi⟩) (M.alpha i (Nat.lt_of_succ_lt hi))) (K ⟨i, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hi)⟩))
            = matMul (matMul (matMul (matMul (Q ⟨i + 1 + 1, hi⟩) (M.alpha (i + 1) hi))
                (matMul (K ⟨i + 1, Nat.lt_of_succ_lt hi⟩) (Q ⟨i + 1, Nat.lt_of_succ_lt hi⟩)))
                (M.alpha i (Nat.lt_of_succ_lt hi))) (K ⟨i, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hi)⟩) := by
              rw [← matMul_assoc (matMul (matMul (Q ⟨i + 1 + 1, hi⟩) (M.alpha (i + 1) hi)) (K ⟨i + 1, Nat.lt_of_succ_lt hi⟩)),
                  ← matMul_assoc (matMul (matMul (Q ⟨i + 1 + 1, hi⟩) (M.alpha (i + 1) hi)) (K ⟨i + 1, Nat.lt_of_succ_lt hi⟩)),
                  matMul_assoc (matMul (Q ⟨i + 1 + 1, hi⟩) (M.alpha (i + 1) hi))]
          _ = matMul (matMul (Q ⟨i + 1 + 1, hi⟩) (matMul (M.alpha (i + 1) hi) (M.alpha i (Nat.lt_of_succ_lt hi))))
                (K ⟨i, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hi)⟩) := by
              rw [hQaK (i + 1) hi, matMul_assoc (Q ⟨i + 1 + 1, hi⟩)]
          _ = fun _ _ => 0 := by rw [M.alpha_alpha i hi, matMul_zero_right, matMul_zero_left]
      beta_beta := fun i hi => by
        calc matMul (matMul (matMul (Q ⟨i, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hi)⟩) (M.beta i (Nat.lt_of_succ_lt hi))) (K ⟨i + 1, Nat.lt_of_succ_lt hi⟩))
              (matMul (matMul (Q ⟨i + 1, Nat.lt_of_succ_lt hi⟩) (M.beta (i + 1) hi)) (K ⟨i + 1 + 1, hi⟩))
            = matMul (matMul (matMul (matMul (Q ⟨i, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hi)⟩) (M.beta i (Nat.lt_of_succ_lt hi)))
                (matMul (K ⟨i + 1, Nat.lt_of_succ_lt hi⟩) (Q ⟨i + 1, Nat.lt_of_succ_lt hi⟩)))
                (M.beta (i + 1) hi)) (K ⟨i + 1 + 1, hi⟩) := by
              rw [← matMul_assoc (matMul (matMul (Q ⟨i, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hi)⟩) (M.beta i (Nat.lt_of_succ_lt hi))) (K ⟨i + 1, Nat.lt_of_succ_lt hi⟩)),
                  ← matMul_assoc (matMul (matMul (Q ⟨i, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hi)⟩) (M.beta i (Nat.lt_of_succ_lt hi))) (K ⟨i + 1, Nat.lt_of_succ_lt hi⟩)),
                  matMul_assoc (matMul (Q ⟨i, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hi)⟩) (M.beta i (Nat.lt_of_succ_lt hi)))]
          _ = matMul (matMul (Q ⟨i, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hi)⟩) (matMul (M.beta i (Nat.lt_of_succ_lt hi)) (M.beta (i + 1) hi)))
                (K ⟨i + 1 + 1, hi⟩) := by
              rw [hQbK i (Nat.lt_of_succ_lt hi), matMul_assoc (Q ⟨i, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hi)⟩)]
          _ = fun _ _ => 0 := by rw [M.beta_beta i hi, matMul_zero_right, matMul_zero_left]
      comm_interior := fun i hi => by
        have hL : matMul (matMul (matMul (Q ⟨i + 1, Nat.lt_of_succ_lt hi⟩) (M.alpha i (Nat.lt_of_succ_lt hi))) (K ⟨i, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hi)⟩))
            (matMul (matMul (Q ⟨i, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hi)⟩) (M.beta i (Nat.lt_of_succ_lt hi))) (K ⟨i + 1, Nat.lt_of_succ_lt hi⟩)) =
            matMul (matMul (Q ⟨i + 1, Nat.lt_of_succ_lt hi⟩) (matMul (M.alpha i (Nat.lt_of_succ_lt hi)) (M.beta i (Nat.lt_of_succ_lt hi)))) (K ⟨i + 1, Nat.lt_of_succ_lt hi⟩) := by
          rw [← matMul_assoc (matMul (matMul (Q ⟨i + 1, Nat.lt_of_succ_lt hi⟩) (M.alpha i (Nat.lt_of_succ_lt hi))) (K ⟨i, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hi)⟩)),
              ← matMul_assoc (matMul (matMul (Q ⟨i + 1, Nat.lt_of_succ_lt hi⟩) (M.alpha i (Nat.lt_of_succ_lt hi))) (K ⟨i, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hi)⟩)),
              matMul_assoc (matMul (Q ⟨i + 1, Nat.lt_of_succ_lt hi⟩) (M.alpha i (Nat.lt_of_succ_lt hi))),
              hQaK i (Nat.lt_of_succ_lt hi), matMul_assoc (Q ⟨i + 1, Nat.lt_of_succ_lt hi⟩)]
        have hR : matMul (matMul (matMul (Q ⟨i + 1, Nat.lt_of_succ_lt hi⟩) (M.beta (i + 1) hi)) (K ⟨i + 1 + 1, hi⟩))
            (matMul (matMul (Q ⟨i + 1 + 1, hi⟩) (M.alpha (i + 1) hi)) (K ⟨i + 1, Nat.lt_of_succ_lt hi⟩)) =
            matMul (matMul (Q ⟨i + 1, Nat.lt_of_succ_lt hi⟩) (matMul (M.beta (i + 1) hi) (M.alpha (i + 1) hi))) (K ⟨i + 1, Nat.lt_of_succ_lt hi⟩) := by
          rw [← matMul_assoc (matMul (matMul (Q ⟨i + 1, Nat.lt_of_succ_lt hi⟩) (M.beta (i + 1) hi)) (K ⟨i + 1 + 1, hi⟩)),
              ← matMul_assoc (matMul (matMul (Q ⟨i + 1, Nat.lt_of_succ_lt hi⟩) (M.beta (i + 1) hi)) (K ⟨i + 1 + 1, hi⟩)),
              matMul_assoc (matMul (Q ⟨i + 1, Nat.lt_of_succ_lt hi⟩) (M.beta (i + 1) hi)),
              hQbK (i + 1) hi, matMul_assoc (Q ⟨i + 1, Nat.lt_of_succ_lt hi⟩)]
        rw [hL, hR, M.comm_interior i hi]
      alpha_beta_top := fun hN => by
        rw [← matMul_assoc (matMul (matMul (Q ⟨N - 2 + 1, by omega⟩) (M.alpha (N - 2) (by omega))) (K ⟨N - 2, by omega⟩)),
            ← matMul_assoc (matMul (matMul (Q ⟨N - 2 + 1, by omega⟩) (M.alpha (N - 2) (by omega))) (K ⟨N - 2, by omega⟩)),
            matMul_assoc (matMul (Q ⟨N - 2 + 1, by omega⟩) (M.alpha (N - 2) (by omega))),
            hQaK (N - 2) (by omega),
            matMul_assoc (Q ⟨N - 2 + 1, by omega⟩), M.alpha_beta_top hN, matMul_zero_right, matMul_zero_left] }
  refine ⟨M₂, fun _ => rfl, ⟨?_⟩⟩
  refine
    { toMat := fun i r c =>
        if hr : r.1 < M₁.dim i then ret i ⟨r.1, hr⟩ c
        else Q i ⟨r.1 - M₁.dim i, by have hr2 := r.2; dsimp only [blockDirectSum, M₂] at hr2; omega⟩ c
      invMat := fun i r c =>
        if hc : c.1 < M₁.dim i then inc i r ⟨c.1, hc⟩
        else K i r ⟨c.1 - M₁.dim i, by have hc2 := c.2; dsimp only [blockDirectSum, M₂] at hc2; omega⟩
      left_inv := fun i => by
        funext r c; dsimp only [matMul]
        change (∑ x : Fin (M₁.dim i + M₂.dim i), _) = _
        rw [fin_sum_add]
        simp only [Fin.is_lt, ↓reduceDIte, fin_not_add_lt, Nat.add_sub_cancel_left]
        exact hsum i r c
      right_inv := fun i => by
        funext r c; dsimp only [matMul, matId]
        by_cases hr : r.1 < M₁.dim i <;> by_cases hc : c.1 < M₁.dim i
        · simp only [hr, hc, ↓reduceDIte]
          have h := congrFun (congrFun (hri i) ⟨r.1, hr⟩) ⟨c.1, hc⟩
          simpa [matMul, matId, Fin.ext_iff] using h
        · simp only [hr, hc, ↓reduceDIte]
          have h := congrFun (congrFun (hretK i) ⟨r.1, hr⟩) ⟨c.1 - M₁.dim i, by have hc2 := c.2; dsimp only [blockDirectSum, M₂] at hc2; omega⟩
          have hne : r ≠ c := fun heq => hc (heq ▸ hr)
          simpa [matMul, hne] using h
        · simp only [hr, hc, ↓reduceDIte]
          have h := congrFun (congrFun (hQinc i) ⟨r.1 - M₁.dim i, by have hr2 := r.2; dsimp only [blockDirectSum, M₂] at hr2; omega⟩) ⟨c.1, hc⟩
          have hne : r ≠ c := fun heq => hr (heq ▸ hc)
          simpa [matMul, hne] using h
        · simp only [hr, hc, ↓reduceDIte]
          have hr2 := r.2; have hc2 := c.2; dsimp only [blockDirectSum, M₂] at hr2 hc2
          have h := congrFun (congrFun (hQK i) ⟨r.1 - M₁.dim i, by omega⟩) ⟨c.1 - M₁.dim i, by omega⟩
          have hrc : (r = c) ↔ (r.1 - M₁.dim i = c.1 - M₁.dim i) := by
            constructor
            · intro heq; rw [heq]
            · intro heq; exact Fin.ext (by omega)
          simpa [matMul, matId, Fin.ext_iff, hrc] using h
      comm_alpha := fun i hi => by
        funext r c; dsimp only [matMul]
        change _ = (∑ x : Fin (M₁.dim ⟨i, Nat.lt_of_succ_lt hi⟩ + M₂.dim ⟨i, Nat.lt_of_succ_lt hi⟩), _)
        rw [fin_sum_add]
        dsimp only [blockDirectSum]
        by_cases hr : r.1 < M₁.dim ⟨i + 1, hi⟩
        · simp only [hr, Fin.is_lt, ↓reduceDIte, fin_not_add_lt, zero_mul, Finset.sum_const_zero, add_zero]
          exact congrFun (congrFun (hret_a i hi) ⟨r.1, hr⟩) c
        · simp only [hr, Fin.is_lt, ↓reduceDIte, fin_not_add_lt, zero_mul, Finset.sum_const_zero, zero_add,
            Nat.add_sub_cancel_left]
          have hr2 := r.2; dsimp only [blockDirectSum, M₂] at hr2
          have h := congrFun (congrFun (hQaK i hi) ⟨r.1 - M₁.dim ⟨i + 1, hi⟩, by omega⟩) c
          rw [← matMul_assoc (matMul (Q ⟨i + 1, hi⟩) (M.alpha i hi))] at h
          exact h.symm
      comm_beta := fun i hi => by
        funext r c; dsimp only [matMul]
        change _ = (∑ x : Fin (M₁.dim ⟨i + 1, hi⟩ + M₂.dim ⟨i + 1, hi⟩), _)
        rw [fin_sum_add]
        dsimp only [blockDirectSum]
        by_cases hr : r.1 < M₁.dim ⟨i, Nat.lt_of_succ_lt hi⟩
        · simp only [hr, Fin.is_lt, ↓reduceDIte, fin_not_add_lt, zero_mul, Finset.sum_const_zero, add_zero]
          exact congrFun (congrFun (hret_b i hi) ⟨r.1, hr⟩) c
        · simp only [hr, Fin.is_lt, ↓reduceDIte, fin_not_add_lt, zero_mul, Finset.sum_const_zero, zero_add,
            Nat.add_sub_cancel_left]
          have hr2 := r.2; dsimp only [blockDirectSum, M₂] at hr2
          have h := congrFun (congrFun (hQbK i hi) ⟨r.1 - M₁.dim ⟨i, Nat.lt_of_succ_lt hi⟩, by omega⟩) c
          rw [← matMul_assoc (matMul (Q ⟨i, Nat.lt_of_succ_lt hi⟩) (M.beta i hi))] at h
          exact h.symm }

private lemma mat_ker_split {F : Type 0} [Field F] [DecidableEq F] :
    ∀ (d m : ℕ) (A : Fin m → Fin d → F),
      ∃ (r : ℕ) (_ : r ≤ d)
        (incC : Fin d → Fin r → F) (retC : Fin r → Fin d → F)
        (incK : Fin d → Fin (d - r) → F) (retK : Fin (d - r) → Fin d → F)
        (L : Fin r → Fin m → F),
        matMul retC incC = matId ∧
        matMul retK incK = matId ∧
        matMul retC incK = (fun _ _ => 0) ∧
        matMul retK incC = (fun _ _ => 0) ∧
        (∀ x y : Fin d, matMul incC retC x y + matMul incK retK x y = matId x y) ∧
        matMul A incK = (fun _ _ => 0) ∧
        retC = matMul L A := by
  intro d
  induction d with
  | zero =>
    intro m A
    refine ⟨0, Nat.zero_le 0, fun x => Fin.elim0 x, fun x => Fin.elim0 x,
      matId, matId, fun x => Fin.elim0 x, ?_, matMul_id_left _, ?_, ?_, ?_, ?_, ?_⟩
    · funext x; exact Fin.elim0 x
    · funext x; exact Fin.elim0 x
    · funext x; exact Fin.elim0 x
    · intro x; exact Fin.elim0 x
    · funext _ x; exact Fin.elim0 x
    · funext x; exact Fin.elim0 x
  | succ d ih =>
    intro m A
    by_cases hA0 : ∀ i : Fin m, ∀ j : Fin (d + 1), A i j = 0
    · refine ⟨0, Nat.zero_le _, fun _ x => Fin.elim0 x, fun x => Fin.elim0 x,
        matId, matId, fun x => Fin.elim0 x, ?_, matMul_id_left _, ?_, ?_, ?_, ?_, ?_⟩
      · funext x; exact Fin.elim0 x
      · funext x; exact Fin.elim0 x
      · funext _ x; exact Fin.elim0 x
      · intro x y
        have h0 : matMul (fun (_ : Fin (d + 1)) (z : Fin 0) => (Fin.elim0 z : F)) (fun (z : Fin 0) => (Fin.elim0 z : Fin (d + 1) → F)) x y = 0 := by
          simp [matMul]
        rw [h0, zero_add]
        exact congrFun (congrFun (matMul_id_left (matId : Fin (d + 1) → Fin (d + 1) → F)) x) y
      · funext i j; simp [matMul, hA0]
      · funext x; exact Fin.elim0 x
    · have hex : ∃ i : Fin m, ∃ j : Fin (d + 1), A i j ≠ 0 := by
        have h1 : ∃ i : Fin m, ¬ ∀ j : Fin (d + 1), A i j = 0 := by
          apply exists_fin_of_not_forall; intro hall; apply hA0
          intro i j; by_contra hne; exact hall i (fun h => hne (h j))
        rcases h1 with ⟨i, hi⟩
        have h2 : ∃ j : Fin (d + 1), A i j ≠ 0 := by
          apply exists_fin_of_not_forall; intro hall; apply hi
          intro j; by_contra hne; exact hall j hne
        rcases h2 with ⟨j, hj⟩
        exact ⟨i, j, hj⟩
      rcases hex with ⟨i0, j0, hne⟩
      let u : Fin (d + 1) → F := fun x => if x = j0 then 1 else 0
      let w : Fin (d + 1) → F := fun x => (A i0 j0)⁻¹ * A i0 x
      have hwu : (∑ x : Fin (d + 1), w x * u x) = 1 := by
        rw [Finset.sum_eq_single j0]
        · dsimp only [u, w]; simp [inv_mul_cancel₀ hne]
        · intro x _ hx; dsimp only [u]; simp [hx]
        · intro h; exact absurd (Finset.mem_univ _) h
      rcases split_retract_one u w hwu with ⟨_, K₁, Q₁, hwK₁, hQ₁u, hQ₁K₁, hsum₁⟩
      rcases ih m (matMul A K₁) with ⟨r', hr', incC', retC', incK', retK', L', hCC', hKK', hCK', hKC', hsum', hAK', hretC'⟩
      let incC : Fin (d + 1) → Fin (r' + 1) → F := fun x k =>
        Fin.cases (u x) (fun k' => matMul K₁ incC' x k') k
      let retC : Fin (r' + 1) → Fin (d + 1) → F := fun k y =>
        Fin.cases (w y) (fun k' => matMul retC' Q₁ k' y) k
      let incK : Fin (d + 1) → Fin (d + 1 - (r' + 1)) → F := fun x j =>
        matMul K₁ incK' x ⟨j.1, by omega⟩
      let retK : Fin (d + 1 - (r' + 1)) → Fin (d + 1) → F := fun j y =>
        matMul retK' Q₁ ⟨j.1, by omega⟩ y
      -- Notice retC' * Q₁ = L' * A * K₁ * Q₁ = L' * A * (I - u w) = (L' - (L' A u) * e_{i0}^T * (A i0 j0)^{-1}) * A
      let cL : Fin r' → F := fun k' => ∑ z : Fin m, L' k' z * A z j0
      let L : Fin (r' + 1) → Fin m → F := fun k z =>
        Fin.cases (if z = i0 then (A i0 j0)⁻¹ else 0)
          (fun k' => L' k' z - cL k' * (if z = i0 then (A i0 j0)⁻¹ else 0)) k
      refine ⟨r' + 1, by omega, incC, retC, incK, retK, L, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · funext a b
        refine Fin.cases ?_ ?_ a <;> refine Fin.cases ?_ ?_ b
        · simpa [matMul, matId, incC, retC] using hwu
        · intro b'
          have hne0 : (0 : Fin (r' + 1)) ≠ b'.succ := (Fin.succ_ne_zero b').symm
          dsimp only [matMul, matId, incC, retC]
          rw [if_neg hne0]
          calc (∑ x : Fin (d + 1), w x * ∑ y : Fin d, K₁ x y * incC' y b')
              = ∑ x : Fin (d + 1), ∑ y : Fin d, w x * (K₁ x y * incC' y b') :=
                Finset.sum_congr rfl (fun x _ => Finset.mul_sum _ _ _)
            _ = ∑ y : Fin d, ∑ x : Fin (d + 1), w x * K₁ x y * incC' y b' := by
                rw [Finset.sum_comm]; congr 1; funext y; congr 1; funext x; rw [← mul_assoc]
            _ = ∑ y : Fin d, (∑ x : Fin (d + 1), w x * K₁ x y) * incC' y b' :=
                Finset.sum_congr rfl (fun y _ => (Finset.sum_mul _ _ _).symm)
            _ = 0 := by apply Finset.sum_eq_zero; intro y _; rw [hwK₁ y, zero_mul]
        · intro a'
          have hne0 : a'.succ ≠ (0 : Fin (r' + 1)) := Fin.succ_ne_zero a'
          dsimp only [matMul, matId, incC, retC]
          rw [if_neg hne0]
          calc (∑ x : Fin (d + 1), (∑ y : Fin d, retC' a' y * Q₁ y x) * u x)
              = ∑ y : Fin d, retC' a' y * (∑ x : Fin (d + 1), Q₁ y x * u x) := by
                simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
                congr 1; funext y; congr 1; funext x; rw [mul_assoc]
            _ = 0 := by simp_rw [hQ₁u, mul_zero, Finset.sum_const_zero]
        · intro b' a'
          have h := congrFun (congrFun hCC' a') b'
          have hstep : matMul retC incC a'.succ b'.succ =
              matMul retC' (matMul (matMul Q₁ K₁) incC') a' b' := by
            dsimp only [incC, retC]
            change matMul (matMul retC' Q₁) (matMul K₁ incC') a' b' = _
            rw [matMul_assoc retC', ← matMul_assoc Q₁]
          rw [hstep, hQ₁K₁, matMul_id_left, h]
          simp [matId, Fin.succ_inj]
      · funext a b
        have hstep : matMul retK incK a b =
            matMul retK' (matMul (matMul Q₁ K₁) incK') ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ := by
          dsimp only [incK, retK]
          change matMul (matMul retK' Q₁) (matMul K₁ incK') ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ = _
          rw [matMul_assoc retK', ← matMul_assoc Q₁]
        rw [hstep, hQ₁K₁, matMul_id_left, hKK']
        simp [matId, Fin.ext_iff]
      · funext a b
        refine Fin.cases ?_ ?_ a
        · dsimp only [matMul, retC, incK]
          calc (∑ x : Fin (d + 1), w x * ∑ y : Fin d, K₁ x y * incK' y ⟨b.1, by omega⟩)
              = ∑ x : Fin (d + 1), ∑ y : Fin d, w x * (K₁ x y * incK' y ⟨b.1, by omega⟩) :=
                Finset.sum_congr rfl (fun x _ => Finset.mul_sum _ _ _)
            _ = ∑ y : Fin d, ∑ x : Fin (d + 1), w x * K₁ x y * incK' y ⟨b.1, by omega⟩ := by
                rw [Finset.sum_comm]; congr 1; funext y; congr 1; funext x; rw [← mul_assoc]
            _ = ∑ y : Fin d, (∑ x : Fin (d + 1), w x * K₁ x y) * incK' y ⟨b.1, by omega⟩ :=
                Finset.sum_congr rfl (fun y _ => (Finset.sum_mul _ _ _).symm)
            _ = 0 := by apply Finset.sum_eq_zero; intro y _; rw [hwK₁ y, zero_mul]
        · intro a'
          have hstep : matMul retC incK a'.succ b =
              matMul retC' (matMul (matMul Q₁ K₁) incK') a' ⟨b.1, by omega⟩ := by
            dsimp only [retC, incK]
            change matMul (matMul retC' Q₁) (matMul K₁ incK') a' ⟨b.1, by omega⟩ = _
            rw [matMul_assoc retC', ← matMul_assoc Q₁]
          rw [hstep, hQ₁K₁, matMul_id_left, hCK']
      · funext a b
        refine Fin.cases ?_ ?_ b
        · dsimp only [matMul, retK, incC]
          calc (∑ x : Fin (d + 1), (∑ y : Fin d, retK' ⟨a.1, by omega⟩ y * Q₁ y x) * u x)
              = ∑ y : Fin d, retK' ⟨a.1, by omega⟩ y * (∑ x : Fin (d + 1), Q₁ y x * u x) := by
                simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
                congr 1; funext y; congr 1; funext x; rw [mul_assoc]
            _ = 0 := by simp_rw [hQ₁u, mul_zero, Finset.sum_const_zero]
        · intro b'
          have hstep : matMul retK incC a b'.succ =
              matMul retK' (matMul (matMul Q₁ K₁) incC') ⟨a.1, by omega⟩ b' := by
            dsimp only [retK, incC]
            change matMul (matMul retK' Q₁) (matMul K₁ incC') ⟨a.1, by omega⟩ b' = _
            rw [matMul_assoc retK', ← matMul_assoc Q₁]
          rw [hstep, hQ₁K₁, matMul_id_left, hKC']
      · intro x y
        have hC : matMul incC retC x y = u x * w y + matMul K₁ (matMul (matMul incC' retC') Q₁) x y := by
          dsimp only [matMul]; rw [Fin.sum_univ_succ]; dsimp only [incC, retC]
          congr 1
          calc (∑ k' : Fin r', (∑ a : Fin d, K₁ x a * incC' a k') * (∑ b : Fin d, retC' k' b * Q₁ b y))
              = ∑ a : Fin d, K₁ x a * (∑ b : Fin d, (∑ k' : Fin r', incC' a k' * retC' k' b) * Q₁ b y) := by
                simp_rw [Finset.sum_mul, Finset.mul_sum]
                rw [Finset.sum_comm]; congr 1; funext a
                rw [Finset.sum_comm]; congr 1; funext b
                congr 1; funext k'; rw [mul_assoc, mul_assoc]
            _ = matMul K₁ (matMul (matMul incC' retC') Q₁) x y := rfl
        have hK : matMul incK retK x y = matMul K₁ (matMul (matMul incK' retK') Q₁) x y := by
          dsimp only [incK, retK, matMul]
          have hreindex : (∑ k : Fin (d + 1 - (r' + 1)),
              (∑ a : Fin d, K₁ x a * incK' a ⟨k.1, by omega⟩) *
              (∑ b : Fin d, retK' ⟨k.1, by omega⟩ b * Q₁ b y)) =
            (∑ k : Fin (d - r'),
              (∑ a : Fin d, K₁ x a * incK' a k) *
              (∑ b : Fin d, retK' k b * Q₁ b y)) := by
            refine Finset.sum_bij (fun k _ => ⟨k.1, by omega⟩) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
            · intro k₁ _ k₂ _ heq; exact Fin.ext (congrArg (Fin.val : Fin (d - r') → ℕ) heq)
            · intro k _; exact ⟨⟨k.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
            · intro _ _; rfl
          change (∑ k : Fin (d + 1 - (r' + 1)),
              (∑ a : Fin d, K₁ x a * incK' a ⟨k.1, by omega⟩) *
              (∑ b : Fin d, retK' ⟨k.1, by omega⟩ b * Q₁ b y)) = _
          rw [hreindex]
          calc (∑ k : Fin (d - r'), (∑ a : Fin d, K₁ x a * incK' a k) * (∑ b : Fin d, retK' k b * Q₁ b y))
              = ∑ a : Fin d, K₁ x a * (∑ b : Fin d, (∑ k : Fin (d - r'), incK' a k * retK' k b) * Q₁ b y) := by
                simp_rw [Finset.sum_mul, Finset.mul_sum]
                rw [Finset.sum_comm]; congr 1; funext a
                rw [Finset.sum_comm]; congr 1; funext b
                congr 1; funext k; rw [mul_assoc, mul_assoc]
            _ = matMul K₁ (matMul (matMul incK' retK') Q₁) x y := rfl
        rw [hC, hK, add_assoc]
        have hcombine : matMul K₁ (matMul (matMul incC' retC') Q₁) x y +
            matMul K₁ (matMul (matMul incK' retK') Q₁) x y = matMul K₁ Q₁ x y := by
          dsimp only [matMul]
          rw [← Finset.sum_add_distrib]
          congr 1; funext a
          rw [← mul_add, ← Finset.sum_add_distrib]
          congr 1
          have h2 : (∑ b : Fin d, (matMul incC' retC' a b + matMul incK' retK' a b) * Q₁ b y) = Q₁ a y := by
            simp_rw [hsum']
            exact congrFun (congrFun (matMul_id_left Q₁) a) y
          calc (∑ b : Fin d, (matMul incC' retC' a b * Q₁ b y + matMul incK' retK' a b * Q₁ b y))
              = ∑ b : Fin d, (matMul incC' retC' a b + matMul incK' retK' a b) * Q₁ b y := by
                congr 1; funext b; rw [add_mul]
            _ = Q₁ a y := h2
        rw [hcombine]; exact hsum₁ x y
      · funext i j
        have h := congrFun (congrFun hAK' i) ⟨j.1, by omega⟩
        rw [matMul_assoc] at h; exact h
      · funext k y
        refine Fin.cases ?_ ?_ k
        · dsimp only [retC, matMul, L, w]
          rw [Finset.sum_eq_single i0]
          · simp
          · intro z _ hz; simp [hz]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro k'
          dsimp only [retC, L]
          rw [hretC', matMul_assoc L', matMul_assoc A]
          have hKQ1 : ∀ a b : Fin (d + 1), matMul K₁ Q₁ a b = matId a b - u a * w b :=
            fun a b => eq_sub_of_add_eq' (hsum₁ a b)
          have hmid : matMul A (matMul K₁ Q₁) = fun z y => A z y - A z j0 * w y := by
            funext z y'
            change (∑ x : Fin (d + 1), A z x * matMul K₁ Q₁ x y') = _
            simp_rw [hKQ1, mul_sub, Finset.sum_sub_distrib]
            congr 1
            · exact congrFun (congrFun (matMul_id_right A) z) y'
            · rw [Finset.sum_eq_single j0]
              · dsimp only [u]; simp
              · intro x _ hx; dsimp only [u]; simp [hx]
              · intro h; exact absurd (Finset.mem_univ _) h
          rw [hmid]
          change (∑ z : Fin m, L' k' z * (A z y - A z j0 * w y)) =
            (∑ z : Fin m, (L' k' z - cL k' * (if z = i0 then (A i0 j0)⁻¹ else 0)) * A z y)
          simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib]
          congr 1
          calc (∑ z : Fin m, L' k' z * (A z j0 * w y))
              = (∑ z : Fin m, L' k' z * A z j0) * w y := by
                rw [Finset.sum_mul]; congr 1; funext z; rw [mul_assoc]
            _ = cL k' * w y := rfl
            _ = ∑ z : Fin m, cL k' * (if z = i0 then (A i0 j0)⁻¹ else 0) * A z y := by
                rw [Finset.sum_eq_single i0]
                · dsimp only [w]; simp [mul_assoc]
                · intro z _ hz; simp [hz]
                · intro h; exact absurd (Finset.mem_univ _) h

/-! #### 3B. Peeling Projective Summands & Radical-Squared-Zero Splitting -/

private def totalDim {F : Type 0} [Field F] [DecidableEq F] {N : ℕ} (M : BlockRep F N) : ℕ :=
  ∑ i : Fin N, M.dim i

private lemma peel_one_proj {F : Type 0} [Field F] [DecidableEq F] {N : ℕ}
    (M : BlockRep F N) (p : Fin (N - 1))
    (hne : matMul (M.beta p.1 (by omega)) (M.alpha p.1 (by omega)) ≠ fun _ _ => 0) :
    ∃ M₂ : BlockRep F N,
      totalDim M₂ < totalDim M ∧
      Nonempty (BlockRepIso M (blockDirectSum (canonRep F N (.proj p)) M₂)) := by
  have hp1 : p.1 + 1 < N := by omega
  have hpN : p.1 < N := by omega
  let Ω := matMul (M.beta p.1 hp1) (M.alpha p.1 hp1)
  have hex : ∃ r₀ c₀ : Fin (M.dim ⟨p.1, hpN⟩), Ω r₀ c₀ ≠ 0 := by
    have h1 : ∃ r₀, ¬ ∀ c₀, Ω r₀ c₀ = 0 := by
      apply exists_fin_of_not_forall; intro hall; apply hne
      funext r c; by_contra hrc; exact hall r (fun h => hrc (h c))
    rcases h1 with ⟨r₀, hr₀⟩
    have h2 : ∃ c₀, Ω r₀ c₀ ≠ 0 := by
      apply exists_fin_of_not_forall; intro hall; apply hr₀
      intro c; by_contra hrc; exact hall c hrc
    rcases h2 with ⟨c₀, hc₀⟩
    exact ⟨r₀, c₀, hc₀⟩
  rcases hex with ⟨r₀, c₀, hsne⟩
  let s : F := Ω r₀ c₀
  let v : Fin (M.dim ⟨p.1, hpN⟩) → F := fun x => if x = c₀ then 1 else 0
  let w : Fin (M.dim ⟨p.1, hpN⟩) → F := fun x => if x = r₀ then s⁻¹ else 0
  -- Key algebraic relations for Ω = β_p α_p
  have hαpΩ : matMul (M.alpha p.1 hp1) Ω = fun _ _ => 0 := by
    dsimp only [Ω]; rw [← matMul_assoc]
    by_cases hp2 : p.1 + 2 < N
    · rw [M.comm_interior p.1 hp2, matMul_assoc (M.beta (p.1 + 1) hp2), M.alpha_alpha p.1 hp2, matMul_zero_right]
    · have hN2 : 2 ≤ N := by omega
      have hpeq : p.1 = N - 2 := by omega
      have hab : matMul (M.alpha p.1 hp1) (M.beta p.1 hp1) = fun _ _ => 0 := by
        have htop := M.alpha_beta_top hN2
        have hgen : ∀ (k : ℕ) (hk : k + 1 < N), k = N - 2 →
            matMul (M.alpha k hk) (M.beta k hk) = fun _ _ => 0 := by
          rintro k hk rfl; exact htop
        exact hgen p.1 hp1 hpeq
      rw [hab, matMul_zero_left]
  have hΩβp : matMul Ω (M.beta p.1 hp1) = fun _ _ => 0 := by
    dsimp only [Ω]; rw [matMul_assoc]
    by_cases hp2 : p.1 + 2 < N
    · rw [M.comm_interior p.1 hp2, ← matMul_assoc (M.beta p.1 hp1), M.beta_beta p.1 hp2, matMul_zero_left]
    · have hN2 : 2 ≤ N := by omega
      have hpeq : p.1 = N - 2 := by omega
      have hab : matMul (M.alpha p.1 hp1) (M.beta p.1 hp1) = fun _ _ => 0 := by
        have htop := M.alpha_beta_top hN2
        have hgen : ∀ (k : ℕ) (hk : k + 1 < N), k = N - 2 →
            matMul (M.alpha k hk) (M.beta k hk) = fun _ _ => 0 := by
          rintro k hk rfl; exact htop
        exact hgen p.1 hp1 hpeq
      rw [hab, matMul_zero_right]
  have hΩ2 : matMul Ω Ω = fun _ _ => 0 := by
    calc matMul Ω Ω = matMul (M.beta p.1 hp1) (matMul (M.alpha p.1 hp1) Ω) := matMul_assoc _ _ _
      _ = fun _ _ => 0 := by rw [hαpΩ, matMul_zero_right]
  -- Row/column vectors
  let Ωv : Fin (M.dim ⟨p.1, hpN⟩) → F := fun r => Ω r c₀
  let wΩ : Fin (M.dim ⟨p.1, hpN⟩) → F := fun c => s⁻¹ * Ω r₀ c
  let wv : F := if c₀ = r₀ then s⁻¹ else 0
  have hwΩv : (∑ x, wΩ x * v x) = 1 := by
    rw [Finset.sum_eq_single c₀]
    · dsimp only [wΩ, v, s]; simp [inv_mul_cancel₀ hsne]
    · intro x _ hx; dsimp only [v]; simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hwΩΩv : (∑ x, wΩ x * Ωv x) = 0 := by
    have h0 := congrFun (congrFun hΩ2 r₀) c₀
    dsimp only [matMul] at h0
    calc (∑ x, wΩ x * Ωv x) = s⁻¹ * (∑ x, Ω r₀ x * Ω x c₀) := by
          rw [Finset.mul_sum]; congr 1; funext x; dsimp only [wΩ, Ωv]; rw [mul_assoc]
      _ = 0 := by rw [h0, mul_zero]
  have hΩv_eq : ∀ r, (∑ x, Ω r x * v x) = Ωv r := by
    intro r; rw [Finset.sum_eq_single c₀]
    · dsimp only [v, Ωv]; simp
    · intro x _ hx; dsimp only [v]; simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hwΩ_eq : ∀ c, (∑ x, w x * Ω x c) = wΩ c := by
    intro c; rw [Finset.sum_eq_single r₀]
    · dsimp only [w, wΩ]; simp
    · intro x _ hx; dsimp only [w]; simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Define inc : P(p) → M and ret : M → P(p)
  let inc : ∀ j : Fin N, Fin (M.dim j) → Fin ((canonRep F N (.proj p)).dim j) → F :=
    fun j r c =>
      if hj1 : j.1 = p.1 then
        let r' : Fin (M.dim ⟨p.1, hpN⟩) := ⟨r.1, by rw [show (⟨p.1, hpN⟩ : Fin N) = j from Fin.ext hj1.symm]; exact r.2⟩
        if c.1 = 0 then v r' else Ωv r'
      else if hj2 : j.1 = p.1 + 1 then
        let r' : Fin (M.dim ⟨p.1 + 1, hp1⟩) := ⟨r.1, by rw [show (⟨p.1 + 1, hp1⟩ : Fin N) = j from Fin.ext hj2.symm]; exact r.2⟩
        M.alpha p.1 hp1 r' c₀
      else if hj3 : j.1 + 1 = p.1 then
        let r' : Fin (M.dim ⟨j.1, j.2⟩) := r
        M.beta j.1 (by omega) r' ⟨c₀.1, by rw [show (⟨j.1 + 1, by omega⟩ : Fin N) = ⟨p.1, hpN⟩ from Fin.ext hj3]; exact c₀.2⟩
      else 0
  let ret : ∀ j : Fin N, Fin ((canonRep F N (.proj p)).dim j) → Fin (M.dim j) → F :=
    fun j r c =>
      if hj1 : j.1 = p.1 then
        let c' : Fin (M.dim ⟨p.1, hpN⟩) := ⟨c.1, by rw [show (⟨p.1, hpN⟩ : Fin N) = j from Fin.ext hj1.symm]; exact c.2⟩
        if r.1 = 0 then wΩ c' else w c' - wv * wΩ c'
      else if hj2 : j.1 = p.1 + 1 then
        let c' : Fin (M.dim ⟨p.1 + 1, hp1⟩) := ⟨c.1, by rw [show (⟨p.1 + 1, hp1⟩ : Fin N) = j from Fin.ext hj2.symm]; exact c.2⟩
        s⁻¹ * M.beta p.1 hp1 r₀ c'
      else if hj3 : j.1 + 1 = p.1 then
        s⁻¹ * M.alpha j.1 (by omega) ⟨r₀.1, by rw [show (⟨j.1 + 1, by omega⟩ : Fin N) = ⟨p.1, hpN⟩ from Fin.ext hj3]; exact r₀.2⟩ c
      else 0
  have hsum_eq : ∀ {n : ℕ} (j₁ j₂ : Fin N) (h : j₁ = j₂) (f : Fin (M.dim j₁) → F),
      (∑ x : Fin (M.dim j₂), f ⟨x.1, by rw [h]; exact x.2⟩) = ∑ x : Fin (M.dim j₁), f x := by
    rintro _ j₁ _ rfl f; rfl
  -- Helper: when j.1 + 1 = p.1, α_j β_j = Ω
  have hcomm_prev : ∀ (q : ℕ) (hq : q + 1 = p.1) (a b : Fin (M.dim ⟨p.1, hpN⟩)),
      (∑ x : Fin (M.dim ⟨q, by omega⟩),
        M.alpha q (by omega) ⟨a.1, by rw [show (⟨q + 1, by omega⟩ : Fin N) = ⟨p.1, hpN⟩ from Fin.ext hq]; exact a.2⟩ x *
        M.beta q (by omega) x ⟨b.1, by rw [show (⟨q + 1, by omega⟩ : Fin N) = ⟨p.1, hpN⟩ from Fin.ext hq]; exact b.2⟩) = Ω a b := by
    intro q hq a b
    have hci := M.comm_interior q (by omega : q + 2 < N)
    have h1 := congrFun (congrFun hci ⟨a.1, by rw [show (⟨q + 1, by omega⟩ : Fin N) = ⟨p.1, hpN⟩ from Fin.ext hq]; exact a.2⟩)
      ⟨b.1, by rw [show (⟨q + 1, by omega⟩ : Fin N) = ⟨p.1, hpN⟩ from Fin.ext hq]; exact b.2⟩
    dsimp only [matMul] at h1
    rw [h1]
    have hgen : ∀ (k : ℕ) (hk : k + 1 < N) (hk' : k < N) (heq : k = p.1),
        (∑ x : Fin (M.dim ⟨k + 1, hk⟩),
          M.beta k hk ⟨a.1, by rw [show (⟨k, hk'⟩ : Fin N) = ⟨p.1, hpN⟩ from Fin.ext heq]; exact a.2⟩ x *
          M.alpha k hk x ⟨b.1, by rw [show (⟨k, hk'⟩ : Fin N) = ⟨p.1, hpN⟩ from Fin.ext heq]; exact b.2⟩) = Ω a b := by
      rintro k hk hk' rfl; rfl
    exact hgen (q + 1) (by omega) (by omega) hq
  -- Verify ret * inc = id
  have hri : ∀ j : Fin N, matMul (ret j) (inc j) = matId := by
    intro j; funext r c; dsimp only [matMul, matId]
    by_cases hj1 : j.1 = p.1
    · have hjeq : j = ⟨p.1, hpN⟩ := Fin.ext hj1
      revert r c; rw [hjeq]; intro r c
      have hdp : (canonRep F N (.proj p)).dim ⟨p.1, hpN⟩ = 2 := by simp [canonRep]
      have hr2 : r.1 < 2 := hdp ▸ r.2
      have hc2 : c.1 < 2 := hdp ▸ c.2
      dsimp only [ret, inc]
      simp only [↓reduceDIte]
      rcases (by omega : r.1 = 0 ∨ r.1 = 1) with hr0 | hr1 <;>
        rcases (by omega : c.1 = 0 ∨ c.1 = 1) with hc0 | hc1
      · have hrc : r = c := Fin.ext (by omega)
        simp only [hc0, hrc, ↓reduceIte]; exact hwΩv
      · have hrc : r ≠ c := fun h => by have := congrArg Fin.val h; omega
        simp only [hr0, hc1, hrc, ↓reduceIte, one_ne_zero]; exact hwΩΩv
      · have hrc : r ≠ c := fun h => by have := congrArg Fin.val h; omega
        have hr0' : r.1 ≠ 0 := by omega
        simp only [hr0', hc0, hrc, ↓reduceIte]
        simp_rw [sub_mul, Finset.sum_sub_distrib]
        have h1 : (∑ x, w x * v x) = wv := by
          rw [Finset.sum_eq_single c₀]
          · dsimp only [w, v, wv]; simp
          · intro x _ hx; dsimp only [v]; simp [hx]
          · intro h; exact absurd (Finset.mem_univ _) h
        have h2 : (∑ x, wv * wΩ x * v x) = wv := by
          calc (∑ x, wv * wΩ x * v x) = wv * (∑ x, wΩ x * v x) := by
                rw [Finset.mul_sum]; congr 1; funext x; rw [mul_assoc]
            _ = wv := by rw [hwΩv, mul_one]
        rw [h1, h2, sub_self]
      · have hrc : r = c := Fin.ext (by omega)
        simp only [hc1, hrc, ↓reduceIte, one_ne_zero]
        simp_rw [sub_mul, Finset.sum_sub_distrib]
        have h1 : (∑ x, w x * Ωv x) = 1 := by
          rw [Finset.sum_eq_single r₀]
          · dsimp only [w, Ωv, s]; simp [inv_mul_cancel₀ hsne]
          · intro x _ hx; dsimp only [w]; simp [hx]
          · intro h; exact absurd (Finset.mem_univ _) h
        have h2 : (∑ x, wv * wΩ x * Ωv x) = 0 := by
          calc (∑ x, wv * wΩ x * Ωv x) = wv * (∑ x, wΩ x * Ωv x) := by
                rw [Finset.mul_sum]; congr 1; funext x; rw [mul_assoc]
            _ = 0 := by rw [hwΩΩv, mul_zero]
        rw [h1, h2, sub_zero]
    · by_cases hj2 : j.1 = p.1 + 1
      · have hjeq : j = ⟨p.1 + 1, hp1⟩ := Fin.ext hj2
        revert r c; rw [hjeq]; intro r c
        have hdp1 : (canonRep F N (.proj p)).dim ⟨p.1 + 1, hp1⟩ = 1 := by
          simp [canonRep]
        have hrc : r = c := Fin.ext (by have := r.2; have := c.2; omega)
        rw [if_pos hrc]
        dsimp only [ret, inc]
        have hne1 : p.1 + 1 ≠ p.1 := by omega
        simp only [hne1, ↓reduceDIte]
        calc (∑ x, s⁻¹ * M.beta p.1 hp1 r₀ x * M.alpha p.1 hp1 x c₀)
            = s⁻¹ * (∑ x, M.beta p.1 hp1 r₀ x * M.alpha p.1 hp1 x c₀) := by
              rw [Finset.mul_sum]; congr 1; funext x; rw [mul_assoc]
          _ = s⁻¹ * s := rfl
          _ = 1 := inv_mul_cancel₀ hsne
      · by_cases hj3 : j.1 + 1 = p.1
        · have hdp_prev : (canonRep F N (.proj p)).dim j = 1 := by simp [canonRep, hj1, hj3]
          have hrc : r = c := Fin.ext (by have := r.2; have := c.2; omega)
          rw [if_pos hrc]
          dsimp only [ret, inc]
          simp only [hj1, hj2, hj3, ↓reduceDIte]
          calc (∑ x, s⁻¹ * M.alpha j.1 (by omega) ⟨r₀.1, _⟩ x * M.beta j.1 (by omega) x ⟨c₀.1, _⟩)
              = s⁻¹ * (∑ x, M.alpha j.1 (by omega) ⟨r₀.1, _⟩ x * M.beta j.1 (by omega) x ⟨c₀.1, _⟩) := by
                rw [Finset.mul_sum]; congr 1; funext x; rw [mul_assoc]
            _ = s⁻¹ * s := by rw [hcomm_prev j.1 hj3 r₀ c₀]
            _ = 1 := inv_mul_cancel₀ hsne
        · have hj0 : (canonRep F N (.proj p)).dim j = 0 := by simp [canonRep, hj1, hj2, hj3]
          exact Fin.elim0 (hj0 ▸ r)
  -- Verify inc commutes with alpha
  have hinc_a : ∀ (i : ℕ) (hi : i + 1 < N),
      matMul (M.alpha i hi) (inc ⟨i, Nat.lt_of_succ_lt hi⟩) =
      matMul (inc ⟨i + 1, hi⟩) ((canonRep F N (.proj p)).alpha i hi) := by
    intro i hi; funext r c; dsimp only [matMul]
    by_cases h1 : i = p.1
    · subst h1
      have hdp1 : (canonRep F N (.proj p)).dim ⟨p.1 + 1, hi⟩ = 1 := by
        simp [canonRep]
      have hsum1 : ∀ f : Fin ((canonRep F N (.proj p)).dim ⟨p.1 + 1, hi⟩) → F,
          (∑ x, f x) = f ⟨0, by omega⟩ := by
        intro f
        rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · intro x _ hx; exact absurd (Fin.ext (by have := x.2; omega)) hx
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum1]
      dsimp only [inc, canonRep]
      have hne1 : p.1 + 1 ≠ p.1 := by omega
      simp only [↓reduceDIte, hne1]
      by_cases hc0 : c.1 = 0
      · simp only [hc0, ↓reduceIte, mul_one]
        rw [Finset.sum_eq_single c₀]
        · dsimp only [v]; simp
        · intro x _ hx; dsimp only [v]; simp [hx]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hc0, ↓reduceIte, mul_zero]
        have h0 := congrFun (congrFun hαpΩ r) c₀
        exact h0
    · by_cases h2 : i + 1 = p.1
      · have hdp : (canonRep F N (.proj p)).dim ⟨i + 1, hi⟩ = 2 := by simp [canonRep, h2]
        have hsum2 : ∀ f : Fin ((canonRep F N (.proj p)).dim ⟨i + 1, hi⟩) → F,
            (∑ x, f x) = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
          intro f
          have hfin : ∀ (d : ℕ) (hd : d = 2) (g : Fin d → F), (∑ x, g x) = g ⟨0, by omega⟩ + g ⟨1, by omega⟩ := by
            rintro _ rfl g; exact Fin.sum_univ_two g
          exact hfin _ hdp f
        rw [hsum2]
        dsimp only [inc, canonRep]
        have hne2 : i ≠ p.1 + 1 := by omega
        simp only [h1, h2, hne2, ↓reduceDIte, ↓reduceIte, zero_ne_one, mul_zero, mul_one, zero_add]
        exact hcomm_prev i h2 ⟨r.1, by rw [show (⟨p.1, hpN⟩ : Fin N) = ⟨i + 1, hi⟩ from Fin.ext h2.symm]; exact r.2⟩ c₀
      · by_cases h3 : i = p.1 + 1
        · have hdim0 : (canonRep F N (.proj p)).dim ⟨i + 1, hi⟩ = 0 := by
            have ha : i + 1 ≠ p.1 := by omega
            dsimp only [canonRep]; rw [if_neg ha, if_neg (by intro h; rcases h with h | h <;> omega)]
          have hR0 : (∑ x : Fin ((canonRep F N (.proj p)).dim ⟨i + 1, hi⟩),
              inc ⟨i + 1, hi⟩ r x * (canonRep F N (.proj p)).alpha i hi x c) = 0 := by
            apply Finset.sum_eq_zero; intro x; exact Fin.elim0 (hdim0 ▸ x)
          rw [hR0]
          dsimp only [inc]
          have hne1 : p.1 + 1 ≠ p.1 := by omega
          simp only [h3, hne1, ↓reduceDIte]
          have hgen : ∀ (k : ℕ) (hk : k + 1 < N) (heq : k = p.1 + 1) (r' : Fin (M.dim ⟨k + 1, hk⟩)),
              (∑ x : Fin (M.dim ⟨k, Nat.lt_of_succ_lt hk⟩),
                M.alpha k hk r' x * M.alpha p.1 hp1 ⟨x.1, by rw [show (⟨p.1 + 1, hp1⟩ : Fin N) = ⟨k, Nat.lt_of_succ_lt hk⟩ from Fin.ext heq.symm]; exact x.2⟩ c₀) = 0 := by
            rintro k hk rfl r'
            exact congrFun (congrFun (M.alpha_alpha p.1 hk) r') c₀
          exact hgen i hi h3 r
        · have hdim0 : (canonRep F N (.proj p)).dim ⟨i, Nat.lt_of_succ_lt hi⟩ = 0 := by
            dsimp only [canonRep]; rw [if_neg h1, if_neg (by intro h; rcases h with h | h <;> omega)]
          exact Fin.elim0 (hdim0 ▸ c)
  -- Verify inc commutes with beta
  have hinc_b : ∀ (i : ℕ) (hi : i + 1 < N),
      matMul (M.beta i hi) (inc ⟨i + 1, hi⟩) =
      matMul (inc ⟨i, Nat.lt_of_succ_lt hi⟩) ((canonRep F N (.proj p)).beta i hi) := by
    intro i hi; funext r c; dsimp only [matMul]
    by_cases h1 : i = p.1
    · subst h1
      have hdp : (canonRep F N (.proj p)).dim ⟨p.1, Nat.lt_of_succ_lt hi⟩ = 2 := by simp [canonRep]
      have hsum2 : ∀ f : Fin ((canonRep F N (.proj p)).dim ⟨p.1, Nat.lt_of_succ_lt hi⟩) → F,
          (∑ x, f x) = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
        intro f
        have hfin : ∀ (d : ℕ) (hd : d = 2) (g : Fin d → F), (∑ x, g x) = g ⟨0, by omega⟩ + g ⟨1, by omega⟩ := by
          rintro _ rfl g; exact Fin.sum_univ_two g
        exact hfin _ hdp f
      rw [hsum2]
      dsimp only [inc, canonRep]
      have hne1 : p.1 + 1 ≠ p.1 := by omega
      simp only [↓reduceDIte, hne1, ↓reduceIte, zero_ne_one, mul_zero, mul_one, zero_add]
      rfl
    · by_cases h2 : i + 1 = p.1
      · have hdp_prev : (canonRep F N (.proj p)).dim ⟨i, Nat.lt_of_succ_lt hi⟩ = 1 := by
          simp [canonRep, h1, h2]
        have hsum1 : ∀ f : Fin ((canonRep F N (.proj p)).dim ⟨i, Nat.lt_of_succ_lt hi⟩) → F,
            (∑ x, f x) = f ⟨0, by omega⟩ := by
          intro f
          rw [Finset.sum_eq_single ⟨0, by omega⟩]
          · intro x _ hx; exact absurd (Fin.ext (by have := x.2; omega)) hx
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum1]
        dsimp only [inc, canonRep]
        have hne2 : i ≠ p.1 + 1 := by omega
        simp only [h1, h2, hne2, ↓reduceDIte, ↓reduceIte]
        by_cases hc0 : c.1 = 0
        · simp only [hc0, ↓reduceIte, mul_one]
          rw [Finset.sum_eq_single ⟨c₀.1, by rw [show (⟨i + 1, hi⟩ : Fin N) = ⟨p.1, hpN⟩ from Fin.ext h2]; exact c₀.2⟩]
          · dsimp only [v]; simp
          · intro x _ hx
            dsimp only [v]
            have hx' : (⟨x.1, by rw [show (⟨p.1, hpN⟩ : Fin N) = ⟨i + 1, hi⟩ from Fin.ext h2.symm]; exact x.2⟩ : Fin (M.dim ⟨p.1, hpN⟩)) ≠ c₀ :=
              fun heq => hx (Fin.ext (congrArg (Fin.val : Fin (M.dim ⟨p.1, hpN⟩) → ℕ) heq))
            simp [hx']
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [hc0, ↓reduceIte, mul_zero]
          have hgen : ∀ (q : ℕ) (hq2 : q + 2 < N) (r' : Fin (M.dim ⟨q, by omega⟩)) (c' : Fin (M.dim ⟨q + 1, by omega⟩)),
              (∑ x : Fin (M.dim ⟨q + 1, by omega⟩),
                M.beta q (by omega) r' x * matMul (M.beta (q + 1) hq2) (M.alpha (q + 1) hq2) x c') = 0 := by
            intro q hq2 r' c'
            exact congrFun (congrFun (by
              calc matMul (M.beta q (by omega)) (matMul (M.beta (q + 1) hq2) (M.alpha (q + 1) hq2))
                  = matMul (matMul (M.beta q (by omega)) (M.beta (q + 1) hq2)) (M.alpha (q + 1) hq2) := (matMul_assoc _ _ _).symm
                _ = fun _ _ => 0 := by rw [M.beta_beta q hq2, matMul_zero_left]) r') c'
          have hΩeq : ∀ (k : ℕ) (hk : k + 1 < N) (hkN : k < N) (heq : k = p.1)
              (x y : Fin (M.dim ⟨k, hkN⟩)),
              Ω ⟨x.1, by rw [show (⟨p.1, hpN⟩ : Fin N) = ⟨k, hkN⟩ from Fin.ext heq.symm]; exact x.2⟩
                ⟨y.1, by rw [show (⟨p.1, hpN⟩ : Fin N) = ⟨k, hkN⟩ from Fin.ext heq.symm]; exact y.2⟩ =
              matMul (M.beta k hk) (M.alpha k hk) x y := by
            rintro k hk hkN rfl x y; rfl
          have h0 := hgen i (by omega) r ⟨c₀.1, by rw [show (⟨i + 1, hi⟩ : Fin N) = ⟨p.1, hpN⟩ from Fin.ext h2]; exact c₀.2⟩
          refine Eq.trans ?_ h0
          congr 1; funext x; congr 1
          exact hΩeq (i + 1) (by omega) hi h2 x ⟨c₀.1, by rw [show (⟨i + 1, hi⟩ : Fin N) = ⟨p.1, hpN⟩ from Fin.ext h2]; exact c₀.2⟩
      · by_cases h3 : i + 2 = p.1
        · have hdim0 : (canonRep F N (.proj p)).dim ⟨i, Nat.lt_of_succ_lt hi⟩ = 0 := by
            have ha : i ≠ p.1 := by omega
            dsimp only [canonRep]; rw [if_neg ha, if_neg (by intro h; rcases h with h | h <;> omega)]
          have hR0 : (∑ x : Fin ((canonRep F N (.proj p)).dim ⟨i, Nat.lt_of_succ_lt hi⟩),
              inc ⟨i, Nat.lt_of_succ_lt hi⟩ r x * (canonRep F N (.proj p)).beta i hi x c) = 0 := by
            apply Finset.sum_eq_zero; intro x; exact Fin.elim0 (hdim0 ▸ x)
          rw [hR0]
          dsimp only [inc]
          have ha : i + 1 ≠ p.1 := by omega
          have hb : i + 1 ≠ p.1 + 1 := by omega
          have hc : i + 1 + 1 = p.1 := h3
          simp only [ha, hb, hc, ↓reduceDIte]
          exact congrFun (congrFun (M.beta_beta i (by omega : i + 2 < N)) r)
            ⟨c₀.1, by rw [show (⟨i + 1 + 1, by omega⟩ : Fin N) = ⟨p.1, hpN⟩ from Fin.ext h3]; exact c₀.2⟩
        · have hdim0 : (canonRep F N (.proj p)).dim ⟨i + 1, hi⟩ = 0 := by
            have ha : i + 1 ≠ p.1 := h2
            dsimp only [canonRep]; rw [if_neg ha, if_neg (by intro h; rcases h with h | h <;> omega)]
          exact Fin.elim0 (hdim0 ▸ c)
  -- Verify ret commutes with alpha
  have hret_a : ∀ (i : ℕ) (hi : i + 1 < N),
      matMul (ret ⟨i + 1, hi⟩) (M.alpha i hi) =
      matMul ((canonRep F N (.proj p)).alpha i hi) (ret ⟨i, Nat.lt_of_succ_lt hi⟩) := by
    intro i hi; funext r c; dsimp only [matMul]
    by_cases h1 : i = p.1
    · subst h1
      have hdp : (canonRep F N (.proj p)).dim ⟨p.1, Nat.lt_of_succ_lt hi⟩ = 2 := by simp [canonRep]
      have hsum2 : ∀ f : Fin ((canonRep F N (.proj p)).dim ⟨p.1, Nat.lt_of_succ_lt hi⟩) → F,
          (∑ x, f x) = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
        intro f
        have hfin : ∀ (d : ℕ) (hd : d = 2) (g : Fin d → F), (∑ x, g x) = g ⟨0, by omega⟩ + g ⟨1, by omega⟩ := by
          rintro _ rfl g; exact Fin.sum_univ_two g
        exact hfin _ hdp f
      rw [hsum2]
      dsimp only [ret, canonRep]
      have hne1 : p.1 + 1 ≠ p.1 := by omega
      simp only [↓reduceDIte, hne1, ↓reduceIte, one_ne_zero, one_mul, zero_mul, add_zero]
      dsimp only [wΩ, Ω, matMul]
      rw [Finset.mul_sum]; congr 1; funext x; rw [mul_assoc]
    · by_cases h2 : i + 1 = p.1
      · have hdp_prev : (canonRep F N (.proj p)).dim ⟨i, Nat.lt_of_succ_lt hi⟩ = 1 := by
          simp [canonRep, h1, h2]
        have hsum1 : ∀ f : Fin ((canonRep F N (.proj p)).dim ⟨i, Nat.lt_of_succ_lt hi⟩) → F,
            (∑ x, f x) = f ⟨0, by omega⟩ := by
          intro f
          rw [Finset.sum_eq_single ⟨0, by omega⟩]
          · intro x _ hx; exact absurd (Fin.ext (by have := x.2; omega)) hx
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum1]
        dsimp only [ret, canonRep]
        have hne2 : i ≠ p.1 + 1 := by omega
        simp only [h1, h2, hne2, ↓reduceDIte, ↓reduceIte]
        have hΩα : (∑ x : Fin (M.dim ⟨i + 1, hi⟩),
            wΩ ⟨x.1, by rw [show (⟨p.1, hpN⟩ : Fin N) = ⟨i + 1, hi⟩ from Fin.ext h2.symm]; exact x.2⟩ *
            M.alpha i hi x c) = 0 := by
          have hgen : ∀ (q : ℕ) (hq2 : q + 2 < N) (r' : Fin (M.dim ⟨q + 1, by omega⟩)) (c' : Fin (M.dim ⟨q, by omega⟩)),
              (∑ x : Fin (M.dim ⟨q + 1, by omega⟩),
                matMul (M.beta (q + 1) hq2) (M.alpha (q + 1) hq2) r' x * M.alpha q (by omega) x c') = 0 := by
            intro q hq2 r' c'
            exact congrFun (congrFun (by
              calc matMul (matMul (M.beta (q + 1) hq2) (M.alpha (q + 1) hq2)) (M.alpha q (by omega))
                  = matMul (M.beta (q + 1) hq2) (matMul (M.alpha (q + 1) hq2) (M.alpha q (by omega))) := matMul_assoc _ _ _
                _ = fun _ _ => 0 := by rw [M.alpha_alpha q hq2, matMul_zero_right]) r') c'
          have hΩeq : ∀ (k : ℕ) (hk : k + 1 < N) (hkN : k < N) (heq : k = p.1)
              (x y : Fin (M.dim ⟨k, hkN⟩)),
              Ω ⟨x.1, by rw [show (⟨p.1, hpN⟩ : Fin N) = ⟨k, hkN⟩ from Fin.ext heq.symm]; exact x.2⟩
                ⟨y.1, by rw [show (⟨p.1, hpN⟩ : Fin N) = ⟨k, hkN⟩ from Fin.ext heq.symm]; exact y.2⟩ =
              matMul (M.beta k hk) (M.alpha k hk) x y := by
            rintro k hk hkN rfl x y; rfl
          calc (∑ x : Fin (M.dim ⟨i + 1, hi⟩),
                wΩ ⟨x.1, by rw [show (⟨p.1, hpN⟩ : Fin N) = ⟨i + 1, hi⟩ from Fin.ext h2.symm]; exact x.2⟩ * M.alpha i hi x c)
              = s⁻¹ * (∑ x : Fin (M.dim ⟨i + 1, hi⟩),
                matMul (M.beta (i + 1) (by omega)) (M.alpha (i + 1) (by omega))
                  ⟨r₀.1, by rw [show (⟨i + 1, hi⟩ : Fin N) = ⟨p.1, hpN⟩ from Fin.ext h2]; exact r₀.2⟩ x *
                M.alpha i hi x c) := by
                rw [Finset.mul_sum]; congr 1; funext x; dsimp only [wΩ]; rw [mul_assoc]; congr 1; congr 1
                exact hΩeq (i + 1) (by omega) hi h2 ⟨r₀.1, by rw [show (⟨i + 1, hi⟩ : Fin N) = ⟨p.1, hpN⟩ from Fin.ext h2]; exact r₀.2⟩ x
            _ = 0 := by rw [hgen i (by omega) _ c, mul_zero]
        by_cases hr0 : r.1 = 0
        · simp only [hr0, ↓reduceIte, zero_ne_one, zero_mul]; exact hΩα
        · have hdp : (canonRep F N (.proj p)).dim ⟨i + 1, hi⟩ = 2 := by simp [canonRep, h2]
          have hr1 : r.1 = 1 := by have := r.2; omega
          simp only [hr1, one_ne_zero, ↓reduceIte, one_mul]
          simp_rw [sub_mul, Finset.sum_sub_distrib]
          have h2nd : (∑ x, wv * wΩ ⟨x.1, by rw [show (⟨p.1, hpN⟩ : Fin N) = ⟨i + 1, hi⟩ from Fin.ext h2.symm]; exact x.2⟩ * M.alpha i hi x c) = 0 := by
            calc (∑ x, wv * wΩ ⟨x.1, _⟩ * M.alpha i hi x c)
                = wv * (∑ x, wΩ ⟨x.1, _⟩ * M.alpha i hi x c) := by
                  rw [Finset.mul_sum]; congr 1; funext x; rw [mul_assoc]
              _ = 0 := by rw [hΩα, mul_zero]
          rw [h2nd, sub_zero]
          rw [Finset.sum_eq_single ⟨r₀.1, by rw [show (⟨i + 1, hi⟩ : Fin N) = ⟨p.1, hpN⟩ from Fin.ext h2]; exact r₀.2⟩]
          · dsimp only [w]; simp
          · intro x _ hx
            dsimp only [w]
            have hx' : (⟨x.1, by rw [show (⟨p.1, hpN⟩ : Fin N) = ⟨i + 1, hi⟩ from Fin.ext h2.symm]; exact x.2⟩ : Fin (M.dim ⟨p.1, hpN⟩)) ≠ r₀ :=
              fun heq => hx (Fin.ext (congrArg (Fin.val : Fin (M.dim ⟨p.1, hpN⟩) → ℕ) heq))
            simp [hx']
          · intro h; exact absurd (Finset.mem_univ _) h
      · by_cases h3 : i + 2 = p.1
        · have hdim0 : (canonRep F N (.proj p)).dim ⟨i, Nat.lt_of_succ_lt hi⟩ = 0 := by
            have ha : i ≠ p.1 := by omega
            dsimp only [canonRep]; rw [if_neg ha, if_neg (by intro h; rcases h with h | h <;> omega)]
          have hR0 : (∑ x : Fin ((canonRep F N (.proj p)).dim ⟨i, Nat.lt_of_succ_lt hi⟩),
              (canonRep F N (.proj p)).alpha i hi r x * ret ⟨i, Nat.lt_of_succ_lt hi⟩ x c) = 0 := by
            apply Finset.sum_eq_zero; intro x; exact Fin.elim0 (hdim0 ▸ x)
          rw [hR0]
          dsimp only [ret]
          have ha : i + 1 ≠ p.1 := by omega
          have hb : i + 1 ≠ p.1 + 1 := by omega
          have hc : i + 1 + 1 = p.1 := h3
          simp only [ha, hb, hc, ↓reduceDIte]
          calc (∑ x, s⁻¹ * M.alpha (i + 1) (by omega) ⟨r₀.1, _⟩ x * M.alpha i hi x c)
              = s⁻¹ * (∑ x, M.alpha (i + 1) (by omega) ⟨r₀.1, _⟩ x * M.alpha i hi x c) := by
                rw [Finset.mul_sum]; congr 1; funext x; rw [mul_assoc]
            _ = 0 := by
                have h0 := congrFun (congrFun (M.alpha_alpha i (by omega : i + 2 < N))
                  ⟨r₀.1, by rw [show (⟨i + 1 + 1, by omega⟩ : Fin N) = ⟨p.1, hpN⟩ from Fin.ext h3]; exact r₀.2⟩) c
                dsimp only [matMul] at h0
                rw [h0, mul_zero]
        · have hdim0 : (canonRep F N (.proj p)).dim ⟨i + 1, hi⟩ = 0 := by
            have ha : i + 1 ≠ p.1 := h2
            dsimp only [canonRep]; rw [if_neg ha, if_neg (by intro h; rcases h with h | h <;> omega)]
          exact Fin.elim0 (hdim0 ▸ r)
  -- Verify ret commutes with beta
  have hret_b : ∀ (i : ℕ) (hi : i + 1 < N),
      matMul (ret ⟨i, Nat.lt_of_succ_lt hi⟩) (M.beta i hi) =
      matMul ((canonRep F N (.proj p)).beta i hi) (ret ⟨i + 1, hi⟩) := by
    intro i hi; funext r c; dsimp only [matMul]
    by_cases h1 : i = p.1
    · subst h1
      have hdp1 : (canonRep F N (.proj p)).dim ⟨p.1 + 1, hi⟩ = 1 := by
        simp [canonRep]
      have hsum1 : ∀ f : Fin ((canonRep F N (.proj p)).dim ⟨p.1 + 1, hi⟩) → F,
          (∑ x, f x) = f ⟨0, by omega⟩ := by
        intro f
        rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · intro x _ hx; exact absurd (Fin.ext (by have := x.2; omega)) hx
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum1]
      dsimp only [ret, canonRep]
      have hne1 : p.1 + 1 ≠ p.1 := by omega
      simp only [↓reduceDIte, hne1]
      have hwΩβ : (∑ x, wΩ x * M.beta p.1 hi x c) = 0 := by
        have h0 := congrFun (congrFun hΩβp r₀) c
        dsimp only [matMul] at h0
        calc (∑ x, wΩ x * M.beta p.1 hi x c) = s⁻¹ * (∑ x, Ω r₀ x * M.beta p.1 hi x c) := by
              rw [Finset.mul_sum]; congr 1; funext x; dsimp only [wΩ]; rw [mul_assoc]
          _ = 0 := by rw [h0, mul_zero]
      by_cases hr0 : r.1 = 0
      · simp only [hr0, ↓reduceIte, zero_ne_one, zero_mul]; exact hwΩβ
      · have hdp : (canonRep F N (.proj p)).dim ⟨p.1, Nat.lt_of_succ_lt hi⟩ = 2 := by simp [canonRep]
        have hr1 : r.1 = 1 := by have := r.2; omega
        simp only [hr1, one_ne_zero, ↓reduceIte, one_mul]
        simp_rw [sub_mul, Finset.sum_sub_distrib]
        have h2nd : (∑ x, wv * wΩ x * M.beta p.1 hi x c) = 0 := by
          calc (∑ x, wv * wΩ x * M.beta p.1 hi x c) = wv * (∑ x, wΩ x * M.beta p.1 hi x c) := by
                rw [Finset.mul_sum]; congr 1; funext x; rw [mul_assoc]
            _ = 0 := by rw [hwΩβ, mul_zero]
        rw [h2nd, sub_zero]
        rw [Finset.sum_eq_single r₀]
        · dsimp only [w]; simp
        · intro x _ hx; dsimp only [w]; simp [hx]
        · intro h; exact absurd (Finset.mem_univ _) h
    · by_cases h2 : i + 1 = p.1
      · have hdp : (canonRep F N (.proj p)).dim ⟨i + 1, hi⟩ = 2 := by simp [canonRep, h2]
        have hsum2 : ∀ f : Fin ((canonRep F N (.proj p)).dim ⟨i + 1, hi⟩) → F,
            (∑ x, f x) = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
          intro f
          have hfin : ∀ (d : ℕ) (hd : d = 2) (g : Fin d → F), (∑ x, g x) = g ⟨0, by omega⟩ + g ⟨1, by omega⟩ := by
            rintro _ rfl g; exact Fin.sum_univ_two g
          exact hfin _ hdp f
        rw [hsum2]
        dsimp only [ret, canonRep]
        have hne2 : i ≠ p.1 + 1 := by omega
        simp only [h1, h2, hne2, ↓reduceDIte, ↓reduceIte, one_ne_zero, one_mul, zero_mul, add_zero]
        calc (∑ x, s⁻¹ * M.alpha i hi ⟨r₀.1, _⟩ x * M.beta i hi x c)
            = s⁻¹ * (∑ x, M.alpha i hi ⟨r₀.1, _⟩ x * M.beta i hi x c) := by
              rw [Finset.mul_sum]; congr 1; funext x; rw [mul_assoc]
          _ = wΩ ⟨c.1, by rw [show (⟨p.1, hpN⟩ : Fin N) = ⟨i + 1, hi⟩ from Fin.ext h2.symm]; exact c.2⟩ := by
              dsimp only [wΩ]
              congr 1
              exact hcomm_prev i h2 r₀ ⟨c.1, by rw [show (⟨p.1, hpN⟩ : Fin N) = ⟨i + 1, hi⟩ from Fin.ext h2.symm]; exact c.2⟩
      · by_cases h3 : i = p.1 + 1
        · have hdim0 : (canonRep F N (.proj p)).dim ⟨i + 1, hi⟩ = 0 := by
            have ha : i + 1 ≠ p.1 := by omega
            dsimp only [canonRep]; rw [if_neg ha, if_neg (by intro h; rcases h with h | h <;> omega)]
          have hR0 : (∑ x : Fin ((canonRep F N (.proj p)).dim ⟨i + 1, hi⟩),
              (canonRep F N (.proj p)).beta i hi r x * ret ⟨i + 1, hi⟩ x c) = 0 := by
            apply Finset.sum_eq_zero; intro x; exact Fin.elim0 (hdim0 ▸ x)
          rw [hR0]
          dsimp only [ret]
          have hne1 : p.1 + 1 ≠ p.1 := by omega
          simp only [h3, hne1, ↓reduceDIte]
          have hgen : ∀ (k : ℕ) (hk : k + 1 < N) (heq : k = p.1 + 1) (c' : Fin (M.dim ⟨k + 1, hk⟩)),
              (∑ x : Fin (M.dim ⟨k, Nat.lt_of_succ_lt hk⟩),
                s⁻¹ * M.beta p.1 hp1 r₀ ⟨x.1, by rw [show (⟨p.1 + 1, hp1⟩ : Fin N) = ⟨k, Nat.lt_of_succ_lt hk⟩ from Fin.ext heq.symm]; exact x.2⟩ *
                M.beta k hk x c') = 0 := by
            rintro k hk rfl c'
            calc (∑ x, s⁻¹ * M.beta p.1 hp1 r₀ x * M.beta (p.1 + 1) hk x c')
                = s⁻¹ * (∑ x, M.beta p.1 hp1 r₀ x * M.beta (p.1 + 1) hk x c') := by
                  rw [Finset.mul_sum]; congr 1; funext x; rw [mul_assoc]
              _ = 0 := by
                  have h0 := congrFun (congrFun (M.beta_beta p.1 hk) r₀) c'
                  dsimp only [matMul] at h0
                  rw [h0, mul_zero]
          exact hgen i hi h3 c
        · have hdim0 : (canonRep F N (.proj p)).dim ⟨i, Nat.lt_of_succ_lt hi⟩ = 0 := by
            dsimp only [canonRep]; rw [if_neg h1, if_neg (by intro h; rcases h with h | h <;> omega)]
          exact Fin.elim0 (hdim0 ▸ r)
  rcases blockRep_split_retract (canonRep F N (.proj p)) M inc ret hri hinc_a hinc_b hret_a hret_b with
    ⟨M₂, hdim2, ⟨iso⟩⟩
  refine ⟨M₂, ?_, ⟨iso⟩⟩
  have hdim_eq : ∀ j : Fin N, M.dim j = (canonRep F N (.proj p)).dim j + M₂.dim j :=
    blockRepIso_dim_eq iso
  have htot : totalDim M = totalDim (canonRep F N (.proj p)) + totalDim M₂ := by
    dsimp only [totalDim]
    rw [← Finset.sum_add_distrib]
    congr 1; funext j; exact hdim_eq j
  have hpos : 0 < totalDim (canonRep F N (.proj p)) := by
    dsimp only [totalDim]
    have hle : (canonRep F N (.proj p)).dim ⟨p.1, hpN⟩ ≤ ∑ j : Fin N, (canonRep F N (.proj p)).dim j :=
      fin_le_sum (canonRep F N (.proj p)).dim ⟨p.1, hpN⟩
    have h2 : (canonRep F N (.proj p)).dim ⟨p.1, hpN⟩ = 2 := by simp [canonRep]
    omega
  omega

private def IsRad2Zero {F : Type 0} [Field F] [DecidableEq F] {N : ℕ} (M : BlockRep F N) : Prop :=
  ∀ p : Fin (N - 1), matMul (M.beta p.1 (by omega)) (M.alpha p.1 (by omega)) = fun _ _ => 0

private lemma peel_all_proj {F : Type 0} [Field F] [DecidableEq F] {N : ℕ}
    (M : BlockRep F N) :
    ∃ (ps : List (IndecIdx N)) (R : BlockRep F N),
      IsRad2Zero R ∧
      Nonempty (BlockRepIso M (blockDirectSum (blockDirectSumList (ps.map (canonRep F N))) R)) := by
  suffices h : ∀ (k : ℕ) (M : BlockRep F N), totalDim M ≤ k →
      ∃ (ps : List (IndecIdx N)) (R : BlockRep F N),
        IsRad2Zero R ∧
        Nonempty (BlockRepIso M (blockDirectSum (blockDirectSumList (ps.map (canonRep F N))) R)) from
    h (totalDim M) M le_rfl
  intro k
  induction k with
  | zero =>
    intro M hM
    have h0 : ∀ j : Fin N, M.dim j = 0 := by
      intro j
      have hle : M.dim j ≤ totalDim M := fin_le_sum M.dim j
      omega
    refine ⟨[], M, ?_, ⟨blockRepIso_symm (blockDirectSum_zero_left M)⟩⟩
    intro p; funext r; exact Fin.elim0 (h0 ⟨p.1, by omega⟩ ▸ r)
  | succ k ih =>
    intro M hM
    by_cases hrad : ∀ p : Fin (N - 1),
        ∀ r c : Fin (M.dim ⟨p.1, by omega⟩),
          matMul (M.beta p.1 (by omega)) (M.alpha p.1 (by omega)) r c = 0
    · refine ⟨[], M, ?_, ⟨blockRepIso_symm (blockDirectSum_zero_left M)⟩⟩
      intro p; funext r c; exact hrad p r c
    · have hex : ∃ p : Fin (N - 1),
          matMul (M.beta p.1 (by omega)) (M.alpha p.1 (by omega)) ≠ fun _ _ => 0 := by
        have h1 : ∃ p : Fin (N - 1), ¬ ∀ r c : Fin (M.dim ⟨p.1, by omega⟩),
            matMul (M.beta p.1 (by omega)) (M.alpha p.1 (by omega)) r c = 0 := by
          apply exists_fin_of_not_forall; intro hall; apply hrad
          intro p r c; by_contra hne; exact hall p (fun h => hne (h r c))
        rcases h1 with ⟨p, hp⟩
        exact ⟨p, fun heq => hp (fun r c => congrFun (congrFun heq r) c)⟩
      rcases hex with ⟨p, hp⟩
      rcases peel_one_proj M p hp with ⟨M₂, hlt, ⟨iso1⟩⟩
      rcases ih M₂ (by omega) with ⟨ps, R, hradR, ⟨iso2⟩⟩
      refine ⟨.proj p :: ps, R, hradR, ⟨?_⟩⟩
      exact blockRepIso_trans iso1
        (blockRepIso_trans (blockDirectSum_congr (blockRepIso_refl _) iso2)
          (blockRepIso_symm (blockDirectSum_assoc (canonRep F N (.proj p))
            (blockDirectSumList (ps.map (canonRep F N))) R)))

private def IsAltRep {F : Type 0} [Field F] [DecidableEq F] {N : ℕ} (par : ℕ) (M : BlockRep F N) : Prop :=
  (∀ (i : ℕ) (hi : i + 1 < N), i % 2 ≠ par → M.alpha i hi = fun _ _ => 0) ∧
  (∀ (i : ℕ) (hi : i + 1 < N), i % 2 = par → M.beta i hi = fun _ _ => 0)

private lemma rad2_split {F : Type 0} [Field F] [DecidableEq F] {N : ℕ}
    (M : BlockRep F N) (hrad : IsRad2Zero M) :
    ∃ (M0 M1 : BlockRep F N),
      IsAltRep 0 M0 ∧ IsAltRep 1 M1 ∧
      Nonempty (BlockRepIso M (blockDirectSum M0 M1)) := by
  -- From IsRad2Zero, all α_i β_i = 0 as well
  have hαβ : ∀ (i : ℕ) (hi : i + 1 < N), matMul (M.alpha i hi) (M.beta i hi) = fun _ _ => 0 := by
    intro i hi
    by_cases hi2 : i + 2 < N
    · rw [M.comm_interior i hi2]; exact hrad ⟨i + 1, by omega⟩
    · have hN2 : 2 ≤ N := by omega
      have hgen : ∀ (k : ℕ) (hk : k + 1 < N), k = N - 2 →
          matMul (M.alpha k hk) (M.beta k hk) = fun _ _ => 0 := by
        rintro k hk rfl; exact M.alpha_beta_top hN2
      exact hgen i hi (by omega)
  -- At each vertex j, stack outgoing arrows [α_j ; β_{j-1}] into a single matrix outMat j
  let outRows : Fin N → ℕ := fun j =>
    (if h1 : j.1 + 1 < N then M.dim ⟨j.1 + 1, h1⟩ else 0) +
    (if h2 : 0 < j.1 then M.dim ⟨j.1 - 1, by omega⟩ else 0)
  let outMat : ∀ j : Fin N, Fin (outRows j) → Fin (M.dim j) → F := fun j r c =>
    if h1 : j.1 + 1 < N then
      if hr : r.1 < M.dim ⟨j.1 + 1, h1⟩ then M.alpha j.1 h1 ⟨r.1, hr⟩ c
      else if h2 : 0 < j.1 then
        M.beta (j.1 - 1) (by omega)
          ⟨r.1 - M.dim ⟨j.1 + 1, h1⟩, by
            have hr2 : r.1 < M.dim ⟨j.1 + 1, h1⟩ + M.dim ⟨j.1 - 1, by omega⟩ := by
              have := r.2; dsimp only [outRows] at this; simp only [h1, h2, ↓reduceDIte] at this; exact this
            omega⟩
          ⟨c.1, by rw [show (⟨j.1 - 1 + 1, by omega⟩ : Fin N) = j from Fin.ext (show j.1 - 1 + 1 = j.1 by omega)]; exact c.2⟩
      else 0
    else if h2 : 0 < j.1 then
      M.beta (j.1 - 1) (by omega)
        ⟨r.1, by
          have hr2 : r.1 < M.dim ⟨j.1 - 1, by omega⟩ := by
            have := r.2; dsimp only [outRows] at this; simp only [h1, h2, ↓reduceDIte, zero_add] at this; exact this
          exact hr2⟩
        ⟨c.1, by rw [show (⟨j.1 - 1 + 1, by omega⟩ : Fin N) = j from Fin.ext (show j.1 - 1 + 1 = j.1 by omega)]; exact c.2⟩
    else 0
  -- Split V_j = C_j ⊕ K_j where K_j = ker(outMat j)
  have hksplit : ∀ j : Fin N,
      ∃ s : Σ (r : ℕ),
        (Fin (M.dim j) → Fin r → F) × (Fin r → Fin (M.dim j) → F) ×
        (Fin (M.dim j) → Fin (M.dim j - r) → F) × (Fin (M.dim j - r) → Fin (M.dim j) → F) ×
        (Fin r → Fin (outRows j) → F),
        s.1 ≤ M.dim j ∧
        matMul s.2.2.1 s.2.1 = matId ∧
        matMul s.2.2.2.2.1 s.2.2.2.1 = matId ∧
        matMul s.2.2.1 s.2.2.2.1 = (fun _ _ => 0) ∧
        matMul s.2.2.2.2.1 s.2.1 = (fun _ _ => 0) ∧
        (∀ x y : Fin (M.dim j), matMul s.2.1 s.2.2.1 x y + matMul s.2.2.2.1 s.2.2.2.2.1 x y = matId x y) ∧
        matMul (outMat j) s.2.2.2.1 = (fun _ _ => 0) ∧
        s.2.2.1 = matMul s.2.2.2.2.2 (outMat j) := by
    intro j
    rcases mat_ker_split (M.dim j) (outRows j) (outMat j) with
      ⟨r, hle, incC, retC, incK, retK, L, h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨⟨r, incC, retC, incK, retK, L⟩, hle, h1, h2, h3, h4, h5, h6, h7⟩
  rcases fin_forall_exists hksplit with ⟨S, hS⟩
  let rDim := fun j => (S j).1
  let incC := fun j => (S j).2.1
  let retC := fun j => (S j).2.2.1
  let incK := fun j => (S j).2.2.2.1
  let retK := fun j => (S j).2.2.2.2.1
  let Lmat := fun j => (S j).2.2.2.2.2
  have hle : ∀ j, rDim j ≤ M.dim j := fun j => (hS j).1
  have hCC : ∀ j, matMul (retC j) (incC j) = matId := fun j => (hS j).2.1
  have hKK : ∀ j, matMul (retK j) (incK j) = matId := fun j => (hS j).2.2.1
  have hCK : ∀ j, matMul (retC j) (incK j) = fun _ _ => 0 := fun j => (hS j).2.2.2.1
  have hKC : ∀ j, matMul (retK j) (incC j) = fun _ _ => 0 := fun j => (hS j).2.2.2.2.1
  have hsum : ∀ j x y, matMul (incC j) (retC j) x y + matMul (incK j) (retK j) x y = matId x y :=
    fun j => (hS j).2.2.2.2.2.1
  have houtK : ∀ j, matMul (outMat j) (incK j) = fun _ _ => 0 := fun j => (hS j).2.2.2.2.2.2.1
  have hretC_L : ∀ j, retC j = matMul (Lmat j) (outMat j) := fun j => (hS j).2.2.2.2.2.2.2
  -- Extract α_i * incK_i = 0 and β_i * incK_{i+1} = 0
  have hαK : ∀ (i : ℕ) (hi : i + 1 < N),
      matMul (M.alpha i hi) (incK ⟨i, Nat.lt_of_succ_lt hi⟩) = fun _ _ => 0 := by
    intro i hi; funext r c
    have h := congrFun (congrFun (houtK ⟨i, Nat.lt_of_succ_lt hi⟩)
      ⟨r.1, by dsimp only [outRows]; simp only [hi, ↓reduceDIte]; omega⟩) c
    dsimp only [matMul, outMat] at h
    simp only [hi, r.2, ↓reduceDIte] at h
    exact h
  have hβK : ∀ (i : ℕ) (hi : i + 1 < N),
      matMul (M.beta i hi) (incK ⟨i + 1, hi⟩) = fun _ _ => 0 := by
    intro i hi; funext r c
    by_cases hi2 : i + 1 + 1 < N
    · have h := congrFun (congrFun (houtK ⟨i + 1, hi⟩)
        ⟨M.dim ⟨i + 1 + 1, hi2⟩ + r.1, by
          dsimp only [outRows]; simp only [hi2, Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel]; omega⟩) c
      dsimp only [matMul, outMat] at h
      have hnot : ¬(M.dim ⟨i + 1 + 1, hi2⟩ + r.1 < M.dim ⟨i + 1 + 1, hi2⟩) := by omega
      simp only [hi2, hnot, Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel_left] at h
      exact h
    · have h := congrFun (congrFun (houtK ⟨i + 1, hi⟩)
        ⟨r.1, by
          dsimp only [outRows]; simp only [hi2, Nat.zero_lt_succ, ↓reduceDIte, zero_add, Nat.add_sub_cancel]; exact r.2⟩) c
      dsimp only [matMul, outMat] at h
      simp only [hi2, Nat.zero_lt_succ, ↓reduceDIte] at h
      exact h
  -- Extract retC_{i+1} * α_i = 0 and retC_i * β_i = 0 (since outMat * α = 0 and outMat * β = 0 by rad² = 0)
  have houtα : ∀ (i : ℕ) (hi : i + 1 < N),
      matMul (outMat ⟨i + 1, hi⟩) (M.alpha i hi) = fun _ _ => 0 := by
    intro i hi; funext r c; dsimp only [matMul, outMat]
    by_cases hi2 : i + 1 + 1 < N
    · simp only [hi2, ↓reduceDIte]
      by_cases hr : r.1 < M.dim ⟨i + 1 + 1, hi2⟩
      · simp only [hr, ↓reduceDIte]
        exact congrFun (congrFun (M.alpha_alpha i hi2) ⟨r.1, hr⟩) c
      · simp only [hr, Nat.zero_lt_succ, ↓reduceDIte]
        have hr2 : r.1 < M.dim ⟨i + 1 + 1, hi2⟩ + M.dim ⟨i, by omega⟩ := by
          have := r.2; dsimp only [outRows] at this; simp only [hi2, Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel] at this; exact this
        exact congrFun (congrFun (hrad ⟨i, by omega⟩) ⟨r.1 - M.dim ⟨i + 1 + 1, hi2⟩, by
          have : r.1 - M.dim ⟨i + 1 + 1, hi2⟩ < M.dim ⟨i, by omega⟩ := by omega
          exact this⟩) c
    · simp only [hi2, Nat.zero_lt_succ, ↓reduceDIte]
      exact congrFun (congrFun (hrad ⟨i, by omega⟩) ⟨r.1, by have := r.2; dsimp only [outRows] at this; simp only [hi2, Nat.zero_lt_succ, ↓reduceDIte, zero_add, Nat.add_sub_cancel] at this; exact this⟩) c
  have houtβ : ∀ (i : ℕ) (hi : i + 1 < N),
      matMul (outMat ⟨i, Nat.lt_of_succ_lt hi⟩) (M.beta i hi) = fun _ _ => 0 := by
    intro i hi; funext r c; dsimp only [matMul, outMat]
    simp only [hi, ↓reduceDIte]
    by_cases hr : r.1 < M.dim ⟨i + 1, hi⟩
    · simp only [hr, ↓reduceDIte]
      exact congrFun (congrFun (hαβ i hi) ⟨r.1, hr⟩) c
    · simp only [hr, ↓reduceDIte]
      by_cases hi0 : 0 < i
      · simp only [hi0, ↓reduceDIte]
        have hr2 : r.1 < M.dim ⟨i + 1, hi⟩ + M.dim ⟨i - 1, by omega⟩ := by
          have := r.2; dsimp only [outRows] at this; simp only [hi, hi0, ↓reduceDIte] at this; exact this
        have hgen : ∀ (q : ℕ) (hq : q + 2 < N) (r' : Fin (M.dim ⟨q, by omega⟩)) (c' : Fin (M.dim ⟨q + 1 + 1, hq⟩)),
            (∑ x : Fin (M.dim ⟨q + 1, Nat.lt_of_succ_lt hq⟩),
              M.beta q (Nat.lt_of_succ_lt hq) r' x * M.beta (q + 1) hq x c') = 0 := by
          intro q hq r' c'; exact congrFun (congrFun (M.beta_beta q hq) r') c'
        have hqeq : (i - 1) + 1 = i := by omega
        have h0 := hgen (i - 1) (by omega) ⟨r.1 - M.dim ⟨i + 1, hi⟩, by omega⟩
          ⟨c.1, by rw [show (⟨i - 1 + 1 + 1, by omega⟩ : Fin N) = ⟨i + 1, hi⟩ from Fin.ext (show i - 1 + 1 + 1 = i + 1 by omega)]; exact c.2⟩
        refine Eq.trans ?_ h0
        refine Finset.sum_bij (fun x _ => ⟨x.1, by rw [show (⟨i - 1 + 1, by omega⟩ : Fin N) = ⟨i, Nat.lt_of_succ_lt hi⟩ from Fin.ext hqeq]; exact x.2⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin (M.dim ⟨i - 1 + 1, by omega⟩) → ℕ) h))
          (fun y _ => ⟨⟨y.1, by rw [show (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin N) = ⟨i - 1 + 1, by omega⟩ from Fin.ext hqeq.symm]; exact y.2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun x _ => by
            congr 1
            have hm : ∀ (k : ℕ) (hk : k + 1 < N) (heq : k = i) (a : Fin (M.dim ⟨i, Nat.lt_of_succ_lt hi⟩)) (b : Fin (M.dim ⟨i + 1, hi⟩)),
                M.beta i hi a b =
                M.beta k hk ⟨a.1, by rw [show (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin N) = ⟨i, Nat.lt_of_succ_lt hi⟩ from Fin.ext heq]; exact a.2⟩
                  ⟨b.1, by rw [show (⟨k + 1, hk⟩ : Fin N) = ⟨i + 1, hi⟩ from Fin.ext (show k + 1 = i + 1 by omega)]; exact b.2⟩ := by
              rintro k hk rfl a b; rfl
            exact hm (i - 1 + 1) (by omega) hqeq x c)
      · simp only [hi0, ↓reduceDIte, zero_mul, Finset.sum_const_zero]
  have hretCα : ∀ (i : ℕ) (hi : i + 1 < N),
      matMul (retC ⟨i + 1, hi⟩) (M.alpha i hi) = fun _ _ => 0 := by
    intro i hi; rw [hretC_L, matMul_assoc, houtα i hi, matMul_zero_right]
  have hretCβ : ∀ (i : ℕ) (hi : i + 1 < N),
      matMul (retC ⟨i, Nat.lt_of_succ_lt hi⟩) (M.beta i hi) = fun _ _ => 0 := by
    intro i hi; rw [hretC_L, matMul_assoc, houtβ i hi, matMul_zero_right]
  -- Define M0 (even j: C_j, odd j: K_j) and M1 (even j: K_j, odd j: C_j)
  let dim0 : Fin N → ℕ := fun j => if j.1 % 2 = 0 then rDim j else M.dim j - rDim j
  let dim1 : Fin N → ℕ := fun j => if j.1 % 2 = 0 then M.dim j - rDim j else rDim j
  let inc0 : ∀ j : Fin N, Fin (M.dim j) → Fin (dim0 j) → F := fun j r c =>
    if h : j.1 % 2 = 0 then incC j r ⟨c.1, by have := c.2; dsimp only [dim0] at this; simp only [h, ↓reduceIte] at this; exact this⟩
    else incK j r ⟨c.1, by have := c.2; dsimp only [dim0] at this; simp only [h, ↓reduceIte] at this; exact this⟩
  let ret0 : ∀ j : Fin N, Fin (dim0 j) → Fin (M.dim j) → F := fun j r c =>
    if h : j.1 % 2 = 0 then retC j ⟨r.1, by have := r.2; dsimp only [dim0] at this; simp only [h, ↓reduceIte] at this; exact this⟩ c
    else retK j ⟨r.1, by have := r.2; dsimp only [dim0] at this; simp only [h, ↓reduceIte] at this; exact this⟩ c
  let inc1 : ∀ j : Fin N, Fin (M.dim j) → Fin (dim1 j) → F := fun j r c =>
    if h : j.1 % 2 = 0 then incK j r ⟨c.1, by have := c.2; dsimp only [dim1] at this; simp only [h, ↓reduceIte] at this; exact this⟩
    else incC j r ⟨c.1, by have := c.2; dsimp only [dim1] at this; simp only [h, ↓reduceIte] at this; exact this⟩
  let ret1 : ∀ j : Fin N, Fin (dim1 j) → Fin (M.dim j) → F := fun j r c =>
    if h : j.1 % 2 = 0 then retK j ⟨r.1, by have := r.2; dsimp only [dim1] at this; simp only [h, ↓reduceIte] at this; exact this⟩ c
    else retC j ⟨r.1, by have := r.2; dsimp only [dim1] at this; simp only [h, ↓reduceIte] at this; exact this⟩ c
  let M0 : BlockRep F N :=
    { dim := dim0
      alpha := fun i hi => if i % 2 = 0 then matMul (matMul (ret0 ⟨i + 1, hi⟩) (M.alpha i hi)) (inc0 ⟨i, Nat.lt_of_succ_lt hi⟩) else fun _ _ => 0
      beta := fun i hi => if i % 2 = 1 then matMul (matMul (ret0 ⟨i, Nat.lt_of_succ_lt hi⟩) (M.beta i hi)) (inc0 ⟨i + 1, hi⟩) else fun _ _ => 0
      alpha_alpha := fun i _ => by
        by_cases h : i % 2 = 0
        · have h1 : ¬((i + 1) % 2 = 0) := by omega
          simp only [h, h1, ↓reduceIte]; exact matMul_zero_left _
        · simp only [h, ↓reduceIte]; exact matMul_zero_right _
      beta_beta := fun i _ => by
        by_cases h : i % 2 = 1
        · have h1 : ¬((i + 1) % 2 = 1) := by omega
          simp only [h, h1, ↓reduceIte]; exact matMul_zero_right _
        · simp only [h, ↓reduceIte]; exact matMul_zero_left _
      comm_interior := fun i _ => by
        by_cases h : i % 2 = 0
        · have h2 : ¬((i + 1) % 2 = 0) := by omega
          simp only [h, h2, ↓reduceIte, zero_ne_one]; rw [matMul_zero_right, matMul_zero_right]
        · have h1 : i % 2 = 1 := by omega
          have h2 : ¬((i + 1) % 2 = 1) := by omega
          simp only [h1, h2, ↓reduceIte, one_ne_zero]; rw [matMul_zero_left, matMul_zero_left]
      alpha_beta_top := fun _ => by
        by_cases h : (N - 2) % 2 = 0
        · simp only [h, ↓reduceIte, zero_ne_one]; exact matMul_zero_right _
        · simp only [h, ↓reduceIte]; exact matMul_zero_left _ }
  let M1 : BlockRep F N :=
    { dim := dim1
      alpha := fun i hi => if i % 2 = 1 then matMul (matMul (ret1 ⟨i + 1, hi⟩) (M.alpha i hi)) (inc1 ⟨i, Nat.lt_of_succ_lt hi⟩) else fun _ _ => 0
      beta := fun i hi => if i % 2 = 0 then matMul (matMul (ret1 ⟨i, Nat.lt_of_succ_lt hi⟩) (M.beta i hi)) (inc1 ⟨i + 1, hi⟩) else fun _ _ => 0
      alpha_alpha := fun i _ => by
        by_cases h : i % 2 = 1
        · have h1 : ¬((i + 1) % 2 = 1) := by omega
          simp only [h, h1, ↓reduceIte]; exact matMul_zero_left _
        · simp only [h, ↓reduceIte]; exact matMul_zero_right _
      beta_beta := fun i _ => by
        by_cases h : i % 2 = 0
        · have h1 : ¬((i + 1) % 2 = 0) := by omega
          simp only [h, h1, ↓reduceIte]; exact matMul_zero_right _
        · simp only [h, ↓reduceIte]; exact matMul_zero_left _
      comm_interior := fun i _ => by
        by_cases h : i % 2 = 1
        · have h2 : ¬((i + 1) % 2 = 1) := by omega
          simp only [h, h2, ↓reduceIte, one_ne_zero]; rw [matMul_zero_right, matMul_zero_right]
        · have h1 : i % 2 = 0 := by omega
          have h2 : ¬((i + 1) % 2 = 0) := by omega
          simp only [h1, h2, ↓reduceIte, zero_ne_one]; rw [matMul_zero_left, matMul_zero_left]
      alpha_beta_top := fun _ => by
        by_cases h : (N - 2) % 2 = 1
        · simp only [h, ↓reduceIte, one_ne_zero]; exact matMul_zero_right _
        · simp only [h, ↓reduceIte]; exact matMul_zero_left _ }
  refine ⟨M0, M1, ?_, ?_, ⟨?_⟩⟩
  · constructor
    · intro i hi hne; dsimp only [M0]; rw [if_neg hne]
    · intro i hi heq; dsimp only [M0]; rw [if_neg (by omega)]
  · constructor
    · intro i hi hne; dsimp only [M1]; rw [if_neg hne]
    · intro i hi heq; dsimp only [M1]; rw [if_neg (by omega)]
  -- Build BlockRepIso M (blockDirectSum M0 M1)
  have hsum01 : ∀ j x y, matMul (inc0 j) (ret0 j) x y + matMul (inc1 j) (ret1 j) x y = matId x y := by
    intro j x y
    by_cases hj : j.1 % 2 = 0
    · have h0 : matMul (inc0 j) (ret0 j) x y = matMul (incC j) (retC j) x y := by
        dsimp only [matMul, inc0, ret0]
        refine Finset.sum_bij (fun k _ => ⟨k.1, by have hk := k.2; dsimp only [dim0, rDim] at hk; simp only [hj, ↓reduceIte] at hk; exact hk⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin (S j).1 → ℕ) h))
          (fun k _ => ⟨⟨k.1, by dsimp only [dim0, rDim]; simp only [hj, ↓reduceIte]; exact k.2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun _ _ => by simp only [hj, ↓reduceDIte])
      have h1 : matMul (inc1 j) (ret1 j) x y = matMul (incK j) (retK j) x y := by
        dsimp only [matMul, inc1, ret1]
        refine Finset.sum_bij (fun k _ => ⟨k.1, by have hk := k.2; dsimp only [dim1, rDim] at hk; simp only [hj, ↓reduceIte] at hk; exact hk⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin (M.dim j - (S j).1) → ℕ) h))
          (fun k _ => ⟨⟨k.1, by dsimp only [dim1, rDim]; simp only [hj, ↓reduceIte]; exact k.2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun _ _ => by simp only [hj, ↓reduceDIte])
      rw [h0, h1]; exact hsum j x y
    · have h0 : matMul (inc0 j) (ret0 j) x y = matMul (incK j) (retK j) x y := by
        dsimp only [matMul, inc0, ret0]
        refine Finset.sum_bij (fun k _ => ⟨k.1, by have hk := k.2; dsimp only [dim0, rDim] at hk; simp only [hj, ↓reduceIte] at hk; exact hk⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin (M.dim j - (S j).1) → ℕ) h))
          (fun k _ => ⟨⟨k.1, by dsimp only [dim0, rDim]; simp only [hj, ↓reduceIte]; exact k.2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun _ _ => by simp only [hj, ↓reduceDIte])
      have h1 : matMul (inc1 j) (ret1 j) x y = matMul (incC j) (retC j) x y := by
        dsimp only [matMul, inc1, ret1]
        refine Finset.sum_bij (fun k _ => ⟨k.1, by have hk := k.2; dsimp only [dim1, rDim] at hk; simp only [hj, ↓reduceIte] at hk; exact hk⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin (S j).1 → ℕ) h))
          (fun k _ => ⟨⟨k.1, by dsimp only [dim1, rDim]; simp only [hj, ↓reduceIte]; exact k.2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun _ _ => by simp only [hj, ↓reduceDIte])
      rw [h0, h1, add_comm]; exact hsum j x y
  refine
    { toMat := fun j r c =>
        if hr : r.1 < dim0 j then ret0 j ⟨r.1, hr⟩ c
        else ret1 j ⟨r.1 - dim0 j, by have hr2 := r.2; dsimp only [blockDirectSum, M0, M1] at hr2; omega⟩ c
      invMat := fun j r c =>
        if hc : c.1 < dim0 j then inc0 j r ⟨c.1, hc⟩
        else inc1 j r ⟨c.1 - dim0 j, by have hc2 := c.2; dsimp only [blockDirectSum, M0, M1] at hc2; omega⟩
      left_inv := fun j => by
        funext r c; dsimp only [matMul]
        change (∑ x : Fin (dim0 j + dim1 j), _) = _
        rw [fin_sum_add]
        simp only [Fin.is_lt, ↓reduceDIte, fin_not_add_lt, Nat.add_sub_cancel_left]
        exact hsum01 j r c
      right_inv := fun j => by
        funext r c; dsimp only [matMul, matId]
        by_cases hr : r.1 < dim0 j <;> by_cases hc : c.1 < dim0 j
        · simp only [hr, hc, ↓reduceDIte]
          by_cases hj : j.1 % 2 = 0
          · dsimp only [ret0, inc0]; simp only [hj, ↓reduceDIte]
            have h := congrFun (congrFun (hCC j) ⟨r.1, by dsimp only [dim0] at hr; simp only [hj, ↓reduceIte] at hr; exact hr⟩)
              ⟨c.1, by dsimp only [dim0] at hc; simp only [hj, ↓reduceIte] at hc; exact hc⟩
            simpa [matMul, matId, Fin.ext_iff] using h
          · dsimp only [ret0, inc0]; simp only [hj, ↓reduceDIte]
            have h := congrFun (congrFun (hKK j) ⟨r.1, by dsimp only [dim0] at hr; simp only [hj, ↓reduceIte] at hr; exact hr⟩)
              ⟨c.1, by dsimp only [dim0] at hc; simp only [hj, ↓reduceIte] at hc; exact hc⟩
            simpa [matMul, matId, Fin.ext_iff] using h
        · simp only [hr, hc, ↓reduceDIte]
          have hne : r ≠ c := fun heq => hc (heq ▸ hr)
          rw [if_neg hne]
          by_cases hj : j.1 % 2 = 0
          · dsimp only [ret0, inc1]; simp only [hj, ↓reduceDIte]
            exact congrFun (congrFun (hCK j) _) _
          · dsimp only [ret0, inc1]; simp only [hj, ↓reduceDIte]
            exact congrFun (congrFun (hKC j) _) _
        · simp only [hr, hc, ↓reduceDIte]
          have hne : r ≠ c := fun heq => hr (heq ▸ hc)
          rw [if_neg hne]
          by_cases hj : j.1 % 2 = 0
          · dsimp only [ret1, inc0]; simp only [hj, ↓reduceDIte]
            exact congrFun (congrFun (hKC j) _) _
          · dsimp only [ret1, inc0]; simp only [hj, ↓reduceDIte]
            exact congrFun (congrFun (hCK j) _) _
        · simp only [hr, hc, ↓reduceDIte]
          have hrc : (r = c) ↔ (r.1 - dim0 j = c.1 - dim0 j) := by
            constructor
            · intro heq; rw [heq]
            · intro heq; exact Fin.ext (by omega)
          by_cases hj : j.1 % 2 = 0
          · dsimp only [ret1, inc1]; simp only [hj, ↓reduceDIte]
            have hlej := hle j; dsimp only [rDim] at hlej
            have hr' : r.1 - dim0 j < M.dim j - (S j).1 := by
              have h1 := r.2; have h2 := hr; dsimp only [blockDirectSum, M0, M1, dim0, dim1, rDim] at h1 h2 ⊢; simp only [hj, ↓reduceIte] at h1 h2 ⊢; omega
            have hc' : c.1 - dim0 j < M.dim j - (S j).1 := by
              have h1 := c.2; have h2 := hc; dsimp only [blockDirectSum, M0, M1, dim0, dim1, rDim] at h1 h2 ⊢; simp only [hj, ↓reduceIte] at h1 h2 ⊢; omega
            have h := congrFun (congrFun (hKK j) ⟨r.1 - dim0 j, hr'⟩) ⟨c.1 - dim0 j, hc'⟩
            simpa [matMul, matId, Fin.ext_iff, hrc] using h
          · dsimp only [ret1, inc1]; simp only [hj, ↓reduceDIte]
            have hlej := hle j; dsimp only [rDim] at hlej
            have hr' : r.1 - dim0 j < (S j).1 := by
              have h1 := r.2; have h2 := hr; dsimp only [blockDirectSum, M0, M1, dim0, dim1, rDim] at h1 h2 ⊢; simp only [hj, ↓reduceIte] at h1 h2 ⊢; omega
            have hc' : c.1 - dim0 j < (S j).1 := by
              have h1 := c.2; have h2 := hc; dsimp only [blockDirectSum, M0, M1, dim0, dim1, rDim] at h1 h2 ⊢; simp only [hj, ↓reduceIte] at h1 h2 ⊢; omega
            have h := congrFun (congrFun (hCC j) ⟨r.1 - dim0 j, hr'⟩) ⟨c.1 - dim0 j, hc'⟩
            simpa [matMul, matId, Fin.ext_iff, hrc] using h
      comm_alpha := fun i hi => by
        funext r c; dsimp only [matMul]
        change _ = (∑ x : Fin (dim0 ⟨i, Nat.lt_of_succ_lt hi⟩ + dim1 ⟨i, Nat.lt_of_succ_lt hi⟩), _)
        rw [fin_sum_add]
        dsimp only [blockDirectSum, M0, M1]
        by_cases hpar : i % 2 = 0
        · have hpar1 : ¬((i + 1) % 2 = 0) := by omega
          by_cases hr : r.1 < dim0 ⟨i + 1, hi⟩
          · simp only [hr, hpar, Fin.is_lt, ↓reduceDIte, ↓reduceIte, fin_not_add_lt, zero_mul,
              Finset.sum_const_zero, add_zero]
            have hR : (∑ x : Fin (dim0 ⟨i, Nat.lt_of_succ_lt hi⟩),
                matMul (matMul (ret0 ⟨i + 1, hi⟩) (M.alpha i hi)) (inc0 ⟨i, Nat.lt_of_succ_lt hi⟩) ⟨r.1, hr⟩ x *
                ret0 ⟨i, Nat.lt_of_succ_lt hi⟩ x c) =
                matMul (matMul (ret0 ⟨i + 1, hi⟩) (M.alpha i hi)) (matMul (inc0 ⟨i, Nat.lt_of_succ_lt hi⟩) (ret0 ⟨i, Nat.lt_of_succ_lt hi⟩)) ⟨r.1, hr⟩ c :=
              congrFun (congrFun (matMul_assoc (matMul (ret0 ⟨i + 1, hi⟩) (M.alpha i hi)) (inc0 ⟨i, Nat.lt_of_succ_lt hi⟩) (ret0 ⟨i, Nat.lt_of_succ_lt hi⟩)) ⟨r.1, hr⟩) c
            rw [hR]
            have hα1 : matMul (M.alpha i hi) (inc1 ⟨i, Nat.lt_of_succ_lt hi⟩) = fun _ _ => 0 := by
              funext a b; dsimp only [matMul, inc1]; simp only [hpar, ↓reduceDIte]
              exact congrFun (congrFun (hαK i hi) a) _
            have hα00 : matMul (M.alpha i hi) (matMul (inc0 ⟨i, Nat.lt_of_succ_lt hi⟩) (ret0 ⟨i, Nat.lt_of_succ_lt hi⟩)) = M.alpha i hi := by
              funext a b
              change (∑ x, M.alpha i hi a x * matMul (inc0 ⟨i, Nat.lt_of_succ_lt hi⟩) (ret0 ⟨i, Nat.lt_of_succ_lt hi⟩) x b) = _
              have hsub : ∀ x y, matMul (inc0 ⟨i, Nat.lt_of_succ_lt hi⟩) (ret0 ⟨i, Nat.lt_of_succ_lt hi⟩) x y =
                  matId x y - matMul (inc1 ⟨i, Nat.lt_of_succ_lt hi⟩) (ret1 ⟨i, Nat.lt_of_succ_lt hi⟩) x y :=
                fun x y => eq_sub_of_add_eq (hsum01 ⟨i, Nat.lt_of_succ_lt hi⟩ x y)
              simp_rw [hsub, mul_sub, Finset.sum_sub_distrib]
              have h1 : (∑ x, M.alpha i hi a x * matId x b) = M.alpha i hi a b :=
                congrFun (congrFun (matMul_id_right (M.alpha i hi)) a) b
              have h2 : (∑ x, M.alpha i hi a x * matMul (inc1 ⟨i, Nat.lt_of_succ_lt hi⟩) (ret1 ⟨i, Nat.lt_of_succ_lt hi⟩) x b) = 0 :=
                congrFun (congrFun (by rw [← matMul_assoc, hα1, matMul_zero_left] :
                  matMul (M.alpha i hi) (matMul (inc1 ⟨i, Nat.lt_of_succ_lt hi⟩) (ret1 ⟨i, Nat.lt_of_succ_lt hi⟩)) = fun _ _ => 0) a) b
              rw [h1, h2, sub_zero]
            rw [matMul_assoc (ret0 ⟨i + 1, hi⟩), hα00]; rfl
          · simp only [hr, hpar, Fin.is_lt, ↓reduceDIte, zero_ne_one, ↓reduceIte, fin_not_add_lt, zero_mul,
              Finset.sum_const_zero, add_zero]
            dsimp only [ret1]; simp only [hpar1, ↓reduceDIte]
            exact congrFun (congrFun (hretCα i hi) _) c
        · have hpar1 : (i + 1) % 2 = 0 := by omega
          have hpar_eq : i % 2 = 1 := by omega
          by_cases hr : r.1 < dim0 ⟨i + 1, hi⟩
          · simp only [hr, hpar_eq, Fin.is_lt, ↓reduceDIte, one_ne_zero, ↓reduceIte, fin_not_add_lt, zero_mul,
              Finset.sum_const_zero, add_zero]
            dsimp only [ret0]; simp only [hpar1, ↓reduceDIte]
            exact congrFun (congrFun (hretCα i hi) _) c
          · simp only [hr, hpar_eq, Fin.is_lt, ↓reduceDIte, ↓reduceIte, fin_not_add_lt, zero_mul,
              Finset.sum_const_zero, zero_add, Nat.add_sub_cancel_left]
            have hr' : r.1 - dim0 ⟨i + 1, hi⟩ < dim1 ⟨i + 1, hi⟩ := by
              have := r.2; dsimp only [blockDirectSum, M0, M1] at this; omega
            have hR : (∑ x : Fin (dim1 ⟨i, Nat.lt_of_succ_lt hi⟩),
                matMul (matMul (ret1 ⟨i + 1, hi⟩) (M.alpha i hi)) (inc1 ⟨i, Nat.lt_of_succ_lt hi⟩) ⟨r.1 - dim0 ⟨i + 1, hi⟩, hr'⟩ x *
                ret1 ⟨i, Nat.lt_of_succ_lt hi⟩ x c) =
                matMul (matMul (ret1 ⟨i + 1, hi⟩) (M.alpha i hi)) (matMul (inc1 ⟨i, Nat.lt_of_succ_lt hi⟩) (ret1 ⟨i, Nat.lt_of_succ_lt hi⟩)) ⟨r.1 - dim0 ⟨i + 1, hi⟩, hr'⟩ c :=
              congrFun (congrFun (matMul_assoc (matMul (ret1 ⟨i + 1, hi⟩) (M.alpha i hi)) (inc1 ⟨i, Nat.lt_of_succ_lt hi⟩) (ret1 ⟨i, Nat.lt_of_succ_lt hi⟩)) ⟨r.1 - dim0 ⟨i + 1, hi⟩, hr'⟩) c
            rw [hR]
            have hα0 : matMul (M.alpha i hi) (inc0 ⟨i, Nat.lt_of_succ_lt hi⟩) = fun _ _ => 0 := by
              funext a b; dsimp only [matMul, inc0]; simp only [hpar, ↓reduceDIte]
              exact congrFun (congrFun (hαK i hi) a) _
            have hα11 : matMul (M.alpha i hi) (matMul (inc1 ⟨i, Nat.lt_of_succ_lt hi⟩) (ret1 ⟨i, Nat.lt_of_succ_lt hi⟩)) = M.alpha i hi := by
              funext a b
              change (∑ x, M.alpha i hi a x * matMul (inc1 ⟨i, Nat.lt_of_succ_lt hi⟩) (ret1 ⟨i, Nat.lt_of_succ_lt hi⟩) x b) = _
              have hsub : ∀ x y, matMul (inc1 ⟨i, Nat.lt_of_succ_lt hi⟩) (ret1 ⟨i, Nat.lt_of_succ_lt hi⟩) x y =
                  matId x y - matMul (inc0 ⟨i, Nat.lt_of_succ_lt hi⟩) (ret0 ⟨i, Nat.lt_of_succ_lt hi⟩) x y :=
                fun x y => eq_sub_of_add_eq' (hsum01 ⟨i, Nat.lt_of_succ_lt hi⟩ x y)
              simp_rw [hsub, mul_sub, Finset.sum_sub_distrib]
              have h1 : (∑ x, M.alpha i hi a x * matId x b) = M.alpha i hi a b :=
                congrFun (congrFun (matMul_id_right (M.alpha i hi)) a) b
              have h2 : (∑ x, M.alpha i hi a x * matMul (inc0 ⟨i, Nat.lt_of_succ_lt hi⟩) (ret0 ⟨i, Nat.lt_of_succ_lt hi⟩) x b) = 0 :=
                congrFun (congrFun (by rw [← matMul_assoc, hα0, matMul_zero_left] :
                  matMul (M.alpha i hi) (matMul (inc0 ⟨i, Nat.lt_of_succ_lt hi⟩) (ret0 ⟨i, Nat.lt_of_succ_lt hi⟩)) = fun _ _ => 0) a) b
              rw [h1, h2, sub_zero]
            rw [matMul_assoc (ret1 ⟨i + 1, hi⟩), hα11]; rfl
      comm_beta := fun i hi => by
        funext r c; dsimp only [matMul]
        change _ = (∑ x : Fin (dim0 ⟨i + 1, hi⟩ + dim1 ⟨i + 1, hi⟩), _)
        rw [fin_sum_add]
        dsimp only [blockDirectSum, M0, M1]
        by_cases hpar : i % 2 = 0
        · have hpar1 : ¬((i + 1) % 2 = 0) := by omega
          by_cases hr : r.1 < dim0 ⟨i, Nat.lt_of_succ_lt hi⟩
          · simp only [hr, hpar, Fin.is_lt, ↓reduceDIte, zero_ne_one, ↓reduceIte, fin_not_add_lt, zero_mul,
              Finset.sum_const_zero, add_zero]
            dsimp only [ret0]; simp only [hpar, ↓reduceDIte]
            exact congrFun (congrFun (hretCβ i hi) _) c
          · simp only [hr, hpar, Fin.is_lt, ↓reduceDIte, ↓reduceIte, fin_not_add_lt, zero_mul,
              Finset.sum_const_zero, zero_add, Nat.add_sub_cancel_left]
            have hr' : r.1 - dim0 ⟨i, Nat.lt_of_succ_lt hi⟩ < dim1 ⟨i, Nat.lt_of_succ_lt hi⟩ := by
              have := r.2; dsimp only [blockDirectSum, M0, M1] at this; omega
            have hR : (∑ x : Fin (dim1 ⟨i + 1, hi⟩),
                matMul (matMul (ret1 ⟨i, Nat.lt_of_succ_lt hi⟩) (M.beta i hi)) (inc1 ⟨i + 1, hi⟩) ⟨r.1 - dim0 ⟨i, Nat.lt_of_succ_lt hi⟩, hr'⟩ x *
                ret1 ⟨i + 1, hi⟩ x c) =
                matMul (matMul (ret1 ⟨i, Nat.lt_of_succ_lt hi⟩) (M.beta i hi)) (matMul (inc1 ⟨i + 1, hi⟩) (ret1 ⟨i + 1, hi⟩)) ⟨r.1 - dim0 ⟨i, Nat.lt_of_succ_lt hi⟩, hr'⟩ c :=
              congrFun (congrFun (matMul_assoc (matMul (ret1 ⟨i, Nat.lt_of_succ_lt hi⟩) (M.beta i hi)) (inc1 ⟨i + 1, hi⟩) (ret1 ⟨i + 1, hi⟩)) ⟨r.1 - dim0 ⟨i, Nat.lt_of_succ_lt hi⟩, hr'⟩) c
            rw [hR]
            have hβ0 : matMul (M.beta i hi) (inc0 ⟨i + 1, hi⟩) = fun _ _ => 0 := by
              funext a b; dsimp only [matMul, inc0]; simp only [hpar1, ↓reduceDIte]
              exact congrFun (congrFun (hβK i hi) a) _
            have hβ11 : matMul (M.beta i hi) (matMul (inc1 ⟨i + 1, hi⟩) (ret1 ⟨i + 1, hi⟩)) = M.beta i hi := by
              funext a b
              change (∑ x, M.beta i hi a x * matMul (inc1 ⟨i + 1, hi⟩) (ret1 ⟨i + 1, hi⟩) x b) = _
              have hsub : ∀ x y, matMul (inc1 ⟨i + 1, hi⟩) (ret1 ⟨i + 1, hi⟩) x y =
                  matId x y - matMul (inc0 ⟨i + 1, hi⟩) (ret0 ⟨i + 1, hi⟩) x y :=
                fun x y => eq_sub_of_add_eq' (hsum01 ⟨i + 1, hi⟩ x y)
              simp_rw [hsub, mul_sub, Finset.sum_sub_distrib]
              have h1 : (∑ x, M.beta i hi a x * matId x b) = M.beta i hi a b :=
                congrFun (congrFun (matMul_id_right (M.beta i hi)) a) b
              have h2 : (∑ x, M.beta i hi a x * matMul (inc0 ⟨i + 1, hi⟩) (ret0 ⟨i + 1, hi⟩) x b) = 0 :=
                congrFun (congrFun (by rw [← matMul_assoc, hβ0, matMul_zero_left] :
                  matMul (M.beta i hi) (matMul (inc0 ⟨i + 1, hi⟩) (ret0 ⟨i + 1, hi⟩)) = fun _ _ => 0) a) b
              rw [h1, h2, sub_zero]
            rw [matMul_assoc (ret1 ⟨i, Nat.lt_of_succ_lt hi⟩), hβ11]; rfl
        · have hpar1 : (i + 1) % 2 = 0 := by omega
          have hpar_eq : i % 2 = 1 := by omega
          by_cases hr : r.1 < dim0 ⟨i, Nat.lt_of_succ_lt hi⟩
          · simp only [hr, hpar_eq, Fin.is_lt, ↓reduceDIte, ↓reduceIte, fin_not_add_lt, zero_mul,
              Finset.sum_const_zero, add_zero]
            have hR : (∑ x : Fin (dim0 ⟨i + 1, hi⟩),
                matMul (matMul (ret0 ⟨i, Nat.lt_of_succ_lt hi⟩) (M.beta i hi)) (inc0 ⟨i + 1, hi⟩) ⟨r.1, hr⟩ x *
                ret0 ⟨i + 1, hi⟩ x c) =
                matMul (matMul (ret0 ⟨i, Nat.lt_of_succ_lt hi⟩) (M.beta i hi)) (matMul (inc0 ⟨i + 1, hi⟩) (ret0 ⟨i + 1, hi⟩)) ⟨r.1, hr⟩ c :=
              congrFun (congrFun (matMul_assoc (matMul (ret0 ⟨i, Nat.lt_of_succ_lt hi⟩) (M.beta i hi)) (inc0 ⟨i + 1, hi⟩) (ret0 ⟨i + 1, hi⟩)) ⟨r.1, hr⟩) c
            rw [hR]
            have hβ1 : matMul (M.beta i hi) (inc1 ⟨i + 1, hi⟩) = fun _ _ => 0 := by
              funext a b; dsimp only [matMul, inc1]; simp only [hpar1, ↓reduceDIte]
              exact congrFun (congrFun (hβK i hi) a) _
            have hβ00 : matMul (M.beta i hi) (matMul (inc0 ⟨i + 1, hi⟩) (ret0 ⟨i + 1, hi⟩)) = M.beta i hi := by
              funext a b
              change (∑ x, M.beta i hi a x * matMul (inc0 ⟨i + 1, hi⟩) (ret0 ⟨i + 1, hi⟩) x b) = _
              have hsub : ∀ x y, matMul (inc0 ⟨i + 1, hi⟩) (ret0 ⟨i + 1, hi⟩) x y =
                  matId x y - matMul (inc1 ⟨i + 1, hi⟩) (ret1 ⟨i + 1, hi⟩) x y :=
                fun x y => eq_sub_of_add_eq (hsum01 ⟨i + 1, hi⟩ x y)
              simp_rw [hsub, mul_sub, Finset.sum_sub_distrib]
              have h1 : (∑ x, M.beta i hi a x * matId x b) = M.beta i hi a b :=
                congrFun (congrFun (matMul_id_right (M.beta i hi)) a) b
              have h2 : (∑ x, M.beta i hi a x * matMul (inc1 ⟨i + 1, hi⟩) (ret1 ⟨i + 1, hi⟩) x b) = 0 :=
                congrFun (congrFun (by rw [← matMul_assoc, hβ1, matMul_zero_left] :
                  matMul (M.beta i hi) (matMul (inc1 ⟨i + 1, hi⟩) (ret1 ⟨i + 1, hi⟩)) = fun _ _ => 0) a) b
              rw [h1, h2, sub_zero]
            rw [matMul_assoc (ret0 ⟨i, Nat.lt_of_succ_lt hi⟩), hβ00]; rfl
          · simp only [hr, hpar_eq, Fin.is_lt, ↓reduceDIte, one_ne_zero, ↓reduceIte, fin_not_add_lt, zero_mul,
              Finset.sum_const_zero, add_zero]
            dsimp only [ret1]; simp only [hpar, ↓reduceDIte]
            exact congrFun (congrFun (hretCβ i hi) _) c }

/-! #### 3C. Constructive Gabriel Decomposition of Alternating $A_N$-Quivers -/

private structure AltSeg (N : ℕ) where
  a : Fin N
  b : Fin N
  hab : a.1 ≤ b.1

private def altIdx (N par : ℕ) (s : AltSeg N) : IndecIdx N :=
  if h : s.a < s.b then
    if par = 0 then .zig s.a s.b h else .zag s.a s.b h
  else .simple s.b

private def altSegRep (F : Type 0) [Field F] (N par : ℕ) (s : AltSeg N) : BlockRep F N :=
  canonRep F N (altIdx N par s)

private lemma altSegRep_dim {F : Type 0} [Field F] {N : ℕ} (par : ℕ) (s : AltSeg N) (j : Fin N) :
    (altSegRep F N par s).dim j = if s.a.1 ≤ j.1 ∧ j.1 ≤ s.b.1 then 1 else 0 := by
  dsimp only [altSegRep, altIdx]
  by_cases h : s.a < s.b
  · rw [dif_pos h]
    by_cases hp : par = 0
    · rw [if_pos hp]; rfl
    · rw [if_neg hp]; rfl
  · rw [dif_neg h]
    have hab : s.a.1 = s.b.1 := by
      have h1 : ¬(s.a.1 < s.b.1) := h
      have h2 := s.hab; omega
    dsimp only [canonRep]
    by_cases hj : j = s.b
    · subst hj; rw [if_pos rfl, if_pos ⟨by omega, le_rfl⟩]
    · have hne : ¬(s.a.1 ≤ j.1 ∧ j.1 ≤ s.b.1) := by
        intro ⟨h1, h2⟩; apply hj; exact Fin.ext (by omega)
      rw [if_neg hj, if_neg hne]

private lemma altSegRep_dim_pos_bounds {F : Type 0} [Field F] {N : ℕ} (par : ℕ) (s : AltSeg N)
    {j : Fin N} (x : Fin ((altSegRep F N par s).dim j)) :
    s.a.1 ≤ j.1 ∧ j.1 ≤ s.b.1 := by
  have hpos : 0 < (altSegRep F N par s).dim j := Nat.lt_of_le_of_lt (Nat.zero_le _) x.2
  rw [altSegRep_dim] at hpos
  by_contra h; rw [if_neg h] at hpos; exact Nat.not_lt_zero _ hpos

private lemma altSegRep_alpha {F : Type 0} [Field F] {N : ℕ} (par : ℕ) (hpar : par = 0 ∨ par = 1)
    (s : AltSeg N) (i : ℕ) (hi : i + 1 < N)
    (r : Fin ((altSegRep F N par s).dim ⟨i + 1, hi⟩))
    (c : Fin ((altSegRep F N par s).dim ⟨i, Nat.lt_of_succ_lt hi⟩)) :
    (altSegRep F N par s).alpha i hi r c = if i % 2 = par then 1 else 0 := by
  have h1 := altSegRep_dim_pos_bounds par s r
  have h2 := altSegRep_dim_pos_bounds par s c
  have hlt : s.a < s.b := show s.a.1 < s.b.1 by dsimp at h1 h2; omega
  rcases hpar with rfl | rfl
  · unfold altSegRep at r c ⊢
    generalize hidx : altIdx N 0 s = idx at r c ⊢
    have heq : idx = IndecIdx.zig s.a s.b hlt := by
      rw [← hidx]; unfold altIdx; rw [dif_pos hlt, if_pos rfl]
    subst heq; rfl
  · unfold altSegRep at r c ⊢
    generalize hidx : altIdx N 1 s = idx at r c ⊢
    have heq : idx = IndecIdx.zag s.a s.b hlt := by
      rw [← hidx]; unfold altIdx; rw [dif_pos hlt, if_neg one_ne_zero]
    subst heq; rfl

private lemma altSegRep_beta {F : Type 0} [Field F] {N : ℕ} (par : ℕ) (hpar : par = 0 ∨ par = 1)
    (s : AltSeg N) (i : ℕ) (hi : i + 1 < N)
    (r : Fin ((altSegRep F N par s).dim ⟨i, Nat.lt_of_succ_lt hi⟩))
    (c : Fin ((altSegRep F N par s).dim ⟨i + 1, hi⟩)) :
    (altSegRep F N par s).beta i hi r c = if i % 2 = par then 0 else 1 := by
  have h1 := altSegRep_dim_pos_bounds par s r
  have h2 := altSegRep_dim_pos_bounds par s c
  have hlt : s.a < s.b := show s.a.1 < s.b.1 by dsimp at h1 h2; omega
  rcases hpar with rfl | rfl
  · unfold altSegRep at r c ⊢
    generalize hidx : altIdx N 0 s = idx at r c ⊢
    have heq : idx = IndecIdx.zig s.a s.b hlt := by
      rw [← hidx]; unfold altIdx; rw [dif_pos hlt, if_pos rfl]
    subst heq; dsimp only [canonRep]
    by_cases h : i % 2 = 0
    · have h1' : ¬(i % 2 = 1) := by omega
      rw [if_pos h, if_neg h1']
    · have h1' : i % 2 = 1 := by omega
      rw [if_neg h, if_pos h1']
  · unfold altSegRep at r c ⊢
    generalize hidx : altIdx N 1 s = idx at r c ⊢
    have heq : idx = IndecIdx.zag s.a s.b hlt := by
      rw [← hidx]; unfold altIdx; rw [dif_pos hlt, if_neg one_ne_zero]
    subst heq; dsimp only [canonRep]
    by_cases h : i % 2 = 1
    · have h1' : ¬(i % 2 = 0) := by omega
      rw [if_pos h, if_neg h1']
    · have h1' : i % 2 = 0 := by omega
      rw [if_neg h, if_pos h1']

private def altRank (par a : ℕ) : ℤ :=
  if a = 0 then 0 else if (a - 1) % 2 = par then -(a : ℤ) else (a : ℤ)

private lemma altInterval_hom {F : Type 0} [Field F] {N : ℕ}
    (par : ℕ) (hpar : par = 0 ∨ par = 1) (s₁ s₂ : AltSeg N)
    (hb : s₁.b = s₂.b) (hrank : altRank par s₁.a.1 ≤ altRank par s₂.a.1) :
    let φ : (j : Fin N) → Fin ((altSegRep F N par s₂).dim j) → Fin ((altSegRep F N par s₁).dim j) → F :=
      fun _ _ _ => 1
    (∀ (i : ℕ) (hi : i + 1 < N),
      matMul (φ ⟨i + 1, hi⟩) ((altSegRep F N par s₁).alpha i hi) =
      matMul ((altSegRep F N par s₂).alpha i hi) (φ ⟨i, Nat.lt_of_succ_lt hi⟩)) ∧
    (∀ (i : ℕ) (hi : i + 1 < N),
      matMul (φ ⟨i, Nat.lt_of_succ_lt hi⟩) ((altSegRep F N par s₁).beta i hi) =
      matMul ((altSegRep F N par s₂).beta i hi) (φ ⟨i + 1, hi⟩)) := by
  have hsum1 : ∀ {d : ℕ} (hd : d = 1) (f : Fin d → F), (∑ x : Fin d, f x) = f ⟨0, by omega⟩ := by
    intro d hd f
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · intro x _ hx; exact absurd (Fin.ext (by have := x.2; omega)) hx
    · intro h; exact absurd (Finset.mem_univ _) h
  constructor
  · intro i hi; funext r c; dsimp only [matMul]
    have h2 := altSegRep_dim_pos_bounds par s₂ r
    have h1 := altSegRep_dim_pos_bounds par s₁ c
    dsimp at h1 h2
    by_cases hmod : i % 2 = par
    · have hbv : s₁.b.1 = s₂.b.1 := congrArg Fin.val hb
      have h1_next : (altSegRep F N par s₁).dim ⟨i + 1, hi⟩ = 1 := by
        rw [altSegRep_dim, if_pos (by dsimp only; omega)]
      have h2_prev : (altSegRep F N par s₂).dim ⟨i, Nat.lt_of_succ_lt hi⟩ = 1 := by
        have ha2 : s₂.a.1 ≤ i := by
          by_contra hgt
          have heq : s₂.a.1 = i + 1 := by omega
          have hr2 : altRank par s₂.a.1 = -((i + 1 : ℕ) : ℤ) := by
            dsimp only [altRank]; rw [heq]; simp [hmod]
          have hr1 : -((i : ℕ) : ℤ) ≤ altRank par s₁.a.1 := by
            dsimp only [altRank]
            split_ifs <;> omega
          omega
        rw [altSegRep_dim, if_pos (by dsimp only; omega)]
      rw [hsum1 h1_next, hsum1 h2_prev, altSegRep_alpha par hpar, altSegRep_alpha par hpar]
      simp [hmod]
    · have hL : (∑ x : Fin ((altSegRep F N par s₁).dim ⟨i + 1, hi⟩),
          (1 : F) * (altSegRep F N par s₁).alpha i hi x c) = 0 := by
        apply Finset.sum_eq_zero; intro x _
        rw [altSegRep_alpha par hpar, if_neg hmod, mul_zero]
      have hR : (∑ x : Fin ((altSegRep F N par s₂).dim ⟨i, Nat.lt_of_succ_lt hi⟩),
          (altSegRep F N par s₂).alpha i hi r x * (1 : F)) = 0 := by
        apply Finset.sum_eq_zero; intro x _
        rw [altSegRep_alpha par hpar, if_neg hmod, zero_mul]
      rw [hL, hR]
  · intro i hi; funext r c; dsimp only [matMul]
    have h2 := altSegRep_dim_pos_bounds par s₂ r
    have h1 := altSegRep_dim_pos_bounds par s₁ c
    dsimp at h1 h2
    by_cases hmod : i % 2 = par
    · have hL : (∑ x : Fin ((altSegRep F N par s₁).dim ⟨i, Nat.lt_of_succ_lt hi⟩),
          (1 : F) * (altSegRep F N par s₁).beta i hi x c) = 0 := by
        apply Finset.sum_eq_zero; intro x _
        rw [altSegRep_beta par hpar, if_pos hmod, mul_zero]
      have hR : (∑ x : Fin ((altSegRep F N par s₂).dim ⟨i + 1, hi⟩),
          (altSegRep F N par s₂).beta i hi r x * (1 : F)) = 0 := by
        apply Finset.sum_eq_zero; intro x _
        rw [altSegRep_beta par hpar, if_pos hmod, zero_mul]
      rw [hL, hR]
    · have hbv : s₁.b.1 = s₂.b.1 := congrArg Fin.val hb
      have h2_next : (altSegRep F N par s₂).dim ⟨i + 1, hi⟩ = 1 := by
        rw [altSegRep_dim, if_pos (by dsimp only; omega)]
      have h1_prev : (altSegRep F N par s₁).dim ⟨i, Nat.lt_of_succ_lt hi⟩ = 1 := by
        have ha1 : s₁.a.1 ≤ i := by
          by_contra hgt
          have heq : s₁.a.1 = i + 1 := by omega
          have hr1 : altRank par s₁.a.1 = ((i + 1 : ℕ) : ℤ) := by
            dsimp only [altRank]; rw [heq]; simp [hmod]
          have hr2 : altRank par s₂.a.1 ≤ ((i : ℕ) : ℤ) := by
            dsimp only [altRank]
            split_ifs <;> omega
          omega
        rw [altSegRep_dim, if_pos (by dsimp only; omega)]
      rw [hsum1 h1_prev, hsum1 h2_next, altSegRep_beta par hpar, altSegRep_beta par hpar]
      simp [hmod]

private lemma exists_max_fin {n : ℕ} {P : Fin n → Prop} [DecidablePred P]
    (hex : ∃ i : Fin n, P i) :
    ∃ m : Fin n, P m ∧ ∀ j : Fin n, m.1 < j.1 → ¬ P j := by
  induction n with
  | zero => rcases hex with ⟨i, _⟩; exact Fin.elim0 i
  | succ k ih =>
    by_cases hlast : P ⟨k, Nat.lt_succ_self k⟩
    · exact ⟨⟨k, Nat.lt_succ_self k⟩, hlast, fun j hj => by have := j.2; dsimp at hj; omega⟩
    · have hex' : ∃ i : Fin k, P ⟨i.1, Nat.lt_succ_of_lt i.2⟩ := by
        rcases hex with ⟨i, hi⟩
        have hlt : i.1 < k := by
          by_contra hge
          have hi2 := i.2
          have heq : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by dsimp; omega)
          exact hlast (heq ▸ hi)
        exact ⟨⟨i.1, hlt⟩, hi⟩
      rcases ih hex' with ⟨m, hm, hmax⟩
      refine ⟨⟨m.1, Nat.lt_succ_of_lt m.2⟩, hm, fun j hj => ?_⟩
      by_cases hjk : j.1 < k
      · exact hmax ⟨j.1, hjk⟩ hj
      · have hj2 := j.2
        have heq : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by dsimp; omega)
        rw [heq]; exact hlast

private lemma exists_max_int_fin {n : ℕ} {P : Fin n → Prop} [DecidablePred P]
    (f : Fin n → ℤ) (hex : ∃ i : Fin n, P i) :
    ∃ t₀ : Fin n, P t₀ ∧ ∀ t : Fin n, P t → f t ≤ f t₀ := by
  induction n with
  | zero => rcases hex with ⟨i, _⟩; exact Fin.elim0 i
  | succ k ih =>
    by_cases hex' : ∃ i : Fin k, P i.succ
    · rcases ih (fun i => f i.succ) hex' with ⟨t₁, ht₁, hmax₁⟩
      by_cases h0 : P 0
      · by_cases hle : f t₁.succ ≤ f 0
        · refine ⟨0, h0, fun t ht => ?_⟩
          refine Fin.cases (fun _ => le_rfl) (fun t' ht' => le_trans (hmax₁ t' ht') hle) t ht
        · refine ⟨t₁.succ, ht₁, fun t ht => ?_⟩
          refine Fin.cases (fun _ => by omega) (fun t' ht' => hmax₁ t' ht') t ht
      · refine ⟨t₁.succ, ht₁, fun t ht => ?_⟩
        refine Fin.cases (fun h => absurd h h0) (fun t' ht' => hmax₁ t' ht') t ht
    · have h0 : P 0 := by
        rcases hex with ⟨i, hi⟩
        refine Fin.cases (fun h => h) (fun i' hi' => absurd ⟨i', hi'⟩ hex') i hi
      refine ⟨0, h0, fun t ht => ?_⟩
      refine Fin.cases (fun _ => le_rfl) (fun t' ht' => absurd ⟨t', ht'⟩ hex') t ht

private lemma exists_min_int_fin {n : ℕ} {P : Fin n → Prop} [DecidablePred P]
    (f : Fin n → ℤ) (hex : ∃ i : Fin n, P i) :
    ∃ t₀ : Fin n, P t₀ ∧ ∀ t : Fin n, P t → f t₀ ≤ f t := by
  rcases exists_max_int_fin (P := P) (fun i => -f i) hex with ⟨t₀, ht₀, hmax⟩
  exact ⟨t₀, ht₀, fun t ht => by have := hmax t ht; omega⟩

/-- Summand inclusions and retractions for `blockDirectSumList L`. -/
private lemma blockDirectSumList_summands {F : Type 0} [Field F] [DecidableEq F] {N : ℕ} :
    ∀ (L : List (BlockRep F N)),
    ∃ (inc : (t : Fin L.length) → (j : Fin N) → Fin ((blockDirectSumList L).dim j) → Fin ((L.get t).dim j) → F)
      (ret : (t : Fin L.length) → (j : Fin N) → Fin ((L.get t).dim j) → Fin ((blockDirectSumList L).dim j) → F),
      (∀ (t : Fin L.length) (j : Fin N), matMul (ret t j) (inc t j) = matId) ∧
      (∀ (t u : Fin L.length), t ≠ u → ∀ j : Fin N, matMul (ret t j) (inc u j) = fun _ _ => 0) ∧
      (∀ (j : Fin N) (r c : Fin ((blockDirectSumList L).dim j)),
        (∑ t : Fin L.length, matMul (inc t j) (ret t j) r c) = matId r c) ∧
      (∀ (t : Fin L.length) (i : ℕ) (hi : i + 1 < N),
        matMul ((blockDirectSumList L).alpha i hi) (inc t ⟨i, Nat.lt_of_succ_lt hi⟩) =
        matMul (inc t ⟨i + 1, hi⟩) ((L.get t).alpha i hi)) ∧
      (∀ (t : Fin L.length) (i : ℕ) (hi : i + 1 < N),
        matMul ((blockDirectSumList L).beta i hi) (inc t ⟨i + 1, hi⟩) =
        matMul (inc t ⟨i, Nat.lt_of_succ_lt hi⟩) ((L.get t).beta i hi)) ∧
      (∀ (t : Fin L.length) (i : ℕ) (hi : i + 1 < N),
        matMul (ret t ⟨i + 1, hi⟩) ((blockDirectSumList L).alpha i hi) =
        matMul ((L.get t).alpha i hi) (ret t ⟨i, Nat.lt_of_succ_lt hi⟩)) ∧
      (∀ (t : Fin L.length) (i : ℕ) (hi : i + 1 < N),
        matMul (ret t ⟨i, Nat.lt_of_succ_lt hi⟩) ((blockDirectSumList L).beta i hi) =
        matMul ((L.get t).beta i hi) (ret t ⟨i + 1, hi⟩))
  | [] => by
    refine ⟨fun t => Fin.elim0 t, fun t => Fin.elim0 t,
      fun t => Fin.elim0 t, fun t => Fin.elim0 t,
      fun _ r => Fin.elim0 r,
      fun t => Fin.elim0 t, fun t => Fin.elim0 t,
      fun t => Fin.elim0 t, fun t => Fin.elim0 t⟩
  | M :: Ms => by
    rcases blockDirectSumList_summands Ms with
      ⟨inc', ret', hri', horth', hsum', hia', hib', hra', hrb'⟩
    let inc : (t : Fin (M :: Ms).length) → (j : Fin N) →
        Fin ((blockDirectSumList (M :: Ms)).dim j) → Fin (((M :: Ms).get t).dim j) → F :=
      fun t j r c =>
        match t, c with
        | ⟨0, _⟩, c => if r.1 = c.1 then 1 else 0
        | ⟨k + 1, hk⟩, c =>
          if h : r.1 < M.dim j then 0
          else inc' ⟨k, Nat.lt_of_succ_lt_succ hk⟩ j ⟨r.1 - M.dim j, by have := r.2; dsimp only [blockDirectSumList, blockDirectSum] at this; omega⟩ c
    let ret : (t : Fin (M :: Ms).length) → (j : Fin N) →
        Fin (((M :: Ms).get t).dim j) → Fin ((blockDirectSumList (M :: Ms)).dim j) → F :=
      fun t j r c =>
        match t, r with
        | ⟨0, _⟩, r => if r.1 = c.1 then 1 else 0
        | ⟨k + 1, hk⟩, r =>
          if h : c.1 < M.dim j then 0
          else ret' ⟨k, Nat.lt_of_succ_lt_succ hk⟩ j r ⟨c.1 - M.dim j, by have := c.2; dsimp only [blockDirectSumList, blockDirectSum] at this; omega⟩
    refine ⟨inc, ret, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro ⟨k, hk⟩ j
      cases k with
      | zero =>
        funext r c; dsimp only [inc, ret, matMul, matId]
        change (∑ x : Fin (M.dim j + (blockDirectSumList Ms).dim j),
            (if r.1 = x.1 then (1 : F) else 0) * (if x.1 = c.1 then 1 else 0)) = _
        rw [fin_sum_add]
        have h2 : (∑ x : Fin ((blockDirectSumList Ms).dim j),
            (if r.1 = M.dim j + x.1 then (1 : F) else 0) * (if M.dim j + x.1 = c.1 then 1 else 0)) = 0 := by
          apply Finset.sum_eq_zero; intro x _
          have hne : r.1 ≠ M.dim j + x.1 := by have := r.2; dsimp only [List.get] at this; omega
          simp [hne]
        rw [h2, add_zero, Finset.sum_eq_single ⟨r.1, r.2⟩]
        · simp [Fin.ext_iff]
        · intro x _ hxr; have hne : r.1 ≠ x.1 := fun h => hxr (Fin.ext h.symm); simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      | succ k =>
        funext r c; dsimp only [inc, ret, matMul]
        change (∑ x : Fin (M.dim j + (blockDirectSumList Ms).dim j), _) = _
        rw [fin_sum_add]
        simp only [Fin.is_lt, ↓reduceDIte, fin_not_add_lt, zero_mul, Finset.sum_const_zero, zero_add,
          Nat.add_sub_cancel_left]
        exact congrFun (congrFun (hri' ⟨k, Nat.lt_of_succ_lt_succ hk⟩ j) r) c
    · intro ⟨k, hk⟩ ⟨l, hl⟩ hne j
      cases k with
      | zero =>
        cases l with
        | zero => exact absurd rfl hne
        | succ l =>
          funext r c; dsimp only [inc, ret, matMul]
          change (∑ x : Fin (M.dim j + (blockDirectSumList Ms).dim j), _) = 0
          rw [fin_sum_add]
          simp only [Fin.is_lt, ↓reduceDIte, mul_zero, Finset.sum_const_zero, zero_add]
          apply Finset.sum_eq_zero; intro x _
          have hne' : r.1 ≠ M.dim j + x.1 := by have := r.2; dsimp only [List.get] at this; omega
          simp [hne']
      | succ k =>
        cases l with
        | zero =>
          funext r c; dsimp only [inc, ret, matMul]
          change (∑ x : Fin (M.dim j + (blockDirectSumList Ms).dim j), _) = 0
          rw [fin_sum_add]
          simp only [Fin.is_lt, ↓reduceDIte, zero_mul, Finset.sum_const_zero, zero_add]
          apply Finset.sum_eq_zero; intro x _
          have hne' : M.dim j + x.1 ≠ c.1 := by have := c.2; dsimp only [List.get] at this; omega
          simp [hne']
        | succ l =>
          have hne' : (⟨k, Nat.lt_of_succ_lt_succ hk⟩ : Fin Ms.length) ≠ ⟨l, Nat.lt_of_succ_lt_succ hl⟩ := by
            intro h; apply hne; exact Fin.ext (congrArg (fun x : Fin Ms.length => x.1 + 1) h)
          funext r c; dsimp only [inc, ret, matMul]
          change (∑ x : Fin (M.dim j + (blockDirectSumList Ms).dim j), _) = 0
          rw [fin_sum_add]
          simp only [Fin.is_lt, ↓reduceDIte, fin_not_add_lt, zero_mul, Finset.sum_const_zero, zero_add,
            Nat.add_sub_cancel_left]
          exact congrFun (congrFun (horth' ⟨k, Nat.lt_of_succ_lt_succ hk⟩ ⟨l, Nat.lt_of_succ_lt_succ hl⟩ hne' j) r) c
    · intro j r c
      have hr2 : r.1 < M.dim j + (blockDirectSumList Ms).dim j := r.2
      have hc2 : c.1 < M.dim j + (blockDirectSumList Ms).dim j := c.2
      change (∑ t : Fin (Ms.length + 1), _) = _
      rw [Fin.sum_univ_succ]
      change matMul (inc ⟨0, Nat.zero_lt_succ _⟩ j) (ret ⟨0, Nat.zero_lt_succ _⟩ j) r c +
          (∑ t' : Fin Ms.length, matMul (inc ⟨t'.1 + 1, Nat.succ_lt_succ t'.2⟩ j) (ret ⟨t'.1 + 1, Nat.succ_lt_succ t'.2⟩ j) r c) =
          matId r c
      dsimp only [inc, ret, matMul, matId]
      simp only [Fin.eta]
      by_cases hr : r.1 < M.dim j <;> by_cases hc : c.1 < M.dim j
      · simp only [hr, hc, ↓reduceDIte, zero_mul, Finset.sum_const_zero, add_zero]
        rw [Finset.sum_eq_single ⟨r.1, hr⟩]
        · simp [Fin.ext_iff]
        · intro x _ hxr; have hne : r.1 ≠ x.1 := fun h => hxr (Fin.ext h.symm); simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hrc : r ≠ c := fun h => hc (h ▸ hr)
        simp only [hr, hc, hrc, ↓reduceDIte, ↓reduceIte, zero_mul, Finset.sum_const_zero, add_zero]
        apply Finset.sum_eq_zero; intro x _; have hx : x.1 < M.dim j := x.2; have hne : x.1 ≠ c.1 := by omega
        simp [hne]
      · have hrc : r ≠ c := fun h => hr (h ▸ hc)
        simp only [hr, hc, hrc, ↓reduceDIte, ↓reduceIte, mul_zero, Finset.sum_const_zero, add_zero]
        apply Finset.sum_eq_zero; intro x _; have hx : x.1 < M.dim j := x.2; have hne : r.1 ≠ x.1 := by omega
        simp [hne]
      · have h1 : (∑ x : Fin (((M :: Ms).get ⟨0, Nat.zero_lt_succ _⟩).dim j), (if r.1 = x.1 then (1 : F) else 0) * (if x.1 = c.1 then 1 else 0)) = 0 := by
          apply Finset.sum_eq_zero; intro x _; have hx : x.1 < M.dim j := x.2; have hne : r.1 ≠ x.1 := by omega
          simp [hne]
        have h2 : (∑ x : Fin Ms.length, ∑ x_1 : Fin ((Ms.get x).dim j),
            (if h : r.1 < M.dim j then (0 : F) else inc' x j ⟨r.1 - M.dim j, by omega⟩ x_1) *
            (if h : c.1 < M.dim j then 0 else ret' x j x_1 ⟨c.1 - M.dim j, by omega⟩)) =
            if r = c then 1 else 0 := by
          simp only [hr, hc, ↓reduceDIte]
          have h := hsum' j ⟨r.1 - M.dim j, by omega⟩ ⟨c.1 - M.dim j, by omega⟩
          dsimp only [matMul, matId] at h
          rw [h]
          have hrc : (⟨r.1 - M.dim j, by omega⟩ : Fin ((blockDirectSumList Ms).dim j)) =
              ⟨c.1 - M.dim j, by omega⟩ ↔ r = c := by
            constructor
            · intro heq; have hv := congrArg (Fin.val : Fin ((blockDirectSumList Ms).dim j) → ℕ) heq; dsimp only at hv; exact Fin.ext (by omega)
            · intro heq; subst heq; rfl
          simp [hrc]
        calc _ = (0 : F) + (if r = c then 1 else 0) := congrArg₂ (· + ·) h1 h2
          _ = if r = c then 1 else 0 := zero_add _
    · intro ⟨k, hk⟩ i hi
      cases k with
      | zero =>
        funext r c
        have hr2 : r.1 < M.dim ⟨i + 1, hi⟩ + (blockDirectSumList Ms).dim ⟨i + 1, hi⟩ := r.2
        dsimp only [inc, matMul, blockDirectSumList, blockDirectSum]
        change (∑ x : Fin (M.dim ⟨i, Nat.lt_of_succ_lt hi⟩ + (blockDirectSumList Ms).dim ⟨i, Nat.lt_of_succ_lt hi⟩), _) = _
        rw [fin_sum_add]
        have h2 : (∑ x : Fin ((blockDirectSumList Ms).dim ⟨i, Nat.lt_of_succ_lt hi⟩),
            (if hr : r.1 < M.dim ⟨i + 1, hi⟩ then
              if hc : M.dim ⟨i, Nat.lt_of_succ_lt hi⟩ + x.1 < M.dim ⟨i, Nat.lt_of_succ_lt hi⟩ then
                M.alpha i hi ⟨r.1, hr⟩ ⟨M.dim ⟨i, Nat.lt_of_succ_lt hi⟩ + x.1, hc⟩
              else 0
            else if hc : M.dim ⟨i, Nat.lt_of_succ_lt hi⟩ + x.1 < M.dim ⟨i, Nat.lt_of_succ_lt hi⟩ then 0
            else (blockDirectSumList Ms).alpha i hi ⟨r.1 - M.dim ⟨i + 1, hi⟩, by omega⟩
              ⟨M.dim ⟨i, Nat.lt_of_succ_lt hi⟩ + x.1 - M.dim ⟨i, Nat.lt_of_succ_lt hi⟩, by have := x.2; omega⟩) *
            (if M.dim ⟨i, Nat.lt_of_succ_lt hi⟩ + x.1 = c.1 then (1 : F) else 0)) = 0 := by
          apply Finset.sum_eq_zero; intro x _; have hne : M.dim ⟨i, Nat.lt_of_succ_lt hi⟩ + x.1 ≠ c.1 := by have := c.2; dsimp only [List.get] at this; omega
          simp [hne]
        have hc2 : c.1 < M.dim ⟨i, Nat.lt_of_succ_lt hi⟩ := c.2
        rw [h2, add_zero, Finset.sum_eq_single ⟨c.1, hc2⟩]
        · by_cases hr : r.1 < M.dim ⟨i + 1, hi⟩
          · simp only [hr, hc2, ↓reduceDIte, ↓reduceIte, mul_one]
            rw [Finset.sum_eq_single ⟨r.1, hr⟩]
            · simp only [↓reduceIte, one_mul]; rfl
            · intro x _ hxr; have hne : r.1 ≠ x.1 := fun h => hxr (Fin.ext h.symm); simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp only [hr, hc2, ↓reduceDIte, ↓reduceIte, mul_one]
            symm; apply Finset.sum_eq_zero; intro x _
            have hne : r.1 ≠ x.1 := by have := x.2; dsimp only [List.get] at this; omega
            simp [hne]
        · intro x _ hxc; have hne : x.1 ≠ c.1 := fun h => hxc (Fin.ext h); simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      | succ k =>
        funext r c
        have hr2 : r.1 < M.dim ⟨i + 1, hi⟩ + (blockDirectSumList Ms).dim ⟨i + 1, hi⟩ := r.2
        dsimp only [inc, matMul, blockDirectSumList, blockDirectSum]
        change (∑ x : Fin (M.dim ⟨i, Nat.lt_of_succ_lt hi⟩ + (blockDirectSumList Ms).dim ⟨i, Nat.lt_of_succ_lt hi⟩), _) = _
        rw [fin_sum_add]
        by_cases hr : r.1 < M.dim ⟨i + 1, hi⟩
        · simp only [hr, Fin.is_lt, ↓reduceDIte, fin_not_add_lt, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
        · have hr' : r.1 - M.dim ⟨i + 1, hi⟩ < (blockDirectSumList Ms).dim ⟨i + 1, hi⟩ := by omega
          simp only [hr, Fin.is_lt, ↓reduceDIte, fin_not_add_lt, mul_zero, Finset.sum_const_zero, zero_add,
            Nat.add_sub_cancel_left]
          exact congrFun (congrFun (hia' ⟨k, Nat.lt_of_succ_lt_succ hk⟩ i hi) ⟨r.1 - M.dim ⟨i + 1, hi⟩, hr'⟩) c
    · intro ⟨k, hk⟩ i hi
      cases k with
      | zero =>
        funext r c
        have hr2 : r.1 < M.dim ⟨i, Nat.lt_of_succ_lt hi⟩ + (blockDirectSumList Ms).dim ⟨i, Nat.lt_of_succ_lt hi⟩ := r.2
        dsimp only [inc, matMul, blockDirectSumList, blockDirectSum]
        change (∑ x : Fin (M.dim ⟨i + 1, hi⟩ + (blockDirectSumList Ms).dim ⟨i + 1, hi⟩), _) = _
        rw [fin_sum_add]
        have h2 : (∑ x : Fin ((blockDirectSumList Ms).dim ⟨i + 1, hi⟩),
            (if hr : r.1 < M.dim ⟨i, Nat.lt_of_succ_lt hi⟩ then
              if hc : M.dim ⟨i + 1, hi⟩ + x.1 < M.dim ⟨i + 1, hi⟩ then
                M.beta i hi ⟨r.1, hr⟩ ⟨M.dim ⟨i + 1, hi⟩ + x.1, hc⟩
              else 0
            else if hc : M.dim ⟨i + 1, hi⟩ + x.1 < M.dim ⟨i + 1, hi⟩ then 0
            else (blockDirectSumList Ms).beta i hi ⟨r.1 - M.dim ⟨i, Nat.lt_of_succ_lt hi⟩, by omega⟩
              ⟨M.dim ⟨i + 1, hi⟩ + x.1 - M.dim ⟨i + 1, hi⟩, by have := x.2; omega⟩) *
            (if M.dim ⟨i + 1, hi⟩ + x.1 = c.1 then (1 : F) else 0)) = 0 := by
          apply Finset.sum_eq_zero; intro x _; have hne : M.dim ⟨i + 1, hi⟩ + x.1 ≠ c.1 := by have := c.2; dsimp only [List.get] at this; omega
          simp [hne]
        have hc2 : c.1 < M.dim ⟨i + 1, hi⟩ := c.2
        rw [h2, add_zero, Finset.sum_eq_single ⟨c.1, hc2⟩]
        · by_cases hr : r.1 < M.dim ⟨i, Nat.lt_of_succ_lt hi⟩
          · simp only [hr, hc2, ↓reduceDIte, ↓reduceIte, mul_one]
            rw [Finset.sum_eq_single ⟨r.1, hr⟩]
            · simp only [↓reduceIte, one_mul]; rfl
            · intro x _ hxr; have hne : r.1 ≠ x.1 := fun h => hxr (Fin.ext h.symm); simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp only [hr, hc2, ↓reduceDIte, ↓reduceIte, mul_one]
            symm; apply Finset.sum_eq_zero; intro x _
            have hne : r.1 ≠ x.1 := by have := x.2; dsimp only [List.get] at this; omega
            simp [hne]
        · intro x _ hxc; have hne : x.1 ≠ c.1 := fun h => hxc (Fin.ext h); simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      | succ k =>
        funext r c
        have hr2 : r.1 < M.dim ⟨i, Nat.lt_of_succ_lt hi⟩ + (blockDirectSumList Ms).dim ⟨i, Nat.lt_of_succ_lt hi⟩ := r.2
        dsimp only [inc, matMul, blockDirectSumList, blockDirectSum]
        change (∑ x : Fin (M.dim ⟨i + 1, hi⟩ + (blockDirectSumList Ms).dim ⟨i + 1, hi⟩), _) = _
        rw [fin_sum_add]
        by_cases hr : r.1 < M.dim ⟨i, Nat.lt_of_succ_lt hi⟩
        · simp only [hr, Fin.is_lt, ↓reduceDIte, fin_not_add_lt, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
        · have hr' : r.1 - M.dim ⟨i, Nat.lt_of_succ_lt hi⟩ < (blockDirectSumList Ms).dim ⟨i, Nat.lt_of_succ_lt hi⟩ := by omega
          simp only [hr, Fin.is_lt, ↓reduceDIte, fin_not_add_lt, mul_zero, Finset.sum_const_zero, zero_add,
            Nat.add_sub_cancel_left]
          exact congrFun (congrFun (hib' ⟨k, Nat.lt_of_succ_lt_succ hk⟩ i hi) ⟨r.1 - M.dim ⟨i, Nat.lt_of_succ_lt hi⟩, hr'⟩) c
    · intro ⟨k, hk⟩ i hi
      cases k with
      | zero =>
        funext r c; dsimp only [ret, matMul, blockDirectSumList, blockDirectSum]
        change (∑ x : Fin (M.dim ⟨i + 1, hi⟩ + (blockDirectSumList Ms).dim ⟨i + 1, hi⟩), _) = _
        rw [fin_sum_add]
        have h2 : ∀ f : Fin ((blockDirectSumList Ms).dim ⟨i + 1, hi⟩) → F,
            (∑ x : Fin ((blockDirectSumList Ms).dim ⟨i + 1, hi⟩),
              (if r.1 = M.dim ⟨i + 1, hi⟩ + x.1 then (1 : F) else 0) * f x) = 0 := by
          intro f; apply Finset.sum_eq_zero; intro x _
          have hne : r.1 ≠ M.dim ⟨i + 1, hi⟩ + x.1 := by have := r.2; dsimp only [List.get] at this; omega
          simp [hne]
        have hr : r.1 < M.dim ⟨i + 1, hi⟩ := r.2
        rw [h2, add_zero, Finset.sum_eq_single ⟨r.1, hr⟩]
        · by_cases hc : c.1 < M.dim ⟨i, Nat.lt_of_succ_lt hi⟩
          · simp only [hr, hc, ↓reduceDIte, ↓reduceIte, one_mul]
            rw [Finset.sum_eq_single ⟨c.1, hc⟩]
            · simp; rfl
            · intro x _ hxc; have hne : x.1 ≠ c.1 := fun h => hxc (Fin.ext h); simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp only [hr, hc, ↓reduceDIte, ↓reduceIte, one_mul]
            symm; apply Finset.sum_eq_zero; intro x _
            have hx : x.1 < M.dim ⟨i, Nat.lt_of_succ_lt hi⟩ := x.2
            have hne : x.1 ≠ c.1 := by omega
            simp [hne]
        · intro x _ hxr; have hne : r.1 ≠ x.1 := fun h => hxr (Fin.ext h.symm); simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      | succ k =>
        funext r c
        have hc2 : c.1 < M.dim ⟨i, Nat.lt_of_succ_lt hi⟩ + (blockDirectSumList Ms).dim ⟨i, Nat.lt_of_succ_lt hi⟩ := c.2
        dsimp only [ret, matMul, blockDirectSumList, blockDirectSum]
        change (∑ x : Fin (M.dim ⟨i + 1, hi⟩ + (blockDirectSumList Ms).dim ⟨i + 1, hi⟩), _) = _
        rw [fin_sum_add]
        by_cases hc : c.1 < M.dim ⟨i, Nat.lt_of_succ_lt hi⟩
        · simp only [Fin.is_lt, hc, ↓reduceDIte, fin_not_add_lt, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
        · have hc' : c.1 - M.dim ⟨i, Nat.lt_of_succ_lt hi⟩ < (blockDirectSumList Ms).dim ⟨i, Nat.lt_of_succ_lt hi⟩ := by omega
          simp only [Fin.is_lt, hc, ↓reduceDIte, fin_not_add_lt, zero_mul, Finset.sum_const_zero, zero_add,
            Nat.add_sub_cancel_left]
          exact congrFun (congrFun (hra' ⟨k, Nat.lt_of_succ_lt_succ hk⟩ i hi) r) ⟨c.1 - M.dim ⟨i, Nat.lt_of_succ_lt hi⟩, hc'⟩
    · intro ⟨k, hk⟩ i hi
      cases k with
      | zero =>
        funext r c; dsimp only [ret, matMul, blockDirectSumList, blockDirectSum]
        change (∑ x : Fin (M.dim ⟨i, Nat.lt_of_succ_lt hi⟩ + (blockDirectSumList Ms).dim ⟨i, Nat.lt_of_succ_lt hi⟩), _) = _
        rw [fin_sum_add]
        have h2 : ∀ f : Fin ((blockDirectSumList Ms).dim ⟨i, Nat.lt_of_succ_lt hi⟩) → F,
            (∑ x : Fin ((blockDirectSumList Ms).dim ⟨i, Nat.lt_of_succ_lt hi⟩),
              (if r.1 = M.dim ⟨i, Nat.lt_of_succ_lt hi⟩ + x.1 then (1 : F) else 0) * f x) = 0 := by
          intro f; apply Finset.sum_eq_zero; intro x _
          have hne : r.1 ≠ M.dim ⟨i, Nat.lt_of_succ_lt hi⟩ + x.1 := by have := r.2; dsimp only [List.get] at this; omega
          simp [hne]
        have hr : r.1 < M.dim ⟨i, Nat.lt_of_succ_lt hi⟩ := r.2
        rw [h2, add_zero, Finset.sum_eq_single ⟨r.1, hr⟩]
        · by_cases hc : c.1 < M.dim ⟨i + 1, hi⟩
          · simp only [hr, hc, ↓reduceDIte, ↓reduceIte, one_mul]
            rw [Finset.sum_eq_single ⟨c.1, hc⟩]
            · simp; rfl
            · intro x _ hxc; have hne : x.1 ≠ c.1 := fun h => hxc (Fin.ext h); simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp only [hr, hc, ↓reduceDIte, ↓reduceIte, one_mul]
            symm; apply Finset.sum_eq_zero; intro x _
            have hx : x.1 < M.dim ⟨i + 1, hi⟩ := x.2
            have hne : x.1 ≠ c.1 := by omega
            simp [hne]
        · intro x _ hxr; have hne : r.1 ≠ x.1 := fun h => hxr (Fin.ext h.symm); simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      | succ k =>
        funext r c
        have hc2 : c.1 < M.dim ⟨i + 1, hi⟩ + (blockDirectSumList Ms).dim ⟨i + 1, hi⟩ := c.2
        dsimp only [ret, matMul, blockDirectSumList, blockDirectSum]
        change (∑ x : Fin (M.dim ⟨i, Nat.lt_of_succ_lt hi⟩ + (blockDirectSumList Ms).dim ⟨i, Nat.lt_of_succ_lt hi⟩), _) = _
        rw [fin_sum_add]
        by_cases hc : c.1 < M.dim ⟨i + 1, hi⟩
        · simp only [Fin.is_lt, hc, ↓reduceDIte, fin_not_add_lt, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
        · have hc' : c.1 - M.dim ⟨i + 1, hi⟩ < (blockDirectSumList Ms).dim ⟨i + 1, hi⟩ := by omega
          simp only [Fin.is_lt, hc, ↓reduceDIte, fin_not_add_lt, zero_mul, Finset.sum_const_zero, zero_add,
            Nat.add_sub_cancel_left]
          exact congrFun (congrFun (hrb' ⟨k, Nat.lt_of_succ_lt_succ hk⟩ i hi) r) ⟨c.1 - M.dim ⟨i + 1, hi⟩, hc'⟩


private lemma isAltRep_of_iso_summand {F : Type 0} [Field F] [DecidableEq F] {N : ℕ}
    (par : ℕ) {M A B : BlockRep F N} (halt : IsAltRep par M)
    (iso : BlockRepIso M (blockDirectSum A B)) : IsAltRep par B := by
  constructor
  · intro i hi hne
    have hM := halt.1 i hi hne
    funext r c
    have hR : matMul ((blockDirectSum A B).alpha i hi) (iso.toMat ⟨i, Nat.lt_of_succ_lt hi⟩) =
        matMul (iso.toMat ⟨i + 1, hi⟩) (M.alpha i hi) := (iso.comm_alpha i hi).symm
    have hZ : matMul ((blockDirectSum A B).alpha i hi) (matMul (iso.toMat ⟨i, Nat.lt_of_succ_lt hi⟩) (iso.invMat ⟨i, Nat.lt_of_succ_lt hi⟩)) =
        fun _ _ => 0 := by
      rw [← matMul_assoc, hR, hM, matMul_zero_right, matMul_zero_left]
    rw [iso.right_inv, matMul_id_right] at hZ
    have hval := congrFun (congrFun hZ
      ⟨A.dim ⟨i + 1, hi⟩ + r.1, by dsimp only [blockDirectSum]; omega⟩)
      ⟨A.dim ⟨i, Nat.lt_of_succ_lt hi⟩ + c.1, by dsimp only [blockDirectSum]; omega⟩
    dsimp only [blockDirectSum] at hval
    simp only [fin_not_add_lt, ↓reduceDIte, Nat.add_sub_cancel_left] at hval
    exact hval
  · intro i hi heq
    have hM := halt.2 i hi heq
    funext r c
    have hR : matMul ((blockDirectSum A B).beta i hi) (iso.toMat ⟨i + 1, hi⟩) =
        matMul (iso.toMat ⟨i, Nat.lt_of_succ_lt hi⟩) (M.beta i hi) := (iso.comm_beta i hi).symm
    have hZ : matMul ((blockDirectSum A B).beta i hi) (matMul (iso.toMat ⟨i + 1, hi⟩) (iso.invMat ⟨i + 1, hi⟩)) =
        fun _ _ => 0 := by
      rw [← matMul_assoc, hR, hM, matMul_zero_right, matMul_zero_left]
    rw [iso.right_inv, matMul_id_right] at hZ
    have hval := congrFun (congrFun hZ
      ⟨A.dim ⟨i, Nat.lt_of_succ_lt hi⟩ + r.1, by dsimp only [blockDirectSum]; omega⟩)
      ⟨A.dim ⟨i + 1, hi⟩ + c.1, by dsimp only [blockDirectSum]; omega⟩
    dsimp only [blockDirectSum] at hval
    simp only [fin_not_add_lt, ↓reduceDIte, Nat.add_sub_cancel_left] at hval
    exact hval

private lemma totalDim_iso_directSum {F : Type 0} [Field F] [DecidableEq F] {N : ℕ}
    {M A B : BlockRep F N} (iso : BlockRepIso M (blockDirectSum A B)) :
    totalDim M = totalDim A + totalDim B := by
  have hdim : ∀ j : Fin N, M.dim j = A.dim j + B.dim j := fun j => blockRepIso_dim_eq iso j
  unfold totalDim
  simp_rw [hdim]
  exact Finset.sum_add_distrib

private def altRestrictRep {F : Type 0} [Field F] [DecidableEq F] {N : ℕ}
    (M : BlockRep F N) (par : ℕ) (hpar : par = 0 ∨ par = 1) (halt : IsAltRep par M) (k : ℕ) : BlockRep F N where
  dim j := if j.1 ≤ k then M.dim j else 0
  alpha i hi r c :=
    if h : i + 1 ≤ k then
      M.alpha i hi
        ⟨r.1, by have h1 := r.2; have hd : (if (⟨i + 1, hi⟩ : Fin N).1 ≤ k then M.dim ⟨i + 1, hi⟩ else 0) = M.dim ⟨i + 1, hi⟩ := if_pos h; omega⟩
        ⟨c.1, by have h1 := c.2; have hd : (if (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin N).1 ≤ k then M.dim ⟨i, Nat.lt_of_succ_lt hi⟩ else 0) = M.dim ⟨i, Nat.lt_of_succ_lt hi⟩ := if_pos (by dsimp only; omega); omega⟩
    else 0
  beta i hi r c :=
    if h : i + 1 ≤ k then
      M.beta i hi
        ⟨r.1, by have h1 := r.2; have hd : (if (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin N).1 ≤ k then M.dim ⟨i, Nat.lt_of_succ_lt hi⟩ else 0) = M.dim ⟨i, Nat.lt_of_succ_lt hi⟩ := if_pos (by dsimp only; omega); omega⟩
        ⟨c.1, by have h1 := c.2; have hd : (if (⟨i + 1, hi⟩ : Fin N).1 ≤ k then M.dim ⟨i + 1, hi⟩ else 0) = M.dim ⟨i + 1, hi⟩ := if_pos h; omega⟩
    else 0
  alpha_alpha i hi := by
    funext r c; dsimp only [matMul]
    apply Finset.sum_eq_zero; intro x _
    by_cases h1 : i + 1 + 1 ≤ k
    · by_cases hp : i % 2 = par
      · have hp1 : (i + 1) % 2 ≠ par := by omega
        have h0 := halt.1 (i + 1) hi hp1
        simp only [h1, ↓reduceDIte, h0, zero_mul]
      · have h0 := halt.1 i (Nat.lt_of_succ_lt hi) hp
        have h1' : i + 1 ≤ k := by omega
        simp only [h1', ↓reduceDIte, h0, mul_zero]
    · simp only [h1, ↓reduceDIte, zero_mul]
  beta_beta i hi := by
    funext r c; dsimp only [matMul]
    apply Finset.sum_eq_zero; intro x _
    by_cases h1 : i + 1 + 1 ≤ k
    · by_cases hp : i % 2 = par
      · have h0 := halt.2 i (Nat.lt_of_succ_lt hi) hp
        have h1' : i + 1 ≤ k := by omega
        simp only [h1', ↓reduceDIte, h0, zero_mul]
      · have hp1 : (i + 1) % 2 = par := by omega
        have h0 := halt.2 (i + 1) hi hp1
        simp only [h1, ↓reduceDIte, h0, mul_zero]
    · simp only [h1, ↓reduceDIte, mul_zero]
  comm_interior i hi := by
    funext r c; dsimp only [matMul]
    have hL : (∑ x : Fin (if (⟨i, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hi)⟩ : Fin N).1 ≤ k then M.dim ⟨i, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hi)⟩ else 0),
        (if h : i + 1 ≤ k then
          M.alpha i (Nat.lt_of_succ_lt hi)
            ⟨r.1, by have h1 := r.2; have hd : (if (⟨i + 1, Nat.lt_of_succ_lt hi⟩ : Fin N).1 ≤ k then M.dim ⟨i + 1, Nat.lt_of_succ_lt hi⟩ else 0) = M.dim ⟨i + 1, Nat.lt_of_succ_lt hi⟩ := if_pos h; omega⟩
            ⟨x.1, by have h1 := x.2; have hd : (if (⟨i, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hi)⟩ : Fin N).1 ≤ k then M.dim ⟨i, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hi)⟩ else 0) = M.dim ⟨i, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hi)⟩ := if_pos (by dsimp only; omega); omega⟩
        else 0) *
        (if h : i + 1 ≤ k then
          M.beta i (Nat.lt_of_succ_lt hi)
            ⟨x.1, by have h1 := x.2; have hd : (if (⟨i, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hi)⟩ : Fin N).1 ≤ k then M.dim ⟨i, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hi)⟩ else 0) = M.dim ⟨i, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hi)⟩ := if_pos (by dsimp only; omega); omega⟩
            ⟨c.1, by have h1 := c.2; have hd : (if (⟨i + 1, Nat.lt_of_succ_lt hi⟩ : Fin N).1 ≤ k then M.dim ⟨i + 1, Nat.lt_of_succ_lt hi⟩ else 0) = M.dim ⟨i + 1, Nat.lt_of_succ_lt hi⟩ := if_pos h; omega⟩
        else 0)) = 0 := by
      apply Finset.sum_eq_zero; intro x _
      by_cases h1 : i + 1 ≤ k
      · by_cases hp : i % 2 = par
        · have h0 := halt.2 i (Nat.lt_of_succ_lt hi) hp
          simp only [h1, ↓reduceDIte, h0, mul_zero]
        · have h0 := halt.1 i (Nat.lt_of_succ_lt hi) hp
          simp only [h1, ↓reduceDIte, h0, zero_mul]
      · simp only [h1, ↓reduceDIte, zero_mul]
    have hR : (∑ x : Fin (if (⟨i + 1 + 1, hi⟩ : Fin N).1 ≤ k then M.dim ⟨i + 1 + 1, hi⟩ else 0),
        (if h : i + 1 + 1 ≤ k then
          M.beta (i + 1) hi
            ⟨r.1, by have h1 := r.2; have hd : (if (⟨i + 1, Nat.lt_of_succ_lt hi⟩ : Fin N).1 ≤ k then M.dim ⟨i + 1, Nat.lt_of_succ_lt hi⟩ else 0) = M.dim ⟨i + 1, Nat.lt_of_succ_lt hi⟩ := if_pos (by dsimp only; omega); omega⟩
            ⟨x.1, by have h1 := x.2; have hd : (if (⟨i + 1 + 1, hi⟩ : Fin N).1 ≤ k then M.dim ⟨i + 1 + 1, hi⟩ else 0) = M.dim ⟨i + 1 + 1, hi⟩ := if_pos (by dsimp only; omega); omega⟩
        else 0) *
        (if h : i + 1 + 1 ≤ k then
          M.alpha (i + 1) hi
            ⟨x.1, by have h1 := x.2; have hd : (if (⟨i + 1 + 1, hi⟩ : Fin N).1 ≤ k then M.dim ⟨i + 1 + 1, hi⟩ else 0) = M.dim ⟨i + 1 + 1, hi⟩ := if_pos (by dsimp only; omega); omega⟩
            ⟨c.1, by have h1 := c.2; have hd : (if (⟨i + 1, Nat.lt_of_succ_lt hi⟩ : Fin N).1 ≤ k then M.dim ⟨i + 1, Nat.lt_of_succ_lt hi⟩ else 0) = M.dim ⟨i + 1, Nat.lt_of_succ_lt hi⟩ := if_pos (by dsimp only; omega); omega⟩
        else 0)) = 0 := by
      apply Finset.sum_eq_zero; intro x _
      by_cases h1 : i + 1 + 1 ≤ k
      · by_cases hp : (i + 1) % 2 = par
        · have h0 := halt.2 (i + 1) hi hp
          simp only [h1, ↓reduceDIte, h0, zero_mul]
        · have h0 := halt.1 (i + 1) hi hp
          simp only [h1, ↓reduceDIte, h0, mul_zero]
      · simp only [h1, ↓reduceDIte, zero_mul]
    rw [hL, hR]
  alpha_beta_top hN := by
    funext r c; dsimp only [matMul]
    apply Finset.sum_eq_zero; intro x _
    by_cases h1 : N - 2 + 1 ≤ k
    · by_cases hp : (N - 2) % 2 = par
      · have h0 := halt.2 (N - 2) (by omega) hp
        simp only [h1, ↓reduceDIte, h0, mul_zero]
      · have h0 := halt.1 (N - 2) (by omega) hp
        simp only [h1, ↓reduceDIte, h0, zero_mul]
    · simp only [h1, ↓reduceDIte, zero_mul]

private lemma altRestrictRep_isAlt {F : Type 0} [Field F] [DecidableEq F] {N : ℕ}
    (M : BlockRep F N) (par : ℕ) (hpar : par = 0 ∨ par = 1) (halt : IsAltRep par M) (k : ℕ) :
    IsAltRep par (altRestrictRep M par hpar halt k) := by
  constructor
  · intro i hi hne; funext r c; dsimp only [altRestrictRep]
    by_cases h : i + 1 ≤ k
    · simp only [h, ↓reduceDIte]; exact congrFun (congrFun (halt.1 i hi hne) _) _
    · simp only [h, ↓reduceDIte]
  · intro i hi heq; funext r c; dsimp only [altRestrictRep]
    by_cases h : i + 1 ≤ k
    · simp only [h, ↓reduceDIte]; exact congrFun (congrFun (halt.2 i hi heq) _) _
    · simp only [h, ↓reduceDIte]

private lemma altRestrictRep_totalDim_lt {F : Type 0} [Field F] [DecidableEq F] {N : ℕ}
    (M : BlockRep F N) (par : ℕ) (hpar : par = 0 ∨ par = 1) (halt : IsAltRep par M) (k : ℕ)
    (m : Fin N) (hkm : k < m.1) (hm : 0 < M.dim m) :
    totalDim (altRestrictRep M par hpar halt k) < totalDim M := by
  unfold totalDim
  rw [← Finset.add_sum_erase Finset.univ (altRestrictRep M par hpar halt k).dim (Finset.mem_univ m),
      ← Finset.add_sum_erase Finset.univ M.dim (Finset.mem_univ m)]
  have h0 : (altRestrictRep M par hpar halt k).dim m = 0 := by
    dsimp only [altRestrictRep]; rw [if_neg (by omega)]
  have hle_pt : ∀ j : Fin N, (altRestrictRep M par hpar halt k).dim j ≤ M.dim j := by
    intro j; dsimp only [altRestrictRep]
    split_ifs
    · exact le_rfl
    · exact Nat.zero_le _
  have hle : ∀ s : Finset (Fin N),
      (∑ j ∈ s, (altRestrictRep M par hpar halt k).dim j) ≤ ∑ j ∈ s, M.dim j := by
    intro s
    induction s using Finset.cons_induction with
    | empty => exact le_rfl
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      exact Nat.add_le_add (hle_pt a) ih
  have hle := hle (Finset.univ.erase m)
  omega

private lemma alt_peel_simple {F : Type 0} [Field F] [DecidableEq F] {N : ℕ}
    (M : BlockRep F N) (par : ℕ) (halt : IsAltRep par M)
    (m : Fin N) (hm : 0 < M.dim m) (hmax : ∀ j : Fin N, m.1 < j.1 → M.dim j = 0)
    (hzero : ∀ (i : ℕ) (hi : i + 1 < N), i + 1 = m.1 →
      (M.alpha i hi = fun _ _ => 0) ∧ (M.beta i hi = fun _ _ => 0)) :
    ∃ (M₂ : BlockRep F N), IsAltRep par M₂ ∧ totalDim M₂ < totalDim M ∧
      Nonempty (BlockRepIso M (blockDirectSum (altSegRep F N par ⟨m, m, le_rfl⟩) M₂)) := by
  let s : AltSeg N := ⟨m, m, le_rfl⟩
  let S := altSegRep F N par s
  let inc : ∀ j : Fin N, Fin (M.dim j) → Fin (S.dim j) → F :=
    fun j r _ => if j = m then if r.1 = 0 then 1 else 0 else 0
  let ret : ∀ j : Fin N, Fin (S.dim j) → Fin (M.dim j) → F :=
    fun j _ c => if j = m then if c.1 = 0 then 1 else 0 else 0
  have hSdim : ∀ j : Fin N, S.dim j = if j = m then 1 else 0 := by
    intro j; dsimp only [S, s]; rw [altSegRep_dim]
    by_cases hj : j = m
    · subst hj; rw [if_pos ⟨le_rfl, le_rfl⟩, if_pos rfl]
    · have hne : ¬(m.1 ≤ j.1 ∧ j.1 ≤ m.1) := fun ⟨h1, h2⟩ => hj (Fin.ext (by omega))
      rw [if_neg hne, if_neg hj]
  have hri : ∀ j : Fin N, matMul (ret j) (inc j) = matId := by
    intro j; funext r c; dsimp only [matMul, matId, inc, ret]
    by_cases hj : j = m
    · subst hj
      have h1 : S.dim j = 1 := by rw [hSdim j, if_pos rfl]
      have hrc : r = c := Fin.ext (by have := r.2; have := c.2; omega)
      rw [if_pos hrc, Finset.sum_eq_single ⟨0, hm⟩]
      · simp
      · intro x _ hx0; have hne : x.1 ≠ 0 := fun h => hx0 (Fin.ext h); simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hd0 : S.dim j = 0 := by rw [hSdim j, if_neg hj]
      exact Fin.elim0 (hd0 ▸ r)
  have hinc_a : ∀ (i : ℕ) (hi : i + 1 < N),
      matMul (M.alpha i hi) (inc ⟨i, Nat.lt_of_succ_lt hi⟩) = matMul (inc ⟨i + 1, hi⟩) (S.alpha i hi) := by
    intro i hi; funext r c
    have hc : (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin N) = m := by
      by_contra hne
      have hd0 : S.dim ⟨i, Nat.lt_of_succ_lt hi⟩ = 0 := by rw [hSdim, if_neg hne]
      exact Fin.elim0 (hd0 ▸ c)
    have hgt : m.1 < (⟨i + 1, hi⟩ : Fin N).1 := by
      have hv : i = m.1 := congrArg Fin.val hc; dsimp only; omega
    exact Fin.elim0 ((hmax ⟨i + 1, hi⟩ hgt) ▸ r)
  have hinc_b : ∀ (i : ℕ) (hi : i + 1 < N),
      matMul (M.beta i hi) (inc ⟨i + 1, hi⟩) = matMul (inc ⟨i, Nat.lt_of_succ_lt hi⟩) (S.beta i hi) := by
    intro i hi; funext r c
    have hc : (⟨i + 1, hi⟩ : Fin N) = m := by
      by_contra hne
      have hd0 : S.dim ⟨i + 1, hi⟩ = 0 := by rw [hSdim, if_neg hne]
      exact Fin.elim0 (hd0 ▸ c)
    have heq : i + 1 = m.1 := congrArg Fin.val hc
    have hβ0 : M.beta i hi = fun _ _ => 0 := (hzero i hi heq).2
    have hS0 : S.dim ⟨i, Nat.lt_of_succ_lt hi⟩ = 0 := by
      rw [hSdim, if_neg (fun h => by have := congrArg Fin.val h; dsimp at this; omega)]
    dsimp only [matMul]
    rw [hβ0]
    have hL : (∑ x : Fin (M.dim ⟨i + 1, hi⟩), (0 : F) * inc ⟨i + 1, hi⟩ x c) = 0 := by simp
    have hR : (∑ x : Fin (S.dim ⟨i, Nat.lt_of_succ_lt hi⟩), inc ⟨i, Nat.lt_of_succ_lt hi⟩ r x * S.beta i hi x c) = 0 := by
      apply Finset.sum_eq_zero; intro x _; exact Fin.elim0 (hS0 ▸ x)
    rw [hL, hR]
  have hret_a : ∀ (i : ℕ) (hi : i + 1 < N),
      matMul (ret ⟨i + 1, hi⟩) (M.alpha i hi) = matMul (S.alpha i hi) (ret ⟨i, Nat.lt_of_succ_lt hi⟩) := by
    intro i hi; funext r c
    have hr : (⟨i + 1, hi⟩ : Fin N) = m := by
      by_contra hne
      have hd0 : S.dim ⟨i + 1, hi⟩ = 0 := by rw [hSdim, if_neg hne]
      exact Fin.elim0 (hd0 ▸ r)
    have heq : i + 1 = m.1 := congrArg Fin.val hr
    have hα0 : M.alpha i hi = fun _ _ => 0 := (hzero i hi heq).1
    have hS0 : S.dim ⟨i, Nat.lt_of_succ_lt hi⟩ = 0 := by
      rw [hSdim, if_neg (fun h => by have := congrArg Fin.val h; dsimp at this; omega)]
    dsimp only [matMul]
    rw [hα0]
    have hL : (∑ x : Fin (M.dim ⟨i + 1, hi⟩), ret ⟨i + 1, hi⟩ r x * (0 : F)) = 0 := by simp
    have hR : (∑ x : Fin (S.dim ⟨i, Nat.lt_of_succ_lt hi⟩), S.alpha i hi r x * ret ⟨i, Nat.lt_of_succ_lt hi⟩ x c) = 0 := by
      apply Finset.sum_eq_zero; intro x _; exact Fin.elim0 (hS0 ▸ x)
    rw [hL, hR]
  have hret_b : ∀ (i : ℕ) (hi : i + 1 < N),
      matMul (ret ⟨i, Nat.lt_of_succ_lt hi⟩) (M.beta i hi) = matMul (S.beta i hi) (ret ⟨i + 1, hi⟩) := by
    intro i hi; funext r c
    have hr : (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin N) = m := by
      by_contra hne
      have hd0 : S.dim ⟨i, Nat.lt_of_succ_lt hi⟩ = 0 := by rw [hSdim, if_neg hne]
      exact Fin.elim0 (hd0 ▸ r)
    have hgt : m.1 < (⟨i + 1, hi⟩ : Fin N).1 := by
      have hv : i = m.1 := congrArg Fin.val hr; dsimp only; omega
    exact Fin.elim0 ((hmax ⟨i + 1, hi⟩ hgt) ▸ c)
  rcases blockRep_split_retract S M inc ret hri hinc_a hinc_b hret_a hret_b with ⟨M₂, _, ⟨iso⟩⟩
  have htd := totalDim_iso_directSum iso
  have hSpos : 0 < totalDim S := by
    have hle : S.dim m ≤ totalDim S := fin_le_sum S.dim m
    rw [hSdim m, if_pos rfl] at hle; omega
  exact ⟨M₂, isAltRep_of_iso_summand par halt iso, by omega, ⟨iso⟩⟩

private lemma alt_peel_alpha {F : Type 0} [Field F] [DecidableEq F] {N : ℕ}
    (M : BlockRep F N) (par : ℕ) (hpar : par = 0 ∨ par = 1) (halt : IsAltRep par M)
    (m : Fin N) (k : ℕ) (hkm : k + 1 = m.1) (hpar_k : k % 2 = par)
    (hmax : ∀ j : Fin N, m.1 < j.1 → M.dim j = 0)
    (hα_ne : M.alpha k (by omega) ≠ fun _ _ => 0)
    (L : List (AltSeg N))
    (inc' : (t : Fin L.length) → (j : Fin N) →
      Fin ((altRestrictRep M par hpar halt k).dim j) → Fin ((altSegRep F N par (L.get t)).dim j) → F)
    (ret' : (t : Fin L.length) → (j : Fin N) →
      Fin ((altSegRep F N par (L.get t)).dim j) → Fin ((altRestrictRep M par hpar halt k).dim j) → F)
    (hri' : ∀ (t : Fin L.length) (j : Fin N), matMul (ret' t j) (inc' t j) = matId)
    (horth' : ∀ (t u : Fin L.length), t ≠ u → ∀ (j : Fin N), matMul (ret' t j) (inc' u j) = fun _ _ => 0)
    (hsum' : ∀ (j : Fin N) (r c : Fin ((altRestrictRep M par hpar halt k).dim j)),
      (∑ t : Fin L.length, matMul (inc' t j) (ret' t j) r c) = matId r c)
    (hia' : ∀ (t : Fin L.length) (i : ℕ) (hi : i + 1 < N),
      matMul ((altRestrictRep M par hpar halt k).alpha i hi) (inc' t ⟨i, Nat.lt_of_succ_lt hi⟩) =
      matMul (inc' t ⟨i + 1, hi⟩) ((altSegRep F N par (L.get t)).alpha i hi))
    (hib' : ∀ (t : Fin L.length) (i : ℕ) (hi : i + 1 < N),
      matMul ((altRestrictRep M par hpar halt k).beta i hi) (inc' t ⟨i + 1, hi⟩) =
      matMul (inc' t ⟨i, Nat.lt_of_succ_lt hi⟩) ((altSegRep F N par (L.get t)).beta i hi))
    (hra' : ∀ (t : Fin L.length) (i : ℕ) (hi : i + 1 < N),
      matMul (ret' t ⟨i + 1, hi⟩) ((altRestrictRep M par hpar halt k).alpha i hi) =
      matMul ((altSegRep F N par (L.get t)).alpha i hi) (ret' t ⟨i, Nat.lt_of_succ_lt hi⟩))
    (hrb' : ∀ (t : Fin L.length) (i : ℕ) (hi : i + 1 < N),
      matMul (ret' t ⟨i, Nat.lt_of_succ_lt hi⟩) ((altRestrictRep M par hpar halt k).beta i hi) =
      matMul ((altSegRep F N par (L.get t)).beta i hi) (ret' t ⟨i + 1, hi⟩)) :
    ∃ (s_new : AltSeg N) (M₂ : BlockRep F N), IsAltRep par M₂ ∧ totalDim M₂ < totalDim M ∧
      Nonempty (BlockRepIso M (blockDirectSum (altSegRep F N par s_new) M₂)) := by
  let M' := altRestrictRep M par hpar halt k
  have hk_lt : k + 1 < N := by have := m.2; omega
  let mk : Fin N := ⟨k, Nat.lt_of_succ_lt hk_lt⟩
  let toM' : (j : Fin N) → j.1 ≤ k → Fin (M.dim j) → Fin (M'.dim j) :=
    fun j hj x => ⟨x.1, by dsimp only [M', altRestrictRep]; rw [if_pos hj]; exact x.2⟩
  let fromM' : (j : Fin N) → j.1 ≤ k → Fin (M'.dim j) → Fin (M.dim j) :=
    fun j hj x => ⟨x.1, by have h := x.2; have hd : M'.dim j = M.dim j := (by dsimp only [M', altRestrictRep]; rw [if_pos hj]); omega⟩
  let A : (t : Fin L.length) → Fin (M.dim ⟨k + 1, hk_lt⟩) → Fin ((altSegRep F N par (L.get t)).dim mk) → F :=
    fun t r c => ∑ x : Fin (M.dim mk), M.alpha k hk_lt r x * inc' t mk (toM' mk le_rfl x) c
  let isAct : Fin L.length → Prop := fun t => ∃ r c, A t r c ≠ 0
  have hact_ex : ∃ t : Fin L.length, isAct t := by
    have hα_ex : ∃ r c, M.alpha k hk_lt r c ≠ 0 := by
      have h1 : ¬ ∀ r, ¬ (∃ c, M.alpha k hk_lt r c ≠ 0) := by
        intro hall; apply hα_ne; funext r c
        exact Decidable.by_contra (fun hne => hall r ⟨c, hne⟩)
      exact exists_fin_of_not_forall h1
    rcases hα_ex with ⟨r_ex, c_ex, hrc_ne⟩
    apply exists_fin_of_not_forall
    intro hall
    apply hrc_ne
    have h1 : M.alpha k hk_lt r_ex c_ex =
        ∑ x : Fin (M.dim mk), M.alpha k hk_lt r_ex x * matId (toM' mk le_rfl x) (toM' mk le_rfl c_ex) := by
      rw [Finset.sum_eq_single c_ex]
      · simp [matId]
      · intro x _ hxc
        have hne : toM' mk le_rfl x ≠ toM' mk le_rfl c_ex := fun h => hxc (Fin.ext (congrArg (Fin.val : Fin (M'.dim mk) → ℕ) h))
        simp [matId, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1]
    simp_rw [← hsum' mk]
    have h2 : (∑ x : Fin (M.dim mk), M.alpha k hk_lt r_ex x *
        ∑ t : Fin L.length, matMul (inc' t mk) (ret' t mk) (toM' mk le_rfl x) (toM' mk le_rfl c_ex)) =
        ∑ t : Fin L.length, ∑ y : Fin ((altSegRep F N par (L.get t)).dim mk),
          A t r_ex y * ret' t mk y (toM' mk le_rfl c_ex) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro t _
      dsimp only [matMul, A]
      simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    rw [h2]
    apply Finset.sum_eq_zero; intro t _
    apply Finset.sum_eq_zero; intro y _
    have hA0 : A t r_ex y = 0 := by
      by_contra hne; exact hall t ⟨r_ex, y, hne⟩
    rw [hA0, zero_mul]
  have hact_b : ∀ t : Fin L.length, isAct t → (L.get t).b = mk := by
    intro t hA
    rcases hA with ⟨_, c, _⟩
    have hb1 := altSegRep_dim_pos_bounds par (L.get t) c
    have hb2 : (L.get t).b.1 ≤ k := by
      by_contra hgt
      have hM'0 : M'.dim (L.get t).b = 0 := by
        dsimp only [M', altRestrictRep]; rw [if_neg (by omega)]
      have hS1 : (altSegRep F N par (L.get t)).dim (L.get t).b = 1 := by
        rw [altSegRep_dim, if_pos ⟨(L.get t).hab, le_rfl⟩]
      have h01 : (∑ x : Fin (M'.dim (L.get t).b), ret' t (L.get t).b ⟨0, by omega⟩ x * inc' t (L.get t).b x ⟨0, by omega⟩) = 1 := by
        have h := congrFun (congrFun (hri' t (L.get t).b) ⟨0, by omega⟩) ⟨0, by omega⟩
        dsimp only [matMul, matId] at h
        simp only [↓reduceIte] at h
        exact h
      have hL0 : (∑ x : Fin (M'.dim (L.get t).b), ret' t (L.get t).b ⟨0, by omega⟩ x * inc' t (L.get t).b x ⟨0, by omega⟩) = 0 := by
        apply Finset.sum_eq_zero; intro x _; exact Fin.elim0 (hM'0 ▸ x)
      rw [hL0] at h01
      exact zero_ne_one h01
    exact Fin.ext (by dsimp only [mk] at hb1 ⊢; omega)
  have hact_dim : ∀ t : Fin L.length, isAct t → (altSegRep F N par (L.get t)).dim mk = 1 := by
    intro t ht
    rcases ht with ⟨_, c, _⟩
    have hb := altSegRep_dim_pos_bounds par (L.get t) c
    rw [altSegRep_dim, if_pos hb]
  rcases exists_max_int_fin (fun t : Fin L.length => altRank par (L.get t).a.1) hact_ex with ⟨t₀, ht₀, hmax_t₀⟩
  rcases ht₀ with ⟨r₀, c₀, hv₀_ne⟩
  have hdim_t0 : (altSegRep F N par (L.get t₀)).dim mk = 1 := hact_dim t₀ ⟨r₀, c₀, hv₀_ne⟩
  have hc0_eq : c₀ = ⟨0, by omega⟩ := Fin.ext (by have := c₀.2; omega)
  let v₀ : F := A t₀ r₀ ⟨0, by omega⟩
  have hv₀ : v₀ ≠ 0 := by dsimp only [v₀]; rw [← hc0_eq]; exact hv₀_ne
  have ha0_le : (L.get t₀).a.1 ≤ k := by
    have := altSegRep_dim_pos_bounds par (L.get t₀) c₀; dsimp only [mk] at this; exact this.1
  let s_new : AltSeg N := ⟨(L.get t₀).a, m, by omega⟩
  let S := altSegRep F N par s_new
  have hS_dim_le : ∀ j : Fin N, j.1 ≤ k → S.dim j = (altSegRep F N par (L.get t₀)).dim j := by
    intro j hj; dsimp only [S]; rw [altSegRep_dim, altSegRep_dim]; dsimp only [s_new]
    have hb0 : (L.get t₀).b.1 = k := congrArg Fin.val (hact_b t₀ ⟨r₀, c₀, hv₀_ne⟩)
    by_cases ha : (L.get t₀).a.1 ≤ j.1
    · rw [if_pos ⟨ha, by omega⟩, if_pos ⟨ha, by omega⟩]
    · rw [if_neg (fun h => ha h.1), if_neg (fun h => ha h.1)]
  have hS_dim_m : S.dim m = 1 := by
    dsimp only [S]; rw [altSegRep_dim]; dsimp only [s_new]; rw [if_pos ⟨by omega, le_rfl⟩]
  have hS_dim_gt : ∀ j : Fin N, m.1 < j.1 → S.dim j = 0 := by
    intro j hj; dsimp only [S]; rw [altSegRep_dim]; dsimp only [s_new]; rw [if_neg (by omega)]
  have hm_eq : (⟨k + 1, hk_lt⟩ : Fin N) = m := Fin.ext hkm
  let inc : ∀ j : Fin N, Fin (M.dim j) → Fin (S.dim j) → F := fun j r c =>
    if hj : j.1 ≤ k then
      inc' t₀ j (toM' j hj r) ⟨c.1, by rw [← hS_dim_le j hj]; exact c.2⟩
    else if hjm : j = m then
      A t₀ ⟨r.1, by rw [hm_eq, ← hjm]; exact r.2⟩ ⟨0, by omega⟩
    else 0
  let ret : ∀ j : Fin N, Fin (S.dim j) → Fin (M.dim j) → F := fun j _ c =>
    if hj : j.1 ≤ k then
      ∑ t : Fin L.length, if hA : isAct t then
        (v₀⁻¹ * A t r₀ ⟨0, by rw [hact_dim t hA]; omega⟩) *
        (∑ x : Fin ((altSegRep F N par (L.get t)).dim j), ret' t j x (toM' j hj c))
      else 0
    else if hjm : j = m then
      if c.1 = r₀.1 then v₀⁻¹ else 0
    else 0
  have hri : ∀ j : Fin N, matMul (ret j) (inc j) = matId := by
    intro j; funext r c; dsimp only [matMul, matId]
    by_cases hj : j.1 ≤ k
    · have hS_le1 : S.dim j ≤ 1 := by dsimp only [S]; rw [altSegRep_dim]; split_ifs <;> omega
      have hrc : r = c := Fin.ext (by have := r.2; have := c.2; omega)
      rw [if_pos hrc]
      dsimp only [ret, inc]; simp only [hj, ↓reduceDIte]
      have hswap : (∑ y : Fin (M.dim j),
          (∑ t : Fin L.length, if hA : isAct t then
            (v₀⁻¹ * A t r₀ ⟨0, by rw [hact_dim t hA]; omega⟩) *
            (∑ x : Fin ((altSegRep F N par (L.get t)).dim j), ret' t j x (toM' j hj y))
          else 0) * inc' t₀ j (toM' j hj y) ⟨c.1, by rw [← hS_dim_le j hj]; exact c.2⟩) =
          ∑ t : Fin L.length, if hA : isAct t then
            (v₀⁻¹ * A t r₀ ⟨0, by rw [hact_dim t hA]; omega⟩) *
            (∑ x : Fin ((altSegRep F N par (L.get t)).dim j),
              matMul (ret' t j) (inc' t₀ j) x ⟨c.1, by rw [← hS_dim_le j hj]; exact c.2⟩)
          else 0 := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro t _
        by_cases hA : isAct t
        · simp only [hA, ↓reduceDIte]
          simp_rw [mul_assoc]
          rw [← Finset.mul_sum]; congr 1
          rw [← Finset.mul_sum]; congr 1
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro x _
          dsimp only [matMul]
          refine Finset.sum_bij (fun y _ => toM' j hj y) (fun _ _ => Finset.mem_univ _)
            (fun y₁ _ y₂ _ h => Fin.ext (congrArg (Fin.val : Fin (M'.dim j) → ℕ) h))
            (fun y' _ => ⟨fromM' j hj y', Finset.mem_univ _, Fin.ext rfl⟩)
            (fun _ _ => rfl)
        · simp only [hA, ↓reduceDIte, zero_mul, Finset.sum_const_zero]
      rw [hswap, Finset.sum_eq_single t₀]
      · simp only [show isAct t₀ from ⟨r₀, c₀, hv₀_ne⟩, ↓reduceDIte, hri' t₀ j, matId]
        rw [Finset.sum_eq_single ⟨c.1, by rw [← hS_dim_le j hj]; exact c.2⟩]
        · simp only [↓reduceIte, mul_one]
          exact inv_mul_cancel₀ hv₀
        · intro x _ hx; rw [if_neg hx]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro t _ htt₀
        by_cases hA : isAct t
        · simp only [hA, ↓reduceDIte, horth' t t₀ htt₀ j, Finset.sum_const_zero, mul_zero]
        · simp only [hA, ↓reduceDIte]
      · intro h; exact absurd (Finset.mem_univ _) h
    · by_cases hjm : j = m
      · subst hjm
        have hrc : r = c := Fin.ext (by have := r.2; have := c.2; omega)
        rw [if_pos hrc]
        dsimp only [ret, inc]; simp only [hj, ↓reduceDIte]
        have hr0_lt : r₀.1 < M.dim j := by rw [← hm_eq]; exact r₀.2
        rw [Finset.sum_eq_single ⟨r₀.1, hr0_lt⟩]
        · simp only [↓reduceIte]
          exact inv_mul_cancel₀ hv₀
        · intro x _ hxr; have hne : x.1 ≠ r₀.1 := fun h => hxr (Fin.ext h); simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hgt : m.1 < j.1 := by
          have hne : j.1 ≠ m.1 := fun h => hjm (Fin.ext h); omega
        exact Fin.elim0 ((hS_dim_gt j hgt) ▸ r)
  have hinc_a : ∀ (i : ℕ) (hi : i + 1 < N),
      matMul (M.alpha i hi) (inc ⟨i, Nat.lt_of_succ_lt hi⟩) = matMul (inc ⟨i + 1, hi⟩) (S.alpha i hi) := by
    intro i hi; funext r c
    by_cases hik : i + 1 ≤ k
    · have hi0 : i ≤ k := by omega
      dsimp only [matMul, inc]
      simp only [hik, hi0, ↓reduceDIte]
      have hL : (∑ x : Fin (M.dim ⟨i, Nat.lt_of_succ_lt hi⟩),
          M.alpha i hi r x * inc' t₀ ⟨i, Nat.lt_of_succ_lt hi⟩ (toM' ⟨i, Nat.lt_of_succ_lt hi⟩ hi0 x)
            ⟨c.1, by rw [← hS_dim_le ⟨i, Nat.lt_of_succ_lt hi⟩ hi0]; exact c.2⟩) =
          matMul (M'.alpha i hi) (inc' t₀ ⟨i, Nat.lt_of_succ_lt hi⟩)
            (toM' ⟨i + 1, hi⟩ hik r) ⟨c.1, by rw [← hS_dim_le ⟨i, Nat.lt_of_succ_lt hi⟩ hi0]; exact c.2⟩ := by
        dsimp only [matMul]
        refine Finset.sum_bij (fun x _ => toM' ⟨i, Nat.lt_of_succ_lt hi⟩ hi0 x) (fun _ _ => Finset.mem_univ _)
          (fun x₁ _ x₂ _ h => Fin.ext (congrArg (Fin.val : Fin (M'.dim ⟨i, Nat.lt_of_succ_lt hi⟩) → ℕ) h))
          (fun x' _ => ⟨fromM' ⟨i, Nat.lt_of_succ_lt hi⟩ hi0 x', Finset.mem_univ _, Fin.ext rfl⟩)
          (fun x _ => by dsimp only [M', altRestrictRep, toM']; simp only [hik, ↓reduceDIte])
      rw [hL, hia' t₀ i hi]
      dsimp only [matMul]
      refine Finset.sum_bij (fun x _ => ⟨x.1, by rw [hS_dim_le ⟨i + 1, hi⟩ hik]; exact x.2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun x₁ _ x₂ _ h => Fin.ext (congrArg (Fin.val : Fin (S.dim ⟨i + 1, hi⟩) → ℕ) h))
        (fun y _ => ⟨⟨y.1, by rw [← hS_dim_le ⟨i + 1, hi⟩ hik]; exact y.2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun x _ => by
          rw [altSegRep_alpha par hpar (L.get t₀), altSegRep_alpha par hpar s_new])
    · by_cases hki : i = k
      · subst hki
        dsimp only [matMul, inc]
        have hnot : ¬(i + 1 ≤ i) := by omega
        have hjm : (⟨i + 1, hi⟩ : Fin N) = m := Fin.ext hkm
        simp only [le_rfl, hnot, hjm, ↓reduceDIte]
        have hS1 : S.dim ⟨i + 1, hi⟩ = 1 := by rw [hjm]; exact hS_dim_m
        symm
        rw [Finset.sum_eq_single ⟨0, by rw [hS1]; exact Nat.zero_lt_one⟩]
        · rw [altSegRep_alpha par hpar s_new, if_pos hpar_k, mul_one]
          have hd1 : S.dim ⟨i, Nat.lt_of_succ_lt hi⟩ = 1 := (hS_dim_le ⟨i, Nat.lt_of_succ_lt hi⟩ le_rfl).trans hdim_t0
          have hc0 : c.1 = 0 := by have := c.2; omega
          dsimp only [A]
          symm
          congr 1; funext x; congr 2; exact Fin.ext hc0
        · intro x _ hx; exact absurd (Fin.ext (by have := x.2; omega)) hx
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hgt : m.1 < (⟨i + 1, hi⟩ : Fin N).1 := by dsimp only; omega
        exact Fin.elim0 ((hmax ⟨i + 1, hi⟩ hgt) ▸ r)
  have hinc_b : ∀ (i : ℕ) (hi : i + 1 < N),
      matMul (M.beta i hi) (inc ⟨i + 1, hi⟩) = matMul (inc ⟨i, Nat.lt_of_succ_lt hi⟩) (S.beta i hi) := by
    intro i hi; funext r c
    by_cases hik : i + 1 ≤ k
    · have hi0 : i ≤ k := by omega
      dsimp only [matMul, inc]
      simp only [hik, hi0, ↓reduceDIte]
      have hL : (∑ x : Fin (M.dim ⟨i + 1, hi⟩),
          M.beta i hi r x * inc' t₀ ⟨i + 1, hi⟩ (toM' ⟨i + 1, hi⟩ hik x)
            ⟨c.1, by rw [← hS_dim_le ⟨i + 1, hi⟩ hik]; exact c.2⟩) =
          matMul (M'.beta i hi) (inc' t₀ ⟨i + 1, hi⟩)
            (toM' ⟨i, Nat.lt_of_succ_lt hi⟩ hi0 r) ⟨c.1, by rw [← hS_dim_le ⟨i + 1, hi⟩ hik]; exact c.2⟩ := by
        dsimp only [matMul]
        refine Finset.sum_bij (fun x _ => toM' ⟨i + 1, hi⟩ hik x) (fun _ _ => Finset.mem_univ _)
          (fun x₁ _ x₂ _ h => Fin.ext (congrArg (Fin.val : Fin (M'.dim ⟨i + 1, hi⟩) → ℕ) h))
          (fun x' _ => ⟨fromM' ⟨i + 1, hi⟩ hik x', Finset.mem_univ _, Fin.ext rfl⟩)
          (fun x _ => by dsimp only [M', altRestrictRep, toM']; simp only [hik, ↓reduceDIte])
      rw [hL, hib' t₀ i hi]
      dsimp only [matMul]
      refine Finset.sum_bij (fun x _ => ⟨x.1, by rw [hS_dim_le ⟨i, Nat.lt_of_succ_lt hi⟩ hi0]; exact x.2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun x₁ _ x₂ _ h => Fin.ext (congrArg (Fin.val : Fin (S.dim ⟨i, Nat.lt_of_succ_lt hi⟩) → ℕ) h))
        (fun y _ => ⟨⟨y.1, by rw [← hS_dim_le ⟨i, Nat.lt_of_succ_lt hi⟩ hi0]; exact y.2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun x _ => by
          rw [altSegRep_beta par hpar (L.get t₀), altSegRep_beta par hpar s_new])
    · by_cases hki : i = k
      · subst hki
        have hβ0 := halt.2 i hi hpar_k
        dsimp only [matMul]
        rw [hβ0]
        have hL : (∑ x : Fin (M.dim ⟨i + 1, hi⟩), (0 : F) * inc ⟨i + 1, hi⟩ x c) = 0 := by simp
        have hR : (∑ x : Fin (S.dim ⟨i, Nat.lt_of_succ_lt hi⟩),
            inc ⟨i, Nat.lt_of_succ_lt hi⟩ r x * S.beta i hi x c) = 0 := by
          apply Finset.sum_eq_zero; intro x _
          rw [altSegRep_beta par hpar s_new, if_pos hpar_k, mul_zero]
        rw [hL, hR]
      · have hgt : m.1 < (⟨i + 1, hi⟩ : Fin N).1 := by dsimp only; omega
        exact Fin.elim0 ((hS_dim_gt ⟨i + 1, hi⟩ hgt) ▸ c)
  have hret_a : ∀ (i : ℕ) (hi : i + 1 < N),
      matMul (ret ⟨i + 1, hi⟩) (M.alpha i hi) = matMul (S.alpha i hi) (ret ⟨i, Nat.lt_of_succ_lt hi⟩) := by
    intro i hi; funext r c
    by_cases hik : i + 1 ≤ k
    · have hi0 : i ≤ k := by omega
      dsimp only [matMul, ret]
      simp only [hik, hi0, ↓reduceDIte]
      have hL : (∑ y : Fin (M.dim ⟨i + 1, hi⟩),
          (∑ t : Fin L.length, if hA : isAct t then
            (v₀⁻¹ * A t r₀ ⟨0, by rw [hact_dim t hA]; omega⟩) *
            (∑ x : Fin ((altSegRep F N par (L.get t)).dim ⟨i + 1, hi⟩),
              ret' t ⟨i + 1, hi⟩ x (toM' ⟨i + 1, hi⟩ hik y))
          else 0) * M.alpha i hi y c) =
          ∑ t : Fin L.length, if hA : isAct t then
            (v₀⁻¹ * A t r₀ ⟨0, by rw [hact_dim t hA]; omega⟩) *
            (matMul (fun (_ : Fin ((altSegRep F N par (L.get t₀)).dim ⟨i + 1, hi⟩))
                (_ : Fin ((altSegRep F N par (L.get t)).dim ⟨i + 1, hi⟩)) => (1 : F))
              (matMul (ret' t ⟨i + 1, hi⟩) (M'.alpha i hi))
              ⟨r.1, by rw [← hS_dim_le ⟨i + 1, hi⟩ hik]; exact r.2⟩
              (toM' ⟨i, Nat.lt_of_succ_lt hi⟩ hi0 c))
          else 0 := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro t _
        by_cases hA : isAct t
        · simp only [hA, ↓reduceDIte]
          simp_rw [mul_assoc]
          rw [← Finset.mul_sum]; congr 1
          rw [← Finset.mul_sum]; congr 1
          dsimp only [matMul]
          simp_rw [one_mul, Finset.sum_mul]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro x _
          refine Finset.sum_bij (fun y _ => toM' ⟨i + 1, hi⟩ hik y) (fun _ _ => Finset.mem_univ _)
            (fun y₁ _ y₂ _ h => Fin.ext (congrArg (Fin.val : Fin (M'.dim ⟨i + 1, hi⟩) → ℕ) h))
            (fun y' _ => ⟨fromM' ⟨i + 1, hi⟩ hik y', Finset.mem_univ _, Fin.ext rfl⟩)
            (fun y _ => by dsimp only [M', altRestrictRep, toM']; simp only [hik, ↓reduceDIte])
        · simp only [hA, ↓reduceDIte, zero_mul, Finset.sum_const_zero]
      have hR : (∑ y : Fin (S.dim ⟨i, Nat.lt_of_succ_lt hi⟩),
          S.alpha i hi r y *
          (∑ t : Fin L.length, if hA : isAct t then
            (v₀⁻¹ * A t r₀ ⟨0, by rw [hact_dim t hA]; omega⟩) *
            (∑ x : Fin ((altSegRep F N par (L.get t)).dim ⟨i, Nat.lt_of_succ_lt hi⟩),
              ret' t ⟨i, Nat.lt_of_succ_lt hi⟩ x (toM' ⟨i, Nat.lt_of_succ_lt hi⟩ hi0 c))
          else 0)) =
          ∑ t : Fin L.length, if hA : isAct t then
            (v₀⁻¹ * A t r₀ ⟨0, by rw [hact_dim t hA]; omega⟩) *
            (matMul (matMul ((altSegRep F N par (L.get t₀)).alpha i hi)
                (fun (_ : Fin ((altSegRep F N par (L.get t₀)).dim ⟨i, Nat.lt_of_succ_lt hi⟩))
                  (_ : Fin ((altSegRep F N par (L.get t)).dim ⟨i, Nat.lt_of_succ_lt hi⟩)) => (1 : F)))
              (ret' t ⟨i, Nat.lt_of_succ_lt hi⟩)
              ⟨r.1, by rw [← hS_dim_le ⟨i + 1, hi⟩ hik]; exact r.2⟩
              (toM' ⟨i, Nat.lt_of_succ_lt hi⟩ hi0 c))
          else 0 := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro t _
        by_cases hA : isAct t
        · simp only [hA, ↓reduceDIte]
          simp_rw [← Finset.mul_sum]
          rw [Finset.sum_congr rfl (fun y _ => mul_left_comm (S.alpha i hi r y) _ _)]
          rw [← Finset.mul_sum]; congr 1
          rw [matMul_assoc]
          dsimp only [matMul]
          simp_rw [one_mul, Finset.mul_sum]
          refine Finset.sum_bij (fun y _ => ⟨y.1, by rw [← hS_dim_le ⟨i, Nat.lt_of_succ_lt hi⟩ hi0]; exact y.2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun y₁ _ y₂ _ h => Fin.ext (congrArg (Fin.val : Fin ((altSegRep F N par (L.get t₀)).dim ⟨i, Nat.lt_of_succ_lt hi⟩) → ℕ) h))
            (fun y' _ => ⟨⟨y'.1, by rw [hS_dim_le ⟨i, Nat.lt_of_succ_lt hi⟩ hi0]; exact y'.2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            (fun y _ => by
              congr 1; funext x
              rw [altSegRep_alpha par hpar s_new, altSegRep_alpha par hpar (L.get t₀)])
        · simp only [hA, ↓reduceDIte, mul_zero, Finset.sum_const_zero]
      rw [hL, hR]
      apply Finset.sum_congr rfl; intro t _
      by_cases hA : isAct t
      · simp only [hA, ↓reduceDIte]
        congr 1
        have hhom := (altInterval_hom (F := F) par hpar (L.get t) (L.get t₀)
          ((hact_b t hA).trans (hact_b t₀ ⟨r₀, c₀, hv₀_ne⟩).symm) (hmax_t₀ t hA)).1 i hi
        rw [hra' t i hi, ← matMul_assoc, hhom]
      · simp only [hA, ↓reduceDIte]
    · by_cases hki : i = k
      · subst hki
        dsimp only [matMul, ret]
        have hnot : ¬(i + 1 ≤ i) := by omega
        have hjm : (⟨i + 1, hi⟩ : Fin N) = m := Fin.ext hkm
        simp only [le_rfl, hnot, hjm, ↓reduceDIte]
        have hL : (∑ x : Fin (M.dim ⟨i + 1, hi⟩),
            (if x.1 = r₀.1 then v₀⁻¹ else 0) * M.alpha i hi x c) =
            v₀⁻¹ * M.alpha i hi r₀ c := by
          rw [Finset.sum_eq_single r₀]
          · simp
          · intro x _ hxr; have hne : x.1 ≠ r₀.1 := fun h => hxr (Fin.ext h); simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hSk1 : S.dim ⟨i, Nat.lt_of_succ_lt hi⟩ = 1 := by
          rw [hS_dim_le mk le_rfl]; exact hdim_t0
        rw [hL, Finset.sum_eq_single ⟨0, by omega⟩]
        · rw [altSegRep_alpha par hpar s_new, if_pos hpar_k, one_mul]
          have hsum_eq : (∑ t : Fin L.length, if hA : isAct t then
              (v₀⁻¹ * A t r₀ ⟨0, by rw [hact_dim t hA]; omega⟩) *
              (∑ x : Fin ((altSegRep F N par (L.get t)).dim mk), ret' t mk x (toM' mk le_rfl c))
            else 0) =
            v₀⁻¹ * ∑ t : Fin L.length, ∑ x : Fin ((altSegRep F N par (L.get t)).dim mk),
              A t r₀ x * ret' t mk x (toM' mk le_rfl c) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro t _
            by_cases hA : isAct t
            · simp only [hA, ↓reduceDIte, mul_assoc]
              congr 1
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro x _
              have hd1 : (altSegRep F N par (L.get t)).dim mk = 1 := hact_dim t hA
              have hx0 : x = ⟨0, by omega⟩ := Fin.ext (by have := x.2; omega)
              rw [hx0]
            · simp only [hA, ↓reduceDIte]
              symm; rw [mul_eq_zero]; right
              apply Finset.sum_eq_zero; intro x _
              have hA0 : A t r₀ x = 0 := by by_contra hne; exact hA ⟨r₀, x, hne⟩
              rw [hA0, zero_mul]
          rw [hsum_eq]
          congr 1
          have h3 : (∑ t : Fin L.length, ∑ x : Fin ((altSegRep F N par (L.get t)).dim mk),
              A t r₀ x * ret' t mk x (toM' mk le_rfl c)) =
              ∑ y : Fin (M.dim mk), M.alpha i hi r₀ y *
                ∑ t : Fin L.length, matMul (inc' t mk) (ret' t mk) (toM' mk le_rfl y) (toM' mk le_rfl c) := by
            dsimp only [A, matMul]
            simp_rw [Finset.sum_mul, mul_assoc, Finset.mul_sum]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro t _
            exact Finset.sum_comm
          rw [h3]
          simp_rw [hsum' mk]
          rw [Finset.sum_eq_single c]
          · simp [matId]
          · intro y _ hyc
            have hne : toM' mk le_rfl y ≠ toM' mk le_rfl c := fun h => hyc (Fin.ext (congrArg (Fin.val : Fin (M'.dim mk) → ℕ) h))
            simp [matId, hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro x _ hx; exact absurd (Fin.ext (by have := x.2; omega)) hx
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hgt : m.1 < (⟨i + 1, hi⟩ : Fin N).1 := by dsimp only; omega
        exact Fin.elim0 ((hS_dim_gt ⟨i + 1, hi⟩ hgt) ▸ r)
  have hret_b : ∀ (i : ℕ) (hi : i + 1 < N),
      matMul (ret ⟨i, Nat.lt_of_succ_lt hi⟩) (M.beta i hi) = matMul (S.beta i hi) (ret ⟨i + 1, hi⟩) := by
    intro i hi; funext r c
    by_cases hik : i + 1 ≤ k
    · have hi0 : i ≤ k := by omega
      dsimp only [matMul, ret]
      simp only [hik, hi0, ↓reduceDIte]
      have hL : (∑ y : Fin (M.dim ⟨i, Nat.lt_of_succ_lt hi⟩),
          (∑ t : Fin L.length, if hA : isAct t then
            (v₀⁻¹ * A t r₀ ⟨0, by rw [hact_dim t hA]; omega⟩) *
            (∑ x : Fin ((altSegRep F N par (L.get t)).dim ⟨i, Nat.lt_of_succ_lt hi⟩),
              ret' t ⟨i, Nat.lt_of_succ_lt hi⟩ x (toM' ⟨i, Nat.lt_of_succ_lt hi⟩ hi0 y))
          else 0) * M.beta i hi y c) =
          ∑ t : Fin L.length, if hA : isAct t then
            (v₀⁻¹ * A t r₀ ⟨0, by rw [hact_dim t hA]; omega⟩) *
            (matMul (fun (_ : Fin ((altSegRep F N par (L.get t₀)).dim ⟨i, Nat.lt_of_succ_lt hi⟩))
                (_ : Fin ((altSegRep F N par (L.get t)).dim ⟨i, Nat.lt_of_succ_lt hi⟩)) => (1 : F))
              (matMul (ret' t ⟨i, Nat.lt_of_succ_lt hi⟩) (M'.beta i hi))
              ⟨r.1, by rw [← hS_dim_le ⟨i, Nat.lt_of_succ_lt hi⟩ hi0]; exact r.2⟩
              (toM' ⟨i + 1, hi⟩ hik c))
          else 0 := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro t _
        by_cases hA : isAct t
        · simp only [hA, ↓reduceDIte]
          simp_rw [mul_assoc]
          rw [← Finset.mul_sum]; congr 1
          rw [← Finset.mul_sum]; congr 1
          dsimp only [matMul]
          simp_rw [one_mul, Finset.sum_mul]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro x _
          refine Finset.sum_bij (fun y _ => toM' ⟨i, Nat.lt_of_succ_lt hi⟩ hi0 y) (fun _ _ => Finset.mem_univ _)
            (fun y₁ _ y₂ _ h => Fin.ext (congrArg (Fin.val : Fin (M'.dim ⟨i, Nat.lt_of_succ_lt hi⟩) → ℕ) h))
            (fun y' _ => ⟨fromM' ⟨i, Nat.lt_of_succ_lt hi⟩ hi0 y', Finset.mem_univ _, Fin.ext rfl⟩)
            (fun y _ => by dsimp only [M', altRestrictRep, toM']; simp only [hik, ↓reduceDIte])
        · simp only [hA, ↓reduceDIte, zero_mul, Finset.sum_const_zero]
      have hR : (∑ y : Fin (S.dim ⟨i + 1, hi⟩),
          S.beta i hi r y *
          (∑ t : Fin L.length, if hA : isAct t then
            (v₀⁻¹ * A t r₀ ⟨0, by rw [hact_dim t hA]; omega⟩) *
            (∑ x : Fin ((altSegRep F N par (L.get t)).dim ⟨i + 1, hi⟩),
              ret' t ⟨i + 1, hi⟩ x (toM' ⟨i + 1, hi⟩ hik c))
          else 0)) =
          ∑ t : Fin L.length, if hA : isAct t then
            (v₀⁻¹ * A t r₀ ⟨0, by rw [hact_dim t hA]; omega⟩) *
            (matMul (matMul ((altSegRep F N par (L.get t₀)).beta i hi)
                (fun (_ : Fin ((altSegRep F N par (L.get t₀)).dim ⟨i + 1, hi⟩))
                  (_ : Fin ((altSegRep F N par (L.get t)).dim ⟨i + 1, hi⟩)) => (1 : F)))
              (ret' t ⟨i + 1, hi⟩)
              ⟨r.1, by rw [← hS_dim_le ⟨i, Nat.lt_of_succ_lt hi⟩ hi0]; exact r.2⟩
              (toM' ⟨i + 1, hi⟩ hik c))
          else 0 := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro t _
        by_cases hA : isAct t
        · simp only [hA, ↓reduceDIte]
          simp_rw [← Finset.mul_sum]
          rw [Finset.sum_congr rfl (fun y _ => mul_left_comm (S.beta i hi r y) _ _)]
          rw [← Finset.mul_sum]; congr 1
          rw [matMul_assoc]
          dsimp only [matMul]
          simp_rw [one_mul, Finset.mul_sum]
          refine Finset.sum_bij (fun y _ => ⟨y.1, by rw [← hS_dim_le ⟨i + 1, hi⟩ hik]; exact y.2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun y₁ _ y₂ _ h => Fin.ext (congrArg (Fin.val : Fin ((altSegRep F N par (L.get t₀)).dim ⟨i + 1, hi⟩) → ℕ) h))
            (fun y' _ => ⟨⟨y'.1, by rw [hS_dim_le ⟨i + 1, hi⟩ hik]; exact y'.2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            (fun y _ => by
              congr 1; funext x
              rw [altSegRep_beta par hpar s_new, altSegRep_beta par hpar (L.get t₀)])
        · simp only [hA, ↓reduceDIte, mul_zero, Finset.sum_const_zero]
      rw [hL, hR]
      apply Finset.sum_congr rfl; intro t _
      by_cases hA : isAct t
      · simp only [hA, ↓reduceDIte]
        congr 1
        have hhom := (altInterval_hom (F := F) par hpar (L.get t) (L.get t₀)
          ((hact_b t hA).trans (hact_b t₀ ⟨r₀, c₀, hv₀_ne⟩).symm) (hmax_t₀ t hA)).2 i hi
        rw [hrb' t i hi, ← matMul_assoc, hhom]
      · simp only [hA, ↓reduceDIte]
    · by_cases hki : i = k
      · subst hki
        have hβ0 := halt.2 i hi hpar_k
        dsimp only [matMul]
        rw [hβ0]
        have hL : (∑ x : Fin (M.dim ⟨i, Nat.lt_of_succ_lt hi⟩),
            ret ⟨i, Nat.lt_of_succ_lt hi⟩ r x * (0 : F)) = 0 := by simp
        have hR : (∑ x : Fin (S.dim ⟨i + 1, hi⟩),
            S.beta i hi r x * ret ⟨i + 1, hi⟩ x c) = 0 := by
          apply Finset.sum_eq_zero; intro x _
          rw [altSegRep_beta par hpar s_new, if_pos hpar_k, zero_mul]
        rw [hL, hR]
      · have hgt : m.1 < (⟨i + 1, hi⟩ : Fin N).1 := by dsimp only; omega
        exact Fin.elim0 ((hmax ⟨i + 1, hi⟩ hgt) ▸ c)
  rcases blockRep_split_retract S M inc ret hri hinc_a hinc_b hret_a hret_b with ⟨M₂, _, ⟨iso⟩⟩
  have htd := totalDim_iso_directSum iso
  have hSpos : 0 < totalDim S := by
    have hle : S.dim m ≤ totalDim S := fin_le_sum S.dim m
    rw [hS_dim_m] at hle; omega
  exact ⟨s_new, M₂, isAltRep_of_iso_summand par halt iso, by omega, ⟨iso⟩⟩

private lemma alt_peel_beta {F : Type 0} [Field F] [DecidableEq F] {N : ℕ}
    (M : BlockRep F N) (par : ℕ) (hpar : par = 0 ∨ par = 1) (halt : IsAltRep par M)
    (m : Fin N) (k : ℕ) (hkm : k + 1 = m.1) (hpar_k : k % 2 ≠ par)
    (hmax : ∀ j : Fin N, m.1 < j.1 → M.dim j = 0)
    (hβ_ne : M.beta k (by omega) ≠ fun _ _ => 0)
    (L : List (AltSeg N))
    (inc' : (t : Fin L.length) → (j : Fin N) →
      Fin ((altRestrictRep M par hpar halt k).dim j) → Fin ((altSegRep F N par (L.get t)).dim j) → F)
    (ret' : (t : Fin L.length) → (j : Fin N) →
      Fin ((altSegRep F N par (L.get t)).dim j) → Fin ((altRestrictRep M par hpar halt k).dim j) → F)
    (hri' : ∀ (t : Fin L.length) (j : Fin N), matMul (ret' t j) (inc' t j) = matId)
    (horth' : ∀ (t u : Fin L.length), t ≠ u → ∀ (j : Fin N), matMul (ret' t j) (inc' u j) = fun _ _ => 0)
    (hsum' : ∀ (j : Fin N) (r c : Fin ((altRestrictRep M par hpar halt k).dim j)),
      (∑ t : Fin L.length, matMul (inc' t j) (ret' t j) r c) = matId r c)
    (hia' : ∀ (t : Fin L.length) (i : ℕ) (hi : i + 1 < N),
      matMul ((altRestrictRep M par hpar halt k).alpha i hi) (inc' t ⟨i, Nat.lt_of_succ_lt hi⟩) =
      matMul (inc' t ⟨i + 1, hi⟩) ((altSegRep F N par (L.get t)).alpha i hi))
    (hib' : ∀ (t : Fin L.length) (i : ℕ) (hi : i + 1 < N),
      matMul ((altRestrictRep M par hpar halt k).beta i hi) (inc' t ⟨i + 1, hi⟩) =
      matMul (inc' t ⟨i, Nat.lt_of_succ_lt hi⟩) ((altSegRep F N par (L.get t)).beta i hi))
    (hra' : ∀ (t : Fin L.length) (i : ℕ) (hi : i + 1 < N),
      matMul (ret' t ⟨i + 1, hi⟩) ((altRestrictRep M par hpar halt k).alpha i hi) =
      matMul ((altSegRep F N par (L.get t)).alpha i hi) (ret' t ⟨i, Nat.lt_of_succ_lt hi⟩))
    (hrb' : ∀ (t : Fin L.length) (i : ℕ) (hi : i + 1 < N),
      matMul (ret' t ⟨i, Nat.lt_of_succ_lt hi⟩) ((altRestrictRep M par hpar halt k).beta i hi) =
      matMul ((altSegRep F N par (L.get t)).beta i hi) (ret' t ⟨i + 1, hi⟩)) :
    ∃ (s_new : AltSeg N) (M₂ : BlockRep F N), IsAltRep par M₂ ∧ totalDim M₂ < totalDim M ∧
      Nonempty (BlockRepIso M (blockDirectSum (altSegRep F N par s_new) M₂)) := by
  let M' := altRestrictRep M par hpar halt k
  have hk_lt : k + 1 < N := by have := m.2; omega
  let mk : Fin N := ⟨k, Nat.lt_of_succ_lt hk_lt⟩
  let toM' : (j : Fin N) → j.1 ≤ k → Fin (M.dim j) → Fin (M'.dim j) :=
    fun j hj x => ⟨x.1, by dsimp only [M', altRestrictRep]; rw [if_pos hj]; exact x.2⟩
  let fromM' : (j : Fin N) → j.1 ≤ k → Fin (M'.dim j) → Fin (M.dim j) :=
    fun j hj x => ⟨x.1, by have h := x.2; have hd : M'.dim j = M.dim j := (by dsimp only [M', altRestrictRep]; rw [if_pos hj]); omega⟩
  let B : (t : Fin L.length) → Fin ((altSegRep F N par (L.get t)).dim mk) → Fin (M.dim ⟨k + 1, hk_lt⟩) → F :=
    fun t r c => ∑ x : Fin (M.dim mk), ret' t mk r (toM' mk le_rfl x) * M.beta k hk_lt x c
  let isAct : Fin L.length → Prop := fun t => ∃ r c, B t r c ≠ 0
  have hact_ex : ∃ t : Fin L.length, isAct t := by
    have hβ_ex : ∃ r c, M.beta k hk_lt r c ≠ 0 := by
      have h1 : ¬ ∀ r, ¬ (∃ c, M.beta k hk_lt r c ≠ 0) := by
        intro hall; apply hβ_ne; funext r c
        exact Decidable.by_contra (fun hne => hall r ⟨c, hne⟩)
      exact exists_fin_of_not_forall h1
    rcases hβ_ex with ⟨r_ex, c_ex, hrc_ne⟩
    apply exists_fin_of_not_forall
    intro hall
    apply hrc_ne
    have h1 : M.beta k hk_lt r_ex c_ex =
        ∑ x : Fin (M.dim mk), matId (toM' mk le_rfl r_ex) (toM' mk le_rfl x) * M.beta k hk_lt x c_ex := by
      rw [Finset.sum_eq_single r_ex]
      · simp [matId]
      · intro x _ hxr
        have hne : toM' mk le_rfl r_ex ≠ toM' mk le_rfl x := fun h => hxr (Fin.ext (congrArg (Fin.val : Fin (M'.dim mk) → ℕ) h).symm)
        simp [matId, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1]
    simp_rw [← hsum' mk]
    have h2 : (∑ x : Fin (M.dim mk),
        (∑ t : Fin L.length, matMul (inc' t mk) (ret' t mk) (toM' mk le_rfl r_ex) (toM' mk le_rfl x)) *
        M.beta k hk_lt x c_ex) =
        ∑ t : Fin L.length, ∑ y : Fin ((altSegRep F N par (L.get t)).dim mk),
          inc' t mk (toM' mk le_rfl r_ex) y * B t y c_ex := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro t _
      dsimp only [matMul, B]
      simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    rw [h2]
    apply Finset.sum_eq_zero; intro t _
    apply Finset.sum_eq_zero; intro y _
    have hB0 : B t y c_ex = 0 := by
      by_contra hne; exact hall t ⟨y, c_ex, hne⟩
    rw [hB0, mul_zero]
  have hact_b : ∀ t : Fin L.length, isAct t → (L.get t).b = mk := by
    intro t ⟨r, _, _⟩
    have hb1 := altSegRep_dim_pos_bounds par (L.get t) r
    have hb2 : (L.get t).b.1 ≤ k := by
      by_contra hgt
      have hM'0 : M'.dim (L.get t).b = 0 := by
        dsimp only [M', altRestrictRep]; rw [if_neg (by omega)]
      have hS1 : (altSegRep F N par (L.get t)).dim (L.get t).b = 1 := by
        rw [altSegRep_dim, if_pos ⟨(L.get t).hab, le_rfl⟩]
      have h01 : (∑ x : Fin (M'.dim (L.get t).b), ret' t (L.get t).b ⟨0, by omega⟩ x * inc' t (L.get t).b x ⟨0, by omega⟩) = 1 := by
        have h := congrFun (congrFun (hri' t (L.get t).b) ⟨0, by omega⟩) ⟨0, by omega⟩
        dsimp only [matMul, matId] at h
        simp only [↓reduceIte] at h
        exact h
      have hL0 : (∑ x : Fin (M'.dim (L.get t).b), ret' t (L.get t).b ⟨0, by omega⟩ x * inc' t (L.get t).b x ⟨0, by omega⟩) = 0 := by
        apply Finset.sum_eq_zero; intro x _; exact Fin.elim0 (hM'0 ▸ x)
      rw [hL0] at h01
      exact zero_ne_one h01
    exact Fin.ext (by dsimp only [mk] at hb1 ⊢; omega)
  have hact_dim : ∀ t : Fin L.length, isAct t → (altSegRep F N par (L.get t)).dim mk = 1 := by
    intro t ht
    rcases ht with ⟨r, _, _⟩
    have hb := altSegRep_dim_pos_bounds par (L.get t) r
    rw [altSegRep_dim, if_pos hb]
  rcases exists_min_int_fin (fun t : Fin L.length => altRank par (L.get t).a.1) hact_ex with ⟨t₀, ht₀, hmin_t₀⟩
  rcases ht₀ with ⟨r₀, c₀, hv₀_ne⟩
  have hdim_t0 : (altSegRep F N par (L.get t₀)).dim mk = 1 := hact_dim t₀ ⟨r₀, c₀, hv₀_ne⟩
  have hr0_eq : r₀ = ⟨0, by omega⟩ := Fin.ext (by have := r₀.2; omega)
  let v₀ : F := B t₀ ⟨0, by omega⟩ c₀
  have hv₀ : v₀ ≠ 0 := by dsimp only [v₀]; rw [← hr0_eq]; exact hv₀_ne
  have ha0_le : (L.get t₀).a.1 ≤ k := by
    have := altSegRep_dim_pos_bounds par (L.get t₀) r₀; dsimp only [mk] at this; exact this.1
  let s_new : AltSeg N := ⟨(L.get t₀).a, m, by omega⟩
  let S := altSegRep F N par s_new
  have hS_dim_le : ∀ j : Fin N, j.1 ≤ k → S.dim j = (altSegRep F N par (L.get t₀)).dim j := by
    intro j hj; dsimp only [S]; rw [altSegRep_dim, altSegRep_dim]; dsimp only [s_new]
    have hb0 : (L.get t₀).b.1 = k := congrArg Fin.val (hact_b t₀ ⟨r₀, c₀, hv₀_ne⟩)
    by_cases ha : (L.get t₀).a.1 ≤ j.1
    · rw [if_pos ⟨ha, by omega⟩, if_pos ⟨ha, by omega⟩]
    · rw [if_neg (fun h => ha h.1), if_neg (fun h => ha h.1)]
  have hS_dim_m : S.dim m = 1 := by
    dsimp only [S]; rw [altSegRep_dim]; dsimp only [s_new]; rw [if_pos ⟨by omega, le_rfl⟩]
  have hS_dim_gt : ∀ j : Fin N, m.1 < j.1 → S.dim j = 0 := by
    intro j hj; dsimp only [S]; rw [altSegRep_dim]; dsimp only [s_new]; rw [if_neg (by omega)]
  have hm_eq : (⟨k + 1, hk_lt⟩ : Fin N) = m := Fin.ext hkm
  let ret : ∀ j : Fin N, Fin (S.dim j) → Fin (M.dim j) → F := fun j r c =>
    if hj : j.1 ≤ k then
      ret' t₀ j ⟨r.1, by rw [← hS_dim_le j hj]; exact r.2⟩ (toM' j hj c)
    else if hjm : j = m then
      B t₀ ⟨0, by omega⟩ ⟨c.1, by rw [hm_eq, ← hjm]; exact c.2⟩
    else 0
  let inc : ∀ j : Fin N, Fin (M.dim j) → Fin (S.dim j) → F := fun j r _ =>
    if hj : j.1 ≤ k then
      ∑ t : Fin L.length, if hB : isAct t then
        (∑ x : Fin ((altSegRep F N par (L.get t)).dim j), inc' t j (toM' j hj r) x) *
        (v₀⁻¹ * B t ⟨0, by rw [hact_dim t hB]; omega⟩ c₀)
      else 0
    else if hjm : j = m then
      if r.1 = c₀.1 then v₀⁻¹ else 0
    else 0
  have hri : ∀ j : Fin N, matMul (ret j) (inc j) = matId := by
    intro j; funext r c; dsimp only [matMul, matId]
    by_cases hj : j.1 ≤ k
    · have hS_le1 : S.dim j ≤ 1 := by dsimp only [S]; rw [altSegRep_dim]; split_ifs <;> omega
      have hrc : r = c := Fin.ext (by have := r.2; have := c.2; omega)
      rw [if_pos hrc]
      dsimp only [ret, inc]; simp only [hj, ↓reduceDIte]
      have hswap : (∑ y : Fin (M.dim j),
          ret' t₀ j ⟨r.1, by rw [← hS_dim_le j hj]; exact r.2⟩ (toM' j hj y) *
          (∑ t : Fin L.length, if hB : isAct t then
            (∑ x : Fin ((altSegRep F N par (L.get t)).dim j), inc' t j (toM' j hj y) x) *
            (v₀⁻¹ * B t ⟨0, by rw [hact_dim t hB]; omega⟩ c₀)
          else 0)) =
          ∑ t : Fin L.length, if hB : isAct t then
            (∑ x : Fin ((altSegRep F N par (L.get t)).dim j),
              matMul (ret' t₀ j) (inc' t j) ⟨r.1, by rw [← hS_dim_le j hj]; exact r.2⟩ x) *
            (v₀⁻¹ * B t ⟨0, by rw [hact_dim t hB]; omega⟩ c₀)
          else 0 := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro t _
        by_cases hB : isAct t
        · simp only [hB, ↓reduceDIte]
          simp_rw [← mul_assoc]
          rw [← Finset.sum_mul]; congr 1
          rw [← Finset.sum_mul]; congr 1
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro x _
          dsimp only [matMul]
          refine Finset.sum_bij (fun y _ => toM' j hj y) (fun _ _ => Finset.mem_univ _)
            (fun y₁ _ y₂ _ h => Fin.ext (congrArg (Fin.val : Fin (M'.dim j) → ℕ) h))
            (fun y' _ => ⟨fromM' j hj y', Finset.mem_univ _, Fin.ext rfl⟩)
            (fun _ _ => rfl)
        · simp only [hB, ↓reduceDIte, mul_zero, Finset.sum_const_zero]
      rw [hswap, Finset.sum_eq_single t₀]
      · simp only [show isAct t₀ from ⟨r₀, c₀, hv₀_ne⟩, ↓reduceDIte, hri' t₀ j, matId]
        rw [Finset.sum_eq_single ⟨r.1, by rw [← hS_dim_le j hj]; exact r.2⟩]
        · simp only [↓reduceIte, one_mul]
          exact inv_mul_cancel₀ hv₀
        · intro x _ hx; rw [if_neg (Ne.symm hx)]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro t _ htt₀
        by_cases hB : isAct t
        · simp only [hB, ↓reduceDIte, horth' t₀ t (Ne.symm htt₀) j, Finset.sum_const_zero, zero_mul]
        · simp only [hB, ↓reduceDIte]
      · intro h; exact absurd (Finset.mem_univ _) h
    · by_cases hjm : j = m
      · subst hjm
        have hrc : r = c := Fin.ext (by have := r.2; have := c.2; omega)
        rw [if_pos hrc]
        dsimp only [ret, inc]; simp only [hj, ↓reduceDIte]
        have hc0_lt : c₀.1 < M.dim j := by rw [← hm_eq]; exact c₀.2
        rw [Finset.sum_eq_single ⟨c₀.1, hc0_lt⟩]
        · simp only [↓reduceIte]
          exact mul_inv_cancel₀ hv₀
        · intro x _ hxc; have hne : x.1 ≠ c₀.1 := fun h => hxc (Fin.ext h); simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hgt : m.1 < j.1 := by
          have hne : j.1 ≠ m.1 := fun h => hjm (Fin.ext h); omega
        exact Fin.elim0 ((hS_dim_gt j hgt) ▸ r)
  have hret_a : ∀ (i : ℕ) (hi : i + 1 < N),
      matMul (ret ⟨i + 1, hi⟩) (M.alpha i hi) = matMul (S.alpha i hi) (ret ⟨i, Nat.lt_of_succ_lt hi⟩) := by
    intro i hi; funext r c
    by_cases hik : i + 1 ≤ k
    · have hi0 : i ≤ k := by omega
      dsimp only [matMul, ret]
      simp only [hik, hi0, ↓reduceDIte]
      have hL : (∑ x : Fin (M.dim ⟨i + 1, hi⟩),
          ret' t₀ ⟨i + 1, hi⟩ ⟨r.1, by rw [← hS_dim_le ⟨i + 1, hi⟩ hik]; exact r.2⟩ (toM' ⟨i + 1, hi⟩ hik x) *
          M.alpha i hi x c) =
          matMul (ret' t₀ ⟨i + 1, hi⟩) (M'.alpha i hi)
            ⟨r.1, by rw [← hS_dim_le ⟨i + 1, hi⟩ hik]; exact r.2⟩ (toM' ⟨i, Nat.lt_of_succ_lt hi⟩ hi0 c) := by
        dsimp only [matMul]
        refine Finset.sum_bij (fun x _ => toM' ⟨i + 1, hi⟩ hik x) (fun _ _ => Finset.mem_univ _)
          (fun x₁ _ x₂ _ h => Fin.ext (congrArg (Fin.val : Fin (M'.dim ⟨i + 1, hi⟩) → ℕ) h))
          (fun x' _ => ⟨fromM' ⟨i + 1, hi⟩ hik x', Finset.mem_univ _, Fin.ext rfl⟩)
          (fun x _ => by dsimp only [M', altRestrictRep, toM']; simp only [hik, ↓reduceDIte])
      rw [hL, hra' t₀ i hi]
      dsimp only [matMul]
      refine Finset.sum_bij (fun x _ => ⟨x.1, by rw [hS_dim_le ⟨i, Nat.lt_of_succ_lt hi⟩ hi0]; exact x.2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun x₁ _ x₂ _ h => Fin.ext (congrArg (Fin.val : Fin (S.dim ⟨i, Nat.lt_of_succ_lt hi⟩) → ℕ) h))
        (fun y _ => ⟨⟨y.1, by rw [← hS_dim_le ⟨i, Nat.lt_of_succ_lt hi⟩ hi0]; exact y.2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun x _ => by
          rw [altSegRep_alpha par hpar (L.get t₀), altSegRep_alpha par hpar s_new])
    · by_cases hki : i = k
      · subst hki
        have hα0 := halt.1 i hi hpar_k
        dsimp only [matMul]
        rw [hα0]
        have hL : (∑ x : Fin (M.dim ⟨i + 1, hi⟩), ret ⟨i + 1, hi⟩ r x * (0 : F)) = 0 := by simp
        have hR : (∑ x : Fin (S.dim ⟨i, Nat.lt_of_succ_lt hi⟩),
            S.alpha i hi r x * ret ⟨i, Nat.lt_of_succ_lt hi⟩ x c) = 0 := by
          apply Finset.sum_eq_zero; intro x _
          rw [altSegRep_alpha par hpar s_new, if_neg hpar_k, zero_mul]
        rw [hL, hR]
      · have hgt : m.1 < (⟨i + 1, hi⟩ : Fin N).1 := by dsimp only; omega
        exact Fin.elim0 ((hS_dim_gt ⟨i + 1, hi⟩ hgt) ▸ r)
  have hret_b : ∀ (i : ℕ) (hi : i + 1 < N),
      matMul (ret ⟨i, Nat.lt_of_succ_lt hi⟩) (M.beta i hi) = matMul (S.beta i hi) (ret ⟨i + 1, hi⟩) := by
    intro i hi; funext r c
    by_cases hik : i + 1 ≤ k
    · have hi0 : i ≤ k := by omega
      dsimp only [matMul, ret]
      simp only [hik, hi0, ↓reduceDIte]
      have hL : (∑ x : Fin (M.dim ⟨i, Nat.lt_of_succ_lt hi⟩),
          ret' t₀ ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨r.1, by rw [← hS_dim_le ⟨i, Nat.lt_of_succ_lt hi⟩ hi0]; exact r.2⟩
            (toM' ⟨i, Nat.lt_of_succ_lt hi⟩ hi0 x) * M.beta i hi x c) =
          matMul (ret' t₀ ⟨i, Nat.lt_of_succ_lt hi⟩) (M'.beta i hi)
            ⟨r.1, by rw [← hS_dim_le ⟨i, Nat.lt_of_succ_lt hi⟩ hi0]; exact r.2⟩ (toM' ⟨i + 1, hi⟩ hik c) := by
        dsimp only [matMul]
        refine Finset.sum_bij (fun x _ => toM' ⟨i, Nat.lt_of_succ_lt hi⟩ hi0 x) (fun _ _ => Finset.mem_univ _)
          (fun x₁ _ x₂ _ h => Fin.ext (congrArg (Fin.val : Fin (M'.dim ⟨i, Nat.lt_of_succ_lt hi⟩) → ℕ) h))
          (fun x' _ => ⟨fromM' ⟨i, Nat.lt_of_succ_lt hi⟩ hi0 x', Finset.mem_univ _, Fin.ext rfl⟩)
          (fun x _ => by dsimp only [M', altRestrictRep, toM']; simp only [hik, ↓reduceDIte])
      rw [hL, hrb' t₀ i hi]
      dsimp only [matMul]
      refine Finset.sum_bij (fun x _ => ⟨x.1, by rw [hS_dim_le ⟨i + 1, hi⟩ hik]; exact x.2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun x₁ _ x₂ _ h => Fin.ext (congrArg (Fin.val : Fin (S.dim ⟨i + 1, hi⟩) → ℕ) h))
        (fun y _ => ⟨⟨y.1, by rw [← hS_dim_le ⟨i + 1, hi⟩ hik]; exact y.2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun x _ => by
          rw [altSegRep_beta par hpar (L.get t₀), altSegRep_beta par hpar s_new])
    · by_cases hki : i = k
      · subst hki
        dsimp only [matMul, ret]
        have hnot : ¬(i + 1 ≤ i) := by omega
        have hjm : (⟨i + 1, hi⟩ : Fin N) = m := Fin.ext hkm
        simp only [le_rfl, hnot, hjm, ↓reduceDIte]
        have hS1 : S.dim ⟨i + 1, hi⟩ = 1 := by rw [hjm]; exact hS_dim_m
        symm
        rw [Finset.sum_eq_single ⟨0, by rw [hS1]; exact Nat.zero_lt_one⟩]
        · rw [altSegRep_beta par hpar s_new, if_neg hpar_k, one_mul]
          have hd1 : S.dim ⟨i, Nat.lt_of_succ_lt hi⟩ = 1 := (hS_dim_le ⟨i, Nat.lt_of_succ_lt hi⟩ le_rfl).trans hdim_t0
          have hr0 : r.1 = 0 := by have := r.2; omega
          dsimp only [B]
          symm
          congr 1; funext x; congr 2; exact Fin.ext hr0
        · intro x _ hx; exact absurd (Fin.ext (by have := x.2; omega)) hx
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hgt : m.1 < (⟨i + 1, hi⟩ : Fin N).1 := by dsimp only; omega
        exact Fin.elim0 ((hmax ⟨i + 1, hi⟩ hgt) ▸ c)
  have hinc_a : ∀ (i : ℕ) (hi : i + 1 < N),
      matMul (M.alpha i hi) (inc ⟨i, Nat.lt_of_succ_lt hi⟩) = matMul (inc ⟨i + 1, hi⟩) (S.alpha i hi) := by
    intro i hi; funext r c
    by_cases hik : i + 1 ≤ k
    · have hi0 : i ≤ k := by omega
      dsimp only [matMul, inc]
      simp only [hik, hi0, ↓reduceDIte]
      have hL : (∑ y : Fin (M.dim ⟨i, Nat.lt_of_succ_lt hi⟩),
          M.alpha i hi r y *
          (∑ t : Fin L.length, if hB : isAct t then
            (∑ x : Fin ((altSegRep F N par (L.get t)).dim ⟨i, Nat.lt_of_succ_lt hi⟩),
              inc' t ⟨i, Nat.lt_of_succ_lt hi⟩ (toM' ⟨i, Nat.lt_of_succ_lt hi⟩ hi0 y) x) *
            (v₀⁻¹ * B t ⟨0, by rw [hact_dim t hB]; omega⟩ c₀)
          else 0)) =
          ∑ t : Fin L.length, if hB : isAct t then
            (matMul (matMul (M'.alpha i hi) (inc' t ⟨i, Nat.lt_of_succ_lt hi⟩))
                (fun (_ : Fin ((altSegRep F N par (L.get t)).dim ⟨i, Nat.lt_of_succ_lt hi⟩))
                  (_ : Fin ((altSegRep F N par (L.get t₀)).dim ⟨i, Nat.lt_of_succ_lt hi⟩)) => (1 : F))
              (toM' ⟨i + 1, hi⟩ hik r) ⟨c.1, by rw [← hS_dim_le ⟨i, Nat.lt_of_succ_lt hi⟩ hi0]; exact c.2⟩) *
            (v₀⁻¹ * B t ⟨0, by rw [hact_dim t hB]; omega⟩ c₀)
          else 0 := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro t _
        by_cases hB : isAct t
        · simp only [hB, ↓reduceDIte]
          simp_rw [← mul_assoc]
          rw [← Finset.sum_mul]; congr 1
          rw [← Finset.sum_mul]; congr 1
          dsimp only [matMul]
          simp_rw [mul_one, Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro x _
          refine Finset.sum_bij (fun y _ => toM' ⟨i, Nat.lt_of_succ_lt hi⟩ hi0 y) (fun _ _ => Finset.mem_univ _)
            (fun y₁ _ y₂ _ h => Fin.ext (congrArg (Fin.val : Fin (M'.dim ⟨i, Nat.lt_of_succ_lt hi⟩) → ℕ) h))
            (fun y' _ => ⟨fromM' ⟨i, Nat.lt_of_succ_lt hi⟩ hi0 y', Finset.mem_univ _, Fin.ext rfl⟩)
            (fun y _ => by dsimp only [M', altRestrictRep, toM']; simp only [hik, ↓reduceDIte])
        · simp only [hB, ↓reduceDIte, mul_zero, Finset.sum_const_zero]
      have hR : (∑ y : Fin (S.dim ⟨i + 1, hi⟩),
          (∑ t : Fin L.length, if hB : isAct t then
            (∑ x : Fin ((altSegRep F N par (L.get t)).dim ⟨i + 1, hi⟩),
              inc' t ⟨i + 1, hi⟩ (toM' ⟨i + 1, hi⟩ hik r) x) *
            (v₀⁻¹ * B t ⟨0, by rw [hact_dim t hB]; omega⟩ c₀)
          else 0) * S.alpha i hi y c) =
          ∑ t : Fin L.length, if hB : isAct t then
            (matMul (inc' t ⟨i + 1, hi⟩)
                (matMul (fun (_ : Fin ((altSegRep F N par (L.get t)).dim ⟨i + 1, hi⟩))
                    (_ : Fin ((altSegRep F N par (L.get t₀)).dim ⟨i + 1, hi⟩)) => (1 : F))
                  ((altSegRep F N par (L.get t₀)).alpha i hi))
              (toM' ⟨i + 1, hi⟩ hik r) ⟨c.1, by rw [← hS_dim_le ⟨i, Nat.lt_of_succ_lt hi⟩ hi0]; exact c.2⟩) *
            (v₀⁻¹ * B t ⟨0, by rw [hact_dim t hB]; omega⟩ c₀)
          else 0 := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro t _
        by_cases hB : isAct t
        · simp only [hB, ↓reduceDIte]
          simp_rw [← Finset.sum_mul]
          rw [Finset.sum_congr rfl (fun y _ => mul_right_comm _ _ (S.alpha i hi y c))]
          rw [← Finset.sum_mul]; congr 1
          rw [← matMul_assoc]
          dsimp only [matMul]
          simp_rw [mul_one]
          refine Finset.sum_bij (fun y _ => ⟨y.1, by rw [← hS_dim_le ⟨i + 1, hi⟩ hik]; exact y.2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun y₁ _ y₂ _ h => Fin.ext (congrArg (Fin.val : Fin ((altSegRep F N par (L.get t₀)).dim ⟨i + 1, hi⟩) → ℕ) h))
            (fun y' _ => ⟨⟨y'.1, by rw [hS_dim_le ⟨i + 1, hi⟩ hik]; exact y'.2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            (fun y _ => by
              congr 1
              rw [altSegRep_alpha par hpar s_new, altSegRep_alpha par hpar (L.get t₀)])
        · simp only [hB, ↓reduceDIte, zero_mul, Finset.sum_const_zero]
      rw [hL, hR]
      apply Finset.sum_congr rfl; intro t _
      by_cases hB : isAct t
      · simp only [hB, ↓reduceDIte]
        congr 1
        have hhom := (altInterval_hom (F := F) par hpar (L.get t₀) (L.get t)
          ((hact_b t₀ ⟨r₀, c₀, hv₀_ne⟩).trans (hact_b t hB).symm) (hmin_t₀ t hB)).1 i hi
        rw [hia' t i hi, matMul_assoc, hhom]
      · simp only [hB, ↓reduceDIte]
    · by_cases hki : i = k
      · subst hki
        have hα0 := halt.1 i hi hpar_k
        dsimp only [matMul]
        rw [hα0]
        have hL : (∑ x : Fin (M.dim ⟨i, Nat.lt_of_succ_lt hi⟩), (0 : F) * inc ⟨i, Nat.lt_of_succ_lt hi⟩ x c) = 0 := by simp
        have hR : (∑ x : Fin (S.dim ⟨i + 1, hi⟩), inc ⟨i + 1, hi⟩ r x * S.alpha i hi x c) = 0 := by
          apply Finset.sum_eq_zero; intro x _
          rw [altSegRep_alpha par hpar s_new, if_neg hpar_k, mul_zero]
        rw [hL, hR]
      · have hgt : m.1 < (⟨i + 1, hi⟩ : Fin N).1 := by dsimp only; omega
        exact Fin.elim0 ((hmax ⟨i + 1, hi⟩ hgt) ▸ r)
  have hinc_b : ∀ (i : ℕ) (hi : i + 1 < N),
      matMul (M.beta i hi) (inc ⟨i + 1, hi⟩) = matMul (inc ⟨i, Nat.lt_of_succ_lt hi⟩) (S.beta i hi) := by
    intro i hi; funext r c
    by_cases hik : i + 1 ≤ k
    · have hi0 : i ≤ k := by omega
      dsimp only [matMul, inc]
      simp only [hik, hi0, ↓reduceDIte]
      have hL : (∑ y : Fin (M.dim ⟨i + 1, hi⟩),
          M.beta i hi r y *
          (∑ t : Fin L.length, if hB : isAct t then
            (∑ x : Fin ((altSegRep F N par (L.get t)).dim ⟨i + 1, hi⟩),
              inc' t ⟨i + 1, hi⟩ (toM' ⟨i + 1, hi⟩ hik y) x) *
            (v₀⁻¹ * B t ⟨0, by rw [hact_dim t hB]; omega⟩ c₀)
          else 0)) =
          ∑ t : Fin L.length, if hB : isAct t then
            (matMul (matMul (M'.beta i hi) (inc' t ⟨i + 1, hi⟩))
                (fun (_ : Fin ((altSegRep F N par (L.get t)).dim ⟨i + 1, hi⟩))
                  (_ : Fin ((altSegRep F N par (L.get t₀)).dim ⟨i + 1, hi⟩)) => (1 : F))
              (toM' ⟨i, Nat.lt_of_succ_lt hi⟩ hi0 r) ⟨c.1, by rw [← hS_dim_le ⟨i + 1, hi⟩ hik]; exact c.2⟩) *
            (v₀⁻¹ * B t ⟨0, by rw [hact_dim t hB]; omega⟩ c₀)
          else 0 := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro t _
        by_cases hB : isAct t
        · simp only [hB, ↓reduceDIte]
          simp_rw [← mul_assoc]
          rw [← Finset.sum_mul]; congr 1
          rw [← Finset.sum_mul]; congr 1
          dsimp only [matMul]
          simp_rw [mul_one, Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro x _
          refine Finset.sum_bij (fun y _ => toM' ⟨i + 1, hi⟩ hik y) (fun _ _ => Finset.mem_univ _)
            (fun y₁ _ y₂ _ h => Fin.ext (congrArg (Fin.val : Fin (M'.dim ⟨i + 1, hi⟩) → ℕ) h))
            (fun y' _ => ⟨fromM' ⟨i + 1, hi⟩ hik y', Finset.mem_univ _, Fin.ext rfl⟩)
            (fun y _ => by dsimp only [M', altRestrictRep, toM']; simp only [hik, ↓reduceDIte])
        · simp only [hB, ↓reduceDIte, mul_zero, Finset.sum_const_zero]
      have hR : (∑ y : Fin (S.dim ⟨i, Nat.lt_of_succ_lt hi⟩),
          (∑ t : Fin L.length, if hB : isAct t then
            (∑ x : Fin ((altSegRep F N par (L.get t)).dim ⟨i, Nat.lt_of_succ_lt hi⟩),
              inc' t ⟨i, Nat.lt_of_succ_lt hi⟩ (toM' ⟨i, Nat.lt_of_succ_lt hi⟩ hi0 r) x) *
            (v₀⁻¹ * B t ⟨0, by rw [hact_dim t hB]; omega⟩ c₀)
          else 0) * S.beta i hi y c) =
          ∑ t : Fin L.length, if hB : isAct t then
            (matMul (inc' t ⟨i, Nat.lt_of_succ_lt hi⟩)
                (matMul (fun (_ : Fin ((altSegRep F N par (L.get t)).dim ⟨i, Nat.lt_of_succ_lt hi⟩))
                    (_ : Fin ((altSegRep F N par (L.get t₀)).dim ⟨i, Nat.lt_of_succ_lt hi⟩)) => (1 : F))
                  ((altSegRep F N par (L.get t₀)).beta i hi))
              (toM' ⟨i, Nat.lt_of_succ_lt hi⟩ hi0 r) ⟨c.1, by rw [← hS_dim_le ⟨i + 1, hi⟩ hik]; exact c.2⟩) *
            (v₀⁻¹ * B t ⟨0, by rw [hact_dim t hB]; omega⟩ c₀)
          else 0 := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro t _
        by_cases hB : isAct t
        · simp only [hB, ↓reduceDIte]
          simp_rw [← Finset.sum_mul]
          rw [Finset.sum_congr rfl (fun y _ => mul_right_comm _ _ (S.beta i hi y c))]
          rw [← Finset.sum_mul]; congr 1
          rw [← matMul_assoc]
          dsimp only [matMul]
          simp_rw [mul_one]
          refine Finset.sum_bij (fun y _ => ⟨y.1, by rw [← hS_dim_le ⟨i, Nat.lt_of_succ_lt hi⟩ hi0]; exact y.2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun y₁ _ y₂ _ h => Fin.ext (congrArg (Fin.val : Fin ((altSegRep F N par (L.get t₀)).dim ⟨i, Nat.lt_of_succ_lt hi⟩) → ℕ) h))
            (fun y' _ => ⟨⟨y'.1, by rw [hS_dim_le ⟨i, Nat.lt_of_succ_lt hi⟩ hi0]; exact y'.2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            (fun y _ => by
              congr 1
              rw [altSegRep_beta par hpar s_new, altSegRep_beta par hpar (L.get t₀)])
        · simp only [hB, ↓reduceDIte, zero_mul, Finset.sum_const_zero]
      rw [hL, hR]
      apply Finset.sum_congr rfl; intro t _
      by_cases hB : isAct t
      · simp only [hB, ↓reduceDIte]
        congr 1
        have hhom := (altInterval_hom (F := F) par hpar (L.get t₀) (L.get t)
          ((hact_b t₀ ⟨r₀, c₀, hv₀_ne⟩).trans (hact_b t hB).symm) (hmin_t₀ t hB)).2 i hi
        rw [hib' t i hi, matMul_assoc, hhom]
      · simp only [hB, ↓reduceDIte]
    · by_cases hki : i = k
      · subst hki
        dsimp only [matMul, inc]
        have hnot : ¬(i + 1 ≤ i) := by omega
        have hjm : (⟨i + 1, hi⟩ : Fin N) = m := Fin.ext hkm
        simp only [le_rfl, hnot, hjm, ↓reduceDIte]
        have hL : (∑ x : Fin (M.dim ⟨i + 1, hi⟩),
            M.beta i hi r x * (if x.1 = c₀.1 then v₀⁻¹ else 0)) =
            M.beta i hi r c₀ * v₀⁻¹ := by
          rw [Finset.sum_eq_single c₀]
          · simp
          · intro x _ hxc; have hne : x.1 ≠ c₀.1 := fun h => hxc (Fin.ext h); simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hSk1 : S.dim ⟨i, Nat.lt_of_succ_lt hi⟩ = 1 := by
          rw [hS_dim_le mk le_rfl]; exact hdim_t0
        rw [hL, Finset.sum_eq_single ⟨0, by omega⟩]
        · rw [altSegRep_beta par hpar s_new, if_neg hpar_k, mul_one]
          have hsum_eq : (∑ t : Fin L.length, if hB : isAct t then
              (∑ x : Fin ((altSegRep F N par (L.get t)).dim mk), inc' t mk (toM' mk le_rfl r) x) *
              (v₀⁻¹ * B t ⟨0, by rw [hact_dim t hB]; omega⟩ c₀)
            else 0) =
            (∑ t : Fin L.length, ∑ x : Fin ((altSegRep F N par (L.get t)).dim mk),
              inc' t mk (toM' mk le_rfl r) x * B t x c₀) * v₀⁻¹ := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro t _
            by_cases hB : isAct t
            · simp only [hB, ↓reduceDIte]
              rw [mul_comm v₀⁻¹, ← mul_assoc]
              congr 1
              rw [Finset.sum_mul]
              apply Finset.sum_congr rfl; intro x _
              have hd1 : (altSegRep F N par (L.get t)).dim mk = 1 := hact_dim t hB
              have hx0 : x = ⟨0, by omega⟩ := Fin.ext (by have := x.2; omega)
              rw [hx0]
            · simp only [hB, ↓reduceDIte]
              symm; rw [mul_eq_zero]; left
              apply Finset.sum_eq_zero; intro x _
              have hB0 : B t x c₀ = 0 := by by_contra hne; exact hB ⟨x, c₀, hne⟩
              rw [hB0, mul_zero]
          rw [hsum_eq]
          congr 1
          have h3 : (∑ t : Fin L.length, ∑ x : Fin ((altSegRep F N par (L.get t)).dim mk),
              inc' t mk (toM' mk le_rfl r) x * B t x c₀) =
              ∑ y : Fin (M.dim mk),
                (∑ t : Fin L.length, matMul (inc' t mk) (ret' t mk) (toM' mk le_rfl r) (toM' mk le_rfl y)) *
                M.beta i hi y c₀ := by
            dsimp only [B, matMul]
            simp_rw [Finset.mul_sum, ← mul_assoc, Finset.sum_mul]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro t _
            exact Finset.sum_comm
          rw [h3]
          simp_rw [hsum' mk]
          rw [Finset.sum_eq_single r]
          · simp [matId]
          · intro y _ hyr
            have hne : toM' mk le_rfl r ≠ toM' mk le_rfl y := fun h => hyr (Fin.ext (congrArg (Fin.val : Fin (M'.dim mk) → ℕ) h).symm)
            simp [matId, hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro x _ hx; exact absurd (Fin.ext (by have := x.2; omega)) hx
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hgt : m.1 < (⟨i + 1, hi⟩ : Fin N).1 := by dsimp only; omega
        exact Fin.elim0 ((hS_dim_gt ⟨i + 1, hi⟩ hgt) ▸ c)
  rcases blockRep_split_retract S M inc ret hri hinc_a hinc_b hret_a hret_b with ⟨M₂, _, ⟨iso⟩⟩
  have htd := totalDim_iso_directSum iso
  have hSpos : 0 < totalDim S := by
    have hle : S.dim m ≤ totalDim S := fin_le_sum S.dim m
    rw [hS_dim_m] at hle; omega
  exact ⟨s_new, M₂, isAltRep_of_iso_summand par halt iso, by omega, ⟨iso⟩⟩

private lemma eq_alpha_of_eq {F : Type 0} [Field F] {N : ℕ} {M₁ M₂ : BlockRep F N}
    (h : M₁ = M₂) (i : ℕ) (hi : i + 1 < N)
    (r : Fin (M₁.dim ⟨i + 1, hi⟩)) (c : Fin (M₁.dim ⟨i, Nat.lt_of_succ_lt hi⟩)) :
    M₁.alpha i hi r c = M₂.alpha i hi ⟨r.1, h ▸ r.2⟩ ⟨c.1, h ▸ c.2⟩ := by
  subst h; rfl

private lemma eq_beta_of_eq {F : Type 0} [Field F] {N : ℕ} {M₁ M₂ : BlockRep F N}
    (h : M₁ = M₂) (i : ℕ) (hi : i + 1 < N)
    (r : Fin (M₁.dim ⟨i, Nat.lt_of_succ_lt hi⟩)) (c : Fin (M₁.dim ⟨i + 1, hi⟩)) :
    M₁.beta i hi r c = M₂.beta i hi ⟨r.1, h ▸ r.2⟩ ⟨c.1, h ▸ c.2⟩ := by
  subst h; rfl

private lemma list_get_map_alpha {F : Type 0} [Field F] [DecidableEq F] {N : ℕ}
    (L : List (AltSeg N)) (par : ℕ) (t : Fin L.length) (i : ℕ) (hi : i + 1 < N)
    (r : Fin (((L.map (altSegRep F N par)).get ⟨t.1, by simp [t.2]⟩).dim ⟨i + 1, hi⟩))
    (c : Fin (((L.map (altSegRep F N par)).get ⟨t.1, by simp [t.2]⟩).dim ⟨i, Nat.lt_of_succ_lt hi⟩)) :
    ((L.map (altSegRep F N par)).get ⟨t.1, by simp [t.2]⟩).alpha i hi r c =
    (altSegRep F N par (L.get t)).alpha i hi
      ⟨r.1, by have := r.2; simp at this; exact this⟩
      ⟨c.1, by have := c.2; simp at this; exact this⟩ :=
  eq_alpha_of_eq (by simp) i hi r c

private lemma list_get_map_beta {F : Type 0} [Field F] [DecidableEq F] {N : ℕ}
    (L : List (AltSeg N)) (par : ℕ) (t : Fin L.length) (i : ℕ) (hi : i + 1 < N)
    (r : Fin (((L.map (altSegRep F N par)).get ⟨t.1, by simp [t.2]⟩).dim ⟨i, Nat.lt_of_succ_lt hi⟩))
    (c : Fin (((L.map (altSegRep F N par)).get ⟨t.1, by simp [t.2]⟩).dim ⟨i + 1, hi⟩)) :
    ((L.map (altSegRep F N par)).get ⟨t.1, by simp [t.2]⟩).beta i hi r c =
    (altSegRep F N par (L.get t)).beta i hi
      ⟨r.1, by have := r.2; simp at this; exact this⟩
      ⟨c.1, by have := c.2; simp at this; exact this⟩ :=
  eq_beta_of_eq (by simp) i hi r c

private lemma decomp_alt_quiver {F : Type 0} [Field F] [DecidableEq F] {N : ℕ}
    (par : ℕ) (hpar : par = 0 ∨ par = 1) (D : ℕ) :
    ∀ (M : BlockRep F N), IsAltRep par M → totalDim M ≤ D →
      ∃ L : List (AltSeg N),
        Nonempty (BlockRepIso M (blockDirectSumList (L.map (altSegRep F N par)))) := by
  induction D with
  | zero =>
    intro M _ hD
    have h0 : ∀ j : Fin N, M.dim j = 0 := by
      intro j
      have hle : M.dim j ≤ totalDim M := fin_le_sum M.dim j
      omega
    exact ⟨[], ⟨blockZero_of_dim_zero M h0⟩⟩
  | succ D ih =>
    intro M halt hD
    by_cases hall0 : ∀ j : Fin N, M.dim j = 0
    · exact ⟨[], ⟨blockZero_of_dim_zero M hall0⟩⟩
    · have hex : ∃ j : Fin N, 0 < M.dim j := by
        have h1 : ¬ ∀ j : Fin N, ¬ (0 < M.dim j) := fun h => hall0 (fun j => by have := h j; omega)
        exact exists_fin_of_not_forall h1
      rcases exists_max_fin hex with ⟨m, hm_pos, hm_max⟩
      have hmax : ∀ j : Fin N, m.1 < j.1 → M.dim j = 0 := by
        intro j hj
        have := hm_max j hj; omega
      by_cases hm0 : m.1 = 0
      · have hzero : ∀ (i : ℕ) (hi : i + 1 < N), i + 1 = m.1 →
            (M.alpha i hi = fun _ _ => 0) ∧ (M.beta i hi = fun _ _ => 0) := by
          intro i _ h; omega
        rcases alt_peel_simple M par halt m hm_pos hmax hzero with ⟨M₂, halt₂, hlt₂, ⟨iso₁⟩⟩
        rcases ih M₂ halt₂ (by omega) with ⟨L₂, ⟨iso₂⟩⟩
        exact ⟨⟨m, m, le_rfl⟩ :: L₂, ⟨blockRepIso_trans iso₁ (blockDirectSum_congr (blockRepIso_refl _) iso₂)⟩⟩
      · have hk_lt : m.1 - 1 + 1 < N := by have := m.2; omega
        let k := m.1 - 1
        have hkm : k + 1 = m.1 := by omega
        by_cases hαβ0 : (M.alpha k hk_lt = fun _ _ => 0) ∧ (M.beta k hk_lt = fun _ _ => 0)
        · have hzero : ∀ (i : ℕ) (hi : i + 1 < N), i + 1 = m.1 →
              (M.alpha i hi = fun _ _ => 0) ∧ (M.beta i hi = fun _ _ => 0) := by
            intro i hi heq
            have hik : i = k := by omega
            subst hik; exact hαβ0
          rcases alt_peel_simple M par halt m hm_pos hmax hzero with ⟨M₂, halt₂, hlt₂, ⟨iso₁⟩⟩
          rcases ih M₂ halt₂ (by omega) with ⟨L₂, ⟨iso₂⟩⟩
          exact ⟨⟨m, m, le_rfl⟩ :: L₂, ⟨blockRepIso_trans iso₁ (blockDirectSum_congr (blockRepIso_refl _) iso₂)⟩⟩
        · let M' := altRestrictRep M par hpar halt k
          have hM'_lt : totalDim M' < totalDim M := altRestrictRep_totalDim_lt M par hpar halt k m (by omega) hm_pos
          rcases ih M' (altRestrictRep_isAlt M par hpar halt k) (by omega) with ⟨L, ⟨iso'⟩⟩
          rcases blockDirectSumList_summands (L.map (altSegRep F N par)) with
            ⟨incS, retS, hriS, horthS, hsumS, hiaS, hibS, hraS, hrbS⟩
          let inc' : (t : Fin L.length) → (j : Fin N) →
              Fin (M'.dim j) → Fin ((altSegRep F N par (L.get t)).dim j) → F :=
            fun t j => matMul (iso'.invMat j)
              (fun r c => incS ⟨t.1, by simp [t.2]⟩ j r ⟨c.1, by simp⟩)
          let ret' : (t : Fin L.length) → (j : Fin N) →
              Fin ((altSegRep F N par (L.get t)).dim j) → Fin (M'.dim j) → F :=
            fun t j => matMul
              (fun r c => retS ⟨t.1, by simp [t.2]⟩ j ⟨r.1, by simp⟩ c)
              (iso'.toMat j)
          have hri' : ∀ (t : Fin L.length) (j : Fin N), matMul (ret' t j) (inc' t j) = matId := by
            intro t j; dsimp only [ret', inc']
            rw [matMul_assoc, ← matMul_assoc (iso'.toMat j), iso'.right_inv, matMul_id_left]
            funext r c
            have h := congrFun (congrFun (hriS ⟨t.1, by simp [t.2]⟩ j) ⟨r.1, by simp⟩) ⟨c.1, by simp⟩
            dsimp only [matMul, matId] at h ⊢
            rw [h]
            have hiff : (⟨r.1, by simp⟩ : Fin (((L.map (altSegRep F N par)).get ⟨t.1, by simp [t.2]⟩).dim j)) = ⟨c.1, by simp⟩ ↔ r = c := by
              simp [Fin.ext_iff]
            simp [hiff]
          have horth' : ∀ (t u : Fin L.length), t ≠ u → ∀ (j : Fin N), matMul (ret' t j) (inc' u j) = fun _ _ => 0 := by
            intro t u htu j; dsimp only [ret', inc']
            rw [matMul_assoc, ← matMul_assoc (iso'.toMat j), iso'.right_inv, matMul_id_left]
            have hne : (⟨t.1, by simp [t.2]⟩ : Fin (L.map (altSegRep F N par)).length) ≠ ⟨u.1, by simp [u.2]⟩ :=
              fun h => htu (Fin.ext (congrArg (Fin.val : Fin (L.map (altSegRep F N par)).length → ℕ) h))
            funext r c
            exact congrFun (congrFun (horthS _ _ hne j) ⟨r.1, by simp⟩) ⟨c.1, by simp⟩
          have hsum' : ∀ (j : Fin N) (r c : Fin (M'.dim j)),
              (∑ t : Fin L.length, matMul (inc' t j) (ret' t j) r c) = matId r c := by
            intro j r c
            have h1 : (∑ t : Fin L.length, matMul (inc' t j) (ret' t j) r c) =
                ∑ x : Fin ((blockDirectSumList (L.map (altSegRep F N par))).dim j),
                  ∑ y : Fin ((blockDirectSumList (L.map (altSegRep F N par))).dim j),
                    iso'.invMat j r x * (∑ t : Fin (L.map (altSegRep F N par)).length,
                      matMul (incS t j) (retS t j) x y) * iso'.toMat j y c := by
              have hstep : ∀ t : Fin L.length,
                  matMul (inc' t j) (ret' t j) r c =
                  ∑ x : Fin ((blockDirectSumList (L.map (altSegRep F N par))).dim j),
                    ∑ y : Fin ((blockDirectSumList (L.map (altSegRep F N par))).dim j),
                      iso'.invMat j r x * matMul (incS ⟨t.1, by simp [t.2]⟩ j) (retS ⟨t.1, by simp [t.2]⟩ j) x y *
                      iso'.toMat j y c := by
                intro t
                dsimp only [inc', ret']
                rw [matMul_assoc (iso'.invMat j), ← matMul_assoc _ _ (iso'.toMat j)]
                dsimp only [matMul]
                apply Finset.sum_congr rfl; intro x _
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl; intro y _
                rw [← mul_assoc]
                congr 2
                refine Finset.sum_bij (fun z _ => ⟨z.1, by simp⟩) (fun _ _ => Finset.mem_univ _)
                  (fun z₁ _ z₂ _ h => Fin.ext (congrArg (Fin.val : Fin (((L.map (altSegRep F N par)).get ⟨t.1, by simp [t.2]⟩).dim j) → ℕ) h))
                  (fun z' _ => ⟨⟨z'.1, by have := z'.2; simp at this; exact this⟩, Finset.mem_univ _, Fin.ext rfl⟩)
                  (fun _ _ => rfl)
              simp_rw [hstep]
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro x _
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro y _
              simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
              congr 2
              refine Finset.sum_bij (fun t _ => ⟨t.1, by simp [t.2]⟩) (fun _ _ => Finset.mem_univ _)
                (fun t₁ _ t₂ _ h => Fin.ext (congrArg (Fin.val : Fin (L.map (altSegRep F N par)).length → ℕ) h))
                (fun t' _ => ⟨⟨t'.1, by have := t'.2; simp at this; exact this⟩, Finset.mem_univ _, Fin.ext rfl⟩)
                (fun _ _ => rfl)
            rw [h1]
            simp_rw [hsumS j]
            have h2 : (∑ x : Fin ((blockDirectSumList (L.map (altSegRep F N par))).dim j),
                ∑ y : Fin ((blockDirectSumList (L.map (altSegRep F N par))).dim j),
                  iso'.invMat j r x * matId x y * iso'.toMat j y c) =
                matMul (iso'.invMat j) (iso'.toMat j) r c := by
              dsimp only [matMul, matId]
              apply Finset.sum_congr rfl; intro x _
              rw [Finset.sum_eq_single x]
              · simp
              · intro y _ hyx; simp [Ne.symm hyx]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [h2, iso'.left_inv]
          have hia' : ∀ (t : Fin L.length) (i : ℕ) (hi : i + 1 < N),
              matMul (M'.alpha i hi) (inc' t ⟨i, Nat.lt_of_succ_lt hi⟩) =
              matMul (inc' t ⟨i + 1, hi⟩) ((altSegRep F N par (L.get t)).alpha i hi) := by
            intro t i hi; dsimp only [inc']
            have hsym := (blockRepIso_symm iso').comm_alpha i hi
            dsimp only [blockRepIso_symm] at hsym
            rw [← matMul_assoc, ← hsym, matMul_assoc, matMul_assoc]
            have hS := hiaS ⟨t.1, by simp [t.2]⟩ i hi
            funext r c; dsimp only [matMul]
            apply Finset.sum_congr rfl; intro x _
            congr 1
            have h1 := congrFun (congrFun hS x) ⟨c.1, by simp⟩
            dsimp only [matMul] at h1 ⊢
            rw [h1]
            refine Finset.sum_bij (fun z _ => ⟨z.1, by have := z.2; simp at this; exact this⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun z₁ _ z₂ _ h => Fin.ext (congrArg (Fin.val : Fin ((altSegRep F N par (L.get t)).dim ⟨i + 1, hi⟩) → ℕ) h))
              (fun z' _ => ⟨⟨z'.1, by simp⟩, Finset.mem_univ _, Fin.ext rfl⟩)
              (fun z _ => by congr 1; exact list_get_map_alpha L par t i hi z ⟨c.1, by simp⟩)
          have hib' : ∀ (t : Fin L.length) (i : ℕ) (hi : i + 1 < N),
              matMul (M'.beta i hi) (inc' t ⟨i + 1, hi⟩) =
              matMul (inc' t ⟨i, Nat.lt_of_succ_lt hi⟩) ((altSegRep F N par (L.get t)).beta i hi) := by
            intro t i hi; dsimp only [inc']
            have hsym := (blockRepIso_symm iso').comm_beta i hi
            dsimp only [blockRepIso_symm] at hsym
            rw [← matMul_assoc, ← hsym, matMul_assoc, matMul_assoc]
            have hS := hibS ⟨t.1, by simp [t.2]⟩ i hi
            funext r c; dsimp only [matMul]
            apply Finset.sum_congr rfl; intro x _
            congr 1
            have h1 := congrFun (congrFun hS x) ⟨c.1, by simp⟩
            dsimp only [matMul] at h1 ⊢
            rw [h1]
            refine Finset.sum_bij (fun z _ => ⟨z.1, by have := z.2; simp at this; exact this⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun z₁ _ z₂ _ h => Fin.ext (congrArg (Fin.val : Fin ((altSegRep F N par (L.get t)).dim ⟨i, Nat.lt_of_succ_lt hi⟩) → ℕ) h))
              (fun z' _ => ⟨⟨z'.1, by simp⟩, Finset.mem_univ _, Fin.ext rfl⟩)
              (fun z _ => by congr 1; exact list_get_map_beta L par t i hi z ⟨c.1, by simp⟩)
          have hra' : ∀ (t : Fin L.length) (i : ℕ) (hi : i + 1 < N),
              matMul (ret' t ⟨i + 1, hi⟩) (M'.alpha i hi) =
              matMul ((altSegRep F N par (L.get t)).alpha i hi) (ret' t ⟨i, Nat.lt_of_succ_lt hi⟩) := by
            intro t i hi; dsimp only [ret']
            rw [matMul_assoc, iso'.comm_alpha i hi, ← matMul_assoc, ← matMul_assoc]
            have hS := hraS ⟨t.1, by simp [t.2]⟩ i hi
            funext r c; dsimp only [matMul]
            apply Finset.sum_congr rfl; intro x _
            congr 1
            have h1 := congrFun (congrFun hS ⟨r.1, by simp⟩) x
            dsimp only [matMul] at h1 ⊢
            rw [h1]
            refine Finset.sum_bij (fun z _ => ⟨z.1, by have := z.2; simp at this; exact this⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun z₁ _ z₂ _ h => Fin.ext (congrArg (Fin.val : Fin ((altSegRep F N par (L.get t)).dim ⟨i, Nat.lt_of_succ_lt hi⟩) → ℕ) h))
              (fun z' _ => ⟨⟨z'.1, by simp⟩, Finset.mem_univ _, Fin.ext rfl⟩)
              (fun z _ => by congr 1; exact list_get_map_alpha L par t i hi ⟨r.1, by simp⟩ z)
          have hrb' : ∀ (t : Fin L.length) (i : ℕ) (hi : i + 1 < N),
              matMul (ret' t ⟨i, Nat.lt_of_succ_lt hi⟩) (M'.beta i hi) =
              matMul ((altSegRep F N par (L.get t)).beta i hi) (ret' t ⟨i + 1, hi⟩) := by
            intro t i hi; dsimp only [ret']
            rw [matMul_assoc, iso'.comm_beta i hi, ← matMul_assoc, ← matMul_assoc]
            have hS := hrbS ⟨t.1, by simp [t.2]⟩ i hi
            funext r c; dsimp only [matMul]
            apply Finset.sum_congr rfl; intro x _
            congr 1
            have h1 := congrFun (congrFun hS ⟨r.1, by simp⟩) x
            dsimp only [matMul] at h1 ⊢
            rw [h1]
            refine Finset.sum_bij (fun z _ => ⟨z.1, by have := z.2; simp at this; exact this⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun z₁ _ z₂ _ h => Fin.ext (congrArg (Fin.val : Fin ((altSegRep F N par (L.get t)).dim ⟨i + 1, hi⟩) → ℕ) h))
              (fun z' _ => ⟨⟨z'.1, by simp⟩, Finset.mem_univ _, Fin.ext rfl⟩)
              (fun z _ => by congr 1; exact list_get_map_beta L par t i hi ⟨r.1, by simp⟩ z)
          by_cases hpar_k : k % 2 = par
          · have hα_ne : M.alpha k hk_lt ≠ fun _ _ => 0 := by
              intro hα0; exact hαβ0 ⟨hα0, halt.2 k hk_lt hpar_k⟩
            rcases alt_peel_alpha M par hpar halt m k hkm hpar_k hmax hα_ne L inc' ret'
              hri' horth' hsum' hia' hib' hra' hrb' with ⟨s_new, M₂, halt₂, hlt₂, ⟨iso₁⟩⟩
            rcases ih M₂ halt₂ (by omega) with ⟨L₂, ⟨iso₂⟩⟩
            exact ⟨s_new :: L₂, ⟨blockRepIso_trans iso₁ (blockDirectSum_congr (blockRepIso_refl _) iso₂)⟩⟩
          · have hβ_ne : M.beta k hk_lt ≠ fun _ _ => 0 := by
              intro hβ0; exact hαβ0 ⟨halt.1 k hk_lt hpar_k, hβ0⟩
            rcases alt_peel_beta M par hpar halt m k hkm hpar_k hmax hβ_ne L inc' ret'
              hri' horth' hsum' hia' hib' hra' hrb' with ⟨s_new, M₂, halt₂, hlt₂, ⟨iso₁⟩⟩
            rcases ih M₂ halt₂ (by omega) with ⟨L₂, ⟨iso₂⟩⟩
            exact ⟨s_new :: L₂, ⟨blockRepIso_trans iso₁ (blockDirectSum_congr (blockRepIso_refl _) iso₂)⟩⟩

/-! ### Section 4: Complete Part 2 Classification & Main Theorem Assembly -/

private lemma part2_complete_decomp {F : Type 0} [Field F] [DecidableEq F] {N : ℕ}
    (M : BlockRep F N) :
    ∃ ms : List (IndecIdx N),
      Nonempty (BlockRepIso M (blockDirectSumList (ms.map (canonRep F N)))) := by
  rcases peel_all_proj M with ⟨ps, M₁, hrad, ⟨iso₁⟩⟩
  rcases rad2_split M₁ hrad with ⟨M₀, M₁', halt₀, halt₁, ⟨iso₂⟩⟩
  rcases decomp_alt_quiver 0 (Or.inl rfl) (totalDim M₀) M₀ halt₀ le_rfl with ⟨L₀, ⟨iso₃⟩⟩
  rcases decomp_alt_quiver 1 (Or.inr rfl) (totalDim M₁') M₁' halt₁ le_rfl with ⟨L₁, ⟨iso₄⟩⟩
  let ms : List (IndecIdx N) := ps ++ (L₀.map (altIdx N 0) ++ L₁.map (altIdx N 1))
  refine ⟨ms, ⟨?_⟩⟩
  have h1 : BlockRepIso M
      (blockDirectSum (blockDirectSumList (ps.map (canonRep F N)))
        (blockDirectSum (blockDirectSumList (L₀.map (altSegRep F N 0)))
          (blockDirectSumList (L₁.map (altSegRep F N 1))))) :=
    blockRepIso_trans iso₁ (blockDirectSum_congr (blockRepIso_refl _)
      (blockRepIso_trans iso₂ (blockDirectSum_congr iso₃ iso₄)))
  have h2 : BlockRepIso
      (blockDirectSum (blockDirectSumList (L₀.map (altSegRep F N 0)))
        (blockDirectSumList (L₁.map (altSegRep F N 1))))
      (blockDirectSumList ((L₀.map (altIdx N 0) ++ L₁.map (altIdx N 1)).map (canonRep F N))) := by
    rw [List.map_append, List.map_map, List.map_map]
    exact blockDirectSumList_append _ _
  have h3 : BlockRepIso
      (blockDirectSum (blockDirectSumList (ps.map (canonRep F N)))
        (blockDirectSumList ((L₀.map (altIdx N 0) ++ L₁.map (altIdx N 1)).map (canonRep F N))))
      (blockDirectSumList (ms.map (canonRep F N))) := by
    simp only [ms, List.map_append]
    exact blockDirectSumList_append (ps.map (canonRep F N))
      ((L₀.map (altIdx N 0)).map (canonRep F N) ++ (L₁.map (altIdx N 1)).map (canonRep F N))
  exact blockRepIso_trans h1 (blockRepIso_trans (blockDirectSum_congr (blockRepIso_refl _) h2) h3)

private lemma part2_indec_unique {F : Type 0} [Field F] [DecidableEq F] {N : ℕ}
    (M : BlockRep F N) (hind : IsIndecomposable M) :
    ∃! m : IndecIdx N, Nonempty (BlockRepIso M (canonRep F N m)) := by
  rcases part2_complete_decomp M with ⟨ms, ⟨iso⟩⟩
  cases ms with
  | nil =>
    rcases hind.1 with ⟨j, hj⟩
    have h0 := blockRepIso_dim_eq iso j
    dsimp only [List.map, blockDirectSumList, blockZero] at h0
    omega
  | cons m ms' =>
    have hsplit := hind.2 (canonRep F N m) (blockDirectSumList (ms'.map (canonRep F N))) ⟨iso⟩
    have hm_nz : ¬ ∀ j : Fin N, (canonRep F N m).dim j = 0 := by
      intro h0
      rcases (canonRep_indec F N m).1 with ⟨j, hj⟩
      exact absurd (h0 j) (Nat.ne_of_gt hj)
    have htail0 : ∀ j : Fin N, (blockDirectSumList (ms'.map (canonRep F N))).dim j = 0 := by
      rcases hsplit with hA | hB
      · exact absurd hA hm_nz
      · exact hB
    have hiso_m : BlockRepIso M (canonRep F N m) :=
      blockRepIso_trans iso
        (blockRepIso_trans
          (blockDirectSum_congr (blockRepIso_refl _) (blockZero_of_dim_zero _ htail0))
          (blockDirectSum_zero_right _))
    refine ⟨m, ⟨hiso_m⟩, fun m' ⟨hiso'⟩ => ?_⟩
    exact (canonRep_inj F N m m' ⟨blockRepIso_trans (blockRepIso_symm hiso_m) hiso'⟩).symm

end OMA.P_mo_239893

theorem OMA.solution : type_of% @OMA.S_mo_239893.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro F _ _ N _
    exact ⟨fun m => ⟨OMA.P_mo_239893.canonRep_indec F N m, OMA.P_mo_239893.canonRep_hw F N m⟩,
      fun m₁ m₂ h => OMA.P_mo_239893.canonRep_inj F N m₁ m₂ h⟩
  · intro F _ _ N _
    exact ⟨fun M => OMA.P_mo_239893.part2_complete_decomp M,
      fun M h => OMA.P_mo_239893.part2_indec_unique M h⟩
  · intro N hN
    exact OMA.P_mo_239893.part3_counts N hN
  · exact OMA.P_mo_239893.part4_root_of_unity
