import OMAStatements.S_mo_196537

/-!
# Proof of MathOverflow 196537 (Counting Points on Hessenberg Varieties over a Finite Field)

Zero extra imports beyond `OMAStatements.S_mo_196537`.
-/

namespace OMA.P_mo_196537

open OMA.S_mo_196537

/-! ### Self-contained elementary helper lemmas -/

private lemma nat_smul_eq_mul (a b : ℕ) : a • b = a * b := by
  induction a with
  | zero => simp
  | succ k ih => rw [succ_nsmul, ih, Nat.succ_mul]

private lemma my_mul_sum {ι α : Type*} [DecidableEq ι] [Semiring α]
    (s : Finset ι) (f : ι → α) (a : α) :
    a * ∑ x ∈ s, f x = ∑ x ∈ s, a * f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, mul_add, ih, Finset.sum_insert hx]

private lemma my_sum_mul {ι α : Type*} [DecidableEq ι] [Semiring α]
    (s : Finset ι) (f : ι → α) (a : α) :
    (∑ x ∈ s, f x) * a = ∑ x ∈ s, f x * a := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, add_mul, ih, Finset.sum_insert hx]


private lemma my_zero_ne_one {F : Type 0} [Field F] : (0 : F) ≠ 1 := by
  intro h
  obtain ⟨x, y, hxy⟩ := exists_pair_ne F
  exact hxy (by rw [← one_mul x, ← one_mul y, ← h, zero_mul, zero_mul])

private lemma my_inv_mul_cancel {F : Type 0} [Field F] {a : F} (ha : a ≠ 0) : a⁻¹ * a = 1 := by
  rw [mul_comm, mul_inv_cancel₀ ha]

private lemma my_mul_left_cancel {F : Type 0} [Field F] {a b c : F}
    (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  have h1 := congrArg (fun t => a⁻¹ * t) h
  rwa [← mul_assoc, ← mul_assoc, my_inv_mul_cancel ha, one_mul, one_mul] at h1

private lemma my_mul_eq_zero_left {F : Type 0} [Field F] {a b : F}
    (hb : b ≠ 0) (h : a * b = 0) : a = 0 := by
  have h1 := congrArg (fun t => t * b⁻¹) h
  rwa [mul_assoc, mul_inv_cancel₀ hb, mul_one, zero_mul] at h1

private lemma my_inv_ne_zero {F : Type 0} [Field F] {a : F} (ha : a ≠ 0) : a⁻¹ ≠ 0 := by
  intro h0
  exact my_zero_ne_one (by rw [← mul_inv_cancel₀ ha, h0, mul_zero])

/-! ### Matrix algebra & Borel subgroup properties -/

private lemma matMul_assoc {F : Type 0} [Field F] {n : ℕ}
    (A B C : Fin n → Fin n → F) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  unfold matMul
  simp only [my_sum_mul, my_mul_sum, mul_assoc]
  rw [Finset.sum_comm]

private lemma matMul_id_left {F : Type 0} [Field F] {n : ℕ}
    (A : Fin n → Fin n → F) :
    matMul matId A = A := by
  funext i j
  unfold matMul matId
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hki; rw [if_neg (fun h => hki h.symm), zero_mul]
  · intro h; exact absurd (Finset.mem_univ i) h

private lemma matMul_id_right {F : Type 0} [Field F] {n : ℕ}
    (A : Fin n → Fin n → F) :
    matMul A matId = A := by
  funext i j
  unfold matMul matId
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj; rw [if_neg hkj, mul_zero]
  · intro h; exact absurd (Finset.mem_univ j) h

private lemma matInv_unique {F : Type 0} [Field F] {n : ℕ}
    {A B C : Fin n → Fin n → F}
    (hAB : matMul A B = matId) (hCA : matMul C A = matId) : C = B := by
  calc C = matMul C matId := (matMul_id_right C).symm
    _ = matMul C (matMul A B) := by rw [hAB]
    _ = matMul (matMul C A) B := (matMul_assoc C A B).symm
    _ = matMul matId B := by rw [hCA]
    _ = B := matMul_id_left B

private lemma isGL_id {F : Type 0} [Field F] {n : ℕ} :
    IsGL (matId (F := F) (n := n)) :=
  ⟨matId, matMul_id_left _, matMul_id_left _⟩

private lemma isGL_mul {F : Type 0} [Field F] {n : ℕ}
    {A B : Fin n → Fin n → F} (hA : IsGL A) (hB : IsGL B) :
    IsGL (matMul A B) := by
  rcases hA with ⟨AInv, hA1, hA2⟩
  rcases hB with ⟨BInv, hB1, hB2⟩
  refine ⟨matMul BInv AInv, ?_, ?_⟩
  · rw [matMul_assoc, ← matMul_assoc B, hB1, matMul_id_left, hA1]
  · rw [matMul_assoc, ← matMul_assoc AInv, hA2, matMul_id_left, hB2]

private lemma isBorel_id {F : Type 0} [Field F] {n : ℕ} :
    IsBorel (matId (F := F) (n := n)) := by
  refine ⟨isGL_id, fun i j hji => ?_⟩
  unfold matId
  rw [if_neg (ne_of_gt hji)]

private lemma isBorel_mul {F : Type 0} [Field F] {n : ℕ}
    {A B : Fin n → Fin n → F} (hA : IsBorel A) (hB : IsBorel B) :
    IsBorel (matMul A B) := by
  refine ⟨isGL_mul hA.1 hB.1, fun i j hji => ?_⟩
  unfold matMul
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : k < i
  · rw [hA.2 i k hk, zero_mul]
  · have hjk : j < k := lt_of_lt_of_le hji (not_lt.mp hk)
    rw [hB.2 k j hjk, mul_zero]

private lemma isBorel_inv_upper {F : Type 0} [Field F] {n : ℕ}
    {b bInv : Fin n → Fin n → F}
    (hb : ∀ i j : Fin n, j < i → b i j = 0)
    (hbi : matMul bInv b = matId) :
    (∀ j : Fin n, b j j ≠ 0) ∧ (∀ i j : Fin n, j < i → bInv i j = 0) := by
  have hmain : ∀ m : ℕ, ∀ j : Fin n, j.val < m →
      b j j ≠ 0 ∧ ∀ i : Fin n, j < i → bInv i j = 0 := by
    intro m
    induction m with
    | zero => intro j hj; omega
    | succ m ih =>
      intro j hj
      have hprev : ∀ k : Fin n, k < j → ∀ i : Fin n, k < i → bInv i k = 0 := by
        intro k hk
        exact (ih k (by omega)).2
      have hdiag : bInv j j * b j j = 1 := by
        have h1 : matMul bInv b j j = matId j j := congrFun (congrFun hbi j) j
        unfold matMul matId at h1
        rw [if_pos rfl] at h1
        rw [← h1]
        symm
        refine Finset.sum_eq_single j ?_ (fun h => absurd (Finset.mem_univ j) h)
        intro k _ hkj
        by_cases hlt : k < j
        · rw [hprev k hlt j hlt, zero_mul]
        · have hgt : j < k := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hkj)
          rw [hb k j hgt, mul_zero]
      have hbjj : b j j ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hdiag
        exact my_zero_ne_one hdiag
      refine ⟨hbjj, fun i hji => ?_⟩
      have h0 : matMul bInv b i j = matId i j := congrFun (congrFun hbi i) j
      unfold matMul matId at h0
      rw [if_neg (ne_of_gt hji)] at h0
      have hsum : ∑ k : Fin n, bInv i k * b k j = bInv i j * b j j := by
        refine Finset.sum_eq_single j ?_ (fun h => absurd (Finset.mem_univ j) h)
        intro k _ hkj
        by_cases hlt : k < j
        · rw [hprev k hlt i (lt_trans hlt hji), zero_mul]
        · have hgt : j < k := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hkj)
          rw [hb k j hgt, mul_zero]
      rw [hsum] at h0
      exact my_mul_eq_zero_left hbjj h0
  exact ⟨fun j => (hmain n j j.isLt).1, fun i j hji => (hmain n j j.isLt).2 i hji⟩

private lemma isBorel_inv {F : Type 0} [Field F] {n : ℕ}
    {b bInv : Fin n → Fin n → F}
    (hb : IsBorel b) (h1 : matMul b bInv = matId) (h2 : matMul bInv b = matId) :
    IsBorel bInv :=
  ⟨⟨b, h2, h1⟩, (isBorel_inv_upper hb.2 h2).2⟩

private lemma borelCard_pos (F : Type 0) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) :
    0 < borelCard F n := by
  unfold borelCard
  exact Finset.card_pos.mpr ⟨matId, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isBorel_id⟩⟩

/-! ### Part (1): Ad(B)-invariance and GL_n(F)-conjugacy invariance -/

private lemma hess_left_mul_upper {F : Type 0} [Field F] {n : ℕ}
    {h : Fin n → Fin n} {b A : Fin n → Fin n → F}
    (hb : ∀ i j : Fin n, j < i → b i j = 0)
    (hA : InHessenberg h A) :
    InHessenberg h (matMul b A) := by
  intro i j hij
  unfold matMul
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hki : k < i
  · rw [hb i k hki, zero_mul]
  · rw [hA k j (lt_of_lt_of_le hij (not_lt.mp hki)), mul_zero]

private lemma hess_right_mul_upper {F : Type 0} [Field F] {n : ℕ}
    {h : Fin n → Fin n} (hh : IsHessFn h) {A b : Fin n → Fin n → F}
    (hA : InHessenberg h A) (hb : ∀ i j : Fin n, j < i → b i j = 0) :
    InHessenberg h (matMul A b) := by
  intro i j hij
  unfold matMul
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hjk : j < k
  · rw [hb k j hjk, mul_zero]
  · have hkj : k ≤ j := not_lt.mp hjk
    rw [hA i k (lt_of_le_of_lt (hh.2 k j hkj) hij), zero_mul]

private lemma hess_ad_borel {F : Type 0} [Field F] {n : ℕ}
    {h : Fin n → Fin n} (hh : IsHessFn h)
    {b bInv A : Fin n → Fin n → F}
    (hb : IsBorel b) (h1 : matMul b bInv = matId) (h2 : matMul bInv b = matId)
    (hA : InHessenberg h A) :
    InHessenberg h (matMul (matMul b A) bInv) :=
  hess_right_mul_upper hh (hess_left_mul_upper hb.2 hA) (isBorel_inv hb h1 h2).2

private lemma hessLiftCount_conj {F : Type 0} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (h : Fin n → Fin n) (X p pInv : Fin n → Fin n → F)
    (hp1 : matMul p pInv = matId) (hp2 : matMul pInv p = matId) :
    hessLiftCount h (matMul (matMul p X) pInv) = hessLiftCount h X := by
  unfold hessLiftCount
  refine Finset.card_bij (fun g _ => matMul g p) ?_ ?_ ?_
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    rcases hg with ⟨gInv, hgg1, hgg2, hH⟩
    refine ⟨matMul pInv gInv, ?_, ?_, ?_⟩
    · rw [matMul_assoc, ← matMul_assoc p, hp1, matMul_id_left, hgg1]
    · rw [matMul_assoc, ← matMul_assoc gInv, hgg2, matMul_id_left, hp2]
    · have hconj : matMul (matMul (matMul g p) X) (matMul pInv gInv) =
          matMul (matMul g (matMul (matMul p X) pInv)) gInv := by
        simp only [matMul_assoc]
      rw [hconj]; exact hH
  · intro g₁ _ g₂ _ heq
    calc g₁ = matMul g₁ matId := (matMul_id_right g₁).symm
      _ = matMul g₁ (matMul p pInv) := by rw [hp1]
      _ = matMul (matMul g₁ p) pInv := (matMul_assoc g₁ p pInv).symm
      _ = matMul (matMul g₂ p) pInv := by rw [heq]
      _ = matMul g₂ (matMul p pInv) := matMul_assoc g₂ p pInv
      _ = matMul g₂ matId := by rw [hp1]
      _ = g₂ := matMul_id_right g₂
  · intro g' hg'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg'
    rcases hg' with ⟨g'Inv, h1, h2, hH⟩
    refine ⟨matMul g' pInv, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨matMul p g'Inv, ?_, ?_, ?_⟩
      · rw [matMul_assoc, ← matMul_assoc pInv, hp2, matMul_id_left, h1]
      · rw [matMul_assoc, ← matMul_assoc g'Inv, h2, matMul_id_left, hp1]
      · have hconj : matMul (matMul (matMul g' pInv) (matMul (matMul p X) pInv)) (matMul p g'Inv) =
            matMul (matMul g' X) g'Inv := by
          calc matMul (matMul (matMul g' pInv) (matMul (matMul p X) pInv)) (matMul p g'Inv)
              = matMul g' (matMul (matMul pInv p) (matMul X (matMul (matMul pInv p) g'Inv))) := by
                  simp only [matMul_assoc]
            _ = matMul g' (matMul X g'Inv) := by
                  rw [hp2, matMul_id_left, matMul_id_left]
            _ = matMul (matMul g' X) g'Inv := (matMul_assoc g' X g'Inv).symm
        rw [hconj]; exact hH
    · rw [matMul_assoc, hp2, matMul_id_right]

/-! ### Bruhat decomposition of `GL_n(F)` via upward reduced row-echelon representatives -/

private abbrev IsBruhatRep {F : Type 0} [Field F] {n : ℕ}
    (w : Equiv.Perm (Fin n)) (R : Fin n → Fin n → F) : Prop :=
  (∀ i : Fin n, R i (w i) = 1) ∧
  (∀ i j : Fin n, j < w i → R i j = 0) ∧
  (∀ i i' : Fin n, i' < i → R i' (w i) = 0)

/-- Constructive left-inverse of an upper-unitriangular matrix by recursion on `b - a`. -/
private def unitriInvAux {F : Type 0} [Field F] {n : ℕ}
    (u : Fin n → Fin n → F) : ℕ → Fin n → Fin n → F
  | 0, a, b => if a = b then 1 else 0
  | d + 1, a, b =>
      if b < a then 0
      else if a = b then 1
      else if b.val - a.val ≤ d then unitriInvAux u d a b
      else -(∑ k : Fin n, if a ≤ k ∧ k < b then unitriInvAux u d a k * u k b else 0)

private lemma unitriInvAux_eq_of_le {F : Type 0} [Field F] {n : ℕ}
    (u : Fin n → Fin n → F) :
    ∀ d₁ d₂ : ℕ, d₁ ≤ d₂ → ∀ a b : Fin n, b.val - a.val ≤ d₁ →
      unitriInvAux u d₂ a b = unitriInvAux u d₁ a b := by
  intro d₁ d₂ hle
  induction hle with
  | refl => intro _ _ _; rfl
  | @step m h1m ih =>
    intro a b hab
    dsimp only [unitriInvAux]
    by_cases hlt : b < a
    · rw [if_pos hlt]
      cases d₁ with
      | zero =>
        dsimp only [unitriInvAux]
        rw [if_neg (ne_of_gt hlt)]
      | succ d' =>
        dsimp only [unitriInvAux]
        rw [if_pos hlt]
    · rw [if_neg hlt]
      by_cases heq : a = b
      · rw [if_pos heq]
        cases d₁ with
        | zero => dsimp only [unitriInvAux]; rw [if_pos heq]
        | succ d' => dsimp only [unitriInvAux]; rw [if_neg hlt, if_pos heq]
      · rw [if_neg heq, if_pos (le_trans hab h1m)]
        exact ih a b hab

private def unitriInv {F : Type 0} [Field F] {n : ℕ}
    (u : Fin n → Fin n → F) : Fin n → Fin n → F :=
  unitriInvAux u n

private lemma unitriInv_lt {F : Type 0} [Field F] {n : ℕ}
    (u : Fin n → Fin n → F) (a b : Fin n) (hba : b < a) :
    unitriInv u a b = 0 := by
  unfold unitriInv
  cases n with
  | zero => exact a.elim0
  | succ m =>
    dsimp only [unitriInvAux]
    rw [if_pos hba]

private lemma unitriInv_diag {F : Type 0} [Field F] {n : ℕ}
    (u : Fin n → Fin n → F) (a : Fin n) :
    unitriInv u a a = 1 := by
  unfold unitriInv
  cases n with
  | zero => exact a.elim0
  | succ m =>
    dsimp only [unitriInvAux]
    rw [if_neg (lt_irrefl a), if_pos rfl]

private lemma unitriInv_mul_left {F : Type 0} [Field F] {n : ℕ}
    (u : Fin n → Fin n → F)
    (hdiag : ∀ a : Fin n, u a a = 1)
    (hupper : ∀ a b : Fin n, b < a → u a b = 0) :
    matMul (unitriInv u) u = matId := by
  funext a b
  unfold matMul matId
  by_cases hba : b < a
  · rw [if_neg (ne_of_gt hba)]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hka : k < a
    · rw [unitriInv_lt u a k hka, zero_mul]
    · rw [hupper k b (lt_of_lt_of_le hba (not_lt.mp hka)), mul_zero]
  · by_cases hab : a = b
    · subst hab
      rw [if_pos rfl]
      rw [Finset.sum_eq_single a]
      · rw [unitriInv_diag, hdiag, mul_one]
      · intro k _ hka
        by_cases hlt : k < a
        · rw [unitriInv_lt u a k hlt, zero_mul]
        · rw [hupper k a (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hka)), mul_zero]
      · intro h; exact absurd (Finset.mem_univ a) h
    · have hlt : a < b := lt_of_le_of_ne (not_lt.mp hba) hab
      rw [if_neg hab]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b)]
      rw [hdiag b, mul_one]
      have hd : 1 ≤ b.val - a.val := by omega
      have hdn : b.val - a.val ≤ n := by omega
      have huv : unitriInv u a b =
          -(∑ k : Fin n, if a ≤ k ∧ k < b then unitriInv u a k * u k b else 0) := by
        unfold unitriInv
        rw [unitriInvAux_eq_of_le u (b.val - a.val) n hdn a b (le_refl _)]
        obtain ⟨d, hd_eq⟩ : ∃ d, b.val - a.val = d + 1 := ⟨b.val - a.val - 1, by omega⟩
        rw [hd_eq]
        dsimp only [unitriInvAux]
        rw [if_neg hba, if_neg hab, if_neg (by omega : ¬ (b.val - a.val ≤ d))]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : a ≤ k ∧ k < b
        · rw [if_pos hk, if_pos hk]
          have hkd : k.val - a.val ≤ d := by
            have h1 : a.val ≤ k.val := hk.1
            have h2 : k.val < b.val := hk.2
            omega
          rw [unitriInvAux_eq_of_le u d n (by omega) a k hkd]
        · rw [if_neg hk, if_neg hk]
      have hrest : ∑ k ∈ Finset.univ.erase b, unitriInv u a k * u k b =
          ∑ k : Fin n, if a ≤ k ∧ k < b then unitriInv u a k * u k b else 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b)]
        have hb0 : (if a ≤ b ∧ b < b then unitriInv u a b * u b b else 0) = 0 := by
          rw [if_neg (fun h => lt_irrefl b h.2)]
        rw [hb0, zero_add]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkb : k ≠ b := (Finset.mem_erase.mp hk).1
        by_cases hcond : a ≤ k ∧ k < b
        · rw [if_pos hcond]
        · rw [if_neg hcond]
          by_cases hka : k < a
          · rw [unitriInv_lt u a k hka, zero_mul]
          · have hbk : b < k := by
              have h1 : a ≤ k := not_lt.mp hka
              have h2 : ¬ k < b := fun h => hcond ⟨h1, h⟩
              exact lt_of_le_of_ne (not_lt.mp h2) (Ne.symm hkb)
            rw [hupper k b hbk, mul_zero]
      rw [huv, hrest, neg_add_cancel]

private lemma unitri_isGL {F : Type 0} [Field F] {n : ℕ}
    (u : Fin n → Fin n → F)
    (hdiag : ∀ a : Fin n, u a a = 1)
    (hupper : ∀ a b : Fin n, b < a → u a b = 0) :
    matMul u (unitriInv u) = matId ∧ matMul (unitriInv u) u = matId := by
  have h1 : matMul (unitriInv u) u = matId := unitriInv_mul_left u hdiag hupper
  have h2 : matMul (unitriInv (unitriInv u)) (unitriInv u) = matId :=
    unitriInv_mul_left (unitriInv u) (unitriInv_diag u) (unitriInv_lt u)
  have heq : unitriInv (unitriInv u) = u := matInv_unique h1 h2
  rw [heq] at h2
  exact ⟨h2, h1⟩

private def permMat {F : Type 0} [Field F] {n : ℕ}
    (w : Equiv.Perm (Fin n)) : Fin n → Fin n → F :=
  fun i j => if w i = j then 1 else 0

private lemma permMat_mul_left {F : Type 0} [Field F] {n : ℕ}
    (w : Equiv.Perm (Fin n)) (A : Fin n → Fin n → F) :
    matMul (permMat w) A = fun i j => A (w i) j := by
  funext i j
  unfold matMul permMat
  rw [Finset.sum_eq_single (w i)]
  · simp
  · intro k _ hkw; rw [if_neg (Ne.symm hkw), zero_mul]
  · intro h; exact absurd (Finset.mem_univ (w i)) h

private lemma permMat_mul_right {F : Type 0} [Field F] {n : ℕ}
    (w : Equiv.Perm (Fin n)) (A : Fin n → Fin n → F) :
    matMul A (permMat w.symm) = fun i j => A i (w j) := by
  funext i j
  unfold matMul permMat
  rw [Finset.sum_eq_single (w j)]
  · simp
  · intro k _ hkw
    have : w.symm k ≠ j := fun h => hkw (by rw [← h, Equiv.apply_symm_apply])
    rw [if_neg this, mul_zero]
  · intro h; exact absurd (Finset.mem_univ (w j)) h

private lemma permMat_inv {F : Type 0} [Field F] {n : ℕ}
    (w : Equiv.Perm (Fin n)) :
    matMul (permMat (F := F) w) (permMat (F := F) w.symm) = matId ∧
    matMul (permMat (F := F) w.symm) (permMat (F := F) w) = matId := by
  constructor
  · funext i j; rw [permMat_mul_left]; unfold permMat matId
    by_cases h : i = j <;> simp [h]
  · funext i j; rw [permMat_mul_left]; unfold permMat matId
    by_cases h : i = j <;> simp [h]

private lemma bruhatRep_isGL {F : Type 0} [Field F] {n : ℕ}
    {w : Equiv.Perm (Fin n)} {R : Fin n → Fin n → F} (hR : IsBruhatRep w R) :
    IsGL R := by
  let u : Fin n → Fin n → F := fun a b => R (w.symm a) b
  have hu_diag : ∀ a : Fin n, u a a = 1 := by
    intro a; dsimp only [u]; simpa using hR.1 (w.symm a)
  have hu_upper : ∀ a b : Fin n, b < a → u a b = 0 := by
    intro a b hba; dsimp only [u]
    apply hR.2.1 (w.symm a) b
    simpa using hba
  have hR_eq : R = matMul (permMat w) u := by
    rw [permMat_mul_left]; funext i j; dsimp only [u]; simp
  rw [hR_eq]
  exact isGL_mul ⟨permMat w.symm, (permMat_inv w).1, (permMat_inv w).2⟩
    ⟨unitriInv u, (unitri_isGL u hu_diag hu_upper).1, (unitri_isGL u hu_diag hu_upper).2⟩

private lemma bruhat_unique_core {F : Type 0} [Field F] {n : ℕ}
    {b : Fin n → Fin n → F} {w₁ w₂ : Equiv.Perm (Fin n)} {R₁ R₂ : Fin n → Fin n → F}
    (hb : IsBorel b) (hR₁ : IsBruhatRep w₁ R₁) (hR₂ : IsBruhatRep w₂ R₂)
    (heq : matMul b R₁ = R₂) :
    b = matId ∧ w₁ = w₂ ∧ R₁ = R₂ := by
  rcases hb.1 with ⟨bInv, _, hb2⟩
  have hb_diag : ∀ i : Fin n, b i i ≠ 0 := (isBorel_inv_upper hb.2 hb2).1
  have hdown : ∀ m : ℕ, ∀ i : Fin n, n - m ≤ i.val →
      w₁ i = w₂ i ∧ ∀ k : Fin n, b i k = matId i k := by
    intro m
    induction m with
    | zero => intro i hi; omega
    | succ m ih =>
      intro i hi
      have hbelow : ∀ k : Fin n, i < k → w₁ k = w₂ k := fun k hk =>
        (ih k (by omega)).1
      have hupper_zero : ∀ s : ℕ, ∀ k : Fin n, n - s ≤ k.val → i < k → b i k = 0 := by
        intro s
        induction s with
        | zero => intro k hk _; omega
        | succ s ihs =>
          intro k hk hik
          have hcol := congrFun (congrFun heq i) (w₁ k)
          have hR2z : R₂ i (w₁ k) = 0 := by
            rw [hbelow k hik]; exact hR₂.2.2 k i hik
          rw [hR2z] at hcol
          unfold matMul at hcol
          have hsum : ∑ r : Fin n, b i r * R₁ r (w₁ k) = b i k := by
            rw [Finset.sum_eq_single k]
            · rw [hR₁.1 k, mul_one]
            · intro r _ hrk
              by_cases hri : r < i
              · rw [hb.2 i r hri, zero_mul]
              · by_cases hrk_lt : r < k
                · rw [hR₁.2.2 k r hrk_lt, mul_zero]
                · have hkr : k < r := lt_of_le_of_ne (not_lt.mp hrk_lt) (Ne.symm hrk)
                  rw [ihs r (by omega) (lt_trans hik hkr), zero_mul]
            · intro h; exact absurd (Finset.mem_univ k) h
          rw [hsum] at hcol
          exact hcol
      have hrow : ∀ c : Fin n, b i i * R₁ i c = R₂ i c := by
        intro c
        have hcol := congrFun (congrFun heq i) c
        unfold matMul at hcol
        rw [← hcol]
        symm
        refine Finset.sum_eq_single i ?_ (fun h => absurd (Finset.mem_univ i) h)
        intro r _ hri
        by_cases hlt : r < i
        · rw [hb.2 i r hlt, zero_mul]
        · have hgt : i < r := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hri)
          rw [hupper_zero n r (by omega) hgt, zero_mul]
      have hw : w₁ i = w₂ i := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1 := hrow (w₁ i)
          rw [hR₁.1 i, mul_one, hR₂.2.1 i (w₁ i) hlt] at h1
          exact hb_diag i h1
        · have h1 := hrow (w₂ i)
          rw [hR₁.2.1 i (w₂ i) hgt, mul_zero, hR₂.1 i] at h1
          exact my_zero_ne_one h1
      have hbii : b i i = 1 := by
        have h1 := hrow (w₁ i)
        rw [hR₁.1 i, mul_one, hw, hR₂.1 i] at h1
        exact h1
      refine ⟨hw, fun k => ?_⟩
      unfold matId
      by_cases hik : i = k
      · subst hik; rw [if_pos rfl, hbii]
      · rw [if_neg hik]
        by_cases hlt : k < i
        · exact hb.2 i k hlt
        · exact hupper_zero n k (by omega) (lt_of_le_of_ne (not_lt.mp hlt) hik)
  have hb_id : b = matId := by
    funext i k; exact (hdown n i (by omega)).2 k
  have hw_eq : w₁ = w₂ := Equiv.ext fun i => (hdown n i (by omega)).1
  have hR_eq : R₁ = R₂ := by
    rw [hb_id, matMul_id_left] at heq; exact heq
  exact ⟨hb_id, hw_eq, hR_eq⟩

private lemma bruhat_unique {F : Type 0} [Field F] {n : ℕ}
    {b₁ b₂ : Fin n → Fin n → F} {w₁ w₂ : Equiv.Perm (Fin n)} {R₁ R₂ : Fin n → Fin n → F}
    (hb₁ : IsBorel b₁) (hb₂ : IsBorel b₂) (hR₁ : IsBruhatRep w₁ R₁) (hR₂ : IsBruhatRep w₂ R₂)
    (heq : matMul b₁ R₁ = matMul b₂ R₂) :
    b₁ = b₂ ∧ w₁ = w₂ ∧ R₁ = R₂ := by
  rcases hb₂.1 with ⟨b₂Inv, hb21, hb22⟩
  have hb₂Inv : IsBorel b₂Inv := isBorel_inv hb₂ hb21 hb22
  have hb' : IsBorel (matMul b₂Inv b₁) := isBorel_mul hb₂Inv hb₁
  have heq' : matMul (matMul b₂Inv b₁) R₁ = R₂ := by
    rw [matMul_assoc, heq, ← matMul_assoc, hb22, matMul_id_left]
  obtain ⟨hbid, hw, hR⟩ := bruhat_unique_core hb' hR₁ hR₂ heq'
  have hb12 : b₁ = b₂ := by
    calc b₁ = matMul matId b₁ := (matMul_id_left b₁).symm
      _ = matMul (matMul b₂ b₂Inv) b₁ := by rw [hb21]
      _ = matMul b₂ (matMul b₂Inv b₁) := matMul_assoc b₂ b₂Inv b₁
      _ = matMul b₂ matId := by rw [hbid]
      _ = b₂ := matMul_id_right b₂
  exact ⟨hb12, hw, hR⟩

/-- Elementary diagonal scaling matrix in `B(F)`. -/
private def diagScaleMat {F : Type 0} [Field F] {n : ℕ} (r : Fin n) (c : F) :
    Fin n → Fin n → F :=
  fun i j => if i = j then (if i = r then c else 1) else 0

private lemma diagScaleMat_isBorel {F : Type 0} [Field F] {n : ℕ}
    (r : Fin n) {c : F} (hc : c ≠ 0) :
    IsBorel (diagScaleMat r c) := by
  refine ⟨⟨diagScaleMat r c⁻¹, ?_, ?_⟩, fun i j hji => ?_⟩
  · funext i j
    unfold matMul diagScaleMat matId
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j
      · subst hij
        by_cases hir : i = r
        · simp [hir, mul_inv_cancel₀ hc]
        · simp [hir]
      · simp [hij]
    · intro k _ hki; rw [if_neg (Ne.symm hki), zero_mul]
    · intro h; exact absurd (Finset.mem_univ i) h
  · funext i j
    unfold matMul diagScaleMat matId
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j
      · subst hij
        by_cases hir : i = r
        · simp [hir, my_inv_mul_cancel hc]
        · simp [hir]
      · simp [hij]
    · intro k _ hki; rw [if_neg (Ne.symm hki), zero_mul]
    · intro h; exact absurd (Finset.mem_univ i) h
  · unfold diagScaleMat; rw [if_neg (ne_of_gt hji)]

/-- Upper-unitriangular row-clearing matrix subtracting `coeff i` times row `r` from rows `i < r`. -/
private def clearAboveMat {F : Type 0} [Field F] {n : ℕ}
    (r : Fin n) (coeff : Fin n → F) : Fin n → Fin n → F :=
  fun i j => if i = j then 1 else if i < r ∧ j = r then -coeff i else 0

private lemma clearAboveMat_isBorel {F : Type 0} [Field F] {n : ℕ}
    (r : Fin n) (coeff : Fin n → F) :
    IsBorel (clearAboveMat r coeff) := by
  have hdiag : ∀ a : Fin n, clearAboveMat r coeff a a = 1 := fun a => by
    unfold clearAboveMat; rw [if_pos rfl]
  have hupper : ∀ a b : Fin n, b < a → clearAboveMat r coeff a b = 0 := by
    intro a b hba; unfold clearAboveMat
    rw [if_neg (ne_of_gt hba)]
    rw [if_neg (fun h => not_lt_of_ge (le_of_lt h.1) (by rw [← h.2]; exact hba))]
  exact ⟨⟨unitriInv (clearAboveMat r coeff), (unitri_isGL _ hdiag hupper).1,
    (unitri_isGL _ hdiag hupper).2⟩, hupper⟩

private lemma exists_min_nonzero_col {F : Type 0} [Field F] [DecidableEq F] {n : ℕ}
    {M : Fin n → Fin n → F} (hM : IsGL M) (r : Fin n) :
    ∃ c₀ : Fin n, M r c₀ ≠ 0 ∧ ∀ j : Fin n, j < c₀ → M r j = 0 := by
  have hne : ∃ c : Fin n, M r c ≠ 0 := by
    by_contra hall
    rcases hM with ⟨MInv, h1, _⟩
    have hrr := congrFun (congrFun h1 r) r
    unfold matMul matId at hrr
    rw [if_pos rfl] at hrr
    have hz : ∑ k : Fin n, M r k * MInv k r = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      have : M r k = 0 := by
        by_contra h0; exact hall ⟨k, h0⟩
      rw [this, zero_mul]
    rw [hz] at hrr
    exact my_zero_ne_one hrr
  have hfind : ∀ m : ℕ, (∃ c : Fin n, c.val < m ∧ M r c ≠ 0) →
      ∃ c₀ : Fin n, M r c₀ ≠ 0 ∧ ∀ j : Fin n, j < c₀ → M r j = 0 := by
    intro m
    induction m with
    | zero => rintro ⟨c, hc, _⟩; omega
    | succ m ih =>
      intro hex
      by_cases hlt : ∃ c : Fin n, c.val < m ∧ M r c ≠ 0
      · exact ih hlt
      · rcases hex with ⟨c₀, hc₀_lt, hc₀_ne⟩
        refine ⟨c₀, hc₀_ne, fun j hj => ?_⟩
        by_contra hj_ne
        exact hlt ⟨j, by omega, hj_ne⟩
  rcases hne with ⟨c, hc⟩
  exact hfind n ⟨c, c.isLt, hc⟩

private lemma bruhat_exists {F : Type 0} [Field F] [DecidableEq F] {n : ℕ}
    {g : Fin n → Fin n → F} (hg : IsGL g) :
    ∃ (b : Fin n → Fin n → F) (w : Equiv.Perm (Fin n)) (R : Fin n → Fin n → F),
      IsBorel b ∧ IsBruhatRep w R ∧ g = matMul b R := by
  have hstep : ∀ s : ℕ, s ≤ n →
      ∃ (b : Fin n → Fin n → F) (piv : Fin n → Fin n),
        IsBorel b ∧
        (∀ i : Fin n, n - s ≤ i.val → matMul b g i (piv i) = 1) ∧
        (∀ i : Fin n, n - s ≤ i.val → ∀ j : Fin n, j < piv i → matMul b g i j = 0) ∧
        (∀ i : Fin n, n - s ≤ i.val → ∀ i' : Fin n, i' < i → matMul b g i' (piv i) = 0) := by
    intro s
    induction s with
    | zero =>
      intro _
      refine ⟨matId, id, isBorel_id, ?_, ?_, ?_⟩ <;> (intro i hi; omega)
    | succ s ih =>
      intro hs
      obtain ⟨b, piv, hb, h1, h2, h3⟩ := ih (by omega)
      set M := matMul b g
      have hM : IsGL M := isGL_mul hb.1 hg
      let r : Fin n := ⟨n - (s + 1), by omega⟩
      have hr_val : r.val = n - (s + 1) := rfl
      obtain ⟨c₀, hc₀_ne, hc₀_min⟩ := exists_min_nonzero_col hM r
      let D := diagScaleMat r (M r c₀)⁻¹
      have hD : IsBorel D := diagScaleMat_isBorel r (my_inv_ne_zero hc₀_ne)
      set M₁ := matMul D M
      have hM₁_row : ∀ i j : Fin n, M₁ i j = if i = r then (M r c₀)⁻¹ * M r j else M i j := by
        intro i j
        dsimp only [M₁, D]; unfold matMul diagScaleMat
        rw [Finset.sum_eq_single i]
        · by_cases hir : i = r
          · subst hir; simp
          · simp [hir]
        · intro k _ hki; rw [if_neg (Ne.symm hki), zero_mul]
        · intro h; exact absurd (Finset.mem_univ i) h
      let E := clearAboveMat r (fun i => M₁ i c₀)
      have hE : IsBorel E := clearAboveMat_isBorel r (fun i => M₁ i c₀)
      set M₂ := matMul E M₁
      have hM₂_row : ∀ i j : Fin n,
          M₂ i j = if i < r then M₁ i j - M₁ i c₀ * M₁ r j else M₁ i j := by
        intro i j
        dsimp only [M₂, E]; unfold matMul clearAboveMat
        by_cases hir : i < r
        · rw [if_pos hir]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          have hr_mem : r ∈ Finset.univ.erase i :=
            Finset.mem_erase.mpr ⟨ne_of_gt hir, Finset.mem_univ r⟩
          rw [← Finset.add_sum_erase _ _ hr_mem]
          have hrest : ∑ k ∈ (Finset.univ.erase i).erase r,
              (if i = k then (1 : F) else if i < r ∧ k = r then -M₁ i c₀ else 0) * M₁ k j = 0 := by
            refine Finset.sum_eq_zero fun k hk => ?_
            have hkr : k ≠ r := (Finset.mem_erase.mp hk).1
            have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            rw [if_neg (Ne.symm hki), if_neg (fun h => hkr h.2), zero_mul]
          rw [hrest, add_zero, if_pos rfl, one_mul, if_neg (ne_of_lt hir),
              if_pos ⟨hir, rfl⟩, neg_mul, sub_eq_add_neg]
        · rw [if_neg hir]
          rw [Finset.sum_eq_single i]
          · rw [if_pos rfl, one_mul]
          · intro k _ hki
            rw [if_neg (Ne.symm hki), if_neg (fun h => hir h.1), zero_mul]
          · intro h; exact absurd (Finset.mem_univ i) h
      let b' := matMul (matMul E D) b
      have hb' : IsBorel b' := isBorel_mul (isBorel_mul hE hD) hb
      have hM₂_eq : matMul b' g = M₂ := by
        dsimp only [b', M₂, M₁, M]; simp only [matMul_assoc]
      let piv' : Fin n → Fin n := fun i => if i = r then c₀ else piv i
      refine ⟨b', piv', hb', ?_, ?_, ?_⟩
      · intro i hi
        rw [hM₂_eq, hM₂_row]
        by_cases hir : i = r
        · subst hir
          dsimp only [piv']
          rw [if_pos rfl, if_neg (lt_irrefl r), hM₁_row, if_pos rfl, my_inv_mul_cancel hc₀_ne]
        · dsimp only [piv']
          have hgt : r < i := by
            have : i.val ≠ r.val := fun h => hir (Fin.ext h)
            change r.val < i.val; omega
          rw [if_neg hir, if_neg (not_lt_of_ge (le_of_lt hgt)), hM₁_row, if_neg hir]
          exact h1 i (by change r.val < i.val at hgt; omega)
      · intro i hi j hj
        rw [hM₂_eq, hM₂_row]
        by_cases hir : i = r
        · subst hir
          dsimp only [piv'] at hj
          rw [if_pos rfl] at hj
          rw [if_neg (lt_irrefl r), hM₁_row, if_pos rfl, hc₀_min j hj, mul_zero]
        · dsimp only [piv'] at hj
          rw [if_neg hir] at hj
          have hgt : r < i := by
            have : i.val ≠ r.val := fun h => hir (Fin.ext h)
            change r.val < i.val; omega
          rw [if_neg (not_lt_of_ge (le_of_lt hgt)), hM₁_row, if_neg hir]
          exact h2 i (by change r.val < i.val at hgt; omega) j hj
      · intro i hi i' hi'
        rw [hM₂_eq, hM₂_row]
        by_cases hir : i = r
        · subst hir
          dsimp only [piv']
          rw [if_pos rfl, if_pos hi', hM₁_row r c₀, if_pos rfl, my_inv_mul_cancel hc₀_ne,
              mul_one, sub_self]
        · dsimp only [piv']
          rw [if_neg hir]
          have hgt : r < i := by
            have : i.val ≠ r.val := fun h => hir (Fin.ext h)
            change r.val < i.val; omega
          have hi_ge : n - s ≤ i.val := by change r.val < i.val at hgt; omega
          have hM₁_r : M₁ r (piv i) = 0 := by
            rw [hM₁_row, if_pos rfl, h3 i hi_ge r hgt, mul_zero]
          have hM₁_i' : M₁ i' (piv i) = 0 := by
            rw [hM₁_row]
            by_cases hi'r : i' = r
            · subst hi'r; rw [if_pos rfl, h3 i hi_ge r hgt, mul_zero]
            · rw [if_neg hi'r]; exact h3 i hi_ge i' hi'
          by_cases hi'lt : i' < r
          · rw [if_pos hi'lt, hM₁_i', hM₁_r, mul_zero, sub_zero]
          · rw [if_neg hi'lt, hM₁_i']
  obtain ⟨b', piv, hb', h1, h2, h3⟩ := hstep n (le_refl n)
  have hpiv_inj : Function.Injective piv := by
    intro i₁ i₂ heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have ha := h1 i₁ (by omega)
      have hb := h3 i₂ (by omega) i₁ hlt
      rw [heq] at ha; rw [ha] at hb; exact my_zero_ne_one hb.symm
    · have ha := h1 i₂ (by omega)
      have hb := h3 i₁ (by omega) i₂ hgt
      rw [← heq] at ha; rw [ha] at hb; exact my_zero_ne_one hb.symm
  let w : Equiv.Perm (Fin n) := Equiv.ofBijective piv (Finite.injective_iff_bijective.mp hpiv_inj)
  have hw_eq : ∀ i, w i = piv i := fun _ => rfl
  rcases hb'.1 with ⟨b, hb1, hb2⟩
  have hb_bor : IsBorel b := isBorel_inv hb' hb1 hb2
  refine ⟨b, w, matMul b' g, hb_bor, ?_, ?_⟩
  · refine ⟨fun i => h1 i (by omega), fun i j hj => h2 i (by omega) j hj,
      fun i i' hi' => h3 i (by omega) i' hi'⟩
  · rw [← matMul_assoc, hb2, matMul_id_left]

/-- Master Bruhat coset-factoring lemma: any `B(F)`-invariant subset of `GL_n(F)` has cardinality
`|B(F)|` times the sum of its intersections with the Schubert cells `C_w`. -/
private lemma bruhat_coset_factor {F : Type 0} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (P : (Fin n → Fin n → F) → Prop) [DecidablePred P]
    (hGL : ∀ g, P g → IsGL g)
    (hInv : ∀ b g, IsBorel b → P g → P (matMul b g)) :
    (Finset.univ.filter P).card =
      borelCard F n * ∑ w : Equiv.Perm (Fin n),
        (Finset.univ.filter (fun R : Fin n → Fin n → F => IsBruhatRep w R ∧ P R)).card := by
  let S_B := Finset.univ.filter (fun b : Fin n → Fin n → F => IsBorel b)
  let S_C : Equiv.Perm (Fin n) → Finset (Fin n → Fin n → F) :=
    fun w => Finset.univ.filter (fun R : Fin n → Fin n → F => IsBruhatRep w R ∧ P R)
  let S_tot := S_B ×ˢ (Finset.univ.sigma S_C)
  have hcard_tot : S_tot.card = borelCard F n * ∑ w : Equiv.Perm (Fin n), (S_C w).card := by
    dsimp only [S_tot, S_B, borelCard]
    rw [Finset.card_product, Finset.card_sigma]
  rw [← hcard_tot]
  symm
  refine Finset.card_bij (fun x _ => matMul x.1 x.2.2) ?_ ?_ ?_
  · rintro ⟨b, ⟨w, R⟩⟩ hx
    simp only [S_tot, S_B, S_C, Finset.mem_product, Finset.mem_sigma, Finset.mem_filter,
      Finset.mem_univ, true_and] at hx ⊢
    exact hInv b R hx.1 hx.2.2
  · rintro ⟨b₁, ⟨w₁, R₁⟩⟩ hx₁ ⟨b₂, ⟨w₂, R₂⟩⟩ hx₂ heq
    simp only [S_tot, S_B, S_C, Finset.mem_product, Finset.mem_sigma, Finset.mem_filter,
      Finset.mem_univ, true_and] at hx₁ hx₂
    obtain ⟨hb, hw, hR⟩ := bruhat_unique hx₁.1 hx₂.1 hx₁.2.1 hx₂.2.1 heq
    subst hb; subst hw; subst hR; rfl
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
    obtain ⟨b, w, R, hb, hR, hgbR⟩ := bruhat_exists (hGL g hg)
    rcases hb.1 with ⟨bInv, hb1, hb2⟩
    have hbInv : IsBorel bInv := isBorel_inv hb hb1 hb2
    have hPR : P R := by
      have hReq : R = matMul bInv g := by rw [hgbR, ← matMul_assoc, hb2, matMul_id_left]
      rw [hReq]; exact hInv bInv g hbInv hg
    refine ⟨(b, ⟨w, R⟩), ?_, hgbR.symm⟩
    simp only [S_tot, S_B, S_C, Finset.mem_product, Finset.mem_sigma, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨hb, hR, hPR⟩

private lemma hess_pred_borel_inv {F : Type 0} [Field F] {n : ℕ}
    {h : Fin n → Fin n} (hh : IsHessFn h) (X : Fin n → Fin n → F)
    {b g : Fin n → Fin n → F} (hb : IsBorel b)
    (hg : ∃ gInv, matMul g gInv = matId ∧ matMul gInv g = matId ∧
      InHessenberg h (matMul (matMul g X) gInv)) :
    ∃ gInv, matMul (matMul b g) gInv = matId ∧ matMul gInv (matMul b g) = matId ∧
      InHessenberg h (matMul (matMul (matMul b g) X) gInv) := by
  rcases hb.1 with ⟨bInv, hb1, hb2⟩
  rcases hg with ⟨gInv, hg1, hg2, hH⟩
  refine ⟨matMul gInv bInv, ?_, ?_, ?_⟩
  · rw [matMul_assoc, ← matMul_assoc g, hg1, matMul_id_left, hb1]
  · rw [matMul_assoc, ← matMul_assoc bInv, hb2, matMul_id_left, hg2]
  · have heq : matMul (matMul (matMul b g) X) (matMul gInv bInv) =
        matMul (matMul b (matMul (matMul g X) gInv)) bInv := by
      simp only [matMul_assoc]
    rw [heq]
    exact hess_ad_borel hh hb hb1 hb2 hH

/-! ### Part (2): General split regular semisimple Tymoczko formula -/

private abbrev FreeCoords {n : ℕ} (h : Fin n → Fin n) (w : Equiv.Perm (Fin n)) :
    Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1 ∧ p.1 ≤ h p.2 ∧ w p.1 < w p.2)

/-- Simultaneous recursion constructing the unique upper-unitriangular matrix `u` and
`A = u diag(lam) u⁻¹` from the free coordinates `c : FreeCoords h w → F`. -/
private def tymoczkoPair {F : Type 0} [Field F] [DecidableEq F] {n : ℕ}
    (h : Fin n → Fin n) (w : Equiv.Perm (Fin n)) (lam : Fin n → F)
    (c : { p : Fin n × Fin n // p ∈ FreeCoords h w } → F) :
    ℕ → Fin n → Fin n → F × F
  | 0, a, b => if a = b then (1, lam a) else (0, 0)
  | d + 1, a, b =>
      if hba : b < a then (0, 0)
      else if hab : a = b then (1, lam a)
      else if b.val - a.val ≤ d then tymoczkoPair h w lam c d a b
      else
        let s : F := ∑ k : Fin n,
          if a < k ∧ k < b then (tymoczkoPair h w lam c d a k).2 * (tymoczkoPair h w lam c d k b).1
          else 0
        let i := w.symm a
        let j := w.symm b
        let uab : F :=
          if hij : j < i then
            if hih : i ≤ h j then
              c ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hih, by
                have hlt : a < b := lt_of_le_of_ne (not_lt.mp hba) hab
                simpa [i, j] using hlt⟩⟩
            else
              (lam b - lam a)⁻¹ * s
          else 0
        (uab, (lam b - lam a) * uab - s)

private lemma tymoczkoPair_eq_of_le {F : Type 0} [Field F] [DecidableEq F] {n : ℕ}
    (h : Fin n → Fin n) (w : Equiv.Perm (Fin n)) (lam : Fin n → F)
    (c : { p : Fin n × Fin n // p ∈ FreeCoords h w } → F) :
    ∀ d₁ d₂ : ℕ, d₁ ≤ d₂ → ∀ a b : Fin n, b.val - a.val ≤ d₁ →
      tymoczkoPair h w lam c d₂ a b = tymoczkoPair h w lam c d₁ a b := by
  intro d₁ d₂ hle
  induction hle with
  | refl => intro _ _ _; rfl
  | @step m h1m ih =>
    intro a b hab
    dsimp only [tymoczkoPair]
    by_cases hlt : b < a
    · rw [dif_pos hlt]
      cases d₁ with
      | zero => dsimp only [tymoczkoPair]; rw [if_neg (ne_of_gt hlt)]
      | succ d' => dsimp only [tymoczkoPair]; rw [dif_pos hlt]
    · rw [dif_neg hlt]
      by_cases heq : a = b
      · rw [dif_pos heq]
        cases d₁ with
        | zero => dsimp only [tymoczkoPair]; rw [if_pos heq]
        | succ d' => dsimp only [tymoczkoPair]; rw [dif_neg hlt, dif_pos heq]
      · rw [dif_neg heq, if_pos (le_trans hab h1m)]
        exact ih a b hab

private lemma split_cell_count {F : Type 0} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (h : Fin n → Fin n) (hh : IsHessFn h) (lam : Fin n → F) (hlam : Function.Injective lam)
    (w : Equiv.Perm (Fin n)) :
    (Finset.univ.filter (fun R : Fin n → Fin n → F =>
      IsBruhatRep w R ∧
      ∃ gInv, matMul R gInv = matId ∧ matMul gInv R = matId ∧
        InHessenberg h (matMul (matMul R (fun i j => if i = j then lam i else 0)) gInv))).card =
    (Fintype.card F) ^ (hessCellDim h w) := by
  let X : Fin n → Fin n → F := fun i j => if i = j then lam i else 0
  let FC := FreeCoords h w
  have hcard_FC : Fintype.card ({ p : Fin n × Fin n // p ∈ FC } → F) =
      (Fintype.card F) ^ (hessCellDim h w) := by
    rw [Fintype.card_fun, Fintype.card_coe]
    rfl
  rw [← hcard_FC, ← Finset.card_univ]
  refine Finset.card_bij
    (fun R _ p => R p.val.1 (w p.val.2)) ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · -- Injectivity: `R` is uniquely determined by its entries on `FreeCoords h w`
    intro R₁ hR₁ R₂ hR₂ hfree
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hR₁ hR₂
    rcases hR₁ with ⟨hbR₁, R₁Inv, h1a, h1b, hH₁⟩
    rcases hR₂ with ⟨hbR₂, R₂Inv, h2a, h2b, hH₂⟩
    let u₁ : Fin n → Fin n → F := fun a b => R₁ (w.symm a) b
    let u₂ : Fin n → Fin n → F := fun a b => R₂ (w.symm a) b
    let A₁ : Fin n → Fin n → F := fun a b => matMul (matMul R₁ X) R₁Inv (w.symm a) (w.symm b)
    let A₂ : Fin n → Fin n → F := fun a b => matMul (matMul R₂ X) R₂Inv (w.symm a) (w.symm b)
    have hAu : ∀ (R RInv : Fin n → Fin n → F) (u A : Fin n → Fin n → F),
        (∀ a b, u a b = R (w.symm a) b) →
        (∀ a b, A a b = matMul (matMul R X) RInv (w.symm a) (w.symm b)) →
        matMul R RInv = matId → matMul RInv R = matId →
        (∀ a : Fin n, u a a = 1) →
        (∀ a b : Fin n, b < a → u a b = 0) →
        (∀ a b : Fin n, b < a → A a b = 0) ∧
        (∀ a : Fin n, A a a = lam a) ∧
        (∀ a b : Fin n, a < b →
          A a b = (lam b - lam a) * u a b -
            ∑ k : Fin n, if a < k ∧ k < b then A a k * u k b else 0) := by
      intro R RInv u A hu hA hRR1 hRR2 hu_diag hu_up
      have hR_eq : R = matMul (permMat w) u := by
        rw [permMat_mul_left]; funext i j; rw [hu]; simp
      have huInv_eq : matMul (matMul u X) (unitriInv u) = A := by
        have hRInv_eq : RInv = matMul (unitriInv u) (permMat w.symm) := by
          symm
          apply matInv_unique hRR1
          rw [hR_eq, matMul_assoc, ← matMul_assoc (permMat w.symm), (permMat_inv w).2,
              matMul_id_left, (unitri_isGL u hu_diag hu_up).2]
        funext a b
        rw [hA, hR_eq, hRInv_eq]
        have h1 : matMul (matMul (matMul (permMat w) u) X) (matMul (unitriInv u) (permMat w.symm)) =
            matMul (permMat w) (matMul (matMul (matMul u X) (unitriInv u)) (permMat w.symm)) := by
          simp only [matMul_assoc]
        rw [h1, permMat_mul_left, permMat_mul_right]
        simp
      have hAu_eq : matMul A u = matMul u X := by
        rw [← huInv_eq, matMul_assoc, (unitri_isGL u hu_diag hu_up).2, matMul_id_right]
      have hA_up : ∀ a b : Fin n, b < a → A a b = 0 := by
        intro a b hba
        rw [← huInv_eq]; unfold matMul
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hbk : b < k
        · rw [unitriInv_lt u k b hbk, mul_zero]
        · have hka : k < a := lt_of_le_of_lt (not_lt.mp hbk) hba
          have hz : matMul u X a k = 0 := by
            unfold matMul X
            refine Finset.sum_eq_zero fun r _ => ?_
            by_cases hrk : r = k
            · subst hrk; rw [hu_up a r hka, zero_mul]
            · rw [if_neg hrk, mul_zero]
          change matMul u X a k * unitriInv u k b = 0; rw [hz, zero_mul]
      have hA_diag : ∀ a : Fin n, A a a = lam a := by
        intro a
        have he := congrFun (congrFun hAu_eq a) a
        unfold matMul X at he
        have hl : ∑ k : Fin n, A a k * u k a = A a a := by
          rw [Finset.sum_eq_single a]
          · rw [hu_diag a, mul_one]
          · intro k _ hka
            by_cases hlt : k < a
            · rw [hA_up a k hlt, zero_mul]
            · rw [hu_up k a (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hka)), mul_zero]
          · intro h; exact absurd (Finset.mem_univ a) h
        have hr : ∑ k : Fin n, u a k * (if k = a then lam k else 0) = lam a := by
          rw [Finset.sum_eq_single a]
          · rw [if_pos rfl, hu_diag a, one_mul]
          · intro k _ hka; rw [if_neg hka, mul_zero]
          · intro h; exact absurd (Finset.mem_univ a) h
        rw [hl, hr] at he; exact he
      refine ⟨hA_up, hA_diag, fun a b hab => ?_⟩
      have he := congrFun (congrFun hAu_eq a) b
      unfold matMul X at he
      have hr : ∑ k : Fin n, u a k * (if k = b then lam k else 0) = lam b * u a b := by
        rw [Finset.sum_eq_single b]
        · rw [if_pos rfl, mul_comm]
        · intro k _ hkb; rw [if_neg hkb, mul_zero]
        · intro h; exact absurd (Finset.mem_univ b) h
      have hl : ∑ k : Fin n, A a k * u k b =
          A a b + lam a * u a b + ∑ k : Fin n, if a < k ∧ k < b then A a k * u k b else 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b)]
        have ha_mem : a ∈ Finset.univ.erase b :=
          Finset.mem_erase.mpr ⟨ne_of_lt hab, Finset.mem_univ a⟩
        rw [← Finset.add_sum_erase _ _ ha_mem, hu_diag b, mul_one, hA_diag a, ← add_assoc]
        congr 1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b),
            ← Finset.add_sum_erase _ _ ha_mem]
        rw [if_neg (fun h => lt_irrefl b h.2), if_neg (fun h => lt_irrefl a h.1),
            zero_add, zero_add]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hka : k ≠ a := (Finset.mem_erase.mp hk).1
        have hkb : k ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        by_cases hmid : a < k ∧ k < b
        · rw [if_pos hmid]
        · rw [if_neg hmid]
          by_cases hlt : k < a
          · rw [hA_up a k hlt, zero_mul]
          · have hgt : b < k := by
              have h1 : a < k := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hka)
              exact lt_of_le_of_ne (not_lt.mp (fun h => hmid ⟨h1, h⟩)) (Ne.symm hkb)
            rw [hu_up k b hgt, mul_zero]
      rw [hl, hr] at he
      rw [sub_mul]
      have h1 : A a b + (lam a * u a b + ∑ k : Fin n, if a < k ∧ k < b then A a k * u k b else 0) =
          lam b * u a b := by rw [← add_assoc]; exact he
      have h2 := eq_sub_of_add_eq h1
      rw [h2, sub_add_eq_sub_sub]
    have hu1_diag : ∀ a, u₁ a a = 1 := fun a => by dsimp only [u₁]; simpa using hbR₁.1 (w.symm a)
    have hu1_up : ∀ a b, b < a → u₁ a b = 0 := fun a b hba => by
      dsimp only [u₁]; apply hbR₁.2.1; simpa using hba
    have hu2_diag : ∀ a, u₂ a a = 1 := fun a => by dsimp only [u₂]; simpa using hbR₂.1 (w.symm a)
    have hu2_up : ∀ a b, b < a → u₂ a b = 0 := fun a b hba => by
      dsimp only [u₂]; apply hbR₂.2.1; simpa using hba
    obtain ⟨hA1_up, hA1_diag, hA1_rec⟩ := hAu R₁ R₁Inv u₁ A₁ (fun _ _ => rfl) (fun _ _ => rfl)
      h1a h1b hu1_diag hu1_up
    obtain ⟨hA2_up, hA2_diag, hA2_rec⟩ := hAu R₂ R₂Inv u₂ A₂ (fun _ _ => rfl) (fun _ _ => rfl)
      h2a h2b hu2_diag hu2_up
    have hind : ∀ d : ℕ, ∀ a b : Fin n, b.val - a.val ≤ d → u₁ a b = u₂ a b ∧ A₁ a b = A₂ a b := by
      intro d
      induction d with
      | zero =>
        intro a b hab
        by_cases hba : b < a
        · exact ⟨by rw [hu1_up a b hba, hu2_up a b hba], by rw [hA1_up a b hba, hA2_up a b hba]⟩
        · have heq : a = b := Fin.ext (by omega)
          subst heq
          exact ⟨by rw [hu1_diag, hu2_diag], by rw [hA1_diag, hA2_diag]⟩
      | succ d ih =>
        intro a b hab
        by_cases hle : b.val - a.val ≤ d
        · exact ih a b hle
        · have hlt : a < b := by change a.val < b.val; omega
          have hsum_eq :
              (∑ k : Fin n, if a < k ∧ k < b then A₁ a k * u₁ k b else 0) =
              (∑ k : Fin n, if a < k ∧ k < b then A₂ a k * u₂ k b else 0) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            by_cases hk : a < k ∧ k < b
            · rw [if_pos hk, if_pos hk]
              have h1k : k.val - a.val ≤ d := by
                have : a.val < k.val := hk.1; have : k.val < b.val := hk.2; omega
              have h2k : b.val - k.val ≤ d := by
                have : a.val < k.val := hk.1; have : k.val < b.val := hk.2; omega
              rw [(ih a k h1k).2, (ih k b h2k).1]
            · rw [if_neg hk, if_neg hk]
          have hu_eq : u₁ a b = u₂ a b := by
            by_cases hij : w.symm b < w.symm a
            · by_cases hih : w.symm a ≤ h (w.symm b)
              · have hp : (w.symm a, w.symm b) ∈ FC :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hih, by simpa using hlt⟩
                have hf := congrFun hfree ⟨(w.symm a, w.symm b), hp⟩
                dsimp only [u₁, u₂]
                simpa using hf
              · have hgt : h (w.symm b) < w.symm a := not_le.mp hih
                have hA1z : A₁ a b = 0 := hH₁ (w.symm a) (w.symm b) hgt
                have hA2z : A₂ a b = 0 := hH₂ (w.symm a) (w.symm b) hgt
                have he1 := hA1_rec a b hlt
                have he2 := hA2_rec a b hlt
                rw [hA1z] at he1; rw [hA2z] at he2
                have hne : lam b - lam a ≠ 0 :=
                  sub_ne_zero.mpr (fun heq => ne_of_gt hlt (hlam heq))
                have hmul : (lam b - lam a) * u₁ a b = (lam b - lam a) * u₂ a b := by
                  have e1 := eq_of_sub_eq_zero he1.symm
                  have e2 := eq_of_sub_eq_zero he2.symm
                  rw [e1, e2, hsum_eq]
                exact my_mul_left_cancel hne hmul
            · have hlt' : w.symm a < w.symm b :=
                lt_of_le_of_ne (not_lt.mp hij) (fun he => ne_of_lt hlt (w.symm.injective he))
              dsimp only [u₁, u₂]
              have z1 := hbR₁.2.2 (w.symm b) (w.symm a) hlt'
              have z2 := hbR₂.2.2 (w.symm b) (w.symm a) hlt'
              simpa using z1.trans z2.symm
          refine ⟨hu_eq, ?_⟩
          rw [hA1_rec a b hlt, hA2_rec a b hlt, hu_eq, hsum_eq]
    funext i b
    have h1 := (hind n (w i) b (by omega)).1
    dsimp only [u₁, u₂] at h1
    simpa using h1
  · -- Surjectivity: construct `R` from `c : FreeCoords h w → F` via `tymoczkoPair`
    intro c _
    let u : Fin n → Fin n → F := fun a b => (tymoczkoPair h w lam c n a b).1
    let A : Fin n → Fin n → F := fun a b => (tymoczkoPair h w lam c n a b).2
    let R : Fin n → Fin n → F := fun i b => u (w i) b
    have hu_lt : ∀ a b : Fin n, b < a → u a b = 0 := by
      intro a b hba; dsimp only [u]
      cases n with
      | zero => exact a.elim0
      | succ m => dsimp only [tymoczkoPair]; rw [dif_pos hba]
    have hA_lt : ∀ a b : Fin n, b < a → A a b = 0 := by
      intro a b hba; dsimp only [A]
      cases n with
      | zero => exact a.elim0
      | succ m => dsimp only [tymoczkoPair]; rw [dif_pos hba]
    have hu_diag : ∀ a : Fin n, u a a = 1 := by
      intro a; dsimp only [u]
      cases n with
      | zero => exact a.elim0
      | succ m => dsimp only [tymoczkoPair]; rw [dif_neg (lt_irrefl a), dif_pos rfl]
    have hA_diag : ∀ a : Fin n, A a a = lam a := by
      intro a; dsimp only [A]
      cases n with
      | zero => exact a.elim0
      | succ m => dsimp only [tymoczkoPair]; rw [dif_neg (lt_irrefl a), dif_pos rfl]
    have hpair_gt : ∀ (a b : Fin n) (hab : a < b),
        let s : F := ∑ k : Fin n, if a < k ∧ k < b then A a k * u k b else 0
        let i := w.symm a
        let j := w.symm b
        A a b = (lam b - lam a) * u a b - s ∧
        (∀ hji : j < i, ∀ hih : i ≤ h j,
          u a b = c ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji, hih, by simpa [i, j] using hab⟩⟩) ∧
        (∀ hji : j < i, ¬ i ≤ h j → u a b = (lam b - lam a)⁻¹ * s) ∧
        (¬ j < i → u a b = 0) := by
      intro a b hab
      have hba : ¬ b < a := not_lt_of_ge (le_of_lt hab)
      have hne : a ≠ b := ne_of_lt hab
      have hdn : b.val - a.val ≤ n := by omega
      obtain ⟨d, hd_eq⟩ : ∃ d, b.val - a.val = d + 1 := ⟨b.val - a.val - 1, by omega⟩
      have hpeq : tymoczkoPair h w lam c n a b = tymoczkoPair h w lam c (d + 1) a b := by
        rw [← hd_eq]; exact tymoczkoPair_eq_of_le h w lam c (b.val - a.val) n hdn a b (le_refl _)
      have hs_eq :
          (∑ k : Fin n, if a < k ∧ k < b then
            (tymoczkoPair h w lam c d a k).2 * (tymoczkoPair h w lam c d k b).1 else 0) =
          (∑ k : Fin n, if a < k ∧ k < b then A a k * u k b else 0) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : a < k ∧ k < b
        · rw [if_pos hk, if_pos hk]
          have h1k : k.val - a.val ≤ d := by
            have : a.val < k.val := hk.1; have : k.val < b.val := hk.2; omega
          have h2k : b.val - k.val ≤ d := by
            have : a.val < k.val := hk.1; have : k.val < b.val := hk.2; omega
          dsimp only [A, u]
          rw [tymoczkoPair_eq_of_le h w lam c d n (by omega) a k h1k,
              tymoczkoPair_eq_of_le h w lam c d n (by omega) k b h2k]
        · rw [if_neg hk, if_neg hk]
      have hbody : tymoczkoPair h w lam c n a b =
          (if hij : w.symm b < w.symm a then
            if hih : w.symm a ≤ h (w.symm b) then
              c ⟨(w.symm a, w.symm b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hih, by simpa using hab⟩⟩
            else
              (lam b - lam a)⁻¹ * (∑ k : Fin n, if a < k ∧ k < b then A a k * u k b else 0)
          else 0,
          (lam b - lam a) *
            (if hij : w.symm b < w.symm a then
              if hih : w.symm a ≤ h (w.symm b) then
                c ⟨(w.symm a, w.symm b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hih, by simpa using hab⟩⟩
              else
                (lam b - lam a)⁻¹ * (∑ k : Fin n, if a < k ∧ k < b then A a k * u k b else 0)
            else 0) -
            (∑ k : Fin n, if a < k ∧ k < b then A a k * u k b else 0)) := by
        rw [hpeq]
        dsimp only [tymoczkoPair]
        rw [dif_neg hba, dif_neg hne, if_neg (by omega : ¬ b.val - a.val ≤ d)]
        simp only [hs_eq]
      have hu_val : u a b =
          if hij : w.symm b < w.symm a then
            if hih : w.symm a ≤ h (w.symm b) then
              c ⟨(w.symm a, w.symm b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hih, by simpa using hab⟩⟩
            else
              (lam b - lam a)⁻¹ * (∑ k : Fin n, if a < k ∧ k < b then A a k * u k b else 0)
          else 0 := congrArg Prod.fst hbody
      have hA_val : A a b =
          (lam b - lam a) * u a b -
            (∑ k : Fin n, if a < k ∧ k < b then A a k * u k b else 0) := by
        have := congrArg Prod.snd hbody
        rw [← hu_val] at this; exact this
      refine ⟨hA_val, ?_, ?_, ?_⟩
      · intro hji hih; rw [hu_val, dif_pos hji, dif_pos hih]
      · intro hji hih; rw [hu_val, dif_pos hji, dif_neg hih]
      · intro hnji; rw [hu_val, dif_neg hnji]
    have hBruhat : IsBruhatRep w R := by
      refine ⟨fun i => hu_diag (w i), fun i j hj => hu_lt (w i) j hj, fun i i' hi' => ?_⟩
      dsimp only [R]
      by_cases hlt : w i' < w i
      · exact (hpair_gt (w i') (w i) hlt).2.2.2 (by simpa using not_lt_of_ge (le_of_lt hi'))
      · have hgt : w i < w i' := lt_of_le_of_ne (not_lt.mp hlt) (fun he => ne_of_lt hi' (w.injective he.symm))
        exact hu_lt (w i') (w i) hgt
    have hAu_eq : matMul A u = matMul u X := by
      funext a b
      unfold matMul X
      by_cases hba : b < a
      · have hl : ∑ k : Fin n, A a k * u k b = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          by_cases hka : k < a
          · rw [hA_lt a k hka, zero_mul]
          · rw [hu_lt k b (lt_of_lt_of_le hba (not_lt.mp hka)), mul_zero]
        have hr : ∑ k : Fin n, u a k * (if k = b then lam k else 0) = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          by_cases hkb : k = b
          · subst hkb; rw [hu_lt a k hba, zero_mul]
          · rw [if_neg hkb, mul_zero]
        rw [hl, hr]
      · by_cases hab : a = b
        · subst hab
          rw [Finset.sum_eq_single a, Finset.sum_eq_single a]
          · rw [hA_diag a, hu_diag a, if_pos rfl, mul_one, one_mul]
          · intro k _ hka; rw [if_neg hka, mul_zero]
          · intro h; exact absurd (Finset.mem_univ a) h
          · intro k _ hka
            by_cases hlt : k < a
            · rw [hA_lt a k hlt, zero_mul]
            · rw [hu_lt k a (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hka)), mul_zero]
          · intro h; exact absurd (Finset.mem_univ a) h
        · have hlt : a < b := lt_of_le_of_ne (not_lt.mp hba) hab
          have hr : ∑ k : Fin n, u a k * (if k = b then lam k else 0) = lam b * u a b := by
            rw [Finset.sum_eq_single b]
            · rw [if_pos rfl, mul_comm]
            · intro k _ hkb; rw [if_neg hkb, mul_zero]
            · intro h; exact absurd (Finset.mem_univ b) h
          have hl : ∑ k : Fin n, A a k * u k b =
              A a b + lam a * u a b + ∑ k : Fin n, if a < k ∧ k < b then A a k * u k b else 0 := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b)]
            have ha_mem : a ∈ Finset.univ.erase b :=
              Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩
            rw [← Finset.add_sum_erase _ _ ha_mem, hu_diag b, mul_one, hA_diag a, ← add_assoc]
            congr 1
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b),
                ← Finset.add_sum_erase _ _ ha_mem,
                if_neg (fun h => lt_irrefl b h.2), if_neg (fun h => lt_irrefl a h.1),
                zero_add, zero_add]
            refine Finset.sum_congr rfl fun k hk => ?_
            have hka : k ≠ a := (Finset.mem_erase.mp hk).1
            have hkb : k ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            by_cases hmid : a < k ∧ k < b
            · rw [if_pos hmid]
            · rw [if_neg hmid]
              by_cases hka' : k < a
              · rw [hA_lt a k hka', zero_mul]
              · have hgt : b < k := by
                  have h1 : a < k := lt_of_le_of_ne (not_lt.mp hka') (Ne.symm hka)
                  exact lt_of_le_of_ne (not_lt.mp (fun h => hmid ⟨h1, h⟩)) (Ne.symm hkb)
                rw [hu_lt k b hgt, mul_zero]
          rw [hl, hr, (hpair_gt a b hlt).1, sub_mul, add_assoc,
              add_comm (lam a * u a b), ← add_assoc, sub_add_cancel, sub_add_cancel]
    have hR_eq : R = matMul (permMat w) u := (permMat_mul_left w u).symm
    let RInv := matMul (unitriInv u) (permMat w.symm)
    have hRR1 : matMul R RInv = matId := by
      rw [hR_eq]; dsimp only [RInv]
      rw [matMul_assoc, ← matMul_assoc u, (unitri_isGL u hu_diag hu_lt).1,
          matMul_id_left, (permMat_inv w).1]
    have hRR2 : matMul RInv R = matId := by
      rw [hR_eq]; dsimp only [RInv]
      rw [matMul_assoc, ← matMul_assoc (permMat w.symm), (permMat_inv w).2,
          matMul_id_left, (unitri_isGL u hu_diag hu_lt).2]
    have hconj : matMul (matMul R X) RInv = fun i j => A (w i) (w j) := by
      have hA_eq : matMul (matMul u X) (unitriInv u) = A := by
        rw [← hAu_eq, matMul_assoc, (unitri_isGL u hu_diag hu_lt).1, matMul_id_right]
      rw [hR_eq]; dsimp only [RInv]
      have h1 : matMul (matMul (matMul (permMat w) u) X) (matMul (unitriInv u) (permMat w.symm)) =
          matMul (permMat w) (matMul (matMul (matMul u X) (unitriInv u)) (permMat w.symm)) := by
        simp only [matMul_assoc]
      rw [h1, hA_eq, permMat_mul_left, permMat_mul_right]
    have hHess : InHessenberg h (matMul (matMul R X) RInv) := by
      rw [hconj]
      intro i j hij
      have hgt : j < i := lt_of_le_of_lt (hh.1 j) hij
      by_cases hlt : w i < w j
      · have hrec := hpair_gt (w i) (w j) hlt
        have hu_val := hrec.2.2.1 (by simpa using hgt) (by simpa using not_le.mpr hij)
        have hne : lam (w j) - lam (w i) ≠ 0 :=
          sub_ne_zero.mpr (fun he => ne_of_gt hlt (hlam he))
        dsimp only
        rw [hrec.1, hu_val, ← mul_assoc, mul_inv_cancel₀ hne, one_mul, sub_self]
      · by_cases heq : w i = w j
        · exact absurd (w.injective heq) (ne_of_gt hgt)
        · exact hA_lt (w i) (w j) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq))
    refine ⟨R, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hBruhat, RInv, hRR1, hRR2, hHess⟩
    · funext ⟨⟨i, j⟩, hp⟩
      simp only [FC, FreeCoords, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      dsimp only [R]
      have hgt := (hpair_gt (w i) (w j) hp.2.2).2.1
      simpa using hgt (by simpa using hp.1) (by simpa using hp.2.1)

/-! ### Part (2) assembly -/

private lemma split_tymoczko (F : Type 0) [Field F] [Fintype F] [DecidableEq F]
    (n : ℕ) (h : Fin n → Fin n) (lam : Fin n → F)
    (hh : IsHessFn h) (hlam : Function.Injective lam) :
    hessLiftCount h (fun i j => if i = j then lam i else 0) =
      borelCard F n * ∑ w : Equiv.Perm (Fin n), (Fintype.card F) ^ (hessCellDim h w) := by
  unfold hessLiftCount
  rw [bruhat_coset_factor _ (fun g ⟨gInv, h1, h2, _⟩ => ⟨gInv, h1, h2⟩)
    (fun b g hb hg => hess_pred_borel_inv hh _ hb hg)]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  exact split_cell_count h hh lam hlam w


private lemma fin2_eq (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨i, hi⟩
  match i, hi with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr rfl

private lemma fin3_eq (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  rcases i with ⟨i, hi⟩
  match i, hi with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr (Or.inl rfl)
  | 2, _ => exact Or.inr (Or.inr rfl)

/-! ### Part (3): Complete $n = 2$ split vs. non-split classification -/

private lemma fin2_sum {α : Type*} [AddCommMonoid α] (f : Fin 2 → α) :
    ∑ i : Fin 2, f i = f 0 + f 1 := by
  have h1 : (Finset.univ : Finset (Fin 2)) = {0, 1} := by
    ext i; rcases fin2_eq i with rfl | rfl <;> simp
  rw [h1, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]

private lemma fin3_sum {α : Type*} [AddCommMonoid α] (f : Fin 3 → α) :
    ∑ i : Fin 3, f i = f 0 + f 1 + f 2 := by
  have h1 : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by
    ext i; rcases fin3_eq i with rfl | rfl | rfl <;> simp
  rw [h1, Finset.sum_insert (by decide), Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), add_assoc]

private lemma hess2_full (F : Type 0) [Field F] [Fintype F] [DecidableEq F]
    (X : Fin 2 → Fin 2 → F) :
    hessLiftCount (fun _ : Fin 2 => (1 : Fin 2)) X = borelCard F 2 * (Fintype.card F + 1) := by
  let h : Fin 2 → Fin 2 := fun _ => 1
  have hh : IsHessFn h := ⟨fun i => by rcases fin2_eq i with rfl | rfl <;> decide, fun _ _ _ => le_refl _⟩
  let lam : Fin 2 → F := fun i => if i = 0 then 0 else 1
  have hlam : Function.Injective lam := by
    intro i j hij
    rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl
    · rfl
    · simp only [lam, if_pos rfl, if_neg (by decide : (1 : Fin 2) ≠ 0)] at hij
      exact absurd hij my_zero_ne_one
    · simp only [lam, if_pos rfl, if_neg (by decide : (1 : Fin 2) ≠ 0)] at hij
      exact absurd hij.symm my_zero_ne_one
    · rfl
  have hsame : hessLiftCount h X = hessLiftCount h (fun i j => if i = j then lam i else 0) := by
    unfold hessLiftCount
    congr 1
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> (
      rintro ⟨gInv, h1, h2, _⟩
      exact ⟨gInv, h1, h2, fun i j hij => by rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl <;> simp [h] at hij⟩)
  rw [hsame, split_tymoczko F 2 h lam hh hlam]
  congr 1
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    ext w
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases h0 : w 0 = 0
    · left
      apply Equiv.ext; intro i; rcases fin2_eq i with rfl | rfl
      · exact h0
      · have h1ne : w 1 ≠ 0 := fun h1 => by
          have := w.injective (h1.trans h0.symm); exact absurd this (by decide)
        have h1val : w 1 = 1 := by
          generalize hw1 : w 1 = y at h1ne ⊢; rcases fin2_eq y with rfl | rfl
          · exact absurd rfl h1ne
          · rfl
        exact h1val
    · right
      have hw0 : w 0 = 1 := by
        generalize hw0' : w 0 = y at h0 ⊢; rcases fin2_eq y with rfl | rfl
        · exact absurd rfl h0
        · rfl
      apply Equiv.ext; intro i; rcases fin2_eq i with rfl | rfl
      · exact hw0
      · have h1ne : w 1 ≠ 1 := fun h1 => by
          have := w.injective (h1.trans hw0.symm); exact absurd this (by decide)
        generalize hw1 : w 1 = y at h1ne ⊢; rcases fin2_eq y with rfl | rfl
        · rfl
        · exact absurd rfl h1ne
  have hne_sw : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by
    intro heq
    have := congrArg (fun e : Equiv.Perm (Fin 2) => e 0) heq
    simp at this
  have hd1 : hessCellDim h (1 : Equiv.Perm (Fin 2)) = 0 := by
    unfold hessCellDim
    have : Finset.univ.filter (fun p : Fin 2 × Fin 2 =>
        p.2 < p.1 ∧ p.1 ≤ h p.2 ∧ (1 : Equiv.Perm (Fin 2)) p.1 < (1 : Equiv.Perm (Fin 2)) p.2) = ∅ := by
      ext ⟨i, j⟩; rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl <;> simp [h] <;> decide
    rw [this, Finset.card_empty]
  have hd2 : hessCellDim h (Equiv.swap (0 : Fin 2) 1) = 1 := by
    unfold hessCellDim
    have : Finset.univ.filter (fun p : Fin 2 × Fin 2 =>
        p.2 < p.1 ∧ p.1 ≤ h p.2 ∧
        Equiv.swap (0 : Fin 2) 1 p.1 < Equiv.swap (0 : Fin 2) 1 p.2) = {(1, 0)} := by
      ext ⟨i, j⟩; rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl <;> simp [h]
    rw [this, Finset.card_singleton]
  rw [huniv, Finset.sum_pair hne_sw, hd1, hd2, pow_zero, pow_one, add_comm]

private lemma hess2_borel (F : Type 0) [Field F] [Fintype F] [DecidableEq F]
    (X : Fin 2 → Fin 2 → F) :
    hessLiftCount (fun i : Fin 2 => i) X = borelCard F 2 * eigenlineCount X := by
  let h : Fin 2 → Fin 2 := fun i => i
  have hh : IsHessFn h := ⟨fun _ => le_refl _, fun _ _ hij => hij⟩
  unfold hessLiftCount
  rw [bruhat_coset_factor _ (fun g ⟨gInv, h1, h2, _⟩ => ⟨gInv, h1, h2⟩)
    (fun b g hb hg => hess_pred_borel_inv hh _ hb hg)]
  congr 1
  let S_C : Equiv.Perm (Fin 2) → Finset (Fin 2 → Fin 2 → F) :=
    fun w => Finset.univ.filter (fun R : Fin 2 → Fin 2 → F =>
      IsBruhatRep w R ∧ ∃ gInv, matMul R gInv = matId ∧ matMul gInv R = matId ∧
        InHessenberg h (matMul (matMul R X) gInv))
  rw [← Finset.card_sigma]
  unfold eigenlineCount
  let toVec : (w : Equiv.Perm (Fin 2)) × (Fin 2 → Fin 2 → F) → (Fin 2 → F) := fun p =>
    if p.1 = 1 then (fun i => if i = 0 then 1 else 0)
    else if p.2 1 1 = 0 then (fun i => if i = 0 then 0 else 1)
    else (fun i => if i = 0 then 1 else (-(p.2 1 1))⁻¹)
  have hperm2 : ∀ w : Equiv.Perm (Fin 2), w = 1 ∨ w = Equiv.swap 0 1 := by
    intro w
    by_cases h0 : w 0 = 0
    · left; apply Equiv.ext; intro i; rcases fin2_eq i with rfl | rfl
      · exact h0
      · have h1ne : w 1 ≠ 0 := fun h1 => absurd (w.injective (h1.trans h0.symm)) (by decide)
        generalize hw1 : w 1 = y at h1ne ⊢; rcases fin2_eq y with rfl | rfl
        · exact absurd rfl h1ne
        · rfl
    · right
      have hw0 : w 0 = 1 := by
        generalize hw0' : w 0 = y at h0 ⊢; rcases fin2_eq y with rfl | rfl
        · exact absurd rfl h0
        · rfl
      apply Equiv.ext; intro i; rcases fin2_eq i with rfl | rfl
      · exact hw0
      · have h1ne : w 1 ≠ 1 := fun h1 => absurd (w.injective (h1.trans hw0.symm)) (by decide)
        generalize hw1 : w 1 = y at h1ne ⊢; rcases fin2_eq y with rfl | rfl
        · rfl
        · exact absurd rfl h1ne
  have hR_id : ∀ R : Fin 2 → Fin 2 → F, IsBruhatRep (1 : Equiv.Perm (Fin 2)) R → R = matId := by
    intro R hR
    funext i j; rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl
    · exact hR.1 0
    · exact hR.2.2 1 0 (by decide)
    · exact hR.2.1 1 0 (by decide)
    · exact hR.1 1
  have hR_sw : ∀ R : Fin 2 → Fin 2 → F, IsBruhatRep (Equiv.swap (0 : Fin 2) 1) R →
      R 0 0 = 0 ∧ R 0 1 = 1 ∧ R 1 0 = 1 := by
    intro R hR
    exact ⟨hR.2.2 1 0 (by decide), hR.1 0, hR.1 1⟩
  have hSw_inv : ∀ t : F,
      let R : Fin 2 → Fin 2 → F := fun i j => match i.val, j.val with
        | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => t | _, _ => 0
      let RInv : Fin 2 → Fin 2 → F := fun i j => match i.val, j.val with
        | 0, 0 => -t | 0, 1 => 1 | 1, 0 => 1 | _, _ => 0
      matMul R RInv = matId ∧ matMul RInv R = matId := by
    intro t R RInv
    constructor <;> (funext i j; rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl <;>
      simp [matMul, matId, fin2_sum, R, RInv])
  refine Finset.card_bij (fun p _ => toVec p) ?_ ?_ ?_
  · rintro ⟨w, R⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp ⊢
    rcases hp with ⟨hBR, RInv, hR1, hR2, hH⟩
    rcases hperm2 w with rfl | rfl
    · have hReq := hR_id R hBR
      subst hReq
      have hInvEq : RInv = matId := matInv_unique (matMul_id_left _) hR2
      subst hInvEq
      rw [matMul_id_left, matMul_id_right] at hH
      have hX10 : X 1 0 = 0 := hH 1 0 (by decide)
      dsimp only [toVec]
      rw [if_pos rfl]
      refine ⟨⟨0, rfl, fun j hj => by omega⟩, X 0 0, fun i => ?_⟩
      rcases fin2_eq i with rfl | rfl <;> simp [hX10]
    · have hne1 : Equiv.swap (0 : Fin 2) 1 ≠ 1 := by
        intro heq; have := congrArg (fun e : Equiv.Perm (Fin 2) => e 0) heq; simp at this
      obtain ⟨h00, h01, h10⟩ := hR_sw R hBR
      set t : F := R 1 1
      have hReq : R = fun i j => match i.val, j.val with
          | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => t | _, _ => 0 := by
        funext i j; rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl <;> simp [h00, h01, h10, t]
      let RInv0 : Fin 2 → Fin 2 → F := fun i j => match i.val, j.val with
        | 0, 0 => -t | 0, 1 => 1 | 1, 0 => 1 | _, _ => 0
      have hInvEq : RInv = RInv0 := by
        have := (hSw_inv t).2
        rw [← hReq] at this
        exact (matInv_unique hR1 this).symm
      have hcond : (X 0 0 * (-t) + X 0 1) + t * (X 1 0 * (-t) + X 1 1) = 0 := by
        have h10' := hH 1 0 (by decide)
        rw [hInvEq, hReq] at h10'
        simp only [matMul, fin2_sum, RInv0, Fin.val_zero, Fin.val_one] at h10'
        rw [← h10']
        simp only [one_mul, mul_one, add_mul, mul_add, mul_neg, neg_add, mul_assoc, add_assoc, add_left_comm, add_comm]
      dsimp only [toVec]
      rw [if_neg hne1]
      by_cases ht0 : R 1 1 = 0
      · rw [if_pos ht0]
        have ht0' : t = 0 := ht0
        rw [ht0', neg_zero, mul_zero, zero_add, zero_mul, add_zero] at hcond
        refine ⟨⟨1, rfl, fun j hj => by rcases fin2_eq j with rfl | rfl <;> first | rfl | omega⟩, X 1 1, fun i => ?_⟩
        rcases fin2_eq i with rfl | rfl <;> simp [fin2_sum, hcond]
      · rw [if_neg ht0]
        have hnt : -t ≠ 0 := fun h0 => ht0 (by have := congrArg Neg.neg h0; simpa using this)
        refine ⟨⟨0, rfl, fun j hj => by omega⟩, X 1 0 * (-t) + X 1 1, fun i => ?_⟩
        rcases fin2_eq i with rfl | rfl
        · simp only [fin2_sum, Fin.isValue, ite_true, if_neg (by decide : (1 : Fin 2) ≠ 0), mul_one]
          have hmul : X 0 0 * (-t) + X 0 1 = (X 1 0 * (-t) + X 1 1) * (-t) := by
            have := eq_neg_of_add_eq_zero_left hcond
            rw [this, ← neg_mul, mul_comm]
          have hdiv := congrArg (fun z => z * (-t)⁻¹) hmul
          simp only [add_mul, mul_assoc, mul_inv_cancel₀ hnt, mul_one] at hdiv
          exact hdiv
        · simp only [fin2_sum, Fin.isValue, ite_true, if_neg (by decide : (1 : Fin 2) ≠ 0), mul_one]
          have : X 1 0 + X 1 1 * (-t)⁻¹ = (X 1 0 * (-t) + X 1 1) * (-t)⁻¹ := by
            rw [add_mul, mul_assoc, mul_inv_cancel₀ hnt, mul_one]
          exact this
  · rintro ⟨w₁, R₁⟩ hp₁ ⟨w₂, R₂⟩ hp₂ heq
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp₁ hp₂
    have hne1 : Equiv.swap (0 : Fin 2) 1 ≠ 1 := by
      intro h'; have := congrArg (fun e : Equiv.Perm (Fin 2) => e 0) h'; simp at this
    rcases hperm2 w₁ with rfl | rfl <;> rcases hperm2 w₂ with rfl | rfl
    · rw [hR_id R₁ hp₁.1, hR_id R₂ hp₂.1]
    · dsimp only [toVec] at heq
      rw [if_pos rfl, if_neg hne1] at heq
      by_cases ht : R₂ 1 1 = 0
      · rw [if_pos ht] at heq
        have := congrFun heq 0; simp at this
        exact absurd this.symm my_zero_ne_one
      · rw [if_neg ht] at heq
        have := congrFun heq 1; simp at this
        have hnt : -(R₂ 1 1) ≠ 0 := fun h0 => ht (by have := congrArg Neg.neg h0; simpa using this)
        exact absurd this.symm (my_inv_ne_zero hnt)
    · dsimp only [toVec] at heq
      rw [if_neg hne1, if_pos rfl] at heq
      by_cases ht : R₁ 1 1 = 0
      · rw [if_pos ht] at heq
        have := congrFun heq 0; simp at this
        exact absurd this my_zero_ne_one
      · rw [if_neg ht] at heq
        have := congrFun heq 1; simp at this
        have hnt : -(R₁ 1 1) ≠ 0 := fun h0 => ht (by have := congrArg Neg.neg h0; simpa using this)
        exact absurd this (my_inv_ne_zero hnt)
    · dsimp only [toVec] at heq
      rw [if_neg hne1, if_neg hne1] at heq
      obtain ⟨a00, a01, a10⟩ := hR_sw R₁ hp₁.1
      obtain ⟨b00, b01, b10⟩ := hR_sw R₂ hp₂.1
      have h11 : R₁ 1 1 = R₂ 1 1 := by
        by_cases h1 : R₁ 1 1 = 0 <;> by_cases h2 : R₂ 1 1 = 0
        · exact h1.trans h2.symm
        · rw [if_pos h1, if_neg h2] at heq
          have := congrFun heq 0; simp at this; exact absurd this my_zero_ne_one
        · rw [if_neg h1, if_pos h2] at heq
          have := congrFun heq 0; simp at this; exact absurd this.symm my_zero_ne_one
        · rw [if_neg h1, if_neg h2] at heq
          have hinv := congrFun heq 1; simp at hinv
          have hnt1 : -(R₁ 1 1) ≠ 0 := fun h0 => h1 (by have := congrArg Neg.neg h0; simpa using this)
          have hnt2 : -(R₂ 1 1) ≠ 0 := fun h0 => h2 (by have := congrArg Neg.neg h0; simpa using this)
          have hneg : -(R₁ 1 1) = -(R₂ 1 1) := by
            have := congrArg (fun z => (-(R₁ 1 1)) * z * (-(R₂ 1 1))) hinv
            simp only [mul_inv_cancel₀ hnt1, one_mul, mul_assoc, my_inv_mul_cancel hnt2, mul_one] at this
            exact this.symm
          exact neg_inj.mp hneg
      congr 1
      funext i j; rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl <;> simp [a00, a01, a10, b00, b01, b10, h11]
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rcases hv with ⟨⟨i0, hi0, hlt0⟩, lam, heig⟩
    have hne1 : Equiv.swap (0 : Fin 2) 1 ≠ 1 := by
      intro h'; have := congrArg (fun e : Equiv.Perm (Fin 2) => e 0) h'; simp at this
    rcases fin2_eq i0 with rfl | rfl
    · have hv0 : v 0 = 1 := hi0
      by_cases hv1 : v 1 = 0
      · refine ⟨⟨1, matId⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
          refine ⟨⟨fun i => by rcases fin2_eq i with rfl | rfl <;> rfl,
            fun i j hij => by rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl <;> simp [matId] at hij ⊢,
            fun i i' hi' => by rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq i' with rfl | rfl <;> simp [matId] at hi' ⊢⟩,
            matId, matMul_id_left _, matMul_id_left _, ?_⟩
          rw [matMul_id_left, matMul_id_right]
          intro i j hij
          rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl
          · simp [h] at hij
          · simp [h] at hij
          · have h1 := heig 1
            simp [fin2_sum, hv0, hv1] at h1
            exact h1
          · simp [h] at hij
        · dsimp only [toVec]; rw [if_pos rfl]
          funext i; rcases fin2_eq i with rfl | rfl <;> simp [hv0, hv1]
      · let t : F := -(v 1)⁻¹
        have ht_ne : t ≠ 0 := fun h0 => my_inv_ne_zero hv1 (by
          have := congrArg Neg.neg h0; simpa [t] using this)
        let R : Fin 2 → Fin 2 → F := fun i j => match i.val, j.val with
          | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => t | _, _ => 0
        let RInv : Fin 2 → Fin 2 → F := fun i j => match i.val, j.val with
          | 0, 0 => -t | 0, 1 => 1 | 1, 0 => 1 | _, _ => 0
        refine ⟨⟨Equiv.swap 0 1, R⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
          refine ⟨⟨fun i => by rcases fin2_eq i with rfl | rfl <;> rfl,
            fun i j hij => by rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl <;> simp at hij ; rfl,
            fun i i' hi' => by rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq i' with rfl | rfl <;> simp at hi' ; rfl⟩,
            RInv, (hSw_inv t).1, (hSw_inv t).2, ?_⟩
          intro i j hij
          rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl <;> try (simp [h] at hij)
          simp only [matMul, fin2_sum, R, RInv]
          have he0 := heig 0; have he1 := heig 1
          simp only [fin2_sum, hv0, mul_one] at he0 he1
          have hnt : -t = (v 1)⁻¹ := by simp [t]
          have hmul1 : (X 0 0 + X 0 1 * v 1) * (v 1)⁻¹ = X 0 0 * (v 1)⁻¹ + X 0 1 := by
            rw [add_mul, mul_assoc, mul_inv_cancel₀ hv1, mul_one]
          have hmul2 : (X 1 0 + X 1 1 * v 1) * (v 1)⁻¹ = X 1 0 * (v 1)⁻¹ + X 1 1 := by
            rw [add_mul, mul_assoc, mul_inv_cancel₀ hv1, mul_one]
          have hlam_eq : lam = X 1 0 * (v 1)⁻¹ + X 1 1 := by
            have := congrArg (fun z => z * (v 1)⁻¹) he1
            rw [hmul2, mul_assoc, mul_inv_cancel₀ hv1, mul_one] at this
            exact this.symm
          have hcalc : X 0 0 * (v 1)⁻¹ + X 0 1 = lam * (v 1)⁻¹ := by
            rw [← hmul1, he0]
          simp only [Fin.val_zero, Fin.val_one, one_mul, mul_one, hnt]
          have h1 : (X 0 0 * (v 1)⁻¹ + X 0 1) + t * (X 1 0 * (v 1)⁻¹ + X 1 1) = 0 := by
            rw [hcalc, ← hlam_eq, show t = -(v 1)⁻¹ from rfl, neg_mul, mul_comm (v 1)⁻¹ lam, add_neg_cancel]
          rw [mul_add] at h1
          rw [← h1]
          simp only [add_mul, mul_assoc, add_assoc, add_left_comm, add_comm]
        · dsimp only [toVec]
          have hR11 : R 1 1 = t := rfl
          simp only [if_neg hne1, hR11, if_neg ht_ne]
          funext i; rcases fin2_eq i with rfl | rfl
          · simp [hv0]
          · have hvinv : (v 1)⁻¹ ≠ 0 := fun h0 => by
              have h1 := mul_inv_cancel₀ hv1; rw [h0, mul_zero] at h1; exact my_zero_ne_one h1
            simp only [t, neg_neg]; change (v 1)⁻¹⁻¹ = v 1
            exact my_mul_left_cancel hvinv (by rw [mul_inv_cancel₀ hvinv, my_inv_mul_cancel hv1])
    · have hv0 : v 0 = 0 := hlt0 0 (by decide)
      have hv1 : v 1 = 1 := hi0
      let R : Fin 2 → Fin 2 → F := fun i j => match i.val, j.val with
        | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 0 | _, _ => 0
      let RInv : Fin 2 → Fin 2 → F := fun i j => match i.val, j.val with
        | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 1 | _, _ => 0
      refine ⟨⟨Equiv.swap 0 1, R⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
        refine ⟨⟨fun i => by rcases fin2_eq i with rfl | rfl <;> rfl,
          fun i j hij => by rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl <;> simp at hij ; rfl,
          fun i i' hi' => by rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq i' with rfl | rfl <;> simp at hi' ; rfl⟩,
          RInv, by simpa using (hSw_inv 0).1, by simpa using (hSw_inv 0).2, ?_⟩
        intro i j hij
        rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl <;> try (simp [h] at hij)
        have he0 := heig 0
        simp [fin2_sum, hv0, hv1] at he0
        simp [matMul, fin2_sum, R, RInv, he0]
      · dsimp only [toVec]
        have hR11 : R 1 1 = 0 := rfl
        simp only [if_neg hne1, hR11]
        funext i; rcases fin2_eq i with rfl | rfl <;> simp [hv0, hv1]

/-! ### Part (4): Exact $n = 3$ permutohedral Hessenberg count across all 3 Frobenius types -/

private def pMat3 {F : Type 0} [Field F] [DecidableEq F] (v : Fin 3 → F) : Fin 3 → Fin 3 → F :=
  if v 0 = 1 then
    fun i j => match i.val, j.val with
      | 0, 0 => 1 | 1, 0 => v 1 | 1, 1 => 1 | 2, 0 => v 2 | 2, 2 => 1 | _, _ => 0
  else if v 1 = 1 then
    fun i j => match i.val, j.val with
      | 0, 1 => 1 | 1, 0 => 1 | 2, 0 => v 2 | 2, 2 => 1 | _, _ => 0
  else
    fun i j => match i.val, j.val with
      | 0, 1 => 1 | 1, 2 => 1 | 2, 0 => 1 | _, _ => 0

private def pMat3Inv {F : Type 0} [Field F] [DecidableEq F] (v : Fin 3 → F) : Fin 3 → Fin 3 → F :=
  if v 0 = 1 then
    fun i j => match i.val, j.val with
      | 0, 0 => 1 | 1, 0 => -v 1 | 1, 1 => 1 | 2, 0 => -v 2 | 2, 2 => 1 | _, _ => 0
  else if v 1 = 1 then
    fun i j => match i.val, j.val with
      | 0, 1 => 1 | 1, 0 => 1 | 2, 1 => -v 2 | 2, 2 => 1 | _, _ => 0
  else
    fun i j => match i.val, j.val with
      | 0, 2 => 1 | 1, 0 => 1 | 2, 1 => 1 | _, _ => 0

private lemma pMat3_inv {F : Type 0} [Field F] [DecidableEq F] (v : Fin 3 → F) :
    matMul (pMat3 v) (pMat3Inv v) = matId ∧ matMul (pMat3Inv v) (pMat3 v) = matId := by
  by_cases h0 : v 0 = 1
  · constructor <;> (funext i j; rcases fin3_eq i with rfl | rfl | rfl <;> rcases fin3_eq j with rfl | rfl | rfl <;>
      simp [matMul, matId, fin3_sum, pMat3, pMat3Inv, h0])
  · by_cases h1 : v 1 = 1
    · constructor <;> (funext i j; rcases fin3_eq i with rfl | rfl | rfl <;> rcases fin3_eq j with rfl | rfl | rfl <;>
        simp [matMul, matId, fin3_sum, pMat3, pMat3Inv, h0, h1])
    · constructor <;> (funext i j; rcases fin3_eq i with rfl | rfl | rfl <;> rcases fin3_eq j with rfl | rfl | rfl <;>
        simp [matMul, matId, fin3_sum, pMat3, pMat3Inv, h0, h1])

private lemma pMat3_col0 {F : Type 0} [Field F] [DecidableEq F]
    {v : Fin 3 → F} (hv : IsProjRep v) (i : Fin 3) :
    pMat3 v i 0 = v i := by
  rcases hv with ⟨k, hk, hlt⟩
  rcases fin3_eq k with rfl | rfl | rfl
  · have h0 : v 0 = 1 := hk
    rcases fin3_eq i with rfl | rfl | rfl <;> simp [pMat3, h0]
  · have h0 : v 0 = 0 := hlt 0 (by decide)
    have h1 : v 1 = 1 := hk
    rcases fin3_eq i with rfl | rfl | rfl <;> simp [pMat3, h0, h1, my_zero_ne_one]
  · have h0 : v 0 = 0 := hlt 0 (by decide)
    have h1 : v 1 = 0 := hlt 1 (by decide)
    have h2 : v 2 = 1 := hk
    rcases fin3_eq i with rfl | rfl | rfl <;> simp [pMat3, h0, h1, h2, my_zero_ne_one]

private def qMat3 {F : Type 0} [Field F] : Option F → Fin 3 → Fin 3 → F
  | none => matId
  | some t => fun i j => match i.val, j.val with
      | 0, 0 => 1 | 1, 2 => 1 | 2, 1 => 1 | 2, 2 => t | _, _ => 0

private def qMat3Inv {F : Type 0} [Field F] : Option F → Fin 3 → Fin 3 → F
  | none => matId
  | some t => fun i j => match i.val, j.val with
      | 0, 0 => 1 | 1, 1 => -t | 1, 2 => 1 | 2, 1 => 1 | _, _ => 0

private lemma qMat3_inv {F : Type 0} [Field F] (m : Option F) :
    matMul (qMat3 m) (qMat3Inv m) = matId ∧ matMul (qMat3Inv m) (qMat3 m) = matId := by
  cases m with
  | none => exact ⟨matMul_id_left _, matMul_id_left _⟩
  | some t =>
    constructor <;> (funext i j; rcases fin3_eq i with rfl | rfl | rfl <;> rcases fin3_eq j with rfl | rfl | rfl <;>
      simp [matMul, matId, fin3_sum, qMat3, qMat3Inv])

private lemma projRep3_card (F : Type 0) [Field F] [Fintype F] [DecidableEq F] :
    (Finset.univ.filter (fun v : Fin 3 → F => IsProjRep v)).card =
      (Fintype.card F) ^ 2 + Fintype.card F + 1 := by
  let S0 := Finset.univ.filter (fun v : Fin 3 → F => v 0 = 1)
  let S1 := Finset.univ.filter (fun v : Fin 3 → F => v 0 = 0 ∧ v 1 = 1)
  let S2 := Finset.univ.filter (fun v : Fin 3 → F => v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 1)
  have hpart : Finset.univ.filter (fun v : Fin 3 → F => IsProjRep v) = (S0 ∪ S1) ∪ S2 := by
    ext v
    simp only [S0, S1, S2, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, hk, hlt⟩
      rcases fin3_eq k with rfl | rfl | rfl
      · exact Or.inl (Or.inl hk)
      · exact Or.inl (Or.inr ⟨hlt 0 (by decide), hk⟩)
      · exact Or.inr ⟨hlt 0 (by decide), hlt 1 (by decide), hk⟩
    · rintro ((h0 | ⟨h0, h1⟩) | ⟨h0, h1, h2⟩)
      · exact ⟨0, h0, fun j hj => by omega⟩
      · exact ⟨1, h1, fun j hj => by rcases fin3_eq j with rfl | rfl | rfl <;> first | exact h0 | omega⟩
      · exact ⟨2, h2, fun j hj => by rcases fin3_eq j with rfl | rfl | rfl <;> first | exact h0 | exact h1 | omega⟩
  have hd01 : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]; intro v h1 h2
    simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact my_zero_ne_one (h2.1.symm.trans h1)
  have hd012 : Disjoint (S0 ∪ S1) S2 := by
    rw [Finset.disjoint_left]; intro v h1 h2
    simp only [S0, S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with h0 | ⟨_, h1'⟩
    · exact my_zero_ne_one (h2.1.symm.trans h0)
    · exact my_zero_ne_one (h2.2.1.symm.trans h1')
  have hS0 : S0.card = (Fintype.card F) ^ 2 := by
    rw [sq, ← Fintype.card_prod, ← Finset.card_univ]
    refine Finset.card_bij (fun v _ => (v 1, v 2)) (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro v₁ h1 v₂ h2 heq
      simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      funext i; rcases fin3_eq i with rfl | rfl | rfl
      · exact h1.trans h2.symm
      · exact (Prod.mk.inj heq).1
      · exact (Prod.mk.inj heq).2
    · intro ⟨a, b⟩ _
      refine ⟨fun i => match i.val with | 0 => 1 | 1 => a | _ => b, ?_, rfl⟩
      simp [S0]
  have hS1 : S1.card = Fintype.card F := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun v _ => v 2) (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro v₁ h1 v₂ h2 heq
      simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      funext i; rcases fin3_eq i with rfl | rfl | rfl
      · exact h1.1.trans h2.1.symm
      · exact h1.2.trans h2.2.symm
      · exact heq
    · intro a _
      refine ⟨fun i => match i.val with | 0 => 0 | 1 => 1 | _ => a, ?_, rfl⟩
      simp [S1]
  have hS2 : S2.card = 1 := by
    have : S2 = {fun i : Fin 3 => if i = 2 then 1 else 0} := by
      ext v
      simp only [S2, Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, true_and]
      constructor
      · intro ⟨h0, h1, h2⟩; funext i; rcases fin3_eq i with rfl | rfl | rfl <;> simp [h0, h1, h2]
      · intro hv; subst hv; simp
    rw [this, Finset.card_singleton]
  rw [hpart, Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01, hS0, hS1, hS2]

private lemma perm3_hess_count (F : Type 0) [Field F] [Fintype F] [DecidableEq F]
    (X : Fin 3 → Fin 3 → F) :
    let q := Fintype.card F
    hessLiftCount hPerm3 X = borelCard F 3 * (q ^ 2 + q + 1 + q * eigenlineCount X) := by
  intro q
  have hhP : IsHessFn hPerm3 := ⟨fun i => by rcases fin3_eq i with rfl | rfl | rfl <;> decide,
    fun i j hij => by rcases fin3_eq i with rfl | rfl | rfl <;> rcases fin3_eq j with rfl | rfl | rfl <;> simp [hPerm3] at hij ⊢⟩
  -- For each projective rep v, define y(v) = P_v⁻¹ X v
  let yVec : (Fin 3 → F) → Fin 3 → F := fun v k =>
    ∑ j : Fin 3, pMat3Inv v k j * (∑ r : Fin 3, X j r * v r)
  let goodPred : (Fin 3 → F) → Option F → Prop := fun v m =>
    match m with
    | none => yVec v 2 = 0
    | some t => yVec v 1 + t * yVec v 2 = 0
  have hdec : ∀ v, DecidablePred (goodPred v) := fun v m => by
    cases m <;> dsimp only [goodPred] <;> infer_instance
  let goodOpt : (Fin 3 → F) → Finset (Option F) := fun v =>
    @Finset.filter (Option F) (goodPred v) (hdec v) Finset.univ
  let S_B := Finset.univ.filter (fun b : Fin 3 → Fin 3 → F => IsBorel b)
  let S_V := Finset.univ.filter (fun v : Fin 3 → F => IsProjRep v)
  let S_tot := S_B ×ˢ (S_V.sigma goodOpt)
  have hcond_eq : ∀ (v : Fin 3 → F) (hv : IsProjRep v) (m : Option F),
      InHessenberg hPerm3 (matMul (matMul (matMul (qMat3 m) (pMat3Inv v)) X)
        (matMul (pMat3 v) (qMat3Inv m))) ↔
      (match m with
        | none => yVec v 2 = 0
        | some t => yVec v 1 + t * yVec v 2 = 0) := by
    intro v hv m
    have hcol : ∀ k : Fin 3,
        matMul (matMul (pMat3Inv v) X) (pMat3 v) k 0 = yVec v k := by
      intro k
      unfold matMul; dsimp only [yVec]
      simp only [my_sum_mul, my_mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => ?_
      rw [pMat3_col0 hv r, mul_assoc]
    have hiff : InHessenberg hPerm3 (matMul (matMul (matMul (qMat3 m) (pMat3Inv v)) X)
          (matMul (pMat3 v) (qMat3Inv m))) ↔
        matMul (matMul (matMul (qMat3 m) (pMat3Inv v)) X) (matMul (pMat3 v) (qMat3Inv m)) 2 0 = 0 := by
      constructor
      · intro hH; exact hH 2 0 (by decide)
      · intro h20 i j hij
        rcases fin3_eq i with rfl | rfl | rfl <;> rcases fin3_eq j with rfl | rfl | rfl <;> try (simp [hPerm3] at hij)
        exact h20
    rw [hiff]
    have hassoc : matMul (matMul (matMul (qMat3 m) (pMat3Inv v)) X) (matMul (pMat3 v) (qMat3Inv m)) =
        matMul (qMat3 m) (matMul (matMul (matMul (pMat3Inv v) X) (pMat3 v)) (qMat3Inv m)) := by
      simp only [matMul_assoc]
    rw [hassoc]
    cases m with
    | none =>
      rw [qMat3, qMat3Inv, matMul_id_left, matMul_id_right, hcol 2]
    | some t =>
      have hqinv0 : ∀ k : Fin 3, qMat3Inv (some t) k 0 = if k = 0 then 1 else 0 := by
        intro k; rcases fin3_eq k with rfl | rfl | rfl <;> rfl
      have hmid : ∀ r : Fin 3,
          matMul (matMul (matMul (pMat3Inv v) X) (pMat3 v)) (qMat3Inv (some t)) r 0 = yVec v r := by
        intro r
        unfold matMul
        rw [Finset.sum_eq_single 0]
        · rw [hqinv0 0, if_pos rfl, mul_one]; exact hcol r
        · intro k _ hk0; rw [hqinv0 k, if_neg hk0, mul_zero]
        · intro h; exact absurd (Finset.mem_univ 0) h
      change (∑ r : Fin 3, qMat3 (some t) 2 r *
        matMul (matMul (matMul (pMat3Inv v) X) (pMat3 v)) (qMat3Inv (some t)) r 0) = 0 ↔
        yVec v 1 + t * yVec v 2 = 0
      rw [fin3_sum, hmid 0, hmid 1, hmid 2]
      simp only [qMat3, Fin.val_zero, Fin.val_one, Fin.val_two, zero_mul, zero_add, one_mul]
  have hbij : hessLiftCount hPerm3 X = S_tot.card := by
    unfold hessLiftCount
    symm
    refine Finset.card_bij
      (fun x _ => matMul (matMul x.1 (qMat3 x.2.2)) (pMat3Inv x.2.1)) ?_ ?_ ?_
    · rintro ⟨b, ⟨v, m⟩⟩ hx
      simp only [S_tot, S_B, S_V, goodOpt, goodPred, Finset.mem_product, Finset.mem_sigma,
        Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rcases hx with ⟨hb, hv, hm⟩
      rcases hb.1 with ⟨bInv, hb1, hb2⟩
      refine ⟨matMul (matMul (pMat3 v) (qMat3Inv m)) bInv, ?_, ?_, ?_⟩
      · calc matMul (matMul (matMul b (qMat3 m)) (pMat3Inv v))
              (matMul (matMul (pMat3 v) (qMat3Inv m)) bInv)
            = matMul b (matMul (qMat3 m) (matMul (matMul (pMat3Inv v) (pMat3 v))
                (matMul (qMat3Inv m) bInv))) := by simp only [matMul_assoc]
          _ = matMul b (matMul (matMul (qMat3 m) (qMat3Inv m)) bInv) := by
                rw [(pMat3_inv v).2, matMul_id_left]; simp only [matMul_assoc]
          _ = matId := by rw [(qMat3_inv m).1, matMul_id_left, hb1]
      · calc matMul (matMul (matMul (pMat3 v) (qMat3Inv m)) bInv)
              (matMul (matMul b (qMat3 m)) (pMat3Inv v))
            = matMul (pMat3 v) (matMul (qMat3Inv m) (matMul (matMul bInv b)
                (matMul (qMat3 m) (pMat3Inv v)))) := by simp only [matMul_assoc]
          _ = matMul (pMat3 v) (matMul (matMul (qMat3Inv m) (qMat3 m)) (pMat3Inv v)) := by
                rw [hb2, matMul_id_left]; simp only [matMul_assoc]
          _ = matId := by rw [(qMat3_inv m).2, matMul_id_left, (pMat3_inv v).1]
      · have heq : matMul (matMul (matMul (matMul b (qMat3 m)) (pMat3Inv v)) X)
              (matMul (matMul (pMat3 v) (qMat3Inv m)) bInv) =
            matMul (matMul b (matMul (matMul (matMul (qMat3 m) (pMat3Inv v)) X)
              (matMul (pMat3 v) (qMat3Inv m)))) bInv := by
          simp only [matMul_assoc]
        rw [heq]
        exact hess_ad_borel hhP hb hb1 hb2 ((hcond_eq v hv m).mpr hm)
    · -- Injectivity of (b, v, m) ↦ b * Q(m) * P_v⁻¹
      rintro ⟨b₁, ⟨v₁, m₁⟩⟩ hx₁ ⟨b₂, ⟨v₂, m₂⟩⟩ hx₂ heq
      simp only [S_tot, S_B, S_V, goodOpt, goodPred, Finset.mem_product, Finset.mem_sigma,
        Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
      rcases hx₁ with ⟨hb₁, hv₁, _⟩
      rcases hx₂ with ⟨hb₂, hv₂, _⟩
      rcases hb₁.1 with ⟨b₁Inv, hb11, hb12⟩
      rcases hb₂.1 with ⟨b₂Inv, hb21, hb22⟩
      -- Compare inverses' column 0 to deduce v₁ = v₂
      have hInv_eq : matMul (matMul (pMat3 v₁) (qMat3Inv m₁)) b₁Inv =
          matMul (matMul (pMat3 v₂) (qMat3Inv m₂)) b₂Inv := by
        have h1 : matMul (matMul (matMul b₁ (qMat3 m₁)) (pMat3Inv v₁))
            (matMul (matMul (pMat3 v₁) (qMat3Inv m₁)) b₁Inv) = matId := by
          calc _ = matMul b₁ (matMul (qMat3 m₁) (matMul (matMul (pMat3Inv v₁) (pMat3 v₁))
                    (matMul (qMat3Inv m₁) b₁Inv))) := by simp only [matMul_assoc]
            _ = matMul b₁ (matMul (matMul (qMat3 m₁) (qMat3Inv m₁)) b₁Inv) := by
                  rw [(pMat3_inv v₁).2, matMul_id_left]; simp only [matMul_assoc]
            _ = matId := by rw [(qMat3_inv m₁).1, matMul_id_left, hb11]
        have h2 : matMul (matMul (matMul (pMat3 v₂) (qMat3Inv m₂)) b₂Inv)
            (matMul (matMul b₁ (qMat3 m₁)) (pMat3Inv v₁)) = matId := by
          rw [heq]
          calc _ = matMul (pMat3 v₂) (matMul (qMat3Inv m₂) (matMul (matMul b₂Inv b₂)
                    (matMul (qMat3 m₂) (pMat3Inv v₂)))) := by simp only [matMul_assoc]
            _ = matMul (pMat3 v₂) (matMul (matMul (qMat3Inv m₂) (qMat3 m₂)) (pMat3Inv v₂)) := by
                  rw [hb22, matMul_id_left]; simp only [matMul_assoc]
            _ = matId := by rw [(qMat3_inv m₂).2, matMul_id_left, (pMat3_inv v₂).1]
        exact (matInv_unique h1 h2).symm
      have hcol0 : ∀ (b bInv : Fin 3 → Fin 3 → F) (hb : IsBorel b)
          (h1 : matMul b bInv = matId) (h2 : matMul bInv b = matId)
          (v : Fin 3 → F) (hv : IsProjRep v) (m : Option F) (i : Fin 3),
          matMul (matMul (pMat3 v) (qMat3Inv m)) bInv i 0 = v i * bInv 0 0 := by
        intro b bInv hb h1 h2 v hv m i
        have hbInv_up := (isBorel_inv hb h1 h2).2
        unfold matMul
        rw [Finset.sum_eq_single 0]
        · have hq0 : ∀ k : Fin 3, qMat3Inv m k 0 = if k = 0 then 1 else 0 := by
            intro k; cases m <;> rcases fin3_eq k with rfl | rfl | rfl <;> rfl
          rw [Finset.sum_eq_single 0]
          · rw [hq0 0, if_pos rfl, mul_one, pMat3_col0 hv i]
          · intro k _ hk0; rw [hq0 k, if_neg hk0, mul_zero]
          · intro h; exact absurd (Finset.mem_univ 0) h
        · intro k _ hk0
          have hgt : (0 : Fin 3) < k := by rcases fin3_eq k with rfl | rfl | rfl <;> first | exact absurd rfl hk0 | decide
          rw [hbInv_up k 0 hgt, mul_zero]
        · intro h; exact absurd (Finset.mem_univ 0) h
      have hv_scale : ∀ i : Fin 3, v₁ i * b₁Inv 0 0 = v₂ i * b₂Inv 0 0 := by
        intro i
        have := congrFun (congrFun hInv_eq i) 0
        rw [hcol0 b₁ b₁Inv hb₁ hb11 hb12 v₁ hv₁ m₁ i,
            hcol0 b₂ b₂Inv hb₂ hb21 hb22 v₂ hv₂ m₂ i] at this
        exact this
      have hb10_ne : b₁Inv 0 0 ≠ 0 := (isBorel_inv_upper (isBorel_inv hb₁ hb11 hb12).2 hb11).1 0
      have hb20_ne : b₂Inv 0 0 ≠ 0 := (isBorel_inv_upper (isBorel_inv hb₂ hb21 hb22).2 hb21).1 0
      have hv_eq : v₁ = v₂ := by
        rcases hv₁ with ⟨k₁, hk₁, hlt₁⟩
        rcases hv₂ with ⟨k₂, hk₂, hlt₂⟩
        have hk_eq : k₁ = k₂ := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hs := hv_scale k₁
            rw [hk₁, one_mul, hlt₂ k₁ hlt, zero_mul] at hs
            exact hb10_ne hs
          · have hs := hv_scale k₂
            rw [hk₂, one_mul, hlt₁ k₂ hgt, zero_mul] at hs
            exact hb20_ne hs.symm
        subst hk_eq
        have hsc : b₁Inv 0 0 = b₂Inv 0 0 := by
          have hs := hv_scale k₁
          rw [hk₁, hk₂, one_mul, one_mul] at hs; exact hs
        funext i
        have hs := hv_scale i
        rw [hsc] at hs
        exact my_mul_eq_zero_left hb20_ne (by rw [sub_mul, hs, sub_self]) |> sub_eq_zero.mp
      subst hv_eq
      -- Cancel P_v⁻¹ on the right: b₁ Q(m₁) = b₂ Q(m₂)
      have hq_eq : matMul b₁ (qMat3 m₁) = matMul b₂ (qMat3 m₂) := by
        calc matMul b₁ (qMat3 m₁)
            = matMul (matMul (matMul b₁ (qMat3 m₁)) (pMat3Inv v₁)) (pMat3 v₁) := by
                rw [matMul_assoc, (pMat3_inv v₁).2, matMul_id_right]
          _ = matMul (matMul (matMul b₂ (qMat3 m₂)) (pMat3Inv v₁)) (pMat3 v₁) := by rw [heq]
          _ = matMul b₂ (qMat3 m₂) := by
                rw [matMul_assoc, (pMat3_inv v₁).2, matMul_id_right]
      have hb1_22 : b₁ 2 2 ≠ 0 := (isBorel_inv_upper hb₁.2 hb12).1 2
      have hb2_22 : b₂ 2 2 ≠ 0 := (isBorel_inv_upper hb₂.2 hb22).1 2
      have hrow2 : ∀ (b : Fin 3 → Fin 3 → F) (hb : IsBorel b) (m : Option F) (j : Fin 3),
          matMul b (qMat3 m) 2 j = b 2 2 * qMat3 m 2 j := by
        intro b hb m j
        unfold matMul
        rw [Finset.sum_eq_single 2]
        · intro k _ hk2
          have hlt : k < (2 : Fin 3) := by rcases fin3_eq k with rfl | rfl | rfl <;> first | exact absurd rfl hk2 | decide
          rw [hb.2 2 k hlt, zero_mul]
        · intro h; exact absurd (Finset.mem_univ 2) h
      have hm_eq : m₁ = m₂ := by
        cases m₁ with
        | none =>
          cases m₂ with
          | none => rfl
          | some t₂ =>
            have h21 := congrFun (congrFun hq_eq 2) 1
            rw [hrow2 b₁ hb₁ none 1, hrow2 b₂ hb₂ (some t₂) 1] at h21
            simp only [qMat3, matId, Fin.val_one, Fin.val_two, if_neg (by decide : (2 : Fin 3) ≠ 1), mul_zero, mul_one] at h21
            exact absurd h21.symm hb2_22
        | some t₁ =>
          cases m₂ with
          | none =>
            have h21 := congrFun (congrFun hq_eq 2) 1
            rw [hrow2 b₁ hb₁ (some t₁) 1, hrow2 b₂ hb₂ none 1] at h21
            simp only [qMat3, matId, Fin.val_one, Fin.val_two, if_neg (by decide : (2 : Fin 3) ≠ 1), mul_zero, mul_one] at h21
            exact absurd h21 hb1_22
          | some t₂ =>
            have h21 := congrFun (congrFun hq_eq 2) 1
            have h22 := congrFun (congrFun hq_eq 2) 2
            rw [hrow2 b₁ hb₁ (some t₁) 1, hrow2 b₂ hb₂ (some t₂) 1] at h21
            rw [hrow2 b₁ hb₁ (some t₁) 2, hrow2 b₂ hb₂ (some t₂) 2] at h22
            simp only [qMat3, Fin.val_one, Fin.val_two, mul_one] at h21 h22
            rw [h21] at h22
            exact congrArg some (my_mul_left_cancel hb2_22 h22)
      subst hm_eq
      have hb_eq : b₁ = b₂ := by
        calc b₁ = matMul (matMul b₁ (qMat3 m₁)) (qMat3Inv m₁) := by
                rw [matMul_assoc, (qMat3_inv m₁).1, matMul_id_right]
          _ = matMul (matMul b₂ (qMat3 m₁)) (qMat3Inv m₁) := by rw [hq_eq]
          _ = b₂ := by rw [matMul_assoc, (qMat3_inv m₁).1, matMul_id_right]
      subst hb_eq; rfl
    · -- Surjectivity: decompose any g ∈ GL_3(F) with g X g⁻¹ ∈ 𝔥_perm into (b, v, m)
      intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
      rcases hg with ⟨gInv, hg1, hg2, hH⟩
      -- Column 0 of gInv is nonzero
      have hne0 : gInv 0 0 ≠ 0 ∨ gInv 1 0 ≠ 0 ∨ gInv 2 0 ≠ 0 := by
        by_contra hall
        push Not at hall
        have h00 := congrFun (congrFun hg1 0) 0
        unfold matMul matId at h00
        rw [if_pos rfl, fin3_sum, hall.1, hall.2.1, hall.2.2] at h00
        simp only [mul_zero, add_zero] at h00
        exact my_zero_ne_one h00
      -- Normalize column 0 of gInv to a canonical projective rep v
      obtain ⟨v, hv, c, hc, hgv⟩ :
          ∃ (v : Fin 3 → F), IsProjRep v ∧ ∃ c : F, c ≠ 0 ∧ ∀ i : Fin 3, gInv i 0 = c * v i := by
        by_cases h0 : gInv 0 0 ≠ 0
        · refine ⟨fun i => (gInv 0 0)⁻¹ * gInv i 0, ⟨0, my_inv_mul_cancel h0, fun j hj => by omega⟩,
            gInv 0 0, h0, fun i => by rw [← mul_assoc, mul_inv_cancel₀ h0, one_mul]⟩
        · have h0z : gInv 0 0 = 0 := not_not.mp h0
          by_cases h1 : gInv 1 0 ≠ 0
          · refine ⟨fun i => (gInv 1 0)⁻¹ * gInv i 0,
              ⟨1, my_inv_mul_cancel h1, fun j hj => by
                rcases fin3_eq j with rfl | rfl | rfl
                · simp [h0z]
                · omega
                · omega⟩,
              gInv 1 0, h1, fun i => by rw [← mul_assoc, mul_inv_cancel₀ h1, one_mul]⟩
          · have h1z : gInv 1 0 = 0 := not_not.mp h1
            have h2 : gInv 2 0 ≠ 0 := by
              rcases hne0 with h | h | h
              · exact absurd h0z h
              · exact absurd h1z h
              · exact h
            refine ⟨fun i => (gInv 2 0)⁻¹ * gInv i 0,
              ⟨2, my_inv_mul_cancel h2, fun j hj => by
                rcases fin3_eq j with rfl | rfl | rfl
                · simp [h0z]
                · simp [h1z]
                · omega⟩,
              gInv 2 0, h2, fun i => by rw [← mul_assoc, mul_inv_cancel₀ h2, one_mul]⟩
      set M := matMul g (pMat3 v)
      have hM_col0 : M 1 0 = 0 ∧ M 2 0 = 0 := by
        have hMi : ∀ i : Fin 3, M i 0 = c⁻¹ * matId i 0 := by
          intro i
          dsimp only [M]; unfold matMul
          have h1 : ∑ k : Fin 3, g i k * pMat3 v k 0 =
              c⁻¹ * ∑ k : Fin 3, g i k * gInv k 0 := by
            rw [my_mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [pMat3_col0 hv k, hgv k, ← mul_assoc, mul_comm c⁻¹ (g i k), mul_assoc,
                ← mul_assoc c⁻¹ c, my_inv_mul_cancel hc, one_mul]
          rw [h1]
          have h2 : ∑ k : Fin 3, g i k * gInv k 0 = matId i 0 := congrFun (congrFun hg1 i) 0
          rw [h2]
        exact ⟨by rw [hMi 1]; simp [matId], by rw [hMi 2]; simp [matId]⟩
      let m : Option F := if M 2 1 = 0 then none else some ((M 2 1)⁻¹ * M 2 2)
      let b : Fin 3 → Fin 3 → F := matMul M (qMat3Inv m)
      have hb_gl : IsGL b := isGL_mul (isGL_mul ⟨gInv, hg1, hg2⟩ ⟨pMat3Inv v, (pMat3_inv v).1, (pMat3_inv v).2⟩)
        ⟨qMat3 m, (qMat3_inv m).2, (qMat3_inv m).1⟩
      have hb_up : ∀ i j : Fin 3, j < i → b i j = 0 := by
        intro i j hji
        by_cases h21 : M 2 1 = 0
        · have hm_eq : m = none := if_pos h21
          have hb_eq : b = M := by dsimp only [b]; rw [hm_eq, qMat3Inv, matMul_id_right]
          rw [hb_eq]
          rcases fin3_eq i with rfl | rfl | rfl <;> rcases fin3_eq j with rfl | rfl | rfl <;> try (simp at hji)
          · exact hM_col0.1
          · exact hM_col0.2
          · exact h21
        · have hm_eq : m = some ((M 2 1)⁻¹ * M 2 2) := if_neg h21
          dsimp only [b]; rw [hm_eq]; unfold matMul
          rcases fin3_eq i with rfl | rfl | rfl <;> rcases fin3_eq j with rfl | rfl | rfl <;> try (simp at hji)
          · simp [fin3_sum, qMat3Inv, hM_col0.1]
          · simp [fin3_sum, qMat3Inv, hM_col0.2]
          · simp only [fin3_sum, qMat3Inv, Fin.val_zero, Fin.val_one, Fin.val_two, hM_col0.2, zero_mul, zero_add, mul_one, mul_neg]
            rw [← mul_assoc, mul_inv_cancel₀ h21, one_mul, neg_add_cancel]
      have hb : IsBorel b := ⟨hb_gl, hb_up⟩
      have hfac : matMul (matMul b (qMat3 m)) (pMat3Inv v) = g := by
        dsimp only [b, M]
        calc matMul (matMul (matMul (matMul g (pMat3 v)) (qMat3Inv m)) (qMat3 m)) (pMat3Inv v)
            = matMul g (matMul (pMat3 v) (matMul (matMul (qMat3Inv m) (qMat3 m)) (pMat3Inv v))) := by
                simp only [matMul_assoc]
          _ = g := by rw [(qMat3_inv m).2, matMul_id_left, (pMat3_inv v).1, matMul_id_right]
      rcases hb.1 with ⟨bInv, hb1, hb2⟩
      have hbInv : IsBorel bInv := isBorel_inv hb hb1 hb2
      have hH_qm : InHessenberg hPerm3 (matMul (matMul (matMul (qMat3 m) (pMat3Inv v)) X)
            (matMul (pMat3 v) (qMat3Inv m))) := by
        have hstep : matMul (matMul (matMul (qMat3 m) (pMat3Inv v)) X)
              (matMul (pMat3 v) (qMat3Inv m)) =
            matMul (matMul bInv (matMul (matMul g X) gInv)) b := by
          have hgInv_eq : gInv = matMul (matMul (pMat3 v) (qMat3Inv m)) bInv := by
            symm; apply matInv_unique hg1
            rw [← hfac]
            calc matMul (matMul (matMul (pMat3 v) (qMat3Inv m)) bInv)
                  (matMul (matMul b (qMat3 m)) (pMat3Inv v))
                = matMul (pMat3 v) (matMul (qMat3Inv m) (matMul (matMul bInv b)
                    (matMul (qMat3 m) (pMat3Inv v)))) := by simp only [matMul_assoc]
              _ = matId := by
                    rw [hb2, matMul_id_left, ← matMul_assoc (qMat3Inv m), (qMat3_inv m).2,
                        matMul_id_left, (pMat3_inv v).1]
          rw [← hfac, hgInv_eq]
          calc matMul (matMul (matMul (qMat3 m) (pMat3Inv v)) X) (matMul (pMat3 v) (qMat3Inv m))
              = matMul (matMul bInv b) (matMul (matMul (matMul (qMat3 m) (pMat3Inv v)) X)
                  (matMul (matMul (pMat3 v) (qMat3Inv m)) (matMul bInv b))) := by
                    rw [hb2, matMul_id_left, matMul_id_right]
            _ = _ := by simp only [matMul_assoc]
        rw [hstep]
        exact hess_ad_borel hhP hbInv hb2 hb1 hH
      refine ⟨(b, ⟨v, m⟩), ?_, hfac⟩
      simp only [S_tot, S_B, S_V, goodOpt, goodPred, Finset.mem_product, Finset.mem_sigma,
        Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hb, hv, (hcond_eq v hv m).mp hH_qm⟩
  -- Compute S_tot.card = borelCard F 3 * ((q^2 + q + 1) + q * eigenlineCount X)
  rw [hbij]
  dsimp only [S_tot, S_B]
  rw [Finset.card_product, Finset.card_sigma]
  change borelCard F 3 * ∑ v ∈ S_V, (goodOpt v).card =
    borelCard F 3 * (q ^ 2 + q + 1 + q * eigenlineCount X)
  congr 1
  have heig_iff : ∀ v ∈ S_V,
      (yVec v 1 = 0 ∧ yVec v 2 = 0) ↔
      (∃ lam : F, ∀ i : Fin 3, (∑ j : Fin 3, X i j * v j) = lam * v i) := by
    intro v hv
    simp only [S_V, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    constructor
    · rintro ⟨hy1, hy2⟩
      refine ⟨yVec v 0, fun i => ?_⟩
      have hrec : ∑ k : Fin 3, pMat3 v i k * yVec v k = ∑ r : Fin 3, X i r * v r := by
        dsimp only [yVec]
        rw [Finset.sum_congr rfl fun k _ => my_mul_sum Finset.univ _ _]
        rw [Finset.sum_comm]
        have h2 : ∑ j : Fin 3, ∑ k : Fin 3, pMat3 v i k * (pMat3Inv v k j * ∑ r : Fin 3, X j r * v r) =
            ∑ j : Fin 3, (∑ k : Fin 3, pMat3 v i k * pMat3Inv v k j) * (∑ r : Fin 3, X j r * v r) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [my_sum_mul]
          refine Finset.sum_congr rfl fun k _ => (mul_assoc _ _ _).symm
        rw [h2]
        rw [Finset.sum_eq_single i]
        · have hi := congrFun (congrFun (pMat3_inv v).1 i) i
          unfold matMul matId at hi; rw [if_pos rfl] at hi
          rw [hi, one_mul]
        · intro j _ hji
          have hij := congrFun (congrFun (pMat3_inv v).1 i) j
          unfold matMul matId at hij; rw [if_neg (Ne.symm hji)] at hij
          rw [hij, zero_mul]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [← hrec, fin3_sum, hy1, hy2, mul_zero, mul_zero, add_zero, add_zero,
          pMat3_col0 hv i, mul_comm]
    · rintro ⟨lam, hlam⟩
      have hyk : ∀ k : Fin 3, yVec v k = lam * matId k 0 := by
        intro k
        dsimp only [yVec]
        have h1 : ∑ j : Fin 3, pMat3Inv v k j * ∑ r : Fin 3, X j r * v r =
            lam * ∑ j : Fin 3, pMat3Inv v k j * pMat3 v j 0 := by
          rw [my_mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hlam j, pMat3_col0 hv j, ← mul_assoc, mul_comm (pMat3Inv v k j) lam, mul_assoc]
        rw [h1]
        have h2 := congrFun (congrFun (pMat3_inv v).2 k) 0
        unfold matMul at h2
        rw [h2]
      exact ⟨by rw [hyk 1]; simp [matId], by rw [hyk 2]; simp [matId]⟩
  have hopt_card : ∀ v ∈ S_V, (goodOpt v).card =
      1 + if (∃ lam : F, ∀ i : Fin 3, (∑ j : Fin 3, X i j * v j) = lam * v i) then q else 0 := by
    intro v hv
    by_cases he : ∃ lam : F, ∀ i : Fin 3, (∑ j : Fin 3, X i j * v j) = lam * v i
    · rw [if_pos he]
      obtain ⟨hy1, hy2⟩ := (heig_iff v hv).mpr he
      have hall : goodOpt v = Finset.univ := by
        ext m; cases m <;> simp [goodOpt, goodPred, hy1, hy2]
      rw [hall, Finset.card_univ, Fintype.card_option]
      omega
    · rw [if_neg he]
      have hnot : ¬ (yVec v 1 = 0 ∧ yVec v 2 = 0) := fun h => he ((heig_iff v hv).mp h)
      by_cases hy2 : yVec v 2 = 0
      · have hy1 : yVec v 1 ≠ 0 := fun h1 => hnot ⟨h1, hy2⟩
        have hsing : goodOpt v = {none} := by
          ext m; cases m with
          | none => simp [goodOpt, goodPred, hy2]
          | some t => simp [goodOpt, goodPred, hy2, hy1]
        rw [hsing, Finset.card_singleton]
      · have hsing : goodOpt v = {some (-(yVec v 1 * (yVec v 2)⁻¹))} := by
          ext m; cases m with
          | none => simp [goodOpt, goodPred, hy2]
          | some t =>
            simp only [goodOpt, goodPred, Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton,
              Option.some.injEq, true_and]
            constructor
            · intro hsum
              have h1 := eq_neg_of_add_eq_zero_right hsum
              have h2 := congrArg (fun z => z * (yVec v 2)⁻¹) h1
              simp only [mul_assoc, mul_inv_cancel₀ hy2, mul_one, neg_mul] at h2
              exact h2
            · intro ht; subst ht
              rw [neg_mul, mul_assoc, my_inv_mul_cancel hy2, mul_one, add_neg_cancel]
        rw [hsing, Finset.card_singleton]
  rw [Finset.sum_congr rfl hopt_card, Finset.sum_add_distrib, Finset.sum_const,
      nat_smul_eq_mul, mul_one, projRep3_card F]
  congr 1
  have hsum_eig : ∑ v ∈ S_V,
      (if (∃ lam : F, ∀ i : Fin 3, (∑ j : Fin 3, X i j * v j) = lam * v i) then q else 0) =
      q * eigenlineCount X := by
    rw [← Finset.sum_filter, Finset.sum_const, nat_smul_eq_mul, mul_comm]
    congr 1
    unfold eigenlineCount
    congr 1
    ext v
    simp [S_V, Finset.mem_filter]
  exact hsum_eig

private lemma perm3_three_types (F : Type 0) [Field F] [Fintype F] [DecidableEq F] :
    let q := Fintype.card F
    (∀ (lam : Fin 3 → F), Function.Injective lam →
      hessLiftCount hPerm3 (fun i j => if i = j then lam i else 0) =
        borelCard F 3 * (q ^ 2 + 4 * q + 1)) ∧
    (∀ (a b c : F), (∀ t : F, t ^ 2 + b * t + c ≠ 0) →
      let X : Fin 3 → Fin 3 → F := fun i j =>
        match i.val, j.val with
        | 0, 0 => a
        | 1, 2 => -c
        | 2, 1 => 1
        | 2, 2 => -b
        | _, _ => 0
      hessLiftCount hPerm3 X = borelCard F 3 * (q ^ 2 + 2 * q + 1)) ∧
    (∀ (b c d : F), (∀ t : F, t ^ 3 + b * t ^ 2 + c * t + d ≠ 0) →
      let X : Fin 3 → Fin 3 → F := fun i j =>
        match i.val, j.val with
        | 0, 2 => -d
        | 1, 0 => 1
        | 1, 2 => -c
        | 2, 1 => 1
        | 2, 2 => -b
        | _, _ => 0
      hessLiftCount hPerm3 X = borelCard F 3 * (q ^ 2 + q + 1)) := by
  intro q
  refine ⟨?_, ?_, ?_⟩
  · -- (4a) Split: diagonal with 3 distinct eigenvalues -> eigenlineCount = 3
    intro lam hlam
    let X : Fin 3 → Fin 3 → F := fun i j => if i = j then lam i else 0
    have heig : eigenlineCount X = 3 := by
      unfold eigenlineCount
      let e : Fin 3 → (Fin 3 → F) := fun k i => if i = k then 1 else 0
      have hset : Finset.univ.filter (fun v : Fin 3 → F =>
          IsProjRep v ∧ ∃ μ : F, ∀ i : Fin 3, (∑ j : Fin 3, X i j * v j) = μ * v i) =
          {e 0, e 1, e 2} := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
          true_and]
        constructor
        · rintro ⟨⟨k, hk, _⟩, μ, hμ⟩
          have hrow : ∀ i : Fin 3, lam i * v i = μ * v i := by
            intro i
            have hi := hμ i
            have hsum : ∑ j : Fin 3, X i j * v j = lam i * v i := by
              rw [Finset.sum_eq_single i]
              · simp [X]
              · intro j _ hji; simp [X, Ne.symm hji]
              · intro h; exact absurd (Finset.mem_univ i) h
            rwa [hsum] at hi
          have hμ_eq : lam k = μ := by
            have := hrow k; rw [hk, mul_one, mul_one] at this; exact this
          have hv_eq : v = e k := by
            funext i
            by_cases hik : i = k
            · subst hik; simp [e, hk]
            · simp only [e, if_neg hik]
              have h1 := hrow i
              rw [← hμ_eq] at h1
              have hne : lam i - lam k ≠ 0 := sub_ne_zero.mpr (fun he => hik (hlam he))
              have hsub : (lam i - lam k) * v i = 0 := by rw [sub_mul, h1, sub_self]
              exact my_mul_left_cancel hne (by rw [hsub, mul_zero])
          rcases fin3_eq k with rfl | rfl | rfl
          · exact Or.inl hv_eq
          · exact Or.inr (Or.inl hv_eq)
          · exact Or.inr (Or.inr hv_eq)
        · rintro (rfl | rfl | rfl)
          · refine ⟨⟨0, rfl, fun j hj => by omega⟩, lam 0, fun i => ?_⟩
            rcases fin3_eq i with rfl | rfl | rfl <;> simp [X, e]
          · refine ⟨⟨1, rfl, fun j hj => by rcases fin3_eq j with rfl | rfl | rfl <;> first | rfl | omega⟩, lam 1, fun i => ?_⟩
            rcases fin3_eq i with rfl | rfl | rfl <;> simp [X, e]
          · refine ⟨⟨2, rfl, fun j hj => by rcases fin3_eq j with rfl | rfl | rfl <;> first | rfl | omega⟩, lam 2, fun i => ?_⟩
            rcases fin3_eq i with rfl | rfl | rfl <;> simp [X, e]
      have h01 : e 0 ≠ e 1 := fun h => my_zero_ne_one (by simpa [e] using (congrFun h 0).symm)
      have h02 : e 0 ≠ e 2 := fun h => my_zero_ne_one (by simpa [e] using (congrFun h 0).symm)
      have h12 : e 1 ≠ e 2 := fun h => my_zero_ne_one (by simpa [e] using (congrFun h 1).symm)
      rw [hset, Finset.card_insert_of_notMem (by simp [h01, h02]),
          Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
    rw [perm3_hess_count F X, heig]
    dsimp only [q]; congr 1; omega
  · -- (4b) Partially split: eigenlineCount = 1
    intro a b c hirr X
    have heig : eigenlineCount X = 1 := by
      unfold eigenlineCount
      let e0 : Fin 3 → F := fun i => if i = 0 then 1 else 0
      have hset : Finset.univ.filter (fun v : Fin 3 → F =>
          IsProjRep v ∧ ∃ μ : F, ∀ i : Fin 3, (∑ j : Fin 3, X i j * v j) = μ * v i) = {e0} := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, true_and]
        constructor
        · rintro ⟨⟨k, hk, hlt⟩, μ, hμ⟩
          have he1 := hμ 1; have he2 := hμ 2
          simp only [fin3_sum, X, Fin.val_zero, Fin.val_one, Fin.val_two, zero_mul, zero_add, add_zero, one_mul] at he1 he2
          have hv1 : v 1 = (μ + b) * v 2 := by
            rw [add_mul]
            have h1 : v 1 + (-b) * v 2 = μ * v 2 := he2
            rw [neg_mul, ← sub_eq_add_neg] at h1
            exact eq_add_of_sub_eq h1
          have hquad : (μ ^ 2 + b * μ + c) * v 2 = 0 := by
            rw [hv1] at he1
            have h1 : μ * ((μ + b) * v 2) + c * v 2 = 0 := by
              rw [← he1, neg_mul, neg_add_cancel]
            have h2 : μ * ((μ + b) * v 2) + c * v 2 = (μ ^ 2 + b * μ + c) * v 2 := by
              rw [sq, add_mul, add_mul, add_mul, mul_add, ← mul_assoc, ← mul_assoc, mul_comm μ b]
            rw [← h2]; exact h1
          have hv2 : v 2 = 0 :=
            my_mul_left_cancel (hirr μ) (by rw [hquad, mul_zero])
          have hv1z : v 1 = 0 := by rw [hv1, hv2, mul_zero]
          have hv0 : v 0 = 1 := by
            rcases fin3_eq k with rfl | rfl | rfl
            · exact hk
            · rw [hv1z] at hk; exact absurd hk my_zero_ne_one
            · rw [hv2] at hk; exact absurd hk my_zero_ne_one
          funext i; rcases fin3_eq i with rfl | rfl | rfl <;> simp [e0, hv0, hv1z, hv2]
        · rintro rfl
          refine ⟨⟨0, rfl, fun j hj => by omega⟩, a, fun i => ?_⟩
          rcases fin3_eq i with rfl | rfl | rfl <;> simp [X, e0]
      rw [hset, Finset.card_singleton]
    rw [perm3_hess_count F X, heig]
    dsimp only [q]; congr 1; omega
  · -- (4c) Elliptic / non-split: eigenlineCount = 0
    intro b c d hirr X
    have heig : eigenlineCount X = 0 := by
      unfold eigenlineCount
      have hset : Finset.univ.filter (fun v : Fin 3 → F =>
          IsProjRep v ∧ ∃ μ : F, ∀ i : Fin 3, (∑ j : Fin 3, X i j * v j) = μ * v i) = ∅ := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, Finset.notMem_empty, true_and, iff_false]
        rintro ⟨⟨k, hk, _⟩, μ, hμ⟩
        have he0 := hμ 0; have he1 := hμ 1; have he2 := hμ 2
        simp only [fin3_sum, X, Fin.val_zero, Fin.val_one, Fin.val_two, zero_mul, zero_add, add_zero, one_mul] at he0 he1 he2
        have hv1 : v 1 = (μ + b) * v 2 := by
          rw [add_mul]
          have h1 : v 1 + (-b) * v 2 = μ * v 2 := he2
          rw [neg_mul, ← sub_eq_add_neg] at h1
          exact eq_add_of_sub_eq h1
        have hv0 : v 0 = (μ ^ 2 + b * μ + c) * v 2 := by
          have h1 : v 0 + (-c) * v 2 = μ * v 1 := he1
          rw [neg_mul, ← sub_eq_add_neg] at h1
          have h2 := eq_add_of_sub_eq h1
          rw [h2, hv1, sq, add_mul, add_mul, add_mul, mul_add, ← mul_assoc, ← mul_assoc, mul_comm μ b]
        have hcub : (μ ^ 3 + b * μ ^ 2 + c * μ + d) * v 2 = 0 := by
          rw [hv0] at he0
          have h1 : μ * ((μ ^ 2 + b * μ + c) * v 2) + d * v 2 = 0 := by
            rw [← he0, neg_mul, neg_add_cancel]
          have h2 : μ * ((μ ^ 2 + b * μ + c) * v 2) + d * v 2 =
              (μ ^ 3 + b * μ ^ 2 + c * μ + d) * v 2 := by
            have h3 : μ ^ 3 = μ * μ ^ 2 := by rw [pow_succ']
            rw [h3, add_mul, add_mul, add_mul, add_mul, add_mul, mul_add, mul_add,
                ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc,
                mul_comm μ b, mul_assoc b μ μ, ← sq, mul_comm μ c]
          rw [← h2]; exact h1
        have hv2 : v 2 = 0 := my_mul_left_cancel (hirr μ) (by rw [hcub, mul_zero])
        have hv1z : v 1 = 0 := by rw [hv1, hv2, mul_zero]
        have hv0z : v 0 = 0 := by rw [hv0, hv2, mul_zero]
        rcases fin3_eq k with rfl | rfl | rfl
        · rw [hv0z] at hk; exact my_zero_ne_one hk
        · rw [hv1z] at hk; exact my_zero_ne_one hk
        · rw [hv2] at hk; exact my_zero_ne_one hk
      rw [hset, Finset.card_empty]
    rw [perm3_hess_count F X, heig]; simp only [q, Nat.mul_zero, Nat.add_zero]

/-! ### Final Assembly -/

private lemma main_proof : type_of% @OMA.S_mo_196537.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro F _ _ _ n h hh
    refine ⟨fun b bInv A hb h1 h2 hA => hess_ad_borel hh hb h1 h2 hA,
      borelCard_pos F n,
      fun X p pInv hp1 hp2 => hessLiftCount_conj h X p pInv hp1 hp2⟩
  · exact split_tymoczko
  · intro F _ _ _ X
    refine ⟨hess2_full F X, hess2_borel F X, fun hno => ?_⟩
    rw [hess2_borel F X]
    have hz : eigenlineCount X = 0 := by
      unfold eigenlineCount
      have : Finset.univ.filter (fun v : Fin 2 → F =>
          IsProjRep v ∧ ∃ lam : F, ∀ i : Fin 2, (∑ j : Fin 2, X i j * v j) = lam * v i) = ∅ := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, Finset.notMem_empty, true_and, iff_false]
        rintro ⟨hv, he⟩; exact hno v hv he
      rw [this, Finset.card_empty]
    rw [hz, Nat.mul_zero]
  · exact perm3_hess_count
  · exact perm3_three_types

end OMA.P_mo_196537

theorem OMA.solution : type_of% @OMA.S_mo_196537.main :=
  OMA.P_mo_196537.main_proof
