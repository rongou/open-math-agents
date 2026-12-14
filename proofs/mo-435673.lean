import OMAStatements.S_mo_435673

open scoped TensorProduct

namespace OMA.S_mo_435673

/-! ## Section 1: Core algebraic identities on `TenPow` -/

section TenPowIdentities

variable {R : Type*} [CommRing R] {S : Type*} [Ring S] [Algebra R S]

private lemma smulLeft_zero (a s : S) : smulLeft R S a (n := 0) s = a * s := rfl

private lemma smulLeft_succ (a : S) {n : ℕ} (x : TenPow R S n) (s : S) :
    smulLeft R S a (n := n + 1) (x ⊗ₜ[R] s) = smulLeft R S a x ⊗ₜ[R] s := rfl

private lemma smulRight_zero (b s : S) : smulRight R S b (n := 0) s = s * b := rfl

private lemma smulRight_succ (b : S) {n : ℕ} (x : TenPow R S n) (s : S) :
    smulRight R S b (n := n + 1) (x ⊗ₜ[R] s) = x ⊗ₜ[R] (s * b) := rfl

private lemma mulLast_tmul {n : ℕ} (x : TenPow R S n) (s : S) :
    mulLast R S (n := n) (x ⊗ₜ[R] s) = smulRight R S s x := by
  change TensorProduct.lift _ (x ⊗ₜ[R] s) = smulRight R S s x
  rw [TensorProduct.lift.tmul]
  rfl

private lemma mulSlot_last {n : ℕ} :
    mulSlot R S (n := n) (Fin.last n) = mulLast R S (n := n) := by
  cases n with
  | zero => rfl
  | succ m =>
      change Fin.lastCases (mulLast R S) (fun j => TensorProduct.map (mulSlot R S j) LinearMap.id)
        (Fin.last (m + 1)) = mulLast R S
      exact Fin.lastCases_last

private lemma mulSlot_castSucc {n : ℕ} (j : Fin (n + 1)) :
    mulSlot R S (n := n + 1) j.castSucc = TensorProduct.map (mulSlot R S j) LinearMap.id := by
  change Fin.lastCases (motive := fun _ => TenPow R S (n + 2) →ₗ[R] TenPow R S (n + 1))
    (mulLast R S) (fun j => TensorProduct.map (mulSlot R S j) LinearMap.id) j.castSucc = _
  exact Fin.lastCases_castSucc j

private lemma insOneAfter_last {m : ℕ} (x : TenPow R S m) :
    insOneAfter R S (m := m) (Fin.last m) x = x ⊗ₜ[R] (1 : S) := by
  cases m with
  | zero => rfl
  | succ k =>
      have h : insOneAfter R S (m := k + 1) (Fin.last (k + 1)) =
          (TensorProduct.mk R (TenPow R S (k + 1)) S).flip 1 := Fin.lastCases_last
      rw [h]; rfl

private lemma insOneAfter_castSucc {m : ℕ} (q : Fin (m + 1)) :
    insOneAfter R S (m := m + 1) q.castSucc =
      TensorProduct.map (insOneAfter R S q) LinearMap.id := by
  change Fin.lastCases (motive := fun _ => TenPow R S (m + 1) →ₗ[R] TenPow R S (m + 2))
    ((TensorProduct.mk R (TenPow R S (m + 1)) S).flip 1)
    (fun q => TensorProduct.map (insOneAfter R S q) LinearMap.id) q.castSucc = _
  exact Fin.lastCases_castSucc q

private lemma smulLeft_comp_smulRight (a b : S) :
    ∀ {n : ℕ}, (smulLeft R S a (n := n)).comp (smulRight R S b (n := n)) =
      (smulRight R S b (n := n)).comp (smulLeft R S a (n := n))
  | 0 => by ext s; exact (mul_assoc a s b).symm
  | n + 1 => by
      apply TensorProduct.ext'
      intro x s
      rfl

private lemma smulRight_comp_smulRight (b₁ b₂ : S) :
    ∀ {n : ℕ}, (smulRight R S b₂ (n := n)).comp (smulRight R S b₁ (n := n)) =
      smulRight R S (b₁ * b₂) (n := n)
  | 0 => by
      ext (s : S)
      exact mul_assoc s b₁ b₂
  | n + 1 => by
      apply TensorProduct.ext'
      intro x s
      change x ⊗ₜ[R] ((s * b₁) * b₂) = x ⊗ₜ[R] (s * (b₁ * b₂))
      rw [mul_assoc]

private lemma smulRight_one : ∀ {n : ℕ}, smulRight R S (1 : S) (n := n) = LinearMap.id
  | 0 => by
      ext (s : S)
      exact mul_one s
  | n + 1 => by
      apply TensorProduct.ext'
      intro x s
      change x ⊗ₜ[R] (s * 1) = x ⊗ₜ[R] s
      rw [mul_one]

private lemma smulLeft_comp_mulLast (a : S) {n : ℕ} :
    (smulLeft R S a (n := n)).comp (mulLast R S (n := n)) =
      (mulLast R S (n := n)).comp (smulLeft R S a (n := n + 1)) := by
  apply TensorProduct.ext'
  intro x s
  change smulLeft R S a (mulLast R S (x ⊗ₜ[R] s)) = mulLast R S (smulLeft R S a x ⊗ₜ[R] s)
  rw [mulLast_tmul, mulLast_tmul]
  exact LinearMap.congr_fun (smulLeft_comp_smulRight (R := R) a s (n := n)) x

private lemma smulRight_comp_mulLast (b : S) {n : ℕ} :
    (smulRight R S b (n := n)).comp (mulLast R S (n := n)) =
      (mulLast R S (n := n)).comp (smulRight R S b (n := n + 1)) := by
  apply TensorProduct.ext'
  intro x s
  change smulRight R S b (mulLast R S (x ⊗ₜ[R] s)) = mulLast R S (x ⊗ₜ[R] (s * b))
  rw [mulLast_tmul, mulLast_tmul]
  exact LinearMap.congr_fun (smulRight_comp_smulRight (R := R) s b (n := n)) x

private lemma smulLeft_comp_mulSlot (a : S) :
    ∀ {n : ℕ} (k : Fin (n + 1)),
      (smulLeft R S a (n := n)).comp (mulSlot R S k) =
        (mulSlot R S k).comp (smulLeft R S a (n := n + 1))
  | 0, k => by
      obtain rfl : k = 0 := Fin.eq_zero k
      change (smulLeft R S a).comp (mulSlot R S (Fin.last 0)) =
        (mulSlot R S (Fin.last 0)).comp (smulLeft R S a)
      rw [mulSlot_last]; exact smulLeft_comp_mulLast a
  | n + 1, k => by
      refine Fin.lastCases ?_ ?_ k
      · rw [mulSlot_last]; exact smulLeft_comp_mulLast a
      · intro j
        rw [mulSlot_castSucc]
        apply TensorProduct.ext'
        intro x s
        change smulLeft R S a (mulSlot R S j x) ⊗ₜ[R] s =
          mulSlot R S j (smulLeft R S a x) ⊗ₜ[R] s
        congr 1
        exact LinearMap.congr_fun (smulLeft_comp_mulSlot a j) x

private lemma smulRight_comp_mulSlot (b : S) :
    ∀ {n : ℕ} (k : Fin (n + 1)),
      (smulRight R S b (n := n)).comp (mulSlot R S k) =
        (mulSlot R S k).comp (smulRight R S b (n := n + 1))
  | 0, k => by
      obtain rfl : k = 0 := Fin.eq_zero k
      change (smulRight R S b).comp (mulSlot R S (Fin.last 0)) =
        (mulSlot R S (Fin.last 0)).comp (smulRight R S b)
      rw [mulSlot_last]; exact smulRight_comp_mulLast b
  | n + 1, k => by
      refine Fin.lastCases ?_ ?_ k
      · rw [mulSlot_last]; exact smulRight_comp_mulLast b
      · intro j
        rw [mulSlot_castSucc]
        apply TensorProduct.ext'
        intro x s
        rfl

private lemma smulLeft_comp_insOneAfter (a : S) :
    ∀ {m : ℕ} (p : Fin (m + 1)),
      (smulLeft R S a (n := m + 1)).comp (insOneAfter R S p) =
        (insOneAfter R S p).comp (smulLeft R S a (n := m))
  | 0, p => by
      rw [Fin.eq_zero p]
      ext (s : S)
      rfl
  | m + 1, p => by
      refine Fin.lastCases ?_ ?_ p
      · ext x
        change smulLeft R S a (insOneAfter R S (Fin.last (m + 1)) x) =
          insOneAfter R S (Fin.last (m + 1)) (smulLeft R S a x)
        rw [insOneAfter_last, insOneAfter_last]
        rfl
      · intro q
        rw [insOneAfter_castSucc]
        apply TensorProduct.ext'
        intro x s
        change smulLeft R S a (insOneAfter R S q x) ⊗ₜ[R] s =
          insOneAfter R S q (smulLeft R S a x) ⊗ₜ[R] s
        congr 1
        exact LinearMap.congr_fun (smulLeft_comp_insOneAfter a q) x

private lemma smulRight_comp_insOneAfter_castSucc (b : S) {m : ℕ} (p : Fin (m + 1)) :
    (smulRight R S b (n := m + 2)).comp (insOneAfter R S (m := m + 1) p.castSucc) =
      (insOneAfter R S (m := m + 1) p.castSucc).comp (smulRight R S b (n := m + 1)) := by
  rw [insOneAfter_castSucc]
  apply TensorProduct.ext'
  intro x s
  rfl

private lemma mulLast_comp_mulLast {n : ℕ} :
    (mulLast R S (n := n)).comp (mulLast R S (n := n + 1)) =
      (mulLast R S (n := n)).comp (TensorProduct.map (mulLast R S (n := n)) LinearMap.id) := by
  apply TensorProduct.ext'
  intro xy s₂
  change mulLast R S (mulLast R S (xy ⊗ₜ[R] s₂)) =
    mulLast R S (mulLast R S xy ⊗ₜ[R] s₂)
  induction xy using TensorProduct.induction_on with
  | zero =>
      change mulLast R S (mulLast R S ((0 : TenPow R S (n + 1)) ⊗ₜ[R] s₂)) =
        mulLast R S (mulLast R S (0 : TenPow R S (n + 1)) ⊗ₜ[R] s₂)
      rw [TensorProduct.zero_tmul]
      rw [show mulLast R S (0 : TenPow R S (n + 1)) = 0 from map_zero _]
      rw [TensorProduct.zero_tmul]
      change mulLast R S (mulLast R S (0 : TenPow R S (n + 2))) =
        mulLast R S (0 : TenPow R S (n + 1))
      rw [map_zero, map_zero]
  | tmul x s₁ =>
      let y : TenPow R S (n + 1) := x ⊗ₜ[R] s₁
      change mulLast R S (mulLast R S (y ⊗ₜ[R] s₂)) = mulLast R S (mulLast R S y ⊗ₜ[R] s₂)
      rw [mulLast_tmul, mulLast_tmul]
      change mulLast R S (x ⊗ₜ[R] (s₁ * s₂)) = smulRight R S s₂ (mulLast R S (x ⊗ₜ[R] s₁))
      rw [mulLast_tmul, mulLast_tmul]
      exact (LinearMap.congr_fun (smulRight_comp_smulRight (R := R) s₁ s₂ (n := n)) x).symm
  | add a b ha hb =>
      let a' : TenPow R S (n + 1) := a
      let b' : TenPow R S (n + 1) := b
      change mulLast R S (mulLast R S ((a' + b') ⊗ₜ[R] s₂)) =
        mulLast R S (mulLast R S (a' + b') ⊗ₜ[R] s₂)
      rw [TensorProduct.add_tmul]
      rw [show mulLast R S (a' + b') = mulLast R S a' + mulLast R S b' from map_add _ _ _]
      rw [TensorProduct.add_tmul]
      rw [show mulLast R S ((a' ⊗ₜ[R] s₂ : TenPow R S (n + 2)) +
          (b' ⊗ₜ[R] s₂ : TenPow R S (n + 2))) =
          mulLast R S (a' ⊗ₜ[R] s₂) + mulLast R S (b' ⊗ₜ[R] s₂) from map_add _ _ _]
      rw [show mulLast R S ((mulLast R S a' ⊗ₜ[R] s₂ : TenPow R S (n + 1)) +
          (mulLast R S b' ⊗ₜ[R] s₂ : TenPow R S (n + 1))) =
          mulLast R S (mulLast R S a' ⊗ₜ[R] s₂) + mulLast R S (mulLast R S b' ⊗ₜ[R] s₂)
          from map_add _ _ _]
      rw [map_add, ha, hb]

private lemma mulLast_comp_map_mulSlot {n : ℕ} (j : Fin (n + 1)) :
    (mulLast R S (n := n)).comp (TensorProduct.map (mulSlot R S j) LinearMap.id) =
      (mulSlot R S j).comp (mulLast R S (n := n + 1)) := by
  apply TensorProduct.ext'
  intro x s
  change mulLast R S (mulSlot R S j x ⊗ₜ[R] s) = mulSlot R S j (mulLast R S (x ⊗ₜ[R] s))
  rw [mulLast_tmul, mulLast_tmul]
  exact LinearMap.congr_fun (smulRight_comp_mulSlot s j) x

/-- The fundamental simplicial identity on `TenPow`: for `i ≤ j`, multiplying slots `j + 1` then `i`
equals multiplying slots `i` then `j`. -/
private lemma mulSlot_comp_mulSlot :
    ∀ {n : ℕ} (i j : Fin (n + 1)), i ≤ j →
      (mulSlot R S (n := n) i).comp (mulSlot R S (n := n + 1) j.succ) =
        (mulSlot R S (n := n) j).comp (mulSlot R S (n := n + 1) i.castSucc)
  | 0, i, j, _ => by
      rw [Fin.eq_zero i, Fin.eq_zero j]
      change (mulSlot R S (Fin.last 0)).comp (mulSlot R S (Fin.last 1)) =
        (mulSlot R S (Fin.last 0)).comp (mulSlot R S (Fin.last 0).castSucc)
      rw [mulSlot_last, mulSlot_last, mulSlot_castSucc, mulSlot_last]
      exact mulLast_comp_mulLast
  | n + 1, i, j, hij => by
      refine Fin.lastCases ?_ ?_ j hij
      · intro hij'
        refine Fin.lastCases ?_ ?_ i hij'
        · intro _
          change (mulSlot R S (Fin.last (n + 1))).comp (mulSlot R S (Fin.last (n + 2))) =
            (mulSlot R S (Fin.last (n + 1))).comp (mulSlot R S (Fin.last (n + 1)).castSucc)
          rw [mulSlot_last, mulSlot_last, mulSlot_castSucc, mulSlot_last]
          exact mulLast_comp_mulLast
        · intro i' _
          change (mulSlot R S i'.castSucc).comp (mulSlot R S (Fin.last (n + 2))) =
            (mulSlot R S (Fin.last (n + 1))).comp (mulSlot R S i'.castSucc.castSucc)
          rw [mulSlot_last, mulSlot_last, mulSlot_castSucc (n := n + 1)]
          exact (mulLast_comp_map_mulSlot (R := R) (S := S) i'.castSucc).symm
      · intro j' hij'
        have hi_lt : i < Fin.last (n + 1) := lt_of_le_of_lt hij' (Fin.castSucc_lt_last j')
        obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt hi_lt)
        have hij'' : i' ≤ j' := by simpa using hij'
        have hs : j'.castSucc.succ = j'.succ.castSucc := by ext; rfl
        rw [hs, mulSlot_castSucc, mulSlot_castSucc, mulSlot_castSucc, mulSlot_castSucc]
        apply TensorProduct.ext'
        intro x s
        change mulSlot R S i' (mulSlot R S j'.succ x) ⊗ₜ[R] s =
          mulSlot R S j' (mulSlot R S i'.castSucc x) ⊗ₜ[R] s
        congr 1
        exact LinearMap.congr_fun (mulSlot_comp_mulSlot i' j' hij'') x

private lemma mulLast_comp_insOneAfter_last {n : ℕ} :
    (mulLast R S (n := n)).comp (insOneAfter R S (m := n) (Fin.last n)) = LinearMap.id := by
  ext x
  change mulLast R S (insOneAfter R S (Fin.last n) x) = x
  rw [insOneAfter_last, mulLast_tmul]
  exact LinearMap.congr_fun (smulRight_one (R := R) (S := S) (n := n)) x

private lemma mulLast_comp_insOneAfter_pred {n : ℕ} :
    (mulLast R S (n := n + 1)).comp (insOneAfter R S (m := n + 1) (Fin.last n).castSucc) =
      LinearMap.id := by
  rw [insOneAfter_castSucc]
  apply TensorProduct.ext'
  intro x s
  change mulLast R S (insOneAfter R S (Fin.last n) x ⊗ₜ[R] s) = x ⊗ₜ[R] s
  rw [insOneAfter_last]
  let y : TenPow R S (n + 1) := x ⊗ₜ[R] (1 : S)
  change mulLast R S (y ⊗ₜ[R] s) = x ⊗ₜ[R] s
  rw [mulLast_tmul]
  change x ⊗ₜ[R] ((1 : S) * s) = x ⊗ₜ[R] s
  rw [one_mul]

private lemma mulSlot_comp_insOneAfter_eq :
    ∀ {n : ℕ} (p : Fin (n + 1)),
      (mulSlot R S (n := n) p).comp (insOneAfter R S (m := n) p) = LinearMap.id
  | 0, p => by
      rw [Fin.eq_zero p]
      change (mulSlot R S (Fin.last 0)).comp (insOneAfter R S (Fin.last 0)) = LinearMap.id
      rw [mulSlot_last]; exact mulLast_comp_insOneAfter_last
  | n + 1, p => by
      refine Fin.lastCases ?_ ?_ p
      · rw [mulSlot_last]; exact mulLast_comp_insOneAfter_last
      · intro q
        rw [mulSlot_castSucc, insOneAfter_castSucc]
        apply TensorProduct.ext'
        intro x s
        change mulSlot R S q (insOneAfter R S q x) ⊗ₜ[R] s = x ⊗ₜ[R] s
        congr 1
        exact LinearMap.congr_fun (mulSlot_comp_insOneAfter_eq q) x

private lemma mulSlot_comp_insOneAfter_pred :
    ∀ {n : ℕ} (p : Fin (n + 1)),
      (mulSlot R S (n := n + 1) p.succ).comp (insOneAfter R S (m := n + 1) p.castSucc) =
        LinearMap.id
  | 0, p => by
      rw [Fin.eq_zero p]
      change (mulSlot R S (Fin.last 1)).comp (insOneAfter R S (Fin.last 0).castSucc) = LinearMap.id
      rw [mulSlot_last]
      exact mulLast_comp_insOneAfter_pred
  | n + 1, p => by
      refine Fin.lastCases ?_ ?_ p
      · change (mulSlot R S (Fin.last (n + 2))).comp (insOneAfter R S (Fin.last (n + 1)).castSucc) =
          LinearMap.id
        rw [mulSlot_last]
        exact mulLast_comp_insOneAfter_pred
      · intro q
        have hs : q.castSucc.succ = q.succ.castSucc := by ext; rfl
        rw [hs, mulSlot_castSucc, insOneAfter_castSucc]
        apply TensorProduct.ext'
        intro x s
        change mulSlot R S q.succ (insOneAfter R S q.castSucc x) ⊗ₜ[R] s = x ⊗ₜ[R] s
        congr 1
        exact LinearMap.congr_fun (mulSlot_comp_insOneAfter_pred q) x

private lemma mulSlot_comp_insOneAfter_lt :
    ∀ {n : ℕ} (k : Fin (n + 1)) (p : Fin (n + 2)) (hkp : k.castSucc < p),
      (mulSlot R S (n := n + 1) k.castSucc).comp (insOneAfter R S (m := n + 1) p) =
        (insOneAfter R S (m := n) (p.pred (ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hkp)))).comp
          (mulSlot R S (n := n) k) := by
  intro n
  induction n with
  | zero =>
      intro k p hkp
      obtain rfl : k = 0 := Fin.eq_zero k
      have hp : p = Fin.last 1 := by
        ext
        have h1 : p.val < 2 := p.isLt
        have h2 : (0 : ℕ) < p.val := hkp
        change p.val = 1
        omega
      subst hp
      rw [mulSlot_castSucc]
      ext x
      change mulSlot R S 0 x ⊗ₜ[R] (1 : S) =
        insOneAfter R S ((Fin.last 1).pred (by decide)) (mulSlot R S 0 x)
      have hpred : (Fin.last 1).pred (by decide) = Fin.last 0 := by ext; rfl
      rw [hpred, insOneAfter_last]
  | succ n ih =>
      intro k p hkp
      refine Fin.lastCases ?_ ?_ p hkp
      · intro _
        rw [mulSlot_castSucc]
        ext x
        change TensorProduct.map (mulSlot R S k) LinearMap.id
            (insOneAfter R S (Fin.last (n + 2)) x) =
          insOneAfter R S ((Fin.last (n + 2)).pred (by simp)) (mulSlot R S k x)
        have hpred : (Fin.last (n + 2)).pred (by simp) = Fin.last (n + 1) := by ext; simp
        rw [hpred, insOneAfter_last, insOneAfter_last]
        rfl
      · intro q hkq
        have hk_lt : k < Fin.last (n + 1) := by
          rw [Fin.lt_def] at hkq ⊢
          have := q.isLt; simp at hkq ⊢; omega
        obtain ⟨k', rfl⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt hk_lt)
        have hkq' : k'.castSucc < q := by simpa using hkq
        rw [mulSlot_castSucc (n := n + 1), insOneAfter_castSucc (m := n + 1)]
        have hpred : q.castSucc.pred (ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hkq)) =
            (q.pred (ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hkq'))).castSucc := by
          ext; simp
        rw [hpred, insOneAfter_castSucc (m := n)]
        conv_rhs => rw [mulSlot_castSucc]
        apply TensorProduct.ext'
        intro x s
        change mulSlot R S k'.castSucc (insOneAfter R S q x) ⊗ₜ[R] s =
          insOneAfter R S (q.pred _) (mulSlot R S k' x) ⊗ₜ[R] s
        congr 1
        exact LinearMap.congr_fun (ih k' q hkq') x

private lemma mulSlot_comp_insOneAfter_gt :
    ∀ {n : ℕ} (p : Fin (n + 1)) (k : Fin (n + 1)) (_ : p < k),
      (mulSlot R S (n := n + 1) k.succ).comp (insOneAfter R S (m := n + 1) p.castSucc) =
        (insOneAfter R S (m := n) p).comp (mulSlot R S (n := n) k) := by
  intro n
  induction n with
  | zero =>
      intro p k hpk
      exfalso; rw [Fin.eq_zero p, Fin.eq_zero k] at hpk; exact lt_irrefl _ hpk
  | succ n ih =>
      intro p k hpk
      refine Fin.lastCases ?_ ?_ k hpk
      · intro hpk'
        rw [show (Fin.last (n + 1)).succ = Fin.last (n + 2) from rfl, mulSlot_last, mulSlot_last,
          insOneAfter_castSucc]
        apply TensorProduct.ext'
        intro x s
        change mulLast R S (insOneAfter R S p x ⊗ₜ[R] s) =
          insOneAfter R S p (mulLast R S (x ⊗ₜ[R] s))
        rw [mulLast_tmul, mulLast_tmul]
        obtain ⟨p', rfl⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt hpk')
        exact LinearMap.congr_fun (smulRight_comp_insOneAfter_castSucc (R := R) s p') x
      · intro k' hpk'
        have hp_lt : p < Fin.last (n + 1) := lt_trans hpk' (Fin.castSucc_lt_last k')
        obtain ⟨p', rfl⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt hp_lt)
        have hpk'' : p' < k' := by simpa using hpk'
        have hs : k'.castSucc.succ = k'.succ.castSucc := by ext; rfl
        rw [hs, mulSlot_castSucc (n := n + 1), insOneAfter_castSucc (m := n + 1)]
        conv_rhs => rw [insOneAfter_castSucc, mulSlot_castSucc]
        apply TensorProduct.ext'
        intro x s
        change mulSlot R S k'.succ (insOneAfter R S p'.castSucc x) ⊗ₜ[R] s =
          insOneAfter R S p' (mulSlot R S k' x) ⊗ₜ[R] s
        congr 1
        exact LinearMap.congr_fun (ih p' k' hpk'') x

private lemma bdyTri_comp_bdyTri (n : ℕ) :
    (bdyTri R S n).comp (bdyTri R S (n + 1)) = 0 := by
  ext x
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, bdyTri, LinearMap.sum_apply,
    LinearMap.smul_apply, map_sum, map_zsmul, Finset.smul_sum, smul_smul]
  have hpart : ∀ i : Fin (n + 2),
      ∑ j : Fin (n + 3), ((-1 : ℤ) ^ i.val * (-1 : ℤ) ^ j.val) •
        mulSlot R S i (mulSlot R S j x) =
      (∑ k ∈ Finset.univ.filter (fun k : Fin (n + 2) => i ≤ k),
        ((-1 : ℤ) ^ i.val * (-1 : ℤ) ^ k.succ.val) • mulSlot R S i (mulSlot R S k.succ x)) +
      (∑ k ∈ Finset.univ.filter (fun k : Fin (n + 2) => k ≤ i),
        ((-1 : ℤ) ^ i.val * (-1 : ℤ) ^ k.castSucc.val) •
          mulSlot R S i (mulSlot R S k.castSucc x)) := by
    intro i
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (n + 3) => i.castSucc < j)]
    congr 1
    · refine Finset.sum_bij (fun j hj => j.pred (by
          intro h0; subst h0; exact not_lt_of_ge (Fin.zero_le _) (Finset.mem_filter.mp hj).2))
        ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_filter] at hj ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [Fin.le_iff_val_le_val]; simp; have hlt : i.val < j.val := hj.2; omega
      · intro j₁ hj₁ j₂ hj₂ h
        have h1 := congrArg Fin.succ h
        simpa using h1
      · intro k hk
        refine ⟨k.succ, ?_, by simp⟩
        rw [Finset.mem_filter] at hk ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [Fin.lt_def]; simp; exact Nat.lt_succ_of_le hk.2
      · intro j hj
        simp only [Fin.succ_pred]
    · refine Finset.sum_bij (fun j hj => j.castPred (by
          intro hlast
          have hnot := (Finset.mem_filter.mp hj).2
          rw [hlast] at hnot
          exact hnot (Fin.castSucc_lt_last i)))
        ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_filter] at hj ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [Fin.le_iff_val_le_val]; simp
        exact not_lt.mp hj.2
      · intro j₁ hj₁ j₂ hj₂ h
        have h1 := congrArg Fin.castSucc h
        simpa using h1
      · intro k hk
        refine ⟨k.castSucc, ?_, by simp⟩
        rw [Finset.mem_filter] at hk ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [not_lt]; exact hk.2
      · intro j hj
        simp only [Fin.castSucc_castPred]
  rw [Finset.sum_comm]
  have hcomm : (∑ i : Fin (n + 2), ∑ j : Fin (n + 3),
      ((-1 : ℤ) ^ j.val * (-1 : ℤ) ^ i.val) • mulSlot R S i (mulSlot R S j x)) =
      ∑ i : Fin (n + 2), ∑ j : Fin (n + 3),
      ((-1 : ℤ) ^ i.val * (-1 : ℤ) ^ j.val) • mulSlot R S i (mulSlot R S j x) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]
  rw [hcomm, Finset.sum_congr rfl (fun i _ => hpart i), Finset.sum_add_distrib]
  have hswap :
      ∑ i : Fin (n + 2), ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 2) => k ≤ i),
        ((-1 : ℤ) ^ i.val * (-1 : ℤ) ^ k.castSucc.val) •
          mulSlot R S i (mulSlot R S k.castSucc x) =
      ∑ k : Fin (n + 2), ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 2) => k ≤ i),
        ((-1 : ℤ) ^ i.val * (-1 : ℤ) ^ k.castSucc.val) •
          mulSlot R S i (mulSlot R S k.castSucc x) := by
    simp_rw [Finset.sum_filter]
    exact Finset.sum_comm
  rw [hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k hk => ?_
  have hik : i ≤ k := (Finset.mem_filter.mp hk).2
  have hmul := LinearMap.congr_fun (mulSlot_comp_mulSlot (R := R) (S := S) i k hik) x
  simp only [LinearMap.comp_apply] at hmul
  rw [hmul, ← add_smul]
  have hsign : (-1 : ℤ) ^ i.val * (-1 : ℤ) ^ k.succ.val +
      (-1 : ℤ) ^ k.val * (-1 : ℤ) ^ i.castSucc.val = 0 := by
    simp only [Fin.val_succ, Fin.val_castSucc, pow_succ]
    ring
  rw [hsign, zero_smul]

end TenPowIdentities

section CubicalClosure

variable {R : Type*} [CommRing R] {S : Type*} [Ring S] [Algebra R S]

private lemma perm_mul_swap_symm_apply {α : Type*} [DecidableEq α]
    (π : Equiv.Perm α) (a b x : α) :
    (π * Equiv.swap a b).symm x = Equiv.swap a b (π.symm x) := by
  change ((π * Equiv.swap a b)⁻¹ : Equiv.Perm α) x = Equiv.swap a b (π⁻¹ x)
  rw [mul_inv_rev, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_swap]

private lemma finRemove_congr {n : ℕ} (m x y : Fin (n + 1)) {hx : x ≠ m} {hy : y ≠ m}
    (h : x = y) : finRemove m x hx = finRemove m y hy := by
  subst h; rfl

private lemma cubSmulLeft_mem {n : ℕ} (a : S) (w : CubicalBar R S n) :
    cubSmulLeft R S a w ∈ CubicalBar R S n := by
  intro π k
  change mulSlot R S ⟨k.val + 1, by omega⟩ (smulLeft R S a (w.val π)) =
    mulSlot R S ⟨k.val + 1, by omega⟩
      (smulLeft R S a (w.val (π * Equiv.swap ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩)))
  have h1 := LinearMap.congr_fun
    (smulLeft_comp_mulSlot (R := R) (S := S) a (⟨k.val + 1, by omega⟩ : Fin (n + 1))) (w.val π)
  have h2 := LinearMap.congr_fun
    (smulLeft_comp_mulSlot (R := R) (S := S) a (⟨k.val + 1, by omega⟩ : Fin (n + 1)))
    (w.val (π * Equiv.swap ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩))
  simp only [LinearMap.comp_apply] at h1 h2
  rw [← h1, ← h2, w.property π k]

private lemma cubSmulRight_mem {n : ℕ} (b : S) (w : CubicalBar R S n) :
    cubSmulRight R S b w ∈ CubicalBar R S n := by
  intro π k
  change mulSlot R S ⟨k.val + 1, by omega⟩ (smulRight R S b (w.val π)) =
    mulSlot R S ⟨k.val + 1, by omega⟩
      (smulRight R S b (w.val (π * Equiv.swap ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩)))
  have h1 := LinearMap.congr_fun
    (smulRight_comp_mulSlot (R := R) (S := S) b (⟨k.val + 1, by omega⟩ : Fin (n + 1))) (w.val π)
  have h2 := LinearMap.congr_fun
    (smulRight_comp_mulSlot (R := R) (S := S) b (⟨k.val + 1, by omega⟩ : Fin (n + 1)))
    (w.val (π * Equiv.swap ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩))
  simp only [LinearMap.comp_apply] at h1 h2
  rw [← h1, ← h2, w.property π k]

private lemma permCons_mul_swap {n : ℕ} (i : Fin (n + 1)) (ρ : Equiv.Perm (Fin n))
    (k : Fin (n - 1)) :
    permCons i (ρ * Equiv.swap ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩) =
      permCons i ρ * Equiv.swap ⟨k.val + 1, by omega⟩ ⟨k.val + 2, by omega⟩ := by
  refine Equiv.ext fun x => ?_
  simp only [Equiv.Perm.mul_apply]
  refine Fin.cases ?_ ?_ x
  · have hne1 : (0 : Fin (n + 1)) ≠ ⟨k.val + 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; simp at this
    have hne2 : (0 : Fin (n + 1)) ≠ ⟨k.val + 2, by omega⟩ := by
      intro h; have := congrArg Fin.val h; simp at this
    rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    rfl
  · intro j
    change i.succAbove (ρ (Equiv.swap ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩ j)) =
      permCons i ρ (Equiv.swap ⟨k.val + 1, by omega⟩ ⟨k.val + 2, by omega⟩ j.succ)
    have hsw : Equiv.swap (⟨k.val + 1, by omega⟩ : Fin (n + 1)) ⟨k.val + 2, by omega⟩ j.succ =
        (Equiv.swap (⟨k.val, by omega⟩ : Fin n) ⟨k.val + 1, by omega⟩ j).succ := by
      by_cases h1 : j = ⟨k.val, by omega⟩
      · subst h1
        have h1' : (⟨k.val, by omega⟩ : Fin n).succ = ⟨k.val + 1, by omega⟩ := rfl
        rw [Equiv.swap_apply_left, h1', Equiv.swap_apply_left]; rfl
      · by_cases h2 : j = ⟨k.val + 1, by omega⟩
        · subst h2
          have h2' : (⟨k.val + 1, by omega⟩ : Fin n).succ = ⟨k.val + 2, by omega⟩ := rfl
          rw [Equiv.swap_apply_right, h2', Equiv.swap_apply_right]; rfl
        · have h1' : j.succ ≠ ⟨k.val + 1, by omega⟩ :=
            fun h => h1 (by ext; have := congrArg Fin.val h; simp at this; exact this)
          have h2' : j.succ ≠ ⟨k.val + 2, by omega⟩ :=
            fun h => h2 (by ext; have := congrArg Fin.val h; simp at this; exact this)
          rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h1' h2']
    rw [hsw]
    rfl

private lemma permSnoc_mul_swap {n : ℕ} (ρ : Equiv.Perm (Fin n)) (i : Fin (n + 1))
    (k : Fin (n - 1)) :
    permSnoc (ρ * Equiv.swap ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩) i =
      permSnoc ρ i * Equiv.swap ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩ := by
  refine Equiv.ext fun x => ?_
  simp only [Equiv.Perm.mul_apply]
  refine Fin.lastCases ?_ ?_ x
  · have hne1 : Fin.last n ≠ ⟨k.val, by omega⟩ := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    have hne2 : Fin.last n ≠ ⟨k.val + 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    simp [permSnoc]
  · intro j
    have hsw : Equiv.swap (⟨k.val, by omega⟩ : Fin (n + 1)) ⟨k.val + 1, by omega⟩ j.castSucc =
        (Equiv.swap (⟨k.val, by omega⟩ : Fin n) ⟨k.val + 1, by omega⟩ j).castSucc := by
      by_cases h1 : j = ⟨k.val, by omega⟩
      · subst h1
        have h1' : (⟨k.val, by omega⟩ : Fin n).castSucc = ⟨k.val, by omega⟩ := rfl
        rw [Equiv.swap_apply_left, h1', Equiv.swap_apply_left]; rfl
      · by_cases h2 : j = ⟨k.val + 1, by omega⟩
        · subst h2
          have h2' : (⟨k.val + 1, by omega⟩ : Fin n).castSucc = ⟨k.val + 1, by omega⟩ := rfl
          rw [Equiv.swap_apply_right, h2', Equiv.swap_apply_right]; rfl
        · have h1' : j.castSucc ≠ ⟨k.val, by omega⟩ :=
            fun h => h1 (Fin.ext (by simpa using congrArg Fin.val h))
          have h2' : j.castSucc ≠ ⟨k.val + 1, by omega⟩ :=
            fun h => h2 (Fin.ext (by simpa using congrArg Fin.val h))
          rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h1' h2']
    rw [hsw]
    simp [permSnoc]

private lemma bdySqRaw_mem {n : ℕ} (w : CubicalBar R S (n + 1)) :
    bdySqRaw R S n w ∈ CubicalBar R S n := by
  intro ρ k
  simp only [bdySqRaw, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_zsmul, map_sub]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  congr 1
  · have h1 := LinearMap.congr_fun
      (mulSlot_comp_mulSlot (R := R) (S := S) (0 : Fin (n + 1)) ⟨k.val + 1, by omega⟩
        (Fin.zero_le _)) (w.val (permCons i ρ))
    have h2 := LinearMap.congr_fun
      (mulSlot_comp_mulSlot (R := R) (S := S) (0 : Fin (n + 1)) ⟨k.val + 1, by omega⟩
        (Fin.zero_le _))
      (w.val (permCons i (ρ * Equiv.swap ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩)))
    simp only [LinearMap.comp_apply] at h1 h2
    have h0 : (0 : Fin (n + 1)).castSucc = (0 : Fin (n + 2)) := rfl
    rw [h0] at h1 h2
    rw [← h1, ← h2, permCons_mul_swap]
    congr 1
    exact w.property (permCons i ρ) ⟨k.val + 1, by omega⟩
  · have hle : (⟨k.val + 1, by omega⟩ : Fin (n + 1)) ≤ Fin.last n := Fin.le_last _
    have h1 := LinearMap.congr_fun
      (mulSlot_comp_mulSlot (R := R) (S := S) ⟨k.val + 1, by omega⟩ (Fin.last n) hle)
      (w.val (permSnoc ρ i))
    have h2 := LinearMap.congr_fun
      (mulSlot_comp_mulSlot (R := R) (S := S) ⟨k.val + 1, by omega⟩ (Fin.last n) hle)
      (w.val (permSnoc (ρ * Equiv.swap ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩) i))
    simp only [LinearMap.comp_apply] at h1 h2
    have hls : (Fin.last n).succ = Fin.last (n + 1) := rfl
    rw [hls] at h1 h2
    rw [h1, h2, permSnoc_mul_swap]
    congr 1
    exact w.property (permSnoc ρ i) ⟨k.val, by omega⟩

private lemma permRemoveVal_mul_swap_eq_left {n : ℕ} (π : Equiv.Perm (Fin (n + 1)))
    (i : Fin (n + 1)) (k : Fin n) (hk : π.symm i = k.castSucc) :
    permRemoveVal (π * Equiv.swap k.castSucc k.succ) i = permRemoveVal π i := by
  refine Equiv.ext fun j => ?_
  simp only [permRemoveVal, Equiv.coe_fn_mk]
  refine finRemove_congr i _ _ ?_
  simp only [Equiv.Perm.mul_apply]
  congr 1
  rw [perm_mul_swap_symm_apply, hk, Equiv.swap_apply_left]
  by_cases hj : j.castSucc < k.castSucc
  · have hj' : j.castSucc < k.succ := lt_trans hj Fin.castSucc_lt_succ
    rw [Fin.succAbove_of_castSucc_lt k.succ j hj', Fin.succAbove_of_castSucc_lt k.castSucc j hj]
    have hne1 : j.castSucc ≠ k.castSucc := ne_of_lt hj
    have hne2 : j.castSucc ≠ k.succ := ne_of_lt hj'
    rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
  · by_cases hjeq : j = k
    · subst hjeq
      rw [Fin.succAbove_of_castSucc_lt j.succ j Fin.castSucc_lt_succ,
        Fin.succAbove_of_le_castSucc j.castSucc j (le_refl _), Equiv.swap_apply_left]
    · have hgt : k.castSucc < j.castSucc :=
        lt_of_le_of_ne (not_lt.mp hj) (fun h => hjeq (Fin.ext (congrArg Fin.val h).symm))
      have hge : k.succ ≤ j.castSucc := by
        rw [Fin.le_iff_val_le_val]; rw [Fin.lt_def] at hgt; simp at hgt ⊢; omega
      rw [Fin.succAbove_of_le_castSucc k.succ j hge, Fin.succAbove_of_le_castSucc k.castSucc j (le_of_lt hgt)]
      have hne1 : j.succ ≠ k.castSucc := by
        intro h; have := congrArg Fin.val h; rw [Fin.le_iff_val_le_val] at hge; simp at this hge; omega
      have hne2 : j.succ ≠ k.succ := by
        intro h; have := congrArg Fin.val h; rw [Fin.le_iff_val_le_val] at hge; simp at this hge; omega
      rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]

private lemma permRemoveVal_mul_swap_eq_right {n : ℕ} (π : Equiv.Perm (Fin (n + 1)))
    (i : Fin (n + 1)) (k : Fin n) (hk : π.symm i = k.succ) :
    permRemoveVal (π * Equiv.swap k.castSucc k.succ) i = permRemoveVal π i := by
  have h1 := permRemoveVal_mul_swap_eq_left (π * Equiv.swap k.castSucc k.succ) i k (by
    rw [perm_mul_swap_symm_apply, hk, Equiv.swap_apply_right])
  have h2 : π * Equiv.swap k.castSucc k.succ * Equiv.swap k.castSucc k.succ = π := by
    rw [mul_assoc, Equiv.swap_mul_self, mul_one]
  rw [h2] at h1
  exact h1.symm

private lemma permRemoveVal_mul_swap_lt {n : ℕ} (π : Equiv.Perm (Fin (n + 1)))
    (i : Fin (n + 1)) (k : Fin n) (hlt : π.symm i < k.castSucc) :
    permRemoveVal (π * Equiv.swap k.castSucc k.succ) i =
      permRemoveVal π i * Equiv.swap (⟨k.val - 1, by omega⟩ : Fin n) ⟨k.val, k.isLt⟩ := by
  have hkpos : 0 < k.val := by have : (π.symm i).val < k.val := hlt; omega
  have hne1 : π.symm i ≠ k.castSucc := ne_of_lt hlt
  have hne2 : π.symm i ≠ k.succ := ne_of_lt (lt_trans hlt Fin.castSucc_lt_succ)
  have hsym : (π * Equiv.swap k.castSucc k.succ).symm i = π.symm i := by
    rw [perm_mul_swap_symm_apply, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
  refine Equiv.ext fun j => ?_
  simp only [Equiv.Perm.mul_apply, permRemoveVal, Equiv.coe_fn_mk]
  refine finRemove_congr i _ _ ?_
  simp only [hsym]
  congr 1
  by_cases hj1 : j = ⟨k.val - 1, by omega⟩
  · subst hj1
    rw [Equiv.swap_apply_left]
    have hge1 : π.symm i ≤ (⟨k.val - 1, by omega⟩ : Fin n).castSucc := by
      rw [Fin.le_iff_val_le_val]; have : (π.symm i).val < k.val := hlt; simp; omega
    have hge2 : π.symm i ≤ (⟨k.val, k.isLt⟩ : Fin n).castSucc := le_of_lt hlt
    rw [Fin.succAbove_of_le_castSucc _ _ hge1, Fin.succAbove_of_le_castSucc _ _ hge2]
    have heq1 : (⟨k.val - 1, by omega⟩ : Fin n).succ = k.castSucc := by ext; simp; omega
    have heq2 : (⟨k.val, k.isLt⟩ : Fin n).succ = k.succ := rfl
    rw [heq1, heq2, Equiv.swap_apply_left]
  · by_cases hj2 : j = ⟨k.val, k.isLt⟩
    · subst hj2
      rw [Equiv.swap_apply_right]
      have hge1 : π.symm i ≤ (⟨k.val - 1, by omega⟩ : Fin n).castSucc := by
        rw [Fin.le_iff_val_le_val]; have : (π.symm i).val < k.val := hlt; simp; omega
      have hge2 : π.symm i ≤ (⟨k.val, k.isLt⟩ : Fin n).castSucc := le_of_lt hlt
      rw [Fin.succAbove_of_le_castSucc _ _ hge1, Fin.succAbove_of_le_castSucc _ _ hge2]
      have heq1 : (⟨k.val - 1, by omega⟩ : Fin n).succ = k.castSucc := by ext; simp; omega
      have heq2 : (⟨k.val, k.isLt⟩ : Fin n).succ = k.succ := rfl
      rw [heq1, heq2, Equiv.swap_apply_right]
    · rw [Equiv.swap_apply_of_ne_of_ne hj1 hj2]
      have hne_a : (π.symm i).succAbove j ≠ k.castSucc := by
        intro h
        have hge : π.symm i ≤ j.castSucc := by
          by_contra hlt'
          rw [not_le] at hlt'
          rw [Fin.succAbove_of_castSucc_lt _ _ hlt'] at h
          rw [h] at hlt'
          exact not_lt_of_gt hlt hlt'
        rw [Fin.succAbove_of_le_castSucc _ _ hge] at h
        apply hj1; ext; have := congrArg Fin.val h; simp at this ⊢; omega
      have hne_b : (π.symm i).succAbove j ≠ k.succ := by
        intro h
        have hge : π.symm i ≤ j.castSucc := by
          by_contra hlt'
          rw [not_le] at hlt'
          rw [Fin.succAbove_of_castSucc_lt _ _ hlt'] at h
          rw [h] at hlt'
          exact not_lt_of_gt (lt_trans hlt Fin.castSucc_lt_succ) hlt'
        rw [Fin.succAbove_of_le_castSucc _ _ hge] at h
        apply hj2; ext; have := congrArg Fin.val h; simp at this ⊢; omega
      rw [Equiv.swap_apply_of_ne_of_ne hne_a hne_b]

private lemma permRemoveVal_mul_swap_gt {n : ℕ} (π : Equiv.Perm (Fin (n + 1)))
    (i : Fin (n + 1)) (k : Fin n) (hgt : k.succ < π.symm i) :
    permRemoveVal (π * Equiv.swap k.castSucc k.succ) i =
      permRemoveVal π i * Equiv.swap ⟨k.val, k.isLt⟩ ⟨k.val + 1, by
        have h1 : k.val + 1 < (π.symm i).val := hgt
        have := (π.symm i).isLt
        omega⟩ := by
  have hk1 : k.val + 1 < n := by
    have h1 : k.val + 1 < (π.symm i).val := hgt
    have h2 := (π.symm i).isLt
    omega
  have hne1 : π.symm i ≠ k.castSucc := ne_of_gt (lt_trans Fin.castSucc_lt_succ hgt)
  have hne2 : π.symm i ≠ k.succ := ne_of_gt hgt
  have hsym : (π * Equiv.swap k.castSucc k.succ).symm i = π.symm i := by
    rw [perm_mul_swap_symm_apply, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
  refine Equiv.ext fun j => ?_
  simp only [Equiv.Perm.mul_apply, permRemoveVal, Equiv.coe_fn_mk]
  refine finRemove_congr i _ _ ?_
  simp only [hsym]
  congr 1
  by_cases hj1 : j = ⟨k.val, k.isLt⟩
  · subst hj1
    rw [Equiv.swap_apply_left]
    have hlt1 : (⟨k.val, k.isLt⟩ : Fin n).castSucc < π.symm i := lt_trans Fin.castSucc_lt_succ hgt
    have hlt2 : (⟨k.val + 1, hk1⟩ : Fin n).castSucc < π.symm i := hgt
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt1, Fin.succAbove_of_castSucc_lt _ _ hlt2]
    have heq1 : (⟨k.val, k.isLt⟩ : Fin n).castSucc = k.castSucc := rfl
    have heq2 : (⟨k.val + 1, hk1⟩ : Fin n).castSucc = k.succ := by ext; rfl
    rw [heq1, heq2, Equiv.swap_apply_left]
  · by_cases hj2 : j = ⟨k.val + 1, hk1⟩
    · subst hj2
      rw [Equiv.swap_apply_right]
      have hlt1 : (⟨k.val, k.isLt⟩ : Fin n).castSucc < π.symm i := lt_trans Fin.castSucc_lt_succ hgt
      have hlt2 : (⟨k.val + 1, hk1⟩ : Fin n).castSucc < π.symm i := hgt
      rw [Fin.succAbove_of_castSucc_lt _ _ hlt1, Fin.succAbove_of_castSucc_lt _ _ hlt2]
      have heq1 : (⟨k.val, k.isLt⟩ : Fin n).castSucc = k.castSucc := rfl
      have heq2 : (⟨k.val + 1, hk1⟩ : Fin n).castSucc = k.succ := by ext; rfl
      rw [heq1, heq2, Equiv.swap_apply_right]
    · rw [Equiv.swap_apply_of_ne_of_ne hj1 hj2]
      have hne_a : (π.symm i).succAbove j ≠ k.castSucc := by
        intro h
        have hlt' : j.castSucc < π.symm i := by
          by_contra hge
          rw [not_lt] at hge
          rw [Fin.succAbove_of_le_castSucc _ _ hge] at h
          have : k.val < (π.symm i).val := lt_trans Fin.castSucc_lt_succ hgt
          have : (π.symm i).val ≤ j.val := hge
          have := congrArg Fin.val h; simp at this; omega
        rw [Fin.succAbove_of_castSucc_lt _ _ hlt'] at h
        apply hj1; exact Fin.ext (by simpa using congrArg Fin.val h)
      have hne_b : (π.symm i).succAbove j ≠ k.succ := by
        intro h
        have hlt' : j.castSucc < π.symm i := by
          by_contra hge
          rw [not_lt] at hge
          rw [Fin.succAbove_of_le_castSucc _ _ hge] at h
          have : k.val + 1 < (π.symm i).val := hgt
          have : (π.symm i).val ≤ j.val := hge
          have := congrArg Fin.val h; simp at this; omega
        rw [Fin.succAbove_of_castSucc_lt _ _ hlt'] at h
        apply hj2; exact Fin.ext (by simpa using congrArg Fin.val h)
      rw [Equiv.swap_apply_of_ne_of_ne hne_a hne_b]

private lemma degenSqRaw_mem {n : ℕ} (i : Fin (n + 1)) (w : CubicalBar R S n) :
    degenSqRaw R S i w ∈ CubicalBar R S (n + 1) := by
  intro π k
  let k' : Fin n := ⟨k.val, by omega⟩
  change mulSlot R S ⟨k.val + 1, by omega⟩ (insOne R S (π.symm i) (w.val (permRemoveVal π i))) =
    mulSlot R S ⟨k.val + 1, by omega⟩
      (insOne R S ((π * Equiv.swap k'.castSucc k'.succ).symm i)
        (w.val (permRemoveVal (π * Equiv.swap k'.castSucc k'.succ) i)))
  by_cases heq1 : π.symm i = k'.castSucc
  · have hsym : (π * Equiv.swap k'.castSucc k'.succ).symm i = k'.succ := by
      rw [perm_mul_swap_symm_apply, heq1, Equiv.swap_apply_left]
    rw [heq1, hsym, permRemoveVal_mul_swap_eq_left π i k' heq1]
    have hL := LinearMap.congr_fun
      (mulSlot_comp_insOneAfter_pred (R := R) (S := S) k'.castSucc)
      (w.val (permRemoveVal π i))
    have hR := LinearMap.congr_fun
      (mulSlot_comp_insOneAfter_eq (R := R) (S := S) k'.castSucc.succ)
      (w.val (permRemoveVal π i))
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at hL hR
    change mulSlot R S k'.castSucc.succ (insOneAfter R S k'.castSucc.castSucc (w.val (permRemoveVal π i))) =
      mulSlot R S k'.castSucc.succ (insOneAfter R S k'.castSucc.succ (w.val (permRemoveVal π i)))
    rw [hL, hR]
  · by_cases heq2 : π.symm i = k'.succ
    · have hsym : (π * Equiv.swap k'.castSucc k'.succ).symm i = k'.castSucc := by
        rw [perm_mul_swap_symm_apply, heq2, Equiv.swap_apply_right]
      rw [heq2, hsym, permRemoveVal_mul_swap_eq_right π i k' heq2]
      have hL := LinearMap.congr_fun
        (mulSlot_comp_insOneAfter_eq (R := R) (S := S) k'.castSucc.succ)
        (w.val (permRemoveVal π i))
      have hR := LinearMap.congr_fun
        (mulSlot_comp_insOneAfter_pred (R := R) (S := S) k'.castSucc)
        (w.val (permRemoveVal π i))
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at hL hR
      change mulSlot R S k'.castSucc.succ (insOneAfter R S k'.castSucc.succ (w.val (permRemoveVal π i))) =
        mulSlot R S k'.castSucc.succ (insOneAfter R S k'.castSucc.castSucc (w.val (permRemoveVal π i)))
      rw [hL, hR]
    · have hsym : (π * Equiv.swap k'.castSucc k'.succ).symm i = π.symm i := by
        rw [perm_mul_swap_symm_apply, Equiv.swap_apply_of_ne_of_ne heq1 heq2]
      rw [hsym]
      by_cases hlt : π.symm i < k'.castSucc
      · rw [permRemoveVal_mul_swap_lt π i k' hlt]
        have hkpos : 0 < k'.val := by have : (π.symm i).val < k'.val := hlt; omega
        have hlt' : (π.symm i) < (⟨k'.val, by omega⟩ : Fin (n + 1)) := hlt
        have h1 := LinearMap.congr_fun
          (mulSlot_comp_insOneAfter_gt (R := R) (S := S) (π.symm i) ⟨k'.val, by omega⟩ hlt')
          (w.val (permRemoveVal π i))
        have h2 := LinearMap.congr_fun
          (mulSlot_comp_insOneAfter_gt (R := R) (S := S) (π.symm i) ⟨k'.val, by omega⟩ hlt')
          (w.val (permRemoveVal π i * Equiv.swap ⟨k'.val - 1, by omega⟩ ⟨k'.val, k'.isLt⟩))
        simp only [LinearMap.comp_apply] at h1 h2
        change mulSlot R S (⟨k'.val, by omega⟩ : Fin (n + 1)).succ
            (insOneAfter R S (π.symm i).castSucc (w.val (permRemoveVal π i))) =
          mulSlot R S (⟨k'.val, by omega⟩ : Fin (n + 1)).succ
            (insOneAfter R S (π.symm i).castSucc
              (w.val (permRemoveVal π i * Equiv.swap ⟨k'.val - 1, by omega⟩ ⟨k'.val, k'.isLt⟩)))
        rw [h1, h2]
        congr 1
        have hw := w.property (permRemoveVal π i) ⟨k'.val - 1, by omega⟩
        have heq_slot : (⟨k'.val - 1 + 1, by omega⟩ : Fin (n + 1)) = ⟨k'.val, by omega⟩ := by
          ext; simp; omega
        have heq_sw : (⟨k'.val - 1 + 1, by omega⟩ : Fin n) = ⟨k'.val, k'.isLt⟩ := by
          ext; simp; omega
        rw [heq_slot, heq_sw] at hw
        exact hw
      · have hgt : k'.succ < π.symm i := by
          rw [Fin.lt_def]
          have h1 : k'.val ≤ (π.symm i).val := not_lt.mp hlt
          have h2 : (π.symm i).val ≠ k'.val := fun h => heq1 (Fin.ext h)
          have h3 : (π.symm i).val ≠ k'.val + 1 := fun h => heq2 (Fin.ext h)
          simp; omega
        rw [permRemoveVal_mul_swap_gt π i k' hgt]
        have hk1 : k'.val + 1 < n := by
          have h1 : k'.val + 1 < (π.symm i).val := hgt
          have h2 := (π.symm i).isLt; omega
        have hlt_slot : (⟨k'.val + 1, by omega⟩ : Fin (n + 1)).castSucc < (π.symm i).castSucc := hgt
        have h1 := LinearMap.congr_fun
          (mulSlot_comp_insOneAfter_lt (R := R) (S := S)
            ⟨k'.val + 1, by omega⟩ (π.symm i).castSucc hlt_slot)
          (w.val (permRemoveVal π i))
        have h2 := LinearMap.congr_fun
          (mulSlot_comp_insOneAfter_lt (R := R) (S := S)
            ⟨k'.val + 1, by omega⟩ (π.symm i).castSucc hlt_slot)
          (w.val (permRemoveVal π i * Equiv.swap ⟨k'.val, k'.isLt⟩ ⟨k'.val + 1, hk1⟩))
        simp only [LinearMap.comp_apply] at h1 h2
        change mulSlot R S (⟨k'.val + 1, by omega⟩ : Fin (n + 1)).castSucc
            (insOneAfter R S (π.symm i).castSucc (w.val (permRemoveVal π i))) =
          mulSlot R S (⟨k'.val + 1, by omega⟩ : Fin (n + 1)).castSucc
            (insOneAfter R S (π.symm i).castSucc
              (w.val (permRemoveVal π i * Equiv.swap ⟨k'.val, k'.isLt⟩ ⟨k'.val + 1, hk1⟩)))
        rw [h1, h2]
        congr 1
        exact w.property (permRemoveVal π i) ⟨k'.val, by omega⟩

/-- The cubical bar boundary as a linear map `CubicalBar R S (n + 1) →ₗ[R] CubicalBar R S n`. -/
private noncomputable def bdySq (R : Type*) [CommRing R] (S : Type*) [Ring S] [Algebra R S]
    (n : ℕ) : CubicalBar R S (n + 1) →ₗ[R] CubicalBar R S n where
  toFun w := ⟨bdySqRaw R S n w, bdySqRaw_mem w⟩
  map_add' w₁ w₂ := by ext ρ; simp [map_add]
  map_smul' r w := by ext ρ; simp [map_smul]

end CubicalClosure

section CollapseMap

variable (R : Type*) [CommRing R] (S : Type*) [Ring S] [Algebra R S]

private lemma fin_zero_lt_last {q : ℕ} : (0 : Fin (q + 2)) < Fin.last (q + 1) := by
  rw [Fin.lt_def]; simp

private lemma fin_eq_zero_of_add_zero (i j : Fin (0 + 1)) : i = j := by
  rw [Fin.eq_zero i, Fin.eq_zero j]

private def castPredMap {p q : ℕ} (B : Fin (p + 1) → Fin (q + 2))
    (hM : Monotone B) (hlt : B (Fin.last p) < Fin.last (q + 1)) : Fin (p + 1) → Fin (q + 1) :=
  fun i => (B i).castPred (ne_of_lt (lt_of_le_of_lt (hM (Fin.le_last i)) hlt))

private lemma castPredMap_mono {p q : ℕ} (B : Fin (p + 1) → Fin (q + 2))
    (hM : Monotone B) (hlt : B (Fin.last p) < Fin.last (q + 1)) :
    Monotone (castPredMap B hM hlt) :=
  fun _ _ hij => by rw [Fin.le_iff_val_le_val]; exact hM hij

private lemma castPredMap_zero {p q : ℕ} (B : Fin (p + 1) → Fin (q + 2))
    (hM : Monotone B) (h0 : B 0 = 0) (hlt : B (Fin.last p) < Fin.last (q + 1)) :
    castPredMap B hM hlt 0 = 0 := by
  ext; simp [castPredMap, h0]

private def castPredInitMap {p q : ℕ} (B : Fin (p + 2) → Fin (q + 2))
    (hM : Monotone B) (hlt : B (Fin.last p).castSucc < Fin.last (q + 1)) :
    Fin (p + 1) → Fin (q + 1) :=
  fun i => (B i.castSucc).castPred (ne_of_lt (lt_of_le_of_lt
    (hM (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i))) hlt))

private lemma castPredInitMap_mono {p q : ℕ} (B : Fin (p + 2) → Fin (q + 2))
    (hM : Monotone B) (hlt : B (Fin.last p).castSucc < Fin.last (q + 1)) :
    Monotone (castPredInitMap B hM hlt) :=
  fun _ _ hij => by rw [Fin.le_iff_val_le_val]; exact hM (Fin.castSucc_le_castSucc_iff.mpr hij)

private lemma castPredInitMap_zero {p q : ℕ} (B : Fin (p + 2) → Fin (q + 2))
    (hM : Monotone B) (h0 : B 0 = 0) (hlt : B (Fin.last p).castSucc < Fin.last (q + 1)) :
    castPredInitMap B hM hlt 0 = 0 := by
  ext; simp [castPredInitMap, h0]

/-- Given a monotone map `B : Fin (p + 1) → Fin (q + 1)` with `B 0 = 0`, collapse `TenPow R S p`
into `TenPow R S q` by multiplying slots in the same bucket and inserting `1` in empty buckets. -/
private noncomputable def collapseMap :
    ∀ {p q : ℕ} (B : Fin (p + 1) → Fin (q + 1)),
      Monotone B → B 0 = 0 → TenPow R S p →ₗ[R] TenPow R S q
  | 0, 0, _, _, _ => LinearMap.id
  | p + 1, 0, B, hM, h0 =>
      (collapseMap (B ∘ Fin.castSucc) (hM.comp Fin.strictMono_castSucc.monotone) h0).comp
        (mulLast R S (n := p))
  | p, q + 1, B, hM, h0 =>
      if hlt : B (Fin.last p) < Fin.last (q + 1) then
        (insOneAfter R S (m := q) (Fin.last q)).comp
          (collapseMap (castPredMap B hM hlt)
            (castPredMap_mono B hM hlt) (castPredMap_zero B hM h0 hlt))
      else
        match p, B, hM, h0, hlt with
        | 0, B, _, h0, hlt =>
            False.elim (hlt (by
              have : B (Fin.last 0) = 0 := h0
              rw [this]; exact fin_zero_lt_last))
        | p' + 1, B, hM, h0, _ =>
            if hlt2 : B (Fin.last p').castSucc < Fin.last (q + 1) then
              TensorProduct.map
                (collapseMap (castPredInitMap B hM hlt2)
                  (castPredInitMap_mono B hM hlt2) (castPredInitMap_zero B hM h0 hlt2))
                LinearMap.id
            else
              (collapseMap (B ∘ Fin.castSucc) (hM.comp Fin.strictMono_castSucc.monotone) h0).comp
                (mulLast R S (n := p'))
termination_by p q _ _ _ => p + q

private lemma collapseMap_congr {p q : ℕ} {B₁ B₂ : Fin (p + 1) → Fin (q + 1)}
    {hM₁ : Monotone B₁} {h0₁ : B₁ 0 = 0} {hM₂ : Monotone B₂} {h0₂ : B₂ 0 = 0}
    (heq : ∀ i, B₁ i = B₂ i) :
    collapseMap R S B₁ hM₁ h0₁ = collapseMap R S B₂ hM₂ h0₂ := by
  have hfun : B₁ = B₂ := funext heq
  subst hfun
  rfl

private lemma collapseMap_zero_zero (B : Fin 1 → Fin 1) (hM : Monotone B) (h0 : B 0 = 0) :
    collapseMap R S B hM h0 = LinearMap.id := by
  rw [collapseMap]

private lemma collapseMap_succ_zero {p : ℕ} (B : Fin (p + 2) → Fin 1)
    (hM : Monotone B) (h0 : B 0 = 0) :
    collapseMap R S B hM h0 =
      (collapseMap R S (B ∘ Fin.castSucc)
        (hM.comp Fin.strictMono_castSucc.monotone) (by simp [h0])).comp
        (mulLast R S (n := p)) := by
  rw [collapseMap]

private lemma collapseMap_lt {p q : ℕ} (B : Fin (p + 1) → Fin (q + 2))
    (hM : Monotone B) (h0 : B 0 = 0) (hlt : B (Fin.last p) < Fin.last (q + 1)) :
    collapseMap R S B hM h0 =
      (insOneAfter R S (m := q) (Fin.last q)).comp
        (collapseMap R S (castPredMap B hM hlt)
          (castPredMap_mono B hM hlt) (castPredMap_zero B hM h0 hlt)) := by
  rw [collapseMap, dif_pos hlt]

private lemma collapseMap_succ_succ_lt {p q : ℕ} (B : Fin (p + 2) → Fin (q + 2))
    (hM : Monotone B) (h0 : B 0 = 0)
    (hnot : ¬ B (Fin.last (p + 1)) < Fin.last (q + 1))
    (hlt2 : B (Fin.last p).castSucc < Fin.last (q + 1)) :
    collapseMap R S B hM h0 =
      TensorProduct.map
        (collapseMap R S (castPredInitMap B hM hlt2)
          (castPredInitMap_mono B hM hlt2) (castPredInitMap_zero B hM h0 hlt2))
        LinearMap.id := by
  rw [collapseMap, dif_neg hnot]
  exact dif_pos hlt2

private lemma collapseMap_succ_succ_ge {p q : ℕ} (B : Fin (p + 2) → Fin (q + 2))
    (hM : Monotone B) (h0 : B 0 = 0)
    (hnot : ¬ B (Fin.last (p + 1)) < Fin.last (q + 1))
    (hnot2 : ¬ B (Fin.last p).castSucc < Fin.last (q + 1)) :
    collapseMap R S B hM h0 =
      (collapseMap R S (B ∘ Fin.castSucc)
        (hM.comp Fin.strictMono_castSucc.monotone) (by simp [h0])).comp
        (mulLast R S (n := p)) := by
  rw [collapseMap, dif_neg hnot]
  exact dif_neg hnot2

private lemma collapseMap_id : ∀ {p : ℕ},
    collapseMap R S (id : Fin (p + 1) → Fin (p + 1)) monotone_id rfl = LinearMap.id
  | 0 => collapseMap_zero_zero R S _ _ _
  | p + 1 => by
      have hnot : ¬ (id : Fin (p + 2) → Fin (p + 2)) (Fin.last (p + 1)) < Fin.last (p + 1) :=
        lt_irrefl _
      have hlt2 : (id : Fin (p + 2) → Fin (p + 2)) (Fin.last p).castSucc < Fin.last (p + 1) :=
        Fin.castSucc_lt_last _
      rw [collapseMap_succ_succ_lt R S id monotone_id rfl hnot hlt2]
      rw [collapseMap_congr R S (B₂ := (id : Fin (p + 1) → Fin (p + 1))) (hM₂ := monotone_id)
        (h0₂ := rfl) (fun i => by ext; rfl)]
      rw [collapseMap_id]
      exact TensorProduct.map_id

private lemma collapseMap_smulLeft (a : S) :
    ∀ {p q : ℕ} (B : Fin (p + 1) → Fin (q + 1)) (hM : Monotone B) (h0 : B 0 = 0),
      (collapseMap R S B hM h0).comp (smulLeft R S a (n := p)) =
        (smulLeft R S a (n := q)).comp (collapseMap R S B hM h0)
  | 0, 0, B, hM, h0 => by rw [collapseMap_zero_zero]; rfl
  | p + 1, 0, B, hM, h0 => by
      rw [collapseMap_succ_zero]
      rw [LinearMap.comp_assoc, ← smulLeft_comp_mulLast, ← LinearMap.comp_assoc,
        collapseMap_smulLeft a (B ∘ Fin.castSucc) _ _, LinearMap.comp_assoc]
  | p, q + 1, B, hM, h0 => by
      by_cases hlt : B (Fin.last p) < Fin.last (q + 1)
      · rw [collapseMap_lt R S B hM h0 hlt]
        rw [LinearMap.comp_assoc, collapseMap_smulLeft a (castPredMap B hM hlt) _ _,
          ← LinearMap.comp_assoc, ← smulLeft_comp_insOneAfter, LinearMap.comp_assoc]
      · cases p with
        | zero =>
            exact False.elim (hlt (by rw [show B (Fin.last 0) = 0 from h0]; exact fin_zero_lt_last))
        | succ p' =>
            by_cases hlt2 : B (Fin.last p').castSucc < Fin.last (q + 1)
            · rw [collapseMap_succ_succ_lt R S B hM h0 hlt hlt2]
              apply TensorProduct.ext'
              intro x s
              change collapseMap R S _ _ _ (smulLeft R S a x) ⊗ₜ[R] s =
                smulLeft R S a (collapseMap R S _ _ _ x) ⊗ₜ[R] s
              congr 1
              exact LinearMap.congr_fun (collapseMap_smulLeft a (castPredInitMap B hM hlt2) _ _) x
            · rw [collapseMap_succ_succ_ge R S B hM h0 hlt hlt2]
              rw [LinearMap.comp_assoc, ← smulLeft_comp_mulLast, ← LinearMap.comp_assoc,
                collapseMap_smulLeft a (B ∘ Fin.castSucc) _ _, LinearMap.comp_assoc]
termination_by p q _ _ _ => p + q

private lemma collapseMap_smulRight (b : S) :
    ∀ {p q : ℕ} (B : Fin (p + 1) → Fin (q + 1)) (hM : Monotone B) (h0 : B 0 = 0),
      B (Fin.last p) = Fin.last q →
      (collapseMap R S B hM h0).comp (smulRight R S b (n := p)) =
        (smulRight R S b (n := q)).comp (collapseMap R S B hM h0)
  | 0, 0, B, hM, h0, _ => by rw [collapseMap_zero_zero]; rfl
  | p + 1, 0, B, hM, h0, _ => by
      rw [collapseMap_succ_zero]
      rw [LinearMap.comp_assoc, ← smulRight_comp_mulLast, ← LinearMap.comp_assoc,
        collapseMap_smulRight b (B ∘ Fin.castSucc) _ _ (Fin.eq_zero _), LinearMap.comp_assoc]
  | p, q + 1, B, hM, h0, hlast => by
      have hnot : ¬ B (Fin.last p) < Fin.last (q + 1) := by rw [hlast]; exact lt_irrefl _
      cases p with
      | zero =>
          have : (0 : Fin (q + 2)) = Fin.last (q + 1) := h0.symm.trans hlast
          exact False.elim (ne_of_lt fin_zero_lt_last this)
      | succ p' =>
          by_cases hlt2 : B (Fin.last p').castSucc < Fin.last (q + 1)
          · rw [collapseMap_succ_succ_lt R S B hM h0 hnot hlt2]
            apply TensorProduct.ext'
            intro x s
            rfl
          · rw [collapseMap_succ_succ_ge R S B hM h0 hnot hlt2]
            have hlast' : B (Fin.last p').castSucc = Fin.last (q + 1) :=
              le_antisymm (Fin.le_last _) (not_lt.mp hlt2)
            rw [LinearMap.comp_assoc, ← smulRight_comp_mulLast, ← LinearMap.comp_assoc,
              collapseMap_smulRight b (B ∘ Fin.castSucc) _ _ hlast', LinearMap.comp_assoc]
termination_by p q _ _ _ => p + q

/-- Merging the last two buckets in `Fin (q + 2) → Fin (q + 1)`. -/
private def surjLast {q : ℕ} (j : Fin (q + 2)) : Fin (q + 1) :=
  if h : j < Fin.last (q + 1) then j.castPred (ne_of_lt h) else Fin.last q

private lemma surjLast_mono {q : ℕ} : Monotone (surjLast (q := q)) := by
  intro i j hij
  unfold surjLast
  by_cases h1 : i < Fin.last (q + 1) <;> by_cases h2 : j < Fin.last (q + 1)
  · simp only [dif_pos h1, dif_pos h2, Fin.le_iff_val_le_val, Fin.coe_castPred]; exact hij
  · simp only [dif_pos h1, dif_neg h2]; exact Fin.le_last _
  · exact False.elim (h1 (lt_of_le_of_lt hij h2))
  · simp only [dif_neg h1, dif_neg h2]; exact le_refl _

private lemma surjLast_zero {q : ℕ} : surjLast (q := q) 0 = 0 := by
  unfold surjLast
  rw [dif_pos fin_zero_lt_last]
  rfl

private lemma mulLast_comp_collapseMap :
    ∀ {p q : ℕ} (B : Fin (p + 1) → Fin (q + 2)) (hM : Monotone B) (h0 : B 0 = 0),
      (mulLast R S (n := q)).comp (collapseMap R S B hM h0) =
        collapseMap R S (surjLast ∘ B) (surjLast_mono.comp hM) (by simp [h0, surjLast_zero])
  | p, q, B, hM, h0 => by
      by_cases hlt : B (Fin.last p) < Fin.last (q + 1)
      · rw [collapseMap_lt R S B hM h0 hlt, ← LinearMap.comp_assoc,
          mulLast_comp_insOneAfter_last, LinearMap.id_comp]
        refine collapseMap_congr R S fun i => ?_
        have hi : B i < Fin.last (q + 1) := lt_of_le_of_lt (hM (Fin.le_last i)) hlt
        simp [castPredMap, surjLast, hi]
      · cases p with
        | zero =>
            exact False.elim (hlt (by rw [show B (Fin.last 0) = 0 from h0]; exact fin_zero_lt_last))
        | succ p' =>
            by_cases hlt2 : B (Fin.last p').castSucc < Fin.last (q + 1)
            · rw [collapseMap_succ_succ_lt R S B hM h0 hlt hlt2]
              let B' := castPredInitMap B hM hlt2
              have hM' := castPredInitMap_mono B hM hlt2
              have h0' := castPredInitMap_zero B hM h0 hlt2
              by_cases hlast' : B' (Fin.last p') = Fin.last q
              · refine Eq.trans (show (mulLast R S (n := q)).comp
                    (TensorProduct.map (collapseMap R S B' hM' h0') LinearMap.id) =
                    (collapseMap R S B' hM' h0').comp (mulLast R S (n := p')) by
                  apply TensorProduct.ext'
                  intro x s
                  change mulLast R S (collapseMap R S B' hM' h0' x ⊗ₜ[R] s) =
                    collapseMap R S B' hM' h0' (mulLast R S (x ⊗ₜ[R] s))
                  rw [mulLast_tmul, mulLast_tmul]
                  exact (LinearMap.congr_fun
                    (collapseMap_smulRight R S s B' hM' h0' hlast') x).symm) ?_
                cases q with
                | zero =>
                    rw [collapseMap_succ_zero]
                    congr 1
                    exact collapseMap_congr R S fun i => fin_eq_zero_of_add_zero _ _
                | succ q' =>
                    have hnot1 : ¬ (surjLast ∘ B) (Fin.last (p' + 1)) < Fin.last (q' + 1) := by
                      have : B (Fin.last (p' + 1)) = Fin.last (q' + 2) :=
                        le_antisymm (Fin.le_last _) (not_lt.mp hlt)
                      simp [surjLast, this]
                    have hnot2 : ¬ (surjLast ∘ B) (Fin.last p').castSucc < Fin.last (q' + 1) := by
                      have : (surjLast ∘ B) (Fin.last p').castSucc = Fin.last (q' + 1) := by
                        simp only [Function.comp_apply, surjLast, dif_pos hlt2]
                        exact hlast'
                      rw [this]; exact lt_irrefl _
                    rw [collapseMap_succ_succ_ge R S (surjLast ∘ B) _ _ hnot1 hnot2]
                    congr 1
                    refine collapseMap_congr R S fun i => ?_
                    have hi : B i.castSucc < Fin.last (q' + 2) :=
                      lt_of_le_of_lt (hM (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i))) hlt2
                    simp [B', castPredInitMap, surjLast, hi]
              · cases q with
                | zero => exact False.elim (hlast' (fin_eq_zero_of_add_zero _ _))
                | succ q' =>
                    have hlt3 : B' (Fin.last p') < Fin.last (q' + 1) :=
                      lt_of_le_of_ne (Fin.le_last _) hlast'
                    have hnot1 : ¬ (surjLast ∘ B) (Fin.last (p' + 1)) < Fin.last (q' + 1) := by
                      have : B (Fin.last (p' + 1)) = Fin.last (q' + 2) :=
                        le_antisymm (Fin.le_last _) (not_lt.mp hlt)
                      simp [surjLast, this]
                    have hlt4 : (surjLast ∘ B) (Fin.last p').castSucc < Fin.last (q' + 1) := by
                      simp only [Function.comp_apply, surjLast, dif_pos hlt2]
                      exact hlt3
                    rw [collapseMap_succ_succ_lt R S (surjLast ∘ B) _ _ hnot1 hlt4]
                    rw [collapseMap_lt R S B' hM' h0' hlt3]
                    apply TensorProduct.ext'
                    intro x s
                    change mulLast R S ((insOneAfter R S (Fin.last q') (collapseMap R S _ _ _ x)) ⊗ₜ[R] s) =
                      collapseMap R S _ _ _ x ⊗ₜ[R] s
                    rw [insOneAfter_last]
                    let y : TenPow R S (q' + 1) :=
                      collapseMap R S (castPredMap B' hM' hlt3)
                        (castPredMap_mono B' hM' hlt3) (castPredMap_zero B' hM' h0' hlt3) x ⊗ₜ[R] (1 : S)
                    change mulLast R S (y ⊗ₜ[R] s) = collapseMap R S _ _ _ x ⊗ₜ[R] s
                    rw [mulLast_tmul]
                    change collapseMap R S _ _ _ x ⊗ₜ[R] ((1 : S) * s) = collapseMap R S _ _ _ x ⊗ₜ[R] s
                    rw [one_mul]
                    congr 1
                    exact LinearMap.congr_fun
                      (collapseMap_congr R S fun i => by
                        have hi : B i.castSucc < Fin.last (q' + 2) :=
                          lt_of_le_of_lt (hM (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i))) hlt2
                        ext; simp [B', castPredMap, castPredInitMap, surjLast, hi]) x
            · rw [collapseMap_succ_succ_ge R S B hM h0 hlt hlt2, ← LinearMap.comp_assoc,
                mulLast_comp_collapseMap (B ∘ Fin.castSucc) _ _]
              cases q with
              | zero =>
                  rw [collapseMap_succ_zero]
                  congr 1
              | succ q' =>
                  have hnot1 : ¬ (surjLast ∘ B) (Fin.last (p' + 1)) < Fin.last (q' + 1) := by
                    have : B (Fin.last (p' + 1)) = Fin.last (q' + 2) :=
                      le_antisymm (Fin.le_last _) (not_lt.mp hlt)
                    simp [surjLast, this]
                  have hnot2 : ¬ (surjLast ∘ B) (Fin.last p').castSucc < Fin.last (q' + 1) := by
                    have : B (Fin.last p').castSucc = Fin.last (q' + 2) :=
                      le_antisymm (Fin.le_last _) (not_lt.mp hlt2)
                    simp [surjLast, this]
                  rw [collapseMap_succ_succ_ge R S (surjLast ∘ B) _ _ hnot1 hnot2]
                  rfl
termination_by p _ _ _ _ => p

private lemma collapseMap_comp :
    ∀ {p q r : ℕ}
      (B : Fin (p + 1) → Fin (q + 1)) (hMB : Monotone B) (h0B : B 0 = 0)
      (C : Fin (q + 1) → Fin (r + 1)) (hMC : Monotone C) (h0C : C 0 = 0),
      (collapseMap R S C hMC h0C).comp (collapseMap R S B hMB h0B) =
        collapseMap R S (C ∘ B) (hMC.comp hMB) (by simp [h0B, h0C])
  | p, 0, 0, B, hMB, h0B, C, hMC, h0C => by
      rw [collapseMap_zero_zero R S C hMC h0C, LinearMap.id_comp]
      exact collapseMap_congr R S fun i => fin_eq_zero_of_add_zero _ _
  | p, q + 1, 0, B, hMB, h0B, C, hMC, h0C => by
      rw [collapseMap_succ_zero R S C hMC h0C]
      rw [LinearMap.comp_assoc, mulLast_comp_collapseMap,
        collapseMap_comp (surjLast ∘ B) _ _ (C ∘ Fin.castSucc) _ _]
      exact collapseMap_congr R S fun i => fin_eq_zero_of_add_zero _ _
  | p, q, r + 1, B, hMB, h0B, C, hMC, h0C => by
      by_cases hltC : C (Fin.last q) < Fin.last (r + 1)
      · rw [collapseMap_lt R S C hMC h0C hltC, LinearMap.comp_assoc,
          collapseMap_comp B hMB h0B (castPredMap C hMC hltC) _ _]
        have hltCB : (C ∘ B) (Fin.last p) < Fin.last (r + 1) :=
          lt_of_le_of_lt (hMC (Fin.le_last _)) hltC
        rw [collapseMap_lt R S (C ∘ B) _ _ hltCB]
        congr 1
      · cases q with
        | zero =>
            exact False.elim (hltC (by rw [show C (Fin.last 0) = 0 from h0C]; exact fin_zero_lt_last))
        | succ q' =>
            by_cases hltC2 : C (Fin.last q').castSucc < Fin.last (r + 1)
            · rw [collapseMap_succ_succ_lt R S C hMC h0C hltC hltC2]
              let C' := castPredInitMap C hMC hltC2
              have hMC' := castPredInitMap_mono C hMC hltC2
              have h0C' := castPredInitMap_zero C hMC h0C hltC2
              by_cases hltB : B (Fin.last p) < Fin.last (q' + 1)
              · rw [collapseMap_lt R S B hMB h0B hltB]
                have hltCB : (C ∘ B) (Fin.last p) < Fin.last (r + 1) := by
                  have hle : B (Fin.last p) ≤ (Fin.last q').castSucc := by
                    rw [Fin.le_iff_val_le_val]; rw [Fin.lt_def] at hltB; simp at hltB ⊢; omega
                  exact lt_of_le_of_lt (hMC hle) hltC2
                rw [collapseMap_lt R S (C ∘ B) _ _ hltCB]
                ext x
                change TensorProduct.map (collapseMap R S C' hMC' h0C') LinearMap.id
                    (insOneAfter R S (Fin.last q')
                      (collapseMap R S (castPredMap B hMB hltB)
                        (castPredMap_mono B hMB hltB) (castPredMap_zero B hMB h0B hltB) x)) =
                  insOneAfter R S (Fin.last r)
                    (collapseMap R S (castPredMap (C ∘ B) (hMC.comp hMB) hltCB)
                      (castPredMap_mono _ _ hltCB) (castPredMap_zero _ _ (by simp [h0B, h0C]) hltCB) x)
                rw [insOneAfter_last, insOneAfter_last]
                change collapseMap R S C' hMC' h0C'
                    (collapseMap R S (castPredMap B hMB hltB)
                      (castPredMap_mono B hMB hltB) (castPredMap_zero B hMB h0B hltB) x) ⊗ₜ[R] (1 : S) =
                  collapseMap R S (castPredMap (C ∘ B) (hMC.comp hMB) hltCB)
                    (castPredMap_mono _ _ hltCB) (castPredMap_zero _ _ (by simp [h0B, h0C]) hltCB) x ⊗ₜ[R] (1 : S)
                congr 1
                have hcomp := LinearMap.congr_fun
                  (collapseMap_comp (castPredMap B hMB hltB)
                    (castPredMap_mono B hMB hltB) (castPredMap_zero B hMB h0B hltB) C' hMC' h0C') x
                simp only [LinearMap.comp_apply] at hcomp
                rw [hcomp]
                refine LinearMap.congr_fun (collapseMap_congr R S fun i => ?_) x
                have hi : B i < Fin.last (q' + 1) := lt_of_le_of_lt (hMB (Fin.le_last i)) hltB
                have hcast : ((B i).castPred (ne_of_lt hi)).castSucc = B i := Fin.castSucc_castPred _ _
                ext; simp [C', castPredMap, castPredInitMap, hcast]
              · cases p with
                | zero =>
                    exact False.elim (hltB (by rw [show B (Fin.last 0) = 0 from h0B]; exact fin_zero_lt_last))
                | succ p' =>
                    by_cases hltB2 : B (Fin.last p').castSucc < Fin.last (q' + 1)
                    · rw [collapseMap_succ_succ_lt R S B hMB h0B hltB hltB2]
                      have hnotCB : ¬ (C ∘ B) (Fin.last (p' + 1)) < Fin.last (r + 1) := by
                        have hBl : B (Fin.last (p' + 1)) = Fin.last (q' + 1) :=
                          le_antisymm (Fin.le_last _) (not_lt.mp hltB)
                        have hCl : C (Fin.last (q' + 1)) = Fin.last (r + 1) :=
                          le_antisymm (Fin.le_last _) (not_lt.mp hltC)
                        simp [hBl, hCl]
                      have hltCB2 : (C ∘ B) (Fin.last p').castSucc < Fin.last (r + 1) := by
                        have hle : B (Fin.last p').castSucc ≤ (Fin.last q').castSucc := by
                          rw [Fin.le_iff_val_le_val]; rw [Fin.lt_def] at hltB2; simp at hltB2 ⊢; omega
                        exact lt_of_le_of_lt (hMC hle) hltC2
                      rw [collapseMap_succ_succ_lt R S (C ∘ B) _ _ hnotCB hltCB2]
                      apply TensorProduct.ext'
                      intro x s
                      change collapseMap R S C' hMC' h0C'
                          (collapseMap R S (castPredInitMap B hMB hltB2) _ _ x) ⊗ₜ[R] s =
                        collapseMap R S (castPredInitMap (C ∘ B) _ hltCB2) _ _ x ⊗ₜ[R] s
                      congr 1
                      have hcomp := LinearMap.congr_fun
                        (collapseMap_comp (castPredInitMap B hMB hltB2)
                          (castPredInitMap_mono B hMB hltB2) (castPredInitMap_zero B hMB h0B hltB2)
                          C' hMC' h0C') x
                      simp only [LinearMap.comp_apply] at hcomp
                      rw [hcomp]
                      refine LinearMap.congr_fun (collapseMap_congr R S fun i => ?_) x
                      have hi : B i.castSucc < Fin.last (q' + 1) :=
                        lt_of_le_of_lt (hMB (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i))) hltB2
                      have hcast : ((B i.castSucc).castPred (ne_of_lt hi)).castSucc = B i.castSucc :=
                        Fin.castSucc_castPred _ _
                      ext; simp [C', castPredInitMap, hcast]
                    · rw [collapseMap_succ_succ_ge R S B hMB h0B hltB hltB2]
                      have hnotCB : ¬ (C ∘ B) (Fin.last (p' + 1)) < Fin.last (r + 1) := by
                        have hBl : B (Fin.last (p' + 1)) = Fin.last (q' + 1) :=
                          le_antisymm (Fin.le_last _) (not_lt.mp hltB)
                        have hCl : C (Fin.last (q' + 1)) = Fin.last (r + 1) :=
                          le_antisymm (Fin.le_last _) (not_lt.mp hltC)
                        simp [hBl, hCl]
                      have hnotCB2 : ¬ (C ∘ B) (Fin.last p').castSucc < Fin.last (r + 1) := by
                        have hBl : B (Fin.last p').castSucc = Fin.last (q' + 1) :=
                          le_antisymm (Fin.le_last _) (not_lt.mp hltB2)
                        have hCl : C (Fin.last (q' + 1)) = Fin.last (r + 1) :=
                          le_antisymm (Fin.le_last _) (not_lt.mp hltC)
                        simp [hBl, hCl]
                      rw [collapseMap_succ_succ_ge R S (C ∘ B) _ _ hnotCB hnotCB2]
                      ext x
                      have hrec := LinearMap.congr_fun
                        (collapseMap_comp (B ∘ Fin.castSucc)
                          (hMB.comp Fin.strictMono_castSucc.monotone) h0B C hMC h0C)
                        (mulLast R S (n := p') x)
                      rw [collapseMap_succ_succ_lt R S C hMC h0C hltC hltC2] at hrec
                      exact hrec
            · rw [collapseMap_succ_succ_ge R S C hMC h0C hltC hltC2,
                LinearMap.comp_assoc, mulLast_comp_collapseMap,
                collapseMap_comp (surjLast ∘ B) _ _ (C ∘ Fin.castSucc) _ _]
              refine collapseMap_congr R S fun i => ?_
              simp only [Function.comp_apply, surjLast]
              split_ifs with hi
              · rw [Fin.castSucc_castPred]
              · have hBi : B i = Fin.last (q' + 1) := le_antisymm (Fin.le_last _) (not_lt.mp hi)
                have hCl1 : C (Fin.last (q' + 1)) = Fin.last (r + 1) :=
                  le_antisymm (Fin.le_last _) (not_lt.mp hltC)
                have hCl2 : C (Fin.last q').castSucc = Fin.last (r + 1) :=
                  le_antisymm (Fin.le_last _) (not_lt.mp hltC2)
                rw [hBi, hCl1, hCl2]
termination_by p q r _ _ _ _ _ _ => p + q + r

/-- The monotone surjection `Fin (p + 2) → Fin (p + 1)` merging `k` and `k + 1`. -/
private def surjSlot {p : ℕ} (k : Fin (p + 1)) (i : Fin (p + 2)) : Fin (p + 1) :=
  if h : i ≤ k.castSucc then
    i.castPred (ne_of_lt (lt_of_le_of_lt h (Fin.castSucc_lt_last k)))
  else
    i.pred (by intro h0; subst h0; exact h (Fin.zero_le _))

private lemma surjSlot_mono {p : ℕ} (k : Fin (p + 1)) : Monotone (surjSlot k) := by
  intro i j hij
  unfold surjSlot
  by_cases h1 : i ≤ k.castSucc <;> by_cases h2 : j ≤ k.castSucc
  · rw [dif_pos h1, dif_pos h2, Fin.le_iff_val_le_val, Fin.coe_castPred, Fin.coe_castPred]
    exact hij
  · rw [dif_pos h1, dif_neg h2, Fin.le_iff_val_le_val, Fin.coe_castPred, Fin.val_pred]
    have hi : i.val ≤ k.val := h1
    have hj : k.val < j.val := not_le.mp h2
    omega
  · exact False.elim (h1 (le_trans hij h2))
  · rw [dif_neg h1, dif_neg h2, Fin.le_iff_val_le_val, Fin.val_pred, Fin.val_pred]
    have hij' : i.val ≤ j.val := hij
    omega

private lemma surjSlot_zero {p : ℕ} (k : Fin (p + 1)) : surjSlot k 0 = 0 := by
  unfold surjSlot
  rw [dif_pos (Fin.zero_le _)]
  rfl

private lemma collapseMap_surjSlot :
    ∀ {p : ℕ} (k : Fin (p + 1)),
      collapseMap R S (surjSlot k) (surjSlot_mono k) (surjSlot_zero k) = mulSlot R S k
  | 0, k => by
      rw [Fin.eq_zero k, collapseMap_succ_zero, collapseMap_zero_zero, LinearMap.id_comp]
      change mulLast R S = mulSlot R S (Fin.last 0)
      rw [mulSlot_last]
  | p + 1, k => by
      refine Fin.lastCases ?_ ?_ k
      · rw [mulSlot_last]
        have hnot1 : ¬ surjSlot (Fin.last (p + 1)) (Fin.last (p + 2)) < Fin.last (p + 1) := by
          unfold surjSlot
          have hgt : ¬ Fin.last (p + 2) ≤ (Fin.last (p + 1)).castSucc := by
            rw [not_le, Fin.lt_def]; simp
          rw [dif_neg hgt]; exact lt_irrefl _
        have hnot2 : ¬ surjSlot (Fin.last (p + 1)) (Fin.last (p + 1)).castSucc < Fin.last (p + 1) := by
          unfold surjSlot
          rw [dif_pos (le_refl _)]; exact lt_irrefl _
        rw [collapseMap_succ_succ_ge R S _ _ _ hnot1 hnot2]
        rw [collapseMap_congr R S (B₂ := (id : Fin (p + 2) → Fin (p + 2))) (hM₂ := monotone_id)
          (h0₂ := rfl) (fun i => by
            simp only [Function.comp_apply, surjSlot, id_eq,
              dif_pos (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i))]
            ext; rfl)]
        rw [collapseMap_id, LinearMap.id_comp]
      · intro k'
        rw [mulSlot_castSucc]
        have hnot1 : ¬ surjSlot k'.castSucc (Fin.last (p + 2)) < Fin.last (p + 1) := by
          unfold surjSlot
          have hgt : ¬ Fin.last (p + 2) ≤ k'.castSucc.castSucc := by
            rw [not_le, Fin.lt_def]; simp; omega
          rw [dif_neg hgt]; exact lt_irrefl _
        have hlt2 : surjSlot k'.castSucc (Fin.last (p + 1)).castSucc < Fin.last (p + 1) := by
          unfold surjSlot
          have hgt : ¬ (Fin.last (p + 1)).castSucc ≤ k'.castSucc.castSucc := by
            rw [not_le, Fin.lt_def]; simp
          rw [dif_neg hgt, Fin.lt_def]; simp
        rw [collapseMap_succ_succ_lt R S _ _ _ hnot1 hlt2]
        congr 1
        rw [← collapseMap_surjSlot k']
        refine collapseMap_congr R S fun i => ?_
        ext
        simp only [castPredInitMap, surjSlot, Fin.coe_castPred]
        by_cases hi : i ≤ k'.castSucc
        · have hi' : i.castSucc ≤ k'.castSucc.castSucc := Fin.castSucc_le_castSucc_iff.mpr hi
          simp [hi, hi']
        · have hi' : ¬ i.castSucc ≤ k'.castSucc.castSucc :=
            fun h => hi (Fin.castSucc_le_castSucc_iff.mp h)
          simp [hi, hi']

private lemma collapseMap_eq_comp_mulSlot {p q : ℕ}
    (B : Fin (p + 2) → Fin (q + 1)) (hM : Monotone B) (h0 : B 0 = 0)
    (k : Fin (p + 1)) (hk : B k.castSucc = B k.succ) :
    collapseMap R S B hM h0 =
      (collapseMap R S (B ∘ k.succ.succAbove)
        (hM.comp (Fin.strictMono_succAbove _).monotone)
        (by
          have hne : (0 : Fin (p + 1)).castSucc < k.succ := Fin.succ_pos k
          simp [Fin.succAbove_of_castSucc_lt _ _ hne, h0])).comp
        (mulSlot R S k) := by
  rw [← collapseMap_surjSlot R S k, collapseMap_comp]
  refine collapseMap_congr R S fun i => ?_
  simp only [Function.comp_apply, surjSlot]
  split_ifs with hle
  · have hlt : (i.castPred (ne_of_lt (lt_of_le_of_lt hle (Fin.castSucc_lt_last k)))).castSucc < k.succ := by
      rw [Fin.castSucc_castPred]; exact lt_of_le_of_lt hle Fin.castSucc_lt_succ
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt, Fin.castSucc_castPred]
  · have hgt : k.castSucc < i := not_le.mp hle
    by_cases heq : i = k.succ
    · subst heq
      have hlt : (k.succ.pred (Fin.succ_ne_zero k)).castSucc < k.succ := by
        simp
      rw [Fin.succAbove_of_castSucc_lt _ _ hlt, Fin.pred_succ]
      exact hk.symm
    · have hi0 : i ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hgt)
      have hge : k.succ ≤ (i.pred hi0).castSucc := by
        rw [Fin.le_iff_val_le_val]; simp
        have h1 : k.val < i.val := hgt
        have h2 : i.val ≠ k.val + 1 := fun h => heq (Fin.ext h)
        omega
      rw [Fin.succAbove_of_le_castSucc _ _ hge, Fin.succ_pred]

/-- The monotone injection `Fin (p + 1) → Fin (p + 2)` skipping `j.succ`. -/
private def injAfter {p : ℕ} (j : Fin (p + 1)) (i : Fin (p + 1)) : Fin (p + 2) :=
  j.succ.succAbove i

private lemma injAfter_mono {p : ℕ} (j : Fin (p + 1)) : Monotone (injAfter j) :=
  (Fin.strictMono_succAbove _).monotone

private lemma injAfter_zero {p : ℕ} (j : Fin (p + 1)) : injAfter j 0 = 0 := by
  unfold injAfter
  rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.succ_pos j)]
  rfl

private lemma collapseMap_injAfter :
    ∀ {p : ℕ} (j : Fin (p + 1)),
      collapseMap R S (injAfter j) (injAfter_mono j) (injAfter_zero j) = insOneAfter R S j
  | 0, j => by
      rw [Fin.eq_zero j]
      have hlt : injAfter (0 : Fin 1) (Fin.last 0) < Fin.last 1 := by
        simp [injAfter, Fin.last]
      rw [collapseMap_lt R S _ _ _ hlt]
      rw [collapseMap_congr R S (B₂ := (id : Fin 1 → Fin 1)) (hM₂ := monotone_id)
        (h0₂ := rfl) (fun i => fin_eq_zero_of_add_zero _ _)]
      rw [collapseMap_id, LinearMap.comp_id]
      rfl
  | p + 1, j => by
      refine Fin.lastCases ?_ ?_ j
      · have hlt : injAfter (Fin.last (p + 1)) (Fin.last (p + 1)) < Fin.last (p + 2) := by
          unfold injAfter
          rw [Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ]
          exact Fin.castSucc_lt_last _
        rw [collapseMap_lt R S _ _ _ hlt]
        rw [collapseMap_congr R S (B₂ := (id : Fin (p + 2) → Fin (p + 2))) (hM₂ := monotone_id)
          (h0₂ := rfl) (fun i => by ext; simp [castPredMap, injAfter])]
        rw [collapseMap_id, LinearMap.comp_id]
      · intro j'
        rw [insOneAfter_castSucc]
        have hnot1 : ¬ injAfter j'.castSucc (Fin.last (p + 1)) < Fin.last (p + 2) := by
          unfold injAfter
          have hge : j'.castSucc.succ ≤ (Fin.last (p + 1)).castSucc := by
            rw [Fin.le_iff_val_le_val]; simp; omega
          rw [Fin.succAbove_of_le_castSucc _ _ hge]
          exact lt_irrefl _
        have hlt2 : injAfter j'.castSucc (Fin.last p).castSucc < Fin.last (p + 2) := by
          unfold injAfter
          by_cases h : (Fin.last p).castSucc.castSucc < j'.castSucc.succ
          · rw [Fin.succAbove_of_castSucc_lt _ _ h]
            exact Fin.castSucc_lt_last _
          · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp h)]
            rw [Fin.lt_def]; simp
        rw [collapseMap_succ_succ_lt R S _ _ _ hnot1 hlt2]
        congr 1
        rw [← collapseMap_injAfter j']
        refine collapseMap_congr R S fun i => ?_
        ext
        simp only [castPredInitMap, Fin.coe_castPred]
        unfold injAfter
        by_cases hi : i.castSucc < j'.succ
        · have hi' : i.castSucc.castSucc < j'.castSucc.succ := by
            rw [Fin.lt_def] at hi ⊢; simp at hi ⊢; exact hi
          simp [Fin.succAbove_of_castSucc_lt _ _ hi, Fin.succAbove_of_castSucc_lt _ _ hi']
        · have hi' : j'.castSucc.succ ≤ i.castSucc.castSucc := by
            rw [not_lt, Fin.le_iff_val_le_val] at hi
            rw [Fin.le_iff_val_le_val]; simp at hi ⊢; exact hi
          simp [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hi),
            Fin.succAbove_of_le_castSucc _ _ hi']

end CollapseMap

section CubePullback

private lemma card_filter_val_lt {n : ℕ} (k : ℕ) (hk : k ≤ n) :
    (Finset.univ.filter (fun t : Fin n => t.val < k)).card = k := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hfilt : Finset.univ.filter (fun t : Fin n => t.val < k + 1) =
          insert ⟨k, hk⟩ (Finset.univ.filter (fun t : Fin n => t.val < k)) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      rw [hfilt, Finset.card_insert_of_notMem (by simp), ih (Nat.le_of_succ_le hk)]

private lemma card_filter_val_le {n : ℕ} (r : Fin n) :
    (Finset.univ.filter (fun t : Fin n => t.val ≤ r.val)).card = r.val + 1 := by
  have hfilt : Finset.univ.filter (fun t : Fin n => t.val ≤ r.val) =
      Finset.univ.filter (fun t : Fin n => t.val < r.val + 1) := by
    ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [hfilt, card_filter_val_lt (r.val + 1) r.isLt]

/-- The `n`-cube poset `Bool^n`. -/
private abbrev Cube (n : ℕ) : Type := Fin n → Bool

/-- Monotone maps `Cube m → Cube n`. -/
private abbrev CubeMap (m n : ℕ) : Type := { f : Cube m → Cube n // Monotone f }

private def CubeMap.id (n : ℕ) : CubeMap n n := ⟨_root_.id, monotone_id⟩

private def CubeMap.comp {l m n : ℕ} (g : CubeMap m n) (f : CubeMap l m) : CubeMap l n :=
  ⟨g.1 ∘ f.1, g.2.comp f.2⟩

/-- The maximal chain in `Cube m` corresponding to a permutation `τ : Perm (Fin m)`. -/
private def chainOfPerm {m : ℕ} (τ : Equiv.Perm (Fin m)) (k : Fin (m + 1)) : Cube m :=
  fun i => decide ((τ.symm i).val < k.val)

private lemma chainOfPerm_mono {m : ℕ} (τ : Equiv.Perm (Fin m)) : Monotone (chainOfPerm τ) := by
  intro k₁ k₂ hle i
  unfold chainOfPerm
  by_cases h1 : (τ.symm i).val < k₁.val
  · have h2 : (τ.symm i).val < k₂.val := lt_of_lt_of_le h1 hle
    simp [h1, h2]
  · simp [h1]

/-- For a monotone chain `c : Fin (m + 1) → Cube n`, the bucket of coordinate `j` is the number
of steps `k` where `c k j = false`. -/
private def bucketOf {m n : ℕ} (c : Fin (m + 1) → Cube n) (j : Fin n) : Fin (m + 2) :=
  ⟨(Finset.univ.filter (fun k : Fin (m + 1) => c k j = false)).card,
    Nat.lt_succ_of_le (le_trans (Finset.card_filter_le _ _) (by simp))⟩

private lemma bucketOf_spec {m n : ℕ} (c : Fin (m + 1) → Cube n) (hc : Monotone c)
    (j : Fin n) (k : Fin (m + 1)) :
    c k j = false ↔ k.val < (bucketOf c j).val := by
  have hmono : ∀ a b : Fin (m + 1), a ≤ b → c b j = false → c a j = false := by
    intro a b hab hb
    have hle : c a j ≤ c b j := hc hab j
    rw [hb] at hle
    cases h : c a j
    · rfl
    · rw [h] at hle; exact False.elim (Bool.noConfusion (hle rfl))
  let S := Finset.univ.filter (fun r : Fin (m + 1) => c r j = false)
  have hS : ∀ r : Fin (m + 1), r ∈ S ↔ r.val < S.card := by
    intro r
    constructor
    · intro hr
      have hsub : Finset.univ.filter (fun t : Fin (m + 1) => t.val ≤ r.val) ⊆ S := by
        intro t ht
        rw [Finset.mem_filter] at ht hr ⊢
        exact ⟨Finset.mem_univ _, hmono t r ht.2 hr.2⟩
      have hle := Finset.card_le_card hsub
      rw [card_filter_val_le r] at hle
      omega
    · intro hlt
      by_contra hnot
      have hsub : S ⊆ Finset.univ.filter (fun t : Fin (m + 1) => t.val < r.val) := by
        intro t ht
        rw [Finset.mem_filter] at ht ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        by_contra hge
        have hle : r ≤ t := not_lt.mp hge
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmono r t hle ht.2⟩)
      have hle := Finset.card_le_card hsub
      rw [card_filter_val_lt r.val (Nat.le_of_lt r.isLt)] at hle
      omega
  have := hS k
  simpa [S, bucketOf] using this

/-- Extend a bucket assignment `b : Fin n → Fin (m + 2)` to `Fin (n + 2) → Fin (m + 2)` by
sending `0 ↦ 0` and `Fin.last (n + 1) ↦ Fin.last (m + 1)`. -/
private def extBucket {m n : ℕ} (b : Fin n → Fin (m + 2)) (i : Fin (n + 2)) : Fin (m + 2) :=
  Fin.cases 0 (fun j => Fin.lastCases (Fin.last (m + 1)) b j) i

private lemma extBucket_zero {m n : ℕ} (b : Fin n → Fin (m + 2)) :
    extBucket b 0 = 0 := rfl

private lemma extBucket_last {m n : ℕ} (b : Fin n → Fin (m + 2)) :
    extBucket b (Fin.last (n + 1)) = Fin.last (m + 1) := by
  have h : Fin.last (n + 1) = (Fin.last n).succ := rfl
  rw [h, extBucket, Fin.cases_succ, Fin.lastCases_last]

private lemma extBucket_mid {m n : ℕ} (b : Fin n → Fin (m + 2)) (j : Fin n) :
    extBucket b j.castSucc.succ = b j := by
  simp [extBucket]

private lemma extBucket_mono {m n : ℕ} (b : Fin n → Fin (m + 2)) (hb : Monotone b) :
    Monotone (extBucket b) := by
  intro i₁ i₂ hle
  refine Fin.cases ?_ (fun j₁ => ?_) i₁ hle
  · intro _; simp [extBucket]
  · refine Fin.cases ?_ (fun j₂ hle' => ?_) i₂
    · intro h; exact False.elim (not_lt_of_ge h (Fin.succ_pos j₁))
    · have hle'' : j₁ ≤ j₂ := Fin.succ_le_succ_iff.mp hle'
      simp only [extBucket, Fin.cases_succ]
      refine Fin.lastCases ?_ (fun k₁ => ?_) j₁ hle''
      · intro h
        have hj₂ : j₂ = Fin.last n := le_antisymm (Fin.le_last _) h
        subst hj₂; simp
      · refine Fin.lastCases ?_ (fun k₂ hle''' => ?_) j₂
        · intro _; simp only [Fin.lastCases_castSucc, Fin.lastCases_last]; exact Fin.le_last _
        · simp only [Fin.lastCases_castSucc]
          exact hb (Fin.castSucc_le_castSucc_iff.mp hle''')

/-- Every function `b : Fin n → Fin (m + 2)` can be sorted by some permutation `π`. -/
private lemma exists_perm_monotone :
    ∀ {m n : ℕ} (b : Fin n → Fin (m + 2)), ∃ π : Equiv.Perm (Fin n), Monotone (b ∘ π)
  | _, 0, _ => ⟨1, fun i => Fin.elim0 i⟩
  | m, n + 1, b => by
      obtain ⟨j₀, _, hmin⟩ := Finset.exists_min_image Finset.univ b Finset.univ_nonempty
      obtain ⟨ρ, hρ⟩ := exists_perm_monotone (b ∘ j₀.succAbove)
      refine ⟨permCons j₀ ρ, ?_⟩
      intro x y hxy
      refine Fin.cases ?_ (fun x' => ?_) x hxy
      · intro _
        exact hmin (permCons j₀ ρ y) (Finset.mem_univ _)
      · refine Fin.cases ?_ (fun y' hxy' => ?_) y
        · intro h; exact False.elim (not_lt_of_ge h (Fin.succ_pos x'))
        · exact hρ (Fin.succ_le_succ_iff.mp hxy')

private noncomputable def sortPerm {m n : ℕ} (b : Fin n → Fin (m + 2)) : Equiv.Perm (Fin n) :=
  Classical.choose (exists_perm_monotone b)

private lemma sortPerm_mono {m n : ℕ} (b : Fin n → Fin (m + 2)) :
    Monotone (b ∘ sortPerm b) :=
  Classical.choose_spec (exists_perm_monotone b)

/-- Inversion count of a permutation on `Fin n`. -/
private def invCount {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ σ p.2 < σ p.1)).card

private lemma invCount_eq_zero_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    invCount σ = 0 → σ = 1 := by
  intro h0
  have hmono : StrictMono σ := by
    intro i j hij
    have hnot : ¬ (i < j ∧ σ j < σ i) := by
      intro h
      have hmem : (i, j) ∈ Finset.univ.filter
          (fun p : Fin n × Fin n => p.1 < p.2 ∧ σ p.2 < σ p.1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      have hpos : 0 < invCount σ := Finset.card_pos.mpr ⟨(i, j), hmem⟩
      omega
    have hle : σ i ≤ σ j := not_lt.mp fun h => hnot ⟨hij, h⟩
    exact lt_of_le_of_ne hle (fun heq => ne_of_lt hij (σ.injective heq))
  have hge : ∀ i : Fin n, i.val ≤ (σ i).val := by
    cases n with
    | zero => intro i; exact Fin.elim0 i
    | succ n' =>
        intro i
        induction i using Fin.induction with
        | zero => exact Nat.zero_le _
        | succ j ih =>
            have hlt : (σ j.castSucc).val < (σ j.succ).val := hmono Fin.castSucc_lt_succ
            simp at ih ⊢; omega
  have hle : ∀ i : Fin n, (σ i).val ≤ i.val := by
    intro i
    by_contra hgt
    rw [not_le] at hgt
    have hsum1 : ∑ j : Fin n, (σ j).val = ∑ j : Fin n, j.val :=
      Equiv.sum_comp σ (fun j : Fin n => j.val)
    have hsum2 : ∑ j : Fin n, j.val < ∑ j : Fin n, (σ j).val :=
      Finset.sum_lt_sum (fun j _ => hge j) ⟨i, Finset.mem_univ _, hgt⟩
    omega
  refine Equiv.ext fun i => Fin.ext (le_antisymm (hle i) (hge i))

private lemma exists_adj_descent {n : ℕ} (σ : Equiv.Perm (Fin n)) (hpos : 0 < invCount σ) :
    ∃ k : Fin (n - 1), σ ⟨k.val + 1, by omega⟩ < σ ⟨k.val, by omega⟩ := by
  by_contra hno
  push Not at hno
  have hmono : Monotone σ := by
    intro i j hij
    have hstep : ∀ d : ℕ, ∀ (a : Fin n) (ha : a.val + d < n), σ a ≤ σ ⟨a.val + d, ha⟩ := by
      intro d
      induction d with
      | zero => intro a _; exact le_refl _
      | succ d ih =>
          intro a ha
          have ha' : a.val + d < n := by omega
          have h1 := ih a ha'
          have h2 := hno ⟨a.val + d, by omega⟩
          exact le_trans h1 h2
    have hd : i.val + (j.val - i.val) < n := by
      have : i.val ≤ j.val := hij; have := j.isLt; omega
    have h := hstep (j.val - i.val) i hd
    have heq : (⟨i.val + (j.val - i.val), hd⟩ : Fin n) = j := by
      ext; have : i.val ≤ j.val := hij; simp; omega
    rwa [heq] at h
  have h0 : invCount σ = 0 := by
    unfold invCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ h
    exact not_lt_of_ge (hmono (le_of_lt h.1)) h.2
  omega

private lemma invCount_mul_swap_lt {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin (n - 1))
    (hdesc : σ ⟨k.val + 1, by omega⟩ < σ ⟨k.val, by omega⟩) :
    invCount (σ * Equiv.swap ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩) < invCount σ := by
  let a : Fin n := ⟨k.val, by omega⟩
  let b : Fin n := ⟨k.val + 1, by omega⟩
  let sw := Equiv.swap a b
  let S₁ := Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ (σ * sw) p.2 < (σ * sw) p.1)
  let S₂ := Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ σ p.2 < σ p.1)
  have hab : a < b := by rw [Fin.lt_def]; simp [a, b]
  have hmem_ab : (a, b) ∈ S₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, hdesc⟩
  have hnot_ab : (a, b) ∉ S₁ := by
    intro h
    have hlt := (Finset.mem_filter.mp h).2.2
    simp only [Equiv.Perm.mul_apply, sw, Equiv.swap_apply_left, Equiv.swap_apply_right] at hlt
    exact lt_asymm hdesc hlt
  have hmap : ∀ p ∈ S₁, (sw p.1, sw p.2) ∈ S₂ ∧ (sw p.1, sw p.2) ≠ (a, b) := by
    intro p hp
    obtain ⟨_, hlt1, hlt2⟩ := Finset.mem_filter.mp hp
    have hne : p ≠ (a, b) := fun h => hnot_ab (h ▸ hp)
    have hlt_sw : sw p.1 < sw p.2 := by
      by_cases h1 : p.1 = a
      · have h2 : p.2 ≠ b := fun h2 => hne (Prod.ext h1 h2)
        have hgt : b < p.2 := by
          rw [Fin.lt_def] at hlt1 ⊢
          have hne' : p.2.val ≠ k.val + 1 := fun h => h2 (Fin.ext h)
          rw [h1] at hlt1; simp [a, b] at hlt1 ⊢; omega
        rw [h1, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne (ne_of_gt (lt_trans hab hgt)) (ne_of_gt hgt)]
        exact hgt
      · by_cases h1b : p.1 = b
        · have hgt : b < p.2 := h1b ▸ hlt1
          rw [h1b, Equiv.swap_apply_right,
            Equiv.swap_apply_of_ne_of_ne (ne_of_gt (lt_trans hab hgt)) (ne_of_gt hgt)]
          exact lt_trans hab hgt
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h1b]
          by_cases h2 : p.2 = a
          · rw [h2, Equiv.swap_apply_left]; exact lt_trans (h2 ▸ hlt1) hab
          · by_cases h2b : p.2 = b
            · have hlt_a : p.1 < a := by
                rw [Fin.lt_def] at hlt1 ⊢
                have hne' : p.1.val ≠ k.val := fun h => h1 (Fin.ext h)
                rw [h2b] at hlt1; simp [a, b] at hlt1 ⊢; omega
              rw [h2b, Equiv.swap_apply_right]; exact hlt_a
            · rw [Equiv.swap_apply_of_ne_of_ne h2 h2b]; exact hlt1
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_sw, hlt2⟩, ?_⟩
    intro heq
    have h1 : sw p.1 = a := congrArg Prod.fst heq
    have h2 : sw p.2 = b := congrArg Prod.snd heq
    have hp1 : p.1 = b := sw.injective (h1.trans (Equiv.swap_apply_right a b).symm)
    have hp2 : p.2 = a := sw.injective (h2.trans (Equiv.swap_apply_left a b).symm)
    rw [hp1, hp2] at hlt1
    exact lt_asymm hab hlt1
  have hcard : S₁.card ≤ (S₂.erase (a, b)).card := by
    refine Finset.card_le_card_of_injOn (fun p => (sw p.1, sw p.2)) ?_ ?_
    · intro p hp
      obtain ⟨hm, hne⟩ := hmap p hp
      exact Finset.mem_erase.mpr ⟨hne, hm⟩
    · intro p₁ _ p₂ _ heq
      exact Prod.ext (sw.injective (congrArg Prod.fst heq)) (sw.injective (congrArg Prod.snd heq))
  have herase : (S₂.erase (a, b)).card + 1 = S₂.card := Finset.card_erase_add_one hmem_ab
  change S₁.card < S₂.card
  omega

/-- Independence of `collapseMap (extBucket (b ∘ π)) (w π)` from the sorting permutation `π`. -/
private lemma collapseMap_extBucket_indep {R : Type*} [CommRing R] {S : Type*} [Ring S] [Algebra R S]
    {m n : ℕ} (b : Fin n → Fin (m + 2)) (w : CubicalBar R S n) :
    ∀ (d : ℕ) (π₁ π₂ : Equiv.Perm (Fin n)),
      invCount (π₁⁻¹ * π₂) ≤ d →
      (hM₁ : Monotone (b ∘ π₁)) → (hM₂ : Monotone (b ∘ π₂)) →
      collapseMap R S (extBucket (b ∘ π₁)) (extBucket_mono _ hM₁) (extBucket_zero _) (w.val π₁) =
        collapseMap R S (extBucket (b ∘ π₂)) (extBucket_mono _ hM₂) (extBucket_zero _) (w.val π₂)
  | d, π₁, π₂, hle, hM₁, hM₂ => by
      by_cases h0 : invCount (π₁⁻¹ * π₂) = 0
      · have h1 : π₁⁻¹ * π₂ = 1 := invCount_eq_zero_iff _ h0
        have heq : π₁ = π₂ := by
          have := congrArg (π₁ * ·) h1
          simpa using this.symm
        subst heq; rfl
      · have hpos : 0 < invCount (π₁⁻¹ * π₂) := Nat.pos_of_ne_zero h0
        obtain ⟨k, hk⟩ := exists_adj_descent (π₁⁻¹ * π₂) hpos
        let a : Fin n := ⟨k.val, by omega⟩
        let b' : Fin n := ⟨k.val + 1, by omega⟩
        let π₂' := π₂ * Equiv.swap a b'
        have hbeq : b (π₂ a) = b (π₂ b') := by
          have h1 : b (π₂ a) ≤ b (π₂ b') := hM₂ (by rw [Fin.le_iff_val_le_val]; simp [a, b'])
          have h2 : b (π₂ b') ≤ b (π₂ a) := by
            have := hM₁ (le_of_lt hk)
            simpa [Equiv.Perm.mul_apply] using this
          exact le_antisymm h1 h2
        have hbfun : ∀ x, (b ∘ π₂') x = (b ∘ π₂) x := by
          intro x
          simp only [Function.comp_apply, π₂', Equiv.Perm.mul_apply]
          by_cases hx1 : x = a
          · subst hx1; rw [Equiv.swap_apply_left]; exact hbeq.symm
          · by_cases hx2 : x = b'
            · subst hx2; rw [Equiv.swap_apply_right]; exact hbeq
            · rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2]
        have hM₂' : Monotone (b ∘ π₂') := by
          intro x y hxy; rw [hbfun x, hbfun y]; exact hM₂ hxy
        have hlt_inv : invCount (π₁⁻¹ * π₂') < invCount (π₁⁻¹ * π₂) := by
          have hassoc : π₁⁻¹ * π₂' = (π₁⁻¹ * π₂) * Equiv.swap a b' := (mul_assoc _ _ _).symm
          rw [hassoc]
          exact invCount_mul_swap_lt (π₁⁻¹ * π₂) k hk
        cases d with
        | zero => omega
        | succ d' =>
            have hih := collapseMap_extBucket_indep b w d' π₁ π₂' (by omega) hM₁ hM₂'
            rw [hih]
            have hslot_eq : extBucket (b ∘ π₂) (⟨k.val + 1, by omega⟩ : Fin (n + 1)).castSucc =
                extBucket (b ∘ π₂) (⟨k.val + 1, by omega⟩ : Fin (n + 1)).succ := by
              have h1 : (⟨k.val + 1, by omega⟩ : Fin (n + 1)).castSucc = a.castSucc.succ := by
                ext; rfl
              have h2 : (⟨k.val + 1, by omega⟩ : Fin (n + 1)).succ = b'.castSucc.succ := by
                ext; rfl
              rw [h1, h2, extBucket_mid, extBucket_mid]
              exact hbeq
            have hcongr : collapseMap R S (extBucket (b ∘ π₂')) (extBucket_mono _ hM₂') (extBucket_zero _) =
                collapseMap R S (extBucket (b ∘ π₂)) (extBucket_mono _ hM₂) (extBucket_zero _) :=
              collapseMap_congr R S fun i => by
                refine Fin.cases rfl (fun j => ?_) i
                refine Fin.lastCases (by simp only [extBucket, Fin.cases_succ, Fin.lastCases_last]) (fun r => ?_) j
                simp only [extBucket, Fin.cases_succ, Fin.lastCases_castSucc]
                exact hbfun r
            rw [hcongr]
            rw [collapseMap_eq_comp_mulSlot R S (extBucket (b ∘ π₂)) (extBucket_mono _ hM₂)
              (extBucket_zero _) ⟨k.val + 1, by omega⟩ hslot_eq]
            simp only [LinearMap.comp_apply]
            congr 1
            exact (w.property π₂ k).symm

/-- Raw pullback along a monotone cube map `f : CubeMap m n`. -/
private noncomputable def pullbackRaw {R : Type*} [CommRing R] {S : Type*} [Ring S] [Algebra R S]
    {m n : ℕ} (f : CubeMap m n) (w : CubicalBar R S n) :
    Equiv.Perm (Fin m) → BarMod R S m :=
  fun τ =>
    let b := bucketOf (f.1 ∘ chainOfPerm τ)
    let π := sortPerm b
    collapseMap R S (extBucket (b ∘ π)) (extBucket_mono _ (sortPerm_mono b)) (extBucket_zero _)
      (w.val π)

private lemma pullbackRaw_eq_of_mono {R : Type*} [CommRing R] {S : Type*} [Ring S] [Algebra R S]
    {m n : ℕ} (f : CubeMap m n) (w : CubicalBar R S n) (τ : Equiv.Perm (Fin m))
    (π : Equiv.Perm (Fin n)) (hM : Monotone (bucketOf (f.1 ∘ chainOfPerm τ) ∘ π)) :
    pullbackRaw f w τ =
      collapseMap R S (extBucket (bucketOf (f.1 ∘ chainOfPerm τ) ∘ π))
        (extBucket_mono _ hM) (extBucket_zero _) (w.val π) :=
  collapseMap_extBucket_indep (bucketOf (f.1 ∘ chainOfPerm τ)) w
    (invCount ((sortPerm (bucketOf (f.1 ∘ chainOfPerm τ)))⁻¹ * π))
    (sortPerm _) π (le_refl _) (sortPerm_mono _) hM

private lemma chainOfPerm_mul_swap_eq_of_ne {m : ℕ} (τ : Equiv.Perm (Fin m)) (k : Fin (m - 1))
    (r : Fin (m + 1)) (hr : r.val ≠ k.val + 1) :
    chainOfPerm (τ * Equiv.swap ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩) r =
      chainOfPerm τ r := by
  funext i
  unfold chainOfPerm
  rw [perm_mul_swap_symm_apply]
  let a : Fin m := ⟨k.val, by omega⟩
  let b : Fin m := ⟨k.val + 1, by omega⟩
  by_cases h1 : τ.symm i = a
  · rw [h1, Equiv.swap_apply_left]
    simp only [decide_eq_decide]
    change k.val + 1 < r.val ↔ k.val < r.val
    omega
  · by_cases h2 : τ.symm i = b
    · rw [h2, Equiv.swap_apply_right]
      simp only [decide_eq_decide]
      change k.val < r.val ↔ k.val + 1 < r.val
      omega
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

private lemma surjSlot_bucketOf_swap {m n : ℕ} (f : CubeMap m n) (τ : Equiv.Perm (Fin m))
    (k : Fin (m - 1)) (j : Fin n) :
    surjSlot (⟨k.val + 1, by omega⟩ : Fin (m + 1))
      (bucketOf (f.1 ∘ chainOfPerm (τ * Equiv.swap ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩)) j) =
    surjSlot (⟨k.val + 1, by omega⟩ : Fin (m + 1))
      (bucketOf (f.1 ∘ chainOfPerm τ) j) := by
  let c₁ := f.1 ∘ chainOfPerm (τ * Equiv.swap ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩)
  let c₂ := f.1 ∘ chainOfPerm τ
  have hc₁ : Monotone c₁ := f.2.comp (chainOfPerm_mono _)
  have hc₂ : Monotone c₂ := f.2.comp (chainOfPerm_mono _)
  have hagree : ∀ r : Fin (m + 1), r.val ≠ k.val + 1 → c₁ r j = c₂ r j := by
    intro r hr
    show f.1 (chainOfPerm _ r) j = f.1 (chainOfPerm τ r) j
    rw [chainOfPerm_mul_swap_eq_of_ne τ k r hr]
  let b₁ := bucketOf c₁ j
  let b₂ := bucketOf c₂ j
  have hdiff : b₁ = b₂ ∨
      (b₁.val = k.val + 1 ∧ b₂.val = k.val + 2) ∨
      (b₁.val = k.val + 2 ∧ b₂.val = k.val + 1) := by
    by_cases h1 : b₁.val ≤ k.val
    · left; ext
      have hne : (⟨k.val, by omega⟩ : Fin (m + 1)).val ≠ k.val + 1 := by simp
      have h_b₂_le : b₂.val ≤ k.val := by
        by_contra hgt
        have hlt : (⟨k.val, by omega⟩ : Fin (m + 1)).val < b₂.val := by simp; omega
        have hf2 : c₂ ⟨k.val, by omega⟩ j = false := (bucketOf_spec c₂ hc₂ j _).mpr hlt
        have hf1 : c₁ ⟨k.val, by omega⟩ j = false := (hagree _ hne).trans hf2
        have hlt1 := (bucketOf_spec c₁ hc₁ j ⟨k.val, by omega⟩).mp hf1
        simp at hlt1; omega
      have h_eq : ∀ r : Fin (m + 1), c₁ r j = false ↔ c₂ r j = false := by
        intro r
        by_cases hr : r.val = k.val + 1
        · have hlt1 : ¬ r.val < b₁.val := by omega
          have hlt2 : ¬ r.val < b₂.val := by omega
          rw [bucketOf_spec c₁ hc₁, bucketOf_spec c₂ hc₂]
          exact iff_of_false hlt1 hlt2
        · rw [hagree r hr]
      simp only [b₁, b₂, bucketOf]
      congr 1; ext r; simp [h_eq r]
    · by_cases h2 : k.val + 3 ≤ b₁.val
      · left; ext
        have hne : (⟨k.val + 2, by omega⟩ : Fin (m + 1)).val ≠ k.val + 1 := by simp
        have h_b₂_ge : k.val + 3 ≤ b₂.val := by
          have hlt1 : (⟨k.val + 2, by omega⟩ : Fin (m + 1)).val < b₁.val := by simp; omega
          have hf1 : c₁ ⟨k.val + 2, by omega⟩ j = false := (bucketOf_spec c₁ hc₁ j _).mpr hlt1
          have hf2 : c₂ ⟨k.val + 2, by omega⟩ j = false := (hagree _ hne).symm.trans hf1
          have hlt2 := (bucketOf_spec c₂ hc₂ j ⟨k.val + 2, by omega⟩).mp hf2
          simp at hlt2; omega
        have h_eq : ∀ r : Fin (m + 1), c₁ r j = false ↔ c₂ r j = false := by
          intro r
          by_cases hr : r.val = k.val + 1
          · rw [bucketOf_spec c₁ hc₁, bucketOf_spec c₂ hc₂]
            exact iff_of_true (by omega) (by omega)
          · rw [hagree r hr]
        simp only [b₁, b₂, bucketOf]
        congr 1; ext r; simp [h_eq r]
      · have hb₁_cases : b₁.val = k.val + 1 ∨ b₁.val = k.val + 2 := by omega
        have hb₂_range : b₂.val = k.val + 1 ∨ b₂.val = k.val + 2 := by
          have hne_lo : (⟨k.val, by omega⟩ : Fin (m + 1)).val ≠ k.val + 1 := by simp
          have hlo1 : c₁ ⟨k.val, by omega⟩ j = false :=
            (bucketOf_spec c₁ hc₁ j _).mpr (by simp; omega)
          have hlo2 : c₂ ⟨k.val, by omega⟩ j = false := (hagree _ hne_lo).symm.trans hlo1
          have hge : k.val + 1 ≤ b₂.val := by
            have := (bucketOf_spec c₂ hc₂ j ⟨k.val, by omega⟩).mp hlo2; simp at this; omega
          by_cases hmax : k.val + 2 < m + 1
          · have hne_hi : (⟨k.val + 2, hmax⟩ : Fin (m + 1)).val ≠ k.val + 1 := by simp
            have hhi1 : c₁ ⟨k.val + 2, hmax⟩ j ≠ false := by
              intro h; have := (bucketOf_spec c₁ hc₁ j ⟨k.val + 2, hmax⟩).mp h; simp at this; omega
            have hhi2 : c₂ ⟨k.val + 2, hmax⟩ j ≠ false := fun h => hhi1 ((hagree _ hne_hi).trans h)
            have hle : b₂.val ≤ k.val + 2 := by
              by_contra hgt
              exact hhi2 ((bucketOf_spec c₂ hc₂ j ⟨k.val + 2, hmax⟩).mpr (by simp; omega))
            omega
          · have := b₂.isLt; omega
        rcases hb₁_cases with h1' | h1' <;> rcases hb₂_range with h2' | h2'
        · left; exact Fin.ext (h1'.trans h2'.symm)
        · right; left; exact ⟨h1', h2'⟩
        · right; right; exact ⟨h1', h2'⟩
        · left; exact Fin.ext (h1'.trans h2'.symm)
  change surjSlot (⟨k.val + 1, by omega⟩ : Fin (m + 1)) b₁ =
    surjSlot (⟨k.val + 1, by omega⟩ : Fin (m + 1)) b₂
  rcases hdiff with heq | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [heq]
  · ext
    have hle1 : b₁ ≤ (⟨k.val + 1, by omega⟩ : Fin (m + 1)).castSucc := by
      rw [Fin.le_iff_val_le_val]; simp [h1]
    have hgt2 : ¬ b₂ ≤ (⟨k.val + 1, by omega⟩ : Fin (m + 1)).castSucc := by
      rw [not_le, Fin.lt_def]; simp [h2]
    unfold surjSlot
    rw [dif_pos hle1, dif_neg hgt2]
    simp [h1, h2]
  · ext
    have hgt1 : ¬ b₁ ≤ (⟨k.val + 1, by omega⟩ : Fin (m + 1)).castSucc := by
      rw [not_le, Fin.lt_def]; simp [h1]
    have hle2 : b₂ ≤ (⟨k.val + 1, by omega⟩ : Fin (m + 1)).castSucc := by
      rw [Fin.le_iff_val_le_val]; simp [h2]
    unfold surjSlot
    rw [dif_neg hgt1, dif_pos hle2]
    simp [h1, h2]

private lemma pullbackRaw_mem {R : Type*} [CommRing R] {S : Type*} [Ring S] [Algebra R S]
    {m n : ℕ} (f : CubeMap m n) (w : CubicalBar R S n) :
    pullbackRaw f w ∈ CubicalBar R S m := by
  intro τ k
  let τ' := τ * Equiv.swap ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩
  let b₁ := bucketOf (f.1 ∘ chainOfPerm τ)
  let b₂ := bucketOf (f.1 ∘ chainOfPerm τ')
  let π₁ := sortPerm b₁
  let π₂ := sortPerm b₂
  let s : Fin (m + 2) → Fin (m + 1) := surjSlot ⟨k.val + 1, by omega⟩
  have hsb : ∀ j, s (b₂ j) = s (b₁ j) := surjSlot_bucketOf_swap f τ k
  have hcomp₁ : mulSlot R S ⟨k.val + 1, by omega⟩ (pullbackRaw f w τ) =
      collapseMap R S (s ∘ extBucket (b₁ ∘ π₁))
        ((surjSlot_mono _).comp (extBucket_mono _ (sortPerm_mono b₁)))
        (by simp [extBucket_zero, s, surjSlot_zero]) (w.val π₁) := by
    change ((mulSlot R S ⟨k.val + 1, by omega⟩).comp
      (collapseMap R S (extBucket (b₁ ∘ π₁)) _ _)) (w.val π₁) = _
    rw [← collapseMap_surjSlot R S ⟨k.val + 1, by omega⟩, collapseMap_comp]
  have hcomp₂ : mulSlot R S ⟨k.val + 1, by omega⟩ (pullbackRaw f w τ') =
      collapseMap R S (s ∘ extBucket (b₂ ∘ π₂))
        ((surjSlot_mono _).comp (extBucket_mono _ (sortPerm_mono b₂)))
        (by simp [extBucket_zero, s, surjSlot_zero]) (w.val π₂) := by
    change ((mulSlot R S ⟨k.val + 1, by omega⟩).comp
      (collapseMap R S (extBucket (b₂ ∘ π₂)) _ _)) (w.val π₂) = _
    rw [← collapseMap_surjSlot R S ⟨k.val + 1, by omega⟩, collapseMap_comp]
  rw [hcomp₁, hcomp₂]
  have hm_pos : 0 < m := by have := k.isLt; omega
  cases m with
  | zero => exact False.elim (lt_irrefl 0 hm_pos)
  | succ m' =>
      have h_ext : ∀ (b : Fin n → Fin (m' + 3)) (π : Equiv.Perm (Fin n)) (i : Fin (n + 2)),
          s (extBucket (b ∘ π) i) = extBucket ((s ∘ b) ∘ π) i := by
        intro b π i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [extBucket, s, surjSlot_zero]
        · refine Fin.lastCases ?_ (fun r => ?_) j
          · simp only [extBucket, Fin.cases_succ, Fin.lastCases_last, s, surjSlot]
            have hgt : ¬ Fin.last (m' + 2) ≤ (⟨k.val + 1, by omega⟩ : Fin (m' + 2)).castSucc := by
              rw [not_le, Fin.lt_def]; simp; omega
            rw [dif_neg hgt]; ext; simp
          · simp [extBucket]
      have hM₁ : Monotone ((s ∘ b₁) ∘ π₁) := (surjSlot_mono _).comp (sortPerm_mono b₁)
      have hM₂ : Monotone ((s ∘ b₁) ∘ π₂) := by
        intro x y hxy
        simp only [Function.comp_apply, ← hsb]
        exact surjSlot_mono _ (sortPerm_mono b₂ hxy)
      refine (LinearMap.congr_fun (collapseMap_congr R S (hM₂ := extBucket_mono _ hM₁) (h0₂ := extBucket_zero _) (h_ext b₁ π₁)) (w.val π₁)).trans ?_
      refine (collapseMap_extBucket_indep (s ∘ b₁) w (invCount (π₁⁻¹ * π₂)) π₁ π₂
        (le_refl _) hM₁ hM₂).trans ?_
      exact (LinearMap.congr_fun (collapseMap_congr R S fun i =>
        (h_ext b₂ π₂ i).trans (by
          refine Fin.cases rfl (fun j => ?_) i
          refine Fin.lastCases (by simp only [extBucket, Fin.cases_succ, Fin.lastCases_last]) (fun r => ?_) j
          simp only [extBucket, Fin.cases_succ, Fin.lastCases_castSucc, Function.comp_apply]
          exact hsb (π₂ r))) (w.val π₂)).symm

/-- The contravariant functorial pullback `f^* : CubicalBar R S n →ₗ[R] CubicalBar R S m`. -/
private noncomputable def pullback (R : Type*) [CommRing R] (S : Type*) [Ring S] [Algebra R S]
    {m n : ℕ} (f : CubeMap m n) : CubicalBar R S n →ₗ[R] CubicalBar R S m where
  toFun w := ⟨pullbackRaw f w, pullbackRaw_mem f w⟩
  map_add' w₁ w₂ := by
    ext τ
    simp only [pullbackRaw, Submodule.coe_add, Pi.add_apply, map_add]
  map_smul' r w := by
    ext τ
    simp only [pullbackRaw, SetLike.val_smul, Pi.smul_apply, map_smul, RingHom.id_apply]

private lemma pullback_smulLeft {R : Type*} [CommRing R] {S : Type*} [Ring S] [Algebra R S]
    {m n : ℕ} (f : CubeMap m n) (a : S) (w : CubicalBar R S n) :
    pullback R S f ⟨cubSmulLeft R S a w, cubSmulLeft_mem a w⟩ =
      ⟨cubSmulLeft R S a (pullback R S f w), cubSmulLeft_mem a _⟩ := by
  ext τ
  change collapseMap R S _ _ _ (smulLeft R S a (w.val _)) =
    smulLeft R S a (collapseMap R S _ _ _ (w.val _))
  exact LinearMap.congr_fun (collapseMap_smulLeft R S a _ _ _) _

private lemma pullback_smulRight {R : Type*} [CommRing R] {S : Type*} [Ring S] [Algebra R S]
    {m n : ℕ} (f : CubeMap m n) (b : S) (w : CubicalBar R S n) :
    pullback R S f ⟨cubSmulRight R S b w, cubSmulRight_mem b w⟩ =
      ⟨cubSmulRight R S b (pullback R S f w), cubSmulRight_mem b _⟩ := by
  ext τ
  change collapseMap R S _ _ _ (smulRight R S b (w.val _)) =
    smulRight R S b (collapseMap R S _ _ _ (w.val _))
  exact LinearMap.congr_fun (collapseMap_smulRight R S b _ _ _ (extBucket_last _)) _

private lemma pullback_id {R : Type*} [CommRing R] {S : Type*} [Ring S] [Algebra R S]
    {n : ℕ} (w : CubicalBar R S n) :
    pullback R S (CubeMap.id n) w = w := by
  ext τ
  have hb : ∀ j : Fin n, bucketOf ((CubeMap.id n).1 ∘ chainOfPerm τ) (τ j) = j.castSucc.succ := by
    intro j
    ext
    have hspec : ∀ k : Fin (n + 1), chainOfPerm τ k (τ j) = false ↔ k.val < j.val + 1 := by
      intro k
      simp only [chainOfPerm, Equiv.symm_apply_apply, decide_eq_false_iff_not, not_lt]
      omega
    have hfilt : Finset.univ.filter (fun k : Fin (n + 1) => ((CubeMap.id n).1 ∘ chainOfPerm τ) k (τ j) = false) =
        Finset.univ.filter (fun k : Fin (n + 1) => k.val < j.val + 1) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hspec k
    simp only [bucketOf, hfilt, Fin.val_succ, Fin.val_castSucc]
    exact card_filter_val_lt (j.val + 1) (by have := j.isLt; omega)
  have hM : Monotone (bucketOf ((CubeMap.id n).1 ∘ chainOfPerm τ) ∘ τ) := by
    intro i j hij
    simp only [Function.comp_apply, hb]
    rw [Fin.le_iff_val_le_val]; simp; exact hij
  change pullbackRaw (CubeMap.id n) w τ = w.val τ
  rw [pullbackRaw_eq_of_mono (CubeMap.id n) w τ τ hM]
  rw [collapseMap_congr R S (B₂ := (_root_.id : Fin (n + 2) → Fin (n + 2))) (hM₂ := monotone_id)
    (h0₂ := rfl) (fun i => by
      refine Fin.cases rfl (fun j => ?_) i
      refine Fin.lastCases (extBucket_last _) (fun r => ?_) j
      simp only [extBucket, Fin.cases_succ, Fin.lastCases_castSucc, Function.comp_apply, hb, id_eq])]
  rw [collapseMap_id]
  rfl

private lemma pullback_comp {R : Type*} [CommRing R] {S : Type*} [Ring S] [Algebra R S]
    {l m n : ℕ} (g : CubeMap m n) (f : CubeMap l m) (w : CubicalBar R S n) :
    pullback R S (g.comp f) w = pullback R S f (pullback R S g w) := by
  ext τ
  let bf := bucketOf (f.1 ∘ chainOfPerm τ)
  let σ := sortPerm bf
  let bg := bucketOf (g.1 ∘ chainOfPerm σ)
  let π := sortPerm bg
  have hchain : ∀ k : Fin (l + 1),
      let rk : Fin (m + 1) := ⟨(Finset.univ.filter (fun r : Fin m => bf (σ r) ≤ k.castSucc)).card,
        Nat.lt_succ_of_le (le_trans (Finset.card_filter_le _ _) (by simp))⟩
      f.1 (chainOfPerm τ k) = chainOfPerm σ rk := by
    intro k
    dsimp only
    funext i
    let rk : Fin (m + 1) := ⟨(Finset.univ.filter (fun r : Fin m => bf (σ r) ≤ k.castSucc)).card,
      Nat.lt_succ_of_le (le_trans (Finset.card_filter_le _ _) (by simp))⟩
    have hbf_true : f.1 (chainOfPerm τ k) i = true ↔ bf i ≤ k.castSucc := by
      have hfalse := bucketOf_spec (f.1 ∘ chainOfPerm τ) (f.2.comp (chainOfPerm_mono τ)) i k
      constructor
      · intro ht
        have hnf : (f.1 ∘ chainOfPerm τ) k i ≠ false := by simp [ht]
        have hge : ¬ k.val < (bf i).val := fun h => hnf (hfalse.mpr h)
        rw [Fin.le_iff_val_le_val]; simp; omega
      · intro hle
        by_contra hnt
        have hf : (f.1 ∘ chainOfPerm τ) k i = false := Bool.eq_false_iff.mpr hnt
        have hlt : k.val < (bf i).val := hfalse.mp hf
        rw [Fin.le_iff_val_le_val] at hle; simp at hle; omega
    have hrk_iff : (σ.symm i).val < rk.val ↔ bf i ≤ k.castSucc := by
      let T := Finset.univ.filter (fun r : Fin m => bf (σ r) ≤ k.castSucc)
      have hMσ : Monotone (bf ∘ σ) := sortPerm_mono bf
      have hT : ∀ r : Fin m, r ∈ T ↔ r.val < T.card := by
        intro r
        constructor
        · intro hr
          have hsub : Finset.univ.filter (fun t : Fin m => t.val ≤ r.val) ⊆ T := by
            intro t ht
            rw [Finset.mem_filter] at ht hr ⊢
            exact ⟨Finset.mem_univ _, le_trans (hMσ ht.2) hr.2⟩
          have hle := Finset.card_le_card hsub
          rw [card_filter_val_le r] at hle; omega
        · intro hlt
          by_contra hnot
          have hsub : T ⊆ Finset.univ.filter (fun t : Fin m => t.val < r.val) := by
            intro t ht
            rw [Finset.mem_filter] at ht ⊢
            refine ⟨Finset.mem_univ _, ?_⟩
            by_contra hge
            have hr_mem : r ∈ T := Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, le_trans (hMσ (not_lt.mp hge)) ht.2⟩
            exact hnot hr_mem
          have hle := Finset.card_le_card hsub
          rw [card_filter_val_lt r.val (Nat.le_of_lt r.isLt)] at hle; omega
      have := hT (σ.symm i)
      simpa [T, rk] using this.symm
    apply Bool.eq_iff_iff.mpr
    simp only [chainOfPerm, decide_eq_true_eq]
    exact hbf_true.trans hrk_iff.symm
  have hbucket_comp : ∀ j : Fin n,
      bucketOf ((g.comp f).1 ∘ chainOfPerm τ) j = extBucket (bf ∘ σ) (bg j) := by
    intro j
    have hbg_spec := bucketOf_spec (g.1 ∘ chainOfPerm σ) (g.2.comp (chainOfPerm_mono σ)) j
    have hiff : ∀ k : Fin (l + 1),
        ((g.comp f).1 ∘ chainOfPerm τ) k j = false ↔ k.val < (extBucket (bf ∘ σ) (bg j)).val := by
      intro k
      let rk : Fin (m + 1) := ⟨(Finset.univ.filter (fun r : Fin m => bf (σ r) ≤ k.castSucc)).card,
        Nat.lt_succ_of_le (le_trans (Finset.card_filter_le _ _) (by simp))⟩
      have hstep : ((g.comp f).1 ∘ chainOfPerm τ) k j = false ↔ rk.val < (bg j).val := by
        change g.1 (f.1 (chainOfPerm τ k)) j = false ↔ _
        rw [hchain k]
        exact hbg_spec rk
      rw [hstep]
      refine Fin.cases ?_ (fun u => ?_) (bg j)
      · simp [extBucket]
      · refine Fin.lastCases ?_ (fun r => ?_) u
        · have hrk_lt : rk.val < (Fin.last (m + 1)).val := by
            have := rk.isLt; simp
          have hk_lt : k.val < (Fin.last (l + 1)).val := by
            have := k.isLt; simp
          have hlast_eq : (Fin.last m).succ = Fin.last (m + 1) := rfl
          rw [hlast_eq, extBucket_last]
          exact iff_of_true hrk_lt hk_lt
        · simp only [extBucket, Fin.cases_succ, Fin.lastCases_castSucc, Function.comp_apply,
            Fin.val_succ, Fin.val_castSucc]
          have hMσ : Monotone (bf ∘ σ) := sortPerm_mono bf
          constructor
          · intro hlt
            by_contra hge
            have hle : bf (σ r) ≤ k.castSucc := by rw [Fin.le_iff_val_le_val]; simp; omega
            have hsub : Finset.univ.filter (fun t : Fin m => t.val ≤ r.val) ⊆
                Finset.univ.filter (fun t : Fin m => bf (σ t) ≤ k.castSucc) := by
              intro t ht
              rw [Finset.mem_filter] at ht ⊢
              exact ⟨Finset.mem_univ _, le_trans (hMσ ht.2) hle⟩
            have hcard := Finset.card_le_card hsub
            rw [card_filter_val_le r] at hcard
            change _ < r.val + 1 at hlt
            have : r.val + 1 ≤ rk.val := hcard
            omega
          · intro hlt
            have hnot : ¬ bf (σ r) ≤ k.castSucc := by rw [not_le, Fin.lt_def]; simp; omega
            have hsub : Finset.univ.filter (fun t : Fin m => bf (σ t) ≤ k.castSucc) ⊆
                Finset.univ.filter (fun t : Fin m => t.val < r.val) := by
              intro t ht
              rw [Finset.mem_filter] at ht ⊢
              refine ⟨Finset.mem_univ _, ?_⟩
              by_contra hge
              exact hnot (le_trans (hMσ (not_lt.mp hge)) ht.2)
            have hcard := Finset.card_le_card hsub
            rw [card_filter_val_lt r.val (Nat.le_of_lt r.isLt)] at hcard
            have : rk.val ≤ r.val := hcard
            omega
    ext
    have hfilt : Finset.univ.filter (fun k : Fin (l + 1) => ((g.comp f).1 ∘ chainOfPerm τ) k j = false) =
        Finset.univ.filter (fun k : Fin (l + 1) => k.val < (extBucket (bf ∘ σ) (bg j)).val) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hiff k
    simp only [bucketOf, hfilt]
    exact card_filter_val_lt _ (Nat.le_of_lt_succ (extBucket (bf ∘ σ) (bg j)).isLt)
  have hMπ : Monotone (bucketOf ((g.comp f).1 ∘ chainOfPerm τ) ∘ π) := by
    intro x y hxy
    simp only [Function.comp_apply, hbucket_comp]
    exact extBucket_mono _ (sortPerm_mono bf) (sortPerm_mono bg hxy)
  change pullbackRaw (g.comp f) w τ =
    collapseMap R S (extBucket (bf ∘ σ)) (extBucket_mono _ (sortPerm_mono bf)) (extBucket_zero _)
      (collapseMap R S (extBucket (bg ∘ π)) (extBucket_mono _ (sortPerm_mono bg)) (extBucket_zero _)
        (w.val π))
  rw [pullbackRaw_eq_of_mono (g.comp f) w τ π hMπ]
  have hcomp := LinearMap.congr_fun
    (collapseMap_comp R S (extBucket (bg ∘ π)) (extBucket_mono _ (sortPerm_mono bg)) (extBucket_zero _)
      (extBucket (bf ∘ σ)) (extBucket_mono _ (sortPerm_mono bf)) (extBucket_zero _))
    (w.val π)
  simp only [LinearMap.comp_apply] at hcomp
  rw [hcomp]
  refine LinearMap.congr_fun (collapseMap_congr R S fun i => ?_) (w.val π)
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [extBucket]
  · refine Fin.lastCases ?_ (fun r => ?_) j
    · simp only [Function.comp_apply, extBucket, Fin.cases_succ, Fin.lastCases_last]
      exact (extBucket_last _).symm
    · simp only [Function.comp_apply, extBucket, Fin.cases_succ, Fin.lastCases_castSucc]
      exact hbucket_comp (π r)

end CubePullback

section FaceDegenAndPhiPsi

/-- Face inclusion `δ_i^ε : Cube n → Cube (n + 1)` setting coordinate `i` to `ε`. -/
private def faceInc {n : ℕ} (i : Fin (n + 1)) (ε : Bool) : CubeMap n (n + 1) :=
  ⟨fun v j => if h : j = i then ε else v (finRemove i j h), by
    intro v₁ v₂ hle j
    dsimp only
    split_ifs with h
    · exact le_refl _
    · exact hle _⟩

/-- Coordinate projection `σ_i : Cube (n + 1) → Cube n` dropping coordinate `i`. -/
private def projMap {n : ℕ} (i : Fin (n + 1)) : CubeMap (n + 1) n :=
  ⟨fun v j => v (i.succAbove j), fun _ _ hle j => hle (i.succAbove j)⟩

/-- Coordinate permutation `permMap π : Cube n → Cube n` sending `v ↦ v ∘ π⁻¹`. -/
private def permMap {n : ℕ} (π : Equiv.Perm (Fin n)) : CubeMap n n :=
  ⟨fun v i => v (π.symm i), fun _ _ hle i => hle (π.symm i)⟩

/-- The monotone cube-to-simplex map `θ_n : Cube n → Cube n`, `(θ_n v) j = ∀ i ≤ j, v i = true`. -/
private def thetaCube (n : ℕ) : CubeMap n n :=
  ⟨fun v j => decide (∀ i : Fin n, i ≤ j → v i = true), by
    intro v₁ v₂ hle j
    by_cases h1 : ∀ i : Fin n, i ≤ j → v₁ i = true
    · have h2 : ∀ i : Fin n, i ≤ j → v₂ i = true := fun i hij => by
        have hv1 := h1 i hij
        have hv12 := hle i
        rw [hv1] at hv12
        cases h : v₂ i
        · rw [h] at hv12; exact False.elim (Bool.noConfusion (hv12 rfl))
        · rfl
      dsimp only; rw [decide_eq_true h1, decide_eq_true h2]
    · dsimp only; rw [decide_eq_false h1]; exact Bool.false_le _⟩

private lemma finRemove_succAbove_eq {n : ℕ} (i : Fin (n + 1)) (r : Fin n) :
    finRemove i (i.succAbove r) (Fin.succAbove_ne i r) = r := by
  unfold finRemove
  by_cases hlt : i.succAbove r < i
  · rw [dif_pos hlt]
    have hc : r.castSucc < i := (Fin.succAbove_lt_iff_castSucc_lt i r).mp hlt
    ext; simp [Fin.succAbove_of_castSucc_lt i r hc]
  · rw [dif_neg hlt]
    have hle : i ≤ r.castSucc := by rwa [← not_lt, ← Fin.succAbove_lt_iff_castSucc_lt i r]
    ext; simp [Fin.succAbove_of_le_castSucc i r hle]

private lemma pullback_faceInc_true {R : Type*} [CommRing R] {S : Type*} [Ring S] [Algebra R S]
    {n : ℕ} (i : Fin (n + 1)) (w : CubicalBar R S (n + 1)) (τ : Equiv.Perm (Fin n)) :
    (pullback R S (faceInc i true) w).val τ = mulSlot R S 0 (w.val (permCons i τ)) := by
  let c := (faceInc i true).1 ∘ chainOfPerm τ
  let b := bucketOf c
  have hb0 : b (permCons i τ 0) = 0 := by
    have h0 : permCons i τ 0 = i := rfl
    rw [h0]
    ext
    simp only [b, bucketOf, c, Function.comp_apply, faceInc]
    simp
  have hb_succ : ∀ r : Fin n, b (permCons i τ r.succ) = r.castSucc.succ := by
    intro r
    have hr : permCons i τ r.succ = i.succAbove (τ r) := rfl
    rw [hr]
    ext
    have hfilt : Finset.univ.filter (fun k : Fin (n + 1) => c k (i.succAbove (τ r)) = false) =
        Finset.univ.filter (fun k : Fin (n + 1) => k.val < r.val + 1) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, c, Function.comp_apply, faceInc,
        dif_neg (Fin.succAbove_ne i (τ r)), finRemove_succAbove_eq, chainOfPerm,
        Equiv.symm_apply_apply, decide_eq_false_iff_not, not_lt]
      omega
    simp only [b, bucketOf, hfilt, Fin.val_succ, Fin.val_castSucc]
    exact card_filter_val_lt (r.val + 1) (by have := r.isLt; omega)
  have hM : Monotone (b ∘ permCons i τ) := by
    intro x y hxy
    refine Fin.cases ?_ (fun x' => ?_) x hxy
    · intro _; simp only [Function.comp_apply, hb0]; exact Fin.zero_le _
    · refine Fin.cases ?_ (fun y' hxy' => ?_) y
      · intro h; exact False.elim (not_lt_of_ge h (Fin.succ_pos x'))
      · simp only [Function.comp_apply, hb_succ]
        rw [Fin.le_iff_val_le_val]; simp; exact Fin.succ_le_succ_iff.mp hxy'
  change pullbackRaw (faceInc i true) w τ = _
  rw [pullbackRaw_eq_of_mono (faceInc i true) w τ (permCons i τ) hM]
  rw [← collapseMap_surjSlot R S (0 : Fin (n + 2))]
  refine LinearMap.congr_fun (collapseMap_congr R S fun x => ?_) (w.val (permCons i τ))
  refine Fin.cases ?_ (fun y => ?_) x
  · simp [extBucket, surjSlot_zero]
  · refine Fin.lastCases ?_ (fun z => ?_) y
    · simp only [extBucket, Fin.cases_succ, Fin.lastCases_last, surjSlot]
      have hgt : ¬ (Fin.last (n + 1)).succ ≤ (0 : Fin (n + 2)).castSucc := by
        rw [not_le, Fin.lt_def]; simp
      rw [dif_neg hgt]; ext; simp
    · refine Fin.cases ?_ (fun r => ?_) z
      · have hgt : ¬ (0 : Fin (n + 1)).castSucc.succ ≤ (0 : Fin (n + 2)).castSucc := by
          rw [not_le, Fin.lt_def]; simp
        simp only [extBucket, Fin.cases_succ, Fin.lastCases_castSucc, Function.comp_apply]
        change b (permCons i τ 0) = _
        rw [hb0]; unfold surjSlot; rw [dif_neg hgt]; ext; simp
      · have hgt : ¬ r.succ.castSucc.succ ≤ (0 : Fin (n + 2)).castSucc := by
          rw [not_le, Fin.lt_def]; simp
        simp only [extBucket, Fin.cases_succ, Fin.lastCases_castSucc, Function.comp_apply]
        change b (permCons i τ r.succ) = _
        rw [hb_succ]; unfold surjSlot; rw [dif_neg hgt]; ext; simp

private lemma pullback_faceInc_false {R : Type*} [CommRing R] {S : Type*} [Ring S] [Algebra R S]
    {n : ℕ} (i : Fin (n + 1)) (w : CubicalBar R S (n + 1)) (τ : Equiv.Perm (Fin n)) :
    (pullback R S (faceInc i false) w).val τ =
      mulSlot R S (Fin.last (n + 1)) (w.val (permSnoc τ i)) := by
  let c := (faceInc i false).1 ∘ chainOfPerm τ
  let b := bucketOf c
  have hblast : b (permSnoc τ i (Fin.last n)) = Fin.last (n + 1) := by
    have hl : permSnoc τ i (Fin.last n) = i := by simp [permSnoc]
    rw [hl]
    ext
    simp only [b, bucketOf, c, Function.comp_apply, faceInc]
    simp
  have hb_cast : ∀ r : Fin n, b (permSnoc τ i r.castSucc) = r.castSucc.succ := by
    intro r
    have hr : permSnoc τ i r.castSucc = i.succAbove (τ r) := by simp [permSnoc]
    rw [hr]
    ext
    have hfilt : Finset.univ.filter (fun k : Fin (n + 1) => c k (i.succAbove (τ r)) = false) =
        Finset.univ.filter (fun k : Fin (n + 1) => k.val < r.val + 1) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, c, Function.comp_apply, faceInc,
        dif_neg (Fin.succAbove_ne i (τ r)), finRemove_succAbove_eq, chainOfPerm,
        Equiv.symm_apply_apply, decide_eq_false_iff_not, not_lt]
      omega
    simp only [b, bucketOf, hfilt, Fin.val_succ, Fin.val_castSucc]
    exact card_filter_val_lt (r.val + 1) (by have := r.isLt; omega)
  have hM : Monotone (b ∘ permSnoc τ i) := by
    intro x y hxy
    refine Fin.lastCases ?_ (fun x' => ?_) x hxy
    · intro h
      have hy : y = Fin.last n := le_antisymm (Fin.le_last _) h
      subst hy; exact le_refl _
    · refine Fin.lastCases ?_ (fun y' hxy' => ?_) y
      · intro _; simp only [Function.comp_apply, hblast]; exact Fin.le_last _
      · simp only [Function.comp_apply, hb_cast]
        rw [Fin.le_iff_val_le_val]; simp; exact Fin.castSucc_le_castSucc_iff.mp hxy'
  change pullbackRaw (faceInc i false) w τ = _
  rw [pullbackRaw_eq_of_mono (faceInc i false) w τ (permSnoc τ i) hM]
  rw [← collapseMap_surjSlot R S (Fin.last (n + 1))]
  refine LinearMap.congr_fun (collapseMap_congr R S fun x => ?_) (w.val (permSnoc τ i))
  refine Fin.cases ?_ (fun y => ?_) x
  · simp [extBucket, surjSlot_zero]
  · refine Fin.lastCases ?_ (fun z => ?_) y
    · simp only [extBucket, Fin.cases_succ, Fin.lastCases_last, surjSlot]
      have hgt : ¬ (Fin.last (n + 1)).succ ≤ (Fin.last (n + 1)).castSucc := by
        rw [not_le, Fin.lt_def]; simp
      rw [dif_neg hgt]; ext; simp
    · refine Fin.lastCases ?_ (fun r => ?_) z
      · have hle : (Fin.last n).castSucc.succ ≤ (Fin.last (n + 1)).castSucc := by
          rw [Fin.le_iff_val_le_val]; simp
        simp only [extBucket, Fin.cases_succ, Fin.lastCases_castSucc, Function.comp_apply]
        change b (permSnoc τ i (Fin.last n)) = _
        rw [hblast]; unfold surjSlot; rw [dif_pos hle]; ext; simp
      · have hle : r.castSucc.castSucc.succ ≤ (Fin.last (n + 1)).castSucc := by
          rw [Fin.le_iff_val_le_val]; simp
        simp only [extBucket, Fin.cases_succ, Fin.lastCases_castSucc, Function.comp_apply]
        change b (permSnoc τ i r.castSucc) = _
        rw [hb_cast]; unfold surjSlot; rw [dif_pos hle]; ext; simp

private lemma bdySq_eq_sum_pullback {R : Type*} [CommRing R] {S : Type*} [Ring S] [Algebra R S]
    (n : ℕ) (w : CubicalBar R S (n + 1)) :
    bdySq R S n w =
      ∑ i : Fin (n + 1), ((-1 : ℤ) ^ i.val) •
        (pullback R S (faceInc i true) w - pullback R S (faceInc i false) w) := by
  ext τ
  simp only [bdySq, bdySqRaw, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_sum,
    Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ((-1 : ℤ) ^ i.val) • _ = _
  rw [Submodule.coe_smul_of_tower, Submodule.coe_sub]
  simp only [Pi.smul_apply, Pi.sub_apply, pullback_faceInc_true, pullback_faceInc_false]

private lemma pullback_projMap {R : Type*} [CommRing R] {S : Type*} [Ring S] [Algebra R S]
    {n : ℕ} (i : Fin (n + 1)) (w : CubicalBar R S n) :
    (pullback R S (projMap i) w).val = degenSqRaw R S i w := by
  funext π
  let c := (projMap i).1 ∘ chainOfPerm π
  let b := bucketOf c
  let ρ := permRemoveVal π i
  let p := π.symm i
  have hb : ∀ r : Fin n, b (ρ r) = (p.succAbove r).castSucc.succ := by
    intro r
    have hsucc : i.succAbove (ρ r) = π (p.succAbove r) := by
      simp only [ρ, permRemoveVal, Equiv.coe_fn_mk, p]
      unfold finRemove
      split_ifs with hlt
      · have hc : (⟨(π (p.succAbove r)).val,
            lt_of_lt_of_le hlt (Nat.le_of_lt_succ i.isLt)⟩ : Fin n).castSucc < i := hlt
        rw [Fin.succAbove_of_castSucc_lt i _ hc]; ext; rfl
      · have hne : π (p.succAbove r) ≠ i := fun h =>
          Fin.succAbove_ne p r (by simpa [p] using congrArg π.symm h)
        have hgt : i.val < (π (p.succAbove r)).val :=
          lt_of_le_of_ne (not_lt.mp hlt) (fun heq => hne (Fin.ext heq.symm))
        have hle : i ≤ (⟨(π (p.succAbove r)).val - 1, by omega⟩ : Fin n).castSucc := by
          rw [Fin.le_iff_val_le_val]; simp; omega
        rw [Fin.succAbove_of_le_castSucc i _ hle]; ext; exact Nat.sub_add_cancel (by omega : 1 ≤ (π (p.succAbove r)).val)
    ext
    have hfilt : Finset.univ.filter (fun k : Fin (n + 2) => c k (ρ r) = false) =
        Finset.univ.filter (fun k : Fin (n + 2) => k.val < (p.succAbove r).val + 1) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, c, Function.comp_apply, projMap,
        hsucc, chainOfPerm, Equiv.symm_apply_apply, decide_eq_false_iff_not, not_lt]
      omega
    simp only [b, bucketOf, hfilt, Fin.val_succ, Fin.val_castSucc]
    exact card_filter_val_lt ((p.succAbove r).val + 1) (by have := (p.succAbove r).isLt; omega)
  have hM : Monotone (b ∘ ρ) := by
    intro x y hxy
    simp only [Function.comp_apply, hb]
    rw [Fin.le_iff_val_le_val]; simp only [Fin.val_succ, Fin.val_castSucc, Nat.add_le_add_iff_right]
    exact (Fin.strictMono_succAbove p).monotone hxy
  change pullbackRaw (projMap i) w π = insOne R S p (w.val ρ)
  rw [pullbackRaw_eq_of_mono (projMap i) w π ρ hM]
  change collapseMap R S (extBucket (b ∘ ρ)) (extBucket_mono _ hM) (extBucket_zero _) (w.val ρ) =
    insOneAfter R S p.castSucc (w.val ρ)
  rw [← collapseMap_injAfter R S p.castSucc]
  refine LinearMap.congr_fun (collapseMap_congr R S fun x => ?_) (w.val ρ)
  refine Fin.cases ?_ (fun y => ?_) x
  · simp [extBucket, injAfter_zero]
  · refine Fin.lastCases ?_ (fun r => ?_) y
    · simp only [extBucket, Fin.cases_succ, Fin.lastCases_last, injAfter]
      have hle : p.castSucc.succ ≤ (Fin.last n).succ.castSucc := by
        rw [Fin.le_iff_val_le_val]; simp; omega
      rw [Fin.succAbove_of_le_castSucc _ _ hle]; ext; simp
    · simp only [extBucket, Fin.cases_succ, Fin.lastCases_castSucc, Function.comp_apply, hb, injAfter]
      by_cases hr : r.castSucc < p
      · have hr' : r.castSucc.succ.castSucc < p.castSucc.succ := by
          rw [Fin.lt_def] at hr ⊢; simp at hr ⊢; exact hr
        rw [Fin.succAbove_of_castSucc_lt _ _ hr, Fin.succAbove_of_castSucc_lt _ _ hr']
        ext; simp
      · have hr' : p.castSucc.succ ≤ r.castSucc.succ.castSucc := by
          rw [not_lt, Fin.le_iff_val_le_val] at hr
          rw [Fin.le_iff_val_le_val]; simp at hr ⊢; exact hr
        rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hr), Fin.succAbove_of_le_castSucc _ _ hr']
        ext; simp

private lemma pullback_permMap_one {R : Type*} [CommRing R] {S : Type*} [Ring S] [Algebra R S]
    {n : ℕ} (π : Equiv.Perm (Fin n)) (w : CubicalBar R S n) :
    (pullback R S (permMap π) w).val 1 = w.val π := by
  have hb : ∀ j : Fin n, bucketOf ((permMap π).1 ∘ chainOfPerm 1) (π j) = j.castSucc.succ := by
    intro j
    ext
    have hfilt : Finset.univ.filter (fun k : Fin (n + 1) =>
        ((permMap π).1 ∘ chainOfPerm 1) k (π j) = false) =
        Finset.univ.filter (fun k : Fin (n + 1) => k.val < j.val + 1) := by
      ext k
      have h1s : ∀ x : Fin n, (1 : Equiv.Perm (Fin n)).symm x = x := fun _ => rfl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply, permMap,
        Equiv.symm_apply_apply, chainOfPerm, h1s, decide_eq_false_iff_not, not_lt]
      omega
    simp only [bucketOf, hfilt, Fin.val_succ, Fin.val_castSucc]
    exact card_filter_val_lt (j.val + 1) (by have := j.isLt; omega)
  have hM : Monotone (bucketOf ((permMap π).1 ∘ chainOfPerm 1) ∘ π) := by
    intro x y hxy
    simp only [Function.comp_apply, hb]
    rw [Fin.le_iff_val_le_val]; simp; exact hxy
  change pullbackRaw (permMap π) w 1 = w.val π
  rw [pullbackRaw_eq_of_mono (permMap π) w 1 π hM]
  rw [collapseMap_congr R S (B₂ := (_root_.id : Fin (n + 2) → Fin (n + 2))) (hM₂ := monotone_id)
    (h0₂ := rfl) (fun i => by
      refine Fin.cases rfl (fun j => ?_) i
      refine Fin.lastCases (extBucket_last _) (fun r => ?_) j
      simp only [extBucket, Fin.cases_succ, Fin.lastCases_castSucc, Function.comp_apply, hb, id_eq])]
  rw [collapseMap_id]
  rfl

/-- The bucket assignment of `thetaCube n ∘ chainOfPerm τ` is always monotone! -/
private lemma bucketOf_thetaCube_mono {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    Monotone (bucketOf ((thetaCube n).1 ∘ chainOfPerm τ)) := by
  intro j₁ j₂ hle
  have hsub : Finset.univ.filter (fun k : Fin (n + 1) => ((thetaCube n).1 ∘ chainOfPerm τ) k j₁ = false) ⊆
      Finset.univ.filter (fun k : Fin (n + 1) => ((thetaCube n).1 ∘ chainOfPerm τ) k j₂ = false) := by
    intro k hk
    rw [Finset.mem_filter] at hk ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    simp only [Function.comp_apply, thetaCube, decide_eq_false_iff_not] at hk ⊢
    intro hall
    exact hk.2 fun i hi => hall i (le_trans hi hle)
  exact Finset.card_le_card hsub

private noncomputable def psiMapRaw (R : Type*) [CommRing R] (S : Type*) [Ring S] [Algebra R S]
    {n : ℕ} (x : BarMod R S n) (τ : Equiv.Perm (Fin n)) : BarMod R S n :=
  collapseMap R S
    (extBucket (bucketOf ((thetaCube n).1 ∘ chainOfPerm τ)))
    (extBucket_mono _ (bucketOf_thetaCube_mono τ))
    (extBucket_zero _) x

private lemma psiMapRaw_mem {R : Type*} [CommRing R] {S : Type*} [Ring S] [Algebra R S]
    {n : ℕ} (x : BarMod R S n) : psiMapRaw R S x ∈ CubicalBar R S n := by
  intro τ k
  cases n with
  | zero => exact Fin.elim0 k
  | succ m =>
      let τ' := τ * Equiv.swap ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩
      let b₁ := bucketOf ((thetaCube (m + 1)).1 ∘ chainOfPerm τ)
      let b₂ := bucketOf ((thetaCube (m + 1)).1 ∘ chainOfPerm τ')
      let s : Fin (m + 3) → Fin (m + 2) := surjSlot ⟨k.val + 1, by omega⟩
      have hsb : ∀ j, s (b₂ j) = s (b₁ j) := surjSlot_bucketOf_swap (thetaCube (m + 1)) τ k
      simp only [psiMapRaw]
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply,
        ← collapseMap_surjSlot R S ⟨k.val + 1, by omega⟩, collapseMap_comp, collapseMap_comp]
      refine LinearMap.congr_fun (collapseMap_congr R S fun i => ?_) x
      refine Fin.cases rfl (fun j => ?_) i
      refine Fin.lastCases (by simp only [Function.comp_apply, extBucket, Fin.cases_succ, Fin.lastCases_last]) (fun r => ?_) j
      simp only [Function.comp_apply, extBucket, Fin.cases_succ, Fin.lastCases_castSucc]
      exact (hsb r).symm

/-- Simplicial-to-cubical chain map `ψ : BarMod R S n →ₗ[R] CubicalBar R S n`. -/
private noncomputable def psiMap (R : Type*) [CommRing R] (S : Type*) [Ring S] [Algebra R S]
    (n : ℕ) : BarMod R S n →ₗ[R] CubicalBar R S n where
  toFun x := ⟨psiMapRaw R S x, psiMapRaw_mem x⟩
  map_add' x₁ x₂ := by ext τ; exact map_add _ x₁ x₂
  map_smul' r x := by ext τ; exact map_smul _ r x

private lemma psiMap_smulLeft {R : Type*} [CommRing R] {S : Type*} [Ring S] [Algebra R S]
    {n : ℕ} (a : S) (x : BarMod R S n) :
    psiMap R S n (smulLeft R S a x) =
      ⟨cubSmulLeft R S a (psiMap R S n x), cubSmulLeft_mem a _⟩ := by
  ext τ
  exact LinearMap.congr_fun (collapseMap_smulLeft R S a _ _ _) x

private lemma psiMap_smulRight {R : Type*} [CommRing R] {S : Type*} [Ring S] [Algebra R S]
    {n : ℕ} (b : S) (x : BarMod R S n) :
    psiMap R S n (smulRight R S b x) =
      ⟨cubSmulRight R S b (psiMap R S n x), cubSmulRight_mem b _⟩ := by
  ext τ
  exact LinearMap.congr_fun (collapseMap_smulRight R S b _ _ _ (extBucket_last _)) x

private lemma pullback_thetaCube_eq_psiMap {R : Type*} [CommRing R] {S : Type*} [Ring S] [Algebra R S]
    {n : ℕ} (u : CubicalBar R S n) :
    pullback R S (thetaCube n) u = psiMap R S n (u.val 1) := by
  ext τ
  change pullbackRaw (thetaCube n) u τ = psiMapRaw R S (u.val 1) τ
  rw [pullbackRaw_eq_of_mono (thetaCube n) u τ 1 (bucketOf_thetaCube_mono τ)]
  exact LinearMap.congr_fun (collapseMap_congr R S fun _ => rfl) (u.val 1)

private lemma psiMap_eval_permMap {R : Type*} [CommRing R] {S : Type*} [Ring S] [Algebra R S]
    {n : ℕ} (π : Equiv.Perm (Fin n)) (w : CubicalBar R S n) :
    psiMap R S n (w.val π) = pullback R S ((permMap π).comp (thetaCube n)) w := by
  rw [pullback_comp, pullback_thetaCube_eq_psiMap, pullback_permMap_one]

/-- Cubical-to-simplicial chain map `φ : CubicalBar R S n →ₗ[R] BarMod R S n`. -/
private noncomputable def phiMap (R : Type*) [CommRing R] (S : Type*) [Ring S] [Algebra R S]
    (n : ℕ) : CubicalBar R S n →ₗ[R] BarMod R S n where
  toFun w := ∑ π : Equiv.Perm (Fin n), (Equiv.Perm.sign π : ℤ) • w.val π
  map_add' w₁ w₂ := by
    simp only [Submodule.coe_add, Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' r w := by
    simp only [SetLike.val_smul, Pi.smul_apply, RingHom.id_apply]
    change ∑ π : Equiv.Perm (Fin n), (Equiv.Perm.sign π : ℤ) •
        (LinearMap.lsmul R (BarMod R S n) r (w.val π)) =
      LinearMap.lsmul R (BarMod R S n) r
        (∑ π : Equiv.Perm (Fin n), (Equiv.Perm.sign π : ℤ) • w.val π)
    rw [map_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    exact (map_zsmul (LinearMap.lsmul R (BarMod R S n) r) _ _).symm

private lemma phiMap_smulLeft {R : Type*} [CommRing R] {S : Type*} [Ring S] [Algebra R S]
    {n : ℕ} (a : S) (w : CubicalBar R S n) :
    phiMap R S n ⟨cubSmulLeft R S a w, cubSmulLeft_mem a w⟩ =
      smulLeft R S a (phiMap R S n w) := by
  simp only [phiMap, LinearMap.coe_mk, AddHom.coe_mk, cubSmulLeft, map_sum, map_zsmul]

private lemma phiMap_smulRight {R : Type*} [CommRing R] {S : Type*} [Ring S] [Algebra R S]
    {n : ℕ} (b : S) (w : CubicalBar R S n) :
    phiMap R S n ⟨cubSmulRight R S b w, cubSmulRight_mem b w⟩ =
      smulRight R S b (phiMap R S n w) := by
  simp only [phiMap, LinearMap.coe_mk, AddHom.coe_mk, cubSmulRight, map_sum, map_zsmul]

private lemma psiMap_comp_phiMap {R : Type*} [CommRing R] {S : Type*} [Ring S] [Algebra R S]
    (n : ℕ) (w : CubicalBar R S n) :
    psiMap R S n (phiMap R S n w) =
      ∑ π : Equiv.Perm (Fin n), (Equiv.Perm.sign π : ℤ) •
        pullback R S ((permMap π).comp (thetaCube n)) w := by
  simp only [phiMap, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_zsmul, psiMap_eval_permMap]

private lemma psiMap_one {R : Type*} [CommRing R] {S : Type*} [Ring S] [Algebra R S]
    {n : ℕ} (x : BarMod R S n) :
    (psiMap R S n x).val 1 = x := by
  have hb : ∀ j : Fin n, bucketOf ((thetaCube n).1 ∘ chainOfPerm 1) j = j.castSucc.succ := by
    intro j
    ext
    have hfilt : Finset.univ.filter (fun k : Fin (n + 1) =>
        ((thetaCube n).1 ∘ chainOfPerm 1) k j = false) =
        Finset.univ.filter (fun k : Fin (n + 1) => k.val < j.val + 1) := by
      ext k
      have h1s : ∀ x : Fin n, (1 : Equiv.Perm (Fin n)).symm x = x := fun _ => rfl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply, thetaCube,
        chainOfPerm, h1s, decide_eq_false_iff_not]
      constructor
      · intro hnot
        by_contra hge
        exact hnot fun i hi => decide_eq_true (lt_of_le_of_lt hi (by omega))
      · intro hlt hall
        have h0 := decide_eq_true_eq.mp (hall j (le_refl j))
        omega
    simp only [bucketOf, hfilt, Fin.val_succ, Fin.val_castSucc]
    exact card_filter_val_lt (j.val + 1) (by have := j.isLt; omega)
  change collapseMap R S (extBucket (bucketOf ((thetaCube n).1 ∘ chainOfPerm 1))) _ _ x = x
  rw [collapseMap_congr R S (B₂ := (_root_.id : Fin (n + 2) → Fin (n + 2))) (hM₂ := monotone_id)
    (h0₂ := rfl) (fun i => by
      refine Fin.cases rfl (fun j => ?_) i
      refine Fin.lastCases (extBucket_last _) (fun r => ?_) j
      simp only [extBucket, Fin.cases_succ, Fin.lastCases_castSucc, hb, id_eq])]
  rw [collapseMap_id]
  rfl

/-- For any `τ ≠ 1`, `(psiMap R S n x).val τ` lies in the image of `insOne p` for some `p`. -/
private lemma psiMap_ne_one_degen {R : Type*} [CommRing R] {S : Type*} [Ring S] [Algebra R S]
    {n : ℕ} (x : BarMod R S n) (τ : Equiv.Perm (Fin n)) (hτ : τ ≠ 1) :
    ∃ (k : ℕ) (hk : n = k + 1) (p : Fin (k + 1)) (y : BarMod R S k),
      (psiMap R S n x).val τ = hk ▸ insOne R S p y := by
  cases n with
  | zero => exact False.elim (hτ (Subsingleton.elim τ 1))
  | succ k =>
      let b := bucketOf ((thetaCube (k + 1)).1 ∘ chainOfPerm τ)
      have hb_pos : ∀ j : Fin (k + 1), 1 ≤ (b j).val := by
        intro j
        have h0 : ((thetaCube (k + 1)).1 ∘ chainOfPerm τ) 0 j = false := by
          simp only [Function.comp_apply, thetaCube, chainOfPerm, decide_eq_false_iff_not,
            decide_eq_true_eq]
          intro hall
          have := hall j (le_refl j)
          simp at this
        have hmem : (0 : Fin (k + 2)) ∈ Finset.univ.filter
            (fun r : Fin (k + 2) => ((thetaCube (k + 1)).1 ∘ chainOfPerm τ) r j = false) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
        exact Finset.card_pos.mpr ⟨0, hmem⟩
      have hb_le : ∀ j : Fin (k + 1), (b j).val ≤ k + 1 := by
        intro j
        have hlast : ((thetaCube (k + 1)).1 ∘ chainOfPerm τ) (Fin.last (k + 1)) j = true := by
          simp only [Function.comp_apply, thetaCube, chainOfPerm, decide_eq_true_eq]
          intro i _
          exact (τ.symm i).isLt
        have hsub : Finset.univ.filter
            (fun r : Fin (k + 2) => ((thetaCube (k + 1)).1 ∘ chainOfPerm τ) r j = false) ⊆
            Finset.univ.erase (Fin.last (k + 1)) := by
          intro r hr
          rw [Finset.mem_filter] at hr
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
          intro hrl
          rw [hrl, hlast] at hr
          exact Bool.noConfusion hr.2
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hcard
        exact hcard
      have hnot_inj : ¬ Function.Injective b := by
        intro hinj
        have hstrict : StrictMono b := (bucketOf_thetaCube_mono τ).strictMono_of_injective hinj
        have hbeq : ∀ j : Fin (k + 1), (b j).val = j.val + 1 := by
          intro j
          have hge : ∀ i : Fin (k + 1), i.val + 1 ≤ (b i).val := by
            intro i
            induction i using Fin.induction with
            | zero => exact hb_pos 0
            | succ r ih =>
                have hlt : (b r.castSucc).val < (b r.succ).val := hstrict Fin.castSucc_lt_succ
                simp at ih ⊢; omega
          have hle_j : ∀ i : Fin (k + 1), (b i).val ≤ i.val + 1 := by
            intro i
            by_contra hgt
            have hstep : ∀ d : ℕ, ∀ (a : Fin (k + 1)) (ha : a.val + d < k + 1),
                (b a).val + d ≤ (b ⟨a.val + d, ha⟩).val := by
              intro d
              induction d with
              | zero => intro a _; simp
              | succ d ih =>
                  intro a ha
                  have ha' : a.val + d < k + 1 := by omega
                  have h1 := ih a ha'
                  have h2 : (b ⟨a.val + d, ha'⟩).val < (b ⟨a.val + d + 1, ha⟩).val :=
                    hstrict (by rw [Fin.lt_def]; simp)
                  have h2' : (b ⟨a.val + d, ha'⟩).val < (b ⟨a.val + (d + 1), ha⟩).val := h2
                  omega
            have hd : i.val + (k - i.val) < k + 1 := by have := i.isLt; omega
            have h := hstep (k - i.val) i hd
            have hlast_le := hb_le ⟨i.val + (k - i.val), hd⟩
            omega
          exact le_antisymm (hle_j j) (hge j)
        have hτsym : ∀ j : Fin (k + 1), (τ.symm j).val ≤ j.val := by
          intro j
          have hnot_false : ((thetaCube (k + 1)).1 ∘ chainOfPerm τ) j.succ j ≠ false := by
            intro hf
            have hlt := (bucketOf_spec _ ((thetaCube (k + 1)).2.comp (chainOfPerm_mono τ)) j j.succ).mp hf
            have heq := hbeq j
            change j.val + 1 < (b j).val at hlt
            omega
          have htrue : ((thetaCube (k + 1)).1 ∘ chainOfPerm τ) j.succ j = true :=
            Bool.eq_true_of_not_eq_false hnot_false
          simp only [Function.comp_apply, thetaCube, chainOfPerm, decide_eq_true_eq] at htrue
          have hlt := htrue j (le_refl j)
          simp at hlt; omega
        have hτ_eq : τ.symm = 1 := by
          refine Equiv.ext fun j => Fin.ext ?_
          by_contra hne
          have hlt : (τ.symm j).val < j.val := lt_of_le_of_ne (hτsym j) hne
          have hsum1 : ∑ i : Fin (k + 1), (τ.symm i).val = ∑ i : Fin (k + 1), i.val :=
            Equiv.sum_comp τ.symm (fun i : Fin (k + 1) => i.val)
          have hsum2 : ∑ i : Fin (k + 1), (τ.symm i).val < ∑ i : Fin (k + 1), i.val :=
            Finset.sum_lt_sum (fun i _ => hτsym i) ⟨j, Finset.mem_univ _, hlt⟩
          omega
        exact hτ (by rw [← Equiv.symm_symm τ, hτ_eq]; rfl)
      have hmiss : ∃ p : Fin (k + 1), ∀ j : Fin (k + 1), b j ≠ p.castSucc.succ := by
        let f : Fin (k + 1) → Fin (k + 1) := fun j => ⟨(b j).val - 1, by have := hb_le j; omega⟩
        have hf_not_inj : ¬ Function.Injective f := by
          intro hfi
          apply hnot_inj
          intro j₁ j₂ heq
          apply hfi
          ext; simp [f, heq]
        have hf_not_surj : ¬ Function.Surjective f := fun hsurj =>
          hf_not_inj (Finite.injective_iff_surjective.mpr hsurj)
        unfold Function.Surjective at hf_not_surj
        push Not at hf_not_surj
        obtain ⟨p, hp⟩ := hf_not_surj
        refine ⟨p, fun j heq => hp j ?_⟩
        ext; simp only [f]; have := congrArg Fin.val heq; simp at this; omega
      obtain ⟨p, hp⟩ := hmiss
      let B' : Fin (k + 3) → Fin (k + 2) := fun i =>
        finRemove p.castSucc.succ (extBucket b i) (by
          refine Fin.cases ?_ (fun y => ?_) i
          · simp only [extBucket, Fin.cases_zero]; exact (Fin.succ_ne_zero _).symm
          · refine Fin.lastCases ?_ (fun r => ?_) y
            · simp only [extBucket, Fin.cases_succ, Fin.lastCases_last]
              intro h; have := congrArg Fin.val h; simp at this; omega
            · simp only [extBucket, Fin.cases_succ, Fin.lastCases_castSucc]
              exact hp r)
      have hMB' : Monotone B' := by
        intro i₁ i₂ hle
        have hex := extBucket_mono b (bucketOf_thetaCube_mono τ) hle
        unfold B' finRemove
        by_cases h1 : extBucket b i₁ < p.castSucc.succ <;> by_cases h2 : extBucket b i₂ < p.castSucc.succ
        · simp only [dif_pos h1, dif_pos h2]; rw [Fin.le_iff_val_le_val]; exact hex
        · simp only [dif_pos h1, dif_neg h2]; rw [Fin.le_iff_val_le_val]; dsimp only
          have ha : (extBucket b i₁).val < p.val + 1 := h1
          have hb' : p.val + 1 ≤ (extBucket b i₂).val := not_lt.mp h2
          omega
        · exact False.elim (h1 (lt_of_le_of_lt hex h2))
        · simp only [dif_neg h1, dif_neg h2]; rw [Fin.le_iff_val_le_val]; dsimp only
          have : (extBucket b i₁).val ≤ (extBucket b i₂).val := hex
          omega
      have h0B' : B' 0 = 0 := by
        ext; simp [B', extBucket, finRemove]
      refine ⟨k, rfl, p, collapseMap R S B' hMB' h0B' x, ?_⟩
      change collapseMap R S (extBucket b) _ _ x = insOneAfter R S p.castSucc (collapseMap R S B' hMB' h0B' x)
      rw [← collapseMap_injAfter R S p.castSucc]
      have hcomp := LinearMap.congr_fun
        (collapseMap_comp R S B' hMB' h0B' (injAfter p.castSucc) (injAfter_mono _) (injAfter_zero _)) x
      simp only [LinearMap.comp_apply] at hcomp
      rw [hcomp]
      refine LinearMap.congr_fun (collapseMap_congr R S fun i => ?_) x
      simp only [Function.comp_apply, injAfter, B']
      unfold finRemove
      split_ifs with hlt
      · have hc : (⟨(extBucket b i).val, lt_of_lt_of_le hlt (Nat.le_of_lt_succ p.castSucc.succ.isLt)⟩ : Fin (k + 2)).castSucc < p.castSucc.succ := hlt
        rw [Fin.succAbove_of_castSucc_lt _ _ hc]; ext; rfl
      · have hne : extBucket b i ≠ p.castSucc.succ := by
          refine Fin.cases ?_ (fun y => ?_) i
          · simp only [extBucket, Fin.cases_zero]; exact (Fin.succ_ne_zero _).symm
          · refine Fin.lastCases ?_ (fun r => ?_) y
            · simp only [extBucket, Fin.cases_succ, Fin.lastCases_last]
              intro h; have := congrArg Fin.val h; simp at this; omega
            · simp only [extBucket, Fin.cases_succ, Fin.lastCases_castSucc]
              exact hp r
        have hgt : p.castSucc.succ.val < (extBucket b i).val :=
          lt_of_le_of_ne (not_lt.mp hlt) (fun heq => hne (Fin.ext heq.symm))
        simp only [Fin.val_succ, Fin.val_castSucc] at hgt
        have hle : p.castSucc.succ ≤ (⟨(extBucket b i).val - 1, by omega⟩ : Fin (k + 2)).castSucc := by
          rw [Fin.le_iff_val_le_val]; simp only [Fin.val_succ, Fin.val_castSucc]; omega
        rw [Fin.succAbove_of_le_castSucc _ _ hle]; ext; simp only [Fin.val_succ]; omega

end FaceDegenAndPhiPsi


section ChainMapsAndNormalizations

private lemma fin_sum_univ_succ {A : Type*} [AddCommMonoid A] {n : ℕ} (f : Fin (n + 1) → A) :
    ∑ i : Fin (n + 1), f i = f 0 + ∑ i : Fin n, f i.succ := by
  have huniv : (Finset.univ : Finset (Fin (n + 1))) =
      insert 0 (Finset.univ.image Fin.succ) := by
    ext x
    refine Fin.cases (by simp) (fun r => by simp) x
  rw [huniv, Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h => Fin.succ_injective _ h)]

private lemma fin_sum_univ_castSucc {A : Type*} [AddCommMonoid A] {n : ℕ} (f : Fin (n + 1) → A) :
    ∑ i : Fin (n + 1), f i = (∑ i : Fin n, f i.castSucc) + f (Fin.last n) := by
  have huniv : (Finset.univ : Finset (Fin (n + 1))) =
      insert (Fin.last n) (Finset.univ.image Fin.castSucc) := by
    ext x
    refine Fin.lastCases (by simp) (fun r => by simp) x
  rw [huniv, Finset.sum_insert (by simp),
    Finset.sum_image (fun _ _ _ _ h => Fin.castSucc_injective _ h), add_comm]

private lemma sign_permCons_zero {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign (permCons 0 τ) = Equiv.Perm.sign τ := by
  let emb : Equiv.Perm (Fin n) →* Equiv.Perm (Fin (n + 1)) :=
    { toFun := permCons 0
      map_one' := by
        ext x
        refine Fin.cases rfl (fun r => ?_) x
        simp [permCons]
      map_mul' := fun σ₁ σ₂ => by
        ext x
        refine Fin.cases rfl (fun r => ?_) x
        simp [permCons] }
  change Equiv.Perm.sign (emb τ) = Equiv.Perm.sign τ
  refine Equiv.Perm.swap_induction_on τ (by simp) (fun σ a b hab ih => ?_)
  rw [map_mul, map_mul, map_mul, ih]
  congr 1
  have hswap : emb (Equiv.swap a b) = Equiv.swap a.succ b.succ := by
    ext x
    refine Fin.cases ?_ (fun r => ?_) x
    · simp only [emb, MonoidHom.coe_mk, OneHom.coe_mk, permCons, Equiv.coe_fn_mk, Fin.cons_zero]
      rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero a).symm (Fin.succ_ne_zero b).symm]
    · simp only [emb, MonoidHom.coe_mk, OneHom.coe_mk, permCons, Equiv.coe_fn_mk, Fin.cons_succ,
        Fin.succAbove_zero]
      by_cases ha : r = a
      · subst ha; rw [Equiv.swap_apply_left, Equiv.swap_apply_left]
      · by_cases hb : r = b
        · subst hb; rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
        · rw [Equiv.swap_apply_of_ne_of_ne ha hb,
            Equiv.swap_apply_of_ne_of_ne (fun h => ha (Fin.succ_injective _ h))
              (fun h => hb (Fin.succ_injective _ h))]
  rw [hswap, Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap (fun h => hab (Fin.succ_injective _ h))]

private lemma sign_permCons_one {n : ℕ} (i : Fin (n + 1)) :
    (Equiv.Perm.sign (permCons i 1) : ℤ) = (-1 : ℤ) ^ i.val := by
  induction i using Fin.induction with
  | zero =>
      have h1 : permCons (0 : Fin (n + 1)) 1 = 1 := by
        ext x; refine Fin.cases rfl (fun r => ?_) x; simp [permCons]
      rw [h1]; simp
  | succ r ih =>
      have hstep : permCons r.succ 1 =
          Equiv.swap r.castSucc r.succ * permCons r.castSucc 1 := by
        ext x
        refine Fin.cases ?_ (fun j => ?_) x
        · simp [permCons]
        · simp only [permCons, Equiv.coe_fn_mk, Fin.cons_succ, Equiv.Perm.one_apply,
            Equiv.Perm.mul_apply]
          by_cases hlt : j < r
          · have hc1 : j.castSucc < r.castSucc := Fin.castSucc_lt_castSucc_iff.mpr hlt
            have hc2 : j.castSucc < r.succ := lt_trans hc1 Fin.castSucc_lt_succ
            rw [Fin.succAbove_of_castSucc_lt _ _ hc1, Fin.succAbove_of_castSucc_lt _ _ hc2,
              Equiv.swap_apply_of_ne_of_ne (ne_of_lt hc1) (ne_of_lt hc2)]
          · by_cases heq : j = r
            · subst heq
              rw [Fin.succAbove_of_le_castSucc _ _ (le_refl _),
                Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ, Equiv.swap_apply_right]
            · have hgt : r < j := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
              have hle1 : r.castSucc ≤ j.castSucc := Fin.castSucc_le_castSucc_iff.mpr (le_of_lt hgt)
              have hle2 : r.succ ≤ j.castSucc := by rw [Fin.le_iff_val_le_val]; simp; omega
              rw [Fin.succAbove_of_le_castSucc _ _ hle1, Fin.succAbove_of_le_castSucc _ _ hle2,
                Equiv.swap_apply_of_ne_of_ne (ne_of_gt (lt_of_le_of_lt hle1 Fin.castSucc_lt_succ))
                  (ne_of_gt (lt_of_le_of_lt hle2 Fin.castSucc_lt_succ))]
      rw [hstep, map_mul, Units.val_mul, Equiv.Perm.sign_swap (ne_of_lt Fin.castSucc_lt_succ), ih]
      simp [pow_succ, mul_comm]

private lemma sign_permCons {n : ℕ} (i : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
    (Equiv.Perm.sign (permCons i τ) : ℤ) = (-1 : ℤ) ^ i.val * (Equiv.Perm.sign τ : ℤ) := by
  have hmul : permCons i τ = permCons i 1 * permCons 0 τ := by
    ext x
    refine Fin.cases ?_ (fun r => ?_) x
    · simp [permCons]
    · simp [permCons]
  rw [hmul, map_mul, Units.val_mul, sign_permCons_one, sign_permCons_zero]

private lemma sign_permSnoc_last {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign (permSnoc τ (Fin.last n)) = Equiv.Perm.sign τ := by
  let emb : Equiv.Perm (Fin n) →* Equiv.Perm (Fin (n + 1)) :=
    { toFun := fun σ => permSnoc σ (Fin.last n)
      map_one' := by
        ext x
        refine Fin.lastCases (by simp [permSnoc]) (fun r => ?_) x
        simp [permSnoc]
      map_mul' := fun σ₁ σ₂ => by
        ext x
        refine Fin.lastCases (by simp [permSnoc]) (fun r => ?_) x
        simp [permSnoc] }
  change Equiv.Perm.sign (emb τ) = Equiv.Perm.sign τ
  refine Equiv.Perm.swap_induction_on τ (by simp) (fun σ a b hab ih => ?_)
  rw [map_mul, map_mul, map_mul, ih]
  congr 1
  have hswap : emb (Equiv.swap a b) = Equiv.swap a.castSucc b.castSucc := by
    ext x
    refine Fin.lastCases ?_ (fun r => ?_) x
    · simp only [emb, MonoidHom.coe_mk, OneHom.coe_mk, permSnoc, Equiv.coe_fn_mk,
        Fin.snoc_last]
      rw [Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_lt_last a).ne' (Fin.castSucc_lt_last b).ne']
    · simp only [emb, MonoidHom.coe_mk, OneHom.coe_mk, permSnoc, Equiv.coe_fn_mk,
        Fin.snoc_castSucc, Fin.succAbove_last]
      by_cases ha : r = a
      · subst ha; rw [Equiv.swap_apply_left, Equiv.swap_apply_left]
      · by_cases hb : r = b
        · subst hb; rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
        · rw [Equiv.swap_apply_of_ne_of_ne ha hb,
            Equiv.swap_apply_of_ne_of_ne (fun h => ha (Fin.castSucc_injective _ h))
              (fun h => hb (Fin.castSucc_injective _ h))]
  rw [hswap, Equiv.Perm.sign_swap hab,
    Equiv.Perm.sign_swap (fun h => hab (Fin.castSucc_injective _ h))]

private lemma sign_permSnoc_one {n : ℕ} (i : Fin (n + 1)) :
    (Equiv.Perm.sign (permSnoc 1 i) : ℤ) = (-1 : ℤ) ^ (n - i.val) := by
  induction i using Fin.reverseInduction with
  | last =>
      have h1 : permSnoc 1 (Fin.last n) = 1 := by
        ext x; refine Fin.lastCases (by simp [permSnoc]) (fun r => ?_) x; simp [permSnoc]
      rw [h1]; simp
  | cast r ih =>
      have hstep : permSnoc 1 r.castSucc =
          Equiv.swap r.castSucc r.succ * permSnoc 1 r.succ := by
        ext x
        refine Fin.lastCases ?_ (fun j => ?_) x
        · simp [permSnoc]
        · simp only [permSnoc, Equiv.coe_fn_mk, Fin.snoc_castSucc, Equiv.Perm.one_apply,
            Equiv.Perm.mul_apply]
          by_cases hlt : j < r
          · have hc1 : j.castSucc < r.castSucc := Fin.castSucc_lt_castSucc_iff.mpr hlt
            have hc2 : j.castSucc < r.succ := lt_trans hc1 Fin.castSucc_lt_succ
            rw [Fin.succAbove_of_castSucc_lt _ _ hc1, Fin.succAbove_of_castSucc_lt _ _ hc2,
              Equiv.swap_apply_of_ne_of_ne (ne_of_lt hc1) (ne_of_lt hc2)]
          · by_cases heq : j = r
            · subst heq
              rw [Fin.succAbove_of_le_castSucc _ _ (le_refl _),
                Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ, Equiv.swap_apply_left]
            · have hgt : r < j := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
              have hle1 : r.castSucc ≤ j.castSucc := Fin.castSucc_le_castSucc_iff.mpr (le_of_lt hgt)
              have hle2 : r.succ ≤ j.castSucc := by rw [Fin.le_iff_val_le_val]; simp; omega
              rw [Fin.succAbove_of_le_castSucc _ _ hle1, Fin.succAbove_of_le_castSucc _ _ hle2,
                Equiv.swap_apply_of_ne_of_ne (ne_of_gt (lt_of_le_of_lt hle1 Fin.castSucc_lt_succ))
                  (ne_of_gt (lt_of_le_of_lt hle2 Fin.castSucc_lt_succ))]
      rw [hstep, map_mul, Units.val_mul, Equiv.Perm.sign_swap (ne_of_lt Fin.castSucc_lt_succ), ih]
      have hsub : n - r.castSucc.val = (n - r.succ.val) + 1 := by simp; omega
      rw [hsub, pow_succ, mul_comm]
      rfl

private lemma sign_permSnoc {n : ℕ} (τ : Equiv.Perm (Fin n)) (i : Fin (n + 1)) :
    (Equiv.Perm.sign (permSnoc τ i) : ℤ) = (-1 : ℤ) ^ (n - i.val) * (Equiv.Perm.sign τ : ℤ) := by
  have hmul : permSnoc τ i = permSnoc 1 i * permSnoc τ (Fin.last n) := by
    ext x
    refine Fin.lastCases ?_ (fun r => ?_) x
    · simp [permSnoc]
    · simp [permSnoc]
  rw [hmul, map_mul, Units.val_mul, sign_permSnoc_one, sign_permSnoc_last]

private def permConsEquiv (n : ℕ) :
    Fin (n + 1) × Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin (n + 1)) where
  toFun p := permCons p.1 p.2
  invFun π := (π 0, permRemoveVal π (π 0))
  left_inv p := by
    rcases p with ⟨i, τ⟩
    ext
    · rfl
    · simp only [permRemoveVal, Equiv.coe_fn_mk]
      have h0 : permCons i τ 0 = i := rfl
      have hs : (permCons i τ).symm i = 0 := by
        apply (permCons i τ).injective; rw [Equiv.apply_symm_apply]; rfl
      simp only [h0, hs, Fin.succAbove_zero]
      exact congrArg Fin.val (finRemove_succAbove_eq i (τ _))
  right_inv π := by
    ext x
    refine Fin.cases ?_ (fun r => ?_) x
    · rfl
    · simp only [permCons, Equiv.coe_fn_mk, Fin.cons_succ, permRemoveVal, Equiv.symm_apply_apply,
        Fin.succAbove_zero]
      unfold finRemove
      split_ifs with hlt
      · have hc : (⟨(π r.succ).val, lt_of_lt_of_le hlt (Nat.le_of_lt_succ (π 0).isLt)⟩ : Fin n).castSucc < π 0 := hlt
        rw [Fin.succAbove_of_castSucc_lt _ _ hc]; rfl
      · have hne : π r.succ ≠ π 0 := fun h => Fin.succ_ne_zero r (π.injective h)
        have hgt : (π 0).val < (π r.succ).val :=
          lt_of_le_of_ne (not_lt.mp hlt) (fun heq => hne (Fin.ext heq.symm))
        have hle : π 0 ≤ (⟨(π r.succ).val - 1, by omega⟩ : Fin n).castSucc := by
          rw [Fin.le_iff_val_le_val]; simp; omega
        rw [Fin.succAbove_of_le_castSucc _ _ hle]
        exact Nat.sub_add_cancel (by omega : 1 ≤ (π r.succ).val)

private def permSnocEquiv (n : ℕ) :
    Fin (n + 1) × Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin (n + 1)) where
  toFun p := permSnoc p.2 p.1
  invFun π := (π (Fin.last n), permRemoveVal π (π (Fin.last n)))
  left_inv p := by
    rcases p with ⟨i, τ⟩
    ext
    · simp [permSnoc]
    · simp only [permRemoveVal, Equiv.coe_fn_mk]
      have hl : permSnoc τ i (Fin.last n) = i := by simp [permSnoc]
      have hs : (permSnoc τ i).symm i = Fin.last n := by
        apply (permSnoc τ i).injective; rw [Equiv.apply_symm_apply]; exact hl.symm
      have hval : ∀ r : Fin n,
          finRemove ((permSnoc τ i) (Fin.last n))
            ((permSnoc τ i) (((permSnoc τ i).symm ((permSnoc τ i) (Fin.last n))).succAbove r))
            (by intro h; have h' := (permSnoc τ i).injective h; rw [Equiv.symm_apply_apply] at h'; exact Fin.succAbove_ne (Fin.last n) r h') = τ r := by
        intro r
        have h1 : (permSnoc τ i) (((permSnoc τ i).symm i).succAbove r) =
            i.succAbove (τ r) := by
          rw [hs, Fin.succAbove_last]; simp [permSnoc]
        have h2 : finRemove i (i.succAbove (τ r)) (Fin.succAbove_ne i (τ r)) = τ r :=
          finRemove_succAbove_eq i (τ r)
        simpa only [hl, h1] using h2
      exact congrArg Fin.val (hval _)
  right_inv π := by
    ext x
    refine Fin.lastCases ?_ (fun r => ?_) x
    · simp [permSnoc]
    · simp only [permSnoc, Equiv.coe_fn_mk, Fin.snoc_castSucc, permRemoveVal,
        Equiv.symm_apply_apply, Fin.succAbove_last]
      unfold finRemove
      split_ifs with hlt
      · have hc : (⟨(π r.castSucc).val, lt_of_lt_of_le hlt (Nat.le_of_lt_succ (π (Fin.last n)).isLt)⟩ : Fin n).castSucc < π (Fin.last n) := hlt
        rw [Fin.succAbove_of_castSucc_lt _ _ hc]; rfl
      · have hne : π r.castSucc ≠ π (Fin.last n) := fun h =>
          (Fin.castSucc_lt_last r).ne (π.injective h)
        have hgt : (π (Fin.last n)).val < (π r.castSucc).val :=
          lt_of_le_of_ne (not_lt.mp hlt) (fun heq => hne (Fin.ext heq.symm))
        have hle : π (Fin.last n) ≤ (⟨(π r.castSucc).val - 1, by omega⟩ : Fin n).castSucc := by
          rw [Fin.le_iff_val_le_val]; simp; omega
        rw [Fin.succAbove_of_le_castSucc _ _ hle]
        exact Nat.sub_add_cancel (by omega : 1 ≤ (π r.castSucc).val)

/-- Characteristic-free cancellation of an alternating sum invariant under a right swap. -/
private lemma sum_sign_smul_eq_zero_of_swap {n : ℕ} {A : Type*} [AddCommGroup A]
    (s : Equiv.Perm (Fin n)) (hs_sign : Equiv.Perm.sign s = -1) (hs_sq : s * s = 1)
    (F : Equiv.Perm (Fin n) → A) (hF : ∀ π, F (π * s) = F π) :
    ∑ π : Equiv.Perm (Fin n), (Equiv.Perm.sign π : ℤ) • F π = 0 := by
  let Spos : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter (fun π => Equiv.Perm.sign π = 1)
  let Sneg : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter (fun π => Equiv.Perm.sign π ≠ 1)
  have hsplit : ∑ π : Equiv.Perm (Fin n), (Equiv.Perm.sign π : ℤ) • F π =
      (∑ π ∈ Spos, (Equiv.Perm.sign π : ℤ) • F π) +
      (∑ π ∈ Sneg, (Equiv.Perm.sign π : ℤ) • F π) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun π => Equiv.Perm.sign π = 1)]
  rw [hsplit]
  have hneg_eq : ∑ π ∈ Sneg, (Equiv.Perm.sign π : ℤ) • F π =
      ∑ π ∈ Spos, (-1 : ℤ) • F π := by
    refine Finset.sum_bij (fun π _ => π * s) ?_ ?_ ?_ ?_
    · intro π hπ
      rw [Finset.mem_filter] at hπ ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hne : Equiv.Perm.sign π = -1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h1 | hm1
        · exact False.elim (hπ.2 h1)
        · exact hm1
      rw [map_mul, hne, hs_sign]; simp
    · intro π₁ _ π₂ _ heq
      have := congrArg (· * s) heq
      simpa [mul_assoc, hs_sq] using this
    · intro π hπ
      rw [Finset.mem_filter] at hπ
      refine ⟨π * s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp [mul_assoc, hs_sq]⟩
      rw [map_mul, hπ.2, hs_sign, one_mul]
      decide
    · intro π hπ
      rw [Finset.mem_filter] at hπ
      have hne : Equiv.Perm.sign π = -1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h1 | hm1
        · exact False.elim (hπ.2 h1)
        · exact hm1
      rw [hne, hF π]; rfl
  have hpos_eq : ∑ π ∈ Spos, (Equiv.Perm.sign π : ℤ) • F π = ∑ π ∈ Spos, (1 : ℤ) • F π :=
    Finset.sum_congr rfl fun π hπ => by rw [(Finset.mem_filter.mp hπ).2]; rfl
  rw [hpos_eq, hneg_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun π _ => ?_
  simp

private lemma sum_prod_univ {α β M : Type*} [Fintype α] [Fintype β] [AddCommMonoid M]
    (f : α × β → M) :
    ∑ p : α × β, f p = ∑ a : α, ∑ b : β, f (a, b) := by
  have h1 : (Finset.univ : Finset (α × β)) = Finset.univ ×ˢ Finset.univ := by
    ext ⟨a, b⟩; simp
  rw [h1, Finset.sum_product]

private lemma sum_prod_comm {α β M : Type*} [Fintype α] [Fintype β] [AddCommMonoid M]
    (f : α × β → M) :
    ∑ p : α × β, f p = ∑ b : β, ∑ a : α, f (a, b) := by
  have h1 : (Finset.univ : Finset (α × β)) = Finset.univ ×ˢ Finset.univ := by
    ext ⟨a, b⟩; simp
  rw [h1, Finset.sum_product, Finset.sum_comm]

private lemma phiMap_bdySq {R : Type*} [CommRing R] {S : Type*} [Ring S] [Algebra R S]
    (n : ℕ) (w : CubicalBar R S (n + 1)) :
    bdyTri R S n (phiMap R S (n + 1) w) = phiMap R S n (bdySq R S n w) := by
  simp only [phiMap, LinearMap.coe_mk, AddHom.coe_mk, bdyTri, map_sum, map_zsmul,
    LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, Finset.smul_sum]
  rw [Finset.sum_comm]
  rw [fin_sum_univ_succ]
  have hmid : ∑ j : Fin (n + 1),
      ∑ π : Equiv.Perm (Fin (n + 1)),
        (Equiv.Perm.sign π : ℤ) • ((-1 : ℤ) ^ j.succ.val • mulSlot R S j.succ (w.val π)) =
      ∑ π : Equiv.Perm (Fin (n + 1)),
        (Equiv.Perm.sign π : ℤ) •
          ((-1 : ℤ) ^ (n + 1) • mulSlot R S (Fin.last (n + 1)) (w.val π)) := by
    rw [fin_sum_univ_castSucc]
    have hzero : ∑ k : Fin n,
        ∑ π : Equiv.Perm (Fin (n + 1)),
          (Equiv.Perm.sign π : ℤ) •
            ((-1 : ℤ) ^ k.castSucc.succ.val • mulSlot R S k.castSucc.succ (w.val π)) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      let s := Equiv.swap (⟨k.val, by omega⟩ : Fin (n + 1)) ⟨k.val + 1, by omega⟩
      have hne : (⟨k.val, by omega⟩ : Fin (n + 1)) ≠ ⟨k.val + 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; simp at this
      refine sum_sign_smul_eq_zero_of_swap s (Equiv.Perm.sign_swap hne)
        (Equiv.swap_mul_self _ _) _ fun π => ?_
      congr 1
      have hw := w.property π k
      have hk : k.castSucc.succ = (⟨k.val + 1, by omega⟩ : Fin (n + 2)) := by ext; simp
      rw [hk]
      exact hw.symm
    rw [hzero, zero_add]
    rfl
  rw [hmid]
  have hfirst : ∑ π : Equiv.Perm (Fin (n + 1)),
      (Equiv.Perm.sign π : ℤ) • ((-1 : ℤ) ^ (0 : Fin (n + 2)).val • mulSlot R S 0 (w.val π)) =
      ∑ τ : Equiv.Perm (Fin n), (Equiv.Perm.sign τ : ℤ) •
        ∑ i : Fin (n + 1), ((-1 : ℤ) ^ i.val) • mulSlot R S 0 (w.val (permCons i τ)) := by
    rw [← (permConsEquiv n).sum_comp, sum_prod_comm]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [permConsEquiv, Equiv.coe_fn_mk, Fin.val_zero, pow_zero, one_zsmul, sign_permCons,
      mul_smul, smul_comm ((-1 : ℤ) ^ i.val)]
  have hlast : ∑ π : Equiv.Perm (Fin (n + 1)),
      (Equiv.Perm.sign π : ℤ) •
        ((-1 : ℤ) ^ (n + 1) • mulSlot R S (Fin.last (n + 1)) (w.val π)) =
      ∑ τ : Equiv.Perm (Fin n), (Equiv.Perm.sign τ : ℤ) •
        ∑ i : Fin (n + 1), ((-1 : ℤ) ^ i.val) •
          (- mulSlot R S (Fin.last (n + 1)) (w.val (permSnoc τ i))) := by
    rw [← (permSnocEquiv n).sum_comp, sum_prod_comm]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [permSnocEquiv, Equiv.coe_fn_mk, sign_permSnoc, smul_neg, ← neg_smul, smul_smul]
    congr 1
    have hpow : (-1 : ℤ) ^ (n - i.val) * (-1 : ℤ) ^ (n + 1) = -((-1 : ℤ) ^ i.val) := by
      have hi : i.val ≤ n := Nat.le_of_lt_succ i.isLt
      have hsum : (n - i.val) + (n + 1) = 2 * (n - i.val) + (i.val + 1) := by omega
      rw [← pow_add, hsum, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_succ, mul_neg_one]
    calc
      (-1 : ℤ) ^ (n - i.val) * ↑(Equiv.Perm.sign τ) * (-1 : ℤ) ^ (n + 1)
          = ↑(Equiv.Perm.sign τ) * ((-1 : ℤ) ^ (n - i.val) * (-1 : ℤ) ^ (n + 1)) := by ring
      _ = ↑(Equiv.Perm.sign τ) * -((-1 : ℤ) ^ i.val) := by rw [hpow]
  rw [hfirst, hlast, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← smul_add, ← Finset.sum_add_distrib]
  congr 1
  simp only [bdySq, bdySqRaw, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← smul_add, sub_eq_add_neg]

private lemma phiMap_degenSq_zero {R : Type*} [CommRing R] {S : Type*} [Ring S] [Algebra R S]
    {M : Type*} [AddCommGroup M] [Module R M]
    {n : ℕ} (f : BarMod R S (n + 1) →ₗ[R] M)
    (hf : ∀ (p : Fin (n + 1)) (u : BarMod R S n), f (insOne R S p u) = 0)
    (i : Fin (n + 1)) (w : CubicalBar R S n) :
    f (phiMap R S (n + 1) (pullback R S (projMap i) w)) = 0 := by
  simp only [phiMap, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_zsmul]
  refine Finset.sum_eq_zero fun π _ => ?_
  rw [pullback_projMap]
  change (Equiv.Perm.sign π : ℤ) • f (insOne R S (π.symm i) (w.val (permRemoveVal π i))) = 0
  rw [hf, smul_zero]

private lemma pullback_faceInc_true_psiMap {R : Type*} [CommRing R] {S : Type*} [Ring S]
    [Algebra R S] {n : ℕ} (i : Fin (n + 1)) (x : BarMod R S (n + 1)) :
    pullback R S (faceInc i true) (psiMap R S (n + 1) x) =
      psiMap R S n (mulSlot R S i.castSucc x) := by
  ext τ
  rw [pullback_faceInc_true]
  change mulSlot R S 0
      (collapseMap R S (extBucket (bucketOf ((thetaCube (n + 1)).1 ∘ chainOfPerm (permCons i τ))))
        _ _ x) =
    collapseMap R S (extBucket (bucketOf ((thetaCube n).1 ∘ chainOfPerm τ))) _ _
      (mulSlot R S i.castSucc x)
  rw [← collapseMap_surjSlot R S 0, ← collapseMap_surjSlot R S i.castSucc,
    ← LinearMap.comp_apply, ← LinearMap.comp_apply, collapseMap_comp, collapseMap_comp]
  refine LinearMap.congr_fun (collapseMap_congr R S fun u => ?_) x
  have hslot : ∀ j : Fin (n + 1),
      surjSlot (0 : Fin (n + 2))
        (bucketOf ((thetaCube (n + 1)).1 ∘ chainOfPerm (permCons i τ)) j) =
      extBucket (bucketOf ((thetaCube n).1 ∘ chainOfPerm τ)) (surjSlot i.castSucc j.castSucc.succ) := by
    intro j
    have hlt_or : j < i ∨ j = i ∨ i < j := lt_trichotomy j i
    rcases hlt_or with hlt | rfl | hgt
    · -- j < i: thetaCube (n+1) at permCons i τ on step k.succ matches thetaCube n at τ on step k
      let j' : Fin n := ⟨j.val, by omega⟩
      have hsurj : surjSlot i.castSucc j.castSucc.succ = j'.castSucc.succ := by
        unfold surjSlot
        have hle : j.castSucc.succ ≤ i.castSucc.castSucc := by
          rw [Fin.le_iff_val_le_val]; simp; omega
        rw [dif_pos hle]; ext; simp [j']
      rw [hsurj]
      simp only [extBucket, Fin.cases_succ, Fin.lastCases_castSucc]
      have hb_eq : (bucketOf ((thetaCube (n + 1)).1 ∘ chainOfPerm (permCons i τ)) j).val =
          (bucketOf ((thetaCube n).1 ∘ chainOfPerm τ) j').val + 1 := by
        have hfilt : Finset.univ.filter (fun k : Fin (n + 2) =>
            ((thetaCube (n + 1)).1 ∘ chainOfPerm (permCons i τ)) k j = false) =
            insert (0 : Fin (n + 2))
              ((Finset.univ.filter (fun k : Fin (n + 1) =>
                ((thetaCube n).1 ∘ chainOfPerm τ) k j' = false)).image Fin.succ) := by
          ext k
          refine Fin.cases ?_ (fun k' => ?_) k
          · simp only [Finset.mem_insert, true_or, iff_true]
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            simp only [Function.comp_apply, thetaCube, chainOfPerm]
            refine decide_eq_false fun hall => ?_
            have := decide_eq_true_eq.mp (hall j (le_refl j))
            simp at this
          · simp only [Finset.mem_insert, Fin.succ_ne_zero, false_or, Finset.mem_image,
              Fin.succ_inj, exists_eq_right]
            rw [Finset.mem_filter, Finset.mem_filter]
            simp only [Finset.mem_univ, true_and, Function.comp_apply, thetaCube]
            rw [decide_eq_false_iff_not, decide_eq_false_iff_not]
            simp only [chainOfPerm]
            refine not_congr ⟨fun h a ha => ?_, fun h a ha => ?_⟩
            · have ha' : a.castSucc ≤ j := by rw [Fin.le_iff_val_le_val]; simp [j'] at ha ⊢; exact ha
              have h1 := decide_eq_true_eq.mp (h a.castSucc ha')
              have hne : a.castSucc ≠ i := ne_of_lt (lt_of_le_of_lt ha' hlt)
              have hinv : (permCons i τ).symm a.castSucc = (τ.symm a).succ := by
                apply (permCons i τ).injective
                rw [Equiv.apply_symm_apply]
                symm; change i.succAbove (τ (τ.symm a)) = a.castSucc
                rw [Equiv.apply_symm_apply, Fin.succAbove_of_castSucc_lt _ _ (lt_of_le_of_lt ha' hlt)]
              rw [hinv] at h1
              exact decide_eq_true (by simp at h1 ⊢; omega)
            · have ha' : a < i := lt_of_le_of_lt ha hlt
              let a' : Fin n := ⟨a.val, by omega⟩
              have ha'' : a' ≤ j' := by rw [Fin.le_iff_val_le_val]; simp [a', j']; exact ha
              have h1 := decide_eq_true_eq.mp (h a' ha'')
              have hinv : (permCons i τ).symm a = (τ.symm a').succ := by
                apply (permCons i τ).injective
                rw [Equiv.apply_symm_apply]
                symm; change i.succAbove (τ (τ.symm a')) = a
                rw [Equiv.apply_symm_apply, Fin.succAbove_of_castSucc_lt _ _ ha']
                ext; rfl
              rw [hinv]
              exact decide_eq_true (by simp at h1 ⊢; omega)
        simp only [bucketOf, hfilt]
        rw [Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective _ (Fin.succ_injective _)]
      unfold surjSlot
      have hgt0 : ¬ bucketOf ((thetaCube (n + 1)).1 ∘ chainOfPerm (permCons i τ)) j ≤
          (0 : Fin (n + 2)).castSucc := by
        rw [not_le, Fin.lt_def]; simp [hb_eq]
      rw [dif_neg hgt0]; ext; exact Nat.sub_eq_of_eq_add hb_eq
    · -- j = i
      refine Fin.cases ?_ (fun r => ?_) j
      · have hsurj : surjSlot (0 : Fin (n + 1)).castSucc (0 : Fin (n + 1)).castSucc.succ = 0 := by
          unfold surjSlot
          rw [dif_neg (by rw [not_le, Fin.lt_def]; simp)]; ext; simp
        rw [hsurj]; simp only [extBucket, Fin.cases_zero]
        have hb_eq : (bucketOf ((thetaCube (n + 1)).1 ∘ chainOfPerm (permCons 0 τ)) 0).val = 1 := by
          have hfilt : Finset.univ.filter (fun k : Fin (n + 2) =>
              ((thetaCube (n + 1)).1 ∘ chainOfPerm (permCons 0 τ)) k 0 = false) = {0} := by
            ext k
            refine Fin.cases ?_ (fun k' => ?_) k
            · simp only [Finset.mem_singleton, iff_true]
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, ?_⟩
              simp only [Function.comp_apply, thetaCube, chainOfPerm]
              refine decide_eq_false fun hall => ?_
              have := decide_eq_true_eq.mp (hall 0 (le_refl 0))
              simp at this
            · simp only [Finset.mem_singleton, Fin.succ_ne_zero, iff_false]
              rw [Finset.mem_filter]
              simp only [Finset.mem_univ, true_and, Function.comp_apply, thetaCube]
              rw [decide_eq_false_iff_not, not_not]
              simp only [chainOfPerm]
              intro a ha
              have ha0 : a = 0 := le_antisymm ha (Fin.zero_le _)
              subst ha0
              have hinv : (permCons 0 τ).symm 0 = 0 := by
                apply (permCons 0 τ).injective; rw [Equiv.apply_symm_apply]; rfl
              rw [hinv]; exact decide_eq_true (by simp)
          simp only [bucketOf, hfilt, Finset.card_singleton]
        unfold surjSlot
        have hgt0 : ¬ bucketOf ((thetaCube (n + 1)).1 ∘ chainOfPerm (permCons 0 τ)) 0 ≤
            (0 : Fin (n + 2)).castSucc := by
          rw [not_le, Fin.lt_def]; simp [hb_eq]
        rw [dif_neg hgt0]; ext; simp [hb_eq]
      · have hsurj : surjSlot r.succ.castSucc r.succ.castSucc.succ = r.castSucc.succ := by
          unfold surjSlot
          rw [dif_neg (by rw [not_le, Fin.lt_def]; simp)]; ext; simp
        rw [hsurj]; simp only [extBucket, Fin.cases_succ, Fin.lastCases_castSucc]
        have hb_eq : (bucketOf ((thetaCube (n + 1)).1 ∘ chainOfPerm (permCons r.succ τ)) r.succ).val =
            (bucketOf ((thetaCube n).1 ∘ chainOfPerm τ) r).val + 1 := by
          have hfilt : Finset.univ.filter (fun k : Fin (n + 2) =>
              ((thetaCube (n + 1)).1 ∘ chainOfPerm (permCons r.succ τ)) k r.succ = false) =
              insert (0 : Fin (n + 2))
                ((Finset.univ.filter (fun k : Fin (n + 1) =>
                  ((thetaCube n).1 ∘ chainOfPerm τ) k r = false)).image Fin.succ) := by
            ext k
            refine Fin.cases ?_ (fun k' => ?_) k
            · simp only [Finset.mem_insert, true_or, iff_true]
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, ?_⟩
              simp only [Function.comp_apply, thetaCube, chainOfPerm]
              refine decide_eq_false fun hall => ?_
              have := decide_eq_true_eq.mp (hall r.succ (le_refl _))
              simp at this
            · simp only [Finset.mem_insert, Fin.succ_ne_zero, false_or, Finset.mem_image,
                Fin.succ_inj, exists_eq_right]
              rw [Finset.mem_filter, Finset.mem_filter]
              simp only [Finset.mem_univ, true_and, Function.comp_apply, thetaCube]
              rw [decide_eq_false_iff_not, decide_eq_false_iff_not]
              simp only [chainOfPerm]
              refine not_congr ⟨fun h a ha => ?_, fun h a ha => ?_⟩
              · have ha' : a.castSucc ≤ r.succ := le_trans (Fin.castSucc_le_castSucc_iff.mpr ha) (le_of_lt Fin.castSucc_lt_succ)
                have h1 := decide_eq_true_eq.mp (h a.castSucc ha')
                have hinv : (permCons r.succ τ).symm a.castSucc = (τ.symm a).succ := by
                  apply (permCons r.succ τ).injective
                  rw [Equiv.apply_symm_apply]
                  symm; change r.succ.succAbove (τ (τ.symm a)) = a.castSucc
                  rw [Equiv.apply_symm_apply, Fin.succAbove_of_castSucc_lt _ _
                    (lt_of_le_of_lt (Fin.castSucc_le_castSucc_iff.mpr ha) Fin.castSucc_lt_succ)]
                rw [hinv] at h1
                exact decide_eq_true (by simp at h1 ⊢; omega)
              · by_cases har : a = r.succ
                · subst har
                  have hinv : (permCons r.succ τ).symm r.succ = 0 := by
                    apply (permCons r.succ τ).injective; rw [Equiv.apply_symm_apply]; rfl
                  rw [hinv]; exact decide_eq_true (by simp)
                · have hlt : a < r.succ := lt_of_le_of_ne ha har
                  let a' : Fin n := ⟨a.val, by omega⟩
                  have ha'' : a' ≤ r := by rw [Fin.le_iff_val_le_val]; simp [a']; rw [Fin.lt_def] at hlt; simp at hlt; omega
                  have h1 := decide_eq_true_eq.mp (h a' ha'')
                  have hinv : (permCons r.succ τ).symm a = (τ.symm a').succ := by
                    apply (permCons r.succ τ).injective
                    rw [Equiv.apply_symm_apply]
                    symm; change r.succ.succAbove (τ (τ.symm a')) = a
                    rw [Equiv.apply_symm_apply, Fin.succAbove_of_castSucc_lt _ _ hlt]
                    ext; rfl
                  rw [hinv]; exact decide_eq_true (by simp at h1 ⊢; omega)
          simp only [bucketOf, hfilt]
          rw [Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective _ (Fin.succ_injective _)]
        unfold surjSlot
        have hgt0 : ¬ bucketOf ((thetaCube (n + 1)).1 ∘ chainOfPerm (permCons r.succ τ)) r.succ ≤
            (0 : Fin (n + 2)).castSucc := by
          rw [not_le, Fin.lt_def]; simp [hb_eq]
        rw [dif_neg hgt0]; ext; exact Nat.sub_eq_of_eq_add hb_eq
    · -- i < j
      let j' : Fin n := ⟨j.val - 1, by omega⟩
      have hsurj : surjSlot i.castSucc j.castSucc.succ = j'.castSucc.succ := by
        unfold surjSlot
        rw [dif_neg (by rw [not_le, Fin.lt_def]; simp; omega)]; ext; simp [j']; omega
      rw [hsurj]; simp only [extBucket, Fin.cases_succ, Fin.lastCases_castSucc]
      have hb_eq : (bucketOf ((thetaCube (n + 1)).1 ∘ chainOfPerm (permCons i τ)) j).val =
          (bucketOf ((thetaCube n).1 ∘ chainOfPerm τ) j').val + 1 := by
        have hfilt : Finset.univ.filter (fun k : Fin (n + 2) =>
            ((thetaCube (n + 1)).1 ∘ chainOfPerm (permCons i τ)) k j = false) =
            insert (0 : Fin (n + 2))
              ((Finset.univ.filter (fun k : Fin (n + 1) =>
                ((thetaCube n).1 ∘ chainOfPerm τ) k j' = false)).image Fin.succ) := by
          ext k
          refine Fin.cases ?_ (fun k' => ?_) k
          · simp only [Finset.mem_insert, true_or, iff_true]
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            simp only [Function.comp_apply, thetaCube, chainOfPerm]
            refine decide_eq_false fun hall => ?_
            have := decide_eq_true_eq.mp (hall j (le_refl j))
            simp at this
          · simp only [Finset.mem_insert, Fin.succ_ne_zero, false_or, Finset.mem_image,
              Fin.succ_inj, exists_eq_right]
            rw [Finset.mem_filter, Finset.mem_filter]
            simp only [Finset.mem_univ, true_and, Function.comp_apply, thetaCube]
            rw [decide_eq_false_iff_not, decide_eq_false_iff_not]
            simp only [chainOfPerm]
            refine not_congr ⟨fun h a ha => ?_, fun h a ha => ?_⟩
            · have ha' : i.succAbove a ≤ j := by
                by_cases hc : a.castSucc < i
                · rw [Fin.succAbove_of_castSucc_lt _ _ hc]
                  exact le_of_lt (lt_trans hc hgt)
                · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hc)]
                  rw [Fin.le_iff_val_le_val] at ha ⊢; simp [j'] at ha ⊢; omega
              have h1 := decide_eq_true_eq.mp (h (i.succAbove a) ha')
              have hinv : (permCons i τ).symm (i.succAbove a) = (τ.symm a).succ := by
                apply (permCons i τ).injective
                rw [Equiv.apply_symm_apply]
                symm; change i.succAbove (τ (τ.symm a)) = i.succAbove a
                rw [Equiv.apply_symm_apply]
              rw [hinv] at h1
              exact decide_eq_true (by simp at h1 ⊢; omega)
            · by_cases hai : a = i
              · subst a
                have hinv : (permCons i τ).symm i = 0 := by
                  apply (permCons i τ).injective; rw [Equiv.apply_symm_apply]; rfl
                rw [hinv]; exact decide_eq_true (by simp)
              · let a' := finRemove i a hai
                have ha_eq : i.succAbove a' = a := by
                  unfold a' finRemove
                  split_ifs with hlt
                  · have hc : (⟨a.val, lt_of_lt_of_le hlt (Nat.le_of_lt_succ i.isLt)⟩ : Fin n).castSucc < i := hlt
                    rw [Fin.succAbove_of_castSucc_lt _ _ hc]; ext; rfl
                  · have hgt' : i.val < a.val := lt_of_le_of_ne (not_lt.mp hlt) (fun heq => hai (Fin.ext heq.symm))
                    have hle : i ≤ (⟨a.val - 1, by omega⟩ : Fin n).castSucc := by
                      rw [Fin.le_iff_val_le_val]; simp; omega
                    rw [Fin.succAbove_of_le_castSucc _ _ hle]; ext; simp only [Fin.val_succ]; omega
                have ha'' : a' ≤ j' := by
                  unfold a' finRemove
                  split_ifs with hlt
                  · rw [Fin.le_iff_val_le_val]; simp [j']; omega
                  · rw [Fin.le_iff_val_le_val]; simp [j']; omega
                have h1 := decide_eq_true_eq.mp (h a' ha'')
                have hinv : (permCons i τ).symm a = (τ.symm a').succ := by
                  apply (permCons i τ).injective
                  rw [Equiv.apply_symm_apply]
                  symm; change i.succAbove (τ (τ.symm a')) = a
                  rw [Equiv.apply_symm_apply, ha_eq]
                rw [hinv]; exact decide_eq_true (by simp at h1 ⊢; omega)
        simp only [bucketOf, hfilt]
        rw [Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective _ (Fin.succ_injective _)]
      unfold surjSlot
      have hgt0 : ¬ bucketOf ((thetaCube (n + 1)).1 ∘ chainOfPerm (permCons i τ)) j ≤
          (0 : Fin (n + 2)).castSucc := by
        rw [not_le, Fin.lt_def]; simp [hb_eq]
      rw [dif_neg hgt0]; ext; exact Nat.sub_eq_of_eq_add hb_eq
  refine Fin.cases ?_ (fun y => ?_) u
  · simp [extBucket, surjSlot_zero]
  · refine Fin.lastCases ?_ (fun j => ?_) y
    · simp only [Function.comp_apply, extBucket, Fin.cases_succ, Fin.lastCases_last]
      unfold surjSlot
      rw [dif_neg (by rw [not_le, Fin.lt_def]; simp), dif_neg (by rw [not_le, Fin.lt_def]; simp; omega)]
      have hl : (⟨(Fin.last (n + 2)).val - 1, by simp⟩ : Fin (n + 2)) = (Fin.last (n + 1)) := by ext; simp
      change _ = extBucket _ (Fin.last (n + 1))
      rw [extBucket_last]; ext; simp
    · simp only [Function.comp_apply, extBucket, Fin.cases_succ, Fin.lastCases_castSucc]
      exact hslot j

private lemma pullback_faceInc_last_false_psiMap {R : Type*} [CommRing R] {S : Type*} [Ring S]
    [Algebra R S] {n : ℕ} (x : BarMod R S (n + 1)) :
    pullback R S (faceInc (Fin.last n) false) (psiMap R S (n + 1) x) =
      psiMap R S n (mulSlot R S (Fin.last (n + 1)) x) := by
  ext τ
  rw [pullback_faceInc_false]
  change mulSlot R S (Fin.last (n + 1))
      (collapseMap R S
        (extBucket (bucketOf ((thetaCube (n + 1)).1 ∘ chainOfPerm (permSnoc τ (Fin.last n)))))
        _ _ x) =
    collapseMap R S (extBucket (bucketOf ((thetaCube n).1 ∘ chainOfPerm τ))) _ _
      (mulSlot R S (Fin.last (n + 1)) x)
  rw [← collapseMap_surjSlot R S (Fin.last (n + 1)), ← LinearMap.comp_apply,
    ← LinearMap.comp_apply, collapseMap_comp, collapseMap_comp]
  refine LinearMap.congr_fun (collapseMap_congr R S fun u => ?_) x
  refine Fin.cases (by simp [extBucket, surjSlot_zero]) (fun y => ?_) u
  refine Fin.lastCases ?_ (fun j => ?_) y
  · simp only [Function.comp_apply, extBucket, Fin.cases_succ, Fin.lastCases_last]
    unfold surjSlot
    rw [dif_neg (by rw [not_le, Fin.lt_def]; simp), dif_neg (by rw [not_le, Fin.lt_def]; simp)]
    change _ = extBucket _ (Fin.last (n + 1))
    rw [extBucket_last]; ext; simp
  · simp only [Function.comp_apply, extBucket, Fin.cases_succ, Fin.lastCases_castSucc]
    refine Fin.lastCases ?_ (fun r => ?_) j
    · -- j = Fin.last n: last bucket is n + 1, surjSlot (last (n+1)) sends both last n.castSucc.succ and n+1 to last (n+1)
      have hsurj1 : surjSlot (Fin.last (n + 1)) (Fin.last n).castSucc.succ = Fin.last (n + 1) := by
        unfold surjSlot; rw [dif_pos (by rw [Fin.le_iff_val_le_val]; simp)]; ext; simp
      rw [hsurj1]
      change _ = extBucket (bucketOf ((thetaCube n).1 ∘ chainOfPerm τ)) (Fin.last (n + 1))
      rw [extBucket_last]
      have hfilt : Finset.univ.filter (fun k : Fin (n + 2) =>
          ((thetaCube (n + 1)).1 ∘ chainOfPerm (permSnoc τ (Fin.last n))) k (Fin.last n) = false) =
          Finset.univ.erase (Fin.last (n + 1)) := by
        ext k
        refine Fin.lastCases ?_ (fun k' => ?_) k
        · simp only [Finset.mem_erase, ne_eq, not_true_eq_false, false_and, iff_false]
          rw [Finset.mem_filter]
          simp only [Finset.mem_univ, true_and, Function.comp_apply, thetaCube]
          rw [decide_eq_false_iff_not, not_not]
          simp only [chainOfPerm]
          intro a _
          exact decide_eq_true ((permSnoc τ (Fin.last n)).symm a).isLt
        · simp only [Finset.mem_erase, ne_eq, (Fin.castSucc_lt_last k').ne, not_false_eq_true,
            and_true, Finset.mem_univ, iff_true]
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          simp only [Function.comp_apply, thetaCube]
          rw [decide_eq_false_iff_not]
          simp only [chainOfPerm]
          intro hall
          have h1 := decide_eq_true_eq.mp (hall (Fin.last n) (le_refl _))
          have hinv : (permSnoc τ (Fin.last n)).symm (Fin.last n) = Fin.last n := by
            apply (permSnoc τ (Fin.last n)).injective; rw [Equiv.apply_symm_apply]; simp [permSnoc]
          rw [hinv] at h1
          have := k'.isLt; simp at h1; omega
      have hcard : (bucketOf ((thetaCube (n + 1)).1 ∘ chainOfPerm (permSnoc τ (Fin.last n)))
          (Fin.last n)).val = n + 1 := by
        simp only [bucketOf, hfilt]
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        simp
      unfold surjSlot
      rw [dif_pos (by rw [Fin.le_iff_val_le_val]; simp; omega)]
      ext; simp [hcard]
    · -- j = r.castSucc
      have hsurj1 : surjSlot (Fin.last (n + 1)) r.castSucc.castSucc.succ = r.castSucc.succ := by
        unfold surjSlot; rw [dif_pos (by rw [Fin.le_iff_val_le_val]; simp)]; ext; simp
      rw [hsurj1]; simp only [Fin.cases_succ, Fin.lastCases_castSucc]
      have hfilt : Finset.univ.filter (fun k : Fin (n + 2) =>
          ((thetaCube (n + 1)).1 ∘ chainOfPerm (permSnoc τ (Fin.last n))) k r.castSucc = false) =
          (Finset.univ.filter (fun k : Fin (n + 1) =>
            ((thetaCube n).1 ∘ chainOfPerm τ) k r = false)).image Fin.castSucc := by
        ext k
        refine Fin.lastCases ?_ (fun k' => ?_) k
        · simp only [Finset.mem_image, (Fin.castSucc_lt_last _).ne, and_false, exists_false,
            iff_false]
          rw [Finset.mem_filter]
          simp only [Finset.mem_univ, true_and, Function.comp_apply, thetaCube]
          rw [decide_eq_false_iff_not, not_not]
          simp only [chainOfPerm]
          intro a _
          exact decide_eq_true ((permSnoc τ (Fin.last n)).symm a).isLt
        · simp only [Finset.mem_image, Fin.castSucc_inj, exists_eq_right]
          rw [Finset.mem_filter, Finset.mem_filter]
          simp only [Finset.mem_univ, true_and, Function.comp_apply, thetaCube]
          rw [decide_eq_false_iff_not, decide_eq_false_iff_not]
          simp only [chainOfPerm]
          refine not_congr ⟨fun h a ha => ?_, fun h a ha => ?_⟩
          · have h1 := decide_eq_true_eq.mp (h a.castSucc (Fin.castSucc_le_castSucc_iff.mpr ha))
            have hinv : (permSnoc τ (Fin.last n)).symm a.castSucc = (τ.symm a).castSucc := by
              apply (permSnoc τ (Fin.last n)).injective
              rw [Equiv.apply_symm_apply]; simp [permSnoc]
            rw [hinv] at h1; exact decide_eq_true (by simp at h1 ⊢; exact h1)
          · let a' : Fin n := ⟨a.val, by have := r.isLt; have : a.val ≤ r.val := ha; omega⟩
            have ha_eq : a'.castSucc = a := by ext; rfl
            have h1 := decide_eq_true_eq.mp (h a' (by rw [Fin.le_iff_val_le_val]; exact ha))
            have hinv : (permSnoc τ (Fin.last n)).symm a = (τ.symm a').castSucc := by
              apply (permSnoc τ (Fin.last n)).injective
              rw [Equiv.apply_symm_apply, ← ha_eq]; simp [permSnoc]
            rw [hinv]; exact decide_eq_true (by simp at h1 ⊢; exact h1)
      have hcard : (bucketOf ((thetaCube (n + 1)).1 ∘ chainOfPerm (permSnoc τ (Fin.last n)))
          r.castSucc).val = (bucketOf ((thetaCube n).1 ∘ chainOfPerm τ) r).val := by
        simp only [bucketOf, hfilt, Finset.card_image_of_injective _ (Fin.castSucc_injective _)]
      unfold surjSlot
      have hle : bucketOf ((thetaCube (n + 1)).1 ∘ chainOfPerm (permSnoc τ (Fin.last n))) r.castSucc ≤
          (Fin.last (n + 1)).castSucc := by
        rw [Fin.le_iff_val_le_val]; simp [hcard]
        exact Nat.le_of_lt_succ (bucketOf ((thetaCube n).1 ∘ chainOfPerm τ) r).isLt
      rw [dif_pos hle]; ext; simp [hcard]

private lemma pullback_faceInc_castSucc_false_psiMap_degen {R : Type*} [CommRing R]
    {S : Type*} [Ring S] [Algebra R S] {k : ℕ} (r : Fin (k + 1)) (x : BarMod R S (k + 2)) :
    ∃ u : CubicalBar R S k,
      pullback R S (faceInc r.castSucc false) (psiMap R S (k + 2) x) =
        pullback R S (projMap r) u := by
  let u := pullback R S (faceInc r false)
    (pullback R S (faceInc r.castSucc false) (psiMap R S (k + 2) x))
  refine ⟨u, ?_⟩
  rw [← pullback_comp, ← pullback_comp]
  let f₁ : CubeMap (k + 1) (k + 2) := faceInc r.castSucc false
  let f₂ : CubeMap (k + 1) (k + 2) := (faceInc r.castSucc false).comp ((faceInc r false).comp (projMap r))
  have hθ : (thetaCube (k + 2)).comp f₁ = (thetaCube (k + 2)).comp f₂ := by
    apply Subtype.ext; funext v j
    simp only [CubeMap.comp, thetaCube, f₁, f₂, faceInc, projMap, Function.comp_apply]
    by_cases hj : r.castSucc ≤ j
    · have hfalse1 : ¬ ∀ a : Fin (k + 2), a ≤ j →
          (if h : a = r.castSucc then false else v (finRemove r.castSucc a h)) = true := by
        intro hall; have := hall r.castSucc hj; simp at this
      have hfalse2 : ¬ ∀ a : Fin (k + 2), a ≤ j →
          (if h : a = r.castSucc then false else
            if h' : finRemove r.castSucc a h = r then false
            else v (r.succAbove (finRemove r (finRemove r.castSucc a h) h'))) = true := by
        intro hall; have := hall r.castSucc hj; simp at this
      rw [decide_eq_false hfalse1, decide_eq_false hfalse2]
    · congr 1; apply propext
      refine forall_congr' fun a => imp_congr_right fun haj => ?_
      have ha_lt : a < r.castSucc := lt_of_le_of_lt haj (not_le.mp hj)
      have hne : a ≠ r.castSucc := ne_of_lt ha_lt
      rw [dif_neg hne, dif_neg hne]
      have hrem : finRemove r.castSucc a hne = ⟨a.val, by rw [Fin.lt_def] at ha_lt; simp at ha_lt; omega⟩ := by
        unfold finRemove; rw [dif_pos ha_lt]
      have hrem_lt : finRemove r.castSucc a hne < r := by
        rw [hrem, Fin.lt_def]; simp; rw [Fin.lt_def] at ha_lt; simp at ha_lt; exact ha_lt
      rw [dif_neg (ne_of_lt hrem_lt)]
      have hrem2 : r.succAbove (finRemove r (finRemove r.castSucc a hne) (ne_of_lt hrem_lt)) =
          finRemove r.castSucc a hne := by
        let y := finRemove r.castSucc a hne
        change r.succAbove (finRemove r y (ne_of_lt hrem_lt)) = y
        unfold finRemove; rw [dif_pos hrem_lt]
        have hc : (⟨y.val, lt_of_lt_of_le hrem_lt (Nat.le_of_lt_succ r.isLt)⟩ : Fin k).castSucc < r := hrem_lt
        rw [Fin.succAbove_of_castSucc_lt _ _ hc]; ext; rfl
      rw [hrem2]
  ext τ
  change pullbackRaw f₁ (psiMap R S (k + 2) x) τ = pullbackRaw f₂ (psiMap R S (k + 2) x) τ
  have hraw : ∀ (f : CubeMap (k + 1) (k + 2)),
      pullbackRaw f (psiMap R S (k + 2) x) τ =
        collapseMap R S (extBucket (bucketOf (((thetaCube (k + 2)).comp f).1 ∘ chainOfPerm τ)))
          (extBucket_mono _ (by
            intro j₁ j₂ hle
            simp only [bucketOf, Fin.le_iff_val_le_val]
            exact Finset.card_le_card fun t ht => by
              rw [Finset.mem_filter] at ht ⊢
              refine ⟨Finset.mem_univ _, ?_⟩
              simp only [CubeMap.comp, Function.comp_apply, thetaCube, decide_eq_false_iff_not] at ht ⊢
              exact fun hall => ht.2 fun a ha => hall a (le_trans ha hle)))
          (extBucket_zero _) x := by
    intro f
    unfold pullbackRaw
    let bf := bucketOf (f.1 ∘ chainOfPerm τ)
    let σ := sortPerm bf
    let bg := bucketOf ((thetaCube (k + 2)).1 ∘ chainOfPerm σ)
    have hcomp := LinearMap.congr_fun
      (collapseMap_comp R S (extBucket bg) (extBucket_mono _ (bucketOf_thetaCube_mono σ))
        (extBucket_zero _) (extBucket (bf ∘ σ)) (extBucket_mono _ (sortPerm_mono bf))
        (extBucket_zero _)) x
    simp only [LinearMap.comp_apply] at hcomp
    change collapseMap R S (extBucket (bf ∘ σ)) _ _
      (collapseMap R S (extBucket bg) _ _ x) = _
    rw [hcomp]
    have hchain : ∀ t : Fin (k + 2),
        let rt : Fin (k + 3) := ⟨(Finset.univ.filter (fun p : Fin (k + 2) => bf (σ p) ≤ t.castSucc)).card,
          Nat.lt_succ_of_le (le_trans (Finset.card_filter_le _ _) (by simp))⟩
        f.1 (chainOfPerm τ t) = chainOfPerm σ rt := by
      intro t; dsimp only; funext q
      let rt : Fin (k + 3) := ⟨(Finset.univ.filter (fun p : Fin (k + 2) => bf (σ p) ≤ t.castSucc)).card,
        Nat.lt_succ_of_le (le_trans (Finset.card_filter_le _ _) (by simp))⟩
      have hcard_lt : (σ.symm q).val < rt.val ↔ bf q ≤ t.castSucc := by
        have hlt_iff : ∀ r : Fin (k + 2), r.val < rt.val ↔ bf (σ r) ≤ t.castSucc := by
          intro r
          have hset : Finset.univ.filter (fun p : Fin (k + 2) => bf (σ p) ≤ t.castSucc) =
              Finset.univ.filter (fun p : Fin (k + 2) => p.val < rt.val) := by
            refine Finset.eq_of_subset_of_card_le ?_ ?_
            · intro p hp
              rw [Finset.mem_filter] at hp ⊢
              refine ⟨Finset.mem_univ _, ?_⟩
              have hsub : Finset.univ.filter (fun a : Fin (k + 2) => a.val < p.val + 1) ⊆
                  Finset.univ.filter (fun a : Fin (k + 2) => bf (σ a) ≤ t.castSucc) := by
                intro a ha
                rw [Finset.mem_filter] at ha ⊢
                exact ⟨Finset.mem_univ _, le_trans (sortPerm_mono bf (by rw [Fin.le_iff_val_le_val]; omega)) hp.2⟩
              have hle := Finset.card_le_card hsub
              rw [card_filter_val_lt (p.val + 1) (by omega)] at hle
              exact hle
            · rw [card_filter_val_lt rt.val (by omega)]
          have := Finset.ext_iff.mp hset r
          simpa [Finset.mem_filter] using this.symm
        simpa using hlt_iff (σ.symm q)
      have hbf_spec := bucketOf_spec (f.1 ∘ chainOfPerm τ) (f.2.comp (chainOfPerm_mono τ)) q t
      cases hfv : f.1 (chainOfPerm τ t) q
      · symm; simp only [chainOfPerm, decide_eq_false_iff_not, not_lt]
        have hlt : t.castSucc < bf q := hbf_spec.mp hfv
        exact not_lt.mp (fun h => not_le.mpr hlt (hcard_lt.mp h))
      · symm; simp only [chainOfPerm, decide_eq_true_eq]
        have hle : bf q ≤ t.castSucc := not_lt.mp (fun h => by
          have h' : (f.1 ∘ chainOfPerm τ) t q = false := hbf_spec.mpr h
          change f.1 (chainOfPerm τ t) q = false at h'
          rw [hfv] at h'; exact Bool.noConfusion h')
        exact hcard_lt.mpr hle
    have hbucket : ∀ j : Fin (k + 2),
        bucketOf (((thetaCube (k + 2)).comp f).1 ∘ chainOfPerm τ) j = extBucket (bf ∘ σ) (bg j) := by
      intro j
      have hbg_spec := bucketOf_spec ((thetaCube (k + 2)).1 ∘ chainOfPerm σ)
        ((thetaCube (k + 2)).2.comp (chainOfPerm_mono σ)) j
      cases hv : bg j using Fin.cases with
      | zero =>
        ext; simp only [extBucket, Fin.cases_zero, Fin.val_zero, bucketOf]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro t _
        simp only [CubeMap.comp, Function.comp_apply, hchain t]
        intro hf
        have hlt := (hbg_spec _).mp hf
        change _ < (bg j).val at hlt
        rw [hv] at hlt
        exact Nat.not_lt_zero _ hlt
      | succ y =>
        cases hy : y using Fin.lastCases with
        | last =>
          ext; simp only [extBucket, Fin.cases_succ, Fin.lastCases_last, Fin.val_last, bucketOf]
          have hall : Finset.univ.filter (fun t : Fin (k + 2) =>
              (((thetaCube (k + 2)).comp f).1 ∘ chainOfPerm τ) t j = false) = Finset.univ := by
            ext t
            simp only [Finset.mem_univ, iff_true]
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            simp only [CubeMap.comp, Function.comp_apply, hchain t]
            refine (hbg_spec _).mpr ?_
            change _ < (bg j).val
            rw [hv, hy]; simp
            exact Nat.lt_succ_of_le (le_trans (Finset.card_filter_le _ _) (by simp))
          rw [hall, Finset.card_univ, Fintype.card_fin]
        | cast r =>
          ext; simp only [extBucket, Fin.cases_succ, Fin.lastCases_castSucc, Function.comp_apply, bucketOf]
          have hfilt : Finset.univ.filter (fun t : Fin (k + 2) =>
              (((thetaCube (k + 2)).comp f).1 ∘ chainOfPerm τ) t j = false) =
              Finset.univ.filter (fun t : Fin (k + 2) => t.val < (bf (σ r)).val) := by
            ext t
            rw [Finset.mem_filter, Finset.mem_filter]
            simp only [Finset.mem_univ, true_and, CubeMap.comp, Function.comp_apply, hchain t]
            change ((thetaCube (k + 2)).1 ∘ chainOfPerm σ) _ j = false ↔ _
            rw [hbg_spec]
            change _ < (bg j).val ↔ _
            rw [hv, hy]; simp only [Fin.val_succ, Fin.val_castSucc]
            have hlt_iff : (Finset.univ.filter (fun p : Fin (k + 2) => bf (σ p) ≤ t.castSucc)).card < r.val + 1 ↔
                t.val < (bf (σ r)).val := by
              constructor
              · intro hcard
                by_contra hge
                have hle : bf (σ r) ≤ t.castSucc := by rw [Fin.le_iff_val_le_val]; simp; omega
                have hsub : Finset.univ.filter (fun p : Fin (k + 2) => p.val < r.val + 1) ⊆
                    Finset.univ.filter (fun p : Fin (k + 2) => bf (σ p) ≤ t.castSucc) := by
                  intro p hp
                  rw [Finset.mem_filter] at hp ⊢
                  exact ⟨Finset.mem_univ _, le_trans (sortPerm_mono bf (by rw [Fin.le_iff_val_le_val]; omega)) hle⟩
                have := Finset.card_le_card hsub
                rw [card_filter_val_lt (r.val + 1) (by omega)] at this
                omega
              · intro hlt
                have hsub : Finset.univ.filter (fun p : Fin (k + 2) => bf (σ p) ≤ t.castSucc) ⊆
                    Finset.univ.filter (fun p : Fin (k + 2) => p.val < r.val) := by
                  intro p hp
                  rw [Finset.mem_filter] at hp ⊢
                  refine ⟨Finset.mem_univ _, ?_⟩
                  by_contra hge
                  have hle : bf (σ r) ≤ bf (σ p) := sortPerm_mono bf (by rw [Fin.le_iff_val_le_val]; omega)
                  have : (bf (σ r)).val ≤ t.val := le_trans hle hp.2
                  omega
                have := Finset.card_le_card hsub
                rw [card_filter_val_lt r.val (by omega)] at this
                omega
            exact hlt_iff
          change (Finset.univ.filter (fun t : Fin (k + 2) =>
              (((thetaCube (k + 2)).comp f).1 ∘ chainOfPerm τ) t j = false)).card = (bf (σ r)).val
          rw [hfilt]
          exact card_filter_val_lt (bf (σ r)).val (Nat.le_of_lt_succ (bf (σ r)).isLt)
    refine LinearMap.congr_fun (collapseMap_congr R S fun i => ?_) x
    refine Fin.cases rfl (fun y => ?_) i
    refine Fin.lastCases (by simp only [Function.comp_apply, Fin.succ_last, extBucket_last]) (fun j => ?_) y
    simp only [Function.comp_apply, extBucket, Fin.cases_succ, Fin.lastCases_castSucc]
    exact (hbucket j).symm
  rw [hraw f₁, hraw f₂]
  refine LinearMap.congr_fun (collapseMap_congr R S fun i => ?_) x
  rw [hθ]

private lemma psiMap_bdyTri {R : Type*} [CommRing R] {S : Type*} [Ring S] [Algebra R S]
    {M : Type*} [AddCommGroup M] [Module R M]
    {n : ℕ} (g : CubicalBar R S n →ₗ[R] M)
    (hg : ∀ (k : ℕ) (hk : n = k + 1) (i : Fin (k + 1)) (u : CubicalBar R S k),
      g (hk ▸ pullback R S (projMap i) u) = 0)
    (x : BarMod R S (n + 1)) :
    g (bdySq R S n (psiMap R S (n + 1) x)) = g (psiMap R S n (bdyTri R S n x)) := by
  rw [bdySq_eq_sum_pullback, map_sum]
  simp only [map_zsmul, map_sub, pullback_faceInc_true_psiMap]
  rw [fin_sum_univ_castSucc]
  have hcast : ∑ r : Fin n, ((-1 : ℤ) ^ r.castSucc.val) •
      (g (psiMap R S n (mulSlot R S r.castSucc.castSucc x)) -
        g (pullback R S (faceInc r.castSucc false) (psiMap R S (n + 1) x))) =
      ∑ r : Fin n, ((-1 : ℤ) ^ r.castSucc.val) •
        g (psiMap R S n (mulSlot R S r.castSucc.castSucc x)) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    cases n with
    | zero => exact Fin.elim0 r
    | succ k =>
        obtain ⟨u, hu⟩ := pullback_faceInc_castSucc_false_psiMap_degen r x
        rw [hu, hg k rfl r u, sub_zero]
  rw [hcast, pullback_faceInc_last_false_psiMap]
  simp only [bdyTri, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul]
  conv_rhs => rw [fin_sum_univ_castSucc, fin_sum_univ_castSucc]
  rw [smul_sub, sub_eq_add_neg, ← neg_smul, ← add_assoc]
  congr 1
  simp [pow_succ]

/-- Simplicial degeneracy-killing homotopy `h_k : BarMod R S m →ₗ[R] BarMod R S (m + 1)`. -/
private noncomputable def hSimp (R : Type*) [CommRing R] (S : Type*) [Ring S] [Algebra R S]
    (k m : ℕ) : BarMod R S m →ₗ[R] BarMod R S (m + 1) :=
  if h : k ≤ m then ((-1 : ℤ) ^ k) • insOne R S ⟨k, Nat.lt_succ_of_le h⟩ else 0

private lemma hSimp_smulLeft {R : Type*} [CommRing R] {S : Type*} [Ring S] [Algebra R S]
    (k m : ℕ) (a : S) (x : BarMod R S m) :
    hSimp R S k m (smulLeft R S a x) = smulLeft R S a (hSimp R S k m x) := by
  unfold hSimp; split_ifs with h
  · simp only [LinearMap.smul_apply, insOne, map_zsmul]; congr 1; exact (LinearMap.congr_fun (smulLeft_comp_insOneAfter a _) x).symm
  · simp

private lemma hSimp_smulRight {R : Type*} [CommRing R] {S : Type*} [Ring S] [Algebra R S]
    (k m : ℕ) (b : S) (x : BarMod R S m) :
    hSimp R S k m (smulRight R S b x) = smulRight R S b (hSimp R S k m x) := by
  unfold hSimp; split_ifs with h
  · simp only [LinearMap.smul_apply, insOne, map_zsmul]; congr 1; exact (LinearMap.congr_fun (smulRight_comp_insOneAfter_castSucc b _) x).symm
  · simp

/-- Simplicial normalization step `p_k = id - (d h_k + h_k d)`. -/
private noncomputable def pSimp (R : Type*) [CommRing R] (S : Type*) [Ring S] [Algebra R S]
    (k : ℕ) : (m : ℕ) → BarMod R S m →ₗ[R] BarMod R S m
  | 0 => LinearMap.id - (bdyTri R S 0).comp (hSimp R S k 0)
  | m + 1 => LinearMap.id - (bdyTri R S (m + 1)).comp (hSimp R S k (m + 1)) -
      (hSimp R S k m).comp (bdyTri R S m)

private lemma bdyTri_smulLeft {R : Type*} [CommRing R] {S : Type*} [Ring S] [Algebra R S]
    (m : ℕ) (a : S) (x : BarMod R S (m + 1)) :
    bdyTri R S m (smulLeft R S a x) = smulLeft R S a (bdyTri R S m x) := by
  simp only [bdyTri, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1; exact (LinearMap.congr_fun (smulLeft_comp_mulSlot a j) x).symm

private lemma bdyTri_smulRight {R : Type*} [CommRing R] {S : Type*} [Ring S] [Algebra R S]
    (m : ℕ) (b : S) (x : BarMod R S (m + 1)) :
    bdyTri R S m (smulRight R S b x) = smulRight R S b (bdyTri R S m x) := by
  simp only [bdyTri, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1; exact (LinearMap.congr_fun (smulRight_comp_mulSlot b j) x).symm

private lemma pSimp_smulLeft {R : Type*} [CommRing R] {S : Type*} [Ring S] [Algebra R S]
    (k m : ℕ) (a : S) (x : BarMod R S m) :
    pSimp R S k m (smulLeft R S a x) = smulLeft R S a (pSimp R S k m x) := by
  cases m with
  | zero => simp [pSimp, hSimp_smulLeft, bdyTri_smulLeft]
  | succ m => simp [pSimp, hSimp_smulLeft, bdyTri_smulLeft]

private lemma pSimp_smulRight {R : Type*} [CommRing R] {S : Type*} [Ring S] [Algebra R S]
    (k m : ℕ) (b : S) (x : BarMod R S m) :
    pSimp R S k m (smulRight R S b x) = smulRight R S b (pSimp R S k m x) := by
  cases m with
  | zero => simp [pSimp, hSimp_smulRight, bdyTri_smulRight]
  | succ m => simp [pSimp, hSimp_smulRight, bdyTri_smulRight]

private lemma pSimp_bdyTri {R : Type*} [CommRing R] {S : Type*} [Ring S] [Algebra R S]
    (k m : ℕ) (x : BarMod R S (m + 1)) :
    bdyTri R S m (pSimp R S k (m + 1) x) = pSimp R S k m (bdyTri R S m x) := by
  cases m with
  | zero =>
      simp only [pSimp, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, map_sub]
      have h0 : bdyTri R S 0 (bdyTri R S 1 (hSimp R S k 1 x)) = 0 :=
        LinearMap.congr_fun (bdyTri_comp_bdyTri (R := R) (S := S) 0) (hSimp R S k 1 x)
      rw [h0, sub_zero]
  | succ m =>
      simp only [pSimp, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, map_sub]
      have h1 : bdyTri R S (m + 1) (bdyTri R S (m + 2) (hSimp R S k (m + 2) x)) = 0 :=
        LinearMap.congr_fun (bdyTri_comp_bdyTri (R := R) (S := S) (m + 1)) (hSimp R S k (m + 2) x)
      have h2 : bdyTri R S m (bdyTri R S (m + 1) x) = 0 :=
        LinearMap.congr_fun (bdyTri_comp_bdyTri (R := R) (S := S) m) x
      rw [h1, h2, map_zero, sub_zero, sub_zero]

/-- Submodule `F_k` of `BarMod R S m` spanned by `insOne p` for `p.val < k`. -/
private noncomputable def simpDegenFilt (R : Type*) [CommRing R] (S : Type*) [Ring S] [Algebra R S]
    (k : ℕ) : (m : ℕ) → Submodule R (BarMod R S m)
  | 0 => ⊥
  | m + 1 => ⨆ (p : Fin (m + 1)) (_ : p.val < k), LinearMap.range (insOne R S p)

private lemma insOne_mem_simpDegenFilt {R : Type*} [CommRing R] {S : Type*} [Ring S] [Algebra R S]
    {k m : ℕ} (p : Fin (m + 1)) (hp : p.val < k) (u : BarMod R S m) :
    insOne R S p u ∈ simpDegenFilt R S k (m + 1) := by
  exact Submodule.mem_iSup_of_mem p (Submodule.mem_iSup_of_mem hp ⟨u, rfl⟩)

private lemma insOne_comp_insOne {R : Type*} [CommRing R] {S : Type*} [Ring S] [Algebra R S]
    {m : ℕ} (p : Fin (m + 1)) (q : Fin (m + 2)) (hpq : p.val < q.val) (u : BarMod R S m) :
    insOne R S q (insOne R S p u) = insOne R S p.castSucc (insOne R S ⟨q.val - 1, by omega⟩ u) := by
  change insOneAfter R S q.castSucc (insOneAfter R S p.castSucc u) =
    insOneAfter R S p.castSucc.castSucc (insOneAfter R S (⟨q.val - 1, by omega⟩ : Fin (m + 1)).castSucc u)
  rw [← collapseMap_injAfter, ← collapseMap_injAfter, ← collapseMap_injAfter, ← collapseMap_injAfter,
    ← LinearMap.comp_apply, ← LinearMap.comp_apply, collapseMap_comp, collapseMap_comp]
  refine LinearMap.congr_fun (collapseMap_congr R S fun x => ?_) u
  simp only [Function.comp_apply, injAfter]
  by_cases h1 : x.castSucc < p.castSucc.succ
  · have h2 : x.castSucc.castSucc < q.castSucc.succ := by rw [Fin.lt_def] at h1 ⊢; simp at h1 ⊢; omega
    have h3 : x.castSucc < (⟨q.val - 1, by omega⟩ : Fin (m + 1)).castSucc.succ := by
      rw [Fin.lt_def] at h1 ⊢; simp at h1 ⊢; omega
    have h4 : x.castSucc.castSucc < p.castSucc.castSucc.succ := by
      rw [Fin.lt_def] at h1 ⊢; simp at h1 ⊢; exact h1
    rw [Fin.succAbove_of_castSucc_lt _ _ h1, Fin.succAbove_of_castSucc_lt _ _ h2,
      Fin.succAbove_of_castSucc_lt _ _ h3, Fin.succAbove_of_castSucc_lt _ _ h4]
  · by_cases h2 : x.castSucc < (⟨q.val - 1, by omega⟩ : Fin (m + 1)).castSucc.succ
    · have h1' : p.castSucc.succ ≤ x.castSucc := not_lt.mp h1
      have h3 : x.succ.castSucc < q.castSucc.succ := by rw [Fin.lt_def] at h2 ⊢; simp at h2 ⊢; omega
      have h4 : p.castSucc.castSucc.succ ≤ x.castSucc.castSucc := by
        rw [Fin.le_iff_val_le_val] at h1' ⊢; simp at h1' ⊢; exact h1'
      rw [Fin.succAbove_of_le_castSucc _ _ h1', Fin.succAbove_of_castSucc_lt _ _ h3,
        Fin.succAbove_of_castSucc_lt _ _ h2, Fin.succAbove_of_le_castSucc _ _ h4]
      ext; simp
    · have h1' : p.castSucc.succ ≤ x.castSucc := not_lt.mp h1
      have h2' : (⟨q.val - 1, by omega⟩ : Fin (m + 1)).castSucc.succ ≤ x.castSucc := not_lt.mp h2
      have h3 : q.castSucc.succ ≤ x.succ.castSucc := by
        rw [Fin.le_iff_val_le_val] at h2' ⊢; simp at h2' ⊢; omega
      have h4 : p.castSucc.castSucc.succ ≤ x.succ.castSucc := by
        rw [Fin.le_iff_val_le_val] at h1' ⊢; simp at h1' ⊢; omega
      rw [Fin.succAbove_of_le_castSucc _ _ h1', Fin.succAbove_of_le_castSucc _ _ h3,
        Fin.succAbove_of_le_castSucc _ _ h2', Fin.succAbove_of_le_castSucc _ _ h4]

private lemma pSimp_insOne_lt_mem {R : Type*} [CommRing R] {S : Type*} [Ring S] [Algebra R S]
    (k m : ℕ) (p : Fin (m + 1)) (hlt : p.val < k) (u : BarMod R S m) :
    pSimp R S k (m + 1) (insOne R S p u) ∈ simpDegenFilt R S k (m + 1) := by
  -- p.val < k: each of the three pieces lies in F_k
  simp only [pSimp, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply]
  refine Submodule.sub_mem _ (Submodule.sub_mem _ (insOne_mem_simpDegenFilt p hlt u) ?_) ?_
  · -- bdyTri (hSimp k (m+1) (insOne p u)) ∈ F_k
    unfold hSimp; split_ifs with hkm
    · simp only [LinearMap.smul_apply, map_zsmul]
      refine Submodule.smul_of_tower_mem _ _ ?_
      rw [insOne_comp_insOne p ⟨k, Nat.lt_succ_of_le hkm⟩ hlt u]
      simp only [bdyTri, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply]
      refine Submodule.sum_mem _ fun j _ => Submodule.smul_of_tower_mem _ _ ?_
      by_cases hj1 : j.val < p.val
      · let j' : Fin (m + 2) := ⟨j.val, by have := p.isLt; omega⟩
        have hj_eq : j = j'.castSucc := by ext; rfl
        rw [hj_eq]
        have h1 := LinearMap.congr_fun
          (mulSlot_comp_insOneAfter_lt (R := R) (S := S) j' p.castSucc.castSucc (by rw [Fin.lt_def]; simp [j']; exact hj1))
          (insOne R S ⟨k - 1, by omega⟩ u)
        simp only [LinearMap.comp_apply] at h1; change (mulSlot R S j'.castSucc) (insOneAfter R S p.castSucc.castSucc _) ∈ _; rw [h1]
        have hpred : (p.castSucc.castSucc.pred (ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) (by rw [Fin.lt_def]; simp [j']; exact hj1 : j'.castSucc < p.castSucc.castSucc)))) =
            (⟨p.val - 1, by omega⟩ : Fin (m + 1)).castSucc := by ext; simp
        rw [hpred]
        exact insOne_mem_simpDegenFilt ⟨p.val - 1, by omega⟩ (by simp; omega) _
      · by_cases hj2 : j.val ≤ p.val + 1
        · have hy : mulSlot R S j (insOne R S p.castSucc (insOne R S ⟨k - 1, by omega⟩ u)) =
              insOne R S ⟨k - 1, by omega⟩ u := by
            by_cases hje : j.val = p.val
            · have : j = p.castSucc.castSucc := by ext; exact hje
              rw [this]; exact LinearMap.congr_fun (mulSlot_comp_insOneAfter_eq (R := R) (S := S) _) _
            · have : j = p.castSucc.succ := by ext; simp; omega
              rw [this]; exact LinearMap.congr_fun (mulSlot_comp_insOneAfter_pred (R := R) (S := S) p.castSucc) _
          rw [hy]
          exact insOne_mem_simpDegenFilt ⟨k - 1, by omega⟩ (by simp; omega) u
        · let j' : Fin (m + 2) := ⟨j.val - 1, by have := j.isLt; omega⟩
          have hj_eq : j = j'.succ := by ext; simp [j']; omega
          rw [hj_eq]
          have h1 := LinearMap.congr_fun
            (mulSlot_comp_insOneAfter_gt (R := R) (S := S) p.castSucc j' (by rw [Fin.lt_def]; simp [j']; omega))
            (insOne R S ⟨k - 1, by omega⟩ u)
          simp only [LinearMap.comp_apply] at h1; change (mulSlot R S j'.succ) (insOneAfter R S p.castSucc.castSucc _) ∈ _; rw [h1]
          exact insOne_mem_simpDegenFilt p hlt _
    · simp
  · -- hSimp k m (bdyTri m (insOne p u)) ∈ F_k
    unfold hSimp; split_ifs with hkm
    · simp only [LinearMap.smul_apply, bdyTri]
      -- cancel j = p and j = p + 1 in bdyTri m (insOne p u) first!
      have hbdy : ∑ j : Fin (m + 2), ((-1 : ℤ) ^ j.val) • mulSlot R S j (insOne R S p u) ∈
          simpDegenFilt R S k m := by
        have hpair : ∑ j : Fin (m + 2), ((-1 : ℤ) ^ j.val) • mulSlot R S j (insOne R S p u) =
            ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 2) => j ≠ p.castSucc ∧ j ≠ p.succ),
              ((-1 : ℤ) ^ j.val) • mulSlot R S j (insOne R S p u) := by
          have hdisj : p.castSucc ≠ p.succ := ne_of_lt Fin.castSucc_lt_succ
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun j : Fin (m + 2) => j ≠ p.castSucc ∧ j ≠ p.succ)]
          have hrest : Finset.univ.filter (fun j : Fin (m + 2) => ¬(j ≠ p.castSucc ∧ j ≠ p.succ)) =
              {p.castSucc, p.succ} := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or,
              not_not, Finset.mem_insert, Finset.mem_singleton]
          rw [hrest, Finset.sum_pair hdisj]
          have he1 : mulSlot R S p.castSucc (insOne R S p u) = u :=
            LinearMap.congr_fun (mulSlot_comp_insOneAfter_eq (R := R) (S := S) p.castSucc) u
          have he2 : mulSlot R S p.succ (insOne R S p u) = u :=
            LinearMap.congr_fun (mulSlot_comp_insOneAfter_pred (R := R) (S := S) p) u
          rw [he1, he2, Fin.val_castSucc, Fin.val_succ, pow_succ, mul_neg_one, neg_smul,
            add_neg_cancel, add_zero]
        rw [hpair]
        refine Submodule.sum_mem _ fun j hj => Submodule.smul_of_tower_mem _ _ ?_
        have ⟨hnp1, hnp2⟩ := (Finset.mem_filter.mp hj).2
        cases m with
        | zero =>
            have hp0 : p = 0 := Fin.eq_zero p
            subst hp0
            fin_cases j
            · exact False.elim (hnp1 rfl)
            · exact False.elim (hnp2 rfl)
        | succ m' =>
            by_cases hjlt : j.val < p.val
            · let j' : Fin (m' + 2) := ⟨j.val, by have := p.isLt; omega⟩
              have hj_eq : j = j'.castSucc := by ext; rfl
              rw [hj_eq]
              have h1 := LinearMap.congr_fun
                (mulSlot_comp_insOneAfter_lt (R := R) (S := S) j' p.castSucc (by rw [Fin.lt_def]; simp [j']; exact hjlt)) u
              simp only [LinearMap.comp_apply] at h1; change (mulSlot R S j'.castSucc) (insOneAfter R S p.castSucc u) ∈ _; rw [h1]
              have hpred : (p.castSucc.pred (ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) (by rw [Fin.lt_def]; simp [j']; exact hjlt : j'.castSucc < p.castSucc)))) =
                  (⟨p.val - 1, by omega⟩ : Fin (m' + 1)).castSucc := by ext; simp
              rw [hpred]
              exact insOne_mem_simpDegenFilt ⟨p.val - 1, by omega⟩ (by simp; omega) _
            · have hjgt : p.val + 1 < j.val := by
                have h1 : j.val ≠ p.val := fun h => hnp1 (Fin.ext h)
                have h2 : j.val ≠ p.val + 1 := fun h => hnp2 (Fin.ext h)
                omega
              let j' : Fin (m' + 2) := ⟨j.val - 1, by have := j.isLt; omega⟩
              have hj_eq : j = j'.succ := by ext; simp [j']; omega
              rw [hj_eq]
              have h1 := LinearMap.congr_fun
                (mulSlot_comp_insOneAfter_gt (R := R) (S := S) p j' (by rw [Fin.lt_def]; simp [j']; omega)) u
              simp only [LinearMap.comp_apply] at h1; change (mulSlot R S j'.succ) (insOneAfter R S p.castSucc u) ∈ _; rw [h1]
              have hp_eq : p = (⟨p.val, by omega⟩ : Fin (m' + 1)).castSucc := by ext; simp
              rw [hp_eq]
              exact insOne_mem_simpDegenFilt ⟨p.val, by omega⟩ (by simpa using hlt) _
      -- Now apply insOne k to an element of F_k (degree m): insOne k (F_k m) ⊆ F_k (m+1)!
      have hpush : ∀ y ∈ simpDegenFilt R S k m,
          insOne R S ⟨k, Nat.lt_succ_of_le hkm⟩ y ∈ simpDegenFilt R S k (m + 1) := by
        cases m with
        | zero => intro y hy; rw [simpDegenFilt] at hy; rw [(Submodule.mem_bot R).mp hy, map_zero]; exact Submodule.zero_mem _
        | succ m' =>
            intro y hy
            have hle : simpDegenFilt R S k (m' + 1) ≤
                (simpDegenFilt R S k (m' + 2)).comap (insOne R S ⟨k, Nat.lt_succ_of_le hkm⟩) := by
              refine iSup_le fun q => iSup_le fun hq => ?_
              rintro _ ⟨v, rfl⟩
              change insOne R S ⟨k, _⟩ (insOne R S q v) ∈ simpDegenFilt R S k (m' + 2)
              rw [insOne_comp_insOne q ⟨k, _⟩ hq v]
              exact insOne_mem_simpDegenFilt q.castSucc hq _
            exact hle hy
      refine Submodule.smul_of_tower_mem _ _ (hpush _ ?_)
      simpa [bdyTri] using hbdy
    · simp

private lemma pSimp_insOne_eq_mem {R : Type*} [CommRing R] {S : Type*} [Ring S] [Algebra R S]
    (k m : ℕ) (p : Fin (m + 1)) (hpk : p.val = k) (u : BarMod R S m) :
    pSimp R S k (m + 1) (insOne R S p u) ∈ simpDegenFilt R S k (m + 1) := by
  have hkm : k ≤ m := by have := p.isLt; omega
  have hkm1 : k ≤ m + 1 := by omega
  simp only [pSimp, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
    hSimp, dif_pos hkm1, dif_pos hkm, LinearMap.smul_apply, map_zsmul]
  -- Compute bdyTri (m+1) (insOne ⟨k,_⟩ (insOne p u)) + insOne ⟨k,_⟩ (bdyTri m (insOne p u))
  -- In bdyTri (m+1) (insOne k (insOne k u)):
  --   j < k: in F_k
  --   j = k: (-1)^k insOne k u; j = k+1: (-1)^{k+1} insOne k u (cancel!)
  --   j = k+2: (-1)^{k+2} insOne k u = (-1)^k insOne k u!
  --   j > k+2: (-1)^j insOne k (insOne k (mulSlot (j-2) u))
  -- In insOne k (bdyTri m (insOne k u)):
  --   j < k: insOne k (insOne (k-1) (mulSlot j u)) ∈ F_k
  --   j = k, k+1: cancel!
  --   j > k+1: (-1)^j insOne k (insOne k (mulSlot (j-1) u))
  -- Notice the j > k+2 terms of the first sum and j > k+1 terms of the second sum have OPPOSITE signs!
  let pk : Fin (m + 1) := ⟨k, Nat.lt_succ_of_le hkm⟩
  have hp_eq : p = pk := Fin.ext hpk
  subst hp_eq
  let S1 := ∑ j : Fin (m + 3), ((-1 : ℤ) ^ j.val) •
    mulSlot R S j (insOne R S pk.castSucc (insOne R S pk u))
  let S2 := ∑ j : Fin (m + 2), ((-1 : ℤ) ^ j.val) •
    insOne R S pk (mulSlot R S j (insOne R S pk u))
  have htarget : insOne R S pk u - ((-1 : ℤ) ^ k) • S1 - ((-1 : ℤ) ^ k) • S2 =
      ((-1 : ℤ) ^ k) • (((-1 : ℤ) ^ k) • insOne R S pk u - S1 - S2) := by
    rw [smul_sub, smul_sub, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq,
      one_pow, one_zsmul]
  change insOne R S pk u - ((-1 : ℤ) ^ k) •
      bdyTri R S (m + 1) (insOne R S pk.castSucc (insOne R S pk u)) -
    ((-1 : ℤ) ^ k) • insOne R S pk (bdyTri R S m (insOne R S pk u)) ∈
      simpDegenFilt R S k (m + 1)
  have hS1 : bdyTri R S (m + 1) (insOne R S pk.castSucc (insOne R S pk u)) = S1 := by simp [bdyTri, S1]
  have hS2 : insOne R S pk (bdyTri R S m (insOne R S pk u)) = S2 := by
    simp [bdyTri, S2, map_sum, map_zsmul]
  rw [hS1, hS2, htarget]
  refine Submodule.smul_of_tower_mem _ _ ?_
  -- Split S1 into j < k, j ∈ {k, k+1, k+2}, j > k+2
  -- Split S2 into j < k, j ∈ {k, k+1}, j > k+1
  have hS1_eq : S1 =
      (∑ j ∈ Finset.univ.filter (fun j : Fin (m + 3) => j.val < k),
        ((-1 : ℤ) ^ j.val) • mulSlot R S j (insOne R S pk.castSucc (insOne R S pk u))) +
      ((-1 : ℤ) ^ k) • insOne R S pk u +
      (∑ j ∈ Finset.univ.filter (fun j : Fin (m + 3) => k + 2 < j.val),
        ((-1 : ℤ) ^ j.val) • mulSlot R S j (insOne R S pk.castSucc (insOne R S pk u))) := by
    have hpart : ∀ j : Fin (m + 3), j.val < k ∨ j = pk.castSucc.castSucc ∨
        j = pk.castSucc.succ ∨ j = pk.succ.succ ∨ k + 2 < j.val := by
      intro j
      by_cases h1 : j.val < k
      · exact Or.inl h1
      · by_cases h2 : j.val = k
        · exact Or.inr (Or.inl (Fin.ext h2))
        · by_cases h3 : j.val = k + 1
          · exact Or.inr (Or.inr (Or.inl (Fin.ext (by simp [pk, h3]))))
          · by_cases h4 : j.val = k + 2
            · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext (by simp [pk, h4])))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (by omega))))
    let A := Finset.univ.filter (fun j : Fin (m + 3) => j.val < k)
    let B : Finset (Fin (m + 3)) := {pk.castSucc.castSucc, pk.castSucc.succ, pk.succ.succ}
    let C := Finset.univ.filter (fun j : Fin (m + 3) => k + 2 < j.val)
    have hAB : Disjoint A B := by
      rw [Finset.disjoint_left]; intro j hjA hjB
      have := (Finset.mem_filter.mp hjA).2
      simp only [B, Finset.mem_insert, Finset.mem_singleton] at hjB
      rcases hjB with rfl | rfl | rfl <;> (simp [pk] at this; try omega)
    have hAC : Disjoint A C := by
      rw [Finset.disjoint_left]; intro j hjA hjC
      have := (Finset.mem_filter.mp hjA).2
      have := (Finset.mem_filter.mp hjC).2; omega
    have hBC : Disjoint B C := by
      rw [Finset.disjoint_left]; intro j hjB hjC
      have := (Finset.mem_filter.mp hjC).2
      simp only [B, Finset.mem_insert, Finset.mem_singleton] at hjB
      rcases hjB with rfl | rfl | rfl <;> (simp [pk] at this; try omega)
    have huniv : Finset.univ = (A ∪ B) ∪ C := by
      ext j; simp only [Finset.mem_univ, Finset.mem_union, true_iff, A, B, C,
        Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, true_and]
      rcases hpart j with h | h | h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inl (Or.inr (Or.inr (Or.inr h)))
      · exact Or.inr h
    dsimp only [S1]
    conv_lhs => rw [huniv]
    rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩),
      Finset.sum_union hAB]
    congr 1; congr 1
    have hn12 : pk.castSucc.castSucc ≠ pk.castSucc.succ := by
      intro h; have := congrArg Fin.val h; simp [pk] at this
    have hn13 : pk.castSucc.castSucc ≠ pk.succ.succ := by
      intro h; have := congrArg Fin.val h; simp [pk] at this; omega
    have hn23 : pk.castSucc.succ ≠ pk.succ.succ := by
      intro h; have := congrArg Fin.val h; simp [pk] at this
    rw [Finset.sum_insert (by simp [hn12, hn13]), Finset.sum_pair hn23]
    have hm1 : mulSlot R S pk.castSucc.castSucc (insOne R S pk.castSucc (insOne R S pk u)) =
        insOne R S pk u :=
      LinearMap.congr_fun (mulSlot_comp_insOneAfter_eq (R := R) (S := S) pk.castSucc.castSucc) _
    have hm2 : mulSlot R S pk.castSucc.succ (insOne R S pk.castSucc (insOne R S pk u)) =
        insOne R S pk u :=
      LinearMap.congr_fun (mulSlot_comp_insOneAfter_pred (R := R) (S := S) pk.castSucc) _
    have hm3 : mulSlot R S pk.succ.succ (insOne R S pk.castSucc (insOne R S pk u)) =
        insOne R S pk u := by
      have h1 := LinearMap.congr_fun
        (mulSlot_comp_insOneAfter_gt (R := R) (S := S) pk.castSucc pk.succ Fin.castSucc_lt_succ)
        (insOne R S pk u)
      simp only [LinearMap.comp_apply] at h1
      change (mulSlot R S pk.succ.succ) (insOneAfter R S pk.castSucc.castSucc _) = _
      rw [h1]
      exact congrArg (insOne R S pk)
        (LinearMap.congr_fun (mulSlot_comp_insOneAfter_pred (R := R) (S := S) pk) u)
    rw [hm1, hm2, hm3]
    simp only [Fin.val_castSucc, Fin.val_succ, pk, pow_succ, mul_neg_one, neg_neg, neg_smul]
    abel
  have hS2_eq : S2 =
      (∑ j ∈ Finset.univ.filter (fun j : Fin (m + 2) => j.val < k),
        ((-1 : ℤ) ^ j.val) • insOne R S pk (mulSlot R S j (insOne R S pk u))) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin (m + 2) => k + 1 < j.val),
        ((-1 : ℤ) ^ j.val) • insOne R S pk (mulSlot R S j (insOne R S pk u))) := by
    let A := Finset.univ.filter (fun j : Fin (m + 2) => j.val < k)
    let B : Finset (Fin (m + 2)) := {pk.castSucc, pk.succ}
    let C := Finset.univ.filter (fun j : Fin (m + 2) => k + 1 < j.val)
    have hAB : Disjoint A B := by
      rw [Finset.disjoint_left]; intro j hjA hjB
      have := (Finset.mem_filter.mp hjA).2
      simp only [B, Finset.mem_insert, Finset.mem_singleton] at hjB
      rcases hjB with rfl | rfl <;> simp [pk] at this
    have hAC : Disjoint A C := by
      rw [Finset.disjoint_left]; intro j hjA hjC
      have := (Finset.mem_filter.mp hjA).2
      have := (Finset.mem_filter.mp hjC).2; omega
    have hBC : Disjoint B C := by
      rw [Finset.disjoint_left]; intro j hjB hjC
      have := (Finset.mem_filter.mp hjC).2
      simp only [B, Finset.mem_insert, Finset.mem_singleton] at hjB
      rcases hjB with rfl | rfl <;> simp [pk] at this
    have huniv : Finset.univ = (A ∪ B) ∪ C := by
      ext j; simp only [Finset.mem_univ, Finset.mem_union, true_iff, A, B, C,
        Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, true_and]
      by_cases h1 : j.val < k
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : j.val = k
        · exact Or.inl (Or.inr (Or.inl (Fin.ext h2)))
        · by_cases h3 : j.val = k + 1
          · exact Or.inl (Or.inr (Or.inr (Fin.ext (by simp [pk, h3]))))
          · exact Or.inr (by omega)
    dsimp only [S2]
    conv_lhs => rw [huniv]
    rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩),
      Finset.sum_union hAB]
    have hB0 : ∑ j ∈ B, ((-1 : ℤ) ^ j.val) • insOne R S pk (mulSlot R S j (insOne R S pk u)) = 0 := by
      rw [Finset.sum_pair (ne_of_lt Fin.castSucc_lt_succ)]
      have he1 : mulSlot R S pk.castSucc (insOne R S pk u) = u :=
        LinearMap.congr_fun (mulSlot_comp_insOneAfter_eq (R := R) (S := S) pk.castSucc) u
      have he2 : mulSlot R S pk.succ (insOne R S pk u) = u :=
        LinearMap.congr_fun (mulSlot_comp_insOneAfter_pred (R := R) (S := S) pk) u
      rw [he1, he2, Fin.val_castSucc, Fin.val_succ, pow_succ, mul_neg_one, neg_smul,
        add_neg_cancel]
    rw [hB0, add_zero]
  have htail :
      (∑ j ∈ Finset.univ.filter (fun j : Fin (m + 3) => k + 2 < j.val),
        ((-1 : ℤ) ^ j.val) • mulSlot R S j (insOne R S pk.castSucc (insOne R S pk u))) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin (m + 2) => k + 1 < j.val),
        ((-1 : ℤ) ^ j.val) • insOne R S pk (mulSlot R S j (insOne R S pk u))) = 0 := by
    have hbij : ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 3) => k + 2 < j.val),
        ((-1 : ℤ) ^ j.val) • mulSlot R S j (insOne R S pk.castSucc (insOne R S pk u)) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 2) => k + 1 < j.val),
          - (((-1 : ℤ) ^ j.val) • insOne R S pk (mulSlot R S j (insOne R S pk u))) := by
      refine Finset.sum_bij (fun j hj => ⟨j.val - 1, by have := j.isLt; omega⟩)
        ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_filter] at hj ⊢
        exact ⟨Finset.mem_univ _, by simp; omega⟩
      · intro j₁ hj₁ j₂ hj₂ heq
        have h1 := (Finset.mem_filter.mp hj₁).2
        have h2 := (Finset.mem_filter.mp hj₂).2
        have hv := congrArg Fin.val heq; simp at hv
        exact Fin.ext (by omega)
      · intro j hj
        have h1 := (Finset.mem_filter.mp hj).2
        refine ⟨j.succ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega⟩,
          Fin.ext (by simp)⟩
      · intro j hj
        have hgt := (Finset.mem_filter.mp hj).2
        let j' : Fin (m + 2) := ⟨j.val - 1, by have := j.isLt; omega⟩
        have hj_eq : j = j'.succ := by ext; simp [j']; omega
        rw [hj_eq]
        have h1 := LinearMap.congr_fun
          (mulSlot_comp_insOneAfter_gt (R := R) (S := S) pk.castSucc j' (by rw [Fin.lt_def]; simp [pk, j']; omega))
          (insOne R S pk u)
        simp only [LinearMap.comp_apply] at h1
        change (-1 : ℤ) ^ j'.succ.val • (mulSlot R S j'.succ) (insOneAfter R S pk.castSucc.castSucc _) = _
        rw [h1]
        simp only [Fin.val_succ, Nat.add_sub_cancel, pow_succ, mul_neg_one, neg_smul]
        rfl
    rw [hbij, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun j _ => neg_add_cancel _
  rw [hS1_eq, hS2_eq]
  have hrearr :
      ((-1 : ℤ) ^ k) • insOne R S pk u -
        ((∑ j ∈ Finset.univ.filter (fun j : Fin (m + 3) => j.val < k),
            ((-1 : ℤ) ^ j.val) • mulSlot R S j (insOne R S pk.castSucc (insOne R S pk u))) +
          ((-1 : ℤ) ^ k) • insOne R S pk u +
          ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 3) => k + 2 < j.val),
            ((-1 : ℤ) ^ j.val) • mulSlot R S j (insOne R S pk.castSucc (insOne R S pk u))) -
        ((∑ j ∈ Finset.univ.filter (fun j : Fin (m + 2) => j.val < k),
            ((-1 : ℤ) ^ j.val) • insOne R S pk (mulSlot R S j (insOne R S pk u))) +
          ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 2) => k + 1 < j.val),
            ((-1 : ℤ) ^ j.val) • insOne R S pk (mulSlot R S j (insOne R S pk u))) =
      - (∑ j ∈ Finset.univ.filter (fun j : Fin (m + 3) => j.val < k),
            ((-1 : ℤ) ^ j.val) • mulSlot R S j (insOne R S pk.castSucc (insOne R S pk u))) -
        (∑ j ∈ Finset.univ.filter (fun j : Fin (m + 2) => j.val < k),
            ((-1 : ℤ) ^ j.val) • insOne R S pk (mulSlot R S j (insOne R S pk u))) -
        ((∑ j ∈ Finset.univ.filter (fun j : Fin (m + 3) => k + 2 < j.val),
            ((-1 : ℤ) ^ j.val) • mulSlot R S j (insOne R S pk.castSucc (insOne R S pk u))) +
          ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 2) => k + 1 < j.val),
            ((-1 : ℤ) ^ j.val) • insOne R S pk (mulSlot R S j (insOne R S pk u))) := by
    abel
  rw [hrearr, htail, sub_zero]
  refine Submodule.sub_mem _ (Submodule.neg_mem _ ?_) ?_
  · refine Submodule.sum_mem _ fun j hj => Submodule.smul_of_tower_mem _ _ ?_
    have hjlt := (Finset.mem_filter.mp hj).2
    let j' : Fin (m + 2) := ⟨j.val, by omega⟩
    have hj_eq : j = j'.castSucc := by ext; rfl
    rw [hj_eq]
    have h1 := LinearMap.congr_fun
      (mulSlot_comp_insOneAfter_lt (R := R) (S := S) j' pk.castSucc.castSucc (by rw [Fin.lt_def]; simp [pk, j']; exact hjlt))
      (insOne R S pk u)
    simp only [LinearMap.comp_apply] at h1; change (mulSlot R S j'.castSucc) (insOneAfter R S pk.castSucc.castSucc _) ∈ _; rw [h1]
    have hpred : (pk.castSucc.castSucc.pred (ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) (by rw [Fin.lt_def]; simp [pk, j']; exact hjlt : j'.castSucc < pk.castSucc.castSucc)))) =
        (⟨k - 1, by omega⟩ : Fin (m + 1)).castSucc := by ext; simp [pk]
    rw [hpred]
    exact insOne_mem_simpDegenFilt ⟨k - 1, by omega⟩ (by simp; omega) _
  · refine Submodule.sum_mem _ fun j hj => Submodule.smul_of_tower_mem _ _ ?_
    have hjlt := (Finset.mem_filter.mp hj).2
    cases m with
    | zero => omega
    | succ m' =>
        let j' : Fin (m' + 2) := ⟨j.val, by omega⟩
        have hj_eq : j = j'.castSucc := by ext; rfl
        rw [hj_eq]
        have h1 := LinearMap.congr_fun
          (mulSlot_comp_insOneAfter_lt (R := R) (S := S) j' pk.castSucc (by rw [Fin.lt_def]; simp [pk, j']; exact hjlt)) u
        simp only [LinearMap.comp_apply] at h1; change (insOne R S pk) ((mulSlot R S j'.castSucc) (insOneAfter R S pk.castSucc u)) ∈ _; rw [h1]
        have hpred : (pk.castSucc.pred (ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) (by rw [Fin.lt_def]; simp [pk, j']; exact hjlt : j'.castSucc < pk.castSucc)))) =
            (⟨k - 1, by omega⟩ : Fin (m' + 1)).castSucc := by ext; simp [pk]
        rw [hpred]
        change insOne R S pk (insOne R S ⟨k - 1, by omega⟩ _) ∈ simpDegenFilt R S k (m' + 2)
        rw [insOne_comp_insOne ⟨k - 1, by omega⟩ pk (by simp [pk]; omega) _]
        exact insOne_mem_simpDegenFilt (⟨k - 1, by omega⟩ : Fin (m' + 1)).castSucc (by simp; omega) _

private lemma pSimp_maps_filt {R : Type*} [CommRing R] {S : Type*} [Ring S] [Algebra R S]
    (k m : ℕ) (x : BarMod R S m) (hx : x ∈ simpDegenFilt R S (k + 1) m) :
    pSimp R S k m x ∈ simpDegenFilt R S k m := by
  cases m with
  | zero =>
      rw [simpDegenFilt] at hx ⊢
      rw [(Submodule.mem_bot R).mp hx, map_zero]
      exact Submodule.zero_mem _
  | succ m =>
      have hsub : simpDegenFilt R S (k + 1) (m + 1) ≤
          (simpDegenFilt R S k (m + 1)).comap (pSimp R S k (m + 1)) := by
        refine iSup_le fun p => iSup_le fun hp => ?_
        rintro _ ⟨u, rfl⟩
        by_cases hlt : p.val < k
        · exact pSimp_insOne_lt_mem k m p hlt u
        · exact pSimp_insOne_eq_mem k m p (by omega) u
      exact hsub hx

/-- Iterated simplicial normalization `normSimp N = p_0 ∘ p_1 ∘ ... ∘ p_N`. -/
private noncomputable def normSimp (R : Type*) [CommRing R] (S : Type*) [Ring S] [Algebra R S] :
    (N m : ℕ) → BarMod R S m →ₗ[R] BarMod R S m
  | 0, m => pSimp R S 0 m
  | N + 1, m => (normSimp R S N m).comp (pSimp R S (N + 1) m)

private lemma normSimp_smulLeft {R : Type*} [CommRing R] {S : Type*} [Ring S] [Algebra R S]
    (N m : ℕ) (a : S) (x : BarMod R S m) :
    normSimp R S N m (smulLeft R S a x) = smulLeft R S a (normSimp R S N m x) := by
  induction N generalizing x with
  | zero => exact pSimp_smulLeft 0 m a x
  | succ N ih => simp only [normSimp, LinearMap.comp_apply, pSimp_smulLeft, ih]

private lemma normSimp_smulRight {R : Type*} [CommRing R] {S : Type*} [Ring S] [Algebra R S]
    (N m : ℕ) (b : S) (x : BarMod R S m) :
    normSimp R S N m (smulRight R S b x) = smulRight R S b (normSimp R S N m x) := by
  induction N generalizing x with
  | zero => exact pSimp_smulRight 0 m b x
  | succ N ih => simp only [normSimp, LinearMap.comp_apply, pSimp_smulRight, ih]

private lemma normSimp_bdyTri {R : Type*} [CommRing R] {S : Type*} [Ring S] [Algebra R S]
    (N m : ℕ) (x : BarMod R S (m + 1)) :
    bdyTri R S m (normSimp R S N (m + 1) x) = normSimp R S N m (bdyTri R S m x) := by
  induction N generalizing x with
  | zero => exact pSimp_bdyTri 0 m x
  | succ N ih => simp only [normSimp, LinearMap.comp_apply, ih, pSimp_bdyTri]

private lemma normSimp_kills_filt {R : Type*} [CommRing R] {S : Type*} [Ring S] [Algebra R S]
    (N m : ℕ) (x : BarMod R S m) (hx : x ∈ simpDegenFilt R S (N + 1) m) :
    normSimp R S N m x = 0 := by
  induction N generalizing x with
  | zero =>
      have h0 := pSimp_maps_filt 0 m x hx
      cases m with
      | zero => rw [simpDegenFilt] at h0; exact (Submodule.mem_bot R).mp h0
      | succ m =>
          have hbot : simpDegenFilt R S 0 (m + 1) = ⊥ := by
            simp only [simpDegenFilt, Nat.not_lt_zero, iSup_false, iSup_bot]
          rw [hbot] at h0; exact (Submodule.mem_bot R).mp h0
  | succ N ih =>
      exact ih _ (pSimp_maps_filt (N + 1) m x hx)

private lemma normSimp_insOne_eq_zero {R : Type*} [CommRing R] {S : Type*} [Ring S] [Algebra R S]
    (N m : ℕ) (p : Fin (m + 1)) (hp : p.val ≤ N) (u : BarMod R S m) :
    normSimp R S N (m + 1) (insOne R S p u) = 0 :=
  normSimp_kills_filt N (m + 1) (insOne R S p u)
    (insOne_mem_simpDegenFilt p (Nat.lt_succ_of_le hp) u)

/-- Explicit `S`-bilinear chain homotopy `HSimp N : id - normSimp N ≃ 0`. -/
private noncomputable def HSimp (R : Type*) [CommRing R] (S : Type*) [Ring S] [Algebra R S] :
    (N m : ℕ) → BarMod R S m →ₗ[R] BarMod R S (m + 1)
  | 0, m => hSimp R S 0 m
  | N + 1, m => (HSimp R S N m).comp (pSimp R S (N + 1) m) + hSimp R S (N + 1) m

private lemma HSimp_smulLeft {R : Type*} [CommRing R] {S : Type*} [Ring S] [Algebra R S]
    (N m : ℕ) (a : S) (x : BarMod R S m) :
    HSimp R S N m (smulLeft R S a x) = smulLeft R S a (HSimp R S N m x) := by
  induction N generalizing x with
  | zero => exact hSimp_smulLeft 0 m a x
  | succ N ih => simp only [HSimp, LinearMap.add_apply, LinearMap.comp_apply, pSimp_smulLeft,
      ih, hSimp_smulLeft, map_add]

private lemma HSimp_smulRight {R : Type*} [CommRing R] {S : Type*} [Ring S] [Algebra R S]
    (N m : ℕ) (b : S) (x : BarMod R S m) :
    HSimp R S N m (smulRight R S b x) = smulRight R S b (HSimp R S N m x) := by
  induction N generalizing x with
  | zero => exact hSimp_smulRight 0 m b x
  | succ N ih => simp only [HSimp, LinearMap.add_apply, LinearMap.comp_apply, pSimp_smulRight,
      ih, hSimp_smulRight, map_add]

private lemma normSimp_homotopy_zero {R : Type*} [CommRing R] {S : Type*} [Ring S] [Algebra R S]
    (N : ℕ) (x : BarMod R S 0) :
    x - normSimp R S N 0 x = bdyTri R S 0 (HSimp R S N 0 x) := by
  induction N generalizing x with
  | zero => simp [normSimp, HSimp, pSimp]
  | succ N ih =>
      simp only [normSimp, HSimp, LinearMap.comp_apply, LinearMap.add_apply, map_add]
      rw [← ih (pSimp R S (N + 1) 0 x)]
      simp only [pSimp, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply]
      abel

private lemma normSimp_homotopy_succ {R : Type*} [CommRing R] {S : Type*} [Ring S] [Algebra R S]
    (N m : ℕ) (x : BarMod R S (m + 1)) :
    x - normSimp R S N (m + 1) x =
      bdyTri R S (m + 1) (HSimp R S N (m + 1) x) + HSimp R S N m (bdyTri R S m x) := by
  induction N generalizing x with
  | zero => simp [normSimp, HSimp, pSimp]; abel
  | succ N ih =>
      simp only [normSimp, HSimp, LinearMap.comp_apply, LinearMap.add_apply, map_add]
      rw [← pSimp_bdyTri (N + 1) m x]
      have h1 := ih (pSimp R S (N + 1) (m + 1) x)
      have h2 : pSimp R S (N + 1) (m + 1) x =
          x - bdyTri R S (m + 1) (hSimp R S (N + 1) (m + 1) x) -
            hSimp R S (N + 1) m (bdyTri R S m x) := rfl
      calc
        x - normSimp R S N (m + 1) (pSimp R S (N + 1) (m + 1) x)
            = (pSimp R S (N + 1) (m + 1) x - normSimp R S N (m + 1) (pSimp R S (N + 1) (m + 1) x)) +
              (x - pSimp R S (N + 1) (m + 1) x) := by abel
        _ = (bdyTri R S (m + 1) (HSimp R S N (m + 1) (pSimp R S (N + 1) (m + 1) x)) +
              HSimp R S N m (bdyTri R S m (pSimp R S (N + 1) (m + 1) x))) +
              (bdyTri R S (m + 1) (hSimp R S (N + 1) (m + 1) x) +
                hSimp R S (N + 1) m (bdyTri R S m x)) := by rw [h1, h2]; abel
        _ = _ := by abel

private lemma normSimp_cocycle_eq {R : Type*} [CommRing R] {S : Type*} [Ring S] [Algebra R S]
    {M : Type*} [AddCommGroup M] [Module R M]
    {n : ℕ} (f : BarMod R S n →ₗ[R] M)
    (hcyc : ∀ y : BarMod R S (n + 1), f (bdyTri R S n y) = 0)
    (hdeg : ∀ (k : ℕ) (hk : n = k + 1) (p : Fin (k + 1)) (u : BarMod R S k),
      f (hk ▸ insOne R S p u) = 0)
    (N : ℕ) (x : BarMod R S n) :
    f (normSimp R S N n x) = f x := by
  have hp : ∀ k (y : BarMod R S n), f (pSimp R S k n y) = f y := by
    intro k y
    cases n with
    | zero =>
        simp only [pSimp, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, map_sub]
        rw [hcyc, sub_zero]
    | succ m =>
        simp only [pSimp, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, map_sub]
        rw [hcyc, sub_zero]
        unfold hSimp; split_ifs with hkm
        · simp only [LinearMap.smul_apply, map_zsmul]
          rw [hdeg m rfl ⟨k, Nat.lt_succ_of_le hkm⟩ (bdyTri R S m y), smul_zero, sub_zero]
        · simp
  induction N generalizing x with
  | zero => exact hp 0 x
  | succ N ih => simp only [normSimp, LinearMap.comp_apply, ih, hp]

/-- Coordinate-zeroing cube map `zeroCoord j : CubeMap n n`. -/
private def zeroCoord {n : ℕ} (j : Fin n) : CubeMap n n :=
  ⟨fun v i => if i = j then false else v i, by
    intro v₁ v₂ hle i
    dsimp only; split_ifs with h
    · exact le_refl _
    · exact hle i⟩

private lemma zeroCoord_comm {n : ℕ} (i j : Fin n) :
    (zeroCoord i).comp (zeroCoord j) = (zeroCoord j).comp (zeroCoord i) := by
  apply Subtype.ext; funext v k
  simp only [CubeMap.comp, zeroCoord, Function.comp_apply]
  split_ifs <;> rfl

private lemma zeroCoord_eq_faceInc_projMap {k : ℕ} (j : Fin (k + 1)) :
    zeroCoord j = (faceInc j false).comp (projMap j) := by
  apply Subtype.ext; funext v i
  simp only [CubeMap.comp, zeroCoord, faceInc, projMap, Function.comp_apply]
  split_ifs with h
  · rfl
  · congr 1
    unfold finRemove
    split_ifs with hlt
    · have hc : (⟨i.val, lt_of_lt_of_le hlt (Nat.le_of_lt_succ j.isLt)⟩ : Fin k).castSucc < j := hlt
      rw [Fin.succAbove_of_castSucc_lt _ _ hc]; ext; rfl
    · have hgt : j.val < i.val := lt_of_le_of_ne (not_lt.mp hlt) (fun heq => h (Fin.ext heq.symm))
      have hle : j ≤ (⟨i.val - 1, by omega⟩ : Fin k).castSucc := by
        rw [Fin.le_iff_val_le_val]; simp; omega
      rw [Fin.succAbove_of_le_castSucc _ _ hle]; ext; simp only [Fin.val_succ]; omega

private noncomputable def eProj (R : Type*) [CommRing R] (S : Type*) [Ring S] [Algebra R S]
    {n : ℕ} (j : Fin n) : CubicalBar R S n →ₗ[R] CubicalBar R S n :=
  LinearMap.id - pullback R S (zeroCoord j)

private lemma eProj_comm {R : Type*} [CommRing R] {S : Type*} [Ring S] [Algebra R S]
    {n : ℕ} (i j : Fin n) (w : CubicalBar R S n) :
    eProj R S i (eProj R S j w) = eProj R S j (eProj R S i w) := by
  simp only [eProj, LinearMap.sub_apply, LinearMap.id_apply, map_sub,
    ← pullback_comp, zeroCoord_comm i j]
  abel

private lemma eProj_smulLeft {R : Type*} [CommRing R] {S : Type*} [Ring S] [Algebra R S]
    {n : ℕ} (j : Fin n) (a : S) (w : CubicalBar R S n) :
    eProj R S j ⟨cubSmulLeft R S a w, cubSmulLeft_mem a w⟩ =
      ⟨cubSmulLeft R S a (eProj R S j w), cubSmulLeft_mem a _⟩ := by
  ext τ
  simp only [eProj, LinearMap.sub_apply, LinearMap.id_apply, Submodule.coe_sub, Pi.sub_apply,
    pullback_smulLeft, cubSmulLeft, map_sub]

private lemma eProj_smulRight {R : Type*} [CommRing R] {S : Type*} [Ring S] [Algebra R S]
    {n : ℕ} (j : Fin n) (b : S) (w : CubicalBar R S n) :
    eProj R S j ⟨cubSmulRight R S b w, cubSmulRight_mem b w⟩ =
      ⟨cubSmulRight R S b (eProj R S j w), cubSmulRight_mem b _⟩ := by
  ext τ
  simp only [eProj, LinearMap.sub_apply, LinearMap.id_apply, Submodule.coe_sub, Pi.sub_apply,
    pullback_smulRight, cubSmulRight, map_sub]

private noncomputable def foldEProj (R : Type*) [CommRing R] (S : Type*) [Ring S] [Algebra R S]
    {n : ℕ} : List (Fin n) → (CubicalBar R S n →ₗ[R] CubicalBar R S n)
  | [] => LinearMap.id
  | j :: js => (eProj R S j).comp (foldEProj R S js)

/-- Cubical normalization retraction `normProj n = ∏_{j : Fin n} (id - (zeroCoord j)^*)`. -/
private noncomputable def normProj (R : Type*) [CommRing R] (S : Type*) [Ring S] [Algebra R S]
    (n : ℕ) : CubicalBar R S n →ₗ[R] CubicalBar R S n :=
  foldEProj R S (List.finRange n)

private lemma foldEProj_smulLeft {R : Type*} [CommRing R] {S : Type*} [Ring S] [Algebra R S]
    {n : ℕ} (L : List (Fin n)) (a : S) (w : CubicalBar R S n) :
    foldEProj R S L ⟨cubSmulLeft R S a w, cubSmulLeft_mem a w⟩ =
      ⟨cubSmulLeft R S a (foldEProj R S L w), cubSmulLeft_mem a _⟩ := by
  induction L with
  | nil => rfl
  | cons j js ih => simp only [foldEProj, LinearMap.comp_apply, ih, eProj_smulLeft]

private lemma foldEProj_smulRight {R : Type*} [CommRing R] {S : Type*} [Ring S] [Algebra R S]
    {n : ℕ} (L : List (Fin n)) (b : S) (w : CubicalBar R S n) :
    foldEProj R S L ⟨cubSmulRight R S b w, cubSmulRight_mem b w⟩ =
      ⟨cubSmulRight R S b (foldEProj R S L w), cubSmulRight_mem b _⟩ := by
  induction L with
  | nil => rfl
  | cons j js ih => simp only [foldEProj, LinearMap.comp_apply, ih, eProj_smulRight]

private lemma normProj_smulLeft {R : Type*} [CommRing R] {S : Type*} [Ring S] [Algebra R S]
    {n : ℕ} (a : S) (w : CubicalBar R S n) :
    normProj R S n ⟨cubSmulLeft R S a w, cubSmulLeft_mem a w⟩ =
      ⟨cubSmulLeft R S a (normProj R S n w), cubSmulLeft_mem a _⟩ :=
  foldEProj_smulLeft (List.finRange n) a w

private lemma normProj_smulRight {R : Type*} [CommRing R] {S : Type*} [Ring S] [Algebra R S]
    {n : ℕ} (b : S) (w : CubicalBar R S n) :
    normProj R S n ⟨cubSmulRight R S b w, cubSmulRight_mem b w⟩ =
      ⟨cubSmulRight R S b (normProj R S n w), cubSmulRight_mem b _⟩ :=
  foldEProj_smulRight (List.finRange n) b w

private lemma foldEProj_comm_eProj {R : Type*} [CommRing R] {S : Type*} [Ring S] [Algebra R S]
    {n : ℕ} (L : List (Fin n)) (i : Fin n) (w : CubicalBar R S n) :
    foldEProj R S L (eProj R S i w) = eProj R S i (foldEProj R S L w) := by
  induction L with
  | nil => rfl
  | cons j js ih => simp only [foldEProj, LinearMap.comp_apply, ih, eProj_comm]

private lemma foldEProj_eq_zero_of_mem {R : Type*} [CommRing R] {S : Type*} [Ring S] [Algebra R S]
    {n : ℕ} (L : List (Fin n)) (i : Fin n) (hi : i ∈ L) (w : CubicalBar R S n)
    (hw : eProj R S i w = 0) :
    foldEProj R S L w = 0 := by
  induction L with
  | nil => simp at hi
  | cons j js ih =>
      simp only [List.mem_cons] at hi
      rcases hi with rfl | hmem
      · simp only [foldEProj, LinearMap.comp_apply, ← foldEProj_comm_eProj, hw, map_zero]
      · simp only [foldEProj, LinearMap.comp_apply, ih hmem, map_zero]

private lemma normProj_degenSq_zero {R : Type*} [CommRing R] {S : Type*} [Ring S] [Algebra R S]
    {k : ℕ} (i : Fin (k + 1)) (u : CubicalBar R S k) :
    normProj R S (k + 1) (pullback R S (projMap i) u) = 0 := by
  refine foldEProj_eq_zero_of_mem (List.finRange (k + 1)) i (List.mem_finRange i) _ ?_
  simp only [eProj, LinearMap.sub_apply, LinearMap.id_apply, ← pullback_comp]
  have hcomp : (projMap i).comp (zeroCoord i) = projMap i := by
    apply Subtype.ext; funext v j
    simp only [CubeMap.comp, projMap, zeroCoord, Function.comp_apply]
    rw [if_neg (Fin.succAbove_ne i j)]
  rw [hcomp, sub_self]

private lemma normProj_eval_eq {R : Type*} [CommRing R] {S : Type*} [Ring S] [Algebra R S]
    {M : Type*} [AddCommGroup M] [Module R M]
    {n : ℕ} (g : CubicalBar R S n →ₗ[R] M)
    (hg : ∀ (k : ℕ) (hk : n = k + 1) (i : Fin (k + 1)) (u : CubicalBar R S k),
      g (hk ▸ pullback R S (projMap i) u) = 0)
    (w : CubicalBar R S n) :
    g (normProj R S n w) = g w := by
  have hfold : ∀ (L : List (Fin n)) (u : CubicalBar R S n), g (foldEProj R S L u) = g u := by
    intro L
    induction L with
    | nil => intro _; rfl
    | cons j js ih =>
        intro u
        simp only [foldEProj, LinearMap.comp_apply, eProj, LinearMap.sub_apply, LinearMap.id_apply,
          map_sub]
        cases n with
        | zero => exact Fin.elim0 j
        | succ k =>
            rw [zeroCoord_eq_faceInc_projMap j, pullback_comp,
              hg k rfl j (pullback R S (faceInc j false) (foldEProj R S js u)), sub_zero]
            exact ih u
  exact hfold (List.finRange n) w

private lemma pullback_faceInc_eProj_of_ne {R : Type*} [CommRing R] {S : Type*} [Ring S]
    [Algebra R S] {n : ℕ} (i : Fin (n + 1)) (ε : Bool) (r : Fin n) (w : CubicalBar R S (n + 1)) :
    pullback R S (faceInc i ε) (eProj R S (i.succAbove r) w) =
      eProj R S r (pullback R S (faceInc i ε) w) := by
  simp only [eProj, LinearMap.sub_apply, LinearMap.id_apply, map_sub, ← pullback_comp]
  congr 1
  have hcomp : (zeroCoord (i.succAbove r)).comp (faceInc i ε) =
      (faceInc i ε).comp (zeroCoord r) := by
    apply Subtype.ext; funext v a
    simp only [CubeMap.comp, zeroCoord, faceInc, Function.comp_apply]
    by_cases ha : a = i
    · subst a; rw [dif_pos rfl, if_neg (Fin.succAbove_ne i r).symm, dif_pos rfl]
    · rw [dif_neg ha, dif_neg ha]
      by_cases hrem : finRemove i a ha = r
      · have har : a = i.succAbove r := by
          rw [← hrem]
          unfold finRemove; split_ifs with hlt
          · have hc : (⟨a.val, lt_of_lt_of_le hlt (Nat.le_of_lt_succ i.isLt)⟩ : Fin n).castSucc < i := hlt
            rw [Fin.succAbove_of_castSucc_lt _ _ hc]; ext; rfl
          · have hgt : i.val < a.val := lt_of_le_of_ne (not_lt.mp hlt) (fun heq => ha (Fin.ext heq.symm))
            have hle : i ≤ (⟨a.val - 1, by omega⟩ : Fin n).castSucc := by
              rw [Fin.le_iff_val_le_val]; simp; omega
            rw [Fin.succAbove_of_le_castSucc _ _ hle]; ext; simp only [Fin.val_succ]; omega
        rw [if_pos har, if_pos hrem]
      · have har : a ≠ i.succAbove r := fun h => hrem (by subst h; exact finRemove_succAbove_eq i r)
        rw [if_neg har, if_neg hrem]
  rw [hcomp]

private lemma bdySq_normProj {R : Type*} [CommRing R] {S : Type*} [Ring S] [Algebra R S]
    (n : ℕ) (w : CubicalBar R S (n + 1)) :
    bdySq R S n (normProj R S (n + 1) w) = normProj R S n (bdySq R S n w) := by
  rw [bdySq_eq_sum_pullback, bdySq_eq_sum_pullback, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul]
  congr 1
  -- Show (faceInc i true - faceInc i false)^* (normProj (n+1) w) = normProj n ((faceInc i true - faceInc i false)^* w)
  have hface_diff : ∀ (u : CubicalBar R S (n + 1)),
      pullback R S (faceInc i true) (eProj R S i u) -
        pullback R S (faceInc i false) (eProj R S i u) =
      pullback R S (faceInc i true) u - pullback R S (faceInc i false) u := by
    intro u
    simp only [eProj, LinearMap.sub_apply, LinearMap.id_apply, map_sub, ← pullback_comp]
    have ht : (zeroCoord i).comp (faceInc i true) = faceInc i false := by
      apply Subtype.ext; funext v a
      simp only [CubeMap.comp, zeroCoord, faceInc, Function.comp_apply]
      split_ifs <;> rfl
    have hf : (zeroCoord i).comp (faceInc i false) = faceInc i false := by
      apply Subtype.ext; funext v a
      simp only [CubeMap.comp, zeroCoord, faceInc, Function.comp_apply]
      split_ifs <;> rfl
    rw [ht, hf, sub_self, sub_zero]
  -- Permute List.finRange (n + 1) to i :: (List.finRange n).map i.succAbove!
  have hfold_perm : ∀ (L₁ L₂ : List (Fin (n + 1))), List.Perm L₁ L₂ →
      ∀ u, foldEProj R S L₁ u = foldEProj R S L₂ u := by
    intro L₁ L₂ hperm
    induction hperm with
    | nil => intro _; rfl
    | cons j _ ih => intro u; simp only [foldEProj, LinearMap.comp_apply, ih]
    | swap j₁ j₂ L => intro u; simp only [foldEProj, LinearMap.comp_apply, eProj_comm]
    | trans _ _ ih₁ ih₂ => intro u; rw [ih₁, ih₂]
  have hperm : List.Perm (List.finRange (n + 1)) (i :: (List.finRange n).map i.succAbove) := by
    have hnd1 : (List.finRange (n + 1)).Nodup := List.nodup_finRange (n + 1)
    have hnd2 : (i :: (List.finRange n).map i.succAbove).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, (List.nodup_finRange n).map ((fun _ _ h => Fin.succAbove_right_injective h))⟩
      simp [Fin.succAbove_ne]
    refine (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr fun a => ?_
    simp only [List.mem_finRange, List.mem_cons, List.mem_map, true_and, true_iff]
    by_cases ha : a = i
    · exact Or.inl ha
    · refine Or.inr ⟨finRemove i a ha, ?_⟩
      unfold finRemove; split_ifs with hlt
      · have hc : (⟨a.val, lt_of_lt_of_le hlt (Nat.le_of_lt_succ i.isLt)⟩ : Fin n).castSucc < i := hlt
        rw [Fin.succAbove_of_castSucc_lt _ _ hc]; ext; rfl
      · have hgt : i.val < a.val := lt_of_le_of_ne (not_lt.mp hlt) (fun heq => ha (Fin.ext heq.symm))
        have hle : i ≤ (⟨a.val - 1, by omega⟩ : Fin n).castSucc := by
          rw [Fin.le_iff_val_le_val]; simp; omega
        rw [Fin.succAbove_of_le_castSucc _ _ hle]; ext; simp only [Fin.val_succ]; omega
  unfold normProj
  rw [hfold_perm _ _ hperm w]
  simp only [foldEProj, LinearMap.comp_apply]
  rw [hface_diff]
  have hmap : ∀ (L : List (Fin n)) (ε : Bool) (u : CubicalBar R S (n + 1)),
      pullback R S (faceInc i ε) (foldEProj R S (L.map i.succAbove) u) =
        foldEProj R S L (pullback R S (faceInc i ε) u) := by
    intro L ε
    induction L with
    | nil => intro _; rfl
    | cons r rs ih =>
        intro u
        simp only [List.map_cons, foldEProj, LinearMap.comp_apply,
          pullback_faceInc_eProj_of_ne, ih]
  rw [hmap _ true w, hmap _ false w, map_sub]

end ChainMapsAndNormalizations


section UniversalAcyclicModels

private noncomputable instance instFintypeCubeMap (m n : ℕ) : Fintype (CubeMap m n) :=
  Fintype.ofFinite _

private abbrev UnivChain (m n : ℕ) : Type := CubeMap m n → ℤ

private noncomputable def deltaUniv {m n : ℕ} (f : CubeMap m n) : UnivChain m n :=
  letI := Classical.decEq (CubeMap m n)
  fun g => if g = f then 1 else 0

private noncomputable def evalUniv (R : Type*) [CommRing R] (S : Type*) [Ring S] [Algebra R S]
    {m n : ℕ} (c : UnivChain m n) : CubicalBar R S n →ₗ[R] CubicalBar R S m :=
  ∑ f : CubeMap m n, c f • pullback R S f

private lemma evalUniv_delta {R : Type*} [CommRing R] {S : Type*} [Ring S] [Algebra R S]
    {m n : ℕ} (f : CubeMap m n) (w : CubicalBar R S n) :
    evalUniv R S (deltaUniv f) w = pullback R S f w := by
  classical
  simp only [evalUniv, deltaUniv, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply]
  rw [Finset.sum_eq_single f]
  · simp
  · intro g _ hne; simp [hne]
  · intro h; exact False.elim (h (Finset.mem_univ _))

private lemma evalUniv_zero {R : Type*} [CommRing R] {S : Type*} [Ring S] [Algebra R S]
    {m n : ℕ} (w : CubicalBar R S n) :
    evalUniv R S (0 : UnivChain m n) w = 0 := by
  simp [evalUniv]

private lemma evalUniv_add {R : Type*} [CommRing R] {S : Type*} [Ring S] [Algebra R S]
    {m n : ℕ} (c₁ c₂ : UnivChain m n) (w : CubicalBar R S n) :
    evalUniv R S (c₁ + c₂) w = evalUniv R S c₁ w + evalUniv R S c₂ w := by
  simp only [evalUniv, Pi.add_apply, add_smul, Finset.sum_add_distrib, LinearMap.add_apply]

private lemma evalUniv_sub {R : Type*} [CommRing R] {S : Type*} [Ring S] [Algebra R S]
    {m n : ℕ} (c₁ c₂ : UnivChain m n) (w : CubicalBar R S n) :
    evalUniv R S (c₁ - c₂) w = evalUniv R S c₁ w - evalUniv R S c₂ w := by
  simp only [evalUniv, Pi.sub_apply, sub_smul, LinearMap.coe_sum, Finset.sum_apply,
    LinearMap.sub_apply, Finset.sum_sub_distrib]

private lemma evalUniv_zsmul {R : Type*} [CommRing R] {S : Type*} [Ring S] [Algebra R S]
    {m n : ℕ} (z : ℤ) (c : UnivChain m n) (w : CubicalBar R S n) :
    evalUniv R S (z • c) w = z • evalUniv R S c w := by
  simp only [evalUniv, Pi.smul_apply, smul_eq_mul, LinearMap.coe_sum, Finset.sum_apply,
    LinearMap.smul_apply, Finset.smul_sum, smul_smul]

private lemma evalUniv_sum {R : Type*} [CommRing R] {S : Type*} [Ring S] [Algebra R S]
    {ι : Type*} (s : Finset ι) {m n : ℕ} (c : ι → UnivChain m n) (w : CubicalBar R S n) :
    evalUniv R S (∑ i ∈ s, c i) w = ∑ i ∈ s, evalUniv R S (c i) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [evalUniv_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, evalUniv_add, ih]

private lemma evalUniv_smulLeft {R : Type*} [CommRing R] {S : Type*} [Ring S] [Algebra R S]
    {m n : ℕ} (c : UnivChain m n) (a : S) (w : CubicalBar R S n) :
    evalUniv R S c ⟨cubSmulLeft R S a w, cubSmulLeft_mem a w⟩ =
      ⟨cubSmulLeft R S a (evalUniv R S c w), cubSmulLeft_mem a _⟩ := by
  ext τ
  simp only [evalUniv, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
    Submodule.coe_sum, cubSmulLeft, map_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower]
  simp only [Pi.smul_apply, pullback_smulLeft, cubSmulLeft, map_zsmul]

private lemma evalUniv_smulRight {R : Type*} [CommRing R] {S : Type*} [Ring S] [Algebra R S]
    {m n : ℕ} (c : UnivChain m n) (b : S) (w : CubicalBar R S n) :
    evalUniv R S c ⟨cubSmulRight R S b w, cubSmulRight_mem b w⟩ =
      ⟨cubSmulRight R S b (evalUniv R S c w), cubSmulRight_mem b _⟩ := by
  ext τ
  simp only [evalUniv, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
    Submodule.coe_sum, cubSmulRight, map_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower]
  simp only [Pi.smul_apply, pullback_smulRight, cubSmulRight, map_zsmul]

/-- A cube map `f : CubeMap m n` is degenerate if it factors through some coordinate projection. -/
private def IsDegenMap {m n : ℕ} (f : CubeMap m n) : Prop :=
  ∃ (k : ℕ) (hk : m = k + 1) (i : Fin (k + 1)) (g : CubeMap k n),
    f = hk ▸ g.comp (projMap i)

private def IsDegenChain {m n : ℕ} (c : UnivChain m n) : Prop :=
  ∀ f : CubeMap m n, ¬ IsDegenMap f → c f = 0

private lemma isDegenChain_zero {m n : ℕ} : IsDegenChain (0 : UnivChain m n) :=
  fun _ _ => rfl

private lemma isDegenChain_add {m n : ℕ} {c₁ c₂ : UnivChain m n}
    (h₁ : IsDegenChain c₁) (h₂ : IsDegenChain c₂) : IsDegenChain (c₁ + c₂) :=
  fun f hf => by simp [h₁ f hf, h₂ f hf]

private lemma isDegenChain_sub {m n : ℕ} {c₁ c₂ : UnivChain m n}
    (h₁ : IsDegenChain c₁) (h₂ : IsDegenChain c₂) : IsDegenChain (c₁ - c₂) :=
  fun f hf => by simp [h₁ f hf, h₂ f hf]

private lemma isDegenChain_neg {m n : ℕ} {c : UnivChain m n}
    (h : IsDegenChain c) : IsDegenChain (-c) :=
  fun f hf => by simp [h f hf]

private lemma isDegenChain_zsmul {m n : ℕ} (z : ℤ) {c : UnivChain m n}
    (h : IsDegenChain c) : IsDegenChain (z • c) :=
  fun f hf => by simp [h f hf]

private lemma isDegenChain_sum {ι : Type*} (s : Finset ι) {m n : ℕ} (c : ι → UnivChain m n)
    (hc : ∀ i ∈ s, IsDegenChain (c i)) : IsDegenChain (∑ i ∈ s, c i) :=
  fun f hf => by
    simp only [Finset.sum_apply]
    exact Finset.sum_eq_zero fun i hi => hc i hi f hf

private lemma isDegenChain_delta {m n : ℕ} {f : CubeMap m n} (hf : IsDegenMap f) :
    IsDegenChain (deltaUniv f) := by
  classical
  intro g hg
  simp only [deltaUniv]
  split_ifs with heq
  · subst heq; exact False.elim (hg hf)
  · rfl

private lemma evalUniv_isDegenChain_zero {R : Type*} [CommRing R] {S : Type*} [Ring S]
    [Algebra R S] {M : Type*} [AddCommGroup M] [Module R M]
    {m n : ℕ} (g : CubicalBar R S m →ₗ[R] M)
    (hg : ∀ (k : ℕ) (hk : m = k + 1) (i : Fin (k + 1)) (u : CubicalBar R S k),
      g (hk ▸ pullback R S (projMap i) u) = 0)
    (c : UnivChain m n) (hc : IsDegenChain c) (w : CubicalBar R S n) :
    g (evalUniv R S c w) = 0 := by
  simp only [evalUniv, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, map_sum,
    map_zsmul]
  refine Finset.sum_eq_zero fun f _ => ?_
  by_cases hdeg : IsDegenMap f
  · rcases hdeg with ⟨k, rfl, i, f', rfl⟩
    rw [pullback_comp, hg k rfl i (pullback R S f' w), smul_zero]
  · rw [hc f hdeg, zero_zsmul]

/-- Universal cubical boundary `bdyUniv : UnivChain (m + 1) n → UnivChain m n`
(precomposing with `faceInc i ε`). -/
private noncomputable def bdyUniv {m n : ℕ} (c : UnivChain (m + 1) n) : UnivChain m n :=
  ∑ f : CubeMap (m + 1) n, c f •
    ∑ i : Fin (m + 1), ((-1 : ℤ) ^ i.val) •
      (deltaUniv (f.comp (faceInc i true)) - deltaUniv (f.comp (faceInc i false)))

private lemma bdyUniv_add {m n : ℕ} (c₁ c₂ : UnivChain (m + 1) n) :
    bdyUniv (c₁ + c₂) = bdyUniv c₁ + bdyUniv c₂ := by
  simp only [bdyUniv, Pi.add_apply, add_smul, Finset.sum_add_distrib]

private lemma bdyUniv_sub {m n : ℕ} (c₁ c₂ : UnivChain (m + 1) n) :
    bdyUniv (c₁ - c₂) = bdyUniv c₁ - bdyUniv c₂ := by
  simp only [bdyUniv, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

private lemma bdyUniv_zsmul {m n : ℕ} (z : ℤ) (c : UnivChain (m + 1) n) :
    bdyUniv (z • c) = z • bdyUniv c := by
  simp only [bdyUniv, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul, mul_assoc]

private lemma bdyUniv_delta {m n : ℕ} (f : CubeMap (m + 1) n) :
    bdyUniv (deltaUniv f) =
      ∑ i : Fin (m + 1), ((-1 : ℤ) ^ i.val) •
        (deltaUniv (f.comp (faceInc i true)) - deltaUniv (f.comp (faceInc i false))) := by
  classical
  simp only [bdyUniv, deltaUniv]
  rw [Finset.sum_eq_single f]
  · simp
  · intro g _ hne; simp [hne]
  · intro h; exact False.elim (h (Finset.mem_univ _))

private lemma evalUniv_bdyUniv {R : Type*} [CommRing R] {S : Type*} [Ring S] [Algebra R S]
    {m n : ℕ} (c : UnivChain (m + 1) n) (w : CubicalBar R S n) :
    evalUniv R S (bdyUniv c) w = bdySq R S m (evalUniv R S c w) := by
  simp only [bdyUniv, evalUniv_sum, evalUniv_zsmul, evalUniv_sub, evalUniv_delta]
  simp only [evalUniv, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, map_sum,
    map_zsmul]
  refine Finset.sum_congr rfl fun f _ => ?_
  congr 1
  rw [bdySq_eq_sum_pullback]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [pullback_comp]

/-- Universal target boundary `pushBdy : UnivChain m n → UnivChain m (n + 1)`
(postcomposing with `faceInc i ε`). -/
private noncomputable def pushBdy {m n : ℕ} (c : UnivChain m n) : UnivChain m (n + 1) :=
  ∑ f : CubeMap m n, c f •
    ∑ i : Fin (n + 1), ((-1 : ℤ) ^ i.val) •
      (deltaUniv ((faceInc i true).comp f) - deltaUniv ((faceInc i false).comp f))

private lemma pushBdy_zero {m n : ℕ} : pushBdy (0 : UnivChain m n) = 0 := by
  simp [pushBdy]

private lemma pushBdy_add {m n : ℕ} (c₁ c₂ : UnivChain m n) :
    pushBdy (c₁ + c₂) = pushBdy c₁ + pushBdy c₂ := by
  simp only [pushBdy, Pi.add_apply, add_smul, Finset.sum_add_distrib]

private lemma pushBdy_sub {m n : ℕ} (c₁ c₂ : UnivChain m n) :
    pushBdy (c₁ - c₂) = pushBdy c₁ - pushBdy c₂ := by
  simp only [pushBdy, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

private lemma pushBdy_zsmul {m n : ℕ} (z : ℤ) (c : UnivChain m n) :
    pushBdy (z • c) = z • pushBdy c := by
  simp only [pushBdy, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul, mul_assoc]

private lemma pushBdy_delta {m n : ℕ} (f : CubeMap m n) :
    pushBdy (deltaUniv f) =
      ∑ i : Fin (n + 1), ((-1 : ℤ) ^ i.val) •
        (deltaUniv ((faceInc i true).comp f) - deltaUniv ((faceInc i false).comp f)) := by
  classical
  simp only [pushBdy, deltaUniv]
  rw [Finset.sum_eq_single f]
  · simp
  · intro g _ hne; simp [hne]
  · intro h; exact False.elim (h (Finset.mem_univ _))

private lemma evalUniv_pushBdy {R : Type*} [CommRing R] {S : Type*} [Ring S] [Algebra R S]
    {m n : ℕ} (c : UnivChain m n) (w : CubicalBar R S (n + 1)) :
    evalUniv R S (pushBdy c) w = evalUniv R S c (bdySq R S n w) := by
  simp only [pushBdy, evalUniv_sum, evalUniv_zsmul, evalUniv_sub, evalUniv_delta]
  simp only [evalUniv, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun f _ => ?_
  congr 1
  rw [bdySq_eq_sum_pullback, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_zsmul, map_sub, pullback_comp]

private lemma bdyUniv_pushBdy_comm {m n : ℕ} (c : UnivChain (m + 1) n) :
    bdyUniv (pushBdy c) = pushBdy (bdyUniv c) := by
  have hdelta : ∀ f : CubeMap (m + 1) n,
      bdyUniv (pushBdy (deltaUniv f)) = pushBdy (bdyUniv (deltaUniv f)) := by
    intro f
    rw [pushBdy_delta, bdyUniv_delta]
    have h1 : ∀ (s : Finset (Fin (n + 1))) (g : Fin (n + 1) → UnivChain (m + 1) (n + 1)),
        bdyUniv (∑ i ∈ s, g i) = ∑ i ∈ s, bdyUniv (g i) := by
      intro s g
      classical
      induction s using Finset.induction_on with
      | empty => simp [bdyUniv]
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, bdyUniv_add, ih]
    have h2 : ∀ (s : Finset (Fin (m + 1))) (g : Fin (m + 1) → UnivChain m n),
        pushBdy (∑ i ∈ s, g i) = ∑ i ∈ s, pushBdy (g i) := by
      intro s g
      classical
      induction s using Finset.induction_on with
      | empty => simp [pushBdy]
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, pushBdy_add, ih]
    rw [h1, h2]
    simp only [bdyUniv_zsmul, bdyUniv_sub, bdyUniv_delta, pushBdy_zsmul, pushBdy_sub,
      pushBdy_delta, ← Finset.sum_sub_distrib, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    have hassoc : ∀ (ε₁ ε₂ : Bool),
        ((faceInc j ε₁).comp f).comp (faceInc i ε₂) =
          (faceInc j ε₁).comp (f.comp (faceInc i ε₂)) := fun _ _ => rfl
    simp only [hassoc, smul_sub, smul_comm ((-1 : ℤ) ^ j.val) ((-1 : ℤ) ^ i.val)]
    abel
  have hlin : c = ∑ f : CubeMap (m + 1) n, c f • deltaUniv f := by
    classical
    funext g
    simp only [Finset.sum_apply, Pi.smul_apply, deltaUniv]
    rw [Finset.sum_eq_single g]
    · simp
    · intro f _ hne; simp [Ne.symm hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have h1 : ∀ (s : Finset (CubeMap (m + 1) n)) (g : CubeMap (m + 1) n → UnivChain (m + 1) n),
      bdyUniv (pushBdy (∑ f ∈ s, g f)) = ∑ f ∈ s, bdyUniv (pushBdy (g f)) := by
    intro s g
    classical
    induction s using Finset.induction_on with
    | empty => simp [pushBdy, bdyUniv]
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, pushBdy_add, bdyUniv_add, ih]
  have h2 : ∀ (s : Finset (CubeMap (m + 1) n)) (g : CubeMap (m + 1) n → UnivChain (m + 1) n),
      pushBdy (bdyUniv (∑ f ∈ s, g f)) = ∑ f ∈ s, pushBdy (bdyUniv (g f)) := by
    intro s g
    classical
    induction s using Finset.induction_on with
    | empty => simp [pushBdy, bdyUniv]
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, bdyUniv_add, pushBdy_add, ih]
  conv_lhs => rw [hlin]
  conv_rhs => rw [hlin]
  rw [h1, h2]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [pushBdy_zsmul, bdyUniv_zsmul, bdyUniv_zsmul, pushBdy_zsmul, hdelta f]

private lemma pushBdy_isDegenChain {m n : ℕ} {c : UnivChain m n} (hc : IsDegenChain c) :
    IsDegenChain (pushBdy c) := by
  refine isDegenChain_sum _ _ fun f _ => ?_
  by_cases hdeg : IsDegenMap f
  · rcases hdeg with ⟨k, rfl, j, g, rfl⟩
    refine isDegenChain_zsmul _ (isDegenChain_sum _ _ fun i _ =>
      isDegenChain_zsmul _ (isDegenChain_sub ?_ ?_))
    · exact isDegenChain_delta ⟨k, rfl, j, (faceInc i true).comp g, rfl⟩
    · exact isDegenChain_delta ⟨k, rfl, j, (faceInc i false).comp g, rfl⟩
  · rw [hc f hdeg, zero_zsmul]; exact isDegenChain_zero

/-- Coning operator on cube maps: `(coneMap f) v = 0` if `v 0 = false`, else `f (v ∘ succ)`. -/
private def coneMap {m n : ℕ} (f : CubeMap m n) : CubeMap (m + 1) n :=
  ⟨fun v => if v 0 = false then (fun _ => false) else f.1 (fun j => v j.succ), by
    intro v₁ v₂ hle j
    dsimp only
    by_cases h1 : v₁ 0 = false
    · rw [if_pos h1]; exact Bool.false_le _
    · have hv1 : v₁ 0 = true := Bool.eq_true_of_not_eq_false h1
      have hv2 : v₂ 0 = true := by
        have h0 := hle 0; rw [hv1] at h0
        cases h : v₂ 0
        · rw [h] at h0; exact False.elim (Bool.noConfusion (h0 rfl))
        · rfl
      rw [if_neg h1, if_neg (by rw [hv2]; decide)]
      exact f.2 (fun r => hle r.succ) j⟩

private noncomputable def coneUniv {m n : ℕ} (c : UnivChain m n) : UnivChain (m + 1) n :=
  ∑ f : CubeMap m n, c f • deltaUniv (coneMap f)

private lemma coneUniv_add {m n : ℕ} (c₁ c₂ : UnivChain m n) :
    coneUniv (c₁ + c₂) = coneUniv c₁ + coneUniv c₂ := by
  simp only [coneUniv, Pi.add_apply, add_smul, Finset.sum_add_distrib]

private lemma coneUniv_sub {m n : ℕ} (c₁ c₂ : UnivChain m n) :
    coneUniv (c₁ - c₂) = coneUniv c₁ - coneUniv c₂ := by
  simp only [coneUniv, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

private lemma coneUniv_zsmul {m n : ℕ} (z : ℤ) (c : UnivChain m n) :
    coneUniv (z • c) = z • coneUniv c := by
  simp only [coneUniv, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

private lemma coneUniv_delta {m n : ℕ} (f : CubeMap m n) :
    coneUniv (deltaUniv f) = deltaUniv (coneMap f) := by
  classical
  simp only [coneUniv, deltaUniv]
  rw [Finset.sum_eq_single f]
  · simp
  · intro g _ hne; simp [hne]
  · intro h; exact False.elim (h (Finset.mem_univ _))

private lemma coneUniv_isDegenChain {m n : ℕ} {c : UnivChain m n} (hc : IsDegenChain c) :
    IsDegenChain (coneUniv c) := by
  refine isDegenChain_sum _ _ fun f _ => ?_
  by_cases hdeg : IsDegenMap f
  · rcases hdeg with ⟨k, rfl, i, g, rfl⟩
    refine isDegenChain_zsmul _ (isDegenChain_delta ⟨k + 1, rfl, i.succ, coneMap g, ?_⟩)
    apply Subtype.ext; funext v
    simp only [coneMap, CubeMap.comp, projMap, Function.comp_apply]
    have h0 : i.succ.succAbove 0 = 0 := by
      rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.succ_pos i)]; rfl
    rw [h0]
    split_ifs with hv0
    · rfl
    · apply congrArg g.1; funext r
      congr 1
      by_cases hr : r.castSucc < i
      · have hr' : r.succ.castSucc < i.succ := by rw [Fin.lt_def] at hr ⊢; simp at hr ⊢; exact hr
        rw [Fin.succAbove_of_castSucc_lt _ _ hr, Fin.succAbove_of_castSucc_lt _ _ hr']; rfl
      · have hr' : i.succ ≤ r.succ.castSucc := by
          rw [not_lt, Fin.le_iff_val_le_val] at hr; rw [Fin.le_iff_val_le_val]; simp at hr ⊢; exact hr
        rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hr), Fin.succAbove_of_le_castSucc _ _ hr']
  · rw [hc f hdeg, zero_zsmul]; exact isDegenChain_zero

private lemma bdyUniv_coneUniv {m n : ℕ} (c : UnivChain (m + 1) n) :
    IsDegenChain (bdyUniv (coneUniv c) + coneUniv (bdyUniv c) - c) := by
  have hdelta : ∀ f : CubeMap (m + 1) n,
      IsDegenChain (bdyUniv (coneUniv (deltaUniv f)) + coneUniv (bdyUniv (deltaUniv f)) -
        deltaUniv f) := by
    intro f
    rw [coneUniv_delta, bdyUniv_delta, bdyUniv_delta]
    have hcone_sum : coneUniv (∑ i : Fin (m + 1), ((-1 : ℤ) ^ i.val) •
        (deltaUniv (f.comp (faceInc i true)) - deltaUniv (f.comp (faceInc i false)))) =
        ∑ i : Fin (m + 1), ((-1 : ℤ) ^ i.val) •
          (deltaUniv (coneMap (f.comp (faceInc i true))) -
            deltaUniv (coneMap (f.comp (faceInc i false)))) := by
      have hsum : ∀ (s : Finset (Fin (m + 1))) (g : Fin (m + 1) → UnivChain m n),
          coneUniv (∑ i ∈ s, g i) = ∑ i ∈ s, coneUniv (g i) := by
        intro s g; classical
        induction s using Finset.induction_on with
        | empty => simp [coneUniv]
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, coneUniv_add, ih]
      rw [hsum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [coneUniv_zsmul, coneUniv_sub, coneUniv_delta, coneUniv_delta]
    rw [hcone_sum, fin_sum_univ_succ]
    have hf0t : (coneMap f).comp (faceInc 0 true) = f := by
      apply Subtype.ext; funext v
      simp only [CubeMap.comp, coneMap, faceInc, Function.comp_apply, dite_true]
      rw [if_neg (by decide)]
      apply congrArg f.1; funext j
      rw [dif_neg (Fin.succ_ne_zero j)]
      exact congrArg v (finRemove_succAbove_eq 0 j)
    have hf0f_degen : IsDegenMap ((coneMap f).comp (faceInc 0 false)) := by
      refine ⟨m, rfl, 0, ⟨fun _ _ => false, fun _ _ _ _ => le_refl _⟩, ?_⟩
      apply Subtype.ext; funext v
      simp only [CubeMap.comp, coneMap, faceInc, projMap, Function.comp_apply, dite_true,
        ite_true]
    have hfsucc : ∀ (i : Fin (m + 1)) (ε : Bool),
        (coneMap f).comp (faceInc i.succ ε) = coneMap (f.comp (faceInc i ε)) := by
      intro i ε
      apply Subtype.ext; funext v
      simp only [CubeMap.comp, coneMap, faceInc, Function.comp_apply,
        dif_neg (Fin.succ_ne_zero i).symm]
      have hrem0 : finRemove i.succ 0 (Fin.succ_ne_zero i).symm = 0 := by
        unfold finRemove; rw [dif_pos (Fin.succ_pos i)]; ext; rfl
      rw [hrem0]
      split_ifs with hv0
      · rfl
      · apply congrArg f.1; funext j
        by_cases hj : j = i
        · subst hj; rw [dif_pos rfl, dif_pos rfl]
        · have hjs : j.succ ≠ i.succ := fun h => hj (Fin.succ_injective _ h)
          rw [dif_neg hjs, dif_neg hj]
          congr 1
          unfold finRemove
          by_cases hlt : j < i
          · have hlt' : j.succ < i.succ := Fin.succ_lt_succ_iff.mpr hlt
            rw [dif_pos hlt', dif_pos hlt]; ext; rfl
          · have hlt' : ¬ j.succ < i.succ := fun h => hlt (Fin.succ_lt_succ_iff.mp h)
            rw [dif_neg hlt', dif_neg hlt]; ext; simp
            have hne : j.val ≠ i.val := fun e => hj (Fin.ext e)
            rw [Fin.lt_def] at hlt; omega
    have hcancel :
        (∑ i : Fin (m + 1), ((-1 : ℤ) ^ i.succ.val) •
          (deltaUniv ((coneMap f).comp (faceInc i.succ true)) -
            deltaUniv ((coneMap f).comp (faceInc i.succ false)))) +
        (∑ i : Fin (m + 1), ((-1 : ℤ) ^ i.val) •
          (deltaUniv (coneMap (f.comp (faceInc i true))) -
            deltaUniv (coneMap (f.comp (faceInc i false))))) = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hfsucc i true, hfsucc i false, Fin.val_succ, pow_succ, mul_neg_one, neg_smul,
        neg_add_cancel]
    have hsimp :
        (((-1 : ℤ) ^ (0 : Fin (m + 2)).val) •
            (deltaUniv ((coneMap f).comp (faceInc 0 true)) -
              deltaUniv ((coneMap f).comp (faceInc 0 false))) +
          ∑ i : Fin (m + 1), ((-1 : ℤ) ^ i.succ.val) •
            (deltaUniv ((coneMap f).comp (faceInc i.succ true)) -
              deltaUniv ((coneMap f).comp (faceInc i.succ false)))) +
        (∑ i : Fin (m + 1), ((-1 : ℤ) ^ i.val) •
          (deltaUniv (coneMap (f.comp (faceInc i true))) -
            deltaUniv (coneMap (f.comp (faceInc i false))))) - deltaUniv f =
        - deltaUniv ((coneMap f).comp (faceInc 0 false)) := by
      rw [add_assoc, hcancel, add_zero, hf0t]
      simp [sub_eq_add_neg]
    rw [hsimp]
    exact isDegenChain_neg (isDegenChain_delta hf0f_degen)
  have hlin : c = ∑ f : CubeMap (m + 1) n, c f • deltaUniv f := by
    classical
    funext g
    simp only [Finset.sum_apply, Pi.smul_apply, deltaUniv]
    rw [Finset.sum_eq_single g]
    · simp
    · intro f _ hne; simp [Ne.symm hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hsum : bdyUniv (coneUniv c) + coneUniv (bdyUniv c) - c =
      ∑ f : CubeMap (m + 1) n, c f •
        (bdyUniv (coneUniv (deltaUniv f)) + coneUniv (bdyUniv (deltaUniv f)) - deltaUniv f) := by
    have h1 : ∀ (s : Finset (CubeMap (m + 1) n)) (g : CubeMap (m + 1) n → UnivChain (m + 1) n),
        bdyUniv (coneUniv (∑ f ∈ s, g f)) = ∑ f ∈ s, bdyUniv (coneUniv (g f)) := by
      intro s g; classical
      induction s using Finset.induction_on with
      | empty => simp [coneUniv, bdyUniv]
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, coneUniv_add, bdyUniv_add, ih]
    have h2 : ∀ (s : Finset (CubeMap (m + 1) n)) (g : CubeMap (m + 1) n → UnivChain (m + 1) n),
        coneUniv (bdyUniv (∑ f ∈ s, g f)) = ∑ f ∈ s, coneUniv (bdyUniv (g f)) := by
      intro s g; classical
      induction s using Finset.induction_on with
      | empty => simp [coneUniv, bdyUniv]
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, bdyUniv_add, coneUniv_add, ih]
    conv_lhs => rw [hlin]
    rw [h1, h2, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [coneUniv_zsmul, bdyUniv_zsmul, bdyUniv_zsmul, coneUniv_zsmul, smul_sub, smul_add]
  rw [hsum]
  exact isDegenChain_sum _ _ fun f _ => isDegenChain_zsmul _ (hdelta f)

/-- Universal error chain `T_univ n = (∑ π, sign π • delta(permMap π ∘ θ_n)) - delta(id_n)`. -/
private noncomputable def T_univ (n : ℕ) : UnivChain n n :=
  (∑ π : Equiv.Perm (Fin n), (Equiv.Perm.sign π : ℤ) •
    deltaUniv ((permMap π).comp (thetaCube n))) - deltaUniv (CubeMap.id n)

private lemma evalUniv_T_univ {R : Type*} [CommRing R] {S : Type*} [Ring S] [Algebra R S]
    (n : ℕ) (w : CubicalBar R S n) :
    evalUniv R S (T_univ n) w = psiMap R S n (phiMap R S n w) - w := by
  rw [T_univ, evalUniv_sub, evalUniv_sum, evalUniv_delta, pullback_id, psiMap_comp_phiMap]
  congr 1
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [evalUniv_zsmul, evalUniv_delta]

private lemma T_univ_zero : T_univ 0 = 0 := by
  unfold T_univ
  have h1 : (∑ π : Equiv.Perm (Fin 0), (Equiv.Perm.sign π : ℤ) •
      deltaUniv ((permMap π).comp (thetaCube 0))) =
      deltaUniv ((permMap (1 : Equiv.Perm (Fin 0))).comp (thetaCube 0)) := by
    rw [Finset.sum_eq_single 1]
    · simp
    · intro π _ hne; exact False.elim (hne (Subsingleton.elim π 1))
    · intro h; exact False.elim (h (Finset.mem_univ _))
  rw [h1]
  have heq : (permMap (1 : Equiv.Perm (Fin 0))).comp (thetaCube 0) = CubeMap.id 0 := by
    apply Subtype.ext; funext v j; exact Fin.elim0 j
  rw [heq, sub_self]

private lemma bdyUniv_T_univ (n : ℕ) :
    IsDegenChain (bdyUniv (T_univ (n + 1)) - pushBdy (T_univ n)) := by
  -- Expand bdyUniv (T_univ (n+1)) - pushBdy (T_univ n)
  have hb_id : bdyUniv (deltaUniv (CubeMap.id (n + 1))) = pushBdy (deltaUniv (CubeMap.id n)) := by
    rw [bdyUniv_delta, pushBdy_delta]
    refine Finset.sum_congr rfl fun i _ => ?_
    have ht : (CubeMap.id (n + 1)).comp (faceInc i true) = (faceInc i true).comp (CubeMap.id n) := rfl
    have hf : (CubeMap.id (n + 1)).comp (faceInc i false) = (faceInc i false).comp (CubeMap.id n) := rfl
    rw [ht, hf]
  have hlin_bdy : ∀ (s : Finset (Equiv.Perm (Fin (n + 1))))
      (g : Equiv.Perm (Fin (n + 1)) → UnivChain (n + 1) (n + 1)),
      bdyUniv (∑ π ∈ s, g π) = ∑ π ∈ s, bdyUniv (g π) := by
    intro s g; classical
    induction s using Finset.induction_on with
    | empty => simp [bdyUniv]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, bdyUniv_add, ih]
  have hlin_push : ∀ (s : Finset (Equiv.Perm (Fin n)))
      (g : Equiv.Perm (Fin n) → UnivChain n n),
      pushBdy (∑ π ∈ s, g π) = ∑ π ∈ s, pushBdy (g π) := by
    intro s g; classical
    induction s using Finset.induction_on with
    | empty => simp [pushBdy]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, pushBdy_add, ih]
  unfold T_univ
  rw [bdyUniv_sub, pushBdy_sub, hb_id]
  have hcancel_id : ∀ (A B C : UnivChain n (n + 1)), (A - C) - (B - C) = A - B := fun _ _ _ => by abel
  rw [hcancel_id, hlin_bdy, hlin_push]
  simp only [bdyUniv_zsmul, bdyUniv_delta, pushBdy_zsmul, pushBdy_delta, Finset.smul_sum]
  -- Swap sum over π and sum over i on the LHS
  rw [Finset.sum_comm]
  -- Split LHS into true part (∑ i) and false part (- ∑ i)
  have hsplit_lhs :
      (∑ i : Fin (n + 1), ∑ π : Equiv.Perm (Fin (n + 1)),
        (Equiv.Perm.sign π : ℤ) • ((-1 : ℤ) ^ i.val) •
          (deltaUniv (((permMap π).comp (thetaCube (n + 1))).comp (faceInc i true)) -
            deltaUniv (((permMap π).comp (thetaCube (n + 1))).comp (faceInc i false)))) =
      (∑ i : Fin (n + 1), ∑ π : Equiv.Perm (Fin (n + 1)),
        (Equiv.Perm.sign π : ℤ) • ((-1 : ℤ) ^ i.val) •
          deltaUniv (((permMap π).comp (thetaCube (n + 1))).comp (faceInc i true))) -
      (∑ i : Fin (n + 1), ∑ π : Equiv.Perm (Fin (n + 1)),
        (Equiv.Perm.sign π : ℤ) • ((-1 : ℤ) ^ i.val) •
          deltaUniv (((permMap π).comp (thetaCube (n + 1))).comp (faceInc i false))) := by
    simp only [smul_sub, Finset.sum_sub_distrib]
  have hsplit_rhs :
      (∑ τ : Equiv.Perm (Fin n), ∑ j : Fin (n + 1),
        (Equiv.Perm.sign τ : ℤ) • ((-1 : ℤ) ^ j.val) •
          (deltaUniv ((faceInc j true).comp ((permMap τ).comp (thetaCube n))) -
            deltaUniv ((faceInc j false).comp ((permMap τ).comp (thetaCube n))))) =
      (∑ j : Fin (n + 1), ∑ τ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign τ : ℤ) • ((-1 : ℤ) ^ j.val) •
          deltaUniv ((faceInc j true).comp ((permMap τ).comp (thetaCube n)))) -
      (∑ j : Fin (n + 1), ∑ τ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign τ : ℤ) • ((-1 : ℤ) ^ j.val) •
          deltaUniv ((faceInc j false).comp ((permMap τ).comp (thetaCube n)))) := by
    rw [Finset.sum_comm]; simp only [smul_sub, Finset.sum_sub_distrib]
  rw [hsplit_lhs, hsplit_rhs]
  -- 1. True part: i = 0 matches RHS true part; i = k.succ cancels to 0!
  have htrue :
      (∑ i : Fin (n + 1), ∑ π : Equiv.Perm (Fin (n + 1)),
        (Equiv.Perm.sign π : ℤ) • ((-1 : ℤ) ^ i.val) •
          deltaUniv (((permMap π).comp (thetaCube (n + 1))).comp (faceInc i true))) =
      (∑ j : Fin (n + 1), ∑ τ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign τ : ℤ) • ((-1 : ℤ) ^ j.val) •
          deltaUniv ((faceInc j true).comp ((permMap τ).comp (thetaCube n)))) := by
    rw [fin_sum_univ_succ]
    have hsucc_zero : ∑ k : Fin n, ∑ π : Equiv.Perm (Fin (n + 1)),
        (Equiv.Perm.sign π : ℤ) • ((-1 : ℤ) ^ k.succ.val) •
          deltaUniv (((permMap π).comp (thetaCube (n + 1))).comp (faceInc k.succ true)) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      let s := Equiv.swap k.castSucc k.succ
      refine sum_sign_smul_eq_zero_of_swap s (Equiv.Perm.sign_swap (ne_of_lt Fin.castSucc_lt_succ))
        (Equiv.swap_mul_self _ _) _ fun π => ?_
      congr 1; congr 1
      apply Subtype.ext; funext v a
      simp only [CubeMap.comp, permMap, thetaCube, faceInc, Function.comp_apply]
      have hmul : (π * s).symm a = s.symm (π.symm a) := by rfl
      rw [hmul]
      -- Wait: (π * s)⁻¹ a = s⁻¹ (π⁻¹ a) = s (π⁻¹ a)!
      -- And thetaCube (n+1) (faceInc k.succ true v) takes the SAME value at k.castSucc and k.succ!
      have hθ_eq : ∀ b : Fin (n + 1),
          (thetaCube (n + 1)).1 ((faceInc k.succ true).1 v) (s.symm b) =
            (thetaCube (n + 1)).1 ((faceInc k.succ true).1 v) b := by
        intro b
        have hss : s.symm = s := Equiv.symm_swap _ _
        rw [hss]
        by_cases hb1 : b = k.castSucc
        · subst hb1; rw [Equiv.swap_apply_left]
          simp only [thetaCube, faceInc]
          congr 1; apply propext; constructor
          · intro h c hc; exact h c (le_trans hc (le_of_lt Fin.castSucc_lt_succ))
          · intro h c hc
            by_cases hck : c = k.succ
            · subst hck; rw [dif_pos rfl]
            · exact h c (by rw [Fin.le_iff_val_le_val] at hc ⊢; have : c.val ≠ k.val + 1 := fun e => hck (Fin.ext e); simp at hc ⊢; omega)
        · by_cases hb2 : b = k.succ
          · subst hb2; rw [Equiv.swap_apply_right]
            simp only [thetaCube, faceInc]
            congr 1; apply propext; constructor
            · intro h c hc
              by_cases hck : c = k.succ
              · subst hck; rw [dif_pos rfl]
              · exact h c (by rw [Fin.le_iff_val_le_val] at hc ⊢; have : c.val ≠ k.val + 1 := fun e => hck (Fin.ext e); simp at hc ⊢; omega)
            · intro h c hc; exact h c (le_trans hc (le_of_lt Fin.castSucc_lt_succ))
          · rw [Equiv.swap_apply_of_ne_of_ne hb1 hb2]
      exact hθ_eq (π.symm a)
    rw [hsucc_zero, add_zero]
    rw [← (permConsEquiv n).sum_comp, sum_prod_univ]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [permConsEquiv, Equiv.coe_fn_mk, Fin.val_zero, pow_zero, one_zsmul, sign_permCons,
      mul_smul, smul_comm ((-1 : ℤ) ^ j.val)]
    congr 2
    apply congrArg deltaUniv
    apply Subtype.ext; funext v a
    simp only [CubeMap.comp, permMap, thetaCube, faceInc, Function.comp_apply]
    by_cases ha : a = j
    · subst a
      rw [dif_pos rfl]
      have hinv : (permCons j τ).symm j = 0 := by
        apply (permCons j τ).injective; rw [Equiv.apply_symm_apply]; rfl
      rw [hinv]
      refine decide_eq_true fun c hc => ?_
      have hc0 : c = 0 := le_antisymm hc (Fin.zero_le _)
      subst hc0; rw [dif_pos rfl]
    · rw [dif_neg ha]
      let r := finRemove j a ha
      have har : j.succAbove r = a := by
        unfold r finRemove; split_ifs with hlt
        · have hc : (⟨a.val, lt_of_lt_of_le hlt (Nat.le_of_lt_succ j.isLt)⟩ : Fin n).castSucc < j := hlt
          rw [Fin.succAbove_of_castSucc_lt _ _ hc]; ext; rfl
        · have hgt : j.val < a.val := lt_of_le_of_ne (not_lt.mp hlt) (fun heq => ha (Fin.ext heq.symm))
          have hle : j ≤ (⟨a.val - 1, by omega⟩ : Fin n).castSucc := by
            rw [Fin.le_iff_val_le_val]; simp; omega
          rw [Fin.succAbove_of_le_castSucc _ _ hle]; ext; simp only [Fin.val_succ]; omega
      have hinv : (permCons j τ).symm a = (τ.symm r).succ := by
        apply (permCons j τ).injective; rw [Equiv.apply_symm_apply]
        symm; change j.succAbove (τ (τ.symm r)) = a
        rw [Equiv.apply_symm_apply, har]
      rw [hinv]
      congr 1; apply propext; constructor
      · intro h c hc
        have h1 := h c.succ (Fin.succ_le_succ_iff.mpr hc)
        rw [dif_neg (Fin.succ_ne_zero c)] at h1
        have hrem : finRemove 0 c.succ (Fin.succ_ne_zero c) = c := finRemove_succAbove_eq 0 c
        rwa [hrem] at h1
      · intro h c hc
        refine Fin.cases (fun _ => by rw [dif_pos rfl]) (fun c' hc' => ?_) c hc
        rw [dif_neg (Fin.succ_ne_zero c')]
        have hrem : finRemove 0 c'.succ (Fin.succ_ne_zero c') = c' := finRemove_succAbove_eq 0 c'
        rw [hrem]; exact h c' (Fin.succ_le_succ_iff.mp hc')
  -- 2. False part: i = Fin.last n matches RHS false part; i = k.castSucc is degenerate!
  have hfalse_last :
      (∑ π : Equiv.Perm (Fin (n + 1)),
        (Equiv.Perm.sign π : ℤ) • ((-1 : ℤ) ^ (Fin.last n).val) •
          deltaUniv (((permMap π).comp (thetaCube (n + 1))).comp (faceInc (Fin.last n) false))) =
      (∑ j : Fin (n + 1), ∑ τ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign τ : ℤ) • ((-1 : ℤ) ^ j.val) •
          deltaUniv ((faceInc j false).comp ((permMap τ).comp (thetaCube n)))) := by
    rw [← (permSnocEquiv n).sum_comp, sum_prod_univ]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [permSnocEquiv, Equiv.coe_fn_mk, Fin.val_last, sign_permSnoc, smul_smul]
    have hpow : (-1 : ℤ) ^ (n - j.val) * (Equiv.Perm.sign τ : ℤ) * (-1 : ℤ) ^ n =
        (Equiv.Perm.sign τ : ℤ) * (-1 : ℤ) ^ j.val := by
      have hj : j.val ≤ n := Nat.le_of_lt_succ j.isLt
      have hsum : (n - j.val) + n = 2 * (n - j.val) + j.val := by omega
      calc
        (-1 : ℤ) ^ (n - j.val) * ↑(Equiv.Perm.sign τ) * (-1 : ℤ) ^ n
            = ↑(Equiv.Perm.sign τ) * ((-1 : ℤ) ^ (n - j.val) * (-1 : ℤ) ^ n) := by ring
        _ = ↑(Equiv.Perm.sign τ) * (-1 : ℤ) ^ (2 * (n - j.val) + j.val) := by rw [← pow_add, hsum]
        _ = ↑(Equiv.Perm.sign τ) * (-1 : ℤ) ^ j.val := by
            rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
    rw [hpow]
    congr 1
    apply congrArg deltaUniv
    apply Subtype.ext; funext v a
    simp only [CubeMap.comp, permMap, thetaCube, faceInc, Function.comp_apply]
    by_cases ha : a = j
    · subst a; rw [dif_pos rfl]
      have hinv : (permSnoc τ j).symm j = Fin.last n := by
        apply (permSnoc τ j).injective; rw [Equiv.apply_symm_apply]; simp [permSnoc]
      rw [hinv]
      refine decide_eq_false fun hall => ?_
      have := hall (Fin.last n) (le_refl _)
      rw [dif_pos rfl] at this; exact Bool.noConfusion this
    · rw [dif_neg ha]
      let r := finRemove j a ha
      have har : j.succAbove r = a := by
        unfold r finRemove; split_ifs with hlt
        · have hc : (⟨a.val, lt_of_lt_of_le hlt (Nat.le_of_lt_succ j.isLt)⟩ : Fin n).castSucc < j := hlt
          rw [Fin.succAbove_of_castSucc_lt _ _ hc]; ext; rfl
        · have hgt : j.val < a.val := lt_of_le_of_ne (not_lt.mp hlt) (fun heq => ha (Fin.ext heq.symm))
          have hle : j ≤ (⟨a.val - 1, by omega⟩ : Fin n).castSucc := by
            rw [Fin.le_iff_val_le_val]; simp; omega
          rw [Fin.succAbove_of_le_castSucc _ _ hle]; ext; simp only [Fin.val_succ]; omega
      have hinv : (permSnoc τ j).symm a = (τ.symm r).castSucc := by
        apply (permSnoc τ j).injective; rw [Equiv.apply_symm_apply]
        symm; simp only [permSnoc, Equiv.coe_fn_mk, Fin.snoc_castSucc, Equiv.apply_symm_apply, har]
      rw [hinv]
      congr 1; apply propext; constructor
      · intro h c hc
        have h1 := h c.castSucc (Fin.castSucc_le_castSucc_iff.mpr hc)
        rw [dif_neg (Fin.castSucc_lt_last c).ne] at h1
        have hrem : finRemove (Fin.last n) c.castSucc (Fin.castSucc_lt_last c).ne = c := by
          unfold finRemove; rw [dif_pos (Fin.castSucc_lt_last c)]; ext; rfl
        rwa [hrem] at h1
      · intro h c hc
        have hlt : c < Fin.last n := lt_of_le_of_lt hc (Fin.castSucc_lt_last _)
        rw [dif_neg hlt.ne]
        let c' : Fin n := ⟨c.val, by rw [Fin.lt_def] at hlt; simp at hlt; exact hlt⟩
        have hrem : finRemove (Fin.last n) c hlt.ne = c' := by
          unfold finRemove; rw [dif_pos hlt]
        rw [hrem]; exact h c' (by rw [Fin.le_iff_val_le_val]; exact hc)
  have hfs := fin_sum_univ_castSucc (fun i : Fin (n + 1) =>
    ∑ π : Equiv.Perm (Fin (n + 1)), (Equiv.Perm.sign π : ℤ) • ((-1 : ℤ) ^ i.val) •
      deltaUniv (((permMap π).comp (thetaCube (n + 1))).comp (faceInc i false)))
  rw [htrue, hfs, hfalse_last]
  have hrearr : ∀ (A B C : UnivChain n (n + 1)), (A - (B + C)) - (A - C) = -B := fun _ _ _ => by abel
  rw [hrearr]
  refine isDegenChain_neg (isDegenChain_sum _ _ fun k _ => isDegenChain_sum _ _ fun π _ =>
    isDegenChain_zsmul _ (isDegenChain_zsmul _ (isDegenChain_delta ?_)))
  cases n with
  | zero => exact Fin.elim0 k
  | succ m =>
      refine ⟨m, rfl, k, ((permMap π).comp (thetaCube (m + 2))).comp
        ((faceInc k.castSucc false).comp (faceInc k false)), ?_⟩
      apply Subtype.ext; funext v a
      simp only [CubeMap.comp, permMap, thetaCube, faceInc, projMap, Function.comp_apply]
      let j := π.symm a
      by_cases hj : k.castSucc ≤ j
      · have hf1 : ¬ ∀ c : Fin (m + 2), c ≤ j →
            (if h : c = k.castSucc then false else v (finRemove k.castSucc c h)) = true := by
          intro hall; have := hall k.castSucc hj; simp at this
        have hf2 : ¬ ∀ c : Fin (m + 2), c ≤ j →
            (if h : c = k.castSucc then false else
              if h' : finRemove k.castSucc c h = k then false
              else v (k.succAbove (finRemove k (finRemove k.castSucc c h) h'))) = true := by
          intro hall; have := hall k.castSucc hj; simp at this
        rw [decide_eq_false hf1, decide_eq_false hf2]
      · congr 1; apply propext
        refine forall_congr' fun c => imp_congr_right fun hcj => ?_
        have hc_lt : c < k.castSucc := lt_of_le_of_lt hcj (not_le.mp hj)
        have hne : c ≠ k.castSucc := ne_of_lt hc_lt
        rw [dif_neg hne, dif_neg hne]
        have hrem : finRemove k.castSucc c hne = ⟨c.val, by rw [Fin.lt_def] at hc_lt; simp at hc_lt; omega⟩ := by
          unfold finRemove; rw [dif_pos hc_lt]
        have hrem_lt : finRemove k.castSucc c hne < k := by
          rw [hrem, Fin.lt_def]; simp; rw [Fin.lt_def] at hc_lt; simp at hc_lt; exact hc_lt
        rw [dif_neg (ne_of_lt hrem_lt)]
        have hrem2 : k.succAbove (finRemove k (finRemove k.castSucc c hne) (ne_of_lt hrem_lt)) =
            finRemove k.castSucc c hne := by
          let y := finRemove k.castSucc c hne
          change k.succAbove (finRemove k y (ne_of_lt hrem_lt)) = y
          unfold finRemove; rw [dif_pos hrem_lt]
          have hc' : (⟨y.val, lt_of_lt_of_le hrem_lt (Nat.le_of_lt_succ k.isLt)⟩ : Fin m).castSucc < k := hrem_lt
          rw [Fin.succAbove_of_castSucc_lt _ _ hc']; ext; rfl
        rw [hrem2]

/-- Universal acyclic-models homotopy `K_univ n : UnivChain (n + 1) n`. -/
private noncomputable def K_univ : (n : ℕ) → UnivChain (n + 1) n
  | 0 => 0
  | n + 1 => coneUniv (T_univ (n + 1) - pushBdy (K_univ n))

private lemma K_univ_spec : ∀ n : ℕ,
    IsDegenChain (bdyUniv (K_univ (n + 1)) + pushBdy (K_univ n) - T_univ (n + 1))
  | 0 => by
      simp only [K_univ, pushBdy_zero, sub_zero, add_zero]
      have hT1 : bdyUniv (T_univ 1) = 0 := by
        have h := bdyUniv_T_univ 0
        rw [T_univ_zero, pushBdy_zero, sub_zero] at h
        funext f
        refine h f ?_
        rintro ⟨k, hk, _⟩; omega
      have hcone := bdyUniv_coneUniv (T_univ 1)
      rw [hT1] at hcone
      have hc0 : coneUniv (0 : UnivChain 0 1) = 0 := by simp [coneUniv]
      rw [hc0, add_zero] at hcone
      exact hcone
  | n + 1 => by
      let c := T_univ (n + 2) - pushBdy (K_univ (n + 1))
      have hcone := bdyUniv_coneUniv c
      have hbdy_c : IsDegenChain (bdyUniv c) := by
        have heq : bdyUniv c =
            (bdyUniv (T_univ (n + 2)) - pushBdy (T_univ (n + 1))) -
            pushBdy (bdyUniv (K_univ (n + 1)) + pushBdy (K_univ n) - T_univ (n + 1)) +
            pushBdy (pushBdy (K_univ n)) := by
          simp only [c, bdyUniv_sub, bdyUniv_pushBdy_comm, pushBdy_sub, pushBdy_add]
          abel
        have hpp : pushBdy (pushBdy (K_univ n)) = 0 := by
          -- pushBdy ∘ pushBdy = 0 because bdySq ∘ bdySq = 0 on cube faces!
          have hpp_delta : ∀ f : CubeMap (n + 1) n, pushBdy (pushBdy (deltaUniv f)) = 0 := by
            intro f
            rw [pushBdy_delta]
            have hsum : ∀ (s : Finset (Fin (n + 1))) (g : Fin (n + 1) → UnivChain (n + 1) (n + 1)),
                pushBdy (∑ i ∈ s, g i) = ∑ i ∈ s, pushBdy (g i) := by
              intro s g; classical
              induction s using Finset.induction_on with
              | empty => simp [pushBdy]
              | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, pushBdy_add, ih]
            rw [hsum]
            simp only [pushBdy_zsmul, pushBdy_sub, pushBdy_delta]
            -- Split into four double sums and pair (i, j) with i < j and i ≥ j via faceInc_comp_faceInc
            have hface : ∀ (i : Fin (n + 1)) (j : Fin (n + 2)) (ε₁ ε₂ : Bool),
                (faceInc j ε₁).comp (faceInc i ε₂) =
                  if h : i.castSucc < j then
                    (faceInc i.castSucc ε₂).comp (faceInc ⟨j.val - 1, by have := j.isLt; omega⟩ ε₁)
                  else
                    (faceInc i.succ ε₂).comp (faceInc ⟨j.val, by have := i.isLt; rw [not_lt, Fin.le_iff_val_le_val] at h; simp at h; omega⟩ ε₁) := by
              intro i j ε₁ ε₂
              split_ifs with h
              · apply Subtype.ext; funext v a
                simp only [CubeMap.comp, faceInc, Function.comp_apply]
                by_cases ha1 : a = j
                · subst a
                  rw [dif_pos rfl, dif_neg (ne_of_gt h)]
                  have hrem : finRemove i.castSucc j (ne_of_gt h) = ⟨j.val - 1, by have := j.isLt; omega⟩ := by
                    unfold finRemove; rw [dif_neg (not_lt.mpr (le_of_lt h))]
                  rw [hrem, dif_pos rfl]
                · by_cases ha2 : a = i.castSucc
                  · subst a
                    rw [dif_neg (ne_of_lt h), dif_pos rfl]
                    have hrem : finRemove j i.castSucc (ne_of_lt h) = i := by
                      unfold finRemove; rw [dif_pos h]; ext; rfl
                    rw [hrem, dif_pos rfl]
                  · rw [dif_neg ha1, dif_neg ha2]
                    have hne1 : finRemove j a ha1 ≠ i := by
                      intro heq; unfold finRemove at heq; split_ifs at heq with hlt
                      · have hv := congrArg Fin.val heq; simp at hv; exact ha2 (Fin.ext hv)
                      · have := congrArg Fin.val heq; simp at this; rw [Fin.lt_def] at h; simp at h; omega
                    have hne2 : finRemove i.castSucc a ha2 ≠ ⟨j.val - 1, by have := j.isLt; omega⟩ := by
                      intro heq; unfold finRemove at heq; split_ifs at heq with hlt
                      · have := congrArg Fin.val heq; simp at this; rw [Fin.lt_def] at h hlt; simp at h hlt; omega
                      · have := congrArg Fin.val heq; simp at this; rw [Fin.lt_def] at h; simp at h; exact ha1 (Fin.ext (by omega))
                    rw [dif_neg hne1, dif_neg hne2]
                    congr 1; apply Fin.ext
                    have hfr : ∀ {m : ℕ} (p q : Fin (m + 1)) (hpq : q ≠ p),
                        (finRemove p q hpq).val = if q.val < p.val then q.val else q.val - 1 := by
                      intro m p q hpq; unfold finRemove; simp only [Fin.lt_def]; split_ifs <;> rfl
                    rw [hfr, hfr, hfr, hfr]
                    simp only [Fin.val_castSucc]
                    rw [Fin.lt_def] at h; simp only [Fin.val_castSucc] at h
                    have h1 : a.val ≠ j.val := fun e => ha1 (Fin.ext e)
                    have h2 : a.val ≠ i.val := fun e => ha2 (Fin.ext e)
                    split_ifs <;> omega
              · have hle : j ≤ i.castSucc := not_lt.mp h
                apply Subtype.ext; funext v a
                simp only [CubeMap.comp, faceInc, Function.comp_apply]
                have hjlt : j < i.succ := lt_of_le_of_lt hle Fin.castSucc_lt_succ
                by_cases ha1 : a = j
                · subst a
                  rw [dif_pos rfl, dif_neg (ne_of_lt hjlt)]
                  have hrem : finRemove i.succ j (ne_of_lt hjlt) = ⟨j.val, by have := i.isLt; rw [Fin.le_iff_val_le_val] at hle; simp at hle; omega⟩ := by
                    unfold finRemove; rw [dif_pos hjlt]
                  rw [hrem, dif_pos rfl]
                · by_cases ha2 : a = i.succ
                  · subst a
                    rw [dif_neg (ne_of_gt hjlt), dif_pos rfl]
                    have hrem : finRemove j i.succ (ne_of_gt hjlt) = i := by
                      unfold finRemove; rw [dif_neg (not_lt.mpr (le_of_lt hjlt))]; ext; simp
                    rw [hrem, dif_pos rfl]
                  · rw [dif_neg ha1, dif_neg ha2]
                    have hne1 : finRemove j a ha1 ≠ i := by
                      intro heq; unfold finRemove at heq; split_ifs at heq with hlt
                      · have := congrArg Fin.val heq; simp at this; rw [Fin.lt_def] at hlt; rw [Fin.le_iff_val_le_val] at hle; simp at hlt hle; omega
                      · have := congrArg Fin.val heq; simp at this; exact ha2 (Fin.ext (by simp; omega))
                    have hne2 : finRemove i.succ a ha2 ≠ ⟨j.val, by have := i.isLt; rw [Fin.le_iff_val_le_val] at hle; simp at hle; omega⟩ := by
                      intro heq; unfold finRemove at heq; split_ifs at heq with hlt
                      · have hv := congrArg Fin.val heq; simp at hv; exact ha1 (Fin.ext hv)
                      · have := congrArg Fin.val heq; simp at this; rw [not_lt, Fin.le_iff_val_le_val] at hlt; rw [Fin.le_iff_val_le_val] at hle; simp at hlt hle; omega
                    rw [dif_neg hne1, dif_neg hne2]
                    congr 1; apply Fin.ext
                    have hfr : ∀ {m : ℕ} (p q : Fin (m + 1)) (hpq : q ≠ p),
                        (finRemove p q hpq).val = if q.val < p.val then q.val else q.val - 1 := by
                      intro m p q hpq; unfold finRemove; simp only [Fin.lt_def]; split_ifs <;> rfl
                    rw [hfr, hfr, hfr, hfr]
                    simp only [Fin.val_succ]
                    rw [Fin.le_iff_val_le_val] at hle; simp only [Fin.val_castSucc] at hle
                    have h1 : a.val ≠ j.val := fun e => ha1 (Fin.ext e)
                    have h2 : a.val ≠ i.val + 1 := fun e => ha2 (Fin.ext e)
                    split_ifs <;> omega
            -- Using hface, for each (ε₁, ε₂) pair, the double sum is 0 by swapping (i, j) with i < j ↔ (j', i') with j' ≥ i'!
            have hdouble : ∀ (ε₁ ε₂ : Bool),
                ∑ i : Fin (n + 1), ∑ j : Fin (n + 2),
                  ((-1 : ℤ) ^ i.val) • ((-1 : ℤ) ^ j.val) •
                    deltaUniv (((faceInc j ε₁).comp (faceInc i ε₂)).comp f) +
                ∑ i : Fin (n + 1), ∑ j : Fin (n + 2),
                  ((-1 : ℤ) ^ i.val) • ((-1 : ℤ) ^ j.val) •
                    deltaUniv (((faceInc j ε₂).comp (faceInc i ε₁)).comp f) = 0 := by
              intro ε₁ ε₂
              let F : Bool → Bool → Fin (n + 1) × Fin (n + 2) → UnivChain (n + 1) (n + 2) :=
                fun e₁ e₂ p => ((-1 : ℤ) ^ p.1.val) • ((-1 : ℤ) ^ p.2.val) •
                  deltaUniv (((faceInc p.2 e₁).comp (faceInc p.1 e₂)).comp f)
              have hprod : ∀ e₁ e₂,
                  ∑ i : Fin (n + 1), ∑ j : Fin (n + 2),
                    ((-1 : ℤ) ^ i.val) • ((-1 : ℤ) ^ j.val) •
                      deltaUniv (((faceInc j e₁).comp (faceInc i e₂)).comp f) =
                  ∑ p : Fin (n + 1) × Fin (n + 2), F e₁ e₂ p :=
                fun e₁ e₂ => (sum_prod_univ (F e₁ e₂)).symm
              rw [hprod ε₁ ε₂, hprod ε₂ ε₁]
              -- Bijection σ on Fin (n+1) × Fin (n+2) swapping the i < j and j ≤ i halves!
              let σ : Fin (n + 1) × Fin (n + 2) → Fin (n + 1) × Fin (n + 2) := fun p =>
                if h : p.1.castSucc < p.2 then
                  (⟨p.2.val - 1, by have := p.2.isLt; omega⟩, p.1.castSucc)
                else
                  (⟨p.2.val, by have := p.1.isLt; rw [not_lt, Fin.le_iff_val_le_val] at h; simp at h; omega⟩, p.1.succ)
              have hσ_inv : ∀ p, σ (σ p) = p := by
                intro ⟨i, j⟩
                simp only [σ]
                split_ifs with h1 h2 h3
                · exfalso; rw [Fin.lt_def] at h1 h2; simp at h1 h2; omega
                · ext <;> simp; rw [Fin.lt_def] at h1; simp at h1; omega
                · ext <;> simp
                · exfalso; rw [not_lt, Fin.le_iff_val_le_val] at h1 h3; simp at h1 h3; omega
              have hσ_eq : ∀ p, F ε₂ ε₁ (σ p) = - F ε₁ ε₂ p := by
                intro ⟨i, j⟩
                simp only [F, σ]
                split_ifs with h
                · rw [hface i j ε₁ ε₂, dif_pos h]
                  simp only [smul_smul, ← neg_smul]
                  congr 1
                  have hj : 1 ≤ j.val := by rw [Fin.lt_def] at h; simp at h; omega
                  have hpow : (-1 : ℤ) ^ (j.val - 1) * (-1 : ℤ) ^ i.val =
                      - ((-1 : ℤ) ^ i.val * (-1 : ℤ) ^ j.val) := by
                    have : j.val = (j.val - 1) + 1 := by omega
                    conv_rhs => rw [this, pow_succ, mul_neg_one]
                    ring
                  exact hpow
                · rw [hface i j ε₁ ε₂, dif_neg h]
                  simp only [smul_smul, ← neg_smul]
                  congr 1
                  simp only [Fin.val_succ, pow_succ, mul_neg_one]
                  ring
              have hbij : ∑ p : Fin (n + 1) × Fin (n + 2), F ε₂ ε₁ p =
                  ∑ p : Fin (n + 1) × Fin (n + 2), - F ε₁ ε₂ p := by
                refine Finset.sum_bij (fun p _ => σ p) (fun _ _ => Finset.mem_univ _)
                  (fun p₁ _ p₂ _ heq => by simpa [hσ_inv] using congrArg σ heq)
                  (fun p _ => ⟨σ p, Finset.mem_univ _, hσ_inv p⟩)
                  (fun p _ => (by rw [← hσ_eq (σ p), hσ_inv p]))
              rw [hbij, ← Finset.sum_add_distrib]
              exact Finset.sum_eq_zero fun p _ => add_neg_cancel _
            -- For ε₁ = ε₂ = true (or false), F ε ε (σ p) = - F ε ε p directly on the single sum!
            have hsingle : ∀ (ε : Bool),
                ∑ i : Fin (n + 1), ∑ j : Fin (n + 2),
                  ((-1 : ℤ) ^ i.val) • ((-1 : ℤ) ^ j.val) •
                    deltaUniv (((faceInc j ε).comp (faceInc i ε)).comp f) = 0 := by
              intro ε
              have h2 := hdouble ε ε
              -- UnivChain is a function into ℤ (torsion-free!), so x + x = 0 → x = 0!
              funext g
              have hg := congrFun h2 g
              simp only [Pi.add_apply, Pi.zero_apply] at hg
              change _ = 0
              omega
            have htf := hdouble true false
            have htt := hsingle true
            have hff := hsingle false
            have hassoc : ∀ (i : Fin (n + 1)) (j : Fin (n + 2)) (ε₁ ε₂ : Bool),
                (faceInc j ε₁).comp ((faceInc i ε₂).comp f) =
                  ((faceInc j ε₁).comp (faceInc i ε₂)).comp f := fun _ _ _ _ => rfl
            simp only [hassoc, smul_sub, Finset.sum_sub_distrib, Finset.smul_sum]
            calc
              (∑ x, ∑ x_1, (-1 : ℤ) ^ x.val • (-1 : ℤ) ^ x_1.val •
                  deltaUniv (((faceInc x_1 true).comp (faceInc x true)).comp f) -
                ∑ x, ∑ x_1, (-1 : ℤ) ^ x.val • (-1 : ℤ) ^ x_1.val •
                  deltaUniv (((faceInc x_1 false).comp (faceInc x true)).comp f)) -
              (∑ x, ∑ x_1, (-1 : ℤ) ^ x.val • (-1 : ℤ) ^ x_1.val •
                  deltaUniv (((faceInc x_1 true).comp (faceInc x false)).comp f) -
                ∑ x, ∑ x_1, (-1 : ℤ) ^ x.val • (-1 : ℤ) ^ x_1.val •
                  deltaUniv (((faceInc x_1 false).comp (faceInc x false)).comp f))
                  = (∑ x, ∑ x_1, (-1 : ℤ) ^ x.val • (-1 : ℤ) ^ x_1.val •
                        deltaUniv (((faceInc x_1 true).comp (faceInc x true)).comp f)) +
                    (∑ x, ∑ x_1, (-1 : ℤ) ^ x.val • (-1 : ℤ) ^ x_1.val •
                        deltaUniv (((faceInc x_1 false).comp (faceInc x false)).comp f)) -
                    ((∑ x, ∑ x_1, (-1 : ℤ) ^ x.val • (-1 : ℤ) ^ x_1.val •
                        deltaUniv (((faceInc x_1 true).comp (faceInc x false)).comp f)) +
                     (∑ x, ∑ x_1, (-1 : ℤ) ^ x.val • (-1 : ℤ) ^ x_1.val •
                        deltaUniv (((faceInc x_1 false).comp (faceInc x true)).comp f))) := by abel
              _ = 0 + 0 - 0 := by rw [htt, hff, htf]
              _ = 0 := by simp
          have hlin : K_univ n = ∑ f : CubeMap (n + 1) n, (K_univ n f) • deltaUniv f := by
            classical
            funext g
            simp only [Finset.sum_apply, Pi.smul_apply, deltaUniv]
            rw [Finset.sum_eq_single g]
            · simp
            · intro f _ hne; simp [Ne.symm hne]
            · intro h; exact False.elim (h (Finset.mem_univ _))
          have hsum : ∀ (s : Finset (CubeMap (n + 1) n)) (g : CubeMap (n + 1) n → UnivChain (n + 1) n),
              pushBdy (pushBdy (∑ f ∈ s, g f)) = ∑ f ∈ s, pushBdy (pushBdy (g f)) := by
            intro s g; classical
            induction s using Finset.induction_on with
            | empty => simp [pushBdy]
            | insert a s ha ih =>
                rw [Finset.sum_insert ha, Finset.sum_insert ha, pushBdy_add, pushBdy_add, ih]
          conv_lhs => rw [hlin]
          rw [hsum]
          refine Finset.sum_eq_zero fun f _ => ?_
          rw [pushBdy_zsmul, pushBdy_zsmul, hpp_delta f, smul_zero]
        rw [heq, hpp, add_zero]
        exact isDegenChain_sub (bdyUniv_T_univ (n + 1)) (pushBdy_isDegenChain (K_univ_spec n))
      have hrearr : bdyUniv (K_univ (n + 2)) + pushBdy (K_univ (n + 1)) - T_univ (n + 2) =
          (bdyUniv (coneUniv c) + coneUniv (bdyUniv c) - c) - coneUniv (bdyUniv c) := by
        simp only [K_univ, c]; abel
      rw [hrearr]
      exact isDegenChain_sub hcone (coneUniv_isDegenChain hbdy_c)

end UniversalAcyclicModels

section MainIsomorphism

variable (R : Type*) [CommRing R] (S : Type*) [Ring S] [Algebra R S]
variable (M : Type*) [AddCommGroup M] [Module R M] [Module S M] [Module Sᵐᵒᵖ M]
variable [IsScalarTower R S M] [IsScalarTower R Sᵐᵒᵖ M]

/-- Helper: extracting the `pullback (projMap i)` vanishing condition from `g ∈ CubCochainSub`. -/
private lemma cubCochain_degen_zero {n : ℕ} {g : CubicalBar R S n →ₗ[R] M}
    (hg : g ∈ CubCochainSub R S M n)
    (k : ℕ) (hk : n = k + 1) (i : Fin (k + 1)) (u : CubicalBar R S k) :
    g (hk ▸ pullback R S (projMap i) u) = 0 := by
  subst hk
  have heq : pullback R S (projMap i) u = ⟨degenSqRaw R S i u, degenSqRaw_mem i u⟩ := by
    ext π; exact congrFun (pullback_projMap i u) π
  rw [heq]
  exact hg.2.2 k rfl i u (degenSqRaw_mem i u)

/-- Helper: cocycle condition on `bdySq` from `g ∈ CubCocycles`. -/
private lemma cubCocycle_bdySq {n : ℕ} {g : CubicalBar R S n →ₗ[R] M}
    (hg : g ∈ CubCocycles R S M n) (w : CubicalBar R S (n + 1)) :
    g (bdySq R S n w) = 0 :=
  hg.2 w (bdySqRaw_mem w)

/-- Cocycle map `phiCocycle : SimpCocycles R S M n →ₗ[R] CubCocycles R S M n`. -/
private noncomputable def phiCocycle (n : ℕ) :
    SimpCocycles R S M n →ₗ[R] CubCocycles R S M n where
  toFun f := ⟨f.1.comp (phiMap R S n),
    ⟨⟨fun a w hw => by
        have h1 : (⟨cubSmulLeft R S a w, hw⟩ : CubicalBar R S n) =
            ⟨cubSmulLeft R S a w, cubSmulLeft_mem a w⟩ := rfl
        rw [h1, LinearMap.comp_apply, phiMap_smulLeft, f.2.1.1]; rfl,
      fun b w hw => by
        have h1 : (⟨cubSmulRight R S b w, hw⟩ : CubicalBar R S n) =
            ⟨cubSmulRight R S b w, cubSmulRight_mem b w⟩ := rfl
        rw [h1, LinearMap.comp_apply, phiMap_smulRight, f.2.1.2.1]; rfl,
      fun k hk i w hd => by
        subst hk
        have heq : (⟨degenSqRaw R S i w, hd⟩ : CubicalBar R S (k + 1)) =
            pullback R S (projMap i) w := by
          ext π; exact (congrFun (pullback_projMap i w) π).symm
        rw [heq, LinearMap.comp_apply]
        exact phiMap_degenSq_zero f.1 (fun p u => f.2.1.2.2 k rfl p u) i w⟩,
     fun w hw => by
      have h1 : (⟨bdySqRaw R S n w, hw⟩ : CubicalBar R S n) = bdySq R S n w := rfl
      rw [h1, LinearMap.comp_apply, ← phiMap_bdySq]
      exact LinearMap.congr_fun f.2.2 (phiMap R S (n + 1) w)⟩⟩
  map_add' f₁ f₂ := by ext w; simp
  map_smul' r f := by ext w; simp

/-- Induced map on cohomology `HphiMap : HHSimplicial R S M n →ₗ[R] HHCubical R S M n`. -/
private noncomputable def HphiMap (n : ℕ) :
    HHSimplicial R S M n →ₗ[R] HHCubical R S M n :=
  Submodule.mapQ
    (Submodule.comap (SimpCocycles R S M n).subtype (SimpCoboundaries R S M n))
    (Submodule.comap (CubCocycles R S M n).subtype (CubCoboundaries R S M n))
    (phiCocycle R S M n) (by
      intro f hf
      cases n with
      | zero =>
          simp only [Submodule.mem_comap, Submodule.coe_subtype, SimpCoboundaries,
            Submodule.mem_bot] at hf
          simp only [Submodule.mem_comap, Submodule.coe_subtype, CubCoboundaries,
            Submodule.mem_bot]
          ext w; simp [phiCocycle, hf]
      | succ m =>
          simp only [Submodule.mem_comap, Submodule.coe_subtype, SimpCoboundaries,
            Submodule.mem_map] at hf
          rcases hf with ⟨h, hh, hdh⟩
          simp only [Submodule.mem_comap, Submodule.coe_subtype]
          refine ⟨h.comp (phiMap R S m),
            ⟨fun a w hw => by
                have h1 : (⟨cubSmulLeft R S a w, hw⟩ : CubicalBar R S m) =
                    ⟨cubSmulLeft R S a w, cubSmulLeft_mem a w⟩ := rfl
                rw [h1, LinearMap.comp_apply, phiMap_smulLeft, hh.1]; rfl,
              fun b w hw => by
                have h1 : (⟨cubSmulRight R S b w, hw⟩ : CubicalBar R S m) =
                    ⟨cubSmulRight R S b w, cubSmulRight_mem b w⟩ := rfl
                rw [h1, LinearMap.comp_apply, phiMap_smulRight, hh.2.1]; rfl,
              fun k hk i w hd => by
                subst hk
                have heq : (⟨degenSqRaw R S i w, hd⟩ : CubicalBar R S (k + 1)) =
                    pullback R S (projMap i) w := by
                  ext π; exact (congrFun (pullback_projMap i w) π).symm
                rw [heq, LinearMap.comp_apply]
                exact phiMap_degenSq_zero h (fun p u => hh.2.2 k rfl p u) i w⟩,
            fun w hw => by
              have h1 : (⟨bdySqRaw R S m w, hw⟩ : CubicalBar R S m) = bdySq R S m w := rfl
              rw [h1, LinearMap.comp_apply, ← phiMap_bdySq]
              change f.1 (phiMap R S (m + 1) w) = _
              rw [← hdh]; rfl⟩)

/-- Cocycle map `psiCocycle : CubCocycles R S M n →ₗ[R] SimpCocycles R S M n`
defined by `g ↦ g ∘ psiMap n ∘ normSimp n n`. -/
private noncomputable def psiCocycle (n : ℕ) :
    CubCocycles R S M n →ₗ[R] SimpCocycles R S M n where
  toFun g := ⟨(g.1.comp (psiMap R S n)).comp (normSimp R S n n),
    ⟨⟨fun a x => by
        simp only [LinearMap.comp_apply, normSimp_smulLeft, psiMap_smulLeft]
        exact g.2.1.1 a _ (cubSmulLeft_mem a _),
      fun b x => by
        simp only [LinearMap.comp_apply, normSimp_smulRight, psiMap_smulRight]
        exact g.2.1.2.1 b _ (cubSmulRight_mem b _),
      fun k hk p x => by
        subst hk
        simp only [LinearMap.comp_apply]
        rw [normSimp_insOne_eq_zero (k + 1) k p (Nat.le_of_lt_succ (Nat.lt_succ_of_lt p.isLt)) x,
          map_zero, map_zero]⟩,
     by
      change (dSimpPre R S M n) _ = 0; ext x
      simp only [dSimpPre, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
        LinearMap.zero_apply]
      rw [← normSimp_bdyTri n n x,
        ← psiMap_bdyTri g.1 (cubCochain_degen_zero R S M g.2.1)]
      exact cubCocycle_bdySq R S M g.2 _⟩⟩
  map_add' g₁ g₂ := by ext x; simp
  map_smul' r g := by ext x; simp

/-- Induced map on cohomology `HpsiMap : HHCubical R S M n →ₗ[R] HHSimplicial R S M n`. -/
private noncomputable def HpsiMap (n : ℕ) :
    HHCubical R S M n →ₗ[R] HHSimplicial R S M n :=
  Submodule.mapQ
    (Submodule.comap (CubCocycles R S M n).subtype (CubCoboundaries R S M n))
    (Submodule.comap (SimpCocycles R S M n).subtype (SimpCoboundaries R S M n))
    (psiCocycle R S M n) (by
      intro g hg
      cases n with
      | zero =>
          simp only [Submodule.mem_comap, Submodule.coe_subtype, CubCoboundaries,
            Submodule.mem_bot] at hg
          simp only [Submodule.mem_comap, Submodule.coe_subtype, SimpCoboundaries,
            Submodule.mem_bot]
          ext x; simp [psiCocycle, hg]
      | succ m =>
          simp only [Submodule.mem_comap, Submodule.coe_subtype] at hg
          rcases hg with ⟨h, hh, hdh⟩
          simp only [Submodule.mem_comap, Submodule.coe_subtype, SimpCoboundaries,
            Submodule.mem_map]
          refine ⟨(h.comp (psiMap R S m)).comp (normSimp R S (m + 1) m),
            ⟨fun a x => by
                simp only [LinearMap.comp_apply, normSimp_smulLeft, psiMap_smulLeft]
                exact hh.1 a _ (cubSmulLeft_mem a _),
              fun b x => by
                simp only [LinearMap.comp_apply, normSimp_smulRight, psiMap_smulRight]
                exact hh.2.1 b _ (cubSmulRight_mem b _),
              fun k hk p x => by
                subst hk
                simp only [LinearMap.comp_apply]
                rw [normSimp_insOne_eq_zero (k + 2) k p (by have := p.isLt; omega) x,
                  map_zero, map_zero]⟩,
            by
              ext x
              simp only [dSimpPre, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
                psiCocycle]
              rw [← normSimp_bdyTri (m + 1) m x,
                ← psiMap_bdyTri h (cubCochain_degen_zero R S M hh)]
              exact (hdh (psiMap R S (m + 1) (normSimp R S (m + 1) (m + 1) x))
                (bdySqRaw_mem _)).symm⟩)

private lemma HpsiMap_comp_HphiMap (n : ℕ) :
    (HpsiMap R S M n).comp (HphiMap R S M n) = LinearMap.id := by
  apply LinearMap.ext; intro q
  refine Submodule.Quotient.induction_on _ q fun ⟨f, hf⟩ => ?_
  simp only [LinearMap.comp_apply, LinearMap.id_apply, HphiMap, HpsiMap, Submodule.mapQ_apply]
  congr 1; apply Subtype.ext; ext x
  simp only [psiCocycle, phiCocycle, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply]
  have hphi_psi : ∀ y : BarMod R S n, f (phiMap R S n (psiMap R S n y)) = f y := by
    intro y
    simp only [phiMap, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_zsmul]
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
    · rw [psiMap_one]; simp
    · intro τ _ hne
      obtain ⟨k, hk, p, u, hu⟩ := psiMap_ne_one_degen y τ hne
      rw [hu, hf.1.2.2 k hk p u, smul_zero]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  rw [hphi_psi]
  exact normSimp_cocycle_eq f
    (fun y => LinearMap.congr_fun hf.2 y)
    (fun k hk p u => hf.1.2.2 k hk p u) n x

private lemma HphiMap_comp_HpsiMap (n : ℕ) :
    (HphiMap R S M n).comp (HpsiMap R S M n) = LinearMap.id := by
  apply LinearMap.ext; intro q
  refine Submodule.Quotient.induction_on _ q fun ⟨g, hg⟩ => ?_
  simp only [LinearMap.comp_apply, LinearMap.id_apply, HphiMap, HpsiMap, Submodule.mapQ_apply]
  rw [Submodule.Quotient.eq]
  simp only [Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_sub]
  cases n with
  | zero =>
      simp only [CubCoboundaries, Submodule.mem_bot]
      ext w
      simp only [LinearMap.sub_apply, LinearMap.zero_apply, phiCocycle, psiCocycle,
        LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply]
      have h1 : g (psiMap R S 0 (normSimp R S 0 0 (phiMap R S 0 w))) =
          g (psiMap R S 0 (phiMap R S 0 w)) := by
        have hsub := normSimp_homotopy_zero 0 (phiMap R S 0 w)
        have hzero : g (psiMap R S 0 (phiMap R S 0 w - normSimp R S 0 0 (phiMap R S 0 w))) = 0 := by
          rw [hsub, ← psiMap_bdyTri g (cubCochain_degen_zero R S M hg.1)]
          exact cubCocycle_bdySq R S M hg _
        rw [map_sub, map_sub, sub_eq_zero] at hzero
        exact hzero.symm
      rw [h1]
      have hT0 : psiMap R S 0 (phiMap R S 0 w) - w = 0 := by
        rw [← evalUniv_T_univ 0 w, T_univ_zero, evalUniv_zero]
      rw [sub_eq_zero.mp hT0, sub_self]
  | succ m =>
      -- Combine the two chain homotopies HSimp (m+1) and K_univ m, and precompose with normProj m!
      let h₁ : CubicalBar R S m →ₗ[R] M :=
        - (((g.comp (psiMap R S (m + 1))).comp (HSimp R S (m + 1) m)).comp (phiMap R S m))
      let h₂ : CubicalBar R S m →ₗ[R] M := g.comp (evalUniv R S (K_univ m))
      let h : CubicalBar R S m →ₗ[R] M := (h₁ + h₂).comp (normProj R S m)
      have hh_mem : h ∈ CubCochainSub R S M m := by
        refine ⟨fun a w hw => ?_, fun b w hw => ?_, fun k hk i w hd => ?_⟩
        · have h0 : (⟨cubSmulLeft R S a w, hw⟩ : CubicalBar R S m) =
              ⟨cubSmulLeft R S a w, cubSmulLeft_mem a w⟩ := rfl
          rw [h0, LinearMap.comp_apply, normProj_smulLeft]
          simp only [h, h₁, h₂, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.comp_apply,
            phiMap_smulLeft, HSimp_smulLeft, psiMap_smulLeft, evalUniv_smulLeft,
            hg.1.1 a _ (cubSmulLeft_mem a _), smul_add, smul_neg]
        · have h0 : (⟨cubSmulRight R S b w, hw⟩ : CubicalBar R S m) =
              ⟨cubSmulRight R S b w, cubSmulRight_mem b w⟩ := rfl
          rw [h0, LinearMap.comp_apply, normProj_smulRight]
          simp only [h, h₁, h₂, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.comp_apply,
            phiMap_smulRight, HSimp_smulRight, psiMap_smulRight, evalUniv_smulRight,
            hg.1.2.1 b _ (cubSmulRight_mem b _), smul_add, smul_neg]
        · subst hk
          have heq : (⟨degenSqRaw R S i w, hd⟩ : CubicalBar R S (k + 1)) =
              pullback R S (projMap i) w := by
            ext π; exact (congrFun (pullback_projMap i w) π).symm
          rw [heq, LinearMap.comp_apply, normProj_degenSq_zero, map_zero]
      refine ⟨h, hh_mem, fun w hw => ?_⟩
      have hbdy_eq : (⟨bdySqRaw R S m w, hw⟩ : CubicalBar R S m) = bdySq R S m w := rfl
      rw [hbdy_eq]
      let δ : CubicalBar R S (m + 1) →ₗ[R] M :=
        (phiCocycle R S M (m + 1) (psiCocycle R S M (m + 1) ⟨g, hg⟩)).1 - g
      have hδ_degen : ∀ (k : ℕ) (hk : m + 1 = k + 1) (i : Fin (k + 1)) (u : CubicalBar R S k),
          δ (hk ▸ pullback R S (projMap i) u) = 0 := by
        intro k hk i u
        simp only [δ, LinearMap.sub_apply]
        rw [cubCochain_degen_zero R S M (phiCocycle R S M (m + 1) (psiCocycle R S M (m + 1) ⟨g, hg⟩)).2.1 k hk i u,
          cubCochain_degen_zero R S M hg.1 k hk i u, sub_self]
      have hδ_raw : ∀ u : CubicalBar R S (m + 1), δ u = (h₁ + h₂) (bdySq R S m u) := by
        intro u
        simp only [δ, phiCocycle, psiCocycle, LinearMap.sub_apply, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.comp_apply]
        have hpart1 : g (psiMap R S (m + 1) (normSimp R S (m + 1) (m + 1) (phiMap R S (m + 1) u))) -
            g (psiMap R S (m + 1) (phiMap R S (m + 1) u)) = h₁ (bdySq R S m u) := by
          have hs := normSimp_homotopy_succ (m + 1) m (phiMap R S (m + 1) u)
          have h1 : g (psiMap R S (m + 1) (phiMap R S (m + 1) u)) -
              g (psiMap R S (m + 1) (normSimp R S (m + 1) (m + 1) (phiMap R S (m + 1) u))) =
              g (psiMap R S (m + 1) (HSimp R S (m + 1) m (phiMap R S m (bdySq R S m u)))) := by
            rw [← map_sub, ← map_sub, hs, map_add, map_add,
              ← psiMap_bdyTri g (cubCochain_degen_zero R S M hg.1),
              cubCocycle_bdySq R S M hg, zero_add, phiMap_bdySq]
          simp only [h₁, LinearMap.neg_apply, LinearMap.comp_apply]
          rw [← h1]; abel
        have hpart2 : g (psiMap R S (m + 1) (phiMap R S (m + 1) u)) - g u = h₂ (bdySq R S m u) := by
          rw [← map_sub, ← evalUniv_T_univ (m + 1) u]
          have hK := evalUniv_isDegenChain_zero g (cubCochain_degen_zero R S M hg.1)
            (bdyUniv (K_univ (m + 1)) + pushBdy (K_univ m) - T_univ (m + 1)) (K_univ_spec m) u
          rw [evalUniv_sub, evalUniv_add, evalUniv_bdyUniv, evalUniv_pushBdy, map_sub, map_add,
            cubCocycle_bdySq R S M hg, zero_add, sub_eq_zero] at hK
          exact hK.symm
        calc
          g (psiMap R S (m + 1) (normSimp R S (m + 1) (m + 1) (phiMap R S (m + 1) u))) - g u
              = (g (psiMap R S (m + 1) (normSimp R S (m + 1) (m + 1) (phiMap R S (m + 1) u))) -
                  g (psiMap R S (m + 1) (phiMap R S (m + 1) u))) +
                (g (psiMap R S (m + 1) (phiMap R S (m + 1) u)) - g u) := by abel
          _ = h₁ (bdySq R S m u) + h₂ (bdySq R S m u) := by rw [hpart1, hpart2]
          _ = (h₁ + h₂) (bdySq R S m u) := rfl
      change δ w = h (bdySq R S m w)
      rw [← normProj_eval_eq δ hδ_degen w, hδ_raw (normProj R S (m + 1) w), bdySq_normProj]
      rfl

/-- Explicit `R`-linear isomorphism `HHCubical R S M n ≃ₗ[R] HHSimplicial R S M n`. -/
private noncomputable def HHCubicalEquivHHSimplicial (n : ℕ) :
    HHCubical R S M n ≃ₗ[R] HHSimplicial R S M n :=
  LinearEquiv.ofLinearMap (HpsiMap R S M n) (HphiMap R S M n)
    (HpsiMap_comp_HphiMap R S M n) (HphiMap_comp_HpsiMap R S M n)

end MainIsomorphism

end OMA.S_mo_435673

theorem OMA.solution : type_of% @OMA.S_mo_435673.main := by
  intro R _ S _ _ M _ _ _ _ _ _ _ n
  exact ⟨OMA.S_mo_435673.HHCubicalEquivHHSimplicial R S M n⟩
