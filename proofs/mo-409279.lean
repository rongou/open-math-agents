import OMAStatements.S_mo_409279

open OMA.S_mo_409279

/-! ### Part 0: Constructive finite-set counting and pigeonhole/bijection lemmas -/

private theorem countFinPred_cast {n : Nat} (P : Fin n → Bool) {k1 k2 : Nat}
    (hk1 : k1 ≤ n) (hk2 : k2 ≤ n) (h : k1 = k2) :
    countFinPred P k1 hk1 = countFinPred P k2 hk2 := by
  subst h; rfl

private theorem countFinPred_congr {n : Nat} (P Q : Fin n → Bool)
    (h : ∀ i : Fin n, P i = Q i) :
    ∀ (k : Nat) (hk : k ≤ n), countFinPred P k hk = countFinPred Q k hk := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    dsimp only [countFinPred]
    rw [ih (Nat.le_of_succ_le hk), h ⟨k, hk⟩]

private theorem countFinPred_mono {n : Nat} (P Q : Fin n → Bool)
    (h : ∀ i : Fin n, P i = true → Q i = true) :
    ∀ (k : Nat) (hk : k ≤ n), countFinPred P k hk ≤ countFinPred Q k hk := by
  intro k
  induction k with
  | zero => intro _; exact Nat.le_refl 0
  | succ k ih =>
    intro hk
    dsimp only [countFinPred]
    have hrec := ih (Nat.le_of_succ_le hk)
    cases hp : P ⟨k, hk⟩ with
    | false =>
      cases hq : Q ⟨k, hk⟩ with
      | false => exact hrec
      | true => exact Nat.le_trans hrec (Nat.le_succ _)
    | true =>
      have hq : Q ⟨k, hk⟩ = true := h ⟨k, hk⟩ hp
      rw [hq]
      exact Nat.add_le_add_right hrec 1

private theorem countFinPred_eq_imp {n : Nat} (P Q : Fin n → Bool)
    (h : ∀ i : Fin n, P i = true → Q i = true) :
    ∀ (k : Nat) (hk : k ≤ n),
      countFinPred P k hk = countFinPred Q k hk →
      ∀ (i : Fin n), i.val < k → P i = Q i := by
  intro k
  induction k with
  | zero => intro _ _ i hi; cases hi
  | succ k ih =>
    intro hk heq i hi
    dsimp only [countFinPred] at heq
    have hrec := countFinPred_mono P Q h k (Nat.le_of_succ_le hk)
    have hlast : (if P ⟨k, hk⟩ = true then 1 else 0) ≤ (if Q ⟨k, hk⟩ = true then 1 else 0) := by
      cases hp : P ⟨k, hk⟩ with
      | false =>
        cases hq : Q ⟨k, hk⟩ <;> decide
      | true =>
        rw [h ⟨k, hk⟩ hp]
        exact Nat.le_refl 1
    have hrec_eq : countFinPred P k (Nat.le_of_succ_le hk) =
        countFinPred Q k (Nat.le_of_succ_le hk) := by omega
    have hlast_eq : (if P ⟨k, hk⟩ = true then 1 else 0) =
        (if Q ⟨k, hk⟩ = true then 1 else 0) := by omega
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
    | inl hlt => exact ih (Nat.le_of_succ_le hk) hrec_eq i hlt
    | inr hki =>
      have hik : i = ⟨k, hk⟩ := Fin.ext hki
      subst hik
      cases hp : P ⟨k, hk⟩ <;> cases hq : Q ⟨k, hk⟩
      · rfl
      · rw [hp, hq] at hlast_eq; cases hlast_eq
      · rw [hp, hq] at hlast_eq; cases hlast_eq
      · rfl

private theorem countFinPred_le_k {n : Nat} (P : Fin n → Bool) :
    ∀ (k : Nat) (hk : k ≤ n), countFinPred P k hk ≤ k := by
  intro k
  induction k with
  | zero => intro _; exact Nat.le_refl 0
  | succ k ih =>
    intro hk
    dsimp only [countFinPred]
    have hrec := ih (Nat.le_of_succ_le hk)
    cases P ⟨k, hk⟩ <;> simp <;> omega

private theorem countFinPred_step_le {n : Nat} (P : Fin n → Bool) {a b : Nat}
    (hab : a ≤ b) (hb : b ≤ n) :
    countFinPred P a (Nat.le_trans hab hb) ≤ countFinPred P b hb := by
  induction b with
  | zero =>
    have ha : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha; exact Nat.le_refl 0
  | succ b ih =>
    cases Nat.lt_or_eq_of_le hab with
    | inl hlt =>
      have hle : a ≤ b := Nat.le_of_lt_succ hlt
      have h1 := ih hle (Nat.le_of_succ_le hb)
      dsimp only [countFinPred]
      cases P ⟨b, hb⟩ <;> simp <;> omega
    | inr heq =>
      subst heq; exact Nat.le_refl _

private theorem countFinPred_lt_of_true {n : Nat} (P : Fin n → Bool)
    {i : Fin n} (hi : P i = true) {k : Nat} (hik : i.val < k) (hk : k ≤ n) :
    countFinPred P i.val (Nat.le_of_lt i.isLt) < countFinPred P k hk := by
  have h1 : countFinPred P (i.val + 1) (Nat.le_trans hik hk) =
      countFinPred P i.val (Nat.le_of_lt i.isLt) + 1 := by
    dsimp only [countFinPred]
    have heq : (⟨i.val, Nat.le_trans hik hk⟩ : Fin n) = i := Fin.ext rfl
    rw [heq, hi]
    rfl
  have h2 : countFinPred P (i.val + 1) (Nat.le_trans hik hk) ≤ countFinPred P k hk :=
    countFinPred_step_le P hik hk
  rw [h1] at h2
  exact h2

private theorem countFinPred_singleton {n : Nat} (P : Fin n → Bool) (i0 : Fin n)
    (h : ∀ i : Fin n, P i = true ↔ i = i0) :
    ∀ (k : Nat) (hk : k ≤ n),
      countFinPred P k hk = if i0.val < k then 1 else 0 := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    dsimp only [countFinPred]
    rw [ih (Nat.le_of_succ_le hk)]
    cases hp : P ⟨k, hk⟩ with
    | true =>
      have heq : (⟨k, hk⟩ : Fin n) = i0 := (h ⟨k, hk⟩).mp hp
      have hval : i0.val = k := congrArg Fin.val heq.symm
      rw [hval, if_neg (Nat.lt_irrefl k), if_pos (Nat.lt_succ_self k)]
      rfl
    | false =>
      have hne : (⟨k, hk⟩ : Fin n) ≠ i0 := fun heq => by
        have ht := (h ⟨k, hk⟩).mpr heq
        rw [hp] at ht; cases ht
      have hval : i0.val ≠ k := fun hv => hne (Fin.ext hv.symm)
      cases Decidable.em (i0.val < k) with
      | inl hlt =>
        rw [if_pos hlt, if_pos (Nat.lt_succ_of_lt hlt)]
        rfl
      | inr hge =>
        have hge' : ¬ (i0.val < k + 1) := by omega
        rw [if_neg hge, if_neg hge']
        rfl

/-- Linear search finding the unique index `i < k` with `P i = true` and prefix count `r`. -/
private def findNth {n : Nat} (P : Fin n → Bool) :
    (k : Nat) → (hk : k ≤ n) → (r : Nat) → r < countFinPred P k hk →
    { i : Fin n // i.val < k ∧ P i = true ∧ countFinPred P i.val (Nat.le_of_lt i.isLt) = r }
  | 0, _, _, hr => nomatch hr
  | k + 1, hk, r, hr =>
    if hlt : r < countFinPred P k (Nat.le_of_succ_le hk) then
      let res := findNth P k (Nat.le_of_succ_le hk) r hlt
      ⟨res.val, Nat.lt_succ_of_lt res.property.1, res.property.2.1, res.property.2.2⟩
    else
      ⟨⟨k, hk⟩, Nat.lt_succ_self k,
        by
          dsimp only [countFinPred] at hr
          cases hp : P ⟨k, hk⟩ with
          | true => rfl
          | false => rw [hp] at hr; simp at hr; omega,
        by
          dsimp only [countFinPred] at hr
          cases hp : P ⟨k, hk⟩ with
          | true => rw [hp] at hr; simp at hr; change countFinPred P k (Nat.le_of_succ_le hk) = r; omega
          | false => rw [hp] at hr; simp at hr; omega⟩

/-- Constructive bijection `{ i : Fin n // P i = true } ≃ Fin (countFinPred P n)`. -/
private def finPredEquiv {n : Nat} (P : Fin n → Bool) :
    Equiv { i : Fin n // P i = true } (Fin (countFinPred P n (Nat.le_refl n))) where
  toFun x := ⟨countFinPred P x.val.val (Nat.le_of_lt x.val.isLt),
    countFinPred_lt_of_true P x.property x.val.isLt (Nat.le_refl n)⟩
  invFun r :=
    let res := findNth P n (Nat.le_refl n) r.val r.isLt
    ⟨res.val, res.property.2.1⟩
  left_inv x := by
    apply Subtype.ext
    let r : Fin (countFinPred P n (Nat.le_refl n)) :=
      ⟨countFinPred P x.val.val (Nat.le_of_lt x.val.isLt),
        countFinPred_lt_of_true P x.property x.val.isLt (Nat.le_refl n)⟩
    let res := findNth P n (Nat.le_refl n) r.val r.isLt
    change res.val = x.val
    have hc : countFinPred P res.val.val (Nat.le_of_lt res.val.isLt) =
        countFinPred P x.val.val (Nat.le_of_lt x.val.isLt) := res.property.2.2
    cases Nat.lt_trichotomy res.val.val x.val.val with
    | inl hlt =>
      have hst := countFinPred_lt_of_true P res.property.2.1 hlt (Nat.le_of_lt x.val.isLt)
      omega
    | inr hge =>
      cases hge with
      | inl heq => exact Fin.ext heq
      | inr hgt =>
        have hst := countFinPred_lt_of_true P x.property hgt (Nat.le_of_lt res.val.isLt)
        omega
  right_inv r := by
    apply Fin.ext
    exact (findNth P n (Nat.le_refl n) r.val r.isLt).property.2.2

/-- Constructive right inverse of a surjection `Fin m → Fin n` via linear scan. -/
private def findPreimage {m n : Nat} (f : Fin m → Fin n) (y : Fin n) :
    (k : Nat) → (hk : k ≤ m) → (∃ x : Fin m, x.val < k ∧ f x = y) →
    { x : Fin m // f x = y }
  | 0, _, hex =>
    False.elim (by obtain ⟨x, hx, _⟩ := hex; cases hx)
  | k + 1, hk, hex =>
    if heq : f ⟨k, hk⟩ = y then
      ⟨⟨k, hk⟩, heq⟩
    else
      findPreimage f y k (Nat.le_of_succ_le hk) (by
        obtain ⟨x, hx, hfx⟩ := hex
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hx) with
        | inl hlt => exact ⟨x, hlt, hfx⟩
        | inr hkx =>
          have : x = ⟨k, hk⟩ := Fin.ext hkx
          subst this
          exact False.elim (heq hfx))

/-- Constructive pigeonhole: an injection `Fin a → Fin b` implies `a ≤ b`. -/
private theorem le_of_inj_fin :
    ∀ {a b : Nat} (g : Fin a → Fin b), (∀ x y, g x = g y → x = y) → a ≤ b := by
  intro a
  induction a with
  | zero => intro _ _ _; exact Nat.zero_le _
  | succ a ih =>
    intro b g hg
    cases b with
    | zero => exact False.elim (Nat.not_lt_zero _ (g ⟨0, Nat.zero_lt_succ a⟩).isLt)
    | succ b =>
      let last : Fin (a + 1) := ⟨a, Nat.lt_succ_self a⟩
      let top : Fin (b + 1) := ⟨b, Nat.lt_succ_self b⟩
      let g' : Fin a → Fin b := fun x =>
        let y := g ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩
        if h : y.val < b then
          ⟨y.val, h⟩
        else
          ⟨(g last).val, by
            have hne : g ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ ≠ g last := fun heq => by
              have hx := hg _ _ heq
              have hval := congrArg Fin.val hx
              dsimp only [last] at hval
              omega
            have hyb : y.val = b := by omega
            have hlb : (g last).val ≠ b := fun hlb => hne (Fin.ext (by omega))
            omega⟩
      have hg' : ∀ x1 x2 : Fin a, g' x1 = g' x2 → x1 = x2 := by
        intro x1 x2 heq
        dsimp only [g'] at heq
        split at heq
        · split at heq
          · have hv : (g ⟨x1.val, Nat.lt_succ_of_lt x1.isLt⟩).val =
                (g ⟨x2.val, Nat.lt_succ_of_lt x2.isLt⟩).val := Fin.mk.inj heq
            have hgx := hg _ _ (Fin.ext hv)
            exact Fin.ext (Fin.mk.inj hgx)
          · have hv : (g ⟨x1.val, Nat.lt_succ_of_lt x1.isLt⟩).val = (g last).val :=
              Fin.mk.inj heq
            have hgx := hg _ _ (Fin.ext hv)
            have hval : x1.val = a := Fin.mk.inj hgx
            omega
        · split at heq
          · have hv : (g last).val = (g ⟨x2.val, Nat.lt_succ_of_lt x2.isLt⟩).val :=
              Fin.mk.inj heq
            have hgx := hg _ _ (Fin.ext hv)
            have hval : a = x2.val := Fin.mk.inj hgx
            omega
          · rename_i h1 h2
            have hlt1 := (g ⟨x1.val, Nat.lt_succ_of_lt x1.isLt⟩).isLt
            have hlt2 := (g ⟨x2.val, Nat.lt_succ_of_lt x2.isLt⟩).isLt
            have hv : (g ⟨x1.val, Nat.lt_succ_of_lt x1.isLt⟩).val =
                (g ⟨x2.val, Nat.lt_succ_of_lt x2.isLt⟩).val := by omega
            have hgx := hg _ _ (Fin.ext hv)
            exact Fin.ext (Fin.mk.inj hgx)
      exact Nat.succ_le_succ (ih g' hg')

/-- Constructive surjection bound: if `f : Fin m → Fin n` is surjective then `n ≤ m`. -/
private theorem le_of_surj_fin {m n : Nat} (f : Fin m → Fin n)
    (hf : ∀ y : Fin n, ∃ x : Fin m, f x = y) : n ≤ m := by
  let g : Fin n → Fin m := fun y =>
    (findPreimage f y m (Nat.le_refl m) (by
      obtain ⟨x, hx⟩ := hf y
      exact ⟨x, x.isLt, hx⟩)).val
  have hg : ∀ y1 y2 : Fin n, g y1 = g y2 → y1 = y2 := by
    intro y1 y2 heq
    have h1 := (findPreimage f y1 m (Nat.le_refl m) (by
      obtain ⟨x, hx⟩ := hf y1; exact ⟨x, x.isLt, hx⟩)).property
    have h2 := (findPreimage f y2 m (Nat.le_refl m) (by
      obtain ⟨x, hx⟩ := hf y2; exact ⟨x, x.isLt, hx⟩)).property
    change f (g y1) = y1 at h1
    change f (g y2) = y2 at h2
    rw [← h1, heq, h2]
  exact le_of_inj_fin g hg

/-- Decidable check whether `y` is in the image of `g : Fin n → Fin n` on `0..k-1`. -/
private def hasPreimageUpTo {m n : Nat} (g : Fin m → Fin n) (y : Fin n) :
    (k : Nat) → k ≤ m → Bool
  | 0, _ => false
  | k + 1, hk => decide (g ⟨k, hk⟩ = y) || hasPreimageUpTo g y k (Nat.le_of_succ_le hk)

private theorem hasPreimageUpTo_true_iff {m n : Nat} (g : Fin m → Fin n) (y : Fin n) :
    ∀ (k : Nat) (hk : k ≤ m),
      hasPreimageUpTo g y k hk = true ↔ ∃ x : Fin m, x.val < k ∧ g x = y := by
  intro k
  induction k with
  | zero =>
    intro _
    constructor
    · intro h; cases h
    · rintro ⟨x, hx, _⟩; cases hx
  | succ k ih =>
    intro hk
    dsimp only [hasPreimageUpTo]
    rw [Bool.or_eq_true, decide_eq_true_eq, ih (Nat.le_of_succ_le hk)]
    constructor
    · intro h
      cases h with
      | inl heq => exact ⟨⟨k, hk⟩, Nat.lt_succ_self k, heq⟩
      | inr hex =>
        obtain ⟨x, hx, hgx⟩ := hex
        exact ⟨x, Nat.lt_succ_of_lt hx, hgx⟩
    · rintro ⟨x, hx, hgx⟩
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hx) with
      | inl hlt => exact Or.inr ⟨x, hlt, hgx⟩
      | inr hkx =>
        have : x = ⟨k, hk⟩ := Fin.ext hkx
        subst this
        exact Or.inl hgx

/-- Constructive endomorphism lemma: an injection `Fin n → Fin n` is surjective. -/
private theorem surj_of_inj_fin {n : Nat} (g : Fin n → Fin n)
    (hg : ∀ x y : Fin n, g x = g y → x = y) :
    ∀ y : Fin n, ∃ x : Fin n, g x = y := by
  intro y0
  cases h : hasPreimageUpTo g y0 n (Nat.le_refl n) with
  | true =>
    obtain ⟨x, _, hgx⟩ := (hasPreimageUpTo_true_iff g y0 n (Nat.le_refl n)).mp h
    exact ⟨x, hgx⟩
  | false =>
    cases n with
    | zero => exact False.elim (Nat.not_lt_zero _ y0.isLt)
    | succ n =>
      have hmiss : ∀ x : Fin (n + 1), g x ≠ y0 := fun x hx => by
        have ht := (hasPreimageUpTo_true_iff g y0 (n + 1) (Nat.le_refl (n + 1))).mpr
          ⟨x, x.isLt, hx⟩
        rw [h] at ht; cases ht
      let g' : Fin (n + 1) → Fin n := fun x =>
        if hlt : (g x).val < y0.val then
          ⟨(g x).val, by omega⟩
        else
          ⟨(g x).val - 1, by
            have hne : (g x).val ≠ y0.val := fun hv => hmiss x (Fin.ext hv)
            omega⟩
      have hg' : ∀ x1 x2 : Fin (n + 1), g' x1 = g' x2 → x1 = x2 := by
        intro x1 x2 heq
        dsimp only [g'] at heq
        have hne1 : (g x1).val ≠ y0.val := fun hv => hmiss x1 (Fin.ext hv)
        have hne2 : (g x2).val ≠ y0.val := fun hv => hmiss x2 (Fin.ext hv)
        split at heq <;> split at heq
        · exact hg x1 x2 (Fin.ext (Fin.mk.inj heq))
        · have hv : (g x1).val = (g x2).val - 1 := Fin.mk.inj heq
          omega
        · have hv : (g x1).val - 1 = (g x2).val := Fin.mk.inj heq
          omega
        · have hv : (g x1).val - 1 = (g x2).val - 1 := Fin.mk.inj heq
          exact hg x1 x2 (Fin.ext (by omega))
      have hle := le_of_inj_fin g' hg'
      omega

/-- Constructive endomorphism lemma: a surjection `Fin n → Fin n` is injective. -/
private theorem inj_of_surj_fin {n : Nat} (f : Fin n → Fin n)
    (hf : ∀ y : Fin n, ∃ x : Fin n, f x = y) :
    ∀ x1 x2 : Fin n, f x1 = f x2 → x1 = x2 := by
  let g : Fin n → Fin n := fun y =>
    (findPreimage f y n (Nat.le_refl n) (by
      obtain ⟨x, hx⟩ := hf y; exact ⟨x, x.isLt, hx⟩)).val
  have hfg : ∀ y : Fin n, f (g y) = y := fun y =>
    (findPreimage f y n (Nat.le_refl n) (by
      obtain ⟨x, hx⟩ := hf y; exact ⟨x, x.isLt, hx⟩)).property
  have hg_inj : ∀ y1 y2 : Fin n, g y1 = g y2 → y1 = y2 := fun y1 y2 heq => by
    rw [← hfg y1, heq, hfg y2]
  have hg_surj := surj_of_inj_fin g hg_inj
  intro x1 x2 heq
  obtain ⟨y1, hy1⟩ := hg_surj x1
  obtain ⟨y2, hy2⟩ := hg_surj x2
  have hy : y1 = y2 := by
    rw [← hfg y1, hy1, heq, ← hy2, hfg y2]
  rw [← hy1, ← hy2, hy]

/-- Constructive bijection `Fin a × Fin b ≃ Fin (a * b)`. -/
private def finProdEquiv (a b : Nat) : Equiv (Fin a × Fin b) (Fin (a * b)) where
  toFun p := ⟨p.1.val * b + p.2.val, by
    have h1 : p.1.val + 1 ≤ a := p.1.isLt
    have h2 : (p.1.val + 1) * b ≤ a * b := Nat.mul_le_mul_right b h1
    rw [Nat.add_mul, Nat.one_mul] at h2
    omega⟩
  invFun k :=
    have hb : 0 < b := by
      cases b with
      | zero => rw [Nat.mul_zero] at k; exact False.elim (Nat.not_lt_zero _ k.isLt)
      | succ b' => exact Nat.zero_lt_succ b'
    (⟨k.val / b, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.isLt (Nat.mul_comm a b))⟩,
     ⟨k.val % b, Nat.mod_lt k.val hb⟩)
  left_inv p := by
    have hb : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le _) p.2.isLt
    apply Prod.ext
    · apply Fin.ext
      dsimp only
      rw [Nat.mul_comm p.1.val b, Nat.mul_add_div hb, Nat.div_eq_of_lt p.2.isLt, Nat.add_zero]
    · apply Fin.ext
      dsimp only
      rw [Nat.mul_comm p.1.val b, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
  right_inv k := by
    apply Fin.ext
    dsimp only
    rw [Nat.mul_comm, Nat.div_add_mod]

/-! ### Part 1: Subgroup cardinality and the squeezing theorem `I_n = D_n = H_n` -/

private def subgrpEquivFin (G : FinGroup) (H : Subgrp G) :
    Equiv { x : G.Carrier // H.mem x = true } (Fin (subgrpCard G H)) :=
  let e1 : Equiv { x : G.Carrier // H.mem x = true }
      { i : Fin G.card // H.mem (G.toFin.invFun i) = true } :=
    { toFun := fun x => ⟨G.toFin.toFun x.val, by rw [G.toFin.left_inv]; exact x.property⟩
      invFun := fun i => ⟨G.toFin.invFun i.val, i.property⟩
      left_inv := fun x => Subtype.ext (G.toFin.left_inv x.val)
      right_inv := fun i => Subtype.ext (G.toFin.right_inv i.val) }
  Equiv.trans e1 (finPredEquiv (fun i : Fin G.card => H.mem (G.toFin.invFun i)))

private theorem subgrpCard_congr (G : FinGroup) (A B : Subgrp G)
    (h : ∀ x : G.Carrier, A.mem x = B.mem x) : subgrpCard G A = subgrpCard G B :=
  countFinPred_congr _ _ (fun i => h (G.toFin.invFun i)) G.card (Nat.le_refl G.card)

private theorem subgrpCard_mono (G : FinGroup) (A B : Subgrp G)
    (h : ∀ x : G.Carrier, A.mem x = true → B.mem x = true) :
    subgrpCard G A ≤ subgrpCard G B :=
  countFinPred_mono _ _ (fun i hi => h (G.toFin.invFun i) hi) G.card (Nat.le_refl G.card)

private theorem subgrp_eq_of_le_card (G : FinGroup) (A B : Subgrp G)
    (h : ∀ x : G.Carrier, A.mem x = true → B.mem x = true)
    (hcard : subgrpCard G A = subgrpCard G B) :
    ∀ x : G.Carrier, A.mem x = B.mem x := by
  intro x
  have hi := countFinPred_eq_imp
    (fun i : Fin G.card => A.mem (G.toFin.invFun i))
    (fun i : Fin G.card => B.mem (G.toFin.invFun i))
    (fun i hi => h (G.toFin.invFun i) hi)
    G.card (Nat.le_refl G.card) hcard (G.toFin.toFun x) (G.toFin.toFun x).isLt
  rw [G.toFin.left_inv] at hi
  exact hi

private theorem card_le_mul_of_prodCovers (G : FinGroup) (A B : Subgrp G)
    (hcov : ProdCovers G A B) :
    G.card ≤ subgrpCard G A * subgrpCard G B := by
  let eA := subgrpEquivFin G A
  let eB := subgrpEquivFin G B
  let eP := finProdEquiv (subgrpCard G A) (subgrpCard G B)
  let f : Fin (subgrpCard G A * subgrpCard G B) → Fin G.card := fun k =>
    let ab := eP.invFun k
    G.toFin.toFun (G.mul (eA.invFun ab.1).val (eB.invFun ab.2).val)
  apply le_of_surj_fin f
  intro y
  obtain ⟨a, b, ha, hb, heq⟩ := hcov (G.toFin.invFun y)
  refine ⟨eP.toFun (eA.toFun ⟨a, ha⟩, eB.toFun ⟨b, hb⟩), ?_⟩
  dsimp only [f]
  rw [eP.left_inv, eA.left_inv, eB.left_inv, ← heq, G.toFin.right_inv]

private theorem prod_mul_inj_of_prodCovers_eq (G : FinGroup) (A B : Subgrp G)
    (hcov : ProdCovers G A B)
    (hcard : subgrpCard G A * subgrpCard G B = G.card) :
    ∀ (a1 a2 : { x : G.Carrier // A.mem x = true })
      (b1 b2 : { x : G.Carrier // B.mem x = true }),
      G.mul a1.val b1.val = G.mul a2.val b2.val → a1 = a2 ∧ b1 = b2 := by
  let eA := subgrpEquivFin G A
  let eB := subgrpEquivFin G B
  let eP := finProdEquiv (subgrpCard G A) (subgrpCard G B)
  let eC : Equiv (Fin (subgrpCard G A * subgrpCard G B)) (Fin G.card) :=
    { toFun := fun k => ⟨k.val, hcard ▸ k.isLt⟩
      invFun := fun k => ⟨k.val, hcard.symm ▸ k.isLt⟩
      left_inv := fun k => Fin.ext rfl
      right_inv := fun k => Fin.ext rfl }
  let f : Fin G.card → Fin G.card := fun k =>
    let ab := eP.invFun (eC.invFun k)
    G.toFin.toFun (G.mul (eA.invFun ab.1).val (eB.invFun ab.2).val)
  have hf_surj : ∀ y : Fin G.card, ∃ x : Fin G.card, f x = y := by
    intro y
    obtain ⟨a, b, ha, hb, heq⟩ := hcov (G.toFin.invFun y)
    refine ⟨eC.toFun (eP.toFun (eA.toFun ⟨a, ha⟩, eB.toFun ⟨b, hb⟩)), ?_⟩
    dsimp only [f]
    rw [eC.left_inv, eP.left_inv, eA.left_inv, eB.left_inv, ← heq, G.toFin.right_inv]
  have hf_inj := inj_of_surj_fin f hf_surj
  intro a1 a2 b1 b2 hmul
  let k1 := eC.toFun (eP.toFun (eA.toFun a1, eB.toFun b1))
  let k2 := eC.toFun (eP.toFun (eA.toFun a2, eB.toFun b2))
  have hfk : f k1 = f k2 := by
    dsimp only [f, k1, k2]
    rw [eC.left_inv, eC.left_inv, eP.left_inv, eP.left_inv,
        eA.left_inv, eA.left_inv, eB.left_inv, eB.left_inv, hmul]
  have hk : k1 = k2 := hf_inj k1 k2 hfk
  have hp : (eA.toFun a1, eB.toFun b1) = (eA.toFun a2, eB.toFun b2) := by
    have h1 := congrArg (fun z => eP.invFun (eC.invFun z)) hk
    dsimp only [k1, k2] at h1
    rw [eC.left_inv, eC.left_inv, eP.left_inv, eP.left_inv] at h1
    exact h1
  have ha : a1 = a2 := by
    have h1 := congrArg (fun z => eA.invFun z.1) hp
    dsimp only at h1
    rw [eA.left_inv, eA.left_inv] at h1
    exact h1
  have hb : b1 = b2 := by
    have h1 := congrArg (fun z => eB.invFun z.2) hp
    dsimp only at h1
    rw [eB.left_inv, eB.left_inv] at h1
    exact h1
  exact ⟨ha, hb⟩

private theorem inter_trivial_of_prodCovers_eq (G : FinGroup) (A B : Subgrp G)
    (hcov : ProdCovers G A B)
    (hcard : subgrpCard G A * subgrpCard G B = G.card) :
    ∀ x : G.Carrier, (interSubgrp G A B).mem x = true → x = G.one := by
  intro x hx
  dsimp only [interSubgrp] at hx
  rw [Bool.and_eq_true] at hx
  have hmul : G.mul x G.one = G.mul G.one x := by rw [G.mul_one, G.one_mul]
  have hinj := prod_mul_inj_of_prodCovers_eq G A B hcov hcard
    ⟨x, hx.1⟩ ⟨G.one, A.one_mem⟩ ⟨G.one, B.one_mem⟩ ⟨x, hx.2⟩ hmul
  exact congrArg Subtype.val hinj.1

private theorem subgrpCard_trivial (G : FinGroup) (A : Subgrp G)
    (htriv : ∀ x : G.Carrier, A.mem x = true → x = G.one) :
    subgrpCard G A = 1 := by
  unfold subgrpCard
  have hsing := countFinPred_singleton
    (fun i : Fin G.card => A.mem (G.toFin.invFun i)) (G.toFin.toFun G.one)
    (fun i => by
      constructor
      · intro hi
        have hx := htriv _ hi
        have h1 := congrArg G.toFin.toFun hx
        rw [G.toFin.right_inv] at h1
        exact h1
      · intro hi
        rw [hi, G.toFin.left_inv]
        exact A.one_mem)
    G.card (Nat.le_refl G.card)
  rw [hsing, if_pos (G.toFin.toFun G.one).isLt]

private theorem squeeze_tower {p : Nat} (T : CycloDiamondTower p)
    (hsplit : SplitsInL T) (hram : TotallyRamInKInf T) (n : Nat) :
    (∀ x, (T.I n).mem x = (T.H n).mem x) ∧
    (∀ x, (T.D n).mem x = (T.H n).mem x) ∧
    subgrpCard (T.G n) (T.I n) = p ^ n ∧
    subgrpCard (T.G n) (T.D n) = p ^ n := by
  have hp_pos : 0 < p := Nat.lt_of_lt_of_le (by decide : 0 < 2) T.p_ge_two
  have hcov := card_le_mul_of_prodCovers (T.G n) (T.I n) (T.N n) (hram n)
  rw [T.G_card n, T.N_card n, Nat.pow_succ] at hcov
  have hI_ge : p ^ n ≤ subgrpCard (T.G n) (T.I n) :=
    Nat.le_of_mul_le_mul_right hcov hp_pos
  have hI_le_D : subgrpCard (T.G n) (T.I n) ≤ subgrpCard (T.G n) (T.D n) :=
    subgrpCard_mono (T.G n) (T.I n) (T.D n) (T.I_le_D n)
  have hD_le_H : subgrpCard (T.G n) (T.D n) ≤ subgrpCard (T.G n) (T.H n) :=
    subgrpCard_mono (T.G n) (T.D n) (T.H n) (hsplit n)
  have hH : subgrpCard (T.G n) (T.H n) = p ^ n := T.H_card n
  have hI_eq : subgrpCard (T.G n) (T.I n) = p ^ n := by omega
  have hD_eq : subgrpCard (T.G n) (T.D n) = p ^ n := by omega
  have hI_le_H : ∀ x, (T.I n).mem x = true → (T.H n).mem x = true :=
    fun x hx => hsplit n x (T.I_le_D n x hx)
  have hIH := subgrp_eq_of_le_card (T.G n) (T.I n) (T.H n) hI_le_H (by omega)
  have hDH := subgrp_eq_of_le_card (T.G n) (T.D n) (T.H n) (hsplit n) (by omega)
  exact ⟨hIH, hDH, hI_eq, hD_eq⟩

/-! ### Part 2: Canonical splitting bijections on finite layers and `InvLimPrimes` -/

private theorem coset_split_unique {p : Nat} (T : CycloDiamondTower p)
    (hsplit : SplitsInL T) (hram : TotallyRamInKInf T) (n : Nat) :
    (∀ g : (T.G n).Carrier,
      ∃ x : { x : (T.G n).Carrier // (T.N n).mem x = true },
        (T.D n).mem ((T.G n).mul ((T.G n).inv x.val) g) = true) ∧
    (∀ x1 x2 : { x : (T.G n).Carrier // (T.N n).mem x = true },
      (T.D n).mem ((T.G n).mul ((T.G n).inv x1.val) x2.val) = true → x1 = x2) := by
  obtain ⟨hIH, hDH, hI_eq, hD_eq⟩ := squeeze_tower T hsplit hram n
  have hcovD : ProdCovers (T.G n) (T.D n) (T.N n) := by
    intro g
    obtain ⟨a, b, ha, hb, heq⟩ := hram n g
    exact ⟨a, b, T.I_le_D n a ha, hb, heq⟩
  have hcardDN : subgrpCard (T.G n) (T.D n) * subgrpCard (T.G n) (T.N n) = (T.G n).card := by
    rw [hD_eq, T.N_card n, T.G_card n, Nat.pow_succ]
  have htriv := inter_trivial_of_prodCovers_eq (T.G n) (T.D n) (T.N n) hcovD hcardDN
  constructor
  · intro g
    -- Since D_n = H_n is normal, g = a * b = b * (b⁻¹ a b) with b⁻¹ a b ∈ D_n.
    obtain ⟨a, b, ha, hb, heq⟩ := hcovD g
    refine ⟨⟨b, hb⟩, ?_⟩
    have hconj : (T.H n).mem ((T.G n).mul ((T.G n).mul ((T.G n).inv b) a) ((T.G n).inv ((T.G n).inv b))) = true := by
      apply T.H_normal n ((T.G n).inv b) a
      rw [← hDH a]; exact ha
    have hinv_inv : (T.G n).inv ((T.G n).inv b) = b := by
      have h1 := (T.G n).mul_left_inv ((T.G n).inv b)
      have h2 : (T.G n).mul ((T.G n).mul ((T.G n).inv ((T.G n).inv b)) ((T.G n).inv b)) b =
          (T.G n).mul (T.G n).one b := congrArg (fun z => (T.G n).mul z b) h1
      rw [(T.G n).mul_assoc, (T.G n).mul_left_inv, (T.G n).mul_one, (T.G n).one_mul] at h2
      exact h2
    rw [hinv_inv, ← hDH] at hconj
    rw [heq, ← (T.G n).mul_assoc]
    exact hconj
  · intro x1 x2 hmem
    have hN : (T.N n).mem ((T.G n).mul ((T.G n).inv x1.val) x2.val) = true :=
      (T.N n).mul_mem _ _ ((T.N n).inv_mem _ x1.property) x2.property
    have hDN : (interSubgrp (T.G n) (T.D n) (T.N n)).mem
        ((T.G n).mul ((T.G n).inv x1.val) x2.val) = true := by
      dsimp only [interSubgrp]
      rw [hmem, hN]; rfl
    have hone := htriv _ hDN
    have h2 : (T.G n).mul x1.val ((T.G n).mul ((T.G n).inv x1.val) x2.val) =
        (T.G n).mul x1.val (T.G n).one := congrArg (fun z => (T.G n).mul x1.val z) hone
    rw [← (T.G n).mul_assoc, (T.G n).mul_right_inv, (T.G n).one_mul, (T.G n).mul_one] at h2
    exact Subtype.ext h2.symm

/-- Constructive search for the unique `x ∈ N_n` such that `x⁻¹ g ∈ D_n`. -/
private def findCosetRep {p : Nat} (T : CycloDiamondTower p) (n : Nat) (g : (T.G n).Carrier) :
    (k : Nat) → (hk : k ≤ (T.G n).card) →
    (∃ i : Fin (T.G n).card, i.val < k ∧
      (T.N n).mem ((T.G n).toFin.invFun i) = true ∧
      (T.D n).mem ((T.G n).mul ((T.G n).inv ((T.G n).toFin.invFun i)) g) = true) →
    { x : { x : (T.G n).Carrier // (T.N n).mem x = true } //
      (T.D n).mem ((T.G n).mul ((T.G n).inv x.val) g) = true }
  | 0, _, hex => False.elim (by obtain ⟨_, hi, _⟩ := hex; cases hi)
  | k + 1, hk, hex =>
    let cand := (T.G n).toFin.invFun ⟨k, hk⟩
    if hc : (T.N n).mem cand = true ∧ (T.D n).mem ((T.G n).mul ((T.G n).inv cand) g) = true then
      ⟨⟨cand, hc.1⟩, hc.2⟩
    else
      findCosetRep T n g k (Nat.le_of_succ_le hk) (by
        obtain ⟨i, hi, hN, hD⟩ := hex
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
        | inl hlt => exact ⟨i, hlt, hN, hD⟩
        | inr hki =>
          have : i = ⟨k, hk⟩ := Fin.ext hki
          subst this
          exact False.elim (hc ⟨hN, hD⟩))

private def layerSplitEquiv {p : Nat} (T : CycloDiamondTower p)
    (hsplit : SplitsInL T) (hram : TotallyRamInKInf T) (n : Nat) :
    Equiv { x : (T.G n).Carrier // (T.N n).mem x = true }
      (CosetSpace (T.G n) (T.D n)) where
  toFun := canonicalSplitMap (T.G n) (T.N n) (T.D n)
  invFun := Quotient.lift
    (fun g =>
      (findCosetRep T n g (T.G n).card (Nat.le_refl _) (by
        obtain ⟨x, hx⟩ := (coset_split_unique T hsplit hram n).1 g
        refine ⟨(T.G n).toFin.toFun x.val, ((T.G n).toFin.toFun x.val).isLt, ?_, ?_⟩
        · rw [(T.G n).toFin.left_inv]; exact x.property
        · rw [(T.G n).toFin.left_inv]; exact hx)).val)
    (fun g1 g2 hg => by
      let r1 := findCosetRep T n g1 (T.G n).card (Nat.le_refl _) (by
        obtain ⟨x, hx⟩ := (coset_split_unique T hsplit hram n).1 g1
        refine ⟨(T.G n).toFin.toFun x.val, ((T.G n).toFin.toFun x.val).isLt, ?_, ?_⟩
        · rw [(T.G n).toFin.left_inv]; exact x.property
        · rw [(T.G n).toFin.left_inv]; exact hx)
      let r2 := findCosetRep T n g2 (T.G n).card (Nat.le_refl _) (by
        obtain ⟨x, hx⟩ := (coset_split_unique T hsplit hram n).1 g2
        refine ⟨(T.G n).toFin.toFun x.val, ((T.G n).toFin.toFun x.val).isLt, ?_, ?_⟩
        · rw [(T.G n).toFin.left_inv]; exact x.property
        · rw [(T.G n).toFin.left_inv]; exact hx)
      change r1.val = r2.val
      apply (coset_split_unique T hsplit hram n).2 r1.val r2.val
      have h1 : (T.D n).mem ((T.G n).mul ((T.G n).inv r1.val.val) g1) = true := r1.property
      have h2 : (T.D n).mem ((T.G n).mul ((T.G n).inv r2.val.val) g2) = true := r2.property
      have h12 : (T.D n).mem ((T.G n).mul ((T.G n).inv r1.val.val) g2) = true :=
        (cosetSetoid (T.G n) (T.D n)).iseqv.trans h1 hg
      have h2s : (T.D n).mem ((T.G n).mul ((T.G n).inv g2) r2.val.val) = true :=
        (cosetSetoid (T.G n) (T.D n)).iseqv.symm h2
      exact (cosetSetoid (T.G n) (T.D n)).iseqv.trans h12 h2s)
  left_inv x := by
    let r := findCosetRep T n x.val (T.G n).card (Nat.le_refl _) (by
      obtain ⟨y, hy⟩ := (coset_split_unique T hsplit hram n).1 x.val
      refine ⟨(T.G n).toFin.toFun y.val, ((T.G n).toFin.toFun y.val).isLt, ?_, ?_⟩
      · rw [(T.G n).toFin.left_inv]; exact y.property
      · rw [(T.G n).toFin.left_inv]; exact hy)
    change r.val = x
    exact (coset_split_unique T hsplit hram n).2 r.val x r.property
  right_inv c := by
    refine Quotient.inductionOn c (fun g => ?_)
    let r := findCosetRep T n g (T.G n).card (Nat.le_refl _) (by
      obtain ⟨y, hy⟩ := (coset_split_unique T hsplit hram n).1 g
      refine ⟨(T.G n).toFin.toFun y.val, ((T.G n).toFin.toFun y.val).isLt, ?_, ?_⟩
      · rw [(T.G n).toFin.left_inv]; exact y.property
      · rw [(T.G n).toFin.left_inv]; exact hy)
    change Quotient.mk (cosetSetoid (T.G n) (T.D n)) r.val.val =
      Quotient.mk (cosetSetoid (T.G n) (T.D n)) g
    apply Quotient.sound
    exact r.property

/-- Constructive bijection `N (n+1) ≃ N n` induced by `proj n`. -/
private def projNEquiv {p : Nat} (T : CycloDiamondTower p) (n : Nat) :
    Equiv { x : (T.G (n + 1)).Carrier // (T.N (n + 1)).mem x = true }
      { x : (T.G n).Carrier // (T.N n).mem x = true } := by
  let e1 := subgrpEquivFin (T.G (n + 1)) (T.N (n + 1))
  let e2 := subgrpEquivFin (T.G n) (T.N n)
  let c1 : Equiv (Fin (subgrpCard (T.G (n + 1)) (T.N (n + 1)))) (Fin p) :=
    { toFun := fun k => ⟨k.val, Nat.lt_of_lt_of_eq k.isLt (T.N_card (n + 1))⟩
      invFun := fun k => ⟨k.val, Nat.lt_of_lt_of_eq k.isLt (T.N_card (n + 1)).symm⟩
      left_inv := fun _ => Fin.ext rfl
      right_inv := fun _ => Fin.ext rfl }
  let c2 : Equiv (Fin (subgrpCard (T.G n) (T.N n))) (Fin p) :=
    { toFun := fun k => ⟨k.val, Nat.lt_of_lt_of_eq k.isLt (T.N_card n)⟩
      invFun := fun k => ⟨k.val, Nat.lt_of_lt_of_eq k.isLt (T.N_card n).symm⟩
      left_inv := fun _ => Fin.ext rfl
      right_inv := fun _ => Fin.ext rfl }
  let a1 := Equiv.trans e1 c1
  let a2 := Equiv.trans e2 c2
  let fN : { x : (T.G (n + 1)).Carrier // (T.N (n + 1)).mem x = true } →
      { x : (T.G n).Carrier // (T.N n).mem x = true } :=
    fun x => ⟨(T.proj n).toFun x.val, T.proj_maps_N n x.val x.property⟩
  let gFin : Fin p → Fin p := fun k => a2.toFun (fN (a1.invFun k))
  have hgFin_inj : ∀ k1 k2 : Fin p, gFin k1 = gFin k2 → k1 = k2 := by
    intro k1 k2 heq
    have hf : fN (a1.invFun k1) = fN (a1.invFun k2) := by
      have h1 := congrArg a2.invFun heq
      dsimp only [gFin] at h1
      rw [a2.left_inv, a2.left_inv] at h1
      exact h1
    have hx : (a1.invFun k1).val = (a1.invFun k2).val :=
      T.proj_N_inj n _ _ (a1.invFun k1).property (a1.invFun k2).property
        (congrArg Subtype.val hf)
    have hsub : a1.invFun k1 = a1.invFun k2 := Subtype.ext hx
    have hk := congrArg a1.toFun hsub
    rw [a1.right_inv, a1.right_inv] at hk
    exact hk
  have hgFin_surj := surj_of_inj_fin gFin hgFin_inj
  refine
    { toFun := fN
      invFun := fun y =>
        a1.invFun (findPreimage gFin (a2.toFun y) p (Nat.le_refl p) (by
          obtain ⟨k, hk⟩ := hgFin_surj (a2.toFun y)
          exact ⟨k, k.isLt, hk⟩)).val
      left_inv := fun x => by
        let y := fN x
        let k := (findPreimage gFin (a2.toFun y) p (Nat.le_refl p) (by
          obtain ⟨k, hk⟩ := hgFin_surj (a2.toFun y)
          exact ⟨k, k.isLt, hk⟩)).val
        have hk : gFin k = a2.toFun y :=
          (findPreimage gFin (a2.toFun y) p (Nat.le_refl p) (by
            obtain ⟨k, hk⟩ := hgFin_surj (a2.toFun y)
            exact ⟨k, k.isLt, hk⟩)).property
        have hkx : gFin (a1.toFun x) = a2.toFun y := by
          dsimp only [gFin, y]
          rw [a1.left_inv]
        have heqk : k = a1.toFun x := hgFin_inj k (a1.toFun x) (hk.trans hkx.symm)
        change a1.invFun k = x
        rw [heqk, a1.left_inv]
      right_inv := fun y => by
        let k := (findPreimage gFin (a2.toFun y) p (Nat.le_refl p) (by
          obtain ⟨k, hk⟩ := hgFin_surj (a2.toFun y)
          exact ⟨k, k.isLt, hk⟩)).val
        have hk : gFin k = a2.toFun y :=
          (findPreimage gFin (a2.toFun y) p (Nat.le_refl p) (by
            obtain ⟨k, hk⟩ := hgFin_surj (a2.toFun y)
            exact ⟨k, k.isLt, hk⟩)).property
        have h1 := congrArg a2.invFun hk
        dsimp only [gFin] at h1
        rw [a2.left_inv, a2.left_inv] at h1
        exact h1 }

private def liftN {p : Nat} (T : CycloDiamondTower p)
    (x0 : { x : (T.G 0).Carrier // (T.N 0).mem x = true }) :
    ∀ n : Nat, { x : (T.G n).Carrier // (T.N n).mem x = true }
  | 0 => x0
  | n + 1 => (projNEquiv T n).invFun (liftN T x0 n)

private def invLimEquivBase {p : Nat} (T : CycloDiamondTower p)
    (hsplit : SplitsInL T) (hram : TotallyRamInKInf T) :
    Equiv (InvLimPrimes T) (CosetSpace (T.G 0) (T.D 0)) where
  toFun := evalAtZero T
  invFun c0 :=
    let x0 := (layerSplitEquiv T hsplit hram 0).invFun c0
    { seq := fun n => canonicalSplitMap (T.G n) (T.N n) (T.D n) (liftN T x0 n)
      compat := fun n => by
        change Quotient.mk (cosetSetoid (T.G n) (T.D n))
            ((T.proj n).toFun ((projNEquiv T n).invFun (liftN T x0 n)).val) =
          Quotient.mk (cosetSetoid (T.G n) (T.D n)) (liftN T x0 n).val
        have hr := congrArg Subtype.val ((projNEquiv T n).right_inv (liftN T x0 n))
        exact congrArg (Quotient.mk (cosetSetoid (T.G n) (T.D n))) hr }
  left_inv s := by
    cases s with
    | mk seq compat =>
      have hseq : ∀ n : Nat,
          canonicalSplitMap (T.G n) (T.N n) (T.D n)
            (liftN T ((layerSplitEquiv T hsplit hram 0).invFun (seq 0)) n) = seq n := by
        intro n
        induction n with
        | zero =>
          exact (layerSplitEquiv T hsplit hram 0).right_inv (seq 0)
        | succ n ih =>
          let eNext := layerSplitEquiv T hsplit hram (n + 1)
          let eCur := layerSplitEquiv T hsplit hram n
          let y := eNext.invFun (seq (n + 1))
          have hy : canonicalSplitMap (T.G (n + 1)) (T.N (n + 1)) (T.D (n + 1)) y = seq (n + 1) :=
            eNext.right_inv (seq (n + 1))
          have hproj_y : canonicalSplitMap (T.G n) (T.N n) (T.D n) ((projNEquiv T n).toFun y) =
              seq n := by
            have hc := compat n
            rw [← hy] at hc
            exact hc
          have hcur_eq : (projNEquiv T n).toFun y =
              liftN T ((layerSplitEquiv T hsplit hram 0).invFun (seq 0)) n := by
            have h1 := congrArg eCur.invFun (hproj_y.trans ih.symm)
            change eCur.invFun (eCur.toFun ((projNEquiv T n).toFun y)) =
              eCur.invFun (eCur.toFun (liftN T ((layerSplitEquiv T hsplit hram 0).invFun (seq 0)) n)) at h1
            rw [eCur.left_inv, eCur.left_inv] at h1
            exact h1
          have hy_eq : y = liftN T ((layerSplitEquiv T hsplit hram 0).invFun (seq 0)) (n + 1) := by
            dsimp only [liftN]
            rw [← hcur_eq, (projNEquiv T n).left_inv]
          rw [← hy_eq, hy]
      have hfun : (fun n => canonicalSplitMap (T.G n) (T.N n) (T.D n)
          (liftN T ((layerSplitEquiv T hsplit hram 0).invFun (seq 0)) n)) = seq :=
        funext hseq
      have hmk : ∀ (f g : ∀ n : Nat, CosetSpace (T.G n) (T.D n))
          (hf : ∀ n, inducedCosetMap (T.proj n) (T.proj_maps_D n) (f (n + 1)) = f n)
          (hg : ∀ n, inducedCosetMap (T.proj n) (T.proj_maps_D n) (g (n + 1)) = g n),
          f = g → InvLimPrimes.mk f hf = InvLimPrimes.mk g hg := by
        intro f g hf hg heq
        subst heq; rfl
      exact hmk _ _ _ _ hfun
  right_inv c0 :=
    (layerSplitEquiv T hsplit hram 0).right_inv c0

/-! ### Part 4: Concrete split (positive) and inert (negative) cyclotomic towers for all `p ≥ 2` -/

private def prodCyclicGroup (p n : Nat) (hp : 2 ≤ p) : FinGroup where
  Carrier := Fin p × Fin (p ^ n)
  card := p ^ (n + 1)
  toFin :=
    Equiv.trans (finProdEquiv p (p ^ n))
      { toFun := fun k => ⟨k.val, Nat.lt_of_lt_of_eq k.isLt (by rw [Nat.pow_succ, Nat.mul_comm])⟩
        invFun := fun k => ⟨k.val, Nat.lt_of_lt_of_eq k.isLt (by rw [Nat.pow_succ, Nat.mul_comm])⟩
        left_inv := fun _ => Fin.ext rfl
        right_inv := fun _ => Fin.ext rfl }
  one := (⟨0, by omega⟩, ⟨0, Nat.pow_pos (by omega)⟩)
  mul x y :=
    (⟨(x.1.val + y.1.val) % p, Nat.mod_lt _ (by omega)⟩,
     ⟨(x.2.val + y.2.val) % (p ^ n), Nat.mod_lt _ (Nat.pow_pos (by omega))⟩)
  inv x :=
    (⟨(p - x.1.val) % p, Nat.mod_lt _ (by omega)⟩,
     ⟨(p ^ n - x.2.val) % (p ^ n), Nat.mod_lt _ (Nat.pow_pos (by omega))⟩)
  mul_assoc a b c := by
    apply Prod.ext
    · apply Fin.ext; dsimp only
      rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
    · apply Fin.ext; dsimp only
      rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  one_mul a := by
    apply Prod.ext
    · apply Fin.ext; dsimp only; rw [Nat.zero_add, Nat.mod_eq_of_lt a.1.isLt]
    · apply Fin.ext; dsimp only; rw [Nat.zero_add, Nat.mod_eq_of_lt a.2.isLt]
  mul_one a := by
    apply Prod.ext
    · apply Fin.ext; dsimp only; rw [Nat.add_zero, Nat.mod_eq_of_lt a.1.isLt]
    · apply Fin.ext; dsimp only; rw [Nat.add_zero, Nat.mod_eq_of_lt a.2.isLt]
  mul_left_inv a := by
    apply Prod.ext
    · apply Fin.ext; dsimp only
      rw [Nat.mod_add_mod, Nat.sub_add_cancel (Nat.le_of_lt a.1.isLt), Nat.mod_self]
    · apply Fin.ext; dsimp only
      rw [Nat.mod_add_mod, Nat.sub_add_cancel (Nat.le_of_lt a.2.isLt), Nat.mod_self]
  mul_right_inv a := by
    apply Prod.ext
    · apply Fin.ext; dsimp only
      rw [Nat.add_mod_mod, Nat.add_sub_of_le (Nat.le_of_lt a.1.isLt), Nat.mod_self]
    · apply Fin.ext; dsimp only
      rw [Nat.add_mod_mod, Nat.add_sub_of_le (Nat.le_of_lt a.2.isLt), Nat.mod_self]

private def hSubgrp (p n : Nat) (hp : 2 ≤ p) : Subgrp (prodCyclicGroup p n hp) where
  mem x := decide (x.1.val = 0)
  one_mem := rfl
  mul_mem a b ha hb := by
    rw [decide_eq_true_eq] at ha hb ⊢
    dsimp only [prodCyclicGroup]
    rw [ha, hb]
    exact Nat.zero_mod p
  inv_mem a ha := by
    rw [decide_eq_true_eq] at ha ⊢
    dsimp only [prodCyclicGroup]
    rw [ha, Nat.sub_zero, Nat.mod_self]

private def nSubgrp (p n : Nat) (hp : 2 ≤ p) : Subgrp (prodCyclicGroup p n hp) where
  mem x := decide (x.2.val = 0)
  one_mem := rfl
  mul_mem a b ha hb := by
    rw [decide_eq_true_eq] at ha hb ⊢
    dsimp only [prodCyclicGroup]
    rw [ha, hb]
    exact Nat.zero_mod (p ^ n)
  inv_mem a ha := by
    rw [decide_eq_true_eq] at ha ⊢
    dsimp only [prodCyclicGroup]
    rw [ha, Nat.sub_zero, Nat.mod_self]

private def topSubgrp (G : FinGroup) : Subgrp G where
  mem _ := true
  one_mem := rfl
  mul_mem _ _ _ _ := rfl
  inv_mem _ _ := rfl

private theorem countFinPred_eq_k_of_all_true {n : Nat} (P : Fin n → Bool) :
    ∀ (k : Nat) (hk : k ≤ n),
      (∀ i : Fin n, i.val < k → P i = true) → countFinPred P k hk = k := by
  intro k
  induction k with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro hk hall
    dsimp only [countFinPred]
    rw [ih (Nat.le_of_succ_le hk) (fun i hi => hall i (Nat.lt_succ_of_lt hi)),
        hall ⟨k, hk⟩ (Nat.lt_succ_self k)]
    rfl

private theorem countFinPred_eq_of_prefix {n : Nat} (P : Fin n → Bool) (m : Nat) (hm : m ≤ n)
    (htrue : ∀ i : Fin n, i.val < m → P i = true)
    (hfalse : ∀ i : Fin n, m ≤ i.val → P i = false) :
    ∀ (k : Nat) (hk : k ≤ n), m ≤ k → countFinPred P k hk = m := by
  intro k
  induction k with
  | zero =>
    intro _ hmk
    exact (Nat.eq_zero_of_le_zero hmk).symm
  | succ k ih =>
    intro hk hmk
    cases Nat.lt_or_eq_of_le hmk with
    | inl hlt =>
      have hmk' : m ≤ k := Nat.le_of_lt_succ hlt
      dsimp only [countFinPred]
      rw [ih (Nat.le_of_succ_le hk) hmk', hfalse ⟨k, hk⟩ hmk']
      rfl
    | inr heq =>
      subst heq
      exact countFinPred_eq_k_of_all_true P (k + 1) hk htrue

private theorem hSubgrp_card (p n : Nat) (hp : 2 ≤ p) :
    subgrpCard (prodCyclicGroup p n hp) (hSubgrp p n hp) = p ^ n := by
  unfold subgrpCard
  have hle : p ^ n ≤ p ^ (n + 1) := by
    rw [Nat.pow_succ]
    have hpos : 0 < p ^ n := Nat.pow_pos (by omega)
    have : p ^ n * 1 ≤ p ^ n * p := Nat.mul_le_mul_left (p ^ n) (by omega)
    rw [Nat.mul_one] at this
    exact this
  apply countFinPred_eq_of_prefix _ (p ^ n) hle
  · intro i hi
    dsimp only [hSubgrp, prodCyclicGroup, Equiv.trans, finProdEquiv]
    rw [decide_eq_true_eq]
    exact Nat.div_eq_of_lt hi
  · intro i hi
    dsimp only [hSubgrp, prodCyclicGroup, Equiv.trans, finProdEquiv]
    rw [decide_eq_false_iff_not]
    have hpos : 0 < p ^ n := Nat.pow_pos (by omega)
    have hge : 1 ≤ i.val / p ^ n := by
      rw [Nat.le_div_iff_mul_le hpos, Nat.one_mul]
      exact hi
    exact Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hge)
  · exact hle

private theorem mul_pow_le_pow_succ {p n q : Nat} (hq : q ≤ p) : q * p ^ n ≤ p ^ (n + 1) := by
  rw [Nat.pow_succ, Nat.mul_comm (p ^ n) p]
  exact Nat.mul_le_mul_right (p ^ n) hq

private theorem countFinPred_mod_zero (p n : Nat) (hp : 2 ≤ p) :
    ∀ (q : Nat) (hq : q ≤ p),
      countFinPred (fun i : Fin (p ^ (n + 1)) => decide (i.val % p ^ n = 0))
        (q * p ^ n) (mul_pow_le_pow_succ hq) = q := by
  let P : Fin (p ^ (n + 1)) → Bool := fun i => decide (i.val % p ^ n = 0)
  intro q
  induction q with
  | zero =>
    intro hq
    rw [countFinPred_cast P (mul_pow_le_pow_succ hq) (Nat.zero_le _) (Nat.zero_mul _)]
    rfl
  | succ q ih =>
    intro hq
    have hpn_pos : 0 < p ^ n := Nat.pow_pos (by omega)
    have hq1_le : q * p ^ n + p ^ n ≤ p ^ (n + 1) := by
      have h1 := mul_pow_le_pow_succ (n := n) hq
      rw [Nat.add_mul, Nat.one_mul] at h1
      exact h1
    have hstep : ∀ (r : Nat) (hr : r ≤ p ^ n),
        countFinPred P (q * p ^ n + r) (Nat.le_trans (Nat.add_le_add_left hr _) hq1_le) =
        q + (if 0 < r then 1 else 0) := by
      intro r
      induction r with
      | zero =>
        intro hr
        rw [countFinPred_cast P _ (mul_pow_le_pow_succ (Nat.le_of_succ_le hq)) (Nat.add_zero _)]
        exact ih (Nat.le_of_succ_le hq)
      | succ r ihr =>
        intro hr
        have hsum : q * p ^ n + (r + 1) = (q * p ^ n + r) + 1 := (Nat.add_assoc _ _ _).symm
        rw [countFinPred_cast P _ (hsum ▸ Nat.le_trans (Nat.add_le_add_left hr _) hq1_le) hsum]
        dsimp only [countFinPred]
        rw [ihr (Nat.le_of_succ_le hr)]
        cases r with
        | zero =>
          have hP : ∀ hlt : q * p ^ n + 0 < p ^ (n + 1), P ⟨q * p ^ n + 0, hlt⟩ = true := by
            intro hlt
            dsimp only [P]
            rw [decide_eq_true_eq, Nat.add_zero, Nat.mul_mod_left]
          rw [hP]
          rfl
        | succ r' =>
          have hP : ∀ hlt : q * p ^ n + (r' + 1) < p ^ (n + 1),
              P ⟨q * p ^ n + (r' + 1), hlt⟩ = false := by
            intro hlt
            dsimp only [P]
            rw [decide_eq_false_iff_not, Nat.mul_comm q (p ^ n), Nat.mul_add_mod,
                Nat.mod_eq_of_lt (by omega)]
            omega
          rw [hP]
          rfl
    have hfin := hstep (p ^ n) (Nat.le_refl (p ^ n))
    rw [if_pos hpn_pos] at hfin
    rw [countFinPred_cast P _ hq1_le (by rw [Nat.add_mul, Nat.one_mul]), hfin]

private theorem nSubgrp_card (p n : Nat) (hp : 2 ≤ p) :
    subgrpCard (prodCyclicGroup p n hp) (nSubgrp p n hp) = p := by
  unfold subgrpCard
  have hcongr : ∀ i : Fin (p ^ (n + 1)),
      (nSubgrp p n hp).mem ((prodCyclicGroup p n hp).toFin.invFun i) =
      decide (i.val % p ^ n = 0) := fun i => rfl
  change countFinPred
    (fun i : Fin (p ^ (n + 1)) =>
      (nSubgrp p n hp).mem ((prodCyclicGroup p n hp).toFin.invFun i))
    (p ^ (n + 1)) (Nat.le_refl _) = p
  rw [countFinPred_congr _ (fun i : Fin (p ^ (n + 1)) => decide (i.val % p ^ n = 0)) hcongr,
      countFinPred_cast _ _ (mul_pow_le_pow_succ (Nat.le_refl p))
        (by rw [Nat.pow_succ, Nat.mul_comm]),
      countFinPred_mod_zero p n hp p (Nat.le_refl p)]

private def prodProj (p n : Nat) (hp : 2 ≤ p) :
    FinGroupHom (prodCyclicGroup p (n + 1) hp) (prodCyclicGroup p n hp) where
  toFun x := (x.1, ⟨x.2.val % (p ^ n), Nat.mod_lt _ (Nat.pow_pos (by omega))⟩)
  map_mul a b := by
    apply Prod.ext
    · rfl
    · apply Fin.ext
      dsimp only [prodCyclicGroup]
      have hdvd : p ^ n ∣ p ^ (n + 1) := ⟨p, Nat.pow_succ p n⟩
      rw [Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod]

private theorem prodCyclicGroup_comm (p n : Nat) (hp : 2 ≤ p)
    (a b : (prodCyclicGroup p n hp).Carrier) :
    (prodCyclicGroup p n hp).mul a b = (prodCyclicGroup p n hp).mul b a := by
  apply Prod.ext
  · apply Fin.ext; dsimp only [prodCyclicGroup]; rw [Nat.add_comm]
  · apply Fin.ext; dsimp only [prodCyclicGroup]; rw [Nat.add_comm]

private theorem prodNormal (p n : Nat) (hp : 2 ≤ p) (S : Subgrp (prodCyclicGroup p n hp)) :
    IsNormal (prodCyclicGroup p n hp) S := by
  intro g h hh
  rw [prodCyclicGroup_comm p n hp g h,
      (prodCyclicGroup p n hp).mul_assoc,
      (prodCyclicGroup p n hp).mul_right_inv,
      (prodCyclicGroup p n hp).mul_one]
  exact hh

private theorem prodCovers_H_N (p n : Nat) (hp : 2 ≤ p) :
    ProdCovers (prodCyclicGroup p n hp) (hSubgrp p n hp) (nSubgrp p n hp) := by
  intro g
  refine ⟨(⟨0, by omega⟩, g.2), (g.1, ⟨0, Nat.pow_pos (by omega)⟩), rfl, rfl, ?_⟩
  apply Prod.ext
  · apply Fin.ext; dsimp only [prodCyclicGroup]
    rw [Nat.zero_add, Nat.mod_eq_of_lt g.1.isLt]
  · apply Fin.ext; dsimp only [prodCyclicGroup]
    rw [Nat.add_zero, Nat.mod_eq_of_lt g.2.isLt]

private def splitCycloTower (p : Nat) (hp : 2 ≤ p) : CycloDiamondTower p where
  p_ge_two := hp
  G n := prodCyclicGroup p n hp
  G_card _ := rfl
  H n := hSubgrp p n hp
  H_normal n := prodNormal p n hp (hSubgrp p n hp)
  H_card n := hSubgrp_card p n hp
  N n := nSubgrp p n hp
  N_normal n := prodNormal p n hp (nSubgrp p n hp)
  N_card n := nSubgrp_card p n hp
  D n := hSubgrp p n hp
  I n := hSubgrp p n hp
  I_le_D _ _ hx := hx
  proj n := prodProj p n hp
  proj_surj n y := by
    have hlt : y.2.val < p ^ (n + 1) := by
      have h1 : p ^ n ≤ p ^ (n + 1) := by
        rw [Nat.pow_succ]
        have : p ^ n * 1 ≤ p ^ n * p := Nat.mul_le_mul_left (p ^ n) (by omega)
        rw [Nat.mul_one] at this; exact this
      exact Nat.lt_of_lt_of_le y.2.isLt h1
    refine ⟨(y.1, ⟨y.2.val, hlt⟩), ?_⟩
    apply Prod.ext
    · rfl
    · apply Fin.ext; dsimp only [prodProj]
      exact Nat.mod_eq_of_lt y.2.isLt
  proj_maps_H _ _ hx := hx
  proj_maps_N n x hx := by
    dsimp only [nSubgrp, prodProj] at hx ⊢
    rw [decide_eq_true_eq] at hx ⊢
    rw [hx]
    exact Nat.zero_mod (p ^ n)
  proj_N_inj _ x y hx hy heq := by
    dsimp only [nSubgrp] at hx hy
    rw [decide_eq_true_eq] at hx hy
    dsimp only [prodProj] at heq
    have h1 : x.1 = y.1 := (Prod.mk.inj heq).1
    apply Prod.ext h1
    exact Fin.ext (hx.trans hy.symm)
  proj_maps_D _ _ hx := hx
  proj_D_surj n y hy := by
    have hlt : y.2.val < p ^ (n + 1) := by
      have h1 : p ^ n ≤ p ^ (n + 1) := by
        rw [Nat.pow_succ]
        have : p ^ n * 1 ≤ p ^ n * p := Nat.mul_le_mul_left (p ^ n) (by omega)
        rw [Nat.mul_one] at this; exact this
      exact Nat.lt_of_lt_of_le y.2.isLt h1
    refine ⟨(y.1, ⟨y.2.val, hlt⟩), hy, ?_⟩
    apply Prod.ext
    · rfl
    · apply Fin.ext; dsimp only [prodProj]
      exact Nat.mod_eq_of_lt y.2.isLt

private def inertCycloTower (p : Nat) (hp : 2 ≤ p) : CycloDiamondTower p where
  p_ge_two := hp
  G n := prodCyclicGroup p n hp
  G_card _ := rfl
  H n := hSubgrp p n hp
  H_normal n := prodNormal p n hp (hSubgrp p n hp)
  H_card n := hSubgrp_card p n hp
  N n := nSubgrp p n hp
  N_normal n := prodNormal p n hp (nSubgrp p n hp)
  N_card n := nSubgrp_card p n hp
  D n := topSubgrp (prodCyclicGroup p n hp)
  I n := hSubgrp p n hp
  I_le_D _ _ _ := rfl
  proj n := prodProj p n hp
  proj_surj n y := (splitCycloTower p hp).proj_surj n y
  proj_maps_H _ _ hx := hx
  proj_maps_N n x hx := (splitCycloTower p hp).proj_maps_N n x hx
  proj_N_inj n x y hx hy heq := (splitCycloTower p hp).proj_N_inj n x y hx hy heq
  proj_maps_D _ _ _ := rfl
  proj_D_surj n y _ := by
    obtain ⟨x, hx⟩ := (splitCycloTower p hp).proj_surj n y
    exact ⟨x, rfl, hx⟩

/-! ### Main Theorem -/

theorem OMA.solution : type_of% @OMA.S_mo_409279.main := by
  refine ⟨?part1, ?part2, ?part3, ?part4⟩
  · intro p T hsplit hram n
    obtain ⟨hIH, hDH, hI_eq, _⟩ := squeeze_tower T hsplit hram n
    have hIH_card : subgrpCard (T.G n) (interSubgrp (T.G n) (T.I n) (T.H n)) = p ^ n := by
      have hcongr : ∀ x, (interSubgrp (T.G n) (T.I n) (T.H n)).mem x = (T.I n).mem x := by
        intro x
        dsimp only [interSubgrp]
        rw [← hIH x]
        cases (T.I n).mem x <;> rfl
      rw [subgrpCard_congr _ _ _ hcongr, hI_eq]
    have hcardIN : subgrpCard (T.G n) (T.I n) * subgrpCard (T.G n) (T.N n) = (T.G n).card := by
      rw [hI_eq, T.N_card n, T.G_card n, Nat.pow_succ]
    have htrivIN := inter_trivial_of_prodCovers_eq (T.G n) (T.I n) (T.N n) (hram n) hcardIN
    exact ⟨hIH, hDH, hIH_card, subgrpCard_trivial (T.G n) _ htrivIN⟩
  · intro p T hsplit hram
    exact ⟨fun n => ⟨layerSplitEquiv T hsplit hram n, fun _ => rfl⟩,
           ⟨invLimEquivBase T hsplit hram, fun _ => rfl⟩⟩
  · intro p T hsplit hram
    refine ⟨?localTriv, ?brauerVanish, ?brauerNonTriv⟩
    · intro n
      obtain ⟨_, _, _, hD_eq⟩ := squeeze_tower T hsplit hram n
      have hcovD : ProdCovers (T.G n) (T.D n) (T.N n) := fun g => by
        obtain ⟨a, b, ha, hb, heq⟩ := hram n g
        exact ⟨a, b, T.I_le_D n a ha, hb, heq⟩
      have hcardDN : subgrpCard (T.G n) (T.D n) * subgrpCard (T.G n) (T.N n) = (T.G n).card := by
        rw [hD_eq, T.N_card n, T.G_card n, Nat.pow_succ]
      have htriv := inter_trivial_of_prodCovers_eq (T.G n) (T.D n) (T.N n) hcovD hcardDN
      exact ⟨subgrpCard_trivial (T.G n) _ htriv, htriv⟩
    · intro k a
      obtain ⟨_, _, _, hD_eq⟩ := squeeze_tower T hsplit hram k
      refine ⟨k, ?_⟩
      unfold brauerTrivial
      rw [hD_eq]
      exact ⟨a, Nat.mul_comm _ _⟩
    · intro htriv
      unfold brauerTrivial at htriv
      rw [Nat.pow_one] at htriv
      obtain ⟨q, hq⟩ := htriv
      have hp := T.p_ge_two
      cases q with
      | zero => rw [Nat.mul_zero] at hq; cases hq
      | succ q' =>
        have : p * (q' + 1) ≥ 2 := by
          rw [Nat.mul_succ]
          omega
        omega
  · intro p hp
    refine ⟨⟨splitCycloTower p hp, fun _ _ hx => hx, fun n => prodCovers_H_N p n hp⟩,
            ⟨inertCycloTower p hp, fun n => prodCovers_H_N p n hp, ?notSplit, ?inertCard, ?inertOne⟩⟩
    · intro hsp
      have h1 := hsp 0 (⟨1, by omega⟩, ⟨0, Nat.pow_pos (by omega)⟩) rfl
      dsimp only [inertCycloTower, hSubgrp] at h1
      rw [decide_eq_true_eq] at h1
      cases h1
    · intro n
      have hcongr : ∀ x,
          (interSubgrp (prodCyclicGroup p n hp) (topSubgrp (prodCyclicGroup p n hp))
            (nSubgrp p n hp)).mem x = (nSubgrp p n hp).mem x := by
        intro x; rfl
      change subgrpCard (prodCyclicGroup p n hp)
        (interSubgrp (prodCyclicGroup p n hp) (topSubgrp (prodCyclicGroup p n hp))
          (nSubgrp p n hp)) = p
      rw [subgrpCard_congr _ _ _ hcongr]
      exact nSubgrp_card p n hp
    · intro n c1 c2
      refine Quotient.inductionOn₂ c1 c2 (fun a b => ?_)
      apply Quotient.sound
      rfl
