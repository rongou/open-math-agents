import OMAStatements.S_mo_271301

namespace OMA.P_mo_271301

open OMA.S_mo_271301
open Classical

/-! ## Section 1: finSum, wordSum, koszulSign, and word degree helpers -/

private lemma finSum_zero {n : Nat} {K : Type*} [CommRing K] :
    finSum (fun _ : Fin n => (0 : K)) = 0 := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [finSum, ih, add_zero]

private lemma finSum_add {n : Nat} {K : Type*} [CommRing K] (f g : Fin n → K) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => simp [finSum]
  | succ m ih =>
    simp only [finSum, ih]
    ring

private lemma finSum_sub {n : Nat} {K : Type*} [CommRing K] (f g : Fin n → K) :
    finSum (fun i => f i - g i) = finSum f - finSum g := by
  induction n with
  | zero => simp [finSum]
  | succ m ih =>
    simp only [finSum, ih]
    ring

private lemma finSum_neg {n : Nat} {K : Type*} [CommRing K] (f : Fin n → K) :
    finSum (fun i => -f i) = -finSum f := by
  induction n with
  | zero => simp [finSum]
  | succ m ih =>
    simp only [finSum, ih]
    ring

private lemma finSum_mul_left {n : Nat} {K : Type*} [CommRing K] (c : K) (f : Fin n → K) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction n with
  | zero => simp [finSum]
  | succ m ih =>
    simp only [finSum, ih]
    ring

private lemma finSum_mul_right {n : Nat} {K : Type*} [CommRing K] (f : Fin n → K) (c : K) :
    finSum (fun i => f i * c) = finSum f * c := by
  induction n with
  | zero => simp [finSum]
  | succ m ih =>
    simp only [finSum, ih]
    ring

private lemma finSum_congr {n : Nat} {K : Type*} [CommRing K] {f g : Fin n → K}
    (h : ∀ i, f i = g i) : finSum f = finSum g := by
  congr 1; funext i; exact h i

private lemma finSum_comm {m n : Nat} {K : Type*} [CommRing K] (f : Fin m → Fin n → K) :
    finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    symm
    exact finSum_zero
  | succ m ih =>
    simp only [finSum, ih]
    rw [← finSum_add]

private lemma fin_castSucc_ne_last {m : Nat} (i : Fin m) : i.castSucc ≠ Fin.last m := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_castSucc, Fin.val_last] at hv
  omega

private lemma finSum_ite_eq {n : Nat} {K : Type*} [CommRing K] (a : Fin n) (f : Fin n → K) :
    finSum (fun i : Fin n => if i = a then f i else 0) = f a := by
  induction n with
  | zero => exact a.elim0
  | succ m ih =>
    simp only [finSum]
    by_cases ha : a = Fin.last m
    · subst ha
      have h0 : finSum (fun i : Fin m => if i.castSucc = Fin.last m then f i.castSucc else 0) = 0 := by
        rw [finSum_congr (fun i => if_neg (fin_castSucc_ne_last i))]
        exact finSum_zero
      rw [h0, if_pos rfl, zero_add]
    · obtain ⟨a', rfl⟩ := Fin.exists_castSucc_eq.mpr ha
      have h1 : finSum (fun i : Fin m => if i.castSucc = a'.castSucc then f i.castSucc else 0) =
          f a'.castSucc := by
        have hcongr : finSum (fun i : Fin m => if i.castSucc = a'.castSucc then f i.castSucc else 0) =
            finSum (fun i : Fin m => if i = a' then f i.castSucc else 0) :=
          finSum_congr (fun i => by simp [Fin.castSucc_inj])
        rw [hcongr]
        exact ih a' (fun i => f i.castSucc)
      rw [h1, if_neg (Ne.symm ha), add_zero]

private lemma finSum_ite_eq' {n : Nat} {K : Type*} [CommRing K] (a : Fin n) (f : Fin n → K) :
    finSum (fun i : Fin n => if a = i then f i else 0) = f a := by
  have h : finSum (fun i : Fin n => if a = i then f i else 0) =
      finSum (fun i : Fin n => if i = a then f i else 0) :=
    finSum_congr (fun i => by simp only [eq_comm])
  rw [h]
  exact finSum_ite_eq a f

private lemma finSum_cast {m n : Nat} {K : Type*} [CommRing K] (h : m = n) (f : Fin n → K) :
    finSum (fun i : Fin m => f (i.cast h)) = finSum f := by
  subst h; rfl

private lemma finSum_add_split {a b : Nat} {K : Type*} [CommRing K] (f : Fin (a + b) → K) :
    finSum f =
      finSum (fun i : Fin a => f ⟨i.val, by omega⟩) +
      finSum (fun j : Fin b => f ⟨a + j.val, by omega⟩) := by
  induction b with
  | zero =>
    simp only [finSum, add_zero]
    exact finSum_congr (fun i => rfl)
  | succ b ih =>
    have h1 : finSum (fun k : Fin (a + (b + 1)) => f k) =
        finSum (fun k : Fin (a + b) => f k.castSucc) + f (Fin.last (a + b)) := rfl
    rw [h1, ih (fun k => f k.castSucc)]
    have h2 : finSum (fun j : Fin (b + 1) => f ⟨a + j.val, by omega⟩) =
        finSum (fun j : Fin b => f ⟨a + j.val, by omega⟩) + f (Fin.last (a + b)) := by
      simp only [finSum]
      rfl
    rw [h2]
    have ha : (fun i : Fin a => f (⟨i.val, by omega⟩ : Fin (a + b)).castSucc) =
        (fun i : Fin a => f ⟨i.val, by omega⟩) := rfl
    have hb : (fun j : Fin b => f (⟨a + j.val, by omega⟩ : Fin (a + b)).castSucc) =
        (fun j : Fin b => f ⟨a + j.val, by omega⟩) := rfl
    rw [ha, hb]
    ring

private lemma finSum_one {K : Type*} [CommRing K] (f : Fin 1 → K) :
    finSum f = f 0 := by
  simp [finSum]

private lemma finSum_update {n : Nat} {K : Type*} [CommRing K] (f : Fin n → K) (pos : Fin n) (v : K) :
    finSum (fun k : Fin n => if k = pos then v else f k) = finSum f - f pos + v := by
  induction n with
  | zero => exact pos.elim0
  | succ m ih =>
    simp only [finSum]
    by_cases hp : pos = Fin.last m
    · subst hp
      have h0 : finSum (fun i : Fin m => if i.castSucc = Fin.last m then v else f i.castSucc) =
          finSum (fun i : Fin m => f i.castSucc) :=
        finSum_congr (fun i => if_neg (fin_castSucc_ne_last i))
      rw [h0, if_pos rfl]
      ring
    · obtain ⟨p', rfl⟩ := Fin.exists_castSucc_eq.mpr hp
      have h1 : finSum (fun i : Fin m => if i.castSucc = p'.castSucc then v else f i.castSucc) =
          finSum (fun i : Fin m => f i.castSucc) - f p'.castSucc + v := by
        have hcongr : finSum (fun i : Fin m => if i.castSucc = p'.castSucc then v else f i.castSucc) =
            finSum (fun i : Fin m => if i = p' then v else f i.castSucc) :=
          finSum_congr (fun i => by simp [Fin.castSucc_inj])
        rw [hcongr]
        exact ih (fun i => f i.castSucc) p'
      rw [h1, if_neg (Ne.symm hp)]
      ring

private lemma finSum_const {n : Nat} {K : Type*} [CommRing K] (c : K) :
    finSum (fun _ : Fin n => c) = (n : K) * c := by
  induction n with
  | zero => simp [finSum]
  | succ m ih =>
    simp only [finSum, ih, Nat.cast_succ]
    ring

/-! ### koszulSign lemmas -/

private lemma koszulSign_zero_left {K : Type*} [CommRing K] (q : Int) :
    koszulSign (K := K) 0 q = 1 := by
  simp [koszulSign]

private lemma koszulSign_zero_right {K : Type*} [CommRing K] (p : Int) :
    koszulSign (K := K) p 0 = 1 := by
  simp [koszulSign]

private lemma koszulSign_comm {K : Type*} [CommRing K] (p q : Int) :
    koszulSign (K := K) p q = koszulSign p q := rfl

private lemma koszulSign_swap {K : Type*} [CommRing K] (p q : Int) :
    koszulSign (K := K) p q = koszulSign q p := by
  simp only [koszulSign, Int.mul_comm]

private lemma koszulSign_mul_self {K : Type*} [CommRing K] (p q : Int) :
    koszulSign (K := K) p q * koszulSign p q = 1 := by
  simp only [koszulSign]
  split_ifs <;> ring

private lemma koszulSign_neg_left {K : Type*} [CommRing K] (p q : Int) :
    koszulSign (K := K) (-p) q = koszulSign p q := by
  simp only [koszulSign]
  have hmul : (-p) * q = -(p * q) := by ring
  rw [hmul]
  set x := p * q
  have h : (-x) % 2 = 0 ↔ x % 2 = 0 := by omega
  by_cases hp : x % 2 = 0
  · rw [if_pos (h.mpr hp), if_pos hp]
  · rw [if_neg (fun h' => hp (h.mp h')), if_neg hp]

private lemma koszulSign_neg_right {K : Type*} [CommRing K] (p q : Int) :
    koszulSign (K := K) p (-q) = koszulSign p q := by
  rw [koszulSign_swap, koszulSign_neg_left, koszulSign_swap]

private lemma koszulSign_add_left {K : Type*} [CommRing K] (p₁ p₂ q : Int) :
    koszulSign (K := K) (p₁ + p₂) q = koszulSign p₁ q * koszulSign p₂ q := by
  simp only [koszulSign]
  have hmul : (p₁ + p₂) * q = p₁ * q + p₂ * q := by ring
  rw [hmul]
  generalize p₁ * q = x
  generalize p₂ * q = y
  by_cases h1 : (x + y) % 2 = 0 <;> by_cases h2 : x % 2 = 0 <;> by_cases h3 : y % 2 = 0
  · simp [h1, h2, h3]
  · exfalso; omega
  · exfalso; omega
  · simp [h1, h2, h3]
  · exfalso; omega
  · simp [h1, h2, h3]
  · simp [h1, h2, h3]
  · exfalso; omega

private lemma koszulSign_mul_pair {K : Type*} [CommRing K] (a b c d : Int) :
    koszulSign (K := K) a b * koszulSign c d = koszulSign (a * b + c * d) 1 := by
  have h1 : koszulSign (K := K) a b = koszulSign (a * b) 1 := by simp [koszulSign]
  have h2 : koszulSign (K := K) c d = koszulSign (c * d) 1 := by simp [koszulSign]
  rw [h1, h2, ← koszulSign_add_left]

private lemma koszulSign_add_right {K : Type*} [CommRing K] (p q₁ q₂ : Int) :
    koszulSign (K := K) p (q₁ + q₂) = koszulSign p q₁ * koszulSign p q₂ := by
  rw [koszulSign_swap, koszulSign_add_left, koszulSign_swap q₁ p, koszulSign_swap q₂ p]

private lemma koszulSign_sub_left {K : Type*} [CommRing K] (p₁ p₂ q : Int) :
    koszulSign (K := K) (p₁ - p₂) q = koszulSign p₁ q * koszulSign p₂ q := by
  rw [sub_eq_add_neg, koszulSign_add_left, koszulSign_neg_left]

private lemma koszulSign_sub_right {K : Type*} [CommRing K] (p q₁ q₂ : Int) :
    koszulSign (K := K) p (q₁ - q₂) = koszulSign p q₁ * koszulSign p q₂ := by
  rw [sub_eq_add_neg, koszulSign_add_right, koszulSign_neg_right]

private lemma koszulSign_mul_one {K : Type*} [CommRing K] (p q : Int) :
    koszulSign (K := K) (p * q) 1 = koszulSign p q := by
  simp [koszulSign]

private lemma koszulSign_one_one {K : Type*} [CommRing K] :
    koszulSign (K := K) 1 1 = -1 := by
  simp [koszulSign]

private lemma koszulSign_eq_of_mod2 {K : Type*} [CommRing K] {a b : Int}
    (h : a % 2 = b % 2) : koszulSign (K := K) a 1 = koszulSign b 1 := by
  simp only [koszulSign, Int.mul_one, h]

private lemma koszulSign_prod_eq_of_mod2 {K : Type*} [CommRing K] {a b c d : Int}
    (h : (a * b) % 2 = (c * d) % 2) : koszulSign (K := K) a b = koszulSign c d := by
  simp only [koszulSign, h]

private lemma koszulSign_parity_eq {K : Type*} [CommRing K] {a b : Int}
    (h : (a - b) % 2 = 0) : koszulSign (K := K) a 1 = koszulSign b 1 := by
  apply koszulSign_eq_of_mod2
  omega

private lemma koszulSign_pred {K : Type*} [CommRing K] (a : Int) :
    koszulSign (K := K) (a - 1) 1 = -koszulSign a 1 := by
  rw [koszulSign_sub_left, koszulSign_one_one]
  ring

/-! ### wordSum lemmas -/

private lemma wordSum_congr {d n : Nat} {K : Type*} [CommRing K]
    {F G : (Fin n → Fin d) → K} (h : ∀ w, F w = G w) :
    wordSum d n F = wordSum d n G := by
  induction n with
  | zero => exact h Fin.elim0
  | succ m ih =>
    simp only [wordSum]
    exact finSum_congr (fun a => ih (fun w => h (consWord a w)))

private lemma wordSum_zero {d n : Nat} {K : Type*} [CommRing K] :
    wordSum d n (fun _ => (0 : K)) = 0 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [wordSum, ih]
    exact finSum_zero

private lemma wordSum_add {d n : Nat} {K : Type*} [CommRing K]
    (F G : (Fin n → Fin d) → K) :
    wordSum d n (fun w => F w + G w) = wordSum d n F + wordSum d n G := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [wordSum, ih]
    exact finSum_add _ _

private lemma wordSum_sub {d n : Nat} {K : Type*} [CommRing K]
    (F G : (Fin n → Fin d) → K) :
    wordSum d n (fun w => F w - G w) = wordSum d n F - wordSum d n G := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [wordSum, ih]
    exact finSum_sub _ _

private lemma wordSum_mul_left {d n : Nat} {K : Type*} [CommRing K]
    (c : K) (F : (Fin n → Fin d) → K) :
    wordSum d n (fun w => c * F w) = c * wordSum d n F := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [wordSum, ih]
    exact finSum_mul_left _ _

private lemma wordSum_mul_right {d n : Nat} {K : Type*} [CommRing K]
    (F : (Fin n → Fin d) → K) (c : K) :
    wordSum d n (fun w => F w * c) = wordSum d n F * c := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [wordSum, ih]
    exact finSum_mul_right _ _

private lemma wordSum_finSum_comm {d n m : Nat} {K : Type*} [CommRing K]
    (F : (Fin n → Fin d) → Fin m → K) :
    wordSum d n (fun w => finSum (fun i => F w i)) =
    finSum (fun i => wordSum d n (fun w => F w i)) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [wordSum, ih]
    exact finSum_comm _

private lemma consWord_inj {d n : Nat} {a₁ a₂ : Fin d} {w₁ w₂ : Fin n → Fin d} :
    consWord a₁ w₁ = consWord a₂ w₂ ↔ a₁ = a₂ ∧ w₁ = w₂ := by
  constructor
  · intro h
    constructor
    · have h0 := congrFun h ⟨0, Nat.zero_lt_succ n⟩
      exact h0
    · funext k
      have hk := congrFun h ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩
      exact hk
  · rintro ⟨rfl, rfl⟩; rfl

private lemma consWord_eta {d n : Nat} (w : Fin (n + 1) → Fin d) :
    consWord (w ⟨0, Nat.zero_lt_succ n⟩) (fun k : Fin n => w ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩) = w := by
  funext ⟨k, hk⟩
  cases k with
  | zero => rfl
  | succ j => rfl

private lemma wordSum_ite_eq {d n : Nat} {K : Type*} [CommRing K]
    (w₀ : Fin n → Fin d) (F : (Fin n → Fin d) → K) :
    wordSum d n (fun w => if w = w₀ then F w else 0) = F w₀ := by
  induction n with
  | zero =>
    simp only [wordSum]
    have heq : (Fin.elim0 : Fin 0 → Fin d) = w₀ := funext (fun i => i.elim0)
    rw [if_pos heq, heq]
  | succ m ih =>
    simp only [wordSum]
    let a₀ := w₀ ⟨0, Nat.zero_lt_succ m⟩
    let t₀ : Fin m → Fin d := fun k => w₀ ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩
    have hw₀ : w₀ = consWord a₀ t₀ := (consWord_eta w₀).symm
    have hstep1 : finSum (fun a => wordSum d m (fun t => if consWord a t = w₀ then F (consWord a t) else 0)) =
        finSum (fun a => if a = a₀ then F (consWord a t₀) else 0) := by
      apply finSum_congr
      intro a
      by_cases ha : a = a₀
      · subst ha
        rw [if_pos rfl]
        have hcongr : wordSum d m (fun t => if consWord a₀ t = w₀ then F (consWord a₀ t) else 0) =
            wordSum d m (fun t => if t = t₀ then F (consWord a₀ t) else 0) :=
          wordSum_congr (fun t => by rw [hw₀, consWord_inj]; simp)
        rw [hcongr]
        exact ih t₀ (fun t => F (consWord a₀ t))
      · rw [if_neg ha]
        have hcongr : wordSum d m (fun t => if consWord a t = w₀ then F (consWord a t) else 0) =
            wordSum d m (fun _ => (0 : K)) :=
          wordSum_congr (fun t => by rw [hw₀, consWord_inj]; simp [ha])
        rw [hcongr]
        exact wordSum_zero
    rw [hstep1, finSum_ite_eq a₀ (fun a => F (consWord a t₀)), ← hw₀]

private lemma wordSum_ite_eq' {d n : Nat} {K : Type*} [CommRing K]
    (w₀ : Fin n → Fin d) (F : (Fin n → Fin d) → K) :
    wordSum d n (fun w => if w₀ = w then F w else 0) = F w₀ := by
  have h : wordSum d n (fun w => if w₀ = w then F w else 0) =
      wordSum d n (fun w => if w = w₀ then F w else 0) :=
    wordSum_congr (fun w => by simp only [eq_comm])
  rw [h]
  exact wordSum_ite_eq w₀ F

private lemma wordSum_cast {d m n : Nat} {K : Type*} [CommRing K] (h : m = n)
    (F : (Fin n → Fin d) → K) :
    wordSum d m (fun w => F (castWord h w)) = wordSum d n F := by
  subst h
  exact wordSum_congr (fun _ => rfl)

private def appendWord {d a b : Nat} (u : Fin a → Fin d) (v : Fin b → Fin d) :
    Fin (a + b) → Fin d := fun k =>
  if h : k.val < a then u ⟨k.val, h⟩ else v ⟨k.val - a, by omega⟩

private lemma wordSum_append {d a b : Nat} {K : Type*} [CommRing K]
    (F : (Fin (a + b) → Fin d) → K) :
    wordSum d (a + b) F = wordSum d a (fun u => wordSum d b (fun v => F (appendWord u v))) := by
  induction a with
  | zero =>
    rw [← wordSum_cast (Nat.zero_add b).symm F]
    simp only [wordSum]
    apply wordSum_congr
    intro v
    apply congrArg F
    funext ⟨k, hk⟩
    simp [castWord, Fin.cast, appendWord]
  | succ a ih =>
    have hEq : (a + b) + 1 = a + 1 + b := by omega
    rw [← wordSum_cast hEq F]
    simp only [wordSum]
    apply finSum_congr
    intro x
    rw [ih]
    apply wordSum_congr
    intro u
    apply wordSum_congr
    intro v
    congr 1
    funext ⟨k, hk⟩
    cases k with
    | zero => rfl
    | succ j =>
      simp only [castWord, Fin.cast, consWord, appendWord]
      by_cases hj : j < a
      · have hj1 : j + 1 < a + 1 := by omega
        simp [hj, hj1]
      · have hj1 : ¬ (j + 1 < a + 1) := by omega
        simp only [hj, hj1, ↓reduceDIte]
        congr 1
        apply Fin.ext
        simp only
        omega

private lemma wordSum_update_swap {d n : Nat} {K : Type*} [CommRing K]
    (r : Fin n) (G : (Fin n → Fin d) → Fin d → Fin d → K) :
    wordSum d n (fun w => finSum (fun x => G (updateWord w r x) (w r) x)) =
    wordSum d n (fun w => finSum (fun x => G w x (w r))) := by
  induction n with
  | zero => exact r.elim0
  | succ m ih =>
    simp only [wordSum]
    rcases r with ⟨rval, hr⟩
    cases rval with
    | zero =>
      rw [finSum_congr (fun a => wordSum_finSum_comm _)]
      rw [finSum_comm]
      apply finSum_congr
      intro x
      rw [finSum_congr (fun a => wordSum_congr (fun w => by
        have hupd : updateWord (consWord a w) ⟨0, hr⟩ x = consWord x w := by
          funext ⟨k, hk⟩
          cases k with
          | zero => simp [updateWord, consWord]
          | succ j =>
            simp [updateWord, consWord]
        rw [hupd]))]
      rw [← wordSum_finSum_comm]
      exact wordSum_congr (fun w => finSum_congr (fun a => rfl))
    | succ j =>
      apply finSum_congr
      intro a
      have hj : j < m := by omega
      have hupd : ∀ (w : Fin m → Fin d) (x : Fin d),
          updateWord (consWord a w) ⟨j + 1, hr⟩ x = consWord a (updateWord w ⟨j, hj⟩ x) := by
        intro w x
        funext ⟨k, hk⟩
        cases k with
        | zero =>
          simp [updateWord, consWord]
        | succ k' =>
          simp only [updateWord, consWord]
          by_cases hk' : k' = j
          · subst hk'; simp
          · have hne1 : (⟨k' + 1, hk⟩ : Fin (m + 1)) ≠ ⟨j + 1, hr⟩ := by
              intro h; have hv := congrArg Fin.val h; simp at hv; exact hk' hv
            have hne2 : (⟨k', by omega⟩ : Fin m) ≠ ⟨j, hj⟩ := by
              intro h; have hv := congrArg Fin.val h; simp at hv; exact hk' hv
            simp [hne1, hne2]
      rw [wordSum_congr (fun w => finSum_congr (fun x => by rw [hupd w x]))]
      exact ih ⟨j, hj⟩ (fun w y x => G (consWord a w) y x)

/-! ### wordDeg and prefixDeg helpers -/

private lemma wordDeg_cast {d m n : Nat} (deg : Fin d → Int) (h : m = n) (w : Fin m → Fin d) :
    wordDeg deg (castWord h w) = wordDeg deg w := by
  subst h; rfl

private lemma wordDeg_update {d n : Nat} (deg : Fin d → Int) (w : Fin n → Fin d)
    (pos : Fin n) (x : Fin d) :
    wordDeg deg (updateWord w pos x) = wordDeg deg w - deg (w pos) + deg x := by
  simp only [wordDeg, updateWord]
  have h : finSum (fun k : Fin n => deg (if k = pos then x else w k)) =
      finSum (fun k : Fin n => if k = pos then deg x else deg (w k)) :=
    finSum_congr (fun k => by split_ifs <;> rfl)
  rw [h]
  exact finSum_update (fun k => deg (w k)) pos (deg x)

private lemma prefixDeg_zero {d n : Nat} (deg : Fin d → Int) (w : Fin n → Fin d) :
    prefixDeg deg w 0 (Nat.zero_le n) = 0 := rfl

private lemma prefixDeg_cast {d m n : Nat} (deg : Fin d → Int) (h : m = n)
    (w : Fin m → Fin d) (r : Nat) (hr : r ≤ n) :
    prefixDeg deg (castWord h w) r hr = prefixDeg deg w r (by omega) := by
  subst h; rfl

private lemma prefixDeg_eq_of_prefix {d m n : Nat} (deg : Fin d → Int)
    (w₁ : Fin m → Fin d) (w₂ : Fin n → Fin d) (r : Nat) (hm : r ≤ m) (hn : r ≤ n)
    (h : ∀ k : Fin r, w₁ ⟨k.val, by omega⟩ = w₂ ⟨k.val, by omega⟩) :
    prefixDeg deg w₁ r hm = prefixDeg deg w₂ r hn := by
  simp only [prefixDeg]
  exact finSum_congr (fun k => congrArg deg (h k))

private lemma prefixDeg_add {d n : Nat} (deg : Fin d → Int) (w : Fin n → Fin d)
    (a b : Nat) (hab : a + b ≤ n) :
    prefixDeg deg w (a + b) hab =
      prefixDeg deg w a (by omega) +
      finSum (fun j : Fin b => deg (w ⟨a + j.val, by omega⟩)) := by
  simp only [prefixDeg]
  exact finSum_add_split (fun k : Fin (a + b) => deg (w ⟨k.val, by omega⟩))

private lemma prefixDeg_update_of_le {d n : Nat} (deg : Fin d → Int) (w : Fin n → Fin d)
    (pos : Fin n) (x : Fin d) (r : Nat) (hr : r ≤ n) (hle : r ≤ pos.val) :
    prefixDeg deg (updateWord w pos x) r hr = prefixDeg deg w r hr := by
  apply prefixDeg_eq_of_prefix
  intro k
  have hne : (⟨k.val, by omega⟩ : Fin n) ≠ pos := by
    intro h; have hv := congrArg Fin.val h; simp only at hv; omega
  simp [updateWord, hne]

private lemma prefixDeg_update_of_lt {d n : Nat} (deg : Fin d → Int) (w : Fin n → Fin d)
    (pos : Fin n) (x : Fin d) (r : Nat) (hr : r ≤ n) (hlt : pos.val < r) :
    prefixDeg deg (updateWord w pos x) r hr = prefixDeg deg w r hr - deg (w pos) + deg x := by
  simp only [prefixDeg, updateWord]
  have h1 : finSum (fun k : Fin r => deg (if (⟨k.val, by omega⟩ : Fin n) = pos then x else w ⟨k.val, by omega⟩)) =
      finSum (fun k : Fin r => if k = ⟨pos.val, hlt⟩ then deg x else deg (w ⟨k.val, by omega⟩)) := by
    apply finSum_congr
    intro k
    by_cases hk : k.val = pos.val
    · have h1 : (⟨k.val, by omega⟩ : Fin n) = pos := Fin.ext hk
      have h2 : k = ⟨pos.val, hlt⟩ := Fin.ext hk
      rw [if_pos h1, if_pos h2]
    · have h1 : (⟨k.val, by omega⟩ : Fin n) ≠ pos := fun h => hk (congrArg Fin.val h)
      have h2 : k ≠ ⟨pos.val, hlt⟩ := fun h => hk (congrArg Fin.val h)
      simp [h1, h2]
  rw [h1, finSum_update (fun k : Fin r => deg (w ⟨k.val, by omega⟩)) ⟨pos.val, hlt⟩ (deg x)]

private lemma wordDeg_split3 {d l n r : Nat} (deg : Fin d → Int) (w : Fin (l + n + r) → Fin d) :
    wordDeg deg w =
      prefixDeg deg w l (by omega) +
      wordDeg deg (fun k : Fin n => w ⟨l + k.val, by omega⟩) +
      finSum (fun k : Fin r => deg (w ⟨l + n + k.val, by omega⟩)) := by
  simp only [wordDeg, prefixDeg]
  rw [finSum_add_split (a := l + n) (b := r)]
  rw [finSum_add_split (a := l) (b := n)]

private lemma wordDeg_replace_slot {d l n r : Nat} (deg : Fin d → Int)
    (w : Fin (l + n + r) → Fin d) (c : Fin d) :
    let u : Fin (l + 1 + r) → Fin d := fun k =>
      if h1 : k.val < l then w ⟨k.val, by omega⟩
      else if h2 : k.val = l then c
      else w ⟨k.val - 1 + n, by omega⟩
    let v : Fin n → Fin d := fun k => w ⟨l + k.val, by omega⟩
    wordDeg deg u + wordDeg deg v - deg c = wordDeg deg w := by
  intro u v
  have hu := wordDeg_split3 deg u
  have hw := wordDeg_split3 deg w
  have hp : prefixDeg deg u l (by omega) = prefixDeg deg w l (by omega) := by
    apply prefixDeg_eq_of_prefix
    intro k
    simp [u, k.isLt]
  have hm : wordDeg deg (fun k : Fin 1 => u ⟨l + k.val, by omega⟩) = deg c := by
    simp only [wordDeg, finSum_one]
    simp [u]
  have hs : finSum (fun k : Fin r => deg (u ⟨l + 1 + k.val, by omega⟩)) =
      finSum (fun k : Fin r => deg (w ⟨l + n + k.val, by omega⟩)) := by
    apply finSum_congr
    intro k
    have h1 : ¬ (l + 1 + k.val < l) := by omega
    have h2 : ¬ (l + 1 + k.val = l) := by omega
    simp only [u, h1, h2, ↓reduceDIte]
    congr 2; apply Fin.ext; simp only; omega
  rw [hu, hp, hm, hs, hw]
  ring


/-! ## Section 2: dg Operad Axioms for CoEnd_V -/

private lemma coEndComp_seq_assoc {d : Nat} {K : Type*} [CommRing K]
    (deg : Fin d → Int) (l₁ l₂ k r₂ r₁ : Nat)
    (f : CoEnd d (l₁ + 1 + r₁) K) (g : CoEnd d (l₂ + 1 + r₂) K) (h : CoEnd d k K) :
    castCoEnd (by omega)
      (coEndComp deg (l₁ + l₂) k (r₂ + r₁)
        (castCoEnd (by omega) (coEndComp deg l₁ (l₂ + 1 + r₂) r₁ f g)) h) =
    coEndComp deg l₁ (l₂ + k + r₂) r₁ f (coEndComp deg l₂ k r₂ g h) := by
  funext b w
  simp only [castCoEnd, coEndComp]
  rw [finSum_congr (fun c₂ => by rw [← finSum_mul_left, ← finSum_mul_right])]
  rw [finSum_comm]
  apply finSum_congr
  intro c₁
  rw [← finSum_mul_left]
  apply finSum_congr
  intro c₂
  let wC : Fin (l₁ + l₂ + k + (r₂ + r₁)) → Fin d := castWord (by omega) w
  let wmid : Fin (l₁ + l₂ + 1 + (r₂ + r₁)) → Fin d := fun j =>
    if h3 : j.val < l₁ + l₂ then wC ⟨j.val, by omega⟩
    else if h4 : j.val = l₁ + l₂ then c₂
    else wC ⟨j.val - 1 + k, by omega⟩
  let wmidC : Fin (l₁ + (l₂ + 1 + r₂) + r₁) → Fin d := castWord (by omega) wmid
  let vbig : Fin (l₂ + k + r₂) → Fin d := fun j => w ⟨l₁ + j.val, by omega⟩
  let u₁ : Fin (l₁ + 1 + r₁) → Fin d := fun i =>
    if h1 : i.val < l₁ then w ⟨i.val, by omega⟩
    else if h2 : i.val = l₁ then c₁
    else w ⟨i.val - 1 + (l₂ + k + r₂), by omega⟩
  let u₂ : Fin (l₂ + 1 + r₂) → Fin d := fun i =>
    if h1 : i.val < l₂ then w ⟨l₁ + i.val, by omega⟩
    else if h2 : i.val = l₂ then c₂
    else w ⟨l₁ + (i.val - 1 + k), by omega⟩
  let u₃ : Fin k → Fin d := fun i => w ⟨l₁ + l₂ + i.val, by omega⟩
  have huf : (fun i : Fin (l₁ + 1 + r₁) =>
      if h1 : i.val < l₁ then wmidC ⟨i.val, by omega⟩
      else if h2 : i.val = l₁ then c₁
      else wmidC ⟨i.val - 1 + (l₂ + 1 + r₂), by omega⟩) = u₁ := by
    funext ⟨i, hi⟩
    simp only [u₁, wmidC, wmid, wC, castWord, Fin.cast]
    by_cases h1 : i < l₁
    · have h3 : i < l₁ + l₂ := by omega
      rw [dif_pos h1, dif_pos h3, dif_pos h1]
    · by_cases h2 : i = l₁
      · rw [dif_neg h1, dif_pos h2, dif_neg h1, dif_pos h2]
      · have h3 : ¬ (i - 1 + (l₂ + 1 + r₂) < l₁ + l₂) := by omega
        have h4 : ¬ (i - 1 + (l₂ + 1 + r₂) = l₁ + l₂) := by omega
        rw [dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4, dif_neg h1, dif_neg h2]
        congr 1; apply Fin.ext; simp only; omega
  have hug : (fun i : Fin (l₂ + 1 + r₂) => wmidC ⟨l₁ + i.val, by omega⟩) = u₂ := by
    funext ⟨i, hi⟩
    simp only [u₂, wmidC, wmid, wC, castWord, Fin.cast]
    by_cases h1 : i < l₂
    · have h3 : l₁ + i < l₁ + l₂ := by omega
      rw [dif_pos h3, dif_pos h1]
    · by_cases h2 : i = l₂
      · have h3 : ¬ (l₁ + i < l₁ + l₂) := by omega
        have h4 : l₁ + i = l₁ + l₂ := by omega
        rw [dif_neg h3, dif_pos h4, dif_neg h1, dif_pos h2]
      · have h3 : ¬ (l₁ + i < l₁ + l₂) := by omega
        have h4 : ¬ (l₁ + i = l₁ + l₂) := by omega
        rw [dif_neg h3, dif_neg h4, dif_neg h1, dif_neg h2]
        congr 1; apply Fin.ext; simp only; omega
  have huhL : (fun i : Fin k => wC ⟨l₁ + l₂ + i.val, by omega⟩) = u₃ := by
    funext ⟨i, hi⟩; rfl
  have huhR : (fun i : Fin k => vbig ⟨l₂ + i.val, by omega⟩) = u₃ := by
    funext ⟨i, hi⟩; simp only [vbig, u₃]; congr 1; apply Fin.ext; simp only; omega
  change koszulSign (coEndDeg deg b wmid + prefixDeg deg wC (l₁ + l₂) (by omega))
      (coEndDeg deg c₂ (fun i : Fin k => wC ⟨l₁ + l₂ + i.val, by omega⟩)) *
    (koszulSign (coEndDeg deg b (fun i : Fin (l₁ + 1 + r₁) =>
        if h1 : i.val < l₁ then wmidC ⟨i.val, by omega⟩
        else if h2 : i.val = l₁ then c₁
        else wmidC ⟨i.val - 1 + (l₂ + 1 + r₂), by omega⟩) +
      prefixDeg deg wmidC l₁ (by omega))
      (coEndDeg deg c₁ (fun i : Fin (l₂ + 1 + r₂) => wmidC ⟨l₁ + i.val, by omega⟩)) *
      f b _ * g c₁ _) * h c₂ _ =
    koszulSign (coEndDeg deg b u₁ + prefixDeg deg w l₁ (by omega)) (coEndDeg deg c₁ vbig) *
      f b u₁ *
      (koszulSign (coEndDeg deg c₁ u₂ + prefixDeg deg vbig l₂ (by omega))
        (coEndDeg deg c₂ (fun i : Fin k => vbig ⟨l₂ + i.val, by omega⟩)) * g c₁ u₂ * h c₂ _)
  rw [huf, hug, huhL, huhR]
  have hwmid_deg : wordDeg deg wmid = wordDeg deg u₁ + wordDeg deg u₂ - deg c₁ := by
    have hcast : wordDeg deg wmidC = wordDeg deg wmid := wordDeg_cast deg _ wmid
    rw [← hcast]
    have hrep := wordDeg_replace_slot deg wmidC c₁
    simp only at hrep
    rw [huf, hug] at hrep
    exact hrep.symm
  have hvbig_deg : wordDeg deg vbig = wordDeg deg u₂ + wordDeg deg u₃ - deg c₂ := by
    have hrep := wordDeg_replace_slot deg vbig c₂
    simp only at hrep
    have h1 : (fun i : Fin (l₂ + 1 + r₂) =>
        if h1 : i.val < l₂ then vbig ⟨i.val, by omega⟩
        else if h2 : i.val = l₂ then c₂
        else vbig ⟨i.val - 1 + k, by omega⟩) = u₂ := rfl
    rw [h1, huhR] at hrep
    exact hrep.symm
  have hp1 : prefixDeg deg wmidC l₁ (by omega) = prefixDeg deg w l₁ (by omega) := by
    apply prefixDeg_eq_of_prefix
    intro ⟨j, hj⟩
    have hj' : j < l₁ + l₂ := by omega
    simp only [wmidC, wmid, wC, castWord, Fin.cast]
    rw [dif_pos hj']
  have hp12 : prefixDeg deg wC (l₁ + l₂) (by omega) =
      prefixDeg deg w l₁ (by omega) + prefixDeg deg vbig l₂ (by omega) := by
    rw [prefixDeg_cast, prefixDeg_add]
    rfl
  have hsign :
      koszulSign (K := K) (coEndDeg deg b wmid + prefixDeg deg wC (l₁ + l₂) (by omega)) (coEndDeg deg c₂ u₃) *
      koszulSign (coEndDeg deg b u₁ + prefixDeg deg wmidC l₁ (by omega)) (coEndDeg deg c₁ u₂) =
      koszulSign (coEndDeg deg b u₁ + prefixDeg deg w l₁ (by omega)) (coEndDeg deg c₁ vbig) *
      koszulSign (coEndDeg deg c₁ u₂ + prefixDeg deg vbig l₂ (by omega)) (coEndDeg deg c₂ u₃) := by
    rw [hp1, hp12]
    simp only [coEndDeg, hwmid_deg, hvbig_deg]
    rw [koszulSign_mul_pair, koszulSign_mul_pair]
    congr 1
    ring
  calc
    koszulSign (coEndDeg deg b wmid + prefixDeg deg wC (l₁ + l₂) (by omega)) (coEndDeg deg c₂ u₃) *
      (koszulSign (coEndDeg deg b u₁ + prefixDeg deg wmidC l₁ (by omega)) (coEndDeg deg c₁ u₂) *
        f b u₁ * g c₁ u₂) * h c₂ u₃
      = (koszulSign (coEndDeg deg b wmid + prefixDeg deg wC (l₁ + l₂) (by omega)) (coEndDeg deg c₂ u₃) *
          koszulSign (coEndDeg deg b u₁ + prefixDeg deg wmidC l₁ (by omega)) (coEndDeg deg c₁ u₂)) *
        f b u₁ * g c₁ u₂ * h c₂ u₃ := by ring
    _ = (koszulSign (coEndDeg deg b u₁ + prefixDeg deg w l₁ (by omega)) (coEndDeg deg c₁ vbig) *
        koszulSign (coEndDeg deg c₁ u₂ + prefixDeg deg vbig l₂ (by omega)) (coEndDeg deg c₂ u₃)) *
        f b u₁ * g c₁ u₂ * h c₂ u₃ := by rw [hsign]
    _ = koszulSign (coEndDeg deg b u₁ + prefixDeg deg w l₁ (by omega)) (coEndDeg deg c₁ vbig) *
        f b u₁ *
        (koszulSign (coEndDeg deg c₁ u₂ + prefixDeg deg vbig l₂ (by omega)) (coEndDeg deg c₂ u₃) *
          g c₁ u₂ * h c₂ u₃) := by ring

private lemma coEndComp_par_assoc {d : Nat} {K : Type*} [CommRing K]
    (deg : Fin d → Int) (l n mid k r : Nat) (dg dh : Int)
    (f : CoEnd d (l + 1 + mid + 1 + r) K) (g : CoEnd d n K) (h : CoEnd d k K)
    (hg : IsHomCoEnd deg dg g) (hh : IsHomCoEnd deg dh h) (b : Fin d)
    (w : Fin (l + n + mid + k + r) → Fin d) :
    coEndComp deg (l + n + mid) k r
      (castCoEnd (by omega) (coEndComp deg l n (mid + 1 + r)
        (castCoEnd (by omega) f) g)) h b w =
    koszulSign dg dh *
      castCoEnd (by omega)
        (coEndComp deg l n (mid + k + r)
          (castCoEnd (by omega) (coEndComp deg (l + 1 + mid) k r f h)) g) b w := by
  simp only [castCoEnd, coEndComp]
  rw [finSum_congr (fun c₂ => by rw [← finSum_mul_left, ← finSum_mul_right])]
  rw [finSum_comm]
  rw [← finSum_mul_left]
  apply finSum_congr
  intro c₁
  rw [← finSum_mul_left, ← finSum_mul_right, ← finSum_mul_left]
  apply finSum_congr
  intro c₂
  let u_f : Fin (l + 1 + mid + 1 + r) → Fin d := fun i =>
    if h1 : i.val < l then w ⟨i.val, by omega⟩
    else if h2 : i.val = l then c₁
    else if h3 : i.val < l + 1 + mid then w ⟨i.val - 1 + n, by omega⟩
    else if h4 : i.val = l + 1 + mid then c₂
    else w ⟨i.val - 2 + n + k, by omega⟩
  let u_g : Fin n → Fin d := fun i => w ⟨l + i.val, by omega⟩
  let u_h : Fin k → Fin d := fun i => w ⟨l + n + mid + i.val, by omega⟩
  let wL : Fin (l + n + mid + 1 + r) → Fin d := fun i =>
    if h1 : i.val < l + n + mid then w ⟨i.val, by omega⟩
    else if h2 : i.val = l + n + mid then c₂
    else w ⟨i.val - 1 + k, by omega⟩
  let wLC : Fin (l + n + (mid + 1 + r)) → Fin d := castWord (by omega) wL
  let wC : Fin (l + n + (mid + k + r)) → Fin d := castWord (by omega) w
  let wR : Fin (l + 1 + (mid + k + r)) → Fin d := fun i =>
    if h1 : i.val < l then wC ⟨i.val, by omega⟩
    else if h2 : i.val = l then c₁
    else wC ⟨i.val - 1 + n, by omega⟩
  let wRC : Fin (l + 1 + mid + k + r) → Fin d := castWord (by omega) wR
  let uL : Fin (l + 1 + (mid + 1 + r)) → Fin d := fun i =>
    if h1 : i.val < l then wLC ⟨i.val, by omega⟩
    else if h2 : i.val = l then c₁
    else wLC ⟨i.val - 1 + n, by omega⟩
  have hufL : castWord (by omega) uL = u_f := by
    funext ⟨i, hi⟩
    simp only [u_f, uL, wLC, wL, castWord, Fin.cast]
    by_cases h1 : i < l
    · have h1' : i < l + n + mid := by omega
      rw [dif_pos h1, dif_pos h1', dif_pos h1]
    · by_cases h2 : i = l
      · rw [dif_neg h1, dif_pos h2, dif_neg h1, dif_pos h2]
      · by_cases h3 : i < l + 1 + mid
        · have h3' : i - 1 + n < l + n + mid := by omega
          rw [dif_neg h1, dif_neg h2, dif_pos h3', dif_neg h1, dif_neg h2, dif_pos h3]
        · by_cases h4 : i = l + 1 + mid
          · have h3' : ¬ (i - 1 + n < l + n + mid) := by omega
            have h4' : i - 1 + n = l + n + mid := by omega
            rw [dif_neg h1, dif_neg h2, dif_neg h3', dif_pos h4', dif_neg h1, dif_neg h2, dif_neg h3, dif_pos h4]
          · have h3' : ¬ (i - 1 + n < l + n + mid) := by omega
            have h4' : ¬ (i - 1 + n = l + n + mid) := by omega
            rw [dif_neg h1, dif_neg h2, dif_neg h3', dif_neg h4', dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4]
            congr 1; apply Fin.ext; simp only; omega
  have hufR : (fun i : Fin (l + 1 + mid + 1 + r) =>
      if h1 : i.val < l + 1 + mid then wRC ⟨i.val, by omega⟩
      else if h2 : i.val = l + 1 + mid then c₂
      else wRC ⟨i.val - 1 + k, by omega⟩) = u_f := by
    funext ⟨i, hi⟩
    simp only [u_f, wRC, wR, wC, castWord, Fin.cast]
    by_cases h1 : i < l
    · have h1' : i < l + 1 + mid := by omega
      rw [dif_pos h1', dif_pos h1, dif_pos h1]
    · by_cases h2 : i = l
      · have h1' : i < l + 1 + mid := by omega
        rw [dif_pos h1', dif_neg h1, dif_pos h2, dif_neg h1, dif_pos h2]
      · by_cases h3 : i < l + 1 + mid
        · rw [dif_pos h3, dif_neg h1, dif_neg h2, dif_neg h1, dif_neg h2, dif_pos h3]
        · by_cases h4 : i = l + 1 + mid
          · rw [dif_neg h3, dif_pos h4, dif_neg h1, dif_neg h2, dif_neg h3, dif_pos h4]
          · have h1' : ¬ (i - 1 + k < l) := by omega
            have h2' : ¬ (i - 1 + k = l) := by omega
            rw [dif_neg h3, dif_neg h4, dif_neg h1', dif_neg h2', dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4]
            congr 1; apply Fin.ext; simp only; omega
  have hugL : (fun i : Fin n => wLC ⟨l + i.val, by omega⟩) = u_g := by
    funext ⟨i, hi⟩
    have hlt : l + i < l + n + mid := by omega
    simp only [wLC, wL, u_g, castWord, Fin.cast]
    rw [dif_pos hlt]
  have hugR : (fun i : Fin n => wC ⟨l + i.val, by omega⟩) = u_g := rfl
  have huhR : (fun i : Fin k => wRC ⟨l + 1 + mid + i.val, by omega⟩) = u_h := by
    funext ⟨i, hi⟩
    have h1 : ¬ (l + 1 + mid + i < l) := by omega
    have h2 : ¬ (l + 1 + mid + i = l) := by omega
    simp only [wRC, wR, wC, u_h, castWord, Fin.cast]
    rw [dif_neg h1, dif_neg h2]
    congr 1; apply Fin.ext; simp only; omega
  change koszulSign (coEndDeg deg b wL + prefixDeg deg w (l + n + mid) (by omega))
      (coEndDeg deg c₂ u_h) *
    (koszulSign (coEndDeg deg b uL + prefixDeg deg wLC l (by omega))
      (coEndDeg deg c₁ (fun i : Fin n => wLC ⟨l + i.val, by omega⟩)) *
      f b (castWord (by omega) uL) * g c₁ (fun i : Fin n => wLC ⟨l + i.val, by omega⟩)) *
    h c₂ u_h =
    koszulSign dg dh *
      (koszulSign (coEndDeg deg b wR + prefixDeg deg wC l (by omega))
        (coEndDeg deg c₁ (fun i : Fin n => wC ⟨l + i.val, by omega⟩)) *
      (koszulSign (coEndDeg deg b (fun i : Fin (l + 1 + mid + 1 + r) =>
          if h1 : i.val < l + 1 + mid then wRC ⟨i.val, by omega⟩
          else if h2 : i.val = l + 1 + mid then c₂
          else wRC ⟨i.val - 1 + k, by omega⟩) +
        prefixDeg deg wRC (l + 1 + mid) (by omega))
        (coEndDeg deg c₂ (fun i : Fin k => wRC ⟨l + 1 + mid + i.val, by omega⟩)) *
        f b _ * h c₂ _) * g c₁ _)
  have huL_deg : wordDeg deg uL = wordDeg deg u_f := by
    rw [← hufL, wordDeg_cast]
  rw [hufL, hufR, hugL, hugR, huhR]
  by_cases hg0 : g c₁ u_g = 0
  · simp [hg0]
  by_cases hh0 : h c₂ u_h = 0
  · simp [hh0]
  have hdg : coEndDeg deg c₁ u_g = dg := by
    by_contra hne; exact hg0 (hg c₁ u_g hne)
  have hdh : coEndDeg deg c₂ u_h = dh := by
    by_contra hne; exact hh0 (hh c₂ u_h hne)
  have hwL_deg : wordDeg deg wL = wordDeg deg u_f + wordDeg deg u_g - deg c₁ := by
    have hc : wordDeg deg wLC = wordDeg deg wL := wordDeg_cast deg _ wL
    rw [← hc]
    have hrep := wordDeg_replace_slot deg wLC c₁
    simp only at hrep
    change wordDeg deg uL + wordDeg deg (fun i : Fin n => wLC ⟨l + i.val, by omega⟩) - deg c₁ = wordDeg deg wLC at hrep
    rw [huL_deg, hugL] at hrep
    exact hrep.symm
  have hwR_deg : wordDeg deg wR = wordDeg deg u_f + wordDeg deg u_h - deg c₂ := by
    have hc : wordDeg deg wRC = wordDeg deg wR := wordDeg_cast deg _ wR
    rw [← hc]
    have hrep := wordDeg_replace_slot deg wRC c₂
    simp only at hrep
    rw [hufR, huhR] at hrep
    exact hrep.symm
  have hpL1 : prefixDeg deg wLC l (by omega) = prefixDeg deg w l (by omega) := by
    apply prefixDeg_eq_of_prefix
    intro ⟨j, hj⟩
    have hj' : j < l + n + mid := by omega
    simp only [wLC, wL, castWord, Fin.cast]
    rw [dif_pos hj']
  have hpR1 : prefixDeg deg wC l (by omega) = prefixDeg deg w l (by omega) := by
    rw [prefixDeg_cast]
  have hpMid : prefixDeg deg w (l + n + mid) (by omega) =
      prefixDeg deg w l (by omega) + wordDeg deg u_g +
      finSum (fun j : Fin mid => deg (w ⟨l + n + j.val, by omega⟩)) := by
    rw [prefixDeg_add (a := l + n) (b := mid), prefixDeg_add (a := l) (b := n)]
    rfl
  have hpR2 : prefixDeg deg wRC (l + 1 + mid) (by omega) =
      prefixDeg deg w l (by omega) + deg c₁ +
      finSum (fun j : Fin mid => deg (w ⟨l + n + j.val, by omega⟩)) := by
    rw [prefixDeg_add (a := l + 1) (b := mid), prefixDeg_add (a := l) (b := 1)]
    have h1 : prefixDeg deg wRC l (by omega) = prefixDeg deg w l (by omega) := by
      apply prefixDeg_eq_of_prefix
      intro ⟨j, hj⟩
      simp only [wRC, wR, wC, castWord, Fin.cast]
      rw [dif_pos hj]
    have h2 : finSum (fun j : Fin 1 => deg (wRC ⟨l + j.val, by omega⟩)) = deg c₁ := by
      rw [finSum_one]
      simp only [wRC, wR, castWord, Fin.cast]
      have hlt : ¬ (l + (0 : Fin 1).val < l) := by omega
      have heq : l + (0 : Fin 1).val = l := by omega
      rw [dif_neg hlt, dif_pos heq]
    have h3 : finSum (fun j : Fin mid => deg (wRC ⟨l + 1 + j.val, by omega⟩)) =
        finSum (fun j : Fin mid => deg (w ⟨l + n + j.val, by omega⟩)) := by
      apply finSum_congr
      intro ⟨j, hj⟩
      have h1' : ¬ (l + 1 + j < l) := by omega
      have h2' : ¬ (l + 1 + j = l) := by omega
      simp only [wRC, wR, wC, castWord, Fin.cast]
      rw [dif_neg h1', dif_neg h2']
      congr 2; apply Fin.ext; simp only; omega
    rw [h1, h2, h3]
  have hsign :
      koszulSign (K := K) (coEndDeg deg b wL + prefixDeg deg w (l + n + mid) (by omega)) (coEndDeg deg c₂ u_h) *
      koszulSign (coEndDeg deg b uL + prefixDeg deg wLC l (by omega)) (coEndDeg deg c₁ u_g) =
      koszulSign dg dh *
      (koszulSign (coEndDeg deg b wR + prefixDeg deg wC l (by omega)) (coEndDeg deg c₁ u_g) *
       koszulSign (coEndDeg deg b u_f + prefixDeg deg wRC (l + 1 + mid) (by omega))
        (coEndDeg deg c₂ u_h)) := by
    rw [← hdg, ← hdh, hpL1, hpR1, hpMid, hpR2]
    simp only [coEndDeg, huL_deg, hwL_deg, hwR_deg]
    rw [koszulSign_mul_pair, koszulSign_mul_pair, koszulSign_mul_pair]
    apply koszulSign_parity_eq
    set P := prefixDeg deg w l (by omega)
    set M := finSum (fun j : Fin mid => deg (w ⟨l + n + j.val, by omega⟩))
    have hdiff2 :
        ((wordDeg deg u_f + wordDeg deg u_g - deg c₁ - deg b + (P + wordDeg deg u_g + M)) *
            (wordDeg deg u_h - deg c₂) +
          (wordDeg deg u_f - deg b + P) * (wordDeg deg u_g - deg c₁)) -
        ((wordDeg deg u_g - deg c₁) * (wordDeg deg u_h - deg c₂) +
          ((wordDeg deg u_f + wordDeg deg u_h - deg c₂ - deg b + P) * (wordDeg deg u_g - deg c₁) +
           (wordDeg deg u_f - deg b + (P + deg c₁ + M)) * (wordDeg deg u_h - deg c₂)) * 1) =
        2 * (wordDeg deg u_g - deg c₁) * (wordDeg deg u_h - deg c₂) -
        2 * (wordDeg deg u_g - deg c₁) * (wordDeg deg u_h - deg c₂) := by ring
    omega
  calc
    koszulSign (coEndDeg deg b wL + prefixDeg deg w (l + n + mid) (by omega)) (coEndDeg deg c₂ u_h) *
      (koszulSign (coEndDeg deg b uL + prefixDeg deg wLC l (by omega)) (coEndDeg deg c₁ u_g) *
        f b u_f * g c₁ u_g) * h c₂ u_h
      = (koszulSign (coEndDeg deg b wL + prefixDeg deg w (l + n + mid) (by omega)) (coEndDeg deg c₂ u_h) *
          koszulSign (coEndDeg deg b uL + prefixDeg deg wLC l (by omega)) (coEndDeg deg c₁ u_g)) *
        f b u_f * g c₁ u_g * h c₂ u_h := by ring
    _ = koszulSign dg dh *
        (koszulSign (coEndDeg deg b wR + prefixDeg deg wC l (by omega)) (coEndDeg deg c₁ u_g) *
         koszulSign (coEndDeg deg b u_f + prefixDeg deg wRC (l + 1 + mid) (by omega))
          (coEndDeg deg c₂ u_h)) * f b u_f * g c₁ u_g * h c₂ u_h := by rw [hsign]
    _ = koszulSign dg dh *
        (koszulSign (coEndDeg deg b wR + prefixDeg deg wC l (by omega)) (coEndDeg deg c₁ u_g) *
          (koszulSign (coEndDeg deg b u_f + prefixDeg deg wRC (l + 1 + mid) (by omega))
            (coEndDeg deg c₂ u_h) * f b u_f * h c₂ u_h) * g c₁ u_g) := by ring

private lemma coEndComp_unit_left {d n : Nat} {K : Type*} [CommRing K]
    (deg : Fin d → Int) (f : CoEnd d n K) :
    castCoEnd (by omega) (coEndComp deg 0 n 0 (coEndUnit d K) f) = f := by
  funext b w
  simp only [castCoEnd, coEndComp, coEndUnit]
  let wC : Fin (0 + n + 0) → Fin d := castWord (by omega) w
  have hcongr :
      finSum (fun c : Fin d =>
        koszulSign
          (coEndDeg deg b (fun k : Fin (0 + 1 + 0) =>
            if h1 : k.val < 0 then wC ⟨k.val, by omega⟩
            else if h2 : k.val = 0 then c
            else wC ⟨k.val - 1 + n, by omega⟩) +
            prefixDeg deg wC 0 (by omega))
          (coEndDeg deg c (fun k : Fin n => wC ⟨0 + k.val, by omega⟩)) *
        (if (fun k : Fin (0 + 1 + 0) =>
            if h1 : k.val < 0 then wC ⟨k.val, by omega⟩
            else if h2 : k.val = 0 then c
            else wC ⟨k.val - 1 + n, by omega⟩) 0 = b then (1 : K) else 0) *
        f c (fun k : Fin n => wC ⟨0 + k.val, by omega⟩)) =
      finSum (fun c : Fin d => if c = b then f c w else 0) := by
    apply finSum_congr
    intro c
    have hu : (fun k : Fin (0 + 1 + 0) =>
        if h1 : k.val < 0 then wC ⟨k.val, by omega⟩
        else if h2 : k.val = 0 then c
        else wC ⟨k.val - 1 + n, by omega⟩) = fun _ => c := by
      funext ⟨k, hk⟩
      have h1 : ¬ (k < 0) := by omega
      have h2 : k = 0 := by omega
      simp only; rw [dif_neg h1, dif_pos h2]
    have hv : (fun k : Fin n => wC ⟨0 + k.val, by omega⟩) = w := by
      funext ⟨k, hk⟩; simp [wC, castWord, Fin.cast]
    simp only [hu, hv, prefixDeg_zero, add_zero]
    by_cases hcb : c = b
    · subst hcb
      have hdeg : coEndDeg deg c (fun _ : Fin 1 => c) = 0 := by
        simp [coEndDeg, wordDeg, finSum_one]
      rw [hdeg, koszulSign_zero_left]
      simp
    · simp [hcb]
  exact hcongr.trans (finSum_ite_eq b (fun c => f c w))

private lemma coEndComp_unit_right {d l r : Nat} {K : Type*} [CommRing K]
    (deg : Fin d → Int) (f : CoEnd d (l + 1 + r) K) :
    coEndComp deg l 1 r f (coEndUnit d K) = f := by
  funext b w
  simp only [coEndComp, coEndUnit]
  have hw0 : ∀ c : Fin d,
      (fun k : Fin (l + 1 + r) =>
        if h1 : k.val < l then w ⟨k.val, by omega⟩
        else if h2 : k.val = l then c
        else w ⟨k.val - 1 + 1, by omega⟩) = updateWord w ⟨l, by omega⟩ c := by
    intro c
    funext ⟨k, hk⟩
    simp only [updateWord]
    by_cases h1 : k < l
    · have hne : (⟨k, hk⟩ : Fin (l + 1 + r)) ≠ ⟨l, by omega⟩ := by
        intro h; have hv := congrArg Fin.val h; simp only at hv; omega
      simp [h1, hne]
    · by_cases h2 : k = l
      · have heq : (⟨k, hk⟩ : Fin (l + 1 + r)) = ⟨l, by omega⟩ := Fin.ext h2
        rw [dif_neg h1, dif_pos h2, if_pos heq]
      · have hne : (⟨k, hk⟩ : Fin (l + 1 + r)) ≠ ⟨l, by omega⟩ := by
          intro h; have hv := congrArg Fin.val h; simp only at hv; exact h2 hv
        simp only [h1, h2, hne, ↓reduceDIte, ↓reduceIte]
        congr 1; apply Fin.ext; simp only; omega
  have hcongr :
      finSum (fun c : Fin d =>
        koszulSign
          (coEndDeg deg b (fun k : Fin (l + 1 + r) =>
            if h1 : k.val < l then w ⟨k.val, by omega⟩
            else if h2 : k.val = l then c
            else w ⟨k.val - 1 + 1, by omega⟩) + prefixDeg deg w l (by omega))
          (coEndDeg deg c (fun k : Fin 1 => w ⟨l + k.val, by omega⟩)) *
        f b (fun k : Fin (l + 1 + r) =>
            if h1 : k.val < l then w ⟨k.val, by omega⟩
            else if h2 : k.val = l then c
            else w ⟨k.val - 1 + 1, by omega⟩) *
        (if w ⟨l + (0 : Fin 1).val, by omega⟩ = c then (1 : K) else 0)) =
      finSum (fun c : Fin d => if w ⟨l, by omega⟩ = c then f b w else 0) := by
    apply finSum_congr
    intro c
    rw [hw0 c]
    have hv0 : (⟨l + (0 : Fin 1).val, by omega⟩ : Fin (l + 1 + r)) = ⟨l, by omega⟩ := by ext; simp
    rw [hv0]
    by_cases hcw : w ⟨l, by omega⟩ = c
    · subst hcw
      have hupd : updateWord w ⟨l, by omega⟩ (w ⟨l, by omega⟩) = w := by
        funext k; simp only [updateWord]; split_ifs with h
        · rw [h]
        · rfl
      have hdeg : coEndDeg deg (w ⟨l, by omega⟩) (fun k : Fin 1 => w ⟨l + k.val, by omega⟩) = 0 := by
        simp only [coEndDeg, wordDeg, finSum_one, hv0]; ring
      rw [hupd, hdeg, koszulSign_zero_right]
      simp
    · simp [hcw]
  rw [hcongr, finSum_ite_eq' (w ⟨l, by omega⟩) (fun _ => f b w)]

/-! ## Section 3: Supertrace Pairing Chain Complex Isomorphism -/

private lemma strPairing_diff {d n : Nat} {K : Type*} [CommRing K]
    (V : FinChainComplex d K) (dp : Int) (phi : EndC d n K) (f : CoEnd d n K)
    (hphi : IsHomEndC V.deg dp phi) (hf : IsHomCoEnd V.deg (1 - dp) f) :
    strPairing V.deg (diffEndC V n phi) f =
    -(koszulSign dp 1) * strPairing V.deg phi (diffCoEnd V n f) := by
  simp only [strPairing, diffEndC, diffCoEnd]
  have hL :
      wordSum d n (fun w => finSum (fun b =>
        koszulSign (V.deg b) 1 *
          (finSum (fun x => V.diff b x * phi w x) -
           finSum (fun r : Fin n =>
             koszulSign (prefixDeg V.deg w r.val (by omega)) 1 *
               finSum (fun x => koszulSign (endCDeg V.deg (updateWord w r x) b) 1 *
                 V.diff x (w r) * phi (updateWord w r x) b))) * f b w)) =
      wordSum d n (fun w => finSum (fun b => finSum (fun x =>
        koszulSign (V.deg b) 1 * V.diff b x * phi w x * f b w))) -
      finSum (fun r : Fin n => wordSum d n (fun w => finSum (fun b => finSum (fun x =>
        koszulSign (V.deg b) 1 * koszulSign (prefixDeg V.deg w r.val (by omega)) 1 *
          koszulSign (endCDeg V.deg (updateWord w r x) b) 1 *
          V.diff x (w r) * phi (updateWord w r x) b * f b w)))) := by
    rw [wordSum_congr (fun w => finSum_congr (fun b => by
      rw [mul_sub, sub_mul, ← finSum_mul_left, ← finSum_mul_right, ← finSum_mul_left, ← finSum_mul_right]))]
    rw [wordSum_congr (fun w => finSum_sub _ _), wordSum_sub]
    congr 1
    · apply wordSum_congr; intro w; apply finSum_congr; intro b
      apply finSum_congr; intro x; ring
    · rw [wordSum_congr (fun w => finSum_congr (fun b => by
        rw [finSum_congr (fun r => by
          rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_mul_right])]))]
      rw [wordSum_congr (fun w => finSum_comm _), wordSum_finSum_comm]
      apply finSum_congr; intro r; apply wordSum_congr; intro w; apply finSum_congr; intro b
      apply finSum_congr; intro x; ring
  have hR :
      -(koszulSign dp 1) *
        wordSum d n (fun w => finSum (fun b =>
          koszulSign (V.deg b) 1 * phi w b *
            (finSum (fun r : Fin n =>
               koszulSign (prefixDeg V.deg w r.val (by omega)) 1 *
                 finSum (fun x => V.diff (w r) x * f b (updateWord w r x))) -
             finSum (fun x =>
               koszulSign (coEndDeg V.deg x w) 1 * V.diff x b * f x w)))) =
      wordSum d n (fun w => finSum (fun b => finSum (fun x =>
        koszulSign dp 1 * koszulSign (V.deg b) 1 * koszulSign (coEndDeg V.deg x w) 1 *
          V.diff x b * phi w b * f x w))) -
      finSum (fun r : Fin n => wordSum d n (fun w => finSum (fun b => finSum (fun x =>
        koszulSign dp 1 * koszulSign (V.deg b) 1 *
          koszulSign (prefixDeg V.deg w r.val (by omega)) 1 *
          V.diff (w r) x * phi w b * f b (updateWord w r x))))) := by
    rw [wordSum_congr (fun w => finSum_congr (fun b => by
      rw [mul_sub, ← finSum_mul_left, ← finSum_mul_left]))]
    rw [wordSum_congr (fun w => finSum_sub _ _), wordSum_sub]
    have hmul : ∀ A B : K, -(koszulSign dp 1) * (A - B) = koszulSign dp 1 * B - koszulSign dp 1 * A := by
      intro A B; ring
    rw [hmul]
    congr 1
    · rw [← wordSum_mul_left]
      apply wordSum_congr; intro w
      rw [← finSum_mul_left]
      apply finSum_congr; intro b
      rw [← finSum_mul_left]
      apply finSum_congr; intro x; ring
    · rw [wordSum_congr (fun w => finSum_congr (fun b => by
        rw [finSum_congr (fun r => by rw [← finSum_mul_left, ← finSum_mul_left])]))]
      rw [wordSum_congr (fun w => finSum_comm _), wordSum_finSum_comm, ← finSum_mul_left]
      apply finSum_congr; intro r
      rw [← wordSum_mul_left]
      apply wordSum_congr; intro w
      rw [← finSum_mul_left]
      apply finSum_congr; intro b
      rw [← finSum_mul_left]
      apply finSum_congr; intro x; ring
  rw [hL, hR]
  congr 1
  · -- Term 1: swap b and x in RHS and use diff_deg + IsHomEndC/IsHomCoEnd
    apply wordSum_congr
    intro w
    rw [finSum_comm (f := fun b x =>
      koszulSign dp 1 * koszulSign (V.deg b) 1 * koszulSign (coEndDeg V.deg x w) 1 *
        V.diff x b * phi w b * f x w)]
    apply finSum_congr
    intro b
    apply finSum_congr
    intro x
    by_cases hd0 : V.diff b x = 0
    · simp [hd0]
    by_cases hf0 : f b w = 0
    · simp [hf0]
    have hdeg_bx : V.deg b = V.deg x - 1 := V.diff_deg x b hd0
    have hdeg_f : coEndDeg V.deg b w = 1 - dp := by
      by_contra hne; exact hf0 (hf b w hne)
    rw [hdeg_bx, hdeg_f, koszulSign_pred (V.deg x), koszulSign_sub_left, koszulSign_one_one]
    have hsq := koszulSign_mul_self (K := K) dp 1
    calc
      -koszulSign (V.deg x) 1 * V.diff b x * phi w x * f b w
          = -(koszulSign dp 1 * koszulSign dp 1) * koszulSign (V.deg x) 1 * V.diff b x * phi w x * f b w := by
            rw [hsq]; ring
      _ = koszulSign dp 1 * koszulSign (V.deg x) 1 * (-1 * koszulSign dp 1) * V.diff b x * phi w x * f b w := by
            ring
  · -- Term 2: use wordSum_update_swap on each r
    apply finSum_congr
    intro r
    rw [wordSum_congr (fun w => finSum_comm (f := fun b x =>
      koszulSign (V.deg b) 1 * koszulSign (prefixDeg V.deg w r.val (by omega)) 1 *
        koszulSign (endCDeg V.deg (updateWord w r x) b) 1 *
        V.diff x (w r) * phi (updateWord w r x) b * f b w))]
    rw [wordSum_congr (fun w => finSum_congr (fun x => finSum_congr (fun b => by
      have hp : prefixDeg V.deg w r.val (by omega) =
          prefixDeg V.deg (updateWord w r x) r.val (by omega) :=
        (prefixDeg_update_of_le V.deg w r x r.val (by omega) (le_refl _)).symm
      rw [hp])))]
    have hswap := wordSum_update_swap r (fun w' y x =>
      finSum (fun b =>
        koszulSign (V.deg b) 1 * koszulSign (prefixDeg V.deg w' r.val (by omega)) 1 *
          koszulSign (endCDeg V.deg w' b) 1 *
          V.diff x y * phi w' b * f b (updateWord w' r y)))
    have hL2 :
        wordSum d n (fun w => finSum (fun x => finSum (fun b =>
          koszulSign (V.deg b) 1 * koszulSign (prefixDeg V.deg (updateWord w r x) r.val (by omega)) 1 *
            koszulSign (endCDeg V.deg (updateWord w r x) b) 1 *
            V.diff x (w r) * phi (updateWord w r x) b * f b w))) =
        wordSum d n (fun w => finSum (fun x => finSum (fun b =>
          koszulSign (V.deg b) 1 * koszulSign (prefixDeg V.deg (updateWord w r x) r.val (by omega)) 1 *
            koszulSign (endCDeg V.deg (updateWord w r x) b) 1 *
            V.diff x (w r) * phi (updateWord w r x) b * f b (updateWord (updateWord w r x) r (w r))))) := by
      apply wordSum_congr; intro w; apply finSum_congr; intro x; apply finSum_congr; intro b
      have hinv : updateWord (updateWord w r x) r (w r) = w := by
        funext k; simp only [updateWord]; by_cases hk : k = r <;> simp [hk]
      rw [hinv]
    rw [hL2, hswap]
    rw [wordSum_congr (fun w => finSum_comm _)]
    apply wordSum_congr; intro w; apply finSum_congr; intro b; apply finSum_congr; intro x
    by_cases hphi0 : phi w b = 0
    · simp [hphi0]
    have hdeg_p : endCDeg V.deg w b = dp := by
      by_contra hne; exact hphi0 (hphi w b hne)
    rw [hdeg_p]
    ring

/-! ## Section 2B: Leibniz Rule for CoEnd_V -/

private lemma finSum_split3 {l n r : Nat} {K : Type*} [CommRing K]
    (F : Fin (l + n + r) → K) :
    finSum F =
      finSum (fun i : Fin l => F ⟨i.val, by omega⟩) +
      finSum (fun j : Fin n => F ⟨l + j.val, by omega⟩) +
      finSum (fun s : Fin r => F ⟨l + n + s.val, by omega⟩) := by
  rw [finSum_add_split (a := l + n) (b := r), finSum_add_split (a := l) (b := n)]

private lemma diffCoEnd_comp {d : Nat} {K : Type*} [CommRing K]
    (V : FinChainComplex d K) (l n r : Nat) (df : Int)
    (f : CoEnd d (l + 1 + r) K) (g : CoEnd d n K)
    (hf : IsHomCoEnd V.deg df f) (b : Fin d) (w : Fin (l + n + r) → Fin d) :
    diffCoEnd V (l + n + r) (coEndComp V.deg l n r f g) b w =
    coEndComp V.deg l n r (diffCoEnd V (l + 1 + r) f) g b w +
    koszulSign df 1 * coEndComp V.deg l n r f (diffCoEnd V n g) b w := by
  let uOf : Fin d → Fin (l + 1 + r) → Fin d := fun c k =>
    if h1 : k.val < l then w ⟨k.val, by omega⟩
    else if h2 : k.val = l then c
    else w ⟨k.val - 1 + n, by omega⟩
  let v : Fin n → Fin d := fun k => w ⟨l + k.val, by omega⟩
  -- Helper: expand LHS into 3 word-diff blocks minus the input-diff block
  simp only [diffCoEnd, coEndComp]
  rw [finSum_split3 (l := l) (n := n) (r := r)]
  -- Expand RHS1: split diffCoEnd f into 3 word-diff blocks minus input-diff block
  have hR1 :
      finSum (fun c : Fin d =>
        koszulSign (coEndDeg V.deg b (uOf c) + prefixDeg V.deg w l (by omega)) (coEndDeg V.deg c v) *
          (finSum (fun pos : Fin (l + 1 + r) =>
             koszulSign (prefixDeg V.deg (uOf c) pos.val (by omega)) 1 *
               finSum (fun x : Fin d => V.diff (uOf c pos) x * f b (updateWord (uOf c) pos x))) -
           finSum (fun x : Fin d =>
             koszulSign (coEndDeg V.deg x (uOf c)) 1 * V.diff x b * f x (uOf c))) * g c v) =
      finSum (fun i : Fin l =>
        finSum (fun x : Fin d => finSum (fun c : Fin d =>
          koszulSign (coEndDeg V.deg b (uOf c) + prefixDeg V.deg w l (by omega)) (coEndDeg V.deg c v) *
            koszulSign (prefixDeg V.deg (uOf c) i.val (by omega)) 1 *
            V.diff (uOf c ⟨i.val, by omega⟩) x * f b (updateWord (uOf c) ⟨i.val, by omega⟩ x) * g c v))) +
      finSum (fun x : Fin d => finSum (fun c : Fin d =>
        koszulSign (coEndDeg V.deg b (uOf c) + prefixDeg V.deg w l (by omega)) (coEndDeg V.deg c v) *
          koszulSign (prefixDeg V.deg (uOf c) l (by omega)) 1 *
          V.diff c x * f b (uOf x) * g c v)) +
      finSum (fun s : Fin r =>
        finSum (fun x : Fin d => finSum (fun c : Fin d =>
          koszulSign (coEndDeg V.deg b (uOf c) + prefixDeg V.deg w l (by omega)) (coEndDeg V.deg c v) *
            koszulSign (prefixDeg V.deg (uOf c) (l + 1 + s.val) (by omega)) 1 *
            V.diff (uOf c ⟨l + 1 + s.val, by omega⟩) x *
            f b (updateWord (uOf c) ⟨l + 1 + s.val, by omega⟩ x) * g c v))) -
      finSum (fun x : Fin d => finSum (fun c : Fin d =>
        koszulSign (coEndDeg V.deg b (uOf c) + prefixDeg V.deg w l (by omega)) (coEndDeg V.deg c v) *
          koszulSign (coEndDeg V.deg x (uOf c)) 1 * V.diff x b * f x (uOf c) * g c v)) := by
    have hsplit : ∀ c : Fin d,
        finSum (fun pos : Fin (l + 1 + r) =>
          koszulSign (prefixDeg V.deg (uOf c) pos.val (by omega)) 1 *
            finSum (fun x : Fin d => V.diff (uOf c pos) x * f b (updateWord (uOf c) pos x))) =
        finSum (fun i : Fin l =>
          koszulSign (prefixDeg V.deg (uOf c) i.val (by omega)) 1 *
            finSum (fun x : Fin d => V.diff (uOf c ⟨i.val, by omega⟩) x * f b (updateWord (uOf c) ⟨i.val, by omega⟩ x))) +
        koszulSign (prefixDeg V.deg (uOf c) l (by omega)) 1 *
          finSum (fun x : Fin d => V.diff c x * f b (uOf x)) +
        finSum (fun s : Fin r =>
          koszulSign (prefixDeg V.deg (uOf c) (l + 1 + s.val) (by omega)) 1 *
            finSum (fun x : Fin d => V.diff (uOf c ⟨l + 1 + s.val, by omega⟩) x *
              f b (updateWord (uOf c) ⟨l + 1 + s.val, by omega⟩ x))) := by
      intro c
      rw [finSum_split3 (l := l) (n := 1) (r := r), finSum_one]
      have hval : l + (0 : Fin 1).val = l := by simp
      have huc : uOf c ⟨l, by omega⟩ = c := by simp [uOf]
      have hupd : ∀ x : Fin d, updateWord (uOf c) ⟨l, by omega⟩ x = uOf x := by
        intro x; funext ⟨k, hk⟩; simp only [updateWord, uOf]
        by_cases h1 : k < l
        · have hne : (⟨k, hk⟩ : Fin (l + 1 + r)) ≠ ⟨l, by omega⟩ := by
            intro h; have hv := congrArg Fin.val h; simp only at hv; omega
          simp [h1, hne]
        · by_cases h2 : k = l
          · have heq : (⟨k, hk⟩ : Fin (l + 1 + r)) = ⟨l, by omega⟩ := Fin.ext h2
            rw [if_pos heq, dif_neg h1, dif_pos h2]
          · have hne : (⟨k, hk⟩ : Fin (l + 1 + r)) ≠ ⟨l, by omega⟩ := by
              intro h; have hv := congrArg Fin.val h; simp only at hv; exact h2 hv
            rw [if_neg hne, dif_neg h1, dif_neg h2, dif_neg h1, dif_neg h2]
      simp only [hval, huc, hupd]
    rw [finSum_congr (fun c => by rw [hsplit c])]
    rw [finSum_congr (fun c => by
      have hdistrib : ∀ A B C D E F : K, A * (B + C + D - E) * F =
          A * B * F + A * C * F + A * D * F - A * E * F := by intro A B C D E F; ring
      rw [hdistrib])]
    rw [finSum_sub, finSum_add, finSum_add]
    congr 1
    · congr 1
      · congr 1
        · have hc : ∀ c : Fin d,
              koszulSign (coEndDeg V.deg b (uOf c) + prefixDeg V.deg w l (by omega)) (coEndDeg V.deg c v) *
                finSum (fun i : Fin l =>
                  koszulSign (prefixDeg V.deg (uOf c) i.val (by omega)) 1 *
                    finSum (fun x : Fin d => V.diff (uOf c ⟨i.val, by omega⟩) x * f b (updateWord (uOf c) ⟨i.val, by omega⟩ x))) *
                g c v =
              finSum (fun i : Fin l => finSum (fun x : Fin d =>
                koszulSign (coEndDeg V.deg b (uOf c) + prefixDeg V.deg w l (by omega)) (coEndDeg V.deg c v) *
                  koszulSign (prefixDeg V.deg (uOf c) i.val (by omega)) 1 *
                  V.diff (uOf c ⟨i.val, by omega⟩) x * f b (updateWord (uOf c) ⟨i.val, by omega⟩ x) * g c v)) := by
            intro c
            rw [← finSum_mul_left, ← finSum_mul_right]
            apply finSum_congr; intro i
            rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_mul_right]
            apply finSum_congr; intro x; ring
          rw [finSum_congr hc, finSum_comm]
          apply finSum_congr; intro i
          rw [finSum_comm]
        · rw [finSum_congr (fun c => by rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_mul_right])]
          rw [finSum_comm]
          apply finSum_congr; intro x; apply finSum_congr; intro c; ring
      · have hc : ∀ c : Fin d,
            koszulSign (coEndDeg V.deg b (uOf c) + prefixDeg V.deg w l (by omega)) (coEndDeg V.deg c v) *
              finSum (fun s : Fin r =>
                koszulSign (prefixDeg V.deg (uOf c) (l + 1 + s.val) (by omega)) 1 *
                  finSum (fun x : Fin d => V.diff (uOf c ⟨l + 1 + s.val, by omega⟩) x *
                    f b (updateWord (uOf c) ⟨l + 1 + s.val, by omega⟩ x))) *
              g c v =
            finSum (fun s : Fin r => finSum (fun x : Fin d =>
              koszulSign (coEndDeg V.deg b (uOf c) + prefixDeg V.deg w l (by omega)) (coEndDeg V.deg c v) *
                koszulSign (prefixDeg V.deg (uOf c) (l + 1 + s.val) (by omega)) 1 *
                V.diff (uOf c ⟨l + 1 + s.val, by omega⟩) x *
                f b (updateWord (uOf c) ⟨l + 1 + s.val, by omega⟩ x) * g c v)) := by
          intro c
          rw [← finSum_mul_left, ← finSum_mul_right]
          apply finSum_congr; intro s
          rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_mul_right]
          apply finSum_congr; intro x; ring
        rw [finSum_congr hc, finSum_comm]
        apply finSum_congr; intro s
        rw [finSum_comm]
    · rw [finSum_congr (fun c => by rw [← finSum_mul_left, ← finSum_mul_right])]
      rw [finSum_comm]
      apply finSum_congr; intro x; apply finSum_congr; intro c; ring
  -- Expand RHS2: koszulSign df 1 * (f o_l diffCoEnd g)
  have hR2 :
      koszulSign df 1 *
        finSum (fun c : Fin d =>
          koszulSign (coEndDeg V.deg b (uOf c) + prefixDeg V.deg w l (by omega)) (coEndDeg V.deg c v) *
            f b (uOf c) *
            (finSum (fun j : Fin n =>
               koszulSign (prefixDeg V.deg v j.val (by omega)) 1 *
                 finSum (fun x : Fin d => V.diff (v j) x * g c (updateWord v j x))) -
             finSum (fun x : Fin d =>
               koszulSign (coEndDeg V.deg x v) 1 * V.diff x c * g x v))) =
      finSum (fun j : Fin n =>
        finSum (fun x : Fin d => finSum (fun c : Fin d =>
          koszulSign df 1 *
            koszulSign (coEndDeg V.deg b (uOf c) + prefixDeg V.deg w l (by omega)) (coEndDeg V.deg c v) *
            koszulSign (prefixDeg V.deg v j.val (by omega)) 1 *
            V.diff (v j) x * f b (uOf c) * g c (updateWord v j x)))) -
      finSum (fun x : Fin d => finSum (fun c : Fin d =>
        koszulSign df 1 *
          koszulSign (coEndDeg V.deg b (uOf x) + prefixDeg V.deg w l (by omega)) (coEndDeg V.deg x v) *
          koszulSign (coEndDeg V.deg c v) 1 * V.diff c x * f b (uOf x) * g c v)) := by
    rw [← finSum_mul_left]
    rw [finSum_congr (fun c => by
      have hd : ∀ A B C D : K, A * (B * (C - D)) = A * B * C - A * B * D := by intro A B C D; ring
      rw [hd])]
    rw [finSum_sub]
    congr 1
    · have hc : ∀ c : Fin d,
          koszulSign df 1 *
            (koszulSign (coEndDeg V.deg b (uOf c) + prefixDeg V.deg w l (by omega)) (coEndDeg V.deg c v) * f b (uOf c)) *
            finSum (fun j : Fin n =>
              koszulSign (prefixDeg V.deg v j.val (by omega)) 1 *
                finSum (fun x : Fin d => V.diff (v j) x * g c (updateWord v j x))) =
          finSum (fun j : Fin n => finSum (fun x : Fin d =>
            koszulSign df 1 *
              koszulSign (coEndDeg V.deg b (uOf c) + prefixDeg V.deg w l (by omega)) (coEndDeg V.deg c v) *
              koszulSign (prefixDeg V.deg v j.val (by omega)) 1 *
              V.diff (v j) x * f b (uOf c) * g c (updateWord v j x))) := by
        intro c
        rw [← finSum_mul_left]
        apply finSum_congr; intro j
        rw [← finSum_mul_left, ← finSum_mul_left]
        apply finSum_congr; intro x; ring
      rw [finSum_congr hc, finSum_comm]
      apply finSum_congr; intro j
      rw [finSum_comm]
    · rw [finSum_congr (fun c => by rw [← finSum_mul_left])]
      apply finSum_congr; intro x; apply finSum_congr; intro c; ring
  change (finSum (fun i : Fin l => _) + finSum (fun j : Fin n => _) + finSum (fun s : Fin r => _)) - _ = _
  rw [hR1, hR2]
  -- Now prove the 5 block equalities (left, mid, right, cancel, input-diff)
  have hBlockL :
      finSum (fun i : Fin l =>
        koszulSign (prefixDeg V.deg w i.val (by omega)) 1 *
          finSum (fun x : Fin d => V.diff (w ⟨i.val, by omega⟩) x *
            finSum (fun c : Fin d =>
              koszulSign (coEndDeg V.deg b (fun k : Fin (l + 1 + r) =>
                if h1 : k.val < l then updateWord w ⟨i.val, by omega⟩ x ⟨k.val, by omega⟩
                else if h2 : k.val = l then c
                else updateWord w ⟨i.val, by omega⟩ x ⟨k.val - 1 + n, by omega⟩) +
                prefixDeg V.deg (updateWord w ⟨i.val, by omega⟩ x) l (by omega))
                (coEndDeg V.deg c (fun k : Fin n => updateWord w ⟨i.val, by omega⟩ x ⟨l + k.val, by omega⟩)) *
              f b (fun k : Fin (l + 1 + r) =>
                if h1 : k.val < l then updateWord w ⟨i.val, by omega⟩ x ⟨k.val, by omega⟩
                else if h2 : k.val = l then c
                else updateWord w ⟨i.val, by omega⟩ x ⟨k.val - 1 + n, by omega⟩) *
              g c (fun k : Fin n => updateWord w ⟨i.val, by omega⟩ x ⟨l + k.val, by omega⟩)))) =
      finSum (fun i : Fin l =>
        finSum (fun x : Fin d => finSum (fun c : Fin d =>
          koszulSign (coEndDeg V.deg b (uOf c) + prefixDeg V.deg w l (by omega)) (coEndDeg V.deg c v) *
            koszulSign (prefixDeg V.deg (uOf c) i.val (by omega)) 1 *
            V.diff (uOf c ⟨i.val, by omega⟩) x * f b (updateWord (uOf c) ⟨i.val, by omega⟩ x) * g c v))) := by
    apply finSum_congr; intro i
    rw [← finSum_mul_left]
    apply finSum_congr; intro x
    rw [← finSum_mul_left, ← finSum_mul_left]
    apply finSum_congr; intro c
    have hu_eq : (fun k : Fin (l + 1 + r) =>
        if h1 : k.val < l then updateWord w ⟨i.val, by omega⟩ x ⟨k.val, by omega⟩
        else if h2 : k.val = l then c
        else updateWord w ⟨i.val, by omega⟩ x ⟨k.val - 1 + n, by omega⟩) =
        updateWord (uOf c) ⟨i.val, by omega⟩ x := by
      funext ⟨k, hk⟩
      simp only [updateWord, uOf]
      by_cases h1 : k < l
      · by_cases hki : k = i.val
        · have heq1 : (⟨k, by omega⟩ : Fin (l + n + r)) = ⟨i.val, by omega⟩ := Fin.ext hki
          have heq2 : (⟨k, hk⟩ : Fin (l + 1 + r)) = ⟨i.val, by omega⟩ := Fin.ext hki
          rw [dif_pos h1, if_pos heq1, if_pos heq2]
        · have hne1 : (⟨k, by omega⟩ : Fin (l + n + r)) ≠ ⟨i.val, by omega⟩ := by
            intro h; have hv := congrArg Fin.val h; simp only at hv; exact hki hv
          have hne2 : (⟨k, hk⟩ : Fin (l + 1 + r)) ≠ ⟨i.val, by omega⟩ := by
            intro h; have hv := congrArg Fin.val h; simp only at hv; exact hki hv
          rw [dif_pos h1, if_neg hne1, if_neg hne2, dif_pos h1]
      · have hne2 : (⟨k, hk⟩ : Fin (l + 1 + r)) ≠ ⟨i.val, by omega⟩ := by
          intro h; have hv := congrArg Fin.val h; simp only at hv; omega
        by_cases h2 : k = l
        · rw [dif_neg h1, dif_pos h2, if_neg hne2, dif_neg h1, dif_pos h2]
        · have hne1 : (⟨k - 1 + n, by omega⟩ : Fin (l + n + r)) ≠ ⟨i.val, by omega⟩ := by
            intro h; have hv := congrArg Fin.val h; simp only at hv; omega
          rw [dif_neg h1, dif_neg h2, if_neg hne1, if_neg hne2, dif_neg h1, dif_neg h2]
    have hv_eq : (fun k : Fin n => updateWord w ⟨i.val, by omega⟩ x ⟨l + k.val, by omega⟩) = v := by
      funext ⟨k, hk⟩
      have hne : (⟨l + k, by omega⟩ : Fin (l + n + r)) ≠ ⟨i.val, by omega⟩ := by
        intro h; have hv := congrArg Fin.val h; simp only at hv; omega
      simp [updateWord, v, hne]
    have hui : uOf c ⟨i.val, by omega⟩ = w ⟨i.val, by omega⟩ := by simp [uOf, i.isLt]
    have hpi : prefixDeg V.deg (uOf c) i.val (by omega) = prefixDeg V.deg w i.val (by omega) := by
      apply prefixDeg_eq_of_prefix; intro ⟨k, hk⟩
      have hkl : k < l := by omega
      simp [uOf, hkl]
    rw [hu_eq, hv_eq, hui, hpi]
    by_cases hd0 : V.diff (w ⟨i.val, by omega⟩) x = 0
    · simp [hd0]
    have hdx : V.deg (w ⟨i.val, by omega⟩) = V.deg x - 1 := V.diff_deg x _ hd0
    have hdeg_u : coEndDeg V.deg b (updateWord (uOf c) ⟨i.val, by omega⟩ x) = coEndDeg V.deg b (uOf c) + 1 := by
      simp only [coEndDeg, wordDeg_update, hui]; omega
    have hdeg_p : prefixDeg V.deg (updateWord w ⟨i.val, by omega⟩ x) l (by omega) =
        prefixDeg V.deg w l (by omega) + 1 := by
      rw [prefixDeg_update_of_lt V.deg w ⟨i.val, by omega⟩ x l (by omega) i.isLt]; omega
    rw [hdeg_u, hdeg_p]
    have hks : koszulSign (K := K) (coEndDeg V.deg b (uOf c) + 1 + (prefixDeg V.deg w l (by omega) + 1))
        (coEndDeg V.deg c v) =
        koszulSign (coEndDeg V.deg b (uOf c) + prefixDeg V.deg w l (by omega)) (coEndDeg V.deg c v) := by
      apply koszulSign_prod_eq_of_mod2
      set A := coEndDeg V.deg b (uOf c) + prefixDeg V.deg w l (by omega)
      set B := coEndDeg V.deg c v
      have : (coEndDeg V.deg b (uOf c) + 1 + (prefixDeg V.deg w l (by omega) + 1)) * B = A * B + 2 * B := by ring
      rw [this]; omega
    rw [hks]; ring
  have hBlockM :
      finSum (fun j : Fin n =>
        koszulSign (prefixDeg V.deg w (l + j.val) (by omega)) 1 *
          finSum (fun x : Fin d => V.diff (w ⟨l + j.val, by omega⟩) x *
            finSum (fun c : Fin d =>
              koszulSign (coEndDeg V.deg b (fun k : Fin (l + 1 + r) =>
                if h1 : k.val < l then updateWord w ⟨l + j.val, by omega⟩ x ⟨k.val, by omega⟩
                else if h2 : k.val = l then c
                else updateWord w ⟨l + j.val, by omega⟩ x ⟨k.val - 1 + n, by omega⟩) +
                prefixDeg V.deg (updateWord w ⟨l + j.val, by omega⟩ x) l (by omega))
                (coEndDeg V.deg c (fun k : Fin n => updateWord w ⟨l + j.val, by omega⟩ x ⟨l + k.val, by omega⟩)) *
              f b (fun k : Fin (l + 1 + r) =>
                if h1 : k.val < l then updateWord w ⟨l + j.val, by omega⟩ x ⟨k.val, by omega⟩
                else if h2 : k.val = l then c
                else updateWord w ⟨l + j.val, by omega⟩ x ⟨k.val - 1 + n, by omega⟩) *
              g c (fun k : Fin n => updateWord w ⟨l + j.val, by omega⟩ x ⟨l + k.val, by omega⟩)))) =
      finSum (fun j : Fin n =>
        finSum (fun x : Fin d => finSum (fun c : Fin d =>
          koszulSign df 1 *
            koszulSign (coEndDeg V.deg b (uOf c) + prefixDeg V.deg w l (by omega)) (coEndDeg V.deg c v) *
            koszulSign (prefixDeg V.deg v j.val (by omega)) 1 *
            V.diff (v j) x * f b (uOf c) * g c (updateWord v j x)))) := by
    apply finSum_congr; intro j
    rw [← finSum_mul_left]
    apply finSum_congr; intro x
    rw [← finSum_mul_left, ← finSum_mul_left]
    apply finSum_congr; intro c
    have hu_eq : (fun k : Fin (l + 1 + r) =>
        if h1 : k.val < l then updateWord w ⟨l + j.val, by omega⟩ x ⟨k.val, by omega⟩
        else if h2 : k.val = l then c
        else updateWord w ⟨l + j.val, by omega⟩ x ⟨k.val - 1 + n, by omega⟩) = uOf c := by
      funext ⟨k, hk⟩
      simp only [updateWord, uOf]
      by_cases h1 : k < l
      · have hne : (⟨k, by omega⟩ : Fin (l + n + r)) ≠ ⟨l + j.val, by omega⟩ := by
          intro h; have hv := congrArg Fin.val h; simp only at hv; omega
        rw [dif_pos h1, if_neg hne, dif_pos h1]
      · by_cases h2 : k = l
        · rw [dif_neg h1, dif_pos h2, dif_neg h1, dif_pos h2]
        · have hne : (⟨k - 1 + n, by omega⟩ : Fin (l + n + r)) ≠ ⟨l + j.val, by omega⟩ := by
            intro h; have hv := congrArg Fin.val h; simp only at hv; omega
          rw [dif_neg h1, dif_neg h2, if_neg hne, dif_neg h1, dif_neg h2]
    have hv_eq : (fun k : Fin n => updateWord w ⟨l + j.val, by omega⟩ x ⟨l + k.val, by omega⟩) =
        updateWord v j x := by
      funext ⟨k, hk⟩
      simp only [updateWord, v]
      by_cases hkj : k = j.val
      · have h1 : (⟨l + k, by omega⟩ : Fin (l + n + r)) = ⟨l + j.val, by omega⟩ := Fin.ext (by simp only; omega)
        have h2 : (⟨k, hk⟩ : Fin n) = j := Fin.ext hkj
        rw [if_pos h1, if_pos h2]
      · have h1 : (⟨l + k, by omega⟩ : Fin (l + n + r)) ≠ ⟨l + j.val, by omega⟩ := by
          intro h; have hv := congrArg Fin.val h; simp only at hv; omega
        have h2 : (⟨k, hk⟩ : Fin n) ≠ j := by
          intro h; have hv := congrArg Fin.val h; simp only at hv; exact hkj hv
        rw [if_neg h1, if_neg h2]
    have hp_eq : prefixDeg V.deg (updateWord w ⟨l + j.val, by omega⟩ x) l (by omega) =
        prefixDeg V.deg w l (by omega) :=
      prefixDeg_update_of_le V.deg w ⟨l + j.val, by omega⟩ x l (by omega) (by simp only; omega)
    rw [hu_eq, hv_eq, hp_eq]
    by_cases hd0 : V.diff (v j) x = 0
    · change koszulSign (prefixDeg V.deg w (l + j.val) (by omega)) 1 *
        (V.diff (v j) x * _) = _
      simp [hd0]
    by_cases hf0 : f b (uOf c) = 0
    · simp [hf0]
    have hdx : V.deg (v j) = V.deg x - 1 := V.diff_deg x _ hd0
    have hdf : coEndDeg V.deg b (uOf c) = df := by
      by_contra hne; exact hf0 (hf b (uOf c) hne)
    have hdeg_v : coEndDeg V.deg c (updateWord v j x) = coEndDeg V.deg c v + 1 := by
      simp only [coEndDeg, wordDeg_update]; omega
    have hpw : prefixDeg V.deg w (l + j.val) (by omega) =
        prefixDeg V.deg w l (by omega) + prefixDeg V.deg v j.val (by omega) := by
      rw [prefixDeg_add (a := l) (b := j.val)]; rfl
    rw [hdf, hdeg_v, hpw]
    have hks : koszulSign (K := K) (prefixDeg V.deg w l (by omega) + prefixDeg V.deg v j.val (by omega)) 1 *
        koszulSign (df + prefixDeg V.deg w l (by omega)) (coEndDeg V.deg c v + 1) =
        koszulSign df 1 *
        koszulSign (df + prefixDeg V.deg w l (by omega)) (coEndDeg V.deg c v) *
        koszulSign (prefixDeg V.deg v j.val (by omega)) 1 := by
      rw [koszulSign_mul_pair, koszulSign_mul_pair, koszulSign_mul_pair]
      apply koszulSign_parity_eq
      set P := prefixDeg V.deg w l (by omega)
      set Q := prefixDeg V.deg v j.val (by omega)
      set G := coEndDeg V.deg c v
      have : ((P + Q) * 1 + (df + P) * (G + 1)) - ((df * 1 + (df + P) * G) * 1 + Q * 1) = 2 * P := by ring
      omega
    calc
      koszulSign (prefixDeg V.deg w l (by omega) + prefixDeg V.deg v j.val (by omega)) 1 *
        (V.diff (w ⟨l + j.val, by omega⟩) x *
          (koszulSign (df + prefixDeg V.deg w l (by omega)) (coEndDeg V.deg c v + 1) *
            f b (uOf c) * g c (updateWord v j x)))
        = (koszulSign (prefixDeg V.deg w l (by omega) + prefixDeg V.deg v j.val (by omega)) 1 *
            koszulSign (df + prefixDeg V.deg w l (by omega)) (coEndDeg V.deg c v + 1)) *
          V.diff (v j) x * f b (uOf c) * g c (updateWord v j x) := by ring
      _ = (koszulSign df 1 *
            koszulSign (df + prefixDeg V.deg w l (by omega)) (coEndDeg V.deg c v) *
            koszulSign (prefixDeg V.deg v j.val (by omega)) 1) *
          V.diff (v j) x * f b (uOf c) * g c (updateWord v j x) := by rw [hks]
      _ = koszulSign df 1 *
          koszulSign (df + prefixDeg V.deg w l (by omega)) (coEndDeg V.deg c v) *
          koszulSign (prefixDeg V.deg v j.val (by omega)) 1 *
          V.diff (v j) x * f b (uOf c) * g c (updateWord v j x) := by ring
  have hBlockR :
      finSum (fun s : Fin r =>
        koszulSign (prefixDeg V.deg w (l + n + s.val) (by omega)) 1 *
          finSum (fun x : Fin d => V.diff (w ⟨l + n + s.val, by omega⟩) x *
            finSum (fun c : Fin d =>
              koszulSign (coEndDeg V.deg b (fun k : Fin (l + 1 + r) =>
                if h1 : k.val < l then updateWord w ⟨l + n + s.val, by omega⟩ x ⟨k.val, by omega⟩
                else if h2 : k.val = l then c
                else updateWord w ⟨l + n + s.val, by omega⟩ x ⟨k.val - 1 + n, by omega⟩) +
                prefixDeg V.deg (updateWord w ⟨l + n + s.val, by omega⟩ x) l (by omega))
                (coEndDeg V.deg c (fun k : Fin n => updateWord w ⟨l + n + s.val, by omega⟩ x ⟨l + k.val, by omega⟩)) *
              f b (fun k : Fin (l + 1 + r) =>
                if h1 : k.val < l then updateWord w ⟨l + n + s.val, by omega⟩ x ⟨k.val, by omega⟩
                else if h2 : k.val = l then c
                else updateWord w ⟨l + n + s.val, by omega⟩ x ⟨k.val - 1 + n, by omega⟩) *
              g c (fun k : Fin n => updateWord w ⟨l + n + s.val, by omega⟩ x ⟨l + k.val, by omega⟩)))) =
      finSum (fun s : Fin r =>
        finSum (fun x : Fin d => finSum (fun c : Fin d =>
          koszulSign (coEndDeg V.deg b (uOf c) + prefixDeg V.deg w l (by omega)) (coEndDeg V.deg c v) *
            koszulSign (prefixDeg V.deg (uOf c) (l + 1 + s.val) (by omega)) 1 *
            V.diff (uOf c ⟨l + 1 + s.val, by omega⟩) x *
            f b (updateWord (uOf c) ⟨l + 1 + s.val, by omega⟩ x) * g c v))) := by
    apply finSum_congr; intro s
    rw [← finSum_mul_left]
    apply finSum_congr; intro x
    rw [← finSum_mul_left, ← finSum_mul_left]
    apply finSum_congr; intro c
    have hu_eq : (fun k : Fin (l + 1 + r) =>
        if h1 : k.val < l then updateWord w ⟨l + n + s.val, by omega⟩ x ⟨k.val, by omega⟩
        else if h2 : k.val = l then c
        else updateWord w ⟨l + n + s.val, by omega⟩ x ⟨k.val - 1 + n, by omega⟩) =
        updateWord (uOf c) ⟨l + 1 + s.val, by omega⟩ x := by
      funext ⟨k, hk⟩
      simp only [updateWord, uOf]
      by_cases h1 : k < l
      · have hne1 : (⟨k, by omega⟩ : Fin (l + n + r)) ≠ ⟨l + n + s.val, by omega⟩ := by
          intro h; have hv := congrArg Fin.val h; simp only at hv; omega
        have hne2 : (⟨k, hk⟩ : Fin (l + 1 + r)) ≠ ⟨l + 1 + s.val, by omega⟩ := by
          intro h; have hv := congrArg Fin.val h; simp only at hv; omega
        rw [dif_pos h1, if_neg hne1, if_neg hne2, dif_pos h1]
      · by_cases h2 : k = l
        · have hne2 : (⟨k, hk⟩ : Fin (l + 1 + r)) ≠ ⟨l + 1 + s.val, by omega⟩ := by
            intro h; have hv := congrArg Fin.val h; simp only at hv; omega
          rw [dif_neg h1, dif_pos h2, if_neg hne2, dif_neg h1, dif_pos h2]
        · by_cases hks : k = l + 1 + s.val
          · have heq1 : (⟨k - 1 + n, by omega⟩ : Fin (l + n + r)) = ⟨l + n + s.val, by omega⟩ :=
              Fin.ext (by simp only; omega)
            have heq2 : (⟨k, hk⟩ : Fin (l + 1 + r)) = ⟨l + 1 + s.val, by omega⟩ := Fin.ext hks
            rw [dif_neg h1, dif_neg h2, if_pos heq1, if_pos heq2]
          · have hne1 : (⟨k - 1 + n, by omega⟩ : Fin (l + n + r)) ≠ ⟨l + n + s.val, by omega⟩ := by
              intro h; have hv := congrArg Fin.val h; simp only at hv; omega
            have hne2 : (⟨k, hk⟩ : Fin (l + 1 + r)) ≠ ⟨l + 1 + s.val, by omega⟩ := by
              intro h; have hv := congrArg Fin.val h; simp only at hv; exact hks hv
            rw [dif_neg h1, dif_neg h2, if_neg hne1, if_neg hne2, dif_neg h1, dif_neg h2]
    have hv_eq : (fun k : Fin n => updateWord w ⟨l + n + s.val, by omega⟩ x ⟨l + k.val, by omega⟩) = v := by
      funext ⟨k, hk⟩
      have hne : (⟨l + k, by omega⟩ : Fin (l + n + r)) ≠ ⟨l + n + s.val, by omega⟩ := by
        intro h; have hv := congrArg Fin.val h; simp only at hv; omega
      simp [updateWord, v, hne]
    have hp_eq : prefixDeg V.deg (updateWord w ⟨l + n + s.val, by omega⟩ x) l (by omega) =
        prefixDeg V.deg w l (by omega) :=
      prefixDeg_update_of_le V.deg w ⟨l + n + s.val, by omega⟩ x l (by omega) (by simp only; omega)
    have hus : uOf c ⟨l + 1 + s.val, by omega⟩ = w ⟨l + n + s.val, by omega⟩ := by
      have h1 : ¬ (l + 1 + s.val < l) := by omega
      have h2 : ¬ (l + 1 + s.val = l) := by omega
      simp only [uOf, h1, h2, ↓reduceDIte]
      congr 1; apply Fin.ext; simp only; omega
    rw [hu_eq, hv_eq, hp_eq, hus]
    by_cases hd0 : V.diff (w ⟨l + n + s.val, by omega⟩) x = 0
    · simp [hd0]
    have hdx : V.deg (w ⟨l + n + s.val, by omega⟩) = V.deg x - 1 := V.diff_deg x _ hd0
    have hdeg_u : coEndDeg V.deg b (updateWord (uOf c) ⟨l + 1 + s.val, by omega⟩ x) =
        coEndDeg V.deg b (uOf c) + 1 := by
      simp only [coEndDeg, wordDeg_update, hus]; omega
    have hpw : prefixDeg V.deg w (l + n + s.val) (by omega) =
        prefixDeg V.deg w l (by omega) + wordDeg V.deg v +
        finSum (fun k : Fin s.val => V.deg (w ⟨l + n + k.val, by omega⟩)) := by
      rw [prefixDeg_add (a := l + n) (b := s.val), prefixDeg_add (a := l) (b := n)]; rfl
    have hpu : prefixDeg V.deg (uOf c) (l + 1 + s.val) (by omega) =
        prefixDeg V.deg w l (by omega) + V.deg c +
        finSum (fun k : Fin s.val => V.deg (w ⟨l + n + k.val, by omega⟩)) := by
      rw [prefixDeg_add (a := l + 1) (b := s.val), prefixDeg_add (a := l) (b := 1)]
      have h1 : prefixDeg V.deg (uOf c) l (by omega) = prefixDeg V.deg w l (by omega) := by
        apply prefixDeg_eq_of_prefix; intro ⟨k, hk⟩; simp [uOf, hk]
      have h2 : finSum (fun k : Fin 1 => V.deg (uOf c ⟨l + k.val, by omega⟩)) = V.deg c := by
        rw [finSum_one]; simp [uOf]
      have h3 : finSum (fun k : Fin s.val => V.deg (uOf c ⟨l + 1 + k.val, by omega⟩)) =
          finSum (fun k : Fin s.val => V.deg (w ⟨l + n + k.val, by omega⟩)) := by
        apply finSum_congr; intro ⟨k, hk⟩
        have ha : ¬ (l + 1 + k < l) := by omega
        have hb : ¬ (l + 1 + k = l) := by omega
        simp only [uOf, ha, hb, ↓reduceDIte]
        congr 2; apply Fin.ext; simp only; omega
      rw [h1, h2, h3]
    rw [hdeg_u, hpw, hpu]
    have hks :
        koszulSign (K := K) (prefixDeg V.deg w l (by omega) + wordDeg V.deg v +
          finSum (fun k : Fin s.val => V.deg (w ⟨l + n + k.val, by omega⟩))) 1 *
        koszulSign (coEndDeg V.deg b (uOf c) + 1 + prefixDeg V.deg w l (by omega)) (coEndDeg V.deg c v) =
        koszulSign (coEndDeg V.deg b (uOf c) + prefixDeg V.deg w l (by omega)) (coEndDeg V.deg c v) *
        koszulSign (prefixDeg V.deg w l (by omega) + V.deg c +
          finSum (fun k : Fin s.val => V.deg (w ⟨l + n + k.val, by omega⟩))) 1 := by
      rw [koszulSign_mul_pair, koszulSign_mul_pair]
      apply koszulSign_parity_eq
      simp only [coEndDeg]
      set P := prefixDeg V.deg w l (by omega)
      set S := finSum (fun k : Fin s.val => V.deg (w ⟨l + n + k.val, by omega⟩))
      have : ((P + wordDeg V.deg v + S) * 1 + (wordDeg V.deg (uOf c) - V.deg b + 1 + P) * (wordDeg V.deg v - V.deg c)) -
          ((wordDeg V.deg (uOf c) - V.deg b + P) * (wordDeg V.deg v - V.deg c) + (P + V.deg c + S) * 1) =
          2 * (wordDeg V.deg v - V.deg c) := by ring
      omega
    calc
      koszulSign (prefixDeg V.deg w l (by omega) + wordDeg V.deg v +
          finSum (fun k : Fin s.val => V.deg (w ⟨l + n + k.val, by omega⟩))) 1 *
        (V.diff (w ⟨l + n + s.val, by omega⟩) x *
          (koszulSign (coEndDeg V.deg b (uOf c) + 1 + prefixDeg V.deg w l (by omega)) (coEndDeg V.deg c v) *
            f b (updateWord (uOf c) ⟨l + 1 + s.val, by omega⟩ x) * g c v))
        = (koszulSign (prefixDeg V.deg w l (by omega) + wordDeg V.deg v +
            finSum (fun k : Fin s.val => V.deg (w ⟨l + n + k.val, by omega⟩))) 1 *
          koszulSign (coEndDeg V.deg b (uOf c) + 1 + prefixDeg V.deg w l (by omega)) (coEndDeg V.deg c v)) *
          V.diff (w ⟨l + n + s.val, by omega⟩) x * f b (updateWord (uOf c) ⟨l + 1 + s.val, by omega⟩ x) * g c v := by ring
      _ = (koszulSign (coEndDeg V.deg b (uOf c) + prefixDeg V.deg w l (by omega)) (coEndDeg V.deg c v) *
          koszulSign (prefixDeg V.deg w l (by omega) + V.deg c +
            finSum (fun k : Fin s.val => V.deg (w ⟨l + n + k.val, by omega⟩))) 1) *
          V.diff (w ⟨l + n + s.val, by omega⟩) x * f b (updateWord (uOf c) ⟨l + 1 + s.val, by omega⟩ x) * g c v := by rw [hks]
      _ = koszulSign (coEndDeg V.deg b (uOf c) + prefixDeg V.deg w l (by omega)) (coEndDeg V.deg c v) *
          koszulSign (prefixDeg V.deg w l (by omega) + V.deg c +
            finSum (fun k : Fin s.val => V.deg (w ⟨l + n + k.val, by omega⟩))) 1 *
          V.diff (w ⟨l + n + s.val, by omega⟩) x * f b (updateWord (uOf c) ⟨l + 1 + s.val, by omega⟩ x) * g c v := by ring
  have hCancel :
      finSum (fun x : Fin d => finSum (fun c : Fin d =>
        koszulSign (coEndDeg V.deg b (uOf c) + prefixDeg V.deg w l (by omega)) (coEndDeg V.deg c v) *
          koszulSign (prefixDeg V.deg (uOf c) l (by omega)) 1 *
          V.diff c x * f b (uOf x) * g c v)) =
      finSum (fun x : Fin d => finSum (fun c : Fin d =>
        koszulSign df 1 *
          koszulSign (coEndDeg V.deg b (uOf x) + prefixDeg V.deg w l (by omega)) (coEndDeg V.deg x v) *
          koszulSign (coEndDeg V.deg c v) 1 * V.diff c x * f b (uOf x) * g c v)) := by
    apply finSum_congr; intro x; apply finSum_congr; intro c
    by_cases hd0 : V.diff c x = 0
    · simp [hd0]
    by_cases hf0 : f b (uOf x) = 0
    · simp [hf0]
    have hdx : V.deg c = V.deg x - 1 := V.diff_deg x c hd0
    have hdf : coEndDeg V.deg b (uOf x) = df := by
      by_contra hne; exact hf0 (hf b (uOf x) hne)
    have hpu : prefixDeg V.deg (uOf c) l (by omega) = prefixDeg V.deg w l (by omega) := by
      apply prefixDeg_eq_of_prefix; intro ⟨k, hk⟩; simp [uOf, hk]
    have huc_deg : coEndDeg V.deg b (uOf c) = df - 1 := by
      have hupd : uOf c = updateWord (uOf x) ⟨l, by omega⟩ c := by
        funext ⟨k, hk⟩; simp only [updateWord, uOf]
        by_cases h1 : k < l
        · have hne : (⟨k, hk⟩ : Fin (l + 1 + r)) ≠ ⟨l, by omega⟩ := by
            intro h; have hv := congrArg Fin.val h; simp only at hv; omega
          simp [h1, hne]
        · by_cases h2 : k = l
          · have heq : (⟨k, hk⟩ : Fin (l + 1 + r)) = ⟨l, by omega⟩ := Fin.ext h2
            rw [dif_neg h1, dif_pos h2, if_pos heq]
          · have hne : (⟨k, hk⟩ : Fin (l + 1 + r)) ≠ ⟨l, by omega⟩ := by
              intro h; have hv := congrArg Fin.val h; simp only at hv; exact h2 hv
            rw [dif_neg h1, dif_neg h2, if_neg hne, dif_neg h1, dif_neg h2]
      have hux_l : uOf x ⟨l, by omega⟩ = x := by simp [uOf]
      simp only [coEndDeg] at hdf ⊢
      rw [hupd, wordDeg_update, hux_l]; omega
    have hxv_deg : coEndDeg V.deg x v = coEndDeg V.deg c v - 1 := by
      simp only [coEndDeg]; omega
    rw [hpu, huc_deg, hdf, hxv_deg]
    have hks :
        koszulSign (K := K) (df - 1 + prefixDeg V.deg w l (by omega)) (coEndDeg V.deg c v) *
        koszulSign (prefixDeg V.deg w l (by omega)) 1 =
        koszulSign df 1 *
        koszulSign (df + prefixDeg V.deg w l (by omega)) (coEndDeg V.deg c v - 1) *
        koszulSign (coEndDeg V.deg c v) 1 := by
      rw [koszulSign_mul_pair, koszulSign_mul_pair, koszulSign_mul_pair]
      apply koszulSign_parity_eq
      set P := prefixDeg V.deg w l (by omega)
      set G := coEndDeg V.deg c v
      have : ((df - 1 + P) * G + P * 1) - ((df * 1 + (df + P) * (G - 1)) * 1 + G * 1) =
          2 * (P - G) := by ring
      omega
    calc
      koszulSign (df - 1 + prefixDeg V.deg w l (by omega)) (coEndDeg V.deg c v) *
        koszulSign (prefixDeg V.deg w l (by omega)) 1 * V.diff c x * f b (uOf x) * g c v
        = (koszulSign (df - 1 + prefixDeg V.deg w l (by omega)) (coEndDeg V.deg c v) *
          koszulSign (prefixDeg V.deg w l (by omega)) 1) * V.diff c x * f b (uOf x) * g c v := by ring
      _ = (koszulSign df 1 *
          koszulSign (df + prefixDeg V.deg w l (by omega)) (coEndDeg V.deg c v - 1) *
          koszulSign (coEndDeg V.deg c v) 1) * V.diff c x * f b (uOf x) * g c v := by rw [hks]
      _ = koszulSign df 1 *
          koszulSign (df + prefixDeg V.deg w l (by omega)) (coEndDeg V.deg c v - 1) *
          koszulSign (coEndDeg V.deg c v) 1 * V.diff c x * f b (uOf x) * g c v := by ring
  have hInput :
      finSum (fun x : Fin d =>
        koszulSign (coEndDeg V.deg x w) 1 * V.diff x b *
          finSum (fun c : Fin d =>
            koszulSign (coEndDeg V.deg x (uOf c) + prefixDeg V.deg w l (by omega)) (coEndDeg V.deg c v) *
              f x (uOf c) * g c v)) =
      finSum (fun x : Fin d => finSum (fun c : Fin d =>
        koszulSign (coEndDeg V.deg b (uOf c) + prefixDeg V.deg w l (by omega)) (coEndDeg V.deg c v) *
          koszulSign (coEndDeg V.deg x (uOf c)) 1 * V.diff x b * f x (uOf c) * g c v)) := by
    apply finSum_congr; intro x
    rw [← finSum_mul_left]
    apply finSum_congr; intro c
    by_cases hd0 : V.diff x b = 0
    · simp [hd0]
    have hdx : V.deg x = V.deg b - 1 := V.diff_deg b x hd0
    have hw_deg : wordDeg V.deg w = wordDeg V.deg (uOf c) + wordDeg V.deg v - V.deg c := by
      exact (wordDeg_replace_slot V.deg w c).symm
    have hks :
        koszulSign (K := K) (coEndDeg V.deg x w) 1 *
        koszulSign (coEndDeg V.deg x (uOf c) + prefixDeg V.deg w l (by omega)) (coEndDeg V.deg c v) =
        koszulSign (coEndDeg V.deg b (uOf c) + prefixDeg V.deg w l (by omega)) (coEndDeg V.deg c v) *
        koszulSign (coEndDeg V.deg x (uOf c)) 1 := by
      rw [koszulSign_mul_pair, koszulSign_mul_pair]
      apply koszulSign_parity_eq
      simp only [coEndDeg, hw_deg, hdx]
      set P := prefixDeg V.deg w l (by omega)
      have : ((wordDeg V.deg (uOf c) + wordDeg V.deg v - V.deg c - (V.deg b - 1)) * 1 +
            (wordDeg V.deg (uOf c) - (V.deg b - 1) + P) * (wordDeg V.deg v - V.deg c)) -
          ((wordDeg V.deg (uOf c) - V.deg b + P) * (wordDeg V.deg v - V.deg c) +
            (wordDeg V.deg (uOf c) - (V.deg b - 1)) * 1) =
          2 * (wordDeg V.deg v - V.deg c) := by ring
      omega
    calc
      koszulSign (coEndDeg V.deg x w) 1 * V.diff x b *
        (koszulSign (coEndDeg V.deg x (uOf c) + prefixDeg V.deg w l (by omega)) (coEndDeg V.deg c v) *
          f x (uOf c) * g c v)
        = (koszulSign (coEndDeg V.deg x w) 1 *
          koszulSign (coEndDeg V.deg x (uOf c) + prefixDeg V.deg w l (by omega)) (coEndDeg V.deg c v)) *
          V.diff x b * f x (uOf c) * g c v := by ring
      _ = (koszulSign (coEndDeg V.deg b (uOf c) + prefixDeg V.deg w l (by omega)) (coEndDeg V.deg c v) *
          koszulSign (coEndDeg V.deg x (uOf c)) 1) * V.diff x b * f x (uOf c) * g c v := by rw [hks]
      _ = koszulSign (coEndDeg V.deg b (uOf c) + prefixDeg V.deg w l (by omega)) (coEndDeg V.deg c v) *
          koszulSign (coEndDeg V.deg x (uOf c)) 1 * V.diff x b * f x (uOf c) * g c v := by ring
  rw [hBlockL, hBlockM, hBlockR, hCancel, hInput]
  ring

/-! ## Section 4: Explicit Endomorphism Cooperad End^c_V and Duality Uniqueness -/

private def spliceWord {d : Nat} (l n r : Nat)
    (u : Fin (l + 1 + r) → Fin d) (v : Fin n → Fin d) : Fin (l + n + r) → Fin d := fun k =>
  if h1 : k.val < l then u ⟨k.val, by omega⟩
  else if h2 : k.val < l + n then v ⟨k.val - l, by omega⟩
  else u ⟨k.val - n + 1, by omega⟩

private def endCCocomp {d : Nat} {K : Type*} [CommRing K] (deg : Fin d → Int)
    (l n r : Nat) (phi : EndC d (l + n + r) K) : EndCTensor d (l + 1 + r) n K :=
  fun u b v c =>
    if u ⟨l, by omega⟩ = c then
      let w := spliceWord l n r u v
      let pdeg := prefixDeg deg u l (by omega)
      let gdeg := coEndDeg deg c v
      koszulSign (deg c + gdeg * pdeg) 1 * phi w b
    else 0

private def endCCounit {d : Nat} {K : Type*} [CommRing K] (deg : Fin d → Int)
    (phi : EndC d 1 K) : K :=
  finSum (fun b : Fin d => koszulSign (deg b) 1 * phi (fun _ => b) b)

private lemma wordDeg_splice {d l n r : Nat} (deg : Fin d → Int)
    (u : Fin (l + 1 + r) → Fin d) (v : Fin n → Fin d) :
    wordDeg deg (spliceWord l n r u v) = wordDeg deg u + wordDeg deg v - deg (u ⟨l, by omega⟩) := by
  have hu := wordDeg_split3 deg u
  have hw := wordDeg_split3 deg (spliceWord l n r u v)
  have hp : prefixDeg deg (spliceWord l n r u v) l (by omega) = prefixDeg deg u l (by omega) := by
    apply prefixDeg_eq_of_prefix; intro ⟨k, hk⟩; simp [spliceWord, hk]
  have hm_w : wordDeg deg (fun k : Fin n => spliceWord l n r u v ⟨l + k.val, by omega⟩) =
      wordDeg deg v := by
    simp only [wordDeg]; apply finSum_congr; intro ⟨k, hk⟩
    have h1 : ¬ (l + k < l) := by omega
    have h2 : l + k < l + n := by omega
    simp only [spliceWord, h1, h2, ↓reduceDIte]
    congr 2; apply Fin.ext; simp only; omega
  have hm_u : wordDeg deg (fun k : Fin 1 => u ⟨l + k.val, by omega⟩) = deg (u ⟨l, by omega⟩) := by
    simp only [wordDeg, finSum_one]; rfl
  have hs : finSum (fun k : Fin r => deg (spliceWord l n r u v ⟨l + n + k.val, by omega⟩)) =
      finSum (fun k : Fin r => deg (u ⟨l + 1 + k.val, by omega⟩)) := by
    apply finSum_congr; intro ⟨k, hk⟩
    have h1 : ¬ (l + n + k < l) := by omega
    have h2 : ¬ (l + n + k < l + n) := by omega
    simp only [spliceWord, h1, h2, ↓reduceDIte]
    congr 2; apply Fin.ext; simp only; omega
  rw [hw, hp, hm_w, hs, hu, hm_u]
  ring

private lemma wordSum_split3 {d l n r : Nat} {K : Type*} [CommRing K]
    (F : (Fin (l + n + r) → Fin d) → K) :
    wordSum d (l + n + r) F =
      wordSum d l (fun p => wordSum d n (fun v => wordSum d r (fun q =>
        F (appendWord (appendWord p v) q)))) := by
  rw [wordSum_append (a := l + n) (b := r)]
  rw [wordSum_append (a := l) (b := n)]

private lemma tensorStrPairing_endCCocomp {d l n r : Nat} {K : Type*} [CommRing K]
    (deg : Fin d → Int) (phi : EndC d (l + n + r) K)
    (f : CoEnd d (l + 1 + r) K) (g : CoEnd d n K) :
    tensorStrPairing deg (endCCocomp deg l n r phi) f g =
    strPairing deg phi (coEndComp deg l n r f g) := by
  simp only [tensorStrPairing, strPairing, endCCocomp, coEndComp]
  rw [wordSum_split3 (l := l) (n := 1) (r := r)]
  rw [wordSum_split3 (l := l) (n := n) (r := r)]
  apply wordSum_congr; intro p
  -- On LHS: wordSum d 1 (fun mid => wordSum d r (fun q => finSum (fun b => wordSum d n (fun v => finSum (fun c => ...)))))
  -- Pull wordSum d n v and wordSum d r q to match RHS!
  have hLHS :
      wordSum d 1 (fun mid => wordSum d r (fun q => finSum (fun b =>
        wordSum d n (fun v => finSum (fun c =>
          koszulSign (endCDeg deg v c) (coEndDeg deg b (appendWord (appendWord p mid) q)) *
            koszulSign (deg b) 1 * koszulSign (deg c) 1 *
            (if appendWord (appendWord p mid) q ⟨l, by omega⟩ = c then
              koszulSign (deg c + coEndDeg deg c v * prefixDeg deg (appendWord (appendWord p mid) q) l (by omega)) 1 *
                phi (spliceWord l n r (appendWord (appendWord p mid) q) v) b
             else 0) *
            f b (appendWord (appendWord p mid) q) * g c v))))) =
      wordSum d n (fun v => wordSum d r (fun q => finSum (fun b => finSum (fun c =>
        koszulSign (endCDeg deg v c) (coEndDeg deg b (appendWord (appendWord p (fun _ : Fin 1 => c)) q)) *
          koszulSign (deg b) 1 * koszulSign (deg c) 1 *
          koszulSign (deg c + coEndDeg deg c v * prefixDeg deg (appendWord (appendWord p (fun _ : Fin 1 => c)) q) l (by omega)) 1 *
          phi (appendWord (appendWord p v) q) b *
          f b (appendWord (appendWord p (fun _ : Fin 1 => c)) q) * g c v)))) := by
    -- Unfold wordSum d 1 into finSum over c0 : Fin d
    simp only [wordSum]
    have hmid : ∀ (c0 : Fin d) (q : Fin r → Fin d),
        appendWord (appendWord p (consWord c0 Fin.elim0)) q ⟨l, by omega⟩ = c0 := by
      intro c0 q
      have h1 : l < l + 1 := by omega
      have h2 : ¬ (l < l) := by omega
      simp only [appendWord, h1, h2, ↓reduceDIte]
      have hz : (⟨l - l, by omega⟩ : Fin 1) = ⟨0, Nat.zero_lt_one⟩ := by ext; simp
      rw [hz]; rfl
    have hcons : ∀ c0 : Fin d, consWord c0 Fin.elim0 = (fun _ : Fin 1 => c0) := by
      intro c0; funext ⟨k, hk⟩
      have hk0 : k = 0 := by omega
      subst hk0; rfl
    have hspl_all : ∀ (c0 : Fin d) (q : Fin r → Fin d) (v : Fin n → Fin d),
        spliceWord l n r (appendWord (appendWord p (fun _ : Fin 1 => c0)) q) v =
        appendWord (appendWord p v) q := by
      intro c0 q v; funext ⟨k, hk⟩
      simp only [spliceWord, appendWord]
      by_cases h1 : k < l
      · have h1' : k < l + 1 := by omega
        have h1'' : k < l + n := by omega
        rw [dif_pos h1, dif_pos h1', dif_pos h1, dif_pos h1'', dif_pos h1]
      · by_cases h2 : k < l + n
        · rw [dif_neg h1, dif_pos h2, dif_pos h2, dif_neg h1]
        · have h3 : ¬ (k - n + 1 < l + 1) := by omega
          rw [dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h2]
          congr 1; apply Fin.ext; simp only; omega
    have hcollapse : ∀ (c0 : Fin d) (q : Fin r → Fin d) (b : Fin d) (v : Fin n → Fin d),
        finSum (fun c : Fin d =>
          koszulSign (endCDeg deg v c) (coEndDeg deg b (appendWord (appendWord p (consWord c0 Fin.elim0)) q)) *
            koszulSign (deg b) 1 * koszulSign (deg c) 1 *
            (if appendWord (appendWord p (consWord c0 Fin.elim0)) q ⟨l, by omega⟩ = c then
              koszulSign (deg c + coEndDeg deg c v *
                prefixDeg deg (appendWord (appendWord p (consWord c0 Fin.elim0)) q) l (by omega)) 1 *
                phi (spliceWord l n r (appendWord (appendWord p (consWord c0 Fin.elim0)) q) v) b
             else 0) *
            f b (appendWord (appendWord p (consWord c0 Fin.elim0)) q) * g c v) =
        koszulSign (endCDeg deg v c0) (coEndDeg deg b (appendWord (appendWord p (fun _ : Fin 1 => c0)) q)) *
          koszulSign (deg b) 1 * koszulSign (deg c0) 1 *
          koszulSign (deg c0 + coEndDeg deg c0 v *
            prefixDeg deg (appendWord (appendWord p (fun _ : Fin 1 => c0)) q) l (by omega)) 1 *
          phi (appendWord (appendWord p v) q) b *
          f b (appendWord (appendWord p (fun _ : Fin 1 => c0)) q) * g c0 v := by
      intro c0 q b v
      have hstep : finSum (fun c : Fin d =>
          koszulSign (endCDeg deg v c) (coEndDeg deg b (appendWord (appendWord p (consWord c0 Fin.elim0)) q)) *
            koszulSign (deg b) 1 * koszulSign (deg c) 1 *
            (if appendWord (appendWord p (consWord c0 Fin.elim0)) q ⟨l, by omega⟩ = c then
              koszulSign (deg c + coEndDeg deg c v *
                prefixDeg deg (appendWord (appendWord p (consWord c0 Fin.elim0)) q) l (by omega)) 1 *
                phi (spliceWord l n r (appendWord (appendWord p (consWord c0 Fin.elim0)) q) v) b
             else 0) *
            f b (appendWord (appendWord p (consWord c0 Fin.elim0)) q) * g c v) =
          finSum (fun c : Fin d => if c0 = c then
            koszulSign (endCDeg deg v c) (coEndDeg deg b (appendWord (appendWord p (fun _ : Fin 1 => c)) q)) *
              koszulSign (deg b) 1 * koszulSign (deg c) 1 *
              koszulSign (deg c + coEndDeg deg c v *
                prefixDeg deg (appendWord (appendWord p (fun _ : Fin 1 => c)) q) l (by omega)) 1 *
              phi (appendWord (appendWord p v) q) b *
              f b (appendWord (appendWord p (fun _ : Fin 1 => c)) q) * g c v
            else 0) := by
        apply finSum_congr; intro c
        rw [hmid c0 q, hcons c0]
        by_cases hcc : c0 = c
        · subst c; rw [if_pos rfl, if_pos rfl, hspl_all c0 q v]; ring
        · rw [if_neg hcc, if_neg hcc]; ring
      rw [hstep, finSum_ite_eq' c0]
    rw [finSum_congr (fun c0 => wordSum_congr (fun q => finSum_congr (fun b =>
      wordSum_congr (fun v => hcollapse c0 q b v))))]
    have hws_comm : ∀ (a b : Nat) (H : (Fin a → Fin d) → (Fin b → Fin d) → K),
        wordSum d a (fun x => wordSum d b (fun y => H x y)) =
        wordSum d b (fun y => wordSum d a (fun x => H x y)) := by
      intro a
      induction a with
      | zero => intro b H; simp only [wordSum]
      | succ a' ih =>
        intro b H; simp only [wordSum]
        rw [finSum_congr (fun x0 => ih b (fun x' y => H (consWord x0 x') y))]
        rw [← wordSum_finSum_comm]
    have hcomm1 : ∀ (G : Fin d → (Fin r → Fin d) → (Fin n → Fin d) → Fin d → K),
        finSum (fun c0 => wordSum d r (fun q => finSum (fun b => wordSum d n (fun v => G c0 q v b)))) =
        wordSum d n (fun v => wordSum d r (fun q => finSum (fun b => finSum (fun c0 => G c0 q v b)))) := by
      intro G
      rw [← wordSum_finSum_comm]
      have hq : ∀ q : Fin r → Fin d,
          finSum (fun c0 => finSum (fun b => wordSum d n (fun v => G c0 q v b))) =
          wordSum d n (fun v => finSum (fun b => finSum (fun c0 => G c0 q v b))) := by
        intro q
        rw [finSum_comm]
        rw [finSum_congr (fun b => by rw [← wordSum_finSum_comm])]
        rw [← wordSum_finSum_comm]
      rw [wordSum_congr hq, hws_comm]
    exact hcomm1 _
  rw [hLHS]
  apply wordSum_congr; intro v
  apply wordSum_congr; intro q
  apply finSum_congr; intro b
  rw [← finSum_mul_left]
  apply finSum_congr; intro c
  -- Match the extracted words u, v on RHS with appendWord (appendWord p (fun _ : Fin 1 => c)) q and v
  have hu_eq : (fun k : Fin (l + 1 + r) =>
      if h1 : k.val < l then appendWord (appendWord p v) q ⟨k.val, by omega⟩
      else if h2 : k.val = l then c
      else appendWord (appendWord p v) q ⟨k.val - 1 + n, by omega⟩) =
      appendWord (appendWord p (fun _ : Fin 1 => c)) q := by
    funext ⟨k, hk⟩
    simp only [appendWord]
    by_cases h1 : k < l
    · have h1' : k < l + n := by omega
      have h1'' : k < l + 1 := by omega
      rw [dif_pos h1, dif_pos h1', dif_pos h1, dif_pos h1'', dif_pos h1]
    · by_cases h2 : k = l
      · have h2' : k < l + 1 := by omega
        rw [dif_neg h1, dif_pos h2, dif_pos h2', dif_neg h1]
      · have h3 : ¬ (k - 1 + n < l + n) := by omega
        have h4 : ¬ (k < l + 1) := by omega
        rw [dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4]
        congr 1; apply Fin.ext; simp only; omega
  have hv_eq : (fun k : Fin n => appendWord (appendWord p v) q ⟨l + k.val, by omega⟩) = v := by
    funext ⟨k, hk⟩
    have h1 : l + k < l + n := by omega
    have h2 : ¬ (l + k < l) := by omega
    simp only [appendWord, h1, h2, ↓reduceDIte]
    congr 1; apply Fin.ext; simp only; omega
  have hp_eq : prefixDeg deg (appendWord (appendWord p (fun _ : Fin 1 => c)) q) l (by omega) =
      prefixDeg deg (appendWord (appendWord p v) q) l (by omega) := by
    apply prefixDeg_eq_of_prefix; intro ⟨k, hk⟩
    have h1 : k < l + 1 := by omega
    have h2 : k < l + n := by omega
    simp only [appendWord, h1, h2, hk, ↓reduceDIte]
  rw [hu_eq, hv_eq, hp_eq]
  have hks :
      koszulSign (K := K) (endCDeg deg v c) (coEndDeg deg b (appendWord (appendWord p (fun _ : Fin 1 => c)) q)) *
        koszulSign (deg b) 1 * koszulSign (deg c) 1 *
        koszulSign (deg c + coEndDeg deg c v * prefixDeg deg (appendWord (appendWord p v) q) l (by omega)) 1 =
      koszulSign (deg b) 1 *
        koszulSign (coEndDeg deg b (appendWord (appendWord p (fun _ : Fin 1 => c)) q) +
          prefixDeg deg (appendWord (appendWord p v) q) l (by omega)) (coEndDeg deg c v) := by
    rw [koszulSign_mul_pair, koszulSign_mul_pair, koszulSign_mul_pair, koszulSign_mul_pair]
    apply koszulSign_parity_eq
    simp only [endCDeg, coEndDeg]
    set F := wordDeg deg (appendWord (appendWord p (fun _ : Fin 1 => c)) q) - deg b
    set G := wordDeg deg v - deg c
    set P := prefixDeg deg (appendWord (appendWord p v) q) l (by omega)
    have : (((deg c - wordDeg deg v) * F + deg b * 1) * 1 + deg c * 1) * 1 + (deg c + G * P) * 1 -
        (deg b * 1 + (F + P) * G) = 2 * (deg c - G * F) := by ring
    omega
  calc
    koszulSign (endCDeg deg v c) (coEndDeg deg b (appendWord (appendWord p (fun _ : Fin 1 => c)) q)) *
        koszulSign (deg b) 1 * koszulSign (deg c) 1 *
        koszulSign (deg c + coEndDeg deg c v * prefixDeg deg (appendWord (appendWord p v) q) l (by omega)) 1 *
        phi (appendWord (appendWord p v) q) b *
        f b (appendWord (appendWord p (fun _ : Fin 1 => c)) q) * g c v
      = (koszulSign (endCDeg deg v c) (coEndDeg deg b (appendWord (appendWord p (fun _ : Fin 1 => c)) q)) *
          koszulSign (deg b) 1 * koszulSign (deg c) 1 *
          koszulSign (deg c + coEndDeg deg c v * prefixDeg deg (appendWord (appendWord p v) q) l (by omega)) 1) *
        phi (appendWord (appendWord p v) q) b *
        f b (appendWord (appendWord p (fun _ : Fin 1 => c)) q) * g c v := by ring
    _ = (koszulSign (deg b) 1 *
          koszulSign (coEndDeg deg b (appendWord (appendWord p (fun _ : Fin 1 => c)) q) +
            prefixDeg deg (appendWord (appendWord p v) q) l (by omega)) (coEndDeg deg c v)) *
        phi (appendWord (appendWord p v) q) b *
        f b (appendWord (appendWord p (fun _ : Fin 1 => c)) q) * g c v := by rw [hks]
    _ = koszulSign (deg b) 1 * phi (appendWord (appendWord p v) q) b *
        (koszulSign (coEndDeg deg b (appendWord (appendWord p (fun _ : Fin 1 => c)) q) +
            prefixDeg deg (appendWord (appendWord p v) q) l (by omega)) (coEndDeg deg c v) *
          f b (appendWord (appendWord p (fun _ : Fin 1 => c)) q) * g c v) := by ring

private lemma endCCounit_eq_strPairing {d : Nat} {K : Type*} [CommRing K]
    (deg : Fin d → Int) (phi : EndC d 1 K) :
    endCCounit deg phi = strPairing deg phi (coEndUnit d K) := by
  simp only [endCCounit, strPairing, coEndUnit, wordSum]
  rw [finSum_comm]
  apply finSum_congr; intro b
  have hcons : ∀ a : Fin d, consWord a Fin.elim0 = (fun _ : Fin 1 => a) := by
    intro a; funext ⟨k, hk⟩
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  have hcongr :
      finSum (fun a : Fin d =>
        koszulSign (deg b) 1 * phi (consWord a Fin.elim0) b *
          (if consWord a Fin.elim0 0 = b then (1 : K) else 0)) =
      finSum (fun a : Fin d => if a = b then koszulSign (deg b) 1 * phi (fun _ => a) b else 0) := by
    apply finSum_congr; intro a
    rw [hcons a]
    by_cases hab : a = b <;> simp [hab]
  rw [hcongr, finSum_ite_eq b (fun a => koszulSign (deg b) 1 * phi (fun _ => a) b)]

private lemma tensorStrPairing_eq_imp_eq {d m n : Nat} {K : Type*} [CommRing K]
    (deg : Fin d → Int) (T₁ T₂ : EndCTensor d m n K)
    (h : ∀ f g, tensorStrPairing deg T₁ f g = tensorStrPairing deg T₂ f g) :
    T₁ = T₂ := by
  funext u₀ b₀ v₀ c₀
  let f₀ : CoEnd d m K := fun b u => if b = b₀ ∧ u = u₀ then 1 else 0
  let g₀ : CoEnd d n K := fun c v => if c = c₀ ∧ v = v₀ then 1 else 0
  have heval : ∀ T : EndCTensor d m n K,
      tensorStrPairing deg T f₀ g₀ =
      koszulSign (endCDeg deg v₀ c₀) (coEndDeg deg b₀ u₀) *
        koszulSign (deg b₀) 1 * koszulSign (deg c₀) 1 * T u₀ b₀ v₀ c₀ := by
    intro T
    simp only [tensorStrPairing, f₀, g₀]
    have hinner : ∀ u b,
        wordSum d n (fun v => finSum (fun c =>
          koszulSign (endCDeg deg v c) (coEndDeg deg b u) *
            koszulSign (deg b) 1 * koszulSign (deg c) 1 * T u b v c *
            (if b = b₀ ∧ u = u₀ then 1 else 0) * (if c = c₀ ∧ v = v₀ then 1 else 0))) =
        koszulSign (endCDeg deg v₀ c₀) (coEndDeg deg b u) *
          koszulSign (deg b) 1 * koszulSign (deg c₀) 1 * T u b v₀ c₀ *
          (if b = b₀ ∧ u = u₀ then 1 else 0) := by
      intro u b
      have h1 : wordSum d n (fun v => finSum (fun c =>
          koszulSign (endCDeg deg v c) (coEndDeg deg b u) *
            koszulSign (deg b) 1 * koszulSign (deg c) 1 * T u b v c *
            (if b = b₀ ∧ u = u₀ then 1 else 0) * (if c = c₀ ∧ v = v₀ then 1 else 0))) =
          wordSum d n (fun v => if v = v₀ then
            koszulSign (endCDeg deg v c₀) (coEndDeg deg b u) *
              koszulSign (deg b) 1 * koszulSign (deg c₀) 1 * T u b v c₀ *
              (if b = b₀ ∧ u = u₀ then 1 else 0)
            else 0) := by
        apply wordSum_congr; intro v
        by_cases hv : v = v₀
        · subst v
          rw [if_pos rfl]
          have hc : finSum (fun c : Fin d =>
              koszulSign (endCDeg deg v₀ c) (coEndDeg deg b u) *
                koszulSign (deg b) 1 * koszulSign (deg c) 1 * T u b v₀ c *
                (if b = b₀ ∧ u = u₀ then 1 else 0) * (if c = c₀ ∧ v₀ = v₀ then 1 else 0)) =
              finSum (fun c : Fin d => if c = c₀ then
                koszulSign (endCDeg deg v₀ c) (coEndDeg deg b u) *
                  koszulSign (deg b) 1 * koszulSign (deg c) 1 * T u b v₀ c *
                  (if b = b₀ ∧ u = u₀ then 1 else 0)
                else 0) := by
            apply finSum_congr; intro c; by_cases hc : c = c₀ <;> simp [hc]
          rw [hc, finSum_ite_eq c₀]
        · rw [if_neg hv]
          have h0 : finSum (fun c : Fin d =>
              koszulSign (endCDeg deg v c) (coEndDeg deg b u) *
                koszulSign (deg b) 1 * koszulSign (deg c) 1 * T u b v c *
                (if b = b₀ ∧ u = u₀ then 1 else 0) * (if c = c₀ ∧ v = v₀ then 1 else 0)) = 0 := by
            rw [finSum_congr (g := fun _ => 0) (fun c => by simp [hv]), finSum_zero]
          exact h0
      rw [h1, wordSum_ite_eq v₀]
    rw [wordSum_congr (fun u => finSum_congr (fun b => hinner u b))]
    have houter :
        wordSum d m (fun u => finSum (fun b =>
          koszulSign (endCDeg deg v₀ c₀) (coEndDeg deg b u) *
            koszulSign (deg b) 1 * koszulSign (deg c₀) 1 * T u b v₀ c₀ *
            (if b = b₀ ∧ u = u₀ then 1 else 0))) =
        wordSum d m (fun u => if u = u₀ then
          koszulSign (endCDeg deg v₀ c₀) (coEndDeg deg b₀ u) *
            koszulSign (deg b₀) 1 * koszulSign (deg c₀) 1 * T u b₀ v₀ c₀
          else 0) := by
      apply wordSum_congr; intro u
      by_cases hu : u = u₀
      · subst u
        rw [if_pos rfl]
        have hb : finSum (fun b : Fin d =>
            koszulSign (endCDeg deg v₀ c₀) (coEndDeg deg b u₀) *
              koszulSign (deg b) 1 * koszulSign (deg c₀) 1 * T u₀ b v₀ c₀ *
              (if b = b₀ ∧ u₀ = u₀ then 1 else 0)) =
            finSum (fun b : Fin d => if b = b₀ then
              koszulSign (endCDeg deg v₀ c₀) (coEndDeg deg b u₀) *
                koszulSign (deg b) 1 * koszulSign (deg c₀) 1 * T u₀ b v₀ c₀
              else 0) := by
          apply finSum_congr; intro b; by_cases hb : b = b₀ <;> simp [hb]
        rw [hb, finSum_ite_eq b₀]
      · rw [if_neg hu]
        have h0 : finSum (fun b : Fin d =>
            koszulSign (endCDeg deg v₀ c₀) (coEndDeg deg b u) *
              koszulSign (deg b) 1 * koszulSign (deg c₀) 1 * T u b v₀ c₀ *
              (if b = b₀ ∧ u = u₀ then 1 else 0)) = 0 := by
          rw [finSum_congr (g := fun _ => 0) (fun b => by simp [hu]), finSum_zero]
        exact h0
    rw [houter, wordSum_ite_eq u₀]
  have h12 := h f₀ g₀
  rw [heval T₁, heval T₂] at h12
  set s := koszulSign (K := K) (endCDeg deg v₀ c₀) (coEndDeg deg b₀ u₀) *
    koszulSign (deg b₀) 1 * koszulSign (deg c₀) 1
  have hs2 : s * s = 1 := by
    have h1 := koszulSign_mul_self (K := K) (endCDeg deg v₀ c₀) (coEndDeg deg b₀ u₀)
    have h2 := koszulSign_mul_self (K := K) (deg b₀) 1
    have h3 := koszulSign_mul_self (K := K) (deg c₀) 1
    calc
      s * s = (koszulSign (endCDeg deg v₀ c₀) (coEndDeg deg b₀ u₀) *
                koszulSign (endCDeg deg v₀ c₀) (coEndDeg deg b₀ u₀)) *
              (koszulSign (deg b₀) 1 * koszulSign (deg b₀) 1) *
              (koszulSign (deg c₀) 1 * koszulSign (deg c₀) 1) := by ring
      _ = 1 * 1 * 1 := by rw [h1, h2, h3]
      _ = 1 := by ring
  calc
    T₁ u₀ b₀ v₀ c₀ = (s * s) * T₁ u₀ b₀ v₀ c₀ := by rw [hs2, one_mul]
    _ = s * (s * T₁ u₀ b₀ v₀ c₀) := by ring
    _ = s * (s * T₂ u₀ b₀ v₀ c₀) := by rw [h12]
    _ = (s * s) * T₂ u₀ b₀ v₀ c₀ := by ring
    _ = T₂ u₀ b₀ v₀ c₀ := by rw [hs2, one_mul]

private lemma endCCocomp_unique {d : Nat} {K : Type*} [CommRing K]
    (deg : Fin d → Int)
    (cocomp' : ∀ l n r, EndC d (l + n + r) K → EndCTensor d (l + 1 + r) n K)
    (h : ∀ l n r phi f g,
      tensorStrPairing deg (cocomp' l n r phi) f g =
      strPairing deg phi (coEndComp deg l n r f g)) :
    cocomp' = endCCocomp deg := by
  funext l n r phi
  apply tensorStrPairing_eq_imp_eq deg
  intro f g
  rw [h l n r phi f g, tensorStrPairing_endCCocomp]

/-! ## Section 5: dg Cooperad Axioms for End^c_V -/

private lemma endCCocomp_seq_assoc {d : Nat} {K : Type*} [CommRing K]
    (deg : Fin d → Int) (l₁ l₂ k r₂ r₁ : Nat)
    (phi : EndC d (l₁ + (l₂ + k + r₂) + r₁) K)
    (u : Fin (l₁ + 1 + r₁) → Fin d) (b : Fin d)
    (v : Fin (l₂ + 1 + r₂) → Fin d) (c : Fin d)
    (w : Fin k → Fin d) (e : Fin d) :
    (let step1 := endCCocomp deg (l₁ + l₂) k (r₂ + r₁) (castEndC (by omega) phi)
     endCCocomp deg l₁ (l₂ + 1 + r₂) r₁ (castEndC (by omega) (fun x y => step1 x y w e)) u b v c) =
    (let step1 := endCCocomp deg l₁ (l₂ + k + r₂) r₁ phi
     endCCocomp deg l₂ k r₂ (fun x y => step1 u b x y) v c w e) := by
  simp only [endCCocomp, castEndC]
  by_cases huc : u ⟨l₁, by omega⟩ = c
  · by_cases hve : v ⟨l₂, by omega⟩ = e
    · have hslot : (castWord (by omega) (spliceWord l₁ (l₂ + 1 + r₂) r₁ u v) :
          Fin (l₁ + l₂ + 1 + (r₂ + r₁)) → Fin d) ⟨l₁ + l₂, by omega⟩ = e := by
        simp only [castWord, Fin.cast, spliceWord]
        have h1 : ¬ (l₁ + l₂ < l₁) := by omega
        have h2 : l₁ + l₂ < l₁ + (l₂ + 1 + r₂) := by omega
        rw [dif_neg h1, dif_pos h2]
        have hidx : (⟨l₁ + l₂ - l₁, by omega⟩ : Fin (l₂ + 1 + r₂)) = ⟨l₂, by omega⟩ := by
          apply Fin.ext; simp only; omega
        rw [hidx, hve]
      rw [if_pos huc, if_pos hslot, if_pos hve, if_pos huc]
      have hw_eq : castWord (by omega)
          (spliceWord (l₁ + l₂) k (r₂ + r₁)
            (castWord (by omega) (spliceWord l₁ (l₂ + 1 + r₂) r₁ u v)) w) =
          spliceWord l₁ (l₂ + k + r₂) r₁ u (spliceWord l₂ k r₂ v w) := by
        funext ⟨i, hi⟩
        simp only [castWord, Fin.cast, spliceWord]
        by_cases h1 : i < l₁
        · have ha : i < l₁ + l₂ := by omega
          rw [dif_pos ha, dif_pos h1, dif_pos h1]
        · by_cases h2 : i < l₁ + l₂
          · have hb : i < l₁ + (l₂ + 1 + r₂) := by omega
            have hc : i < l₁ + (l₂ + k + r₂) := by omega
            have hd : i - l₁ < l₂ := by omega
            rw [dif_pos h2, dif_neg h1, dif_pos hb, dif_neg h1, dif_pos hc, dif_pos hd]
          · by_cases h3 : i < l₁ + l₂ + k
            · have hc : i < l₁ + (l₂ + k + r₂) := by omega
              have hd : ¬ (i - l₁ < l₂) := by omega
              have he : i - l₁ < l₂ + k := by omega
              rw [dif_neg h2, dif_pos h3, dif_neg h1, dif_pos hc, dif_neg hd, dif_pos he]
              congr 1; apply Fin.ext; simp only; omega
            · by_cases h4 : i < l₁ + (l₂ + k + r₂)
              · have ha : ¬ (i - k + 1 < l₁) := by omega
                have hb : i - k + 1 < l₁ + (l₂ + 1 + r₂) := by omega
                have hd : ¬ (i - l₁ < l₂) := by omega
                have he : ¬ (i - l₁ < l₂ + k) := by omega
                rw [dif_neg h2, dif_neg h3, dif_neg ha, dif_pos hb, dif_neg h1, dif_pos h4, dif_neg hd, dif_neg he]
                congr 1; apply Fin.ext; simp only; omega
              · have ha : ¬ (i - k + 1 < l₁) := by omega
                have hb : ¬ (i - k + 1 < l₁ + (l₂ + 1 + r₂)) := by omega
                rw [dif_neg h2, dif_neg h3, dif_neg ha, dif_neg hb, dif_neg h1, dif_neg h4]
                congr 1; apply Fin.ext; simp only; omega
      rw [hw_eq]
      have hp12 : prefixDeg deg (castWord (by omega) (spliceWord l₁ (l₂ + 1 + r₂) r₁ u v) :
          Fin (l₁ + l₂ + 1 + (r₂ + r₁)) → Fin d) (l₁ + l₂) (by omega) =
          prefixDeg deg u l₁ (by omega) + prefixDeg deg v l₂ (by omega) := by
        rw [prefixDeg_cast, prefixDeg_add (a := l₁) (b := l₂)]
        have h1 : prefixDeg deg (spliceWord l₁ (l₂ + 1 + r₂) r₁ u v) l₁ (by omega) =
            prefixDeg deg u l₁ (by omega) := by
          apply prefixDeg_eq_of_prefix; intro ⟨i, hi⟩; simp [spliceWord, hi]
        have h2 : finSum (fun j : Fin l₂ => deg (spliceWord l₁ (l₂ + 1 + r₂) r₁ u v ⟨l₁ + j.val, by omega⟩)) =
            prefixDeg deg v l₂ (by omega) := by
          simp only [prefixDeg]; apply finSum_congr; intro ⟨j, hj⟩
          have ha : ¬ (l₁ + j < l₁) := by omega
          have hb : l₁ + j < l₁ + (l₂ + 1 + r₂) := by omega
          simp only [spliceWord, ha, hb, ↓reduceDIte]
          congr 2; apply Fin.ext; simp only; omega
        rw [h1, h2]
      have hvw : wordDeg deg (spliceWord l₂ k r₂ v w) = wordDeg deg v + wordDeg deg w - deg e := by
        rw [wordDeg_splice, hve]
      have hks :
          koszulSign (K := K) (deg c + coEndDeg deg c v * prefixDeg deg u l₁ (by omega)) 1 *
          koszulSign (deg e + coEndDeg deg e w *
            prefixDeg deg (castWord (by omega) (spliceWord l₁ (l₂ + 1 + r₂) r₁ u v) :
              Fin (l₁ + l₂ + 1 + (r₂ + r₁)) → Fin d) (l₁ + l₂) (by omega)) 1 =
          koszulSign (deg e + coEndDeg deg e w * prefixDeg deg v l₂ (by omega)) 1 *
          koszulSign (deg c + coEndDeg deg c (spliceWord l₂ k r₂ v w) * prefixDeg deg u l₁ (by omega)) 1 := by
        rw [hp12, koszulSign_mul_pair, koszulSign_mul_pair]
        apply koszulSign_parity_eq
        simp only [coEndDeg, hvw]
        set P1 := prefixDeg deg u l₁ (by omega)
        set P2 := prefixDeg deg v l₂ (by omega)
        have : ((deg c + (wordDeg deg v - deg c) * P1) * 1 +
              (deg e + (wordDeg deg w - deg e) * (P1 + P2)) * 1) -
            ((deg e + (wordDeg deg w - deg e) * P2) * 1 +
              (deg c + (wordDeg deg v + wordDeg deg w - deg e - deg c) * P1) * 1) = 0 := by ring
        omega
      calc
        koszulSign (deg c + coEndDeg deg c v * prefixDeg deg u l₁ (by omega)) 1 *
          (koszulSign (deg e + coEndDeg deg e w *
            prefixDeg deg (castWord (by omega) (spliceWord l₁ (l₂ + 1 + r₂) r₁ u v) :
              Fin (l₁ + l₂ + 1 + (r₂ + r₁)) → Fin d) (l₁ + l₂) (by omega)) 1 *
            phi (spliceWord l₁ (l₂ + k + r₂) r₁ u (spliceWord l₂ k r₂ v w)) b)
          = (koszulSign (deg c + coEndDeg deg c v * prefixDeg deg u l₁ (by omega)) 1 *
            koszulSign (deg e + coEndDeg deg e w *
              prefixDeg deg (castWord (by omega) (spliceWord l₁ (l₂ + 1 + r₂) r₁ u v) :
                Fin (l₁ + l₂ + 1 + (r₂ + r₁)) → Fin d) (l₁ + l₂) (by omega)) 1) *
            phi (spliceWord l₁ (l₂ + k + r₂) r₁ u (spliceWord l₂ k r₂ v w)) b := by ring
        _ = (koszulSign (deg e + coEndDeg deg e w * prefixDeg deg v l₂ (by omega)) 1 *
            koszulSign (deg c + coEndDeg deg c (spliceWord l₂ k r₂ v w) * prefixDeg deg u l₁ (by omega)) 1) *
            phi (spliceWord l₁ (l₂ + k + r₂) r₁ u (spliceWord l₂ k r₂ v w)) b := by rw [hks]
        _ = koszulSign (deg e + coEndDeg deg e w * prefixDeg deg v l₂ (by omega)) 1 *
            (koszulSign (deg c + coEndDeg deg c (spliceWord l₂ k r₂ v w) * prefixDeg deg u l₁ (by omega)) 1 *
              phi (spliceWord l₁ (l₂ + k + r₂) r₁ u (spliceWord l₂ k r₂ v w)) b) := by ring
    · have hslot : (castWord (by omega) (spliceWord l₁ (l₂ + 1 + r₂) r₁ u v) :
          Fin (l₁ + l₂ + 1 + (r₂ + r₁)) → Fin d) ⟨l₁ + l₂, by omega⟩ ≠ e := by
        simp only [castWord, Fin.cast, spliceWord]
        have h1 : ¬ (l₁ + l₂ < l₁) := by omega
        have h2 : l₁ + l₂ < l₁ + (l₂ + 1 + r₂) := by omega
        rw [dif_neg h1, dif_pos h2]
        have hidx : (⟨l₁ + l₂ - l₁, by omega⟩ : Fin (l₂ + 1 + r₂)) = ⟨l₂, by omega⟩ := by
          apply Fin.ext; simp only; omega
        rw [hidx]; exact hve
      rw [if_pos huc, if_neg hslot, if_neg hve, mul_zero]
  · rw [if_neg huc]
    by_cases hve : v ⟨l₂, by omega⟩ = e
    · rw [if_pos hve, if_neg huc, mul_zero]
    · rw [if_neg hve]

private lemma endCCocomp_par_assoc {d : Nat} {K : Type*} [CommRing K]
    (deg : Fin d → Int) (l n mid k r : Nat)
    (phi : EndC d (l + n + mid + k + r) K)
    (u : Fin (l + 1 + mid + 1 + r) → Fin d) (b : Fin d)
    (v : Fin n → Fin d) (c : Fin d) (w : Fin k → Fin d) (e : Fin d) :
    (let step1 := endCCocomp deg (l + n + mid) k r phi
     endCCocomp deg l n (mid + 1 + r)
       (castEndC (by omega) (fun x y => step1 x y w e)) (castWord (by omega) u) b v c) =
    koszulSign (endCDeg deg v c) (endCDeg deg w e) *
      (let step1 := endCCocomp deg l n (mid + k + r) (castEndC (by omega) phi)
       endCCocomp deg (l + 1 + mid) k r
         (castEndC (by omega) (fun x y => step1 x y v c)) u b w e) := by
  simp only [endCCocomp, castEndC]
  have huc_cast : (castWord (by omega) u : Fin (l + 1 + (mid + 1 + r)) → Fin d) ⟨l, by omega⟩ = u ⟨l, by omega⟩ := rfl
  rw [huc_cast]
  by_cases huc : u ⟨l, by omega⟩ = c
  · by_cases hue : u ⟨l + 1 + mid, by omega⟩ = e
    · have hslotL : (castWord (by omega) (spliceWord l n (mid + 1 + r)
          (castWord (by omega) u : Fin (l + 1 + (mid + 1 + r)) → Fin d) v) :
          Fin (l + n + mid + 1 + r) → Fin d) ⟨l + n + mid, by omega⟩ = e := by
        simp only [castWord, Fin.cast, spliceWord]
        have h1 : ¬ (l + n + mid < l) := by omega
        have h2 : ¬ (l + n + mid < l + n) := by omega
        rw [dif_neg h1, dif_neg h2]
        have hidx : (⟨l + n + mid - n + 1, by omega⟩ : Fin (l + 1 + mid + 1 + r)) = ⟨l + 1 + mid, by omega⟩ := by
          apply Fin.ext; simp only; omega
        rw [hidx, hue]
      have hslotR : (castWord (by omega) (spliceWord (l + 1 + mid) k r u w) :
          Fin (l + 1 + (mid + k + r)) → Fin d) ⟨l, by omega⟩ = c := by
        simp only [castWord, Fin.cast, spliceWord]
        have h1 : l < l + 1 + mid := by omega
        rw [dif_pos h1, huc]
      rw [if_pos huc, if_pos hslotL, if_pos hue, if_pos hslotR]
      have hw_eq :
          spliceWord (l + n + mid) k r
            (castWord (by omega) (spliceWord l n (mid + 1 + r) (castWord (by omega) u) v)) w =
          castWord (by omega)
            (spliceWord l n (mid + k + r)
              (castWord (by omega) (spliceWord (l + 1 + mid) k r u w)) v) := by
        funext ⟨i, hi⟩
        simp only [castWord, Fin.cast, spliceWord]
        by_cases h1 : i < l
        · have ha : i < l + n + mid := by omega
          have hb : i < l + 1 + mid := by omega
          rw [dif_pos ha, dif_pos h1, dif_pos h1, dif_pos hb]
        · by_cases h2 : i < l + n
          · have ha : i < l + n + mid := by omega
            rw [dif_pos ha, dif_neg h1, dif_pos h2, dif_neg h1, dif_pos h2]
          · by_cases h3 : i < l + n + mid
            · have hb : i - n + 1 < l + 1 + mid := by omega
              rw [dif_pos h3, dif_neg h1, dif_neg h2, dif_neg h1, dif_neg h2, dif_pos hb]
            · by_cases h4 : i < l + n + mid + k
              · have hb : ¬ (i - n + 1 < l + 1 + mid) := by omega
                have hc : i - n + 1 < l + 1 + mid + k := by omega
                rw [dif_neg h3, dif_pos h4, dif_neg h1, dif_neg h2, dif_neg hb, dif_pos hc]
                congr 1; apply Fin.ext; simp only; omega
              · have hb : ¬ (i - n + 1 < l + 1 + mid) := by omega
                have hc : ¬ (i - n + 1 < l + 1 + mid + k) := by omega
                have hd : ¬ (i - k + 1 < l) := by omega
                have he : ¬ (i - k + 1 < l + n) := by omega
                rw [dif_neg h3, dif_neg h4, dif_neg hd, dif_neg he, dif_neg h1, dif_neg h2, dif_neg hb, dif_neg hc]
                congr 1; apply Fin.ext; simp only; omega
      rw [hw_eq]
      have hpL1 : prefixDeg deg (castWord (by omega) u : Fin (l + 1 + (mid + 1 + r)) → Fin d) l (by omega) =
          prefixDeg deg u l (by omega) := prefixDeg_cast deg _ u l (by omega)
      have hpR1 : prefixDeg deg (castWord (by omega) (spliceWord (l + 1 + mid) k r u w) :
          Fin (l + 1 + (mid + k + r)) → Fin d) l (by omega) = prefixDeg deg u l (by omega) := by
        apply prefixDeg_eq_of_prefix; intro ⟨i, hi⟩
        have ha : i < l + 1 + mid := by omega
        simp only [castWord, Fin.cast, spliceWord]; rw [dif_pos ha]
      have hpL2 : prefixDeg deg (castWord (by omega) (spliceWord l n (mid + 1 + r) (castWord (by omega) u) v) :
          Fin (l + n + mid + 1 + r) → Fin d) (l + n + mid) (by omega) =
          prefixDeg deg u l (by omega) + wordDeg deg v +
          finSum (fun j : Fin mid => deg (u ⟨l + 1 + j.val, by omega⟩)) := by
        rw [prefixDeg_cast, prefixDeg_add (a := l + n) (b := mid), prefixDeg_add (a := l) (b := n)]
        have h1 : prefixDeg deg (spliceWord l n (mid + 1 + r) (castWord (by omega) u) v) l (by omega) =
            prefixDeg deg u l (by omega) := by
          apply prefixDeg_eq_of_prefix; intro ⟨i, hi⟩; simp [spliceWord, castWord, Fin.cast, hi]
        have h2 : finSum (fun j : Fin n =>
            deg (spliceWord l n (mid + 1 + r) (castWord (by omega) u) v ⟨l + j.val, by omega⟩)) = wordDeg deg v := by
          simp only [wordDeg]; apply finSum_congr; intro ⟨j, hj⟩
          have ha : ¬ (l + j < l) := by omega
          have hb : l + j < l + n := by omega
          simp only [spliceWord, ha, hb, ↓reduceDIte]
          congr 2; apply Fin.ext; simp only; omega
        have h3 : finSum (fun j : Fin mid =>
            deg (spliceWord l n (mid + 1 + r) (castWord (by omega) u) v ⟨l + n + j.val, by omega⟩)) =
            finSum (fun j : Fin mid => deg (u ⟨l + 1 + j.val, by omega⟩)) := by
          apply finSum_congr; intro ⟨j, hj⟩
          have ha : ¬ (l + n + j < l) := by omega
          have hb : ¬ (l + n + j < l + n) := by omega
          simp only [spliceWord, castWord, Fin.cast, ha, hb, ↓reduceDIte]
          congr 2; apply Fin.ext; simp only; omega
        rw [h1, h2, h3]
      have hpR2 : prefixDeg deg u (l + 1 + mid) (by omega) =
          prefixDeg deg u l (by omega) + deg c +
          finSum (fun j : Fin mid => deg (u ⟨l + 1 + j.val, by omega⟩)) := by
        rw [prefixDeg_add (a := l + 1) (b := mid), prefixDeg_add (a := l) (b := 1)]
        have h2 : finSum (fun j : Fin 1 => deg (u ⟨l + j.val, by omega⟩)) = deg c := by
          rw [finSum_one]
          have hidx : (⟨l + (0 : Fin 1).val, by omega⟩ : Fin (l + 1 + mid + 1 + r)) = ⟨l, by omega⟩ := by
            ext; simp
          rw [hidx, huc]
        rw [h2]
      have hks :
          koszulSign (K := K) (deg c + coEndDeg deg c v *
              prefixDeg deg (castWord (by omega) u : Fin (l + 1 + (mid + 1 + r)) → Fin d) l (by omega)) 1 *
            koszulSign (deg e + coEndDeg deg e w *
              prefixDeg deg (castWord (by omega) (spliceWord l n (mid + 1 + r) (castWord (by omega) u) v) :
                Fin (l + n + mid + 1 + r) → Fin d) (l + n + mid) (by omega)) 1 =
          koszulSign (endCDeg deg v c) (endCDeg deg w e) *
            (koszulSign (deg e + coEndDeg deg e w * prefixDeg deg u (l + 1 + mid) (by omega)) 1 *
             koszulSign (deg c + coEndDeg deg c v *
               prefixDeg deg (castWord (by omega) (spliceWord (l + 1 + mid) k r u w) :
                 Fin (l + 1 + (mid + k + r)) → Fin d) l (by omega)) 1) := by
        rw [hpL1, hpL2, hpR1, hpR2, koszulSign_mul_pair, koszulSign_mul_pair, koszulSign_mul_pair]
        apply koszulSign_parity_eq
        simp only [coEndDeg, endCDeg]
        set P := prefixDeg deg u l (by omega)
        set M := finSum (fun j : Fin mid => deg (u ⟨l + 1 + j.val, by omega⟩))
        have : ((deg c + (wordDeg deg v - deg c) * P) * 1 +
              (deg e + (wordDeg deg w - deg e) * (P + wordDeg deg v + M)) * 1) -
            ((deg c - wordDeg deg v) * (deg e - wordDeg deg w) +
              ((deg e + (wordDeg deg w - deg e) * (P + deg c + M)) * 1 +
               (deg c + (wordDeg deg v - deg c) * P) * 1) * 1) = 0 := by ring
        omega
      calc
        koszulSign (deg c + coEndDeg deg c v *
            prefixDeg deg (castWord (by omega) u : Fin (l + 1 + (mid + 1 + r)) → Fin d) l (by omega)) 1 *
          (koszulSign (deg e + coEndDeg deg e w *
            prefixDeg deg (castWord (by omega) (spliceWord l n (mid + 1 + r) (castWord (by omega) u) v) :
              Fin (l + n + mid + 1 + r) → Fin d) (l + n + mid) (by omega)) 1 *
            phi (castWord (by omega) (spliceWord l n (mid + k + r)
              (castWord (by omega) (spliceWord (l + 1 + mid) k r u w)) v)) b)
          = (koszulSign (deg c + coEndDeg deg c v *
              prefixDeg deg (castWord (by omega) u : Fin (l + 1 + (mid + 1 + r)) → Fin d) l (by omega)) 1 *
            koszulSign (deg e + coEndDeg deg e w *
              prefixDeg deg (castWord (by omega) (spliceWord l n (mid + 1 + r) (castWord (by omega) u) v) :
                Fin (l + n + mid + 1 + r) → Fin d) (l + n + mid) (by omega)) 1) *
            phi (castWord (by omega) (spliceWord l n (mid + k + r)
              (castWord (by omega) (spliceWord (l + 1 + mid) k r u w)) v)) b := by ring
        _ = (koszulSign (endCDeg deg v c) (endCDeg deg w e) *
            (koszulSign (deg e + coEndDeg deg e w * prefixDeg deg u (l + 1 + mid) (by omega)) 1 *
             koszulSign (deg c + coEndDeg deg c v *
               prefixDeg deg (castWord (by omega) (spliceWord (l + 1 + mid) k r u w) :
                 Fin (l + 1 + (mid + k + r)) → Fin d) l (by omega)) 1)) *
            phi (castWord (by omega) (spliceWord l n (mid + k + r)
              (castWord (by omega) (spliceWord (l + 1 + mid) k r u w)) v)) b := by rw [hks]
        _ = koszulSign (endCDeg deg v c) (endCDeg deg w e) *
            (koszulSign (deg e + coEndDeg deg e w * prefixDeg deg u (l + 1 + mid) (by omega)) 1 *
              (koszulSign (deg c + coEndDeg deg c v *
                prefixDeg deg (castWord (by omega) (spliceWord (l + 1 + mid) k r u w) :
                  Fin (l + 1 + (mid + k + r)) → Fin d) l (by omega)) 1 *
                phi (castWord (by omega) (spliceWord l n (mid + k + r)
                  (castWord (by omega) (spliceWord (l + 1 + mid) k r u w)) v)) b)) := by ring
    · have hslotL : (castWord (by omega) (spliceWord l n (mid + 1 + r)
          (castWord (by omega) u : Fin (l + 1 + (mid + 1 + r)) → Fin d) v) :
          Fin (l + n + mid + 1 + r) → Fin d) ⟨l + n + mid, by omega⟩ ≠ e := by
        simp only [castWord, Fin.cast, spliceWord]
        have h1 : ¬ (l + n + mid < l) := by omega
        have h2 : ¬ (l + n + mid < l + n) := by omega
        rw [dif_neg h1, dif_neg h2]
        have hidx : (⟨l + n + mid - n + 1, by omega⟩ : Fin (l + 1 + mid + 1 + r)) = ⟨l + 1 + mid, by omega⟩ := by
          apply Fin.ext; simp only; omega
        rw [hidx]; exact hue
      rw [if_pos huc, if_neg hslotL, if_neg hue, mul_zero, mul_zero]
  · rw [if_neg huc]
    by_cases hue : u ⟨l + 1 + mid, by omega⟩ = e
    · have hslotR : (castWord (by omega) (spliceWord (l + 1 + mid) k r u w) :
          Fin (l + 1 + (mid + k + r)) → Fin d) ⟨l, by omega⟩ ≠ c := by
        simp only [castWord, Fin.cast, spliceWord]
        have h1 : l < l + 1 + mid := by omega
        rw [dif_pos h1]; exact huc
      rw [if_pos hue, if_neg hslotR, mul_zero, mul_zero]
    · rw [if_neg hue, mul_zero]

private lemma endCCocomp_counit_left {d n : Nat} {K : Type*} [CommRing K]
    (deg : Fin d → Int) (phi : EndC d n K) (w : Fin n → Fin d) (b : Fin d) :
    endCCounit deg (fun u a => endCCocomp deg 0 n 0 (castEndC (by omega) phi) u a w b) =
    phi w b := by
  simp only [endCCounit, endCCocomp, castEndC]
  have hcongr :
      finSum (fun a : Fin d =>
        koszulSign (deg a) 1 *
          if a = b then
            koszulSign (deg b + coEndDeg deg b w * prefixDeg deg (fun _ : Fin (0 + 1 + 0) => a) 0 (by omega)) 1 *
              phi (castWord (by omega) (spliceWord 0 n 0 (fun _ => a) w)) a
          else 0) =
      finSum (fun a : Fin d => if a = b then phi w b else 0) := by
    apply finSum_congr; intro a
    by_cases hab : a = b
    · subst hab
      rw [if_pos rfl, if_pos rfl, prefixDeg_zero, mul_zero, add_zero]
      have hw : castWord (by omega) (spliceWord 0 n 0 (fun _ => a) w) = w := by
        funext ⟨k, hk⟩
        have h1 : ¬ (k < 0) := by omega
        have h2 : k < 0 + n := by omega
        simp only [castWord, Fin.cast, spliceWord, h1, h2, ↓reduceDIte]; rfl
      rw [hw, ← mul_assoc, koszulSign_mul_self, one_mul]
    · rw [if_neg hab, if_neg hab, mul_zero]
  exact hcongr.trans (finSum_ite_eq b (fun _ => phi w b))

private lemma endCCocomp_counit_right {d l r : Nat} {K : Type*} [CommRing K]
    (deg : Fin d → Int) (phi : EndC d (l + 1 + r) K) (u : Fin (l + 1 + r) → Fin d) (b : Fin d) :
    endCCounit deg (fun v c => endCCocomp deg l 1 r phi u b v c) = phi u b := by
  simp only [endCCounit, endCCocomp]
  have hcongr :
      finSum (fun c : Fin d =>
        koszulSign (deg c) 1 *
          if u ⟨l, by omega⟩ = c then
            koszulSign (deg c + coEndDeg deg c (fun _ : Fin 1 => c) * prefixDeg deg u l (by omega)) 1 *
              phi (spliceWord l 1 r u (fun _ => c)) b
          else 0) =
      finSum (fun c : Fin d => if u ⟨l, by omega⟩ = c then phi u b else 0) := by
    apply finSum_congr; intro c
    by_cases huc : u ⟨l, by omega⟩ = c
    · rw [if_pos huc, if_pos huc]
      have hdeg : coEndDeg deg c (fun _ : Fin 1 => c) = 0 := by
        simp [coEndDeg, wordDeg, finSum_one]
      have hspl : spliceWord l 1 r u (fun _ => c) = u := by
        funext ⟨k, hk⟩
        simp only [spliceWord]
        by_cases h1 : k < l
        · rw [dif_pos h1]
        · by_cases h2 : k < l + 1
          · rw [dif_neg h1, dif_pos h2, ← huc]
            congr 1; apply Fin.ext; simp only; omega
          · rw [dif_neg h1, dif_neg h2]
            congr 1; apply Fin.ext; simp only; omega
      rw [hdeg, zero_mul, add_zero, hspl, ← mul_assoc, koszulSign_mul_self, one_mul]
    · rw [if_neg huc, if_neg huc, mul_zero]
  exact hcongr.trans (finSum_ite_eq' (u ⟨l, by omega⟩) (fun _ => phi u b))

private lemma endCCocomp_diff {d l n r : Nat} {K : Type*} [CommRing K]
    (V : FinChainComplex d K) (phi : EndC d (l + n + r) K) :
    endCCocomp V.deg l n r (diffEndC V (l + n + r) phi) =
    diffEndCTensor V (endCCocomp V.deg l n r phi) := by
  funext u b v c
  simp only [diffEndCTensor, diffEndC, endCCocomp]
  -- Split the Fin (l + 1 + r) sum in diffEndC V (l + 1 + r) into 3 blocks
  rw [finSum_split3 (l := l) (n := 1) (r := r) (F := fun pos =>
    koszulSign (prefixDeg V.deg u pos.val (by omega)) 1 *
      finSum (fun x : Fin d =>
        koszulSign (endCDeg V.deg (updateWord u pos x) b) 1 * V.diff x (u pos) *
          if updateWord u pos x ⟨l, by omega⟩ = c then
            koszulSign (V.deg c + coEndDeg V.deg c v * prefixDeg V.deg (updateWord u pos x) l (by omega)) 1 *
              phi (spliceWord l n r (updateWord u pos x) v) b
          else 0))]
  rw [finSum_one]
  -- Note the middle term of the Fin (l + 1 + r) sum has pos = ⟨l, _⟩, where updateWord u ⟨l,_⟩ x ⟨l,_⟩ = x,
  -- so the if-condition is `x = c`, which collapses the x-sum to a single term!
  have hMidSlot :
      koszulSign (prefixDeg V.deg u (l + (0 : Fin 1).val) (by omega)) 1 *
        finSum (fun x : Fin d =>
          koszulSign (endCDeg V.deg (updateWord u ⟨l + (0 : Fin 1).val, by omega⟩ x) b) 1 *
            V.diff x (u ⟨l + (0 : Fin 1).val, by omega⟩) *
            if updateWord u ⟨l + (0 : Fin 1).val, by omega⟩ x ⟨l, by omega⟩ = c then
              koszulSign (V.deg c + coEndDeg V.deg c v *
                prefixDeg V.deg (updateWord u ⟨l + (0 : Fin 1).val, by omega⟩ x) l (by omega)) 1 *
                phi (spliceWord l n r (updateWord u ⟨l + (0 : Fin 1).val, by omega⟩ x) v) b
            else 0) =
      koszulSign (prefixDeg V.deg u l (by omega)) 1 *
        koszulSign (endCDeg V.deg (updateWord u ⟨l, by omega⟩ c) b) 1 *
        V.diff c (u ⟨l, by omega⟩) *
        koszulSign (V.deg c + coEndDeg V.deg c v * prefixDeg V.deg u l (by omega)) 1 *
        phi (spliceWord l n r u v) b := by
    have hval : l + (0 : Fin 1).val = l := by simp
    simp only [hval]
    have hcongr :
        finSum (fun x : Fin d =>
          koszulSign (endCDeg V.deg (updateWord u ⟨l, by omega⟩ x) b) 1 *
            V.diff x (u ⟨l, by omega⟩) *
            if updateWord u ⟨l, by omega⟩ x ⟨l, by omega⟩ = c then
              koszulSign (V.deg c + coEndDeg V.deg c v *
                prefixDeg V.deg (updateWord u ⟨l, by omega⟩ x) l (by omega)) 1 *
                phi (spliceWord l n r (updateWord u ⟨l, by omega⟩ x) v) b
            else 0) =
        finSum (fun x : Fin d =>
          if x = c then
            koszulSign (endCDeg V.deg (updateWord u ⟨l, by omega⟩ x) b) 1 *
              V.diff x (u ⟨l, by omega⟩) *
              koszulSign (V.deg c + coEndDeg V.deg c v * prefixDeg V.deg u l (by omega)) 1 *
              phi (spliceWord l n r u v) b
          else 0) := by
      apply finSum_congr; intro x
      have hxl : updateWord u ⟨l, by omega⟩ x ⟨l, by omega⟩ = x := by simp [updateWord]
      have hpu : prefixDeg V.deg (updateWord u ⟨l, by omega⟩ x) l (by omega) =
          prefixDeg V.deg u l (by omega) :=
        prefixDeg_update_of_le V.deg u ⟨l, by omega⟩ x l (by omega) (le_refl _)
      have hspl : spliceWord l n r (updateWord u ⟨l, by omega⟩ x) v = spliceWord l n r u v := by
        funext ⟨k, hk⟩
        simp only [spliceWord, updateWord]
        by_cases h1 : k < l
        · have hne : (⟨k, by omega⟩ : Fin (l + 1 + r)) ≠ ⟨l, by omega⟩ := by
            intro h; have hv := congrArg Fin.val h; simp only at hv; omega
          rw [dif_pos h1, if_neg hne, dif_pos h1]
        · by_cases h2 : k < l + n
          · rw [dif_neg h1, dif_pos h2, dif_neg h1, dif_pos h2]
          · have hne : (⟨k - n + 1, by omega⟩ : Fin (l + 1 + r)) ≠ ⟨l, by omega⟩ := by
              intro h; have hv := congrArg Fin.val h; simp only at hv; omega
            rw [dif_neg h1, dif_neg h2, if_neg hne, dif_neg h1, dif_neg h2]
      rw [hxl, hpu, hspl]
      by_cases hxc : x = c
      · rw [if_pos hxc, if_pos hxc]; ring
      · rw [if_neg hxc, if_neg hxc, mul_zero]
    rw [hcongr, finSum_ite_eq c]
    ring
  -- Also collapse the first term of diffEndC V n (which has `if u ⟨l,_⟩ = x`)!
  have hDiffN1 :
      finSum (fun x : Fin d =>
        V.diff c x *
          if u ⟨l, by omega⟩ = x then
            koszulSign (V.deg x + coEndDeg V.deg x v * prefixDeg V.deg u l (by omega)) 1 *
              phi (spliceWord l n r u v) b
          else 0) =
      V.diff c (u ⟨l, by omega⟩) *
        koszulSign (V.deg (u ⟨l, by omega⟩) + coEndDeg V.deg (u ⟨l, by omega⟩) v *
          prefixDeg V.deg u l (by omega)) 1 *
        phi (spliceWord l n r u v) b := by
    have hcongr :
        finSum (fun x : Fin d =>
          V.diff c x *
            if u ⟨l, by omega⟩ = x then
              koszulSign (V.deg x + coEndDeg V.deg x v * prefixDeg V.deg u l (by omega)) 1 *
                phi (spliceWord l n r u v) b
            else 0) =
        finSum (fun x : Fin d =>
          if u ⟨l, by omega⟩ = x then
            V.diff c x *
              koszulSign (V.deg x + coEndDeg V.deg x v * prefixDeg V.deg u l (by omega)) 1 *
              phi (spliceWord l n r u v) b
          else 0) := by
      apply finSum_congr; intro x
      by_cases hux : u ⟨l, by omega⟩ = x
      · rw [if_pos hux, if_pos hux]; ring
      · rw [if_neg hux, if_neg hux, mul_zero]
    rw [hcongr, finSum_ite_eq' (u ⟨l, by omega⟩)]
  -- Show hMidSlot and koszulSign (endCDeg u b) 1 * hDiffN1 are EQUAL (so they cancel as -hMidSlot + ...)!
  have hCancelSlot :
      koszulSign (prefixDeg V.deg u l (by omega)) 1 *
        koszulSign (endCDeg V.deg (updateWord u ⟨l, by omega⟩ c) b) 1 *
        V.diff c (u ⟨l, by omega⟩) *
        koszulSign (V.deg c + coEndDeg V.deg c v * prefixDeg V.deg u l (by omega)) 1 *
        phi (spliceWord l n r u v) b =
      koszulSign (endCDeg V.deg u b) 1 *
        (V.diff c (u ⟨l, by omega⟩) *
          koszulSign (V.deg (u ⟨l, by omega⟩) + coEndDeg V.deg (u ⟨l, by omega⟩) v *
            prefixDeg V.deg u l (by omega)) 1 *
          phi (spliceWord l n r u v) b) := by
    by_cases hd0 : V.diff c (u ⟨l, by omega⟩) = 0
    · simp [hd0]
    have hdc : V.deg c = V.deg (u ⟨l, by omega⟩) - 1 := V.diff_deg _ c hd0
    have hdeg_upd : endCDeg V.deg (updateWord u ⟨l, by omega⟩ c) b = endCDeg V.deg u b + 1 := by
      simp only [endCDeg, wordDeg_update]; omega
    have hks :
        koszulSign (K := K) (prefixDeg V.deg u l (by omega)) 1 *
          koszulSign (endCDeg V.deg (updateWord u ⟨l, by omega⟩ c) b) 1 *
          koszulSign (V.deg c + coEndDeg V.deg c v * prefixDeg V.deg u l (by omega)) 1 =
        koszulSign (endCDeg V.deg u b) 1 *
          koszulSign (V.deg (u ⟨l, by omega⟩) + coEndDeg V.deg (u ⟨l, by omega⟩) v *
            prefixDeg V.deg u l (by omega)) 1 := by
      rw [hdeg_upd, koszulSign_mul_pair, koszulSign_mul_pair, koszulSign_mul_pair]
      apply koszulSign_parity_eq
      simp only [coEndDeg, hdc]
      set P := prefixDeg V.deg u l (by omega)
      have : ((P * 1 + (endCDeg V.deg u b + 1) * 1) * 1 +
            (V.deg (u ⟨l, by omega⟩) - 1 + (wordDeg V.deg v - (V.deg (u ⟨l, by omega⟩) - 1)) * P) * 1) -
          (endCDeg V.deg u b * 1 + (V.deg (u ⟨l, by omega⟩) + (wordDeg V.deg v - V.deg (u ⟨l, by omega⟩)) * P) * 1) =
          2 * P := by ring
      omega
    calc
      koszulSign (prefixDeg V.deg u l (by omega)) 1 *
        koszulSign (endCDeg V.deg (updateWord u ⟨l, by omega⟩ c) b) 1 *
        V.diff c (u ⟨l, by omega⟩) *
        koszulSign (V.deg c + coEndDeg V.deg c v * prefixDeg V.deg u l (by omega)) 1 *
        phi (spliceWord l n r u v) b
        = (koszulSign (prefixDeg V.deg u l (by omega)) 1 *
          koszulSign (endCDeg V.deg (updateWord u ⟨l, by omega⟩ c) b) 1 *
          koszulSign (V.deg c + coEndDeg V.deg c v * prefixDeg V.deg u l (by omega)) 1) *
          V.diff c (u ⟨l, by omega⟩) * phi (spliceWord l n r u v) b := by ring
      _ = (koszulSign (endCDeg V.deg u b) 1 *
          koszulSign (V.deg (u ⟨l, by omega⟩) + coEndDeg V.deg (u ⟨l, by omega⟩) v *
            prefixDeg V.deg u l (by omega)) 1) *
          V.diff c (u ⟨l, by omega⟩) * phi (spliceWord l n r u v) b := by rw [hks]
      _ = koszulSign (endCDeg V.deg u b) 1 *
          (V.diff c (u ⟨l, by omega⟩) *
            koszulSign (V.deg (u ⟨l, by omega⟩) + coEndDeg V.deg (u ⟨l, by omega⟩) v *
              prefixDeg V.deg u l (by omega)) 1 *
            phi (spliceWord l n r u v) b) := by ring
  rw [hMidSlot, hDiffN1]
  -- Now case-split on u ⟨l, _⟩ = c!
  by_cases huc : u ⟨l, by omega⟩ = c
  · rw [if_pos huc]
    -- Split the Fin (l + n + r) sum on LHS into 3 blocks
    rw [finSum_split3 (l := l) (n := n) (r := r)]
    have hL1 :
        koszulSign (V.deg c + coEndDeg V.deg c v * prefixDeg V.deg u l (by omega)) 1 *
          finSum (fun x : Fin d => V.diff b x * phi (spliceWord l n r u v) x) =
        finSum (fun x : Fin d => V.diff b x *
          if u ⟨l, by omega⟩ = c then
            koszulSign (V.deg c + coEndDeg V.deg c v * prefixDeg V.deg u l (by omega)) 1 *
              phi (spliceWord l n r u v) x
          else 0) := by
      rw [← finSum_mul_left]
      apply finSum_congr; intro x; rw [if_pos huc]; ring
    have hBlockL :
        koszulSign (V.deg c + coEndDeg V.deg c v * prefixDeg V.deg u l (by omega)) 1 *
          finSum (fun i : Fin l =>
            koszulSign (prefixDeg V.deg (spliceWord l n r u v) i.val (by omega)) 1 *
              finSum (fun x : Fin d =>
                koszulSign (endCDeg V.deg (updateWord (spliceWord l n r u v) ⟨i.val, by omega⟩ x) b) 1 *
                  V.diff x (spliceWord l n r u v ⟨i.val, by omega⟩) *
                  phi (updateWord (spliceWord l n r u v) ⟨i.val, by omega⟩ x) b)) =
        finSum (fun i : Fin l =>
          koszulSign (prefixDeg V.deg u i.val (by omega)) 1 *
            finSum (fun x : Fin d =>
              koszulSign (endCDeg V.deg (updateWord u ⟨i.val, by omega⟩ x) b) 1 *
                V.diff x (u ⟨i.val, by omega⟩) *
                if updateWord u ⟨i.val, by omega⟩ x ⟨l, by omega⟩ = c then
                  koszulSign (V.deg c + coEndDeg V.deg c v *
                    prefixDeg V.deg (updateWord u ⟨i.val, by omega⟩ x) l (by omega)) 1 *
                    phi (spliceWord l n r (updateWord u ⟨i.val, by omega⟩ x) v) b
                else 0)) := by
      rw [← finSum_mul_left]
      apply finSum_congr; intro i
      rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_mul_left]
      apply finSum_congr; intro x
      have hne : (⟨l, by omega⟩ : Fin (l + 1 + r)) ≠ ⟨i.val, by omega⟩ := by
        intro h; have hv := congrArg Fin.val h; simp only at hv; omega
      have huxl : updateWord u ⟨i.val, by omega⟩ x ⟨l, by omega⟩ = c := by
        simp [updateWord, hne, huc]
      have hpi : prefixDeg V.deg (spliceWord l n r u v) i.val (by omega) =
          prefixDeg V.deg u i.val (by omega) := by
        apply prefixDeg_eq_of_prefix; intro ⟨k, hk⟩
        have hkl : k < l := by omega
        simp [spliceWord, hkl]
      have hsi : spliceWord l n r u v ⟨i.val, by omega⟩ = u ⟨i.val, by omega⟩ := by
        simp [spliceWord, i.isLt]
      have hspl : updateWord (spliceWord l n r u v) ⟨i.val, by omega⟩ x =
          spliceWord l n r (updateWord u ⟨i.val, by omega⟩ x) v := by
        funext ⟨k, hk⟩
        simp only [updateWord, spliceWord]
        by_cases h1 : k < l
        · by_cases hki : k = i.val
          · have ha : (⟨k, hk⟩ : Fin (l + n + r)) = ⟨i.val, by omega⟩ := Fin.ext hki
            have hb : (⟨k, by omega⟩ : Fin (l + 1 + r)) = ⟨i.val, by omega⟩ := Fin.ext hki
            rw [if_pos ha, dif_pos h1, if_pos hb]
          · have ha : (⟨k, hk⟩ : Fin (l + n + r)) ≠ ⟨i.val, by omega⟩ := by
              intro h; have hv := congrArg Fin.val h; simp only at hv; exact hki hv
            have hb : (⟨k, by omega⟩ : Fin (l + 1 + r)) ≠ ⟨i.val, by omega⟩ := by
              intro h; have hv := congrArg Fin.val h; simp only at hv; exact hki hv
            rw [if_neg ha, dif_pos h1, dif_pos h1, if_neg hb]
        · have ha : (⟨k, hk⟩ : Fin (l + n + r)) ≠ ⟨i.val, by omega⟩ := by
            intro h; have hv := congrArg Fin.val h; simp only at hv; omega
          by_cases h2 : k < l + n
          · rw [if_neg ha, dif_neg h1, dif_pos h2, dif_neg h1, dif_pos h2]
          · have hb : (⟨k - n + 1, by omega⟩ : Fin (l + 1 + r)) ≠ ⟨i.val, by omega⟩ := by
              intro h; have hv := congrArg Fin.val h; simp only at hv; omega
            rw [if_neg ha, dif_neg h1, dif_neg h2, dif_neg h1, dif_neg h2, if_neg hb]
      rw [if_pos huxl, hpi, hsi, hspl]
      by_cases hd0 : V.diff x (u ⟨i.val, by omega⟩) = 0
      · simp [hd0]
      have hdx : V.deg x = V.deg (u ⟨i.val, by omega⟩) - 1 := V.diff_deg _ x hd0
      have hp_upd : prefixDeg V.deg (updateWord u ⟨i.val, by omega⟩ x) l (by omega) =
          prefixDeg V.deg u l (by omega) - 1 := by
        rw [prefixDeg_update_of_lt V.deg u ⟨i.val, by omega⟩ x l (by omega) i.isLt]; omega
      have hdeg_s : endCDeg V.deg (spliceWord l n r (updateWord u ⟨i.val, by omega⟩ x) v) b =
          endCDeg V.deg (updateWord u ⟨i.val, by omega⟩ x) b - coEndDeg V.deg c v := by
        simp only [endCDeg, coEndDeg, wordDeg_splice, huxl]; ring
      rw [hp_upd, hdeg_s]
      have hks :
          koszulSign (K := K) (V.deg c + coEndDeg V.deg c v * prefixDeg V.deg u l (by omega)) 1 *
          koszulSign (endCDeg V.deg (updateWord u ⟨i.val, by omega⟩ x) b - coEndDeg V.deg c v) 1 =
          koszulSign (endCDeg V.deg (updateWord u ⟨i.val, by omega⟩ x) b) 1 *
          koszulSign (V.deg c + coEndDeg V.deg c v * (prefixDeg V.deg u l (by omega) - 1)) 1 := by
        rw [koszulSign_mul_pair, koszulSign_mul_pair]
        apply koszulSign_parity_eq
        set P := prefixDeg V.deg u l (by omega)
        set G := coEndDeg V.deg c v
        set E := endCDeg V.deg (updateWord u ⟨i.val, by omega⟩ x) b
        have : ((V.deg c + G * P) * 1 + (E - G) * 1) - (E * 1 + (V.deg c + G * (P - 1)) * 1) = 0 := by ring
        omega
      calc
        koszulSign (V.deg c + coEndDeg V.deg c v * prefixDeg V.deg u l (by omega)) 1 *
          (koszulSign (prefixDeg V.deg u i.val (by omega)) 1 *
            (koszulSign (endCDeg V.deg (updateWord u ⟨i.val, by omega⟩ x) b - coEndDeg V.deg c v) 1 *
              V.diff x (u ⟨i.val, by omega⟩) * phi (spliceWord l n r (updateWord u ⟨i.val, by omega⟩ x) v) b))
          = (koszulSign (V.deg c + coEndDeg V.deg c v * prefixDeg V.deg u l (by omega)) 1 *
            koszulSign (endCDeg V.deg (updateWord u ⟨i.val, by omega⟩ x) b - coEndDeg V.deg c v) 1) *
            koszulSign (prefixDeg V.deg u i.val (by omega)) 1 *
            V.diff x (u ⟨i.val, by omega⟩) * phi (spliceWord l n r (updateWord u ⟨i.val, by omega⟩ x) v) b := by ring
        _ = (koszulSign (endCDeg V.deg (updateWord u ⟨i.val, by omega⟩ x) b) 1 *
            koszulSign (V.deg c + coEndDeg V.deg c v * (prefixDeg V.deg u l (by omega) - 1)) 1) *
            koszulSign (prefixDeg V.deg u i.val (by omega)) 1 *
            V.diff x (u ⟨i.val, by omega⟩) * phi (spliceWord l n r (updateWord u ⟨i.val, by omega⟩ x) v) b := by rw [hks]
        _ = koszulSign (prefixDeg V.deg u i.val (by omega)) 1 *
            (koszulSign (endCDeg V.deg (updateWord u ⟨i.val, by omega⟩ x) b) 1 *
              V.diff x (u ⟨i.val, by omega⟩) *
              (koszulSign (V.deg c + coEndDeg V.deg c v * (prefixDeg V.deg u l (by omega) - 1)) 1 *
                phi (spliceWord l n r (updateWord u ⟨i.val, by omega⟩ x) v) b)) := by ring
    have hBlockM :
        koszulSign (V.deg c + coEndDeg V.deg c v * prefixDeg V.deg u l (by omega)) 1 *
          finSum (fun j : Fin n =>
            koszulSign (prefixDeg V.deg (spliceWord l n r u v) (l + j.val) (by omega)) 1 *
              finSum (fun x : Fin d =>
                koszulSign (endCDeg V.deg (updateWord (spliceWord l n r u v) ⟨l + j.val, by omega⟩ x) b) 1 *
                  V.diff x (spliceWord l n r u v ⟨l + j.val, by omega⟩) *
                  phi (updateWord (spliceWord l n r u v) ⟨l + j.val, by omega⟩ x) b)) =
        koszulSign (endCDeg V.deg u b) 1 *
          finSum (fun j : Fin n =>
            koszulSign (prefixDeg V.deg v j.val (by omega)) 1 *
              finSum (fun x : Fin d =>
                koszulSign (endCDeg V.deg (updateWord v j x) c) 1 * V.diff x (v j) *
                  if u ⟨l, by omega⟩ = c then
                    koszulSign (V.deg c + coEndDeg V.deg c (updateWord v j x) *
                      prefixDeg V.deg u l (by omega)) 1 *
                      phi (spliceWord l n r u (updateWord v j x)) b
                  else 0)) := by
      rw [← finSum_mul_left, ← finSum_mul_left]
      apply finSum_congr; intro j
      rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_mul_left, ← finSum_mul_left]
      apply finSum_congr; intro x
      rw [if_pos huc]
      have hsj : spliceWord l n r u v ⟨l + j.val, by omega⟩ = v j := by
        have h1 : ¬ (l + j.val < l) := by omega
        have h2 : l + j.val < l + n := by omega
        simp only [spliceWord, h1, h2, ↓reduceDIte]
        congr 1; apply Fin.ext; simp only; omega
      have hspl : updateWord (spliceWord l n r u v) ⟨l + j.val, by omega⟩ x =
          spliceWord l n r u (updateWord v j x) := by
        funext ⟨k, hk⟩
        simp only [updateWord, spliceWord]
        by_cases h1 : k < l
        · have hne : (⟨k, hk⟩ : Fin (l + n + r)) ≠ ⟨l + j.val, by omega⟩ := by
            intro h; have hv := congrArg Fin.val h; simp only at hv; omega
          rw [if_neg hne, dif_pos h1, dif_pos h1]
        · by_cases h2 : k < l + n
          · by_cases hkj : k = l + j.val
            · have ha : (⟨k, hk⟩ : Fin (l + n + r)) = ⟨l + j.val, by omega⟩ := Fin.ext hkj
              have hb : (⟨k - l, by omega⟩ : Fin n) = j := Fin.ext (by simp only; omega)
              rw [if_pos ha, dif_neg h1, dif_pos h2, if_pos hb]
            · have ha : (⟨k, hk⟩ : Fin (l + n + r)) ≠ ⟨l + j.val, by omega⟩ := by
                intro h; have hv := congrArg Fin.val h; simp only at hv; exact hkj hv
              have hb : (⟨k - l, by omega⟩ : Fin n) ≠ j := by
                intro h; have hv := congrArg Fin.val h; simp only at hv; omega
              rw [if_neg ha, dif_neg h1, dif_pos h2, dif_neg h1, dif_pos h2, if_neg hb]
          · have hne : (⟨k, hk⟩ : Fin (l + n + r)) ≠ ⟨l + j.val, by omega⟩ := by
              intro h; have hv := congrArg Fin.val h; simp only at hv; omega
            rw [if_neg hne, dif_neg h1, dif_neg h2, dif_neg h1, dif_neg h2]
      have hpj : prefixDeg V.deg (spliceWord l n r u v) (l + j.val) (by omega) =
          prefixDeg V.deg u l (by omega) + prefixDeg V.deg v j.val (by omega) := by
        rw [prefixDeg_add (a := l) (b := j.val)]
        have h1 : prefixDeg V.deg (spliceWord l n r u v) l (by omega) =
            prefixDeg V.deg u l (by omega) := by
          apply prefixDeg_eq_of_prefix; intro ⟨k, hk⟩; simp [spliceWord, hk]
        have h2 : finSum (fun k : Fin j.val => V.deg (spliceWord l n r u v ⟨l + k.val, by omega⟩)) =
            prefixDeg V.deg v j.val (by omega) := by
          simp only [prefixDeg]; apply finSum_congr; intro ⟨k, hk⟩
          have ha : ¬ (l + k < l) := by omega
          have hb : l + k < l + n := by omega
          simp only [spliceWord, ha, hb, ↓reduceDIte]
          congr 2; apply Fin.ext; simp only; omega
        rw [h1, h2]
      rw [hsj, hspl, hpj]
      by_cases hd0 : V.diff x (v j) = 0
      · simp [hd0]
      have hdx : V.deg x = V.deg (v j) - 1 := V.diff_deg _ x hd0
      have hdeg_s : endCDeg V.deg (spliceWord l n r u (updateWord v j x)) b =
          endCDeg V.deg u b + endCDeg V.deg (updateWord v j x) c := by
        simp only [endCDeg, wordDeg_splice, huc]; ring
      have hdeg_v : coEndDeg V.deg c (updateWord v j x) = coEndDeg V.deg c v - 1 := by
        simp only [coEndDeg, wordDeg_update]; omega
      rw [hdeg_s, hdeg_v]
      have hks :
          koszulSign (K := K) (V.deg c + coEndDeg V.deg c v * prefixDeg V.deg u l (by omega)) 1 *
          koszulSign (prefixDeg V.deg u l (by omega) + prefixDeg V.deg v j.val (by omega)) 1 *
          koszulSign (endCDeg V.deg u b + endCDeg V.deg (updateWord v j x) c) 1 =
          koszulSign (endCDeg V.deg u b) 1 *
          koszulSign (prefixDeg V.deg v j.val (by omega)) 1 *
          koszulSign (endCDeg V.deg (updateWord v j x) c) 1 *
          koszulSign (V.deg c + (coEndDeg V.deg c v - 1) * prefixDeg V.deg u l (by omega)) 1 := by
        rw [koszulSign_mul_pair, koszulSign_mul_pair, koszulSign_mul_pair,
          koszulSign_mul_pair, koszulSign_mul_pair]
        apply koszulSign_parity_eq
        set P := prefixDeg V.deg u l (by omega)
        set Q := prefixDeg V.deg v j.val (by omega)
        set G := coEndDeg V.deg c v
        set Eu := endCDeg V.deg u b
        set Ev := endCDeg V.deg (updateWord v j x) c
        have : (((V.deg c + G * P) * 1 + (P + Q) * 1) * 1 + (Eu + Ev) * 1) -
            ((((Eu * 1 + Q * 1) * 1 + Ev * 1) * 1) + (V.deg c + (G - 1) * P) * 1) = 2 * P := by ring
        omega
      calc
        koszulSign (V.deg c + coEndDeg V.deg c v * prefixDeg V.deg u l (by omega)) 1 *
          (koszulSign (prefixDeg V.deg u l (by omega) + prefixDeg V.deg v j.val (by omega)) 1 *
            (koszulSign (endCDeg V.deg u b + endCDeg V.deg (updateWord v j x) c) 1 *
              V.diff x (v j) * phi (spliceWord l n r u (updateWord v j x)) b))
          = (koszulSign (V.deg c + coEndDeg V.deg c v * prefixDeg V.deg u l (by omega)) 1 *
            koszulSign (prefixDeg V.deg u l (by omega) + prefixDeg V.deg v j.val (by omega)) 1 *
            koszulSign (endCDeg V.deg u b + endCDeg V.deg (updateWord v j x) c) 1) *
            V.diff x (v j) * phi (spliceWord l n r u (updateWord v j x)) b := by ring
        _ = (koszulSign (endCDeg V.deg u b) 1 *
            koszulSign (prefixDeg V.deg v j.val (by omega)) 1 *
            koszulSign (endCDeg V.deg (updateWord v j x) c) 1 *
            koszulSign (V.deg c + (coEndDeg V.deg c v - 1) * prefixDeg V.deg u l (by omega)) 1) *
            V.diff x (v j) * phi (spliceWord l n r u (updateWord v j x)) b := by rw [hks]
        _ = koszulSign (endCDeg V.deg u b) 1 *
            (koszulSign (prefixDeg V.deg v j.val (by omega)) 1 *
              (koszulSign (endCDeg V.deg (updateWord v j x) c) 1 * V.diff x (v j) *
                (koszulSign (V.deg c + (coEndDeg V.deg c v - 1) * prefixDeg V.deg u l (by omega)) 1 *
                  phi (spliceWord l n r u (updateWord v j x)) b))) := by ring
    have hBlockR :
        koszulSign (V.deg c + coEndDeg V.deg c v * prefixDeg V.deg u l (by omega)) 1 *
          finSum (fun s : Fin r =>
            koszulSign (prefixDeg V.deg (spliceWord l n r u v) (l + n + s.val) (by omega)) 1 *
              finSum (fun x : Fin d =>
                koszulSign (endCDeg V.deg (updateWord (spliceWord l n r u v) ⟨l + n + s.val, by omega⟩ x) b) 1 *
                  V.diff x (spliceWord l n r u v ⟨l + n + s.val, by omega⟩) *
                  phi (updateWord (spliceWord l n r u v) ⟨l + n + s.val, by omega⟩ x) b)) =
        finSum (fun s : Fin r =>
          koszulSign (prefixDeg V.deg u (l + 1 + s.val) (by omega)) 1 *
            finSum (fun x : Fin d =>
              koszulSign (endCDeg V.deg (updateWord u ⟨l + 1 + s.val, by omega⟩ x) b) 1 *
                V.diff x (u ⟨l + 1 + s.val, by omega⟩) *
                if updateWord u ⟨l + 1 + s.val, by omega⟩ x ⟨l, by omega⟩ = c then
                  koszulSign (V.deg c + coEndDeg V.deg c v *
                    prefixDeg V.deg (updateWord u ⟨l + 1 + s.val, by omega⟩ x) l (by omega)) 1 *
                    phi (spliceWord l n r (updateWord u ⟨l + 1 + s.val, by omega⟩ x) v) b
                else 0)) := by
      rw [← finSum_mul_left]
      apply finSum_congr; intro s
      rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_mul_left]
      apply finSum_congr; intro x
      have hne : (⟨l, by omega⟩ : Fin (l + 1 + r)) ≠ ⟨l + 1 + s.val, by omega⟩ := by
        intro h; have hv := congrArg Fin.val h; simp only at hv; omega
      have huxl : updateWord u ⟨l + 1 + s.val, by omega⟩ x ⟨l, by omega⟩ = c := by
        simp [updateWord, hne, huc]
      have hp_upd : prefixDeg V.deg (updateWord u ⟨l + 1 + s.val, by omega⟩ x) l (by omega) =
          prefixDeg V.deg u l (by omega) :=
        prefixDeg_update_of_le V.deg u ⟨l + 1 + s.val, by omega⟩ x l (by omega) (by simp only; omega)
      have hss : spliceWord l n r u v ⟨l + n + s.val, by omega⟩ = u ⟨l + 1 + s.val, by omega⟩ := by
        have h1 : ¬ (l + n + s.val < l) := by omega
        have h2 : ¬ (l + n + s.val < l + n) := by omega
        simp only [spliceWord, h1, h2, ↓reduceDIte]
        congr 1; apply Fin.ext; simp only; omega
      have hspl : updateWord (spliceWord l n r u v) ⟨l + n + s.val, by omega⟩ x =
          spliceWord l n r (updateWord u ⟨l + 1 + s.val, by omega⟩ x) v := by
        funext ⟨k, hk⟩
        simp only [updateWord, spliceWord]
        by_cases h1 : k < l
        · have ha : (⟨k, hk⟩ : Fin (l + n + r)) ≠ ⟨l + n + s.val, by omega⟩ := by
            intro h; have hv := congrArg Fin.val h; simp only at hv; omega
          have hb : (⟨k, by omega⟩ : Fin (l + 1 + r)) ≠ ⟨l + 1 + s.val, by omega⟩ := by
            intro h; have hv := congrArg Fin.val h; simp only at hv; omega
          rw [if_neg ha, dif_pos h1, dif_pos h1, if_neg hb]
        · by_cases h2 : k < l + n
          · have ha : (⟨k, hk⟩ : Fin (l + n + r)) ≠ ⟨l + n + s.val, by omega⟩ := by
              intro h; have hv := congrArg Fin.val h; simp only at hv; omega
            rw [if_neg ha, dif_neg h1, dif_pos h2, dif_neg h1, dif_pos h2]
          · by_cases hks : k = l + n + s.val
            · have ha : (⟨k, hk⟩ : Fin (l + n + r)) = ⟨l + n + s.val, by omega⟩ := Fin.ext hks
              have hb : (⟨k - n + 1, by omega⟩ : Fin (l + 1 + r)) = ⟨l + 1 + s.val, by omega⟩ :=
                Fin.ext (by simp only; omega)
              rw [if_pos ha, dif_neg h1, dif_neg h2, if_pos hb]
            · have ha : (⟨k, hk⟩ : Fin (l + n + r)) ≠ ⟨l + n + s.val, by omega⟩ := by
                intro h; have hv := congrArg Fin.val h; simp only at hv; exact hks hv
              have hb : (⟨k - n + 1, by omega⟩ : Fin (l + 1 + r)) ≠ ⟨l + 1 + s.val, by omega⟩ := by
                intro h; have hv := congrArg Fin.val h; simp only at hv; omega
              rw [if_neg ha, dif_neg h1, dif_neg h2, dif_neg h1, dif_neg h2, if_neg hb]
      rw [if_pos huxl, hp_upd, hss, hspl]
      have hps : prefixDeg V.deg (spliceWord l n r u v) (l + n + s.val) (by omega) =
          prefixDeg V.deg u (l + 1 + s.val) (by omega) + coEndDeg V.deg c v := by
        rw [prefixDeg_add (a := l + n) (b := s.val), prefixDeg_add (a := l) (b := n)]
        rw [prefixDeg_add (a := l + 1) (b := s.val), prefixDeg_add (a := l) (b := 1)]
        have h1 : prefixDeg V.deg (spliceWord l n r u v) l (by omega) =
            prefixDeg V.deg u l (by omega) := by
          apply prefixDeg_eq_of_prefix; intro ⟨k, hk⟩; simp [spliceWord, hk]
        have h2 : finSum (fun k : Fin n => V.deg (spliceWord l n r u v ⟨l + k.val, by omega⟩)) =
            wordDeg V.deg v := by
          simp only [wordDeg]; apply finSum_congr; intro ⟨k, hk⟩
          have ha : ¬ (l + k < l) := by omega
          have hb : l + k < l + n := by omega
          simp only [spliceWord, ha, hb, ↓reduceDIte]
          congr 2; apply Fin.ext; simp only; omega
        have h3 : finSum (fun k : Fin s.val => V.deg (spliceWord l n r u v ⟨l + n + k.val, by omega⟩)) =
            finSum (fun k : Fin s.val => V.deg (u ⟨l + 1 + k.val, by omega⟩)) := by
          apply finSum_congr; intro ⟨k, hk⟩
          have ha : ¬ (l + n + k < l) := by omega
          have hb : ¬ (l + n + k < l + n) := by omega
          simp only [spliceWord, ha, hb, ↓reduceDIte]
          congr 2; apply Fin.ext; simp only; omega
        have h4 : finSum (fun k : Fin 1 => V.deg (u ⟨l + k.val, by omega⟩)) = V.deg c := by
          rw [finSum_one]
          have hidx : (⟨l + (0 : Fin 1).val, by omega⟩ : Fin (l + 1 + r)) = ⟨l, by omega⟩ := by ext; simp
          rw [hidx, huc]
        rw [h1, h2, h3, h4]; simp only [coEndDeg]; ring
      have hdeg_s : endCDeg V.deg (spliceWord l n r (updateWord u ⟨l + 1 + s.val, by omega⟩ x) v) b =
          endCDeg V.deg (updateWord u ⟨l + 1 + s.val, by omega⟩ x) b - coEndDeg V.deg c v := by
        simp only [endCDeg, coEndDeg, wordDeg_splice, huxl]; ring
      rw [hps, hdeg_s]
      have hks :
          koszulSign (K := K) (prefixDeg V.deg u (l + 1 + s.val) (by omega) + coEndDeg V.deg c v) 1 *
          koszulSign (endCDeg V.deg (updateWord u ⟨l + 1 + s.val, by omega⟩ x) b - coEndDeg V.deg c v) 1 =
          koszulSign (prefixDeg V.deg u (l + 1 + s.val) (by omega)) 1 *
          koszulSign (endCDeg V.deg (updateWord u ⟨l + 1 + s.val, by omega⟩ x) b) 1 := by
        rw [koszulSign_mul_pair, koszulSign_mul_pair]
        apply koszulSign_parity_eq
        ring_nf; simp
      calc
        koszulSign (V.deg c + coEndDeg V.deg c v * prefixDeg V.deg u l (by omega)) 1 *
          (koszulSign (prefixDeg V.deg u (l + 1 + s.val) (by omega) + coEndDeg V.deg c v) 1 *
            (koszulSign (endCDeg V.deg (updateWord u ⟨l + 1 + s.val, by omega⟩ x) b - coEndDeg V.deg c v) 1 *
              V.diff x (u ⟨l + 1 + s.val, by omega⟩) *
              phi (spliceWord l n r (updateWord u ⟨l + 1 + s.val, by omega⟩ x) v) b))
          = koszulSign (V.deg c + coEndDeg V.deg c v * prefixDeg V.deg u l (by omega)) 1 *
            (koszulSign (prefixDeg V.deg u (l + 1 + s.val) (by omega) + coEndDeg V.deg c v) 1 *
              koszulSign (endCDeg V.deg (updateWord u ⟨l + 1 + s.val, by omega⟩ x) b - coEndDeg V.deg c v) 1) *
            V.diff x (u ⟨l + 1 + s.val, by omega⟩) *
            phi (spliceWord l n r (updateWord u ⟨l + 1 + s.val, by omega⟩ x) v) b := by ring
        _ = koszulSign (V.deg c + coEndDeg V.deg c v * prefixDeg V.deg u l (by omega)) 1 *
            (koszulSign (prefixDeg V.deg u (l + 1 + s.val) (by omega)) 1 *
              koszulSign (endCDeg V.deg (updateWord u ⟨l + 1 + s.val, by omega⟩ x) b) 1) *
            V.diff x (u ⟨l + 1 + s.val, by omega⟩) *
            phi (spliceWord l n r (updateWord u ⟨l + 1 + s.val, by omega⟩ x) v) b := by rw [hks]
        _ = koszulSign (prefixDeg V.deg u (l + 1 + s.val) (by omega)) 1 *
            (koszulSign (endCDeg V.deg (updateWord u ⟨l + 1 + s.val, by omega⟩ x) b) 1 *
              V.diff x (u ⟨l + 1 + s.val, by omega⟩) *
              (koszulSign (V.deg c + coEndDeg V.deg c v * prefixDeg V.deg u l (by omega)) 1 *
                phi (spliceWord l n r (updateWord u ⟨l + 1 + s.val, by omega⟩ x) v) b)) := by ring
    rw [mul_sub, mul_add, mul_add, hL1, hBlockL, hBlockM, hBlockR, mul_sub, hCancelSlot]
    ring
  · -- Case u ⟨l, _⟩ ≠ c: every term except the cancelling pair is 0!
    rw [if_neg huc]
    have hz1 : finSum (fun x : Fin d => V.diff b x *
        if u ⟨l, by omega⟩ = c then
          koszulSign (V.deg c + coEndDeg V.deg c v * prefixDeg V.deg u l (by omega)) 1 *
            phi (spliceWord l n r u v) x
        else 0) = 0 := by
      rw [finSum_congr (fun x => by rw [if_neg huc, mul_zero])]; exact finSum_zero
    have hzL : finSum (fun i : Fin l =>
        koszulSign (prefixDeg V.deg u i.val (by omega)) 1 *
          finSum (fun x : Fin d =>
            koszulSign (endCDeg V.deg (updateWord u ⟨i.val, by omega⟩ x) b) 1 *
              V.diff x (u ⟨i.val, by omega⟩) *
              if updateWord u ⟨i.val, by omega⟩ x ⟨l, by omega⟩ = c then
                koszulSign (V.deg c + coEndDeg V.deg c v *
                  prefixDeg V.deg (updateWord u ⟨i.val, by omega⟩ x) l (by omega)) 1 *
                  phi (spliceWord l n r (updateWord u ⟨i.val, by omega⟩ x) v) b
              else 0)) = 0 := by
      have hinner : ∀ i : Fin l,
          koszulSign (prefixDeg V.deg u i.val (by omega)) 1 *
            finSum (fun x : Fin d =>
              koszulSign (endCDeg V.deg (updateWord u ⟨i.val, by omega⟩ x) b) 1 *
                V.diff x (u ⟨i.val, by omega⟩) *
                if updateWord u ⟨i.val, by omega⟩ x ⟨l, by omega⟩ = c then
                  koszulSign (V.deg c + coEndDeg V.deg c v *
                    prefixDeg V.deg (updateWord u ⟨i.val, by omega⟩ x) l (by omega)) 1 *
                    phi (spliceWord l n r (updateWord u ⟨i.val, by omega⟩ x) v) b
                else 0) = 0 := by
        intro i
        have hne : (⟨l, by omega⟩ : Fin (l + 1 + r)) ≠ ⟨i.val, by omega⟩ := by
          intro h; have hv := congrArg Fin.val h; simp only at hv; omega
        have h0 : finSum (fun x : Fin d =>
            koszulSign (endCDeg V.deg (updateWord u ⟨i.val, by omega⟩ x) b) 1 *
              V.diff x (u ⟨i.val, by omega⟩) *
              if updateWord u ⟨i.val, by omega⟩ x ⟨l, by omega⟩ = c then
                koszulSign (V.deg c + coEndDeg V.deg c v *
                  prefixDeg V.deg (updateWord u ⟨i.val, by omega⟩ x) l (by omega)) 1 *
                  phi (spliceWord l n r (updateWord u ⟨i.val, by omega⟩ x) v) b
              else 0) = 0 := by
          rw [finSum_congr (fun x => by
            have hxl : updateWord u ⟨i.val, by omega⟩ x ⟨l, by omega⟩ = u ⟨l, by omega⟩ := by
              simp [updateWord, hne]
            rw [hxl, if_neg huc, mul_zero]), finSum_zero]
        rw [h0, mul_zero]
      rw [finSum_congr hinner, finSum_zero]
    have hzR : finSum (fun s : Fin r =>
        koszulSign (prefixDeg V.deg u (l + 1 + s.val) (by omega)) 1 *
          finSum (fun x : Fin d =>
            koszulSign (endCDeg V.deg (updateWord u ⟨l + 1 + s.val, by omega⟩ x) b) 1 *
              V.diff x (u ⟨l + 1 + s.val, by omega⟩) *
              if updateWord u ⟨l + 1 + s.val, by omega⟩ x ⟨l, by omega⟩ = c then
                koszulSign (V.deg c + coEndDeg V.deg c v *
                  prefixDeg V.deg (updateWord u ⟨l + 1 + s.val, by omega⟩ x) l (by omega)) 1 *
                  phi (spliceWord l n r (updateWord u ⟨l + 1 + s.val, by omega⟩ x) v) b
              else 0)) = 0 := by
      have hinner : ∀ s : Fin r,
          koszulSign (prefixDeg V.deg u (l + 1 + s.val) (by omega)) 1 *
            finSum (fun x : Fin d =>
              koszulSign (endCDeg V.deg (updateWord u ⟨l + 1 + s.val, by omega⟩ x) b) 1 *
                V.diff x (u ⟨l + 1 + s.val, by omega⟩) *
                if updateWord u ⟨l + 1 + s.val, by omega⟩ x ⟨l, by omega⟩ = c then
                  koszulSign (V.deg c + coEndDeg V.deg c v *
                    prefixDeg V.deg (updateWord u ⟨l + 1 + s.val, by omega⟩ x) l (by omega)) 1 *
                    phi (spliceWord l n r (updateWord u ⟨l + 1 + s.val, by omega⟩ x) v) b
                else 0) = 0 := by
        intro s
        have hne : (⟨l, by omega⟩ : Fin (l + 1 + r)) ≠ ⟨l + 1 + s.val, by omega⟩ := by
          intro h; have hv := congrArg Fin.val h; simp only at hv; omega
        have h0 : finSum (fun x : Fin d =>
            koszulSign (endCDeg V.deg (updateWord u ⟨l + 1 + s.val, by omega⟩ x) b) 1 *
              V.diff x (u ⟨l + 1 + s.val, by omega⟩) *
              if updateWord u ⟨l + 1 + s.val, by omega⟩ x ⟨l, by omega⟩ = c then
                koszulSign (V.deg c + coEndDeg V.deg c v *
                  prefixDeg V.deg (updateWord u ⟨l + 1 + s.val, by omega⟩ x) l (by omega)) 1 *
                  phi (spliceWord l n r (updateWord u ⟨l + 1 + s.val, by omega⟩ x) v) b
              else 0) = 0 := by
          rw [finSum_congr (fun x => by
            have hxl : updateWord u ⟨l + 1 + s.val, by omega⟩ x ⟨l, by omega⟩ = u ⟨l, by omega⟩ := by
              simp [updateWord, hne]
            rw [hxl, if_neg huc, mul_zero]), finSum_zero]
        rw [h0, mul_zero]
      rw [finSum_congr hinner, finSum_zero]
    have hzN : finSum (fun j : Fin n =>
        koszulSign (prefixDeg V.deg v j.val (by omega)) 1 *
          finSum (fun x : Fin d =>
            koszulSign (endCDeg V.deg (updateWord v j x) c) 1 * V.diff x (v j) *
              if u ⟨l, by omega⟩ = c then
                koszulSign (V.deg c + coEndDeg V.deg c (updateWord v j x) *
                  prefixDeg V.deg u l (by omega)) 1 *
                  phi (spliceWord l n r u (updateWord v j x)) b
              else 0)) = 0 := by
      have hinner : ∀ j : Fin n,
          koszulSign (prefixDeg V.deg v j.val (by omega)) 1 *
            finSum (fun x : Fin d =>
              koszulSign (endCDeg V.deg (updateWord v j x) c) 1 * V.diff x (v j) *
                if u ⟨l, by omega⟩ = c then
                  koszulSign (V.deg c + coEndDeg V.deg c (updateWord v j x) *
                    prefixDeg V.deg u l (by omega)) 1 *
                    phi (spliceWord l n r u (updateWord v j x)) b
                else 0) = 0 := by
        intro j
        have h0 : finSum (fun x : Fin d =>
            koszulSign (endCDeg V.deg (updateWord v j x) c) 1 * V.diff x (v j) *
              if u ⟨l, by omega⟩ = c then
                koszulSign (V.deg c + coEndDeg V.deg c (updateWord v j x) *
                  prefixDeg V.deg u l (by omega)) 1 *
                  phi (spliceWord l n r u (updateWord v j x)) b
              else 0) = 0 := by
          rw [finSum_congr (fun x => by rw [if_neg huc, mul_zero]), finSum_zero]
        rw [h0, mul_zero]
      rw [finSum_congr hinner, finSum_zero]
    rw [hz1, hzL, hzR, hzN, mul_sub, hCancelSlot]
    ring

/-! ## Section 6: Suspension Cooperad S^c = End^c_{sK} and Final Solution -/

private lemma suspension_cocomp_spec {K : Type*} [CommRing K]
    (cocomp : ∀ l n r, EndC 1 (l + n + r) K → EndCTensor 1 (l + 1 + r) n K)
    (counit : EndC 1 1 K → K)
    (hcocomp : ∀ l n r phi f g,
      tensorStrPairing (suspensionComplex K).deg (cocomp l n r phi) f g =
      strPairing (suspensionComplex K).deg phi
        (coEndComp (suspensionComplex K).deg l n r f g))
    (hcounit : ∀ phi, counit phi = strPairing (suspensionComplex K).deg phi (coEndUnit 1 K)) :
    (∀ l n r u b v c,
      cocomp l n r (suspensionBasis (l + n + r)) u b v c =
      koszulSign (1 + ((n : Int) - 1) * (l : Int)) 1) ∧
    counit (suspensionBasis 1) = -1 ∧
    ((2 : K) ≠ 0 →
      cocomp 0 2 1 (suspensionBasis 3) (fun _ => 0) 0 (fun _ => 0) 0 ≠
      cocomp 1 2 0 (suspensionBasis 3) (fun _ => 0) 0 (fun _ => 0) 0) := by
  have heq : cocomp = endCCocomp (suspensionComplex K).deg :=
    endCCocomp_unique (suspensionComplex K).deg cocomp hcocomp
  subst heq
  have hformula : ∀ l n r u b v c,
      endCCocomp (K := K) (suspensionComplex K).deg l n r (suspensionBasis (l + n + r)) u b v c =
      koszulSign (1 + ((n : Int) - 1) * (l : Int)) 1 := by
    intro l n r u b v c
    simp only [endCCocomp, suspensionBasis, suspensionComplex]
    have huc : u ⟨l, by omega⟩ = c := Subsingleton.elim _ _
    rw [if_pos huc, mul_one]
    have hwd : wordDeg (fun _ : Fin 1 => (1 : Int)) v = (n : Int) := by
      simp only [wordDeg, finSum_const, mul_one]
    have hpd : prefixDeg (fun _ : Fin 1 => (1 : Int)) u l (by omega) = (l : Int) := by
      simp only [prefixDeg, finSum_const, mul_one]
    simp only [coEndDeg, hwd, hpd]
  have hcu : counit (suspensionBasis 1) = -1 := by
    rw [hcounit, ← endCCounit_eq_strPairing]
    simp [endCCounit, suspensionComplex, suspensionBasis, finSum_one, koszulSign]
  refine ⟨hformula, hcu, ?_⟩
  intro h2ne hcontra
  rw [hformula 0 2 1, hformula 1 2 0] at hcontra
  simp [koszulSign] at hcontra
  apply h2ne
  calc
    (2 : K) = 1 - (-1) := by ring
    _ = 1 - 1 := by rw [hcontra]
    _ = 0 := by ring

end OMA.P_mo_271301

theorem OMA.solution : type_of% @OMA.S_mo_271301.main := by
  intro K _
  refine ⟨?_, ?_⟩
  · intro d V
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun l₁ l₂ k r₂ r₁ f g h =>
        OMA.P_mo_271301.coEndComp_seq_assoc V.deg l₁ l₂ k r₂ r₁ f g h
    · exact fun l n mid k r dg dh f g h hg hh b w =>
        OMA.P_mo_271301.coEndComp_par_assoc V.deg l n mid k r dg dh f g h hg hh b w
    · exact fun n f => OMA.P_mo_271301.coEndComp_unit_left V.deg f
    · exact fun l r f => OMA.P_mo_271301.coEndComp_unit_right V.deg f
    · exact fun l n r df f g hf b w =>
        OMA.P_mo_271301.diffCoEnd_comp V l n r df f g hf b w
    · exact fun n dp phi f hphi hf =>
        OMA.P_mo_271301.strPairing_diff V dp phi f hphi hf
    · refine ⟨OMA.P_mo_271301.endCCocomp V.deg, OMA.P_mo_271301.endCCounit V.deg,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact fun l n r phi f g =>
          OMA.P_mo_271301.tensorStrPairing_endCCocomp V.deg phi f g
      · exact fun phi => OMA.P_mo_271301.endCCounit_eq_strPairing V.deg phi
      · exact fun cocomp' h => OMA.P_mo_271301.endCCocomp_unique V.deg cocomp' h
      · exact fun l₁ l₂ k r₂ r₁ phi u b v c w e =>
          OMA.P_mo_271301.endCCocomp_seq_assoc V.deg l₁ l₂ k r₂ r₁ phi u b v c w e
      · exact fun l n mid k r phi u b v c w e =>
          OMA.P_mo_271301.endCCocomp_par_assoc V.deg l n mid k r phi u b v c w e
      · exact fun n phi w b => OMA.P_mo_271301.endCCocomp_counit_left V.deg phi w b
      · exact fun l r phi u b => OMA.P_mo_271301.endCCocomp_counit_right V.deg phi u b
      · exact fun l n r phi => OMA.P_mo_271301.endCCocomp_diff V phi
  · exact fun cocomp counit hcocomp hcounit =>
      OMA.P_mo_271301.suspension_cocomp_spec cocomp counit hcocomp hcounit
