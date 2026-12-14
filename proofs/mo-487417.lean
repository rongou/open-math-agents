import OMAStatements.S_mo_487417

namespace OMA.P_mo_487417

open OMA.S_mo_487417

/-! ## Section 1: Finite Sums (`finSum` and `finSumR`) -/

private lemma neg_add_eq {R : Type} [CommRing R] (a b : R) : -(a + b) = -a + -b := by
  have h : (a + b) + (-a + -b) = 0 := by
    calc (a + b) + (-a + -b)
        = (a + -a) + (b + -b) := by rw [add_assoc, ← add_assoc b, add_comm b (-a), add_assoc (-a), ← add_assoc]
      _ = 0 + 0 := by rw [add_neg_cancel, add_neg_cancel]
      _ = 0 := add_zero 0
  calc -(a + b) = -(a + b) + 0 := (add_zero _).symm
    _ = -(a + b) + ((a + b) + (-a + -b)) := by rw [h]
    _ = (-(a + b) + (a + b)) + (-a + -b) := (add_assoc _ _ _).symm
    _ = 0 + (-a + -b) := by rw [neg_add_cancel]
    _ = -a + -b := zero_add _

private lemma inv_mul_cancel_k {k : Type} [Field k] {a : k} (ha : a ≠ 0) : a⁻¹ * a = 1 := by
  rw [mul_comm, mul_inv_cancel₀ ha]

private lemma one_ne_zero_k {k : Type} [Field k] : (1 : k) ≠ 0 := by
  intro h
  obtain ⟨x, y, hxy⟩ := exists_pair_ne k
  apply hxy
  calc x = x * 1 := (mul_one x).symm
    _ = x * 0 := by rw [h]
    _ = 0 := mul_zero x
    _ = y * 0 := (mul_zero y).symm
    _ = y * 1 := by rw [h]
    _ = y := mul_one y

private lemma add_left_comm_k {R : Type} [CommRing R] (a b c : R) : a + (b + c) = b + (a + c) := by
  rw [← add_assoc, add_comm a b, add_assoc]

private lemma finSum_congr {k : Type} [Field k] {n : Nat} {f g : Fin n → k}
    (h : ∀ i, f i = g i) : finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [h 0, ih (fun i => h i.succ)]

private lemma finSum_cast {k : Type} [Field k] {a b : Nat} (h : a = b) (f : Fin a → k) :
    finSum f = finSum (fun i : Fin b => f ⟨i.val, h ▸ i.isLt⟩) := by
  subst h
  rfl

private lemma finSum_zero {k : Type} [Field k] (n : Nat) :
    finSum (fun _ : Fin n => (0 : k)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finSum, ih]

private lemma finSum_add {k : Type} [Field k] {n : Nat} (f g : Fin n → k) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]
    rw [add_assoc, ← add_assoc (g 0), add_comm (g 0), add_assoc, ← add_assoc]

private lemma finSum_neg {k : Type} [Field k] {n : Nat} (f : Fin n → k) :
    finSum (fun i => -f i) = -finSum f := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f i.succ), neg_add_eq]

private lemma finSum_sub {k : Type} [Field k] {n : Nat} (f g : Fin n → k) :
    finSum (fun i => f i - g i) = finSum f - finSum g := by
  have h1 : (fun i => f i - g i) = (fun i => f i + (-g i)) := by
    funext i; exact sub_eq_add_neg _ _
  rw [h1, finSum_add, finSum_neg, ← sub_eq_add_neg]

private lemma finSum_mul_left {k : Type} [Field k] {n : Nat} (c : k) (f : Fin n → k) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f i.succ), mul_add]

private lemma finSum_mul_right {k : Type} [Field k] {n : Nat} (f : Fin n → k) (c : k) :
    finSum (fun i => f i * c) = finSum f * c := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f i.succ), add_mul]

private lemma finSum_comm {k : Type} [Field k] {m n : Nat} (f : Fin m → Fin n → k) :
    finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    exact (finSum_zero n).symm
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i j => f i.succ j), ← finSum_add]

private lemma finSum_ite_eq {k : Type} [Field k] {n : Nat} (j : Fin n) (f : Fin n → k) :
    finSum (fun i => if i = j then f i else 0) = f j := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    simp only [finSum]
    refine Fin.cases ?_ ?_ j
    · simp only [↓reduceIte]
      have h0 : finSum (fun i : Fin n => if i.succ = (0 : Fin (n + 1)) then f i.succ else 0) = 0 := by
        calc finSum (fun i : Fin n => if i.succ = (0 : Fin (n + 1)) then f i.succ else 0)
            = finSum (fun _ : Fin n => (0 : k)) := finSum_congr (fun i => if_neg (Fin.succ_ne_zero i))
          _ = 0 := finSum_zero n
      rw [h0, add_zero]
    · intro j'
      rw [if_neg (Ne.symm (Fin.succ_ne_zero j')), zero_add]
      have h1 : (fun i : Fin n => if i.succ = j'.succ then f i.succ else 0) =
          (fun i : Fin n => if i = j' then f i.succ else 0) := by
        funext i
        by_cases h : i = j'
        · subst h; simp
        · rw [if_neg (fun h' => h (Fin.ext (Nat.succ.inj (congrArg Fin.val h')))), if_neg h]
      rw [h1]
      exact ih j' (fun i => f i.succ)

private lemma finSum_ite_eq' {k : Type} [Field k] {n : Nat} (j : Fin n) (f : Fin n → k) :
    finSum (fun i => if j = i then f i else 0) = f j := by
  have h1 : finSum (fun i => if j = i then f i else 0) = finSum (fun i => if i = j then f i else 0) :=
    finSum_congr (fun i => by
      by_cases h : i = j
      · subst h; simp
      · rw [if_neg (Ne.symm h), if_neg h])
  rw [h1]
  exact finSum_ite_eq j f

private lemma finSum_const {k : Type} [Field k] (n : Nat) (c : k) :
    finSum (fun _ : Fin n => c) = (n : k) * c := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum, ih, Nat.cast_succ, add_mul, one_mul, add_comm]

private lemma finSum_split {k : Type} [Field k] {m n : Nat} (f : Fin (m + n) → k) :
    finSum f =
    finSum (fun i : Fin m => f ⟨i.val, by omega⟩) +
    finSum (fun j : Fin n => f ⟨m + j.val, by omega⟩) := by
  induction m with
  | zero =>
    have hcast : finSum f = finSum (fun j : Fin n => f ⟨0 + j.val, by omega⟩) := by
      rw [finSum_cast (Nat.zero_add n) f]
      exact finSum_congr (fun j => congrArg f (Fin.ext (by simp)))
    rw [hcast, finSum, zero_add]
  | succ m ih =>
    have heq : (m + 1) + n = (m + n) + 1 := by omega
    rw [finSum_cast heq f, finSum]
    have htail : finSum (fun i : Fin (m + n) => f ⟨i.succ.val, by omega⟩) =
        finSum (fun i : Fin m => f ⟨i.val + 1, by omega⟩) +
        finSum (fun j : Fin n => f ⟨m + j.val + 1, by omega⟩) :=
      ih (fun t : Fin (m + n) => f ⟨t.val + 1, by omega⟩)
    rw [htail]
    simp only [finSum, add_assoc]
    congr 1
    congr 1
    exact finSum_congr (fun j => congrArg f (Fin.ext (by show m + j.val + 1 = m + 1 + j.val; omega)))

private lemma finSum_prod {k : Type} [Field k] {m n : Nat} (f : Fin (m * n) → k) :
    finSum f =
    finSum (fun i : Fin m => finSum (fun j : Fin n =>
      f ⟨i.val * n + j.val, by
        have hi := i.isLt
        have hj := j.isLt
        have h1 : (i.val + 1) * n ≤ m * n := Nat.mul_le_mul_right n hi
        rw [Nat.add_mul, Nat.one_mul] at h1
        omega⟩)) := by
  induction m with
  | zero =>
    rw [finSum_cast (Nat.zero_mul n) f, finSum, finSum]
  | succ m ih =>
    have hmul : (m + 1) * n = n + m * n := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [finSum_cast hmul f, finSum_split]
    simp only [finSum]
    congr 1
    · exact finSum_congr (fun j => congrArg f (Fin.ext (by simp)))
    · rw [ih (fun t : Fin (m * n) => f ⟨n + t.val, by omega⟩)]
      exact finSum_congr (fun i => finSum_congr (fun j => congrArg f (Fin.ext (by
        simp only [Fin.val_succ, Nat.add_mul, Nat.one_mul]
        omega))))

private lemma finSumR_congr {R : Type} [CommRing R] {n : Nat} {f g : Fin n → R}
    (h : ∀ i, f i = g i) : finSumR f = finSumR g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSumR]
    rw [h 0, ih (fun i => h i.succ)]

/-! ## Section 2: Matrix Algebra & `GLMat` -/

private lemma matMul_assoc {k : Type} [Field k] {n : Nat} (A B C : Mat k n) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  simp only [matMul]
  calc finSum (fun t => finSum (fun s => A i s * B s t) * C t j)
      = finSum (fun t => finSum (fun s => A i s * B s t * C t j)) :=
        finSum_congr (fun t => (finSum_mul_right _ _).symm)
    _ = finSum (fun s => finSum (fun t => A i s * B s t * C t j)) := finSum_comm _
    _ = finSum (fun s => A i s * finSum (fun t => B s t * C t j)) :=
        finSum_congr (fun s => by
          calc finSum (fun t => A i s * B s t * C t j)
              = finSum (fun t => A i s * (B s t * C t j)) := finSum_congr (fun t => mul_assoc _ _ _)
            _ = A i s * finSum (fun t => B s t * C t j) := finSum_mul_left _ _)

private lemma matMul_one_left {k : Type} [Field k] {n : Nat} (A : Mat k n) :
    matMul (matOne n) A = A := by
  funext i j
  simp only [matMul, matOne]
  calc finSum (fun t => (if i = t then (1 : k) else 0) * A t j)
      = finSum (fun t => if i = t then A t j else 0) :=
        finSum_congr (fun t => by by_cases h : i = t <;> simp [h])
    _ = A i j := finSum_ite_eq' i (fun t => A t j)

private lemma matMul_one_right {k : Type} [Field k] {n : Nat} (A : Mat k n) :
    matMul A (matOne n) = A := by
  funext i j
  simp only [matMul, matOne]
  calc finSum (fun t => A i t * (if t = j then (1 : k) else 0))
      = finSum (fun t => if t = j then A i t else 0) :=
        finSum_congr (fun t => by by_cases h : t = j <;> simp [h])
    _ = A i j := finSum_ite_eq j (fun t => A i t)

private lemma matTrace_mul_comm {k : Type} [Field k] {n : Nat} (A B : Mat k n) :
    matTrace (matMul A B) = matTrace (matMul B A) := by
  simp only [matTrace, matMul]
  rw [finSum_comm]
  exact finSum_congr (fun j => finSum_congr (fun i => mul_comm (A i j) (B j i)))

private lemma matTrace_one {k : Type} [Field k] (n : Nat) :
    matTrace (matOne (k := k) n) = (n : k) := by
  simp only [matTrace, matOne, ↓reduceIte]
  rw [finSum_const, mul_one]

private lemma matPow_one {k : Type} [Field k] (n m : Nat) :
    matPow (matOne (k := k) n) m = matOne n := by
  induction m with
  | zero => rfl
  | succ m ih => simp [matPow, ih, matMul_one_left]

private def glOne {k : Type} [Field k] (n : Nat) : GLMat k n where
  val := matOne n
  inv := matOne n
  mul_inv := matMul_one_left (matOne n)
  inv_mul := matMul_one_left (matOne n)

private def glInv {k : Type} [Field k] {n : Nat} (A : GLMat k n) : GLMat k n where
  val := A.inv
  inv := A.val
  mul_inv := A.inv_mul
  inv_mul := A.mul_inv

private def glMul {k : Type} [Field k] {n : Nat} (A B : GLMat k n) : GLMat k n where
  val := matMul A.val B.val
  inv := matMul B.inv A.inv
  mul_inv := by rw [matMul_assoc, ← matMul_assoc B.val, B.mul_inv, matMul_one_left, A.mul_inv]
  inv_mul := by rw [matMul_assoc, ← matMul_assoc A.inv, A.inv_mul, matMul_one_left, B.inv_mul]

private def glScalar {k : Type} [Field k] (c : k) (hc : c ≠ 0) : GLMat k 1 where
  val := fun _ _ => c
  inv := fun _ _ => c⁻¹
  mul_inv := by
    funext i j
    have hi : i = 0 := Fin.ext (by omega)
    have hj : j = 0 := Fin.ext (by omega)
    subst hi; subst hj
    simp [matMul, finSum, matOne, mul_inv_cancel₀ hc]
  inv_mul := by
    funext i j
    have hi : i = 0 := Fin.ext (by omega)
    have hj : j = 0 := Fin.ext (by omega)
    subst hi; subst hj
    simp [matMul, finSum, matOne, inv_mul_cancel_k hc]

private lemma matMul_kron {k : Type} [Field k] {m n : Nat}
    (A₁ A₂ : Mat k m) (B₁ B₂ : Mat k n) :
    matMul (matKron A₁ B₁) (matKron A₂ B₂) = matKron (matMul A₁ A₂) (matMul B₁ B₂) := by
  funext i j
  by_cases hn : 0 < n
  · simp only [matMul, matKron, hn, ↓reduceDIte]
    rw [finSum_prod]
    calc finSum (fun a : Fin m => finSum (fun b : Fin n =>
            A₁ ⟨i.val / n, _⟩ ⟨(a.val * n + b.val) / n, _⟩ *
            B₁ ⟨i.val % n, _⟩ ⟨(a.val * n + b.val) % n, _⟩ *
            (A₂ ⟨(a.val * n + b.val) / n, _⟩ ⟨j.val / n, _⟩ *
             B₂ ⟨(a.val * n + b.val) % n, _⟩ ⟨j.val % n, _⟩)))
        = finSum (fun a : Fin m =>
            (A₁ ⟨i.val / n, _⟩ a * A₂ a ⟨j.val / n, _⟩) *
            finSum (fun b : Fin n => B₁ ⟨i.val % n, _⟩ b * B₂ b ⟨j.val % n, _⟩)) :=
          finSum_congr (fun a => by
            calc finSum (fun b : Fin n =>
                    A₁ ⟨i.val / n, _⟩ ⟨(a.val * n + b.val) / n, _⟩ *
                    B₁ ⟨i.val % n, _⟩ ⟨(a.val * n + b.val) % n, _⟩ *
                    (A₂ ⟨(a.val * n + b.val) / n, _⟩ ⟨j.val / n, _⟩ *
                     B₂ ⟨(a.val * n + b.val) % n, _⟩ ⟨j.val % n, _⟩))
                = finSum (fun b : Fin n =>
                    (A₁ ⟨i.val / n, _⟩ a * A₂ a ⟨j.val / n, _⟩) *
                    (B₁ ⟨i.val % n, _⟩ b * B₂ b ⟨j.val % n, _⟩)) :=
                  finSum_congr (fun b => by
                    have hdiv : (a.val * n + b.val) / n = a.val := by
                      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt b.isLt, Nat.zero_add]
                    have hmod : (a.val * n + b.val) % n = b.val := by
                      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b.isLt]
                    have h1 : (⟨(a.val * n + b.val) / n, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq (by
                        have ha := a.isLt; have hb := b.isLt
                        have hle : (a.val + 1) * n ≤ m * n := Nat.mul_le_mul_right n ha
                        rw [Nat.add_mul, Nat.one_mul] at hle; omega : a.val * n + b.val < m * n) (Nat.mul_comm m n))⟩ : Fin m) = a :=
                      Fin.ext hdiv
                    have h2 : (⟨(a.val * n + b.val) % n, Nat.mod_lt _ hn⟩ : Fin n) = b :=
                      Fin.ext hmod
                    have hi_lt : i.val / n < m := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq i.isLt (Nat.mul_comm m n))
                    have hj_lt : j.val / n < m := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq j.isLt (Nat.mul_comm m n))
                    simp only [h1, h2]
                    rw [mul_assoc, ← mul_assoc (B₁ ⟨i.val % n, Nat.mod_lt i.val hn⟩ b),
                        mul_comm (B₁ ⟨i.val % n, Nat.mod_lt i.val hn⟩ b) (A₂ a ⟨j.val / n, hj_lt⟩),
                        mul_assoc (A₂ a ⟨j.val / n, hj_lt⟩), ← mul_assoc])
              _ = (A₁ ⟨i.val / n, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq i.isLt (Nat.mul_comm m n))⟩ a *
                    A₂ a ⟨j.val / n, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq j.isLt (Nat.mul_comm m n))⟩) *
                    finSum (fun b : Fin n => B₁ ⟨i.val % n, Nat.mod_lt i.val hn⟩ b * B₂ b ⟨j.val % n, Nat.mod_lt j.val hn⟩) :=
                  finSum_mul_left _ _)
      _ = finSum (fun a : Fin m => A₁ ⟨i.val / n, _⟩ a * A₂ a ⟨j.val / n, _⟩) *
          finSum (fun b : Fin n => B₁ ⟨i.val % n, _⟩ b * B₂ b ⟨j.val % n, _⟩) :=
          finSum_mul_right (fun a : Fin m => A₁ ⟨i.val / n, _⟩ a * A₂ a ⟨j.val / n, _⟩) _
  · have hn0 : n = 0 := by omega
    subst hn0
    exact (Nat.not_lt_zero i.val (by simpa using i.isLt)).elim

private lemma matKron_one {k : Type} [Field k] (m n : Nat) :
    matKron (matOne (k := k) m) (matOne (k := k) n) = matOne (m * n) := by
  funext i j
  by_cases hn : 0 < n
  · simp only [matKron, hn, ↓reduceDIte, matOne]
    by_cases hij : i = j
    · subst hij; simp
    · rw [if_neg hij]
      by_cases hdiv : i.val / n = j.val / n
      · have hmod : i.val % n ≠ j.val % n := fun hm => hij (Fin.ext (by
          have hi := Nat.div_add_mod i.val n
          have hj := Nat.div_add_mod j.val n
          rw [hdiv, hm] at hi
          exact hi.symm.trans hj))
        have hne : (⟨i.val % n, Nat.mod_lt i.val hn⟩ : Fin n) ≠ ⟨j.val % n, Nat.mod_lt j.val hn⟩ :=
          fun h => hmod (congrArg Fin.val h)
        rw [if_neg hne, mul_zero]
      · have hne : (⟨i.val / n, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq i.isLt (Nat.mul_comm m n))⟩ : Fin m) ≠
            ⟨j.val / n, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq j.isLt (Nat.mul_comm m n))⟩ :=
          fun h => hdiv (congrArg Fin.val h)
        rw [if_neg hne, zero_mul]
  · have hn0 : n = 0 := by omega
    subst hn0
    exact (Nat.not_lt_zero i.val (by simpa using i.isLt)).elim

private def glKron {k : Type} [Field k] {m n : Nat} (A : GLMat k m) (B : GLMat k n) :
    GLMat k (m * n) where
  val := matKron A.val B.val
  inv := matKron A.inv B.inv
  mul_inv := by rw [matMul_kron, A.mul_inv, B.mul_inv, matKron_one]
  inv_mul := by rw [matMul_kron, A.inv_mul, B.inv_mul, matKron_one]

private lemma matKron_upperTri {k : Type} [Field k] {m n : Nat} {A : Mat k m} {B : Mat k n}
    (hA : IsUpperTri A) (hB : IsUpperTri B) : IsUpperTri (matKron A B) := by
  intro i j hij
  by_cases hn : 0 < n
  · simp only [matKron, hn, ↓reduceDIte]
    by_cases hdiv : j.val / n < i.val / n
    · rw [hA _ _ hdiv, zero_mul]
    · have hdiv_eq : j.val / n = i.val / n := by
        have hle : j.val / n ≤ i.val / n := Nat.div_le_div_right (Nat.le_of_lt hij)
        omega
      have hmod : j.val % n < i.val % n := by
        have hi := Nat.div_add_mod i.val n
        have hj := Nat.div_add_mod j.val n
        rw [hdiv_eq] at hj
        omega
      rw [hB _ _ hmod, mul_zero]
  · simp [matKron, hn]

private lemma matMul_blockUpper_gen {k : Type} [Field k] {m n : Nat}
    (A₁ A₂ : Mat k m) (C₁ C₂ : Fin m → Fin n → k) (B₁ B₂ : Mat k n) :
    matMul (matBlockUpper A₁ C₁ B₁) (matBlockUpper A₂ C₂ B₂) =
    matBlockUpper (matMul A₁ A₂)
      (fun i j => finSum (fun t => A₁ i t * C₂ t j) + finSum (fun t => C₁ i t * B₂ t j))
      (matMul B₁ B₂) := by
  funext i j
  simp only [matMul]
  rw [finSum_split]
  by_cases hi : i.val < m <;> by_cases hj : j.val < m
  · simp only [matBlockUpper, hi, hj, ↓reduceDIte, ↓reduceIte]
    have h1 : finSum (fun t : Fin m =>
        (if h : t.val < m then A₁ ⟨i.val, hi⟩ ⟨t.val, h⟩ else C₁ ⟨i.val, hi⟩ ⟨t.val - m, by omega⟩) *
        (if h : t.val < m then A₂ ⟨t.val, h⟩ ⟨j.val, hj⟩ else 0)) =
        finSum (fun t : Fin m => A₁ ⟨i.val, hi⟩ t * A₂ t ⟨j.val, hj⟩) :=
      finSum_congr (fun t => by simp [t.isLt])
    have h2 : finSum (fun t : Fin n =>
        (if h : m + t.val < m then A₁ ⟨i.val, hi⟩ ⟨m + t.val, h⟩ else C₁ ⟨i.val, hi⟩ ⟨m + t.val - m, by omega⟩) *
        (if h : m + t.val < m then A₂ ⟨m + t.val, h⟩ ⟨j.val, hj⟩ else 0)) = 0 := by
      calc finSum (fun t : Fin n => _)
          = finSum (fun _ : Fin n => (0 : k)) :=
            finSum_congr (fun t => by
              have hn : ¬ (m + t.val < m) := by omega
              rw [dif_neg hn, dif_neg hn, mul_zero])
        _ = 0 := finSum_zero n
    rw [h1, h2, add_zero]; rfl
  · simp only [matBlockUpper, hi, hj, ↓reduceDIte, ↓reduceIte]
    congr 1
    · exact finSum_congr (fun t => by simp [t.isLt])
    · exact finSum_congr (fun t => by
        have hn : ¬ (m + t.val < m) := by omega
        simp only [hn, ↓reduceDIte, Nat.add_sub_cancel_left])
  · simp only [matBlockUpper, hi, hj, ↓reduceDIte, ↓reduceIte]
    have h1 : finSum (fun t : Fin m =>
        (if t.val < m then (0 : k) else B₁ ⟨i.val - m, by omega⟩ ⟨t.val - m, by omega⟩) *
        (if h : t.val < m then A₂ ⟨t.val, h⟩ ⟨j.val, hj⟩ else 0)) = 0 := by
      calc finSum (fun t : Fin m => _)
          = finSum (fun _ : Fin m => (0 : k)) := finSum_congr (fun t => by simp [t.isLt])
        _ = 0 := finSum_zero m
    have h2 : finSum (fun t : Fin n =>
        (if m + t.val < m then (0 : k) else B₁ ⟨i.val - m, by omega⟩ ⟨m + t.val - m, by omega⟩) *
        (if h : m + t.val < m then A₂ ⟨m + t.val, h⟩ ⟨j.val, hj⟩ else 0)) = 0 := by
      calc finSum (fun t : Fin n => _)
          = finSum (fun _ : Fin n => (0 : k)) :=
            finSum_congr (fun t => by
              have hn : ¬ (m + t.val < m) := by omega
              rw [if_neg hn, dif_neg hn, mul_zero])
        _ = 0 := finSum_zero n
    rw [h1, h2, add_zero]
  · simp only [matBlockUpper, hi, hj, ↓reduceDIte, ↓reduceIte]
    have h1 : finSum (fun t : Fin m =>
        (if t.val < m then (0 : k) else B₁ ⟨i.val - m, by omega⟩ ⟨t.val - m, by omega⟩) *
        (if h : t.val < m then C₂ ⟨t.val, h⟩ ⟨j.val - m, by omega⟩ else B₂ ⟨t.val - m, by omega⟩ ⟨j.val - m, by omega⟩)) = 0 := by
      calc finSum (fun t : Fin m => _)
          = finSum (fun _ : Fin m => (0 : k)) := finSum_congr (fun t => by simp [t.isLt])
        _ = 0 := finSum_zero m
    have h2 : finSum (fun t : Fin n =>
        (if m + t.val < m then (0 : k) else B₁ ⟨i.val - m, by omega⟩ ⟨m + t.val - m, by omega⟩) *
        (if h : m + t.val < m then C₂ ⟨m + t.val, h⟩ ⟨j.val - m, by omega⟩ else B₂ ⟨m + t.val - m, by omega⟩ ⟨j.val - m, by omega⟩)) =
        finSum (fun t : Fin n => B₁ ⟨i.val - m, by omega⟩ t * B₂ t ⟨j.val - m, by omega⟩) :=
      finSum_congr (fun t => by
        have hn : ¬ (m + t.val < m) := by omega
        rw [if_neg hn, dif_neg hn]
        simp only [Nat.add_sub_cancel_left])
    rw [h1, h2, zero_add]; rfl

private lemma matBlockDiag_one {k : Type} [Field k] (m n : Nat) :
    matBlockUpper (matOne (k := k) m) (fun _ _ => 0) (matOne (k := k) n) = matOne (m + n) := by
  funext i j
  simp only [matBlockUpper, matOne]
  by_cases hi : i.val < m <;> by_cases hj : j.val < m
  · simp only [hi, hj, ↓reduceDIte]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : (⟨i.val, hi⟩ : Fin m) ≠ ⟨j.val, hj⟩ := fun h => hij (Fin.ext (congrArg (Fin.val : Fin m → Nat) h))
      rw [if_neg hij, if_neg hne]
  · simp only [hi, hj, ↓reduceDIte]
    rw [if_neg (fun h => by subst h; exact hj hi)]
  · simp only [hi, hj, ↓reduceDIte, ↓reduceIte]
    rw [if_neg (fun h => by subst h; exact hi hj)]
  · simp only [hi, hj, ↓reduceDIte, ↓reduceIte]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : (⟨i.val - m, by omega⟩ : Fin n) ≠ ⟨j.val - m, by omega⟩ := fun h =>
        hij (Fin.ext (by have hv := congrArg Fin.val h; simp only at hv; omega))
      rw [if_neg hij, if_neg hne]

private def glBlockDiag {k : Type} [Field k] {m n : Nat} (A : GLMat k m) (B : GLMat k n) :
    GLMat k (m + n) where
  val := matBlockUpper A.val (fun _ _ => 0) B.val
  inv := matBlockUpper A.inv (fun _ _ => 0) B.inv
  mul_inv := by
    rw [matMul_blockUpper_gen, A.mul_inv, B.mul_inv]
    have h0 : (fun (i : Fin m) (j : Fin n) =>
        finSum (fun t => A.val i t * (0 : k)) + finSum (fun t => (0 : k) * B.inv t j)) = fun _ _ => 0 := by
      funext i j
      have h1 : finSum (fun t => A.val i t * (0 : k)) = 0 :=
        (finSum_congr (fun _ => mul_zero _)).trans (finSum_zero m)
      have h2 : finSum (fun t => (0 : k) * B.inv t j) = 0 :=
        (finSum_congr (fun _ => zero_mul _)).trans (finSum_zero n)
      rw [h1, h2, add_zero]
    rw [h0, matBlockDiag_one]
  inv_mul := by
    rw [matMul_blockUpper_gen, A.inv_mul, B.inv_mul]
    have h0 : (fun (i : Fin m) (j : Fin n) =>
        finSum (fun t => A.inv i t * (0 : k)) + finSum (fun t => (0 : k) * B.val t j)) = fun _ _ => 0 := by
      funext i j
      have h1 : finSum (fun t => A.inv i t * (0 : k)) = 0 :=
        (finSum_congr (fun _ => mul_zero _)).trans (finSum_zero m)
      have h2 : finSum (fun t => (0 : k) * B.val t j) = 0 :=
        (finSum_congr (fun _ => zero_mul _)).trans (finSum_zero n)
      rw [h1, h2, add_zero]
    rw [h0, matBlockDiag_one]

private def glBlockUpper {k : Type} [Field k] {m n : Nat}
    (A : GLMat k m) (C : Fin m → Fin n → k) (B : GLMat k n) : GLMat k (m + n) where
  val := matBlockUpper A.val C B.val
  inv := matBlockUpper A.inv
    (fun i j => -finSum (fun t => A.inv i t * finSum (fun s => C t s * B.inv s j))) B.inv
  mul_inv := by
    rw [matMul_blockUpper_gen, A.mul_inv, B.mul_inv]
    have h0 : (fun (i : Fin m) (j : Fin n) =>
        finSum (fun t => A.val i t * (-finSum (fun r => A.inv t r * finSum (fun s => C r s * B.inv s j)))) +
        finSum (fun t => C i t * B.inv t j)) = fun _ _ => 0 := by
      funext i j
      have h1 : finSum (fun t => A.val i t * (-finSum (fun r => A.inv t r * finSum (fun s => C r s * B.inv s j)))) =
          -finSum (fun t => C i t * B.inv t j) := by
        calc finSum (fun t => A.val i t * (-finSum (fun r => A.inv t r * finSum (fun s => C r s * B.inv s j))))
            = finSum (fun t => -(A.val i t * finSum (fun r => A.inv t r * finSum (fun s => C r s * B.inv s j)))) :=
              finSum_congr (fun _ => mul_neg _ _)
          _ = -finSum (fun t => A.val i t * finSum (fun r => A.inv t r * finSum (fun s => C r s * B.inv s j))) :=
              finSum_neg _
          _ = -finSum (fun t => finSum (fun r => A.val i t * (A.inv t r * finSum (fun s => C r s * B.inv s j)))) := by
              congr 1; exact finSum_congr (fun _ => (finSum_mul_left _ _).symm)
          _ = -finSum (fun r => finSum (fun t => A.val i t * (A.inv t r * finSum (fun s => C r s * B.inv s j)))) := by
              congr 1; exact finSum_comm _
          _ = -finSum (fun r => if i = r then finSum (fun s => C r s * B.inv s j) else 0) := by
              congr 1
              refine finSum_congr (fun r => ?_)
              calc finSum (fun t => A.val i t * (A.inv t r * finSum (fun s => C r s * B.inv s j)))
                  = finSum (fun t => (A.val i t * A.inv t r) * finSum (fun s => C r s * B.inv s j)) :=
                    finSum_congr (fun _ => (mul_assoc _ _ _).symm)
                _ = finSum (fun t => A.val i t * A.inv t r) * finSum (fun s => C r s * B.inv s j) :=
                    finSum_mul_right _ _
                _ = matOne m i r * finSum (fun s => C r s * B.inv s j) := by
                    rw [show finSum (fun t => A.val i t * A.inv t r) = matMul A.val A.inv i r from rfl, A.mul_inv]
                _ = if i = r then finSum (fun s => C r s * B.inv s j) else 0 := by
                    simp only [matOne]; by_cases h : i = r <;> simp [h]
          _ = -finSum (fun s => C i s * B.inv s j) := by
              congr 1; exact finSum_ite_eq' i _
      rw [h1, neg_add_cancel]
    rw [h0, matBlockDiag_one]
  inv_mul := by
    rw [matMul_blockUpper_gen, A.inv_mul, B.inv_mul]
    have h0 : (fun (i : Fin m) (j : Fin n) =>
        finSum (fun t => A.inv i t * C t j) +
        finSum (fun t => (-finSum (fun r => A.inv i r * finSum (fun s => C r s * B.inv s t))) * B.val t j)) =
        fun _ _ => 0 := by
      funext i j
      have h2 : finSum (fun t => (-finSum (fun r => A.inv i r * finSum (fun s => C r s * B.inv s t))) * B.val t j) =
          -finSum (fun r => A.inv i r * C r j) := by
        calc finSum (fun t => (-finSum (fun r => A.inv i r * finSum (fun s => C r s * B.inv s t))) * B.val t j)
            = finSum (fun t => -(finSum (fun r => A.inv i r * finSum (fun s => C r s * B.inv s t)) * B.val t j)) :=
              finSum_congr (fun _ => neg_mul _ _)
          _ = -finSum (fun t => finSum (fun r => A.inv i r * finSum (fun s => C r s * B.inv s t)) * B.val t j) :=
              finSum_neg _
          _ = -finSum (fun t => finSum (fun r => A.inv i r * finSum (fun s => C r s * B.inv s t) * B.val t j)) := by
              congr 1; exact finSum_congr (fun _ => (finSum_mul_right _ _).symm)
          _ = -finSum (fun r => finSum (fun t => A.inv i r * finSum (fun s => C r s * B.inv s t) * B.val t j)) := by
              congr 1; exact finSum_comm _
          _ = -finSum (fun r => A.inv i r * C r j) := by
              congr 1
              refine finSum_congr (fun r => ?_)
              calc finSum (fun t => A.inv i r * finSum (fun s => C r s * B.inv s t) * B.val t j)
                  = finSum (fun t => A.inv i r * (finSum (fun s => C r s * B.inv s t) * B.val t j)) :=
                    finSum_congr (fun _ => mul_assoc _ _ _)
                _ = A.inv i r * finSum (fun t => finSum (fun s => C r s * B.inv s t) * B.val t j) :=
                    finSum_mul_left _ _
                _ = A.inv i r * finSum (fun t => finSum (fun s => C r s * B.inv s t * B.val t j)) := by
                    congr 1; exact finSum_congr (fun _ => (finSum_mul_right _ _).symm)
                _ = A.inv i r * finSum (fun s => finSum (fun t => C r s * B.inv s t * B.val t j)) := by
                    congr 1; exact finSum_comm _
                _ = A.inv i r * finSum (fun s => if s = j then C r s else 0) := by
                    congr 1
                    refine finSum_congr (fun s => ?_)
                    calc finSum (fun t => C r s * B.inv s t * B.val t j)
                        = finSum (fun t => C r s * (B.inv s t * B.val t j)) :=
                          finSum_congr (fun _ => mul_assoc _ _ _)
                      _ = C r s * finSum (fun t => B.inv s t * B.val t j) := finSum_mul_left _ _
                      _ = C r s * matOne n s j := by
                          rw [show finSum (fun t => B.inv s t * B.val t j) = matMul B.inv B.val s j from rfl, B.inv_mul]
                      _ = if s = j then C r s else 0 := by
                          simp only [matOne]; by_cases h : s = j <;> simp [h]
                _ = A.inv i r * C r j := by
                    congr 1; exact finSum_ite_eq j _
      rw [h2, add_neg_cancel]
    rw [h0, matBlockDiag_one]

/-! ## Section 3: Linear Dependence, Eigenvectors, and Upper-Triangularization -/

private abbrev Vec (k : Type) (n : Nat) := Fin n → k

private def matVec {k : Type} [Field k] {n : Nat} (M : Mat k n) (v : Vec k n) : Vec k n :=
  fun i => finSum (fun j => M i j * v j)

private lemma matVec_mul {k : Type} [Field k] {n : Nat} (A B : Mat k n) (v : Vec k n) :
    matVec (matMul A B) v = matVec A (matVec B v) := by
  funext i
  simp only [matVec, matMul]
  calc finSum (fun j => finSum (fun t => A i t * B t j) * v j)
      = finSum (fun j => finSum (fun t => A i t * B t j * v j)) :=
        finSum_congr (fun _ => (finSum_mul_right _ _).symm)
    _ = finSum (fun t => finSum (fun j => A i t * B t j * v j)) := finSum_comm _
    _ = finSum (fun t => A i t * finSum (fun j => B t j * v j)) :=
        finSum_congr (fun t => by
          calc finSum (fun j => A i t * B t j * v j)
              = finSum (fun j => A i t * (B t j * v j)) := finSum_congr (fun _ => mul_assoc _ _ _)
            _ = A i t * finSum (fun j => B t j * v j) := finSum_mul_left _ _)

private lemma matVec_one {k : Type} [Field k] {n : Nat} (v : Vec k n) :
    matVec (matOne n) v = v := by
  funext i
  simp only [matVec, matOne]
  calc finSum (fun j => (if i = j then (1 : k) else 0) * v j)
      = finSum (fun j => if i = j then v j else 0) :=
        finSum_congr (fun j => by by_cases h : i = j <;> simp [h])
    _ = v i := finSum_ite_eq' i v

private lemma matVec_zero {k : Type} [Field k] {n : Nat} (M : Mat k n) :
    matVec M (fun _ => 0) = fun _ => 0 := by
  funext i
  simp only [matVec]
  exact (finSum_congr (fun _ => mul_zero _)).trans (finSum_zero n)

private lemma matVec_smul {k : Type} [Field k] {n : Nat} (M : Mat k n) (c : k) (v : Vec k n) :
    matVec M (fun i => c * v i) = fun i => c * matVec M v i := by
  funext i
  simp only [matVec]
  calc finSum (fun j => M i j * (c * v j))
      = finSum (fun j => c * (M i j * v j)) :=
        finSum_congr (fun j => by rw [← mul_assoc, mul_comm (M i j) c, mul_assoc])
    _ = c * finSum (fun j => M i j * v j) := finSum_mul_left _ _

private lemma fin_all_zero_or_exists_ne {k : Type} [Field k] [DecidableEq k] :
    ∀ {n : Nat} (f : Fin n → k), (∀ i, f i = 0) ∨ ∃ i, f i ≠ 0
  | 0, _ => Or.inl (fun i => i.elim0)
  | n + 1, f =>
    if h0 : f 0 = 0 then
      match fin_all_zero_or_exists_ne (fun i : Fin n => f i.succ) with
      | Or.inl hall => Or.inl (Fin.cases h0 hall)
      | Or.inr ⟨i, hi⟩ => Or.inr ⟨i.succ, hi⟩
    else
      Or.inr ⟨0, h0⟩

private lemma exists_linDep {k : Type} [Field k] [DecidableEq k] :
    ∀ (n : Nat) (v : Fin (n + 1) → Vec k n),
      ∃ c : Fin (n + 1) → k, (∃ j, c j ≠ 0) ∧ ∀ i : Fin n, finSum (fun j => c j * v j i) = 0
  | 0, _ =>
    ⟨fun _ => 1, ⟨0, one_ne_zero_k⟩, fun i => i.elim0⟩
  | n + 1, v =>
    match fin_all_zero_or_exists_ne (fun j : Fin (n + 2) => v j 0) with
    | Or.inl h0 => by
      obtain ⟨c', ⟨j₀, hj₀⟩, hsum⟩ := exists_linDep n (fun j i => v j.castSucc i.succ)
      refine ⟨fun j => if h : j.val < n + 1 then c' ⟨j.val, h⟩ else 0, ?_, ?_⟩
      · refine ⟨j₀.castSucc, ?_⟩
        simp [j₀.isLt, hj₀]
      · intro i
        refine Fin.cases ?_ ?_ i
        · exact (finSum_congr (fun j => by rw [h0 j, mul_zero])).trans (finSum_zero _)
        · intro i'
          have hsplit : finSum (fun j : Fin ((n + 1) + 1) =>
              (if h : j.val < n + 1 then c' ⟨j.val, h⟩ else 0) * v j i'.succ) =
              finSum (fun j : Fin (n + 1) => c' j * v j.castSucc i'.succ) + 0 := by
            rw [finSum_split (m := n + 1) (n := 1)]
            congr 1
            · exact finSum_congr (fun j => by simp [j.isLt]; rfl)
            · simp [finSum]
          rw [hsplit, add_zero]
          exact hsum i'
    | Or.inr ⟨j₀, hj₀⟩ => by
      let idx : Fin (n + 1) → Fin (n + 2) := fun j =>
        if j.val < j₀.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩
      have hidx_ne : ∀ j : Fin (n + 1), idx j ≠ j₀ := by
        intro j h
        have hv := congrArg Fin.val h
        simp only [idx] at hv
        by_cases hlt : j.val < j₀.val
        · simp only [hlt, ↓reduceIte] at hv; omega
        · simp only [hlt, ↓reduceIte] at hv; omega
      let w : Fin (n + 1) → Vec k n := fun j i =>
        v (idx j) i.succ - (v (idx j) 0 * (v j₀ 0)⁻¹) * v j₀ i.succ
      obtain ⟨d, ⟨jd, hjd⟩, hsum⟩ := exists_linDep n w
      let c₀ : k := -finSum (fun j : Fin (n + 1) => d j * (v (idx j) 0 * (v j₀ 0)⁻¹))
      let c : Fin (n + 2) → k := fun t =>
        if ht : t = j₀ then c₀
        else if hlt : t.val < j₀.val then d ⟨t.val, by omega⟩
        else d ⟨t.val - 1, by omega⟩
      have hc_idx : ∀ j : Fin (n + 1), c (idx j) = d j := by
        intro j
        simp only [c, dif_neg (hidx_ne j)]
        by_cases hlt : j.val < j₀.val
        · simp [idx, hlt]
        · simp only [idx, if_neg hlt]
          have hnot : ¬ (j.val + 1 < j₀.val) := by omega
          simp only [dif_neg hnot, Nat.add_sub_cancel]
      have hsum_split_j0 : ∀ (g : Fin (n + 2) → k),
          finSum g = g j₀ + finSum (fun j : Fin (n + 1) => g (idx j)) := by
        intro g
        have hperm : ∀ (a b : Nat) (f : Fin (a + (b + 1)) → k),
            finSum f = f ⟨a, by omega⟩ +
              finSum (fun t : Fin (a + b) =>
                f (if t.val < a then ⟨t.val, by omega⟩ else ⟨t.val + 1, by omega⟩)) := by
          intro a b f
          rw [finSum_split (m := a) (n := b + 1) f]
          rw [finSum_split (m := a) (n := b)]
          simp only [finSum]
          have h1 : finSum (fun t : Fin a =>
              f (if t.val < a then ⟨t.val, by omega⟩ else ⟨t.val + 1, by omega⟩)) =
              finSum (fun t : Fin a => f ⟨t.val, by omega⟩) :=
            finSum_congr (fun t => by simp [t.isLt])
          have h2 : finSum (fun t : Fin b =>
              f (if a + t.val < a then ⟨a + t.val, by omega⟩ else ⟨a + t.val + 1, by omega⟩)) =
              finSum (fun t : Fin b => f ⟨a + t.succ.val, by omega⟩) :=
            finSum_congr (fun t => by
              have hnot : ¬ (a + t.val < a) := by omega
              simp only [if_neg hnot]
              congr 1)
          rw [h1, h2]
          have h4 : f ⟨a + (0 : Fin (b + 1)).val, by omega⟩ = f ⟨a, by omega⟩ :=
            congrArg f (Fin.ext (by simp))
          rw [h4, add_left_comm_k]
        have hab : n + 2 = j₀.val + ((n + 1 - j₀.val) + 1) := by omega
        have hab' : j₀.val + (n + 1 - j₀.val) = n + 1 := by omega
        rw [finSum_cast hab g, hperm j₀.val (n + 1 - j₀.val)]
        congr 1
        rw [finSum_cast hab']
        exact finSum_congr (fun j => by
          simp only [idx]
          by_cases hlt : j.val < j₀.val
          · simp only [hlt, ↓reduceIte]
          · simp only [hlt, ↓reduceIte])
      refine ⟨c, ⟨idx jd, by rw [hc_idx jd]; exact hjd⟩, fun i => ?_⟩
      rw [hsum_split_j0]
      simp only [c, ↓reduceDIte]
      have hbody : finSum (fun j => c (idx j) * v (idx j) i) = finSum (fun j => d j * v (idx j) i) :=
        finSum_congr (fun j => by rw [hc_idx j])
      rw [hbody]
      refine Fin.cases ?_ ?_ i
      · have hcancel : c₀ * v j₀ 0 = -finSum (fun j => d j * v (idx j) 0) := by
          simp only [c₀, neg_mul]
          congr 1
          calc finSum (fun j => d j * (v (idx j) 0 * (v j₀ 0)⁻¹)) * v j₀ 0
              = finSum (fun j => d j * (v (idx j) 0 * (v j₀ 0)⁻¹) * v j₀ 0) := (finSum_mul_right _ _).symm
            _ = finSum (fun j => d j * v (idx j) 0) :=
                finSum_congr (fun j => by rw [mul_assoc, mul_assoc, inv_mul_cancel_k hj₀, mul_one])
        rw [hcancel, neg_add_cancel]
      · intro i'
        have hwi : finSum (fun j => d j * v (idx j) i'.succ) -
            finSum (fun j => d j * (v (idx j) 0 * (v j₀ 0)⁻¹ * v j₀ i'.succ)) = 0 := by
          calc finSum (fun j => d j * v (idx j) i'.succ) -
                finSum (fun j => d j * (v (idx j) 0 * (v j₀ 0)⁻¹ * v j₀ i'.succ))
              = finSum (fun j => d j * v (idx j) i'.succ - d j * (v (idx j) 0 * (v j₀ 0)⁻¹ * v j₀ i'.succ)) :=
                (finSum_sub _ _).symm
            _ = finSum (fun j => d j * w j i') := finSum_congr (fun j => (mul_sub _ _ _).symm)
            _ = 0 := hsum i'
        have hmove : finSum (fun j => d j * v (idx j) i'.succ) =
            finSum (fun j => d j * (v (idx j) 0 * (v j₀ 0)⁻¹ * v j₀ i'.succ)) := by
          calc finSum (fun j => d j * v (idx j) i'.succ)
              = (finSum (fun j => d j * v (idx j) i'.succ) -
                  finSum (fun j => d j * (v (idx j) 0 * (v j₀ 0)⁻¹ * v j₀ i'.succ))) +
                finSum (fun j => d j * (v (idx j) 0 * (v j₀ 0)⁻¹ * v j₀ i'.succ)) := (sub_add_cancel _ _).symm
            _ = 0 + _ := by rw [hwi]
            _ = _ := zero_add _
        have hcancel : c₀ * v j₀ i'.succ = -finSum (fun j => d j * (v (idx j) 0 * (v j₀ 0)⁻¹ * v j₀ i'.succ)) := by
          simp only [c₀, neg_mul]
          congr 1
          calc finSum (fun j => d j * (v (idx j) 0 * (v j₀ 0)⁻¹)) * v j₀ i'.succ
              = finSum (fun j => d j * (v (idx j) 0 * (v j₀ 0)⁻¹) * v j₀ i'.succ) := (finSum_mul_right _ _).symm
            _ = finSum (fun j => d j * (v (idx j) 0 * (v j₀ 0)⁻¹ * v j₀ i'.succ)) :=
                finSum_congr (fun _ => mul_assoc _ _ _)
        rw [hmove, hcancel, neg_add_cancel]


private lemma sub_zero_k {R : Type} [CommRing R] (a : R) : a - 0 = a := by
  rw [sub_eq_add_neg, neg_zero, add_zero]

private def matZero {k : Type} [Field k] (n : Nat) : Mat k n := fun _ _ => 0
private def matAdd {k : Type} [Field k] {n : Nat} (A B : Mat k n) : Mat k n := fun i j => A i j + B i j
private def matSub {k : Type} [Field k] {n : Nat} (A B : Mat k n) : Mat k n := fun i j => A i j - B i j
private def matSmul {k : Type} [Field k] {n : Nat} (c : k) (A : Mat k n) : Mat k n := fun i j => c * A i j

private lemma matVec_matZero {k : Type} [Field k] {n : Nat} (v : Vec k n) :
    matVec (matZero n) v = fun _ => 0 := by
  funext i; simp only [matVec, matZero]
  exact (finSum_congr (fun _ => zero_mul _)).trans (finSum_zero n)

private lemma matVec_matAdd {k : Type} [Field k] {n : Nat} (A B : Mat k n) (v : Vec k n) :
    matVec (matAdd A B) v = fun i => matVec A v i + matVec B v i := by
  funext i; simp only [matVec, matAdd]
  exact (finSum_congr (fun _ => add_mul _ _ _)).trans (finSum_add _ _)

private lemma matVec_matSub {k : Type} [Field k] {n : Nat} (A B : Mat k n) (v : Vec k n) :
    matVec (matSub A B) v = fun i => matVec A v i - matVec B v i := by
  funext i; simp only [matVec, matSub]
  exact (finSum_congr (fun _ => sub_mul _ _ _)).trans (finSum_sub _ _)

private lemma matVec_matSmul {k : Type} [Field k] {n : Nat} (c : k) (A : Mat k n) (v : Vec k n) :
    matVec (matSmul c A) v = fun i => c * matVec A v i := by
  funext i; simp only [matVec, matSmul]
  calc finSum (fun j => c * A i j * v j)
      = finSum (fun j => c * (A i j * v j)) := finSum_congr (fun _ => mul_assoc _ _ _)
    _ = c * finSum (fun j => A i j * v j) := finSum_mul_left _ _

private lemma matMul_add_right {k : Type} [Field k] {n : Nat} (A B C : Mat k n) :
    matMul A (matAdd B C) = matAdd (matMul A B) (matMul A C) := by
  funext i j; simp only [matMul, matAdd]
  exact (finSum_congr (fun _ => mul_add _ _ _)).trans (finSum_add _ _)

private lemma matMul_sub_left {k : Type} [Field k] {n : Nat} (A B C : Mat k n) :
    matMul (matSub A B) C = matSub (matMul A C) (matMul B C) := by
  funext i j; simp only [matMul, matSub]
  exact (finSum_congr (fun _ => sub_mul _ _ _)).trans (finSum_sub _ _)

private lemma matMul_sub_right {k : Type} [Field k] {n : Nat} (A B C : Mat k n) :
    matMul A (matSub B C) = matSub (matMul A B) (matMul A C) := by
  funext i j; simp only [matMul, matSub]
  exact (finSum_congr (fun _ => mul_sub _ _ _)).trans (finSum_sub _ _)

private lemma matMul_smul_left {k : Type} [Field k] {n : Nat} (c : k) (A B : Mat k n) :
    matMul (matSmul c A) B = matSmul c (matMul A B) := by
  funext i j; simp only [matMul, matSmul]
  calc finSum (fun t => c * A i t * B t j)
      = finSum (fun t => c * (A i t * B t j)) := finSum_congr (fun _ => mul_assoc _ _ _)
    _ = c * finSum (fun t => A i t * B t j) := finSum_mul_left _ _

private lemma matMul_smul_right {k : Type} [Field k] {n : Nat} (A : Mat k n) (c : k) (B : Mat k n) :
    matMul A (matSmul c B) = matSmul c (matMul A B) := by
  funext i j; simp only [matMul, matSmul]
  calc finSum (fun t => A i t * (c * B t j))
      = finSum (fun t => c * (A i t * B t j)) :=
        finSum_congr (fun t => by rw [← mul_assoc, mul_comm (A i t) c, mul_assoc])
    _ = c * finSum (fun t => A i t * B t j) := finSum_mul_left _ _

private def polyEvalMat {k : Type} [Field k] {n : Nat} : Poly k → Mat k n → Mat k n
  | [], _ => matZero n
  | c :: cs, M => matAdd (matSmul c (matOne n)) (matMul M (polyEvalMat cs M))

private def polyQuot {k : Type} [Field k] : Poly k → k → Poly k
  | [], _ => []
  | [_], _ => []
  | _ :: c' :: cs, r => Poly.eval (c' :: cs) r :: polyQuot (c' :: cs) r

private lemma polyQuot_length {k : Type} [Field k] (p : Poly k) (r : k) :
    (polyQuot p r).length = p.length - 1 := by
  match p with
  | [] => rfl
  | [_] => rfl
  | _ :: c' :: cs =>
    have ih := polyQuot_length (c' :: cs) r
    simp only [polyQuot, List.length_cons] at ih ⊢
    omega

private lemma polyEvalMat_sub_eval {k : Type} [Field k] {n : Nat} (p : Poly k) (M : Mat k n) (r : k) :
    matSub (polyEvalMat p M) (matSmul (Poly.eval p r) (matOne n)) =
    matMul (matSub M (matSmul r (matOne n))) (polyEvalMat (polyQuot p r) M) := by
  match p with
  | [] =>
    funext i j
    simp only [polyEvalMat, Poly.eval, polyQuot, matSub, matSmul, matZero, matMul]
    rw [zero_mul, sub_zero_k]
    exact ((finSum_congr (fun _ => mul_zero _)).trans (finSum_zero n)).symm
  | [c] =>
    funext i j
    simp only [polyEvalMat, Poly.eval, polyQuot, matAdd, matSub, matSmul, matZero, matMul]
    have h0 : finSum (fun t => M i t * (0 : k)) = 0 :=
      (finSum_congr (fun _ => mul_zero _)).trans (finSum_zero n)
    have h1 : finSum (fun t => (M i t - r * matOne n i t) * (0 : k)) = 0 :=
      (finSum_congr (fun _ => mul_zero _)).trans (finSum_zero n)
    rw [h0, h1, mul_zero, add_zero, add_zero, sub_self]
  | c :: c' :: cs =>
    have ih := polyEvalMat_sub_eval (c' :: cs) M r
    change matSub (matAdd (matSmul c (matOne n)) (matMul M (polyEvalMat (c' :: cs) M)))
        (matSmul (c + r * Poly.eval (c' :: cs) r) (matOne n)) =
      matMul (matSub M (matSmul r (matOne n)))
        (matAdd (matSmul (Poly.eval (c' :: cs) r) (matOne n)) (matMul M (polyEvalMat (polyQuot (c' :: cs) r) M)))
    rw [matMul_add_right, matMul_smul_right, matMul_one_right]
    have hM : matMul M (matSub (polyEvalMat (c' :: cs) M) (matSmul (Poly.eval (c' :: cs) r) (matOne n))) =
        matMul M (matMul (matSub M (matSmul r (matOne n))) (polyEvalMat (polyQuot (c' :: cs) r) M)) := by
      rw [ih]
    have hcomm : matMul M (matSub M (matSmul r (matOne n))) =
        matMul (matSub M (matSmul r (matOne n))) M := by
      rw [matMul_sub_right, matMul_sub_left, matMul_smul_right, matMul_smul_left,
          matMul_one_right, matMul_one_left]
    rw [← matMul_assoc, hcomm, matMul_assoc] at hM
    rw [matMul_sub_right, matMul_smul_right, matMul_one_right] at hM
    funext i j
    have hMij := congrFun (congrFun hM i) j
    simp only [matAdd, matSub, matSmul] at hMij ⊢
    rw [add_mul]
    calc c * matOne n i j + matMul M (polyEvalMat (c' :: cs) M) i j -
          (c * matOne n i j + r * Poly.eval (c' :: cs) r * matOne n i j)
        = matMul M (polyEvalMat (c' :: cs) M) i j - r * Poly.eval (c' :: cs) r * matOne n i j := by
          rw [sub_eq_add_neg, neg_add_eq, ← add_assoc, add_assoc (c * matOne n i j),
              add_comm (matMul M (polyEvalMat (c' :: cs) M) i j) (-(c * matOne n i j)),
              ← add_assoc (c * matOne n i j), add_neg_cancel, zero_add, ← sub_eq_add_neg]
      _ = (matMul M (polyEvalMat (c' :: cs) M) i j - Poly.eval (c' :: cs) r * M i j) +
          (Poly.eval (c' :: cs) r * M i j - r * Poly.eval (c' :: cs) r * matOne n i j) := by
          rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_assoc,
              ← add_assoc (- (Poly.eval (c' :: cs) r * M i j)), neg_add_cancel, zero_add]
      _ = matMul (matSub M (matSmul r (matOne n))) (matMul M (polyEvalMat (polyQuot (c' :: cs) r) M)) i j +
          (Poly.eval (c' :: cs) r * (M i j - r * matOne n i j)) := by
          rw [hMij, mul_sub, ← mul_assoc, mul_comm (Poly.eval (c' :: cs) r) r]
      _ = Poly.eval (c' :: cs) r * (M i j - r * matOne n i j) +
          matMul (matSub M (matSmul r (matOne n))) (matMul M (polyEvalMat (polyQuot (c' :: cs) r) M)) i j :=
          add_comm _ _

private lemma poly_exists_nonZero_or_zero {k : Type} [Field k] [DecidableEq k] (p : Poly k) :
    (∀ i, p.getD i 0 = 0) ∨ ∃ i, p.getD i 0 ≠ 0 := by
  induction p with
  | nil => exact Or.inl (fun _ => rfl)
  | cons c cs ih =>
    by_cases hc : c = 0
    · rcases ih with hall | ⟨i, hi⟩
      · exact Or.inl (fun i => by cases i with | zero => exact hc | succ i' => exact hall i')
      · exact Or.inr ⟨i + 1, hi⟩
    · exact Or.inr ⟨0, hc⟩

private lemma poly_isNonConst_or_const {k : Type} [Field k] [DecidableEq k] (p : Poly k) :
    Poly.IsNonConst p ∨ ∀ i, 1 ≤ i → p.getD i 0 = 0 := by
  cases p with
  | nil => exact Or.inr (fun _ _ => rfl)
  | cons _ cs =>
    rcases poly_exists_nonZero_or_zero cs with hall | ⟨i, hi⟩
    · refine Or.inr (fun i hi => ?_)
      cases i with
      | zero => omega
      | succ i' => exact hall i'
    · exact Or.inl ⟨i + 1, by omega, hi⟩

private lemma polyEvalMat_const {k : Type} [Field k] {n : Nat} (p : Poly k) (M : Mat k n)
    (hconst : ∀ i, 1 ≤ i → p.getD i 0 = 0) :
    polyEvalMat p M = matSmul (p.getD 0 0) (matOne n) := by
  cases p with
  | nil =>
    funext i j; simp [polyEvalMat, matZero, matSmul]
  | cons c cs =>
    have hcs : polyEvalMat cs M = matZero n := by
      have hzero : ∀ (q : Poly k), (∀ i, q.getD i 0 = 0) → polyEvalMat q M = matZero n := by
        intro q
        induction q with
        | nil => intro _; rfl
        | cons a as iha =>
          intro hq
          have ha : a = 0 := hq 0
          have has : polyEvalMat as M = matZero n := iha (fun i => hq (i + 1))
          funext i j
          simp only [polyEvalMat, ha, has, matAdd, matSmul, matZero, zero_mul, zero_add, matMul]
          exact (finSum_congr (fun _ => mul_zero _)).trans (finSum_zero n)
      exact hzero cs (fun i => hconst (i + 1) (by omega))
    funext i j
    simp only [polyEvalMat, hcs, matAdd, matSmul, matZero, matMul]
    have h0 : finSum (fun t => M i t * (0 : k)) = 0 :=
      (finSum_congr (fun _ => mul_zero _)).trans (finSum_zero n)
    rw [h0, add_zero]
    rfl

private lemma polyQuot_nonzero {k : Type} [Field k] [DecidableEq k] (p : Poly k) (r : k)
    (hnc : Poly.IsNonConst p) : ∃ i, (polyQuot p r).getD i 0 ≠ 0 := by
  have hlead : ∀ (q : Poly k) (j : Nat), q.getD j 0 ≠ 0 → (∀ t, j < t → q.getD t 0 = 0) →
      Poly.eval (q.drop j) r = q.getD j 0 := by
    intro q
    induction q with
    | nil => intro j hj; simp at hj
    | cons a as iha =>
      intro j hj htop
      cases j with
      | zero =>
        simp only [List.drop_zero, Poly.eval, List.getD_cons_zero]
        have hzero : ∀ (s : Poly k), (∀ t, s.getD t 0 = 0) → Poly.eval s r = 0 := by
          intro s
          induction s with
          | nil => intro _; rfl
          | cons b bs ihb =>
            intro hs
            have hb : b = 0 := hs 0
            simp only [Poly.eval, hb, ihb (fun t => hs (t + 1)), mul_zero, add_zero]
        rw [hzero as (fun t => htop (t + 1) (by omega)), mul_zero, add_zero]
      | succ j' =>
        exact iha j' hj (fun t ht => htop (t + 1) (by omega))
  have hgetD_quot : ∀ (q : Poly k) (j : Nat), j + 1 < q.length →
      (polyQuot q r).getD j 0 = Poly.eval (q.drop (j + 1)) r := by
    intro q
    induction q with
    | nil => intro j hj; simp at hj
    | cons a as iha =>
      cases as with
      | nil => intro j hj; simp at hj
      | cons c' cs =>
        intro j hj
        cases j with
        | zero => rfl
        | succ j' =>
          simp only [polyQuot, List.getD_cons_succ]
          exact iha j' (by simp only [List.length_cons] at hj ⊢; omega)
  have hex_max : ∀ (q : Poly k), (∃ i, 1 ≤ i ∧ q.getD i 0 ≠ 0) →
      ∃ j, 1 ≤ j ∧ j < q.length ∧ q.getD j 0 ≠ 0 ∧ ∀ t, j < t → q.getD t 0 = 0 := by
    intro q
    have haux : ∀ (m : Nat), (∃ i, 1 ≤ i ∧ i < m ∧ q.getD i 0 ≠ 0) →
        ∃ j, 1 ≤ j ∧ j < m ∧ q.getD j 0 ≠ 0 ∧ ∀ t, j < t → t < m → q.getD t 0 = 0 := by
      intro m
      induction m with
      | zero => intro ⟨i, _, hi, _⟩; omega
      | succ m' ih =>
        intro ⟨i, hi1, him, hne⟩
        by_cases hm : 1 ≤ m' ∧ q.getD m' 0 ≠ 0
        · exact ⟨m', hm.1, by omega, hm.2, fun t ht1 ht2 => by omega⟩
        · have him' : i < m' := by
            by_cases hEq : i = m'
            · subst hEq; exfalso; exact hm ⟨hi1, hne⟩
            · omega
          obtain ⟨j, hj1, hjm, hjne, hjtop⟩ := ih ⟨i, hi1, him', hne⟩
          refine ⟨j, hj1, by omega, hjne, fun t ht1 ht2 => ?_⟩
          by_cases htm : t = m'
          · subst htm
            by_cases hq : q.getD t 0 = 0
            · exact hq
            · exfalso; exact hm ⟨by omega, hq⟩
          · exact hjtop t ht1 (by omega)
    intro ⟨i, hi1, hne⟩
    have hil : i < q.length := by
      by_cases h : i < q.length
      · exact h
      · exfalso; apply hne
        simp only [List.getD, List.getElem?_eq_none (Nat.le_of_not_lt h), Option.getD_none]
    obtain ⟨j, hj1, hjl, hjne, hjtop⟩ := haux q.length ⟨i, hi1, hil, hne⟩
    refine ⟨j, hj1, hjl, hjne, fun t hjt => ?_⟩
    by_cases htl : t < q.length
    · exact hjtop t hjt htl
    · simp only [List.getD, List.getElem?_eq_none (Nat.le_of_not_lt htl), Option.getD_none]
  obtain ⟨j, hj1, hjl, hjne, hjtop⟩ := hex_max p hnc
  refine ⟨j - 1, ?_⟩
  rw [hgetD_quot p (j - 1) (by omega)]
  have hsub : j - 1 + 1 = j := by omega
  rw [hsub, hlead p j hjne hjtop]
  exact hjne

private lemma exists_eigenvector_of_annihilator {k : Type} [Field k] [DecidableEq k]
    (hk : IsAlgClosedField k) {n : Nat} (M : Mat k n) :
    ∀ (m : Nat) (p : Poly k) (w : Vec k n),
      p.length ≤ m → (∃ i, p.getD i 0 ≠ 0) →
      (∃ t, w t ≠ 0) → matVec (polyEvalMat p M) w = (fun _ => 0) →
      ∃ (lam : k) (v : Vec k n), (∃ t, v t ≠ 0) ∧ matVec M v = (fun i => lam * v i) := by
  intro m
  induction m with
  | zero =>
    intro p _ hlen ⟨i, hi⟩
    cases p with
    | nil => simp at hi
    | cons _ _ => simp at hlen
  | succ m ih =>
    intro p w hlen hpne ⟨tw, htw⟩ hann
    rcases poly_isNonConst_or_const p with hnc | hconst
    · obtain ⟨r, hr⟩ := hk p hnc
      have hfac := polyEvalMat_sub_eval p M r
      rw [hr] at hfac
      have hzero_s : matSmul (0 : k) (matOne n) = matZero n := by
        funext i j; simp [matSmul, matZero]
      rw [hzero_s] at hfac
      have hsub0 : matSub (polyEvalMat p M) (matZero n) = polyEvalMat p M := by
        funext i j; exact sub_zero_k _
      rw [hsub0] at hfac
      let u : Vec k n := matVec (polyEvalMat (polyQuot p r) M) w
      rcases fin_all_zero_or_exists_ne u with hu0 | ⟨tu, htu⟩
      · have hqlen : (polyQuot p r).length ≤ m := by
          rw [polyQuot_length]; omega
        exact ih (polyQuot p r) w hqlen (polyQuot_nonzero p r hnc) ⟨tw, htw⟩ (funext hu0)
      · refine ⟨r, u, ⟨tu, htu⟩, ?_⟩
        have hmu : matVec (matSub M (matSmul r (matOne n))) u = fun _ => 0 := by
          calc matVec (matSub M (matSmul r (matOne n))) u
              = matVec (matMul (matSub M (matSmul r (matOne n))) (polyEvalMat (polyQuot p r) M)) w :=
                (matVec_mul _ _ _).symm
            _ = matVec (polyEvalMat p M) w := by rw [← hfac]
            _ = fun _ => 0 := hann
        rw [matVec_matSub, matVec_matSmul, matVec_one] at hmu
        funext i
        have hi := congrFun hmu i
        calc matVec M u i
            = (matVec M u i - r * u i) + r * u i := (sub_add_cancel _ _).symm
          _ = 0 + r * u i := by rw [hi]
          _ = r * u i := zero_add _
    · have hp0 : p.getD 0 0 ≠ 0 := by
        obtain ⟨i, hi⟩ := hpne
        cases i with
        | zero => exact hi
        | succ i' => exfalso; exact hi (hconst (i' + 1) (by omega))
      rw [polyEvalMat_const p M hconst, matVec_matSmul, matVec_one] at hann
      have h0 : p.getD 0 0 * w tw = 0 := congrFun hann tw
      exfalso
      have hw0 : w tw = 0 := by
        calc w tw = 1 * w tw := (one_mul _).symm
          _ = ((p.getD 0 0)⁻¹ * p.getD 0 0) * w tw := by rw [inv_mul_cancel_k hp0]
          _ = (p.getD 0 0)⁻¹ * (p.getD 0 0 * w tw) := mul_assoc _ _ _
          _ = (p.getD 0 0)⁻¹ * 0 := by rw [h0]
          _ = 0 := mul_zero _
      exact htw hw0

private lemma polyEvalMat_of_list {k : Type} [Field k] {n : Nat}
    (M : Mat k n) (w : Vec k n) :
    ∀ (d : Nat) (c : Fin d → k),
      matVec (polyEvalMat (List.ofFn c) M) w =
      fun i => finSum (fun j : Fin d => c j * matVec (matPow M j.val) w i) := by
  intro d
  induction d with
  | zero =>
    intro c
    simp only [List.ofFn_zero, polyEvalMat, matVec_matZero, finSum]
  | succ d ih =>
    intro c
    rw [List.ofFn_succ, polyEvalMat, matVec_matAdd, matVec_matSmul, matVec_one, matVec_mul]
    rw [ih (fun j => c j.succ)]
    funext i
    simp only [finSum]
    congr 1
    · rw [show matPow M (0 : Fin (d + 1)).val = matOne n from rfl, matVec_one]
    · simp only [matVec]
      calc finSum (fun t => M i t * finSum (fun j : Fin d => c j.succ * matVec (matPow M j.val) w t))
          = finSum (fun t => finSum (fun j : Fin d => M i t * (c j.succ * matVec (matPow M j.val) w t))) :=
            finSum_congr (fun _ => (finSum_mul_left _ _).symm)
        _ = finSum (fun j : Fin d => finSum (fun t => M i t * (c j.succ * matVec (matPow M j.val) w t))) :=
            finSum_comm _
        _ = finSum (fun j : Fin d => c j.succ * finSum (fun t => M i t * matVec (matPow M j.val) w t)) :=
            finSum_congr (fun j => by
              calc finSum (fun t => M i t * (c j.succ * matVec (matPow M j.val) w t))
                  = finSum (fun t => c j.succ * (M i t * matVec (matPow M j.val) w t)) :=
                    finSum_congr (fun t => by rw [← mul_assoc, mul_comm (M i t) (c j.succ), mul_assoc])
                _ = c j.succ * finSum (fun t => M i t * matVec (matPow M j.val) w t) :=
                    finSum_mul_left _ _)
        _ = finSum (fun j : Fin d => c j.succ * matVec (matPow M j.succ.val) w i) :=
            finSum_congr (fun j => by rw [show matPow M j.succ.val = matMul M (matPow M j.val) from rfl, matVec_mul]; rfl)

private lemma exists_eigenvector {k : Type} [Field k] [DecidableEq k]
    (hk : IsAlgClosedField k) {n : Nat} (M : Mat k (n + 1)) :
    ∃ (lam : k) (v : Vec k (n + 1)), (∃ t, v t ≠ 0) ∧ matVec M v = (fun i => lam * v i) := by
  let w : Vec k (n + 1) := fun i => if i = 0 then 1 else 0
  have hw0 : w 0 ≠ 0 := by simp [w, one_ne_zero_k]
  obtain ⟨c, ⟨j₀, hj₀⟩, hsum⟩ := exists_linDep (n + 1) (fun j => matVec (matPow M j.val) w)
  let p : Poly k := List.ofFn c
  have hpne : ∃ i, p.getD i 0 ≠ 0 := by
    refine ⟨j₀.val, ?_⟩
    simp only [p, List.getD, List.getElem?_ofFn, j₀.isLt, ↓reduceDIte, Option.getD_some]
    exact hj₀
  have hann : matVec (polyEvalMat p M) w = fun _ => 0 := by
    rw [polyEvalMat_of_list M w (n + 2) c]
    funext i
    exact hsum i
  exact exists_eigenvector_of_annihilator hk M p.length p w (Nat.le_refl _) hpne ⟨0, hw0⟩ hann

private def extendToGL {k : Type} [Field k] {n : Nat}
    (v : Vec k (n + 1)) (i₀ : Fin (n + 1)) (hi₀ : v i₀ ≠ 0) : GLMat k (n + 1) :=
  let idx : Fin n → Fin (n + 1) := fun j =>
    if j.val < i₀.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩
  let P : Mat k (n + 1) := fun r c =>
    if hc : c.val = 0 then v r
    else if r = idx ⟨c.val - 1, by omega⟩ then 1 else 0
  let Pinv : Mat k (n + 1) := fun r c =>
    if hr : r.val = 0 then
      if c = i₀ then (v i₀)⁻¹ else 0
    else
      if c = idx ⟨r.val - 1, by omega⟩ then 1
      else if c = i₀ then -(v (idx ⟨r.val - 1, by omega⟩) * (v i₀)⁻¹) else 0
  have hidx_ne : ∀ j : Fin n, idx j ≠ i₀ := by
    intro j h
    have hv := congrArg Fin.val h
    simp only [idx] at hv
    by_cases hlt : j.val < i₀.val
    · simp only [hlt, ↓reduceIte] at hv; omega
    · simp only [hlt, ↓reduceIte] at hv; omega
  have hidx_inj : ∀ j₁ j₂ : Fin n, idx j₁ = idx j₂ → j₁ = j₂ := by
    intro j₁ j₂ h
    have hv := congrArg Fin.val h
    simp only [idx] at hv
    by_cases h1 : j₁.val < i₀.val <;> by_cases h2 : j₂.val < i₀.val
    · simp only [h1, h2, ↓reduceIte] at hv; exact Fin.ext hv
    · simp only [h1, h2, ↓reduceIte] at hv; omega
    · simp only [h1, h2, ↓reduceIte] at hv; omega
    · simp only [h1, h2, ↓reduceIte] at hv; exact Fin.ext (by omega)
  have hidx_surj : ∀ c : Fin (n + 1), c ≠ i₀ → ∃ j : Fin n, idx j = c := by
    intro c hc
    by_cases hlt : c.val < i₀.val
    · exact ⟨⟨c.val, by omega⟩, Fin.ext (by simp [idx, hlt])⟩
    · have hgt : i₀.val < c.val := by
        have hne : c.val ≠ i₀.val := fun h => hc (Fin.ext h)
        omega
      refine ⟨⟨c.val - 1, by omega⟩, Fin.ext ?_⟩
      simp only [idx]
      have hnot : ¬ (c.val - 1 < i₀.val) := by omega
      simp only [if_neg hnot]; omega
  { val := P
    inv := Pinv
    mul_inv := by
      funext r c
      simp only [matMul, finSum]
      have h0 : P r 0 * Pinv 0 c = if c = i₀ then v r * (v i₀)⁻¹ else 0 := by
        simp only [P, Pinv, Fin.val_zero, ↓reduceDIte]
        by_cases hci : c = i₀ <;> simp [hci]
      rw [h0]
      by_cases hri : r = i₀
      · subst hri
        have htail : finSum (fun t : Fin n => P r t.succ * Pinv t.succ c) = 0 := by
          calc finSum (fun t : Fin n => P r t.succ * Pinv t.succ c)
              = finSum (fun _ : Fin n => (0 : k)) :=
                finSum_congr (fun t => by
                  simp only [P, Fin.val_succ, dif_neg (Nat.succ_ne_zero t.val), Nat.add_sub_cancel]
                  rw [if_neg (Ne.symm (hidx_ne t)), zero_mul])
            _ = 0 := finSum_zero n
        rw [htail, add_zero]
        simp only [matOne]
        by_cases hci : c = r
        · subst hci; simp [mul_inv_cancel₀ hi₀]
        · rw [if_neg hci, if_neg (Ne.symm hci)]
      · obtain ⟨jr, hjr⟩ := hidx_surj r hri
        have htail : finSum (fun t : Fin n => P r t.succ * Pinv t.succ c) =
            if c = r then 1 else if c = i₀ then -(v r * (v i₀)⁻¹) else 0 := by
          calc finSum (fun t : Fin n => P r t.succ * Pinv t.succ c)
              = finSum (fun t : Fin n => if t = jr then Pinv t.succ c else 0) :=
                finSum_congr (fun t => by
                  simp only [P, Fin.val_succ, dif_neg (Nat.succ_ne_zero t.val), Nat.add_sub_cancel]
                  by_cases ht : t = jr
                  · subst ht; simp [hjr]
                  · have hne : r ≠ idx t := fun h => ht (hidx_inj t jr (h.symm.trans hjr.symm))
                    rw [if_neg hne, if_neg ht, zero_mul])
            _ = Pinv jr.succ c := finSum_ite_eq jr _
            _ = if c = r then 1 else if c = i₀ then -(v r * (v i₀)⁻¹) else 0 := by
                simp only [Pinv, Fin.val_succ, dif_neg (Nat.succ_ne_zero jr.val), Nat.add_sub_cancel, hjr]
        rw [htail]
        simp only [matOne]
        by_cases hci : c = i₀
        · subst hci
          rw [if_pos rfl, if_neg (Ne.symm hri), if_pos rfl, add_neg_cancel, if_neg hri]
        · rw [if_neg hci, zero_add, if_neg hci]
          by_cases hcr : c = r
          · subst hcr; simp
          · rw [if_neg hcr, if_neg (Ne.symm hcr)]
    inv_mul := by
      funext r c
      simp only [matMul]
      by_cases hr0 : r.val = 0
      · have hr : r = 0 := Fin.ext hr0
        subst hr
        calc finSum (fun t => Pinv 0 t * P t c)
            = finSum (fun t => if t = i₀ then (v i₀)⁻¹ * P t c else 0) :=
              finSum_congr (fun t => by
                simp only [Pinv, Fin.val_zero, ↓reduceDIte]
                by_cases hti : t = i₀ <;> simp [hti])
          _ = (v i₀)⁻¹ * P i₀ c := finSum_ite_eq i₀ _
          _ = matOne (n + 1) 0 c := by
              simp only [P, matOne]
              by_cases hc0 : c.val = 0
              · have hc : c = 0 := Fin.ext hc0
                subst hc; simp [inv_mul_cancel_k hi₀]
              · have hcne : (0 : Fin (n + 1)) ≠ c := fun h => hc0 (by rw [← h]; rfl)
                rw [dif_neg hc0, if_neg (Ne.symm (hidx_ne ⟨c.val - 1, by omega⟩)), mul_zero, if_neg hcne]
      · let jr : Fin n := ⟨r.val - 1, by omega⟩
        have hPinv : ∀ t : Fin (n + 1), Pinv r t * P t c =
            (if t = idx jr then P t c else 0) +
            (if t = i₀ then -(v (idx jr) * (v i₀)⁻¹) * P t c else 0) := by
          intro t
          simp only [Pinv, dif_neg hr0]
          by_cases ht1 : t = idx jr
          · subst ht1
            rw [if_pos rfl, one_mul, if_pos rfl, if_neg (hidx_ne jr), add_zero]
          · rw [if_neg ht1, if_neg ht1, zero_add]
            by_cases ht2 : t = i₀
            · subst ht2
              rw [if_pos rfl, if_pos rfl]
            · rw [if_neg ht2, if_neg ht2, zero_mul]
        calc finSum (fun t => Pinv r t * P t c)
            = finSum (fun t => if t = idx jr then P t c else 0) +
              finSum (fun t => if t = i₀ then -(v (idx jr) * (v i₀)⁻¹) * P t c else 0) := by
                rw [finSum_congr hPinv, finSum_add]
          _ = P (idx jr) c + (-(v (idx jr) * (v i₀)⁻¹) * P i₀ c) := by
                rw [finSum_ite_eq (idx jr), finSum_ite_eq i₀]
          _ = matOne (n + 1) r c := by
                simp only [P, matOne]
                by_cases hc0 : c.val = 0
                · have hc : c = 0 := Fin.ext hc0
                  subst hc
                  have hrne : r ≠ 0 := fun h => hr0 (by rw [h]; rfl)
                  simp only [Fin.val_zero, ↓reduceDIte, if_neg hrne]
                  rw [neg_mul, mul_assoc, inv_mul_cancel_k hi₀, mul_one, add_neg_cancel]
                · rw [dif_neg hc0, dif_neg hc0]
                  rw [if_neg (Ne.symm (hidx_ne ⟨c.val - 1, by omega⟩)), mul_zero, add_zero]
                  by_cases hrc : r = c
                  · subst hrc
                    have heq : (⟨r.val - 1, by omega⟩ : Fin n) = jr := rfl
                    rw [heq, if_pos rfl, if_pos rfl]
                  · have hne : idx jr ≠ idx ⟨c.val - 1, by omega⟩ := fun h =>
                      hrc (Fin.ext (by
                        have h1 := congrArg Fin.val (hidx_inj jr ⟨c.val - 1, by omega⟩ h)
                        simp only [jr] at h1
                        omega))
                    rw [if_neg hne, if_neg hrc] }

private def matConsUpper {k : Type} [Field k] {n : Nat}
    (d : k) (row : Fin n → k) (B : Mat k n) : Mat k (n + 1) :=
  Fin.cases (Fin.cases d row) (fun i => Fin.cases 0 (fun j => B i j))

private lemma matMul_consUpper {k : Type} [Field k] {n : Nat}
    (d₁ d₂ : k) (r₁ r₂ : Fin n → k) (B₁ B₂ : Mat k n) :
    matMul (matConsUpper d₁ r₁ B₁) (matConsUpper d₂ r₂ B₂) =
    matConsUpper (d₁ * d₂) (fun j => d₁ * r₂ j + finSum (fun t => r₁ t * B₂ t j)) (matMul B₁ B₂) := by
  funext i j
  refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
  · simp only [matMul, finSum, matConsUpper, Fin.cases_zero, Fin.cases_succ]
    have h0 : finSum (fun t : Fin n => r₁ t * (0 : k)) = 0 :=
      (finSum_congr (fun _ => mul_zero _)).trans (finSum_zero n)
    rw [h0, add_zero]
  · intro j'
    simp only [matMul, finSum, matConsUpper, Fin.cases_zero, Fin.cases_succ]
  · intro i'
    simp only [matMul, finSum, matConsUpper, Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add]
    exact (finSum_congr (fun _ => mul_zero _)).trans (finSum_zero n)
  · intro i' j'
    simp only [matMul, finSum, matConsUpper, Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add]

private lemma matConsUpper_one {k : Type} [Field k] (n : Nat) :
    matConsUpper (1 : k) (fun _ : Fin n => (0 : k)) (matOne n) = matOne (n + 1) := by
  funext i j
  refine Fin.cases ?_ ?_ i
  · refine Fin.cases ?_ ?_ j
    · simp [matConsUpper, matOne]
    · intro j'; simp [matConsUpper, matOne, Ne.symm (Fin.succ_ne_zero j')]
  · intro i'
    refine Fin.cases ?_ ?_ j
    · simp [matConsUpper, matOne, Fin.succ_ne_zero i']
    · intro j'
      simp only [matConsUpper, Fin.cases_succ, matOne]
      by_cases h : i' = j'
      · subst h; simp
      · rw [if_neg h, if_neg (fun h' => h (Fin.ext (Nat.succ.inj (congrArg Fin.val h'))))]

private lemma matConsUpper_upperTri {k : Type} [Field k] {n : Nat}
    (d : k) (row : Fin n → k) {B : Mat k n} (hB : IsUpperTri B) :
    IsUpperTri (matConsUpper d row B) := by
  intro i j
  refine Fin.cases ?_ ?_ i
  · intro hij; exfalso; exact Nat.not_lt_zero j.val hij
  · intro i'
    refine Fin.cases ?_ ?_ j
    · intro _; simp [matConsUpper]
    · intro j' hij
      simp only [matConsUpper, Fin.cases_succ]
      exact hB i' j' (by simp only [Fin.val_succ] at hij; omega)

private def glConsDiag {k : Type} [Field k] {n : Nat} (B : GLMat k n) : GLMat k (n + 1) where
  val := matConsUpper 1 (fun _ => 0) B.val
  inv := matConsUpper 1 (fun _ => 0) B.inv
  mul_inv := by
    rw [matMul_consUpper, one_mul, B.mul_inv]
    have hr : (fun j : Fin n => (1 : k) * 0 + finSum (fun t => (0 : k) * B.inv t j)) = fun _ => 0 := by
      funext j
      rw [mul_zero, zero_add]
      exact (finSum_congr (fun _ => zero_mul _)).trans (finSum_zero n)
    rw [hr, matConsUpper_one]
  inv_mul := by
    rw [matMul_consUpper, one_mul, B.inv_mul]
    have hr : (fun j : Fin n => (1 : k) * 0 + finSum (fun t => (0 : k) * B.val t j)) = fun _ => 0 := by
      funext j
      rw [mul_zero, zero_add]
      exact (finSum_congr (fun _ => zero_mul _)).trans (finSum_zero n)
    rw [hr, matConsUpper_one]

private lemma upperTri_block_split {k : Type} [Field k] {n : Nat}
    (M : GLMat k (n + 1)) (hcol0 : ∀ i : Fin (n + 1), 0 < i.val → M.val i 0 = 0) :
    M.val 0 0 ≠ 0 ∧
    ∃ (B : GLMat k n),
      M.val = matConsUpper (M.val 0 0) (fun j => M.val 0 j.succ) B.val := by
  have hd : M.val 0 0 ≠ 0 := by
    intro h0
    have h1 := congrFun (congrFun M.inv_mul 0) 0
    simp only [matMul, matOne, ↓reduceIte] at h1
    have hsum0 : finSum (fun t : Fin (n + 1) => M.inv 0 t * M.val t 0) = 0 := by
      calc finSum (fun t : Fin (n + 1) => M.inv 0 t * M.val t 0)
          = finSum (fun _ : Fin (n + 1) => (0 : k)) :=
            finSum_congr (fun t => by
              by_cases ht0 : t.val = 0
              · have ht : t = 0 := Fin.ext ht0
                subst ht; rw [h0, mul_zero]
              · rw [hcol0 t (by omega), mul_zero])
        _ = 0 := finSum_zero (n + 1)
    rw [hsum0] at h1
    exact one_ne_zero_k h1.symm
  have hinv_col0 : ∀ i : Fin (n + 1), 0 < i.val → M.inv i 0 = 0 := by
    intro i hi
    have h1 := congrFun (congrFun M.inv_mul i) 0
    simp only [matMul, matOne] at h1
    have hne : i ≠ 0 := fun h => by rw [h] at hi; exact Nat.lt_irrefl 0 hi
    rw [if_neg hne] at h1
    have hsum : finSum (fun t : Fin (n + 1) => M.inv i t * M.val t 0) = M.inv i 0 * M.val 0 0 := by
      calc finSum (fun t : Fin (n + 1) => M.inv i t * M.val t 0)
          = finSum (fun t : Fin (n + 1) => if t = 0 then M.inv i t * M.val t 0 else 0) :=
            finSum_congr (fun t => by
              by_cases ht0 : t = 0
              · subst ht0; simp
              · rw [if_neg ht0, hcol0 t (by have htne : t.val ≠ 0 := fun hv => ht0 (Fin.ext hv); omega), mul_zero])
        _ = M.inv i 0 * M.val 0 0 := finSum_ite_eq 0 _
    rw [hsum] at h1
    calc M.inv i 0 = M.inv i 0 * 1 := (mul_one _).symm
      _ = M.inv i 0 * (M.val 0 0 * (M.val 0 0)⁻¹) := by rw [mul_inv_cancel₀ hd]
      _ = (M.inv i 0 * M.val 0 0) * (M.val 0 0)⁻¹ := (mul_assoc _ _ _).symm
      _ = 0 * (M.val 0 0)⁻¹ := by rw [h1]
      _ = 0 := zero_mul _
  let B : GLMat k n :=
    { val := fun i j => M.val i.succ j.succ
      inv := fun i j => M.inv i.succ j.succ
      mul_inv := by
        funext i j
        have h1 := congrFun (congrFun M.mul_inv i.succ) j.succ
        simp only [matMul, finSum, matOne] at h1 ⊢
        rw [hcol0 i.succ (Nat.succ_pos _), zero_mul, zero_add] at h1
        rw [h1]
        by_cases hij : i = j
        · subst hij; simp
        · rw [if_neg hij, if_neg (fun h => hij (Fin.ext (Nat.succ.inj (congrArg Fin.val h))))]
      inv_mul := by
        funext i j
        have h1 := congrFun (congrFun M.inv_mul i.succ) j.succ
        simp only [matMul, finSum, matOne] at h1 ⊢
        rw [hinv_col0 i.succ (Nat.succ_pos _), zero_mul, zero_add] at h1
        rw [h1]
        by_cases hij : i = j
        · subst hij; simp
        · rw [if_neg hij, if_neg (fun h => hij (Fin.ext (Nat.succ.inj (congrArg Fin.val h))))] }
  refine ⟨hd, B, ?_⟩
  funext i j
  refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
  · rfl
  · intro j'; rfl
  · intro i'; exact hcol0 i'.succ (Nat.succ_pos _)
  · intro i' j'; rfl

private lemma exists_upperTri_conj {k : Type} [Field k] [DecidableEq k]
    (hk : IsAlgClosedField k) :
    ∀ {n : Nat} (M : GLMat k n),
      ∃ (T P : GLMat k n), IsUpperTri T.val ∧ matMul P.val T.val = matMul M.val P.val
  | 0, M => ⟨M, glOne 0, fun i => i.elim0, by
      change matMul (matOne 0) M.val = matMul M.val (matOne 0)
      rw [matMul_one_left, matMul_one_right]⟩
  | n + 1, M => by
    obtain ⟨lam, v, ⟨i₀, hi₀⟩, heig⟩ := exists_eigenvector hk M.val
    let P₁ : GLMat k (n + 1) := extendToGL v i₀ hi₀
    let M₁ : GLMat k (n + 1) := glMul (glInv P₁) (glMul M P₁)
    have hP1_col0 : matVec P₁.val (fun i => if i = 0 then 1 else 0) = v := by
      funext r
      simp only [matVec, finSum]
      have htail : finSum (fun j : Fin n => P₁.val r j.succ * (if j.succ = (0 : Fin (n + 1)) then (1 : k) else 0)) = 0 := by
        calc finSum (fun j : Fin n => _)
            = finSum (fun _ : Fin n => (0 : k)) :=
              finSum_congr (fun j => by rw [if_neg (Fin.succ_ne_zero j), mul_zero])
          _ = 0 := finSum_zero n
      rw [htail, add_zero]
      simp only [↓reduceIte, mul_one]
      simp [P₁, extendToGL]
    have hcol0 : ∀ i : Fin (n + 1), 0 < i.val → M₁.val i 0 = 0 := by
      have hM1_e0 : matVec M₁.val (fun i => if i = 0 then 1 else 0) =
          fun i => lam * (if i = 0 then 1 else 0) := by
        calc matVec M₁.val (fun i => if i = 0 then 1 else 0)
            = matVec P₁.inv (matVec M.val (matVec P₁.val (fun i => if i = 0 then 1 else 0))) := by
              simp only [M₁, glMul, glInv, matVec_mul]
          _ = matVec P₁.inv (matVec M.val v) := by rw [hP1_col0]
          _ = matVec P₁.inv (fun i => lam * v i) := by rw [heig]
          _ = fun i => lam * matVec P₁.inv v i := matVec_smul _ _ _
          _ = fun i => lam * matVec P₁.inv (matVec P₁.val (fun j => if j = 0 then 1 else 0)) i := by
              rw [hP1_col0]
          _ = fun i => lam * (if i = 0 then 1 else 0) := by
              rw [← matVec_mul, P₁.inv_mul, matVec_one]
      intro i hi
      have hi_eq := congrFun hM1_e0 i
      have hne : i ≠ 0 := fun h => by rw [h] at hi; exact Nat.lt_irrefl 0 hi
      rw [if_neg hne, mul_zero] at hi_eq
      have hcol : matVec M₁.val (fun j => if j = 0 then 1 else 0) i = M₁.val i 0 := by
        simp only [matVec, finSum]
        have htail : finSum (fun j : Fin n => M₁.val i j.succ * (if j.succ = (0 : Fin (n + 1)) then (1 : k) else 0)) = 0 := by
          calc finSum (fun j : Fin n => _)
              = finSum (fun _ : Fin n => (0 : k)) :=
                finSum_congr (fun j => by rw [if_neg (Fin.succ_ne_zero j), mul_zero])
            _ = 0 := finSum_zero n
        rw [htail, add_zero]
        simp only [↓reduceIte, mul_one]
      rw [← hcol]
      exact hi_eq
    obtain ⟨_, B, hM1_split⟩ := upperTri_block_split M₁ hcol0
    obtain ⟨T', Q', hT'_ut, hQ'_conj⟩ := exists_upperTri_conj hk B
    let Q : GLMat k (n + 1) := glConsDiag Q'
    let T : GLMat k (n + 1) := glMul (glInv Q) (glMul M₁ Q)
    have hT_val : T.val = matConsUpper (M₁.val 0 0)
        (fun j => finSum (fun t => M₁.val 0 t.succ * Q'.val t j)) T'.val := by
      have hM1Q : matMul M₁.val Q.val =
          matConsUpper (M₁.val 0 0) (fun j => finSum (fun t => M₁.val 0 t.succ * Q'.val t j))
            (matMul B.val Q'.val) := by
        calc matMul M₁.val Q.val
            = matMul (matConsUpper (M₁.val 0 0) (fun j => M₁.val 0 j.succ) B.val)
                (matConsUpper 1 (fun _ => 0) Q'.val) := by
              rw [hM1_split]; rfl
          _ = matConsUpper (M₁.val 0 0 * 1)
                (fun j => M₁.val 0 0 * 0 + finSum (fun t => M₁.val 0 t.succ * Q'.val t j))
                (matMul B.val Q'.val) := matMul_consUpper _ _ _ _ _ _
          _ = matConsUpper (M₁.val 0 0)
                (fun j => finSum (fun t => M₁.val 0 t.succ * Q'.val t j))
                (matMul B.val Q'.val) := by
              rw [mul_one]
              congr 1
              funext j; rw [mul_zero, zero_add]
      change matMul Q.inv (matMul M₁.val Q.val) = _
      rw [hM1Q]
      change matMul (matConsUpper 1 (fun _ => 0) Q'.inv) _ = _
      rw [matMul_consUpper, one_mul]
      have hrow : (fun j : Fin n => (1 : k) * finSum (fun t => M₁.val 0 t.succ * Q'.val t j) +
          finSum (fun t => (0 : k) * matMul B.val Q'.val t j)) =
          fun j => finSum (fun t => M₁.val 0 t.succ * Q'.val t j) := by
        funext j
        rw [one_mul, (finSum_congr (fun _ => zero_mul _)).trans (finSum_zero n), add_zero]
      have hbr : matMul Q'.inv (matMul B.val Q'.val) = T'.val := by
        rw [← hQ'_conj, ← matMul_assoc, Q'.inv_mul, matMul_one_left]
      rw [hrow, hbr]
    refine ⟨T, glMul P₁ Q, ?_, ?_⟩
    · rw [hT_val]
      exact matConsUpper_upperTri _ _ hT'_ut
    · change matMul (matMul P₁.val Q.val) (matMul Q.inv (matMul (matMul P₁.inv (matMul M.val P₁.val)) Q.val)) =
        matMul M.val (matMul P₁.val Q.val)
      rw [matMul_assoc P₁.val, ← matMul_assoc Q.val, Q.mul_inv, matMul_one_left]
      rw [← matMul_assoc P₁.val, ← matMul_assoc P₁.val, P₁.mul_inv, matMul_one_left, matMul_assoc]


/-! ## Section 4: Uniqueness of Eigenvalue Multiplicities via Kernel Dimension -/

private def linComb {k : Type} [Field k] {n : Nat} (vs : List (Vec k n)) (c : Fin vs.length → k) : Vec k n :=
  fun i => finSum (fun j : Fin vs.length => c j * vs[j.val] i)

private def LinIndep {k : Type} [Field k] {n : Nat} (vs : List (Vec k n)) : Prop :=
  ∀ c : Fin vs.length → k, linComb vs c = (fun _ => 0) → ∀ j, c j = 0

private def InSpan {k : Type} [Field k] {n : Nat} (vs : List (Vec k n)) (v : Vec k n) : Prop :=
  ∃ c : Fin vs.length → k, linComb vs c = v

private lemma linIndep_le_span {k : Type} [Field k] [DecidableEq k] {n : Nat}
    (us vs : List (Vec k n)) (hu : LinIndep us)
    (hspan : ∀ j : Fin us.length, InSpan vs (us[j.val])) :
    us.length ≤ vs.length := by
  by_cases hle : us.length ≤ vs.length
  · exact hle
  · exfalso
    have hlt : vs.length + 1 ≤ us.length := by omega
    -- Choose coordinate vectors for the first (vs.length + 1) vectors of us
    let a : Fin (vs.length + 1) → Vec k vs.length :=
      fun t => Classical.choose (hspan ⟨t.val, by omega⟩)
    have ha : ∀ t : Fin (vs.length + 1), linComb vs (a t) = us[t.val]'(by omega) :=
      fun t => Classical.choose_spec (hspan ⟨t.val, by omega⟩)
    obtain ⟨d, ⟨t₀, ht₀⟩, hdsum⟩ := exists_linDep vs.length a
    let c : Fin us.length → k := fun j => if h : j.val < vs.length + 1 then d ⟨j.val, h⟩ else 0
    have hcomb : linComb us c = fun _ => 0 := by
      funext i
      simp only [linComb]
      have hsplit : finSum (fun j : Fin us.length => c j * us[j.val] i) =
          finSum (fun t : Fin (vs.length + 1) => d t * (us[t.val]'(by omega)) i) := by
        have hlen : us.length = (vs.length + 1) + (us.length - (vs.length + 1)) := by omega
        rw [finSum_cast hlen, finSum_split]
        have h1 : finSum (fun t : Fin (vs.length + 1) =>
            c ⟨t.val, by omega⟩ * (us[t.val]'(by omega)) i) =
            finSum (fun t : Fin (vs.length + 1) => d t * (us[t.val]'(by omega)) i) :=
          finSum_congr (fun t => by simp [c, t.isLt])
        have h2 : finSum (fun t : Fin (us.length - (vs.length + 1)) =>
            c ⟨vs.length + 1 + t.val, by omega⟩ * (us[vs.length + 1 + t.val]'(by omega)) i) = 0 := by
          calc finSum (fun t : Fin (us.length - (vs.length + 1)) => _)
              = finSum (fun _ => (0 : k)) :=
                finSum_congr (fun t => by
                  have hnot : ¬ (vs.length + 1 + t.val < vs.length + 1) := by omega
                  simp [c, hnot])
            _ = 0 := finSum_zero _
        rw [h1, h2, add_zero]
      rw [hsplit]
      calc finSum (fun t : Fin (vs.length + 1) => d t * (us[t.val]'(by omega)) i)
          = finSum (fun t : Fin (vs.length + 1) => d t * finSum (fun r : Fin vs.length => a t r * vs[r.val] i)) :=
            finSum_congr (fun t => by rw [← ha t]; rfl)
        _ = finSum (fun t : Fin (vs.length + 1) => finSum (fun r : Fin vs.length => d t * (a t r * vs[r.val] i))) :=
            finSum_congr (fun _ => (finSum_mul_left _ _).symm)
        _ = finSum (fun r : Fin vs.length => finSum (fun t : Fin (vs.length + 1) => d t * (a t r * vs[r.val] i))) :=
            finSum_comm _
        _ = finSum (fun r : Fin vs.length => finSum (fun t : Fin (vs.length + 1) => d t * a t r) * vs[r.val] i) :=
            finSum_congr (fun r => by
              calc finSum (fun t => d t * (a t r * vs[r.val] i))
                  = finSum (fun t => (d t * a t r) * vs[r.val] i) := finSum_congr (fun _ => (mul_assoc _ _ _).symm)
                _ = finSum (fun t => d t * a t r) * vs[r.val] i := finSum_mul_right _ _)
        _ = finSum (fun _ : Fin vs.length => (0 : k)) :=
            finSum_congr (fun r => by rw [hdsum r, zero_mul])
        _ = 0 := finSum_zero _
    have hc0 := hu c hcomb ⟨t₀.val, by omega⟩
    simp only [c, dif_pos t₀.isLt] at hc0
    exact ht₀ hc0

private lemma matPow_add {k : Type} [Field k] {n : Nat} (A : Mat k n) (a b : Nat) :
    matPow A (a + b) = matMul (matPow A a) (matPow A b) := by
  induction a with
  | zero =>
    rw [Nat.zero_add, matPow, matMul_one_left]
  | succ a ih =>
    rw [Nat.succ_add, matPow, ih, ← matMul_assoc, ← matPow]

private lemma matVec_finSum {k : Type} [Field k] {n m : Nat}
    (M : Mat k n) (f : Fin m → Vec k n) :
    matVec M (fun i => finSum (fun j => f j i)) = fun i => finSum (fun j => matVec M (f j) i) := by
  funext i
  simp only [matVec]
  calc finSum (fun t => M i t * finSum (fun j => f j t))
      = finSum (fun t => finSum (fun j => M i t * f j t)) :=
        finSum_congr (fun _ => (finSum_mul_left _ _).symm)
    _ = finSum (fun j => finSum (fun t => M i t * f j t)) := finSum_comm _

private lemma ker_pow_succ_eq {k : Type} [Field k] [DecidableEq k] {n : Nat}
    (A : Mat k n) (v : Vec k n) (h : matVec (matPow A (n + 1)) v = fun _ => 0) :
    matVec (matPow A n) v = fun _ => 0 := by
  rcases fin_all_zero_or_exists_ne (matVec (matPow A n) v) with h0 | ⟨i₀, hi₀⟩
  · exact funext h0
  · exfalso
    obtain ⟨c, ⟨j_any, hj_any⟩, hsum⟩ := exists_linDep n (fun j : Fin (n + 1) => matVec (matPow A j.val) v)
    -- Find smallest j₀ with c j₀ ≠ 0
    have hex_min : ∃ j₀ : Fin (n + 1), c j₀ ≠ 0 ∧ ∀ j : Fin (n + 1), j.val < j₀.val → c j = 0 := by
      have haux : ∀ m : Nat, (∃ j : Fin (n + 1), j.val < m ∧ c j ≠ 0) →
          ∃ j₀ : Fin (n + 1), j₀.val < m ∧ c j₀ ≠ 0 ∧ ∀ j : Fin (n + 1), j.val < j₀.val → c j = 0 := by
        intro m
        induction m with
        | zero => intro ⟨_, hj, _⟩; omega
        | succ m ih =>
          intro ⟨j, hjm, hjne⟩
          by_cases hprev : ∃ j' : Fin (n + 1), j'.val < m ∧ c j' ≠ 0
          · obtain ⟨j₀, hj₀m, hj₀ne, hj₀min⟩ := ih hprev
            exact ⟨j₀, by omega, hj₀ne, hj₀min⟩
          · have hjm_eq : j.val = m := by
              by_cases hlt : j.val < m
              · exfalso; exact hprev ⟨j, hlt, hjne⟩
              · omega
            refine ⟨j, hjm, hjne, fun j' hj' => ?_⟩
            by_cases hc : c j' = 0
            · exact hc
            · exfalso; exact hprev ⟨j', by omega, hc⟩
      obtain ⟨j₀, _, h1, h2⟩ := haux (n + 1) ⟨j_any, j_any.isLt, hj_any⟩
      exact ⟨j₀, h1, h2⟩
    obtain ⟨j₀, hj₀ne, hj₀min⟩ := hex_min
    have happ := congrArg (matVec (matPow A (n - j₀.val))) (funext hsum)
    rw [matVec_zero, matVec_finSum] at happ
    have hterm : ∀ j : Fin (n + 1),
        matVec (matPow A (n - j₀.val)) (fun i => c j * matVec (matPow A j.val) v i) =
        if j = j₀ then (fun i => c j₀ * matVec (matPow A n) v i) else (fun _ => 0) := by
      intro j
      rw [matVec_smul, ← matVec_mul, ← matPow_add]
      by_cases hjj : j = j₀
      · subst hjj
        rw [if_pos rfl]
        have hadd : n - j.val + j.val = n := by omega
        rw [hadd]
      · rw [if_neg hjj]
        by_cases hlt : j.val < j₀.val
        · rw [hj₀min j hlt]
          funext i; rw [zero_mul]
        · have hge : n + 1 ≤ n - j₀.val + j.val := by
            have hne : j.val ≠ j₀.val := fun hv => hjj (Fin.ext hv)
            omega
          have hdecomp : n - j₀.val + j.val = (n - j₀.val + j.val - (n + 1)) + (n + 1) := by omega
          rw [hdecomp, matPow_add, matVec_mul, h, matVec_zero]
          funext i; rw [mul_zero]
    have hi0_eq := congrFun happ i₀
    have hsum_i0 : finSum (fun j : Fin (n + 1) =>
        matVec (matPow A (n - j₀.val)) (fun i => c j * matVec (matPow A j.val) v i) i₀) =
        c j₀ * matVec (matPow A n) v i₀ := by
      calc finSum (fun j : Fin (n + 1) => _)
          = finSum (fun j : Fin (n + 1) => if j = j₀ then c j₀ * matVec (matPow A n) v i₀ else 0) :=
            finSum_congr (fun j => by rw [hterm j]; by_cases hjj : j = j₀ <;> simp [hjj])
        _ = c j₀ * matVec (matPow A n) v i₀ := finSum_ite_eq j₀ _
    rw [hsum_i0] at hi0_eq
    have hv0 : matVec (matPow A n) v i₀ = 0 := by
      calc matVec (matPow A n) v i₀
          = 1 * matVec (matPow A n) v i₀ := (one_mul _).symm
        _ = ((c j₀)⁻¹ * c j₀) * matVec (matPow A n) v i₀ := by rw [inv_mul_cancel_k hj₀ne]
        _ = (c j₀)⁻¹ * (c j₀ * matVec (matPow A n) v i₀) := mul_assoc _ _ _
        _ = (c j₀)⁻¹ * 0 := by rw [hi0_eq]
        _ = 0 := mul_zero _
    exact hi₀ hv0

private def HasKerDim {k : Type} [Field k] {n : Nat} (A : Mat k n) (d : Nat) : Prop :=
  ∃ vs : List (Vec k n),
    vs.length = d ∧ LinIndep vs ∧
    (∀ j : Fin vs.length, matVec A (vs[j.val]) = fun _ => 0) ∧
    (∀ v : Vec k n, matVec A v = (fun _ => 0) → InSpan vs v)

private lemma hasKerDim_unique {k : Type} [Field k] [DecidableEq k] {n : Nat}
    {A : Mat k n} {d₁ d₂ : Nat} (h₁ : HasKerDim A d₁) (h₂ : HasKerDim A d₂) : d₁ = d₂ := by
  obtain ⟨vs₁, hlen₁, hind₁, hker₁, hsp₁⟩ := h₁
  obtain ⟨vs₂, hlen₂, hind₂, hker₂, hsp₂⟩ := h₂
  have h12 : vs₁.length ≤ vs₂.length := linIndep_le_span vs₁ vs₂ hind₁ (fun j => hsp₂ _ (hker₁ j))
  have h21 : vs₂.length ≤ vs₁.length := linIndep_le_span vs₂ vs₁ hind₂ (fun j => hsp₁ _ (hker₂ j))
  omega

private lemma hasKerDim_conj {k : Type} [Field k] {n : Nat}
    {A B : Mat k n} (P : GLMat k n) (hconj : matMul P.val A = matMul B P.val) {d : Nat}
    (hA : HasKerDim A d) : HasKerDim B d := by
  obtain ⟨vs, hlen, hind, hker, hsp⟩ := hA
  let ws : List (Vec k n) := vs.map (matVec P.val)
  have hlenw : ws.length = d := by simp [ws, hlen]
  have hcomb_map : ∀ (c : Fin ws.length → k),
      linComb ws c = matVec P.val (linComb vs (fun j => c ⟨j.val, by simp [ws]⟩)) := by
    intro c
    funext i
    have h1 : matVec P.val (linComb vs (fun j => c ⟨j.val, by simp [ws]⟩)) i =
        finSum (fun j : Fin vs.length => matVec P.val (fun r => c ⟨j.val, by simp [ws]⟩ * vs[j.val] r) i) :=
      congrFun (matVec_finSum P.val (fun j : Fin vs.length => fun r => c ⟨j.val, by simp [ws]⟩ * vs[j.val] r)) i
    rw [h1]
    simp only [linComb]
    have hl : ws.length = vs.length := List.length_map _
    rw [finSum_cast hl]
    exact finSum_congr (fun j => by
      have hsm : matVec P.val (fun r => c ⟨j.val, by simp [ws]⟩ * vs[j.val] r) i =
          c ⟨j.val, by simp [ws]⟩ * matVec P.val vs[j.val] i :=
        congrFun (matVec_smul P.val (c ⟨j.val, by simp [ws]⟩) vs[j.val]) i
      rw [hsm]
      simp only [ws, List.getElem_map])
  refine ⟨ws, hlenw, ?_, ?_, ?_⟩
  · intro c hc j
    rw [hcomb_map c] at hc
    have hzero := congrArg (matVec P.inv) hc
    rw [← matVec_mul, P.inv_mul, matVec_one, matVec_zero] at hzero
    have hj : j.val < vs.length := by simpa [ws] using j.isLt
    exact hind (fun t => c ⟨t.val, by simp [ws]⟩) hzero ⟨j.val, hj⟩
  · intro j
    simp only [ws, List.getElem_map]
    have hj : j.val < vs.length := by simpa [ws] using j.isLt
    rw [← matVec_mul, ← hconj, matVec_mul, hker ⟨j.val, hj⟩, matVec_zero]
  · intro v hv
    have hu : matVec A (matVec P.inv v) = fun _ => 0 := by
      have h1 : matVec P.val (matVec A (matVec P.inv v)) = fun _ => 0 := by
        rw [← matVec_mul, hconj, matVec_mul, ← matVec_mul P.val P.inv, P.mul_inv, matVec_one, hv]
      have h2 := congrArg (matVec P.inv) h1
      rw [← matVec_mul, P.inv_mul, matVec_one, matVec_zero] at h2
      exact h2
    obtain ⟨c, hc⟩ := hsp (matVec P.inv v) hu
    refine ⟨fun j => c ⟨j.val, by simpa [ws] using j.isLt⟩, ?_⟩
    rw [hcomb_map]
    have hceq : (fun j : Fin vs.length => c ⟨j.val, j.isLt⟩) = c := rfl
    rw [hceq, hc, ← matVec_mul, P.mul_inv, matVec_one]

private def diagCount {k : Type} [DecidableEq k] : ∀ {n : Nat}, (Fin n → k) → k → Nat
  | 0, _, _ => 0
  | _ + 1, d, lam => (if d 0 = lam then 1 else 0) + diagCount (fun i => d i.succ) lam

private lemma matPow_consUpper {k : Type} [Field k] {n : Nat}
    (d : k) (row : Fin n → k) (B : Mat k n) :
    ∀ m : Nat, ∃ r_m : Fin n → k,
      matPow (matConsUpper d row B) m = matConsUpper (d ^ m) r_m (matPow B m)
  | 0 => ⟨fun _ => 0, by simp [matPow, matConsUpper_one]⟩
  | m + 1 => by
    obtain ⟨r_m, hm⟩ := matPow_consUpper d row B m
    refine ⟨fun j => d * r_m j + finSum (fun t => row t * matPow B m t j), ?_⟩
    rw [matPow, hm, matMul_consUpper, pow_succ']
    rfl

private lemma matPow_consUpper_zero {k : Type} [Field k] {n : Nat}
    (row : Fin n → k) (B : Mat k n) (m : Nat) :
    matPow (matConsUpper 0 row B) (m + 1) =
    matConsUpper 0 (fun j => finSum (fun t => row t * matPow B m t j)) (matPow B (m + 1)) := by
  obtain ⟨r_m, hm⟩ := matPow_consUpper (0 : k) row B m
  rw [matPow, hm, matMul_consUpper, zero_mul]
  congr 1
  funext j
  rw [zero_mul, zero_add]

private lemma matVec_consUpper {k : Type} [Field k] {n : Nat}
    (d : k) (row : Fin n → k) (B : Mat k n) (v : Vec k (n + 1)) :
    matVec (matConsUpper d row B) v =
    Fin.cases (d * v 0 + finSum (fun j => row j * v j.succ))
      (fun i => matVec B (fun j => v j.succ) i) := by
  funext i
  refine Fin.cases ?_ ?_ i
  · simp [matVec, finSum, matConsUpper]
  · intro i'
    simp [matVec, finSum, matConsUpper]

private lemma hasKerDim_upperTri {k : Type} [Field k] [DecidableEq k] :
    ∀ {n : Nat} (T : Mat k n) (_ : IsUpperTri T) (lam : k),
      HasKerDim (matPow (matSub T (matSmul lam (matOne n))) n) (diagCount (fun i => T i i) lam)
  | 0, _, _, _ =>
    ⟨[], rfl, fun c _ j => j.elim0, fun j => j.elim0,
      fun v _ => ⟨fun j => j.elim0, funext (fun i => i.elim0)⟩⟩
  | n + 1, T, hT, lam => by
    let N : Mat k (n + 1) := matSub T (matSmul lam (matOne (n + 1)))
    let c₀ : k := T 0 0 - lam
    let row : Fin n → k := fun j => T 0 j.succ
    let T' : Mat k n := fun i j => T i.succ j.succ
    have hT' : IsUpperTri T' := fun i j hij => hT i.succ j.succ (Nat.succ_lt_succ hij)
    let N' : Mat k n := matSub T' (matSmul lam (matOne n))
    have hN_eq : N = matConsUpper c₀ row N' := by
      funext i j
      refine Fin.cases ?_ ?_ i
      · refine Fin.cases ?_ ?_ j
        · simp [N, c₀, matSub, matSmul, matOne, matConsUpper]
        · intro j'
          simp only [N, row, matSub, matSmul, matOne, matConsUpper, Fin.cases_zero, Fin.cases_succ,
            if_neg (Ne.symm (Fin.succ_ne_zero j')), mul_zero]
          exact sub_zero_k _
      · intro i'
        refine Fin.cases ?_ ?_ j
        · simp only [N, matSub, matSmul, matOne, matConsUpper, Fin.cases_succ, Fin.cases_zero,
            if_neg (Fin.succ_ne_zero i'), mul_zero]
          rw [hT i'.succ 0 (Nat.succ_pos _), sub_zero_k]
        · intro j'
          simp only [N, N', T', matSub, matSmul, matOne, matConsUpper, Fin.cases_succ]
          by_cases h : i' = j'
          · subst h; simp
          · rw [if_neg h, if_neg (fun h' => h (Fin.ext (Nat.succ.inj (congrArg Fin.val h'))))]
    obtain ⟨ws, hlenw, hindw, hkerw, hspw⟩ := hasKerDim_upperTri T' hT' lam
    simp only [diagCount]
    by_cases hc0 : T 0 0 = lam
    · -- Case c₀ = 0: kernel of N^(n+1) is e₀ ⊕ (0, ker(N'^n))
      have hc0_zero : c₀ = 0 := by simp [c₀, hc0]
      rw [if_pos hc0]
      have hNpow : matPow N (n + 1) =
          matConsUpper 0 (fun j => finSum (fun t => row t * matPow N' n t j)) (matPow N' (n + 1)) := by
        rw [hN_eq, hc0_zero]
        exact matPow_consUpper_zero row N' n
      let e0 : Vec k (n + 1) := fun i => if i = 0 then 1 else 0
      let liftV : Vec k n → Vec k (n + 1) := fun w => Fin.cases 0 w
      let vs : List (Vec k (n + 1)) := e0 :: ws.map liftV
      have hlenv : vs.length = 1 + diagCount (fun i => T' i i) lam := by
        simp [vs, hlenw]; omega
      have hvs_eq : vs.length = ws.length + 1 := by simp [vs]
      have hvs0 : ∀ (h : 0 < vs.length), vs[0]'h = e0 := fun _ => rfl
      have hvs_s : ∀ (j : Fin ws.length) (h : j.val + 1 < vs.length), vs[j.val + 1]'h = liftV ws[j.val] :=
        fun j _ => by simp [vs]
      refine ⟨vs, hlenv, ?_, ?_, ?_⟩
      · -- LinIndep vs
        intro c hc
        have hcomb_split : ∀ (r : Fin (n + 1)),
            linComb vs c r = c ⟨0, by simp [vs]⟩ * e0 r +
              finSum (fun j : Fin ws.length => c ⟨j.val + 1, by simp [vs]⟩ * liftV ws[j.val] r) := by
          intro r
          simp only [linComb]
          rw [finSum_cast hvs_eq, finSum]
          congr 1
          exact finSum_congr (fun j => congrArg (fun u => c ⟨j.val + 1, by simp [vs]⟩ * u r) (hvs_s j _))
        have hcomb0 := congrFun hc 0
        rw [hcomb_split 0] at hcomb0
        have htail0 : finSum (fun j : Fin ws.length =>
            c ⟨j.val + 1, by simp [vs]⟩ * liftV ws[j.val] 0) = 0 :=
          (finSum_congr (fun j => by simp [liftV])).trans (finSum_zero _)
        rw [htail0, add_zero] at hcomb0
        have hc0_eq : c ⟨0, by simp [vs]⟩ = 0 := by
          simpa [e0] using hcomb0
        have hcomb_tail : linComb ws (fun j => c ⟨j.val + 1, by simp [vs]⟩) = fun _ => 0 := by
          funext i
          have hi := congrFun hc i.succ
          rw [hcomb_split i.succ] at hi
          have he0i : e0 i.succ = 0 := if_neg (Fin.succ_ne_zero i)
          rw [he0i, mul_zero, zero_add] at hi
          calc finSum (fun j : Fin ws.length => c ⟨j.val + 1, by simp [vs]⟩ * ws[j.val] i)
              = finSum (fun j : Fin ws.length => c ⟨j.val + 1, by simp [vs]⟩ * liftV ws[j.val] i.succ) :=
                finSum_congr (fun j => by simp [liftV])
            _ = 0 := hi
        intro j
        by_cases hj0 : j.val = 0
        · have : j = ⟨0, by simp [vs]⟩ := Fin.ext hj0
          rw [this]; exact hc0_eq
        · have hj' : j.val - 1 < ws.length := by
            have := j.isLt; simp only [vs, List.length_cons, List.length_map] at this; omega
          have heq : j = ⟨(j.val - 1) + 1, by simp [vs]; omega⟩ := Fin.ext (by dsimp; omega)
          rw [heq]
          exact hindw (fun t => c ⟨t.val + 1, by simp [vs]⟩) hcomb_tail ⟨j.val - 1, hj'⟩
      · -- Every v ∈ vs is in ker(N^(n+1))
        intro j
        rw [hNpow, matVec_consUpper]
        by_cases hj0 : j.val = 0
        · have hje : vs[j.val] = e0 := by
            have : j.val = 0 := hj0
            simp only [this]; exact hvs0 _
          rw [hje]
          funext i
          refine Fin.cases ?_ ?_ i
          · simp only [Fin.cases_zero, zero_mul, zero_add]
            exact (finSum_congr (fun t => by simp [e0, if_neg (Fin.succ_ne_zero t)])).trans (finSum_zero n)
          · intro i'
            simp only [Fin.cases_succ, matVec]
            exact (finSum_congr (fun t => by simp [e0, if_neg (Fin.succ_ne_zero t)])).trans (finSum_zero n)
        · have hj' : j.val - 1 < ws.length := by
            have := j.isLt; simp only [vs, List.length_cons, List.length_map] at this; omega
          have hje : vs[j.val] = liftV (ws[j.val - 1]'hj') := by
            have h1 : j.val = (j.val - 1) + 1 := by omega
            have h2 : vs[j.val] = vs[(j.val - 1) + 1]'(by omega) := by congr 1
            rw [h2]
            exact hvs_s ⟨j.val - 1, hj'⟩ _
          rw [hje]
          have hkw := hkerw ⟨j.val - 1, hj'⟩
          have hkw1 : matVec (matPow N' (n + 1)) (ws[j.val - 1]'hj') = fun _ => 0 := by
            rw [matPow, matVec_mul, hkw, matVec_zero]
          funext i
          refine Fin.cases ?_ ?_ i
          · simp only [liftV, Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add]
            calc finSum (fun t => finSum (fun s => row s * matPow N' n s t) * (ws[j.val - 1]'hj') t)
                = finSum (fun t => finSum (fun s => row s * matPow N' n s t * (ws[j.val - 1]'hj') t)) :=
                  finSum_congr (fun _ => (finSum_mul_right _ _).symm)
              _ = finSum (fun s => finSum (fun t => row s * matPow N' n s t * (ws[j.val - 1]'hj') t)) :=
                  finSum_comm _
              _ = finSum (fun s => row s * matVec (matPow N' n) (ws[j.val - 1]'hj') s) :=
                  finSum_congr (fun s => by
                    calc finSum (fun t => row s * matPow N' n s t * (ws[j.val - 1]'hj') t)
                        = finSum (fun t => row s * (matPow N' n s t * (ws[j.val - 1]'hj') t)) :=
                          finSum_congr (fun _ => mul_assoc _ _ _)
                      _ = row s * matVec (matPow N' n) (ws[j.val - 1]'hj') s :=
                          finSum_mul_left _ _)
              _ = finSum (fun _ => (0 : k)) := finSum_congr (fun s => by rw [hkw, mul_zero])
              _ = 0 := finSum_zero n
          · intro i'
            simp only [liftV, Fin.cases_succ]
            exact congrFun hkw1 i'
      · -- Spans ker(N^(n+1))
        intro v hv
        rw [hNpow, matVec_consUpper] at hv
        have hv_tail_n1 : matVec (matPow N' (n + 1)) (fun j => v j.succ) = fun _ => 0 := by
          funext i; exact congrFun hv i.succ
        have hv_tail_n : matVec (matPow N' n) (fun j => v j.succ) = fun _ => 0 :=
          ker_pow_succ_eq N' (fun j => v j.succ) hv_tail_n1
        obtain ⟨c, hc⟩ := hspw (fun j => v j.succ) hv_tail_n
        let c' : Fin vs.length → k := fun j =>
          if hj : j.val = 0 then v 0
          else c ⟨j.val - 1, by have h := j.isLt; simp only [vs, List.length_cons, List.length_map] at h; omega⟩
        refine ⟨c', ?_⟩
        funext i
        have hcomb_split : linComb vs c' i = c' ⟨0, by simp [vs]⟩ * e0 i +
            finSum (fun j : Fin ws.length => c' ⟨j.val + 1, by simp [vs]⟩ * liftV ws[j.val] i) := by
          simp only [linComb]
          rw [finSum_cast hvs_eq, finSum]
          congr 1
          exact finSum_congr (fun j => congrArg (fun u => c' ⟨j.val + 1, by simp [vs]⟩ * u i) (hvs_s j _))
        rw [hcomb_split]
        refine Fin.cases ?_ ?_ i
        · have htail0 : finSum (fun j : Fin ws.length =>
              c' ⟨j.val + 1, by simp [vs]⟩ * liftV ws[j.val] 0) = 0 :=
            (finSum_congr (fun j => by simp [liftV])).trans (finSum_zero _)
          rw [htail0, add_zero]
          simp [c', e0]
        · intro i'
          have he0i : e0 i'.succ = 0 := if_neg (Fin.succ_ne_zero i')
          rw [he0i, mul_zero, zero_add]
          calc finSum (fun j : Fin ws.length => c' ⟨j.val + 1, by simp [vs]⟩ * liftV ws[j.val] i'.succ)
              = finSum (fun j : Fin ws.length => c j * ws[j.val] i') :=
                finSum_congr (fun j => by
                  simp only [c', dif_neg (Nat.succ_ne_zero j.val), Nat.add_sub_cancel, liftV, Fin.cases_succ])
            _ = v i'.succ := congrFun hc i'
    · -- Case c₀ ≠ 0: kernel of N^(n+1) is isomorphic to ker(N'^n)
      have hc0_ne : c₀ ≠ 0 := by
        intro h0
        apply hc0
        have h0' : T 0 0 - lam = 0 := h0
        calc T 0 0 = (T 0 0 - lam) + lam := (sub_add_cancel _ _).symm
          _ = 0 + lam := by rw [h0']
          _ = lam := zero_add _
      have hc0_pow_ne : ∀ m : Nat, c₀ ^ m ≠ 0 := by
        intro m
        induction m with
        | zero => rw [pow_zero]; exact one_ne_zero_k
        | succ m ih =>
          intro h
          rw [pow_succ'] at h
          apply ih
          calc c₀ ^ m = 1 * c₀ ^ m := (one_mul _).symm
            _ = (c₀⁻¹ * c₀) * c₀ ^ m := by rw [inv_mul_cancel_k hc0_ne]
            _ = c₀⁻¹ * (c₀ * c₀ ^ m) := mul_assoc _ _ _
            _ = c₀⁻¹ * 0 := by rw [h]
            _ = 0 := mul_zero _
      rw [if_neg hc0, Nat.zero_add]
      obtain ⟨r_n1, hNpow⟩ := matPow_consUpper c₀ row N' (n + 1)
      rw [← hN_eq] at hNpow
      let liftW : Vec k n → Vec k (n + 1) := fun w =>
        Fin.cases (-(c₀ ^ (n + 1))⁻¹ * finSum (fun j => r_n1 j * w j)) w
      let vs : List (Vec k (n + 1)) := ws.map liftW
      have hlenv : vs.length = diagCount (fun i => T' i i) lam := by simp [vs, hlenw]
      refine ⟨vs, hlenv, ?_, ?_, ?_⟩
      · -- LinIndep vs
        intro c hc
        have htail : linComb ws (fun j => c ⟨j.val, by simp [vs]⟩) = fun _ => 0 := by
          funext i
          have hi := congrFun hc i.succ
          simp only [linComb] at hi ⊢
          have hl : vs.length = ws.length := List.length_map _
          rw [finSum_cast hl] at hi
          calc finSum (fun j : Fin ws.length => c ⟨j.val, by simp [vs]⟩ * ws[j.val] i)
              = finSum (fun j : Fin ws.length => c ⟨j.val, by simp [vs]⟩ * (vs[j.val]'(by simp [vs])) i.succ) :=
                finSum_congr (fun j => by simp [vs, liftW])
            _ = 0 := hi
        intro j
        exact hindw (fun t => c ⟨t.val, by simp [vs]⟩) htail ⟨j.val, by simpa [vs] using j.isLt⟩
      · -- Every v ∈ vs is in ker(N^(n+1))
        intro j
        rw [hNpow, matVec_consUpper]
        have hjw : j.val < ws.length := by simpa [vs] using j.isLt
        have hkw := hkerw ⟨j.val, hjw⟩
        have hkw1 : matVec (matPow N' (n + 1)) (ws[j.val]'hjw) = fun _ => 0 := by
          rw [matPow, matVec_mul, hkw, matVec_zero]
        funext i
        refine Fin.cases ?_ ?_ i
        · simp only [vs, List.getElem_map, liftW, Fin.cases_zero, Fin.cases_succ]
          rw [← mul_assoc, mul_neg, mul_inv_cancel₀ (hc0_pow_ne (n + 1)), neg_mul, one_mul, neg_add_cancel]
        · intro i'
          simp only [vs, List.getElem_map, liftW, Fin.cases_succ]
          exact congrFun hkw1 i'
      · -- Spans ker(N^(n+1))
        intro v hv
        rw [hNpow, matVec_consUpper] at hv
        have hv0 := congrFun hv 0
        simp only [Fin.cases_zero] at hv0
        have hv_tail_n1 : matVec (matPow N' (n + 1)) (fun j => v j.succ) = fun _ => 0 := by
          funext i; exact congrFun hv i.succ
        have hv_tail_n : matVec (matPow N' n) (fun j => v j.succ) = fun _ => 0 :=
          ker_pow_succ_eq N' (fun j => v j.succ) hv_tail_n1
        obtain ⟨c, hc⟩ := hspw (fun j => v j.succ) hv_tail_n
        have hv0_formula : v 0 = -(c₀ ^ (n + 1))⁻¹ * finSum (fun j => r_n1 j * v j.succ) := by
          have h1 : c₀ ^ (n + 1) * v 0 = -finSum (fun j => r_n1 j * v j.succ) := by
            calc c₀ ^ (n + 1) * v 0
                = (c₀ ^ (n + 1) * v 0 + finSum (fun j => r_n1 j * v j.succ)) + (-finSum (fun j => r_n1 j * v j.succ)) := by
                  rw [add_assoc, add_neg_cancel, add_zero]
              _ = 0 + (-finSum (fun j => r_n1 j * v j.succ)) := by rw [hv0]
              _ = -finSum (fun j => r_n1 j * v j.succ) := zero_add _
          calc v 0 = 1 * v 0 := (one_mul _).symm
            _ = ((c₀ ^ (n + 1))⁻¹ * c₀ ^ (n + 1)) * v 0 := by rw [inv_mul_cancel_k (hc0_pow_ne (n + 1))]
            _ = (c₀ ^ (n + 1))⁻¹ * (c₀ ^ (n + 1) * v 0) := mul_assoc _ _ _
            _ = (c₀ ^ (n + 1))⁻¹ * (-finSum (fun j => r_n1 j * v j.succ)) := by rw [h1]
            _ = -(c₀ ^ (n + 1))⁻¹ * finSum (fun j => r_n1 j * v j.succ) := by rw [mul_neg, neg_mul]
        refine ⟨fun j => c ⟨j.val, by simpa [vs] using j.isLt⟩, ?_⟩
        funext i
        simp only [linComb]
        have hl : vs.length = ws.length := List.length_map _
        rw [finSum_cast hl]
        refine Fin.cases ?_ ?_ i
        · calc finSum (fun j : Fin ws.length => c j * (vs[j.val]'(by simp [vs])) 0)
              = finSum (fun j : Fin ws.length => c j * (-(c₀ ^ (n + 1))⁻¹ * finSum (fun t => r_n1 t * ws[j.val] t))) :=
                finSum_congr (fun j => by simp [vs, liftW])
            _ = -(c₀ ^ (n + 1))⁻¹ * finSum (fun j : Fin ws.length => c j * finSum (fun t => r_n1 t * ws[j.val] t)) := by
                rw [← finSum_mul_left]
                exact finSum_congr (fun j => by rw [← mul_assoc, mul_comm (c j), mul_assoc])
            _ = -(c₀ ^ (n + 1))⁻¹ * finSum (fun j : Fin ws.length => finSum (fun t => c j * (r_n1 t * ws[j.val] t))) := by
                congr 1; exact finSum_congr (fun _ => (finSum_mul_left _ _).symm)
            _ = -(c₀ ^ (n + 1))⁻¹ * finSum (fun t => finSum (fun j : Fin ws.length => c j * (r_n1 t * ws[j.val] t))) := by
                congr 1; exact finSum_comm _
            _ = -(c₀ ^ (n + 1))⁻¹ * finSum (fun t => r_n1 t * finSum (fun j : Fin ws.length => c j * ws[j.val] t)) := by
                congr 1
                refine finSum_congr (fun t => ?_)
                calc finSum (fun j : Fin ws.length => c j * (r_n1 t * ws[j.val] t))
                    = finSum (fun j : Fin ws.length => r_n1 t * (c j * ws[j.val] t)) :=
                      finSum_congr (fun j => by rw [← mul_assoc, mul_comm (c j) (r_n1 t), mul_assoc])
                  _ = r_n1 t * finSum (fun j : Fin ws.length => c j * ws[j.val] t) := finSum_mul_left _ _
            _ = -(c₀ ^ (n + 1))⁻¹ * finSum (fun t => r_n1 t * v t.succ) := by
                congr 1
                exact finSum_congr (fun t => congrArg (r_n1 t * ·) (congrFun hc t))
            _ = v 0 := hv0_formula.symm
        · intro i'
          calc finSum (fun j : Fin ws.length => c j * (vs[j.val]'(by simp [vs])) i'.succ)
              = finSum (fun j : Fin ws.length => c j * ws[j.val] i') :=
                finSum_congr (fun j => by simp [vs, liftW])
            _ = v i'.succ := congrFun hc i'

private lemma matPow_conj {k : Type} [Field k] {n : Nat} (P : GLMat k n) (A B : Mat k n)
    (hconj : matMul P.val A = matMul B P.val) :
    ∀ m : Nat, matMul P.val (matPow A m) = matMul (matPow B m) P.val
  | 0 => by simp [matPow, matMul_one_left, matMul_one_right]
  | m + 1 => by
    rw [matPow, matPow, ← matMul_assoc, hconj, matMul_assoc, matPow_conj P A B hconj m, ← matMul_assoc]

private lemma upperTri_conj_diagCount_eq {k : Type} [Field k] [DecidableEq k] {n : Nat}
    {T₁ T₂ : Mat k n} (hT₁ : IsUpperTri T₁) (hT₂ : IsUpperTri T₂)
    (P : GLMat k n) (hconj : matMul P.val T₁ = matMul T₂ P.val) (lam : k) :
    diagCount (fun i => T₁ i i) lam = diagCount (fun i => T₂ i i) lam := by
  have hsub : matMul P.val (matSub T₁ (matSmul lam (matOne n))) =
      matMul (matSub T₂ (matSmul lam (matOne n))) P.val := by
    rw [matMul_sub_right, matMul_sub_left, matMul_smul_right, matMul_smul_left,
        matMul_one_right, matMul_one_left, hconj]
  have hpow := matPow_conj P _ _ hsub n
  have hd1 := hasKerDim_upperTri T₁ hT₁ lam
  have hd2 := hasKerDim_upperTri T₂ hT₂ lam
  exact hasKerDim_unique (hasKerDim_conj P hpow hd1) hd2


/-! ## Section 5. Group Ring `ℤ[kˣ]`, `evalHom`, `cls`, and Universal Property -/

private lemma grFold_add {k : Type} [DecidableEq k] (L : GroupRingZ k) (x : k) :
    ∀ init : Int,
      L.foldl (fun acc p => if p.1 = x then acc + p.2 else acc) init =
      init + L.foldl (fun acc p => if p.1 = x then acc + p.2 else acc) 0 := by
  induction L with
  | nil => intro init; simp
  | cons hd tl ih =>
    intro init
    simp only [List.foldl_cons]
    by_cases h : hd.1 = x
    · rw [if_pos h, if_pos h, ih (init + hd.2), ih (0 + hd.2)]
      omega
    · rw [if_neg h, if_neg h, ih init]

private lemma grCoeff_nil {k : Type} [Field k] [DecidableEq k] (x : k) :
    GroupRingZ.coeff ([] : GroupRingZ k) x = 0 := by
  simp [GroupRingZ.coeff]

private lemma grCoeff_zero_key {k : Type} [Field k] [DecidableEq k] (L : GroupRingZ k) :
    GroupRingZ.coeff L 0 = 0 := by
  simp [GroupRingZ.coeff]

private lemma grCoeff_cons {k : Type} [Field k] [DecidableEq k]
    (p : k × Int) (L : GroupRingZ k) (x : k) :
    GroupRingZ.coeff (p :: L) x =
      (if x = 0 then 0 else if p.1 = x then p.2 else 0) + GroupRingZ.coeff L x := by
  by_cases hx : x = 0
  · simp [GroupRingZ.coeff, hx]
  · simp only [GroupRingZ.coeff, if_neg hx, List.foldl_cons]
    by_cases hp : p.1 = x
    · rw [if_pos hp, if_pos hp, grFold_add, Int.zero_add]
    · rw [if_neg hp, if_neg hp, Int.zero_add]

private lemma grCoeff_append {k : Type} [Field k] [DecidableEq k]
    (L₁ L₂ : GroupRingZ k) (x : k) :
    GroupRingZ.coeff (L₁ ++ L₂) x = GroupRingZ.coeff L₁ x + GroupRingZ.coeff L₂ x := by
  induction L₁ with
  | nil => simp [grCoeff_nil]
  | cons hd tl ih =>
    simp only [List.cons_append, grCoeff_cons, ih]
    omega

private lemma grCoeff_single {k : Type} [Field k] [DecidableEq k] (c x : k) :
    GroupRingZ.coeff (GroupRingZ.single c) x =
      if x = 0 then 0 else if c = x then 1 else 0 := by
  simp [GroupRingZ.single, grCoeff_cons, grCoeff_nil]

private lemma grCoeff_diagClass {k : Type} [Field k] [DecidableEq k] :
    ∀ {n : Nat} (d : Fin n → k) (x : k),
      GroupRingZ.coeff (diagClass d) x = if x = 0 then 0 else (diagCount d x : Int)
  | 0, _, x => by simp [diagClass, GroupRingZ.zero, grCoeff_nil, diagCount]
  | _ + 1, d, x => by
    simp only [diagClass, GroupRingZ.add, grCoeff_append, grCoeff_single,
      grCoeff_diagClass (fun i => d i.succ) x, diagCount]
    by_cases hx : x = 0
    · simp [hx]
    · simp only [if_neg hx]
      by_cases h0 : d 0 = x
      · simp [h0]
      · simp [h0]

private lemma grEq_symm {k : Type} [Field k] [DecidableEq k] {L₁ L₂ : GroupRingZ k}
    (h : GroupRingZ.Eq L₁ L₂) : GroupRingZ.Eq L₂ L₁ := fun x => (h x).symm

private lemma grEq_trans {k : Type} [Field k] [DecidableEq k] {L₁ L₂ L₃ : GroupRingZ k}
    (h₁ : GroupRingZ.Eq L₁ L₂) (h₂ : GroupRingZ.Eq L₂ L₃) : GroupRingZ.Eq L₁ L₃ :=
  fun x => (h₁ x).trans (h₂ x)

private def intToR {R : Type} [CommRing R] : Int → R
  | Int.ofNat n => (n : R)
  | Int.negSucc n => -(((n + 1 : Nat) : R))

private lemma intToR_zero {R : Type} [CommRing R] : intToR (R := R) 0 = 0 := by
  change ((0 : Nat) : R) = 0; exact Nat.cast_zero

private lemma intToR_one {R : Type} [CommRing R] : intToR (R := R) 1 = 1 := by
  change ((1 : Nat) : R) = 1; exact Nat.cast_one

private lemma intToR_neg {R : Type} [CommRing R] (z : Int) : intToR (R := R) (-z) = -(intToR z) := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => simp [intToR]
    | succ m =>
      have h : -(Int.ofNat (m + 1)) = Int.negSucc m := rfl
      rw [h]; rfl
  | negSucc m =>
    have h : -(Int.negSucc m) = Int.ofNat (m + 1) := rfl
    rw [h]; simp [intToR]

private lemma intToR_add_one {R : Type} [CommRing R] (z : Int) :
    intToR (R := R) (z + 1) = intToR z + 1 := by
  cases z with
  | ofNat n =>
    have h : Int.ofNat n + 1 = Int.ofNat (n + 1) := rfl
    rw [h]; simp [intToR, Nat.cast_succ]
  | negSucc m =>
    cases m with
    | zero =>
      have h : Int.negSucc 0 + 1 = Int.ofNat 0 := rfl
      rw [h]; simp [intToR]
    | succ m =>
      have h : Int.negSucc (m + 1) + 1 = Int.negSucc m := by omega
      rw [h]
      simp only [intToR, Nat.cast_succ, neg_add_rev, add_assoc]
      rw [add_comm (-(m : R)) 1, ← add_assoc (-1 : R) 1, neg_add_cancel, zero_add]

private lemma intToR_add {R : Type} [CommRing R] (a b : Int) :
    intToR (R := R) (a + b) = intToR a + intToR b := by
  have hnat : ∀ (n : Nat) (a : Int), intToR (R := R) (a + Int.ofNat n) = intToR a + (n : R) := by
    intro n
    induction n with
    | zero => intro a; simp [intToR]
    | succ n ih =>
      intro a
      have h1 : a + Int.ofNat (n + 1) = (a + Int.ofNat n) + 1 := by
        change a + ((n + 1 : Nat) : Int) = (a + (n : Int)) + 1; omega
      rw [h1, intToR_add_one, ih, Nat.cast_succ, add_assoc]
  cases b with
  | ofNat n => exact hnat n a
  | negSucc n =>
    have hneg : a + Int.negSucc n = -((-a) + Int.ofNat (n + 1)) := by
      change a + (-(n + 1 : Int)) = -((-a) + ((n + 1 : Nat) : Int)); omega
    rw [hneg, intToR_neg, hnat (n + 1) (-a), intToR_neg, neg_add_rev, neg_neg, add_comm]
    rfl

private lemma intToR_sub {R : Type} [CommRing R] (a b : Int) :
    intToR (R := R) (a - b) = intToR a - intToR b := by
  have h : a - b = a + (-b) := by omega
  rw [h, intToR_add, intToR_neg, sub_eq_add_neg]

private lemma intToR_mul {R : Type} [CommRing R] (a b : Int) :
    intToR (R := R) (a * b) = intToR a * intToR b := by
  have hnat : ∀ (n : Nat) (a : Int), intToR (R := R) (a * Int.ofNat n) = intToR a * (n : R) := by
    intro n
    induction n with
    | zero => intro a; simp [intToR_zero]
    | succ n ih =>
      intro a
      have h1 : a * Int.ofNat (n + 1) = a * Int.ofNat n + a := by
        change a * (n + 1 : Int) = a * (n : Int) + a
        rw [Int.mul_add, Int.mul_one]
      rw [h1, intToR_add, ih, Nat.cast_succ, mul_add, mul_one]
  cases b with
  | ofNat n => exact hnat n a
  | negSucc n =>
    have hneg : a * Int.negSucc n = -(a * Int.ofNat (n + 1)) := by
      have : Int.negSucc n = -(Int.ofNat (n + 1)) := rfl
      rw [this, Int.mul_neg]
    rw [hneg, intToR_neg, hnat (n + 1) a, ← mul_neg]
    rfl

private lemma intToR_eq_zero_of_charZero {A : Type} [CommRing A]
    (hA : IsCharZeroDomain A) {z : Int} (hz : intToR (R := A) z = 0) : z = 0 := by
  cases z with
  | ofNat n =>
    by_cases hn : n = 0
    · simp [hn]
    · exact False.elim (hA.2 n hn hz)
  | negSucc n =>
    exfalso
    apply hA.2 (n + 1) (Nat.succ_ne_zero n)
    have h1 : -(((n + 1 : Nat) : A)) = 0 := hz
    calc ((n + 1 : Nat) : A) = -(-(((n + 1 : Nat) : A))) := (neg_neg _).symm
      _ = -(0 : A) := by rw [h1]
      _ = 0 := neg_zero

private def listSumR {R : Type} [CommRing R] : List R → R
  | [] => 0
  | r :: rs => r + listSumR rs

private lemma listSumR_map_add {α R : Type} [CommRing R] (f g : α → R) (xs : List α) :
    listSumR (xs.map (fun x => f x + g x)) = listSumR (xs.map f) + listSumR (xs.map g) := by
  induction xs with
  | nil => simp [listSumR]
  | cons x xs ih =>
    simp only [List.map_cons, listSumR, ih]
    calc (f x + g x) + (listSumR (xs.map f) + listSumR (xs.map g))
        = f x + (g x + (listSumR (xs.map f) + listSumR (xs.map g))) := add_assoc _ _ _
      _ = f x + (listSumR (xs.map f) + (g x + listSumR (xs.map g))) := by
          congr 1; rw [← add_assoc, add_comm (g x), add_assoc]
      _ = (f x + listSumR (xs.map f)) + (g x + listSumR (xs.map g)) := (add_assoc _ _ _).symm

private lemma listSumR_map_zero {α R : Type} [CommRing R] (xs : List α) :
    listSumR (xs.map (fun _ => (0 : R))) = 0 := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => simp [listSumR, ih]

private lemma listSumR_map_congr {α R : Type} [CommRing R] {f g : α → R} {xs : List α}
    (h : ∀ x ∈ xs, f x = g x) :
    listSumR (xs.map f) = listSumR (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, listSumR]
    rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

private lemma listSumR_map_ite_eq {α R : Type} [DecidableEq α] [CommRing R]
    (a : α) (v : R) : ∀ (S : List α), S.Nodup →
      listSumR (S.map (fun x => if a = x then v else 0)) = if a ∈ S then v else 0
  | [], _ => by simp [listSumR]
  | x :: xs, hnd => by
    have hnx : x ∉ xs := (List.nodup_cons.mp hnd).1
    have hnd' : xs.Nodup := (List.nodup_cons.mp hnd).2
    simp only [List.map_cons, listSumR, listSumR_map_ite_eq a v xs hnd']
    by_cases hax : a = x
    · subst hax
      simp [hnx]
    · simp [hax]

private def listSumZ : List Int → Int
  | [] => 0
  | z :: zs => z + listSumZ zs

private lemma listSumZ_map_add {α : Type} (f g : α → Int) (xs : List α) :
    listSumZ (xs.map (fun x => f x + g x)) = listSumZ (xs.map f) + listSumZ (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, listSumZ, ih]; omega

private lemma listSumZ_map_zero {α : Type} (xs : List α) :
    listSumZ (xs.map (fun _ => (0 : Int))) = 0 := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => simp [listSumZ, ih]

private lemma listSumZ_map_congr {α : Type} {f g : α → Int} {xs : List α}
    (h : ∀ x ∈ xs, f x = g x) :
    listSumZ (xs.map f) = listSumZ (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, listSumZ]
    rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

private lemma listSumZ_map_ite_eq {α : Type} [DecidableEq α]
    (a : α) (v : Int) : ∀ (S : List α), S.Nodup →
      listSumZ (S.map (fun x => if a = x then v else 0)) = if a ∈ S then v else 0
  | [], _ => by simp [listSumZ]
  | x :: xs, hnd => by
    have hnx : x ∉ xs := (List.nodup_cons.mp hnd).1
    have hnd' : xs.Nodup := (List.nodup_cons.mp hnd).2
    simp only [List.map_cons, listSumZ, listSumZ_map_ite_eq a v xs hnd']
    by_cases hax : a = x
    · subst hax; simp [hnx]
    · simp [hax]

private def dedupList {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs => if x ∈ xs then dedupList xs else x :: dedupList xs

private lemma mem_dedupList {α : Type} [DecidableEq α] (a : α) :
    ∀ xs : List α, a ∈ dedupList xs ↔ a ∈ xs
  | [] => by simp [dedupList]
  | x :: xs => by
    simp only [dedupList]
    by_cases hx : x ∈ xs
    · rw [if_pos hx, mem_dedupList a xs]
      constructor
      · intro h; exact List.mem_cons_of_mem x h
      · intro h
        cases List.mem_cons.mp h with
        | inl heq => rw [heq]; exact hx
        | inr hmem => exact hmem
    · rw [if_neg hx]
      simp [mem_dedupList a xs]

private lemma nodup_dedupList {α : Type} [DecidableEq α] :
    ∀ xs : List α, (dedupList xs).Nodup
  | [] => List.nodup_nil
  | x :: xs => by
    simp only [dedupList]
    by_cases hx : x ∈ xs
    · rw [if_pos hx]; exact nodup_dedupList xs
    · rw [if_neg hx]
      exact List.nodup_cons.mpr ⟨fun h => hx ((mem_dedupList x xs).mp h), nodup_dedupList xs⟩

private lemma nodup_filter {α : Type} (p : α → Bool) :
    ∀ xs : List α, xs.Nodup → (xs.filter p).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
    have hnx : x ∉ xs := (List.nodup_cons.mp hnd).1
    have hnd' : xs.Nodup := (List.nodup_cons.mp hnd).2
    simp only [List.filter_cons]
    split
    · exact List.nodup_cons.mpr ⟨fun h => hnx (List.mem_filter.mp h).1, nodup_filter p xs hnd'⟩
    · exact nodup_filter p xs hnd'

private def evalHom {k : Type} [Field k] [DecidableEq k] {R : Type} [CommRing R]
    (χ : k → R) : GroupRingZ k → R
  | [] => 0
  | p :: L => (if p.1 = 0 then 0 else intToR p.2 * χ p.1) + evalHom χ L

private lemma evalHom_eq_sum_nodup {k : Type} [Field k] [DecidableEq k] {R : Type} [CommRing R]
    (χ : k → R) (S : List k) (hnd : S.Nodup) :
    ∀ (L : GroupRingZ k),
      (∀ p ∈ L, p.1 ≠ 0 → p.1 ∈ S) →
      evalHom χ L = listSumR (S.map (fun x => intToR (GroupRingZ.coeff L x) * χ x))
  | [], _ => by
    simp only [evalHom]
    symm
    calc listSumR (S.map (fun x => intToR (GroupRingZ.coeff ([] : GroupRingZ k) x) * χ x))
        = listSumR (S.map (fun _ => (0 : R))) :=
          listSumR_map_congr (fun x _ => by simp [grCoeff_nil, intToR_zero])
      _ = 0 := listSumR_map_zero S
  | p :: L, hsub => by
    have hsub' : ∀ q ∈ L, q.1 ≠ 0 → q.1 ∈ S := fun q hq => hsub q (List.mem_cons_of_mem p hq)
    have ih := evalHom_eq_sum_nodup χ S hnd L hsub'
    simp only [evalHom, ih]
    by_cases hp0 : p.1 = 0
    · rw [if_pos hp0, zero_add]
      refine listSumR_map_congr (fun x _ => ?_)
      rw [grCoeff_cons, hp0]
      by_cases hx : x = 0
      · simp [hx]
      · have hne : (0 : k) ≠ x := Ne.symm hx
        simp [hx, hne]
    · rw [if_neg hp0]
      have hpS : p.1 ∈ S := hsub p (List.mem_cons_self ..) hp0
      have hpoint : ∀ x ∈ S,
          intToR (GroupRingZ.coeff (p :: L) x) * χ x =
          (if p.1 = x then intToR p.2 * χ p.1 else 0) + intToR (GroupRingZ.coeff L x) * χ x := by
        intro x _
        rw [grCoeff_cons, intToR_add, add_mul]
        congr 1
        by_cases hx : x = 0
        · subst hx
          rw [if_pos rfl, if_neg hp0, intToR_zero, zero_mul]
        · rw [if_neg hx]
          by_cases hpx : p.1 = x
          · subst hpx; rw [if_pos rfl, if_pos rfl]
          · rw [if_neg hpx, if_neg hpx, intToR_zero, zero_mul]
      rw [listSumR_map_congr hpoint, listSumR_map_add, listSumR_map_ite_eq p.1 (intToR p.2 * χ p.1) S hnd, if_pos hpS]

private lemma evalHom_congr {k : Type} [Field k] [DecidableEq k] {R : Type} [CommRing R]
    (χ : k → R) {L₁ L₂ : GroupRingZ k} (heq : GroupRingZ.Eq L₁ L₂) :
    evalHom χ L₁ = evalHom χ L₂ := by
  let S : List k := dedupList ((L₁ ++ L₂).map Prod.fst)
  have hnd : S.Nodup := nodup_dedupList _
  have hsub₁ : ∀ p ∈ L₁, p.1 ≠ 0 → p.1 ∈ S := fun p hp _ =>
    (mem_dedupList p.1 _).mpr (List.mem_map.mpr ⟨p, List.mem_append_left L₂ hp, rfl⟩)
  have hsub₂ : ∀ p ∈ L₂, p.1 ≠ 0 → p.1 ∈ S := fun p hp _ =>
    (mem_dedupList p.1 _).mpr (List.mem_map.mpr ⟨p, List.mem_append_right L₁ hp, rfl⟩)
  rw [evalHom_eq_sum_nodup χ S hnd L₁ hsub₁, evalHom_eq_sum_nodup χ S hnd L₂ hsub₂]
  exact listSumR_map_congr (fun x _ => by rw [heq x])

private lemma evalHom_append {k : Type} [Field k] [DecidableEq k] {R : Type} [CommRing R]
    (χ : k → R) (L₁ L₂ : GroupRingZ k) :
    evalHom χ (L₁ ++ L₂) = evalHom χ L₁ + evalHom χ L₂ := by
  induction L₁ with
  | nil => simp [evalHom]
  | cons p L₁ ih => simp [evalHom, ih, add_assoc]

private lemma evalHom_neg {k : Type} [Field k] [DecidableEq k] {R : Type} [CommRing R]
    (χ : k → R) (L : GroupRingZ k) :
    evalHom χ (GroupRingZ.neg L) = -(evalHom χ L) := by
  induction L with
  | nil => simp [GroupRingZ.neg, evalHom]
  | cons p L ih =>
    simp only [GroupRingZ.neg, List.map_cons, evalHom] at ih ⊢
    rw [ih]
    by_cases hp : p.1 = 0
    · simp [hp]
    · rw [if_neg hp, if_neg hp, intToR_neg, neg_mul]
      rw [← neg_add_rev, add_comm]

private lemma evalHom_mul_term {k : Type} [Field k] [DecidableEq k] {R : Type} [CommRing R]
    (χ : k → R) (hmul : ∀ a b : k, a ≠ 0 → b ≠ 0 → χ (a * b) = χ a * χ b)
    (p : k × Int) (L₂ : GroupRingZ k) :
    evalHom χ (L₂.map (fun q => (p.1 * q.1, p.2 * q.2))) =
      (if p.1 = 0 then 0 else intToR p.2 * χ p.1) * evalHom χ L₂ := by
  induction L₂ with
  | nil => simp [evalHom]
  | cons q L₂ ih =>
    simp only [List.map_cons, evalHom, ih, mul_add]
    congr 1
    by_cases hp : p.1 = 0
    · simp [hp]
    · by_cases hq : q.1 = 0
      · simp [hp, hq]
      · have hpq : p.1 * q.1 ≠ 0 := by
          intro h
          apply hq
          calc q.1 = 1 * q.1 := (one_mul _).symm
            _ = (p.1⁻¹ * p.1) * q.1 := by rw [inv_mul_cancel_k hp]
            _ = p.1⁻¹ * (p.1 * q.1) := mul_assoc _ _ _
            _ = p.1⁻¹ * 0 := by rw [h]
            _ = 0 := mul_zero _
        rw [if_neg hp, if_neg hq, if_neg hpq, intToR_mul, hmul p.1 q.1 hp hq]
        calc intToR p.2 * intToR q.2 * (χ p.1 * χ q.1)
            = intToR p.2 * (intToR q.2 * (χ p.1 * χ q.1)) := mul_assoc _ _ _
          _ = intToR p.2 * (χ p.1 * (intToR q.2 * χ q.1)) := by
              congr 1; rw [← mul_assoc, mul_comm (intToR q.2) (χ p.1), mul_assoc]
          _ = (intToR p.2 * χ p.1) * (intToR q.2 * χ q.1) := (mul_assoc _ _ _).symm

private lemma isGRHom_evalHom {k : Type} [Field k] [DecidableEq k] {R : Type} [CommRing R]
    (χ : k → R) (h1 : χ 1 = 1) (hmul : ∀ a b : k, a ≠ 0 → b ≠ 0 → χ (a * b) = χ a * χ b) :
    IsGRHom (evalHom χ) := by
  refine ⟨fun _ _ h => evalHom_congr χ h, rfl, ?_, fun x y => evalHom_append χ x y,
    fun x => evalHom_neg χ x, ?_⟩
  · simp [GroupRingZ.one, evalHom, if_neg (one_ne_zero_k (k := k)), intToR_one, h1]
  · intro L₁ L₂
    induction L₁ with
    | nil => simp [GroupRingZ.mul, evalHom]
    | cons p L₁ ih =>
      simp only [GroupRingZ.mul, List.flatMap_cons, evalHom_append, evalHom] at ih ⊢
      rw [evalHom_mul_term χ hmul p L₂, ih, add_mul]

private lemma evalHom_diagClass {k : Type} [Field k] [DecidableEq k] {R : Type} [CommRing R]
    (χ : k → R) : ∀ {n : Nat} (d : Fin n → k),
      (∀ i, d i ≠ 0) →
      evalHom χ (diagClass d) = finSumR (fun i => χ (d i))
  | 0, _, _ => rfl
  | _ + 1, d, hd => by
    simp only [diagClass, GroupRingZ.add, evalHom_append, finSumR,
      evalHom_diagClass χ (fun i => d i.succ) (fun i => hd i.succ)]
    simp [GroupRingZ.single, evalHom, if_neg (hd 0), intToR_one]

private lemma diagCount_ge_one_of_eq {k : Type} [DecidableEq k] :
    ∀ {n : Nat} (d : Fin n → k) (i : Fin n), 1 ≤ diagCount d (d i)
  | 0, _, i => i.elim0
  | _ + 1, d, i => by
    refine Fin.cases ?_ ?_ i
    · simp only [diagCount, ↓reduceIte]; omega
    · intro i'
      simp only [diagCount]
      have h := diagCount_ge_one_of_eq (fun j => d j.succ) i'
      omega

private def glPow {k : Type} [Field k] {n : Nat} (M : GLMat k n) : Nat → GLMat k n
  | 0 => glOne n
  | m + 1 => glMul M (glPow M m)

private lemma glPow_val {k : Type} [Field k] {n : Nat} (M : GLMat k n) :
    ∀ m : Nat, (glPow M m).val = matPow M.val m
  | 0 => rfl
  | m + 1 => by simp [glPow, glMul, matPow, glPow_val M m]

private lemma hasKerDim_gl {k : Type} [Field k] {n : Nat} (M : GLMat k n) :
    HasKerDim M.val 0 := by
  refine ⟨[], rfl, fun c _ j => j.elim0, fun j => j.elim0, ?_⟩
  intro v hv
  refine ⟨fun j => j.elim0, ?_⟩
  have h1 := congrArg (matVec M.inv) hv
  rw [← matVec_mul, M.inv_mul, matVec_one, matVec_zero] at h1
  funext i
  rw [h1]
  rfl

private lemma upperTri_gl_diag_ne_zero {k : Type} [Field k] [DecidableEq k] {n : Nat}
    (T : GLMat k n) (hT : IsUpperTri T.val) (i : Fin n) : T.val i i ≠ 0 := by
  intro h0
  have hge : 1 ≤ diagCount (fun j => T.val j j) 0 := by
    rw [← h0]; exact diagCount_ge_one_of_eq (fun j => T.val j j) i
  have hker1 : HasKerDim (matPow T.val n) (diagCount (fun j => T.val j j) 0) := by
    have hsub : matSub T.val (matSmul 0 (matOne n)) = T.val := by
      funext a b; simp [matSub, matSmul, sub_zero_k]
    have h := hasKerDim_upperTri T.val hT 0
    rw [hsub] at h
    exact h
  have hker0 : HasKerDim (matPow T.val n) 0 := by
    rw [← glPow_val T n]
    exact hasKerDim_gl (glPow T n)
  have heq := hasKerDim_unique hker1 hker0
  omega

private lemma isUpperTri_blockUpper {k : Type} [Field k] {m n : Nat}
    {A : Mat k m} {C : Fin m → Fin n → k} {B : Mat k n}
    (hA : IsUpperTri A) (hB : IsUpperTri B) :
    IsUpperTri (matBlockUpper A C B) := by
  intro i j hij
  simp only [matBlockUpper]
  split
  · rename_i hi
    split
    · rename_i hj
      exact hA ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij
    · omega
  · rename_i hi
    split
    · rfl
    · rename_i hj
      exact hB ⟨i.val - m, by omega⟩ ⟨j.val - m, by omega⟩ (by dsimp; omega)

private lemma diagCount_blockUpper {k : Type} [Field k] [DecidableEq k] :
    ∀ {m n : Nat} (A : Mat k m) (C : Fin m → Fin n → k) (B : Mat k n) (lam : k),
      diagCount (fun i => matBlockUpper A C B i i) lam =
      diagCount (fun i => A i i) lam + diagCount (fun j => B j j) lam := by
  intro m n A C B lam
  induction m with
  | zero =>
    have hstep : ∀ {n₁ n₂ : Nat} (heq : n₁ = n₂) (d₁ : Fin n₁ → k) (d₂ : Fin n₂ → k),
        (∀ i : Fin n₁, d₁ i = d₂ ⟨i.val, heq ▸ i.isLt⟩) → diagCount d₁ lam = diagCount d₂ lam := by
      intro n₁ n₂ heq; subst heq; intro d₁ d₂ h; rw [funext h]
    simp only [diagCount, Nat.zero_add]
    exact hstep (Nat.zero_add n) _ _ (fun i => by simp [matBlockUpper])
  | succ m ih =>
    have hlen : (m + 1) + n = (m + n) + 1 := by omega
    have hshift : ∀ {a b : Nat} (heq : a = b) (d₁ : Fin a → k) (d₂ : Fin b → k),
        (∀ i : Fin a, d₁ i = d₂ ⟨i.val, heq ▸ i.isLt⟩) → diagCount d₁ lam = diagCount d₂ lam := by
      intro a b heq; subst heq; intro d₁ d₂ h; rw [funext h]
    let A' : Mat k m := fun i j => A i.succ j.succ
    let C' : Fin m → Fin n → k := fun i j => C i.succ j
    have hcast := hshift hlen (fun i => matBlockUpper A C B i i)
      (Fin.cases (A 0 0) (fun i => matBlockUpper A' C' B i i)) (fun i => by
        by_cases hi0 : i.val = 0
        · have hi' : (⟨i.val, hlen ▸ i.isLt⟩ : Fin ((m + n) + 1)) = 0 := Fin.ext hi0
          rw [hi', Fin.cases_zero]
          simp only [matBlockUpper, hi0, Nat.zero_lt_succ, dite_true]
          rfl
        · have hi' : (⟨i.val, hlen ▸ i.isLt⟩ : Fin ((m + n) + 1)) =
              Fin.succ ⟨i.val - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hi', Fin.cases_succ]
          simp only [matBlockUpper, A', C']
          by_cases him : i.val < m + 1
          · have him' : i.val - 1 < m := by omega
            simp only [him, him', dite_true]
            have hfin : (⟨i.val, him⟩ : Fin (m + 1)) = Fin.succ ⟨i.val - 1, him'⟩ := Fin.ext (by dsimp; omega)
            rw [hfin]
          · have him' : ¬ (i.val - 1 < m) := by omega
            simp only [him, him', dite_false]
            have hfin : (⟨i.val - (m + 1), by omega⟩ : Fin n) = ⟨i.val - 1 - m, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hfin])
    rw [hcast]
    change (if A 0 0 = lam then 1 else 0) + diagCount (fun i => matBlockUpper A' C' B i i) lam =
      (if A 0 0 = lam then 1 else 0) + diagCount (fun i => A i.succ i.succ) lam + diagCount (fun j => B j j) lam
    rw [ih A' C']
    dsimp only [A']
    omega

private lemma grCoeff_mul_single {k : Type} [Field k] [DecidableEq k]
    (c : k) (L : GroupRingZ k) (x : k) :
    GroupRingZ.coeff (GroupRingZ.mul (GroupRingZ.single c) L) x =
      if c = 0 then 0 else GroupRingZ.coeff L (c⁻¹ * x) := by
  simp only [GroupRingZ.mul, GroupRingZ.single, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  induction L with
  | nil => simp [grCoeff_nil]
  | cons p L ih =>
    simp only [List.map_cons, grCoeff_cons]
    rw [ih]
    by_cases hc : c = 0
    · subst hc
      simp only [zero_mul, ↓reduceIte]
      by_cases hx : x = 0
      · simp [hx]
      · simp [hx, Ne.symm hx]
    · rw [if_neg hc, if_neg hc]
      by_cases hx : x = 0
      · subst hx; simp [mul_zero]
      · have hcx : c⁻¹ * x ≠ 0 := by
          intro h
          apply hx
          calc x = 1 * x := (one_mul _).symm
            _ = (c * c⁻¹) * x := by rw [mul_inv_cancel₀ hc]
            _ = c * (c⁻¹ * x) := mul_assoc _ _ _
            _ = c * 0 := by rw [h]
            _ = 0 := mul_zero _
        rw [if_neg hx, if_neg hcx, Int.one_mul]
        have hiff : c * p.1 = x ↔ p.1 = c⁻¹ * x := by
          constructor
          · intro h
            calc p.1 = 1 * p.1 := (one_mul _).symm
              _ = (c⁻¹ * c) * p.1 := by rw [inv_mul_cancel_k hc]
              _ = c⁻¹ * (c * p.1) := mul_assoc _ _ _
              _ = c⁻¹ * x := by rw [h]
          · intro h
            calc c * p.1 = c * (c⁻¹ * x) := by rw [h]
              _ = (c * c⁻¹) * x := (mul_assoc _ _ _).symm
              _ = 1 * x := by rw [mul_inv_cancel₀ hc]
              _ = x := one_mul _
        by_cases hp : p.1 = c⁻¹ * x
        · rw [if_pos (hiff.mpr hp), if_pos hp]
        · rw [if_neg (fun h => hp (hiff.mp h)), if_neg hp]

private lemma grCoeff_mul_add_left {k : Type} [Field k] [DecidableEq k]
    (L₁ L₂ L₃ : GroupRingZ k) (x : k) :
    GroupRingZ.coeff (GroupRingZ.mul (GroupRingZ.add L₁ L₂) L₃) x =
      GroupRingZ.coeff (GroupRingZ.mul L₁ L₃) x + GroupRingZ.coeff (GroupRingZ.mul L₂ L₃) x := by
  simp only [GroupRingZ.mul, GroupRingZ.add, List.flatMap_append, grCoeff_append]

private lemma diagCount_kron {k : Type} [Field k] [DecidableEq k] :
    ∀ {m n : Nat} (A : Mat k m) (B : Mat k n) (x : k),
      GroupRingZ.coeff (diagClass (fun i => matKron A B i i)) x =
      GroupRingZ.coeff (GroupRingZ.mul (diagClass (fun i => A i i)) (diagClass (fun j => B j j))) x := by
  intro m n A B x
  induction m with
  | zero =>
    have h0 : (0 : Nat) * n = 0 := Nat.zero_mul n
    have hcast : ∀ {a : Nat} (heq : a = 0) (d : Fin a → k),
        GroupRingZ.coeff (diagClass d) x = 0 := by
      intro a heq; subst heq; intro _; simp [diagClass, GroupRingZ.zero, grCoeff_nil]
    rw [hcast h0]
    simp [diagClass, GroupRingZ.zero, GroupRingZ.mul, grCoeff_nil]
  | succ m ih =>
    let A' : Mat k m := fun i j => A i.succ j.succ
    have hlen : (m + 1) * n = n + m * n := by rw [Nat.succ_mul, Nat.add_comm]
    have hdiag_split : GroupRingZ.coeff (diagClass (fun i => matKron A B i i)) x =
        GroupRingZ.coeff (diagClass (fun j : Fin n => A 0 0 * B j j)) x +
        GroupRingZ.coeff (diagClass (fun i : Fin (m * n) => matKron A' B i i)) x := by
      rw [grCoeff_diagClass, grCoeff_diagClass, grCoeff_diagClass]
      by_cases hx : x = 0
      · simp [hx]
      · rw [if_neg hx, if_neg hx, if_neg hx, ← Int.natCast_add]
        congr 1
        have hcount_split : ∀ {a b : Nat} (f : Fin (a + b) → k),
            diagCount f x =
            diagCount (fun j : Fin a => f ⟨j.val, by omega⟩) x +
            diagCount (fun i : Fin b => f ⟨a + i.val, by omega⟩) x := by
          intro a b f
          induction a with
          | zero =>
            simp only [diagCount, Nat.zero_add]
            have hstep : ∀ {n₁ n₂ : Nat} (heq : n₁ = n₂) (d₁ : Fin n₁ → k) (d₂ : Fin n₂ → k),
                (∀ i : Fin n₁, d₁ i = d₂ ⟨i.val, heq ▸ i.isLt⟩) → diagCount d₁ x = diagCount d₂ x := by
              intro n₁ n₂ heq; subst heq; intro d₁ d₂ h; rw [funext h]
            exact hstep (Nat.zero_add b) _ _ (fun i => by congr 1)
          | succ a iha =>
            have hsh : (a + 1) + b = (a + b) + 1 := by omega
            have hstep : ∀ {n₁ n₂ : Nat} (heq : n₁ = n₂) (d₁ : Fin n₁ → k) (d₂ : Fin n₂ → k),
                (∀ i : Fin n₁, d₁ i = d₂ ⟨i.val, heq ▸ i.isLt⟩) → diagCount d₁ x = diagCount d₂ x := by
              intro n₁ n₂ heq; subst heq; intro d₁ d₂ h; rw [funext h]
            rw [hstep hsh f (Fin.cases (f ⟨0, by omega⟩) (fun i => f ⟨i.val + 1, by omega⟩)) (fun i => by
              by_cases hi0 : i.val = 0
              · have h1 : (⟨i.val, hsh ▸ i.isLt⟩ : Fin ((a + b) + 1)) = 0 := Fin.ext hi0
                rw [h1, Fin.cases_zero]; congr 1; exact Fin.ext hi0
              · have h1 : (⟨i.val, hsh ▸ i.isLt⟩ : Fin ((a + b) + 1)) = Fin.succ ⟨i.val - 1, by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                rw [h1, Fin.cases_succ]; congr 1; exact Fin.ext (by dsimp; omega))]
            simp only [diagCount, Fin.cases_zero, Fin.cases_succ]
            rw [iha (fun i => f ⟨i.val + 1, by omega⟩)]
            have heq1 : (fun j : Fin a => f ⟨j.val + 1, by omega⟩) =
                (fun j : Fin a => f ⟨j.succ.val, by omega⟩) := rfl
            have heq2 : (fun i : Fin b => f ⟨(a + i.val) + 1, by omega⟩) =
                (fun i : Fin b => f ⟨(a + 1) + i.val, by omega⟩) := by
              funext i; congr 1; exact Fin.ext (by dsimp; omega)
            rw [heq1, heq2]; simp only [Fin.val_zero]; by_cases h0 : f ⟨0, by omega⟩ = x <;> simp [h0, Nat.add_assoc]
        have hstep : ∀ {n₁ n₂ : Nat} (heq : n₁ = n₂) (d₁ : Fin n₁ → k) (d₂ : Fin n₂ → k),
            (∀ i : Fin n₁, d₁ i = d₂ ⟨i.val, heq ▸ i.isLt⟩) → diagCount d₁ x = diagCount d₂ x := by
          intro n₁ n₂ heq; subst heq; intro d₁ d₂ h; rw [funext h]
        rw [hstep hlen (fun i => matKron A B i i)
          (fun i : Fin (n + m * n) => matKron A B ⟨i.val, hlen.symm ▸ i.isLt⟩ ⟨i.val, hlen.symm ▸ i.isLt⟩)
          (fun _ => rfl)]
        rw [hcount_split]
        congr 1
        · refine congrArg (fun d => diagCount d x) (funext (fun j => ?_))
          have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
          simp only [matKron, dif_pos hn, Nat.div_eq_of_lt j.isLt, Nat.mod_eq_of_lt j.isLt]
          rfl
        · refine congrArg (fun d => diagCount d x) (funext (fun i => ?_))
          by_cases hn : 0 < n
          · simp only [matKron, dif_pos hn, A']
            have hdiv : (n + i.val) / n = i.val / n + 1 := by
              rw [Nat.add_comm, Nat.add_div_right _ hn]
            have hmod : (n + i.val) % n = i.val % n := by
              rw [Nat.add_comm, Nat.add_mod_right]
            have hlt1 : (n + i.val) / n < m + 1 := by
              rw [hdiv]; exact Nat.succ_lt_succ (Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq i.isLt (Nat.mul_comm m n)))
            have heqA : (⟨(n + i.val) / n, hlt1⟩ : Fin (m + 1)) = Fin.succ ⟨i.val / n,
                Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq i.isLt (Nat.mul_comm m n))⟩ := Fin.ext hdiv
            have heqB : (⟨(n + i.val) % n, Nat.mod_lt (n + i.val) hn⟩ : Fin n) = ⟨i.val % n, Nat.mod_lt i.val hn⟩ := Fin.ext hmod
            rw [heqA, heqB]
          · simp [matKron, hn]
    rw [hdiag_split, ih A']
    simp only [diagClass, grCoeff_mul_add_left]
    congr 1
    rw [grCoeff_mul_single]
    have hmul_row : ∀ {r : Nat} (c : k) (d : Fin r → k),
        GroupRingZ.coeff (diagClass (fun j => c * d j)) x =
        if c = 0 then 0 else GroupRingZ.coeff (diagClass d) (c⁻¹ * x) := by
      intro r c d
      induction r with
      | zero => simp [diagClass, GroupRingZ.zero, grCoeff_nil]
      | succ r ihr =>
        simp only [diagClass, GroupRingZ.add, grCoeff_append, ihr (fun j => d j.succ)]
        by_cases hc : c = 0
        · subst hc
          simp only [zero_mul, ↓reduceIte, grCoeff_single]
          by_cases hx : x = 0
          · simp [hx]
          · simp [hx, Ne.symm hx]
        · rw [if_neg hc, if_neg hc]
          congr 1
          rw [grCoeff_single, grCoeff_single]
          by_cases hx : x = 0
          · subst hx; simp [mul_zero]
          · have hcx : c⁻¹ * x ≠ 0 := by
              intro h; apply hx
              calc x = (c * c⁻¹) * x := by rw [mul_inv_cancel₀ hc, one_mul]
                _ = c * (c⁻¹ * x) := mul_assoc _ _ _
                _ = 0 := by rw [h, mul_zero]
            rw [if_neg hx, if_neg hcx]
            have hiff : c * d 0 = x ↔ d 0 = c⁻¹ * x := by
              constructor
              · intro h
                calc d 0 = (c⁻¹ * c) * d 0 := by rw [inv_mul_cancel_k hc, one_mul]
                  _ = c⁻¹ * (c * d 0) := mul_assoc _ _ _
                  _ = c⁻¹ * x := by rw [h]
              · intro h
                calc c * d 0 = c * (c⁻¹ * x) := by rw [h]
                  _ = (c * c⁻¹) * x := (mul_assoc _ _ _).symm
                  _ = x := by rw [mul_inv_cancel₀ hc, one_mul]
            by_cases hd0 : d 0 = c⁻¹ * x
            · rw [if_pos (hiff.mpr hd0), if_pos hd0]
            · rw [if_neg (fun h => hd0 (hiff.mp h)), if_neg hd0]
    exact hmul_row (A 0 0) (fun j => B j j)

private lemma upperTri_gl_split_last {k : Type} [Field k] [DecidableEq k] {n : Nat}
    (T : GLMat k (n + 1)) (hT : IsUpperTri T.val) :
    ∃ (T' : GLMat k n) (C : Fin n → Fin 1 → k) (T₁ : GLMat k 1),
      IsUpperTri T'.val ∧
      T₁.val 0 0 = T.val (Fin.last n) (Fin.last n) ∧
      (∀ i : Fin n, T'.val i i = T.val i.castSucc i.castSucc) ∧
      T.val = matBlockUpper T'.val C T₁.val := by
  have hdn : T.val (Fin.last n) (Fin.last n) ≠ 0 := upperTri_gl_diag_ne_zero T hT (Fin.last n)
  have hfinSum_last : ∀ (f : Fin (n + 1) → k),
      finSum f = finSum (fun i : Fin n => f i.castSucc) + f (Fin.last n) := by
    intro f
    clear hdn hT T
    induction n with
    | zero => simp [finSum]
    | succ r ihr =>
      change f 0 + finSum (fun i => f i.succ) = (f 0 + finSum (fun i : Fin r => f i.succ.castSucc)) + f (Fin.last (r + 1))
      rw [ihr (fun i => f i.succ), add_assoc]
      rfl
  have hinv_row_last : ∀ j : Fin n, T.inv (Fin.last n) j.castSucc = 0 := by
    intro j
    have h0 := congrFun (congrFun T.mul_inv (Fin.last n)) j.castSucc
    simp only [matMul, matOne] at h0
    rw [if_neg (fun h => by have := congrArg Fin.val h; simp at this; omega)] at h0
    rw [hfinSum_last] at h0
    have hhead : finSum (fun t : Fin n => T.val (Fin.last n) t.castSucc * T.inv t.castSucc j.castSucc) = 0 :=
      (finSum_congr (fun t => by rw [hT (Fin.last n) t.castSucc (by simp), zero_mul])).trans (finSum_zero n)
    rw [hhead, zero_add] at h0
    calc T.inv (Fin.last n) j.castSucc
        = (T.val (Fin.last n) (Fin.last n))⁻¹ * (T.val (Fin.last n) (Fin.last n) * T.inv (Fin.last n) j.castSucc) := by
          rw [← mul_assoc, inv_mul_cancel_k hdn, one_mul]
      _ = (T.val (Fin.last n) (Fin.last n))⁻¹ * 0 := by rw [h0]
      _ = 0 := mul_zero _
  let T₁ : GLMat k 1 := glScalar (T.val (Fin.last n) (Fin.last n)) hdn
  let C : Fin n → Fin 1 → k := fun i _ => T.val i.castSucc (Fin.last n)
  let Aval : Mat k n := fun i j => T.val i.castSucc j.castSucc
  let Ainv : Mat k n := fun i j => T.inv i.castSucc j.castSucc
  have hAmul : matMul Aval Ainv = matOne n := by
    funext i j
    have h := congrFun (congrFun T.mul_inv i.castSucc) j.castSucc
    simp only [matMul, matOne] at h ⊢
    rw [hfinSum_last] at h
    rw [hinv_row_last j, mul_zero, add_zero] at h
    rw [h]
    by_cases hij : i = j
    · subst hij; simp
    · rw [if_neg hij, if_neg (fun h' => hij (Fin.ext (by have := congrArg Fin.val h'; simpa using this)))]
  have hAinv : matMul Ainv Aval = matOne n := by
    funext i j
    have h := congrFun (congrFun T.inv_mul i.castSucc) j.castSucc
    simp only [matMul, matOne] at h ⊢
    rw [hfinSum_last] at h
    rw [hT (Fin.last n) j.castSucc (by simp), mul_zero, add_zero] at h
    rw [h]
    by_cases hij : i = j
    · subst hij; simp
    · rw [if_neg hij, if_neg (fun h' => hij (Fin.ext (by have := congrArg Fin.val h'; simpa using this)))]
  let T' : GLMat k n := ⟨Aval, Ainv, hAmul, hAinv⟩
  refine ⟨T', C, T₁, fun i j hij => hT i.castSucc j.castSucc hij, rfl, fun _ => rfl, ?_⟩
  funext i j
  simp only [matBlockUpper]
  by_cases hi : i.val < n
  · rw [dif_pos hi]
    by_cases hj : j.val < n
    · rw [dif_pos hj]
      simp only [T', Aval]
      congr 1
    · rw [dif_neg hj]
      have hjl : j = Fin.last n := Fin.ext (by simp; omega)
      have hic : i = (⟨i.val, hi⟩ : Fin n).castSucc := Fin.ext rfl
      simp only [C, hjl, ← hic]
  · rw [dif_neg hi]
    have hil : i = Fin.last n := Fin.ext (by simp; omega)
    by_cases hj : j.val < n
    · rw [if_pos hj, hil]
      exact hT (Fin.last n) j (by simp; omega)
    · rw [if_neg hj]
      have hjl : j = Fin.last n := Fin.ext (by simp; omega)
      simp only [T₁, glScalar, hil, hjl]

private noncomputable def clsOf {k : Type} [Field k] [DecidableEq k]
    (hk : IsAlgClosedField k) {n : Nat} (M : GLMat k n) : GroupRingZ k :=
  let T := Classical.choose (exists_upperTri_conj hk M)
  diagClass (fun i => T.val i i)

private lemma clsOf_eq_of_upperTri {k : Type} [Field k] [DecidableEq k]
    (hk : IsAlgClosedField k) {n : Nat} (M T P : GLMat k n)
    (hT : IsUpperTri T.val) (hconj : matMul P.val T.val = matMul M.val P.val) :
    GroupRingZ.Eq (clsOf hk M) (diagClass (fun i => T.val i i)) := by
  let hspec := Classical.choose_spec (exists_upperTri_conj hk M)
  let T₀ := Classical.choose (exists_upperTri_conj hk M)
  obtain ⟨P₀, hT₀, hconj₀⟩ := hspec
  let Q : GLMat k n := glMul (glInv P) P₀
  have hQT : matMul Q.val T₀.val = matMul T.val Q.val := by
    simp only [Q, glMul, glInv]
    calc matMul (matMul P.inv P₀.val) T₀.val
        = matMul P.inv (matMul P₀.val T₀.val) := matMul_assoc _ _ _
      _ = matMul P.inv (matMul M.val P₀.val) := by rw [hconj₀]
      _ = matMul (matMul P.inv M.val) P₀.val := (matMul_assoc _ _ _).symm
      _ = matMul (matMul T.val P.inv) P₀.val := by
          have h1 : matMul P.inv M.val = matMul T.val P.inv := by
            calc matMul P.inv M.val
                = matMul (matMul P.inv M.val) (matMul P.val P.inv) := by
                    rw [P.mul_inv, matMul_one_right]
              _ = matMul P.inv (matMul (matMul M.val P.val) P.inv) := by
                    rw [matMul_assoc, ← matMul_assoc M.val P.val P.inv]
              _ = matMul P.inv (matMul (matMul P.val T.val) P.inv) := by rw [← hconj]
              _ = matMul (matMul (matMul P.inv P.val) T.val) P.inv := by
                    rw [← matMul_assoc, ← matMul_assoc]
              _ = matMul T.val P.inv := by rw [P.inv_mul, matMul_one_left]
          rw [h1]
      _ = matMul T.val (matMul P.inv P₀.val) := matMul_assoc _ _ _
  intro x
  simp only [clsOf]
  rw [grCoeff_diagClass, grCoeff_diagClass]
  by_cases hx : x = 0
  · simp [hx]
  · rw [if_neg hx, if_neg hx]
    exact congrArg Int.ofNat (upperTri_conj_diagCount_eq hT₀ hT Q hQT x)

private lemma clsOf_isGRTraceInvariant {k : Type} [Field k] [DecidableEq k]
    (hk : IsAlgClosedField k) : IsGRTraceInvariant (fun {n} => clsOf hk (n := n)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Conjugacy invariance
    intro n B A M hM
    obtain ⟨T, P, hT, hconj⟩ := exists_upperTri_conj hk A
    have hconjM : matMul (glMul (glInv B) P).val T.val = matMul M.val (glMul (glInv B) P).val := by
      simp only [glMul, glInv]
      rw [hM]
      calc matMul (matMul B.inv P.val) T.val
          = matMul B.inv (matMul P.val T.val) := matMul_assoc _ _ _
        _ = matMul B.inv (matMul A.val P.val) := by rw [hconj]
        _ = matMul B.inv (matMul A.val (matMul (matMul B.val B.inv) P.val)) := by
              rw [B.mul_inv, matMul_one_left]
        _ = matMul (matMul B.inv (matMul A.val B.val)) (matMul B.inv P.val) := by
              rw [matMul_assoc B.val B.inv P.val, ← matMul_assoc A.val B.val, ← matMul_assoc B.inv]
    exact grEq_trans (clsOf_eq_of_upperTri hk M T (glMul (glInv B) P) hT hconjM)
      (grEq_symm (clsOf_eq_of_upperTri hk A T P hT hconj))
  · -- Block-upper-triangular additivity
    intro m n A C B M hM
    obtain ⟨T_A, P_A, hTA, hconjA⟩ := exists_upperTri_conj hk A
    obtain ⟨T_B, P_B, hTB, hconjB⟩ := exists_upperTri_conj hk B
    let C' : Fin m → Fin n → k := fun i j =>
      finSum (fun r => P_A.inv i r * finSum (fun s => C r s * P_B.val s j))
    let T_M : GLMat k (m + n) := glBlockUpper T_A C' T_B
    let P_M : GLMat k (m + n) := glBlockDiag P_A P_B
    have hTM : IsUpperTri T_M.val := isUpperTri_blockUpper hTA hTB
    have hconjM : matMul P_M.val T_M.val = matMul M.val P_M.val := by
      rw [hM]
      simp only [P_M, T_M, glBlockDiag, glBlockUpper]
      rw [matMul_blockUpper_gen, matMul_blockUpper_gen, hconjA, hconjB]
      congr 1
      funext i j
      have hzero : finSum (fun t : Fin n => (0 : k) * T_B.val t j) = 0 :=
        (finSum_congr (fun _ => zero_mul _)).trans (finSum_zero n)
      have hzero2 : finSum (fun t : Fin m => A.val i t * (0 : k)) = 0 :=
        (finSum_congr (fun _ => mul_zero _)).trans (finSum_zero m)
      rw [hzero, add_zero, hzero2, zero_add]
      calc finSum (fun t : Fin m => P_A.val i t * C' t j)
          = finSum (fun t : Fin m => finSum (fun r : Fin m =>
              P_A.val i t * (P_A.inv t r * finSum (fun s : Fin n => C r s * P_B.val s j)))) :=
            finSum_congr (fun t => (finSum_mul_left _ _).symm)
        _ = finSum (fun r : Fin m => finSum (fun t : Fin m =>
              P_A.val i t * (P_A.inv t r * finSum (fun s : Fin n => C r s * P_B.val s j)))) :=
            finSum_comm _
        _ = finSum (fun r : Fin m => matMul P_A.val P_A.inv i r * finSum (fun s : Fin n => C r s * P_B.val s j)) :=
            finSum_congr (fun r => by
              calc finSum (fun t : Fin m => P_A.val i t * (P_A.inv t r * finSum (fun s : Fin n => C r s * P_B.val s j)))
                  = finSum (fun t : Fin m => (P_A.val i t * P_A.inv t r) * finSum (fun s : Fin n => C r s * P_B.val s j)) :=
                    finSum_congr (fun _ => (mul_assoc _ _ _).symm)
                _ = matMul P_A.val P_A.inv i r * finSum (fun s : Fin n => C r s * P_B.val s j) :=
                    finSum_mul_right _ _)
        _ = finSum (fun r : Fin m => if i = r then finSum (fun s : Fin n => C r s * P_B.val s j) else 0) :=
            finSum_congr (fun r => by
              rw [P_A.mul_inv]; simp only [matOne]
              by_cases hir : i = r
              · simp [hir]
              · simp [hir])
        _ = finSum (fun s : Fin n => C i s * P_B.val s j) :=
            finSum_ite_eq' i (fun r => finSum (fun s : Fin n => C r s * P_B.val s j))
    have hclsM := clsOf_eq_of_upperTri hk M T_M P_M hTM hconjM
    have hclsA := clsOf_eq_of_upperTri hk A T_A P_A hTA hconjA
    have hclsB := clsOf_eq_of_upperTri hk B T_B P_B hTB hconjB
    intro x
    rw [hclsM x, GroupRingZ.add, grCoeff_append, hclsA x, hclsB x,
        grCoeff_diagClass, grCoeff_diagClass, grCoeff_diagClass]
    by_cases hx : x = 0
    · simp [hx]
    · rw [if_neg hx, if_neg hx, if_neg hx, ← Int.natCast_add]
      exact congrArg Int.ofNat (diagCount_blockUpper T_A.val C' T_B.val x)
  · -- Kronecker tensor multiplicativity
    intro m n A B M hM
    obtain ⟨T_A, P_A, hTA, hconjA⟩ := exists_upperTri_conj hk A
    obtain ⟨T_B, P_B, hTB, hconjB⟩ := exists_upperTri_conj hk B
    let T_M : GLMat k (m * n) := glKron T_A T_B
    let P_M : GLMat k (m * n) := glKron P_A P_B
    have hTM : IsUpperTri T_M.val := matKron_upperTri hTA hTB
    have hconjM : matMul P_M.val T_M.val = matMul M.val P_M.val := by
      rw [hM]
      simp only [P_M, T_M, glKron]
      rw [matMul_kron, matMul_kron, hconjA, hconjB]
    have hclsM := clsOf_eq_of_upperTri hk M T_M P_M hTM hconjM
    have hclsA := clsOf_eq_of_upperTri hk A T_A P_A hTA hconjA
    have hclsB := clsOf_eq_of_upperTri hk B T_B P_B hTB hconjB
    have hmul_eq : GroupRingZ.Eq
        (GroupRingZ.mul (clsOf hk A) (clsOf hk B))
        (GroupRingZ.mul (diagClass (fun i => T_A.val i i)) (diagClass (fun j => T_B.val j j))) := by
      have hmul_congr : ∀ (X₁ X₂ Y₁ Y₂ : GroupRingZ k),
          GroupRingZ.Eq X₁ Y₁ → GroupRingZ.Eq X₂ Y₂ →
          GroupRingZ.Eq (GroupRingZ.mul X₁ X₂) (GroupRingZ.mul Y₁ Y₂) := by
        intro X₁ X₂ Y₁ Y₂ h1 h2 x
        by_cases hx : x = 0
        · subst hx; simp [grCoeff_zero_key]
        · have hcoeff_map : ∀ (p : k × Int) (V : GroupRingZ k),
              GroupRingZ.coeff (V.map (fun q => (p.1 * q.1, p.2 * q.2))) x =
              if p.1 = 0 then 0 else p.2 * GroupRingZ.coeff V (p.1⁻¹ * x) := by
            intro p V
            induction V with
            | nil => simp [grCoeff_nil]
            | cons q V ihv =>
              simp only [List.map_cons, grCoeff_cons, ihv]
              by_cases hp : p.1 = 0
              · rw [if_pos hp, if_pos hp, hp, zero_mul, if_neg hx, if_neg (Ne.symm hx)]
                omega
              · rw [if_neg hp, if_neg hp]
                have hpx : p.1⁻¹ * x ≠ 0 := by
                  intro h; apply hx
                  calc x = (p.1 * p.1⁻¹) * x := by rw [mul_inv_cancel₀ hp, one_mul]
                    _ = p.1 * (p.1⁻¹ * x) := mul_assoc _ _ _
                    _ = 0 := by rw [h, mul_zero]
                rw [if_neg hx, if_neg hpx, Int.mul_add]
                congr 1
                have hiff : p.1 * q.1 = x ↔ q.1 = p.1⁻¹ * x := by
                  constructor
                  · intro h
                    calc q.1 = (p.1⁻¹ * p.1) * q.1 := by rw [inv_mul_cancel_k hp, one_mul]
                      _ = p.1⁻¹ * (p.1 * q.1) := mul_assoc _ _ _
                      _ = p.1⁻¹ * x := by rw [h]
                  · intro h
                    calc p.1 * q.1 = p.1 * (p.1⁻¹ * x) := by rw [h]
                      _ = (p.1 * p.1⁻¹) * x := (mul_assoc _ _ _).symm
                      _ = x := by rw [mul_inv_cancel₀ hp, one_mul]
                by_cases hq : q.1 = p.1⁻¹ * x
                · rw [if_pos (hiff.mpr hq), if_pos hq]
                · rw [if_neg (fun h => hq (hiff.mp h)), if_neg hq, Int.mul_zero]
          have hcoeff_mul : ∀ (U V : GroupRingZ k),
              GroupRingZ.coeff (GroupRingZ.mul U V) x =
              U.foldr (fun p acc => (if p.1 = 0 then 0 else p.2 * GroupRingZ.coeff V (p.1⁻¹ * x)) + acc) 0 := by
            intro U V
            induction U with
            | nil => simp [GroupRingZ.mul, grCoeff_nil]
            | cons p U ih =>
              simp only [GroupRingZ.mul, List.flatMap_cons, grCoeff_append, List.foldr_cons] at ih ⊢
              rw [hcoeff_map p V, ih]
          have hstep1 : ∀ (U : GroupRingZ k),
              U.foldr (fun p acc => (if p.1 = 0 then 0 else p.2 * GroupRingZ.coeff X₂ (p.1⁻¹ * x)) + acc) 0 =
              U.foldr (fun p acc => (if p.1 = 0 then 0 else p.2 * GroupRingZ.coeff Y₂ (p.1⁻¹ * x)) + acc) 0 := by
            intro U
            induction U with
            | nil => rfl
            | cons p U ih => simp only [List.foldr_cons, ih, h2 (p.1⁻¹ * x)]
          rw [hcoeff_mul, hstep1 X₁, hcoeff_mul]
          let g : k → Int := fun a => GroupRingZ.coeff Y₂ (a⁻¹ * x)
          let S : List k := dedupList ((X₁ ++ Y₁).map Prod.fst)
          have hnd : S.Nodup := nodup_dedupList _
          have hfold_eq : ∀ (U : GroupRingZ k), (∀ p ∈ U, p.1 ≠ 0 → p.1 ∈ S) →
              U.foldr (fun p acc => (if p.1 = 0 then 0 else p.2 * g p.1) + acc) 0 =
              listSumZ (S.map (fun a => GroupRingZ.coeff U a * g a)) := by
            intro U hsub
            induction U with
            | nil =>
              simp only [List.foldr_nil]
              symm
              calc listSumZ (S.map (fun a => GroupRingZ.coeff ([] : GroupRingZ k) a * g a))
                  = listSumZ (S.map (fun _ => (0 : Int))) :=
                    listSumZ_map_congr (fun _ _ => by simp [grCoeff_nil])
                _ = 0 := listSumZ_map_zero S
            | cons p U ih =>
              simp only [List.foldr_cons, ih (fun q hq => hsub q (List.mem_cons_of_mem p hq))]
              by_cases hp : p.1 = 0
              · rw [if_pos hp, Int.zero_add]
                refine listSumZ_map_congr (fun a _ => ?_)
                rw [grCoeff_cons, hp]
                by_cases ha : a = 0
                · simp [ha]
                · simp [ha, Ne.symm ha]
              · rw [if_neg hp]
                have hpS : p.1 ∈ S := hsub p (List.mem_cons_self ..) hp
                have hpt : ∀ a ∈ S,
                    GroupRingZ.coeff (p :: U) a * g a =
                    (if p.1 = a then p.2 * g p.1 else 0) + GroupRingZ.coeff U a * g a := by
                  intro a _
                  rw [grCoeff_cons, Int.add_mul]
                  congr 1
                  by_cases ha : a = 0
                  · subst ha; simp [hp]
                  · rw [if_neg ha]
                    by_cases hpa : p.1 = a
                    · subst hpa; simp
                    · simp [hpa]
                rw [listSumZ_map_congr hpt, listSumZ_map_add,
                    listSumZ_map_ite_eq p.1 (p.2 * g p.1) S hnd, if_pos hpS]
          rw [hfold_eq X₁ (fun p hp _ => (mem_dedupList p.1 _).mpr (List.mem_map.mpr ⟨p, List.mem_append_left Y₁ hp, rfl⟩)),
              hfold_eq Y₁ (fun p hp _ => (mem_dedupList p.1 _).mpr (List.mem_map.mpr ⟨p, List.mem_append_right X₁ hp, rfl⟩))]
          exact listSumZ_map_congr (fun a _ => by rw [h1 a])
      exact hmul_congr _ _ _ _ hclsA hclsB
    intro x
    rw [hclsM x, hmul_eq x]
    exact diagCount_kron T_A.val T_B.val x
  · -- Normalization on GLMat k 1
    intro I hI
    have hIut : IsUpperTri I.val := fun i j hij => by omega
    have hconj : matMul (glOne 1).val I.val = matMul I.val (glOne 1).val := by
      simp [glOne, matMul_one_left, matMul_one_right]
    have hcls := clsOf_eq_of_upperTri hk I I (glOne 1) hIut hconj
    intro x
    rw [hcls x]
    have h00 : I.val 0 0 = 1 := by rw [hI]; simp [matOne]
    simp [diagClass, GroupRingZ.add, GroupRingZ.zero, GroupRingZ.single, GroupRingZ.one, h00]

private lemma clsOf_one_dim {k : Type} [Field k] [DecidableEq k]
    (hk : IsAlgClosedField k) (M : GLMat k 1) :
    GroupRingZ.Eq (clsOf hk M) (GroupRingZ.single (M.val 0 0)) := by
  have hMut : IsUpperTri M.val := fun i j hij => by omega
  have hconj : matMul (glOne 1).val M.val = matMul M.val (glOne 1).val := by
    simp [glOne, matMul_one_left, matMul_one_right]
  have hcls := clsOf_eq_of_upperTri hk M M (glOne 1) hMut hconj
  intro x
  rw [hcls x]
  simp [diagClass, GroupRingZ.add, GroupRingZ.zero, GroupRingZ.single]

private lemma finSumR_last {R : Type} [CommRing R] :
    ∀ {n : Nat} (f : Fin (n + 1) → R),
      finSumR f = finSumR (fun i : Fin n => f i.castSucc) + f (Fin.last n)
  | 0, f => by simp [finSumR]
  | n + 1, f => by
    change f 0 + finSumR (fun i => f i.succ) = (f 0 + finSumR (fun i : Fin n => f i.succ.castSucc)) + f (Fin.last (n + 1))
    rw [finSumR_last (fun i => f i.succ), add_assoc]
    rfl

private lemma traceInv_eval_upperTri {k : Type} [Field k] [DecidableEq k] {R : Type} [CommRing R]
    (f : ∀ {n : Nat}, GLMat k n → R) (hf : IsTraceInvariant f) :
    ∀ {n : Nat} (T : GLMat k n), IsUpperTri T.val →
      f T = finSumR (fun i => if hc : T.val i i = 0 then 0 else f (glScalar (T.val i i) hc))
  | 0, T, _ => by
    simp only [finSumR]
    let Z : GLMat k 0 := glOne 0
    have hZ : f Z = 0 := by
      have hblk : Z.val = matBlockUpper Z.val (fun i _ => i.elim0) Z.val := by
        funext i; exact i.elim0
      have hadd : f Z = f Z + f Z := hf.2.1 Z (fun i _ => i.elim0) Z Z hblk
      calc f Z = (f Z + f Z) - f Z := by rw [add_sub_cancel_right]
        _ = f Z - f Z := by rw [← hadd]
        _ = 0 := sub_self _
    have hTZ : T.val = matMul (glOne 0).inv (matMul Z.val (glOne 0).val) := by
      funext i; exact i.elim0
    have h1 : f T = f Z := hf.1 (glOne 0) Z T hTZ
    rw [h1, hZ]
  | n + 1, T, hT => by
    obtain ⟨T', C, T₁, hT', hnn, hdiag, hblk⟩ := upperTri_gl_split_last T hT
    have hadd : f T = f T' + f T₁ := hf.2.1 T' C T₁ T hblk
    rw [hadd, finSumR_last, traceInv_eval_upperTri f hf T' hT']
    congr 1
    · exact finSumR_congr (fun i => by rw [hdiag i])
    · have hdn : T.val (Fin.last n) (Fin.last n) ≠ 0 := upperTri_gl_diag_ne_zero T hT (Fin.last n)
      rw [dif_neg hdn]
      have hT1eq : T₁.val = matMul (glOne 1).inv
          (matMul (glScalar (T.val (Fin.last n) (Fin.last n)) hdn).val (glOne 1).val) := by
        funext i j
        have hi : i = 0 := Fin.ext (by omega)
        have hj : j = 0 := Fin.ext (by omega)
        subst hi; subst hj
        simp [glOne, matMul_one_left, matMul_one_right, glScalar, hnn]
      exact hf.1 (glOne 1) (glScalar (T.val (Fin.last n) (Fin.last n)) hdn) T₁ hT1eq

private lemma grHom_eq_of_single {k : Type} [Field k] [DecidableEq k] {R : Type} [CommRing R]
    {Φ Ψ : GroupRingZ k → R} (hΦ : IsGRHom Φ) (hΨ : IsGRHom Ψ)
    (hsingle : ∀ c : k, c ≠ 0 → Ψ (GroupRingZ.single c) = Φ (GroupRingZ.single c)) :
    ∀ z : GroupRingZ k, Ψ z = Φ z := by
  have hsingle0 : ∀ c : k, Ψ (GroupRingZ.single c) = Φ (GroupRingZ.single c) := by
    intro c
    by_cases hc : c = 0
    · subst hc
      have hz : GroupRingZ.Eq (GroupRingZ.single (0 : k)) GroupRingZ.zero := by
        intro x; simp [grCoeff_single, GroupRingZ.zero, grCoeff_nil]
        intro hx; exact Ne.symm hx
      rw [hΨ.1 _ _ hz, hΦ.1 _ _ hz, hΨ.2.1, hΦ.2.1]
    · exact hsingle c hc
  have hpair : ∀ (a : k) (m : Int), Ψ [(a, m)] = Φ [(a, m)] := by
    intro a m
    have hnat : ∀ n : Nat, Ψ [(a, Int.ofNat n)] = Φ [(a, Int.ofNat n)] := by
      intro n
      induction n with
      | zero =>
        have hz : GroupRingZ.Eq [(a, Int.ofNat 0)] GroupRingZ.zero := by
          intro x; simp [grCoeff_cons, grCoeff_nil, GroupRingZ.zero]
        rw [hΨ.1 _ _ hz, hΦ.1 _ _ hz, hΨ.2.1, hΦ.2.1]
      | succ n ih =>
        have hadd : GroupRingZ.Eq [(a, Int.ofNat (n + 1))]
            (GroupRingZ.add (GroupRingZ.single a) [(a, Int.ofNat n)]) := by
          intro x
          simp only [GroupRingZ.add, grCoeff_append, grCoeff_single, grCoeff_cons, grCoeff_nil]
          by_cases hx : x = 0
          · simp [hx]
          · simp only [if_neg hx]
            by_cases hax : a = x
            · simp only [if_pos hax]
              change ((n + 1 : Nat) : Int) + 0 = 1 + ((n : Int) + 0); omega
            · simp [hax]
        rw [hΨ.1 _ _ hadd, hΦ.1 _ _ hadd, hΨ.2.2.2.1, hΦ.2.2.2.1, hsingle0 a, ih]
    cases m with
    | ofNat n => exact hnat n
    | negSucc n =>
      have hneg : GroupRingZ.Eq [(a, Int.negSucc n)] (GroupRingZ.neg [(a, Int.ofNat (n + 1))]) := by
        intro x
        simp only [GroupRingZ.neg, List.map_cons, List.map_nil, grCoeff_cons, grCoeff_nil]
        by_cases hx : x = 0
        · simp [hx]
        · simp only [if_neg hx]
          by_cases hax : a = x
          · simp only [if_pos hax]; rfl
          · simp [hax]
      rw [hΨ.1 _ _ hneg, hΦ.1 _ _ hneg, hΨ.2.2.2.2.1, hΦ.2.2.2.2.1, hnat (n + 1)]
  intro z
  induction z with
  | nil => exact hΨ.2.1.trans hΦ.2.1.symm
  | cons p z ih =>
    have hcons : GroupRingZ.Eq (p :: z) (GroupRingZ.add [p] z) := fun _ => rfl
    rw [hΨ.1 _ _ hcons, hΦ.1 _ _ hcons, hΨ.2.2.2.1, hΦ.2.2.2.1, hpair p.1 p.2, ih]

private lemma clsOf_universal {k : Type} [Field k] [DecidableEq k]
    (hk : IsAlgClosedField k) (R : Type) [CommRing R]
    (f : ∀ {n : Nat}, GLMat k n → R) (hf : IsTraceInvariant f) :
    ∃ (Φ : GroupRingZ k → R),
      (IsGRHom Φ ∧ ∀ {n : Nat} (M : GLMat k n), Φ (clsOf hk M) = f M) ∧
      ∀ (Ψ : GroupRingZ k → R), IsGRHom Ψ → (∀ {n : Nat} (M : GLMat k n), Ψ (clsOf hk M) = f M) →
        ∀ z : GroupRingZ k, Ψ z = Φ z := by
  let χ : k → R := fun c => if hc : c = 0 then 0 else f (glScalar c hc)
  have hχ1 : χ 1 = 1 := by
    simp only [χ, dif_neg (one_ne_zero_k (k := k))]
    exact hf.2.2.2 (glScalar 1 one_ne_zero_k) (by
      funext i j
      have hi : i = 0 := Fin.ext (by omega)
      have hj : j = 0 := Fin.ext (by omega)
      subst hi; subst hj
      simp [glScalar, matOne])
  have hχmul : ∀ a b : k, a ≠ 0 → b ≠ 0 → χ (a * b) = χ a * χ b := by
    intro a b ha hb
    have hab : a * b ≠ 0 := by
      intro h; apply hb
      calc b = (a⁻¹ * a) * b := by rw [inv_mul_cancel_k ha, one_mul]
        _ = a⁻¹ * (a * b) := mul_assoc _ _ _
        _ = 0 := by rw [h, mul_zero]
    simp only [χ, dif_neg ha, dif_neg hb, dif_neg hab]
    exact hf.2.2.1 (glScalar a ha) (glScalar b hb) (glScalar (a * b) hab) (by
      funext i j; simp [glScalar, matKron])
  let Φ : GroupRingZ k → R := evalHom χ
  have hΦ : IsGRHom Φ := isGRHom_evalHom χ hχ1 hχmul
  have hfac : ∀ {n : Nat} (M : GLMat k n), Φ (clsOf hk M) = f M := by
    intro n M
    obtain ⟨T, P, hT, hconj⟩ := exists_upperTri_conj hk M
    have hcls := clsOf_eq_of_upperTri hk M T P hT hconj
    rw [hΦ.1 _ _ hcls]
    change evalHom χ (diagClass (fun i => T.val i i)) = f M
    rw [evalHom_diagClass χ (fun i => T.val i i) (fun i => upperTri_gl_diag_ne_zero T hT i)]
    have hMT : M.val = matMul (glInv P).inv (matMul T.val (glInv P).val) := by
      simp only [glInv]
      calc M.val = matMul M.val (matMul P.val P.inv) := by rw [P.mul_inv, matMul_one_right]
        _ = matMul (matMul M.val P.val) P.inv := (matMul_assoc _ _ _).symm
        _ = matMul (matMul P.val T.val) P.inv := by rw [← hconj]
        _ = matMul P.val (matMul T.val P.inv) := matMul_assoc _ _ _
    have hfMT : f M = f T := hf.1 (glInv P) T M hMT
    rw [hfMT, traceInv_eval_upperTri f hf T hT]
  refine ⟨Φ, ⟨hΦ, hfac⟩, ?_⟩
  intro Ψ hΨ hΨfac
  refine grHom_eq_of_single hΦ hΨ (fun c hc => ?_)
  have hsc : GroupRingZ.Eq (clsOf hk (glScalar c hc)) (GroupRingZ.single c) := clsOf_one_dim hk (glScalar c hc)
  rw [← hΨ.1 _ _ hsc, ← hΦ.1 _ _ hsc, hΨfac, hfac]

/-! ## Section 6. Brauer Trace `Φ_B`, `BTr`, and Ordinary Trace `Φ_Tr` -/

private lemma isUpperTri_matPow {k : Type} [Field k] {n : Nat} (T : Mat k n)
    (hT : IsUpperTri T) : ∀ m : Nat, IsUpperTri (matPow T m)
  | 0 => fun i j hij => by
    simp only [matPow, matOne]
    exact if_neg (fun h => by subst h; omega)
  | m + 1 => by
    intro i j hij
    simp only [matPow, matMul]
    refine (finSum_congr (fun t => ?_)).trans (finSum_zero n)
    by_cases ht : t.val < i.val
    · rw [hT i t ht, zero_mul]
    · have hjt : j.val < t.val := by omega
      rw [isUpperTri_matPow T hT m t j hjt, mul_zero]

private lemma matPow_upperTri_diag {k : Type} [Field k] {n : Nat} (T : Mat k n)
    (hT : IsUpperTri T) (i : Fin n) : ∀ m : Nat, matPow T m i i = (T i i) ^ m
  | 0 => by simp [matPow, matOne]
  | m + 1 => by
    simp only [matPow, matMul, pow_succ']
    calc finSum (fun t => T i t * matPow T m t i)
        = finSum (fun t => if i = t then T i i * matPow T m i i else 0) :=
          finSum_congr (fun t => by
            by_cases hit : i = t
            · subst hit; simp
            · rw [if_neg hit]
              have hne : t.val ≠ i.val := fun h => hit (Fin.ext h.symm)
              by_cases hlt : t.val < i.val
              · rw [hT i t hlt, zero_mul]
              · have hgt : i.val < t.val := by omega
                rw [isUpperTri_matPow T hT m t i hgt, mul_zero])
      _ = T i i * matPow T m i i :=
          finSum_ite_eq' i (fun _ => T i i * matPow T m i i)
      _ = T i i * (T i i) ^ m := by rw [matPow_upperTri_diag T hT i m]

private lemma isRingHom_intToR {A B : Type} [CommRing A] [CommRing B]
    {f : A → B} (hf : IsRingHom f) : ∀ z : Int, f (intToR z) = intToR z := by
  have hnat : ∀ n : Nat, f (n : A) = (n : B) := by
    intro n
    induction n with
    | zero => simpa using hf.1
    | succ n ih =>
      simp only [Nat.cast_succ, hf.2.2.1, ih, hf.2.1]
  have hneg : ∀ a : A, f (-a) = -(f a) := by
    intro a
    have h0 : f (-a) + f a = 0 := by rw [← hf.2.2.1, neg_add_cancel, hf.1]
    calc f (-a) = (f (-a) + f a) - f a := by rw [add_sub_cancel_right]
      _ = 0 - f a := by rw [h0]
      _ = -f a := zero_sub _
  intro z
  cases z with
  | ofNat n => exact hnat n
  | negSucc n =>
    simp only [intToR]
    rw [hneg, hnat (n + 1)]

private lemma evalHom_lift_star {k : Type} [Field k] [DecidableEq k]
    {A : Type} [CommRing A] {star : A → k} (hstar : IsRingHom star)
    (lift : k → A) (hstar_lift : ∀ x : k, x ≠ 0 → star (lift x) = x) :
    ∀ z : GroupRingZ k, star (evalHom lift z) = evalHom id z
  | [] => by simp [evalHom, hstar.1]
  | p :: z => by
    simp only [evalHom, hstar.2.2.1, evalHom_lift_star hstar lift hstar_lift z]
    congr 1
    by_cases hp : p.1 = 0
    · simp [hp, hstar.1]
    · rw [if_neg hp, if_neg hp, hstar.2.2.2, isRingHom_intToR hstar, hstar_lift p.1 hp]
      rfl

private lemma comm_mul_pow {A : Type} [CommRing A] (a b : A) :
    ∀ m : Nat, (a * b) ^ m = a ^ m * b ^ m
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ', pow_succ', pow_succ', comm_mul_pow a b m]
    calc (a * b) * (a ^ m * b ^ m)
        = a * (b * (a ^ m * b ^ m)) := mul_assoc _ _ _
      _ = a * (a ^ m * (b * b ^ m)) := by
          congr 1; rw [← mul_assoc, mul_comm b (a ^ m), mul_assoc]
      _ = (a * a ^ m) * (b * b ^ m) := (mul_assoc _ _ _).symm

/-! ## Section 7. Power-Sum Separation, Mod-`p` Collapse, and `OMA.solution` -/

private lemma power_sum_zero_imp_zero_aux {A : Type} [CommRing A]
    (hA : IsCharZeroDomain A) :
    ∀ (n : Nat) (L : List (A × A)),
      L.length = n →
      (L.map Prod.fst).Nodup →
      (∀ m : Nat, listSumR (L.map (fun p => p.2 * p.1 ^ m)) = 0) →
      ∀ p ∈ L, p.2 = 0
  | _, [], _, _, _, _, hp => nomatch hp
  | n + 1, (a, c) :: L', hlen, hnd, hsum, p, hp => by
    have hlen' : L'.length = n := by simp at hlen; exact hlen
    have ha_notmem : a ∉ L'.map Prod.fst := (List.nodup_cons.mp hnd).1
    have hnd' : (L'.map Prod.fst).Nodup := (List.nodup_cons.mp hnd).2
    let L'' : List (A × A) := L'.map (fun q => (q.1, q.2 * (q.1 - a)))
    have hlen'' : L''.length = n := by simp [L'', hlen']
    have hnd'' : (L''.map Prod.fst).Nodup := by
      have hmap : L''.map Prod.fst = L'.map Prod.fst := by simp [L'', List.map_map]
      rw [hmap]; exact hnd'
    have hsum'' : ∀ m : Nat, listSumR (L''.map (fun q => q.2 * q.1 ^ m)) = 0 := by
      intro m
      have hdiff : listSumR (L'.map (fun q => q.2 * q.1 ^ (m + 1))) -
          a * listSumR (L'.map (fun q => q.2 * q.1 ^ m)) = 0 := by
        have h1 := hsum (m + 1)
        have h0 := hsum m
        simp only [List.map_cons, listSumR] at h1 h0
        have hstep : c * a ^ (m + 1) - a * (c * a ^ m) = 0 := by
          rw [pow_succ', ← mul_assoc, mul_comm c a, mul_assoc, sub_self]
        calc listSumR (L'.map (fun q => q.2 * q.1 ^ (m + 1))) -
              a * listSumR (L'.map (fun q => q.2 * q.1 ^ m))
            = (c * a ^ (m + 1) - a * (c * a ^ m)) +
              (listSumR (L'.map (fun q => q.2 * q.1 ^ (m + 1))) -
               a * listSumR (L'.map (fun q => q.2 * q.1 ^ m))) := by rw [hstep, zero_add]
          _ = (c * a ^ (m + 1) + listSumR (L'.map (fun q => q.2 * q.1 ^ (m + 1)))) -
              a * (c * a ^ m + listSumR (L'.map (fun q => q.2 * q.1 ^ m))) := by
                rw [mul_add]
                simp only [sub_eq_add_neg, neg_add_rev]
                calc (c * a ^ (m + 1) + -(a * (c * a ^ m))) +
                      (listSumR (L'.map (fun q => q.2 * q.1 ^ (m + 1))) +
                       -(a * listSumR (L'.map (fun q => q.2 * q.1 ^ m))))
                    = c * a ^ (m + 1) + (-(a * (c * a ^ m)) +
                      (listSumR (L'.map (fun q => q.2 * q.1 ^ (m + 1))) +
                       -(a * listSumR (L'.map (fun q => q.2 * q.1 ^ m))))) := add_assoc _ _ _
                  _ = c * a ^ (m + 1) + (listSumR (L'.map (fun q => q.2 * q.1 ^ (m + 1))) +
                      (-(a * (c * a ^ m)) + -(a * listSumR (L'.map (fun q => q.2 * q.1 ^ m))))) := by
                        congr 1; rw [← add_assoc, add_comm (-(a * (c * a ^ m))), add_assoc]
                  _ = (c * a ^ (m + 1) + listSumR (L'.map (fun q => q.2 * q.1 ^ (m + 1)))) +
                      (-(a * listSumR (L'.map (fun q => q.2 * q.1 ^ m))) + -(a * (c * a ^ m))) := by
                        rw [← add_assoc, add_comm (-(a * (c * a ^ m)))]
          _ = 0 - a * 0 := by rw [h1, h0]
          _ = 0 := by simp
      have hrewrite : listSumR (L''.map (fun q => q.2 * q.1 ^ m)) =
          listSumR (L'.map (fun q => q.2 * q.1 ^ (m + 1))) -
          a * listSumR (L'.map (fun q => q.2 * q.1 ^ m)) := by
        simp only [L'', List.map_map]
        clear hdiff hnd'' hlen'' hnd' ha_notmem hlen' hsum hnd hlen hp p
        induction L' with
        | nil => simp [listSumR]
        | cons q tl ihtl =>
          simp only [List.map_cons, Function.comp_apply, listSumR, mul_add]
          rw [ihtl]
          have hterm : q.2 * (q.1 - a) * q.1 ^ m = q.2 * q.1 ^ (m + 1) - a * (q.2 * q.1 ^ m) := by
            rw [mul_sub, sub_mul, mul_assoc, ← pow_succ', ← mul_assoc, mul_comm q.2 a, mul_assoc]
          rw [hterm]
          simp only [sub_eq_add_neg, neg_add_rev]
          calc (q.2 * q.1 ^ (m + 1) + -(a * (q.2 * q.1 ^ m))) +
                (listSumR (tl.map (fun q => q.2 * q.1 ^ (m + 1))) + -(a * listSumR (tl.map (fun q => q.2 * q.1 ^ m))))
              = q.2 * q.1 ^ (m + 1) + (-(a * (q.2 * q.1 ^ m)) +
                (listSumR (tl.map (fun q => q.2 * q.1 ^ (m + 1))) + -(a * listSumR (tl.map (fun q => q.2 * q.1 ^ m))))) :=
                  add_assoc _ _ _
            _ = q.2 * q.1 ^ (m + 1) + (listSumR (tl.map (fun q => q.2 * q.1 ^ (m + 1))) +
                (-(a * (q.2 * q.1 ^ m)) + -(a * listSumR (tl.map (fun q => q.2 * q.1 ^ m))))) := by
                  congr 1; rw [← add_assoc, add_comm (-(a * (q.2 * q.1 ^ m))), add_assoc]
            _ = (q.2 * q.1 ^ (m + 1) + listSumR (tl.map (fun q => q.2 * q.1 ^ (m + 1)))) +
                (-(a * listSumR (tl.map (fun q => q.2 * q.1 ^ m))) + -(a * (q.2 * q.1 ^ m))) := by
                  rw [← add_assoc, add_comm (-(a * (q.2 * q.1 ^ m)))]
      rw [hrewrite, hdiff]
    have hL' : ∀ q ∈ L', q.2 = 0 := by
      intro q hq
      have hq'' : (q.1, q.2 * (q.1 - a)) ∈ L'' := List.mem_map.mpr ⟨q, hq, rfl⟩
      have hmul0 := power_sum_zero_imp_zero_aux hA n L'' hlen'' hnd'' hsum'' (q.1, q.2 * (q.1 - a)) hq''
      have hne : q.1 - a ≠ 0 := by
        intro h0
        apply ha_notmem
        have hqa : q.1 = a := by
          calc q.1 = (q.1 - a) + a := (sub_add_cancel _ _).symm
            _ = a := by rw [h0, zero_add]
        exact List.mem_map.mpr ⟨q, hq, hqa⟩
      cases hA.1 q.2 (q.1 - a) hmul0 with
      | inl h => exact h
      | inr h => exact False.elim (hne h)
    cases List.mem_cons.mp hp with
    | inl heq =>
      rw [heq]
      have h0 := hsum 0
      simp only [List.map_cons, listSumR, pow_zero, mul_one] at h0
      have htail : listSumR (L'.map (fun q => q.2)) = 0 := by
        calc listSumR (L'.map (fun q => q.2))
            = listSumR (L'.map (fun _ => (0 : A))) :=
              listSumR_map_congr (fun q hq => hL' q hq)
          _ = 0 := listSumR_map_zero L'
      rw [htail, add_zero] at h0
      exact h0
    | inr hmem => exact hL' p hmem

private lemma finSumR_const_one {R : Type} [CommRing R] :
    ∀ n : Nat, finSumR (fun _ : Fin n => (1 : R)) = (n : R)
  | 0 => by simp [finSumR]
  | n + 1 => by
    simp only [finSumR, finSumR_const_one n, Nat.cast_succ, add_comm]

private lemma nodup_map_of_inj {α β : Type} (S : List α) (f : α → β)
    (hinj : ∀ x y, x ∈ S → y ∈ S → f x = f y → x = y) :
    ∀ (L : List α), (∀ x ∈ L, x ∈ S) → L.Nodup → (L.map f).Nodup
  | [], _, _ => List.nodup_nil
  | x :: xs, hsub, hnd => by
    have hnx : x ∉ xs := (List.nodup_cons.mp hnd).1
    have hnd' : xs.Nodup := (List.nodup_cons.mp hnd).2
    refine List.nodup_cons.mpr ⟨?_, nodup_map_of_inj S f hinj xs (fun y hy => hsub y (List.mem_cons_of_mem x hy)) hnd'⟩
    intro hmem
    obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hmem
    have hxy : y = x := hinj y x (hsub y (List.mem_cons_of_mem x hy)) (hsub x (List.mem_cons_self ..)) hfy
    rw [hxy] at hy
    exact hnx hy

private theorem main_proof : type_of% @OMA.S_mo_487417.main := by
  intro k _ _ hk A _ hA p hp hpk star hstar hbij
  let cls : ∀ {n : Nat}, GLMat k n → GroupRingZ k := fun {n} M => clsOf hk M
  let lift : k → A := fun x => if hx : x = 0 then 0 else Classical.choose (hbij x hx)
  have hlift_spec : ∀ x : k, x ≠ 0 → IsPrimeToPRootOfUnity p (lift x) ∧ star (lift x) = x := by
    intro x hx
    simp only [lift, dif_neg hx]
    exact (Classical.choose_spec (hbij x hx)).1
  have hlift_uniq : ∀ x : k, x ≠ 0 → ∀ ξ' : A, IsPrimeToPRootOfUnity p ξ' → star ξ' = x → ξ' = lift x := by
    intro x hx ξ' hξ' hs
    simp only [lift, dif_neg hx]
    exact (Classical.choose_spec (hbij x hx)).2 ξ' hξ' hs
  have hlift_one : lift 1 = 1 := by
    have h1root : IsPrimeToPRootOfUnity p (1 : A) := by
      refine ⟨1, Nat.one_ne_zero, ?_, by simp⟩
      intro hdvd
      have hle : p ≤ 1 := Nat.le_of_dvd Nat.zero_lt_one hdvd
      have hp2 := hp.1
      omega
    exact (hlift_uniq 1 one_ne_zero_k 1 h1root hstar.2.1).symm
  have hlift_mul : ∀ a b : k, a ≠ 0 → b ≠ 0 → lift (a * b) = lift a * lift b := by
    intro a b ha hb
    have hab : a * b ≠ 0 := by
      intro h; apply hb
      calc b = (a⁻¹ * a) * b := by rw [inv_mul_cancel_k ha, one_mul]
        _ = a⁻¹ * (a * b) := mul_assoc _ _ _
        _ = 0 := by rw [h, mul_zero]
    obtain ⟨m₁, hm₁0, hm₁p, hm₁pow⟩ := (hlift_spec a ha).1
    obtain ⟨m₂, hm₂0, hm₂p, hm₂pow⟩ := (hlift_spec b hb).1
    have hroot : IsPrimeToPRootOfUnity p (lift a * lift b) := by
      refine ⟨m₁ * m₂, Nat.mul_ne_zero hm₁0 hm₂0, ?_, ?_⟩
      · intro hdvd
        cases hp.2 m₁ m₂ hdvd with
        | inl h => exact hm₁p h
        | inr h => exact hm₂p h
      · rw [comm_mul_pow, pow_mul, hm₁pow, one_pow, one_mul, Nat.mul_comm m₁ m₂, pow_mul, hm₂pow, one_pow]
    have hs : star (lift a * lift b) = a * b := by
      rw [hstar.2.2.2, (hlift_spec a ha).2, (hlift_spec b hb).2]
    exact (hlift_uniq (a * b) hab (lift a * lift b) hroot hs).symm
  have hlift_pow : ∀ (a : k), a ≠ 0 → ∀ m : Nat, lift (a ^ m) = (lift a) ^ m := by
    intro a ha m
    induction m with
    | zero => simpa using hlift_one
    | succ m ih =>
      have ham : a ^ m ≠ 0 := by
        clear ih
        induction m with
        | zero => rw [pow_zero]; exact one_ne_zero_k
        | succ r ihr =>
          intro h
          rw [pow_succ'] at h
          apply ihr
          calc a ^ r = (a⁻¹ * a) * a ^ r := by rw [inv_mul_cancel_k ha, one_mul]
            _ = a⁻¹ * (a * a ^ r) := mul_assoc _ _ _
            _ = 0 := by rw [h, mul_zero]
      rw [pow_succ', pow_succ', hlift_mul a (a ^ m) ha ham, ih]
  let Φ_B : GroupRingZ k → A := evalHom lift
  let BTr : ∀ {n : Nat}, GLMat k n → A := fun M => Φ_B (cls M)
  let Φ_Tr : GroupRingZ k → k := evalHom id
  have hΦB : IsGRHom Φ_B := isGRHom_evalHom lift hlift_one hlift_mul
  have hΦTr : IsGRHom Φ_Tr := isGRHom_evalHom id rfl (fun _ _ _ _ => rfl)
  have hcls_inv : IsGRTraceInvariant cls := clsOf_isGRTraceInvariant hk
  have hstar_tri : ∀ z : GroupRingZ k, star (Φ_B z) = Φ_Tr z :=
    evalHom_lift_star hstar lift (fun x hx => (hlift_spec x hx).2)
  have hΦTr_tr : ∀ {n : Nat} (M : GLMat k n), Φ_Tr (cls M) = matTrace M.val := by
    intro n M
    obtain ⟨T, P, hT, hconj⟩ := exists_upperTri_conj hk M
    have hclsM := clsOf_eq_of_upperTri hk M T P hT hconj
    rw [hΦTr.1 _ _ hclsM]
    change evalHom id (diagClass (fun i => T.val i i)) = matTrace M.val
    rw [evalHom_diagClass id (fun i => T.val i i) (fun i => upperTri_gl_diag_ne_zero T hT i)]
    have htr_eq : finSumR (fun i => T.val i i) = matTrace T.val := by
      have h : ∀ {r : Nat} (f : Fin r → k), finSumR f = finSum f := by
        intro r f
        induction r with
        | zero => rfl
        | succ r ih => simp [finSumR, finSum, ih]
      exact h _
    change finSumR (fun i => T.val i i) = matTrace M.val
    rw [htr_eq]
    calc matTrace T.val
        = matTrace (matMul (matMul P.inv P.val) T.val) := by rw [P.inv_mul, matMul_one_left]
      _ = matTrace (matMul P.inv (matMul P.val T.val)) := by rw [matMul_assoc]
      _ = matTrace (matMul P.inv (matMul M.val P.val)) := by rw [hconj]
      _ = matTrace (matMul (matMul M.val P.val) P.inv) := matTrace_mul_comm _ _
      _ = matTrace (matMul M.val (matMul P.val P.inv)) := by rw [matMul_assoc]
      _ = matTrace M.val := by rw [P.mul_inv, matMul_one_right]
  have hBTr_pow : ∀ {n : Nat} (M T P : GLMat k n),
      IsUpperTri T.val → matMul P.val T.val = matMul M.val P.val →
      ∀ (m : Nat) (Q : GLMat k n), Q.val = matPow M.val m →
        BTr Q = finSumR (fun i => (lift (T.val i i)) ^ m) := by
    intro n M T P hT hconj m Q hQ
    let Tm : GLMat k n := glPow T m
    have hTm_val : Tm.val = matPow T.val m := glPow_val T m
    have hTm_ut : IsUpperTri Tm.val := by rw [hTm_val]; exact isUpperTri_matPow T.val hT m
    have hTm_conj : matMul P.val Tm.val = matMul Q.val P.val := by
      rw [hTm_val, hQ]
      exact matPow_conj P T.val M.val hconj m
    have hclsQ := clsOf_eq_of_upperTri hk Q Tm P hTm_ut hTm_conj
    change Φ_B (cls Q) = _
    rw [hΦB.1 _ _ hclsQ]
    change evalHom lift (diagClass (fun i => Tm.val i i)) = _
    rw [evalHom_diagClass lift (fun i => Tm.val i i) (fun i => upperTri_gl_diag_ne_zero Tm hTm_ut i)]
    refine finSumR_congr (fun i => ?_)
    rw [hTm_val, matPow_upperTri_diag T.val hT i m]
    exact hlift_pow (T.val i i) (upperTri_gl_diag_ne_zero T hT i) m
  have hBTr_one : ∀ {n : Nat} (I : GLMat k n), I.val = matOne n → BTr I = (n : A) := by
    intro n I hI
    have hIut : IsUpperTri I.val := by
      rw [hI]; intro i j hij
      simp only [matOne]
      exact if_neg (fun h => by subst h; omega)
    have hconj : matMul (glOne n).val I.val = matMul I.val (glOne n).val := by
      simp [glOne, matMul_one_left, matMul_one_right]
    have hclsI := clsOf_eq_of_upperTri hk I I (glOne n) hIut hconj
    change Φ_B (cls I) = (n : A)
    rw [hΦB.1 _ _ hclsI]
    change evalHom lift (diagClass (fun i => I.val i i)) = (n : A)
    rw [evalHom_diagClass lift (fun i => I.val i i) (fun i => upperTri_gl_diag_ne_zero I hIut i)]
    calc finSumR (fun i : Fin n => lift (I.val i i))
        = finSumR (fun _ : Fin n => (1 : A)) :=
          finSumR_congr (fun i => by rw [hI]; simp [matOne, hlift_one])
      _ = (n : A) := finSumR_const_one n
  refine ⟨cls, BTr, Φ_B, Φ_Tr,
    hcls_inv,
    clsOf_one_dim hk,
    ?_,
    fun R _ f hf => clsOf_universal hk R f hf,
    hΦB,
    fun _ => rfl,
    ?_,
    fun M => by change star (Φ_B (cls M)) = matTrace M.val; rw [hstar_tri, hΦTr_tr],
    hBTr_one,
    ?_,
    hΦTr,
    hΦTr_tr,
    hstar_tri,
    ?_,
    ?_⟩
  · -- (1c) Upper-triangularization with cls M = diagClass (diag T)
    intro n M
    obtain ⟨T, P, hT, hconj⟩ := exists_upperTri_conj hk M
    exact ⟨T, P, hT, hconj, clsOf_eq_of_upperTri hk M T P hT hconj⟩
  · -- (2c) IsTraceInvariant BTr
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro n B A M hM
      exact hΦB.1 _ _ (hcls_inv.1 B A M hM)
    · intro m n A C B M hM
      change Φ_B (cls M) = Φ_B (cls A) + Φ_B (cls B)
      rw [hΦB.1 _ _ (hcls_inv.2.1 A C B M hM), hΦB.2.2.2.1]
    · intro m n A B M hM
      change Φ_B (cls M) = Φ_B (cls A) * Φ_B (cls B)
      rw [hΦB.1 _ _ (hcls_inv.2.2.1 A B M hM), hΦB.2.2.2.2.2]
    · intro I hI
      change Φ_B (cls I) = 1
      rw [hΦB.1 _ _ (hcls_inv.2.2.2 I hI), hΦB.2.2.1]
  · -- (2f) Explicit eigenvalue-lift power sums
    intro n M T P hT hconj
    refine ⟨fun i => lift (T.val i i),
      fun i => hlift_spec (T.val i i) (upperTri_gl_diag_ne_zero T hT i),
      hBTr_pow M T P hT hconj⟩
  · -- (4a) Brauer power sums determine cls completely
    intro n₁ n₂ M₁ M₂
    obtain ⟨T₁, P₁, hT₁, hconj₁⟩ := exists_upperTri_conj hk M₁
    obtain ⟨T₂, P₂, hT₂, hconj₂⟩ := exists_upperTri_conj hk M₂
    have hcls₁ := clsOf_eq_of_upperTri hk M₁ T₁ P₁ hT₁ hconj₁
    have hcls₂ := clsOf_eq_of_upperTri hk M₂ T₂ P₂ hT₂ hconj₂
    constructor
    · intro heq m Q₁ Q₂ hQ₁ hQ₂
      change BTr Q₁ = BTr Q₂
      rw [hBTr_pow M₁ T₁ P₁ hT₁ hconj₁ m Q₁ hQ₁, hBTr_pow M₂ T₂ P₂ hT₂ hconj₂ m Q₂ hQ₂]
      let χm : k → A := fun x => (lift x) ^ m
      have h1 : finSumR (fun i => (lift (T₁.val i i)) ^ m) = evalHom χm (cls M₁) := by
        rw [evalHom_congr χm hcls₁,
            evalHom_diagClass χm (fun i => T₁.val i i) (fun i => upperTri_gl_diag_ne_zero T₁ hT₁ i)]
      have h2 : finSumR (fun i => (lift (T₂.val i i)) ^ m) = evalHom χm (cls M₂) := by
        rw [evalHom_congr χm hcls₂,
            evalHom_diagClass χm (fun i => T₂.val i i) (fun i => upperTri_gl_diag_ne_zero T₂ hT₂ i)]
      rw [h1, h2]
      exact evalHom_congr χm heq
    · intro hpow
      let S : List k := (dedupList ((cls M₁ ++ cls M₂).map Prod.fst)).filter (fun x => decide (x ≠ 0))
      have hS_nd : S.Nodup := nodup_filter _ _ (nodup_dedupList _)
      have hS_ne0 : ∀ x ∈ S, x ≠ 0 := fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2
      have hsub₁ : ∀ q ∈ cls M₁, q.1 ≠ 0 → q.1 ∈ S := fun q hq hne =>
        List.mem_filter.mpr ⟨(mem_dedupList q.1 _).mpr (List.mem_map.mpr ⟨q, List.mem_append_left _ hq, rfl⟩),
          decide_eq_true hne⟩
      have hsub₂ : ∀ q ∈ cls M₂, q.1 ≠ 0 → q.1 ∈ S := fun q hq hne =>
        List.mem_filter.mpr ⟨(mem_dedupList q.1 _).mpr (List.mem_map.mpr ⟨q, List.mem_append_right _ hq, rfl⟩),
          decide_eq_true hne⟩
      let L : List (A × A) := S.map (fun x => (lift x, intToR (GroupRingZ.coeff (cls M₁) x - GroupRingZ.coeff (cls M₂) x)))
      have hL_nd : (L.map Prod.fst).Nodup := by
        have hmap : L.map Prod.fst = S.map lift := by simp [L, List.map_map]
        rw [hmap]
        refine nodup_map_of_inj S lift (fun x y hx hy heq => ?_) S (fun _ h => h) hS_nd
        calc x = star (lift x) := ((hlift_spec x (hS_ne0 x hx)).2).symm
          _ = star (lift y) := by rw [heq]
          _ = y := (hlift_spec y (hS_ne0 y hy)).2
      have hL_sum : ∀ m : Nat, listSumR (L.map (fun q => q.2 * q.1 ^ m)) = 0 := by
        intro m
        have hpm : BTr (glPow M₁ m) = BTr (glPow M₂ m) :=
          hpow m (glPow M₁ m) (glPow M₂ m) (glPow_val M₁ m) (glPow_val M₂ m)
        rw [hBTr_pow M₁ T₁ P₁ hT₁ hconj₁ m (glPow M₁ m) (glPow_val M₁ m),
            hBTr_pow M₂ T₂ P₂ hT₂ hconj₂ m (glPow M₂ m) (glPow_val M₂ m)] at hpm
        let χm : k → A := fun x => (lift x) ^ m
        have h1 : finSumR (fun i => (lift (T₁.val i i)) ^ m) = evalHom χm (cls M₁) := by
          rw [evalHom_congr χm hcls₁,
              evalHom_diagClass χm (fun i => T₁.val i i) (fun i => upperTri_gl_diag_ne_zero T₁ hT₁ i)]
        have h2 : finSumR (fun i => (lift (T₂.val i i)) ^ m) = evalHom χm (cls M₂) := by
          rw [evalHom_congr χm hcls₂,
              evalHom_diagClass χm (fun i => T₂.val i i) (fun i => upperTri_gl_diag_ne_zero T₂ hT₂ i)]
        rw [h1, h2, evalHom_eq_sum_nodup χm S hS_nd (cls M₁) hsub₁,
            evalHom_eq_sum_nodup χm S hS_nd (cls M₂) hsub₂] at hpm
        have hdiff : listSumR (L.map (fun q => q.2 * q.1 ^ m)) =
            listSumR (S.map (fun x => intToR (GroupRingZ.coeff (cls M₁) x) * χm x)) -
            listSumR (S.map (fun x => intToR (GroupRingZ.coeff (cls M₂) x) * χm x)) := by
          simp only [L, List.map_map]
          clear hpm h1 h2 hL_nd hsub₂ hsub₁ hS_ne0 hS_nd
          induction S with
          | nil => simp [listSumR]
          | cons x xs ihxs =>
            simp only [List.map_cons, Function.comp_apply, listSumR]
            rw [ihxs]
            simp only [intToR_sub, sub_mul, χm]
            simp only [sub_eq_add_neg, neg_add_rev]
            calc (intToR (GroupRingZ.coeff (cls M₁) x) * lift x ^ m +
                  -(intToR (GroupRingZ.coeff (cls M₂) x) * lift x ^ m)) +
                  (listSumR (xs.map (fun x => intToR (GroupRingZ.coeff (cls M₁) x) * lift x ^ m)) +
                  -listSumR (xs.map (fun x => intToR (GroupRingZ.coeff (cls M₂) x) * lift x ^ m)))
                = intToR (GroupRingZ.coeff (cls M₁) x) * lift x ^ m +
                  (-(intToR (GroupRingZ.coeff (cls M₂) x) * lift x ^ m) +
                  (listSumR (xs.map (fun x => intToR (GroupRingZ.coeff (cls M₁) x) * lift x ^ m)) +
                  -listSumR (xs.map (fun x => intToR (GroupRingZ.coeff (cls M₂) x) * lift x ^ m)))) :=
                    add_assoc _ _ _
              _ = intToR (GroupRingZ.coeff (cls M₁) x) * lift x ^ m +
                  (listSumR (xs.map (fun x => intToR (GroupRingZ.coeff (cls M₁) x) * lift x ^ m)) +
                  (-(intToR (GroupRingZ.coeff (cls M₂) x) * lift x ^ m) +
                  -listSumR (xs.map (fun x => intToR (GroupRingZ.coeff (cls M₂) x) * lift x ^ m)))) := by
                    congr 1; rw [← add_assoc, add_comm (-(intToR (GroupRingZ.coeff (cls M₂) x) * lift x ^ m)), add_assoc]
              _ = (intToR (GroupRingZ.coeff (cls M₁) x) * lift x ^ m +
                  listSumR (xs.map (fun x => intToR (GroupRingZ.coeff (cls M₁) x) * lift x ^ m))) +
                  (-listSumR (xs.map (fun x => intToR (GroupRingZ.coeff (cls M₂) x) * lift x ^ m)) +
                  -(intToR (GroupRingZ.coeff (cls M₂) x) * lift x ^ m)) := by
                    rw [← add_assoc, add_comm (-(intToR (GroupRingZ.coeff (cls M₂) x) * lift x ^ m))]
        rw [hdiff, hpm, sub_self]
      have hall := power_sum_zero_imp_zero_aux hA L.length L rfl hL_nd hL_sum
      intro x
      change GroupRingZ.coeff (cls M₁) x = GroupRingZ.coeff (cls M₂) x
      by_cases hx : x = 0
      · subst hx; simp [grCoeff_zero_key]
      · by_cases hxS : x ∈ S
        · have hmem : (lift x, intToR (GroupRingZ.coeff (cls M₁) x - GroupRingZ.coeff (cls M₂) x)) ∈ L :=
            List.mem_map.mpr ⟨x, hxS, rfl⟩
          have h0A := hall _ hmem
          have h0Z := intToR_eq_zero_of_charZero hA h0A
          omega
        · have hnotmem : ∀ (U : GroupRingZ k), (∀ q ∈ U, q.1 ≠ 0 → q.1 ∈ S) →
              GroupRingZ.coeff U x = 0 := by
            intro U hsub
            induction U with
            | nil => exact grCoeff_nil x
            | cons q U ih =>
              rw [grCoeff_cons, if_neg hx, ih (fun r hr => hsub r (List.mem_cons_of_mem q hr)), Int.add_zero]
              by_cases hqx : q.1 = x
              · exfalso; apply hxS; rw [← hqx]; exact hsub q (List.mem_cons_self ..) (hqx.symm ▸ hx)
              · rw [if_neg hqx]
          rw [hnotmem (cls M₁) hsub₁, hnotmem (cls M₂) hsub₂]
  · -- (4b) Ordinary trace power sums collapse in characteristic p > 0
    refine ⟨glOne 1, glOne (p + 1), rfl, rfl, ?_, ?_, ?_⟩
    · intro m
      change matTrace (matPow (matOne 1) m) = matTrace (matPow (matOne (p + 1)) m)
      rw [matPow_one, matPow_one, matTrace_one, matTrace_one]
      simp [Nat.cast_succ, hpk]
    · intro heq
      have hbt : BTr (glOne 1) = BTr (glOne (p + 1)) := hΦB.1 _ _ heq
      rw [hBTr_one (glOne 1) rfl, hBTr_one (glOne (p + 1)) rfl] at hbt
      have hp0 : (p : A) = 0 := by
        have h1 : (p : A) + 1 = 0 + 1 := by simpa [Nat.cast_succ] using hbt.symm
        calc (p : A) = ((p : A) + 1) - 1 := (add_sub_cancel_right _ _).symm
          _ = (0 + 1) - 1 := by rw [h1]
          _ = 0 := by simp
      have hpne : p ≠ 0 := by have := hp.1; omega
      exact hA.2 p hpne hp0
    · intro hbt
      change BTr (glOne 1) = BTr (glOne (p + 1)) at hbt
      rw [hBTr_one (glOne 1) rfl, hBTr_one (glOne (p + 1)) rfl] at hbt
      have hp0 : (p : A) = 0 := by
        have h1 : (p : A) + 1 = 0 + 1 := by simpa [Nat.cast_succ] using hbt.symm
        calc (p : A) = ((p : A) + 1) - 1 := (add_sub_cancel_right _ _).symm
          _ = (0 + 1) - 1 := by rw [h1]
          _ = 0 := by simp
      have hpne : p ≠ 0 := by have := hp.1; omega
      exact hA.2 p hpne hp0

end OMA.P_mo_487417

theorem OMA.solution : type_of% @OMA.S_mo_487417.main := OMA.P_mo_487417.main_proof
