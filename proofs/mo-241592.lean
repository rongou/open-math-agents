import OMAStatements.S_mo_241592
import Mathlib

-- Problem: mo-241592
-- Upstream: https://mathoverflow.net/questions/241592
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_241592
open OMA.S_mo_241592
open scoped BigOperators

theorem finSum_eq {n : Nat} (f : Fin n → Int) :
    finSum f = ∑ i, f i := by
  induction n with
  | zero => simp [finSum]
  | succ n ih => rw [finSum, Fin.sum_univ_castSucc, ih]; rfl

theorem mul_eq {n : Nat} (A B : Matrix (Fin n) (Fin n) Int) :
    matMul A B = A * B := by
  ext i j
  simp [matMul, Matrix.mul_apply, finSum_eq]

theorem id_eq (n : Nat) : idMat n = (1 : Matrix (Fin n) (Fin n) Int) := by
  ext i j
  simp [idMat, Matrix.one_apply]

theorem tr_eq {n : Nat} (A : Fin n → Fin n → Int) :
    matTranspose A = Matrix.transpose (A : Matrix (Fin n) (Fin n) Int) := rfl

theorem diag_zero {n} {B : Fin n → Fin n → Int} (h : IsSkewSymm B) (i : Fin n) :
    B i i = 0 := by have := h i i; omega

theorem skew_mut {n} {B : Fin n → Fin n → Int} (h : IsSkewSymm B) (k : Fin n) :
    IsSkewSymm (mutateB B k) := by
  intro i j
  by_cases hi : i = k <;> by_cases hj : j = k <;>
    simp [mutateB, hi, hj, h i j, h i k, h k j, diag_zero h k]; ring

theorem mutateB_invol {n} (B : Fin n → Fin n → Int) (k : Fin n) :
    mutateB (mutateB B k) k = B := by
  funext i j
  by_cases hi : i = k <;> by_cases hj : j = k <;>
    simp [mutateB, hi, hj]

theorem mutateC_invol {n} (B C : Fin n → Fin n → Int) (k : Fin n) :
    mutateC (mutateB B k) (mutateC B C k) k = C := by
  funext i j
  by_cases hj : j = k <;>
    simp [mutateC, mutateB, hj]

def elem {n} (B : Fin n → Fin n → Int) (k : Fin n) (s : Int) :
    Matrix (Fin n) (Fin n) Int :=
  fun i j => if i = k then (if j = k then -1 else OMA.S_mo_241592.posPart (s * B k j))
    else if i = j then 1 else 0

theorem elem_apply_mul {n} (A B : Matrix (Fin n) (Fin n) Int) (k : Fin n) (s : Int) (i j : Fin n) :
    (A * elem B k s) i j =
      if j = k then -A i k else A i j + A i k * OMA.S_mo_241592.posPart (s * B k j) := by
  classical
  rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  by_cases hj : j = k
  · subst j
    have hz : ∑ x ∈ Finset.univ.erase k, A i x * elem B k s x k = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      have hxk := (Finset.mem_erase.mp hx).1
      simp [elem, hxk]
    rw [hz]
    simp [elem]
  · have hh : ∑ x ∈ Finset.univ.erase k, A i x * elem B k s x j =
        ∑ x ∈ Finset.univ.erase k, if x = j then A i j else 0 := by
      apply Finset.sum_congr rfl
      intro x hx
      have hxk : x ≠ k := (Finset.mem_erase.mp hx).1
      by_cases h : x = j <;> simp [elem, hxk, h, hj]
    rw [hh]
    simp [elem, hj, add_comm]

theorem elem_sq {n} (B : Matrix (Fin n) (Fin n) Int) (k : Fin n) (s : Int) :
    elem B k s * elem B k s = 1 := by
  ext i j
  rw [elem_apply_mul, Matrix.one_apply]
  by_cases hi : i = k <;> by_cases hj : j = k <;> simp_all [elem, eq_comm]

theorem elem_congr_apply {n} (A B : Matrix (Fin n) (Fin n) Int) (k : Fin n)
    (s : Int) (i j : Fin n) :
    ((elem B k s).transpose * A * elem B k s) i j =
      if i = k then
        if j = k then A k k else -A k j - A k k * OMA.S_mo_241592.posPart (s * B k j)
      else if j = k then -A i k - A k k * OMA.S_mo_241592.posPart (s * B k i)
      else A i j + A k j * OMA.S_mo_241592.posPart (s * B k i) + A i k * OMA.S_mo_241592.posPart (s * B k j) +
        A k k * OMA.S_mo_241592.posPart (s * B k i) * OMA.S_mo_241592.posPart (s * B k j) := by
  have h (a b : Fin n) : ((elem B k s).transpose * A) a b =
      if a = k then -A k b else A a b + A k b * OMA.S_mo_241592.posPart (s * B k a) := by
    have he := elem_apply_mul A.transpose B k s b a
    rw [← Matrix.transpose_apply ((elem B k s).transpose * A), Matrix.transpose_mul,
      Matrix.transpose_transpose]
    simp [he]
  rw [elem_apply_mul, h, h]
  by_cases hi : i = k <;> by_cases hj : j = k <;> simp [hi, hj] <;> ring

theorem c_mul {n} (B C : Matrix (Fin n) (Fin n) Int) (k : Fin n)
    (s : Int) (hs : s = 1 ∨ s = -1)
    (hc : ∀ i, 0 ≤ s * C i k) :
    mutateC B C k = (C * elem B k s : Matrix (Fin n) (Fin n) Int) := by
  ext i j
  rw [elem_apply_mul]
  by_cases hj : j = k
  · simp [mutateC, hj]
  · specialize hc i
    rcases hs with rfl | rfl
    · simp only [one_mul] at hc ⊢
      by_cases hz : C i k = 0
      · simp [mutateC, hj, hz, OMA.S_mo_241592.posPart]
      · have hn : ¬ 0 ≤ -C i k := by omega
        simp only [mutateC, if_neg hj, OMA.S_mo_241592.posPart, if_pos hc, if_neg hn, zero_mul, sub_zero]
    · simp only [neg_mul, one_mul] at hc ⊢
      by_cases hz : C i k = 0
      · simp [mutateC, hj, hz, OMA.S_mo_241592.posPart]
      · have hn : ¬ 0 ≤ C i k := by omega
        simp only [mutateC, if_neg hj, OMA.S_mo_241592.posPart, if_pos hc, if_neg hn, zero_mul, add_zero]
        ring

theorem pp_diff (x : Int) :
    OMA.S_mo_241592.posPart x - OMA.S_mo_241592.posPart (-x) = x := by
  unfold OMA.S_mo_241592.posPart
  split_ifs <;> omega

theorem b_mul {n} (B : Matrix (Fin n) (Fin n) Int) (h : IsSkewSymm B)
    (k : Fin n) (s : Int) (hs : s = 1 ∨ s = -1) :
    mutateB B k = ((elem B k s).transpose * B * elem B k s : Matrix (Fin n) (Fin n) Int) := by
  ext i j
  rw [elem_congr_apply]
  rw [diag_zero h k]
  have hik := h k i
  by_cases hi : i = k
  · subst i
    by_cases hj : j = k <;> simp [mutateB, hj, diag_zero h k]
  · by_cases hj : j = k
    · subst j
      simp [mutateB, hi]
    · simp only [mutateB, hi, hj, or_self, if_false, hik, neg_neg, zero_mul, add_zero]
      rcases hs with rfl | rfl
      · simp only [one_mul]
        generalize hx : OMA.S_mo_241592.posPart (B k i) = x
        generalize hx' : OMA.S_mo_241592.posPart (-B k i) = x'
        generalize hy : OMA.S_mo_241592.posPart (B k j) = y
        generalize hy' : OMA.S_mo_241592.posPart (-B k j) = y'
        have hhx := pp_diff (B k i)
        have hhy := pp_diff (B k j)
        rw [hx, hx'] at hhx
        rw [hy, hy'] at hhy
        rw [← hhx, ← hhy]
        ring
      · simp only [neg_mul, one_mul]
        generalize hx : OMA.S_mo_241592.posPart (B k i) = x
        generalize hx' : OMA.S_mo_241592.posPart (-B k i) = x'
        generalize hy : OMA.S_mo_241592.posPart (B k j) = y
        generalize hy' : OMA.S_mo_241592.posPart (-B k j) = y'
        have hhx := pp_diff (B k i)
        have hhy := pp_diff (B k j)
        rw [hx, hx'] at hhx
        rw [hy, hy'] at hhy
        rw [← hhx, ← hhy]
        ring

theorem seq_inv {n} (B₀ B C G : Matrix (Fin n) (Fin n) Int) (ks : List (Fin n))
    (hb : IsSkewSymm B) (hc : C.transpose * B₀ * C = B)
    (hg : C * G = 1) (hg' : G * C = 1)
    (hs : IsSignCoherentSeq B C ks) :
    let res := mutateSeq B C ks
    let D : Matrix (Fin n) (Fin n) Int := res.2
    D.transpose * B₀ * D = (res.1 : Matrix (Fin n) (Fin n) Int) ∧
    ∃ H : Matrix (Fin n) (Fin n) Int,
      D * H = 1 ∧ H * D = 1 := by
  induction ks generalizing B C G with
  | nil => exact ⟨hc, G, hg, hg'⟩
  | cons k ks ih =>
    rcases hs with ⟨hcol, hseq⟩
    have hex : ∃ s : Int, (s = 1 ∨ s = -1) ∧ ∀ i, 0 ≤ s * C i k := by
      rcases hcol with h | h
      · exact ⟨1, Or.inl rfl, by simpa using h⟩
      · exact ⟨-1, Or.inr rfl, by simpa using h⟩
    obtain ⟨s, hs, hsign⟩ := hex
    have hc' := c_mul B C k s hs hsign
    have hb' := b_mul B hb k s hs
    have hsq := elem_sq B k s
    apply ih (mutateB B k) (mutateC B C k) (elem B k s * G)
    · exact skew_mut hb k
    · rw [hc', hb', Matrix.transpose_mul, ← hc]
      simp only [Matrix.mul_assoc]
    · rw [hc', Matrix.mul_assoc, ← Matrix.mul_assoc (elem B k s), hsq, Matrix.one_mul, hg]
    · rw [hc', Matrix.mul_assoc, ← Matrix.mul_assoc G, hg', Matrix.one_mul, hsq]
    · exact hseq

theorem mul_eq_fun {n} (A B : Fin n → Fin n → Int) :
    matMul A B = Matrix.of A * Matrix.of B := mul_eq (Matrix.of A) (Matrix.of B)

theorem tr_eq_fun {n} (A : Fin n → Fin n → Int) :
    matTranspose A = (Matrix.of A).transpose := rfl

theorem seq_basis {n} (B : Fin n → Fin n → Int) (hb : IsSkewSymm B)
    (ks : List (Fin n)) (hs : IsSignCoherentSeq B (idMat n) ks) :
    let res := mutateSeq B (idMat n) ks
    matMul (matMul (matTranspose res.2) B) res.2 = res.1 ∧
    (∃ G : Fin n → Fin n → Int,
      matMul res.2 G = idMat n ∧ matMul G res.2 = idMat n) ∧
    (∀ (j : Fin n) (d : Int), (∀ i : Fin n, d ∣ res.2 i j) → d ∣ 1) := by
  dsimp only
  let B' : Matrix (Fin n) (Fin n) Int := B
  have h := seq_inv B' B' (1 : Matrix (Fin n) (Fin n) Int) 1 ks hb (by simp) (by simp) (by simp)
    (by simpa only [id_eq] using hs)
  rw [← id_eq] at h
  dsimp only at h
  obtain ⟨hh, H, hH, hH'⟩ := h
  refine ⟨?_, ⟨H, ?_, ?_⟩, ?_⟩
  · erw [mul_eq_fun, mul_eq_fun, tr_eq_fun]
    exact hh
  · erw [mul_eq_fun]
    exact hH
  · erw [mul_eq_fun]
    exact hH'
  · intro j d hd
    have h : matMul H (mutateSeq B (idMat n) ks).2 = idMat n := by
      erw [mul_eq_fun]
      exact hH'
    have hj := congrFun (congrFun h j) j
    simp [matMul, finSum_eq, idMat] at hj
    rw [← hj]
    exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right (hd i) _

theorem seq_change {n} (B : Fin n → Fin n → Int) (hb : IsSkewSymm B)
    (ks₁ ks₂ : List (Fin n)) (h₁ : IsSignCoherentSeq B (idMat n) ks₁)
    (h₂ : IsSignCoherentSeq B (idMat n) ks₂) :
    let r₁ := mutateSeq B (idMat n) ks₁
    let r₂ := mutateSeq B (idMat n) ks₂
    ∃ T Tinv : Fin n → Fin n → Int,
      matMul T Tinv = idMat n ∧ matMul Tinv T = idMat n ∧
      matMul r₁.2 T = r₂.2 ∧
      matMul (matMul (matTranspose T) r₁.1) T = r₂.1 := by
  dsimp only
  obtain ⟨hc₁, ⟨G₁, hg₁, hg₁'⟩, _⟩ := seq_basis B hb ks₁ h₁
  obtain ⟨hc₂, ⟨G₂, hg₂, hg₂'⟩, _⟩ := seq_basis B hb ks₂ h₂
  erw [mul_eq_fun, mul_eq_fun, tr_eq_fun] at hc₁ hc₂
  erw [mul_eq_fun, id_eq] at hg₁ hg₁' hg₂ hg₂'
  let C₁ : Matrix (Fin n) (Fin n) Int := (mutateSeq B (idMat n) ks₁).2
  let C₂ : Matrix (Fin n) (Fin n) Int := (mutateSeq B (idMat n) ks₂).2
  let H₁ : Matrix (Fin n) (Fin n) Int := G₁
  let H₂ : Matrix (Fin n) (Fin n) Int := G₂
  let B' : Matrix (Fin n) (Fin n) Int := B
  change C₁.transpose * B' * C₁ = _ at hc₁
  change C₂.transpose * B' * C₂ = _ at hc₂
  change C₁ * H₁ = 1 at hg₁
  change H₁ * C₁ = 1 at hg₁'
  change C₂ * H₂ = 1 at hg₂
  change H₂ * C₂ = 1 at hg₂'
  refine ⟨H₁ * C₂, H₂ * C₁, ?_, ?_, ?_, ?_⟩
  · erw [mul_eq_fun, id_eq]
    change (H₁ * C₂) * (H₂ * C₁) = 1
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc C₂, hg₂, Matrix.one_mul, hg₁']
  · erw [mul_eq_fun, id_eq]
    change (H₂ * C₁) * (H₁ * C₂) = 1
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc C₁, hg₁, Matrix.one_mul, hg₂']
  · erw [mul_eq_fun]
    change C₁ * (H₁ * C₂) = C₂
    rw [← Matrix.mul_assoc, hg₁, Matrix.one_mul]
  · erw [mul_eq_fun, mul_eq_fun, tr_eq_fun]
    let A₁ : Matrix (Fin n) (Fin n) Int := (mutateSeq B (idMat n) ks₁).1
    let A₂ : Matrix (Fin n) (Fin n) Int := (mutateSeq B (idMat n) ks₂).1
    let T : Matrix (Fin n) (Fin n) Int := H₁ * C₂
    change T.transpose * A₁ * T = A₂
    change C₁.transpose * B' * C₁ = A₁ at hc₁
    change C₂.transpose * B' * C₂ = A₂ at hc₂
    have hT : C₁ * T = C₂ := by
      dsimp [T]
      rw [← Matrix.mul_assoc, hg₁, Matrix.one_mul]
    calc
      T.transpose * A₁ * T = T.transpose * (C₁.transpose * B' * C₁) * T := by rw [hc₁]
      _ = (C₁ * T).transpose * B' * (C₁ * T) := by
        rw [Matrix.transpose_mul C₁ T]
        simp only [Matrix.mul_assoc]
      _ = A₂ := by rw [hT, hc₂]


def ind (P : Prop) [Decidable P] : Int := if P then 1 else 0

def reg (n m : Nat) (i j : Fin n) : Int :=
  ind (i.val + 1 = j.val ∧ (j.val < m ∨ m ≤ i.val)) +
  ind (i.val = m ∧ j.val + 1 = m) +
  ind (i.val + 1 = m ∧ j.val + 1 = n)

def wrap (n m : Nat) (i j : Fin n) : Int :=
  ind (i.val + 1 = n ∧ j.val = m)

def bst (n m : Nat) : Fin n → Fin n → Int :=
  fun i j => reg n m i j - reg n m j i + wrap n m i j - wrap n m j i

def ast (n m : Nat) : Fin n → Fin n → Int :=
  fun i j => 2 * ind (i = j) - reg n m i j - reg n m j i + wrap n m i j + wrap n m j i

def cst (n m : Nat) : Fin n → Fin n → Int :=
  fun i j => if j.val + 1 < m then ind (i.val = j.val + 1)
    else if j.val + 1 = m then -(ind (i.val < m))
    else if j.val = m then ind (i.val ≤ m)
    else ind (i = j)

theorem bst_skew (n m : Nat) : IsSkewSymm (bst n m) := by
  intro i j
  unfold bst
  ring

theorem bst_zero (n : Nat) (_hn : 3 ≤ n) : bst n 0 = cycleB n := by
  funext i j
  have hi := i.isLt
  have hj := j.isLt
  have hmod (x y : Fin n) : ((x.val + 1) % n = y.val) ↔
      x.val + 1 = y.val ∨ (x.val + 1 = n ∧ y.val = 0) := by
    have hx := x.isLt
    have hy := y.isLt
    by_cases hh : x.val + 1 < n
    · rw [Nat.mod_eq_of_lt hh]
      omega
    · have he : x.val + 1 = n := by omega
      rw [he, Nat.mod_self]
      omega
  simp [bst, reg, wrap, cycleB, hmod, ind]
  split_ifs <;> omega

theorem ast_zero (n : Nat) (hn : 3 ≤ n) : ast n 0 = bgzCartan n := by
  funext i j
  have hi := i.isLt
  have hj := j.isLt
  simp [ast, reg, wrap, bgzCartan, ind, ← Fin.val_inj]
  split_ifs <;> omega

theorem cst_zero (n : Nat) : cst n 0 = idMat n := by
  funext i j
  simp [cst, idMat, ind, ← Fin.val_inj]
  intro h
  rw [h]

theorem ind_mul (P Q : Prop) [Decidable P] [Decidable Q] :
    ind P * ind Q = ind (P ∧ Q) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [ind, hP, hQ]

theorem ind_congr (P Q : Prop) [Decidable P] [Decidable Q] (h : P ↔ Q) :
    ind P = ind Q := by
  by_cases hP : P <;> simp [ind, hP, ← h]


theorem reg_row {n m} (k j : Fin n) (hk : k.val = m) :
    reg n m k j = ind (j.val = m + 1) + ind (j.val + 1 = m) := by
  unfold reg
  rw [hk]
  rw [ind_congr (m+1=j.val ∧ (j.val < m ∨ m ≤ m)) (j.val = m + 1) (by omega),
      ind_congr (m=m ∧ j.val+1=m) (j.val + 1 = m) (by omega),
      ind_congr (m+1=m ∧ j.val+1=n) False (by simp only [iff_false]; omega)]
  simp [ind]

theorem reg_col {n m} (k j : Fin n) (hk : k.val = m) (hm : m + 2 < n) :
    reg n m j k = 0 := by
  unfold reg
  rw [hk]
  rw [ind_congr (j.val+1=m ∧ (m < m ∨ m ≤ j.val)) False (by simp only [iff_false]; omega),
    ind_congr (j.val=m ∧ m+1=m) False (by simp only [iff_false]; omega),
    ind_congr (j.val+1=m ∧ m+1=n) False (by simp only [iff_false]; omega)]
  rfl

theorem wrap_row {n m} (k j : Fin n) (hk : k.val = m) (hm : m + 2 < n) :
    wrap n m k j = 0 := by
  unfold wrap
  rw [hk, ind_congr (m+1=n ∧ j.val=m) False (by simp only [iff_false]; omega)]
  rfl

theorem wrap_col {n m} (k j : Fin n) (hk : k.val = m) :
    wrap n m j k = ind (j.val + 1 = n) := by
  unfold wrap
  rw [hk, ind_congr (j.val+1=n ∧ m=m) (j.val + 1 = n) (by omega)]

theorem bst_row {n m : Nat} (hm : m + 2 < n) (k : Fin n) (hk : k.val = m) (j : Fin n) :
    bst n m k j = ind (j.val = m + 1) + ind (j.val + 1 = m) - ind (j.val + 1 = n) := by
  unfold bst
  rw [reg_row k j hk, reg_col k j hk hm, wrap_row k j hk hm, wrap_col k j hk]
  ring

theorem ast_row {n m : Nat} (hm : m + 2 < n) (k : Fin n) (hk : k.val = m) (j : Fin n) :
    ast n m k j = 2 * ind (j.val = m) - ind (j.val = m + 1) -
      ind (j.val + 1 = m) + ind (j.val + 1 = n) := by
  unfold ast
  rw [reg_row k j hk, reg_col k j hk hm, wrap_row k j hk hm, wrap_col k j hk,
    ind_congr (k=j) (j.val = m) (by rw [← Fin.val_inj, hk]; exact eq_comm)]
  ring

theorem ast_symm (n m : Nat) (i j : Fin n) : ast n m i j = ast n m j i := by
  simp only [ast, ind, eq_comm (a := i)]
  ring

theorem bst_pos {n m : Nat} (hm : m + 2 < n) (k : Fin n) (hk : k.val = m) (j : Fin n) :
    OMA.S_mo_241592.posPart (bst n m k j) =
      ind (j.val = m + 1) + ind (j.val + 1 = m) := by
  rw [bst_row hm k hk]
  unfold ind OMA.S_mo_241592.posPart
  split_ifs <;> omega

theorem bst_neg {n m : Nat} (hm : m + 2 < n) (k : Fin n) (hk : k.val = m) (j : Fin n) :
    OMA.S_mo_241592.posPart (-bst n m k j) = ind (j.val + 1 = n) := by
  rw [bst_row hm k hk]
  unfold ind OMA.S_mo_241592.posPart
  split_ifs <;> omega


theorem reg_next_off {n m} (i j : Fin n) (hi : i.val ≠ m) (hj : j.val ≠ m) :
    reg n (m+1) i j = reg n m i j - ind (i.val+1=m ∧ j.val+1=n) := by
  unfold reg
  have hh : (i.val+1=j.val ∧ (j.val < m+1 ∨ m+1 ≤ i.val)) ↔
      (i.val+1=j.val ∧ (j.val < m ∨ m ≤ i.val)) := by omega
  rw [ind_congr _ _ hh,
      ind_congr (i.val=m+1 ∧ j.val+1=m+1) False (by simp only [iff_false]; omega),
      ind_congr (i.val+1=m+1 ∧ j.val+1=n) False (by simp only [iff_false]; omega),
      ind_congr (i.val=m ∧ j.val+1=m) False (by simp only [iff_false]; omega)]
  simp [ind]


theorem reg_prevrow {n m} (k j : Fin n) (hk : k.val = m) :
    reg n (m+1) k j = ind (j.val + 1 = n) := by
  unfold reg
  rw [hk, ind_congr (m+1=j.val ∧ (j.val < m+1 ∨ m+1 ≤ m)) False (by simp only [iff_false]; omega),
    ind_congr (m=m+1 ∧ j.val+1=m+1) False (by simp only [iff_false]; omega),
    ind_congr (m+1=m+1 ∧ j.val+1=n) (j.val+1=n) (by omega)]
  simp [ind]

theorem reg_prevcol {n m} (k j : Fin n) (hk : k.val = m) (hm : m+2 < n) :
    reg n (m+1) j k = ind (j.val+1=m) + ind (j.val=m+1) := by
  unfold reg
  rw [hk, ind_congr (j.val+1=m ∧ (m < m+1 ∨ m+1 ≤ j.val)) (j.val+1=m) (by omega),
    ind_congr (j.val=m+1 ∧ m+1=m+1) (j.val=m+1) (by omega),
    ind_congr (j.val+1=m+1 ∧ m+1=n) False (by simp only [iff_false]; omega)]
  simp [ind]

theorem wrap_prev {n m} (k j : Fin n) (hk : k.val = m) (hm : m+2 < n) :
    wrap n (m+1) k j = 0 ∧ wrap n (m+1) j k = 0 := by
  unfold wrap
  rw [hk, ind_congr (m+1=n ∧ j.val=m+1) False (by simp only [iff_false]; omega),
    ind_congr (j.val+1=n ∧ m=m+1) False (by simp only [iff_false]; omega)]
  exact ⟨rfl,rfl⟩

theorem bst_prevrow {n m : Nat} (hm : m + 2 < n) (k : Fin n) (hk : k.val = m) (j : Fin n) :
    bst n (m+1) k j = -(ind (j.val = m+1) + ind (j.val+1=m) - ind (j.val+1=n)) := by
  unfold bst
  rw [reg_prevrow k j hk, reg_prevcol k j hk hm, (wrap_prev k j hk hm).1, (wrap_prev k j hk hm).2]
  ring

theorem ast_prevrow {n m : Nat} (hm : m + 2 < n) (k : Fin n) (hk : k.val = m) (j : Fin n) :
    ast n (m+1) k j = 2 * ind (j.val = m) - ind (j.val = m+1) -
      ind (j.val+1=m) - ind (j.val+1=n) := by
  unfold ast
  rw [reg_prevrow k j hk, reg_prevcol k j hk hm, (wrap_prev k j hk hm).1, (wrap_prev k j hk hm).2,
    ind_congr (k=j) (j.val = m) (by rw [← Fin.val_inj, hk]; exact eq_comm)]
  ring

theorem bst_next {n m : Nat} (hm : m + 2 < n) (k : Fin n) (hk : k.val = m) :
    mutateB (bst n m) k = bst n (m+1) := by
  funext i j
  have hi := i.isLt
  have hj := j.isLt
  by_cases hik : i = k
  · subst i
    rw [mutateB, if_pos (Or.inl rfl), bst_row hm k hk, bst_prevrow hm k hk]
  · by_cases hjk : j = k
    · subst j
      rw [mutateB, if_pos (Or.inr rfl), bst_skew n m k i, bst_skew n (m+1) k i,
        bst_row hm k hk, bst_prevrow hm k hk]
    · have hii : i.val ≠ m := by intro h; apply hik; exact Fin.ext (h.trans hk.symm)
      have hjj : j.val ≠ m := by intro h; apply hjk; exact Fin.ext (h.trans hk.symm)
      rw [mutateB, if_neg (by simp [hik, hjk]), bst_skew n m k i, neg_neg,
        bst_pos hm k hk, bst_neg hm k hk, bst_pos hm k hk, bst_neg hm k hk]
      simp only [bst, reg_next_off i j hii hjj, reg_next_off j i hjj hii, wrap,
        hii, hjj, and_false]
      rw [show ind False = 0 by rfl]
      simp only [add_zero, sub_zero, mul_add, add_mul, ind_mul]
      have h₁ : (i.val+1=n ∧ j.val+1=m) ↔ (j.val+1=m ∧ i.val+1=n) := and_comm
      have h₂ : (i.val=m+1 ∧ j.val+1=n) ↔ (j.val+1=n ∧ i.val=m+1) := and_comm
      rw [ind_congr _ _ h₁, ind_congr _ _ h₂]
      ring

theorem cst_col {n m : Nat} (k : Fin n) (hk : k.val = m) (i : Fin n) :
    cst n m i k = ind (i.val ≤ m) := by
  simp [cst, hk]

theorem cst_next {n m : Nat} (hm : m + 2 < n) (k : Fin n) (hk : k.val = m) :
    mutateC (bst n m) (cst n m) k = cst n (m+1) := by
  funext i j
  have hi := i.isLt
  have hj := j.isLt
  rw [mutateC, cst_col k hk]
  have hp : OMA.S_mo_241592.posPart (ind (i.val ≤ m)) = ind (i.val ≤ m) := by
    by_cases h : i.val ≤ m <;> simp [ind, h, OMA.S_mo_241592.posPart]
  have hn : OMA.S_mo_241592.posPart (-ind (i.val ≤ m)) = 0 := by
    by_cases h : i.val ≤ m <;> simp [ind, h, OMA.S_mo_241592.posPart]
  rw [hp, hn, zero_mul, sub_zero, bst_pos hm k hk]
  simp only [cst, ← Fin.val_inj, hk, ind]
  by_cases h1 : j.val + 1 < m <;> by_cases h2 : j.val + 1 = m <;>
    by_cases h3 : j.val = m <;> by_cases h4 : j.val = m+1 <;>
    simp (disch := omega) [h1, h2, h3, h4] <;>
    split_ifs <;> omega


theorem ast_next {n m : Nat} (hm : m + 2 < n) (k : Fin n) (hk : k.val = m) :
    let A : Matrix (Fin n) (Fin n) Int := ast n m
    let B : Matrix (Fin n) (Fin n) Int := bst n m
    (elem B k 1).transpose * A * elem B k 1 = (ast n (m+1) : Matrix (Fin n) (Fin n) Int) := by
  let A : Matrix (Fin n) (Fin n) Int := ast n m
  let B : Matrix (Fin n) (Fin n) Int := bst n m
  let D : Matrix (Fin n) (Fin n) Int := ast n (m+1)
  change (elem B k 1).transpose * A * elem B k 1 = D
  ext i j
  rw [elem_congr_apply]
  simp only [one_mul]
  have hdiag : A k k = 2 := by
    change ast n m k k = 2
    rw [ast_row hm k hk, hk]
    simp [ind, show m+1 ≠ n by omega]
  have hrow (x : Fin n) : A k x = 2 * ind (x.val = m) - ind (x.val = m+1) -
      ind (x.val+1=m) + ind (x.val+1=n) := ast_row hm k hk x
  have hrow' (x : Fin n) : D k x = 2 * ind (x.val = m) - ind (x.val = m+1) -
      ind (x.val+1=m) - ind (x.val+1=n) := ast_prevrow hm k hk x
  have hsym (x : Fin n) : A x k = A k x := ast_symm n m x k
  have hsym' (x : Fin n) : D x k = D k x := ast_symm n (m+1) x k
  have hpos (x : Fin n) : OMA.S_mo_241592.posPart (B k x) =
      ind (x.val = m+1) + ind (x.val+1=m) := bst_pos hm k hk x
  by_cases hi : i = k
  · subst i
    by_cases hj : j = k
    · subst j
      rw [if_pos rfl, if_pos rfl, hdiag, hrow', hk]
      simp [ind, show m+1 ≠ n by omega]
    · rw [if_pos rfl, if_neg hj, hrow, hdiag, hpos, hrow']
      have hh : j.val ≠ m := by intro h; exact hj (Fin.ext (h.trans hk.symm))
      rw [show ind (j.val=m) = 0 by simp [ind, hh]]
      ring
  · by_cases hj : j = k
    · subst j
      rw [if_neg hi, if_pos rfl, hsym, hsym', hrow, hdiag, hpos, hrow']
      have hh : i.val ≠ m := by intro h; exact hi (Fin.ext (h.trans hk.symm))
      rw [show ind (i.val=m) = 0 by simp [ind, hh]]
      ring
    · have hii : i.val ≠ m := by intro h; exact hi (Fin.ext (h.trans hk.symm))
      have hjj : j.val ≠ m := by intro h; exact hj (Fin.ext (h.trans hk.symm))
      rw [if_neg hi, if_neg hj, hsym, hrow i, hrow j, hdiag, hpos, hpos]
      rw [show ind (i.val=m) = 0 by simp [ind, hii], show ind (j.val=m) = 0 by simp [ind, hjj]]
      have hcalc : A i j + (2 * 0 - ind (j.val=m+1) - ind (j.val+1=m) + ind (j.val+1=n)) *
          (ind (i.val=m+1) + ind (i.val+1=m)) +
          (2 * 0 - ind (i.val=m+1) - ind (i.val+1=m) + ind (i.val+1=n)) *
          (ind (j.val=m+1) + ind (j.val+1=m)) +
          2 * (ind (i.val=m+1) + ind (i.val+1=m)) * (ind (j.val=m+1) + ind (j.val+1=m)) =
          A i j + ind (j.val+1=n) * (ind (i.val=m+1) + ind (i.val+1=m)) +
          ind (i.val+1=n) * (ind (j.val=m+1) + ind (j.val+1=m)) := by ring
      rw [hcalc]
      change ast n m i j + _ + _ = ast n (m+1) i j
      simp only [ast, reg_next_off i j hii hjj, reg_next_off j i hjj hii, wrap,
        hii, hjj, and_false]
      rw [show ind False = 0 by rfl]
      simp only [mul_add, ind_mul]
      have e₁ : (i.val+1=n ∧ j.val+1=m) ↔ (j.val+1=m ∧ i.val+1=n) := and_comm
      have e₂ : (j.val+1=n ∧ i.val+1=m) ↔ (i.val+1=m ∧ j.val+1=n) := and_comm
      rw [ind_congr _ _ e₁, ind_congr _ _ e₂]
      ring

theorem seq_append {n} (B C : Fin n → Fin n → Int) (xs ys : List (Fin n)) :
    mutateSeq B C (xs ++ ys) =
      mutateSeq (mutateSeq B C xs).1 (mutateSeq B C xs).2 ys := by
  induction xs generalizing B C with
  | nil => rfl
  | cons k xs ih => exact ih _ _

theorem sc_append {n} (B C : Fin n → Fin n → Int) (xs ys : List (Fin n)) :
    IsSignCoherentSeq B C (xs ++ ys) ↔ IsSignCoherentSeq B C xs ∧
      IsSignCoherentSeq (mutateSeq B C xs).1 (mutateSeq B C xs).2 ys := by
  induction xs generalizing B C with
  | nil => simp [mutateSeq, IsSignCoherentSeq]
  | cons k xs ih =>
      simp only [List.cons_append, IsSignCoherentSeq, mutateSeq, ih, and_assoc]

theorem cst_sign {n m} (k : Fin n) (hk : k.val = m) :
    ∀ i, 0 ≤ cst n m i k := by
  intro i
  rw [cst_col k hk]
  unfold ind
  split_ifs <;> omega

theorem prefix_states (n : Nat) (hn : 3 ≤ n) (m : Nat) (hm : m+2 ≤ n) :
    ∃ ks : List (Fin n), ks.length = m ∧
      IsSignCoherentSeq (cycleB n) (idMat n) ks ∧
      mutateSeq (cycleB n) (idMat n) ks = (bst n m, cst n m) ∧
      matMul (matMul (matTranspose (cst n m)) (bgzCartan n)) (cst n m) = ast n m := by
  induction m with
  | zero =>
    refine ⟨[], rfl, trivial, ?_, ?_⟩
    · simp only [mutateSeq, bst_zero n hn, cst_zero]
    · rw [ast_zero n hn, cst_zero, mul_eq_fun, mul_eq_fun, tr_eq_fun, id_eq]
      change (1 : Matrix (Fin n) (Fin n) Int).transpose * Matrix.of (bgzCartan n) * 1 = _
      simp
      rfl
  | succ m ih =>
    obtain ⟨ks, hlen, hsc, hres, hcart⟩ := ih (by omega)
    let k : Fin n := ⟨m, by omega⟩
    have hk : k.val = m := rfl
    refine ⟨ks ++ [k], by simp [hlen], ?_, ?_, ?_⟩
    · rw [sc_append, hres]
      exact ⟨hsc, Or.inl (cst_sign k hk), trivial⟩
    · rw [seq_append, hres]
      change (mutateB (bst n m) k, mutateC (bst n m) (cst n m) k) = _
      rw [bst_next (by omega) k hk, cst_next (by omega) k hk]
    · let B : Matrix (Fin n) (Fin n) Int := bst n m
      let C : Matrix (Fin n) (Fin n) Int := cst n m
      let A : Matrix (Fin n) (Fin n) Int := ast n m
      let A₀ : Matrix (Fin n) (Fin n) Int := bgzCartan n
      let D : Matrix (Fin n) (Fin n) Int := cst n (m+1)
      have hD : D = C * elem B k 1 := by
        exact (cst_next (by omega) k hk).symm.trans (c_mul B C k 1 (Or.inl rfl)
          (by simpa only [one_mul] using cst_sign k hk))
      erw [mul_eq_fun, mul_eq_fun, tr_eq_fun] at hcart ⊢
      change C.transpose * A₀ * C = A at hcart
      change D.transpose * A₀ * D = _
      rw [hD, Matrix.transpose_mul]
      calc
        (elem B k 1).transpose * C.transpose * A₀ * (C * elem B k 1) =
          (elem B k 1).transpose * (C.transpose * A₀ * C) * elem B k 1 := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hcart]; exact ast_next (by omega) k hk


def finalReg (n m : Nat) (i j : Fin n) : Int :=
  ind (i.val+1=j.val ∧ j.val < m) + ind (i.val=m ∧ j.val+1=m) +
    ind (i.val+1=m ∧ j.val+1=n)

theorem reg_final {n m} (hn : m+2=n) (i j : Fin n) :
    reg n m i j = finalReg n m i j + wrap n m j i := by
  have hi := i.isLt
  have hj := j.isLt
  unfold reg finalReg wrap ind
  split_ifs <;> omega

theorem b_final {n m} (hn : m+2=n) (i j : Fin n) :
    bst n m i j = finalReg n m i j - finalReg n m j i := by
  rw [bst, reg_final hn, reg_final hn]
  ring

theorem a_final {n m} (hn : m+2=n) (i j : Fin n) :
    ast n m i j = 2 * ind (i=j) - finalReg n m i j - finalReg n m j i := by
  rw [ast, reg_final hn, reg_final hn]
  ring

theorem final_acyclic {n m} (hn : m+2=n) :
    IsAcyclic (bst n m) := by
  refine ⟨fun i => if i.val=m then 0 else i.val+1, ?_⟩
  intro i j hb
  have hi := i.isLt
  have hj := j.isLt
  rw [b_final hn] at hb
  unfold finalReg ind at hb
  change (if i.val=m then 0 else i.val+1) < (if j.val=m then 0 else j.val+1)
  split_ifs at hb ⊢ <;> omega

theorem final_cartan {n m} (hn : m+2=n) :
    ast n m = cartanOfB (bst n m) := by
  funext i j
  have hi := i.isLt
  have hj := j.isLt
  rw [a_final hn, cartanOfB, b_final hn]
  simp only [finalReg, ind, ← Fin.val_inj]
  split_ifs <;> norm_num at * <;> omega

theorem cst_small {n m} (i j : Fin n) :
    cst n m i j = -1 ∨ cst n m i j = 0 ∨ cst n m i j = 1 := by
  unfold cst ind
  split_ifs <;> decide

theorem acyc_part (n : Nat) (hn : 3 ≤ n) :
    ∃ ks : List (Fin n),
      IsSignCoherentSeq (cycleB n) (idMat n) ks ∧
      let res := mutateSeq (cycleB n) (idMat n) ks
      IsAcyclic res.1 ∧
      (∀ i j : Fin n, res.2 i j = -1 ∨ res.2 i j = 0 ∨ res.2 i j = 1) ∧
      matMul (matMul (matTranspose res.2) (bgzCartan n)) res.2 = cartanOfB res.1 := by
  obtain ⟨ks, _, hs, hr, ha⟩ := prefix_states n hn (n-2) (by omega)
  refine ⟨ks, hs, ?_⟩
  rw [hr]
  exact ⟨final_acyclic (by omega), cst_small, ha.trans (final_cartan (by omega))⟩

def reindex {n} (e : Equiv.Perm (Fin n)) (A : Fin n → Fin n → Int) :
    Fin n → Fin n → Int :=
  fun i j => A (e.symm i) (e.symm j)

theorem reindex_mutB {n} (e : Equiv.Perm (Fin n)) (B : Fin n → Fin n → Int) (k : Fin n) :
    mutateB (reindex e B) (e k) = reindex e (mutateB B k) := by
  funext i j
  have hi : i = e k ↔ e.symm i = k := by
    constructor
    · intro h; simp [h]
    · intro h; simpa using congrArg e h
  have hj : j = e k ↔ e.symm j = k := by
    constructor
    · intro h; simp [h]
    · intro h; simpa using congrArg e h
  simp [mutateB, reindex, hi, hj]

theorem reindex_mutC {n} (e : Equiv.Perm (Fin n)) (B C : Fin n → Fin n → Int) (k : Fin n) :
    mutateC (reindex e B) (reindex e C) (e k) = reindex e (mutateC B C k) := by
  funext i j
  have hj : j = e k ↔ e.symm j = k := by
    constructor
    · intro h; simp [h]
    · intro h; simpa using congrArg e h
  simp [mutateC, reindex, hj]

theorem reindex_seq {n} (e : Equiv.Perm (Fin n)) (B C : Fin n → Fin n → Int) (ks : List (Fin n)) :
    mutateSeq (reindex e B) (reindex e C) (ks.map e) =
      (reindex e (mutateSeq B C ks).1, reindex e (mutateSeq B C ks).2) := by
  induction ks generalizing B C with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.map_cons, mutateSeq, reindex_mutB, reindex_mutC, ih]

theorem reindex_sc {n} (e : Equiv.Perm (Fin n)) (B C : Fin n → Fin n → Int) (ks : List (Fin n))
    (h : IsSignCoherentSeq B C ks) :
    IsSignCoherentSeq (reindex e B) (reindex e C) (ks.map e) := by
  induction ks generalizing B C with
  | nil => trivial
  | cons k ks ih =>
    rcases h with ⟨hc, ht⟩
    simp only [List.map_cons, IsSignCoherentSeq, reindex_mutB, reindex_mutC]
    refine ⟨?_, ih _ _ ht⟩
    rcases hc with h | h
    · left
      intro i
      simpa [reindex] using h (e.symm i)
    · right
      intro i
      simpa [reindex] using h (e.symm i)

theorem reindex_id {n} (e : Equiv.Perm (Fin n)) :
    reindex e (idMat n) = idMat n := by
  funext i j
  simp [reindex, idMat]

theorem cycle_group {n} [NeZero n] (hn : 3 ≤ n) (i j : Fin n) :
    cycleB n i j = ind (i+1=j) - ind (j+1=i) := by
  have hv : ((1 : Fin n).val) = 1 := by
    change 1 % n = 1
    exact Nat.mod_eq_of_lt (by omega)
  simp only [cycleB, ind, ← Fin.val_inj, Fin.val_add, hv]

def rotate {n} [NeZero n] (a : Fin n) : Equiv.Perm (Fin n) where
  toFun := fun i => i+a
  invFun := fun i => i-a
  left_inv := by intro i; exact add_sub_cancel_right i a
  right_inv := by intro i; exact sub_add_cancel i a

theorem reindex_cycle {n} [NeZero n] (hn : 3 ≤ n) (a : Fin n) :
    reindex (rotate a) (cycleB n) = cycleB n := by
  funext i j
  rw [reindex, cycle_group hn, cycle_group hn]
  change ind (i-a+1=j-a) - ind (j-a+1=i-a) = ind (i+1=j) - ind (j+1=i)
  have h₁ : i-a+1=j-a ↔ i+1=j := by
    constructor <;> intro h
    · calc
        i+1 = (i-a+1)+a := by abel
        _ = j := by rw [h]; abel
    · calc
        i-a+1 = (i+1)-a := by abel
        _ = j-a := by rw [h]
  have h₂ : j-a+1=i-a ↔ j+1=i := by
    constructor <;> intro h
    · calc
        j+1 = (j-a+1)+a := by abel
        _ = i := by rw [h]; abel
    · calc
        j-a+1 = (j+1)-a := by abel
        _ = i-a := by rw [h]
  rw [ind_congr _ _ h₁, ind_congr _ _ h₂]

theorem arc_group {n} [NeZero n] (a i : Fin n) (l : Nat) :
    cyclicArcVec n a l i = ind ((i-a).val < l) := by
  simp only [cyclicArcVec, ind, Fin.val_sub]
  have h : i.val+n-a.val = n-a.val+i.val := by have := a.isLt; omega
  rw [h]

theorem arc_base (n : Nat) (hn : 3 ≤ n) (l : Nat) (hl : 1 ≤ l) (hlt : l < n)
    (s : Int) (hs : s=1 ∨ s = -1) :
    ∃ (ks : List (Fin n)) (j : Fin n), ks.length ≤ l ∧
      IsSignCoherentSeq (cycleB n) (idMat n) ks ∧
      ∀ i, (mutateSeq (cycleB n) (idMat n) ks).2 i j = s * ind (i.val < l) := by
  let m := l-1
  have hm : m+2 ≤ n := by omega
  obtain ⟨ks, hlen, hsc, hr, _⟩ := prefix_states n hn m hm
  let k : Fin n := ⟨m, by omega⟩
  have hk : k.val = m := rfl
  have hc (i : Fin n) : cst n m i k = ind (i.val < l) := by
    rw [cst_col k hk]
    exact ind_congr _ _ (by dsimp [m]; omega)
  rcases hs with rfl | rfl
  · refine ⟨ks, k, by omega, hsc, ?_⟩
    intro i
    rw [hr, one_mul]
    exact hc i
  · refine ⟨ks ++ [k], k, by simp [hlen]; omega, ?_, ?_⟩
    · rw [sc_append, hr]
      exact ⟨hsc, Or.inl (cst_sign k hk), trivial⟩
    · intro i
      rw [seq_append, hr]
      change mutateC (bst n m) (cst n m) k i k = _
      rw [mutateC, if_pos rfl, hc]
      ring

theorem arc_part (n : Nat) (hn : 3 ≤ n) (a : Fin n) (l : Nat) (hl : 1 ≤ l) (hlt : l < n)
    (s : Int) (hs : s=1 ∨ s = -1) :
    ∃ (ks : List (Fin n)) (j : Fin n), ks.length ≤ l ∧
      IsSignCoherentSeq (cycleB n) (idMat n) ks ∧
      ∀ i, (mutateSeq (cycleB n) (idMat n) ks).2 i j = s * cyclicArcVec n a l i := by
  let _inst : NeZero n := ⟨by omega⟩
  let e : Equiv.Perm (Fin n) := rotate a
  obtain ⟨ks, j, hlen, hsc, hc⟩ := arc_base n hn l hl hlt s hs
  have he : reindex e (cycleB n) = cycleB n := reindex_cycle hn a
  have hE := reindex_seq e (cycleB n) (idMat n) ks
  rw [he, reindex_id] at hE
  have hS := reindex_sc e _ _ ks hsc
  rw [he, reindex_id] at hS
  refine ⟨ks.map e, e j, by simpa using hlen, hS, ?_⟩
  intro i
  rw [hE]
  simp only [reindex, Equiv.symm_apply_apply, hc, arc_group]
  rfl


theorem val_one' {n} [NeZero n] (hn : 3 ≤ n) : (1 : Fin n).val = 1 := by
  change 1 % n = 1
  exact Nat.mod_eq_of_lt (by omega)

theorem succ_val {n} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    (i+1).val = (i.val+1)%n := by rw [Fin.val_add, val_one' hn]

abbrev desc {n} [NeZero n] (v : Fin n → Int) (i : Fin n) : Prop :=
  v i = 1 ∧ v (i+1) = 0

theorem quad_desc {n} [NeZero n] (hn : 3 ≤ n) (v : Fin n → Int)
    (hv : ∀ i, v i=0 ∨ v i=1) :
    cycleQuadForm (by omega) v = ∑ i, if desc v i then (1 : Int) else 0 := by
  classical
  rw [cycleQuadForm, finSum_eq]
  apply Finset.sum_congr rfl
  intro i _
  have hsucc : (⟨(i.val+1)%n, Nat.mod_lt _ (by omega)⟩ : Fin n) = i+1 :=
    Fin.ext (succ_val hn i).symm
  rw [hsucc]
  rcases hv i with h | h <;> rcases hv (i+1) with h' | h' <;>
    simp [desc, h, h']

theorem quad_unique {n} [NeZero n] (hn : 3 ≤ n) (v : Fin n → Int)
    (hv : ∀ i, v i=0 ∨ v i=1) :
    cycleQuadForm (by omega) v = 1 ↔ ∃ d : Fin n, ∀ i, desc v i ↔ i=d := by
  classical
  rw [quad_desc hn v hv, Finset.sum_boole]
  constructor
  · intro h
    have hc : (Finset.univ.filter (desc v)).card = 1 := by exact_mod_cast h
    rcases Finset.card_eq_one.mp hc with ⟨d, hd⟩
    refine ⟨d, fun i => ?_⟩
    have hh := congrArg (fun S : Finset (Fin n) => i ∈ S) hd
    simpa using iff_of_eq hh
  · rintro ⟨d, hd⟩
    have hh : Finset.univ.filter (desc v) = {d} := by
      ext i
      simp [hd i]
    rw [hh]
    simp

theorem monotone_adj {n} (w : Fin n → Int)
    (h : ∀ i j : Fin n, j.val = i.val+1 → w i ≤ w j) : Monotone w := by
  cases n with
  | zero => intro i; exact Fin.elim0 i
  | succ n =>
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    exact h i.castSucc i.succ rfl

theorem tail_arc {n} [NeZero n] (x t : Fin n) :
    (x-t).val < n-t.val ↔ t.val ≤ x.val := by
  have hx := x.isLt
  have ht := t.isLt
  rw [Fin.val_sub]
  by_cases hh : t.val ≤ x.val
  · have he : n-t.val+x.val = (x.val-t.val)+n := by omega
    rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

theorem arc_of_desc {n} [NeZero n] (hn : 3 ≤ n) (v : Fin n → Int)
    (hv : ∀ i, v i=0 ∨ v i=1) (d : Fin n) (hd : ∀ i, desc v i ↔ i=d) :
    ∃ a : Fin n, ∃ l : Nat, 1 ≤ l ∧ l < n ∧ v = cyclicArcVec n a l := by
  classical
  let b := d+1
  let w : Fin n → Int := fun i => v (i+b)
  have hvw (i : Fin n) : w i=0 ∨ w i=1 := hv _
  have hdd := (hd d).2 rfl
  have hw0 : w 0 = 0 := by simpa [w,b] using hdd.2
  let z : Fin n := ⟨n-1, by omega⟩
  have hzval : z.val=n-1 := rfl
  have hz : z+1=0 := by
    apply Fin.ext
    rw [succ_val hn, hzval]
    have hh : n-1+1=n := by omega
    simp [hh]
  have hz' : z+b=d := by
    dsimp [b]
    calc
      z+(d+1) = d+(z+1) := by abel
      _ = d := by rw [hz, add_zero]
  have hwz : w z=1 := by simpa [w,hz'] using hdd.1
  have hmon : Monotone w := by
    apply monotone_adj
    intro i j hij
    have hj : j = i+1 := by
      apply Fin.ext
      rw [succ_val hn, Nat.mod_eq_of_lt (by have := j.isLt; omega), hij]
    by_contra h
    have hI : w i=1 := by rcases hvw i with h'|h' <;> rcases hvw j with h''|h'' <;> omega
    have hJ : w j=0 := by rcases hvw i with h'|h' <;> rcases hvw j with h''|h'' <;> omega
    have hdrop : desc v (i+b) := by
      refine ⟨hI, ?_⟩
      change v (j+b) = 0 at hJ
      rwa [hj, add_right_comm] at hJ
    have he := (hd _).1 hdrop
    have he' : i+1=0 := by
      have haux : (i+1)+d=d := by
        calc
          (i+1)+d = i+b := by dsimp [b]; abel
          _ = d := he
      exact add_right_cancel (show (i+1)+d=0+d by simpa using haux)
    have hv' := congrArg Fin.val he'
    rw [succ_val hn, Nat.mod_eq_of_lt (by have := j.isLt; omega)] at hv'
    simp at hv'
  let S := Finset.univ.filter (fun i : Fin n => w i=1)
  have hS : S.Nonempty := ⟨z, by simp [S, hwz]⟩
  let t := S.min' hS
  have ht : w t=1 := by
    have h := Finset.min'_mem S hS
    simpa [S, t] using h
  have ht0 : t.val ≠ 0 := by
    intro h
    have he : t=0 := Fin.ext (by simpa using h)
    rw [he, hw0] at ht
    omega
  have hth (i : Fin n) : w i=1 ↔ t.val ≤ i.val := by
    constructor
    · intro hi
      exact Finset.min'_le S i (by simp [S, hi])
    · intro hi
      have hh := hmon (show t ≤ i from hi)
      rcases hvw i with h|h <;> omega
  let a := t+b
  refine ⟨a, n-t.val, by have := t.isLt; omega, by omega, ?_⟩
  funext i
  let x := i-b
  have hx : w x=v i := by simp [w,x]
  have ha : i-a=x-t := by dsimp [a,x]; abel
  rw [← hx, arc_group, ha]
  rw [ind_congr _ _ (tail_arc x t)]
  by_cases h : t.val ≤ x.val
  · have hh := (hth x).2 h
    simp [ind, h, hh]
  · have hh : w x=0 := by
      rcases hvw x with he|he
      · exact he
      · exact False.elim (h ((hth x).1 he))
    simp [ind, h, hh]

theorem desc_of_arc {n} [NeZero n] (hn : 3 ≤ n) (a : Fin n) (l : Nat)
    (hl : 1 ≤ l) (hlt : l < n) :
    ∃ d : Fin n, ∀ i, desc (cyclicArcVec n a l) i ↔ i=d := by
  let t : Fin n := ⟨l-1, by omega⟩
  let d := t+a
  refine ⟨d, fun i => ?_⟩
  let x := i-a
  have hh : (i+1)-a = x+1 := by dsimp [x]; abel
  unfold desc
  rw [arc_group, arc_group, hh]
  change (ind (x.val < l)=1 ∧ ind ((x+1).val < l)=0) ↔ i=d
  have hid : i=d ↔ x.val=l-1 := by
    constructor
    · intro h
      have he : x=t := by simp [x,h,d]
      exact congrArg Fin.val he
    · intro h
      have he : x=t := Fin.ext h
      calc
        i = x+a := by simp [x]
        _ = d := by rw [he]
  rw [hid, succ_val hn]
  have hx := x.isLt
  by_cases h : x.val+1 < n
  · rw [Nat.mod_eq_of_lt h]
    unfold ind
    split_ifs <;> omega
  · have he : x.val+1=n := by omega
    rw [he, Nat.mod_self]
    unfold ind
    split_ifs <;> omega

theorem quad_positive (n : Nat) (hn : 3 ≤ n) (v : Fin n → Int)
    (hv : ∀ i, v i=0 ∨ v i=1) :
    cycleQuadForm (by omega) v=1 ↔
      ∃ a : Fin n, ∃ l : Nat, 1 ≤ l ∧ l < n ∧ v=cyclicArcVec n a l := by
  let _inst : NeZero n := ⟨by omega⟩
  rw [quad_unique hn v hv]
  constructor
  · rintro ⟨d, hd⟩
    exact arc_of_desc hn v hv d hd
  · rintro ⟨a,l,hl,hlt,rfl⟩
    exact desc_of_arc hn a l hl hlt

theorem quad_neg {n} (hn : 0 < n) (v : Fin n → Int) :
    cycleQuadForm hn (fun i => -v i) = cycleQuadForm hn v := by
  simp only [cycleQuadForm, neg_mul_neg]

theorem quad_part (n : Nat) (hn : 3 ≤ n) :
    cycleQuadForm (by omega : 0 < n) (fun _ => 1) = 0 ∧
      (∀ (v : Fin n → Int), (∀ i : Fin n, v i = 0 ∨ v i = 1) →
        (cycleQuadForm (by omega : 0 < n) v = 1 ↔
          ∃ (a : Fin n) (l : Nat), 1 ≤ l ∧ l < n ∧ v = cyclicArcVec n a l)) ∧
      (∀ (v : Fin n → Int), (∀ i : Fin n, v i = 0 ∨ v i = -1) →
        (cycleQuadForm (by omega : 0 < n) v = 1 ↔
          ∃ (a : Fin n) (l : Nat), 1 ≤ l ∧ l < n ∧
            v = fun i => -(cyclicArcVec n a l i))) := by
  refine ⟨?_, quad_positive n hn, ?_⟩
  · simp [cycleQuadForm, finSum_eq]
  · intro v hv
    let u : Fin n → Int := fun i => -v i
    have hu (i : Fin n) : u i=0 ∨ u i=1 := by
      rcases hv i with h|h <;> simp [u,h]
    have hq : cycleQuadForm (by omega : 0 < n) u = cycleQuadForm (by omega : 0 < n) v :=
      quad_neg (by omega) v
    rw [← hq, quad_positive n hn u hu]
    constructor
    · rintro ⟨a,l,hl,hlt,he⟩
      refine ⟨a,l,hl,hlt,?_⟩
      funext i
      have h := congrFun he i
      change -v i=cyclicArcVec n a l i at h
      omega
    · rintro ⟨a,l,hl,hlt,he⟩
      refine ⟨a,l,hl,hlt,?_⟩
      funext i
      have h := congrFun he i
      change -v i=cyclicArcVec n a l i
      omega

end OMA.Aux_mo_241592

open OMA.S_mo_241592 OMA.Aux_mo_241592

theorem OMA.solution : type_of% @OMA.S_mo_241592.main := by
  refine ⟨?_, acyc_part, arc_part, quad_part⟩
  intro n B h
  refine ⟨?_, seq_basis B h, seq_change B h⟩
  intro C k
  exact ⟨skew_mut h k, mutateB_invol B k, mutateC_invol B C k⟩
