import OMAStatements.S_mo_424601
/- References:
Per Alexandersson, Bijection between forests and skew SYT + Cyclic sieving, 2022, https://mathoverflow.net/questions/424601
Stefan Kluge, Cyclic sieving for two families of non-crossing graphs, 2011, https://combinatorics.cis.strath.ac.uk/fpsac2011/proceedings/dmAO0169.pdf
-/

open private OMA.S_mo_424601.Cells OMA.S_mo_424601.isStandard OMA.S_mo_424601.majorIndex
  OMA.S_mo_424601.tableauPolynomial OMA.S_mo_424601.qInteger OMA.S_mo_424601.qChoose
  from OMAStatements.S_mo_424601

namespace Mo424601

open Polynomial

private noncomputable def factor (k : ℕ) : Polynomial ℂ := 1 - X ^ k

private lemma factor_ne {k : ℕ} (hk : 0 < k) : factor k ≠ 0 := by
  intro he
  have h : (factor k).eval 0 = 0 := by simp [he]
  simp [factor, zero_pow (Nat.ne_of_gt hk)] at h

private noncomputable def fac : ℕ → Polynomial ℂ
  | 0 => 1
  | k + 1 => fac k * factor (k + 1)

private lemma fac_ne (k : ℕ) : fac k ≠ 0 := by
  induction k with
  | zero => simp [fac]
  | succ k ih => exact mul_ne_zero ih (factor_ne (Nat.succ_pos _))

private lemma qChoose_zero (k : ℕ) : OMA.S_mo_424601.qChoose k 0 = 1 := by
  cases k <;> rfl

private lemma qChoose_gt {m k : ℕ} (h : m < k) : OMA.S_mo_424601.qChoose m k = 0 := by
  induction m generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => rfl
  | succ m ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp [OMA.S_mo_424601.qChoose, ih (k := k + 1) (by omega), ih (k := k) (by omega)]

private lemma qChoose_diag (k : ℕ) : OMA.S_mo_424601.qChoose k k = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [OMA.S_mo_424601.qChoose, qChoose_gt (Nat.lt_succ_self k), ih]

private lemma fac_choose (a b : ℕ) :
    fac a * fac b * OMA.S_mo_424601.qChoose (a + b) b = fac (a + b) := by
  induction a generalizing b with
  | zero => simp [fac, qChoose_diag]
  | succ a ih =>
    induction b with
    | zero => simp [fac, qChoose_zero]
    | succ b ihb =>
      have he : a + 1 + (b + 1) = (a + (b + 1)) + 1 := by omega
      have he' : a + (b + 1) = a + 1 + b := by omega
      have hs : a + (b + 1) - b = a + 1 := by omega
      calc
        fac (a + 1) * fac (b + 1) * OMA.S_mo_424601.qChoose (a + 1 + (b + 1)) (b + 1)
            = factor (a + 1) * (fac a * fac (b + 1) * OMA.S_mo_424601.qChoose (a + (b + 1)) (b + 1)) +
              X ^ (a + 1) * factor (b + 1) *
                (fac (a + 1) * fac b * OMA.S_mo_424601.qChoose (a + 1 + b) b) := by
                  conv_lhs => rw [he, OMA.S_mo_424601.qChoose, hs]
                  conv_lhs => arg 2; arg 2; rw [he']
                  simp only [fac]
                  ring
        _ = fac (a + 1 + (b + 1)) := by
          rw [ih, ihb, he', he, fac, he']
          have hpow : X ^ (a + 1 + (b + 1)) = (X : Polynomial ℂ) ^ (a + 1) * X ^ (b + 1) :=
            pow_add _ _ _
          rw [show a + 1 + b + 1 = a + 1 + (b + 1) by omega]
          simp only [factor, hpow]
          ring

private lemma qChoose_top (a b : ℕ) :
    factor (a + 1) * OMA.S_mo_424601.qChoose (a + b + 1) b =
      factor (a + b + 1) * OMA.S_mo_424601.qChoose (a + b) b := by
  have h := fac_choose (a + 1) b
  rw [show a + 1 + b = a + b + 1 by omega] at h
  change (fac a * factor (a + 1)) * fac b * _ = fac (a + b) * factor (a + b + 1) at h
  apply mul_left_cancel₀ (mul_ne_zero (fac_ne a) (fac_ne b))
  linear_combination h - factor (a + b + 1) * fac_choose a b

private lemma qChoose_step (a b : ℕ) :
    factor (b + 1) * OMA.S_mo_424601.qChoose (a + b + 1) (b + 1) =
      factor (a + 1) * OMA.S_mo_424601.qChoose (a + b + 1) b := by
  have h := fac_choose a (b + 1)
  have h' := fac_choose (a + 1) b
  rw [show a + (b + 1) = a + b + 1 by omega] at h
  rw [show a + 1 + b = a + b + 1 by omega] at h'
  change fac a * (fac b * factor (b + 1)) * _ = _ at h
  change (fac a * factor (a + 1)) * fac b * _ = _ at h'
  apply mul_left_cancel₀ (mul_ne_zero (fac_ne a) (fac_ne b))
  linear_combination h - h'

private lemma factor_qInteger (k : ℕ) :
    factor k = (1 - X) * OMA.S_mo_424601.qInteger k := by
  unfold factor OMA.S_mo_424601.qInteger
  linear_combination geom_sum_mul (X : Polynomial ℂ) k

-- Multiplication by the two adjacent Gaussian factors gives the forest quotient
-- as a polynomial. The same adjacency identity handles the common roots.
private lemma forest_from_gauss (n : ℕ) (hn : 2 ≤ n) :
    let A := OMA.S_mo_424601.qChoose (3 * n) n
    let B := OMA.S_mo_424601.qChoose (3 * n) (n - 2)
    let C := OMA.S_mo_424601.qChoose (3 * n + 1) n
    let F := A - X ^ (n + 2) * B
    OMA.S_mo_424601.qInteger (2 * n + 2) * F = OMA.S_mo_424601.qInteger (n + 2) * C ∧
      ∀ z : ℂ, (z ^ n = 1 ∨ z ^ (n + 2) = 1) →
        (A - B).eval z = F.eval z := by
  dsimp only
  have htop : factor (2 * n + 1) * OMA.S_mo_424601.qChoose (3 * n + 1) n =
      factor (3 * n + 1) * OMA.S_mo_424601.qChoose (3 * n) n := by
    convert qChoose_top (2 * n) n using 2 <;> congr 1 <;> omega
  have h1 : factor n * OMA.S_mo_424601.qChoose (3 * n) n =
      factor (2 * n + 1) * OMA.S_mo_424601.qChoose (3 * n) (n - 1) := by
    convert qChoose_step (2 * n) (n - 1) using 2 <;> congr 1 <;> omega
  have h2 : factor (n - 1) * OMA.S_mo_424601.qChoose (3 * n) (n - 1) =
      factor (2 * n + 2) * OMA.S_mo_424601.qChoose (3 * n) (n - 2) := by
    convert qChoose_step (2 * n + 1) (n - 2) using 2 <;> congr 1 <;> omega
  have hadj : factor n * factor (n - 1) * OMA.S_mo_424601.qChoose (3 * n) n =
      factor (2 * n + 1) * factor (2 * n + 2) * OMA.S_mo_424601.qChoose (3 * n) (n - 2) := by
    linear_combination factor (n - 1) * h1 + factor (2 * n + 1) * h2
  constructor
  · have hfactor : factor (2 * n + 1) * factor (2 * n + 2) =
        factor (n + 2) * factor (3 * n + 1) + X ^ (n + 2) * factor n * factor (n - 1) := by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      unfold factor
      rw [show 2 * (k + 2) + 1 = k * 2 + 5 by omega,
          show 2 * (k + 2) + 2 = k * 2 + 6 by omega,
          show k + 2 + 2 = k + 4 by omega,
          show 3 * (k + 2) + 1 = k * 3 + 7 by omega,
          show k + 2 - 1 = k + 1 by omega]
      simp only [pow_add, pow_mul]
      ring
    have hq : factor (2 * n + 2) * (OMA.S_mo_424601.qChoose (3 * n) n -
        X ^ (n + 2) * OMA.S_mo_424601.qChoose (3 * n) (n - 2)) =
        factor (n + 2) * OMA.S_mo_424601.qChoose (3 * n + 1) n := by
      apply mul_left_cancel₀ (factor_ne (show 0 < 2 * n + 1 by omega))
      linear_combination OMA.S_mo_424601.qChoose (3 * n) n * hfactor +
        X ^ (n + 2) * hadj - factor (n + 2) * htop
    rw [factor_qInteger, factor_qInteger] at hq
    apply mul_left_cancel₀ (by simpa [factor] using factor_ne (k := 1) (by omega))
    linear_combination hq
  · intro z hz
    simp only [eval_sub, eval_mul, eval_pow, eval_X]
    suffices h : z ^ (n + 2) = 1 ∨ (OMA.S_mo_424601.qChoose (3 * n) (n - 2)).eval z = 0 by
      rcases h with h | h <;> rw [h] <;> ring
    rcases hz with hn' | hn'
    · by_cases hz2 : z ^ 2 = 1
      · left
        simp [pow_add, hn', hz2]
      · right
        have hz1 : z ≠ 1 := by
          intro he
          simp [he] at hz2
        have he := congrArg (eval z) hadj
        simp only [eval_mul, factor, eval_sub, eval_one, eval_pow, eval_X, hn', sub_self,
          zero_mul] at he
        rw [show 2 * n + 1 = n + n + 1 by omega, show 2 * n + 2 = n + n + 2 by omega]
          at he
        simp only [pow_add, hn', one_mul, pow_one] at he
        exact ((mul_eq_zero.mp he.symm).resolve_left
          (mul_ne_zero (sub_ne_zero.mpr (Ne.symm hz1)) (sub_ne_zero.mpr (Ne.symm hz2))))
    · exact Or.inl hn'

private lemma forest_one :
    OMA.S_mo_424601.qInteger 4 * OMA.S_mo_424601.qChoose 3 1 = OMA.S_mo_424601.qInteger 3 * OMA.S_mo_424601.qChoose 4 1 := by
  simp [OMA.S_mo_424601.qInteger, OMA.S_mo_424601.qChoose, Finset.sum_range_succ]
  ring

open Finset

private abbrev Word (m : ℕ) := Fin m → Bool

private def bottom {m : ℕ} (w : Word m) : ℕ :=
  ∑ i, if w i then 1 else 0

private def prev {m : ℕ} (i : Fin m) : Fin m :=
  ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩

private def maj {m : ℕ} (w : Word m) : ℕ :=
  ∑ i : Fin m, if 0 < i.val ∧ w (prev i) = false ∧ w i = true then i.val else 0

private lemma bottom_snoc {m : ℕ} (w : Word m) (b : Bool) :
    bottom (Fin.snoc (α := fun _ => Bool) w b) = bottom w + (if b then 1 else 0) := by
  unfold bottom
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

private lemma maj_snoc {m : ℕ} (w : Word m) (b : Bool) :
    maj (Fin.snoc (α := fun _ => Bool) w b) = maj w +
      (if 0 < m ∧ (Fin.snoc (α := fun _ => Bool) w b) (prev (Fin.last m)) = false
          ∧ b = true then m else 0) := by
  have hp (i : Fin m) : prev i.castSucc = (prev i).castSucc := Fin.ext rfl
  simp only [maj, Fin.sum_univ_castSucc, hp, Fin.snoc_castSucc, Fin.snoc_last,
    Fin.val_castSucc, Fin.val_last]

private lemma maj_snoc_false {m : ℕ} (w : Word m) :
    maj (Fin.snoc (α := fun _ => Bool) w false) = maj w := by
  simp [maj_snoc]

private lemma maj_snoc_snoc_true {m : ℕ} (w : Word m) (b : Bool) :
    maj (Fin.snoc (α := fun _ => Bool) (Fin.snoc (α := fun _ => Bool) w b) true) =
      maj (Fin.snoc (α := fun _ => Bool) w b) + (if b = false then m + 1 else 0) := by
  have hp : prev (Fin.last (m + 1)) = (Fin.last m).castSucc := Fin.ext (by simp [prev])
  simp [maj_snoc, hp]

private noncomputable def wt {m : ℕ} (k : ℕ) (w : Word m) : Polynomial ℂ :=
  if bottom w = k then X ^ maj w else 0

private noncomputable def wordSum (m k : ℕ) : Polynomial ℂ :=
  ∑ w : Word m, wt k w

private noncomputable def endSum (m k : ℕ) : Polynomial ℂ :=
  ∑ w : Word m, wt k (Fin.snoc (α := fun _ => Bool) w true)

private lemma sum_snoc {M : Type*} [AddCommMonoid M] {m : ℕ} (f : Word (m + 1) → M) :
    ∑ w, f w = (∑ w : Word m, f (Fin.snoc (α := fun _ => Bool) w false)) +
      ∑ w : Word m, f (Fin.snoc (α := fun _ => Bool) w true) := by
  let e := Fin.snocEquiv (n := m) (fun _ => Bool)
  calc
    ∑ w, f w = ∑ p : Bool × Word m, f (e p) := (Equiv.sum_comp e f).symm
    _ = _ := by rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm]; rfl

private lemma wt_snoc_false {m : ℕ} (k : ℕ) (w : Word m) :
    wt k (Fin.snoc (α := fun _ => Bool) w false) = wt k w := by
  simp [wt, bottom_snoc, maj_snoc_false]

private lemma wordSum_succ (m k : ℕ) :
    wordSum (m + 1) k = wordSum m k + endSum m k := by
  unfold wordSum endSum
  rw [sum_snoc]
  simp only [wt_snoc_false]

private lemma endSum_zero (m : ℕ) : endSum m 0 = 0 := by
  simp [endSum, wt, bottom_snoc]

private lemma endSum_succ (m k : ℕ) :
    endSum (m + 1) (k + 1) = endSum m k + X ^ (m + 1) * wordSum m k := by
  unfold endSum wordSum
  rw [sum_snoc, Finset.mul_sum, add_comm]
  congr 1
  · apply Finset.sum_congr rfl
    intro w _
    simp [wt, bottom_snoc, maj_snoc_snoc_true]
  · apply Finset.sum_congr rfl
    intro w _
    simp [wt, bottom_snoc, maj_snoc_snoc_true, maj_snoc_false, pow_add, mul_ite, mul_comm]

private lemma wordSum_zero (k : ℕ) :
    wordSum 0 k = if k = 0 then 1 else 0 := by
  by_cases h : k = 0
  · subst k
    simp [wordSum, wt, bottom, maj]
  · simp [wordSum, wt, bottom, h, Ne.symm h]

private lemma endSum_base (k : ℕ) :
    endSum 0 k = if k = 1 then 1 else 0 := by
  have hB (w : Word 0) : bottom (Fin.snoc (α := fun _ => Bool) w true) = 1 := by
    rw [bottom_snoc]
    simp [bottom]
  have hM (w : Word 0) : maj (Fin.snoc (α := fun _ => Bool) w true) = 0 := by
    rw [maj_snoc]
    simp [maj]
  unfold endSum wt
  by_cases h : k = 1
  · subst k
    simp [hB, hM]
  · simp [hB, h, Ne.symm h]

private lemma qChoose_sym (a b : ℕ) : OMA.S_mo_424601.qChoose (a + b) b = OMA.S_mo_424601.qChoose (a + b) a := by
  have h := fac_choose b a
  rw [Nat.add_comm b a, mul_comm (fac b) (fac a)] at h
  exact mul_left_cancel₀ (mul_ne_zero (fac_ne a) (fac_ne b)) ((fac_choose a b).trans h.symm)

private lemma qChoose_alt (m k : ℕ) (h : k ≤ m) :
    OMA.S_mo_424601.qChoose (m + 1) (k + 1) = OMA.S_mo_424601.qChoose m k + X ^ (k + 1) * OMA.S_mo_424601.qChoose m (k + 1) := by
  obtain ⟨a, rfl⟩ : ∃ a, m = a + k := ⟨m-k, by omega⟩
  cases a with
  | zero => simp [qChoose_diag, qChoose_gt (Nat.lt_succ_self k)]
  | succ a =>
    have h₁ : OMA.S_mo_424601.qChoose (a + 1 + k + 1) (k + 1) = OMA.S_mo_424601.qChoose (a + 1 + k + 1) (a + 1) := by
      simpa [Nat.add_assoc] using qChoose_sym (a + 1) (k + 1)
    have h₂ : OMA.S_mo_424601.qChoose (a + 1 + k) k = OMA.S_mo_424601.qChoose (a + 1 + k) (a + 1) :=
      qChoose_sym (a + 1) k
    have h₃ : OMA.S_mo_424601.qChoose (a + 1 + k) (k + 1) = OMA.S_mo_424601.qChoose (a + 1 + k) a := by
      simpa [show a + (k + 1) = a + 1 + k by omega] using qChoose_sym a (k + 1)
    rw [h₁, h₂, h₃, OMA.S_mo_424601.qChoose, show a + 1 + k - a = k + 1 by omega]

-- Track the total weight and the weight of words ending in a bottom-row entry.
private lemma wordSum_endSum_choose (m : ℕ) :
    (∀ k, wordSum m k = OMA.S_mo_424601.qChoose m k) ∧
      (∀ k, endSum m (k + 1) = X ^ (m - k) * OMA.S_mo_424601.qChoose m k) := by
  induction m with
  | zero =>
    constructor
    · intro k
      cases k <;> simp [wordSum_zero, OMA.S_mo_424601.qChoose]
    · intro k
      cases k <;> simp [endSum_base, OMA.S_mo_424601.qChoose]
  | succ m ih =>
    rcases ih with ⟨hw, he⟩
    constructor
    · intro k
      rw [wordSum_succ, hw]
      cases k with
      | zero => simp [endSum_zero, qChoose_zero]
      | succ k => rw [he, OMA.S_mo_424601.qChoose]
    · intro k
      rw [endSum_succ, hw]
      cases k with
      | zero => simp [endSum_zero, qChoose_zero]
      | succ k =>
        rw [he]
        by_cases h : k ≤ m
        · rw [qChoose_alt _ _ h, show m + 1 - (k + 1) = m - k by omega, mul_add, ← mul_assoc,
              ← pow_add, show m - k + (k + 1) = m + 1 by omega]
        · simp [qChoose_gt (show m < k by omega), qChoose_gt (show m < k + 1 by omega),
            qChoose_gt (show m + 1 < k + 1 by omega)]

private lemma wordSum_choose (m k : ℕ) : wordSum m k = OMA.S_mo_424601.qChoose m k :=
  (wordSum_endSum_choose m).1 k

private lemma wordSum_filter (m k : ℕ) :
    ∑ w : Word m with bottom w = k, (X : Polynomial ℂ) ^ maj w = OMA.S_mo_424601.qChoose m k := by
  rw [Finset.sum_filter]
  exact wordSum_choose m k

private def before {m : ℕ} (k : ℕ) : Finset (Fin m) :=
  Finset.univ.filter (fun i => i.val < k)

private lemma mem_before {m k : ℕ} {i : Fin m} :
    i ∈ before k ↔ i.val < k := by simp [before]

private lemma before_succ {m : ℕ} (j : Fin m) :
    before (j.val + 1) = insert j (before j.val) := by
  ext i
  simp only [mem_before, Finset.mem_insert, Fin.ext_iff]
  omega

private lemma card_before {m : ℕ} (k : ℕ) (hk : k ≤ m) :
    (before (m := m) k).card = k := by
  induction k with
  | zero => simp [before]
  | succ k ih =>
    let j : Fin m := ⟨k, by omega⟩
    rw [show k + 1 = j.val + 1 by rfl, before_succ, Finset.card_insert_of_notMem,
      ih (by omega)]
    simp [mem_before]

private def step (b : Bool) : ℤ := if b then -1 else 1

private def height {m : ℕ} (w : Word m) (k : ℕ) : ℤ :=
  ∑ i ∈ before k, step (w i)

private lemma height_zero {m : ℕ} (w : Word m) : height w 0 = 0 := by
  simp [height, before]

private lemma height_succ {m : ℕ} (w : Word m) (j : Fin m) :
    height w (j.val + 1) = height w j.val + step (w j) := by
  rw [height, before_succ, Finset.sum_insert (by simp [mem_before]), add_comm]
  rfl

private lemma height_card {m : ℕ} (w : Word m) (k : ℕ) (hk : k ≤ m) :
    height w k = (k : ℤ) - 2 * (((before k).filter (fun i => w i = true)).card : ℤ) := by
  have hcount : (((before k).filter (fun i => w i = true)).card : ℤ) =
      ∑ i ∈ before k, (if w i then 1 else 0 : ℤ) := by
    rw [← Finset.sum_filter]
    simp
  have hall : (k : ℤ) = ∑ _ ∈ before (m := m) k, (1 : ℤ) := by simp [card_before k hk]
  rw [hcount, Finset.mul_sum, hall, ← Finset.sum_sub_distrib]
  unfold height
  apply Finset.sum_congr rfl
  intro i _
  cases w i <;> rfl

private lemma bottom_card {m : ℕ} (w : Word m) :
    bottom w = (Finset.univ.filter (fun i => w i = true)).card := by
  simp [bottom]

private lemma height_end {m : ℕ} (w : Word m) :
    height w m = (m : ℤ) - 2 * (bottom w : ℤ) := by
  have h : before (m := m) m = Finset.univ := by
    ext i
    simp [mem_before, i.isLt]
  rw [height_card w m le_rfl, h, bottom_card]

private lemma height_update {m : ℕ} (w : Word m) (j : Fin m) (b : Bool) (k : ℕ) :
    height (Function.update w j b) k =
      height w k + if j.val < k then step b - step (w j) else 0 := by
  classical
  unfold height
  by_cases hj : j.val < k
  · have hm : j ∈ before k := mem_before.mpr hj
    have hs : ∑ i ∈ (before k).erase j, step (Function.update w j b i) =
        ∑ i ∈ (before k).erase j, step (w i) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [if_pos hj, ← Finset.insert_erase hm,
      Finset.sum_insert (Finset.notMem_erase _ _), Finset.sum_insert (Finset.notMem_erase _ _),
      Function.update_self, hs]
    abel
  · rw [if_neg hj, add_zero]
    apply Finset.sum_congr rfl
    intro i hi
    have hn : i ≠ j := by
      rintro rfl
      exact hj (mem_before.mp hi)
    rw [Function.update_of_ne hn]

private lemma maj_update {m : ℕ} (w : Word m) (j : Fin m) (b : Bool)
    (hprevious : ∀ i : Fin m, i.val + 1 = j.val → w i = true)
    (hnext : ∀ i : Fin m, j.val + 1 = i.val → w i = false) :
    maj (Function.update w j b) = maj w := by
  unfold maj
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : 0 < i.val
  · have hp : (prev i).val + 1 = i.val := by
      change i.val - 1 + 1 = i.val
      omega
    by_cases hji : i = j
    · subst j
      have hn : prev i ≠ i := by
        intro hh
        have := congrArg Fin.val hh
        omega
      simp [Function.update_of_ne hn, hprevious _ hp]
    · rw [Function.update_of_ne hji]
      by_cases hpi : prev i = j
      · have hv : j.val + 1 = i.val := by simpa [hpi] using hp
        simp [hnext _ hv]
      · rw [Function.update_of_ne hpi]
  · simp [hi]

private def dips {m : ℕ} (w : Word m) (t : ℤ) : Prop :=
  ∃ k ≤ m, height w k < t

-- A first arrival at the minimum and a last departure from it are inverse pivots.
private def FirstLowest {m : ℕ} (w : Word m) (j : Fin m) : Prop :=
  (∀ k ≤ j.val, height w (j.val + 1) < height w k) ∧
  (∀ k ≤ m, height w (j.val + 1) ≤ height w k)

private def LastLowest {m : ℕ} (w : Word m) (j : Fin m) : Prop :=
  (∀ k ≤ m, height w j.val ≤ height w k) ∧
  (∀ k ≤ m, j.val < k → height w j.val < height w k)

private lemma first_unique {m : ℕ} {w : Word m} {i j : Fin m}
    (hi : FirstLowest w i) (hj : FirstLowest w j) : i = j := by
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with h | h | h
  · have := hj.1 (i.val + 1) (by omega)
    have := hi.2 (j.val + 1) (by omega)
    omega
  · exact h
  · have := hi.1 (j.val + 1) (by omega)
    have := hj.2 (i.val + 1) (by omega)
    omega

private lemma last_unique {m : ℕ} {w : Word m} {i j : Fin m}
    (hi : LastLowest w i) (hj : LastLowest w j) : i = j := by
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with h | h | h
  · have := hi.2 j.val (by omega) h
    have := hj.1 i.val (by omega)
    omega
  · exact h
  · have := hj.2 i.val (by omega) h
    have := hi.1 j.val (by omega)
    omega

private lemma minimum_exists {m : ℕ} (w : Word m) :
    ∃ k ≤ m, ∀ j ≤ m, height w k ≤ height w j := by
  obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image (Finset.range (m + 1)) (height w)
    (by simp)
  exact ⟨k, by simpa using hk, fun j hj => hmin j (by simpa using hj)⟩

private lemma first_exists {m : ℕ} {w : Word m} {t : ℤ}
    (ht : t ≤ 0) (hw : dips w t) : ∃ j, FirstLowest w j := by
  obtain ⟨a, ha, ham⟩ := minimum_exists w
  obtain ⟨b, hb, hbt⟩ := hw
  have han : height w a < 0 := by have := ham b hb; omega
  let S := (Finset.range (m + 1)).filter (fun k => height w k = height w a)
  have hs : S.Nonempty := ⟨a, by simp [S, ha]⟩
  let k := S.min' hs
  have hmem : k ≤ m ∧ height w k = height w a := by
    simpa [S] using S.min'_mem hs
  have hk : 0 < k := by
    by_contra hc
    have h0 : k = 0 := by omega
    rw [h0, height_zero] at hmem
    omega
  let j : Fin m := ⟨k - 1, by omega⟩
  have hj : j.val + 1 = k := by
    change k - 1 + 1 = k
    omega
  refine ⟨j, ?_, ?_⟩
  · intro i hi
    rw [hj, hmem.2]
    have him := ham i (by omega)
    by_contra hc
    have hie : height w i = height w a := by omega
    have hki : k ≤ i := Finset.min'_le S i (by simp [S, hie, show i ≤ m by omega])
    omega
  · intro i hi
    rw [hj, hmem.2]
    exact ham i hi

private lemma last_exists {m : ℕ} {w : Word m} (hw : 0 < height w m) :
    ∃ j, LastLowest w j := by
  obtain ⟨a, ha, ham⟩ := minimum_exists w
  have han : height w a ≤ 0 := by simpa [height_zero] using ham 0 (by omega)
  let S := (Finset.range (m + 1)).filter (fun k => height w k = height w a)
  have hs : S.Nonempty := ⟨a, by simp [S, ha]⟩
  let k := S.max' hs
  have hmem : k ≤ m ∧ height w k = height w a := by
    have hm : k ∈ S := S.max'_mem hs
    obtain ⟨hi, he⟩ := Finset.mem_filter.mp hm
    exact ⟨by simpa using hi, he⟩
  have hk : k < m := by
    by_contra hc
    have he : k = m := by omega
    rw [he] at hmem
    omega
  refine ⟨⟨k, hk⟩, ?_, ?_⟩
  · intro i hi
    exact hmem.2.trans_le (ham i hi)
  · intro i hi hki
    change k < i at hki
    change height w k < height w i
    rw [hmem.2]
    have him := ham i hi
    by_contra hc
    have hie : height w i = height w a := by omega
    have hik : i ≤ k := Finset.le_max' S i (by simp [S, hie, hi])
    omega

private lemma flip_up {m : ℕ} {w : Word m} {j : Fin m} (hj : FirstLowest w j) :
    let v := Function.update w j false
    w j = true ∧ LastLowest v j ∧ maj v = maj w ∧ bottom w = bottom v + 1 ∧
      ∀ t : ℤ, dips w t ↔ dips v (t + 1) := by
  intro v
  have hstep := height_succ w j
  have hlt := hj.1 j.val le_rfl
  have hw : w j = true := by cases h : w j <;> simp [h, step] at hstep ⊢ <;> omega
  simp only [hw, step, if_true] at hstep
  have hv (k : ℕ) : height v k = height w k + if j.val < k then 2 else 0 := by
    rw [height_update, hw]
    norm_num [step]
  have hp : LastLowest v j := by
    constructor
    · intro k hk
      rw [hv, hv, if_neg (lt_irrefl _)]
      by_cases he : j.val < k
      · have := hj.2 k hk
        rw [if_pos he]
        omega
      · have := hj.1 k (by omega)
        rw [if_neg he]
        omega
    · intro k hk he
      have := hj.2 k hk
      rw [hv, hv, if_neg (lt_irrefl _), if_pos he]
      omega
  have hmaj : maj v = maj w := by
    apply maj_update
    · intro i hi
      have h₁ := height_succ w i
      have h₂ := hj.1 i.val (by omega)
      rw [hi] at h₁
      cases he : w i <;> simp [he, step] at h₁ ⊢ <;> omega
    · intro i hi
      have h₁ := height_succ w i
      have h₂ := hj.2 (i.val + 1) (by omega)
      have h₁' : height w (i.val + 1) = height w (j.val + 1) + step (w i) := by
        rw [hi]
        exact h₁
      cases he : w i <;> simp [he, step] at h₁' ⊢ <;> omega
  have hbottom : bottom w = bottom v + 1 := by
    have he := hv m
    rw [if_pos j.isLt, height_end, height_end] at he
    omega
  refine ⟨hw, hp, hmaj, hbottom, fun t => ?_⟩
  have hpivot : height v j.val = height w (j.val + 1) + 1 := by
    rw [hv, if_neg (lt_irrefl _)]
    omega
  constructor
  · rintro ⟨k, hk, ht⟩
    have := hj.2 k hk
    exact ⟨j.val, by omega, by omega⟩
  · rintro ⟨k, hk, ht⟩
    have := hp.1 k hk
    exact ⟨j.val + 1, by omega, by omega⟩

private lemma flip_down {m : ℕ} {w : Word m} {j : Fin m} (hj : LastLowest w j) :
    let v := Function.update w j true
    w j = false ∧ FirstLowest v j ∧ maj v = maj w ∧ bottom v = bottom w + 1 := by
  intro v
  have hstep := height_succ w j
  have hlt := hj.2 (j.val + 1) (by omega) (by omega)
  have hw : w j = false := by cases h : w j <;> simp [h, step] at hstep ⊢ <;> omega
  simp only [hw, step, Bool.false_eq_true, if_false] at hstep
  have hv (k : ℕ) : height v k = height w k + if j.val < k then -2 else 0 := by
    rw [height_update, hw]
    norm_num [step]
  have hp : FirstLowest v j := by
    constructor
    · intro k hk
      have := hj.1 k (by omega)
      rw [hv, hv, if_pos (by omega), if_neg (by omega : ¬ j.val < k)]
      omega
    · intro k hk
      rw [hv, hv, if_pos (by omega)]
      by_cases he : j.val < k
      · have := hj.2 k hk he
        rw [if_pos he]
        omega
      · have := hj.1 k hk
        rw [if_neg he]
        omega
  have hmaj : maj v = maj w := by
    apply maj_update
    · intro i hi
      have h₁ := height_succ w i
      have h₂ := hj.1 i.val (by omega)
      rw [hi] at h₁
      cases he : w i <;> simp [he, step] at h₁ ⊢ <;> omega
    · intro i hi
      have h₁ := height_succ w i
      have h₂ := hj.2 (i.val + 1) (by omega) (by omega)
      have h₁' : height w (i.val + 1) = height w (j.val + 1) + step (w i) := by
        rw [hi]
        exact h₁
      cases he : w i <;> simp [he, step] at h₁' ⊢ <;> omega
  have hbottom : bottom v = bottom w + 1 := by
    have he := hv m
    rw [if_pos j.isLt, height_end, height_end] at he
    omega
  exact ⟨hw, hp, hmaj, hbottom⟩

private lemma update_back {m : ℕ} (w : Word m) (j : Fin m) (b : Bool) :
    Function.update (Function.update w j b) j (w j) = w := by
  funext i
  by_cases h : i = j
  · subst i
    simp
  · simp [Function.update_of_ne h]

open Classical in
-- Turning the step into the first minimum upward raises that minimum by one.
-- The step has no adjacent descent before or after the change.
private lemma reflect_sum (m k : ℕ) (hk : 2 * k < m) (t : ℤ) (ht : t ≤ 0) :
    ∑ w : Word m with bottom w = k + 1 ∧ dips w t, (X : Polynomial ℂ) ^ maj w =
      ∑ w : Word m with bottom w = k ∧ dips w (t + 1), (X : Polynomial ℂ) ^ maj w := by
  classical
  let S := (Finset.univ : Finset (Word m)).filter (fun w => bottom w = k + 1 ∧ dips w t)
  let T := (Finset.univ : Finset (Word m)).filter (fun w => bottom w = k ∧ dips w (t + 1))
  change ∑ w ∈ S, _ = ∑ w ∈ T, _
  have hs (w) (hw : w ∈ S) : bottom w = k + 1 ∧ dips w t := by simpa [S] using hw
  have ht' (w) (hw : w ∈ T) : bottom w = k ∧ dips w (t + 1) := by simpa [T] using hw
  have hf (w) (hw : w ∈ S) : ∃ j, FirstLowest w j := first_exists ht (hs w hw).2
  have hg (w) (hw : w ∈ T) : ∃ j, LastLowest w j := by
    apply last_exists
    rw [height_end, (ht' w hw).1]
    omega
  let f (w) (hw : w ∈ S) := Function.update w (hf w hw).choose false
  let g (w) (hw : w ∈ T) := Function.update w (hg w hw).choose true
  have hfmem (w) (hw : w ∈ S) : f w hw ∈ T := by
    have h := flip_up (hf w hw).choose_spec
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, (h.2.2.2.2 t).mp (hs w hw).2⟩
    have h' := h.2.2.2.1
    rw [(hs w hw).1] at h'
    exact Nat.succ.inj h'.symm
  have hgmem (w) (hw : w ∈ T) : g w hw ∈ S := by
    have h := flip_down (hg w hw).choose_spec
    have hu := flip_up h.2.1
    have he : Function.update (g w hw) (hg w hw).choose false = w := by
      simpa only [g, h.1] using update_back w (hg w hw).choose true
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · exact h.2.2.2.trans (congrArg (· + 1) (ht' w hw).1)
    · apply (hu.2.2.2.2 t).mpr
      change dips (Function.update (g w hw) (hg w hw).choose false) (t + 1)
      rw [he]
      exact (ht' w hw).2
  apply Finset.sum_bij' f g hfmem hgmem
  · intro w hw
    have h := flip_up (hf w hw).choose_spec
    have he := last_unique (hg _ (hfmem w hw)).choose_spec h.2.1
    change Function.update (f w hw) (hg _ (hfmem w hw)).choose true = w
    rw [he]
    simpa only [f, h.1] using update_back w (hf w hw).choose false
  · intro w hw
    have h := flip_down (hg w hw).choose_spec
    have he := first_unique (hf _ (hgmem w hw)).choose_spec h.2.1
    change Function.update (g w hw) (hf _ (hgmem w hw)).choose false = w
    rw [he]
    simpa only [g, h.1] using update_back w (hg w hw).choose true
  · intro w hw
    rw [show maj (f w hw) = maj w from (flip_up (hf w hw).choose_spec).2.2.1]

-- Encode a tableau by the row containing each label. To reconstruct it,
-- sort the labels in each row and place them from left to right.
private def rowSize (n : ℕ) (b : Bool) : ℕ := if b then n else 2 * n

private def cell {n : ℕ} (b : Bool) (j : Fin (rowSize n b)) : OMA.S_mo_424601.Cells n := by
  cases b
  · exact ⟨(0, ⟨j.val + 1, by have := j.isLt; change j.val < 2 * n at this; omega⟩),
      Or.inl ⟨rfl, by simp⟩⟩
  · exact ⟨(1, ⟨j.val, by have := j.isLt; change j.val < n at this; omega⟩),
      Or.inr ⟨rfl, j.isLt⟩⟩

private lemma cell_row {n : ℕ} (b : Bool) (j : Fin (rowSize n b)) :
    (cell b j).val.1.val = if b then 1 else 0 := by
  cases b <;> rfl

private lemma cell_col {n : ℕ} (b : Bool) (j : Fin (rowSize n b)) :
    (cell b j).val.2.val = j.val + if b then 0 else 1 := by
  cases b <;> rfl

private noncomputable def cellEquiv (n : ℕ) : (Σ b : Bool, Fin (rowSize n b)) ≃ OMA.S_mo_424601.Cells n :=
  Equiv.ofBijective (fun p => cell p.1 p.2) (by
    constructor
    · rintro ⟨b, i⟩ ⟨c, j⟩ he
      have hr := congrArg (fun a : OMA.S_mo_424601.Cells n => a.val.1.val) he
      change (cell b i).val.1.val = (cell c j).val.1.val at hr
      rw [cell_row, cell_row] at hr
      have hbc : b = c := by cases b <;> cases c <;> simp_all
      subst c
      have hc := congrArg (fun a : OMA.S_mo_424601.Cells n => a.val.2.val) he
      change (cell b i).val.2.val = (cell b j).val.2.val at hc
      rw [cell_col, cell_col] at hc
      have hij : i = j := Fin.ext (by omega)
      subst j
      rfl
    · intro a
      rcases a.property with ⟨hr, hc⟩ | ⟨hr, hc⟩
      · let j : Fin (rowSize n false) := ⟨a.val.2.val - 1, by
          change a.val.2.val - 1 < 2 * n
          have := a.val.2.isLt
          omega⟩
        refine ⟨⟨false, j⟩, Subtype.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_))⟩
        · rw [cell_row, hr]
          rfl
        · rw [cell_col]
          change a.val.2.val - 1 + 1 = a.val.2.val
          omega
      · refine ⟨⟨true, ⟨a.val.2.val, hc⟩⟩,
          Subtype.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_))⟩
        · rw [cell_row, hr]
          rfl
        · rw [cell_col]
          rfl)

private noncomputable def wordOf {n : ℕ} (T : OMA.S_mo_424601.Cells n ≃ Fin (3 * n)) : Word (3 * n) :=
  fun i => ((cellEquiv n).symm (T.symm i)).1

private lemma wordOf_cell {n : ℕ} (T : OMA.S_mo_424601.Cells n ≃ Fin (3 * n)) (b : Bool)
    (j : Fin (rowSize n b)) : wordOf T (T (cell b j)) = b := by
  change ((cellEquiv n).symm (T.symm (T (cellEquiv n ⟨b, j⟩)))).1 = b
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

private lemma majorIndex_wordOf {n : ℕ} (T : OMA.S_mo_424601.Cells n ≃ Fin (3 * n)) :
    OMA.S_mo_424601.majorIndex T = maj (wordOf T) := by
  have hrow (i : Fin (3 * n)) :
      (T.symm i).val.1.val = if wordOf T i then 1 else 0 := by
    set p := (cellEquiv n).symm (T.symm i)
    have he : cell p.1 p.2 = T.symm i := (cellEquiv n).apply_symm_apply _
    rw [← he, cell_row]
    congr 1
  unfold OMA.S_mo_424601.majorIndex maj
  apply Finset.sum_congr rfl
  intro i _
  change (if 0 < i.val ∧ (T.symm (prev i)).val.1.val < (T.symm i).val.1.val
    then i.val else 0) = _
  rw [hrow, hrow]
  cases wordOf T (prev i) <;> cases wordOf T i <;> simp

private def slots {m : ℕ} (w : Word m) (b : Bool) : Finset (Fin m) :=
  Finset.univ.filter (fun i => w i = b)

private lemma mem_slots {m : ℕ} {w : Word m} {b : Bool} {i : Fin m} :
    i ∈ slots w b ↔ w i = b := by simp [slots]

private lemma slots_bottom {m : ℕ} (w : Word m) : (slots w true).card = bottom w :=
  (bottom_card w).symm

private lemma slots_top_bottom {m : ℕ} (w : Word m) :
    (slots w false).card + (slots w true).card = m := by
  have he : slots w false ∪ slots w true = Finset.univ := by
    ext i
    cases hw : w i <;> simp [mem_slots, hw]
  have hd : Disjoint (slots w false) (slots w true) := by
    rw [Finset.disjoint_left]
    intro i h₁ h₂
    have := mem_slots.mp h₁
    have := mem_slots.mp h₂
    simp_all
  rw [← Finset.card_union_of_disjoint hd, he, Finset.card_univ, Fintype.card_fin]

private lemma slots_card {n : ℕ} (w : Word (3 * n)) (hw : bottom w = n) (b : Bool) :
    (slots w b).card = rowSize n b := by
  cases b
  · have h := slots_top_bottom w
    rw [slots_bottom, hw] at h
    change (slots w false).card = 2 * n
    omega
  · simpa only [slots_bottom, rowSize, if_true] using hw

private noncomputable def labels {n : ℕ} (T : OMA.S_mo_424601.Cells n ≃ Fin (3 * n)) (b : Bool) :
    Fin (rowSize n b) ≃ ↥(slots (wordOf T) b) :=
  Equiv.ofBijective (fun j => ⟨T (cell b j), mem_slots.mpr (wordOf_cell T b j)⟩) (by
    constructor
    · intro j k he
      have h := T.injective (congrArg Subtype.val he)
      have hc := congrArg (fun a : OMA.S_mo_424601.Cells n => a.val.2.val) h
      rw [cell_col, cell_col] at hc
      exact Fin.ext (by omega)
    · intro i
      obtain ⟨⟨c, j⟩, h⟩ := (cellEquiv n).surjective (T.symm i.val)
      have h' : T (cell c j) = i.val := by
        change cell c j = T.symm i.val at h
        rw [h, Equiv.apply_symm_apply]
      have hc : c = b := by
        rw [← wordOf_cell T c j, h']
        exact mem_slots.mp i.property
      subst c
      exact ⟨j, Subtype.ext h'⟩)

private lemma bottom_wordOf {n : ℕ} (T : OMA.S_mo_424601.Cells n ≃ Fin (3 * n)) :
    bottom (wordOf T) = n := by
  simpa [slots_bottom, rowSize] using (Fintype.card_congr (labels T true)).symm

private noncomputable def packSlots {m : ℕ} (w : Word m) :
    (Σ b : Bool, ↥(slots w b)) ≃ Fin m :=
  Equiv.ofBijective (fun p => p.2.val) (by
    constructor
    · rintro ⟨b, i⟩ ⟨c, j⟩ he
      have hb := mem_slots.mp i.property
      have hc := mem_slots.mp j.property
      change i.val = j.val at he
      have hbc : b = c := hb.symm.trans (he ▸ hc)
      subst c
      have hij : i = j := Subtype.ext he
      subst j
      rfl
    · intro i
      exact ⟨⟨w i, ⟨i, mem_slots.mpr rfl⟩⟩, rfl⟩)

private noncomputable def sorted {n : ℕ} (w : Word (3 * n)) (hw : bottom w = n) (b : Bool) :
    Fin (rowSize n b) ≃o ↥(slots w b) :=
  (slots w b).orderIsoOfFin (slots_card w hw b)

private noncomputable def tableOf {n : ℕ} (w : Word (3 * n)) (hw : bottom w = n) :
    OMA.S_mo_424601.Cells n ≃ Fin (3 * n) :=
  (cellEquiv n).symm.trans
    ((Equiv.sigmaCongrRight (fun b => (sorted w hw b).toEquiv)).trans (packSlots w))

private lemma tableOf_cell {n : ℕ} (w : Word (3 * n)) (hw : bottom w = n)
    (b : Bool) (j : Fin (rowSize n b)) :
    tableOf w hw (cell b j) = (sorted w hw b j).val := by
  change ((packSlots w) ((Equiv.sigmaCongrRight (fun b => (sorted w hw b).toEquiv))
    ((cellEquiv n).symm ((cellEquiv n) ⟨b, j⟩)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

private lemma wordOf_tableOf {n : ℕ} (w : Word (3 * n)) (hw : bottom w = n) :
    wordOf (tableOf w hw) = w := by
  funext i
  obtain ⟨⟨b, j⟩, he⟩ := (cellEquiv n).surjective ((tableOf w hw).symm i)
  change cell b j = (tableOf w hw).symm i at he
  have hit : tableOf w hw (cell b j) = i := by rw [he, Equiv.apply_symm_apply]
  calc
    wordOf (tableOf w hw) i = b := by rw [← hit, wordOf_cell]
    _ = w i := by
      rw [← hit, tableOf_cell]
      exact (mem_slots.mp (sorted w hw b j).property).symm

private lemma rank_before {m a : ℕ} {s : Finset (Fin m)} (e : Fin a ≃o ↥s) (i : Fin a) :
    (s.filter (fun p => p.val < (e i).val.val)).card = i.val := by
  rw [← card_before (m := a) i.val (Nat.le_of_lt i.isLt)]
  let f (p : Fin m) (hp : p ∈ s.filter (fun q => q.val < (e i).val.val)) :=
    e.symm ⟨p, (Finset.mem_filter.mp hp).1⟩
  apply Finset.card_bij f
  · intro p hp
    rw [mem_before]
    have h : (⟨p, (Finset.mem_filter.mp hp).1⟩ : ↥s) < e i := (Finset.mem_filter.mp hp).2
    exact (e.symm.strictMono h).trans_eq (e.symm_apply_apply i)
  · intro p hp q hq he
    exact congrArg Subtype.val (e.symm.injective he)
  · intro j hj
    have hj' : j < i := mem_before.mp hj
    refine ⟨(e j).val, Finset.mem_filter.mpr ⟨(e j).property, e.strictMono hj'⟩, ?_⟩
    exact e.symm_apply_apply j

private def front {m : ℕ} (w : Word m) (b : Bool) (k : ℕ) : Finset (Fin m) :=
  (slots w b).filter (fun i => i.val < k)

private lemma mem_front {m : ℕ} {w : Word m} {b : Bool} {k : ℕ} {i : Fin m} :
    i ∈ front w b k ↔ w i = b ∧ i.val < k := by simp [front, mem_slots]

private lemma card_front_sum {m : ℕ} (w : Word m) (k : ℕ) (hk : k ≤ m) :
    (front w false k).card + (front w true k).card = k := by
  have he : front w false k ∪ front w true k = before (m := m) k := by
    ext i
    cases hw : w i <;> simp [mem_front, mem_before, hw]
  have hd : Disjoint (front w false k) (front w true k) := by
    rw [Finset.disjoint_left]
    intro i h₁ h₂
    have := (mem_front.mp h₁).1
    have := (mem_front.mp h₂).1
    simp_all
  rw [← Finset.card_union_of_disjoint hd, he, card_before k hk]

private lemma height_front {m : ℕ} (w : Word m) (k : ℕ) (hk : k ≤ m) :
    height w k = ((front w false k).card : ℤ) - ((front w true k).card : ℤ) := by
  have he : front w true k = (before k).filter (fun i => w i = true) := by
    ext i
    simp [mem_before, mem_front, and_comm]
  have hc := card_front_sum w k hk
  rw [height_card w k hk, ← he]
  omega

private lemma card_front_succ {m : ℕ} (w : Word m) (b : Bool) (i : Fin m) :
    (front w b (i.val + 1)).card = (front w b i.val).card + if w i = b then 1 else 0 := by
  have he (k : ℕ) : front w b k = (before k).filter (fun i => w i = b) := by
    ext j
    simp [mem_before, mem_front, and_comm]
  rw [he, before_succ, Finset.filter_insert, he]
  split_ifs with hw
  · rw [Finset.card_insert_of_notMem]
    simp [mem_before]
  · omega

private lemma sorted_lt_iff {n : ℕ} {w : Word (3 * n)} {hw : bottom w = n}
    {b : Bool} (j : Fin (rowSize n b)) (k : ℕ) :
    (sorted w hw b j).val.val < k ↔ j.val < (front w b k).card := by
  let r := (sorted w hw b j).val
  have hc : (front w b r.val).card = j.val := rank_before (sorted w hw b) j
  change r.val < k ↔ _
  rw [← hc]
  constructor
  · intro h
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro i hi
      exact mem_front.mpr ⟨(mem_front.mp hi).1, (mem_front.mp hi).2.trans h⟩
    · intro he
      have hr : r ∈ front w b k := mem_front.mpr ⟨mem_slots.mp (sorted w hw b j).property, h⟩
      rw [← he] at hr
      exact (lt_irrefl _ (mem_front.mp hr).2)
  · intro h
    by_contra hn
    have hs : front w b k ⊆ front w b r.val := by
      intro i hi
      exact mem_front.mpr ⟨(mem_front.mp hi).1, by have := (mem_front.mp hi).2; omega⟩
    exact Nat.not_lt_of_ge (Finset.card_le_card hs) h

private lemma strict_row {n : ℕ} {T : OMA.S_mo_424601.Cells n ≃ Fin (3 * n)} (hT : OMA.S_mo_424601.isStandard T) (b : Bool) :
    StrictMono (labels T b) := by
  intro i j hij
  change T (cell b i) < T (cell b j)
  apply hT
  left
  constructor
  · exact Fin.ext (by rw [cell_row, cell_row])
  · change (cell b i).val.2.val < (cell b j).val.2.val
    rw [cell_col, cell_col]
    exact Nat.add_lt_add_right hij _

private noncomputable def orderOfLabels {n : ℕ} {T : OMA.S_mo_424601.Cells n ≃ Fin (3 * n)}
    (hT : OMA.S_mo_424601.isStandard T) (b : Bool) : Fin (rowSize n b) ≃o ↥(slots (wordOf T) b) where
  toEquiv := labels T b
  map_rel_iff' := (strict_row hT b).le_iff_le

private lemma table_of_wordOf {n : ℕ} {T : OMA.S_mo_424601.Cells n ≃ Fin (3 * n)} (hT : OMA.S_mo_424601.isStandard T) :
    tableOf (wordOf T) (bottom_wordOf T) = T := by
  apply Equiv.ext
  intro a
  obtain ⟨⟨b, j⟩, he⟩ := (cellEquiv n).surjective a
  change cell b j = a at he
  rw [← he, tableOf_cell]
  let g := orderOfLabels hT b
  let h := sorted (wordOf T) (bottom_wordOf T) b
  change (h j).val = (g j).val
  have h₂ := rank_before g j
  let i := h.symm (g j)
  have hi : h i = g j := h.apply_symm_apply _
  have h₃ := rank_before h i
  rw [hi, h₂] at h₃
  have he' : j = i := Fin.ext h₃
  exact congrArg Subtype.val ((congrArg h he').trans hi)

private lemma tableOf_standard {n : ℕ} (w : Word (3 * n)) (hw : bottom w = n) :
    OMA.S_mo_424601.isStandard (tableOf w hw) ↔ ¬ dips w (-1) := by
  constructor
  · intro hT hd
    obtain ⟨k, hk, hbad⟩ := hd
    rw [height_front w k hk] at hbad
    let d := (front w true k).card
    let u := (front w false k).card
    change (u : ℤ) - (d : ℤ) < -1 at hbad
    have hdₙ : d ≤ n := by
      simpa [d, front, slots_bottom, hw] using
        (Finset.card_filter_le (slots w true) (fun i => i.val < k))
    let j : Fin (rowSize n true) := ⟨d - 1, by change d - 1 < n; omega⟩
    let i : Fin (rowSize n false) := ⟨d - 2, by change d - 2 < 2 * n; omega⟩
    have ht : tableOf w hw (cell false i) < tableOf w hw (cell true j) := by
      apply hT
      right
      constructor
      · apply Fin.ext
        rw [cell_col, cell_col]
        change d - 2 + 1 = d - 1 + 0
        omega
      · change (cell false i).val.1.val < (cell true j).val.1.val
        rw [cell_row, cell_row]
        decide
    rw [tableOf_cell, tableOf_cell] at ht
    have hj : (sorted w hw true j).val.val < k := (sorted_lt_iff j k).mpr (by
      change d - 1 < d
      omega)
    have hi : i.val < u := (sorted_lt_iff i k).mp (lt_trans ht hj)
    change d - 2 < u at hi
    omega
  · intro hT a b hab
    obtain ⟨⟨p, i⟩, ha⟩ := (cellEquiv n).surjective a
    obtain ⟨⟨q, j⟩, hb⟩ := (cellEquiv n).surjective b
    change cell p i = a at ha
    change cell q j = b at hb
    subst a
    subst b
    rw [tableOf_cell, tableOf_cell]
    rcases hab with ⟨hr, hc⟩ | ⟨hc, hr⟩
    · have hr' := congrArg Fin.val hr
      rw [cell_row, cell_row] at hr'
      have hpq : p = q := by cases p <;> cases q <;> simp_all
      subst q
      change (cell p i).val.2.val < (cell p j).val.2.val at hc
      rw [cell_col, cell_col] at hc
      exact (sorted w hw p).strictMono (by change i.val < j.val; omega)
    · change (cell p i).val.1.val < (cell q j).val.1.val at hr
      rw [cell_row, cell_row] at hr
      have hp : p = false := by cases p <;> cases q <;> simp_all
      have hq : q = true := by cases p <;> cases q <;> simp_all
      subst p
      subst q
      have hc' := congrArg Fin.val hc
      rw [cell_col, cell_col] at hc'
      change i.val + 1 = j.val + 0 at hc'
      let t := (sorted w hw true j).val
      have ht : w t = true := mem_slots.mp (sorted w hw true j).property
      have hb := rank_before (sorted w hw true) j
      change (front w true t.val).card = j.val at hb
      have hend : -1 ≤ height w (t.val + 1) := by
        by_contra! hn
        exact hT ⟨t.val + 1, by omega, hn⟩
      rw [height_front w _ (by omega), card_front_succ, card_front_succ, hb] at hend
      simp [ht] at hend
      exact (sorted_lt_iff i t.val).mpr (by omega)

open Classical in
private lemma tableau_word_sum (n : ℕ) :
    OMA.S_mo_424601.tableauPolynomial n =
      ∑ w : Word (3 * n) with bottom w = n ∧ ¬ dips w (-1), X ^ maj w := by
  unfold OMA.S_mo_424601.tableauPolynomial
  refine Finset.sum_bij' (fun T _ => wordOf T)
    (fun w hw => tableOf w ((Finset.mem_filter.mp hw).2.1)) ?_ ?_ ?_ ?_ ?_
  · intro T hT
    have hs := (Finset.mem_filter.mp hT).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, bottom_wordOf T, ?_⟩
    apply (tableOf_standard (wordOf T) (bottom_wordOf T)).mp
    rwa [table_of_wordOf hs]
  · intro w hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (tableOf_standard _ _).mpr
      (Finset.mem_filter.mp hw).2.2⟩
  · intro T hT
    exact table_of_wordOf (Finset.mem_filter.mp hT).2
  · intro w hw
    exact wordOf_tableOf w (Finset.mem_filter.mp hw).2.1
  · intro T _
    rw [majorIndex_wordOf]

open Classical in
private lemma tableau_choose (n : ℕ) (hn : 2 ≤ n) :
    OMA.S_mo_424601.tableauPolynomial n = OMA.S_mo_424601.qChoose (3 * n) n - OMA.S_mo_424601.qChoose (3 * n) (n - 2) := by
  have hsplit :
      ∑ w : Word (3 * n) with bottom w = n, (X : Polynomial ℂ) ^ maj w =
        (∑ w : Word (3 * n) with bottom w = n ∧ ¬ dips w (-1), X ^ maj w) +
          ∑ w : Word (3 * n) with bottom w = n ∧ dips w (-1), X ^ maj w := by
    rw [← Finset.filter_filter, ← Finset.filter_filter]
    exact (Finset.sum_filter_add_sum_filter_not _ (dips · (-1)) _).symm.trans (add_comm _ _)
  have hfirst := reflect_sum (3 * n) (n - 1) (by omega) (-1) (by omega)
  have hsecond := reflect_sum (3 * n) (n - 2) (by omega) 0 (by omega)
  rw [show n - 1 + 1 = n by omega, show (-1 : ℤ) + 1 = 0 by omega] at hfirst
  rw [show n - 2 + 1 = n - 1 by omega, zero_add] at hsecond
  have hthird : ∀ w : Word (3 * n), dips w 1 := fun w =>
    ⟨0, Nat.zero_le _, by simp [height_zero]⟩
  simp only [hthird, and_true, wordSum_filter] at hsecond
  rw [wordSum_filter, ← tableau_word_sum, hfirst, hsecond] at hsplit
  linear_combination -hsplit

open Classical in
private lemma tableau_one : OMA.S_mo_424601.tableauPolynomial 1 = OMA.S_mo_424601.qChoose 3 1 := by
  rw [tableau_word_sum, ← wordSum_filter]
  congr 1
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
  intro hw
  rintro ⟨k, hk, hd⟩
  have h := height_front w k hk
  have hp : (front w true k).card ≤ 1 := by
    simpa [front, slots_bottom, hw] using
      (Finset.card_filter_le (slots w true) (fun i => i.val < k))
  omega

private theorem complete (n : ℕ) (hn : 0 < n) :
    ∃ forest : Polynomial ℂ,
      OMA.S_mo_424601.qInteger (2 * n + 2) * forest = OMA.S_mo_424601.qInteger (n + 2) * OMA.S_mo_424601.qChoose (3 * n + 1) n ∧
      ∀ z : ℂ, (z ^ n = 1 ∨ z ^ (n + 2) = 1) →
        (OMA.S_mo_424601.tableauPolynomial n).eval z = forest.eval z := by
  by_cases h : n = 1
  · subst n
    refine ⟨OMA.S_mo_424601.qChoose 3 1, forest_one, ?_⟩
    intro z _
    rw [tableau_one]
  · have hn' : 2 ≤ n := by omega
    refine ⟨OMA.S_mo_424601.qChoose (3 * n) n - X ^ (n + 2) * OMA.S_mo_424601.qChoose (3 * n) (n - 2),
      (forest_from_gauss n hn').1, ?_⟩
    rw [tableau_choose n hn']
    exact (forest_from_gauss n hn').2

end Mo424601

theorem OMA.solution : type_of% @OMA.S_mo_424601.main := by
  exact Mo424601.complete
