import OMAStatements.S_mo_108295

-- Problem: mo-108295 (statement written in this run, statements/mo-108295.lean)
-- Credit: @julianibarz

open Finset
open OMA.S_mo_108295
open scoped BigOperators

namespace DegreeBound

lemma strict_row {ι : Type*} [DecidableEq ι] (w : ι → ι → ℝ)
    (hdiag : ∀ i, w i i = 0) (hlt : ∀ i j, i ≠ j → w i j < 1)
    {A : Finset ι} {i : ι} (hi : i ∈ A) (hk : 2 ≤ A.card) :
    (∑ j ∈ A, w i j) < (A.card-1 : ℕ) := by
  rw [← Finset.sum_erase_add A (fun j => w i j) hi, hdiag, add_zero]
  have he := Finset.card_erase_of_mem hi
  have hne : (A.erase i).Nonempty := by
    rw [← Finset.card_ne_zero, he]
    omega
  have h := Finset.sum_lt_sum_of_nonempty hne
    (fun j hj => hlt i j (Finset.ne_of_mem_erase hj).symm)
  simpa [he] using h

lemma strict_from_weights {n : ℕ} (d : Fin n → ℕ) (w : Fin n → Fin n → ℝ)
    (hd : ∀ i, 2 ≤ d i) (hdiag : ∀ i, w i i = 0)
    (hsym : ∀ i j, w i j = w j i)
    (hw : ∀ i j, i ≠ j → 0 < w i j ∧ w i j < 1)
    (hsum : ∀ i, (∑ j, w i j) = (d i : ℝ)) :
    ∀ k ∈ Finset.Icc 1 n, StrictEG d k := by
  intro k hk
  have hk' := Finset.mem_Icc.mp hk
  let A := univ.filter (fun i : Fin n => i.val < k)
  let B := univ.filter (fun i : Fin n => k ≤ i.val)
  have hA : A.card = k := by
    unfold A
    rw [Fin.card_filter_val_lt, min_eq_right hk'.2]
  have hcard : A.card+B.card = n := by
    simpa [A, B, not_lt] using
      (Finset.card_filter_add_card_filter_not (s := univ) (fun i : Fin n => i.val < k))
  have hsplit (f : Fin n → ℝ) : ∑ i ∈ A, f i + ∑ i ∈ B, f i = ∑ i, f i := by
    simpa [A, B, not_lt] using
      (Finset.sum_filter_add_sum_filter_not univ (fun i : Fin n => i.val < k) f)
  have hbounds (i j : Fin n) : 0 ≤ w i j ∧ w i j ≤ 1 := by
    by_cases h : i = j
    · subst j
      simp [hdiag]
    · exact ⟨(hw i j h).1.le, (hw i j h).2.le⟩
  change (∑ i ∈ A, d i) < k*(k-1) + ∑ i ∈ B, min (d i) k
  by_cases hk1 : k = 1
  · have hc : A.card = 1 := hA.trans hk1
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc
    have hn : 2 ≤ n := by
      by_contra! hn
      have hh := Finset.sum_le_sum (s := univ) (fun j _ => (hbounds i j).2)
      rw [hsum, sum_const, card_fin, nsmul_eq_mul, mul_one] at hh
      have hdi : (2:ℝ) ≤ (d i : ℝ) := by exact_mod_cast hd i
      have hn' : (n : ℝ) < 2 := by exact_mod_cast hn
      linarith
    have hr := strict_row w hdiag (fun i j h => (hw i j h).2)
      (Finset.mem_univ i) (by simpa using hn)
    rw [hsum, card_fin] at hr
    have hr' : d i < n-1 := by exact_mod_cast hr
    have hB : B.card = n-1 := by omega
    have hmin (j : Fin n) : min (d j) k = 1 := by
      rw [hk1, min_eq_right]
      have := hd j
      omega
    have hzero : k * (k-1) = 0 := by simp [hk1]
    rw [hi, Finset.sum_singleton, hzero, zero_add]
    simpa only [hmin, Finset.sum_const, smul_eq_mul, mul_one, hB] using hr'
  · have hk2 : 2 ≤ k := by omega
    have hne : A.Nonempty := Finset.card_pos.mp (by omega)
    have hAA : (∑ i ∈ A, ∑ j ∈ A, w i j) < (k : ℝ) * ((k-1 : ℕ) : ℝ) := by
      have hi := Finset.sum_lt_sum_of_nonempty hne (fun i hi =>
        strict_row w hdiag (fun a b h => (hw a b h).2) hi (by omega))
      simpa [hA, nsmul_eq_mul] using hi
    have hAB : (∑ i ∈ A, ∑ j ∈ B, w i j) ≤ ∑ j ∈ B, ((min (d j) k : ℕ) : ℝ) := by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro j _
      rw [Nat.cast_min]
      apply le_min
      · calc
          (∑ i ∈ A, w i j) = ∑ i ∈ A, w j i := Finset.sum_congr rfl fun i _ => hsym i j
          _ ≤ ∑ i, w j i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun i _ _ => (hbounds j i).1)
          _ = (d j : ℝ) := hsum j
      · simpa [hA, nsmul_eq_mul] using
          (Finset.sum_le_sum (s := A) (fun i _ => (hbounds i j).2))
    have he : (∑ i ∈ A, (d i : ℝ)) =
        (∑ i ∈ A, ∑ j ∈ A, w i j) + ∑ i ∈ A, ∑ j ∈ B, w i j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => (hsum i).symm.trans (hsplit (w i)).symm
    exact_mod_cast (show (∑ i ∈ A, (d i : ℝ)) <
        (k : ℝ) * ((k-1 : ℕ) : ℝ) + ∑ j ∈ B, ((min (d j) k : ℕ) : ℝ) by linarith)
end DegreeBound

namespace DegreeBound

noncomputable def loss (p x : ℝ) : ℝ := Real.log (1 + Real.exp x) - p*x

lemma loss_bound {p x ε : ℝ} (_hε : 0 ≤ ε) (h₁ : ε ≤ p) (h₂ : p ≤ 1-ε) :
    ε * |x| ≤ loss p x := by
  unfold loss
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]
    have h := Real.log_le_log (Real.exp_pos x) (show Real.exp x ≤ 1 + Real.exp x by linarith)
    rw [Real.log_exp] at h
    nlinarith
  · have h := Real.log_nonneg (show 1 ≤ 1 + Real.exp x by linarith [Real.exp_pos x])
    rw [abs_of_neg (lt_of_not_ge hx)]
    nlinarith

lemma model_exists {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ι → ℝ) (hp : ∀ i j, p i j = p j i)
    (ε : ℝ) (he : 0 < ε) (hε : ∀ i j, ε ≤ p i j ∧ p i j ≤ 1-ε) :
    ∃ r : ι → ℝ, (∀ i, 0 < r i) ∧
      ∀ i, (∑ j, p i j) = ∑ j, r i * r j / (1+r i*r j) := by
  let f : (ι → ℝ) → ℝ := fun x => ∑ i, ∑ j, loss (p i j) (x i + x j)
  have hn (x : ι → ℝ) (i j : ι) : 0 ≤ loss (p i j) (x i+x j) :=
    (mul_nonneg he.le (abs_nonneg _)).trans
      (loss_bound he.le (hε i j).1 (hε i j).2)
  have hf (x : ι → ℝ) (i : ι) : ε * |x i| ≤ f x := by
    have h₁ : ε * |x i| ≤ ε * |x i + x i| := by
      rw [← two_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      nlinarith [mul_nonneg he.le (abs_nonneg (x i))]
    exact h₁.trans <| (loss_bound he.le (hε i i).1 (hε i i).2).trans <|
      (Finset.single_le_sum (f := fun j => loss (p i j) (x i+x j))
        (fun j _ => hn x i j) (mem_univ i)).trans
      (Finset.single_le_sum (f := fun k => ∑ j, loss (p k j) (x k+x j))
        (fun k _ => Finset.sum_nonneg fun j _ => hn x k j) (mem_univ i))
  let R := |f 0| / ε + 1
  have hR : 0 < R := by dsimp [R]; positivity
  let S : Set (ι → ℝ) := Set.Icc (fun _ => -R) (fun _ => R)
  have h0 : (0 : ι → ℝ) ∈ S := by
    exact ⟨fun i => neg_nonpos.mpr hR.le, fun i => hR.le⟩
  have hcont : Continuous f := by
    unfold f loss
    apply continuous_finsetSum _
    intro i _
    apply continuous_finsetSum _
    intro j _
    apply Continuous.sub
    · apply Continuous.log (by fun_prop)
      intro x
      positivity
    · fun_prop
  obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0,h0⟩ hcont.continuousOn
  have hg (y : ι → ℝ) : f x ≤ f y := by
    by_cases hy : y ∈ S
    · exact hmin hy
    · have ha : ∃ i, R < |y i| := by
        by_contra! hh
        apply hy
        exact ⟨fun i => (abs_le.mp (hh i)).1, fun i => (abs_le.mp (hh i)).2⟩
      obtain ⟨i, hi⟩ := ha
      have hlt := mul_lt_mul_of_pos_left hi he
      have hR' : f 0 < ε * R := by
        dsimp [R]
        rw [mul_add, mul_comm ε, div_mul_cancel₀ _ he.ne']
        linarith [le_abs_self (f 0)]
      exact (hmin h0).trans ((hR'.trans hlt).le.trans (hf y i))
  refine ⟨fun i => Real.exp (x i), fun i => Real.exp_pos _, ?_⟩
  intro k
  let e : ι → ℝ := fun i => if i = k then 1 else 0
  let g : ℝ → ℝ := fun t => f (fun i => x i + t * e i)
  let slope : ι → ι → ℝ := fun i j =>
    (Real.exp (x i+x j) / (1+Real.exp (x i+x j)) - p i j)
  have hg0 : IsLocalMin g 0 := by
    apply Filter.Eventually.of_forall
    intro t
    simpa [g] using hg (fun i => x i + t * e i)
  have hder : HasDerivAt g (∑ i, ∑ j, slope i j * (e i + e j)) 0 := by
    unfold g f
    apply HasDerivAt.fun_sum
    intro i _
    apply HasDerivAt.fun_sum
    intro j _
    have hlin (l : ι) : HasDerivAt (fun t : ℝ => x l + t * e l) (e l) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (e l)).const_add (x l))
    have h := (hlin i).add (hlin j)
    have he' := h.exp.const_add 1
    have hlog := he'.log (by simp; positivity)
    have hloss := hlog.sub (h.const_mul (p i j))
    convert hloss using 1
    · rfl
    · simp [slope, Pi.add_apply]
      ring
  have hz := hg0.hasDerivAt_eq_zero hder
  have hsym (i j : ι) : slope i j = slope j i := by simp [slope, add_comm (x j), hp i j]
  simp only [mul_add, sum_add_distrib] at hz
  rw [Finset.sum_comm (f := fun i j => slope i j * e j)] at hz
  have hs (i : ι) : (∑ j, slope j i) = ∑ j, slope i j :=
    sum_congr rfl fun j _ => hsym j i
  simp only [← sum_mul, hs] at hz
  simp [e, mul_ite] at hz
  have hsum : (∑ j, slope k j) = 0 := by linarith
  simp [slope, Real.exp_add, sum_sub_distrib] at hsum
  linarith
end DegreeBound

namespace DegreeBound

abbrev Block (m : ℕ) := Fin m ⊕ Fin m
abbrev Vertex (m q : ℕ) := Block m × Fin q

def cross (q : ℕ) {m : ℕ} (i j : Fin m) : ℕ :=
  if i < j then q - 1 else if i = j then q / 2 else 1

def count (q : ℕ) {m : ℕ} : Block m → Block m → ℕ
  | .inl _, .inl _ => q - 2
  | .inr _, .inr _ => 2
  | .inl i, .inr j => cross q i j
  | .inr j, .inl i => cross q i j

lemma count_symm {m q : ℕ} (a b : Block m) : count q a b = count q b a := by
  cases a <;> cases b <;> rfl

lemma count_bounds {m q : ℕ} (hq : 4 ≤ q) (a b : Block m) :
    1 ≤ count q a b ∧ count q a b ≤ q-1 := by
  cases a <;> cases b <;> simp only [count, cross] <;> (try split_ifs) <;> omega

lemma count_diag_lt {m q : ℕ} (hq : 4 ≤ q) (a : Block m) :
    count q a a < q-1 := by
  cases a <;> simp [count] <;> omega

def degrees (m q : ℕ) (v : Vertex m q) : ℕ := ∑ b, count q v.1 b

lemma degrees_bounds {m q : ℕ} (hm : 1 ≤ m) (hq : 4 ≤ q) (v : Vertex m q) :
    2 ≤ degrees m q v ∧ degrees m q v ≤ Fintype.card (Vertex m q)-1 := by
  have hl : (∑ _ : Block m, 1) ≤ degrees m q v :=
    Finset.sum_le_sum fun b _ => (count_bounds hq v.1 b).1
  have hu : degrees m q v ≤ ∑ _ : Block m, (q-1) :=
    Finset.sum_le_sum fun b _ => (count_bounds hq v.1 b).2
  simp at hl hu ⊢
  have he : (m + m) * q = (m + m) * (q-1) + (m + m) := by
    rw [← Nat.mul_succ]
    congr 1
    omega
  omega

lemma degrees_even {m q : ℕ} (hq : Even q) : Even (∑ v, degrees m q v) := by
  rw [Fintype.sum_prod_type]
  have he : (∑ a : Block m, ∑ b : Fin q, degrees m q (a,b)) =
      q * ∑ a : Block m, ∑ b, count q a b := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    simp [degrees]
  rw [he]
  exact hq.mul_right _

noncomputable def simpleWeights {m q : ℕ} (a b : Vertex m q) : ℝ :=
  if a = b then 0 else (count q a.1 b.1 : ℝ) / (if a.1 = b.1 then (q : ℝ)-1 else q)

lemma simple_diag {m q : ℕ} (a : Vertex m q) : simpleWeights a a = 0 := by
  simp [simpleWeights]

lemma simple_symm {m q : ℕ} (a b : Vertex m q) :
    simpleWeights a b = simpleWeights b a := by
  simp [simpleWeights, count_symm a.1 b.1, eq_comm (a := a) (b := b),
    eq_comm (a := a.1) (b := b.1)]

lemma simple_bounds {m q : ℕ} (hq : 4 ≤ q) {a b : Vertex m q} (hab : a ≠ b) :
    0 < simpleWeights a b ∧ simpleWeights a b < 1 := by
  rw [simpleWeights, if_neg hab]
  have hqr : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hc : (1 : ℝ) ≤ (count q a.1 b.1 : ℝ) := by
    exact_mod_cast (count_bounds hq a.1 b.1).1
  split_ifs with he
  · have h : count q a.1 b.1 + 1 < q := by
      rw [he]
      have := count_diag_lt hq b.1
      omega
    have ht : (count q a.1 b.1 : ℝ) + 1 < q := by exact_mod_cast h
    constructor
    · exact div_pos (by linarith) (by linarith)
    · apply (div_lt_iff₀ (by linarith : 0 < (q : ℝ)-1)).2
      linarith
  · have h : count q a.1 b.1 < q := by have := (count_bounds hq a.1 b.1).2; omega
    have ht : (count q a.1 b.1 : ℝ) < q := by exact_mod_cast h
    constructor
    · positivity
    · apply (div_lt_iff₀ (by linarith : 0 < (q : ℝ))).2
      linarith

lemma simple_sum {m q : ℕ} (hq : 4 ≤ q) (a : Vertex m q) :
    (∑ b, simpleWeights a b) = degrees m q a := by
  have hqr : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  rw [Fintype.sum_prod_type, degrees, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hb : a.1 = b
  · subst b
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a.2)]
    have ha : (a.1, a.2) = a := Prod.eta _
    rw [ha, simple_diag, add_zero]
    calc
      (∑ j ∈ univ.erase a.2, simpleWeights a (a.1,j)) =
          ∑ _j ∈ univ.erase a.2, (count q a.1 a.1 : ℝ) / ((q : ℝ)-1) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hne : a ≠ (a.1,j) := fun h => (Finset.ne_of_mem_erase hj) (congrArg Prod.snd h).symm
        simp [simpleWeights, hne]
      _ = (count q a.1 a.1 : ℝ) := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin,
          nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
        field_simp [show (q : ℝ) - 1 ≠ 0 by linarith]
  · have hne (j : Fin q) : a ≠ (b,j) := fun h => hb (congrArg Prod.fst h)
    simp [simpleWeights, hb, hne, nsmul_eq_mul]
    field_simp
end DegreeBound

namespace DegreeBound

noncomputable def cutError {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Finset ι) (p : ι → ι → ℝ) : ℝ :=
  (∑ i ∈ A, ∑ j ∈ Bᶜ, (1-p i j)) + ∑ i ∈ B, ∑ j ∈ Aᶜ, p i j

lemma cut_error_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Finset ι) (p : ι → ι → ℝ) (hs : ∀ i j, p i j = p j i) :
    cutError A B p = (A.card : ℝ) * (Bᶜ.card : ℝ) -
      ((∑ i ∈ A, ∑ j, p i j) - ∑ i ∈ B, ∑ j, p i j) := by
  have ha : (∑ i ∈ A, ∑ j, p i j) =
      (∑ i ∈ A, ∑ j ∈ B, p i j) + ∑ i ∈ A, ∑ j ∈ Bᶜ, p i j := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (Finset.sum_add_sum_compl B (p i)).symm
  have hb : (∑ i ∈ B, ∑ j, p i j) =
      (∑ i ∈ B, ∑ j ∈ A, p i j) + ∑ i ∈ B, ∑ j ∈ Aᶜ, p i j := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (Finset.sum_add_sum_compl A (p i)).symm
  have hab : (∑ i ∈ A, ∑ j ∈ B, p i j) = (∑ j ∈ B, ∑ i ∈ A, p j i) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => hs i j
  rw [ha,hb,hab]
  simp only [cutError, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
  ring

lemma cut_error_point {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Finset ι) (p : ι → ι → ℝ) (hp : ∀ i j, 0 ≤ p i j ∧ p i j ≤ 1) :
    (∀ i ∈ A, ∀ j ∈ Bᶜ, 1-p i j ≤ cutError A B p) ∧
    (∀ i ∈ B, ∀ j ∈ Aᶜ, p i j ≤ cutError A B p) := by
  have h1 (i j : ι) : 0 ≤ 1-p i j := sub_nonneg.mpr (hp i j).2
  have h2 (i j : ι) : 0 ≤ p i j := (hp i j).1
  constructor <;> intro i hi j hj
  · unfold cutError
    exact ((Finset.single_le_sum (fun l _ => h1 i l) hj).trans
      (Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun l _ => h1 k l) hi)).trans
        (le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => h2 k l))
  · unfold cutError
    exact ((Finset.single_le_sum (fun l _ => h2 i l) hj).trans
      (Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun l _ => h2 k l) hi)).trans
        (le_add_of_nonneg_left (Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => h1 k l))

noncomputable def high {m : ℕ} (k : ℕ) : Finset (Block m) := by
  classical
  exact univ.filter (fun x => match x with | .inl i => i.val < k | .inr _ => False)

noncomputable def low {m : ℕ} (k : ℕ) : Finset (Block m) := by
  classical
  exact univ.filter (fun x => match x with | .inl _ => False | .inr i => i.val < k)

@[simp] lemma inl_high {m k : ℕ} {i : Fin m} :
    Sum.inl i ∈ (high k : Finset (Block m)) ↔ i.val < k := by simp [high]

@[simp] lemma inr_low {m k : ℕ} {i : Fin m} :
    Sum.inr i ∈ (low k : Finset (Block m)) ↔ i.val < k := by simp [low]

@[simp] lemma inr_not_high {m k : ℕ} {i : Fin m} :
    Sum.inr i ∉ (high k : Finset (Block m)) := by simp [high]

@[simp] lemma inl_not_low {m k : ℕ} {i : Fin m} :
    Sum.inl i ∉ (low k : Finset (Block m)) := by simp [low]

noncomputable def weights (q : ℕ) {m : ℕ} (a b : Block m) : ℝ := (count q a b : ℝ) / q

lemma weights_symm {m q : ℕ} (a b : Block m) :
    weights q a b = weights q b a := by
  simp only [weights, count_symm a b]

lemma weights_bounds {m q : ℕ} (hq : 4 ≤ q) (a b : Block m) :
    1/(q : ℝ) ≤ weights q a b ∧ weights q a b ≤ 1-1/(q : ℝ) := by
  have hz : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hl : (1 : ℝ) ≤ (count q a b : ℝ) := by exact_mod_cast (count_bounds hq a b).1
  have hu : (count q a b : ℝ) + 1 ≤ q := by
    exact_mod_cast (show count q a b + 1 ≤ q by have := (count_bounds hq a b).2; omega)
  unfold weights
  rw [← div_self hz.ne', ← sub_div, div_self hz.ne']
  exact ⟨(div_le_div_iff_of_pos_right hz).2 hl, (div_le_div_iff_of_pos_right hz).2 (by linarith)⟩

lemma weights_cut {m q : ℕ} (hq : 4 ≤ q) (k : ℕ) :
    cutError (high k : Finset (Block m)) (low k) (weights q) ≤
      (16 * (m : ℝ)^2) / (q : ℝ) := by
  have hq' : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have h1 : ∀ a ∈ (high k : Finset (Block m)), ∀ b ∈ (low k : Finset (Block m))ᶜ,
      1 - weights q a b ≤ 2 / (q : ℝ) := by
    intro a ha b hb
    cases a with
    | inr i => simp at ha
    | inl i =>
      simp at ha
      cases b with
      | inl j =>
        simp only [weights, count, Nat.cast_sub (by omega : 2 ≤ q), Nat.cast_ofNat]
        have hh : (q : ℝ) ≠ 0 := by linarith
        field_simp [hh]
        linarith
      | inr j =>
        simp at hb
        have hij : i < j := by exact (show i.val < j.val by omega)
        simp [weights, count, cross, hij, Nat.cast_sub (by omega : 1 ≤ q)]
        have hh : (q : ℝ) ≠ 0 := by linarith
        field_simp [hh]
        linarith
  have h2 : ∀ a ∈ (low k : Finset (Block m)), ∀ b ∈ (high k : Finset (Block m))ᶜ,
      weights q a b ≤ 2 / (q : ℝ) := by
    intro a ha b hb
    cases a with
    | inl i => simp at ha
    | inr i =>
      simp at ha
      cases b with
      | inr j => simp [weights, count]
      | inl j =>
        simp at hb
        have hij : ¬j < i := by intro h; change j.val < i.val at h; omega
        have hne : j ≠ i := by intro h; subst j; omega
        have h : (1 : ℝ) / q ≤ 2 / q :=
          div_le_div_of_nonneg_right (by norm_num) (by positivity)
        simpa [weights, count, cross, hij, hne] using h
  have hbound (A B : Finset (Block m)) (p : Block m → Block m → ℝ)
      (h : ∀ i ∈ A, ∀ j ∈ B, p i j ≤ 2 / (q : ℝ)) :
      (∑ i ∈ A, ∑ j ∈ B, p i j) ≤ ((m : ℝ)+(m : ℝ))^2 * (2 / (q : ℝ)) := by
    have hm (S : Finset (Block m)) : (S.card : ℝ) ≤ (m : ℝ)+(m : ℝ) := by
      have hs := Finset.card_le_card (Finset.subset_univ S)
      simp at hs
      exact_mod_cast hs
    calc
      _ ≤ ∑ _i ∈ A, ∑ _j ∈ B, (2 / (q : ℝ)) :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => h i hi j hj
      _ ≤ _ := by
        simp only [sum_const, nsmul_eq_mul]
        rw [← mul_assoc, pow_two]
        exact mul_le_mul_of_nonneg_right (mul_le_mul (hm A) (hm B) (by positivity) (by positivity))
          (by positivity)
  have h := add_le_add (hbound _ _ _ h1) (hbound _ _ _ h2)
  calc
    cutError (high k : Finset (Block m)) (low k) (weights q) ≤ _ := h
    _ = _ := by ring

end DegreeBound

namespace DegreeBound

noncomputable def probability (a b : ℝ) := a*b/(1+a*b)

lemma prob_symm (a b : ℝ) : probability a b = probability b a := by
  simp only [probability, mul_comm a b]

lemma prob_bounds {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ probability a b ∧ probability a b ≤ 1 := by
  unfold probability
  have hz : 0 < 1+a*b := by positivity
  refine ⟨by positivity, (div_le_iff₀ hz).2 ?_⟩
  linarith

lemma multiply_gap {a b c C Q : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hC : 1 ≤ C) (hq : 4*C^2 ≤ Q)
    (h₁ : 1 - probability a b ≤ C/Q) (h₂ : probability c b ≤ C/Q) :
    Q*c ≤ a := by
  have hq0 : 0 < Q := by nlinarith
  have hqab : 0 < 1+a*b := by positivity
  have hqcb : 0 < 1+c*b := by positivity
  have hsub : 1 - probability a b = 1/(1+a*b) := by
    unfold probability
    field_simp [hqab.ne']
    ring
  rw [hsub] at h₁
  have h₁' := (div_le_div_iff₀ hqab hq0).mp h₁
  have h₂' := (div_le_div_iff₀ hqcb hq0).mp h₂
  simp only [one_mul] at h₁'
  have hqC : 2*C ≤ Q := by nlinarith [mul_nonneg (sub_nonneg.mpr hC) (show 0 ≤ C by linarith)]
  have hcb : 0 ≤ c*b := by positivity
  have h₃ := mul_le_mul_of_nonneg_right hqC hcb
  have hba : 2*C ≤ a*b := by
    by_contra! h
    have hh := mul_lt_mul_of_pos_left h (show 0 < C by linarith)
    nlinarith [mul_nonneg (sub_nonneg.mpr hC) (show 0 ≤ C by linarith)]
  apply (mul_le_mul_iff_of_pos_right hb).mp
  calc
    Q*c*b ≤ 2*C := by nlinarith
    _ ≤ a*b := hba

lemma square_gap {a C Q : ℝ} (ha : 0 < a) (hC : 1 ≤ C) (hq : 4*C^2 ≤ Q)
    (h : 1 - probability a a ≤ C/Q) : 1 ≤ a := by
  have hq0 : 0 < Q := by nlinarith
  have hpos : 0 < 1+a*a := by positivity
  have hh : 1 - probability a a = 1/(1+a*a) := by
    unfold probability
    field_simp [hpos.ne']
    ring
  rw [hh] at h
  have h' := (div_le_div_iff₀ hpos hq0).mp h
  by_contra! hat
  have hmm := mul_lt_mul_of_pos_left hat (show 0 < C by linarith)
  have hsq : a*a < 1 := by nlinarith [mul_pos ha (sub_pos.mpr hat)]
  have hlt := mul_lt_mul_of_pos_left hsq (show 0 < C by linarith)
  nlinarith [mul_nonneg (sub_nonneg.mpr hC) (show 0 ≤ C by linarith)]

lemma growing_high {m q L : ℕ} (hm : 2*L+1 = m) (hq : 4 ≤ q)
    (hbig : 4 * (16 * (m:ℝ)^2)^2 ≤ (q : ℝ))
    (r : Block m → ℝ) (hr : ∀ i, 0 < r i)
    (hs : ∀ i, (∑ j, weights q i j) = ∑ j, probability (r i) (r j)) :
    ∃ i : Block m, (q : ℝ)^L ≤ r i := by
  let C : ℝ := 16 * (m:ℝ)^2
  have hmpos : 0 < m := by omega
  have hm' : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have hC : 1 ≤ C := by dsimp [C]; nlinarith [sq_nonneg ((m:ℝ)-1)]
  let p : Block m → Block m → ℝ := fun a b => probability (r a) (r b)
  have hcut (k : ℕ) : cutError (high k) (low k) p ≤ C / (q : ℝ) := by
    rw [cut_error_eq _ _ _ (fun a b => prob_symm (r a) (r b))]
    have hw := weights_cut (m := m) hq k
    rw [cut_error_eq _ _ _ (fun a b => weights_symm (q := q) a b)] at hw
    simp_rw [hs] at hw
    exact hw
  have hterm (k : ℕ) := cut_error_point (high k) (low k) p
    (fun i j => prob_bounds (hr i) (hr j))
  have hstep (i j l : Fin m) (hij : i.val < j.val) (hjl : j.val < l.val) :
      (q : ℝ) * r (.inl l) ≤ r (.inl i) := by
    have h1 : 1 - p (.inl i) (.inr j) ≤ C/(q : ℝ) :=
      ((hterm j.val).1 _ (inl_high.mpr hij) _ (by simp)).trans (hcut j.val)
    have h2 : p (.inr j) (.inl l) ≤ C/(q : ℝ) :=
      ((hterm l.val).2 _ (inr_low.mpr hjl) _ (by simp)).trans (hcut l.val)
    apply multiply_gap (hr (.inl i)) (hr (.inr j)) (hr (.inl l)) hC hbig h1
    simpa only [p, prob_symm (r (.inl l)) (r (.inr j))] using h2
  have hlast (i : Fin m) : 1 ≤ r (.inl i) := by
    have hh : 1 - p (.inl i) (.inl i) ≤ C/(q : ℝ) :=
      ((hterm m).1 _ (inl_high.mpr i.isLt) _ (by simp)).trans (hcut m)
    exact square_gap (hr _) hC hbig hh
  let first : Fin m := ⟨0,hmpos⟩
  have hle : ∀ t : ℕ, ∀ ht : 2*t < m,
      (q : ℝ)^t * r (.inl ⟨2*t, ht⟩) ≤ r (.inl first) := by
    intro t
    induction t with
    | zero =>
      intro ht
      simp [first]
    | succ t ih =>
      intro ht
      have ht' : 2*t < m := by omega
      let i : Fin m := ⟨2*t,ht'⟩
      let j : Fin m := ⟨2*t+1,by omega⟩
      let l : Fin m := ⟨2*(t+1),ht⟩
      have h := hstep i j l (by dsimp [i,j]; omega) (by dsimp [j,l]; omega)
      rw [pow_succ, mul_assoc]
      exact (mul_le_mul_of_nonneg_left h (by positivity)).trans (ih ht')
  refine ⟨.inl first, ?_⟩
  have hL : 2*L < m := by omega
  calc
    _ = (q : ℝ)^L * 1 := by ring
    _ ≤ (q : ℝ)^L * r (.inl ⟨2*L,hL⟩) :=
      mul_le_mul_of_nonneg_left (hlast _) (by positivity)
    _ ≤ _ := hle L hL

end DegreeBound

namespace DegreeBound

lemma counterexample {m q L : ℕ} (hm : 2*L+1 = m) (hq : 4 ≤ q)
    (hbig : 4 * (16 * (m:ℝ)^2)^2 ≤ (q : ℝ)) (heven : Even q) :
    ∃ n : ℕ, n = (m+m)*q ∧ ∃ d : Fin n → ℕ, ∃ r : Fin n → ℝ,
      Admissible d ∧ IsSolution d r ∧ ∃ i, (q : ℝ)^L ≤ r i := by
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  obtain ⟨s, hpos, hrow⟩ := model_exists (weights (m := m) q) weights_symm
    (1/(q : ℝ)) (by positivity) (weights_bounds hq)
  have hrow' (i : Block m) : (∑ j, weights q i j) =
      ∑ j, probability (s i) (s j) := hrow i
  obtain ⟨j, hj⟩ := growing_high hm hq hbig s hpos hrow'
  let n := Fintype.card (Vertex m q)
  let e₀ : Fin n ≃ Vertex m q := (Fintype.equivFin _).symm
  let f : Fin n → ℕᵒᵈ := fun i => degrees m q (e₀ i)
  let e : Fin n ≃ Vertex m q := (Tuple.sort f).trans e₀
  let d : Fin n → ℕ := fun i => degrees m q (e i)
  let r : Fin n → ℝ := fun i => s (e i).1
  let w : Fin n → Fin n → ℝ := fun i j => simpleWeights (e i) (e j)
  have hlo (i : Fin n) : 2 ≤ d i := (degrees_bounds (by omega) hq (e i)).1
  have hs (i : Fin n) : (∑ j, w i j) = (d i : ℝ) := by
    change (∑ j, simpleWeights (e i) (e j)) = _
    rw [Equiv.sum_comp e]
    exact simple_sum hq (e i)
  refine ⟨n, by simp [n], d, r, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro i
    exact degrees_bounds (by omega) hq (e i)
  · intro i j hij
    exact Tuple.monotone_sort f hij
  · change Even (∑ i, degrees m q (e i))
    rw [Equiv.sum_comp e]
    exact degrees_even heven
  · exact strict_from_weights d w hlo (fun i => simple_diag (e i))
      (fun i j => simple_symm (e i) (e j))
      (fun i j h => simple_bounds hq (fun h' => h (e.injective h'))) hs
  · intro i
    exact hpos _
  · intro i
    change (degrees m q (e i) : ℝ) = ∑ j, probability (s (e i).1) (s (e j).1)
    rw [Equiv.sum_comp e (fun v : Vertex m q => probability (s (e i).1) (s v.1)),
      Fintype.sum_prod_type]
    simp only [sum_const, card_fin, nsmul_eq_mul]
    rw [← mul_sum, ← hrow']
    simp only [degrees, Nat.cast_sum, weights]
    rw [mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    field_simp [hq0.ne']
  · let v : Vertex m q := (j, ⟨0, by omega⟩)
    refine ⟨e.symm v, ?_⟩
    simpa [r, v] using hj

end DegreeBound

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_108295.main) := by
  rintro ⟨c,hc⟩
  obtain ⟨K,hK⟩ := exists_nat_gt c
  let L : ℕ := 2*K+1
  let m : ℕ := 2*L+1
  let C : ℕ := 16*m^2
  let q : ℕ := 2*(4*C^2+(m+m)+4)
  have hq : 4 ≤ q := by dsimp [q]; omega
  have hmq : m+m ≤ q := by dsimp [q]; omega
  have heven : Even q := by
    refine ⟨4*C^2+(m+m)+4, ?_⟩
    exact two_mul _
  have hbig' : 4*C^2 ≤ q := by dsimp [q]; omega
  have hbig : 4 * (16 * (m:ℝ)^2)^2 ≤ (q : ℝ) := by
    dsimp [C] at hbig'
    exact_mod_cast hbig'
  obtain ⟨n, hn, d, r, hd, hr, i, hi⟩ :=
    DegreeBound.counterexample (m := m) (L := L) (q := q) rfl hq hbig heven
  have hn1' : 1 ≤ n := by
    rw [hn]
    have hm : 1 ≤ m+m := by dsimp [m]; omega
    exact Nat.mul_pos (by omega) (by omega)
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn1'
  have hle : n ≤ q^2 := by
    rw [hn, pow_two]
    exact Nat.mul_le_mul_right q hmq
  have hq1 : 1 < (q:ℝ) := by exact_mod_cast (show 1 < q by omega)
  have hpow : (n:ℝ)^K ≤ (q:ℝ)^(2*K) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hle) _
  have hlt : (q:ℝ)^(2*K) < (q:ℝ)^L := by
    dsimp [L]
    rw [pow_succ]
    exact lt_mul_of_one_lt_right (by positivity) hq1
  have hbound := hc n d r hd hr i
  have hcr := Real.rpow_le_rpow_of_exponent_le hn1 (le_of_lt hK)
  rw [Real.rpow_natCast] at hcr
  exact (not_lt_of_ge ((hbound.trans hcr).trans hpow)) (hlt.trans_le hi)
