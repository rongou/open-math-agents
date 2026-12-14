import OMAStatements.S_mo_490146
import Mathlib

-- Problem: mo-490146
-- Upstream: https://mathoverflow.net/questions/490146
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_490146
open OMA.S_mo_490146
open scoped BigOperators

theorem sf {n : Nat} (f : Fin n → ℚ) : sumFin f = ∑ i, f i := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih => rw [sumFin, ih, Fin.sum_univ_castSucc]

theorem sfi {n : Nat} (f : Fin n → Int) : sumFinInt f = ∑ i, f i := by
  induction n with
  | zero => simp [sumFinInt]
  | succ n ih => rw [sumFinInt, ih, Fin.sum_univ_castSucc]

theorem diag_zero {n : Nat} {X : Mat n} (hX : IsSkew X) (i : Fin n) : X i i = 0 := by
  have h := hX i i
  linarith

theorem mul_entry {n : Nat} (X Y : Mat n) (i j : Fin n) :
    matMul X Y i j = ∑ k, X i k * Y k j := by
  simp [matMul, sf]

theorem basis_skew {n : Nat} (a b : Fin n) : IsSkew (skewBasis a b) := by
  intro i j
  simp only [skewBasis, and_comm (a := j = a), and_comm (a := j = b)]
  ring

theorem mul_basis {n : Nat} (Y : Mat n) (a b i j : Fin n) :
    matMul Y (skewBasis a b) i j =
      (if j = b then Y i a else 0) - (if j = a then Y i b else 0) := by
  rw [mul_entry]
  simp only [skewBasis, mul_sub, Finset.sum_sub_distrib]
  congr 1 <;> split_ifs <;> simp_all [Finset.sum_ite_eq']

theorem basis_mul {n : Nat} (Y : Mat n) (a b i j : Fin n) :
    matMul (skewBasis a b) Y i j =
      (if i = a then Y b j else 0) - (if i = b then Y a j else 0) := by
  rw [mul_entry]
  simp only [skewBasis, sub_mul, Finset.sum_sub_distrib]
  congr 1 <;> split_ifs <;> simp_all [Finset.sum_ite_eq']

theorem bracket_basis {n : Nat} (Y : Mat n) (a b i j : Fin n) :
    matBracket Y (skewBasis a b) i j =
      (if j = b then Y i a else 0) - (if j = a then Y i b else 0) -
      ((if i = a then Y b j else 0) - (if i = b then Y a j else 0)) := by
  simp [matBracket, matSub, mul_basis, basis_mul]

theorem bracket_diag {n : Nat} (X Y : Mat n) (hX : IsSkew X) (hY : IsSkew Y)
    (a b : Fin n) (hab : a ≠ b) :
    matBracket X (matBracket Y (skewBasis a b)) a b =
      matMul X Y a a + matMul X Y b b + 2 * (X a b * Y a b) := by
  change matMul X (matBracket Y (skewBasis a b)) a b -
    matMul (matBracket Y (skewBasis a b)) X a b = _
  simp [mul_entry, bracket_basis, hab, Ne.symm hab, diag_zero hY,
    mul_add, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    mul_ite, ite_mul, Finset.sum_ite_eq']
  have h : (∑ k, Y b k * X k b) = ∑ k, X b k * Y k b := by
    apply Finset.sum_congr rfl
    intro k _
    rw [hX k b, hY k b]
    ring
  rw [h]
  ring

theorem half_sum {n : Nat} (f : Fin n → Fin n → ℚ)
    (hf : ∀ a b, f a b = f b a) :
    2 * (∑ a, ∑ b, if a.val < b.val then f a b else 0) =
      (∑ a, ∑ b, f a b) - ∑ a, f a a := by
  have hswap : (∑ a : Fin n, ∑ b : Fin n, if b.val < a.val then f a b else 0) =
      ∑ a : Fin n, ∑ b : Fin n, if a.val < b.val then f a b else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [hf b a]
  have hsplit : (∑ a : Fin n, ∑ b : Fin n, f a b) =
      ∑ a : Fin n, ∑ b : Fin n,
        ((if a.val < b.val then f a b else 0) +
        (if b.val < a.val then f a b else 0) +
        (if a = b then f a b else 0)) := by
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rcases lt_trichotomy a.val b.val with h | h | h
    · have hn : a ≠ b := fun he => (ne_of_lt h) (congrArg Fin.val he)
      simp [h, hn, not_lt_of_gt h]
    · have he : a = b := Fin.ext h
      subst b
      simp
    · have hn : a ≠ b := fun he => (ne_of_gt h) (congrArg Fin.val he)
      simp [h, hn, not_lt_of_gt h]
  rw [hsplit]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, hswap]
  ring

theorem killing_eq {n : Nat} (X Y : Mat n) (hX : IsSkew X) (hY : IsSkew Y) :
    killingForm X Y = ((n : ℚ) - 2) * matTrace (matMul X Y) := by
  let d : Fin n → ℚ := fun a => matMul X Y a a
  let f : Fin n → Fin n → ℚ := fun a b => d a + d b + 2 * (X a b * Y a b)
  have hf : ∀ a b, f a b = f b a := by
    intro a b
    dsimp [f]
    rw [hX a b, hY a b]
    ring
  have hk : killingForm X Y = ∑ a, ∑ b, if a.val < b.val then f a b else 0 := by
    simp only [OMA.S_mo_490146.killingForm, sf]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    split_ifs with hab
    · exact bracket_diag X Y hX hY a b (fun e => (ne_of_lt hab) (congrArg Fin.val e))
    · rfl
  have htrace : matTrace (matMul X Y) = ∑ a, d a := by simp [matTrace, sf, d]
  have hdiag : (∑ a, f a a) = 2 * ∑ a, d a := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    simp [f, diag_zero hX]
    ring
  have hxy : (∑ a : Fin n, ∑ b : Fin n, X a b * Y a b) = -(∑ a, d a) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro a _
    simp only [d, mul_entry, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro b _
    rw [hY b a]
    ring
  have hfull : (∑ a, ∑ b, f a b) = 2 * (n : ℚ) * (∑ a, d a) - 2 * (∑ a, d a) := by
    simp only [f, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hxy]
    ring
  have h := half_sum f hf
  rw [← hk, hdiag, hfull, ← htrace] at h
  linarith

theorem basis_trace {n : Nat} (a b c d : Fin n) (hab : a.val < b.val) (hcd : c.val < d.val) :
    traceMetric (skewBasis a b) (skewBasis c d) =
      if a = c ∧ b = d then 1 else 0 := by
  have hno : ¬ (a = d ∧ b = c) := by
    rintro ⟨rfl, rfl⟩
    omega
  simp only [traceMetric, matTrace, sf, basis_mul, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [skewBasis]
  by_cases hac : a = c <;> by_cases hbd : b = d <;>
    by_cases had : a = d <;> by_cases hbc : b = c <;>
    simp_all [eq_comm]

theorem op_entry {n : Nat} (a b i j : Fin n) (hab : a ≠ b) :
    matMul (skewBasis a b) (skewBasis a b) i j =
      - ((if i = a ∧ j = a then 1 else 0) + (if i = b ∧ j = b then 1 else 0)) := by
  simp [mul_basis, skewBasis, hab, Ne.symm hab]
  by_cases h₁ : i = a <;> by_cases h₂ : i = b <;>
    by_cases h₃ : j = a <;> by_cases h₄ : j = b <;>
    simp_all

theorem op_eq (n : Nat) :
    casimirOpTr n = matSmul ((n : ℚ) - 1) (matId n) := by
  funext i j
  let f : Fin n → Fin n → ℚ := fun a b =>
    (if i = a ∧ j = a then 1 else 0) + (if i = b ∧ j = b then 1 else 0)
  have hf : ∀ a b, f a b = f b a := by intro a b; exact add_comm _ _
  have h : casimirOpTr n i j = ∑ a, ∑ b, if a.val < b.val then f a b else 0 := by
    simp only [casimirOpTr, sf, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    split_ifs with hab
    · rw [op_entry a b i j (fun e => (ne_of_lt hab) (congrArg Fin.val e))]
      simp [f]
    · simp
  have hs : (∑ a : Fin n, (if i = a ∧ j = a then (1 : ℚ) else 0)) =
      if i = j then 1 else 0 := by
    by_cases hij : i = j
    · subst j
      simp [Finset.sum_ite_eq]
    · have hzero : ∀ a : Fin n, ¬ (i = a ∧ j = a) := fun a h => hij (h.1.trans h.2.symm)
      simp [hzero, hij]
  have hd : (∑ a, f a a) = 2 * (if i = j then (1 : ℚ) else 0) := by
    simp only [f, Finset.sum_add_distrib, hs]
    ring
  have hfull : (∑ a, ∑ b, f a b) = 2 * (n : ℚ) * (if i = j then 1 else 0) := by
    simp only [f, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [← Finset.mul_sum, hs]
    ring
  have hh := half_sum f hf
  rw [← h, hd, hfull] at hh
  change casimirOpTr n i j = ((n : ℚ) - 1) * (if i = j then 1 else 0)
  linarith

def firstIdx (n : Nat) (hn : 3 ≤ n) : Fin (n / 2) := ⟨0, by omega⟩

theorem first_val (n : Nat) (hn : 3 ≤ n) : (firstIdx n hn).val = 0 := rfl

theorem first_eq {n : Nat} (hn : 3 ≤ n) (i : Fin (n / 2)) :
    i = firstIdx n hn ↔ i.val = 0 := by
  constructor
  · rintro rfl
    rfl
  · intro h
    exact Fin.ext h

theorem std_dom (n : Nat) : IsDominantSO n (stdWeight n) := by
  constructor
  · intro i j hij
    have hj : j.val ≠ 0 := by omega
    simp only [stdWeight, hj, if_false]
    split_ifs <;> omega
  · intro _ i
    simp only [stdWeight]
    split_ifs <;> omega

theorem std_cas (n : Nat) (hn : 3 ≤ n) :
    casimirTr n (stdWeight n) = (n : Int) - 1 := by
  rw [casimirTr, sfi]
  rw [Finset.sum_eq_single (firstIdx n hn)]
  · simp [stdWeight, first_val]
    omega
  · intro i _ hi
    have hv : i.val ≠ 0 := fun h => hi ((first_eq hn i).2 h)
    simp [stdWeight, hv]
  · simp

theorem weight_nonneg {n : Nat} {lam : Fin (n / 2) → Int}
    (hdom : IsDominantSO n lam) (i : Fin (n / 2))
    (hi : ¬(i.val + 1 = n / 2 ∧ n % 2 = 0)) :
    0 ≤ lam i := by
  by_cases ho : n % 2 = 1
  · exact hdom.2 ho i
  · let j : Fin (n / 2) := ⟨n / 2 - 1, by have := i.isLt; omega⟩
    have hij : i.val < j.val := by
      have := i.isLt
      dsimp [j]
      omega
    have hj : j.val + 1 = n / 2 ∧ n % 2 = 0 := by
      have := i.isLt
      dsimp [j]
      omega
    have h := hdom.1 i j hij
    rw [if_pos hj] at h
    omega

theorem first_pos {n : Nat} (hn : 3 ≤ n) {lam : Fin (n / 2) → Int}
    (hdom : IsDominantSO n lam) (hne : lam ≠ (fun _ => 0)) :
    1 ≤ lam (firstIdx n hn) := by
  have hnn : 0 ≤ lam (firstIdx n hn) := by
    apply weight_nonneg hdom
    rw [first_val]
    omega
  by_contra hh
  have hz : lam (firstIdx n hn) = 0 := by omega
  apply hne
  funext i
  by_cases hi : i = firstIdx n hn
  · simpa [hi] using hz
  · have hv : i.val ≠ 0 := fun h => hi ((first_eq hn i).2 h)
    have h := hdom.1 (firstIdx n hn) i (by rw [first_val]; omega)
    rw [hz] at h
    split_ifs at h with he
    · omega
    · have hh := weight_nonneg hdom i he
      omega

def term (n : Nat) (lam : Fin (n / 2) → Int) (i : Fin (n / 2)) : Int :=
  lam i * (lam i + (n : Int) - 2 * ((i.val : Int) + 1))

theorem term_nonneg {n : Nat} {lam : Fin (n / 2) → Int}
    (hdom : IsDominantSO n lam) (i : Fin (n / 2)) :
    0 ≤ term n lam i := by
  have hbound := i.isLt
  have hr : 0 ≤ (n : Int) - 2 * ((i.val : Int) + 1) := by omega
  by_cases he : i.val + 1 = n / 2 ∧ n % 2 = 0
  · have h0 : (n : Int) - 2 * ((i.val : Int) + 1) = 0 := by omega
    unfold term
    rw [show lam i + (n : Int) - 2 * ((i.val : Int) + 1) = lam i by omega]
    exact mul_self_nonneg _
  · have h := weight_nonneg hdom i he
    exact mul_nonneg h (by omega)

theorem term_pos {n : Nat} {lam : Fin (n / 2) → Int}
    (hdom : IsDominantSO n lam) (i : Fin (n / 2)) (hi : lam i ≠ 0) :
    0 < term n lam i := by
  have hbound := i.isLt
  have hr : 0 ≤ (n : Int) - 2 * ((i.val : Int) + 1) := by omega
  by_cases he : i.val + 1 = n / 2 ∧ n % 2 = 0
  · have h0 : (n : Int) - 2 * ((i.val : Int) + 1) = 0 := by omega
    unfold term
    rw [show lam i + (n : Int) - 2 * ((i.val : Int) + 1) = lam i by omega]
    exact mul_self_pos.mpr hi
  · have h := weight_nonneg hdom i he
    exact mul_pos (by omega) (by omega)

theorem minimum (n : Nat) (hn : 3 ≤ n) (lam : Fin (n / 2) → Int)
    (hdom : IsDominantSO n lam) (hne : lam ≠ (fun _ => 0)) :
    (n : Int) - 1 ≤ casimirTr n lam ∧
    (casimirTr n lam = (n : Int) - 1 ↔ lam = stdWeight n) := by
  let z := firstIdx n hn
  have hz : 1 ≤ lam z := first_pos hn hdom hne
  have hzv : z.val = 0 := rfl
  have hf : term n lam z = lam z * (lam z + (n : Int) - 2) := by
    simp [term, hzv]
  have hfirst : (n : Int) - 1 ≤ term n lam z := by
    rw [hf]
    nlinarith [mul_nonneg (show 0 ≤ lam z - 1 by omega)
      (show 0 ≤ lam z + (n : Int) - 1 by omega)]
  have hsum : casimirTr n lam =
      (∑ i ∈ Finset.univ.erase z, term n lam i) + term n lam z := by
    unfold casimirTr
    rw [sfi]
    exact (Finset.sum_erase_add _ _ (Finset.mem_univ z)).symm
  have hrest : 0 ≤ ∑ i ∈ Finset.univ.erase z, term n lam i :=
    Finset.sum_nonneg (fun i _ => term_nonneg hdom i)
  constructor
  · omega
  constructor
  · intro he
    have hfirsteq : term n lam z = (n : Int) - 1 := by omega
    have hresteq : (∑ i ∈ Finset.univ.erase z, term n lam i) = 0 := by omega
    have hz1 : lam z = 1 := by
      by_contra hh
      have hpos := mul_pos (show 0 < lam z - 1 by omega)
        (show 0 < lam z + (n : Int) - 1 by omega)
      rw [hf] at hfirsteq
      nlinarith
    funext i
    by_cases hi : i = z
    · subst i
      simp [stdWeight, hzv, hz1]
    · have hv : i.val ≠ 0 := fun h => hi ((first_eq hn i).2 h)
      simp only [stdWeight, hv, if_false]
      by_contra hne0
      have hpos := term_pos hdom i hne0
      have hle : term n lam i ≤ ∑ i ∈ Finset.univ.erase z, term n lam i :=
        Finset.single_le_sum (fun j _ => term_nonneg hdom j) (by simp [hi])
      omega
  · rintro rfl
    exact std_cas n hn

theorem sum_idx (r : Nat) :
    (∑ i : Fin r, (i.val : ℚ)) = (r : ℚ) * ((r : ℚ) - 1) / 2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_succ, ih]
    ring

theorem spin_cas (n : Nat) :
    casimirTrRat n (spinWeight n) = ((n : ℚ) * ((n : ℚ) - 1)) / 8 := by
  rw [casimirTrRat, sf]
  simp only [spinWeight]
  have h : ∀ i : Fin (n / 2),
      (1 / 2 : ℚ) * (1 / 2 + (n : ℚ) - 2 * ((i.val : ℚ) + 1)) =
        (n : ℚ) / 2 - 3 / 4 - (i.val : ℚ) := by
    intro i
    ring
  simp only [h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, sum_idx]
  have hpar : n = 2 * (n / 2) ∨ n = 2 * (n / 2) + 1 := by omega
  rcases hpar with he | ho
  · have hcast : (n : ℚ) = 2 * ((n / 2 : Nat) : ℚ) := by exact_mod_cast he
    rw [hcast]
    ring
  · have hcast : (n : ℚ) = 2 * ((n / 2 : Nat) : ℚ) + 1 := by exact_mod_cast ho
    rw [hcast]
    ring

end OMA.Aux_mo_490146

open OMA.S_mo_490146 OMA.Aux_mo_490146

theorem OMA.solution : type_of% @OMA.S_mo_490146.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n X Y hX hY
    have h := killing_eq X Y hX hY
    refine ⟨h, ?_⟩
    rw [killingMetric, h, traceMetric]
    ring
  · intro n a b c d hab hcd
    exact ⟨basis_skew a b, basis_trace a b c d hab hcd⟩
  · intro n hn
    refine ⟨op_eq n, ?_⟩
    rw [casimirOpKilling, op_eq]
    funext i j
    simp only [matSmul]
    ring
  · intro n hn
    have hnr : (3 : ℚ) ≤ n := by exact_mod_cast hn
    have hp : 0 < 2 * ((n : ℚ) - 2) := by linarith
    have hs := std_cas n hn
    refine ⟨std_dom n, ?_, ?_, hs, ?_, ?_⟩
    · intro h
      have hh := congrFun h (firstIdx n hn)
      simp [stdWeight, first_val] at hh
    · simp [casimirTr, sfi]
    · rw [casimirKilling, hs]
      push_cast
      rfl
    · intro lam hd he
      obtain ⟨hle, heq⟩ := minimum n hn lam hd he
      refine ⟨⟨hle, ?_⟩, heq, ?_⟩
      · rw [casimirKilling, div_le_div_iff_of_pos_right hp]
        exact_mod_cast hle
      · rw [casimirKilling, div_left_inj' (ne_of_gt hp), ← heq]
        constructor <;> intro h <;> exact_mod_cast h
  · intro k
    have h : casimirTr 3 (fun _ => (k : Int)) = (k : Int) * ((k : Int) + 1) := by
      norm_num [casimirTr, sumFinInt]
      ring_nf
      simp
    refine ⟨?_, h, ?_⟩
    · constructor
      · intro i j hij
        have hi := i.isLt
        have hj := j.isLt
        omega
      · intro _ i
        positivity
    · rw [casimirKilling, h]
      push_cast
      norm_num
  · intro n hn
    have hnr : (3 : ℚ) ≤ n := by exact_mod_cast hn
    have hp : 0 < 2 * ((n : ℚ) - 2) := by linarith
    have hq : 0 < (n : ℚ) - 1 := by linarith
    have hs := spin_cas n
    have hs' : casimirTrRat n (spinWeight n) = ((n : ℚ) / 8) * ((n : ℚ) - 1) := by
      rw [hs]
      ring
    have ht : casimirTrRat n (spinWeight n) < (n : ℚ) - 1 ↔ n < 8 := by
      rw [hs']
      constructor
      · intro h
        have hh : ((n : ℚ) / 8) * ((n : ℚ) - 1) < 1 * ((n : ℚ) - 1) := by linarith
        have hh' := (mul_lt_mul_iff_of_pos_right hq).1 hh
        have hh'' : (n : ℚ) < 8 := by linarith
        exact_mod_cast hh''
      · intro h
        have hh : (n : ℚ) < 8 := by exact_mod_cast h
        have hh' := (mul_lt_mul_iff_of_pos_right hq).2 (show (n : ℚ) / 8 < 1 by linarith)
        linarith
    have he : casimirTrRat n (spinWeight n) = (n : ℚ) - 1 ↔ n = 8 := by
      constructor
      · intro h
        rw [hs'] at h
        have hh : (n : ℚ) = 8 := by
          have hh : ((n : ℚ) / 8) * ((n : ℚ) - 1) = 1 * ((n : ℚ) - 1) := by linarith
          have hh' := (mul_left_inj' (ne_of_gt hq)).1 hh
          linarith
        exact_mod_cast hh
      · intro h
        subst n
        norm_num [spin_cas]
    have hg : casimirTrRat n (spinWeight n) > (n : ℚ) - 1 ↔ 8 < n := by
      rw [gt_iff_lt, hs']
      constructor
      · intro h
        have hh : 1 * ((n : ℚ) - 1) < ((n : ℚ) / 8) * ((n : ℚ) - 1) := by linarith
        have hh' := (mul_lt_mul_iff_of_pos_right hq).1 hh
        have hh'' : (8 : ℚ) < n := by linarith
        exact_mod_cast hh''
      · intro h
        have hh : (8 : ℚ) < n := by exact_mod_cast h
        have hh' := (mul_lt_mul_iff_of_pos_right hq).2 (show 1 < (n : ℚ) / 8 by linarith)
        linarith
    refine ⟨hs, ?_, ht, he, hg, ?_, ?_, ?_⟩
    · rw [casimirKillingRat, hs]
      have hn2 : (n : ℚ) - 2 ≠ 0 := by linarith
      field_simp
      ring
    · rw [casimirKillingRat, div_lt_div_iff_of_pos_right hp]
      exact ht
    · rw [casimirKillingRat, div_left_inj' (ne_of_gt hp)]
      exact he
    · rw [gt_iff_lt, casimirKillingRat, div_lt_div_iff_of_pos_right hp]
      exact hg
