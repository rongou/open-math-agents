import OMAStatements.S_oeis_a250895

/-!
Transfer matrix over the rows. A row is r : Fin 6 → Fin 3 and `N k r` counts good arrays of k + 1 rows
starting with r. The kernel computes the vectors N 0, ..., N 10 as ternary tries (`V`), with successors
enumerated column by column (`H`), checks a(1..9) and the vector identity
N(k+10) - 12 N(k+9) + 60 N(k+8) - ... - 24 N(k+3) = 0 at k = 0; it propagates to every k by linearity.
-/

namespace A250895
open OMA.S_oeis_a250895 Finset PowerSeries

def T : ℕ → Type
  | 0 => ℕ
  | m + 1 => T m × T m × T m

def ch {m : ℕ} (t : T (m + 1)) : Fin 3 → T m
  | 0 => t.1
  | 1 => t.2.1
  | 2 => t.2.2

def bld : (m : ℕ) → (List (Fin 3) → ℕ) → T m
  | 0, f => f []
  | m + 1, f => (bld m fun l => f (0 :: l), bld m fun l => f (1 :: l), bld m fun l => f (2 :: l))

def get : (m : ℕ) → T m → List (Fin 3) → ℕ
  | 0, v, _ => v
  | m + 1, t, x :: l => get m (ch t x) l
  | _ + 1, _, [] => 0

def tsum : (m : ℕ) → T m → ℕ
  | 0, v => v
  | m + 1, t => tsum m t.1 + tsum m t.2.1 + tsum m t.2.2

def allT : (m : ℕ) → (List (Fin 3) → Bool) → Bool
  | 0, f => f []
  | m + 1, f => allT m (fun l => f (0 :: l)) && allT m (fun l => f (1 :: l)) && allT m (fun l => f (2 :: l))

def bB (p q r s : Fin 3) : Bool := Nat.testBit 1293125767983857140780343 (27 * p + 9 * q + 3 * r + s)

def H : (m : ℕ) → T m → Fin 3 → Fin 3 → List (Fin 3) → ℕ
  | 0, t, _, _, _ => t
  | m + 1, t, p, q, a :: u =>
    (if bB p a q 0 then H m t.1 a 0 u else 0) + (if bB p a q 1 then H m t.2.1 a 1 u else 0) +
    (if bB p a q 2 then H m t.2.2 a 2 u else 0)
  | _ + 1, _, _, _, [] => 0

def Gt (t : T 6) : List (Fin 3) → ℕ
  | a :: u => H 5 t.1 a 0 u + H 5 t.2.1 a 1 u + H 5 t.2.2 a 2 u
  | [] => 0

def V : ℕ → T 6
  | 0 => bld 6 fun _ => 1
  | k + 1 => bld 6 (Gt (V k))

def R (p q r s : Fin 3) : Prop := ((q : ℕ) : ℤ) - (p : ℕ) ≤ ((s : ℕ) : ℤ) - (r : ℕ) ∧ (((r : ℕ) : ℤ) - (p : ℕ)).natAbs ≤ (((s : ℕ) : ℤ) - (q : ℕ)).natAbs

instance : ∀ p q r s, Decidable (R p q r s) := fun p q r s => by unfold R; infer_instance

def D {m : ℕ} (U W : Fin (m + 1) → Fin 3) : Prop :=
  ∀ j : Fin m, R (U j.castSucc) (U j.succ) (W j.castSucc) (W j.succ)

instance {m : ℕ} (U W : Fin (m + 1) → Fin 3) : Decidable (D U W) := by unfold D; infer_instance

def good {k : ℕ} (x : Fin (k + 1) → Fin 6 → Fin 3) : Prop := ∀ i : Fin k, D (x i.castSucc) (x i.succ)

instance {k : ℕ} : DecidablePred (@good k) := fun x => by unfold good; infer_instance

def N : ℕ → (Fin 6 → Fin 3) → ℕ
  | 0, _ => 1
  | k + 1, r => ∑ s, if D r s then N k s else 0

theorem bB_iff (p q r s : Fin 3) : bB p q r s = true ↔ R p q r s := by
  revert p q r s; decide

theorem sum_cons {β : Type} [AddCommMonoid β] {m : ℕ} (g : (Fin (m + 1) → Fin 3) → β) :
    ∑ v, g v = ∑ x, ∑ v, g (Fin.cons x v) := by
  rw [← (Fin.consEquiv fun _ => Fin 3).sum_comp, Fintype.sum_prod_type]; rfl

theorem D_cons {m : ℕ} (a b : Fin 3) (U W : Fin (m + 1) → Fin 3) :
    D (Fin.cons a U : Fin (m + 2) → Fin 3) (Fin.cons b W) ↔ R a (U 0) b (W 0) ∧ D U W := by
  simp [D, Fin.forall_fin_succ]

theorem get_bld : ∀ (m : ℕ) (f : List (Fin 3) → ℕ) (l : List (Fin 3)), l.length = m →
    get m (bld m f) l = f l
  | 0, f, [], _ => rfl
  | m + 1, f, x :: l, h => by
    fin_cases x <;> exact get_bld m _ l (by simpa using h)

theorem tsum_spec : ∀ (m : ℕ) (t : T m), tsum m t = ∑ s : Fin m → Fin 3, get m t (List.ofFn s)
  | 0, t => (Finset.sum_singleton (fun _ => (show ℕ from t)) _).symm
  | m + 1, t => by
    simp only [sum_cons, Fin.sum_univ_three, List.ofFn_cons, get, ch, tsum, tsum_spec m]

theorem allT_spec : ∀ (m : ℕ) (f : List (Fin 3) → Bool), allT m f = true →
    ∀ s : Fin m → Fin 3, f (List.ofFn s) = true
  | 0, f, h, s => by rw [List.ofFn_zero]; exact h
  | m + 1, f, h, s => by
    simp only [allT, Bool.and_eq_true] at h
    obtain ⟨x, v, rfl⟩ : ∃ x v, s = Fin.cons x v := ⟨s 0, Fin.tail s, (Fin.cons_self_tail s).symm⟩
    rw [List.ofFn_cons]
    fin_cases x
    exacts [allT_spec m _ h.1.1 v, allT_spec m _ h.1.2 v, allT_spec m _ h.2 v]

theorem H_spec : ∀ (m : ℕ) (t : T m) (p q : Fin 3) (u : Fin m → Fin 3),
    H m t p q (List.ofFn u) = ∑ v : Fin m → Fin 3,
      if D (Fin.cons p u : Fin (m + 1) → Fin 3) (Fin.cons q v) then get m t (List.ofFn v) else 0
  | 0, t, p, q, u => by
    simp only [List.ofFn_zero, H]
    exact (Finset.sum_singleton (fun _ => (show ℕ from t)) _).symm.trans
      (sum_congr rfl fun v _ => by rw [if_pos (show D _ _ from fun j => j.elim0)]; rfl)
  | m + 1, t, p, q, u => by
    obtain ⟨a, u, rfl⟩ : ∃ a u', u = Fin.cons a u' := ⟨u 0, Fin.tail u, (Fin.cons_self_tail u).symm⟩
    simp only [List.ofFn_cons, Fin.cons_zero, sum_cons, D_cons, Fin.sum_univ_three,
      ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, H, H_spec m, bB_iff, get, ch]

theorem G_spec (t : T 6) (r : Fin 6 → Fin 3) :
    Gt t (List.ofFn r) = ∑ s, if D r s then get 6 t (List.ofFn s) else 0 := by
  obtain ⟨a, r, rfl⟩ : ∃ a u', r = Fin.cons a u' := ⟨r 0, Fin.tail r, (Fin.cons_self_tail r).symm⟩
  rw [List.ofFn_cons, sum_cons, Fin.sum_univ_three]
  simp only [Gt, H_spec, List.ofFn_cons, get, ch]

theorem V_spec (k : ℕ) (r : Fin 6 → Fin 3) : get 6 (V k) (List.ofFn r) = N k r := by
  induction k generalizing r with
  | zero => exact get_bld 6 _ _ (by simp)
  | succ k ih =>
    rw [V, get_bld 6 _ _ (by simp), G_spec]
    simp only [ih, N]

theorem good_cons {k : ℕ} (r : Fin 6 → Fin 3) (y : Fin (k + 1) → Fin 6 → Fin 3) :
    good (Fin.cons r y : Fin (k + 2) → Fin 6 → Fin 3) ↔ D r (y 0) ∧ good y := by
  show (∀ i : Fin (k + 1), D _ _) ↔ D r (y 0) ∧ ∀ i : Fin k, D _ _
  simp [Fin.forall_fin_succ]

theorem card_chain (k : ℕ) (r : Fin 6 → Fin 3) :
    #{x : Fin (k + 1) → Fin 6 → Fin 3 | good x ∧ x 0 = r} = N k r := by
  induction k generalizing r with
  | zero =>
    show _ = 1
    rw [Finset.card_eq_one]
    exact ⟨fun _ => r, by ext x; simp [good, funext_iff, Fin.forall_fin_one]⟩
  | succ k ih =>
    rw [N]
    calc #{x : Fin (k + 2) → Fin 6 → Fin 3 | good x ∧ x 0 = r}
        = #{y : Fin (k + 1) → Fin 6 → Fin 3 | good y ∧ D r (y 0)} := by
          refine Finset.card_bij' (fun x _ => Fin.tail x) (fun y _ => Fin.cons r y) ?_ ?_ ?_ ?_
          · intro x hx
            simp only [mem_filter, mem_univ, true_and] at hx ⊢
            have hg := hx.1
            rw [← Fin.cons_self_tail x, good_cons, hx.2] at hg
            exact ⟨hg.2, hg.1⟩
          · intro y hy
            simp only [mem_filter, mem_univ, true_and] at hy ⊢
            exact ⟨(good_cons r y).2 ⟨hy.2, hy.1⟩, rfl⟩
          · intro x hx
            simp only [mem_filter, mem_univ, true_and] at hx
            rw [← hx.2]; exact Fin.cons_self_tail x
          · intro y _; simp
      _ = ∑ s, #{y ∈ {y : Fin (k + 1) → Fin 6 → Fin 3 | good y ∧ D r (y 0)} | y 0 = s} :=
          card_eq_sum_card_fiberwise (by simp)
      _ = _ := sum_congr rfl fun s _ => by
          rw [filter_filter]
          split_ifs with h
          · rw [← ih s]
            exact congrArg _ (filter_congr fun y _ =>
              ⟨fun ⟨⟨g, _⟩, e⟩ => ⟨g, e⟩, fun ⟨g, e⟩ => ⟨⟨g, e ▸ h⟩, e⟩⟩)
          · rw [card_eq_zero, filter_eq_empty_iff]
            rintro y - ⟨⟨-, hd⟩, rfl⟩
            exact h hd

theorem a_eq (n : ℕ) : a n = ∑ r, N n r := by
  change Nat.card {x // good x} = _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [card_eq_sum_card_fiberwise (f := fun x => x 0) (t := univ) (by simp)]
  exact sum_congr rfl fun r _ => by rw [← card_chain, filter_filter]

theorem a_tsum (n : ℕ) : a n = tsum 6 (V n) := by
  simp only [a_eq, tsum_spec, V_spec]

set_option maxRecDepth 100000 in
theorem comp : tsum 6 (V 1) = 3673 ∧ tsum 6 (V 2) = 11029 ∧ tsum 6 (V 3) = 33821 ∧ tsum 6 (V 4) = 102789 ∧ tsum 6 (V 5) = 305429 ∧ tsum 6 (V 6) = 890199 ∧ tsum 6 (V 7) = 2553537 ∧ tsum 6 (V 8) = 7243359 ∧ tsum 6 (V 9) = 20421217 ∧
    allT 6 (fun l => get 6 (V 10) l + 60 * get 6 (V 8) l + 255 * get 6 (V 6) l +
      116 * get 6 (V 4) l == 12 * get 6 (V 9) l + 162 * get 6 (V 7) l + 234 * get 6 (V 5) l +
      24 * get 6 (V 3) l) = true := by
  decide +kernel

theorem rec_N (k : ℕ) (r : Fin 6 → Fin 3) :
    N (k + 10) r + 60 * N (k + 8) r + 255 * N (k + 6) r + 116 * N (k + 4) r =
      12 * N (k + 9) r + 162 * N (k + 7) r + 234 * N (k + 5) r + 24 * N (k + 3) r := by
  induction k generalizing r with
  | zero =>
    have := allT_spec 6 _ comp.2.2.2.2.2.2.2.2.2 r
    simp only [V_spec, beq_iff_eq] at this
    exact this
  | succ k ih =>
    have hs : ∀ j, N (j + 1) r = ∑ s, if D r s then N j s else 0 := fun _ => rfl
    rw [show k + 1 + 10 = k + 10 + 1 from rfl, show k + 1 + 9 = k + 9 + 1 from rfl,
      show k + 1 + 8 = k + 8 + 1 from rfl, show k + 1 + 7 = k + 7 + 1 from rfl,
      show k + 1 + 6 = k + 6 + 1 from rfl, show k + 1 + 5 = k + 5 + 1 from rfl,
      show k + 1 + 4 = k + 4 + 1 from rfl, show k + 1 + 3 = k + 3 + 1 from rfl]
    simp only [hs, mul_sum, mul_ite, mul_zero, ← sum_add_distrib]
    exact sum_congr rfl fun s _ => by split_ifs <;> simp [ih s]

theorem rec_a (k : ℕ) : (a (k + 10) : ℚ) = 12 * a (k + 9) - 60 * a (k + 8) + 162 * a (k + 7) -
    255 * a (k + 6) + 234 * a (k + 5) - 116 * a (k + 4) + 24 * a (k + 3) := by
  have h : a (k + 10) + 60 * a (k + 8) + 255 * a (k + 6) + 116 * a (k + 4) =
      12 * a (k + 9) + 162 * a (k + 7) + 234 * a (k + 5) + 24 * a (k + 3) := by
    simp only [a_eq, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun r _ => rec_N k r
  have := congrArg (Nat.cast : ℕ → ℚ) h
  push_cast at this
  linarith

def Pc : ℕ → ℤ
  | 0 => 1 | 1 => -12 | 2 => 60 | 3 => -162 | 4 => 255 | 5 => -234 | 6 => 116 | 7 => -24 | _ => 0
def Mc : ℕ → ℤ
  | 0 => 3673 | 1 => -33047 | 2 => 121853 | 3 => -236349 | 4 => 251138 | 5 => -133698 | 6 => 14708 | 7 => 21650 | 8 => -8800 | _ => 0

end A250895

set_option maxRecDepth 20000 in
open OMA.S_oeis_a250895 A250895 Finset PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a250895.main := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -⟩ := comp
  simp only [← a_tsum] at h1 h2 h3 h4 h5 h6 h7 h8 h9
  have hprod : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * ((1 - X) ^ 3 * (1 - 2 * X) ^ 3 * (1 - 3 * X)) = X * (3673 - 33047 * X + 121853 * X ^ 2 - 236349 * X ^ 3 + 251138 * X ^ 4 - 133698 * X ^ 5 + 14708 * X ^ 6 + 21650 * X ^ 7 - 8800 * X ^ 8) := by
    have hQ : ((1 - X) ^ 3 * (1 - 2 * X) ^ 3 * (1 - 3 * X) : ℚ⟦X⟧) = ∑ i ∈ range 8, C (Pc i : ℚ) * X ^ i := by
      simp [sum_range_succ, Pc, map_intCast]; ring
    have hM : (X * (3673 - 33047 * X + 121853 * X ^ 2 - 236349 * X ^ 3 + 251138 * X ^ 4 - 133698 * X ^ 5 + 14708 * X ^ 6 + 21650 * X ^ 7 - 8800 * X ^ 8) : ℚ⟦X⟧) = ∑ i ∈ range 9, C (Mc i : ℚ) * X ^ (i + 1) := by
      simp [sum_range_succ, Mc, map_intCast]; ring
    rw [hQ, hM]
    ext n
    simp only [mul_sum, map_sum, coeff_C_mul_X_pow]
    simp only [mul_left_comm _ (C _), coeff_C_mul, coeff_mul_X_pow', coeff_mk]
    by_cases hn : n ≤ 9
    · interval_cases n
      all_goals simp only [sum_range_succ, sum_range_zero, Pc, Mc]
      all_goals norm_num only [h1, h2, h3, h4, h5, h6, h7, h8, h9, if_true, if_false]
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 10 := ⟨n - 10, by omega⟩
      simp only [sum_range_succ, sum_range_zero, Pc, Mc, show k + 10 - 0 = k + 10 by omega, show k + 10 - 1 = k + 9 by omega, show k + 10 - 2 = k + 8 by omega, show k + 10 - 3 = k + 7 by omega, show k + 10 - 4 = k + 6 by omega, show k + 10 - 5 = k + 5 by omega, show k + 10 - 6 = k + 4 by omega, show k + 10 - 7 = k + 3 by omega, show k + 10 ≠ 1 by omega, show k + 10 ≠ 2 by omega, show k + 10 ≠ 3 by omega, show k + 10 ≠ 4 by omega, show k + 10 ≠ 5 by omega, show k + 10 ≠ 6 by omega, show k + 10 ≠ 7 by omega, show k + 10 ≠ 8 by omega, show k + 10 ≠ 9 by omega, show k + 10 ≠ 0 by omega, show k + 9 ≠ 0 by omega, show k + 8 ≠ 0 by omega, show k + 7 ≠ 0 by omega, show k + 6 ≠ 0 by omega, show k + 5 ≠ 0 by omega, show k + 4 ≠ 0 by omega, show k + 3 ≠ 0 by omega, if_true, if_false, le_add_iff_nonneg_left, zero_le]
      norm_num
      linarith [rec_a k]
  have F : ∀ m : ℕ, (a (m + 3) : ℚ) = -877 + 1553 * 2 ^ m + 17956 * 3 ^ m + (976 - 2779 * 2 ^ m / 2) * (m + 3) + (282 + 3087 * 2 ^ m / 2) * (m + 3) ^ 2 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm : m ≤ 6
      · interval_cases m <;> norm_num [h3, h4, h5, h6, h7, h8, h9]
      · obtain ⟨j, rfl⟩ : ∃ j, m = j + 7 := ⟨m - 7, by omega⟩
        have hr : (a (j + 7 + 3) : ℚ) = 12 * a (j + 6 + 3) - 60 * a (j + 5 + 3) + 162 * a (j + 4 + 3) -
            255 * a (j + 3 + 3) + 234 * a (j + 2 + 3) - 116 * a (j + 1 + 3) + 24 * a (j + 3) := rec_a j
        rw [hr, ih j (by omega), ih (j + 1) (by omega), ih (j + 2) (by omega), ih (j + 3) (by omega),
          ih (j + 4) (by omega), ih (j + 5) (by omega), ih (j + 6) (by omega)]
        push_cast; ring
  refine ⟨fun n hn => ?_, ?_, fun n hn => ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 10 := ⟨n - 10, by omega⟩
    have h := rec_a k
    rw [show k + 10 - 1 = k + 9 by omega, show k + 10 - 2 = k + 8 by omega, show k + 10 - 3 = k + 7 by omega,
      show k + 10 - 4 = k + 6 by omega, show k + 10 - 5 = k + 5 by omega, show k + 10 - 6 = k + 4 by omega,
      show k + 10 - 7 = k + 3 by omega]
    exact_mod_cast h
  · rw [G, ← hprod, mul_assoc, PowerSeries.mul_inv_cancel _ (by simp), mul_one]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    have e1 : (2 : ℚ) ^ (-3 + ((m + 3 : ℕ) : ℤ)) = 2 ^ m := by
      rw [show -3 + ((m + 3 : ℕ) : ℤ) = ((m : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
    have e2 : (3 : ℚ) ^ (-3 + ((m + 3 : ℕ) : ℤ)) = 3 ^ m := by
      rw [show -3 + ((m + 3 : ℕ) : ℤ) = ((m : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
    have e3 : (2 : ℚ) ^ (-4 + ((m + 3 : ℕ) : ℤ)) = 2 ^ m / 2 := by
      rw [show -4 + ((m + 3 : ℕ) : ℤ) = (m : ℤ) - 1 by push_cast; ring, zpow_sub₀ two_ne_zero, zpow_natCast, zpow_one]
    rw [F m, e1, e2, e3]; push_cast; ring
