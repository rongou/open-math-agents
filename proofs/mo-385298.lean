import OMAStatements.S_mo_385298
import Mathlib.Algebra.Field.MinimalAxioms
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.RelClasses
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open OMA.S_mo_385298
open scoped BigOperators

namespace OMA.P_mo_385298

noncomputable abbrev fieldOf {F : Type} (K : OrderedField F) : Field F := by
  classical
  letI : Zero F := ⟨K.zero⟩
  letI : One F := ⟨K.one⟩
  letI : Add F := ⟨K.add⟩
  letI : Mul F := ⟨K.mul⟩
  letI : Neg F := ⟨K.neg⟩
  letI : Inv F := ⟨fun a => if a = K.zero then K.zero else K.inv a⟩
  exact Field.ofMinimalAxioms F K.add_assoc K.zero_add
    (fun a => (K.add_comm _ _).trans (K.add_neg a)) K.mul_assoc K.mul_comm K.one_mul
    (fun a h => by
      change K.mul a (if a = K.zero then K.zero else K.inv a) = K.one
      have hK : a ≠ K.zero := h
      rw [if_neg hK]
      exact K.mul_inv hK)
    (by change (if K.zero = K.zero then K.zero else K.inv K.zero) = K.zero; rw [if_pos rfl])
    K.left_distrib ⟨K.zero, K.one, fun h => K.lt_irrefl _ (h ▸ K.zero_lt_one)⟩

noncomputable abbrev orderOf {F : Type} (K : OrderedField F) : LinearOrder F := by
  classical
  letI : IsStrictTotalOrder F K.lt :=
    { irrefl := K.lt_irrefl
      trans := fun _ _ _ => K.lt_trans
      trichotomous := fun a b hab hba => (K.le_total a b).resolve_left hab |>.resolve_right hba }
  exact linearOrderOfSTO K.lt

theorem orderedOf {F : Type} (K : OrderedField F) :
    @IsStrictOrderedRing F (fieldOf K).toSemiring (orderOf K).toPartialOrder := by
  let := fieldOf K
  let := orderOf K
  exact
    { zero_le_one := Or.inr K.zero_lt_one
      add_le_add_right := fun a b h c => h.elim (fun e => Or.inl (congrArg (K.add c) e))
        (fun h => Or.inr (K.lt_add_left c h))
      add_le_add_left := fun a b h c => by
        rw [add_comm a c, add_comm b c]
        exact h.elim (fun e => Or.inl (congrArg (K.add c) e)) (fun h => Or.inr (K.lt_add_left c h))
      le_of_add_le_add_left := fun a b c h => by
        by_contra hn
        exact (not_le_of_gt (K.lt_add_left a (lt_of_not_ge hn))) h
      mul_lt_mul_of_pos_left := fun a ha b c h => K.lt_mul_pos ha h
      mul_lt_mul_of_pos_right := fun a ha b c h => by
        rw [mul_comm b a, mul_comm c a]
        exact K.lt_mul_pos ha h }

variable {F : Type} [Field F] {r n : Nat}

def avg (w x : Fin r → F) : F := (∑ i, w i * x i) / ∑ i, w i

theorem avg_scale (w x : Fin r → F) (l : F) (hl : l ≠ 0) :
    avg (fun i => l * w i) x = avg w x := by
  simp only [avg, mul_assoc, ← Finset.mul_sum, mul_div_mul_left _ _ hl]

theorem avg_dot (A : Fin r → Fin n → F) (w : Fin r → F) (c : Fin n → F) :
    (∑ j, c j * avg w (fun i => A i j)) = avg w (fun i => ∑ j, c j * A i j) := by
  simp only [avg, div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem center (w x : Fin r → F) (c : F) (hw : (∑ i, w i) ≠ 0) :
    (∑ i, w i * (x i - c)) = (∑ i, w i) * (avg w x - c) := by
  simp only [avg, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  field_simp

end OMA.P_mo_385298

open OMA.P_mo_385298

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_385298.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    intro F K
    let := fieldOf K
    let := orderOf K
    let := orderedOf K
    have hs {d : Nat} (f : Fin d → F) : fsum K f = ∑ i, f i := by
      induction d with
      | zero => simp [fsum]; rfl
      | succ d ih => rw [fsum, Fin.sum_univ_castSucc]; exact congrArg (· + f (Fin.last d)) (ih _)
    have hd {d : Nat} (u v : Fin d → F) : fdot K u v = ∑ j, u j * v j := hs _
    have hl (a b : F) : fle K a b ↔ a ≤ b := or_comm
    have hv (a b : F) (h : b ≠ 0) : fdiv K a b = a / b := by
      rw [div_eq_mul_inv]
      have hK : b * K.inv b = 1 := K.mul_inv h
      have hF : b * b⁻¹ = 1 := mul_inv_cancel₀ h
      change a * K.inv b = a * b⁻¹
      exact congrArg (fun z => a * z) (mul_left_cancel₀ h (hK.trans hF.symm))
    have hm {r n : Nat} (A : Fin r → Fin n → F) (w : Fin r → F)
        (hw : (∑ i, w i) ≠ 0) (j : Fin n) : algMoment K A w j = avg w (fun i => A i j) := by
      simp only [algMoment, hs]; exact hv _ _ hw
  · intro r n A
    have scale (w : Fin r → F) (l : F) (hl : l ≠ 0) (hw : fsum K w ≠ K.zero) :
        algMoment K A (fun i => K.mul l (w i)) = algMoment K A w := by
      rw [hs] at hw
      funext j
      have hx : (∑ i, l * w i) ≠ 0 := by rw [← Finset.mul_sum]; exact mul_ne_zero hl hw
      exact (hm _ _ hx _).trans ((avg_scale _ _ _ hl).trans (hm _ _ hw _).symm)
    have ep (E : ExpData K) : E.exp 0 = 1 := by
      have he : E.exp 0 ≠ 0 := ne_of_gt (show 0 < E.exp 0 from E.exp_pos _)
      have h : E.exp 0 = E.exp 0 * E.exp 0 := by
        have h := E.exp_add K.zero K.zero
        rw [K.zero_add] at h
        exact h
      exact mul_left_cancel₀ he (h.symm.trans (mul_one _).symm)
    have es (E : ExpData K) (x : F) (p : Nat) : fpow K (E.exp x) p = E.exp (fscale K p x) := by
      induction p with
      | zero => exact (ep E).symm
      | succ p ih => rw [fpow, fscale, E.exp_add, ih]
    have ds (p : Nat) (u v : Fin n → F) :
        fdot K (fun j => fscale K p (u j)) v = fscale K p (fdot K u v) := by
      induction p with
      | zero =>
        simp only [hd, fscale]
        change (∑ j : Fin n, 0 * v j) = 0
        simp
      | succ p ih =>
        simp only [hd] at ih ⊢
        change (∑ j, (fscale K p (u j) + u j) * v j) = fscale K p (∑ j, u j * v j) + ∑ j, u j * v j
        simp only [add_mul, Finset.sum_add_distrib, ih]
    refine ⟨?_, ?_, ?_, scale, ?_⟩
    · intro w s
      unfold sympMoment
      congr 1
      funext i
      change (if s i then -w i else w i) * (if s i then -w i else w i) = w i * w i
      split <;> simp
    · intro E p u
      unfold powMoment
      congr 1
      funext i
      exact (es E _ _).trans (congrArg E.exp (ds p u (A i)).symm)
    · intro E u
      unfold sympMoment
      congr 1
      funext i
      have h := ds 2 u (A i)
      simp only [fscale, K.zero_add] at h
      exact (E.exp_add _ _).symm.trans (congrArg E.exp h.symm)
    · intro w l h hw
      change algMoment K A (fun i => (l * w i) * (l * w i)) = algMoment K A (fun i => w i * w i)
      have hmul : (fun i => (l * w i) * (l * w i)) = fun i => (l * l) * (w i * w i) := by
        funext i; ring
      rw [hmul]
      exact scale (fun i => w i * w i) (l * l) (mul_ne_zero h h) hw
  · intro r n A w c m M hw hp ha hb
    simp only [hl, hs, hd] at hw hp ha hb ⊢
    have hp' : 0 < ∑ i, w i := hp
    simp only [hm A w hp'.ne', avg_dot]
    let x : Fin r → F := fun i => ∑ j, c j * A i j
    have hlow : 0 ≤ ∑ i, w i * (x i - m) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sub_nonneg.mpr (ha i))
    rw [center w x m hp'.ne'] at hlow
    have hh (i : Fin r) : 0 ≤ w i * (x i - M) * (-1) := by
      rw [mul_neg_one, ← mul_neg, neg_sub]; exact mul_nonneg (hw i) (sub_nonneg.mpr (hb i))
    have hhigh := Finset.sum_nonneg (s := Finset.univ) fun i _ => hh i
    rw [← Finset.sum_mul, center w x M hp'.ne', mul_assoc] at hhigh
    refine ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_right hlow hp'), ?_, ?_⟩
    · simpa only [mul_neg_one, ← mul_neg, neg_sub, sub_nonneg] using nonneg_of_mul_nonneg_right hhigh hp'
    · have he := Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) (fun i _ => hh i)
      rw [← Finset.sum_mul, center w x M hp'.ne'] at he
      simp only [mul_eq_zero, hp'.ne', false_or, neg_eq_zero, one_ne_zero, or_false, sub_eq_zero,
        Finset.mem_univ, true_implies] at he
      exact he.trans ⟨fun h i hi => (h i).resolve_right (ne_of_lt hi),
        fun h i => (eq_or_lt_of_le (hb i)).elim Or.inr (fun hi => Or.inl (h i hi))⟩
  · intro E r n A u v hr
    let d : Fin n → F := fun j => v j - u j
    let x : Fin r → F := fun i => ∑ j, d j * A i j
    let a := torusWeights K E A u
    let b := torusWeights K E A v
    let c := avg a x
    have ex (i : Fin r) : b i = E.exp (x i) * a i := by
      have h : x i + fdot K u (A i) = fdot K v (A i) := by
        simp only [x, d, hd, sub_mul, Finset.sum_sub_distrib, sub_add_cancel]
      exact (congrArg E.exp h.symm).trans (E.exp_add _ _)
    have ha (i) : 0 < a i := E.exp_pos _
    have pa : 0 < ∑ i, a i := Finset.sum_pos (fun i _ => ha i) ⟨⟨0, hr⟩, Finset.mem_univ _⟩
    have pb : 0 < ∑ i, b i := Finset.sum_pos (fun i _ => E.exp_pos _) ⟨⟨0, hr⟩, Finset.mem_univ _⟩
    have hc : (∑ i, a i * (x i - c)) = 0 := by rw [center _ _ _ pa.ne', sub_self, mul_zero]
    have ident : (∑ i, a i * ((E.exp (x i) - E.exp c) * (x i - c))) =
        (∑ i, b i) * (avg b x - c) := by
      rw [← center _ _ _ pb.ne']
      calc
        _ = ∑ i, (b i * (x i - c) - E.exp c * (a i * (x i - c))) :=
          Finset.sum_congr rfl fun i _ => by rw [ex]; ring
        _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hc, mul_zero, sub_zero]
    have pos (i : Fin r) (h : x i ≠ c) : 0 < a i * ((E.exp (x i) - E.exp c) * (x i - c)) := by
      apply mul_pos (ha i)
      rcases lt_or_gt_of_ne h with h | h
      · exact mul_pos_of_neg_of_neg (sub_neg.mpr (E.exp_strictMono h)) (sub_neg.mpr h)
      · exact mul_pos (sub_pos.mpr (E.exp_strictMono h)) (sub_pos.mpr h)
    have nn (i : Fin r) : 0 ≤ a i * ((E.exp (x i) - E.exp c) * (x i - c)) := by
      by_cases h : x i = c
      · simp [h]
      · exact (pos i h).le
    have dotw (w : Fin r → F) (hw : (∑ i, w i) ≠ 0) :
        (∑ j, d j * algMoment K A w j) = avg w x := by simp only [hm A w hw, avg_dot, x]
    refine ⟨?_, ?_⟩
    · change fle K K.zero (fdot K d (fun j => (algMoment K A b j - algMoment K A a j : F)))
      rw [hl, hd]
      simp only [mul_sub, Finset.sum_sub_distrib, dotw b pb.ne', dotw a pa.ne']
      exact nonneg_of_mul_nonneg_right (ident ▸ Finset.sum_nonneg fun i _ => nn i) pb
    · change algMoment K A b = algMoment K A a ↔ ∀ i k, fdot K d (A i) = fdot K d (A k)
      simp only [hd]
      constructor
      · intro h
        have hz : avg b x - c = 0 := by
          rw [← dotw b pb.ne', h, dotw a pa.ne']
          exact sub_self _
        rw [hz, mul_zero] at ident
        have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => nn i)).mp ident
        have eqc (i) : x i = c := by by_contra h; exact (pos i h).ne' (hzero i (Finset.mem_univ i))
        exact fun i k => (eqc i).trans (eqc k).symm
      · intro h
        let k : Fin r := ⟨0, hr⟩
        have he : b = fun i => E.exp (x k) * a i := funext fun i => by
          have hi : x i = x k := h i k
          rw [ex, hi]
        funext j
        rw [hm A b pb.ne', hm A a pa.ne', he, avg_scale a _ _ (ne_of_gt (show 0 < E.exp (x k) from E.exp_pos _))]
  · let j : Fin 1 := 0
    have calcP (t : F) (h : 1 + t ≠ 0) : algMoment K (p1Config K) (p1Point K t) j = t / (1 + t) := by
      unfold algMoment
      rw [hs, hs, Fin.sum_univ_two, Fin.sum_univ_two]
      change fdiv K (1 * 0 + t * 1) (1 + t) = _
      simp only [mul_zero, mul_one, zero_add, hv _ _ h]
    have sy (t : F) : sympMoment K (p1Config K) (p1Point K t) j =
        algMoment K (p1Config K) (p1Point K (t * t)) j := by
      unfold sympMoment
      congr 1
      funext i
      fin_cases i
      · change (1 : F) * 1 = 1; exact one_mul _
      · rfl
    change (algMoment K (p1Config K) (p1Point K (1 + 1)) j ≠
        sympMoment K (p1Config K) (p1Point K (1 + 1)) j) ∧ _ ∧ _ ∧ _
    refine ⟨?_, sy, ?_, ?_⟩
    · rw [sy, calcP _ (by positivity), calcP _ (by positivity)]
      norm_num
    · intro y hy h1
      change 0 < y at hy
      change y < 1 at h1
      have h : 0 < 1 - y := sub_pos.mpr h1
      change algMoment K (p1Config K) (p1Point K (fdiv K y (1 - y))) j = y
      rw [hv _ _ h.ne', calcP _ (by positivity)]
      field_simp; ring
    · intro t ht
      change 0 < t at ht
      have h : 0 < 1 + t := by positivity
      let y := algMoment K (p1Config K) (p1Point K t) j
      change 0 < y ∧ y < 1 ∧ fdiv K y (1 - y) = t
      rw [show y = t / (1 + t) from calcP t h.ne']
      have hh : t / (1 + t) < 1 := (div_lt_iff₀ h).mpr (by linarith)
      refine ⟨div_pos ht h, hh, ?_⟩
      rw [hv _ _ (sub_pos.mpr hh).ne']
      field_simp; ring
