import OMAStatements.S_oeis_a243366
import Mathlib

namespace OMA.Aux243366
open OMA.S_oeis_a243366

abbrev ptn : List Bool := [true, false, true, true, false, true]

def occurrences_nil : occurrences [] = 0 := by decide

def occurrences_cons (b : Bool) (w : List Bool) :
    occurrences (b :: w) = (if (b :: w).take 6 = ptn then 1 else 0) +
      occurrences w := by
  by_cases h : 5 ≤ w.length
  · simp only [occurrences, List.length_cons, Finset.card_filter]
    rw [show w.length + 1 - 5 = w.length - 5 + 1 by omega, Finset.sum_range_succ']
    simp [add_comm]
  · have hshort : (b :: w).take 6 ≠ ptn := by
      intro he
      have := congrArg List.length he
      simp [ptn] at this
      omega
    rw [if_neg hshort]
    simp [occurrences, show w.length - 5 = 0 by omega,
      show w.length + 1 - 5 = 0 by omega]

def blocked_start (w b : List Bool) :
    (w ++ false :: false :: b).take 6 = ptn ↔ w.take 6 = ptn := by
  rcases w with _ | ⟨a, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, t⟩⟩⟩⟩⟩⟩
  all_goals simp [List.take]

def terminal_start (w : List Bool) :
    (w ++ [false]).take 6 = ptn ↔ w.take 6 = ptn := by
  rcases w with _ | ⟨a, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, t⟩⟩⟩⟩⟩⟩
  all_goals simp [List.take]

def occurrences_blocked (w b : List Bool) :
    occurrences (w ++ false :: false :: b) = occurrences w + occurrences b := by
  induction w with
  | nil => simp [occurrences_cons, occurrences_nil, List.take]
  | cons x w ih =>
    rw [List.cons_append, occurrences_cons, ih, occurrences_cons x w]
    have eqv := blocked_start (x :: w) b
    simp only [List.cons_append] at eqv
    simp only [eqv, add_assoc]

def occurrences_terminal (w : List Bool) :
    occurrences (w ++ [false]) = occurrences w := by
  induction w with
  | nil => decide
  | cons x w ih =>
    rw [List.cons_append, occurrences_cons, occurrences_cons x w, ih]
    have eqv := terminal_start (x :: w)
    simp only [List.cons_append] at eqv
    simp only [eqv]

def occurrences_nest_cons (a b : List Bool) :
    occurrences (true :: true :: (a ++ false :: false :: b)) =
      occurrences (true :: (a ++ [false])) + occurrences b := by
  rw [occurrences_cons]
  have h : (true :: true :: (a ++ false :: false :: b)).take 6 ≠ ptn := by
    simp [List.take]
  simp only [h, if_false, zero_add]
  change occurrences ((true :: a) ++ false :: false :: b) =
    occurrences ((true :: a) ++ [false]) + occurrences b
  rw [occurrences_blocked, occurrences_terminal]

def occurrences_leaf_cons (b : List Bool) :
    occurrences (true :: false :: b) =
      (if b.take 4 = [true,true,false,true] then 1 else 0) + occurrences b := by
  rw [occurrences_cons, occurrences_cons]
  simp [List.take]

def dyckCode : BinaryTree Unit → List Bool
  | .nil => []
  | .node _ l r => true :: (dyckCode l ++ false :: dyckCode r)

def goodRoot : BinaryTree Unit → Bool
  | .node _ .nil (.node _ _ _) => true
  | _ => false

def goodFirstChild : BinaryTree Unit → Bool
  | .nil => false
  | .node _ l _ => goodRoot l

def treeCount : BinaryTree Unit → ℕ
  | .nil => 0
  | .node _ l r => treeCount l + treeCount r +
      (if l = .nil ∧ goodFirstChild r = true then 1 else 0)

def head_good_iff (t : BinaryTree Unit) :
    (dyckCode t).take 4 = [true,true,false,true] ↔ goodFirstChild t = true := by
  rcases t with _ | ⟨_, (_ | ⟨_, (_ | ⟨_, _, _⟩), (_ | ⟨_, _, _⟩)⟩), _⟩
  all_goals simp [dyckCode, goodFirstChild, goodRoot, List.take]

def code_ends (t : BinaryTree Unit) (ht : t ≠ .nil) :
    ∃ a, dyckCode t = true :: (a ++ [false]) := by
  induction t with
  | nil => exact (ht rfl).elim
  | node x l r il ir =>
    by_cases h : r = .nil
    · subst r; exact ⟨dyckCode l, rfl⟩
    · obtain ⟨a, ha⟩ := ir h
      exact ⟨dyckCode l ++ false :: true :: a, by simp [dyckCode, ha]⟩

def occurrences_code (t : BinaryTree Unit) :
    occurrences (dyckCode t) = treeCount t := by
  induction t with
  | nil => decide
  | node x l r il ir =>
    by_cases h : l = .nil
    · subst l
      change occurrences (true :: false :: dyckCode r) = _
      rw [occurrences_leaf_cons]
      simp [head_good_iff, ir, treeCount, add_comm]
    · obtain ⟨a, ha⟩ := code_ends l h
      rw [dyckCode, ha, List.cons_append, List.append_assoc]
      simp only [List.singleton_append]
      rw [occurrences_nest_cons, ← ha, il, ir]
      simp [treeCount, h]


def step (b : Bool) : DyckStep := if b then .U else .D
def bit : DyckStep → Bool
  | .U => true
  | .D => false

def bit_step (b : Bool) : bit (step b) = b := by cases b <;> rfl
def step_bit (s : DyckStep) : step (bit s) = s := by cases s <;> rfl

def list_bit_step (w : List Bool) : (w.map step).map bit = w := by
  induction w <;> simp_all [bit_step]
def list_step_bit (w : List DyckStep) : (w.map bit).map step = w := by
  induction w <;> simp_all [step_bit]

def height_counts (w : List Bool) :
    height w = ((w.map step).count DyckStep.U : ℤ) - (w.map step).count DyckStep.D := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b <;> simp [height, step] at ih ⊢ <;> omega

def makeDyck (w : List Bool) (he : height w = 0) (hp : ∀ i, 0 ≤ height (w.take i)) :
    DyckWord where
  toList := w.map step
  count_U_eq_count_D := by rw [height_counts] at he; omega
  count_D_le_count_U i := by
    have h := hp i
    rw [height_counts] at h
    simp only [← List.map_take]
    omega

def word_from_tree (t : BinaryTree Unit) :
    (DyckWord.ofTree t).toList.map bit = dyckCode t := by
  induction t with
  | nil => rfl
  | node x l r il ir =>
    change ([DyckStep.U] ++ (DyckWord.ofTree l).toList ++ [DyckStep.D] ++
      (DyckWord.ofTree r).toList).map bit = _
    simp [dyckCode, bit, il, ir]

def word_to_tree (p : DyckWord) :
    dyckCode p.toTree = p.toList.map bit := by
  rw [← word_from_tree, DyckWord.ofTree_toTree]

def word_length (t : BinaryTree Unit) : (dyckCode t).length = 2*t.numNodes := by
  rw [← word_from_tree, List.length_map, ← DyckWord.two_mul_semilength_eq_length]
  simp [← DyckWord.numNodes_toTree, DyckWord.toTree_ofTree]

def height_bit (w : List DyckStep) :
    height (w.map bit) = (w.count DyckStep.U : ℤ) - w.count DyckStep.D := by
  rw [height_counts, list_step_bit]

def code_height (t : BinaryTree Unit) : height (dyckCode t) = 0 := by
  rw [← word_from_tree, height_bit, (DyckWord.ofTree t).count_U_eq_count_D]; omega

def code_prefix_height (t : BinaryTree Unit) (i : ℕ) : 0 ≤ height ((dyckCode t).take i) := by
  rw [← word_from_tree, ← List.map_take, height_bit]
  have := (DyckWord.ofTree t).count_D_le_count_U i
  omega

def indexWord {n : ℕ} (w : List Bool) (hw : w.length = n) (i : Fin n) : Bool :=
  w[i.val]'(by omega)

def ofFn_indexWord {n} (w : List Bool) (hw : w.length = n) :
    List.ofFn (indexWord w hw) = w := by
  subst n; exact List.ofFn_getElem

abbrev wordCondition {n} (k : ℕ) (w : Fin (2*n) → Bool) : Prop :=
  height (List.ofFn w) = 0 ∧ (∀ i : ℕ, 0 ≤ height ((List.ofFn w).take i)) ∧
    occurrences (List.ofFn w) = k

def asTree {n k : ℕ} (w : {w : Fin (2*n) → Bool // wordCondition k w}) :
    BinaryTree Unit := (makeDyck (List.ofFn w.val) w.property.1 w.property.2.1).toTree

def asTree_code {n k : ℕ} (w : {w : Fin (2*n) → Bool // wordCondition k w}) :
    dyckCode (asTree w) = List.ofFn w.val := by
  rw [asTree, word_to_tree]; exact list_bit_step _

def asTree_size {n k : ℕ} (w : {w : Fin (2*n) → Bool // wordCondition k w}) :
    (asTree w).numNodes = n := by
  have h := word_length (asTree w)
  rw [asTree_code, List.length_ofFn] at h
  omega

def asTree_count {n k : ℕ} (w : {w : Fin (2*n) → Bool // wordCondition k w}) :
    treeCount (asTree w) = k := by
  rw [← occurrences_code, asTree_code]
  exact w.property.2.2

def asIndexed {n k : ℕ} (t : BinaryTree Unit) (hl : t.numNodes = n) (hc : treeCount t = k) :
    {w : Fin (2*n) → Bool // wordCondition k w} := by
  have h : (dyckCode t).length = 2*n := by rw [word_length, hl]
  refine ⟨indexWord (dyckCode t) h, ?_⟩
  unfold wordCondition
  rw [ofFn_indexWord]
  exact ⟨code_height t, code_prefix_height t, (occurrences_code t).trans hc⟩

def asIndexed_code {n k : ℕ} (t : BinaryTree Unit) (hl : t.numNodes = n) (hc : treeCount t = k) :
    List.ofFn (asIndexed t hl hc).val = dyckCode t := by
  unfold asIndexed
  exact ofFn_indexWord (dyckCode t) (by rw [word_length, hl])

def code_injective : Function.Injective dyckCode := by
  intro s t h
  have h' := congrArg (List.map step) h
  rw [← word_from_tree, ← word_from_tree, list_step_bit, list_step_bit] at h'
  have h'' : DyckWord.ofTree s = DyckWord.ofTree t := DyckWord.ext h'
  simpa only [DyckWord.toTree_ofTree] using congrArg DyckWord.toTree h''

def T_eq_tree_count (n k : ℕ) :
    T n k = ((BinaryTree.treesOfNumNodesEq n).filter (fun t => treeCount t = k)).card := by
  classical
  rw [← Fintype.card_coe]
  unfold T
  apply Fintype.card_congr
  let eqv : {w : Fin (2*n) → Bool // wordCondition k w} ≃
      ↥((BinaryTree.treesOfNumNodesEq n).filter (fun t => treeCount t = k)) :=
    { toFun := fun w => ⟨asTree w, Finset.mem_filter.mpr
        ⟨BinaryTree.mem_treesOfNumNodesEq.mpr (asTree_size w), asTree_count w⟩⟩
      invFun := fun t => asIndexed t.val
        (BinaryTree.mem_treesOfNumNodesEq.mp (Finset.mem_filter.mp t.property).1)
        (Finset.mem_filter.mp t.property).2
      left_inv := by
        intro w
        apply Subtype.ext
        apply List.ofFn_injective
        apply (asIndexed_code _ _ _).trans (asTree_code w)
      right_inv := by
        intro t
        apply Subtype.ext
        apply code_injective
        rw [asTree_code]
        exact asIndexed_code _ _ _ }
  exact eqv


open BinaryTree PowerSeries

variable {R : Type*} [CommRing R]

def treeSeries (f : BinaryTree Unit → R) : PowerSeries R :=
  PowerSeries.mk (fun n => ∑ t ∈ treesOfNumNodesEq n, f t)

def graft (f g : BinaryTree Unit → R) : BinaryTree Unit → R
  | .nil => 0
  | .node _ l r => f l * g r

def singletonTree (t : BinaryTree Unit) : R := if t = .nil then 1 else 0

def series_singleton : treeSeries (singletonTree (R := R)) = 1 := by
  ext n
  cases n with
  | zero => simp [treeSeries, singletonTree]
  | succ n => simp [treeSeries, singletonTree, Finset.sum_ite_eq', BinaryTree.numNodes]

def series_add (f g : BinaryTree Unit → R) :
    treeSeries (fun t => f t + g t) = treeSeries f + treeSeries g := by
  ext; simp [treeSeries, Finset.sum_add_distrib]

def series_sub (f g : BinaryTree Unit → R) :
    treeSeries (fun t => f t - g t) = treeSeries f - treeSeries g := by
  ext; simp [treeSeries, Finset.sum_sub_distrib]

def series_scale (a : R) (f : BinaryTree Unit → R) :
    treeSeries (fun t => a * f t) = PowerSeries.C a * treeSeries f := by
  ext; simp [treeSeries, Finset.mul_sum, PowerSeries.coeff_C_mul]

def series_graft (f g : BinaryTree Unit → R) :
    treeSeries (graft f g) = PowerSeries.X * (treeSeries f * treeSeries g) := by
  ext n
  cases n with
  | zero => simp [treeSeries, graft]
  | succ n =>
    rw [← pow_one (PowerSeries.X : PowerSeries R),
      PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_mul]
    simp only [treeSeries, PowerSeries.coeff_mk]
    rw [treesOfNumNodesEq_succ, Finset.sum_biUnion]
    · apply Finset.sum_congr rfl
      rintro ⟨i,j⟩ hij
      simp [pairwiseNode, graft, Finset.sum_product, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm
    · simp_rw [Set.PairwiseDisjoint, Set.Pairwise, Finset.disjoint_left]
      aesop

def weight (u : R) (t : BinaryTree Unit) : R := u ^ treeCount t
def rootWeight (u : R) (t : BinaryTree Unit) : R := if goodRoot t then weight u t else 0
def firstWeight (u : R) (t : BinaryTree Unit) : R := if goodFirstChild t then weight u t else 0

def series_all (u : R) :
    treeSeries (weight u) = 1 + PowerSeries.X * (treeSeries (weight u) * treeSeries (weight u)) +
      PowerSeries.C (u-1) * (PowerSeries.X * treeSeries (firstWeight u)) := by
  let z := singletonTree (R := R)
  let f := weight u
  let h := firstWeight u
  have hw : f = fun t => (z t + graft f f t) + (u-1) * graft z h t := by
    funext t
    cases t with
    | nil => simp [z, f, graft, singletonTree, weight, treeCount]
    | node x l r =>
      by_cases hl : l = .nil <;> by_cases hr : goodFirstChild r = true <;>
        simp [z, f, h, graft, singletonTree, firstWeight, weight, treeCount, hl, hr,
          pow_add, pow_succ] <;> ring
  change treeSeries f = _
  rw [hw, series_add, series_add, series_scale, series_graft, series_graft, series_singleton]
  simp [f, h]

def goodRoot_node (x : Unit) (l r : BinaryTree Unit) :
    goodRoot (.node x l r) = true ↔ l = .nil ∧ r ≠ .nil := by
  cases l <;> cases r <;> simp [goodRoot]

def series_root (u : R) :
    treeSeries (rootWeight u) = PowerSeries.X * (treeSeries (weight u) - 1) +
      PowerSeries.C (u-1) * (PowerSeries.X * treeSeries (firstWeight u)) := by
  let z := singletonTree (R := R)
  let f := weight u
  let h := firstWeight u
  have hw : rootWeight u = fun t => graft z (fun r => f r - z r) t + (u-1) * graft z h t := by
    funext t
    cases t with
    | nil => simp [rootWeight, goodRoot, graft]
    | node x l r =>
      by_cases hl : l = .nil <;> by_cases hnil : r = .nil <;> by_cases hr : goodFirstChild r = true <;>
        simp_all [z, f, h, graft, singletonTree, rootWeight, firstWeight, weight, goodRoot_node,
          goodFirstChild, treeCount, pow_add, pow_succ] <;> ring
  rw [hw, series_add, series_graft, series_scale, series_graft, series_sub, series_singleton]
  simp [f, h]

def series_first (u : R) :
    treeSeries (firstWeight u) =
      PowerSeries.X * (treeSeries (rootWeight u) * treeSeries (weight u)) := by
  suffices hw : firstWeight u = graft (rootWeight u) (weight u) by
    rw [hw, series_graft]
  funext t
  cases t with
  | nil => simp [firstWeight, goodFirstChild, graft]
  | node x l r =>
    by_cases hl : goodRoot l = true
    · have hnil : l ≠ .nil := by rintro rfl; simp [goodRoot] at hl
      simp [firstWeight, goodFirstChild, rootWeight, weight, graft, hl, hnil, treeCount, pow_add]
    · simp [firstWeight, goodFirstChild, rootWeight, graft, hl]

def series_cubic (u : R) :
    let F := treeSeries (weight u)
    let z := (PowerSeries.X : PowerSeries R)
    (1-PowerSeries.C u)*z^2*F*(z*F^2-z*F-F+z+1)+z*F^2-F+1 = 0 := by
  let F := treeSeries (weight u)
  let z := (PowerSeries.X : PowerSeries R)
  let G := treeSeries (rootWeight u)
  let H := treeSeries (firstWeight u)
  let v := PowerSeries.C (u-1)
  have e1 : F = 1+z*(F*F)+v*(z*H) := series_all u
  have e2 : G = z*(F-1)+v*(z*H) := series_root u
  have e3 : H = z*(G*F) := series_first u
  have e4 : G = F-1-z*F^2+z*(F-1) := by linear_combination e2 - e1
  rw [e3, e4] at e1
  change (1-PowerSeries.C u)*z^2*F*(z*F^2-z*F-F+z+1)+z*F^2-F+1 = 0
  have hv : 1-PowerSeries.C u = -v := by simp [v]
  rw [hv]
  linear_combination -e1

end OMA.Aux243366

namespace OMA.Aux243366

def growthPolynomial (d : ℝ) : ℝ :=
  d^8 - 2*d^7 - 10*d^6 + 12*d^5 - 5*d^4 - 2*d^3 - 5*d^2 - 8*d - 3

end OMA.Aux243366

namespace OMA.Aux243366

open Filter Topology PowerSeries

noncomputable def binCoeff (s : ℝ) (n : ℕ) : ℝ :=
  (∏ j ∈ Finset.range n, (s + j)) / (n.factorial : ℝ)

def binCoeff_limit (s : ℝ) (hs : ∀ m : ℕ, s ≠ -m) :
    Tendsto (fun n : ℕ => binCoeff s n / (n : ℝ)^(s-1)) atTop (𝓝 ((Real.Gamma s)⁻¹)) := by
  have hl := (tendsto_natCast_div_add_atTop s).mul
    ((Real.GammaSeq_tendsto_Gamma s).inv₀ (Real.Gamma_ne_zero hs))
  rw [one_mul] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  have hs' : s + n ≠ 0 := by have := hs n; intro h; apply this; linarith
  have hp' : (∏ j ∈ Finset.range n, (s + j)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj h; have := hs j; apply this; linarith
  rw [Real.GammaSeq, binCoeff, Finset.prod_range_succ, Real.rpow_sub hp, Real.rpow_one]
  have hsn : (n : ℝ) + s ≠ 0 := by rwa [add_comm]
  have hpow : (n : ℝ)^s ≠ 0 := (Real.rpow_pos_of_pos hp _).ne'
  have hfact : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  ring

def signed_choose (s : ℝ) (n : ℕ) :
    (-1 : ℝ)^n * Ring.choose (-s) n = binCoeff s n := by
  rw [Ring.choose_eq_smul, Polynomial.descPochhammer_smeval_eq_ascPochhammer,
    Polynomial.ascPochhammer_smeval_eq_eval, ← descPochhammer_eval_eq_ascPochhammer,
    descPochhammer_eval_eq_prod_range]
  simp only [smul_eq_mul, binCoeff]
  have h : ∏ j ∈ Finset.range n, (-s - j : ℝ) =
      (-1 : ℝ)^n * ∏ j ∈ Finset.range n, (s + j : ℝ) := by
    simp_rw [show ∀ j : ℕ, -s - (j : ℝ) = (-1)*(s+j) by intro; ring,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  rw [h]
  have hone : (-1:ℝ)^n * (-1)^n = 1 := by rw [← mul_pow]; norm_num
  field_simp
  linear_combination (∏ j ∈ Finset.range n, (s+j)) * hone

def binomial_transfer (s : ℝ) (hs : ∀ m : ℕ, s ≠ -m) :
    Tendsto (fun n : ℕ => PowerSeries.coeff n
      (PowerSeries.rescale (-1 : ℝ) (PowerSeries.binomialSeries ℝ (-s))) /
      (n : ℝ)^(s-1)) atTop (𝓝 ((Real.Gamma s)⁻¹)) := by
  simpa only [PowerSeries.coeff_rescale, PowerSeries.binomialSeries_coeff, smul_eq_mul,
    mul_one, signed_choose] using binCoeff_limit s hs


def ratio_bound (p : ℝ) (i j : ℕ) :
    (((i:ℝ)+1)/((i:ℝ)+j+1))^p ≤ ((j:ℝ)+1)^|p| := by
  have hi : 0 < (i:ℝ)+1 := by positivity
  have hij : 0 < (i:ℝ)+j+1 := by positivity
  by_cases hp : 0 ≤ p
  · exact (Real.rpow_le_one (by positivity) ((div_le_one hij).mpr (by linarith)) hp).trans
      (Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) j]) (abs_nonneg _))
  · rw [abs_of_neg (lt_of_not_ge hp)]
    have h : (((i:ℝ)+j+1)/((i:ℝ)+1))^(-p) = (((i:ℝ)+1)/((i:ℝ)+j+1))^p := by
      rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
    rw [← h]
    apply Real.rpow_le_rpow (by positivity) _ (by linarith)
    apply (div_le_iff₀ hi).mpr
    nlinarith [mul_nonneg (Nat.cast_nonneg i : 0 ≤ (i:ℝ)) (Nat.cast_nonneg j : 0 ≤ (j:ℝ))]

def shift_scale (p q : ℝ) (i j : ℕ) :
    q / ((i:ℝ)+j+1)^p =
      (q/((i:ℝ)+1)^p) * (((i:ℝ)+1)/((i:ℝ)+j+1))^p := by
  rw [Real.div_rpow (by positivity) (by positivity)]
  have hs : ((i:ℝ)+1)^p ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  field_simp

def shift_ratio_limit (p : ℝ) (j : ℕ) :
    Tendsto (fun i : ℕ => (((i:ℝ)+1)/((i:ℝ)+j+1))^p) atTop (𝓝 1) := by
  have h := (tendsto_add_atTop_iff_nat 1).mpr (tendsto_natCast_div_add_atTop (j:ℝ))
  have h' : Tendsto (fun i : ℕ => ((i:ℝ)+1)/((i:ℝ)+j+1)) atTop (𝓝 1) := by
    apply h.congr
    intro i
    simp [add_right_comm]
  simpa using h'.rpow_const (p := p) (Or.inl (by norm_num : (1:ℝ) ≠ 0))

def convolution_transfer (p L : ℝ) (a b : ℕ → ℝ)
    (ha : Summable (fun j : ℕ => |a j| * ((j:ℝ)+1)^|p|))
    (hb : Tendsto (fun i : ℕ => b i / ((i:ℝ)+1)^p) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => (∑ j ∈ Finset.range (n+1), a j * b (n-j)) / ((n:ℝ)+1)^p)
      atTop (𝓝 ((∑' j, a j)*L)) := by
  let f (n j : ℕ) := if j ≤ n then a j * b (n-j) / ((n:ℝ)+1)^p else 0
  have hpt (j : ℕ) : Tendsto (fun n => f n j) atTop (𝓝 (a j * L)) := by
    apply (tendsto_add_atTop_iff_nat j).mp
    have h := (tendsto_const_nhds (x := a j)).mul (hb.mul (shift_ratio_limit p j))
    rw [mul_one] at h
    apply h.congr
    intro i
    simp only [f, Nat.le_add_left, if_true, Nat.add_sub_cancel, Nat.cast_add]
    rw [← shift_scale]
    ring
  obtain ⟨M, hM⟩ := (isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto _ hb))
  have hb' (i : ℕ) : |b i / ((i:ℝ)+1)^p| ≤ M :=
    hM _ ⟨i, rfl⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hb' 0)
  have hbound (n j : ℕ) : ‖f n j‖ ≤ (|a j| * ((j:ℝ)+1)^|p|) * M := by
    by_cases hj : j ≤ n
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
      simp only [f, Nat.le_add_right, if_true, Nat.add_sub_cancel_left, Nat.cast_add,
        Real.norm_eq_abs]
      rw [add_comm (j:ℝ), mul_div_assoc, shift_scale, abs_mul, abs_mul,
        abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)]
      calc
        _ ≤ |a j| * (M * ((j:ℝ)+1)^|p|) := by gcongr; exacts [hb' i, ratio_bound p i j]
        _ = _ := by ring
    · simp [f, hj, mul_nonneg (by positivity : 0 ≤ |a j| * ((j:ℝ)+1)^|p|) hM0]
  have hh := tendsto_tsum_of_dominated_convergence (ha.mul_right M) hpt
    (Filter.Eventually.of_forall hbound)
  rw [tsum_mul_right] at hh
  apply hh.congr
  intro n
  change (∑' j, f n j) = _
  rw [tsum_eq_sum (s := Finset.range (n+1)) (by intro j hj; simp_all [f])]
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl (fun j hj => if_pos (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))


def weighted_summable {a : ℕ → ℝ} {r : ℝ} (hr : 1 < r)
    (ha : Summable (fun n => |a n| * r^n)) (p : ℝ) :
    Summable (fun n : ℕ => |a n| * ((n:ℝ)+1)^|p|) := by
  obtain ⟨k, hk⟩ := exists_nat_ge |p|
  have hlim := ((tendsto_add_atTop_iff_nat 1).mpr (tendsto_pow_const_div_const_pow_of_one_lt k hr)).mul_const r
  rw [zero_mul] at hlim
  have hlt := hlim.eventually_lt_const zero_lt_one
  apply ha.of_norm_bounded_eventually
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hlt] with n hn
  simp only [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [abs_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ (n:ℝ)+1) _)]
  have hn' : ((n:ℝ)+1)^k / r^n < 1 := by
    simp only [Nat.cast_add_one, pow_succ r] at hn
    calc
      _ = ((n:ℝ)+1)^k / (r^n*r) * r := by field_simp [(show r ≠ 0 by linarith)]
      _ < 1 := hn
  have he := (div_lt_one (pow_pos (lt_trans zero_lt_one hr) n)).mp hn'
  calc
    _ ≤ ((n:ℝ)+1)^(k:ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) hk
    _ ≤ _ := by simpa using he.le

def one_shift_normalize (p : ℝ) :
    Tendsto (fun n : ℕ => ((n:ℝ)/((n:ℝ)+1))^p) atTop (𝓝 1) := by
  simpa using (tendsto_natCast_div_add_atTop (1 : ℝ)).rpow_const
    (p := p) (Or.inl (by norm_num : (1:ℝ) ≠ 0))

def shift_normalized {b : ℕ → ℝ} {p L : ℝ} :
    Tendsto (fun n : ℕ => b n/(n:ℝ)^p) atTop (𝓝 L) ↔
    Tendsto (fun n : ℕ => b n/((n:ℝ)+1)^p) atTop (𝓝 L) := by
  have ff : ∀ᶠ n : ℕ in atTop, b n/((n:ℝ)+1)^p =
      b n/(n:ℝ)^p * ((n:ℝ)/((n:ℝ)+1))^p := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hp : (0:ℝ) < n := by exact_mod_cast hn
    rw [Real.div_rpow hp.le (by positivity)]
    field_simp [(Real.rpow_pos_of_pos hp p).ne']
  constructor
  · intro h
    apply (tendsto_congr' ff).mpr
    simpa using h.mul (one_shift_normalize p)
  · intro h
    have hh := h.div (one_shift_normalize p) (by norm_num : (1:ℝ) ≠ 0)
    rw [div_one] at hh
    apply hh.congr'
    filter_upwards [ff, eventually_gt_atTop 0] with n hn hpos
    dsimp
    rw [hn, mul_div_cancel_right₀]
    exact (Real.rpow_pos_of_pos (div_pos (by exact_mod_cast hpos) (by positivity)) p).ne'

def product_binomial_limit (a : ℕ → ℝ) (s r : ℝ) (hr : 1 < r)
    (ha : Summable (fun n => |a n| * r^n)) (hs : ∀ m : ℕ, s ≠ -m) :
    Tendsto (fun n : ℕ => PowerSeries.coeff n (PowerSeries.mk a *
      PowerSeries.rescale (-1 : ℝ) (PowerSeries.binomialSeries ℝ (-s))) /
      (n:ℝ)^(s-1)) atTop (𝓝 ((∑' n, a n)*(Real.Gamma s)⁻¹)) := by
  apply shift_normalized.mpr
  have h := convolution_transfer (s-1) (Real.Gamma s)⁻¹ a (binCoeff s)
    (weighted_summable hr ha _) (shift_normalized.mp (binCoeff_limit s hs))
  apply h.congr
  intro n
  simp only [PowerSeries.coeff_mul, PowerSeries.coeff_mk, PowerSeries.coeff_rescale,
    PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one, signed_choose]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => a i * binCoeff s j) n]

end OMA.Aux243366

namespace OMA.Aux243366
open PowerSeries Finset

noncomputable def prefixNorm (r : ℝ) (n : ℕ) (f : PowerSeries ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, |coeff i f| * r^i

def normBound (r b : ℝ) (f : PowerSeries ℝ) : Prop := ∀ n, prefixNorm r n f ≤ b

def prefix_nonneg {r : ℝ} (hr : 0 ≤ r) (n : ℕ) (f : PowerSeries ℝ) :
    0 ≤ prefixNorm r n f := by unfold prefixNorm; positivity

def normBound_nonneg {r b : ℝ} {f : PowerSeries ℝ} (hf : normBound r b f) : 0 ≤ b := by
  simpa [prefixNorm] using hf 0

def normBound_summable {r b : ℝ} {f : PowerSeries ℝ} (hr : 0 ≤ r) (hf : normBound r b f) :
    Summable (fun i => |coeff i f| * r^i) :=
  summable_of_sum_range_le (fun _ => by positivity) hf

def normBound_mono {r a b : ℝ} {f : PowerSeries ℝ} (hf : normBound r a f) (h : a ≤ b) :
    normBound r b f := fun n => (hf n).trans h

def bound_zero (r : ℝ) : normBound r 0 0 := by intro n; simp [prefixNorm]
def bound_C (r x : ℝ) : normBound r |x| (PowerSeries.C x) := by
  intro n; cases n <;> simp [prefixNorm, PowerSeries.coeff_C, apply_ite (fun x : ℝ => |x|), ite_mul, Finset.sum_ite_eq']
def bound_X {r : ℝ} (hr : 0 ≤ r) : normBound r r PowerSeries.X := by
  intro n
  by_cases h : 1 < n <;> simp [prefixNorm, PowerSeries.coeff_X, h, hr, apply_ite (fun x : ℝ => |x|), ite_mul, Finset.sum_ite_eq']

def bound_add {r a b : ℝ} {f g : PowerSeries ℝ} (hr : 0 ≤ r)
    (hf : normBound r a f) (hg : normBound r b g) : normBound r (a+b) (f+g) := by
  intro n
  apply le_trans _ (add_le_add (hf n) (hg n))
  simp only [prefixNorm, ← Finset.sum_add_distrib, map_add]
  apply Finset.sum_le_sum
  intro j hj
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_nonneg hr _)

def bound_neg {r b : ℝ} {f : PowerSeries ℝ} (hf : normBound r b f) : normBound r b (-f) := by
  intro n; simpa [prefixNorm] using hf n

def bound_sub {r a b : ℝ} {f g : PowerSeries ℝ} (hr : 0 ≤ r)
    (hf : normBound r a f) (hg : normBound r b g) : normBound r (a+b) (f-g) := by
  simpa [sub_eq_add_neg] using bound_add hr hf (bound_neg hg)

def bound_mul {r a b : ℝ} {f g : PowerSeries ℝ} (hr : 0 ≤ r)
    (hf : normBound r a f) (hg : normBound r b g) : normBound r (a*b) (f*g) := by
  intro n
  apply le_trans _ (mul_le_mul (hf n) (hg n) (prefix_nonneg hr n g) (normBound_nonneg hf))
  let A (i : ℕ) := |coeff i f| * r^i
  let B (i : ℕ) := |coeff i g| * r^i
  calc
    _ ≤ ∑ m ∈ range n, ∑ i ∈ range (m+1), A i * B (m-i) := by
      unfold prefixNorm
      apply sum_le_sum
      intro m hm
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i f * coeff j g)]
      apply le_trans (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (pow_nonneg hr m))
      rw [sum_mul]
      apply le_of_eq
      apply sum_congr rfl
      intro i hi
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ (mem_range.mp hi))
      simp [A,B, abs_mul, pow_add]; ring
    _ = ∑ i ∈ range n, ∑ j ∈ range (n-i), A i * B j := Finset.sum_range_diag_flip n (fun i j => A i * B j)
    _ ≤ ∑ i ∈ range n, ∑ j ∈ range n, A i * B j := by
      apply sum_le_sum; intro i hi
      apply sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le _ _))
      intro j hj hji; dsimp [A,B]; positivity
    _ = _ := by simp [prefixNorm, A, B, sum_mul, mul_sum]; exact sum_comm

def bound_pow {r b : ℝ} {f : PowerSeries ℝ} (hr : 0 ≤ r) (hf : normBound r b f) (k : ℕ) :
    normBound r (b^k) (f^k) := by
  induction k with
  | zero => simpa using bound_C r 1
  | succ k ih => simpa only [pow_succ] using bound_mul hr ih hf


def fixed_bounded (r b : ℝ) (hb : 0 ≤ b) (Φ : PowerSeries ℝ → PowerSeries ℝ)
    (h0 : ∀ f, constantCoeff f = 0 → constantCoeff (Φ f) = 0)
    (hg : ∀ f g, constantCoeff f = 0 → constantCoeff g = 0 →
      ∀ n : ℕ, X^n ∣ f-g → X^(n+1) ∣ Φ f-Φ g)
    (hB : ∀ f, constantCoeff f = 0 → normBound r b f → normBound r b (Φ f)) :
    ∃ f : PowerSeries ℝ, constantCoeff f = 0 ∧ Φ f = f ∧ normBound r b f := by
  let it (n : ℕ) : PowerSeries ℝ := Φ^[n] 0
  have itz : it 0 = 0 := rfl
  have its (n : ℕ) : it (n+1) = Φ (it n) := Function.iterate_succ_apply' _ _ _
  have iz (n : ℕ) : constantCoeff (it n) = 0 := by
    induction n with
    | zero => simp [itz]
    | succ n ih => rw [its]; exact h0 _ ih
  have ib (n : ℕ) : normBound r b (it n) := by
    induction n with
    | zero => rw [itz]; exact normBound_mono (bound_zero r) hb
    | succ n ih => rw [its]; exact hB _ (iz n) ih
  have stepD (n : ℕ) : X^n ∣ it (n+1)-it n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [its (n+1), its n]
      simpa only [its n] using hg _ _ (iz _) (iz _) n ih
  let f := PowerSeries.mk (fun i => coeff i (it (i+1)))
  have equalCoeff (i n : ℕ) (hi : i < n) : coeff i (it n) = coeff i f := by
    induction n, hi using Nat.le_induction with
    | base => simp [f]
    | succ n hn ih =>
      have h := X_pow_dvd_iff.mp (stepD n) i hn
      rw [map_sub, sub_eq_zero] at h
      exact h.trans ih
  have precision (n : ℕ) : X^n ∣ f - it n :=
    X_pow_dvd_iff.mpr (fun i hi => by rw [map_sub, equalCoeff i n hi, sub_self])
  have f0 : constantCoeff f = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, ← equalCoeff 0 1 (by decide), coeff_zero_eq_constantCoeff_apply, iz]
  refine ⟨f, f0, ?_, ?_⟩
  · ext i
    have q := X_pow_dvd_iff.mp (hg _ _ f0 (iz i) i (precision i)) i (by omega)
    rw [map_sub, sub_eq_zero, ← its i] at q
    exact q.trans (equalCoeff i (i+1) (by omega))
  · intro n
    calc
      _ = prefixNorm r n (it n) := by
        unfold prefixNorm
        apply sum_congr rfl
        intro i hi; rw [equalCoeff i n (mem_range.mp hi)]
      _ ≤ b := ib n n

def cubic_correction {R E B : PowerSeries ℝ} {r a e b v : ℝ} (hr : 0 ≤ r) (hv : 0 ≤ v)
    (hR : normBound r a R) (hE : normBound r e E) (hB : normBound r b B)
    (r0 : constantCoeff R = 0) (e0 : constantCoeff E = 0)
    (contract : a+e*v+b*v^2+v^3 ≤ v) :
    ∃ x : PowerSeries ℝ, constantCoeff x = 0 ∧ R+E*x+B*x^2+x^3+x = 0 ∧ normBound r v x := by
  let Φ (x : PowerSeries ℝ) := -(R+E*x+B*x^2+x^3)
  have h0 (x) (hx : constantCoeff x = 0) : constantCoeff (Φ x) = 0 := by
    simp [Φ, hx, r0]
  have gain (x y) (hx : constantCoeff x = 0) (hy : constantCoeff y = 0)
      (n : ℕ) (hn : X^n ∣ x-y) : X^(n+1) ∣ Φ x-Φ y := by
    have hf : Φ x-Φ y = (x-y)*(-(E+B*(x+y)+x^2+x*y+y^2)) := by dsimp [Φ]; ring
    rw [hf, pow_succ]
    apply mul_dvd_mul hn
    apply X_dvd_iff.mpr
    simp [e0, hx, hy]
  have bounded (x) (_ : constantCoeff x = 0) (hx : normBound r v x) : normBound r v (Φ x) :=
    normBound_mono (bound_neg (bound_add hr (bound_add hr (bound_add hr hR (bound_mul hr hE hx))
      (bound_mul hr hB (bound_pow hr hx 2))) (bound_pow hr hx 3))) contract
  obtain ⟨x, hx, hfix, hbound⟩ := fixed_bounded r v hv Φ h0 gain bounded
  refine ⟨x, hx, ?_, hbound⟩
  change -(R+E*x+B*x^2+x^3) = x at hfix
  linear_combination -hfix

def bound_two (r : ℝ) : normBound r 2 (2 : PowerSeries ℝ) := by
  have he : PowerSeries.C (2:ℝ) = 2 := map_ofNat _ 2
  simpa only [he, abs_of_pos (by norm_num : (0:ℝ)<2)] using bound_C r 2

def bound_three (r : ℝ) : normBound r 3 (3 : PowerSeries ℝ) := by
  have he : PowerSeries.C (3:ℝ) = 3 := map_ofNat _ 3
  simpa only [he, abs_of_pos (by norm_num : (0:ℝ)<3)] using bound_C r 3

def third_root :
    let z := (X : PowerSeries ℝ)
    ∃ α : PowerSeries ℝ, constantCoeff α = -1 ∧
      α^3+(1-z-z^2)*α^2+z*(z^2+z^3-1)*α+z^3 = 0 ∧
      normBound 0.26 0.06 (α-(z^2-1)) ∧
      normBound 0.26 0.73 (3*α^2+2*(1-z-z^2)*α+z*(z^2+z^3-1)-1) := by
  let z := (X : PowerSeries ℝ)
  let A := z^2-1
  let R := z^6-z^4+z^3
  let E := 2*z^4-z^3-2*z^2+z
  let B := 2*z^2-z-2
  have hr : 0 ≤ (0.26 : ℝ) := by norm_num
  have hz : normBound 0.26 0.26 z := bound_X hr
  have two := bound_two 0.26
  have Rb : normBound 0.26 0.0225 R := normBound_mono
    (bound_add hr (bound_sub hr (bound_pow hr hz 6) (bound_pow hr hz 4)) (bound_pow hr hz 3)) (by norm_num)
  have Eb : normBound 0.26 0.422 E := normBound_mono (bound_add hr (bound_sub hr
    (bound_sub hr (bound_mul hr two (bound_pow hr hz 4)) (bound_pow hr hz 3))
    (bound_mul hr two (bound_pow hr hz 2))) hz) (by norm_num)
  have Bb : normBound 0.26 2.4 B := normBound_mono (bound_sub hr
    (bound_sub hr (bound_mul hr two (bound_pow hr hz 2)) hz) two) (by norm_num)
  obtain ⟨x, hx, he, hb⟩ := cubic_correction (v := 0.06) hr (by norm_num) Rb Eb Bb
    (by simp [R,z]) (by simp [E,z]) (by norm_num)
  refine ⟨A+x, by simp [A,z,hx], ?_, by simpa [A,z] using hb, ?_⟩
  · dsimp [A,z,R,E,B] at he ⊢
    linear_combination he
  · have hd : 3*(A+x)^2+2*(1-z-z^2)*(A+x)+z*(z^2+z^3-1)-1 = E+2*B*x+3*x^2 := by
      dsimp [A,E,B]; ring
    change normBound _ _ (3*(A+x)^2+2*(1-z-z^2)*(A+x)+z*(z^2+z^3-1)-1)
    rw [hd]
    exact normBound_mono (bound_add hr (bound_add hr Eb (bound_mul hr (bound_mul hr two Bb) hb))
      (bound_mul hr (bound_three _) (bound_pow hr hb 2))) (by norm_num)

def analytic_inverse {r q v : ℝ} {g : PowerSeries ℝ} (hr : 0 ≤ r) (hv : 0 ≤ v)
    (hg : normBound r q g) (h0 : constantCoeff g = 0) (ineq : q+q*v ≤ v) :
    ∃ h : PowerSeries ℝ, h*(1+g) = 1 ∧ normBound r (1+v) h := by
  let Φ (x : PowerSeries ℝ) := -(g+g*x)
  have hzero (x) (_ : constantCoeff x = 0) : constantCoeff (Φ x) = 0 := by simp [Φ,h0]
  have gain (x y) (_ : constantCoeff x = 0) (_ : constantCoeff y = 0)
      (n : ℕ) (hn : X^n ∣ x-y) : X^(n+1) ∣ Φ x-Φ y := by
    have hh : Φ x - Φ y = (x-y)*(-g) := by unfold Φ; ring
    rw [hh, pow_succ]; exact mul_dvd_mul hn (X_dvd_iff.mpr (by simp [h0]))
  have bound (x) (_ : constantCoeff x = 0) (hx : normBound r v x) : normBound r v (Φ x) :=
    normBound_mono (bound_neg (bound_add hr hg (bound_mul hr hg hx))) ineq
  obtain ⟨x, _, hx, hb⟩ := fixed_bounded r v hv Φ hzero gain bound
  refine ⟨1+x, ?_, bound_add hr (by simpa using bound_C r 1) hb⟩
  dsimp [Φ] at hx; linear_combination -hx

def analytic_sqrt {r q v : ℝ} {g : PowerSeries ℝ} (hr : 0 ≤ r) (hv : 0 ≤ v)
    (hg : normBound r q g) (h0 : constantCoeff g = 0) (ineq : (q+v^2)/2 ≤ v) :
    ∃ h : PowerSeries ℝ, constantCoeff h = 1 ∧ h^2 = 1+g ∧ normBound r v (h-1) := by
  let c := PowerSeries.C (1/2 : ℝ)
  have hc : 2*c = 1 := by
    change (2 : PowerSeries ℝ)*PowerSeries.C (1/2:ℝ) = 1
    have he : PowerSeries.C (2:ℝ) = 2 := map_ofNat _ 2
    rw [← he, ← map_mul]; norm_num
  let Φ (x : PowerSeries ℝ) := c*(g-x^2)
  have hzero (x) (hx : constantCoeff x = 0) : constantCoeff (Φ x) = 0 := by simp [Φ,h0,hx]
  have gain (x y) (hx : constantCoeff x = 0) (hy : constantCoeff y = 0)
      (n : ℕ) (hn : X^n ∣ x-y) : X^(n+1) ∣ Φ x-Φ y := by
    have hh : Φ x - Φ y = (x-y)*(-(c*(x+y))) := by unfold Φ; ring
    rw [hh, pow_succ]; exact mul_dvd_mul hn (X_dvd_iff.mpr (by simp [hx,hy]))
  have hcb : normBound r (1/2) c := by simpa [c] using bound_C r (1/2)
  have bound (x) (_ : constantCoeff x = 0) (hx : normBound r v x) : normBound r v (Φ x) :=
    normBound_mono (bound_mul hr hcb (bound_sub hr hg (bound_pow hr hx 2))) (by linarith)
  obtain ⟨x, hx0, hx, hb⟩ := fixed_bounded r v hv Φ hzero gain bound
  refine ⟨1+x, by simp [hx0], ?_, by simpa using hb⟩
  dsimp [Φ] at hx
  linear_combination -2*hx + (g-x^2)*hc

end OMA.Aux243366

namespace OMA.Aux243366
open PowerSeries Finset Filter Topology

noncomputable def convergentRing : Subring (PowerSeries ℝ) where
  carrier := {f | ∃ b, normBound 0.26 b f}
  zero_mem' := ⟨0,bound_zero _⟩
  one_mem' := ⟨1,by simpa using bound_C 0.26 1⟩
  add_mem' := by
    rintro x y ⟨a, ha⟩ ⟨b, hb⟩; exact ⟨a+b,bound_add (by norm_num) ha hb⟩
  mul_mem' := by
    rintro x y ⟨a, ha⟩ ⟨b, hb⟩; exact ⟨a*b,bound_mul (by norm_num) ha hb⟩
  neg_mem' := by rintro x ⟨a, ha⟩; exact ⟨a,bound_neg ha⟩

abbrev Conv := ↥convergentRing

noncomputable def zAnalytic : Conv := ⟨X,0.26,bound_X (by norm_num)⟩
noncomputable def cAnalytic : ℝ →+* Conv :=
  (PowerSeries.C (R := ℝ)).codRestrict convergentRing (fun x => ⟨|x|,bound_C _ _⟩)

def eval_summable (q : ℝ) (hq : 0 ≤ q) (hqr : q ≤ 0.26) {f : PowerSeries ℝ} {b : ℝ}
    (hb : normBound 0.26 b f) : Summable (fun i => ‖coeff i f * q^i‖) := by
  apply (normBound_summable (by norm_num : (0:ℝ) ≤ 0.26) hb).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro n
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hq _)]
  gcongr

noncomputable def evalConv (q : ℝ) (hq : 0 ≤ q) (hqr : q ≤ 0.26) : Conv →+* ℝ where
  toFun f := ∑' n : ℕ, coeff n f.val * q^n
  map_zero' := by simp
  map_one' := by simp [PowerSeries.coeff_one, ite_mul, tsum_ite_eq']
  map_add' := by
    intro f g
    obtain ⟨a, ha⟩ := f.property; obtain ⟨b, hb⟩ := g.property
    simp only [Subring.coe_add, map_add, add_mul]
    exact (eval_summable q hq hqr ha).of_norm.tsum_add (eval_summable q hq hqr hb).of_norm
  map_mul' := by
    intro f g
    obtain ⟨a, ha⟩ := f.property; obtain ⟨b, hb⟩ := g.property
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      (eval_summable q hq hqr ha) (eval_summable q hq hqr hb)]
    apply tsum_congr; intro n
    simp only [Subring.coe_mul, PowerSeries.coeff_mul, Finset.sum_mul]
    apply sum_congr rfl
    rintro ⟨i,j⟩ hij; rw [← mem_antidiagonal.mp hij, pow_add]; ring

def evalConv_bound {q b : ℝ} (hq : 0 ≤ q) (hqr : q ≤ 0.26) (f : Conv)
    (hb : normBound 0.26 b f.val) : |evalConv q hq hqr f| ≤ b := by
  have he := eval_summable q hq hqr hb
  have he' := he.hasSum.tendsto_sum_nat
  change |∑' n, coeff n f.val * q^n| ≤ b
  apply le_trans (norm_tsum_le_tsum_norm he)
  apply le_of_tendsto he'
  apply Eventually.of_forall; intro n
  apply le_trans _ (hb n)
  unfold prefixNorm; apply sum_le_sum
  intro j hj; simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hq _)]
  gcongr

def evalConv_z {q : ℝ} (hq : 0 ≤ q) (hqr : q ≤ 0.26) : evalConv q hq hqr zAnalytic = q := by
  simp [evalConv, zAnalytic, PowerSeries.coeff_X, ite_mul, tsum_ite_eq']

def evalConv_c {q : ℝ} (hq : 0 ≤ q) (hqr : q ≤ 0.26) (x : ℝ) :
    evalConv q hq hqr (cAnalytic x) = x := by
  change (∑' n : ℕ, coeff n (C x) * q^n) = x
  simp [PowerSeries.coeff_C, ite_mul]

def conv_unit_of_bound {f : Conv} {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    (hc : constantCoeff f.val = 1) (hb : normBound 0.26 q (f.val-1)) : IsUnit f := by
  obtain ⟨v,hv,hb'⟩ := analytic_inverse (g := f.val-1) (r := 0.26) (v := q/(1-q)) (by norm_num)
    (div_nonneg hq (by linarith)) hb (by simp [hc])
    (by apply le_of_eq; field_simp [(show 1-q ≠ 0 by linarith)]; ring)
  let w : Conv := ⟨v,_,hb'⟩
  exact isUnit_iff_exists_inv.mpr ⟨w, Subtype.ext (by simpa [w,mul_comm] using hv)⟩

end OMA.Aux243366

namespace OMA.Aux243366
open PowerSeries Finset Filter Topology

def revOctic {S : Type*} [CommRing S] (z : S) : S :=
  1-2*z-10*z^2+12*z^3-5*z^4-2*z^5-5*z^6-8*z^7-3*z^8
def discPolynomial {S : Type*} [CommRing S] (z : S) : S := (1+z^2)*revOctic z

def choose_rho :
    ∃ ρ : ℝ, 0.2575 < ρ ∧ ρ < 0.2577 ∧ revOctic ρ = 0 ∧
      3.88 < ρ⁻¹ ∧ ρ⁻¹ < 3.89 ∧ growthPolynomial ρ⁻¹ = 0 := by
  have h : Set.Ioo (revOctic (0.2577:ℝ)) (revOctic (0.2575:ℝ)) 0 := by
    constructor <;> norm_num [revOctic]
  obtain ⟨ρ,hρ,hp⟩ := intermediate_value_Ioo' (by norm_num : (0.2575:ℝ) ≤ 0.2577)
    (f := revOctic) (by unfold revOctic; fun_prop) h
  have pos : 0 < ρ := by linarith [hρ.1]
  refine ⟨ρ,hρ.1,hρ.2,hp,?_,?_,?_⟩
  · rw [← one_div, lt_div_iff₀ pos]; linarith [hρ.2]
  · rw [← one_div, div_lt_iff₀ pos]; linarith [hρ.1]
  · unfold growthPolynomial; unfold revOctic at hp
    field_simp [pos.ne']; linarith

set_option maxHeartbeats 1800000 in
def analytic_discriminant {ρ : ℝ} (hl : 0.2575 < ρ) (hu : ρ < 0.2577) (hp : revOctic ρ = 0) :
    ∃ e : Conv, constantCoeff e.val = 1 ∧
      (1 - C ρ⁻¹ * X)*e.val^2 = discPolynomial X ∧
      normBound 0.26 0.8 (e.val-1) := by
  let z := (PowerSeries.X : PowerSeries ℝ)
  have hr : 0 ≤ (0.26:ℝ) := by norm_num
  have hz : normBound 0.26 0.26 z := bound_X hr
  let e7 : ℝ := ρ*(3+0)
  have p7 : 0.77 ≤ e7 ∧ e7 ≤ 0.78 := by dsimp [e7]; constructor <;> linarith
  have b7 : normBound 0.26 0.78 (C e7) := normBound_mono (bound_C _ _) (abs_le.mpr ⟨by linarith [p7.1],by linarith [p7.2]⟩)
  let e6 : ℝ := ρ*(8+e7)
  have p6 : 2.25 ≤ e6 ∧ e6 ≤ 2.27 := by
    dsimp only [e6]; constructor <;> nlinarith [p7.1,p7.2, mul_nonneg (show 0 ≤ ρ - 0.2575 by linarith) (sub_nonneg.mpr p7.1), mul_nonneg (show 0 ≤ 0.2577-ρ by linarith) (sub_nonneg.mpr p7.1), mul_nonneg (show 0 ≤ ρ - 0.2575 by linarith) (sub_nonneg.mpr p7.2), mul_nonneg (show 0 ≤ 0.2577-ρ by linarith) (sub_nonneg.mpr p7.2)]
  have b6 : normBound 0.26 2.27 (C e6) := normBound_mono (bound_C _ _) (abs_le.mpr ⟨by linarith [p6.1],by linarith [p6.2]⟩)
  let e5 : ℝ := ρ*(5+e6)
  have p5 : 1.86 ≤ e5 ∧ e5 ≤ 1.88 := by
    dsimp only [e5]; constructor <;> nlinarith [p6.1,p6.2, mul_nonneg (show 0 ≤ ρ - 0.2575 by linarith) (sub_nonneg.mpr p6.1), mul_nonneg (show 0 ≤ 0.2577-ρ by linarith) (sub_nonneg.mpr p6.1), mul_nonneg (show 0 ≤ ρ - 0.2575 by linarith) (sub_nonneg.mpr p6.2), mul_nonneg (show 0 ≤ 0.2577-ρ by linarith) (sub_nonneg.mpr p6.2)]
  have b5 : normBound 0.26 1.88 (C e5) := normBound_mono (bound_C _ _) (abs_le.mpr ⟨by linarith [p5.1],by linarith [p5.2]⟩)
  let e4 : ℝ := ρ*(2+e5)
  have p4 : 0.99 ≤ e4 ∧ e4 ≤ 1 := by
    dsimp only [e4]; constructor <;> nlinarith [p5.1,p5.2, mul_nonneg (show 0 ≤ ρ - 0.2575 by linarith) (sub_nonneg.mpr p5.1), mul_nonneg (show 0 ≤ 0.2577-ρ by linarith) (sub_nonneg.mpr p5.1), mul_nonneg (show 0 ≤ ρ - 0.2575 by linarith) (sub_nonneg.mpr p5.2), mul_nonneg (show 0 ≤ 0.2577-ρ by linarith) (sub_nonneg.mpr p5.2)]
  have b4 : normBound 0.26 1 (C e4) := normBound_mono (bound_C _ _) (abs_le.mpr ⟨by linarith [p4.1],by linarith [p4.2]⟩)
  let e3 : ℝ := ρ*(5+e4)
  have p3 : 1.54 ≤ e3 ∧ e3 ≤ 1.55 := by
    dsimp only [e3]; constructor <;> nlinarith [p4.1,p4.2, mul_nonneg (show 0 ≤ ρ - 0.2575 by linarith) (sub_nonneg.mpr p4.1), mul_nonneg (show 0 ≤ 0.2577-ρ by linarith) (sub_nonneg.mpr p4.1), mul_nonneg (show 0 ≤ ρ - 0.2575 by linarith) (sub_nonneg.mpr p4.2), mul_nonneg (show 0 ≤ 0.2577-ρ by linarith) (sub_nonneg.mpr p4.2)]
  have b3 : normBound 0.26 1.55 (C e3) := normBound_mono (bound_C _ _) (abs_le.mpr ⟨by linarith [p3.1],by linarith [p3.2]⟩)
  let e2 : ℝ := ρ*(-12+e3)
  have p2 : -2.7 ≤ e2 ∧ e2 ≤ -2.69 := by
    dsimp only [e2]; constructor <;> nlinarith [p3.1,p3.2, mul_nonneg (show 0 ≤ ρ - 0.2575 by linarith) (sub_nonneg.mpr p3.1), mul_nonneg (show 0 ≤ 0.2577-ρ by linarith) (sub_nonneg.mpr p3.1), mul_nonneg (show 0 ≤ ρ - 0.2575 by linarith) (sub_nonneg.mpr p3.2), mul_nonneg (show 0 ≤ 0.2577-ρ by linarith) (sub_nonneg.mpr p3.2)]
  have b2 : normBound 0.26 2.7 (C e2) := normBound_mono (bound_C _ _) (abs_le.mpr ⟨by linarith [p2.1],by linarith [p2.2]⟩)
  let e1 : ℝ := ρ*(10+e2)
  have p1 : 1.87 ≤ e1 ∧ e1 ≤ 1.89 := by
    dsimp only [e1]; constructor <;> nlinarith [p2.1,p2.2, mul_nonneg (show 0 ≤ ρ - 0.2575 by linarith) (sub_nonneg.mpr p2.1), mul_nonneg (show 0 ≤ 0.2577-ρ by linarith) (sub_nonneg.mpr p2.1), mul_nonneg (show 0 ≤ ρ - 0.2575 by linarith) (sub_nonneg.mpr p2.2), mul_nonneg (show 0 ≤ 0.2577-ρ by linarith) (sub_nonneg.mpr p2.2)]
  have b1 : normBound 0.26 1.89 (C e1) := normBound_mono (bound_C _ _) (abs_le.mpr ⟨by linarith [p1.1],by linarith [p1.2]⟩)
  let v := C e1*z^1+C e2*z^2+C e3*z^3+C e4*z^4+C e5*z^5+C e6*z^6+C e7*z^7
  let Q := C (2+e1)+C (10+e2)*z^1+C (-12+e3)*z^2+C (5+e4)*z^3+C (2+e5)*z^4+C (5+e6)*z^5+C (8+e7)*z^6+C (3+0)*z^7
  have e0 : ρ*(2+e1) = 1 := by unfold revOctic at hp; dsimp [e1,e2,e3,e4,e5,e6,e7]; linear_combination -hp
  have vq : (1+v) = C ρ * Q := by
    calc
      _ = C (ρ*(2+e1)) + v := by rw [e0,map_one]
      _ = _ := by dsimp only [v,Q,e1,e2,e3,e4,e5,e6,e7]; simp only [map_mul,map_add]; ring
  have pq : (C ρ - z)*Q = revOctic z := by
    have H : C (revOctic ρ) = 0 := by rw [hp,map_zero]
    dsimp only [revOctic] at H ⊢
    dsimp only [Q,e1,e2,e3,e4,e5,e6,e7]
    simp only [map_sub,map_add,map_mul,map_pow,map_one,map_zero,map_neg,map_ofNat] at H ⊢
    linear_combination -H
  have vb : normBound 0.26 0.72 v := normBound_mono (bound_add hr (bound_add hr (bound_add hr (bound_add hr (bound_add hr (bound_add hr (bound_mul hr b1 (bound_pow hr hz 1)) (bound_mul hr b2 (bound_pow hr hz 2))) (bound_mul hr b3 (bound_pow hr hz 3))) (bound_mul hr b4 (bound_pow hr hz 4))) (bound_mul hr b5 (bound_pow hr hz 5))) (bound_mul hr b6 (bound_pow hr hz 6))) (bound_mul hr b7 (bound_pow hr hz 7))) (by norm_num)
  let g := v + z^2 + z^2*v
  have gb : normBound 0.26 0.9 g := normBound_mono
    (bound_add hr (bound_add hr vb (bound_pow hr hz 2)) (bound_mul hr (bound_pow hr hz 2) vb)) (by norm_num)
  have g0 : constantCoeff g = 0 := by simp [g,v,z]
  obtain ⟨w,w0,ws,wb⟩ := analytic_sqrt (v := 0.8) hr (by norm_num) gb g0 (by norm_num)
  have wb1 : normBound 0.26 (0.8+1) w := by
    simpa using bound_add hr wb (by simpa using bound_C 0.26 1 : normBound 0.26 1 1)
  refine ⟨⟨w,_,wb1⟩, w0, ?_, wb⟩
  change (1-C ρ⁻¹*z)*w^2 = discPolynomial z
  have gm : 1+g = (1+z^2)*(1+v) := by dsimp [g];ring
  rw [ws,gm,vq,discPolynomial,← pq]
  have hunit : C ρ⁻¹ * C ρ = 1 := by rw [← map_mul,inv_mul_cancel₀ (by linarith : ρ ≠ 0),map_one]
  linear_combination -z*(1+z^2)*Q*hunit

end OMA.Aux243366

namespace OMA.Aux243366
open PowerSeries Finset Filter Topology

noncomputable def singularSeries (d s : ℝ) : PowerSeries ℝ :=
  PowerSeries.rescale (-d) (PowerSeries.binomialSeries ℝ (-s))

def singular_add (d s t : ℝ) :
    singularSeries d (s+t) = singularSeries d s * singularSeries d t := by
  simp [singularSeries, PowerSeries.binomialSeries_add, mul_comm]

def singular_square (d : ℝ) :
    (singularSeries d (-1/2))^2 = 1-C d * X := by
  rw [pow_two, ← singular_add]
  have hb : PowerSeries.binomialSeries ℝ (1:ℝ) = 1+X := by
    simpa using (PowerSeries.binomialSeries_nat (R := ℝ) (A := ℝ) 1)
  norm_num [singularSeries, hb, show -( -1/2 + -1/2 : ℝ) = (1 : ℕ) by norm_num,
    PowerSeries.binomialSeries_nat, PowerSeries.rescale_X, sub_eq_add_neg]

def singular_one (d : ℝ) : constantCoeff (singularSeries d (-1/2)) = 1 := by
  simp [singularSeries, ← coeff_zero_eq_constantCoeff_apply]

def scaled_summable {ρ : ℝ} (hp : 0 < ρ) (f : Conv) :
    Summable (fun n : ℕ => |coeff n f.val * ρ^n| * (0.26/ρ)^n) := by
  obtain ⟨b,hb⟩ := f.property
  convert normBound_summable (by norm_num : (0:ℝ) ≤ 0.26) hb using 1
  funext n
  rw [abs_mul, abs_of_nonneg (pow_nonneg hp.le _), div_pow]
  field_simp [hp.ne']

def scaled_flat {ρ : ℝ} (hp : 0 < ρ) (hr : ρ < 0.26) (f : Conv) (p : ℝ) :
    Tendsto (fun n : ℕ => coeff n f.val * ρ^n / (n:ℝ)^p) atTop (𝓝 0) := by
  let a (n : ℕ) := coeff n f.val * ρ^n
  let b (n : ℕ) : ℝ := if n=0 then 1 else 0
  have hb : Tendsto (fun n : ℕ => b n/((n:ℝ)+1)^p) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp [b, hn.ne']
  have hc := convolution_transfer p 0 a b (weighted_summable ((one_lt_div hp).mpr hr)
    (scaled_summable hp f) _) hb
  rw [mul_zero] at hc
  apply shift_normalized.mpr
  apply hc.congr
  intro n
  congr 1
  rw [sum_eq_single n]
  · simp [b,a]
  · intro j hj hne
    have : n-j ≠ 0 := by have := mem_range.mp hj; omega
    simp [b,this]
  · simp

def scaled_transfer {ρ : ℝ} (hp : 0 < ρ) (hr : ρ < 0.26) (A B : Conv)
    (s : ℝ) (hs : ∀ m : ℕ, s ≠ -m) :
    Tendsto (fun n : ℕ =>
      coeff n (A.val+B.val*singularSeries ρ⁻¹ s) / ((ρ⁻¹)^n * (n:ℝ)^(s-1)))
      atTop (𝓝 (evalConv ρ hp.le hr.le B*(Real.Gamma s)⁻¹)) := by
  let a (n : ℕ) := coeff n B.val * ρ^n
  have hb := product_binomial_limit a s (0.26/ρ) ((one_lt_div hp).mpr hr) (scaled_summable hp B) hs
  have hm : PowerSeries.mk a = PowerSeries.rescale ρ B.val := by
    ext n; simp [a, PowerSeries.coeff_rescale, mul_comm]
  have hc : PowerSeries.rescale ρ (singularSeries ρ⁻¹ s) =
      PowerSeries.rescale (-1 : ℝ) (PowerSeries.binomialSeries ℝ (-s)) := by
    unfold singularSeries
    rw [← RingHom.comp_apply, ← PowerSeries.rescale_mul]
    simp [hp.ne']
  rw [hm, ← hc, ← map_mul] at hb
  have h := (scaled_flat hp hr A (s-1)).add hb
  rw [zero_add] at h
  apply h.congr
  intro n
  simp only [map_add, PowerSeries.coeff_rescale, inv_pow, div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

def unshift_limit {d p L : ℝ} (hd : 0 < d) (F : PowerSeries ℝ) (k : ℕ)
    (h : Tendsto (fun n : ℕ => coeff n (X^k * F) / (d^n*(n:ℝ)^p)) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => coeff n F / (d^n*(n:ℝ)^p)) atTop (𝓝 (L*d^k)) := by
  have h' := (tendsto_add_atTop_iff_nat k).mpr h
  have hrat := ((tendsto_natCast_div_add_atTop (k:ℝ)).inv₀ (by norm_num : (1:ℝ) ≠ 0))
  rw [inv_one] at hrat
  have hpow := hrat.rpow_const (p := p) (Or.inl (by norm_num : (1:ℝ) ≠ 0))
  rw [Real.one_rpow] at hpow
  have ht := (h'.mul_const (d^k)).mul hpow
  rw [mul_one] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  simp only [coeff_X_pow_mul, Nat.cast_add, pow_add, inv_div]
  rw [Real.div_rpow (by positivity) hp.le]
  field_simp [hd.ne', (Real.rpow_pos_of_pos (by positivity : (0:ℝ) < n+k) p).ne']

end OMA.Aux243366

namespace OMA.Aux243366
open PowerSeries Filter Topology OMA.S_oeis_a243366

def cubic_discriminant_identity {R : Type*} [CommRing R] [IsDomain R] {a b c d t : R}
    (ha : a^3+b*a^2+c*a+d = 0) (ht : t^3+b*t^2+c*t+d = 0) (hne : t ≠ a) :
    ((2*t+b+a)*(3*a^2+2*b*a+c))^2 =
      b^2*c^2-4*c^3-4*b^3*d-27*d^2+18*b*c*d := by
  have h : (t-a)*(t^2+(b+a)*t+c+b*a+a^2) = 0 := by linear_combination ht-ha
  have hq := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)
  linear_combination 4*(3*a^2+2*b*a+c)^2*hq +
    (-27*a^3-27*a^2*b-27*a*c+4*b^3-18*b*c+27*d)*ha

def third_data :
    let z := zAnalytic
    let b := 1-z-z^2
    let c := z*(z^2+z^3-1)
    ∃ a j : Conv, a^3+b*a^2+c*a+z^3 = 0 ∧ (3*a^2+2*b*a+c)*j = 1 ∧
      constantCoeff a.val = -1 ∧ coeff 1 a.val = 0 ∧
      normBound 0.26 0.73 ((3*a^2+2*b*a+c).val - 1) := by
  obtain ⟨v, v0, hv, vb, db⟩ := third_root
  have hz := bound_X (by norm_num : 0 ≤ (0.26 : ℝ))
  have b : normBound 0.26 ((0.26^2+1)+0.06) v := by
    have h := bound_add (by norm_num : 0 ≤ (0.26:ℝ))
      (bound_sub (by norm_num) (bound_pow (by norm_num) hz 2)
        (by simpa using bound_C 0.26 1 : normBound 0.26 1 1)) vb
    simpa using h
  let a : Conv := ⟨v,_,b⟩
  let z := zAnalytic
  let der := 3*a^2+2*(1-z-z^2)*a+z*(z^2+z^3-1)
  have d0 : constantCoeff der.val = 1 := by
    change constantCoeff (3*v^2+2*(1-X-X^2)*v+X*(X^2+X^3-1))=1
    norm_num [v0,map_ofNat]
  obtain ⟨j,hj⟩ := isUnit_iff_exists_inv.mp (conv_unit_of_bound (f:=der)
    (by norm_num : 0 ≤ (0.73:ℝ)) (by norm_num) d0 db)
  have v1 := congrArg (coeff (R:=ℝ) 1) hv
  norm_num [coeff_one_mul,coeff_one_pow,v0,coeff_X,coeff_one] at v1
  refine ⟨a,j,Subtype.ext hv,hj,v0,?_,db⟩
  change coeff 1 v = 0; linarith

def eval_positive_third_inverse {q : ℝ} (hq : 0 ≤ q) (hqr : q ≤ 0.26)
    {j d : Conv} (hu : d*j = 1) (hb : normBound 0.26 0.73 (d.val-1)) :
    0 < evalConv q hq hqr j := by
  let ev := evalConv q hq hqr
  have hd := evalConv_bound hq hqr (d-1) hb
  change |ev (d-1)| ≤ 0.73 at hd
  rw [map_sub,map_one] at hd
  have hpos : 0 < ev d := by linarith [(abs_le.mp hd).1]
  have hh := congrArg ev hu
  rw [map_mul,map_one] at hh
  change 0 < ev j; by_contra! h; nlinarith [mul_nonpos_of_nonneg_of_nonpos hpos.le h]

end OMA.Aux243366

namespace OMA.Aux243366
open PowerSeries OMA.S_oeis_a243366

variable {R : Type*} [CommRing R]

noncomputable def transposeSeries : PowerSeries (PowerSeries R) →+* PowerSeries (PowerSeries R) where
  toFun F := PowerSeries.mk (fun k => PowerSeries.mk (fun n => coeff k (coeff n F)))
  map_one' := by ext k n; simp [PowerSeries.coeff_one]; by_cases hk : k=0 <;> by_cases hn : n=0 <;> simp [hk,hn,PowerSeries.coeff_X,PowerSeries.coeff_one]
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp
  map_mul' := by
    intro f g
    ext k n
    simp [PowerSeries.coeff_mk,PowerSeries.coeff_mul, map_sum]
    exact Finset.sum_comm

def transpose_C_X :
    transposeSeries (C (X:PowerSeries R)) = (X : PowerSeries (PowerSeries R)) := by
  ext k n
  simp [transposeSeries, PowerSeries.coeff_C, PowerSeries.coeff_X, PowerSeries.coeff_one]
  by_cases hk : k=1 <;> by_cases hn : n=0 <;> simp [hk,hn,PowerSeries.coeff_X,PowerSeries.coeff_one]

def transpose_X :
    transposeSeries (X : PowerSeries (PowerSeries R)) = C (X : PowerSeries R) := by
  ext k n
  simp [transposeSeries, PowerSeries.coeff_C, PowerSeries.coeff_X, PowerSeries.coeff_one]
  by_cases hk : k=0 <;> by_cases hn : n=1 <;> simp [hk,hn,PowerSeries.coeff_X,PowerSeries.coeff_one]

noncomputable def markedF : PowerSeries (PowerSeries ℝ) :=
  transposeSeries (treeSeries (weight (X : PowerSeries ℝ)))

def marked_coeff (n k : ℕ) : coeff n (coeff k markedF) = (T n k : ℝ) := by
  rw [T_eq_tree_count]
  simp [markedF,transposeSeries,treeSeries,weight,PowerSeries.coeff_X_pow,Finset.sum_boole,eq_comm]

def marked_cubic :
    let u := (X : PowerSeries (PowerSeries ℝ))
    let z := C (X : PowerSeries ℝ)
    let v := 1-u
    let b := 1-v*z*(1+z)
    let c := v*z*(v*z^2*(1+z)-1)
    let d := v^2*z^3
    let t := v*z^2*markedF
    t^3+b*t^2+c*t+d = 0 := by
  have h := congrArg (transposeSeries (R:=ℝ)) (series_cubic (X : PowerSeries ℝ))
  dsimp only at h ⊢
  simp only [map_add,map_mul,map_pow,map_sub,map_zero,map_one,transpose_C_X,transpose_X] at h
  rw [← markedF] at h
  linear_combination (1-X)^2*(C (X:PowerSeries ℝ))^3*h

def discMarker (u z : R) : R :=
  let v := 1-u
  let b := 1-v*z*(1+z)
  let h := v*z^2*(1+z)-1
  b^2*h^2-4*v*z*h^3-4*b^3*z-27*v^2*z^4+18*b*v*z^2*h

def general_discriminant (u z : R) :
    let v := 1-u
    let b := 1-v*z*(1+z)
    let c := v*z*(v*z^2*(1+z)-1)
    let d := v^2*z^3
    b^2*c^2-4*c^3-4*b^3*d-27*d^2+18*b*c*d = (v*z)^2*discMarker u z := by
  dsimp [discMarker]; ring

def discMarker_zero (z : R) : discMarker 0 z = discPolynomial z := by
  unfold discMarker discPolynomial revOctic; ring

def discLinear (z : R) : R :=
  12*z^10+32*z^9+30*z^8+30*z^7+30*z^6-18*z^5+28*z^4-10*z^3+8*z^2-2*z

def discMarker_one (z : R) : coeff 1 (discMarker X (C z)) = discLinear z := by
  have hc (j : ℕ) : coeff 1 (j : PowerSeries R) = 0 := by
    rw [← map_natCast (PowerSeries.C (R:=R)) j, coeff_C]; simp
  have h4 := hc 4; have h18 := hc 18; have h27 := hc 27
  norm_num at h4 h18 h27
  simp [h4,h18,h27,discMarker,discLinear,PowerSeries.coeff_one_mul,PowerSeries.coeff_one_pow,
    coeff_C,coeff_X,coeff_one,map_ofNat]
  ring

end OMA.Aux243366

namespace OMA.Aux243366
open PowerSeries

def hensel_cubic {R : Type*} [CommRing R] [Nontrivial R] (b c d : PowerSeries R) (a₀ : R)
    (h0 : a₀^3+constantCoeff b*a₀^2+constantCoeff c*a₀+constantCoeff d = 0)
    (hu : IsUnit (3*a₀^2+2*constantCoeff b*a₀+constantCoeff c)) :
    ∃ a j : PowerSeries R, a^3+b*a^2+c*a+d = 0 ∧
      (3*a^2+2*b*a+c)*j = 1 ∧ constantCoeff a = a₀ := by
  let f : Polynomial (PowerSeries R) := Polynomial.X^3+Polynomial.C b*Polynomial.X^2+
    Polynomial.C c*Polynomial.X+Polynomial.C d
  let I := Ideal.span ({(PowerSeries.X : PowerSeries R)} : Set (PowerSeries R))
  have hm : f.Monic := by dsimp [f]; monicity <;> decide
  have fe (a : PowerSeries R) : f.eval a = a^3+b*a^2+c*a+d := by simp [f]
  have fd (a : PowerSeries R) : f.derivative.eval a = 3*a^2+2*b*a+c := by simp [f];ring
  have hmem : f.eval (C a₀) ∈ I := by
    rw [Ideal.mem_span_singleton, X_dvd_iff,fe]; simpa using h0
  have hunit : IsUnit (f.derivative.eval (C a₀)) := by
    rw [isUnit_iff_constantCoeff,fd]; simpa [map_ofNat] using hu
  obtain ⟨a, ha, he⟩ := HenselianRing.is_henselian f hm (C a₀) hmem (hunit.map (Ideal.Quotient.mk I))
  have hc : constantCoeff a = a₀ := by
    rw [Ideal.mem_span_singleton,X_dvd_iff,map_sub,constantCoeff_C,sub_eq_zero] at he
    exact he
  have hd : IsUnit (3*a^2+2*b*a+c) := by
    rw [isUnit_iff_constantCoeff]; simpa [hc,map_ofNat] using hu
  obtain ⟨j,hj⟩ := isUnit_iff_exists_inv.mp hd
  refine ⟨a,j,?_,hj,hc⟩
  simpa only [Polynomial.IsRoot,fe] using ha

noncomputable def zv : PowerSeries Conv := C zAnalytic
noncomputable def vv : PowerSeries Conv := 1-X
noncomputable def bv : PowerSeries Conv := 1-vv*zv*(1+zv)
noncomputable def cv : PowerSeries Conv := vv*zv*(vv*zv^2*(1+zv)-1)
noncomputable def dv : PowerSeries Conv := vv^2*zv^3
noncomputable def markMap : PowerSeries Conv →+* PowerSeries (PowerSeries ℝ) :=
  PowerSeries.map convergentRing.subtype

def lifted_cubic :
    ∃ a j : PowerSeries Conv, a^3+bv*a^2+cv*a+dv = 0 ∧
      (3*a^2+2*bv*a+cv)*j = 1 ∧ constantCoeff (constantCoeff a).val = -1 ∧
      coeff 1 (constantCoeff a).val = 0 ∧
      ∀ (q : ℝ) (hq : 0 ≤ q) (hqr : q ≤ 0.26), 0 < evalConv q hq hqr (constantCoeff j) := by
  obtain ⟨a₀,j₀,ha,hj,ha0,ha1,hb⟩ := third_data
  have hb0 : constantCoeff bv = 1-zAnalytic-zAnalytic^2 := by simp [bv,vv,zv];ring
  have hc0 : constantCoeff cv = zAnalytic*(zAnalytic^2+zAnalytic^3-1) := by simp [cv,vv,zv]; left; ring
  have hd0 : constantCoeff dv = zAnalytic^3 := by simp [dv,vv,zv]
  obtain ⟨a,j,H,J,az⟩ := hensel_cubic bv cv dv a₀ (by simpa [hb0,hc0,hd0] using ha)
    (isUnit_iff_exists_inv.mpr ⟨j₀, by simpa [hb0,hc0] using hj⟩)
  refine ⟨a,j,H,J,az ▸ ha0,az ▸ ha1,?_⟩
  intro q hq hqr
  have H0 := congrArg constantCoeff J
  simp only [map_mul,map_add,map_pow,map_one,map_ofNat,az,hb0,hc0] at H0
  exact eval_positive_third_inverse hq hqr H0 hb

end OMA.Aux243366

namespace OMA.Aux243366
open PowerSeries Finset

noncomputable def gap (d : ℝ) : Conv := 1-cAnalytic d*zAnalytic
noncomputable def discBundle : PowerSeries Conv := discMarker X zv

def discBundle_const : constantCoeff discBundle = discPolynomial zAnalytic := by
  change constantCoeff (discMarker X (C zAnalytic)) = _
  rw [← discMarker_zero]
  simp [discMarker,map_ofNat]

def discLinear_neg {x : ℝ} (hl : 0.2575 < x) (hu : x < 0.2577) : discLinear x < 0 := by
  have pos : 0 ≤ x := by linarith
  have lower (n : ℕ) : (0.2575:ℝ)^n ≤ x^n := pow_le_pow_left₀ (by norm_num) hl.le n
  have upper (n : ℕ) : x^n ≤ (0.2577:ℝ)^n := pow_le_pow_left₀ pos hu.le n
  unfold discLinear
  linarith only [upper 10,upper 9,upper 8,upper 7,upper 6,lower 5,upper 4,lower 3,upper 2,hl]

def eval_disc_one {ρ : ℝ} (hl : 0.2575 < ρ) (hu : ρ < 0.2577) :
    evalConv ρ (by linarith) (by linarith) (coeff 1 discBundle) < 0 := by
  change evalConv ρ _ _ (coeff 1 (discMarker X (C zAnalytic))) < 0
  rw [discMarker_one]
  simpa [discLinear,map_ofNat,evalConv_z] using discLinear_neg hl hu

def eval_gap {ρ : ℝ} (hp : 0 < ρ) (hqr : ρ ≤ 0.26) :
    evalConv ρ hp.le hqr (gap ρ⁻¹) = 0 := by simp [gap,evalConv_c,evalConv_z,hp.ne']

noncomputable def ampTarget (d : ℝ) (e : Conv) : PowerSeries Conv :=
  PowerSeries.mk (fun n => if n=0 then e^2 else gap d ^ (n-1)*coeff n discBundle)

def amplitude_exists {ρ : ℝ} (e : Conv) (e0 : constantCoeff e.val = 1)
    (eb : normBound 0.26 0.8 (e.val-1)) :
    ∃ B : PowerSeries Conv, B^2 = ampTarget ρ⁻¹ e ∧ constantCoeff B = e := by
  let H := ampTarget ρ⁻¹ e
  have he : IsUnit e := conv_unit_of_bound (by norm_num) (by norm_num) e0 eb
  have h2 : IsUnit (2:Conv) := isUnit_iff_exists_inv.mpr ⟨cAnalytic (1/2),by
    rw [← map_ofNat cAnalytic 2,← map_mul];norm_num⟩
  have h0 : constantCoeff H = e^2 := by simp [H,ampTarget,← coeff_zero_eq_constantCoeff_apply]
  obtain ⟨B,_,hb,_,b0⟩ := hensel_cubic (0:PowerSeries Conv) (-H) 0 e
    (by simp [h0];ring)
    (by simp [h0]; convert h2.mul (he.pow 2) using 1;ring)
  have hb' : B*(B^2-H)=0 := by linear_combination hb
  have hne : B ≠ 0 := by intro h; rw [h,map_zero] at b0; exact he.ne_zero b0.symm
  exact ⟨B, sub_eq_zero.mp ((mul_eq_zero.mp hb').resolve_left hne), b0⟩

def negative_amplitudes (b : ℕ → ℝ) (h0 : 0 < b 0)
    (h1 : ∑ i ∈ range 2, b i * b (1-i) < 0)
    (hmore : ∀ n : ℕ, 2 ≤ n → ∑ i ∈ range (n+1), b i*b (n-i) = 0) :
    ∀ n : ℕ, 0 < n → b n < 0 := by
  intro n; induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    rcases n with _ | _ | n
    · omega
    · norm_num [sum_range_succ] at h1
      by_contra! hb; nlinarith [mul_nonneg h0.le hb]
    · have hm := hmore (n+2) (by omega)
      rw [sum_range_succ, sum_range_succ'] at hm
      have hp : 0 < ∑ i ∈ range (n+1), b (i+1)*b (n+2-(i+1)) := by
        apply sum_pos _ (by simp)
        intro i hi
        have hi' := mem_range.mp hi
        exact mul_pos_of_neg_of_neg (ih _ (by omega) (by omega)) (ih _ (by omega) (by omega))
      simp only [Nat.sub_self,Nat.sub_zero] at hm
      by_contra! hb; nlinarith [mul_nonneg h0.le hb]

def amplitude_signs {ρ : ℝ} (hl : 0.2575 < ρ) (hu : ρ < 0.2577)
    (e : Conv) (eb : normBound 0.26 0.8 (e.val-1)) (B : PowerSeries Conv)
    (he : B^2 = ampTarget ρ⁻¹ e) (h0 : constantCoeff B = e) :
    ∀ n : ℕ, 0<n → evalConv ρ (by linarith) (by linarith) (coeff n B) < 0 := by
  let ev := evalConv ρ (by linarith) (by linarith)
  let b (n : ℕ) := ev (coeff n B)
  have hpos : 0 < b 0 := by
    have hb := evalConv_bound (by linarith : 0 ≤ ρ) (by linarith) (e-1) eb
    change |ev (e-1)| ≤ 0.8 at hb
    rw [map_sub,map_one] at hb
    change 0 < ev (coeff 0 B)
    rw [coeff_zero_eq_constantCoeff_apply,h0]; linarith [(abs_le.mp hb).1]
  have sums (n : ℕ) : (∑ i ∈ range (n+1), b i*b (n-i)) = ev (coeff n (ampTarget ρ⁻¹ e)) := by
    rw [← he, pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i B * coeff j B) n, map_sum]
    simp [b]
  apply negative_amplitudes b hpos
  · rw [sums 1]; simpa [ampTarget,ev] using eval_disc_one hl hu
  · intro n hn
    rw [sums n]; simp [ampTarget, show n ≠ 0 by omega, ev, eval_gap (by linarith : 0<ρ),
      show n-1 ≠ 0 by omega]

end OMA.Aux243366

namespace OMA.Aux243366
open PowerSeries Finset

noncomputable def halfSeries (d : ℝ) := singularSeries d (-1/2)
noncomputable def poleSeries (d : ℝ) := singularSeries d 1

def gap_val (d : ℝ) : (gap d).val = 1-C d*X := rfl
def gap_pole_cancel (d : ℝ) : (gap d).val * poleSeries d = 1 := by
  rw [gap_val,← singular_square,pow_two,poleSeries,← singular_add,← singular_add]
  norm_num [singularSeries]

def half_pole_power (d : ℝ) (k : ℕ) :
    halfSeries d*poleSeries d^k = singularSeries d ((k:ℝ)-1/2) := by
  induction k with
  | zero => simp [halfSeries,neg_div]
  | succ k ih =>
    rw [pow_succ,← mul_assoc,ih,poleSeries,← singular_add]
    push_cast
    congr 1;ring

def cancel_powers {R : Type*} [CommMonoid R] {p q : R} (h : p*q=1) {i k : ℕ} (hi : i ≤ k) :
    p^i * q^k = q^(k-i) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [pow_add,← mul_assoc,← mul_pow,h,one_pow,one_mul,Nat.add_sub_cancel_left]

noncomputable def rootExpansion (d : ℝ) (B : PowerSeries Conv) : PowerSeries (PowerSeries ℝ) :=
  PowerSeries.mk (fun k => (coeff k B).val * halfSeries d * poleSeries d^k)

def markMap_coeff (H : PowerSeries Conv) (n : ℕ) :
    coeff n (markMap H) = (coeff n H).val := by simp [markMap,coeff_map]
def markMap_constant (H : PowerSeries Conv) :
    constantCoeff (markMap H) = (constantCoeff H).val := by
  rw [← coeff_zero_eq_constantCoeff_apply,markMap_coeff,coeff_zero_eq_constantCoeff_apply]

def rootExpansion_square {d : ℝ} {e : Conv}
    (he : (gap d).val * e.val^2 = discPolynomial X) {B : PowerSeries Conv}
    (hB : B^2 = ampTarget d e) : rootExpansion d B ^ 2 = markMap discBundle := by
  let p := (gap d).val
  let q := poleSeries d
  let l := halfSeries d
  have hl : l^2 = p := singular_square d
  have hq : p*q=1 := gap_pole_cancel d
  have hc (n : ℕ) : coeff n (rootExpansion d B ^ 2) = l^2 * q^n * (coeff n (B^2)).val := by
    simp only [pow_two,coeff_mul,rootExpansion,coeff_mk,AddSubmonoidClass.coe_finsetSum,Subring.coe_mul]
    rw [Finset.mul_sum]
    apply sum_congr rfl
    rintro ⟨i,j⟩ hij
    rw [← mem_antidiagonal.mp hij,pow_add]; dsimp [l,q]; ring
  apply PowerSeries.ext; intro n
  rw [hc,markMap_coeff,hB]
  cases n with
  | zero =>
    simp only [ampTarget,coeff_mk,if_true,if_pos rfl,pow_zero,mul_one,Subring.coe_pow,
      coeff_zero_eq_constantCoeff_apply,discBundle_const,hl]
    exact he
  | succ n =>
    simp only [ampTarget,coeff_mk,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,
      Subring.coe_mul,Subring.coe_pow,hl]
    have h : p*q^(n+1)*p^n = 1 := by
      calc
        _ = (p*q)^(n+1) := by rw [mul_pow,pow_succ p];ring
        _ = _ := by rw [hq,one_pow]
    change p*q^(n+1)*(p^n*(coeff (n+1) discBundle).val) = _
    rw [← mul_assoc,h,one_mul]

noncomputable def multiplierCoeff (d : ℝ) (M B : PowerSeries Conv) (k : ℕ) : Conv :=
  ∑ ij ∈ antidiagonal k, coeff ij.1 M * coeff ij.2 B * (gap d)^ij.1

def coeff_mul_rootExpansion (d : ℝ) (M B : PowerSeries Conv) (k : ℕ) :
    coeff k (markMap M * rootExpansion d B) =
      (multiplierCoeff d M B k).val * singularSeries d ((k:ℝ)-1/2) := by
  rw [← half_pole_power,coeff_mul]
  simp only [rootExpansion,coeff_mk,markMap_coeff,multiplierCoeff,
    AddSubmonoidClass.coe_finsetSum,Subring.coe_mul,Subring.coe_pow,sum_mul]
  apply sum_congr rfl
  rintro ⟨i,j⟩ hij
  have hij' := mem_antidiagonal.mp hij
  have hh : (gap d).val^i * poleSeries d^k = poleSeries d^j := by
    rw [cancel_powers (gap_pole_cancel d) (by omega : i ≤ k)]
    congr 1;omega
  rw [← hh];ring

def eval_multiplierCoeff {ρ : ℝ} (hp : 0 < ρ) (hqr : ρ ≤ 0.26) (M B : PowerSeries Conv) (k : ℕ) :
    let ev := evalConv ρ hp.le hqr
    ev (multiplierCoeff ρ⁻¹ M B k) = ev (constantCoeff M)* ev (coeff k B) := by
  dsimp only
  simp only [multiplierCoeff,map_sum,map_mul,map_pow,eval_gap hp hqr]
  rw [sum_eq_single (0,k)]
  · simp [coeff_zero_eq_constantCoeff_apply]
  · rintro ⟨i,j⟩ hij hne
    have h := mem_antidiagonal.mp hij
    have hi : i ≠ 0 := by rintro rfl; simp_all
    simp [hi]
  · simp

end OMA.Aux243366

namespace OMA.Aux243366
open PowerSeries Finset

def map_zv : markMap zv = C (X : PowerSeries ℝ) := by
  simp [markMap,zv,zAnalytic,PowerSeries.map_C]
def map_vv : markMap vv = 1-X := by simp [markMap,vv,PowerSeries.map_X]
def map_disc : markMap discBundle =
    discMarker (X:PowerSeries (PowerSeries ℝ)) (C (X:PowerSeries ℝ)) := by
  simp [markMap,discBundle,zv,zAnalytic,discMarker,PowerSeries.map_C,PowerSeries.map_X,map_ofNat]

def orientation (f a e l : PowerSeries ℝ) (a0 : constantCoeff a = -1)
    (a1 : coeff 1 a = 0) (e0 : constantCoeff e = 1) (l0 : constantCoeff l = 1) :
    (2*(X^2*f)+(1-X*(1+X))+a)*
      (3*a^2+2*(1-X*(1+X))*a+X*(X^2*(1+X)-1)) ≠ X*(e*l) := by
  intro h; have h' := congrArg (coeff (R:=ℝ) 1) h
  norm_num [coeff_one_mul,coeff_one_pow,map_ofNat,coeff_X,coeff_one,a0,a1,e0,l0] at h'

def full_factorization {ρ : ℝ} (hl : 0.2575 < ρ) (hu : ρ < 0.2577) (hp : revOctic ρ = 0) :
    let ev := evalConv ρ (by linarith) (by linarith)
    ∃ A M B : PowerSeries Conv,
      (C (X:PowerSeries ℝ))^2*markedF = markMap A+markMap M*rootExpansion ρ⁻¹ B ∧
      ev (constantCoeff M) < 0 ∧ 0 < ev (coeff 0 B) ∧
      ∀ k : ℕ, 0 < k → ev (coeff k B) < 0 := by
  have ρpos : 0 < ρ := by linarith
  have hqr : ρ ≤ 0.26 := by linarith
  let ev := evalConv ρ ρpos.le hqr
  obtain ⟨e,e0,he,eb⟩ := analytic_discriminant hl hu hp
  obtain ⟨B,hB,b0⟩ := amplitude_exists (ρ:=ρ) e e0 eb
  let W := rootExpansion ρ⁻¹ B
  have hw : W^2=markMap discBundle := rootExpansion_square (d:=ρ⁻¹) he hB
  obtain ⟨a,j,ha,hj,ac,al,jpos⟩ := lifted_cubic
  let z := C (X:PowerSeries ℝ)
  let u := (X:PowerSeries (PowerSeries ℝ))
  let v := 1-u
  let b := 1-v*z*(1+z)
  let c := v*z*(v*z^2*(1+z)-1)
  let d := v^2*z^3
  let t := v*z^2*markedF
  let α := markMap a
  let J := markMap j
  let der := 3*α^2+2*b*α+c
  have mb : markMap bv = b := by simp [bv,map_vv,map_zv,b,v,u,z]
  have mc : markMap cv = c := by simp [cv,map_vv,map_zv,c,v,u,z]
  have md : markMap dv = d := by simp [dv,map_vv,map_zv,d,v,u,z]
  have hα : α^3+b*α^2+c*α+d=0 := by
    simpa only [map_add,map_mul,map_pow,map_zero,mb,mc,md] using congrArg markMap ha
  have hJ : der*J=1 := by
    simpa only [map_add,map_mul,map_pow,map_ofNat,map_one,mb,mc] using congrArg markMap hj
  have ht : t^3+b*t^2+c*t+d=0 := marked_cubic
  have hne : t ≠ α := by
    intro hh; have h1 := congrArg constantCoeff hh
    have h2 := congrArg constantCoeff h1
    simp [t,v,z,u,α,markMap_constant,ac] at h2
  have hdis := cubic_discriminant_identity hα ht hne
  rw [general_discriminant u z,← map_disc,← hw,← mul_pow] at hdis
  have hor : (2*t+b+α)*der = -(v*z*W) := by
    apply (sq_eq_sq_iff_eq_or_eq_neg.mp hdis).resolve_left
    intro hh
    have h0 := congrArg constantCoeff hh
    have w0 : constantCoeff W = e.val*halfSeries ρ⁻¹ := by
      change constantCoeff (rootExpansion ρ⁻¹ B) = _
      rw [← coeff_zero_eq_constantCoeff_apply]
      simp [rootExpansion,coeff_zero_eq_constantCoeff_apply,b0]
    simp only [t,v,u,z,b,c,α,der,map_add,map_mul,map_pow,map_one,map_sub,map_ofNat,
      constantCoeff_X, constantCoeff_C, sub_zero, one_mul, markMap_constant, w0] at h0
    exact (orientation (constantCoeff markedF) (constantCoeff a).val e.val _
      ac al e0 (singular_one _)) h0
  obtain ⟨vI,iv⟩ := isUnit_iff_exists_inv.mp (isUnit_iff_constantCoeff.mpr
    (by simp [vv] : IsUnit (constantCoeff vv)))
  have iv' : v * markMap vI = 1 := by simpa only [map_mul,map_one,map_vv] using congrArg markMap iv
  let q := C (cAnalytic (1/2))
  let A := -q*vI*(bv+a)
  let M := -q*zv*j
  have half : (2:PowerSeries Conv)*q = 1 := by
    have hh : (2:Conv)*cAnalytic (1/2)=1 := by
      rw [← map_ofNat cAnalytic 2,← map_mul]; norm_num
    simpa [q,map_ofNat] using congrArg (PowerSeries.C (R:=Conv)) hh
  have half' : 2*markMap q = 1 := by simpa only [map_mul,map_ofNat,map_one] using congrArg markMap half
  have hbpos : 0 < ev (coeff 0 B) := by
    have eh := evalConv_bound ρpos.le hqr (e-1) eb
    change |ev (e-1)| ≤ 0.8 at eh
    rw [map_sub,map_one] at eh
    rw [coeff_zero_eq_constantCoeff_apply,b0]; linarith [(abs_le.mp eh).1]
  refine ⟨A,M,B,?_,?_,hbpos,amplitude_signs hl hu e eb B hB b0⟩
  · change z^2*markedF = markMap A+markMap M*W
    simp only [A,M,map_mul,map_neg,map_add,mb,map_zv]
    change z^2*markedF = -markMap q*markMap vI*(b+α)+(-markMap q*z*J)*W
    change (2*(v*z^2*markedF)+b+α)*der = -(v*z*W) at hor
    linear_combination markMap q * markMap vI * J * hor
      - markMap q * markMap vI * (2*(v*z^2*markedF)+b+α) * hJ
      - markMap q * (2*z^2*markedF + z*J*W) * iv'
      - z^2*markedF * half'
  · change ev (constantCoeff M) < 0
    simp only [M,q,zv,map_mul,map_neg,constantCoeff_C,ev,evalConv_c,evalConv_z]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) ρpos) (jpos ρ ρpos.le hqr)

end OMA.Aux243366

namespace OMA.Aux243366
open PowerSeries Filter Topology OMA.S_oeis_a243366

def all_columns {ρ : ℝ} (hl : 0.2575 < ρ) (hu : ρ < 0.2577) (hp : revOctic ρ = 0) (k : ℕ) :
    ∃ c : ℝ, 0 < c ∧
      Tendsto (fun n : ℕ => (T n k:ℝ)/(c*(ρ⁻¹)^n*(n:ℝ)^((k:ℝ)-3/2))) atTop (𝓝 1) := by
  have ρpos : 0 < ρ := by linarith
  have hqr : ρ < 0.26 := by linarith
  let ev := evalConv ρ ρpos.le hqr.le
  obtain ⟨A,M,B,hF,hM,hBp,hB⟩ := full_factorization hl hu hp
  let b := multiplierCoeff ρ⁻¹ M B k
  let s := (k:ℝ)-1/2
  have hs' (m : ℕ) : s ≠ -m := by
    intro he
    have h : ((2*(k+m):ℕ):ℝ)=1 := by push_cast; dsimp [s] at he; linarith
    have h' : 2*(k+m)=1 := by exact_mod_cast h
    omega
  have hlead : 0 < ev b*(Real.Gamma s)⁻¹ := by
    rw [show ev b = ev (constantCoeff M)*ev (coeff k B) from eval_multiplierCoeff ρpos hqr.le M B k]
    by_cases hk : k = 0
    · subst k
      have hg : Real.Gamma s < 0 := by
        have h := Real.Gamma_add_one (by norm_num : (-1/2:ℝ) ≠ 0)
        have h' := Real.Gamma_pos_of_pos (by norm_num : (0:ℝ)<1/2)
        norm_num [s] at h ⊢; linarith
      exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hM hBp) (inv_lt_zero.mpr hg)
    · have hk' : 0 < k := Nat.pos_of_ne_zero hk
      have hs : 0 < s := by
        have hh : (1:ℝ) ≤ k := by exact_mod_cast hk'
        dsimp [s];linarith
      exact mul_pos (mul_pos_of_neg_of_neg hM (hB k hk')) (inv_pos.mpr (Real.Gamma_pos_of_pos hs))
  have hcoeff := congrArg (coeff k) hF
  rw [← map_pow (PowerSeries.C (R:=PowerSeries ℝ)),coeff_C_mul,map_add,markMap_coeff,
    coeff_mul_rootExpansion] at hcoeff
  have h := scaled_transfer ρpos hqr (coeff k A) b s hs'
  change X^2*coeff k markedF=(coeff k A).val+b.val*singularSeries ρ⁻¹ s at hcoeff
  rw [← hcoeff] at h
  have hh := unshift_limit (inv_pos.mpr ρpos) (coeff k markedF) 2 h
  let c := ev b*(Real.Gamma s)⁻¹*(ρ⁻¹)^2
  have hc : 0 < c := mul_pos hlead (by positivity)
  refine ⟨c,hc,?_⟩
  have hf := hh.div_const c
  change Tendsto _ _ (𝓝 (c/c)) at hf
  rw [div_self hc.ne'] at hf
  apply hf.congr
  intro n
  rw [marked_coeff]
  rw [show s-1 = (k:ℝ)-3/2 by dsimp [s];ring]
  ring

end OMA.Aux243366

theorem OMA.solution : type_of% @OMA.S_oeis_a243366.main := by
  obtain ⟨ρ,hl,hu,hp,hd,hd',he⟩ := OMA.Aux243366.choose_rho
  exact ⟨ρ⁻¹,hd,hd',he,OMA.Aux243366.all_columns hl hu hp⟩
