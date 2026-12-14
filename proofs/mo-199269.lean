import OMAStatements.S_mo_199269

open Finset SimpleGraph
namespace OMA.S_mo_199269

abbrev Vtx (n : ℕ) := Fin n → Bool

def cube (n : ℕ) : SimpleGraph (Vtx n) where
  Adj x y := hammingDist x y = 1
  symm := by
    constructor
    intro x y h
    exact (hammingDist_comm y x).trans h
  loopless := by
    constructor
    intro x h
    simp at h

def turn (a b : Bool) : ℕ := if a = b then 0 else 1

theorem turn_triangle (a b c : Bool) : turn a c ≤ turn a b + turn b c := by
  cases a <;> cases b <;> cases c <;> decide

def sc (l : List Bool) : ℕ := (List.zipWith turn l l.tail).sum

@[simp] theorem sc_cons_cons (a b : Bool) (l : List Bool) :
    sc (a::b::l) = turn a b + sc (b::l) := rfl

theorem sc_cons_le (a : Bool) (l : List Bool) : sc l ≤ sc (a::l) := by
  cases l with
  | nil => exact Nat.zero_le _
  | cons b l => simp

theorem sc_append_one (l : List Bool) (b : Bool) : sc l ≤ sc (l ++ [b]) := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    cases l with
    | nil => exact Nat.zero_le _
    | cons u l => simpa using Nat.add_le_add_left ih (turn a u)

def pc (a : Bool) (l : List Bool) (b : Bool) : ℕ := sc (a :: (l ++ [b]))

@[simp] theorem pc_nil (a b : Bool) : pc a [] b = turn a b := by simp [pc, sc]
@[simp] theorem pc_cons (a c : Bool) (l : List Bool) (b : Bool) : pc a (c::l) b = turn a c + pc c l b := rfl

theorem pc_append (a b c : Bool) (l m : List Bool) : pc a (l ++ m) c ≤ pc a l b + pc b m c := by
  induction l generalizing a with
  | nil =>
    cases m with
    | nil => simpa using turn_triangle a b c
    | cons d m =>
      simp only [List.nil_append, pc_nil, pc_cons]
      have := turn_triangle a b d
      omega
  | cons d l ih =>
    simp only [List.cons_append, pc_cons]
    have := ih d
    omega

def labels {n : ℕ} (c : Sym2 (Vtx n) → Bool) {x y : Vtx n} (w : (cube n).Walk x y) : List Bool :=
  w.darts.map fun d => c d.edge

theorem labels_append {n : ℕ} (c : Sym2 (Vtx n) → Bool) {x y z : Vtx n}
    (w : (cube n).Walk x y) (q : (cube n).Walk y z) :
    labels c (w.append q) = labels c w ++ labels c q := by
  simp [labels, Walk.darts_append]

def flip {n : ℕ} (x : Vtx n) (i : Fin n) : Vtx n := fun j => if j = i then !x j else x j

@[simp] theorem flip_same {n : ℕ} (x : Vtx n) (i : Fin n) : flip x i i = !x i := by simp [flip]
@[simp] theorem flip_ne {n : ℕ} (x : Vtx n) (i j : Fin n) (h : j ≠ i) : flip x i j = x j := by simp [flip,h]
@[simp] theorem flip_flip {n : ℕ} (x : Vtx n) (i : Fin n) : flip (flip x i) i = x := by
  funext j
  by_cases h : j = i
  · subst j; simp
  · simp [h]

def flipE {n : ℕ} (i : Fin n) : Equiv.Perm (Vtx n) := (show Function.Involutive (fun x => flip x i) from fun x => flip_flip x i).toPerm _

theorem adj_flip {n : ℕ} (x : Vtx n) (i : Fin n) : (cube n).Adj x (flip x i) := by
  have he : (Finset.univ.filter fun j => x j ≠ flip x i j) = {i} := by
    ext j
    by_cases h : j = i
    · subst j; cases hx : x i <;> simp [hx]
    · simp [h]
  change hammingDist x (flip x i) = 1
  simp [hammingDist, he]

theorem cube_walk {n : ℕ} (x y : Vtx n) : Nonempty ((cube n).Walk x y) := by
  classical
  generalize hk : hammingDist x y = k
  induction k using Nat.strong_induction_on generalizing x with
  | h k ih =>
    by_cases hxy : x = y
    · subst y; exact ⟨.nil⟩
    have hex : ∃ i, x i ≠ y i := by
      by_contra! h
      exact hxy (funext h)
    obtain ⟨i, hi⟩ := hex
    have he : (Finset.univ.filter fun j => flip x i j ≠ y j) =
        (Finset.univ.filter fun j => x j ≠ y j).erase i := by
      ext j
      by_cases hj : j = i
      · subst j; cases hx : x i <;> cases hy : y i <;> simp_all
      · simp [hj]
    have hl : hammingDist (flip x i) y < k := by
      rw [← hk, hammingDist, hammingDist, he]
      exact Finset.card_erase_lt_of_mem (by simp [hi])
    obtain ⟨w⟩ := ih _ hl _ rfl
    exact ⟨.cons (adj_flip x i) w⟩

def ec {n : ℕ} (c : Sym2 (Vtx n) → Bool) (y : Vtx n) (i : Fin n) : Bool :=
  c s(y, flip y i)

@[simp] theorem ec_flip {n : ℕ} (c : Sym2 (Vtx n) → Bool) (y : Vtx n) (i : Fin n) :
    ec c (flip y i) i = ec c y i := by
  simp only [ec, flip_flip]
  exact congrArg c Sym2.eq_swap

noncomputable def distC {n : ℕ} (c : Sym2 (Vtx n) → Bool) (x y : Vtx n) (b : Bool) : ℕ :=
  sInf {k | ∃ w : (cube n).Walk x y, pc false (labels c w) b = k}

theorem distC_le {n : ℕ} (c : Sym2 (Vtx n) → Bool) {x y : Vtx n} (b : Bool) (w : (cube n).Walk x y) :
    distC c x y b ≤ pc false (labels c w) b := by
  exact Nat.sInf_le ⟨w, rfl⟩

theorem distC_ex {n : ℕ} (c : Sym2 (Vtx n) → Bool) (x y : Vtx n) (b : Bool) :
    ∃ w : (cube n).Walk x y, pc false (labels c w) b = distC c x y b := by
  obtain ⟨w⟩ := cube_walk x y
  have hn : ({k | ∃ q : (cube n).Walk x y, pc false (labels c q) b = k} : Set ℕ).Nonempty := ⟨_, w, rfl⟩
  exact Nat.sInf_mem hn

@[simp] theorem distC_self {n : ℕ} (c : Sym2 (Vtx n) → Bool) (x : Vtx n) : distC c x x false = 0 := by
  have h := distC_le c false (Walk.nil : (cube n).Walk x x)
  simpa [labels, turn] using h

theorem distC_triangle {n : ℕ} (c : Sym2 (Vtx n) → Bool) (x y z : Vtx n) :
    distC c x z false ≤ distC c x y false + distC c y z false := by
  obtain ⟨w, hw⟩ := distC_ex c x y false
  obtain ⟨q, hq⟩ := distC_ex c y z false
  refine (distC_le c false (w.append q)).trans ?_
  rw [labels_append, ← hw, ← hq]
  exact pc_append _ _ _ _ _

theorem distC_change {n : ℕ} (c : Sym2 (Vtx n) → Bool) (x y : Vtx n) (b d : Bool) :
    distC c x y d ≤ distC c x y b + 1 := by
  obtain ⟨w, hw⟩ := distC_ex c x y b
  have h := pc_append false b d (labels c w) []
  simp only [List.append_nil, pc_nil, hw] at h
  exact (distC_le c d w).trans (h.trans (Nat.add_le_add_left (by simp [turn]; split <;> decide) _))

theorem distC_move_le {n : ℕ} (c : Sym2 (Vtx n) → Bool) (x y : Vtx n) (i : Fin n) :
    distC c x (flip y i) (ec c y i) ≤ distC c x y (ec c y i) := by
  obtain ⟨w, hw⟩ := distC_ex c x y (ec c y i)
  let q : (cube n).Walk y (flip y i) := .cons (adj_flip y i) .nil
  have hq : labels c q = [ec c y i] := rfl
  have h := pc_append false (ec c y i) (ec c y i) (labels c w) (labels c q)
  rw [hw] at h
  simp only [hq, pc_cons, pc_nil, turn, if_true, Nat.add_zero] at h
  exact (distC_le c _ (w.append q)).trans (by rwa [labels_append, hq])

theorem distC_move {n : ℕ} (c : Sym2 (Vtx n) → Bool) (x y : Vtx n) (i : Fin n) :
    distC c x (flip y i) (ec c y i) = distC c x y (ec c y i) := by
  exact le_antisymm (distC_move_le c x y i) (by simpa using distC_move_le c x (flip y i) i)

lemma cube_adj_imp {n : ℕ} {x y : Vtx n} (h : (cube n).Adj x y) : Adj x y := h

lemma support_chain {n : ℕ} {x y : Vtx n} (w : (cube n).Walk x y) : w.support.IsChain Adj := by
  induction w with
  | nil => simp
  | @cons a b c h w ih =>
    cases w <;> simp_all [Walk.support, cube_adj_imp]

lemma support_head {n : ℕ} {x y : Vtx n} (w : (cube n).Walk x y) : w.support.head? = some x := by
  cases w <;> rfl

lemma support_labels {n : ℕ} (c : Sym2 (Vtx n) → Bool) {x y : Vtx n} (w : (cube n).Walk x y) :
    (w.support.zip w.support.tail).map (fun e => c s(e.1,e.2)) = labels c w := by
  induction w with
  | nil => rfl
  | @cons a b d h w ih =>
    cases w <;> exact congrArg (List.cons (c s(a,b))) ih

lemma sc_count (l : List Bool) : (l.zip l.tail).countP (fun p => decide (p.1 ≠ p.2)) = sc l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l =>
      change ((a,b) :: ((b::l).zip l)).countP (fun p => decide (p.1 ≠ p.2)) = _
      rw [List.countP_cons, sc_cons_cons, ← ih]
      by_cases h : a = b <;> simp [turn,h,Nat.add_comm]

theorem min_le_distC {n : ℕ} (σ : Equiv.Perm (Q n)) (c : Sym2 (Q n) → Bool) (x : Q n) :
    D σ c x ≤ distC c x (σ x) false := by
  obtain ⟨w, hw⟩ := distC_ex c x (σ x) false
  have hh : changes c w.support ∈ {k | ∃ l : List (Q n), l.head? = some x ∧ l.getLast? = some (σ x) ∧ l.IsChain Adj ∧ changes c l = k} := by
    refine ⟨w.support, support_head w, ?_, support_chain w, rfl⟩
    rw [List.getLast?_eq_some_getLast w.support_ne_nil, Walk.getLast_support]
  refine (Nat.sInf_le hh).trans ?_
  rw [← hw, changes, support_labels, sc_count, pc]
  exact (sc_append_one _ _).trans (sc_cons_le _ _)

noncomputable def bw (t : ℝ) (a b : Bool) : ℝ := if b = a then 1 - t^2/2 else t^2/2
noncomputable def bw' (t : ℝ) (a b : Bool) : ℝ := if b = a then -t else t
noncomputable def W {n : ℕ} (y x : Vtx n) (t : ℝ) : ℝ := ∏ i, bw t (y i) (x i)
noncomputable def R (t : ℝ) (a b : Bool) : ℝ := bw' t a b / bw t a b

theorem bw_sum (t : ℝ) (a : Bool) : ∑ b, bw t a b = 1 := by
  cases a <;> simp [bw]

theorem bw_pos {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (a b : Bool) : 0 < bw t a b := by
  have ht2 : t^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr ht') (show 0 ≤ 1+t by positivity)]
  unfold bw
  split <;> nlinarith [sq_pos_of_pos ht]

theorem R_center {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (a : Bool) :
    ∑ b, bw t a b * R t a b = 0 := by
  have e (b : Bool) : bw t a b * R t a b = bw' t a b := by
    unfold R
    field_simp [(bw_pos ht ht' a b).ne']
  simp only [e]
  cases a <;> simp [bw']

theorem R_var {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (a : Bool) :
    ∑ b, bw t a b * R t a b ^ 2 ≤ 4 := by
  have ht2 : t^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr ht') (show 0 ≤ 1+t by positivity)]
  have h1 : 0 < t^2/2 := by positivity
  have h2 : 0 < 1-t^2/2 := by linarith
  have hh : (1 - t^2/2) * (-t / (1 - t^2/2))^2 + (t^2/2) * (t / (t^2/2))^2 ≤ 4 := by
    have e1 : (1 - t^2/2) * (-t / (1 - t^2/2))^2 = t^2 / (1 - t^2/2) := by field_simp
    have e2 : (t^2/2) * (t / (t^2/2))^2 = 2 := by field_simp
    rw [e1, e2]
    have h3 : t^2 / (1 - t^2/2) ≤ 2 := (div_le_iff₀ h2).2 (by linarith)
    linarith
  cases a <;> simp only [Fintype.sum_bool, bw, R, bw', Bool.false_eq_true, Bool.true_eq_false,
    if_false, if_true] <;> first | exact hh | simpa only [add_comm] using hh

set_option maxHeartbeats 1000000 in
theorem W_prod {n : ℕ} (y : Vtx n) (t : ℝ) (s : Finset (Fin n)) (f : Fin n → Bool → ℝ) :
    ∑ x : Vtx n, W y x t * ∏ i ∈ s, f i (x i) = ∏ i ∈ s, ∑ b, bw t (y i) b * f i b := by
  let g := fun i (b : Bool) => if i ∈ s then f i b else 1
  have es : (univ : Finset (Fin n)).filter (fun i => i ∈ s) = s := by ext i; simp
  have eq : ∀ x : Vtx n, (∏ i, g i (x i)) = ∏ i ∈ s, f i (x i) := by
    intro x
    rw [← es]
    simp only [Finset.prod_filter, g]
  calc
    _ = ∑ x : Vtx n, ∏ i, (bw t (y i) (x i) * g i (x i)) := by simp only [Finset.prod_mul_distrib, W, eq]
    _ = ∏ i, ∑ b, bw t (y i) b * g i b := (Fintype.prod_sum (κ := fun _ : Fin n => Bool) (fun i b => bw t (y i) b * g i b)).symm
    _ = _ := by
      have hh : ∀ i, (∑ b, bw t (y i) b * g i b) = if i ∈ s then ∑ b, bw t (y i) b * f i b else 1 := by
        intro i
        by_cases hi : i ∈ s
        · simp only [g, hi, if_true]
        · simp only [g, hi, if_false, mul_one, bw_sum]
      simp only [hh]
      rw [← Finset.prod_filter, es]

theorem W_sum {n : ℕ} (y : Vtx n) (t : ℝ) : ∑ x : Vtx n, W y x t = 1 := by
  simpa using W_prod y t ∅ (fun _ _ => 1)

theorem W_var {n : ℕ} (y : Vtx n) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (s : Finset (Fin n)) :
    ∑ x : Vtx n, W y x t * (∑ i ∈ s, R t (y i) (x i))^2 ≤ 4 * n := by
  classical
  let r := fun (x : Vtx n) (i : Fin n) => R t (y i) (x i)
  have hcross (i j : Fin n) (hij : i ≠ j) : ∑ x : Vtx n, W y x t * (r x i * r x j) = 0 := by
    simpa only [r, Finset.prod_insert (Finset.notMem_singleton.mpr hij), Finset.prod_singleton,
      R_center ht ht', mul_zero] using W_prod y t {i,j} (fun k => R t (y k))
  have hdiag (i : Fin n) : ∑ x : Vtx n, W y x t * (r x i * r x i) ≤ 4 := by
    have e := W_prod y t {i} (fun k b => R t (y k) b ^ 2)
    simp only [Finset.prod_singleton] at e
    simpa only [r, pow_two] using e.trans_le (R_var ht ht' (y i))
  change (∑ x : Vtx n, W y x t * (∑ i ∈ s, r x i)^2) ≤ _
  simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := univ) (t := s)]
  simp_rw [Finset.sum_comm (s := univ) (t := s)]
  rw [Finset.sum_comm (s := s) (t := s)]
  have hh : ∀ i ∈ s, (∑ j ∈ s, ∑ x : Vtx n, W y x t * (r x i * r x j)) ≤ 4 := by
    intro i hi
    rw [Finset.sum_eq_single_of_mem i hi (fun j _ hji => hcross i j (Ne.symm hji))]
    exact hdiag i
  have hc : s.card ≤ n := by simpa using Finset.card_le_univ s
  have hcr : (s.card : ℝ) ≤ n := by exact_mod_cast hc
  calc
    _ ≤ ∑ _i ∈ s, (4 : ℝ) := Finset.sum_le_sum hh
    _ = (s.card : ℝ) * 4 := by simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ) * 4 := mul_le_mul_of_nonneg_right hcr (by norm_num)
    _ = _ := mul_comm _ _

theorem W_nonneg {n : ℕ} (y x : Vtx n) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) : 0 ≤ W y x t :=
  Finset.prod_nonneg fun _ _ => (bw_pos ht ht' _ _).le

theorem W_abs {n : ℕ} (y : Vtx n) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (s : Finset (Fin n)) :
    ∑ x : Vtx n, W y x t * |∑ i ∈ s, R t (y i) (x i)| ≤ 2 * Real.sqrt n := by
  let v := fun x : Vtx n => ∑ i ∈ s, R t (y i) (x i)
  change (∑ x : Vtx n, W y x t * |v x|) ≤ _
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (univ : Finset (Vtx n))
    (r := fun x => W y x t * |v x|) (f := fun x => W y x t) (g := fun x => W y x t * v x ^ 2)
    (fun x _ => W_nonneg y x ht ht') (fun x _ => mul_nonneg (W_nonneg y x ht ht') (sq_nonneg _))
    (fun x _ => by rw [mul_pow, sq_abs]; exact le_of_eq (by ring))
  rw [W_sum, one_mul] at h
  have hv : (∑ x : Vtx n, W y x t * |v x|)^2 ≤ 4 * n := h.trans (W_var y ht ht' s)
  have hnn : 0 ≤ ∑ x : Vtx n, W y x t * |v x| := Finset.sum_nonneg fun x _ =>
    mul_nonneg (W_nonneg y x ht ht') (abs_nonneg _)
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ n by positivity)
  nlinarith [Real.sqrt_nonneg (n : ℝ)]

noncomputable def K {n : ℕ} (y x : Vtx n) (t : ℝ) (i : Fin n) : ℝ :=
  bw' t (y i) (x i) * ∏ j ∈ univ.erase i, bw t (y j) (x j)

theorem K_flip {n : ℕ} (y x : Vtx n) (t : ℝ) (i : Fin n) : K (flip y i) x t i = - K y x t i := by
  unfold K
  have he : (∏ j ∈ univ.erase i, bw t (flip y i j) (x j)) = ∏ j ∈ univ.erase i, bw t (y j) (x j) := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [flip_ne _ _ _ (Finset.ne_of_mem_erase hj)]
  rw [he, ← neg_mul, flip_same]
  congr 1
  cases y i <;> cases x i <;> simp [bw']

theorem K_eq {n : ℕ} (y x : Vtx n) (t : ℝ) (i : Fin n) (h : bw t (y i) (x i) ≠ 0) :
    K y x t i = W y x t * R t (y i) (x i) := by
  unfold K W R
  rw [← Finset.mul_prod_erase univ _ (mem_univ i)]
  field_simp

theorem bw_deriv (t : ℝ) (a b : Bool) : HasDerivAt (fun s => bw s a b) (bw' t a b) t := by
  have hh : HasDerivAt (fun s : ℝ => s^2/2) t t := by
    have h := ((hasDerivAt_id t).pow 2).div_const 2
    simpa [id, pow_one] using h
  by_cases h : b = a
  · simpa [bw, bw', h] using hh.const_sub 1
  · simpa [bw, bw', h] using hh

theorem W_deriv {n : ℕ} (y x : Vtx n) (t : ℝ) : HasDerivAt (W y x) (∑ i, K y x t i) t := by
  unfold W K
  simpa only [smul_eq_mul, mul_comm] using HasDerivAt.fun_finsetProd (u := (univ : Finset (Fin n))) (fun i _ => bw_deriv t (y i) (x i))

noncomputable def F {n : ℕ} (d : Vtx n → Vtx n → Bool → ℝ) (t : ℝ) : ℝ :=
  ∑ y, ∑ x, W y x t * d x y false

theorem F_deriv {n : ℕ} (d : Vtx n → Vtx n → Bool → ℝ) (t : ℝ) :
    HasDerivAt (F d) (∑ y, ∑ x, ∑ i, K y x t i * d x y false) t := by
  unfold F
  simp only [← Finset.sum_mul]
  exact HasDerivAt.fun_sum (fun y _ => HasDerivAt.fun_sum (fun x _ => (W_deriv y x t).mul_const _))

theorem F_cancel {n : ℕ} (d : Vtx n → Vtx n → Bool → ℝ) (c : Vtx n → Fin n → Bool)
    (hc : ∀ x y i, d x (flip y i) (c (flip y i) i) = d x y (c y i)) (t : ℝ) :
    ∑ y, ∑ x, ∑ i, K y x t i * d x y (c y i) = 0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  let f := fun y => K y x t i * d x y (c y i)
  have he : ∑ y, f (flip y i) = ∑ y, f y := Equiv.sum_comp (flipE i) f
  have hn : ∀ y, f (flip y i) = - f y := by intro y; simp [f, K_flip, hc]
  simp only [hn, Finset.sum_neg_distrib] at he
  change ∑ y, f y = 0
  linarith

theorem F_zero {n : ℕ} (d : Vtx n → Vtx n → Bool → ℝ) (hd : ∀ x, d x x false = 0) : F d 0 = 0 := by
  unfold F
  apply Finset.sum_eq_zero
  intro y _
  apply Finset.sum_eq_zero
  intro x _
  by_cases h : x = y
  · subst x; simp [hd]
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! hn
      exact h (funext hn)
    have hk : W y x 0 = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [bw, hi]
    simp [hk]

theorem W_one {n : ℕ} (y x : Vtx n) : W y x 1 = (Fintype.card (Vtx n) : ℝ)⁻¹ := by
  have h (i : Fin n) : bw 1 (y i) (x i) = 2⁻¹ := by unfold bw; split <;> norm_num
  simp [W, h]

theorem F_bound {n : ℕ} (d : Vtx n → Vtx n → Bool → ℝ) (hd : ∀ x, d x x false = 0)
    (B : ℝ) (hB : ∀ t : ℝ, 0 < t → t < 1 → (∑ y, ∑ x, ∑ i, K y x t i * d x y false) ≤ B) : F d 1 ≤ B := by
  obtain ⟨t, ht, he⟩ := exists_deriv_eq_slope (F d) (show (0 : ℝ) < 1 by norm_num)
    (fun t _ => (F_deriv d t).continuousAt.continuousWithinAt)
    (fun t _ => (F_deriv d t).differentiableAt.differentiableWithinAt)
  rw [(F_deriv d t).deriv, F_zero d hd] at he
  have hh := hB t ht.1 ht.2
  linarith [show (∑ y, ∑ x, ∑ i, K y x t i * d x y false) = F d 1 by simpa using he]

set_option maxHeartbeats 1000000 in
theorem F_speed {n : ℕ} (d : Vtx n → Vtx n → Bool → ℝ) (c : Vtx n → Fin n → Bool)
    (hc : ∀ x y i, d x (flip y i) (c (flip y i) i) = d x y (c y i))
    (hd : ∀ x y, |d x y false - d x y true| ≤ 1) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    (∑ y, ∑ x, ∑ i, K y x t i * d x y false) ≤ Fintype.card (Vtx n) * (2 * Real.sqrt n) := by
  classical
  have hcancel := F_cancel d c hc t
  have he : (∑ y, ∑ x, ∑ i, K y x t i * (d x y false - d x y (c y i))) =
      ∑ y, ∑ x, ∑ i, K y x t i * d x y false := by
    simp only [mul_sub, Finset.sum_sub_distrib, hcancel, sub_zero]
  have hconst : (∑ _y : Vtx n, 2 * Real.sqrt n) = (Fintype.card (Vtx n) : ℝ) * (2 * Real.sqrt n) := by
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  rw [← he, ← hconst]
  apply Finset.sum_le_sum
  intro y _
  let s : Finset (Fin n) := univ.filter (fun i => c y i = true)
  refine le_trans (Finset.sum_le_sum (fun x _ => ?_)) (W_abs y ht ht' s)
  have hx : (∑ i, K y x t i * (d x y false - d x y (c y i))) =
      W y x t * ((∑ i ∈ s, R t (y i) (x i)) * (d x y false - d x y true)) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    simp only [s, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    rw [K_eq y x t i (bw_pos ht ht' _ _).ne']
    cases c y i <;> simp [mul_assoc]
  rw [hx]
  apply mul_le_mul_of_nonneg_left _ (W_nonneg y x ht ht')
  exact (le_abs_self _).trans (by rw [abs_mul]; simpa using mul_le_mul_of_nonneg_left (hd x y) (abs_nonneg (∑ i ∈ s, R t (y i) (x i))))

theorem pairing_sum {n : ℕ} (d : Vtx n → Vtx n → Bool → ℝ) (pair : Equiv.Perm (Vtx n))
    (htri : ∀ x y z, d x z false ≤ d x y false + d y z false) :
    (∑ x, d x (pair x) false) ≤ 2 * F d 1 := by
  let N : ℝ := Fintype.card (Vtx n)
  have hN : 0 < N := by
    change 0 < (Fintype.card (Vtx n) : ℝ)
    exact_mod_cast (Fintype.card_pos (α := Vtx n))
  have hpt (y : Vtx n) : (∑ x, d x (pair x) false) ≤ (∑ x, d x y false) + ∑ x, d y x false := by
    rw [← Equiv.sum_comp pair (fun x => d y x false), ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun x _ => htri x y (pair x)
  have hs := Finset.sum_le_sum (s := (univ : Finset (Vtx n))) (fun y _ => hpt y)
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Finset.sum_add_distrib] at hs
  rw [Finset.sum_comm (f := fun y x => d y x false)] at hs
  change N * (∑ x, d x (pair x) false) ≤ _ at hs
  have hF : F d 1 = N⁻¹ * ∑ y, ∑ x, d x y false := by
    simp only [F, W_one, Finset.mul_sum, N]
  rw [hF]
  calc
    _ = N⁻¹ * (N * ∑ x, d x (pair x) false) := by rw [← mul_assoc, inv_mul_cancel₀ hN.ne', one_mul]
    _ ≤ N⁻¹ * ((∑ y, ∑ x, d x y false) + ∑ y, ∑ x, d x y false) :=
      mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hN.le)
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
theorem avg_le {n : ℕ} (pair : Equiv.Perm (Vtx n)) (color : Sym2 (Vtx n) → Bool) :
    (∑ x, (D pair color x : ℝ)) / 2^n ≤ 4 * Real.sqrt n := by
  let d : Vtx n → Vtx n → Bool → ℝ := fun x y b => distC color x y b
  have hfd : F d 1 ≤ Fintype.card (Vtx n) * (2 * Real.sqrt n) := by
    apply F_bound d (by intro x; simp [d])
    intro t ht ht'
    apply F_speed d (ec color) _ _ ht ht'.le
    · intro x y i
      rw [ec_flip]
      dsimp only [d]
      exact_mod_cast distC_move color x y i
    · intro x y
      have h1 : d x y false ≤ d x y true + 1 := by dsimp only [d]; exact_mod_cast distC_change color x y true false
      have h2 : d x y true ≤ d x y false + 1 := by dsimp only [d]; exact_mod_cast distC_change color x y false true
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hpair := pairing_sum d pair (fun x y z => by dsimp only [d]; exact_mod_cast distC_triangle color x y z)
  have hN : (Fintype.card (Vtx n) : ℝ) = 2^n := by simp [Vtx]
  rw [← hN]
  apply (div_le_iff₀ (show 0 < (Fintype.card (Vtx n) : ℝ) by rw [hN]; positivity)).2
  calc
    _ ≤ ∑ x, d x (pair x) false := Finset.sum_le_sum fun x _ => by dsimp only [d]; exact_mod_cast min_le_distC pair color x
    _ ≤ 2 * F d 1 := hpair
    _ ≤ 2 * ((Fintype.card (Vtx n) : ℝ) * (2 * Real.sqrt n)) := by gcongr
    _ = _ := by ring

end OMA.S_mo_199269

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_199269.main) := by
  intro h
  obtain ⟨n₀, h₀⟩ := h 4
  obtain ⟨pair, color, _, hlt⟩ := h₀ (n₀+1) (Nat.le_succ n₀)
  exact (not_lt_of_ge (OMA.S_mo_199269.avg_le pair color)) hlt
