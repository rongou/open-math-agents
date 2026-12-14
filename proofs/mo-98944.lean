import OMAStatements.S_mo_98944

/- Crux. For every field k, object type O, and family H of k-modules indexed
   by O × O × ℤ, for every minimal category C on H, and every f satisfying
   IsFormalityMorphism C.b f, there exists g satisfying
   IsFormalityMorphism C.b g with the following property. For every n ≥ 1,
   every a : Fin n → O × O × ℤ, and every x : ∀ i, H (a i), the value
   g n (fun i => arrowInclusion (a i) (x i)) lies in the span of the
   summands indexed by ((a 0).1, p, d) as p : O and d : ℤ vary.
   This includes tuples with mismatched adjacent objects. -/

namespace OMA.Mo98944

open scoped BigOperators

private def splitSum {L R : Type*} [AddZeroClass R] :
    (w : List L) → (List L → List L → R) → R
  | [], h => h [] []
  | a :: w, h => h [] (a :: w) + splitSum w (fun u v => h (a :: u) v)

private theorem splitSum_congr {L R : Type*} [AddZeroClass R] (w : List L)
    (f g : List L → List L → R)
    (h : ∀ u v, u ++ v = w → f u v = g u v) :
    splitSum w f = splitSum w g := by
  induction w generalizing f g with
  | nil => exact h [] [] rfl
  | cons a w ih =>
    simp only [splitSum, h [] (a :: w) rfl]
    congr 1
    apply ih
    intro u v huv
    exact h (a :: u) v (congrArg (List.cons a) huv)

private theorem splitSum_zero {L R : Type*} [AddZeroClass R] (w : List L) :
    splitSum w (fun _ _ => (0 : R)) = 0 := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [splitSum, ih]

private theorem splitSum_map {L R S : Type*} [AddZeroClass R] [AddZeroClass S]
    (w : List L) (m : R →+ S) (f : List L → List L → R) :
    m (splitSum w f) = splitSum w (fun u v => m (f u v)) := by
  induction w generalizing f with
  | nil => rfl
  | cons a w ih => simp only [splitSum, map_add, ih]

private theorem splitSum_add {L R : Type*} [AddCommMonoid R] (w : List L)
    (f g : List L → List L → R) :
    splitSum w (fun u v => f u v + g u v) = splitSum w f + splitSum w g := by
  induction w generalizing f g with
  | nil => rfl
  | cons a w ih => simp only [splitSum, ih, add_add_add_comm]

private theorem splitSum_assoc {L R : Type*} [AddCommMonoid R] (w : List L)
    (f : List L → List L → List L → R) :
    splitSum w (fun uv z => splitSum uv (fun u v => f u v z)) =
      splitSum w (fun u vz => splitSum vz (fun v z => f u v z)) := by
  induction w generalizing f with
  | nil => rfl
  | cons a w ih =>
    simp only [splitSum, splitSum_add, ih, add_assoc]

private theorem splitSum_pivot {L R : Type*} [AddCommMonoid R]
    (u z : List L) (a : L) (f : List L → List L → R) :
    splitSum (u ++ a :: z) f =
      splitSum u (fun x y => f x (y ++ a :: z)) +
        splitSum z (fun x y => f (u ++ a :: x) y) := by
  induction u generalizing f with
  | nil => rfl
  | cons b u ih => simp only [List.cons_append, splitSum, ih, add_assoc]

private theorem splitSum_range {L R : Type*} [AddCommMonoid R] (w : List L)
    (f : List L → List L → R) :
    splitSum w f = ∑ i ∈ Finset.range (w.length + 1), f (w.take i) (w.drop i) := by
  induction w generalizing f with
  | nil => simp [splitSum]
  | cons a w ih =>
    rw [splitSum, ih]
    conv_rhs => rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.take_zero, List.drop_zero, List.take_succ_cons, List.drop_succ_cons]
    exact add_comm _ _

private theorem splitSum_middle {L R : Type*} [AddCommMonoid R] (w : List L)
    (f : List L → List L → R)
    (hleft : ∀ v, f [] v = 0) (hright : ∀ u, f u [] = 0) :
    splitSum w f = ∑ i ∈ Finset.Icc 1 (w.length - 1), f (w.take i) (w.drop i) := by
  rw [splitSum_range]
  symm
  apply Finset.sum_subset
  · intro i hi
    simp only [Finset.mem_Icc, Finset.mem_range] at hi ⊢
    omega
  · intro i hi hni
    simp only [Finset.mem_Icc, Finset.mem_range, not_and, not_le] at hi hni
    have h : i = 0 ∨ i = w.length := by omega
    rcases h with rfl | rfl
    · simpa only [List.take_zero] using hleft (w.drop 0)
    · simp [hright]

private theorem splitSum_blocks {L R : Type*} [AddCommMonoid R] (w : List L)
    (f : List L → List L → List L → R) (hnil : ∀ u z, f u [] z = 0) :
    splitSum w (fun u vz => splitSum vz (fun v z => f u v z)) =
      ∑ width ∈ Finset.Icc 1 w.length, ∑ start ∈ Finset.range (w.length - width + 1),
        f (w.take start) ((w.drop start).take width) ((w.drop start).drop width) := by
  simp only [splitSum_range, List.length_drop]
  calc
    _ = ∑ start ∈ Finset.range (w.length + 1), ∑ width ∈ Finset.Icc 1 (w.length - start),
         f (w.take start) ((w.drop start).take width) ((w.drop start).drop width) := by
      apply Finset.sum_congr rfl
      intro start _
      symm
      apply Finset.sum_subset
      · intro i hi
        simp only [Finset.mem_Icc, Finset.mem_range] at hi ⊢
        omega
      · intro i hi hni
        simp only [Finset.mem_Icc, Finset.mem_range, not_and, not_le] at hi hni
        have h : i = 0 := by omega
        subst i
        simp [hnil]
    _ = _ := by
      apply Finset.sum_comm'
      intro start width
      simp only [Finset.mem_range, Finset.mem_Icc]
      omega

/- The signed convolution splits a word at each cut. The bar operator inserts a fused block. -/
section Convolution

variable {k L R : Type*} [Field k] [Ring R] [Algebra k R]

private def weight (s : L → k) (w : List L) : k := (w.map s).prod

private theorem weight_append (s : L → k) (u v : List L) :
    weight s (u ++ v) = weight s u * weight s v := by
  simp [weight]

private def conv (s : L → k) (q : ℕ) (f g : List L → R) (w : List L) : R :=
  splitSum w (fun u v => weight s u ^ q • (f u * g v))

private theorem splitSum_smul (w : List L) (c : k) (f : List L → List L → R) :
    c • splitSum w f = splitSum w (fun u v => c • f u v) :=
  splitSum_map w ((LinearMap.lsmul k R c).toAddMonoidHom) f

private theorem splitSum_mul (w : List L) (f : List L → List L → R) (a : R) :
    splitSum w f * a = splitSum w (fun u v => f u v * a) :=
  splitSum_map w (AddMonoidHom.mulRight a) f

private theorem mul_splitSum (w : List L) (a : R) (f : List L → List L → R) :
    a * splitSum w f = splitSum w (fun u v => a * f u v) :=
  splitSum_map w (AddMonoidHom.mulLeft a) f

private theorem conv_assoc (s : L → k) (q r : ℕ) (f g h : List L → R) (w : List L) :
    conv s r (conv s q f g) h w = conv s (q + r) f (conv s r g h) w := by
  unfold conv
  simp only [splitSum_mul, mul_splitSum, splitSum_smul]
  calc
    _ = splitSum w (fun uv z => splitSum uv (fun u v =>
        (weight s u ^ (q + r) * weight s v ^ r) • (f u * (g v * h z)))) := by
      apply splitSum_congr
      intro uv z _
      apply splitSum_congr
      intro u v huv
      subst uv
      simp only [weight_append, mul_pow, pow_add, Algebra.smul_mul_assoc, smul_smul,
        mul_assoc]
      congr 1
      ring
    _ = splitSum w (fun u vz => splitSum vz (fun v z =>
        (weight s u ^ (q + r) * weight s v ^ r) • (f u * (g v * h z)))) :=
      splitSum_assoc w _
    _ = _ := by
      simp only [Algebra.mul_smul_comm, smul_smul]

private def bar (s : L → k) (fuse : List L → Option L)
    (f : List L → R) (w : List L) : R :=
  splitSum w (fun u vz => splitSum vz (fun v z =>
    match fuse v with
    | none => 0
    | some a => weight s u • f (u ++ a :: z)))

private theorem bar_conv (s : L → k) (fuse : List L → Option L)
    (hfuse : ∀ v a, fuse v = some a → s a = -weight s v)
    (q : ℕ) (f g : List L → R) (w : List L) :
    bar s fuse (conv s q f g) w =
      (-1 : k) ^ q • conv s q (bar s fuse f) g w +
        conv s (q + 1) f (bar s fuse g) w := by
  unfold bar conv
  simp only [splitSum_mul, mul_splitSum, splitSum_smul]
  let left (u v z : List L) : R :=
    splitSum z (fun x y => match fuse v with
      | none => 0
      | some a => ((-1 : k) ^ q * weight s (u ++ v ++ x) ^ q * weight s u) •
          (f (u ++ a :: x) * g y))
  let right (u v z : List L) : R :=
    splitSum u (fun x y => match fuse v with
      | none => 0
      | some a => (weight s x ^ q * weight s u) • (f x * g (y ++ a :: z)))
  calc
    _ = splitSum w (fun u vz => splitSum vz (fun v z => left u v z + right u v z)) := by
      apply splitSum_congr
      intro u vz _
      apply splitSum_congr
      intro v z _
      cases ha : fuse v with
      | none => simp [left, right, ha, splitSum_zero]
      | some a =>
        simp only [ha, left, right, splitSum_pivot, smul_add, splitSum_smul]
        rw [add_comm]
        congr 1
        · apply splitSum_congr
          intro x y _
          have hs : weight s (u ++ a :: x) = (-1 : k) * weight s (u ++ v ++ x) := by
            simp only [weight_append, show weight s (a :: x) = s a * weight s x by rfl,
              hfuse v a ha]
            ring
          simp only [hs, mul_pow, smul_smul]
          congr 1
          ring
        · apply splitSum_congr
          intro x y _
          rw [smul_smul, mul_comm]
    _ = splitSum w (fun u vz => splitSum vz (left u)) +
          splitSum w (fun u vz => splitSum vz (right u)) := by
      simp only [splitSum_add]
    _ = _ := by
      congr 1
      · simp only [left, ← splitSum_assoc]
        apply splitSum_congr
        intro uvx y _
        apply splitSum_congr
        intro uv x huvx
        apply splitSum_congr
        intro u v huv
        subst uvx
        subst uv
        cases ha : fuse v with
        | none => simp [ha]
        | some a =>
          simp only [ha, Algebra.smul_mul_assoc, smul_smul, List.append_assoc, mul_assoc]
      · simp only [right, ← splitSum_assoc]
        apply splitSum_congr
        intro xyv z _
        apply splitSum_congr
        intro xy v hxyv
        apply splitSum_congr
        intro x y hxy
        subst xyv
        subst xy
        cases ha : fuse v with
        | none => simp [ha]
        | some a =>
          simp only [ha, Algebra.mul_smul_comm, smul_smul, weight_append, pow_succ]
          congr 1
          ring

private theorem splitSum_neg (w : List L) (f : List L → List L → R) :
    splitSum w (fun u v => -f u v) = -splitSum w f := by
  induction w generalizing f with
  | nil => rfl
  | cons a w ih => simp only [splitSum, ih, neg_add_rev, add_comm]

private theorem conv_add_left (s : L → k) (q : ℕ) (f g h : List L → R) (w : List L) :
    conv s q (f + g) h w = conv s q f h w + conv s q g h w := by
  simp only [conv, Pi.add_apply, add_mul, smul_add, splitSum_add]

private theorem conv_add_right (s : L → k) (q : ℕ) (f g h : List L → R) (w : List L) :
    conv s q f (g + h) w = conv s q f g w + conv s q f h w := by
  simp only [conv, Pi.add_apply, mul_add, smul_add, splitSum_add]

private theorem conv_sub_left (s : L → k) (q : ℕ) (f g h : List L → R) (w : List L) :
    conv s q (f - g) h w = conv s q f h w - conv s q g h w := by
  simp only [sub_eq_add_neg, conv_add_left, conv, Pi.add_apply, Pi.neg_apply, add_mul, smul_add, splitSum_add, neg_mul, smul_neg,
    splitSum_neg]

private theorem conv_sub_right (s : L → k) (q : ℕ) (f g h : List L → R) (w : List L) :
    conv s q f (g - h) w = conv s q f g w - conv s q f h w := by
  simp only [sub_eq_add_neg, conv_add_right, conv, Pi.add_apply, Pi.neg_apply, mul_add, smul_add, splitSum_add, mul_neg, smul_neg,
    splitSum_neg]

private theorem conv_neg_right (s : L → k) (q : ℕ) (f g : List L → R) :
    conv s q f (-g) = -conv s q f g := by
  funext w
  simp only [conv, Pi.neg_apply, mul_neg, smul_neg, splitSum_neg]

private theorem splitSum_beforeLast {S : Type*} [AddCommMonoid S]
    (w : List L) (f : List L → List L → S) :
    splitSum w f =
      splitSum w (fun u v => if u.length < w.length then f u v else 0) + f w [] := by
  induction w generalizing f with
  | nil => simp [splitSum]
  | cons a w ih =>
    simp only [splitSum, List.length_cons, List.length_nil, Nat.zero_lt_succ, if_true,
      Nat.add_lt_add_iff_right]
    rw [ih (fun u v => f (a :: u) v), add_assoc]

private theorem splitSum_afterFirst {S : Type*} [AddCommMonoid S]
    (w : List L) (f : List L → List L → S) :
    splitSum w f =
      f [] w + splitSum w (fun u v => if v.length < w.length then f u v else 0) := by
  cases w with
  | nil => simp [splitSum]
  | cons a w =>
    simp only [splitSum, lt_irrefl, if_false, zero_add]
    congr 1
    apply splitSum_congr
    intro u v huv
    have h : v.length < (a :: w).length := by
      rw [← huv, List.length_cons, List.length_append]
      omega
    rw [if_pos h]

/- A right convolution factor with unit empty coefficient can be removed recursively in word length. -/
private def solveRight (g h : List L → R) (w : List L) : R :=
  h w - splitSum w (fun u v =>
    if u.length < w.length then solveRight g h u * g v else 0)
termination_by w.length

private theorem solveRight_spec (s : L → k) (g h : List L → R) (hg : g [] = 1) :
    conv s 0 (solveRight g h) g = h := by
  funext w
  unfold conv
  simp only [pow_zero, one_smul]
  rw [splitSum_beforeLast]
  simp only [hg, mul_one]
  rw [solveRight.eq_1 g h w]
  abel

private theorem conv_right_eq_zero (s : L → k) (f g : List L → R)
    (hg : g [] = 1) (h : conv s 0 f g = 0) : f = 0 := by
  funext w
  change f w = 0
  refine (measure (fun w : List L => w.length)).wf.induction (C := fun u => f u = 0) w ?_
  intro w ih
  ·
    have hw := congrFun h w
    unfold conv at hw
    simp only [pow_zero, one_smul, Pi.zero_apply] at hw
    rw [splitSum_beforeLast] at hw
    have hz : splitSum w (fun u v => if u.length < w.length then f u * g v else 0) = 0 := by
      conv_rhs => rw [← splitSum_zero w]
      apply splitSum_congr
      intro u v _
      split_ifs with hu
      · rw [ih u hu, zero_mul]
      · rfl
    simpa [hz, hg] using hw

private def solveLeft (s : L → k) (q : ℕ) (g h : List L → R)
    (w : List L) : R :=
  h w - splitSum w (fun u v =>
    if v.length < w.length then weight s u ^ q • (g u * solveLeft s q g h v) else 0)
termination_by w.length

private theorem solveLeft_spec (s : L → k) (q : ℕ) (g h : List L → R) (hg : g [] = 1) :
    conv s q g (solveLeft s q g h) = h := by
  funext w
  unfold conv
  rw [splitSum_afterFirst]
  have hweight : weight s ([] : List L) = 1 := rfl
  simp only [hweight, one_pow, one_smul, hg, one_mul]
  rw [solveLeft.eq_1 s q g h w]
  abel

private theorem conv_left_eq_zero (s : L → k) (q : ℕ) (g f : List L → R)
    (hg : g [] = 1) (h : conv s q g f = 0) : f = 0 := by
  funext w
  change f w = 0
  refine (measure (fun w : List L => w.length)).wf.induction (C := fun u => f u = 0) w ?_
  intro w ih
  ·
    have hw := congrFun h w
    unfold conv at hw
    rw [splitSum_afterFirst] at hw
    have hz : splitSum w
        (fun u v => if v.length < w.length then weight s u ^ q • (g u * f v) else 0) = 0 := by
      conv_rhs => rw [← splitSum_zero w]
      apply splitSum_congr
      intro u v _
      split_ifs with hv
      · rw [ih v hv, mul_zero, smul_zero]
      · rfl
    have hweight : weight s ([] : List L) = 1 := rfl
    simpa only [hz, hg, hweight, one_pow, one_smul, one_mul, add_zero, Pi.zero_apply] using hw

private theorem bar_left_gauge (s : L → k) (fuse : List L → Option L)
    (hfuse : ∀ v a, fuse v = some a → s a = -weight s v)
    (f g h H : List L → R) (hg : g [] = 1)
    (hf : bar s fuse f = -conv s 1 f f)
    (hh : conv s 0 h g = H)
    (hbg : bar s fuse g = H - conv s 1 g f)
    (hbH : bar s fuse H = bar s fuse (conv s 1 g f)) :
    bar s fuse h = -conv s 1 h h := by
  have hG : bar s fuse (conv s 1 g f) = -conv s 1 H f := by
    funext w
    rw [bar_conv s fuse hfuse, hbg, hf, conv_sub_left, conv_neg_right]
    simp only [pow_one, neg_one_smul, Pi.neg_apply]
    rw [conv_assoc s 1 1]
    abel
  have hH := hbH.trans hG
  have he : conv s 0 (bar s fuse h + conv s 1 h h) g = 0 := by
    funext w
    have e := congrFun hH w
    rw [← hh, bar_conv s fuse hfuse, hbg, conv_sub_right] at e
    rw [← hh] at e
    simp only [pow_zero, one_smul, Pi.neg_apply, Nat.zero_add] at e
    rw [← conv_assoc s 1 0 h h g, ← conv_assoc s 0 1 h g f] at e
    rw [conv_add_left]
    rw [Pi.zero_apply]
    have ez := sub_eq_zero.mpr e
    convert ez using 1 <;> abel
  have hz := conv_right_eq_zero s _ g hg he
  calc
    _ = (bar s fuse h + conv s 1 h h) - conv s 1 h h := by abel
    _ = _ := by rw [hz, zero_sub]

private theorem bar_right_gauge (s : L → k) (fuse : List L → Option L)
    (hfuse : ∀ v a, fuse v = some a → s a = -weight s v)
    (f g h H : List L → R) (hg : g [] = 1)
    (hf : bar s fuse f = -conv s 1 f f)
    (hh : conv s 1 g h = H)
    (hbg : bar s fuse g = conv s 0 f g - H)
    (hbH : bar s fuse H = bar s fuse (conv s 0 f g)) :
    bar s fuse h = -conv s 1 h h := by
  have hG : bar s fuse (conv s 0 f g) = -conv s 1 f H := by
    funext w
    rw [bar_conv s fuse hfuse, hbg, hf, conv_sub_right, ← conv_assoc s 1 0]
    simp only [pow_zero, one_smul, conv, Pi.neg_apply, neg_mul, smul_neg, splitSum_neg]
    abel
  have hH := hbH.trans hG
  have he : conv s 2 g (bar s fuse h + conv s 1 h h) = 0 := by
    funext w
    have e := congrFun hH w
    rw [← hh, bar_conv s fuse hfuse, hbg, conv_sub_left] at e
    rw [← hh] at e
    simp only [pow_one, neg_one_smul, Pi.neg_apply, Nat.zero_add, Nat.reduceAdd] at e
    rw [conv_assoc s 1 1 g h h, conv_assoc s 0 1 f g h] at e
    change -(conv s 1 f (conv s 1 g h) w - conv s 2 g (conv s 1 h h) w) +
      conv s 2 g (bar s fuse h) w = -conv s 1 f (conv s 1 g h) w at e
    rw [conv_add_right]
    rw [Pi.zero_apply]
    have ez := sub_eq_zero.mpr e
    convert ez using 1 <;> abel
  have hz := conv_left_eq_zero s 2 g _ hg he
  calc
    _ = (bar s fuse h + conv s 1 h h) - conv s 1 h h := by abel
    _ = _ := by rw [hz, zero_sub]

private theorem bar_mul_left (s : L → k) (fuse : List L → Option L)
    (f : List L → R) (r : R) (w : List L) :
    r * bar s fuse f w = bar s fuse (fun v => r * f v) w := by
  unfold bar
  simp only [mul_splitSum]
  apply splitSum_congr
  intro u vz _
  apply splitSum_congr
  intro v z _
  cases fuse v <;> simp [Algebra.mul_smul_comm]

private theorem conv_mul_left (s : L → k) (q : ℕ) (f g : List L → R) (r : R)
    (w : List L) : r * conv s q f g w = conv s q (fun v => r * f v) g w := by
  simp only [conv, mul_splitSum, Algebra.mul_smul_comm, mul_assoc]

private theorem bar_congr_terms (s : L → k) (fuse : List L → Option L)
    (w : List L) (f g : List L → R)
    (h : ∀ u v z a, u ++ v ++ z = w → fuse v = some a →
      f (u ++ a :: z) = g (u ++ a :: z)) :
    bar s fuse f w = bar s fuse g w := by
  unfold bar
  apply splitSum_congr
  intro u vz huvz
  apply splitSum_congr
  intro v z hvz
  cases ha : fuse v with
  | none => simp [ha]
  | some a =>
    change weight s u • f (u ++ a :: z) = weight s u • g (u ++ a :: z)
    rw [h u v z a (by simpa [List.append_assoc, hvz] using huvz) ha]

private theorem bar_cons_mismatch (s : L → k) (fuse : List L → Option L)
    (f : List L → R) (a : L) (w : List L)
    (hm : ∀ v z, v ++ z = a :: w → fuse v = none) :
    bar s fuse f (a :: w) = s a • bar s fuse (fun v => f (a :: v)) w := by
  unfold bar
  rw [splitSum]
  have hz : splitSum (a :: w) (fun v z => match fuse v with
      | none => 0
      | some b => weight s [] • f ([] ++ b :: z)) = 0 := by
    conv_rhs => rw [← splitSum_zero (a :: w)]
    apply splitSum_congr
    intro v z hvz
    simp [hm v z hvz]
  rw [hz, zero_add, splitSum_smul]
  apply splitSum_congr
  intro u vz _
  rw [splitSum_smul]
  apply splitSum_congr
  intro v z _
  cases hv : fuse v <;> simp [hv, weight, smul_smul]

private theorem conv_cons_one (s : L → k) (f g : List L → R) (a : L) (w : List L)
    (hf : f [] = 0) :
    conv s 1 f g (a :: w) = s a • conv s 1 (fun u => f (a :: u)) g w := by
  unfold conv
  rw [splitSum]
  simp only [hf, zero_mul, smul_zero, zero_add, splitSum_smul, pow_one,
    show ∀ u : List L, weight s (a :: u) = s a * weight s u from fun _ => rfl,
    smul_smul]

/- Multiplication by the idempotent of the first source selects the desired row. -/
section Row

variable {O : Type*}

private def rowId (src : L → O) (e : O → R) (w : List L) : R :=
  (w.head?.map (e ∘ src)).getD 1

private def rowProject (src : L → O) (e : O → R) (f : List L → R) (w : List L) : R :=
  rowId src e w * f w

private theorem fuse_head (src : L → O) (fuse : List L → Option L)
    (hp : ∀ v a, fuse v = some a → v.head?.map src = some (src a))
    {u v z : List L} {a : L} (h : fuse v = some a) :
    (u ++ a :: z).head?.map src = (u ++ v ++ z).head?.map src := by
  cases u with
  | cons b u => rfl
  | nil =>
    cases v with
    | nil => have hh := hp [] a h; simp at hh
    | cons b v => exact (hp (b :: v) a h).symm

private theorem rowId_fuse (src : L → O) (e : O → R) (fuse : List L → Option L)
    (hp : ∀ v a, fuse v = some a → v.head?.map src = some (src a))
    {u v z : List L} {a : L} (h : fuse v = some a) :
    rowId src e (u ++ a :: z) = rowId src e (u ++ v ++ z) := by
  have he := congrArg (fun o : Option O => (o.map e).getD 1) (fuse_head src fuse hp (u := u) (z := z) h)
  simpa only [Option.map_map, Function.comp_def, rowId] using he

private theorem bar_rowProject (s : L → k) (fuse : List L → Option L)
    (src : L → O) (e : O → R)
    (hp : ∀ v a, fuse v = some a → v.head?.map src = some (src a))
    (f : List L → R) :
    bar s fuse (rowProject src e f) = rowProject src e (bar s fuse f) := by
  funext w
  unfold rowProject
  rw [bar_mul_left]
  apply bar_congr_terms
  intro u v z a hw h
  rw [rowId_fuse src e fuse hp h, hw]

private theorem conv_rowProject (s : L → k) (q : ℕ) (src : L → O) (e : O → R)
    (f g : List L → R) (hf : f [] = 0) :
    rowProject src e (conv s q f g) = conv s q (rowProject src e f) g := by
  funext w
  unfold rowProject
  rw [conv_mul_left]
  unfold conv
  apply splitSum_congr
  intro u v hw
  subst w
  cases u <;> simp [rowId, hf]

private theorem solveRight_row (src : L → O) (e : O → R)
    (g f : List L → R) (hf : f [] = 0) (hp : rowProject src e f = f) :
    solveRight g f [] = 0 ∧ rowProject src e (solveRight g f) = solveRight g f := by
  have hn : solveRight g f [] = 0 := by simp [solveRight, splitSum, hf]
  refine ⟨hn, ?_⟩
  funext w
  refine (measure (fun w : List L => w.length)).wf.induction
    (C := fun w => rowProject src e (solveRight g f) w = solveRight g f w) w ?_
  intro w ih
  unfold rowProject
  rw [solveRight.eq_1 g f w, mul_sub, mul_splitSum]
  rw [show rowId src e w * f w = f w from congrFun hp w]
  congr 1
  apply splitSum_congr
  intro u v hw
  split_ifs with hu
  · rw [← mul_assoc]
    cases u with
    | nil => simp [hn]
    | cons a u =>
      have he : rowId src e w = rowId src e (a :: u) := by rw [← hw]; rfl
      rw [he]
      exact congrArg (fun x : R => x * g v) (ih (a :: u) hu)
  · rw [mul_zero]

private theorem normalizeRows [DecidableEq O] (s : L → k) (fuse : List L → Option L)
    (hfuse : ∀ v a, fuse v = some a → s a = -weight s v)
    (src : L → O) (e : O → R) (unit : O → L)
    (hp : ∀ v a, fuse v = some a → v.head?.map src = some (src a))
    (hm : ∀ r a w v z, r ≠ src a → v ++ z = unit r :: a :: w → fuse v = none)
    (hunit : ∀ r, s (unit r) = -1)
    (hsep : ∀ x y : R, (∀ r, e r * x = e r * y) → x = y)
    (horth : ∀ r t, e r * e t = if r = t then e r else 0)
    (f g : List L → R) (hf₀ : f [] = 0) (hg₀ : g [] = 1)
    (hf : bar s fuse f = -conv s 1 f f)
    (hfe : ∀ r, f [unit r] = e r)
    (hg : ∀ r a w, e r * g (a :: w) =
      if r = src a then 0 else e r * f (unit r :: a :: w)) :
    let H := rowProject src e (conv s 1 g f)
    let h := solveRight g H
    h [] = 0 ∧ rowProject src e h = h ∧ bar s fuse h = -conv s 1 h h := by
  classical
  let G := conv s 1 g f
  let H := rowProject src e G
  let h := solveRight g H
  have Hzero : H [] = 0 := by simp [H, G, rowProject, conv, splitSum, hf₀]
  have Hrow : rowProject src e H = H := by
    funext w
    cases w with
    | nil => simp [H, rowProject, rowId]
    | cons a w =>
      change e (src a) * (e (src a) * G (a :: w)) = e (src a) * G (a :: w)
      rw [← mul_assoc, horth, if_pos rfl]
  obtain ⟨hz, hrow⟩ := solveRight_row src e g H Hzero Hrow
  have hspec : conv s 0 h g = H := solveRight_spec s g H hg₀
  have hbg : bar s fuse g = H - G := by
    funext w
    cases w with
    | nil =>
      have hfuse0 : fuse [] = none := by
        cases ha : fuse [] with
        | none => rfl
        | some a => simpa using hp [] a ha
      simp [bar, splitSum, hfuse0, H, G, rowProject, rowId]
    | cons a w =>
      apply hsep
      intro r
      have spec (z : List L) (hz : z.head?.map src = some (src a)) :
          e r * g z = if r = src a then 0 else e r * f (unit r :: z) := by
        cases z with
        | nil => simp at hz
        | cons b bs =>
          have hba : src b = src a := Option.some.inj hz
          rw [hg, hba]
      rw [bar_mul_left]
      simp only [Pi.sub_apply, mul_sub, H, rowProject, mul_assoc, rowId, List.head?_cons,
        Option.map_some, Option.getD_some, Function.comp_apply]
      rw [← mul_assoc (e r) (e (src a)), horth]
      by_cases hr : r = src a
      · rw [if_pos hr, sub_self]
        trans bar s fuse (fun _ => 0) (a :: w)
        · apply bar_congr_terms
          intro u v z b he hb
          rw [spec _ ((fuse_head src fuse hp hb).trans (by rw [he]; rfl)), if_pos hr]
        · unfold bar
          simp only [smul_zero]
          have hn : ∀ v : List L, (match fuse v with | none => 0 | some _ => (0 : R)) = 0 := by
            intro v
            cases fuse v <;> rfl
          simp only [hn, splitSum_zero]
      · rw [if_neg hr, zero_mul, zero_sub, conv_mul_left]
        have hpre (u v : List L) (hu : u ++ v = a :: w) :
            e r * g u = e r * f (unit r :: u) := by
          cases u with
          | nil => simp [hg₀, hfe, horth]
          | cons b bs =>
            have hb : b = a := by simpa using congrArg List.head? hu
            simp [hg, hb, hr]
        have hcon : conv s 1 (fun u => e r * g u) f (a :: w) =
            conv s 1 (fun u => e r * f (unit r :: u)) f (a :: w) := by
          unfold conv
          apply splitSum_congr
          intro u v hu
          simp only [hpre u v hu]
        rw [hcon]
        have hm' := hm r a w
        have hbar := congrFun hf (unit r :: a :: w)
        change bar s fuse f (unit r :: a :: w) = -conv s 1 f f (unit r :: a :: w) at hbar
        rw [bar_cons_mismatch s fuse f _ _ (fun v z => hm' v z hr),
          conv_cons_one s f f _ _ hf₀, hunit] at hbar
        replace hbar : bar s fuse (fun v => f (unit r :: v)) (a :: w) =
            -conv s 1 (fun v => f (unit r :: v)) f (a :: w) := by
          apply neg_injective
          simpa only [neg_one_smul] using hbar
        rw [← conv_mul_left, ← mul_neg, ← hbar, bar_mul_left]
        apply bar_congr_terms
        intro u v z b he hb
        rw [spec _ ((fuse_head src fuse hp hb).trans (by rw [he]; rfl)), if_neg hr]
  have hG : bar s fuse G = -conv s 1 H f := by
    funext w
    change bar s fuse (conv s 1 g f) w = _
    rw [bar_conv s fuse hfuse, hbg, hf, conv_sub_left, conv_neg_right]
    simp only [pow_one, neg_one_smul, Pi.neg_apply]
    change -(conv s 1 H f w - conv s 1 (conv s 1 g f) f w) +
      -conv s 2 g (conv s 1 f f) w = _
    rw [conv_assoc s 1 1]
    abel
  have hbH : bar s fuse H = bar s fuse G := by
    change bar s fuse (rowProject src e G) = _
    rw [bar_rowProject s fuse src e hp, hG]
    funext w
    simp only [rowProject, Pi.neg_apply, mul_neg, neg_inj]
    exact congrFun ((conv_rowProject s 1 src e H f Hzero).trans
      (congrArg (fun m => conv s 1 m f) Hrow)) w
  exact ⟨hz, hrow, bar_left_gauge s fuse hfuse f g h H hg₀ hf hspec hbg hbH⟩

private def colId (dst : L → O) (e : O → R) (w : List L) : R :=
  (w.getLast?.map (e ∘ dst)).getD 1

private noncomputable def clip (path : List L → Prop) (dst : L → O) (e : O → R)
    (f : List L → R) (w : List L) : R := by
  classical
  exact if path w then f w * colId dst e w else 0

private theorem bar_mul_right (s : L → k) (fuse : List L → Option L)
    (f : List L → R) (r : R) (w : List L) :
    bar s fuse f w * r = bar s fuse (fun v => f v * r) w := by
  unfold bar
  simp only [splitSum_mul]
  apply splitSum_congr
  intro u vz _
  apply splitSum_congr
  intro v z _
  cases fuse v <;> simp [Algebra.smul_mul_assoc]

private theorem bar_zero (s : L → k) (fuse : List L → Option L) (w : List L) :
    bar s fuse (fun _ => (0 : R)) w = 0 := by
  unfold bar
  have h (v : List L) : (match fuse v with
    | none => 0
    | some _ => (0 : R)) = 0 := by cases fuse v <;> rfl
  simp only [smul_zero, h, splitSum_zero]

private theorem clip_bar (s : L → k) (fuse : List L → Option L)
    (path : List L → Prop) (dst : L → O) (e : O → R)
    (hpath : ∀ u v z a, fuse v = some a → (path (u ++ a :: z) ↔ path (u ++ v ++ z)))
    (hcol : ∀ u v z a, fuse v = some a → colId dst e (u ++ a :: z) = colId dst e (u ++ v ++ z))
    (f : List L → R) :
    bar s fuse (clip path dst e f) = clip path dst e (bar s fuse f) := by
  classical
  funext w
  by_cases hp : path w
  · simp only [clip, if_pos hp]
    rw [bar_mul_right]
    apply bar_congr_terms
    intro u v z a hw hv
    have hp' : path (u ++ a :: z) := (hpath u v z a hv).2 (hw ▸ hp)
    simp only [clip, if_pos hp', hcol u v z a hv, hw]
  · simp only [clip, if_neg hp]
    rw [← bar_zero s fuse w]
    apply bar_congr_terms
    intro u v z a hw hv
    have hp' : ¬path (u ++ a :: z) := fun h => hp (hw ▸ (hpath u v z a hv).1 h)
    simp only [clip, if_neg hp']

private theorem clip_conv [DecidableEq O] (s : L → k) (q : ℕ)
    (path : List L → Prop) (src dst : L → O) (e : O → R)
    (hglue : ∀ u a v, ∀ hu : u ≠ [],
      (path (u ++ a :: v) ↔
        path u ∧ path (a :: v) ∧ dst (u.getLast hu) = src a))
    (horth : ∀ r t, e r * e t = if r = t then e r else 0)
    (f : List L → R) (hf : f [] = 0) (hrow : rowProject src e f = f) :
    clip path dst e (conv s q f f) = conv s q (clip path dst e f) (clip path dst e f) := by
  classical
  funext w
  unfold clip conv
  by_cases hw : path w
  · rw [if_pos hw, splitSum_mul]
    apply splitSum_congr
    intro u v huv
    cases v with
    | nil => simp [hf]
    | cons a v =>
      by_cases hu : u = []
      · subst u
        simp [hf]
      have hp := (hglue u a v hu).1 (huv ▸ hw)
      have he : colId dst e u = e (src a) := by
        simp [colId, List.getLast?_eq_getLast hu, Function.comp_apply, hp.2.2]
      have he' : colId dst e w = colId dst e (a :: v) := by
        rw [← huv]
        unfold colId
        rw [List.getLast?_append_of_ne_nil u (by simp : a :: v ≠ [])]
      have hrv : e (src a) * f (a :: v) = f (a :: v) := congrFun hrow (a :: v)
      simp only [if_pos hp.1, if_pos hp.2.1, he, he', Algebra.smul_mul_assoc]
      congr 1
      simpa only [mul_assoc, ← mul_assoc (e (src a)), hrv]
  · rw [if_neg hw]
    symm
    trans splitSum w (fun _ _ => 0)
    · apply splitSum_congr
      intro u v huv
      cases v with
      | nil => simp [hf]
      | cons a v =>
        by_cases hu : u = []
        · subst u
          simp [hf]
        by_cases hp : path u
        · by_cases hq : path (a :: v)
          · simp only [if_pos hp, if_pos hq]
            have hne := fun h => hw (huv ▸ (hglue u a v hu).2 ⟨hp, hq, h⟩)
            have he : colId dst e u = e (dst (u.getLast hu)) := by
              simp [colId, List.getLast?_eq_getLast hu, Function.comp_apply]
            have hrv : e (src a) * f (a :: v) = f (a :: v) := congrFun hrow (a :: v)
            have hz : e (dst (u.getLast hu)) * f (a :: v) = 0 := by
              nth_rw 1 [← hrv]
              rw [← mul_assoc, horth, if_neg hne, zero_mul]
            rw [he, mul_assoc, ← mul_assoc (e (dst (u.getLast hu))), hz,
              zero_mul, mul_zero, smul_zero]
          · simp [if_neg hq]
        · simp [if_neg hp]
    · exact splitSum_zero w

private theorem clip_morphism [DecidableEq O] (s : L → k) (fuse : List L → Option L)
    (path : List L → Prop) (src dst : L → O) (e : O → R)
    (hpath : ∀ u v z a, fuse v = some a → (path (u ++ a :: z) ↔ path (u ++ v ++ z)))
    (hcol : ∀ u v z a, fuse v = some a → colId dst e (u ++ a :: z) = colId dst e (u ++ v ++ z))
    (hglue : ∀ u a v, ∀ hu : u ≠ [],
      (path (u ++ a :: v) ↔
        path u ∧ path (a :: v) ∧ dst (u.getLast hu) = src a))
    (horth : ∀ r t, e r * e t = if r = t then e r else 0)
    (f : List L → R) (hf₀ : f [] = 0) (hrow : rowProject src e f = f)
    (hf : bar s fuse f = -conv s 1 f f) :
    bar s fuse (clip path dst e f) = -conv s 1 (clip path dst e f) (clip path dst e f) := by
  rw [clip_bar s fuse path dst e hpath hcol, hf, ← clip_conv s 1 path src dst e hglue horth f hf₀ hrow]
  funext w
  classical
  by_cases hw : path w <;> simp [clip, hw]

end Row

end Convolution

open OMA.S_mo_98944
open scoped BigOperators

universe u v w

variable {k : Type u} [Field k] {O : Type v}
variable {H : O × O × ℤ → Type w}
variable [∀ a, AddCommGroup (H a)] [∀ a, Module k (H a)]

private theorem sign_zpow (d : ℤ) : koszulSign k d = (-1 : k) ^ d := by
  cases d with
  | ofNat n => simp [koszulSign]
  | negSucc n =>
    simp only [koszulSign, zpow_negSucc, Int.natAbs_negSucc, ← inv_pow, inv_neg, inv_one]

private theorem sign_add (d e : ℤ) :
    koszulSign k (d + e) = koszulSign k d * koszulSign k e := by
  simp only [sign_zpow]
  exact zpow_add₀ (neg_ne_zero.mpr one_ne_zero) _ _

private theorem sign_zero : koszulSign k 0 = 1 := by simp [koszulSign]

private theorem sign_one : koszulSign k 1 = -1 := by simp [koszulSign]

private theorem sign_neg_one : koszulSign k (-1) = -1 := by simp [koszulSign]

private theorem sign_sq (d : ℤ) : koszulSign k d * koszulSign k d = 1 := by
  unfold koszulSign
  rw [← mul_pow]
  simp

private theorem sign_add_one (d : ℤ) : koszulSign k (d + 1) = -koszulSign k d := by
  rw [sign_add, sign_one, mul_neg_one]

private abbrev Arrow {O : Type v} (H : O × O × ℤ → Type w) := Sigma H

private def Arrow.src (x : Arrow H) : O := x.1.1

private def Arrow.dst (x : Arrow H) : O := x.1.2.1

private def Arrow.deg (x : Arrow H) : ℤ := x.1.2.2

private noncomputable def Arrow.value (x : Arrow H) : Total H :=
  arrowInclusion (k := k) x.1 x.2

private theorem Arrow.value_mem (x : Arrow H) :
    Arrow.value (k := k) x ∈ homogeneous (k := k) (H := H) x.deg :=
  (le_iSup (fun p : O × O =>
    (arrowInclusion (k := k) (H := H) (p.1, p.2, x.deg)).range)
    (x.src, x.dst)) ⟨x.2, rfl⟩

private def wordDegree (xs : List (Arrow H)) : ℤ := (xs.map Arrow.deg).sum

private theorem wordDegree_append (xs ys : List (Arrow H)) :
    wordDegree (xs ++ ys) = wordDegree xs + wordDegree ys := by
  simp [wordDegree]

private def follows (x y : Arrow H) : Prop := x.dst = y.src

private def isPath (xs : List (Arrow H)) : Prop := xs.IsChain follows

private noncomputable def onWord (f : Components k (Total H)) (xs : List (Arrow H)) :
    Total H :=
  f xs.length (fun i => Arrow.value (k := k) xs[i.val])

private noncomputable def ofTuple {n : ℕ} (a : Fin n → O × O × ℤ)
    (x : ∀ i, H (a i)) : List (Arrow H) :=
  List.ofFn (fun i => ⟨a i, x i⟩)

private theorem length_ofTuple {n : ℕ} (a : Fin n → O × O × ℤ) (x : ∀ i, H (a i)) :
    (ofTuple a x).length = n := by simp [ofTuple]

private theorem onWord_ofTuple (f : Components k (Total H)) {n : ℕ}
    (a : Fin n → O × O × ℤ) (x : ∀ i, H (a i)) :
    onWord f (ofTuple a x) = f n (fun i => arrowInclusion (k := k) (a i) (x i)) := by
  unfold onWord ofTuple
  let xs := List.ofFn (fun i => (⟨a i, x i⟩ : Arrow H))
  have hlen : xs.length = n := List.length_ofFn
  change f xs.length (fun i => Arrow.value (k := k) xs[i.val]) = _
  have hx : (fun i : Fin xs.length => Arrow.value (k := k) xs[i.val]) =
      fun i => arrowInclusion (k := k) (a (Fin.cast hlen i)) (x (Fin.cast hlen i)) := by
    funext i
    have hi : xs[i.val] = ⟨a (Fin.cast hlen i), x (Fin.cast hlen i)⟩ :=
      List.getElem_ofFn _
    rw [hi]
    rfl
  rw [hx]
  clear hx
  revert hlen
  generalize xs.length = m
  intro hlen
  subst m
  rfl

private theorem path_iff (xs : List (Arrow H)) :
    isPath xs ↔ ∀ (i : ℕ) (_hi : i + 1 < xs.length), xs[i].dst = xs[i + 1].src :=
  List.isChain_iff_getElem

private theorem component_inclusion (a : O × O × ℤ) (x : H a) :
    DirectSum.component k _ H a (arrowInclusion (k := k) a x) = x := by
  classical
  unfold arrowInclusion
  simpa using DirectSum.component.of k a a x

private theorem inclusion_component_of_mem (a : O × O × ℤ) (x : Total H)
    (hx : x ∈ (arrowInclusion (k := k) (H := H) a).range) :
    arrowInclusion (k := k) a (DirectSum.component k _ H a x) = x := by
  rcases hx with ⟨y, rfl⟩
  rw [component_inclusion]

private theorem onWord_path_data (C : MinimalCategory k H) (x : Arrow H)
    (xs : List (Arrow H)) :
    let last := (x :: xs).getLast (by simp)
    (isPath (x :: xs) → onWord C.b (x :: xs) ∈
      (arrowInclusion (k := k) (H := H)
        (x.src, last.dst, wordDegree (x :: xs) + 1)).range) ∧
    (¬ isPath (x :: xs) → onWord C.b (x :: xs) = 0) := by
  let p (i : Fin (xs.length + 1)) : O × O :=
    ((x :: xs)[i.val].src, (x :: xs)[i.val].dst)
  let d (i : Fin (xs.length + 1)) : ℤ := (x :: xs)[i.val].deg
  have equ : ∑ i, d i = wordDegree (x :: xs) := by
    rw [← List.sum_ofFn]
    simp [d, wordDegree, List.ofFn_getElem]
  have hpath : (∀ i : Fin xs.length, (p i.castSucc).2 = (p i.succ).1) ↔
      isPath (x :: xs) := by
    rw [path_iff]
    constructor
    · intro h i hi
      exact h ⟨i, by simp only [List.length_cons] at hi; omega⟩
    · intro h i
      exact h i.val (by simpa using Nat.succ_lt_succ i.isLt)
  have hlast : (p (Fin.last xs.length)).2 = ((x :: xs).getLast (by simp)).dst := by
    simp [p, List.getLast_eq_getElem]
  have h := C.paths xs.length p d (fun i => (x :: xs)[i.val].2)
  change ((∀ i : Fin xs.length, (p i.castSucc).2 = (p i.succ).1) →
    onWord C.b (x :: xs) ∈
      (arrowInclusion (k := k) ((p 0).1, (p (Fin.last xs.length)).2, (∑ i, d i) + 1)).range) ∧
    (¬ (∀ i : Fin xs.length, (p i.castSucc).2 = (p i.succ).1) →
      onWord C.b (x :: xs) = 0) at h
  rw [hpath, hlast, equ] at h
  exact h

private noncomputable def fused (C : MinimalCategory k H) (xs : List (Arrow H)) :
    Option (Arrow H) := by
  classical
  exact match xs with
  | [] => none
  | [_] => none
  | x :: y :: ys =>
    if isPath (x :: y :: ys) then
      let a := (x.src, ((x :: y :: ys).getLast (by simp)).dst,
        wordDegree (x :: y :: ys) + 1)
      some ⟨a, DirectSum.component k _ H a (onWord C.b (x :: y :: ys))⟩
    else none

private theorem fused_value (C : MinimalCategory k H) (xs : List (Arrow H)) :
    (match fused C xs with
      | none => 0
      | some x => Arrow.value (k := k) x) = onWord C.b xs := by
  classical
  cases xs with
  | nil => simp [fused, onWord, C.zeroArity]
  | cons x xs =>
    cases xs with
    | nil => simp [fused, onWord, C.minimal]
    | cons y ys =>
      by_cases hpath : isPath (x :: y :: ys)
      · simp only [fused, if_pos hpath, Arrow.value]
        exact inclusion_component_of_mem _ _ ((onWord_path_data C x (y :: ys)).1 hpath)
      · simp only [fused, if_neg hpath]
        exact ((onWord_path_data C x (y :: ys)).2 hpath).symm

private theorem fused_data (C : MinimalCategory k H) {xs : List (Arrow H)} {x : Arrow H}
    (h : fused C xs = some x) :
    xs.head?.map Arrow.src = some x.src ∧
    xs.getLast?.map Arrow.dst = some x.dst ∧ x.deg = wordDegree xs + 1 ∧ isPath xs := by
  classical
  cases xs with
  | nil => simp [fused] at h
  | cons y xs =>
    cases xs with
    | nil => simp [fused] at h
    | cons z zs =>
      by_cases hp : isPath (y :: z :: zs)
      · simp only [fused, if_pos hp, Option.some.injEq] at h
        subst x
        simp [Arrow.src, Arrow.dst, Arrow.deg, hp, List.getLast?_eq_getLast]
      · simp [fused, hp] at h

private theorem onWord_degree {f : Components k (Total H)} {shift : ℤ}
    (hf : HasDegree f shift) (xs : List (Arrow H)) :
    onWord f xs ∈ homogeneous (k := k) (H := H) (wordDegree xs + shift) := by
  have hs : ∑ i : Fin xs.length, (xs[i.val] : Arrow H).deg = wordDegree xs := by
    rw [← List.sum_ofFn]
    simp [wordDegree, List.ofFn_getElem]
  rw [← hs]
  exact hf _ _ _ (fun i => Arrow.value_mem xs[i.val])

private theorem zero_unless_path (C : MinimalCategory k H) (xs : List (Arrow H))
    (h : ¬ isPath xs) : onWord C.b xs = 0 := by
  cases xs with
  | nil => simp [isPath] at h
  | cons x xs => exact (onWord_path_data C x xs).2 h

private theorem pair_update_left (x y z : Total H) :
    Function.update ![x, y] (0 : Fin 2) z = ![z, y] := by
  funext i
  fin_cases i <;> simp [Function.update]

private theorem pair_update_right (x y z : Total H) :
    Function.update ![x, y] (1 : Fin 2) z = ![x, z] := by
  funext i
  fin_cases i <;> simp [Function.update]

private noncomputable def binary (C : MinimalCategory k H) :
    Total H →ₗ[k] Total H →ₗ[k] Total H := by
  classical
  refine LinearMap.mk₂ k (fun x y => C.b 2 ![x, y]) ?_ ?_ ?_ ?_
  · intro x y z
    simpa only [pair_update_left] using (C.b 2).map_update_add ![x, z] (0 : Fin 2) x y
  · intro c x z
    simpa only [pair_update_left] using (C.b 2).map_update_smul ![x, z] (0 : Fin 2) c x
  · intro x y z
    simpa only [pair_update_right] using (C.b 2).map_update_add ![x, y] (1 : Fin 2) y z
  · intro c x z
    simpa only [pair_update_right] using (C.b 2).map_update_smul ![x, z] (1 : Fin 2) c z

private theorem binary_apply (C : MinimalCategory k H) (x y : Total H) :
    binary C x y = C.b 2 ![x, y] := rfl

private noncomputable def degreeSign :
    Total H →ₗ[k] Total H := by
  classical
  exact DirectSum.toModule k _ _ (fun a =>
    (koszulSign k (a.2.2 + 1)) • arrowInclusion (k := k) a)

private theorem degreeSign_inclusion (a : O × O × ℤ) (x : H a) :
    degreeSign (k := k) (arrowInclusion (k := k) a x) =
      koszulSign k (a.2.2 + 1) • arrowInclusion (k := k) a x := by
  classical
  simp [degreeSign, arrowInclusion, DirectSum.toModule_lof]

private theorem degreeSign_homogeneous (d : ℤ) (x : Total H)
    (hx : x ∈ homogeneous (k := k) (H := H) d) :
    degreeSign (k := k) x = koszulSign k (d + 1) • x := by
  apply Submodule.iSup_induction
    (motive := fun x => degreeSign (k := k) x = koszulSign k (d + 1) • x) _ hx
  · rintro p _ ⟨y, rfl⟩
    exact degreeSign_inclusion _ y
  · simp
  · intro x y hx hy
    rw [map_add, smul_add, hx, hy]

private noncomputable def desuspendedMul (C : MinimalCategory k H) :
    Total H →ₗ[k] Total H →ₗ[k] Total H := (binary C).comp degreeSign

private theorem desuspendedMul_homogeneous (C : MinimalCategory k H) (d : ℤ)
    (x y : Total H) (hx : x ∈ homogeneous (k := k) (H := H) d) :
    desuspendedMul C x y = koszulSign k (d + 1) • binary C x y := by
  change binary C (degreeSign x) y = _
  rw [degreeSign_homogeneous d x hx, map_smul, LinearMap.smul_apply]

private theorem binary_pure_range (C : MinimalCategory k H) (x y : Arrow H) :
    binary C (Arrow.value (k := k) x) (Arrow.value (k := k) y) ∈
      (arrowInclusion (k := k) (H := H)
        (x.src, y.dst, x.deg + y.deg + 1)).range := by
  have h := onWord_path_data C x [y]
  have he : onWord C.b [x, y] = binary C (Arrow.value (k := k) x) (Arrow.value (k := k) y) := by
    unfold onWord
    rw [binary_apply]
    congr 1
    funext i
    fin_cases i <;> rfl
  by_cases hp : isPath [x, y]
  · rw [← he]
    have hd : wordDegree [x, y] = x.deg + y.deg := by
      simp only [wordDegree, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hh := h.1 hp
    change onWord C.b [x, y] ∈ (arrowInclusion (k := k) (H := H)
      (x.src, y.dst, wordDegree [x, y] + 1)).range at hh
    rw [hd] at hh
    exact hh
  · rw [← he, h.2 hp]
    exact Submodule.zero_mem _

private theorem binary_pure_homogeneous (C : MinimalCategory k H) (x y : Arrow H) :
    binary C (Arrow.value (k := k) x) (Arrow.value (k := k) y) ∈
      homogeneous (k := k) (H := H) (x.deg + y.deg + 1) :=
  (le_iSup (fun p : O × O =>
    (arrowInclusion (k := k) (H := H) (p.1, p.2, x.deg + y.deg + 1)).range)
    (x.src, y.dst)) (binary_pure_range C x y)

private theorem binary_pure_mismatch (C : MinimalCategory k H) (x y : Arrow H)
    (hxy : x.dst ≠ y.src) :
    binary C (Arrow.value (k := k) x) (Arrow.value (k := k) y) = 0 := by
  have h := (onWord_path_data C x [y]).2 (by simpa [isPath, follows] using hxy)
  convert h using 1
  unfold onWord
  rw [binary_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem binary_signed_assoc (C : MinimalCategory k H)
    (d e g : ℤ) (x y z : Total H)
    (hx : x ∈ homogeneous (k := k) (H := H) d)
    (hy : y ∈ homogeneous (k := k) (H := H) e)
    (hz : z ∈ homogeneous (k := k) (H := H) g) :
    binary C (binary C x y) z = koszulSign k (d + 1) • binary C x (binary C y z) := by
  classical
  let deg (i : ℕ) : ℤ := if i = 0 then d else if i = 1 then e else g
  let val (i : ℕ) : Total H := if i = 0 then x else if i = 1 then y else z
  have h := C.stasheff 3 deg val (by
    intro i
    fin_cases i <;> assumption)
  have hwidth : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
  have hv : ∀ m : Fin 3 → Total H, ∀ i, m i = 0 → C.b 3 m = 0 := by
    intro m i hi
    exact (C.b 3).map_coord_zero i hi
  simp [insertSum, hwidth, Finset.sum_range_succ, C.minimal, sign_zero] at h
  have h₀ : (C.b 3) (fun i => if i = 0 then 0 else val i.val) = 0 := hv _ 0 (by simp)
  have h₁ : (C.b 3) (fun i => if i = 0 then val i.val else if i.val = 1 then 0 else val i.val) = 0 :=
    hv _ 1 (by simp)
  have h₂ : (C.b 3) (fun i => if i.val ≤ 1 then val i.val else if i.val = 2 then 0 else val i.val) = 0 :=
    hv _ 2 (by simp)
  simp only [h₀, h₁, h₂, smul_zero, zero_add, add_zero] at h
  have hfirst : (fun j : Fin 2 => val j.val) = ![x, y] := by
    funext j
    fin_cases j <;> rfl
  have hsecond : (fun j : Fin 2 => val (1 + j.val)) = ![y, z] := by
    funext j
    fin_cases j <;> rfl
  simp only [hfirst, hsecond] at h
  have hL : (fun i : Fin 2 => if i = 0 then C.b 2 ![x, y] else val (i.val + 1)) =
      ![C.b 2 ![x, y], z] := by
    funext i
    fin_cases i <;> rfl
  have hR : (fun i : Fin 2 => if i = 0 then val i.val else if i.val = 1 then
      C.b 2 ![y, z] else val (i.val + 1)) = ![x, C.b 2 ![y, z]] := by
    funext i
    fin_cases i <;> rfl
  simp only [hL, hR] at h
  have hspecial :
      C.b 2 ![C.b 2 ![x, y], z] +
        koszulSign k d • C.b 2 ![x, C.b 2 ![y, z]] = 0 := by
    exact h
  simp only [binary_apply, sign_add_one, neg_smul]
  rw [← eq_sub_iff_add_eq, zero_sub] at hspecial
  exact hspecial

private theorem desuspendedMul_assoc (C : MinimalCategory k H) (x y z : Total H) :
    desuspendedMul C (desuspendedMul C x y) z =
      desuspendedMul C x (desuspendedMul C y z) := by
  classical
  suffices h : ∀ a (x : H a) b (y : H b) c (z : H c),
      desuspendedMul C (desuspendedMul C (arrowInclusion (k := k) a x)
        (arrowInclusion (k := k) b y)) (arrowInclusion (k := k) c z) =
      desuspendedMul C (arrowInclusion (k := k) a x)
        (desuspendedMul C (arrowInclusion (k := k) b y) (arrowInclusion (k := k) c z)) by
    induction x using DirectSum.induction_on with
    | zero => simp
    | add x x' h₁ h₂ => simp [h₁, h₂]
    | of a x =>
      induction y using DirectSum.induction_on with
      | zero => simp
      | add y y' h₁ h₂ => simp [h₁, h₂]
      | of b y =>
        induction z using DirectSum.induction_on with
        | zero => simp
        | add z z' h₁ h₂ => simp [h₁, h₂]
        | of c z => simpa [arrowInclusion, DirectSum.lof_eq_of] using h a x b y c z
  intro a x b y c z
  let x' : Arrow H := ⟨a, x⟩
  let y' : Arrow H := ⟨b, y⟩
  let z' : Arrow H := ⟨c, z⟩
  change desuspendedMul C (desuspendedMul C (Arrow.value (k := k) x')
    (Arrow.value (k := k) y')) (Arrow.value (k := k) z') =
    desuspendedMul C (Arrow.value (k := k) x') (desuspendedMul C (Arrow.value (k := k) y')
      (Arrow.value (k := k) z'))
  rw [desuspendedMul_homogeneous C x'.deg _ _ (Arrow.value_mem x'),
    map_smul, LinearMap.smul_apply,
    desuspendedMul_homogeneous C (x'.deg + y'.deg + 1) _ _ (binary_pure_homogeneous C x' y'),
    desuspendedMul_homogeneous C y'.deg _ _ (Arrow.value_mem y'),
    map_smul, desuspendedMul_homogeneous C x'.deg _ _ (Arrow.value_mem x'),
    binary_signed_assoc C x'.deg y'.deg z'.deg _ _ _
      (Arrow.value_mem x') (Arrow.value_mem y') (Arrow.value_mem z')]
  simp only [smul_smul]
  have he : x'.deg + y'.deg + 1 + 1 = (x'.deg + 1) + (y'.deg + 1) := by abel
  rw [he, sign_add (x'.deg + 1) (y'.deg + 1)]
  congr 1
  calc
    _ = (koszulSign k (x'.deg + 1) * koszulSign k (x'.deg + 1)) *
        (koszulSign k (x'.deg + 1) * koszulSign k (y'.deg + 1)) := by ring
    _ = _ := by rw [sign_sq, one_mul, mul_comm]

private noncomputable def identityArrow (C : MinimalCategory k H) (o : O) : Arrow H :=
  ⟨(o, o, -1), Classical.choose (C.identities o)⟩

private noncomputable def identityValue (C : MinimalCategory k H) (o : O) : Total H :=
  Arrow.value (k := k) (identityArrow C o)

private theorem desuspendedMul_unit_left (C : MinimalCategory k H) [DecidableEq O]
    (o : O) (a : Arrow H) :
    desuspendedMul C (identityValue C o) (Arrow.value (k := k) a) =
      if o = a.src then Arrow.value (k := k) a else 0 := by
  have hdeg := Arrow.value_mem (k := k) (identityArrow C o)
  unfold identityValue
  rw [desuspendedMul_homogeneous C (-1) _ _ hdeg]
  simp only [neg_add_cancel, sign_zero, one_smul]
  by_cases ho : o = a.src
  · rcases a with ⟨⟨s, t, d⟩, y⟩
    change o = s at ho
    subst o
    simp only [Arrow.src, if_pos rfl, binary_apply]
    exact (Classical.choose_spec (C.identities s)).1 t d y
  · rw [if_neg ho]
    exact binary_pure_mismatch C (identityArrow C o) a ho

private theorem desuspendedMul_unit_right (C : MinimalCategory k H) [DecidableEq O]
    (a : Arrow H) (o : O) :
    desuspendedMul C (Arrow.value (k := k) a) (identityValue C o) =
      if a.dst = o then Arrow.value (k := k) a else 0 := by
  unfold identityValue
  rw [desuspendedMul_homogeneous C a.deg _ _ (Arrow.value_mem a)]
  by_cases ho : a.dst = o
  · rcases a with ⟨⟨s, t, d⟩, y⟩
    change t = o at ho
    subst o
    simp only [Arrow.dst, if_pos rfl, binary_apply]
    change koszulSign k (d + 1) •
        C.b 2 ![arrowInclusion (k := k) _ y,
          arrowInclusion (k := k) _ (Classical.choose (C.identities t))] =
      arrowInclusion (k := k) _ y
    rw [(Classical.choose_spec (C.identities t)).2 s d y, smul_smul, sign_sq, one_smul]
  · rw [if_neg ho, binary_pure_mismatch C a (identityArrow C o) ho, smul_zero]

private theorem desuspendedMul_degree (C : MinimalCategory k H) {d e : ℤ}
    {x y : Total H} (hx : x ∈ homogeneous (k := k) (H := H) d)
    (hy : y ∈ homogeneous (k := k) (H := H) e) :
    desuspendedMul C x y ∈ homogeneous (k := k) (H := H) (d + e + 1) := by
  let dest := homogeneous (k := k) (H := H) (d + e + 1)
  change desuspendedMul C x y ∈ dest
  apply Submodule.iSup_induction (motive := fun x => desuspendedMul C x y ∈ dest) _ hx
  · rintro p _ ⟨x', rfl⟩
    let a : Arrow H := ⟨(p.1, p.2, d), x'⟩
    change desuspendedMul C (Arrow.value (k := k) a) y ∈ dest
    apply Submodule.iSup_induction
      (motive := fun y => desuspendedMul C (Arrow.value (k := k) a) y ∈ dest) _ hy
    · rintro q _ ⟨y', rfl⟩
      let b : Arrow H := ⟨(q.1, q.2, e), y'⟩
      change desuspendedMul C (Arrow.value (k := k) a) (Arrow.value (k := k) b) ∈ dest
      rw [desuspendedMul_homogeneous C a.deg _ _ (Arrow.value_mem a)]
      exact dest.smul_mem _ (binary_pure_homogeneous C a b)
    · simp
    · intro y z hy hz
      rw [map_add]
      exact dest.add_mem hy hz
  · simp
  · intro x z hx hz
    rw [map_add, LinearMap.add_apply]
    exact dest.add_mem hx hz

private theorem corner_project_range (C : MinimalCategory k H) [DecidableEq O]
    (s t : O) (d : ℤ) (x : Total H) (hx : x ∈ homogeneous (k := k) (H := H) d) :
    desuspendedMul C (desuspendedMul C (identityValue C s) x) (identityValue C t) ∈
      (arrowInclusion (k := k) (H := H) (s, t, d)).range := by
  let F := (desuspendedMul C).flip (identityValue C t) ∘ₗ desuspendedMul C (identityValue C s)
  change F x ∈ _
  apply Submodule.iSup_induction (motive := fun x => F x ∈ _) _ hx
  · rintro ⟨p, q⟩ _ ⟨y, rfl⟩
    let a : Arrow H := ⟨(p, q, d), y⟩
    change desuspendedMul C (desuspendedMul C (identityValue C s) (Arrow.value (k := k) a))
      (identityValue C t) ∈ _
    have hsrc : a.src = p := rfl
    have hdst : a.dst = q := rfl
    rw [desuspendedMul_unit_left, hsrc]
    by_cases hsp : s = p
    · rw [if_pos hsp, desuspendedMul_unit_right, hdst]
      by_cases hqt : q = t
      · rw [if_pos hqt]
        have hy : a.value (k := k) ∈ (arrowInclusion (k := k) (H := H) (p, q, d)).range := ⟨y, rfl⟩
        rw [← hsp, hqt] at hy
        exact hy
      · rw [if_neg hqt]
        exact Submodule.zero_mem _
    · rw [if_neg hsp, map_zero, LinearMap.zero_apply]
      exact Submodule.zero_mem _
  · simp
  · intro x y hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy

private theorem lof_eq_inclusion [DecidableEq (O × O × ℤ)] (a : O × O × ℤ) :
    DirectSum.lof k _ H a = arrowInclusion (k := k) a := by
  unfold arrowInclusion
  congr
  exact Subsingleton.elim _ _

/- Right multipliers give a unital algebra even when the total algebra has infinitely many objects. -/
section RightMultipliers

variable (m : Total H →ₗ[k] Total H →ₗ[k] Total H)

private abbrev rightMultiplierAlgebra :=
  (Subalgebra.centralizer k (Set.range m))ᵐᵒᵖ

private abbrev rightMultiplierMap (r : rightMultiplierAlgebra m) :
    Module.End k (Total H) := r.unop.1

private theorem rightMultiplier_comm (r : rightMultiplierAlgebra m) (x y : Total H) :
    rightMultiplierMap m r (m x y) = m x (rightMultiplierMap m r y) := by
  have he := (Subalgebra.mem_centralizer_iff k).mp r.unop.2 (m x) ⟨x, rfl⟩
  exact (DFunLike.congr_fun he y).symm

private noncomputable def rightRegular
    (hm : ∀ x y z, m (m x y) z = m x (m y z))
    (a : Total H) : rightMultiplierAlgebra m :=
  MulOpposite.op ⟨m.flip a, (Subalgebra.mem_centralizer_iff k).mpr (by
    rintro _ ⟨x, rfl⟩
    apply LinearMap.ext
    intro y
    exact (hm x y a).symm)⟩

private theorem rightRegular_apply (hm : ∀ x y z, m (m x y) z = m x (m y z))
    (a b : Total H) : rightMultiplierMap m (rightRegular m hm a) b = m b a := rfl

private theorem rightRegular_mul (hm : ∀ x y z, m (m x y) z = m x (m y z))
    (a b : Total H) :
    rightRegular m hm a * rightRegular m hm b = rightRegular m hm (m a b) := by
  apply MulOpposite.unop_injective
  apply Subtype.ext
  apply LinearMap.ext
  intro c
  exact hm c a b

private noncomputable def rightRegularLinear
    (hm : ∀ x y z, m (m x y) z = m x (m y z)) :
    Total H →ₗ[k] rightMultiplierAlgebra m where
  toFun := rightRegular m hm
  map_add' a b := by
    apply MulOpposite.unop_injective
    apply Subtype.ext
    apply LinearMap.ext
    intro c
    change m c (a + b) = m c a + m c b
    exact map_add (m c) a b
  map_smul' t a := by
    apply MulOpposite.unop_injective
    apply Subtype.ext
    apply LinearMap.ext
    intro c
    change m c (t • a) = t • m c a
    exact map_smul (m c) t a

private noncomputable def rowAction (g : O → Total H) : Module.End k (Total H) := by
  classical
  exact DirectSum.toModule k _ _ (fun a => (m.flip (g a.2.1)).comp (arrowInclusion (k := k) a))

private theorem rowAction_pure (g : O → Total H) (a : Arrow H) :
    rowAction m g (Arrow.value (k := k) a) = m (Arrow.value (k := k) a) (g a.dst) := by
  classical
  simp [rowAction, Arrow.value, Arrow.dst, arrowInclusion, DirectSum.toModule_lof]

variable (e : O → Total H)

private theorem rowAction_onRight [DecidableEq O]
    (hr' : ∀ (a : Arrow H) (r : O), m (Arrow.value (k := k) a) (e r) =
      if a.dst = r then Arrow.value (k := k) a else 0)
    (g : O → Total H) (r : O) (x : Total H) :
    rowAction m g (m x (e r)) = m (m x (e r)) (g r) := by
  classical
  have hlin : (rowAction m g).comp (m.flip (e r)) =
      (m.flip (g r)).comp (m.flip (e r)) := by
    letI : DecidableEq (O × O × ℤ) := Classical.decEq _
    apply DirectSum.linearMap_ext k
    intro a
    apply LinearMap.ext
    intro y
    let z : Arrow H := ⟨a, y⟩
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, lof_eq_inclusion]
    change rowAction m g (m (Arrow.value (k := k) z) (e r)) =
      m (m (Arrow.value (k := k) z) (e r)) (g r)
    rw [hr']
    by_cases hzr : z.dst = r
    · rw [if_pos hzr, rowAction_pure, hzr]
    · simp [if_neg hzr]
  exact DFunLike.congr_fun hlin x

private noncomputable def rowMultiplier [DecidableEq O]
    (hm : ∀ x y z, m (m x y) z = m x (m y z))
    (hr' : ∀ (a : Arrow H) (r : O), m (Arrow.value (k := k) a) (e r) =
      if a.dst = r then Arrow.value (k := k) a else 0)
    (g : O → Total H) : rightMultiplierAlgebra m :=
  MulOpposite.op ⟨rowAction m g, (Subalgebra.mem_centralizer_iff k).mpr (by
    rintro _ ⟨x, rfl⟩
    letI : DecidableEq (O × O × ℤ) := Classical.decEq _
    apply DirectSum.linearMap_ext k
    intro a
    apply LinearMap.ext
    intro y
    let z : Arrow H := ⟨a, y⟩
    simp only [LinearMap.comp_apply, Module.End.mul_apply, lof_eq_inclusion]
    change m x (rowAction m g (Arrow.value (k := k) z)) =
      rowAction m g (m x (Arrow.value (k := k) z))
    rw [rowAction_pure, ← hm]
    have hfixed : m (m x (Arrow.value (k := k) z)) (e z.dst) =
        m x (Arrow.value (k := k) z) := by rw [hm, hr', if_pos rfl]
    calc
      _ = m (m (m x (Arrow.value (k := k) z)) (e z.dst)) (g z.dst) :=
        congrArg (fun z' => m z' (g z.dst)) hfixed.symm
      _ = rowAction m g (m (m x (Arrow.value (k := k) z)) (e z.dst)) :=
        (rowAction_onRight m e hr' g z.dst (m x (Arrow.value (k := k) z))).symm
      _ = _ := congrArg (rowAction m g) hfixed)⟩

private theorem rowMultiplier_select [DecidableEq O]
    (hm : ∀ x y z, m (m x y) z = m x (m y z))
    (hr' : ∀ (a : Arrow H) (r : O), m (Arrow.value (k := k) a) (e r) =
      if a.dst = r then Arrow.value (k := k) a else 0)
    (g : O → Total H) (r : O) :
    rightRegular m hm (e r) * rowMultiplier m e hm hr' g =
      rightRegular m hm (m (e r) (g r)) := by
  apply MulOpposite.unop_injective
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  change rowAction m g (m x (e r)) = m x (m (e r) (g r))
  rw [rowAction_onRight m e hr', hm]

private theorem rightMultiplier_separate [DecidableEq O]
    (hm : ∀ x y z, m (m x y) z = m x (m y z))
    (hr' : ∀ (a : Arrow H) (r : O), m (Arrow.value (k := k) a) (e r) =
      if a.dst = r then Arrow.value (k := k) a else 0)
    (x y : rightMultiplierAlgebra m)
    (h : ∀ r, rightRegular m hm (e r) * x = rightRegular m hm (e r) * y) : x = y := by
  classical
  apply MulOpposite.unop_injective
  apply Subtype.ext
  letI : DecidableEq (O × O × ℤ) := Classical.decEq _
  apply DirectSum.linearMap_ext k
  intro a
  apply LinearMap.ext
  intro b
  let z : Arrow H := ⟨a, b⟩
  have he := congrArg (fun T => rightMultiplierMap m T (Arrow.value (k := k) z)) (h z.dst)
  change rightMultiplierMap m x (m (Arrow.value (k := k) z) (e z.dst)) =
    rightMultiplierMap m y (m (Arrow.value (k := k) z) (e z.dst)) at he
  rw [hr', if_pos rfl] at he
  simpa only [LinearMap.comp_apply, lof_eq_inclusion, z, Arrow.value, rightMultiplierMap] using he

private theorem rightMultiplier_extract
    (hm : ∀ x y z, m (m x y) z = m x (m y z))
    (a : Total H) (x : rightMultiplierAlgebra m)
    (h : rightRegular m hm a * x = x) :
    rightRegular m hm (rightMultiplierMap m x a) = x := by
  apply MulOpposite.unop_injective
  apply Subtype.ext
  apply LinearMap.ext
  intro y
  change m y (rightMultiplierMap m x a) = rightMultiplierMap m x y
  rw [← rightMultiplier_comm]
  exact congrArg (fun T => rightMultiplierMap m T y) h

end RightMultipliers

private noncomputable def assemble
    (F : ∀ n : ℕ, ∀ a : Fin n → O × O × ℤ,
      MultilinearMap k (fun i => H (a i)) (Total H)) : Components k (Total H) := by
  classical
  exact fun n => MultilinearMap.fromDirectSumEquiv (F n)

private theorem assemble_pure
    (F : ∀ n : ℕ, ∀ a : Fin n → O × O × ℤ,
      MultilinearMap k (fun i => H (a i)) (Total H))
    (n : ℕ) (a : Fin n → O × O × ℤ) (x : ∀ i, H (a i)) :
    onWord (assemble F) (ofTuple a x) = F n a x := by
  classical
  rw [onWord_ofTuple]
  have he := MultilinearMap.fromDirectSumEquiv_symm_apply (assemble F n) a
  have he' : (MultilinearMap.fromDirectSumEquiv (F n)).compLinearMap
      (fun i => arrowInclusion (k := k) (a i)) = F n a := by
    symm
    simpa only [assemble, LinearEquiv.symm_apply_apply, arrowInclusion] using he
  exact DFunLike.congr_fun he' x

private theorem homogeneous_tuple_induction {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℤ) (Q : (ι → Total H) → Prop)
    (pure : ∀ x : ι → Total H,
      (∀ i, ∃ p : O × O, x i ∈
        (arrowInclusion (k := k) (H := H) (p.1, p.2, d i)).range) → Q x)
    (zero : ∀ x (i : ι), Q (Function.update x i 0))
    (add : ∀ x (i : ι) y z, Q (Function.update x i y) →
      Q (Function.update x i z) → Q (Function.update x i (y + z)))
    (x : ι → Total H) (hx : ∀ i, x i ∈ homogeneous (k := k) (H := H) (d i)) : Q x := by
  classical
  let pureAt (i : ι) (z : Total H) : Prop :=
    ∃ p : O × O, z ∈ (arrowInclusion (k := k) (H := H) (p.1, p.2, d i)).range
  have step (s : Finset ι) : ∀ x : ι → Total H,
      (∀ i ∈ s, x i ∈ homogeneous (k := k) (H := H) (d i)) →
      (∀ i ∉ s, pureAt i (x i)) → Q x := by
    induction s using Finset.induction_on with
    | empty =>
      intro x _ h
      exact pure x (fun i => h i (Finset.notMem_empty i))
    | @insert i s his ih =>
      intro x hx hp
      have hxi := hx i (Finset.mem_insert_self i s)
      rw [← Function.update_eq_self i x]
      apply Submodule.iSup_induction (motive := fun y => Q (Function.update x i y)) _ hxi
      · intro p y hy
        apply ih (Function.update x i y)
        · intro j hj
          have hji : j ≠ i := fun h => his (h ▸ hj)
          rw [Function.update_of_ne hji]
          exact hx j (Finset.mem_insert_of_mem hj)
        · intro j hj
          by_cases hji : j = i
          · subst j
            rw [Function.update_self]
            exact ⟨p, hy⟩
          · rw [Function.update_of_ne hji]
            exact hp j (by simpa [hji] using hj)
      · exact zero x i
      · exact add x i
  exact step Finset.univ x (fun i _ => hx i) (by simp)

private theorem hasDegree_of_pure (f : Components k (Total H)) (shift : ℤ)
    (h : ∀ (n : ℕ) (a : Fin n → O × O × ℤ) (x : ∀ i, H (a i)),
      f n (fun i => arrowInclusion (k := k) (a i) (x i)) ∈
        homogeneous (k := k) (H := H) ((∑ i, (a i).2.2) + shift)) :
    HasDegree f shift := by
  classical
  intro n d x hx
  let dest := homogeneous (k := k) (H := H) ((∑ i, d i) + shift)
  apply homogeneous_tuple_induction d (fun x => f n x ∈ dest) _ _ _ x hx
  · intro y hy
    choose p hp using hy
    choose u hu using hp
    have he : (fun i => arrowInclusion (k := k) ((p i).1, (p i).2, d i) (u i)) = y :=
      funext hu
    rw [← he]
    exact h n (fun i => ((p i).1, (p i).2, d i)) u
  · intro y i
    have hz := (f n).map_coord_zero i (show Function.update y i 0 i = (0 : Total H) by simp)
    rw [hz]
    exact dest.zero_mem
  · intro y i z w hz hw
    rw [(f n).map_update_add y i z w]
    exact dest.add_mem hz hw





private def arrowSign (a : Arrow H) : k := koszulSign k a.deg

private theorem weight_arrowSign (xs : List (Arrow H)) :
    weight (arrowSign (k := k)) xs = koszulSign k (wordDegree xs) := by
  induction xs with
  | nil => exact (sign_zero (k := k)).symm
  | cons a xs ih =>
    rw [show wordDegree (a :: xs) = a.deg + wordDegree xs from rfl,
      sign_add]
    change arrowSign a * weight (arrowSign (k := k)) xs = _
    rw [ih]
    rfl

private theorem onWord_eq_length (f : Components k (Total H)) (xs : List (Arrow H))
    {n : ℕ} (h : xs.length = n) (x : Fin n → Total H)
    (hx : ∀ i : Fin xs.length, Arrow.value (k := k) xs[i.val] = x (Fin.cast h i)) :
    onWord f xs = f n x := by
  subst n
  exact congrArg (f xs.length) (funext hx)

private theorem wordDegree_prefix (xs : List (Arrow H)) (d : ℕ → ℤ)
    (hd : ∀ i, ∀ hi : i < xs.length, xs[i].deg = d i)
    (s : ℕ) (hs : s ≤ xs.length) :
    wordDegree (xs.take s) = ∑ i ∈ Finset.range s, d i := by
  let ys := xs.take s
  have hlen : ys.length = s := by simp [ys, min_eq_left hs]
  have he : ys.map Arrow.deg = List.ofFn (fun i : Fin s => d i.val) := by
    apply List.ext_getElem
    · simpa using hlen
    · intro i h1 h2
      simp only [ys, List.getElem_map, List.getElem_take, List.getElem_ofFn]
      exact hd _ _
  change (ys.map Arrow.deg).sum = _
  rw [he, List.sum_ofFn, Fin.sum_univ_eq_sum_range]

private theorem insert_block_onWord (C : MinimalCategory k H) (f : Components k (Total H))
    (xs : List (Arrow H)) (x : ℕ → Total H)
    (hx : ∀ i, ∀ hi : i < xs.length, Arrow.value (k := k) xs[i] = x i)
    (s t : ℕ) (ht : 1 ≤ t) (hst : s + t ≤ xs.length) :
    (match fused C ((xs.drop s).take t) with
    | none => 0
    | some a => onWord f (xs.take s ++ a :: (xs.drop s).drop t)) =
    f (xs.length + 1 - t) (fun i =>
      if i.val < s then x i.val
      else if i.val = s then C.b t (fun j => x (s + j.val))
      else x (i.val + t - 1)) := by
  let v := (xs.drop s).take t
  have hv : v.length = t := by simp [v, Nat.min_eq_left (show t ≤ xs.length - s by omega)]
  have hb : onWord C.b v = C.b t (fun j => x (s + j.val)) := by
    apply onWord_eq_length _ _ hv
    intro j
    simp only [v, List.getElem_take, List.getElem_drop, Fin.val_cast]
    exact hx _ _
  have hval := fused_value C v
  rw [hb] at hval
  dsimp only [v] at hval
  cases ha : fused C ((xs.drop s).take t) with
  | none =>
    rw [ha] at hval
    symm
    apply (f _).map_coord_zero ⟨s, by omega⟩
    simp [hval.symm]
  | some a =>
    rw [ha] at hval
    have hlen : (xs.take s ++ a :: (xs.drop s).drop t).length = xs.length + 1 - t := by
      simp only [List.length_append, List.length_take, List.length_cons, List.length_drop]
      omega
    apply onWord_eq_length _ _ hlen
    intro i
    have htake : (xs.take s).length = s := by simp [Nat.min_eq_left (show s ≤ xs.length by omega)]
    have hi : i.val < xs.length + 1 - t := by rw [← hlen]; exact i.isLt
    simp only [Fin.val_cast]
    by_cases hlt : i.val < s
    · have hlt' : i.val < (xs.take s).length := by omega
      rw [if_pos hlt, List.getElem_append_left hlt', List.getElem_take]
      exact hx _ _
    · rw [if_neg hlt, List.getElem_append_right (show (xs.take s).length ≤ i.val by omega)]
      by_cases heq : i.val = s
      · have hz : i.val - (xs.take s).length = 0 := by omega
        simp only [if_pos heq, List.getElem_cons, hz]
        exact hval
      · have hpos : i.val - (xs.take s).length ≠ 0 := by omega
        rw [if_neg heq, List.getElem_cons, dif_neg hpos, List.getElem_drop, List.getElem_drop, hx]
        congr 1
        omega

/- Compare the word operations with the insertion and binary sums of the formal statement. -/
private theorem bar_onWord (C : MinimalCategory k H) (f : Components k (Total H))
    (m : Total H →ₗ[k] Total H →ₗ[k] Total H)
    (hm : ∀ x y z, m (m x y) z = m x (m y z))
    (xs : List (Arrow H)) (d : ℕ → ℤ) (x : ℕ → Total H)
    (hd : ∀ i, ∀ hi : i < xs.length, xs[i].deg = d i)
    (hx : ∀ i, ∀ hi : i < xs.length, Arrow.value (k := k) xs[i] = x i) :
    bar (arrowSign (k := k)) (fused C) (fun w => rightRegular m hm (onWord f w)) xs =
      rightRegular m hm (insertSum f C.b xs.length d x) := by
  let J := rightRegularLinear m hm
  unfold bar insertSum
  change _ = J (∑ width ∈ _, ∑ start ∈ _, _)
  rw [splitSum_blocks _ _ (by intro u z; rfl), map_sum]
  apply Finset.sum_congr rfl
  intro t ht
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  simp only [Finset.mem_Icc, Finset.mem_range] at ht hs
  have hst : s + t ≤ xs.length := by omega
  rw [weight_arrowSign, wordDegree_prefix xs d hd s (by omega), map_smul]
  have he := insert_block_onWord C f xs x hx s t ht.1 hst
  cases ha : fused C ((xs.drop s).take t) with
  | none =>
    simp only [ha] at he
    rw [← he, map_zero, smul_zero]
  | some a =>
    simp only [ha] at he
    rw [← he]
    rfl

private theorem conv_onWord (C : MinimalCategory k H) (f : Components k (Total H))
    (h0 : f 0 = 0) (hf : HasDegree f 0)
    (xs : List (Arrow H)) (x : ℕ → Total H)
    (hx : ∀ i, ∀ hi : i < xs.length, Arrow.value (k := k) xs[i] = x i) :
    let m := desuspendedMul C
    let J := rightRegularLinear m (desuspendedMul_assoc C)
    conv (arrowSign (k := k)) 1 (fun w => J (onWord f w)) (fun w => J (onWord f w)) xs =
      -J (∑ cut ∈ Finset.Icc 1 (xs.length - 1),
        C.b 2 ![f cut (fun i => x i.val), f (xs.length - cut) (fun i => x (cut + i.val))]) := by
  dsimp only
  have hz : onWord f [] = 0 := by simp [onWord, h0]
  unfold conv
  let J := rightRegularLinear (desuspendedMul C) (desuspendedMul_assoc C)
  change _ = -J _
  rw [splitSum_middle _ _ (by intro v; simp [hz]) (by intro u; simp [hz])]
  calc
    _ = J (∑ cut ∈ Finset.Icc 1 (xs.length - 1),
        -(C.b 2 ![f cut (fun i => x i.val), f (xs.length - cut) (fun i => x (cut + i.val))])) := ?_
    _ = _ := by rw [Finset.sum_neg_distrib]; exact map_neg J _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Finset.mem_Icc] at hi
  have hil : i ≤ xs.length := by omega
  change weight _ _ ^ 1 • (J _ * J _) = J _
  rw [pow_one, weight_arrowSign]
  have hmul (a b : Total H) : J a * J b = J (desuspendedMul C a b) :=
    rightRegular_mul (desuspendedMul C) (desuspendedMul_assoc C) a b
  rw [hmul, ← map_smul]
  congr 1
  have hd := onWord_degree hf (xs.take i)
  rw [add_zero] at hd
  rw [desuspendedMul_homogeneous C _ _ _ hd, smul_smul, sign_add_one, mul_neg, sign_sq,
    neg_one_smul, binary_apply]
  have hleft : onWord f (xs.take i) = f i (fun j => x j.val) := by
    apply onWord_eq_length _ _ (by simp [Nat.min_eq_left hil])
    intro j
    change (xs.take i)[j.val].value = x j.val
    rw [List.getElem_take]
    exact hx _ _
  have hright : onWord f (xs.drop i) = f (xs.length - i) (fun j => x (i + j.val)) := by
    apply onWord_eq_length _ _ List.length_drop
    intro j
    change (xs.drop i)[j.val].value = x (i + j.val)
    rw [List.getElem_drop]
    exact hx _ _
  rw [hleft, hright]

private theorem rightRegular_injective (C : MinimalCategory k H) :
    Function.Injective (rightRegularLinear (desuspendedMul C) (desuspendedMul_assoc C)) := by
  classical
  intro x y h
  let m := desuspendedMul C
  have he (o : O) : m (identityValue C o) x = m (identityValue C o) y :=
    congrArg (fun a => rightMultiplierMap m a (identityValue C o)) h
  apply DirectSum.ext_component k
  intro a
  have hproj : (DirectSum.component k _ H a).comp (m (identityValue C a.1)) =
      DirectSum.component k _ H a := by
    letI : DecidableEq (O × O × ℤ) := Classical.decEq _
    apply DirectSum.linearMap_ext k
    intro b
    apply LinearMap.ext
    intro z
    let bz : Arrow H := ⟨b, z⟩
    simp only [LinearMap.comp_apply, lof_eq_inclusion]
    change DirectSum.component k _ H a (m (identityValue C a.1) (bz.value (k := k))) =
      DirectSum.component k _ H a (bz.value (k := k))
    rw [desuspendedMul_unit_left]
    by_cases hab : a.1 = bz.src
    · rw [if_pos hab]
    · have hne : b ≠ a := fun h => hab (congrArg Prod.fst h).symm
      rw [if_neg hab, map_zero]
      simp [bz, Arrow.value, arrowInclusion, DirectSum.component.of, hne]
  simpa only [← LinearMap.comp_apply, hproj] using congrArg (DirectSum.component k _ H a) (he a.1)

private abbrev Multiplier (C : MinimalCategory k H) :=
  rightMultiplierAlgebra (desuspendedMul C)

private theorem multiplier_neg_neg (C : MinimalCategory k H) (x : Multiplier C) : - -x = x := by
  apply MulOpposite.unop_injective
  change - -x.unop = x.unop
  exact neg_neg x.unop

private noncomputable abbrev regular (C : MinimalCategory k H) :
    Total H →ₗ[k] Multiplier C :=
  rightRegularLinear (desuspendedMul C) (desuspendedMul_assoc C)

private theorem regular_mul (C : MinimalCategory k H) (a b : Total H) :
    regular C a * regular C b = regular C (desuspendedMul C a b) :=
  rightRegular_mul (desuspendedMul C) (desuspendedMul_assoc C) a b

private noncomputable def gaugeRows (C : MinimalCategory k H) (f : Components k (Total H))
    (xs : List (Arrow H)) : Multiplier C := by
  classical
  exact match xs with
  | [] => 1
  | a :: w => rowMultiplier (desuspendedMul C) (identityValue C) (desuspendedMul_assoc C)
      (desuspendedMul_unit_right C) (fun r =>
        if r = a.src then 0 else onWord f (identityArrow C r :: a :: w))

private noncomputable def regularWord (C : MinimalCategory k H) (f : Components k (Total H))
    (xs : List (Arrow H)) : Multiplier C := regular C (onWord f xs)

private noncomputable def rowTarget (C : MinimalCategory k H) (f : Components k (Total H)) :
    List (Arrow H) → Multiplier C :=
  rowProject Arrow.src (fun o => regular C (identityValue C o))
    (conv (arrowSign (k := k)) 1 (gaugeRows C f) (regularWord C f))

/- Conjugate by the row gauge and keep only the row indexed by the first source. -/
private noncomputable def rowWord (C : MinimalCategory k H) (f : Components k (Total H)) :
    List (Arrow H) → Multiplier C :=
  solveRight (gaugeRows C f) (rowTarget C f)

private theorem regularWord_eq (C : MinimalCategory k H) (f : Components k (Total H))
    (hf : IsFormalityMorphism C.b f) :
    bar (arrowSign (k := k)) (fused C) (regularWord C f) =
      -conv (arrowSign (k := k)) 1 (regularWord C f) (regularWord C f) := by
  classical
  funext xs
  let a (i : ℕ) : Option (Arrow H) := xs[i]?
  let d (i : ℕ) : ℤ := ((a i).map Arrow.deg).getD 0
  let x (i : ℕ) : Total H := ((a i).map (Arrow.value (k := k))).getD 0
  have hd : ∀ i, ∀ hi : i < xs.length, xs[i].deg = d i := by
    intro i hi
    simp [d, a, List.getElem?_eq_getElem hi]
  have hx : ∀ i, ∀ hi : i < xs.length, Arrow.value (k := k) xs[i] = x i := by
    intro i hi
    simp [x, a, List.getElem?_eq_getElem hi]
  have hm (i : Fin xs.length) : x i.val ∈ homogeneous (k := k) (d i.val) := by
    simp only [← hd i.val i.isLt, ← hx i.val i.isLt]
    exact Arrow.value_mem _
  have he := hf.2.2.2 xs.length d x hm
  have hbar : bar (arrowSign (k := k)) (fused C) (regularWord C f) xs =
      regular C (insertSum f C.b xs.length d x) :=
    bar_onWord C f (desuspendedMul C) (desuspendedMul_assoc C) xs d x hd hx
  have hconv : conv (arrowSign (k := k)) 1 (regularWord C f) (regularWord C f) xs =
      -regular C _ := conv_onWord C f hf.1 hf.2.2.1 xs x hx
  simp only [Pi.neg_apply, hbar, hconv]
  exact (congrArg (regular C) he).trans (multiplier_neg_neg C _).symm

private theorem identity_orthogonal (C : MinimalCategory k H) [DecidableEq O] (r t : O) :
    regular C (identityValue C r) * regular C (identityValue C t) =
      if r = t then regular C (identityValue C r) else 0 := by
  change rightRegular (desuspendedMul C) (desuspendedMul_assoc C) (identityValue C r) *
    rightRegular (desuspendedMul C) (desuspendedMul_assoc C) (identityValue C t) = _
  rw [rightRegular_mul]
  change regular C (desuspendedMul C (identityValue C r) ((identityArrow C t).value (k := k))) = _
  rw [desuspendedMul_unit_left]
  change regular C (if r = t then identityValue C t else 0) = _
  by_cases h : r = t
  · subst t; simp
  · rw [if_neg h, if_neg h, map_zero]

private theorem fused_mismatch (C : MinimalCategory k H) (r : O) (a : Arrow H)
    (w v z : List (Arrow H)) (hr : r ≠ a.src)
    (h : v ++ z = identityArrow C r :: a :: w) : fused C v = none := by
  classical
  cases v with
  | nil => rfl
  | cons b v =>
    cases v with
    | nil => rfl
    | cons c v =>
      have h' : b = identityArrow C r ∧ c = a :=
        ⟨by simpa using congrArg List.head? h,
         by simpa using congrArg (fun l : List (Arrow H) => (l.drop 1).head?) h⟩
      rw [h'.1, h'.2]
      have hn : ¬isPath (identityArrow C r :: a :: v) := by
        intro hpath
        exact hr ((path_iff _).1 hpath 0 (by simp))
      simp [fused, hn]

private theorem rowWord_spec (C : MinimalCategory k H) (f : Components k (Total H))
    (hf : IsFormalityMorphism C.b f) :
    rowWord C f [] = 0 ∧
    rowProject Arrow.src (fun o => regular C (identityValue C o)) (rowWord C f) = rowWord C f ∧
    bar (arrowSign (k := k)) (fused C) (rowWord C f) =
      -conv (arrowSign (k := k)) 1 (rowWord C f) (rowWord C f) := by
  classical
  have hsingle (a : Arrow H) : onWord f [a] = a.value (k := k) := by
    exact hf.2.1 _ 
  have hz : regularWord C f [] = 0 := by simp [regularWord, onWord, hf.1]
  refine normalizeRows (arrowSign (k := k)) (fused C) ?_ Arrow.src
    (fun o => regular C (identityValue C o)) (identityArrow C)
    (fun _ _ h => (fused_data C h).1) (fused_mismatch C) ?_ ?_
    (identity_orthogonal C) (regularWord C f) (gaugeRows C f) hz rfl (regularWord_eq C f hf) ?_ ?_
  · intro v a h
    rw [weight_arrowSign, arrowSign, (fused_data C h).2.2.1, sign_add_one]
  · intro r
    exact sign_neg_one
  · exact rightMultiplier_separate (desuspendedMul C) (identityValue C)
      (desuspendedMul_assoc C) (desuspendedMul_unit_right C)
  · intro r
    rw [regularWord, hsingle]
    rfl
  · intro r a w
    unfold gaugeRows
    change rightRegular (desuspendedMul C) (desuspendedMul_assoc C) (identityValue C r) *
      rowMultiplier (desuspendedMul C) (identityValue C) (desuspendedMul_assoc C)
        (desuspendedMul_unit_right C) _ = _
    rw [rowMultiplier_select]
    by_cases h : r = a.src
    · rw [if_pos h, if_pos h]
      change regular C (desuspendedMul C (identityValue C r) 0) = 0
      rw [map_zero, map_zero]
    · rw [if_neg h, if_neg h]
      exact (regular_mul C _ _).symm

private theorem rowWord_single (C : MinimalCategory k H) (f : Components k (Total H))
    (hf : IsFormalityMorphism C.b f) (a : Arrow H) :
    rowWord C f [a] = regular C (a.value (k := k)) := by
  classical
  have hz := (rowWord_spec C f hf).1
  have hspec := congrFun
    (solveRight_spec (arrowSign (k := k)) (gaugeRows C f) (rowTarget C f) rfl) [a]
  change conv (arrowSign (k := k)) 0 (rowWord C f) (gaugeRows C f) [a] = rowTarget C f [a] at hspec
  have he : regularWord C f [a] = regular C (a.value (k := k)) := congrArg (regular C) (hf.2.1 _)
  have hfz : regularWord C f [] = 0 := by simp [regularWord, onWord, hf.1]
  simpa only [conv, splitSum, pow_zero, one_smul, hz, zero_mul, zero_add,
    show gaugeRows C f [] = 1 from rfl, mul_one, rowTarget, rowProject,
    rowId, List.head?_cons, Option.map_some, Option.getD_some, Function.comp_apply,
    hfz, mul_zero, smul_zero, he, weight, List.map_nil, List.prod_nil, one_pow,
    one_mul, add_zero, regular_mul,
    show desuspendedMul C (identityValue C a.src) a.value = a.value by
      rw [desuspendedMul_unit_left, if_pos rfl]] using hspec

private def starts (xs : List (Arrow H)) : Option O := xs.head?.map Arrow.src
private def ends (xs : List (Arrow H)) : Option O := xs.getLast?.map Arrow.dst

private def joins (x y : Option O) : Prop := ∀ a ∈ x, ∀ b ∈ y, a = b

private theorem isPath_append (xs ys : List (Arrow H)) :
    isPath (xs ++ ys) ↔ isPath xs ∧ isPath ys ∧ joins (ends xs) (starts ys) := by
  unfold isPath
  rw [List.isChain_append]
  have he : (∀ x ∈ xs.getLast?, ∀ y ∈ ys.head?, follows x y) ↔
      joins (ends xs) (starts ys) := by
    unfold joins ends starts follows
    cases xs.getLast? <;> cases ys.head? <;> simp
  rw [he]

private theorem ends_append (xs ys : List (Arrow H)) (hy : ys ≠ []) :
    ends (xs ++ ys) = ends ys := by
  unfold ends
  rw [List.getLast?_append_of_ne_nil _ hy]

private theorem starts_append (xs ys : List (Arrow H)) (hx : xs ≠ []) :
    starts (xs ++ ys) = starts xs := by
  cases xs with
  | nil => exact (hx rfl).elim
  | cons a xs => rfl

private theorem fused_isPath (C : MinimalCategory k H) (u v z : List (Arrow H)) (a : Arrow H)
    (h : fused C v = some a) : isPath (u ++ a :: z) ↔ isPath (u ++ v ++ z) := by
  obtain ⟨hs, he, _, hp⟩ := fused_data C h
  have hn : v ≠ [] := by intro hv; simp [hv] at hs
  rw [show u ++ a :: z = u ++ [a] ++ z by simp]
  rw [isPath_append (u ++ [a]) z, isPath_append (u ++ v) z,
    ends_append u [a] (by simp), ends_append u v hn,
    isPath_append u [a], isPath_append u v]
  have hsingle : isPath [a] := List.isChain_singleton a
  simp only [starts, ends] at *
  simp [hs, he, hp, hsingle]

private theorem fused_colId (C : MinimalCategory k H) (u v z : List (Arrow H)) (a : Arrow H)
    (h : fused C v = some a) :
    colId Arrow.dst (fun o => regular C (identityValue C o)) (u ++ a :: z) =
    colId Arrow.dst (fun o => regular C (identityValue C o)) (u ++ v ++ z) := by
  obtain ⟨hs, he, _, _⟩ := fused_data C h
  have hn : v ≠ [] := by intro hv; simp [hv] at hs
  have hc (w : List (Arrow H)) : colId Arrow.dst (fun o => regular C (identityValue C o)) w =
      ((ends w).map (fun o => regular C (identityValue C o))).getD 1 := by
    simp only [ends, colId, Option.map_map]
  rw [hc, hc, show u ++ a :: z = u ++ [a] ++ z by simp]
  cases z with
  | nil =>
    rw [List.append_nil, List.append_nil, ends_append u [a] (by simp), ends_append u v hn]
    simp [ends, he]
  | cons b z =>
    rw [ends_append _ _ (by simp), ends_append _ _ (by simp)]

private theorem path_glue (u : List (Arrow H)) (a : Arrow H) (v : List (Arrow H))
    (hu : u ≠ []) :
    isPath (u ++ a :: v) ↔ isPath u ∧ isPath (a :: v) ∧ (u.getLast hu).dst = a.src := by
  rw [isPath_append]
  simp [joins, starts, ends, List.getLast?_eq_getLast hu]

/- On composable words, select the last target. On mismatched words, return zero. -/
private noncomputable def clippedWord (C : MinimalCategory k H) (f : Components k (Total H)) :
    List (Arrow H) → Multiplier C :=
  clip isPath Arrow.dst (fun o => regular C (identityValue C o)) (rowWord C f)

private theorem clippedWord_eq (C : MinimalCategory k H) (f : Components k (Total H))
    (hf : IsFormalityMorphism C.b f) :
    bar (arrowSign (k := k)) (fused C) (clippedWord C f) =
      -conv (arrowSign (k := k)) 1 (clippedWord C f) (clippedWord C f) := by
  classical
  obtain ⟨hz, hr, hs⟩ := rowWord_spec C f hf
  exact clip_morphism _ _ _ _ _ _ (fused_isPath C) (fused_colId C) path_glue
    (identity_orthogonal C) _ hz hr hs

private noncomputable def clippedValue (C : MinimalCategory k H) (f : Components k (Total H))
    (xs : List (Arrow H)) : Total H := by
  classical
  exact match xs with
  | [] => 0
  | a :: w =>
    if isPath (a :: w) then
      let t := ((a :: w).getLast (by simp)).dst
      desuspendedMul C (rightMultiplierMap _ (rowWord C f (a :: w)) (identityValue C a.src))
        (identityValue C t)
    else 0

private theorem clippedValue_regular (C : MinimalCategory k H) (f : Components k (Total H))
    (hf : IsFormalityMorphism C.b f) (xs : List (Arrow H)) :
    regular C (clippedValue C f xs) = clippedWord C f xs := by
  classical
  obtain ⟨hz, hr, _⟩ := rowWord_spec C f hf
  cases xs with
  | nil => simp [clippedValue, clippedWord, clip, hz]
  | cons a w =>
    by_cases h : isPath (a :: w)
    · simp only [clippedValue, clippedWord, clip, if_pos h, colId,
        List.getLast?_eq_getLast (by simp : a :: w ≠ []), Option.map_some,
        Function.comp_apply, Option.getD_some]
      rw [← regular_mul]
      congr 1
      exact rightMultiplier_extract (desuspendedMul C) (desuspendedMul_assoc C) _ _ (congrFun hr (a :: w))
    · simp [clippedValue, clippedWord, clip, h]

private theorem clippedValue_single (C : MinimalCategory k H) (f : Components k (Total H))
    (hf : IsFormalityMorphism C.b f) (a : Arrow H) :
    clippedValue C f [a] = a.value (k := k) := by
  classical
  simp only [clippedValue, show isPath [a] from List.isChain_singleton a, if_true, rowWord_single C f hf]
  change desuspendedMul C (desuspendedMul C (identityValue C a.src) a.value)
    (identityValue C a.dst) = a.value
  rw [desuspendedMul_unit_left, if_pos rfl, desuspendedMul_unit_right, if_pos rfl]

private noncomputable def evalMultiplier (C : MinimalCategory k H) (x : Total H) :
    Multiplier C →ₗ[k] Total H where
  toFun r := rightMultiplierMap _ r x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/- Evaluate multiplier homogeneity using the degree shift on the total space. -/
private noncomputable def ofShift (C : MinimalCategory k H) (d : ℤ) : Submodule k (Multiplier C) where
  carrier := {r | ∀ (e : ℤ) (x : Total H), x ∈ homogeneous (k := k) e →
    evalMultiplier C x r ∈ homogeneous (k := k) (e + d)}
  zero_mem' e x _ := by rw [map_zero]; exact Submodule.zero_mem _
  add_mem' {r s} hr hs e x hx := by
    change evalMultiplier C x (r + s) ∈ _
    rw [map_add]
    exact Submodule.add_mem _ (hr e x hx) (hs e x hx)
  smul_mem' c r hr e x hx := by
    change evalMultiplier C x (c • r) ∈ _
    rw [map_smul]
    exact Submodule.smul_mem _ _ (hr e x hx)

private theorem ofShift_mul (C : MinimalCategory k H) {d e : ℤ} {r s : Multiplier C}
    (hr : r ∈ ofShift C d) (hs : s ∈ ofShift C e) : r * s ∈ ofShift C (d + e) := by
  intro z x hx
  change evalMultiplier C (evalMultiplier C x r) s ∈ _
  rw [← add_assoc]
  exact hs _ _ (hr z x hx)

private theorem regular_shift (C : MinimalCategory k H) {d : ℤ} {x : Total H}
    (hx : x ∈ homogeneous (k := k) d) :
    regular C x ∈ ofShift C (d + 1) := by
  intro e y hy
  change desuspendedMul C y x ∈ _
  rw [← add_assoc]
  exact desuspendedMul_degree C hy hx

private theorem gaugeRows_shift (C : MinimalCategory k H) (f : Components k (Total H))
    (hf : HasDegree f 0) (w : List (Arrow H)) : gaugeRows C f w ∈ ofShift C (wordDegree w) := by
  classical
  intro d x hx
  cases w with
  | nil => simpa [gaugeRows, wordDegree, evalMultiplier, rightMultiplierMap] using hx
  | cons a w =>
    let g (r : O) := if r = a.src then 0 else onWord f (identityArrow C r :: a :: w)
    change rowAction (desuspendedMul C) g x ∈ homogeneous (k := k) (d + wordDegree (a :: w))
    let Dest := homogeneous (k := k) (H := H) (d + wordDegree (a :: w))
    change rowAction (desuspendedMul C) g x ∈ Dest
    apply Submodule.iSup_induction (motive := fun x => rowAction (desuspendedMul C) g x ∈ Dest) _ hx
    · rintro p _ ⟨y, rfl⟩
      let b : Arrow H := ⟨(p.1, p.2, d), y⟩
      change rowAction (desuspendedMul C) g (Arrow.value (k := k) b) ∈ Dest
      rw [rowAction_pure]
      have hg : g b.dst ∈ homogeneous (k := k) (wordDegree (a :: w) - 1) := by
        unfold g
        split_ifs
        · exact Submodule.zero_mem _
        · have h := onWord_degree hf (identityArrow C b.dst :: a :: w)
          change onWord f (identityArrow C b.dst :: a :: w) ∈
            homogeneous (k := k) (-1 + wordDegree (a :: w) + 0) at h
          convert h using 1
          ring
      have hb := desuspendedMul_degree C (Arrow.value_mem (k := k) b) hg
      change desuspendedMul C (Arrow.value (k := k) b) (g b.dst) ∈
        homogeneous (k := k) (d + (wordDegree (a :: w) - 1) + 1) at hb
      change _ ∈ homogeneous (k := k) (d + wordDegree (a :: w))
      convert hb using 1
      ring
    · simp
    · intro y z hy hz
      rw [map_add]
      exact Dest.add_mem hy hz

private theorem splitSum_mem {L R : Type*} [AddCommMonoid R] [Module k R]
    (S : Submodule k R) (w : List L) (F : List L → List L → R)
    (h : ∀ x y, x ++ y = w → F x y ∈ S) : splitSum w F ∈ S := by
  classical
  rw [splitSum_range]
  exact S.sum_mem (fun i _ => h _ _ (List.take_append_drop i w))

private theorem rowTarget_shift (C : MinimalCategory k H) (f : Components k (Total H))
    (hf : HasDegree f 0) (w : List (Arrow H)) : rowTarget C f w ∈ ofShift C (wordDegree w + 1) := by
  unfold rowTarget rowProject
  have hId : rowId Arrow.src (fun o => regular C (identityValue C o)) w ∈ ofShift C 0 := by
    cases w with
    | nil =>
      intro d x hx
      simpa [rowId, evalMultiplier, rightMultiplierMap] using hx
    | cons a w =>
      change regular C (identityValue C a.src) ∈ ofShift C ((-1) + 1)
      exact regular_shift C (Arrow.value_mem (k := k) (identityArrow C a.src))
  rw [← zero_add (wordDegree w + 1)]
  apply ofShift_mul C hId
  unfold conv
  refine splitSum_mem (ofShift C (wordDegree w + 1)) w _ ?_
  intro u v hu
  apply Submodule.smul_mem
  rw [← hu, wordDegree_append, add_assoc]
  apply ofShift_mul C (gaugeRows_shift C f hf u)
  exact regular_shift C (by simpa only [add_zero] using onWord_degree hf v)

private theorem rowWord_shift (C : MinimalCategory k H) (f : Components k (Total H))
    (hf : HasDegree f 0) (w : List (Arrow H)) :
    rowWord C f w ∈ ofShift C (wordDegree w + 1) := by
  refine (measure (fun w : List (Arrow H) => w.length)).wf.induction (C := fun w => rowWord C f w ∈ ofShift C (wordDegree w + 1)) w ?_
  intro w ih
  unfold rowWord
  rw [solveRight.eq_1]
  let F (u v : List (Arrow H)) : Multiplier C :=
    if u.length < w.length then solveRight (gaugeRows C f) (rowTarget C f) u * gaugeRows C f v else 0
  change rowTarget C f w - splitSum w F ∈ ofShift C (wordDegree w + 1)
  have hs : splitSum w F ∈ ofShift C (wordDegree w + 1) := by
    refine splitSum_mem (ofShift C (wordDegree w + 1)) w F ?_
    intro u v hu
    unfold F
    split_ifs with h
    · rw [← hu, wordDegree_append]
      rw [show wordDegree u + wordDegree v + 1 = (wordDegree u + 1) + wordDegree v by abel]
      exact ofShift_mul C (ih u h) (gaugeRows_shift C f hf v)
    · exact Submodule.zero_mem _
  have hsub (r s : Multiplier C) : r - s = r + (-1 : k) • s := by
    apply MulOpposite.unop_injective
    apply Subtype.ext
    apply LinearMap.ext
    intro y
    change r.unop.val y - s.unop.val y = r.unop.val y + (-1 : k) • s.unop.val y
    rw [neg_one_smul, sub_eq_add_neg]
  rw [hsub]
  exact Submodule.add_mem _ (rowTarget_shift C f hf w) (Submodule.smul_mem _ _ hs)

private theorem clippedValue_range (C : MinimalCategory k H) (f : Components k (Total H))
    (hf : IsFormalityMorphism C.b f) (a : Arrow H) (w : List (Arrow H))
    (hp : isPath (a :: w)) :
    clippedValue C f (a :: w) ∈
      (arrowInclusion (k := k) (H := H) (a.src, ((a :: w).getLast (by simp)).dst,
        wordDegree (a :: w))).range := by
  classical
  simp only [clippedValue, if_pos hp]
  let x := evalMultiplier C (identityValue C a.src) (rowWord C f (a :: w))
  have hₓ := rowWord_shift C f hf.2.2.1 (a :: w) (-1) (identityValue C a.src)
    (Arrow.value_mem (k := k) (identityArrow C a.src))
  have hx : x ∈ homogeneous (k := k) (wordDegree (a :: w)) := by
    convert hₓ using 1
    abel
  have hr := congrFun (rowWord_spec C f hf).2.1 (a :: w)
  change regular C (identityValue C a.src) * rowWord C f (a :: w) = rowWord C f (a :: w) at hr
  have he := congrArg (evalMultiplier C (identityValue C a.src)) hr
  change rightMultiplierMap _ (rowWord C f (a :: w))
    (desuspendedMul C (identityValue C a.src) (identityValue C a.src)) = x at he
  have he' : desuspendedMul C (identityValue C a.src) x = x := by
    change desuspendedMul C (identityValue C a.src)
      (rightMultiplierMap _ (rowWord C f (a :: w)) (identityValue C a.src)) = x
    rw [← rightMultiplier_comm]
    exact he
  change desuspendedMul C x _ ∈ _
  have h := corner_project_range C a.src ((a :: w).getLast (by simp)).dst _ x hx
  rwa [he'] at h

/- At a single input letter, the cuts before and after it give linearity in that input. -/
section WordLinearity

variable {R : Type*} [Ring R] [Algebra k R]

private def LinearAt (k : Type u) [Field k] [∀ a, Module k (H a)]
    [Module k R] (F : List (Arrow H) → R) (u v : List (Arrow H))
    (a : O × O × ℤ) : Prop :=
  ∃ l : H a →ₗ[k] R, ∀ y, F (u ++ ⟨a, y⟩ :: v) = l y

private def WordLinear (k : Type u) [Field k] [∀ a, Module k (H a)]
    [Module k R] (F : List (Arrow H) → R) : Prop :=
  ∀ u v a, LinearAt k F u v a

private theorem splitSum_linear {L M : Type*} [AddCommGroup M] [Module k M]
    (w : List L) (F : List L → List L → M → R)
    (h : ∀ u v, u ++ v = w → ∃ l : M →ₗ[k] R, ∀ x, F u v x = l x) :
    ∃ l : M →ₗ[k] R, ∀ x, splitSum w (fun u v => F u v x) = l x := by
  classical
  let l (u v : List L) : M →ₗ[k] R :=
    if e : u ++ v = w then Classical.choose (h u v e) else 0
  refine ⟨splitSum w l, fun x => ?_⟩
  let e : (M →ₗ[k] R) →+ R := (LinearMap.applyₗ (R := k) x).toAddMonoidHom
  change _ = e (splitSum w l)
  rw [splitSum_map w e l]
  apply splitSum_congr
  intro u v he
  exact (Classical.choose_spec (h u v he) x).trans (by simp only [l, dif_pos he]; rfl)

private theorem window_linear (F G : List (Arrow H) → R)
    (u v : List (Arrow H)) (a : O × O × ℤ) (q : ℕ)
    (P : ℕ → Prop) [DecidablePred P]
    (hF : ∀ i j, i ++ j = v → P (u.length + 1 + i.length) → LinearAt k F u i a)
    (hG : WordLinear k G) :
    LinearAt k (fun w => splitSum w (fun x y =>
      if P x.length then weight (arrowSign (k := k)) x ^ q • (F x * G y) else 0)) u v a := by
  obtain ⟨l₁, hl₁⟩ := splitSum_linear u
    (fun x z y => if P x.length then weight (arrowSign (k := k)) x ^ q •
      (F x * G (z ++ ⟨a, y⟩ :: v)) else 0) (by
      intro x z _
      by_cases h : P x.length
      · obtain ⟨l, hl⟩ := hG z v a
        exact ⟨weight (arrowSign (k := k)) x ^ q • (LinearMap.mul k R (F x)).comp l,
          fun y => by simp [h, hl]⟩
      · exact ⟨0, by simp [h]⟩)
  obtain ⟨l₂, hl₂⟩ := splitSum_linear v
    (fun x z y => if P (u.length + 1 + x.length) then
      weight (arrowSign (k := k)) (u ++ ⟨a, (0 : H a)⟩ :: x) ^ q •
        (F (u ++ ⟨a, y⟩ :: x) * G z) else 0) (by
      intro x z hx
      by_cases h : P (u.length + 1 + x.length)
      · obtain ⟨l, hl⟩ := hF x z hx h
        exact ⟨weight (arrowSign (k := k)) (u ++ ⟨a, (0 : H a)⟩ :: x) ^ q •
          ((LinearMap.mul k R).flip (G z)).comp l, fun y => by simp [h, hl]⟩
      · exact ⟨0, by simp [h]⟩)
  refine ⟨l₁ + l₂, fun y => ?_⟩
  dsimp only
  rw [splitSum_pivot, LinearMap.add_apply, ← hl₁ y, ← hl₂ y]
  congr 1
  apply splitSum_congr
  intro x z _
  have he : (u ++ (⟨a, y⟩ : Arrow H) :: x).length = u.length + 1 + x.length := by
    simp only [List.length_append, List.length_cons]
    omega
  simp only [he, weight_append]
  rfl

private theorem conv_wordLinear (q : ℕ) (F G : List (Arrow H) → R)
    (hF : WordLinear k F) (hG : WordLinear k G) :
    WordLinear k (conv (arrowSign (k := k)) q F G) := by
  intro u v a
  obtain ⟨l, hl⟩ := window_linear F G u v a q (fun _ => True) (fun i _ _ _ => hF u i a) hG
  exact ⟨l, fun y => by simpa only [conv, if_true] using hl y⟩

private theorem solveRight_wordLinear (G F : List (Arrow H) → R)
    (hG : WordLinear k G) (hF : WordLinear k F) : WordLinear k (solveRight G F) := by
  intro u v a
  let size (p : List (Arrow H) × List (Arrow H)) := p.1.length + 1 + p.2.length
  have h (p : List (Arrow H) × List (Arrow H)) : LinearAt k (solveRight G F) p.1 p.2 a := by
    refine (measure size).wf.induction (C := fun p => LinearAt k (solveRight G F) p.1 p.2 a) p ?_
    intro p ih
    obtain ⟨l, hl⟩ := hF p.1 p.2 a
    obtain ⟨j, hj⟩ := window_linear (solveRight G F) G p.1 p.2 a 0
      (fun n => n < size p) (fun i z _ hi => ih (p.1, i) hi) hG
    refine ⟨l - j, fun y => ?_⟩
    rw [solveRight.eq_1, LinearMap.sub_apply, ← hl y, ← hj y]
    simp only [List.length_append, List.length_cons, size, pow_zero, one_smul]
    rw [show p.1.length + (p.2.length + 1) = p.1.length + 1 + p.2.length by omega]
  exact h (u, v)

end WordLinearity

private theorem word_pivot_tuple (u v : List (Arrow H)) (a : O × O × ℤ) (y : H a) :
    let w := u ++ (⟨a, (0 : H a)⟩ : Arrow H) :: v
    let i : Fin w.length := ⟨u.length, by dsimp [w]; simp only [List.length_append,List.length_cons]; omega⟩
    u ++ (⟨a, y⟩ : Arrow H) :: v =
      List.ofFn (Function.update (fun j : Fin w.length => w[j.val]) i ⟨a, y⟩) := by
  dsimp only
  apply List.ext_getElem
  · simp [Nat.add_assoc]
  · intro j hjleft _
    simp only [List.getElem_ofFn]
    by_cases h : j = u.length
    · subst j
      rw [Function.update_self, List.getElem_append_right (by omega)]
      simp
    · rw [Function.update_of_ne (fun hj => h (congrArg Fin.val hj))]
      by_cases hlt : j < u.length
      · rw [List.getElem_append_left hlt, List.getElem_append_left hlt]
      · have hj : u.length ≤ j := Nat.le_of_not_gt hlt
        have hne : j - u.length ≠ 0 := by omega
        have hjright : j < (u ++ (⟨a,0⟩ : Arrow H) :: v).length := by
          simpa only [List.length_append, List.length_cons] using hjleft
        change (u ++ (⟨a,y⟩ : Arrow H) :: v)[j]'hjleft =
          (u ++ (⟨a,0⟩ : Arrow H) :: v)[j]'hjright
        rw [List.getElem_append_right hj, List.getElem_append_right hj]
        simp only [List.getElem_cons, dif_neg hne]

private theorem onWord_linearAt (f : Components k (Total H))
    (u v : List (Arrow H)) (a : O × O × ℤ) :
    ∃ l : H a →ₗ[k] Total H, ∀ y, onWord f (u ++ ⟨a, y⟩ :: v) = l y := by
  let w := u ++ (⟨a, (0 : H a)⟩ : Arrow H) :: v
  let i : Fin w.length := ⟨u.length, by simp [w]⟩
  let base (j : Fin w.length) : Total H := Arrow.value (k := k) w[j.val]
  refine ⟨((f w.length).toLinearMap base i).comp (arrowInclusion (k := k) a), ?_⟩
  intro y
  have he := word_pivot_tuple u v a y
  change u ++ ⟨a, y⟩ :: v = List.ofFn (Function.update (fun j : Fin w.length => w[j.val]) i ⟨a, y⟩) at he
  have hlen : (u ++ (⟨a, y⟩ : Arrow H) :: v).length = w.length := by simp [w]
  rw [LinearMap.comp_apply, MultilinearMap.toLinearMap_apply]
  apply onWord_eq_length _ _ hlen
  intro j
  have hj : (u ++ (⟨a, y⟩ : Arrow H) :: v)[j.val] =
      Function.update (fun j : Fin w.length => w[j.val]) i ⟨a, y⟩ (Fin.cast hlen j) := by
    have hh := congrArg (fun l : List (Arrow H) => l[j.val]?) he
    rw [List.getElem?_eq_getElem j.isLt, List.getElem?_eq_getElem (by simpa using (Fin.cast hlen j).isLt),
      List.getElem_ofFn] at hh
    exact Option.some.inj hh
  rw [hj]
  by_cases h : Fin.cast hlen j = i
  · simp only [h, Function.update_self]; rfl
  · simp [Function.update_of_ne h, base]

private noncomputable def rowMultiplierLinear (C : MinimalCategory k H) :
    (O → Total H) →ₗ[k] Multiplier C := by
  classical
  let m := desuspendedMul C
  let e := identityValue C
  let hm := desuspendedMul_assoc C
  let hr' := desuspendedMul_unit_right C
  let R := rowMultiplier m e hm hr'
  refine ⟨⟨R, ?_⟩, ?_⟩
  · intro g h
    apply rightMultiplier_separate m e hm hr'
    intro r
    change rightRegular m hm (e r) * rowMultiplier m e hm hr' (g + h) =
      rightRegular m hm (e r) * (rowMultiplier m e hm hr' g + rowMultiplier m e hm hr' h)
    rw [mul_add, rowMultiplier_select, rowMultiplier_select, rowMultiplier_select]
    change regular C (m (e r) (g r + h r)) = regular C (m (e r) (g r)) + regular C (m (e r) (h r))
    rw [map_add, map_add]
  · intro c g
    apply rightMultiplier_separate m e hm hr'
    intro r
    change rightRegular m hm (e r) * rowMultiplier m e hm hr' (c • g) =
      rightRegular m hm (e r) * (c • rowMultiplier m e hm hr' g)
    rw [Algebra.mul_smul_comm, rowMultiplier_select, rowMultiplier_select]
    change regular C (m (e r) (c • g r)) = c • regular C (m (e r) (g r))
    rw [map_smul, map_smul]

private theorem gaugeRows_wordLinear (C : MinimalCategory k H) (f : Components k (Total H)) :
    WordLinear k (gaugeRows C f) := by
  classical
  intro u v a
  let head : O := ((u ++ (⟨a, (0 : H a)⟩ : Arrow H) :: v).head (by simp)).src
  have same (y : H a) : ((u ++ (⟨a, y⟩ : Arrow H) :: v).head (by simp)).src = head := by
    cases u <;> rfl
  have h (r : O) : ∃ l : H a →ₗ[k] Total H, ∀ y, l y =
      if r = head then 0 else onWord f ((identityArrow C r :: u) ++ ⟨a, y⟩ :: v) := by
    by_cases hr : r = head
    · exact ⟨0, by simp [hr]⟩
    · obtain ⟨j, hj⟩ := onWord_linearAt f (identityArrow C r :: u) v a
      exact ⟨j, fun y => by rw [if_neg hr, hj]⟩
  choose l hl using h
  refine ⟨(rowMultiplierLinear C).comp (LinearMap.pi l), fun y => ?_⟩
  have he : (fun r => l r y) = (fun r => if r = head then 0 else
      onWord f ((identityArrow C r :: u) ++ ⟨a, y⟩ :: v)) := funext (fun r => hl r y)
  change _ = rowMultiplierLinear C (fun r => l r y)
  rw [he]
  rw [← same y]
  cases u <;> rfl

private theorem regularWord_wordLinear (C : MinimalCategory k H) (f : Components k (Total H)) :
    WordLinear k (regularWord C f) := by
  intro u v a
  obtain ⟨l, hl⟩ := onWord_linearAt f u v a
  exact ⟨(regular C).comp l, fun y => congrArg (regular C) (hl y)⟩

private theorem rowWord_wordLinear (C : MinimalCategory k H) (f : Components k (Total H)) :
    WordLinear k (rowWord C f) := by
  apply solveRight_wordLinear _ _ (gaugeRows_wordLinear C f)
  intro u v a
  obtain ⟨l, hl⟩ := conv_wordLinear 1 _ _ (gaugeRows_wordLinear C f) (regularWord_wordLinear C f) u v a
  let e := rowId Arrow.src (fun o => regular C (identityValue C o))
    (u ++ (⟨a, (0 : H a)⟩ : Arrow H) :: v)
  refine ⟨(LinearMap.mul k (Multiplier C) e).comp l, fun y => ?_⟩
  change rowId Arrow.src _ (u ++ ⟨a, y⟩ :: v) * _ = e * l y
  rw [hl]
  congr 1
  cases u <;> rfl

private theorem clippedValue_byEnds (C : MinimalCategory k H) (f : Components k (Total H))
    (w : List (Arrow H)) :
    clippedValue C f w = (@ite (Total H) (isPath w) (Classical.propDecidable _) (match starts w, ends w with
      | some s, some t => desuspendedMul C (evalMultiplier C (identityValue C s) (rowWord C f w))
        (identityValue C t)
      | _, _ => 0) 0) := by
  classical
  cases w with
  | nil => simp [clippedValue, starts, ends]
  | cons a w =>
    simp [clippedValue, starts, ends, List.getLast?_eq_getLast, evalMultiplier]

private theorem clippedValue_linearAt (C : MinimalCategory k H) (f : Components k (Total H))
    (u v : List (Arrow H)) (a : O × O × ℤ) :
    ∃ l : H a →ₗ[k] Total H, ∀ y, clippedValue C f (u ++ ⟨a, y⟩ :: v) = l y := by
  classical
  let w (y : H a) : List (Arrow H) := u ++ ⟨a, y⟩ :: v
  have hs (y : H a) : starts (w y) = starts (w 0) := by cases u <;> rfl
  have ht (y : H a) : ends (w y) = ends (w 0) := by
    cases v with
    | nil =>
      change ends (u ++ [⟨a,y⟩]) = ends (u ++ [⟨a,0⟩])
      rw [ends_append _ _ (by simp), ends_append _ _ (by simp)]
      rfl
    | cons b v =>
      have q (z : H a) : w z = (u ++ [⟨a,z⟩]) ++ (b :: v) := by simp [w, List.append_assoc]
      rw [q y, q 0, ends_append _ _ (by simp), ends_append _ _ (by simp)]
  have hp (y : H a) : isPath (w y) ↔ isPath (w 0) := by
    change isPath (u ++ ⟨a, y⟩ :: v) ↔ isPath (u ++ ⟨a, 0⟩ :: v)
    rw [isPath_append, isPath_append]
    cases v <;> simp [isPath, starts, Arrow.src, Arrow.dst, follows]
  obtain ⟨l, hl⟩ := rowWord_wordLinear C f u v a
  by_cases h : isPath (w 0)
  · cases hu : starts (w 0) with
    | none =>
      refine ⟨0, fun y => ?_⟩
      change clippedValue C f (w y) = _
      rw [clippedValue_byEnds, if_pos ((hp y).2 h), hs, hu]
      rfl
    | some s =>
      cases hv : ends (w 0) with
      | none =>
        refine ⟨0, fun y => ?_⟩
        change clippedValue C f (w y) = _
        rw [clippedValue_byEnds, if_pos ((hp y).2 h), hs, ht, hu, hv]
        rfl
      | some t =>
        refine ⟨((desuspendedMul C).flip (identityValue C t)).comp
          ((evalMultiplier C (identityValue C s)).comp l), fun y => ?_⟩
        change clippedValue C f (w y) = _
        rw [clippedValue_byEnds, if_pos ((hp y).2 h), hs, ht, hu, hv]
        simp only [w, hl, LinearMap.comp_apply, LinearMap.flip_apply]
  · refine ⟨0, fun y => ?_⟩
    change clippedValue C f (w y) = _
    rw [clippedValue_byEnds, if_neg (fun hy => h ((hp y).1 hy)), LinearMap.zero_apply]

private theorem ofTuple_update {n : ℕ} [DecidableEq (Fin n)] (a : Fin n → O × O × ℤ) (x : ∀ i, H (a i))
    (i : Fin n) (y : H (a i)) :
    ofTuple a (Function.update x i y) =
      (ofTuple a x).take i.val ++ ⟨a i, y⟩ :: (ofTuple a x).drop (i.val + 1) := by
  let w := ofTuple a x
  have hlen : w.length = n := length_ofTuple _ _
  change ofTuple a (Function.update x i y) = w.take i.val ++ ⟨a i, y⟩ :: w.drop (i.val + 1)
  have ht : (w.take i.val).length = i.val := by simp [hlen]
  apply List.ext_getElem
  · rw [length_ofTuple, List.length_append, ht, List.length_cons, List.length_drop, hlen]
    omega
  · intro j hj hj'
    have hjn : j < n := by simpa only [length_ofTuple] using hj
    have he : (ofTuple a (Function.update x i y))[j] =
        ⟨a ⟨j, hjn⟩, Function.update x i y ⟨j, hjn⟩⟩ := List.getElem_ofFn _
    rw [he]
    have hwget (m : ℕ) (hm : m < w.length) :
        w[m] = ⟨a ⟨m,by omega⟩, x ⟨m,by omega⟩⟩ := List.getElem_ofFn _
    by_cases h : j < i.val
    · have hne : (⟨j, hjn⟩ : Fin n) ≠ i := fun e => by
        exact (Nat.ne_of_lt h) (congrArg Fin.val e)
      rw [Function.update_of_ne hne, List.getElem_append_left (by simpa only [ht] using h), List.getElem_take]
      exact (hwget _ _).symm
    · rw [List.getElem_append_right (by rw [ht]; omega)]
      by_cases heq : j = i.val
      · have hfin : (⟨j, hjn⟩ : Fin n) = i := Fin.ext heq
        have hz : j - (w.take i.val).length = 0 := by omega
        rw [List.getElem_cons, dif_pos hz, hfin, Function.update_self]
      · have hfin : (⟨j, hjn⟩ : Fin n) ≠ i := fun e => heq (congrArg Fin.val e)
        have hz : j - (w.take i.val).length ≠ 0 := by omega
        rw [Function.update_of_ne hfin, List.getElem_cons, dif_neg hz, List.getElem_drop]
        have hj' : i.val + 1 + (j - (w.take i.val).length - 1) = j := by omega
        have hindex : (⟨i.val + 1 + (j - (w.take i.val).length - 1), by omega⟩ : Fin n) = ⟨j,hjn⟩ :=
          Fin.ext hj'
        refine (congrArg (fun q : Fin n => (⟨a q, x q⟩ : Arrow H)) hindex.symm).trans ?_
        exact (hwget _ _).symm

/- Assemble multilinear maps from the restrictions to individual summands. -/
private noncomputable def clippedComponent (C : MinimalCategory k H) (f : Components k (Total H))
    (n : ℕ) (a : Fin n → O × O × ℤ) : MultilinearMap k (fun i => H (a i)) (Total H) where
  toFun x := clippedValue C f (ofTuple a x)
  map_update_add' x i y z := by
    classical
    obtain ⟨l, hl⟩ := clippedValue_linearAt C f ((ofTuple a x).take i.val)
      ((ofTuple a x).drop (i.val + 1)) (a i)
    change clippedValue C f (ofTuple a (Function.update x i (y+z))) =
      clippedValue C f (ofTuple a (Function.update x i y)) +
      clippedValue C f (ofTuple a (Function.update x i z))
    rw [ofTuple_update, ofTuple_update, ofTuple_update, hl, hl, hl, map_add]
  map_update_smul' x i t y := by
    classical
    obtain ⟨l, hl⟩ := clippedValue_linearAt C f ((ofTuple a x).take i.val)
      ((ofTuple a x).drop (i.val + 1)) (a i)
    change clippedValue C f (ofTuple a (Function.update x i (t • y))) =
      t • clippedValue C f (ofTuple a (Function.update x i y))
    rw [ofTuple_update, ofTuple_update, hl, hl, map_smul]

private noncomputable def normalized (C : MinimalCategory k H) (f : Components k (Total H)) :
    Components k (Total H) := assemble (clippedComponent C f)

private theorem normalized_word (C : MinimalCategory k H) (f : Components k (Total H))
    (w : List (Arrow H)) : onWord (normalized C f) w = clippedValue C f w := by
  let a (i : Fin w.length) := w[i.val].1
  let x (i : Fin w.length) : H (a i) := w[i.val].2
  have he : ofTuple a x = w := by
    unfold ofTuple
    exact List.ofFn_getElem
  rw [← he]
  exact assemble_pure (clippedComponent C f) _ _ _

private theorem normalized_zero (C : MinimalCategory k H) (f : Components k (Total H)) :
    normalized C f 0 = 0 := by
  apply MultilinearMap.ext
  intro x
  have h := normalized_word C f []
  rw [show clippedValue C f [] = 0 from rfl] at h
  exact (congrArg (normalized C f 0) (Subsingleton.elim x _)).trans h

private theorem normalized_single (C : MinimalCategory k H) (f : Components k (Total H))
    (hf : IsFormalityMorphism C.b f) (x : Fin 1 → Total H) : normalized C f 1 x = x 0 := by
  classical
  let F := (normalized C f 1).toLinearMap 0 0
  have h : F = LinearMap.id := by
    letI : DecidableEq (O × O × ℤ) := Classical.decEq _
    apply DirectSum.linearMap_ext k
    intro a
    apply LinearMap.ext
    intro y
    simp only [LinearMap.comp_apply, lof_eq_inclusion, LinearMap.id_apply]
    let b : Arrow H := ⟨a, y⟩
    change F (b.value (k := k)) = b.value (k := k)
    rw [show F (b.value (k := k)) = onWord (normalized C f) [b] by
      unfold F onWord
      rw [MultilinearMap.toLinearMap_apply]
      congr 1
      funext j
      fin_cases j
      simp]
    rw [normalized_word, clippedValue_single C f hf]
  have hf' := DFunLike.congr_fun h (x 0)
  rw [LinearMap.id_apply] at hf'
  change F (x 0) = x 0 at hf'
  rw [← hf']
  unfold F
  rw [MultilinearMap.toLinearMap_apply]
  congr 1
  funext j
  fin_cases j
  simp

private theorem wordDegree_tuple {n : ℕ} (a : Fin n → O × O × ℤ) (x : ∀ i, H (a i)) :
    wordDegree (ofTuple a x) = ∑ i, (a i).2.2 := by
  rw [wordDegree, ofTuple, List.map_ofFn, List.sum_ofFn]
  rfl

private theorem normalized_degree (C : MinimalCategory k H) (f : Components k (Total H))
    (hf : IsFormalityMorphism C.b f) :
    HasDegree (normalized C f) 0 := by
  classical
  apply hasDegree_of_pure
  intro n a x
  rw [← onWord_ofTuple, normalized_word, add_zero, ← wordDegree_tuple a x]
  cases hw : ofTuple a x with
  | nil => exact Submodule.zero_mem _
  | cons b w =>
    by_cases h : isPath (b :: w)
    · exact (le_iSup (fun p : O × O =>
        (arrowInclusion (k := k) (H := H) (p.1, p.2, wordDegree (b :: w))).range)
        (b.src, ((b :: w).getLast (by simp)).dst)) (clippedValue_range C f hf b w h)
    · rw [clippedValue, if_neg h]
      exact Submodule.zero_mem _

private theorem normalized_paths (C : MinimalCategory k H) (f : Components k (Total H))
    (hf : IsFormalityMorphism C.b f) :
    RespectsObjects (normalized C f) 0 := by
  classical
  intro n p d x
  let a (i : Fin (n + 1)) := ((p i).1, (p i).2, d i)
  let w := ofTuple a x
  have hl : w.length = n + 1 := length_ofTuple a x
  have he (j : ℕ) (hj : j < w.length) :
      w[j] = ⟨a ⟨j, by omega⟩, x ⟨j, by omega⟩⟩ := List.getElem_ofFn _
  have hp : isPath w ↔ ∀ i : Fin n, (p i.castSucc).2 = (p i.succ).1 := by
    rw [path_iff]
    constructor
    · intro h i
      have hz := h i.val (by omega)
      rw [he, he] at hz
      exact hz
    · intro h i hi
      rw [he, he]
      exact h ⟨i, by omega⟩
  have hw : w ≠ [] := by intro h; simp [h] at hl
  have hd : wordDegree w = ∑ i, d i := wordDegree_tuple a x
  have h₁ : (w.head hw).src = (p 0).1 := by
    rw [List.head_eq_getElem, he]
    rfl
  have h₂ : (w.getLast hw).dst = (p (Fin.last n)).2 := by
    rw [List.getLast_eq_getElem, he]
    have hj : (⟨w.length - 1, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by simp [hl])
    exact congrArg (fun i => (p i).2) hj
  change ((∀ i : Fin n, (p i.castSucc).2 = (p i.succ).1) →
    (normalized C f (n + 1) (fun i => arrowInclusion (k := k) (a i) (x i))) ∈
      (arrowInclusion (k := k) (H := H) ((p 0).1, (p (Fin.last n)).2, (∑ i, d i) + 0)).range) ∧
    (¬ (∀ i : Fin n, (p i.castSucc).2 = (p i.succ).1) →
      normalized C f (n + 1) (fun i => arrowInclusion (k := k) (a i) (x i)) = 0)
  rw [← onWord_ofTuple, normalized_word, ← hp, add_zero, ← hd, ← h₁, ← h₂]
  change (isPath w → clippedValue C f w ∈ _) ∧ (¬isPath w → clippedValue C f w = 0)
  have helper (l : List (Arrow H)) (hn : l ≠ []) :
      (isPath l → clippedValue C f l ∈
        (arrowInclusion (k := k) (H := H) ((l.head hn).src, (l.getLast hn).dst, wordDegree l)).range) ∧
      (¬isPath l → clippedValue C f l = 0) := by
    cases l with
    | nil => exact (hn rfl).elim
    | cons b bs => exact ⟨clippedValue_range C f hf b bs, fun hn => by simp [clippedValue, hn]⟩
  exact helper w hw

private theorem normalized_equation_word (C : MinimalCategory k H) (f : Components k (Total H))
    (hf : IsFormalityMorphism C.b f) (xs : List (Arrow H)) (d : ℕ → ℤ) (x : ℕ → Total H)
    (hd : ∀ i, ∀ hi : i < xs.length, xs[i].deg = d i)
    (hx : ∀ i, ∀ hi : i < xs.length, Arrow.value (k := k) xs[i] = x i) :
    insertSum (normalized C f) C.b xs.length d x =
      ∑ cut ∈ Finset.Icc 1 (xs.length - 1), C.b 2
        ![normalized C f cut (fun i => x i.val), normalized C f (xs.length - cut) (fun i => x (cut + i.val))] := by
  let g := normalized C f
  have he : regularWord C g = clippedWord C f := by
    funext w
    rw [regularWord, normalized_word, clippedValue_regular C f hf]
  have hbar : bar (arrowSign (k := k)) (fused C) (regularWord C g) xs =
      regular C (insertSum g C.b xs.length d x) :=
    bar_onWord C g (desuspendedMul C) (desuspendedMul_assoc C) xs d x hd hx
  have hconv : conv (arrowSign (k := k)) 1 (regularWord C g) (regularWord C g) xs =
      -regular C _ := conv_onWord C g (normalized_zero C f) (normalized_degree C f hf) xs x hx
  have h := congrFun (clippedWord_eq C f hf) xs
  rw [← he] at h
  change bar (arrowSign (k := k)) (fused C) (regularWord C g) xs =
    -conv (arrowSign (k := k)) 1 (regularWord C g) (regularWord C g) xs at h
  rw [hbar, hconv] at h
  apply rightRegular_injective C
  exact h.trans (multiplier_neg_neg C _)
private theorem restrict_update_hit {m : ℕ} (I : Fin m → ℕ) (hinj : Function.Injective I)
    (x : ℕ → Total H) (j : Fin m) (y : Total H) :
    (fun l => Function.update x (I j) y (I l)) = Function.update (fun l => x (I l)) j y := by
  funext l
  by_cases h : l = j
  · subst l
    simp
  · simp [Function.update_of_ne h, Function.update_of_ne (fun e => h (hinj e))]

private theorem restrict_update_miss {m : ℕ} (I : Fin m → ℕ)
    (x : ℕ → Total H) (i : ℕ) (h : ∀ j, I j ≠ i) (y : Total H) :
    (fun l => Function.update x i y (I l)) = fun l => x (I l) := by
  funext l
  exact Function.update_of_ne (h l) y x

private theorem linear_finset_sum {ι : Type*} (S : Finset ι) (F : ι → Total H → Total H)
    (h : ∀ j ∈ S, ∃ l : Total H →ₗ[k] Total H, ∀ z, F j z = l z) :
    ∃ l : Total H →ₗ[k] Total H, ∀ z, (∑ j ∈ S, F j z) = l z := by
  classical
  let l (j : ι) : Total H →ₗ[k] Total H := if hj : j ∈ S then Classical.choose (h j hj) else 0
  refine ⟨∑ j ∈ S, l j, fun z => ?_⟩
  rw [LinearMap.sum_apply]
  exact Finset.sum_congr rfl (fun j hj => by simpa only [l, dif_pos hj] using Classical.choose_spec (h j hj) z)

private theorem insertion_linear (outer inner : Components k (Total H))
    (n t s i : ℕ) (ht : 1 ≤ t) (hst : s + t ≤ n) (hi : i < n) (x : ℕ → Total H) :
    let args (y : ℕ → Total H) (j : Fin (n + 1 - t)) :=
      if j.val < s then y j.val else if j.val = s then
        inner t (fun l => y (s + l.val)) else y (j.val + t - 1)
    ∃ l : Total H →ₗ[k] Total H, ∀ z,
      outer (n + 1 - t) (args (Function.update x i z)) = l z := by
  let args (y : ℕ → Total H) (j : Fin (n + 1 - t)) :=
    if j.val < s then y j.val else if j.val = s then
      inner t (fun l => y (s + l.val)) else y (j.val + t - 1)
  let I (l : Fin t) := s + l.val
  have hI : Function.Injective I := fun a b hab => Fin.ext (Nat.add_left_cancel hab)
  change ∃ l : Total H →ₗ[k] Total H, ∀ z, outer _ (args (Function.update x i z)) = l z
  by_cases h : s ≤ i ∧ i < s + t
  · let j₀ : Fin (n+1-t) := ⟨s, by omega⟩
    let l₀ : Fin t := ⟨i-s, by omega⟩
    have hl₀ : I l₀ = i := by dsimp [I,l₀]; omega
    let L := (inner t).toLinearMap (fun l => x (I l)) l₀
    refine ⟨((outer (n+1-t)).toLinearMap (args x) j₀).comp L, fun z => ?_⟩
    rw [LinearMap.comp_apply, MultilinearMap.toLinearMap_apply]
    congr 1
    funext j
    by_cases hj : j = j₀
    · subst j
      simp only [Function.update_self, args, j₀, Fin.val_mk, lt_irrefl, if_false, if_true]
      rw [show (fun l : Fin t => Function.update x i z (s+l.val)) =
        Function.update (fun l => x (I l)) l₀ z by
        simpa only [hl₀] using restrict_update_hit I hI x l₀ z]
      rfl
    · have hjs : j.val ≠ s := fun e => hj (Fin.ext e)
      rw [Function.update_of_ne hj]
      unfold args
      by_cases hjl : j.val < s
      · simp only [if_pos hjl, Function.update_of_ne (by omega : j.val ≠ i)]
      · simp only [if_neg hjl, if_neg hjs, Function.update_of_ne (by omega : j.val + t - 1 ≠ i)]
  · let j₀ : Fin (n+1-t) := ⟨if i<s then i else i+1-t, by split <;> omega⟩
    have hj₀l : i < s → j₀.val = i := fun h' => if_pos h'
    have hj₀r : ¬ i < s → j₀.val = i+1-t := fun h' => if_neg h'
    have hI' : ∀ l, I l ≠ i := fun l e => by
      have := l.isLt
      dsimp [I] at e
      omega
    refine ⟨(outer (n+1-t)).toLinearMap (args x) j₀, fun z => ?_⟩
    rw [MultilinearMap.toLinearMap_apply]
    congr 1
    funext j
    have hv := j.isLt
    by_cases hj : j = j₀
    · subst j
      rw [Function.update_self]
      unfold args
      by_cases h' : i < s
      · rw [if_pos (by rw [hj₀l h']; exact h'), hj₀l h', Function.update_self]
      · have he := hj₀r h'
        rw [if_neg (by omega), if_neg (by omega), show j₀.val+t-1=i by omega,
          Function.update_self]
    · rw [Function.update_of_ne hj]
      unfold args
      by_cases hjl : j.val < s
      · have hne : j.val ≠ i := fun e => hj (Fin.ext (e.trans (hj₀l (by omega)).symm))
        simp only [if_pos hjl, Function.update_of_ne hne]
      · by_cases hjs : j.val = s
        · simp only [if_neg hjl, if_pos hjs]
          rw [restrict_update_miss I x i hI' z]
        · have hne : j.val + t - 1 ≠ i := fun e =>
            hj (Fin.ext ((show j.val = i + 1 - t by omega).trans (hj₀r (by omega)).symm))
          simp only [if_neg hjl, if_neg hjs, Function.update_of_ne hne]

private theorem insertSum_linear (outer inner : Components k (Total H))
    (n : ℕ) (d : ℕ → ℤ) (x : ℕ → Total H) (i : Fin n) :
    ∃ l : Total H →ₗ[k] Total H, ∀ z, insertSum outer inner n d (Function.update x i.val z) = l z := by
  unfold insertSum
  apply linear_finset_sum
  intro t ht
  apply linear_finset_sum
  intro s hs
  simp only [Finset.mem_Icc] at ht
  simp only [Finset.mem_range] at hs
  obtain ⟨l, hl⟩ := insertion_linear outer inner n t s i.val ht.1 (by omega) i.isLt x
  refine ⟨koszulSign k (∑ j ∈ Finset.range s, d j) • l, fun z => ?_⟩
  exact congrArg (fun a => koszulSign k (∑ j ∈ Finset.range s, d j) • a) (hl z)

private def formalityRhs (C : MinimalCategory k H) (g : Components k (Total H))
    (n : ℕ) (x : ℕ → Total H) : Total H :=
  ∑ cut ∈ Finset.Icc 1 (n - 1), C.b 2 ![g cut (fun i => x i.val), g (n-cut) (fun i => x (cut+i.val))]

private theorem formalityRhs_linear (C : MinimalCategory k H) (g : Components k (Total H))
    (n : ℕ) (x : ℕ → Total H) (i : Fin n) :
    ∃ l : Total H →ₗ[k] Total H, ∀ z, formalityRhs C g n (Function.update x i.val z) = l z := by
  unfold formalityRhs
  apply linear_finset_sum
  intro cut hc
  let I (j : Fin cut) := j.val
  let J (j : Fin (n-cut)) := cut+j.val
  have hI : Function.Injective I := fun _ _ e => Fin.ext e
  have hJ : Function.Injective J := fun _ _ e => Fin.ext (Nat.add_left_cancel e)
  by_cases h : i.val < cut
  · let j : Fin cut := ⟨i.val, h⟩
    have he : I j = i.val := rfl
    have hm (j : Fin (n-cut)) : J j ≠ i.val := by dsimp [J]; omega
    refine ⟨((binary C).flip (g (n-cut) (fun j => x (J j)))).comp
      ((g cut).toLinearMap (fun j => x (I j)) j), fun z => ?_⟩
    rw [LinearMap.comp_apply, LinearMap.flip_apply, binary_apply, MultilinearMap.toLinearMap_apply]
    have h₁ := restrict_update_hit I hI x j z
    rw [he] at h₁
    rw [h₁, restrict_update_miss J x i.val hm z]
  · let j : Fin (n-cut) := ⟨i.val-cut, by have := i.isLt; omega⟩
    have he : J j = i.val := by dsimp [J,j]; omega
    have hm (j : Fin cut) : I j ≠ i.val := by dsimp [I]; have := j.isLt; omega
    refine ⟨(binary C (g cut (fun j => x (I j)))).comp
      ((g (n-cut)).toLinearMap (fun j => x (J j)) j), fun z => ?_⟩
    rw [LinearMap.comp_apply, binary_apply, MultilinearMap.toLinearMap_apply]
    have h₁ := restrict_update_hit J hJ x j z
    rw [he] at h₁
    rw [h₁, restrict_update_miss I x i.val hm z]

/- Use homogeneity and coordinatewise linearity to extend the word equation. -/
private theorem normalized_formality (C : MinimalCategory k H) (f : Components k (Total H))
    (hf : IsFormalityMorphism C.b f) : IsFormalityMorphism C.b (normalized C f) := by
  classical
  refine ⟨normalized_zero C f, normalized_single C f hf, normalized_degree C f hf, ?_⟩
  intro n d x hx
  let g := normalized C f
  change insertSum g C.b n d x = formalityRhs C g n x
  let lift (y : Fin n → Total H) (j : ℕ) := if h : j<n then y ⟨j,h⟩ else x j
  have he : lift (fun j => x j.val) = x := by funext j; simp [lift]
  have hu (y : Fin n → Total H) (i : Fin n) (z : Total H) :
      lift (Function.update y i z) = Function.update (lift y) i.val z := by
    funext j
    by_cases hji : j = i.val
    · subst j
      simp [lift, i.isLt]
    · rw [Function.update_of_ne hji]
      by_cases hj : j < n
      · simp [lift, hj, Function.update_of_ne (fun e => hji (congrArg Fin.val e) : (⟨j,hj⟩ : Fin n) ≠ i)]
      · simp [lift, hj]
  rw [← he]
  apply homogeneous_tuple_induction (fun j : Fin n => d j.val)
    (fun y => insertSum g C.b n d (lift y) = formalityRhs C g n (lift y)) _ _ _ _ hx
  · intro y hy
    choose p hp using hy
    choose z hz using hp
    let a (j : Fin n) := ((p j).1, (p j).2, d j.val)
    let xs := ofTuple a z
    have hl : xs.length = n := length_ofTuple _ _
    have hget (j : ℕ) (hj : j < xs.length) : xs[j] = ⟨a ⟨j,by omega⟩, z ⟨j,by omega⟩⟩ :=
      List.getElem_ofFn _
    have hd (j : ℕ) (hj : j < xs.length) : xs[j].deg = d j := by rw [hget]; rfl
    have hv (j : ℕ) (hj : j < xs.length) : Arrow.value (k := k) xs[j] = lift y j := by
      have hj' : j < n := by omega
      rw [hget]
      simpa only [Arrow.value, a, lift, dif_pos hj'] using hz ⟨j,hj'⟩
    have hword : insertSum g C.b xs.length d (lift y) = formalityRhs C g xs.length (lift y) :=
      normalized_equation_word C f hf xs d (lift y) hd hv
    rw [hl] at hword
    exact hword
  · intro y i
    rw [hu]
    obtain ⟨L,hL⟩ := insertSum_linear g C.b n d (lift y) i
    obtain ⟨R,hR⟩ := formalityRhs_linear C g n (lift y) i
    rw [hL, hR, map_zero, map_zero]
  · intro y i a b
    simp only [hu]
    obtain ⟨L,hL⟩ := insertSum_linear g C.b n d (lift y) i
    obtain ⟨R,hR⟩ := formalityRhs_linear C g n (lift y) i
    simp only [hL, hR, map_add]
    exact congrArg₂ (· + ·)

private theorem total_to_category (C : MinimalCategory k H) (hf : TotalFormal C) : CategoryFormal C := by
  obtain ⟨f,hf⟩ := hf
  exact ⟨normalized C f, normalized_formality C f hf, normalized_paths C f hf⟩

end OMA.Mo98944

theorem OMA.solution : type_of% @OMA.S_mo_98944.main := by
  exact @OMA.Mo98944.total_to_category
