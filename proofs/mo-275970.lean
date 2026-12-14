import OMAStatements.S_mo_275970

/- Crux.
For every c a b D : ℝ≥0∞ with a + b = 1 and a * D = 1, every
current depth k : ℕ, every direction outward : Bool, and every test
function F : ℕ → ℝ≥0∞, the geometric mixture at depth k applied to the
one-step continuation is c times the mixture at the new depth. For an
inward step from depth zero it is zero. The mixture at zero is F 0.
The mixture at depth k + 1 is a times the mixture at k plus b * F (k + 1).
From a base depth j, an outward step retains j at rate c * a and, if
j = k, also moves to base k + 1 at rate c * (if k = 0 then b else 1).
An inward step retains j at rate c * D when j < k and otherwise has
rate zero. Here the test function can describe the entire future prefix.
-/

namespace OMA.ExcursionProof

open scoped ENNReal NNReal BigOperators
open scoped Classical
open OMA.S_mo_275970

private noncomputable def mix (a b : ℝ≥0∞) (F : ℕ → ℝ≥0∞) : ℕ → ℝ≥0∞
  | 0 => F 0
  | k + 1 => a * mix a b F k + b * F (k + 1)

private lemma mix_congr (a b : ℝ≥0∞) {F G : ℕ → ℝ≥0∞} (k : ℕ)
    (h : ∀ j ≤ k, F j = G j) : mix a b F k = mix a b G k := by
  induction k with
  | zero => exact h 0 le_rfl
  | succ k ih =>
      rw [mix, mix, ih (fun j hj => h j (Nat.le.step hj)), h _ le_rfl]

private lemma mix_mul (a b c : ℝ≥0∞) (F : ℕ → ℝ≥0∞) (k : ℕ) :
    mix a b (fun j => c * F j) k = c * mix a b F k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [mix, mix, ih, mul_add]; ac_rfl

private lemma mix_one (a b : ℝ≥0∞) (h : a + b = 1) (k : ℕ) :
    mix a b (fun _ => 1) k = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [mix, ih] using h

private noncomputable def heightMove (c a b D : ℝ≥0∞) (k : ℕ)
    (outward : Bool) (F : ℕ → ℝ≥0∞) (j : ℕ) : ℝ≥0∞ :=
  if outward then
    c * a * F j + if j = k then c * (if k = 0 then b else 1) * F (k + 1) else 0
  else if j < k then c * D * F j else 0

private lemma mix_heightMove (c a b D : ℝ≥0∞) (hD : a * D = 1)
    (k : ℕ) (outward : Bool) (F : ℕ → ℝ≥0∞) :
    mix a b (heightMove c a b D k outward F) k =
      if outward then c * mix a b F (k + 1)
      else if k = 0 then 0 else c * mix a b F (k - 1) := by
  cases k with
  | zero => cases outward <;> simp [mix, heightMove, mul_add, mul_assoc]
  | succ k =>
      have hl (o : Bool) :
          mix a b (heightMove c a b D (k + 1) o F) k =
            mix a b (fun j => c * (if o then a else D) * F j) k := by
        apply mix_congr
        intro j hj
        have h : j < k + 1 := Nat.lt_succ_of_le hj
        cases o <;> simp [heightMove, h, h.ne]
      cases outward
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel]
        rw [mix, hl false, mix_mul]
        simp [heightMove, show a * (c * D * mix a b F k) =
            c * mix a b F k by
              calc
                _ = (a * D) * (c * mix a b F k) := by ac_rfl
                _ = _ := by rw [hD, one_mul]]
      · simp only [↓reduceIte]
        rw [mix, hl true, mix_mul, mix]
        simp only [heightMove, ↓reduceIte, Nat.succ_ne_zero, mul_one]
        simp only [mix, mul_add]
        ac_rfl

variable {V : Type*} {T : SimpleGraph V}

private lemma path_length (hT : T.IsTree) {x y : V}
    (p : T.Walk x y) (hp : p.IsPath) : p.length = T.dist x y := by
  obtain ⟨q, hq, hd⟩ := hT.connected.exists_path_of_dist x y
  have he : p = q := congrArg Subtype.val
    ((hT.isAcyclic.subsingleton_path x y).elim ⟨p, hp⟩ ⟨q, hq⟩)
  simpa [he] using hd

private lemma dist_of_adj_notMem (hT : T.IsTree) {x y base : V}
    {p : T.Walk x base} (hp : p.IsPath) (hxy : T.Adj x y) (hy : y ∉ p.support) :
    T.dist y base = T.dist x base + 1 := by
  have hq : (p.cons hxy.symm).IsPath := by
    exact (SimpleGraph.Walk.cons_isPath_iff _ _).2 ⟨hp, hy⟩
  rw [← path_length hT _ hq, ← path_length hT _ hp]
  rfl

private lemma unique_inward (hT : T.IsTree) {v base : V} (hv : v ≠ base) :
    ∃! u, T.Adj v u ∧ T.dist u base < T.dist v base := by
  obtain ⟨p, hp, _⟩ := hT.connected.exists_path_of_dist v base
  cases p with
  | nil => exact (hv rfl).elim
  | @cons _ u _ h q =>
      have hq : q.IsPath := (SimpleGraph.Walk.cons_isPath_iff _ _).1 hp |>.1
      have hstep : T.dist v base = T.dist u base + 1 := by
        rw [← path_length hT _ hp, ← path_length hT _ hq]
        rfl
      refine ⟨u, ⟨h, by omega⟩, ?_⟩
      intro w hw
      by_cases hm : w ∈ (q.cons h).support
      · simpa only [SimpleGraph.Walk.snd_cons] using hT.isAcyclic.eq_snd_of_adj_start hp hw.1 hm
      · have hm' := dist_of_adj_notMem hT hp hw.1 hm
        omega

-- Split the path and batch sums by their first entry.
private lemma tsum_list {α : Type*} (f : List α → ℝ≥0∞) :
    (∑' xs, f xs) = f [] + ∑' (x) (xs), f (x :: xs) := by
  let e : (Unit ⊕ (α × List α)) ≃ List α :=
    { toFun := fun s => match s with
        | .inl _ => []
        | .inr (x, xs) => x :: xs
      invFun := fun xs => match xs with
        | [] => .inl ()
        | x :: xs => .inr (x, xs)
      left_inv := by rintro (_ | ⟨_, _⟩) <;> rfl
      right_inv := by intro xs; cases xs <;> rfl }
  rw [← e.tsum_eq f, ENNReal.summable.tsum_sum ENNReal.summable, ENNReal.tsum_prod']
  simp [e]

private lemma tsum_head {α : Type*} (f : α → ℝ≥0∞) (u : α) :
    (∑' v, if v = u then f v else 0) = f u := by
  rw [tsum_eq_single u]
  · simp
  · intro v hv; simp [hv]

private noncomputable def stop (d : ℕ) (p : Option V) : ℝ≥0∞ :=
  match p with
  | none => ((d : ℝ≥0∞) - 1) / d
  | some _ => (d : ℝ≥0∞) / ((d : ℝ≥0∞) + 1)

private noncomputable def repeatP (d : ℕ) (p : Option V) : ℝ≥0∞ :=
  match p with
  | none => (d : ℝ≥0∞)⁻¹
  | some _ => ((d : ℝ≥0∞) + 1)⁻¹

private noncomputable def stepP (T : SimpleGraph V) (d : ℕ) (base v u : V) : ℝ≥0∞ :=
  if v ≠ base ∧ T.Adj v u then
    if T.dist u base < T.dist v base then (d : ℝ≥0∞) / ((d : ℝ≥0∞) + 1)
    else ((d : ℝ≥0∞) * ((d : ℝ≥0∞) + 1))⁻¹
  else 0

private lemma returnMass_cons (T : SimpleGraph V) (d : ℕ) (base v u : V) (xs : List V) :
    returnMass T d base v (u :: xs) = stepP T d base v u * returnMass T d base u xs := by
  by_cases h : v ≠ base ∧ T.Adj v u <;> simp [returnMass, stepP, h]

private lemma batchMass_nil (T : SimpleGraph V) (d : ℕ) (p : Option V) (v : V) :
    batchMass T d p v [] = stop d p := by cases p <;> simp [batchMass, stop]

private lemma batchMass_cons (T : SimpleGraph V) (d : ℕ) (p : Option V) (v : V)
    (e : List V) (es : List (List V)) :
    batchMass T d p v (e :: es) =
      repeatP d p * excursionMass T d p v e * batchMass T d p v es := by
  cases p <;>
    simp only [batchMass, repeatP, List.length_cons, pow_succ, List.map_cons, List.prod_cons] <;>
    ac_rfl

private noncomputable def batchEval (T : SimpleGraph V) (d : ℕ) (p : Option V) (v : V)
    (F : List V → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' b, batchMass T d p v b * F b.flatten

private noncomputable def retEval (T : SimpleGraph V) (d : ℕ) (v x : V)
    (F : List V → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' r, returnMass T d v x r * F r

private lemma retEval_base (T : SimpleGraph V) (d : ℕ) (v : V) (F : List V → ℝ≥0∞) :
    retEval T d v v F = F [] := by
  rw [retEval, tsum_list]
  simp [returnMass]

private lemma retEval_cons (T : SimpleGraph V) (d : ℕ) (v x : V) (hx : x ≠ v)
    (F : List V → ℝ≥0∞) :
    retEval T d v x F =
      ∑' u, stepP T d v x u * retEval T d v u (fun s => F (u :: s)) := by
  rw [retEval, tsum_list]
  rw [show returnMass T d v x [] = 0 by simp [returnMass, hx], zero_mul, zero_add]
  refine tsum_congr fun u => ?_
  simp only [returnMass_cons, retEval, mul_assoc, ENNReal.tsum_mul_left]

private lemma batchEval_cons (T : SimpleGraph V) (d : ℕ) (p : Option V) (v : V)
    (F : List V → ℝ≥0∞) :
    batchEval T d p v F = stop d p * F [] +
      repeatP d p * ∑' u, forwardMass T d p v u *
        retEval T d v u (fun r => batchEval T d p v (fun s => F (u :: (r ++ s)))) := by
  rw [batchEval, tsum_list, batchMass_nil]
  simp only [List.flatten_nil, batchMass_cons, List.flatten_cons, mul_assoc, ENNReal.tsum_mul_left]
  congr 1
  rw [tsum_list]
  simp only [excursionMass, zero_mul, zero_add, List.cons_append]
  congr 1
  refine tsum_congr fun u => ?_
  simp only [retEval, batchEval, mul_assoc, ENNReal.tsum_mul_left]

private noncomputable def planned (T : SimpleGraph V) (d : ℕ) :
    ℕ → Option V → V → (List V → ℝ≥0∞) → ℝ≥0∞
  | 0, _, _, F => F []
  | m + 1, p, v, F =>
      batchEval T d p v fun b =>
        ∑' u, forwardMass T d p v u *
          planned T d m (some v) u (fun s => F (b ++ u :: s))

private noncomputable def active (T : SimpleGraph V) (d m : ℕ) (p : Option V) (v x : V)
    (F : List V → ℝ≥0∞) : ℝ≥0∞ :=
  retEval T d v x fun r => planned T d m p v (fun s => F (r ++ s))

private lemma active_base (T : SimpleGraph V) (d m : ℕ) (p : Option V) (v : V)
    (F : List V → ℝ≥0∞) : active T d m p v v F = planned T d m p v F := by
  simp [active, retEval_base]

private noncomputable def cylinder {V : Type*} (xs s : List V) : ℝ≥0∞ :=
  if s.take xs.length = xs then 1 else 0

private lemma cylinder_cons {V : Type*} (x y : V) (xs s : List V) :
    cylinder (x :: xs) (y :: s) = if y = x then cylinder xs s else 0 := by
  by_cases h : y = x <;> simp [cylinder, h]

private lemma planned_zero (T : SimpleGraph V) (d m : ℕ) (p : Option V) (v : V) :
    planned T d m p v (fun _ => 0) = 0 := by
  induction m generalizing p v <;> simp [planned, batchEval, *]

private lemma active_zero (T : SimpleGraph V) (d m : ℕ) (p : Option V) (v x : V) :
    active T d m p v x (fun _ => 0) = 0 := by simp [active, retEval, planned_zero]

private lemma active_cylinder_cons (T : SimpleGraph V) (d m : ℕ) (p : Option V) (v x u : V)
    (hx : x ≠ v) (ys : List V) :
    active T d m p v x (cylinder (u :: ys)) =
      stepP T d v x u * active T d m p v u (cylinder ys) := by
  unfold active
  rw [retEval_cons T d v x hx]
  have he (w : V) : (fun s => planned T d m p v
          (fun t => cylinder (u :: ys) ((w :: s) ++ t))) =
      (if w = u then (fun s => planned T d m p v (fun t => cylinder ys (s ++ t))) else fun _ => 0) := by
    by_cases h : w = u <;> simp [h, cylinder_cons, List.cons_append, planned_zero]
  simp_rw [he]
  have hf (w : V) :
      stepP T d v x w * retEval T d v w
        (if w = u then (fun s => planned T d m p v (fun t => cylinder ys (s ++ t))) else fun _ => 0) =
      (if w = u then stepP T d v x w * retEval T d v w
        (fun s => planned T d m p v (fun t => cylinder ys (s ++ t))) else 0) := by
    by_cases h : w = u <;> simp [h, retEval]
  simp_rw [hf, tsum_head]

private lemma planned_cylinder_cons (T : SimpleGraph V) (d m : ℕ) (p : Option V) (v u : V)
    (ys : List V) :
    planned T d (m + 1) p v (cylinder (u :: ys)) =
      stop d p * forwardMass T d p v u * planned T d m (some v) u (cylinder ys) +
      repeatP d p * forwardMass T d p v u * active T d (m + 1) p v u (cylinder ys) := by
  rw [planned, batchEval_cons]
  have hstop : (∑' w, forwardMass T d p v w *
      planned T d m (some v) w (fun s => cylinder (u :: ys) ([] ++ w :: s))) =
      forwardMass T d p v u * planned T d m (some v) u (cylinder ys) := by
    rw [tsum_eq_single u]
    · simp [cylinder_cons]
    · intro w hw; simp [cylinder_cons, hw, planned_zero]
  rw [hstop, ← mul_assoc]
  congr 1
  rw [mul_assoc, tsum_eq_single u]
  · congr 1
    unfold active
    congr 1
    apply congrArg (retEval T d v u)
    funext r
    rw [planned]
    simp [cylinder_cons, List.append_assoc]
  · intro w hw
    have hh (r : List V) : batchEval T d p v
        (fun b => ∑' z, forwardMass T d p v z *
          planned T d m (some v) z (fun s => cylinder (u :: ys) ((w :: (r ++ b)) ++ z :: s))) = 0 := by
      simp [List.cons_append, cylinder_cons, hw, planned_zero, batchEval]
    simp only [hh, retEval, mul_zero, tsum_zero]

private noncomputable def aProb (d : ℕ) : ℝ≥0∞ := (d : ℝ≥0∞)⁻¹
private noncomputable def bProb (d : ℕ) : ℝ≥0∞ := ((d : ℝ≥0∞) - 1) / d
private noncomputable def cProb (d : ℕ) : ℝ≥0∞ := ((d : ℝ≥0∞) + 1)⁻¹

private lemma aProb_mul (d : ℕ) (hd : 2 ≤ d) : aProb d * (d : ℝ≥0∞) = 1 := by
  have h : d ≠ 0 := by omega
  exact ENNReal.inv_mul_cancel (by simpa using h) (by simp)

private lemma aProb_add_bProb (d : ℕ) (hd : 2 ≤ d) : aProb d + bProb d = 1 := by
  have h : d ≠ 0 := by omega
  have h1 : (1 : ℝ≥0∞) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  rw [aProb, bProb, ← one_div, ENNReal.div_add_div_same, add_comm, tsub_add_cancel_of_le h1,
    ENNReal.div_self (by simpa using h) (by simp)]

private lemma stepP_outward (T : SimpleGraph V) (d : ℕ) {base x y : V}
    (hx : x ≠ base) (h : T.Adj x y) (hd : T.dist x base < T.dist y base) :
    stepP T d base x y = cProb d * aProb d := by
  rw [stepP, if_pos ⟨hx, h⟩, if_neg (by omega), aProb, cProb]
  rw [ENNReal.mul_inv (Or.inr (by simp)) (Or.inl (by simp)), mul_comm]

private lemma stepP_inward (T : SimpleGraph V) (d : ℕ) {base x y : V}
    (hx : x ≠ base) (h : T.Adj x y) (hd : T.dist y base < T.dist x base) :
    stepP T d base x y = cProb d * (d : ℝ≥0∞) := by
  simp [stepP, hx, h, hd, cProb, div_eq_mul_inv, mul_comm]

private lemma batch_coefficients (T : SimpleGraph V) (d : ℕ) (hd : 2 ≤ d)
    {p : Option V} {v u : V} (h : T.Adj v u) (hp : some u ≠ p) :
    repeatP d p * forwardMass T d p v u = cProb d * aProb d ∧
    stop d p * forwardMass T d p v u =
      cProb d * (if p = none then bProb d else 1) := by
  simp only [forwardMass.eq_def, if_pos (And.intro h hp)]
  cases p with
  | none => simp [repeatP, stop, aProb, bProb, cProb, mul_comm]
  | some w =>
      constructor
      · rfl
      · simp only [stop, reduceCtorEq, ↓reduceIte, mul_one]
        rw [div_eq_mul_inv]
        calc
          _ = cProb d * (aProb d * (d : ℝ≥0∞)) := by
            unfold aProb cProb
            ac_rfl
          _ = _ := by rw [aProb_mul d hd, mul_one]

-- Read a candidate spine base by its depth along the reverse geodesic.
private def stateAt {x root : V} (p : T.Walk x root) (j : ℕ) : Option V × V :=
  match p with
  | .nil => (none, x)
  | @SimpleGraph.Walk.cons _ _ _ v _ _ q =>
      if j = q.length + 1 then (some v, x) else stateAt q j

private lemma stateAt_cons_small {x y r : V} (h : T.Adj x y) (p : T.Walk y r) {j : ℕ}
    (hj : j ≤ p.length) : stateAt (p.cons h) j = stateAt p j := by
  have hn : j ≠ p.length + 1 := by omega
  simp [stateAt, hn]

private lemma stateAt_mem {x r : V} (p : T.Walk x r) (j : ℕ) :
    (stateAt p j).2 ∈ p.support := by
  induction p with
  | nil => simp [stateAt]
  | @cons v w r h q ih =>
      by_cases he : j = q.length + 1 <;> simp [stateAt, he, ih]

private lemma stateAt_prev {x r : V} (p : T.Walk x r) (j : ℕ) {u : V}
    (hu : (stateAt p j).1 = some u) :
    T.Adj (stateAt p j).2 u ∧ u ∈ p.support := by
  induction p with
  | nil => simp [stateAt] at hu
  | @cons v w r h q ih =>
      by_cases he : j = q.length + 1
      · have hw : w = u := by simpa [stateAt, he] using hu
        subst u
        simpa only [stateAt, he, ↓reduceIte, SimpleGraph.Walk.support_cons] using
          And.intro h (List.mem_cons_of_mem v q.start_mem_support)
      · simp only [stateAt, he, ↓reduceIte] at hu ⊢
        exact ⟨(ih hu).1, List.mem_cons_of_mem _ (ih hu).2⟩

private lemma stateAt_top {x r : V} (p : T.Walk x r) :
    (stateAt p p.length).2 = x ∧
      ((stateAt p p.length).1 = none ↔ p.length = 0) := by
  cases p <;> simp [stateAt]

private lemma stateAt_lt_ne {x r : V} {p : T.Walk x r} (hp : p.IsPath) {j : ℕ}
    (hj : j < p.length) : x ≠ (stateAt p j).2 := by
  cases p with
  | nil => simp at hj
  | @cons v w r h q =>
      rw [stateAt_cons_small h q (by simpa using hj)]
      intro he
      exact ((SimpleGraph.Walk.cons_isPath_iff _ _).1 hp).2 (he ▸ stateAt_mem q j)

private noncomputable def pathValue (T : SimpleGraph V) (d N : ℕ)
    {x root : V} (p : T.Walk x root) (ys : List V) (j : ℕ) : ℝ≥0∞ :=
  active T d (N - j) (stateAt p j).1 (stateAt p j).2 x (cylinder ys)

private noncomputable def mixture (T : SimpleGraph V) (d N : ℕ)
    {x root : V} (p : T.Walk x root) (ys : List V) : ℝ≥0∞ :=
  mix (aProb d) (bProb d) (pathValue T d N p ys) p.length

private lemma pathValue_outward (hT : T.IsTree) (d N : ℕ) (hd : 2 ≤ d)
    {x y root : V} {p : T.Walk x root} (hp : p.IsPath) (h : T.Adj x y)
    (hy : y ∉ p.support) (hn : p.length < N) (ys : List V) {j : ℕ} (hj : j ≤ p.length) :
    pathValue T d N p (y :: ys) j =
      heightMove (cProb d) (aProb d) (bProb d) (d : ℝ≥0∞) p.length true
        (pathValue T d N (p.cons h.symm) ys) j := by
  have hs := stateAt_cons_small h.symm p hj
  by_cases hj' : j = p.length
  · subst j
    have ht := stateAt_top p
    have he : some y ≠ (stateAt p p.length).1 :=
      fun hh => hy (stateAt_prev p p.length hh.symm).2
    have hb := batch_coefficients T d hd h he
    have hm : N - p.length = (N - (p.length + 1)) + 1 := by omega
    simp only [pathValue, hs, ht.1, heightMove, ↓reduceIte]
    rw [active_base, hm, planned_cylinder_cons, hb.1, hb.2]
    simp only [ht.2]
    simp only [stateAt, ↓reduceIte, active_base]
    rw [← hm, add_comm]
  · have hx := stateAt_lt_ne hp (lt_of_le_of_ne hj hj')
    have hmem := stateAt_mem p j
    have hcut := hp.takeUntil hmem
    have hd' := dist_of_adj_notMem hT hcut h
      (fun hm => hy (p.support_takeUntil_subset_support hmem hm))
    simp only [pathValue, hs, heightMove, hj', ↓reduceIte, add_zero]
    rw [active_cylinder_cons T d _ _ _ _ _ hx, stepP_outward T d hx h (by omega)]

private lemma pathValue_inward (hT : T.IsTree) (d N : ℕ)
    {x y root : V} (q : T.Walk y root) (h : T.Adj x y) (hp : (q.cons h).IsPath)
    (hn : (q.cons h).length < N) (ys : List V) {j : ℕ} (hj : j ≤ (q.cons h).length) :
    pathValue T d N (q.cons h) (y :: ys) j =
      heightMove (cProb d) (aProb d) (bProb d) (d : ℝ≥0∞) (q.cons h).length false
        (pathValue T d N q ys) j := by
  simp only [SimpleGraph.Walk.length_cons] at hj hn
  by_cases hj' : j = q.length + 1
  · subst j
    have hm : N - (q.length + 1) = (N - (q.length + 2)) + 1 := by omega
    simp only [pathValue, stateAt, ↓reduceIte, heightMove, SimpleGraph.Walk.length_cons,
      lt_self_iff_false, Bool.false_eq_true, ↓reduceIte]
    rw [active_base, hm, planned_cylinder_cons]
    simp [forwardMass]
  · have hj'' : j ≤ q.length := by omega
    have hs := stateAt_cons_small h q hj''
    have hx : x ≠ (stateAt q j).2 := by
      have hh := stateAt_lt_ne hp (show j < (q.cons h).length by simp; omega)
      rwa [hs] at hh
    have hmem := stateAt_mem q j
    have hq := (SimpleGraph.Walk.cons_isPath_iff _ _).1 hp
    have hcut := hq.1.takeUntil hmem
    have hd' := dist_of_adj_notMem hT hcut h.symm
      (fun hm => hq.2 (q.support_takeUntil_subset_support hmem hm))
    simp only [pathValue, hs, heightMove, SimpleGraph.Walk.length_cons, Bool.false_eq_true, ↓reduceIte,
      show j < q.length + 1 by omega]
    rw [active_cylinder_cons T d _ _ _ _ _ hx, stepP_inward T d hx h (by omega)]

private lemma mixture_outward (hT : T.IsTree) (d N : ℕ) (hd : 2 ≤ d)
    {x y root : V} {p : T.Walk x root} (hp : p.IsPath) (h : T.Adj x y)
    (hy : y ∉ p.support) (hn : p.length < N) (ys : List V) :
    mixture T d N p (y :: ys) = cProb d * mixture T d N (p.cons h.symm) ys := by
  unfold mixture
  rw [mix_congr _ _ _ (fun _ hj => pathValue_outward hT d N hd hp h hy hn ys hj),
    mix_heightMove _ _ _ _ (aProb_mul d hd)]
  rfl

private lemma mixture_inward (hT : T.IsTree) (d N : ℕ) (hd : 2 ≤ d)
    {x y root : V} (q : T.Walk y root) (h : T.Adj x y) (hp : (q.cons h).IsPath)
    (hn : (q.cons h).length < N) (ys : List V) :
    mixture T d N (q.cons h) (y :: ys) = cProb d * mixture T d N q ys := by
  unfold mixture
  rw [mix_congr _ _ _ (fun _ hj => pathValue_inward hT d N q h hp hn ys hj),
    mix_heightMove _ _ _ _ (aProb_mul d hd)]
  simp

private lemma mixture_not_adj (T : SimpleGraph V) (d N : ℕ)
    {x y root : V} (p : T.Walk x root) (hp : p.IsPath) (h : ¬ T.Adj x y)
    (hn : p.length < N) (ys : List V) : mixture T d N p (y :: ys) = 0 := by
  unfold mixture
  have hz (k : ℕ) : mix (aProb d) (bProb d) (fun _ => 0) k = 0 := by
    induction k <;> simp [mix, *]
  rw [← hz p.length]
  apply mix_congr
  intro j hj
  unfold pathValue
  by_cases he : j = p.length
  · subst j
    rw [(stateAt_top p).1, active_base, show N - p.length = (N - (p.length + 1)) + 1 by omega,
      planned_cylinder_cons]
    simp [forwardMass, h]
  · rw [active_cylinder_cons T d _ _ _ _ _ (stateAt_lt_ne hp (lt_of_le_of_ne hj he))]
    simp [stepP, h]

-- Read the pinned finite product as successive batch and spine choices.
private def prevAt {n : ℕ} (p : Option V) (x : Fin (n + 1) → V)
    (j : Fin (n + 1)) : Option V :=
  Fin.cases p (fun i => some (x i.castSucc)) j

private lemma prevAt_none {n : ℕ} (x : Fin (n + 1) → V) (j : Fin (n + 1)) :
    prevAt none x j = previousVertex x j := by
  cases j using Fin.cases
  · simp [prevAt, previousVertex]
  · simp [prevAt, previousVertex, Fin.val_succ]
    rfl

private lemma prevAt_succ {n : ℕ} (p : Option V) (v : V) (x : Fin (n + 1) → V)
    (j : Fin (n + 1)) :
    prevAt p (Fin.cons v x) j.succ = prevAt (some v) x j := by
  cases j using Fin.cases
  · rfl
  · simp [prevAt]

private noncomputable def factors (T : SimpleGraph V) (d : ℕ) (p : Option V) {n : ℕ}
    (x : Fin (n + 1) → V) (bs : Fin n → List (List V)) : ℝ≥0∞ :=
  ∏ j : Fin n, forwardMass T d (prevAt p x j.castSucc) (x j.castSucc) (x j.succ) *
    batchMass T d (prevAt p x j.castSucc) (x j.castSucc) (bs j)

private lemma factors_cons (T : SimpleGraph V) (d : ℕ) (p : Option V) {n : ℕ}
    (v : V) (x : Fin (n + 1) → V) (b : List (List V)) (bs : Fin n → List (List V)) :
    factors T d p (Fin.cons v x) (Fin.cons b bs) =
      forwardMass T d p v (x 0) * batchMass T d p v b * factors T d (some v) x bs := by
  simp [factors, Fin.prod_univ_succ, prevAt_succ]
  rfl

private lemma concatenate_cons {n : ℕ} (v : V) (x : Fin (n + 1) → V)
    (b : List (List V)) (bs : Fin n → List (List V)) :
    concatenate (Fin.cons v x) (Fin.cons b bs) =
      v :: (b.flatten ++ concatenate x bs) := by
  simp [concatenate, List.ofFn_succ, List.append_assoc]

private lemma concatenate_head {n : ℕ} (x : Fin (n + 1) → V)
    (bs : Fin n → List (List V)) :
    concatenate x bs = x 0 :: (concatenate x bs).tail := by
  cases n with
  | zero => simp [concatenate, show Fin.last 0 = 0 from rfl]
  | succ n =>
      rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail bs, concatenate_cons]
      rfl

private lemma tsum_fin_cons {α : Type*} {n : ℕ} (f : (Fin (n + 1) → α) → ℝ≥0∞) :
    (∑' x, f x) = ∑' (a) (xs), f (Fin.cons a xs) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => α)).tsum_eq f, ENNReal.tsum_prod']
  rfl

private lemma tsum_samples {α β : Type*} {n : ℕ}
    (f : (Fin (n + 1) → α) → (Fin (n + 1) → β) → ℝ≥0∞) :
    (∑' (x) (bs), f x bs) =
      ∑' (b) (u) (xs) (bs), f (Fin.cons u xs) (Fin.cons b bs) := by
  calc
    _ = ∑' (u) (xs) (b) (bs), f (Fin.cons u xs) (Fin.cons b bs) := by
      rw [tsum_fin_cons]
      exact tsum_congr fun u => tsum_congr fun xs => tsum_fin_cons _
    _ = ∑' (u) (b) (xs) (bs), f (Fin.cons u xs) (Fin.cons b bs) :=
      tsum_congr fun u => ENNReal.tsum_comm
    _ = _ := ENNReal.tsum_comm

private lemma planned_factors (T : SimpleGraph V) (d n : ℕ) (p : Option V) (v : V)
    (F : List V → ℝ≥0∞) :
    planned T d n p v F =
      ∑' (x : Fin n → V) (bs : Fin n → List (List V)),
        factors T d p (Fin.cons v x) bs * F (concatenate (Fin.cons v x) bs).tail := by
  induction n generalizing v p F with
  | zero =>
      rw [planned, tsum_eq_single (Fin.elim0 : Fin 0 → V),
        tsum_eq_single (Fin.elim0 : Fin 0 → List (List V))]
      rotate_left
      · intro b hb; exact (hb (Subsingleton.elim _ _)).elim
      · intro x hx; exact (hx (Subsingleton.elim _ _)).elim
      simp [factors, concatenate]
  | succ n ih =>
      rw [planned, tsum_samples]
      simp only [batchEval, factors_cons, concatenate_cons, List.tail_cons]
      apply tsum_congr
      intro b
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro u
      rw [ih]
      simp only [← ENNReal.tsum_mul_left, Fin.cons_zero]
      apply tsum_congr
      intro xs
      apply tsum_congr
      intro bs
      have hc := concatenate_head (Fin.cons u xs) bs
      conv_rhs => rw [hc]
      ac_rfl

private lemma decomposed_eq_planned (T : SimpleGraph V) (d : ℕ) (v₀ : V) {n : ℕ}
    (y : Fin (n + 1) → V) :
    decomposedPrefixMass T d v₀ y =
      if y 0 = v₀ then planned T d n none v₀ (cylinder (List.ofFn (Fin.tail y))) else 0 := by
  rw [decomposedPrefixMass, ENNReal.tsum_prod', tsum_fin_cons, tsum_eq_single v₀]
  · rw [List.ofFn_succ]
    by_cases h : y 0 = v₀
    · rw [if_pos h, planned_factors]
      apply tsum_congr
      intro xs
      apply tsum_congr
      intro bs
      have hc := concatenate_head (Fin.cons v₀ xs) bs
      rw [hc]
      simp only [Fin.cons_zero, List.tail_cons, List.take_succ_cons, List.cons.injEq, h,
        true_and, decompositionMass, ↓reduceIte, ← prevAt_none, factors]
      rw [cylinder, List.length_ofFn]
      let matched := (concatenate (Fin.cons v₀ xs) bs).tail.take n = List.ofFn (Fin.tail y)
      let mass := factors T d none (Fin.cons v₀ xs) bs
      change (if matched then mass else 0) = mass * (if matched then 1 else 0)
      by_cases he : matched
      · simp only [if_pos he, mul_one]
      · simp only [if_neg he, mul_zero]
    · rw [if_neg h]
      simp only [ENNReal.tsum_eq_zero]
      intro xs bs
      have hc := concatenate_head (Fin.cons v₀ xs) bs
      conv_lhs => rw [hc]
      simp only [Fin.cons_zero, List.take_succ_cons, List.cons.injEq, Ne.symm h,
        false_and, ↓reduceIte]
  · intro v hv
    simp [decompositionMass, hv]

open Filter Topology

private lemma tsum_finset {α : Type*} (s : Finset α) (f : α → ℝ≥0∞) :
    (∑' x, if x ∈ s then f x else 0) = ∑ x ∈ s, f x := by
  rw [sum_eq_tsum_indicator]
  simp only [Set.indicator, Finset.mem_coe]

private lemma cProb_mul (d : ℕ) : cProb d * ((d : ℝ≥0∞) + 1) = 1 := by
  exact ENNReal.inv_mul_cancel (by simp) (by simp)

private lemma cProb_down_add (d : ℕ) : cProb d * (d : ℝ≥0∞) + cProb d = 1 := by
  calc
    _ = cProb d * ((d : ℝ≥0∞) + 1) := by rw [mul_add, mul_one]
    _ = 1 := cProb_mul d

private lemma forward_one (T : SimpleGraph V) [T.LocallyFinite] (d : ℕ)
    (hd : 2 ≤ d) (hr : T.IsRegularOfDegree (d + 1)) (p : Option V) (v : V)
    (hp : ∀ u, p = some u → T.Adj v u) : (∑' u, forwardMass T d p v u) = 1 := by
  cases p with
  | none =>
      calc
        _ = ∑' u, if u ∈ T.neighborFinset v then cProb d else 0 := by
          apply tsum_congr
          intro u
          simp [forwardMass, cProb]
        _ = _ := by
          rw [tsum_finset, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, hr.degree_eq]
          simpa [nsmul_eq_mul, mul_comm] using cProb_mul d
  | some w =>
      have hw : w ∈ T.neighborFinset v := by simpa using hp w rfl
      calc
        _ = ∑' u, if u ∈ (T.neighborFinset v).erase w then aProb d else 0 := by
          apply tsum_congr
          intro u
          simp [forwardMass, aProb, and_comm]
        _ = _ := by
          rw [tsum_finset, Finset.sum_const, Finset.card_erase_of_mem hw,
            SimpleGraph.card_neighborFinset_eq_degree, hr.degree_eq]
          simpa [nsmul_eq_mul, mul_comm] using aProb_mul d hd

private lemma stepP_height_sum (hT : T.IsTree) [T.LocallyFinite] (d : ℕ)
    (hd : 2 ≤ d) (hr : T.IsRegularOfDegree (d + 1)) (v base : V) (hv : v ≠ base)
    (F : ℕ → ℝ≥0∞) :
    (∑' u, stepP T d base v u * F (T.dist u base)) =
      cProb d * (d : ℝ≥0∞) * F (T.dist v base - 1) + cProb d * F (T.dist v base + 1) := by
  obtain ⟨w, hw, hu⟩ := unique_inward hT hv
  let s := T.neighborFinset v
  have hws : w ∈ s := by simpa [s] using hw.1
  have hsum : (∑' u, stepP T d base v u * F (T.dist u base)) =
      ∑ u ∈ s, stepP T d base v u * F (T.dist u base) := by
    rw [← tsum_finset]
    apply tsum_congr
    intro u
    by_cases hu : T.Adj v u <;> simp [s, hu, stepP]
  have hwd : T.dist w base = T.dist v base - 1 := by
    have hh := hT.dist_eq_dist_add_one_of_adj base hw.1
    simp only [SimpleGraph.dist_comm (G := T) (u := base)] at hh
    have := hw.2
    omega
  rw [hsum, ← Finset.sum_erase_add _ _ hws, stepP_inward T d hv hw.1 hw.2, hwd, add_comm]
  congr 1
  have he : ∑ u ∈ s.erase w, stepP T d base v u * F (T.dist u base) =
      ∑ _u ∈ s.erase w, (cProb d * aProb d) * F (T.dist v base + 1) := by
    apply Finset.sum_congr rfl
    intro u hus
    obtain ⟨hun, hm⟩ := Finset.mem_erase.mp hus
    have ha : T.Adj v u := by simpa [s] using hm
    have hde : T.dist u base = T.dist v base + 1 := by
      have hh := hT.dist_eq_dist_add_one_of_adj base ha
      simp only [SimpleGraph.dist_comm (G := T) (u := base)] at hh
      by_contra hn
      exact hun (hu u ⟨ha, by omega⟩)
    rw [stepP_outward T d hv ha (by omega), hde]
  rw [he, Finset.sum_const, Finset.card_erase_of_mem hws]
  have hs : s.card = d + 1 := by simp [s, SimpleGraph.card_neighborFinset_eq_degree, hr.degree_eq]
  rw [hs, Nat.add_sub_cancel, nsmul_eq_mul]
  calc
    _ = cProb d * (aProb d * (d : ℝ≥0∞)) * F (T.dist v base + 1) := by ac_rfl
    _ = _ := by rw [aProb_mul d hd, mul_one]

private noncomputable def returnCut (T : SimpleGraph V) (d : ℕ) (b v : V) (m : ℕ) : ℝ≥0∞ :=
  ∑' r, if r.length ≤ m then returnMass T d b v r else 0

private lemma returnCut_base (T : SimpleGraph V) (d : ℕ) (b : V) (m : ℕ) :
    returnCut T d b b m = 1 := by rw [returnCut, tsum_list]; simp [returnMass]

private lemma returnCut_zero (T : SimpleGraph V) (d : ℕ) (b v : V) (hv : v ≠ b) :
    returnCut T d b v 0 = 0 := by rw [returnCut, tsum_list]; simp [returnMass, hv]

private lemma returnCut_succ (T : SimpleGraph V) (d : ℕ) (b v : V) (hv : v ≠ b) (m : ℕ) :
    returnCut T d b v (m + 1) = ∑' u, stepP T d b v u * returnCut T d b u m := by
  rw [returnCut, tsum_list]
  simp only [List.length_nil, Nat.zero_le, ↓reduceIte,
    show returnMass T d b v [] = 0 by simp [returnMass, hv], zero_add]
  apply tsum_congr
  intro u
  simp only [List.length_cons, Nat.succ_le_succ_iff, returnMass_cons, returnCut,
    ← ENNReal.tsum_mul_left, mul_ite, mul_zero]

private noncomputable def hit (d : ℕ) : ℕ → ℕ → ℝ≥0∞
  | 0, k => if k = 0 then 1 else 0
  | _ + 1, 0 => 1
  | m + 1, k + 1 => cProb d * (d : ℝ≥0∞) * hit d m k + cProb d * hit d m (k + 2)

private noncomputable def miss (d : ℕ) : ℕ → ℕ → ℝ≥0∞
  | 0, k => if k = 0 then 0 else 1
  | _ + 1, 0 => 0
  | m + 1, k + 1 => cProb d * (d : ℝ≥0∞) * miss d m k + cProb d * miss d m (k + 2)

private lemma hit_add_miss (d m k : ℕ) : hit d m k + miss d m k = 1 := by
  induction m generalizing k with
  | zero => cases k <;> simp [hit, miss]
  | succ m ih =>
      cases k with
      | zero => simp [hit, miss]
      | succ k =>
          simp only [hit, miss]
          rw [show ∀ a b c e : ℝ≥0∞, a + b + (c + e) = (a + c) + (b + e) by
            intros; ac_rfl, ← mul_add, ← mul_add, ih, ih, mul_one, mul_one]
          exact cProb_down_add d

private lemma returnCut_eq_hit (hT : T.IsTree) [T.LocallyFinite] (d : ℕ)
    (hd : 2 ≤ d) (hr : T.IsRegularOfDegree (d + 1)) (b v : V) (m : ℕ) :
    returnCut T d b v m = hit d m (T.dist v b) := by
  induction m generalizing v with
  | zero =>
      by_cases h : v = b
      · subst v; simp [hit, returnCut_base]
      · have hn := hT.connected.pos_dist_of_ne h
        simp [hit, returnCut_zero T d b v h, hn.ne']
  | succ m ih =>
      by_cases h : v = b
      · subst v; simp [hit, returnCut_base]
      · have hn := hT.connected.pos_dist_of_ne h
        rw [returnCut_succ T d b v h]
        simp_rw [ih]
        rw [stepP_height_sum hT d hd hr v b h]
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
        simp [hk, hit]

-- The weight (3 / 2) ^ k bounds the mass still away from the base.
-- Its expectation contracts by at least the factor 17 / 18 at each step.
private noncomputable def contraction : ℝ≥0∞ := (17 / 18 : ℝ≥0)
private noncomputable def potential : ℝ≥0∞ := (3 / 2 : ℝ≥0)

private lemma one_le_potential : 1 ≤ potential := by
  unfold potential
  have h : (1 : ℝ≥0) ≤ 3 / 2 := by
    exact_mod_cast (by norm_num : (1 : ℝ) ≤ 3 / 2)
  exact_mod_cast h

private lemma contraction_lt_one : contraction < 1 := by
  unfold contraction
  exact_mod_cast (by norm_num : (17 / 18 : ℝ≥0) < 1)

private lemma drift_bound (d : ℕ) (hd : 2 ≤ d) :
    cProb d * (d : ℝ≥0∞) + cProb d * potential ^ 2 ≤ contraction * potential := by
  have h (x : ℝ≥0) (hx : 2 ≤ x) : (x + (3 / 2) ^ 2) ≤
      (17 / 18 * (3 / 2)) * (x + 1) := by
    have hx' : (2 : ℝ) ≤ x := by exact_mod_cast hx
    have hh : (x : ℝ) + (3 / 2) ^ 2 ≤ (17 / 18 * (3 / 2)) * (x + 1) := by
      linarith
    exact_mod_cast hh
  have h' : (d : ℝ≥0∞) + potential ^ 2 ≤
      (contraction * potential) * ((d : ℝ≥0∞) + 1) := by
    unfold contraction potential
    exact_mod_cast h (d : ℝ≥0) (by exact_mod_cast hd)
  rw [← mul_add, cProb, ENNReal.inv_mul_le_iff (by simp) (by simp), mul_comm]
  exact h'

private lemma miss_le (d : ℕ) (hd : 2 ≤ d) (m k : ℕ) :
    miss d m k ≤ contraction ^ m * potential ^ k := by
  induction m generalizing k with
  | zero =>
      simp only [pow_zero, one_mul, miss]
      split
      · exact zero_le
      · exact one_le_pow₀ one_le_potential
  | succ m ih =>
      cases k with
      | zero => simp [miss]
      | succ k =>
          simp only [miss]
          calc
            _ ≤ cProb d * (d : ℝ≥0∞) * (contraction ^ m * potential ^ k) +
                cProb d * (contraction ^ m * potential ^ (k + 2)) :=
              by gcongr <;> apply ih
            _ = (cProb d * (d : ℝ≥0∞) + cProb d * potential ^ 2) *
                (contraction ^ m * potential ^ k) := by
              rw [pow_add potential k 2, add_mul]
              ac_rfl
            _ ≤ (contraction * potential) * (contraction ^ m * potential ^ k) :=
              by gcongr; exact drift_bound d hd
            _ = _ := by rw [pow_succ contraction, pow_succ potential]; ac_rfl

private lemma return_one (hT : T.IsTree) [T.LocallyFinite] (d : ℕ)
    (hd : 2 ≤ d) (hr : T.IsRegularOfDegree (d + 1)) (b v : V) :
    ∑' r, returnMass T d b v r = 1 := by
  apply le_antisymm
  · rw [ENNReal.tsum_eq_iSup_sum]
    apply iSup_le
    intro s
    let m := s.sup List.length
    calc
      _ = ∑ r ∈ s, if r.length ≤ m then returnMass T d b v r else 0 := by
        apply Finset.sum_congr rfl
        intro r hr
        rw [if_pos (Finset.le_sup (f := List.length) hr)]
      _ ≤ returnCut T d b v m := ENNReal.sum_le_tsum _
      _ ≤ 1 := by
        rw [returnCut_eq_hit hT d hd hr, ← hit_add_miss d m (T.dist v b)]
        exact le_self_add
  · have hcut (m : ℕ) : returnCut T d b v m ≤ ∑' r, returnMass T d b v r :=
      ENNReal.tsum_le_tsum fun r => by split <;> simp
    have hl (m : ℕ) : 1 ≤ (∑' r, returnMass T d b v r) +
        contraction ^ m * potential ^ T.dist v b := by
      rw [← hit_add_miss d m (T.dist v b), ← returnCut_eq_hit hT d hd hr]
      exact add_le_add (hcut m) (miss_le d hd m _)
    have ht : Tendsto (fun m : ℕ => contraction ^ m * potential ^ T.dist v b) atTop (𝓝 0) := by
      conv_rhs => rw [← zero_mul (potential ^ T.dist v b)]
      apply ENNReal.Tendsto.mul_const (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one contraction_lt_one)
      right
      simp [potential, ENNReal.div_ne_top]
    have ht' : Tendsto (fun m : ℕ => (∑' r, returnMass T d b v r) +
        contraction ^ m * potential ^ T.dist v b) atTop
        (𝓝 ((∑' r, returnMass T d b v r) + 0)) := tendsto_const_nhds.add ht
    simpa using ge_of_tendsto' ht' hl

private lemma excursion_one (hT : T.IsTree) [T.LocallyFinite] (d : ℕ)
    (hd : 2 ≤ d) (hr : T.IsRegularOfDegree (d + 1)) (p : Option V) (v : V)
    (hp : ∀ u, p = some u → T.Adj v u) : ∑' r, excursionMass T d p v r = 1 := by
  rw [tsum_list]
  simp only [excursionMass, zero_add, ENNReal.tsum_mul_left, return_one hT d hd hr,
    mul_one]
  exact forward_one T d hd hr p v hp

private lemma listProduct_one {α : Type*} (f : α → ℝ≥0∞) (hf : ∑' a, f a = 1) (n : ℕ) :
    (∑' b : List α, if b.length = n then (b.map f).prod else 0) = 1 := by
  induction n with
  | zero => rw [tsum_list]; simp
  | succ n ih =>
      rw [tsum_list]
      simp only [List.length_nil, Nat.zero_ne_add_one, ↓reduceIte, zero_add, List.length_cons,
        Nat.add_right_cancel_iff, List.map_cons, List.prod_cons]
      rw [← hf]
      apply tsum_congr
      intro a
      calc
        _ = f a * (∑' xs : List α, if xs.length = n then (xs.map f).prod else 0) := by
          rw [← ENNReal.tsum_mul_left]
          apply tsum_congr
          intro xs
          split <;> simp_all
        _ = f a := by rw [ih, mul_one]

private lemma stop_add_repeat (d : ℕ) (hd : 2 ≤ d) (p : Option V) :
    stop d p + repeatP d p = 1 := by
  cases p with
  | none => simpa only [stop, repeatP, aProb, bProb, add_comm] using aProb_add_bProb d hd
  | some w => simpa [stop, repeatP, cProb, div_eq_mul_inv, mul_comm] using cProb_down_add d

private lemma repeat_lt_one (d : ℕ) (hd : 2 ≤ d) (p : Option V) : repeatP d p < 1 := by
  have h : (1 : ℝ≥0∞) < d := by exact_mod_cast (show 1 < d by omega)
  cases p <;> simp only [repeatP, ENNReal.inv_lt_one]
  · exact h
  · exact h.trans_le le_self_add

private lemma batch_one (hT : T.IsTree) [T.LocallyFinite] (d : ℕ)
    (hd : 2 ≤ d) (hr : T.IsRegularOfDegree (d + 1)) (p : Option V) (v : V)
    (hp : ∀ u, p = some u → T.Adj v u) : ∑' b, batchMass T d p v b = 1 := by
  have he (b : List (List V)) :
      batchMass T d p v b = stop d p * repeatP d p ^ b.length *
        (b.map (excursionMass T d p v)).prod := by cases p <;> rfl
  simp_rw [he, mul_assoc]
  rw [ENNReal.tsum_mul_left, ← ENNReal.tsum_fiberwise _ List.length]
  have hh (n : ℕ) :
      (∑' b : (List.length (α := List V)) ⁻¹' {n},
        repeatP d p ^ (b : List (List V)).length * ((b : List (List V)).map (excursionMass T d p v)).prod) =
        repeatP d p ^ n := by
    have hlen (b : (List.length (α := List V)) ⁻¹' {n}) : (b : List (List V)).length = n := b.2
    simp_rw [hlen, ENNReal.tsum_mul_left]
    rw [tsum_subtype ((List.length (α := List V)) ⁻¹' {n})
      (fun b : List (List V) => (b.map (excursionMass T d p v)).prod)]
    simp only [Set.indicator, Set.mem_preimage, Set.mem_singleton_iff]
    rw [listProduct_one _ (excursion_one hT d hd hr p v hp), mul_one]
  simp_rw [hh, ENNReal.tsum_geometric]
  have hs : 1 - repeatP d p = stop d p :=
    ENNReal.sub_eq_of_eq_add (ne_top_of_lt (repeat_lt_one d hd p)) (stop_add_repeat d hd p).symm
  rw [hs, ENNReal.mul_inv_cancel]
  · intro h; simpa [h, ne_of_lt (repeat_lt_one d hd p)] using stop_add_repeat d hd p
  · exact ne_top_of_le_ne_top ENNReal.one_ne_top
      (le_self_add.trans_eq (stop_add_repeat d hd p))

private lemma planned_one (hT : T.IsTree) [T.LocallyFinite] (d m : ℕ)
    (hd : 2 ≤ d) (hr : T.IsRegularOfDegree (d + 1)) (p : Option V) (v : V)
    (hp : ∀ u, p = some u → T.Adj v u) : planned T d m p v (fun _ => 1) = 1 := by
  induction m generalizing p v with
  | zero => rfl
  | succ m ih =>
      simp only [planned, batchEval]
      have hh (u : V) : forwardMass T d p v u * planned T d m (some v) u (fun _ => 1) =
          forwardMass T d p v u := by
        by_cases ha : T.Adj v u
        · rw [ih _ _ (by intro w hw; simpa [← Option.some.inj hw] using ha.symm), mul_one]
        · simp [forwardMass, ha]
      simp only [hh, forward_one T d hd hr p v hp, mul_one, batch_one hT d hd hr p v hp]

private lemma active_one (hT : T.IsTree) [T.LocallyFinite] (d m : ℕ)
    (hd : 2 ≤ d) (hr : T.IsRegularOfDegree (d + 1)) (p : Option V) (v x : V)
    (hp : ∀ u, p = some u → T.Adj v u) : active T d m p v x (fun _ => 1) = 1 := by
  simp [active, retEval, planned_one hT d m hd hr p v hp, return_one hT d hd hr]

private noncomputable def simpleSuffix (T : SimpleGraph V) (d : ℕ) : V → List V → ℝ≥0∞
  | _, [] => 1
  | v, u :: ys => if T.Adj v u then cProb d * simpleSuffix T d u ys else 0

private lemma mixture_cylinder (hT : T.IsTree) [T.LocallyFinite] (d N : ℕ)
    (hd : 2 ≤ d) (hr : T.IsRegularOfDegree (d + 1)) {x root : V}
    (p : T.Walk x root) (hp : p.IsPath) (ys : List V) (hn : ys.length + p.length ≤ N) :
    mixture T d N p ys = simpleSuffix T d x ys := by
  induction ys generalizing x with
  | nil =>
      rw [simpleSuffix, mixture, ← mix_one (aProb d) (bProb d) (aProb_add_bProb d hd) p.length]
      apply mix_congr
      intro j _
      unfold pathValue
      exact active_one hT d _ hd hr _ _ _ (fun u hu => (stateAt_prev p j hu).1)
  | cons y ys ih =>
      have hN : p.length < N := by simp only [List.length_cons] at hn; omega
      by_cases h : T.Adj x y
      · rw [simpleSuffix, if_pos h]
        by_cases hy : y ∈ p.support
        · have he := hT.isAcyclic.eq_snd_of_adj_start hp h hy
          cases p with
          | nil =>
              exact (h.ne (by simpa using he.symm)).elim
          | @cons x' z root' hz q =>
              rw [SimpleGraph.Walk.snd_cons] at he
              subst y
              rw [mixture_inward hT d N hd q hz hp hN]
              have hq := (SimpleGraph.Walk.cons_isPath_iff _ _).1 hp |>.1
              rw [ih q hq (by simp only [SimpleGraph.Walk.length_cons, List.length_cons] at hn; omega)]
        · rw [mixture_outward hT d N hd hp h hy hN]
          have hq : (p.cons h.symm).IsPath := (SimpleGraph.Walk.cons_isPath_iff _ _).2 ⟨hp, hy⟩
          rw [ih _ hq (by simpa only [SimpleGraph.Walk.length_cons, List.length_cons,
            Nat.add_assoc, Nat.add_comm 1 p.length] using hn)]
      · rw [simpleSuffix, if_neg h, mixture_not_adj T d N p hp h hN]

private lemma planned_cylinder (hT : T.IsTree) [T.LocallyFinite] (d N : ℕ)
    (hd : 2 ≤ d) (hr : T.IsRegularOfDegree (d + 1)) (x : V) (ys : List V)
    (hn : ys.length ≤ N) :
    planned T d N none x (cylinder ys) = simpleSuffix T d x ys := by
  have hh := mixture_cylinder hT d N hd hr (SimpleGraph.Walk.nil : T.Walk x x)
    (by simp) ys (by simpa using hn)
  simpa [mixture, mix, pathValue, stateAt, active_base] using hh

private lemma simpleSuffix_fin (T : SimpleGraph V) (d : ℕ) {n : ℕ} (x : V)
    (ys : Fin n → V) :
    simpleSuffix T d x (List.ofFn ys) =
      if ∀ i : Fin n, T.Adj ((Fin.cons (α := fun _ => V) x ys) i.castSucc)
        ((Fin.cons (α := fun _ => V) x ys) i.succ)
      then cProb d ^ n else 0 := by
  induction n generalizing x with
  | zero => simp [simpleSuffix]
  | succ n ih =>
      rw [List.ofFn_succ, simpleSuffix, ih]
      simp only [Fin.forall_fin_succ]
      have he : Fin.cons (α := fun _ => V) (ys 0) (fun i => ys i.succ) = ys :=
        Fin.cons_self_tail ys
      rw [he]
      simp only [Fin.cons_zero, Fin.cons_succ, Fin.castSucc_zero, ← Fin.succ_castSucc]
      by_cases h : T.Adj x (ys 0) <;> simp [h, mul_ite, pow_succ']

end OMA.ExcursionProof

open OMA.ExcursionProof OMA.S_mo_275970

theorem OMA.solution : type_of% @OMA.S_mo_275970.main := by
  intro V _ T _ d hd hT hr v₀ n y
  rw [decomposed_eq_planned]
  by_cases h : y 0 = v₀
  · subst v₀
    rw [if_pos rfl, planned_cylinder hT d n hd hr _ _ (by simp), simpleSuffix_fin,
      Fin.cons_self_tail]
    unfold simplePrefixMass cProb
    by_cases ha : ∀ j : Fin n, T.Adj (y j.castSucc) (y j.succ)
    · rw [if_pos ha, if_pos (And.intro rfl ha)]
    · rw [if_neg ha, if_neg (fun hh => ha hh.2)]
  · simp [simplePrefixMass, h]
