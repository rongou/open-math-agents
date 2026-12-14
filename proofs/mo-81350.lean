import OMAStatements.S_mo_81350

/-!
# Proof of `mo-81350`: Hochster-Eagon Theorem via the Reynolds Operator

Pure constructive proof (zero `Classical.choice`, zero extra imports) of all 5 parts of
`OMA.S_mo_81350.main`.
-/

namespace OMA.P_mo_81350

open OMA.S_mo_81350

section FinSumHelpers

variable {A B : Type} [CommRing A] [CommRing B]

private theorem ring_neg_add (x y : A) : -(x + y) = -x + -y := by
  symm; apply eq_neg_of_add_eq_zero_left
  calc (-x + -y) + (x + y) = (-x + (-y + x)) + y := by rw [← add_assoc, add_assoc (-x)]
    _ = (-x + (x + -y)) + y := by rw [add_comm (-y) x]
    _ = ((-x + x) + -y) + y := by rw [← add_assoc (-x) x (-y)]
    _ = (0 + -y) + y := by rw [neg_add_cancel]
    _ = -y + y := by rw [zero_add]
    _ = 0 := neg_add_cancel y

private theorem list_get_map {α β : Type} (f : α → β) (l : List α) (i : Fin l.length) :
    (l.map f).get ⟨i.val, by rw [List.length_map]; exact i.isLt⟩ = f (l.get i) := by
  induction l with
  | nil => exact Fin.elim0 i
  | cons a t ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact ih j

private theorem finSum_zero (n : Nat) :
    finSum n (fun _ : Fin n => (0 : A)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp only [finSum]
    rw [ih, add_zero]

private theorem finSum_congr {n : Nat} (f g : Fin n → A) (h : ∀ i, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp only [finSum]
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
           (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
           (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩),
        h ⟨k, Nat.lt_succ_self k⟩]

private theorem finSum_add {n : Nat} (f g : Fin n → A) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => simp only [finSum, add_zero]
  | succ k ih =>
    dsimp only [finSum]
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
           (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    rw [add_assoc, add_assoc]
    congr 1
    rw [← add_assoc, add_comm (finSum k (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)), add_assoc]

private theorem finSum_mul_left {n : Nat} (c : A) (f : Fin n → A) :
    finSum n (fun i => c * f i) = c * finSum n f := by
  induction n with
  | zero => simp only [finSum, mul_zero]
  | succ k ih =>
    dsimp only [finSum]
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), left_distrib]

private theorem finSum_mul_right {n : Nat} (f : Fin n → A) (c : A) :
    finSum n (fun i => f i * c) = finSum n f * c := by
  induction n with
  | zero => simp only [finSum, zero_mul]
  | succ k ih =>
    dsimp only [finSum]
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), right_distrib]

private theorem finSum_const (n : Nat) (c : A) :
    finSum n (fun _ : Fin n => c) = (n : A) * c := by
  induction n with
  | zero =>
    dsimp only [finSum]
    have h0 : ((0 : Nat) : A) = 0 := Nat.cast_zero
    rw [h0, zero_mul]
  | succ k ih =>
    dsimp only [finSum]
    rw [ih]
    have hs : (((k + 1 : Nat) : A)) = (k : A) + 1 := Nat.cast_succ k
    rw [hs, right_distrib, one_mul]

private theorem finSum_map {n : Nat} (φ : A → B) (h0 : φ 0 = 0)
    (hadd : ∀ x y, φ (x + y) = φ x + φ y) (f : Fin n → A) :
    φ (finSum n f) = finSum n (fun i => φ (f i)) := by
  induction n with
  | zero => exact h0
  | succ k ih =>
    dsimp only [finSum]
    rw [hadd, ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]

private theorem finSum_single {n : Nat} (k : Fin n) (v : A) :
    finSum n (fun i => if i = k then v else 0) = v := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    dsimp only [finSum]
    by_cases hk : k.val = m
    · have hkeq : k = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hk
      subst hkeq
      have hzero : finSum m (fun i : Fin m =>
          if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩
          then v else 0) = 0 := by
        rw [finSum_congr _ (fun _ => (0 : A)), finSum_zero]
        intro i
        have hne : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) ≠ ⟨m, Nat.lt_succ_self m⟩ := by
          intro h
          have hv : i.val = m := congrArg Fin.val h
          exact Nat.ne_of_lt i.isLt hv
        exact if_neg hne
      rw [hzero, zero_add, if_pos rfl]
    · have hlt : k.val < m := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ k.isLt) hk
      let k' : Fin m := ⟨k.val, hlt⟩
      have hne_last : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ k := by
        intro h; exact hk (congrArg Fin.val h).symm
      rw [if_neg hne_last, add_zero]
      have hcongr : finSum m (fun i : Fin m =>
          if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) = k then v else 0) =
          finSum m (fun i : Fin m => if i = k' then v else 0) := by
        apply finSum_congr
        intro i
        by_cases hi : i = k'
        · subst hi
          have heq : (⟨k'.val, Nat.lt_succ_of_lt k'.isLt⟩ : Fin (m + 1)) = k := Fin.ext rfl
          rw [if_pos heq, if_pos rfl]
        · have hne : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) ≠ k := by
            intro h; have hv : i.val = k.val := congrArg Fin.val h; exact hi (Fin.ext hv)
          rw [if_neg hne, if_neg hi]
      rw [hcongr]
      exact ih k'

private theorem finSum_swap (m n : Nat) (f : Fin m → Fin n → A) :
    finSum m (fun i => finSum n (fun j => f i j)) =
    finSum n (fun j => finSum m (fun i => f i j)) := by
  induction m with
  | zero =>
    dsimp only [finSum]
    exact (finSum_zero n).symm
  | succ k ih =>
    dsimp only [finSum]
    rw [ih (fun i j => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j)]
    exact (finSum_add _ _).symm

private theorem finSum_bij {n : Nat} (σ τ : Fin n → Fin n)
    (hστ : ∀ i, σ (τ i) = i) (hτσ : ∀ i, τ (σ i) = i) (f : Fin n → A) :
    finSum n (fun i => f (σ i)) = finSum n f := by
  have h1 : finSum n (fun i => f (σ i)) =
      finSum n (fun i => finSum n (fun j => if j = σ i then f j else 0)) := by
    apply finSum_congr; intro i
    have hs : finSum n (fun j => if j = σ i then f j else 0) =
        finSum n (fun j => if j = σ i then f (σ i) else 0) := by
      apply finSum_congr; intro j
      by_cases hj : j = σ i
      · subst hj; rfl
      · rw [if_neg hj, if_neg hj]
    rw [hs, finSum_single]
  rw [h1, finSum_swap]
  apply finSum_congr; intro j
  have h2 : finSum n (fun i => if j = σ i then f j else 0) =
      finSum n (fun i => if i = τ j then f j else 0) := by
    apply finSum_congr; intro i
    by_cases hij : i = τ j
    · subst hij
      rw [if_pos (hστ j).symm, if_pos rfl]
    · have hne : j ≠ σ i := by
        intro h; apply hij; rw [h, hτσ]
      rw [if_neg hne, if_neg hij]
  rw [h2]
  exact finSum_single (τ j) (f j)

private theorem finSum_anti_symm {d : Nat} (f : Fin d → Fin d → A)
    (hdiag : ∀ i, f i i = 0) (hanti : ∀ i j, i ≠ j → f i j + f j i = 0) :
    finSum d (fun i => finSum d (fun j => f i j)) = 0 := by
  have hsplit : finSum d (fun i => finSum d (fun j => f i j)) =
      finSum d (fun i => finSum d (fun j =>
        (if i.val < j.val then f i j else 0) + (if j.val < i.val then f i j else 0))) := by
    apply finSum_congr; intro i
    apply finSum_congr; intro j
    by_cases hlt : i.val < j.val
    · have hnot : ¬ j.val < i.val := Nat.not_lt_of_gt hlt
      rw [if_pos hlt, if_neg hnot, add_zero]
    · by_cases hgt : j.val < i.val
      · rw [if_neg hlt, if_pos hgt, zero_add]
      · have heq : i = j := Fin.ext (Nat.le_antisymm (Nat.not_lt.mp hgt) (Nat.not_lt.mp hlt))
        subst heq
        rw [if_neg hlt, hdiag, add_zero]
  rw [hsplit]
  have hsum : finSum d (fun i => finSum d (fun j =>
        (if i.val < j.val then f i j else 0) + (if j.val < i.val then f i j else 0))) =
      finSum d (fun i => finSum d (fun j => if i.val < j.val then f i j else 0)) +
      finSum d (fun i => finSum d (fun j => if j.val < i.val then f i j else 0)) := by
    rw [← finSum_add]
    apply finSum_congr; intro i
    exact finSum_add _ _
  rw [hsum]
  rw [finSum_swap d d (fun i j => if j.val < i.val then f i j else 0)]
  rw [← finSum_add]
  have hzero : ∀ i : Fin d,
      finSum d (fun j => if i.val < j.val then f i j else 0) +
      finSum d (fun j => if i.val < j.val then f j i else 0) = 0 := by
    intro i
    rw [← finSum_add]
    rw [finSum_congr _ (fun _ => (0 : A)), finSum_zero]
    intro j
    by_cases hlt : i.val < j.val
    · rw [if_pos hlt, if_pos hlt]
      exact hanti i j (fun h => Nat.ne_of_lt hlt (congrArg Fin.val h))
    · rw [if_neg hlt, if_neg hlt, add_zero]
  rw [finSum_congr _ (fun _ => (0 : A)) hzero, finSum_zero]

private theorem fin_choice {α : Type} :
    ∀ (n : Nat) (Q : Fin n → α → Prop),
      (∀ i : Fin n, ∃ x : α, Q i x) → ∃ f : Fin n → α, ∀ i : Fin n, Q i (f i) := by
  intro n
  induction n with
  | zero =>
    intro _ _
    exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ k ih =>
    intro Q hQ
    rcases ih (fun i : Fin k => Q ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i => hQ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) with ⟨fprev, hfprev⟩
    rcases hQ ⟨k, Nat.lt_succ_self k⟩ with ⟨xk, hxk⟩
    refine ⟨fun i => if hlt : i.val < k then fprev ⟨i.val, hlt⟩ else xk, ?_⟩
    intro i
    dsimp only []
    by_cases hlt : i.val < k
    · rw [dif_pos hlt]
      exact hfprev ⟨i.val, hlt⟩
    · rw [dif_neg hlt]
      have hi : i = ⟨k, Nat.lt_succ_self k⟩ :=
        Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.not_lt.mp hlt))
      rw [hi]; exact hxk

end FinSumHelpers

section ReynoldsAndIntegrality

variable {m : Nat} (G : FinGroup m) (S : Type) [CommRing S] (α : RingAction G S)

private theorem act_neg (g : Fin m) (x : S) : α.act g (-x) = -(α.act g x) := by
  have h := α.act_add g (-x) x
  rw [neg_add_cancel, α.act_zero] at h
  exact eq_neg_of_add_eq_zero_left h.symm

private theorem act_natCast (g : Fin m) (n : Nat) : α.act g (n : S) = (n : S) := by
  induction n with
  | zero =>
    have h0 : ((0 : Nat) : S) = 0 := Nat.cast_zero
    rw [h0, α.act_zero]
  | succ k ih =>
    have hs : (((k + 1 : Nat) : S)) = (k : S) + 1 := Nat.cast_succ k
    rw [hs, α.act_add, ih, α.act_one_ring]

private theorem act_u (u : S) (hu : (m : S) * u = 1) (g : Fin m) : α.act g u = u := by
  have h1 : (m : S) * α.act g u = 1 := by
    have h := congrArg (α.act g) hu
    rw [α.act_mul_ring, act_natCast G S α g m, α.act_one_ring] at h
    exact h
  calc α.act g u = 1 * α.act g u := (one_mul _).symm
    _ = (u * (m : S)) * α.act g u := by rw [mul_comm u (m : S), hu]
    _ = u * ((m : S) * α.act g u) := mul_assoc _ _ _
    _ = u * 1 := by rw [h1]
    _ = u := mul_one _

private def reynolds (u : S) (hu : (m : S) * u = 1) (x : S) : InvSubring G S α :=
  ⟨u * finSum m (fun h => α.act h x), fun g => by
    rw [α.act_mul_ring, act_u G S α u hu g]
    congr 1
    rw [finSum_map (α.act g) (α.act_zero g) (α.act_add g)]
    have hcongr : finSum m (fun h => α.act g (α.act h x)) =
        finSum m (fun h => α.act (G.mul g h) x) :=
      finSum_congr _ _ (fun h => (α.act_mul g h x).symm)
    rw [hcongr]
    exact finSum_bij (fun h => G.mul g h) (fun h => G.mul (G.inv g) h)
      (fun h => by rw [← G.mul_assoc, G.mul_inv_cancel, G.one_mul])
      (fun h => by rw [← G.mul_assoc, G.inv_mul_cancel, G.one_mul])
      (fun h => α.act h x)⟩

private theorem reynolds_add (u : S) (hu : (m : S) * u = 1) (x y : S) :
    reynolds G S α u hu (x + y) = reynolds G S α u hu x + reynolds G S α u hu y := by
  apply Subtype.ext
  change u * finSum m (fun h => α.act h (x + y)) =
    u * finSum m (fun h => α.act h x) + u * finSum m (fun h => α.act h y)
  rw [finSum_congr _ (fun h => α.act h x + α.act h y) (fun h => α.act_add h x y),
      finSum_add, left_distrib]

private theorem reynolds_zero (u : S) (hu : (m : S) * u = 1) :
    reynolds G S α u hu 0 = 0 := by
  apply Subtype.ext
  change u * finSum m (fun h => α.act h 0) = 0
  rw [finSum_congr _ (fun _ => (0 : S)) (fun h => α.act_zero h), finSum_zero, mul_zero]

private theorem reynolds_smul (u : S) (hu : (m : S) * u = 1)
    (a : InvSubring G S α) (x : S) :
    reynolds G S α u hu (invIncl a * x) = a * reynolds G S α u hu x := by
  apply Subtype.ext
  change u * finSum m (fun h => α.act h (a.val * x)) =
    a.val * (u * finSum m (fun h => α.act h x))
  rw [finSum_congr _ (fun h => a.val * α.act h x)
      (fun h => by rw [α.act_mul_ring, a.property h]),
      finSum_mul_left, ← mul_assoc, mul_comm u a.val, mul_assoc]

private theorem reynolds_incl (u : S) (hu : (m : S) * u = 1) (a : InvSubring G S α) :
    reynolds G S α u hu (invIncl a) = a := by
  apply Subtype.ext
  change u * finSum m (fun h => α.act h a.val) = a.val
  rw [finSum_congr _ (fun _ => a.val) (fun h => a.property h),
      finSum_const, ← mul_assoc, mul_comm u (m : S), hu, one_mul]

private theorem reynolds_act (u : S) (hu : (m : S) * u = 1) (g : Fin m) (x : S) :
    reynolds G S α u hu (α.act g x) = reynolds G S α u hu x := by
  apply Subtype.ext
  change u * finSum m (fun h => α.act h (α.act g x)) = u * finSum m (fun h => α.act h x)
  congr 1
  rw [finSum_congr _ (fun h => α.act (G.mul h g) x) (fun h => (α.act_mul h g x).symm)]
  exact finSum_bij (fun h => G.mul h g) (fun h => G.mul h (G.inv g))
    (fun h => by rw [G.mul_assoc, G.inv_mul_cancel, G.mul_one])
    (fun h => by rw [G.mul_assoc, G.mul_inv_cancel, G.mul_one])
    (fun h => α.act h x)

private theorem reynolds_neg (u : S) (hu : (m : S) * u = 1) (x : S) :
    reynolds G S α u hu (-x) = -(reynolds G S α u hu x) := by
  have h := reynolds_add G S α u hu (-x) x
  rw [neg_add_cancel, reynolds_zero G S α u hu] at h
  exact eq_neg_of_add_eq_zero_left h.symm

private theorem reynolds_splitting (u : S) (hu : (m : S) * u = 1) (x : S) :
    ∃ (a : InvSubring G S α) (k : S),
      reynolds G S α u hu k = 0 ∧ x = invIncl a + k ∧
      ∀ (a' : InvSubring G S α) (k' : S),
        reynolds G S α u hu k' = 0 → x = invIncl a' + k' → a' = a ∧ k' = k := by
  let a := reynolds G S α u hu x
  let k := x + -(invIncl a)
  have hk : reynolds G S α u hu k = 0 := by
    dsimp only [k]
    rw [reynolds_add, reynolds_neg, reynolds_incl, add_neg_cancel]
  have hx : x = invIncl a + k := by
    dsimp only [k]
    rw [add_comm x (-(invIncl a)), ← add_assoc, add_neg_cancel, zero_add]
  refine ⟨a, k, hk, hx, ?_⟩
  intro a' k' hk' hx'
  have ha' : a' = a := by
    have h := congrArg (reynolds G S α u hu) hx'
    rw [reynolds_add, reynolds_incl, hk', add_zero] at h
    exact h.symm
  refine ⟨ha', ?_⟩
  subst ha'
  have hsum : invIncl a + k' = invIncl a + k := hx'.symm.trans hx
  calc k' = (-(invIncl a) + invIncl a) + k' := by rw [neg_add_cancel, zero_add]
    _ = -(invIncl a) + (invIncl a + k') := add_assoc _ _ _
    _ = -(invIncl a) + (invIncl a + k) := by rw [hsum]
    _ = (-(invIncl a) + invIncl a) + k := (add_assoc _ _ _).symm
    _ = k := by rw [neg_add_cancel, zero_add]

/-! ### Part 2: Integrality via Monic Orbit Polynomial -/

private def polyAdd {A : Type} [CommRing A] : List A → List A → List A
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: polyAdd p q

private def polyMulLin {A : Type} [CommRing A] (p : List A) (a : A) : List A :=
  polyAdd (0 :: p) (p.map (fun c => -(a * c)))

private theorem polyAdd_length_succ {A : Type} [CommRing A] (p q : List A)
    (hlen : p.length = q.length + 1) :
    (polyAdd p q).length = p.length := by
  induction p generalizing q with
  | nil => simp at hlen
  | cons a p ih =>
    cases q with
    | nil => rfl
    | cons b q =>
      dsimp only [polyAdd, List.length]
      have hlen' : p.length = q.length + 1 := Nat.succ.inj hlen
      rw [ih q hlen']

private theorem polyAdd_getLast_succ {A : Type} [CommRing A] (p q : List A)
    (hlen : p.length = q.length + 1) :
    (polyAdd p q).getLast? = p.getLast? := by
  induction p generalizing q with
  | nil => simp at hlen
  | cons a p ih =>
    cases q with
    | nil => rfl
    | cons b q =>
      dsimp only [polyAdd]
      have hlen' : p.length = q.length + 1 := Nat.succ.inj hlen
      have hne1 : polyAdd p q ≠ [] := by
        intro h
        have hl := polyAdd_length_succ p q hlen'
        rw [h, hlen'] at hl
        exact Nat.succ_ne_zero q.length hl.symm
      have hne2 : p ≠ [] := by
        intro h; rw [h] at hlen'; exact Nat.succ_ne_zero q.length hlen'.symm
      rw [List.getLast?_cons_of_ne_nil hne1, List.getLast?_cons_of_ne_nil hne2]
      exact ih q hlen'

private theorem polyMulLin_length {A : Type} [CommRing A] (p : List A) (a : A) :
    (polyMulLin p a).length = p.length + 1 := by
  dsimp only [polyMulLin]
  exact polyAdd_length_succ (0 :: p) (p.map (fun c => -(a * c)))
    (by simp [List.length_map])

private theorem polyMulLin_getLast {A : Type} [CommRing A] (p : List A) (a : A)
    (hp : p ≠ []) :
    (polyMulLin p a).getLast? = p.getLast? := by
  dsimp only [polyMulLin]
  rw [polyAdd_getLast_succ (0 :: p) (p.map (fun c => -(a * c))) (by simp [List.length_map])]
  exact List.getLast?_cons_of_ne_nil hp

private theorem polyEval_polyAdd {A : Type} [CommRing A] (p q : List A) (x : A) :
    polyEval (polyAdd p q) x = polyEval p x + polyEval q x := by
  induction p generalizing q with
  | nil => simp only [polyAdd, polyEval, zero_add]
  | cons a p ih =>
    cases q with
    | nil => simp only [polyAdd, polyEval, add_zero]
    | cons b q =>
      dsimp only [polyAdd, polyEval]
      rw [ih q, left_distrib, add_assoc, add_assoc]
      congr 1
      rw [← add_assoc, add_comm b (x * polyEval p x), add_assoc]

private theorem polyEval_map_scale {A : Type} [CommRing A] (p : List A) (c x : A) :
    polyEval (p.map (fun t => c * t)) x = c * polyEval p x := by
  induction p with
  | nil => simp only [List.map_nil, polyEval, mul_zero]
  | cons a p ih =>
    simp only [List.map_cons, polyEval]
    rw [ih, left_distrib]
    congr 1
    rw [← mul_assoc, mul_comm x c, mul_assoc]

private theorem polyEval_polyMulLin {A : Type} [CommRing A] (p : List A) (a x : A) :
    polyEval (polyMulLin p a) x = (x + -a) * polyEval p x := by
  dsimp only [polyMulLin]
  rw [polyEval_polyAdd]
  have h1 : polyEval (0 :: p) x = x * polyEval p x := by
    dsimp only [polyEval]; exact zero_add _
  have h2 : p.map (fun c => -(a * c)) = p.map (fun c => (-a) * c) := by
    apply List.map_congr_left
    intro c _
    exact (neg_mul a c).symm
  rw [h1, h2, polyEval_map_scale, right_distrib]

private theorem polyAdd_map {A B : Type} [CommRing A] [CommRing B]
    (φ : A → B) (hadd : ∀ x y, φ (x + y) = φ x + φ y) (p q : List A) :
    (polyAdd p q).map φ = polyAdd (p.map φ) (q.map φ) := by
  induction p generalizing q with
  | nil => rfl
  | cons a p ih =>
    cases q with
    | nil => rfl
    | cons b q =>
      simp only [polyAdd, List.map_cons]
      rw [hadd, ih q]

private theorem polyMulLin_map (g : Fin m) (p : List S) (a : S) :
    (polyMulLin p a).map (α.act g) = polyMulLin (p.map (α.act g)) (α.act g a) := by
  simp only [polyMulLin, polyAdd_map (α.act g) (α.act_add g), List.map_cons, α.act_zero g, List.map_map]
  congr 1
  apply List.map_congr_left
  intro c _
  dsimp only [Function.comp_apply]
  rw [act_neg G S α g, α.act_mul_ring]

private theorem getD_polyAdd {A : Type} [CommRing A] (p q : List A) (k : Nat) :
    (polyAdd p q).getD k 0 = p.getD k 0 + q.getD k 0 := by
  induction p generalizing q k with
  | nil => simp only [polyAdd, List.getD_nil, zero_add]
  | cons a p ih =>
    cases q with
    | nil => simp only [polyAdd, List.getD_nil, add_zero]
    | cons b q =>
      cases k with
      | zero => rfl
      | succ k' => exact ih q k'

private theorem getD_map_neg_mul {A : Type} [CommRing A] (p : List A) (a : A) (k : Nat) :
    (p.map (fun c => -(a * c))).getD k 0 = -(a * p.getD k 0) := by
  induction p generalizing k with
  | nil => simp only [List.map_nil, List.getD_nil, mul_zero, neg_zero]
  | cons c p ih =>
    cases k with
    | zero => rfl
    | succ k' => exact ih k'

private theorem getD_polyMulLin {A : Type} [CommRing A] (p : List A) (a : A) (k : Nat) :
    (polyMulLin p a).getD k 0 =
      (match k with | 0 => 0 | k' + 1 => p.getD k' 0) + -(a * p.getD k 0) := by
  dsimp only [polyMulLin]
  rw [getD_polyAdd, getD_map_neg_mul]
  cases k <;> rfl

private theorem list_eq_of_length_getD {A : Type} [CommRing A] (l1 l2 : List A)
    (hlen : l1.length = l2.length) (hget : ∀ k : Nat, l1.getD k 0 = l2.getD k 0) :
    l1 = l2 := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons a t1 ih =>
    cases l2 with
    | nil => simp at hlen
    | cons b t2 =>
      have hab : a = b := hget 0
      subst hab
      congr 1
      exact ih t2 (Nat.succ.inj hlen) (fun k => hget (k + 1))

private theorem polyMulLin_comm {A : Type} [CommRing A] (p : List A) (a b : A) :
    polyMulLin (polyMulLin p a) b = polyMulLin (polyMulLin p b) a := by
  apply list_eq_of_length_getD
  · rw [polyMulLin_length, polyMulLin_length, polyMulLin_length, polyMulLin_length]
  · intro k
    rw [getD_polyMulLin, getD_polyMulLin]
    have hneg_add : ∀ x y : A, -(x + y) = -x + -y := ring_neg_add
    have hmul_neg : ∀ x y : A, x * (-y) = -(x * y) := mul_neg
    have hneg_neg : ∀ x : A, -(-x) = x := neg_neg
    cases k with
    | zero =>
      dsimp only []
      rw [getD_polyMulLin, getD_polyMulLin]
      dsimp only []
      rw [zero_add, zero_add, zero_add, zero_add]
      rw [hmul_neg, hmul_neg, hneg_neg, hneg_neg, ← mul_assoc, ← mul_assoc, mul_comm b a]
    | succ k' =>
      dsimp only []
      rw [getD_polyMulLin, getD_polyMulLin]
      dsimp only []
      rw [getD_polyMulLin, getD_polyMulLin]
      dsimp only []
      let u : A := match k' with | 0 => 0 | j + 1 => p.getD j 0
      let v : A := p.getD k' 0
      let w : A := p.getD (k' + 1) 0
      change (u + -(a * v)) + -(b * (v + -(a * w))) = (u + -(b * v)) + -(a * (v + -(b * w)))
      rw [left_distrib, left_distrib, hmul_neg, hmul_neg, hneg_add, hneg_add, hneg_neg, hneg_neg]
      rw [← mul_assoc b a w, ← mul_assoc a b w, mul_comm b a]
      rw [add_assoc, add_assoc]
      congr 1
      rw [← add_assoc (-(a * v)), add_comm (-(a * v)) (-(b * v)), add_assoc]

private def polyProdLin {A : Type} [CommRing A] (as : List A) : List A :=
  as.foldl polyMulLin [1]

private theorem polyProdLin_foldl_step {A : Type} [CommRing A] (as : List A) (p : List A) (a : A) :
    as.foldl polyMulLin (polyMulLin p a) = polyMulLin (as.foldl polyMulLin p) a := by
  induction as generalizing p with
  | nil => rfl
  | cons b bs ih =>
    dsimp only [List.foldl]
    rw [polyMulLin_comm p a b]
    exact ih (polyMulLin p b)

private theorem polyProdLin_cons {A : Type} [CommRing A] (a : A) (as : List A) :
    polyProdLin (a :: as) = polyMulLin (polyProdLin as) a := by
  dsimp only [polyProdLin, List.foldl]
  exact polyProdLin_foldl_step as [1] a

private theorem polyProdLin_length {A : Type} [CommRing A] (as : List A) :
    (polyProdLin as).length = as.length + 1 := by
  induction as with
  | nil => rfl
  | cons a bs ih =>
    rw [polyProdLin_cons, polyMulLin_length, ih]
    rfl

private theorem polyProdLin_getLast {A : Type} [CommRing A] (as : List A) :
    (polyProdLin as).getLast? = some 1 := by
  induction as with
  | nil => rfl
  | cons a bs ih =>
    rw [polyProdLin_cons]
    have hne : polyProdLin bs ≠ [] := by
      intro h
      have hl := polyProdLin_length bs
      rw [h] at hl
      exact Nat.succ_ne_zero bs.length hl.symm
    rw [polyMulLin_getLast _ _ hne, ih]

private theorem polyProdLin_eval_mem {A : Type} [CommRing A] (as : List A) (x : A)
    (hmem : x ∈ as) :
    polyEval (polyProdLin as) x = 0 := by
  induction as with
  | nil => cases hmem
  | cons a bs ih =>
    rw [polyProdLin_cons, polyEval_polyMulLin]
    cases hmem with
    | head => rw [add_neg_cancel, zero_mul]
    | tail _ h => rw [ih h, mul_zero]

private theorem polyProdLin_map (g : Fin m) (as : List S) :
    (polyProdLin as).map (α.act g) = polyProdLin (as.map (α.act g)) := by
  induction as with
  | nil =>
    simp only [polyProdLin, List.foldl, List.map_cons, List.map_nil, α.act_one_ring g]
  | cons a bs ih =>
    rw [List.map_cons, polyProdLin_cons, polyProdLin_cons, polyMulLin_map, ih]

private def listRemoveAt {α : Type} : (n : Nat) → (Fin (n + 1) → α) → Fin (n + 1) → (Fin n → α)
  | _, f, k, j =>
    if j.val < k.val then f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
    else f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩

private theorem polyProdLin_ofFn_remove {A : Type} [CommRing A] :
    ∀ (n : Nat) (f : Fin (n + 1) → A) (k : Fin (n + 1)),
      polyProdLin (List.ofFn f) =
      polyMulLin (polyProdLin (List.ofFn (listRemoveAt n f k))) (f k) := by
  intro n
  induction n with
  | zero =>
    intro f k
    have hk : k = ⟨0, Nat.lt_succ_self 0⟩ := Fin.ext (Nat.lt_one_iff.mp k.isLt)
    subst hk
    rw [List.ofFn_succ, List.ofFn_zero, List.ofFn_zero, polyProdLin_cons]
    rfl
  | succ m ih =>
    intro f k
    rw [List.ofFn_succ, polyProdLin_cons]
    cases hk0 : k.val with
    | zero =>
      have hk : k = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hk0
      subst hk
      have hf0 : f 0 = f ⟨0, Nat.zero_lt_succ _⟩ := rfl
      rw [hf0]
      apply congrArg (fun p => polyMulLin (polyProdLin (List.ofFn p)) (f ⟨0, Nat.zero_lt_succ _⟩))
      funext j
      dsimp only [listRemoveAt]
      have hnot : ¬ j.val < 0 := Nat.not_lt_zero j.val
      rw [if_neg hnot]; rfl
    | succ k' =>
      have hk'lt : k' < m + 1 := by have h := k.isLt; omega
      let kPrev : Fin (m + 1) := ⟨k', hk'lt⟩
      let fTail : Fin (m + 1) → A := fun i => f i.succ
      have hfk : f k = fTail kPrev := by
        dsimp only [fTail, kPrev]
        congr 1
        exact Fin.ext hk0
      rw [ih fTail kPrev, polyMulLin_comm, ← hfk]
      congr 1
      have hrem : List.ofFn (listRemoveAt (m + 1) f k) =
          f 0 :: List.ofFn (listRemoveAt m fTail kPrev) := by
        rw [List.ofFn_succ]
        congr 1
        · dsimp only [listRemoveAt]
          have h0lt : (0 : Fin (m + 1)).val < k.val := by rw [hk0]; exact Nat.zero_lt_succ k'
          rw [if_pos h0lt]; rfl
        · apply congrArg List.ofFn
          funext j
          dsimp only [listRemoveAt, fTail, kPrev, Fin.val_succ]
          by_cases hj : j.val < k'
          · have hj' : j.val + 1 < k.val := by rw [hk0]; exact Nat.succ_lt_succ hj
            rw [if_pos hj', if_pos hj]; rfl
          · have hj' : ¬ j.val + 1 < k.val := by rw [hk0]; intro h; exact hj (Nat.lt_of_succ_lt_succ h)
            rw [if_neg hj', if_neg hj]; rfl
      rw [hrem, polyProdLin_cons]

private theorem polyProdLin_ofFn_bij {A : Type} [CommRing A] :
    ∀ (n : Nat) (f : Fin n → A) (σ τ : Fin n → Fin n),
      (∀ i, σ (τ i) = i) → (∀ i, τ (σ i) = i) →
      polyProdLin (List.ofFn (fun i => f (σ i))) = polyProdLin (List.ofFn f) := by
  intro n
  induction n with
  | zero =>
    intro f σ τ _ _
    rfl
  | succ k ih =>
    intro f σ τ hστ hτσ
    let last : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
    let pos : Fin (k + 1) := τ last
    have hσpos : σ pos = last := hστ last
    rw [polyProdLin_ofFn_remove k (fun i => f (σ i)) pos]
    rw [polyProdLin_ofFn_remove k f last]
    rw [hσpos]
    congr 1
    -- Construct induced bijection σ', τ' on Fin k
    have hne_last : ∀ j : Fin k,
        (if h : j.val < pos.val then σ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
         else σ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩).val < k := by
      intro j
      by_cases h : j.val < pos.val
      · rw [dif_pos h]
        have hne : (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (k + 1)) ≠ pos := by
          intro heq; exact Nat.ne_of_lt h (congrArg Fin.val heq)
        have hσne : σ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ ≠ last := by
          intro heq; apply hne
          have h1 := congrArg τ heq
          rw [hτσ] at h1; exact h1
        exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (σ _).isLt)
          (fun hv => hσne (Fin.ext hv))
      · rw [dif_neg h]
        have hne : (⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ : Fin (k + 1)) ≠ pos := by
          intro heq
          have hge : pos.val ≤ j.val := Nat.not_lt.mp h
          have hval : j.val + 1 = pos.val := congrArg Fin.val heq
          exact Nat.not_lt_of_ge hge (hval ▸ Nat.lt_succ_self j.val)
        have hσne : σ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ ≠ last := by
          intro heq; apply hne
          have h1 := congrArg τ heq
          rw [hτσ] at h1; exact h1
        exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (σ _).isLt)
          (fun hv => hσne (Fin.ext hv))
    let σ' : Fin k → Fin k := fun j =>
      ⟨(if h : j.val < pos.val then σ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
        else σ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩).val, hne_last j⟩
    have hτ_ne : ∀ j : Fin k, τ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ ≠ pos := by
      intro j heq
      have h1 := congrArg σ heq
      rw [hστ, hσpos] at h1
      exact Nat.ne_of_lt j.isLt (congrArg Fin.val h1)
    have hτ'_lt : ∀ j : Fin k,
        (if (τ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val < pos.val
         then (τ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val
         else (τ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val - 1) < k := by
      intro j
      by_cases h : (τ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val < pos.val
      · rw [if_pos h]
        exact Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ pos.isLt)
      · rw [if_neg h]
        have hgt : pos.val < (τ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val :=
          Nat.lt_of_le_of_ne (Nat.not_lt.mp h) (fun hv => hτ_ne j (Fin.ext hv.symm))
        have hlt_k : (τ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val < k + 1 :=
          (τ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).isLt
        omega
    let τ' : Fin k → Fin k := fun j =>
      ⟨if (τ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val < pos.val
       then (τ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val
       else (τ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val - 1, hτ'_lt j⟩
    have hσ'τ' : ∀ j : Fin k, σ' (τ' j) = j := by
      intro j
      apply Fin.ext
      by_cases h : (τ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val < pos.val
      · have hτv : (τ' j).val = (τ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val := by
          dsimp only [τ']; exact if_pos h
        have hlt' : (τ' j).val < pos.val := hτv ▸ h
        have hσv : (σ' (τ' j)).val = (σ ⟨(τ' j).val, Nat.lt_succ_of_lt (τ' j).isLt⟩).val := by
          dsimp only [σ']; rw [dif_pos hlt']
        rw [hσv]
        have heq : (⟨(τ' j).val, Nat.lt_succ_of_lt (τ' j).isLt⟩ : Fin (k + 1)) =
            τ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ := Fin.ext hτv
        rw [heq, hστ]
      · have hgt : pos.val < (τ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val :=
          Nat.lt_of_le_of_ne (Nat.not_lt.mp h) (fun hv => hτ_ne j (Fin.ext hv.symm))
        have hτv : (τ' j).val = (τ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val - 1 := by
          dsimp only [τ']; exact if_neg h
        have hnot' : ¬ (τ' j).val < pos.val := by omega
        have hσv : (σ' (τ' j)).val = (σ ⟨(τ' j).val + 1, Nat.succ_lt_succ (τ' j).isLt⟩).val := by
          dsimp only [σ']; rw [dif_neg hnot']
        rw [hσv]
        have heq : (⟨(τ' j).val + 1, Nat.succ_lt_succ (τ' j).isLt⟩ : Fin (k + 1)) =
            τ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ := Fin.ext (by dsimp only []; rw [hτv]; omega)
        rw [heq, hστ]
    have hτ'σ' : ∀ j : Fin k, τ' (σ' j) = j := by
      intro j
      apply Fin.ext
      by_cases h : j.val < pos.val
      · have hσv : (σ' j).val = (σ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val := by
          dsimp only [σ']; exact congrArg Fin.val (dif_pos h)
        have heq : (⟨(σ' j).val, Nat.lt_succ_of_lt (σ' j).isLt⟩ : Fin (k + 1)) =
            σ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ := Fin.ext hσv
        dsimp only [τ']
        rw [heq, hτσ, if_pos h]
      · have hσv : (σ' j).val = (σ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩).val := by
          dsimp only [σ']; exact congrArg Fin.val (dif_neg h)
        have heq : (⟨(σ' j).val, Nat.lt_succ_of_lt (σ' j).isLt⟩ : Fin (k + 1)) =
            σ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ := Fin.ext hσv
        dsimp only [τ']
        rw [heq, hτσ]
        have hnot : ¬ j.val + 1 < pos.val := by omega
        rw [if_neg hnot]
        exact Nat.add_sub_cancel j.val 1
    let f' : Fin k → A := listRemoveAt k f last
    have hlhs : listRemoveAt k (fun i => f (σ i)) pos = fun j => f' (σ' j) := by
      funext j
      dsimp only [listRemoveAt, f']
      have hjlt : (σ' j).val < last.val := hne_last j
      rw [if_pos hjlt]
      by_cases h : j.val < pos.val
      · rw [if_pos h]
        congr 1; apply Fin.ext; dsimp only [σ']; rw [dif_pos h]
      · rw [if_neg h]
        congr 1; apply Fin.ext; dsimp only [σ']; rw [dif_neg h]
    rw [hlhs]
    exact ih f' σ' τ' hσ'τ' hτ'σ'

private def liftInvList : ∀ (l : List S), (∀ g : Fin m, l.map (α.act g) = l) →
    { q : List (InvSubring G S α) // q.map invIncl = l }
  | [], _ => ⟨[], rfl⟩
  | x :: xs, h =>
    have hx : ∀ g : Fin m, α.act g x = x := fun g =>
      List.cons.inj (h g) |>.1
    have hxs : ∀ g : Fin m, xs.map (α.act g) = xs := fun g =>
      List.cons.inj (h g) |>.2
    let ⟨qs, hqs⟩ := liftInvList xs hxs
    ⟨⟨x, hx⟩ :: qs, by change invIncl ⟨x, hx⟩ :: qs.map invIncl = x :: xs; dsimp only [invIncl]; rw [hqs]⟩

private theorem integral_over_invSubring (x : S) :
    ∃ q : List (InvSubring G S α),
      IsMonicPoly q m ∧ polyEval (q.map invIncl) x = 0 := by
  let f : Fin m → S := fun h => α.act h x
  let p : List S := polyProdLin (List.ofFn f)
  have hinv : ∀ g : Fin m, p.map (α.act g) = p := by
    intro g
    dsimp only [p]
    rw [polyProdLin_map G S α g, List.map_ofFn]
    have hcomp : α.act g ∘ f = fun h => f (G.mul g h) := by
      funext h; exact (α.act_mul g h x).symm
    rw [hcomp]
    exact polyProdLin_ofFn_bij m f (fun h => G.mul g h) (fun h => G.mul (G.inv g) h)
      (fun h => by rw [← G.mul_assoc, G.mul_inv_cancel, G.one_mul])
      (fun h => by rw [← G.mul_assoc, G.inv_mul_cancel, G.one_mul])
  let ⟨q, hq⟩ := liftInvList G S α p hinv
  refine ⟨q, ⟨?_, ?_⟩, ?_⟩
  · have hl : q.length = p.length := by
      rw [← List.length_map (f := invIncl), hq]
    rw [hl]
    dsimp only [p]
    rw [polyProdLin_length, List.length_ofFn]
  · have hlast : (q.map invIncl).getLast? = some 1 := by
      rw [hq]; exact polyProdLin_getLast _
    rw [List.getLast?_map] at hlast
    cases hql : q.getLast? with
    | none => rw [hql] at hlast; cases hlast
    | some a =>
      rw [hql] at hlast
      have hval : a.val = 1 := Option.some.inj hlast
      exact congrArg some (Subtype.ext hval)
  · rw [hq]
    apply polyProdLin_eval_mem
    have hmem : f G.one ∈ List.ofFn f := List.mem_ofFn.mpr ⟨G.one, rfl⟩
    have hone : f G.one = x := α.act_one x
    rw [hone] at hmem
    exact hmem

end ReynoldsAndIntegrality

section IdealAndRegularSeq

variable {m : Nat} (G : FinGroup m) (S : Type) [CommRing S] (α : RingAction G S)

private theorem listDot_map_hom {A B : Type} [CommRing A] [CommRing B]
    (φ : A → B) (h0 : φ 0 = 0) (hadd : ∀ x y, φ (x + y) = φ x + φ y)
    (hmul : ∀ x y, φ (x * y) = φ x * φ y) (cs xs : List A) :
    φ (listDot cs xs) = listDot (cs.map φ) (xs.map φ) := by
  induction cs generalizing xs with
  | nil => exact h0
  | cons c cs ih =>
    cases xs with
    | nil => exact h0
    | cons x xs =>
      simp only [listDot, List.map_cons]
      rw [hadd, hmul, ih xs]

private theorem reynolds_listDot (u : S) (hu : (m : S) * u = 1)
    (cs : List S) (xs : List (InvSubring G S α)) :
    reynolds G S α u hu (listDot cs (xs.map invIncl)) =
    listDot (cs.map (reynolds G S α u hu)) xs := by
  induction cs generalizing xs with
  | nil =>
    dsimp only [listDot, List.map_nil]
    exact reynolds_zero G S α u hu
  | cons c cs ih =>
    cases xs with
    | nil =>
      simp only [List.map_nil, listDot]
      exact reynolds_zero G S α u hu
    | cons x xs =>
      simp only [List.map_cons, listDot]
      rw [reynolds_add, mul_comm c (invIncl x), reynolds_smul, mul_comm x, ih xs]

private theorem ideal_contraction (u : S) (hu : (m : S) * u = 1)
    (xs : List (InvSubring G S α)) (a : InvSubring G S α) :
    InIdeal (xs.map invIncl) (invIncl a) ↔ InIdeal xs a := by
  constructor
  · rintro ⟨cs, hlen, hdot⟩
    refine ⟨cs.map (reynolds G S α u hu), ?_, ?_⟩
    · rw [List.length_map, hlen, List.length_map]
    · have h := congrArg (reynolds G S α u hu) hdot
      rw [reynolds_incl, reynolds_listDot] at h
      exact h
  · rintro ⟨cs, hlen, hdot⟩
    refine ⟨cs.map invIncl, ?_, ?_⟩
    · rw [List.length_map, List.length_map, hlen]
    · rw [hdot]
      exact listDot_map_hom invIncl rfl (fun _ _ => rfl) (fun _ _ => rfl) cs xs

private theorem regularSeq_descent (u : S) (hu : (m : S) * u = 1)
    (xs : List (InvSubring G S α))
    (hreg : IsRegularSeq (xs.map invIncl)) :
    IsRegularSeq xs := by
  refine ⟨?_, ?_⟩
  · intro h1
    apply hreg.1
    exact (ideal_contraction G S α u hu xs 1).mpr h1
  · intro i r hr
    have htake : (xs.map invIncl).take i.val = (xs.take i.val).map invIncl :=
      (List.map_take).symm
    have hget : (xs.map invIncl).get ⟨i.val, by rw [List.length_map]; exact i.isLt⟩ =
        invIncl (xs.get i) := by
      exact list_get_map invIncl xs i
    have hrS : InIdeal ((xs.map invIncl).take i.val)
        ((xs.map invIncl).get ⟨i.val, by rw [List.length_map]; exact i.isLt⟩ * invIncl r) := by
      rw [htake, hget]
      exact (ideal_contraction G S α u hu (xs.take i.val) (xs.get i * r)).mpr hr
    have hresS := hreg.2 ⟨i.val, by rw [List.length_map]; exact i.isLt⟩ (invIncl r) hrS
    rw [htake] at hresS
    exact (ideal_contraction G S α u hu (xs.take i.val) r).mp hresS

end IdealAndRegularSeq

section KoszulComplex

private theorem negOnePow_succ {B : Type} [CommRing B] (k : Nat) :
    negOnePow (B := B) (k + 1) = -(negOnePow (B := B) k) := by
  dsimp only [negOnePow]
  by_cases h : k % 2 = 0
  · have h1 : (k + 1) % 2 ≠ 0 := by omega
    rw [if_pos h, if_neg h1]
  · have h1 : (k + 1) % 2 = 0 := by omega
    rw [if_neg h, if_pos h1, neg_neg]

private theorem negOnePow_add {B : Type} [CommRing B] (a b : Nat) :
    negOnePow (B := B) (a + b) = negOnePow a * negOnePow b := by
  induction b with
  | zero =>
    dsimp only [negOnePow]
    rw [Nat.add_zero, if_pos rfl, mul_one]
  | succ k ih =>
    rw [← Nat.add_assoc, negOnePow_succ, negOnePow_succ, ih, mul_neg]

private theorem bitInsert_comm {d : Nat} (s : Fin d → Bool) (i j : Fin d) :
    bitInsert (bitInsert s i) j = bitInsert (bitInsert s j) i := by
  funext k
  dsimp only [bitInsert]
  by_cases hkj : k = j
  · subst hkj
    by_cases hki : k = i
    · subst hki; simp
    · simp [hki]
  · by_cases hki : k = i
    · subst hki; simp [hkj]
    · simp [hkj, hki]

private theorem bitInsert_self {d : Nat} (s : Fin d → Bool) (i : Fin d) :
    bitInsert s i i = true := by
  dsimp only [bitInsert]; rw [if_pos rfl]

private theorem countBelowAux_bitInsert {d : Nat} (s : Fin d → Bool) (i : Fin d)
    (hsi : s i = false) :
    ∀ (k : Nat) (hk : k ≤ d),
      countBelowAux k hk (bitInsert s i) =
      countBelowAux k hk s + (if i.val < k then 1 else 0) := by
  intro k
  induction k with
  | zero =>
    intro _
    dsimp only [countBelowAux]
    rw [if_neg (Nat.not_lt_zero _), Nat.add_zero]
  | succ k' ih =>
    intro hk
    dsimp only [countBelowAux]
    rw [ih (Nat.le_of_succ_le hk)]
    by_cases hik : i.val = k'
    · have hi : (⟨k', hk⟩ : Fin d) = i := Fin.ext hik.symm
      rw [hi, bitInsert_self, hsi]
      have hnot : ¬ i.val < k' := by omega
      have hlt : i.val < k' + 1 := by omega
      rw [if_neg hnot, if_pos hlt]
      simp
    · have hne : (⟨k', hk⟩ : Fin d) ≠ i := fun h => hik (congrArg Fin.val h).symm
      have hbi : bitInsert s i ⟨k', hk⟩ = s ⟨k', hk⟩ := by
        dsimp only [bitInsert]; exact if_neg hne
      rw [hbi]
      by_cases hlt : i.val < k'
      · have hlt' : i.val < k' + 1 := Nat.lt_succ_of_lt hlt
        rw [if_pos hlt, if_pos hlt']
        omega
      · have hnot' : ¬ i.val < k' + 1 := by omega
        rw [if_neg hlt, if_neg hnot']; omega

private theorem countBelow_bitInsert {d : Nat} (s : Fin d → Bool) (i j : Fin d)
    (hsi : s i = false) :
    countBelow (bitInsert s i) j = countBelow s j + (if i.val < j.val then 1 else 0) :=
  countBelowAux_bitInsert s i hsi j.val (Nat.le_of_lt j.isLt)

private theorem koszulDiff_sq_zero {A B : Type} [CommRing B] {d : Nat}
    (f : Fin d → A) (φ : A → B) (c : (Fin d → Bool) → B) (s : Fin d → Bool) :
    koszulDiff f φ (koszulDiff f φ c) s = 0 := by
  dsimp only [koszulDiff]
  let term : Fin d → Fin d → B := fun i j =>
    if s i then 0
    else if bitInsert s i j then 0
    else (negOnePow (countBelow s i) * φ (f i)) *
         (negOnePow (countBelow (bitInsert s i) j) * φ (f j) * c (bitInsert (bitInsert s i) j))
  have hrewrite :
      finSum d (fun i =>
        if s i then 0
        else negOnePow (countBelow s i) * φ (f i) *
          finSum d (fun j =>
            if bitInsert s i j then 0
            else negOnePow (countBelow (bitInsert s i) j) * φ (f j) *
              c (bitInsert (bitInsert s i) j))) =
      finSum d (fun i => finSum d (fun j => term i j)) := by
    apply finSum_congr; intro i
    by_cases hsi : s i = true
    · rw [if_pos hsi]
      have hz : finSum d (fun j => term i j) = 0 := by
        rw [finSum_congr _ (fun _ => (0 : B)), finSum_zero]
        intro j; dsimp only [term]; rw [if_pos hsi]
      exact hz.symm
    · rw [if_neg hsi, ← finSum_mul_left]
      apply finSum_congr; intro j
      dsimp only [term]
      rw [if_neg hsi]
      by_cases hbij : bitInsert s i j = true
      · rw [if_pos hbij, if_pos hbij, mul_zero]
      · rw [if_neg hbij, if_neg hbij]
  rw [hrewrite]
  apply finSum_anti_symm
  · intro i
    dsimp only [term]
    by_cases hsi : s i = true
    · rw [if_pos hsi]
    · rw [if_neg hsi, bitInsert_self, if_pos rfl]
  · intro i j hij
    dsimp only [term]
    by_cases hsi : s i = true
    · rw [if_pos hsi, zero_add]
      by_cases hsj : s j = true
      · rw [if_pos hsj]
      · rw [if_neg hsj]
        have hji : bitInsert s j i = true := by
          dsimp only [bitInsert]; rw [if_neg hij, hsi]
        rw [if_pos hji]
    · by_cases hsj : s j = true
      · rw [if_neg hsi, if_pos hsj, add_zero]
        have hij' : bitInsert s i j = true := by
          dsimp only [bitInsert]; rw [if_neg (Ne.symm hij), hsj]
        rw [if_pos hij']
      · have hsif : s i = false := Bool.eq_false_iff.mpr hsi
        have hsjf : s j = false := Bool.eq_false_iff.mpr hsj
        have hbij : bitInsert s i j = false := by
          dsimp only [bitInsert]; rw [if_neg (Ne.symm hij), hsjf]
        have hbji : bitInsert s j i = false := by
          dsimp only [bitInsert]; rw [if_neg hij, hsif]
        rw [if_neg hsi, if_neg hsj, hbij, hbji]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [countBelow_bitInsert s i j hsif, countBelow_bitInsert s j i hsjf]
        rw [bitInsert_comm s j i]
        let P : B := φ (f i) * φ (f j) * c (bitInsert (bitInsert s i) j)
        have hrearr : ∀ (a1 a2 b1 b2 e : B), (a1 * b1) * (a2 * b2 * e) = (a1 * a2) * (b1 * b2 * e) := by
          intro a1 a2 b1 b2 e
          calc (a1 * b1) * (a2 * b2 * e)
              = a1 * (b1 * (a2 * (b2 * e))) := by rw [mul_assoc, mul_assoc a2]
            _ = a1 * (a2 * (b1 * (b2 * e))) := by rw [← mul_assoc b1 a2, mul_comm b1 a2, mul_assoc a2 b1]
            _ = (a1 * a2) * (b1 * b2 * e) := by rw [← mul_assoc a1 a2, ← mul_assoc b1 b2]
        have h1 : (negOnePow (countBelow s i) * φ (f i)) *
            (negOnePow (countBelow s j + if i.val < j.val then 1 else 0) * φ (f j) *
              c (bitInsert (bitInsert s i) j)) =
            negOnePow (countBelow s i + countBelow s j + if i.val < j.val then 1 else 0) * P := by
          dsimp only [P]
          rw [hrearr, ← negOnePow_add, ← Nat.add_assoc]
        have h2 : (negOnePow (countBelow s j) * φ (f j)) *
            (negOnePow (countBelow s i + if j.val < i.val then 1 else 0) * φ (f i) *
              c (bitInsert (bitInsert s i) j)) =
            negOnePow (countBelow s i + countBelow s j + if j.val < i.val then 1 else 0) * P := by
          dsimp only [P]
          rw [hrearr, ← negOnePow_add, ← Nat.add_assoc, Nat.add_comm (countBelow s j) (countBelow s i),
              mul_comm (φ (f j)) (φ (f i))]
        rw [h1, h2, ← right_distrib]
        have hsign :
            negOnePow (B := B) (countBelow s i + countBelow s j + if i.val < j.val then 1 else 0) +
            negOnePow (B := B) (countBelow s i + countBelow s j + if j.val < i.val then 1 else 0) = 0 := by
          by_cases hlt : i.val < j.val
          · have hnot : ¬ j.val < i.val := Nat.not_lt_of_gt hlt
            rw [if_pos hlt, if_neg hnot]; simp only [Nat.add_zero, negOnePow_succ, neg_add_cancel]
          · have hgt : j.val < i.val :=
              Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt) (fun hv => hij (Fin.ext hv.symm))
            rw [if_neg hlt, if_pos hgt]; simp only [Nat.add_zero, negOnePow_succ, add_neg_cancel]
        rw [hsign, zero_mul]

private theorem negOnePow_invIncl {m : Nat} {G : FinGroup m} {S : Type} [CommRing S]
    {α : RingAction G S} (k : Nat) :
    invIncl (G := G) (α := α) (negOnePow k) = negOnePow k := by
  dsimp only [negOnePow]
  split <;> rfl

private theorem koszulDiff_invIncl {m : Nat} {G : FinGroup m} {S : Type} [CommRing S]
    {α : RingAction G S} {d : Nat} (f : Fin d → InvSubring G S α)
    (c : (Fin d → Bool) → InvSubring G S α) (s : Fin d → Bool) :
    invIncl (koszulDiff f id c s) = koszulDiff f invIncl (fun t => invIncl (c t)) s := by
  dsimp only [koszulDiff]
  rw [finSum_map invIncl rfl (fun _ _ => rfl)]
  apply finSum_congr; intro i
  by_cases hsi : s i = true
  · rw [if_pos hsi, if_pos hsi]; rfl
  · rw [if_neg hsi, if_neg hsi]
    change invIncl (negOnePow (countBelow s i)) * invIncl (f i) * invIncl (c (bitInsert s i)) = _
    rw [negOnePow_invIncl]

private theorem koszulDiff_reynolds {m : Nat} (G : FinGroup m) (S : Type) [CommRing S]
    (α : RingAction G S) (u : S) (hu : (m : S) * u = 1) {d : Nat}
    (f : Fin d → InvSubring G S α) (b : (Fin d → Bool) → S) (s : Fin d → Bool) :
    reynolds G S α u hu (koszulDiff f invIncl b s) =
    koszulDiff f id (fun t => reynolds G S α u hu (b t)) s := by
  dsimp only [koszulDiff]
  rw [finSum_map (reynolds G S α u hu) (reynolds_zero G S α u hu) (reynolds_add G S α u hu)]
  apply finSum_congr; intro i
  by_cases hsi : s i = true
  · rw [if_pos hsi, if_pos hsi]
    exact reynolds_zero G S α u hu
  · rw [if_neg hsi, if_neg hsi]
    have hcoeff : negOnePow (countBelow s i) * invIncl (f i) =
        invIncl (negOnePow (countBelow s i) * f i) := by
      change negOnePow (countBelow s i) * invIncl (f i) =
        invIncl (negOnePow (countBelow s i)) * invIncl (f i)
      rw [negOnePow_invIncl]
    rw [hcoeff, reynolds_smul]
    rfl

private theorem koszulExact_descent {m : Nat} (G : FinGroup m) (S : Type) [CommRing S]
    (α : RingAction G S) (u : S) (hu : (m : S) * u = 1) {d q : Nat}
    (f : Fin d → InvSubring G S α)
    (hex : IsKoszulExactAt f invIncl q) :
    IsKoszulExactAt f id q := by
  intro c hchain hcyc
  have hchainS : IsKoszulChain q (fun t => invIncl (c t)) := by
    intro s hs
    dsimp only []
    rw [hchain s hs]; rfl
  have hcycS : ∀ s, koszulDiff f invIncl (fun t => invIncl (c t)) s = 0 := by
    intro s
    rw [← koszulDiff_invIncl, hcyc s]; rfl
  rcases hex (fun t => invIncl (c t)) hchainS hcycS with ⟨b, hbchain, hbdiff⟩
  refine ⟨fun t => reynolds G S α u hu (b t), ?_, ?_⟩
  · intro s hs
    dsimp only []
    rw [hbchain s hs]
    exact reynolds_zero G S α u hu
  · intro s
    rw [← koszulDiff_reynolds G S α u hu, hbdiff s, reynolds_incl]

end KoszulComplex

section HironakaCriterion

variable {m : Nat} (G : FinGroup m) (S : Type) [CommRing S] (α : RingAction G S)

private theorem coord_add {P : Type} [CommRing P] (jS : RingHomMap P S) (r : Nat)
    (B : FreeModuleBasis jS r) (x y : S) (k : Fin r) :
    B.coord (x + y) k = B.coord x k + B.coord y k := by
  have hdiff : finSum r (fun i => jS.toFun (B.coord (x + y) i + -(B.coord x i + B.coord y i)) * B.basis i) = 0 := by
    have hneg : ∀ p : P, jS.toFun (-p) = -(jS.toFun p) := by
      intro p
      have h := jS.map_add (-p) p
      rw [neg_add_cancel, jS.map_zero] at h
      exact eq_neg_of_add_eq_zero_left h.symm
    have hlin : finSum r (fun i => jS.toFun (B.coord (x + y) i + -(B.coord x i + B.coord y i)) * B.basis i) =
        finSum r (fun i => jS.toFun (B.coord (x + y) i) * B.basis i) +
        -(finSum r (fun i => jS.toFun (B.coord x i) * B.basis i) +
          finSum r (fun i => jS.toFun (B.coord y i) * B.basis i)) := by
      have hstep : ∀ i : Fin r,
          jS.toFun (B.coord (x + y) i + -(B.coord x i + B.coord y i)) * B.basis i =
          jS.toFun (B.coord (x + y) i) * B.basis i +
          (-(jS.toFun (B.coord x i) * B.basis i) + -(jS.toFun (B.coord y i) * B.basis i)) := by
        intro i
        rw [jS.map_add, hneg, jS.map_add, ring_neg_add, right_distrib, right_distrib, neg_mul, neg_mul]
      rw [finSum_congr _ _ hstep, finSum_add, finSum_add]
      have hneg_sum : ∀ f : Fin r → S, finSum r (fun i => -(f i)) = -(finSum r f) := by
        intro f
        exact (finSum_map (fun z : S => -z) neg_zero ring_neg_add f).symm
      rw [hneg_sum, hneg_sum, ring_neg_add]
    rw [hlin, ← B.repr (x + y), ← B.repr x, ← B.repr y, add_neg_cancel]
  have h0 := B.coord_unique _ hdiff k
  calc B.coord (x + y) k
      = B.coord (x + y) k + (-(B.coord x k + B.coord y k) + (B.coord x k + B.coord y k)) := by
          rw [neg_add_cancel, add_zero]
    _ = (B.coord (x + y) k + -(B.coord x k + B.coord y k)) + (B.coord x k + B.coord y k) :=
          (add_assoc _ _ _).symm
    _ = 0 + (B.coord x k + B.coord y k) := by rw [h0]
    _ = B.coord x k + B.coord y k := zero_add _

private theorem coord_zero {P : Type} [CommRing P] (jS : RingHomMap P S) (r : Nat)
    (B : FreeModuleBasis jS r) (k : Fin r) :
    B.coord 0 k = 0 := by
  exact B.coord_unique (B.coord 0) (B.repr 0).symm k

private theorem coord_smul {P : Type} [CommRing P] (jS : RingHomMap P S) (r : Nat)
    (B : FreeModuleBasis jS r) (p : P) (x : S) (k : Fin r) :
    B.coord (jS.toFun p * x) k = p * B.coord x k := by
  have hneg : ∀ q : P, jS.toFun (-q) = -(jS.toFun q) := by
    intro q
    have h := jS.map_add (-q) q
    rw [neg_add_cancel, jS.map_zero] at h
    exact eq_neg_of_add_eq_zero_left h.symm
  have hdiff : finSum r (fun i => jS.toFun (B.coord (jS.toFun p * x) i + -(p * B.coord x i)) * B.basis i) = 0 := by
    have hstep : ∀ i : Fin r,
        jS.toFun (B.coord (jS.toFun p * x) i + -(p * B.coord x i)) * B.basis i =
        jS.toFun (B.coord (jS.toFun p * x) i) * B.basis i +
        -(jS.toFun p * (jS.toFun (B.coord x i) * B.basis i)) := by
      intro i
      rw [jS.map_add, hneg, jS.map_mul, right_distrib, neg_mul, mul_assoc]
    rw [finSum_congr _ _ hstep, finSum_add]
    have hneg_sum : ∀ f : Fin r → S, finSum r (fun i => -(f i)) = -(finSum r f) := by
      intro f
      exact (finSum_map (fun z : S => -z) neg_zero ring_neg_add f).symm
    rw [hneg_sum, finSum_mul_left, ← B.repr (jS.toFun p * x), ← B.repr x, add_neg_cancel]
  have h0 := B.coord_unique _ hdiff k
  calc B.coord (jS.toFun p * x) k
      = B.coord (jS.toFun p * x) k + (-(p * B.coord x k) + p * B.coord x k) := by
          rw [neg_add_cancel, add_zero]
    _ = (B.coord (jS.toFun p * x) k + -(p * B.coord x k)) + p * B.coord x k :=
          (add_assoc _ _ _).symm
    _ = 0 + p * B.coord x k := by rw [h0]
    _ = p * B.coord x k := zero_add _

private theorem coord_basis {P : Type} [CommRing P] (jS : RingHomMap P S) (r : Nat)
    (B : FreeModuleBasis jS r) (k0 k : Fin r) :
    B.coord (B.basis k0) k = if k = k0 then 1 else 0 := by
  have hneg : ∀ q : P, jS.toFun (-q) = -(jS.toFun q) := by
    intro q
    have h := jS.map_add (-q) q
    rw [neg_add_cancel, jS.map_zero] at h
    exact eq_neg_of_add_eq_zero_left h.symm
  let δ : Fin r → P := fun i => if i = k0 then 1 else 0
  have hδ : finSum r (fun i => jS.toFun (δ i) * B.basis i) = B.basis k0 := by
    have hc : finSum r (fun i => jS.toFun (δ i) * B.basis i) =
        finSum r (fun i => if i = k0 then B.basis k0 else 0) := by
      apply finSum_congr; intro i
      dsimp only [δ]
      by_cases hi : i = k0
      · subst hi; rw [if_pos rfl, if_pos rfl, jS.map_one, one_mul]
      · rw [if_neg hi, if_neg hi, jS.map_zero, zero_mul]
    rw [hc, finSum_single]
  have hdiff : finSum r (fun i => jS.toFun (B.coord (B.basis k0) i + -(δ i)) * B.basis i) = 0 := by
    have hstep : ∀ i : Fin r,
        jS.toFun (B.coord (B.basis k0) i + -(δ i)) * B.basis i =
        jS.toFun (B.coord (B.basis k0) i) * B.basis i + -(jS.toFun (δ i) * B.basis i) := by
      intro i
      rw [jS.map_add, hneg, right_distrib, neg_mul]
    rw [finSum_congr _ _ hstep, finSum_add]
    have hneg_sum : ∀ f : Fin r → S, finSum r (fun i => -(f i)) = -(finSum r f) := by
      intro f
      exact (finSum_map (fun z : S => -z) neg_zero ring_neg_add f).symm
    rw [hneg_sum, ← B.repr (B.basis k0), hδ, add_neg_cancel]
  have h0 := B.coord_unique _ hdiff k
  calc B.coord (B.basis k0) k
      = B.coord (B.basis k0) k + (-(δ k) + δ k) := by rw [neg_add_cancel, add_zero]
    _ = (B.coord (B.basis k0) k + -(δ k)) + δ k := (add_assoc _ _ _).symm
    _ = 0 + δ k := by rw [h0]
    _ = δ k := zero_add _

private theorem coord_listDot {P : Type} [CommRing P] (jS : RingHomMap P S) (r : Nat)
    (B : FreeModuleBasis jS r) (cs : List S) (ps : List P) (k : Fin r) :
    B.coord (listDot cs (ps.map jS.toFun)) k =
    listDot (cs.map (fun c => B.coord c k)) ps := by
  induction cs generalizing ps with
  | nil =>
    dsimp only [listDot, List.map_nil]
    exact coord_zero S jS r B k
  | cons c cs ih =>
    cases ps with
    | nil =>
      simp only [List.map_nil, listDot]
      exact coord_zero S jS r B k
    | cons p ps =>
      simp only [List.map_cons, listDot]
      rw [coord_add, mul_comm c (jS.toFun p), coord_smul, mul_comm p, ih ps]

private theorem listDot_finSum_coords {P : Type} [CommRing P] (jS : RingHomMap P S) (r : Nat)
    (basis : Fin r → S) (ps : List P) (ds : Fin r → List P)
    (hlen : ∀ k : Fin r, (ds k).length = ps.length) :
    ∃ cs : List S, cs.length = ps.length ∧
      finSum r (fun k => jS.toFun (listDot (ds k) ps) * basis k) =
      listDot cs (ps.map jS.toFun) := by
  induction ps generalizing ds with
  | nil =>
    refine ⟨[], rfl, ?_⟩
    dsimp only [List.map_nil, listDot]
    have hz : finSum r (fun k => jS.toFun (listDot (ds k) []) * basis k) = 0 := by
      rw [finSum_congr _ (fun _ => (0 : S)), finSum_zero]
      intro k
      cases ds k <;> simp only [listDot, jS.map_zero, zero_mul]
    exact hz
  | cons p ps ih =>
    let heads : Fin r → P := fun k => (ds k).headD 0
    let tails : Fin r → List P := fun k => (ds k).tail
    have hsplit : ∀ k : Fin r, ds k = heads k :: tails k := by
      intro k
      have hk := hlen k
      cases hdk : ds k with
      | nil => rw [hdk] at hk; simp at hk
      | cons a t => dsimp only [heads, tails]; rw [hdk]; rfl
    have htlen : ∀ k : Fin r, (tails k).length = ps.length := by
      intro k
      have hk := hlen k
      rw [hsplit k] at hk
      exact Nat.succ.inj hk
    rcases ih tails htlen with ⟨cs, hcslen, hcs⟩
    let c0 : S := finSum r (fun k => jS.toFun (heads k) * basis k)
    refine ⟨c0 :: cs, by dsimp only [List.length]; rw [hcslen], ?_⟩
    simp only [List.map_cons, listDot]
    rw [← hcs]
    have hstep : ∀ k : Fin r,
        jS.toFun (listDot (ds k) (p :: ps)) * basis k =
        (jS.toFun (heads k) * basis k) * jS.toFun p +
        jS.toFun (listDot (tails k) ps) * basis k := by
      intro k
      rw [hsplit k]
      dsimp only [listDot]
      rw [jS.map_add, jS.map_mul, right_distrib]
      congr 1
      rw [mul_assoc, mul_comm (jS.toFun p) (basis k), ← mul_assoc]
    rw [finSum_congr _ _ hstep, finSum_add, finSum_mul_right]

private theorem ideal_iff_coords {P : Type} [CommRing P] (jS : RingHomMap P S) (r : Nat)
    (B : FreeModuleBasis jS r) (ps : List P) (x : S) :
    InIdeal (ps.map jS.toFun) x ↔ ∀ k : Fin r, InIdeal ps (B.coord x k) := by
  constructor
  · rintro ⟨cs, hlen, hdot⟩ k
    refine ⟨cs.map (fun c => B.coord c k), ?_, ?_⟩
    · rw [List.length_map, hlen, List.length_map]
    · rw [hdot, coord_listDot]
  · intro hall
    rcases fin_choice r (fun k (d : List P) => d.length = ps.length ∧ B.coord x k = listDot d ps) hall
      with ⟨ds, hds⟩
    rcases listDot_finSum_coords S jS r B.basis ps ds (fun k => (hds k).1)
      with ⟨cs, hcslen, hcs⟩
    refine ⟨cs, by rw [hcslen, List.length_map], ?_⟩
    rw [← hcs, B.repr x]
    apply finSum_congr; intro k
    rw [(hds k).2]

private theorem regularSeq_ascent_free {P : Type} [CommRing P] (jS : RingHomMap P S)
    (r : Nat) (hr : 0 < r) (B : FreeModuleBasis jS r) (ps : List P)
    (hreg : IsRegularSeq ps) :
    IsRegularSeq (ps.map jS.toFun) := by
  refine ⟨?_, ?_⟩
  · intro h1
    apply hreg.1
    rcases h1 with ⟨cs, hlen, hdot⟩
    let k0 : Fin r := ⟨0, hr⟩
    have hb0 : InIdeal (ps.map jS.toFun) (B.basis k0) := by
      refine ⟨cs.map (fun c => B.basis k0 * c), by rw [List.length_map, hlen], ?_⟩
      have hmul : B.basis k0 * listDot cs (ps.map jS.toFun) =
          listDot (cs.map (fun c => B.basis k0 * c)) (ps.map jS.toFun) := by
        clear hlen hdot hreg
        induction cs generalizing ps with
        | nil => simp only [listDot, List.map_nil, mul_zero]
        | cons c cs ih =>
          cases ps with
          | nil =>
            simp only [List.map_nil, listDot, mul_zero]
            rfl
          | cons p ps =>
            simp only [List.map_cons, listDot]
            rw [left_distrib, ← mul_assoc, ih ps]
      rw [← hmul, ← hdot, mul_one]
    have hcoord := (ideal_iff_coords S jS r B ps (B.basis k0)).mp hb0 k0
    rw [coord_basis S jS r B k0 k0, if_pos rfl] at hcoord
    exact hcoord
  · intro i x hx
    have hi : i.val < ps.length := Nat.lt_of_lt_of_eq i.isLt (List.length_map _)
    let i' : Fin ps.length := ⟨i.val, hi⟩
    have htake : (ps.map jS.toFun).take i.val = (ps.take i'.val).map jS.toFun :=
      (List.map_take).symm
    have hget : (ps.map jS.toFun).get i = jS.toFun (ps.get i') := by
      have hiEq : i = ⟨i'.val, by rw [List.length_map]; exact i'.isLt⟩ := Fin.ext rfl
      rw [hiEq]
      exact list_get_map jS.toFun ps i'
    rw [htake, hget] at hx
    rw [htake]
    rw [ideal_iff_coords S jS r B (ps.take i'.val) x]
    intro k
    have hxk := (ideal_iff_coords S jS r B (ps.take i'.val) (jS.toFun (ps.get i') * x)).mp hx k
    rw [coord_smul S jS r B (ps.get i') x k] at hxk
    exact hreg.2 i' (B.coord x k) hxk

private theorem hironaka_criterion (u : S) (hu : (m : S) * u = 1)
    (P : Type) [CommRing P] (j : RingHomMap P (InvSubring G S α))
    (r : Nat) (hr : 0 < r) (B : FreeModuleBasis (compInvIncl j) r) :
    (∃ (proj : (Fin r → P) → InvSubring G S α)
       (sect : InvSubring G S α → (Fin r → P)),
      (∀ c1 c2 : Fin r → P, proj (fun k => c1 k + c2 k) = proj c1 + proj c2) ∧
      (∀ (p : P) (c : Fin r → P), proj (fun k => p * c k) = j.toFun p * proj c) ∧
      (∀ (a1 a2 : InvSubring G S α) (k : Fin r), sect (a1 + a2) k = sect a1 k + sect a2 k) ∧
      (∀ (p : P) (a : InvSubring G S α) (k : Fin r), sect (j.toFun p * a) k = p * sect a k) ∧
      (∀ a : InvSubring G S α, proj (sect a) = a)) ∧
    (∀ ps : List P, IsRegularSeq ps →
      IsRegularSeq (ps.map (fun p => invIncl (j.toFun p))) ∧
      IsRegularSeq (ps.map j.toFun)) := by
  let jS := compInvIncl j
  let proj : (Fin r → P) → InvSubring G S α :=
    fun c => reynolds G S α u hu (finSum r (fun k => jS.toFun (c k) * B.basis k))
  let sect : InvSubring G S α → (Fin r → P) :=
    fun a => B.coord (invIncl a)
  refine ⟨⟨proj, sect, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro c1 c2
    dsimp only [proj]
    have hsum : finSum r (fun k => jS.toFun (c1 k + c2 k) * B.basis k) =
        finSum r (fun k => jS.toFun (c1 k) * B.basis k) +
        finSum r (fun k => jS.toFun (c2 k) * B.basis k) := by
      rw [← finSum_add]
      apply finSum_congr; intro k
      rw [jS.map_add, right_distrib]
    rw [hsum, reynolds_add]
  · intro p c
    dsimp only [proj]
    have hsmul : finSum r (fun k => jS.toFun (p * c k) * B.basis k) =
        invIncl (j.toFun p) * finSum r (fun k => jS.toFun (c k) * B.basis k) := by
      rw [← finSum_mul_left]
      apply finSum_congr; intro k
      rw [jS.map_mul, mul_assoc]; rfl
    rw [hsmul, reynolds_smul]
  · intro a1 a2 k
    exact coord_add S jS r B (invIncl a1) (invIncl a2) k
  · intro p a k
    exact coord_smul S jS r B p (invIncl a) k
  · intro a
    dsimp only [proj, sect]
    rw [← B.repr (invIncl a), reynolds_incl]
  · intro ps hreg
    have hS : IsRegularSeq (ps.map jS.toFun) :=
      regularSeq_ascent_free S jS r hr B ps hreg
    refine ⟨hS, ?_⟩
    apply regularSeq_descent G S α u hu (ps.map j.toFun)
    rw [List.map_map]
    exact hS

end HironakaCriterion

private theorem main_proof : type_of% @OMA.S_mo_81350.main := by
  intro m G S _ α u hu
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨reynolds G S α u hu,
      reynolds_add G S α u hu,
      reynolds_zero G S α u hu,
      reynolds_smul G S α u hu,
      reynolds_incl G S α u hu,
      reynolds_act G S α u hu,
      reynolds_splitting G S α u hu⟩
  · exact integral_over_invSubring G S α
  · exact ⟨ideal_contraction G S α u hu, regularSeq_descent G S α u hu⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro d f c s; exact koszulDiff_sq_zero f invIncl c s
    · intro d f c s; exact koszulDiff_sq_zero f id c s
    · intro d q f hex; exact koszulExact_descent G S α u hu f hex
  · intro P _ j r hr B
    exact hironaka_criterion G S α u hu P j r hr B

end OMA.P_mo_81350

theorem OMA.solution : type_of% @OMA.S_mo_81350.main := OMA.P_mo_81350.main_proof
