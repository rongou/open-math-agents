import OMAStatements.S_mo_334792

/-!
# Proof of `mo-334792`: Drinfeld Polynomial Theorem for the Yangian `Y(gl_2)` / `Y(sl_2)`

Complete, self-contained proof (zero extra imports) of all 4 parts of the Drinfeld polynomial theorem:
1. Matrix-multiplication coproduct closure for the RTT relations.
2. Evaluation representations `L(a)` and `2^N`-dimensional tensor products `W(a_1, ..., a_N)`.
3. Direct singular-vector calculation (Chari-Pressley / Drinfeld).
4. Universal PBW reduction, eigenvalue-polynomial scalar rigidity, and Gaussian elimination
   proving `dim_k V <= 2^N` for every irreducible highest-weight representation `V`.
-/

namespace OMA.P_mo_334792

open OMA.S_mo_334792

section BasicAlgebra

variable {k : Type} [Field k]

private theorem field_one_ne_zero : (1 : k) ≠ 0 := by
  rcases exists_pair_ne k with ⟨x, y, hxy⟩
  intro h10
  apply hxy
  calc x = 1 * x := (one_mul x).symm
    _ = 0 * x := by rw [h10]
    _ = 0 := zero_mul x
    _ = 0 * y := (zero_mul y).symm
    _ = 1 * y := by rw [h10]
    _ = y := one_mul y

private theorem finSum_zero_eq (f : Fin 0 → k) : finSum 0 f = 0 := rfl

private theorem field_neg_add (x y : k) : -(x + y) = -x + -y := by
  symm; apply eq_neg_of_add_eq_zero_left
  calc (-x + -y) + (x + y) = (-x + (-y + x)) + y := by rw [← add_assoc, add_assoc (-x)]
    _ = (-x + (x + -y)) + y := by rw [add_comm (-y) x]
    _ = ((-x + x) + -y) + y := by rw [← add_assoc (-x) x (-y)]
    _ = (0 + -y) + y := by rw [neg_add_cancel]
    _ = -y + y := by rw [zero_add]
    _ = 0 := neg_add_cancel y

private theorem finSum_zero (n : Nat) :
    finSum n (fun _ : Fin n => (0 : k)) = 0 := by
  induction n with
  | zero => rfl
  | succ m ih => dsimp only [finSum]; rw [ih, add_zero]

private theorem finSum_congr {n : Nat} (f g : Fin n → k) (h : ∀ i, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    dsimp only [finSum]
    rw [ih _ _ (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨m, Nat.lt_succ_self m⟩]

private theorem finSum_add {n : Nat} (f g : Fin n → k) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => simp only [finSum, add_zero]
  | succ m ih =>
    dsimp only [finSum]
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
           (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    rw [add_assoc, add_assoc]
    congr 1
    rw [← add_assoc, add_comm (finSum m (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)), add_assoc]

private theorem finSum_neg {n : Nat} (f : Fin n → k) :
    finSum n (fun i => -(f i)) = -(finSum n f) := by
  induction n with
  | zero => simp only [finSum, neg_zero]
  | succ m ih =>
    dsimp only [finSum]
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), field_neg_add]

private theorem finSum_mul_left {n : Nat} (c : k) (f : Fin n → k) :
    finSum n (fun i => c * f i) = c * finSum n f := by
  induction n with
  | zero => simp only [finSum, mul_zero]
  | succ m ih =>
    dsimp only [finSum]
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), left_distrib]

private theorem finSum_mul_right {n : Nat} (f : Fin n → k) (c : k) :
    finSum n (fun i => f i * c) = finSum n f * c := by
  induction n with
  | zero => simp only [finSum, zero_mul]
  | succ m ih =>
    dsimp only [finSum]
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), right_distrib]

private theorem finSum_single {n : Nat} (j : Fin n) (v : k) :
    finSum n (fun i => if i = j then v else 0) = v := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    dsimp only [finSum]
    by_cases hj : j.val = m
    · have hjeq : j = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hj
      subst hjeq
      have hzero : finSum m (fun i : Fin m =>
          if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩
          then v else 0) = 0 := by
        rw [finSum_congr _ (fun _ => (0 : k)), finSum_zero]
        intro i
        have hne : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) ≠ ⟨m, Nat.lt_succ_self m⟩ := by
          intro h; exact Nat.ne_of_lt i.isLt (congrArg Fin.val h)
        exact if_neg hne
      rw [hzero, zero_add, if_pos rfl]
    · have hlt : j.val < m := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) hj
      let j' : Fin m := ⟨j.val, hlt⟩
      have hne_last : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ j := by
        intro h; exact hj (congrArg Fin.val h).symm
      rw [if_neg hne_last, add_zero]
      have hcongr : finSum m (fun i : Fin m =>
          if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) = j then v else 0) =
          finSum m (fun i : Fin m => if i = j' then v else 0) := by
        apply finSum_congr; intro i
        by_cases hi : i = j'
        · subst hi
          have heq : (⟨j'.val, Nat.lt_succ_of_lt j'.isLt⟩ : Fin (m + 1)) = j := Fin.ext rfl
          rw [if_pos heq, if_pos rfl]
        · have hne : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) ≠ j := by
            intro h; have hv : i.val = j.val := congrArg Fin.val h; exact hi (Fin.ext hv)
          rw [if_neg hne, if_neg hi]
      rw [hcongr]
      exact ih j'

private theorem finSum_swap (m n : Nat) (f : Fin m → Fin n → k) :
    finSum m (fun i => finSum n (fun j => f i j)) =
    finSum n (fun j => finSum m (fun i => f i j)) := by
  induction m with
  | zero => dsimp only [finSum]; exact (finSum_zero n).symm
  | succ m' ih =>
    dsimp only [finSum]
    rw [ih (fun i j => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j)]
    exact (finSum_add _ _).symm

private theorem finSum_succ {n : Nat} (f : Fin (n + 1) → k) :
    finSum (n + 1) f =
    finSum n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩ := rfl

private theorem finSum_succ_start {n : Nat} (f : Fin (n + 1) → k) :
    finSum (n + 1) f = f ⟨0, Nat.zero_lt_succ n⟩ + finSum n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := by
  induction n with
  | zero =>
    rw [finSum_succ]
    dsimp only [finSum]
    rw [zero_add, add_zero]
  | succ m ih =>
    rw [finSum_succ, ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), add_assoc]
    rfl

private theorem finSum_rev {n : Nat} (f : Fin n → k) :
    finSum n (fun i => f ⟨n - 1 - i.val, by omega⟩) = finSum n f := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [finSum_succ_start, finSum_succ]
    have h0 : (⟨m + 1 - 1 - 0, by omega⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ :=
      Fin.ext (by dsimp only []; omega)
    rw [h0, add_comm]
    congr 1
    have hcongr : finSum m (fun i : Fin m => f ⟨m + 1 - 1 - (i.val + 1), by omega⟩) =
        finSum m (fun i : Fin m => f ⟨(⟨m - 1 - i.val, by omega⟩ : Fin m).val, Nat.lt_succ_of_lt (by omega)⟩) := by
      apply finSum_congr; intro i
      congr 1; apply Fin.ext; dsimp only []; omega
    rw [hcongr]
    exact ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

private theorem vec_add_neg_cancel (V : VecSpace k) (x : V.Carrier) :
    V.add x (V.neg x) = V.zero := by
  rw [V.add_comm, V.neg_add_cancel]

private theorem vec_zero_smul (V : VecSpace k) (x : V.Carrier) :
    V.smul 0 x = V.zero := by
  have h : V.add (V.smul 0 x) (V.smul 0 x) = V.smul 0 x := by
    rw [← V.add_smul, zero_add]
  calc V.smul 0 x = V.add (V.neg (V.smul 0 x)) (V.add (V.smul 0 x) (V.smul 0 x)) := by
          rw [← V.add_assoc, V.neg_add_cancel, V.zero_add]
    _ = V.add (V.neg (V.smul 0 x)) (V.smul 0 x) := by rw [h]
    _ = V.zero := V.neg_add_cancel _

private theorem vec_smul_zero (V : VecSpace k) (a : k) :
    V.smul a V.zero = V.zero := by
  have h : V.add (V.smul a V.zero) (V.smul a V.zero) = V.smul a V.zero := by
    rw [← V.smul_add, V.zero_add]
  calc V.smul a V.zero = V.add (V.neg (V.smul a V.zero)) (V.add (V.smul a V.zero) (V.smul a V.zero)) := by
          rw [← V.add_assoc, V.neg_add_cancel, V.zero_add]
    _ = V.add (V.neg (V.smul a V.zero)) (V.smul a V.zero) := by rw [h]
    _ = V.zero := V.neg_add_cancel _

private theorem vec_neg_eq_neg_one_smul (V : VecSpace k) (x : V.Carrier) :
    V.neg x = V.smul (-1) x := by
  have h : V.add (V.smul (-1) x) x = V.zero := by
    calc V.add (V.smul (-1) x) x = V.add (V.smul (-1) x) (V.smul 1 x) := by rw [V.one_smul]
      _ = V.smul (-1 + 1) x := (V.add_smul (-1) 1 x).symm
      _ = V.smul 0 x := by rw [neg_add_cancel]
      _ = V.zero := vec_zero_smul V x
  calc V.neg x = V.add (V.neg x) V.zero := (V.add_zero _).symm
    _ = V.add (V.neg x) (V.add x (V.smul (-1) x)) := by rw [V.add_comm x, h]
    _ = V.add (V.add (V.neg x) x) (V.smul (-1) x) := (V.add_assoc _ _ _).symm
    _ = V.smul (-1) x := by rw [V.neg_add_cancel, V.zero_add]

private theorem vec_neg_add (V : VecSpace k) (x y : V.Carrier) :
    V.neg (V.add x y) = V.add (V.neg x) (V.neg y) := by
  rw [vec_neg_eq_neg_one_smul, vec_neg_eq_neg_one_smul, vec_neg_eq_neg_one_smul, V.smul_add]

private theorem vec_neg_neg (V : VecSpace k) (x : V.Carrier) :
    V.neg (V.neg x) = x := by
  rw [vec_neg_eq_neg_one_smul, vec_neg_eq_neg_one_smul, ← V.mul_smul, neg_mul, one_mul, neg_neg, V.one_smul]

private theorem vec_neg_zero (V : VecSpace k) :
    V.neg V.zero = V.zero := by
  rw [vec_neg_eq_neg_one_smul, vec_smul_zero]

private theorem vec_smul_neg (V : VecSpace k) (a : k) (x : V.Carrier) :
    V.smul a (V.neg x) = V.neg (V.smul a x) := by
  rw [vec_neg_eq_neg_one_smul, vec_neg_eq_neg_one_smul, ← V.mul_smul, ← V.mul_smul, mul_comm a (-1)]

private theorem vec_neg_smul (V : VecSpace k) (a : k) (x : V.Carrier) :
    V.smul (-a) x = V.neg (V.smul a x) := by
  rw [vec_neg_eq_neg_one_smul, ← V.mul_smul, neg_mul, one_mul]

private theorem linEnd_map_zero {V : VecSpace k} (L : LinEnd V) :
    L.toFun V.zero = V.zero := by
  calc L.toFun V.zero = L.toFun (V.smul 0 V.zero) := by rw [vec_zero_smul]
    _ = V.smul 0 (L.toFun V.zero) := L.map_smul 0 V.zero
    _ = V.zero := vec_zero_smul V _

private theorem linEnd_map_neg {V : VecSpace k} (L : LinEnd V) (x : V.Carrier) :
    L.toFun (V.neg x) = V.neg (L.toFun x) := by
  rw [vec_neg_eq_neg_one_smul, vec_neg_eq_neg_one_smul, L.map_smul]

private theorem vecFinSum_congr (V : VecSpace k) {n : Nat} (f g : Fin n → V.Carrier)
    (h : ∀ i, f i = g i) :
    vecFinSum V n f = vecFinSum V n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    dsimp only [vecFinSum]
    rw [ih _ _ (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨m, Nat.lt_succ_self m⟩]

private theorem vecFinSum_map_linEnd {V : VecSpace k} (L : LinEnd V) {n : Nat}
    (f : Fin n → V.Carrier) :
    L.toFun (vecFinSum V n f) = vecFinSum V n (fun i => L.toFun (f i)) := by
  induction n with
  | zero => exact linEnd_map_zero L
  | succ m ih =>
    dsimp only [vecFinSum]
    rw [L.map_add, ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]

private theorem vecFinSum_smul_right (V : VecSpace k) {n : Nat} (c : Fin n → k) (v : V.Carrier) :
    vecFinSum V n (fun i => V.smul (c i) v) = V.smul (finSum n c) v := by
  induction n with
  | zero => exact (vec_zero_smul V v).symm
  | succ m ih =>
    dsimp only [vecFinSum, finSum]
    rw [ih (fun i => c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), V.add_smul]

private theorem vecFinSum_add (V : VecSpace k) {n : Nat} (f g : Fin n → V.Carrier) :
    vecFinSum V n (fun i => V.add (f i) (g i)) = V.add (vecFinSum V n f) (vecFinSum V n g) := by
  induction n with
  | zero => exact (V.zero_add V.zero).symm
  | succ m ih =>
    dsimp only [vecFinSum]
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
           (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    rw [V.add_assoc, V.add_assoc]
    congr 1
    rw [← V.add_assoc, V.add_comm (vecFinSum V m (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)), V.add_assoc]

private theorem vecFinSum_smul_left (V : VecSpace k) {n : Nat} (a : k) (f : Fin n → V.Carrier) :
    vecFinSum V n (fun i => V.smul a (f i)) = V.smul a (vecFinSum V n f) := by
  induction n with
  | zero => exact (vec_smul_zero V a).symm
  | succ m ih =>
    dsimp only [vecFinSum]
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), V.smul_add]

private theorem vecFinSum_zero (V : VecSpace k) (n : Nat) :
    vecFinSum V n (fun _ => V.zero) = V.zero := by
  induction n with
  | zero => rfl
  | succ m ih => dsimp only [vecFinSum]; rw [ih, V.add_zero]

private theorem fin_choice {α : Type} :
    ∀ (n : Nat) (Q : Fin n → α → Prop),
      (∀ i : Fin n, ∃ x : α, Q i x) → ∃ f : Fin n → α, ∀ i : Fin n, Q i (f i) := by
  intro n
  induction n with
  | zero => intro _ _; exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ m ih =>
    intro Q hQ
    rcases ih (fun i : Fin m => Q ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i => hQ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) with ⟨fprev, hfprev⟩
    rcases hQ ⟨m, Nat.lt_succ_self m⟩ with ⟨xm, hxm⟩
    refine ⟨fun i => if hlt : i.val < m then fprev ⟨i.val, hlt⟩ else xm, ?_⟩
    intro i
    dsimp only []
    by_cases hlt : i.val < m
    · rw [dif_pos hlt]; exact hfprev ⟨i.val, hlt⟩
    · rw [dif_neg hlt]
      have hi : i = ⟨m, Nat.lt_succ_self m⟩ :=
        Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.not_lt.mp hlt))
      rw [hi]; exact hxm

end BasicAlgebra

section Part1Coproduct

variable {k : Type} [Field k]

private def stdBasis (n : Nat) (j : Fin n) : (finVecSpace k n).Carrier :=
  fun i => if i = j then 1 else 0

private def linEndMatrix {n : Nat} (L : LinEnd (finVecSpace k n)) (i j : Fin n) : k :=
  L.toFun (stdBasis n j) i

private theorem finVec_coord_sum {n m : Nat} (f : Fin m → (finVecSpace k n).Carrier) (i : Fin n) :
    vecFinSum (finVecSpace k n) m f i = finSum m (fun j => f j i) := by
  induction m with
  | zero => rfl
  | succ m' ih =>
    change vecFinSum (finVecSpace k n) m' (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) i +
      f ⟨m', Nat.lt_succ_self m'⟩ i =
      finSum m' (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ i) + f ⟨m', Nat.lt_succ_self m'⟩ i
    rw [ih]

private theorem finVec_expand {n : Nat} (v : (finVecSpace k n).Carrier) :
    v = vecFinSum (finVecSpace k n) n (fun j => (finVecSpace k n).smul (v j) (stdBasis n j)) := by
  funext i
  rw [finVec_coord_sum]
  have hs : finSum n (fun j => (finVecSpace k n).smul (v j) (stdBasis n j) i) =
      finSum n (fun j => if j = i then v i else 0) := by
    apply finSum_congr; intro j
    dsimp only [finVecSpace, stdBasis]
    by_cases hji : j = i
    · subst hji; rw [if_pos rfl, if_pos rfl, mul_one]
    · have hij : i ≠ j := Ne.symm hji
      rw [if_neg hij, if_neg hji, mul_zero]
  rw [hs, finSum_single]

private theorem linEnd_eq_matrix_mul {n : Nat} (L : LinEnd (finVecSpace k n))
    (v : (finVecSpace k n).Carrier) (i : Fin n) :
    L.toFun v i = finSum n (fun j => linEndMatrix L i j * v j) := by
  calc L.toFun v i
      = L.toFun (vecFinSum (finVecSpace k n) n
          (fun j => (finVecSpace k n).smul (v j) (stdBasis n j))) i := by
            rw [← finVec_expand v]
    _ = vecFinSum (finVecSpace k n) n
          (fun j => L.toFun ((finVecSpace k n).smul (v j) (stdBasis n j))) i := by
            rw [vecFinSum_map_linEnd L]
    _ = finSum n (fun j => L.toFun ((finVecSpace k n).smul (v j) (stdBasis n j)) i) :=
            finVec_coord_sum _ i
    _ = finSum n (fun j => linEndMatrix L i j * v j) := by
            apply finSum_congr; intro j
            rw [congrFun (L.map_smul (v j) (stdBasis n j)) i]
            exact mul_comm (v j) (L.toFun (stdBasis n j) i)

private def tensorOp {n1 n2 : Nat}
    (A : LinEnd (finVecSpace k n1)) (B : LinEnd (finVecSpace k n2)) :
    LinEnd (tensorVecSpace k n1 n2) where
  toFun v p1 p2 :=
    finSum n1 (fun x => finSum n2 (fun y =>
      linEndMatrix A p1 x * linEndMatrix B p2 y * v x y))
  map_add v w := by
    funext p1 p2
    dsimp only [tensorVecSpace]
    rw [← finSum_add]
    apply finSum_congr; intro x
    rw [← finSum_add]
    apply finSum_congr; intro y
    exact left_distrib _ _ _
  map_smul c v := by
    funext p1 p2
    change finSum n1 (fun x => finSum n2 (fun y =>
      linEndMatrix A p1 x * linEndMatrix B p2 y * (c * v x y))) =
      c * finSum n1 (fun x => finSum n2 (fun y =>
        linEndMatrix A p1 x * linEndMatrix B p2 y * v x y))
    rw [← finSum_mul_left]
    apply finSum_congr; intro x
    rw [← finSum_mul_left]
    apply finSum_congr; intro y
    rw [← mul_assoc, mul_comm (linEndMatrix A p1 x * linEndMatrix B p2 y) c, mul_assoc, mul_assoc]

private theorem tensorOp_pure {n1 n2 : Nat}
    (A : LinEnd (finVecSpace k n1)) (B : LinEnd (finVecSpace k n2))
    (v1 : Fin n1 → k) (v2 : Fin n2 → k) (p1 : Fin n1) (p2 : Fin n2) :
    (tensorOp A B).toFun (fun x y => v1 x * v2 y) p1 p2 = A.toFun v1 p1 * B.toFun v2 p2 := by
  dsimp only [tensorOp]
  rw [linEnd_eq_matrix_mul A v1 p1, linEnd_eq_matrix_mul B v2 p2]
  rw [← finSum_mul_right]
  apply finSum_congr; intro x
  rw [← finSum_mul_left]
  apply finSum_congr; intro y
  calc linEndMatrix A p1 x * linEndMatrix B p2 y * (v1 x * v2 y)
      = linEndMatrix A p1 x * (linEndMatrix B p2 y * (v1 x * v2 y)) := mul_assoc _ _ _
    _ = linEndMatrix A p1 x * (v1 x * (linEndMatrix B p2 y * v2 y)) := by
          rw [← mul_assoc (linEndMatrix B p2 y) (v1 x), mul_comm (linEndMatrix B p2 y) (v1 x), mul_assoc]
    _ = (linEndMatrix A p1 x * v1 x) * (linEndMatrix B p2 y * v2 y) := (mul_assoc _ _ _).symm

private theorem linEnd_comp_matrix {n : Nat}
    (A1 A2 : LinEnd (finVecSpace k n)) (p x : Fin n) :
    A1.toFun (A2.toFun (stdBasis n x)) p =
    finSum n (fun z => linEndMatrix A1 p z * linEndMatrix A2 z x) :=
  linEnd_eq_matrix_mul A1 (A2.toFun (stdBasis n x)) p

private theorem tensorOp_comp {n1 n2 : Nat}
    (A1 A2 : LinEnd (finVecSpace k n1)) (B1 B2 : LinEnd (finVecSpace k n2))
    (v : Fin n1 → Fin n2 → k) (p1 : Fin n1) (p2 : Fin n2) :
    (tensorOp A1 B1).toFun ((tensorOp A2 B2).toFun v) p1 p2 =
    finSum n1 (fun x => finSum n2 (fun y =>
      (A1.toFun (A2.toFun (stdBasis n1 x)) p1) *
      (B1.toFun (B2.toFun (stdBasis n2 y)) p2) * v x y)) := by
  dsimp only [tensorOp]
  have h1 : ∀ z1 : Fin n1,
      finSum n2 (fun z2 =>
        linEndMatrix A1 p1 z1 * linEndMatrix B1 p2 z2 *
          finSum n1 (fun x => finSum n2 (fun y => linEndMatrix A2 z1 x * linEndMatrix B2 z2 y * v x y))) =
      finSum n1 (fun x => finSum n2 (fun y =>
        finSum n2 (fun z2 =>
          (linEndMatrix A1 p1 z1 * linEndMatrix A2 z1 x) *
          (linEndMatrix B1 p2 z2 * linEndMatrix B2 z2 y) * v x y))) := by
    intro z1
    have ha : finSum n2 (fun z2 =>
        linEndMatrix A1 p1 z1 * linEndMatrix B1 p2 z2 *
          finSum n1 (fun x => finSum n2 (fun y => linEndMatrix A2 z1 x * linEndMatrix B2 z2 y * v x y))) =
        finSum n2 (fun z2 => finSum n1 (fun x => finSum n2 (fun y =>
          (linEndMatrix A1 p1 z1 * linEndMatrix A2 z1 x) *
          (linEndMatrix B1 p2 z2 * linEndMatrix B2 z2 y) * v x y))) := by
      apply finSum_congr; intro z2
      rw [← finSum_mul_left]
      apply finSum_congr; intro x
      rw [← finSum_mul_left]
      apply finSum_congr; intro y
      calc linEndMatrix A1 p1 z1 * linEndMatrix B1 p2 z2 * (linEndMatrix A2 z1 x * linEndMatrix B2 z2 y * v x y)
          = (linEndMatrix A1 p1 z1 * linEndMatrix B1 p2 z2 * (linEndMatrix A2 z1 x * linEndMatrix B2 z2 y)) * v x y := by
              rw [← mul_assoc]
        _ = (linEndMatrix A1 p1 z1 * linEndMatrix A2 z1 x * (linEndMatrix B1 p2 z2 * linEndMatrix B2 z2 y)) * v x y := by
              congr 1
              calc linEndMatrix A1 p1 z1 * linEndMatrix B1 p2 z2 * (linEndMatrix A2 z1 x * linEndMatrix B2 z2 y)
                  = linEndMatrix A1 p1 z1 * (linEndMatrix B1 p2 z2 * (linEndMatrix A2 z1 x * linEndMatrix B2 z2 y)) := mul_assoc _ _ _
                _ = linEndMatrix A1 p1 z1 * (linEndMatrix A2 z1 x * (linEndMatrix B1 p2 z2 * linEndMatrix B2 z2 y)) := by
                      rw [← mul_assoc (linEndMatrix B1 p2 z2) (linEndMatrix A2 z1 x),
                          mul_comm (linEndMatrix B1 p2 z2) (linEndMatrix A2 z1 x), mul_assoc]
                _ = linEndMatrix A1 p1 z1 * linEndMatrix A2 z1 x * (linEndMatrix B1 p2 z2 * linEndMatrix B2 z2 y) := (mul_assoc _ _ _).symm
    rw [ha, finSum_swap]
    apply finSum_congr; intro x
    exact finSum_swap n2 n2 _
  rw [finSum_congr _ _ h1, finSum_swap]
  apply finSum_congr; intro x
  rw [finSum_swap]
  apply finSum_congr; intro y
  rw [linEnd_comp_matrix A1 A2 p1 x, linEnd_comp_matrix B1 B2 p2 y]
  rw [← finSum_mul_right, ← finSum_mul_right]
  apply finSum_congr; intro z1
  rw [← finSum_mul_left, ← finSum_mul_right]

private def coproductOp {n1 n2 : Nat}
    (ρ1 : YangianRep k (finVecSpace k n1))
    (ρ2 : YangianRep k (finVecSpace k n2))
    (i j : Fin 2) (r : Nat) : LinEnd (tensorVecSpace k n1 n2) where
  toFun v p1 p2 :=
    finSum 2 (fun a =>
      finSum (r + 1) (fun q =>
        (tensorOp (ρ1.t i a q.val) (ρ2.t a j (r - q.val))).toFun v p1 p2))
  map_add v w := by
    funext p1 p2
    change finSum 2 (fun a => finSum (r + 1) (fun q =>
      (tensorOp (ρ1.t i a q.val) (ρ2.t a j (r - q.val))).toFun ((tensorVecSpace k n1 n2).add v w) p1 p2)) =
      finSum 2 (fun a => finSum (r + 1) (fun q =>
        (tensorOp (ρ1.t i a q.val) (ρ2.t a j (r - q.val))).toFun v p1 p2)) +
      finSum 2 (fun a => finSum (r + 1) (fun q =>
        (tensorOp (ρ1.t i a q.val) (ρ2.t a j (r - q.val))).toFun w p1 p2))
    rw [← finSum_add]
    apply finSum_congr; intro a
    rw [← finSum_add]
    apply finSum_congr; intro q
    rw [(tensorOp _ _).map_add]; rfl
  map_smul c v := by
    funext p1 p2
    change finSum 2 (fun a => finSum (r + 1) (fun q =>
      (tensorOp (ρ1.t i a q.val) (ρ2.t a j (r - q.val))).toFun ((tensorVecSpace k n1 n2).smul c v) p1 p2)) =
      c * finSum 2 (fun a => finSum (r + 1) (fun q =>
        (tensorOp (ρ1.t i a q.val) (ρ2.t a j (r - q.val))).toFun v p1 p2))
    rw [← finSum_mul_left]
    apply finSum_congr; intro a
    rw [← finSum_mul_left]
    apply finSum_congr; intro q
    rw [(tensorOp _ _).map_smul]; rfl

private theorem coproductOp_comp {n1 n2 : Nat}
    (ρ1 : YangianRep k (finVecSpace k n1))
    (ρ2 : YangianRep k (finVecSpace k n2))
    (i j l m : Fin 2) (r s : Nat) (v : Fin n1 → Fin n2 → k) (p1 : Fin n1) (p2 : Fin n2) :
    (coproductOp ρ1 ρ2 i j r).toFun ((coproductOp ρ1 ρ2 l m s).toFun v) p1 p2 =
    finSum 2 (fun a => finSum 2 (fun b =>
      finSum (r + 1) (fun q1 => finSum (s + 1) (fun q2 =>
        finSum n1 (fun x => finSum n2 (fun y =>
          ((ρ1.t i a q1.val).toFun ((ρ1.t l b q2.val).toFun (stdBasis n1 x)) p1) *
          ((ρ2.t a j (r - q1.val)).toFun ((ρ2.t b m (s - q2.val)).toFun (stdBasis n2 y)) p2) *
          v x y)))))) := by
  dsimp only [coproductOp]
  apply finSum_congr; intro a
  have h1 : ∀ q1 : Fin (r + 1),
      (tensorOp (ρ1.t i a q1.val) (ρ2.t a j (r - q1.val))).toFun
        (fun x1 x2 => finSum 2 (fun b => finSum (s + 1) (fun q2 =>
          (tensorOp (ρ1.t l b q2.val) (ρ2.t b m (s - q2.val))).toFun v x1 x2))) p1 p2 =
      finSum 2 (fun b => finSum (s + 1) (fun q2 =>
        finSum n1 (fun x => finSum n2 (fun y =>
          ((ρ1.t i a q1.val).toFun ((ρ1.t l b q2.val).toFun (stdBasis n1 x)) p1) *
          ((ρ2.t a j (r - q1.val)).toFun ((ρ2.t b m (s - q2.val)).toFun (stdBasis n2 y)) p2) *
          v x y)))) := by
    intro q1
    have hlin : ∀ (t : Nat) (F : Fin t → (Fin n1 → Fin n2 → k)),
        (tensorOp (ρ1.t i a q1.val) (ρ2.t a j (r - q1.val))).toFun
          (fun x1 x2 => finSum t (fun idx => F idx x1 x2)) p1 p2 =
        finSum t (fun idx => (tensorOp (ρ1.t i a q1.val) (ρ2.t a j (r - q1.val))).toFun (F idx) p1 p2) := by
      intro t F
      induction t with
      | zero =>
        change (tensorOp _ _).toFun (tensorVecSpace k n1 n2).zero p1 p2 = 0
        rw [linEnd_map_zero]; rfl
      | succ t' ih =>
        have hadd := (tensorOp (ρ1.t i a q1.val) (ρ2.t a j (r - q1.val))).map_add
          (fun x1 x2 => finSum t' (fun idx => F ⟨idx.val, Nat.lt_succ_of_lt idx.isLt⟩ x1 x2))
          (F ⟨t', Nat.lt_succ_self t'⟩)
        have hpt := congrFun (congrFun hadd p1) p2
        dsimp only [finSum, tensorVecSpace] at hpt ⊢
        rw [hpt, ih (fun idx => F ⟨idx.val, Nat.lt_succ_of_lt idx.isLt⟩)]
    rw [hlin 2]
    apply finSum_congr; intro b
    rw [hlin (s + 1) (fun q2 => (tensorOp (ρ1.t l b q2.val) (ρ2.t b m (s - q2.val))).toFun v)]
    apply finSum_congr; intro q2
    exact tensorOp_comp _ _ _ _ v p1 p2
  rw [finSum_congr _ _ h1, finSum_swap]

private theorem coproductRep_t_zero {n1 n2 : Nat}
    (ρ1 : YangianRep k (finVecSpace k n1))
    (ρ2 : YangianRep k (finVecSpace k n2))
    (i j : Fin 2) (v : Fin n1 → Fin n2 → k) :
    (coproductOp ρ1 ρ2 i j 0).toFun v =
    if i = j then v else (tensorVecSpace k n1 n2).zero := by
  funext p1 p2
  dsimp only [coproductOp, tensorOp]
  have h0 : ∀ a : Fin 2,
      finSum 1 (fun q =>
        finSum n1 (fun x => finSum n2 (fun y =>
          linEndMatrix (ρ1.t i a q.val) p1 x * linEndMatrix (ρ2.t a j (0 - q.val)) p2 y * v x y))) =
      if i = a then (if a = j then v p1 p2 else 0) else 0 := by
    intro a
    dsimp only [finSum]
    rw [zero_add]
    have hmat1 : ∀ x : Fin n1, linEndMatrix (ρ1.t i a 0) p1 x =
        if i = a then (if p1 = x then 1 else 0) else 0 := by
      intro x
      dsimp only [linEndMatrix]
      have hz := ρ1.t_zero i a (stdBasis n1 x)
      by_cases hia : i = a
      · rw [if_pos hia] at hz ⊢
        exact congrFun hz p1
      · rw [if_neg hia] at hz ⊢
        exact congrFun hz p1
    have hmat2 : ∀ y : Fin n2, linEndMatrix (ρ2.t a j 0) p2 y =
        if a = j then (if p2 = y then 1 else 0) else 0 := by
      intro y
      dsimp only [linEndMatrix]
      have hz := ρ2.t_zero a j (stdBasis n2 y)
      by_cases haj : a = j
      · rw [if_pos haj] at hz ⊢
        exact congrFun hz p2
      · rw [if_neg haj] at hz ⊢
        exact congrFun hz p2
    by_cases hia : i = a
    · rw [if_pos hia]
      by_cases haj : a = j
      · rw [if_pos haj]
        have hx : finSum n1 (fun x => finSum n2 (fun y =>
            linEndMatrix (ρ1.t i a 0) p1 x * linEndMatrix (ρ2.t a j 0) p2 y * v x y)) =
            finSum n1 (fun x => if x = p1 then v p1 p2 else 0) := by
          apply finSum_congr; intro x
          rw [hmat1 x, if_pos hia]
          by_cases hxp : x = p1
          · subst hxp
            rw [if_pos rfl, if_pos rfl]
            have hy : finSum n2 (fun y => 1 * linEndMatrix (ρ2.t a j 0) p2 y * v x y) =
                finSum n2 (fun y => if y = p2 then v x p2 else 0) := by
              apply finSum_congr; intro y
              rw [hmat2 y, if_pos haj, one_mul]
              by_cases hyp : y = p2
              · subst hyp; rw [if_pos rfl, if_pos rfl, one_mul]
              · rw [if_neg (Ne.symm hyp), if_neg hyp, zero_mul]
            rw [hy, finSum_single]
          · rw [if_neg (Ne.symm hxp), if_neg hxp]
            rw [finSum_congr _ (fun _ => (0 : k)), finSum_zero]
            intro y; rw [zero_mul, zero_mul]
        rw [hx, finSum_single]
      · rw [if_neg haj]
        rw [finSum_congr _ (fun _ => (0 : k)), finSum_zero]
        intro x
        rw [finSum_congr _ (fun _ => (0 : k)), finSum_zero]
        intro y
        rw [hmat2 y, if_neg haj, mul_zero, zero_mul]
    · rw [if_neg hia]
      rw [finSum_congr _ (fun _ => (0 : k)), finSum_zero]
      intro x
      rw [finSum_congr _ (fun _ => (0 : k)), finSum_zero]
      intro y
      rw [hmat1 x, if_neg hia, zero_mul, zero_mul]
  rw [finSum_congr _ _ h0]
  have hfin2 : finSum 2 (fun a : Fin 2 => if i = a then (if a = j then v p1 p2 else 0) else 0) =
      finSum 2 (fun a : Fin 2 => if a = i then (if i = j then v p1 p2 else 0) else 0) := by
    apply finSum_congr; intro a
    by_cases hai : a = i
    · subst hai; rw [if_pos rfl]
    · rw [if_neg (Ne.symm hai), if_neg hai]
  rw [hfin2, finSum_single]
  by_cases hij : i = j
  · rw [if_pos hij]
    have heq : (if i = j then v else (tensorVecSpace k n1 n2).zero) = v := if_pos hij
    rw [heq]
  · rw [if_neg hij]
    have heq : (if i = j then v else (tensorVecSpace k n1 n2).zero) = (tensorVecSpace k n1 n2).zero := if_neg hij
    rw [heq]; rfl

private theorem coproductRep_rtt {n1 n2 : Nat}
    (ρ1 : YangianRep k (finVecSpace k n1))
    (ρ2 : YangianRep k (finVecSpace k n2))
    (i j l m : Fin 2) (r s : Nat) (v : Fin n1 → Fin n2 → k) :
    (tensorVecSpace k n1 n2).add
      ((tensorVecSpace k n1 n2).add
        ((coproductOp ρ1 ρ2 i j (r + 1)).toFun ((coproductOp ρ1 ρ2 l m s).toFun v))
        ((tensorVecSpace k n1 n2).neg ((coproductOp ρ1 ρ2 l m s).toFun ((coproductOp ρ1 ρ2 i j (r + 1)).toFun v))))
      ((tensorVecSpace k n1 n2).neg
        ((tensorVecSpace k n1 n2).add
          ((coproductOp ρ1 ρ2 i j r).toFun ((coproductOp ρ1 ρ2 l m (s + 1)).toFun v))
          ((tensorVecSpace k n1 n2).neg ((coproductOp ρ1 ρ2 l m (s + 1)).toFun ((coproductOp ρ1 ρ2 i j r).toFun v))))) =
    (tensorVecSpace k n1 n2).add
      ((coproductOp ρ1 ρ2 l j s).toFun ((coproductOp ρ1 ρ2 i m r).toFun v))
      ((tensorVecSpace k n1 n2).neg ((coproductOp ρ1 ρ2 l j r).toFun ((coproductOp ρ1 ρ2 i m s).toFun v))) := by
  funext p1 p2
  dsimp only [tensorVecSpace]
  rw [coproductOp_comp, coproductOp_comp, coproductOp_comp, coproductOp_comp,
      coproductOp_comp, coproductOp_comp]
  -- Pull out sums over x, y by linearity of all sums
  have hswap6 : ∀ (R S : Nat) (F : Fin 2 → Fin 2 → Fin R → Fin S → Fin n1 → Fin n2 → k),
      finSum 2 (fun a => finSum 2 (fun b => finSum R (fun q1 => finSum S (fun q2 =>
        finSum n1 (fun x => finSum n2 (fun y => F a b q1 q2 x y)))))) =
      finSum n1 (fun x => finSum n2 (fun y =>
        finSum 2 (fun a => finSum 2 (fun b => finSum R (fun q1 => finSum S (fun q2 => F a b q1 q2 x y)))))) := by
    intro R S F
    have h1 : ∀ a b q1,
        finSum S (fun q2 => finSum n1 (fun x => finSum n2 (fun y => F a b q1 q2 x y))) =
        finSum n1 (fun x => finSum n2 (fun y => finSum S (fun q2 => F a b q1 q2 x y))) := by
      intro a b q1; rw [finSum_swap]; apply finSum_congr; intro x; exact finSum_swap S n2 _
    have h2 : ∀ a b,
        finSum R (fun q1 => finSum n1 (fun x => finSum n2 (fun y => finSum S (fun q2 => F a b q1 q2 x y)))) =
        finSum n1 (fun x => finSum n2 (fun y => finSum R (fun q1 => finSum S (fun q2 => F a b q1 q2 x y)))) := by
      intro a b; rw [finSum_swap]; apply finSum_congr; intro x; exact finSum_swap R n2 _
    have h3 : ∀ a,
        finSum 2 (fun b => finSum n1 (fun x => finSum n2 (fun y => finSum R (fun q1 => finSum S (fun q2 => F a b q1 q2 x y))))) =
        finSum n1 (fun x => finSum n2 (fun y => finSum 2 (fun b => finSum R (fun q1 => finSum S (fun q2 => F a b q1 q2 x y))))) := by
      intro a; rw [finSum_swap]; apply finSum_congr; intro x; exact finSum_swap 2 n2 _
    simp only [h1, h2, h3]
    rw [finSum_swap]; apply finSum_congr; intro x; exact finSum_swap 2 n2 _
  rw [hswap6, hswap6, hswap6, hswap6, hswap6, hswap6]
  rw [← finSum_neg, ← finSum_add, ← finSum_neg, ← finSum_add, ← finSum_neg, ← finSum_add, ← finSum_neg, ← finSum_add]
  apply finSum_congr; intro x
  rw [← finSum_neg, ← finSum_add, ← finSum_neg, ← finSum_add, ← finSum_neg, ← finSum_add, ← finSum_neg, ← finSum_add]
  apply finSum_congr; intro y
  -- Now prove the pointwise scalar identity for fixed x, y (factor out v x y)
  let A : Fin 2 → Fin 2 → Nat → Fin 2 → Fin 2 → Nat → k := fun i1 j1 r1 i2 j2 r2 =>
    (ρ1.t i1 j1 r1).toFun ((ρ1.t i2 j2 r2).toFun (stdBasis n1 x)) p1
  let B : Fin 2 → Fin 2 → Nat → Fin 2 → Fin 2 → Nat → k := fun i1 j1 r1 i2 j2 r2 =>
    (ρ2.t i1 j1 r1).toFun ((ρ2.t i2 j2 r2).toFun (stdBasis n2 y)) p2
  have hA_rtt : ∀ (i1 j1 i2 j2 : Fin 2) (r1 r2 : Nat),
      (A i1 j1 (r1 + 1) i2 j2 r2 + -(A i2 j2 r2 i1 j1 (r1 + 1))) +
      -(A i1 j1 r1 i2 j2 (r2 + 1) + -(A i2 j2 (r2 + 1) i1 j1 r1)) =
      A i2 j1 r2 i1 j2 r1 + -(A i2 j1 r1 i1 j2 r2) := by
    intro i1 j1 i2 j2 r1 r2
    exact congrFun (ρ1.rtt i1 j1 i2 j2 r1 r2 (stdBasis n1 x)) p1
  have hB_rtt : ∀ (i1 j1 i2 j2 : Fin 2) (r1 r2 : Nat),
      (B i1 j1 (r1 + 1) i2 j2 r2 + -(B i2 j2 r2 i1 j1 (r1 + 1))) +
      -(B i1 j1 r1 i2 j2 (r2 + 1) + -(B i2 j2 (r2 + 1) i1 j1 r1)) =
      B i2 j1 r2 i1 j2 r1 + -(B i2 j1 r1 i1 j2 r2) := by
    intro i1 j1 i2 j2 r1 r2
    exact congrFun (ρ2.rtt i1 j1 i2 j2 r1 r2 (stdBasis n2 y)) p2
  have hA_zero_comm : ∀ (i1 j1 i2 j2 : Fin 2) (r1 : Nat),
      A i1 j1 0 i2 j2 r1 = A i2 j2 r1 i1 j1 0 := by
    intro i1 j1 i2 j2 r1
    dsimp only [A]
    have h1 := ρ1.t_zero i1 j1 ((ρ1.t i2 j2 r1).toFun (stdBasis n1 x))
    have h2 := ρ1.t_zero i1 j1 (stdBasis n1 x)
    by_cases h : i1 = j1
    · rw [if_pos h] at h1 h2; rw [h1, h2]
    · rw [if_neg h] at h1 h2; rw [h1, h2, linEnd_map_zero]
  have hB_zero_comm : ∀ (i1 j1 i2 j2 : Fin 2) (r1 : Nat),
      B i1 j1 0 i2 j2 r1 = B i2 j2 r1 i1 j1 0 := by
    intro i1 j1 i2 j2 r1
    dsimp only [B]
    have h1 := ρ2.t_zero i1 j1 ((ρ2.t i2 j2 r1).toFun (stdBasis n2 y))
    have h2 := ρ2.t_zero i1 j1 (stdBasis n2 y)
    by_cases h : i1 = j1
    · rw [if_pos h] at h1 h2; rw [h1, h2]
    · rw [if_neg h] at h1 h2; rw [h1, h2, linEnd_map_zero]
  -- Factor out v x y from every term
  -- Helper to normalize swapped (a,b) and (q2,q1) sums
  have hswap_abq : ∀ (R S : Nat) (F : Fin 2 → Fin 2 → Fin R → Fin S → k),
      finSum 2 (fun a => finSum 2 (fun b => finSum S (fun q2 => finSum R (fun q1 => F a b q1 q2)))) =
      finSum 2 (fun a => finSum 2 (fun b => finSum R (fun q1 => finSum S (fun q2 => F b a q1 q2)))) := by
    intro R S F
    rw [finSum_swap 2 2]
    apply finSum_congr; intro a
    apply finSum_congr; intro b
    exact finSum_swap S R _
  -- Factor out v x y from every term
  have hpull : ∀ (R S : Nat) (F : Fin 2 → Fin 2 → Fin R → Fin S → k),
      finSum 2 (fun a => finSum 2 (fun b => finSum R (fun q1 => finSum S (fun q2 => F a b q1 q2 * v x y)))) =
      finSum 2 (fun a => finSum 2 (fun b => finSum R (fun q1 => finSum S (fun q2 => F a b q1 q2)))) * v x y := by
    intro R S F
    simp only [finSum_mul_right]
  change
    ((finSum 2 (fun a => finSum 2 (fun b => finSum (r + 1 + 1) (fun q1 => finSum (s + 1) (fun q2 =>
        A i a q1.val l b q2.val * B a j (r + 1 - q1.val) b m (s - q2.val) * v x y)))) +
      -(finSum 2 (fun a => finSum 2 (fun b => finSum (s + 1) (fun q2 => finSum (r + 1 + 1) (fun q1 =>
        A l a q2.val i b q1.val * B a m (s - q2.val) b j (r + 1 - q1.val) * v x y)))))) +
     -(finSum 2 (fun a => finSum 2 (fun b => finSum (r + 1) (fun q1 => finSum (s + 1 + 1) (fun q2 =>
        A i a q1.val l b q2.val * B a j (r - q1.val) b m (s + 1 - q2.val) * v x y)))) +
       -(finSum 2 (fun a => finSum 2 (fun b => finSum (s + 1 + 1) (fun q2 => finSum (r + 1) (fun q1 =>
        A l a q2.val i b q1.val * B a m (s + 1 - q2.val) b j (r - q1.val) * v x y))))))) =
    finSum 2 (fun a => finSum 2 (fun b => finSum (s + 1) (fun q2 => finSum (r + 1) (fun q1 =>
      A l a q2.val i b q1.val * B a j (s - q2.val) b m (r - q1.val) * v x y)))) +
    -(finSum 2 (fun a => finSum 2 (fun b => finSum (r + 1) (fun q1 => finSum (s + 1) (fun q2 =>
      A l a q1.val i b q2.val * B a j (r - q1.val) b m (s - q2.val) * v x y)))))
  rw [hpull, hpull, hpull, hpull, hpull, hpull]
  rw [← neg_mul, ← right_distrib, ← neg_mul, ← right_distrib, ← neg_mul, ← right_distrib, ← neg_mul, ← right_distrib]
  congr 1
  -- Normalize the 3 sums that are in (q2, q1) order into (q1, q2) order (swapping a and b)
  rw [hswap_abq (r + 1 + 1) (s + 1) (fun a b q1 q2 => A l a q2.val i b q1.val * B a m (s - q2.val) b j (r + 1 - q1.val))]
  rw [hswap_abq (r + 1) (s + 1 + 1) (fun a b q1 q2 => A l a q2.val i b q1.val * B a m (s + 1 - q2.val) b j (r - q1.val))]
  rw [hswap_abq (r + 1) (s + 1) (fun a b q1 q2 => A l a q2.val i b q1.val * B a j (s - q2.val) b m (r - q1.val))]
  -- Define First and Second commutator sums
  let First : Nat → Nat → k := fun R S =>
    finSum 2 (fun a => finSum 2 (fun b => finSum (R + 1) (fun q1 => finSum (S + 1) (fun q2 =>
      (A i a q1.val l b q2.val + -(A l b q2.val i a q1.val)) *
        B a j (R - q1.val) b m (S - q2.val)))))
  let Second : Nat → Nat → k := fun R S =>
    finSum 2 (fun a => finSum 2 (fun b => finSum (R + 1) (fun q1 => finSum (S + 1) (fun q2 =>
      A l b q2.val i a q1.val *
        (B a j (R - q1.val) b m (S - q2.val) + -(B b m (S - q2.val) a j (R - q1.val)))))))
  have hdecomp : ∀ (R S : Nat),
      finSum 2 (fun a => finSum 2 (fun b => finSum (R + 1) (fun q1 => finSum (S + 1) (fun q2 =>
        A i a q1.val l b q2.val * B a j (R - q1.val) b m (S - q2.val))))) +
      -(finSum 2 (fun a => finSum 2 (fun b => finSum (R + 1) (fun q1 => finSum (S + 1) (fun q2 =>
        A l b q2.val i a q1.val * B b m (S - q2.val) a j (R - q1.val)))))) =
      First R S + Second R S := by
    intro R S
    dsimp only [First, Second]
    rw [← finSum_neg, ← finSum_add, ← finSum_add]
    apply finSum_congr; intro a
    rw [← finSum_neg, ← finSum_add, ← finSum_add]
    apply finSum_congr; intro b
    rw [← finSum_neg, ← finSum_add, ← finSum_add]
    apply finSum_congr; intro q1
    rw [← finSum_neg, ← finSum_add, ← finSum_add]
    apply finSum_congr; intro q2
    rw [right_distrib, left_distrib, neg_mul, mul_neg, add_assoc]
    congr 1
    rw [← add_assoc, neg_add_cancel, zero_add]
  rw [hdecomp (r + 1) s, hdecomp r (s + 1)]
  -- Rearrange (F1 + S1) - (F2 + S2) = (F1 - F2) + (S1 - S2)
  have hrearr : ∀ x1 y1 x2 y2 : k, (x1 + y1) + -(x2 + y2) = (x1 + -x2) + (y1 + -y2) := by
    intro x1 y1 x2 y2
    rw [field_neg_add]
    calc (x1 + y1) + (-x2 + -y2) = x1 + (y1 + (-x2 + -y2)) := add_assoc _ _ _
      _ = x1 + ((-x2 + y1) + -y2) := by rw [← add_assoc y1, add_comm y1 (-x2)]
      _ = (x1 + (-x2 + y1)) + -y2 := (add_assoc _ _ _).symm
      _ = ((x1 + -x2) + y1) + -y2 := by rw [← add_assoc x1 (-x2) y1]
      _ = (x1 + -x2) + (y1 + -y2) := add_assoc _ _ _
  rw [hrearr]
  -- Evaluate First (r + 1) s + -(First r (s + 1)) using hA_zero_comm and hA_rtt
  have hFirst : First (r + 1) s + -(First r (s + 1)) =
      finSum 2 (fun a => finSum 2 (fun b => finSum (r + 1) (fun q1 => finSum (s + 1) (fun q2 =>
        A l a q2.val i b q1.val * B a j (r - q1.val) b m (s - q2.val))))) +
      -(finSum 2 (fun a => finSum 2 (fun b => finSum (r + 1) (fun q1 => finSum (s + 1) (fun q2 =>
        A l a q1.val i b q2.val * B a j (r - q1.val) b m (s - q2.val)))))) := by
    have hF1 : First (r + 1) s =
        finSum 2 (fun a => finSum 2 (fun b => finSum (r + 1) (fun q1 => finSum (s + 1) (fun q2 =>
          (A i a (q1.val + 1) l b q2.val + -(A l b q2.val i a (q1.val + 1))) *
            B a j (r - q1.val) b m (s - q2.val))))) := by
      dsimp only [First]
      apply finSum_congr; intro a
      apply finSum_congr; intro b
      rw [finSum_succ_start]
      have h0 : finSum (s + 1) (fun q2 =>
          (A i a 0 l b q2.val + -(A l b q2.val i a 0)) *
            B a j (r + 1 - 0) b m (s - q2.val)) = 0 := by
        rw [finSum_congr _ (fun _ => (0 : k)), finSum_zero]
        intro q2
        rw [hA_zero_comm i a l b q2.val, add_comm, neg_add_cancel, zero_mul]
      rw [h0, zero_add]
      apply finSum_congr; intro q1
      apply finSum_congr; intro q2
      have hsub : r + 1 - (q1.val + 1) = r - q1.val := by omega
      rw [hsub]
    have hF2 : First r (s + 1) =
        finSum 2 (fun a => finSum 2 (fun b => finSum (r + 1) (fun q1 => finSum (s + 1) (fun q2 =>
          (A i a q1.val l b (q2.val + 1) + -(A l b (q2.val + 1) i a q1.val)) *
            B a j (r - q1.val) b m (s - q2.val))))) := by
      dsimp only [First]
      apply finSum_congr; intro a
      apply finSum_congr; intro b
      apply finSum_congr; intro q1
      rw [finSum_succ_start]
      have h0 : (A i a q1.val l b 0 + -(A l b 0 i a q1.val)) *
          B a j (r - q1.val) b m (s + 1 - 0) = 0 := by
        rw [hA_zero_comm l b i a q1.val, add_comm, neg_add_cancel, zero_mul]
      rw [h0, zero_add]
      apply finSum_congr; intro q2
      have hsub : s + 1 - (q2.val + 1) = s - q2.val := by omega
      rw [hsub]
    rw [hF1, hF2]
    rw [← finSum_neg, ← finSum_add, ← finSum_neg, ← finSum_add]
    apply finSum_congr; intro a
    rw [← finSum_neg, ← finSum_add, ← finSum_neg, ← finSum_add]
    apply finSum_congr; intro b
    rw [← finSum_neg, ← finSum_add, ← finSum_neg, ← finSum_add]
    apply finSum_congr; intro q1
    rw [← finSum_neg, ← finSum_add, ← finSum_neg, ← finSum_add]
    apply finSum_congr; intro q2
    rw [← neg_mul, ← right_distrib, hA_rtt i a l b q1.val q2.val, right_distrib, neg_mul]
  -- Evaluate Second (r + 1) s + -(Second r (s + 1)) using hB_zero_comm and hB_rtt
  have hSecond : Second (r + 1) s + -(Second r (s + 1)) =
      finSum 2 (fun a => finSum 2 (fun b => finSum (r + 1) (fun q1 => finSum (s + 1) (fun q2 =>
        A l b q2.val i a q1.val * B b j (s - q2.val) a m (r - q1.val))))) +
      -(finSum 2 (fun a => finSum 2 (fun b => finSum (r + 1) (fun q1 => finSum (s + 1) (fun q2 =>
        A l b q2.val i a q1.val * B b j (r - q1.val) a m (s - q2.val)))))) := by
    have hS1 : Second (r + 1) s =
        finSum 2 (fun a => finSum 2 (fun b => finSum (r + 1) (fun q1 => finSum (s + 1) (fun q2 =>
          A l b q2.val i a q1.val *
            (B a j (r - q1.val + 1) b m (s - q2.val) + -(B b m (s - q2.val) a j (r - q1.val + 1))))))) := by
      dsimp only [Second]
      apply finSum_congr; intro a
      apply finSum_congr; intro b
      rw [finSum_succ]
      have h0 : finSum (s + 1) (fun q2 =>
          A l b q2.val i a (r + 1) *
            (B a j (r + 1 - (r + 1)) b m (s - q2.val) + -(B b m (s - q2.val) a j (r + 1 - (r + 1))))) = 0 := by
        rw [finSum_congr _ (fun _ => (0 : k)), finSum_zero]
        intro q2
        have hz : r + 1 - (r + 1) = 0 := by omega
        rw [hz, hB_zero_comm a j b m (s - q2.val), add_comm, neg_add_cancel, mul_zero]
      rw [h0, add_zero]
      apply finSum_congr; intro q1
      apply finSum_congr; intro q2
      have hsub : r + 1 - q1.val = r - q1.val + 1 := by omega
      rw [hsub]
    have hS2 : Second r (s + 1) =
        finSum 2 (fun a => finSum 2 (fun b => finSum (r + 1) (fun q1 => finSum (s + 1) (fun q2 =>
          A l b q2.val i a q1.val *
            (B a j (r - q1.val) b m (s - q2.val + 1) + -(B b m (s - q2.val + 1) a j (r - q1.val))))))) := by
      dsimp only [Second]
      apply finSum_congr; intro a
      apply finSum_congr; intro b
      apply finSum_congr; intro q1
      rw [finSum_succ]
      have h0 : A l b (s + 1) i a q1.val *
          (B a j (r - q1.val) b m (s + 1 - (s + 1)) + -(B b m (s + 1 - (s + 1)) a j (r - q1.val))) = 0 := by
        have hz : s + 1 - (s + 1) = 0 := by omega
        rw [hz, hB_zero_comm b m a j (r - q1.val), add_comm, neg_add_cancel, mul_zero]
      rw [h0, add_zero]
      apply finSum_congr; intro q2
      have hsub : s + 1 - q2.val = s - q2.val + 1 := by omega
      rw [hsub]
    rw [hS1, hS2]
    rw [← finSum_neg, ← finSum_add, ← finSum_neg, ← finSum_add]
    apply finSum_congr; intro a
    rw [← finSum_neg, ← finSum_add, ← finSum_neg, ← finSum_add]
    apply finSum_congr; intro b
    rw [← finSum_neg, ← finSum_add, ← finSum_neg, ← finSum_add]
    apply finSum_congr; intro q1
    rw [← finSum_neg, ← finSum_add, ← finSum_neg, ← finSum_add]
    apply finSum_congr; intro q2
    rw [← mul_neg, ← left_distrib, hB_rtt a j b m (r - q1.val) (s - q2.val), left_distrib, mul_neg]
  rw [hFirst, hSecond]
  -- Swap a and b in the cancelling cross-term
  have hcancel :
      finSum 2 (fun a => finSum 2 (fun b => finSum (r + 1) (fun q1 => finSum (s + 1) (fun q2 =>
        A l b q2.val i a q1.val * B b j (r - q1.val) a m (s - q2.val))))) =
      finSum 2 (fun a => finSum 2 (fun b => finSum (r + 1) (fun q1 => finSum (s + 1) (fun q2 =>
        A l a q2.val i b q1.val * B a j (r - q1.val) b m (s - q2.val))))) :=
    finSum_swap 2 2 _
  rw [hcancel]
  -- (X + -R2) + (R1 + -X) = R1 + -R2
  let X := finSum 2 (fun a => finSum 2 (fun b => finSum (r + 1) (fun q1 => finSum (s + 1) (fun q2 =>
      A l a q2.val i b q1.val * B a j (r - q1.val) b m (s - q2.val)))))
  let R1 := finSum 2 (fun a => finSum 2 (fun b => finSum (r + 1) (fun q1 => finSum (s + 1) (fun q2 =>
      A l b q2.val i a q1.val * B b j (s - q2.val) a m (r - q1.val)))))
  let R2 := finSum 2 (fun a => finSum 2 (fun b => finSum (r + 1) (fun q1 => finSum (s + 1) (fun q2 =>
      A l a q1.val i b q2.val * B a j (r - q1.val) b m (s - q2.val)))))
  change (X + -R2) + (R1 + -X) = R1 + -R2
  calc (X + -R2) + (R1 + -X) = (X + (-R2 + R1)) + -X := by rw [← add_assoc, add_assoc X]
    _ = (-X + X) + (-R2 + R1) := by rw [add_comm _ (-X), ← add_assoc]
    _ = 0 + (-R2 + R1) := by rw [neg_add_cancel]
    _ = -R2 + R1 := zero_add _
    _ = R1 + -R2 := add_comm _ _

private def coproductRep {n1 n2 : Nat}
    (ρ1 : YangianRep k (finVecSpace k n1))
    (ρ2 : YangianRep k (finVecSpace k n2)) :
    YangianRep k (tensorVecSpace k n1 n2) where
  t := coproductOp ρ1 ρ2
  t_zero := coproductRep_t_zero ρ1 ρ2
  rtt := coproductRep_rtt ρ1 ρ2

private theorem coproductRep_pure {n1 n2 : Nat}
    (ρ1 : YangianRep k (finVecSpace k n1))
    (ρ2 : YangianRep k (finVecSpace k n2))
    (i j : Fin 2) (r : Nat) (v1 : (finVecSpace k n1).Carrier) (v2 : (finVecSpace k n2).Carrier)
    (p1 : Fin n1) (p2 : Fin n2) :
    ((coproductRep ρ1 ρ2).t i j r).toFun (fun x y => v1 x * v2 y) p1 p2 =
    finSum 2 (fun a => finSum (r + 1) (fun q =>
      (ρ1.t i a q.val).toFun v1 p1 * (ρ2.t a j (r - q.val)).toFun v2 p2)) := by
  dsimp only [coproductRep, coproductOp]
  apply finSum_congr; intro a
  apply finSum_congr; intro q
  exact tensorOp_pure _ _ v1 v2 p1 p2

end Part1Coproduct

section Part2Eval

variable {k : Type} [Field k]

private def kpow (a : k) : Nat → k
  | 0 => 1
  | n + 1 => a * kpow a n

private theorem kpow_add (a : k) (r s : Nat) : kpow a (r + s) = kpow a r * kpow a s := by
  induction r with
  | zero => dsimp only [kpow]; rw [Nat.zero_add, one_mul]
  | succ r' ih =>
    rw [Nat.succ_add]
    dsimp only [kpow]
    rw [ih, mul_assoc]

private def evalOp (a : k) (i j : Fin 2) : Nat → LinEnd (finVecSpace k 2)
  | 0 =>
    { toFun := fun v => if i = j then v else (finVecSpace k 2).zero
      map_add := fun x y => by
        by_cases h : i = j
        · simp only [if_pos h]
        · simp only [if_neg h]; exact ((finVecSpace k 2).add_zero _).symm
      map_smul := fun c x => by
        by_cases h : i = j
        · simp only [if_pos h]
        · simp only [if_neg h]; exact (vec_smul_zero (finVecSpace k 2) c).symm }
  | r + 1 =>
    { toFun := fun v p => if p = j then kpow a r * v i else 0
      map_add := fun x y => by
        funext p
        change (if p = j then kpow a r * (x i + y i) else 0) =
          (if p = j then kpow a r * x i else 0) + (if p = j then kpow a r * y i else 0)
        by_cases h : p = j
        · simp only [if_pos h, left_distrib]
        · simp only [if_neg h, add_zero]
      map_smul := fun c x => by
        funext p
        change (if p = j then kpow a r * (c * x i) else 0) =
          c * (if p = j then kpow a r * x i else 0)
        by_cases h : p = j
        · simp only [if_pos h]; rw [← mul_assoc, mul_comm (kpow a r) c, mul_assoc]
        · simp only [if_neg h, mul_zero] }

private theorem evalOp_comp_pos (a : k) (i j l m : Fin 2) (r s : Nat)
    (v : (finVecSpace k 2).Carrier) (p : Fin 2) :
    (evalOp a i j (r + 1)).toFun ((evalOp a l m (s + 1)).toFun v) p =
    if p = j then (if i = m then kpow a (r + s) * v l else 0) else 0 := by
  dsimp only [evalOp]
  by_cases hp : p = j
  · simp only [if_pos hp]
    by_cases him : i = m
    · simp only [if_pos him]; rw [← mul_assoc, ← kpow_add]
    · simp only [if_neg him, mul_zero]
  · simp only [if_neg hp]

private theorem evalOp_zero_pt (a : k) (i j : Fin 2) (v : (finVecSpace k 2).Carrier) (p : Fin 2) :
    (evalOp a i j 0).toFun v p = if i = j then v p else 0 := by
  dsimp only [evalOp]
  by_cases h : i = j
  · simp only [if_pos h]
  · simp only [if_neg h]; rfl

private theorem evalOp_zero_comp (a : k) (i j l m : Fin 2) (s : Nat)
    (v : (finVecSpace k 2).Carrier) (p : Fin 2) :
    (evalOp a i j 0).toFun ((evalOp a l m s).toFun v) p =
    (evalOp a l m s).toFun ((evalOp a i j 0).toFun v) p := by
  dsimp only [evalOp]
  by_cases h : i = j
  · simp only [if_pos h]
  · simp only [if_neg h, linEnd_map_zero]

private def evalRep (a : k) : YangianRep k (finVecSpace k 2) where
  t := evalOp a
  t_zero _ _ _ := rfl
  rtt i j l m r s v := by
    funext p
    change
      (((evalOp a i j (r + 1)).toFun ((evalOp a l m s).toFun v) p +
        -((evalOp a l m s).toFun ((evalOp a i j (r + 1)).toFun v) p)) +
       -((evalOp a i j r).toFun ((evalOp a l m (s + 1)).toFun v) p +
         -((evalOp a l m (s + 1)).toFun ((evalOp a i j r).toFun v) p))) =
      (evalOp a l j s).toFun ((evalOp a i m r).toFun v) p +
      -((evalOp a l j r).toFun ((evalOp a i m s).toFun v) p)
    cases r with
    | zero =>
      cases s with
      | zero =>
        rw [evalOp_zero_comp a l m i j 1 v p, evalOp_zero_comp a i j l m 1 v p]
        rw [add_comm ((evalOp a i j 1).toFun _ p), neg_add_cancel,
            add_comm ((evalOp a l m 1).toFun _ p), neg_add_cancel, neg_zero, add_zero,
            add_comm, neg_add_cancel]
      | succ s' =>
        rw [evalOp_zero_comp a i j l m (s' + 2) v p]
        rw [add_comm ((evalOp a l m (s' + 2)).toFun _ p), neg_add_cancel, neg_zero, add_zero]
        rw [evalOp_comp_pos a i j l m 0 s' v p, evalOp_comp_pos a l m i j s' 0 v p]
        rw [Nat.zero_add, Nat.add_zero]
        rw [evalOp_zero_pt a l j ((evalOp a i m (s' + 1)).toFun v) p]
        have hlj_comp : (evalOp a l j (s' + 1)).toFun ((evalOp a i m 0).toFun v) p =
            if p = j then (if i = m then kpow a s' * v l else 0) else 0 := by
          dsimp only [evalOp]
          by_cases hp : p = j
          · simp only [if_pos hp]
            by_cases him : i = m
            · simp only [if_pos him]
            · simp only [if_neg him]; exact mul_zero _
          · simp only [if_neg hp]
        rw [hlj_comp]
        dsimp only [evalOp]
        by_cases him : i = m <;> by_cases hlj : l = j <;> by_cases hpj : p = j <;> by_cases hpm : p = m <;>
          simp [him, hlj, hpj, hpm]
    | succ r' =>
      cases s with
      | zero =>
        rw [evalOp_zero_comp a l m i j (r' + 2) v p]
        rw [add_comm ((evalOp a i j (r' + 2)).toFun _ p), neg_add_cancel, zero_add]
        rw [evalOp_comp_pos a i j l m r' 0 v p, evalOp_comp_pos a l m i j 0 r' v p]
        rw [Nat.zero_add, Nat.add_zero, field_neg_add, neg_neg, add_comm]
        rw [evalOp_zero_pt a l j ((evalOp a i m (r' + 1)).toFun v) p]
        have hlj_comp : (evalOp a l j (r' + 1)).toFun ((evalOp a i m 0).toFun v) p =
            if p = j then (if i = m then kpow a r' * v l else 0) else 0 := by
          dsimp only [evalOp]
          by_cases hp : p = j
          · simp only [if_pos hp]
            by_cases him : i = m
            · simp only [if_pos him]
            · simp only [if_neg him]; exact mul_zero _
          · simp only [if_neg hp]
        rw [hlj_comp]
        dsimp only [evalOp]
        by_cases him : i = m <;> by_cases hlj : l = j <;> by_cases hpj : p = j <;> by_cases hpm : p = m <;>
          simp [him, hlj, hpj, hpm]
      | succ s' =>
        rw [evalOp_comp_pos a i j l m (r' + 1) s' v p,
            evalOp_comp_pos a l m i j s' (r' + 1) v p,
            evalOp_comp_pos a i j l m r' (s' + 1) v p,
            evalOp_comp_pos a l m i j (s' + 1) r' v p,
            evalOp_comp_pos a l j i m s' r' v p,
            evalOp_comp_pos a l j i m r' s' v p]
        have h1 : r' + 1 + s' = r' + (s' + 1) := by omega
        have h2 : s' + (r' + 1) = s' + 1 + r' := by omega
        have h3 : s' + r' = r' + s' := by omega
        rw [h1, h2, h3]
        rw [add_comm _ (-_), neg_add_cancel, add_comm _ (-_), neg_add_cancel]

private def evalSeries (a : k) : Nat → k
  | 0 => 1
  | r + 1 => kpow a r

private theorem evalRep_hwv (a : k) :
    IsHighestWeightVec (evalRep a) (evalSeries a) (stdBasis 2 0) where
  ne_zero := by
    intro h
    have h0 := congrFun h 0
    dsimp only [stdBasis, finVecSpace] at h0
    rw [if_pos rfl] at h0
    exact field_one_ne_zero h0
  d_zero := rfl
  ann_raise r := by
    funext p
    dsimp only [evalRep, evalOp, stdBasis, finVecSpace]
    have h10 : (1 : Fin 2) ≠ (0 : Fin 2) := by decide
    rw [if_neg h10, mul_zero]
    by_cases hp : p = 0
    · rw [if_pos hp]
    · rw [if_neg hp]
  eig_00 r := by
    cases r with
    | zero =>
      funext p
      dsimp only [evalRep, evalOp, evalSeries]
      rw [if_pos rfl]
      exact (one_mul _).symm
    | succ r' =>
      funext p
      dsimp only [evalRep, evalOp, evalSeries, stdBasis, finVecSpace]
      rw [if_pos rfl, mul_one]
      by_cases hp : p = 0
      · simp only [if_pos hp, mul_one]
      · simp only [if_neg hp, mul_zero]
  eig_11 r := by
    funext p
    dsimp only [evalRep, evalOp, stdBasis, finVecSpace]
    have h10 : (1 : Fin 2) ≠ (0 : Fin 2) := by decide
    rw [if_neg h10, mul_zero]
    by_cases hp : p = 1
    · rw [if_pos hp]
    · rw [if_neg hp]

private def cauchyProd (d1 d2 : Nat → k) (r : Nat) : k :=
  finSum (r + 1) (fun q => d1 q.val * d2 (r - q.val))

private theorem cauchyProd_zero (d1 d2 : Nat → k) :
    cauchyProd d1 d2 0 = d1 0 * d2 0 := by
  dsimp only [cauchyProd]
  rw [finSum_succ]
  dsimp only [finSum]
  rw [zero_add]

private theorem cauchyProd_eval_rec (d : Nat → k) (a : k) (r : Nat) :
    cauchyProd d (evalSeries a) (r + 1) + -(a * cauchyProd d (evalSeries a) r) =
    d (r + 1) + (1 + -a) * d r := by
  dsimp only [cauchyProd]
  rw [finSum_succ]
  have hlast : d (r + 1) * evalSeries a (r + 1 - (r + 1)) = d (r + 1) := by
    have hz : r + 1 - (r + 1) = 0 := by omega
    rw [hz]; dsimp only [evalSeries]; exact mul_one _
  rw [hlast]
  have hfirst : finSum (r + 1) (fun q : Fin (r + 1) => d q.val * evalSeries a (r + 1 - q.val)) =
      finSum r (fun q : Fin r => a * (d q.val * evalSeries a (r - q.val))) + d r := by
    rw [finSum_succ]
    congr 1
    · apply finSum_congr; intro q
      have hpos : r + 1 - q.val = (r - q.val - 1) + 2 := by omega
      have hpos2 : r - q.val = (r - q.val - 1) + 1 := by omega
      rw [hpos, hpos2]
      change d q.val * (a * kpow a (r - q.val - 1)) = a * (d q.val * kpow a (r - q.val - 1))
      rw [← mul_assoc, mul_comm (d q.val) a, mul_assoc]
    · have h1 : r + 1 - r = 1 := by omega
      rw [h1]; dsimp only [evalSeries, kpow]; exact mul_one _
  rw [hfirst]
  rw [finSum_succ (fun q : Fin (r + 1) => d q.val * evalSeries a (r - q.val))]
  have hlast2 : d r * evalSeries a (r - r) = d r := by
    have hz : r - r = 0 := by omega
    rw [hz]; dsimp only [evalSeries]; exact mul_one _
  rw [hlast2, left_distrib, ← finSum_mul_left, field_neg_add]
  rw [right_distrib, one_mul, neg_mul]
  let S := finSum r (fun q : Fin r => a * (d q.val * evalSeries a (r - q.val)))
  change ((S + d r) + d (r + 1)) + (-S + -(a * d r)) = d (r + 1) + (d r + -(a * d r))
  calc ((S + d r) + d (r + 1)) + (-S + -(a * d r))
      = (S + (d r + d (r + 1))) + (-S + -(a * d r)) := by rw [add_assoc S (d r) (d (r + 1))]
    _ = ((S + -S) + (d r + d (r + 1))) + -(a * d r) := by
          rw [← add_assoc, add_assoc S (d r + d (r + 1)) (-S), add_comm (d r + d (r + 1)) (-S),
              ← add_assoc S (-S)]
    _ = (0 + (d r + d (r + 1))) + -(a * d r) := by rw [add_comm S (-S), neg_add_cancel]
    _ = (d (r + 1) + d r) + -(a * d r) := by rw [zero_add, add_comm (d r)]
    _ = d (r + 1) + (d r + -(a * d r)) := add_assoc _ _ _

-- Flatten tensorVecSpace k n1 2 to finVecSpace k (n1 * 2)
private def packVec {n1 : Nat} (M : (tensorVecSpace k n1 2).Carrier) :
    (finVecSpace k (n1 * 2)).Carrier :=
  fun idx => M ⟨idx.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩ ⟨idx.val % 2, Nat.mod_lt _ (by omega)⟩

private def unpackVec {n1 : Nat} (v : (finVecSpace k (n1 * 2)).Carrier) :
    (tensorVecSpace k n1 2).Carrier :=
  fun x y => v ⟨x.val * 2 + y.val, by omega⟩

private theorem pack_unpack {n1 : Nat} (v : (finVecSpace k (n1 * 2)).Carrier) :
    packVec (unpackVec v) = v := by
  funext idx
  dsimp only [packVec, unpackVec]
  congr 1; apply Fin.ext; dsimp only []; omega

private theorem unpack_pack {n1 : Nat} (M : (tensorVecSpace k n1 2).Carrier) :
    unpackVec (packVec M) = M := by
  funext x y
  dsimp only [packVec, unpackVec]
  have h1 : (⟨(x.val * 2 + y.val) / 2, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin n1) = x :=
    Fin.ext (by dsimp only []; omega)
  have h2 : (⟨(x.val * 2 + y.val) % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2) = y :=
    Fin.ext (by dsimp only []; omega)
  rw [h1, h2]

private def flattenOp {n1 : Nat} (L : LinEnd (tensorVecSpace k n1 2)) :
    LinEnd (finVecSpace k (n1 * 2)) where
  toFun v := packVec (L.toFun (unpackVec v))
  map_add x y := by
    funext idx
    have hadd : unpackVec ((finVecSpace k (n1 * 2)).add x y) =
        (tensorVecSpace k n1 2).add (unpackVec x) (unpackVec y) := rfl
    rw [hadd, L.map_add]; rfl
  map_smul c x := by
    funext idx
    have hsm : unpackVec ((finVecSpace k (n1 * 2)).smul c x) =
        (tensorVecSpace k n1 2).smul c (unpackVec x) := rfl
    rw [hsm, L.map_smul]; rfl

private def flattenRep {n1 : Nat} (ρ : YangianRep k (tensorVecSpace k n1 2)) :
    YangianRep k (finVecSpace k (n1 * 2)) where
  t i j r := flattenOp (ρ.t i j r)
  t_zero i j v := by
    dsimp only [flattenOp]
    rw [ρ.t_zero]
    by_cases h : i = j
    · simp only [if_pos h, pack_unpack]
    · simp only [if_neg h]; rfl
  rtt i j l m r s v := by
    funext idx
    have hcomp : ∀ (L1 L2 : LinEnd (tensorVecSpace k n1 2)) (w : (finVecSpace k (n1 * 2)).Carrier),
        (flattenOp L1).toFun ((flattenOp L2).toFun w) =
        packVec (L1.toFun (L2.toFun (unpackVec w))) := by
      intro L1 L2 w; dsimp only [flattenOp]; rw [unpack_pack]
    have hr := congrFun (congrFun (ρ.rtt i j l m r s (unpackVec v))
      ⟨idx.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩)
      ⟨idx.val % 2, Nat.mod_lt _ (by omega)⟩
    dsimp only [finVecSpace, tensorVecSpace] at hr ⊢
    rw [hcomp, hcomp, hcomp, hcomp, hcomp, hcomp]
    exact hr

private theorem coproduct_flatten_hwv {n1 : Nat} (hn1 : 0 < n1)
    (ρ1 : YangianRep k (finVecSpace k n1))
    (d1 : Nat → k) (a : k)
    (h1 : IsHighestWeightVec ρ1 d1 (stdBasis n1 ⟨0, hn1⟩)) :
    IsHighestWeightVec (flattenRep (coproductRep ρ1 (evalRep a)))
      (cauchyProd d1 (evalSeries a)) (stdBasis (n1 * 2) ⟨0, by omega⟩) := by
  have hv_unpack : unpackVec (stdBasis (n1 * 2) ⟨0, by omega⟩ : (finVecSpace k (n1 * 2)).Carrier) =
      fun x y => stdBasis n1 ⟨0, hn1⟩ x * stdBasis 2 0 y := by
    funext x y
    dsimp only [unpackVec, stdBasis]
    by_cases hx : x = ⟨0, hn1⟩
    · subst hx
      by_cases hy : y = 0
      · subst hy
        have h0 : (⟨0 * 2 + (0 : Fin 2).val, by omega⟩ : Fin (n1 * 2)) = ⟨0, by omega⟩ := Fin.ext rfl
        rw [if_pos h0, if_pos rfl, if_pos rfl, mul_one]
      · have hyne : y.val ≠ 0 := fun hv => hy (Fin.ext hv)
        have hne : (⟨0 * 2 + y.val, by omega⟩ : Fin (n1 * 2)) ≠ ⟨0, by omega⟩ := by
          intro h; have hv := congrArg Fin.val h; dsimp only [] at hv; omega
        rw [if_neg hne, if_pos rfl, if_neg hy, mul_zero]
    · have hxne : x.val ≠ 0 := fun hv => hx (Fin.ext hv)
      have hne : (⟨x.val * 2 + y.val, by omega⟩ : Fin (n1 * 2)) ≠ ⟨0, by omega⟩ := by
        intro h; have hv := congrArg Fin.val h; dsimp only [] at hv; omega
      rw [if_neg hne, if_neg hx, zero_mul]
  have h2 := evalRep_hwv a
  have h10_1 : ∀ q : Nat, (ρ1.t 1 0 q).toFun (stdBasis n1 ⟨0, hn1⟩) =
      (finVecSpace k n1).zero := by
    intro q
    cases q with
    | zero =>
      rw [ρ1.t_zero]
      have hne : (1 : Fin 2) ≠ (0 : Fin 2) := by decide
      rw [if_neg hne]
    | succ q' => exact h1.ann_raise q'
  have h10_2 : ∀ q : Nat, ((evalRep a).t 1 0 q).toFun (stdBasis 2 0) =
      (finVecSpace k 2).zero := by
    intro q
    cases q with
    | zero =>
      rw [(evalRep a).t_zero]
      have hne : (1 : Fin 2) ≠ (0 : Fin 2) := by decide
      rw [if_neg hne]
    | succ q' => exact h2.ann_raise q'
  refine
    { ne_zero := by
        intro h
        have h0 := congrFun h ⟨0, by omega⟩
        dsimp only [stdBasis, finVecSpace] at h0
        rw [if_pos rfl] at h0
        exact field_one_ne_zero h0
      d_zero := by rw [cauchyProd_zero, h1.d_zero]; exact one_mul 1
      ann_raise := fun r => by
        funext idx
        dsimp only [flattenRep, flattenOp, packVec]
        rw [hv_unpack, coproductRep_pure]
        rw [finSum_congr _ (fun _ => (0 : k)), finSum_zero]; rfl
        intro b
        rw [finSum_congr _ (fun _ => (0 : k)), finSum_zero]
        intro q
        by_cases hb : b = 0
        · subst hb; rw [h10_1 q.val]; exact zero_mul _
        · have hb1 : b = 1 := by
            apply Fin.ext; have := b.isLt; have h0 : b.val ≠ 0 := fun h => hb (Fin.ext h); omega
          subst hb1; rw [h10_2 (r + 1 - q.val)]; exact mul_zero _
      eig_00 := fun r => by
        funext idx
        dsimp only [flattenRep, flattenOp, packVec]
        rw [hv_unpack, coproductRep_pure]
        rw [finSum_succ, finSum_succ, finSum_zero_eq, zero_add]
        change (finSum (r + 1) (fun q =>
            (ρ1.t 0 0 q.val).toFun (stdBasis n1 ⟨0, hn1⟩)
              ⟨idx.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩ *
            ((evalRep a).t 0 0 (r - q.val)).toFun (stdBasis 2 0)
              ⟨idx.val % 2, Nat.mod_lt _ (by omega)⟩)) +
          (finSum (r + 1) (fun q =>
            (ρ1.t 0 1 q.val).toFun (stdBasis n1 ⟨0, hn1⟩)
              ⟨idx.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩ *
            ((evalRep a).t 1 0 (r - q.val)).toFun (stdBasis 2 0)
              ⟨idx.val % 2, Nat.mod_lt _ (by omega)⟩)) =
          (finVecSpace k (n1 * 2)).smul (cauchyProd d1 (evalSeries a) r) (stdBasis (n1 * 2) ⟨0, by omega⟩) idx
        have hb1 : finSum (r + 1) (fun q =>
            (ρ1.t 0 1 q.val).toFun (stdBasis n1 ⟨0, hn1⟩)
              ⟨idx.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩ *
            ((evalRep a).t 1 0 (r - q.val)).toFun (stdBasis 2 0)
              ⟨idx.val % 2, Nat.mod_lt _ (by omega)⟩) = 0 := by
          rw [finSum_congr _ (fun _ => (0 : k)), finSum_zero]
          intro q; rw [h10_2 (r - q.val)]; exact mul_zero _
        rw [hb1, add_zero]
        have hterm : finSum (r + 1) (fun q =>
            (ρ1.t 0 0 q.val).toFun (stdBasis n1 ⟨0, hn1⟩)
              ⟨idx.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩ *
            ((evalRep a).t 0 0 (r - q.val)).toFun (stdBasis 2 0)
              ⟨idx.val % 2, Nat.mod_lt _ (by omega)⟩) =
            finSum (r + 1) (fun q =>
              (d1 q.val * evalSeries a (r - q.val)) *
              (stdBasis n1 ⟨0, hn1⟩ ⟨idx.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩ *
               stdBasis 2 0 ⟨idx.val % 2, Nat.mod_lt _ (by omega)⟩)) := by
          apply finSum_congr; intro q
          rw [h1.eig_00 q.val, h2.eig_00 (r - q.val)]
          dsimp only [finVecSpace]
          calc (d1 q.val * stdBasis n1 ⟨0, hn1⟩ ⟨idx.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩) *
                (evalSeries a (r - q.val) * stdBasis 2 0 ⟨idx.val % 2, Nat.mod_lt _ (by omega)⟩)
              = d1 q.val * (stdBasis n1 ⟨0, hn1⟩ ⟨idx.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩ *
                (evalSeries a (r - q.val) * stdBasis 2 0 ⟨idx.val % 2, Nat.mod_lt _ (by omega)⟩)) :=
                  mul_assoc _ _ _
            _ = d1 q.val * (evalSeries a (r - q.val) *
                (stdBasis n1 ⟨0, hn1⟩ ⟨idx.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩ *
                 stdBasis 2 0 ⟨idx.val % 2, Nat.mod_lt _ (by omega)⟩)) := by
                  rw [← mul_assoc (stdBasis n1 _ _), mul_comm (stdBasis n1 _ _) (evalSeries a _), mul_assoc]
            _ = (d1 q.val * evalSeries a (r - q.val)) *
                (stdBasis n1 ⟨0, hn1⟩ ⟨idx.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩ *
                 stdBasis 2 0 ⟨idx.val % 2, Nat.mod_lt _ (by omega)⟩) :=
                  (mul_assoc _ _ _).symm
        rw [hterm, finSum_mul_right]
        have hbasis : stdBasis (k := k) n1 ⟨0, hn1⟩ ⟨idx.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩ *
            stdBasis (k := k) 2 0 ⟨idx.val % 2, Nat.mod_lt _ (by omega)⟩ =
            stdBasis (k := k) (n1 * 2) ⟨0, by omega⟩ idx := by
          have := congrFun (congrFun hv_unpack ⟨idx.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩)
            ⟨idx.val % 2, Nat.mod_lt _ (by omega)⟩
          have hpu := congrFun (pack_unpack (k := k) (stdBasis (n1 * 2) ⟨0, by omega⟩ : (finVecSpace k (n1 * 2)).Carrier)) idx
          dsimp only [packVec] at hpu
          rw [← this, hpu]
        rw [hbasis]; rfl
      eig_11 := fun r => by
        funext idx
        dsimp only [flattenRep, flattenOp, packVec]
        rw [hv_unpack, coproductRep_pure]
        rw [finSum_congr _ (fun _ => (0 : k)), finSum_zero]; rfl
        intro b
        rw [finSum_congr _ (fun _ => (0 : k)), finSum_zero]
        intro q
        by_cases hb : b = 0
        · subst hb; rw [h10_1 q.val]; exact zero_mul _
        · have hb1 : b = 1 := by
            apply Fin.ext; have := b.isLt; have h0 : b.val ≠ 0 := fun h => hb (Fin.ext h); omega
          subst hb1
          cases hqv : q.val with
          | zero =>
            have hr1 : r + 1 - 0 = r + 1 := by omega
            rw [hr1, h2.eig_11 r]; exact mul_zero _
          | succ q' =>
            rw [h1.eig_11 q']; exact zero_mul _ }

-- Binomial and polynomial helper lemmas
private theorem binom_gt {n m : Nat} (h : n < m) : binom n m = 0 := by
  induction n generalizing m with
  | zero => cases m with | zero => omega | succ m' => rfl
  | succ n' ih =>
    cases m with
    | zero => omega
    | succ m' =>
      dsimp only [binom]
      rw [ih (by omega), ih (by omega)]

private theorem binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    dsimp only [binom]
    rw [ih, binom_gt (by omega)]

private theorem binom_succ_self (n : Nat) : binom (n + 1) n = n + 1 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    have hstep : binom (m + 2) (m + 1) = binom (m + 1) m + binom (m + 1) (m + 1) := rfl
    rw [hstep, ih, binom_self (m + 1)]

private theorem polyAdd_length (p q : List k) :
    (polyAdd p q).length = max p.length q.length := by
  induction p generalizing q with
  | nil => simp [polyAdd]
  | cons a p ih =>
    cases q with
    | nil => simp [polyAdd]
    | cons b q => simp [polyAdd, ih q]

private theorem polyAdd_getD (p q : List k) (i : Nat) :
    (polyAdd p q).getD i 0 = p.getD i 0 + q.getD i 0 := by
  induction p generalizing q i with
  | nil => simp [polyAdd]
  | cons a p ih =>
    cases q with
    | nil => simp [polyAdd]
    | cons b q =>
      cases i with
      | zero => simp [polyAdd]
      | succ i' => exact ih q i'

private theorem list_map_getD (f : k → k) (hf : f 0 = 0) (p : List k) (i : Nat) :
    (p.map f).getD i 0 = f (p.getD i 0) := by
  induction p generalizing i with
  | nil => simp [hf]
  | cons a p ih =>
    cases i with
    | zero => simp
    | succ i' => exact ih i'

private theorem list_getLast_eq_getD (p : List k) (n : Nat) (hlen : p.length = n + 1) :
    p.getLast? = some (p.getD n 0) := by
  induction p generalizing n with
  | nil => cases hlen
  | cons a t ih =>
    cases t with
    | nil =>
      have hn : n = 0 := by simp at hlen; omega
      subst hn; rfl
    | cons b t' =>
      cases n with
      | zero => simp at hlen
      | succ n' =>
        have hlen' : (b :: t').length = n' + 1 := by
          have h1 : (a :: b :: t').length = (b :: t').length + 1 := rfl
          omega
        exact ih n' hlen'

private theorem polyMulLin_length (p : List k) (a : k) :
    (polyMulLin p a).length = p.length + 1 := by
  dsimp only [polyMulLin]
  rw [polyAdd_length]
  simp only [List.length_cons, List.length_map]
  omega

private theorem polyMulLin_getD (p : List k) (a : k) (j : Nat) :
    (polyMulLin p a).getD j 0 =
    (if j = 0 then 0 else p.getD (j - 1) 0) + -(a * p.getD j 0) := by
  dsimp only [polyMulLin]
  rw [polyAdd_getD]
  rw [list_map_getD (fun c => -(a * c)) (by rw [mul_zero, neg_zero])]
  cases j with
  | zero => simp
  | succ j' => simp

private theorem polyMulLin_getLast (p : List k) (a : k) (N : Nat)
    (hlen : p.length = N + 1) (hlast : p.getLast? = some 1) :
    (polyMulLin p a).getLast? = some 1 := by
  have hlen' : (polyMulLin p a).length = (N + 1) + 1 := by rw [polyMulLin_length, hlen]
  rw [list_getLast_eq_getD _ (N + 1) hlen']
  rw [polyMulLin_getD]
  have hne : N + 1 ≠ 0 := by omega
  rw [if_neg hne]
  have hpN : p.getD N 0 = 1 := by
    have h1 := list_getLast_eq_getD p N hlen
    rw [hlast] at h1
    exact (Option.some.inj h1).symm
  have hpN1 : p.getD (N + 1) 0 = 0 := by
    have : N + 1 ≥ p.length := by omega
    simp [List.getD, List.getElem?_eq_none this]
  have hsub : N + 1 - 1 = N := by omega
  rw [hsub, hpN, hpN1, mul_zero, neg_zero, add_zero]

private theorem list_getD_ge_len (p : List k) (j : Nat) (h : p.length ≤ j) :
    p.getD j 0 = 0 := by
  simp [List.getD, List.getElem?_eq_none h]

private theorem isDrinfeldPoly_step (N : Nat) (p : List k) (d : Nat → k) (a : k)
    (hD : IsDrinfeldPoly N p d) :
    IsDrinfeldPoly (N + 1) (polyMulLin p a) (cauchyProd d (evalSeries a)) := by
  rcases hD with ⟨hd0, hlen, hlast, hpos, hneg⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [cauchyProd_zero, hd0]; exact one_mul 1
  · rw [polyMulLin_length, hlen]
  · exact polyMulLin_getLast p a N hlen hlast
  · -- Non-negative powers 0 <= m <= N + 1
    intro m hm
    by_cases hmN1 : m = N + 1
    · subst hmN1
      have hz : N + 1 - (N + 1) + 1 = 1 := by omega
      rw [hz, finSum_succ, finSum_succ]
      dsimp only [finSum]
      rw [zero_add, zero_add, Nat.add_zero, cauchyProd_zero, hd0, one_mul, binom_self]
      have h1 : ((1 : Nat) : k) = 1 := Nat.cast_one
      rw [h1]; rfl
    · have hmN : m ≤ N := by omega
      have hlen_sub : N + 1 - m + 1 = (N - m + 1) + 1 := by omega
      have hcast : ∀ (n1 n2 : Nat) (hn : n1 = n2) (F : Nat → k),
          finSum n1 (fun r => F r.val) = finSum n2 (fun r => F r.val) := by
        intro n1 n2 hn F; subst hn; rfl
      have hLHS : finSum (N + 1 - m + 1) (fun r =>
          (polyMulLin p a).getD (m + r.val) 0 * cauchyProd d (evalSeries a) r.val) =
          (if m = 0 then (0 : k) else p.getD (m - 1) 0 * 1) +
          finSum (N - m + 1) (fun r => p.getD (m + r.val) 0 * d (r.val + 1)) +
          (1 + -a) * finSum (N - m + 1) (fun r => p.getD (m + r.val) 0 * d r.val) := by
        have hexp : finSum (N + 1 - m + 1) (fun r =>
            (polyMulLin p a).getD (m + r.val) 0 * cauchyProd d (evalSeries a) r.val) =
            finSum (N + 1 - m + 1) (fun r =>
              (if m + r.val = 0 then 0 else p.getD (m + r.val - 1) 0) * cauchyProd d (evalSeries a) r.val) +
            -(a * finSum (N + 1 - m + 1) (fun r => p.getD (m + r.val) 0 * cauchyProd d (evalSeries a) r.val)) := by
          rw [← finSum_mul_left, ← finSum_neg, ← finSum_add]
          apply finSum_congr; intro r
          rw [polyMulLin_getD, right_distrib, neg_mul, mul_assoc]
        rw [hexp]
        have hfirst : finSum (N + 1 - m + 1) (fun r =>
            (if m + r.val = 0 then 0 else p.getD (m + r.val - 1) 0) * cauchyProd d (evalSeries a) r.val) =
            (if m = 0 then 0 else p.getD (m - 1) 0 * 1) +
            finSum (N - m + 1) (fun r => p.getD (m + r.val) 0 * cauchyProd d (evalSeries a) (r.val + 1)) := by
          rw [hcast _ _ hlen_sub (fun r => (if m + r = 0 then 0 else p.getD (m + r - 1) 0) * cauchyProd d (evalSeries a) r)]
          rw [finSum_succ_start]
          refine congrArg₂ (· + ·) ?_ ?_
          · rw [Nat.add_zero, cauchyProd_zero, hd0, one_mul]
            by_cases hm0 : m = 0
            · simp only [if_pos hm0, zero_mul]
            · simp only [if_neg hm0]; rfl
          · apply finSum_congr; intro r
            have hne : m + (r.val + 1) ≠ 0 := by omega
            have hsub : m + (r.val + 1) - 1 = m + r.val := by omega
            rw [if_neg hne, hsub]
        have hsecond : finSum (N + 1 - m + 1) (fun r => p.getD (m + r.val) 0 * cauchyProd d (evalSeries a) r.val) =
            finSum (N - m + 1) (fun r => p.getD (m + r.val) 0 * cauchyProd d (evalSeries a) r.val) := by
          rw [hcast _ _ hlen_sub (fun r => p.getD (m + r) 0 * cauchyProd d (evalSeries a) r)]
          rw [finSum_succ]
          have hlast0 : p.getD (m + (N - m + 1)) 0 = 0 := list_getD_ge_len p _ (by omega)
          rw [hlast0, zero_mul, add_zero]
        rw [hfirst, hsecond, add_assoc]
        rw [add_assoc (if m = 0 then (0 : k) else p.getD (m - 1) 0 * 1)]
        congr 1
        rw [← finSum_mul_left, ← finSum_neg, ← finSum_add, ← finSum_mul_left, ← finSum_add]
        apply finSum_congr; intro r
        have hrec := cauchyProd_eval_rec d a r.val
        calc p.getD (m + r.val) 0 * cauchyProd d (evalSeries a) (r.val + 1) +
              -(a * (p.getD (m + r.val) 0 * cauchyProd d (evalSeries a) r.val))
            = p.getD (m + r.val) 0 * (cauchyProd d (evalSeries a) (r.val + 1) +
                -(a * cauchyProd d (evalSeries a) r.val)) := by
              rw [left_distrib, mul_neg, ← mul_assoc a, mul_comm a (p.getD (m + r.val) 0), mul_assoc]
          _ = p.getD (m + r.val) 0 * (d (r.val + 1) + (1 + -a) * d r.val) := by rw [hrec]
          _ = p.getD (m + r.val) 0 * d (r.val + 1) + (1 + -a) * (p.getD (m + r.val) 0 * d r.val) := by
              rw [left_distrib, ← mul_assoc, mul_comm (p.getD (m + r.val) 0) (1 + -a), mul_assoc]
      rw [hLHS]
      have hRHS : finSum (N + 1 - m + 1) (fun t =>
          (polyMulLin p a).getD (m + t.val) 0 * (binom (m + t.val) m : k)) =
          (if m = 0 then (0 : k) else p.getD (m - 1) 0 * (binom (m - 1) (m - 1) : k)) +
          finSum (N - m + 1) (fun t => p.getD (m + t.val) 0 * (binom (m + t.val + 1) m : k)) +
          -(a * finSum (N - m + 1) (fun t => p.getD (m + t.val) 0 * (binom (m + t.val) m : k))) := by
        have hexp : finSum (N + 1 - m + 1) (fun t =>
            (polyMulLin p a).getD (m + t.val) 0 * (binom (m + t.val) m : k)) =
            finSum (N + 1 - m + 1) (fun t =>
              (if m + t.val = 0 then 0 else p.getD (m + t.val - 1) 0) * (binom (m + t.val) m : k)) +
            -(a * finSum (N + 1 - m + 1) (fun t => p.getD (m + t.val) 0 * (binom (m + t.val) m : k))) := by
          rw [← finSum_mul_left, ← finSum_neg, ← finSum_add]
          apply finSum_congr; intro t
          rw [polyMulLin_getD, right_distrib, neg_mul, mul_assoc]
        rw [hexp]
        have hfirst : finSum (N + 1 - m + 1) (fun t =>
            (if m + t.val = 0 then 0 else p.getD (m + t.val - 1) 0) * (binom (m + t.val) m : k)) =
            (if m = 0 then 0 else p.getD (m - 1) 0 * (binom (m - 1) (m - 1) : k)) +
            finSum (N - m + 1) (fun t => p.getD (m + t.val) 0 * (binom (m + t.val + 1) m : k)) := by
          rw [hcast _ _ hlen_sub (fun t => (if m + t = 0 then 0 else p.getD (m + t - 1) 0) * (binom (m + t) m : k))]
          rw [finSum_succ_start]
          refine congrArg₂ (· + ·) ?_ ?_
          · rw [Nat.add_zero, binom_self]
            by_cases hm0 : m = 0
            · simp only [if_pos hm0, zero_mul]
            · simp only [if_neg hm0, binom_self]
          · apply finSum_congr; intro t
            have hne : m + (t.val + 1) ≠ 0 := by omega
            have hsub : m + (t.val + 1) - 1 = m + t.val := by omega
            have hadd : m + (t.val + 1) = m + t.val + 1 := by omega
            rw [if_neg hne, hsub, hadd]
        have hsecond : finSum (N + 1 - m + 1) (fun t => p.getD (m + t.val) 0 * (binom (m + t.val) m : k)) =
            finSum (N - m + 1) (fun t => p.getD (m + t.val) 0 * (binom (m + t.val) m : k)) := by
          rw [hcast _ _ hlen_sub (fun t => p.getD (m + t) 0 * (binom (m + t) m : k))]
          rw [finSum_succ]
          have hlast0 : p.getD (m + (N - m + 1)) 0 = 0 := list_getD_ge_len p _ (by omega)
          rw [hlast0, zero_mul, add_zero]
        rw [hfirst, hsecond]
      rw [hRHS]
      cases m with
      | zero =>
        rw [if_pos rfl, if_pos rfl, zero_add, zero_add]
        have hneg1 : finSum (N - 0 + 1) (fun r => p.getD (0 + r.val) 0 * d (r.val + 1)) = 0 := by
          have h := hneg 1 (by omega)
          calc finSum (N - 0 + 1) (fun r => p.getD (0 + r.val) 0 * d (r.val + 1))
              = finSum (N + 1) (fun j => p.getD j.val 0 * d (j.val + 1)) := by
                apply finSum_congr; intro r; rw [Nat.zero_add]
            _ = 0 := h
        rw [hneg1, zero_add]
        have hpos0 := hpos 0 (by omega)
        rw [hpos0]
        have hbin0 : ∀ n : Nat, binom n 0 = 1 := fun n => by cases n <;> rfl
        have hsum_eq : finSum (N - 0 + 1) (fun t => p.getD (0 + t.val) 0 * (binom (0 + t.val + 1) 0 : k)) =
            finSum (N - 0 + 1) (fun t => p.getD (0 + t.val) 0 * (binom (0 + t.val) 0 : k)) :=
          finSum_congr _ _ (fun t => by rw [hbin0, hbin0])
        rw [hsum_eq, right_distrib, one_mul, neg_mul]
      | succ m' =>
        have hne : m' + 1 ≠ 0 := by omega
        rw [if_neg hne, if_neg hne]
        have hsub1 : m' + 1 - 1 = m' := by omega
        rw [hsub1]
        have hpos_m := hpos (m' + 1) hmN
        have hpos_m' := hpos m' (by omega)
        have hjoin_lhs : p.getD m' 0 * 1 +
            finSum (N - (m' + 1) + 1) (fun r => p.getD (m' + 1 + r.val) 0 * d (r.val + 1)) =
            finSum (N - m' + 1) (fun r => p.getD (m' + r.val) 0 * d r.val) := by
          have hlen_m' : N - m' + 1 = (N - (m' + 1) + 1) + 1 := by omega
          symm
          rw [hcast _ _ hlen_m' (fun r => p.getD (m' + r) 0 * d r), finSum_succ_start]
          rw [Nat.add_zero, hd0]
          congr 1; apply finSum_congr; intro r
          have hadd : m' + (r.val + 1) = m' + 1 + r.val := by omega
          rw [hadd]
        rw [hjoin_lhs, hpos_m', hpos_m]
        have hjoin_rhs : finSum (N - m' + 1) (fun t => p.getD (m' + t.val) 0 * (binom (m' + t.val) m' : k)) =
            p.getD m' 0 * (binom m' m' : k) +
            finSum (N - (m' + 1) + 1) (fun t => p.getD (m' + 1 + t.val) 0 * (binom (m' + 1 + t.val) m' : k)) := by
          have hlen_m' : N - m' + 1 = (N - (m' + 1) + 1) + 1 := by omega
          rw [hcast _ _ hlen_m' (fun t => p.getD (m' + t) 0 * (binom (m' + t) m' : k)), finSum_succ_start]
          rw [Nat.add_zero]
          congr 1; apply finSum_congr; intro t
          have hadd : m' + (t.val + 1) = m' + 1 + t.val := by omega
          rw [hadd]
        rw [hjoin_rhs, right_distrib, one_mul, neg_mul, ← add_assoc, add_assoc (p.getD m' 0 * (binom m' m' : k))]
        congr 1
        congr 1
        rw [← finSum_add]
        apply finSum_congr; intro t
        rw [← left_distrib]
        congr 1
        have hpascal : binom (m' + 1 + t.val + 1) (m' + 1) =
            binom (m' + 1 + t.val) m' + binom (m' + 1 + t.val) (m' + 1) := rfl
        rw [hpascal, Nat.cast_add]
  · -- Negative powers r >= 1
    intro r hr
    have hexp : finSum (N + 1 + 1) (fun j =>
        (polyMulLin p a).getD j.val 0 * cauchyProd d (evalSeries a) (j.val + r)) =
        finSum (N + 1 + 1) (fun j =>
          (if j.val = 0 then 0 else p.getD (j.val - 1) 0) * cauchyProd d (evalSeries a) (j.val + r)) +
        -(a * finSum (N + 1 + 1) (fun j => p.getD j.val 0 * cauchyProd d (evalSeries a) (j.val + r))) := by
      rw [← finSum_mul_left, ← finSum_neg, ← finSum_add]
      apply finSum_congr; intro j
      rw [polyMulLin_getD, right_distrib, neg_mul, mul_assoc]
    rw [hexp]
    rw [finSum_succ_start (fun j : Fin (N + 1 + 1) =>
      (if j.val = 0 then 0 else p.getD (j.val - 1) 0) * cauchyProd d (evalSeries a) (j.val + r))]
    rw [if_pos rfl, zero_mul, zero_add]
    rw [finSum_succ (fun j : Fin (N + 1 + 1) => p.getD j.val 0 * cauchyProd d (evalSeries a) (j.val + r))]
    rw [list_getD_ge_len p (N + 1) (by omega), zero_mul, add_zero]
    rw [← finSum_mul_left, ← finSum_neg, ← finSum_add]
    have hcombine : finSum (N + 1) (fun j : Fin (N + 1) =>
        (if j.val + 1 = 0 then 0 else p.getD (j.val + 1 - 1) 0) * cauchyProd d (evalSeries a) (j.val + 1 + r) +
        -(a * (p.getD j.val 0 * cauchyProd d (evalSeries a) (j.val + r)))) =
        finSum (N + 1) (fun j => p.getD j.val 0 * d (j.val + (r + 1))) +
        (1 + -a) * finSum (N + 1) (fun j => p.getD j.val 0 * d (j.val + r)) := by
      rw [← finSum_mul_left, ← finSum_add]
      apply finSum_congr; intro j
      have hne : j.val + 1 ≠ 0 := by omega
      have hsub : j.val + 1 - 1 = j.val := by omega
      have hadd1 : j.val + 1 + r = (j.val + r) + 1 := by omega
      have hadd2 : j.val + (r + 1) = (j.val + r) + 1 := by omega
      rw [if_neg hne, hsub, hadd1, hadd2]
      have hrec := cauchyProd_eval_rec d a (j.val + r)
      calc p.getD j.val 0 * cauchyProd d (evalSeries a) (j.val + r + 1) +
            -(a * (p.getD j.val 0 * cauchyProd d (evalSeries a) (j.val + r)))
          = p.getD j.val 0 * (cauchyProd d (evalSeries a) (j.val + r + 1) +
              -(a * cauchyProd d (evalSeries a) (j.val + r))) := by
            rw [left_distrib, mul_neg, ← mul_assoc a, mul_comm a (p.getD j.val 0), mul_assoc]
        _ = p.getD j.val 0 * (d (j.val + r + 1) + (1 + -a) * d (j.val + r)) := by rw [hrec]
        _ = p.getD j.val 0 * d (j.val + r + 1) + (1 + -a) * (p.getD j.val 0 * d (j.val + r)) := by
            rw [left_distrib, ← mul_assoc, mul_comm (p.getD j.val 0) (1 + -a), mul_assoc]
    rw [hcombine, hneg (r + 1) (by omega), hneg r hr, mul_zero, add_zero]

private def trivRep : YangianRep k (finVecSpace k 1) where
  t i j r :=
    { toFun := fun v => if r = 0 then (if i = j then v else (finVecSpace k 1).zero) else (finVecSpace k 1).zero
      map_add := fun x y => by
        by_cases hr : r = 0
        · by_cases hij : i = j
          · simp only [if_pos hr, if_pos hij]
          · simp only [if_pos hr, if_neg hij]; exact ((finVecSpace k 1).add_zero _).symm
        · simp only [if_neg hr]; exact ((finVecSpace k 1).add_zero _).symm
      map_smul := fun c x => by
        by_cases hr : r = 0
        · by_cases hij : i = j
          · simp only [if_pos hr, if_pos hij]
          · simp only [if_pos hr, if_neg hij]; exact (vec_smul_zero (finVecSpace k 1) c).symm
        · simp only [if_neg hr]; exact (vec_smul_zero (finVecSpace k 1) c).symm }
  t_zero i j v := by dsimp only []; rw [if_pos rfl]
  rtt i j l m r s v := by
    funext p
    change
      (((if r + 1 = 0 then (if i = j then (if s = 0 then (if l = m then v else (finVecSpace k 1).zero) else (finVecSpace k 1).zero) else (finVecSpace k 1).zero) else (finVecSpace k 1).zero) p +
        -((if s = 0 then (if l = m then (if r + 1 = 0 then (if i = j then v else (finVecSpace k 1).zero) else (finVecSpace k 1).zero) else (finVecSpace k 1).zero) else (finVecSpace k 1).zero) p)) +
       -((if r = 0 then (if i = j then (if s + 1 = 0 then (if l = m then v else (finVecSpace k 1).zero) else (finVecSpace k 1).zero) else (finVecSpace k 1).zero) else (finVecSpace k 1).zero) p +
         -((if s + 1 = 0 then (if l = m then (if r = 0 then (if i = j then v else (finVecSpace k 1).zero) else (finVecSpace k 1).zero) else (finVecSpace k 1).zero) else (finVecSpace k 1).zero) p))) =
      (if s = 0 then (if l = j then (if r = 0 then (if i = m then v else (finVecSpace k 1).zero) else (finVecSpace k 1).zero) else (finVecSpace k 1).zero) else (finVecSpace k 1).zero) p +
      -((if r = 0 then (if l = j then (if s = 0 then (if i = m then v else (finVecSpace k 1).zero) else (finVecSpace k 1).zero) else (finVecSpace k 1).zero) else (finVecSpace k 1).zero) p)
    have hr1 : r + 1 ≠ 0 := by omega
    have hs1 : s + 1 ≠ 0 := by omega
    simp only [if_neg hr1, if_neg hs1]
    cases r with
    | zero =>
      cases s with
      | zero =>
        by_cases hij : i = j <;> by_cases hlm : l = m <;> by_cases hlj : l = j <;> by_cases him : i = m <;>
          simp [hij, hlm, hlj, him, finVecSpace]
      | succ s' =>
        simp only [if_neg (by omega : s' + 1 ≠ 0)]
        by_cases hij : i = j <;> simp [hij, finVecSpace]
    | succ r' =>
      simp only [if_neg (by omega : r' + 1 ≠ 0)]
      cases s with
      | zero =>
        by_cases hlm : l = m <;> by_cases hlj : l = j <;> simp [hlm, hlj, finVecSpace]
      | succ s' =>
        simp only [if_neg (by omega : s' + 1 ≠ 0)]
        simp [finVecSpace]

private def trivSeries : Nat → k
  | 0 => 1
  | _ + 1 => 0

private theorem trivRep_hwv :
    IsHighestWeightVec (trivRep (k := k)) trivSeries (stdBasis 1 ⟨0, by omega⟩) where
  ne_zero := by
    intro h
    have h0 := congrFun h ⟨0, by omega⟩
    dsimp only [stdBasis, finVecSpace] at h0
    rw [if_pos rfl] at h0
    exact field_one_ne_zero h0
  d_zero := rfl
  ann_raise r := by dsimp only [trivRep]; exact if_neg (by omega)
  eig_00 r := by
    cases r with
    | zero =>
      dsimp only [trivRep, trivSeries]
      rw [if_pos rfl, if_pos rfl, (finVecSpace k 1).one_smul]
    | succ r' =>
      dsimp only [trivRep, trivSeries]
      rw [if_neg (by omega), vec_zero_smul]
  eig_11 r := by dsimp only [trivRep]; exact if_neg (by omega)

private theorem trivSeries_drinfeld (a : Fin 0 → k) :
    IsDrinfeldPoly 0 (splitPoly 0 a) (trivSeries (k := k)) := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · intro m hm
    have hm0 : m = 0 := by omega
    subst hm0
    rw [finSum_succ, finSum_succ, finSum_zero_eq, finSum_zero_eq]
    dsimp only [splitPoly, trivSeries, binom]
    simp [List.getD]
    exact Nat.cast_one.symm
  · intro r hr
    cases r with
    | zero => omega
    | succ r' =>
      rw [finSum_succ]
      dsimp only [splitPoly, finSum, trivSeries]
      simp [List.getD]

private theorem exists_eval_tensor_rep (N : Nat) (a : Fin N → k) :
    ∃ (ρW : YangianRep k (finVecSpace k (2 ^ N))) (d : Nat → k),
      IsHighestWeightVec ρW d (stdBasis (2 ^ N) ⟨0, Nat.two_pow_pos N⟩) ∧
      IsDrinfeldPoly N (splitPoly N a) d := by
  induction N with
  | zero =>
    exact ⟨trivRep, trivSeries, trivRep_hwv, trivSeries_drinfeld a⟩
  | succ N' ih =>
    rcases ih (fun i => a ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) with ⟨ρPrev, dPrev, hHW, hDr⟩
    refine ⟨flattenRep (coproductRep ρPrev (evalRep (a ⟨N', Nat.lt_succ_self N'⟩))),
      cauchyProd dPrev (evalSeries (a ⟨N', Nat.lt_succ_self N'⟩)), ?_, ?_⟩
    · exact coproduct_flatten_hwv (Nat.two_pow_pos N') ρPrev dPrev
        (a ⟨N', Nat.lt_succ_self N'⟩) hHW
    · exact isDrinfeldPoly_step N' _ dPrev (a ⟨N', Nat.lt_succ_self N'⟩) hDr

end Part2Eval

section Part3Singular

variable {k : Type} [Field k]

private theorem drinfeld_d1 {N : Nat} {p : List k} {d : Nat → k}
    (hD : IsDrinfeldPoly N p d) :
    d 1 = (N : k) := by
  rcases hD with ⟨hd0, hlen, hlast, hpos, hneg⟩
  have hpN : p.getD N 0 = 1 := by
    have h1 := list_getLast_eq_getD p N hlen
    rw [hlast] at h1
    exact (Option.some.inj h1).symm
  cases N with
  | zero =>
    have hn := hneg 1 (by omega)
    rw [finSum_succ] at hn
    dsimp only [finSum] at hn
    rw [zero_add, Nat.zero_add, hpN, one_mul] at hn
    rw [Nat.cast_zero]; exact hn
  | succ M =>
    have hp := hpos M (by omega)
    have hsub : M + 1 - M + 1 = 2 := by omega
    have hcast : ∀ (n1 n2 : Nat) (hn : n1 = n2) (F : Nat → k),
        finSum n1 (fun r => F r.val) = finSum n2 (fun r => F r.val) := by
      intro n1 n2 hn F; subst hn; rfl
    rw [hcast _ _ hsub (fun r => p.getD (M + r) 0 * d r),
        hcast _ _ hsub (fun t => p.getD (M + t) 0 * (binom (M + t) M : k))] at hp
    rw [finSum_succ, finSum_succ, finSum_succ, finSum_succ] at hp
    dsimp only [finSum] at hp
    rw [zero_add, zero_add, Nat.add_zero, hd0, hpN, one_mul, binom_self, binom_succ_self] at hp
    have h1 : ((1 : Nat) : k) = 1 := Nat.cast_one
    rw [h1, one_mul] at hp
    have hcancel : ∀ x y z : k, x + y = x + z → y = z := by
      intro x y z h
      calc y = 0 + y := (zero_add y).symm
        _ = (-x + x) + y := by rw [neg_add_cancel]
        _ = -x + (x + y) := add_assoc _ _ _
        _ = -x + (x + z) := by rw [h]
        _ = (-x + x) + z := (add_assoc _ _ _).symm
        _ = 0 + z := by rw [neg_add_cancel]
        _ = z := zero_add z
    exact hcancel _ _ _ hp

private theorem hwv_raise_lower {V : VecSpace k} {ρ : YangianRep k V}
    {d : Nat → k} {v0 : V.Carrier}
    (hHW : IsHighestWeightVec ρ d v0) :
    ∀ (r m : Nat),
      (ρ.t 1 0 (r + 1)).toFun ((ρ.t 0 1 (m + 1)).toFun v0) =
      V.smul (d (r + m + 1)) v0 := by
  intro r
  induction r with
  | zero =>
    intro m
    have hrtt := ρ.rtt 1 0 0 1 0 (m + 1) v0
    have h10_0 : ∀ w, (ρ.t 1 0 0).toFun w = V.zero := fun w => by
      rw [ρ.t_zero]; exact if_neg (by decide)
    have h00_0 : ∀ w, (ρ.t 0 0 0).toFun w = w := fun w => by
      rw [ρ.t_zero]; exact if_pos rfl
    have h11_0 : ∀ w, (ρ.t 1 1 0).toFun w = w := fun w => by
      rw [ρ.t_zero]; exact if_pos rfl
    rw [hHW.ann_raise 0, linEnd_map_zero, vec_neg_zero, V.add_zero,
        h10_0, h10_0, linEnd_map_zero, vec_neg_zero, V.add_zero, vec_neg_zero, V.add_zero,
        h11_0, hHW.eig_00 (m + 1), hHW.eig_11 m, h00_0, vec_neg_zero, V.add_zero] at hrtt
    have h0m : 0 + m + 1 = m + 1 := by omega
    rw [h0m]
    exact hrtt
  | succ r' ih =>
    intro m
    have hrtt := ρ.rtt 1 0 0 1 (r' + 1) (m + 1) v0
    rw [hHW.ann_raise (r' + 1), linEnd_map_zero, vec_neg_zero, V.add_zero,
        hHW.ann_raise r', linEnd_map_zero, vec_neg_zero, V.add_zero,
        hHW.eig_11 r', linEnd_map_zero, hHW.eig_11 m, linEnd_map_zero, vec_neg_zero, V.add_zero] at hrtt
    have hstep : (ρ.t 1 0 (r' + 2)).toFun ((ρ.t 0 1 (m + 1)).toFun v0) =
        (ρ.t 1 0 (r' + 1)).toFun ((ρ.t 0 1 (m + 2)).toFun v0) := by
      calc (ρ.t 1 0 (r' + 2)).toFun ((ρ.t 0 1 (m + 1)).toFun v0)
          = V.add ((ρ.t 1 0 (r' + 2)).toFun ((ρ.t 0 1 (m + 1)).toFun v0)) V.zero := (V.add_zero _).symm
        _ = V.add ((ρ.t 1 0 (r' + 2)).toFun ((ρ.t 0 1 (m + 1)).toFun v0))
              (V.add (V.neg ((ρ.t 1 0 (r' + 1)).toFun ((ρ.t 0 1 (m + 2)).toFun v0)))
                ((ρ.t 1 0 (r' + 1)).toFun ((ρ.t 0 1 (m + 2)).toFun v0))) := by
              rw [V.neg_add_cancel]
        _ = V.add V.zero ((ρ.t 1 0 (r' + 1)).toFun ((ρ.t 0 1 (m + 2)).toFun v0)) := by
              rw [← V.add_assoc, hrtt]
        _ = _ := V.zero_add _
    rw [hstep, ih (m + 1)]
    have hidx : r' + (m + 1) + 1 = r' + 1 + m + 1 := by omega
    rw [hidx]

private theorem singular_vector_annihilated {V : VecSpace k} {ρ : YangianRep k V}
    {d : Nat → k} {v0 : V.Carrier} {N : Nat} {p : List k}
    (hHW : IsHighestWeightVec ρ d v0) (hD : IsDrinfeldPoly N p d) (s r : Nat) :
    (ρ.t 1 0 (r + 1)).toFun
      (vecFinSum V (N + 1) (fun j =>
        V.smul (p.getD j.val 0) ((ρ.t 0 1 (s + j.val + 1)).toFun v0))) =
    V.zero := by
  rw [vecFinSum_map_linEnd]
  have hcongr : vecFinSum V (N + 1) (fun j =>
      (ρ.t 1 0 (r + 1)).toFun
        (V.smul (p.getD j.val 0) ((ρ.t 0 1 (s + j.val + 1)).toFun v0))) =
      vecFinSum V (N + 1) (fun j =>
        V.smul (p.getD j.val 0 * d (j.val + (r + s + 1))) v0) := by
    apply vecFinSum_congr; intro j
    rw [(ρ.t 1 0 (r + 1)).map_smul, hwv_raise_lower hHW r (s + j.val), ← V.mul_smul]
    have hidx : r + (s + j.val) + 1 = j.val + (r + s + 1) := by omega
    rw [hidx]
  rw [hcongr, vecFinSum_smul_right, hD.2.2.2.2 (r + s + 1) (by omega), vec_zero_smul]

end Part3Singular


section Part4FiniteDim

variable {k : Type} [Field k]

-- 4.1 Uniqueness of highest-weight series from Drinfeld polynomial
private theorem drinfeld_unique {N : Nat} {p : List k} {d1 d2 : Nat → k}
    (h1 : IsDrinfeldPoly N p d1) (h2 : IsDrinfeldPoly N p d2) :
    ∀ r : Nat, d1 r = d2 r := by
  rcases h1 with ⟨hd10, hlen, hlast, hpos1, hneg1⟩
  rcases h2 with ⟨hd20, _, _, hpos2, hneg2⟩
  have hpN : p.getD N 0 = 1 := by
    have h := list_getLast_eq_getD p N hlen
    rw [hlast] at h
    exact (Option.some.inj h).symm
  have hcancel : ∀ x y z : k, x + y = x + z → y = z := by
    intro x y z h
    calc y = 0 + y := (zero_add y).symm
      _ = (-x + x) + y := by rw [neg_add_cancel]
      _ = -x + (x + y) := add_assoc _ _ _
      _ = -x + (x + z) := by rw [h]
      _ = (-x + x) + z := (add_assoc _ _ _).symm
      _ = 0 + z := by rw [neg_add_cancel]
      _ = z := zero_add z
  have hstrong : ∀ r : Nat, ∀ q : Nat, q < r → d1 q = d2 q := by
    intro r
    induction r with
    | zero => intro q hq; omega
    | succ r' ih =>
      intro q hq
      by_cases hqr : q < r'
      · exact ih q hqr
      · have hqeq : q = r' := by omega
        subst hqeq
        cases q with
        | zero => rw [hd10, hd20]
        | succ m =>
          by_cases hmN : m + 1 ≤ N
          · have heq : finSum (N - (N - (m + 1)) + 1) (fun t => p.getD (N - (m + 1) + t.val) 0 * d1 t.val) =
                finSum (N - (N - (m + 1)) + 1) (fun t => p.getD (N - (m + 1) + t.val) 0 * d2 t.val) := by
              rw [hpos1 (N - (m + 1)) (by omega), hpos2 (N - (m + 1)) (by omega)]
            have hsub : N - (N - (m + 1)) + 1 = m + 1 + 1 := by omega
            have hcast : ∀ (n1 n2 : Nat) (hn : n1 = n2) (F : Nat → k),
                finSum n1 (fun t => F t.val) = finSum n2 (fun t => F t.val) := by
              intro n1 n2 hn F; subst hn; rfl
            rw [hcast _ _ hsub (fun t => p.getD (N - (m + 1) + t) 0 * d1 t),
                hcast _ _ hsub (fun t => p.getD (N - (m + 1) + t) 0 * d2 t)] at heq
            rw [finSum_succ (fun t : Fin (m + 1 + 1) => p.getD (N - (m + 1) + t.val) 0 * d1 t.val),
                finSum_succ (fun t : Fin (m + 1 + 1) => p.getD (N - (m + 1) + t.val) 0 * d2 t.val)] at heq
            have hpref : finSum (m + 1) (fun i : Fin (m + 1) => p.getD (N - (m + 1) + i.val) 0 * d1 i.val) =
                finSum (m + 1) (fun i : Fin (m + 1) => p.getD (N - (m + 1) + i.val) 0 * d2 i.val) := by
              apply finSum_congr; intro i
              rw [ih i.val i.isLt]
            rw [hpref] at heq
            have hlast_eq := hcancel _ _ _ heq
            have hidx : N - (m + 1) + (m + 1) = N := by omega
            rw [hidx, hpN, one_mul, one_mul] at hlast_eq
            exact hlast_eq
          · let s := m + 1 - N
            have hs : 1 ≤ s := by omega
            have heq : finSum (N + 1) (fun j => p.getD j.val 0 * d1 (j.val + s)) =
                finSum (N + 1) (fun j => p.getD j.val 0 * d2 (j.val + s)) := by
              rw [hneg1 s hs, hneg2 s hs]
            rw [finSum_succ, finSum_succ] at heq
            have hpref : finSum N (fun j : Fin N => p.getD j.val 0 * d1 (j.val + s)) =
                finSum N (fun j : Fin N => p.getD j.val 0 * d2 (j.val + s)) := by
              apply finSum_congr; intro j
              rw [ih (j.val + s) (by omega)]
            rw [hpref] at heq
            have hlast_eq := hcancel _ _ _ heq
            have hidx : N + s = m + 1 := by omega
            rw [hpN, one_mul, one_mul, hidx] at hlast_eq
            exact hlast_eq
  intro r
  exact hstrong (r + 1) r (by omega)

-- 4.2 Free algebra on Yangian generators
private abbrev YGen := Fin 2 × Fin 2 × Nat
private abbrev YWord := List YGen
private abbrev YAlg (k : Type) := List (k × YWord)

private def actWord {V : VecSpace k} (ρ : YangianRep k V) : YWord → V.Carrier → V.Carrier
  | [], v => v
  | g :: w, v => (ρ.t g.1 g.2.1 g.2.2).toFun (actWord ρ w v)

private theorem actWord_append {V : VecSpace k} (ρ : YangianRep k V)
    (w1 w2 : YWord) (v : V.Carrier) :
    actWord ρ (w1 ++ w2) v = actWord ρ w1 (actWord ρ w2 v) := by
  induction w1 with
  | nil => rfl
  | cons g w1' ih => dsimp only [List.cons_append, actWord]; rw [ih]

private theorem actWord_zero {V : VecSpace k} (ρ : YangianRep k V) (w : YWord) :
    actWord ρ w V.zero = V.zero := by
  induction w with
  | nil => rfl
  | cons g w' ih => dsimp only [actWord]; rw [ih, linEnd_map_zero]

private theorem actWord_add {V : VecSpace k} (ρ : YangianRep k V) (w : YWord) (x y : V.Carrier) :
    actWord ρ w (V.add x y) = V.add (actWord ρ w x) (actWord ρ w y) := by
  induction w with
  | nil => rfl
  | cons g w' ih => dsimp only [actWord]; rw [ih, (ρ.t g.1 g.2.1 g.2.2).map_add]

private theorem actWord_smul {V : VecSpace k} (ρ : YangianRep k V) (w : YWord) (c : k) (x : V.Carrier) :
    actWord ρ w (V.smul c x) = V.smul c (actWord ρ w x) := by
  induction w with
  | nil => rfl
  | cons g w' ih => dsimp only [actWord]; rw [ih, (ρ.t g.1 g.2.1 g.2.2).map_smul]

private def actAlg {V : VecSpace k} (ρ : YangianRep k V) : YAlg k → V.Carrier → V.Carrier
  | [], _ => V.zero
  | (c, w) :: xs, v => V.add (V.smul c (actWord ρ w v)) (actAlg ρ xs v)

private theorem actAlg_zero {V : VecSpace k} (ρ : YangianRep k V) (x : YAlg k) :
    actAlg ρ x V.zero = V.zero := by
  induction x with
  | nil => rfl
  | cons p xs ih =>
    dsimp only [actAlg]
    rw [actWord_zero, vec_smul_zero, ih, V.add_zero]

private theorem actAlg_append {V : VecSpace k} (ρ : YangianRep k V)
    (x y : YAlg k) (v : V.Carrier) :
    actAlg ρ (x ++ y) v = V.add (actAlg ρ x v) (actAlg ρ y v) := by
  induction x with
  | nil => dsimp only [List.nil_append, actAlg]; exact (V.zero_add _).symm
  | cons p xs ih =>
    dsimp only [List.cons_append, actAlg]
    rw [ih, V.add_assoc]

private def algScale (c : k) (x : YAlg k) : YAlg k :=
  x.map (fun p => (c * p.1, p.2))

private theorem actAlg_scale {V : VecSpace k} (ρ : YangianRep k V)
    (c : k) (x : YAlg k) (v : V.Carrier) :
    actAlg ρ (algScale c x) v = V.smul c (actAlg ρ x v) := by
  induction x with
  | nil => dsimp only [algScale, List.map, actAlg]; exact (vec_smul_zero V c).symm
  | cons p xs ih =>
    change V.add (V.smul (c * p.1) (actWord ρ p.2 v)) (actAlg ρ (algScale c xs) v) =
      V.smul c (V.add (V.smul p.1 (actWord ρ p.2 v)) (actAlg ρ xs v))
    rw [ih, V.smul_add, V.mul_smul]

private def algMulWord (w : YWord) (x : YAlg k) : YAlg k :=
  x.map (fun p => (p.1, w ++ p.2))

private theorem actAlg_mulWord {V : VecSpace k} (ρ : YangianRep k V)
    (w : YWord) (x : YAlg k) (v : V.Carrier) :
    actAlg ρ (algMulWord w x) v = actWord ρ w (actAlg ρ x v) := by
  induction x with
  | nil => dsimp only [algMulWord, List.map, actAlg]; exact (actWord_zero ρ w).symm
  | cons p xs ih =>
    change V.add (V.smul p.1 (actWord ρ (w ++ p.2) v)) (actAlg ρ (algMulWord w xs) v) =
      actWord ρ w (V.add (V.smul p.1 (actWord ρ p.2 v)) (actAlg ρ xs v))
    rw [ih, actWord_append, actWord_add, actWord_smul]

private def algMul (x y : YAlg k) : YAlg k :=
  x.foldr (fun p acc => algScale p.1 (algMulWord p.2 y) ++ acc) []

private theorem actAlg_mul {V : VecSpace k} (ρ : YangianRep k V)
    (x y : YAlg k) (v : V.Carrier) :
    actAlg ρ (algMul x y) v = actAlg ρ x (actAlg ρ y v) := by
  induction x with
  | nil => rfl
  | cons p xs ih =>
    dsimp only [algMul, List.foldr, actAlg]
    rw [actAlg_append, actAlg_scale, actAlg_mulWord]
    exact congrArg (V.add (V.smul p.1 (actWord ρ p.2 (actAlg ρ y v)))) ih

private def algFinSum : (n : Nat) → (Fin n → YAlg k) → YAlg k
  | 0, _ => []
  | n + 1, f => algFinSum n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ++ f ⟨n, Nat.lt_succ_self n⟩

private theorem actAlg_finSum {V : VecSpace k} (ρ : YangianRep k V) {n : Nat}
    (f : Fin n → YAlg k) (v : V.Carrier) :
    actAlg ρ (algFinSum n f) v = vecFinSum V n (fun i => actAlg ρ (f i) v) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    dsimp only [algFinSum, vecFinSum]
    rw [actAlg_append, ih]

-- 4.3 Universal PBW reduction onto lowering monomials
private def lowWord (rs : List Nat) : YWord :=
  rs.map (fun r => ((0 : Fin 2), (1 : Fin 2), r))

private abbrev LowElem (k : Type) := List (k × List Nat)

private def lowToAlg (L : LowElem k) : YAlg k :=
  L.map (fun p => (p.1, lowWord p.2))

private def lowScale (c : k) (L : LowElem k) : LowElem k :=
  L.map (fun p => (c * p.1, p.2))

private def lowPrepend (r : Nat) (L : LowElem k) : LowElem k :=
  L.map (fun p => (p.1, r :: p.2))

omit [Field k] in
private theorem lowToAlg_append (L1 L2 : LowElem k) :
    lowToAlg (L1 ++ L2) = lowToAlg L1 ++ lowToAlg L2 :=
  List.map_append

private theorem lowToAlg_scale (c : k) (L : LowElem k) :
    lowToAlg (lowScale c L) = algScale c (lowToAlg L) := by
  induction L with
  | nil => rfl
  | cons p Ls ih =>
    dsimp only [lowToAlg, lowScale, algScale, List.map]
    exact congrArg _ ih

omit [Field k] in
private theorem lowToAlg_prepend (r : Nat) (L : LowElem k) :
    lowToAlg (lowPrepend r L) = algMulWord [((0 : Fin 2), (1 : Fin 2), r)] (lowToAlg L) := by
  induction L with
  | nil => rfl
  | cons p Ls ih =>
    dsimp only [lowToAlg, lowPrepend, algMulWord, lowWord, List.map, List.cons_append, List.nil_append]
    exact congrArg _ ih

private theorem actAlg_low_prepend {V : VecSpace k} (ρ : YangianRep k V)
    (r : Nat) (L : LowElem k) (v : V.Carrier) :
    actAlg ρ (lowToAlg (lowPrepend r L)) v =
    (ρ.t 0 1 r).toFun (actAlg ρ (lowToAlg L) v) := by
  rw [lowToAlg_prepend, actAlg_mulWord]; rfl

-- Helper vector algebra for solving RTT commutators:
-- (a - b) - (c - d) = e - f  =>  a = c + b - d + e - f
private theorem vec_solve_rtt_1 (V : VecSpace k) (a b c d e f : V.Carrier)
    (h : V.add (V.add a (V.neg b)) (V.neg (V.add c (V.neg d))) = V.add e (V.neg f)) :
    a = V.add (V.add (V.add (V.add c b) (V.neg d)) e) (V.neg f) := by
  have h1 : V.add a (V.neg (V.add (V.add b c) (V.neg d))) = V.add e (V.neg f) := by
    rw [vec_neg_add, vec_neg_neg] at h
    rw [vec_neg_add, vec_neg_add, vec_neg_neg]
    calc V.add a (V.add (V.add (V.neg b) (V.neg c)) d)
        = V.add a (V.add (V.neg b) (V.add (V.neg c) d)) := by rw [V.add_assoc]
      _ = V.add (V.add a (V.neg b)) (V.add (V.neg c) d) := (V.add_assoc _ _ _).symm
      _ = V.add e (V.neg f) := h
  calc a = V.add a V.zero := (V.add_zero a).symm
    _ = V.add a (V.add (V.neg (V.add (V.add b c) (V.neg d))) (V.add (V.add b c) (V.neg d))) := by
          rw [V.neg_add_cancel]
    _ = V.add (V.add a (V.neg (V.add (V.add b c) (V.neg d)))) (V.add (V.add b c) (V.neg d)) :=
          (V.add_assoc _ _ _).symm
    _ = V.add (V.add e (V.neg f)) (V.add (V.add b c) (V.neg d)) := by rw [h1]
    _ = V.add (V.add (V.add c b) (V.neg d)) (V.add e (V.neg f)) := by
          rw [V.add_comm (V.add e (V.neg f)), V.add_comm b c]
    _ = V.add (V.add (V.add (V.add c b) (V.neg d)) e) (V.neg f) := (V.add_assoc _ _ _).symm

-- (d - c) - (b - a) = e - f  =>  a = c - d + b + e - f
private theorem vec_solve_rtt_2 (V : VecSpace k) (a b c d e f : V.Carrier)
    (h : V.add (V.add d (V.neg c)) (V.neg (V.add b (V.neg a))) = V.add e (V.neg f)) :
    a = V.add (V.add (V.add (V.add c (V.neg d)) b) e) (V.neg f) := by
  have h1 : V.add a (V.neg (V.add (V.add c (V.neg d)) b)) = V.add e (V.neg f) := by
    rw [vec_neg_add, vec_neg_neg] at h
    rw [vec_neg_add, vec_neg_add, vec_neg_neg]
    calc V.add a (V.add (V.add (V.neg c) d) (V.neg b))
        = V.add a (V.add (V.add d (V.neg c)) (V.neg b)) := by rw [V.add_comm (V.neg c) d]
      _ = V.add (V.add d (V.neg c)) (V.add (V.neg b) a) := by
            rw [V.add_comm a, V.add_assoc, V.add_comm (V.neg b) a]
      _ = V.add e (V.neg f) := h
  calc a = V.add a V.zero := (V.add_zero a).symm
    _ = V.add a (V.add (V.neg (V.add (V.add c (V.neg d)) b)) (V.add (V.add c (V.neg d)) b)) := by
          rw [V.neg_add_cancel]
    _ = V.add (V.add a (V.neg (V.add (V.add c (V.neg d)) b))) (V.add (V.add c (V.neg d)) b) :=
          (V.add_assoc _ _ _).symm
    _ = V.add (V.add e (V.neg f)) (V.add (V.add c (V.neg d)) b) := by rw [h1]
    _ = V.add (V.add (V.add c (V.neg d)) b) (V.add e (V.neg f)) := V.add_comm _ _
    _ = V.add (V.add (V.add (V.add c (V.neg d)) b) e) (V.neg f) := (V.add_assoc _ _ _).symm

-- Step 1: reduce00 (t 0 0 s on lowWord rs)
private def reduce00 (d : Nat → k) : List Nat → Nat → LowElem k
  | [], s => [(d s, [])]
  | r :: rs', 0 => [(1, r :: rs')]
  | r :: rs', s + 1 =>
      reduce00 d ((r + 1) :: rs') s ++
      lowScale (-1) (lowPrepend (r + 1) (reduce00 d rs' s)) ++
      lowPrepend r (reduce00 d rs' (s + 1)) ++
      lowPrepend s (reduce00 d rs' r) ++
      lowScale (-1) (lowPrepend r (reduce00 d rs' s))
termination_by rs s => (rs.length, s)

private theorem actAlg_reduce00 {V : VecSpace k} {ρ : YangianRep k V}
    {d : Nat → k} {v0 : V.Carrier} (hHW : IsHighestWeightVec ρ d v0) :
    ∀ (rs : List Nat) (s : Nat),
      (ρ.t 0 0 s).toFun (actWord ρ (lowWord rs) v0) =
      actAlg ρ (lowToAlg (reduce00 d rs s)) v0 := by
  intro rs
  induction rs with
  | nil =>
    intro s
    rw [reduce00]
    dsimp only [lowWord, actWord, lowToAlg, List.map, actAlg]
    rw [V.add_zero]
    exact hHW.eig_00 s
  | cons r rs' ih =>
    intro s
    induction s generalizing r with
    | zero =>
      rw [reduce00]
      dsimp only [lowToAlg, List.map, actAlg]
      rw [V.add_zero, V.one_smul, ρ.t_zero 0 0, if_pos rfl]
    | succ s' ihs =>
      rw [reduce00]
      simp only [lowToAlg_append, actAlg_append, lowToAlg_scale, actAlg_scale,
                 actAlg_low_prepend, ← vec_neg_eq_neg_one_smul]
      rw [← ihs (r + 1), ← ih s', ← ih (s' + 1), ← ih r]
      have hrtt := ρ.rtt 0 1 0 0 r s' (actWord ρ (lowWord rs') v0)
      exact vec_solve_rtt_2 V _ _ _ _ _ _ hrtt

private def reduce00Low (d : Nat → k) (s : Nat) (L : LowElem k) : LowElem k :=
  L.foldr (fun p acc => lowScale p.1 (reduce00 d p.2 s) ++ acc) []

private theorem actAlg_reduce00Low {V : VecSpace k} {ρ : YangianRep k V}
    {d : Nat → k} {v0 : V.Carrier} (hHW : IsHighestWeightVec ρ d v0)
    (s : Nat) (L : LowElem k) :
    (ρ.t 0 0 s).toFun (actAlg ρ (lowToAlg L) v0) =
    actAlg ρ (lowToAlg (reduce00Low d s L)) v0 := by
  induction L with
  | nil => exact linEnd_map_zero _
  | cons p Ls ih =>
    change (ρ.t 0 0 s).toFun (V.add (V.smul p.1 (actWord ρ (lowWord p.2) v0)) (actAlg ρ (lowToAlg Ls) v0)) =
      actAlg ρ (lowToAlg (lowScale p.1 (reduce00 d p.2 s) ++ reduce00Low d s Ls)) v0
    rw [lowToAlg_append, actAlg_append, lowToAlg_scale, actAlg_scale,
        (ρ.t 0 0 s).map_add, (ρ.t 0 0 s).map_smul, actAlg_reduce00 hHW p.2 s, ih]

-- Step 2: reduce11 (t 1 1 s on lowWord rs)
private def reduce11 : List Nat → Nat → LowElem k
  | [], 0 => [(1, [])]
  | [], _ + 1 => []
  | r :: rs', 0 => [(1, r :: rs')]
  | r :: rs', s + 1 =>
      reduce11 ((r + 1) :: rs') s ++
      lowPrepend r (reduce11 rs' (s + 1)) ++
      lowScale (-1) (lowPrepend (r + 1) (reduce11 rs' s)) ++
      lowPrepend r (reduce11 rs' s) ++
      lowScale (-1) (lowPrepend s (reduce11 rs' r))
termination_by rs s => (rs.length, s)

private theorem actAlg_reduce11 {V : VecSpace k} {ρ : YangianRep k V}
    {d : Nat → k} {v0 : V.Carrier} (hHW : IsHighestWeightVec ρ d v0) :
    ∀ (rs : List Nat) (s : Nat),
      (ρ.t 1 1 s).toFun (actWord ρ (lowWord rs) v0) =
      actAlg ρ (lowToAlg (reduce11 (k := k) rs s)) v0 := by
  intro rs
  induction rs with
  | nil =>
    intro s
    cases s with
    | zero =>
      rw [reduce11]
      dsimp only [lowWord, actWord, lowToAlg, List.map, actAlg]
      rw [V.add_zero, V.one_smul, ρ.t_zero 1 1, if_pos rfl]
    | succ s' =>
      rw [reduce11]
      dsimp only [lowWord, actWord, lowToAlg, List.map, actAlg]
      exact hHW.eig_11 s'
  | cons r rs' ih =>
    intro s
    induction s generalizing r with
    | zero =>
      rw [reduce11]
      dsimp only [lowToAlg, List.map, actAlg]
      rw [V.add_zero, V.one_smul, ρ.t_zero 1 1, if_pos rfl]
    | succ s' ihs =>
      rw [reduce11]
      simp only [lowToAlg_append, actAlg_append, lowToAlg_scale, actAlg_scale,
                 actAlg_low_prepend, ← vec_neg_eq_neg_one_smul]
      rw [← ihs (r + 1), ← ih (s' + 1), ← ih s', ← ih r]
      have hrtt := ρ.rtt 1 1 0 1 s' r (actWord ρ (lowWord rs') v0)
      exact vec_solve_rtt_1 V _ _ _ _ _ _ hrtt

-- Step 3: reduce10 (t 1 0 s on lowWord rs)
private def reduce10 (d : Nat → k) : List Nat → Nat → LowElem k
  | [], _ => []
  | _ :: _, 0 => []
  | r :: rs', s + 1 =>
      reduce10 d ((r + 1) :: rs') s ++
      lowPrepend r (reduce10 d rs' (s + 1)) ++
      lowScale (-1) (lowPrepend (r + 1) (reduce10 d rs' s)) ++
      reduce00Low d r (reduce11 rs' s) ++
      lowScale (-1) (reduce00Low d s (reduce11 rs' r))
termination_by rs s => (rs.length, s)

private theorem actAlg_reduce10 {V : VecSpace k} {ρ : YangianRep k V}
    {d : Nat → k} {v0 : V.Carrier} (hHW : IsHighestWeightVec ρ d v0) :
    ∀ (rs : List Nat) (s : Nat),
      (ρ.t 1 0 s).toFun (actWord ρ (lowWord rs) v0) =
      actAlg ρ (lowToAlg (reduce10 d rs s)) v0 := by
  intro rs
  induction rs with
  | nil =>
    intro s
    cases s with
    | zero =>
      rw [reduce10]
      dsimp only [lowWord, actWord, lowToAlg, List.map, actAlg]
      rw [ρ.t_zero 1 0, if_neg (by decide)]
    | succ s' =>
      rw [reduce10]
      dsimp only [lowWord, actWord, lowToAlg, List.map, actAlg]
      exact hHW.ann_raise s'
  | cons r rs' ih =>
    intro s
    induction s generalizing r with
    | zero =>
      rw [reduce10]
      dsimp only [lowToAlg, List.map, actAlg]
      rw [ρ.t_zero 1 0, if_neg (by decide)]
    | succ s' ihs =>
      rw [reduce10]
      simp only [lowToAlg_append, actAlg_append, lowToAlg_scale, actAlg_scale,
                 actAlg_low_prepend, ← vec_neg_eq_neg_one_smul]
      rw [← ihs (r + 1), ← ih (s' + 1), ← ih s',
          ← actAlg_reduce00Low hHW r, ← actAlg_reduce00Low hHW s',
          ← actAlg_reduce11 hHW rs' s', ← actAlg_reduce11 hHW rs' r]
      have hrtt := ρ.rtt 1 0 0 1 s' r (actWord ρ (lowWord rs') v0)
      exact vec_solve_rtt_1 V _ _ _ _ _ _ hrtt

-- Combine all 4 generator types into reduceGen / reduceWord / reduceAlg
private def reduceGen (d : Nat → k) (g : YGen) (rs : List Nat) : LowElem k :=
  if g.1 = 0 then
    if g.2.1 = 0 then reduce00 d rs g.2.2
    else [(1, g.2.2 :: rs)]
  else
    if g.2.1 = 0 then reduce10 d rs g.2.2
    else reduce11 rs g.2.2

private theorem actAlg_reduceGen {V : VecSpace k} {ρ : YangianRep k V}
    {d : Nat → k} {v0 : V.Carrier} (hHW : IsHighestWeightVec ρ d v0)
    (g : YGen) (rs : List Nat) :
    (ρ.t g.1 g.2.1 g.2.2).toFun (actWord ρ (lowWord rs) v0) =
    actAlg ρ (lowToAlg (reduceGen d g rs)) v0 := by
  rcases g with ⟨i, j, s⟩
  dsimp only [reduceGen]
  by_cases hi : i = 0
  · subst hi; rw [if_pos rfl]
    by_cases hj : j = 0
    · subst hj; rw [if_pos rfl]; exact actAlg_reduce00 hHW rs s
    · have hj1 : j = 1 := by
        apply Fin.ext; have := j.isLt; have h0 : j.val ≠ 0 := fun h => hj (Fin.ext h); omega
      subst hj1; rw [if_neg hj]
      dsimp only [lowToAlg, List.map, actAlg, lowWord, actWord]
      rw [V.add_zero, V.one_smul]
  · have hi1 : i = 1 := by
      apply Fin.ext; have := i.isLt; have h0 : i.val ≠ 0 := fun h => hi (Fin.ext h); omega
    subst hi1; rw [if_neg hi]
    by_cases hj : j = 0
    · subst hj; rw [if_pos rfl]; exact actAlg_reduce10 hHW rs s
    · have hj1 : j = 1 := by
        apply Fin.ext; have := j.isLt; have h0 : j.val ≠ 0 := fun h => hj (Fin.ext h); omega
      subst hj1; rw [if_neg hj]; exact actAlg_reduce11 hHW rs s

private def reduceGenLow (d : Nat → k) (g : YGen) (L : LowElem k) : LowElem k :=
  L.foldr (fun p acc => lowScale p.1 (reduceGen d g p.2) ++ acc) []

private theorem actAlg_reduceGenLow {V : VecSpace k} {ρ : YangianRep k V}
    {d : Nat → k} {v0 : V.Carrier} (hHW : IsHighestWeightVec ρ d v0)
    (g : YGen) (L : LowElem k) :
    (ρ.t g.1 g.2.1 g.2.2).toFun (actAlg ρ (lowToAlg L) v0) =
    actAlg ρ (lowToAlg (reduceGenLow d g L)) v0 := by
  induction L with
  | nil => exact linEnd_map_zero _
  | cons p Ls ih =>
    change (ρ.t g.1 g.2.1 g.2.2).toFun (V.add (V.smul p.1 (actWord ρ (lowWord p.2) v0)) (actAlg ρ (lowToAlg Ls) v0)) =
      actAlg ρ (lowToAlg (lowScale p.1 (reduceGen d g p.2) ++ reduceGenLow d g Ls)) v0
    rw [lowToAlg_append, actAlg_append, lowToAlg_scale, actAlg_scale,
        (ρ.t g.1 g.2.1 g.2.2).map_add, (ρ.t g.1 g.2.1 g.2.2).map_smul,
        actAlg_reduceGen hHW g p.2, ih]

private def reduceWord (d : Nat → k) : YWord → LowElem k
  | [] => [(1, [])]
  | g :: w => reduceGenLow d g (reduceWord d w)

private theorem actAlg_reduceWord {V : VecSpace k} {ρ : YangianRep k V}
    {d : Nat → k} {v0 : V.Carrier} (hHW : IsHighestWeightVec ρ d v0) (w : YWord) :
    actWord ρ w v0 = actAlg ρ (lowToAlg (reduceWord d w)) v0 := by
  induction w with
  | nil =>
    dsimp only [actWord, reduceWord, lowToAlg, List.map, actAlg, lowWord]
    rw [V.add_zero, V.one_smul]
  | cons g w' ih =>
    dsimp only [actWord, reduceWord]
    rw [ih, actAlg_reduceGenLow hHW g]

private def reduceAlg (d : Nat → k) : YAlg k → LowElem k
  | [] => []
  | (c, w) :: xs => lowScale c (reduceWord d w) ++ reduceAlg d xs

private theorem actAlg_reduceAlg {V : VecSpace k} {ρ : YangianRep k V}
    {d : Nat → k} {v0 : V.Carrier} (hHW : IsHighestWeightVec ρ d v0) (x : YAlg k) :
    actAlg ρ x v0 = actAlg ρ (lowToAlg (reduceAlg d x)) v0 := by
  induction x with
  | nil => rfl
  | cons p xs ih =>
    dsimp only [actAlg, reduceAlg]
    rw [lowToAlg_append, actAlg_append, lowToAlg_scale, actAlg_scale,
        actAlg_reduceWord hHW p.2, ih]

-- 4.4 h0-eigenvalue polynomial rigidity (characteristic 0)
private def h0Alg : YAlg k := [(1, [((0 : Fin 2), (0 : Fin 2), 1)]), (-1, [((1 : Fin 2), (1 : Fin 2), 1)])]

private theorem actAlg_h0_eval {V : VecSpace k} (ρ : YangianRep k V) (v : V.Carrier) :
    actAlg ρ h0Alg v = V.add ((ρ.t 0 0 1).toFun v) (V.neg ((ρ.t 1 1 1).toFun v)) := by
  dsimp only [h0Alg, actAlg, actWord]
  rw [V.add_zero, V.one_smul, ← vec_neg_eq_neg_one_smul]

private theorem h0_shift_lower {V : VecSpace k} (ρ : YangianRep k V) (r : Nat) (v : V.Carrier) :
    actAlg ρ h0Alg ((ρ.t 0 1 r).toFun v) =
    V.add ((ρ.t 0 1 r).toFun (actAlg ρ h0Alg v)) (V.smul (-((2 : Nat) : k)) ((ρ.t 0 1 r).toFun v)) := by
  rw [actAlg_h0_eval, actAlg_h0_eval]
  have h00_1 : (ρ.t 0 0 1).toFun ((ρ.t 0 1 r).toFun v) =
      V.add ((ρ.t 0 1 r).toFun ((ρ.t 0 0 1).toFun v)) (V.neg ((ρ.t 0 1 r).toFun v)) := by
    have hrtt := ρ.rtt 0 1 0 0 r 0 v
    have hsol := vec_solve_rtt_2 V _ _ _ _ _ _ hrtt
    have h00_0 : ∀ w, (ρ.t 0 0 0).toFun w = w := fun w => by rw [ρ.t_zero]; exact if_pos rfl
    have h01_0 : ∀ w, (ρ.t 0 1 0).toFun w = V.zero := fun w => by rw [ρ.t_zero]; exact if_neg (by decide)
    rw [h00_0, h00_0, h01_0, V.add_comm ((ρ.t 0 1 (r + 1)).toFun v), V.neg_add_cancel,
        V.zero_add, V.add_zero] at hsol
    exact hsol
  have h11_1 : (ρ.t 1 1 1).toFun ((ρ.t 0 1 r).toFun v) =
      V.add ((ρ.t 0 1 r).toFun ((ρ.t 1 1 1).toFun v)) ((ρ.t 0 1 r).toFun v) := by
    have hrtt := ρ.rtt 1 1 0 1 0 r v
    have hsol := vec_solve_rtt_1 V _ _ _ _ _ _ hrtt
    have h11_0 : ∀ w, (ρ.t 1 1 0).toFun w = w := fun w => by rw [ρ.t_zero]; exact if_pos rfl
    have h01_0 : ∀ w, (ρ.t 0 1 0).toFun w = V.zero := fun w => by rw [ρ.t_zero]; exact if_neg (by decide)
    rw [h11_0, h11_0, h01_0, vec_neg_zero, V.add_zero] at hsol
    rw [V.add_comm ((ρ.t 0 1 (r + 1)).toFun v), V.add_assoc,
        V.add_assoc ((ρ.t 0 1 r).toFun ((ρ.t 1 1 (0 + 1)).toFun v)),
        ← V.add_assoc ((ρ.t 0 1 (r + 1)).toFun v), V.add_comm ((ρ.t 0 1 (r + 1)).toFun v),
        V.neg_add_cancel, V.zero_add] at hsol
    exact hsol
  rw [h00_1, h11_1, (ρ.t 0 1 r).map_add, linEnd_map_neg, vec_neg_add]
  have h2 : (-((2 : Nat) : k)) = -1 + -1 := by
    have hcast2 : ((2 : Nat) : k) = 1 + 1 := by
      change (((1 + 1 : Nat) : k)) = 1 + 1
      rw [Nat.cast_add, Nat.cast_one]
    rw [hcast2, field_neg_add]
  rw [h2, V.add_smul, ← vec_neg_eq_neg_one_smul]
  let a1 := (ρ.t 0 1 r).toFun ((ρ.t 0 0 1).toFun v)
  let a2 := V.neg ((ρ.t 0 1 r).toFun ((ρ.t 1 1 1).toFun v))
  let b := V.neg ((ρ.t 0 1 r).toFun v)
  change V.add (V.add a1 b) (V.add a2 b) = V.add (V.add a1 a2) (V.add b b)
  calc V.add (V.add a1 b) (V.add a2 b)
      = V.add a1 (V.add b (V.add a2 b)) := V.add_assoc _ _ _
    _ = V.add a1 (V.add (V.add a2 b) b) := by rw [← V.add_assoc b a2 b, V.add_comm b a2]
    _ = V.add a1 (V.add a2 (V.add b b)) := by rw [V.add_assoc a2 b b]
    _ = V.add (V.add a1 a2) (V.add b b) := (V.add_assoc _ _ _).symm

private theorem h0_lowWord_eig {V : VecSpace k} {ρ : YangianRep k V}
    {d : Nat → k} {v0 : V.Carrier} (hHW : IsHighestWeightVec ρ d v0) (rs : List Nat) :
    actAlg ρ h0Alg (actWord ρ (lowWord rs) v0) =
    V.smul (d 1 + -((2 * rs.length : Nat) : k)) (actWord ρ (lowWord rs) v0) := by
  induction rs with
  | nil =>
    change actAlg ρ h0Alg v0 = V.smul (d 1 + -((2 * 0 : Nat) : k)) v0
    rw [actAlg_h0_eval, hHW.eig_00 1, hHW.eig_11 0, vec_neg_zero, V.add_zero]
    rw [Nat.mul_zero, Nat.cast_zero, neg_zero, add_zero]
  | cons r rs' ih =>
    change actAlg ρ h0Alg ((ρ.t 0 1 r).toFun (actWord ρ (lowWord rs') v0)) =
      V.smul (d 1 + -((2 * (rs'.length + 1) : Nat) : k)) ((ρ.t 0 1 r).toFun (actWord ρ (lowWord rs') v0))
    rw [h0_shift_lower ρ r, ih, (ρ.t 0 1 r).map_smul, ← V.add_smul]
    congr 1
    have hmul : 2 * (rs'.length + 1) = 2 * rs'.length + 2 := by omega
    rw [hmul, Nat.cast_add, field_neg_add, add_assoc]

-- Shift polynomial killPos(d1, M) = prod_{j=1}^M (h0 - (d1 - 2j))
private def killPos (d1 : k) : Nat → YAlg k
  | 0 => [(1, [])]
  | M + 1 => algMul (h0Alg ++ [(-(d1 + -((2 * (M + 1) : Nat) : k)), [])]) (killPos d1 M)

private def prod2 : Nat → k
  | 0 => 1
  | M + 1 => ((2 * (M + 1) : Nat) : k) * prod2 M

private theorem prod2_ne_zero (hchar : ∀ n : Nat, n ≠ 0 → (n : k) ≠ 0) (M : Nat) :
    prod2 (k := k) M ≠ 0 := by
  induction M with
  | zero => exact field_one_ne_zero
  | succ M' ih =>
    dsimp only [prod2]
    intro h
    have h2 : ((2 * (M' + 1) : Nat) : k) ≠ 0 := hchar (2 * (M' + 1)) (by omega)
    have hinv : prod2 (k := k) M' = 0 := by
      calc prod2 (k := k) M' = 1 * prod2 M' := (one_mul _).symm
        _ = (((2 * (M' + 1) : Nat) : k)⁻¹ * ((2 * (M' + 1) : Nat) : k)) * prod2 M' := by
              rw [mul_comm (((2 * (M' + 1) : Nat) : k)⁻¹), mul_inv_cancel₀ h2]
        _ = ((2 * (M' + 1) : Nat) : k)⁻¹ * (((2 * (M' + 1) : Nat) : k) * prod2 M') := mul_assoc _ _ _
        _ = ((2 * (M' + 1) : Nat) : k)⁻¹ * 0 := by rw [h]
        _ = 0 := mul_zero _
    exact ih hinv

private theorem killPos_lowWord_zero {V : VecSpace k} {ρ : YangianRep k V}
    {d : Nat → k} {v0 : V.Carrier} (hHW : IsHighestWeightVec ρ d v0) (M : Nat) :
    actAlg ρ (killPos (d 1) M) v0 = V.smul (prod2 M) v0 := by
  induction M with
  | zero =>
    dsimp only [killPos, prod2, actAlg, actWord]
    rw [V.add_zero]
  | succ M' ih =>
    dsimp only [killPos, prod2]
    rw [actAlg_mul, ih, actAlg_append]
    have hh0 : actAlg ρ h0Alg (V.smul (prod2 M') v0) = V.smul (d 1 * prod2 M') v0 := by
      rw [actAlg_h0_eval, (ρ.t 0 0 1).map_smul, (ρ.t 1 1 1).map_smul,
          hHW.eig_00 1, hHW.eig_11 0, vec_smul_zero, vec_neg_zero, V.add_zero,
          ← V.mul_smul, mul_comm (prod2 M') (d 1)]
    rw [hh0]
    dsimp only [actAlg, actWord]
    rw [V.add_zero, ← V.mul_smul, ← V.add_smul]
    congr 1
    rw [field_neg_add, neg_neg, right_distrib, ← add_assoc, neg_mul,
        add_comm (d 1 * prod2 M'), neg_add_cancel, zero_add]

private theorem killPos_lowWord_pos {V : VecSpace k} {ρ : YangianRep k V}
    {d : Nat → k} {v0 : V.Carrier} (hHW : IsHighestWeightVec ρ d v0) :
    ∀ (M : Nat) (rs : List Nat), 1 ≤ rs.length → rs.length ≤ M →
      actAlg ρ (killPos (d 1) M) (actWord ρ (lowWord rs) v0) = V.zero := by
  intro M
  induction M with
  | zero => intro rs h1 h2; omega
  | succ M' ih =>
    intro rs h1 h2
    dsimp only [killPos]
    rw [actAlg_mul]
    by_cases hle : rs.length ≤ M'
    · rw [ih rs h1 hle, actAlg_zero]
    · have hlen : rs.length = M' + 1 := by omega
      -- First prove killPos (d 1) M' acts as a scalar on lowWord rs
      have heig : ∀ (K : Nat), ∃ c : k,
          actAlg ρ (killPos (d 1) K) (actWord ρ (lowWord rs) v0) =
          V.smul c (actWord ρ (lowWord rs) v0) := by
        intro K
        induction K with
        | zero =>
          refine ⟨1, ?_⟩
          dsimp only [killPos, actAlg, actWord]
          rw [V.add_zero]
        | succ K' ihK =>
          rcases ihK with ⟨cK, hcK⟩
          refine ⟨(d 1 + -((2 * rs.length : Nat) : k) + -(d 1 + -((2 * (K' + 1) : Nat) : k))) * cK, ?_⟩
          dsimp only [killPos]
          rw [actAlg_mul, hcK, actAlg_append]
          have hh0 : actAlg ρ h0Alg (V.smul cK (actWord ρ (lowWord rs) v0)) =
              V.smul ((d 1 + -((2 * rs.length : Nat) : k)) * cK) (actWord ρ (lowWord rs) v0) := by
            rw [actAlg_h0_eval, (ρ.t 0 0 1).map_smul, (ρ.t 1 1 1).map_smul,
                ← vec_smul_neg, ← V.smul_add, ← actAlg_h0_eval, h0_lowWord_eig hHW rs,
                ← V.mul_smul, mul_comm cK]
          rw [hh0]
          dsimp only [actAlg, actWord]
          rw [V.add_zero, ← V.mul_smul, ← V.add_smul, ← right_distrib]
      rcases heig M' with ⟨cM, hcM⟩
      rw [hcM, actAlg_append]
      have hh0 : actAlg ρ h0Alg (V.smul cM (actWord ρ (lowWord rs) v0)) =
          V.smul ((d 1 + -((2 * rs.length : Nat) : k)) * cM) (actWord ρ (lowWord rs) v0) := by
        rw [actAlg_h0_eval, (ρ.t 0 0 1).map_smul, (ρ.t 1 1 1).map_smul,
            ← vec_smul_neg, ← V.smul_add, ← actAlg_h0_eval, h0_lowWord_eig hHW rs,
            ← V.mul_smul, mul_comm cM]
      rw [hh0]
      dsimp only [actAlg, actWord]
      rw [V.add_zero, ← V.mul_smul, ← V.add_smul, hlen, ← right_distrib,
          add_comm _ (-_), neg_add_cancel, zero_mul, vec_zero_smul]

private def lowMaxLen : LowElem k → Nat
  | [] => 0
  | (_, rs) :: Ls => max rs.length (lowMaxLen Ls)

private def lowConstCoeff : LowElem k → k
  | [] => 0
  | (c, []) :: Ls => c + lowConstCoeff Ls
  | (_, _ :: _) :: Ls => lowConstCoeff Ls

private theorem killPos_lowElem {V : VecSpace k} {ρ : YangianRep k V}
    {d : Nat → k} {v0 : V.Carrier} (hHW : IsHighestWeightVec ρ d v0)
    (L : LowElem k) (M : Nat) (hM : lowMaxLen L ≤ M) :
    actAlg ρ (killPos (d 1) M) (actAlg ρ (lowToAlg L) v0) =
    V.smul (lowConstCoeff L * prod2 M) v0 := by
  induction L with
  | nil =>
    dsimp only [lowToAlg, List.map, actAlg, lowConstCoeff]
    rw [actAlg_zero, zero_mul, vec_zero_smul]
  | cons p Ls ih =>
    rcases p with ⟨c, rs⟩
    dsimp only [lowMaxLen] at hM
    have hM1 : rs.length ≤ M := Nat.le_trans (Nat.le_max_left _ _) hM
    have hM2 : lowMaxLen Ls ≤ M := Nat.le_trans (Nat.le_max_right _ _) hM
    have hadd : ∀ (x : YAlg k) (u w : V.Carrier),
        actAlg ρ x (V.add u w) = V.add (actAlg ρ x u) (actAlg ρ x w) := by
      intro x u w
      induction x with
      | nil => exact (V.add_zero _).symm
      | cons q xs ihx =>
        dsimp only [actAlg]
        rw [actWord_add, V.smul_add, ihx]
        rw [V.add_assoc, V.add_assoc]
        congr 1
        rw [← V.add_assoc, V.add_comm (V.smul q.1 (actWord ρ q.2 w)), V.add_assoc]
    have hsmul : ∀ (x : YAlg k) (a : k) (u : V.Carrier),
        actAlg ρ x (V.smul a u) = V.smul a (actAlg ρ x u) := by
      intro x a u
      induction x with
      | nil => exact (vec_smul_zero V a).symm
      | cons q xs ihx =>
        dsimp only [actAlg]
        rw [actWord_smul, ← V.mul_smul, mul_comm q.1 a, V.mul_smul, ihx, V.smul_add]
    change actAlg ρ (killPos (d 1) M)
      (V.add (V.smul c (actWord ρ (lowWord rs) v0)) (actAlg ρ (lowToAlg Ls) v0)) =
      V.smul (lowConstCoeff ((c, rs) :: Ls) * prod2 M) v0
    rw [hadd, hsmul, ih hM2]
    cases rs with
    | nil =>
      change V.add (V.smul c (actAlg ρ (killPos (d 1) M) v0)) (V.smul (lowConstCoeff Ls * prod2 M) v0) =
        V.smul ((c + lowConstCoeff Ls) * prod2 M) v0
      rw [killPos_lowWord_zero hHW M, ← V.mul_smul, ← V.add_smul, right_distrib]
    | cons r rs' =>
      dsimp only [lowConstCoeff]
      have hpos : 1 ≤ (r :: rs').length := by dsimp only [List.length]; omega
      rw [killPos_lowWord_pos hHW M (r :: rs') hpos hM1, vec_smul_zero, V.zero_add]

private theorem no_annihilate_W_preserve_V
    (hchar : ∀ n : Nat, n ≠ 0 → (n : k) ≠ 0)
    {V W : VecSpace k} {ρV : YangianRep k V} {ρW : YangianRep k W}
    {d : Nat → k} {v0 : V.Carrier} {vW : W.Carrier}
    (hV : IsHighestWeightVec ρV d v0) (hW : IsHighestWeightVec ρW d vW)
    (X : YAlg k) (hXV : actAlg ρV X v0 = v0) (hXW : actAlg ρW X vW = W.zero) :
    False := by
  let L := reduceAlg d X
  let M := lowMaxLen L
  have h1 : V.smul (prod2 M) v0 = V.smul (lowConstCoeff L * prod2 M) v0 := by
    calc V.smul (prod2 M) v0 = actAlg ρV (killPos (d 1) M) v0 := (killPos_lowWord_zero hV M).symm
      _ = actAlg ρV (killPos (d 1) M) (actAlg ρV X v0) := by rw [hXV]
      _ = actAlg ρV (killPos (d 1) M) (actAlg ρV (lowToAlg L) v0) := by rw [actAlg_reduceAlg hV X]
      _ = V.smul (lowConstCoeff L * prod2 M) v0 := killPos_lowElem hV L M (Nat.le_refl M)
  have h2 : W.zero = W.smul (lowConstCoeff L * prod2 M) vW := by
    calc W.zero = actAlg ρW (killPos (d 1) M) W.zero := (actAlg_zero ρW _).symm
      _ = actAlg ρW (killPos (d 1) M) (actAlg ρW X vW) := by rw [hXW]
      _ = actAlg ρW (killPos (d 1) M) (actAlg ρW (lowToAlg L) vW) := by rw [actAlg_reduceAlg hW X]
      _ = W.smul (lowConstCoeff L * prod2 M) vW := killPos_lowElem hW L M (Nat.le_refl M)
  have hpne : prod2 (k := k) M ≠ 0 := prod2_ne_zero hchar M
  have hc0 : lowConstCoeff L = 0 := by
    by_cases hcz : lowConstCoeff L = 0
    · exact hcz
    · exfalso
      have hne : lowConstCoeff L * prod2 M ≠ 0 := by
        intro hmul
        have h1' : lowConstCoeff L = 0 := by
          calc lowConstCoeff L = lowConstCoeff L * 1 := (mul_one _).symm
            _ = lowConstCoeff L * (prod2 M * (prod2 M)⁻¹) := by rw [mul_inv_cancel₀ hpne]
            _ = (lowConstCoeff L * prod2 M) * (prod2 M)⁻¹ := (mul_assoc _ _ _).symm
            _ = 0 * (prod2 M)⁻¹ := by rw [hmul]
            _ = 0 := zero_mul _
        exact hcz h1'
      have hvWz : vW = W.zero := by
        calc vW = W.smul 1 vW := (W.one_smul vW).symm
          _ = W.smul ((lowConstCoeff L * prod2 M)⁻¹ * (lowConstCoeff L * prod2 M)) vW := by
                rw [mul_comm, mul_inv_cancel₀ hne]
          _ = W.smul (lowConstCoeff L * prod2 M)⁻¹ (W.smul (lowConstCoeff L * prod2 M) vW) := W.mul_smul _ _ _
          _ = W.smul (lowConstCoeff L * prod2 M)⁻¹ W.zero := by rw [← h2]
          _ = W.zero := vec_smul_zero W _
      exact hW.ne_zero hvWz
  rw [hc0, zero_mul, vec_zero_smul] at h1
  have hv0z : v0 = V.zero := by
    calc v0 = V.smul 1 v0 := (V.one_smul v0).symm
      _ = V.smul ((prod2 M)⁻¹ * prod2 M) v0 := by rw [mul_comm, mul_inv_cancel₀ hpne]
      _ = V.smul (prod2 M)⁻¹ (V.smul (prod2 M) v0) := V.mul_smul _ _ _
      _ = V.smul (prod2 M)⁻¹ V.zero := by rw [h1]
      _ = V.zero := vec_smul_zero V _
  exact hV.ne_zero hv0z

-- 4.5 Gaussian elimination in Fin D -> k
private def finSkip {n : Nat} (p : Fin (n + 1)) (i : Fin n) : Fin (n + 1) :=
  if i.val < p.val then ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
  else ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩



private theorem finSum_extract {n : Nat} (p : Fin (n + 1)) (f : Fin (n + 1) → k) :
    finSum (n + 1) f = f p + finSum n (fun i => f (finSkip p i)) := by
  induction n with
  | zero =>
    have hp : p = ⟨0, by omega⟩ := Fin.ext (by omega)
    subst hp
    rw [finSum_succ, finSum_zero_eq, finSum_zero_eq, zero_add, add_zero]
  | succ m ih =>
    by_cases hplast : p.val = m + 1
    · have hp : p = ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ := Fin.ext hplast
      subst hp
      rw [finSum_succ, add_comm]
      congr 1
      apply finSum_congr; intro i
      dsimp only [finSkip]
      rw [if_pos i.isLt]
    · have hplt : p.val < m + 1 := by omega
      let p' : Fin (m + 1) := ⟨p.val, hplt⟩
      rw [finSum_succ, ih p' (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
      rw [add_assoc]
      have hpeq : (⟨p'.val, Nat.lt_succ_of_lt p'.isLt⟩ : Fin (m + 2)) = p := Fin.ext rfl
      rw [hpeq]
      congr 1
      rw [finSum_succ]
      congr 1
      · apply finSum_congr; intro i
        congr 1
        apply Fin.ext
        dsimp only [finSkip]
        by_cases hi : i.val < p.val
        · have hi' : i.val < p'.val := hi
          rw [if_pos hi', if_pos hi]
        · have hi' : ¬(i.val < p'.val) := hi
          rw [if_neg hi', if_neg hi]
      · congr 1
        apply Fin.ext
        dsimp only [finSkip]
        have hlt_neg : ¬(m < p.val) := by omega
        rw [if_neg hlt_neg]

private theorem fin_vec_dep (D : Nat) (ws : Fin (D + 1) → (Fin D → k)) :
    ∃ c : Fin (D + 1) → k,
      (∃ i : Fin (D + 1), c i ≠ 0) ∧
      ∀ j : Fin D, finSum (D + 1) (fun i => c i * ws i j) = 0 := by
  induction D with
  | zero =>
    exact ⟨fun _ => 1, ⟨⟨0, by omega⟩, field_one_ne_zero⟩, fun j => Fin.elim0 j⟩
  | succ D' ih =>
    let jlast : Fin (D' + 1) := ⟨D', Nat.lt_succ_self D'⟩
    by_cases hall : ∀ i : Fin (D' + 2), ws i jlast = 0
    · let ws' : Fin (D' + 1) → (Fin D' → k) :=
        fun i j => ws ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
      rcases ih ws' with ⟨c', ⟨i0, hi0⟩, hsum'⟩
      refine ⟨fun i => if h : i.val < D' + 1 then c' ⟨i.val, h⟩ else 0, ?_, ?_⟩
      · refine ⟨⟨i0.val, Nat.lt_succ_of_lt i0.isLt⟩, ?_⟩
        dsimp only []
        rw [dif_pos i0.isLt]
        exact hi0
      · intro j
        rw [finSum_succ]
        have hlast0 : (if h : D' + 1 < D' + 1 then c' ⟨D' + 1, h⟩ else 0) * ws ⟨D' + 1, Nat.lt_succ_self _⟩ j = 0 := by
          rw [dif_neg (by omega), zero_mul]
        rw [hlast0, add_zero]
        by_cases hj : j.val < D'
        · have hcongr : finSum (D' + 1) (fun i : Fin (D' + 1) =>
              (if h : i.val < D' + 1 then c' ⟨i.val, h⟩ else 0) * ws ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j) =
              finSum (D' + 1) (fun i => c' i * ws' i ⟨j.val, hj⟩) := by
            apply finSum_congr; intro i
            rw [dif_pos i.isLt]
          rw [hcongr, hsum' ⟨j.val, hj⟩]
        · have hjeq : j = jlast := Fin.ext (by dsimp only [jlast]; omega)
          rw [hjeq]
          rw [finSum_congr _ (fun _ => (0 : k)), finSum_zero]
          intro i; rw [hall _, mul_zero]
    · have hex : ∃ p : Fin (D' + 2), ws p jlast ≠ 0 := by
        by_cases h : ∃ p : Fin (D' + 2), ws p jlast ≠ 0
        · exact h
        · exfalso; apply hall; intro i
          by_cases hi : ws i jlast = 0
          · exact hi
          · exfalso; exact h ⟨i, hi⟩
      rcases hex with ⟨p, hp⟩
      let ratio : Fin (D' + 1) → k := fun idx => ws (finSkip p idx) jlast * (ws p jlast)⁻¹
      let ws' : Fin (D' + 1) → (Fin D' → k) := fun idx j =>
        ws (finSkip p idx) ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ +
        -(ratio idx * ws p ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
      rcases ih ws' with ⟨c', ⟨i0, hi0⟩, hsum'⟩
      let cp : k := -(finSum (D' + 1) (fun idx => c' idx * ratio idx))
      let c : Fin (D' + 2) → k := fun i =>
        if hlt : i.val < p.val then c' ⟨i.val, by omega⟩
        else if heq : i.val = p.val then cp
        else c' ⟨i.val - 1, by omega⟩
      have hc_p : c p = cp := by
        dsimp only [c]
        rw [dif_neg (by omega), dif_pos rfl]
      have hc_skip : ∀ idx : Fin (D' + 1), c (finSkip p idx) = c' idx := by
        intro idx
        dsimp only [c, finSkip]
        by_cases h : idx.val < p.val
        · rw [if_pos h]
          dsimp only []
          rw [dif_pos h]
        · rw [if_neg h]
          dsimp only []
          rw [dif_neg (by omega), dif_neg (by omega)]
          exact congrArg c' (Fin.ext (by dsimp only []; omega))
      refine ⟨c, ⟨finSkip p i0, by rw [hc_skip i0]; exact hi0⟩, ?_⟩
      intro j
      rw [finSum_extract p, hc_p]
      have hskip_sum : finSum (D' + 1) (fun idx => c (finSkip p idx) * ws (finSkip p idx) j) =
          finSum (D' + 1) (fun idx => c' idx * ws (finSkip p idx) j) := by
        apply finSum_congr; intro idx; rw [hc_skip idx]
      rw [hskip_sum]
      by_cases hj : j.val < D'
      · have hjeq : j = ⟨j.val, Nat.lt_succ_of_lt hj⟩ := Fin.ext rfl
        have hrel : finSum (D' + 1) (fun idx => c' idx * ws (finSkip p idx) j) +
            cp * ws p j = finSum (D' + 1) (fun idx => c' idx * ws' idx ⟨j.val, hj⟩) := by
          dsimp only [cp, ws']
          rw [neg_mul, ← finSum_mul_right, ← finSum_neg, ← finSum_add]
          apply finSum_congr; intro idx
          rw [left_distrib, mul_neg, mul_assoc, ← hjeq]
        rw [add_comm, hrel, hsum' ⟨j.val, hj⟩]
      · have hjeq : j = jlast := Fin.ext (by dsimp only [jlast]; omega)
        rw [hjeq]
        dsimp only [cp]
        rw [neg_mul, ← finSum_mul_right]
        have hmul : finSum (D' + 1) (fun idx => c' idx * ratio idx * ws p jlast) =
            finSum (D' + 1) (fun idx => c' idx * ws (finSkip p idx) jlast) := by
          apply finSum_congr; intro idx
          dsimp only [ratio]
          rw [mul_assoc, mul_assoc, mul_comm (ws p jlast)⁻¹, mul_inv_cancel₀ hp, mul_one]
        rw [hmul, neg_add_cancel]

-- 4.6 Main finite-dimensionality theorem
private theorem irred_hw_hasDimLe
    (hchar : ∀ n : Nat, n ≠ 0 → (n : k) ≠ 0)
    (V : VecSpace k) (ρ : YangianRep k V) (d : Nat → k) (v0 : V.Carrier)
    (N : Nat) (a : Fin N → k)
    (hIrred : IsIrredHighestWeight ρ d v0)
    (hDr : IsDrinfeldPoly N (splitPoly N a) d) :
    HasDimLe V (2 ^ N) := by
  rcases hIrred with ⟨hHW, hSimple⟩
  rcases exists_eval_tensor_rep (k := k) N a with ⟨ρW, dW, hHW_W, hDr_W⟩
  have hd_eq : dW = d := funext (drinfeld_unique hDr_W hDr)
  subst hd_eq
  let W := finVecSpace k (2 ^ N)
  let vW : W.Carrier := stdBasis (2 ^ N) ⟨0, Nat.two_pow_pos N⟩
  -- 1. Cyclic generation: every x in V is actAlg ρ X v0 for some X
  let M_cyc : YangianSubmodule ρ :=
    { mem := fun x => ∃ X : YAlg k, actAlg ρ X v0 = x
      zero_mem := ⟨[], rfl⟩
      add_mem := fun x y ⟨X, hX⟩ ⟨Y, hY⟩ => ⟨X ++ Y, by rw [actAlg_append, hX, hY]⟩
      smul_mem := fun c x ⟨X, hX⟩ => ⟨algScale c X, by rw [actAlg_scale, hX]⟩
      t_mem := fun i j r x ⟨X, hX⟩ => ⟨algMulWord [(i, j, r)] X, by rw [actAlg_mulWord, hX]; rfl⟩ }
  have hcyc : ∀ x : V.Carrier, ∃ X : YAlg k, actAlg ρ X v0 = x := by
    rcases hSimple M_cyc with hzero | hall
    · exfalso
      have hv0m : M_cyc.mem v0 := ⟨[(1, [])], by dsimp only [actAlg, actWord]; rw [V.add_zero, V.one_smul]⟩
      exact hHW.ne_zero (hzero v0 hv0m)
    · exact hall
  -- 2. Kernel submodule: {actAlg ρ X v0 | actAlg ρW X vW = 0} is {0}
  let K_sub : YangianSubmodule ρ :=
    { mem := fun x => ∃ X : YAlg k, actAlg ρ X v0 = x ∧ actAlg ρW X vW = W.zero
      zero_mem := ⟨[], rfl, rfl⟩
      add_mem := fun x y ⟨X, hXV, hXW⟩ ⟨Y, hYV, hYW⟩ =>
        ⟨X ++ Y, by rw [actAlg_append, hXV, hYV], by rw [actAlg_append, hXW, hYW, W.add_zero]⟩
      smul_mem := fun c x ⟨X, hXV, hXW⟩ =>
        ⟨algScale c X, by rw [actAlg_scale, hXV], by rw [actAlg_scale, hXW, vec_smul_zero]⟩
      t_mem := fun i j r x ⟨X, hXV, hXW⟩ =>
        ⟨algMulWord [(i, j, r)] X,
         by rw [actAlg_mulWord, hXV]; rfl,
         by rw [actAlg_mulWord, hXW]; exact linEnd_map_zero _⟩ }
  have hker : ∀ X : YAlg k, actAlg ρW X vW = W.zero → actAlg ρ X v0 = V.zero := by
    rcases hSimple K_sub with hzero | hall
    · intro X hXW
      exact hzero (actAlg ρ X v0) ⟨X, rfl, hXW⟩
    · exfalso
      rcases hall v0 with ⟨X, hXV, hXW⟩
      exact no_annihilate_W_preserve_V hchar hHW hHW_W X hXV hXW
  -- 3. Pull back linear dependence from W = k^{2^N} to V
  intro vs
  rcases fin_choice (2 ^ N + 1) (fun i X => actAlg ρ X v0 = vs i) (fun i => hcyc (vs i)) with ⟨Xs, hXs⟩
  let ws : Fin (2 ^ N + 1) → (Fin (2 ^ N) → k) := fun i => actAlg ρW (Xs i) vW
  rcases fin_vec_dep (2 ^ N) ws with ⟨c, hcnz, hcdep⟩
  refine ⟨c, hcnz, ?_⟩
  let Xcomb : YAlg k := algFinSum (2 ^ N + 1) (fun i => algScale (c i) (Xs i))
  have hWzero : actAlg ρW Xcomb vW = W.zero := by
    funext j
    rw [actAlg_finSum]
    have hcoord := finVec_coord_sum (k := k) (n := 2 ^ N)
      (fun i : Fin (2 ^ N + 1) => actAlg ρW (algScale (c i) (Xs i)) vW) j
    rw [hcoord]
    have hcongr : finSum (2 ^ N + 1) (fun i => actAlg ρW (algScale (c i) (Xs i)) vW j) =
        finSum (2 ^ N + 1) (fun i => c i * ws i j) := by
      apply finSum_congr; intro i
      rw [actAlg_scale]; rfl
    rw [hcongr, hcdep j]; rfl
  have hVzero := hker Xcomb hWzero
  rw [actAlg_finSum] at hVzero
  rw [← hVzero]
  apply vecFinSum_congr; intro i
  rw [actAlg_scale, hXs i]

end Part4FiniteDim

end OMA.P_mo_334792

theorem OMA.solution : type_of% @OMA.S_mo_334792.main := by
  intro k _ hchar
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n1 n2 ρ1 ρ2
    exact ⟨OMA.P_mo_334792.coproductRep ρ1 ρ2,
      fun i j r v1 v2 p1 p2 => OMA.P_mo_334792.coproductRep_pure ρ1 ρ2 i j r v1 v2 p1 p2⟩
  · intro N a
    rcases OMA.P_mo_334792.exists_eval_tensor_rep (k := k) N a with ⟨ρW, d, hHW, hDr⟩
    exact ⟨ρW, d, OMA.P_mo_334792.stdBasis (2 ^ N) ⟨0, Nat.two_pow_pos N⟩, hHW, hDr⟩
  · intro V ρ d v0 N p hHW hDr
    exact ⟨OMA.P_mo_334792.drinfeld_d1 hDr, OMA.P_mo_334792.singular_vector_annihilated hHW hDr⟩
  · intro V ρ d v0 N a hIrred hDr
    exact OMA.P_mo_334792.irred_hw_hasDimLe hchar V ρ d v0 N a hIrred hDr
