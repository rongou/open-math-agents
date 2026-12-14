import OMAStatements.S_mo_291580

-- Problem: mo-291580 (statement written in this run, statements/mo-291580.lean)
-- Credit: @julianibarz

open scoped BigOperators
namespace Mo291580

/- Walsh characters diagonalize translations of binary arrays. -/

abbrev Bit := ZMod 2
abbrev Bits (I : Type) := I → Bit

theorem bit_add_self (x : Bit) : x + x = 0 := by
  have h : (2 : Bit) = 0 := by decide
  rw [← two_mul, h, zero_mul]

theorem bits_add_self {I : Type} (x : Bits I) : x + x = 0 := by
  funext i
  exact bit_add_self (x i)

def parity (x : Bit) : ℝ := if x = 0 then 1 else -1

theorem bit_zero_or_one (x : Bit) : x = 0 ∨ x = 1 := by
  have hx := ZMod.val_lt x
  have hz : x.val = 0 ∨ x.val = 1 := by omega
  rcases hz with h | h
  · exact Or.inl (ZMod.val_injective 2 (by simpa using h))
  · exact Or.inr (ZMod.val_injective 2 (by rw [h]; rfl))

theorem parity_add (x y : Bit) : parity (x + y) = parity x * parity y := by
  rcases bit_zero_or_one x with rfl | rfl <;> rcases bit_zero_or_one y with rfl | rfl <;>
    simp [parity, bit_add_self, show (1 : Bit) ≠ 0 from one_ne_zero]

theorem parity_sq (x : Bit) : parity x ^ 2 = 1 := by
  unfold parity
  split <;> norm_num

def bitDot {I : Type} [Fintype I] (a x : Bits I) : Bit := ∑ i, a i * x i

theorem bitDot_comm {I : Type} [Fintype I] (a x : Bits I) :
    bitDot a x = bitDot x a := by
  simp [bitDot, mul_comm]

theorem bitDot_add {I : Type} [Fintype I] (a x y : Bits I) :
    bitDot a (x + y) = bitDot a x + bitDot a y := by
  simp [bitDot, mul_add, Finset.sum_add_distrib]

def walsh {I : Type} [Fintype I] (a x : Bits I) : ℝ := parity (bitDot a x)

theorem walsh_add {I : Type} [Fintype I] (a x y : Bits I) :
    walsh a (x + y) = walsh a x * walsh a y := by
  simp [walsh, bitDot_add, parity_add]

theorem walsh_sum {I : Type} [Fintype I] [DecidableEq I] (x : Bits I) :
    ∑ a : Bits I, walsh a x = if x = 0 then (Fintype.card (Bits I) : ℝ) else 0 := by
  classical
  by_cases hx : x = 0
  · simp [hx, walsh, bitDot, parity]
  · rw [if_neg hx]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra! h
      exact hx (funext h)
    let e : Bits I := fun j => if j = i then 1 else 0
    have hxe : walsh e x = -1 := by
      rw [walsh, bitDot_comm]
      have h : bitDot x e = x i := by
        simp [bitDot, e, mul_ite]
      simp [h, parity, hi]
    have hs := Fintype.sum_equiv (Equiv.addRight e)
      (fun a => -walsh a x) (fun a => walsh a x) (by
        intro a
        change -walsh a x = walsh (a + e) x
        have hh : walsh (a + e) x = walsh a x * walsh e x := by
          simp only [walsh, bitDot_comm _ x, bitDot_add, parity_add]
        rw [hh, hxe]
        ring)
    rw [Finset.sum_neg_distrib] at hs
    linarith

theorem walsh_orthog {I : Type} [Fintype I] [DecidableEq I] (x y : Bits I) :
    ∑ a : Bits I, walsh a x * walsh a y =
      if x = y then (Fintype.card (Bits I) : ℝ) else 0 := by
  simp only [← walsh_add, walsh_sum]
  have h : x + y = 0 ↔ x = y := by
    constructor
    · intro h
      calc
        x = (x + y) + y := by rw [add_assoc, bits_add_self, add_zero]
        _ = y := by simp [h]
    · rintro rfl
      exact bits_add_self x
  rw [if_congr h rfl rfl]

section
variable {I : Type} [Fintype I] [DecidableEq I]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def coeff (f : Bits I → E) (a : Bits I) : E :=
  ∑ x, walsh a x • f x

theorem parseval (f : Bits I → E) :
    ∑ a, ‖coeff f a‖ ^ 2 = (Fintype.card (Bits I) : ℝ) * ∑ x, ‖f x‖ ^ 2 := by
  classical
  simp only [← real_inner_self_eq_norm_sq, coeff, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right]
  rw [Finset.mul_sum, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.sum_comm]
  calc
    ∑ y, ∑ a, walsh a x * (walsh a y * inner ℝ (f y) (f x)) =
        ∑ y, (∑ a, walsh a x * walsh a y) * inner ℝ (f y) (f x) := by
      simp only [Finset.sum_mul, mul_assoc]
    _ = _ := by simp [walsh_orthog]

theorem coeff_diff (f : Bits I → E) (v a : Bits I) :
    coeff (fun x => f (x + v) - f x) a = (walsh a v - 1) • coeff f a := by
  have h : (∑ x, walsh a x • f (x + v)) = ∑ x, (walsh a v * walsh a x) • f x := by
    apply Fintype.sum_equiv (Equiv.addRight v)
    intro x
    change walsh a x • f (x + v) = (walsh a v * walsh a (x + v)) • f (x + v)
    rw [walsh_add]
    rw [show walsh a v * (walsh a x * walsh a v) = walsh a x by
      calc
        _ = walsh a x * (walsh a v)^2 := by ring
        _ = _ := by simp [walsh, parity_sq]]
  simp only [coeff, smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul]
  rw [h, ← Finset.sum_sub_distrib]
  simp only [sub_mul, one_mul, sub_smul]

theorem energy (f : Bits I → E) (v : Bits I) :
    (Fintype.card (Bits I) : ℝ) * ∑ x, ‖f (x + v) - f x‖ ^ 2 =
      ∑ a, (walsh a v - 1)^2 * ‖coeff f a‖ ^ 2 := by
  rw [← parseval (fun x => f (x + v) - f x)]
  apply Finset.sum_congr rfl
  intro a ha
  rw [coeff_diff, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

end

/- The rank of the difference defines a metric on square binary matrices. -/

abbrev Mat (n : ℕ) := (Fin n × Fin n) → ZMod 2
abbrev Vec (n : ℕ) := Fin n → ZMod 2

def matrix {n : ℕ} (a : Mat n) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  Matrix.of fun i j => a (i,j)

theorem matrix_injective (n : ℕ) : Function.Injective (@matrix n) := by
  intro a b h
  funext ⟨i,j⟩
  exact congrArg (fun m : Matrix (Fin n) (Fin n) (ZMod 2) => m i j) h

theorem matrix_add {n : ℕ} (a b : Mat n) : matrix (a + b) = matrix a + matrix b := rfl

theorem matrix_zero (n : ℕ) : matrix (0 : Mat n) = 0 := rfl

def outer {n : ℕ} (u v : Vec n) : Mat n := fun ij => u ij.1 * v ij.2

def diagonal (n : ℕ) : Mat n := fun ij => if ij.1 = ij.2 then 1 else 0

theorem matrix_rank_add {n : ℕ} (a b : Matrix (Fin n) (Fin n) (ZMod 2)) :
    (a+b).rank ≤ a.rank + b.rank := by
  unfold Matrix.rank
  have hlin : (a+b).mulVecLin = a.mulVecLin + b.mulVecLin :=
    (Matrix.toLin').map_add a b
  rw [hlin]
  apply (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
  have h := Submodule.finrank_sup_add_finrank_inf_eq a.mulVecLin.range b.mulVecLin.range
  omega

theorem matrix_rank_eq_zero {n : ℕ} (a : Matrix (Fin n) (Fin n) (ZMod 2)) :
    a.rank = 0 ↔ a = 0 := by
  unfold Matrix.rank
  rw [Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
  change Matrix.toLin' a = 0 ↔ a = 0
  rw [← map_zero (Matrix.toLin' : _ ≃ₗ[ZMod 2] _)]
  exact (Matrix.toLin'.injective.eq_iff)

theorem outer_rank {n : ℕ} (u v : Vec n) : (matrix (outer u v)).rank ≤ 1 := by
  have h := Matrix.rank_vecMulVec u v
  change (Matrix.toLin' (matrix (outer u v))).rank ≤ 1 at h
  change Cardinal.toNat (Matrix.toLin' (matrix (outer u v))).rank ≤ 1
  have he : Cardinal.toNat (1 : Cardinal) = 1 := by simp
  rw [← he]
  exact Cardinal.toNat_le_toNat h (by simp)

theorem diagonal_rank (n : ℕ) : (matrix (diagonal n)).rank = n := by
  have h : matrix (diagonal n) = 1 := by
    ext i j
    simp [matrix, diagonal, Matrix.one_apply]
  rw [h, Matrix.rank_one, Fintype.card_fin]

noncomputable def matrixDist {n : ℕ} (a b : Mat n) : ℝ :=
  ((matrix (a + b)).rank : ℝ) / (n + 1)

noncomputable instance matMetric (n : ℕ) : MetricSpace (Mat n) where
  dist := matrixDist
  dist_self x := by simp [matrixDist, bits_add_self, matrix_zero]
  dist_comm x y := by simp [matrixDist, add_comm]
  dist_triangle x y z := by
    have he : (x + y) + (y + z) = x + z := by
      rw [add_assoc x, ← add_assoc y, bits_add_self, zero_add]
    have h := matrix_rank_add (matrix (x+y)) (matrix (y+z))
    rw [← matrix_add, he] at h
    unfold matrixDist
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast h
  eq_of_dist_eq_zero := by
    intro x y h
    change matrixDist x y = 0 at h
    have hd : (0 : ℝ) < n + 1 := by positivity
    have hzero := (div_eq_zero_iff.mp h).resolve_right hd.ne'
    have hn : (matrix (x+y)).rank = 0 := by exact_mod_cast hzero
    have he := matrix_injective n ((matrix_rank_eq_zero _).mp hn |>.trans (matrix_zero n).symm)
    calc
      x = (x + y) + y := by rw [add_assoc, bits_add_self, add_zero]
      _ = y := by simp [he]

theorem mat_bound (n : ℕ) (x y : Mat n) : dist x y ≤ 1 := by
  change matrixDist x y ≤ 1
  apply (div_le_iff₀ (by positivity)).mpr
  have h := Matrix.rank_le_card_width (matrix (x+y))
  rw [Fintype.card_fin] at h
  have hcast : ((matrix (x+y)).rank : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
  simpa using hcast.trans (le_add_of_nonneg_right (show (0 : ℝ) ≤ 1 by norm_num))

theorem mat_diag {n : ℕ} (x : Mat n) :
    dist (x + diagonal n) x = (n : ℝ) / (n + 1) := by
  change matrixDist _ _ = _
  have h : x + diagonal n + x = diagonal n := by
    rw [add_comm x (diagonal n), add_assoc, bits_add_self, add_zero]
  simp [matrixDist, h, diagonal_rank]

theorem mat_outer {n : ℕ} (x : Mat n) (u v : Vec n) :
    dist (x + outer u v) x ≤ 1 / (n + 1 : ℝ) := by
  change matrixDist _ _ ≤ _
  have h : x + outer u v + x = outer u v := by
    rw [add_comm x (outer u v), add_assoc, bits_add_self, add_zero]
  rw [matrixDist, h]
  exact div_le_div_of_nonneg_right (by exact_mod_cast outer_rank u v) (by positivity)


def weight {n : ℕ} (a v : Mat n) : ℝ := (walsh a v - 1)^2

theorem weight_le {n : ℕ} (a v : Mat n) : weight a v ≤ 4 := by
  unfold weight walsh parity
  split <;> norm_num

theorem weight_small {n : ℕ} {a v : Mat n} (h : weight a v < 4) :
    bitDot a v = 0 := by
  by_contra he
  norm_num [weight, walsh, parity, he] at h

theorem outer_add_left {n : ℕ} (u u' v : Vec n) :
    outer (u + u') v = outer u v + outer u' v := by
  funext ij
  exact add_mul _ _ _

theorem outer_add_right {n : ℕ} (u v v' : Vec n) :
    outer u (v + v') = outer u v + outer u v' := by
  funext ij
  exact mul_add _ _ _

/- A nontrivial character takes the value −1 on at least a quarter of the
outer products. Toggle a row and a column at a nonzero entry of the character. -/

theorem weight_compare {n : ℕ} (a w : Mat n) :
    (Fintype.card (Vec n × Vec n) : ℝ) * weight a w ≤
      4 * ∑ p : Vec n × Vec n, weight a (outer p.1 p.2) := by
  classical
  by_cases ha : a = 0
  · subst a
    simp [weight, walsh, bitDot, parity]
  obtain ⟨⟨i,j⟩, hij⟩ : ∃ ij, a ij ≠ 0 := by
    by_contra! he
    exact ha (funext he)
  let e : Vec n := fun k => if k = i then 1 else 0
  let d : Vec n := fun k => if k = j then 1 else 0
  have hunit : bitDot a (outer e d) = 1 := by
    have haij : a (i,j) = 1 := (bit_zero_or_one _).resolve_left hij
    simpa [bitDot, outer, Fintype.sum_prod_type, e, d, ite_mul, mul_ite] using haij
  let b (u v : Vec n) := weight a (outer u v)
  have hpoint (u v : Vec n) : 4 ≤ b u v + b (u+e) v + b u (v+d) + b (u+e) (v+d) := by
    by_contra! h
    have h0 : 0 ≤ b u v := sq_nonneg _
    have h1 : 0 ≤ b (u+e) v := sq_nonneg _
    have h2 : 0 ≤ b u (v+d) := sq_nonneg _
    have h3 : 0 ≤ b (u+e) (v+d) := sq_nonneg _
    have hz0 : bitDot a (outer u v) = 0 := weight_small (by change b u v < 4; linarith)
    have hz1 : bitDot a (outer (u+e) v) = 0 := weight_small (by change b (u+e) v < 4; linarith)
    have hz2 : bitDot a (outer u (v+d)) = 0 := weight_small (by change b u (v+d) < 4; linarith)
    have hz3 : bitDot a (outer (u+e) (v+d)) = 0 :=
      weight_small (by change b (u+e) (v+d) < 4; linarith)
    rw [outer_add_left, bitDot_add, hz0, zero_add] at hz1
    rw [outer_add_right, bitDot_add, hz0, zero_add] at hz2
    simp [outer_add_left, outer_add_right, bitDot_add, hz0, hz1, hz2, hunit] at hz3
  have hreindex (p₁ p₂ : Equiv.Perm (Vec n)) :
      ∑ p : Vec n × Vec n, b (p₁ p.1) (p₂ p.2) = ∑ p : Vec n × Vec n, b p.1 p.2 :=
    Fintype.sum_equiv (Equiv.prodCongr p₁ p₂) _ _ (fun _ => rfl)
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Vec n × Vec n)))
    (fun p _ => hpoint p.1 p.2)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  rw [show (∑ p : Vec n × Vec n, b (p.1+e) p.2) = ∑ p : Vec n × Vec n, b p.1 p.2 from
      hreindex (Equiv.addRight e) (Equiv.refl _),
    show (∑ p : Vec n × Vec n, b p.1 (p.2+d)) = ∑ p : Vec n × Vec n, b p.1 p.2 from
      hreindex (Equiv.refl _) (Equiv.addRight d),
    show (∑ p : Vec n × Vec n, b (p.1+e) (p.2+d)) = ∑ p : Vec n × Vec n, b p.1 p.2 from
      hreindex (Equiv.addRight e) (Equiv.addRight d)] at hs
  calc
    _ ≤ (Fintype.card (Vec n × Vec n) : ℝ) * 4 :=
      mul_le_mul_of_nonneg_left (weight_le _ _) (by positivity)
    _ ≤ _ := by change _ ≤ 4 * ∑ p : Vec n × Vec n, b p.1 p.2; linarith

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem matrix_energy {n : ℕ} (f : Mat n → E) (w : Mat n) :
    (Fintype.card (Vec n × Vec n) : ℝ) * ∑ x, ‖f (x + w) - f x‖ ^ 2 ≤
      4 * ∑ p : Vec n × Vec n, ∑ x, ‖f (x + outer p.1 p.2) - f x‖ ^ 2 := by
  let N : ℝ := Fintype.card (Mat n)
  let D : ℝ := Fintype.card (Vec n × Vec n)
  let Q (a : Mat n) := ‖coeff f a‖ ^ 2
  let S (v : Mat n) := ∑ x, ‖f (x + v) - f x‖ ^ 2
  have he (v : Mat n) : N * S v = ∑ a, weight a v * Q a := energy f v
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  apply (mul_le_mul_iff_right₀ hN).mp
  change N * (D * S w) ≤ N * (4 * ∑ p : Vec n × Vec n, S (outer p.1 p.2))
  calc
    _ = D * (N * S w) := by ring
    _ = ∑ a, (D * weight a w) * Q a := by
      rw [he, Finset.mul_sum]
      simp only [mul_assoc]
    _ ≤ ∑ a, (4 * (∑ p : Vec n × Vec n, weight a (outer p.1 p.2))) * Q a := by
      exact Finset.sum_le_sum (fun a _ =>
        mul_le_mul_of_nonneg_right (weight_compare a w) (sq_nonneg _))
    _ = 4 * ∑ p : Vec n × Vec n, ∑ a, weight a (outer p.1 p.2) * Q a := by
      simp only [mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = N * (4 * ∑ p : Vec n × Vec n, S (outer p.1 p.2)) := by
      simp only [← he, ← Finset.mul_sum]
      ring

end

/- Shrink the finite components toward a common accumulation point. Each radius
is controlled by the total number of points through that component. -/

section Glue
variable (A : ℕ → Type) [∀ n, Fintype (A n)]

abbrev Wedge := Option (Σ n, A n)

def head (k : ℕ) : ℕ := ∑ n ∈ Finset.range k, Fintype.card (A n)

noncomputable def radius (n : ℕ) : ℝ := 1 / (2 * (↑(head A (n+1)) + 1))

theorem radius_pos (n : ℕ) : 0 < radius A n := by
  unfold radius
  positivity

theorem head_mono : Monotone (head A) := by
  intro m n h
  exact Finset.sum_le_sum_of_subset (Finset.range_mono h)

theorem radius_anti : Antitone (radius A) := by
  intro m n h
  apply one_div_le_one_div_of_le (by positivity)
  gcongr
  exact head_mono A (Nat.succ_le_succ h)

theorem le_head [∀ n, Nonempty (A n)] (k : ℕ) : k ≤ head A k := by
  calc
    k = ∑ _ ∈ Finset.range k, 1 := by simp
    _ ≤ head A k := Finset.sum_le_sum (fun _ _ => Fintype.card_pos)

theorem radius_small [∀ n, Nonempty (A n)] {ε : ℝ} (hε : 0 < ε) : ∃ k, 2 * radius A k < ε := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hh : (k : ℝ) ≤ (head A (k+1) : ℝ) :=
    Nat.cast_le.mpr ((Nat.le_succ _).trans (le_head A _))
  refine ⟨k, ?_⟩
  have hden : 0 < 2 * ((head A (k+1) : ℝ) + 1) := by positivity
  have hmul := (div_lt_iff₀ hε).mp hk
  have hmul' := mul_le_mul_of_nonneg_right hh hε.le
  unfold radius
  rw [← mul_div_assoc]
  apply (div_lt_iff₀ hden).2
  nlinarith

noncomputable def headPoints (k : ℕ) : Finset (Σ n, A n) :=
  (Finset.range k).sigma (fun _ => Finset.univ)

theorem card_headPoints (k : ℕ) : (headPoints A k).card = head A k := by
  simp [headPoints, head]

variable {A} [∀ n, MetricSpace (A n)]

noncomputable def wedgeDist : Wedge A → Wedge A → ℝ
  | none, none => 0
  | none, some ⟨n, _⟩ => radius A n
  | some ⟨n, _⟩, none => radius A n
  | some ⟨n, x⟩, some ⟨m, y⟩ =>
      if h : n = m then radius A n * dist x (h.symm ▸ y) else radius A n + radius A m

theorem wedgeDist_same (n : ℕ) (x y : A n) :
    wedgeDist (some ⟨n, x⟩) (some ⟨n, y⟩) = radius A n * dist x y := by
  simp [wedgeDist]

theorem wedgeDist_diff {n m : ℕ} (h : n ≠ m) (x : A n) (y : A m) :
    wedgeDist (some ⟨n, x⟩) (some ⟨m, y⟩) = radius A n + radius A m := by
  simp [wedgeDist, h]

theorem wedgeDist_comm (x y : Wedge A) : wedgeDist x y = wedgeDist y x := by
  rcases x with _ | ⟨n,x⟩ <;> rcases y with _ | ⟨m,y⟩
  · rfl
  · rfl
  · rfl
  · by_cases h : n = m
    · subst m
      simp [wedgeDist_same, dist_comm]
    · simp [wedgeDist_diff h, wedgeDist_diff (Ne.symm h), add_comm]

theorem wedgeDist_bound (hb : ∀ n (x y : A n), dist x y ≤ 1) (n : ℕ) (x y : A n) :
    wedgeDist (some ⟨n, x⟩) (some ⟨n, y⟩) ≤ radius A n := by
  rw [wedgeDist_same]
  exact mul_le_of_le_one_right (radius_pos A n).le (hb n x y)

theorem wedgeDist_triangle (hb : ∀ n (x y : A n), dist x y ≤ 1) (x y z : Wedge A) :
    wedgeDist x z ≤ wedgeDist x y + wedgeDist y z := by
  rcases x with _ | ⟨n,x⟩ <;> rcases y with _ | ⟨m,y⟩ <;> rcases z with _ | ⟨k,z⟩
  · simp [wedgeDist]
  · simp [wedgeDist]
  · change 0 ≤ radius A m + radius A m
    exact add_nonneg (radius_pos A m).le (radius_pos A m).le
  · by_cases h : m = k
    · subst k
      rw [wedgeDist_same]
      change radius A m ≤ radius A m + radius A m * dist y z
      have := mul_nonneg (radius_pos A m).le (dist_nonneg (x := y) (y := z))
      linarith
    · rw [wedgeDist_diff h]
      change radius A k ≤ radius A m + (radius A m + radius A k)
      linarith [radius_pos A m]
  · simp [wedgeDist]
  · by_cases h : n = k
    · subst k
      have := wedgeDist_bound hb n x z
      change wedgeDist _ _ ≤ radius A n + radius A n
      linarith [radius_pos A n]
    · rw [wedgeDist_diff h]
      rfl
  · by_cases h : n = m
    · subst m
      rw [wedgeDist_same]
      change radius A n ≤ radius A n * dist x y + radius A n
      have := mul_nonneg (radius_pos A n).le (dist_nonneg (x := x) (y := y))
      linarith
    · rw [wedgeDist_diff h]
      change radius A n ≤ radius A n + radius A m + radius A m
      linarith [radius_pos A m]
  · by_cases hnm : n = m
    · subst m
      by_cases hnk : n = k
      · subst k
        simp only [wedgeDist_same, ← mul_add]
        exact mul_le_mul_of_nonneg_left (dist_triangle x y z) (radius_pos A n).le
      · rw [wedgeDist_diff hnk, wedgeDist_diff hnk, wedgeDist_same]
        have := mul_nonneg (radius_pos A n).le (dist_nonneg (x := x) (y := y))
        linarith
    · by_cases hmk : m = k
      · subst k
        rw [wedgeDist_diff hnm, wedgeDist_diff hnm, wedgeDist_same]
        have := mul_nonneg (radius_pos A m).le (dist_nonneg (x := y) (y := z))
        linarith
      · by_cases hnk : n = k
        · subst k
          rw [wedgeDist_diff hnm, wedgeDist_diff hmk]
          linarith [wedgeDist_bound hb n x z, radius_pos A n, radius_pos A m]
        · rw [wedgeDist_diff hnm, wedgeDist_diff hmk, wedgeDist_diff hnk]
          linarith [radius_pos A m]

noncomputable abbrev wedgeMetric (hb : ∀ n (x y : A n), dist x y ≤ 1) : MetricSpace (Wedge A) where
  dist := wedgeDist
  dist_self x := by
    rcases x with _ | ⟨n,x⟩
    · rfl
    · simp [wedgeDist_same]
  dist_comm := wedgeDist_comm
  dist_triangle := wedgeDist_triangle hb
  eq_of_dist_eq_zero := by
    intro x y h
    rcases x with _ | ⟨n,x⟩ <;> rcases y with _ | ⟨m,y⟩
    · rfl
    · exact ((radius_pos A m).ne' h).elim
    · exact ((radius_pos A n).ne' h).elim
    · by_cases hnm : n = m
      · subst m
        rw [wedgeDist_same] at h
        have he := (mul_eq_zero.mp h).resolve_left (radius_pos A n).ne'
        rw [dist_eq_zero.mp he]
      · rw [wedgeDist_diff hnm] at h
        linarith [radius_pos A n, radius_pos A m]

variable (A)

theorem wedge_compact [∀ n, Nonempty (A n)] (hb : ∀ n (x y : A n), dist x y ≤ 1) :
    @CompactSpace (Wedge A) (wedgeMetric hb).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := by
  let _ : MetricSpace (Wedge A) := wedgeMetric hb
  change CompactSpace (Wedge A)
  classical
  apply isCompact_univ_iff.mp
  rw [isCompact_iff_finite_subcover]
  intro ι U ho hu
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hu (Set.mem_univ (none : Wedge A)))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (ho i) none hi
  obtain ⟨k, hk⟩ := radius_small A hε
  have hc (x : Σ n, A n) : ∃ j, some x ∈ U j :=
    Set.mem_iUnion.mp (hu (Set.mem_univ (some x : Wedge A)))
  choose g hg using hc
  refine ⟨insert i ((headPoints A k).image g), ?_⟩
  intro x _
  simp only [Set.mem_iUnion]
  rcases x with _ | ⟨n, x⟩
  · exact ⟨i, Finset.mem_insert_self _ _, hi⟩
  · by_cases hn : n < k
    · exact ⟨g ⟨n,x⟩, Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨⟨n,x⟩, by simp [headPoints, hn], rfl⟩), hg ⟨n,x⟩⟩
    · refine ⟨i, Finset.mem_insert_self _ _, hball ?_⟩
      change radius A n < ε
      have hr := radius_anti A (le_of_not_gt hn)
      linarith [radius_pos A k]

def tail (k : ℕ) : Set (Wedge A)
  | none => True
  | some x => k ≤ x.1

theorem tail_dist (hb : ∀ n (x y : A n), dist x y ≤ 1) {k : ℕ}
    {x y : Wedge A} (hx : x ∈ tail A k) (hy : y ∈ tail A k) :
    wedgeDist x y ≤ 2 * radius A k := by
  rcases x with _ | ⟨n,x⟩ <;> rcases y with _ | ⟨m,y⟩
  · change 0 ≤ 2 * radius A k
    exact mul_nonneg (by norm_num) (radius_pos A k).le
  · change radius A m ≤ 2 * radius A k
    have hm := radius_anti A (show k ≤ m from hy)
    linarith [radius_pos A k]
  · change radius A n ≤ 2 * radius A k
    have hn := radius_anti A (show k ≤ n from hx)
    linarith [radius_pos A k]
  · have hn := radius_anti A (show k ≤ n from hx)
    have hm := radius_anti A (show k ≤ m from hy)
    by_cases h : n = m
    · subst m
      linarith [wedgeDist_bound hb n x y, radius_pos A k]
    · rw [wedgeDist_diff h]
      linarith

/- Cover the tail by one set and each earlier point by its singleton. -/

theorem wedge_box [∀ n, Nonempty (A n)] (hb : ∀ n (x y : A n), dist x y ≤ 1) :
    @OMA.S_mo_291580.HasFiniteUpperBoxDimension (Wedge A) (wedgeMetric hb) := by
  let _ : MetricSpace (Wedge A) := wedgeMetric hb
  change OMA.S_mo_291580.HasFiniteUpperBoxDimension (Wedge A)
  classical
  refine ⟨1, 1, by norm_num, by norm_num, ?_⟩
  intro ε hε hε'
  have hex : ∃ k, 2 * radius A k ≤ ε := by
    obtain ⟨k, hk⟩ := radius_small A hε
    exact ⟨k, hk.le⟩
  let k := Nat.find hex
  let f : (Σ n, A n) → Set (Wedge A) := fun x => {some x}
  refine ⟨insert (tail A k) ((headPoints A k).image f), ?_, ?_, ?_⟩
  · intro x
    rcases x with _ | ⟨n,x⟩
    · exact ⟨_, Finset.mem_insert_self _ _, trivial⟩
    · by_cases hn : n < k
      · exact ⟨f ⟨n,x⟩, Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨⟨n,x⟩, by simp [headPoints, hn], rfl⟩), rfl⟩
      · exact ⟨_, Finset.mem_insert_self _ _, le_of_not_gt hn⟩
  · intro s hs x hx y hy
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact (tail_dist A hb hx hy).trans (Nat.find_spec hex)
    · obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hs
      have ex : x = some z := hx
      have ey : y = some z := hy
      subst x
      subst y
      simpa using hε.le
  · rw [Real.rpow_one]
    have hcard : (insert (tail A k) ((headPoints A k).image f)).card ≤ head A k + 1 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        (Finset.card_image_le.trans (card_headPoints A k).le))
    refine (Nat.cast_le.mpr hcard).trans ?_
    push_cast
    cases hk : k with
    | zero =>
        simp only [head, Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_add]
        exact (le_div_iff₀ hε).2 (by simpa using hε'.le)
    | succ j =>
        have hj : j < Nat.find hex := by change j < k; omega
        have hlarge : ε < 2 * radius A j := lt_of_not_ge (Nat.find_min hex hj)
        unfold radius at hlarge
        rw [← mul_div_assoc] at hlarge
        have hden : 0 < 2 * ((head A (j + 1) : ℝ) + 1) := by positivity
        have hh := (lt_div_iff₀ hden).mp hlarge
        apply (le_div_iff₀ hε).mpr
        nlinarith

end Glue

theorem box_isometry {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {e : Y → X} (he : Isometry e) (h : OMA.S_mo_291580.HasFiniteUpperBoxDimension X) :
    OMA.S_mo_291580.HasFiniteUpperBoxDimension Y := by
  classical
  obtain ⟨d, δ, hd, hδ, hb⟩ := h
  refine ⟨d, δ, hd, hδ, ?_⟩
  intro ε hε hεδ
  obtain ⟨U, hc, hm, hcount⟩ := hb ε hε hεδ
  refine ⟨U.image (fun s => e ⁻¹' s), ?_, ?_, (Nat.cast_le.mpr Finset.card_image_le).trans hcount⟩
  · intro y
    obtain ⟨s, hsu, hs⟩ := hc (e y)
    exact ⟨e ⁻¹' s, Finset.mem_image.mpr ⟨s, hsu, rfl⟩, hs⟩
  · intro s hs x hx y hy
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
    rw [← he.dist_eq]
    exact hm t ht (e x) hx (e y) hy

end Mo291580

open Mo291580

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_291580.main) := by
  intro h
  let _ : MetricSpace (Wedge Mat) := wedgeMetric mat_bound
  let _ : CompactSpace (Wedge Mat) := wedge_compact Mat mat_bound
  -- The statement quantifies over metric spaces in an arbitrary universe.
  let Y := ULift (Wedge Mat)
  have h' := @h Y
  let e : Y ≃ Wedge Mat := Equiv.ulift
  let liftedMetric : MetricSpace Y := MetricSpace.induced e e.injective inferInstance
  have he : Isometry e := fun _ _ => rfl
  have he' : Isometry e.symm := by
    intro x y
    change edist (e (e.symm x)) (e (e.symm y)) = edist x y
    simp
  let liftedCompact : CompactSpace Y := Function.Surjective.compactSpace he'.continuous e.symm.surjective
  obtain ⟨f, c, C, α, hc, hC, hα, hf⟩ := @h' liftedMetric liftedCompact (box_isometry he (wedge_box Mat mat_bound))
  have hratio : 0 ≤ 2 * C / c := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt ((2 * C / c) ^ α⁻¹)
  have hlarge : 2 * C / c < (n : ℝ) ^ α :=
    (Real.rpow_inv_lt_iff_of_pos hratio (by positivity) hα).mp hn

  let p (x : Mat n) : Y := ⟨some ⟨n,x⟩⟩
  let g (x : Mat n) := f (p x)
  let s : ℝ := radius Mat n / (n + 1)
  have hs : 0 < s := div_pos (radius_pos Mat n) (by positivity)
  have heq (x y : Mat n) : dist (p x) (p y) = radius Mat n * dist x y :=
    wedgeDist_same n x y
  have hdiag (x : Mat n) : dist (p (x + diagonal n)) (p x) = s * (n : ℝ) := by
    rw [heq, mat_diag]
    simp only [s, div_eq_mul_inv]
    ring
  have houter (x : Mat n) (u v : Vec n) : dist (p (x + outer u v)) (p x) ≤ s := by
    rw [heq]
    calc
      _ ≤ radius Mat n * (1 / (n + 1 : ℝ)) :=
        mul_le_mul_of_nonneg_left (mat_outer x u v) (radius_pos Mat n).le
      _ = s := by simp [s, div_eq_mul_inv]

  -- Compare translation by the identity with translations by outer products.
  let L := c * (s * (n : ℝ)) ^ α
  let U := C * s ^ α
  have hL : 0 ≤ L := mul_nonneg hc.le (Real.rpow_nonneg (by positivity) _)
  have hU : 0 ≤ U := mul_nonneg hC.le (Real.rpow_nonneg hs.le _)
  have hlow (x : Mat n) : L ^ 2 ≤ ‖g (x + diagonal n) - g x‖ ^ 2 := by
    apply (sq_le_sq₀ hL (norm_nonneg _)).2
    calc
      L = c * dist (p (x + diagonal n)) (p x) ^ α := by rw [hdiag]
      _ ≤ dist (f (p (x + diagonal n))) (f (p x)) := (hf _ _).1
      _ = _ := dist_eq_norm _ _
  have hupp (x : Mat n) (u v : Vec n) : ‖g (x + outer u v) - g x‖ ^ 2 ≤ U ^ 2 := by
    apply (sq_le_sq₀ (norm_nonneg _) hU).2
    rw [← dist_eq_norm]
    change dist (f (p (x + outer u v))) (f (p x)) ≤ U
    exact (hf _ _).2.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg (houter x u v) hα.le) hC.le)

  let N : ℝ := Fintype.card (Mat n)
  let D : ℝ := Fintype.card (Vec n × Vec n)
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hD : 0 < D := Nat.cast_pos.mpr Fintype.card_pos
  have hsumL : N * L ^ 2 ≤ ∑ x, ‖g (x + diagonal n) - g x‖ ^ 2 := by
    calc
      N * L ^ 2 = ∑ _ : Mat n, L ^ 2 := by simp [N, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum (fun x _ => hlow x)
  have hsumU (u v : Vec n) :
      ∑ x, ‖g (x + outer u v) - g x‖ ^ 2 ≤ N * U ^ 2 := by
    calc
      _ ≤ ∑ _ : Mat n, U ^ 2 := Finset.sum_le_sum (fun x _ => hupp x u v)
      _ = _ := by simp [N, nsmul_eq_mul]
  have hsq : L ^ 2 ≤ (2 * U) ^ 2 := by
    apply (mul_le_mul_iff_right₀ (mul_pos hD hN)).mp
    calc
      (D * N) * L ^ 2 = D * (N * L ^ 2) := by ring
      _ ≤ D * ∑ x, ‖g (x + diagonal n) - g x‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hsumL hD.le
      _ ≤ 4 * ∑ q : Vec n × Vec n, ∑ x, ‖g (x + outer q.1 q.2) - g x‖ ^ 2 :=
        matrix_energy g (diagonal n)
      _ ≤ 4 * ∑ _ : Vec n × Vec n, N * U ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun q _ => hsumU q.1 q.2)) (by norm_num)
      _ = (D * N) * (2 * U) ^ 2 := by simp [D, nsmul_eq_mul]; ring

  have hpow := (sq_le_sq₀ hL (mul_nonneg (by norm_num) hU)).mp hsq
  change c * (s * (n : ℝ)) ^ α ≤ 2 * (C * s ^ α) at hpow
  rw [Real.mul_rpow hs.le (by positivity)] at hpow
  have hbound : c * (n : ℝ) ^ α ≤ 2 * C := by
    apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hs α)).mp
    calc
      c * (n : ℝ) ^ α * s ^ α = c * (s ^ α * (n : ℝ) ^ α) := by ring
      _ ≤ 2 * (C * s ^ α) := hpow
      _ = 2 * C * s ^ α := by ring
  have hfinal : (n : ℝ) ^ α ≤ 2 * C / c :=
    (le_div_iff₀ hc).2 (by simpa [mul_comm] using hbound)
  exact (not_lt_of_ge hfinal) hlarge
