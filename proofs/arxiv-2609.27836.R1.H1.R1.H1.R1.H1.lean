import OMAReductions.R_arxiv_2609_27836_R1_H1_R1_H1_R1

/-! Finite path identities for the adjacent-block separation estimate. -/

open scoped BigOperators Matrix InnerProductSpace
open OMA.S_arxiv_2609_27836

namespace AdjacentBlockProof

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bb39be29af/reductions/arxiv-2609.27836.R1.H1.R1.H1.R1.lean#L203-L257
private lemma pathWeight_nonneg {m n : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (w : OMA.S_arxiv_2609_27836.Path m n) : 0 ≤ pathWeight P π w :=
  mul_nonneg (hP.1 _).le (Finset.prod_nonneg fun _ _ => hP.2.2.1 _ _)

private def pathExpect {m n : ℕ} (P : StateKernel m) (π : Fin m → ℝ)
    (F : OMA.S_arxiv_2609_27836.Path m n → ℝ) : ℝ :=
  ∑ w, pathWeight P π w * F w

-- Adapted to all finite state spaces from the path-extension identities in
-- proofs/arxiv-2609.27836.R1.H2.lean, credited there to claudevsmith-coder.
private lemma pathWeight_snoc {m n : ℕ} (P : StateKernel m) (π : Fin m → ℝ)
    (w : OMA.S_arxiv_2609_27836.Path m n) (a : Fin m) :
    pathWeight P π (Fin.snoc w a) = pathWeight P π w * P (w (Fin.last n)) a := by
  unfold pathWeight
  rw [Fin.prod_univ_castSucc]
  have hzero : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
  have hlast : (Fin.last n).succ = Fin.last (n + 1) := rfl
  rw [hzero, hlast]
  simp_rw [← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.snoc_last]
  ring

private lemma pathWeight_cons {m n : ℕ} (P : StateKernel m) (π : Fin m → ℝ)
    (a : Fin m) (w : OMA.S_arxiv_2609_27836.Path m n) :
    pathWeight P π (Fin.cons a w) =
      π a * P a (w 0) * ∏ i : Fin n, P (w i.castSucc) (w i.succ) := by
  unfold pathWeight
  rw [Fin.prod_univ_succ]
  simp [mul_assoc]

private lemma pathExpect_init {m n : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (F : OMA.S_arxiv_2609_27836.Path m n → ℝ) :
    pathExpect P π (fun w : OMA.S_arxiv_2609_27836.Path m (n + 1) => F (Fin.init w)) = pathExpect P π F := by
  unfold pathExpect
  rw [← (Fin.snocEquiv (fun _ : Fin (n + 2) => Fin m)).sum_comp]
  change (∑ p : Fin m × OMA.S_arxiv_2609_27836.Path m n,
    pathWeight P π (Fin.snoc p.2 p.1) *
      F (Fin.init (Fin.snoc (α := fun _ : Fin (n + 2) => Fin m) p.2 p.1))) = _
  simp only [pathWeight_snoc, Fin.init_snoc]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  calc
    _ = ∑ a : Fin m, (pathWeight P π w * F w) * P (w (Fin.last n)) a :=
      Finset.sum_congr rfl fun a _ => mul_right_comm _ _ _
    _ = _ := by rw [← Finset.mul_sum, hP.2.2.2.1, mul_one]

-- The reversal identity generalizes the two-state version in the merged proof of R1.H2.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-2609.27836.R1.H2.lean#L184-L261
private def revPath {m n : ℕ} : OMA.S_arxiv_2609_27836.Path m n ≃ OMA.S_arxiv_2609_27836.Path m n where
  toFun w i := w i.rev
  invFun w i := w i.rev
  left_inv w := by ext i; simp
  right_inv w := by ext i; simp

private lemma pathWeight_rev {m n : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (w : OMA.S_arxiv_2609_27836.Path m n) :
    pathWeight P π (revPath w) = pathWeight P π w := by
  induction n with
  | zero => simp [pathWeight, revPath]
  | succ n ih =>
    have hstep : revPath w = Fin.cons (w (Fin.last (n + 1))) (revPath (Fin.init w)) := by
      ext i
      refine Fin.cases ?_ ?_ i
      · simp [revPath, Fin.rev_zero]
      · intro j
        simp only [revPath, Equiv.coe_fn_mk, Fin.cons_succ, Fin.init, Fin.rev_succ]
    rw [hstep, pathWeight_cons]
    have h0 : revPath (Fin.init w) 0 = w (Fin.last n).castSucc := by
      simp [revPath, Fin.init, Fin.rev_zero]
    rw [h0, hP.2.2.2.2.1 (w (Fin.last (n + 1))) (w (Fin.last n).castSucc)]
    have hm : π (w (Fin.last n).castSucc) * P (w (Fin.last n).castSucc) (w (Fin.last (n + 1))) *
        ∏ i : Fin n, P (revPath (Fin.init w) i.castSucc) (revPath (Fin.init w) i.succ) =
        pathWeight P π (revPath (Fin.init w)) * P (w (Fin.last n).castSucc) (w (Fin.last (n + 1))) := by
      rw [pathWeight, h0]
      ring
    rw [hm, ih (Fin.init w)]
    conv_rhs => rw [← Fin.snoc_init_self w, pathWeight_snoc]
    rfl

private lemma occupation_rev {m r : ℕ} (w : Fin r → Fin m) :
    occupation (fun i => w i.rev) = occupation w := by
  funext x
  unfold occupation
  have h (F : Fin r → ℕ) := Equiv.sum_comp Fin.revPerm F
  simpa only [Finset.sum_boole, Nat.cast_id, Fin.revPerm_apply] using
    h (fun i => if w i = x then 1 else 0)

private lemma pair_endpoints {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (k : ℕ) (u v : Fin m → ℝ) :
    pathExpect P π (fun w : OMA.S_arxiv_2609_27836.Path m k => u (w 0) * v (w (Fin.last k))) =
      ∑ i, π i * u i * ((P ^ k) *ᵥ v) i := by
  induction k generalizing v with
  | zero =>
    unfold pathExpect
    rw [← (Equiv.funUnique (Fin 1) (Fin m)).sum_comp]
    simp [pathWeight, Matrix.one_mulVec, mul_assoc]
  | succ k ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, ← ih]
    unfold pathExpect
    rw [← (Fin.snocEquiv (fun _ : Fin (k + 2) => Fin m)).sum_comp]
    change (∑ p : Fin m × OMA.S_arxiv_2609_27836.Path m k,
      pathWeight P π (Fin.snoc p.2 p.1) *
        (u (Fin.snoc (α := fun _ : Fin (k + 2) => Fin m) p.2 p.1 0) *
          v (Fin.snoc (α := fun _ : Fin (k + 2) => Fin m) p.2 p.1 (Fin.last (k + 1))))) = _
    have hz : (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc := rfl
    simp only [pathWeight_snoc, hz, Fin.snoc_castSucc, Fin.snoc_last]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w _
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring

private lemma mulVec_one {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) : P *ᵥ (fun _ => 1) = fun _ => 1 := by
  funext i
  simpa [Matrix.mulVec, dotProduct] using hP.2.2.2.1 i

private lemma power_mulVec_one {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (k : ℕ) : P ^ k *ᵥ (fun _ => 1) = fun _ => 1 := by
  induction k with
  | zero => simp [Matrix.one_mulVec]
  | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, mulVec_one hP, ih]

private lemma mass_one {m k : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) : ∑ w : OMA.S_arxiv_2609_27836.Path m k, pathWeight P π w = 1 := by
  simpa [pathExpect, power_mulVec_one hP k, hP.2.1] using
    pair_endpoints (P := P) (π := π) k (fun _ => 1) (fun _ => 1)

private def factors {m k : ℕ} (P : StateKernel m) (w : OMA.S_arxiv_2609_27836.Path m k) : ℝ :=
  ∏ i : Fin k, P (w i.castSucc) (w i.succ)

private lemma weight_append {m k : ℕ} (P : StateKernel m) (π : Fin m → ℝ)
    (u v : OMA.S_arxiv_2609_27836.Path m k) :
    pathWeight (n := (k + 1) + k) P π (Fin.append (m := k + 1) (n := k + 1) u v) =
      pathWeight P π u * P (u (Fin.last k)) (v 0) * factors P v := by
  unfold pathWeight factors
  rw [Fin.prod_univ_add, Fin.prod_univ_castSucc]
  have hu₀ : Fin.append (m := k + 1) (n := k + 1) u v 0 = u 0 :=
    Fin.append_left u v 0
  have hu (i : Fin k) :
      P (Fin.append (m := k + 1) (n := k + 1) u v (Fin.castAdd k i.castSucc).castSucc)
        (Fin.append (m := k + 1) (n := k + 1) u v (Fin.castAdd k i.castSucc).succ) = P (u i.castSucc) (u i.succ) := by
    rw [Fin.castSucc_castAdd, Fin.append_left]
    rw [show (Fin.castAdd k i.castSucc).succ = Fin.castAdd (k + 1) i.succ by ext; rfl,
      Fin.append_left]
  have hb :
      P (Fin.append (m := k + 1) (n := k + 1) u v (Fin.castAdd k (Fin.last k)).castSucc)
        (Fin.append (m := k + 1) (n := k + 1) u v (Fin.castAdd k (Fin.last k)).succ) = P (u (Fin.last k)) (v 0) := by
    rw [Fin.castSucc_castAdd, Fin.append_left]
    rw [show (Fin.castAdd k (Fin.last k)).succ = Fin.natAdd (k + 1) (0 : Fin (k + 1))
      by ext; simp [Fin.val_last], Fin.append_right]
  have hv (i : Fin k) :
      P (Fin.append (m := k + 1) (n := k + 1) u v (Fin.natAdd (k + 1) i).castSucc)
        (Fin.append (m := k + 1) (n := k + 1) u v (Fin.natAdd (k + 1) i).succ) = P (v i.castSucc) (v i.succ) := by
    rw [Fin.castSucc_natAdd, Fin.succ_natAdd, Fin.append_right, Fin.append_right]
  simp_rw [hu₀, hu, hb, hv]
  ring

private noncomputable def startMean {m k : ℕ} (P : StateKernel m)
    (F : OMA.S_arxiv_2609_27836.Path m k → ℝ) (i : Fin m) : ℝ :=
  ∑ w, if w 0 = i then factors P w * F w else 0

private lemma endpoint_start {m k : ℕ} (P : StateKernel m) (π : Fin m → ℝ)
    (F : OMA.S_arxiv_2609_27836.Path m k → ℝ) (q : Fin m → ℝ) :
    pathExpect P π (fun w => F w * q (w 0)) = ∑ i, π i * startMean P F i * q i := by
  symm
  unfold startMean
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  unfold pathExpect
  apply Finset.sum_congr rfl
  intro w _
  simp only [mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [pathWeight, factors]
  ring

private lemma endpoint_end {m k : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (F : OMA.S_arxiv_2609_27836.Path m k → ℝ)
    (hF : ∀ w, F (revPath w) = F w) (q : Fin m → ℝ) :
    pathExpect P π (fun w => F w * q (w (Fin.last k))) = ∑ i, π i * startMean P F i * q i := by
  rw [← endpoint_start]
  unfold pathExpect
  rw [← Equiv.sum_comp revPath]
  simp_rw [pathWeight_rev hP, hF]
  simp only [revPath, Equiv.coe_fn_mk, Fin.rev_last]

private lemma startMean_one {m k : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (i : Fin m) : startMean (k := k) P (fun _ => 1) i = 1 := by
  let d : Fin m → ℝ := fun j => if j = i then 1 else 0
  have hp := pair_endpoints (P := P) (π := π) k d (fun _ => 1)
  rw [power_mulVec_one hP] at hp
  have h := endpoint_start (k := k) P π (fun _ => 1) d
  have heq : (∑ j, π j * startMean (k := k) P (fun _ => 1) j * d j) = ∑ j, π j * d j :=
    h.symm.trans (by simpa only [one_mul, mul_one] using hp)
  have hi : π i * startMean (k := k) P (fun _ => 1) i = π i * 1 := by
    simpa [d, mul_ite, ite_mul] using heq
  exact mul_left_cancel₀ (hP.1 i).ne' hi

private def firstBlock {m k : ℕ} (w : OMA.S_arxiv_2609_27836.Path m (2 * (k + 1))) :
    OMA.S_arxiv_2609_27836.Path m k := fun i => w ⟨i.val, by omega⟩

private def secondBlock {m k : ℕ} (w : OMA.S_arxiv_2609_27836.Path m (2 * (k + 1))) :
    OMA.S_arxiv_2609_27836.Path m k := fun i => w ⟨k + 1 + i.val, by omega⟩

private lemma pathExpect_cast {m a b : ℕ} (P : StateKernel m) (π : Fin m → ℝ)
    (e : a = b) (H : OMA.S_arxiv_2609_27836.Path m a → ℝ) :
    pathExpect P π H = pathExpect P π (fun w : OMA.S_arxiv_2609_27836.Path m b =>
      H (w ∘ Fin.cast (congrArg (· + 1) e))) := by
  subst b
  rfl

private lemma blocks_cross {m k : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (F G : OMA.S_arxiv_2609_27836.Path m k → ℝ)
    (hF : ∀ w, F (revPath w) = F w) :
    pathExpect P π (fun w : OMA.S_arxiv_2609_27836.Path m (2 * (k + 1)) =>
      F (firstBlock w) * G (secondBlock w)) =
      ∑ i, π i * startMean P F i * (P *ᵥ startMean P G) i := by
  have hcut : pathExpect P π (fun w : OMA.S_arxiv_2609_27836.Path m (2 * (k + 1)) =>
      F (firstBlock w) * G (secondBlock w)) =
      pathExpect P π (fun w : OMA.S_arxiv_2609_27836.Path m ((k + 1) + k) =>
        F (fun i => w (Fin.castAdd (k + 1) i)) * G (fun i => w (Fin.natAdd (k + 1) i))) := by
    rw [pathExpect_cast P π (show 2 * (k + 1) = ((k + 1) + k) + 1 by omega)]
    symm
    rw [← pathExpect_init hP]
    rfl
  rw [hcut, ← endpoint_end hP F hF]
  unfold pathExpect
  refine (Equiv.sum_comp (Fin.appendEquiv (α := Fin m) (k + 1) (k + 1))
    (fun w : OMA.S_arxiv_2609_27836.Path m ((k + 1) + k) => pathWeight P π w *
      (F (fun i => w (Fin.castAdd (k + 1) i)) * G (fun i => w (Fin.natAdd (k + 1) i))))).symm.trans ?_
  change (∑ p : OMA.S_arxiv_2609_27836.Path m k × OMA.S_arxiv_2609_27836.Path m k,
    pathWeight (n := (k + 1) + k) P π (Fin.append (m := k + 1) (n := k + 1) p.1 p.2) *
      (F (fun i => Fin.append (m := k + 1) (n := k + 1) p.1 p.2 (Fin.castAdd (k + 1) i)) *
        G (fun i => Fin.append (m := k + 1) (n := k + 1) p.1 p.2 (Fin.natAdd (k + 1) i)))) = _
  simp only [Fin.append_left, Fin.append_right, weight_append, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u _
  let R := P (u (Fin.last k))
  have hv := endpoint_start P R G (fun _ => 1)
  simp only [mul_one, pathExpect] at hv
  change (∑ v, R (v 0) * factors P v * G v) = _ at hv
  calc
    _ = (pathWeight P π u * F u) * (∑ v, R (v 0) * factors P v * G v) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by unfold R; ring
    _ = _ := by rw [hv, mul_assoc] <;> rfl

private lemma stationary_action {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (f : Fin m → ℝ) :
    (∑ i, π i * (P *ᵥ f) i) = ∑ i, π i * f i := by
  simp_rw [Matrix.mulVec, dotProduct, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_mul]
  simp_rw [hP.2.2.2.2.1 _ j, ← Finset.mul_sum, hP.2.2.2.1 j, mul_one]

end AdjacentBlockProof

namespace AdjacentBlockProof

private def pair {m : ℕ} (π x y : Fin m → ℝ) : ℝ := ∑ i, π i * x i * y i

private noncomputable def scaled {m : ℕ} (π x : Fin m → ℝ) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i => Real.sqrt (π i) * x i)

private noncomputable def scaledInv {m : ℕ} (π : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    Fin m → ℝ := fun i => x.ofLp i / Real.sqrt (π i)

private lemma scaled_scaledInv {m : ℕ} {π : Fin m → ℝ} (hπ : ∀ i, 0 < π i)
    (x : EuclideanSpace ℝ (Fin m)) : scaled π (scaledInv π x) = x := by
  ext i
  change Real.sqrt (π i) * (x.ofLp i / Real.sqrt (π i)) = x.ofLp i
  field_simp [(Real.sqrt_pos.2 (hπ i)).ne']

private lemma inner_scaled {m : ℕ} {π : Fin m → ℝ} (hπ : ∀ i, 0 ≤ π i)
    (x y : Fin m → ℝ) : ⟪scaled π x, scaled π y⟫_ℝ = pair π x y := by
  rw [PiLp.inner_apply]
  unfold pair
  apply Finset.sum_congr rfl
  intro i _
  simp only [scaled, WithLp.ofLp_toLp, Real.inner_apply]
  calc
    (Real.sqrt (π i) * x i) * (Real.sqrt (π i) * y i) =
        Real.sqrt (π i) ^ 2 * x i * y i := by ring
    _ = _ := by rw [Real.sq_sqrt (hπ i)]

private noncomputable def symKernel {m : ℕ} (P : StateKernel m) (π : Fin m → ℝ) :
    StateKernel m := fun i j => Real.sqrt (π i) * P i j / Real.sqrt (π j)

private lemma symKernel_hermitian {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) : (symKernel P π).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  change Real.sqrt (π j) * P j i / Real.sqrt (π i) =
    Real.sqrt (π i) * P i j / Real.sqrt (π j)
  rw [div_eq_div_iff (Real.sqrt_pos.2 (hP.1 i)).ne' (Real.sqrt_pos.2 (hP.1 j)).ne']
  calc
    Real.sqrt (π j) * P j i * Real.sqrt (π j) = π j * P j i := by
      rw [mul_right_comm, ← pow_two, Real.sq_sqrt (hP.1 j).le]
    _ = π i * P i j := (hP.2.2.2.2.1 i j).symm
    _ = _ := by rw [mul_right_comm, ← pow_two, Real.sq_sqrt (hP.1 i).le]

private lemma scaled_mulVec {m : ℕ} (P : StateKernel m) {π : Fin m → ℝ}
    (hπ : ∀ i, 0 < π i) (x : Fin m → ℝ) :
    (symKernel P π).toEuclideanLin (scaled π x) = scaled π (P *ᵥ x) := by
  ext i
  change (∑ j, (Real.sqrt (π i) * P i j / Real.sqrt (π j)) *
    (Real.sqrt (π j) * x j)) = Real.sqrt (π i) * ∑ j, P i j * x j
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by field_simp [(Real.sqrt_pos.2 (hπ j)).ne']

private lemma column_mass {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (j : Fin m) : ∑ i, π i * P i j = π j := by
  simp_rw [hP.2.2.2.2.1 _ j, ← Finset.mul_sum, hP.2.2.2.1 j, mul_one]

private lemma energy_pair {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (x : Fin m → ℝ) :
    (∑ i, ∑ j, π i * P i j * (x i - x j) ^ 2) =
      2 * (pair π x x - pair π x (P *ᵥ x)) := by
  have partL (i : Fin m) : ∑ j, π i * P i j * (x i * x i) = π i * x i * x i := by
    calc
      _ = ∑ j, P i j * (π i * x i * x i) :=
        Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by rw [← Finset.sum_mul, hP.2.2.2.1 i, one_mul]
  have partR : (∑ i, ∑ j, π i * P i j * (x j * x j)) = pair π x x := by
    rw [Finset.sum_comm]
    unfold pair
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_mul, column_mass hP j, mul_assoc]
  have partCross (i : Fin m) : (∑ j, π i * P i j * (x i * x j)) = π i * x i * (P *ᵥ x) i := by
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  calc
    _ = (∑ i, ∑ j, (π i * P i j * (x i * x i) + π i * P i j * (x j * x j) -
        2 * (π i * P i j * (x i * x j)))) := by
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by
      simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, partL, partCross]
      rw [partR]
      change pair π x x + pair π x x - 2 * pair π x (P *ᵥ x) = _
      ring

private lemma baseGap_le_quotient {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) {x : Fin m → ℝ} (hx : 0 < variance π x) :
    baseGap P π ≤ (∑ i, ∑ j, π i * P i j * (x i - x j) ^ 2) / (2 * variance π x) := by
  unfold baseGap
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro a ⟨y, hy, rfl⟩
    exact div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hP.1 i).le (hP.2.2.1 i j)) (sq_nonneg _)) (by positivity)
  · exact ⟨x, hx, rfl⟩

/-- The part of a centered endpoint mean in the nonnegative eigenspaces.
Only this part contributes positively to the covariance across one transition. -/
private theorem positive_part {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (hgap : 0 < baseGap P π) (h : Fin m → ℝ)
    (hmean : ∑ i, π i * h i = 0) (k : ℕ) :
    ∃ g : Fin m → ℝ, let a := pair π g g
      let topVal := max 0 (1 - baseGap P π)
      pair π h g = a ∧ pair π h (P *ᵥ h) ≤ topVal * a ∧
        pair π g ((P ^ k) *ᵥ g) ≤ topVal ^ k * a := by
  classical
  let Q := symKernel P π
  let T := Q.toEuclideanLin
  have hQ : Q.IsHermitian := symKernel_hermitian hP
  have hT : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hQ
  let B := hQ.eigenvectorBasis
  let eig := hQ.eigenvalues
  have heigen (i : Fin m) : T (B i) = eig i • B i := by
    ext j
    exact congrFun (hQ.mulVec_eigenvectorBasis i) j
  have hone : T (scaled π (fun _ => 1)) = scaled π (fun _ => 1) := by
    rw [scaled_mulVec P hP.1]
    congr 1
    funext i
    simpa [Matrix.mulVec, dotProduct] using hP.2.2.2.1 i
  have hinner (x y : EuclideanSpace ℝ (Fin m)) :
      ⟪x, y⟫_ℝ = ∑ i, (B.repr x).ofLp i * (B.repr y).ofLp i := by
    rw [← B.repr.inner_map_map x y, PiLp.inner_apply]
    simp only [Real.inner_apply]
  have hdiag (x : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
      (B.repr (T x)).ofLp i = eig i * (B.repr x).ofLp i := by
    rw [B.repr_apply_apply, ← hT (B i) x, heigen i, real_inner_smul_left, B.repr_apply_apply]
  have hpow (x : Fin m → ℝ) (s : ℕ) (i : Fin m) :
      (B.repr (scaled π ((P ^ s) *ᵥ x))).ofLp i = eig i ^ s * (B.repr (scaled π x)).ofLp i := by
    induction s with
    | zero => simp [Matrix.one_mulVec]
    | succ s ih =>
      rw [pow_succ' P, ← Matrix.mulVec_mulVec, ← scaled_mulVec P hP.1, hdiag, ih, pow_succ']
      ring
  let c (i : Fin m) := (B.repr (scaled π h)).ofLp i
  let d (i : Fin m) := if 0 ≤ eig i then c i else 0
  let topVal := max 0 (1 - baseGap P π)
  have htopVal : 0 ≤ topVal := le_max_left _ _
  have bound (i : Fin m) : c i = 0 ∨ eig i ≤ topVal := by
    let x := scaledInv π (B i)
    have hx : scaled π x = B i := scaled_scaledInv hP.1 _
    let μ := ∑ j, π j * x j
    have hμ : ⟪scaled π (fun _ => 1), B i⟫_ℝ = μ := by
      rw [← hx, inner_scaled (fun j => (hP.1 j).le)]
      simp [pair, μ]
    have hnorm : pair π x x = 1 := by
      rw [← inner_scaled (fun j => (hP.1 j).le), hx, B.inner_eq_ite, if_pos rfl]
    have hcov : pair π x (P *ᵥ x) = eig i := by
      rw [← inner_scaled (fun j => (hP.1 j).le), ← scaled_mulVec P hP.1, hx, heigen i,
        real_inner_smul_right, B.inner_eq_ite, if_pos rfl, mul_one]
    have henergy := energy_pair hP x
    rw [hnorm, hcov] at henergy
    by_cases hi : eig i = 1
    · left
      have hv : variance π x = 0 := by
        have hn : 0 ≤ variance π x := Finset.sum_nonneg fun j _ =>
          mul_nonneg (hP.1 j).le (sq_nonneg _)
        by_contra! hne
        have hquot := baseGap_le_quotient hP (lt_of_le_of_ne hn (Ne.symm hne))
        rw [henergy, hi, sub_self, mul_zero, zero_div] at hquot
        exact (not_le_of_gt hgap) hquot
      have hcst (j : Fin m) : x j = μ := by
        have hz := (Finset.sum_eq_zero_iff_of_nonneg
          (fun q (_ : q ∈ Finset.univ) => mul_nonneg (hP.1 q).le (sq_nonneg (x q - μ)))).mp hv
          j (Finset.mem_univ j)
        have hs := (mul_eq_zero.mp hz).resolve_left (hP.1 j).ne'
        nlinarith
      change (B.repr (scaled π h)).ofLp i = 0
      rw [B.repr_apply_apply, ← hx, inner_scaled (fun j => (hP.1 j).le)]
      unfold pair
      simp_rw [hcst]
      calc
        (∑ j, π j * μ * h j) = ∑ j, μ * (π j * h j) :=
          Finset.sum_congr rfl fun j _ => by ring
        _ = 0 := by rw [← Finset.mul_sum, hmean, mul_zero]
    · right
      have hm : μ = eig i * μ := by
        calc
          μ = ⟪T (scaled π (fun _ => 1)), B i⟫_ℝ := by rw [hone, hμ]
          _ = ⟪scaled π (fun _ => 1), T (B i)⟫_ℝ := hT _ _
          _ = eig i * μ := by rw [heigen i, real_inner_smul_right, hμ]
      have hz : μ = 0 := by
        have heq : (eig i - 1) * μ = 0 := by linarith only [hm]
        exact (mul_eq_zero.mp heq).resolve_left (sub_ne_zero.mpr hi)
      have hv : variance π x = 1 := by
        change (∑ j, π j * (x j - μ) ^ 2) = 1
        rw [hz]
        simpa [pow_two, pair, mul_assoc] using hnorm
      have hquot := baseGap_le_quotient hP (by rw [hv]; norm_num)
      rw [henergy, hv, mul_one, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hquot
      exact (by linarith : eig i ≤ 1 - baseGap P π).trans (le_max_right _ _)
  let g := scaledInv π (B.repr.symm (WithLp.toLp 2 d))
  have hg (i : Fin m) : (B.repr (scaled π g)).ofLp i = d i := by
    simp [g, scaled_scaledInv hP.1]
  have hgg : pair π g g = ∑ i, d i ^ 2 := by
    rw [← inner_scaled (fun j => (hP.1 j).le), hinner]
    simp_rw [hg, pow_two]
  refine ⟨g, ?_, ?_, ?_⟩
  · rw [← inner_scaled (fun j => (hP.1 j).le), hinner, hgg]
    simp_rw [hg]
    apply Finset.sum_congr rfl
    intro i _
    change c i * d i = d i ^ 2
    by_cases hp : 0 ≤ eig i <;> simp [d, hp, pow_two]
  · rw [← inner_scaled (fun j => (hP.1 j).le), hinner, ← scaled_mulVec P hP.1, hgg,
      Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    change c i * (B.repr (T (scaled π h))).ofLp i ≤ topVal * d i ^ 2
    rw [hdiag]
    change c i * (eig i * c i) ≤ topVal * d i ^ 2
    by_cases hp : 0 ≤ eig i
    · rw [show d i = c i by simp [d, hp]]
      rcases bound i with hz | hle
      · rw [hz]
        simp
      · calc
          c i * (eig i * c i) = eig i * c i ^ 2 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hle (sq_nonneg _)
    · rw [show d i = 0 by simp [d, hp]]
      nlinarith only [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hp) (sq_nonneg (c i))]
  · rw [← inner_scaled (fun j => (hP.1 j).le), hinner, hgg, Finset.mul_sum]
    simp_rw [hpow, hg]
    apply Finset.sum_le_sum
    intro i _
    by_cases hp : 0 ≤ eig i
    · rcases bound i with hz | hle
      · simp [d, hp, hz]
      · calc
          d i * (eig i ^ k * d i) = eig i ^ k * d i ^ 2 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp hle k) (sq_nonneg _)
    · simp [d, hp]

private lemma reciprocal_bernoulli (n : ℕ) {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) :
    min 1 ((n : ℝ) * r) ≤ 2 * (1 - (1 - r) ^ n) := by
  let z := (n : ℝ) * r
  have hz : 0 ≤ z := by positivity
  have hprod : (1 - r) * (1 + r) ≤ 1 := by nlinarith [sq_nonneg r]
  have hpower := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.2 hr₁) (by positivity)) hprod n
  rw [mul_pow, one_pow] at hpower
  have hb : 1 + z ≤ (1 + r) ^ n := one_add_mul_le_pow (by linarith) n
  have hmul : (1 - r) ^ n * (1 + z) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hb (pow_nonneg (sub_nonneg.2 hr₁) n)).trans hpower
  have hmin : min 1 z * (1 + z) ≤ 2 * z := by
    rcases le_total z 1 with hz₁ | h₁z
    · rw [min_eq_right hz₁]
      nlinarith [mul_nonneg hz (sub_nonneg.2 hz₁)]
    · rw [min_eq_left h₁z]
      linarith
  have hfinal : min 1 z * (1 + z) ≤ (2 * (1 - (1 - r) ^ n)) * (1 + z) := by
    nlinarith only [hmul, hmin]
  exact (mul_le_mul_iff_of_pos_right (by linarith : 0 < 1 + z)).mp hfinal

/-- The scalar conclusion of the endpoint Cauchy–Schwarz argument. -/
private theorem separation_of_moments {m k : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (hgap : 0 < baseGap P π) (h : Fin m → ℝ)
    (hmean : ∑ i, π i * h i = 0) (V : ℝ) (hV : 0 ≤ V)
    (hcauchy : ∀ g : Fin m → ℝ, 4 * pair π h g ^ 2 ≤
      V * (2 * (pair π g g + pair π g ((P ^ k) *ᵥ g)))) :
    min 1 (((k + 1 : ℕ) : ℝ) * baseGap P π) * V ≤ 4 * (V - pair π h (P *ᵥ h)) := by
  obtain ⟨g, hid, hcross, hlag⟩ := positive_part hP hgap h hmean k
  let A := pair π g g
  let t := max 0 (1 - baseGap P π)
  have hA : 0 ≤ A := by
    unfold A pair
    exact Finset.sum_nonneg fun i _ => by nlinarith [mul_nonneg (hP.1 i).le (sq_nonneg (g i))]
  have ht₀ : 0 ≤ t := le_max_left _ _
  have ht₁ : t ≤ 1 := max_le (by norm_num) (by linarith)
  have hA_le : A ≤ (1 + t ^ k) * V / 2 := by
    by_cases hA0 : A = 0
    · rw [hA0]; positivity
    · have hApos := lt_of_le_of_ne hA (Ne.symm hA0)
      have hc := hcauchy g
      rw [hid] at hc
      have hcalc : 4 * A ^ 2 ≤ V * (2 * (A + t ^ k * A)) := hc.trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (add_le_add_right hlag _) (by norm_num)) hV)
      have hs : (4 * A) * A ≤ (2 * (1 + t ^ k) * V) * A := by nlinarith only [hcalc]
      have hd := (mul_le_mul_iff_of_pos_right hApos).mp hs
      linarith only [hd]
  have hcov : pair π h (P *ᵥ h) ≤ (1 + t ^ (k + 1)) * V / 2 := by
    calc
      _ ≤ t * A := hcross
      _ ≤ t * ((1 + t ^ k) * V / 2) := mul_le_mul_of_nonneg_left hA_le ht₀
      _ ≤ _ := by
        rw [pow_succ]
        nlinarith only [mul_le_mul_of_nonneg_right ht₁ hV]
  let r := min 1 (baseGap P π)
  have hr₀ : 0 ≤ r := le_min (by norm_num) hgap.le
  have hr₁ : r ≤ 1 := min_le_left _ _
  have htr : t = 1 - r := by
    by_cases hh : baseGap P π ≤ 1
    · simp [t, r, min_eq_right hh, max_eq_right (sub_nonneg.2 hh)]
    · simp [t, r, min_eq_left (le_of_not_ge hh), max_eq_left (sub_nonpos.2 (le_of_not_ge hh))]
  have hn : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  have hmin : min 1 (((k + 1 : ℕ) : ℝ) * baseGap P π) = min 1 (((k + 1 : ℕ) : ℝ) * r) := by
    by_cases hh : baseGap P π ≤ 1
    · simp [r, min_eq_right hh]
    · have hge : 1 ≤ ((k + 1 : ℕ) : ℝ) * baseGap P π := by
        nlinarith [mul_nonneg (sub_nonneg.2 hn) (sub_nonneg.2 (le_of_not_ge hh))]
      rw [min_eq_left hge, show r = 1 by exact min_eq_left (le_of_not_ge hh), mul_one, min_eq_left hn]
  rw [hmin]
  calc
    _ ≤ 2 * (1 - t ^ (k + 1)) * V := by
      rw [htr]
      exact mul_le_mul_of_nonneg_right (reciprocal_bernoulli (k + 1) hr₀ hr₁) hV
    _ ≤ _ := by linarith only [hcov]

end AdjacentBlockProof

namespace AdjacentBlockProof

private lemma expect_add {m k : ℕ} (P : StateKernel m) (π : Fin m → ℝ)
    (F G : OMA.S_arxiv_2609_27836.Path m k → ℝ) :
    pathExpect P π (fun w => F w + G w) = pathExpect P π F + pathExpect P π G := by
  simp only [pathExpect, mul_add, Finset.sum_add_distrib]

private lemma expect_sub {m k : ℕ} (P : StateKernel m) (π : Fin m → ℝ)
    (F G : OMA.S_arxiv_2609_27836.Path m k → ℝ) :
    pathExpect P π (fun w => F w - G w) = pathExpect P π F - pathExpect P π G := by
  simp only [pathExpect, mul_sub, Finset.sum_sub_distrib]

private lemma expect_scale {m k : ℕ} (P : StateKernel m) (π : Fin m → ℝ) (a : ℝ)
    (F : OMA.S_arxiv_2609_27836.Path m k → ℝ) :
    pathExpect P π (fun w => a * F w) = a * pathExpect P π F := by
  rw [pathExpect, pathExpect, Finset.mul_sum]
  exact Finset.sum_congr rfl fun w _ => by ring

private lemma expect_cauchy {m k : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (F G : OMA.S_arxiv_2609_27836.Path m k → ℝ) :
    pathExpect P π (fun w => F w * G w) ^ 2 ≤
      pathExpect P π (fun w => F w ^ 2) * pathExpect P π (fun w => G w ^ 2) := by
  let s (w : OMA.S_arxiv_2609_27836.Path m k) := Real.sqrt (pathWeight P π w)
  have hs (w : OMA.S_arxiv_2609_27836.Path m k) : s w ^ 2 = pathWeight P π w :=
    Real.sq_sqrt (pathWeight_nonneg hP w)
  have hp : (∑ w, (s w * F w) * (s w * G w)) = pathExpect P π (fun w => F w * G w) := by
    unfold pathExpect
    exact Finset.sum_congr rfl fun w _ => by rw [← hs w]; ring
  have hq (J : OMA.S_arxiv_2609_27836.Path m k → ℝ) :
      (∑ w, (s w * J w) ^ 2) = pathExpect P π (fun w => J w ^ 2) := by
    unfold pathExpect
    exact Finset.sum_congr rfl fun w _ => by rw [mul_pow, hs w]
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun w => s w * F w) (fun w => s w * G w)
  rwa [hp, hq F, hq G] at hc

private lemma endpoint_cauchy {m k : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (F : OMA.S_arxiv_2609_27836.Path m k → ℝ)
    (hF : ∀ w, F (revPath w) = F w) (g : Fin m → ℝ) :
    4 * pair π (startMean P F) g ^ 2 ≤ pathExpect P π (fun w => F w ^ 2) *
      (2 * (pair π g g + pair π g ((P ^ k) *ᵥ g))) := by
  let Z (w : OMA.S_arxiv_2609_27836.Path m k) := g (w 0) + g (w (Fin.last k))
  have hprod : pathExpect P π (fun w => F w * Z w) = 2 * pair π (startMean P F) g := by
    simp only [Z, mul_add, expect_add, endpoint_start, endpoint_end hP F hF, pair]
    ring
  have hl : pathExpect P π (fun w : OMA.S_arxiv_2609_27836.Path m k => g (w 0) ^ 2) = pair π g g := by
    have hx := pair_endpoints (P := P) (π := π) k (fun i => g i ^ 2) (fun _ => 1)
    rw [power_mulVec_one hP] at hx
    simpa [pair, pow_two, mul_assoc] using hx
  have hr : pathExpect P π (fun w : OMA.S_arxiv_2609_27836.Path m k =>
      g (w (Fin.last k)) ^ 2) = pair π g g := by
    rw [← hl]
    unfold pathExpect
    rw [← Equiv.sum_comp revPath]
    simp_rw [pathWeight_rev hP]
    simp only [revPath, Equiv.coe_fn_mk, Fin.rev_last]
  have hh : pathExpect P π (fun w => Z w ^ 2) = 2 * (pair π g g + pair π g ((P ^ k) *ᵥ g)) := by
    calc
      _ = pathExpect P π (fun w : OMA.S_arxiv_2609_27836.Path m k =>
          g (w 0) ^ 2 + g (w (Fin.last k)) ^ 2 + 2 * (g (w 0) * g (w (Fin.last k)))) := by
        congr 1
        funext w
        dsimp [Z]
        ring
      _ = _ := by
        rw [expect_add, expect_add, expect_scale, hl, hr, pair_endpoints]
        change pair π g g + pair π g g + 2 * pair π g ((P ^ k) *ᵥ g) = _
        ring
  have hc := expect_cauchy hP F Z
  rw [hprod, hh] at hc
  nlinarith only [hc]

private lemma second_moments {m k : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (F : OMA.S_arxiv_2609_27836.Path m k → ℝ)
    (hF : ∀ w, F (revPath w) = F w) :
    pathExpect P π (fun w => (F (firstBlock w) - F (secondBlock w)) ^ 2) =
      2 * (pathExpect P π (fun w => F w ^ 2) - pair π (startMean P F) (P *ᵥ startMean P F)) := by
  have hconst : startMean (k := k) P (fun _ => 1) = fun _ => 1 := funext (startMean_one hP)
  have hl := blocks_cross hP (fun w => F w ^ 2) (fun _ => 1) (fun w => by rw [hF])
  simp only [mul_one, hconst, mulVec_one hP] at hl
  have hr := blocks_cross hP (fun _ => 1) (fun w => F w ^ 2) (fun _ => rfl)
  simp only [one_mul, hconst, mul_one] at hr
  rw [stationary_action hP] at hr
  have hm := endpoint_start P π (fun w => F w ^ 2) (fun _ => 1)
  simp only [mul_one] at hm
  calc
    _ = pathExpect P π (fun w => F (firstBlock w) ^ 2 + F (secondBlock w) ^ 2 -
        2 * (F (firstBlock w) * F (secondBlock w))) := by
      congr 1
      funext w
      ring
    _ = _ := by
      rw [expect_sub, expect_add, expect_scale, hl, hr, ← hm, blocks_cross hP F F hF]
      change pathExpect P π (fun w => F w ^ 2) + pathExpect P π (fun w => F w ^ 2) -
        2 * pair π (startMean P F) (P *ᵥ startMean P F) = _
      ring

end AdjacentBlockProof

open AdjacentBlockProof in
/-- Xiang and Zhang, Lemma 3.1, with the constant weakened to one quarter.
Source: https://arxiv.org/html/2609.27836v3#S3.Thmtheorem1 -/
theorem OMA.solution : OMA.R_arxiv_2609_27836_R1_H1_R1_H1_R1.H1 := by
  intro m n P π _ hn hP f
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let F (w : OMA.S_arxiv_2609_27836.Path m k) := f (occupation w)
  let μ := pathExpect P π F
  let H (w : OMA.S_arxiv_2609_27836.Path m k) := F w - μ
  let V := pathExpect P π (fun w => H w ^ 2)
  have hV : 0 ≤ V := Finset.sum_nonneg fun w _ => mul_nonneg (pathWeight_nonneg hP w) (sq_nonneg _)
  have hvar : windowVariance (k + 1) P π f = V := by
    unfold windowVariance variance
    have hμ : ∑ w : OMA.S_arxiv_2609_27836.Path m (k + 1), pathWeight P π w *
        f (occupation (fun i => w i.castSucc)) = μ := pathExpect_init hP F
    rw [hμ]
    exact pathExpect_init hP (fun w => H w ^ 2)
  change min 1 (((k + 1 : ℕ) : ℝ) * baseGap P π) * windowVariance (k + 1) P π f ≤
    4 * (pathExpect P π (fun w => (F (firstBlock w) - F (secondBlock w)) ^ 2) / 2)
  rw [hvar]
  by_cases hg : 0 < baseGap P π
  · have hh : ∀ w, H (revPath w) = H w := by
      intro w
      change f (occupation (fun i => w i.rev)) - μ = f (occupation w) - μ
      rw [occupation_rev]
    have hcenter : pathExpect P π H = 0 := by
      unfold H
      rw [expect_sub]
      change μ - pathExpect P π (fun _ : OMA.S_arxiv_2609_27836.Path m k => μ) = 0
      simp [pathExpect, ← Finset.sum_mul, mass_one hP]
    have hmean : ∑ i, π i * startMean P H i = 0 := by
      have h₁ := endpoint_start P π H (fun _ => 1)
      simp only [mul_one, hcenter] at h₁
      exact h₁.symm
    have HD : pathExpect P π (fun w => (F (firstBlock w) - F (secondBlock w)) ^ 2) / 2 =
        V - pair π (startMean P H) (P *ᵥ startMean P H) := by
      have hdiff : (fun w => (F (firstBlock w) - F (secondBlock w)) ^ 2) =
          fun w => (H (firstBlock w) - H (secondBlock w)) ^ 2 := by
        funext w
        dsimp [H]
        ring
      rw [hdiff, second_moments hP H hh]
      change 2 * (V - _) / 2 = _
      ring
    rw [HD]
    exact separation_of_moments hP hg _ hmean V hV (endpoint_cauchy hP H hh)
  · refine le_trans (mul_nonpos_of_nonpos_of_nonneg ?_ hV) ?_
    · exact (min_le_right _ _).trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_gt hg))
    · exact mul_nonneg (by norm_num) (div_nonneg
        (Finset.sum_nonneg fun w _ => mul_nonneg (pathWeight_nonneg hP w) (sq_nonneg _)) (by norm_num))
