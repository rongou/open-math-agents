import OMAReductions.R_arxiv_2609_27836_R1_H1_R1

-- Reduction arxiv-2609.27836.R1.H1.R1.H1.R1 of step arxiv-2609.27836.R1.H1.R1.H1
-- Credit: @zepedroc
-- Path-extension lemmas adapted from proofs/arxiv-2609.27836.R1.H2.lean (@claudevsmith-coder).

/-!
Reduction of the uniform lower bound in Xiang and Zhang, arXiv:2609.27836v3,
Theorem 8.1. All expectations below are finite path sums.
-/

open scoped BigOperators
open OMA.S_arxiv_2609_27836

namespace OMA.R_arxiv_2609_27836_R1_H1_R1_H1_R1

private def baseEnergy₂ {m : ℕ} (P : StateKernel m) (π : Fin m → ℝ)
    (f : Fin m → ℝ) : ℝ :=
  ∑ i, ∑ j, π i * P i j * (f i - f j) ^ 2

private lemma stationary {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (j : Fin m) : ∑ i, π i * P i j = π j := by
  simp_rw [hP.2.2.2.2.1 _ j, ← Finset.mul_sum, hP.2.2.2.1 j, mul_one]

private lemma baseEnergy₂_nonneg {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (f : Fin m → ℝ) : 0 ≤ baseEnergy₂ P π f :=
  Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hP.1 i).le (hP.2.2.1 i j)) (sq_nonneg _)

private lemma baseEnergy₂_le {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (f : Fin m → ℝ) :
    baseEnergy₂ P π f ≤ 4 * variance π f := by
  let c := ∑ i, π i * f i
  let g : Fin m → ℝ := fun i => f i - c
  change baseEnergy₂ P π f ≤ 4 * ∑ i, π i * g i ^ 2
  calc
    baseEnergy₂ P π f ≤ ∑ i, ∑ j, π i * P i j * (2 * g i ^ 2 + 2 * g j ^ 2) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hP.1 i).le (hP.2.2.1 i j))
      dsimp [g]
      nlinarith [sq_nonneg (f i + f j - 2 * c)]
    _ = 4 * ∑ i, π i * g i ^ 2 := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      have hrow (i : Fin m) :
          ∑ j, π i * P i j * (2 * g i ^ 2) = 2 * (π i * g i ^ 2) := by
        calc
          _ = ∑ j, P i j * (2 * (π i * g i ^ 2)) := by
            apply Finset.sum_congr rfl
            intro j _
            ring
          _ = _ := by rw [← Finset.sum_mul, hP.2.2.2.1, one_mul]
      simp_rw [hrow]
      rw [Finset.sum_comm (f := fun i j => π i * P i j * (2 * g j ^ 2))]
      simp_rw [← Finset.sum_mul, stationary hP]
      rw [← Finset.mul_sum]
      have hcol : ∑ j, π j * (2 * g j ^ 2) = 2 * ∑ j, π j * g j ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [hcol]
      ring

private lemma variance_le_center {α : Type*} [Fintype α] {p f : α → ℝ}
    (hp : ∑ i, p i = 1) (c : ℝ) : variance p f ≤ ∑ i, p i * (f i - c) ^ 2 := by
  let μ := ∑ i, p i * f i
  have hzero : ∑ i, p i * (f i - μ) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp, one_mul]
    exact sub_self _
  have hshift :
      ∑ i, p i * (f i - c) ^ 2 = variance p f + (μ - c) ^ 2 := by
    calc
      _ = ∑ i, (p i * (f i - μ) ^ 2 +
          p i * (f i - μ) * (2 * (μ - c)) + p i * (μ - c) ^ 2) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.sum_mul, hzero, hp, zero_mul,
          add_zero, one_mul, variance, μ]
  rw [hshift]
  linarith [sq_nonneg (μ - c)]

private lemma pow_apply_nonneg {m : ℕ} {P : StateKernel m}
    (hP : ∀ i j, 0 ≤ P i j) (k : ℕ) (i j : Fin m) : 0 ≤ (P ^ k) i j := by
  induction k generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split <;> norm_num
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (ih i x) (hP x j)

private lemma edge_bound {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) {i j : Fin m} (hij : 0 < P i j)
    (f : Fin m → ℝ) : (f i - f j) ^ 2 ≤ (π i * P i j)⁻¹ * baseEnergy₂ P π f := by
  have hnonneg (x y : Fin m) : 0 ≤ π x * P x y * (f x - f y) ^ 2 :=
    mul_nonneg (mul_nonneg (hP.1 x).le (hP.2.2.1 x y)) (sq_nonneg _)
  have hb : π i * P i j * (f i - f j) ^ 2 ≤ baseEnergy₂ P π f :=
    (Finset.single_le_sum (fun y _ => hnonneg i y) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun x _ => Finset.sum_nonneg fun y _ => hnonneg x y)
        (Finset.mem_univ i))
  rw [← div_eq_inv_mul, le_div_iff₀ (mul_pos (hP.1 i) hij), mul_comm]
  exact hb

private lemma pow_bound {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (k : ℕ) (i j : Fin m) (hij : 0 < (P ^ k) i j) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : Fin m → ℝ, (f i - f j) ^ 2 ≤ C * baseEnergy₂ P π f := by
  induction k generalizing i j with
  | zero =>
    have heq : i = j := by
      by_contra hne
      simp [hne] at hij
    subst j
    exact ⟨1, one_pos, fun f => by simpa using baseEnergy₂_nonneg hP f⟩
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply] at hij
    have hpos : ∃ x, 0 < (P ^ k) i x * P x j := by
      by_contra! h
      exact (not_lt_of_ge (Finset.sum_nonpos fun x _ => h x)) hij
    obtain ⟨x, hx⟩ := hpos
    have hik : 0 < (P ^ k) i x :=
      pos_of_mul_pos_left hx (hP.2.2.1 x j)
    have hxj : 0 < P x j := pos_of_mul_pos_right hx hik.le
    obtain ⟨C, hC, hbound⟩ := ih i x hik
    let c := (π x * P x j)⁻¹
    have hc : 0 < c := inv_pos.mpr (mul_pos (hP.1 x) hxj)
    refine ⟨2 * (C + c), by positivity, fun f => ?_⟩
    calc
      (f i - f j) ^ 2 ≤ 2 * ((f i - f x) ^ 2 + (f x - f j) ^ 2) := by
        nlinarith [sq_nonneg (f i - 2 * f x + f j)]
      _ ≤ 2 * (C * baseEnergy₂ P π f + c * baseEnergy₂ P π f) := by
        exact mul_le_mul_of_nonneg_left (add_le_add (hbound f) (edge_bound hP hxj f)) (by norm_num)
      _ = 2 * (C + c) * baseEnergy₂ P π f := by ring

private lemma baseGap_pos {m : ℕ} (hm : 2 ≤ m)
    {P : StateKernel m} {π : Fin m → ℝ} (hP : ReversibleKernel P π) :
    0 < baseGap P π := by
  let z : Fin m := ⟨0, by omega⟩
  let o : Fin m := ⟨1, by omega⟩
  let f₀ : Fin m → ℝ := fun i => if i = z then 1 else 0
  have ho : o ≠ z := by intro h; exact Nat.one_ne_zero (congrArg Fin.val h)
  have hex : 0 < variance π f₀ := by
    let μ := ∑ i, π i * f₀ i
    change 0 < ∑ i, π i * (f₀ i - μ) ^ 2
    have hterm (i : Fin m) (hi : f₀ i ≠ μ) :
        0 < ∑ j, π j * (f₀ j - μ) ^ 2 :=
      (mul_pos (hP.1 i) (sq_pos_of_ne_zero (sub_ne_zero.mpr hi))).trans_le
        (Finset.single_le_sum (fun j _ => mul_nonneg (hP.1 j).le (sq_nonneg (f₀ j - μ)))
          (Finset.mem_univ i))
    by_cases hz : f₀ z = μ
    · apply hterm o
      rw [← hz]
      simp [f₀, ho]
    · exact hterm z hz
  have hpaths (i : Fin m) : ∃ C : ℝ, 0 < C ∧
      ∀ f : Fin m → ℝ, (f i - f z) ^ 2 ≤ C * baseEnergy₂ P π f := by
    obtain ⟨k, hk⟩ := hP.2.2.2.2.2 i z
    exact pow_bound hP k i z hk
  choose C hC hbound using hpaths
  let K := ∑ i, π i * C i
  have hK : 0 < K :=
    (mul_pos (hP.1 z) (hC z)).trans_le
      (Finset.single_le_sum (fun i _ => mul_nonneg (hP.1 i).le (hC i).le) (Finset.mem_univ z))
  have hvar (f : Fin m → ℝ) : variance π f ≤ K * baseEnergy₂ P π f := by
    refine (variance_le_center hP.2.1 (f z)).trans ?_
    rw [show K * baseEnergy₂ P π f = ∑ i, π i * C i * baseEnergy₂ P π f
      from Finset.sum_mul _ _ _]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hbound i f) (hP.1 i).le
  have hlow : 1 / (2 * K) ≤ baseGap P π := by
    unfold baseGap
    refine le_csInf ?_ ?_
    · exact ⟨_, f₀, hex, rfl⟩
    · rintro a ⟨f, hf, rfl⟩
      change 1 / (2 * K) ≤ baseEnergy₂ P π f / (2 * variance π f)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [hvar f]
  exact (by positivity : 0 < 1 / (2 * K)).trans_le hlow

private lemma baseGap_le_two {m : ℕ} (hm : 2 ≤ m)
    {P : StateKernel m} {π : Fin m → ℝ} (hP : ReversibleKernel P π) :
    baseGap P π ≤ 2 := by
  classical
  let S : Set ℝ := {a | ∃ f : Fin m → ℝ, 0 < variance π f ∧
    a = baseEnergy₂ P π f / (2 * variance π f)}
  change sInf S ≤ 2
  have hne : S.Nonempty := by
    by_contra h
    have hzero : sInf S = 0 := by rw [Set.not_nonempty_iff_eq_empty.mp h, Real.sInf_empty]
    exact (baseGap_pos hm hP).ne' hzero
  obtain ⟨a, ha⟩ := hne
  have hlo : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro b ⟨f, hf, rfl⟩
    exact div_nonneg (baseEnergy₂_nonneg hP f) (by positivity)
  refine (csInf_le hlo ha).trans ?_
  obtain ⟨f, hf, rfl⟩ := ha
  rw [div_le_iff₀ (by positivity)]
  linarith [baseEnergy₂_le hP f]

private lemma pathWeight_nonneg {m n : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (w : S_arxiv_2609_27836.Path m n) : 0 ≤ pathWeight P π w :=
  mul_nonneg (hP.1 _).le (Finset.prod_nonneg fun _ _ => hP.2.2.1 _ _)

private lemma windowEnergy_nonneg {m n : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (f : Counts m → ℝ) : 0 ≤ windowEnergy n P π f :=
  div_nonneg (Finset.sum_nonneg fun w _ => mul_nonneg (pathWeight_nonneg hP w) (sq_nonneg _))
    (by norm_num)

private lemma windowVariance_nonneg {m n : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (f : Counts m → ℝ) : 0 ≤ windowVariance n P π f :=
  Finset.sum_nonneg fun w _ => mul_nonneg (pathWeight_nonneg hP w) (sq_nonneg _)

private def pathExpect {m n : ℕ} (P : StateKernel m) (π : Fin m → ℝ)
    (F : S_arxiv_2609_27836.Path m n → ℝ) : ℝ :=
  ∑ w, pathWeight P π w * F w

-- Adapted to all finite state spaces from the path-extension identities in
-- proofs/arxiv-2609.27836.R1.H2.lean, credited there to claudevsmith-coder.
private lemma pathWeight_snoc {m n : ℕ} (P : StateKernel m) (π : Fin m → ℝ)
    (w : S_arxiv_2609_27836.Path m n) (a : Fin m) :
    pathWeight P π (Fin.snoc w a) = pathWeight P π w * P (w (Fin.last n)) a := by
  unfold pathWeight
  rw [Fin.prod_univ_castSucc]
  have hzero : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
  have hlast : (Fin.last n).succ = Fin.last (n + 1) := rfl
  rw [hzero, hlast]
  simp_rw [← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.snoc_last]
  ring

private lemma pathWeight_cons {m n : ℕ} (P : StateKernel m) (π : Fin m → ℝ)
    (a : Fin m) (w : S_arxiv_2609_27836.Path m n) :
    pathWeight P π (Fin.cons a w) =
      π a * P a (w 0) * ∏ i : Fin n, P (w i.castSucc) (w i.succ) := by
  unfold pathWeight
  rw [Fin.prod_univ_succ]
  simp [mul_assoc]

private lemma pathExpect_init {m n : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (F : S_arxiv_2609_27836.Path m n → ℝ) :
    pathExpect P π (fun w : S_arxiv_2609_27836.Path m (n + 1) => F (Fin.init w)) = pathExpect P π F := by
  unfold pathExpect
  rw [← (Fin.snocEquiv (fun _ : Fin (n + 2) => Fin m)).sum_comp]
  change (∑ p : Fin m × S_arxiv_2609_27836.Path m n,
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

private lemma pathExpect_tail {m n : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (F : S_arxiv_2609_27836.Path m n → ℝ) :
    pathExpect P π (fun w : S_arxiv_2609_27836.Path m (n + 1) => F (Fin.tail w)) = pathExpect P π F := by
  unfold pathExpect
  rw [← (Fin.consEquiv (fun _ : Fin (n + 2) => Fin m)).sum_comp]
  change (∑ p : Fin m × S_arxiv_2609_27836.Path m n,
    pathWeight P π (Fin.cons p.1 p.2) *
      F (Fin.tail (Fin.cons (α := fun _ : Fin (n + 2) => Fin m) p.1 p.2))) = _
  simp only [pathWeight_cons, Fin.tail_cons]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  calc
    _ = (∑ a : Fin m, π a * P a (w 0)) * ((∏ i : Fin n, P (w i.castSucc) (w i.succ)) * F w) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => mul_assoc _ _ _
    _ = _ := by rw [stationary hP]; simp only [pathWeight, mul_assoc]

private def segment {m L k : ℕ} (w : S_arxiv_2609_27836.Path m L) (t : ℕ) (h : t + k ≤ L) : S_arxiv_2609_27836.Path m k :=
  fun i => w ⟨t + i.val, by omega⟩

private lemma segment_zero {m L : ℕ} (w : S_arxiv_2609_27836.Path m L) (h : 0 + L ≤ L) :
    segment w 0 h = w := by
  funext i
  apply congrArg w
  apply Fin.ext
  exact Nat.zero_add _

private lemma pathExpect_segment {m L k : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (t : ℕ) (h : t + k ≤ L) (F : S_arxiv_2609_27836.Path m k → ℝ) :
    pathExpect P π (fun w : S_arxiv_2609_27836.Path m L => F (segment w t h)) = pathExpect P π F := by
  induction L generalizing k t with
  | zero =>
    obtain rfl : k = 0 := by omega
    obtain rfl : t = 0 := by omega
    simp only [segment_zero]
  | succ L ih =>
    cases t with
    | zero =>
      by_cases hk : k = L + 1
      · subst k
        simp only [segment_zero]
      · let h' : 0 + k ≤ L := by omega
        calc
          _ = pathExpect P π (fun w : S_arxiv_2609_27836.Path m (L + 1) =>
              F (segment (Fin.init w) 0 h')) := rfl
          _ = _ := (pathExpect_init hP _).trans (ih 0 h' F)
    | succ t =>
      let h' : t + k ≤ L := by omega
      calc
        _ = pathExpect P π (fun w : S_arxiv_2609_27836.Path m (L + 1) =>
            F (segment (Fin.tail w) t h')) := by
          congr 1
          funext w
          congr 1
          funext i
          apply congrArg w
          apply Fin.ext
          dsimp [segment, Fin.tail]
          omega
        _ = _ := (pathExpect_tail hP _).trans (ih t h' F)

private lemma pathWeight_mass {m n : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) : ∑ w : S_arxiv_2609_27836.Path m n, pathWeight P π w = 1 := by
  have h := pathExpect_segment (L := n) (k := 0) hP 0 (by omega) (fun _ => 1)
  simp only [pathExpect, mul_one] at h
  rw [h]
  simp only [pathWeight, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  exact ((Equiv.funUnique (Fin 1) (Fin m)).sum_comp π).trans hP.2.1

private def windowValue {m n L : ℕ} (f : Counts m → ℝ)
    (w : S_arxiv_2609_27836.Path m L) (t : ℕ) (ht : t + n ≤ L) : ℝ :=
  f (occupation (fun i : Fin n => w ⟨t + i.val, by omega⟩))

private noncomputable def adjacentBlockEnergy {m : ℕ} (n : ℕ) (P : StateKernel m)
    (π : Fin m → ℝ) (f : Counts m → ℝ) : ℝ :=
  (∑ w : S_arxiv_2609_27836.Path m (2 * n), pathWeight P π w *
    (windowValue f w 0 (by omega : 0 + n ≤ 2 * n) -
      windowValue f w n (by omega : n + n ≤ 2 * n)) ^ 2) / 2

private lemma adjacentBlockEnergy_le {m n : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (f : Counts m → ℝ) :
    adjacentBlockEnergy n P π f ≤ (n : ℝ) ^ 2 * windowEnergy n P π f := by
  let F : S_arxiv_2609_27836.Path m n → ℝ := fun w =>
    (f (occupation (fun i : Fin n => w i.castSucc)) -
      f (occupation (fun i : Fin n => w i.succ))) ^ 2
  let W (w : S_arxiv_2609_27836.Path m (2 * n)) (t : ℕ) : ℝ :=
    if h : t ≤ n then windowValue f w t (by omega : t + n ≤ 2 * n) else 0
  have hshift (t : ℕ) (ht : t < n) :
      pathExpect P π (fun w => (W w (t + 1) - W w t) ^ 2) = pathExpect P π F := by
    let h : t + n ≤ 2 * n := by omega
    have h' := pathExpect_segment hP t h F
    rw [← h']
    apply congrArg (pathExpect P π)
    funext w
    simp only [W, dif_pos (show t + 1 ≤ n by omega), dif_pos ht.le]
    have h₀ : windowValue f w t (by omega : t + n ≤ 2 * n) =
        f (occupation (fun i : Fin n => (segment w t h) i.castSucc)) := rfl
    have h₁ : windowValue f w (t + 1) (by omega : t + 1 + n ≤ 2 * n) =
        f (occupation (fun i : Fin n => (segment w t h) i.succ)) := by
      unfold windowValue
      congr 2
      funext i
      apply congrArg w
      apply Fin.ext
      dsimp [segment]
      omega
    rw [h₀, h₁]
    dsimp [F]
    ring
  have hpoint (w : S_arxiv_2609_27836.Path m (2 * n)) :
      (windowValue f w 0 (by omega : 0 + n ≤ 2 * n) -
        windowValue f w n (by omega : n + n ≤ 2 * n)) ^ 2 ≤
      (n : ℝ) * ∑ t ∈ Finset.range n, (W w (t + 1) - W w t) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n)
      (fun t => W w (t + 1) - W w t) (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
    rw [Finset.sum_range_sub, mul_comm] at h
    simp only [W, dif_pos (Nat.zero_le n), dif_pos (le_refl n)] at h
    nlinarith
  have hsum : ∑ w : S_arxiv_2609_27836.Path m (2 * n), pathWeight P π w *
      (windowValue f w 0 (by omega : 0 + n ≤ 2 * n) -
        windowValue f w n (by omega : n + n ≤ 2 * n)) ^ 2 ≤
      (n : ℝ) ^ 2 * pathExpect P π F := by
    calc
      _ ≤ ∑ w : S_arxiv_2609_27836.Path m (2 * n), pathWeight P π w *
          ((n : ℝ) * ∑ t ∈ Finset.range n, (W w (t + 1) - W w t) ^ 2) :=
        Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hpoint w) (pathWeight_nonneg hP w)
      _ = (n : ℝ) * ∑ w : S_arxiv_2609_27836.Path m (2 * n), ∑ t ∈ Finset.range n,
          pathWeight P π w * (W w (t + 1) - W w t) ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro w _
        rw [← Finset.mul_sum]
        ring
      _ = (n : ℝ) * ∑ t ∈ Finset.range n, pathExpect P π (fun w => (W w (t + 1) - W w t) ^ 2) := by
        rw [Finset.sum_comm]
        rfl
      _ = _ := by
        rw [Finset.sum_congr rfl (fun t ht => hshift t (Finset.mem_range.mp ht))]
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
  change _ / 2 ≤ (n : ℝ) ^ 2 * (pathExpect P π F / 2)
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hsum (by norm_num)

private lemma heavy_mass_pos {m : ℕ} (hm : 2 ≤ m)
    {P : StateKernel m} {π : Fin m → ℝ} (hP : ReversibleKernel P π) :
    0 < ∑ v ∈ Finset.univ.filter (fun v => 1 ≤ 2 * (m : ℝ) * π v), π v := by
  let A := Finset.univ.filter (fun v => 1 ≤ 2 * (m : ℝ) * π v)
  have hM : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hne : ∃ v, v ∈ A := by
    by_contra! h
    have hsmall (v : Fin m) : π v ≤ 1 / (2 * (m : ℝ)) := by
      rw [le_div_iff₀ (by positivity), mul_comm]
      have hv := h v
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hv
      exact hv.le
    have hb : ∑ v, π v ≤ ∑ _ : Fin m, 1 / (2 * (m : ℝ)) :=
      Finset.sum_le_sum fun v _ => hsmall v
    rw [hP.2.1] at hb
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hb
    have hhalf : (m : ℝ) * (1 / (2 * (m : ℝ))) = 1 / 2 := by
      field_simp [hM.ne']
    rw [hhalf] at hb
    norm_num at hb
  obtain ⟨v, hv⟩ := hne
  exact (hP.1 v).trans_le (Finset.single_le_sum (fun x _ => (hP.1 x).le) hv)

private lemma short_window_combine {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {P : StateKernel m} {π : Fin m → ℝ} (hP : ReversibleKernel P π)
    (f : Counts m → ℝ) (hshort : (n : ℝ) * baseGap P π ≤ m)
    (hsep : min 1 ((n : ℝ) * baseGap P π) * windowVariance n P π f ≤
      4 * adjacentBlockEnergy n P π f) :
    baseGap P π * windowVariance n P π f ≤
      (1080 * (m : ℝ) * (n : ℝ)) * windowEnergy n P π f := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hm₀ : (0 : ℝ) < m := by linarith
  have hn₀ : (0 : ℝ) < n := by linarith
  have hsep' : (n : ℝ) * baseGap P π / (m : ℝ) ≤ min 1 ((n : ℝ) * baseGap P π) := by
    rw [le_min_iff]
    exact ⟨by rwa [div_le_iff₀ hm₀, one_mul],
      div_le_self (mul_nonneg hn₀.le (baseGap_pos hm hP).le) (by linarith)⟩
  have h := (mul_le_mul_of_nonneg_right hsep' (windowVariance_nonneg hP f)).trans
    (hsep.trans (mul_le_mul_of_nonneg_left (adjacentBlockEnergy_le hP f) (by norm_num)))
  have hcancel : (n : ℝ) * (baseGap P π * windowVariance n P π f) ≤
      (n : ℝ) * (4 * (m : ℝ) * (n : ℝ) * windowEnergy n P π f) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hm₀] at h
    nlinarith only [h]
  refine (le_of_mul_le_mul_left hcancel hn₀).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hm₀.le) hn₀.le)
    (windowEnergy_nonneg hP f)

private lemma normalized_bound_of_poincare {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {P : StateKernel m} {π : Fin m → ℝ} (hP : ReversibleKernel P π)
    (hpoincare : ∀ f : Counts m → ℝ, 0 < windowVariance n P π f →
      baseGap P π * windowVariance n P π f ≤
        (1080 * (m : ℝ) * (n : ℝ)) * windowEnergy n P π f) :
    1 / (1080 * (m : ℝ)) ≤ (n : ℝ) * projectedGap n P π / baseGap P π := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hm₀ : (0 : ℝ) < m := by linarith
  have hn₀ : (0 : ℝ) < n := by linarith
  have hγ := baseGap_pos hm hP
  have hscale : 0 < 1080 * (m : ℝ) * (n : ℝ) := by positivity
  have hpg : baseGap P π / (1080 * (m : ℝ) * (n : ℝ)) ≤ projectedGap n P π := by
    unfold projectedGap
    split
    · rename_i h
      obtain ⟨f, hf⟩ := h
      refine le_csInf ?_ ?_
      · exact ⟨_, f, hf, rfl⟩
      · rintro a ⟨g, hg, rfl⟩
        rw [div_le_div_iff₀ hscale hg]
        simpa only [mul_comm (windowEnergy n P π g)] using hpoincare g hg
    · rw [div_le_iff₀ hscale, one_mul]
      have hmn := mul_nonneg (sub_nonneg.mpr hm') (sub_nonneg.mpr hn')
      exact (baseGap_le_two hm hP).trans (by nlinarith)
  rw [le_div_iff₀ hγ, div_mul_eq_mul_div, one_mul]
  have hrew : baseGap P π / (1080 * (m : ℝ)) =
      (n : ℝ) * (baseGap P π / (1080 * (m : ℝ) * (n : ℝ))) := by
    field_simp [hm₀.ne', hn₀.ne']
  rw [hrew]
  exact mul_le_mul_of_nonneg_left hpg hn₀.le

/-- Adjacent block separation, as in Lemma 3.1 with the smaller constant 1/4. -/
def H1 : Prop :=
  ∀ (m n : ℕ) (P : StateKernel m) (π : Fin m → ℝ), 2 ≤ m → 2 ≤ n →
    ReversibleKernel P π → ∀ f : Counts m → ℝ,
    min 1 ((n : ℝ) * baseGap P π) * windowVariance n P π f ≤
      4 * ((∑ w : S_arxiv_2609_27836.Path m (2 * n), pathWeight P π w *
        (f (occupation (fun i : Fin n => w ⟨i.val, by omega⟩)) -
          f (occupation (fun i : Fin n => w ⟨n + i.val, by omega⟩))) ^ 2) / 2)

/-- Centered anchor-free estimate, using the heavy-anchor hitting bound in Corollary 4.6. -/
def H2 : Prop :=
  ∀ (m n : ℕ) (P : StateKernel m) (π : Fin m → ℝ), 2 ≤ m → 2 ≤ n →
    ReversibleKernel P π → ∀ (f : Counts m → ℝ) (v : Fin m),
    1 ≤ 2 * (m : ℝ) * π v →
    let K (w : S_arxiv_2609_27836.Path m n) := occupation (fun i : Fin n => w i.castSucc)
    let p (w : S_arxiv_2609_27836.Path m n) := pathWeight P (fun x => if x = v then 1 else 0) w
    let c := ∑ w, p w * f (K w)
    let B := 3 * (m : ℝ) / baseGap P π
    (∑ w : S_arxiv_2609_27836.Path m n, if K w v = 0 then pathWeight P π w * (f (K w) - c) ^ 2 else 0) ≤
      (60 * B ^ 2 + 4 * (n : ℝ) * B) * windowEnergy n P π f

/-- First-anchor transport, with the hitting bound from Lemma 3.3 and the hit probability ≤ 1. -/
def H3 : Prop :=
  ∀ (m n : ℕ) (P : StateKernel m) (π : Fin m → ℝ), 2 ≤ m → 2 ≤ n →
    ReversibleKernel P π → ∀ (f : Counts m → ℝ) (v : Fin m),
    1 ≤ 2 * (m : ℝ) * π v →
    let K (w : S_arxiv_2609_27836.Path m n) := occupation (fun i : Fin n => w i.castSucc)
    let p (w : S_arxiv_2609_27836.Path m n) := pathWeight P (fun x => if x = v then 1 else 0) w
    let c := ∑ w, p w * f (K w)
    let B := 3 * (m : ℝ) / baseGap P π
    (∑ w : S_arxiv_2609_27836.Path m n, if K w v = 0 then 0 else pathWeight P π w * (f (K w) - c) ^ 2) ≤
      4 * ((n : ℝ) * B + B ^ 2) * windowEnergy n P π f +
        2 * variance p (fun w => f (K w))

/-- Proposition 7.5 with both sides multiplied by the total mass of the heavy anchors. -/
def H4 : Prop :=
  ∀ (m n : ℕ) (P : StateKernel m) (π : Fin m → ℝ), 2 ≤ m → 2 ≤ n →
    ReversibleKernel P π → (m : ℝ) < (n : ℝ) * baseGap P π → ∀ f : Counts m → ℝ,
    let A := Finset.univ.filter (fun v => 1 ≤ 2 * (m : ℝ) * π v)
    let V (v : Fin m) := variance (fun w : S_arxiv_2609_27836.Path m n =>
      pathWeight P (fun x => if x = v then 1 else 0) w)
      (fun w => f (occupation (fun i : Fin n => w i.castSucc)))
    let B := 3 * (m : ℝ) / baseGap P π
    (∑ v ∈ A, π v * V v) ≤ (∑ v ∈ A, π v) *
      ((64 * (n : ℝ) * B + 48 * (n : ℝ)) * windowEnergy n P π f)

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2609_27836_R1_H1_R1.H1 := by
  intro h₁ h₂ h₃ h₄ m hm a ha
  obtain ⟨n, P, π, hn, hP, rfl⟩ := ha
  apply normalized_bound_of_poincare hm hn hP
  intro f _
  by_cases hshort : (n : ℝ) * baseGap P π ≤ m
  · apply short_window_combine hm hn hP f hshort
    simpa only [adjacentBlockEnergy, windowValue, Nat.zero_add] using h₁ m n P π hm hn hP f
  have hlong := lt_of_not_ge hshort
  let γ := baseGap P π
  let B := 3 * (m : ℝ) / γ
  let A := Finset.univ.filter (fun v => 1 ≤ 2 * (m : ℝ) * π v)
  let α := ∑ v ∈ A, π v
  let K (w : S_arxiv_2609_27836.Path m n) := occupation (fun i : Fin n => w i.castSucc)
  let p (v : Fin m) (w : S_arxiv_2609_27836.Path m n) := pathWeight P (fun x => if x = v then 1 else 0) w
  let V (v : Fin m) := variance (p v) (fun w => f (K w))
  let E := windowEnergy n P π f
  let W := windowVariance n P π f
  have hV : ∑ v ∈ A, π v * V v ≤ α * ((64 * (n : ℝ) * B + 48 * (n : ℝ)) * E) :=
    h₄ m n P π hm hn hP hlong f
  have hsingle (v : Fin m) (hv : v ∈ A) :
      W ≤ (64 * B ^ 2 + 8 * (n : ℝ) * B) * E + 2 * V v := by
    have hheavy : 1 ≤ 2 * (m : ℝ) * π v := (Finset.mem_filter.mp hv).2
    let c := ∑ w, p v w * f (K w)
    have hno : (∑ w : S_arxiv_2609_27836.Path m n, if K w v = 0 then
        pathWeight P π w * (f (K w) - c) ^ 2 else 0) ≤ (60 * B ^ 2 + 4 * (n : ℝ) * B) * E :=
      h₂ m n P π hm hn hP f v hheavy
    have hhit : (∑ w : S_arxiv_2609_27836.Path m n, if K w v = 0 then
        0 else pathWeight P π w * (f (K w) - c) ^ 2) ≤
        4 * ((n : ℝ) * B + B ^ 2) * E + 2 * V v :=
      h₃ m n P π hm hn hP f v hheavy
    have hcenter : W ≤ ∑ w : S_arxiv_2609_27836.Path m n, pathWeight P π w * (f (K w) - c) ^ 2 :=
      variance_le_center (pathWeight_mass hP) c
    have hsplit : (∑ w : S_arxiv_2609_27836.Path m n, pathWeight P π w * (f (K w) - c) ^ 2) =
        (∑ w : S_arxiv_2609_27836.Path m n, if K w v = 0 then pathWeight P π w * (f (K w) - c) ^ 2 else 0) +
        (∑ w : S_arxiv_2609_27836.Path m n, if K w v = 0 then 0 else pathWeight P π w * (f (K w) - c) ^ 2) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro w _
      by_cases h : K w v = 0 <;> simp [h]
    rw [hsplit] at hcenter
    linarith
  have hα : 0 < α := heavy_mass_pos hm hP
  have havg : W ≤ (64 * B ^ 2 + 136 * (n : ℝ) * B + 96 * (n : ℝ)) * E := by
    apply le_of_mul_le_mul_of_pos_left _ hα
    calc
      α * W = ∑ v ∈ A, π v * W := Finset.sum_mul _ _ _
      _ ≤ ∑ v ∈ A, π v * ((64 * B ^ 2 + 8 * (n : ℝ) * B) * E + 2 * V v) :=
        Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hsingle v hv) (hP.1 v).le
      _ = α * ((64 * B ^ 2 + 8 * (n : ℝ) * B) * E) + 2 * ∑ v ∈ A, π v * V v := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, mul_left_comm (π _) 2,
          ← Finset.mul_sum]
        rfl
      _ ≤ _ := by linarith
  have hγ : 0 < γ := baseGap_pos hm hP
  have hγm : γ ≤ (m : ℝ) := (baseGap_le_two hm hP).trans (by exact_mod_cast hm)
  have hn₀ : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hB : 0 ≤ B := div_nonneg (by positivity) hγ.le
  have hBg : B * γ = 3 * (m : ℝ) := div_mul_cancel₀ _ hγ.ne'
  have hBn : B ≤ 3 * (n : ℝ) := (div_le_iff₀ hγ).mpr (by linarith [hlong])
  have hquad : B ^ 2 ≤ 3 * (n : ℝ) * B := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right hBn hB
  have hbound :
      γ * (64 * B ^ 2 + 136 * (n : ℝ) * B + 96 * (n : ℝ)) ≤ 1080 * (m : ℝ) * (n : ℝ) := by
    have h₅ := mul_le_mul_of_nonneg_left hquad hγ.le
    have h₆ := mul_le_mul_of_nonneg_left hγm hn₀
    have h₇ := congrArg (fun x : ℝ => (n : ℝ) * x) hBg
    nlinarith only [h₅, h₆, h₇]
  calc
    γ * W ≤ γ * ((64 * B ^ 2 + 136 * (n : ℝ) * B + 96 * (n : ℝ)) * E) :=
      mul_le_mul_of_nonneg_left havg hγ.le
    _ = (γ * (64 * B ^ 2 + 136 * (n : ℝ) * B + 96 * (n : ℝ))) * E := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hbound (windowEnergy_nonneg hP f)

end OMA.R_arxiv_2609_27836_R1_H1_R1_H1_R1
