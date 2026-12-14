import OMAReductions.R_arxiv_2609_27836_R1_H1_R1_H1_R1

-- Step arxiv-2609.27836.R1.H1.R1.H1.R1.H3: hypothesis H3 of reduction arxiv-2609.27836.R1.H1.R1.H1.R1
-- Credit: @zepedroc
-- H3 := ∀ (m n : ℕ) (P : StateKernel m) (π : Fin m → ℝ), 2 ≤ m → 2 ≤ n →     ReversibleKernel P π → ∀ (f : Counts m → ℝ) (v : Fin m),     1 ≤ 2 * (m : ℝ) * π v →     let K (w : S_arxiv_2609_27836.Path m n) := occupation (fun i : Fin n => w i.castSucc)     let p (w : S_arxiv_2609_27836.Path m n) := pathWeight P (fun x => if x = v then 1 else 0) w     let c := ∑ w, p w * f (K w)     let B := 3 * (m : ℝ) / baseGap P π     (∑ w : S_arxiv_2609_27836.Path m n, if K w v = 0 then 0 else pathWeight P π w * (f (K w) - c) ^ 2) ≤       4 * ((n : ℝ) * B + B ^ 2) * windowEnergy n P π f +         2 * variance p (fun w => f (K w))

open scoped BigOperators
open OMA.S_arxiv_2609_27836

noncomputable section
namespace FirstAnchorProof
-- The finite Dirichlet estimates and gap positivity follow the parent reduction
-- and .oma/scratch/KLowRed.lean by @zepedroc.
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


private lemma gap_poincare {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (f : Fin m → ℝ) :
    baseGap P π * variance π f ≤ baseEnergy₂ P π f / 2 := by
  have hv : 0 ≤ variance π f :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hP.1 i).le (sq_nonneg _)
  rcases hv.eq_or_lt with h | h
  · rw [← h, mul_zero]
    exact div_nonneg (baseEnergy₂_nonneg hP f) (by norm_num)
  · have hb : baseGap P π ≤ baseEnergy₂ P π f / (2 * variance π f) := by
      unfold baseGap
      apply csInf_le
      · refine ⟨0, ?_⟩
        rintro a ⟨g, hg, rfl⟩
        exact div_nonneg (baseEnergy₂_nonneg hP g) (by positivity)
      · exact ⟨f, h, rfl⟩
    have hh := (le_div_iff₀ (show 0 < 2 * variance π f by positivity)).mp hb
    nlinarith only [hh]

-- Dirichlet form expansion adapted from energy_pair in the merged H1 proof
-- by @sashaMSU. The Rayleigh quotient argument also follows that proof.
private lemma dirichlet {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (f : Fin m → ℝ) :
    baseEnergy₂ P π f / 2 =
      ∑ i, π i * f i * (f i - ∑ j, P i j * f j) := by
  have hL (i : Fin m) : ∑ j, π i * P i j * f i ^ 2 = π i * f i ^ 2 := by
    calc
      _ = ∑ j, P i j * (π i * f i ^ 2) := Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by rw [← Finset.sum_mul, hP.2.2.2.1, one_mul]
  have hR : ∑ i, ∑ j, π i * P i j * f j ^ 2 = ∑ i, π i * f i ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, stationary hP]
  have hh : baseEnergy₂ P π f =
      (∑ i, π i * f i ^ 2) + (∑ i, π i * f i ^ 2) -
        2 * ∑ i, π i * f i * (∑ j, P i j * f j) := by
    unfold baseEnergy₂
    simp only [Finset.mul_sum]
    nth_rw 2 [← hR]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← hL i, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hh]
  simp only [mul_sub, Finset.sum_sub_distrib, pow_two, mul_assoc]
  ring

private def killed {m : ℕ} (P : StateKernel m) (v : Fin m) (g : Fin m → ℝ)
    (x : Fin m) : ℝ :=
  if x = v then 0 else ∑ y, P x y * g y

private def green {m : ℕ} (P : StateKernel m) (v y : Fin m) : ℕ → Fin m → ℝ
  | 0 => fun _ => 0
  | r + 1 => fun x => (if x = y ∧ x ≠ v then 1 else 0) + killed P v (green P v y r) x

private lemma green_anchor {m : ℕ} (P : StateKernel m) (v y : Fin m) (r : ℕ) :
    green P v y r v = 0 := by
  cases r <;> simp [green, killed]

private lemma green_nonneg {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v y : Fin m) (r : ℕ) (x : Fin m) :
    0 ≤ green P v y r x := by
  induction r generalizing x with
  | zero => rfl
  | succ r ih =>
    rw [green]
    apply add_nonneg
    · split <;> norm_num
    · unfold killed
      split
      · exact le_rfl
      · exact Finset.sum_nonneg fun i _ => mul_nonneg (hP.2.2.1 _ _) (ih i)

private lemma green_mono {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v y : Fin m) (r : ℕ) (x : Fin m) :
    green P v y r x ≤ green P v y (r + 1) x := by
  induction r generalizing x with
  | zero => exact green_nonneg hP _ _ _ _
  | succ r ih =>
    rw [green, green]
    apply add_le_add_right
    unfold killed
    split
    · exact le_rfl
    · exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (ih z) (hP.2.2.1 x z)

private lemma green_le_diagonal {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v y : Fin m) (r : ℕ) (x : Fin m) :
    green P v y r x ≤ green P v y r y := by
  induction r generalizing x with
  | zero => rfl
  | succ r ih =>
    by_cases hxy : x = y
    · simp [hxy]
    by_cases hxv : x = v
    · rw [hxv, green_anchor]
      exact green_nonneg hP _ _ _ _
    have hstep : green P v y (r + 1) x = ∑ z, P x z * green P v y r z := by
      change (if x = y ∧ x ≠ v then 1 else 0) + killed P v (green P v y r) x = _
      simp [killed, hxy, hxv]
    rw [hstep]
    calc
      _ ≤ ∑ z, P x z * green P v y r y :=
        Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (ih z) (hP.2.2.1 x z)
      _ = green P v y r y := by rw [← Finset.sum_mul, hP.2.2.2.1, one_mul]
      _ ≤ _ := green_mono hP _ _ _ _

private lemma variance_two_states {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) {v y : Fin m} (hy : y ≠ v)
    (f : Fin m → ℝ) (hf : f v = 0) :
    π y * π v * (f y) ^ 2 ≤ (π y + π v) * variance π f := by
  let c := ∑ x, π x * f x
  have hsmall : π y * (f y - c) ^ 2 + π v * (f v - c) ^ 2 ≤ variance π f := by
    have h := Finset.sum_le_sum_of_subset_of_nonneg
      (show ({y, v} : Finset (Fin m)) ⊆ Finset.univ from Finset.subset_univ _)
      (f := fun i => π i * (f i - c) ^ 2)
      (fun i _ _ => mul_nonneg (hP.1 i).le (sq_nonneg _))
    simpa [hy, c, variance] using h
  have hsq := sq_nonneg (π y * (f y - c) - π v * c)
  have hh := mul_le_mul_of_nonneg_left hsmall (add_nonneg (hP.1 y).le (hP.1 v).le)
  rw [hf] at hh
  nlinarith only [hh, hsq]

-- Finite Green-column version of Xiang and Zhang, Lemma 3.3.
-- Testing Poincaré on a column gives its diagonal bound using only two states.
private lemma green_diagonal_bound {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (hγ : 0 < baseGap P π) {v y : Fin m} (hy : y ≠ v)
    (r : ℕ) : green P v y r y ≤ (1 + π y / π v) / baseGap P π := by
  let g := green P v y r
  have hg (x : Fin m) : 0 ≤ g x := green_nonneg hP _ _ _ _
  have hv : g v = 0 := green_anchor _ _ _ _
  have hδ (x : Fin m) (hx : x ≠ v) :
      g x - (∑ z, P x z * g z) ≤ if x = y then 1 else 0 := by
    have h := green_mono hP v y r x
    change g x ≤ (if x = y ∧ x ≠ v then 1 else 0) + killed P v g x at h
    simp [killed, hx] at h
    linarith
  have hE : baseEnergy₂ P π g / 2 ≤ π y * g y := by
    rw [dirichlet hP]
    calc
      _ ≤ ∑ x, (if x = y then π y * g y else 0) := by
        refine Finset.sum_le_sum fun x _ => ?_
        by_cases hx : x = v
        · subst x
          simp [hv, hy.symm]
        have h := mul_le_mul_of_nonneg_left (hδ x hx) (mul_nonneg (hP.1 x).le (hg x))
        by_cases hxy : x = y
        · simpa [hxy] using h
        · simpa [hxy] using h
      _ = _ := by simp
  change g y ≤ _
  rcases (hg y).eq_or_lt with hz | hp
  · rw [← hz]
    exact div_nonneg (add_nonneg zero_le_one (div_nonneg (hP.1 y).le (hP.1 v).le)) hγ.le
  have h1 := mul_le_mul_of_nonneg_left (variance_two_states hP hy g hv) hγ.le
  have h2 := mul_le_mul_of_nonneg_left ((gap_poincare hP g).trans hE)
    (add_nonneg (hP.1 y).le (hP.1 v).le)
  have h3 : (π y * g y) * (baseGap P π * π v * g y) ≤
      (π y * g y) * (π y + π v) := by nlinarith only [h1, h2]
  have h4 := le_of_mul_le_mul_of_pos_left h3 (mul_pos (hP.1 y) hp)
  rw [le_div_iff₀ hγ, ← mul_le_mul_iff_right₀ (hP.1 v)]
  rw [mul_add, mul_one, mul_div_cancel₀ _ (hP.1 v).ne']
  nlinarith only [h4]

private def pastStep {m : ℕ} (P : StateKernel m) (v : Fin m)
    (g : Fin m → ℝ) (x : Fin m) : ℝ :=
  ∑ y, P x y * (if y = v then 0 else g y)

private def avoid {m : ℕ} (P : StateKernel m) (v : Fin m) (r : ℕ) (x : Fin m) : ℝ :=
  if x = v then 0 else ((pastStep P v)^[r] (fun _ => 1)) x

private lemma avoid_succ {m : ℕ} (P : StateKernel m) (v : Fin m) (r : ℕ) (x : Fin m) :
    avoid P v (r + 1) x = killed P v (avoid P v r) x := by
  simp only [avoid, killed, Function.iterate_succ_apply', pastStep]

private lemma sum_avoid_eq_green {m : ℕ} (P : StateKernel m) (v : Fin m) (r : ℕ) (x : Fin m) :
    ∑ s ∈ Finset.range r, avoid P v s x = ∑ y, green P v y r x := by
  induction r generalizing x with
  | zero => simp [green]
  | succ r ih =>
    rw [Finset.sum_range_succ']
    simp only [avoid_succ, green, Finset.sum_add_distrib]
    have hδ : (∑ y : Fin m, if x = y ∧ x ≠ v then (1 : ℝ) else 0) = avoid P v 0 x := by
      by_cases hx : x = v
      · simp [hx, avoid]
      · simp [hx, avoid]
    rw [hδ, add_comm _ (avoid P v 0 x)]
    congr 1
    by_cases hx : x = v
    · simp [killed, hx]
    simp only [killed, if_neg hx, Finset.sum_comm (s := Finset.range r), ← Finset.mul_sum, ih]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]

private lemma sum_avoid_le {m : ℕ} (hm : 2 ≤ m)
    {P : StateKernel m} {π : Fin m → ℝ} (hP : ReversibleKernel P π)
    (v : Fin m) (hv : 1 ≤ 2 * (m : ℝ) * π v) (r : ℕ) (x : Fin m) :
    ∑ s ∈ Finset.range r, avoid P v s x ≤ 3 * (m : ℝ) / baseGap P π := by
  classical
  have hγ := baseGap_pos hm hP
  have hzero : green P v v r x = 0 := by
    refine le_antisymm ?_ (green_nonneg hP _ _ _ _)
    exact (green_le_diagonal hP v v r x).trans_eq (green_anchor P v v r)
  rw [sum_avoid_eq_green, ← Finset.sum_erase_add _ _ (Finset.mem_univ v), hzero, add_zero]
  calc
    _ ≤ ∑ y ∈ (Finset.univ : Finset (Fin m)).erase v, (1 + π y / π v) / baseGap P π :=
      Finset.sum_le_sum fun y hy => (green_le_diagonal hP v y r x).trans
        (green_diagonal_bound hP hγ (Finset.ne_of_mem_erase hy) r)
    _ ≤ _ := by
      simp only [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
        nsmul_eq_mul, mul_one]
      rw [div_le_div_iff_of_pos_right hγ]
      have hcard : ((Finset.univ.erase v).card : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast (Finset.card_le_card (Finset.erase_subset v Finset.univ)).trans_eq
          (by simp : (Finset.univ : Finset (Fin m)).card = m)
      have hmass : ∑ y ∈ Finset.univ.erase v, π y ≤ 1 := by
        rw [← hP.2.1]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun y _ _ =>
          (hP.1 y).le
      have hratio : (∑ y ∈ Finset.univ.erase v, π y) / π v ≤ 2 * (m : ℝ) :=
        (div_le_iff₀ (hP.1 v)).mpr (hmass.trans hv)
      linarith only [hcard, hratio]

open scoped Classical

-- Finite path expectations and the snoc/cons identities follow the merged H1
-- proof by @sashaMSU and the parent reduction by @zepedroc. The extension
-- identities originate in the R1.H2 proof by @claudevsmith-coder.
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
    (hrow : ∀ i, ∑ j, P i j = 1) (F : OMA.S_arxiv_2609_27836.Path m n → ℝ) :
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
    _ = _ := by rw [← Finset.mul_sum, hrow, mul_one]

private def segment {m L k : ℕ} (w : OMA.S_arxiv_2609_27836.Path m L) (t : ℕ) (h : t + k ≤ L) : OMA.S_arxiv_2609_27836.Path m k :=
  fun i => w ⟨t + i.val, by omega⟩

private lemma segment_zero {m L : ℕ} (w : OMA.S_arxiv_2609_27836.Path m L) (h : 0 + L ≤ L) :
    segment w 0 h = w := by
  funext i
  apply congrArg w
  apply Fin.ext
  exact Nat.zero_add _


private lemma expect_nonneg {m L : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (F : OMA.S_arxiv_2609_27836.Path m L → ℝ) (hF : ∀ w, 0 ≤ F w) :
    0 ≤ pathExpect P π F :=
  Finset.sum_nonneg fun w _ => mul_nonneg
    (mul_nonneg (hP.1 _).le (Finset.prod_nonneg fun _ _ => hP.2.2.1 _ _)) (hF w)

private lemma expect_mono {m L : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (F G : OMA.S_arxiv_2609_27836.Path m L → ℝ)
    (h : ∀ w, F w ≤ G w) : pathExpect P π F ≤ pathExpect P π G :=
  Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (h w)
    (mul_nonneg (hP.1 _).le (Finset.prod_nonneg fun _ _ => hP.2.2.1 _ _))

private lemma expect_add {m L : ℕ} (P : StateKernel m) (π : Fin m → ℝ)
    (F G : OMA.S_arxiv_2609_27836.Path m L → ℝ) :
    pathExpect P π (fun w => F w + G w) = pathExpect P π F + pathExpect P π G := by
  simp only [pathExpect, mul_add, Finset.sum_add_distrib]

private lemma expect_scale {m L : ℕ} (P : StateKernel m) (π : Fin m → ℝ)
    (a : ℝ) (F : OMA.S_arxiv_2609_27836.Path m L → ℝ) :
    pathExpect P π (fun w => a * F w) = a * pathExpect P π F := by
  simp only [pathExpect, Finset.mul_sum, mul_left_comm (pathWeight P π _) a]

private lemma expect_sum {α : Type*} {m L : ℕ} (P : StateKernel m) (π : Fin m → ℝ)
    (s : Finset α) (F : α → OMA.S_arxiv_2609_27836.Path m L → ℝ) :
    pathExpect P π (fun w => ∑ i ∈ s, F i w) = ∑ i ∈ s, pathExpect P π (F i) := by
  simp only [pathExpect, Finset.mul_sum]
  exact Finset.sum_comm

private lemma expect_segment_zero {m L k : ℕ} (P : StateKernel m) (μ : Fin m → ℝ)
    (hrow : ∀ i, ∑ j, P i j = 1) (h : 0 + k ≤ L) (F : OMA.S_arxiv_2609_27836.Path m k → ℝ) :
    pathExpect P μ (fun w : OMA.S_arxiv_2609_27836.Path m L => F (segment w 0 h)) =
      pathExpect P μ F := by
  induction L with
  | zero =>
    obtain rfl : k = 0 := by omega
    simp only [segment_zero]
  | succ L ih =>
    by_cases hk : k = L + 1
    · subst k
      simp only [segment_zero]
    · have h' : 0 + k ≤ L := by omega
      calc
        _ = pathExpect P μ (fun w : OMA.S_arxiv_2609_27836.Path m (L + 1) =>
            F (segment (Fin.init w) 0 h')) := rfl
        _ = _ := (pathExpect_init hrow _).trans (ih h')

private lemma expect_one {m L : ℕ} (P : StateKernel m) (μ : Fin m → ℝ)
    (hrow : ∀ i, ∑ j, P i j = 1) :
    pathExpect P μ (fun _ : OMA.S_arxiv_2609_27836.Path m L => 1) = ∑ x, μ x := by
  have h := expect_segment_zero (L := L) (k := 0) P μ hrow (by omega) (fun _ => 1)
  rw [h]
  simp only [pathExpect, pathWeight, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  exact (Equiv.funUnique (Fin 1) (Fin m)).sum_comp μ

private def prefixAvoid {m L : ℕ} (v : Fin m) (s : ℕ)
    (w : OMA.S_arxiv_2609_27836.Path m L) : Prop :=
  ∀ j : Fin (L + 1), j.val < s → w j ≠ v

private lemma prefixAvoid_succ {m L : ℕ} (v : Fin m) (s : ℕ)
    (w : OMA.S_arxiv_2609_27836.Path m (L + 1)) :
    prefixAvoid v (s + 1) w ↔ w 0 ≠ v ∧ prefixAvoid v s (Fin.tail w) := by
  constructor
  · intro h
    exact ⟨h 0 (by simp), fun j hj => h j.succ (by simpa using Nat.succ_lt_succ hj)⟩
  · rintro ⟨h₀, ht⟩ j hj
    refine Fin.cases (fun _ => h₀) (fun i hi => ht i (by simpa using hi)) j hj

private lemma expect_tail_avoid {m L : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) (g : Fin m → ℝ)
    (F : OMA.S_arxiv_2609_27836.Path m L → ℝ) :
    pathExpect P (fun x => π x * g x) (fun w : OMA.S_arxiv_2609_27836.Path m (L + 1) =>
      if w 0 = v then 0 else F (Fin.tail w)) =
      pathExpect P (fun x => π x * pastStep P v g x) F := by
  unfold pathExpect
  rw [← (Fin.consEquiv (fun _ : Fin (L + 2) => Fin m)).sum_comp]
  change (∑ p : Fin m × OMA.S_arxiv_2609_27836.Path m L,
    pathWeight P (fun x => π x * g x) (Fin.cons p.1 p.2) *
      (if (Fin.cons (α := fun _ : Fin (L + 2) => Fin m) p.1 p.2) 0 = v then 0 else
        F (Fin.tail (Fin.cons (α := fun _ : Fin (L + 2) => Fin m) p.1 p.2)))) = _
  simp only [pathWeight_cons, Fin.tail_cons, Fin.cons_zero]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  simp only [pathWeight, pastStep, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x = v
  · simp [hx]
  · simp only [if_neg hx]
    rw [show π x * g x * P x (w 0) = (π x * P x (w 0)) * g x by ring,
      hP.2.2.2.2.1 x (w 0)]
    ring

private lemma expect_prefix {m L k : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) (s : ℕ) (h : s + k ≤ L)
    (g : Fin m → ℝ) (F : OMA.S_arxiv_2609_27836.Path m k → ℝ) :
    pathExpect P (fun x => π x * g x) (fun w : OMA.S_arxiv_2609_27836.Path m L =>
      if prefixAvoid v s w then F (segment w s h) else 0) =
      pathExpect P (fun x => π x * ((pastStep P v)^[s] g) x) F := by
  induction s generalizing L g with
  | zero =>
    simp only [prefixAvoid, Nat.not_lt_zero, false_implies, implies_true, if_true,
      Function.iterate_zero, id_eq]
    exact expect_segment_zero P _ hP.2.2.2.1 h F
  | succ s ih =>
    cases L with
    | zero => omega
    | succ L =>
      have h' : s + k ≤ L := by omega
      calc
        _ = pathExpect P (fun x => π x * g x) (fun w : OMA.S_arxiv_2609_27836.Path m (L + 1) =>
            if w 0 = v then 0 else
              if prefixAvoid v s (Fin.tail w) then F (segment (Fin.tail w) s h') else 0) := by
          congr 1
          funext w
          have hs : segment w (s + 1) h = segment (Fin.tail w) s h' := by
            funext i
            apply congrArg w
            apply Fin.ext
            simp only [Fin.val_succ]
            omega
          simp only [prefixAvoid_succ, hs]
          by_cases h₀ : w 0 = v <;> simp [h₀]
        _ = pathExpect P (fun x => π x * ((pastStep P v)^[s] (pastStep P v g)) x) F :=
          (expect_tail_avoid hP v g _).trans (ih h' _)
        _ = _ := by simp only [Function.iterate_succ_apply]

private lemma expect_at_anchor {m L : ℕ} (P : StateKernel m) (μ : Fin m → ℝ)
    (v : Fin m) (F : OMA.S_arxiv_2609_27836.Path m L → ℝ) :
    pathExpect P μ (fun w => if w 0 = v then F w else 0) =
      μ v * pathExpect P (fun x => if x = v then 1 else 0) F := by
  unfold pathExpect
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hw : w 0 = v <;> simp [pathWeight, hw, mul_assoc]

private def windowStart {m n : ℕ} (f : Counts m → ℝ)
    (w : OMA.S_arxiv_2609_27836.Path m n) : ℝ :=
  f (occupation (fun i : Fin n => w i.castSucc))

private def windowNext {m n : ℕ} (f : Counts m → ℝ)
    (w : OMA.S_arxiv_2609_27836.Path m n) : ℝ :=
  f (occupation (fun i : Fin n => w i.succ))

-- The segment coordinates and window telescoping follow the parent reduction
-- by @zepedroc. Here the telescope stops at the first anchor.
private def slide {m n : ℕ} (f : Counts m → ℝ)
    (w : OMA.S_arxiv_2609_27836.Path m (2 * n)) (s : ℕ) : ℝ :=
  if h : s + n ≤ 2 * n then windowStart f (segment w s h) else 0

private lemma slide_succ {m n : ℕ} (f : Counts m → ℝ)
    (w : OMA.S_arxiv_2609_27836.Path m (2 * n)) (s : Fin n) :
    slide f w (s.val + 1) = windowNext f (segment w s.val (by omega : s.val + n ≤ 2 * n)) := by
  rw [slide, dif_pos (show s.val + 1 + n ≤ 2 * n by omega)]
  unfold windowStart windowNext
  congr 2
  funext i
  apply congrArg w
  apply Fin.ext
  simp only [Fin.val_castSucc, Fin.val_succ]
  omega

private def hitAt {m n : ℕ} (v : Fin m)
    (w : OMA.S_arxiv_2609_27836.Path m (2 * n)) (t : Fin n) : Prop :=
  prefixAvoid v t.val w ∧ w ⟨t.val, by omega⟩ = v

private def hasAnchor {m n : ℕ} (v : Fin m)
    (w : OMA.S_arxiv_2609_27836.Path m (2 * n)) : Prop :=
  occupation (fun i : Fin n => (segment w 0 (by omega : 0 + n ≤ 2 * n)) i.castSucc) v ≠ 0

private lemma hitAt_exists {m n : ℕ} {v : Fin m}
    {w : OMA.S_arxiv_2609_27836.Path m (2 * n)} (h : hasAnchor v w) : ∃ t, hitAt v w t := by
  let S := (Finset.univ : Finset (Fin n)).filter (fun i => w ⟨i.val, by omega⟩ = v)
  have he : S.Nonempty := by
    by_contra hn
    have hz := Finset.not_nonempty_iff_eq_empty.mp hn
    apply h
    unfold occupation
    have heq : (Finset.univ.filter fun i : Fin n =>
        (segment w 0 (by omega : 0 + n ≤ 2 * n)) i.castSucc = v) = S := by
      ext i
      simp [S, segment]
    rw [heq]
    simp [hz]
  let t := S.min' he
  have ht := (Finset.mem_filter.mp (Finset.min'_mem S he)).2
  refine ⟨t, ?_, ht⟩
  intro j hj hw
  let i : Fin n := ⟨j.val, by omega⟩
  have hi : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
  exact (not_le_of_gt (show i < t from hj)) (Finset.min'_le S i hi)

private lemma hitAt_unique {m n : ℕ} {v : Fin m}
    {w : OMA.S_arxiv_2609_27836.Path m (2 * n)} {s t : Fin n}
    (hs : hitAt v w s) (ht : hitAt v w t) : s = t := by
  have not_lt {a b : Fin n} (ha : hitAt v w a) (hb : hitAt v w b) : ¬ a < b :=
    fun h => hb.1 ⟨a.val, by omega⟩ h ha.2
  exact le_antisymm (le_of_not_gt (not_lt ht hs)) (le_of_not_gt (not_lt hs ht))

private lemma expect_first_hit {m n : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) (t : Fin n)
    (F : OMA.S_arxiv_2609_27836.Path m n → ℝ) :
    pathExpect P π (fun w : OMA.S_arxiv_2609_27836.Path m (2 * n) =>
      if hitAt v w t then F (segment w t.val (by omega : t.val + n ≤ 2 * n)) else 0) =
      (π v * ((pastStep P v)^[t.val] (fun _ => 1)) v) *
        pathExpect P (fun x => if x = v then 1 else 0) F := by
  let h : t.val + n ≤ 2 * n := by omega
  have hpt (w : OMA.S_arxiv_2609_27836.Path m (2 * n)) :
      (if hitAt v w t then F (segment w t.val h) else 0) =
        if prefixAvoid v t.val w then
          (if (segment w t.val h) 0 = v then F (segment w t.val h) else 0) else 0 := by
    simp only [hitAt, segment, Fin.val_zero, Nat.add_zero]
    by_cases hw : prefixAvoid v t.val w <;>
      by_cases hx : w ⟨t.val, by omega⟩ = v <;> simp [hw, hx]
  simp_rw [hpt]
  simpa only [mul_one] using
    (expect_prefix hP v t.val h (fun _ => 1) (fun z => if z 0 = v then F z else 0)).trans
      (expect_at_anchor P _ v F)

private lemma prefixAvoid_last {m L : ℕ} (v : Fin m)
    (w : OMA.S_arxiv_2609_27836.Path m L) (s : Fin (L + 1)) :
    prefixAvoid v (s.val + 1) w ↔ prefixAvoid v s.val w ∧ w s ≠ v := by
  constructor
  · intro h
    exact ⟨fun j hj => h j (by omega), h s (by omega)⟩
  · rintro ⟨h, hs⟩ j hj
    by_cases hj' : j.val < s.val
    · exact h j hj'
    · have heq : j = s := Fin.ext (by omega)
      exact heq.symm ▸ hs

private lemma expect_avoid_edge {m n : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) (s : Fin n) (f : Counts m → ℝ) :
    pathExpect P π (fun w : OMA.S_arxiv_2609_27836.Path m (2 * n) =>
      if prefixAvoid v (s.val + 1) w then (slide f w (s.val + 1) - slide f w s.val) ^ 2 else 0) =
      ∑ z : OMA.S_arxiv_2609_27836.Path m n, pathWeight P π z *
        (windowNext f z - windowStart f z) ^ 2 * avoid P v s.val (z 0) := by
  let h : s.val + n ≤ 2 * n := by omega
  let G (z : OMA.S_arxiv_2609_27836.Path m n) :=
    if z 0 = v then 0 else (windowNext f z - windowStart f z) ^ 2
  have hpt (w : OMA.S_arxiv_2609_27836.Path m (2 * n)) :
      (if prefixAvoid v (s.val + 1) w then (slide f w (s.val + 1) - slide f w s.val) ^ 2 else 0) =
        if prefixAvoid v s.val w then G (segment w s.val h) else 0 := by
    rw [prefixAvoid_last v w (⟨s.val, by omega⟩ : Fin (2 * n + 1)),
      slide_succ f w s, slide, dif_pos h]
    simp only [G, segment, Fin.val_zero, Nat.add_zero]
    by_cases hw : prefixAvoid v s.val w <;> by_cases he : w ⟨s.val, by omega⟩ = v <;> simp [hw, he]
  simp_rw [hpt]
  have hp := expect_prefix hP v s.val h (fun _ => 1) G
  simp only [mul_one] at hp
  rw [hp]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hz : z 0 = v
  · simp [G, avoid, hz]
  · simp only [G, avoid, hz, if_false, pathWeight]
    ring

private lemma stopped_telescope {m n : ℕ} (f : Counts m → ℝ) (v : Fin m)
    (w : OMA.S_arxiv_2609_27836.Path m (2 * n)) {t : Fin n} (ht : hitAt v w t) :
    (slide f w 0 - slide f w t.val) ^ 2 ≤ (n : ℝ) *
      ∑ s : Fin n, if prefixAvoid v (s.val + 1) w
        then (slide f w (s.val + 1) - slide f w s.val) ^ 2 else 0 := by
  let D (s : ℕ) := (slide f w (s + 1) - slide f w s) ^ 2
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range t.val)
    (fun s => slide f w (s + 1) - slide f w s) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  rw [Finset.sum_range_sub, mul_comm] at h
  have he : (slide f w t.val - slide f w 0) ^ 2 = (slide f w 0 - slide f w t.val) ^ 2 := by ring
  rw [he] at h
  have hD (s : ℕ) : 0 ≤ D s := sq_nonneg _
  have hsum : ∑ s ∈ Finset.range t.val, D s ≤ ∑ s : Fin n,
      if prefixAvoid v (s.val + 1) w then D s.val else 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun s : ℕ => if prefixAvoid v (s + 1) w then D s else 0) n]
    calc
      _ = ∑ s ∈ Finset.range t.val, if prefixAvoid v (s + 1) w then D s else 0 := by
        apply Finset.sum_congr rfl
        intro s hs
        have hst := Finset.mem_range.mp hs
        rw [if_pos (show prefixAvoid v (s + 1) w from fun j hj => ht.1 j (by omega))]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_subset_range.mpr t.isLt.le) fun s _ _ => by split <;> positivity
  calc
    _ ≤ (t.val : ℝ) * ∑ s ∈ Finset.range t.val, D s := h
    _ ≤ (n : ℝ) * ∑ s ∈ Finset.range t.val, D s :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast t.isLt.le) (Finset.sum_nonneg fun s _ => hD s)
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)

private lemma expected_stopped_energy {m n : ℕ} (hm : 2 ≤ m)
    {P : StateKernel m} {π : Fin m → ℝ} (hP : ReversibleKernel P π) (f : Counts m → ℝ)
    (v : Fin m) (hv : 1 ≤ 2 * (m : ℝ) * π v) :
    pathExpect P π (fun w : OMA.S_arxiv_2609_27836.Path m (2 * n) =>
      ∑ s : Fin n, if prefixAvoid v (s.val + 1) w
        then (slide f w (s.val + 1) - slide f w s.val) ^ 2 else 0) ≤
      (3 * (m : ℝ) / baseGap P π) * (2 * windowEnergy n P π f) := by
  let d (z : OMA.S_arxiv_2609_27836.Path m n) :=
    pathWeight P π z * (windowNext f z - windowStart f z) ^ 2
  rw [expect_sum]
  simp_rw [expect_avoid_edge hP]
  change (∑ s : Fin n, ∑ z, d z * avoid P v s.val (z 0)) ≤ _
  rw [Finset.sum_comm]
  have he (z : OMA.S_arxiv_2609_27836.Path m n) :
      (∑ s : Fin n, d z * avoid P v s.val (z 0)) =
        d z * ∑ s ∈ Finset.range n, avoid P v s (z 0) := by
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun s => avoid P v s (z 0)) n]
  simp_rw [he]
  calc
    _ ≤ ∑ z, d z * (3 * (m : ℝ) / baseGap P π) :=
      Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (sum_avoid_le hm hP v hv n (z 0))
        (mul_nonneg (mul_nonneg (hP.1 _).le (Finset.prod_nonneg fun _ _ => hP.2.2.1 _ _))
          (sq_nonneg _))
    _ = _ := by
      rw [← Finset.sum_mul, mul_comm, windowEnergy, mul_div_assoc' 2,
        mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1
      apply Finset.sum_congr rfl
      intro z _
      unfold d windowNext windowStart
      ring

private lemma expected_first_hit {m n : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m)
    (F : OMA.S_arxiv_2609_27836.Path m n → ℝ) (hF : ∀ z, 0 ≤ F z) :
    pathExpect P π (fun w : OMA.S_arxiv_2609_27836.Path m (2 * n) =>
      ∑ t : Fin n, if hitAt v w t then F (segment w t.val (by omega : t.val + n ≤ 2 * n)) else 0) ≤
      pathExpect P (fun x => if x = v then 1 else 0) F := by
  let μ (t : Fin n) := π v * ((pastStep P v)^[t.val] (fun _ => 1)) v
  let πv : Fin m → ℝ := fun x => if x = v then 1 else 0
  have hmass (L : ℕ) : pathExpect (n := L) P πv (fun _ => 1) = 1 := by
    rw [expect_one _ _ hP.2.2.2.1]
    simp [πv]
  have hcount (w : OMA.S_arxiv_2609_27836.Path m (2 * n)) :
      (∑ t : Fin n, if hitAt v w t then (1 : ℝ) else 0) ≤ 1 := by
    by_cases h : ∃ t, hitAt v w t
    · obtain ⟨t, ht⟩ := h
      rw [Finset.sum_eq_single t]
      · simp [ht]
      · intro s _ hst
        exact if_neg fun hs => hst (hitAt_unique hs ht)
      · simp
    · simp [not_exists.mp h]
  have hμ : ∑ t, μ t ≤ 1 := by
    have hh := expect_mono hP _ (fun _ => 1) hcount
    rw [expect_sum, expect_one _ _ hP.2.2.2.1, hP.2.1] at hh
    have hterm (t : Fin n) :
        pathExpect P π (fun w : OMA.S_arxiv_2609_27836.Path m (2 * n) =>
          if hitAt v w t then (1 : ℝ) else 0) = μ t := by
      have h := expect_first_hit hP v t (fun _ => 1)
      change _ = μ t * pathExpect (n := n) P πv (fun _ => 1) at h
      simpa only [hmass, mul_one] using h
    simpa only [hterm] using hh
  rw [expect_sum]
  simp_rw [expect_first_hit hP v]
  change ∑ t, μ t * pathExpect P πv F ≤ pathExpect P πv F
  rw [← Finset.sum_mul]
  have hpos : 0 ≤ pathExpect P πv F :=
    Finset.sum_nonneg fun z _ => mul_nonneg
      (mul_nonneg (by unfold πv; split <;> norm_num)
        (Finset.prod_nonneg fun _ _ => hP.2.2.1 _ _)) (hF z)
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hμ hpos

-- The two costs come from the stopped telescope and the rooted continuation
-- in Xiang and Zhang, Lemma 5.1. The telescope length is at most n.
private lemma first_anchor_bound {m n : ℕ} (hm : 2 ≤ m)
    {P : StateKernel m} {π : Fin m → ℝ} (hP : ReversibleKernel P π)
    (f : Counts m → ℝ) (v : Fin m) (hv : 1 ≤ 2 * (m : ℝ) * π v) (c : ℝ) :
    pathExpect P π (fun w : OMA.S_arxiv_2609_27836.Path m (2 * n) =>
      if hasAnchor v w then (slide f w 0 - c) ^ 2 else 0) ≤
      4 * (n : ℝ) * (3 * (m : ℝ) / baseGap P π) * windowEnergy n P π f +
        2 * pathExpect P (fun x => if x = v then 1 else 0)
          (fun z : OMA.S_arxiv_2609_27836.Path m n => (windowStart f z - c) ^ 2) := by
  let A (w : OMA.S_arxiv_2609_27836.Path m (2 * n)) :=
    ∑ s : Fin n, if prefixAvoid v (s.val + 1) w
      then (slide f w (s.val + 1) - slide f w s.val) ^ 2 else 0
  let R (w : OMA.S_arxiv_2609_27836.Path m (2 * n)) :=
    ∑ t : Fin n, if hitAt v w t then (slide f w t.val - c) ^ 2 else 0
  have hp (w : OMA.S_arxiv_2609_27836.Path m (2 * n)) :
      (if hasAnchor v w then (slide f w 0 - c) ^ 2 else 0) ≤
        2 * ((n : ℝ) * A w) + 2 * R w := by
    have ha (s : Fin n) : 0 ≤ if prefixAvoid v (s.val + 1) w then
        (slide f w (s.val + 1) - slide f w s.val) ^ 2 else 0 := by split <;> positivity
    have hr (t : Fin n) : 0 ≤ if hitAt v w t then (slide f w t.val - c) ^ 2 else 0 := by
      split <;> positivity
    by_cases hw : hasAnchor v w
    · obtain ⟨t, ht⟩ := hitAt_exists hw
      have htA : (slide f w 0 - slide f w t.val) ^ 2 ≤ (n : ℝ) * A w :=
        stopped_telescope f v w ht
      have htR : (slide f w t.val - c) ^ 2 ≤ R w := by
        simpa [ht, R] using (Finset.single_le_sum (fun i _ => hr i) (Finset.mem_univ t))
      rw [if_pos hw]
      nlinarith only [htA, htR, sq_nonneg (slide f w 0 - 2 * slide f w t.val + c)]
    · rw [if_neg hw]
      have hA : 0 ≤ A w := Finset.sum_nonneg fun s _ => ha s
      have hR : 0 ≤ R w := Finset.sum_nonneg fun t _ => hr t
      positivity
  have hA := expected_stopped_energy (n := n) hm hP f v hv
  change pathExpect P π A ≤ _ at hA
  have hR := expected_first_hit hP v
    (fun z : OMA.S_arxiv_2609_27836.Path m n => (windowStart f z - c) ^ 2) (fun _ => sq_nonneg _)
  have heq : ∀ (w : OMA.S_arxiv_2609_27836.Path m (2 * n)) (t : Fin n),
      slide f w t.val = windowStart f (segment w t.val (by omega : t.val + n ≤ 2 * n)) :=
    fun w t => dif_pos (show t.val + n ≤ 2 * n by omega)
  simp_rw [← heq] at hR
  change pathExpect P π R ≤ _ at hR
  have h := expect_mono hP _ _ hp
  rw [expect_add, expect_scale, expect_scale, expect_scale] at h
  refine h.trans ?_
  have hA' := mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg n)
  nlinarith only [hA', hR]

end FirstAnchorProof

open FirstAnchorProof in
open scoped Classical in
theorem OMA.solution : OMA.R_arxiv_2609_27836_R1_H1_R1_H1_R1.H3 := by
  intro m n P π hm _ hP f v hv
  let πv : Fin m → ℝ := fun x => if x = v then 1 else 0
  let c := pathExpect P πv (windowStart (n := n) f)
  let B := 3 * (m : ℝ) / baseGap P π
  let F (z : OMA.S_arxiv_2609_27836.Path m n) :=
    if occupation (fun i : Fin n => z i.castSucc) v ≠ 0 then (windowStart f z - c) ^ 2 else 0
  change (∑ z : OMA.S_arxiv_2609_27836.Path m n,
    if occupation (fun i : Fin n => z i.castSucc) v = 0 then 0
    else pathWeight P π z * (windowStart f z - c) ^ 2) ≤
    4 * ((n : ℝ) * B + B ^ 2) * windowEnergy n P π f +
      2 * pathExpect P πv (fun z : OMA.S_arxiv_2609_27836.Path m n => (windowStart f z - c) ^ 2)
  have hshort : (∑ z : OMA.S_arxiv_2609_27836.Path m n,
      if occupation (fun i : Fin n => z i.castSucc) v = 0 then 0
      else pathWeight P π z * (windowStart f z - c) ^ 2) = pathExpect P π F := by
    apply Finset.sum_congr rfl
    intro z _
    by_cases hz : occupation (fun i : Fin n => z i.castSucc) v = 0 <;> simp [F, hz]
  rw [hshort, ← expect_segment_zero (L := 2 * n) P π hP.2.2.2.1 (by omega) F]
  have hL (w : OMA.S_arxiv_2609_27836.Path m (2 * n)) :
      F (segment w 0 (by omega)) = if hasAnchor v w then (slide f w 0 - c) ^ 2 else 0 := by
    rw [slide, dif_pos (show 0 + n ≤ 2 * n by omega)]
    by_cases hz : occupation (fun i : Fin n =>
        (segment w 0 (by omega : 0 + n ≤ 2 * n)) i.castSucc) v = 0 <;>
      simp [F, hasAnchor, hz]
  simp_rw [hL]
  have hE : 0 ≤ windowEnergy n P π f := by
    exact div_nonneg
      (expect_nonneg hP (fun w => (windowStart f w - windowNext f w) ^ 2) (fun _ => sq_nonneg _))
      (by norm_num)
  exact (first_anchor_bound hm hP f v hv c).trans (by
    change 4 * (n : ℝ) * B * windowEnergy n P π f +
      2 * pathExpect P πv _ ≤ _
    nlinarith only [mul_nonneg (sq_nonneg B) hE])
