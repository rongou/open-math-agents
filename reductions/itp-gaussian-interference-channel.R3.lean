import OMAStatements.S_itp_gaussian_interference_channel

-- Credit: @Ethant35
namespace OMA.R_itp_gaussian_interference_channel_R3
open MeasureTheory ProbabilityTheory OMA.S_itp_gaussian_interference_channel
open scoped ENNReal Classical

/-!
# Gaussian interference via finite integer codebooks

This reduction operates on the channel codes. For block length n it
suffices to consider integer arrays in the grid of spacing 1 / √(n+1).
The power constraints leave a finite search space (finite_grid). The
objective is the sum of two integrals of finite pointwise minima. The
decoder functions and the joint noise integral have both disappeared.

At each output one minimizes the density of all pairs with the wrong
label, summing over the interfering message before choosing a label.
A measurable choice achieves this minimum. The resulting sum of two
errors is within a factor of two of the best joint error (block).

Nearest grid points toward zero have no more power. Each received
center moves a bounded Euclidean distance, independently of the block
length. The Gaussian identity in shift_point bounds the new density by
a multiple of the old one plus a small multiple of a reflected translate.
This estimate is uniform over codebooks, not a fixed-length continuity
argument. The equivalence grid_iff holds at each rate before closure.

H1 asks for small values of the finite optimization near each proposed
rate. H2 asks for a positive obstruction along arbitrarily large lengths
outside the closed proposed region. Both rate comparisons remain open.
-/

/-- Direct part. Approximate every Gaussian HK rate by rates with
arbitrarily small grid objective at every sufficiently large length. -/
def H1 : Prop :=
  ∀ a b P Q : ℝ, 0 ≤ a → 0 ≤ b → 0 < P → 0 < Q →
  ∀ p : ℝ × ℝ, InGaussianHKRegion a b P Q p.1 p.2 →
  p ∈ closure {q : ℝ × ℝ | let r := q.1; let t := q.2
    0 ≤ r ∧ 0 ≤ t ∧ ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, ∀ n ≥ m,
    let M := Nat.max 1 ⌊(2:ℝ) ^ ((n:ℝ)*r)⌋₊
    let N := Nat.max 1 ⌊(2:ℝ) ^ ((n:ℝ)*t)⌋₊
    let s := Real.sqrt ((n:ℝ)+1)
    let f := fun z : Fin n → ℝ => ENNReal.ofReal (∏ l, gaussianPdf1D 1 (z l))
    let E := fun (X : Fin M → Fin n → ℝ) (Y : Fin N → Fin n → ℝ) =>
      let A := fun i j l => X i l + a * Y j l
      let B := fun i j l => b * X i l + Y j l
      (1 / ((M*N : ℕ) : ℝ)) * (
        (∫⁻ y, ⨅ k : Fin M, ∑ i, ∑ j, if k ≠ i then f (y - A i j) else 0).toReal +
        (∫⁻ y, ⨅ k : Fin N, ∑ i, ∑ j, if k ≠ j then f (y - B i j) else 0).toReal)
    ∃ (u : Fin M → Fin n → ℤ) (v : Fin N → Fin n → ℤ),
      let X := fun i l => (u i l:ℝ) / s
      let Y := fun j l => (v j l:ℝ) / s
      (∀ i, ∑ l, (X i l)^2 ≤ n * P) ∧ (∀ j, ∑ l, (Y j l)^2 ≤ n * Q) ∧
      E X Y ≤ ε}

/-- Converse. For any fixed nonnegative pair outside the closed region,
there is a uniform positive lower bound on arbitrarily large blocks. -/
def H2 : Prop :=
  ∀ a b P Q : ℝ, 0 ≤ a → 0 ≤ b → 0 < P → 0 < Q →
  ∀ r t : ℝ, 0 ≤ r → 0 ≤ t →
  (r,t) ∉ closure {p : ℝ × ℝ | InGaussianHKRegion a b P Q p.1 p.2} →
  ∃ ε : ℝ, 0 < ε ∧ ∀ m : ℕ, ∃ n ≥ m,
    let M := Nat.max 1 ⌊(2:ℝ) ^ ((n:ℝ)*r)⌋₊
    let N := Nat.max 1 ⌊(2:ℝ) ^ ((n:ℝ)*t)⌋₊
    let s := Real.sqrt ((n:ℝ)+1)
    let f := fun z : Fin n → ℝ => ENNReal.ofReal (∏ l, gaussianPdf1D 1 (z l))
    let E := fun (X : Fin M → Fin n → ℝ) (Y : Fin N → Fin n → ℝ) =>
      let A := fun i j l => X i l + a * Y j l
      let B := fun i j l => b * X i l + Y j l
      (1 / ((M*N : ℕ) : ℝ)) * (
        (∫⁻ y, ⨅ k : Fin M, ∑ i, ∑ j, if k ≠ i then f (y - A i j) else 0).toReal +
        (∫⁻ y, ⨅ k : Fin N, ∑ i, ∑ j, if k ≠ j then f (y - B i j) else 0).toReal)
    ∀ (u : Fin M → Fin n → ℤ) (v : Fin N → Fin n → ℤ),
      let X := fun i l => (u i l:ℝ) / s
      let Y := fun j l => (v j l:ℝ) / s
      (∀ i, ∑ l, (X i l)^2 ≤ n * P) → (∀ j, ∑ l, (Y j l)^2 ≤ n * Q) →
      ε < E X Y

/-- A finite family of measurable risks has a measurable minimizer.
A newly considered candidate wins ties. -/
lemma finite_rule {X I : Type} [MeasurableSpace X] [MeasurableSpace I]
    [Fintype I] [Nonempty I] (r : I → X → ℝ≥0∞) (h : ∀ i, Measurable (r i)) :
    ∃ d : X → I, Measurable d ∧ ∀ x, r (d x) x = ⨅ i, r i x := by
  have aux (s : Finset I) : ∃ d : X → I,
      Measurable d ∧ Measurable (fun x => r (d x) x) ∧ ∀ x i, i ∈ s → r (d x) x ≤ r i x := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨i⟩ := ‹Nonempty I›
      exact ⟨fun _ => i, measurable_const, h i, by simp⟩
    | @insert i s _ ih =>
      obtain ⟨d,hd,hr,hmin⟩ := ih
      have hm := measurableSet_le (h i) hr
      refine ⟨fun x => if r i x ≤ r (d x) x then i else d x,
        Measurable.ite hm measurable_const hd, ?_, ?_⟩
      · have ht : Measurable (fun x => if r i x ≤ r (d x) x then r i x else r (d x) x) :=
          Measurable.ite hm (h i) hr
        convert ht using 1
        ext x
        dsimp only
        split <;> rfl
      · intro x j hj
        dsimp only
        rcases Finset.mem_insert.mp hj with rfl|hs
        · split <;> first | exact le_rfl | exact le_of_not_ge (by assumption)
        · split
          · exact le_trans (by assumption) (hmin x j hs)
          · exact hmin x j hs
  obtain ⟨d,hd,_,hh⟩ := aux Finset.univ
  exact ⟨d,hd,fun x => le_antisymm (le_iInf (fun i => hh x i (Finset.mem_univ _)))
    (iInf_le _ (d x))⟩

lemma density (n : ℕ) :
    let f := fun z : Fin n → ℝ => ∏ i, gaussianPdf1D 1 (z i)
    (∀ z, 0 ≤ f z) ∧ Measurable (fun z => ENNReal.ofReal (f z)) ∧
      (∫⁻ z, ENNReal.ofReal (f z)) = 1 := by
  have heq : gaussianPdf1D 1 = gaussianPDFReal 0 1 := by
    ext x
    simp [gaussianPdf1D, gaussianPDFReal]
  rw [heq]
  intro f
  have hp : ∀ z, 0 ≤ f z :=
    fun z => Finset.prod_nonneg (fun i _ => gaussianPDFReal_nonneg _ _ _)
  have hi : Integrable f := Integrable.fintype_prod
    (f := fun _ : Fin n => gaussianPDFReal 0 1) (μ := fun _ => volume)
    (fun _ => integrable_gaussianPDFReal _ _)
  refine ⟨hp, ?_, ?_⟩
  · apply Measurable.ennreal_ofReal
    unfold f
    fun_prop
  · rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hp)]
    unfold f
    rw [integral_fintype_prod_volume_eq_prod (fun _ : Fin n => gaussianPDFReal 0 1)]
    simp [integral_gaussianPDFReal_eq_one 0 one_ne_zero]

/-- The union of the two receiver errors lies between either marginal
and their sum. All integrals are finite before passing to real values. -/
lemma pair_risk {X : Type} [MeasureSpace X]
    (f : X → ℝ≥0∞) (hf : Measurable f) (hf1 : (∫⁻ x, f x) = 1)
    (p q : X → Prop) [DecidablePred p] [DecidablePred q]
    (hp : MeasurableSet {x | p x}) (hq : MeasurableSet {x | q x}) :
    let a := (∫⁻ x, if p x then f x else 0).toReal
    let b := (∫⁻ y, if q y then f y else 0).toReal
    let j := (∫⁻ x, ∫⁻ y, if p x ∨ q y then f x * f y else 0).toReal
    j ≤ a+b ∧ a + b ≤ 2*j := by
  let u := fun x => if p x then f x else 0
  let v := fun y => if q y then f y else 0
  let J := fun x y => if p x ∨ q y then f x * f y else 0
  have hu : Measurable u := Measurable.ite hp hf measurable_const
  have hv : Measurable v := Measurable.ite hq hf measurable_const
  have eu (x) : (∫⁻ y, u x * f y) = u x := by
    rw [lintegral_const_mul _ hf, hf1, mul_one]
  have ev (x) : (∫⁻ y, f x * v y) = f x * ∫⁻ y, v y := lintegral_const_mul _ hv
  have el : (∫⁻ x, f x * ∫⁻ y, v y) = ∫⁻ y, v y := by
    rw [lintegral_mul_const _ hf, hf1, one_mul]
  have lu : (∫⁻ x, u x) ≤ ∫⁻ x, ∫⁻ y, J x y := by
    apply lintegral_mono
    intro x
    rw [← eu x]
    apply lintegral_mono
    intro y
    by_cases h : p x <;> simp [u,J,h]
  have lv : (∫⁻ y, v y) ≤ ∫⁻ x, ∫⁻ y, J x y := by
    rw [← el]
    apply lintegral_mono
    intro x
    dsimp only
    rw [← ev x]
    apply lintegral_mono
    intro y
    by_cases h : q y <;> simp [v,J,h]
  have hi : (∫⁻ x, ∫⁻ y, J x y) ≤ (∫⁻ x, u x) + ∫⁻ y, v y := by
    rw [← el, ← lintegral_add_left hu]
    apply lintegral_mono
    intro x
    dsimp only
    rw [← eu x, ← ev x, ← lintegral_add_left (f := fun y => u x * f y) (measurable_const.mul hf) (fun y => f x * v y)]
    apply lintegral_mono
    intro y
    by_cases h : p x <;> by_cases k : q y <;> simp [u,v,J,h,k]
  have hj : (∫⁻ x, ∫⁻ y, J x y) ≠ ∞ := by
    apply ne_top_of_le_ne_top ENNReal.one_ne_top
    rw [← hf1]
    apply lintegral_mono
    intro x
    have hh : (∫⁻ y, f x * f y) = f x := by
      rw [lintegral_const_mul _ hf, hf1, mul_one]
    rw [← hh]
    apply lintegral_mono
    intro y
    unfold J
    split <;> simp
  have au := ne_top_of_le_ne_top hj lu
  have av := ne_top_of_le_ne_top hj lv
  have hsum := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨au,av⟩) hi
  rw [ENNReal.toReal_add au av] at hsum
  refine ⟨hsum,?_⟩
  rw [two_mul]
  exact add_le_add (ENNReal.toReal_mono hj lu) (ENNReal.toReal_mono hj lv)

/-- For any assignment of noiseless outputs to message pairs, estimate a
label carried by each pair. At every observation minimize the sum of the
densities associated with wrong labels. -/
lemma marginal {n M N K : ℕ} [NeZero K]
    (f : (Fin n → ℝ) → ℝ≥0∞) (hf : Measurable f) (hf1 : (∫⁻ x, f x) = 1)
    (A : Fin M → Fin N → Fin n → ℝ) (t : Fin M → Fin N → Fin K) :
    let ideal := (∫⁻ y, ⨅ k : Fin K, ∑ i, ∑ j,
      if k ≠ t i j then f (y - A i j) else 0).toReal
    let cost := fun d : (Fin n → ℝ) → Fin K => ∑ i, ∑ j,
      (∫⁻ z, if d (A i j + z) ≠ t i j then f z else 0).toReal
    (∀ d, Measurable d → ideal ≤ cost d) ∧ ∃ d, Measurable d ∧ cost d = ideal := by
  intro ideal cost
  let r := fun (k : Fin K) (y : Fin n → ℝ) => ∑ i, ∑ j,
    if k ≠ t i j then f (y - A i j) else 0
  have hr (k) : Measurable (r k) := by
    apply Finset.measurable_fun_sum
    intro i _
    apply Finset.measurable_fun_sum
    intro j _
    by_cases h : k ≠ t i j
    · simp only [if_pos h]
      exact hf.comp (measurable_id.sub measurable_const)
    · simp only [if_neg h]
      exact measurable_const
  have calc_cost (d : (Fin n → ℝ) → Fin K) (hd : Measurable d) :
      (∫⁻ y, r (d y) y) ≠ ∞ ∧ (∫⁻ y, r (d y) y).toReal = cost d := by
    let e := fun i j y => if d y ≠ t i j then f (y - A i j) else 0
    have he (i j) : Measurable (e i j) :=
      Measurable.ite (hd (measurableSet_singleton (t i j))).compl
        (hf.comp (measurable_id.sub measurable_const)) measurable_const
    have shift (i j) : (∫⁻ y, e i j y) =
        ∫⁻ z, if d (A i j + z) ≠ t i j then f z else 0 := by
      rw [← lintegral_add_left_eq_self (e i j) (A i j)]
      simp only [e,add_sub_cancel_left]
    have finite (i j) : (∫⁻ y, e i j y) ≠ ∞ := by
      rw [shift]
      apply ne_top_of_le_ne_top ENNReal.one_ne_top
      rw [← hf1]
      apply lintegral_mono
      intro x
      dsimp only
      split <;> simp
    have decomp : (∫⁻ y, r (d y) y) = ∑ i, ∑ j, ∫⁻ y, e i j y := by
      change (∫⁻ y, ∑ i, ∑ j, e i j y) = _
      rw [lintegral_finsetSum _ (fun i _ =>
        Finset.measurable_fun_sum _ (fun j _ => he i j))]
      exact Finset.sum_congr rfl (fun i _ => lintegral_finsetSum _ (fun j _ => he i j))
    have fi (i) : (∑ j, ∫⁻ y, e i j y) ≠ ∞ :=
      ENNReal.sum_ne_top.mpr (fun j _ => finite i j)
    rw [decomp, ENNReal.toReal_sum (fun i _ => fi i)]
    refine ⟨ENNReal.sum_ne_top.mpr (fun i _ => fi i),?_⟩
    apply Finset.sum_congr rfl
    intro i _
    rw [ENNReal.toReal_sum (fun j _ => finite i j)]
    exact Finset.sum_congr rfl (fun j _ => congrArg ENNReal.toReal (shift i j))
  constructor
  · intro d hd
    obtain ⟨hne,hcost⟩ := calc_cost d hd
    rw [← hcost]
    apply ENNReal.toReal_mono hne
    exact lintegral_mono (fun y => iInf_le (fun k => r k y) (d y))
  · obtain ⟨d,hd,hdmin⟩ := finite_rule r hr
    refine ⟨d,hd,?_⟩
    rw [← (calc_cost d hd).2]
    exact congrArg ENNReal.toReal (lintegral_congr (fun y => hdmin y))

/-- No asymptotics in this step. The sum of the two integrated minima
is at most twice the joint error of any two measurable decoders, and
some pair has joint error at most this sum. The messages are counted
with unit weight on both sides. -/
lemma block {n M N : ℕ} [NeZero M] [NeZero N]
    (A B : Fin M → Fin N → Fin n → ℝ) :
    let g := fun z : Fin n → ℝ => ∏ l, gaussianPdf1D 1 (z l)
    let f := fun z => ENNReal.ofReal (g z)
    let D := (∫⁻ y, ⨅ k : Fin M, ∑ i, ∑ j, if k ≠ i then f (y - A i j) else 0).toReal +
      (∫⁻ y, ⨅ k : Fin N, ∑ i, ∑ j, if k ≠ j then f (y - B i j) else 0).toReal
    let J := fun (d : (Fin n → ℝ) → Fin M) (e : (Fin n → ℝ) → Fin N) =>
      ∑ i, ∑ j, (∫⁻ x, ∫⁻ y, if d (A i j + x) ≠ i ∨ e (B i j + y) ≠ j then
        ENNReal.ofReal (g x * g y) else 0).toReal
    (∀ d e, Measurable d → Measurable e → D ≤ 2 * J d e) ∧
    ∃ d e, Measurable d ∧ Measurable e ∧ J d e ≤ D := by
  intro g f D J
  obtain ⟨hg,hf,hf1⟩ := density n
  let L := fun (d : (Fin n → ℝ) → Fin M) i j =>
    (∫⁻ z, if d (A i j + z) ≠ i then f z else 0).toReal
  let R := fun (e : (Fin n → ℝ) → Fin N) i j =>
    (∫⁻ z, if e (B i j + z) ≠ j then f z else 0).toReal
  let U := fun (d : (Fin n → ℝ) → Fin M) (e : (Fin n → ℝ) → Fin N) i j =>
    (∫⁻ x, ∫⁻ y, if d (A i j + x) ≠ i ∨ e (B i j + y) ≠ j then
      ENNReal.ofReal (g x * g y) else 0).toReal
  have bound (d : (Fin n → ℝ) → Fin M) (e : (Fin n → ℝ) → Fin N)
      (hd : Measurable d) (he : Measurable e) (i : Fin M) (j : Fin N) :
      U d e i j ≤ L d i j + R e i j ∧ L d i j + R e i j ≤ 2 * U d e i j := by
    have h1 : Measurable (fun x => d (A i j + x)) :=
      hd.comp (measurable_const.add measurable_id)
    have h2 : Measurable (fun x => e (B i j + x)) :=
      he.comp (measurable_const.add measurable_id)
    have eq (x y) : ENNReal.ofReal (g x * g y) = f x * f y := ENNReal.ofReal_mul (hg x)
    unfold U
    simp_rw [eq]
    exact pair_risk f hf hf1 (fun x => d (A i j + x) ≠ i) (fun y => e (B i j + y) ≠ j)
      (h1 (measurableSet_singleton i)).compl (h2 (measurableSet_singleton j)).compl
  obtain ⟨hle,d,hd,hdeq⟩ := marginal f hf hf1 A (fun i _ => i)
  obtain ⟨hre,e,he,heeq⟩ := marginal f hf hf1 B (fun _ j => j)
  constructor
  · intro u v hu hv
    refine (add_le_add (hle u hu) (hre v hv)).trans ?_
    change (∑ i, ∑ j, L u i j) + (∑ i, ∑ j, R v i j) ≤ 2 * ∑ i, ∑ j, U u v i j
    rw [← Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [← Finset.sum_add_distrib,Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => (bound u v hu hv i j).2
  · refine ⟨d,e,hd,he,?_⟩
    unfold D
    rw [← hdeq, ← heeq]
    change (∑ i, ∑ j, U d e i j) ≤ (∑ i, ∑ j, L d i j) + (∑ i, ∑ j, R e i j)
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => (bound d e hd he i j).1

lemma round_in (x s : ℝ) (hs : 0 < s) :
    ∃ k : ℤ, ((k:ℝ)/s)^2 ≤ x^2 ∧ |(k:ℝ)/s - x| ≤ 1/s := by
  have h1 : 0 < 1/s := by positivity
  rcases le_total 0 x with h|h
  · let k := ⌊x*s⌋
    have lo : (0:ℝ) ≤ k := by exact_mod_cast Int.floor_nonneg.mpr (mul_nonneg h hs.le)
    have l := div_nonneg lo hs.le
    have u : (k:ℝ)/s ≤ x := (div_le_iff₀ hs).mpr (Int.floor_le _)
    refine ⟨k,sq_le_sq' (by linarith) u,abs_le.mpr ⟨?_,by linarith⟩⟩
    have hh : x ≤ ((k:ℝ)+1)/s := (le_div_iff₀ hs).mpr (Int.lt_floor_add_one _).le
    rw [add_div] at hh
    linarith
  · let k := ⌈x*s⌉
    have hi : (k:ℝ) ≤ 0 := by exact_mod_cast Int.ceil_nonpos.mpr (mul_nonpos_of_nonpos_of_nonneg h hs.le)
    have u := div_nonpos_of_nonpos_of_nonneg hi hs.le
    have l : x ≤ (k:ℝ)/s := (le_div_iff₀ hs).mpr (Int.le_ceil _)
    refine ⟨k,sq_le_sq.mpr ?_,abs_le.mpr ⟨by linarith,?_⟩⟩
    · rwa [abs_of_nonpos u,abs_of_nonpos h,neg_le_neg_iff]
    · have hh : ((k:ℝ)-1)/s ≤ x := (div_le_iff₀ hs).mpr (by
        have hh : (k:ℝ) < x*s+1 := Int.ceil_lt_add_one _
        linarith)
      rw [sub_div] at hh
      linarith

/-- At fixed length and power the integer arrays form a finite set. -/
lemma finite_grid (n M : ℕ) (P : ℝ) :
    {u : Fin M → Fin n → ℤ | ∀ i, (∑ l, ((u i l:ℝ) / Real.sqrt ((n:ℝ)+1))^2) ≤ n * P}.Finite := by
  let s := Real.sqrt ((n:ℝ)+1)
  have hs : 0 < s := by unfold s; positivity
  let K := ⌈Real.sqrt (n * P) * s⌉
  have hK : Real.sqrt (n * P) * s ≤ (K:ℝ) := Int.le_ceil _
  refine (Set.Finite.pi' (fun _ : Fin M =>
    Set.Finite.pi' (fun _ : Fin n => Set.finite_Icc (-K) K))).subset ?_
  intro u hu i l
  have h : ((u i l:ℝ)/s)^2 ≤ n * P :=
    (Finset.single_le_sum (f := fun j => ((u i j:ℝ)/s)^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ l)).trans (hu i)
  have h₁ : |(u i l:ℝ) / s| ≤ Real.sqrt (n * P) :=
    (Real.le_sqrt (abs_nonneg _) ((sq_nonneg _).trans h)).mpr (by rwa [sq_abs])
  rw [abs_div,abs_of_pos hs] at h₁
  have hb := abs_le.mp (((div_le_iff₀ hs).mp h₁).trans hK)
  exact ⟨by exact_mod_cast hb.1, by exact_mod_cast hb.2⟩

lemma scalar_identity (x u v : ℝ) :
    gaussianPdf1D 1 (x-v) ^ 2 =
      Real.exp ((v-u)^2) * gaussianPdf1D 1 (x-u) * gaussianPdf1D 1 (x-(v+v-u)) := by
  unfold gaussianPdf1D
  rw [mul_pow, sq (Real.exp _), ← Real.exp_add]
  have he : -((x-v)^2) / (2*1) + -((x-v)^2) / (2*1) =
      (v-u)^2 + (-((x-u)^2)/(2*1)) + (-((x-(v+v-u))^2)/(2*1)) := by ring
  rw [he,Real.exp_add,Real.exp_add]
  ring

/-- Shifting a product Gaussian by a vector of bounded squared norm has
a dimension-independent error estimate. The reflected translate absorbs
a small additive loss, with no exceptional set in output space. -/
lemma shift_point {n : ℕ} (x u v : Fin n → ℝ) (D δ : ℝ)
    (hd : ∑ i, (v i-u i)^2 ≤ D) (hδ : 0 < δ) :
    let g := fun z : Fin n → ℝ => ∏ l, gaussianPdf1D 1 (z l)
    g (x-v) ≤ Real.exp D / δ * g (x-u) + δ * g (x-(v+v-u)) := by
  intro g
  have hp : ∀ z, 0 ≤ g z := fun z => Finset.prod_nonneg fun _ _ => by
    unfold gaussianPdf1D; positivity
  have hsq : g (x-v)^2 = Real.exp (∑ i, (v i-u i)^2) * g (x-u) * g (x-(v+v-u)) := by
    unfold g
    rw [← Finset.prod_pow, Real.exp_sum, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => scalar_identity _ _ _
  have hub : g (x-v)^2 ≤ (Real.exp D / δ * g (x-u)) * (δ * g (x-(v+v-u))) := by
    rw [hsq]
    calc
      _ ≤ Real.exp D * g (x-u) * g (x-(v+v-u)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hd) (hp _)) (hp _)
      _ = _ := by field_simp
  have hn := mul_nonneg (div_nonneg (Real.exp_pos D).le hδ.le) (hp (x-u))
  have hm := mul_nonneg hδ.le (hp (x-(v+v-u)))
  by_contra! h
  rw [sq] at hub
  exact (not_lt_of_ge hub) (mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
    (by linarith) (by linarith) hm (by linarith))

lemma shift_event {n : ℕ} (u v : Fin n → ℝ) (D δ : ℝ)
    (hd : ∑ i, (v i-u i)^2 ≤ D) (hδ : 0 < δ)
    (p : (Fin n → ℝ) → Prop) [DecidablePred p] (hp : MeasurableSet {x | p x}) :
    let f := fun z : Fin n → ℝ => ENNReal.ofReal (∏ i, gaussianPdf1D 1 (z i))
    (∫⁻ z, if p (v + z) then f z else 0).toReal ≤
      Real.exp D / δ * (∫⁻ z, if p (u + z) then f z else 0).toReal + δ := by
  intro f
  obtain ⟨hg,hf,hf1⟩ := density n
  let C := Real.exp D / δ
  have hc : 0 < C := by unfold C; positivity
  let r := fun (w x : Fin n → ℝ) => if p x then f (x-w) else 0
  have hr (w) : Measurable (r w) :=
    Measurable.ite hp (hf.comp (measurable_id.sub measurable_const)) measurable_const
  have eq (w) : (∫⁻ x, r w x) = ∫⁻ z, if p (w + z) then f z else 0 := by
    rw [← lintegral_add_left_eq_self (r w) w]
    simp only [r,add_sub_cancel_left]
  have hn : (∫⁻ x, r u x) ≠ ∞ := by
    rw [eq]
    apply ne_top_of_le_ne_top ENNReal.one_ne_top
    change (∫⁻ z, if p (u + z) then f z else 0) ≤ 1
    rw [← hf1]
    apply lintegral_mono
    intro z
    dsimp only
    split <;> simp [f]
  have hpt (x) : r v x ≤ ENNReal.ofReal C * r u x +
      ENNReal.ofReal δ * f (x-(v+v-u)) := by
    by_cases h : p x
    · simp only [r,if_pos h]
      have hh := ENNReal.ofReal_le_ofReal (shift_point x u v D δ hd hδ)
      rw [ENNReal.ofReal_add (mul_nonneg hc.le (hg _)) (mul_nonneg hδ.le (hg _)),
        ENNReal.ofReal_mul hc.le, ENNReal.ofReal_mul hδ.le] at hh
      exact hh
    · simp [r,h]
  have hi : (∫⁻ x, r v x) ≤ ENNReal.ofReal C * (∫⁻ x, r u x) + ENNReal.ofReal δ := by
    have hm : Measurable (fun x => f (x-(v+v-u))) :=
      hf.comp (measurable_id.sub measurable_const)
    refine (lintegral_mono (μ := volume) hpt).trans_eq ?_
    rw [lintegral_add_left (f := fun x => ENNReal.ofReal C * r u x)
      (measurable_const.mul (hr u)),lintegral_const_mul _ (hr u),lintegral_const_mul _ hm,
      lintegral_sub_right_eq_self f,hf1,mul_one]
  have hm := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r:=C)) hn
  have hh := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨hm,ENNReal.ofReal_ne_top⟩) hi
  rw [ENNReal.toReal_add hm ENNReal.ofReal_ne_top,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hc.le,ENNReal.toReal_ofReal hδ.le,eq u,eq v] at hh
  exact hh

lemma mix_bound {n : ℕ} (x y u v : Fin n → ℝ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : ∀ l, |u l - x l| ≤ 1 / Real.sqrt ((n:ℝ)+1))
    (hv : ∀ l, |v l - y l| ≤ 1 / Real.sqrt ((n:ℝ)+1)) :
    (∑ l, (u l + a * v l - (x l + a * y l))^2) ≤ (1+a+b)^2 := by
  let s := Real.sqrt ((n:ℝ)+1)
  have hs : 0 < s := by unfold s; positivity
  calc
    _ ≤ ∑ _ : Fin n, ((1+a+b)/s)^2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [sq_le_sq, abs_of_pos (by positivity : 0 < (1+a+b)/s)]
      rw [show u i + a*v i - (x i+a*y i) = u i-x i + a*(v i-y i) by ring]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_of_nonneg ha]
      refine (add_le_add (hu i) (mul_le_mul_of_nonneg_left (hv i) ha)).trans ?_
      change 1/s + a * (1/s) ≤ _
      rw [← mul_div_assoc,mul_one,← add_div]
      apply div_le_div_of_nonneg_right _ hs.le
      linarith
    _ = (n:ℝ) * ((1+a+b)^2/((n:ℝ)+1)) := by
      rw [div_pow,show s^2 = (n:ℝ)+1 from Real.sq_sqrt (by positivity)]
      simp
    _ ≤ (1+a+b)^2 := by
      rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (1+a+b)]
/-- Moving every center by a bounded Euclidean distance preserves
vanishing average Bayes error, uniformly in the two message counts. -/
lemma move_centers {n M N K : ℕ} [NeZero K]
    (A B : Fin M → Fin N → Fin n → ℝ) (t : Fin M → Fin N → Fin K)
    (D δ : ℝ) (hδ : 0 < δ)
    (hd : ∀ i j, ∑ l, (B i j l - A i j l)^2 ≤ D) :
    let f := fun z : Fin n → ℝ => ENNReal.ofReal (∏ l, gaussianPdf1D 1 (z l))
    let risk := fun X : Fin M → Fin N → Fin n → ℝ =>
      (∫⁻ y, ⨅ k : Fin K, ∑ i, ∑ j, if k ≠ t i j then f (y - X i j) else 0).toReal
    risk B ≤ Real.exp D / δ * risk A + ((M*N : ℕ) : ℝ) * δ := by
  intro f risk
  obtain ⟨_,hf,hf1⟩ := density n
  obtain ⟨d,hdm,heq⟩ := (marginal f hf hf1 A t).2
  let r := fun (X : Fin M → Fin N → Fin n → ℝ) i j =>
    (∫⁻ z, if d (X i j + z) ≠ t i j then f z else 0).toReal
  have hh (i j) : r B i j ≤ Real.exp D / δ * r A i j + δ :=
    shift_event (A i j) (B i j) D δ (hd i j) hδ (fun y => d y ≠ t i j)
      (hdm (measurableSet_singleton (t i j))).compl
  have he : (∑ i, ∑ j, r A i j) = risk A := heq
  calc
    risk B ≤ ∑ i, ∑ j, r B i j := (marginal f hf hf1 B t).1 d hdm
    _ ≤ ∑ i, ∑ j, (Real.exp D / δ * r A i j + δ) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hh i j
    _ = _ := by
      rw [← he]
      simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
        Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,mul_assoc]
      rw [mul_left_comm (N:ℝ)]


/-- Truncation toward zero preserves each codeword power constraint.
The expression compared is the sum of the marginal Bayes errors. -/
lemma quantize {n M N : ℕ} [NeZero M] [NeZero N]
    (a b P Q δ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hδ : 0 < δ)
    (x : Fin M → Fin n → ℝ) (y : Fin N → Fin n → ℝ)
    (hx : ∀ i, ∑ l, (x i l)^2 ≤ n * P) (hy : ∀ j, ∑ l, (y j l)^2 ≤ n * Q) :
    let s := Real.sqrt ((n:ℝ)+1)
    let f := fun z : Fin n → ℝ => ENNReal.ofReal (∏ l, gaussianPdf1D 1 (z l))
    let E := fun (X : Fin M → Fin n → ℝ) (Y : Fin N → Fin n → ℝ) =>
      let A := fun i j l => X i l + a * Y j l
      let B := fun i j l => b * X i l + Y j l
      (1 / ((M*N : ℕ) : ℝ)) * (
        (∫⁻ y, ⨅ k : Fin M, ∑ i, ∑ j, if k ≠ i then f (y - A i j) else 0).toReal +
        (∫⁻ y, ⨅ k : Fin N, ∑ i, ∑ j, if k ≠ j then f (y - B i j) else 0).toReal)
    ∃ (u : Fin M → Fin n → ℤ) (v : Fin N → Fin n → ℤ),
      let X := fun i l => (u i l:ℝ) / s
      let Y := fun j l => (v j l:ℝ) / s
      (∀ i, ∑ l, (X i l)^2 ≤ n * P) ∧ (∀ j, ∑ l, (Y j l)^2 ≤ n * Q) ∧
      E X Y ≤ Real.exp ((1+a+b)^2) / δ * E x y + 2*δ := by
  intro s f E
  have hs : 0 < s := by unfold s; positivity
  choose u hu hu' using fun i l => round_in (x i l) s hs
  choose v hv hv' using fun j l => round_in (y j l) s hs
  refine ⟨u,v,?_⟩
  intro X Y
  refine ⟨fun i => (Finset.sum_le_sum fun l _ => hu i l).trans (hx i),
    fun j => (Finset.sum_le_sum fun l _ => hv j l).trans (hy j),?_⟩
  let D := (1+a+b)^2
  let C := Real.exp D / δ
  let L := fun (w : Fin M → Fin n → ℝ) (z : Fin N → Fin n → ℝ) i j l => w i l + a * z j l
  let R := fun (w : Fin M → Fin n → ℝ) (z : Fin N → Fin n → ℝ) i j l => b * w i l + z j l
  have hL (i j) : ∑ l, (L X Y i j l - L x y i j l)^2 ≤ D :=
    mix_bound (x i) (y j) (X i) (Y j) a b ha hb (hu' i) (hv' j)
  have hR (i j) : ∑ l, (R X Y i j l - R x y i j l)^2 ≤ D := by
    have h := mix_bound (y j) (x i) (Y j) (X i) b a hb ha (hv' j) (hu' i)
    rw [show 1+b+a = 1+a+b by ring] at h
    unfold R
    simpa only [add_comm (b * _) _] using h
  have eL := move_centers (L x y) (L X Y) (fun i _ => i) D δ hδ hL
  have eR := move_centers (R x y) (R X Y) (fun _ j => j) D δ hδ hR
  have hmn : (0:ℝ) < ((M*N:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos (NeZero.pos M) (NeZero.pos N)
  have norm (l r l' r' : ℝ) (h : l' ≤ C*l + ((M*N:ℕ):ℝ)*δ)
      (k : r' ≤ C*r + ((M*N:ℕ):ℝ)*δ) :
      (1 / ((M*N:ℕ):ℝ)) * (l'+r') ≤ C * ((1 / ((M*N:ℕ):ℝ)) * (l+r)) + 2*δ := by
    refine (mul_le_mul_of_nonneg_left (add_le_add h k) (by positivity : 0 ≤ 1 / ((M*N:ℕ):ℝ))).trans_eq ?_
    field_simp
    ring
  exact norm _ _ _ _ eL eR


/-- Exact pointwise characterization of operational achievability, before
taking the closure. The encoder alphabet is fixed at every block length. -/
theorem grid_iff (a b P Q r t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    InGaussianICAchievable a b P Q r t ↔
    0 ≤ r ∧ 0 ≤ t ∧ ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, ∀ n ≥ m,
    let M := Nat.max 1 ⌊(2:ℝ) ^ ((n:ℝ)*r)⌋₊
    let N := Nat.max 1 ⌊(2:ℝ) ^ ((n:ℝ)*t)⌋₊
    let s := Real.sqrt ((n:ℝ)+1)
    let f := fun z : Fin n → ℝ => ENNReal.ofReal (∏ l, gaussianPdf1D 1 (z l))
    let E := fun (X : Fin M → Fin n → ℝ) (Y : Fin N → Fin n → ℝ) =>
      let A := fun i j l => X i l + a * Y j l
      let B := fun i j l => b * X i l + Y j l
      (1 / ((M*N : ℕ) : ℝ)) * (
        (∫⁻ y, ⨅ k : Fin M, ∑ i, ∑ j, if k ≠ i then f (y - A i j) else 0).toReal +
        (∫⁻ y, ⨅ k : Fin N, ∑ i, ∑ j, if k ≠ j then f (y - B i j) else 0).toReal)
    ∃ (u : Fin M → Fin n → ℤ) (v : Fin N → Fin n → ℤ),
      let X := fun i l => (u i l:ℝ) / s
      let Y := fun j l => (v j l:ℝ) / s
      (∀ i, ∑ l, (X i l)^2 ≤ n * P) ∧ (∀ j, ∑ l, (Y j l)^2 ≤ n * Q) ∧
      E X Y ≤ ε := by
  constructor
  · rintro ⟨hr,ht,h⟩
    refine ⟨hr,ht,?_⟩
    intro ε hε
    let δ := ε/4
    let C := Real.exp ((1+a+b)^2) / δ
    have hδ : 0 < δ := by unfold δ; positivity
    have hc : 0 < C := by unfold C; positivity
    let η := δ / C
    have hη : 0 < η := div_pos hδ hc
    obtain ⟨m,hm⟩ := h η hη
    refine ⟨m,?_⟩
    intro n hn M N s f E
    have : NeZero M := ⟨Nat.ne_of_gt (Nat.le_max_left 1 _)⟩
    have : NeZero N := ⟨Nat.ne_of_gt (Nat.le_max_left 1 _)⟩
    obtain ⟨x,y,d,e,hd,he,hx,hy,herr⟩ := hm n hn
    let A := fun (i : Fin M) (j : Fin N) l => x i l + a * y j l
    let B := fun (i : Fin M) (j : Fin N) l => b * x i l + y j l
    have old : E x y ≤ 2 * η := by
      refine (mul_le_mul_of_nonneg_left ((block A B).1 d e hd he)
        (by positivity : 0 ≤ 1 / ((M*N:ℕ):ℝ))).trans ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left herr (by norm_num)
    obtain ⟨u,v,hu,hv,hq⟩ := quantize (M:=M) (N:=N) a b P Q δ ha hb hδ x y hx hy
    refine ⟨u,v,hu,hv,hq.trans ?_⟩
    have heq : C * η = δ := mul_div_cancel₀ _ hc.ne'
    have hub := mul_le_mul_of_nonneg_left old hc.le
    change C * E x y + 2*δ ≤ ε
    have hh : 4*δ = ε := by unfold δ; ring
    linarith only [heq,hub,hh]
  · rintro ⟨hr,ht,h⟩
    refine ⟨hr,ht,?_⟩
    intro ε hε
    obtain ⟨m,hm⟩ := h ε hε
    refine ⟨m,?_⟩
    intro n hn M N
    have : NeZero M := ⟨Nat.ne_of_gt (Nat.le_max_left 1 _)⟩
    have : NeZero N := ⟨Nat.ne_of_gt (Nat.le_max_left 1 _)⟩
    obtain ⟨u,v,hx,hy,hcost⟩ := hm n hn
    let X := fun (i : Fin M) l => (u i l:ℝ) / Real.sqrt ((n:ℝ)+1)
    let Y := fun (j : Fin N) l => (v j l:ℝ) / Real.sqrt ((n:ℝ)+1)
    let A := fun i j l => X i l + a * Y j l
    let B := fun i j l => b * X i l + Y j l
    obtain ⟨d,e,hd,he,hj⟩ := (block A B).2
    exact ⟨X,Y,d,e,hd,he,hx,hy,(mul_le_mul_of_nonneg_left hj
      (by positivity : 0 ≤ 1 / ((M*N:ℕ):ℝ))).trans hcost⟩

theorem main : H1 → H2 → type_of% @OMA.S_itp_gaussian_interference_channel.main := by
  intro h₁ h₂ a b P Q ha hb hP hQ
  apply Set.Subset.antisymm
  · apply closure_minimal _ isClosed_closure
    rintro ⟨r,t⟩ hrt
    obtain ⟨hr,ht,h⟩ := (grid_iff a b P Q r t ha hb).mp hrt
    by_contra hbad
    obtain ⟨ε,hε,hm⟩ := h₂ a b P Q ha hb hP hQ r t hr ht hbad
    obtain ⟨m,hgood⟩ := h ε hε
    obtain ⟨n,hn,hno⟩ := hm m
    obtain ⟨u,v,hu,hv,he⟩ := hgood n hn
    exact (hno u v hu hv).not_ge he
  · apply closure_minimal _ isClosed_closure
    intro p hp
    refine closure_mono ?_ (h₁ a b P Q ha hb hP hQ p hp)
    intro q hq
    exact (grid_iff a b P Q q.1 q.2 ha hb).mpr hq

end OMA.R_itp_gaussian_interference_channel_R3
