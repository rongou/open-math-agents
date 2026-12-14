import OMAReductions.R_Erdos943_erdos_943_R1_H2_R2

/-! Square-summand representations in Erdős 943 are bounded by counting
factorizations of the natural number in the Gaussian integers. -/

open scoped BigOperators Classical

namespace Erdos943Squares

noncomputable section

local instance : StrongNormalizationMonoid GaussianInt :=
  UniqueFactorizationMonoid.strongNormalizationMonoid

private def absNorm : GaussianInt →* ℕ where
  toFun z := z.norm.natAbs
  map_one' := by simp
  map_mul' z w := by simp [Zsqrtd.norm_mul, Int.natAbs_mul]

private theorem absNorm_formula (z : GaussianInt) :
    (absNorm z : ℤ) = z.re^2+z.im^2 := by
  change (z.norm.natAbs : ℤ) = _
  rw [Int.natAbs_of_nonneg (GaussianInt.norm_nonneg z)]
  simp [Zsqrtd.norm, pow_two]

private theorem absNorm_nat (n : ℕ) : absNorm (n : GaussianInt) = n^2 := by
  change (Zsqrtd.norm (n : GaussianInt)).natAbs = _
  rw [Zsqrtd.norm_natCast, Int.natAbs_mul, pow_two]
  simp

private theorem absNorm_pos {z : GaussianInt} (hz : z ≠ 0) : 0 < absNorm z := by
  change 0 < z.norm.natAbs
  exact Int.natAbs_pos.mpr (mt GaussianInt.norm_eq_zero.mp hz)

private theorem absNorm_prime {z : GaussianInt} (hz : Prime z) : 2 ≤ absNorm z := by
  have hpos := absNorm_pos hz.ne_zero
  have hne : absNorm z ≠ 1 := fun h => hz.not_isUnit (Zsqrtd.norm_eq_one_iff.mp h)
  omega

private theorem square_sum_coords {a b : ℤ} (h : a^2+b^2=1) :
    (a=1 ∧ b=0) ∨ (a = -1 ∧ b=0) ∨ (a=0 ∧ b=1) ∨ (a=0 ∧ b = -1) := by
  have hab (x y : ℤ) (hxy : x^2+y^2=1) : -1 ≤ x ∧ x ≤ 1 := by
    constructor
    · by_contra! hx
      have htwo : x ≤ -2 := by omega
      nlinarith only [hxy, sq_nonneg y,
        mul_nonneg (show 0 ≤ -x-2 by omega) (show 0 ≤ -x+2 by omega)]
    · by_contra! hx
      have htwo : 2 ≤ x := by omega
      nlinarith only [hxy, sq_nonneg y,
        mul_nonneg (show 0 ≤ x-2 by omega) (show 0 ≤ x+2 by omega)]
  obtain ⟨haL,haU⟩ := hab a b h
  obtain ⟨hbL,hbU⟩ := hab b a (by linarith only [h])
  interval_cases a <;> interval_cases b <;> norm_num at *

private theorem associated_quadrant {z w : GaussianInt} (h : Associated z w)
    (hzr : 0 ≤ z.re) (hzi : 0 ≤ z.im) (hwr : 0 ≤ w.re) (hwi : 0 ≤ w.im)
    (hzero : z.re = 0 ↔ w.re = 0) : z=w := by
  obtain ⟨u, hu⟩ := h
  have hnorm : absNorm (u : GaussianInt) = 1 := Zsqrtd.norm_eq_one_iff.mpr u.isUnit
  have huSq : (u : GaussianInt).re^2+(u : GaussianInt).im^2=1 := by
    rw [← absNorm_formula, hnorm]
    rfl
  have hReal : w.re = z.re*(u : GaussianInt).re - z.im*(u : GaussianInt).im := by
    rw [← hu, Zsqrtd.re_mul]
    ring
  have hImag : w.im = z.re*(u : GaussianInt).im + z.im*(u : GaussianInt).re := by
    rw [← hu, Zsqrtd.im_mul]
  rcases square_sum_coords huSq with h1 | h2 | h3 | h4
  · obtain ⟨hr,hi⟩ := h1
    simp [hr,hi] at hReal hImag
    ext <;> omega
  · obtain ⟨hr,hi⟩ := h2
    simp [hr,hi] at hReal hImag
    ext <;> omega
  · obtain ⟨hr,hi⟩ := h3
    simp [hr,hi] at hReal hImag
    have hw0 : w.re = 0 := by omega
    have hz0 := hzero.mpr hw0
    ext <;> omega
  · obtain ⟨hr,hi⟩ := h4
    simp [hr,hi] at hReal hImag
    have hz0 : z.re = 0 := by omega
    have hw0 := hzero.mp hz0
    ext <;> omega

private def factors (z : GaussianInt) : GaussianInt →₀ ℕ := factorization z

private def divisorChoices (z : GaussianInt) : ℕ :=
  ∏ p ∈ (factors z).support, (factors z p+1)

private theorem absNorm_products {z : GaussianInt} (hz : z ≠ 0) :
    (∏ p ∈ (factors z).support, absNorm p ^ factors z p) = absNorm z := by
  let fs := UniqueFactorizationMonoid.normalizedFactors z
  calc
    _ = (fs.map absNorm).prod := by
      simpa only [factors, factorization_eq_count, support_factorization, fs]
        using (Finset.prod_multiset_map_count fs (absNorm : GaussianInt → ℕ)).symm
    _ = absNorm fs.prod := (absNorm.map_multiset_prod fs).symm
    _ = _ := congrArg Int.natAbs
      (Zsqrtd.norm_eq_of_associated (by decide)
        (UniqueFactorizationMonoid.prod_normalizedFactors hz))

private theorem abs_le_square (z : ℤ) : |z| ≤ z^2 := by
  by_cases h : z = 0
  · simp [h]
  · have hpos : 0 < |z| := abs_pos.mpr h
    have hone : (1:ℤ) ≤ |z| := by omega
    calc
      _ = 1 * |z| := by ring
      _ ≤ |z| * |z| := mul_le_mul_of_nonneg_right hone hpos.le
      _ = _ := by rw [← pow_two, sq_abs]

private theorem smallSetCard (B : ℕ) (S : Finset GaussianInt)
    (hS : ∀ z ∈ S, absNorm z < B) : S.card ≤ (2*B+1)^2 := by
  let box := Finset.Icc (-(B:ℤ)) (B:ℤ)
  have hcard : box.card = 2*B+1 := by
    dsimp [box]
    rw [Int.card_Icc]
    omega
  calc
    S.card ≤ (box ×ˢ box).card := by
      apply Finset.card_le_card_of_injOn (f:=fun z => (z.re,z.im))
      · intro z hz
        have hn : (absNorm z : ℤ) < B := by exact_mod_cast hS z hz
        rw [absNorm_formula] at hn
        have hr : |z.re|≤B := (abs_le_square z.re).trans (by nlinarith only [hn, sq_nonneg z.im])
        have hi : |z.im|≤B := (abs_le_square z.im).trans (by nlinarith only [hn, sq_nonneg z.re])
        exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp hr), Finset.mem_Icc.mpr (abs_le.mp hi)⟩
      · intro z _ w _ hz
        exact Zsqrtd.ext (congrArg Prod.fst hz) (congrArg Prod.snd hz)
    _ = _ := by rw [Finset.card_product, hcard, pow_two]

private theorem polyBound (L : ℕ) : ∃ C : ℕ, 0 < C ∧ ∀ e : ℕ, (e+1)^L ≤ C*2^e := by
  have h := isLittleO_pow_const_const_pow_of_one_lt (R:=ℝ) L (r:=2) (by norm_num)
  obtain ⟨B,hB⟩ := Filter.eventually_atTop.mp (h.def (show 0 < (1 : ℝ) by norm_num))
  let C := max 2 (B^L)
  have hC : 2 ≤ C := le_max_left _ _
  refine ⟨C,by omega,?_⟩
  intro e
  by_cases hb : B ≤ e+1
  · have he := hB (e+1) hb
    have hv : (e+1)^L ≤ (2 : ℕ)^(e+1) := by
      have hr : ((e+1 : ℕ) : ℝ)^L ≤ (2:ℝ)^(e+1) := by
        simpa only [one_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ((e+1:ℕ):ℝ)^L),
          abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^(e+1))] using he
      exact_mod_cast hr
    exact hv.trans (by rw [pow_succ']; exact Nat.mul_le_mul_right _ hC)
  · calc
      _ ≤ B^L := Nat.pow_le_pow_left (by omega) L
      _ ≤ C := le_max_right _ _
      _ ≤ C*2^e := by
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left C (Nat.one_le_pow e 2 (by decide))

private theorem succ_le_two_pow (e : ℕ) : e+1 ≤ (2:ℕ)^e := by
  induction e with
  | zero => decide
  | succ e ih => rw [pow_succ]; omega

/-- The number of possible factor-exponent vectors grows more slowly than
any positive power of the absolute norm. -/
private theorem choicesPowerBound (L : ℕ) :
    ∃ K : ℕ, 0 < K ∧ ∀ z : GaussianInt, z ≠ 0 → divisorChoices z ^ L ≤ K * absNorm z := by
  obtain ⟨C,hC,hpoly⟩ := polyBound L
  let B : ℕ := 2^L
  let K := C^((2*B+1)^2)
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  intro z hz
  let S := (factors z).support
  let small := S.filter (fun p => absNorm p < B)
  let coeff (p : GaussianInt) := if absNorm p < B then C else 1
  have hsmall : small.card ≤ (2*B+1)^2 :=
    smallSetCard B small (fun p hp => (Finset.mem_filter.mp hp).2)
  have hnorm (p) (hp : p ∈ S) : 2 ≤ absNorm p := by
    apply absNorm_prime
    apply UniqueFactorizationMonoid.prime_of_normalized_factor
    exact Multiset.mem_toFinset.mp (show p ∈ (UniqueFactorizationMonoid.normalizedFactors z).toFinset
      by simpa only [S, factors, support_factorization] using hp)
  have hpoint (p) (hp : p ∈ S) :
      (factors z p+1)^L ≤ coeff p*absNorm p ^ factors z p := by
    let e := factors z p
    change (e+1)^L ≤ coeff p * absNorm p ^ e
    by_cases hlt : absNorm p < B
    · exact (hpoly e).trans
        (by simpa only [coeff, if_pos hlt] using Nat.mul_le_mul_left C (Nat.pow_le_pow_left (hnorm p hp) e))
    · have hB : B ≤ absNorm p := by omega
      calc
        _ ≤ ((2:ℕ)^e)^L := Nat.pow_le_pow_left (succ_le_two_pow e) L
        _ = B^e := by dsimp [B]; rw [← pow_mul, ← pow_mul, Nat.mul_comm e L]
        _ ≤ _ := by simpa only [coeff, if_neg hlt, Nat.one_mul] using Nat.pow_le_pow_left hB e
  have hcProd : (∏ p ∈ S, coeff p) = C^small.card := by
    simp only [coeff, Finset.prod_ite, Finset.prod_const, one_pow, Nat.mul_one, small]
  calc
    _ = ∏ p ∈ S, (factors z p+1)^L := (Finset.prod_pow _ _ _).symm
    _ ≤ ∏ p ∈ S, coeff p * absNorm p ^ factors z p := Finset.prod_le_prod' hpoint
    _ = C^small.card * absNorm z := by rw [Finset.prod_mul_distrib, hcProd, absNorm_products hz]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hC hsmall)


private def squareTerms (n : ℕ) : Finset ℕ := by
  classical exact (Finset.range (n+1)).filter fun x =>
    (∃ a, x=a^2) ∧ (∃ b, n-x=b^2)

private theorem squareTermParts {n : ℕ} (x : squareTerms n) :
    (x : ℕ) ≤ n ∧ (x : ℕ).sqrt^2 = x ∧ (n-(x : ℕ)).sqrt^2 = n-(x : ℕ) := by
  classical
  have hx : (x : ℕ) ∈ squareTerms n := x.property
  unfold squareTerms at hx
  obtain ⟨hRange,⟨a,ha⟩,⟨b,hb⟩⟩ := Finset.mem_filter.mp hx
  exact ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp hRange),
    by rw [ha, Nat.sqrt_eq'], by rw [hb, Nat.sqrt_eq']⟩

private def gaussianRep (n : ℕ) (x : squareTerms n) : GaussianInt :=
  ⟨((x : ℕ).sqrt : ℤ), ((n-(x : ℕ)).sqrt : ℤ)⟩

private theorem repAbsNorm (n : ℕ) (x : squareTerms n) :
    absNorm (gaussianRep n x) = n := by
  obtain ⟨hRange, hX, hY⟩ := squareTermParts x
  change (gaussianRep n x).norm.natAbs = n
  rw [GaussianInt.natAbs_norm_eq]
  change (x : ℕ).sqrt*(x : ℕ).sqrt + (n-(x : ℕ)).sqrt*(n-(x : ℕ)).sqrt = n
  calc
    _ = (x : ℕ)+(n-(x : ℕ)) := by simpa only [pow_two] using congrArg₂ (·+·) hX hY
    _ = n := Nat.add_sub_of_le hRange

private theorem repNorm (n : ℕ) (x : squareTerms n) :
    (gaussianRep n x).norm = n := by
  have h := congrArg Int.ofNat (repAbsNorm n x)
  change ((gaussianRep n x).norm.natAbs : ℤ) = (n : ℤ) at h
  rwa [Int.natAbs_of_nonneg (GaussianInt.norm_nonneg _)] at h

private theorem repDvd (n : ℕ) (x : squareTerms n) :
    gaussianRep n x ∣ (n : GaussianInt) := by
  refine ⟨star (gaussianRep n x), ?_⟩
  rw [← Zsqrtd.norm_eq_mul_conj, repNorm]
  simp

private theorem factors_mono {z w : GaussianInt} (hz : z ≠ 0) (hw : w ≠ 0) (h : z ∣ w)
    (p : GaussianInt) : factors z p ≤ factors w p := by
  obtain ⟨c,hc⟩ := h
  have hc0 : c ≠ 0 := by
    intro he
    simp [hc,he] at hw
  change factorization z p ≤ factorization w p
  rw [hc, factorization_mul hz hc0, Finsupp.add_apply]
  omega

private theorem squareTerms_bound {n : ℕ} (hn : 0 < n) :
    (squareTerms n).card ≤ 2 * divisorChoices (n : GaussianInt) := by
  classical
  let S := (factors (n : GaussianInt)).support
  have hcast : (n : GaussianInt) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hNonzero (x : squareTerms n) : gaussianRep n x ≠ 0 := by
    intro h
    have hh := repNorm n x
    simp [h] at hh
    omega
  have hmono (x : squareTerms n) (p : GaussianInt) :
      factors (gaussianRep n x) p ≤ factors (n : GaussianInt) p :=
    factors_mono (hNonzero x) hcast (repDvd n x) p
  let encode (x : squareTerms n) : Bool × ((p : S) → Fin (factors (n : GaussianInt) p+1)) :=
    (decide ((gaussianRep n x).re=0), fun p => ⟨_, Nat.lt_succ_of_le (hmono x p)⟩)
  have hInj : Function.Injective encode := by
    intro x y h
    have hExp : factors (gaussianRep n x) = factors (gaussianRep n y) := by
      ext p
      by_cases hp : p ∈ S
      · exact congrArg Fin.val (congrFun (congrArg Prod.snd h) ⟨p,hp⟩)
      · have hz : factors (n : GaussianInt) p = 0 := Finsupp.notMem_support_iff.mp hp
        have hx := hmono x p
        have hy := hmono y p
        omega
    have hZero : (gaussianRep n x).re = 0 ↔ (gaussianRep n y).re = 0 := by
      have hFlag := congrArg Prod.fst h
      change decide ((gaussianRep n x).re=0) = decide ((gaussianRep n y).re=0) at hFlag
      exact ⟨fun hx => of_decide_eq_true (hFlag.symm.trans (decide_eq_true hx)),
        fun hy => of_decide_eq_true (hFlag.trans (decide_eq_true hy))⟩
    have hassoc := associated_of_factorization_eq _ _ (hNonzero x) (hNonzero y) hExp
    have heq := associated_quadrant hassoc
      (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) hZero
    have hSqrt : (x : ℕ).sqrt = (y : ℕ).sqrt := by
      have h := congrArg Zsqrtd.re heq
      change ((x : ℕ).sqrt : ℤ) = ((y : ℕ).sqrt : ℤ) at h
      exact_mod_cast h
    apply Subtype.ext
    rw [← (squareTermParts x).2.1, ← (squareTermParts y).2.1, hSqrt]
  have hCard := Fintype.card_le_of_injective encode hInj
  rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_bool, Fintype.card_pi] at hCard
  change (squareTerms n).card ≤ 2*(∏ p ∈ S.attach, Fintype.card (Fin (factors (n : GaussianInt) p+1))) at hCard
  rw [divisorChoices]
  simpa only [Fintype.card_fin, Finset.prod_attach S (fun p => factors (n : GaussianInt) p + 1)] using hCard

private theorem squareTerms_damped (k : ℕ) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    (squareTerms n).card ^ k * 2^k ≤ n := by
  obtain ⟨K,hK,hbound⟩ := choicesPowerBound (4*k)
  let N : ℕ := 4^(4*k)*K
  have hNpos : 0 < N := by dsimp [N]; positivity
  refine ⟨N,?_⟩
  intro n hn
  have hn0 := hNpos.trans_le hn
  let D := divisorChoices (n : GaussianInt)
  have hc : (squareTerms n).card ≤ 2*D := squareTerms_bound hn0
  have hd : D^(4*k) ≤ K*n^2 := by
    simpa only [D, absNorm_nat] using hbound (n : GaussianInt) (Nat.cast_ne_zero.mpr hn0.ne')
  apply (Nat.pow_le_pow_iff_left (by decide : (4:ℕ) ≠ 0)).mp
  calc
    _ ≤ ((2*D)^k*2^k)^4 := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hc _)) _
    _ = ((4*D)^k)^4 := by rw [← mul_pow, show 2*D*2=4*D by ring]
    _ = 4^(4*k)*D^(4*k) := by rw [← pow_mul, Nat.mul_comm k 4, mul_pow]
    _ ≤ 4^(4*k)*(K*n^2) := Nat.mul_le_mul_left _ hd
    _ = N*n^2 := by dsimp [N]; ring
    _ ≤ n^2*n^2 := Nat.mul_le_mul_right _ (hn.trans (Nat.le_self_pow (by decide) _))
    _ = n^4 := by ring

theorem powersOfSquareRepresentations (k : ℕ) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ((Finset.range (n + 1)).filter fun x =>
      (∀ p : ℕ, p.Prime → p ∣ x → p ^ 2 ∣ x) ∧
      (∀ p : ℕ, p.Prime → p ∣ (n - x) → p ^ 2 ∣ (n - x)) ∧
      (∃ m : ℕ, x = m ^ 2) ∧ (∃ m : ℕ, n - x = m ^ 2)).card ^ k * 2 ^ k ≤ n := by
  classical
  obtain ⟨N,hN⟩ := squareTerms_damped k
  refine ⟨N,?_⟩
  intro n hn
  let T := (Finset.range (n+1)).filter fun x =>
    (∀ p : ℕ, p.Prime → p ∣ x → p^2 ∣ x) ∧
    (∀ p : ℕ, p.Prime → p ∣ n-x → p^2 ∣ n-x) ∧
    (∃ m : ℕ, x=m^2) ∧ (∃ m : ℕ, n-x=m^2)
  have hsubset : T ⊆ squareTerms n := by
    intro x hx
    have hs := Finset.mem_filter.mp hx
    unfold squareTerms
    exact Finset.mem_filter.mpr ⟨hs.1,hs.2.2.2⟩
  exact (Nat.mul_le_mul_right (2^k) (Nat.pow_le_pow_left (Finset.card_le_card hsubset) k)).trans (hN n hn)

end

end Erdos943Squares

theorem OMA.solution : OMA.R_Erdos943_erdos_943_R1_H2_R2.H1 :=
  fun k _ => Erdos943Squares.powersOfSquareRepresentations k
