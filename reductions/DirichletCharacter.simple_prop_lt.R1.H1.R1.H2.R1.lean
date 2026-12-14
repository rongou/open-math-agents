import OMAReductions.R_DirichletCharacter_simple_prop_lt_R1_H1_R1

-- Reduction DirichletCharacter.simple_prop_lt.R1.H1.R1.H2.R1
-- Credit: @TheBeems
/-!
# Localizing a cumulative pair moment at a common scale

H1 concerns the full positive-height initial segments up to T and 2T,
both at scale log T / (2π). It uses the Montgomery–Taylor test squared,
the Lorentz weight and the product of the orders. The test at equal
heights is written as 1, its exact value. H2 is a coarse zero count.

Subtract the smaller moment from the larger. Mixed pairs are nonnegative,
so no error estimate at the boundary is needed. Inside the dyadic window
one can forget multiplicities for distinct scaled heights and keep the
full contribution of every equal-height fibre.

The common-scale idea is related to desk notes 1859012 and 1854056 by
Antamansid. Here we retain the off-diagonal term of the reduction by
csjune and use no improved diagonal constant or simple-zero proportion.
Both analytic hypotheses remain to be proved.
-/

namespace OMA.R_DirichletCharacter_simple_prop_lt_R1_H1_R1_H2_R1
open ZetaZeros Filter Classical
open scoped BigOperators Topology

def H1 : Prop :=
  ∀ (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M), χ.IsPrimitive →
    ∀ δ : ℝ, 0 < δ → ∀ᶠ T : ℝ in atTop, ∀ X : ℝ, X = T ∨ X = 2*T →
    ∃ B : Finset ℂ, (B : Set ℂ) = nontrivialZeros (DirichletCharacter.LFunction χ) 0 X ∧
    let m := analyticOrderNatAt (DirichletCharacter.LFunction χ)
    let s := Real.log T / (2*Real.pi)
    let K := fun x : ℝ => (Real.sinc (Real.pi*x-1/Real.sqrt 2)+Real.sinc (Real.pi*x+1/Real.sqrt 2))/(2*Real.sinc (1/Real.sqrt 2))
    |(∑ p ∈ B ×ˢ B, (m p.1 : ℝ) * (m p.2 : ℝ) *
      (if p.1.im = p.2.im then 1 else (K (p.1.im*s - p.2.im*s))^2 * (4 / (4 + (p.1.im-p.2.im)^2)))) -
      montgomeryTaylorConst⁻¹ * N (DirichletCharacter.LFunction χ) 0 X| ≤
      δ * N (DirichletCharacter.LFunction χ) 0 X

def H2 : Prop :=
  ∀ (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M), χ.IsPrimitive →
    ∀ᶠ T : ℝ in atTop, N (DirichletCharacter.LFunction χ) 0 T ≤
      2 * N (DirichletCharacter.LFunction χ) T (2*T)

section

private theorem localize (A Z B : Finset ℂ) (h : Disjoint A Z) (e : A ∪ Z = B)
    (F : ℂ × ℂ → ℝ) (pos : ∀ p, 0 ≤ F p) :
    (∑ p ∈ A ×ˢ A, F p) + (∑ p ∈ Z ×ˢ Z, F p) ≤ ∑ p ∈ B ×ˢ B, F p := by
  subst B
  have hd : Disjoint (A ×ˢ A) (Z ×ˢ Z) := by
    refine Finset.disjoint_left.mpr ?_
    intro p hp hq
    exact Finset.disjoint_left.mp h (Finset.mem_product.mp hp).1 (Finset.mem_product.mp hq).1
  rw [← Finset.sum_union hd]
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun p _ _ => pos p)
  intro p hp
  rcases Finset.mem_union.mp hp with ha | hz
  · obtain ⟨hl,hr⟩ := Finset.mem_product.mp ha
    exact Finset.mem_product.mpr ⟨Finset.mem_union_left _ hl, Finset.mem_union_left _ hr⟩
  · obtain ⟨hl,hr⟩ := Finset.mem_product.mp hz
    exact Finset.mem_product.mpr ⟨Finset.mem_union_right _ hl, Finset.mem_union_right _ hr⟩

private theorem count_eq (f : ℂ → ℂ) {a b : ℝ} (S : Finset ℂ)
    (h : (S : Set ℂ) = nontrivialZeros f a b) :
    N f a b = ∑ z ∈ S, analyticOrderNatAt f z := by
  rw [N, Complex.zeroCountOn, ← h]
  exact finsum_mem_finset_eq_sum _ S

-- The next two helpers are from DTitovAI's proof of the sibling H1.
section Orders
open Complex DirichletCharacter Set

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/18dee70e17e6ee753191519246ad9dfc0472e19a/proofs/DirichletCharacter.simple_prop_lt.R1.H1.R1.H1.lean#L12-L16 (via LTS Wiki)
private theorem analyticLFunctionAwayFromOne {M : ℕ} [NeZero M]
    (χ : DirichletCharacter ℂ M) : AnalyticOnNhd ℂ (LFunction χ) ({1} : Set ℂ)ᶜ :=
  DifferentiableOn.analyticOnNhd
    (fun z hz ↦ (differentiableAt_LFunction χ z (Or.inl hz)).differentiableWithinAt)
    isOpen_compl_singleton

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/18dee70e17e6ee753191519246ad9dfc0472e19a/proofs/DirichletCharacter.simple_prop_lt.R1.H1.R1.H1.lean#L77-L93 (via LTS Wiki)
private theorem positiveLFunctionOrder {M : ℕ} [NeZero M]
    (χ : DirichletCharacter ℂ M) {w : ℂ} (hw : w ≠ 1)
    (hz : LFunction χ w = 0) : 0 < analyticOrderNatAt (LFunction χ) w := by
  have han := analyticLFunctionAwayFromOne χ
  have hfinite : analyticOrderAt (LFunction χ) w ≠ ⊤ := by
    intro ht
    have heq : EqOn (LFunction χ) (fun _ ↦ 0) ({1} : Set ℂ)ᶜ :=
      han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
        (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
        hw (analyticOrderAt_eq_top.mp ht)
    exact LFunction_ne_zero_of_one_le_re χ (s := (2 : ℂ)) (Or.inr (by norm_num)) (by norm_num)
      (heq (by norm_num : (2 : ℂ) ∈ ({1} : Set ℂ)ᶜ))
  apply Nat.pos_of_ne_zero
  intro hzero
  have hne := (han w hw).analyticOrderAt_ne_zero.mpr hz
  apply hne
  rw [← Nat.cast_analyticOrderNatAt hfinite, hzero, Nat.cast_zero]

end Orders

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/18dee70e17e6ee753191519246ad9dfc0472e19a/proofs/Erdos968.erdos_968.variants.infinite_increasingTriples.R1.H1.R1.H1.lean#L113-L122 (via LTS Wiki)
private lemma window_sum_image_le_of_nonneg {α β : Type*} [DecidableEq β] (S : Finset α)
    (g : α → β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ S.image g, f b ≤ ∑ a ∈ S, f (g a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.image_insert, Finset.sum_insert ha]
    by_cases hmem : g a ∈ S.image g
    · rw [Finset.insert_eq_of_mem hmem]
      linarith [hf (g a)]
    · rw [Finset.sum_insert hmem]
      linarith

private theorem window_le (testK : ℝ → ℝ) (Z : Finset ℂ) (m : ℂ → ℕ) (s : ℝ)
    (hm : ∀ z ∈ Z, 0 < m z) (hs : 100 ≤ s) :
    let U := Z.image fun z => z.im * s
    ((∑ z ∈ Z, m z * ∑ w ∈ Z with w.im = z.im, m w : ℕ) : ℝ) +
      (∑ q ∈ ((U ×ˢ U).filter (fun q : ℝ × ℝ => q.1 ≠ q.2 ∧ |q.1 - q.2| ≤ 100)),
        (testK (q.1 - q.2))^2) / 8 ≤
      ∑ p ∈ Z ×ˢ Z, (m p.1 : ℝ) * (m p.2 : ℝ) *
        (if p.1.im = p.2.im then 1 else
          (testK (p.1.im * s - p.2.im * s))^2 * (4 / (4 + (p.1.im - p.2.im)^2))) := by
  classical
  intro U
  let P := Z ×ˢ Z
  let f (z : ℂ) : ℝ := z.im * s
  let g (p : ℂ × ℂ) : ℝ × ℝ := (f p.1, f p.2)
  let W (q : ℝ × ℝ) : Prop := q.1 ≠ q.2 ∧ |q.1 - q.2| ≤ 100
  let C (q : ℝ × ℝ) := (testK (q.1 - q.2))^2 / 8
  let A (p : ℂ × ℂ) := (m p.1 : ℝ) * (m p.2 : ℝ)
  let D (p : ℂ × ℂ) := if p.1.im = p.2.im then A p else 0
  let E (p : ℂ × ℂ) := A p * (if p.1.im = p.2.im then 1 else
    (testK (p.1.im * s - p.2.im * s))^2 * (4 / (4 + (p.1.im - p.2.im)^2)))
  have hdiag : ((∑ z ∈ Z, m z * ∑ w ∈ Z with w.im = z.im, m w : ℕ) : ℝ) =
      ∑ p ∈ P, D p := by
    push_cast
    rw [show P = Z ×ˢ Z from rfl, Finset.sum_product]
    refine Finset.sum_congr rfl ?_
    intro z _
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro w _
    by_cases h : w.im = z.im
    · simp only [D, A, if_pos h, if_pos h.symm]
    · simp only [D, A, if_neg h, if_neg (Ne.symm h)]
  have himage : (P.filter (fun p => W (g p))).image g =
      (U ×ˢ U).filter (fun q : ℝ × ℝ => q.1 ≠ q.2 ∧ |q.1 - q.2| ≤ 100) := by
    ext q
    constructor
    · intro hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨hpP, hpW⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp (show p ∈ Z ×ˢ Z from hpP)
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hpW⟩
      · exact Finset.mem_image.mpr ⟨p.1, hp₁, rfl⟩
      · exact Finset.mem_image.mpr ⟨p.2, hp₂, rfl⟩
    · intro hq
      obtain ⟨hqU, hqW⟩ := Finset.mem_filter.mp hq
      obtain ⟨hq₁, hq₂⟩ := Finset.mem_product.mp hqU
      obtain ⟨a, ha, haq⟩ := Finset.mem_image.mp (show q.1 ∈ Z.image f from hq₁)
      obtain ⟨b, hb, hbq⟩ := Finset.mem_image.mp (show q.2 ∈ Z.image f from hq₂)
      have hg : g (a, b) = q := Prod.ext haq hbq
      refine Finset.mem_image.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨?_, ?_⟩, hg⟩
      · exact Finset.mem_product.mpr ⟨ha, hb⟩
      · rwa [hg]
  have hoff : (∑ q ∈ (U ×ˢ U).filter (fun q : ℝ × ℝ => q.1 ≠ q.2 ∧ |q.1 - q.2| ≤ 100),
      (testK (q.1 - q.2))^2) / 8 ≤
      ∑ p ∈ P, (if W (g p) then C (g p) else 0) := by
    calc
      _ = ∑ q ∈ (U ×ˢ U).filter (fun q : ℝ × ℝ => q.1 ≠ q.2 ∧ |q.1 - q.2| ≤ 100), C q := by
        simp only [C, div_eq_mul_inv, Finset.sum_mul]
      _ = ∑ q ∈ (P.filter (fun p => W (g p))).image g, C q := by rw [himage]
      _ ≤ ∑ p ∈ P.filter (fun p => W (g p)), C (g p) :=
        window_sum_image_le_of_nonneg _ g C (fun q => by dsimp [C]; positivity)
      _ = _ := by rw [Finset.sum_filter]
  have hspos : 0 < s := by linarith only [hs]
  have hpoint (p : ℂ × ℂ) (hp : p ∈ P) :
      D p + (if W (g p) then C (g p) else 0) ≤ E p := by
    by_cases heq : p.1.im = p.2.im
    · have hnot : ¬ W (g p) := by simp [W, g, f, heq]
      simp [D, E, heq, hnot]
    · by_cases hw : W (g p)
      · have hclose : |p.1.im * s - p.2.im * s| ≤ 100 := hw.2
        rw [← sub_mul, abs_mul, abs_of_nonneg hspos.le] at hclose
        have hsmall : |p.1.im - p.2.im| ≤ 1 := by
          by_contra hlarge
          have hlt : s < |p.1.im - p.2.im| * s := by
            simpa only [one_mul] using mul_lt_mul_of_pos_right (lt_of_not_ge hlarge) hspos
          linarith only [hs, hclose, hlt]
        obtain ⟨hl, hu⟩ := abs_le.mp hsmall
        have hnonneg : 0 ≤ 1 + (p.1.im - p.2.im) := by linarith only [hl]
        have hsq : (p.1.im - p.2.im)^2 ≤ 1 := by
          nlinarith only [mul_nonneg (sub_nonneg.mpr hu) hnonneg]
        have hden : 0 < 4 + (p.1.im - p.2.im)^2 := by positivity
        have hweight : (1 : ℝ) / 8 ≤ 4 / (4 + (p.1.im - p.2.im)^2) := by
          apply (le_div_iff₀ hden).2
          linarith only [hsq]
        obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp (show p ∈ Z ×ˢ Z from hp)
        have hm₁ : (1 : ℝ) ≤ (m p.1 : ℝ) := by
          exact_mod_cast (show 1 ≤ m p.1 from hm p.1 hp₁)
        have hm₂ : (1 : ℝ) ≤ (m p.2 : ℝ) := by
          exact_mod_cast (show 1 ≤ m p.2 from hm p.2 hp₂)
        have ha : 1 ≤ A p := by
          calc
            (1 : ℝ) = 1 * 1 := by norm_num
            _ ≤ A p := mul_le_mul hm₁ hm₂ zero_le_one (by positivity)
        have hkernel : 0 ≤ (testK (p.1.im * s - p.2.im * s))^2 := sq_nonneg _
        have hkernelWeight :
            0 ≤ (testK (p.1.im * s - p.2.im * s))^2 * (4 / (4 + (p.1.im - p.2.im)^2)) := by
          positivity
        have hterm : C (g p) ≤ E p := by
          calc
            C (g p) = (testK (p.1.im * s - p.2.im * s))^2 * (1 / 8) := by
              dsimp only [C, g, f]
              ring
            _ ≤ (testK (p.1.im * s - p.2.im * s))^2 * (4 / (4 + (p.1.im - p.2.im)^2)) :=
              mul_le_mul_of_nonneg_left hweight hkernel
            _ ≤ E p := by
              simpa only [E, if_neg heq, one_mul] using
                mul_le_mul_of_nonneg_right ha hkernelWeight
        simpa [D, heq, hw] using hterm
      · have hterm : 0 ≤ E p := by
          dsimp only [E, A]
          rw [if_neg heq]
          positivity
        simpa [D, heq, hw] using hterm
  change ((∑ z ∈ Z, m z * ∑ w ∈ Z with w.im = z.im, m w : ℕ) : ℝ) +
    (∑ q ∈ (U ×ˢ U).filter (fun q : ℝ × ℝ => q.1 ≠ q.2 ∧ |q.1 - q.2| ≤ 100),
      (testK (q.1 - q.2))^2) / 8 ≤ ∑ p ∈ P, E p
  rw [hdiag]
  calc
    _ ≤ (∑ p ∈ P, D p) + ∑ p ∈ P, (if W (g p) then C (g p) else 0) :=
      add_le_add (le_refl _) hoff
    _ = ∑ p ∈ P, (D p + (if W (g p) then C (g p) else 0)) := by
      rw [Finset.sum_add_distrib]
    _ ≤ _ := Finset.sum_le_sum hpoint

private theorem budget {a b n u v c ε : ℝ} (he : 0 < ε) (hab : b = a+n)
    (ha : a ≤ 2*n) (hu : |u-c*a| ≤ ε/5*a) (hv : |v-c*b| ≤ ε/5*b) :
    v-u ≤ (c+ε)*n := by
  subst b
  linarith only [(abs_le.mp hu).1, (abs_le.mp hv).2, mul_le_mul_of_nonneg_left ha he.le]

end

theorem main : H1 → H2 → OMA.R_DirichletCharacter_simple_prop_lt_R1_H1_R1.H2 := by
  intro moment counts M _ χ hχ ε hε
  have large : ∀ᶠ T : ℝ in atTop, 100*(2*Real.pi) ≤ Real.log T :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [moment M χ hχ (ε/5) (by positivity), counts M χ hχ, large,
    eventually_gt_atTop (0 : ℝ)] with T ht hc hlog hT
  intro Z hZ
  let f := DirichletCharacter.LFunction χ
  let m := analyticOrderNatAt f
  let s := Real.log T / (2*Real.pi)
  let K := fun x : ℝ => (Real.sinc (Real.pi*x-1/Real.sqrt 2)+Real.sinc (Real.pi*x+1/Real.sqrt 2))/(2*Real.sinc (1/Real.sqrt 2))
  let F := fun p : ℂ × ℂ => (m p.1 : ℝ) * (m p.2 : ℝ) *
    (if p.1.im = p.2.im then 1 else (K (p.1.im*s - p.2.im*s))^2 * (4 / (4 + (p.1.im-p.2.im)^2)))
  obtain ⟨A,hA,hlo⟩ := ht T (Or.inl rfl)
  obtain ⟨B,hB,hhi⟩ := ht (2*T) (Or.inr rfl)
  have splitZ : A ∪ Z = B := by
    ext z
    rw [Finset.mem_union]
    change (z ∈ (A : Set ℂ) ∨ z ∈ (Z : Set ℂ)) ↔ z ∈ (B : Set ℂ)
    rw [hA, hZ, hB]
    change (f z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ 0 < z.im ∧ z.im ≤ T) ∨
      (f z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ T < z.im ∧ z.im ≤ 2*T) ↔
      (f z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ 0 < z.im ∧ z.im ≤ 2*T)
    constructor
    · rintro (⟨a,b,c,d,e⟩ | ⟨a,b,c,d,e⟩)
      · exact ⟨a,b,c,d,by linarith⟩
      · exact ⟨a,b,c,lt_trans hT d,e⟩
    · rintro ⟨a,b,c,d,e⟩
      rcases le_or_gt z.im T with low | high
      · exact Or.inl ⟨a,b,c,d,low⟩
      · exact Or.inr ⟨a,b,c,high,e⟩
  have disj : Disjoint A Z := by
    refine Finset.disjoint_left.mpr ?_
    intro z za zz
    have low : z ∈ nontrivialZeros f 0 T := by rw [← hA]; exact za
    have high : z ∈ nontrivialZeros f T (2*T) := by rw [← hZ]; exact zz
    exact (not_lt.mpr low.2.2.2.2) high.2.2.2.1
  have num : N f 0 (2*T) = N f 0 T + N f T (2*T) := by
    rw [count_eq f B hB, count_eq f A hA, count_eq f Z hZ, ← splitZ, Finset.sum_union disj]
  have add : (N f 0 (2*T) : ℝ) = (N f 0 T : ℝ) + N f T (2*T) := by exact_mod_cast num
  have bound : (N f 0 T : ℝ) ≤ 2 * (N f T (2*T) : ℝ) := by exact_mod_cast hc
  have hdiff : (∑ p ∈ B ×ˢ B, F p) - (∑ p ∈ A ×ˢ A, F p) ≤
      (montgomeryTaylorConst⁻¹ + ε) * N f T (2*T) :=
    budget (u := ∑ p ∈ A ×ˢ A, F p) (v := ∑ p ∈ B ×ˢ B, F p)
      (c := montgomeryTaylorConst⁻¹) hε add bound hlo hhi
  have pos : ∀ p, 0 ≤ F p := by
    intro p
    dsimp only [F]
    split <;> positivity
  have mp : ∀ z ∈ Z, 0 < m z := by
    intro z hz
    have iz : z ∈ nontrivialZeros f T (2*T) := by rw [← hZ]; exact hz
    have ne : z ≠ 1 := by
      intro ez
      have hh := iz.2.2.1
      rw [ez, Complex.one_re] at hh
      exact (lt_irrefl _ hh)
    exact positiveLFunctionOrder χ ne iz.1
  have hs : 100 ≤ s := (le_div_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr hlog
  have mid := localize A Z B disj splitZ F pos
  exact (window_le K Z m s mp hs).trans ((le_sub_iff_add_le'.mpr mid).trans hdiff)

end OMA.R_DirichletCharacter_simple_prop_lt_R1_H1_R1_H2_R1
