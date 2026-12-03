import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1

-- Copied from the accepted proof of step Erdos142.erdos_142.variants.lower.R3.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.

open Real MvPolynomial Set
open scoped NNReal BigOperators
theorem R1Mean.kernel_range : ∀ d : ℕ, ∀ (P : (i : Fin d) → (Fin i.val → ℤ) → ℝ) (φ : (Fin d → ℝ) → ℝ),
 (∀ x, φ x ∈ Icc 0 1) → (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1/4) →
 (∑' z : Fin d → ℤ, φ (fun i => (z i : ℝ)-P i (fun j => z (j.castLE i.isLt.le)))) ∈ Icc 0 1 := by
  classical
  intro d P φ hφ hsupport
  let res := fun (z : Fin d → ℤ) i => (z i : ℝ)-P i (fun j => z (j.castLE i.isLt.le))
  change (∑' z, φ (res z)) ∈ Icc 0 1
  by_cases hit : ∃ b, φ (res b) ≠ 0
  · obtain ⟨b,hb⟩ := hit
    have unique (c : Fin d → ℤ) (hc : φ (res c) ≠ 0) : c = b := by
      have hall (n : ℕ) : ∀ i : Fin d, i.val = n → c i = b i := by
        induction n using Nat.strong_induction_on with
        | h n ih =>
          intro i hi
          have hprefix : (fun j : Fin i.val => c (j.castLE i.isLt.le)) =
              (fun j => b (j.castLE i.isLt.le)) := by
            funext j
            exact ih j.val (hi ▸ j.isLt) _ rfl
          have heq : ((c i-b i : ℤ):ℝ) = res c i-res b i := by
            dsimp only [res]; rw [hprefix,Int.cast_sub]; ring
          have hgap : |((c i-b i:ℤ):ℝ)| < 1 := by
            rw [heq]
            exact (abs_sub _ _).trans_lt ((add_le_add (hsupport _ hc i) (hsupport _ hb i)).trans_lt (by norm_num))
          have hl : (-1:ℤ) < c i-b i := by exact_mod_cast (abs_lt.mp hgap).1
          have hr : c i-b i < (1:ℤ) := by exact_mod_cast (abs_lt.mp hgap).2
          omega
      exact funext fun i => hall i.val i rfl
    rw [tsum_eq_single b (fun c hc => by by_contra hz; exact hc (unique c hz))]
    exact hφ _
  · have zero : ∀ z, φ (res z) = 0 := by simpa using hit
    simp only [zero,tsum_zero]
    exact ⟨le_rfl,zero_le_one⟩



open MeasureTheory Set
open scoped BigOperators



theorem R1Level.exists_superlevel {I : Type*} [Fintype I]
    (w g : I → ℝ) (hg : ∀ i, g i ∈ Icc (0:ℝ) 1) :
    ∃ t ∈ Ioc (0:ℝ) 1, (𝔼 i, w i * g i) ≤
      𝔼 i, if t ≤ g i then w i else 0 := by
  classical
  let cut (t : ℝ) := Finset.univ.filter (fun i : I => t ≤ g i)
  let family : Finset (Finset I) := Finset.univ.filter (fun A => ∃ t ∈ Ioc (0:ℝ) 1, cut t = A)
  have hc (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) : cut t ∈ family :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,t,ht,rfl⟩
  obtain ⟨A,hA,top⟩ := family.exists_max_image (fun B => ∑ i ∈ B, w i)
    ⟨cut 1,hc 1 ⟨zero_lt_one,le_rfl⟩⟩
  obtain ⟨t,ht,eq⟩ := (Finset.mem_filter.mp hA).2
  let term (i : I) := (Ioc 0 (g i)).indicator (fun _ : ℝ => w i)
  have integrable (i : I) : IntegrableOn (term i) (Ioc (0:ℝ) 1) :=
    (integrableOn_const measure_Ioc_lt_top.ne).indicator measurableSet_Ioc
  have integ (i : I) : (∫ u in Ioc (0:ℝ) 1, term i u) = w i * g i := by
    have hs : Ioc (0:ℝ) (g i) ⊆ Ioc 0 1 := fun _ h => ⟨h.1,h.2.trans (hg i).2⟩
    rw [show term i = _ from rfl, setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr hs,setIntegral_const, Real.volume_real_Ioc_of_le (hg i).1]
    simp [mul_comm]
  have bounded (u : ℝ) (hu : u ∈ Ioc (0:ℝ) 1) :
      (∑ i, term i u) ≤ ∑ i ∈ A, w i := by
    have h := top (cut u) (hc u hu)
    simpa [cut,Finset.sum_filter,term,Set.indicator,Set.mem_Ioc,hu.1] using h
  have mono := setIntegral_mono_on (μ:=volume)
    (integrable_finsetSum Finset.univ (fun i _ => integrable i))
    (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc bounded
  rw [integral_finsetSum Finset.univ (fun i _ => integrable i),setIntegral_const,
    Real.volume_real_Ioc_of_le (by norm_num : (0:ℝ) ≤ 1)] at mono
  simp only [integ,sub_zero,one_smul] at mono
  refine ⟨t,ht,?_⟩
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  simpa only [← eq,cut,Finset.sum_filter] using mono



theorem R1Level.balanced {I : Type*} [Fintype I] [Nonempty I]
    (f g : I → ℝ) (hf : ∀ i, f i ∈ Icc (0:ℝ) 1) (hg : ∀ i, g i ∈ Icc (0:ℝ) 1) :
    let μ := 𝔼 i, f i
    let c := 𝔼 i, (f i - μ)*g i
    ∃ t ∈ Ioc (0:ℝ) 1,
      c ≤ (𝔼 i, if t ≤ g i then f i-μ else 0) ∧
      c ≤ (1-μ)*(𝔼 i, if t ≤ g i then (1:ℝ) else 0) ∧
      c ≤ μ*(𝔼 i, if t ≤ g i then (0:ℝ) else 1) := by
  classical
  intro μ c
  obtain ⟨t,ht,hle⟩ := exists_superlevel (fun i => f i-μ) g hg
  refine ⟨t,ht,hle,hle.trans ?_,hle.trans ?_⟩
  · rw [Finset.mul_expect]
    apply Finset.expect_le_expect
    intro i _
    by_cases hi : t ≤ g i <;> simp [hi]
    exact (hf i).2
  · have balance :
        (𝔼 i, if t ≤ g i then f i-μ else 0) =
          (𝔼 i, if t ≤ g i then 0 else μ-f i) := by
      apply sub_eq_zero.mp
      rw [← Finset.expect_sub_distrib]
      have idn : (𝔼 i, ((if t ≤ g i then f i-μ else 0) -
                   (if t ≤ g i then 0 else μ-f i))) = (𝔼 i, (f i-μ)) := by
        apply Finset.expect_congr rfl
        intro i _
        by_cases hi : t ≤ g i <;> simp [hi]
      rw [idn,Finset.expect_sub_distrib,Fintype.expect_const]
      exact sub_self μ
    rw [balance,Finset.mul_expect]
    apply Finset.expect_le_expect
    intro i _
    by_cases hi : t ≤ g i <;> simp [hi]
    exact (hf i).1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  classical
  intro k hk patch r U g hg N f hN hf
  letI : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  obtain ⟨w,P,φ,L,hmo,hw,hP,hφ,hz,hL,hcost,hval⟩ := hg
  have bounds (i : Fin N) : g i.val ∈ Icc (0:ℝ) 1 := by
    rw [hval]
    exact R1Mean.kernel_range r (fun j z => aeval (Sum.elim (fun _ => (i.val:ℝ)) (fun t : Fin j.val => (z t:ℝ))) (P j)) φ hφ hz
  exact R1Level.balanced (fun i : Fin N => f i.val) (fun i : Fin N => g i.val)
    (fun i => hf _ i.isLt) bounds
