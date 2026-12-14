import OMAStatements.S_mo_368289

open OMA.S_mo_368289 Finset Filter Topology
open scoped Classical
namespace CoordinateDeletion

private abbrev V (n : ℕ) := Fin n → ℝ

private lemma expand {n : ℕ} (x y z u : V n) (t : ℝ) :
    avgInner (x+t • y) (z+t • u) =
      avgInner x z + t*avgInner y z + t*avgInner x u + t^2*avgInner y u := by
  have h (i : Fin n) : (x+t • y) i * (z+t • u) i =
      x i*z i + t*(y i*z i) + t*(x i*u i) + t^2*(y i*u i) := by
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  unfold avgInner
  simp_rw [h]
  simp only [sum_add_distrib,← mul_sum]
  ring

private lemma oneSign {n : ℕ} (hn : 0 < n) (A : V n →ₗ[ℝ] V n) {K α : ℝ} (hK : 1 ≤ K)
    (h : ∀ f : V n, avgInner f f = 1 → (∀ i, |f i| ≤ K) → |avgInner f (A f)| ≤ α)
    (s : ℝ) (hsg : ∀ x : ℝ, s*x ≤ |x|) :
    ∃ T : Finset (Fin n), (T.card : ℝ)*K ≤ n ∧
      ∀ v : V n, (∀ i ∈ T, v i = 0) → s*avgInner v (A v) ≤ α*avgInner v v := by
  let E (f : V n) := avgInner f f
  let H (f : V n) := s*avgInner f (A f) - α*E f
  let D : Set (V n) := Set.Icc (fun _ => -K) (fun _ => K) ∩ {v | E v ≤ 1}
  have hA := A.continuous_of_finiteDimensional
  have ce : Continuous E := by unfold E avgInner; fun_prop
  have ch : Continuous H := by unfold H avgInner; fun_prop
  have zeroD : (0 : V n) ∈ D := by
    refine ⟨⟨fun i => ?_,fun i => ?_⟩,?_⟩
    · change -K ≤ 0; linarith
    · change 0 ≤ K; linarith
    · simp [E,avgInner]
  have comp : IsCompact D := isCompact_Icc.inter_right (isClosed_le ce continuous_const)
  obtain ⟨z,hz,hmax⟩ := comp.exists_isMaxOn ⟨0,zeroD⟩ ch.continuousOn
  have hzmax := isMaxOn_iff.mp hmax
  have hw : ∃ w ∈ D, E w < 1 ∧ ∀ f ∈ D, H f ≤ H w := by
    by_cases hp : 0 < H z
    · refine ⟨z,hz,lt_of_le_of_ne hz.2 ?_,hzmax⟩
      intro he
      have hb := h z he (fun i => abs_le.mpr ⟨hz.1.1 i,hz.1.2 i⟩)
      have hs := hsg (avgInner z (A z))
      change 0 < s*avgInner z (A z) - α*E z at hp
      rw [he] at hp
      linarith
    · refine ⟨0,zeroD,by simp [E,avgInner],?_⟩
      intro f hf
      have hh := hzmax f hf
      simpa [H,E,avgInner] using (hh.trans (le_of_not_gt hp) : H f ≤ 0)
  obtain ⟨w,hwD,hslack,hm⟩ := hw
  let T := univ.filter fun i => |w i| = K
  refine ⟨T,?_,?_⟩
  · have hc (i) (hi : i ∈ T) : K ≤ w i*w i := by
      have ht := (mem_filter.mp hi).2
      have h2 := congrArg (fun a : ℝ => a^2) ht
      simp only [sq_abs] at h2
      nlinarith [sq_nonneg (K-1)]
    have hsum : (T.card:ℝ)*K ≤ ∑ i, w i*w i := calc
      _ = ∑ _i ∈ T, K := by simp
      _ ≤ ∑ i ∈ T, w i*w i := sum_le_sum hc
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => mul_self_nonneg _)
    have he : (∑ i, w i*w i)/(n:ℝ) ≤ 1 := hwD.2
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    exact hsum.trans (by simpa using (div_le_iff₀ hn').mp he)
  intro v hv
  let line (t : ℝ) := w+t • v
  have cl : Continuous line := by unfold line; fun_prop
  have he : ∀ᶠ t in 𝓝 (0:ℝ), E (line t) < 1 :=
    (ce.comp cl).continuousAt.eventually_lt continuousAt_const (by simpa [line] using hslack)
  have hb : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, |line t i| ≤ K := by
    apply eventually_all.mpr
    intro i
    by_cases hi : i ∈ T
    · exact Eventually.of_forall fun t => by simpa [line,hv i hi] using abs_le.mpr ⟨hwD.1.1 i,hwD.1.2 i⟩
    · have hne : |w i| ≠ K := fun hh => hi (mem_filter.mpr ⟨mem_univ _,hh⟩)
      have hlt := lt_of_le_of_ne (abs_le.mpr ⟨hwD.1.1 i,hwD.1.2 i⟩) hne
      have ci : Continuous (fun t : ℝ => |line t i|) := (continuous_apply i |>.comp cl).abs
      exact (ci.continuousAt.eventually_lt continuousAt_const (by simpa [line] using hlt)).mono
        (fun _ h => h.le)
  have hd : {t | line t ∈ D} ∈ 𝓝 (0:ℝ) := by
    filter_upwards [he,hb] with t he hb
    exact ⟨⟨fun i => (abs_le.mp (hb i)).1,fun i => (abs_le.mp (hb i)).2⟩,he.le⟩
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hd
  let t := ε/2
  have ht : 0 < t := by dsimp [t]; linarith
  have hp := hm (line t) (hball (show t ∈ Metric.ball (0:ℝ) ε by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht]; dsimp [t]; linarith))
  have hneg := hm (line (-t)) (hball (show -t ∈ Metric.ball (0:ℝ) ε by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_neg,abs_of_pos ht]; dsimp [t]; linarith))
  dsimp only [H,E,line] at hp hneg
  simp only [map_add,map_smul,expand] at hp hneg
  by_contra! hbad
  nlinarith only [hp,hneg,mul_pos (sq_pos_of_pos ht) (sub_pos.mpr hbad)]

end CoordinateDeletion

open CoordinateDeletion in
theorem OMA.solution : type_of% @OMA.S_mo_368289.main := by
  refine ⟨2,by norm_num,1,by norm_num,?_⟩
  intro K hK n hn A α hsym hnorm h
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h1 : avgInner (fun _ : Fin n => 1) (fun _ => 1) = 1 := by simp [avgInner,hn'.ne']
  have hα := (abs_nonneg _).trans (h _ h1 (fun _ => by simpa using hK))
  obtain ⟨T,ht,hpos⟩ := oneSign hn A hK h 1 (fun x => by simpa using le_abs_self x)
  obtain ⟨U,hu,hneg⟩ := oneSign hn A hK h (-1) (fun x => by simpa using neg_le_abs x)
  refine ⟨T ∪ U,?_,?_⟩
  · apply (div_le_div_iff₀ hn' (by linarith)).mpr
    have hcard : ((T ∪ U).card : ℝ) ≤ T.card + U.card := by exact_mod_cast card_union_le T U
    linarith [mul_le_mul_of_nonneg_right hcard (show 0 ≤ K by linarith)]
  intro f hf
  let g : V n := fun i => if i ∈ T ∪ U then 0 else f i
  change |avgInner g (A g)| ≤ 10*α
  have heg : avgInner g g ≤ 1 := by
    rw [← hf]
    unfold avgInner
    apply div_le_div_of_nonneg_right _ hn'.le
    apply sum_le_sum
    intro i _
    by_cases hi : i ∈ T ∪ U
    · simpa only [g,if_pos hi,mul_zero] using mul_self_nonneg (f i)
    · simp only [g,if_neg hi,le_refl]
  have hpg := hpos g (fun i hi => by simp [g,hi])
  have hng := hneg g (fun i hi => by simp [g,hi])
  have hm := mul_le_mul_of_nonneg_left heg hα
  apply abs_le.mpr
  constructor <;> linarith
