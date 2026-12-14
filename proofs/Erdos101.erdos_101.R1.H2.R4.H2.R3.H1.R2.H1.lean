import OMAReductions.R_Erdos101_erdos_101_R1_H2_R4_H2_R3_H1_R2

open MvPolynomial
open scoped Classical

private lemma factorCover (G : MvPolynomial (Fin 2) ℝ) (hg : G ≠ 0)
    (hf : ∀ P : MvPolynomial (Fin 2) ℝ, Irreducible P → P ∣ G → 2 ≤ P.totalDegree) :
    ∃ S : Finset (MvPolynomial (Fin 2) ℝ), S.card ≤ G.totalDegree ∧
      (∀ P ∈ S, Irreducible P ∧ P ∣ G) ∧
      ∀ p : Fin 2 → ℝ, eval p G = 0 → ∃ P ∈ S, eval p P = 0 := by
  classical
  induction G using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hg rfl).elim
  | unit u hu =>
    refine ⟨∅, by simp, by simp, fun p hp => ?_⟩
    exact ((hu.map (eval p)).ne_zero hp).elim
  | mul a i ha hi ih =>
    have hia : i ∣ i * a := dvd_mul_right _ _
    have haa : a ∣ i * a := dvd_mul_left _ _
    obtain ⟨S, hc, hs, hz⟩ := ih ha (fun P hP hd => hf P hP (hd.trans haa))
    refine ⟨insert i S, ?_, ?_, ?_⟩
    · rw [totalDegree_mul_of_isDomain hi.ne_zero ha]
      have := Finset.card_insert_le i S
      have := hf i hi hia
      omega
    · intro P hP
      rcases Finset.mem_insert.mp hP with rfl | h
      · exact ⟨hi, hia⟩
      · exact ⟨(hs P h).1, (hs P h).2.trans haa⟩
    · intro p hp
      rw [map_mul, mul_eq_zero] at hp
      rcases hp with h | h
      · exact ⟨i, Finset.mem_insert_self .., h⟩
      · obtain ⟨P, hP, he⟩ := hz p h
        exact ⟨P, Finset.mem_insert_of_mem hP, he⟩

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R4_H2_R3_H1_R2.H1 := by
  classical
  intro d ε hε
  let k : ℝ := (d : ℝ) + 1
  have hk : 0 < k := by dsimp [k]; positivity
  refine ⟨ε / k^3, by positivity, ?_⟩
  intro T hT G hg hd hf hzero A ha x y z hm
  obtain ⟨S, hc, hs, hz⟩ := factorCover G hg hf
  let pick (p : EuclideanSpace ℝ (Fin 2)) :=
    if h : ∃ P ∈ S, eval (fun i => p i) P = 0 then h.choose else 0
  have spec (p) (hp : p ∈ T) : pick p ∈ S ∧ eval (fun i => p i) (pick p) = 0 := by
    have h := hz (fun i => p i) (hzero p hp)
    simpa [pick, h] using h.choose_spec
  let colors := S ×ˢ (S ×ˢ S)
  let color := fun L => (pick (x L), pick (y L), pick (z L))
  have maps : ∀ L ∈ A, color L ∈ colors := by
    intro L hL
    obtain ⟨hx, hy, hz', _⟩ := hm L hL
    exact Finset.mem_product.mpr ⟨(spec _ hx).1,
      Finset.mem_product.mpr ⟨(spec _ hy).1, (spec _ hz').1⟩⟩
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hT
  have hn : S.Nonempty := ⟨_, (spec p hp).1⟩
  let b := ε / k^3 * (T.card : ℝ)^2
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hck : (S.card : ℝ) ≤ k := by
    have h : (S.card : ℝ) ≤ d := by exact_mod_cast hc.trans hd
    dsimp [k]
    linarith
  have bound : colors.card • b ≤ (A.card : ℝ) := by
    rw [nsmul_eq_mul]
    apply le_trans _ ha
    calc
      (colors.card : ℝ) * b ≤ k^3 * b := by
        apply mul_le_mul_of_nonneg_right _ hb
        simpa [colors, pow_succ, mul_assoc] using pow_le_pow_left₀ (Nat.cast_nonneg S.card) hck 3
      _ = _ := by dsimp [b]; field_simp
  obtain ⟨⟨P,Q,R⟩, hmem, hsize⟩ := Finset.exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum
    (w := fun _ => (1 : ℝ)) maps (hn.product (hn.product hn)) (by simpa using bound)
  obtain ⟨hP,hQR⟩ := Finset.mem_product.mp hmem
  obtain ⟨hQ,hR⟩ := Finset.mem_product.mp hQR
  have upper (U) (hU : U ∈ S) := (totalDegree_le_of_dvd_of_isDomain (hs U hU).2 hg).trans hd
  refine ⟨P,Q,R,(hs P hP).1,(hs Q hQ).1,(hs R hR).1,
    hf P (hs P hP).1 (hs P hP).2, hf Q (hs Q hQ).1 (hs Q hQ).2,
    hf R (hs R hR).1 (hs R hR).2, upper P hP, upper Q hQ, upper R hR,
    A.filter (fun L => color L = (P,Q,R)), Finset.filter_subset .., by simpa [b] using hsize, ?_⟩
  intro L hL
  obtain ⟨hLA, he⟩ := Finset.mem_filter.mp hL
  obtain ⟨hx, hy, hz', _⟩ := hm L hLA
  change (pick (x L), pick (y L), pick (z L)) = (P,Q,R) at he
  cases he
  exact ⟨(spec _ hx).2, (spec _ hy).2, (spec _ hz').2⟩
