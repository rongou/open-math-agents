import OMAReductions.R_Erdos101_erdos_101_R2_H1_R4_H2_R1_H2_R3_H1_R1

-- Step Erdos101.erdos_101.R2.H1.R4.H2.R1.H2.R3.H1.R1.H2: hypothesis H2 of reduction Erdos101.erdos_101.R2.H1.R4.H2.R1.H2.R3.H1.R1
-- H2 := choosing one value per vertex from lists of size <= k keeps a 1/(k+1)^3 share of the triples.
-- Proof: average over all choice functions p with p v in A v with 0 added (lists of size <= k+1).
-- For a triple e with witnesses (x,y,z), overwriting p at the three distinct vertices of e is a
-- map onto the choices that agree with the witnesses, with fibres of size <= (k+1)^3. Double
-- counting (choice, good triple) pairs gives a choice with at least |U|/(k+1)^3 good triples.

namespace OMA.E101E1A

lemma fib_bound {ι : Type} [Fintype ι] [DecidableEq ι] (A' : ι → Finset ℝ) (k : ℕ)
    (hA' : ∀ v, (A' v).card ≤ k + 1) (i j l : ι) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (x y z : ℝ) (hx : x ∈ A' i) (hy : y ∈ A' j) (hz : z ∈ A' l) :
    (Fintype.piFinset A').card ≤ (k + 1) ^ 3 *
      ((Fintype.piFinset A').filter (fun p => p i = x ∧ p j = y ∧ p l = z)).card := by
  let φ : (ι → ℝ) → (ι → ℝ) := fun p =>
    Function.update (Function.update (Function.update p i x) j y) l z
  have hφi : ∀ p, φ p i = x := by
    intro p; simp [φ, hij, hil]
  have hφj : ∀ p, φ p j = y := by
    intro p; simp [φ, hjl]
  have hφl : ∀ p, φ p l = z := by
    intro p; simp [φ]
  have hφo : ∀ p t, t ≠ i → t ≠ j → t ≠ l → φ p t = p t := by
    intro p t hti htj htl; simp [φ, hti, htj, htl]
  refine Finset.card_le_mul_card_image_of_maps_to (f := φ) ?_ _ ?_
  · intro p hp
    refine Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun t => ?_, hφi p, hφj p, hφl p⟩
    by_cases hti : t = i
    · rw [hti, hφi]; exact hx
    by_cases htj : t = j
    · rw [htj, hφj]; exact hy
    by_cases htl : t = l
    · rw [htl, hφl]; exact hz
    rw [hφo p t hti htj htl]; exact Fintype.mem_piFinset.1 hp t
  · intro g _
    have hsub : ∀ p ∈ (Fintype.piFinset A').filter (fun p => φ p = g),
        (fun p : ι → ℝ => (p i, p j, p l)) p ∈ A' i ×ˢ A' j ×ˢ A' l := by
      intro p hp
      have hp' := Fintype.mem_piFinset.1 (Finset.mem_filter.1 hp).1
      exact Finset.mem_product.2 ⟨hp' i, Finset.mem_product.2 ⟨hp' j, hp' l⟩⟩
    refine (Finset.card_le_card_of_injOn _ hsub ?_).trans ?_
    · intro p hp q hq hpq
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at hp hq
      simp only [Prod.mk.injEq] at hpq
      obtain ⟨h1, h2, h3⟩ := hpq
      funext t
      by_cases hti : t = i
      · rw [hti]; exact h1
      by_cases htj : t = j
      · rw [htj]; exact h2
      by_cases htl : t = l
      · rw [htl]; exact h3
      have := congrFun (hp.2.trans hq.2.symm) t
      rwa [hφo p t hti htj htl, hφo q t hti htj htl] at this
    · rw [Finset.card_product, Finset.card_product]
      have := hA' i; have := hA' j; have := hA' l
      calc (A' i).card * ((A' j).card * (A' l).card) ≤ (k + 1) * ((k + 1) * (k + 1)) := by
            gcongr
        _ = (k + 1) ^ 3 := by ring

end OMA.E101E1A

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R4_H2_R1_H2_R3_H1_R1.H2 := by
  classical
  intro ι _ k A hA U P hdist hw
  let A' : ι → Finset ℝ := fun v => insert 0 (A v)
  have hA' : ∀ v, (A' v).card ≤ k + 1 := fun v =>
    (Finset.card_insert_le _ _).trans (by have := hA v; omega)
  let Ω := Fintype.piFinset A'
  have hΩ : (fun _ => (0 : ℝ)) ∈ Ω := Fintype.mem_piFinset.2 fun v => Finset.mem_insert_self _ _
  choose! wx hwx wy hwy wz hwz hP using hw
  let r : (ι → ℝ) → (ι × ι × ι) → Prop := fun p e => P e (p e.1) (p e.2.1) (p e.2.2)
  have hgood : ∀ e ∈ U, Ω.card ≤ (k + 1) ^ 3 * (Ω.filter (fun p => r p e)).card := by
    intro e he
    obtain ⟨h12, h13, h23⟩ := hdist e he
    refine (OMA.E101E1A.fib_bound A' k hA' e.1 e.2.1 e.2.2 h12 h13 h23 (wx e) (wy e) (wz e)
      (Finset.mem_insert_of_mem (hwx e he)) (Finset.mem_insert_of_mem (hwy e he))
      (Finset.mem_insert_of_mem (hwz e he))).trans ?_
    apply Nat.mul_le_mul_left
    apply Finset.card_le_card
    intro p hp
    obtain ⟨hpΩ, h1, h2, h3⟩ := Finset.mem_filter.1 hp
    refine Finset.mem_filter.2 ⟨hpΩ, ?_⟩
    show P e (p e.1) (p e.2.1) (p e.2.2)
    rw [h1, h2, h3]; exact hP e he
  have hswap : ∑ p ∈ Ω, (U.filter (fun e => r p e)).card =
      ∑ e ∈ U, (Ω.filter (fun p => r p e)).card :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := Ω) (t := U) (r := r)
  have hbig : U.card * Ω.card ≤ (k + 1) ^ 3 * ∑ p ∈ Ω, (U.filter (fun e => r p e)).card := by
    rw [hswap, Finset.mul_sum]
    calc U.card * Ω.card = ∑ e ∈ U, Ω.card := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum hgood
  have hK : (0 : ℝ) < ((k : ℝ) + 1) ^ 3 := by positivity
  have hb : (U.card : ℝ) * Ω.card ≤
      ((k : ℝ) + 1) ^ 3 * ∑ p ∈ Ω, ((U.filter (fun e => r p e)).card : ℝ) := by
    exact_mod_cast hbig
  obtain ⟨p, -, hp⟩ := Finset.exists_le_of_sum_le ⟨_, hΩ⟩
    (f := fun _ => (U.card : ℝ) / ((k : ℝ) + 1) ^ 3)
    (g := fun p => ((U.filter (fun e => r p e)).card : ℝ)) (by
      rw [Finset.sum_const, nsmul_eq_mul, mul_div_assoc', div_le_iff₀ hK]
      linarith)
  exact ⟨p, U.filter (fun e => r p e), Finset.filter_subset _ _, hp,
    fun e he => (Finset.mem_filter.1 he).2⟩
