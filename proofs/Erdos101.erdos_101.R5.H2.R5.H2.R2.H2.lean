import OMAReductions.R_Erdos101_erdos_101_R5_H2_R5_H2_R2
import Mathlib.Combinatorics.Pigeonhole

/-! Ordered block extraction for marked four-point lines. -/

open EuclideanGeometry
open scoped Classical Finset
open OMA.R_Erdos101_erdos_101_R5 (line_through four_points)

private lemma separating (V : Finset ℝ²) :
    ∃ t : ℝ, Set.InjOn (fun p : ℝ² => p 0 + t * p 1) V := by
  classical
  let bad := (V ×ˢ V).image (fun z : ℝ² × ℝ² => (z.2 0 - z.1 0) / (z.1 1 - z.2 1))
  obtain ⟨t, ht⟩ := bad.finite_toSet.exists_notMem
  refine ⟨t, fun p hp q hq he => ?_⟩
  change p 0 + t * p 1 = q 0 + t * q 1 at he
  by_cases h : p 1 = q 1
  · ext i
    fin_cases i
    · simpa [h] using he
    · exact h
  · exfalso
    apply ht
    apply Finset.mem_image.mpr
    exact ⟨(p,q), Finset.mem_product.mpr ⟨hp,hq⟩,
      ((eq_div_iff (sub_ne_zero.mpr h)).mpr (by linarith)).symm⟩

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R5_H2_R2.H2 := by
  classical
  intro δ hδ
  obtain ⟨m, hm⟩ := exists_nat_gt (4 / δ)
  have hmR : 4 < (m : ℝ) * δ := (div_lt_iff₀ hδ).mp hm
  have hm0 : 0 < m := by
    by_contra! h
    have : m = 0 := by omega
    norm_num [this] at hmR
  let C := (Fin 4 → Fin m) × Fin 4
  let : Nonempty (Fin m) := ⟨⟨0, hm0⟩⟩
  have hc : 0 < (Fintype.card C : ℝ) := by exact_mod_cast Fintype.card_pos
  let κ := δ / (2 * Fintype.card C : ℝ)
  have hκ : 0 < κ := by dsimp [κ]; positivity
  refine ⟨κ, hκ, m, ?_⟩
  intro V S A hn hSV hdense hA
  obtain ⟨t, ht⟩ := separating V
  let f (p : ℝ²) := p 0 + t * p 1
  let : LinearOrder V := LinearOrder.lift' (fun p : V => f p) (fun p q h => Subtype.ext (ht p.prop q.prop h))
  let rank := (Finset.univ.orderIsoOfFin (by simp : (Finset.univ : Finset V).card = V.card)).symm
  let r (p : V) : ℕ := (rank ⟨p, Finset.mem_univ _⟩).val
  have rinj : Function.Injective r := fun _ _ h =>
    congrArg Subtype.val (rank.injective (Fin.ext h))
  let d := V.card / m + 1
  have hd : 0 < d := Nat.succ_pos _
  have hnm : V.card < d * m := by
    dsimp [d]
    rw [Nat.add_mul, one_mul]
    have := Nat.mod_lt V.card hm0
    have := Nat.mod_add_div V.card m
    rw [Nat.mul_comm m] at this
    omega
  let b (p : V) : Fin m := ⟨r p / d, (Nat.div_lt_iff_lt_mul hd).mpr (by
    rw [Nat.mul_comm]; exact lt_trans (rank ⟨p, Finset.mem_univ _⟩).isLt hnm)⟩
  let Bad := A.filter fun L => ∃ p q : V, p.val ∈ L ∧ q.val ∈ L ∧ p ≠ q ∧ b p = b q
  have cost : Bad.card ≤ V.card * d := by
    have witnesses (L : Bad) := (Finset.mem_filter.mp L.prop).2
    choose p q hp hq hne hb using witnesses
    let code (L : Bad) : V × Fin d := (p L, ⟨r (q L) % d, Nat.mod_lt _ hd⟩)
    have hinj : Function.Injective code := by
      intro L M he
      have ep : p L = p M := congrArg Prod.fst he
      have er : r (q L) % d = r (q M) % d := congrArg (fun z : V × Fin d => z.2.val) he
      have eb := (hb L).symm.trans ((congrArg b ep).trans (hb M))
      have eqdiv : r (q L) / d = r (q M) / d := congrArg Fin.val eb
      have eqp : q L = q M := rinj (by
        have hl := Nat.mod_add_div (r (q L)) d
        rw [er, eqdiv, Nat.mod_add_div] at hl
        exact hl.symm)
      have lineEq (T : Bad) := line_through (hA T.val (Finset.mem_filter.mp T.prop).1).1
        (hp T) (hq T) (fun e => hne T (Subtype.ext e))
      apply Subtype.ext
      rw [← lineEq L, ← lineEq M, ep, eqp]
    simpa using Fintype.card_le_of_injective code hinj
  let G := A \ Bad
  have hbadA : Bad ⊆ A := Finset.filter_subset _ _
  have hsum : G.card + Bad.card = A.card := Finset.card_sdiff_add_card_eq_card hbadA
  have hdm : d * m ≤ 2 * V.card := by
    dsimp [d]
    rw [Nat.add_mul, one_mul]
    have := Nat.div_mul_le_self V.card m
    omega
  have hdmR : (d : ℝ) * m ≤ 2 * V.card := by exact_mod_cast hdm
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm0
  have hdR : (d : ℝ) ≤ δ * V.card / 2 := by
    apply le_of_mul_le_mul_right _ hmpos
    nlinarith only [hdmR, mul_nonneg (sub_nonneg.mpr hmR.le) (Nat.cast_nonneg V.card)]
  have hcost : (Bad.card : ℝ) ≤ V.card * (d : ℝ) := by exact_mod_cast cost
  have hsumR : (G.card : ℝ) + Bad.card = A.card := by exact_mod_cast hsum
  have hG : δ * (V.card : ℝ)^2 / 2 ≤ G.card := by
    nlinarith only [hdense, hcost, hsumR, mul_le_mul_of_nonneg_left hdR (Nat.cast_nonneg V.card)]
  let P (L : G) := V.attach.filter fun p => p.val ∈ L.val
  have good (L : G) := Finset.mem_sdiff.mp L.prop
  have points (L : G) : (P L).card = 4 := by
    have him : (P L).image Subtype.val = V.filter (fun p => p ∈ L.val) := by
      ext x
      simp [P, and_comm]
    rw [← four_points (hA L.val (good L).1).1, ← him, Finset.card_image_of_injective _ Subtype.val_injective]
  let pt (L : G) (i : Fin 4) : V := ((P L).orderIsoOfFin (points L) i).val
  have onLine (L : G) (i : Fin 4) : (pt L i).val ∈ L.val :=
    (Finset.mem_filter.mp ((P L).orderIsoOfFin (points L) i).prop).2
  have increasing (L : G) : StrictMono (fun i => b (pt L i)) := by
    intro i j hij
    have hlt : pt L i < pt L j := ((P L).orderIsoOfFin (points L)).strictMono hij
    have hrij : r (pt L i) < r (pt L j) := rank.strictMono (show
      (⟨pt L i, Finset.mem_univ _⟩ : (Finset.univ : Finset V)) < ⟨pt L j, Finset.mem_univ _⟩ from hlt)
    apply lt_of_le_of_ne (show b (pt L i) ≤ b (pt L j) from Nat.div_le_div_right hrij.le)
    intro he
    exact (good L).2 (Finset.mem_filter.mpr ⟨(good L).1, pt L i, pt L j,
      onLine L i, onLine L j, hlt.ne, he⟩)
  have mark (L : G) : ∃ i, (pt L i).val ∈ S := by
    obtain ⟨x, hx, hL⟩ := (hA L.val (good L).1).2
    let p : V := ⟨x, hSV hx⟩
    have hp : p ∈ P L := Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hL⟩
    obtain ⟨i, hi⟩ := ((P L).orderIsoOfFin (points L)).surjective ⟨p,hp⟩
    exact ⟨i, by unfold pt; rw [hi]; exact hx⟩
  choose k hk using mark
  let color (L : G) : C := (fun i => b (pt L i), k L)
  have weight : (Fintype.card C) • (κ * (V.card : ℝ)^2) ≤ Fintype.card G := by
    simp only [nsmul_eq_mul, Fintype.card_coe]
    convert hG using 1
    dsimp [κ]
    field_simp
    <;> ring
  obtain ⟨c, hmass⟩ := Fintype.exists_le_card_fiber_of_nsmul_le_card (f := color) weight
  let T := Finset.univ.filter fun L : G => color L = c
  have mass : κ * (V.card : ℝ)^2 ≤ T.card := hmass
  have hVpos : 0 < (V.card : ℝ) := by exact_mod_cast hm0.trans_le hn
  have hT : T.Nonempty := Finset.card_pos.mp (by
    exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < κ * (V.card : ℝ)^2) mass))
  obtain ⟨L₀,h₀⟩ := hT
  have pattern (L) (hL : L ∈ T) := (Finset.mem_filter.mp hL).2
  have hmono : StrictMono c.1 := by rw [← pattern L₀ h₀]; exact increasing L₀
  let X (i : Fin 4) := T.image fun L => (pt L i).val
  refine ⟨t, X, c.2, ?_, ?_, ?_, T.image Subtype.val, ?_, ?_, ?_⟩
  · intro i x hx
    obtain ⟨L, _, rfl⟩ := Finset.mem_image.mp hx
    exact (pt L i).prop
  · intro x hx
    obtain ⟨L,hL,rfl⟩ := Finset.mem_image.mp hx
    rw [← pattern L hL]
    exact hk L
  · intro i j hij x hx y hy
    obtain ⟨L,hL,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨M,hM,rfl⟩ := Finset.mem_image.mp hy
    have eh (U) (hU : U ∈ T) (a : Fin 4) : b (pt U a) = c.1 a :=
      congrArg (fun z : C => z.1 a) (pattern U hU)
    have hb : b (pt L i) < b (pt M j) := by rw [eh L hL, eh M hM]; exact hmono hij
    have hr : r (pt L i) < r (pt M j) := by
      by_contra! hn'
      exact hb.not_ge (Nat.div_le_div_right hn')
    exact rank.lt_iff_lt.mp (show rank ⟨pt L i, Finset.mem_univ _⟩ <
      rank ⟨pt M j, Finset.mem_univ _⟩ from hr)
  · intro L hL
    obtain ⟨M, _, rfl⟩ := Finset.mem_image.mp hL
    exact (good M).1
  · rwa [Finset.card_image_of_injective _ Subtype.val_injective]
  · intro L hL i
    obtain ⟨M,hM,rfl⟩ := Finset.mem_image.mp hL
    exact ⟨_, Finset.mem_image_of_mem _ hM, onLine M i⟩
