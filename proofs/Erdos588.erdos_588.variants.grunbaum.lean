import FormalConjectures.ErdosProblems.«588»

/-!
A fixed-dimension layered lattice-sphere construction (after Solymosi and Stojaković)
gives `f_k(n) ≫_k n^(5/3)`, which immediately implies Grünbaum's bound `n^(1 + 1/(k-2))`
for all `k ≥ 4`.
-/

open Set Finset EuclideanGeometry
open scoped Affine EuclideanGeometry

namespace LayeredGridShort

private lemma sep_form {D : ℕ} (S : Finset (Fin D → ℝ)) (hs : ∀ v ∈ S, v ≠ 0) :
    ∃ g : (Fin D → ℝ) →ₗ[ℝ] ℝ, ∀ v ∈ S, g v ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert w S _ ih =>
    obtain ⟨g, hg⟩ := ih fun v hv => hs v (mem_insert_of_mem hv)
    obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
      by_contra! h; exact hs w (mem_insert_self _ _) (funext h)
    obtain ⟨t, ht⟩ := ((insert w S).image fun v => -g v / v i).finite_toSet.exists_notMem
    refine ⟨g + t • LinearMap.proj i, fun v hv hz => ?_⟩
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul] at hz
    by_cases h0 : v i = 0
    · exact hg v ((mem_insert.mp hv).resolve_left fun h => hi (h ▸ h0)) (by simpa [h0] using hz)
    · exact ht (mem_coe.mpr (mem_image.mpr ⟨v, hv, ((eq_div_iff h0).mpr (by linarith)).symm⟩))

private lemma exists_proj {D : ℕ} (T : Finset (Fin D → ℝ)) :
    ∃ F : (Fin D → ℝ) →ₗ[ℝ] ℝ², Set.InjOn F T ∧
      ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, a ≠ b → F c ∈ line[ℝ, F a, F b] → c ∈ line[ℝ, a, b] := by
  classical
  let diff := ((T ×ˢ T).image fun ab => ab.2 - ab.1).filter (· ≠ 0)
  obtain ⟨f, hf⟩ := sep_form diff fun v hv => (mem_filter.mp hv).2
  have hf' {a b} (ha : a ∈ T) (hb : b ∈ T) (hne : a ≠ b) : f (b - a) ≠ 0 :=
    hf _ (mem_filter.mpr ⟨mem_image.mpr ⟨(a, b), mem_product.mpr ⟨ha, hb⟩, rfl⟩,
      sub_ne_zero.mpr hne.symm⟩)
  let wedge (p : (Fin D → ℝ) × (Fin D → ℝ) × (Fin D → ℝ)) :=
    f (p.2.1 - p.1) • (p.2.2 - p.1) - f (p.2.2 - p.1) • (p.2.1 - p.1)
  let W := ((T ×ˢ (T ×ˢ T)).image wedge).filter (· ≠ 0)
  obtain ⟨g, hg⟩ := sep_form W fun v hv => (mem_filter.mp hv).2
  let F : (Fin D → ℝ) →ₗ[ℝ] ℝ² :=
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toLinearMap ∘ₗ LinearMap.pi ![f, g]
  have hF0 (x) : F x 0 = f x := rfl
  have hF1 (x) : F x 1 = g x := rfl
  refine ⟨F, fun a ha b hb he => ?_, fun a ha b hb c hc hab hline => ?_⟩
  · by_contra hne
    exact hf' ha hb hne (by rw [map_sub, sub_eq_zero]; exact congrArg (fun p : ℝ² => p 0) he.symm)
  · obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hline
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at hr
    have hV : F (c - a) = r • F (b - a) := by rw [map_sub, map_sub, ← hr, add_sub_cancel_right]
    have h1 : f (c - a) = r * f (b - a) := by simpa [hF0] using congrArg (fun p : ℝ² => p 0) hV
    have h2 : g (c - a) = r * g (b - a) := by simpa [hF1] using congrArg (fun p : ℝ² => p 1) hV
    have hw : wedge (a, b, c) = 0 := by
      by_contra hne
      apply hg _ (mem_filter.mpr ⟨mem_image.mpr ⟨(a, b, c),
        mem_product.mpr ⟨ha, mem_product.mpr ⟨hb, hc⟩⟩, rfl⟩, hne⟩)
      dsimp [wedge]; rw [map_sub, map_smul, map_smul, h1, h2]; simp only [smul_eq_mul]; ring
    have hz : f (b - a) • ((c - a) - r • (b - a)) = 0 := by
      rw [smul_sub, smul_smul, mul_comm (f (b - a)), ← h1]; exact hw
    have hv : c - a = r • (b - a) :=
      sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left (hf' ha hb hab))
    exact mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨r, by
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, ← hv, sub_add_cancel]⟩

private lemma lines_sub_pairs (k : ℕ) (S : Set ℝ²) :
    linesWithPointsFor k S ⊆ (fun pq : ℝ² × ℝ² => line[ℝ, pq.1, pq.2]) '' (S ×ˢ S) := by
  rintro L ⟨⟨x, hx, y, hy, -, rfl⟩, -⟩; exact ⟨(x, y), ⟨hx, hy⟩, rfl⟩

private lemma max_lower {k n : ℕ} {S : Set ℝ²} (hf : S.Finite) (hc : S.ncard = n)
    (hnc : NonCollinearFor (k + 1) S) :
    (linesWithPointsFor k S).ncard ≤ Erdos588.numLinesWithPointsMax k n := by
  refine le_csSup ⟨n ^ 2, ?_⟩ ⟨S, hc, hf, hnc, rfl⟩
  rintro _ ⟨T, hTc, hTf, -, rfl⟩
  have hp := hTf.prod hTf
  calc (linesWithPointsFor k T).ncard
      ≤ ((fun pq : ℝ² × ℝ² => line[ℝ, pq.1, pq.2]) '' (T ×ˢ T)).ncard :=
        Set.ncard_le_ncard (lines_sub_pairs k T) (hp.image _)
    _ ≤ (T ×ˢ T).ncard := Set.ncard_image_le hp
    _ = n ^ 2 := by simp [Set.ncard_prod, hTc, pow_two]

private noncomputable def sqSum {D : ℕ} (p : Fin D → ℝ) : ℝ := ∑ i, p i ^ 2

private lemma line_coord_inj {D : ℕ} {p q : Fin D → ℝ} (i : Fin D) (hpq : p i ≠ q i) :
    Set.InjOn (fun r => r i) (line[ℝ, p, q] : Set (Fin D → ℝ)) := by
  intro r hr s hs heq
  obtain ⟨a, hra⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hr
  obtain ⟨b, hsb⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hs
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at hra hsb
  have h1 : a * (q i - p i) + p i = r i := congrFun hra i
  have h2 : b * (q i - p i) + p i = s i := congrFun hsb i
  have hab : a = b := mul_right_cancel₀ (sub_ne_zero.mpr hpq.symm) (by linarith)
  rw [← hra, ← hsb, hab]

private lemma sphere_line_endpoints {D : ℕ} {p q r : Fin D → ℝ} (hpq : p ≠ q)
    (hq : sqSum q = sqSum p) (hr : sqSum r = sqSum p) (hl : r ∈ line[ℝ, p, q]) :
    r = p ∨ r = q := by
  obtain ⟨a, ha⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hl
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at ha
  have hcombo : sqSum (a • (q - p) + p) =
      (1 - a) * sqSum p + a * sqSum q - a * (1 - a) * sqSum (q - p) := by
    simp only [sqSum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hpos : 0 < sqSum (q - p) := by
    obtain ⟨i, hi⟩ : ∃ i, p i ≠ q i := by by_contra! h; exact hpq (funext h)
    exact lt_of_lt_of_le (sq_pos_of_ne_zero (sub_ne_zero.mpr hi.symm))
      (Finset.single_le_sum (fun j _ => sq_nonneg ((q - p) j)) (mem_univ i))
  rw [ha, hq, hr] at hcombo
  have hz : a * (1 - a) = 0 := (mul_eq_zero.mp (by nlinarith)).resolve_right hpos.ne'
  rcases mul_eq_zero.mp hz with rfl | h1
  · left; simpa using ha.symm
  · right
    have he : a = 1 := by linarith
    simpa [he] using ha.symm

private lemma extend_many {k : ℕ} (hk : 2 ≤ k) (e : ℕ) (S : Set ℝ²)
    (hS : S.Finite) (hnc : NonCollinearFor (k + 1) S) :
    ∃ T : Set ℝ², T.Finite ∧ T.ncard = S.ncard + e ∧ NonCollinearFor (k + 1) T ∧
      linesWithPointsFor k S ⊆ linesWithPointsFor k T := by
  induction e generalizing S with
  | zero => exact ⟨S, hS, by simp, hnc, Subset.rfl⟩
  | succ e ih =>
    obtain ⟨x, hx⟩ := (hS.image fun p : ℝ² => p 0).exists_notMem
    obtain ⟨y, hy⟩ := ((hS.prod hS).image fun uv : ℝ² × ℝ² =>
      uv.1 1 + (x - uv.1 0) / (uv.2 0 - uv.1 0) * (uv.2 1 - uv.1 1)).exists_notMem
    let p : ℝ² := WithLp.toLp 2 ![x, y]
    have hp : p ∉ S := fun h => hx ⟨p, h, rfl⟩
    have hoff : ∀ u ∈ S, ∀ v ∈ S, p ∉ line[ℝ, u, v] := by
      intro u hu v hv hl
      obtain ⟨a, ha⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hl
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at ha
      have h0 : a * (v 0 - u 0) + u 0 = x := congrArg (fun q : ℝ² => q 0) ha
      have h1 : a * (v 1 - u 1) + u 1 = y := congrArg (fun q : ℝ² => q 1) ha
      have hne : v 0 - u 0 ≠ 0 := fun h => hx ⟨u, hu, by simpa [h] using h0⟩
      have ha' : a = (x - u 0) / (v 0 - u 0) := (eq_div_iff hne).mpr (by linarith)
      exact hy ⟨(u, v), ⟨hu, hv⟩, by dsimp; rw [← ha']; linarith⟩
    have hnc' : NonCollinearFor (k + 1) (insert p S) := by
      intro A hA hAf hAc hcol
      by_cases hpa : p ∈ A
      · let _ : Finite (A \ {p} : Set ℝ²) := (hAf.subset Set.sdiff_subset).to_subtype
        have hc : (A \ {p}).ncard = k := by rw [ncard_sdiff_singleton_of_mem hpa, hAc]; omega
        obtain ⟨u, hu, v, hv, huv⟩ := one_lt_ncard_iff_nontrivial.mp (by omega : 1 < (A \ {p}).ncard)
        have hBS : A \ {p} ⊆ S := fun q hq => (mem_insert_iff.mp (hA hq.1)).resolve_left hq.2
        exact hoff u (hBS hu) v (hBS hv) (hcol.mem_affineSpan_of_mem_of_ne hu.1 hv.1 hpa huv)
      · exact hnc A (fun q hq => (mem_insert_iff.mp (hA hq)).resolve_left fun h => hpa (h ▸ hq))
          hAf hAc hcol
    have hsub : linesWithPointsFor k S ⊆ linesWithPointsFor k (insert p S) := by
      rintro L ⟨⟨u, hu, v, hv, huv, rfl⟩, hc⟩
      refine ⟨⟨u, mem_insert_of_mem _ hu, v, mem_insert_of_mem _ hv, huv, rfl⟩, ?_⟩
      convert hc using 2
      ext q; simp only [mem_inter_iff, mem_insert_iff]
      exact ⟨fun ⟨hq, h⟩ => ⟨hq, h.resolve_left fun h => hoff u hu v hv (h ▸ hq)⟩,
        fun ⟨hq, h⟩ => ⟨hq, Or.inr h⟩⟩
    obtain ⟨U, hU, hUc, hUnc, hTU⟩ := ih (insert p S) (hS.insert p) hnc'
    exact ⟨U, hU, by rw [hUc, ncard_insert_of_notMem hp hS]; omega, hUnc, hsub.trans hTU⟩

private lemma largest_fiber {α : Type*} (A : Finset α) (f : α → ℕ) {C : ℕ}
    (hC : 0 < C) (hr : ∀ a ∈ A, f a < C) :
    ∃ b, A.card ≤ C * (A.filter fun a => f a = b).card := by
  classical
  obtain ⟨b, _, hb⟩ := Finset.exists_max_image (Finset.range C)
    (fun b => (A.filter fun a => f a = b).card) (Finset.nonempty_range_iff.mpr hC.ne')
  refine ⟨b, ?_⟩
  calc A.card = (A.filter fun a => f a ∈ Finset.range C).card := by
        rw [Finset.filter_true_of_mem fun a ha => Finset.mem_range.mpr (hr a ha)]
    _ = ∑ j ∈ Finset.range C, (A.filter fun a => f a = j).card :=
        (Finset.sum_card_fiberwise_eq_card_filter _ _ _).symm
    _ ≤ ∑ _j ∈ Finset.range C, (A.filter fun a => f a = b).card := Finset.sum_le_sum hb
    _ = C * (A.filter fun a => f a = b).card := by simp

private lemma rich_pairs {d M : ℕ} (hd : 3 ≤ d) (hM : 0 < M) :
    ∃ (R D : ℕ) (P : Finset ((Fin d → Fin M) × (Fin d → Fin M))),
      (∀ p ∈ P, (∑ j, (p.1 j).val ^ 2) = R ∧ (∑ j, (p.2 j).val ^ 2) = R ∧
        (∑ j, (p.1 j).val * (p.2 j).val) = D) ∧
      M ^ (2 * d - 6) ≤ d ^ 3 * P.card := by
  classical
  let C := d * M ^ 2
  have hC : 0 < C := by positivity
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  have hdot (x y : Fin d → Fin M) : ∑ j, (x j).val * (y j).val < C := by
    calc ∑ j, (x j).val * (y j).val < ∑ _j : Fin d, M ^ 2 :=
          Finset.sum_lt_sum_of_nonempty hne fun j _ => by
            have := (x j).isLt; have := (y j).isLt; nlinarith
      _ = C := by simp [C]
  obtain ⟨R, hR⟩ := largest_fiber (Finset.univ : Finset (Fin d → Fin M))
    (fun x => ∑ j, (x j).val ^ 2) hC fun x _ => by simpa only [pow_two] using hdot x x
  let S := (Finset.univ : Finset (Fin d → Fin M)).filter fun x => ∑ j, (x j).val ^ 2 = R
  have hS : M ^ d ≤ C * S.card := by simpa [S] using hR
  obtain ⟨D, hD⟩ := largest_fiber (S ×ˢ S) (fun p => ∑ j, (p.1 j).val * (p.2 j).val) hC
    fun p _ => hdot p.1 p.2
  let P := (S ×ˢ S).filter fun p => ∑ j, (p.1 j).val * (p.2 j).val = D
  have hP : S.card ^ 2 ≤ C * P.card := by simpa [P, pow_two] using hD
  refine ⟨R, D, P, fun p hp => ?_, ?_⟩
  · obtain ⟨hpr, hdp⟩ := mem_filter.mp hp
    obtain ⟨h1, h2⟩ := mem_product.mp hpr
    exact ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2, hdp⟩
  · have hmul : M ^ 6 * M ^ (2 * d - 6) ≤ M ^ 6 * (d ^ 3 * P.card) := by
      calc M ^ 6 * M ^ (2 * d - 6) = (M ^ d) ^ 2 := by
            rw [← pow_add, ← pow_mul]; congr 1; omega
        _ ≤ (C * S.card) ^ 2 := Nat.pow_le_pow_left hS 2
        _ = C ^ 2 * S.card ^ 2 := mul_pow _ _ _
        _ ≤ C ^ 2 * (C * P.card) := Nat.mul_le_mul_left _ hP
        _ = M ^ 6 * (d ^ 3 * P.card) := by simp only [C]; ring
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)

theorem high_dimensional_lower (d M k n : ℕ) (hd : 3 ≤ d) (hM : 0 < M) (hk : 2 ≤ k)
    (hN : (k * M) ^ (d + 1) ≤ n) :
    M ^ (2 * d - 6) ≤ d ^ 3 * Erdos588.numLinesWithPointsMax k n := by
  classical
  obtain ⟨R, D, P, hP, hcount⟩ := rich_pairs hd hM
  let pt (i : Fin k) (p : (Fin d → Fin M) × (Fin d → Fin M)) : Fin (d + 1) → ℝ :=
    Fin.cons (i.val : ℝ) fun j =>
      (((k - 1 : ℕ) : ℝ) - i.val) * (p.1 j).val + (i.val : ℝ) * (p.2 j).val
  let T := ((Finset.univ : Finset (Fin k)) ×ˢ P).image fun ip => pt ip.1 ip.2
  obtain ⟨F, hFinj, hreflect⟩ := exists_proj T
  let S : Set ℝ² := F '' (T : Set (Fin (d + 1) → ℝ))
  have hS : S.Finite := T.finite_toSet.image F
  have hmem {i p} (hp : p ∈ P) : pt i p ∈ T :=
    mem_image.mpr ⟨(i, p), mem_product.mpr ⟨mem_univ _, hp⟩, rfl⟩
  have hnorm {i p} (hp : p ∈ P) :
      sqSum (pt i p) = (i.val : ℝ) ^ 2 + (((k - 1 : ℕ) : ℝ) - i.val) ^ 2 * R +
        (i.val : ℝ) ^ 2 * R + 2 * (((k - 1 : ℕ) : ℝ) - i.val) * i.val * D := by
    obtain ⟨h1, h2, h3⟩ := hP p hp
    have e1 : ∑ j, ((p.1 j).val : ℝ) ^ 2 = R := by exact_mod_cast h1
    have e2 : ∑ j, ((p.2 j).val : ℝ) ^ 2 = R := by exact_mod_cast h2
    have e3 : ∑ j, ((p.1 j).val : ℝ) * (p.2 j).val = D := by exact_mod_cast h3
    rw [sqSum, Fin.sum_univ_succ]
    simp only [pt, Fin.cons_zero, Fin.cons_succ]
    set a := ((k - 1 : ℕ) : ℝ) - i.val
    set b := (i.val : ℝ)
    have hs : ∑ j, (a * (p.1 j).val + b * (p.2 j).val) ^ 2 =
        a ^ 2 * (∑ j, ((p.1 j).val : ℝ) ^ 2) + b ^ 2 * (∑ j, ((p.2 j).val : ℝ) ^ 2) +
          2 * a * b * (∑ j, ((p.1 j).val : ℝ) * (p.2 j).val) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hs, e1, e2, e3]; ring
  have hsBound : ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
      (((line[ℝ, u, v] : AffineSubspace ℝ ℝ²) : Set ℝ²) ∩ S).ncard ≤ k := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
    have hab : a ≠ b := fun h => hne (congrArg F h)
    let U : Set (Fin (d + 1) → ℝ) := {x | x ∈ (T : Set _) ∧ F x ∈ line[ℝ, F a, F b]}
    have hFU : F '' U = ((line[ℝ, F a, F b] : AffineSubspace ℝ ℝ²) : Set ℝ²) ∩ S := by
      ext z; constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨hx.2, ⟨x, hx.1, rfl⟩⟩
      · rintro ⟨hz, x, hx, rfl⟩; exact ⟨x, ⟨hx, hz⟩, rfl⟩
    rw [← hFU, (hFinj.mono fun _ hx => hx.1).ncard_image]
    have hline : ∀ x ∈ U, x ∈ line[ℝ, a, b] := fun x hx => hreflect a ha b hb x hx.1 hab hx.2
    by_cases h0 : a 0 = b 0
    · have hsub : U ⊆ {a, b} := fun x hx => by
        have hx0 : x 0 = a 0 := by
          obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (hline x hx)
          rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at ht
          simpa [← h0] using (congrFun ht 0).symm
        have hsq : ∀ y ∈ T, y 0 = a 0 → sqSum y = sqSum a := by
          intro y hy hy0
          obtain ⟨⟨iy, py⟩, hpy, rfl⟩ := mem_image.mp hy
          obtain ⟨⟨ia, pa⟩, hpa, rfl⟩ := mem_image.mp ha
          have hia : (iy.val : ℝ) = (ia.val : ℝ) := by simpa [pt] using hy0
          rw [hnorm (mem_product.mp hpy).2, hnorm (mem_product.mp hpa).2, hia]
        rcases sphere_line_endpoints hab (hsq b hb h0.symm) (hsq x hx.1 hx0) (hline x hx) with
          rfl | rfl <;> simp
      have h2 := Set.ncard_le_ncard hsub ((Set.finite_singleton b).insert a)
      rw [Set.ncard_pair hab] at h2; omega
    · have hinj0 : Set.InjOn (fun x => x 0) U := fun x hx y hy hxy =>
        line_coord_inj 0 h0 (hline x hx) (hline y hy) hxy
      have hmap : Set.MapsTo (fun x => x 0) U ((Nat.cast : ℕ → ℝ) '' Set.Iio k) := by
        intro x hx
        obtain ⟨⟨i, p⟩, _, rfl⟩ := mem_image.mp hx.1
        exact ⟨i.val, i.isLt, rfl⟩
      calc U.ncard ≤ ((Nat.cast : ℕ → ℝ) '' Set.Iio k).ncard :=
            Set.ncard_le_ncard_of_injOn _ hmap hinj0 ((Set.finite_Iio k).image _)
        _ ≤ (Set.Iio k).ncard := Set.ncard_image_le (Set.finite_Iio k)
        _ = k := by simp
  have hnc : NonCollinearFor (k + 1) S := by
    intro A hAS hAf hAc hcol
    let _ : Finite A := hAf.to_subtype
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_ncard_iff_nontrivial.mp (by omega : 1 < A.ncard)
    have hs : A ⊆ ((line[ℝ, x, y] : AffineSubspace ℝ ℝ²) : Set ℝ²) ∩ S :=
      fun a ha => ⟨hcol.mem_affineSpan_of_mem_of_ne hx hy ha hxy, hAS ha⟩
    have hc := Set.ncard_le_ncard hs (hS.subset Set.inter_subset_right)
    have hb := hsBound x (hAS hx) y (hAS hy) hxy
    omega
  let a₀ : Fin k := ⟨0, by omega⟩
  let a₁ : Fin k := ⟨k - 1, by omega⟩
  have hk1 : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - 1 by omega)
  have hcombo (p : (Fin d → Fin M) × (Fin d → Fin M)) (i : Fin k) :
      pt i p = ((i.val : ℝ) / ((k - 1 : ℕ) : ℝ)) • (pt a₁ p - pt a₀ p) + pt a₀ p := by
    funext j; refine Fin.cases ?_ (fun j => ?_) j
    · simp only [pt, a₀, a₁, Fin.cons_zero, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
        smul_eq_mul, Nat.cast_zero, sub_zero, add_zero]; field_simp [hk1.ne']
    · simp only [pt, a₀, a₁, Fin.cons_succ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
        smul_eq_mul, Nat.cast_zero, sub_zero, zero_mul, add_zero, sub_self, zero_add]
      field_simp [hk1.ne']; ring
  let pLine (p : (Fin d → Fin M) × (Fin d → Fin M)) : AffineSubspace ℝ ℝ² :=
    line[ℝ, F (pt a₀ p), F (pt a₁ p)]
  have honLine (p) (i : Fin k) : F (pt i p) ∈ pLine p :=
    mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨(i.val : ℝ) / ((k - 1 : ℕ) : ℝ), by
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, hcombo p i, map_add, map_smul, map_sub]⟩
  have hlines : Set.MapsTo pLine (P : Set _) (linesWithPointsFor k S) := by
    intro p hp
    have hs (i : Fin k) : F (pt i p) ∈ S := ⟨pt i p, hmem hp, rfl⟩
    have hne : F (pt a₀ p) ≠ F (pt a₁ p) := fun h => by
      have := congrFun (hFinj (hmem hp) (hmem hp) h) 0
      simp only [pt, a₀, a₁, Fin.cons_zero, Nat.cast_zero] at this; linarith
    refine ⟨⟨_, hs a₀, _, hs a₁, hne, rfl⟩, le_antisymm (hsBound _ (hs a₀) _ (hs a₁) hne) ?_⟩
    have hinjI : Function.Injective (fun i : Fin k => F (pt i p)) := fun i j h => Fin.ext <| by
      have := congrFun (hFinj (hmem hp) (hmem hp) h) 0
      simp only [pt, Fin.cons_zero] at this; exact_mod_cast this
    have hsub : Set.range (fun i : Fin k => F (pt i p)) ⊆
        ((pLine p : AffineSubspace ℝ ℝ²) : Set ℝ²) ∩ S := by
      rintro _ ⟨i, rfl⟩; exact ⟨honLine p i, hs i⟩
    calc k = (Set.range (fun i : Fin k => F (pt i p))).ncard := by
          rw [Set.ncard_range_of_injective hinjI]; simp
      _ ≤ _ := Set.ncard_le_ncard hsub (hS.subset Set.inter_subset_right)
  have hLineInj : Set.InjOn pLine (P : Set _) := by
    intro p hp q hq hEq
    have h0ne : pt a₀ p 0 ≠ pt a₁ p 0 := by
      simp only [pt, a₀, a₁, Fin.cons_zero, Nat.cast_zero]; exact hk1.ne
    have hne : pt a₀ p ≠ pt a₁ p := fun h => h0ne (congrFun h 0)
    have hptEq (i : Fin k) : pt i p = pt i q := by
      have hp' := hreflect _ (hmem hp) _ (hmem hp) _ (hmem hp) hne (honLine p i)
      have hq' := hreflect _ (hmem hp) _ (hmem hp) _ (hmem hq) hne (hEq ▸ honLine q i)
      exact line_coord_inj 0 h0ne hp' hq' rfl
    apply Prod.ext
    · funext j; apply Fin.ext
      have := congrFun (hptEq a₀) j.succ
      simp only [pt, a₀, Fin.cons_succ, Nat.cast_zero, sub_zero, zero_mul, add_zero] at this
      exact_mod_cast mul_left_cancel₀ hk1.ne' this
    · funext j; apply Fin.ext
      have := congrFun (hptEq a₁) j.succ
      simp only [pt, a₁, Fin.cons_succ, sub_self, zero_mul, zero_add] at this
      exact_mod_cast mul_left_cancel₀ hk1.ne' this
  have hTcard : T.card ≤ (k * M) ^ (d + 1) := by
    let box : Finset (Fin (d + 1) → ℝ) :=
      Fintype.piFinset fun _ => (Finset.range (k * M)).image (Nat.cast : ℕ → ℝ)
    have hsub : T ⊆ box := by
      intro x hx
      obtain ⟨⟨i, p⟩, _, rfl⟩ := mem_image.mp hx
      refine Fintype.mem_piFinset.mpr fun j => Fin.cases ?_ (fun j => ?_) j
      · exact mem_image.mpr ⟨i.val, mem_range.mpr
          (i.isLt.trans_le (by simpa using Nat.mul_le_mul_left k hM)), rfl⟩
      · refine mem_image.mpr ⟨(k - 1 - i.val) * (p.1 j).val + i.val * (p.2 j).val,
          mem_range.mpr ?_, ?_⟩
        · have hi : i.val ≤ k - 1 := by omega
          calc (k - 1 - i.val) * (p.1 j).val + i.val * (p.2 j).val
              ≤ (k - 1 - i.val) * M + i.val * M := Nat.add_le_add
                (Nat.mul_le_mul_left _ (p.1 j).isLt.le) (Nat.mul_le_mul_left _ (p.2 j).isLt.le)
            _ = (k - 1) * M := by rw [← Nat.add_mul, Nat.sub_add_cancel hi]
            _ < k * M := Nat.mul_lt_mul_of_pos_right (by omega) hM
        · simp [pt, Nat.cast_sub (show i.val ≤ k - 1 by omega)]
    calc T.card ≤ box.card := Finset.card_le_card hsub
      _ = ∏ _ : Fin (d + 1), ((Finset.range (k * M)).image (Nat.cast : ℕ → ℝ)).card :=
          Fintype.card_piFinset _
      _ ≤ ∏ _ : Fin (d + 1), (k * M) :=
          Finset.prod_le_prod' fun _ _ => Finset.card_image_le.trans (by simp)
      _ = (k * M) ^ (d + 1) := by simp
  have hsCard : S.ncard ≤ n := by
    rw [hFinj.ncard_image, Set.ncard_coe_finset]; exact hTcard.trans hN
  obtain ⟨U, hU, hUc, hUnc, hSU⟩ := extend_many hk (n - S.ncard) S hS hnc
  have hfinU : (linesWithPointsFor k U).Finite := ((hU.prod hU).image _).subset (lines_sub_pairs k U)
  have hLineCard : P.card ≤ (linesWithPointsFor k U).ncard := by
    rw [← Set.ncard_coe_finset P]
    exact Set.ncard_le_ncard_of_injOn pLine (fun p hp => hSU (hlines hp)) hLineInj hfinU
  exact hcount.trans (Nat.mul_le_mul_left _ (hLineCard.trans (max_lower hU (by omega) hUnc)))

theorem five_thirds_lower (k : ℕ) (hk : 2 ≤ k) :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop,
      c * (n : ℝ) ^ ((5 : ℝ) / 3) ≤ (Erdos588.numLinesWithPointsMax k n : ℝ) := by
  have hk0 : (0 : ℝ) < k := by positivity
  refine ⟨1 / ((2 * (k : ℝ)) ^ 40 * (23 : ℝ) ^ 3), by positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop ((2 * k) ^ 24)] with n hn
  have hn0 : (0 : ℝ) < n := by
    have : 0 < (2 * k) ^ 24 := by positivity
    exact_mod_cast this.trans_le hn
  set r := (n : ℝ) ^ ((1 : ℝ) / 24)
  have hr24 : r ^ 24 = (n : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have hr2k : 2 * (k : ℝ) ≤ r := by
    refine le_of_pow_le_pow_left₀ (by norm_num : 24 ≠ 0) (by positivity) ?_
    rw [hr24]; exact_mod_cast hn
  set M := ⌊r / (k : ℝ)⌋₊
  have h2 : 2 ≤ r / (k : ℝ) := (le_div_iff₀ hk0).mpr hr2k
  have hM : 0 < M := Nat.le_floor (by norm_num; linarith)
  have hMlo : r / (2 * (k : ℝ)) ≤ M := by
    have := Nat.lt_floor_add_one (r / (k : ℝ)); change r / (k : ℝ) < (M : ℝ) + 1 at this
    rw [mul_comm 2, ← div_div]; linarith
  have hN : (k * M) ^ 24 ≤ n := by
    have h1 : (k : ℝ) * M ≤ r := by rw [mul_comm]; exact (le_div_iff₀ hk0).mp (Nat.floor_le (by positivity))
    have h2 : ((k : ℝ) * M) ^ 24 ≤ n := by
      calc ((k : ℝ) * M) ^ 24 ≤ r ^ 24 := pow_le_pow_left₀ (by positivity) h1 24
        _ = n := hr24
    exact_mod_cast h2
  have hraw : (M : ℝ) ^ 40 ≤ (23 : ℝ) ^ 3 * (Erdos588.numLinesWithPointsMax k n : ℝ) := by
    exact_mod_cast high_dimensional_lower 23 M k n (by omega) hM hk hN
  have hr40 : r ^ 40 = (n : ℝ) ^ ((5 : ℝ) / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have hpow : (r / (2 * (k : ℝ))) ^ 40 ≤ (M : ℝ) ^ 40 := pow_le_pow_left₀ (by positivity) hMlo 40
  rw [div_pow, hr40, div_le_iff₀ (by positivity)] at hpow
  rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
  have hraw' := mul_le_mul_of_nonneg_left hraw (show (0 : ℝ) ≤ (2 * (k : ℝ)) ^ 40 by positivity)
  linarith

end LayeredGridShort

theorem OMA.solution : type_of% @Erdos588.erdos_588.variants.grunbaum := by
  intro k hk
  obtain ⟨c, hc, h53⟩ := LayeredGridShort.five_thirds_lower k (by omega)
  refine ⟨c, hc, ?_⟩
  filter_upwards [h53, Filter.eventually_ge_atTop 1] with n hn h1n
  have hexp : 1 + 1 / ((k : ℝ) - 2) ≤ (5 : ℝ) / 3 := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) - 2 := by
      have : (4 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have : 1 / ((k : ℝ) - 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hk2
    linarith
  exact le_trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h1n) hexp) hc.le) hn
