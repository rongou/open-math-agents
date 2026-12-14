import OMAReductions.R_Erdos101_erdos_101_R5_H2_R4_H2_R2
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Combinatorics.Pigeonhole

/-! Localize four-point lines by sorting a separating projection into rank blocks. -/

open EuclideanGeometry
open scoped Classical
open OMA.R_Erdos101_erdos_101_R5 (four_points line_through)

private lemma ranked (V : Finset ℝ²) :
    ∃ f : ℝ² →ₗ[ℝ] ℝ, ∃ r : ℝ² → ℕ, Set.InjOn r V ∧
      (∀ x ∈ V, r x < V.card) ∧ ∀ x ∈ V, ∀ y ∈ V, r x < r y → f x < f y := by
  classical
  let I := {p : V × V // p.1 ≠ p.2}
  obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ)
    (fun i : I => (i.1.1 : ℝ²) - i.1.2)
    (fun i => sub_ne_zero.mpr (fun h => i.2 (Subtype.ext h)))
  have inj : Set.InjOn f V := by
    intro x hx y hy he
    by_contra hn
    exact hf ⟨(⟨x,hx⟩,⟨y,hy⟩), fun h => hn (congrArg Subtype.val h)⟩
      (by simpa only [map_sub, sub_eq_zero] using he)
  let T := V.image f
  let e := T.orderIsoOfFin (Finset.card_image_of_injOn inj)
  let a (x : ℝ²) (hx : x ∈ V) : T := ⟨f x, Finset.mem_image_of_mem _ hx⟩
  let r (x : ℝ²) := if h : x ∈ V then (e.symm (a x h)).val else 0
  refine ⟨f, r, ?_, ?_, ?_⟩
  · intro x hx y hy he
    change x ∈ V at hx
    change y ∈ V at hy
    simp only [r, dif_pos hx, dif_pos hy] at he
    exact inj hx hy (congrArg Subtype.val (e.symm.injective (Fin.ext he)))
  · intro x hx
    simpa [r, hx] using (e.symm (a x hx)).isLt
  · intro x hx y hy he
    simp only [r, dif_pos hx, dif_pos hy] at he
    exact e.symm.lt_iff_lt.mp (show e.symm (a x hx) < e.symm (a y hy) from he)

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R4_H2_R2.H1 := by
  classical
  intro δ hδ
  obtain ⟨k, hk⟩ := exists_nat_gt (4 / δ)
  have hkpos : 0 < k := by exact_mod_cast (lt_trans (by positivity : 0 < 4 / δ) hk)
  have hconst := (div_lt_iff₀ hδ).mp hk
  let ε := δ / (2 * (k : ℝ)^4)
  have hε : 0 < ε := by dsimp [ε]; positivity
  refine ⟨ε, hε, k, ?_⟩
  intro V hn F hF hd
  obtain ⟨f, r, hr, hrlt, hord⟩ := ranked V
  let m := V.card / k + 1
  have hm : 0 < m := Nat.succ_pos _
  have hnlt : V.card < k * m := by
    have := Nat.lt_mul_div_succ V.card hkpos
    simpa [m, Nat.mul_comm] using this
  let b (x : ℝ²) : Fin k := if h : r x / m < k then ⟨_, h⟩ else ⟨0, hkpos⟩
  have hb x (hx : x ∈ V) : (b x).val = r x / m := by
    simp [b, (Nat.div_lt_iff_lt_mul hm).mpr ((hrlt x hx).trans hnlt)]
  let T (L : AffineSubspace ℝ ℝ²) := V.filter (fun x => x ∈ L)
  let A := F.filter (fun L => Set.InjOn b (T L))
  let B := F \ A
  have pair (L) (h : L ∈ B) : ∃ x ∈ T L, ∃ y ∈ T L, b x = b y ∧ x ≠ y := by
    have hh := Finset.mem_sdiff.mp h
    by_contra! hn'
    exact hh.2 (Finset.mem_filter.mpr ⟨hh.1, fun _ hx _ hy he => hn' _ hx _ hy he⟩)
  choose x hx y hy he hne using pair
  let code (L : B) : V × Fin m :=
    (⟨x L L.2, (Finset.mem_filter.mp (hx L L.2)).1⟩,
      ⟨r (y L L.2) % m, Nat.mod_lt _ hm⟩)
  have ci : Function.Injective code := by
    intro L M eqc
    have ex : x L L.2 = x M M.2 := congrArg (fun z : V × Fin m => z.1.val) eqc
    have em := congrArg (fun z : V × Fin m => z.2.val) eqc
    change r (y L L.2) % m = r (y M M.2) % m at em
    have hyL := Finset.mem_filter.mp (hy L L.2)
    have hyM := Finset.mem_filter.mp (hy M M.2)
    have ed := congrArg Fin.val ((he L L.2).symm.trans ((congrArg b ex).trans (he M M.2)))
    rw [hb _ hyL.1, hb _ hyM.1] at ed
    have er := Nat.mod_add_div (r (y L L.2)) m
    rw [em, ed, Nat.mod_add_div] at er
    have ey := hr hyL.1 hyM.1 er.symm
    apply Subtype.ext
    rw [← line_through (hF _ (Finset.mem_sdiff.mp L.2).1)
      (Finset.mem_filter.mp (hx L L.2)).2 hyL.2 (hne L L.2), ex, ey]
    exact line_through (hF _ (Finset.mem_sdiff.mp M.2).1)
      (Finset.mem_filter.mp (hx M M.2)).2 hyM.2 (hne M M.2)
  have cb : B.card ≤ V.card * m := by simpa using Fintype.card_le_of_injective _ ci
  have cm : (m : ℝ) * k ≤ 2 * V.card := by
    have h : m * k ≤ 2 * V.card := by
      dsimp [m]; rw [Nat.add_mul, Nat.one_mul]
      have := Nat.div_mul_le_self V.card k
      omega
    exact_mod_cast h
  have cm' : (m : ℝ) ≤ δ * V.card / 2 := by
    apply le_of_mul_le_mul_right (a := (k : ℝ)) _ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right hconst.le (Nat.cast_nonneg V.card)]
  have cba : B.card + A.card = F.card := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have ca : δ / 2 * (V.card : ℝ)^2 ≤ A.card := by
    have h₁ : (B.card : ℝ) ≤ V.card * (m : ℝ) := by exact_mod_cast cb
    have h₂ : (B.card : ℝ) + A.card = F.card := by exact_mod_cast cba
    nlinarith [mul_le_mul_of_nonneg_left cm' (Nat.cast_nonneg V.card)]
  have pattern (L) (hL : L ∈ A) : ∃ t : Fin 4 → Fin k, StrictMono t ∧
      ∀ i, ∃ z ∈ T L, b z = t i := by
    obtain ⟨hl, hi⟩ := Finset.mem_filter.mp hL
    have hc : ((T L).image b).card = 4 :=
      (Finset.card_image_of_injOn hi).trans (four_points (hF L hl))
    let e := ((T L).image b).orderEmbOfFin hc
    exact ⟨e, e.strictMono, fun i => Finset.mem_image.mp (Finset.orderEmbOfFin_mem _ _ i)⟩
  choose t ht hp using pattern
  let key L := if h : L ∈ A then t L h else fun _ => (⟨0, hkpos⟩ : Fin k)
  let d := ε * (V.card : ℝ)^2
  have cost : ((Finset.univ : Finset (Fin 4 → Fin k)).card : ℝ) * d ≤ A.card := by
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    dsimp [d, ε]
    calc
      _ = δ / 2 * (V.card : ℝ)^2 := by field_simp
      _ ≤ _ := ca
  have : Nonempty (Fin k) := ⟨⟨0,hkpos⟩⟩
  obtain ⟨s, _, hs⟩ := Finset.exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum
    (s := A) (t := Finset.univ) (f := key) (w := fun _ => (1 : ℝ)) (b := d)
    (fun _ _ => Finset.mem_univ _) Finset.univ_nonempty (by simpa [nsmul_eq_mul] using cost)
  let G := A.filter (fun L => key L = s)
  have hg : d ≤ G.card := by simpa [G] using hs
  have hdpos : 0 < d := by
    have hV : 0 < V.card := hkpos.trans_le hn
    dsimp [d]
    positivity
  obtain ⟨L₀, h₀⟩ := Finset.card_pos.mp (show 0 < G.card by exact_mod_cast hdpos.trans_le hg)
  have spec L (hL : L ∈ G) : StrictMono s ∧ ∀ i, ∃ z ∈ T L, b z = s i := by
    obtain ⟨ha, heq⟩ := Finset.mem_filter.mp hL
    simpa only [← heq, key, dif_pos ha] using And.intro (ht L ha) (hp L ha)
  have mono := (spec L₀ h₀).1
  let S (i : Fin 4) := V.filter (fun z => b z = s i)
  refine ⟨S, f, fun _ => Finset.filter_subset _ _, ?_, G, ?_, hg, ?_⟩
  · intro i j hij u hu v hv
    obtain ⟨hu', heu⟩ := Finset.mem_filter.mp hu
    obtain ⟨hv', hev⟩ := Finset.mem_filter.mp hv
    apply hord u hu' v hv'
    have h : (b u).val < (b v).val := by rw [heu, hev]; exact mono hij
    rw [hb _ hu', hb _ hv'] at h
    exact lt_of_not_ge (fun hn' => h.not_ge (Nat.div_le_div_right hn'))
  · exact (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  · choose z hz hbz using fun L (hL : L ∈ G) => (spec L hL).2
    refine ⟨fun i L => if h : L ∈ G then z L h i else 0, ?_⟩
    intro L hL i
    simp only [dif_pos hL]
    have h := Finset.mem_filter.mp (hz L hL i)
    exact ⟨Finset.mem_filter.mpr ⟨h.1, hbz L hL i⟩, h.2⟩
