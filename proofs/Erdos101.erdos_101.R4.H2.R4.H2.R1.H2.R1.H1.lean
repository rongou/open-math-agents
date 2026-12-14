import OMAReductions.R_Erdos101_erdos_101_R4_H2_R4_H2_R1_H2_R1
/-! The finite two-pencil chart. The determinant criteria for real lines are adapted from the upstream
Erdos101.erdos_101.R7 reduction. The two affine-chart coordinates record the pencils of the two apices. -/
namespace TwoPencil
open EuclideanGeometry Finset
open scoped Classical
noncomputable section
lemma r2_ext {p q : ℝ²} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma lineMap_coord (a b : ℝ²) (r : ℝ) (i : Fin 2) :
    (AffineMap.lineMap a b r) i = r * (b i - a i) + a i := by
  rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]
  simp [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]

lemma collinear_triple_iff_det_zero (p q r : ℝ²) :
    Collinear ℝ ({p, q, r} : Set ℝ²) ↔
      (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0) = 0 := by
  constructor
  · intro hcol
    rw [collinear_iff_of_mem (Set.mem_insert p _)] at hcol
    obtain ⟨v, hv⟩ := hcol
    obtain ⟨rq, hrq⟩ := hv q (Set.mem_insert_of_mem p (Set.mem_insert q _))
    obtain ⟨rr, hrr⟩ := hv r
      (Set.mem_insert_of_mem p (Set.mem_insert_of_mem q (Set.mem_singleton r)))
    have hq0 : q 0 - p 0 = rq * v 0 := by
      have h := congrArg (fun x : ℝ² => x 0) hrq
      simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h
      linarith
    have hq1 : q 1 - p 1 = rq * v 1 := by
      have h := congrArg (fun x : ℝ² => x 1) hrq
      simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h
      linarith
    have hr0 : r 0 - p 0 = rr * v 0 := by
      have h := congrArg (fun x : ℝ² => x 0) hrr
      simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h
      linarith
    have hr1 : r 1 - p 1 = rr * v 1 := by
      have h := congrArg (fun x : ℝ² => x 1) hrr
      simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h
      linarith
    rw [hq0, hq1, hr0, hr1]
    ring
  · intro hdet
    by_cases hpq : p = q
    · subst hpq
      rw [collinear_iff_of_mem (Set.mem_insert p _)]
      refine ⟨r -ᵥ p, ?_⟩
      intro x hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
    · rw [collinear_iff_of_mem (Set.mem_insert p _)]
      refine ⟨q -ᵥ p, ?_⟩
      intro x hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · by_cases hdx : q 0 - p 0 ≠ 0
        · refine ⟨(x 0 - p 0) / (q 0 - p 0), ?_⟩
          apply r2_ext
          · simp only [vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
              smul_eq_mul]
            field_simp [hdx]
            ring
          · simp only [vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
              smul_eq_mul]
            field_simp [hdx]
            linarith
        · push Not at hdx
          have hdy : q 1 - p 1 ≠ 0 := by
            intro hdy0
            apply hpq
            apply r2_ext <;> linarith
          refine ⟨(x 1 - p 1) / (q 1 - p 1), ?_⟩
          apply r2_ext
          · simp only [vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
              smul_eq_mul]
            rw [hdx]
            have hx0 : x 0 - p 0 = 0 := by
              have hmul : (q 1 - p 1) * (x 0 - p 0) = 0 := by
                rw [hdx] at hdet
                linarith
              exact (mul_eq_zero.mp hmul).resolve_left hdy
            linarith
          · simp only [vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
              smul_eq_mul]
            field_simp [hdy]
            ring

lemma mem_line_iff_collinear_triple {a b p : ℝ²} (hab : a ≠ b) :
    p ∈ line[ℝ, a, b] ↔ Collinear ℝ ({a, b, p} : Set ℝ²) := by
  constructor
  · exact collinear_triple_of_mem_affineSpan_pair
      (left_mem_affineSpan_pair ..) (right_mem_affineSpan_pair ..)
  · intro h
    exact h.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hab

def det (a b p : ℝ²) := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
def dot (a b p : ℝ²) := (b 0-a 0)*(p 0-a 0) + (b 1-a 1)*(p 1-a 1)
def chart (a b p : ℝ²) : ℝ × ℝ :=
  (dot a b p / det a b p, (dot a b p-dot a b b) / det a b p)
def area (x y z : ℝ × ℝ) := (y.1-x.1)*(z.2-x.2)-(y.2-x.2)*(z.1-x.1)

lemma line_det {a b p : ℝ²} (h : a ≠ b) : p ∈ line[ℝ,a,b] ↔ det a b p = 0 :=
  (mem_line_iff_collinear_triple h).trans (collinear_triple_iff_det_zero ..)

lemma dot_ne {a b : ℝ²} (hne : a ≠ b) : dot a b b ≠ 0 := by
  intro h
  have sum : (b 0 - a 0)^2 + (b 1 - a 1)^2 = 0 := by
    simpa [dot, pow_two] using h
  obtain ⟨hx,hy⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp sum
  exact hne (r2_ext (by linarith [sq_eq_zero_iff.mp hx]) (by linarith [sq_eq_zero_iff.mp hy]))

variable {a b p q r : ℝ²}

lemma pencil_x (hab : a ≠ b) (hp : det a b p ≠ 0) (hq : det a b q ≠ 0) :
    (chart a b p).1 = (chart a b q).1 ↔ det a p q = 0 := by
  change _ / _ = _ / _ ↔ _
  rw [div_eq_div_iff hp hq, ← sub_eq_zero]
  have h : dot a b p * det a b q - dot a b q * det a b p = dot a b b * det a p q := by
    unfold dot det
    ring
  rw [h, mul_eq_zero, or_iff_right (dot_ne hab)]

lemma pencil_y (hab : a ≠ b) (hp : det a b p ≠ 0) (hq : det a b q ≠ 0) :
    (chart a b p).2 = (chart a b q).2 ↔ det b p q = 0 := by
  change _ / _ = _ / _ ↔ _
  rw [div_eq_div_iff hp hq, ← sub_eq_zero]
  have h : (dot a b p-dot a b b)*det a b q - (dot a b q-dot a b b)*det a b p =
      dot a b b * det b p q := by unfold dot det; ring
  rw [h, mul_eq_zero, or_iff_right (dot_ne hab)]

lemma chart_area (hab : a ≠ b) (hp : det a b p ≠ 0) (hq : det a b q ≠ 0)
    (hr : det a b r ≠ 0) :
    area (chart a b p) (chart a b q) (chart a b r) = 0 ↔ det p q r = 0 := by
  have h : area (chart a b p) (chart a b q) (chart a b r) *
      (det a b p * det a b q * det a b r) = (dot a b b)^2 * det p q r := by
    dsimp only [area,chart]
    field_simp [hp,hq,hr]
    unfold dot det
    ring
  rw [← mul_eq_zero_iff_right (mul_ne_zero (mul_ne_zero hp hq) hr), h, mul_eq_zero,
    or_iff_right (pow_ne_zero 2 (dot_ne hab))]

lemma chart_inj (hab : a ≠ b) (hp : det a b p ≠ 0) (hq : det a b q ≠ 0)
    (e : chart a b p = chart a b q) : p = q := by
  have hx := (pencil_x hab hp hq).mp (congrArg Prod.fst e)
  have hy := (pencil_y hab hp hq).mp (congrArg Prod.snd e)
  apply r2_ext
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (p 0 - q 0)*det a b p = 0 by
      unfold det at *; linear_combination (b 0 - p 0) * hx + (p 0 - a 0) * hy)).resolve_right hp
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (p 1 - q 1)*det a b p = 0 by
      unfold det at *; linear_combination (b 1 - p 1) * hx + (p 1 - a 1) * hy)).resolve_right hp

def slice (S : Finset ℝ²) (p q : ℝ²) := S.filter (· ∈ line[ℝ,p,q])

lemma slice_cap {S : Finset ℝ²} (cap : NonCollinearFor 5 (S : Set ℝ²)) (p q : ℝ²) :
    (slice S p q).card ≤ 4 := by
  by_contra! h
  obtain ⟨A,hA,hsize⟩ := exists_subset_card_eq (show 5 ≤ (slice S p q).card by omega)
  apply cap (A : Set ℝ²) (fun x hx => (mem_filter.mp (hA hx)).1) A.finite_toSet
    (by simpa using hsize)
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨p, q -ᵥ p, ?_⟩
  intro x hx
  obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (mem_filter.mp (hA hx)).2
  exact ⟨t, AffineMap.lineMap_apply ..⟩

lemma slice_four {S : Finset ℝ²} {x y : ℝ²}
    (rich : line[ℝ,x,y] ∈ linesWithPointsFor 4 (S : Set ℝ²)) : (slice S x y).card = 4 := by
  have e : ((slice S x y : Finset ℝ²) : Set ℝ²) = (line[ℝ,x,y] : Set ℝ²) ∩ S := by
    ext; simp [slice,and_comm]
  rw [← Set.ncard_coe_finset,e]
  exact rich.2

def domain (S : Finset ℝ²) (a b : ℝ²) := S.filter (fun p => det a b p ≠ 0)
def plane (S : Finset ℝ²) (a b : ℝ²) := (domain S a b).image (chart a b)
def source (S : Finset ℝ²) (a b : ℝ²) (f : ℝ × ℝ → Prop) [DecidablePred f] :=
  (domain S a b).filter (fun p => f (chart a b p))

lemma count_source {S : Finset ℝ²} (hab : a ≠ b) (f : ℝ × ℝ → Prop) [DecidablePred f] :
    ((plane S a b).filter f).card = (source S a b f).card := by
  have h : (plane S a b).filter f = (source S a b f).image (chart a b) := by
    ext z
    simp only [plane,source,mem_filter,mem_image]
    constructor
    · rintro ⟨⟨p,hp,rfl⟩,hz⟩; exact ⟨p,⟨hp,hz⟩,rfl⟩
    · rintro ⟨p,⟨hp,hz⟩,rfl⟩; exact ⟨⟨p,hp,rfl⟩,hz⟩
  rw [h]
  apply card_image_of_injOn
  intro p hp q hq
  exact chart_inj hab (mem_filter.mp (mem_filter.mp hp).1).2 (mem_filter.mp (mem_filter.mp hq).1).2

lemma apex_diff (hp : det a b p ≠ 0) : a ≠ p ∧ b ≠ p := by
  constructor <;> rintro rfl <;> exact hp (by unfold det; ring)

/-- Each occupied pencil fiber loses precisely its apex when the chart is applied. -/
lemma fibers {S : Finset ℝ²} (hab : a ≠ b) {c : ℝ²} (hc : c ∈ S) {π : ℝ × ℝ → ℝ}
    (apex : ∀ {p : ℝ²}, det a b p ≠ 0 → c ≠ p)
    (at_inf : det a b c = 0)
    (only_inf : ∀ {p q : ℝ²}, det a b p ≠ 0 → q ∈ line[ℝ,c,p] → det a b q = 0 → q = c)
    (criterion : ∀ {p q : ℝ²}, det a b p ≠ 0 → det a b q ≠ 0 →
      (π (chart a b p) = π (chart a b q) ↔ det c p q = 0))
    {p : ℝ²} (hp : det a b p ≠ 0) :
    ((plane S a b).filter (fun z => π z = π (chart a b p))).card + 1 = (slice S c p).card := by
  rw [count_source hab]
  have e : source S a b (fun z => π z = π (chart a b p)) = (slice S c p).erase c := by
    ext q
    simp only [source,domain,slice,mem_filter,mem_erase]
    constructor
    · rintro ⟨⟨hq,hn⟩,he⟩
      exact ⟨fun eq => hn (eq ▸ at_inf), hq,(line_det (apex hp)).mpr ((criterion hp hn).mp he.symm)⟩
    · rintro ⟨hne,hq,hl⟩
      have hn : det a b q ≠ 0 := fun h => hne (only_inf hp hl h)
      exact ⟨⟨hq,hn⟩,((criterion hp hn).mpr ((line_det (apex hp)).mp hl)).symm⟩
  rw [e,card_erase_of_mem]
  · have : 0 < (slice S c p).card := card_pos.mpr ⟨c,mem_filter.mpr ⟨hc,left_mem_affineSpan_pair ..⟩⟩
    omega
  · exact mem_filter.mpr ⟨hc,left_mem_affineSpan_pair ..⟩

lemma horizon_unique {c : ℝ²} (hc' : c ∈ line[ℝ,a,b])
    (hp : det a b p ≠ 0)
    (hab : a ≠ b) (hq : q ∈ line[ℝ,c,p]) (hz : det a b q = 0) : q = c := by
  by_contra hn
  have hne : c ≠ q := Ne.symm hn
  have hq' := (line_det hab).mpr hz
  have e : line[ℝ,c,q] = line[ℝ,c,p] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ..) hq hne
  have e' : line[ℝ,c,q] = line[ℝ,a,b] := affineSpan_pair_eq_of_mem_of_mem_of_ne hc' hq' hne
  apply hp
  apply (line_det hab).mp
  rw [← e',e]
  exact right_mem_affineSpan_pair ..

lemma xfiber {S : Finset ℝ²} (hab : a ≠ b) (ha : a ∈ S) (hp : det a b p ≠ 0) :
    ((plane S a b).filter (fun z => z.1 = (chart a b p).1)).card + 1 = (slice S a p).card := by
  have hz : det a b a = 0 := by simp [det]
  exact fibers hab ha (fun h => (apex_diff h).1) hz (fun h => horizon_unique
    (left_mem_affineSpan_pair ..) h hab) (fun h k => pencil_x hab h k) hp

def fitted (x y : ℝ × ℝ) : ℝ × ℝ :=
  let m := (y.2-x.2)/(y.1-x.1)
  (m,x.2-m*x.1)
def onGraph (f z : ℝ × ℝ) := z.2 = f.1*z.1+f.2
instance (f : ℝ × ℝ) : DecidablePred (onGraph f) := Classical.decPred _
def hits (P : Finset (ℝ × ℝ)) (f : ℝ × ℝ) := P.filter (onGraph f)

lemma fitted_iff {x y z : ℝ × ℝ} (hne : x.1 ≠ y.1) :
    onGraph (fitted x y) z ↔ area x y z = 0 := by
  have h : y.1-x.1 ≠ 0 := sub_ne_zero.mpr hne.symm
  dsimp [onGraph,fitted,area]
  field_simp
  constructor <;> intro e <;> linarith

lemma graph_area {f x y z : ℝ × ℝ} (hx : onGraph f x) (hy : onGraph f y)
    (hz : onGraph f z) : area x y z = 0 := by
  unfold onGraph at *
  unfold area
  rw [hx,hy,hz]
  ring

lemma graph_cap {S : Finset ℝ²} (hab : a ≠ b) (cap : NonCollinearFor 5 (S : Set ℝ²))
    (f : ℝ × ℝ) : (hits (plane S a b) f).card ≤ 4 := by
  rw [hits,count_source hab]
  let V := source S a b (onGraph f)
  change V.card ≤ 4
  by_cases small : V.card ≤ 1
  · omega
  obtain ⟨x,hx,y,hy,hn⟩ := one_lt_card.mp (show 1 < V.card by omega)
  have data (z : ℝ²) (hz : z ∈ V) : z ∈ S ∧ det a b z ≠ 0 ∧ onGraph f (chart a b z) :=
    ⟨(mem_filter.mp (mem_filter.mp hz).1).1, (mem_filter.mp (mem_filter.mp hz).1).2,
      (mem_filter.mp hz).2⟩
  apply le_trans _ (slice_cap cap x y)
  apply card_le_card
  intro z hz
  exact mem_filter.mpr ⟨(data z hz).1,(line_det hn).mpr
    ((chart_area hab (data x hx).2.1 (data y hy).2.1 (data z hz).2.1).mp
      (graph_area (data x hx).2.2 (data y hy).2.2 (data z hz).2.2))⟩

lemma fitted_slice {S : Finset ℝ²} (hab : a ≠ b) (hp : det a b p ≠ 0) (hq : det a b q ≠ 0)
    (hn : p ≠ q) (hnx : (chart a b p).1 ≠ (chart a b q).1)
    (clear : ∀ z ∈ slice S p q, det a b z ≠ 0) :
    source S a b (onGraph (fitted (chart a b p) (chart a b q))) = slice S p q := by
  ext z
  simp only [source,domain,slice,mem_filter]
  constructor
  · rintro ⟨⟨hz,hv⟩,hg⟩
    exact ⟨hz,(line_det hn).mpr ((chart_area hab hp hq hv).mp ((fitted_iff hnx).mp hg))⟩
  · rintro ⟨hz,hl⟩
    have hv := clear z (mem_filter.mpr ⟨hz,hl⟩)
    exact ⟨⟨hz,hv⟩,(fitted_iff hnx).mpr ((chart_area hab hp hq hv).mpr ((line_det hn).mp hl))⟩

lemma choose_horizon (V : Finset ℝ²) (p : ℝ²) :
    ∃ b : ℝ², p ≠ b ∧ ∀ q ∈ V, q ≠ p → det p b q ≠ 0 := by
  obtain ⟨k,hk⟩ := Infinite.exists_notMem_finset
    (V.image (fun q => (q 1 - p 1) / (q 0 - p 0)))
  let b : ℝ² := WithLp.toLp 2 ![p 0 + 1, p 1 + k]
  have b0 : b 0 = p 0 + 1 := rfl
  have b1 : b 1 = p 1 + k := rfl
  refine ⟨b,fun e => ?_,?_⟩
  · have := congrArg (fun z : ℝ² => z 0) e
    linarith
  intro q hq hne hz
  unfold det at hz
  rw [b0,b1] at hz
  by_cases h : q 0 - p 0 = 0
  · rw [h] at hz
    exact hne (r2_ext (by linarith) (by linarith))
  · apply hk
    apply mem_image.mpr
    exact ⟨q,hq,(div_eq_iff h).mpr (by nlinarith)⟩

end
end TwoPencil

open TwoPencil EuclideanGeometry Finset
open scoped Classical
open OMA.R_Erdos101_erdos_101_R4

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R4_H2_R1_H2_R1.H1 := by
  classical
  intro V p B cap hp hB
  obtain ⟨b,hab,clear⟩ := choose_horizon V p
  let W := plane V p b
  have repr (L : AffineSubspace ℝ ℝ²) (hL : L ∈ B) :
      ∃ t, source V p b (onGraph t) = V.filter (· ∈ L) := by
    obtain ⟨rich,away,_⟩ := hB L hL
    have size := four_points rich
    obtain ⟨u,hu,v,hv,huv⟩ := one_lt_card.mp (show 1 < (V.filter (· ∈ L)).card by omega)
    obtain ⟨huV,huL⟩ := mem_filter.mp hu
    obtain ⟨hvV,hvL⟩ := mem_filter.mp hv
    have eqL := line_through rich huL hvL huv
    have safe (q : ℝ²) (hq : q ∈ V) (hl : q ∈ L) := clear q hq (fun e => away (e ▸ hl))
    have du := safe u huV huL
    have dv := safe v hvV hvL
    have dx : (chart p b u).1 ≠ (chart p b v).1 := by
      intro e
      have hv' := (line_det (apex_diff du).1).mpr ((pencil_x hab du dv).mp e)
      have eq' : line[ℝ,u,v] = line[ℝ,p,u] :=
        affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ..) hv' huv
      apply away
      rw [← eqL,eq']
      exact left_mem_affineSpan_pair ..
    refine ⟨_,(fitted_slice hab du dv huv dx ?_).trans ?_⟩
    · intro q hq
      obtain ⟨hV,hl⟩ := mem_filter.mp hq
      exact safe q hV (eqL ▸ hl)
    · simp [TwoPencil.slice,eqL]
  choose t ht using repr
  let T := B.attach.image (fun L => t L.val L.property)
  refine ⟨W,T,?_,?_,?_,fun a c => graph_cap hab cap (a,c),?_⟩
  · have hd : domain V p b = V.erase p := by
      ext q
      simp only [domain,mem_filter,mem_erase]
      exact ⟨fun h => ⟨((apex_diff h.2).1).symm,h.1⟩,fun h => ⟨h.2,clear q h.2 h.1⟩⟩
    change ((domain V p b).image _).card + 1 = _
    rw [card_image_of_injOn,hd]
    · exact card_erase_add_one hp
    · intro u hu v hv
      exact chart_inj hab (mem_filter.mp hu).2 (mem_filter.mp hv).2
  · change B.card ≤ (B.attach.image _).card
    rw [card_image_of_injOn,card_attach]
    intro L _ M _ e
    apply Subtype.ext
    have eqf := (ht L L.property).symm.trans ((congrArg (fun t => source V p b (onGraph t)) e).trans (ht M M.property))
    have size := four_points (hB L L.property).1
    obtain ⟨u,hu,v,hv,huv⟩ := one_lt_card.mp (show 1 < (V.filter (· ∈ L.val)).card by omega)
    exact (line_through (hB L L.property).1 (mem_filter.mp hu).2 (mem_filter.mp hv).2 huv).symm.trans
      (line_through (hB M M.property).1 (mem_filter.mp (eqf ▸ hu)).2 (mem_filter.mp (eqf ▸ hv)).2 huv)
  · intro x
    by_contra! h
    obtain ⟨z,hz⟩ := card_pos.mp (lt_trans (by decide : 0 < 3) h)
    obtain ⟨hzP,rfl⟩ := mem_filter.mp hz
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hzP
    have k := xfiber hab hp (mem_filter.mp hq).2
    have u := slice_cap cap p q
    change 3 < ((plane V p b).filter _).card at h
    omega
  · intro f hf
    obtain ⟨L,_,rfl⟩ := mem_image.mp hf
    obtain ⟨rich,away,many⟩ := hB L L.property
    constructor
    · change (hits (plane V p b) _).card = 4
      rw [hits,count_source hab,ht]
      exact four_points rich
    · rw [show W = plane V p b from rfl,count_source hab]
      apply many.trans
      apply card_le_card
      intro q hq
      obtain ⟨hv,hl,hr⟩ := mem_filter.mp hq
      have hs : q ∈ source V p b (onGraph (t L L.property)) := by
        rw [ht]
        exact mem_filter.mpr ⟨hv,hl⟩
      obtain ⟨hd,hg⟩ := mem_filter.mp hs
      refine mem_filter.mpr ⟨hd,hg,?_⟩
      have k := xfiber hab hp (mem_filter.mp hd).2
      have u := slice_four hr
      omega
