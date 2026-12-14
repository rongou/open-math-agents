import OMAReductions.R_oeis_a387045_R1

/-! A small perturbation of the center makes the relevant lattice distances
distinct. The radius at the (k+1)-st distance then contains exactly k points
strictly inside, and a lower cutoff on the radius survives perturbation. -/

namespace A387045Perturbation

open OMA.S_oeis_a387045 Filter
open scoped Topology

private abbrev L := ℤ × ℤ
private def D (a b : ℝ) (p : L) : ℝ :=
  ((p.1 : ℝ) - a)^2 + ((p.2 : ℝ) - b)^2

private lemma avoid (F : Finset ℝ) {a b : ℝ} (h : a < b) :
    ∃ z, z ∈ Set.Ioo a b ∧ z ∉ F := by
  by_contra! h'
  exact (Set.Ioo_infinite h) (F.finite_toSet.subset (fun z hz => h' z hz))

private noncomputable def midpoint (p q : L) : ℝ := ((p.2 : ℝ) + q.2) / 2

private noncomputable def bad (b : ℝ) (p q : L) : ℝ :=
  (D 0 b p - D 0 b q) / (2 * ((p.1 : ℝ) - q.1))

private lemma generic (F : Finset L) (x y δ : ℝ) (hδ : 0 < δ) :
    ∃ a b : ℝ, a ∈ Set.Ioo x (x + δ) ∧ b ∈ Set.Ioo y (y + δ) ∧
      Set.InjOn (D a b) ↑F := by
  classical
  obtain ⟨b, hb, hb'⟩ := avoid ((F ×ˢ F).image fun pq => midpoint pq.1 pq.2)
    (lt_add_of_pos_right y hδ)
  obtain ⟨a, ha, ha'⟩ := avoid ((F ×ˢ F).image fun pq => bad b pq.1 pq.2)
    (lt_add_of_pos_right x hδ)
  refine ⟨a, b, ha, hb, ?_⟩
  intro p hp q hq he
  change p ∈ F at hp
  change q ∈ F at hq
  have hpq : (p,q) ∈ F ×ˢ F := Finset.mem_product.mpr ⟨hp,hq⟩
  by_cases hx : p.1 = q.1
  · by_cases hy : p.2 = q.2
    · exact Prod.ext hx hy
    · exfalso
      apply hb'
      refine Finset.mem_image.mpr ⟨(p,q),hpq,?_⟩
      change midpoint p q = b
      have hy' : (p.2 : ℝ) - q.2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hy)
      have hh : ((p.2 : ℝ) - q.2) * ((p.2 : ℝ) + q.2 - 2*b) = 0 := by
        unfold D at he
        rw [hx] at he
        linear_combination he
      have h := (mul_eq_zero.mp hh).resolve_left hy'
      unfold midpoint
      linarith
  · exfalso
    apply ha'
    refine Finset.mem_image.mpr ⟨(p,q),hpq,?_⟩
    change bad b p q = a
    have hx' : (p.1 : ℝ) - q.1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hx)
    apply (div_eq_iff (mul_ne_zero (by norm_num) hx')).mpr
    unfold D at he ⊢
    linear_combination he

private lemma cut_card (F : Finset ℝ) (i : Fin F.card) :
    (F.filter fun z => z < F.orderEmbOfFin rfl i).card = i := by
  classical
  let f := F.orderEmbOfFin rfl
  let e : Fin (i : ℕ) ↪ ℝ :=
    ⟨fun j => f ⟨j, j.isLt.trans i.isLt⟩, fun j l h =>
      Fin.ext (congrArg (fun u : Fin F.card => u.val) (f.injective h))⟩
  have he : Finset.univ.map e = F.filter (fun z => z < f i) := by
    ext z
    constructor
    · intro hz
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hz
      exact Finset.mem_filter.mpr ⟨F.orderEmbOfFin_mem rfl _, f.strictMono j.isLt⟩
    · intro hz
      obtain ⟨hzF, hzi⟩ := Finset.mem_filter.mp hz
      have hzr : z ∈ Set.range f := by simpa [f, Finset.range_orderEmbOfFin] using hzF
      obtain ⟨j, rfl⟩ := hzr
      have hj : j < i := f.lt_iff_lt.mp hzi
      exact Finset.mem_map.mpr ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩
  change (F.filter fun z => z < f i).card = i
  rw [← he, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma card_image_cut (F : Finset L) (f : L → ℝ)
    (hf : Set.InjOn f ↑F) (w : ℝ) :
    ((F.image f).filter fun z => z < w).card = (F.filter fun p => f p < w).card := by
  classical
  have h : (F.image f).filter (fun z => z < w) = (F.filter fun p => f p < w).image f := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_image]
    aesop
  rw [h, Finset.card_image_of_injOn]
  exact hf.mono (by intro p hp; exact (Finset.mem_filter.mp hp).1)

private lemma box_mem {N : ℕ} {a b R : ℝ} {p : L} (hR : 0 ≤ R)
    (ha : |a| + R < N) (hb : |b| + R < N) (hp : D a b p ≤ R^2) :
    p ∈ (Finset.Icc (-(N:ℤ)) (N:ℤ) ×ˢ Finset.Icc (-(N:ℤ)) (N:ℤ)) := by
  have h₁ : |(p.1 : ℝ) - a| ≤ R := by
    apply (sq_le_sq₀ (abs_nonneg _) hR).mp
    rw [sq_abs]
    unfold D at hp
    nlinarith only [hp, sq_nonneg ((p.2 : ℝ) - b)]
  have h₂ : |(p.2 : ℝ) - b| ≤ R := by
    apply (sq_le_sq₀ (abs_nonneg _) hR).mp
    rw [sq_abs]
    unfold D at hp
    nlinarith only [hp, sq_nonneg ((p.1 : ℝ) - a)]
  have hpa : |(p.1 : ℝ)| ≤ |(p.1 : ℝ) - a| + |a| := by
    simpa only [sub_add_cancel] using abs_add_le ((p.1 : ℝ) - a) a
  have hpb : |(p.2 : ℝ)| ≤ |(p.2 : ℝ) - b| + |b| := by
    simpa only [sub_add_cancel] using abs_add_le ((p.2 : ℝ) - b) b
  have ha' : |(p.1 : ℝ)| ≤ (N : ℝ) := by linarith
  have hb' : |(p.2 : ℝ)| ≤ (N : ℝ) := by linarith
  obtain ⟨hpa₁,hpa₂⟩ := abs_le.mp ha'
  obtain ⟨hpb₁,hpb₂⟩ := abs_le.mp hb'
  exact Finset.mem_product.mpr
    ⟨Finset.mem_Icc.mpr ⟨by exact_mod_cast hpa₁, by exact_mod_cast hpa₂⟩,
     Finset.mem_Icc.mpr ⟨by exact_mod_cast hpb₁, by exact_mod_cast hpb₂⟩⟩

private lemma identify_count (F : Finset L) (f : L → ℝ) (w : ℝ)
    (h : ∀ p, f p < w → p ∈ F) :
    Set.ncard {p | f p < w} = (F.filter fun p => f p < w).card := by
  classical
  rw [← Set.ncard_coe_finset]
  congr 1
  ext p
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter]
  exact ⟨fun hp => ⟨h p hp,hp⟩, And.right⟩

theorem between_counts : OMA.R_oeis_a387045_R1.H2 := by
  classical
  intro k x y r hr hsmall hbig t ht
  let lo := (max 0 t + r) / 2
  have hlo : 0 < lo := by dsimp [lo]; linarith [le_max_left (0:ℝ) t]
  have htlo : t < lo := by
    have := (max_lt_iff.mpr ⟨hr, ht⟩ : max 0 t < r)
    dsimp [lo]
    linarith [le_max_right (0:ℝ) t]
  have hlor : lo < r := by
    have := (max_lt_iff.mpr ⟨hr, ht⟩ : max 0 t < r)
    dsimp [lo]
    linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (|x| + |y| + r + 3)
  let F : Finset L := Finset.Icc (-(N:ℤ)) (N:ℤ) ×ˢ Finset.Icc (-(N:ℤ)) (N:ℤ)
  have hbox (a b : ℝ) (ha : |a-x| < 1) (hb : |b-y| < 1) (p : L)
      (hp : D a b p ≤ (r+1)^2) : p ∈ F := by
    have hxa := abs_add_le (a-x) x
    have hyb := abs_add_le (b-y) y
    rw [sub_add_cancel] at hxa hyb
    apply box_mem (by linarith : 0 ≤ r+1) _ _ hp
    · linarith [abs_nonneg y]
    · linarith [abs_nonneg x]
  have hbox₀ (p : L) (hp : D x y p ≤ r^2) : p ∈ F := by
    apply hbox x y (by simp) (by simp)
    exact hp.trans (by nlinarith only [hr] : r^2 ≤ (r+1)^2)
  have hcnt : cnt x y r = (F.filter fun p => D x y p < r^2).card :=
    identify_count F (D x y) _ (fun p h => hbox₀ p h.le)
  have hclosed : Set.ncard {p : L | D x y p ≤ r^2} =
      (F.filter fun p => D x y p ≤ r^2).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext p
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter]
    exact ⟨fun hp => ⟨hbox₀ p hp,hp⟩, And.right⟩
  have he : ∀ᶠ z : ℝ × ℝ in 𝓝 (x,y), ∀ p ∈ F,
      (r^2 ≤ D x y p → lo^2 < D z.1 z.2 p) ∧
      (D x y p ≤ r^2 → D z.1 z.2 p < (r+1)^2) := by
    apply (Filter.eventually_all_finset F).mpr
    intro p _
    have hc : Continuous (fun z : ℝ × ℝ => D z.1 z.2 p) := by
      unfold D
      fun_prop
    apply Filter.Eventually.and
    · by_cases hp : r^2 ≤ D x y p
      · have ho : lo^2 < D x y p := lt_of_lt_of_le
          ((sq_lt_sq₀ hlo.le hr.le).mpr hlor) hp
        exact ((continuousAt_const.eventually_lt hc.continuousAt) ho).mono
          (fun _ hz _ => hz)
      · exact Filter.Eventually.of_forall (fun _ hn => (hp hn).elim)
    · by_cases hp : D x y p ≤ r^2
      · have ho : D x y p < (r+1)^2 := hp.trans_lt (by nlinarith only [hr])
        exact ((hc.continuousAt.eventually_lt continuousAt_const) ho).mono
          (fun _ hz _ => hz)
      · exact Filter.Eventually.of_forall (fun _ hn => (hp hn).elim)
  obtain ⟨η,hη,hgood⟩ := Metric.eventually_nhds_iff.mp he
  let δ := min η 1
  have hδ : 0 < δ := lt_min hη zero_lt_one
  obtain ⟨a,b,ha,hb,hinj⟩ := generic F x y δ hδ
  have hab₁ : |a-x| < δ := by rw [abs_of_pos (sub_pos.mpr ha.1)]; linarith [ha.2]
  have hab₂ : |b-y| < δ := by rw [abs_of_pos (sub_pos.mpr hb.1)]; linarith [hb.2]
  have hd : dist (a,b) (x,y) < η := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff]
    exact ⟨hab₁.trans_le (min_le_left _ _),hab₂.trans_le (min_le_left _ _)⟩
  have hz := hgood hd
  have ha₁ : |a-x| < 1 := hab₁.trans_le (min_le_right _ _)
  have hb₁ : |b-y| < 1 := hab₂.trans_le (min_le_right _ _)
  let A := F.image (D a b)
  have hlow : (A.filter fun v => v < lo^2).card < k := by
    change ((F.image (D a b)).filter fun v => v < lo^2).card < k
    rw [card_image_cut F _ hinj]
    rw [hcnt] at hsmall
    apply lt_of_le_of_lt (Finset.card_le_card ?_) hsmall
    intro p hp
    obtain ⟨hF, hlt⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hF, lt_of_not_ge (fun hn =>
      (not_lt_of_ge hlt.le) ((hz p hF).1 hn))⟩
  have hhigh : k < (A.filter fun v => v < (r+1)^2).card := by
    change k < ((F.image (D a b)).filter fun v => v < (r+1)^2).card
    rw [card_image_cut F _ hinj]
    change k < Set.ncard {p : L | D x y p ≤ r^2} at hbig
    rw [hclosed] at hbig
    apply hbig.trans_le (Finset.card_le_card ?_)
    intro p hp
    obtain ⟨hF, hle⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hF, (hz p hF).2 hle⟩
  have hk : k < A.card := hhigh.trans_le (Finset.card_filter_le _ _)
  let i : Fin A.card := ⟨k,hk⟩
  let w := A.orderEmbOfFin rfl i
  have hw : (A.filter fun v => v < w).card = k := cut_card A i
  have hwl : lo^2 < w := by
    by_contra! h
    have hh : (A.filter fun v => v < w) ⊆ (A.filter fun v => v < lo^2) := by
      intro v hv
      obtain ⟨hvA, hvw⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_filter.mpr ⟨hvA, hvw.trans_le h⟩
    have z := Finset.card_le_card hh
    omega
  have hwh : w < (r+1)^2 := by
    by_contra! h
    have hh : (A.filter fun v => v < (r+1)^2) ⊆ (A.filter fun v => v < w) := by
      intro v hv
      obtain ⟨hvA, hvw⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_filter.mpr ⟨hvA, hvw.trans_le h⟩
    have z := Finset.card_le_card hh
    omega
  have hwpos : 0 < w := (sq_nonneg lo).trans_lt hwl
  let s := Real.sqrt w
  have hs : s^2 = w := Real.sq_sqrt hwpos.le
  have hs₀ : 0 ≤ s := Real.sqrt_nonneg _
  have hls : lo < s := (sq_lt_sq₀ hlo.le hs₀).mp (by rwa [hs])
  refine ⟨s, ⟨hlo.trans hls, a,b,?_⟩, htlo.trans hls⟩
  change Set.ncard {p : L | D a b p < s^2} = k
  rw [hs, identify_count F _ _ (fun p hp => hbox a b ha₁ hb₁ p (hp.trans hwh).le),
    ← card_image_cut F _ hinj]
  exact hw

end A387045Perturbation

theorem OMA.solution : OMA.R_oeis_a387045_R1.H2 :=
  A387045Perturbation.between_counts
