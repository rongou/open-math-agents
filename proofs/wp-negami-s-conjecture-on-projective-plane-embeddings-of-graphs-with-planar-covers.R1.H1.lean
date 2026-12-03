import OMAReductions.R_wp_negami_s_conjecture_on_projective_plane_embeddings_of_graphs_with_planar_covers_R1

/-!
# Double-cover planar lifting for projectively embedded finite graphs (`Negami R1.H1`)

Given a finite graph `G` embedded in `ProjectivePlane = Sphere ⧸ antipodal`:
1. We lift every vertex and every embedded arc (`Interval → ProjectivePlane`) to `Sphere` via
   local hemisphere sections and a connectedness/supremum path-lifting theorem, obtaining a
   2-sheeted covering graph `H` on `V × Bool` embedded in `Sphere`.
2. We show that injective continuous arcs on `Sphere` are closed with empty interior (using
   stereographic charts and connectedness of punctured open balls in `ℝ²`), choose a pole `z₀ ∈ Sphere`
   disjoint from all vertices and edges of `H`, and push the embedding to `EuclideanSpace ℝ (Fin 2)`
   via `stereographic' 2 z₀`.
-/

namespace OMA.R_wp_negami_s_conjecture_on_projective_plane_embeddings_of_graphs_with_planar_covers_R1

open Set SimpleGraph
open OMA.S_wp_negami_s_conjecture_on_projective_plane_embeddings_of_graphs_with_planar_covers

abbrev negami_I :=
  OMA.S_wp_negami_s_conjecture_on_projective_plane_embeddings_of_graphs_with_planar_covers.Interval

/-! ### Part 1: Antipodal Involution and Hemisphere Sections -/

def negami_negS (x : Sphere) : Sphere :=
  ⟨-(x : Space), by simpa using x.2⟩

lemma negami_negS_negS (x : Sphere) : negami_negS (negami_negS x) = x := by
  ext1
  simp [negami_negS]

lemma negami_negS_ne (x : Sphere) : negami_negS x ≠ x := by
  intro h
  have hx0 : (x : Space) = 0 := by
    have h1 : -(x : Space) = (x : Space) := congrArg Subtype.val h
    have h2 : (x : Space) + (x : Space) = 0 := by
      calc
        (x : Space) + (x : Space) = (x : Space) + -(x : Space) := by nth_rw 2 [← h1]
        _ = 0 := add_neg_cancel _
    have h3 : (2 : ℝ) • (x : Space) = 0 := by simpa [two_smul] using h2
    exact (smul_eq_zero.mp h3).resolve_left (by norm_num)
  have hnorm : ‖(x : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  rw [hx0, norm_zero] at hnorm
  norm_num at hnorm

lemma negami_continuous_negS : Continuous negami_negS :=
  continuous_subtype_val.neg.subtype_mk _

def negami_π : Sphere → ProjectivePlane :=
  Quotient.mk antipodal

lemma negami_π_negS (x : Sphere) : negami_π (negami_negS x) = negami_π x := by
  apply Quotient.sound
  exact Or.inr rfl

lemma negami_π_eq_iff (x y : Sphere) :
    negami_π x = negami_π y ↔ x = y ∨ x = negami_negS y := by
  unfold negami_π
  rw [Quotient.eq]
  change ((x : Space) = (y : Space) ∨ (x : Space) = -(y : Space)) ↔ _
  constructor
  · rintro (h | h)
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl

lemma negami_isOpenMap_π : IsOpenMap negami_π := by
  intro O hO
  rw [← (isQuotientMap_quotient_mk' (s := antipodal)).isOpen_preimage]
  have hpre : negami_π ⁻¹' (negami_π '' O) = O ∪ negami_negS ⁻¹' O := by
    ext x
    simp only [mem_preimage, mem_image, mem_union]
    constructor
    · rintro ⟨y, hy, hyx⟩
      rcases (negami_π_eq_iff y x).mp hyx with rfl | hneg
      · exact Or.inl hy
      · right
        have hxy : negami_negS x = y := hneg.symm
        rwa [hxy]
    · rintro (hx | hx)
      · exact ⟨x, hx, rfl⟩
      · exact ⟨negami_negS x, hx, negami_π_negS x⟩
  change IsOpen (negami_π ⁻¹' (negami_π '' O))
  rw [hpre]
  exact hO.union (hO.preimage negami_continuous_negS)

def negami_hemi (z : Sphere) : Set Sphere :=
  {x : Sphere | 0 < inner ℝ (x : Space) (z : Space)}

def negami_V (z : Sphere) : Set ProjectivePlane :=
  negami_π '' negami_hemi z

lemma negami_isOpen_hemi (z : Sphere) : IsOpen (negami_hemi z) := by
  have hcont : Continuous (fun x : Sphere => inner ℝ (x : Space) (z : Space)) :=
    continuous_subtype_val.inner continuous_const
  exact isOpen_lt continuous_const hcont

lemma negami_isOpen_V (z : Sphere) : IsOpen (negami_V z) :=
  negami_isOpenMap_π _ (negami_isOpen_hemi z)

lemma negami_mem_hemi_self (z : Sphere) : z ∈ negami_hemi z := by
  change 0 < inner ℝ (z : Space) (z : Space)
  rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp z.2]
  norm_num

lemma negami_mem_V_π_self (z : Sphere) : negami_π z ∈ negami_V z :=
  ⟨z, negami_mem_hemi_self z, rfl⟩

lemma negami_V_negS (z : Sphere) : negami_V (negami_negS z) = negami_V z := by
  ext q
  constructor <;> rintro ⟨x, hx, rfl⟩
  · refine ⟨negami_negS x, ?_, negami_π_negS x⟩
    change 0 < inner ℝ (-(x : Space)) (z : Space)
    have hinner : inner ℝ (x : Space) (-(z : Space)) = inner ℝ (-(x : Space)) (z : Space) := by
      simp [inner_neg_left, inner_neg_right]
    rw [← hinner]
    exact hx
  · refine ⟨negami_negS x, ?_, negami_π_negS x⟩
    change 0 < inner ℝ (-(x : Space)) (-(z : Space))
    change 0 < inner ℝ (x : Space) (z : Space) at hx
    simpa [inner_neg_left, inner_neg_right] using hx

noncomputable def negami_hemiLift (z : Sphere) : ProjectivePlane → Sphere :=
  Quotient.lift
    (fun x : Sphere =>
      if 0 < inner ℝ (x : Space) (z : Space) then x
      else if inner ℝ (x : Space) (z : Space) < 0 then negami_negS x
      else z)
    (by
      intro x y hxy
      change (x : Space) = (y : Space) ∨ (x : Space) = -(y : Space) at hxy
      rcases hxy with h | h
      · have hxy' : x = y := Subtype.ext h
        subst hxy'
        rfl
      · have hxy' : x = negami_negS y := Subtype.ext h
        subst hxy'
        change
          (if 0 < inner ℝ (-(y : Space)) (z : Space) then negami_negS y
            else if inner ℝ (-(y : Space)) (z : Space) < 0 then negami_negS (negami_negS y)
            else z) =
          (if 0 < inner ℝ (y : Space) (z : Space) then y
            else if inner ℝ (y : Space) (z : Space) < 0 then negami_negS y
            else z)
        rw [inner_neg_left, negami_negS_negS]
        rcases lt_trichotomy (inner ℝ (y : Space) (z : Space)) 0 with hlt | heq | hgt
        · have h1 : 0 < -inner ℝ (y : Space) (z : Space) := by linarith
          have h2 : ¬ 0 < inner ℝ (y : Space) (z : Space) := by linarith
          simp [h1, h2, hlt]
        · simp [heq]
        · have h1 : ¬ 0 < -inner ℝ (y : Space) (z : Space) := by linarith
          have h2 : -inner ℝ (y : Space) (z : Space) < 0 := by linarith
          simp [h1, h2, hgt])

lemma negami_hemiLift_π_of_mem (z x : Sphere) (hx : x ∈ negami_hemi z) :
    negami_hemiLift z (negami_π x) = x := by
  change 0 < inner ℝ (x : Space) (z : Space) at hx
  dsimp only [negami_hemiLift, negami_π]
  rw [Quotient.lift_mk, if_pos hx]

lemma negami_hemiLift_mem_hemi (z : Sphere) {q : ProjectivePlane} (hq : q ∈ negami_V z) :
    negami_hemiLift z q ∈ negami_hemi z := by
  obtain ⟨x, hx, rfl⟩ := hq
  rwa [negami_hemiLift_π_of_mem z x hx]

lemma negami_π_hemiLift_of_mem (z : Sphere) {q : ProjectivePlane} (hq : q ∈ negami_V z) :
    negami_π (negami_hemiLift z q) = q := by
  obtain ⟨x, hx, rfl⟩ := hq
  rw [negami_hemiLift_π_of_mem z x hx]

lemma negami_continuousOn_hemiLift (z : Sphere) :
    ContinuousOn (negami_hemiLift z) (negami_V z) := by
  rw [continuousOn_open_iff (negami_isOpen_V z)]
  intro W hW
  have hEq : negami_V z ∩ negami_hemiLift z ⁻¹' W = negami_π '' (W ∩ negami_hemi z) := by
    ext q
    constructor
    · rintro ⟨hqV, hqW⟩
      refine ⟨negami_hemiLift z q, ⟨hqW, negami_hemiLift_mem_hemi z hqV⟩,
        negami_π_hemiLift_of_mem z hqV⟩
    · rintro ⟨x, ⟨hxW, hxH⟩, rfl⟩
      refine ⟨⟨x, hxH, rfl⟩, ?_⟩
      change negami_hemiLift z (negami_π x) ∈ W
      rwa [negami_hemiLift_π_of_mem z x hxH]
  rw [hEq]
  exact negami_isOpenMap_π _ (hW.inter (negami_isOpen_hemi z))

/-! ### Part 2: Path Lifting from `ProjectivePlane` to `Sphere` -/

def negami_IsLiftOn (γ : negami_I → ProjectivePlane) (x₀ : Sphere)
    (a : ℝ) (ha : a ∈ negami_I) (g : Icc (0 : ℝ) a → Sphere) : Prop :=
  Continuous g ∧ g ⟨0, le_rfl, ha.1⟩ = x₀ ∧
    ∀ t : Icc (0 : ℝ) a, negami_π (g t) = γ ⟨t.1, t.2.1, t.2.2.trans ha.2⟩

lemma negami_lift_path (γ : negami_I → ProjectivePlane) (hγ : Continuous γ)
    (x₀ : Sphere) (hx₀ : negami_π x₀ = γ leftEnd) :
    ∃ g : negami_I → Sphere, Continuous g ∧ g leftEnd = x₀ ∧ ∀ t, negami_π (g t) = γ t := by
  let S : Set ℝ := {a : ℝ | ∃ ha : a ∈ negami_I, ∃ g, negami_IsLiftOn γ x₀ a ha g}
  have h0_mem : (0 : ℝ) ∈ S := by
    refine ⟨⟨le_rfl, by norm_num⟩, fun _ => x₀, continuous_const, rfl, fun t => ?_⟩
    have ht0 : t.1 = 0 := le_antisymm t.2.2 t.2.1
    have hpt : (⟨t.1, t.2.1, t.2.2.trans (by norm_num)⟩ : negami_I) = leftEnd :=
      Subtype.ext ht0
    rw [hpt]
    exact hx₀
  have hS_ne : S.Nonempty := ⟨0, h0_mem⟩
  have hS_bdd : BddAbove S := ⟨1, fun a ⟨ha, _⟩ => ha.2⟩
  let b : ℝ := sSup S
  have hb0 : 0 ≤ b := le_csSup hS_bdd h0_mem
  have hb1 : b ≤ 1 := csSup_le hS_ne fun a ⟨ha, _⟩ => ha.2
  have hb_mem : b ∈ negami_I := ⟨hb0, hb1⟩
  obtain ⟨z, hz⟩ := Quotient.exists_rep (γ ⟨b, hb_mem⟩)
  have hzV : γ ⟨b, hb_mem⟩ ∈ negami_V z := by
    rw [← hz]
    exact negami_mem_V_π_self z
  have hopen_pre : IsOpen (γ ⁻¹' negami_V z) := (negami_isOpen_V z).preimage hγ
  rw [Metric.isOpen_iff] at hopen_pre
  obtain ⟨ε, hε_pos, hε_ball⟩ := hopen_pre ⟨b, hb_mem⟩ hzV
  have hex_a : ∃ a ∈ S, b - ε < a ∧ a ≤ b := by
    by_cases hb_zero : b = 0
    · refine ⟨0, h0_mem, by linarith, by linarith⟩
    · obtain ⟨a, haS, hba⟩ := (lt_csSup_iff hS_bdd hS_ne).mp (by linarith : b - ε < b)
      exact ⟨a, haS, hba, le_csSup hS_bdd haS⟩
  obtain ⟨a, ⟨ha_mem, g_a, hg_cont, hg_0, hg_π⟩, hba_lt, hab_le⟩ := hex_a
  have hπ_ga : negami_π (g_a ⟨a, ha_mem.1, le_rfl⟩) ∈ negami_V z := by
    rw [hg_π ⟨a, ha_mem.1, le_rfl⟩]
    apply hε_ball
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  obtain ⟨w, hw_hemi, hw_π⟩ := hπ_ga
  have hex_z' : ∃ z' : Sphere, (z' = z ∨ z' = negami_negS z) ∧
      g_a ⟨a, ha_mem.1, le_rfl⟩ ∈ negami_hemi z' := by
    rcases (negami_π_eq_iff (g_a ⟨a, ha_mem.1, le_rfl⟩) w).mp hw_π.symm with heq | hneg
    · exact ⟨z, Or.inl rfl, heq ▸ hw_hemi⟩
    · refine ⟨negami_negS z, Or.inr rfl, ?_⟩
      rw [hneg]
      change 0 < inner ℝ (-(w : Space)) (-(z : Space))
      change 0 < inner ℝ (w : Space) (z : Space) at hw_hemi
      simpa [inner_neg_left, inner_neg_right] using hw_hemi
  obtain ⟨z', hz'_or, hga_hemi⟩ := hex_z'
  have hVz' : negami_V z' = negami_V z := by
    rcases hz'_or with rfl | rfl
    · rfl
    · exact negami_V_negS z
  let c : ℝ := min 1 (b + ε / 2)
  have hc0 : 0 ≤ c := le_min (by norm_num) (by linarith)
  have hc1 : c ≤ 1 := min_le_left _ _
  have hc_mem : c ∈ negami_I := ⟨hc0, hc1⟩
  have hac : a ≤ c := le_min ha_mem.2 (by linarith)
  have hinterval_in_V : ∀ t : Icc (0 : ℝ) c,
      a ≤ t.1 → γ ⟨t.1, t.2.1, t.2.2.trans hc1⟩ ∈ negami_V z' := by
    intro t ht
    rw [hVz']
    apply hε_ball
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    have htc : t.1 ≤ b + ε / 2 := t.2.2.trans (min_le_right _ _)
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  let g_c : Icc (0 : ℝ) c → Sphere := fun t =>
    if h : t.1 ≤ a then g_a ⟨t.1, t.2.1, h⟩
    else negami_hemiLift z' (γ ⟨t.1, t.2.1, t.2.2.trans hc1⟩)
  have hg_c_cont : Continuous g_c := by
    let F₁ : Set (Icc (0 : ℝ) c) := {t | t.1 ≤ a}
    let F₂ : Set (Icc (0 : ℝ) c) := {t | a ≤ t.1}
    have hF₁ : IsClosed F₁ := isClosed_le continuous_subtype_val continuous_const
    have hF₂ : IsClosed F₂ := isClosed_le continuous_const continuous_subtype_val
    have hunion : F₁ ∪ F₂ = univ := by
      ext t
      simp [F₁, F₂, le_total]
    rw [← continuousOn_univ, ← hunion]
    apply ContinuousOn.union_of_isClosed _ _ hF₁ hF₂
    · let f₁ : F₁ → Sphere := fun t => g_a ⟨t.1.1, t.1.2.1, t.2⟩
      have hf₁ : Continuous f₁ :=
        hg_cont.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
      rw [continuousOn_iff_continuous_restrict]
      convert hf₁ using 1
      funext t
      exact dif_pos t.2
    · let f₂ : F₂ → Sphere := fun t =>
        negami_hemiLift z' (γ ⟨t.1.1, t.1.2.1, t.1.2.2.trans hc1⟩)
      have hf₂ : Continuous f₂ := by
        refine (negami_continuousOn_hemiLift z').comp_continuous
          (hγ.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))
          fun t => hinterval_in_V t.1 t.2
      rw [continuousOn_iff_continuous_restrict]
      convert hf₂ using 1
      funext t
      change g_c t.1 = f₂ t
      dsimp only [g_c, f₂]
      split_ifs with hta
      · have heq : t.1.1 = a := le_antisymm hta t.2
        have hpt1 : (⟨t.1.1, t.1.2.1, hta⟩ : Icc (0 : ℝ) a) = ⟨a, ha_mem.1, le_rfl⟩ :=
          Subtype.ext heq
        have hpt2 : (⟨t.1.1, t.1.2.1, t.1.2.2.trans hc1⟩ : negami_I) = ⟨a, ha_mem⟩ :=
          Subtype.ext heq
        rw [hpt1, hpt2, ← hg_π ⟨a, ha_mem.1, le_rfl⟩,
          negami_hemiLift_π_of_mem z' _ hga_hemi]
      · rfl
  have hc_lift : negami_IsLiftOn γ x₀ c hc_mem g_c := by
    refine ⟨hg_c_cont, ?_, ?_⟩
    · dsimp only [g_c]
      rw [dif_pos ha_mem.1]
      exact hg_0
    · intro t
      dsimp only [g_c]
      split_ifs with hta
      · exact hg_π ⟨t.1, t.2.1, hta⟩
      · have hta' : a ≤ t.1 := le_of_not_ge hta
        exact negami_π_hemiLift_of_mem z' (hinterval_in_V t hta')
  have hc_mem_S : c ∈ S := ⟨hc_mem, g_c, hc_lift⟩
  have hcb : c ≤ b := le_csSup hS_bdd hc_mem_S
  have hb_eq_1 : b = 1 := by
    dsimp only [c] at hcb
    rcases le_or_gt 1 (b + ε / 2) with hmin | hmin
    · rw [min_eq_left hmin] at hcb
      exact le_antisymm hb1 hcb
    · rw [min_eq_right hmin.le] at hcb
      linarith
  have hc_eq_1 : c = 1 := by
    dsimp only [c]
    rw [hb_eq_1]
    exact min_eq_left (by linarith)
  let g : negami_I → Sphere := fun t => g_c ⟨t.1, t.2.1, t.2.2.trans hc_eq_1.ge⟩
  have hg_cont' : Continuous g :=
    hg_c_cont.comp (continuous_subtype_val.subtype_mk _)
  refine ⟨g, hg_cont', ?_, ?_⟩
  · exact hc_lift.2.1
  · intro t
    exact hc_lift.2.2 ⟨t.1, t.2.1, t.2.2.trans hc_eq_1.ge⟩

/-! ### Part 3: The 2-Sheeted Graph Cover `H` and Edge Endpoint Lemma -/

noncomputable def negami_doubleGraph {V : Type} (G : SimpleGraph V)
    (σ : G.edgeSet → Bool) : SimpleGraph (V × Bool) where
  Adj x y := ∃ h : G.Adj x.1 y.1, xor x.2 y.2 = σ ⟨s(x.1, y.1), h⟩
  symm := ⟨by
    intro x y ⟨h, hxor⟩
    refine ⟨h.symm, ?_⟩
    rw [Bool.xor_comm]
    convert hxor using 2
    exact Subtype.ext Sym2.eq_swap⟩
  loopless := ⟨by
    intro x ⟨h, _⟩
    exact G.loopless.irrefl x.1 h⟩

lemma negami_arc_endpoints {V X : Type*} [TopologicalSpace X] {G : SimpleGraph V}
    (p : V ↪ X) (arc : G.edgeSet → negami_I → X)
    (harc : ∀ e, Continuous (arc e) ∧ Function.Injective (arc e) ∧
      ({arc e leftEnd, arc e rightEnd} : Set X) = p '' {v : V | v ∈ e.val} ∧
      range (arc e) ∩ range p ⊆ p '' {v : V | v ∈ e.val})
    (e : G.edgeSet) :
    ∃ u v : V, u ∈ e.val ∧ v ∈ e.val ∧ u ≠ v ∧ e.val = s(u, v) ∧
      p u = arc e leftEnd ∧ p v = arc e rightEnd := by
  have heq := (harc e).2.2.1
  have hu_mem : arc e leftEnd ∈ p '' {w : V | w ∈ e.val} := by
    rw [← heq]
    exact mem_insert _ _
  have hv_mem : arc e rightEnd ∈ p '' {w : V | w ∈ e.val} := by
    rw [← heq]
    exact mem_insert_of_mem _ (mem_singleton _)
  obtain ⟨u, hu, hpu⟩ := hu_mem
  obtain ⟨v, hv, hpv⟩ := hv_mem
  have huv : u ≠ v := by
    intro heqv
    have hlr : arc e leftEnd = arc e rightEnd := hpu.symm.trans (congrArg p heqv |>.trans hpv)
    have hpt := (harc e).2.1 hlr
    have hval : (0 : ℝ) = 1 := congrArg Subtype.val hpt
    norm_num at hval
  have he_eq : e.val = s(u, v) := by
    cases e_val : e.val using Sym2.ind with
    | _ a b =>
      have ha : a ∈ e.val := by rw [e_val]; exact Sym2.mem_mk_left a b
      have hb : b ∈ e.val := by rw [e_val]; exact Sym2.mem_mk_right a b
      have hab_ne : a ≠ b := by
        have hadj := e.2
        rw [e_val] at hadj
        exact G.ne_of_adj hadj
      have ha_or : a = u ∨ a = v := by
        have hpa : p a ∈ ({arc e leftEnd, arc e rightEnd} : Set X) := by
          rw [heq]; exact ⟨a, ha, rfl⟩
        rcases hpa with h | h
        · exact Or.inl (p.injective (h.trans hpu.symm))
        · exact Or.inr (p.injective (h.trans hpv.symm))
      have hb_or : b = u ∨ b = v := by
        have hpb : p b ∈ ({arc e leftEnd, arc e rightEnd} : Set X) := by
          rw [heq]; exact ⟨b, hb, rfl⟩
        rcases hpb with h | h
        · exact Or.inl (p.injective (h.trans hpu.symm))
        · exact Or.inr (p.injective (h.trans hpv.symm))
      rcases ha_or with rfl | rfl <;> rcases hb_or with rfl | rfl
      · exact False.elim (hab_ne rfl)
      · rfl
      · exact Sym2.eq_swap
      · exact False.elim (hab_ne rfl)
  exact ⟨u, v, hu, hv, huv, he_eq, hpu, hpv⟩

/-! ### Part 4: Empty Interior of Arcs and Stereographic Projection to `ℝ²` -/

lemma negami_isPathConnected_ball_sdiff (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) :
    IsPathConnected (Metric.ball c r \ {c}) := by
  let a₀ : EuclideanSpace ℝ (Fin 2) := c + WithLp.toLp 2 ![r / 2, 0]
  have ha₀_norm : ‖WithLp.toLp 2 ![r / 2, 0]‖ = r / 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.sqrt_sq_eq_abs]
    exact abs_of_pos (by linarith)
  have ha₀_mem : a₀ ∈ Metric.ball c r \ {c} := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      simpa [a₀, ha₀_norm] using half_lt_self hr
    · intro h
      rw [mem_singleton_iff] at h
      have h0 : WithLp.toLp 2 ![r / 2, 0] = 0 := by
        have := congrArg (fun z => z - c) h
        simpa [a₀] using this
      have hn : ‖WithLp.toLp 2 ![r / 2, 0]‖ = 0 := by rw [h0, norm_zero]
      rw [ha₀_norm] at hn
      linarith
  refine ⟨a₀, ha₀_mem, fun b hb => ?_⟩
  have hseg : ∀ x y : EuclideanSpace ℝ (Fin 2), x ∈ Metric.ball c r \ {c} →
      y ∈ Metric.ball c r \ {c} →
      (∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 → (1 - t) • (x - c) + t • (y - c) ≠ 0) →
      JoinedIn (Metric.ball c r \ {c}) x y := by
    intro x y hx hy hnz
    refine ⟨⟨⟨fun t => (1 - (t : ℝ)) • x + (t : ℝ) • y, ?_⟩, ?_, ?_⟩, ?_⟩
    · fun_prop
    · simp
    · simp
    · intro t
      have ht := t.2
      have hball : (1 - (t : ℝ)) • x + (t : ℝ) • y ∈ Metric.ball c r :=
        (convex_ball c r) hx.1 hy.1 (sub_nonneg.mpr ht.2) ht.1 (by ring)
      have hne : (1 - (t : ℝ)) • x + (t : ℝ) • y ≠ c := by
        intro h
        apply hnz (t : ℝ) ht
        have h1 : (1 - (t : ℝ)) • (x - c) + (t : ℝ) • (y - c) =
            ((1 - (t : ℝ)) • x + (t : ℝ) • y) - c := by
          rw [smul_sub, smul_sub]
          module
        rw [h1, h, sub_self]
      exact ⟨hball, hne⟩
  by_cases hline : ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 → (1 - t) • (a₀ - c) + t • (b - c) ≠ 0
  · exact hseg a₀ b ha₀_mem hb hline
  · push Not at hline
    obtain ⟨t₀, ht₀, ht₀_eq⟩ := hline
    let m : EuclideanSpace ℝ (Fin 2) := c + WithLp.toLp 2 ![0, r / 2]
    have hm_norm : ‖WithLp.toLp 2 ![0, r / 2]‖ = r / 2 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, Real.sqrt_sq_eq_abs]
      exact abs_of_pos (by linarith)
    have hm_mem : m ∈ Metric.ball c r \ {c} := by
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm]
        simpa [m, hm_norm] using half_lt_self hr
      · intro h
        rw [mem_singleton_iff] at h
        have h0 : WithLp.toLp 2 ![0, r / 2] = 0 := by
          have := congrArg (fun z => z - c) h
          simpa [m] using this
        have hn : ‖WithLp.toLp 2 ![0, r / 2]‖ = 0 := by rw [h0, norm_zero]
        rw [hm_norm] at hn
        linarith
    have ha₀m : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • (a₀ - c) + t • (m - c) ≠ 0 := by
      intro t _ hzero
      have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) hzero
      have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) hzero
      simp [a₀, m] at h0 h1
      have ht0 : 1 - t = 0 := h0.resolve_right (by linarith)
      have ht1 : t = 0 := h1.resolve_right (by linarith)
      linarith
    have hmb : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • (m - c) + t • (b - c) ≠ 0 := by
      intro t _ hzero
      have ht₀_gt : 0 < t₀ := by
        rcases eq_or_lt_of_le ht₀.1 with rfl | hlt
        · simp only [sub_zero, one_smul, zero_smul, add_zero] at ht₀_eq
          exact False.elim (ha₀_mem.2 (mem_singleton_iff.mpr (sub_eq_zero.mp ht₀_eq)))
        · exact hlt
      have hb1 : (b - c) 1 = 0 := by
        have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) ht₀_eq
        simp [a₀] at h1
        exact h1.resolve_left ht₀_gt.ne'
      have hb0 : (b - c) 0 ≠ 0 := by
        intro hb0'
        apply hb.2
        rw [mem_singleton_iff, ← sub_eq_zero]
        ext i
        fin_cases i
        · exact hb0'
        · exact hb1
      have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) hzero
      have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) hzero
      simp [m, hb1] at h0 h1
      have ht1 : 1 - t = 0 := h1.resolve_right (by linarith)
      exact hb0 (h0.resolve_left (by linarith))
    exact (hseg a₀ m ha₀_mem hm_mem ha₀m).trans (hseg m b hm_mem hb hmb)

lemma negami_stereographic_isOpen_image [Fact (Module.finrank ℝ Space = 2 + 1)]
    {z : Sphere} {O : Set Sphere} (hO : IsOpen O) :
    let φ := stereographic' 2 z
    IsOpen (φ '' (O ∩ φ.source)) := by
  intro φ
  have heq : φ '' (O ∩ φ.source) = φ.symm ⁻¹' O := by
    ext y
    constructor
    · rintro ⟨x, ⟨hxO, hxsrc⟩, rfl⟩
      change φ.symm (φ x) ∈ O
      rwa [φ.left_inv hxsrc]
    · intro hy
      have hy_tgt : y ∈ φ.target := by
        rw [stereographic'_target]
        exact mem_univ y
      refine ⟨φ.symm y, ⟨hy, φ.map_target hy_tgt⟩, ?_⟩
      exact φ.right_inv hy_tgt
  rw [heq]
  have hpre := φ.continuousOn_invFun.isOpen_inter_preimage φ.open_target hO
  rwa [stereographic'_target, univ_inter] at hpre

lemma negami_stereographic_symm_isOpen_image [Fact (Module.finrank ℝ Space = 2 + 1)]
    {z : Sphere} {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) :
    let φ := stereographic' 2 z
    IsOpen (φ.symm '' U) := by
  intro φ
  have heq : φ.symm '' U = φ.source ∩ φ ⁻¹' U := by
    ext x
    constructor
    · rintro ⟨y, hyU, rfl⟩
      have hy_tgt : y ∈ φ.target := by
        rw [stereographic'_target]
        exact mem_univ y
      refine ⟨φ.map_target hy_tgt, ?_⟩
      change φ (φ.symm y) ∈ U
      rwa [φ.right_inv hy_tgt]
    · rintro ⟨hxsrc, hxU⟩
      exact ⟨φ x, hxU, φ.left_inv hxsrc⟩
  rw [heq]
  exact φ.continuousOn_toFun.isOpen_inter_preimage φ.open_source hU

lemma negami_singleton_interior_eq_empty (x : Sphere) : interior ({x} : Set Sphere) = ∅ := by
  have : Fact (Module.finrank ℝ Space = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  rw [eq_empty_iff_forall_notMem]
  intro y hy
  have hyx : y = x := mem_singleton_iff.mp (interior_subset hy)
  subst hyx
  let φ := stereographic' 2 (negami_negS y)
  have hy_src : y ∈ φ.source := by
    rw [stereographic'_source]
    exact (negami_negS_ne y).symm
  have hopen_im : IsOpen (φ '' (interior ({y} : Set Sphere) ∩ φ.source)) :=
    negami_stereographic_isOpen_image isOpen_interior
  rw [Metric.isOpen_iff] at hopen_im
  obtain ⟨r, hr, hball⟩ := hopen_im (φ y) ⟨y, ⟨hy, hy_src⟩, rfl⟩
  let w : EuclideanSpace ℝ (Fin 2) := φ y + WithLp.toLp 2 ![r / 2, 0]
  have hw_norm : ‖WithLp.toLp 2 ![r / 2, 0]‖ = r / 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.sqrt_sq_eq_abs]
    exact abs_of_pos (by linarith)
  have hw_ball : w ∈ Metric.ball (φ y) r := by
    rw [Metric.mem_ball, dist_eq_norm]
    simpa [w, hw_norm] using half_lt_self hr
  obtain ⟨z, ⟨hz_int, _⟩, hzw⟩ := hball hw_ball
  have hzy : z = y := mem_singleton_iff.mp (interior_subset hz_int)
  rw [hzy] at hzw
  have h0 : WithLp.toLp 2 ![r / 2, 0] = 0 := by
    have := congrArg (fun p => p - φ y) hzw.symm
    simpa [w] using this
  have hn : ‖WithLp.toLp 2 ![r / 2, 0]‖ = 0 := by rw [h0, norm_zero]
  rw [hw_norm] at hn
  linarith

lemma negami_interior_range_arc_eq_empty (γ : negami_I → Sphere)
    (hγ_cont : Continuous γ) (hγ_inj : Function.Injective γ) :
    interior (range γ) = ∅ := by
  have : Fact (Module.finrank ℝ Space = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  rw [eq_empty_iff_forall_notMem]
  intro x hx
  let O := interior (range γ)
  have hO_open : IsOpen O := isOpen_interior
  have hO_sub : O ⊆ range γ := interior_subset
  let φ := stereographic' 2 (negami_negS x)
  have hx_src : x ∈ φ.source := by
    rw [stereographic'_source]
    exact (negami_negS_ne x).symm
  have hopen_im : IsOpen (φ '' (O ∩ φ.source)) := negami_stereographic_isOpen_image hO_open
  rw [Metric.isOpen_iff] at hopen_im
  obtain ⟨r, hr, hball⟩ := hopen_im (φ x) ⟨x, ⟨hx, hx_src⟩, rfl⟩
  let u₁ : EuclideanSpace ℝ (Fin 2) := φ x + WithLp.toLp 2 ![r / 4, 0]
  let u₂ : EuclideanSpace ℝ (Fin 2) := φ x + WithLp.toLp 2 ![r / 2, 0]
  let u₃ : EuclideanSpace ℝ (Fin 2) := φ x + WithLp.toLp 2 ![3 * r / 4, 0]
  have hu_ball : u₁ ∈ Metric.ball (φ x) r ∧ u₂ ∈ Metric.ball (φ x) r ∧ u₃ ∈ Metric.ball (φ x) r := by
    refine ⟨?_, ?_, ?_⟩ <;>
    · rw [Metric.mem_ball, dist_eq_norm]
      simp only [u₁, u₂, u₃, add_sub_cancel_left, EuclideanSpace.norm_eq, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.sqrt_sq_eq_abs]
      rw [abs_of_pos (by linarith)]
      linarith
  have hu12 : u₁ ≠ u₂ := by
    intro h
    have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) h
    simp [u₁, u₂] at this
    linarith
  have hu13 : u₁ ≠ u₃ := by
    intro h
    have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) h
    simp [u₁, u₃] at this
    linarith
  have hu23 : u₂ ≠ u₃ := by
    intro h
    have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) h
    simp [u₂, u₃] at this
    linarith
  obtain ⟨z₁, ⟨hz₁O, _⟩, hzu₁⟩ := hball hu_ball.1
  obtain ⟨z₂, ⟨hz₂O, _⟩, hzu₂⟩ := hball hu_ball.2.1
  obtain ⟨z₃, ⟨hz₃O, _⟩, hzu₃⟩ := hball hu_ball.2.2
  have hz12 : z₁ ≠ z₂ := fun h => hu12 (hzu₁.symm.trans (congrArg φ h |>.trans hzu₂))
  have hz13 : z₁ ≠ z₃ := fun h => hu13 (hzu₁.symm.trans (congrArg φ h |>.trans hzu₃))
  have hz23 : z₂ ≠ z₃ := fun h => hu23 (hzu₂.symm.trans (congrArg φ h |>.trans hzu₃))
  have hex_x' : ∃ x' ∈ O, x' ≠ γ leftEnd ∧ x' ≠ γ rightEnd := by
    by_cases h1 : z₁ ≠ γ leftEnd ∧ z₁ ≠ γ rightEnd
    · exact ⟨z₁, hz₁O, h1⟩
    · by_cases h2 : z₂ ≠ γ leftEnd ∧ z₂ ≠ γ rightEnd
      · exact ⟨z₂, hz₂O, h2⟩
      · refine ⟨z₃, hz₃O, ?_, ?_⟩
        · intro heq
          rcases not_and_or.mp h1 with h1l | h1r
          · rw [not_not] at h1l; exact hz13 (h1l.trans heq.symm)
          · rw [not_not] at h1r
            rcases not_and_or.mp h2 with h2l | h2r
            · rw [not_not] at h2l; exact hz23 (h2l.trans heq.symm)
            · rw [not_not] at h2r; exact hz12 (h1r.trans h2r.symm)
        · intro heq
          rcases not_and_or.mp h1 with h1l | h1r
          · rw [not_not] at h1l
            rcases not_and_or.mp h2 with h2l | h2r
            · rw [not_not] at h2l; exact hz12 (h1l.trans h2l.symm)
            · rw [not_not] at h2r; exact hz23 (h2r.trans heq.symm)
          · rw [not_not] at h1r; exact hz13 (h1r.trans heq.symm)
  obtain ⟨x', hx'O, hx'l, hx'r⟩ := hex_x'
  obtain ⟨t₀, ht₀⟩ := hO_sub hx'O
  have ht₀_gt : 0 < t₀.1 := by
    rcases eq_or_lt_of_le t₀.2.1 with h0 | hlt
    · exact False.elim (hx'l (ht₀.symm.trans (congrArg γ (Subtype.ext h0.symm))))
    · exact hlt
  have ht₀_lt : t₀.1 < 1 := by
    rcases eq_or_lt_of_le t₀.2.2 with h1 | hlt
    · exact False.elim (hx'r (ht₀.symm.trans (congrArg γ (Subtype.ext h1))))
    · exact hlt
  let ψ := stereographic' 2 (negami_negS x')
  have hx'_src : x' ∈ ψ.source := by
    rw [stereographic'_source]
    exact (negami_negS_ne x').symm
  have hopen_im' : IsOpen (ψ '' (O ∩ ψ.source)) := negami_stereographic_isOpen_image hO_open
  rw [Metric.isOpen_iff] at hopen_im'
  obtain ⟨r', hr', hball'⟩ := hopen_im' (ψ x') ⟨x', ⟨hx'O, hx'_src⟩, rfl⟩
  let D := Metric.ball (ψ x') r' \ {ψ x'}
  let D' := ψ.symm '' D
  have hD_pc : IsPathConnected D := negami_isPathConnected_ball_sdiff (ψ x') hr'
  have hD'_conn : IsPreconnected D' :=
    (IsPathConnected.isConnected hD_pc).isPreconnected.image ψ.symm
      (ψ.continuousOn_invFun.mono (by rw [stereographic'_target]; exact subset_univ D))
  have hD'_sub : D' ⊆ range γ \ {x'} := by
    rintro y ⟨w, hwD, rfl⟩
    have hw_ball : w ∈ Metric.ball (ψ x') r' := hwD.1
    obtain ⟨z, ⟨hzO, hz_src⟩, hzw⟩ := hball' hw_ball
    have hzy : ψ.symm w = z := by rw [← hzw, ψ.left_inv hz_src]
    rw [hzy]
    refine ⟨hO_sub hzO, ?_⟩
    intro heq
    rw [mem_singleton_iff] at heq
    apply hwD.2
    rw [mem_singleton_iff, ← hzw, heq]
  let I₁ : Set negami_I := {t | t.1 ≤ t₀.1}
  let I₂ : Set negami_I := {t | t₀.1 ≤ t.1}
  have hI₁_compact : IsCompact I₁ :=
    (isClosed_le continuous_subtype_val continuous_const).isCompact
  have hI₂_compact : IsCompact I₂ :=
    (isClosed_le continuous_const continuous_subtype_val).isCompact
  let F₁ : Set Sphere := γ '' I₁
  let F₂ : Set Sphere := γ '' I₂
  have hF₁_closed : IsClosed F₁ := (hI₁_compact.image hγ_cont).isClosed
  have hF₂_closed : IsClosed F₂ := (hI₂_compact.image hγ_cont).isClosed
  have hD'_cov : D' ⊆ F₁ ∪ F₂ := by
    intro y hy
    obtain ⟨t, rfl⟩ := (hD'_sub hy).1
    rcases le_total t.1 t₀.1 with h | h
    · exact Or.inl ⟨t, h, rfl⟩
    · exact Or.inr ⟨t, h, rfl⟩
  have hD'_disj : D' ∩ (F₁ ∩ F₂) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro y ⟨hyD', ⟨t₁, ht₁, rfl⟩, ⟨t₂, ht₂, h12⟩⟩
    have heq : t₁ = t₂ := hγ_inj h12.symm
    rw [← heq] at ht₂
    have ht1_eq : t₁ = t₀ := Subtype.ext (le_antisymm ht₁ ht₂)
    rw [ht1_eq, ht₀] at hyD'
    exact (hD'_sub hyD').2 rfl
  let U' := ψ.symm '' Metric.ball (ψ x') r'
  have hU'_open : IsOpen U' := negami_stereographic_symm_isOpen_image Metric.isOpen_ball
  have hx'_U' : x' ∈ U' := ⟨ψ x', Metric.mem_ball_self hr', ψ.left_inv hx'_src⟩
  have hpre_open : IsOpen (γ ⁻¹' U') := hU'_open.preimage hγ_cont
  rw [Metric.isOpen_iff] at hpre_open
  obtain ⟨δ, hδ, hδ_ball⟩ := hpre_open t₀ (by simpa [ht₀] using hx'_U')
  let δ' := min (δ / 2) (min (t₀.1 / 2) ((1 - t₀.1) / 2))
  have hδ'_pos : 0 < δ' := by positivity
  let t₁ : negami_I := ⟨t₀.1 - δ', by
    linarith [min_le_right (δ / 2) (min (t₀.1 / 2) ((1 - t₀.1) / 2)),
      min_le_left (t₀.1 / 2) ((1 - t₀.1) / 2)], by linarith⟩
  let t₂ : negami_I := ⟨t₀.1 + δ', by linarith, by
    linarith [min_le_right (δ / 2) (min (t₀.1 / 2) ((1 - t₀.1) / 2)),
      min_le_right (t₀.1 / 2) ((1 - t₀.1) / 2)]⟩
  have ht₁_U' : γ t₁ ∈ U' := by
    apply hδ_ball
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    have : δ' ≤ δ / 2 := min_le_left _ _
    rw [show t₁.1 - t₀.1 = -δ' by simp [t₁], abs_neg, abs_of_pos hδ'_pos]
    linarith
  have ht₂_U' : γ t₂ ∈ U' := by
    apply hδ_ball
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    have : δ' ≤ δ / 2 := min_le_left _ _
    rw [show t₂.1 - t₀.1 = δ' by simp [t₂], abs_of_pos hδ'_pos]
    linarith
  have ht₁_ne : γ t₁ ≠ x' := by
    rw [← ht₀]
    intro h
    have := congrArg Subtype.val (hγ_inj h)
    simp [t₁] at this
    linarith
  have ht₂_ne : γ t₂ ≠ x' := by
    rw [← ht₀]
    intro h
    have := congrArg Subtype.val (hγ_inj h)
    simp [t₂] at this
    linarith
  have hne₁ : (D' ∩ F₁).Nonempty := by
    obtain ⟨w, hw_ball, hw_eq⟩ := ht₁_U'
    have hw_ne : w ≠ ψ x' := by
      intro h
      apply ht₁_ne
      rw [← hw_eq, h]
      exact ψ.left_inv hx'_src
    refine ⟨γ t₁, ⟨w, ⟨hw_ball, hw_ne⟩, hw_eq⟩, ⟨t₁, ?_, rfl⟩⟩
    change t₁.1 ≤ t₀.1
    dsimp only [t₁]
    linarith
  have hne₂ : (D' ∩ F₂).Nonempty := by
    obtain ⟨w, hw_ball, hw_eq⟩ := ht₂_U'
    have hw_ne : w ≠ ψ x' := by
      intro h
      apply ht₂_ne
      rw [← hw_eq, h]
      exact ψ.left_inv hx'_src
    refine ⟨γ t₂, ⟨w, ⟨hw_ball, hw_ne⟩, hw_eq⟩, ⟨t₂, ?_, rfl⟩⟩
    change t₀.1 ≤ t₂.1
    dsimp only [t₂]
    linarith
  obtain ⟨y, hy⟩ :=
    isPreconnected_closed_iff.mp hD'_conn F₁ F₂ hF₁_closed hF₂_closed hD'_cov hne₁ hne₂
  rw [hD'_disj] at hy
  exact hy

lemma negami_exists_not_mem_finset_closed (F : Finset (Set Sphere))
    (hF : ∀ S ∈ F, IsClosed S ∧ interior S = ∅) :
    ∃ z : Sphere, ∀ S ∈ F, z ∉ S := by
  have hopen : ∃ U : Set Sphere, IsOpen U ∧ U.Nonempty ∧ ∀ S ∈ F, Disjoint U S := by
    induction F using Finset.induction_on with
    | empty =>
      have hx_norm : WithLp.toLp 2 ![1, 0, 0] ∈ Metric.sphere (0 : Space) 1 := by
        simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
      exact ⟨univ, isOpen_univ, ⟨⟨WithLp.toLp 2 ![1, 0, 0], hx_norm⟩, mem_univ _⟩, by simp⟩
    | @insert S F _ ih =>
      obtain ⟨U, hU_open, hU_ne, hU_disj⟩ :=
        ih (fun T hT => hF T (Finset.mem_insert_of_mem hT))
      obtain ⟨hS_closed, hS_int⟩ := hF S (Finset.mem_insert_self S F)
      refine ⟨U ∩ Sᶜ, hU_open.inter hS_closed.isOpen_compl, ?_, ?_⟩
      · by_contra h_empty
        rw [not_nonempty_iff_eq_empty] at h_empty
        have hUS : U ⊆ S := by
          intro x hx
          by_contra hxS
          have hmem : x ∈ U ∩ Sᶜ := ⟨hx, hxS⟩
          rw [h_empty] at hmem
          exact hmem
        have hU_int : U ⊆ interior S := interior_maximal hUS hU_open
        rw [hS_int, subset_empty_iff] at hU_int
        obtain ⟨x, hx⟩ := hU_ne
        rw [hU_int] at hx
        exact hx
      · intro T hT
        rcases Finset.mem_insert.mp hT with rfl | hTF
        · rw [Set.disjoint_left]
          intro x hx
          exact hx.2
        · exact (hU_disj T hTF).mono_left inter_subset_left
  obtain ⟨U, _, ⟨z, hzU⟩, hdisj⟩ := hopen
  exact ⟨z, fun S hS hzS => (Set.disjoint_left.mp (hdisj S hS)) hzU hzS⟩

end OMA.R_wp_negami_s_conjecture_on_projective_plane_embeddings_of_graphs_with_planar_covers_R1

open Set SimpleGraph
open OMA.S_wp_negami_s_conjecture_on_projective_plane_embeddings_of_graphs_with_planar_covers
open OMA.R_wp_negami_s_conjecture_on_projective_plane_embeddings_of_graphs_with_planar_covers_R1

theorem OMA.solution :
    OMA.R_wp_negami_s_conjecture_on_projective_plane_embeddings_of_graphs_with_planar_covers_R1.H1 := by
  classical
  intro V _ G ⟨p, arc, harc, hdisj⟩
  choose liftV hliftV using fun v : V => Quotient.exists_rep (p v)
  let q : V × Bool → Sphere := fun wb => if wb.2 then negami_negS (liftV wb.1) else liftV wb.1
  have hnegS_q : ∀ v b, negami_negS (q (v, b)) = q (v, !b) := by
    intro v b
    cases b <;> simp [q, negami_negS_negS]
  have hq_π : ∀ wb : V × Bool, negami_π (q wb) = p wb.1 := by
    rintro ⟨v, b⟩
    cases b
    · exact hliftV v
    · exact (negami_π_negS (liftV v)).trans (hliftV v)
  have hq_inj : Function.Injective q := by
    rintro ⟨v1, b1⟩ ⟨v2, b2⟩ hqeq
    have hp_eq : p v1 = p v2 := by
      rw [← hq_π (v1, b1), ← hq_π (v2, b2), hqeq]
    have hv_eq : v1 = v2 := p.injective hp_eq
    subst hv_eq
    cases b1 <;> cases b2
    · rfl
    · exact False.elim ((negami_negS_ne (liftV v1)).symm hqeq)
    · exact False.elim ((negami_negS_ne (liftV v1)) hqeq)
    · rfl
  choose u₀ v₀ hu₀ hv₀ huv₀ he_eq hpu₀ hpv₀ using negami_arc_endpoints p arc harc
  choose lift0 hlift0_cont hlift0_left hlift0_π using fun e : G.edgeSet =>
    negami_lift_path (arc e) (harc e).1 (q (u₀ e, false))
      ((hq_π (u₀ e, false)).trans (hpu₀ e))
  let σ : G.edgeSet → Bool := fun e => if lift0 e rightEnd = liftV (v₀ e) then false else true
  have hlift0_right : ∀ e : G.edgeSet, lift0 e rightEnd = q (v₀ e, σ e) := by
    intro e
    have hπ : negami_π (lift0 e rightEnd) = negami_π (liftV (v₀ e)) :=
      (hlift0_π e rightEnd).trans ((hpv₀ e).symm.trans (hliftV (v₀ e)).symm)
    rcases (negami_π_eq_iff _ _).mp hπ with h | h
    · dsimp only [σ, q]
      rw [if_pos h]
      exact h
    · have hne : lift0 e rightEnd ≠ liftV (v₀ e) := by
        rw [h]
        exact negami_negS_ne _
      dsimp only [σ, q]
      rw [if_neg hne]
      exact h
  let H : SimpleGraph (V × Bool) := negami_doubleGraph G σ
  let projE : H.edgeSet → G.edgeSet := fun eH =>
    ⟨Sym2.map Prod.fst eH.val, by
      cases he : eH.val using Sym2.ind with
      | _ x y =>
        have hadj := eH.2
        rw [he] at hadj
        exact hadj.1⟩
  let liftArc : H.edgeSet → negami_I → Sphere := fun eH =>
    if (u₀ (projE eH), false) ∈ eH.val then lift0 (projE eH)
    else negami_negS ∘ lift0 (projE eH)
  have hliftArc_π : ∀ eH t, negami_π (liftArc eH t) = arc (projE eH) t := by
    intro eH t
    dsimp only [liftArc]
    split_ifs
    · exact hlift0_π _ t
    · exact (negami_π_negS _).trans (hlift0_π _ t)
  have hliftArc_cont : ∀ eH, Continuous (liftArc eH) := by
    intro eH
    dsimp only [liftArc]
    split_ifs
    · exact hlift0_cont _
    · exact negami_continuous_negS.comp (hlift0_cont _)
  have hliftArc_inj : ∀ eH, Function.Injective (liftArc eH) := by
    intro eH t₁ t₂ h
    exact (harc (projE eH)).2.1
      ((hliftArc_π eH t₁).symm.trans (congrArg negami_π h |>.trans (hliftArc_π eH t₂)))
  have hliftArc_edge_eq : ∀ eH : H.edgeSet,
      (eH.val = s((u₀ (projE eH), false), (v₀ (projE eH), σ (projE eH))) ∧
        (u₀ (projE eH), false) ∈ eH.val) ∨
      (eH.val = s((u₀ (projE eH), true), (v₀ (projE eH), !(σ (projE eH)))) ∧
        (u₀ (projE eH), false) ∉ eH.val) := by
    intro eH
    cases he : eH.val using Sym2.ind with
    | _ x y =>
      have hadj : H.Adj x y := by
        have h2 := eH.2
        rw [he] at h2
        exact h2
      have hfst : s(x.1, y.1) = s(u₀ (projE eH), v₀ (projE eH)) := by
        rw [← he_eq (projE eH)]
        dsimp only [projE]
        rw [he, Sym2.map_pair_eq]
      have hpair : (x.1 = u₀ (projE eH) ∧ y.1 = v₀ (projE eH)) ∨
          (x.1 = v₀ (projE eH) ∧ y.1 = u₀ (projE eH)) :=
        Sym2.eq_iff.mp hfst
      have hxor : xor x.2 y.2 = σ (projE eH) := by
        obtain ⟨hadjG, hx⟩ := hadj
        convert hx using 2
        exact Subtype.ext (by dsimp only [projE]; rw [he, Sym2.map_pair_eq])
      have hu_ne_v := huv₀ (projE eH)
      rcases hpair with ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩
      · cases hb : x.2
        · have hy2 : y.2 = σ (projE eH) := by
            rw [hb] at hxor
            exact (by decide : ∀ a b : Bool, xor false a = b → a = b) _ _ hxor
          have hx_eq : x = (u₀ (projE eH), false) := Prod.ext hx1 hb
          have hy_eq : y = (v₀ (projE eH), σ (projE eH)) := Prod.ext hy1 hy2
          left
          refine ⟨by rw [← hx_eq, ← hy_eq], ?_⟩
          rw [← hx_eq]
          exact Sym2.mem_mk_left x y
        · have hy2 : y.2 = !(σ (projE eH)) := by
            rw [hb] at hxor
            exact (by decide : ∀ a b : Bool, xor true a = b → a = !b) _ _ hxor
          have hx_eq : x = (u₀ (projE eH), true) := Prod.ext hx1 hb
          have hy_eq : y = (v₀ (projE eH), !(σ (projE eH))) := Prod.ext hy1 hy2
          right
          refine ⟨by rw [← hx_eq, ← hy_eq], ?_⟩
          intro hmem
          rcases Sym2.mem_iff.mp hmem with h1 | h2
          · have : (false : Bool) = true := (congrArg Prod.snd h1).trans hb
            cases this
          · exact hu_ne_v ((congrArg Prod.fst h2).trans hy1)
      · cases hb : y.2
        · have hx2 : x.2 = σ (projE eH) := by
            rw [hb] at hxor
            exact (by decide : ∀ a b : Bool, xor a false = b → a = b) _ _ hxor
          have hx_eq : x = (v₀ (projE eH), σ (projE eH)) := Prod.ext hx1 hx2
          have hy_eq : y = (u₀ (projE eH), false) := Prod.ext hy1 hb
          left
          refine ⟨by rw [← hx_eq, ← hy_eq]; exact Sym2.eq_swap, ?_⟩
          rw [← hy_eq]
          exact Sym2.mem_mk_right x y
        · have hx2 : x.2 = !(σ (projE eH)) := by
            rw [hb] at hxor
            exact (by decide : ∀ a b : Bool, xor a true = b → a = !b) _ _ hxor
          have hx_eq : x = (v₀ (projE eH), !(σ (projE eH))) := Prod.ext hx1 hx2
          have hy_eq : y = (u₀ (projE eH), true) := Prod.ext hy1 hb
          right
          refine ⟨by rw [← hx_eq, ← hy_eq]; exact Sym2.eq_swap, ?_⟩
          intro hmem
          rcases Sym2.mem_iff.mp hmem with h1 | h2
          · exact hu_ne_v ((congrArg Prod.fst h1).trans hx1)
          · have : (false : Bool) = true := (congrArg Prod.snd h2).trans hb
            cases this
  have hliftArc_ends : ∀ eH : H.edgeSet,
      ({liftArc eH leftEnd, liftArc eH rightEnd} : Set Sphere) = q '' {w : V × Bool | w ∈ eH.val} := by
    intro eH
    rcases hliftArc_edge_eq eH with ⟨he_eq', hmem⟩ | ⟨he_eq', hnmem⟩
    · have hl : liftArc eH leftEnd = q (u₀ (projE eH), false) := by
        dsimp only [liftArc]; rw [if_pos hmem]; exact hlift0_left _
      have hr : liftArc eH rightEnd = q (v₀ (projE eH), σ (projE eH)) := by
        dsimp only [liftArc]; rw [if_pos hmem]; exact hlift0_right _
      rw [hl, hr, he_eq']
      ext x
      simp only [mem_insert_iff, mem_singleton_iff, mem_image, mem_setOf_eq, Sym2.mem_iff]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨_, Or.inl rfl, rfl⟩
        · exact ⟨_, Or.inr rfl, rfl⟩
      · rintro ⟨w, rfl | rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
    · have hl : liftArc eH leftEnd = q (u₀ (projE eH), true) := by
        dsimp only [liftArc]; rw [if_neg hnmem]
        change negami_negS (lift0 (projE eH) leftEnd) = _
        rw [hlift0_left _]
        exact hnegS_q _ false
      have hr : liftArc eH rightEnd = q (v₀ (projE eH), !(σ (projE eH))) := by
        dsimp only [liftArc]; rw [if_neg hnmem]
        change negami_negS (lift0 (projE eH) rightEnd) = _
        rw [hlift0_right _]
        exact hnegS_q _ _
      rw [hl, hr, he_eq']
      ext x
      simp only [mem_insert_iff, mem_singleton_iff, mem_image, mem_setOf_eq, Sym2.mem_iff]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨_, Or.inl rfl, rfl⟩
        · exact ⟨_, Or.inr rfl, rfl⟩
      · rintro ⟨w, rfl | rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
  have hliftArc_vert : ∀ eH : H.edgeSet,
      range (liftArc eH) ∩ range q ⊆ q '' {w : V × Bool | w ∈ eH.val} := by
    rintro eH x ⟨⟨t, rfl⟩, ⟨w, hqw⟩⟩
    have hπ : arc (projE eH) t = p w.1 := by
      rw [← hliftArc_π eH t, ← hqw, hq_π w]
    have hmem : arc (projE eH) t ∈ range (arc (projE eH)) ∩ range p :=
      ⟨⟨t, rfl⟩, ⟨w.1, hπ.symm⟩⟩
    have hsub := (harc (projE eH)).2.2.2 hmem
    rw [← (harc (projE eH)).2.2.1] at hsub
    have hlr : t = leftEnd ∨ t = rightEnd := by
      rcases hsub with h | h
      · exact Or.inl ((harc (projE eH)).2.1 h)
      · exact Or.inr ((harc (projE eH)).2.1 h)
    rw [← hliftArc_ends eH]
    rcases hlr with rfl | rfl
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ (mem_singleton _)
  have hliftArc_disj : ∀ eH fH : H.edgeSet, eH ≠ fH →
      range (liftArc eH) ∩ range (liftArc fH) ⊆ q '' {w : V × Bool | w ∈ eH.val ∧ w ∈ fH.val} := by
    rintro eH fH hef x ⟨⟨t, rfl⟩, ⟨s, hts⟩⟩
    by_cases hproj : projE eH = projE fH
    · have ht_eq_s : t = s := by
        apply (harc (projE eH)).2.1
        calc
          arc (projE eH) t = negami_π (liftArc eH t) := (hliftArc_π eH t).symm
          _ = negami_π (liftArc fH s) := congrArg negami_π hts.symm
          _ = arc (projE fH) s := hliftArc_π fH s
          _ = arc (projE eH) s := by rw [hproj]
      subst ht_eq_s
      exfalso
      rcases hliftArc_edge_eq eH with ⟨he1, hmem_e⟩ | ⟨he1, hnmem_e⟩ <;>
        rcases hliftArc_edge_eq fH with ⟨hf1, hmem_f⟩ | ⟨hf1, hnmem_f⟩
      · apply hef
        apply Subtype.ext
        rw [he1, hf1, hproj]
      · dsimp only [liftArc] at hts
        rw [if_pos hmem_e, if_neg hnmem_f, hproj] at hts
        exact (negami_negS_ne _) hts
      · dsimp only [liftArc] at hts
        rw [if_neg hnmem_e, if_pos hmem_f, hproj] at hts
        exact (negami_negS_ne _) hts.symm
      · apply hef
        apply Subtype.ext
        rw [he1, hf1, hproj]
    · have hmem_inter : arc (projE eH) t ∈ range (arc (projE eH)) ∩ range (arc (projE fH)) :=
        ⟨⟨t, rfl⟩, ⟨s, (hliftArc_π fH s).symm.trans ((congrArg negami_π hts).trans (hliftArc_π eH t))⟩⟩
      have hsub := hdisj (projE eH) (projE fH) hproj hmem_inter
      obtain ⟨v, ⟨hve, hvf⟩, hv_eq⟩ := hsub
      have hve_or : p v ∈ ({arc (projE eH) leftEnd, arc (projE eH) rightEnd} : Set ProjectivePlane) := by
        rw [(harc (projE eH)).2.2.1]; exact ⟨v, hve, rfl⟩
      have hvf_or : p v ∈ ({arc (projE fH) leftEnd, arc (projE fH) rightEnd} : Set ProjectivePlane) := by
        rw [(harc (projE fH)).2.2.1]; exact ⟨v, hvf, rfl⟩
      have ht_lr : t = leftEnd ∨ t = rightEnd := by
        have h1 : arc (projE eH) t = p v := hv_eq.symm
        rw [← h1] at hve_or
        rcases hve_or with h | h
        · exact Or.inl ((harc (projE eH)).2.1 h)
        · exact Or.inr ((harc (projE eH)).2.1 h)
      have hs_lr : s = leftEnd ∨ s = rightEnd := by
        have h1 : arc (projE fH) s = p v := by
          rw [← hliftArc_π fH s, hts, hliftArc_π eH t, hv_eq]
        rw [← h1] at hvf_or
        rcases hvf_or with h | h
        · exact Or.inl ((harc (projE fH)).2.1 h)
        · exact Or.inr ((harc (projE fH)).2.1 h)
      have hx_e : liftArc eH t ∈ q '' {w : V × Bool | w ∈ eH.val} := by
        rw [← hliftArc_ends eH]
        rcases ht_lr with rfl | rfl
        · exact mem_insert _ _
        · exact mem_insert_of_mem _ (mem_singleton _)
      have hx_f : liftArc fH s ∈ q '' {w : V × Bool | w ∈ fH.val} := by
        rw [← hliftArc_ends fH]
        rcases hs_lr with rfl | rfl
        · exact mem_insert _ _
        · exact mem_insert_of_mem _ (mem_singleton _)
      obtain ⟨w₁, hw₁e, hqw₁⟩ := hx_e
      obtain ⟨w₂, hw₂f, hqw₂⟩ := hx_f
      have hw_eq : w₁ = w₂ := hq_inj (hqw₁.trans (hts.symm.trans hqw₂.symm))
      subst hw_eq
      exact ⟨w₁, ⟨hw₁e, hw₂f⟩, hqw₁⟩
  let : Fintype (V × Bool) := Fintype.ofFinite (V × Bool)
  let : Fintype H.edgeSet := Fintype.ofFinite H.edgeSet
  let F_pts : Finset (Set Sphere) := Finset.univ.image fun w : V × Bool => ({q w} : Set Sphere)
  let F_edges : Finset (Set Sphere) := Finset.univ.image fun eH : H.edgeSet => range (liftArc eH)
  obtain ⟨z₀, hz₀⟩ := negami_exists_not_mem_finset_closed (F_pts ∪ F_edges) (by
    intro S hS
    rcases Finset.mem_union.mp hS with hS | hS
    · obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hS
      exact ⟨isClosed_singleton, negami_singleton_interior_eq_empty _⟩
    · obtain ⟨eH, _, rfl⟩ := Finset.mem_image.mp hS
      exact ⟨(isCompact_range (hliftArc_cont eH)).isClosed,
        negami_interior_range_arc_eq_empty _ (hliftArc_cont eH) (hliftArc_inj eH)⟩)
  have hz₀_pts : ∀ w : V × Bool, q w ≠ z₀ := by
    intro w h
    apply hz₀ ({q w} : Set Sphere) (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨w, Finset.mem_univ w, rfl⟩))
    exact h.symm
  have hz₀_edges : ∀ eH : H.edgeSet, ∀ t : negami_I, liftArc eH t ≠ z₀ := by
    intro eH t h
    apply hz₀ (range (liftArc eH)) (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨eH, Finset.mem_univ eH, rfl⟩))
    exact ⟨t, h⟩
  have : Fact (Module.finrank ℝ Space = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let φ := stereographic' 2 z₀
  have hq_src : ∀ w : V × Bool, q w ∈ φ.source := by
    intro w
    rw [stereographic'_source]
    exact hz₀_pts w
  have harc_src : ∀ eH : H.edgeSet, ∀ t : negami_I, liftArc eH t ∈ φ.source := by
    intro eH t
    rw [stereographic'_source]
    exact hz₀_edges eH t
  let p₂ : (V × Bool) ↪ EuclideanSpace ℝ (Fin 2) :=
    ⟨fun w => φ (q w), fun w₁ w₂ h => hq_inj (φ.injOn (hq_src w₁) (hq_src w₂) h)⟩
  let arc₂ : H.edgeSet → negami_I → EuclideanSpace ℝ (Fin 2) :=
    fun eH t => φ (liftArc eH t)
  refine ⟨V × Bool, inferInstance, H, Prod.fst, ⟨p₂, arc₂, ?_, ?_⟩, ?_, ?_⟩
  · intro eH
    refine ⟨φ.continuousOn.comp_continuous (hliftArc_cont eH) (harc_src eH), ?_, ?_, ?_⟩
    · intro t₁ t₂ h
      exact hliftArc_inj eH (φ.injOn (harc_src eH t₁) (harc_src eH t₂) h)
    · have hset : ({arc₂ eH leftEnd, arc₂ eH rightEnd} : Set (EuclideanSpace ℝ (Fin 2))) =
          φ '' ({liftArc eH leftEnd, liftArc eH rightEnd} : Set Sphere) := by
        ext y
        constructor
        · rintro (rfl | rfl)
          · exact ⟨liftArc eH leftEnd, Or.inl rfl, rfl⟩
          · exact ⟨liftArc eH rightEnd, Or.inr rfl, rfl⟩
        · rintro ⟨x, rfl | rfl, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
      rw [hset, hliftArc_ends eH, image_image]
      rfl
    · rintro y ⟨⟨t, rfl⟩, ⟨w, hqw⟩⟩
      have hsrc : liftArc eH t = q w :=
        φ.injOn (harc_src eH t) (hq_src w) hqw.symm
      obtain ⟨w', hw', hqw'⟩ := hliftArc_vert eH ⟨⟨t, rfl⟩, ⟨w, hsrc.symm⟩⟩
      refine ⟨w', hw', ?_⟩
      change φ (q w') = φ (liftArc eH t)
      rw [hqw']
  · rintro eH fH hef y ⟨⟨t, rfl⟩, ⟨s, hts⟩⟩
    have hsrc : liftArc eH t = liftArc fH s :=
      φ.injOn (harc_src eH t) (harc_src fH s) hts.symm
    obtain ⟨w, hw, hqw⟩ := hliftArc_disj eH fH hef ⟨⟨t, rfl⟩, ⟨s, hsrc.symm⟩⟩
    refine ⟨w, hw, ?_⟩
    change φ (q w) = φ (liftArc eH t)
    rw [hqw]
  · intro v
    exact ⟨(v, false), rfl⟩
  · rintro ⟨v, b⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨u, c⟩ ⟨hadj, _⟩
      exact hadj
    · rintro ⟨u₁, c₁⟩ ⟨hadj₁, hxor₁⟩ ⟨u₂, c₂⟩ ⟨hadj₂, hxor₂⟩ heq
      have hu : u₁ = u₂ := heq
      subst hu
      have hsub : (⟨s(v, u₁), hadj₁⟩ : G.edgeSet) = ⟨s(v, u₁), hadj₂⟩ := rfl
      have hc : c₁ = c₂ := by
        have h1 : xor b c₁ = xor b c₂ := hxor₁.trans (congrArg σ hsub |>.trans hxor₂.symm)
        cases b <;> cases c₁ <;> cases c₂ <;> first | rfl | cases h1
      exact Prod.ext rfl hc
    · intro u hu
      refine ⟨(u, xor b (σ ⟨s(v, u), hu⟩)), ⟨hu, ?_⟩, rfl⟩
      cases b <;> cases σ ⟨s(v, u), hu⟩ <;> rfl
