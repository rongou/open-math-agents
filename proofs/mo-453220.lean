import OMAStatements.S_mo_453220
import Mathlib

-- Problem: mo-453220
-- Upstream: https://mathoverflow.net/questions/453220
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_453220
open OMA.S_mo_453220

variable {d : ℕ}

def U (u : Fin d → ℤ) : Fin d → ℚ := fun i => u i

lemma dot_shift (m u : Fin d → ℤ) (v : Fin d → ℚ) (t : ℚ) :
    dotQ m (v + t • U u) = dotQ m v + t * dotQ m (U u) := by
  unfold dotQ U
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma dot_cast (m u : Fin d → ℤ) : dotQ m (U u) = (dotZ m u : ℚ) := by
  simp [dotQ, dotZ, U]

lemma dot_neg (m : Fin d → ℤ) (v : Fin d → ℚ) : dotQ m (-v) = -dotQ m v := by
  simp [dotQ, Finset.sum_neg_distrib]

lemma dot_add (m : Fin d → ℤ) (v w : Fin d → ℚ) :
    dotQ m (v+w) = dotQ m v + dotQ m w := by
  simp [dotQ, mul_add, Finset.sum_add_distrib]

lemma dot_smul (m : Fin d → ℤ) (t : ℚ) (v : Fin d → ℚ) :
    dotQ m (t • v) = t * dotQ m v := by
  unfold dotQ
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [Pi.smul_apply, smul_eq_mul]
  ring

lemma dot_sub_left (p q : Fin d → ℤ) (v : Fin d → ℚ) :
    dotQ (q-p) v = dotQ q v - dotQ p v := by
  simp [dotQ, sub_mul, Finset.sum_sub_distrib]

lemma cone_add {σ : RatCone d} {v w : Fin d → ℚ}
    (hv : memCone σ v) (hw : memCone σ w) : memCone σ (v+w) := by
  intro m hm
  rw [dot_add]
  exact add_nonneg (hv m hm) (hw m hm)

lemma cone_smul {σ : RatCone d} {v : Fin d → ℚ} {t : ℚ}
    (hv : memCone σ v) (ht : 0 ≤ t) : memCone σ (t • v) := by
  intro m hm
  rw [dot_smul]
  exact mul_nonneg ht (hv m hm)

lemma face_subset {τ σ : RatCone d} (h : IsFace τ σ) {v : Fin d → ℚ}
    (hv : memCone τ v) : memCone σ v := by
  obtain ⟨m, _, h⟩ := h
  exact ((h v).mp hv).1

lemma ray_mem {ρ : RatCone d} {u : Fin d → ℤ}
    (hr : IsRay ρ u) : memCone ρ (U u) := by
  exact (hr.2 _).2 ⟨1, by norm_num, by funext i; simp [U]⟩

lemma large_shift (L : List (Fin d → ℤ)) (u : Fin d → ℤ) (v : Fin d → ℚ) :
    ∃ T : ℚ, 0 ≤ T ∧ ∀ m ∈ L, ∀ t ≥ T,
      (0 < dotQ m (U u) → 0 ≤ dotQ m (v + t • U u)) ∧
      (dotQ m (U u) < 0 → dotQ m (v + t • U u) < 0) := by
  induction L with
  | nil => exact ⟨0, le_rfl, by simp⟩
  | cons a L ih =>
    obtain ⟨T, hT, hL⟩ := ih
    let B := |dotQ a v| / |dotQ a (U u)| + 1
    refine ⟨max T B, hT.trans (le_max_left ..), ?_⟩
    intro m hm t ht
    rcases List.mem_cons.mp hm with rfl | hm
    · have hb : B ≤ t := (le_max_right ..).trans ht
      rw [dot_shift]
      constructor
      · intro hp
        dsimp [B] at hb
        rw [abs_of_pos hp] at hb
        have hh : |dotQ m v| ≤ (t-1) * dotQ m (U u) :=
          (div_le_iff₀ hp).mp (by linarith)
        have := neg_abs_le (dotQ m v)
        linarith
      · intro hp
        dsimp [B] at hb
        rw [abs_of_neg hp] at hb
        have hh : |dotQ m v| ≤ (t-1) * (-dotQ m (U u)) :=
          (div_le_iff₀ (neg_pos.mpr hp)).mp (by linarith)
        have := le_abs_self (dotQ m v)
        linarith
    · exact hL m hm t ((le_max_left ..).trans ht)

lemma star_mem {u : Fin d → ℤ} {σ : RatCone d} {v : Fin d → ℚ} :
    memCone (starCone u σ) v ↔
      ∀ m ∈ σ.ineqs, dotQ m (U u) = 0 → 0 ≤ dotQ m v := by
  simp [memCone, starCone, List.mem_filter, dot_cast, and_imp]

lemma projection {u : Fin d → ℤ} {σ : RatCone d}
    (hu : memCone σ (U u)) (v : Fin d → ℚ) :
    memCone (starCone u σ) v ↔ ∃ w : Fin d → ℚ, memCone σ w ∧ ModRay u v w := by
  constructor
  · intro hv
    obtain ⟨T, _, hT⟩ := large_shift σ.ineqs u v
    refine ⟨v + T • U u, ?_, -T, ?_⟩
    · intro m hm
      rcases (hu m hm).eq_or_lt with he | hp
      · rw [dot_shift, ← he, mul_zero, add_zero]
        exact star_mem.mp hv m hm he.symm
      · exact (hT m hm T le_rfl).1 hp
    · intro i
      simp [U, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  · rintro ⟨w, hw, t, ht⟩
    have he : v = w + t • U u := by
      funext i
      have hi := ht i
      simp [U, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    apply star_mem.mpr
    intro m hm hz
    rw [he, dot_shift, hz, mul_zero, add_zero]
    exact hw m hm

lemma star_shift {u : Fin d → ℤ} {σ : RatCone d} (v : Fin d → ℚ) (t : ℚ) :
    memCone (starCone u σ) (v + t • U u) ↔ memCone (starCone u σ) v := by
  simp only [star_mem, dot_shift]
  constructor <;> intro h m hm hz <;> simpa [hz] using h m hm hz

lemma subset_star {u : Fin d → ℤ} {σ : RatCone d} {v : Fin d → ℚ}
    (hv : memCone σ v) : memCone (starCone u σ) v :=
  star_mem.mpr fun m hm _ => hv m hm

lemma same_star {u : Fin d → ℤ} {σ τ : RatCone d}
    (h : SameCone σ τ) (hu : memCone σ (U u)) :
    SameCone (starCone u σ) (starCone u τ) := by
  intro v
  rw [projection hu, projection ((h _).mp hu)]
  constructor <;> rintro ⟨w, hw, ht⟩
  · exact ⟨w, (h w).mp hw, ht⟩
  · exact ⟨w, (h w).mpr hw, ht⟩

lemma inter_mem {σ τ : RatCone d} {v : Fin d → ℚ} :
    memCone (interCone σ τ) v ↔ memCone σ v ∧ memCone τ v := by
  simp only [memCone, interCone, List.mem_append]
  constructor
  · intro h
    exact ⟨fun m hm => h m (Or.inl hm), fun m hm => h m (Or.inr hm)⟩
  · rintro ⟨h1,h2⟩ m (hm|hm)
    · exact h1 m hm
    · exact h2 m hm

lemma star_inter (u : Fin d → ℤ) (σ τ : RatCone d) :
    SameCone (interCone (starCone u σ) (starCone u τ)) (starCone u (interCone σ τ)) := by
  intro v
  rw [inter_mem]
  simp only [star_mem, interCone, List.mem_append]
  constructor
  · rintro ⟨h1,h2⟩ m (hm|hm) hz
    · exact h1 m hm hz
    · exact h2 m hm hz
  · intro h
    exact ⟨fun m hm => h m (Or.inl hm), fun m hm => h m (Or.inr hm)⟩

lemma dual_star {u : Fin d → ℤ} {σ : RatCone d} (hu : memCone σ (U u))
    (m : Fin d → ℤ) :
    InDualCone (starCone u σ) m ↔ InDualCone σ m ∧ dotZ m u = 0 := by
  constructor
  · intro h
    refine ⟨fun v hv => h v (subset_star hv), ?_⟩
    have hp : memCone (starCone u σ) (U u) := subset_star hu
    have hn : memCone (starCone u σ) (-U u) :=
      star_mem.mpr fun m _ hz => by rw [dot_neg, hz, neg_zero]
    have h1 := h _ hp
    have h2 := h _ hn
    rw [dot_neg] at h2
    have hz : dotQ m (U u) = 0 := by linarith
    exact_mod_cast (dot_cast m u).symm.trans hz
  · rintro ⟨h,hz⟩ v hv
    obtain ⟨w, hw, t, ht⟩ := (projection hu v).mp hv
    have he : v = w + t • U u := by
      funext i
      have hi := ht i
      simp [U, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    rw [he, dot_shift, dot_cast, hz, Int.cast_zero, mul_zero, add_zero]
    exact h w hw

end OMA.Aux_mo_453220

namespace OMA.Aux_mo_453220
open OMA.S_mo_453220
variable {d : ℕ}

lemma ray_subset {ρ σ : RatCone d} {u : Fin d → ℤ}
    (hr : IsRay ρ u) (hu : memCone σ (U u)) :
    ∀ v, memCone ρ v → memCone σ v := by
  intro v hv
  obtain ⟨c, hc, rfl⟩ := (hr.2 v).mp hv
  exact cone_smul hu hc

lemma ray_face {Δ : Fan d} {ρ σ : RatCone d} {u : Fin d → ℤ}
    (hρ : ρ ∈ Δ.cones) (hσ : σ ∈ Δ.cones)
    (hr : IsRay ρ u) (hu : memCone σ (U u)) : IsFace ρ σ := by
  obtain ⟨m, hm, he⟩ := (Δ.inter_face ρ hρ σ hσ).2
  refine ⟨m, hm, fun v => ?_⟩
  rw [← he, inter_mem]
  exact ⟨fun hv => ⟨hv, ray_subset hr hu v hv⟩, And.left⟩

lemma strong_star {ρ σ : RatCone d} {u : Fin d → ℤ}
    (hr : IsRay ρ u) (hf : IsFace ρ σ) (_hs : IsStronglyConvex σ)
    (v : Fin d → ℚ) (hv : memCone (starCone u σ) v)
    (hn : memCone (starCone u σ) (-v)) : ModRay u v 0 := by
  have hu := face_subset hf (ray_mem hr)
  obtain ⟨w, hw, t, ht⟩ := (projection hu v).mp hv
  obtain ⟨z, hz, s, hsz⟩ := (projection hu (-v)).mp hn
  obtain ⟨m, hm, he⟩ := hf
  have hmu := ((he _).mp (ray_mem hr)).2
  have hsum : w + z = (-(t+s)) • U u := by
    funext i
    have h1 := ht i
    have h2 := hsz i
    simp [U, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply] at *
    linarith
  have h1 := hm w hw
  have h2 := hm z hz
  have h3 : dotQ m (w+z) = 0 := by rw [hsum, dot_smul, hmu, mul_zero]
  rw [dot_add] at h3
  have hwr : memCone ρ w := (he _).mpr ⟨hw, by linarith⟩
  obtain ⟨c, _, hc⟩ := (hr.2 w).mp hwr
  refine ⟨t+c, fun i => ?_⟩
  have h := ht i
  rw [hc] at h
  simp at h ⊢
  linarith

lemma face_star {ρ σ τ : RatCone d} {u : Fin d → ℤ}
    (hr : IsRay ρ u) (hf : IsFace τ σ) (hρτ : IsFace ρ τ) :
    IsQuotFace u (starCone u τ) (starCone u σ) := by
  have hut := face_subset hρτ (ray_mem hr)
  have hus := face_subset hf hut
  obtain ⟨m, hm, he⟩ := hf
  have hz := ((he _).mp hut).2
  have hz' : dotZ m u = 0 := by
    rw [dot_cast] at hz
    exact_mod_cast hz
  refine ⟨m, hz', (dual_star hus m).mpr ⟨hm,hz'⟩, fun v => ?_⟩
  rw [projection hut, projection hus]
  constructor
  · rintro ⟨w, hw, t, ht⟩
    have he' := (he _).mp hw
    refine ⟨⟨w, he'.1, t, ht⟩, ?_⟩
    have h : v = w + t • U u := by
      funext i
      have hi := ht i
      simp [U, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    rw [h, dot_shift, hz, he'.2, mul_zero, add_zero]
  · rintro ⟨⟨w, hw, t, ht⟩, hv⟩
    have h : v = w + t • U u := by
      funext i
      have hi := ht i
      simp [U, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    rw [h, dot_shift, hz, mul_zero, add_zero] at hv
    exact ⟨w, (he _).mpr ⟨hw,hv⟩, t, ht⟩

lemma face_of_same {τ τ' σ : RatCone d} (h : SameCone τ τ') (hf : IsFace τ σ) :
    IsFace τ' σ := by
  obtain ⟨m, hm, he⟩ := hf
  exact ⟨m, hm, fun v => (h v).symm.trans (he v)⟩

lemma face_target_same {τ σ σ' : RatCone d} (h : SameCone σ σ') (hf : IsFace τ σ) :
    IsFace τ σ' := by
  obtain ⟨m, hm, he⟩ := hf
  exact ⟨m, fun v hv => hm v ((h v).mpr hv), fun v =>
    (he v).trans (and_congr (h v) Iff.rfl)⟩

lemma quotient_face_lift {Δ : Fan d} {ρ σ τ : RatCone d} {u : Fin d → ℤ}
    (hρ : ρ ∈ Δ.cones) (hσ : σ ∈ Δ.cones) (hr : IsRay ρ u)
    (hf : IsFace ρ σ) (hq : IsQuotFace u τ (starCone u σ)) :
    ∃ τ' ∈ Δ.cones, IsFace ρ τ' ∧ SameCone τ (starCone u τ') := by
  have hus := face_subset hf (ray_mem hr)
  obtain ⟨m,hz,hm,he⟩ := hq
  let L : RatCone d := ⟨σ.ineqs ++ [m, -m]⟩
  have hL : ∀ v, memCone L v ↔ memCone σ v ∧ dotQ m v = 0 := by
    intro v
    have hneg : dotQ (-m) v = -dotQ m v := by
      simp [dotQ, Finset.sum_neg_distrib]
    constructor
    · intro hv
      have h1 := hv m (by simp [L])
      have h2 := hv (-m) (by simp [L])
      rw [hneg] at h2
      exact ⟨fun a ha => hv a (List.mem_append_left _ ha), by linarith⟩
    · rintro ⟨hv,hh⟩ a ha
      change a ∈ σ.ineqs ++ [m,-m] at ha
      rcases List.mem_append.mp ha with ha | ha
      · exact hv a ha
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · rw [hh]
        · rw [hneg, hh, neg_zero]
  have hLs : IsFace L σ := ⟨m, ((dual_star hus m).mp hm).1, hL⟩
  have huL : memCone L (U u) := (hL _).mpr ⟨hus, by rw [dot_cast, hz, Int.cast_zero]⟩
  obtain ⟨τ', hτ', hs⟩ := Δ.face_closed σ hσ L hLs
  have hρτ := ray_face hρ hτ' hr ((hs _).mp huL)
  have hquot := face_star hr (face_of_same hs hLs) hρτ
  refine ⟨τ',hτ',hρτ, ?_⟩
  have hproj : SameCone τ (starCone u L) := by
    intro v
    rw [he, projection huL, projection hus]
    constructor
    · rintro ⟨⟨w,hw,t,ht⟩,hv⟩
      have eqv : v = w + t • U u := by
        funext i
        have hi := ht i
        simp [U, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linarith
      rw [eqv, dot_shift, dot_cast, hz, Int.cast_zero, mul_zero, add_zero] at hv
      exact ⟨w,(hL _).mpr ⟨hw,hv⟩,t,ht⟩
    · rintro ⟨w,hw,t,ht⟩
      obtain ⟨h1,h2⟩ := (hL _).mp hw
      refine ⟨⟨w,h1,t,ht⟩,?_⟩
      have eqv : v = w + t • U u := by
        funext i
        have hi := ht i
        simp [U, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linarith
      rw [eqv, dot_shift, dot_cast, hz, Int.cast_zero, mul_zero, add_zero, h2]
  exact fun v => (hproj v).trans (same_star hs huL v)

lemma inter_ray_face {ρ σ τ : RatCone d} (h1 : IsFace ρ σ) (h2 : IsFace ρ τ) :
    IsFace ρ (interCone σ τ) := by
  obtain ⟨m,hm,he⟩ := h1
  refine ⟨m, fun v hv => hm v (inter_mem.mp hv).1, fun v => ?_⟩
  constructor
  · intro hv
    exact ⟨inter_mem.mpr ⟨((he _).mp hv).1, face_subset h2 hv⟩, ((he _).mp hv).2⟩
  · rintro ⟨hv,hz⟩
    exact (he _).mpr ⟨(inter_mem.mp hv).1,hz⟩

lemma complete_star {Δ : Fan d} {ρ : RatCone d} {u : Fin d → ℤ}
    (hc : Δ.IsComplete) (hρ : ρ ∈ Δ.cones) (hr : IsRay ρ u)
    (v : Fin d → ℚ) :
    ∃ σ ∈ Δ.cones, IsFace ρ σ ∧ memCone (starCone u σ) v := by
  obtain ⟨T, _, hT⟩ := large_shift (Δ.cones.flatMap RatCone.ineqs) u v
  obtain ⟨σ,hσ,hv⟩ := hc (v+T • U u)
  have hu : memCone σ (U u) := by
    intro m hm
    by_contra hn
    have hh := (hT m (List.mem_flatMap.mpr ⟨σ,hσ,hm⟩) T le_rfl).2 (lt_of_not_ge hn)
    exact (not_lt_of_ge (hv m hm)) hh
  exact ⟨σ,hσ,ray_face hρ hσ hr hu,(star_shift v T).mp (subset_star hv)⟩

end OMA.Aux_mo_453220

namespace OMA.Aux_mo_453220
open OMA.S_mo_453220
variable {d : ℕ}

lemma dotZ_add (m n u : Fin d → ℤ) : dotZ (m+n) u = dotZ m u + dotZ n u := by
  simp [dotZ, add_mul, Finset.sum_add_distrib]

lemma grade_nonneg {σ : RatCone d} {u : Fin d → ℤ} (hu : memCone σ (U u))
    (a : DualMonoid σ) : 0 ≤ dotZ a.1 u := by
  have h := a.2 _ hu
  rw [dot_cast] at h
  exact_mod_cast h

def unstar {σ : RatCone d} {u : Fin d → ℤ} (hu : memCone σ (U u))
    (a : DualMonoid (starCone u σ)) : DualMonoid σ :=
  ⟨a.1, ((dual_star hu _).mp a.2).1⟩

lemma unstar_zero {σ : RatCone d} {u : Fin d → ℤ} (hu : memCone σ (U u))
    (a : DualMonoid (starCone u σ)) : dotZ (unstar hu a).1 u = 0 :=
  ((dual_star hu _).mp a.2).2

def tostar {σ : RatCone d} {u : Fin d → ℤ} (hu : memCone σ (U u))
    (a : DualMonoid σ) (h : dotZ a.1 u = 0) : DualMonoid (starCone u σ) :=
  ⟨a.1, (dual_star hu _).mpr ⟨a.2,h⟩⟩

variable {σ : RatCone d} {u : Fin d → ℤ}
variable (R : Type) [CommRing R]

noncomputable def monomialMap (hu : memCone σ (U u)) :
    Multiplicative (DualMonoid σ) →* AddMonoidAlgebra R (DualMonoid (starCone u σ)) where
  toFun a := if h : dotZ a.toAdd.1 u = 0 then AddMonoidAlgebra.single (tostar hu a.toAdd h) 1 else 0
  map_one' := by
    have h : dotZ (0 : DualMonoid σ).1 u = 0 := by
      change dotZ (0 : Fin d → ℤ) u = 0
      simp [dotZ]
    change (if h : dotZ (0 : DualMonoid σ).1 u = 0 then _ else _) = _
    rw [dif_pos h]
    rfl
  map_mul' a b := by
    have hp := grade_nonneg hu a.toAdd
    have hq := grade_nonneg hu b.toAdd
    have hab : dotZ (a*b).toAdd.1 u = dotZ a.toAdd.1 u + dotZ b.toAdd.1 u := dotZ_add .. 
    by_cases ha : dotZ a.toAdd.1 u = 0 <;> by_cases hb : dotZ b.toAdd.1 u = 0
    · have h : dotZ (a*b).toAdd.1 u = 0 := by rw [hab, ha, hb, add_zero]
      rw [dif_pos h, dif_pos ha, dif_pos hb, AddMonoidAlgebra.single_mul_single, mul_one]
      rfl
    · have h : dotZ (a*b).toAdd.1 u ≠ 0 := by rw [hab]; omega
      rw [dif_neg h, dif_pos ha, dif_neg hb, mul_zero]
    · have h : dotZ (a*b).toAdd.1 u ≠ 0 := by rw [hab]; omega
      rw [dif_neg h, dif_neg ha, dif_pos hb, zero_mul]
    · have h : dotZ (a*b).toAdd.1 u ≠ 0 := by rw [hab]; omega
      rw [dif_neg h, dif_neg ha, dif_neg hb, zero_mul]

noncomputable def phi (hu : memCone σ (U u)) :
    AddMonoidAlgebra R (DualMonoid σ) →ₐ[R] AddMonoidAlgebra R (DualMonoid (starCone u σ)) :=
  AddMonoidAlgebra.lift R _ _ (monomialMap R hu)

lemma phi_single_yes (hu : memCone σ (U u)) (a : DualMonoid σ)
    (b : DualMonoid (starCone u σ)) (r : R) (h : b.1 = a.1) :
    phi R hu (AddMonoidAlgebra.single a r) = AddMonoidAlgebra.single b r := by
  have hz : dotZ a.1 u = 0 := by rw [← h]; exact unstar_zero hu b
  have he : tostar hu a hz = b := Subtype.ext h.symm
  simp [phi, AddMonoidAlgebra.lift_single, monomialMap, hz, he]

lemma phi_single_no (hu : memCone σ (U u)) (a : DualMonoid σ)
    (r : R) (h : dotZ a.1 u ≠ 0) :
    phi R hu (AddMonoidAlgebra.single a r) = 0 := by
  simp [phi, AddMonoidAlgebra.lift_single, monomialMap, h]

lemma phi_surj (hu : memCone σ (U u)) : Function.Surjective (phi R hu) := by
  intro f
  induction f using AddMonoidAlgebra.induction_on with
  | of a =>
    exact ⟨AddMonoidAlgebra.single (unstar hu a) 1, phi_single_yes R hu _ a 1 rfl⟩
  | add a b ha hb =>
    obtain ⟨x,rfl⟩ := ha
    obtain ⟨y,rfl⟩ := hb
    exact ⟨x+y, map_add _ _ _⟩
  | smul r a ha =>
    obtain ⟨x,rfl⟩ := ha
    exact ⟨r • x, map_smul _ _ _⟩

lemma phi_coeff (hu : memCone σ (U u)) (f : AddMonoidAlgebra R (DualMonoid σ))
    (b : DualMonoid (starCone u σ)) :
    (phi R hu f).coeff b = f.coeff (unstar hu b) := by
  classical
  induction f using AddMonoidAlgebra.induction_on with
  | of a =>
    change (phi R hu (AddMonoidAlgebra.single a 1)).coeff b =
      (AddMonoidAlgebra.single a 1).coeff (unstar hu b)
    by_cases hz : dotZ a.1 u = 0
    · rw [phi_single_yes R hu a (tostar hu a hz) 1 rfl]
      simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      have he : tostar hu a hz = b ↔ a = unstar hu b := by
        constructor
        · intro h
          exact Subtype.ext (congrArg (fun x : DualMonoid (starCone u σ) => x.1) h)
        · intro h
          exact Subtype.ext (congrArg (fun x : DualMonoid σ => x.1) h)
      simp [he]
    · rw [phi_single_no R hu a 1 hz]
      have hne : a ≠ unstar hu b := by
        intro h
        exact hz (h ▸ unstar_zero hu b)
      simp [AddMonoidAlgebra.coeff_single, hne]
  | add a b' ha hb =>
    simp [map_add, AddMonoidAlgebra.coeff_add, ha, hb]
  | smul r a ha =>
    simp [map_smul, AddMonoidAlgebra.coeff_smul, ha]

lemma phi_kernel (hu : memCone σ (U u)) (f : AddMonoidAlgebra R (DualMonoid σ)) :
    phi R hu f = 0 ↔ ∀ m : DualMonoid σ, dotZ m.1 u = 0 → f.coeff m = 0 := by
  constructor
  · intro h m hm
    have hh := phi_coeff R hu f (tostar hu m hm)
    rw [h] at hh
    exact hh.symm
  · intro h
    ext b
    rw [phi_coeff R hu]
    exact h _ (unstar_zero hu b)

lemma phi_compat {τ : RatCone d} (hu : memCone σ (U u)) (ht : memCone τ (U u))
    (_hf : IsFace τ σ) (m : DualMonoid σ) (mτ : DualMonoid τ) (hm : mτ.1 = m.1)
    (r : R) (ι : AddMonoidAlgebra R (DualMonoid (starCone u σ)) →+*
      AddMonoidAlgebra R (DualMonoid (starCone u τ)))
    (hi : ∀ (a : DualMonoid (starCone u σ)) (a' : DualMonoid (starCone u τ)) (c : R),
      a'.1 = a.1 → ι (AddMonoidAlgebra.single a c) = AddMonoidAlgebra.single a' c) :
    phi R ht (AddMonoidAlgebra.single mτ r) = ι (phi R hu (AddMonoidAlgebra.single m r)) := by
  by_cases hz : dotZ m.1 u = 0
  · have hzτ : dotZ mτ.1 u = 0 := by rwa [hm]
    rw [phi_single_yes R ht mτ (tostar ht mτ hzτ) r rfl,
      phi_single_yes R hu m (tostar hu m hz) r rfl]
    exact (hi _ _ r hm).symm
  · have hzτ : dotZ mτ.1 u ≠ 0 := by rwa [hm]
    rw [phi_single_no R ht mτ r hzτ, phi_single_no R hu m r hz, map_zero]

lemma min_mem {V : List (Fin d → ℤ)} {u p : Fin d → ℤ} :
    p ∈ minFacet V u ↔ p ∈ V ∧ ∀ q ∈ V, dotZ p u ≤ dotZ q u := by
  simp [minFacet, List.mem_filter]

lemma dotZ_sub (p q u : Fin d → ℤ) : dotZ (q-p) u = dotZ q u - dotZ p u := by
  simp [dotZ, sub_mul, Finset.sum_sub_distrib]

lemma normal_star (u : Fin d → ℤ) (V F : List (Fin d → ℤ))
    (hF : ∀ p ∈ F, p ∈ minFacet V u) :
    SameCone (starCone u (normalCone V F)) (normalCone (minFacet V u) F) := by
  intro v
  simp only [memCone, starCone, normalCone, List.mem_filter, List.mem_flatMap,
    List.mem_map, decide_eq_true_eq]
  constructor
  · intro h a ha
    obtain ⟨p,hp,q,hq,rfl⟩ := ha
    obtain ⟨hqV,hqmin⟩ := min_mem.mp hq
    obtain ⟨hpV,hpmin⟩ := min_mem.mp (hF p hp)
    exact h _ ⟨⟨p,hp,q,hqV,rfl⟩, by rw [dotZ_sub]; linarith [hqmin p hpV, hpmin q hqV]⟩
  · intro h a ha
    obtain ⟨⟨p,hp,q,hq,rfl⟩,hz⟩ := ha
    rw [dotZ_sub] at hz
    have he : dotZ q u = dotZ p u := by linarith
    have hq' : q ∈ minFacet V u := min_mem.mpr ⟨hq, fun x hx => by
      rw [he]
      exact (min_mem.mp (hF p hp)).2 x hx⟩
    exact h _ ⟨p,hp,q,hq',rfl⟩

end OMA.Aux_mo_453220

open OMA.S_mo_453220 OMA.Aux_mo_453220 in
theorem OMA.solution : type_of% @OMA.S_mo_453220.main := by
  intro d Δ hc ρ hρ u hr
  have hu : ∀ σ : RatCone d, IsFace ρ σ → memCone σ (U u) :=
    fun _ h => face_subset h (ray_mem hr)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro σ hσ hf
    exact ⟨projection (hu σ hf), strong_star hr hf (Δ.strongly_convex σ hσ)⟩
  · intro σ hσ hf
    exact ⟨fun τ hq => quotient_face_lift hρ hσ hr hf hq,
      fun τ ht htρ => face_star hr ht htρ⟩
  · intro σ hσ hf τ hτ ht
    have hi := Δ.inter_face σ hσ τ hτ
    have hir := inter_ray_face hf ht
    exact ⟨star_inter u σ τ, face_star hr hi.1 hir, face_star hr hi.2 hir⟩
  · exact complete_star hc hρ hr
  · intro σ _ hf
    exact dual_star (hu σ hf)
  · intro R _
    refine ⟨fun σ _ hf => (phi R (hu σ hf)).toRingHom, ?_, ?_⟩
    · intro σ hσ hf
      exact ⟨phi_surj R (hu σ hf),
        fun m r => ⟨fun m' he => phi_single_yes R (hu σ hf) m m' r he,
          phi_single_no R (hu σ hf) m r⟩,
        phi_kernel R (hu σ hf)⟩
    · intro σ hσ hf τ hτ ht hτσ m mτ hm r ι hi
      exact phi_compat R (hu σ hf) (hu τ ht) hτσ m mτ hm r ι hi
  · exact normal_star u
