import OMAReductions.R_Erdos99_erdos_99_R3_H2_R2_H2_R1_H1_R1

-- Reduction Erdos99.erdos_99.R3.H2.R2.H2.R1.H1.R1.H1.R1 of step Erdos99.erdos_99.R3.H2.R2.H2.R1.H1.R1.H1
-- Credit: @ddanila

import Mathlib

/-
For a separated configuration the active inequalities are signed squared
distances. The first two steps concern equilibrium stresses and their
ability to detect infinitesimal motions. The third is a general result
about strict feasibility for quadratic systems. The argument below
transfers strict feasibility to the original global diameter problem.
-/

open Filter Finset Metric Topology
open scoped RealInnerProductSpace

namespace OMA.R_Erdos99_erdos_99_R3_H2_R2_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  let P := EuclideanSpace ℝ (Fin 2)
  ∀ A : Finset P, (∀ a ∈ A, ∀ b ∈ A, a ≠ b → 1 ≤ dist a b) →
    (¬ ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, dist a b = 1 ∧ dist b c = 1 ∧ dist a c = 1) →
    let D := diam (A : Set P)
    2 ≤ D →
    (¬ ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, b ≠ c ∧ dist a b = D ∧ dist a c = D) →
    ∀ S : Finset (A × A),
    (∀ z ∈ S, dist z.1.val z.2.val = 1 ∨ dist z.1.val z.2.val = D) →
    let V := A → P
    let d := fun e : S => (LinearMap.proj (R := ℝ) (φ := fun _ : A => P) e.val.1 - LinearMap.proj (R := ℝ) (φ := fun _ : A => P) e.val.2 : V →ₗ[ℝ] P)
    let σ := fun e : S => if dist e.val.1.val e.val.2.val = 1 then (1:ℝ) else -1
    let B := fun e : S => σ e • (innerₗ P).compl₁₂ (d e) (d e)
    let R : V →ₗ[ℝ] (S → ℝ) := LinearMap.pi fun e => (2:ℝ) • B e (fun i => i.val)
    let stress := fun (T : Finset S) (w : S → ℝ) =>
      (∀ i, 0 ≤ w i) ∧ (∀ i, i ∉ T → w i = 0) ∧ ∀ x, ∑ i, w i * R x i = 0
    ∀ T w, stress T w → ∀ x, 0 ≤ ∑ e, w e * B e x x

def H2 : Prop :=
  let P := EuclideanSpace ℝ (Fin 2)
  ∀ A : Finset P, (∀ a ∈ A, ∀ b ∈ A, a ≠ b → 1 ≤ dist a b) →
    (¬ ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, dist a b = 1 ∧ dist b c = 1 ∧ dist a c = 1) →
    let D := diam (A : Set P)
    2 ≤ D →
    (¬ ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, b ≠ c ∧ dist a b = D ∧ dist a c = D) →
    ∀ S : Finset (A × A),
    (∀ z ∈ S, dist z.1.val z.2.val = 1 ∨ dist z.1.val z.2.val = D) →
    let V := A → P
    let d := fun e : S => (LinearMap.proj (R := ℝ) (φ := fun _ : A => P) e.val.1 - LinearMap.proj (R := ℝ) (φ := fun _ : A => P) e.val.2 : V →ₗ[ℝ] P)
    let σ := fun e : S => if dist e.val.1.val e.val.2.val = 1 then (1:ℝ) else -1
    let B := fun e : S => σ e • (innerₗ P).compl₁₂ (d e) (d e)
    let R : V →ₗ[ℝ] (S → ℝ) := LinearMap.pi fun e => (2:ℝ) • B e (fun i => i.val)
    let stress := fun (T : Finset S) (w : S → ℝ) =>
      (∀ i, 0 ≤ w i) ∧ (∀ i, i ∉ T → w i = 0) ∧ ∀ x, ∑ i, w i * R x i = 0
    ∀ T : Finset S, T.Nonempty → (∀ i ∈ T, ∃ w, stress T w ∧ 0 < w i) →
      ∃ w v, stress T w ∧ (∀ i ∈ T, R v i = 0) ∧ 0 < ∑ e, w e * B e v v

def H3 : Prop :=
  ∀ (V E : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype E]
    (R : V →ₗ[ℝ] (E → ℝ)) (B : E → V →ₗ[ℝ] V →ₗ[ℝ] ℝ),
    let stress := fun (T : Finset E) (w : E → ℝ) =>
      (∀ i, 0 ≤ w i) ∧ (∀ i, i ∉ T → w i = 0) ∧ ∀ x, ∑ i, w i * R x i = 0
    (∀ e x y, B e x y = B e y x) →
    (∀ T w, stress T w → ∀ x, 0 ≤ ∑ e, w e * B e x x) →
    (∀ T : Finset E, T.Nonempty → (∀ i ∈ T, ∃ w, stress T w ∧ 0 < w i) →
      ∃ w v, stress T w ∧ (∀ i ∈ T, R v i = 0) ∧ 0 < ∑ e, w e * B e v v) →
    ∀ U ∈ 𝓝 (0 : V), ∃ x ∈ U, ∀ e, 0 < B e x x + R x e

theorem large_diameter :
    ∀ᶠ n : ℕ in atTop, ∀ A : Finset (EuclideanSpace ℝ (Fin 2)), A.card = n →
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → 1 ≤ dist a b) → A.Nonempty →
      2 ≤ diam (A : Set (EuclideanSpace ℝ (Fin 2))) := by
  classical
  let P := EuclideanSpace ℝ (Fin 2)
  obtain ⟨t,_,ft,cover⟩ := finite_cover_balls_of_compact
    (isCompact_closedBall (0 : P) 2) (show (0:ℝ) < 1/2 by norm_num)
  filter_upwards [eventually_gt_atTop ft.toFinset.card] with n hn
  intro A hcard sep ne
  obtain ⟨p,hp⟩ := ne
  by_contra! h
  have pick (i : A) : ∃ c : ft.toFinset, dist (i.val - p) c.val < 1/2 := by
    have hi : i.val - p ∈ closedBall (0 : P) 2 := by
      rw [mem_closedBall, dist_zero_right, ← dist_eq_norm]
      exact (dist_le_diam_of_mem A.finite_toSet.isBounded i.property hp).trans h.le
    obtain ⟨c,hc⟩ := Set.mem_iUnion.mp (cover hi)
    obtain ⟨ht,hc⟩ := Set.mem_iUnion.mp hc
    exact ⟨⟨c,ft.mem_toFinset.mpr ht⟩,hc⟩
  choose f hf using pick
  have inj : Function.Injective f := by
    intro i j eq
    by_contra ne
    have d := sep _ i.property _ j.property (fun e => ne (Subtype.ext e))
    have hi := hf i
    rw [eq] at hi
    have tri := dist_triangle_right (i.val-p) (j.val-p) (f j).val
    rw [dist_sub_right] at tri
    linarith [hf j]
  have count := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_coe,hcard] at count
  omega

theorem signed_change {P : Type} [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    (a b x y : P) (s : ℝ) :
    s * ⟪x-y,x-y⟫ + 2 * (s * ⟪a-b,x-y⟫) =
      s * (dist (a+x) (b+y)^2 - dist a b^2) := by
  rw [dist_eq_norm, dist_eq_norm, add_sub_add_comm, norm_add_sq_real, real_inner_self_eq_norm_sq]
  ring

theorem main : H1 → H2 → H3 → OMA.R_Erdos99_erdos_99_R3_H2_R2_H2_R1_H1_R1.H1 := by
  classical
  intro psd det perturb
  filter_upwards [large_diameter] with n hn
  intro A hcard sep unitPair tri matching best
  obtain ⟨p,hp,q,hq,_⟩ := unitPair
  let P := EuclideanSpace ℝ (Fin 2)
  let D := diam (A : Set P)
  have large : 2 ≤ D := hn A hcard sep ⟨p,hp⟩
  let S := (univ : Finset (A × A)).filter fun z =>
    dist z.1.val z.2.val = 1 ∨ dist z.1.val z.2.val = D
  have act (z) (hz : z ∈ S) := (mem_filter.mp hz).2
  let V := A → P
  let d := fun e : S => (LinearMap.proj (R := ℝ) (φ := fun _ : A => P) e.val.1 -
    LinearMap.proj (R := ℝ) (φ := fun _ : A => P) e.val.2 : V →ₗ[ℝ] P)
  let σ := fun e : S => if dist e.val.1.val e.val.2.val = 1 then (1:ℝ) else -1
  let B := fun e : S => σ e • (innerₗ P).compl₁₂ (d e) (d e)
  let R : V →ₗ[ℝ] (S → ℝ) := LinearMap.pi fun e => (2:ℝ) • B e (fun i => i.val)
  have sym (e : S) (x y : V) : B e x y = B e y x := by
    change σ e * ⟪d e x,d e y⟫ = σ e * ⟪d e y,d e x⟫
    rw [real_inner_comm]
  let f := fun (x : V) (i : A) => i.val + x i
  let U := {x : V | ∀ i j : A,
    (1 < dist i.val j.val → 1 < dist (f x i) (f x j)) ∧
    (dist i.val j.val < D → dist (f x i) (f x j) < D)}
  have nb : U ∈ 𝓝 (0 : V) := by
    change ∀ᶠ x in 𝓝 (0 : V), ∀ i j : A, _ ∧ _
    simp only [eventually_all, eventually_and]
    intro i j
    have cont : Continuous (fun x : V => dist (f x i) (f x j)) := by unfold f; fun_prop
    constructor
    · intro h
      have init : 1 < dist (f 0 i) (f 0 j) := by simpa [f,V] using h
      exact (cont.continuousAt.eventually (lt_mem_nhds init))
    · intro h
      have init : dist (f 0 i) (f 0 j) < D := by simpa [f,V] using h
      exact (cont.continuousAt.eventually (gt_mem_nhds init))
  obtain ⟨x,hx,improve⟩ := perturb V S R B sym
    (psd A sep tri large matching S act) (det A sep tri large matching S act) U nb
  have better (i j : A) (ha : dist i.val j.val = 1 ∨ dist i.val j.val = D) :
      0 < (if dist i.val j.val = 1 then (1:ℝ) else -1) *
        (dist (f x i) (f x j)^2 - dist i.val j.val^2) := by
    let e : S := ⟨(i,j),mem_filter.mpr ⟨mem_univ _,ha⟩⟩
    have h := improve e
    change 0 < σ e * ⟪x i-x j,x i-x j⟫ + 2 * (σ e * ⟪i.val-j.val,x i-x j⟫) at h
    rw [signed_change] at h
    exact h
  have far (i j : A) (ne : i ≠ j) : 1 ≤ dist (f x i) (f x j) := by
    rcases (sep _ i.property _ j.property (fun e => ne (Subtype.ext e))).eq_or_lt with h|h
    · have h' := better i j (.inl h.symm)
      rw [if_pos h.symm, ← h] at h'
      nlinarith [dist_nonneg (x := f x i) (y := f x j)]
    · exact ((hx i j).1 h).le
  have near (i j : A) : dist (f x i) (f x j) < D := by
    rcases (dist_le_diam_of_mem A.finite_toSet.isBounded i.property j.property).lt_or_eq with h|h
    · exact (hx i j).2 h
    · have he : dist i.val j.val = D := h
      have h' := better i j (.inr he)
      rw [if_neg (by linarith), he] at h'
      nlinarith
  let C := univ.image (f x)
  have inj : Function.Injective (f x) := by
    intro i j eq
    by_contra ne
    have := far i j ne
    norm_num [eq] at this
  have size : C.card = n := by simp [C,card_image_of_injective _ inj,hcard]
  have low : D ≤ diam (C : Set P) := by
    apply best C size
    intro a ha b hb ne
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    exact far i j (fun h => ne (congrArg (f x) h))
  have ne : C.Nonempty := ⟨f x ⟨p,hp⟩,mem_image.mpr ⟨_,mem_univ _,rfl⟩⟩
  obtain ⟨⟨a,b⟩,hab,maximal⟩ := exists_max_image (C ×ˢ C) (fun z => dist z.1 z.2) (ne.product ne)
  have upper : diam (C : Set P) ≤ dist a b :=
    diam_le_of_forall_dist_le dist_nonneg fun u hu v hv => maximal (u,v) (mem_product.mpr ⟨hu,hv⟩)
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  obtain ⟨j,_,rfl⟩ := mem_image.mp hb
  exact ((near i j).not_ge (low.trans upper)).elim

end OMA.R_Erdos99_erdos_99_R3_H2_R2_H2_R1_H1_R1_H1_R1
