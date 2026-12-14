import OMAStatements.S_mo_334926
import Mathlib

open OMA.S_mo_334926

namespace OMA.P_mo_334926

open Finset

def cubeV : Finset (Bool × Bool × Bool) := univ
def cubeF : Finset (Finset (Bool × Bool × Bool)) :=
  insert cubeV (cubeV.powerset.filter fun s => s.card = 1 ∨
    (s.card = 2 ∧ ∃ a ∈ s, ∃ b ∈ s,
      ((a.1 ≠ b.1 ∧ a.2 = b.2) ∨
      (a.1 = b.1 ∧ a.2.1 ≠ b.2.1 ∧ a.2.2 = b.2.2) ∨
      (a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2 ≠ b.2.2))))
def cubeD (s : Finset (Bool × Bool × Bool)) : ℕ :=
  if s.card = 1 then 0 else if s.card = 2 then 1 else 2

def torusV : Finset (Fin 7) := univ
def torusT : Finset (Finset (Fin 7)) :=
  (torusV.image fun i => ({i,i+1,i+3} : Finset (Fin 7))) ∪
  (torusV.image fun i => ({i,i+2,i+3} : Finset (Fin 7)))
def torusF : Finset (Finset (Fin 7)) :=
  insert torusV (torusV.powerset.filter fun s => s.card = 1 ∨ s.card = 2 ∨ s ∈ torusT)
def torusD (s : Finset (Fin 7)) : ℕ :=
  if s.card = 1 then 0 else if s.card = 2 then 1 else if s.card = 3 then 2 else 3

def mkC {V : Type} [DecidableEq V] (F : Finset (Finset V)) (D : Finset V → ℕ)
    (hn : ∀ f ∈ F, f.Nonempty)
    (h0 : ∀ f ∈ F, D f = 0 ↔ f.card = 1)
    (h1 : ∀ f ∈ F, D f = 1 ↔ f.card = 2)
    (hv : ∀ f ∈ F, ∀ v ∈ f, ({v} : Finset V) ∈ F)
    (hm : ∀ f ∈ F, ∀ g ∈ F, f ⊂ g → D f < D g)
    (hg : ∀ f ∈ F, 0 < D f →
      (∃ g ∈ F, g ⊆ f ∧ D g = D f - 1) ∧
      ∀ v ∈ f, ∃ g ∈ F, g ⊆ f ∧ D g = D f - 1 ∧ v ∈ g)
    (hi : ∀ f ∈ F, ∀ g ∈ F, (f ∩ g).Nonempty → f ∩ g ∈ F) :
    CombinatorialFaceComplex V where
  faces := F
  dim := D
  nonempty_of_mem := hn
  dim_zero_iff := h0
  dim_one_iff := h1
  vertex_mem := hv
  strict_mono := hm
  graded_cover := by
    intro f hf d hd
    simpa [hd] using hg f hf (by omega)
  inter_closed := by
    intro f hf g hg h
    have hi' := hi f hf g hg h
    have aux : ∀ a ∈ F, ∀ b ∈ F, a ⊆ b → D a ≤ D b ∧ (D a = D b ↔ a = b) := by
      intro a ha b hb hab
      by_cases h : a = b
      · simp [h]
      · have hs : a ⊂ b := Finset.ssubset_iff_subset_ne.mpr ⟨hab,h⟩
        have := hm a ha b hb hs
        simp [h, this.le, this.ne]
    have hA := aux _ hi' _ hf inter_subset_left
    have hB := aux _ hi' _ hg inter_subset_right
    exact ⟨hi', le_min hA.1 hB.1, hA.2.trans inter_eq_left, hB.2.trans inter_eq_right⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def cube : CombinatorialFaceComplex (Bool × Bool × Bool) :=
  mkC cubeF cubeD (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def torus : CombinatorialFaceComplex (Fin 7) :=
  mkC torusF torusD (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem euler_small {V : Type} [DecidableEq V] (K : CombinatorialFaceComplex V)
    (f : Finset V) (hf : f ∈ K.faces) (hp : 1 ≤ K.dim f) (hd : K.dim f ≤ 2)
    (hc : K.dim f = 2 → HasCycleBoundary K f) :
    boundaryEuler K f = sphereEuler (K.dim f) := by
  let B := boundaryFaces K f
  let A := B.filter (fun g => K.dim g = 0)
  let E := B.filter (fun g => K.dim g = 1)
  have hB : ∀ g ∈ B, g ∈ K.faces ∧ g ⊂ f := fun g hg => mem_filter.mp hg
  have hD : ∀ g ∈ B, K.dim g ≤ 1 := by
    intro g hg
    have := K.strict_mono g (hB g hg).1 f hf (hB g hg).2
    omega
  have hA : A = f.image (fun v => ({v} : Finset V)) := by
    ext g
    simp only [A, mem_filter, mem_image]
    constructor
    · rintro ⟨hg,h0⟩
      obtain ⟨v,rfl⟩ := card_eq_one.mp ((K.dim_zero_iff g (hB g hg).1).mp h0)
      exact ⟨v, (hB _ hg).2.le (mem_singleton_self _), rfl⟩
    · rintro ⟨v,hv,rfl⟩
      have hm := K.vertex_mem f hf v hv
      have hz := (K.dim_zero_iff _ hm).mpr (card_singleton _)
      have hs : ({v} : Finset V) ⊂ f := by
        apply Finset.ssubset_iff_subset_ne.mpr
        exact ⟨singleton_subset_iff.mpr hv, by intro he; rw [he] at hz; omega⟩
      exact ⟨mem_filter.mpr ⟨hm,hs⟩,hz⟩
  have hcard : A.card = f.card := by
    rw [hA, card_image_of_injective]
    exact fun a b h => singleton_inj.mp h
  have hsum : boundaryEuler K f = (A.card : ℤ) - E.card := by
    unfold boundaryEuler
    change (∑ g ∈ B, (-1 : ℤ) ^ K.dim g) = _
    have heq : ∀ g ∈ B, (-1 : ℤ) ^ K.dim g =
        (if K.dim g = 0 then 1 else 0) - (if K.dim g = 1 then 1 else 0) := by
      intro g hg
      have h := hD g hg
      interval_cases K.dim g <;> norm_num
    rw [sum_congr rfl heq, sum_sub_distrib]
    simp [A, E, sum_boole]
  rcases (show K.dim f = 1 ∨ K.dim f = 2 by omega) with h | h
  · have he : E = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro g hg
      obtain ⟨hb,he⟩ := mem_filter.mp hg
      have := K.strict_mono g (hB g hb).1 f hf (hB g hb).2
      omega
    rw [hsum, hcard, he, (K.dim_one_iff f hf).mp h, h]
    norm_num [sphereEuler]
  · have hc' := hc h
    have hcount : ∑ v ∈ f, ((E.filter fun e => v ∈ e).card) = ∑ e ∈ E, e.card := by
      calc
        _ = ∑ v ∈ f, ∑ e ∈ E, if v ∈ e then 1 else 0 := by simp [sum_boole]
        _ = ∑ e ∈ E, ∑ v ∈ f, if v ∈ e then 1 else 0 := sum_comm
        _ = _ := by
          apply sum_congr rfl
          intro e he
          rw [sum_boole]
          have hfilt : f.filter (fun v => v ∈ e) = e := by
            ext v
            have hs := (hB e (mem_filter.mp he).1).2.le
            simp only [mem_filter]
            exact ⟨fun t => t.2, fun t => ⟨hs t,t⟩⟩
          simp [hfilt]
    have hleft : ∑ v ∈ f, ((E.filter fun e => v ∈ e).card) = f.card * 2 := by
      apply sum_const_nat
      intro v hv
      simpa [E, B, boundaryVertexDeg, filter_filter] using hc' v hv
    have hright : ∑ e ∈ E, e.card = E.card * 2 := by
      apply sum_const_nat
      intro e he
      exact (K.dim_one_iff e (hB e (mem_filter.mp he).1).1).mp (mem_filter.mp he).2
    have hFE : f.card = E.card := by omega
    rw [hsum, hcard, hFE, h]
    norm_num [sphereEuler]

end OMA.P_mo_334926

open OMA.P_mo_334926

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_mo_334926.main := by
  refine ⟨?_, ⟨cube, ?_, ?_, cubeV, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨torus, ?_, ?_, ?_, ?_, torusV, ?_, ?_, ?_⟩, ?_⟩
  · intro V _ K
    constructor
    · intro f hf g hg hne hd hn
      obtain ⟨_, hle, ha, hb⟩ := K.inter_closed f hf g hg hn
      have hle' : K.dim (f ∩ g) ≤ K.dim f := le_trans hle (min_le_left _ _)
      by_contra! h
      have he : K.dim (f ∩ g) = K.dim f := by omega
      exact hne (Finset.Subset.antisymm (ha.mp he) (hb.mp (he.trans hd)))
    · intro f hf h
      have hp := Finset.card_pos.mpr (K.nonempty_of_mem f hf)
      by_contra! hh
      have hd := (K.dim_zero_iff f hf).mpr (by omega)
      omega
  · unfold IsLatticeIntervalComplex
    constructor
    · simp only [Prod.lt_iff, Prod.le_def, Bool.lt_iff, Bool.le_iff_imp]
      decide +kernel
    · decide +kernel
  · intro h
    have he := h cubeV (by decide +kernel) (by decide +kernel)
    have hn : boundaryEuler cube cubeV ≠ sphereEuler (cube.dim cubeV) := by decide +kernel
    exact hn he
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold HasCycleBoundary
    decide +kernel
  · decide +kernel
  · unfold HasCycleBoundary
    decide +kernel
  · decide +kernel
  · intro h
    have he := h torusV (by decide +kernel) (by decide +kernel)
    have hn : boundaryEuler torus torusV ≠ sphereEuler (torus.dim torusV) := by decide +kernel
    exact hn he
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro V _ K hd hc f hf hp
    exact euler_small K f hf hp (hd f hf) (hc f hf)
