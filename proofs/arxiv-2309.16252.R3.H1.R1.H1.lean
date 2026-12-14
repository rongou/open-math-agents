import OMAReductions.R_arxiv_2309_16252_R3_H1_R1
import Mathlib

-- Reused by lts-wiki: OMA.R_arxiv_2309_16252_R3_H1_R1.H1 states the same proposition as OMA.R_arxiv_2309_16252_R1_H1_R2.H1,
-- solved in proofs/arxiv-2309.16252.R1.H1.R2.H1.lean (LTS 8df6f28). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/proofs/arxiv-2309.16252.R1.H1.R2.H1.lean (via LTS Wiki)

/-!
# A common finite perfect cover with a prescribed number of generators

Credit: @csjune

Pagano and Shusterman, Lemma 7.3 and Proposition 7.6,
https://arxiv.org/html/2609.30200v1#S7.
Counting generating lifts over the subgroup lattice supplies Gaschütz's lemma.
A chief-factor induction then gives a group of the same generator bound
surjecting onto both given finite perfect groups.
-/

open Function
open scoped Classical

namespace FiniteGeneratorLifting

private theorem exact_fibers {X P : Type*} [Fintype P] [PartialOrder P]
    (s t : Finset X) (mark : X → P)
    (h : ∀ a, (s.filter fun w => mark w ≤ a).card = (t.filter fun w => mark w ≤ a).card) :
    ∀ a, (s.filter fun w => mark w = a).card = (t.filter fun w => mark w = a).card := by
  intro a
  have wf : WellFounded (fun a b : P => a < b) := Finite.wellFounded_of_trans_of_irrefl _
  induction a using wf.induction with
  | h a ih =>
    let down := Finset.univ.filter fun j : P => j ≤ a
    have mem : a ∈ down := by simp [down]
    let c (r : Finset X) (j : P) := (r.filter fun w => mark w = j).card
    have total (r : Finset X) : (∑ j ∈ down, c r j) = (r.filter fun w => mark w ≤ a).card := by
      simpa [c, down] using Finset.sum_card_fiberwise_eq_card_filter r down mark
    have smaller : (∑ j ∈ down.erase a, c s j) = ∑ j ∈ down.erase a, c t j := by
      apply Finset.sum_congr rfl
      intro j hj
      obtain ⟨hne, hj'⟩ := Finset.mem_erase.mp hj
      exact ih j (lt_of_le_of_ne (Finset.mem_filter.mp hj').2 hne)
    have full := (total s).trans ((h a).trans (total t).symm)
    rw [← Finset.sum_erase_add down (c s) mem, ← Finset.sum_erase_add down (c t) mem, smaller] at full
    exact Nat.add_left_cancel full

private noncomputable def lifts {I G Q : Type*} [Fintype I] [Fintype G] [Group G] [Group Q]
    (f : G →* Q) (u : I → Q) : Finset (I → G) :=
  Finset.univ.filter fun w => ∀ i, f (w i) = u i

private def generated {I G : Type*} [Group G] (w : I → G) := Subgroup.closure (Set.range w)

private theorem contained_iff {I G Q : Type*} [Fintype I] [Fintype G] [Group G] [Group Q]
    (f : G →* Q) (u : I → Q) (S : Subgroup G) (w : I → G) :
    w ∈ (lifts f u).filter (fun z => generated z ≤ S) ↔
      (∀ i, f (w i) = u i) ∧ (∀ i, w i ∈ S) := by
  simp [lifts, generated, Subgroup.closure_le, Set.range_subset_iff]

private theorem contained_counts {I G Q : Type*} [Fintype I] [Fintype G] [Group G] [Group Q]
    (f : G →* Q) (u v : I → Q) (hu : generated u = ⊤) (hv : generated v = ⊤)
    (S : Subgroup G) :
    ((lifts f u).filter fun w => generated w ≤ S).card =
    ((lifts f v).filter fun w => generated w ≤ S).card := by
  by_cases full : S.map f = ⊤
  · have choices (i : I) : ∃ z ∈ S, f z = (u i)⁻¹ * v i := by
      apply Subgroup.mem_map.mp
      rw [full]
      trivial
    choose z hz himage using choices
    apply Finset.card_bij (fun w _ i => w i * z i)
    · intro w hw
      obtain ⟨huw, hsw⟩ := (contained_iff f u S w).mp hw
      apply (contained_iff f v S _).mpr
      exact ⟨fun i => by simp [huw i, himage i], fun i => S.mul_mem (hsw i) (hz i)⟩
    · intro w _ w' _ same
      funext i
      exact mul_right_cancel (congrFun same i)
    · intro w hw
      obtain ⟨hvw, hsw⟩ := (contained_iff f v S w).mp hw
      refine ⟨fun i => w i * (z i)⁻¹, (contained_iff f u S _).mpr ⟨?_, ?_⟩, ?_⟩
      · intro i
        simp [hvw i, himage i]
      · intro i
        exact S.mul_mem (hsw i) (S.inv_mem (hz i))
      · funext i
        simp
  · have empty (u' : I → Q) (hu' : generated u' = ⊤) :
        ((lifts f u').filter fun w => generated w ≤ S) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro w hw
      obtain ⟨hf, hs⟩ := (contained_iff f u' S w).mp hw
      apply full
      apply top_unique
      rw [← hu']
      apply (Subgroup.closure_le (S.map f)).mpr
      rintro _ ⟨i, rfl⟩
      exact ⟨w i, hs i, hf i⟩
    rw [empty u hu, empty v hv]

/-- A generating tuple in a finite quotient lifts to a generating tuple whenever
the source has a generating tuple of the same length (Gaschütz). -/
theorem gaschutz {I G Q : Type*} [Fintype I] [Finite G] [Group G] [Group Q]
    (f : G →* Q) (onto : Surjective f)
    (source : ∃ w : I → G, Subgroup.closure (Set.range w) = ⊤)
    (v : I → Q) (hv : Subgroup.closure (Set.range v) = ⊤) :
    ∃ w : I → G, (∀ i, f (w i) = v i) ∧ Subgroup.closure (Set.range w) = ⊤ := by
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite (Subgroup G)
  obtain ⟨w, hw⟩ := source
  let u := f ∘ w
  have hu : generated u = ⊤ := by
    change Subgroup.closure (Set.range (f ∘ w)) = ⊤
    rw [Set.range_comp, ← f.map_closure, hw, ← MonoidHom.range_eq_map, MonoidHom.range_eq_top.mpr onto]
  have same := exact_fibers (lifts f u) (lifts f v) generated (contained_counts f u v hu hv) ⊤
  have mem : w ∈ (lifts f u).filter (fun z => generated z = ⊤) := by simp [lifts, u, generated, hw]
  have positive : 0 < ((lifts f u).filter (fun z => generated z = ⊤)).card :=
    Finset.card_pos.mpr ⟨w, mem⟩
  rw [same] at positive
  obtain ⟨v', hv'⟩ := Finset.card_pos.mp positive
  obtain ⟨contained, generates⟩ := Finset.mem_filter.mp hv'
  exact ⟨v', (Finset.mem_filter.mp contained).2, generates⟩

/-- Two generating tuples can be synchronized over a common quotient. The
subgroup generated by the pairs maps onto both groups and lies in the pullback. -/
theorem synchronized_subdirect {I A B Q : Type*} [Fintype I] [Finite B]
    [Group A] [Group B] [Group Q] (f : A →* Q) (g : B →* Q)
    (hf : Surjective f) (hg : Surjective g)
    (hA : ∃ a : I → A, Subgroup.closure (Set.range a) = ⊤)
    (hB : ∃ b : I → B, Subgroup.closure (Set.range b) = ⊤) :
    ∃ w : I → A × B,
      (Subgroup.closure (Set.range w)).map (MonoidHom.fst A B) = ⊤ ∧
      (Subgroup.closure (Set.range w)).map (MonoidHom.snd A B) = ⊤ ∧
      (∀ e ∈ Subgroup.closure (Set.range w), f e.1 = g e.2) := by
  obtain ⟨a, ha⟩ := hA
  have hq : Subgroup.closure (Set.range (f ∘ a)) = ⊤ := by
    rw [Set.range_comp, ← f.map_closure, ha, ← MonoidHom.range_eq_map, MonoidHom.range_eq_top.mpr hf]
  obtain ⟨b, hab, hb⟩ := gaschutz g hg hB (f ∘ a) hq
  let w := fun i => (a i, b i)
  refine ⟨w, ?_, ?_, ?_⟩
  · rwa [MonoidHom.map_closure, ← Set.range_comp]
  · rwa [MonoidHom.map_closure, ← Set.range_comp]
  · let same := (f.comp (MonoidHom.fst A B)).eqLocus (g.comp (MonoidHom.snd A B))
    have incl : Subgroup.closure (Set.range w) ≤ same := by
      apply (Subgroup.closure_le same).mpr
      rintro _ ⟨i, rfl⟩
      exact (hab i).symm
    exact fun e he => incl he

end FiniteGeneratorLifting

open Function
open scoped commutatorElement

namespace FiniteCommonCover

/-- Commutators can be computed using any subgroup covering the quotient by a
central kernel. Central changes of the two lifts do not affect a commutator. -/
theorem central_commutator_lifts {E A : Type*} [Group E] [Group A] (f : E →* A)
    (central : f.ker ≤ Subgroup.center E) (S : Subgroup E) (covers : S.map f = ⊤) :
    commutator E ≤ (commutator S).map S.subtype := by
  have decompose (a : E) : ∃ s : S, ∃ z : Subgroup.center E, a = (s : E) * z.val := by
    obtain ⟨s, hs, heq⟩ : f a ∈ S.map f := by rw [covers]; trivial
    refine ⟨⟨s, hs⟩, ⟨s⁻¹ * a, central ?_⟩, by simp⟩
    simp [MonoidHom.mem_ker, heq]
  rw [commutator_eq_closure, Subgroup.closure_le]
  rintro _ ⟨a, b, rfl⟩
  obtain ⟨x, z, rfl⟩ := decompose a
  obtain ⟨y, t, rfl⟩ := decompose b
  refine ⟨⁅x, y⁆, ?_, ?_⟩
  · exact Subgroup.commutator_mem_commutator (show x ∈ (⊤ : Subgroup S) from trivial)
      (show y ∈ (⊤ : Subgroup S) from trivial)
  · rw [map_commutatorElement, commutatorElement_mul_left_eq_conj_mul,
        (show Commute z.val ((y : E) * t.val) from (Subgroup.mem_center_iff.mp z.property _).symm).commutator_eq,
        commutatorElement_mul_right_eq_mul_conj,
        (show Commute (x : E) t.val from Subgroup.mem_center_iff.mp t.property _).commutator_eq]
    simp

/-- The derived group of a central extension of a perfect group is perfect. -/
theorem perfect_derived_of_central {E A : Type*} [Group E] [Group A] (f : E →* A)
    (hf : Surjective f) (central : f.ker ≤ Subgroup.center E) (perfect : commutator A = ⊤) :
    commutator (commutator E) = ⊤ := by
  let S := commutator E
  have covers : S.map f = ⊤ := by
    rw [map_commutator_eq, MonoidHom.range_eq_top.mpr hf, ← commutator_def, perfect]
  have lifts := central_commutator_lifts f central S covers
  apply top_unique
  intro x _
  obtain ⟨y, hy, heq⟩ := lifts x.property
  have hxy : y = x := Subtype.ext heq
  exact hxy ▸ hy

/-- In a perfect central extension, every lift of a generating tuple generates. -/
theorem generating_of_central {I E A : Type*} [Group E] [Group A] (f : E →* A)
    (central : f.ker ≤ Subgroup.center E) (perfect : commutator E = ⊤) (w : I → E)
    (gen : Subgroup.closure (Set.range (f ∘ w)) = ⊤) :
    Subgroup.closure (Set.range w) = ⊤ := by
  let S := Subgroup.closure (Set.range w)
  have covers : S.map f = ⊤ := by
    change (Subgroup.closure (Set.range w)).map f = ⊤
    rwa [f.map_closure, ← Set.range_comp]
  apply top_unique
  rw [← perfect]
  exact (central_commutator_lifts f central S covers).trans (by
    rintro _ ⟨x, _, rfl⟩
    exact x.property)

end FiniteCommonCover

open Function
open scoped commutatorElement

namespace FiniteCommonCover

/-- A subdirect group above a perfect group is perfect when the second
projection sends its first kernel into a noncentral chief factor. -/
theorem perfect_noncentral {D A B : Type*} [Group D] [Group A] [Group B]
    (f : D →* A) (g : D →* B) (hf : Surjective f) (hg : Surjective g)
    (joint : f.ker ⊓ g.ker = ⊥) (N : Subgroup B) [N.Normal]
    (minimal : ∀ K : Subgroup B, K.Normal → K ≤ N → K = ⊥ ∨ K = N)
    (nc : ¬N ≤ Subgroup.center B) (inside : f.ker.map g ≤ N)
    (perfect : commutator A = ⊤) : commutator D = ⊤ := by
  have faithful {x y : D} (h₁ : f x = f y) (h₂ : g x = g y) : x = y := by
    have hxy : x * y⁻¹ ∈ f.ker ⊓ g.ker := by
      constructor <;> simp [h₁, h₂]
    rw [joint] at hxy
    exact mul_inv_eq_one.mp (Subgroup.mem_bot.mp hxy)
  have kernel : f.ker ≤ commutator D := by
    have normalImage : (f.ker.map g).Normal := Subgroup.Normal.map inferInstance g hg
    rcases minimal (f.ker.map g) normalImage inside with empty | full
    · intro x hx
      have image : g x ∈ f.ker.map g := ⟨x, hx, rfl⟩
      rw [empty] at image
      have one : x = 1 := faithful (by simpa [MonoidHom.mem_ker] using hx)
        (by simpa using image)
      simp [one]
    · have left : ⁅N, (⊤ : Subgroup B)⁆ ≤ N := Subgroup.commutator_le_left _ _
      have notbot : ⁅N, (⊤ : Subgroup B)⁆ ≠ ⊥ := by
        intro bot
        apply nc
        intro x hx
        apply Subgroup.mem_center_iff.mpr
        intro b
        have hcomm := Subgroup.commutator_mem_commutator hx (show b ∈ (⊤ : Subgroup B) from trivial)
        rw [bot] at hcomm
        exact (commutatorElement_eq_one_iff_mul_comm.mp (Subgroup.mem_bot.mp hcomm)).symm
      have fullComm := (minimal _ inferInstance left).resolve_left notbot
      have surjComm : (⁅f.ker, (⊤ : Subgroup D)⁆).map g = N := by
        rw [Subgroup.map_commutator, full, ← MonoidHom.range_eq_map, MonoidHom.range_eq_top.mpr hg, fullComm]
      intro x hx
      have image : g x ∈ N := inside ⟨x, hx, rfl⟩
      rw [← surjComm] at image
      obtain ⟨y, hy, heq⟩ := image
      have hyker := Subgroup.commutator_le_left f.ker (⊤ : Subgroup D) hy
      have hyx : y = x := faithful ((MonoidHom.mem_ker.mp hyker).trans (MonoidHom.mem_ker.mp hx).symm) heq
      rw [← hyx, commutator_def]
      exact Subgroup.commutator_mono le_top le_rfl hy
  have covers : (commutator D).map f = ⊤ := by
    rw [map_commutator_eq, MonoidHom.range_eq_top.mpr hf, ← commutator_def, perfect]
  apply top_unique
  intro d _
  obtain ⟨c, hc, hfc⟩ : f d ∈ (commutator D).map f := by rw [covers]; trivial
  have hdiff : c⁻¹ * d ∈ f.ker := by simp [MonoidHom.mem_ker, hfc]
  simpa using (commutator D).mul_mem hc (kernel hdiff)

end FiniteCommonCover

open Function

namespace FiniteCommonCover

def TupleGenerated (d : ℕ) (A : Type*) [Group A] : Prop :=
  ∃ a : Fin d → A, Subgroup.closure (Set.range a) = ⊤

def Common (d : ℕ) (A B : Type) [Group A] [Group B] : Prop :=
  ∃ D : FiniteGrp.{0}, commutator D = ⊤ ∧ TupleGenerated d D ∧
    (∃ u : D →* A, Surjective u) ∧ ∃ v : D →* B, Surjective v

private theorem derived_onto {E A : Type*} [Group E] [Group A]
    (f : E →* A) (hf : Surjective f) (p : commutator A = ⊤) :
    Surjective (f.comp (commutator E).subtype) := by
  have covers : (commutator E).map f = ⊤ := by
    rw [map_commutator_eq, MonoidHom.range_eq_top.mpr hf, ← commutator_def, p]
  intro a
  obtain ⟨x, hx, h⟩ : a ∈ (commutator E).map f := by rw [covers]; trivial
  exact ⟨⟨x, hx⟩, h⟩

/-- Lift a common quotient by one chief factor, keeping both perfectness and
the number of generators. -/
theorem chief_step {d : ℕ} {A B Q : Type} [Group A] [Finite A] [Group B] [Finite B]
    [Group Q] (f : A →* Q) (g : B →* Q) (hf : Surjective f) (hg : Surjective g)
    (pA : commutator A = ⊤) (pB : commutator B = ⊤)
    (tA : TupleGenerated d A) (tB : TupleGenerated d B)
    (minimal : ∀ K : Subgroup B, K.Normal → K ≤ g.ker → K = ⊥ ∨ K = g.ker) :
    Common d A B := by
  classical
  obtain ⟨w, hA, hB, compat⟩ := FiniteGeneratorLifting.synchronized_subdirect f g hf hg tA tB
  let E := Subgroup.closure (Set.range w)
  let a : E →* A := (MonoidHom.fst A B).comp E.subtype
  let b : E →* B := (MonoidHom.snd A B).comp E.subtype
  have ontoA : Surjective a := by
    intro x
    obtain ⟨e, he, eq⟩ : x ∈ E.map (MonoidHom.fst A B) := by rw [hA]; trivial
    exact ⟨⟨e, he⟩, eq⟩
  have ontoB : Surjective b := by
    intro x
    obtain ⟨e, he, eq⟩ : x ∈ E.map (MonoidHom.snd A B) := by rw [hB]; trivial
    exact ⟨⟨e, he⟩, eq⟩
  have inside : a.ker.map b ≤ g.ker := by
    rintro _ ⟨e, he, rfl⟩
    have ha := MonoidHom.mem_ker.mp he
    change g e.val.2 = 1
    rw [← compat e e.property, show e.val.1 = 1 from ha, map_one]
  by_cases central : g.ker ≤ Subgroup.center B
  · have kerC : a.ker ≤ Subgroup.center E := by
      intro x hx
      apply Subgroup.mem_center_iff.mpr
      intro y
      apply Subtype.ext
      apply Prod.ext
      · change y.val.1 * x.val.1 = x.val.1 * y.val.1
        rw [show x.val.1 = 1 from MonoidHom.mem_ker.mp hx, mul_one, one_mul]
      · exact Subgroup.mem_center_iff.mp (central (inside ⟨x, hx, rfl⟩)) (b y)
    let C := commutator E
    let c := a.comp C.subtype
    have cp : commutator C = ⊤ := perfect_derived_of_central a ontoA kerC pA
    have ontoC : Surjective c := derived_onto a ontoA pA
    have kerC' : c.ker ≤ Subgroup.center C := by
      intro x hx
      apply Subgroup.mem_center_iff.mpr
      intro y
      exact Subtype.ext (Subgroup.mem_center_iff.mp (kerC (show a x.val = 1 from hx)) y.val)
    obtain ⟨u, hu⟩ := tA
    choose v hv using fun i => ontoC (u i)
    have generates := generating_of_central c kerC' cp v (by rwa [show c ∘ v = u from funext hv])
    exact ⟨FiniteGrp.of C, cp, ⟨v, generates⟩, ⟨c, ontoC⟩, ⟨_, derived_onto b ontoB pB⟩⟩
  · have joint : a.ker ⊓ b.ker = ⊥ := by
      apply le_antisymm _ bot_le
      intro x hx
      exact Subgroup.mem_bot.mpr (Subtype.ext (Prod.ext (MonoidHom.mem_ker.mp hx.1) (MonoidHom.mem_ker.mp hx.2)))
    have pE := perfect_noncentral a b ontoA ontoB joint g.ker minimal central inside pA
    let v (i : Fin d) : E := ⟨w i, Subgroup.subset_closure ⟨i, rfl⟩⟩
    have generates : Subgroup.closure (Set.range v) = ⊤ := by
      apply Subgroup.map_injective (f := E.subtype) Subtype.coe_injective
      rw [MonoidHom.map_closure, ← Set.range_comp, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
      rfl
    exact ⟨FiniteGrp.of E, pE, ⟨v, generates⟩, ⟨a, ontoA⟩, ⟨b, ontoB⟩⟩

end FiniteCommonCover

open Function

namespace FiniteCommonCover

theorem tuple_iff_finset {A : Type*} [Group A] {d : ℕ} :
    TupleGenerated d A ↔ ∃ s : Finset A, s.card ≤ d ∧ Subgroup.closure (s : Set A) = ⊤ := by
  classical
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨Finset.univ.image w, ?_, ?_⟩
    · simpa using (Finset.card_image_le (s := Finset.univ) (f := w))
    · simpa using hw
  · rintro ⟨s, hs, hg⟩
    obtain ⟨e : s ↪ Fin d⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card s ≤ Fintype.card (Fin d) by simpa using hs)
    let w := Function.extend e (fun x : s => (x : A)) (fun _ => (1 : A))
    refine ⟨w, top_unique ?_⟩
    rw [← hg]
    apply Subgroup.closure_mono
    intro x hx
    exact ⟨e ⟨x, hx⟩, e.injective.extend_apply _ _ ⟨x, hx⟩⟩

/-- Proposition 7.6 of Pagano–Shusterman. The quotient by a minimal normal
subgroup reduces the order of the second group. -/
theorem common_cover {d : ℕ} (A B : FiniteGrp.{0}) (pA : commutator A = ⊤)
    (pB : commutator B = ⊤) (tA : TupleGenerated d A) (tB : TupleGenerated d B) :
    Common d A B := by
  classical
  have aux : ∀ n : ℕ, ∀ B : FiniteGrp.{0}, Nat.card B = n →
      commutator B = ⊤ → TupleGenerated d B → Common d A B := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro B size pB tB
      by_cases small : Subsingleton B
      · let _ := small
        exact ⟨A, pA, tA, ⟨MonoidHom.id A, surjective_id⟩,
          ⟨1, fun x => ⟨1, Subsingleton.elim _ x⟩⟩⟩
      · let _ : Nontrivial B := not_subsingleton_iff_nontrivial.mp small
        have wf : WellFounded (fun X Y : Subgroup B => X < Y) :=
          Finite.wellFounded_of_trans_of_irrefl _
        let candidates := {N : Subgroup B | N.Normal ∧ N ≠ ⊥}
        obtain ⟨N, hN, minN⟩ := wf.has_min candidates ⟨⊤, inferInstance, top_ne_bot⟩
        let _ : N.Normal := hN.1
        have minimal (K : Subgroup B) (hK : K.Normal) (le : K ≤ N) : K = ⊥ ∨ K = N := by
          by_cases bot : K = ⊥
          · exact Or.inl bot
          · right
            by_contra ne
            exact minN K ⟨hK, bot⟩ (lt_of_le_of_ne le ne)
        let q := QuotientGroup.mk' N
        have onto := QuotientGroup.mk'_surjective N
        have smaller : Nat.card (B ⧸ N) < n := by
          rw [← size, Subgroup.card_eq_card_quotient_mul_card_subgroup N]
          exact lt_mul_of_one_lt_right Nat.card_pos (N.one_lt_card_iff_ne_bot.mpr hN.2)
        have pQ : commutator (B ⧸ N) = ⊤ := by
          have h := map_commutator_eq B q
          rw [pB, ← MonoidHom.range_eq_map, MonoidHom.range_eq_top.mpr onto] at h
          simpa [commutator_def] using h.symm
        obtain ⟨w, hw⟩ := tB
        have tQ : TupleGenerated d (B ⧸ N) := by
          refine ⟨q ∘ w, ?_⟩
          rw [Set.range_comp, ← q.map_closure, hw, ← MonoidHom.range_eq_map, MonoidHom.range_eq_top.mpr onto]
        obtain ⟨C, pC, tC, ⟨f, hf⟩, ⟨g, hg⟩⟩ := ih _ smaller (FiniteGrp.of (B ⧸ N)) rfl pQ tQ
        have mkmin (K : Subgroup B) (hK : K.Normal) : K ≤ q.ker → K = ⊥ ∨ K = q.ker := by
          change K ≤ (QuotientGroup.mk' N).ker → K = ⊥ ∨ K = (QuotientGroup.mk' N).ker
          rw [QuotientGroup.ker_mk']
          exact minimal K hK
        obtain ⟨D, pD, tD, ⟨a, ha⟩, b⟩ :=
          chief_step g q hg onto pC pB tC ⟨w, hw⟩ mkmin
        exact ⟨D, pD, tD, ⟨f.comp a, hf.comp ha⟩, b⟩
  exact aux _ B rfl pB tB

end FiniteCommonCover

theorem OMA.solution : OMA.R_arxiv_2309_16252_R3_H1_R1.H1 := by
  intro d _
  dsimp only
  intro A B
  obtain ⟨D, pD, tD, f, g⟩ := FiniteCommonCover.common_cover A.val B.val A.property.1 B.property.1
    (FiniteCommonCover.tuple_iff_finset.mpr A.property.2) (FiniteCommonCover.tuple_iff_finset.mpr B.property.2)
  exact ⟨⟨D, pD, FiniteCommonCover.tuple_iff_finset.mp tD⟩, f, g⟩
