import OMAStatements.S_mo_248173
import Mathlib

open OMA.S_mo_248173
open Set Filter MulAction
open scoped Topology

namespace FMProof

variable {G X : Type} [Group G]

private noncomputable def avg (S A : Set X) : ℝ :=
  (A ∩ S).ncard / (S.ncard : ℝ)

private lemma avg_mean {S : Set X} (hs : S.Finite) (hn : S.Nonempty) :
    IsMean (avg S) := by
  have hp : (0 : ℝ) < S.ncard := by exact_mod_cast (Set.ncard_pos hs).2 hn
  refine ⟨fun A => by unfold avg; positivity, ?_, ?_⟩
  · simp [avg, hp.ne']
  · intro A B hd
    have hi : Disjoint (A ∩ S) (B ∩ S) :=
      hd.mono inter_subset_left inter_subset_left
    simp only [avg, union_inter_distrib_right, Set.ncard_union_eq hi
      (hs.subset inter_subset_right) (hs.subset inter_subset_right), Nat.cast_add, add_div]

private lemma avg_inv [MulAction G X] (x : X) :
    IsActionInvariant G (avg (orbit G x)) := by
  intro g A
  unfold avg
  have he : (fun y : X => g • y) '' orbit G x = orbit G x := smul_orbit g x
  have hei : ((fun y : X => g • y) '' A) ∩ orbit G x =
      (fun y : X => g • y) '' (A ∩ orbit G x) := by
    rw [Set.image_inter (MulAction.injective g), he]
  rw [hei, Set.ncard_image_of_injective _ (MulAction.injective g)]

private lemma avg_bound {S : Set X} (hs : S.Finite) (hn : S.Nonempty) (A : Set X) :
    avg S A ∈ Icc (0 : ℝ) 1 := by
  have hp : (0 : ℝ) < S.ncard := by exact_mod_cast (Set.ncard_pos hs).2 hn
  refine ⟨by unfold avg; positivity, ?_⟩
  unfold avg
  apply (div_le_iff₀ hp).2
  rw [one_mul]
  exact_mod_cast Set.ncard_le_ncard inter_subset_right hs

private lemma atomless [MulAction G X]
    (hi : {x : X | (orbit G x).Finite}.Infinite) :
    ∃ m : Set X → ℝ, IsMean m ∧ IsActionInvariant G m ∧ ∀ x, m {x} = 0 := by
  classical
  let Y := {x : X // (orbit G x).Finite}
  letI : Infinite Y := hi.to_subtype
  let u : Ultrafilter Y := Ultrafilter.of cofinite
  let a (y : Y) := avg (orbit G y.1)
  have hm (y : Y) : IsMean (a y) := avg_mean y.2 ⟨y.1, mem_orbit_self _⟩
  have hlim (A : Set X) : ∃ v ∈ Icc (0 : ℝ) 1,
      Tendsto (fun y : Y => a y A) (u : Filter Y) (𝓝 v) := by
    apply isCompact_Icc.ultrafilter_le_nhds' (u.map (fun y => a y A))
    change ∀ᶠ y : Y in (u : Filter Y), a y A ∈ Icc (0 : ℝ) 1
    exact Filter.Eventually.of_forall fun y => avg_bound y.2 ⟨y.1, mem_orbit_self _⟩ A
  choose m hb ht using hlim
  refine ⟨m, ⟨fun A => (hb A).1, ?_, ?_⟩, ?_, ?_⟩
  · apply tendsto_nhds_unique (ht univ)
    exact tendsto_const_nhds.congr fun y => (hm y).2.1.symm
  · intro A B hd
    apply tendsto_nhds_unique (ht (A ∪ B))
    exact ((ht A).add (ht B)).congr fun y => ((hm y).2.2 A B hd).symm
  · intro g A
    apply tendsto_nhds_unique (ht _)
    exact (ht A).congr fun y => (avg_inv (G := G) y.1 g A).symm
  · intro x
    apply tendsto_nhds_unique (ht {x})
    have hf : {y : Y | y.1 ∈ orbit G x}.Finite := by
      by_cases h : (orbit G x).Finite
      · exact h.preimage Subtype.val_injective.injOn
      · have he : {y : Y | y.1 ∈ orbit G x} = ∅ := by
          ext y
          simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
          intro hy
          exact h ((orbit_eq_iff.mpr hy) ▸ y.2)
        rw [he]
        exact finite_empty
    have hev : ∀ᶠ y : Y in (u : Filter Y), y ∉ {y : Y | y.1 ∈ orbit G x} :=
      (Ultrafilter.of_le cofinite) hf.eventually_cofinite_notMem
    apply tendsto_const_nhds.congr'
    filter_upwards [hev] with y hy
    have hxy : x ∉ orbit G y.1 := fun h => hy (mem_orbit_symm.mp h)
    have he : ({x} ∩ orbit G y.1) = ∅ := by
      ext z
      simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false]
      rintro ⟨rfl, hz⟩
      exact hxy hz
    simp [a, avg, he]

private def cact (P : G → Prop) (h : ∀ (g x : G), P x → P (g * x * g⁻¹)) :
    MulAction G {x : G // P x} where
  smul g x := ⟨g * x.1 * g⁻¹, h g x x.2⟩
  one_smul x := Subtype.ext (by
    change 1 * x.1 * (1 : G)⁻¹ = x.1
    simp)
  mul_smul g k x := Subtype.ext (by
    change (g * k) * x.1 * (g * k)⁻¹ = g * (k * x.1 * k⁻¹) * g⁻¹
    simp [mul_assoc, mul_inv_rev])

private lemma orbit_val (P : G → Prop) (h : ∀ (g x : G), P x → P (g * x * g⁻¹))
    (x : {x : G // P x}) :
    letI := cact P h
    Subtype.val '' orbit G x = conjClass x.1 := by
  letI := cact P h
  ext z
  constructor
  · rintro ⟨y, ⟨g, rfl⟩, rfl⟩
    exact ⟨g, rfl⟩
  · rintro ⟨g, rfl⟩
    exact ⟨g • x, mem_orbit _ _, rfl⟩

private lemma finite_zero (m : Set X → ℝ) (hm : IsMean m) (hz : ∀ x, m {x} = 0)
    (S : Set X) (hs : S.Finite) : m S = 0 := by
  induction S, hs using Set.Finite.induction_on with
  | empty =>
    have h := hm.2.2 ∅ ∅ (by simp)
    simp at h
    linarith
  | insert ha hs ih =>
    rw [← Set.singleton_union, hm.2.2 _ _ (by simpa using ha), hz, ih, add_zero]

end FMProof

open FMProof

theorem OMA.solution : type_of% @OMA.S_mo_248173.main := by
  classical
  intro G _ hFM
  have hn (g x : G) (hx : x ≠ 1) : g * x * g⁻¹ ≠ 1 := by
    intro he
    apply hx
    calc
      x = g⁻¹ * (g * x * g⁻¹) * g := by simp [mul_assoc]
      _ = 1 := by simp [he]
  constructor
  · letI := cact (fun x : G => x ≠ 1) hn
    constructor
    · intro hm g hg hc
      let x : {x : G // x ≠ 1} := ⟨g, hg⟩
      have hf : (orbit G x).Finite := by
        rw [← orbit_val _ hn x] at hc
        exact hc.of_finite_image Subtype.val_injective.injOn
      exact hm ⟨avg (orbit G x), avg_mean hf ⟨x, mem_orbit_self x⟩, avg_inv x⟩
    · intro hi ⟨m, hm, hv⟩
      obtain ⟨x, hx⟩ := hFM _ m hm hv
      exact hi x x.2 (orbit_val _ hn x ▸ hx.image Subtype.val)
  · have hor (x : G) : orbit (ConjAct G) x = conjClass x := by
      ext y
      rfl
    constructor
    · intro hm
      by_contra hi
      have h : {x : G | (orbit (ConjAct G) x).Finite}.Infinite := by
        simpa only [hor, fcCenter, Set.Infinite] using hi
      obtain ⟨m, h1, h2, h3⟩ := atomless (G := ConjAct G) h
      exact hm ⟨m, h1, fun g A => h2 (ConjAct.toConjAct g) A, h3⟩
    · intro hf ⟨m, hm, hv, hz⟩
      have hc (g x : G) (hx : x ∉ fcCenter G) : g * x * g⁻¹ ∉ fcCenter G := by
        intro he
        apply hx
        change (conjClass (g * x * g⁻¹)).Finite at he
        change (conjClass x).Finite
        rw [← hor] at he ⊢
        change (orbit (ConjAct G) (ConjAct.toConjAct g • x)).Finite at he
        rwa [orbit_smul] at he
      let Y := {x : G // x ∉ fcCenter G}
      letI := cact (fun x => x ∉ fcCenter G) hc
      let m' (A : Set Y) := m (Subtype.val '' A)
      have hzero := finite_zero m hm hz _ hf
      have hco : m (fcCenter G)ᶜ = 1 := by
        have h := hm.2.2 (fcCenter G) (fcCenter G)ᶜ disjoint_compl_right
        rw [union_compl_self, hm.2.1, hzero, zero_add] at h
        exact h.symm
      have hm' : IsMean m' := by
        refine ⟨fun A => hm.1 _, ?_, ?_⟩
        · change m (Subtype.val '' (univ : Set Y)) = 1
          rw [Set.image_univ]
          change m (Set.range (Subtype.val : {x : G // x ∉ fcCenter G} → G)) = 1
          have he : Set.range (Subtype.val : {x : G // x ∉ fcCenter G} → G) =
              (fcCenter G)ᶜ := by
            ext x
            constructor
            · rintro ⟨y, rfl⟩
              exact y.2
            · intro hx
              exact ⟨⟨x, hx⟩, rfl⟩
          rw [he]
          exact hco
        · intro A B hd
          change m (Subtype.val '' (A ∪ B)) = m (Subtype.val '' A) + m (Subtype.val '' B)
          rw [Set.image_union]
          exact hm.2.2 _ _ (hd.image (Subtype.val_injective.injOn (s := univ)) (subset_univ _) (subset_univ _))
      have hv' : IsActionInvariant G m' := by
        intro g A
        simp only [m', Set.image_image]
        change m ((fun x : Y => g * x.1 * g⁻¹) '' A) = m (Subtype.val '' A)
        simpa only [Set.image_image] using hv g (Subtype.val '' A)
      obtain ⟨x, hx⟩ := hFM Y m' hm' hv'
      apply x.2
      change (conjClass x.1).Finite
      rw [← orbit_val _ hc x]
      exact hx.image Subtype.val
