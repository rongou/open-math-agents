import OMAStatements.S_opg_which_compact_boundaryless_3_manifolds_embed_smoothly_in_the_4_sphere

/-!
Reduction R1 for smooth embeddability of closed 3-manifolds in `S^4`
(`opg-which-compact-boundaryless-3-manifolds-embed-smoothly-in-the-4-sphere`).

We reduce decidability of `EmbedsSmoothly` over all closed 3-manifold triangulation codes to:
* `H1` (Alexander duality / Jordan–Brouwer orientability obstruction): every closed 3-manifold
  triangulation code that embeds smoothly in `S^4` is combinatorially orientable—its tetrahedra
  admit a `±1` orientation assignment (`mask < 2 ^ code.2.length`) such that any two tetrahedra
  with distinct vertex sets that share a 2-face induce opposite boundary orientations on that face.
* `H2` (Decidability on non-empty orientable closed 3-manifolds): there exists a computable
  predicate deciding `EmbedsSmoothly` on all non-empty combinatorially orientable closed
  3-manifold codes.

In `main`, we prove completely:
1. `embedsSmoothly_nil`: the empty triangulation `(n, [])` embeds smoothly in `S^4` (constructing
   the empty smooth 3-manifold atlas, `IsManifold (𝓡 3) ∞`, and `IsSmoothEmbedding` of
   `isEmptyElim` into `Sphere 4`).
2. `computablePred_orientable`: combinatorial orientability of a triangulation code is primitive
   recursive (`PrimrecPred`), hence `ComputablePred`.
3. `computablePred_and` / `computablePred_or`: combining `code.2 = []`, combinatorial
   orientability, and the computable decider from `H2` yields a single `ComputablePred` deciding
   `EmbedsSmoothly` on all closed 3-manifold codes.
-/

namespace OMA.R_opg_which_compact_boundaryless_3_manifolds_embed_smoothly_in_the_4_sphere_R1

open OMA.S_opg_which_compact_boundaryless_3_manifolds_embed_smoothly_in_the_4_sphere
open Manifold
open scoped ContDiff Manifold

private lemma isEmpty_realization_nil (n : ℕ) : IsEmpty (Realization (n, [])) :=
  ⟨fun ⟨_, _, _, s, hs, _⟩ => by simp at hs⟩

private lemma embedsSmoothly_nil (n : ℕ) : EmbedsSmoothly (n, []) := by
  have : IsEmpty (Realization (n, [])) := isEmpty_realization_nil n
  let atlas : ChartedSpace (Euclidean 3) (Realization (n, [])) :=
    { atlas := ∅
      chartAt := fun x => isEmptyElim x
      mem_chart_source := fun x => isEmptyElim x
      chart_mem_atlas := fun x => isEmptyElim x }
  let : ChartedSpace (Euclidean 3) (Realization (n, [])) := atlas
  have : HasGroupoid (Realization (n, [])) (contDiffGroupoid ∞ (𝓡 3)) :=
    { compatible := fun {e e'} he _ => (Set.notMem_empty e he).elim }
  have : IsManifold (𝓡 3) ∞ (Realization (n, [])) := ⟨⟩
  refine ⟨atlas, inferInstance, fun x => isEmptyElim x, ?_⟩
  refine ⟨?_, ?_⟩
  · exact ⟨ℝ, inferInstance, inferInstance, fun x => isEmptyElim x⟩
  · refine ⟨⟨?_⟩, fun x => isEmptyElim x⟩
    ext s
    have hs : s = ∅ := Set.eq_empty_of_isEmpty s
    subst hs
    exact ⟨fun _ => ⟨∅, isOpen_empty, rfl⟩, fun _ => isOpen_empty⟩

private lemma computablePred_and {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : ComputablePred p) (hq : ComputablePred q) :
    ComputablePred (fun a => p a ∧ q a) := by
  rcases hp with ⟨dp, hpc⟩
  rcases hq with ⟨dq, hqc⟩
  let _ := dp
  let _ := dq
  refine ⟨inferInstance, ?_⟩
  exact (Primrec.and.to_comp.comp hpc hqc).of_eq fun a => by
    simp

private lemma computablePred_or {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : ComputablePred p) (hq : ComputablePred q) :
    ComputablePred (fun a => p a ∨ q a) := by
  rcases hp with ⟨dp, hpc⟩
  rcases hq with ⟨dq, hqc⟩
  let _ := dp
  let _ := dq
  refine ⟨inferInstance, ?_⟩
  exact (Primrec.or.to_comp.comp hpc hqc).of_eq fun a => by
    simp

private lemma primrecPred_imp {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : PrimrecPred p) (hq : PrimrecPred q) : PrimrecPred (fun a => p a → q a) :=
  (hp.not.or hq).of_eq fun _ => by tauto

private lemma primrecRel_forall_lt {β : Type*} [Primcodable β] {R : ℕ → β → Prop}
    (hf : PrimrecRel R) : PrimrecRel (fun n (y : β) => ∀ x < n, R x y) :=
  (hf.forall_mem_list.comp (Primrec.list_range.comp Primrec.fst) Primrec.snd).of_eq (by simp)

private lemma primrecRel_exists_lt {β : Type*} [Primcodable β] {R : ℕ → β → Prop}
    (hf : PrimrecRel R) : PrimrecRel (fun n (y : β) => ∃ x < n, R x y) :=
  (hf.exists_mem_list.comp (Primrec.list_range.comp Primrec.fst) Primrec.snd).of_eq (by simp)

private lemma primrec_pow : Primrec₂ (· ^ · : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private lemma primrec_list3 {α : Type*} [Primcodable α]
    {a b c : α → ℕ} (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) :
    Primrec (fun x => [a x, b x, c x]) :=
  Primrec.list_cons.comp ha (Primrec.list_cons.comp hb (Primrec.list_cons.comp hc (Primrec.const [])))

private lemma primrec_face {α : Type*} [Primcodable α]
    {t : α → List ℕ} {k : α → ℕ} (ht : Primrec t) (hk : Primrec k) :
    Primrec (fun x => (t x).take (k x) ++ (t x).drop (k x + 1)) :=
  Primrec.list_append.comp
    (Primrec.list_take.comp hk ht)
    (Primrec.list_drop.comp (Primrec.succ.comp hk) ht)

private lemma primrec_signBit {α : Type*} [Primcodable α]
    {mask idx k : α → ℕ} (hm : Primrec mask) (hi : Primrec idx) (hk : Primrec k) :
    Primrec (fun x => decide ((mask x / 2 ^ idx x) % 2 = 1) != decide (k x % 2 = 1)) := by
  have h1 : Primrec (fun x => decide ((mask x / 2 ^ idx x) % 2 = 1)) :=
    (Primrec.eq.comp
      (Primrec.nat_mod.comp
        (Primrec.nat_div.comp hm (primrec_pow.comp (Primrec.const 2) hi))
        (Primrec.const 2))
      (Primrec.const 1)).decide
  have h2 : Primrec (fun x => decide (k x % 2 = 1)) :=
    (Primrec.eq.comp (Primrec.nat_mod.comp hk (Primrec.const 2)) (Primrec.const 1)).decide
  exact (Primrec.not.comp (Primrec.eq.comp h1 h2).decide).of_eq fun x => by
    cases decide ((mask x / 2 ^ idx x) % 2 = 1) <;> cases decide (k x % 2 = 1) <;> rfl

private lemma primrecPred_faceCompat :
    PrimrecPred (fun u : (((((TriangulationCode × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) =>
      let code := u.1.1.1.1.1
      let mask := u.1.1.1.1.2
      let i := u.1.1.1.2
      let j := u.1.1.2
      let p := u.1.2
      let q := u.2
      let t₁ := code.2.getD i []
      let t₂ := code.2.getD j []
      let f₁ := t₁.take p ++ t₁.drop (p + 1)
      let f₂ := t₂.take q ++ t₂.drop (q + 1)
      let x₀ := f₁.getD 0 0
      let x₁ := f₁.getD 1 0
      let x₂ := f₁.getD 2 0
      let s₁ := decide ((mask / 2 ^ i) % 2 = 1) != decide (p % 2 = 1)
      let s₂ := decide ((mask / 2 ^ j) % 2 = 1) != decide (q % 2 = 1)
      f₁.length = 3 →
        ((f₂ = [x₀, x₁, x₂] ∨ f₂ = [x₁, x₂, x₀] ∨ f₂ = [x₂, x₀, x₁]) → s₁ ≠ s₂) ∧
        ((f₂ = [x₀, x₂, x₁] ∨ f₂ = [x₂, x₁, x₀] ∨ f₂ = [x₁, x₀, x₂]) → s₁ = s₂)) := by
  let hcode : Primrec (fun u : (((((TriangulationCode × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) => u.1.1.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
  let hmask : Primrec (fun u : (((((TriangulationCode × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) => u.1.1.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
  let hi : Primrec (fun u : (((((TriangulationCode × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) => u.1.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  let hj : Primrec (fun u : (((((TriangulationCode × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) => u.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  let hp : Primrec (fun u : (((((TriangulationCode × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) => u.1.2) :=
    Primrec.snd.comp Primrec.fst
  let hq : Primrec (fun u : (((((TriangulationCode × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) => u.2) :=
    Primrec.snd
  let hT : Primrec (fun u : (((((TriangulationCode × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) => u.1.1.1.1.1.2) :=
    Primrec.snd.comp hcode
  let ht₁ := Primrec.list_getD ([] : List ℕ) |>.comp hT hi
  let ht₂ := Primrec.list_getD ([] : List ℕ) |>.comp hT hj
  let hf₁ := primrec_face ht₁ hp
  let hf₂ := primrec_face ht₂ hq
  let hx₀ := Primrec.list_getD 0 |>.comp hf₁ (Primrec.const 0)
  let hx₁ := Primrec.list_getD 0 |>.comp hf₁ (Primrec.const 1)
  let hx₂ := Primrec.list_getD 0 |>.comp hf₁ (Primrec.const 2)
  let hs₁ := primrec_signBit hmask hi hp
  let hs₂ := primrec_signBit hmask hj hq
  have hlen : PrimrecPred (fun u : (((((TriangulationCode × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) =>
      ((u.1.1.1.1.1.2.getD u.1.1.1.2 []).take u.1.2 ++
        (u.1.1.1.1.1.2.getD u.1.1.1.2 []).drop (u.1.2 + 1)).length = 3) :=
    Primrec.eq.comp (Primrec.list_length.comp hf₁) (Primrec.const 3)
  have heven : PrimrecPred (fun u : (((((TriangulationCode × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) =>
      let f₁ := (u.1.1.1.1.1.2.getD u.1.1.1.2 []).take u.1.2 ++
                (u.1.1.1.1.1.2.getD u.1.1.1.2 []).drop (u.1.2 + 1)
      let f₂ := (u.1.1.1.1.1.2.getD u.1.1.2 []).take u.2 ++
                (u.1.1.1.1.1.2.getD u.1.1.2 []).drop (u.2 + 1)
      f₂ = [f₁.getD 0 0, f₁.getD 1 0, f₁.getD 2 0] ∨
      f₂ = [f₁.getD 1 0, f₁.getD 2 0, f₁.getD 0 0] ∨
      f₂ = [f₁.getD 2 0, f₁.getD 0 0, f₁.getD 1 0]) :=
    (Primrec.eq.comp hf₂ (primrec_list3 hx₀ hx₁ hx₂)).or
      ((Primrec.eq.comp hf₂ (primrec_list3 hx₁ hx₂ hx₀)).or
        (Primrec.eq.comp hf₂ (primrec_list3 hx₂ hx₀ hx₁)))
  have hodd : PrimrecPred (fun u : (((((TriangulationCode × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) =>
      let f₁ := (u.1.1.1.1.1.2.getD u.1.1.1.2 []).take u.1.2 ++
                (u.1.1.1.1.1.2.getD u.1.1.1.2 []).drop (u.1.2 + 1)
      let f₂ := (u.1.1.1.1.1.2.getD u.1.1.2 []).take u.2 ++
                (u.1.1.1.1.1.2.getD u.1.1.2 []).drop (u.2 + 1)
      f₂ = [f₁.getD 0 0, f₁.getD 2 0, f₁.getD 1 0] ∨
      f₂ = [f₁.getD 2 0, f₁.getD 1 0, f₁.getD 0 0] ∨
      f₂ = [f₁.getD 1 0, f₁.getD 0 0, f₁.getD 2 0]) :=
    (Primrec.eq.comp hf₂ (primrec_list3 hx₀ hx₂ hx₁)).or
      ((Primrec.eq.comp hf₂ (primrec_list3 hx₂ hx₁ hx₀)).or
        (Primrec.eq.comp hf₂ (primrec_list3 hx₁ hx₀ hx₂)))
  have hseq : PrimrecPred (fun u : (((((TriangulationCode × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) =>
      (decide ((u.1.1.1.1.2 / 2 ^ u.1.1.1.2) % 2 = 1) != decide (u.1.2 % 2 = 1)) =
      (decide ((u.1.1.1.1.2 / 2 ^ u.1.1.2) % 2 = 1) != decide (u.2 % 2 = 1))) :=
    Primrec.eq.comp hs₁ hs₂
  exact primrecPred_imp hlen ((primrecPred_imp heven hseq.not).and (primrecPred_imp hodd hseq))

private lemma computablePred_orientable :
    ComputablePred (fun code : TriangulationCode =>
      ∃ mask < 2 ^ code.2.length,
        ∀ i < code.2.length, ∀ j < code.2.length,
          let t₁ := code.2.getD i []
          let t₂ := code.2.getD j []
          (∃ v ∈ t₁, v ∉ t₂) →
          ∀ p < 4, ∀ q < 4,
            let f₁ := t₁.take p ++ t₁.drop (p + 1)
            let f₂ := t₂.take q ++ t₂.drop (q + 1)
            let x₀ := f₁.getD 0 0
            let x₁ := f₁.getD 1 0
            let x₂ := f₁.getD 2 0
            let s₁ := decide ((mask / 2 ^ i) % 2 = 1) != decide (p % 2 = 1)
            let s₂ := decide ((mask / 2 ^ j) % 2 = 1) != decide (q % 2 = 1)
            f₁.length = 3 →
              ((f₂ = [x₀, x₁, x₂] ∨ f₂ = [x₁, x₂, x₀] ∨ f₂ = [x₂, x₀, x₁]) → s₁ ≠ s₂) ∧
              ((f₂ = [x₀, x₂, x₁] ∨ f₂ = [x₂, x₁, x₀] ∨ f₂ = [x₁, x₀, x₂]) → s₁ = s₂)) := by
  have hq : PrimrecPred (fun u : ((((TriangulationCode × ℕ) × ℕ) × ℕ) × ℕ) =>
      ∀ q < 4,
        let code := u.1.1.1.1
        let mask := u.1.1.1.2
        let i := u.1.1.2
        let j := u.1.2
        let p := u.2
        let t₁ := code.2.getD i []
        let t₂ := code.2.getD j []
        let f₁ := t₁.take p ++ t₁.drop (p + 1)
        let f₂ := t₂.take q ++ t₂.drop (q + 1)
        let x₀ := f₁.getD 0 0
        let x₁ := f₁.getD 1 0
        let x₂ := f₁.getD 2 0
        let s₁ := decide ((mask / 2 ^ i) % 2 = 1) != decide (p % 2 = 1)
        let s₂ := decide ((mask / 2 ^ j) % 2 = 1) != decide (q % 2 = 1)
        f₁.length = 3 →
          ((f₂ = [x₀, x₁, x₂] ∨ f₂ = [x₁, x₂, x₀] ∨ f₂ = [x₂, x₀, x₁]) → s₁ ≠ s₂) ∧
          ((f₂ = [x₀, x₂, x₁] ∨ f₂ = [x₂, x₁, x₀] ∨ f₂ = [x₁, x₀, x₂]) → s₁ = s₂)) := by
    have hrel : PrimrecRel (fun q (u : ((((TriangulationCode × ℕ) × ℕ) × ℕ) × ℕ)) =>
        let code := u.1.1.1.1
        let mask := u.1.1.1.2
        let i := u.1.1.2
        let j := u.1.2
        let p := u.2
        let t₁ := code.2.getD i []
        let t₂ := code.2.getD j []
        let f₁ := t₁.take p ++ t₁.drop (p + 1)
        let f₂ := t₂.take q ++ t₂.drop (q + 1)
        let x₀ := f₁.getD 0 0
        let x₁ := f₁.getD 1 0
        let x₂ := f₁.getD 2 0
        let s₁ := decide ((mask / 2 ^ i) % 2 = 1) != decide (p % 2 = 1)
        let s₂ := decide ((mask / 2 ^ j) % 2 = 1) != decide (q % 2 = 1)
        f₁.length = 3 →
          ((f₂ = [x₀, x₁, x₂] ∨ f₂ = [x₁, x₂, x₀] ∨ f₂ = [x₂, x₀, x₁]) → s₁ ≠ s₂) ∧
          ((f₂ = [x₀, x₂, x₁] ∨ f₂ = [x₂, x₁, x₀] ∨ f₂ = [x₁, x₀, x₂]) → s₁ = s₂)) :=
      primrecPred_faceCompat.comp (Primrec.pair Primrec.snd Primrec.fst)
    exact (primrecRel_forall_lt hrel).comp (Primrec.const 4) Primrec.id
  have hp : PrimrecPred (fun u : (((TriangulationCode × ℕ) × ℕ) × ℕ) =>
      ∀ p < 4, ∀ q < 4,
        let code := u.1.1.1
        let mask := u.1.1.2
        let i := u.1.2
        let j := u.2
        let t₁ := code.2.getD i []
        let t₂ := code.2.getD j []
        let f₁ := t₁.take p ++ t₁.drop (p + 1)
        let f₂ := t₂.take q ++ t₂.drop (q + 1)
        let x₀ := f₁.getD 0 0
        let x₁ := f₁.getD 1 0
        let x₂ := f₁.getD 2 0
        let s₁ := decide ((mask / 2 ^ i) % 2 = 1) != decide (p % 2 = 1)
        let s₂ := decide ((mask / 2 ^ j) % 2 = 1) != decide (q % 2 = 1)
        f₁.length = 3 →
          ((f₂ = [x₀, x₁, x₂] ∨ f₂ = [x₁, x₂, x₀] ∨ f₂ = [x₂, x₀, x₁]) → s₁ ≠ s₂) ∧
          ((f₂ = [x₀, x₂, x₁] ∨ f₂ = [x₂, x₁, x₀] ∨ f₂ = [x₁, x₀, x₂]) → s₁ = s₂)) := by
    have hrel : PrimrecRel (fun p (u : (((TriangulationCode × ℕ) × ℕ) × ℕ)) =>
        ∀ q < 4,
          let code := u.1.1.1
          let mask := u.1.1.2
          let i := u.1.2
          let j := u.2
          let t₁ := code.2.getD i []
          let t₂ := code.2.getD j []
          let f₁ := t₁.take p ++ t₁.drop (p + 1)
          let f₂ := t₂.take q ++ t₂.drop (q + 1)
          let x₀ := f₁.getD 0 0
          let x₁ := f₁.getD 1 0
          let x₂ := f₁.getD 2 0
          let s₁ := decide ((mask / 2 ^ i) % 2 = 1) != decide (p % 2 = 1)
          let s₂ := decide ((mask / 2 ^ j) % 2 = 1) != decide (q % 2 = 1)
          f₁.length = 3 →
            ((f₂ = [x₀, x₁, x₂] ∨ f₂ = [x₁, x₂, x₀] ∨ f₂ = [x₂, x₀, x₁]) → s₁ ≠ s₂) ∧
            ((f₂ = [x₀, x₂, x₁] ∨ f₂ = [x₂, x₁, x₀] ∨ f₂ = [x₁, x₀, x₂]) → s₁ = s₂)) :=
      hq.comp (Primrec.pair Primrec.snd Primrec.fst)
    exact (primrecRel_forall_lt hrel).comp (Primrec.const 4) Primrec.id
  have hdiff : PrimrecPred (fun u : (((TriangulationCode × ℕ) × ℕ) × ℕ) =>
      ∃ v ∈ u.1.1.1.2.getD u.1.2 [], v ∉ u.1.1.1.2.getD u.2 []) := by
    have hmem : PrimrecRel (fun (v : ℕ) (l : List ℕ) => v ∈ l) := by
      have h : PrimrecRel (fun (l : List ℕ) (v : ℕ) => ∃ x ∈ l, x = v) :=
        PrimrecRel.exists_mem_list Primrec.eq
      exact (h.comp Primrec.snd Primrec.fst).of_eq fun ⟨v, l⟩ => by simp
    have hnotmem : PrimrecRel (fun (v : ℕ) (u : (((TriangulationCode × ℕ) × ℕ) × ℕ)) =>
        v ∉ u.1.1.1.2.getD u.2 []) :=
      (hmem.comp Primrec.fst
        (Primrec.list_getD [] |>.comp
          (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))))
          (Primrec.snd.comp Primrec.snd))).not
    exact (PrimrecRel.exists_mem_list hnotmem).comp
      (Primrec.list_getD [] |>.comp
        (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.snd.comp Primrec.fst))
      Primrec.id
  have hpair : PrimrecPred (fun u : (((TriangulationCode × ℕ) × ℕ) × ℕ) =>
      (∃ v ∈ u.1.1.1.2.getD u.1.2 [], v ∉ u.1.1.1.2.getD u.2 []) →
      ∀ p < 4, ∀ q < 4,
        let code := u.1.1.1
        let mask := u.1.1.2
        let i := u.1.2
        let j := u.2
        let t₁ := code.2.getD i []
        let t₂ := code.2.getD j []
        let f₁ := t₁.take p ++ t₁.drop (p + 1)
        let f₂ := t₂.take q ++ t₂.drop (q + 1)
        let x₀ := f₁.getD 0 0
        let x₁ := f₁.getD 1 0
        let x₂ := f₁.getD 2 0
        let s₁ := decide ((mask / 2 ^ i) % 2 = 1) != decide (p % 2 = 1)
        let s₂ := decide ((mask / 2 ^ j) % 2 = 1) != decide (q % 2 = 1)
        f₁.length = 3 →
          ((f₂ = [x₀, x₁, x₂] ∨ f₂ = [x₁, x₂, x₀] ∨ f₂ = [x₂, x₀, x₁]) → s₁ ≠ s₂) ∧
          ((f₂ = [x₀, x₂, x₁] ∨ f₂ = [x₂, x₁, x₀] ∨ f₂ = [x₁, x₀, x₂]) → s₁ = s₂)) :=
    primrecPred_imp hdiff hp
  have hj : PrimrecPred (fun u : ((TriangulationCode × ℕ) × ℕ) =>
      ∀ j < u.1.1.2.length,
        (∃ v ∈ u.1.1.2.getD u.2 [], v ∉ u.1.1.2.getD j []) →
        ∀ p < 4, ∀ q < 4,
          let code := u.1.1
          let mask := u.1.2
          let i := u.2
          let t₁ := code.2.getD i []
          let t₂ := code.2.getD j []
          let f₁ := t₁.take p ++ t₁.drop (p + 1)
          let f₂ := t₂.take q ++ t₂.drop (q + 1)
          let x₀ := f₁.getD 0 0
          let x₁ := f₁.getD 1 0
          let x₂ := f₁.getD 2 0
          let s₁ := decide ((mask / 2 ^ i) % 2 = 1) != decide (p % 2 = 1)
          let s₂ := decide ((mask / 2 ^ j) % 2 = 1) != decide (q % 2 = 1)
          f₁.length = 3 →
            ((f₂ = [x₀, x₁, x₂] ∨ f₂ = [x₁, x₂, x₀] ∨ f₂ = [x₂, x₀, x₁]) → s₁ ≠ s₂) ∧
            ((f₂ = [x₀, x₂, x₁] ∨ f₂ = [x₂, x₁, x₀] ∨ f₂ = [x₁, x₀, x₂]) → s₁ = s₂)) := by
    have hrel : PrimrecRel (fun j (u : ((TriangulationCode × ℕ) × ℕ)) =>
        (∃ v ∈ u.1.1.2.getD u.2 [], v ∉ u.1.1.2.getD j []) →
        ∀ p < 4, ∀ q < 4,
          let code := u.1.1
          let mask := u.1.2
          let i := u.2
          let t₁ := code.2.getD i []
          let t₂ := code.2.getD j []
          let f₁ := t₁.take p ++ t₁.drop (p + 1)
          let f₂ := t₂.take q ++ t₂.drop (q + 1)
          let x₀ := f₁.getD 0 0
          let x₁ := f₁.getD 1 0
          let x₂ := f₁.getD 2 0
          let s₁ := decide ((mask / 2 ^ i) % 2 = 1) != decide (p % 2 = 1)
          let s₂ := decide ((mask / 2 ^ j) % 2 = 1) != decide (q % 2 = 1)
          f₁.length = 3 →
            ((f₂ = [x₀, x₁, x₂] ∨ f₂ = [x₁, x₂, x₀] ∨ f₂ = [x₂, x₀, x₁]) → s₁ ≠ s₂) ∧
            ((f₂ = [x₀, x₂, x₁] ∨ f₂ = [x₂, x₁, x₀] ∨ f₂ = [x₁, x₀, x₂]) → s₁ = s₂)) :=
      hpair.comp (Primrec.pair Primrec.snd Primrec.fst)
    exact (primrecRel_forall_lt hrel).comp
      (Primrec.list_length.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
      Primrec.id
  have hi : PrimrecPred (fun u : (TriangulationCode × ℕ) =>
      ∀ i < u.1.2.length, ∀ j < u.1.2.length,
        (∃ v ∈ u.1.2.getD i [], v ∉ u.1.2.getD j []) →
        ∀ p < 4, ∀ q < 4,
          let code := u.1
          let mask := u.2
          let t₁ := code.2.getD i []
          let t₂ := code.2.getD j []
          let f₁ := t₁.take p ++ t₁.drop (p + 1)
          let f₂ := t₂.take q ++ t₂.drop (q + 1)
          let x₀ := f₁.getD 0 0
          let x₁ := f₁.getD 1 0
          let x₂ := f₁.getD 2 0
          let s₁ := decide ((mask / 2 ^ i) % 2 = 1) != decide (p % 2 = 1)
          let s₂ := decide ((mask / 2 ^ j) % 2 = 1) != decide (q % 2 = 1)
          f₁.length = 3 →
            ((f₂ = [x₀, x₁, x₂] ∨ f₂ = [x₁, x₂, x₀] ∨ f₂ = [x₂, x₀, x₁]) → s₁ ≠ s₂) ∧
            ((f₂ = [x₀, x₂, x₁] ∨ f₂ = [x₂, x₁, x₀] ∨ f₂ = [x₁, x₀, x₂]) → s₁ = s₂)) := by
    have hrel : PrimrecRel (fun i (u : (TriangulationCode × ℕ)) =>
        ∀ j < u.1.2.length,
          (∃ v ∈ u.1.2.getD i [], v ∉ u.1.2.getD j []) →
          ∀ p < 4, ∀ q < 4,
            let code := u.1
            let mask := u.2
            let t₁ := code.2.getD i []
            let t₂ := code.2.getD j []
            let f₁ := t₁.take p ++ t₁.drop (p + 1)
            let f₂ := t₂.take q ++ t₂.drop (q + 1)
            let x₀ := f₁.getD 0 0
            let x₁ := f₁.getD 1 0
            let x₂ := f₁.getD 2 0
            let s₁ := decide ((mask / 2 ^ i) % 2 = 1) != decide (p % 2 = 1)
            let s₂ := decide ((mask / 2 ^ j) % 2 = 1) != decide (q % 2 = 1)
            f₁.length = 3 →
              ((f₂ = [x₀, x₁, x₂] ∨ f₂ = [x₁, x₂, x₀] ∨ f₂ = [x₂, x₀, x₁]) → s₁ ≠ s₂) ∧
              ((f₂ = [x₀, x₂, x₁] ∨ f₂ = [x₂, x₁, x₀] ∨ f₂ = [x₁, x₀, x₂]) → s₁ = s₂)) :=
      hj.comp (Primrec.pair Primrec.snd Primrec.fst)
    exact (primrecRel_forall_lt hrel).comp
      (Primrec.list_length.comp (Primrec.snd.comp Primrec.fst))
      Primrec.id
  have hmask : PrimrecPred (fun code : TriangulationCode =>
      ∃ mask < 2 ^ code.2.length,
        ∀ i < code.2.length, ∀ j < code.2.length,
          (∃ v ∈ code.2.getD i [], v ∉ code.2.getD j []) →
          ∀ p < 4, ∀ q < 4,
            let t₁ := code.2.getD i []
            let t₂ := code.2.getD j []
            let f₁ := t₁.take p ++ t₁.drop (p + 1)
            let f₂ := t₂.take q ++ t₂.drop (q + 1)
            let x₀ := f₁.getD 0 0
            let x₁ := f₁.getD 1 0
            let x₂ := f₁.getD 2 0
            let s₁ := decide ((mask / 2 ^ i) % 2 = 1) != decide (p % 2 = 1)
            let s₂ := decide ((mask / 2 ^ j) % 2 = 1) != decide (q % 2 = 1)
            f₁.length = 3 →
              ((f₂ = [x₀, x₁, x₂] ∨ f₂ = [x₁, x₂, x₀] ∨ f₂ = [x₂, x₀, x₁]) → s₁ ≠ s₂) ∧
              ((f₂ = [x₀, x₂, x₁] ∨ f₂ = [x₂, x₁, x₀] ∨ f₂ = [x₁, x₀, x₂]) → s₁ = s₂)) := by
    have hrel : PrimrecRel (fun mask (code : TriangulationCode) =>
        ∀ i < code.2.length, ∀ j < code.2.length,
          (∃ v ∈ code.2.getD i [], v ∉ code.2.getD j []) →
          ∀ p < 4, ∀ q < 4,
            let t₁ := code.2.getD i []
            let t₂ := code.2.getD j []
            let f₁ := t₁.take p ++ t₁.drop (p + 1)
            let f₂ := t₂.take q ++ t₂.drop (q + 1)
            let x₀ := f₁.getD 0 0
            let x₁ := f₁.getD 1 0
            let x₂ := f₁.getD 2 0
            let s₁ := decide ((mask / 2 ^ i) % 2 = 1) != decide (p % 2 = 1)
            let s₂ := decide ((mask / 2 ^ j) % 2 = 1) != decide (q % 2 = 1)
            f₁.length = 3 →
              ((f₂ = [x₀, x₁, x₂] ∨ f₂ = [x₁, x₂, x₀] ∨ f₂ = [x₂, x₀, x₁]) → s₁ ≠ s₂) ∧
              ((f₂ = [x₀, x₂, x₁] ∨ f₂ = [x₂, x₁, x₀] ∨ f₂ = [x₁, x₀, x₂]) → s₁ = s₂)) :=
      hi.comp (Primrec.pair Primrec.snd Primrec.fst)
    exact (primrecRel_exists_lt hrel).comp
      (primrec_pow.comp (Primrec.const 2) (Primrec.list_length.comp Primrec.snd))
      Primrec.id
  exact hmask.computablePred

/-- `H1` (Orientability obstruction in `S^4`): every closed 3-manifold triangulation code that
embeds smoothly in `S^4` is combinatorially orientable—its tetrahedra admit a sign assignment
(`mask < 2 ^ code.2.length`) such that any two tetrahedra with different vertex sets sharing a
2-face induce opposite boundary orientations on that 2-face. -/
def H1 : Prop :=
  ∀ code : TriangulationCode, IsClosedThreeManifoldCode code → EmbedsSmoothly code →
    ∃ mask < 2 ^ code.2.length,
      ∀ i < code.2.length, ∀ j < code.2.length,
        let t₁ := code.2.getD i []
        let t₂ := code.2.getD j []
        (∃ v ∈ t₁, v ∉ t₂) →
        ∀ p < 4, ∀ q < 4,
          let f₁ := t₁.take p ++ t₁.drop (p + 1)
          let f₂ := t₂.take q ++ t₂.drop (q + 1)
          let x₀ := f₁.getD 0 0
          let x₁ := f₁.getD 1 0
          let x₂ := f₁.getD 2 0
          let s₁ := decide ((mask / 2 ^ i) % 2 = 1) != decide (p % 2 = 1)
          let s₂ := decide ((mask / 2 ^ j) % 2 = 1) != decide (q % 2 = 1)
          f₁.length = 3 →
            ((f₂ = [x₀, x₁, x₂] ∨ f₂ = [x₁, x₂, x₀] ∨ f₂ = [x₂, x₀, x₁]) → s₁ ≠ s₂) ∧
            ((f₂ = [x₀, x₂, x₁] ∨ f₂ = [x₂, x₁, x₀] ∨ f₂ = [x₁, x₀, x₂]) → s₁ = s₂)

/-- `H2` (Decidability on non-empty orientable closed 3-manifolds): there exists a computable
predicate deciding `EmbedsSmoothly` on all non-empty combinatorially orientable closed
3-manifold triangulation codes. -/
def H2 : Prop :=
  ∃ test : TriangulationCode → Prop, ComputablePred test ∧
    ∀ code : TriangulationCode, IsClosedThreeManifoldCode code → code.2 ≠ [] →
      (∃ mask < 2 ^ code.2.length,
        ∀ i < code.2.length, ∀ j < code.2.length,
          let t₁ := code.2.getD i []
          let t₂ := code.2.getD j []
          (∃ v ∈ t₁, v ∉ t₂) →
          ∀ p < 4, ∀ q < 4,
            let f₁ := t₁.take p ++ t₁.drop (p + 1)
            let f₂ := t₂.take q ++ t₂.drop (q + 1)
            let x₀ := f₁.getD 0 0
            let x₁ := f₁.getD 1 0
            let x₂ := f₁.getD 2 0
            let s₁ := decide ((mask / 2 ^ i) % 2 = 1) != decide (p % 2 = 1)
            let s₂ := decide ((mask / 2 ^ j) % 2 = 1) != decide (q % 2 = 1)
            f₁.length = 3 →
              ((f₂ = [x₀, x₁, x₂] ∨ f₂ = [x₁, x₂, x₀] ∨ f₂ = [x₂, x₀, x₁]) → s₁ ≠ s₂) ∧
              ((f₂ = [x₀, x₂, x₁] ∨ f₂ = [x₂, x₁, x₀] ∨ f₂ = [x₁, x₀, x₂]) → s₁ = s₂)) →
      (test code ↔ EmbedsSmoothly code)

theorem main : H1 → H2 → type_of% @OMA.S_opg_which_compact_boundaryless_3_manifolds_embed_smoothly_in_the_4_sphere.main := by
  intro h1 h2
  rcases h2 with ⟨test_orient, htest_comp, htest_iff⟩
  let orient : TriangulationCode → Prop := fun code =>
    ∃ mask < 2 ^ code.2.length,
      ∀ i < code.2.length, ∀ j < code.2.length,
        let t₁ := code.2.getD i []
        let t₂ := code.2.getD j []
        (∃ v ∈ t₁, v ∉ t₂) →
        ∀ p < 4, ∀ q < 4,
          let f₁ := t₁.take p ++ t₁.drop (p + 1)
          let f₂ := t₂.take q ++ t₂.drop (q + 1)
          let x₀ := f₁.getD 0 0
          let x₁ := f₁.getD 1 0
          let x₂ := f₁.getD 2 0
          let s₁ := decide ((mask / 2 ^ i) % 2 = 1) != decide (p % 2 = 1)
          let s₂ := decide ((mask / 2 ^ j) % 2 = 1) != decide (q % 2 = 1)
          f₁.length = 3 →
            ((f₂ = [x₀, x₁, x₂] ∨ f₂ = [x₁, x₂, x₀] ∨ f₂ = [x₂, x₀, x₁]) → s₁ ≠ s₂) ∧
            ((f₂ = [x₀, x₂, x₁] ∨ f₂ = [x₂, x₁, x₀] ∨ f₂ = [x₁, x₀, x₂]) → s₁ = s₂)
  have hnil_comp : ComputablePred (fun code : TriangulationCode => code.2 = []) :=
    (Primrec.eq.comp Primrec.snd (Primrec.const ([] : List (List ℕ)))).computablePred
  have horient_comp : ComputablePred orient := computablePred_orientable
  refine ⟨fun code => code.2 = [] ∨ (orient code ∧ test_orient code),
    computablePred_or hnil_comp (computablePred_and horient_comp htest_comp), ?_⟩
  intro code hclosed
  by_cases hnil : code.2 = []
  · rcases code with ⟨n, ts⟩
    simp only at hnil
    subst hnil
    exact ⟨fun _ => embedsSmoothly_nil n, fun _ => Or.inl rfl⟩
  · constructor
    · rintro (h | ⟨hor, ht⟩)
      · exact (hnil h).elim
      · exact (htest_iff code hclosed hnil hor).mp ht
    · intro hemb
      have hor : orient code := h1 code hclosed hemb
      exact Or.inr ⟨hor, (htest_iff code hclosed hnil hor).mpr hemb⟩

end OMA.R_opg_which_compact_boundaryless_3_manifolds_embed_smoothly_in_the_4_sphere_R1
