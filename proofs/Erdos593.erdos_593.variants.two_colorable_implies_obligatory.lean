import FormalConjectures.ErdosProblems.«593»

/-! # Erdos Problem 593: two-colorable does not imply obligatory. Original formalization: @mattdorman. This shortening simplifies the triangle helper lemmas. -/

namespace OMAErdos593

open Cardinal Set

abbrev I : Type := (Order.succ ℵ₀).ord.ToType
abbrev H : Type := Σ a : I, ({b : I // b < a} → ℕ)
abbrev X : Type := Set H

def tri (x y z : X) : Set (Sym2 X) := {s(x, y), s(y, z), s(x, z)}

lemma tri_encard {x y z : X} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    (tri x y z).encard = 3 := by
  rw [tri, Set.encard_insert_of_notMem (by simp [hxy, hyz, hxz]),
    Set.encard_insert_of_notMem (by simp [hxy, hyz, ne_comm]), Set.encard_singleton]
  norm_num

lemma mem_tri_iff {x y z : X} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) (p : Sym2 X) :
    p ∈ tri x y z ↔ ¬ p.IsDiag ∧ ∀ w ∈ p, w ∈ ({x, y, z} : Set X) := by
  induction p using Sym2.ind with
  | _ a b =>
    simp only [tri, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff,
      Sym2.mk_isDiag_iff, Sym2.mem_iff, forall_eq_or_imp, forall_eq]
    grind

lemma two_mem {x y z : X} {u v : Sym2 X} (hu : u ∈ tri x y z) (hv : v ∈ tri x y z)
    (huv : u ≠ v) (w : X) : w ∈ ({x, y, z} : Set X) ↔ w ∈ u ∨ w ∈ v := by
  simp only [tri, Set.mem_insert_iff, Set.mem_singleton_iff] at *
  grind

def HG : UniformHypergraph (Sym2 X) 3 where
  vertexSet := Set.univ
  edgeSet := {E | ∃ x y z : X, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ E = tri x y z}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ => Set.subset_univ _
  vertexSet_eq_univ := rfl
  uniform := by rintro _ ⟨x, y, z, hxy, hyz, hxz, rfl⟩; exact tri_encard hxy hyz hxz

lemma hg_linear {E₁ E₂ : Set (Sym2 X)} (h₁ : E₁ ∈ HG.edgeSet) (h₂ : E₂ ∈ HG.edgeSet)
    {u v : Sym2 X} (hu₁ : u ∈ E₁) (hv₁ : v ∈ E₁) (hu₂ : u ∈ E₂) (hv₂ : v ∈ E₂) (huv : u ≠ v) :
    E₁ = E₂ := by
  rcases h₁ with ⟨x₁, y₁, z₁, hxy₁, hyz₁, hxz₁, rfl⟩
  rcases h₂ with ⟨x₂, y₂, z₂, hxy₂, hyz₂, hxz₂, rfl⟩
  have hsup : ({x₁, y₁, z₁} : Set X) = {x₂, y₂, z₂} := by
    ext w; rw [two_mem hu₁ hv₁ huv, two_mem hu₂ hv₂ huv]
  ext p; rw [mem_tri_iff hxy₁ hyz₁ hxz₁, mem_tri_iff hxy₂ hyz₂ hxz₂, hsup]

lemma not_cp : ¬ Erdos593.commonPair.Appears HG := by
  rintro ⟨φ, hinj, hsub⟩
  let A₁ : Finset (Fin 4) := {0, 1, 2}
  let A₂ : Finset (Fin 4) := {0, 1, 3}
  have m₁ : (A₁ : Set (Fin 4)) ∈ Erdos593.commonPair.edgeSet := by
    change (A₁ : Set (Fin 4)) ∈ (UniformHypergraph.ofFinset _ _).edgeSet
    rw [UniformHypergraph.mem_edgeSet_ofFinset]; decide
  have m₂ : (A₂ : Set (Fin 4)) ∈ Erdos593.commonPair.edgeSet := by
    change (A₂ : Set (Fin 4)) ∈ (UniformHypergraph.ofFinset _ _).edgeSet
    rw [UniformHypergraph.mem_edgeSet_ofFinset]; decide
  have heq := hg_linear (hsub (Hypergraph.image_mem_edgeSet_image m₁))
    (hsub (Hypergraph.image_mem_edgeSet_image m₂))
    ⟨0, by decide, rfl⟩ ⟨1, by decide, rfl⟩ ⟨0, by decide, rfl⟩ ⟨1, by decide, rfl⟩
    (fun h => absurd (hinj h) (by decide))
  have hw : φ 2 ∈ φ '' (A₁ : Set (Fin 4)) := ⟨2, by decide, rfl⟩
  rw [heq] at hw; rcases hw with ⟨i, hi, hφ⟩
  cases hinj hφ; revert hi; change (2 : Fin 4) ∈ A₂ → False; decide

open Classical in
noncomputable def stepN (col : Sym2 X → ℕ) (a : I)
    (rec : ∀ b : I, b < a → ({d : I // d < b} → ℕ) → X) (s : {b : I // b < a} → ℕ) : X :=
  if h : ∃ x : X, ∀ (b : I) (hb : b < a),
      x ≠ rec b hb (fun ⟨d, hd⟩ => s ⟨d, hd.trans hb⟩) ∧
      col s(rec b hb (fun ⟨d, hd⟩ => s ⟨d, hd.trans hb⟩), x) = s ⟨b, hb⟩
  then Classical.choose h else ∅

noncomputable def node (col : Sym2 X → ℕ) : (a : I) → ({b : I // b < a} → ℕ) → X :=
  WellFounded.fix (wellFounded_lt (α := I)) (stepN col)

lemma mono_tri (col : Sym2 X → ℕ) :
    ∃ x y w : X, x ≠ y ∧ y ≠ w ∧ x ≠ w ∧ col s(x, y) = col s(y, w) ∧ col s(x, y) = col s(x, w) := by
  classical
  let z : X := {p : H | p ∉ node col p.1 p.2}
  have hz : ∀ a s, node col a s ≠ z := fun a s he => by
    let p : H := ⟨a, s⟩
    exact iff_not_self (show p ∈ z ↔ p ∉ z by change p ∉ node col a s ↔ p ∉ z; rw [he])
  let sz : I → ℕ := WellFounded.fix (wellFounded_lt (α := I)) fun a rec =>
    col s(node col a (fun b => rec b.1 b.2), z)
  have hsz : ∀ a, sz a = col s(node col a (fun b => sz b.1), z) :=
    WellFounded.fix_eq (wellFounded_lt (α := I)) _
  let y : I → X := fun a => node col a (fun b => sz b.1)
  have hy : ∀ {b a : I}, b < a → y a ≠ y b ∧ col s(y b, y a) = sz b := by
    intro b a hba
    have hex : ∃ x : X, ∀ (b : I) (hb : b < a), x ≠ y b ∧ col s(y b, x) = sz b :=
      ⟨z, fun b _ => ⟨(hz b _).symm, (hsz b).symm⟩⟩
    have heq : y a = Classical.choose hex := by
      dsimp only [y, node]
      rw [congrFun (WellFounded.fix_eq (wellFounded_lt (α := I)) (stepN col) a) _]
      dsimp only [stepN]; exact dif_pos hex
    simpa [heq] using Classical.choose_spec hex b hba
  have h3 : ∃ a₀ a₁ a₂ : I, a₀ < a₁ ∧ a₁ < a₂ ∧ sz a₀ = sz a₁ := by
    by_contra hno
    let g : I → ℕ × Bool := fun a => (sz a, decide (∃ b < a, sz b = sz a))
    have hinj : Function.Injective g := fun a₁ a₂ hg => by
      have hs : sz a₁ = sz a₂ := congrArg Prod.fst hg
      have hd := congrArg Prod.snd hg
      rcases lt_trichotomy a₁ a₂ with h | rfl | h
      · obtain ⟨a₀, ha₀, hs₀⟩ := of_decide_eq_true (hd.trans (decide_eq_true ⟨a₁, h, hs⟩))
        exact (hno ⟨a₀, a₁, a₂, ha₀, h, hs₀⟩).elim
      · rfl
      · obtain ⟨a₀, ha₀, hs₀⟩ := of_decide_eq_true (hd.symm.trans (decide_eq_true ⟨a₂, h, hs.symm⟩))
        exact (hno ⟨a₀, a₂, a₁, ha₀, h, hs₀⟩).elim
    have hc : #I ≤ ℵ₀ := @Cardinal.mk_le_aleph0 I (Function.Injective.countable hinj)
    simp [I] at hc
  obtain ⟨a₀, a₁, a₂, h01, h12, hs01⟩ := h3
  obtain ⟨n01, c01⟩ := hy h01; obtain ⟨n12, c12⟩ := hy h12; obtain ⟨n02, c02⟩ := hy (h01.trans h12)
  exact ⟨y a₀, y a₁, y a₂, n01.symm, n12.symm, n02.symm, by rw [c01, c12, hs01], by rw [c01, c02]⟩

lemma chrom_gt : ℵ₀ < HG.chromaticCardinal := by
  classical
  by_contra! hle
  let S : Set Cardinal.{0} := {κ | ∃ C : Type, #C = κ ∧ ∃ f : Sym2 X → C, HG.IsProperColoring f}
  obtain ⟨C, hC, f, hf⟩ := csInf_mem (s := S)
    ⟨_, Sym2 X, rfl, id, HG.isProperColoring_of_injective (by decide) Function.injective_id⟩
  have : Countable C := Cardinal.mk_le_aleph0_iff.mp (hC.trans_le hle)
  obtain ⟨emb, hemb⟩ := Countable.exists_injective_nat C
  obtain ⟨x, y, z, hxy, hyz, hxz, hc1, hc2⟩ := mono_tri (emb ∘ f)
  obtain ⟨u, hu, v, hv, huv⟩ := hf (tri x y z) ⟨x, y, z, hxy, hyz, hxz, rfl⟩
  have heq : ∀ p ∈ tri x y z, emb (f p) = emb (f s(x, y)) := by
    intro p hp
    rcases hp with rfl | rfl | rfl
    · rfl
    · exact hc1.symm
    · exact hc2.symm
  exact huv (hemb ((heq u hu).trans (heq v hv).symm))

end OMAErdos593

theorem OMA.solution : type_of% @Erdos593.erdos_593.variants.two_colorable_implies_obligatory :=
  fun h => OMAErdos593.not_cp
    (h (Fin 4) Erdos593.commonPair Erdos593.erdos_593.variants.commonPair_isTwoColorable
      _ OMAErdos593.HG OMAErdos593.chrom_gt)
