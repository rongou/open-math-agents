import OMAStatements.S_mo_263889

/-!
Credit: @bigdegenenergy

The four-point residues exclude odd finite degrees without using flag transitivity.
The even-degree classification is stated at the level of incidence designs;
relabeling then conjugates the full groups. For the infinite branch, each new
point set is taken larger than the preceding *group*, so point transitivity
suffices to distinguish the groups without an upper bound on their orders.
-/

namespace OMA.R_mo_263889_R1

open OMA.S_mo_263889 (aut IsDesign mathieu12)
open scoped Pointwise BigOperators

/-- Four-point residue obstruction for a finite Steiner system, with no symmetry assumption. -/
def H1 : Prop :=
  ∀ (X : Type) (B : Set (Set X)), Finite X →
    6 < (Set.univ : Set X).encard →
    (∀ b ∈ B, b.encard = 6) →
    (∀ s : Set X, s.encard = 5 → ∃! b, b ∈ B ∧ s ⊆ b) →
    Even (Nat.card X)

/-- Classification up to incidence isomorphism on even finite point sets. -/
def H2 : Prop :=
  ∀ (X Y : Type) (B : Set (Set X)) (C : Set (Set Y)),
    Finite X → Finite Y → Even (Nat.card X) → Even (Nat.card Y) →
    IsDesign B → IsDesign C → ∃ e : X ≃ Y, (fun b : Set X => e '' b) '' B = C

/-- Realization of the small Witt design as the orbit of a specified hexad,
with equality of the full permutation group and the generated subgroup. -/
def H3 : Prop :=
  let hexad : Set (Fin 12) := {0, 1, 2, 3, 4, 8}
  let B : Set (Set (Fin 12)) := {b | ∃ σ : ↥mathieu12,
    (σ : Equiv.Perm (Fin 12)) '' hexad = b}
  IsDesign B ∧ aut B = mathieu12

/-- The unbounded point-set existence input for flag-transitive designs. -/
def H4 : Prop :=
  ∀ c : Cardinal.{0}, ∃ (X : Type) (B : Set (Set X)), IsDesign B ∧ c < Cardinal.mk X

/-- Blocks containing four prescribed points partition the other points into pairs. -/
theorem parity_obstruction : H1 := by
  classical
  intro X B hfin hsize hblocks huniq
  let : Finite X := hfin
  obtain ⟨q, _, hq⟩ := Set.exists_subset_encard_eq
    (s := (Set.univ : Set X)) (k := 4) (le_trans (by norm_num) hsize.le)
  have hqN : q.ncard = 4 := by
    simpa [Set.ncard_def] using congrArg ENat.toNat hq
  let T : Set (Set X) := {b | b ∈ B ∧ q ⊆ b}
  let r : T → Set X := fun b => b.val \ q
  have hins {x : X} (hx : x ∉ q) : (insert x q).encard = 5 := by
    rw [Set.encard_insert_of_notMem hx, hq]
    norm_num
  have hcover : (⋃ b : T, r b) = (Set.univ : Set X) \ q := by
    ext x
    constructor
    · intro hx
      obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hx
      exact ⟨Set.mem_univ _, hb.2⟩
    · intro hx
      obtain ⟨b, hb, _⟩ := huniq (insert x q) (hins hx.2)
      let t : T := ⟨b, hb.1, (Set.subset_insert x q).trans hb.2⟩
      exact Set.mem_iUnion.mpr ⟨t, hb.2 (Set.mem_insert x q), hx.2⟩
  have hdisj : Pairwise (fun b c : T => Disjoint (r b) (r c)) := by
    intro b c hne
    refine Set.disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨d, _, hd⟩ := huniq (insert x q) (hins hx.2)
    have hb : b.val = d := hd b.val ⟨b.property.1,
      Set.insert_subset_iff.mpr ⟨hx.1, b.property.2⟩⟩
    have hc : c.val = d := hd c.val ⟨c.property.1,
      Set.insert_subset_iff.mpr ⟨hy.1, c.property.2⟩⟩
    exact hne (Subtype.ext (hb.trans hc.symm))
  have hpairs (b : T) : (r b).ncard = 2 := by
    have hb : b.val.ncard = 6 := by
      simpa [Set.ncard_def] using congrArg ENat.toNat (hblocks b.val b.property.1)
    have h := Set.ncard_sdiff_add_ncard_of_subset b.property.2 (Set.toFinite b.val)
    change (r b).ncard + q.ncard = b.val.ncard at h
    omega
  let := Fintype.ofFinite T
  have hrest : ((Set.univ : Set X) \ q).ncard = Fintype.card T * 2 := by
    rw [← hcover, Set.ncard_iUnion_of_finite (fun b => Set.toFinite (r b)) hdisj,
      finsum_eq_sum_of_fintype]
    simp [hpairs]
  have h := Set.ncard_sdiff_add_ncard_of_subset (Set.subset_univ q)
    (Set.toFinite (Set.univ : Set X))
  rw [Set.ncard_univ, hrest, hqN] at h
  exact ⟨Fintype.card T + 2, by omega⟩

private theorem evaluation_surjective {X : Type} {B : Set (Set X)}
    (hB : IsDesign B) (x : X) :
    Function.Surjective (fun σ : ↥(aut B) => (σ : Equiv.Perm X) x) := by
  have hpoint (y : X) : ∃ b ∈ B, y ∈ b := by
    obtain ⟨s, hys, _, hs⟩ := Set.exists_superset_subset_encard_eq
      (s := ({y} : Set X)) (t := Set.univ) (k := 5) (Set.subset_univ _)
      (by simp) (le_trans (by norm_num) hB.1.le)
    obtain ⟨b, hb, _⟩ := hB.2.2.1 s hs
    exact ⟨b, hb.1, hb.2 (hys (Set.mem_singleton y))⟩
  intro y
  obtain ⟨b, hb, hx⟩ := hpoint x
  obtain ⟨c, hc, hy⟩ := hpoint y
  obtain ⟨σ, hσ, hxy, _⟩ := hB.2.2.2 b hb x hx c hc y hy
  exact ⟨⟨σ, hσ⟩, hxy⟩

private theorem points_nonempty {X : Type} {B : Set (Set X)} (hB : IsDesign B) :
    Nonempty X := by
  by_contra h
  let : IsEmpty X := not_nonempty_iff.mp h
  have he : (Set.univ : Set X) = ∅ := by
    ext x
    exact isEmptyElim x
  have hs := hB.1
  rw [he, Set.encard_empty] at hs
  exact (not_lt_of_ge (zero_le : (0 : ℕ∞) ≤ 6)) hs

private theorem point_card_le {X : Type} {B : Set (Set X)} (hB : IsDesign B) :
    Cardinal.mk X ≤ Cardinal.mk ↥(aut B) := by
  obtain ⟨x⟩ := points_nonempty hB
  exact Cardinal.mk_le_of_surjective (evaluation_surjective hB x)

private theorem relabel_aut {X Y : Type} {B : Set (Set X)} {C : Set (Set Y)}
    (e : X ≃ Y) (he : (fun b : Set X => e '' b) '' B = C) :
    Nonempty (↥(aut B) ≃* ↥(aut C)) := by
  let f : Set X → Set Y := fun b => e '' b
  have hf : Function.Injective f := Set.image_injective.mpr e.injective
  have he' : f '' B = C := he
  have hstab (σ : Equiv.Perm X) : σ ∈ aut B ↔ e.permCongrHom σ ∈ aut C := by
    have hcomm : (fun b : Set X => (e.permCongrHom σ) '' f b) =
        (fun b : Set X => f (σ '' b)) := by
      funext b
      change (e.permCongrHom σ) '' (e '' b) = e '' (σ '' b)
      rw [Set.image_image, Set.image_image]
      congr 1
      funext x
      simp [Equiv.permCongrHom_coe, Equiv.permCongr_apply]
    have himage : (fun b : Set Y => (e.permCongrHom σ) '' b) '' (f '' B) =
        f '' ((fun b : Set X => σ '' b) '' B) := by
      rw [Set.image_image, Set.image_image, hcomm]
    change ((fun b : Set X => σ '' b) '' B = B) ↔
      ((fun b : Set Y => (e.permCongrHom σ) '' b) '' C = C)
    rw [← he', himage]
    exact ⟨congrArg (Set.image f), fun h => (Set.image_injective.mpr hf) h⟩
  have hm : (aut B).map (e.permCongrHom : Equiv.Perm X →* Equiv.Perm Y) = aut C := by
    ext τ
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      exact (hstab σ).mp hσ
    · intro hτ
      obtain ⟨σ, rfl⟩ := e.permCongrHom.surjective τ
      exact ⟨σ, (hstab σ).mpr hτ, rfl⟩
  exact ⟨(e.permCongrHom.subgroupMap (aut B)).trans (MulEquiv.subgroupCongr hm)⟩

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_263889.main := by
  classical
  intro h1 h2 h3 h4
  let W : Set (Set (Fin 12)) := {b | ∃ σ : ↥mathieu12,
    (σ : Equiv.Perm (Fin 12)) '' ({0, 1, 2, 3, 4, 8} : Set (Fin 12)) = b}
  have hW : IsDesign W ∧ aut W = mathieu12 := h3
  have hMW : ↥(aut W) ≃* ↥mathieu12 := MulEquiv.subgroupCongr hW.2
  refine ⟨⟨W, hW.1, ⟨hMW⟩⟩, ?_, ?_⟩
  · intro X B hB hfinite
    let : Finite ↥(aut B) := hfinite
    obtain ⟨x⟩ := points_nonempty hB
    have hfX : Finite X := Finite.of_surjective _ (evaluation_surjective hB x)
    have hEvenX := h1 X B hfX hB.1 hB.2.1 hB.2.2.1
    have hEvenW := h1 (Fin 12) W inferInstance hW.1.1 hW.1.2.1 hW.1.2.2.1
    obtain ⟨e, he⟩ := h2 X (Fin 12) B W hfX inferInstance hEvenX hEvenW hB hW.1
    obtain ⟨g⟩ := relabel_aut e he
    exact ⟨g.trans hMW⟩
  · let D := Σ X : Type, Set (Set X)
    have hD (c : Cardinal.{0}) : ∃ d : D, IsDesign d.2 ∧ c < Cardinal.mk d.1 := by
      obtain ⟨X, B, hB, hX⟩ := h4 c
      exact ⟨⟨X, B⟩, hB, hX⟩
    choose pick hdesign hbound using hD
    let seq : ℕ → D := Nat.rec (pick (Cardinal.mk ℕ))
      (fun _ d => pick (Cardinal.mk ↥(aut d.2)))
    let c : ℕ → Cardinal.{0} := fun i => Cardinal.mk ↥(aut (seq i).2)
    have hsucc (i : ℕ) : c i < c (i + 1) :=
      (hbound (c i)).trans_le (point_card_le (hdesign (c i)))
    have hmono : StrictMono c := strictMono_nat_of_lt_succ hsucc
    have hzero : Cardinal.aleph0 ≤ c 0 :=
      (Cardinal.aleph0_le_mk ℕ).trans ((hbound (Cardinal.mk ℕ)).le.trans
        (point_card_le (hdesign (Cardinal.mk ℕ))))
    have hseq (i : ℕ) : IsDesign (seq i).2 := by
      cases i with
      | zero => exact hdesign _
      | succ i => exact hdesign _
    refine ⟨fun i => (seq i).1, fun i => (seq i).2, ?_, ?_⟩
    · intro i
      exact ⟨hseq i, Cardinal.aleph0_le_mk_iff.mp
        (hzero.trans (hmono.monotone (Nat.zero_le i)))⟩
    · intro i j hij h
      obtain ⟨g⟩ := h
      exact hij (hmono.injective (Cardinal.mk_congr g.toEquiv))

end OMA.R_mo_263889_R1
