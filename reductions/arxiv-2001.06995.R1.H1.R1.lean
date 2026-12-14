import OMAReductions.R_arxiv_2001_06995_R1
import Mathlib

-- Source: reductions/arxiv-2001.06995.R1.lean
namespace OMA.R_arxiv_2001_06995_R1_H1_R1

open OMA.S_arxiv_2001_06995
open scoped Classical

section
variable {v : ℕ}

private abbrev Block (v : ℕ) := Finset (ZMod v)

private def Orbit (B C : Block v) := ∃ a, translate a B = C

private theorem shift_mem (a x : ZMod v) (B : Block v) :
    x ∈ translate a B ↔ ∃ y ∈ B, y + a = x := by
  exact Finset.mem_map (f := (Equiv.addRight a).toEmbedding) (s := B) (b := x)

private theorem shifts (a b : ZMod v) (B : Block v) :
    translate a (translate b B) = translate (b+a) B := by
  ext x
  simp only [shift_mem]
  constructor
  · rintro ⟨y, ⟨z,hz,rfl⟩, rfl⟩
    exact ⟨z,hz,(add_assoc z b a).symm⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨z+b,⟨z,hz,rfl⟩,add_assoc z b a⟩

private theorem orbit_symm {B C : Block v} (h : Orbit B C) : Orbit C B := by
  obtain ⟨a,rfl⟩ := h
  refine ⟨-a, ?_⟩
  rw [shifts, add_neg_cancel]
  ext x
  simp [shift_mem]

private theorem orbit_trans {A B C : Block v} (h : Orbit A B) (g : Orbit B C) :
    Orbit A C := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := g
  exact ⟨a+b,(shifts b a A).symm⟩

private def PartialFamily (blocks R : Finset (Block v)) : Prop :=
  R ⊆ blocks ∧
  (∀ B ∈ R, ∀ C ∈ R, Orbit B C → B = C) ∧
  (∀ B ∈ R, ∀ C ∈ R, B ≠ C → Disjoint B C) ∧
  (∀ B ∈ R, (0 : ZMod v) ∉ B) ∧
  ∀ B ∈ R, ∀ C ∈ R, ∀ x ∈ B, -x ∉ C

private def Missing (R : Finset (Block v)) (B : Block v) : Prop :=
  ∀ C ∈ R, ¬ Orbit C B

private def Larger (blocks R : Finset (Block v)) : Prop :=
  ∃ S, PartialFamily blocks S ∧ R.card < S.card

set_option maxHeartbeats 1500000 in
/-- Three choices of a new point, three possible opposite points in its own
block, and two signs for each previously used point. Work with the doubled
shift so that internal collisions are linear without a division. -/
private theorem fresh_shift [Fact v.Prime] [NeZero v] (hv : 13 ≤ v)
    (B U : Block v) (hb : B.card = 3) (small : 3*(3+2*U.card) < v) :
    ∃ a : ZMod v, Disjoint (translate a B) U ∧
      (∀ x ∈ translate a B, -x ∉ U) ∧
      ∀ x ∈ translate a B, -x ∉ translate a B := by
  let bad := fun x => B.image (fun z => -(x+z)) ∪
    (U.image (fun y => 2*(y-x)) ∪ U.image (fun y => 2*(-y-x)))
  have cost (x : ZMod v) : (bad x).card ≤ 3 + 2*U.card := by
    unfold bad
    apply (Finset.card_union_le _ _).trans
    have left : (B.image (fun z => -(x+z))).card ≤ 3 := Finset.card_image_le.trans_eq hb
    have right : (U.image (fun y => 2*(y-x)) ∪ U.image (fun y => 2*(-y-x))).card ≤
        U.card + U.card := (Finset.card_union_le _ _).trans
      (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
    omega
  have total : (B.biUnion bad).card < (Finset.univ : Block v).card := by
    have h := Finset.card_biUnion_le_card_mul B bad (3+2*U.card) (fun x _ => cost x)
    rw [hb] at h
    rw [Finset.card_univ, ZMod.card]
    exact h.trans_lt small
  obtain ⟨d,_,hd⟩ := Finset.exists_mem_notMem_of_card_lt_card total
  have two : (2 : ZMod v) ≠ 0 := by
    intro h
    have hdvd : v ∣ 2 := (ZMod.natCast_eq_zero_iff 2 v).mp (by
      simpa only [Nat.cast_two] using h)
    have := Nat.le_of_dvd (by decide : 0 < 2) hdvd
    omega
  let a := d / 2
  have eq : 2*a = d := mul_div_cancel₀ d two
  have avoid (x) (hx : x ∈ B) : 2*a ∉ bad x := by
    intro h
    exact hd (Finset.mem_biUnion.mpr ⟨x,hx,eq ▸ h⟩)
  refine ⟨a,Finset.disjoint_left.mpr ?_,?_,?_⟩
  · intro y hy hu
    obtain ⟨x,hx,rfl⟩ := (shift_mem a y B).mp hy
    exact avoid x hx (Finset.mem_union_right _ (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨x+a,hu,by ring⟩)))
  · intro y hy hu
    obtain ⟨x,hx,rfl⟩ := (shift_mem a y B).mp hy
    exact avoid x hx (Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨-(x+a),hu,by ring⟩)))
  · intro y hy hz
    obtain ⟨x,hx,rfl⟩ := (shift_mem a y B).mp hy
    obtain ⟨z,hz',he⟩ := (shift_mem a (-(x+a)) B).mp hz
    have eqz : z = -(x+a)-a := eq_sub_of_add_eq he
    exact avoid x hx (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨z,hz',by rw [eqz]; ring⟩))

set_option maxHeartbeats 1300000 in
private theorem greedy [Fact v.Prime] [NeZero v] (hv : 13 ≤ v)
    {blocks R : Finset (Block v)} (sts : IsCyclicSteinerTripleSystem blocks)
    (good : PartialFamily blocks R) (small : 18*R.card+9 < v)
    (B : Block v) (hb : B ∈ blocks) (miss : Missing R B) : Larger blocks R := by
  let U := R.biUnion id
  have hu : U.card ≤ R.card * 3 :=
    Finset.card_biUnion_le_card_mul R id 3 (fun x hx => (sts.1 x (good.1 hx)).le)
  have used {C} (hc : C ∈ R) : C ⊆ U := fun _ h => Finset.mem_biUnion.mpr ⟨C,hc,h⟩
  obtain ⟨a,apart,neg,self⟩ := fresh_shift hv B U (sts.1 B hb) (by omega)
  let A := translate a B
  have same : Orbit A B := orbit_symm ⟨a,rfl⟩
  have fresh : A ∉ R := fun h => miss A h same
  obtain ⟨sub,uniq,disj,zero,anti⟩ := good
  refine ⟨insert A R, ?_, by rw [Finset.card_insert_of_notMem fresh]; omega⟩
  refine ⟨Finset.insert_subset (sts.2.2 B hb a) sub, ?_, ?_, ?_, ?_⟩
  · intro X hx Y hy rel
    rcases Finset.mem_insert.mp hx with rfl | hX <;>
      rcases Finset.mem_insert.mp hy with rfl | hY
    · rfl
    · exact (miss Y hY (orbit_trans (orbit_symm rel) same)).elim
    · exact (miss X hX (orbit_trans rel same)).elim
    · exact uniq X hX Y hY rel
  · intro X hx Y hy ne
    rcases Finset.mem_insert.mp hx with rfl | hX <;>
      rcases Finset.mem_insert.mp hy with rfl | hY
    · exact (ne rfl).elim
    · exact Disjoint.mono_right (used hY) apart
    · exact (Disjoint.mono_right (used hX) apart).symm
    · exact disj X hX Y hY ne
  · intro X hx
    rcases Finset.mem_insert.mp hx with rfl | hX
    · intro h
      exact self 0 h (by simpa using h)
    · exact zero X hX
  · intro X hx Y hy x h
    rcases Finset.mem_insert.mp hx with rfl | hX <;>
      rcases Finset.mem_insert.mp hy with rfl | hY
    · exact self x h
    · exact fun h' => neg x h (used hY h')
    · exact fun h' => neg (-x) h' (by simpa using used hX h)
    · exact anti X hX Y hY x h

end

/-- The final uncovered translation orbit. Repacking prior choices is allowed. -/
def H1 : Prop :=
  ∀ v : ℕ, 13 ≤ v → v % 6 = 1 → v.Prime →
    ∀ blocks R : Finset (Block v), IsCyclicSteinerTripleSystem blocks →
    PartialFamily blocks R → v ≤ 18*R.card+9 →
    ∀ B ∈ blocks, Missing R B → (∀ C ∈ blocks, Missing R C → Orbit B C) →
    Larger blocks R

/-- At least two different translation orbits still need representatives. -/
def H2 : Prop :=
  ∀ v : ℕ, 13 ≤ v → v % 6 = 1 → v.Prime →
    ∀ blocks R : Finset (Block v), IsCyclicSteinerTripleSystem blocks →
    PartialFamily blocks R → v ≤ 18*R.card+9 →
    ∀ B ∈ blocks, ∀ C ∈ blocks, Missing R B → Missing R C → ¬ Orbit B C →
    Larger blocks R

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_arxiv_2001_06995_R1.H1 := by
  intro last many v hv mod6 prime blocks sts
  let : Fact v.Prime := ⟨prime⟩
  let : NeZero v := ⟨prime.ne_zero⟩
  let pool := blocks.powerset.filter (PartialFamily blocks)
  have empty : (∅ : Finset (Block v)) ∈ pool := by
    simp [pool, PartialFamily]
  obtain ⟨R,hr,best⟩ := Finset.exists_max_image pool Finset.card ⟨_,empty⟩
  have valid : PartialFamily blocks R := (Finset.mem_filter.mp hr).2
  have stop : ¬ Larger blocks R := by
    rintro ⟨S,hs,lt⟩
    exact (not_lt_of_ge (best S (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr hs.1,hs⟩))) lt
  have covered (B) (hb : B ∈ blocks) : ∃ C ∈ R, Orbit C B := by
    by_contra! missing
    apply stop
    by_cases small : 18*R.card+9 < v
    · exact greedy hv sts valid small B hb missing
    have big := le_of_not_gt small
    by_cases one : ∀ C ∈ blocks, Missing R C → Orbit B C
    · exact last v hv mod6 prime blocks R sts valid big B hb missing one
    push Not at one
    obtain ⟨C,hc,miss,ne⟩ := one
    exact many v hv mod6 prime blocks R sts valid big B hb C hc missing miss ne
  obtain ⟨sub,uniq,disj,zero,anti⟩ := valid
  refine ⟨R,sub,?_,disj,zero,anti⟩
  intro B hb
  obtain ⟨C,hc,rel⟩ := covered B hb
  refine ⟨C,⟨hc,rel⟩,?_⟩
  rintro D ⟨hd,hdB⟩
  exact uniq D hd C hc (orbit_trans hdB (orbit_symm rel))

end OMA.R_arxiv_2001_06995_R1_H1_R1
