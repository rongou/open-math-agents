import OMAReductions.R_arxiv_2203_16658_R2

-- Reduction arxiv-2203.16658.R2.H2.R1 of step arxiv-2203.16658.R2.H2
-- Credit: @TheBeems

/-!
The obstruction is an integral lattice of intervals. A collision of prefixes
with indices i < j records the incidence vector of the intervening block.
Exclude the whole list, since equality of the initial and final sums is allowed.

Inspired by Zexin Lin, Strong sequencings in finite abelian groups, §9,
Lemmas 9.1 and 9.3 (https://aixiv.online/pdf/2611.03107). We keep all
relations over the integers. In a group with torsion, membership in the
rational span would not justify an equality of group elements.
-/

namespace OMA.R_arxiv_2203_16658_R2_H2_R1

open OMA.S_arxiv_2203_16658

/-- Full-rank interval obstruction. For fixed n the possible rows are drawn
from a finite set of 0/1 vectors. If a family hits every permutation and its
integral span identifies neither a label with zero nor two different labels,
there must be a nonzero integer height annihilating the family. -/
def H1 : Prop :=
  ∀ (n : ℕ), 5 ≤ n → ∀ B : Set (Fin n → ℤ),
    (∀ v ∈ B, ∃ l : List (Fin n), l.Nodup ∧ (∀ a, a ∈ l) ∧
      ∃ i j : ℕ, i < j ∧ j ≤ l.length ∧ ¬ (i = 0 ∧ j = l.length) ∧
        ((l.take j).map (fun a => Pi.single a (1 : ℤ))).sum -
          ((l.take i).map (fun a => Pi.single a (1 : ℤ))).sum = v) →
    (∀ l : List (Fin n), l.Nodup → (∀ a, a ∈ l) →
      ∃ i j : ℕ, i < j ∧ j ≤ l.length ∧ ¬ (i = 0 ∧ j = l.length) ∧
        ((l.take j).map (fun a => Pi.single a (1 : ℤ))).sum -
          ((l.take i).map (fun a => Pi.single a (1 : ℤ))).sum ∈ B) →
    ¬ ((∃ i : Fin n, Pi.single i (1 : ℤ) ∈ AddSubgroup.closure B) ∨
      ∃ i j : Fin n, i ≠ j ∧
        Pi.single i (1 : ℤ) - Pi.single j (1 : ℤ) ∈ AddSubgroup.closure B) →
    ∃ w : (Fin n → ℤ) →+ ℤ, (∀ v ∈ B, w v = 0) ∧
      ∃ i : Fin n, w (Pi.single i (1 : ℤ)) ≠ 0

/-- Height extension in labelled form. At least one height is nonzero.
The zero slice is already sequenceable when it has size at least five.
Smaller zero slices are included in this obligation (the separate small-set
result is the first step of the parent reduction). Only simultaneous
collisions of the two coordinates have to be avoided. -/
def H2 : Prop :=
  ∀ (n : ℕ), 5 ≤ n → ∀ (G : Type) [AddCommGroup G]
    (g : Fin n → G) (z : Fin n → ℤ), Function.Injective g →
    (∀ a, g a ≠ 0) → (∃ a, z a ≠ 0) →
    (∀ T : Finset G, (∀ x, x ∈ T ↔ ∃ a, g a = x ∧ z a = 0) →
      5 ≤ T.card → Sequenceable T) →
    ∃ l : List (Fin n), l.Nodup ∧ (∀ a, a ∈ l) ∧
      ∀ i j : ℕ, i < j → j ≤ l.length →
        ((l.map g).take i).sum = ((l.map g).take j).sum →
        ((l.map z).take i).sum = ((l.map z).take j).sum →
        i = 0 ∧ j = l.length

/-- Evaluate an integer vector as the corresponding linear combination of the labels. -/
lemma makeEval {n : ℕ} {G : Type} [AddCommGroup G] (g : Fin n → G) :
    ∃ f : (Fin n → ℤ) →+ G, ∀ i, f (Pi.single i (1 : ℤ)) = g i := by
  let f : (Fin n → ℤ) →+ G :=
    { toFun := fun x => ∑ i, x i • g i
      map_zero' := by
        change (∑ i : Fin n, (0 : ℤ) • g i) = 0
        simp
      map_add' := by
        intro x y
        change (∑ i, (x i + y i) • g i) = (∑ i, x i • g i) + ∑ i, y i • g i
        simp only [add_zsmul, Finset.sum_add_distrib] }
  refine ⟨f, fun i => ?_⟩
  change (∑ j, (Pi.single i (1 : ℤ) : Fin n → ℤ) j • g j) = g i
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [Pi.single_eq_same, one_zsmul]
  · intro j _ hji
    rw [Pi.single_eq_of_ne hji, zero_zsmul]

/-- Evaluation commutes with the prefix sum of the basis vectors. -/
lemma evalTake {n : ℕ} {G : Type} [AddCommGroup G] (g : Fin n → G)
    (f : (Fin n → ℤ) →+ G) (hf : ∀ i, f (Pi.single i (1 : ℤ)) = g i)
    (l : List (Fin n)) (i : ℕ) :
    f (((l.take i).map (fun a => Pi.single a (1 : ℤ))).sum) = ((l.map g).take i).sum := by
  rw [← List.map_take, map_list_sum, List.map_map]
  simp only [Function.comp_def, hf]

/-- The subgroup of relations vanishing under evaluation cannot identify two labels or a
label with zero. -/
lemma noCollapse {n : ℕ} {G : Type} [AddCommGroup G] (g : Fin n → G)
    (f : (Fin n → ℤ) →+ G) (hf : ∀ i, f (Pi.single i (1 : ℤ)) = g i)
    (hinj : Function.Injective g) (hne : ∀ i, g i ≠ 0) (B : Set (Fin n → ℤ))
    (hB : ∀ v ∈ B, f v = 0) :
    ¬ ((∃ i : Fin n, Pi.single i (1 : ℤ) ∈ AddSubgroup.closure B) ∨
      ∃ i j : Fin n, i ≠ j ∧ Pi.single i (1 : ℤ) - Pi.single j (1 : ℤ) ∈
        AddSubgroup.closure B) := by
  have hker : AddSubgroup.closure B ≤ f.ker :=
    (AddSubgroup.closure_le f.ker).2 fun v hv => AddMonoidHom.mem_ker.2 (hB v hv)
  rintro (⟨i, hi⟩ | ⟨i, j, hij, hab⟩)
  · exact hne i ((hf i).symm.trans (AddMonoidHom.mem_ker.1 (hker hi)))
  · have h := AddMonoidHom.mem_ker.1 (hker hab)
    rw [map_sub, hf i, hf j] at h
    exact hij (hinj (sub_eq_zero.mp h))

theorem main : H1 → H2 → OMA.R_arxiv_2203_16658_R2.H2 := by
  classical
  intro hlat hext G _ S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro hzero hcard
    let n := Fintype.card ↥S
    have hn : 5 ≤ n := by simpa [n] using hcard
    let e : Fin n ≃ ↥S := (Fintype.equivFin ↥S).symm
    let g : Fin n → G := fun a => (e a).val
    have hinj : Function.Injective g := fun _ _ h => e.injective (Subtype.ext h)
    have hne : ∀ a, g a ≠ 0 := by
      intro a ha
      exact hzero (ha ▸ (show g a ∈ S from (e a).property))
    have hmem (l : List (Fin n)) (hl : ∀ a, a ∈ l) (x : G) :
        x ∈ l.map g ↔ x ∈ S := by
      rw [List.mem_map]
      constructor
      · rintro ⟨a, _, rfl⟩
        exact (e a).property
      · intro hx
        obtain ⟨a, ha⟩ := e.surjective ⟨x, hx⟩
        exact ⟨a, hl a, congrArg Subtype.val ha⟩
    obtain ⟨f, hf⟩ := makeEval g
    let row (l : List (Fin n)) (i j : ℕ) : Fin n → ℤ :=
      ((l.take j).map (fun a => Pi.single a (1 : ℤ))).sum -
        ((l.take i).map (fun a => Pi.single a (1 : ℤ))).sum
    let B : Set (Fin n → ℤ) := {v | f v = 0 ∧
      ∃ l : List (Fin n), l.Nodup ∧ (∀ a, a ∈ l) ∧
        ∃ i j : ℕ, i < j ∧ j ≤ l.length ∧ ¬ (i = 0 ∧ j = l.length) ∧ row l i j = v}
    have record (l : List (Fin n)) (hd : l.Nodup) (hl : ∀ a, a ∈ l)
        (i j : ℕ) (hij : i < j) (hj : j ≤ l.length) (hp : ¬ (i = 0 ∧ j = l.length))
        (hc : ((l.map g).take i).sum = ((l.map g).take j).sum) : row l i j ∈ B := by
      refine ⟨?_, l, hd, hl, i, j, hij, hj, hp, rfl⟩
      unfold row
      rw [map_sub, evalTake g f hf, evalTake g f hf]
      exact sub_eq_zero.mpr hc.symm
    by_contra hbad
    have hit (l : List (Fin n)) (hd : l.Nodup) (hl : ∀ a, a ∈ l) :
        ∃ i j : ℕ, i < j ∧ j ≤ l.length ∧ ¬ (i = 0 ∧ j = l.length) ∧
          row l i j ∈ B := by
      by_contra hmiss
      apply hbad
      refine ⟨l.map g, hd.map hinj, hmem l hl, ?_⟩
      intro i j hij hj hc
      rw [List.length_map] at hj ⊢
      by_contra hp
      exact hmiss ⟨i, j, hij, hj, hp, record l hd hl i j hij hj hp hc⟩
    obtain ⟨w, hw, a, ha⟩ := hlat n hn B (fun _ hv => hv.2) hit
      (noCollapse g f hf hinj hne B (fun _ hv => hv.1))
    let z : Fin n → ℤ := fun b => w (Pi.single b (1 : ℤ))
    have hz : ∀ b, w (Pi.single b (1 : ℤ)) = z b := fun _ => rfl
    have small (T : Finset G) (hT : ∀ x, x ∈ T ↔ ∃ b, g b = x ∧ z b = 0)
        (ht : 5 ≤ T.card) : Sequenceable T := by
      have hsub : T ⊆ S := by
        intro x hx
        obtain ⟨b, rfl, _⟩ := (hT x).mp hx
        exact (e b).property
      have hlt : T ⊂ S := by
        refine ⟨hsub, ?_⟩
        intro hrev
        obtain ⟨b, hb, hb0⟩ := (hT (g a)).mp (hrev (show g a ∈ S from (e a).property))
        have hba := hinj hb
        subst b
        exact ha hb0
      exact ih T hlt (fun h => hzero (hsub h)) ht
    obtain ⟨l, hd, hl, good⟩ := hext n hn G g z hinj hne ⟨a, ha⟩ small
    obtain ⟨i, j, hij, hj, hp, hb⟩ := hit l hd hl
    have hg : f (row l i j) = 0 := hb.1
    have hh := hw _ hb
    unfold row at hg hh
    rw [map_sub, evalTake g f hf, evalTake g f hf] at hg
    rw [map_sub, evalTake z w hz, evalTake z w hz] at hh
    exact hp (good i j hij hj (sub_eq_zero.mp hg).symm (sub_eq_zero.mp hh).symm)

end OMA.R_arxiv_2203_16658_R2_H2_R1
