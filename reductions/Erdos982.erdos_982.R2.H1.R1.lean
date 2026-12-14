import OMAReductions.R_Erdos982_erdos_982_R2

/-!
Localize the pair count at the first deleted vertex x. Only maximizers
seeing x at a repeated distance are active. Their possible partners must
also be repeated neighbors, excluding x and its mate on a double shell.
A cover requires at least two active maximizers at every x, since none
can witness its own deletion. For exactly two the forbidden sets must
be disjoint away from x.
-/

namespace OMA.R_Erdos982_erdos_982_R2_H1_R1
open EuclideanGeometry Finset
open scoped Classical

def H1 : Prop := ∀ n k : ℕ, n = 2 * k + 2 → 1 ≤ k → ∀ p : Fin n → ℝ²,
    Function.Injective p → IsCcwConvexPolygon p →
    let D := fun v => (univ.erase v).image (fun j => dist (p v) (p j))
    let C := fun v r => (univ.erase v).filter (fun j => dist (p v) (p j) = r)
    let M := univ.filter (fun v => (D v).card = k)
    let B := fun v => (univ.erase v).filter (fun j => 2 ≤ (C v (dist (p v) (p j))).card)
    let pairs := fun v => ((D v).filter (fun r => (C v r).card = 2)).card
    let W := fun x => M.filter (fun v => x ∈ B v)
    let T := fun v x => ((B v).erase x).filter (fun y =>
      ¬ C v (dist (p v) (p x)) ⊆ {x, y})
    (∀ v, (D v).card ≤ k) → 3 ≤ M.card →
    n.choose 2 ≤ ∑ v ∈ M, ((B v).card.choose 2 - pairs v) →
    (∀ v, (D v).card = k → ∃ r, (C v r).card = 1) →
    (∀ x, 2 ≤ (W x).card) →
    (∀ x, n - 1 ≤ ∑ v ∈ W x, (T v x).card) →
    ∀ x a b, a ≠ b → W x = {a, b} →
    (∀ z, z ≠ x → univ.erase z ⊆ (W z).biUnion (fun v => T v z)) →
    ∃ y, y ≠ x ∧ y ∉ T a x ∧ y ∉ T b x

def H2 : Prop := ∀ n k : ℕ, n = 2 * k + 2 → 1 ≤ k → ∀ p : Fin n → ℝ²,
    Function.Injective p → IsCcwConvexPolygon p →
    let D := fun v => (univ.erase v).image (fun j => dist (p v) (p j))
    let C := fun v r => (univ.erase v).filter (fun j => dist (p v) (p j) = r)
    let M := univ.filter (fun v => (D v).card = k)
    let B := fun v => (univ.erase v).filter (fun j => 2 ≤ (C v (dist (p v) (p j))).card)
    let pairs := fun v => ((D v).filter (fun r => (C v r).card = 2)).card
    let W := fun x => M.filter (fun v => x ∈ B v)
    let T := fun v x => ((B v).erase x).filter (fun y =>
      ¬ C v (dist (p v) (p x)) ⊆ {x, y})
    (∀ v, (D v).card ≤ k) → 3 ≤ M.card →
    n.choose 2 ≤ ∑ v ∈ M, ((B v).card.choose 2 - pairs v) →
    (∀ v, (D v).card = k → ∃ r, (C v r).card = 1) →
    (∀ x, 2 ≤ (W x).card) →
    (∀ x, n - 1 ≤ ∑ v ∈ W x, (T v x).card) →
    (∀ x, 3 ≤ (W x).card) →
    ∃ x y, y ≠ x ∧ ∀ v ∈ W x, y ∉ T v x

theorem main : H1 → H2 → OMA.R_Erdos982_erdos_982_R2.H1 := by
  intro two many n k hn hk p hinj hconv D C M B pairs hD hM hcount hsingle
  let W := fun x => M.filter (fun v => x ∈ B v)
  let T := fun v x => ((B v).erase x).filter (fun y =>
    ¬ C v (dist (p v) (p x)) ⊆ {x, y})
  by_contra fail
  have cover (x : Fin n) : univ.erase x ⊆ (W x).biUnion (fun v => T v x) := by
    intro y hy
    have hyx := (mem_erase.mp hy).1
    have ht : ({x,y} : Finset (Fin n)).card = 2 := by simp [Ne.symm hyx]
    have bad : ¬ ∀ v ∉ ({x,y} : Finset (Fin n)), (D v).card = k →
        ∃ r ∈ D v, C v r ⊆ {x,y} := fun h => fail ⟨_, ht, h⟩
    push Not at bad
    obtain ⟨v, hv, hvk, hbad⟩ := bad
    have rep (z : Fin n) (hz : z ∈ ({x,y} : Finset (Fin n))) :
        z ∈ B v ∧ ¬ C v (dist (p v) (p z)) ⊆ {x,y} := by
      have hzv : z ≠ v := by rintro rfl; exact hv hz
      have he : z ∈ univ.erase v := mem_erase.mpr ⟨hzv, mem_univ z⟩
      have hd : dist (p v) (p z) ∈ D v := mem_image_of_mem _ he
      have hc : z ∈ C v (dist (p v) (p z)) := mem_filter.mpr ⟨he, rfl⟩
      have hns : ¬ C v (dist (p v) (p z)) ⊆ {x,y} := hbad _ hd
      obtain ⟨w, hw, hwout⟩ := not_subset.mp hns
      have hzw : z ≠ w := by rintro rfl; exact hwout hz
      exact ⟨mem_filter.mpr ⟨he, one_lt_card.mpr ⟨z, hc, w, hw, hzw⟩⟩, hns⟩
    obtain ⟨hx, hns⟩ := rep x (by simp)
    have hyb := (rep y (by simp)).1
    exact mem_biUnion.mpr ⟨v, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hvk⟩, hx⟩,
      mem_filter.mpr ⟨mem_erase.mpr ⟨hyx, hyb⟩, hns⟩⟩
  have budget (x : Fin n) : n - 1 ≤ ∑ v ∈ W x, (T v x).card := by
    simpa using (card_le_card (cover x)).trans card_biUnion_le
  have active (x : Fin n) : 2 ≤ (W x).card := by
    have hp : 0 < (univ.erase x).card := by simp; omega
    obtain ⟨y, hy⟩ := card_pos.mp hp
    obtain ⟨v, hv, _⟩ := mem_biUnion.mp (cover x hy)
    have hxv : x ≠ v := (mem_erase.mp (mem_filter.mp (mem_filter.mp hv).2).1).1
    obtain ⟨w, hw, ht⟩ := mem_biUnion.mp
      (cover x (mem_erase.mpr ⟨hxv.symm, mem_univ v⟩))
    have hvw : v ≠ w :=
      (mem_erase.mp (mem_filter.mp (mem_erase.mp (mem_filter.mp ht).1).2).1).1
    exact one_lt_card.mpr ⟨v, hv, w, hw, hvw⟩
  have large (x : Fin n) : 3 ≤ (W x).card := by
    by_contra h
    have heq : (W x).card = 2 := by have := active x; omega
    obtain ⟨a, b, hab, hw⟩ := card_eq_two.mp heq
    obtain ⟨y, hy, ha, hb⟩ := two n k hn hk p hinj hconv hD hM hcount hsingle
      active budget x a b hab hw (fun z _ => cover z)
    obtain ⟨v, hv, ht⟩ := mem_biUnion.mp (cover x (mem_erase.mpr ⟨hy, mem_univ y⟩))
    rw [hw] at hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact ha ht
    · exact hb ht
  obtain ⟨x,y,hy,miss⟩ := many n k hn hk p hinj hconv hD hM hcount hsingle active budget large
  obtain ⟨v,hv,ht⟩ := mem_biUnion.mp (cover x (mem_erase.mpr ⟨hy, mem_univ y⟩))
  exact miss v hv ht

end OMA.R_Erdos982_erdos_982_R2_H1_R1
