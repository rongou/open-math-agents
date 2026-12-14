import OMAReductions.R_mo_444983_R1
import Mathlib

/-!
For a fixed terminal rank the deletion profile is a linear observation of
the numbers of chains ending at each smaller shape. Certain individual
terminal shapes can be recovered exactly by small finite differences.
The finite-walk decomposition is adapted from @masmt555's supplementary
Walk.lean at 56f9df732b5dcad5c01c3e1cf895e77baded9fc9 for MO 444983.
-/
-- Credit: @Deldor14; the previous finite-walk framework is due to @masmt555.
namespace OMA.R_mo_444983_R1_H3_R1
open Finset YoungDiagram

private local instance diagramEq : DecidableEq YoungDiagram := fun x y =>
  decidable_of_iff (x.cells=y.cells) YoungDiagram.ext_iff.symm
private local instance diagramLE : DecidableLE YoungDiagram := fun x y =>
  inferInstanceAs (Decidable (x.cells ⊆ y.cells))

private def Closed (s : Finset (ℕ×ℕ)) : Prop :=
  ∀ p ∈ s, ∀ i ∈ range (p.1+1), ∀ j ∈ range (p.2+1), (i,j) ∈ s
private instance (s : Finset (ℕ×ℕ)) : Decidable (Closed s) := by unfold Closed; infer_instance

private lemma closed_iff (s : Finset (ℕ×ℕ)) : Closed s ↔ IsLowerSet (s : Set (ℕ×ℕ)) := by
  constructor
  · intro h q p le hq
    exact h q hq p.1 (mem_range.mpr (Nat.lt_succ_of_le le.1)) p.2 (mem_range.mpr (Nat.lt_succ_of_le le.2))
  · intro h p hp i hi j hj
    exact h (show (i,j) ≤ p from ⟨Nat.le_of_lt_succ (mem_range.mp hi),Nat.le_of_lt_succ (mem_range.mp hj)⟩) hp

private def pack (s : Finset (ℕ×ℕ)) : YoungDiagram :=
  if h : Closed s then ⟨s,(closed_iff _).mp h⟩ else ⊥

private lemma pack_cells (D : YoungDiagram) : pack D.cells = D := by
  simp [pack,(closed_iff D.cells).mpr D.isLowerSet]

private def down (D : YoungDiagram) : Finset YoungDiagram :=
  (D.cells.image (fun z => pack (D.cells.erase z))).filter
    (fun E => E ≤ D ∧ D.cells.card = E.cells.card+1)

private lemma mem_down {D E : YoungDiagram} : E ∈ down D ↔ E ≤ D ∧ D.cells.card = E.cells.card+1 := by
  refine ⟨fun h => (mem_filter.mp h).2,fun ⟨le,sz⟩ => mem_filter.mpr ⟨?_,le,sz⟩⟩
  have one : (D.cells \ E.cells).card = 1 := by
    rw [card_sdiff_of_subset le,sz]; omega
  obtain ⟨z,hz⟩ := card_eq_one.mp one
  have hm := mem_sdiff.mp (show z ∈ D.cells \ E.cells by rw [hz]; simp)
  have erase : D.cells.erase z = E.cells := by
    ext x; rw [mem_erase]
    constructor
    · rintro ⟨ne,hx⟩; by_contra absent
      exact ne (mem_singleton.mp (hz ▸ mem_sdiff.mpr ⟨hx,absent⟩))
    · intro hx; exact ⟨fun e => hm.2 (e ▸ hx),le hx⟩
  exact mem_image.mpr ⟨z,hm.1,by rw [erase,pack_cells]⟩

private def up (D : YoungDiagram) : Finset YoungDiagram :=
  (((range (D.cells.card+1)) ×ˢ (range (D.cells.card+1))).image (fun z => pack (insert z D.cells))).filter
    (fun E => D ≤ E ∧ E.cells.card = D.cells.card+1)

private lemma up_of_down {D E : YoungDiagram} (h : E ∈ down D) : D ∈ up E := by
  obtain ⟨le,sz⟩ := mem_down.mp h
  have one : (D.cells \ E.cells).card = 1 := by rw [card_sdiff_of_subset le,sz]; omega
  obtain ⟨p,hp⟩ := card_eq_one.mp one
  have hm := mem_sdiff.mp (show p ∈ D.cells \ E.cells by rw [hp]; simp)
  have restore : insert p E.cells = D.cells := by
    rw [←singleton_union,←hp,sdiff_union_of_subset le]
  have rb := mem_iff_lt_colLen.mp hm.1
  have cb := mem_iff_lt_rowLen.mp hm.1
  have xle : D.colLen p.2 ≤ D.cells.card := by rw [colLen_eq_card]; exact card_le_card (filter_subset ..)
  have yle : D.rowLen p.1 ≤ D.cells.card := by rw [rowLen_eq_card]; exact card_le_card (filter_subset ..)
  exact mem_filter.mpr ⟨mem_image.mpr ⟨p,mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,
    by rw [restore,pack_cells]⟩,le,sz⟩

-- There is a removable corner outside every proper subdiagram.
private lemma step_towards {D F : YoungDiagram} (le : F ≤ D) (ne : F ≠ D) :
    ∃ E ∈ down D, F ≤ E := by
  classical
  have diff : (D.cells \ F.cells).Nonempty := by
    by_contra! h
    exact ne (YoungDiagram.ext ((Finset.Subset.antisymm le (sdiff_eq_empty_iff_subset.mp h))))
  obtain ⟨z,hz,maximal⟩ := (D.cells \ F.cells).exists_maximal diff
  have hm := mem_sdiff.mp hz
  have valid : IsLowerSet (D.cells.erase z : Set (ℕ×ℕ)) := by
    intro y x lexy hy
    obtain ⟨yne,yd⟩ := mem_erase.mp hy
    refine mem_erase.mpr ⟨?_,D.isLowerSet lexy yd⟩
    rintro rfl
    have yf : y ∉ F := fun m => hm.2 (F.isLowerSet lexy m)
    exact yne (le_antisymm (maximal (mem_sdiff.mpr ⟨yd,yf⟩) lexy) lexy)
  let E : YoungDiagram := ⟨_,valid⟩
  refine ⟨E,mem_down.mpr ⟨erase_subset ..,?_⟩,fun x hx => mem_erase.mpr ⟨fun eq => hm.2 (eq ▸ hx),le hx⟩⟩
  change _ = (D.cells.erase z).card+1
  rw [card_erase_of_mem hm.1]; have := card_pos.mpr ⟨z,hm.1⟩; omega

private def level : ℕ → Finset YoungDiagram
  | 0 => {⊥}
  | n+1 => (level n).biUnion up

private lemma at_level (D : YoungDiagram) (n : ℕ) (size : D.cells.card = n) : D ∈ level n := by
  induction n generalizing D with
  | zero => exact mem_singleton.mpr (YoungDiagram.ext (card_eq_zero.mp size))
  | succ n ih =>
    obtain ⟨E,hE,_⟩ := step_towards (D := D) (F := ⊥) bot_le (by rintro rfl; simp at size)
    exact mem_biUnion.mpr ⟨E,ih E (by have := (mem_down.mp hE).2; omega),up_of_down hE⟩

variable {α : Type*}

private def Walk (u : α → Finset α) (x : α) (k : ℕ) :=
  {c : Fin (k+1) → α // c 0=x ∧ ∀ i : Fin k, c i.succ ∈ u (c i.castSucc)}

private def decompose (u : α → Finset α) (x : α) (k : ℕ) :
    Walk u x (k+1) ≃ (y : ↥(u x)) × Walk u y.val k where
  toFun c := ⟨⟨c.val (Fin.succ 0), by
      have h := c.property.2 0
      simpa [c.property.1] using h⟩,
    ⟨Fin.tail c.val, rfl, fun i => c.property.2 i.succ⟩⟩
  invFun z := ⟨Fin.cons x z.2.val, Fin.cons_zero .., by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change z.2.val 0 ∈ u x
      rw [z.2.property.1]; exact z.1.property
    · exact z.2.property.2 j⟩
  left_inv c := by
    apply Subtype.ext; funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact c.property.1.symm
    · rfl
  right_inv z := by
    rcases z with ⟨⟨y,hy⟩,⟨c,hyc,hc⟩⟩
    change c 0 = y at hyc
    subst y
    rfl

private def nilEquiv (u : α → Finset α) (x : α) : Walk u x 0 ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨fun _ => x, rfl, Fin.elim0⟩
  left_inv c := by
    apply Subtype.ext; funext i; fin_cases i; exact c.property.1.symm
  right_inv _ := rfl

private def walks (u : α → Finset α) : ℕ → α → ℕ
  | 0, _ => 1
  | k+1, x => ∑ y ∈ u x, walks u k y

private theorem finite_walk (u : α → Finset α) (k : ℕ) (x : α) : Finite (Walk u x k) := by
  induction k generalizing x with
  | zero => exact Finite.of_equiv Unit (nilEquiv u x).symm
  | succ k ih =>
    let _ (y : ↥(u x)) : Finite (Walk u y.val k) := ih _
    exact Finite.of_equiv _ (decompose u x k).symm

private theorem count (u : α → Finset α) (k : ℕ) (x : α) : Nat.card (Walk u x k)=walks u k x := by
  classical
  induction k generalizing x with
  | zero => rw [Nat.card_congr (nilEquiv u x)]; simp [walks]
  | succ k ih =>
    let _ (y : ↥(u x)) : Finite (Walk u y.val k) := finite_walk u k _
    rw [Nat.card_congr (decompose u x k), Nat.card_sigma]
    simp only [ih, walks, Finset.sum_coe_sort]


private noncomputable def census (D : YoungDiagram) (k : ℕ) :=
  {c : Fin (k+1) → YoungDiagram | c 0=D ∧ ∀ i : Fin k,
    c i.succ ≤ c i.castSucc ∧ (c i.castSucc).cells.card=(c i.succ).cells.card+1}.ncard

private lemma census_eq (D : YoungDiagram) (k : ℕ) : census D k = walks down k D := by
  rw [←count]
  unfold census Walk
  rw [← Nat.card_coe_set_eq]
  simp only [mem_down]
  rfl

private lemma down_le (D : YoungDiagram) : (down D).card ≤ D.cells.card :=
  (card_filter_le ..).trans card_image_le

private lemma bounded (k : ℕ) (D : YoungDiagram) : walks down k D ≤ D.cells.card.factorial := by
  induction k generalizing D with
  | zero => exact Nat.factorial_pos _
  | succ k ih =>
    cases sz : D.cells.card with
    | zero =>
      have empty := card_eq_zero.mp (Nat.eq_zero_of_le_zero ((down_le D).trans_eq sz))
      simp [walks,empty]
    | succ n =>
      calc
        walks down (k+1) D ≤ ∑ _ ∈ down D, n.factorial := by
          apply sum_le_sum; intro E hE
          simpa only [show E.cells.card = n by have := (mem_down.mp hE).2; omega] using ih E
        _ = (down D).card*n.factorial := by simp
        _ ≤ _ := by rw [Nat.factorial_succ]; exact Nat.mul_le_mul_right _ ((down_le D).trans_eq sz)

private lemma above (k : ℕ) (D : YoungDiagram) (too : D.cells.card < k) : walks down k D = 0 := by
  induction k generalizing D with
  | zero => omega
  | succ k ih => exact sum_eq_zero fun E h => ih E (by have := (mem_down.mp h).2; omega)

private noncomputable def profileCode (n : ℕ) (D : YoungDiagram) :=
  Nat.ofDigits (n.factorial+2) ((List.range (n+1)).map (census D))

private lemma decode {n : ℕ} {D E : YoungDiagram} (hd : D.cells.card=n) (he : E.cells.card=n)
    (same : profileCode n D=profileCode n E) : ∀ k, walks down k D=walks down k E := by
  have digit (X : YoungDiagram) (sz : X.cells.card=n) :
      ∀ a ∈ (List.range (n+1)).map (census X), a < n.factorial+2 := by
    intro a ha
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp ha
    rw [census_eq]; have h := bounded k X; rw [sz] at h; omega
  have eq := Nat.ofDigits_inj_of_len_eq (by omega : 1<n.factorial+2) (by simp) (digit D hd) (digit E he) same
  intro k
  by_cases hk : k ≤ n
  · simpa only [census_eq] using List.map_inj_left.mp eq k (List.mem_range.mpr (by omega))
  · rw [above _ _ (by omega),above _ _ (by omega)]

-- Integer coefficients allow signed observations, even though the recovered
-- terminal multiplicities are always nonnegative integers.
private def linear : List ℤ → ℕ → YoungDiagram → ℤ
  | [], _, _ => 0
  | a::cs, k, D => a*(walks down k D : ℤ) + linear cs (k+1) D

private lemma linear_step (cs : List ℤ) (k : ℕ) (D : YoungDiagram) :
    linear cs (k+1) D = ∑ E ∈ down D, linear cs k E := by
  induction cs generalizing k with
  | nil => simp [linear]
  | cons a cs ih =>
    simp only [linear,walks,Nat.cast_sum,mul_sum,ih (k+1),sum_add_distrib]

private def ends (F : Finset YoungDiagram) : ℕ → YoungDiagram → ℕ
  | 0, D => if D ∈ F then 1 else 0
  | k+1, D => ∑ E ∈ down D, ends F k E

private lemma propagate {F : Finset YoungDiagram} {r : ℕ} {cs : List ℤ} {m : ℤ}
    (initial : ∀ D ∈ level r, linear cs 0 D = m*(ends F 0 D : ℤ)) (k : ℕ) (D : YoungDiagram)
    (size : D.cells.card = r+k) : linear cs k D = m*(ends F k D : ℤ) := by
  induction k generalizing D with
  | zero => exact initial D (at_level D r size)
  | succ k ih =>
    rw [linear_step,ends,Nat.cast_sum,mul_sum]
    exact sum_congr rfl fun E hE => ih E (by have := (mem_down.mp hE).2; omega)

private lemma ends_pos {F : Finset YoungDiagram} {r : ℕ} (rank : ∀ t ∈ F, t.cells.card=r)
    (k : ℕ) (D : YoungDiagram) (sz : D.cells.card=r+k) :
    0 < ends F k D ↔ ∃ t ∈ F, t ≤ D := by
  induction k generalizing D with
  | zero =>
    simp only [ends]
    constructor
    · intro h; split_ifs at h with hd
      · exact ⟨_,hd,le_rfl⟩
      · omega
    · rintro ⟨t,ht,le⟩
      have eq : t=D := YoungDiagram.ext (eq_of_subset_of_card_le le (by have := rank t ht; omega))
      simp [←eq,ht]
  | succ k ih =>
    rw [ends,Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
    constructor
    · rintro ⟨E,hE,pos⟩
      obtain ⟨t,ht,le⟩ := (ih E (by have := (mem_down.mp hE).2; omega)).mp pos
      exact ⟨t,ht,le.trans (mem_down.mp hE).1⟩
    · rintro ⟨t,ht,le⟩
      have neq : t ≠ D := fun eq => by have := rank t ht; rw [eq] at this; omega
      obtain ⟨E,hE,inside⟩ := step_towards le neq
      exact ⟨E,hE,(ih E (by have := (mem_down.mp hE).2; omega)).mpr ⟨t,ht,inside⟩⟩

private def square := YoungDiagram.ofRowLens [2,2] (by decide)
private def cross := YoungDiagram.ofRowLens [3,1,1] (by decide)
private def stair := YoungDiagram.ofRowLens [3,2,1] (by decide)
private def longHook := YoungDiagram.ofRowLens [4,1,1] (by decide)
private def tallHook := YoungDiagram.ofRowLens [3,1,1,1] (by decide)

private lemma square_obs {D : YoungDiagram} {k} (sz : D.cells.card=4+k) :
    linear [1,-2,1] k D = (ends {square} k D : ℤ) := by
  simpa only [one_mul] using propagate (r:=4) (m:=1) (F:={square}) (cs:=[1,-2,1]) (by decide) k D sz

private lemma cross_obs {D : YoungDiagram} {k} (sz : D.cells.card=5+k) :
    linear [1,-2,1] k D = (ends {cross} k D : ℤ) := by
  simpa only [one_mul] using propagate (r:=5) (m:=1) (F:={cross}) (cs:=[1,-2,1]) (by decide) k D sz

private lemma stair_obs {D : YoungDiagram} {k} (sz : D.cells.card=6+k) :
    linear [-1,3,-2,-1,1] k D = 2*(ends {stair} k D : ℤ) :=
  propagate (r:=6) (m:=2) (F:={stair}) (cs:=[-1,3,-2,-1,1]) (by decide) k D sz

private lemma long_obs {D : YoungDiagram} {k} (sz : D.cells.card=6+k) :
    linear [1,-1,-2,3,-1] k D = 2*(ends {longHook,tallHook} k D : ℤ) :=
  propagate (r:=6) (m:=2) (F:={longHook,tallHook}) (cs:=[1,-1,-2,3,-1]) (by decide) k D sz

private lemma linear_eq {D E : YoungDiagram} (h : ∀ k, walks down k D=walks down k E)
    (cs : List ℤ) (k : ℕ) : linear cs k D = linear cs k E := by
  induction cs generalizing k with
  | nil => rfl
  | cons a cs ih => simp only [linear,h,ih]

private lemma observed {F : Finset YoungDiagram} {r : ℕ} (rank : ∀ t ∈ F, t.cells.card=r)
    {m : ℤ} (hm : 0 < m) {cs : List ℤ}
    (obs : ∀ (D : YoungDiagram) k, D.cells.card=r+k → linear cs k D=m*(ends F k D:ℤ))
    {D E : YoungDiagram} (size : D.cells.card=E.cells.card) (h : ∀ k, walks down k D=walks down k E) :
    (∃ t ∈ F, t ≤ D) ↔ (∃ t ∈ F, t ≤ E) := by
  by_cases small : D.cells.card < r
  · have no {X : YoungDiagram} (hx : X.cells.card < r) : ¬∃ t ∈ F, t ≤ X := by
      rintro ⟨t,ht,le⟩
      have n := card_le_card (cells_subset_iff.mpr le)
      rw [rank t ht] at n; omega
    exact iff_of_false (no small) (no (size ▸ small))
  let k := D.cells.card-r
  have a : D.cells.card=r+k := by dsimp [k];omega
  have b := size.symm.trans a
  rw [←ends_pos rank k D a,←ends_pos rank k E b]
  have eq := linear_eq h cs k
  rw [obs D k a,obs E k b] at eq
  have e := mul_left_cancel₀ (ne_of_gt hm) eq
  exact_mod_cast (show (0:ℤ)<(ends F k D:ℤ) ↔ (0:ℤ)<(ends F k E:ℤ) by rw [e])

/-- The deletion profile determines presence of three individual terminal
shapes, and of the transpose orbit of the six-cell hook (4,1,1). -/
theorem recognized {D E : YoungDiagram} (size : D.cells.card=E.cells.card)
    (h : ∀ k, walks down k D=walks down k E) :
    (square ≤ D ↔ square ≤ E) ∧ (cross ≤ D ↔ cross ≤ E) ∧ (stair ≤ D ↔ stair ≤ E) ∧
    ((longHook ≤ D ∨ tallHook ≤ D) ↔ (longHook ≤ E ∨ tallHook ≤ E)) := by
  refine ⟨?_,?_,?_,?_⟩
  · simpa using observed (F:={square}) (r:=4) (by decide) (m:=1) (by decide)
      (cs:=[1,-2,1]) (fun X k sz => by simpa using square_obs sz) size h
  · simpa using observed (F:={cross}) (r:=5) (by decide) (m:=1) (by decide)
      (cs:=[1,-2,1]) (fun X k sz => by simpa using cross_obs sz) size h
  · simpa using observed (F:={stair}) (r:=6) (by decide) (m:=2) (by decide)
      (cs:=[-1,3,-2,-1,1]) (fun X k sz => stair_obs sz) size h
  · simpa [or_comm] using observed (F:={longHook,tallHook}) (r:=6) (by decide) (m:=2) (by decide)
      (cs:=[1,-1,-2,3,-1]) (fun X k sz => long_obs sz) size h

private lemma down_erase_iff {D E : YoungDiagram} : E ∈ down D ↔ ∃ i,
    D.rowLen (i+1)<D.rowLen i ∧ E.cells=D.cells.erase (i,D.rowLen i-1) := by
  classical
  constructor
  · intro step
    obtain ⟨le,sz⟩ := mem_down.mp step
    have one : (D.cells \ E.cells).card=1 := by rw [card_sdiff_of_subset le,sz];omega
    obtain ⟨⟨i,j⟩,eq⟩ := card_eq_one.mp one
    have h := mem_sdiff.mp (show (i,j) ∈ D.cells \ E.cells by rw [eq];simp)
    have rest {z : ℕ×ℕ} (hz : z∈D) (ne : z≠(i,j)) : z∈E := by
      by_contra absent
      exact ne (mem_singleton.mp (eq ▸ mem_sdiff.mpr ⟨hz,absent⟩))
    have top := mem_iff_lt_rowLen.mp h.1
    have right : ¬ j+1 < D.rowLen i := by
      intro yes;exact h.2 (E.up_left_mem (le_refl i) (Nat.le_succ j)
        (rest (mem_iff_lt_rowLen.mpr yes) (by simp)))
    have below : ¬ j < D.rowLen (i+1) := by
      intro yes;exact h.2 (E.up_left_mem (Nat.le_succ i) (le_refl j)
        (rest (mem_iff_lt_rowLen.mpr yes) (by simp)))
    refine ⟨i,by omega,?_⟩
    rw [show D.rowLen i-1=j by omega]
    ext z;rw [mem_erase]
    exact ⟨fun hz => ⟨fun e => h.2 (e ▸ hz),le hz⟩,fun hz => rest hz.2 hz.1⟩
  · rintro ⟨i,drop,eq⟩
    have hit : (i,D.rowLen i-1) ∈ D := mem_iff_lt_rowLen.mpr (by omega)
    exact mem_down.mpr ⟨cells_subset_iff.mp (eq ▸ erase_subset ..),by
      rw [eq,card_erase_of_mem hit];have := card_pos.mpr ⟨_,hit⟩;omega⟩


-- Rectangle, hook, and two-row recurrences adapted from @masmt555.
/-- The a-row, b-column rectangle. -/
private def rect (a b : ℕ) : YoungDiagram where
  cells := range a ×ˢ range b
  isLowerSet := by
    rintro ⟨i,j⟩ ⟨u,v⟩ h hi
    have ⟨hu,hv⟩ := h
    change (_ ∈ range a ×ˢ range b) at hi ⊢
    simp only [mem_product,mem_range] at hi ⊢
    omega

@[simp] private lemma rect_mem {a b : ℕ} {x : ℕ×ℕ} : x∈rect a b ↔ x.1<a ∧ x.2<b := by
  change _∈range a ×ˢ range b ↔ _
  simp

@[simp] private lemma rect_card (a b : ℕ) : (rect a b).cells.card=a*b := by simp [rect]
@[simp] private lemma rect_swap (a b : ℕ) : (rect a b).transpose = rect b a := by
  ext ⟨i,j⟩
  simp [and_comm]


private lemma rect_down_le_one (a b : ℕ) : (down (rect a b)).card ≤ 1 := by
  have row (i) : (rect a b).rowLen i = if i<a then b else 0 := by
    apply eq_of_forall_lt_iff
    intro j; rw [←mem_iff_lt_rowLen,rect_mem]; split_ifs <;> omega
  apply card_le_one.mpr
  intro X hx Y hy
  obtain ⟨i,hi,ex⟩ := down_erase_iff.mp hx
  obtain ⟨j,hj,ey⟩ := down_erase_iff.mp hy
  simp only [row] at hi hj
  have same : i=j := by split_ifs at hi hj <;> omega
  subst j
  exact YoungDiagram.ext (ex.trans ey.symm)
/-- A hook with a boxes to the right and b boxes below the common corner. -/
private def hook (a b : ℕ) : YoungDiagram := rect 1 (a+1) ⊔ rect (b+1) 1

private theorem hook_mem {a b i j : ℕ} :
    (i,j)∈hook a b ↔ (i=0 ∧ j≤a) ∨ (j=0 ∧ i≤b) := by
  simp only [hook,YoungDiagram.mem_sup,rect_mem]
  omega

private theorem hook_swap (a b : ℕ) : (hook a b).transpose=hook b a := by
  ext ⟨i,j⟩
  change (i,j)∈(hook a b).transpose ↔ (i,j)∈hook b a
  simp only [YoungDiagram.mem_transpose,Prod.swap_prod_mk,hook_mem]
  tauto

private theorem vertical (b : ℕ) : hook 0 b=rect (b+1) 1 := by
  ext ⟨i,j⟩
  change (i,j)∈hook 0 b ↔ (i,j)∈rect (b+1) 1
  simp only [hook_mem,rect_mem]
  omega

private theorem horizontal (a : ℕ) : hook a 0=rect 1 (a+1) := by
  rw [←hook_swap 0 a,vertical,rect_swap]

private theorem grow_a (a b : ℕ) :
    (hook (a+1) b).cells=insert (0,a+1) (hook a b).cells := by
  ext ⟨i,j⟩
  simp only [Finset.mem_insert,YoungDiagram.mem_cells,hook_mem,Prod.mk.injEq]
  omega

private theorem grow_b (a b : ℕ) :
    (hook a (b+1)).cells=insert (b+1,0) (hook a b).cells := by
  ext ⟨i,j⟩
  simp only [Finset.mem_insert,YoungDiagram.mem_cells,hook_mem,Prod.mk.injEq]
  omega

@[simp] private theorem hook_card (a b : ℕ) : (hook a b).cells.card = a+b+1 := by
  induction a with
  | zero => simp [vertical]
  | succ a ih =>
    have hn : (0,a+1)∉(hook a b).cells := by simp [hook_mem]
    rw [grow_a,card_insert_of_notMem hn,ih]
    omega

private theorem chop_a (a b : ℕ) : hook a b ∈ down (hook (a+1) b) := by
  apply mem_down.mpr
  constructor
  · change (hook a b).cells⊆(hook (a+1) b).cells
    rw [grow_a];exact subset_insert ..
  · simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem chop_b (a b : ℕ) : hook a b ∈ down (hook a (b+1)) := by
  apply mem_down.mpr
  constructor
  · change (hook a b).cells⊆(hook a (b+1)).cells
    rw [grow_b];exact subset_insert ..
  · simp [Nat.add_assoc]

private theorem down_hooks (a b : ℕ) :
    down (hook (a+1) (b+1)) = {hook a (b+1),hook (a+1) b} := by
  ext μ
  simp only [mem_insert,mem_singleton]
  constructor
  · intro hd
    have h := mem_down.mp hd
    have ha : (hook (a+1) (b+1)).cells.card = μ.cells.card+1 := h.2
    have heq {ν : YoungDiagram} (le : μ≤ν) (ca : ν.cells.card+1=(hook (a+1) (b+1)).cells.card) :
        μ=ν := YoungDiagram.ext (Finset.eq_of_subset_of_card_le le (by omega))
    by_cases m : (0,a+1)∈μ
    · right
      have no : (b+1,0)∉μ := by
        intro mm
        have reverse : hook (a+1) (b+1) ≤ μ := by
          rintro ⟨i,j⟩ ht
          rcases hook_mem.mp ht with ⟨rfl,hh⟩|⟨rfl,hh⟩
          · exact μ.up_left_mem (le_refl 0) hh m
          · exact μ.up_left_mem hh (le_refl 0) mm
        have bad := Finset.card_le_card (show (hook (a+1) (b+1)).cells ⊆ μ.cells from reverse)
        omega
      apply heq _ (by simp;omega)
      intro x hx
      have e : x∈(hook (a+1) (b+1)).cells := h.1 hx
      rw [grow_b] at e
      exact (mem_insert.mp e).resolve_left (fun ee=>no (ee ▸ hx))
    · left
      apply heq _ (by simp;omega)
      intro x hx
      have e : x∈(hook (a+1) (b+1)).cells := h.1 hx
      rw [grow_a] at e
      exact (mem_insert.mp e).resolve_left (fun ee=>m (ee ▸ hx))
  · rintro (rfl|rfl)
    · exact chop_a a (b+1)
    · exact chop_b (a+1) b

private theorem hook_step (a b k : ℕ) :
    walks down (k+1) (hook (a+1) (b+1)) =
      walks down k (hook a (b+1)) + walks down k (hook (a+1) b) := by
  have ne : hook a (b+1)≠hook (a+1) b := by
    intro e
    have hr : (0,a+1)∈hook (a+1) b := by simp [hook_mem]
    rw [←e] at hr
    simp [hook_mem] at hr
  simp [walks,down_hooks,ne]

private theorem hook_initial {a b k : ℕ} (ha : k≤a) (hb : k≤b) :
    walks down k (hook a b)=2^k := by
  induction k generalizing a b with
  | zero => rfl
  | succ k ih =>
    cases a with
    | zero => omega
    | succ a =>
      cases b with
      | zero => omega
      | succ b =>
        rw [hook_step,ih (by omega) (by omega),ih (by omega) (by omega),pow_succ]
        omega

private theorem hook_first_deficit (a b : ℕ) :
    walks down (min a b+1) (hook a b)<2^(min a b+1) := by
  suffices HH : ∀ k a b : ℕ, min a b=k → walks down (k+1) (hook a b)<2^(k+1) from HH _ a b rfl
  intro k
  induction k with
  | zero =>
    intro a b h
    rcases (show a=0 ∨ b=0 by omega) with rfl|rfl
    · simpa [walks,vertical] using Nat.lt_succ_of_le (rect_down_le_one (b+1) 1)
    · simpa [walks,horizontal] using Nat.lt_succ_of_le (rect_down_le_one 1 (a+1))
  | succ k ih =>
    intro a b h
    cases a with
    | zero => omega
    | succ a =>
      cases b with
      | zero => omega
      | succ b =>
        rw [hook_step,pow_succ 2 (k+1)]
        by_cases eq : a=b
        · subst b
          have h1 := ih a (a+1) (by omega)
          have h2 := ih (a+1) a (by omega)
          omega
        · by_cases lt : a<b
          · have h1 := ih a (b+1) (by omega)
            have h2 := hook_initial (k:=k+1) (a:=a+1) (b:=b) (by omega) (by omega)
            omega
          · have h1 := hook_initial (k:=k+1) (a:=a) (b:=b+1) (by omega) (by omega)
            have h2 := ih (a+1) b (by omega)
            omega

private theorem hook_reconstruct (a b c d : ℕ)
    (area : (hook a b).cells.card=(hook c d).cells.card)
    (prof : ∀ k, walks down k (hook a b)=walks down k (hook c d)) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have eq : min a b=min c d := by
    apply le_antisymm <;> by_contra! bad
    · have ha := hook_initial (k:=min c d+1) (a:=a) (b:=b) (by omega) (by omega)
      have hb := hook_first_deficit c d
      rw [←prof,ha] at hb;omega
    · have ha := hook_initial (k:=min a b+1) (a:=c) (b:=d) (by omega) (by omega)
      have hb := hook_first_deficit a b
      rw [prof,ha] at hb;omega
  simp only [hook_card] at area
  omega

private def words : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | k+1,b,d => (if 0<d then words k b (d-1) else 0) +
    (if 0<b then words k (b-1) (d+1) else 0)

private lemma interior (k b d : ℕ) (hb : k ≤ b) (hd : k ≤ d) : words k b d=2^k := by
  induction k generalizing b d with
  | zero => rfl
  | succ k ih =>
    rw [words,if_pos (by omega),if_pos (by omega),ih _ _ (by omega) (by omega),
      ih _ _ (by omega) (by omega),pow_succ];omega

private lemma lower_first (s d : ℕ) (hd : s+1 ≤ d) : words (s+1) s d+1=2^(s+1) := by
  induction s generalizing d with
  | zero => simp [words,show 0<d by omega]
  | succ s ih =>
    rw [words,if_pos (by omega),if_pos (by omega),Nat.succ_sub_one,
      interior _ _ _ (by omega) (by omega),pow_succ 2 (s+1)]
    have h := ih (d+1) (by omega);omega

private lemma upper_first (s b : ℕ) (hb : s+1 ≤ b) : words (s+1) b s+1=2^(s+1) := by
  induction s generalizing b with
  | zero => simp [words,show 0<b by omega]
  | succ s ih =>
    rw [words,if_pos (by omega),if_pos (by omega),Nat.succ_sub_one,
      interior (s+1) (b-1) (s+1+1) (by omega) (by omega),pow_succ 2 (s+1)]
    have h := ih b (by omega);omega

private lemma both_first (s : ℕ) : words (s+1) s s+2=2^(s+1) := by
  cases s with
  | zero => rfl
  | succ s =>
    rw [words,if_pos (by omega),if_pos (by omega),Nat.succ_sub_one,pow_succ 2 (s+1)]
    have h := lower_first s (s+1+1) (by omega)
    have g := upper_first s (s+1) (by omega);omega

private lemma first_deficit (b d : ℕ) : words (min b d+1) b d<2^(min b d+1) := by
  rcases lt_trichotomy b d with h|h|h
  · rw [min_eq_left h.le]; have := lower_first b d (by omega);omega
  · subst d; rw [min_self];have := both_first b;omega
  · rw [min_eq_right h.le]; have := upper_first d b (by omega);omega

private lemma lower_second (s d : ℕ) (hd : s+2≤d) : words (s+2) s d+(s+3)=2^(s+2) := by
  induction s generalizing d with
  | zero => simp [words,show 0<d by omega,show 0<d-1 by omega]
  | succ s ih =>
    rw [words,if_pos (by omega),if_pos (by omega),Nat.succ_sub_one,pow_succ 2 (s+2)]
    have h := lower_first (s+1) (d-1) (by omega)
    have g := ih (d+1) (by omega)
    change words (s+2) (s+1) (d-1)+1=2^(s+2) at h
    omega

private lemma upper_second (s b : ℕ) (hb : s+2≤b) : words (s+2) b s+2=2^(s+2) := by
  induction s generalizing b with
  | zero => simp [words,show 0<b by omega,show 0<b-1 by omega]
  | succ s ih =>
    rw [words,if_pos (by omega),if_pos (by omega),Nat.succ_sub_one,pow_succ 2 (s+2)]
    have h := ih b (by omega)
    have g := interior (s+2) (b-1) (s+1+1) (by omega) (by omega);omega

private lemma upper_near (s : ℕ) : words (s+2) (s+1) s+3=2^(s+2) := by
  cases s with
  | zero => rfl
  | succ s =>
    rw [words,if_pos (by omega),if_pos (by omega),Nat.succ_sub_one,Nat.succ_sub_one,pow_succ 2 (s+2)]
    have h := upper_second s (s+1+1) (by omega)
    have g := lower_first (s+1) (s+1+1) (by omega)
    change words (s+2) (s+1) (s+1+1)+1=2^(s+2) at g
    omega

private theorem minimum_eq {b d B D : ℕ} (hn : 2*b+d=2*B+D)
    (h : ∀ k ≤ (2*b+d)/3+2, words k b d=words k B D) : min b d=min B D := by
  have h₁ : min b d ≤ (2*b+d)/3 := by omega
  have h₂ : min B D ≤ (2*b+d)/3 := by omega
  by_contra! he
  rcases lt_or_gt_of_ne he with hlt|hlt
  · have e := h (min b d+1) (by omega)
    rw [interior _ B D (by omega) (by omega)] at e
    have := first_deficit b d;omega
  · have e := h (min B D+1) (by omega)
    rw [interior _ b d (by omega) (by omega)] at e
    have := first_deficit B D;omega

private lemma smaller {b d B D : ℕ} (hn : 2*b+d=2*B+D) (hB : b<B)
    (h : ∀ k ≤ (2*b+d)/3+2, words k b d=words k B D) : b=0 ∧ d=2 ∧ B=1 ∧ D=0 := by
  have hm := minimum_eq hn h
  have hD : D=b := by omega
  subst D
  have he := h (b+2) (by omega)
  have hl := lower_second b d (by omega)
  by_cases hnear : B=b+1
  · subst B; have hu := upper_near b; omega
  · have hu := upper_second b B (by omega);omega

private theorem separate {b d B D : ℕ} (hn : 2*b+d=2*B+D)
    (h : ∀ k ≤ (2*b+d)/3+2, words k b d=words k B D) :
    (b=B ∧ d=D) ∨ (b=0 ∧ d=2 ∧ B=1 ∧ D=0) ∨ (B=0 ∧ D=2 ∧ b=1 ∧ d=0) := by
  rcases lt_trichotomy b B with hlt|he|hlt
  · exact Or.inr (Or.inl (smaller hn hlt h))
  · exact Or.inl ⟨he,by omega⟩
  · exact Or.inr (Or.inr (smaller hn.symm hlt (fun k hk=>(h k (by omega)).symm)))


private def shape (b d : ℕ) : YoungDiagram where
  cells := (({0}:Finset ℕ) ×ˢ range (b+d)) ∪ (({1}:Finset ℕ) ×ˢ range b)
  isLowerSet := by
    rintro ⟨l,k⟩ ⟨x,y⟩ hxy htop
    simp only [coe_union,coe_product,coe_singleton,Set.mem_union,Set.mem_prod,Set.mem_singleton_iff,mem_coe,mem_range] at *
    have hx := hxy.1; have hy := hxy.2;omega

@[simp] private theorem mem_shape {b d i j : ℕ} : (i,j)∈shape b d ↔ i=0 ∧ j<b+d ∨ i=1 ∧ j<b := by
  change (i,j)∈(_∪_ : Finset (ℕ×ℕ)) ↔ _;simp;omega

private theorem shape_size (b d : ℕ) : (shape b d).cells.card=2*b+d := by
  change (_∪_ : Finset (ℕ×ℕ)).card=_
  rw [card_union_of_disjoint (by apply disjoint_left.mpr; rintro ⟨i,j⟩ h1 h2; simp at h1 h2;omega)]
  simp;omega

private theorem row_shape (b d i : ℕ) : (shape b d).rowLen i = if i=0 then b+d else if i=1 then b else 0 := by
  apply eq_of_forall_lt_iff;intro j; rw [←YoungDiagram.mem_iff_lt_rowLen,mem_shape];split_ifs <;> omega

private theorem shape_inj {b d B D : ℕ} : shape b d=shape B D ↔ b=B ∧ d=D := by
  constructor
  · intro e;have e0 := congrArg (fun μ:YoungDiagram=>μ.rowLen 0) e
    have e1 := congrArg (fun μ:YoungDiagram=>μ.rowLen 1) e
    simp only [row_shape, if_true,zero_ne_one,one_ne_zero,if_false] at e0 e1;omega
  · rintro ⟨rfl,rfl⟩;rfl

private theorem erase_zero {b d : ℕ} (hd:0<d) :
    (shape b d).cells.erase (0,b+d-1)=(shape b (d-1)).cells := by
  apply Finset.ext; rintro ⟨i,j⟩; simp only [mem_erase,YoungDiagram.mem_cells,mem_shape,ne_eq,Prod.mk.injEq]; omega

private theorem erase_one {b d : ℕ} (hb:0<b) :
    (shape b d).cells.erase (1,b-1)=(shape (b-1) (d+1)).cells := by
  apply Finset.ext; rintro ⟨i,j⟩; simp only [mem_erase,YoungDiagram.mem_cells,mem_shape,ne_eq,Prod.mk.injEq]; omega

private theorem down_shape (b d : ℕ) : down (shape b d)=
    (if 0<d then {shape b (d-1)} else ∅) ∪ (if 0<b then {shape (b-1) (d+1)} else ∅) := by
  ext μ;rw [down_erase_iff,mem_union]
  constructor
  · rintro ⟨i,lt,eq⟩;rcases i with _|i
    · have hd : 0<d := by simpa [row_shape] using lt
      rw [row_shape] at eq;simp only [if_true] at eq
      left;rw [if_pos hd,mem_singleton];exact YoungDiagram.ext (eq.trans (erase_zero hd))
    · rcases i with _|i
      · have hb : 0<b := by simpa [row_shape] using lt
        rw [row_shape] at eq;norm_num only [one_ne_zero,if_false,if_true] at eq
        right;rw [if_pos hb,mem_singleton];exact YoungDiagram.ext (eq.trans (erase_one hb))
      · simp [row_shape] at lt
  · rintro (h|h)
    · split_ifs at h with hd
      · obtain rfl:=mem_singleton.mp h;exact ⟨0,by simp [row_shape]; omega,by simpa [row_shape] using (erase_zero hd).symm⟩
      · simp at h
    · split_ifs at h with hb
      · obtain rfl:=mem_singleton.mp h;exact ⟨1,by simpa [row_shape] using hb,by simpa [row_shape] using (erase_one hb).symm⟩
      · simp at h

private theorem two_step (k b d : ℕ) : walks down (k+1) (shape b d)=
    (if 0<d then walks down k (shape b (d-1)) else 0) +
    (if 0<b then walks down k (shape (b-1) (d+1)) else 0) := by
  rw [walks,down_shape]
  split_ifs with hd hb hb
  · have ne : shape b (d-1) ≠ shape (b-1) (d+1) := by intro e;have := (shape_inj.mp e).1;omega
    simp [ne]
  · simp
  · simp
  · simp


private def Conjugate (D E : YoungDiagram) := E=D ∨ E=D.transpose

private lemma conjugate_symm {D E : YoungDiagram} (h : Conjugate D E) : Conjugate E D := by
  rcases h with rfl|rfl <;> simp [Conjugate]

private lemma conjugate_trans {D E F : YoungDiagram} (h : Conjugate D E) (h' : Conjugate E F) :
    Conjugate D F := by
  rcases h with rfl|rfl <;> rcases h' with rfl|rfl <;> simp [Conjugate]

private lemma area_transpose (D : YoungDiagram) : D.transpose.cells.card=D.cells.card := by simp [transpose]

private lemma walks_transpose (k : ℕ) (D : YoungDiagram) : walks down k D.transpose=walks down k D := by
  induction k generalizing D with
  | zero => rfl
  | succ k ih =>
    have eq : down D.transpose = (down D).image transpose := by
      ext E;rw [mem_down,mem_image]
      constructor
      · rintro ⟨le,sz⟩
        exact ⟨E.transpose,mem_down.mpr ⟨by simpa using YoungDiagram.transpose_mono le,
          by simpa only [area_transpose] using sz⟩,transpose_transpose _⟩
      · rintro ⟨F,hF,rfl⟩
        exact ⟨YoungDiagram.transpose_mono (mem_down.mp hF).1,by simpa only [area_transpose] using (mem_down.mp hF).2⟩
    rw [walks,eq,sum_image (fun _ _ _ _ h => transpose_eq_iff.mp h),walks]
    exact sum_congr rfl fun E _ => ih E

private lemma corner_test (P : YoungDiagram) (s : Finset (ℕ×ℕ))
    (inside : s ⊆ P.cells) (top : ∀ p ∈ P.cells, ∃ z ∈ s, p ≤ z) (D : YoungDiagram) :
    P ≤ D ↔ s ⊆ D.cells := by
  constructor
  · intro le;exact inside.trans le
  · intro sub p hp;obtain ⟨z,hz,le⟩ := top p hp;exact D.isLowerSet le (sub hz)

private lemma square_le (D : YoungDiagram) : square ≤ D ↔ (1,1) ∈ D := by
  simpa only [singleton_subset_iff,mem_cells] using corner_test square {(1,1)} (by decide) (by decide) D

private lemma cross_le (D : YoungDiagram) : cross ≤ D ↔ (0,2) ∈ D ∧ (2,0) ∈ D := by
  simpa only [insert_subset_iff,singleton_subset_iff,mem_cells] using corner_test cross {(0,2),(2,0)} (by decide) (by decide) D

private lemma long_le (D : YoungDiagram) : longHook ≤ D ↔ (0,3) ∈ D ∧ (2,0) ∈ D := by
  simpa only [insert_subset_iff,singleton_subset_iff,mem_cells] using corner_test longHook {(0,3),(2,0)} (by decide) (by decide) D

private lemma tall_le (D : YoungDiagram) : tallHook ≤ D ↔ (0,2) ∈ D ∧ (3,0) ∈ D := by
  simpa only [insert_subset_iff,singleton_subset_iff,mem_cells] using corner_test tallHook {(0,2),(3,0)} (by decide) (by decide) D

private lemma hook_form {D : YoungDiagram} (pos : 0 < D.cells.card) (no : ¬square ≤ D) :
    ∃ a b, D=hook a b := by
  obtain ⟨⟨u,v⟩,hv⟩ := card_pos.mp pos
  have origin : (0,0) ∈ D := D.up_left_mem (Nat.zero_le u) (Nat.zero_le v) hv
  have row := mem_iff_lt_rowLen.mp origin
  have col := mem_iff_lt_colLen.mp origin
  refine ⟨D.rowLen 0-1,D.colLen 0-1,?_⟩
  apply SetLike.ext; rintro ⟨i,j⟩
  rw [hook_mem]
  constructor
  · intro h
    by_cases hi : i=0
    · subst i; exact Or.inl ⟨rfl,by have := mem_iff_lt_rowLen.mp h;omega⟩
    have hj : j=0 := by
      by_contra z
      exact no ((square_le D).mpr (D.up_left_mem (show 1 ≤ i by omega) (show 1 ≤ j by omega) h))
    subst j;exact Or.inr ⟨rfl,by have := mem_iff_lt_colLen.mp h;omega⟩
  · rintro (⟨rfl,jh⟩|⟨rfl,ih⟩)
    · apply mem_iff_lt_rowLen.mpr;omega
    · apply mem_iff_lt_colLen.mpr;omega

private lemma two_form {D : YoungDiagram} (no : (2,0) ∉ D) :
    D = shape (D.rowLen 1) (D.rowLen 0-D.rowLen 1) := by
  have rel := D.rowLen_anti 0 1 (by decide)
  apply SetLike.ext; rintro ⟨i,j⟩
  rw [mem_shape]
  rcases i with _|i
  · rw [mem_iff_lt_rowLen];omega
  · rcases i with _|i
    · rw [mem_iff_lt_rowLen]
      change j < D.rowLen 1 ↔ (1:ℕ)=0 ∧ _ ∨ (1:ℕ)=1 ∧ j<D.rowLen 1
      simp
    · constructor
      · intro hit;exact False.elim (no (D.up_left_mem (by omega) (Nat.zero_le j) hit))
      · omega

private lemma orient_narrow {D : YoungDiagram} (no : ¬cross ≤ D) : ∃ b d, Conjugate D (shape b d) := by
  by_cases low : (2,0) ∉ D
  · exact ⟨_,_,Or.inl (two_form low).symm⟩
  · have off : (2,0) ∉ D.transpose := by
      simpa only [mem_transpose,Prod.swap_prod_mk] using (fun h => no ((cross_le D).mpr ⟨h,not_not.mp low⟩))
    exact ⟨_,_,Or.inr (two_form off).symm⟩

private lemma shape_words (k b d : ℕ) : walks down k (shape b d) = words k b d := by
  induction k generalizing b d with
  | zero => rfl
  | succ k ih => simp only [two_step,words,ih]

private lemma narrow_separate {D E : YoungDiagram} (area : D.cells.card=E.cells.card)
    (profile : ∀ k, walks down k D=walks down k E) (no : ¬cross ≤ D) : Conjugate D E := by
  obtain ⟨b,d,orient⟩ := orient_narrow no
  obtain ⟨B,e,orient'⟩ := orient_narrow (fun hi => no ((recognized area profile).2.1.mpr hi))
  have transfer {X Y : YoungDiagram} (c : Conjugate X Y) :
      Y.cells.card=X.cells.card ∧ ∀ k, walks down k Y=walks down k X := by
    rcases c with rfl|rfl <;> simp [area_transpose,walks_transpose]
  have h := transfer orient
  have h' := transfer orient'
  have sz := h.1.trans (area.trans h'.1.symm)
  simp only [shape_size] at sz
  have eq (k) : words k b d = words k B e := by
    rw [←shape_words,←shape_words];exact (h.2 k).trans ((profile k).trans (h'.2 k).symm)
  apply conjugate_trans orient
  apply fun mid => conjugate_trans mid (conjugate_symm orient')
  have domino : shape 1 0=(shape 0 2).transpose := by
    apply SetLike.ext; rintro ⟨i,j⟩
    simp only [mem_transpose,Prod.swap_prod_mk,mem_shape];omega
  rcases separate sz (fun k _ => eq k) with ⟨rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · exact Or.inl rfl
  · exact Or.inr domino
  · exact Or.inr (by rw [domino,transpose_transpose])

private lemma fits_three {D : YoungDiagram} (yes : cross ≤ D) (no : ¬(longHook ≤ D ∨ tallHook ≤ D)) :
    D ≤ rect 3 3 := by
  obtain ⟨w,h⟩ := (cross_le D).mp yes
  rintro ⟨i,j⟩ hi
  apply rect_mem.mpr
  constructor
  · by_contra! big
    exact no (Or.inr ((tall_le D).mpr ⟨w,D.up_left_mem big (Nat.zero_le _) hi⟩))
  · by_contra! big
    exact no (Or.inl ((long_le D).mpr ⟨D.up_left_mem (Nat.zero_le _) big hi,h⟩))

private lemma three_separate {D E : YoungDiagram} (d : D ≤ rect 3 3) (e : E ≤ rect 3 3)
    (x : cross ≤ D) (y : cross ≤ E) (size : D.cells.card=E.cells.card) : Conjugate D E := by
  let L := (((rect 3 3).cells \ cross.cells).powerset.image (fun s => pack (cross.cells ∪ s))).filter (cross ≤ ·)
  have mem {S : YoungDiagram} (le : S ≤ rect 3 3) (yes : cross ≤ S) : S ∈ L :=
    mem_filter.mpr ⟨mem_image.mpr ⟨S.cells \ cross.cells,mem_powerset.mpr (sdiff_subset_sdiff_left cross.cells le),
      by rw [union_sdiff_of_subset yes,pack_cells]⟩,yes⟩
  have check : ∀ A ∈ L, ∀ B ∈ L, A.cells.card=B.cells.card → B=A ∨ B=A.transpose := by
    dsimp only [L];decide
  exact check D (mem d x) E (mem e y) size

private lemma hook_separate {D E : YoungDiagram} (area : D.cells.card=E.cells.card)
    (profile : ∀ k, walks down k D=walks down k E) (no : ¬square ≤ D) : Conjugate D E := by
  by_cases zero : D.cells.card=0
  · have d := card_eq_zero.mp zero
    have e := card_eq_zero.mp (area.symm.trans zero)
    exact Or.inl (YoungDiagram.ext (e.trans d.symm))
  have noE : ¬ square ≤ E := fun hi => no ((recognized area profile).1.mpr hi)
  obtain ⟨a,b,rfl⟩ := hook_form (Nat.pos_of_ne_zero zero) no
  obtain ⟨c,d,rfl⟩ := hook_form (by omega) noE
  rcases hook_reconstruct a b c d area profile with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (hook_swap _ _).symm

private def Rich (D : YoungDiagram) := (1,1)∈D ∧ (0,2)∈D ∧ (2,0)∈D ∧ ((0,3)∈D ∨ (3,0)∈D)

private lemma rich_of {D : YoungDiagram} (s : square ≤ D) (c : cross ≤ D)
    (l : longHook ≤ D ∨ tallHook ≤ D) : Rich D := by
  obtain ⟨x,y⟩ := (cross_le _).mp c
  exact ⟨(square_le _).mp s,x,y,l.elim (fun h => Or.inl ((long_le _).mp h).1)
    (fun h => Or.inr ((tall_le _).mp h).2)⟩

theorem separate_or_rich {D E : YoungDiagram} (area : D.cells.card=E.cells.card)
    (profile : ∀ k, walks down k D=walks down k E) : Conjugate D E ∨ (Rich D ∧ Rich E) := by
  obtain ⟨sq,cr,_,lo⟩ := recognized area profile
  by_cases s : square ≤ D
  · by_cases c : cross ≤ D
    · by_cases l : longHook ≤ D ∨ tallHook ≤ D
      · exact Or.inr ⟨rich_of s c l,rich_of (sq.mp s) (cr.mp c) (lo.mp l)⟩
      · exact Or.inl (three_separate (fits_three c l) (fits_three (cr.mp c) (fun h => l (lo.mpr h))) c (cr.mp c) area)
    · exact Or.inl (narrow_separate area profile c)
  · exact Or.inl (hook_separate area profile s)

/-- At least one of the two remaining shapes has Durfee size two. -/
def H1 : Prop :=
  let g (D : YoungDiagram) (k : ℕ) :=
    {c : Fin (k+1) → YoungDiagram | c 0=D ∧ ∀ i : Fin k,
      c i.succ ≤ c i.castSucc ∧ (c i.castSucc).cells.card=(c i.succ).cells.card+1}.ncard
  let rich (D : YoungDiagram) := (1,1)∈D ∧ (0,2)∈D ∧ (2,0)∈D ∧ ((0,3)∈D ∨ (3,0)∈D)
  ∀ n (D E : YoungDiagram), D.cells.card=n → E.cells.card=n → 2≤g D 1 → 2≤g E 1 →
    rich D → rich E → ((2,2)∉D ∨ (2,2)∉E) → (∀ k≤n, g D k=g E k) → E=D ∨ E=D.transpose

/-- Both remaining shapes contain the three-by-three square. -/
def H2 : Prop :=
  let g (D : YoungDiagram) (k : ℕ) :=
    {c : Fin (k+1) → YoungDiagram | c 0=D ∧ ∀ i : Fin k,
      c i.succ ≤ c i.castSucc ∧ (c i.castSucc).cells.card=(c i.succ).cells.card+1}.ncard
  let rich (D : YoungDiagram) := (1,1)∈D ∧ (0,2)∈D ∧ (2,0)∈D ∧ ((0,3)∈D ∨ (3,0)∈D)
  ∀ n (D E : YoungDiagram), D.cells.card=n → E.cells.card=n → 2≤g D 1 → 2≤g E 1 →
    rich D → rich E → ((2,2)∈D ∧ (2,2)∈E) → (∀ k≤n, g D k=g E k) → E=D ∨ E=D.transpose

theorem main : H1 → H2 → OMA.R_mo_444983_R1.H3 := by
  intro h₁ h₂ n D E hd he d e code
  have p := decode hd he code
  rcases separate_or_rich (hd.trans he.symm) p with done|⟨rd,re⟩
  · exact done
  have same (k) (_ : k ≤ n) : census D k=census E k := by simpa only [census_eq] using p k
  by_cases both : (2,2)∈D ∧ (2,2)∈E
  · exact h₂ n D E hd he d e rd re both same
  · exact h₁ n D E hd he d e rd re (by tauto) same

end OMA.R_mo_444983_R1_H3_R1
