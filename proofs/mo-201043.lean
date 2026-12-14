import OMAStatements.S_mo_201043
import Mathlib

namespace T201043
open OMA.S_mo_201043

def rect (x w : ℕ) : Finset Cell :=
  ((Finset.range w).product (Finset.range w)).image (fun p => ((x+p.1 : ℕ), (p.2 : ℤ)))
def piece := rect 6 3 ∪ rect 15 4 ∪ rect 0 6

def code (p : Cell) : ZMod 122 := 4 * (p.1 : ZMod 122) - 15 * (p.2 : ZMod 122)
def act (b : Bool) (p : Cell) : Cell := if b then (14,5) - p else p

def ids := Fin 2 × Fin 61

lemma test : ∀ r : ZMod 122, ∃! i : Bool × {p // p ∈ piece}, code (act i.1 i.2.val) = r := by
  let f : Bool × {p // p ∈ piece} → ZMod 122 := fun i => code (act i.1 i.2.val)
  have full : Finset.univ.image f = Finset.univ := by decide +kernel
  have hf : Function.Bijective f := by
    apply (Fintype.bijective_iff_surjective_and_card f).2
    refine ⟨?_, by decide +kernel⟩
    intro y
    have hy : y ∈ Finset.univ.image f := full ▸ Finset.mem_univ y
    obtain ⟨z,_,hz⟩ := Finset.mem_image.mp hy
    exact ⟨z,hz⟩
  intro r
  obtain ⟨i,hi⟩ := hf.2 r
  exact ⟨i,hi,fun j hj => hf.1 (hj.trans hi.symm)⟩

lemma rect_eq (x w : ℕ) : (rect x w : Set Cell) = squareCells w (x,0) := by
  ext ⟨i,j⟩
  simp only [rect, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product, Finset.mem_range, squareCells, Set.mem_setOf_eq]
  constructor
  · rintro ⟨⟨u,v⟩, huv, h⟩
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    have hv := Finset.mem_product.mp huv
    have ha := Finset.mem_range.mp hv.1
    have hb := Finset.mem_range.mp hv.2
    push_cast at h₁
    omega
  · intro h
    have hi : 0 ≤ i - (x : ℤ) := by omega
    have hj : 0 ≤ j := by omega
    have hix : ((i - (x : ℤ)).toNat : ℤ) = i - (x : ℤ) := by
      rw [Int.toNat_of_nonneg hi]
    have hjx : (j.toNat : ℤ) = j := by
      rw [Int.toNat_of_nonneg hj]
    refine ⟨⟨(i-x).toNat,j.toNat⟩, ?_, ?_⟩
    · apply Finset.mem_product.mpr
      constructor <;> apply Finset.mem_range.mpr <;> dsimp <;> omega
    · apply Prod.ext
      · dsimp
        omega
      · dsimp
        omega

lemma three : ThreeSquares 3 4 6 (piece : Set Cell) := by
  refine ⟨(6,0),(15,0),(0,0), ?_, ?_, ?_, ?_⟩
  · apply Set.disjoint_left.mpr
    intro p h k
    simp [squareCells] at h k
    omega
  · apply Set.disjoint_left.mpr
    intro p h k
    simp [squareCells] at h k
    omega
  · apply Set.disjoint_left.mpr
    intro p h k
    simp [squareCells] at h k
    omega
  · simp only [piece, Finset.coe_union]
    rw [rect_eq, rect_eq, rect_eq]
    norm_num

lemma addcode (u v : Cell) : code (u + v) = code u + code v := by
  simp [code, Prod.fst_add, Prod.snd_add]
  ring
lemma subcode (u v : Cell) : code (u - v) = code u - code v := by
  simp [code, Prod.fst_sub, Prod.snd_sub]
  ring

def tile (u : Cell) (b : Bool) := (fun p => u + act b p) '' (piece : Set Cell)

lemma tiling : TilesPlane (piece : Set Cell) := by
  refine ⟨{s | ∃ u b, code u = 0 ∧ s = tile u b}, ?_, ?_⟩
  · rintro s ⟨u,b,hu,rfl⟩
    cases b
    · refine ⟨u,false,false,false,?_⟩
      rfl
    · refine ⟨u+(14,5),false,true,true,?_⟩
      unfold tile
      congr 1
      funext p
      ext <;> dsimp [act, orientCell] <;> ring
  · intro p
    obtain ⟨⟨b,⟨q,hq⟩⟩, h, uniq⟩ := test (code p)
    change code (act b q) = code p at h
    let u := p - act b q
    refine ⟨tile u b, ⟨⟨u,b,?_,rfl⟩, ⟨q,hq,?_⟩⟩, ?_⟩
    · simp [u, subcode, h]
    · simp [u]
    · rintro s ⟨⟨v,d,hv,rfl⟩, ⟨t,ht,e⟩⟩
      change v + act d t = p at e
      have hh := congrArg code e
      rw [addcode,hv,zero_add] at hh
      have eq := uniq (d,⟨t,ht⟩) hh
      have hd := congrArg Prod.fst eq
      have ht' := congrArg (fun z : Bool × {p // p ∈ piece} => z.2.val) eq
      change d = b at hd
      change t = q at ht'
      subst d
      subst t
      have he : v = u := by simp [u, ← e]
      rw [he]

end T201043

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_201043.main) := by
  intro H
  have h := H 3 4 6 (by decide) (by decide) (by decide) ⟨_, T201043.three, T201043.tiling⟩
  rcases h with h | ⟨l,m,hl,he⟩
  · omega
  · simp at hl
    rcases hl with h|h|h|h|h|h|h <;> obtain ⟨rfl,rfl⟩ := h <;> norm_num at he
