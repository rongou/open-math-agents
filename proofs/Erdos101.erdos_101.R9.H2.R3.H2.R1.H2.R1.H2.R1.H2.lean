import OMAReductions.R_Erdos101_erdos_101_R9_H2_R3_H2_R1_H2_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Combinatorics.SimpleGraph.Triangle.Tripartite

-- Step Erdos101.erdos_101.R9.H2.R3.H2.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction Erdos101.erdos_101.R9.H2.R3.H2.R1.H2.R1.H2.R1
-- Credit: @YevhenDiachenko0 (retargeted copy; the proof itself is the merged main proof cited below)
-- H2 has the same text as hypothesis H2 of reduction Erdos101.erdos_101.R9.H2.R3.H2.R1.H2.R1.H2.R2, proved on main.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos101.erdos_101.R9.H2.R3.H2.R1.H2.R1.H2.R2.H2.lean

open Finset SimpleGraph SimpleGraph.TripartiteFromTriangles
open scoped Classical

private lemma line_unique {p q l k : ℝ × ℝ} (hne : p ≠ q)
    (hp : p.2 = l.1*p.1+l.2) (hq : q.2 = l.1*q.1+l.2)
    (hp' : p.2 = k.1*p.1+k.2) (hq' : q.2 = k.1*q.1+k.2) : l = k := by
  have hx : p.1 ≠ q.1 := fun e => hne (Prod.ext e (by rw [hp,hq,e]))
  have h : (l.1-k.1)*(p.1-q.1) = 0 := by nlinarith only [hp,hq,hp',hq']
  have hm := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hx))
  exact Prod.ext hm (by rw [hm] at hp; linarith)

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R3_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro η hη
  let κ := triangleRemovalBound (η / 9)
  have hk : 0 < κ := triangleRemovalBound_pos (by positivity)
  obtain ⟨N,hN⟩ := exists_nat_gt (4 / κ)
  refine ⟨κ,hk,N,?_⟩
  intro S L D
  dsimp only
  intro hn four one dense
  let onL := fun (l p : ℝ × ℝ) => p.2 = l.1*p.1+l.2
  have triples (l : L) : ∃ t : S × S × S,
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
      ∀ p ∈ ({t.1,t.2.1,t.2.2} : Finset S), p.val.1 ∉ D ∧ onL l p := by
    let F := S.filter (onL l)
    have hs := F.card_filter_add_card_filter_not (fun p => p.1 ∈ D)
    have h1 : (F.filter (fun p => p.1 ∈ D)).card = 1 := by
      simpa [F,onL,filter_filter,and_comm] using one l l.property
    have h4 : F.card = 4 := four l l.property
    have h3 : (F.filter (fun p => p.1 ∉ D)).card = 3 := by omega
    obtain ⟨a,b,c,hab,hac,hbc,he⟩ := card_eq_three.mp h3
    have good (p) (hp : p ∈ ({a,b,c} : Finset (ℝ × ℝ))) :
        p ∈ S ∧ p.1 ∉ D ∧ onL l p := by
      rw [← he] at hp
      obtain ⟨hf,hd⟩ := mem_filter.mp hp
      exact ⟨(mem_filter.mp hf).1,hd,(mem_filter.mp hf).2⟩
    have ha := good a (by simp)
    have hb := good b (by simp)
    have hc := good c (by simp)
    refine ⟨(⟨a,ha.1⟩,⟨b,hb.1⟩,⟨c,hc.1⟩),fun e => hab (congrArg Subtype.val e),
      fun e => hac (congrArg Subtype.val e),fun e => hbc (congrArg Subtype.val e),?_⟩
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ha.2
    · exact hb.2
    · exact hc.2
  choose f h₁ h₂ h₃ good using triples
  have A (l : L) := good l (f l).1 (by simp)
  have B (l : L) := good l (f l).2.1 (by simp)
  have C (l : L) := good l (f l).2.2 (by simp)
  have uniq {l k : L} {a b : S} (h : a ≠ b)
      (ha : onL l a) (hb : onL l b) (ha' : onL k a) (hb' : onL k b) : l = k :=
    Subtype.ext (line_unique (fun e => h (Subtype.ext e)) ha hb ha' hb')
  let T := univ.image f
  have decode {t} (ht : t ∈ T) : ∃ l, f l = t := by simpa [T] using ht
  have pairAB {l k : L} (e : (f l).1 = (f k).1) (d : (f l).2.1 = (f k).2.1) : l = k :=
    uniq (h₁ l) (A l).2 (B l).2 (e.symm ▸ (A k).2) (d.symm ▸ (B k).2)
  have inj : Function.Injective f := fun l k e => pairAB (congrArg Prod.fst e)
    (congrArg (fun t => t.2.1) e)
  letI : ExplicitDisjoint T := by
    constructor
    · intro a b c a' h h'
      obtain ⟨l,e⟩ := decode h
      obtain ⟨k,d⟩ := decode h'
      have hl := B l
      have hm := C l
      have hl' := B k
      have hm' := C k
      have ne := h₃ l
      rw [e] at hl hm ne
      rw [d] at hl' hm'
      obtain rfl := uniq ne hl.2 hm.2 hl'.2 hm'.2
      exact congrArg Prod.fst (e.symm.trans d)
    · intro a b c b' h h'
      obtain ⟨l,e⟩ := decode h
      obtain ⟨k,d⟩ := decode h'
      have hl := A l
      have hm := C l
      have hl' := A k
      have hm' := C k
      have ne := h₂ l
      rw [e] at hl hm ne
      rw [d] at hl' hm'
      obtain rfl := uniq ne hl.2 hm.2 hl'.2 hm'.2
      exact congrArg (fun t : S × S × S => t.2.1) (e.symm.trans d)
    · intro a b c c' h h'
      obtain ⟨l,e⟩ := decode h
      obtain ⟨k,d⟩ := decode h'
      obtain rfl := pairAB (l := l) (k := k) (by rw [e,d]) (by rw [e,d])
      exact congrArg (fun t : S × S × S => t.2.2) (e.symm.trans d)
  have hT : T.card = L.card := by simp [T,card_image_of_injective _ inj]
  have hfar : (graph T).FarFromTriangleFree (η / 9) := by
    apply farFromTriangleFree
    rw [hT]
    push_cast
    simp only [Fintype.card_coe]
    linarith only [dense]
  let W := (Finset.univ : Finset (S × S × S)).filter fun t =>
    (∃ z, (t.1, t.2.1, z) ∈ T) ∧ (∃ y, (t.1, y, t.2.2) ∈ T) ∧ (∃ x, (x, t.2.1, t.2.2) ∈ T)
  have hcl : (graph T).cliqueFinset 3 ⊆ W.map toTriangle := by
    intro s hs
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := SimpleGraph.is3Clique_iff.mp (mem_cliqueFinset_iff.mp hs)
    obtain ⟨a, b, d, he, hab, had, hbd⟩ := graph_triple hxy hxz hyz
    refine Finset.mem_map.mpr ⟨(a, b, d), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Graph.in₀₁_iff.mp hab, Graph.in₀₂_iff.mp had, Graph.in₁₂_iff.mp hbd⟩, ?_⟩
    ext v
    simpa only [toTriangle_apply, Finset.mem_insert, Finset.mem_singleton] using
      (Finset.ext_iff.mp he v)
  have hlower : κ * (3 * (S.card : ℝ)) ^ 3 ≤ W.card := by
    have hle := hfar.le_card_cliqueFinset
    have hcard : ((graph T).cliqueFinset 3).card ≤ W.card := by
      simpa using Finset.card_le_card hcl
    calc
      _ = triangleRemovalBound (η / 9) * (Fintype.card (S ⊕ S ⊕ S) : ℝ) ^ 3 := by
        have hsize : (Fintype.card (S ⊕ S ⊕ S) : ℝ) = 3 * S.card := by
          simp only [Fintype.card_sum, Fintype.card_coe, Nat.cast_add]
          ring
        rw [hsize]
      _ ≤ ((graph T).cliqueFinset 3).card := hle
      _ ≤ _ := Nat.cast_le.mpr hcard
  let flat (t : S × S × S) :=
    (t.2.1.val.1-t.1.val.1)*(t.2.2.val.2-t.1.val.2) =
    (t.2.2.val.1-t.1.val.1)*(t.2.1.val.2-t.1.val.2)
  have side {a b c : S} (h : (a,b,c) ∈ W) :
      ∃ l : L, a ≠ b ∧ onL l a ∧ onL l b := by
    obtain ⟨z,hz⟩ := (mem_filter.mp h).2.1
    obtain ⟨l,e⟩ := decode hz
    have ha := A l
    have hb := B l
    have ne := h₁ l
    rw [e] at ha hb ne
    exact ⟨l,ne,ha.2,hb.2⟩
  let E := W.filter flat
  have hflat : E.card ≤ 4*S.card^2 := by
    let pair := fun t : S × S × S => (t.1,t.2.1)
    have h := card_le_mul_card_image_of_maps_to (s := E) (t := univ)
      (f := pair) (fun _ _ => mem_univ _) 4
    suffices hf : ∀ q ∈ (univ : Finset (S × S)), (E.filter (fun t => pair t = q)).card ≤ 4 by
      simpa [Fintype.card_prod,pow_two] using h hf
    rintro ⟨a,b⟩ _
    let V := E.filter fun t => pair t = (a,b)
    change V.card ≤ 4
    by_cases hv : V.Nonempty
    · obtain ⟨⟨x,y,z⟩,ht⟩ := hv
      obtain ⟨he,hp⟩ := mem_filter.mp ht
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hp
      obtain ⟨l,ne,ha,hb⟩ := side (mem_filter.mp he).1
      rw [← four l l.property]
      apply card_le_card_of_injOn (fun t : S × S × S => t.2.2.val)
      · rintro ⟨p,q,r⟩ ht
        change (p,q,r) ∈ E.filter (fun t => pair t = _) at ht
        obtain ⟨hmember,hcoords⟩ := mem_filter.mp ht
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj hcoords
        have hf : flat (p,q,r) := (mem_filter.mp (show (p,q,r) ∈ E from hmember)).2
        change (q.val.1-p.val.1)*(r.val.2-p.val.2) =
          (r.val.1-p.val.1)*(q.val.2-p.val.2) at hf
        change p.val.2 = l.val.1*p.val.1+l.val.2 at ha
        change q.val.2 = l.val.1*q.val.1+l.val.2 at hb
        have hx : q.val.1 ≠ p.val.1 := fun e => ne (Subtype.ext (Prod.ext e.symm (by rw [ha,hb,e])))
        refine mem_filter.mpr ⟨r.property,?_⟩
        rw [ha,hb] at hf
        have hh : (q.val.1-p.val.1)*(r.val.2-(l.val.1*r.val.1+l.val.2)) = 0 := by
          nlinarith only [hf]
        exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hx))
      · rintro ⟨p,q,r⟩ ht ⟨u,v,w⟩ ht' eq
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj ((mem_filter.mp ht).2.trans (mem_filter.mp ht').2.symm)
        exact congrArg (fun s => (p,q,s)) (Subtype.ext eq)
    · simp [not_nonempty_iff_eq_empty.mp hv]
  let U := S.filter fun p => p.1 ∉ D
  let linked := fun p q : ℝ × ℝ => ∃ l ∈ L, onL l p ∧ onL l q
  let corners := (U ×ˢ (U ×ˢ U)).filter fun z => linked z.1 z.2.1 ∧ linked z.1 z.2.2 ∧ linked z.2.1 z.2.2 ∧
    (z.2.1.1-z.1.1)*(z.2.2.2-z.1.2) ≠ (z.2.2.1-z.1.1)*(z.2.1.2-z.1.2)
  change κ * (S.card : ℝ)^3 < corners.card
  have hnon : (W.filter (fun t => ¬ flat t)).card ≤ corners.card := by
    apply card_le_card_of_injOn (fun t : S × S × S => (t.1.val,t.2.1.val,t.2.2.val))
    · rintro ⟨a,b,c⟩ ht
      obtain ⟨hw,hf⟩ := mem_filter.mp ht
      obtain ⟨⟨z,hz⟩,⟨y,hy⟩,⟨x,hx⟩⟩ := (mem_filter.mp hw).2
      obtain ⟨l,e⟩ := decode hz
      obtain ⟨k,d⟩ := decode hy
      obtain ⟨j,g⟩ := decode hx
      have ha := A l
      have hb := B l
      have ha' := A k
      have hc := C k
      have hb' := B j
      have hc' := C j
      rw [e] at ha hb
      rw [d] at ha' hc
      rw [g] at hb' hc'
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨a.property,ha.1⟩,
        mem_product.mpr ⟨mem_filter.mpr ⟨b.property,hb.1⟩,mem_filter.mpr ⟨c.property,hc.1⟩⟩⟩,
        ⟨l,l.property,ha.2,hb.2⟩,⟨k,k.property,ha'.2,hc.2⟩,⟨j,j.property,hb'.2,hc'.2⟩,hf⟩
    · rintro ⟨a,b,c⟩ _ ⟨x,y,z⟩ _ e
      simpa using e
  have hsum := W.card_filter_add_card_filter_not flat
  have hcount : W.card ≤ 4*S.card^2 + corners.card := hsum ▸ Nat.add_le_add hflat hnon
  have hlarge : 4 < κ * (S.card : ℝ) := by
    have := (div_lt_iff₀ hk).mp (hN.trans_le (Nat.cast_le.mpr hn))
    linarith
  have hs : 0 < (S.card : ℝ) := by by_contra! h; nlinarith [mul_nonpos_of_nonneg_of_nonpos hk.le h]
  have herr := mul_lt_mul_of_pos_right hlarge (sq_pos_of_pos hs)
  have hcount' : (W.card : ℝ) ≤ 4*(S.card : ℝ)^2 + corners.card := by exact_mod_cast hcount
  nlinarith only [hlower,herr,hcount',mul_pos hk (pow_pos hs 3)]
