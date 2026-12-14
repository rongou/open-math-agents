import OMAStatements.S_mo_404393
import Mathlib

namespace OMA.W2660
open OMA.S_mo_404393

def U (lines : List Line) : Set (ℝ × ℝ) := { p | ∀ L ∈ lines, L.a * p.1 + L.b * p.2 ≠ L.c }

def img (pg : PolyPiece × FoliationIso) : Set (ℝ × ℝ) :=
  { q | ∃ p, p ∈ pg.1.set ∧ pg.2.apply p = q }

def Sep (lines : List Line) (A B : Set (ℝ × ℝ)) : Prop := ∀ p ∈ U lines, p ∈ A → p ∉ B

theorem Sep.symm {l : List Line} {A B : Set (ℝ × ℝ)} (h : Sep l A B) : Sep l B A :=
  fun p hp hB hA => h p hp hA hB

def ED (ot : Bool) (X Y : Set (ℝ × ℝ)) : Prop :=
  ∃ (pieces : List (PolyPiece × FoliationIso)) (lines : List Line),
    (ot = true → ∀ pg ∈ pieces, pg.2.sign = 1) ∧
    (∀ p ∈ U lines, p ∈ X ↔ ∃ pg ∈ pieces, p ∈ pg.1.set) ∧
    pieces.Pairwise (fun a b => Sep lines a.1.set b.1.set) ∧
    (∀ q ∈ U lines, q ∈ Y ↔ ∃ pg ∈ pieces, q ∈ img pg) ∧
    pieces.Pairwise (fun a b => Sep lines (img a) (img b))

theorem eq_iff (ot : Bool) (X Y : Set (ℝ × ℝ)) : Equidecomp ot X Y ↔ ED ot X Y := by
  constructor
  · rintro ⟨pc, ln, h1, h2, h3, h4, h5⟩
    refine ⟨pc, ln, h1, h2, ?_, h4, ?_⟩
    · exact List.pairwise_iff_getElem.mpr (fun i j hi hj hij => h3 i j hi hj (ne_of_lt hij))
    · exact List.pairwise_iff_getElem.mpr (fun i j hi hj hij => h5 i j hi hj (ne_of_lt hij))
  · rintro ⟨pc, ln, h1, h2, h3, h4, h5⟩
    refine ⟨pc, ln, h1, h2, ?_, h4, ?_⟩
    · intro i j hi hj hij
      rcases lt_or_gt_of_ne hij with h | h
      · exact List.pairwise_iff_getElem.mp h3 i j hi hj h
      · exact (List.pairwise_iff_getElem.mp h3 j i hj hi h).symm
    · intro i j hi hj hij
      rcases lt_or_gt_of_ne hij with h | h
      · exact List.pairwise_iff_getElem.mp h5 i j hi hj h
      · exact (List.pairwise_iff_getElem.mp h5 j i hj hi h).symm

def inv (g : FoliationIso) : FoliationIso :=
  ⟨g.sign, g.hsign, -(g.sign : ℝ) * g.tx, -(g.sign : ℝ) * g.ty⟩

theorem sq (g : FoliationIso) : (g.sign : ℝ) * (g.sign : ℝ) = 1 := by
  rcases g.hsign with h | h <;> simp [h]

theorem inv_apply (g : FoliationIso) (p : ℝ × ℝ) : (inv g).apply (g.apply p) = p := by
  have := sq g
  apply Prod.ext
  · simp only [inv, FoliationIso.apply]; linear_combination (p.1) * this
  · simp only [inv, FoliationIso.apply]; linear_combination (p.2) * this

theorem apply_inv (g : FoliationIso) (p : ℝ × ℝ) : g.apply ((inv g).apply p) = p := by
  have := sq g
  apply Prod.ext
  · simp only [inv, FoliationIso.apply]; linear_combination (p.1 - g.tx) * this
  · simp only [inv, FoliationIso.apply]; linear_combination (p.2 - g.ty) * this

def comp (h g : FoliationIso) : FoliationIso :=
  ⟨h.sign * g.sign, by rcases h.hsign with a | a <;> rcases g.hsign with b | b <;> simp [a, b],
    (h.sign : ℝ) * g.tx + h.tx, (h.sign : ℝ) * g.ty + h.ty⟩

theorem comp_apply (h g : FoliationIso) (p : ℝ × ℝ) :
    (comp h g).apply p = h.apply (g.apply p) := by
  apply Prod.ext <;> simp only [comp, FoliationIso.apply] <;> push_cast <;> ring

def pullH (g : FoliationIso) (hp : HalfPlane) : HalfPlane :=
  ⟨hp.a * g.sign, hp.b * g.sign, hp.c - hp.a * g.tx - hp.b * g.ty⟩

def pull (g : FoliationIso) (P : PolyPiece) : PolyPiece := P.map (pullH g)

theorem mem_pull {g : FoliationIso} {P : PolyPiece} {p : ℝ × ℝ} :
    p ∈ (pull g P).set ↔ g.apply p ∈ P.set := by
  simp only [PolyPiece.set, pull, Set.mem_ofPred_eq, List.forall_mem_map, pullH,
    FoliationIso.apply]
  constructor <;> intro H h hh <;> have := H h hh <;> linarith

theorem mem_append_set {P Q : PolyPiece} {p : ℝ × ℝ} :
    p ∈ PolyPiece.set (P ++ Q) ↔ p ∈ P.set ∧ p ∈ Q.set := by
  simp [PolyPiece.set, List.mem_append, or_imp, forall_and]

theorem mem_img_iff {pg : PolyPiece × FoliationIso} {q : ℝ × ℝ} :
    q ∈ img pg ↔ (inv pg.2).apply q ∈ pg.1.set := by
  constructor
  · rintro ⟨p, hp, rfl⟩; rw [inv_apply]; exact hp
  · intro h; exact ⟨_, h, apply_inv _ _⟩

def pullL (g : FoliationIso) (L : Line) : Line :=
  ⟨L.a * g.sign, L.b * g.sign, L.c - L.a * g.tx - L.b * g.ty, by
    have hs : (g.sign : ℝ) ≠ 0 := by rcases g.hsign with h | h <;> simp [h]
    rcases L.nondeg with h | h
    · left; exact mul_ne_zero h hs
    · right; exact mul_ne_zero h hs⟩

theorem off_pull (g : FoliationIso) (L : Line) (p : ℝ × ℝ) :
    (pullL g L).a * p.1 + (pullL g L).b * p.2 ≠ (pullL g L).c ↔
      L.a * (g.apply p).1 + L.b * (g.apply p).2 ≠ L.c := by
  simp only [pullL, FoliationIso.apply]
  constructor <;> intro H h <;> apply H <;> linarith

theorem U_append {l1 l2 : List Line} {p : ℝ × ℝ} :
    p ∈ U (l1 ++ l2) ↔ p ∈ U l1 ∧ p ∈ U l2 := by
  simp [U, List.mem_append, or_imp, forall_and]

theorem U_pull {l : List Line} {g : FoliationIso} {p : ℝ × ℝ}
    (hp : p ∈ U (l.map (pullL g))) : g.apply p ∈ U l :=
  fun L hL => (off_pull g L p).mp (hp _ (List.mem_map_of_mem hL))

theorem U_flat {α : Type} {pc : List α} {F : α → List Line} {p : ℝ × ℝ} {a : α}
    (hp : p ∈ U (pc.flatMap F)) (ha : a ∈ pc) : p ∈ U (F a) :=
  fun L hL => hp L (List.mem_flatMap.mpr ⟨a, ha, hL⟩)

def flp (pg : PolyPiece × FoliationIso) : PolyPiece × FoliationIso :=
  (pull (inv pg.2) pg.1, inv pg.2)

theorem flp_src (pg : PolyPiece × FoliationIso) : (flp pg).1.set = img pg := by
  ext q; rw [mem_img_iff]; exact mem_pull

theorem flp_img (pg : PolyPiece × FoliationIso) : img (flp pg) = pg.1.set := by
  ext p; constructor
  · rintro ⟨q, hq, rfl⟩; exact mem_pull.mp hq
  · intro hp
    exact ⟨pg.2.apply p, mem_pull.mpr (by rw [inv_apply]; exact hp), inv_apply _ _⟩

theorem ED.symm {ot : Bool} {X Y : Set (ℝ × ℝ)} (h : ED ot X Y) : ED ot Y X := by
  obtain ⟨pc, ln, h1, h2, h3, h4, h5⟩ := h
  refine ⟨pc.map flp, ln, ?_, ?_, ?_, ?_, ?_⟩
  · intro hot pg hpg
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hpg
    exact h1 hot a ha
  · intro q hq; rw [h4 q hq]
    constructor
    · rintro ⟨a, ha, hq'⟩
      exact ⟨flp a, List.mem_map_of_mem ha, by rw [flp_src]; exact hq'⟩
    · rintro ⟨x, hx, hq'⟩
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      exact ⟨a, ha, by rw [← flp_src]; exact hq'⟩
  · rw [List.pairwise_map]
    exact h5.imp (fun {a b} hab => by simp only [flp_src]; exact hab)
  · intro p hp; rw [h2 p hp]
    constructor
    · rintro ⟨a, ha, hq'⟩
      exact ⟨flp a, List.mem_map_of_mem ha, by rw [flp_img]; exact hq'⟩
    · rintro ⟨x, hx, hq'⟩
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      exact ⟨a, ha, by rw [← flp_img]; exact hq'⟩
  · rw [List.pairwise_map]
    exact h3.imp (fun {a b} hab => by simp only [flp_img]; exact hab)

def mk (pg qh : PolyPiece × FoliationIso) : PolyPiece × FoliationIso :=
  (pg.1 ++ pull pg.2 qh.1, comp qh.2 pg.2)

theorem mem_mk_src {pg qh : PolyPiece × FoliationIso} {p : ℝ × ℝ} :
    p ∈ (mk pg qh).1.set ↔ p ∈ pg.1.set ∧ pg.2.apply p ∈ qh.1.set :=
  mem_append_set.trans (and_congr Iff.rfl mem_pull)

theorem mem_mk_img {pg qh : PolyPiece × FoliationIso} {r : ℝ × ℝ} :
    r ∈ img (mk pg qh) ↔
      ∃ p, p ∈ pg.1.set ∧ pg.2.apply p ∈ qh.1.set ∧ qh.2.apply (pg.2.apply p) = r := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, (mem_mk_src.mp hp).1, (mem_mk_src.mp hp).2, (comp_apply _ _ _).symm⟩
  · rintro ⟨p, h1, h2, rfl⟩
    exact ⟨p, mem_mk_src.mpr ⟨h1, h2⟩, comp_apply _ _ _⟩

def tlines (pc1 pc2 : List (PolyPiece × FoliationIso)) (L1 L2 : List Line) : List Line :=
  (L1 ++ L2) ++ (pc1.flatMap (fun pg => (L1 ++ L2).map (pullL pg.2)) ++
    pc2.flatMap (fun qh => (L1 ++ L2).map (pullL (inv qh.2))))

theorem tl_a (pc1 pc2 : List (PolyPiece × FoliationIso)) (L1 L2 : List Line) :
    ∀ p ∈ U (tlines pc1 pc2 L1 L2), p ∈ U L1 ∧ p ∈ U L2 := fun p hp =>
  U_append.mp (U_append.mp hp).1

theorem tl_b (pc1 pc2 : List (PolyPiece × FoliationIso)) (L1 L2 : List Line) :
    ∀ p ∈ U (tlines pc1 pc2 L1 L2), ∀ pg ∈ pc1,
      pg.2.apply p ∈ U L1 ∧ pg.2.apply p ∈ U L2 :=
  fun p hp pg hpg => U_append.mp (U_pull (U_flat (F := fun pg => (L1 ++ L2).map (pullL pg.2))
      (U_append.mp (U_append.mp hp).2).1 hpg))

theorem tl_c (pc1 pc2 : List (PolyPiece × FoliationIso)) (L1 L2 : List Line) :
    ∀ p ∈ U (tlines pc1 pc2 L1 L2), ∀ qh ∈ pc2,
      (inv qh.2).apply p ∈ U L1 ∧ (inv qh.2).apply p ∈ U L2 :=
by
  intro p hp qh hqh
  have h0 : p ∈ U (pc1.flatMap (fun pg => (L1 ++ L2).map (pullL pg.2)) ++
    pc2.flatMap (fun qh => (L1 ++ L2).map (pullL (inv qh.2)))) :=
    ((U_append (l1 := L1 ++ L2)).mp hp).2
  have h1 : p ∈ U (pc2.flatMap (fun qh => (L1 ++ L2).map (pullL (inv qh.2)))) :=
    (U_append.mp h0).2
  have h2 : p ∈ U ((L1 ++ L2).map (pullL (inv qh.2))) :=
    U_flat (pc := pc2) (a := qh) (F := fun qh => (L1 ++ L2).map (pullL (inv qh.2))) h1 hqh
  have h3 : (inv qh.2).apply p ∈ U (L1 ++ L2) := U_pull (g := inv qh.2) (l := L1 ++ L2) h2
  exact (U_append (l1 := L1) (l2 := L2)).mp h3

theorem ED.trans {ot : Bool} {X Y Z : Set (ℝ × ℝ)} (hXY : ED ot X Y) (hYZ : ED ot Y Z) :
    ED ot X Z := by
  obtain ⟨pc1, L1, hot1, hX, hd1, hY, he1⟩ := hXY
  obtain ⟨pc2, L2, hot2, hY2, hd2, hZ, he2⟩ := hYZ
  have fa := tl_a pc1 pc2 L1 L2
  have fb := tl_b pc1 pc2 L1 L2
  have fc := tl_c pc1 pc2 L1 L2
  have hmem : ∀ x, x ∈ pc1.flatMap (fun pg => pc2.map (mk pg)) ↔
      ∃ pg ∈ pc1, ∃ qh ∈ pc2, mk pg qh = x := by
    intro x; simp [List.mem_flatMap, List.mem_map]
  refine ⟨pc1.flatMap (fun pg => pc2.map (mk pg)), tlines pc1 pc2 L1 L2, ?_, ?_, ?_, ?_, ?_⟩
  · intro hot x hx
    obtain ⟨pg, hpg, qh, hqh, rfl⟩ := (hmem x).mp hx
    have a1 := hot1 hot pg hpg
    have a2 := hot2 hot qh hqh
    simp [mk, comp, a1, a2]
  · intro p hp
    constructor
    · intro hpX
      obtain ⟨pg, hpg, hpp⟩ := (hX p (fa p hp).1).mp hpX
      have hgY : pg.2.apply p ∈ Y := (hY _ (fb p hp pg hpg).1).mpr ⟨pg, hpg, p, hpp, rfl⟩
      obtain ⟨qh, hqh, hqq⟩ := (hY2 _ (fb p hp pg hpg).2).mp hgY
      exact ⟨mk pg qh, (hmem _).mpr ⟨pg, hpg, qh, hqh, rfl⟩, mem_mk_src.mpr ⟨hpp, hqq⟩⟩
    · rintro ⟨x, hx, hpx⟩
      obtain ⟨pg, hpg, qh, hqh, rfl⟩ := (hmem x).mp hx
      exact (hX p (fa p hp).1).mpr ⟨pg, hpg, (mem_mk_src.mp hpx).1⟩
  · rw [List.pairwise_flatMap]
    constructor
    · intro pg hpg
      rw [List.pairwise_map]
      refine hd2.imp ?_
      intro a b hab p hp hpa hpb
      exact hab _ (fb p hp pg hpg).2 (mem_mk_src.mp hpa).2 (mem_mk_src.mp hpb).2
    · refine hd1.imp ?_
      intro a b hab x hx y hy p hp hpa hpb
      obtain ⟨qa, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨qb, _, rfl⟩ := List.mem_map.mp hy
      exact hab p (fa p hp).1 (mem_mk_src.mp hpa).1 (mem_mk_src.mp hpb).1
  · intro r hr
    constructor
    · intro hrZ
      obtain ⟨qh, hqh, q, hqq, rfl⟩ := (hZ r (fa r hr).2).mp hrZ
      have hU := fc _ hr qh hqh
      rw [inv_apply] at hU
      have hqY : q ∈ Y := (hY2 q hU.2).mpr ⟨qh, hqh, hqq⟩
      obtain ⟨pg, hpg, p, hpp, rfl⟩ := (hY q hU.1).mp hqY
      exact ⟨mk pg qh, (hmem _).mpr ⟨pg, hpg, qh, hqh, rfl⟩, mem_mk_img.mpr ⟨p, hpp, hqq, rfl⟩⟩
    · rintro ⟨x, hx, hrx⟩
      obtain ⟨pg, hpg, qh, hqh, rfl⟩ := (hmem x).mp hx
      obtain ⟨p, hpp, hqq, rfl⟩ := mem_mk_img.mp hrx
      exact (hZ _ (fa _ hr).2).mpr ⟨qh, hqh, _, hqq, rfl⟩
  · rw [List.pairwise_flatMap]
    constructor
    · intro pg hpg
      rw [List.pairwise_map]
      refine he2.imp ?_
      intro a b hab r hr hra hrb
      obtain ⟨p, _, hqq, rfl⟩ := mem_mk_img.mp hra
      obtain ⟨p', _, hqq', he⟩ := mem_mk_img.mp hrb
      exact hab _ (fa _ hr).2 ⟨_, hqq, rfl⟩ ⟨_, hqq', he⟩
    · refine he1.imp_of_mem ?_
      intro a b ha hb hab x hx y hy r hr hra hrb
      obtain ⟨qa, hqa, rfl⟩ := List.mem_map.mp hx
      obtain ⟨qb, hqb, rfl⟩ := List.mem_map.mp hy
      obtain ⟨p, hpp, hqq, rfl⟩ := mem_mk_img.mp hra
      obtain ⟨p', hpp', hqq', he⟩ := mem_mk_img.mp hrb
      have hUa := fc _ hr qa hqa
      rw [inv_apply] at hUa
      by_cases hq : qa = qb
      · subst hq
        have h3 : b.2.apply p' = a.2.apply p := by
          have h4 := congrArg (inv qa.2).apply he
          rwa [inv_apply, inv_apply] at h4
        exact hab _ hUa.1 ⟨p, hpp, rfl⟩ ⟨p', hpp', h3⟩
      · have : Std.Symm (fun a b : PolyPiece × FoliationIso => Sep L2 (img a) (img b)) :=
          ⟨fun _ _ h => h.symm⟩
        exact he2.forall hqa hqb hq _ (fa _ hr).2 ⟨_, hqq, rfl⟩ ⟨_, hqq', he⟩


def tr (tx ty : ℝ) : FoliationIso := ⟨1, Or.inl rfl, tx, ty⟩
def ht (tx ty : ℝ) : FoliationIso := ⟨-1, Or.inr rfl, tx, ty⟩

theorem img_tr {P : PolyPiece} {tx ty : ℝ} {q : ℝ × ℝ} :
    q ∈ img (P, tr tx ty) ↔ (q.1 - tx, q.2 - ty) ∈ P.set := by
  rw [mem_img_iff]
  have h : (inv (tr tx ty)).apply q = (q.1 - tx, q.2 - ty) := by
    apply Prod.ext <;> simp [inv, tr, FoliationIso.apply] <;> ring
  show (inv (tr tx ty)).apply q ∈ P.set ↔ _
  rw [h]

theorem img_ht {P : PolyPiece} {tx ty : ℝ} {q : ℝ × ℝ} :
    q ∈ img (P, ht tx ty) ↔ (tx - q.1, ty - q.2) ∈ P.set := by
  rw [mem_img_iff]
  have h : (inv (ht tx ty)).apply q = (tx - q.1, ty - q.2) := by
    apply Prod.ext <;> simp [inv, ht, FoliationIso.apply] <;> ring
  show (inv (ht tx ty)).apply q ∈ P.set ↔ _
  rw [h]

theorem set_cons {h : HalfPlane} {P : PolyPiece} {p : ℝ × ℝ} :
    p ∈ PolyPiece.set (h :: P) ↔ h.a * p.1 + h.b * p.2 < h.c ∧ p ∈ PolyPiece.set P := by
  simp [PolyPiece.set]

theorem set_nil {p : ℝ × ℝ} : p ∈ PolyPiece.set [] ↔ True := by
  simp [PolyPiece.set]

theorem U_cons {L : Line} {l : List Line} {p : ℝ × ℝ} :
    p ∈ U (L :: l) ↔ L.a * p.1 + L.b * p.2 ≠ L.c ∧ p ∈ U l := by
  simp [U]

theorem U_nil {p : ℝ × ℝ} : p ∈ U [] ↔ True := by
  simp [U]

theorem rect_step (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hab : a * b = c * d) (hac : a ≤ c) (hca : c ≤ 2 * a) :
    ED true (openRect 0 0 a b) (openRect 0 0 c d) := by
  have hdb : d ≤ b := by
    by_contra h; rw [not_le] at h; nlinarith
  refine ⟨[([⟨-1, 0, 0⟩, ⟨1, 0, a⟩, ⟨0, -1, 0⟩, ⟨0, 1, d⟩, ⟨b, c, b * c⟩], tr 0 0),
           ([⟨1, 0, a⟩, ⟨0, 1, b⟩, ⟨-b, -c, -(b * c)⟩], tr (c - a) (d - b)),
           ([⟨-1, 0, 0⟩, ⟨0, -1, -d⟩, ⟨b, c, b * c⟩], tr a (-d))],
          [⟨0, 1, d, Or.inr one_ne_zero⟩, ⟨b, c, b * c, Or.inl hb.ne'⟩,
           ⟨1, 0, a, Or.inl one_ne_zero⟩], ?_, ?_, ?_, ?_, ?_⟩
  · intro _ pg hpg; simp at hpg; rcases hpg with rfl | rfl | rfl <;> rfl
  · rintro ⟨x, y⟩ hp
    simp [U_cons, U_nil] at hp
    simp [set_cons, set_nil, openRect]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      rcases lt_or_gt_of_ne hp.2.1 with h | h
      · rcases lt_or_gt_of_ne hp.1 with h' | h'
        · left; exact ⟨h1, h2, h3, h', h⟩
        · right; right; exact ⟨h1, h', h⟩
      · right; left; exact ⟨h2, h4, by linarith⟩
    · rintro (⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · exact ⟨h1, h2, h3, by linarith⟩
      · have e1 : 0 < c * (b - y) := mul_pos hc (by linarith)
        have e2 : 0 < b * (a - x) := mul_pos hb (by linarith)
        have e3 : 0 < b * x := by nlinarith
        have e4 : 0 < c * y := by nlinarith
        exact ⟨by nlinarith, h1, by nlinarith, h2⟩
      · have e1 : 0 < c * (y - d) := mul_pos hc (by linarith)
        have e2 : 0 < b * x := mul_pos hb h1
        have e3 : b * x < b * a := by nlinarith
        have e4 : c * y < c * b := by nlinarith
        exact ⟨h1, by nlinarith, by linarith, by nlinarith⟩
  · simp [Sep, U_cons, U_nil, set_cons, set_nil]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> intros <;> linarith
  · rintro ⟨x, y⟩ hp
    simp [U_cons, U_nil] at hp
    simp [img_tr, set_cons, set_nil, openRect]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      rcases lt_or_gt_of_ne hp.2.1 with h | h
      · rcases lt_or_gt_of_ne hp.2.2 with h' | h'
        · left; exact ⟨h1, h', h3, h4, h⟩
        · right; right; exact ⟨h', h3, by linarith⟩
      · right; left; exact ⟨by linarith, by linarith, by linarith⟩
    · rintro (⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · exact ⟨h1, by linarith, h3, h4⟩
      · have e1 : 0 < c * (d - y) := mul_pos hc (by linarith)
        have e2 : 0 < b * (c - x) := mul_pos hb (by linarith)
        have e3 : 0 ≤ b * (c - a) := mul_nonneg hb.le (by linarith)
        exact ⟨by nlinarith, by linarith, by nlinarith, by linarith⟩
      · have e1 : 0 < c * y := mul_pos hc h2
        have e2 : 0 < b * (x - a) := mul_pos hb (by linarith)
        have e3 : 0 ≤ b * (2 * a - c) := mul_nonneg hb.le (by linarith)
        exact ⟨by linarith, by nlinarith, h2, by nlinarith⟩
  · simp [Sep, U_cons, U_nil, img_tr, set_cons, set_nil]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> intros <;> linarith


theorem rect_pow : ∀ (n : ℕ) (a b c d : ℝ), 0 < a → 0 < b → 0 < c → 0 < d → a * b = c * d →
    a ≤ c → c ≤ 2 ^ n * a → ED true (openRect 0 0 a b) (openRect 0 0 c d) := by
  intro n
  induction n with
  | zero =>
    intro a b c d ha hb hc hd hab hac hca
    exact rect_step a b c d ha hb hc hd hab hac (by simp at hca; linarith)
  | succ n ih =>
    intro a b c d ha hb hc hd hab hac hca
    by_cases h : c ≤ 2 * a
    · exact rect_step a b c d ha hb hc hd hab hac h
    · rw [not_le] at h
      have h1 : ED true (openRect 0 0 a b) (openRect 0 0 (c / 2) (2 * d)) :=
        ih a b (c / 2) (2 * d) ha hb (by linarith) (by linarith) (by rw [hab]; ring)
          (by linarith) (by rw [pow_succ] at hca; linarith)
      have h2 := rect_step (c / 2) (2 * d) c d (by linarith) (by linarith) hc hd (by ring)
        (by linarith) (by linarith)
      exact h1.trans h2

theorem rect_gen (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hab : a * b = c * d) : ED true (openRect 0 0 a b) (openRect 0 0 c d) := by
  rcases le_total a c with h | h
  · obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (c / a) one_lt_two
    exact rect_pow n a b c d ha hb hc hd hab h (by rw [div_lt_iff₀ ha] at hn; exact hn.le)
  · obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (a / c) one_lt_two
    exact (rect_pow n c d a b hc hd ha hb hab.symm h
      (by rw [div_lt_iff₀ hc] at hn; exact hn.le)).symm

theorem rect_tr (x y x' y' a b : ℝ) : ED true (openRect x y a b) (openRect x' y' a b) := by
  refine ⟨[([⟨-1, 0, -x⟩, ⟨1, 0, x + a⟩, ⟨0, -1, -y⟩, ⟨0, 1, y + b⟩], tr (x' - x) (y' - y))],
    [], ?_, ?_, ?_, ?_, ?_⟩
  · intro _ pg hpg; simp at hpg; rw [hpg]; rfl
  · rintro ⟨u, v⟩ _; simp [set_cons, set_nil, openRect]
  · simp
  · rintro ⟨u, v⟩ _
    simp [img_tr, set_cons, set_nil, openRect]
    constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · simp

theorem Sep.mono {l l' : List Line} {A B : Set (ℝ × ℝ)} (h : Sep l A B)
    (hU : ∀ p ∈ U l', p ∈ U l) : Sep l' A B := fun p hp => h p (hU p hp)

theorem ED.union {ot : Bool} {X1 Y1 X2 Y2 : Set (ℝ × ℝ)} (h1 : ED ot X1 Y1) (h2 : ED ot X2 Y2)
    (hX : ∀ p ∈ X1, p ∉ X2) (hY : ∀ p ∈ Y1, p ∉ Y2) : ED ot (X1 ∪ X2) (Y1 ∪ Y2) := by
  obtain ⟨pc1, L1, hot1, hX1, hd1, hY1, he1⟩ := h1
  obtain ⟨pc2, L2, hot2, hX2, hd2, hY2, he2⟩ := h2
  have u1 : ∀ p ∈ U (L1 ++ L2), p ∈ U L1 := fun p hp => (U_append.mp hp).1
  have u2 : ∀ p ∈ U (L1 ++ L2), p ∈ U L2 := fun p hp => (U_append.mp hp).2
  refine ⟨pc1 ++ pc2, L1 ++ L2, ?_, ?_, ?_, ?_, ?_⟩
  · intro hot pg hpg
    rcases List.mem_append.mp hpg with h | h
    · exact hot1 hot pg h
    · exact hot2 hot pg h
  · intro p hp
    rw [Set.mem_union, hX1 p (u1 p hp), hX2 p (u2 p hp)]
    constructor
    · rintro (⟨pg, h, h'⟩ | ⟨pg, h, h'⟩)
      · exact ⟨pg, List.mem_append_left _ h, h'⟩
      · exact ⟨pg, List.mem_append_right _ h, h'⟩
    · rintro ⟨pg, h, h'⟩
      rcases List.mem_append.mp h with h | h
      · exact Or.inl ⟨pg, h, h'⟩
      · exact Or.inr ⟨pg, h, h'⟩
  · rw [List.pairwise_append]
    refine ⟨hd1.imp (fun h => h.mono u1), hd2.imp (fun h => h.mono u2), ?_⟩
    intro a ha b hb p hp hpa hpb
    exact hX p ((hX1 p (u1 p hp)).mpr ⟨a, ha, hpa⟩) ((hX2 p (u2 p hp)).mpr ⟨b, hb, hpb⟩)
  · intro p hp
    rw [Set.mem_union, hY1 p (u1 p hp), hY2 p (u2 p hp)]
    constructor
    · rintro (⟨pg, h, h'⟩ | ⟨pg, h, h'⟩)
      · exact ⟨pg, List.mem_append_left _ h, h'⟩
      · exact ⟨pg, List.mem_append_right _ h, h'⟩
    · rintro ⟨pg, h, h'⟩
      rcases List.mem_append.mp h with h | h
      · exact Or.inl ⟨pg, h, h'⟩
      · exact Or.inr ⟨pg, h, h'⟩
  · rw [List.pairwise_append]
    refine ⟨he1.imp (fun h => h.mono u1), he2.imp (fun h => h.mono u2), ?_⟩
    intro a ha b hb p hp hpa hpb
    exact hY p ((hY1 p (u1 p hp)).mpr ⟨a, ha, hpa⟩) ((hY2 p (u2 p hp)).mpr ⟨b, hb, hpb⟩)

theorem ED.congr_right {ot : Bool} {X Y Y' : Set (ℝ × ℝ)} (h : ED ot X Y) (L : List Line)
    (hL : ∀ q ∈ U L, q ∈ Y ↔ q ∈ Y') : ED ot X Y' := by
  obtain ⟨pc, L1, hot, hX, hd, hY, he⟩ := h
  have u1 : ∀ p ∈ U (L1 ++ L), p ∈ U L1 := fun p hp => (U_append.mp hp).1
  refine ⟨pc, L1 ++ L, hot, fun p hp => hX p (u1 p hp), hd.imp (fun h => h.mono u1), ?_,
    he.imp (fun h => h.mono u1)⟩
  intro q hq
  rw [← hL q (U_append.mp hq).2]
  exact hY q (u1 q hq)

theorem ED.mono {X Y : Set (ℝ × ℝ)} (h : ED true X Y) : ED false X Y := by
  obtain ⟨pc, ln, _, h⟩ := h
  exact ⟨pc, ln, fun h => absurd h (by simp), h⟩

theorem part5 : ∀ (n : ℕ) (x y a b : Fin n → ℝ), (∀ i, 0 < a i) → (∀ i, 0 < b i) →
    (∀ i j, i ≠ j → Disjoint (openRect (x i) (y i) (a i) (b i))
      (openRect (x j) (y j) (a j) (b j))) →
    ED true (⋃ i : Fin n, openRect (x i) (y i) (a i) (b i))
      (openRect 0 0 (∑ i : Fin n, a i * b i) 1) := by
  intro n
  induction n with
  | zero =>
    intro x y a b _ _ _
    refine ⟨[], [], ?_, ?_, ?_, ?_, ?_⟩
    · simp
    · intro p _; simp
    · simp
    · intro p _
      simp [openRect]
      intro h1 h2; linarith
    · simp
  | succ n ih =>
    intro x y a b ha hb hdis
    obtain ⟨S, hSd⟩ : ∃ S : ℝ, S = ∑ i : Fin n, a i.castSucc * b i.castSucc := ⟨_, rfl⟩
    have hS : 0 ≤ S := by
      rw [hSd]; exact Finset.sum_nonneg (fun i _ => (mul_pos (ha _) (hb _)).le)
    have hA : 0 < a (Fin.last n) * b (Fin.last n) := mul_pos (ha _) (hb _)
    have e1 : ED true (⋃ i : Fin n, openRect (x i.castSucc) (y i.castSucc) (a i.castSucc)
        (b i.castSucc)) (openRect 0 0 S 1) := by
      rw [hSd]
      exact ih (fun i => x i.castSucc) (fun i => y i.castSucc) (fun i => a i.castSucc)
        (fun i => b i.castSucc) (fun i => ha _) (fun i => hb _)
        (fun i j hij => hdis _ _ (fun h => hij (Fin.castSucc_injective n h)))
    have e2 : ED true (openRect (x (Fin.last n)) (y (Fin.last n)) (a (Fin.last n))
        (b (Fin.last n))) (openRect S 0 (a (Fin.last n) * b (Fin.last n)) 1) :=
      ((rect_tr _ _ 0 0 _ _).trans (rect_gen _ _ _ _ (ha _) (hb _) hA one_pos (by ring))).trans
        (rect_tr 0 0 S 0 _ _)
    have e3 := e1.union e2 (by
        intro p hp
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hp
        exact Set.disjoint_left.mp (hdis j.castSucc (Fin.last n) (Fin.castSucc_lt_last j).ne) hj)
      (by
        intro p hp hp'
        have h1 := hp.2.1
        have h2 := hp'.1
        simp at h1
        linarith)
    have hU : (⋃ i : Fin (n + 1), openRect (x i) (y i) (a i) (b i)) =
        (⋃ i : Fin n, openRect (x i.castSucc) (y i.castSucc) (a i.castSucc) (b i.castSucc)) ∪
          openRect (x (Fin.last n)) (y (Fin.last n)) (a (Fin.last n)) (b (Fin.last n)) := by
      ext p
      simp only [Set.mem_iUnion, Set.mem_union]
      constructor
      · rintro ⟨i, hi⟩
        induction i using Fin.lastCases with
        | last => exact Or.inr hi
        | cast j => exact Or.inl ⟨j, hi⟩
      · rintro (⟨j, hj⟩ | h)
        · exact ⟨_, hj⟩
        · exact ⟨_, h⟩
    rw [hU, Fin.sum_univ_castSucc, ← hSd]
    refine e3.congr_right [⟨1, 0, S, Or.inl one_ne_zero⟩] ?_
    rintro ⟨u, v⟩ hq
    simp [U_cons, U_nil] at hq
    simp [openRect]
    constructor
    · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
      · exact ⟨h1, by linarith, h3, h4⟩
      · exact ⟨by linarith, h2, h3, h4⟩
    · rintro ⟨h1, h2, h3, h4⟩
      rcases lt_or_gt_of_ne hq with h | h
      · left; exact ⟨h1, h, h3, h4⟩
      · right; exact ⟨h, h2, h3, h4⟩

def Par (b H s : ℝ) : Set (ℝ × ℝ) :=
  { p | 0 < p.2 ∧ p.2 < H ∧ s * p.2 < H * p.1 ∧ H * p.1 < H * b + s * p.2 }

theorem par_step (b H s s' : ℝ) (hb : 0 < b) (hH : 0 < H) (h1 : s ≤ s') (h2 : s' ≤ s + b) :
    ED true (Par b H s) (Par b H s') := by
  refine ⟨[([⟨0, -1, 0⟩, ⟨0, 1, H⟩, ⟨-H, s', 0⟩, ⟨H, -s, H * b⟩], tr 0 0),
           ([⟨0, -1, 0⟩, ⟨0, 1, H⟩, ⟨-H, s, 0⟩, ⟨H, -s', 0⟩], tr b 0)],
          [⟨H, -s', 0, Or.inl hH.ne'⟩, ⟨H, -s, H * b, Or.inl hH.ne'⟩], ?_, ?_, ?_, ?_, ?_⟩
  · intro _ pg hpg; simp at hpg; rcases hpg with rfl | rfl <;> rfl
  · rintro ⟨x, y⟩ hp
    simp [U_cons, U_nil] at hp
    simp [set_cons, set_nil, Par]
    have e1 : 0 < y → 0 ≤ (s' - s) * y := fun hy => mul_nonneg (by linarith) hy.le
    have e2 : 0 < y → 0 ≤ (s + b - s') * y := fun hy => mul_nonneg (by linarith) hy.le
    have e3 : y < H → 0 < b * (H - y) := fun hy => mul_pos hb (by linarith)
    constructor
    · rintro ⟨k1, k2, k3, k4⟩
      rcases lt_or_gt_of_ne hp.1 with h | h
      · right; exact ⟨k1, k2, k3, by linarith⟩
      · left; exact ⟨k1, k2, by linarith, k4⟩
    · rintro (⟨k1, k2, k3, k4⟩ | ⟨k1, k2, k3, k4⟩)
      · have := e1 k1
        exact ⟨k1, k2, by linarith, k4⟩
      · have := e2 k1
        have := e3 k2
        exact ⟨k1, k2, k3, by nlinarith⟩
  · simp [Sep, U_cons, U_nil, set_cons, set_nil]
    intros; linarith
  · rintro ⟨x, y⟩ hp
    simp [U_cons, U_nil] at hp
    simp [img_tr, set_cons, set_nil, Par]
    have e1 : 0 < y → 0 ≤ (s' - s) * y := fun hy => mul_nonneg (by linarith) hy.le
    have e2 : 0 < y → 0 ≤ (s + b - s') * y := fun hy => mul_nonneg (by linarith) hy.le
    have e3 : y < H → 0 < b * (H - y) := fun hy => mul_pos hb (by linarith)
    constructor
    · rintro ⟨k1, k2, k3, k4⟩
      rcases lt_or_gt_of_ne hp.2 with h | h
      · left; exact ⟨k1, k2, k3, by linarith⟩
      · right; exact ⟨k1, k2, by linarith, by linarith⟩
    · rintro (⟨k1, k2, k3, k4⟩ | ⟨k1, k2, k3, k4⟩)
      · have := e1 k1
        exact ⟨k1, k2, k3, by linarith⟩
      · have := e2 k1
        have := e3 k2
        exact ⟨k1, k2, by nlinarith, by linarith⟩
  · simp [Sep, U_cons, U_nil, img_tr, set_cons, set_nil]
    intros; linarith

theorem tri_par (b h x₀ : ℝ) (hb : 0 < b) (hh : 0 < h) :
    ED false (openTri b h x₀) (Par b (h / 2) (x₀ / 2)) := by
  refine ⟨[([⟨0, -1, 0⟩, ⟨0, 1, h / 2⟩, ⟨-h, x₀, 0⟩, ⟨h, b - x₀, b * h⟩], tr 0 0),
           ([⟨0, -1, -(h / 2)⟩, ⟨-h, x₀, 0⟩, ⟨h, b - x₀, b * h⟩], ht (b + x₀) h)],
          [⟨0, 1, h / 2, Or.inr one_ne_zero⟩, ⟨h, b - x₀, b * h, Or.inl hh.ne'⟩],
          ?_, ?_, ?_, ?_, ?_⟩
  · intro h; exact absurd h (by simp)
  · rintro ⟨x, y⟩ hp
    simp [U_cons, U_nil] at hp
    simp [set_cons, set_nil, openTri]
    constructor
    · rintro ⟨k1, k2, k3, k4⟩
      rcases lt_or_gt_of_ne hp.1 with h' | h'
      · left; exact ⟨k1, h', k3, k4⟩
      · right; exact ⟨h', k3, k4⟩
    · rintro (⟨k1, k2, k3, k4⟩ | ⟨k1, k2, k3⟩)
      · exact ⟨k1, by linarith, k3, k4⟩
      · have e1 : b * y < b * h := by linarith
        exact ⟨by linarith, by nlinarith, k2, k3⟩
  · simp [Sep, U_cons, U_nil, set_cons, set_nil]
    intros; linarith
  · rintro ⟨x, y⟩ hp
    simp [U_cons, U_nil] at hp
    simp [img_tr, img_ht, set_cons, set_nil, Par]
    constructor
    · rintro ⟨k1, k2, k3, k4⟩
      rcases lt_or_gt_of_ne hp.2 with h' | h'
      · left; exact ⟨k1, k2, by linarith, h'⟩
      · right; exact ⟨by linarith, by linarith, by linarith⟩
    · rintro (⟨k1, k2, k3, k4⟩ | ⟨k1, k2, k3⟩)
      · have e1 : 0 < b * y := mul_pos hb k1
        exact ⟨k1, k2, by linarith, by linarith⟩
      · have e1 : 0 < b * y := by linarith
        have e2 : 0 < y := by nlinarith
        have e3 : 0 < b * (h - y) := mul_pos hb (by linarith)
        exact ⟨e2, by linarith, by linarith, by linarith⟩
  · simp [Sep, U_cons, U_nil, img_tr, img_ht, set_cons, set_nil]
    intros; linarith

theorem par_n (b H : ℝ) (hb : 0 < b) (hH : 0 < H) : ∀ (n : ℕ) (s s' : ℝ), s ≤ s' →
    s' ≤ s + n * b → ED true (Par b H s) (Par b H s') := by
  intro n
  induction n with
  | zero =>
    intro s s' h1 h2
    exact par_step b H s s' hb hH h1 (by simp at h2; linarith)
  | succ n ih =>
    intro s s' h1 h2
    by_cases h : s' ≤ s + b
    · exact par_step b H s s' hb hH h1 h
    · rw [not_le] at h
      push_cast at h2
      exact (ih s (s' - b) (by linarith) (by linarith)).trans
        (par_step b H (s' - b) s' hb hH (by linarith) (by linarith))

theorem par_gen (b H s s' : ℝ) (hb : 0 < b) (hH : 0 < H) :
    ED true (Par b H s) (Par b H s') := by
  rcases le_total s s' with h | h
  · obtain ⟨n, hn⟩ := exists_nat_gt ((s' - s) / b)
    rw [div_lt_iff₀ hb] at hn
    exact par_n b H hb hH n s s' h (by linarith)
  · obtain ⟨n, hn⟩ := exists_nat_gt ((s - s') / b)
    rw [div_lt_iff₀ hb] at hn
    exact (par_n b H hb hH n s' s h (by linarith)).symm

theorem par_zero (b H : ℝ) (hH : 0 < H) : Par b H 0 = openRect 0 0 b H := by
  ext ⟨x, y⟩
  show (0 < y ∧ y < H ∧ 0 * y < H * x ∧ H * x < H * b + 0 * y) ↔
    (0 < x ∧ x < 0 + b ∧ 0 < y ∧ y < 0 + H)
  constructor
  · rintro ⟨k1, k2, k3, k4⟩
    exact ⟨by nlinarith, by nlinarith, k1, by linarith⟩
  · rintro ⟨k1, k2, k3, k4⟩
    have e1 : 0 < H * x := mul_pos hH k1
    have e2 : 0 < H * (b - x) := mul_pos hH (by linarith)
    exact ⟨k3, by linarith, by linarith, by linarith⟩

theorem tri_rect (b h x₀ : ℝ) (hb : 0 < b) (hh : 0 < h) :
    ED false (openTri b h x₀) (openRect 0 0 b (h / 2)) := by
  have h1 := tri_par b h x₀ hb hh
  have h2 := (par_gen b (h / 2) (x₀ / 2) 0 hb (by linarith)).mono
  rw [par_zero b (h / 2) (by linarith)] at h2
  exact h1.trans h2

end OMA.W2660

open OMA.S_mo_404393 OMA.W2660 in
theorem OMA.solution : type_of% @OMA.S_mo_404393.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ot X Y h
    exact (eq_iff _ _ _).mpr ((eq_iff _ _ _).mp h).symm
  · intro ot X Y Z h1 h2
    exact (eq_iff _ _ _).mpr (((eq_iff _ _ _).mp h1).trans ((eq_iff _ _ _).mp h2))
  · intro X Y h
    exact (eq_iff _ _ _).mpr ((eq_iff _ _ _).mp h).mono
  · intro a b c d ha hb hc hd hab
    exact (eq_iff _ _ _).mpr (rect_gen a b c d ha hb hc hd hab)
  · intro n x y a b ha hb hdis
    exact (eq_iff _ _ _).mpr (part5 n x y a b ha hb hdis)
  · intro b h x₀ hb hh
    exact (eq_iff _ _ _).mpr (tri_rect b h x₀ hb hh)
  · intro b₁ h₁ x₁ b₂ h₂ x₂ hb₁ hh₁ hb₂ hh₂ he
    have e1 := tri_rect b₁ h₁ x₁ hb₁ hh₁
    have e2 := tri_rect b₂ h₂ x₂ hb₂ hh₂
    have e3 := (rect_gen b₁ (h₁ / 2) b₂ (h₂ / 2) hb₁ (by linarith) hb₂ (by linarith)
      (by linarith)).mono
    exact (eq_iff _ _ _).mpr ((e1.trans e3).trans e2.symm)
  · have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    exact (eq_iff _ _ _).mpr (rect_gen 1 1 (Real.sqrt 2) (1 / Real.sqrt 2) one_pos one_pos hs
      (by positivity) (by field_simp))
