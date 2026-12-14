import OMAStatements.S_mo_427796

-- Affine minimax certificate, using projective opening orbits.
-- The desk computations of David N. Breslauer identified the winning pencil opening.
-- Each losing representative has a legal reply to every legal move, modulo an affine symmetry.
namespace OMA.Plane7

open Classical

def affineInc (i : Fin 49) (l : Fin 56) : Prop :=
  if l.val < 7 then i.val / 7 = l.val
  else i.val % 7 = (((l.val - 7) / 7) * (i.val / 7) + (l.val - 7) % 7) % 7

instance affineIncDecision (i : Fin 49) (l : Fin 56) : Decidable (affineInc i l) := by
  unfold affineInc
  split <;> infer_instance

noncomputable def WinsFin (s : Finset (Fin 49)) : Prop :=
  ∃ l : Fin 56, ∃ _ : 3 ≤ (s.filter fun i => affineInc i l).card,
    ¬ WinsFin (s.filter fun i => ¬ affineInc i l)
termination_by s.card
decreasing_by
  have h := Finset.card_filter_add_card_filter_not (s := s) (fun i => affineInc i l)
  omega

noncomputable def strip : Finset (Fin 49) :=
  Finset.univ.filter fun i => 2 ≤ i.val / 7

end OMA.Plane7

namespace OMA.Plane7

open OMA.S_mo_427796 Projectivization Classical
local instance prime7 : Fact (Nat.Prime 7) := ⟨by decide⟩
abbrev K := ZMod 7
abbrev Vec := Fin 3 → K

lemma incid_left (v : Vec) (hv : v ≠ 0) (L : Pt 7) :
    Inc 7 (mk K v hv) L ↔ dotProduct v L.rep = 0 := by
  obtain ⟨a,ha⟩ := exists_smul_eq_mk_rep K v hv
  unfold Inc
  rw [← ha, Units.smul_def, smul_dotProduct, smul_eq_mul, mul_eq_zero]
  simp

lemma incid_right (x : Pt 7) (v : Vec) (hv : v ≠ 0) :
    Inc 7 x (mk K v hv) ↔ dotProduct x.rep v = 0 := by
  obtain ⟨a,ha⟩ := exists_smul_eq_mk_rep K v hv
  unfold Inc
  rw [← ha, Units.smul_def, dotProduct_smul, smul_eq_mul, mul_eq_zero]
  simp

lemma nzpt (x y : K) : (![x,y,1] : Vec) ≠ 0 := by
  intro h
  have e := congrFun h 2
  simp at e

noncomputable def point (x y : K) : Pt 7 := mk K ![x,y,1] (nzpt x y)
noncomputable def horizon : Pt 7 := point 0 0

lemma aff_eq {x y u v : K} : point x y = point u v ↔ x = u ∧ y = v := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := (mk_eq_mk_iff' K _ _ (nzpt x y) (nzpt u v)).mp h
    have h1 := congrFun ha 2
    simp at h1
    subst a
    rw [one_smul] at ha
    exact ⟨(congrFun ha 0).symm,(congrFun ha 1).symm⟩
  · rintro ⟨rfl,rfl⟩
    rfl

lemma aff_inc (x y : K) (L : Pt 7) :
    Inc 7 (point x y) L ↔ L.rep 0*x + L.rep 1*y = -L.rep 2 := by
  rw [point,incid_left, dotProduct,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp [mul_comm, ←add_assoc,eq_neg_iff_add_eq_zero]

lemma affine_chart (p : Pt 7) :
    ¬Inc 7 p horizon ↔ ∃ x y, point x y = p := by
  have H : Inc 7 p horizon ↔ p.rep 2 = 0 := by
    rw [horizon,point,incid_right,dotProduct,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ]
    simp
  rw [H]
  constructor
  · intro h
    refine ⟨(p.rep 2)⁻¹ * p.rep 0,(p.rep 2)⁻¹ * p.rep 1,?_⟩
    refine Eq.trans ?_ (mk_rep p)
    apply (mk_eq_mk_iff' K _ _ _ _).mpr
    refine ⟨(p.rep 2)⁻¹,?_⟩
    funext i
    fin_cases i <;> simp [h]
  · rintro ⟨x,y,rfl⟩
    obtain ⟨a,ha⟩ := exists_smul_eq_mk_rep K _ (nzpt x y)
    rw [point,←ha]
    simp [Units.smul_def]

lemma aff_line (a b c : K) (hab : a ≠ 0 ∨ b ≠ 0) :
    ∃ L : Pt 7, ∀ x y : K, Inc 7 (point x y) L ↔ a*x + b*y = c := by
  have hn : (![a,b,-c] : Vec) ≠ 0 := by
    intro h
    exact hab.elim (fun e => e (congrFun h 0)) (fun e => e (congrFun h 1))
  refine ⟨mk K _ hn,fun x y => ?_⟩
  obtain ⟨z,hz⟩ := exists_smul_eq_mk_rep K _ hn
  rw [aff_inc,←hz,Units.smul_def]
  simp [mul_assoc, ← mul_add]

def xx (i : Fin 49) : K := ↑(i.val / 7)
def yy (i : Fin 49) : K := ↑(i.val % 7)

lemma xv (i : Fin 49) : (xx i).val = i.val / 7 := by
  rw [xx,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]

lemma yv (i : Fin 49) : (yy i).val = i.val % 7 := by
  simp [yy,ZMod.val_natCast]

lemma allxy (x y : K) : ∃ i, xx i = x ∧ yy i = y := by
  have hx := ZMod.val_lt x
  have hy := ZMod.val_lt y
  refine ⟨⟨7*x.val + y.val,by omega⟩,(ZMod.val_injective 7) ?_,(ZMod.val_injective 7) ?_⟩
  · rw [xv]; dsimp; omega
  · rw [yv]; dsimp; omega

lemma line_eq (l : Fin 56) :
    (∃ b : K, ∀ i, affineInc i l ↔ xx i = b) ∨
    ∃ m b : K, ∀ i, affineInc i l ↔ yy i = m * xx i + b := by
  by_cases hl : l.val < 7
  · left
    refine ⟨↑l.val,fun i => ?_⟩
    rw [affineInc,if_pos hl,←(ZMod.val_injective 7).eq_iff,xv,ZMod.val_natCast,Nat.mod_eq_of_lt hl]
  · right
    refine ⟨↑((l.val-7)/7),↑((l.val-7)%7),fun i => ?_⟩
    rw [affineInc,if_neg hl,←(ZMod.val_injective 7).eq_iff,yv,xx,←Nat.cast_mul,←Nat.cast_add,
      ZMod.val_natCast]

lemma vert (b : K) : ∃ l : Fin 56, ∀ i, affineInc i l ↔ xx i = b := by
  have hb := ZMod.val_lt b
  refine ⟨⟨b.val,by omega⟩,fun i => ?_⟩
  rw [affineInc,if_pos hb,←(ZMod.val_injective 7).eq_iff,xv]

lemma slope (m b : K) : ∃ l : Fin 56, ∀ i, affineInc i l ↔ yy i = m * xx i + b := by
  have hm := ZMod.val_lt m
  have hb := ZMod.val_lt b
  let l : Fin 56 := ⟨7+7*m.val+b.val,by omega⟩
  have h1 : (l.val-7)/7 = m.val := by dsimp [l]; omega
  have h2 : (l.val-7)%7 = b.val := by dsimp [l]; omega
  refine ⟨l,fun i => ?_⟩
  rw [affineInc,if_neg (by dsimp [l]; omega),h1,h2,←(ZMod.val_injective 7).eq_iff,yv]
  conv_rhs =>
    rhs
    rw [←ZMod.natCast_zmod_val m,←ZMod.natCast_zmod_val b,xx,←Nat.cast_mul,←Nat.cast_add,
        ZMod.val_natCast]

lemma linear_type (a b c : K) (h : a ≠ 0 ∨ b ≠ 0) :
    (∃ r : K, ∀ x y : K, a*x + b*y = c ↔ x = r) ∨
    ∃ m r : K, ∀ x y : K, a*x + b*y = c ↔ y = m*x+r := by
  by_cases hb : b = 0
  · have ha := h.resolve_right (not_not.mpr hb)
    left
    exact ⟨c/a,fun x y => by rw [eq_div_iff ha,hb,zero_mul,add_zero,mul_comm]⟩
  · right
    refine ⟨-a/b,c/b,fun x y => ?_⟩
    rw [div_mul_eq_mul_div, ← add_div,eq_div_iff hb]
    constructor <;> intro he <;> linear_combination he

structure Frame where
  sw : Bool
  m : K
  r : K

def fx (D : Frame) (x y : K) := if D.sw then y else x+D.r
def fy (D : Frame) (x y : K) := if D.sw then x+D.m*y+D.r else y

lemma f_inj (D : Frame) {x y u v : K}
    (h : fx D x y = fx D u v ∧ fy D x y = fy D u v) : x = u ∧ y = v := by
  cases D with
  | mk sw m r =>
    cases sw <;> simp [fx,fy] at h
    · exact h
    · have hy := h.1
      rw [hy] at h
      exact ⟨add_right_cancel h.2, hy⟩

lemma f_surj (D : Frame) (u v : K) :
    ∃ x y, fx D x y = u ∧ fy D x y = v := by
  cases D with
  | mk sw m r =>
    cases sw
    · exact ⟨u-r,v,by simp [fx,fy]⟩
    · exact ⟨v-r-m*u,u,by simp [fx,fy]⟩

noncomputable def ptMap (D : Frame) : Fin 49 ↪ Pt 7 where
  toFun i := point (fx D (xx i) (yy i)) (fy D (xx i) (yy i))
  inj' := by
    intro i j h
    obtain ⟨h1,h2⟩ := f_inj D (aff_eq.mp h)
    have e := congrArg ZMod.val h1
    have f := congrArg ZMod.val h2
    rw [xv,xv] at e
    rw [yv,yv] at f
    omega

lemma chart_inc (D : Frame) (i : Fin 49) (L : Pt 7) :
    Inc 7 (ptMap D i) L ↔
    L.rep 0 * fx D (xx i) (yy i) + L.rep 1 * fy D (xx i) (yy i) = -L.rep 2 :=
  aff_inc _ _ _

lemma aff_pres (D : Frame) (a b c : K) (h : a ≠ 0 ∨ b ≠ 0) :
    ∃ A B C : K, (A ≠ 0 ∨ B ≠ 0) ∧
      ∀ x y, a*fx D x y + b*fy D x y = c ↔ A*x+B*y=C := by
  cases D with
  | mk sw m r =>
    cases sw
    · refine ⟨a,b,c-a*r,h,fun x y => ?_⟩
      simp only [fx,fy,Bool.false_eq_true,↓reduceIte]
      constructor <;> intro he <;> linear_combination he
    · refine ⟨b,a+b*m,c-b*r,?_,fun x y => ?_⟩
      · by_cases hb : b = 0
        · exact Or.inr (by simpa [hb] using h.resolve_right (not_not.mpr hb))
        · exact Or.inl hb
      · simp only [fx,fy,↓reduceIte]
        constructor <;> intro he <;> linear_combination he

lemma aff_back (D : Frame) (A B C : K) (h : A ≠ 0 ∨ B ≠ 0) :
    ∃ L : Pt 7, ∀ i, Inc 7 (ptMap D i) L ↔ A*xx i+B*yy i=C := by
  cases D with
  | mk sw m r =>
    cases sw
    · obtain ⟨L,hL⟩ := aff_line A B (C+A*r) h
      refine ⟨L, fun i => ?_⟩
      change Inc 7 (point (xx i+r) (yy i)) L ↔ _
      rw [hL]
      constructor <;> intro he <;> linear_combination he
    · have hn : B-A*m ≠ 0 ∨ A ≠ 0 := by
        by_cases ha : A = 0
        · exact Or.inl (by simpa [ha] using h.resolve_left (not_not.mpr ha))
        · exact Or.inr ha
      obtain ⟨L,hL⟩ := aff_line (B-A*m) A (C+A*r) hn
      refine ⟨L, fun i => ?_⟩
      change Inc 7 (point (yy i) (xx i+m*yy i+r)) L ↔ _
      rw [hL]
      constructor <;> intro he <;> linear_combination he

lemma line_back (D : Frame) (l : Fin 56) :
    ∃ L : Pt 7, ∀ i, Inc 7 (ptMap D i) L ↔ affineInc i l := by
  rcases line_eq l with ⟨b,h⟩|⟨m,b,h⟩
  · obtain ⟨L,hL⟩ := aff_back D 1 0 b (Or.inl one_ne_zero)
    exact ⟨L,fun i => by rw [hL,h]; ring_nf⟩
  · obtain ⟨L,hL⟩ := aff_back D (-m) 1 b (Or.inr one_ne_zero)
    refine ⟨L,fun i => ?_⟩
    rw [hL,h]
    constructor <;> intro he <;> linear_combination he

lemma has_coeff {x y : K} {L : Pt 7} (h : Inc 7 (point x y) L) :
    L.rep 0 ≠ 0 ∨ L.rep 1 ≠ 0 := by
  by_contra! hn
  rw [aff_inc, hn.1,hn.2] at h
  have h2 : L.rep 2 = 0 := by simpa [eq_comm] using h
  apply L.rep_nonzero
  funext i
  fin_cases i
  · exact hn.1
  · exact hn.2
  · exact h2

lemma line_fwd (D : Frame) (L : Pt 7) {j : Fin 49} (hj : Inc 7 (ptMap D j) L) :
    ∃ l : Fin 56, ∀ i, Inc 7 (ptMap D i) L ↔ affineInc i l := by
  have hn := has_coeff (x := fx D (xx j) (yy j)) (y := fy D (xx j) (yy j)) hj
  obtain ⟨A,B,C,hA,h⟩ := aff_pres D _ _ (-L.rep 2) hn
  rcases linear_type _ _ _ hA with ⟨r,hr⟩|⟨m,r,hr⟩
  · obtain ⟨l,hl⟩ := vert r
    exact ⟨l, fun i => by rw [chart_inc,h,hr,hl]⟩
  · obtain ⟨l,hl⟩ := slope m r
    exact ⟨l, fun i => by rw [chart_inc,h,hr,hl]⟩

lemma aligned (D : Frame) (S : Finset (Fin 49)) (L : Pt 7) (l : Fin 56)
    (h : ∀ i, Inc 7 (ptMap D i) L ↔ affineInc i l) :
    ((S.map (ptMap D)).filter (fun p => Inc 7 p L)).card =
      (S.filter (fun i => affineInc i l)).card ∧
    (S.map (ptMap D)).filter (fun p => ¬Inc 7 p L) =
      (S.filter (fun i => ¬affineInc i l)).map (ptMap D) := by
  constructor
  · rw [Finset.filter_map,Finset.card_map]
    exact congrArg Finset.card (Finset.filter_congr (fun i _ => h i))
  · rw [Finset.filter_map]
    exact congrArg (Finset.map (ptMap D)) (Finset.filter_congr (fun i _ => not_congr (h i)))

lemma transfer (D : Frame) (S : Finset (Fin 49)) :
    Wins 7 (S.map (ptMap D)) ↔ WinsFin S := by
  rw [Wins,WinsFin]
  constructor
  · rintro ⟨L,hL,hl⟩
    obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < ((S.map (ptMap D)).filter
      (fun p => Inc 7 p L)).card by omega)
    obtain ⟨hp,hi⟩ := Finset.mem_filter.mp hp
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨l,h⟩ := line_fwd D L hi
    obtain ⟨hc,hm⟩ := aligned D S L l h
    rw [hc] at hL
    rw [hm] at hl
    exact ⟨l,hL,fun hw => hl ((transfer D _).mpr hw)⟩
  · rintro ⟨l,hl,hw⟩
    obtain ⟨L,h⟩ := line_back D l
    obtain ⟨hc,hm⟩ := aligned D S L l h
    refine ⟨L,hc.symm ▸ hl,?_⟩
    rw [hm]
    exact fun he => hw ((transfer D _).mp he)
termination_by S.card
decreasing_by
  all_goals
    have eq := Finset.card_filter_add_card_filter_not (s := S) (fun i => affineInc i l)
    omega

noncomputable def affinePoints : Finset (Pt 7) :=
  (allPoints 7).filter fun p => ¬Inc 7 p horizon

lemma allMap (D : Frame) : Finset.univ.map (ptMap D) = affinePoints := by
  ext p
  simp only [Finset.mem_map,Finset.mem_univ,true_and,affinePoints,Finset.mem_filter,
    allPoints,Set.Finite.mem_toFinset,Set.mem_univ,affine_chart]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨fx D (xx i) (yy i),fy D (xx i) (yy i),rfl⟩
  · rintro ⟨u,v,rfl⟩
    obtain ⟨x,y,hx,hy⟩ := f_surj D u v
    obtain ⟨i,hi,hj⟩ := allxy x y
    refine ⟨i,?_⟩
    change point (fx D (xx i) (yy i)) (fy D (xx i) (yy i)) = _
    rw [hi,hj,hx,hy]

lemma affine_card : affinePoints.card = 49 := by
  rw [←allMap ⟨false,0,0⟩,Finset.card_map,Finset.card_univ,Fintype.card_fin]

lemma projective_card : (allPoints 7).card = 57 := by
  let : Fintype (Pt 7) := Fintype.ofFinite _
  have h : allPoints 7 = Finset.univ := by ext; simp [allPoints]
  rw [h,Finset.card_univ,←Nat.card_eq_fintype_card,Pt,Projectivization.card'']
  rw [Nat.card_fun,Nat.card_eq_fintype_card (α := Fin 3),Fintype.card_fin,Nat.card_zmod]
  decide

lemma perpendicular (L : Pt 7) (h : 3 ≤ (affinePoints.filter (fun p => Inc 7 p L)).card) :
    ∃ D : Frame, ∀ i, Inc 7 (ptMap D i) L ↔ xx i = 0 := by
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < (affinePoints.filter
    (fun p => Inc 7 p L)).card by omega)
  obtain ⟨hp,hL⟩ := Finset.mem_filter.mp hp
  obtain ⟨x,y,rfl⟩ := (affine_chart p).mp (Finset.mem_filter.mp hp).2
  rcases linear_type _ _ (-L.rep 2) (has_coeff hL) with ⟨r,hr⟩ | ⟨m,r,hr⟩
  · refine ⟨⟨false,0,r⟩,fun i => ?_⟩
    rw [chart_inc,hr]
    simp [fx]
  · refine ⟨⟨true,m,r⟩,fun i => ?_⟩
    rw [chart_inc,hr]
    simp [fx,fy]

noncomputable def afterTwo : Finset (Fin 49) :=
  Finset.univ.filter fun i => 1 ≤ i.val / 7

lemma afterTwo_eq (L : Pt 7) (D : Frame)
    (h : ∀ i, Inc 7 (ptMap D i) L ↔ xx i = 0) :
    affinePoints.filter (fun p => ¬Inc 7 p L) = afterTwo.map (ptMap D) := by
  rw [←allMap D,Finset.filter_map]
  apply congrArg (Finset.map (ptMap D))
  apply Finset.filter_congr
  intro i _
  change (¬Inc 7 (ptMap D i) L) ↔ 1 ≤ i.val / 7
  rw [h,←(ZMod.val_injective 7).eq_iff,xv,ZMod.val_zero]
  omega

lemma second_wins (hs : ¬WinsFin strip) : WinsFin afterTwo := by
  obtain ⟨l,h⟩ := vert 1
  have v (i : Fin 49) : affineInc i l ↔ i.val / 7 = 1 := by
    rw [h,←(ZMod.val_injective 7).eq_iff,xv,ZMod.val_one]
  have shape : afterTwo.filter (fun i => ¬affineInc i l) = strip := by
    ext i
    simp only [afterTwo,strip,Finset.mem_filter,Finset.mem_univ,true_and,v]
    omega
  have hc : afterTwo.card = 42 := by decide
  have ht : strip.card = 35 := by decide
  have sum := Finset.card_filter_add_card_filter_not (s := afterTwo) (fun i => affineInc i l)
  rw [shape] at sum
  rw [WinsFin]
  exact ⟨l,by omega,by rw [shape]; exact hs⟩

theorem projective_wins (hs : ¬WinsFin strip) : Wins 7 (allPoints 7) := by
  have htotal := projective_card
  have hsmall := affine_card
  unfold affinePoints at hsmall
  have hcard := Finset.card_filter_add_card_filter_not (s := allPoints 7) (fun p => Inc 7 p horizon)
  rw [Wins]
  refine ⟨horizon,by omega,?_⟩
  change ¬Wins 7 affinePoints
  rw [Wins]
  rintro ⟨L,hL,hw⟩
  obtain ⟨D,hD⟩ := perpendicular L hL
  rw [afterTwo_eq L D hD] at hw
  exact hw ((transfer D afterTwo).mpr (second_wins hs))
end OMA.Plane7
namespace OMA.Plane7

open Classical

def loc (x y : Nat) : Fin 49 :=
  ⟨7 * (x % 7) + y % 7, by omega⟩

def transverse (m b : Nat) : Fin 56 :=
  ⟨7 + 7 * (m % 7) + b % 7, by omega⟩

def vertical (x : Nat) : Fin 56 :=
  ⟨x % 7, by omega⟩

/-- Scaling y by 3, shearing y by x, translating y by 1, and reflecting x across
the midpoint of the erased columns. -/
def genPoint (g : Fin 4) (i : Fin 49) : Fin 49 :=
  let x := i.val / 7
  let y := i.val % 7
  match g.val with
  | 0 => loc x (3 * y)
  | 1 => loc x (x + y)
  | 2 => loc x (y + 1)
  | _ => loc (8 - x) y

def genLine (g : Fin 4) (l : Fin 56) : Fin 56 :=
  if l.val < 7 then
    if g.val = 3 then vertical (8 - l.val) else l
  else
    let m := (l.val - 7) / 7
    let b := (l.val - 7) % 7
    match g.val with
    | 0 => transverse (3 * m) (3 * b)
    | 1 => transverse (m + 1) b
    | 2 => transverse m (b + 1)
    | _ => transverse (7 - m) (m + b)

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000 in
theorem genInc : ∀ g i l, affineInc (genPoint g i) (genLine g l) ↔ affineInc i l := by
  decide +kernel

def generatorOrder (g : Fin 4) : Nat :=
  match g.val with
  | 0 => 6
  | 1 => 7
  | 2 => 7
  | _ => 2

set_option maxHeartbeats 0 in
theorem genPoint_leftInv : ∀ g i,
    (genPoint g)^[generatorOrder g - 1] (genPoint g i) = i := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem genLine_leftInv : ∀ g l,
    (genLine g)^[generatorOrder g - 1] (genLine g l) = l := by
  decide +kernel

theorem genPoint_inj (g : Fin 4) : Function.Injective (genPoint g) :=
  Function.LeftInverse.injective (genPoint_leftInv g)

theorem genLine_inj (g : Fin 4) : Function.Injective (genLine g) :=
  Function.LeftInverse.injective (genLine_leftInv g)

theorem winsFin_step (s : Finset (Fin 49)) :
    WinsFin s ↔ ∃ l : Fin 56, ∃ _ : 3 ≤ (s.filter fun i => affineInc i l).card,
      ¬ WinsFin (s.filter fun i => ¬ affineInc i l) := by
  exact (WinsFin.eq_1 s).to_iff

noncomputable def pointPerm (g : Fin 4) : Equiv.Perm (Fin 49) :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (genPoint_inj g))

noncomputable def linePerm (g : Fin 4) : Equiv.Perm (Fin 56) :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (genLine_inj g))

theorem move_filter (P : Equiv.Perm (Fin 49)) (L : Equiv.Perm (Fin 56))
    (h : ∀ i l, affineInc (P i) (L l) ↔ affineInc i l)
    (s : Finset (Fin 49)) (l : Fin 56) (keep : Bool) :
    ((s.map P.toEmbedding).filter (fun i => affineInc i (L l) ↔ keep = true)) =
      (s.filter (fun i => affineInc i l ↔ keep = true)).map P.toEmbedding := by
  classical
  rw [Finset.filter_map]
  congr 1
  ext i
  simp only [Function.comp_apply, Equiv.toEmbedding_apply, Finset.mem_filter, h]

theorem wins_map (P : Equiv.Perm (Fin 49)) (L : Equiv.Perm (Fin 56))
    (h : ∀ i l, affineInc (P i) (L l) ↔ affineInc i l) (s : Finset (Fin 49)) :
    WinsFin (s.map P.toEmbedding) ↔ WinsFin s := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have stay (l : Fin 56) :
        (s.map P.toEmbedding).filter (fun i => affineInc i (L l)) =
          (s.filter (fun i => affineInc i l)).map P.toEmbedding := by
      simpa using move_filter P L h s l true
    have leave (l : Fin 56) :
        (s.map P.toEmbedding).filter (fun i => ¬ affineInc i (L l)) =
          (s.filter (fun i => ¬ affineInc i l)).map P.toEmbedding := by
      simpa using move_filter P L h s l false
    have step (l : Fin 56) (hl : 3 ≤ (s.filter fun i => affineInc i l).card) :
        WinsFin ((s.filter (fun i => ¬ affineInc i l)).map P.toEmbedding) ↔
            WinsFin (s.filter fun i => ¬ affineInc i l) := by
      apply ih
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨Finset.filter_subset _ _, ?_⟩
      intro he
      have hc := Finset.card_filter_add_card_filter_not (s := s) (fun i => affineInc i l)
      rw [he] at hc
      omega
    rw [winsFin_step, winsFin_step]
    constructor
    · rintro ⟨l, legal, noWin⟩
      obtain ⟨m, rfl⟩ := L.surjective l
      rw [stay, Finset.card_map] at legal
      rw [leave] at noWin
      exact ⟨m, legal, fun hw => noWin ((step m legal).mpr hw)⟩
    · rintro ⟨l, legal, noWin⟩
      refine ⟨L l, ?_, ?_⟩
      · simpa only [stay, Finset.card_map]
      · rw [leave]
        exact fun hw => noWin ((step l legal).mp hw)

def applyGens : List (Fin 4) → Fin 49 → Fin 49
  | [], i => i
  | g :: gs, i => applyGens gs (genPoint g i)

def pullGens (gs : List (Fin 4)) (s : Finset (Fin 49)) : Finset (Fin 49) :=
  Finset.univ.filter (fun i => applyGens gs i ∈ s)

theorem mem_pullGens (gs : List (Fin 4)) (s : Finset (Fin 49)) (i : Fin 49) :
    i ∈ pullGens gs s ↔ applyGens gs i ∈ s := by
  simp only [pullGens, Finset.mem_filter, Finset.mem_univ, true_and]

theorem pullGens_cons (g : Fin 4) (gs : List (Fin 4)) (s : Finset (Fin 49)) :
    pullGens (g :: gs) s = (pullGens gs s).map (pointPerm g).symm.toEmbedding := by
  classical
  ext i
  simp only [mem_pullGens, applyGens, Finset.mem_map]
  constructor
  · intro hi
    exact ⟨genPoint g i, hi, (pointPerm g).symm_apply_apply i⟩
  · rintro ⟨j, hj, hij⟩
    change (pointPerm g).symm j = i at hij
    have hz : j = genPoint g i := by
      change j = pointPerm g i
      simpa only [Equiv.apply_symm_apply] using congrArg (pointPerm g) hij
    simpa [hz] using hj

theorem wins_pullGens (gs : List (Fin 4)) (s : Finset (Fin 49)) :
    WinsFin (pullGens gs s) ↔ WinsFin s := by
  induction gs with
  | nil =>
    have hs : pullGens [] s = s := by ext i; simp only [mem_pullGens, applyGens]
    rw [hs]
  | cons g gs ih =>
    rw [pullGens_cons]
    refine (wins_map (pointPerm g).symm (linePerm g).symm ?_ _).trans ih
    intro i l
    have hi := (genInc g ((pointPerm g).symm i) ((linePerm g).symm l)).symm
    change affineInc ((pointPerm g).symm i) ((linePerm g).symm l) ↔
      affineInc (pointPerm g ((pointPerm g).symm i)) (linePerm g ((linePerm g).symm l)) at hi
    simpa only [Equiv.apply_symm_apply] using hi

/-- Instructions for the pullback of the affine map encoded by the certificate:
multiply y by a power of 3, add between 0 and 6 copies of x and of 1,
and optionally apply the x reflection. -/
def generators (k : Fin 588) : List (Fin 4) :=
  let log := match k.val / 49 % 6 with
    | 0 => 0
    | 1 => 2
    | 2 => 1
    | 3 => 4
    | 4 => 5
    | _ => 3
  List.replicate log 0 ++
    List.replicate (k.val / 7 % 7) 1 ++
    List.replicate (k.val % 7) 2 ++
    List.replicate (k.val / 294) 3

end OMA.Plane7
namespace OMA.Plane7

open Classical

def fastBit (b : Nat) (i : Fin 49) : Bool :=
  decide (b / 2 ^ i.val % 2 = 1)

theorem fastBit_eq (b : Nat) (i : Fin 49) : fastBit b i = b.testBit i.val := by
  rw [fastBit, Nat.testBit_eq_decide_div_mod_eq]

def board (b : Nat) : Finset (Fin 49) :=
  Finset.univ.filter fun i => b.testBit i.val = true

theorem mem_board (b : Nat) (i : Fin 49) : i ∈ board b ↔ b.testBit i.val = true := by
  simp [board]

def makeMask (keep : Fin 49 → Bool) : List (Fin 49) → Nat
  | [] => 0
  | i :: is => (if keep i then 2 ^ i.val else 0) ||| makeMask keep is

theorem testBit_mask (keep : Fin 49 → Bool) (xs : List (Fin 49)) (i : Fin 49) :
    (makeMask keep xs).testBit i.val = true ↔ i ∈ xs ∧ keep i = true := by
  induction xs with
  | nil => simp [makeMask]
  | cons j js ih =>
      by_cases hji : j = i
      · subst j
        cases hk : keep i <;> simp [makeMask, hk, ih]
      · have hv : j.val ≠ i.val := fun h => hji (Fin.ext h)
        cases hk : keep j <;>
          simp [makeMask, hk, ih, hv, Ne.symm hji]

def linePoints (l : Fin 56) : List (Fin 49) :=
  (List.finRange 7).map fun i =>
    if l.val < 7 then loc l.val i.val
    else loc i.val (((l.val - 7) / 7) * i.val + (l.val - 7) % 7)

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000 in
theorem mem_linePoints : ∀ l i, i ∈ linePoints l ↔ affineInc i l := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem nodup_linePoints : ∀ l, (linePoints l).Nodup := by
  decide +kernel

def legal (b : Nat) (l : Fin 56) : Bool :=
  decide (3 ≤ (linePoints l).countP (fastBit b))

theorem legal_iff (b : Nat) (l : Fin 56) : legal b l = true ↔
    3 ≤ ((board b).filter fun i => affineInc i l).card := by
  have hs : ((linePoints l).filter (fastBit b)).toFinset =
      (board b).filter (fun i => affineInc i l) := by
    ext i
    simp [fastBit_eq, mem_linePoints, mem_board, and_comm]
  rw [legal, decide_eq_true_eq, List.countP_eq_length_filter, ← hs,
    List.toFinset_card_of_nodup ((nodup_linePoints l).filter _)]

def lineMask (l : Fin 56) : Nat :=
  makeMask (fun _ => true) (linePoints l)

def erase (b : Nat) (l : Fin 56) : Nat :=
  b ^^^ (b &&& lineMask l)

theorem board_erase (b : Nat) (l : Fin 56) :
    board (erase b l) = (board b).filter (fun i => ¬ affineInc i l) := by
  ext i
  simp only [mem_board, Finset.mem_filter, erase, Nat.testBit_xor, Nat.testBit_and]
  have hm : (lineMask l).testBit i.val = decide (affineInc i l) := by
    apply Bool.eq_iff_iff.mpr
    simp [lineMask, testBit_mask, mem_linePoints]
  rw [hm]
  cases h : b.testBit i.val <;> by_cases hi : affineInc i l <;> simp [hi]

theorem erase_lt (b : Nat) (l : Fin 56) (hl : legal b l = true) :
    (board (erase b l)).card < (board b).card := by
  rw [board_erase]
  have h := Finset.card_filter_add_card_filter_not (s := board b) (fun i => affineInc i l)
  have hpos := (legal_iff b l).mp hl
  omega

def permute (b : Nat) (k : Fin 588) : Nat :=
  if k = 0 then b else
  let gs := generators k
  makeMask (fun i => fastBit b (applyGens gs i)) (List.finRange 49)

theorem board_permute (b : Nat) (k : Fin 588) :
    board (permute b k) = pullGens (generators k) (board b) := by
  ext i
  by_cases hk : k = 0
  · subst k
    simp [permute, mem_board, mem_pullGens, generators, applyGens]
  · simp [permute, hk, mem_board, testBit_mask, fastBit_eq, mem_pullGens]

theorem card_pullGens (gs : List (Fin 4)) (s : Finset (Fin 49)) :
    (pullGens gs s).card = s.card := by
  induction gs with
  | nil => congr 1; ext i; simp only [mem_pullGens, applyGens]
  | cons g gs ih => rw [pullGens_cons, Finset.card_map, ih]

structure Reply where
  move : Fin 56
  response : Fin 56
  symmetry : Fin 588
  targetIndex : Nat

structure Row where
  state : Nat
  replies : List Reply

def checkReply (states : Array Nat) (s : Nat) (l : Fin 56) (r : Reply) : Bool :=
  let child := erase s l
  l == r.move && legal child r.response &&
    states[r.targetIndex]? == some (permute (erase child r.response) r.symmetry)

def checkRow (states : Array Nat) (r : Row) : Bool :=
  (List.finRange 56).all fun l =>
    !legal r.state l || r.replies.any (checkReply states r.state l)

def checkRows (states : Array Nat) (rows : List Row) : Bool :=
  rows.all (checkRow states)

structure CheckedRows (states : Array Nat) (rows : List Row) : Prop where
  checked : checkRows states rows = true

theorem CheckedRows.append {states : Array Nat} {left right : List Row}
    (hl : CheckedRows states left) (hr : CheckedRows states right) :
    CheckedRows states (left ++ right) :=
  ⟨by simp only [checkRows, List.all_append,
        show left.all (checkRow states) = true from hl.checked,
        show right.all (checkRow states) = true from hr.checked, Bool.and_true]⟩

theorem CheckedRows.translate {states : Array Nat} {rows : List Row}
    (hs : (rows.map Row.state).toArray = states) (h : CheckedRows states rows) :
    CheckedRows (rows.map Row.state).toArray rows :=
  hs.symm ▸ h

theorem isLosing (rows : List Row) (h : CheckedRows (rows.map Row.state).toArray rows) :
    ∀ b ∈ rows.map Row.state, ¬ WinsFin (board b) := by
  have general (n : Nat) :
      ∀ b ∈ rows.map Row.state, (board b).card = n → ¬ WinsFin (board b) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro b hb hn hw
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
      rw [winsFin_step] at hw
      obtain ⟨l, hl, hlose⟩ := hw
      have openMove := (legal_iff r.state l).mpr hl
      have checked := List.all_eq_true.mp (List.all_eq_true.mp h.checked r hr) l (List.mem_finRange _)
      rw [openMove] at checked
      have response : r.replies.any (checkReply (rows.map Row.state).toArray r.state l) =
          true := by simpa using checked
      obtain ⟨reply, _, good⟩ := List.any_eq_true.mp response
      simp only [checkReply, Bool.and_eq_true, beq_iff_eq] at good
      obtain ⟨⟨_, hlegal⟩, htarget⟩ := good
      let child := erase r.state l
      let next := erase child reply.response
      let permuted := permute next reply.symmetry
      have included : permuted ∈ rows.map Row.state := by
        apply List.mem_of_getElem?
        simpa [child, next, permuted] using htarget
      have smaller : (board permuted).card < n := by
        rw [board_permute, card_pullGens, ← hn]
        exact lt_trans (erase_lt child reply.response hlegal) (erase_lt r.state l openMove)
      have hnoperm := ih _ smaller permuted included rfl
      have hnonext : ¬ WinsFin (board next) := by
        intro hwin
        apply hnoperm
        exact (board_permute next reply.symmetry).symm ▸ (wins_pullGens _ _).mpr hwin
      apply hlose
      rw [← board_erase, winsFin_step]
      refine ⟨reply.response, (legal_iff child _).mp hlegal, ?_⟩
      rw [← board_erase]
      exact hnonext
  exact fun b hb => general _ b hb rfl

end OMA.Plane7
namespace OMA.Plane7

/-- Complete defender responses for representatives of losing positions. -/
def chunk0 : List Row := [
  ⟨562949953404928, [⟨2, 7, 0, 1⟩, ⟨3, 7, 0, 200⟩, ⟨4, 7, 0, 319⟩, ⟨5, 7, 294, 200⟩, ⟨6, 7, 294, 1⟩, ⟨7, 2, 0, 1⟩,
    ⟨8, 2, 1, 1⟩, ⟨9, 2, 2, 1⟩, ⟨10, 2, 3, 1⟩, ⟨11, 2, 4, 1⟩, ⟨12, 2, 5, 1⟩, ⟨13, 2, 6, 1⟩,
    ⟨14, 2, 7, 1⟩, ⟨15, 2, 8, 1⟩, ⟨16, 2, 9, 1⟩, ⟨17, 2, 10, 1⟩, ⟨18, 2, 11, 1⟩, ⟨19, 2, 12, 1⟩,
    ⟨20, 2, 13, 1⟩, ⟨21, 2, 14, 1⟩, ⟨22, 2, 15, 1⟩, ⟨23, 2, 16, 1⟩, ⟨24, 2, 17, 1⟩, ⟨25, 2, 18, 1⟩,
    ⟨26, 2, 19, 1⟩, ⟨27, 2, 20, 1⟩, ⟨28, 2, 21, 1⟩, ⟨29, 2, 22, 1⟩, ⟨30, 2, 23, 1⟩, ⟨31, 2, 24, 1⟩,
    ⟨32, 2, 25, 1⟩, ⟨33, 2, 26, 1⟩, ⟨34, 2, 27, 1⟩, ⟨35, 2, 28, 1⟩, ⟨36, 2, 29, 1⟩, ⟨37, 2, 30, 1⟩,
    ⟨38, 2, 31, 1⟩, ⟨39, 2, 32, 1⟩, ⟨40, 2, 33, 1⟩, ⟨41, 2, 34, 1⟩, ⟨42, 2, 35, 1⟩, ⟨43, 2, 36, 1⟩,
    ⟨44, 2, 37, 1⟩, ⟨45, 2, 38, 1⟩, ⟨46, 2, 39, 1⟩, ⟨47, 2, 40, 1⟩, ⟨48, 2, 41, 1⟩, ⟨49, 2, 42, 1⟩,
    ⟨50, 2, 43, 1⟩, ⟨51, 2, 44, 1⟩, ⟨52, 2, 45, 1⟩, ⟨53, 2, 46, 1⟩, ⟨54, 2, 47, 1⟩, ⟨55, 2, 48, 1⟩]⟩
]

def chunk1 : List Row := [
  ⟨558517274542080, [⟨3, 4, 0, 2⟩, ⟨4, 3, 0, 2⟩, ⟨5, 3, 0, 4⟩, ⟨6, 3, 0, 5⟩, ⟨8, 9, 0, 6⟩, ⟨9, 8, 0, 6⟩,
    ⟨10, 11, 102, 6⟩, ⟨11, 8, 99, 6⟩, ⟨12, 9, 54, 6⟩, ⟨13, 8, 6, 6⟩, ⟨14, 8, 0, 29⟩, ⟨15, 10, 0, 56⟩,
    ⟨16, 11, 0, 122⟩, ⟨17, 10, 0, 158⟩, ⟨18, 11, 0, 183⟩, ⟨19, 10, 3, 122⟩, ⟨20, 13, 6, 29⟩, ⟨21, 8, 50, 158⟩,
    ⟨22, 8, 49, 183⟩, ⟨23, 13, 49, 56⟩, ⟨24, 8, 50, 56⟩, ⟨25, 8, 49, 122⟩, ⟨26, 12, 54, 29⟩, ⟨27, 13, 49, 158⟩,
    ⟨28, 9, 100, 183⟩, ⟨29, 9, 100, 122⟩, ⟨30, 9, 98, 158⟩, ⟨31, 9, 98, 56⟩, ⟨32, 11, 102, 29⟩, ⟨33, 12, 98, 183⟩,
    ⟨34, 12, 98, 122⟩, ⟨35, 9, 149, 158⟩, ⟨36, 9, 147, 122⟩, ⟨37, 9, 147, 183⟩, ⟨38, 10, 150, 29⟩, ⟨39, 12, 147, 56⟩,
    ⟨40, 12, 147, 158⟩, ⟨41, 9, 149, 56⟩, ⟨42, 8, 197, 183⟩, ⟨43, 8, 196, 158⟩, ⟨44, 9, 198, 29⟩, ⟨45, 13, 196, 122⟩,
    ⟨46, 8, 197, 122⟩, ⟨47, 8, 196, 56⟩, ⟨48, 13, 196, 183⟩, ⟨49, 10, 248, 158⟩, ⟨50, 8, 246, 29⟩, ⟨51, 10, 248, 56⟩,
    ⟨52, 10, 245, 183⟩, ⟨53, 11, 245, 158⟩, ⟨54, 10, 245, 122⟩, ⟨55, 11, 245, 56⟩]⟩,
  ⟨558483187433472, [⟨5, 6, 0, 3⟩, ⟨6, 5, 0, 3⟩]⟩,
  ⟨0, []⟩,
  ⟨554187683266560, [⟨4, 6, 0, 3⟩, ⟨6, 4, 0, 3⟩]⟩,
  ⟨4363149901824, [⟨4, 5, 0, 3⟩, ⟨5, 4, 0, 3⟩]⟩,
  ⟨531921213849600, [⟨3, 4, 0, 7⟩, ⟨4, 3, 0, 7⟩, ⟨5, 3, 0, 8⟩, ⟨6, 3, 0, 9⟩, ⟨10, 11, 0, 10⟩, ⟨11, 10, 0, 10⟩,
    ⟨12, 10, 50, 10⟩, ⟨13, 10, 6, 10⟩, ⟨14, 51, 0, 11⟩, ⟨15, 29, 0, 12⟩, ⟨20, 30, 0, 20⟩, ⟨21, 52, 0, 24⟩,
    ⟨26, 50, 0, 27⟩, ⟨29, 15, 0, 12⟩, ⟨30, 20, 0, 20⟩, ⟨35, 52, 247, 20⟩, ⟨36, 50, 247, 12⟩, ⟨44, 20, 247, 24⟩,
    ⟨46, 15, 247, 27⟩, ⟨50, 26, 0, 27⟩, ⟨51, 14, 0, 11⟩, ⟨52, 21, 0, 24⟩]⟩,
  ⟨531888749936640, [⟨5, 6, 0, 3⟩, ⟨6, 5, 0, 3⟩]⟩,
  ⟨527797793587200, [⟨4, 6, 0, 3⟩, ⟨6, 4, 0, 3⟩]⟩
]

def chunk2 : List Row := [
  ⟨4155380858880, [⟨4, 5, 0, 3⟩, ⟨5, 4, 0, 3⟩]⟩,
  ⟨425536971079680, [⟨12, 13, 0, 3⟩, ⟨13, 12, 0, 3⟩]⟩,
  ⟨213599561711616, []⟩,
  ⟨388958882103296, [⟨5, 6, 0, 13⟩, ⟨6, 5, 0, 13⟩, ⟨10, 11, 0, 14⟩, ⟨11, 10, 0, 14⟩, ⟨14, 10, 0, 15⟩, ⟨36, 5, 0, 16⟩,
    ⟨46, 5, 0, 17⟩, ⟨50, 6, 0, 18⟩, ⟨51, 14, 0, 19⟩]⟩,
  ⟨6643777536, []⟩,
  ⟨282574689665024, []⟩,
  ⟨70918701318144, []⟩,
  ⟨316663710875648, []⟩,
  ⟨105557545451520, []⟩,
  ⟨1651549143040, []⟩,
  ⟨70645836677120, []⟩,
  ⟨108881934024704, [⟨3, 4, 0, 21⟩, ⟨4, 3, 0, 21⟩, ⟨12, 13, 0, 22⟩, ⟨13, 12, 0, 22⟩, ⟨14, 13, 231, 16⟩, ⟨35, 4, 145, 15⟩,
    ⟨44, 4, 0, 23⟩, ⟨51, 52, 374, 18⟩, ⟨52, 51, 374, 18⟩]⟩,
  ⟨108851651149824, []⟩,
  ⟨105557428011008, []⟩,
  ⟨36284085043200, []⟩,
  ⟨319423277694976, [⟨3, 4, 0, 25⟩, ⟨4, 3, 0, 25⟩, ⟨10, 11, 0, 26⟩, ⟨11, 10, 0, 26⟩, ⟨14, 15, 208, 19⟩, ⟨15, 14, 208, 19⟩,
    ⟨35, 4, 28, 23⟩, ⟨46, 11, 111, 19⟩, ⟨51, 14, 294, 18⟩]⟩,
  ⟨319408127868928, []⟩,
  ⟨283682657009664, []⟩,
  ⟨496440388354048, [⟨5, 36, 34, 17⟩, ⟨6, 51, 277, 18⟩, ⟨12, 13, 5, 26⟩, ⟨13, 12, 5, 26⟩, ⟨14, 20, 0, 28⟩, ⟨20, 13, 246, 19⟩,
    ⟨36, 5, 34, 17⟩, ⟨44, 12, 95, 28⟩, ⟨51, 6, 277, 18⟩]⟩,
  ⟨72576491585536, []⟩
]

def chunk3 : List Row := [
  ⟨267073120894976, [⟨3, 4, 0, 30⟩, ⟨4, 3, 0, 30⟩, ⟨5, 3, 0, 31⟩, ⟨6, 3, 0, 32⟩, ⟨9, 51, 0, 11⟩, ⟨10, 27, 0, 33⟩,
    ⟨11, 33, 147, 24⟩, ⟨12, 19, 0, 35⟩, ⟨13, 28, 6, 12⟩, ⟨15, 29, 0, 40⟩, ⟨19, 12, 0, 35⟩, ⟨20, 35, 82, 11⟩,
    ⟨21, 33, 0, 43⟩, ⟨26, 33, 0, 46⟩, ⟨27, 10, 0, 33⟩, ⟨28, 13, 6, 12⟩, ⟨29, 15, 0, 40⟩, ⟨33, 11, 147, 24⟩,
    ⟨35, 20, 82, 11⟩, ⟨36, 50, 0, 49⟩, ⟨39, 12, 0, 52⟩, ⟨42, 15, 253, 40⟩, ⟨45, 13, 246, 27⟩, ⟨49, 12, 0, 55⟩,
    ⟨50, 28, 246, 49⟩, ⟨51, 9, 0, 11⟩]⟩,
  ⟨267043886596096, [⟨5, 6, 0, 3⟩, ⟨6, 5, 0, 3⟩]⟩,
  ⟨263911781695488, [⟨4, 6, 0, 3⟩, ⟨6, 4, 0, 3⟩]⟩,
  ⟨3190086959104, [⟨4, 5, 0, 3⟩, ⟨5, 4, 0, 3⟩]⟩,
  ⟨161105473175552, [⟨3, 4, 47, 25⟩, ⟨4, 3, 47, 25⟩, ⟨9, 13, 207, 26⟩, ⟨13, 9, 207, 26⟩, ⟨15, 9, 288, 28⟩, ⟨20, 4, 61, 14⟩,
    ⟨42, 3, 0, 34⟩, ⟨45, 13, 207, 28⟩, ⟨51, 9, 247, 19⟩]⟩,
  ⟨142946175287296, []⟩,
  ⟨55682279669760, [⟨3, 5, 0, 36⟩, ⟨5, 3, 0, 36⟩, ⟨9, 13, 95, 26⟩, ⟨13, 9, 95, 26⟩, ⟨20, 13, 0, 37⟩, ⟨26, 9, 234, 18⟩,
    ⟨33, 3, 0, 38⟩, ⟨42, 49, 180, 15⟩, ⟨49, 42, 180, 15⟩, ⟨51, 9, 0, 39⟩]⟩,
  ⟨52795885486080, []⟩,
  ⟨52914030641152, []⟩,
  ⟨35888746725376, []⟩,
  ⟨2218384162816, []⟩,
  ⟨123973366972416, [⟨3, 6, 303, 13⟩, ⟨6, 3, 303, 13⟩, ⟨9, 10, 0, 15⟩, ⟨10, 9, 0, 15⟩, ⟨19, 3, 0, 41⟩, ⟨20, 6, 313, 18⟩,
    ⟨35, 20, 0, 42⟩, ⟨36, 50, 7, 28⟩, ⟨50, 20, 277, 22⟩, ⟨51, 9, 0, 19⟩]⟩,
  ⟨53328461430784, []⟩,
  ⟨88235942346752, []⟩,
  ⟨106267263631360, [⟨3, 4, 0, 44⟩, ⟨4, 3, 0, 44⟩, ⟨9, 26, 248, 26⟩, ⟨11, 4, 99, 23⟩, ⟨26, 9, 248, 26⟩, ⟨27, 4, 241, 15⟩,
    ⟨28, 35, 59, 18⟩, ⟨35, 28, 59, 18⟩, ⟨51, 3, 0, 45⟩]⟩
]

def chunk4 : List Row := [
  ⟨106240311033856, []⟩,
  ⟨70524436742144, []⟩,
  ⟨212078178598912, [⟨3, 5, 35, 36⟩, ⟨5, 3, 35, 36⟩, ⟨9, 21, 248, 26⟩, ⟨12, 5, 0, 47⟩, ⟨19, 3, 262, 38⟩, ⟨20, 19, 342, 18⟩,
    ⟨21, 9, 248, 26⟩, ⟨27, 21, 259, 39⟩, ⟨28, 5, 0, 48⟩, ⟨51, 9, 183, 42⟩]⟩,
  ⟨70369960525824, []⟩,
  ⟨140738763423744, []⟩,
  ⟨178834963955712, [⟨4, 5, 0, 50⟩, ⟨5, 4, 0, 50⟩, ⟨9, 15, 72, 41⟩, ⟨15, 9, 72, 41⟩, ⟨20, 15, 269, 45⟩, ⟨26, 20, 412, 13⟩,
    ⟨29, 15, 7, 28⟩, ⟨35, 20, 82, 39⟩, ⟨45, 5, 0, 51⟩, ⟨51, 9, 247, 19⟩]⟩,
  ⟨175921902387200, []⟩,
  ⟨35210150281216, []⟩,
  ⟨126034909331456, [⟨5, 36, 31, 22⟩, ⟨6, 5, 0, 53⟩, ⟨9, 11, 279, 26⟩, ⟨11, 9, 279, 26⟩, ⟨33, 11, 84, 28⟩, ⟨35, 11, 46, 19⟩,
    ⟨36, 5, 31, 22⟩, ⟨49, 6, 0, 54⟩, ⟨51, 9, 76, 19⟩]⟩,
  ⟨3388997632, []⟩,
  ⟨2749987028992, []⟩,
  ⟨126187355504640, [⟨5, 6, 141, 13⟩, ⟨6, 5, 141, 13⟩, ⟨9, 5, 48, 22⟩, ⟨13, 9, 16, 21⟩, ⟨19, 13, 118, 42⟩, ⟨35, 42, 180, 14⟩,
    ⟨39, 6, 0, 54⟩, ⟨42, 19, 180, 15⟩, ⟨51, 9, 223, 38⟩]⟩,
  ⟨520848213540864, [⟨3, 4, 0, 57⟩, ⟨4, 3, 0, 57⟩, ⟨5, 3, 0, 58⟩, ⟨6, 3, 0, 59⟩, ⟨8, 50, 246, 55⟩, ⟨9, 21, 49, 52⟩,
    ⟨11, 21, 0, 60⟩, ⟨12, 38, 0, 66⟩, ⟨13, 24, 0, 72⟩, ⟨14, 42, 0, 78⟩, ⟨16, 21, 0, 79⟩, ⟨17, 42, 0, 84⟩,
    ⟨19, 21, 0, 89⟩, ⟨20, 8, 0, 91⟩, ⟨21, 9, 49, 52⟩, ⟨22, 37, 0, 92⟩, ⟨24, 13, 0, 72⟩, ⟨27, 20, 0, 98⟩,
    ⟨28, 31, 0, 103⟩, ⟨29, 8, 0, 106⟩, ⟨31, 28, 0, 103⟩, ⟨32, 9, 0, 107⟩, ⟨37, 22, 0, 92⟩, ⟨38, 12, 0, 66⟩,
    ⟨41, 9, 0, 108⟩, ⟨42, 14, 0, 78⟩, ⟨46, 9, 0, 112⟩, ⟨47, 12, 0, 113⟩, ⟨50, 8, 246, 55⟩, ⟨52, 22, 0, 115⟩,
    ⟨54, 9, 0, 116⟩]⟩,
  ⟨520824914182144, [⟨5, 6, 0, 3⟩, ⟨6, 5, 0, 3⟩]⟩
]

def chunk5 : List Row := [
  ⟨518992573759488, [⟨4, 6, 0, 3⟩, ⟨6, 4, 0, 3⟩]⟩,
  ⟨1878511321088, [⟨4, 5, 0, 3⟩, ⟨5, 4, 0, 3⟩]⟩,
  ⟨309187259138048, [⟨3, 9, 0, 61⟩, ⟨5, 42, 0, 62⟩, ⟨6, 9, 0, 63⟩, ⟨8, 9, 208, 26⟩, ⟨9, 8, 208, 26⟩, ⟨16, 9, 0, 64⟩,
    ⟨32, 3, 86, 61⟩, ⟨38, 32, 0, 65⟩, ⟨42, 5, 0, 62⟩, ⟨46, 9, 194, 19⟩]⟩,
  ⟨291456480706560, []⟩,
  ⟨290272218972160, []⟩,
  ⟨1185482276864, []⟩,
  ⟨282643212009472, []⟩,
  ⟨17678160887808, []⟩,
  ⟨97398726590464, [⟨4, 17, 132, 37⟩, ⟨6, 4, 0, 67⟩, ⟨8, 4, 0, 68⟩, ⟨9, 4, 0, 69⟩, ⟨11, 32, 0, 70⟩, ⟨17, 4, 132, 37⟩,
    ⟨24, 42, 0, 71⟩, ⟨28, 4, 282, 37⟩, ⟨32, 11, 0, 70⟩, ⟨42, 24, 0, 71⟩]⟩,
  ⟨618617896960, []⟩,
  ⟨88510828642304, []⟩,
  ⟨79783446708224, []⟩,
  ⟨17678630649856, []⟩,
  ⟨70439208484864, []⟩,
  ⟨230555526365184, [⟨5, 19, 114, 17⟩, ⟨6, 5, 0, 73⟩, ⟨8, 27, 89, 61⟩, ⟨9, 5, 0, 74⟩, ⟨12, 42, 0, 75⟩, ⟨19, 5, 114, 17⟩,
    ⟨27, 8, 89, 61⟩, ⟨31, 9, 0, 76⟩, ⟨41, 27, 0, 77⟩, ⟨42, 12, 0, 75⟩]⟩,
  ⟨1681915904, []⟩,
  ⟨211106840707072, []⟩,
  ⟨70576513220608, []⟩,
  ⟨212274467831808, []⟩,
  ⟨141357041582080, []⟩,
  ⟨220110304313344, [⟨3, 6, 312, 13⟩, ⟨6, 3, 312, 13⟩, ⟨8, 3, 253, 41⟩, ⟨9, 6, 315, 18⟩, ⟨21, 27, 245, 26⟩, ⟨27, 21, 245, 26⟩,
    ⟨28, 21, 214, 28⟩, ⟨32, 27, 150, 19⟩]⟩,
  ⟨371296714096640, [⟨5, 6, 59, 73⟩, ⟨6, 5, 59, 73⟩, ⟨9, 5, 62, 22⟩, ⟨11, 9, 0, 64⟩, ⟨14, 9, 0, 80⟩, ⟨19, 5, 143, 22⟩,
    ⟨22, 5, 74, 74⟩, ⟨28, 5, 0, 81⟩, ⟨38, 28, 0, 82⟩, ⟨42, 5, 0, 83⟩]⟩,
  ⟨70987223662592, []⟩,
  ⟨299072535658496, []⟩
]

def chunk6 : List Row := [
  ⟨19246822195200, []⟩,
  ⟨351849097986048, []⟩,
  ⟨502620233924608, [⟨4, 6, 48, 67⟩, ⟨6, 4, 48, 67⟩, ⟨9, 6, 0, 85⟩, ⟨12, 24, 0, 86⟩, ⟨14, 27, 0, 87⟩, ⟨24, 12, 0, 86⟩,
    ⟨27, 14, 0, 87⟩, ⟨32, 6, 0, 88⟩, ⟨54, 12, 85, 86⟩]⟩,
  ⟨1104410574848, []⟩,
  ⟨351982770454528, []⟩,
  ⟨149535200378880, []⟩,
  ⟨142346289152, []⟩,
  ⟨309740231983104, [⟨5, 6, 72, 53⟩, ⟨6, 5, 72, 53⟩, ⟨9, 46, 256, 82⟩, ⟨14, 42, 0, 90⟩, ⟨16, 5, 143, 22⟩, ⟨24, 5, 135, 22⟩,
    ⟨42, 14, 0, 90⟩, ⟨46, 9, 256, 82⟩, ⟨50, 5, 57, 17⟩]⟩,
  ⟨9002326949888, []⟩,
  ⟨370695607418880, [⟨4, 27, 95, 42⟩, ⟨6, 32, 184, 39⟩, ⟨9, 13, 96, 26⟩, ⟨13, 9, 96, 26⟩, ⟨14, 9, 279, 48⟩, ⟨27, 4, 95, 42⟩,
    ⟨32, 6, 184, 39⟩, ⟨47, 6, 248, 85⟩, ⟨50, 13, 79, 38⟩, ⟨52, 9, 95, 47⟩]⟩,
  ⟨98011904475136, [⟨3, 6, 381, 53⟩, ⟨6, 3, 381, 53⟩, ⟨8, 27, 0, 93⟩, ⟨9, 16, 0, 94⟩, ⟨16, 9, 0, 94⟩, ⟨27, 8, 0, 93⟩,
    ⟨32, 3, 0, 95⟩, ⟨41, 3, 0, 96⟩, ⟨42, 3, 0, 97⟩, ⟨52, 3, 65, 96⟩]⟩,
  ⟨18709020147712, []⟩,
  ⟨71468931088384, []⟩,
  ⟨88116085915648, []⟩,
  ⟨79319456022528, []⟩,
  ⟨80402324652032, []⟩,
  ⟨309054710743040, [⟨4, 8, 95, 42⟩, ⟨6, 4, 0, 99⟩, ⟨8, 4, 95, 42⟩, ⟨13, 8, 171, 45⟩, ⟨14, 8, 0, 100⟩, ⟨17, 4, 0, 101⟩,
    ⟨32, 4, 71, 42⟩, ⟨41, 32, 0, 102⟩, ⟨42, 32, 248, 45⟩]⟩,
  ⟨1168369516544, []⟩,
  ⟨17610573873152, []⟩,
  ⟨291370585554944, []⟩,
  ⟨281565175218176, []⟩
]

def chunk7 : List Row := [
  ⟨449860381704192, [⟨4, 6, 15, 99⟩, ⟨6, 4, 15, 99⟩, ⟨9, 6, 162, 88⟩, ⟨13, 6, 0, 104⟩, ⟨14, 6, 0, 105⟩, ⟨29, 32, 259, 16⟩,
    ⟨32, 29, 259, 16⟩, ⟨38, 32, 126, 36⟩, ⟨42, 32, 94, 96⟩, ⟨47, 6, 18, 85⟩]⟩,
  ⟨1242323484672, []⟩,
  ⟨155830976512, []⟩,
  ⟨371090752798720, [⟨3, 6, 379, 73⟩, ⟨6, 3, 379, 73⟩, ⟨9, 11, 0, 14⟩, ⟨11, 3, 98, 41⟩, ⟨14, 3, 179, 96⟩, ⟨22, 3, 171, 96⟩,
    ⟨32, 6, 407, 18⟩, ⟨50, 22, 122, 14⟩]⟩,
  ⟨493221767544832, [⟨4, 6, 29, 67⟩, ⟨6, 4, 29, 67⟩, ⟨8, 6, 172, 85⟩, ⟨11, 8, 2, 22⟩, ⟨31, 6, 149, 85⟩, ⟨37, 31, 164, 16⟩,
    ⟨42, 6, 31, 39⟩, ⟨46, 4, 175, 42⟩]⟩,
  ⟨502017457913856, [⟨3, 6, 376, 53⟩, ⟨6, 3, 376, 53⟩, ⟨8, 6, 134, 105⟩, ⟨11, 16, 130, 68⟩, ⟨13, 6, 41, 63⟩, ⟨16, 11, 130, 68⟩,
    ⟨37, 13, 0, 109⟩, ⟨42, 6, 0, 110⟩, ⟨46, 11, 0, 111⟩]⟩,
  ⟨79714664316928, []⟩,
  ⟨73215770624, []⟩,
  ⟨149550899658752, []⟩,
  ⟨221573743116288, [⟨4, 6, 408, 99⟩, ⟨6, 4, 408, 99⟩, ⟨8, 11, 249, 26⟩, ⟨11, 8, 249, 26⟩, ⟨21, 11, 194, 19⟩, ⟨32, 4, 175, 42⟩,
    ⟨42, 6, 278, 39⟩, ⟨52, 8, 1, 19⟩]⟩,
  ⟨378869278310400, [⟨4, 6, 349, 99⟩, ⟨6, 4, 349, 99⟩, ⟨8, 6, 8, 85⟩, ⟨9, 8, 123, 96⟩, ⟨19, 6, 0, 114⟩, ⟨22, 8, 154, 16⟩,
    ⟨28, 42, 75, 36⟩, ⟨42, 8, 180, 16⟩, ⟨54, 42, 259, 96⟩]⟩,
  ⟨636200419328, []⟩,
  ⟨167336971599872, [⟨3, 6, 430, 53⟩, ⟨6, 3, 430, 53⟩, ⟨8, 9, 264, 48⟩, ⟨9, 8, 264, 48⟩, ⟨17, 3, 94, 95⟩, ⟨21, 24, 248, 90⟩,
    ⟨24, 8, 50, 68⟩, ⟨37, 3, 65, 96⟩, ⟨47, 8, 80, 50⟩, ⟨50, 8, 122, 15⟩]⟩
]

def chunk8 : List Row := [
  ⟨221641992830976, [⟨3, 11, 0, 117⟩, ⟨5, 16, 139, 62⟩, ⟨6, 42, 0, 118⟩, ⟨8, 52, 183, 94⟩, ⟨11, 3, 0, 117⟩, ⟨12, 42, 0, 119⟩,
    ⟨16, 5, 139, 62⟩, ⟨32, 11, 0, 120⟩, ⟨37, 16, 0, 121⟩, ⟨42, 6, 0, 118⟩, ⟨52, 8, 183, 94⟩]⟩,
  ⟨150718992351232, []⟩,
  ⟨1172727398400, []⟩,
  ⟨79237985861632, []⟩,
  ⟨140823459004416, []⟩,
  ⟨72018150031360, []⟩,
  ⟨478781106028544, [⟨3, 4, 0, 123⟩, ⟨4, 3, 0, 123⟩, ⟨5, 3, 0, 124⟩, ⟨6, 3, 0, 125⟩, ⟨8, 25, 1, 72⟩, ⟨9, 44, 200, 12⟩,
    ⟨10, 28, 150, 27⟩, ⟨12, 55, 245, 116⟩, ⟨13, 23, 0, 126⟩, ⟨14, 35, 0, 131⟩, ⟨17, 29, 0, 135⟩, ⟨18, 46, 0, 138⟩,
    ⟨19, 25, 4, 89⟩, ⟨20, 21, 0, 141⟩, ⟨21, 28, 0, 142⟩, ⟨23, 13, 0, 126⟩, ⟨25, 8, 1, 72⟩, ⟨28, 10, 150, 27⟩,
    ⟨29, 17, 0, 135⟩, ⟨32, 21, 0, 143⟩, ⟨33, 12, 0, 146⟩, ⟨35, 14, 0, 131⟩, ⟨38, 44, 0, 149⟩, ⟨41, 9, 149, 60⟩,
    ⟨43, 8, 0, 150⟩, ⟨44, 9, 200, 12⟩, ⟨46, 18, 0, 138⟩, ⟨51, 8, 0, 153⟩, ⟨53, 14, 0, 155⟩, ⟨54, 19, 257, 89⟩,
    ⟨55, 12, 245, 116⟩]⟩,
  ⟨478768594419712, [⟨5, 6, 0, 3⟩, ⟨6, 5, 0, 3⟩]⟩,
  ⟨475001371230208, [⟨4, 6, 0, 3⟩, ⟨6, 4, 0, 3⟩]⟩,
  ⟨3791919251456, [⟨4, 5, 0, 3⟩, ⟨5, 4, 0, 3⟩]⟩,
  ⟨194005308538880, [⟨4, 29, 0, 127⟩, ⟨5, 9, 0, 128⟩, ⟨6, 9, 575, 105⟩, ⟨9, 21, 20, 26⟩, ⟨10, 9, 0, 129⟩, ⟨18, 9, 143, 77⟩,
    ⟨21, 9, 20, 26⟩, ⟨25, 5, 0, 130⟩, ⟨28, 6, 519, 88⟩, ⟨29, 4, 0, 127⟩, ⟨55, 6, 88, 114⟩]⟩,
  ⟨53120163905536, []⟩,
  ⟨175931004026880, []⟩,
  ⟨140815334637568, []⟩,
  ⟨175923479445504, []⟩
]

def chunk9 : List Row := [
  ⟨158822131826688, [⟨3, 21, 24, 82⟩, ⟨4, 17, 0, 132⟩, ⟨5, 20, 0, 133⟩, ⟨8, 20, 0, 134⟩, ⟨9, 21, 98, 85⟩, ⟨17, 4, 0, 132⟩,
    ⟨20, 5, 0, 133⟩, ⟨21, 9, 98, 85⟩, ⟨28, 21, 82, 28⟩, ⟨38, 21, 154, 26⟩]⟩,
  ⟨141149817798656, []⟩,
  ⟨17601451261952, []⟩,
  ⟨18013227057152, []⟩,
  ⟨320245122203648, [⟨4, 43, 258, 64⟩, ⟨5, 4, 0, 136⟩, ⟨10, 4, 41, 132⟩, ⟨19, 54, 1, 82⟩, ⟨23, 4, 0, 137⟩, ⟨35, 4, 205, 90⟩,
    ⟨38, 10, 379, 88⟩, ⟨43, 4, 258, 64⟩, ⟨54, 10, 218, 104⟩]⟩,
  ⟨316659361382400, []⟩,
  ⟨319133258350592, []⟩,
  ⟨161912914444288, [⟨3, 5, 0, 139⟩, ⟨5, 3, 0, 139⟩, ⟨9, 21, 92, 118⟩, ⟨12, 3, 0, 140⟩, ⟨19, 25, 4, 90⟩, ⟨21, 9, 92, 118⟩,
    ⟨25, 19, 4, 90⟩, ⟨32, 3, 45, 117⟩, ⟨53, 3, 202, 82⟩]⟩,
  ⟨158339338076160, []⟩,
  ⟨20067160948736, []⟩,
  ⟨337765912805376, [⟨5, 6, 143, 73⟩, ⟨6, 5, 143, 73⟩, ⟨9, 14, 151, 77⟩, ⟨14, 5, 63, 81⟩, ⟨25, 5, 180, 22⟩, ⟨35, 38, 13, 80⟩,
    ⟨38, 5, 251, 22⟩, ⟨55, 38, 47, 21⟩]⟩,
  ⟨337690750877696, [⟨5, 6, 23, 53⟩, ⟨6, 5, 23, 53⟩, ⟨9, 23, 212, 42⟩, ⟨10, 5, 102, 17⟩, ⟨14, 33, 255, 26⟩, ⟨23, 6, 108, 18⟩,
    ⟨33, 14, 255, 26⟩, ⟨35, 14, 82, 28⟩, ⟨38, 33, 75, 19⟩]⟩,
  ⟨336667483308032, [⟨3, 46, 0, 144⟩, ⟨5, 25, 58, 62⟩, ⟨6, 28, 0, 145⟩, ⟨9, 46, 149, 65⟩, ⟨10, 38, 171, 80⟩, ⟨25, 5, 58, 62⟩,
    ⟨28, 6, 0, 145⟩, ⟨33, 38, 261, 15⟩, ⟨38, 10, 171, 80⟩, ⟨46, 3, 0, 144⟩]⟩,
  ⟨55121610276864, []⟩,
  ⟨2338630664192, []⟩,
  ⟨317142159327232, [⟨3, 18, 279, 38⟩, ⟨5, 3, 0, 147⟩, ⟨8, 3, 0, 148⟩, ⟨9, 3, 185, 144⟩, ⟨10, 3, 248, 75⟩, ⟨18, 3, 279, 38⟩,
    ⟨19, 54, 257, 90⟩, ⟨21, 3, 66, 61⟩, ⟨38, 10, 53, 105⟩, ⟨54, 10, 86, 118⟩, ⟨55, 54, 245, 121⟩]⟩,
  ⟨316660959412224, []⟩
]

def chunk10 : List Row := [
  ⟨317072739401728, []⟩,
  ⟨194960519331840, [⟨5, 6, 1, 73⟩, ⟨6, 5, 1, 73⟩, ⟨9, 5, 61, 17⟩, ⟨10, 17, 99, 26⟩, ⟨17, 10, 99, 26⟩, ⟨20, 5, 86, 16⟩,
    ⟨21, 43, 232, 45⟩, ⟨32, 6, 211, 18⟩, ⟨43, 17, 59, 129⟩]⟩,
  ⟨442427953381376, [⟨4, 21, 250, 137⟩, ⟨5, 25, 0, 151⟩, ⟨6, 10, 558, 88⟩, ⟨9, 21, 283, 102⟩, ⟨10, 6, 558, 88⟩, ⟨13, 25, 1, 75⟩,
    ⟨21, 4, 250, 137⟩, ⟨25, 5, 0, 151⟩, ⟨29, 33, 184, 71⟩, ⟨33, 29, 184, 71⟩, ⟨38, 10, 0, 152⟩]⟩,
  ⟨422215820509184, []⟩,
  ⟨160529905614848, []⟩,
  ⟨443518749245440, [⟨5, 6, 19, 13⟩, ⟨6, 5, 19, 13⟩, ⟨9, 5, 255, 22⟩, ⟨10, 9, 18, 21⟩, ⟨14, 9, 80, 38⟩, ⟨20, 5, 167, 22⟩,
    ⟨29, 33, 0, 154⟩, ⟨33, 29, 0, 154⟩]⟩,
  ⟨282850448375808, []⟩,
  ⟨53270085107712, [⟨4, 9, 164, 80⟩, ⟨5, 4, 0, 156⟩, ⟨9, 4, 164, 80⟩, ⟨10, 9, 2, 39⟩, ⟨17, 4, 200, 80⟩, ⟨18, 9, 0, 157⟩,
    ⟨21, 9, 120, 45⟩, ⟨28, 4, 50, 69⟩, ⟨51, 9, 371, 13⟩]⟩,
  ⟨52776700739584, []⟩,
  ⟨354469019648, []⟩,
  ⟨505394820546560, [⟨3, 4, 0, 159⟩, ⟨4, 3, 0, 159⟩, ⟨5, 3, 0, 160⟩, ⟨6, 3, 0, 161⟩, ⟨8, 22, 0, 162⟩, ⟨9, 31, 0, 165⟩,
    ⟨11, 29, 150, 24⟩, ⟨12, 44, 196, 20⟩, ⟨13, 27, 0, 166⟩, ⟨14, 27, 0, 169⟩, ⟨15, 42, 0, 84⟩, ⟨16, 28, 0, 170⟩,
    ⟨19, 38, 3, 131⟩, ⟨20, 24, 0, 172⟩, ⟨22, 8, 0, 162⟩, ⟨24, 29, 0, 173⟩, ⟨27, 11, 53, 66⟩, ⟨28, 16, 0, 170⟩,
    ⟨29, 11, 150, 24⟩, ⟨31, 9, 0, 165⟩, ⟨32, 24, 0, 174⟩, ⟨35, 12, 0, 177⟩, ⟨38, 44, 150, 43⟩, ⟨41, 19, 0, 179⟩,
    ⟨42, 15, 0, 84⟩, ⟨44, 12, 196, 20⟩, ⟨45, 8, 0, 182⟩, ⟨49, 19, 3, 155⟩, ⟨52, 20, 258, 172⟩, ⟨53, 14, 255, 169⟩,
    ⟨54, 49, 245, 155⟩]⟩,
  ⟨505363031916544, [⟨5, 6, 0, 3⟩, ⟨6, 5, 0, 3⟩]⟩,
  ⟨501408977649664, [⟨4, 6, 0, 3⟩, ⟨6, 4, 0, 3⟩]⟩
]

def chunk11 : List Row := [
  ⟨4017405034496, [⟨4, 5, 0, 3⟩, ⟨5, 4, 0, 3⟩]⟩,
  ⟨214572380192768, [⟨3, 29, 254, 75⟩, ⟨4, 12, 0, 163⟩, ⟨5, 28, 0, 164⟩, ⟨11, 12, 448, 110⟩, ⟨12, 11, 448, 110⟩, ⟨15, 12, 248, 102⟩,
    ⟨24, 12, 14, 26⟩, ⟨27, 15, 253, 70⟩, ⟨28, 5, 0, 164⟩, ⟨29, 3, 254, 75⟩, ⟨52, 3, 176, 82⟩]⟩,
  ⟨72705248329728, []⟩,
  ⟨140759063855104, []⟩,
  ⟨504705939668992, [⟨4, 6, 63, 99⟩, ⟨6, 4, 63, 99⟩, ⟨11, 6, 526, 88⟩, ⟨12, 6, 322, 104⟩, ⟨13, 6, 59, 105⟩, ⟨14, 53, 255, 87⟩,
    ⟨15, 6, 146, 39⟩, ⟨24, 12, 259, 62⟩, ⟨38, 6, 428, 105⟩, ⟨52, 53, 133, 81⟩, ⟨53, 11, 43, 86⟩]⟩,
  ⟨151197390471168, [⟨3, 4, 126, 44⟩, ⟨4, 3, 126, 44⟩, ⟨8, 45, 359, 88⟩, ⟨11, 4, 53, 68⟩, ⟨12, 24, 0, 167⟩, ⟨20, 4, 113, 23⟩,
    ⟨24, 4, 251, 90⟩, ⟨32, 11, 0, 168⟩, ⟨41, 24, 89, 102⟩, ⟨45, 4, 11, 132⟩]⟩,
  ⟨551404175360, []⟩,
  ⟨140746627743744, []⟩,
  ⟨152309787000832, [⟨3, 4, 18, 25⟩, ⟨4, 3, 18, 25⟩, ⟨8, 45, 146, 114⟩, ⟨15, 42, 0, 87⟩, ⟨20, 4, 143, 14⟩, ⟨24, 4, 139, 14⟩,
    ⟨42, 15, 0, 87⟩, ⟨45, 8, 146, 114⟩, ⟨53, 4, 59, 23⟩]⟩,
  ⟨426204138045440, [⟨4, 5, 36, 156⟩, ⟨5, 4, 36, 156⟩, ⟨11, 5, 32, 151⟩, ⟨14, 53, 165, 114⟩, ⟨22, 5, 0, 171⟩, ⟨38, 11, 33, 75⟩,
    ⟨41, 5, 205, 87⟩, ⟨45, 5, 188, 51⟩, ⟨53, 14, 165, 114⟩]⟩,
  ⟨140742357942272, []⟩,
  ⟨353108156743680, [⟨3, 4, 79, 44⟩, ⟨4, 3, 79, 44⟩, ⟨12, 19, 48, 102⟩, ⟨19, 4, 159, 121⟩, ⟨27, 4, 175, 14⟩, ⟨38, 4, 248, 14⟩,
    ⟨41, 38, 10, 100⟩, ⟨52, 38, 44, 13⟩]⟩,
  ⟨353503293734912, [⟨3, 4, 116, 25⟩, ⟨4, 3, 116, 25⟩, ⟨11, 4, 102, 23⟩, ⟨12, 22, 32, 47⟩, ⟨19, 31, 258, 26⟩, ⟨22, 3, 32, 45⟩,
    ⟨31, 19, 258, 26⟩, ⟨38, 31, 278, 28⟩, ⟨41, 19, 140, 19⟩]⟩
]

def chunk12 : List Row := [
  ⟨493294815543296, [⟨3, 29, 0, 175⟩, ⟨4, 27, 0, 176⟩, ⟨6, 42, 373, 104⟩, ⟨11, 38, 168, 100⟩, ⟨12, 42, 193, 152⟩, ⟨27, 4, 0, 176⟩,
    ⟨29, 3, 0, 175⟩, ⟨31, 38, 80, 16⟩, ⟨38, 11, 168, 100⟩, ⟨42, 6, 373, 104⟩]⟩,
  ⟨352402603507712, []⟩,
  ⟨422762258628608, []⟩,
  ⟨361349066522624, [⟨3, 11, 0, 178⟩, ⟨4, 49, 90, 176⟩, ⟨6, 11, 79, 167⟩, ⟨8, 11, 275, 26⟩, ⟨11, 8, 275, 26⟩, ⟨24, 42, 193, 152⟩,
    ⟨38, 11, 236, 51⟩, ⟨42, 6, 142, 167⟩, ⟨49, 4, 90, 176⟩, ⟨54, 11, 275, 28⟩]⟩,
  ⟨290426225426432, []⟩,
  ⟨433924916379648, [⟨4, 20, 0, 180⟩, ⟨5, 16, 48, 151⟩, ⟨6, 24, 185, 114⟩, ⟨12, 24, 98, 140⟩, ⟨13, 20, 0, 181⟩, ⟨16, 5, 48, 151⟩,
    ⟨20, 4, 0, 180⟩, ⟨24, 12, 98, 140⟩, ⟨29, 24, 140, 19⟩, ⟨38, 24, 157, 26⟩]⟩,
  ⟨292607599050752, []⟩,
  ⟨8946483986432, []⟩,
  ⟨355859590807552, [⟨4, 5, 108, 136⟩, ⟨5, 4, 108, 136⟩, ⟨11, 5, 75, 133⟩, ⟨12, 5, 222, 151⟩, ⟨13, 27, 359, 88⟩, ⟨14, 27, 146, 114⟩,
    ⟨24, 5, 174, 81⟩, ⟨27, 13, 359, 88⟩, ⟨28, 5, 160, 100⟩, ⟨38, 5, 193, 168⟩, ⟨52, 5, 195, 164⟩]⟩,
  ⟨452272098115584, [⟨3, 5, 135, 8⟩, ⟨4, 3, 0, 184⟩, ⟨5, 3, 135, 8⟩, ⟨6, 3, 0, 185⟩, ⟨8, 21, 1, 166⟩, ⟨9, 38, 0, 186⟩,
    ⟨10, 24, 53, 177⟩, ⟨12, 24, 4, 33⟩, ⟨13, 20, 6, 35⟩, ⟨14, 24, 4, 169⟩, ⟨16, 46, 0, 138⟩, ⟨17, 24, 0, 190⟩,
    ⟨19, 46, 4, 78⟩, ⟨20, 13, 6, 35⟩, ⟨21, 8, 1, 166⟩, ⟨23, 39, 0, 192⟩, ⟨24, 10, 53, 177⟩, ⟨25, 24, 214, 131⟩,
    ⟨28, 32, 168, 40⟩, ⟨29, 33, 0, 195⟩, ⟨32, 28, 168, 40⟩, ⟨33, 29, 0, 195⟩, ⟨35, 12, 0, 196⟩, ⟨38, 9, 0, 186⟩,
    ⟨39, 23, 0, 192⟩, ⟨42, 12, 0, 199⟩, ⟨46, 13, 202, 106⟩, ⟨48, 55, 245, 115⟩, ⟨50, 14, 252, 169⟩, ⟨53, 50, 43, 172⟩,
    ⟨55, 48, 245, 115⟩]⟩,
  ⟨452242876399616, [⟨5, 6, 0, 3⟩, ⟨6, 5, 0, 3⟩]⟩,
  ⟨3671123296256, [⟨4, 5, 0, 3⟩, ⟨5, 4, 0, 3⟩]⟩
]

def chunk13 : List Row := [
  ⟨153195259101184, [⟨3, 5, 11, 139⟩, ⟨5, 3, 11, 139⟩, ⟨10, 32, 0, 187⟩, ⟨12, 5, 0, 188⟩, ⟨13, 5, 153, 74⟩, ⟨16, 5, 162, 48⟩,
    ⟨21, 46, 0, 189⟩, ⟨29, 5, 11, 48⟩, ⟨32, 10, 0, 187⟩, ⟨46, 13, 153, 76⟩]⟩,
  ⟨143022478065664, []⟩,
  ⟨8815571369984, []⟩,
  ⟨12111824551936, []⟩,
  ⟨423615933710336, [⟨3, 4, 10, 44⟩, ⟨4, 3, 10, 44⟩, ⟨10, 12, 119, 51⟩, ⟨12, 4, 58, 14⟩, ⟨14, 4, 140, 14⟩, ⟨19, 12, 4, 100⟩,
    ⟨23, 4, 168, 68⟩, ⟨29, 4, 71, 121⟩, ⟨38, 29, 166, 114⟩, ⟨46, 4, 0, 191⟩]⟩,
  ⟨142111898861568, []⟩,
  ⟨450878368645120, [⟨3, 6, 401, 73⟩, ⟨6, 3, 401, 73⟩, ⟨12, 32, 187, 76⟩, ⟨13, 25, 0, 193⟩, ⟨17, 12, 0, 194⟩, ⟨25, 13, 0, 193⟩,
    ⟨32, 12, 187, 76⟩, ⟨35, 6, 134, 110⟩, ⟨46, 6, 378, 157⟩, ⟨55, 6, 283, 110⟩]⟩,
  ⟨149603441704960, []⟩,
  ⟨292471183507456, []⟩,
  ⟨291724056330240, [⟨3, 5, 143, 147⟩, ⟨5, 3, 143, 147⟩, ⟨8, 12, 246, 93⟩, ⟨12, 3, 182, 117⟩, ⟨19, 3, 174, 148⟩, ⟨28, 32, 168, 15⟩,
    ⟨32, 28, 168, 15⟩, ⟨38, 32, 307, 99⟩, ⟨46, 32, 260, 110⟩, ⟨48, 3, 20, 140⟩]⟩,
  ⟨308226344091648, [⟨3, 6, 392, 73⟩, ⟨6, 3, 392, 73⟩, ⟨8, 3, 86, 178⟩, ⟨10, 17, 230, 74⟩, ⟨13, 3, 196, 148⟩, ⟨17, 10, 230, 74⟩,
    ⟨39, 8, 0, 197⟩, ⟨42, 10, 0, 198⟩, ⟨46, 3, 223, 96⟩]⟩,
  ⟨299069461233664, []⟩,
  ⟨290339931815936, []⟩,
  ⟨292817070981120, [⟨3, 5, 92, 36⟩, ⟨5, 3, 92, 36⟩, ⟨10, 13, 245, 26⟩, ⟨13, 10, 245, 26⟩, ⟨24, 10, 204, 28⟩, ⟨32, 5, 196, 47⟩,
    ⟨46, 3, 196, 38⟩, ⟨55, 13, 126, 28⟩]⟩
]

def chunk14 : List Row := [
  ⟨558517012365312, [⟨2, 4, 0, 2⟩, ⟨4, 2, 0, 2⟩, ⟨5, 2, 0, 4⟩, ⟨6, 2, 0, 5⟩, ⟨8, 9, 0, 201⟩, ⟨9, 8, 0, 201⟩,
    ⟨10, 11, 102, 201⟩, ⟨11, 8, 99, 201⟩, ⟨12, 9, 54, 201⟩, ⟨13, 8, 6, 201⟩, ⟨14, 11, 0, 218⟩, ⟨15, 8, 0, 251⟩,
    ⟨16, 12, 0, 280⟩, ⟨17, 10, 3, 218⟩, ⟨18, 9, 2, 280⟩, ⟨19, 13, 0, 303⟩, ⟨20, 8, 1, 303⟩, ⟨21, 8, 49, 218⟩,
    ⟨22, 11, 53, 280⟩, ⟨23, 9, 49, 251⟩, ⟨24, 12, 49, 303⟩, ⟨25, 10, 49, 280⟩, ⟨26, 9, 51, 303⟩, ⟨27, 13, 55, 218⟩,
    ⟨28, 11, 102, 251⟩, ⟨29, 11, 98, 303⟩, ⟨30, 9, 100, 218⟩, ⟨31, 10, 98, 251⟩, ⟨32, 10, 101, 303⟩, ⟨33, 13, 104, 280⟩,
    ⟨34, 8, 98, 280⟩, ⟨35, 9, 147, 218⟩, ⟨36, 13, 147, 280⟩, ⟨37, 8, 148, 280⟩, ⟨38, 11, 151, 303⟩, ⟨39, 11, 147, 251⟩,
    ⟨40, 12, 152, 218⟩, ⟨41, 10, 147, 303⟩, ⟨42, 9, 198, 251⟩, ⟨43, 8, 197, 218⟩, ⟨44, 12, 201, 303⟩, ⟨45, 11, 196, 280⟩,
    ⟨46, 9, 196, 303⟩, ⟨47, 12, 196, 251⟩, ⟨48, 10, 199, 280⟩, ⟨49, 8, 246, 251⟩, ⟨50, 13, 251, 303⟩, ⟨51, 8, 245, 303⟩,
    ⟨52, 12, 250, 280⟩, ⟨53, 11, 249, 218⟩, ⟨54, 9, 245, 280⟩, ⟨55, 13, 245, 251⟩]⟩,
  ⟨531920964157440, [⟨2, 4, 0, 7⟩, ⟨4, 2, 0, 7⟩, ⟨5, 2, 0, 8⟩, ⟨6, 2, 0, 9⟩, ⟨10, 11, 0, 202⟩, ⟨11, 10, 0, 202⟩,
    ⟨12, 10, 50, 202⟩, ⟨13, 10, 6, 202⟩, ⟨14, 33, 0, 203⟩, ⟨15, 20, 0, 206⟩, ⟨20, 15, 0, 206⟩, ⟨21, 23, 0, 210⟩,
    ⟨22, 15, 0, 213⟩, ⟨23, 21, 0, 210⟩, ⟨28, 20, 0, 215⟩, ⟨33, 14, 0, 203⟩, ⟨34, 15, 0, 217⟩, ⟨37, 52, 247, 215⟩,
    ⟨38, 50, 247, 217⟩, ⟨39, 51, 247, 203⟩, ⟨42, 44, 247, 210⟩, ⟨43, 50, 247, 213⟩, ⟨44, 42, 247, 210⟩, ⟨50, 38, 247, 217⟩,
    ⟨51, 39, 247, 203⟩, ⟨52, 37, 247, 215⟩]⟩,
  ⟨425536771325952, [⟨12, 13, 0, 3⟩, ⟨13, 12, 0, 3⟩]⟩,
  ⟨247141009850368, [⟨2, 6, 322, 13⟩, ⟨6, 2, 322, 13⟩, ⟨10, 12, 0, 204⟩, ⟨12, 10, 0, 204⟩, ⟨28, 10, 0, 205⟩, ⟨39, 6, 541, 16⟩,
    ⟨42, 6, 328, 17⟩, ⟨51, 2, 26, 41⟩]⟩,
  ⟨70935680909312, []⟩,
  ⟨141304424562688, []⟩
]

def chunk15 : List Row := [
  ⟨388423959183360, [⟨2, 6, 384, 13⟩, ⟨6, 2, 384, 13⟩, ⟨11, 13, 0, 207⟩, ⟨13, 11, 0, 207⟩, ⟨14, 2, 0, 208⟩, ⟨34, 13, 0, 209⟩,
    ⟨39, 6, 466, 16⟩, ⟨43, 13, 134, 205⟩, ⟨50, 6, 319, 17⟩, ⟨52, 2, 261, 96⟩]⟩,
  ⟨36558762147840, []⟩,
  ⟨105845174042624, []⟩,
  ⟨71743133974528, []⟩,
  ⟨389806937473024, [⟨4, 6, 326, 50⟩, ⟨6, 4, 326, 50⟩, ⟨11, 13, 0, 211⟩, ⟨13, 11, 0, 211⟩, ⟨15, 6, 502, 51⟩, ⟨22, 15, 87, 147⟩,
    ⟨34, 13, 212, 205⟩, ⟨42, 34, 223, 41⟩, ⟨44, 42, 16, 147⟩, ⟨51, 13, 0, 212⟩]⟩,
  ⟨35192962678784, []⟩,
  ⟨70373039800320, []⟩,
  ⟨247688617787392, [⟨4, 6, 295, 50⟩, ⟨6, 4, 295, 50⟩, ⟨10, 11, 150, 204⟩, ⟨11, 10, 150, 204⟩, ⟨21, 23, 87, 147⟩, ⟨23, 6, 357, 51⟩,
    ⟨43, 50, 10, 36⟩, ⟨50, 6, 464, 51⟩, ⟨52, 10, 0, 214⟩]⟩,
  ⟨140741784633344, []⟩,
  ⟨320254237343744, [⟨2, 5, 110, 36⟩, ⟨5, 2, 110, 36⟩, ⟨10, 13, 540, 22⟩, ⟨13, 2, 119, 140⟩, ⟨14, 10, 526, 16⟩, ⟨34, 5, 187, 214⟩,
    ⟨39, 14, 0, 216⟩, ⟨43, 13, 511, 22⟩]⟩,
  ⟨37383395737600, []⟩,
  ⟨494524683255808, [⟨5, 6, 402, 147⟩, ⟨6, 5, 402, 147⟩, ⟨11, 23, 86, 96⟩, ⟨13, 5, 436, 214⟩, ⟨20, 13, 0, 209⟩, ⟨21, 13, 170, 38⟩,
    ⟨23, 11, 86, 96⟩, ⟨52, 21, 167, 204⟩]⟩,
  ⟨205019728740352, [⟨2, 4, 4, 159⟩, ⟨4, 2, 4, 159⟩, ⟨5, 2, 4, 160⟩, ⟨6, 2, 4, 161⟩, ⟨8, 15, 147, 210⟩, ⟨9, 28, 0, 219⟩,
    ⟨10, 35, 150, 213⟩, ⟨12, 18, 0, 226⟩, ⟨13, 21, 0, 228⟩, ⟨15, 8, 147, 210⟩, ⟨17, 29, 0, 233⟩, ⟨18, 12, 0, 226⟩,
    ⟨20, 18, 256, 226⟩, ⟨21, 13, 0, 228⟩, ⟨25, 37, 0, 234⟩, ⟨26, 45, 0, 235⟩, ⟨28, 9, 0, 219⟩, ⟨29, 17, 0, 233⟩,
    ⟨32, 12, 0, 240⟩, ⟨33, 8, 0, 242⟩, ⟨35, 10, 150, 213⟩, ⟨37, 25, 0, 234⟩, ⟨39, 9, 0, 243⟩, ⟨42, 8, 0, 246⟩,
    ⟨44, 10, 0, 247⟩, ⟨45, 26, 0, 235⟩, ⟨48, 17, 252, 233⟩, ⟨49, 8, 0, 248⟩, ⟨50, 12, 0, 249⟩]⟩
]

def chunk16 : List Row := [
  ⟨187211719540736, [⟨2, 10, 89, 86⟩, ⟨4, 10, 0, 220⟩, ⟨6, 39, 513, 151⟩, ⟨8, 10, 0, 221⟩, ⟨10, 8, 0, 221⟩, ⟨20, 39, 0, 222⟩,
    ⟨21, 2, 0, 223⟩, ⟨35, 4, 0, 224⟩, ⟨39, 6, 513, 151⟩, ⟨44, 10, 538, 211⟩, ⟨49, 10, 0, 225⟩]⟩,
  ⟨151732605190144, []⟩,
  ⟨142953692004352, []⟩,
  ⟨46180025368576, []⟩,
  ⟨46198815719424, []⟩,
  ⟨149808459939840, []⟩,
  ⟨142954228383744, []⟩,
  ⟨28951300964352, [⟨4, 5, 0, 227⟩, ⟨5, 4, 0, 227⟩, ⟨8, 10, 245, 129⟩, ⟨10, 8, 245, 129⟩, ⟨32, 33, 519, 48⟩, ⟨33, 8, 454, 51⟩,
    ⟨35, 10, 73, 96⟩, ⟨42, 8, 318, 73⟩]⟩,
  ⟨26388279230464, []⟩,
  ⟨61790621433856, [⟨2, 9, 288, 178⟩, ⟨4, 8, 0, 229⟩, ⟨6, 49, 424, 87⟩, ⟨8, 4, 0, 229⟩, ⟨9, 2, 288, 178⟩, ⟨10, 17, 0, 230⟩,
    ⟨17, 10, 0, 230⟩, ⟨25, 49, 0, 231⟩, ⟨32, 17, 0, 232⟩, ⟨35, 49, 252, 204⟩, ⟨49, 25, 0, 231⟩]⟩,
  ⟨52913997742080, []⟩,
  ⟨8943195684864, []⟩,
  ⟨35254165438464, []⟩,
  ⟨35332548493312, []⟩,
  ⟨46466715516928, [⟨2, 4, 51, 44⟩, ⟨4, 2, 51, 44⟩, ⟨8, 10, 450, 51⟩, ⟨10, 8, 450, 51⟩, ⟨15, 4, 176, 220⟩, ⟨18, 15, 55, 230⟩,
    ⟨32, 10, 484, 87⟩, ⟨35, 48, 437, 36⟩, ⟨48, 35, 437, 36⟩]⟩,
  ⟨46612744765440, [⟨4, 5, 306, 227⟩, ⟨5, 4, 306, 227⟩, ⟨10, 18, 79, 225⟩, ⟨13, 49, 203, 129⟩, ⟨18, 4, 236, 207⟩, ⟨35, 49, 520, 51⟩,
    ⟨39, 18, 217, 129⟩, ⟨44, 49, 214, 232⟩, ⟨49, 4, 198, 207⟩]⟩,
  ⟨29010894159872, [⟨2, 49, 187, 75⟩, ⟨4, 49, 0, 236⟩, ⟨5, 8, 0, 237⟩, ⟨8, 5, 0, 237⟩, ⟨10, 8, 0, 238⟩, ⟨15, 49, 115, 221⟩,
    ⟨25, 49, 394, 48⟩, ⟨33, 8, 369, 74⟩, ⟨44, 48, 0, 239⟩, ⟨48, 44, 0, 239⟩, ⟨49, 15, 115, 221⟩]⟩,
  ⟨20066087370752, []⟩,
  ⟨17602924118016, []⟩,
  ⟨19937238712320, []⟩
]

def chunk17 : List Row := [
  ⟨17731772645376, []⟩,
  ⟨55476483031040, [⟨4, 5, 42, 227⟩, ⟨5, 4, 42, 227⟩, ⟨8, 50, 172, 75⟩, ⟨10, 5, 249, 237⟩, ⟨13, 5, 0, 241⟩, ⟨18, 33, 519, 48⟩,
    ⟨26, 5, 8, 237⟩, ⟨33, 18, 519, 48⟩, ⟨35, 18, 87, 82⟩, ⟨50, 8, 172, 75⟩]⟩,
  ⟨52779242520576, []⟩,
  ⟨176361022554112, [⟨2, 4, 123, 25⟩, ⟨4, 2, 123, 25⟩, ⟨10, 12, 540, 100⟩, ⟨12, 10, 540, 100⟩, ⟨18, 12, 454, 51⟩, ⟨29, 2, 39, 45⟩,
    ⟨39, 45, 59, 204⟩, ⟨45, 10, 516, 100⟩]⟩,
  ⟨186996971700224, [⟨2, 8, 4, 178⟩, ⟨4, 8, 0, 244⟩, ⟨6, 28, 513, 151⟩, ⟨8, 10, 187, 231⟩, ⟨10, 8, 187, 231⟩, ⟨15, 8, 338, 211⟩,
    ⟨18, 37, 252, 225⟩, ⟨20, 28, 0, 222⟩, ⟨28, 6, 513, 151⟩, ⟨35, 8, 0, 245⟩, ⟨37, 8, 154, 230⟩]⟩,
  ⟨178120884879360, []⟩,
  ⟨140748226953216, []⟩,
  ⟨178545013293056, [⟨4, 5, 323, 227⟩, ⟨5, 4, 323, 227⟩, ⟨10, 12, 566, 47⟩, ⟨12, 10, 566, 47⟩, ⟨18, 12, 318, 73⟩, ⟨35, 12, 490, 47⟩,
    ⟨45, 10, 448, 48⟩, ⟨49, 35, 135, 221⟩]⟩,
  ⟨167358770479104, [⟨4, 6, 377, 156⟩, ⟨6, 4, 377, 156⟩, ⟨8, 45, 64, 34⟩, ⟨9, 28, 538, 211⟩, ⟨25, 29, 228, 231⟩, ⟨28, 9, 538, 211⟩,
    ⟨29, 25, 228, 231⟩, ⟨45, 8, 64, 34⟩]⟩,
  ⟨196014792376320, [⟨4, 6, 375, 50⟩, ⟨6, 4, 375, 50⟩, ⟨10, 13, 0, 139⟩, ⟨13, 6, 336, 100⟩, ⟨15, 45, 283, 41⟩, ⟨35, 42, 135, 221⟩,
    ⟨42, 35, 135, 221⟩, ⟨45, 10, 199, 45⟩, ⟨50, 15, 140, 147⟩]⟩,
  ⟨46406584926208, [⟨4, 8, 61, 207⟩, ⟨5, 4, 0, 250⟩, ⟨8, 4, 61, 207⟩, ⟨10, 8, 435, 13⟩, ⟨18, 32, 348, 164⟩, ⟨26, 4, 281, 236⟩,
    ⟨32, 8, 172, 75⟩, ⟨35, 4, 125, 209⟩, ⟨49, 35, 533, 51⟩]⟩,
  ⟨43980465274880, []⟩
]

def chunk18 : List Row := [
  ⟨547444049641472, [⟨2, 4, 50, 57⟩, ⟨4, 2, 50, 57⟩, ⟨5, 2, 0, 252⟩, ⟨6, 2, 0, 253⟩, ⟨9, 20, 0, 206⟩, ⟨10, 14, 0, 254⟩,
    ⟨11, 14, 147, 210⟩, ⟨12, 22, 1, 228⟩, ⟨13, 43, 0, 255⟩, ⟨14, 10, 0, 254⟩, ⟨18, 14, 106, 210⟩, ⟨19, 14, 253, 254⟩,
    ⟨20, 9, 0, 206⟩, ⟨21, 11, 49, 243⟩, ⟨22, 9, 0, 213⟩, ⟨23, 14, 0, 260⟩, ⟨26, 9, 0, 262⟩, ⟨29, 10, 0, 268⟩,
    ⟨33, 14, 0, 270⟩, ⟨34, 9, 0, 217⟩, ⟨36, 12, 0, 271⟩, ⟨38, 20, 0, 274⟩, ⟨39, 18, 0, 277⟩, ⟨42, 14, 0, 278⟩,
    ⟨43, 11, 197, 219⟩, ⟨45, 14, 253, 270⟩, ⟨49, 19, 0, 279⟩, ⟨50, 11, 246, 248⟩, ⟨52, 49, 246, 279⟩]⟩,
  ⟨545382463438848, [⟨4, 6, 0, 3⟩, ⟨6, 4, 0, 3⟩]⟩,
  ⟨2086280364032, [⟨4, 5, 0, 3⟩, ⟨5, 4, 0, 3⟩]⟩,
  ⟨229403868790784, [⟨2, 6, 408, 73⟩, ⟨6, 2, 408, 73⟩, ⟨9, 2, 293, 41⟩, ⟨11, 9, 147, 211⟩, ⟨22, 6, 536, 22⟩, ⟨29, 2, 179, 96⟩,
    ⟨42, 2, 253, 41⟩, ⟨45, 11, 253, 205⟩]⟩,
  ⟨229668008034304, [⟨4, 9, 0, 256⟩, ⟨5, 9, 462, 237⟩, ⟨6, 9, 345, 171⟩, ⟨9, 11, 197, 221⟩, ⟨11, 9, 197, 221⟩, ⟨19, 49, 0, 257⟩,
    ⟨20, 9, 134, 205⟩, ⟨22, 6, 351, 188⟩, ⟨36, 5, 0, 258⟩, ⟨49, 6, 403, 133⟩, ⟨50, 49, 0, 259⟩]⟩,
  ⟨211930866778112, []⟩,
  ⟨158883725246464, []⟩,
  ⟨158335043633152, []⟩,
  ⟨211657062154240, []⟩,
  ⟨264863117737984, [⟨5, 6, 320, 36⟩, ⟨6, 5, 320, 36⟩, ⟨9, 21, 0, 261⟩, ⟨11, 29, 292, 261⟩, ⟨19, 6, 425, 62⟩, ⟨21, 9, 0, 261⟩,
    ⟨22, 6, 371, 47⟩, ⟨29, 11, 292, 261⟩, ⟨39, 6, 431, 47⟩, ⟨42, 21, 262, 259⟩]⟩,
  ⟨106120052473856, []⟩,
  ⟨494511798878208, [⟨2, 11, 216, 148⟩, ⟨5, 11, 0, 263⟩, ⟨6, 50, 383, 197⟩, ⟨11, 12, 147, 221⟩, ⟨12, 11, 147, 221⟩, ⟨14, 11, 0, 264⟩,
    ⟨20, 50, 101, 224⟩, ⟨21, 14, 0, 265⟩, ⟨22, 50, 0, 266⟩, ⟨23, 11, 0, 267⟩, ⟨50, 6, 383, 197⟩]⟩,
  ⟨422214614122496, []⟩
]

def chunk19 : List Row := [
  ⟨141014515318784, []⟩,
  ⟨70920649048064, []⟩,
  ⟨212207891906560, []⟩,
  ⟨422487343497216, []⟩,
  ⟨371090544984064, [⟨2, 6, 379, 73⟩, ⟨6, 2, 379, 73⟩, ⟨9, 11, 0, 269⟩, ⟨11, 2, 98, 41⟩, ⟨14, 2, 179, 96⟩, ⟨22, 2, 171, 96⟩,
    ⟨50, 22, 199, 216⟩]⟩,
  ⟨282574489911296, []⟩,
  ⟨247270932480000, [⟨5, 6, 297, 36⟩, ⟨6, 5, 297, 36⟩, ⟨18, 19, 0, 205⟩, ⟨19, 18, 0, 205⟩, ⟨22, 18, 26, 41⟩, ⟨29, 22, 271, 267⟩,
    ⟨39, 6, 387, 48⟩, ⟨45, 5, 416, 212⟩]⟩,
  ⟨335236157407232, [⟨4, 18, 0, 272⟩, ⟨5, 13, 250, 241⟩, ⟨6, 11, 295, 168⟩, ⟨9, 50, 189, 261⟩, ⟨11, 6, 295, 168⟩, ⟨13, 5, 250, 241⟩,
    ⟨18, 4, 0, 272⟩, ⟨22, 50, 253, 204⟩, ⟨38, 50, 14, 129⟩, ⟨42, 18, 0, 273⟩, ⟨50, 22, 253, 204⟩]⟩,
  ⟨299891796738048, []⟩,
  ⟨281755223588864, []⟩,
  ⟨124542242062336, [⟨2, 19, 146, 223⟩, ⟨4, 50, 0, 275⟩, ⟨6, 50, 488, 151⟩, ⟨9, 39, 204, 257⟩, ⟨14, 50, 531, 245⟩, ⟨19, 2, 146, 223⟩,
    ⟨26, 50, 39, 205⟩, ⟨34, 19, 0, 276⟩, ⟨39, 9, 204, 257⟩, ⟨50, 26, 39, 205⟩, ⟨52, 50, 214, 211⟩]⟩,
  ⟨106652628484096, []⟩,
  ⟨18708878655488, []⟩,
  ⟨511830179250176, [⟨4, 6, 373, 156⟩, ⟨6, 4, 373, 156⟩, ⟨9, 11, 70, 96⟩, ⟨11, 6, 301, 51⟩, ⟨14, 6, 311, 51⟩, ⟨20, 14, 539, 211⟩,
    ⟨22, 36, 150, 259⟩, ⟨33, 14, 76, 96⟩, ⟨36, 14, 106, 261⟩]⟩,
  ⟨246706144542720, [⟨2, 6, 313, 13⟩, ⟨6, 2, 313, 13⟩, ⟨10, 2, 253, 41⟩, ⟨18, 19, 106, 212⟩, ⟨19, 2, 130, 96⟩, ⟨21, 49, 483, 211⟩,
    ⟨45, 49, 38, 267⟩, ⟨49, 6, 503, 22⟩]⟩,
  ⟨476659766853632, [⟨2, 6, 345, 73⟩, ⟨6, 2, 345, 73⟩, ⟨11, 6, 429, 22⟩, ⟨13, 43, 0, 257⟩, ⟨14, 6, 348, 22⟩, ⟨26, 14, 130, 275⟩,
    ⟨42, 14, 35, 250⟩, ⟨43, 6, 342, 81⟩, ⟨50, 6, 360, 74⟩]⟩
]

def chunk20 : List Row := [
  ⟨407858148769792, [⟨2, 4, 0, 281⟩, ⟨4, 2, 0, 281⟩, ⟨5, 2, 0, 282⟩, ⟨6, 5, 544, 282⟩, ⟨8, 27, 0, 283⟩, ⟨9, 30, 100, 246⟩,
    ⟨10, 47, 196, 217⟩, ⟨11, 18, 0, 288⟩, ⟨13, 31, 0, 289⟩, ⟨14, 28, 0, 291⟩, ⟨18, 11, 0, 288⟩, ⟨19, 18, 254, 288⟩,
    ⟨20, 9, 0, 292⟩, ⟨22, 36, 0, 293⟩, ⟨26, 42, 0, 294⟩, ⟨27, 8, 0, 283⟩, ⟨28, 14, 0, 291⟩, ⟨30, 9, 100, 246⟩,
    ⟨31, 13, 0, 289⟩, ⟨33, 11, 0, 297⟩, ⟨35, 10, 0, 298⟩, ⟨36, 22, 0, 293⟩, ⟨37, 13, 0, 299⟩, ⟨42, 14, 252, 291⟩,
    ⟨44, 14, 0, 300⟩, ⟨46, 9, 198, 215⟩, ⟨47, 10, 196, 217⟩, ⟨50, 8, 0, 301⟩, ⟨54, 11, 0, 302⟩]⟩,
  ⟨407850094428160, [⟨5, 6, 0, 3⟩, ⟨6, 5, 0, 3⟩]⟩,
  ⟨404628332085248, [⟨4, 6, 0, 3⟩, ⟨6, 4, 0, 3⟩]⟩,
  ⟨337282709127168, [⟨4, 13, 245, 256⟩, ⟨5, 50, 152, 241⟩, ⟨6, 50, 0, 284⟩, ⟨9, 5, 0, 285⟩, ⟨10, 14, 0, 286⟩, ⟨13, 4, 245, 256⟩,
    ⟨14, 10, 0, 286⟩, ⟨22, 50, 180, 204⟩, ⟨33, 14, 0, 287⟩, ⟨35, 50, 257, 221⟩, ⟨50, 22, 180, 204⟩]⟩,
  ⟨2752000360448, []⟩,
  ⟨316665792299008, []⟩,
  ⟨20342039904256, []⟩,
  ⟨36010080600064, []⟩,
  ⟨301613004849152, [⟨2, 5, 11, 147⟩, ⟨5, 2, 11, 147⟩, ⟨9, 5, 9, 214⟩, ⟨10, 9, 3, 207⟩, ⟨30, 9, 513, 48⟩, ⟨33, 2, 279, 38⟩,
    ⟨35, 10, 150, 267⟩, ⟨46, 2, 0, 140⟩]⟩,
  ⟨123633855004672, [⟨4, 27, 71, 272⟩, ⟨5, 10, 300, 237⟩, ⟨6, 37, 494, 171⟩, ⟨9, 10, 95, 231⟩, ⟨10, 9, 95, 231⟩, ⟨19, 37, 253, 259⟩,
    ⟨27, 4, 71, 272⟩, ⟨35, 5, 462, 245⟩, ⟨37, 6, 494, 171⟩, ⟨47, 10, 129, 96⟩, ⟨50, 10, 0, 290⟩]⟩,
  ⟨70575976382464, []⟩,
  ⟨55941412323328, [⟨4, 5, 17, 227⟩, ⟨5, 4, 17, 227⟩, ⟨9, 10, 511, 48⟩, ⟨10, 9, 511, 48⟩, ⟨18, 5, 174, 245⟩, ⟨20, 5, 467, 237⟩,
    ⟨33, 10, 275, 284⟩, ⟨35, 10, 291, 38⟩, ⟨42, 35, 388, 73⟩]⟩
]

def chunk21 : List Row := [
  ⟨389575546634240, [⟨5, 6, 303, 139⟩, ⟨6, 5, 303, 139⟩, ⟨10, 13, 247, 129⟩, ⟨13, 10, 247, 129⟩, ⟨18, 5, 317, 212⟩, ⟨28, 10, 9, 34⟩,
    ⟨37, 6, 441, 48⟩, ⟨44, 10, 198, 205⟩, ⟨50, 54, 24, 44⟩, ⟨54, 5, 421, 211⟩]⟩,
  ⟨55461450776576, [⟨2, 5, 8, 36⟩, ⟨5, 2, 8, 36⟩, ⟨8, 50, 61, 207⟩, ⟨10, 18, 82, 290⟩, ⟨18, 5, 283, 211⟩, ⟨35, 50, 316, 48⟩,
    ⟨37, 18, 76, 207⟩, ⟨47, 50, 214, 287⟩, ⟨50, 5, 251, 211⟩]⟩,
  ⟨354463115149312, [⟨4, 5, 27, 250⟩, ⟨5, 4, 27, 250⟩, ⟨13, 4, 0, 295⟩, ⟨18, 35, 48, 86⟩, ⟨19, 18, 0, 296⟩, ⟨30, 4, 145, 295⟩,
    ⟨35, 18, 48, 86⟩, ⟨44, 47, 267, 296⟩, ⟨47, 44, 267, 296⟩, ⟨50, 35, 38, 178⟩]⟩,
  ⟨70781061070848, []⟩,
  ⟨283680442449920, []⟩,
  ⟨317141997027328, [⟨2, 5, 0, 147⟩, ⟨5, 2, 0, 147⟩, ⟨8, 2, 0, 148⟩, ⟨9, 2, 185, 144⟩, ⟨10, 2, 248, 75⟩, ⟨18, 2, 279, 38⟩,
    ⟨26, 2, 10, 75⟩, ⟨30, 18, 532, 16⟩, ⟨35, 18, 152, 236⟩, ⟨54, 18, 405, 62⟩]⟩,
  ⟨370196654129152, [⟨5, 6, 339, 139⟩, ⟨6, 5, 339, 139⟩, ⟨9, 11, 52, 221⟩, ⟨11, 9, 52, 221⟩, ⟨14, 5, 337, 212⟩, ⟨18, 6, 433, 48⟩,
    ⟨28, 9, 2, 45⟩, ⟨31, 6, 584, 48⟩, ⟨50, 5, 547, 214⟩]⟩,
  ⟨124111133179904, [⟨4, 9, 47, 256⟩, ⟨5, 9, 252, 241⟩, ⟨6, 31, 494, 171⟩, ⟨9, 10, 52, 204⟩, ⟨10, 9, 52, 204⟩, ⟨18, 36, 252, 290⟩,
    ⟨19, 31, 253, 259⟩, ⟨20, 9, 75, 96⟩, ⟨31, 6, 494, 171⟩, ⟨35, 31, 205, 144⟩, ⟨36, 9, 157, 286⟩]⟩,
  ⟨53810572722176, [⟨2, 5, 55, 139⟩, ⟨5, 2, 55, 139⟩, ⟨9, 10, 412, 136⟩, ⟨10, 5, 277, 214⟩, ⟨18, 5, 174, 245⟩, ⟨20, 50, 252, 287⟩,
    ⟨35, 5, 64, 214⟩, ⟨42, 10, 397, 111⟩, ⟨50, 20, 252, 287⟩]⟩,
  ⟨389917532422144, [⟨5, 6, 349, 139⟩, ⟨6, 5, 349, 139⟩, ⟨9, 6, 422, 47⟩, ⟨10, 5, 585, 211⟩, ⟨22, 10, 157, 295⟩, ⟨27, 22, 180, 204⟩,
    ⟨35, 27, 257, 221⟩, ⟨36, 5, 377, 212⟩]⟩
]

def chunk22 : List Row := [
  ⟨55459840098304, [⟨2, 5, 55, 139⟩, ⟨5, 2, 55, 139⟩, ⟨9, 5, 8, 211⟩, ⟨10, 9, 313, 50⟩, ⟨18, 33, 405, 62⟩, ⟨26, 5, 432, 258⟩,
    ⟨33, 18, 405, 62⟩, ⟨35, 5, 74, 212⟩, ⟨50, 35, 331, 48⟩]⟩,
  ⟨204181135654912, [⟨2, 6, 130, 253⟩, ⟨4, 2, 0, 304⟩, ⟨5, 6, 539, 252⟩, ⟨6, 2, 130, 253⟩, ⟨8, 14, 6, 206⟩, ⟨9, 20, 0, 305⟩,
    ⟨10, 38, 153, 262⟩, ⟨11, 25, 0, 306⟩, ⟨12, 31, 5, 203⟩, ⟨14, 8, 6, 206⟩, ⟨17, 20, 257, 305⟩, ⟨18, 32, 0, 308⟩,
    ⟨20, 9, 0, 305⟩, ⟨21, 42, 0, 309⟩, ⟨25, 11, 0, 306⟩, ⟨26, 41, 0, 313⟩, ⟨31, 12, 5, 203⟩, ⟨32, 18, 0, 308⟩,
    ⟨33, 34, 104, 300⟩, ⟨34, 8, 6, 215⟩, ⟨37, 9, 0, 314⟩, ⟨38, 10, 153, 262⟩, ⟨41, 26, 0, 313⟩, ⟨42, 18, 256, 308⟩,
    ⟨43, 8, 197, 242⟩, ⟨47, 12, 0, 315⟩, ⟨48, 18, 0, 316⟩, ⟨49, 8, 0, 317⟩, ⟨51, 9, 0, 318⟩]⟩,
  ⟨204165565382656, [⟨5, 6, 0, 3⟩, ⟨6, 5, 0, 3⟩]⟩,
  ⟨45162118905856, [⟨2, 4, 84, 44⟩, ⟨4, 2, 84, 44⟩, ⟨8, 2, 59, 45⟩, ⟨12, 8, 152, 211⟩, ⟨32, 4, 40, 216⟩, ⟨34, 8, 525, 16⟩,
    ⟨37, 12, 336, 211⟩, ⟨43, 8, 349, 36⟩]⟩,
  ⟨186026308599808, [⟨2, 8, 4, 61⟩, ⟨5, 10, 143, 263⟩, ⟨6, 49, 512, 111⟩, ⟨8, 2, 4, 61⟩, ⟨10, 5, 143, 263⟩, ⟨12, 18, 36, 264⟩,
    ⟨18, 2, 12, 97⟩, ⟨26, 49, 178, 221⟩, ⟨32, 18, 0, 307⟩, ⟨37, 49, 214, 231⟩, ⟨49, 26, 178, 221⟩]⟩,
  ⟨140808355905536, []⟩,
  ⟨158963182960640, [⟨2, 4, 98, 21⟩, ⟨4, 2, 98, 21⟩, ⟨11, 2, 232, 86⟩, ⟨12, 11, 109, 239⟩, ⟨17, 20, 365, 36⟩, ⟨20, 2, 82, 45⟩,
    ⟨25, 11, 0, 307⟩, ⟨33, 12, 349, 111⟩, ⟨37, 2, 143, 45⟩]⟩,
  ⟨45301168177152, [⟨2, 49, 173, 82⟩, ⟨4, 8, 0, 310⟩, ⟨5, 49, 182, 237⟩, ⟨8, 4, 0, 310⟩, ⟨12, 8, 0, 311⟩, ⟨14, 49, 112, 204⟩,
    ⟨26, 49, 316, 51⟩, ⟨34, 8, 417, 168⟩, ⟨47, 48, 0, 312⟩, ⟨48, 47, 0, 312⟩, ⟨49, 14, 112, 204⟩]⟩,
  ⟨36421323259904, []⟩,
  ⟨35328253558784, []⟩
]

def chunk23 : List Row := [
  ⟨36354751201280, []⟩,
  ⟨150235809480704, [⟨2, 4, 34, 25⟩, ⟨4, 2, 34, 25⟩, ⟨11, 49, 10, 211⟩, ⟨12, 20, 291, 265⟩, ⟨20, 2, 87, 129⟩, ⟨37, 49, 308, 16⟩,
    ⟨38, 20, 22, 211⟩, ⟨47, 12, 70, 276⟩, ⟨49, 2, 51, 129⟩]⟩,
  ⟨45641007661056, [⟨2, 4, 145, 25⟩, ⟨4, 2, 145, 25⟩, ⟨8, 12, 185, 231⟩, ⟨12, 8, 185, 231⟩, ⟨20, 12, 336, 211⟩, ⟨43, 4, 145, 216⟩,
    ⟨49, 51, 324, 16⟩, ⟨51, 2, 146, 34⟩]⟩,
  ⟨62193811259392, [⟨2, 6, 350, 53⟩, ⟨6, 2, 350, 53⟩, ⟨8, 2, 0, 41⟩, ⟨10, 8, 70, 269⟩, ⟨26, 33, 268, 221⟩, ⟨31, 6, 326, 17⟩,
    ⟨33, 8, 16, 216⟩, ⟨42, 8, 6, 212⟩]⟩,
  ⟨160054104719360, [⟨2, 5, 15, 147⟩, ⟨5, 2, 15, 147⟩, ⟨11, 2, 273, 117⟩, ⟨12, 11, 234, 264⟩, ⟨17, 20, 356, 16⟩, ⟨20, 17, 356, 16⟩,
    ⟨33, 37, 312, 136⟩, ⟨37, 2, 219, 140⟩, ⟨42, 12, 557, 87⟩]⟩,
  ⟨195176199290880, [⟨2, 6, 308, 13⟩, ⟨6, 2, 308, 13⟩, ⟨11, 6, 341, 22⟩, ⟨12, 2, 58, 96⟩, ⟨14, 6, 318, 17⟩, ⟨37, 43, 135, 204⟩,
    ⟨42, 12, 246, 214⟩, ⟨43, 37, 135, 204⟩, ⟨51, 2, 41, 96⟩]⟩,
  ⟨150708792754176, [⟨2, 4, 142, 21⟩, ⟨4, 2, 142, 21⟩, ⟨8, 2, 205, 129⟩, ⟨12, 8, 343, 139⟩, ⟨20, 32, 508, 81⟩, ⟨21, 2, 116, 82⟩,
    ⟨32, 8, 168, 237⟩, ⟨37, 2, 146, 34⟩, ⟨49, 37, 324, 16⟩]⟩
]

def chunk24 : List Row := [
  ⟨558483453739008, [⟨2, 3, 0, 2⟩, ⟨3, 2, 0, 2⟩, ⟨5, 6, 294, 2⟩, ⟨6, 5, 294, 2⟩, ⟨8, 9, 0, 320⟩, ⟨9, 8, 0, 320⟩,
    ⟨10, 11, 102, 320⟩, ⟨11, 8, 99, 320⟩, ⟨12, 9, 54, 320⟩, ⟨13, 8, 6, 320⟩, ⟨14, 8, 0, 327⟩, ⟨15, 9, 0, 333⟩,
    ⟨16, 9, 0, 364⟩, ⟨17, 10, 0, 381⟩, ⟨18, 12, 539, 364⟩, ⟨19, 12, 539, 333⟩, ⟨20, 9, 541, 364⟩, ⟨21, 8, 50, 381⟩,
    ⟨22, 10, 490, 364⟩, ⟨23, 11, 49, 333⟩, ⟨24, 10, 490, 333⟩, ⟨25, 11, 49, 364⟩, ⟨26, 10, 52, 333⟩, ⟨27, 8, 490, 381⟩,
    ⟨28, 8, 99, 364⟩, ⟨29, 8, 441, 333⟩, ⟨30, 9, 98, 381⟩, ⟨31, 13, 98, 333⟩, ⟨32, 8, 99, 333⟩, ⟨33, 8, 441, 364⟩,
    ⟨34, 13, 98, 364⟩, ⟨35, 8, 393, 333⟩, ⟨36, 8, 147, 364⟩, ⟨37, 13, 392, 364⟩, ⟨38, 8, 393, 364⟩, ⟨39, 8, 147, 333⟩,
    ⟨40, 9, 392, 381⟩, ⟨41, 13, 392, 333⟩, ⟨42, 10, 346, 333⟩, ⟨43, 8, 196, 381⟩, ⟨44, 8, 344, 381⟩, ⟨45, 10, 196, 364⟩,
    ⟨46, 11, 343, 333⟩, ⟨47, 10, 196, 333⟩, ⟨48, 11, 343, 364⟩, ⟨49, 9, 247, 364⟩, ⟨50, 8, 246, 327⟩, ⟨51, 9, 294, 333⟩,
    ⟨52, 9, 294, 364⟩, ⟨53, 10, 294, 381⟩, ⟨54, 12, 245, 364⟩, ⟨55, 12, 245, 333⟩]⟩,
  ⟨531889003560960, [⟨2, 3, 0, 7⟩, ⟨3, 2, 0, 7⟩, ⟨5, 6, 294, 7⟩, ⟨6, 5, 294, 7⟩, ⟨10, 11, 0, 321⟩, ⟨11, 10, 0, 321⟩,
    ⟨12, 10, 50, 321⟩, ⟨13, 10, 6, 321⟩, ⟨14, 45, 0, 322⟩, ⟨15, 43, 541, 322⟩, ⟨21, 44, 0, 323⟩, ⟨22, 50, 294, 322⟩,
    ⟨27, 51, 247, 322⟩, ⟨30, 27, 0, 324⟩, ⟨32, 22, 541, 324⟩, ⟨35, 45, 247, 324⟩, ⟨40, 43, 294, 324⟩, ⟨43, 15, 541, 322⟩,
    ⟨44, 21, 0, 323⟩, ⟨45, 14, 0, 322⟩, ⟨50, 22, 294, 322⟩, ⟨51, 27, 247, 322⟩]⟩,
  ⟨425511202848768, [⟨12, 13, 0, 3⟩, ⟨13, 12, 0, 3⟩]⟩,
  ⟨108576975486976, [⟨2, 5, 124, 50⟩, ⟨5, 2, 124, 50⟩, ⟨10, 11, 347, 80⟩, ⟨11, 10, 347, 80⟩, ⟨21, 27, 208, 295⟩, ⟨27, 21, 208, 295⟩,
    ⟨35, 11, 315, 101⟩, ⟨44, 10, 500, 64⟩, ⟨51, 2, 289, 64⟩]⟩,
  ⟨318308718084096, []⟩
]

def chunk25 : List Row := [
  ⟨179770303971328, [⟨2, 5, 139, 136⟩, ⟨5, 2, 139, 136⟩, ⟨12, 51, 299, 101⟩, ⟨13, 12, 0, 325⟩, ⟨21, 40, 185, 207⟩, ⟨40, 21, 185, 207⟩,
    ⟨43, 13, 0, 326⟩, ⟨44, 21, 245, 295⟩, ⟨51, 12, 299, 101⟩]⟩,
  ⟨35734144942080, []⟩,
  ⟨141287261470720, []⟩,
  ⟨267044131831808, [⟨2, 3, 0, 30⟩, ⟨3, 2, 0, 30⟩, ⟨5, 6, 540, 30⟩, ⟨6, 5, 540, 30⟩, ⟨9, 45, 0, 322⟩, ⟨10, 20, 0, 328⟩,
    ⟨11, 50, 99, 323⟩, ⟨12, 15, 540, 328⟩, ⟨13, 42, 540, 322⟩, ⟨15, 12, 540, 328⟩, ⟨17, 15, 337, 328⟩, ⟨18, 20, 252, 328⟩,
    ⟨20, 10, 0, 328⟩, ⟨21, 27, 61, 323⟩, ⟨27, 21, 61, 323⟩, ⟨28, 10, 0, 329⟩, ⟨33, 12, 540, 329⟩, ⟨35, 45, 0, 330⟩,
    ⟨39, 42, 540, 330⟩, ⟨42, 12, 196, 329⟩, ⟨43, 42, 0, 331⟩, ⟨44, 45, 540, 331⟩, ⟨45, 9, 0, 322⟩, ⟨49, 10, 0, 332⟩,
    ⟨50, 11, 99, 323⟩, ⟨51, 12, 540, 332⟩]⟩,
  ⟨90297629147136, [⟨2, 3, 85, 44⟩, ⟨3, 2, 85, 44⟩, ⟨11, 13, 291, 325⟩, ⟨13, 11, 291, 325⟩, ⟨17, 11, 401, 15⟩, ⟨27, 2, 61, 14⟩,
    ⟨33, 3, 41, 216⟩, ⟨44, 50, 450, 64⟩, ⟨49, 13, 493, 216⟩, ⟨50, 11, 459, 14⟩]⟩,
  ⟨161216128090112, [⟨3, 5, 105, 227⟩, ⟨5, 3, 105, 227⟩, ⟨11, 12, 5, 80⟩, ⟨12, 5, 504, 295⟩, ⟨17, 5, 447, 207⟩, ⟨21, 5, 449, 207⟩,
    ⟨33, 3, 235, 295⟩, ⟨49, 21, 119, 80⟩]⟩,
  ⟨88923146420224, [⟨2, 5, 146, 136⟩, ⟨5, 2, 146, 136⟩, ⟨9, 11, 315, 101⟩, ⟨11, 9, 315, 101⟩, ⟨17, 11, 298, 14⟩, ⟨21, 9, 88, 269⟩,
    ⟨27, 17, 556, 15⟩, ⟨39, 27, 325, 326⟩, ⟨42, 21, 185, 326⟩]⟩,
  ⟨213717809102848, [⟨3, 5, 133, 250⟩, ⟨5, 3, 133, 250⟩, ⟨12, 5, 541, 207⟩, ⟨13, 12, 96, 64⟩, ⟨21, 27, 478, 42⟩, ⟨27, 13, 294, 326⟩,
    ⟨44, 3, 279, 295⟩, ⟨45, 5, 549, 295⟩, ⟨49, 13, 183, 42⟩, ⟨50, 44, 232, 14⟩]⟩,
  ⟨231447408672768, [⟨3, 6, 311, 50⟩, ⟨6, 3, 311, 50⟩, ⟨11, 3, 186, 267⟩, ⟨13, 6, 342, 80⟩, ⟨20, 13, 493, 216⟩, ⟨21, 28, 119, 80⟩,
    ⟨28, 21, 119, 80⟩, ⟨33, 20, 425, 209⟩, ⟨50, 11, 165, 14⟩]⟩
]

def chunk26 : List Row := [
  ⟨538554763345920, [⟨2, 3, 0, 334⟩, ⟨3, 2, 0, 334⟩, ⟨5, 6, 465, 304⟩, ⟨6, 5, 465, 304⟩, ⟨8, 43, 541, 322⟩, ⟨10, 22, 0, 335⟩,
    ⟨11, 23, 0, 337⟩, ⟨12, 28, 348, 324⟩, ⟨13, 34, 0, 340⟩, ⟨14, 35, 0, 343⟩, ⟨16, 44, 0, 347⟩, ⟨17, 21, 0, 348⟩,
    ⟨19, 32, 0, 349⟩, ⟨20, 23, 0, 350⟩, ⟨21, 28, 492, 330⟩, ⟨22, 10, 0, 335⟩, ⟨23, 11, 0, 337⟩, ⟨28, 12, 348, 324⟩,
    ⟨30, 21, 0, 351⟩, ⟨32, 19, 0, 349⟩, ⟨34, 13, 0, 340⟩, ⟨35, 14, 0, 343⟩, ⟨38, 8, 0, 355⟩, ⟨40, 43, 0, 356⟩,
    ⟨43, 8, 541, 322⟩, ⟨44, 16, 0, 347⟩, ⟨46, 10, 0, 357⟩, ⟨50, 11, 0, 358⟩, ⟨51, 14, 0, 360⟩, ⟨52, 17, 255, 348⟩,
    ⟨55, 20, 253, 350⟩]⟩,
  ⟨538554539180032, [⟨5, 6, 0, 3⟩, ⟨6, 5, 0, 3⟩]⟩,
  ⟨221070763524096, [⟨2, 32, 281, 176⟩, ⟨3, 8, 117, 244⟩, ⟨6, 8, 346, 76⟩, ⟨8, 12, 524, 267⟩, ⟨12, 8, 524, 267⟩, ⟨16, 8, 0, 336⟩,
    ⟨21, 8, 116, 325⟩, ⟨23, 6, 382, 180⟩, ⟨28, 3, 8, 220⟩, ⟨32, 2, 281, 176⟩, ⟨52, 3, 125, 275⟩]⟩,
  ⟨212205879427072, []⟩,
  ⟨466536746221568, [⟨3, 6, 415, 156⟩, ⟨6, 3, 415, 156⟩, ⟨8, 21, 0, 338⟩, ⟨10, 46, 294, 220⟩, ⟨12, 6, 544, 163⟩, ⟨17, 6, 0, 339⟩,
    ⟨21, 8, 0, 338⟩, ⟨30, 12, 250, 68⟩, ⟨35, 21, 231, 336⟩, ⟨46, 6, 559, 137⟩]⟩,
  ⟨316659433209856, []⟩,
  ⟨274961825792, []⟩,
  ⟨221895274561536, [⟨5, 6, 340, 25⟩, ⟨6, 5, 340, 25⟩, ⟨8, 21, 287, 121⟩, ⟨11, 5, 0, 341⟩, ⟨12, 5, 541, 220⟩, ⟨16, 5, 307, 216⟩,
    ⟨20, 55, 0, 342⟩, ⟨21, 5, 30, 338⟩, ⟨40, 5, 381, 244⟩, ⟨52, 55, 155, 127⟩, ⟨55, 12, 272, 272⟩]⟩,
  ⟨149533665296384, []⟩,
  ⟨80539293843456, []⟩,
  ⟨220795818999808, [⟨2, 19, 34, 137⟩, ⟨5, 21, 337, 275⟩, ⟨6, 17, 0, 344⟩, ⟨8, 21, 0, 345⟩, ⟨11, 17, 0, 346⟩, ⟨17, 6, 0, 344⟩,
    ⟨19, 2, 34, 137⟩, ⟨21, 8, 0, 345⟩, ⟨28, 21, 241, 326⟩, ⟨40, 21, 207, 325⟩]⟩,
  ⟨824639225856, []⟩
]

def chunk27 : List Row := [
  ⟨70918501564416, []⟩,
  ⟨149808464527360, []⟩,
  ⟨459389841473536, [⟨5, 6, 375, 21⟩, ⟨6, 5, 375, 21⟩, ⟨8, 21, 275, 272⟩, ⟨13, 5, 343, 345⟩, ⟨20, 23, 253, 342⟩, ⟨21, 5, 568, 244⟩,
    ⟨23, 20, 253, 342⟩, ⟨30, 5, 450, 310⟩, ⟨51, 5, 514, 275⟩]⟩,
  ⟨397473542602752, [⟨3, 6, 369, 156⟩, ⟨6, 3, 369, 156⟩, ⟨8, 14, 287, 336⟩, ⟨14, 6, 369, 127⟩, ⟨23, 6, 419, 80⟩, ⟨35, 40, 2, 42⟩,
    ⟨40, 6, 298, 80⟩, ⟨52, 40, 57, 50⟩]⟩,
  ⟨458015398199296, [⟨2, 6, 23, 99⟩, ⟨6, 2, 23, 99⟩, ⟨12, 2, 16, 137⟩, ⟨20, 55, 312, 275⟩, ⟨22, 2, 130, 109⟩, ⟨35, 2, 94, 342⟩,
    ⟨40, 12, 274, 220⟩, ⟨46, 2, 96, 37⟩, ⟨55, 12, 30, 224⟩]⟩,
  ⟨396168002273280, [⟨3, 6, 349, 136⟩, ⟨6, 3, 349, 136⟩, ⟨10, 46, 572, 275⟩, ⟨16, 44, 253, 342⟩, ⟨17, 6, 451, 80⟩, ⟨21, 6, 460, 80⟩,
    ⟨44, 16, 253, 342⟩, ⟨46, 10, 572, 275⟩, ⟨55, 6, 117, 339⟩]⟩,
  ⟨116067285860352, [⟨3, 28, 0, 352⟩, ⟨5, 44, 0, 353⟩, ⟨6, 23, 496, 121⟩, ⟨8, 44, 0, 354⟩, ⟨12, 40, 190, 42⟩, ⟨23, 6, 496, 121⟩,
    ⟨28, 3, 0, 352⟩, ⟨34, 40, 38, 64⟩, ⟨40, 12, 190, 42⟩, ⟨44, 5, 0, 353⟩]⟩,
  ⟨45629733076992, []⟩,
  ⟨43980537462784, []⟩,
  ⟨36833707687936, []⟩,
  ⟨248214969647104, [⟨3, 12, 254, 256⟩, ⟨5, 12, 79, 338⟩, ⟨6, 50, 408, 121⟩, ⟨10, 12, 178, 325⟩, ⟨12, 10, 178, 325⟩, ⟨21, 44, 0, 354⟩,
    ⟨40, 12, 252, 37⟩, ⟨44, 5, 140, 338⟩, ⟨50, 6, 408, 121⟩, ⟨51, 12, 568, 326⟩]⟩,
  ⟨492925012705280, [⟨3, 6, 415, 156⟩, ⟨6, 3, 415, 156⟩, ⟨8, 6, 117, 339⟩, ⟨12, 8, 5, 101⟩, ⟨17, 6, 547, 64⟩, ⟨19, 12, 49, 325⟩,
    ⟨21, 8, 383, 269⟩, ⟨30, 12, 56, 14⟩, ⟨46, 19, 396, 267⟩]⟩
]

def chunk28 : List Row := [
  ⟨221551733276672, [⟨2, 6, 408, 99⟩, ⟨6, 2, 408, 99⟩, ⟨8, 2, 199, 137⟩, ⟨11, 23, 294, 220⟩, ⟨12, 2, 390, 344⟩, ⟨20, 23, 572, 275⟩,
    ⟨21, 2, 100, 127⟩, ⟨23, 11, 294, 220⟩, ⟨32, 2, 175, 42⟩, ⟨40, 2, 145, 68⟩, ⟨52, 2, 135, 176⟩]⟩,
  ⟨467361317027840, [⟨3, 6, 377, 50⟩, ⟨6, 3, 377, 50⟩, ⟨8, 6, 336, 80⟩, ⟨12, 8, 81, 50⟩, ⟨14, 8, 494, 216⟩, ⟨17, 6, 428, 80⟩,
    ⟨32, 34, 0, 359⟩, ⟨34, 6, 475, 132⟩]⟩,
  ⟨422281201352704, []⟩,
  ⟨220245996109824, [⟨2, 6, 341, 99⟩, ⟨6, 2, 341, 99⟩, ⟨8, 2, 183, 42⟩, ⟨12, 8, 54, 216⟩, ⟨16, 8, 0, 361⟩, ⟨19, 2, 214, 42⟩,
    ⟨21, 8, 0, 362⟩, ⟨28, 2, 0, 363⟩, ⟨50, 8, 100, 250⟩]⟩,
  ⟨211381112012800, []⟩,
  ⟨70368812859392, []⟩,
  ⟨149808530587648, []⟩,
  ⟨531957659893760, [⟨2, 3, 0, 365⟩, ⟨3, 2, 0, 365⟩, ⟨5, 6, 359, 7⟩, ⟨6, 5, 359, 7⟩, ⟨8, 40, 0, 366⟩, ⟨10, 17, 542, 328⟩,
    ⟨11, 21, 543, 337⟩, ⟨12, 26, 492, 355⟩, ⟨13, 26, 0, 369⟩, ⟨14, 26, 541, 350⟩, ⟨15, 44, 0, 347⟩, ⟨17, 10, 542, 328⟩,
    ⟨19, 26, 0, 370⟩, ⟨20, 44, 0, 371⟩, ⟨21, 11, 543, 337⟩, ⟨22, 37, 0, 372⟩, ⟨23, 26, 212, 343⟩, ⟨26, 12, 492, 355⟩,
    ⟨28, 10, 542, 329⟩, ⟨30, 28, 219, 331⟩, ⟨32, 34, 0, 376⟩, ⟨34, 32, 0, 376⟩, ⟨35, 13, 0, 377⟩, ⟨37, 22, 0, 372⟩,
    ⟨40, 8, 0, 366⟩, ⟨42, 13, 0, 378⟩, ⟨44, 10, 198, 329⟩, ⟨45, 8, 0, 379⟩, ⟨51, 53, 549, 348⟩, ⟨52, 22, 0, 380⟩,
    ⟨53, 10, 542, 332⟩]⟩,
  ⟨531957469413376, [⟨5, 6, 0, 3⟩, ⟨6, 5, 0, 3⟩]⟩,
  ⟨531339162550272, [⟨5, 6, 364, 21⟩, ⟨6, 5, 364, 21⟩, ⟨10, 6, 392, 163⟩, ⟨12, 30, 0, 367⟩, ⟨13, 6, 394, 363⟩, ⟨15, 6, 388, 15⟩,
    ⟨21, 44, 0, 368⟩, ⟨30, 12, 0, 367⟩, ⟨32, 6, 452, 15⟩, ⟨44, 10, 98, 68⟩]⟩,
  ⟨107752273870848, []⟩,
  ⟨317758894112768, []⟩
]

def chunk29 : List Row := [
  ⟨213030399541248, [⟨2, 5, 55, 136⟩, ⟨5, 2, 55, 136⟩, ⟨10, 12, 9, 325⟩, ⟨12, 10, 9, 325⟩, ⟨19, 2, 61, 80⟩, ⟨20, 10, 39, 326⟩,
    ⟨42, 12, 91, 326⟩, ⟨44, 20, 388, 23⟩, ⟨52, 10, 447, 326⟩]⟩,
  ⟨426060908494848, [⟨2, 5, 19, 156⟩, ⟨5, 2, 19, 156⟩, ⟨12, 13, 380, 37⟩, ⟨13, 2, 61, 80⟩, ⟨14, 2, 146, 80⟩, ⟨20, 13, 547, 42⟩,
    ⟨22, 2, 70, 163⟩, ⟨32, 2, 254, 127⟩, ⟨40, 32, 280, 275⟩, ⟨44, 2, 61, 69⟩]⟩,
  ⟨318102630957056, [⟨3, 5, 53, 250⟩, ⟨5, 3, 53, 250⟩, ⟨10, 3, 176, 295⟩, ⟨13, 5, 414, 295⟩, ⟨23, 10, 65, 23⟩, ⟨26, 13, 388, 23⟩,
    ⟨30, 23, 49, 326⟩, ⟨32, 26, 492, 326⟩]⟩,
  ⟨109126718881792, [⟨3, 5, 10, 227⟩, ⟨5, 3, 10, 227⟩, ⟨10, 23, 0, 373⟩, ⟨13, 30, 136, 68⟩, ⟨19, 13, 0, 374⟩, ⟨23, 10, 0, 373⟩,
    ⟨30, 13, 136, 68⟩, ⟨35, 3, 293, 207⟩, ⟨44, 3, 0, 375⟩, ⟨52, 3, 198, 207⟩]⟩,
  ⟨72567935238144, []⟩,
  ⟨36283934081024, []⟩,
  ⟨36558762704896, []⟩,
  ⟨495673637109760, [⟨5, 6, 429, 25⟩, ⟨6, 5, 429, 25⟩, ⟨11, 5, 475, 224⟩, ⟨13, 5, 361, 310⟩, ⟨20, 5, 171, 341⟩, ⟨28, 30, 139, 64⟩,
    ⟨30, 5, 310, 269⟩, ⟨40, 30, 33, 44⟩, ⟨44, 30, 225, 207⟩, ⟨45, 5, 383, 345⟩]⟩,
  ⟨213099152539648, [⟨3, 5, 19, 227⟩, ⟨5, 3, 19, 227⟩, ⟨10, 5, 196, 341⟩, ⟨11, 5, 345, 256⟩, ⟨12, 19, 369, 163⟩, ⟨19, 12, 369, 163⟩,
    ⟨37, 11, 378, 132⟩, ⟨42, 12, 75, 90⟩, ⟨44, 5, 508, 207⟩]⟩,
  ⟨247733764521984, [⟨5, 6, 428, 44⟩, ⟨6, 5, 428, 44⟩, ⟨10, 12, 153, 325⟩, ⟨12, 10, 153, 325⟩, ⟨26, 12, 91, 326⟩, ⟨30, 6, 434, 14⟩,
    ⟨44, 5, 369, 216⟩, ⟨52, 10, 153, 326⟩]⟩,
  ⟨391151413231616, [⟨5, 6, 363, 44⟩, ⟨6, 5, 363, 44⟩, ⟨10, 5, 388, 345⟩, ⟨13, 10, 153, 207⟩, ⟨14, 5, 355, 275⟩, ⟨22, 10, 72, 64⟩,
    ⟨32, 44, 123, 44⟩, ⟨44, 5, 399, 269⟩, ⟨51, 44, 27, 207⟩]⟩
]

def chunk30 : List Row := [
  ⟨178464671006720, [⟨3, 5, 58, 227⟩, ⟨5, 3, 58, 227⟩, ⟨10, 3, 41, 209⟩, ⟨13, 10, 175, 15⟩, ⟨15, 21, 245, 373⟩, ⟨21, 3, 543, 341⟩,
    ⟨26, 3, 246, 310⟩, ⟨37, 3, 198, 207⟩, ⟨45, 10, 130, 67⟩, ⟨53, 10, 435, 64⟩]⟩,
  ⟨505363146571776, [⟨2, 3, 0, 159⟩, ⟨3, 2, 0, 159⟩, ⟨5, 2, 0, 382⟩, ⟨6, 2, 0, 383⟩, ⟨8, 27, 1, 369⟩, ⟨9, 16, 542, 328⟩,
    ⟨11, 53, 102, 323⟩, ⟨12, 30, 196, 324⟩, ⟨13, 31, 447, 322⟩, ⟨14, 28, 98, 331⟩, ⟨16, 9, 542, 328⟩, ⟨20, 38, 30, 323⟩,
    ⟨23, 30, 0, 384⟩, ⟨24, 30, 490, 356⟩, ⟨27, 8, 1, 369⟩, ⟨28, 14, 98, 331⟩, ⟨30, 9, 101, 378⟩, ⟨31, 13, 447, 322⟩,
    ⟨35, 49, 0, 385⟩, ⟨38, 20, 30, 323⟩, ⟨40, 9, 395, 369⟩, ⟨43, 8, 1, 378⟩, ⟨45, 14, 157, 331⟩, ⟨49, 31, 248, 385⟩,
    ⟨52, 9, 248, 332⟩, ⟨53, 11, 102, 323⟩]⟩,
  ⟨501377415512064, [⟨3, 6, 0, 3⟩, ⟨6, 3, 0, 3⟩]⟩,
  ⟨3985842896896, [⟨3, 5, 0, 3⟩, ⟨5, 3, 0, 3⟩]⟩,
  ⟨222788619403264, [⟨5, 6, 362, 44⟩, ⟨6, 5, 362, 44⟩, ⟨9, 6, 374, 14⟩, ⟨11, 9, 52, 101⟩, ⟨16, 5, 317, 216⟩, ⟨20, 16, 157, 295⟩,
    ⟨24, 11, 147, 325⟩, ⟨27, 20, 65, 345⟩, ⟨31, 6, 459, 15⟩, ⟨53, 11, 161, 14⟩]⟩,
  ⟨494230490644480, [⟨2, 6, 72, 67⟩, ⟨6, 2, 72, 67⟩, ⟨11, 14, 320, 295⟩, ⟨14, 11, 320, 295⟩, ⟨20, 2, 2, 42⟩, ⟨23, 6, 546, 42⟩,
    ⟨28, 14, 264, 326⟩, ⟨38, 20, 178, 216⟩, ⟨43, 6, 432, 37⟩, ⟨53, 11, 441, 326⟩]⟩
]

def certificate : List Row :=
  chunk0 ++
    (chunk1 ++
    (chunk2 ++
    (chunk3 ++
    (chunk4 ++
    (chunk5 ++
    (chunk6 ++
    (chunk7 ++
    (chunk8 ++
    (chunk9 ++
    (chunk10 ++
    (chunk11 ++
    (chunk12 ++
    (chunk13 ++
    (chunk14 ++
    (chunk15 ++
    (chunk16 ++
    (chunk17 ++
    (chunk18 ++
    (chunk19 ++
    (chunk20 ++
    (chunk21 ++
    (chunk22 ++
    (chunk23 ++
    (chunk24 ++
    (chunk25 ++
    (chunk26 ++
    (chunk27 ++
    (chunk28 ++
    (chunk29 ++
    (chunk30))))))))))))))))))))))))))))))

def certificateStates : Array Nat := #[
  562949953404928, 558517274542080, 558483187433472, 0, 554187683266560, 4363149901824, 531921213849600, 531888749936640,
  527797793587200, 4155380858880, 425536971079680, 213599561711616, 388958882103296, 6643777536, 282574689665024, 70918701318144,
  316663710875648, 105557545451520, 1651549143040, 70645836677120, 108881934024704, 108851651149824, 105557428011008, 36284085043200,
  319423277694976, 319408127868928, 283682657009664, 496440388354048, 72576491585536, 267073120894976, 267043886596096, 263911781695488,
  3190086959104, 161105473175552, 142946175287296, 55682279669760, 52795885486080, 52914030641152, 35888746725376, 2218384162816,
  123973366972416, 53328461430784, 88235942346752, 106267263631360, 106240311033856, 70524436742144, 212078178598912, 70369960525824,
  140738763423744, 178834963955712, 175921902387200, 35210150281216, 126034909331456, 3388997632, 2749987028992, 126187355504640,
  520848213540864, 520824914182144, 518992573759488, 1878511321088, 309187259138048, 291456480706560, 290272218972160, 1185482276864,
  282643212009472, 17678160887808, 97398726590464, 618617896960, 88510828642304, 79783446708224, 17678630649856, 70439208484864,
  230555526365184, 1681915904, 211106840707072, 70576513220608, 212274467831808, 141357041582080, 220110304313344, 371296714096640,
  70987223662592, 299072535658496, 19246822195200, 351849097986048, 502620233924608, 1104410574848, 351982770454528, 149535200378880,
  142346289152, 309740231983104, 9002326949888, 370695607418880, 98011904475136, 18709020147712, 71468931088384, 88116085915648,
  79319456022528, 80402324652032, 309054710743040, 1168369516544, 17610573873152, 291370585554944, 281565175218176, 449860381704192,
  1242323484672, 155830976512, 371090752798720, 493221767544832, 502017457913856, 79714664316928, 73215770624, 149550899658752,
  221573743116288, 378869278310400, 636200419328, 167336971599872, 221641992830976, 150718992351232, 1172727398400, 79237985861632,
  140823459004416, 72018150031360, 478781106028544, 478768594419712, 475001371230208, 3791919251456, 194005308538880, 53120163905536,
  175931004026880, 140815334637568, 175923479445504, 158822131826688, 141149817798656, 17601451261952, 18013227057152, 320245122203648,
  316659361382400, 319133258350592, 161912914444288, 158339338076160, 20067160948736, 337765912805376, 337690750877696, 336667483308032,
  55121610276864, 2338630664192, 317142159327232, 316660959412224, 317072739401728, 194960519331840, 442427953381376, 422215820509184,
  160529905614848, 443518749245440, 282850448375808, 53270085107712, 52776700739584, 354469019648, 505394820546560, 505363031916544,
  501408977649664, 4017405034496, 214572380192768, 72705248329728, 140759063855104, 504705939668992, 151197390471168, 551404175360,
  140746627743744, 152309787000832, 426204138045440, 140742357942272, 353108156743680, 353503293734912, 493294815543296, 352402603507712,
  422762258628608, 361349066522624, 290426225426432, 433924916379648, 292607599050752, 8946483986432, 355859590807552, 452272098115584,
  452242876399616, 3671123296256, 153195259101184, 143022478065664, 8815571369984, 12111824551936, 423615933710336, 142111898861568,
  450878368645120, 149603441704960, 292471183507456, 291724056330240, 308226344091648, 299069461233664, 290339931815936, 292817070981120,
  558517012365312, 531920964157440, 425536771325952, 247141009850368, 70935680909312, 141304424562688, 388423959183360, 36558762147840,
  105845174042624, 71743133974528, 389806937473024, 35192962678784, 70373039800320, 247688617787392, 140741784633344, 320254237343744,
  37383395737600, 494524683255808, 205019728740352, 187211719540736, 151732605190144, 142953692004352, 46180025368576, 46198815719424,
  149808459939840, 142954228383744, 28951300964352, 26388279230464, 61790621433856, 52913997742080, 8943195684864, 35254165438464,
  35332548493312, 46466715516928, 46612744765440, 29010894159872, 20066087370752, 17602924118016, 19937238712320, 17731772645376,
  55476483031040, 52779242520576, 176361022554112, 186996971700224, 178120884879360, 140748226953216, 178545013293056, 167358770479104,
  196014792376320, 46406584926208, 43980465274880, 547444049641472, 545382463438848, 2086280364032, 229403868790784, 229668008034304,
  211930866778112, 158883725246464, 158335043633152, 211657062154240, 264863117737984, 106120052473856, 494511798878208, 422214614122496,
  141014515318784, 70920649048064, 212207891906560, 422487343497216, 371090544984064, 282574489911296, 247270932480000, 335236157407232,
  299891796738048, 281755223588864, 124542242062336, 106652628484096, 18708878655488, 511830179250176, 246706144542720, 476659766853632,
  407858148769792, 407850094428160, 404628332085248, 337282709127168, 2752000360448, 316665792299008, 20342039904256, 36010080600064,
  301613004849152, 123633855004672, 70575976382464, 55941412323328, 389575546634240, 55461450776576, 354463115149312, 70781061070848,
  283680442449920, 317141997027328, 370196654129152, 124111133179904, 53810572722176, 389917532422144, 55459840098304, 204181135654912,
  204165565382656, 45162118905856, 186026308599808, 140808355905536, 158963182960640, 45301168177152, 36421323259904, 35328253558784,
  36354751201280, 150235809480704, 45641007661056, 62193811259392, 160054104719360, 195176199290880, 150708792754176, 558483453739008,
  531889003560960, 425511202848768, 108576975486976, 318308718084096, 179770303971328, 35734144942080, 141287261470720, 267044131831808,
  90297629147136, 161216128090112, 88923146420224, 213717809102848, 231447408672768, 538554763345920, 538554539180032, 221070763524096,
  212205879427072, 466536746221568, 316659433209856, 274961825792, 221895274561536, 149533665296384, 80539293843456, 220795818999808,
  824639225856, 70918501564416, 149808464527360, 459389841473536, 397473542602752, 458015398199296, 396168002273280, 116067285860352,
  45629733076992, 43980537462784, 36833707687936, 248214969647104, 492925012705280, 221551733276672, 467361317027840, 422281201352704,
  220245996109824, 211381112012800, 70368812859392, 149808530587648, 531957659893760, 531957469413376, 531339162550272, 107752273870848,
  317758894112768, 213030399541248, 426060908494848, 318102630957056, 109126718881792, 72567935238144, 36283934081024, 36558762704896,
  495673637109760, 213099152539648, 247733764521984, 391151413231616, 178464671006720, 505363146571776, 501377415512064, 3985842896896,
  222788619403264, 494230490644480
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem verified0 : CheckedRows certificateStates chunk0 :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem verified1 : CheckedRows certificateStates chunk1 :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem verified2 : CheckedRows certificateStates chunk2 :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem verified3 : CheckedRows certificateStates chunk3 :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem verified4 : CheckedRows certificateStates chunk4 :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem verified5 : CheckedRows certificateStates chunk5 :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem verified6 : CheckedRows certificateStates chunk6 :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem verified7 : CheckedRows certificateStates chunk7 :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem verified8 : CheckedRows certificateStates chunk8 :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem verified9 : CheckedRows certificateStates chunk9 :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem verified10 : CheckedRows certificateStates chunk10 :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem verified11 : CheckedRows certificateStates chunk11 :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem verified12 : CheckedRows certificateStates chunk12 :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem verified13 : CheckedRows certificateStates chunk13 :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem verified14 : CheckedRows certificateStates chunk14 :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem verified15 : CheckedRows certificateStates chunk15 :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem verified16 : CheckedRows certificateStates chunk16 :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem verified17 : CheckedRows certificateStates chunk17 :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem verified18 : CheckedRows certificateStates chunk18 :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem verified19 : CheckedRows certificateStates chunk19 :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem verified20 : CheckedRows certificateStates chunk20 :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem verified21 : CheckedRows certificateStates chunk21 :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem verified22 : CheckedRows certificateStates chunk22 :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem verified23 : CheckedRows certificateStates chunk23 :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem verified24 : CheckedRows certificateStates chunk24 :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem verified25 : CheckedRows certificateStates chunk25 :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem verified26 : CheckedRows certificateStates chunk26 :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem verified27 : CheckedRows certificateStates chunk27 :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem verified28 : CheckedRows certificateStates chunk28 :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem verified29 : CheckedRows certificateStates chunk29 :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem verified30 : CheckedRows certificateStates chunk30 :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
theorem certificateStates_eq : (certificate.map Row.state).toArray = certificateStates := by
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verification : CheckedRows (certificate.map Row.state).toArray certificate :=
  CheckedRows.translate certificateStates_eq
    (CheckedRows.append verified0
    (CheckedRows.append verified1
    (CheckedRows.append verified2
    (CheckedRows.append verified3
    (CheckedRows.append verified4
    (CheckedRows.append verified5
    (CheckedRows.append verified6
    (CheckedRows.append verified7
    (CheckedRows.append verified8
    (CheckedRows.append verified9
    (CheckedRows.append verified10
    (CheckedRows.append verified11
    (CheckedRows.append verified12
    (CheckedRows.append verified13
    (CheckedRows.append verified14
    (CheckedRows.append verified15
    (CheckedRows.append verified16
    (CheckedRows.append verified17
    (CheckedRows.append verified18
    (CheckedRows.append verified19
    (CheckedRows.append verified20
    (CheckedRows.append verified21
    (CheckedRows.append verified22
    (CheckedRows.append verified23
    (CheckedRows.append verified24
    (CheckedRows.append verified25
    (CheckedRows.append verified26
    (CheckedRows.append verified27
    (CheckedRows.append verified28
    (CheckedRows.append verified29 (verified30)))))))))))))))))))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem affine_loses : ¬ WinsFin strip := by
  have hstrip : board 562949953404928 = strip := by
    ext i
    simp only [mem_board, strip, Finset.mem_filter, Finset.mem_univ, true_and]
    revert i
    decide +kernel
  rw [← hstrip]
  exact isLosing certificate verification _ (List.mem_cons_self)

end OMA.Plane7

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_427796.main) := by
  intro both
  exact both.1 (OMA.Plane7.projective_wins OMA.Plane7.affine_loses)
