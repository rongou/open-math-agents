import OMAStatements.S_mo_408562
import Mathlib

-- Problem: mo-408562
-- Upstream: https://mathoverflow.net/questions/408562
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_408562

open OMA.S_mo_408562 Set

def chord (a b : ℝ) : Set Plane :=
  {q | a < q.1 ∧ q.1 < b ∧ q.2 = (a + b) * q.1 - a * b}

noncomputable def arcOf (a b : ℝ) (t : unitInterval) : Plane :=
  let x := a + (b-a) * (t : ℝ)
  (x, (a+b)*x-a*b)

theorem arc_cont (a b : ℝ) : Continuous (arcOf a b) := by
  unfold arcOf
  fun_prop

theorem arc_inj {a b : ℝ} (h : a < b) : Function.Injective (arcOf a b) := by
  intro t u he
  apply Subtype.ext
  have hq := congrArg Prod.fst he
  change a + (b-a)*(t : ℝ) = a + (b-a)*(u : ℝ) at hq
  have hh : (b-a)*((t : ℝ)-(u : ℝ)) = 0 := by linarith
  rcases mul_eq_zero.mp hh with ht | ht
  · linarith
  · linarith

theorem arc_zero (a b : ℝ) : arcOf a b 0 = (a,a*a) := by
  unfold arcOf
  change (a+(b-a)*0, (a+b)*(a+(b-a)*0)-a*b) = _
  congr 1 <;> ring

theorem arc_one (a b : ℝ) : arcOf a b 1 = (b,b*b) := by
  unfold arcOf
  change (a+(b-a)*1, (a+b)*(a+(b-a)*1)-a*b) = _
  congr 1 <;> ring

theorem arc_mem (a b : ℝ) (t : unitInterval) :
    (arcOf a b t).2 = (a+b)*(arcOf a b t).1-a*b := rfl

theorem chord_image {a b : ℝ} (h : a < b) :
    arcOf a b '' Ioo 0 1 = chord a b := by
  ext q
  constructor
  · rintro ⟨t, ht, rfl⟩
    have ht0 : 0 < (t : ℝ) := ht.1
    have ht1 : (t : ℝ) < 1 := ht.2
    change a < a+(b-a)*(t : ℝ) ∧ a+(b-a)*(t : ℝ) < b ∧ _
    refine ⟨?_, ?_, rfl⟩
    · nlinarith
    · have := mul_pos (sub_pos.mpr h) (sub_pos.mpr ht1)
      nlinarith
  · rintro ⟨hqa, hqb, hq⟩
    have hpos : 0 < b-a := sub_pos.mpr h
    have ht0 : 0 < (q.1-a)/(b-a) := div_pos (sub_pos.mpr hqa) hpos
    have ht1 : (q.1-a)/(b-a) < 1 := by
      apply (div_lt_iff₀ hpos).mpr
      linarith
    let t : unitInterval := ⟨(q.1-a)/(b-a), le_of_lt ht0, le_of_lt ht1⟩
    refine ⟨t, ⟨ht0, ht1⟩, ?_⟩
    have htval : a + (b-a)*(t : ℝ) = q.1 := by
      dsimp [t]
      field_simp
      ring
    apply Prod.ext
    · exact htval
    · change (a+b)*(a+(b-a)*(t : ℝ))-a*b = q.2
      rw [htval, hq]

theorem chord_root {a b x : ℝ} (h : x*x = (a+b)*x-a*b) :
    x = a ∨ x = b := by
  have : (x-a)*(x-b) = 0 := by nlinarith
  rcases mul_eq_zero.mp this with hh | hh
  · exact Or.inl (sub_eq_zero.mp hh)
  · exact Or.inr (sub_eq_zero.mp hh)

noncomputable def axes (m n c d : ℝ) (hne : m ≠ n) : Plane ≃ₜ Plane where
  toFun q := (q.2-n*q.1-d, q.2-m*q.1-c)
  invFun q :=
    let x := (q.1-q.2+d-c)/(m-n)
    (x, q.2+m*x+c)
  left_inv q := by
    have hn : m-n ≠ 0 := sub_ne_zero.mpr hne
    have hx : (q.2-n*q.1-d-(q.2-m*q.1-c)+d-c)/(m-n) = q.1 := by
      field_simp
      ring
    apply Prod.ext
    · exact hx
    · dsimp only
      rw [hx]
      ring
  right_inv q := by
    have hn : m-n ≠ 0 := sub_ne_zero.mpr hne
    apply Prod.ext <;> dsimp only
    · field_simp
      ring
    · ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem chord_cross {a b c d : ℝ} (hne : a+b ≠ c+d) {p : Plane}
    (hp : p ∈ chord a b ∩ chord c d) :
    ProperCrossing (chord a b) (chord c d) p := by
  let H := axes (a+b) (c+d) (-a*b) (-c*d) hne
  let U : Set Plane := {q | a < q.1 ∧ q.1 < b} ∩ {q | c < q.1 ∧ q.1 < d}
  have hU : IsOpen U := ( (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt continuous_fst continuous_const)).inter
    ((isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt continuous_fst continuous_const))
  let h := H.toOpenPartialHomeomorphOfImageEq U hU (H '' U) rfl
  refine ⟨h, ⟨⟨hp.1.1, hp.1.2.1⟩, ⟨hp.2.1, hp.2.2.1⟩⟩, ?_, ?_, ?_⟩
  · change H p = (0,0)
    apply Prod.ext
    · change p.2-(c+d)*p.1-(-c*d) = 0
      linarith [hp.2.2.2]
    · change p.2-(a+b)*p.1-(-a*b) = 0
      linarith [hp.1.2.2]
  · change H '' (chord a b ∩ U) = {q ∈ H '' U | q.2 = 0}
    ext q
    constructor
    · rintro ⟨r, ⟨hr, hrU⟩, rfl⟩
      refine ⟨⟨r, hrU, rfl⟩, ?_⟩
      change r.2-(a+b)*r.1-(-a*b) = 0
      linarith [hr.2.2]
    · rintro ⟨⟨r, hrU, rfl⟩, hz⟩
      refine ⟨r, ⟨⟨hrU.1.1, hrU.1.2, ?_⟩, hrU⟩, rfl⟩
      change r.2-(a+b)*r.1-(-a*b) = 0 at hz
      linarith
  · change H '' (chord c d ∩ U) = {q ∈ H '' U | q.1 = 0}
    ext q
    constructor
    · rintro ⟨r, ⟨hr, hrU⟩, rfl⟩
      refine ⟨⟨r, hrU, rfl⟩, ?_⟩
      change r.2-(c+d)*r.1-(-c*d) = 0
      linarith [hr.2.2]
    · rintro ⟨⟨r, hrU, rfl⟩, hz⟩
      refine ⟨r, ⟨⟨hrU.2.1, hrU.2.2, ?_⟩, hrU⟩, rfl⟩
      change r.2-(c+d)*r.1-(-c*d) = 0 at hz
      linarith


theorem sorted_ends {V : Type*} {G : SimpleGraph V} (x : V → ℝ)
    (hx : Function.Injective x) (e : G.edgeSet) :
    ∃ l r : V, e.val = s(l,r) ∧ x l < x r := by
  have hr : ∃ a b : V, e.val = s(a,b) := by
    induction e.val using Sym2.inductionOn with
    | _ a b => exact ⟨a,b,rfl⟩
  obtain ⟨a,b,hab⟩ := hr
  have hadj : G.Adj a b := by
    rw [← SimpleGraph.mem_edgeSet]
    rw [← hab]
    exact e.property
  rcases lt_or_gt_of_ne (fun h => hadj.ne (hx h)) with h | h
  · exact ⟨a,b,hab,h⟩
  · exact ⟨b,a,hab.trans Sym2.eq_swap,h⟩

theorem line_unique {a b c d : ℝ} (hne : a+b ≠ c+d)
    {p q : Plane}
    (hp : p.2 = (a+b)*p.1-a*b) (hp' : p.2 = (c+d)*p.1-c*d)
    (hq : q.2 = (a+b)*q.1-a*b) (hq' : q.2 = (c+d)*q.1-c*d) :
    p = q := by
  have he : (a+b-(c+d))*(p.1-q.1) = 0 := by linarith
  have hf : p.1 = q.1 := sub_eq_zero.mp
    ((mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hne))
  exact Prod.ext hf (by rw [hp,hq,hf])

theorem line_params_unique {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hs : a+b = c+d) (hp : a*b = c*d) : a = c ∧ b = d := by
  have ha : a = c ∨ a = d := chord_root (by
    rw [← hs, ← hp]
    ring)
  rcases ha with ha | ha
  · exact ⟨ha, by linarith⟩
  · exfalso
    linarith

theorem drawing_exists {V : Type*} {G : SimpleGraph V} (x : V → ℝ)
    (hx : Function.Injective x) :
    ∃ (d : Drawing G) (L R : G.edgeSet → V),
      IsGood d ∧
      (∀ e, e.val = s(L e,R e) ∧ x (L e) < x (R e)) ∧
      (∀ e, edgeInterior d e = chord (x (L e)) (x (R e))) := by
  classical
  choose L R hspec hlt using sorted_ends (G := G) x hx
  let d : Drawing G :=
    { position := fun v => (x v, x v*x v)
      position_injective := fun _ _ h => hx (congrArg Prod.fst h)
      arc := fun e => arcOf (x (L e)) (x (R e))
      arc_continuous := fun e => arc_cont _ _
      arc_injective := fun e => arc_inj (hlt e)
      endpoints := by
        intro e
        change (fun v => (x v, x v*x v)) '' {v | v ∈ e.val} =
          {arcOf (x (L e)) (x (R e)) 0, arcOf (x (L e)) (x (R e)) 1}
        rw [arc_zero, arc_one, hspec]
        ext q
        simp only [Set.mem_image, Set.mem_ofPred_eq, Sym2.mem_iff, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        constructor
        · rintro ⟨v, hv, rfl⟩
          rcases hv with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨L e, Or.inl rfl, rfl⟩
          · exact ⟨R e, Or.inr rfl, rfl⟩
      avoids_other_vertices := by
        intro e v hv
        obtain ⟨t, ht⟩ := hv
        have hh := arc_mem (x (L e)) (x (R e)) t
        change arcOf (x (L e)) (x (R e)) t = (x v,x v*x v) at ht
        rw [ht] at hh
        have h := chord_root hh
        rw [hspec, Sym2.mem_iff]
        exact h.imp (fun h => hx h) (fun h => hx h) }
  have hinterior (e : G.edgeSet) : edgeInterior d e = chord (x (L e)) (x (R e)) :=
    chord_image (hlt e)
  refine ⟨d, L, R, ?_, fun e => ⟨hspec e,hlt e⟩, hinterior⟩
  intro e f hef
  dsimp only
  rw [hinterior, hinterior]
  have hslope (p : Plane) (hp : p ∈ chord (x (L e)) (x (R e)) ∩
        chord (x (L f)) (x (R f))) :
      x (L e)+x (R e) ≠ x (L f)+x (R f) := by
    intro hsum
    have hp' := hp.1.2.2
    have hp'' := hp.2.2.2
    rw [hsum] at hp'
    have hprod : x (L e)*x (R e) = x (L f)*x (R f) := by linarith
    obtain ⟨hl,hr⟩ := line_params_unique (hlt e) (hlt f) hsum hprod
    apply hef
    apply Subtype.ext
    rw [hspec, hspec, hx hl, hx hr]
  refine ⟨?_, ?_, ?_⟩
  · intro p hp q hq
    exact line_unique (hslope p hp) hp.1.2.2 hp.2.2.2 hq.1.2.2 hq.2.2.2
  · intro p hp
    exact chord_cross (hslope p hp) hp
  · rintro ⟨v, hv, hv'⟩
    rw [Set.disjoint_left]
    intro p hp hp'
    have hve : x v*x v = (x (L e)+x (R e))*x v-x (L e)*x (R e) := by
      rw [hspec, Sym2.mem_iff] at hv
      rcases hv with rfl | rfl <;> ring
    have hvf : x v*x v = (x (L f)+x (R f))*x v-x (L f)*x (R f) := by
      rw [hspec, Sym2.mem_iff] at hv'
      rcases hv' with rfl | rfl <;> ring
    have heq : p = (x v,x v*x v) :=
      line_unique (hslope p ⟨hp,hp'⟩) hp.2.2 hp'.2.2 hve hvf
    rw [heq] at hp
    rw [hspec, Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · exact lt_irrefl _ hp.1
    · exact lt_irrefl _ hp.2.1


theorem layout {V : Type*} [Finite V] (G : SimpleGraph V) (S : Finset V) :
    ∃ x : V → ℝ, Function.Injective x ∧
      ∀ C D : (deleteVertices G S).ConnectedComponent, C ≠ D →
        (∀ v ∈ Subtype.val '' C.supp, ∀ w ∈ Subtype.val '' D.supp, x v < x w) ∨
        (∀ v ∈ Subtype.val '' C.supp, ∀ w ∈ Subtype.val '' D.supp, x w < x v) := by
  classical
  let G' := deleteVertices G S
  let ev := Finite.equivFin V
  let ec := Finite.equivFin G'.ConnectedComponent
  let N := Nat.card V + 1
  let k : V → ℕ := fun v =>
    if h : v ∉ S then (ec (G'.connectedComponentMk ⟨v,h⟩)).val + 1 else 0
  let i : V → ℕ := fun v => (ev v).val
  let r : V → ℕ := fun v => k v * N + i v
  let x : V → ℝ := fun v => (r v : ℝ)
  have hi (v : V) : i v < N := by
    have := (ev v).isLt
    dsimp [N,i]
    omega
  have hmono (v w : V) (h : k v < k w) : x v < x w := by
    have h₁ : r v < r w := by
      calc
        r v = k v * N + i v := rfl
        _ < k v * N + N := Nat.add_lt_add_left (hi v) _
        _ = (k v + 1) * N := by ring
        _ ≤ k w * N := Nat.mul_le_mul_right N (Nat.succ_le_of_lt h)
        _ ≤ r w := Nat.le_add_right _ _
    change (r v : ℝ) < (r w : ℝ)
    exact_mod_cast h₁
  have hk (C : G'.ConnectedComponent) (v : V) (hv : v ∈ Subtype.val '' C.supp) :
      k v = (ec C).val + 1 := by
    obtain ⟨u, hu, rfl⟩ := hv
    have huc := (C.mem_supp_iff u).mp hu
    have hu' := u.property
    simp only [k, dif_pos hu']
    rw [huc]
  refine ⟨x, ?_, ?_⟩
  · intro v w hvw
    have heq : k v = k w := by
      rcases lt_trichotomy (k v) (k w) with h | h | h
      · exact False.elim ((ne_of_lt (hmono v w h)) hvw)
      · exact h
      · exact False.elim ((ne_of_lt (hmono w v h)) hvw.symm)
    have hr : r v = r w := by
      change (r v : ℝ) = (r w : ℝ) at hvw
      exact_mod_cast hvw
    have hii : i v = i w := by
      dsimp [r] at hr
      rw [heq] at hr
      omega
    exact ev.injective (Fin.ext hii)
  · intro C D hCD
    have hne : (ec C).val ≠ (ec D).val := fun h => hCD (ec.injective (Fin.ext h))
    rcases lt_or_gt_of_ne hne with h | h
    · left
      intro v hv w hw
      apply hmono
      rw [hk C v hv, hk D w hw]
      omega
    · right
      intro v hv w hw
      apply hmono
      rw [hk C v hv, hk D w hw]
      omega

end OMA.Aux_mo_408562

theorem OMA.solution : type_of% @OMA.S_mo_408562.main := by
  classical
  open OMA.S_mo_408562 OMA.Aux_mo_408562 in
  intro V _ G S _ _
  obtain ⟨x,hx,hblock⟩ := OMA.Aux_mo_408562.layout G S
  obtain ⟨d,L,R,hgood,hends,hinterior⟩ := OMA.Aux_mo_408562.drawing_exists (G := G) x hx
  refine ⟨d,hgood,?_⟩
  intro C D e f hCD he hf
  have heL := he (L e) (by rw [(hends e).1, Sym2.mem_iff]; exact Or.inl rfl)
  have heR := he (R e) (by rw [(hends e).1, Sym2.mem_iff]; exact Or.inr rfl)
  have hfL := hf (L f) (by rw [(hends f).1, Sym2.mem_iff]; exact Or.inl rfl)
  have hfR := hf (R f) (by rw [(hends f).1, Sym2.mem_iff]; exact Or.inr rfl)
  rw [hinterior, hinterior, Set.disjoint_left]
  intro p hp hp'
  rcases hblock C D hCD with h | h
  · have hh := h (R e) heR (L f) hfL
    exact (not_lt_of_ge (le_of_lt hp'.1)) (lt_trans hp.2.1 hh)
  · have hh := h (L e) heL (R f) hfR
    exact (not_lt_of_ge (le_of_lt hp.1)) (lt_trans hp'.2.1 hh)
