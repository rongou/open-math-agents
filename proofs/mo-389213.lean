import OMAStatements.S_mo_389213
import Mathlib

open OMA.S_mo_389213

namespace OMA.P_mo_389213

lemma sub_add_right (G : AbGrp) (x y : G.car) :
    G.add (subAb G x y) y = x := by
  unfold subAb
  rw [G.add_assoc, G.add_left_neg, G.add_zero]

lemma add_right_cancel (G : AbGrp) (x y z : G.car)
    (h : G.add x z = G.add y z) : x = y := by
  have h' := congrArg (fun t => G.add t (G.neg z)) h
  change subAb G (G.add x z) z = subAb G (G.add y z) z at h'
  unfold subAb at h'
  have hz : G.add z (G.neg z) = G.zero := by
    rw [G.add_comm, G.add_left_neg]
  simp only [G.add_assoc, hz, G.add_zero] at h'
  exact h'

lemma hom_sub_iff {G H : AbGrp} (f : AbHom G H) (x y : G.car) :
    f.fn (subAb G x y) = H.zero ↔ f.fn x = f.fn y := by
  have hs : H.add (f.fn (subAb G x y)) (f.fn y) = f.fn x := by
    rw [← f.map_add, sub_add_right]
  constructor
  · intro h
    rw [h, H.zero_add] at hs
    exact hs.symm
  · intro h
    rw [h] at hs
    apply add_right_cancel H _ _ (f.fn y)
    rw [hs, H.zero_add]

lemma sub_zero_eq (G : AbGrp) (x y : G.car)
    (h : subAb G x y = G.zero) : x = y := by
  have hs := sub_add_right G x y
  rw [h, G.zero_add] at hs
  exact hs.symm

def zeroG : AbGrp where
  car := PUnit
  zero := PUnit.unit
  add := fun _ _ => PUnit.unit
  neg := fun _ => PUnit.unit
  add_assoc := by intros; rfl
  zero_add := by intro x; cases x; rfl
  add_zero := by intro x; cases x; rfl
  add_comm := by intros; rfl
  add_left_neg := by intros; rfl

def intG : AbGrp where
  car := Int
  zero := 0
  add := (· + ·)
  neg := Neg.neg
  add_assoc := by intros; omega
  zero_add := by intros; omega
  add_zero := by intros; omega
  add_comm := by intros; omega
  add_left_neg := by intros; omega

def zhom (G H : AbGrp) : AbHom G H where
  fn := fun _ => H.zero
  map_zero := rfl
  map_add := by intros; rw [H.zero_add]

def idhom (G : AbGrp) : AbHom G G where
  fn := id
  map_zero := rfl
  map_add := by intros; rfl

def les : FiniteBirationalLES where
  HXq := zeroG
  HYq := zeroG
  HQq := intG
  HXq1 := intG
  fPull := zhom _ _
  alpha := zhom _ _
  delta := idhom _
  exact_Y_comp := by intros; rfl
  exact_Y_ker := by intro y _; cases y; exact ⟨PUnit.unit, rfl⟩
  exact_Q_comp := by intros; rfl
  exact_Q_ker := by intro q h; exact ⟨PUnit.unit, h.symm⟩

def mv : ConductorMV where
  HXq := zeroG
  HYq := intG
  HZq := zeroG
  HEq := intG
  fPull := zhom _ _
  iPull := zhom _ _
  jPull := idhom _
  gPull := zhom _ _
  sq_comm := by intros; rfl
  exact_YZ := by
    intro y z h
    cases z
    exact ⟨PUnit.unit, h.symm, rfl⟩

end OMA.P_mo_389213

open OMA.P_mo_389213

theorem OMA.solution : type_of% @OMA.S_mo_389213.main := by
  refine ⟨?_, ?_, ?_⟩
  · unfold part1_les_cokernel_characterization
    refine ⟨?_, ?_, ?_⟩
    · intro L
      let k (y : L.HYq.car) : KerSub L.delta := ⟨L.alpha.fn y, L.exact_Q_comp y⟩
      have hk (y z : L.HYq.car) : CokerRel L.fPull y z ↔ k y = k z := by
        constructor
        · rintro ⟨x, hx⟩
          apply Subtype.ext
          change L.alpha.fn y = L.alpha.fn z
          apply (hom_sub_iff L.alpha y z).mp
          rw [← hx]
          exact L.exact_Y_comp x
        · intro h
          apply L.exact_Y_ker
          apply (hom_sub_iff L.alpha y z).mpr
          exact congrArg Subtype.val h
      let φ : Coker L.fPull → KerSub L.delta := Quot.lift k (fun y z h => (hk y z).mp h)
      refine ⟨φ, fun y => rfl, ?_, ?_⟩
      · intro c1 c2
        refine Quot.inductionOn c1 (fun y => ?_)
        refine Quot.inductionOn c2 (fun z => ?_)
        intro h
        exact Quot.sound ((hk y z).mpr h)
      · intro q
        obtain ⟨y, hy⟩ := L.exact_Q_ker q.1 q.2
        exact ⟨Quot.mk _ y, Subtype.ext hy⟩
    · intro L
      constructor
      · intro hs x y h
        have h0 := (hom_sub_iff L.delta x y).mpr h
        obtain ⟨z, hz⟩ := L.exact_Q_ker _ h0
        obtain ⟨w, hw⟩ := hs z
        apply sub_zero_eq
        rw [← hz, ← hw, L.exact_Y_comp]
      · intro hi y
        apply L.exact_Y_ker
        apply hi
        rw [L.exact_Q_comp, L.delta.map_zero]
    · intro L h y
      exact L.exact_Y_ker y (h _)
  · unfold part2_mayer_vietoris_descent_criterion
    constructor
    · intro M
      constructor
      · intro h y
        obtain ⟨x, hx⟩ := h y
        exact ⟨M.iPull.fn x, by rw [← hx, M.sq_comm]⟩
      · intro h y
        obtain ⟨z, hz⟩ := h y
        obtain ⟨x, hx, _⟩ := M.exact_YZ y z hz
        exact ⟨x, hx⟩
    · intro M h y
      obtain ⟨z, hz⟩ := h (M.jPull.fn y)
      obtain ⟨x, hx, _⟩ := M.exact_YZ y z hz.symm
      exact ⟨x, hx⟩
  · unfold part3_concrete_vanishing_and_nonvanishing_witnesses
    constructor
    · refine ⟨les, ?_, ?_⟩
      · intro h
        have hh : (1 : Int) = 0 := h (1 : Int)
        omega
      · intro y
        cases y
        exact ⟨PUnit.unit, rfl⟩
    · refine ⟨mv, ?_⟩
      intro h
      obtain ⟨x, hx⟩ := h (1 : Int)
      have hh : (0 : Int) = 1 := hx
      omega
