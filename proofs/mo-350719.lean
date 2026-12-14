import OMAStatements.S_mo_350719
import Mathlib

open OMA.S_mo_350719

namespace OMA.P_mo_350719

instance (G : Grp) : Group G.Carrier where
  mul := G.mul
  inv := G.inv
  one := G.one
  mul_assoc := G.mul_assoc
  one_mul := G.one_mul
  mul_one := G.mul_one
  inv_mul_cancel := G.mul_left_inv

instance (M : AbGrp) : AddCommGroup M.Carrier :=
  letI : Add M.Carrier := ⟨M.add⟩
  letI : Zero M.Carrier := ⟨M.zero⟩
  letI : Neg M.Carrier := ⟨M.neg⟩
  { AddGroup.ofLeftAxioms M.add_assoc M.zero_add M.add_left_neg with add_comm := M.add_comm }

lemma gm (G : Grp) (x y : G.Carrier) : G.mul x y = x * y := rfl
lemma gi (G : Grp) (x : G.Carrier) : G.inv x = x⁻¹ := rfl
lemma go (G : Grp) : G.one = (1 : G.Carrier) := rfl
lemma ma (M : AbGrp) (x y : M.Carrier) : M.add x y = x + y := rfl
lemma ms (M : AbGrp) (x y : M.Carrier) : M.sub x y = x - y := rfl
lemma mn (M : AbGrp) (x : M.Carrier) : M.neg x = -x := rfl
lemma mz (M : AbGrp) : M.zero = (0 : M.Carrier) := rfl

def shift_hom (G : Grp) (M : AbGrp) :
    Shift2Cocycle G M ≃ Hom2Cocycle G M := by
  refine ⟨fun w => ⟨fun a b c => w.1 (a * c⁻¹) (b * c⁻¹), ?_⟩,
    fun m => ⟨fun u v => m.1 u v 1, ?_⟩, ?_, ?_⟩
  · constructor
    · intro a b c d
      simp [gm, mul_inv_rev, mul_assoc]
    · intro a b c d
      have h := w.2 (a*d⁻¹) (b*d⁻¹) (c*d⁻¹)
      simp only [gm, gi, ms, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left] at h
      simp only [ma]
      rw [sub_eq_sub_iff_add_eq_add] at h
      simpa [add_comm] using h
  · intro u v w
    have h := m.2.2 u v w 1
    have k := m.2.1 u v w w⁻¹
    simp [gm, go] at k
    simp only [gm, gi, ms]
    rw [k, sub_eq_sub_iff_add_eq_add]
    simpa [ma, go, add_comm] using h
  · intro w
    apply Subtype.ext
    funext u v
    simp
  · intro m
    apply Subtype.ext
    funext a b c
    simpa [gm] using m.2.1 a b c c⁻¹

def shift_bar (G : Grp) (M : AbGrp) :
    Shift2Cocycle G M ≃ Bar2Cocycle G M := by
  refine ⟨fun w => ⟨fun x y => w.1 (x*y) y, ?_⟩,
    fun c => ⟨fun u v => c.1 (u*v⁻¹) v, ?_⟩, ?_, ?_⟩
  · intro x y z
    have h := w.2 (x*(y*z)) (y*z) z
    simp only [gm, gi, ms, mul_assoc, mul_inv_cancel_right] at h
    rw [sub_eq_sub_iff_add_eq_add] at h
    simp only [ma, gm, mul_assoc]
    simpa [add_comm] using h
  · intro u v w
    have h := c.2 (u*v⁻¹) (v*w⁻¹) w
    simp only [gm, ma, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_right] at h
    simp only [gm, gi, ms, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
    rw [sub_eq_sub_iff_add_eq_add]
    simpa [add_comm] using h
  · intro w
    apply Subtype.ext
    funext u v
    simp
  · intro c
    apply Subtype.ext
    funext u v
    simp

lemma eq1_shift (G : Grp) (M : AbGrp) (F : Cochain4 G M) :
    IsEq1 G M F ↔ IsShift2Cocycle (prodGrp G G) M (toShift1 F) := by
  constructor
  · intro h ⟨a,c⟩ ⟨b,d⟩ ⟨x,y⟩
    exact h a b x c d y
  · intro h a b c d e f
    exact h (a,d) (b,e) (c,f)

lemma eq2_trans (G : Grp) (M : AbGrp) (F : Cochain4 G M) :
    IsEq2 G M F ↔ IsEq1 G M (transpose4 F) := by
  constructor <;> intro h a b c d e f
  · exact h a d c b e f
  · exact h a d c b e f

lemma shift_rel (G : Grp) (M : AbGrp) : Equivalence (ShiftCohomRel G M) := by
  constructor
  · intro a
    refine ⟨fun _ => 0, ?_⟩
    intro u v
    simp [shiftCoboundary, ms, ma]
  · intro a b ⟨f,hf⟩
    refine ⟨fun x => -f x, ?_⟩
    intro u v
    have h := hf u v
    simp only [shiftCoboundary, ms, ma] at h ⊢
    calc
      _ = -(a.1 u v - b.1 u v) := by abel
      _ = _ := by rw [h]; abel
  · intro a b c ⟨f,hf⟩ ⟨g,hg⟩
    refine ⟨fun x => f x + g x, ?_⟩
    intro u v
    have h := hf u v
    have k := hg u v
    simp only [shiftCoboundary, ms, ma] at h k ⊢
    calc
      _ = (a.1 u v - b.1 u v) + (b.1 u v - c.1 u v) := by abel
      _ = _ := by rw [h,k]; abel

lemma embed (G : Grp) (M : AbGrp) :
    ∃ π : DoubleH2 G M → ShiftH2 (prodGrp G G) M × ShiftH2 (prodGrp G G) M,
      Function.Injective π := by
  let f : Double2Cocycle G M → Shift2Cocycle (prodGrp G G) M :=
    fun a => ⟨toShift1 a.1, (eq1_shift G M a.1).mp a.2.1⟩
  let g : Double2Cocycle G M → Shift2Cocycle (prodGrp G G) M :=
    fun a => ⟨toShift2 a.1, (eq1_shift G M (transpose4 a.1)).mp ((eq2_trans G M a.1).mp a.2.2)⟩
  refine ⟨Quot.lift (fun a => (Quot.mk _ (f a), Quot.mk _ (g a))) (fun a b h =>
    Prod.ext (Quot.sound h.1) (Quot.sound h.2)), ?_⟩
  intro x y
  induction x using Quot.ind with | _ a =>
  induction y using Quot.ind with | _ b =>
  intro h
  apply Quot.sound
  exact ⟨(shift_rel _ _).eqvGen_iff.mp (Quot.eqvGen_exact (congrArg Prod.fst h)),
    (shift_rel _ _).eqvGen_iff.mp (Quot.eqvGen_exact (congrArg Prod.snd h))⟩

lemma anti (G : Grp) (M : AbGrp) (p : Bihom G M) :
    IsDouble2Cocycle G M (antisymDouble p) := by
  have hl (x y z : G.Carrier) : p.toFun (x*y) z = p.toFun x z + p.toFun y z := p.map_mul_left x y z
  have hr (x y z : G.Carrier) : p.toFun x (y*z) = p.toFun x y + p.toFun x z := p.map_mul_right x y z
  have hz (x : G.Carrier) : p.toFun 1 x = 0 := by
    have h := hl 1 1 x
    simp at h
    exact h
  have hz' (x : G.Carrier) : p.toFun x 1 = 0 := by
    have h := hr x 1 1
    simp at h
    exact h
  have hi (x y : G.Carrier) : p.toFun x⁻¹ y = -p.toFun x y := by
    have h := hl x⁻¹ x y
    simp [hz] at h
    exact eq_neg_of_add_eq_zero_left h.symm
  have hj (x y : G.Carrier) : p.toFun x y⁻¹ = -p.toFun x y := by
    have h := hr x y⁻¹ y
    simp [hz'] at h
    exact eq_neg_of_add_eq_zero_left h.symm
  constructor <;> intro a b c d e f <;>
    simp only [antisymDouble, gm, gi, ms, mul_inv_rev, inv_inv, hl, hr, hi, hj] <;> abel

lemma comm_obstruction (G : Grp) (M : AbGrp) (w : G.Carrier → G.Carrier → M.Carrier)
    (hc : ∀ x y : G.Carrier, G.mul x y = G.mul y x)
    (hw : IsShift2Coboundary G M w) (x y : G.Carrier) :
    w (G.mul x y) y = w (G.mul y x) x := by
  obtain ⟨f,h⟩ := hw
  rw [h,h]
  simp only [shiftCoboundary, gm, gi, ms, ma, mul_inv_cancel_right]
  rw [show y * x = x * y from hc y x]
  abel

instance : Fintype z3Grp.Carrier := inferInstanceAs (Fintype (Fin 3))
instance : DecidableEq z3Grp.Carrier := inferInstanceAs (DecidableEq (Fin 3))
instance : DecidableEq (prodGrp z3Grp z3Grp).Carrier := inferInstanceAs (DecidableEq (Fin 3 × Fin 3))
instance : DecidableEq z3AbGrp.Carrier := inferInstanceAs (DecidableEq (Fin 3))

end OMA.P_mo_350719

open OMA.P_mo_350719

theorem OMA.solution : type_of% @OMA.S_mo_350719.main := by
  refine ⟨fun G M => ⟨⟨shift_hom G M⟩, ⟨shift_bar G M⟩⟩, ?_, ⟨anti, comm_obstruction⟩, ?_, ?_⟩
  · intro G M
    refine ⟨eq1_shift G M, eq2_trans G M, ?_, ?_, ?_, ?_, embed G M⟩
    · constructor <;> intro a b c d e f <;> simp [ms]
    · intro F H h k
      constructor <;> intro a b c d e f
      · have h₁ := h.1 a b c d e f
        have k₁ := k.1 a b c d e f
        simp only [ma, ms] at h₁ k₁ ⊢
        rw [add_sub_add_comm, h₁, k₁, ← add_sub_add_comm]
      · have h₁ := h.2 a b c d e f
        have k₁ := k.2 a b c d e f
        simp only [ma, ms] at h₁ k₁ ⊢
        rw [add_sub_add_comm, h₁, k₁, ← add_sub_add_comm]
    · intro F h
      constructor <;> intro a b c d e f
      · have k := h.1 a b c d e f
        simp only [ms,mn] at k ⊢
        simpa only [neg_sub_neg, neg_sub] using congrArg (fun x : M.Carrier => -x) k
      · have k := h.2 a b c d e f
        simp only [ms,mn] at k ⊢
        simpa only [neg_sub_neg, neg_sub] using congrArg (fun x : M.Carrier => -x) k
    · intro F h
      exact ⟨(eq2_trans G M F).mp h.2, (eq2_trans G M (transpose4 F)).mpr h.1⟩
  · have hn : ¬ IsShift2Coboundary (prodGrp z3Grp z3Grp) z3AbGrp (toShift1 (antisymDouble z3MulBihom)) := by
      intro h
      let x : (prodGrp z3Grp z3Grp).Carrier := ((1 : Fin 3), (0 : Fin 3))
      let y : (prodGrp z3Grp z3Grp).Carrier := ((0 : Fin 3), (1 : Fin 3))
      have hc : ∀ x y : (prodGrp z3Grp z3Grp).Carrier, (prodGrp z3Grp z3Grp).mul x y = (prodGrp z3Grp z3Grp).mul y x := by
        intro a b
        apply Prod.ext <;> apply Fin.ext <;> simp [prodGrp, z3Grp, Nat.add_comm]
      have k := comm_obstruction _ _ _ hc h x y
      exact (by decide +kernel : ¬ toShift1 (antisymDouble z3MulBihom) ((prodGrp z3Grp z3Grp).mul x y) y =
        toShift1 (antisymDouble z3MulBihom) ((prodGrp z3Grp z3Grp).mul y x) x) k
    exact ⟨anti _ _ _, hn, fun h => hn h.1⟩
  · constructor
    · unfold IsEq1
      decide +kernel
    · intro h
      let o : z3Grp.Carrier := (0 : Fin 3)
      let i : z3Grp.Carrier := (1 : Fin 3)
      have k := h o o i o i o
      exact (by decide +kernel : ¬ z3AbGrp.sub (z3SingleCup o o o i)
        (z3SingleCup (z3Grp.mul o (z3Grp.inv i)) (z3Grp.mul o (z3Grp.inv o))
          (z3Grp.mul o (z3Grp.inv i)) (z3Grp.mul i (z3Grp.inv o))) =
           z3AbGrp.sub (z3SingleCup o o i o) (z3SingleCup o i i o)) k
