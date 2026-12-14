import OMAStatements.S_mo_499319
import Mathlib

open OMA.S_mo_499319
open BigOperators

namespace OMA.P_mo_499319

abbrev ring (K : CommRingData) : CommRing K.Carrier :=
  letI : Add K.Carrier := ⟨K.add⟩
  letI : Mul K.Carrier := ⟨K.mul⟩
  letI : Neg K.Carrier := ⟨K.neg⟩
  letI : Zero K.Carrier := ⟨K.zero⟩
  letI : One K.Carrier := ⟨K.one⟩
  CommRing.ofMinimalAxioms K.add_assoc K.zero_add K.add_left_neg
    K.mul_assoc K.mul_comm K.one_mul K.left_distrib

instance (K : CommRingData) : Std.Associative K.mul := ⟨K.mul_assoc⟩
instance (K : CommRingData) : Std.Commutative K.mul := ⟨K.mul_comm⟩

lemma sum_eq (K : CommRingData) {n : Nat} (f : Fin n → K.Carrier) :
    letI := ring K
    finSum K f = ∑ i, f i := by
  letI := ring K
  induction n with
  | zero => simp [finSum]; rfl
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, finSum, ih]
    rfl

lemma pull (K : CommRingData) {n : Nat} (s : K.Carrier) (f : Fin n → K.Carrier) :
    finSum K (fun i => K.mul s (f i)) = K.mul s (finSum K f) := by
  induction n with
  | zero => exact (K.mul_zero s).symm
  | succ n ih => simp only [finSum, ih, K.left_distrib]

lemma deltaL (K : CommRingData) {n : Nat} (j : Fin n) (f : Fin n → K.Carrier) :
    finSum K (fun i => K.mul (kDelta K j i) (f i)) = f j := by
  letI := ring K
  rw [sum_eq]
  change (∑ i : Fin n, (if j.val == i.val then (1 : K.Carrier) else 0) * f i) = f j
  simp [beq_iff_eq, Fin.val_inj, ite_mul]

lemma delta_symm (K : CommRingData) {n : Nat} (i j : Fin n) :
    kDelta K i j = kDelta K j i := by
  by_cases h : i.val = j.val
  · simp [kDelta, h]
  · simp [kDelta, h, Ne.symm h]

lemma delta_self (K : CommRingData) {n : Nat} (i : Fin n) : kDelta K i i = K.one := by
  simp [kDelta]

lemma facF {K : CommRingData} {L : Type} (θ : Gauge K L) (a b c d e f : L) :
    K.mul (gaugeFactor θ a b e) (K.mul (gaugeFactor θ e c d)
      (K.mul (gaugeFactorInv θ b c f) (gaugeFactorInv θ a f d))) = K.one := by
  unfold gaugeFactor gaugeFactorInv
  calc
    _ = K.mul (K.mul (θ a).val (θ a).inv)
        (K.mul (K.mul (θ b).val (θ b).inv)
        (K.mul (K.mul (θ c).val (θ c).inv)
        (K.mul (K.mul (θ d).inv (θ d).val)
        (K.mul (K.mul (θ e).inv (θ e).val) (K.mul (θ f).val (θ f).inv))))) := by ac_rfl
    _ = K.one := by simp only [RingUnit.mul_inv, RingUnit.inv_mul, K.one_mul]

lemma facR {K : CommRingData} {L : Type} (θ : Gauge K L) (a b c : L) :
    K.mul (gaugeFactor θ a b c) (gaugeFactorInv θ b a c) = K.one := by
  unfold gaugeFactor gaugeFactorInv
  calc
    _ = K.mul (K.mul (θ a).val (θ a).inv)
        (K.mul (K.mul (θ b).val (θ b).inv) (K.mul (θ c).inv (θ c).val)) := by ac_rfl
    _ = K.one := by simp only [RingUnit.mul_inv, RingUnit.inv_mul, K.one_mul]

lemma fac_same {K : CommRingData} {L : Type} (θ : Gauge K L) (a b c : L) :
    K.mul (gaugeFactor θ a b c) (gaugeFactorInv θ a b c) = K.one := by
  have h : gaugeFactorInv θ a b c = gaugeFactorInv θ b a c := by
    unfold gaugeFactorInv
    ac_rfl
  rw [h, facR]

lemma gaugeF {K : CommRingData} {D : FusionFRData K} (U : VertexTrans D)
    (θ : Gauge K D.L) (h : PreservesF U) : PreservesF (gaugeAct θ U) := by
  intro a b c d e f i j k l
  have H (x y z w t : K.Carrier) :
      K.mul (K.mul (gaugeFactor θ a b e) x)
        (K.mul (K.mul (gaugeFactor θ e c d) y)
        (K.mul z (K.mul (K.mul (gaugeFactorInv θ b c f) w)
          (K.mul (gaugeFactorInv θ a f d) t)))) = K.mul x (K.mul y (K.mul z (K.mul w t))) := by
    calc
      _ = K.mul (K.mul (gaugeFactor θ a b e) (K.mul (gaugeFactor θ e c d)
          (K.mul (gaugeFactorInv θ b c f) (gaugeFactorInv θ a f d))))
          (K.mul x (K.mul y (K.mul z (K.mul w t)))) := by ac_rfl
      _ = _ := by rw [facF, K.one_mul]
  simpa only [gaugeAct, H] using h a b c d e f i j k l

lemma gaugeR {K : CommRingData} {D : FusionFRData K} (U : VertexTrans D)
    (θ : Gauge K D.L) (h : PreservesR U) : PreservesR (gaugeAct θ U) := by
  intro a b c i j
  have H (x y z : K.Carrier) :
      K.mul (K.mul (gaugeFactor θ b a c) x) (K.mul y (K.mul (gaugeFactorInv θ a b c) z))
      = K.mul x (K.mul y z) := by
    calc
      _ = K.mul (K.mul (gaugeFactor θ b a c) (gaugeFactorInv θ a b c))
          (K.mul x (K.mul y z)) := by ac_rfl
      _ = _ := by rw [facR, K.one_mul]
  simpa only [gaugeAct, H] using h a b c i j

def ident {K : CommRingData} (D : FusionFRData K) : VertexTrans D where
  mat _ _ _ := kDelta K
  inv _ _ _ := kDelta K
  mul_inv _ _ _ i j := deltaL K i (fun k => kDelta K k j)
  inv_mul _ _ _ i j := deltaL K i (fun k => kDelta K k j)

lemma identF {K : CommRingData} (D : FusionFRData K) : PreservesF (ident D) := by
  intro a b c d e f i j k l
  have H (x y z w t : K.Carrier) :
      K.mul x (K.mul y (K.mul z (K.mul w t))) = K.mul x (K.mul y (K.mul w (K.mul t z))) := by ac_rfl
  simp only [ident, H, pull, deltaL, delta_symm K _ k, delta_symm K _ l]

lemma identR {K : CommRingData} (D : FusionFRData K) : PreservesR (ident D) := by
  intro a b c i j
  simp only [ident]
  simp_rw [K.mul_comm (D.R a b c _ _) (kDelta K _ j), delta_symm K _ j, pull, deltaL]

lemma trivial {K : CommRingData} {D : FusionFRData K} (U : VertexTrans D)
    (h : IsTrivialGauge U) : PreservesF U ∧ PreservesR U := by
  obtain ⟨θ, hθ⟩ := h
  have hinv (a b c : D.L) (i j : Fin (D.N a b c)) :
      U.inv a b c i j = K.mul (gaugeFactorInv θ a b c) (kDelta K i j) := by
    have eq := U.mul_inv a b c i j
    simp_rw [hθ, K.mul_assoc, pull, deltaL] at eq
    calc
      _ = K.mul (gaugeFactorInv θ a b c) (K.mul (gaugeFactor θ a b c) (U.inv a b c i j)) := by
        rw [← K.mul_assoc, K.mul_comm (gaugeFactorInv θ a b c), fac_same, K.one_mul]
      _ = _ := by rw [eq]
  have hm : U.mat = (gaugeAct θ (ident D)).mat := funext fun a => funext fun b =>
    funext fun c => funext fun i => funext fun j => hθ a b c i j
  have hi : U.inv = (gaugeAct θ (ident D)).inv := funext fun a => funext fun b =>
    funext fun c => funext fun i => funext fun j => hinv a b c i j
  constructor
  · simpa only [PreservesF, ← hm, ← hi] using gaugeF (ident D) θ (identF D)
  · simpa only [PreservesR, ← hm, ← hi] using gaugeR (ident D) θ (identR D)

instance (G : AbGroupData) : Std.Associative G.add := ⟨G.add_assoc⟩
instance (G : AbGroupData) : Std.Commutative G.add := ⟨G.add_comm⟩

lemma cocycle (G : AbGroupData) (div : ∀ g : G.Carrier, ∃ h, G.add h h = g)
    (u : Bool → Bool → G.Carrier) (hu : IsSym2CocycleZ2 G u) : Is2CoboundaryZ2 G u := by
  let v := u false false
  let x := u false true
  have e : G.add v x = G.add x x := hu.1 false false true
  have hv : v = x := by
    have e' := congrArg (G.add (G.neg x)) e
    change G.add (G.neg x) (G.add v x) = G.add (G.neg x) (G.add x x) at e'
    rw [show G.add (G.neg x) (G.add v x) = G.add (G.add (G.neg x) x) v by ac_rfl,
      ← G.add_assoc, G.add_left_neg, G.zero_add, G.zero_add] at e'
    exact e'
  obtain ⟨w, hw⟩ := div (G.add (u true true) v)
  refine ⟨fun b => if b then w else v, ?_⟩
  intro a b
  have cancel (p q : G.Carrier) : G.add (G.add p q) (G.neg q) = p := by
    rw [G.add_assoc, G.add_comm q, G.add_left_neg, G.add_zero]
  cases a <;> cases b
  · exact (cancel v v).symm
  · change x = G.add (G.add v w) (G.neg w)
    rw [cancel, hv]
  · change u true false = G.add (G.add w v) (G.neg w)
    rw [hu.2 false true, G.add_comm w v, cancel, hv]
  · change u true true = G.add (G.add w w) (G.neg v)
    rw [hw, cancel]

lemma obstruction {K : CommRingData} {D : FusionFRData K} (U : VertexTrans D)
    (a b c : D.L) (i j : Fin (D.N a b c)) (h : U.mat a b c i i ≠ U.mat a b c j j) :
    ¬ IsTrivialGauge U := by
  rintro ⟨θ, hθ⟩
  apply h
  rw [hθ, hθ, delta_self, delta_self]

def zmat (a b c : z2Mult2Data.L) (i j : Fin (z2Mult2Data.N a b c)) : Int :=
  if i.val == j.val then if i.val == 0 then 1 else -1 else 0

instance : Fintype z2Mult2Data.L := inferInstanceAs (Fintype Bool)
instance : DecidableEq intRing.Carrier := inferInstanceAs (DecidableEq Int)

def ztrans : VertexTrans z2Mult2Data where
  mat := zmat
  inv := zmat
  mul_inv := by decide +kernel
  inv_mul := by decide +kernel

lemma zorth : ztrans.IsOrthogonal := by
  unfold VertexTrans.IsOrthogonal
  decide +kernel

lemma zF : PreservesF ztrans := by
  unfold PreservesF
  decide +kernel

lemma zR : PreservesR ztrans := by
  unfold PreservesR
  decide +kernel

def ratGroup : AbGroupData where
  Carrier := ℚ
  zero := 0
  add := (· + ·)
  neg := (- ·)
  add_assoc := add_assoc
  zero_add := zero_add
  add_zero := add_zero
  add_comm := add_comm
  add_left_neg := neg_add_cancel

lemma ratDiv (g : ratGroup.Carrier) : ∃ h : ratGroup.Carrier, ratGroup.add h h = g := by
  change ℚ at g
  change ∃ h : ℚ, h + h = g
  exact ⟨g / 2, by ring⟩

end OMA.P_mo_499319

open OMA.P_mo_499319

theorem OMA.solution : type_of% @OMA.S_mo_499319.main := by
  refine ⟨?_, cocycle, fun K D => obstruction, ?_, ?_⟩
  · intro K D U
    exact ⟨fun h θ => ⟨gaugeF U θ h.1, gaugeR U θ h.2⟩, trivial U⟩
  · refine ⟨ztrans, zorth, zF, zR, obstruction ztrans true true false (0 : Fin 2) (1 : Fin 2) ?_⟩
    decide
  · exact ⟨ratGroup, (0 : ℚ), (1 : ℚ), by change (0 : ℚ) ≠ 1; decide, ratDiv, cocycle ratGroup ratDiv⟩
