import OMAStatements.S_mo_21875
import Mathlib

open OMA.S_mo_21875

namespace OMA.P_mo_21875

def mkGrp {A : Type} (z : A) (a : A → A → A) (n : A → A)
    (ha : ∀ x y t, a (a x y) t = a x (a y t))
    (hc : ∀ x y, a x y = a y x)
    (hz : ∀ x, a z x = x) (hn : ∀ x, a (n x) x = z) : AddCommGroup A :=
  letI : Add A := ⟨a⟩
  letI : Zero A := ⟨z⟩
  letI : Neg A := ⟨n⟩
  { AddGroup.ofLeftAxioms ha hz hn with add_comm := hc }

lemma topPair (L : WeightLatticeData) (w : L.W) (lam nu mu eta : L.P)
    (h1 : LeW L w mu (L.wAct w lam))
    (h2 : LeW L w eta (L.wAct w nu))
    (h3 : L.add mu eta = L.wAct w (L.add lam nu)) :
    mu = L.wAct w lam ∧ eta = L.wAct w nu := by
  letI : AddCommGroup L.P :=
    mkGrp L.zero L.add L.neg L.add_assoc L.add_comm L.zero_add L.add_left_neg
  change mu + eta = L.wAct w (L.add lam nu) at h3
  rw [L.wAct_add] at h3
  change mu + eta = L.wAct w lam + L.wAct w nu at h3
  have hs : L.add (L.add (L.wAct w lam) (L.neg mu))
      (L.add (L.wAct w nu) (L.neg eta)) = L.zero := by
    change L.wAct w lam + -mu + (L.wAct w nu + -eta) = 0
    rw [show L.wAct w lam + -mu + (L.wAct w nu + -eta) =
          (L.wAct w lam + L.wAct w nu) - (mu + eta) by abel, ← h3, sub_self]
  have hz := congrArg (L.wAct (L.wInv w)) hs
  rw [L.wAct_add, L.wAct_zero] at hz
  obtain ⟨ha,hb⟩ := L.pos_pointed _ _ h1 h2 hz
  have a := congrArg (L.wAct w) ha
  have b := congrArg (L.wAct w) hb
  rw [L.wAct_inv_right, L.wAct_zero] at a b
  change L.wAct w lam + -mu = 0 at a
  change L.wAct w nu + -eta = 0 at b
  exact ⟨(eq_of_sub_eq_zero a).symm, (eq_of_sub_eq_zero b).symm⟩

lemma conv (L : WeightLatticeData) (w : L.W) (lam nu : L.P)
    (c1 : ExtremeCharacter L w (L.wAct w lam))
    (c2 : ExtremeCharacter L w (L.wAct w nu))
    (pairs : List (L.P × L.P))
    (hs : ∀ p ∈ pairs, L.add p.1 p.2 = L.wAct w (L.add lam nu))
    (hn : pairs.Nodup) :
    charConvSum c1.mult c2.mult pairs =
      @ite Nat ((L.wAct w lam, L.wAct w nu) ∈ pairs) (Classical.propDecidable _) 1 0 := by
  classical
  induction pairs with
  | nil => simp [charConvSum]
  | cons p ps ih =>
    obtain ⟨hn1,hn2⟩ := List.nodup_cons.mp hn
    have ht := hs p (by simp)
    have hr := ih (fun q hq => hs q (by simp [hq])) hn2
    have hp : c1.mult p.1 * c2.mult p.2 ≠ 0 →
        p = (L.wAct w lam, L.wAct w nu) := by
      intro h
      have h1 : c1.mult p.1 ≠ 0 := by intro h'; simp [h'] at h
      have h2 : c2.mult p.2 ≠ 0 := by intro h'; simp [h'] at h
      obtain ⟨a,b⟩ := topPair L w lam nu p.1 p.2 (c1.supp_le _ h1) (c2.supp_le _ h2) ht
      exact Prod.ext a b
    by_cases h : p = (L.wAct w lam, L.wAct w nu)
    · subst p
      simp [charConvSum, c1.top_mult, c2.top_mult, hr, hn1]
    · have hz : c1.mult p.1 * c2.mult p.2 = 0 := by by_contra hh; exact h (hp hh)
      rcases p with ⟨p,q⟩
      simp only [charConvSum, hz, zero_add, hr, List.mem_cons]
      simp [Ne.symm h]


lemma proportional (k : KField) (V : KVec k) (S : V.Carrier → Prop) (g i : V.Carrier)
    (hg : IsOneDimSpanned V S g) (hi : S i) (hn : i ≠ V.zero) :
    ∃ c : k.Carrier, c ≠ k.zero ∧ g = V.smul c i ∧
        ∀ c' : k.Carrier, g = V.smul c' i → c' = c := by
  letI : AddCommGroup k.Carrier :=
    mkGrp k.zero k.add k.neg k.add_assoc k.add_comm k.zero_add k.add_left_neg
  letI : AddCommGroup V.Carrier :=
    mkGrp V.zero V.add V.neg V.add_assoc V.add_comm V.zero_add V.add_left_neg
  have zsm (v : V.Carrier) : V.smul k.zero v = V.zero := by
    have h := V.add_smul k.zero k.zero v
    rw [k.zero_add] at h
    change V.smul k.zero v = V.smul k.zero v + V.smul k.zero v at h
    exact (add_left_cancel (show V.smul k.zero v + V.smul k.zero v =
      V.smul k.zero v + 0 by rw [add_zero, ← h]))
  have smz (r : k.Carrier) : V.smul r V.zero = V.zero := by
    have h := V.smul_add r V.zero V.zero
    rw [V.zero_add] at h
    change V.smul r V.zero = V.smul r V.zero + V.smul r V.zero at h
    exact (add_left_cancel (show V.smul r V.zero + V.smul r V.zero =
      V.smul r V.zero + 0 by rw [add_zero, ← h]))
  obtain ⟨d,hd⟩ := hg.2.2 i hi
  have dn : d ≠ k.zero := by intro h; apply hn; rw [hd,h,zsm]
  have hc := k.mul_inv_cancel d dn
  have eqg : g = V.smul (k.inv d) i := by
    rw [hd, ← V.mul_smul, k.mul_comm, hc, V.one_smul]
  refine ⟨k.inv d, ?_, eqg, ?_⟩
  · intro h
    apply hg.2.1
    rw [eqg, h, zsm]
  · intro c' he
    by_contra hne
    have hh : V.smul (k.add c' (k.neg (k.inv d))) i = V.zero := by
      rw [V.add_smul]
      have h := V.add_smul (k.neg (k.inv d)) (k.inv d) i
      rw [k.add_left_neg, zsm] at h
      rw [← he, eqg]
      rw [V.add_comm]
      exact h.symm
    have hnc : k.add c' (k.neg (k.inv d)) ≠ k.zero := by
      intro h
      apply hne
      change c' - k.inv d = 0 at h
      exact eq_of_sub_eq_zero h
    have hm := k.mul_inv_cancel _ hnc
    apply hn
    calc
      i = V.smul k.one i := (V.one_smul i).symm
      _ = V.smul (k.mul (k.add c' (k.neg (k.inv d))) (k.inv (k.add c' (k.neg (k.inv d))))) i := by rw [hm]
      _ = V.zero := by rw [k.mul_comm, V.mul_smul, hh, smz]

abbrev fk : KField where
  Carrier := ZMod 5
  zero := 0
  one := 1
  add := (· + ·)
  neg := Neg.neg
  mul := (· * ·)
  inv := Inv.inv
  zero_ne_one := by decide +kernel
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_zero := add_zero
  add_left_neg := neg_add_cancel
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  one_mul := one_mul
  mul_one := mul_one
  left_distrib := mul_add
  mul_inv_cancel := by decide +kernel

abbrev kv (n : ℕ) : KVec fk where
  Carrier := Fin n → ZMod 5
  zero := 0
  add := (· + ·)
  neg := Neg.neg
  smul := fun (r : ZMod 5) v => r • v
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_zero := add_zero
  add_left_neg := neg_add_cancel
  one_smul := one_smul _
  mul_smul := mul_smul
  smul_add := smul_add
  add_smul := add_smul

def h1 (v : Fin 2 → ZMod 5) : Fin 2 → ZMod 5 := ![v 0, -v 1]
def e1 (v : Fin 2 → ZMod 5) : Fin 2 → ZMod 5 := ![v 1, 0]
def f1 (v : Fin 2 → ZMod 5) : Fin 2 → ZMod 5 := ![0, v 0]
def h4 (v : Fin 4 → ZMod 5) : Fin 4 → ZMod 5 := ![2*v 0, 0, 0, -2*v 3]
def e4 (v : Fin 4 → ZMod 5) : Fin 4 → ZMod 5 := ![v 1 + v 2, v 3, v 3, 0]
def f4 (v : Fin 4 → ZMod 5) : Fin 4 → ZMod 5 := ![0, v 0, v 0, v 1 + v 2]

abbrev rep1 : Sl2Rep fk where
  V := kv 2
  H := h1
  E := e1
  F := f1
  H_add := by intros; funext j; fin_cases j <;> simp [h1]; all_goals ring
  H_smul := by intros; funext j; fin_cases j <;> simp [h1]; all_goals ring
  E_add := by intros; funext j; fin_cases j <;> simp [e1]; all_goals ring
  E_smul := by intros; funext j; fin_cases j <;> simp [e1]; all_goals ring
  F_add := by intros; funext j; fin_cases j <;> simp [f1]; all_goals ring
  F_smul := by intros; funext j; fin_cases j <;> simp [f1]; all_goals ring
  comm_HE := by intros; funext j; fin_cases j <;> simp [h1,e1]; all_goals ring
  comm_HF := by intros; funext j; fin_cases j <;> simp [h1,f1]; all_goals ring
  comm_EF := by intros; funext j; fin_cases j <;> simp [h1,e1,f1]; all_goals ring

abbrev rep4 : Sl2Rep fk where
  V := kv 4
  H := h4
  E := e4
  F := f4
  H_add := by intros; funext j; fin_cases j <;> simp [h4]; all_goals ring
  H_smul := by intros; funext j; fin_cases j <;> simp [h4]; all_goals ring
  E_add := by intros; funext j; fin_cases j <;> simp [e4]; all_goals ring
  E_smul := by intros; funext j; fin_cases j <;> simp [e4]; all_goals ring
  F_add := by intros; funext j; fin_cases j <;> simp [f4]; all_goals ring
  F_smul := by intros; funext j; fin_cases j <;> simp [f4]; all_goals ring
  comm_HE := by intros; funext j; fin_cases j <;> simp [h4,e4]; all_goals ring
  comm_HF := by intros; funext j; fin_cases j <;> simp [h4,f4]; all_goals ring
  comm_EF := by intros; funext j; fin_cases j <;> simp [h4,e4,f4]; all_goals ring

def ten (u v : Fin 2 → ZMod 5) : Fin 4 → ZMod 5 :=
  ![u 0*v 0, u 0*v 1, u 1*v 0, u 1*v 1]

end OMA.P_mo_21875

open OMA.P_mo_21875

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_21875.main := by
  refine ⟨?_,topPair,?_,proportional,?_⟩
  · intro k L H N M1 M2 TP w lam nu u v hu hv
    refine ⟨TP.tens_ne_zero _ _ hu.1 hv.1, ?_, ?_⟩
    · intro h
      rw [TP.hAct_tens, hu.2.1 h, hv.2.1 h, TP.tens_smul_left, TP.tens_smul_right,
        ← TP.T.V.add_smul, L.wAct_add, TP.T.evalWt_add, ← TP.evalWt_eq1, ← TP.evalWt_eq2]
    · intro x
      rw [TP.nAct_tens, hu.2.2, hv.2.2, TP.tens_zero_left, TP.tens_zero_right, TP.T.V.zero_add]
  · intro L w lam nu c1 c2 pairs hs hn hm
    classical
    rw [conv L w lam nu c1 c2 pairs hs hn, if_pos hm]
  · let ep : Fin 2 → ZMod 5 := ![1,0]
    let em : Fin 2 → ZMod 5 := ![0,1]
    refine ⟨fk,rep1,rep4,rep4,ten,id,ep,em,ten ep ep,ten em em,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,rfl,rfl,?_,?_,?_,?_,?_,?_,?_⟩
    · intro u v; funext j; fin_cases j <;> simp [ten,h1,h4]; all_goals ring
    · intro u v; funext j; fin_cases j <;> simp [ten,e1,e4]; all_goals ring
    · intro u v; funext j; fin_cases j <;> simp [ten,f1,f4]; all_goals ring
    · exact fun _ _ h => h
    · intro x; rfl
    · intro x; rfl
    · intro x; rfl
    · unfold sl2IsHighest; decide +kernel
    · unfold sl2IsLowest; decide +kernel
    · unfold sl2IsHighest; decide +kernel
    · unfold sl2IsLowest; decide +kernel
    · unfold sl2IsHighest; decide +kernel
    · unfold sl2IsLowest; decide +kernel
    · refine ⟨?_,?_,?_⟩
      · decide +kernel
      · decide +kernel
      · intro v hv
        have hs : ∀ x : ZMod 5, 0 = (1+1)*x → x = 0 := by decide +kernel
        have ht : ∀ x : ZMod 5, -2*x = (1+1)*x → x = 0 := by decide +kernel
        have a := hs (v 1) (congrFun hv 1)
        have b := hs (v 2) (congrFun hv 2)
        have c := ht (v 3) (congrFun hv 3)
        refine ⟨v 0, ?_⟩
        funext j
        fin_cases j <;> simp [ten,ep,a,b,c]
    · refine ⟨?_,?_,?_⟩
      · decide +kernel
      · decide +kernel
      · intro v hv
        have hs : ∀ x : ZMod 5, 0 = (-(1+1))*x → x = 0 := by decide +kernel
        have ht : ∀ x : ZMod 5, 2*x = (-(1+1))*x → x = 0 := by decide +kernel
        have a := ht (v 0) (congrFun hv 0)
        have b := hs (v 1) (congrFun hv 1)
        have c := hs (v 2) (congrFun hv 2)
        refine ⟨v 3, ?_⟩
        funext j
        fin_cases j <;> simp [ten,em,a,b,c]
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
