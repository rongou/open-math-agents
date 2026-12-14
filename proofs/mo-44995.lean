import OMAStatements.S_mo_44995
import Mathlib

open OMA.S_mo_44995

namespace OMA.P_mo_44995

variable {R : CRing}

theorem map_zero {M N : RMod R} (f : RModHom M N) : f.toFun M.zero = N.zero := by
  have he := f.map_add M.zero M.zero
  rw [M.zero_add] at he
  have hh := congrArg (N.add (N.neg (f.toFun M.zero))) he
  rw [N.add_left_neg, ← N.add_assoc, N.add_left_neg, N.zero_add] at hh
  exact hh.symm

theorem sum_map {M N : RMod R} (f : RModHom M N) (n : Nat) (a : Fin n → M.Carrier) :
    f.toFun (finSum M a) = finSum N (fun i => f.toFun (a i)) := by
  induction n with
  | zero => exact map_zero f
  | succ n ih => simp only [finSum, f.map_add, ih]

theorem sum_add (M : RMod R) (n : Nat) (a b : Fin n → M.Carrier) :
    finSum M (fun j => M.add (a j) (b j)) = M.add (finSum M a) (finSum M b) := by
  induction n with
  | zero => exact (M.zero_add _).symm
  | succ n ih =>
    simp only [finSum, ih]
    rw [M.add_assoc (a _) (b _) _, ← M.add_assoc (b _) (finSum M _) _, M.add_comm (b _) (finSum M _), M.add_assoc (finSum M _) (b _) _, ← M.add_assoc (a _) (finSum M _) _]

theorem sum_smul (M : RMod R) (r : R.Carrier) (n : Nat) (a : Fin n → M.Carrier) :
    finSum M (fun j => M.smul r (a j)) = M.smul r (finSum M a) :=
  (sum_map ⟨M.smul r, M.smul_add r, fun s x => by rw [← M.mul_smul, R.mul_comm, M.mul_smul]⟩ n a).symm

theorem sum_zeros (M : RMod R) (n : Nat) : finSum M (fun _ : Fin n => M.zero) = M.zero := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSum, ih, M.zero_add]

theorem sum_only (M : RMod R) (n : Nat) (a : Fin n → M.Carrier) (j : Fin n)
    (h : ∀ i, i ≠ j → a i = M.zero) : finSum M a = a j := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    refine Fin.cases ?_ (fun k => ?_) j h
    · intro hz
      change M.add (a 0) (finSum M (fun i => a i.succ)) = a 0
      have he : (fun i : Fin n => a i.succ) = fun _ => M.zero := by
        funext i
        exact hz _ (Fin.succ_ne_zero i)
      rw [he, sum_zeros, M.add_zero]
    · intro hz
      change M.add (a 0) (finSum M (fun i => a i.succ)) = a k.succ
      rw [hz 0 (Ne.symm (Fin.succ_ne_zero k)), M.zero_add]
      exact ih (fun i => a i.succ) k (fun i hi => hz _ (fun hh => hi (Fin.succ_injective _ hh)))

def kronL {A : RAlg R} (P : CapPairing R A) (h : P.H.Carrier) :
    RModHom A.toRMod (baseRMod R) := ⟨fun a => P.kron a h, fun a b => P.kron_add_left a b h, fun r a => P.kron_smul_left r a h⟩

def kronR {A : RAlg R} (P : CapPairing R A) (a : A.Carrier) :
    RModHom P.H (baseRMod R) := ⟨P.kron a, P.kron_add_right a, fun r h => P.kron_smul_right r a h⟩

def coL (D : FiberBundleDatum R) {n : Nat} (S : LerayHirschSection D n) :
    RModHom (finPowMod D.HB.toRMod n) D.HE.toRMod where
  toFun := cohomLHMap D S
  map_add := by
    intro a b
    simp only [cohomLHMap, finPowMod, D.pStar.map_add, D.HE.right_distrib, sum_add]
  map_smul := by
    intro r a
    simp only [cohomLHMap, finPowMod, D.pStar.map_smul, D.HE.smul_mul_assoc, sum_smul]

def hoL (D : FiberBundleDatum R) {n : Nat} (S : LerayHirschSection D n) :
    RModHom D.hE.H (finPowMod D.hB.H n) where
  toFun := homLHMap D S
  map_add := by
    intro a b
    funext j
    exact (congrArg D.pLower.toFun (D.hE.cap_add_right (S.c j) a b)).trans (D.pLower.map_add _ _)
  map_smul := by
    intro r a
    funext j
    exact (congrArg D.pLower.toFun (D.hE.cap_smul_right r (S.c j) a)).trans (D.pLower.map_smul _ _)

def invHom {M N : RMod R} (f : RModHom M N) (e : M.Carrier ≃ N.Carrier)
    (he : ∀ a, e a = f.toFun a) : RModHom N M where
  toFun := e.symm
  map_add := by
    intro a b
    apply e.injective
    rw [e.apply_symm_apply, he, f.map_add, ← he, ← he, e.apply_symm_apply, e.apply_symm_apply]
  map_smul := by
    intro r a
    apply e.injective
    rw [e.apply_symm_apply, he, f.map_smul, ← he, e.apply_symm_apply]

theorem adj (D : FiberBundleDatum R) {n : Nat} (S : LerayHirschSection D n)
    (b : Fin n → D.HB.Carrier) (e : D.hE.H.Carrier) :
    D.hE.kron (cohomLHMap D S b) e =
      finSum (baseRMod R) (fun j => D.hB.kron (b j) (homLHMap D S e j)) := by
  unfold cohomLHMap homLHMap
  rw [show D.hE.kron (finSum D.HE.toRMod _) e = finSum (baseRMod R) (fun j => D.hE.kron (D.HE.mul (D.pStar.toFun (b j)) (S.c j)) e) from sum_map (kronL D.hE e) n _]
  congr 1
  funext j
  rw [D.hE.kron_cap, D.kron_p]

def sumL {A : RAlg R} (P : CapPairing R A) {n : Nat} (h : Fin n → P.H.Carrier) :
    RModHom (finPowMod A.toRMod n) (baseRMod R) where
  toFun := fun a => finSum (baseRMod R) (fun j => P.kron (a j) (h j))
  map_add := by intro a b; exact (congrArg (finSum (baseRMod R)) (funext fun j => P.kron_add_left (a j) (b j) (h j))).trans (sum_add _ _ _ _)
  map_smul := by intro r a; exact (congrArg (finSum (baseRMod R)) (funext fun j => P.kron_smul_left r (a j) (h j))).trans (sum_smul _ _ _ _)

def sumR {A : RAlg R} (P : CapPairing R A) {n : Nat} (a : Fin n → A.Carrier) :
    RModHom (finPowMod P.H n) (baseRMod R) where
  toFun := fun h => finSum (baseRMod R) (fun j => P.kron (a j) (h j))
  map_add := by intro x y; exact (congrArg (finSum (baseRMod R)) (funext fun j => P.kron_add_right (a j) (x j) (y j))).trans (sum_add _ _ _ _)
  map_smul := by intro r h; exact (congrArg (finSum (baseRMod R)) (funext fun j => P.kron_smul_right r (a j) (h j))).trans (sum_smul _ _ _ _)

def compose {M N K : RMod R} (f : RModHom N K) (g : RModHom M N) : RModHom M K :=
  ⟨fun x => f.toFun (g.toFun x), fun a b => by rw [g.map_add, f.map_add], fun r a => by rw [g.map_smul, f.map_smul]⟩

theorem eq_hom {A : RAlg R} (P : CapPairing R A) (B : DualReflexive P) {n : Nat}
    (x y : Fin n → P.H.Carrier) (h : ∀ a : Fin n → A.Carrier, (sumL P x).toFun a = (sumL P y).toFun a) : x = y := by
  funext j
  apply B.kron_ext
  intro a
  let v : Fin n → A.Carrier := fun i => if i = j then a else A.zero
  have hs (z : Fin n → P.H.Carrier) : (sumL P z).toFun v = P.kron a (z j) := by
    change finSum (baseRMod R) _ = _
    rw [sum_only _ _ _ j (fun i hi => by exact (show P.kron (v i) (z i) = R.zero by rw [show v i = A.zero by simp [v, hi]]; exact map_zero (kronL P (z i))))]
    simp [v]
  simpa only [hs] using h v

theorem eq_coh {A : RAlg R} (P : CapPairing R A) (B : CohDualReflexive P) {n : Nat}
    (x y : Fin n → A.Carrier) (h : ∀ a : Fin n → P.H.Carrier, (sumR P x).toFun a = (sumR P y).toFun a) : x = y := by
  funext j
  apply B.kron_ext_left
  intro a
  let v : Fin n → P.H.Carrier := fun i => if i = j then a else P.H.zero
  have hs (z : Fin n → A.Carrier) : (sumR P z).toFun v = P.kron (z j) a := by
    change finSum (baseRMod R) _ = _
    rw [sum_only _ _ _ j (fun i hi => by exact (show P.kron (z i) (v i) = R.zero by rw [show v i = P.H.zero by simp [v, hi]]; exact map_zero (kronR P (z i))))]
    simp [v]
  simpa only [hs] using h v

theorem smul_zero (M : RMod R) (r : R.Carrier) : M.smul r M.zero = M.zero :=
  map_zero ⟨M.smul r, M.smul_add r, fun s x => by rw [← M.mul_smul, R.mul_comm, M.mul_smul]⟩

def singleHom (M : RMod R) {n : Nat} (j : Fin n) : RModHom M (finPowMod M n) where
  toFun := fun a i => if i = j then a else M.zero
  map_add := by intro a b; funext i; change (if i = j then _ else _) = M.add (if i = j then _ else _) (if i = j then _ else _); split <;> simp_all only [if_pos, if_neg, M.zero_add]
  map_smul := by intro r a; funext i; change (if i = j then _ else _) = M.smul r (if i = j then _ else _); split <;> simp_all only [if_pos, if_neg, smul_zero]

theorem sum_single (M : RMod R) {n : Nat} (x : Fin n → M.Carrier) :
    finSum (finPowMod M n) (fun j => (singleHom M j).toFun (x j)) = x := by
  funext i
  let ev : RModHom (finPowMod M n) M := ⟨fun f => f i, fun _ _ => rfl, fun _ _ => rfl⟩
  change ev.toFun (finSum (finPowMod M n) _) = _
  rw [sum_map, sum_only _ _ _ i (fun j hj => by change (if i = j then _ else _) = _; simp [Ne.symm hj])]
  change (if i = i then _ else _) = _
  simp

theorem part4 (D : FiberBundleDatum R) (n : Nat) (S : LerayHirschSection D n) :
      (DualReflexive D.hB → DualReflexive D.hE →
        (∃ eCoh : (Fin n → D.HB.Carrier) ≃ D.HE.Carrier, ∀ b, eCoh b = cohomLHMap D S b) →
        ∃ eHom : D.hE.H.Carrier ≃ (Fin n → D.hB.H.Carrier),
          ∀ e, eHom e = homLHMap D S e) ∧
      (CohDualReflexive D.hB → CohDualReflexive D.hE →
        (∃ eHom : D.hE.H.Carrier ≃ (Fin n → D.hB.H.Carrier), ∀ e, eHom e = homLHMap D S e) →
        ∃ eCoh : (Fin n → D.HB.Carrier) ≃ D.HE.Carrier,
          ∀ b, eCoh b = cohomLHMap D S b) := by
  classical
  constructor
  · rintro B E ⟨e, he⟩
    refine ⟨Equiv.ofBijective (homLHMap D S) ⟨?_, ?_⟩, fun _ => rfl⟩
    · intro x y h
      apply E.kron_ext
      intro a
      obtain ⟨b, rfl⟩ := e.surjective a
      rw [he, adj, adj, h]
    · intro y
      let l := compose (sumL D.hB y) (invHom (coL D S) e he)
      refine ⟨E.repr l, eq_hom D.hB B _ _ (fun b => ?_)⟩
      change finSum (baseRMod R) _ = (sumL D.hB y).toFun b
      rw [← adj, E.kron_repr]
      change (sumL D.hB y).toFun (e.symm (cohomLHMap D S b)) = _
      rw [← he, e.symm_apply_apply]
  · rintro B E ⟨e, he⟩
    refine ⟨Equiv.ofBijective (cohomLHMap D S) ⟨?_, ?_⟩, fun _ => rfl⟩
    · intro x y h
      apply eq_coh D.hB B x y
      intro a
      obtain ⟨b, rfl⟩ := e.surjective a
      rw [he]
      change finSum (baseRMod R) _ = finSum (baseRMod R) _
      rw [← adj, ← adj, h]
    · intro y
      let l := compose (kronR D.hE y) (invHom (hoL D S) e he)
      let t : Fin n → RModHom D.hB.H (baseRMod R) := fun j => compose l (singleHom D.hB.H j)
      refine ⟨fun j => B.reprCoh (t j), ?_⟩
      apply E.kron_ext_left
      intro h
      rw [adj]
      have hh := sum_map l n (fun j => (singleHom D.hB.H j).toFun (homLHMap D S h j))
      rw [sum_single] at hh
      change D.hE.kron y (e.symm (homLHMap D S h)) = _ at hh
      rw [← he, e.symm_apply_apply] at hh
      rw [hh]
      congr 1
      funext j
      rw [he]
      exact B.kron_reprCoh (t j) (homLHMap D S h j)

def hSection : LerayHirschSection hirzebruchDatum 2 where
  c := ![((1,0),(0,0)),((0,0),(1,0))]
  gamma := ![(1,0),(0,1)]
  dual_basis := by intro j k; fin_cases j <;> fin_cases k <;> decide
  cohom_expand := by
    rintro ⟨a,b⟩
    simp [finSum]
  hom_expand := by
    rintro ⟨a,b⟩
    simp [finSum]

def pairEquiv : (Fin 2 → Int × Int) ≃ (Int × Int) × (Int × Int) where
  toFun := fun x => (x 0, x 1)
  invFun := fun x => ![x.1,x.2]
  left_inv := by intro x; funext j; fin_cases j <;> rfl
  right_inv := by intro x; rfl

theorem positive :
    (∃ S : LerayHirschSection hirzebruchDatum 2,
        (∃ eCoh : (Fin 2 → hirzebruchDatum.HB.Carrier) ≃ hirzebruchDatum.HE.Carrier,
          ∀ b, eCoh b = cohomLHMap hirzebruchDatum S b) ∧
        (∃ eHom : hirzebruchDatum.hE.H.Carrier ≃ (Fin 2 → hirzebruchDatum.hB.H.Carrier),
          ∀ e, eHom e = homLHMap hirzebruchDatum S e)) := by
  refine ⟨hSection, ⟨pairEquiv, ?_⟩, ⟨pairEquiv.symm, ?_⟩⟩
  · intro b
    rcases h0 : b 0 with ⟨a,c⟩
    rcases h1 : b 1 with ⟨d,e⟩
    change (b 0, b 1) = _
    unfold cohomLHMap
    simp [finSum, hSection, h0, h1]
  · intro e
    funext j
    change (![(e.1),(e.2)] : Fin 2 → Int × Int) j = _
    fin_cases j <;> simp [homLHMap, hSection]

end OMA.P_mo_44995
open OMA.P_mo_44995

theorem OMA.solution : type_of% @OMA.S_mo_44995.main := by
  refine ⟨?_, ?_, ?_, (fun _ => part4), ⟨positive, ?_⟩, ?_⟩
  · intro R D n S b e j
    unfold homLHMap
    rw [← D.hE.cap_mul, ← D.pStar_central, D.hE.cap_mul, D.proj_formula]
  · intro R D n S f j
    unfold homLHMap
    rw [← D.fiber_cap, D.pLower_iLower, ← D.hF.kron_cap, D.HF.one_mul]
  · intro R D n S b e
    exact adj D S b e
  · rintro ⟨phi, aug, inv, hleft, hright⟩
    let c : hirzAlg.Carrier := ((0,0),(1,0))
    have hc := aug c rfl
    let v := phi.toFun c
    change v.1.1 = 0 at hc
    let w : prodS2S2Alg.Carrier := ((0,0),(0,v.1.2 * v.2.1))
    have hv : prodS2S2Alg.mul v v = prodS2S2Alg.smul 2 w := by
      rcases hv : v with ⟨⟨a,b⟩,d,e⟩
      rw [hv] at hc
      change a = 0 at hc
      subst a
      apply Prod.ext <;> apply Prod.ext <;> simp [w, hv] <;> ring
    have hi := inv.map_mul v v
    rw [hv, inv.map_smul] at hi
    change hirzAlg.smul 2 (inv.toFun w) = hirzAlg.mul (inv.toFun (phi.toFun c)) (inv.toFun (phi.toFun c)) at hi
    rw [hleft] at hi
    have hx := congrArg (fun x : hirzAlg.Carrier => x.2.2) hi
    change 2 * (inv.toFun w).2.2 = 1 at hx
    omega
  · constructor
    · intro S
      have h := congrArg Prod.snd (S.cohom_expand (0,1))
      change (1 : Int) = _ at h
      simp [finSum] at h
    · rintro ⟨f, hs⟩
      let A := f.toFun (1,0)
      let B := f.toFun (0,1)
      have formula (x : Int × Int) (j : Fin 2) : f.toFun x j =
          (x.1 * (A j).1 + x.2 * (B j).1, x.1 * (A j).2 + x.2 * (B j).2) := by
        have hx : x = hopfDatum.hE.H.add (hopfDatum.hE.H.smul x.1 (1,0)) (hopfDatum.hE.H.smul x.2 (0,1)) := by
          rcases x with ⟨a,b⟩
          change (a,b) = (a * 1 + b * 0, a * 0 + b * 1)
          simp
        conv_lhs => rw [hx, f.map_add, f.map_smul, f.map_smul]
      let g : (ZMod 2 × ZMod 2) → (Fin 2 → ZMod 2 × ZMod 2) := fun x j =>
        (x.1 * ((A j).1 : ZMod 2) + x.2 * ((B j).1 : ZMod 2),
         x.1 * ((A j).2 : ZMod 2) + x.2 * ((B j).2 : ZMod 2))
      have hg : Function.Surjective g := by
        intro y
        obtain ⟨x,hx⟩ := hs (fun j => (ZMod.cast (y j).1, ZMod.cast (y j).2))
        refine ⟨(x.1,x.2), ?_⟩
        funext j
        have h := congrFun hx j
        rw [formula] at h
        have h1 := congrArg (fun x : Int × Int => (x.1 : ZMod 2)) h
        have h2 := congrArg (fun x : Int × Int => (x.2 : ZMod 2)) h
        exact Prod.ext (by simpa [g, Int.cast_add, Int.cast_mul, ZMod.intCast_zmod_cast] using h1)
          (by simpa [g, Int.cast_add, Int.cast_mul, ZMod.intCast_zmod_cast] using h2)
      have hh := Fintype.card_le_of_surjective g hg
      simp at hh
