import OMAStatements.S_mo_484404

open OMA.S_mo_484404

namespace OMA.P_mo_484404

/-! ### Part 1: Ringed spaces and locally free modules -/

lemma cring_add_zero (R : CRing) (a : R.carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

lemma cring_mul_one (R : CRing) (a : R.carrier) : R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]

lemma cring_mul_zero (R : CRing) (a : R.carrier) : R.mul a R.zero = R.zero := by
  have hEq : R.add (R.mul a R.zero) (R.mul a R.zero) = R.mul a R.zero := by
    rw [← R.left_distrib, R.zero_add]
  have hAdd := congrArg (R.add (R.neg (R.mul a R.zero))) hEq
  rw [← R.add_assoc, R.add_left_neg, R.zero_add] at hAdd
  exact hAdd

lemma cring_zero_mul (R : CRing) (a : R.carrier) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, cring_mul_zero]

lemma cring_add_left_cancel (R : CRing) (a b c : R.carrier)
    (h : R.add a b = R.add a c) : b = c := by
  have hAdd := congrArg (R.add (R.neg a)) h
  rw [← R.add_assoc, ← R.add_assoc, R.add_left_neg, R.zero_add, R.zero_add] at hAdd
  exact hAdd

lemma cring_sumFin_ext (R : CRing) {n : Nat} {g1 g2 : Fin n → R.carrier}
    (h : ∀ i, g1 i = g2 i) : ringSumFin R n g1 = ringSumFin R n g2 := by
  have hf : g1 = g2 := funext h
  subst hf
  rfl

lemma cring_sumFin_single_aux (R : CRing) (n i : Nat) (g : Fin n → R.carrier)
    (hg : ∀ k : Fin n, k.val ≠ i → g k = R.zero) :
    (∀ hlt : i < n, ringSumFin R n g = g ⟨i, hlt⟩) ∧ (n ≤ i → ringSumFin R n g = R.zero) := by
  induction n with
  | zero =>
    exact ⟨fun hlt => absurd hlt (Nat.not_lt_zero i), fun _ => rfl⟩
  | succ m ih =>
    let g' : Fin m → R.carrier := fun k => g ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩
    have hg' : ∀ k : Fin m, k.val ≠ i → g' k = R.zero :=
      fun k hk => hg ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ hk
    have ihm := ih g' hg'
    constructor
    · intro hlt
      by_cases hm : i < m
      · have hlast : g ⟨m, Nat.lt_succ_self m⟩ = R.zero := hg ⟨m, Nat.lt_succ_self m⟩ (Nat.ne_of_gt hm)
        change R.add (ringSumFin R m g') (g ⟨m, Nat.lt_succ_self m⟩) = g ⟨i, hlt⟩
        rw [ihm.1 hm, hlast, cring_add_zero]
      · have him : i = m := Nat.le_antisymm (Nat.le_of_lt_succ hlt) (Nat.not_lt.mp hm)
        subst him
        change R.add (ringSumFin R i g') (g ⟨i, Nat.lt_succ_self i⟩) = g ⟨i, hlt⟩
        rw [ihm.2 (Nat.le_refl i), R.zero_add]
    · intro hle
      have hm : m < i := Nat.lt_of_succ_le hle
      have hlast : g ⟨m, Nat.lt_succ_self m⟩ = R.zero := hg ⟨m, Nat.lt_succ_self m⟩ (Nat.ne_of_lt hm)
      change R.add (ringSumFin R m g') (g ⟨m, Nat.lt_succ_self m⟩) = R.zero
      rw [ihm.2 (Nat.le_of_lt hm), hlast, R.zero_add]

lemma cring_sumFin_single (R : CRing) (n i : Nat) (hlt : i < n) (g : Fin n → R.carrier)
    (hg : ∀ k : Fin n, k.val ≠ i → g k = R.zero) :
    ringSumFin R n g = g ⟨i, hlt⟩ :=
  (cring_sumFin_single_aux R n i g hg).1 hlt

def basisSec (X : RingedSpace) (U : X.OpenSet) (r : Nat) (i : Fin r) : (freeOMod X r).sec U :=
  fun k => if k.val = i.val then (X.O U).one else (X.O U).zero

lemma res_basisSec (X : RingedSpace) {U V : X.OpenSet} (h : X.le U V) (r : Nat) (i : Fin r) :
    (freeOMod X r).res h (basisSec X V r i) = basisSec X U r i := by
  funext k
  change (X.res h).toFun (if k.val = i.val then (X.O V).one else (X.O V).zero) =
    if k.val = i.val then (X.O U).one else (X.O U).zero
  by_cases hk : k.val = i.val
  · simp [hk, (X.res h).map_one]
  · simp [hk, (X.res h).map_zero]

def modSumFree (X : RingedSpace) (U : X.OpenSet) (r : Nat) :
    ∀ n, (Fin n → (freeOMod X r).sec U) → (freeOMod X r).sec U
  | 0, _ => (freeOMod X r).zero U
  | n + 1, g =>
    (freeOMod X r).add U
      (modSumFree X U r n (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (g ⟨n, Nat.lt_succ_self n⟩)

lemma modSumFree_eval (X : RingedSpace) (U : X.OpenSet) (r : Nat) :
    ∀ n (g : Fin n → (freeOMod X r).sec U) (j : Fin r),
      modSumFree X U r n g j = ringSumFin (X.O U) n (fun i => g i j)
  | 0, _, _ => rfl
  | n + 1, g, j => by
    change (X.O U).add (modSumFree X U r n (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) j)
      (g ⟨n, Nat.lt_succ_self n⟩ j) = _
    rw [modSumFree_eval X U r n]
    rfl

lemma freeHom_map_zero {X : RingedSpace} {U0 U : X.OpenSet} {r s : Nat}
    (φ : LocalOModHom U0 (freeOMod X r) (freeOMod X s)) (hU : X.le U U0) :
    φ.app U hU ((freeOMod X r).zero U) = (freeOMod X s).zero U := by
  have hzz : (freeOMod X r).add U ((freeOMod X r).zero U) ((freeOMod X r).zero U) =
      (freeOMod X r).zero U := by
    funext i
    exact (X.O U).zero_add (X.O U).zero
  have h1 : (freeOMod X s).add U (φ.app U hU ((freeOMod X r).zero U))
      (φ.app U hU ((freeOMod X r).zero U)) =
      (freeOMod X s).add U (φ.app U hU ((freeOMod X r).zero U)) ((freeOMod X s).zero U) := by
    rw [← φ.map_add, hzz]
    funext j
    exact (cring_add_zero (X.O U) _).symm
  funext j
  exact cring_add_left_cancel (X.O U) _ _ _ (congrFun h1 j)

lemma freeHom_map_sum {X : RingedSpace} {U0 U : X.OpenSet} {r s : Nat}
    (φ : LocalOModHom U0 (freeOMod X r) (freeOMod X s)) (hU : X.le U U0) :
    ∀ n (g : Fin n → (freeOMod X r).sec U),
      φ.app U hU (modSumFree X U r n g) = modSumFree X U s n (fun i => φ.app U hU (g i))
  | 0, _ => freeHom_map_zero φ hU
  | n + 1, g => by
    change φ.app U hU ((freeOMod X r).add U _ _) = _
    rw [φ.map_add, freeHom_map_sum φ hU n]
    rfl

lemma freeSec_decomp (X : RingedSpace) (U : X.OpenSet) (r : Nat) (a : (freeOMod X r).sec U) :
    a = modSumFree X U r r (fun i => (freeOMod X r).smul U (a i) (basisSec X U r i)) := by
  funext k
  rw [modSumFree_eval]
  dsimp only [freeOMod, basisSec]
  have hs := cring_sumFin_single (X.O U) r k.val k.isLt
    (fun i => (X.O U).mul (a i) (if k.val = i.val then (X.O U).one else (X.O U).zero))
    (fun i hi => by
      have hne : k.val ≠ i.val := fun h => hi h.symm
      simp [hne, cring_mul_zero])
  rw [hs]
  simp [cring_mul_one]

lemma freeHom_eq_matrixToFreeHom {X : RingedSpace} {U0 : X.OpenSet} {r s : Nat}
    (φ : LocalOModHom U0 (freeOMod X r) (freeOMod X s)) :
    LocalOModHomEq φ (matrixToFreeHom U0 r s (freeHomToMatrix φ)) := by
  intro U hU a
  funext j
  have hlhs : φ.app U hU a j =
      φ.app U hU (modSumFree X U r r (fun i => (freeOMod X r).smul U (a i) (basisSec X U r i))) j := by
    rw [← freeSec_decomp X U r a]
  rw [hlhs, freeHom_map_sum, modSumFree_eval]
  change ringSumFin (X.O U) r (fun i =>
    φ.app U hU ((freeOMod X r).smul U (a i) (basisSec X U r i)) j) =
    ringSumFin (X.O U) r (fun i => (X.O U).mul ((X.res hU).toFun (freeHomToMatrix φ j i)) (a i))
  apply cring_sumFin_ext
  intro i
  rw [φ.map_smul, ← res_basisSec X hU r i, ← φ.natural hU (X.le_refl U0)]
  change (X.O U).mul (a i) ((X.res hU).toFun (freeHomToMatrix φ j i)) =
    (X.O U).mul ((X.res hU).toFun (freeHomToMatrix φ j i)) (a i)
  exact (X.O U).mul_comm _ _

lemma freeHomToMatrix_matrixToFreeHom {X : RingedSpace} {U0 : X.OpenSet} {r s : Nat}
    (mat : Fin s → Fin r → (X.O U0).carrier) (j : Fin s) (i : Fin r) :
    freeHomToMatrix (matrixToFreeHom U0 r s mat) j i = mat j i := by
  change ringSumFin (X.O U0) r (fun k =>
    (X.O U0).mul ((X.res (X.le_refl U0)).toFun (mat j k))
      (if k.val = i.val then (X.O U0).one else (X.O U0).zero)) = mat j i
  have hs := cring_sumFin_single (X.O U0) r i.val i.isLt
    (fun k => (X.O U0).mul ((X.res (X.le_refl U0)).toFun (mat j k))
      (if k.val = i.val then (X.O U0).one else (X.O U0).zero))
    (fun k hk => by simp [hk, cring_mul_zero])
  rw [hs]
  simp [X.res_id, cring_mul_one]

lemma pushforward_iso_free {X Y : RingedSpace} (f : RingedSpaceMor X Y)
    (hIso : PushforwardStructIso f) (V0 : Y.OpenSet) (r : Nat) (E : OModule X)
    (hE : Nonempty (LocalOModIso (f.preimage V0) E (freeOMod X r))) :
    Nonempty (LocalOModIso V0 (pushforwardMod f E) (freeOMod Y r)) := by
  rcases hE with ⟨iso⟩
  refine ⟨{
    toHom := {
      app := fun V hV a i => (hIso.inv V).toFun (iso.toHom.app (f.preimage V) (f.preimage_mono hV) a i)
      map_add := fun V hV a b => by
        funext i
        have hma := iso.toHom.map_add (f.preimage V) (f.preimage_mono hV) a b
        change (hIso.inv V).toFun (iso.toHom.app (f.preimage V) (f.preimage_mono hV) (E.add (f.preimage V) a b) i) = _
        rw [hma]
        exact (hIso.inv V).map_add _ _
      map_smul := fun V hV c a => by
        funext i
        have hms := iso.toHom.map_smul (f.preimage V) (f.preimage_mono hV) ((f.pullback V).toFun c) a
        change (hIso.inv V).toFun (iso.toHom.app (f.preimage V) (f.preimage_mono hV)
          (E.smul (f.preimage V) ((f.pullback V).toFun c) a) i) = _
        rw [hms]
        change (hIso.inv V).toFun ((X.O (f.preimage V)).mul ((f.pullback V).toFun c) _) = _
        rw [(hIso.inv V).map_mul, hIso.left_inv]
        rfl
      natural := fun {U V} hUV hV a => by
        funext i
        have hnat := iso.toHom.natural (f.preimage_mono hUV) (f.preimage_mono hV) a
        change (Y.res hUV).toFun ((hIso.inv V).toFun (iso.toHom.app (f.preimage V) (f.preimage_mono hV) a i)) =
          (hIso.inv U).toFun (iso.toHom.app (f.preimage U) (f.preimage_mono (Y.le_trans hUV hV))
            (E.res (f.preimage_mono hUV) a) i)
        rw [← congrFun hnat i]
        change (Y.res hUV).toFun ((hIso.inv V).toFun _) =
          (hIso.inv U).toFun ((X.res (f.preimage_mono hUV)).toFun _)
        let t := iso.toHom.app (f.preimage V) (f.preimage_mono hV) a i
        have hrt : (f.pullback V).toFun ((hIso.inv V).toFun t) = t := hIso.right_inv V t
        calc (Y.res hUV).toFun ((hIso.inv V).toFun t)
            = (hIso.inv U).toFun ((f.pullback U).toFun ((Y.res hUV).toFun ((hIso.inv V).toFun t))) :=
              (hIso.left_inv U _).symm
          _ = (hIso.inv U).toFun ((X.res (f.preimage_mono hUV)).toFun ((f.pullback V).toFun ((hIso.inv V).toFun t))) := by
              rw [f.pullback_nat hUV]
          _ = (hIso.inv U).toFun ((X.res (f.preimage_mono hUV)).toFun t) := by
              rw [hrt]
    }
    invHom := {
      app := fun V hV b =>
        iso.invHom.app (f.preimage V) (f.preimage_mono hV) (fun i => (f.pullback V).toFun (b i))
      map_add := fun V hV b1 b2 => by
        dsimp only [freeOMod, pushforwardMod]
        have hf : (fun i => (f.pullback V).toFun ((Y.O V).add (b1 i) (b2 i))) =
            (freeOMod X r).add (f.preimage V) (fun i => (f.pullback V).toFun (b1 i))
              (fun i => (f.pullback V).toFun (b2 i)) := by
          funext i; exact (f.pullback V).map_add (b1 i) (b2 i)
        rw [hf]
        exact iso.invHom.map_add (f.preimage V) (f.preimage_mono hV) _ _
      map_smul := fun V hV c b => by
        dsimp only [freeOMod, pushforwardMod]
        have hf : (fun i => (f.pullback V).toFun ((Y.O V).mul c (b i))) =
            (freeOMod X r).smul (f.preimage V) ((f.pullback V).toFun c)
              (fun i => (f.pullback V).toFun (b i)) := by
          funext i; exact (f.pullback V).map_mul c (b i)
        rw [hf]
        exact iso.invHom.map_smul (f.preimage V) (f.preimage_mono hV) _ _
      natural := fun {U V} hUV hV b => by
        have hnat := iso.invHom.natural (f.preimage_mono hUV) (f.preimage_mono hV)
          (fun i => (f.pullback V).toFun (b i))
        have hpb : (freeOMod X r).res (f.preimage_mono hUV) (fun i => (f.pullback V).toFun (b i)) =
            (fun i => (f.pullback U).toFun ((Y.res hUV).toFun (b i))) := by
          funext i; exact f.pullback_nat hUV (b i)
        change E.res (f.preimage_mono hUV) _ = _
        rw [hnat, hpb]
        rfl
    }
    left_inv := fun V hV a => by
      change iso.invHom.app (f.preimage V) (f.preimage_mono hV)
        (fun i => (f.pullback V).toFun ((hIso.inv V).toFun
          (iso.toHom.app (f.preimage V) (f.preimage_mono hV) a i))) = a
      have hf : (fun i => (f.pullback V).toFun ((hIso.inv V).toFun
          (iso.toHom.app (f.preimage V) (f.preimage_mono hV) a i))) =
          iso.toHom.app (f.preimage V) (f.preimage_mono hV) a := by
        funext i; exact hIso.right_inv V _
      rw [hf]
      exact iso.left_inv (f.preimage V) (f.preimage_mono hV) a
    right_inv := fun V hV b => by
      dsimp only [freeOMod]
      funext i
      have hri := iso.right_inv (f.preimage V) (f.preimage_mono hV) (fun k => (f.pullback V).toFun (b k))
      change (hIso.inv V).toFun (iso.toHom.app (f.preimage V) (f.preimage_mono hV)
        (iso.invHom.app (f.preimage V) (f.preimage_mono hV)
          (fun k => (f.pullback V).toFun (b k))) i) = b i
      rw [hri]
      exact hIso.left_inv V (b i)
  }⟩

lemma pullbackFreeHom_inj {X Y : RingedSpace} (f : RingedSpaceMor X Y)
    (hIso : PushforwardStructIso f) (V0 : Y.OpenSet) (r s : Nat)
    (φ ψ : LocalOModHom V0 (freeOMod Y r) (freeOMod Y s))
    (hEq : LocalOModHomEq (pullbackFreeHom f V0 r s φ) (pullbackFreeHom f V0 r s ψ)) :
    LocalOModHomEq φ ψ := by
  have hmat : ∀ j i, freeHomToMatrix φ j i = freeHomToMatrix ψ j i := by
    intro j i
    have hb := congrFun (hEq (f.preimage V0) (X.le_refl (f.preimage V0))
      (basisSec X (f.preimage V0) r i)) j
    change freeHomToMatrix (pullbackFreeHom f V0 r s φ) j i =
      freeHomToMatrix (pullbackFreeHom f V0 r s ψ) j i at hb
    unfold pullbackFreeHom at hb
    rw [freeHomToMatrix_matrixToFreeHom, freeHomToMatrix_matrixToFreeHom] at hb
    have hb' := congrArg (hIso.inv V0).toFun hb
    rw [hIso.left_inv, hIso.left_inv] at hb'
    exact hb'
  intro V hV a
  rw [freeHom_eq_matrixToFreeHom φ V hV a, freeHom_eq_matrixToFreeHom ψ V hV a]
  have hmf : freeHomToMatrix φ = freeHomToMatrix ψ := by
    funext j i; exact hmat j i
  rw [hmf]

lemma pullbackFreeHom_surj {X Y : RingedSpace} (f : RingedSpaceMor X Y)
    (hIso : PushforwardStructIso f) (V0 : Y.OpenSet) (r s : Nat)
    (ψ : LocalOModHom (f.preimage V0) (freeOMod X r) (freeOMod X s)) :
    ∃ (φ : LocalOModHom V0 (freeOMod Y r) (freeOMod Y s)),
      LocalOModHomEq (pullbackFreeHom f V0 r s φ) ψ := by
  let mat : Fin s → Fin r → (Y.O V0).carrier :=
    fun j i => (hIso.inv V0).toFun (freeHomToMatrix ψ j i)
  refine ⟨matrixToFreeHom V0 r s mat, ?_⟩
  intro U hU a
  rw [freeHom_eq_matrixToFreeHom ψ U hU a]
  unfold pullbackFreeHom
  have hmat : (fun j i => (f.pullback V0).toFun (freeHomToMatrix (matrixToFreeHom V0 r s mat) j i)) =
      freeHomToMatrix ψ := by
    funext j i
    rw [freeHomToMatrix_matrixToFreeHom]
    exact hIso.right_inv V0 _
  rw [hmat]

/-! ### Part 2: Concrete algebraic Hartogs theorem and Laurent3 ring axioms -/

lemma xor_assoc_b (a b c : Bool) : xor (xor a b) c = xor a (xor b c) := by
  cases a <;> cases b <;> cases c <;> rfl

lemma xor_comm_b (a b : Bool) : xor a b = xor b a := by
  cases a <;> cases b <;> rfl

lemma xor_false_b (a : Bool) : xor a false = a := by
  cases a <;> rfl

lemma false_xor_b (a : Bool) : xor false a = a := by
  cases a <;> rfl

lemma xor_self_b (a : Bool) : xor a a = false := by
  cases a <;> rfl

lemma and_xor_distrib_l (a b c : Bool) : (a && xor b c) = xor (a && b) (a && c) := by
  cases a <;> cases b <;> cases c <;> rfl

lemma and_xor_distrib_r (a b c : Bool) : (xor a b && c) = xor (a && c) (b && c) := by
  cases a <;> cases b <;> cases c <;> rfl

lemma xorSumNat_congr (N : Nat) {f g : Nat → Bool} (h : ∀ r, r < N → f r = g r) :
    xorSumNat N f = xorSumNat N g := by
  induction N with
  | zero => rfl
  | succ n ih =>
    change xor (xorSumNat n f) (f n) = xor (xorSumNat n g) (g n)
    rw [ih (fun r hr => h r (Nat.lt_succ_of_lt hr)), h n (Nat.lt_succ_self n)]

lemma xorSumNat_zero (N : Nat) (f : Nat → Bool) (h : ∀ r, r < N → f r = false) :
    xorSumNat N f = false := by
  induction N with
  | zero => rfl
  | succ n ih =>
    change xor (xorSumNat n f) (f n) = false
    rw [ih (fun r hr => h r (Nat.lt_succ_of_lt hr)), h n (Nat.lt_succ_self n)]
    rfl

lemma xorSumNat_exists_true (N : Nat) (f : Nat → Bool) (h : xorSumNat N f = true) :
    ∃ r, r < N ∧ f r = true := by
  induction N with
  | zero => contradiction
  | succ n ih =>
    change xor (xorSumNat n f) (f n) = true at h
    cases hfn : f n with
    | true => exact ⟨n, Nat.lt_succ_self n, hfn⟩
    | false =>
      rw [hfn, xor_false_b] at h
      rcases ih h with ⟨r, hr, hfr⟩
      exact ⟨r, Nat.lt_succ_of_lt hr, hfr⟩

lemma xorSumNat_xor (N : Nat) (f g : Nat → Bool) :
    xorSumNat N (fun r => xor (f r) (g r)) = xor (xorSumNat N f) (xorSumNat N g) := by
  induction N with
  | zero => rfl
  | succ n ih =>
    change xor (xorSumNat n (fun r => xor (f r) (g r))) (xor (f n) (g n)) =
      xor (xor (xorSumNat n f) (f n)) (xor (xorSumNat n g) (g n))
    rw [ih]
    cases xorSumNat n f <;> cases xorSumNat n g <;> cases f n <;> cases g n <;> rfl

lemma xorSumNat_and_left (N : Nat) (c : Bool) (f : Nat → Bool) :
    xorSumNat N (fun r => c && f r) = (c && xorSumNat N f) := by
  induction N with
  | zero => cases c <;> rfl
  | succ n ih =>
    change xor (xorSumNat n (fun r => c && f r)) (c && f n) = _
    rw [ih, ← and_xor_distrib_l]
    rfl

lemma xorSumNat_and_right (N : Nat) (f : Nat → Bool) (c : Bool) :
    xorSumNat N (fun r => f r && c) = (xorSumNat N f && c) := by
  induction N with
  | zero => cases c <;> rfl
  | succ n ih =>
    change xor (xorSumNat n (fun r => f r && c)) (f n && c) = _
    rw [ih, ← and_xor_distrib_r]
    rfl

lemma xorSumNat_comm (N M : Nat) (h : Nat → Nat → Bool) :
    xorSumNat N (fun r => xorSumNat M (fun s => h r s)) =
      xorSumNat M (fun s => xorSumNat N (fun r => h r s)) := by
  induction N with
  | zero => exact (xorSumNat_zero M _ (fun _ _ => rfl)).symm
  | succ n ih =>
    change xor (xorSumNat n (fun r => xorSumNat M (fun s => h r s))) (xorSumNat M (fun s => h n s)) = _
    rw [ih, ← xorSumNat_xor]
    rfl

lemma xorSumNat_flip (M k : Nat) (hk : k < M) (g : Nat → Bool) :
    xorSumNat M g = xor (g k) (xorSumNat M (fun s => if s = k then false else g s)) := by
  induction M with
  | zero => exact absurd hk (Nat.not_lt_zero k)
  | succ m ih =>
    by_cases hkm : k = m
    · subst hkm
      have hc : xorSumNat k (fun s => if s = k then false else g s) = xorSumNat k g := by
        apply xorSumNat_congr
        intro s hs
        have hne : s ≠ k := Nat.ne_of_lt hs
        simp [hne]
      dsimp only [xorSumNat]
      rw [if_pos rfl, hc, xor_false_b, xor_comm_b]
    · have hk' : k < m := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hkm
      have hne : m ≠ k := Ne.symm hkm
      dsimp only [xorSumNat]
      rw [ih hk', if_neg hne, xor_assoc_b]

lemma xorSumNat_bij (N M : Nat) (f g : Nat → Bool) (φ ψ : Nat → Nat)
    (h1 : ∀ r, r < N → f r = true → φ r < M ∧ ψ (φ r) = r ∧ g (φ r) = true)
    (h2 : ∀ s, s < M → g s = true → ψ s < N ∧ φ (ψ s) = s ∧ f (ψ s) = true) :
    xorSumNat N f = xorSumNat M g := by
  induction N generalizing g with
  | zero =>
    have hg0 : ∀ s, s < M → g s = false := by
      intro s hs
      cases hgs : g s with
      | false => rfl
      | true => exact absurd (h2 s hs hgs).1 (Nat.not_lt_zero _)
    rw [xorSumNat_zero M g hg0]
    rfl
  | succ n ih =>
    cases hfn : f n with
    | false =>
      dsimp only [xorSumNat]
      rw [hfn, xor_false_b]
      apply ih g
      · intro r hr hfr
        exact h1 r (Nat.lt_succ_of_lt hr) hfr
      · intro s hs hgs
        rcases h2 s hs hgs with ⟨hlt, hphi, hfp⟩
        have hne : ψ s ≠ n := by
          intro heq
          rw [heq, hfn] at hfp
          contradiction
        exact ⟨Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hlt) hne, hphi, hfp⟩
    | true =>
      rcases h1 n (Nat.lt_succ_self n) hfn with ⟨hkM, hpsi, hgk⟩
      let g' : Nat → Bool := fun s => if s = φ n then false else g s
      have hih : xorSumNat n f = xorSumNat M g' := by
        apply ih g'
        · intro r hr hfr
          rcases h1 r (Nat.lt_succ_of_lt hr) hfr with ⟨hrM, hpr, hgr⟩
          have hne : φ r ≠ φ n := by
            intro heq
            have heq2 : r = n := by rw [← hpr, heq, hpsi]
            omega
          exact ⟨hrM, hpr, by simp [g', hne, hgr]⟩
        · intro s hs hgs'
          have hne : s ≠ φ n := by
            intro heq
            simp [g', heq] at hgs'
          have hgs : g s = true := by
            simp [g', hne] at hgs'
            exact hgs'
          rcases h2 s hs hgs with ⟨hlt, hphi, hfp⟩
          have hne2 : ψ s ≠ n := by
            intro heq
            apply hne
            rw [← hphi, heq]
          exact ⟨Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hlt) hne2, hphi, hfp⟩
      dsimp only [xorSumNat]
      rw [hfn, xorSumNat_flip M (φ n) hkM g, hgk, hih, xor_comm_b]

def shiftInt (B : Nat) (r : Nat) : Int := Int.ofNat r - Int.ofNat B
def unShiftInt (B : Nat) (t : Int) : Nat := (t + Int.ofNat B).toNat

lemma shiftInt_lt (B : Nat) (t : Int) (ht : t.natAbs ≤ B) :
    unShiftInt B t < 2 * B + 1 ∧ shiftInt B (unShiftInt B t) = t := by
  unfold unShiftInt shiftInt
  have hB : Int.ofNat B = (B : Int) := rfl
  rw [hB]
  have hcoe : ∀ k : Nat, Int.ofNat k = (k : Int) := fun _ => rfl
  rw [hcoe]
  omega

lemma unShiftInt_shiftInt (B r : Nat) (hr : r < 2 * B + 1) :
    (shiftInt B r).natAbs ≤ B ∧ unShiftInt B (shiftInt B r) = r := by
  unfold unShiftInt shiftInt
  have hcoe : ∀ k : Nat, Int.ofNat k = (k : Int) := fun _ => rfl
  rw [hcoe, hcoe]
  omega

lemma xorSumInt_bij (B1 B2 : Nat) (u v : Int → Bool) (σ τ : Int → Int)
    (h1 : ∀ t, t.natAbs ≤ B1 → u t = true → (σ t).natAbs ≤ B2 ∧ τ (σ t) = t ∧ v (σ t) = true)
    (h2 : ∀ s, s.natAbs ≤ B2 → v s = true → (τ s).natAbs ≤ B1 ∧ σ (τ s) = s ∧ u (τ s) = true) :
    xorSumInt B1 u = xorSumInt B2 v := by
  unfold xorSumInt
  apply xorSumNat_bij (2 * B1 + 1) (2 * B2 + 1)
    (fun r => u (shiftInt B1 r)) (fun s => v (shiftInt B2 s))
    (fun r => unShiftInt B2 (σ (shiftInt B1 r))) (fun s => unShiftInt B1 (τ (shiftInt B2 s)))
  · intro r hr hur
    have hB1 := (unShiftInt_shiftInt B1 r hr).1
    rcases h1 (shiftInt B1 r) hB1 hur with ⟨hB2, htau, hv⟩
    rcases shiftInt_lt B2 (σ (shiftInt B1 r)) hB2 with ⟨hlt, hsh⟩
    refine ⟨hlt, ?_, ?_⟩
    · rw [hsh, htau]
      exact (unShiftInt_shiftInt B1 r hr).2
    · rw [hsh]
      exact hv
  · intro s hs hvs
    have hB2 := (unShiftInt_shiftInt B2 s hs).1
    rcases h2 (shiftInt B2 s) hB2 hvs with ⟨hB1, hsig, hu⟩
    rcases shiftInt_lt B1 (τ (shiftInt B2 s)) hB1 with ⟨hlt, hsh⟩
    refine ⟨hlt, ?_, ?_⟩
    · rw [hsh, hsig]
      exact (unShiftInt_shiftInt B2 s hs).2
    · rw [hsh]
      exact hu

lemma xorSumInt_congr (B : Nat) {u v : Int → Bool} (h : ∀ t, t.natAbs ≤ B → u t = v t) :
    xorSumInt B u = xorSumInt B v := by
  unfold xorSumInt
  apply xorSumNat_congr
  intro r hr
  exact h _ (unShiftInt_shiftInt B r hr).1

lemma xorSumInt_widen (B1 B2 : Nat) (u : Int → Bool)
    (h1 : ∀ t, u t = true → t.natAbs ≤ B1)
    (h2 : B1 ≤ B2) :
    xorSumInt B1 u = xorSumInt B2 u := by
  apply xorSumInt_bij B1 B2 u u id id
  · intro t ht hut
    exact ⟨Nat.le_trans ht h2, rfl, hut⟩
  · intro s _ hus
    exact ⟨h1 s hus, rfl, hus⟩

lemma xorSumInt_involution (B : Nat) (i : Int) (u v : Int → Bool)
    (hu : ∀ a, u a = true → a.natAbs ≤ B ∧ (i - a).natAbs ≤ B)
    (hv : ∀ a, v a = true → a.natAbs ≤ B ∧ (i - a).natAbs ≤ B)
    (huv : ∀ a, u a = v (i - a)) :
    xorSumInt B u = xorSumInt B v := by
  apply xorSumInt_bij B B u v (fun a => i - a) (fun a => i - a)
  · intro t _ hut
    refine ⟨(hu t hut).2, ?_, ?_⟩
    · omega
    · rw [← huv t]; exact hut
  · intro s _ hvs
    refine ⟨(hv s hvs).2, ?_, ?_⟩
    · omega
    · rw [huv (i - s)]
      have heq : i - (i - s) = s := by omega
      rw [heq]; exact hvs

lemma xorSumInt_shift (B1 B2 : Nat) (p : Int) (u v : Int → Bool)
    (hu : ∀ x, u x = true → x.natAbs ≤ B1 ∧ (x - p).natAbs ≤ B2)
    (hv : ∀ y, v y = true → y.natAbs ≤ B2 ∧ (y + p).natAbs ≤ B1)
    (huv : ∀ y, v y = u (y + p)) :
    xorSumInt B1 u = xorSumInt B2 v := by
  apply xorSumInt_bij B1 B2 u v (fun x => x - p) (fun y => y + p)
  · intro t _ hut
    refine ⟨(hu t hut).2, ?_, ?_⟩
    · omega
    · rw [huv (t - p)]
      have heq : t - p + p = t := by omega
      rw [heq]; exact hut
  · intro s _ hvs
    refine ⟨(hv s hvs).2, ?_, ?_⟩
    · omega
    · rw [← huv s]; exact hvs

lemma xorSumInt_0 (u : Int → Bool) : xorSumInt 0 u = u 0 := by
  unfold xorSumInt xorSumNat
  change xor false (u (Int.ofNat 0 - Int.ofNat 0)) = u 0
  have h0 : Int.ofNat 0 - Int.ofNat 0 = (0 : Int) := rfl
  rw [h0, false_xor_b]

lemma xorSumInt_single (B : Nat) (t0 : Int) (ht0 : t0.natAbs ≤ B) (u : Int → Bool)
    (hvan : ∀ t, t ≠ t0 → u t = false) :
    xorSumInt B u = u t0 := by
  cases hu0 : u t0 with
  | false =>
    unfold xorSumInt
    apply xorSumNat_zero
    intro r _
    by_cases heq : Int.ofNat r - Int.ofNat B = t0
    · rw [heq]; exact hu0
    · exact hvan _ heq
  | true =>
    have h := xorSumInt_bij B 0 u (fun _ => true) (fun _ => 0) (fun _ => t0)
      (fun t _ hut => by
        have ht : t = t0 := by
          by_cases heq : t = t0
          · exact heq
          · rw [hvan t heq] at hut
            contradiction
        exact ⟨Nat.le_refl 0, ht.symm, rfl⟩)
      (fun s hs _ => by
        have hs0 : s = 0 := by omega
        exact ⟨ht0, hs0.symm, hu0⟩)
    rw [h, xorSumInt_0]

lemma xorSumInt_zero (B : Nat) (u : Int → Bool) (h : ∀ t, u t = false) :
    xorSumInt B u = false :=
  xorSumNat_zero (2 * B + 1) _ (fun r _ => h _)

lemma xorSumInt_xor (B : Nat) (u v : Int → Bool) :
    xorSumInt B (fun t => xor (u t) (v t)) = xor (xorSumInt B u) (xorSumInt B v) :=
  xorSumNat_xor (2 * B + 1) _ _

lemma xorSumInt_and_left (B : Nat) (c : Bool) (u : Int → Bool) :
    xorSumInt B (fun t => c && u t) = (c && xorSumInt B u) :=
  xorSumNat_and_left (2 * B + 1) c _

lemma xorSumInt_and_right (B : Nat) (u : Int → Bool) (c : Bool) :
    xorSumInt B (fun t => u t && c) = (xorSumInt B u && c) :=
  xorSumNat_and_right (2 * B + 1) _ c

lemma xorSumInt_comm (B1 B2 : Nat) (h : Int → Int → Bool) :
    xorSumInt B1 (fun t => xorSumInt B2 (fun s => h t s)) =
      xorSumInt B2 (fun s => xorSumInt B1 (fun t => h t s)) :=
  xorSumNat_comm (2 * B1 + 1) (2 * B2 + 1) _

lemma xorSumInt_exists_true (B : Nat) (u : Int → Bool) (h : xorSumInt B u = true) :
    ∃ t : Int, t.natAbs ≤ B ∧ u t = true := by
  unfold xorSumInt at h
  rcases xorSumNat_exists_true (2 * B + 1) _ h with ⟨r, hr, hur⟩
  exact ⟨shiftInt B r, (unShiftInt_shiftInt B r hr).1, hur⟩

lemma l3Add_assoc (a b c : Laurent3) :
    Laurent3Eq (l3Add (l3Add a b) c) (l3Add a (l3Add b c)) := by
  intro i j k
  exact xor_assoc_b _ _ _

lemma l3Add_comm (a b : Laurent3) :
    Laurent3Eq (l3Add a b) (l3Add b a) := by
  intro i j k
  exact xor_comm_b _ _

lemma l3Add_self (a : Laurent3) :
    Laurent3Eq (l3Add a a) l3Zero := by
  intro i j k
  exact xor_self_b _

lemma l3Mul_congr_left {f1 f2 g : Laurent3} (h : Laurent3Eq f1 f2) :
    Laurent3Eq (l3Mul f1 g) (l3Mul f2 g) := by
  intro i j k
  let B := f1.bound + f2.bound
  have hw1 : ∀ a b c : Int, (f1.coeff a b c && g.coeff (i - a) (j - b) (k - c)) = true →
      a.natAbs ≤ f1.bound ∧ b.natAbs ≤ f1.bound ∧ c.natAbs ≤ f1.bound := by
    intro a b c hab
    simp only [Bool.and_eq_true] at hab
    refine ⟨?_, ?_, ?_⟩
    · by_cases hle : a.natAbs ≤ f1.bound; · exact hle
      · rw [f1.vanish a b c (Or.inl (Nat.lt_of_not_ge hle))] at hab; exact absurd hab.1 Bool.false_ne_true
    · by_cases hle : b.natAbs ≤ f1.bound; · exact hle
      · rw [f1.vanish a b c (Or.inr (Or.inl (Nat.lt_of_not_ge hle)))] at hab; exact absurd hab.1 Bool.false_ne_true
    · by_cases hle : c.natAbs ≤ f1.bound; · exact hle
      · rw [f1.vanish a b c (Or.inr (Or.inr (Nat.lt_of_not_ge hle)))] at hab; exact absurd hab.1 Bool.false_ne_true
  have hw2 : ∀ a b c : Int, (f2.coeff a b c && g.coeff (i - a) (j - b) (k - c)) = true →
      a.natAbs ≤ f2.bound ∧ b.natAbs ≤ f2.bound ∧ c.natAbs ≤ f2.bound := by
    intro a b c hab
    simp only [Bool.and_eq_true] at hab
    refine ⟨?_, ?_, ?_⟩
    · by_cases hle : a.natAbs ≤ f2.bound; · exact hle
      · rw [f2.vanish a b c (Or.inl (Nat.lt_of_not_ge hle))] at hab; exact absurd hab.1 Bool.false_ne_true
    · by_cases hle : b.natAbs ≤ f2.bound; · exact hle
      · rw [f2.vanish a b c (Or.inr (Or.inl (Nat.lt_of_not_ge hle)))] at hab; exact absurd hab.1 Bool.false_ne_true
    · by_cases hle : c.natAbs ≤ f2.bound; · exact hle
      · rw [f2.vanish a b c (Or.inr (Or.inr (Nat.lt_of_not_ge hle)))] at hab; exact absurd hab.1 Bool.false_ne_true
  have widen1 :
      (l3Mul f1 g).coeff i j k =
      xorSumInt B (fun a => xorSumInt B (fun b => xorSumInt B (fun c =>
        f1.coeff a b c && g.coeff (i - a) (j - b) (k - c)))) := by
    dsimp only [l3Mul]
    rw [xorSumInt_widen f1.bound B _ (fun a ha => by
      rcases xorSumInt_exists_true _ _ ha with ⟨b, _, hb⟩
      rcases xorSumInt_exists_true _ _ hb with ⟨c, _, hc⟩
      exact (hw1 a b c hc).1) (Nat.le_add_right _ _)]
    apply xorSumInt_congr; intro a _
    rw [xorSumInt_widen f1.bound B _ (fun b hb => by
      rcases xorSumInt_exists_true _ _ hb with ⟨c, _, hc⟩
      exact (hw1 a b c hc).2.1) (Nat.le_add_right _ _)]
    apply xorSumInt_congr; intro b _
    exact xorSumInt_widen f1.bound B _ (fun c hc => (hw1 a b c hc).2.2) (Nat.le_add_right _ _)
  have widen2 :
      (l3Mul f2 g).coeff i j k =
      xorSumInt B (fun a => xorSumInt B (fun b => xorSumInt B (fun c =>
        f2.coeff a b c && g.coeff (i - a) (j - b) (k - c)))) := by
    dsimp only [l3Mul]
    rw [xorSumInt_widen f2.bound B _ (fun a ha => by
      rcases xorSumInt_exists_true _ _ ha with ⟨b, _, hb⟩
      rcases xorSumInt_exists_true _ _ hb with ⟨c, _, hc⟩
      exact (hw2 a b c hc).1) (Nat.le_add_left _ _)]
    apply xorSumInt_congr; intro a _
    rw [xorSumInt_widen f2.bound B _ (fun b hb => by
      rcases xorSumInt_exists_true _ _ hb with ⟨c, _, hc⟩
      exact (hw2 a b c hc).2.1) (Nat.le_add_left _ _)]
    apply xorSumInt_congr; intro b _
    exact xorSumInt_widen f2.bound B _ (fun c hc => (hw2 a b c hc).2.2) (Nat.le_add_left _ _)
  rw [widen1, widen2]
  apply xorSumInt_congr; intro a _
  apply xorSumInt_congr; intro b _
  apply xorSumInt_congr; intro c _
  rw [h a b c]

lemma l3Mul_comm (f g : Laurent3) :
    Laurent3Eq (l3Mul f g) (l3Mul g f) := by
  intro i j k
  let B := f.bound + g.bound
  have hBfg : ∀ a b c : Int, (f.coeff a b c && g.coeff (i - a) (j - b) (k - c)) = true →
      (a.natAbs ≤ B ∧ (i - a).natAbs ≤ B) ∧
      (b.natAbs ≤ B ∧ (j - b).natAbs ≤ B) ∧
      (c.natAbs ≤ B ∧ (k - c).natAbs ≤ B) := by
    intro a b c hab
    simp only [Bool.and_eq_true] at hab
    have ha1 : a.natAbs ≤ f.bound := by
      by_cases h : a.natAbs ≤ f.bound; · exact h
      · rw [f.vanish a b c (Or.inl (Nat.lt_of_not_ge h))] at hab; exact absurd hab.1 Bool.false_ne_true
    have hb1 : b.natAbs ≤ f.bound := by
      by_cases h : b.natAbs ≤ f.bound; · exact h
      · rw [f.vanish a b c (Or.inr (Or.inl (Nat.lt_of_not_ge h)))] at hab; exact absurd hab.1 Bool.false_ne_true
    have hc1 : c.natAbs ≤ f.bound := by
      by_cases h : c.natAbs ≤ f.bound; · exact h
      · rw [f.vanish a b c (Or.inr (Or.inr (Nat.lt_of_not_ge h)))] at hab; exact absurd hab.1 Bool.false_ne_true
    have ha2 : (i - a).natAbs ≤ g.bound := by
      by_cases h : (i - a).natAbs ≤ g.bound; · exact h
      · rw [g.vanish _ _ _ (Or.inl (Nat.lt_of_not_ge h))] at hab; exact absurd hab.2 Bool.false_ne_true
    have hb2 : (j - b).natAbs ≤ g.bound := by
      by_cases h : (j - b).natAbs ≤ g.bound; · exact h
      · rw [g.vanish _ _ _ (Or.inr (Or.inl (Nat.lt_of_not_ge h)))] at hab; exact absurd hab.2 Bool.false_ne_true
    have hc2 : (k - c).natAbs ≤ g.bound := by
      by_cases h : (k - c).natAbs ≤ g.bound; · exact h
      · rw [g.vanish _ _ _ (Or.inr (Or.inr (Nat.lt_of_not_ge h)))] at hab; exact absurd hab.2 Bool.false_ne_true
    omega
  have hBgf : ∀ a b c : Int, (g.coeff a b c && f.coeff (i - a) (j - b) (k - c)) = true →
      (a.natAbs ≤ B ∧ (i - a).natAbs ≤ B) ∧
      (b.natAbs ≤ B ∧ (j - b).natAbs ≤ B) ∧
      (c.natAbs ≤ B ∧ (k - c).natAbs ≤ B) := by
    intro a b c hab
    simp only [Bool.and_eq_true] at hab
    have ha1 : a.natAbs ≤ g.bound := by
      by_cases h : a.natAbs ≤ g.bound; · exact h
      · rw [g.vanish a b c (Or.inl (Nat.lt_of_not_ge h))] at hab; exact absurd hab.1 Bool.false_ne_true
    have hb1 : b.natAbs ≤ g.bound := by
      by_cases h : b.natAbs ≤ g.bound; · exact h
      · rw [g.vanish a b c (Or.inr (Or.inl (Nat.lt_of_not_ge h)))] at hab; exact absurd hab.1 Bool.false_ne_true
    have hc1 : c.natAbs ≤ g.bound := by
      by_cases h : c.natAbs ≤ g.bound; · exact h
      · rw [g.vanish a b c (Or.inr (Or.inr (Nat.lt_of_not_ge h)))] at hab; exact absurd hab.1 Bool.false_ne_true
    have ha2 : (i - a).natAbs ≤ f.bound := by
      by_cases h : (i - a).natAbs ≤ f.bound; · exact h
      · rw [f.vanish _ _ _ (Or.inl (Nat.lt_of_not_ge h))] at hab; exact absurd hab.2 Bool.false_ne_true
    have hb2 : (j - b).natAbs ≤ f.bound := by
      by_cases h : (j - b).natAbs ≤ f.bound; · exact h
      · rw [f.vanish _ _ _ (Or.inr (Or.inl (Nat.lt_of_not_ge h)))] at hab; exact absurd hab.2 Bool.false_ne_true
    have hc2 : (k - c).natAbs ≤ f.bound := by
      by_cases h : (k - c).natAbs ≤ f.bound; · exact h
      · rw [f.vanish _ _ _ (Or.inr (Or.inr (Nat.lt_of_not_ge h)))] at hab; exact absurd hab.2 Bool.false_ne_true
    omega
  have hw_fg : ∀ a b c : Int, (f.coeff a b c && g.coeff (i - a) (j - b) (k - c)) = true →
      a.natAbs ≤ f.bound ∧ b.natAbs ≤ f.bound ∧ c.natAbs ≤ f.bound := by
    intro a b c hab
    simp only [Bool.and_eq_true] at hab
    refine ⟨?_, ?_, ?_⟩
    · by_cases hgt : a.natAbs ≤ f.bound; · exact hgt
      · rw [f.vanish a b c (Or.inl (Nat.lt_of_not_ge hgt))] at hab; exact absurd hab.1 Bool.false_ne_true
    · by_cases hgt : b.natAbs ≤ f.bound; · exact hgt
      · rw [f.vanish a b c (Or.inr (Or.inl (Nat.lt_of_not_ge hgt)))] at hab; exact absurd hab.1 Bool.false_ne_true
    · by_cases hgt : c.natAbs ≤ f.bound; · exact hgt
      · rw [f.vanish a b c (Or.inr (Or.inr (Nat.lt_of_not_ge hgt)))] at hab; exact absurd hab.1 Bool.false_ne_true
  have hw_gf : ∀ a b c : Int, (g.coeff a b c && f.coeff (i - a) (j - b) (k - c)) = true →
      a.natAbs ≤ g.bound ∧ b.natAbs ≤ g.bound ∧ c.natAbs ≤ g.bound := by
    intro a b c hab
    simp only [Bool.and_eq_true] at hab
    refine ⟨?_, ?_, ?_⟩
    · by_cases hgt : a.natAbs ≤ g.bound; · exact hgt
      · rw [g.vanish a b c (Or.inl (Nat.lt_of_not_ge hgt))] at hab; exact absurd hab.1 Bool.false_ne_true
    · by_cases hgt : b.natAbs ≤ g.bound; · exact hgt
      · rw [g.vanish a b c (Or.inr (Or.inl (Nat.lt_of_not_ge hgt)))] at hab; exact absurd hab.1 Bool.false_ne_true
    · by_cases hgt : c.natAbs ≤ g.bound; · exact hgt
      · rw [g.vanish a b c (Or.inr (Or.inr (Nat.lt_of_not_ge hgt)))] at hab; exact absurd hab.1 Bool.false_ne_true
  have w1 :
      (l3Mul f g).coeff i j k =
      xorSumInt B (fun a => xorSumInt B (fun b => xorSumInt B (fun c =>
        f.coeff a b c && g.coeff (i - a) (j - b) (k - c)))) := by
    dsimp only [l3Mul]
    rw [xorSumInt_widen f.bound B _ (fun a ha => by
      rcases xorSumInt_exists_true _ _ ha with ⟨b, _, hb⟩
      rcases xorSumInt_exists_true _ _ hb with ⟨c, _, hc⟩
      exact (hw_fg a b c hc).1) (Nat.le_add_right _ _)]
    apply xorSumInt_congr; intro a _
    rw [xorSumInt_widen f.bound B _ (fun b hb => by
      rcases xorSumInt_exists_true _ _ hb with ⟨c, _, hc⟩
      exact (hw_fg a b c hc).2.1) (Nat.le_add_right _ _)]
    apply xorSumInt_congr; intro b _
    exact xorSumInt_widen f.bound B _ (fun c hc => (hw_fg a b c hc).2.2) (Nat.le_add_right _ _)
  have w2 :
      (l3Mul g f).coeff i j k =
      xorSumInt B (fun a => xorSumInt B (fun b => xorSumInt B (fun c =>
        g.coeff a b c && f.coeff (i - a) (j - b) (k - c)))) := by
    dsimp only [l3Mul]
    rw [xorSumInt_widen g.bound B _ (fun a ha => by
      rcases xorSumInt_exists_true _ _ ha with ⟨b, _, hb⟩
      rcases xorSumInt_exists_true _ _ hb with ⟨c, _, hc⟩
      exact (hw_gf a b c hc).1) (Nat.le_add_left _ _)]
    apply xorSumInt_congr; intro a _
    rw [xorSumInt_widen g.bound B _ (fun b hb => by
      rcases xorSumInt_exists_true _ _ hb with ⟨c, _, hc⟩
      exact (hw_gf a b c hc).2.1) (Nat.le_add_left _ _)]
    apply xorSumInt_congr; intro b _
    exact xorSumInt_widen g.bound B _ (fun c hc => (hw_gf a b c hc).2.2) (Nat.le_add_left _ _)
  rw [w1, w2]
  apply xorSumInt_involution B i
  · intro a ha
    rcases xorSumInt_exists_true _ _ ha with ⟨b, _, hb⟩
    rcases xorSumInt_exists_true _ _ hb with ⟨c, _, hc⟩
    exact (hBfg a b c hc).1
  · intro a ha
    rcases xorSumInt_exists_true _ _ ha with ⟨b, _, hb⟩
    rcases xorSumInt_exists_true _ _ hb with ⟨c, _, hc⟩
    exact (hBgf a b c hc).1
  · intro a
    apply xorSumInt_involution B j
    · intro b hb
      rcases xorSumInt_exists_true _ _ hb with ⟨c, _, hc⟩
      exact (hBfg a b c hc).2.1
    · intro b hb
      rcases xorSumInt_exists_true _ _ hb with ⟨c, _, hc⟩
      exact (hBgf (i - a) b c hc).2.1
    · intro b
      apply xorSumInt_involution B k
      · intro c hc
        exact (hBfg a b c hc).2.2
      · intro c hc
        exact (hBgf (i - a) (j - b) c hc).2.2
      · intro c
        have hi : i - (i - a) = a := by omega
        have hj : j - (j - b) = b := by omega
        have hk : k - (k - c) = c := by omega
        rw [hi, hj, hk, Bool.and_comm]

lemma l3Mul_assoc (a b c : Laurent3) :
    Laurent3Eq (l3Mul (l3Mul a b) c) (l3Mul a (l3Mul b c)) := by
  intro i j k
  change xorSumInt (a.bound + b.bound) (fun u1 =>
    xorSumInt (a.bound + b.bound) (fun u2 =>
      xorSumInt (a.bound + b.bound) (fun u3 =>
        (xorSumInt a.bound (fun p1 => xorSumInt a.bound (fun p2 => xorSumInt a.bound (fun p3 =>
          a.coeff p1 p2 p3 && b.coeff (u1 - p1) (u2 - p2) (u3 - p3))))) &&
          c.coeff (i - u1) (j - u2) (k - u3)))) =
    xorSumInt a.bound (fun p1 => xorSumInt a.bound (fun p2 => xorSumInt a.bound (fun p3 =>
      a.coeff p1 p2 p3 &&
      xorSumInt b.bound (fun q1 => xorSumInt b.bound (fun q2 => xorSumInt b.bound (fun q3 =>
        b.coeff q1 q2 q3 && c.coeff (i - p1 - q1) (j - p2 - q2) (k - p3 - q3)))))))
  have h1 : ∀ u1 u2 u3 : Int,
      ((xorSumInt a.bound (fun p1 => xorSumInt a.bound (fun p2 => xorSumInt a.bound (fun p3 =>
        a.coeff p1 p2 p3 && b.coeff (u1 - p1) (u2 - p2) (u3 - p3))))) &&
        c.coeff (i - u1) (j - u2) (k - u3)) =
      xorSumInt a.bound (fun p1 => xorSumInt a.bound (fun p2 => xorSumInt a.bound (fun p3 =>
        a.coeff p1 p2 p3 && (b.coeff (u1 - p1) (u2 - p2) (u3 - p3) &&
          c.coeff (i - u1) (j - u2) (k - u3))))) := by
    intro u1 u2 u3
    rw [← xorSumInt_and_right]
    apply xorSumInt_congr; intro p1 _
    rw [← xorSumInt_and_right]
    apply xorSumInt_congr; intro p2 _
    rw [← xorSumInt_and_right]
    apply xorSumInt_congr; intro p3 _
    exact Bool.and_assoc _ _ _
  have h2 :
      xorSumInt (a.bound + b.bound) (fun u1 =>
        xorSumInt (a.bound + b.bound) (fun u2 =>
          xorSumInt (a.bound + b.bound) (fun u3 =>
            xorSumInt a.bound (fun p1 => xorSumInt a.bound (fun p2 => xorSumInt a.bound (fun p3 =>
              a.coeff p1 p2 p3 && (b.coeff (u1 - p1) (u2 - p2) (u3 - p3) &&
                c.coeff (i - u1) (j - u2) (k - u3)))))))) =
      xorSumInt a.bound (fun p1 => xorSumInt a.bound (fun p2 => xorSumInt a.bound (fun p3 =>
        a.coeff p1 p2 p3 &&
        xorSumInt (a.bound + b.bound) (fun u1 =>
          xorSumInt (a.bound + b.bound) (fun u2 =>
            xorSumInt (a.bound + b.bound) (fun u3 =>
              b.coeff (u1 - p1) (u2 - p2) (u3 - p3) && c.coeff (i - u1) (j - u2) (k - u3))))))) := by
    let F (u1 u2 u3 p1 p2 p3 : Int) : Bool :=
      a.coeff p1 p2 p3 && (b.coeff (u1 - p1) (u2 - p2) (u3 - p3) && c.coeff (i - u1) (j - u2) (k - u3))
    calc xorSumInt (a.bound + b.bound) (fun u1 => xorSumInt (a.bound + b.bound) (fun u2 =>
          xorSumInt (a.bound + b.bound) (fun u3 => xorSumInt a.bound (fun p1 =>
            xorSumInt a.bound (fun p2 => xorSumInt a.bound (fun p3 => F u1 u2 u3 p1 p2 p3))))))
        = xorSumInt (a.bound + b.bound) (fun u1 => xorSumInt (a.bound + b.bound) (fun u2 =>
            xorSumInt a.bound (fun p1 => xorSumInt (a.bound + b.bound) (fun u3 =>
              xorSumInt a.bound (fun p2 => xorSumInt a.bound (fun p3 => F u1 u2 u3 p1 p2 p3)))))) := by
          apply xorSumInt_congr; intro u1 _; apply xorSumInt_congr; intro u2 _
          exact xorSumInt_comm (a.bound + b.bound) a.bound _
      _ = xorSumInt (a.bound + b.bound) (fun u1 => xorSumInt a.bound (fun p1 =>
            xorSumInt (a.bound + b.bound) (fun u2 => xorSumInt (a.bound + b.bound) (fun u3 =>
              xorSumInt a.bound (fun p2 => xorSumInt a.bound (fun p3 => F u1 u2 u3 p1 p2 p3)))))) := by
          apply xorSumInt_congr; intro u1 _
          exact xorSumInt_comm (a.bound + b.bound) a.bound _
      _ = xorSumInt a.bound (fun p1 => xorSumInt (a.bound + b.bound) (fun u1 =>
            xorSumInt (a.bound + b.bound) (fun u2 => xorSumInt (a.bound + b.bound) (fun u3 =>
              xorSumInt a.bound (fun p2 => xorSumInt a.bound (fun p3 => F u1 u2 u3 p1 p2 p3)))))) :=
          xorSumInt_comm (a.bound + b.bound) a.bound _
      _ = xorSumInt a.bound (fun p1 => xorSumInt (a.bound + b.bound) (fun u1 =>
            xorSumInt (a.bound + b.bound) (fun u2 => xorSumInt a.bound (fun p2 =>
              xorSumInt (a.bound + b.bound) (fun u3 => xorSumInt a.bound (fun p3 => F u1 u2 u3 p1 p2 p3)))))) := by
          apply xorSumInt_congr; intro p1 _; apply xorSumInt_congr; intro u1 _; apply xorSumInt_congr; intro u2 _
          exact xorSumInt_comm (a.bound + b.bound) a.bound _
      _ = xorSumInt a.bound (fun p1 => xorSumInt (a.bound + b.bound) (fun u1 =>
            xorSumInt a.bound (fun p2 => xorSumInt (a.bound + b.bound) (fun u2 =>
              xorSumInt (a.bound + b.bound) (fun u3 => xorSumInt a.bound (fun p3 => F u1 u2 u3 p1 p2 p3)))))) := by
          apply xorSumInt_congr; intro p1 _; apply xorSumInt_congr; intro u1 _
          exact xorSumInt_comm (a.bound + b.bound) a.bound _
      _ = xorSumInt a.bound (fun p1 => xorSumInt a.bound (fun p2 =>
            xorSumInt (a.bound + b.bound) (fun u1 => xorSumInt (a.bound + b.bound) (fun u2 =>
              xorSumInt (a.bound + b.bound) (fun u3 => xorSumInt a.bound (fun p3 => F u1 u2 u3 p1 p2 p3)))))) := by
          apply xorSumInt_congr; intro p1 _
          exact xorSumInt_comm (a.bound + b.bound) a.bound _
      _ = xorSumInt a.bound (fun p1 => xorSumInt a.bound (fun p2 =>
            xorSumInt (a.bound + b.bound) (fun u1 => xorSumInt (a.bound + b.bound) (fun u2 =>
              xorSumInt a.bound (fun p3 => xorSumInt (a.bound + b.bound) (fun u3 => F u1 u2 u3 p1 p2 p3)))))) := by
          apply xorSumInt_congr; intro p1 _; apply xorSumInt_congr; intro p2 _
          apply xorSumInt_congr; intro u1 _; apply xorSumInt_congr; intro u2 _
          exact xorSumInt_comm (a.bound + b.bound) a.bound _
      _ = xorSumInt a.bound (fun p1 => xorSumInt a.bound (fun p2 =>
            xorSumInt (a.bound + b.bound) (fun u1 => xorSumInt a.bound (fun p3 =>
              xorSumInt (a.bound + b.bound) (fun u2 => xorSumInt (a.bound + b.bound) (fun u3 => F u1 u2 u3 p1 p2 p3)))))) := by
          apply xorSumInt_congr; intro p1 _; apply xorSumInt_congr; intro p2 _; apply xorSumInt_congr; intro u1 _
          exact xorSumInt_comm (a.bound + b.bound) a.bound _
      _ = xorSumInt a.bound (fun p1 => xorSumInt a.bound (fun p2 => xorSumInt a.bound (fun p3 =>
            xorSumInt (a.bound + b.bound) (fun u1 => xorSumInt (a.bound + b.bound) (fun u2 =>
              xorSumInt (a.bound + b.bound) (fun u3 => F u1 u2 u3 p1 p2 p3)))))) := by
          apply xorSumInt_congr; intro p1 _; apply xorSumInt_congr; intro p2 _
          exact xorSumInt_comm (a.bound + b.bound) a.bound _
      _ = _ := by
          apply xorSumInt_congr; intro p1 _; apply xorSumInt_congr; intro p2 _; apply xorSumInt_congr; intro p3 _
          rw [← xorSumInt_and_left]; apply xorSumInt_congr; intro u1 _
          rw [← xorSumInt_and_left]; apply xorSumInt_congr; intro u2 _
          rw [← xorSumInt_and_left]
  rw [xorSumInt_congr _ (fun u1 _ => xorSumInt_congr _ (fun u2 _ => xorSumInt_congr _ (fun u3 _ => h1 u1 u2 u3)))]
  rw [h2]
  apply xorSumInt_congr; intro p1 hp1
  apply xorSumInt_congr; intro p2 hp2
  apply xorSumInt_congr; intro p3 hp3
  cases ha : a.coeff p1 p2 p3 with
  | false => rfl
  | true =>
    rw [Bool.true_and, Bool.true_and]
    have hbu : ∀ u1 u2 u3 : Int,
        (b.coeff (u1 - p1) (u2 - p2) (u3 - p3) && c.coeff (i - u1) (j - u2) (k - u3)) = true →
        (u1.natAbs ≤ a.bound + b.bound ∧ (u1 - p1).natAbs ≤ b.bound) ∧
        (u2.natAbs ≤ a.bound + b.bound ∧ (u2 - p2).natAbs ≤ b.bound) ∧
        (u3.natAbs ≤ a.bound + b.bound ∧ (u3 - p3).natAbs ≤ b.bound) := by
      intro u1 u2 u3 hbc
      simp only [Bool.and_eq_true] at hbc
      have hb1 : (u1 - p1).natAbs ≤ b.bound := by
        by_cases h : (u1 - p1).natAbs ≤ b.bound; · exact h
        · rw [b.vanish _ _ _ (Or.inl (Nat.lt_of_not_ge h))] at hbc; exact absurd hbc.1 Bool.false_ne_true
      have hb2 : (u2 - p2).natAbs ≤ b.bound := by
        by_cases h : (u2 - p2).natAbs ≤ b.bound; · exact h
        · rw [b.vanish _ _ _ (Or.inr (Or.inl (Nat.lt_of_not_ge h)))] at hbc; exact absurd hbc.1 Bool.false_ne_true
      have hb3 : (u3 - p3).natAbs ≤ b.bound := by
        by_cases h : (u3 - p3).natAbs ≤ b.bound; · exact h
        · rw [b.vanish _ _ _ (Or.inr (Or.inr (Nat.lt_of_not_ge h)))] at hbc; exact absurd hbc.1 Bool.false_ne_true
      omega
    have hbq : ∀ q1 q2 q3 : Int,
        (b.coeff q1 q2 q3 && c.coeff (i - p1 - q1) (j - p2 - q2) (k - p3 - q3)) = true →
        (q1.natAbs ≤ b.bound ∧ (q1 + p1).natAbs ≤ a.bound + b.bound) ∧
        (q2.natAbs ≤ b.bound ∧ (q2 + p2).natAbs ≤ a.bound + b.bound) ∧
        (q3.natAbs ≤ b.bound ∧ (q3 + p3).natAbs ≤ a.bound + b.bound) := by
      intro q1 q2 q3 hbc
      simp only [Bool.and_eq_true] at hbc
      have hq1 : q1.natAbs ≤ b.bound := by
        by_cases h : q1.natAbs ≤ b.bound; · exact h
        · rw [b.vanish _ _ _ (Or.inl (Nat.lt_of_not_ge h))] at hbc; exact absurd hbc.1 Bool.false_ne_true
      have hq2 : q2.natAbs ≤ b.bound := by
        by_cases h : q2.natAbs ≤ b.bound; · exact h
        · rw [b.vanish _ _ _ (Or.inr (Or.inl (Nat.lt_of_not_ge h)))] at hbc; exact absurd hbc.1 Bool.false_ne_true
      have hq3 : q3.natAbs ≤ b.bound := by
        by_cases h : q3.natAbs ≤ b.bound; · exact h
        · rw [b.vanish _ _ _ (Or.inr (Or.inr (Nat.lt_of_not_ge h)))] at hbc; exact absurd hbc.1 Bool.false_ne_true
      omega
    apply xorSumInt_shift (a.bound + b.bound) b.bound p1
    · intro u1 hu1
      rcases xorSumInt_exists_true _ _ hu1 with ⟨u2, _, hu2⟩
      rcases xorSumInt_exists_true _ _ hu2 with ⟨u3, _, hu3⟩
      exact (hbu u1 u2 u3 hu3).1
    · intro q1 hq1
      rcases xorSumInt_exists_true _ _ hq1 with ⟨q2, _, hq2⟩
      rcases xorSumInt_exists_true _ _ hq2 with ⟨q3, _, hq3⟩
      exact (hbq q1 q2 q3 hq3).1
    · intro q1
      symm
      apply xorSumInt_shift (a.bound + b.bound) b.bound p2
      · intro u2 hu2
        rcases xorSumInt_exists_true _ _ hu2 with ⟨u3, _, hu3⟩
        exact (hbu (q1 + p1) u2 u3 hu3).2.1
      · intro q2 hq2
        rcases xorSumInt_exists_true _ _ hq2 with ⟨q3, _, hq3⟩
        exact (hbq q1 q2 q3 hq3).2.1
      · intro q2
        symm
        apply xorSumInt_shift (a.bound + b.bound) b.bound p3
        · intro u3 hu3
          exact (hbu (q1 + p1) (q2 + p2) u3 hu3).2.2
        · intro q3 hq3
          exact (hbq q1 q2 q3 hq3).2.2
        · intro q3
          have heq1 : q1 + p1 - p1 = q1 := by omega
          have heq2 : q2 + p2 - p2 = q2 := by omega
          have heq3 : q3 + p3 - p3 = q3 := by omega
          have heq4 : i - (q1 + p1) = i - p1 - q1 := by omega
          have heq5 : j - (q2 + p2) = j - p2 - q2 := by omega
          have heq6 : k - (q3 + p3) = k - p3 - q3 := by omega
          rw [heq1, heq2, heq3, heq4, heq5, heq6]

lemma l3Mul_one_left (a : Laurent3) :
    Laurent3Eq (l3Mul l3One a) a := by
  intro i j k
  change xorSumInt 0 (fun x => xorSumInt 0 (fun y => xorSumInt 0 (fun z =>
    l3One.coeff x y z && a.coeff (i - x) (j - y) (k - z)))) = a.coeff i j k
  rw [xorSumInt_0, xorSumInt_0, xorSumInt_0]
  have h1 : l3One.coeff 0 0 0 = true := rfl
  have h2 : i - 0 = i := Int.sub_zero i
  have h3 : j - 0 = j := Int.sub_zero j
  have h4 : k - 0 = k := Int.sub_zero k
  rw [h1, h2, h3, h4, Bool.true_and]

lemma l3Mul_left_distrib (a b c : Laurent3) :
    Laurent3Eq (l3Mul a (l3Add b c)) (l3Add (l3Mul a b) (l3Mul a c)) := by
  intro i j k
  dsimp only [l3Mul, l3Add]
  have hdis : ∀ p1 p2 p3 : Int,
      (a.coeff p1 p2 p3 && xor (b.coeff (i - p1) (j - p2) (k - p3)) (c.coeff (i - p1) (j - p2) (k - p3))) =
      xor (a.coeff p1 p2 p3 && b.coeff (i - p1) (j - p2) (k - p3))
          (a.coeff p1 p2 p3 && c.coeff (i - p1) (j - p2) (k - p3)) :=
    fun _ _ _ => and_xor_distrib_l _ _ _
  simp only [hdis, xorSumInt_xor]

lemma hartogs_2d (fx fy : Laurent3)
    (_h2x : Is2Var fx) (hx : IsLocX fx) (_h2y : Is2Var fy) (hy : IsLocY fy)
    (heq : Laurent3Eq fx fy) : IsPoly3 fx := by
  intro i j k hfx
  have hjk := hx i j k hfx
  have hfy : fy.coeff i j k = true := by rw [← heq i j k]; exact hfx
  have hik := hy i j k hfy
  exact ⟨hik.1, hjk.1, hjk.2⟩

lemma hartogs_3d (fx fy fz : Laurent3)
    (hx : IsLocX fx) (hy : IsLocY fy) (_hz : IsLocZ fz)
    (hxy : Laurent3Eq fx fy) (_hyz : Laurent3Eq fy fz) : IsPoly3 fx := by
  intro i j k hfx
  have hjk := hx i j k hfx
  have hfy : fy.coeff i j k = true := by rw [← hxy i j k]; exact hfx
  have hik := hy i j k hfy
  exact ⟨hik.1, hjk.1, hjk.2⟩

/-! ### Part 3: Koszul syzygy bundle trivializations and obstruction -/

lemma l3Mul_mono_left (da db dc : Int) (f : Laurent3) (i j k : Int) :
    (l3Mul (l3Mono da db dc) f).coeff i j k = f.coeff (i - da) (j - db) (k - dc) := by
  change xorSumInt (da.natAbs + db.natAbs + dc.natAbs) (fun a =>
    xorSumInt (da.natAbs + db.natAbs + dc.natAbs) (fun b =>
      xorSumInt (da.natAbs + db.natAbs + dc.natAbs) (fun c =>
        decide (a = da ∧ b = db ∧ c = dc) && f.coeff (i - a) (j - b) (k - c)))) = _
  rw [xorSumInt_single _ da (by omega) _ (fun a ha => by
    apply xorSumInt_zero; intro b
    apply xorSumInt_zero; intro c
    have hdec : decide (a = da ∧ b = db ∧ c = dc) = false := decide_eq_false (fun h => ha h.1)
    rw [hdec, Bool.false_and])]
  rw [xorSumInt_single _ db (by omega) _ (fun b hb => by
    apply xorSumInt_zero; intro c
    have hdec : decide (da = da ∧ b = db ∧ c = dc) = false := decide_eq_false (fun h => hb h.2.1)
    rw [hdec, Bool.false_and])]
  rw [xorSumInt_single _ dc (by omega) _ (fun c hc => by
    have hdec : decide (da = da ∧ db = db ∧ c = dc) = false := decide_eq_false (fun h => hc h.2.2)
    rw [hdec, Bool.false_and])]
  simp

lemma l3Add_coeff (f g : Laurent3) (i j k : Int) :
    (l3Add f g).coeff i j k = xor (f.coeff i j k) (g.coeff i j k) := rfl

lemma l3Zero_coeff (i j k : Int) : l3Zero.coeff i j k = false := rfl

lemma l3Mul_varX (f : Laurent3) (i j k : Int) :
    (l3Mul varX f).coeff i j k = f.coeff (i - 1) j k := by
  change (l3Mul (l3Mono 1 0 0) f).coeff i j k = _
  rw [l3Mul_mono_left, Int.sub_zero, Int.sub_zero]

lemma l3Mul_varY (f : Laurent3) (i j k : Int) :
    (l3Mul varY f).coeff i j k = f.coeff i (j - 1) k := by
  change (l3Mul (l3Mono 0 1 0) f).coeff i j k = _
  rw [l3Mul_mono_left, Int.sub_zero, Int.sub_zero]

lemma l3Mul_varZ (f : Laurent3) (i j k : Int) :
    (l3Mul varZ f).coeff i j k = f.coeff i j (k - 1) := by
  change (l3Mul (l3Mono 0 0 1) f).coeff i j k = _
  rw [l3Mul_mono_left, Int.sub_zero, Int.sub_zero]

lemma xor_eq_false_iff (a b : Bool) : xor a b = false ↔ a = b := by
  cases a <;> cases b <;> decide

lemma xor_assoc_eq_false_b (a b c : Bool) (h : xor a (xor b c) = false) :
    b = xor a c := by
  cases a <;> cases b <;> cases c <;> simp_all

lemma xor_assoc_eq_false_c (a b c : Bool) (h : xor a (xor b c) = false) :
    c = xor a b := by
  cases a <;> cases b <;> cases c <;> simp_all

lemma syzygyTriv_X : Nonempty (SyzygyTriv IsLocX) := by
  refine ⟨{
    toPair := fun u => (u.b, u.c)
    toPair_mem := fun u => ⟨u.hb, u.hc⟩
    ofPair := fun p q hp hq => {
      a := l3Mul (l3Mono (-1) 0 0) (l3Add (l3Mul varY p) (l3Mul varZ q))
      b := p
      c := q
      ha := fun i j k h => by
        rw [l3Mul_mono_left, l3Add_coeff, l3Mul_varY, l3Mul_varZ] at h
        simp only [Int.sub_zero] at h
        cases hp1 : p.coeff (i - -1) (j - 1) k with
        | true =>
          have hjk := hp _ _ _ hp1
          omega
        | false =>
          rw [hp1, false_xor_b] at h
          have hjk := hq _ _ _ h
          omega
      hb := hp
      hc := hq
      rel := fun i j k => by
        rw [l3Add_coeff, l3Mul_varX, l3Add_coeff, l3Mul_varY, l3Mul_varZ,
          l3Mul_mono_left, l3Add_coeff, l3Mul_varY, l3Mul_varZ]
        have hx1 : i - 1 - -1 = i := by omega
        simp only [hx1, Int.sub_zero]
        exact xor_self_b _
    }
    left_inv := fun u => by
      refine ⟨?_, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
      intro i j k
      have hrel := u.rel (i + 1) j k
      rw [l3Add_coeff, l3Mul_varX, l3Add_coeff, l3Mul_varY, l3Mul_varZ, l3Zero_coeff] at hrel
      have h1 : i + 1 - 1 = i := by omega
      rw [h1, xor_eq_false_iff] at hrel
      rw [l3Mul_mono_left, l3Add_coeff, l3Mul_varY, l3Mul_varZ]
      have h4 : i - -1 = i + 1 := by omega
      rw [h4, Int.sub_zero, Int.sub_zero]
      exact hrel.symm
    right_inv := fun p q _ _ => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
    toPair_add := fun u v w _ hwb hwc => ⟨hwb, hwc⟩
    toPair_smul := fun s u w _ _ hwb hwc => ⟨hwb, hwc⟩
  }⟩

lemma syzygyTriv_Y : Nonempty (SyzygyTriv IsLocY) := by
  refine ⟨{
    toPair := fun u => (u.a, u.c)
    toPair_mem := fun u => ⟨u.ha, u.hc⟩
    ofPair := fun p q hp hq => {
      a := p
      b := l3Mul (l3Mono 0 (-1) 0) (l3Add (l3Mul varX p) (l3Mul varZ q))
      c := q
      ha := hp
      hb := fun i j k h => by
        rw [l3Mul_mono_left, l3Add_coeff, l3Mul_varX, l3Mul_varZ] at h
        simp only [Int.sub_zero] at h
        cases hp1 : p.coeff (i - 1) (j - -1) k with
        | true =>
          have hik := hp _ _ _ hp1
          omega
        | false =>
          rw [hp1, false_xor_b] at h
          have hik := hq _ _ _ h
          omega
      hc := hq
      rel := fun i j k => by
        rw [l3Add_coeff, l3Mul_varX, l3Add_coeff, l3Mul_varY, l3Mul_varZ,
          l3Mul_mono_left, l3Add_coeff, l3Mul_varX, l3Mul_varZ]
        have hj1 : j - 1 - -1 = j := by omega
        simp only [hj1, Int.sub_zero]
        cases p.coeff (i - 1) j k <;> cases q.coeff i j (k - 1) <;> rfl
    }
    left_inv := fun u => by
      refine ⟨fun _ _ _ => rfl, ?_, fun _ _ _ => rfl⟩
      intro i j k
      have hrel := u.rel i (j + 1) k
      rw [l3Add_coeff, l3Mul_varX, l3Add_coeff, l3Mul_varY, l3Mul_varZ, l3Zero_coeff] at hrel
      have hj1 : j + 1 - 1 = j := by omega
      rw [hj1] at hrel
      have hb_eq : u.b.coeff i j k = xor (u.a.coeff (i - 1) (j + 1) k) (u.c.coeff i (j + 1) (k - 1)) :=
        xor_assoc_eq_false_b _ _ _ hrel
      rw [l3Mul_mono_left, l3Add_coeff, l3Mul_varX, l3Mul_varZ]
      have hj2 : j - -1 = j + 1 := by omega
      rw [hj2, Int.sub_zero, Int.sub_zero]
      exact hb_eq.symm
    right_inv := fun p q _ _ => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
    toPair_add := fun u v w hwa _ hwc => ⟨hwa, hwc⟩
    toPair_smul := fun s u w _ hwa _ hwc => ⟨hwa, hwc⟩
  }⟩

lemma syzygyTriv_Z : Nonempty (SyzygyTriv IsLocZ) := by
  refine ⟨{
    toPair := fun u => (u.a, u.b)
    toPair_mem := fun u => ⟨u.ha, u.hb⟩
    ofPair := fun p q hp hq => {
      a := p
      b := q
      c := l3Mul (l3Mono 0 0 (-1)) (l3Add (l3Mul varX p) (l3Mul varY q))
      ha := hp
      hb := hq
      hc := fun i j k h => by
        rw [l3Mul_mono_left, l3Add_coeff, l3Mul_varX, l3Mul_varY] at h
        simp only [Int.sub_zero] at h
        cases hp1 : p.coeff (i - 1) j (k - -1) with
        | true =>
          have hij := hp _ _ _ hp1
          omega
        | false =>
          rw [hp1, false_xor_b] at h
          have hij := hq _ _ _ h
          omega
      rel := fun i j k => by
        rw [l3Add_coeff, l3Mul_varX, l3Add_coeff, l3Mul_varY, l3Mul_varZ,
          l3Mul_mono_left, l3Add_coeff, l3Mul_varX, l3Mul_varY]
        have hk1 : k - 1 - -1 = k := by omega
        simp only [hk1, Int.sub_zero]
        cases p.coeff (i - 1) j k <;> cases q.coeff i (j - 1) k <;> rfl
    }
    left_inv := fun u => by
      refine ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, ?_⟩
      intro i j k
      have hrel := u.rel i j (k + 1)
      rw [l3Add_coeff, l3Mul_varX, l3Add_coeff, l3Mul_varY, l3Mul_varZ, l3Zero_coeff] at hrel
      have hk1 : k + 1 - 1 = k := by omega
      rw [hk1] at hrel
      have hc_eq : u.c.coeff i j k = xor (u.a.coeff (i - 1) j (k + 1)) (u.b.coeff i (j - 1) (k + 1)) :=
        xor_assoc_eq_false_c _ _ _ hrel
      rw [l3Mul_mono_left, l3Add_coeff, l3Mul_varX, l3Mul_varY]
      have hk2 : k - -1 = k + 1 := by omega
      rw [hk2, Int.sub_zero, Int.sub_zero]
      exact hc_eq.symm
    right_inv := fun p q _ _ => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
    toPair_add := fun u v w hwa hwb _ => ⟨hwa, hwb⟩
    toPair_smul := fun s u w _ hwa hwb _ => ⟨hwa, hwb⟩
  }⟩

lemma isPoly3_mono (a b c : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    IsPoly3 (l3Mono a b c) := by
  intro i j k h
  simp only [l3Mono, decide_eq_true_eq] at h
  omega

lemma isPoly3_zero : IsPoly3 l3Zero := by
  intro i j k h
  simp [l3Zero] at h

lemma isPoly3_one : IsPoly3 l3One := by
  intro i j k h
  simp only [l3One, decide_eq_true_eq] at h
  omega

lemma isPoly3_mul (f g : Laurent3) (hf : IsPoly3 f) (hg : IsPoly3 g) :
    IsPoly3 (l3Mul f g) := by
  intro i j k h
  dsimp only [l3Mul] at h
  rcases xorSumInt_exists_true _ _ h with ⟨a, _, ha⟩
  rcases xorSumInt_exists_true _ _ ha with ⟨b, _, hb⟩
  rcases xorSumInt_exists_true _ _ hb with ⟨c, _, hc⟩
  simp only [Bool.and_eq_true] at hc
  have h1 := hf a b c hc.1
  have h2 := hg (i - a) (j - b) (k - c) hc.2
  omega

lemma isPoly3_pow (f : Laurent3) (hf : IsPoly3 f) : ∀ N : Nat, IsPoly3 (l3Pow f N)
  | 0 => isPoly3_one
  | n + 1 => isPoly3_mul f (l3Pow f n) hf (isPoly3_pow f hf n)

lemma l3Mul_poly3_coeff_zero (f g : Laurent3) (hf : IsPoly3 f) (hg : IsPoly3 g) :
    (l3Mul f g).coeff 0 0 0 = (f.coeff 0 0 0 && g.coeff 0 0 0) := by
  dsimp only [l3Mul]
  have hvan : ∀ a b c : Int, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
      (f.coeff a b c && g.coeff (0 - a) (0 - b) (0 - c)) = false := by
    intro a b c hne
    cases hf_eq : f.coeff a b c with
    | false => rfl
    | true =>
      cases hg_eq : g.coeff (0 - a) (0 - b) (0 - c) with
      | false => rfl
      | true =>
        have h1 := hf a b c hf_eq
        have h2 := hg (0 - a) (0 - b) (0 - c) hg_eq
        omega
  rw [xorSumInt_single _ 0 (Nat.zero_le _) _ (fun a ha => by
    apply xorSumInt_zero; intro _
    apply xorSumInt_zero; intro _
    exact hvan a _ _ (Or.inl ha))]
  rw [xorSumInt_single _ 0 (Nat.zero_le _) _ (fun b hb => by
    apply xorSumInt_zero; intro _
    exact hvan 0 b _ (Or.inr (Or.inl hb)))]
  rw [xorSumInt_single _ 0 (Nat.zero_le _) _ (fun c hc =>
    hvan 0 0 c (Or.inr (Or.inr hc)))]
  simp

lemma l3Pow_poly3_coeff_zero (f : Laurent3) (hf : IsPoly3 f) (hf0 : f.coeff 0 0 0 = true) :
    ∀ N : Nat, (l3Pow f N).coeff 0 0 0 = true
  | 0 => rfl
  | n + 1 => by
    change (l3Mul f (l3Pow f n)).coeff 0 0 0 = true
    rw [l3Mul_poly3_coeff_zero f (l3Pow f n) hf (isPoly3_pow f hf n), hf0, l3Pow_poly3_coeff_zero f hf hf0 n]
    rfl

lemma l3Mul_poly3_coeff_deg1 (p q : Laurent3) (hp : IsPoly3 p) (hq : IsPoly3 q)
    (hq0 : q.coeff 0 0 0 = false) (i j k : Int) (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k)
    (hsum : i + j + k = 1) :
    (l3Mul p q).coeff i j k = (p.coeff 0 0 0 && q.coeff i j k) := by
  dsimp only [l3Mul]
  have hvan : ∀ a b c : Int, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
      (p.coeff a b c && q.coeff (i - a) (j - b) (k - c)) = false := by
    intro a b c hne
    cases hp_eq : p.coeff a b c with
    | false => rfl
    | true =>
      cases hq_eq : q.coeff (i - a) (j - b) (k - c) with
      | false => rfl
      | true =>
        have h1 := hp a b c hp_eq
        have h2 := hq (i - a) (j - b) (k - c) hq_eq
        have habc : a = i ∧ b = j ∧ c = k := by omega
        rw [habc.1, habc.2.1, habc.2.2, Int.sub_self, Int.sub_self, Int.sub_self, hq0] at hq_eq
        exact absurd hq_eq Bool.false_ne_true
  rw [xorSumInt_single _ 0 (Nat.zero_le _) _ (fun a ha => by
    apply xorSumInt_zero; intro _
    apply xorSumInt_zero; intro _
    exact hvan a _ _ (Or.inl ha))]
  rw [xorSumInt_single _ 0 (Nat.zero_le _) _ (fun b hb => by
    apply xorSumInt_zero; intro _
    exact hvan 0 b _ (Or.inr (Or.inl hb)))]
  rw [xorSumInt_single _ 0 (Nat.zero_le _) _ (fun c hc =>
    hvan 0 0 c (Or.inr (Or.inr hc)))]
  simp

lemma syzygy_poly3_coeff_zero (u : Syzygy3 IsPoly3) :
    u.a.coeff 0 0 0 = false ∧ u.b.coeff 0 0 0 = false := by
  constructor
  · have h := u.rel 1 0 0
    rw [l3Add_coeff, l3Mul_varX, l3Add_coeff, l3Mul_varY, l3Mul_varZ, l3Zero_coeff] at h
    have hb : u.b.coeff 1 (0 - 1) 0 = false := by
      cases hbc : u.b.coeff 1 (0 - 1) 0 with
      | false => rfl
      | true => have h1 := u.hb 1 (0 - 1) 0 hbc; omega
    have hc : u.c.coeff 1 0 (0 - 1) = false := by
      cases hcc : u.c.coeff 1 0 (0 - 1) with
      | false => rfl
      | true => have h1 := u.hc 1 0 (0 - 1) hcc; omega
    simp only [Int.sub_self] at h
    rw [hb, hc, xor_false_b, xor_false_b] at h
    exact h
  · have h := u.rel 0 1 0
    rw [l3Add_coeff, l3Mul_varX, l3Add_coeff, l3Mul_varY, l3Mul_varZ, l3Zero_coeff] at h
    have ha : u.a.coeff (0 - 1) 1 0 = false := by
      cases hac : u.a.coeff (0 - 1) 1 0 with
      | false => rfl
      | true => have h1 := u.ha (0 - 1) 1 0 hac; omega
    have hc : u.c.coeff 0 1 (0 - 1) = false := by
      cases hcc : u.c.coeff 0 1 (0 - 1) with
      | false => rfl
      | true => have h1 := u.hc 0 1 (0 - 1) hcc; omega
    simp only [Int.sub_self] at h
    rw [ha, hc, xor_false_b, false_xor_b] at h
    exact h

def phi3 (a b : Laurent3) : Bool × Bool × Bool :=
  (a.coeff 0 1 0, a.coeff 0 0 1, b.coeff 0 0 1)

def xor3 (x y : Bool × Bool × Bool) : Bool × Bool × Bool :=
  (xor x.1 y.1, xor x.2.1 y.2.1, xor x.2.2 y.2.2)

def scale3 (c : Bool) (x : Bool × Bool × Bool) : Bool × Bool × Bool :=
  (c && x.1, c && x.2.1, c && x.2.2)

def inSpan2 (v1 v2 t : Bool × Bool × Bool) : Bool :=
  (t == (false, false, false)) || (t == v1) || (t == v2) || (t == xor3 v1 v2)

lemma scale_xor_inSpan2 (v1 v2 : Bool × Bool × Bool) (c1 c2 : Bool) :
    inSpan2 v1 v2 (xor3 (scale3 c1 v1) (scale3 c2 v2)) = true := by
  cases c1 <;> cases c2 <;> rcases v1 with ⟨a1, b1, d1⟩ <;> rcases v2 with ⟨a2, b2, d2⟩ <;>
    cases a1 <;> cases b1 <;> cases d1 <;> cases a2 <;> cases b2 <;> cases d2 <;> rfl

lemma not_all_basis_inSpan2_bool :
    ∀ a1 b1 d1 a2 b2 d2 : Bool,
      (inSpan2 (a1, b1, d1) (a2, b2, d2) (true, false, false) &&
       inSpan2 (a1, b1, d1) (a2, b2, d2) (false, true, false) &&
       inSpan2 (a1, b1, d1) (a2, b2, d2) (false, false, true)) = false := by
  decide

lemma not_all_basis_inSpan2 :
    ∀ v1 v2 : Bool × Bool × Bool,
      ¬ (inSpan2 v1 v2 (true, false, false) = true ∧
         inSpan2 v1 v2 (false, true, false) = true ∧
         inSpan2 v1 v2 (false, false, true) = true) := by
  rintro ⟨a1, b1, d1⟩ ⟨a2, b2, d2⟩ ⟨h1, h2, h3⟩
  have h := not_all_basis_inSpan2_bool a1 b1 d1 a2 b2 d2
  rw [h1, h2, h3] at h
  contradiction

lemma koszul_span_extract (f : Laurent3) (hf : IsPoly3 f) (hf0 : f.coeff 0 0 0 = true)
    (u1 u2 : Syzygy3 IsPoly3) (ta tb tc : Laurent3) (hta : IsPoly3 ta) (htb : IsPoly3 tb)
    (ht0a : ta.coeff 0 0 0 = false) (ht0b : tb.coeff 0 0 0 = false)
    (hspan : InRfSpan2 f u1 u2 ta tb tc) :
    inSpan2 (phi3 u1.a u1.b) (phi3 u2.a u2.b) (phi3 ta tb) = true := by
  rcases hspan with ⟨N, p1, p2, hp1, hp2, ha, hb, _⟩
  have hu1z := syzygy_poly3_coeff_zero u1
  have hu2z := syzygy_poly3_coeff_zero u2
  have hfn0 := l3Pow_poly3_coeff_zero f hf hf0 N
  have hfnP := isPoly3_pow f hf N
  have e1 := ha 0 1 0
  have e2 := ha 0 0 1
  have e3 := hb 0 0 1
  rw [l3Mul_poly3_coeff_deg1 _ _ hfnP hta ht0a 0 1 0 (by omega) (by omega) (by omega) rfl, hfn0,
    Bool.true_and, l3Add_coeff,
    l3Mul_poly3_coeff_deg1 _ _ hp1 u1.ha hu1z.1 0 1 0 (by omega) (by omega) (by omega) rfl,
    l3Mul_poly3_coeff_deg1 _ _ hp2 u2.ha hu2z.1 0 1 0 (by omega) (by omega) (by omega) rfl] at e1
  rw [l3Mul_poly3_coeff_deg1 _ _ hfnP hta ht0a 0 0 1 (by omega) (by omega) (by omega) rfl, hfn0,
    Bool.true_and, l3Add_coeff,
    l3Mul_poly3_coeff_deg1 _ _ hp1 u1.ha hu1z.1 0 0 1 (by omega) (by omega) (by omega) rfl,
    l3Mul_poly3_coeff_deg1 _ _ hp2 u2.ha hu2z.1 0 0 1 (by omega) (by omega) (by omega) rfl] at e2
  rw [l3Mul_poly3_coeff_deg1 _ _ hfnP htb ht0b 0 0 1 (by omega) (by omega) (by omega) rfl, hfn0,
    Bool.true_and, l3Add_coeff,
    l3Mul_poly3_coeff_deg1 _ _ hp1 u1.hb hu1z.2 0 0 1 (by omega) (by omega) (by omega) rfl,
    l3Mul_poly3_coeff_deg1 _ _ hp2 u2.hb hu2z.2 0 0 1 (by omega) (by omega) (by omega) rfl] at e3
  have hphi : phi3 ta tb = xor3 (scale3 (p1.coeff 0 0 0) (phi3 u1.a u1.b))
      (scale3 (p2.coeff 0 0 0) (phi3 u2.a u2.b)) := by
    unfold phi3 xor3 scale3
    rw [e1, e2, e3]
  rw [hphi]
  exact scale_xor_inSpan2 _ _ _ _

lemma koszul_obstruction (f : Laurent3) (hf : IsPoly3 f) (hf0 : f.coeff 0 0 0 = true) :
    ¬ ∃ (u1 u2 : Syzygy3 IsPoly3),
        InRfSpan2 f u1 u2 koszulV1_a koszulV1_b koszulV1_c ∧
        InRfSpan2 f u1 u2 koszulV2_a koszulV2_b koszulV2_c ∧
        InRfSpan2 f u1 u2 koszulV3_a koszulV3_b koszulV3_c := by
  rintro ⟨u1, u2, h1, h2, h3⟩
  have hs1 := koszul_span_extract f hf hf0 u1 u2 koszulV1_a koszulV1_b koszulV1_c
    (isPoly3_mono 0 1 0 (by omega) (by omega) (by omega))
    (isPoly3_mono 1 0 0 (by omega) (by omega) (by omega)) rfl rfl h1
  have hs2 := koszul_span_extract f hf hf0 u1 u2 koszulV2_a koszulV2_b koszulV2_c
    (isPoly3_mono 0 0 1 (by omega) (by omega) (by omega))
    isPoly3_zero rfl rfl h2
  have hs3 := koszul_span_extract f hf hf0 u1 u2 koszulV3_a koszulV3_b koszulV3_c
    isPoly3_zero
    (isPoly3_mono 0 0 1 (by omega) (by omega) (by omega)) rfl rfl h3
  have hp1 : phi3 koszulV1_a koszulV1_b = (true, false, false) := rfl
  have hp2 : phi3 koszulV2_a koszulV2_b = (false, true, false) := rfl
  have hp3 : phi3 koszulV3_a koszulV3_b = (false, false, true) := rfl
  rw [hp1] at hs1
  rw [hp2] at hs2
  rw [hp3] at hs3
  exact not_all_basis_inSpan2 (phi3 u1.a u1.b) (phi3 u2.a u2.b) ⟨hs1, hs2, hs3⟩

end OMA.P_mo_484404

theorem OMA.solution : type_of% @OMA.S_mo_484404.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro X Y f hIso V0 r s
    refine ⟨?_, ?_, ?_⟩
    · intro E hE
      exact OMA.P_mo_484404.pushforward_iso_free f hIso V0 r E hE
    · intro φ ψ hEq
      exact OMA.P_mo_484404.pullbackFreeHom_inj f hIso V0 r s φ ψ hEq
    · intro ψ
      exact OMA.P_mo_484404.pullbackFreeHom_surj f hIso V0 r s ψ
  · refine ⟨?_, ?_, ?_⟩
    · intro a b c
      refine ⟨OMA.P_mo_484404.l3Add_assoc a b c,
              OMA.P_mo_484404.l3Add_comm a b,
              OMA.P_mo_484404.l3Add_self a,
              OMA.P_mo_484404.l3Mul_comm a b,
              OMA.P_mo_484404.l3Mul_assoc a b c,
              OMA.P_mo_484404.l3Mul_one_left a,
              OMA.P_mo_484404.l3Mul_left_distrib a b c⟩
    · exact OMA.P_mo_484404.hartogs_2d
    · exact OMA.P_mo_484404.hartogs_3d
  · refine ⟨OMA.P_mo_484404.syzygyTriv_X,
            OMA.P_mo_484404.syzygyTriv_Y,
            OMA.P_mo_484404.syzygyTriv_Z, ?_, ?_, ?_⟩
    · intro sx sy sz hab hbb hcb hay hby hcy
      exact ⟨OMA.P_mo_484404.hartogs_3d sx.a sy.a sz.a sx.ha sy.ha sz.ha hab hay,
             OMA.P_mo_484404.hartogs_3d sx.b sy.b sz.b sx.hb sy.hb sz.hb hbb hby,
             OMA.P_mo_484404.hartogs_3d sx.c sy.c sz.c sx.hc sy.hc sz.hc hcb hcy⟩
    · refine ⟨OMA.P_mo_484404.isPoly3_mono 0 1 0 (by omega) (by omega) (by omega),
              OMA.P_mo_484404.isPoly3_mono 1 0 0 (by omega) (by omega) (by omega),
              OMA.P_mo_484404.isPoly3_zero,
              fun i j k => by
                rw [OMA.P_mo_484404.l3Add_coeff, OMA.P_mo_484404.l3Add_coeff,
                  OMA.P_mo_484404.l3Mul_varX, OMA.P_mo_484404.l3Mul_varY,
                  OMA.P_mo_484404.l3Mul_varZ]
                change xor (decide (i - 1 = 0 ∧ j = 1 ∧ k = 0))
                  (xor (decide (i = 1 ∧ j - 1 = 0 ∧ k = 0)) false) = false
                have h1 : (i - 1 = 0 ∧ j = 1 ∧ k = 0) ↔ (i = 1 ∧ j = 1 ∧ k = 0) := by omega
                have h2 : (i = 1 ∧ j - 1 = 0 ∧ k = 0) ↔ (i = 1 ∧ j = 1 ∧ k = 0) := by omega
                simp [h1, h2],
              OMA.P_mo_484404.isPoly3_mono 0 0 1 (by omega) (by omega) (by omega),
              OMA.P_mo_484404.isPoly3_zero,
              OMA.P_mo_484404.isPoly3_mono 1 0 0 (by omega) (by omega) (by omega),
              fun i j k => by
                rw [OMA.P_mo_484404.l3Add_coeff, OMA.P_mo_484404.l3Add_coeff,
                  OMA.P_mo_484404.l3Mul_varX, OMA.P_mo_484404.l3Mul_varY,
                  OMA.P_mo_484404.l3Mul_varZ]
                change xor (decide (i - 1 = 0 ∧ j = 0 ∧ k = 1))
                  (xor false (decide (i = 1 ∧ j = 0 ∧ k - 1 = 0))) = false
                have h1 : (i - 1 = 0 ∧ j = 0 ∧ k = 1) ↔ (i = 1 ∧ j = 0 ∧ k = 1) := by omega
                have h2 : (i = 1 ∧ j = 0 ∧ k - 1 = 0) ↔ (i = 1 ∧ j = 0 ∧ k = 1) := by omega
                simp [h1, h2],
              OMA.P_mo_484404.isPoly3_zero,
              OMA.P_mo_484404.isPoly3_mono 0 0 1 (by omega) (by omega) (by omega),
              OMA.P_mo_484404.isPoly3_mono 0 1 0 (by omega) (by omega) (by omega),
              fun i j k => by
                rw [OMA.P_mo_484404.l3Add_coeff, OMA.P_mo_484404.l3Add_coeff,
                  OMA.P_mo_484404.l3Mul_varX, OMA.P_mo_484404.l3Mul_varY,
                  OMA.P_mo_484404.l3Mul_varZ]
                change xor false (xor (decide (i = 0 ∧ j - 1 = 0 ∧ k = 1))
                  (decide (i = 0 ∧ j = 1 ∧ k - 1 = 0))) = false
                have h1 : (i = 0 ∧ j - 1 = 0 ∧ k = 1) ↔ (i = 0 ∧ j = 1 ∧ k = 1) := by omega
                have h2 : (i = 0 ∧ j = 1 ∧ k - 1 = 0) ↔ (i = 0 ∧ j = 1 ∧ k = 1) := by omega
                simp [h1, h2]⟩
    · exact OMA.P_mo_484404.koszul_obstruction
