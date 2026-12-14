import OMAStatements.S_mo_25952
import Mathlib

open OMA.S_mo_25952

namespace OMA.P_mo_25952

variable {C : AbelianVarietyCategory} {W X Y Z : C.Obj}

instance homGroup (C : AbelianVarietyCategory) (X Y : C.Obj) : AddCommGroup (C.Hom X Y) where
  add := C.add
  zero := C.zero
  neg := C.neg
  nsmul := natSMul C.add C.zero
  zsmul := intSMul C.add C.zero C.neg
  add_assoc := C.add_assoc
  add_comm := C.add_comm
  zero_add := C.zero_add
  add_zero f := (C.add_comm f C.zero).trans (C.zero_add f)
  neg_add_cancel f := (C.add_comm (C.neg f) f).trans (C.add_neg f)

@[simp] lemma add_eq (x y : C.Hom X Y) : C.add x y = x + y := rfl
@[simp] lemma zero_eq : (C.zero : C.Hom X Y) = 0 := rfl
@[simp] lemma neg_eq (x : C.Hom X Y) : C.neg x = -x := rfl
@[simp] lemma nat_eq (n : ℕ) (x : C.Hom X Y) : natSMul C.add C.zero n x = n • x := rfl
@[simp] lemma int_eq (n : ℤ) (x : C.Hom X Y) : intSMul C.add C.zero C.neg n x = n • x := rfl

instance homTorsion (C : AbelianVarietyCategory) (X Y : C.Obj) : IsAddTorsionFree (C.Hom X Y) where
  nsmul_right_injective n hn x y h := by
    change n • x = n • y at h
    apply sub_eq_zero.mp
    apply C.hom_torsion_free n (Nat.pos_of_ne_zero hn)
    change n • (x - y) = 0
    rw [nsmul_sub, h, sub_self]

def post (g : C.Hom Y Z) : C.Hom X Y →+ C.Hom X Z where
  toFun := C.comp g
  map_zero' := C.comp_zero g
  map_add' := C.comp_add g
def pre (f : C.Hom X Y) : C.Hom Y Z →+ C.Hom X Z where
  toFun := fun g => C.comp g f
  map_zero' := C.zero_comp f
  map_add' := fun g h => C.add_comp g h f
def dualH : C.Hom X Y →+ C.Hom (C.dual Y) (C.dual X) where
  toFun := C.dualMap
  map_add' := C.dualMap_add
  map_zero' := by
    have h := C.dualMap_add (C.zero : C.Hom X Y) C.zero
    change C.dualMap (0 + 0) = C.dualMap 0 + C.dualMap 0 at h
    have h' : C.dualMap (0 : C.Hom X Y) + C.dualMap 0 = C.dualMap 0 + 0 := by
      simpa only [zero_add, add_zero] using h.symm
    exact add_left_cancel h'

@[simp] lemma ca (g : C.Hom Y Z) (f h : C.Hom X Y) : C.comp g (f+h) = C.comp g f + C.comp g h := (post g).map_add f h
@[simp] lemma ac (g h : C.Hom Y Z) (f : C.Hom X Y) : C.comp (g+h) f = C.comp g f + C.comp h f := (pre f).map_add g h
@[simp] lemma cz (g : C.Hom Y Z) : C.comp g (0 : C.Hom X Y) = 0 := (post g).map_zero
@[simp] lemma zc (f : C.Hom X Y) : C.comp (0 : C.Hom Y Z) f = 0 := (pre f).map_zero
@[simp] lemma cn (g : C.Hom Y Z) (f : C.Hom X Y) : C.comp g (-f) = -C.comp g f := (post g).map_neg f
@[simp] lemma nc (g : C.Hom Y Z) (f : C.Hom X Y) : C.comp (-g) f = -C.comp g f := (pre f).map_neg g
@[simp] lemma cs (g : C.Hom Y Z) (n : ℤ) (f : C.Hom X Y) : C.comp g (n • f) = n • C.comp g f := (post g).map_zsmul n f
@[simp] lemma sc (g : C.Hom Y Z) (n : ℤ) (f : C.Hom X Y) : C.comp (n • g) f = n • C.comp g f := (pre f).map_zsmul n g
@[simp] lemma da (f g : C.Hom X Y) : C.dualMap (f+g) = C.dualMap f + C.dualMap g := (dualH (C := C)).map_add f g
@[simp] lemma dz : C.dualMap (0 : C.Hom X Y) = 0 := (dualH (C := C)).map_zero
@[simp] lemma dn (f : C.Hom X Y) : C.dualMap (-f) = -C.dualMap f := (dualH (C := C)).map_neg f
@[simp] lemma ds (n : ℤ) (f : C.Hom X Y) : C.dualMap (n • f) = n • C.dualMap f := (dualH (C := C)).map_zsmul n f

lemma mat_ext {p q : DualPairMatrix C X Y} (h11 : p.a11 = q.a11) (h12 : p.a12 = q.a12)
    (h21 : p.a21 = q.a21) (h22 : p.a22 = q.a22) : p = q := by cases p; cases q; simp_all

lemma mat_assoc (h : DualPairMatrix C Y Z) (g : DualPairMatrix C X Y) (f : DualPairMatrix C W X) :
    (h.comp g).comp f = h.comp (g.comp f) := by
  apply mat_ext <;> simp [DualPairMatrix.comp, C.comp_assoc] <;> abel

@[simp] lemma mat_id_left (f : DualPairMatrix C X Y) : (DualPairMatrix.id C Y).comp f = f := by
  apply mat_ext <;> simp [DualPairMatrix.comp, DualPairMatrix.id, C.id_comp]
@[simp] lemma mat_id_right (f : DualPairMatrix C X Y) : f.comp (DualPairMatrix.id C X) = f := by
  apply mat_ext <;> simp [DualPairMatrix.comp, DualPairMatrix.id, C.comp_id]

def lift (m : DualPairMatrix C X Y) : C.Hom (C.prod X (C.dual X)) (C.prod Y (C.dual Y)) :=
  C.comp C.inl (C.comp m.a11 C.fst + C.comp m.a12 C.snd) +
  C.comp C.inr (C.comp m.a21 C.fst + C.comp m.a22 C.snd)

@[simp] lemma lift_id (X : C.Obj) : lift (DualPairMatrix.id C X) = C.id (C.prod X (C.dual X)) := by
  simpa [lift, DualPairMatrix.id, C.id_comp] using C.biproduct_id (X := X) (Y := C.dual X)

lemma fst_lift (f : DualPairMatrix C X Y) : C.comp C.fst (lift f) =
    C.comp f.a11 C.fst + C.comp f.a12 C.snd := by
  simp only [lift, ca, ← C.comp_assoc, C.fst_inl, C.fst_inr, C.id_comp, C.zero_comp, zc, zero_eq, zero_add, add_zero]

lemma snd_lift (f : DualPairMatrix C X Y) : C.comp C.snd (lift f) =
    C.comp f.a21 C.fst + C.comp f.a22 C.snd := by
  simp only [lift, ca, ← C.comp_assoc, C.snd_inl, C.snd_inr, C.id_comp, C.zero_comp, zc, zero_eq, zero_add, add_zero]

lemma lift_comp (g : DualPairMatrix C Y Z) (f : DualPairMatrix C X Y) : lift (g.comp f) = C.comp (lift g) (lift f) := by
  change lift (g.comp f) = C.comp (C.comp C.inl (C.comp g.a11 C.fst + C.comp g.a12 C.snd) +
    C.comp C.inr (C.comp g.a21 C.fst + C.comp g.a22 C.snd)) (lift f)
  simp only [ac, ca, C.comp_assoc, fst_lift, snd_lift]
  simp only [lift, DualPairMatrix.comp, add_eq, ca, ac, C.comp_assoc]
  abel

lemma dim_eq_of_iso (f : SymplecticIso C X Y) : C.dim (C.dual X) = C.dim Y := by
  have h := C.dim_iso (lift f.mat) (lift f.mat.dagger) (by rw [← lift_comp, f.left_inv, lift_id]) (by rw [← lift_comp, f.right_inv, lift_id])
  rw [C.dim_prod, C.dim_prod, C.dim_dual, C.dim_dual] at h
  rw [C.dim_dual]
  omega

lemma psi_symm {lam : C.Hom X (C.dual X)} {psi : C.Hom (C.dual X) X} {n : ℕ}
    (hn : 0 < n) (hl : C.comp (C.dualMap lam) (C.bidual X) = lam)
    (h1 : C.comp psi lam = (n : ℤ) • C.id X)
    (h2 : C.comp lam psi = (n : ℤ) • C.id (C.dual X)) : C.dualMap psi = C.comp (C.bidual X) psi := by
  have h := congrArg (fun x => C.comp (C.dualMap x) (C.bidual X)) h2
  simp only [C.dualMap_comp, C.comp_assoc, hl, ds, C.dualMap_id, sc, C.id_comp] at h
  have hh := congrArg (fun x => C.comp x psi) h
  simp only [C.comp_assoc, h2, cs, sc, C.comp_id, C.id_comp] at hh
  exact (zsmul_right_inj (by omega : (n : ℤ) ≠ 0)).mp hh

lemma fin_eq {n : ℕ} (f : Fin n → C.Hom X Y) : finSum C.add C.zero f = ∑ i, f i := by
  induction n with
  | zero => simp [finSum]
  | succ n ih => rw [finSum, add_eq, ih, Fin.sum_univ_castSucc]

lemma exists_good (f : SymplecticIso C X Y) (lam : C.Hom X (C.dual X)) (psi : C.Hom (C.dual X) X)
    (n : ℕ) (hn : 0 < n) (hpol : C.IsPolarization lam)
    (h1 : C.comp psi lam = n • C.id X) (h2 : C.comp lam psi = n • C.id (C.dual X))
    (hs : C.dualMap psi = C.comp (C.bidual X) psi) :
    ∃ k : ℕ, 0 < k ∧ IsIsogeny C (C.comp f.mat.a11 ((k : ℤ) • psi) + f.mat.a12) := by
  classical
  by_contra! hbad
  obtain ⟨D, hD⟩ := C.hom_fin_rank (C.dual X) (C.dual X)
  let k : Fin (D+1) → ℤ := fun i => (i.val : ℤ) + 1
  have hw (i : Fin (D+1)) : ∃ w : C.Hom (C.dual X) (C.dual X), w ≠ 0 ∧
      C.comp (C.comp f.mat.a11 (k i • psi) + f.mat.a12) w = 0 := by
    apply C.poincare_kernel_witness _ (dim_eq_of_iso f)
    change ¬ IsIsogeny C (C.comp f.mat.a11 (k i • psi) + f.mat.a12)
    simpa only [k, Int.natCast_add, Int.natCast_one] using hbad (i.val+1) (by omega)
  choose w hwne hwker using hw
  let v (i : Fin (D+1)) := C.comp f.mat.a21 (C.comp (k i • psi) (w i)) + C.comp f.mat.a22 (w i)
  have hinv (i : Fin (D+1)) : C.comp f.mat.dagger.a12 (v i) = C.comp (k i • psi) (w i) ∧
      C.comp f.mat.dagger.a22 (v i) = w i := by
    let T : DualPairMatrix C X X := ⟨0, C.comp (k i • psi) (w i), 0, w i⟩
    have hz : (f.mat.comp T).a12 = 0 := by
      simpa only [DualPairMatrix.comp, T, add_eq, ac, C.comp_assoc] using hwker i
    have hv : (f.mat.comp T).a22 = v i := rfl
    have heq : f.mat.dagger.comp (f.mat.comp T) = T := by
      rw [← mat_assoc, f.left_inv, mat_id_left]
    have h12 : C.add (C.comp f.mat.dagger.a11 (f.mat.comp T).a12)
        (C.comp f.mat.dagger.a12 (f.mat.comp T).a22) = T.a12 := congrArg DualPairMatrix.a12 heq
    have h22 : C.add (C.comp f.mat.dagger.a21 (f.mat.comp T).a12)
        (C.comp f.mat.dagger.a22 (f.mat.comp T).a22) = T.a22 := congrArg DualPairMatrix.a22 heq
    exact ⟨by simpa only [hz, hv, add_eq, cz, zero_add, T] using h12,
           by simpa only [hz, hv, add_eq, cz, zero_add, T] using h22⟩
  let P (i j : Fin (D+1)) := C.comp (C.dualMap (w i)) (C.comp (C.bidual X) (C.comp psi (w j)))
  have orth (i j : Fin (D+1)) (hij : i ≠ j) : P i j = 0 := by
    have hb : -C.comp (C.dualMap f.mat.a12) (v j) =
        k j • C.comp (C.bidual X) (C.comp psi (w j)) := by
      have h := congrArg (C.comp (C.bidual X)) (hinv j).1
      simpa only [DualPairMatrix.dagger, neg_eq, nc, cn, sc, cs, ← C.comp_assoc,
        C.bidual_inv_right, C.id_comp] using h
    have hj := congrArg (C.comp (C.dualMap (w i))) hb
    simp only [cn, cs] at hj
    change -C.comp (C.dualMap (w i)) (C.comp (C.dualMap f.mat.a12) (v j)) = k j • P i j at hj
    have hv : C.comp (C.dualMap f.mat.a11) (v j) = w j := (hinv j).2
    have hi := congrArg (fun x => C.comp (C.dualMap x) (v j)) (hwker i)
    simp only [ac, ca, sc, cs, da, ds, C.dualMap_comp, C.comp_assoc, hs, hv, dz, zc] at hi
    change k i • P i j + C.comp (C.dualMap (w i)) (C.comp (C.dualMap f.mat.a12) (v j)) = 0 at hi
    have hi' : k i • P i j = k j • P i j := (eq_neg_of_add_eq_zero_left hi).trans hj
    have hk : k i - k j ≠ 0 := by
      intro e
      apply hij
      apply Fin.ext
      dsimp [k] at e
      omega
    apply (IsAddTorsionFree.zsmul_eq_zero_iff_right hk).mp
    rw [sub_smul, hi', sub_self]
  obtain ⟨c, ⟨i, hi⟩, hsum⟩ := hD w
  change finSum C.add C.zero (fun j => c j • w j) = 0 at hsum
  rw [fin_eq] at hsum
  let L : C.Hom (C.dual X) (C.dual X) →+ C.Hom (C.dual X) (C.dual (C.dual X)) :=
    (post (C.dualMap (w i))).comp ((post (C.bidual X)).comp (post psi))
  have hL := congrArg L hsum
  rw [map_sum, map_zero] at hL
  have hsingle : c i • P i i = 0 := by
    rw [Finset.sum_eq_single i] at hL
    · simpa [L, P, post] using hL
    · intro j hj hji
      rw [map_zsmul]
      have hzero : L (w j) = 0 := by simpa [L, P, post] using orth i j hji.symm
      rw [hzero, smul_zero]
    · simp
  have hii := (IsAddTorsionFree.zsmul_eq_zero_iff_right hi).mp hsingle
  have hp := C.pol_rosati_pos hpol hpol hn h1 h2 (w i) (hwne i)
  change 0 < C.tr (C.comp lam (C.comp (C.bidualInv X) (P i i))) at hp
  rw [hii] at hp
  simp at hp
  have ht := C.tr_add (C.zero : C.Hom (C.dual X) (C.dual X)) C.zero
  simp at ht
  omega

def shear (s : C.Hom (C.dual X) X) : DualPairMatrix C X X := ⟨C.id X, s, 0, C.id (C.dual X)⟩

lemma shear_prod (s t : C.Hom (C.dual X) X) : (shear s).comp (shear t) = shear (s+t) := by
  apply mat_ext <;> simp [shear, DualPairMatrix.comp, C.comp_id, C.id_comp, add_comm]

lemma shear_zero : shear (0 : C.Hom (C.dual X) X) = DualPairMatrix.id C X := rfl

lemma shear_dag (s : C.Hom (C.dual X) X) (hs : C.comp (C.bidualInv X) (C.dualMap s) = s) :
    (shear s).dagger = shear (-s) := by
  apply mat_ext <;> simp [shear, DualPairMatrix.dagger, C.dualMap_id, ← C.comp_assoc, C.comp_id, C.bidual_inv_left, hs]

lemma dag_shear (m : DualPairMatrix C X Y) (s : C.Hom (C.dual X) X)
    (hs : C.comp (C.bidualInv X) (C.dualMap s) = s) :
    (m.comp (shear s)).dagger = (shear (-s)).comp m.dagger := by
  apply mat_ext <;> simp [shear, DualPairMatrix.comp, DualPairMatrix.dagger, C.comp_id, C.id_comp, C.dualMap_comp, ← C.comp_assoc, hs] <;> abel

end OMA.P_mo_25952

open OMA.P_mo_25952

theorem OMA.solution : type_of% @OMA.S_mo_25952.main := by
  intro C A B f
  obtain ⟨lam, hp⟩ := C.exists_polarization A
  obtain ⟨n, hn, psi, h1, h2⟩ := C.pol_isIsogeny hp
  have h1z : C.comp psi lam = (n : ℤ) • C.id A := h1
  have h2z : C.comp lam psi = (n : ℤ) • C.id (C.dual A) := h2
  have hs := psi_symm hn (C.pol_symm hp) h1z h2z
  obtain ⟨k, hk, hgood⟩ := exists_good f lam psi n hn hp h1 h2 hs
  let s : C.Hom (C.dual A) A := (k : ℤ) • psi
  have hsym : C.comp (C.bidualInv A) (C.dualMap s) = s := by
    simp only [s, ds, cs, hs, ← C.comp_assoc, C.bidual_inv_left, C.id_comp]
  have hsym' : C.comp (C.bidualInv A) (C.dualMap (-s)) = -s := by simp [hsym]
  have hleft : (shear (-s)).comp (shear s) = DualPairMatrix.id C A := by rw [shear_prod, neg_add_cancel, shear_zero]
  have hright : (shear s).comp (shear (-s)) = DualPairMatrix.id C A := by rw [shear_prod, add_neg_cancel, shear_zero]
  let f2 : SymplecticIso C A A := ⟨shear (-s), by rw [shear_dag _ hsym', neg_neg, hright], by rw [shear_dag _ hsym', neg_neg, hleft]⟩
  let f1 : SymplecticIso C A B := ⟨f.mat.comp (shear s), by
    rw [dag_shear _ _ hsym, mat_assoc, ← mat_assoc f.mat.dagger f.mat, f.left_inv, mat_id_left, hleft], by
    rw [dag_shear _ _ hsym, mat_assoc, ← mat_assoc (shear s) (shear (-s)), hright, mat_id_left, f.right_inv]⟩
  refine ⟨f1, f2, ?_, ?_, ?_⟩
  · change (f.mat.comp (shear s)).comp (shear (-s)) = f.mat
    rw [mat_assoc, hright, mat_id_right]
  · simpa [f1, shear, DualPairMatrix.comp, C.comp_id, s] using hgood
  · change IsIsogeny C (-s)
    refine ⟨k*n, Nat.mul_pos hk hn, -lam, ?_, ?_⟩
    · change C.comp (-lam) (-s) = (↑(k*n) : ℤ) • C.id (C.dual A)
      simp only [s, nc, cn, neg_neg, cs, h2z, smul_neg, neg_neg, smul_smul, Int.natCast_mul]
    · change C.comp (-s) (-lam) = (↑(k*n) : ℤ) • C.id A
      simp only [s, nc, cn, neg_neg, sc, h1z, smul_smul, Int.natCast_mul]
