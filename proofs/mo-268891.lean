import OMAStatements.S_mo_268891
import Mathlib

-- Problem: mo-268891
-- Upstream: https://mathoverflow.net/questions/268891
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_268891
open OMA.S_mo_268891

instance iA (D : DioperadPreLie) : Add D.A := ⟨D.add⟩
instance iZ (D : DioperadPreLie) : Zero D.A := ⟨D.zero⟩
instance iN (D : DioperadPreLie) : Neg D.A := ⟨D.neg⟩

instance G (D : DioperadPreLie) : AddCommGroup D.A where
  add_assoc := D.add_assoc
  zero_add := D.zero_add
  add_zero := fun x => by show D.add x D.zero = x; rw [D.add_comm]; exact D.zero_add x
  neg_add_cancel := fun x => by show D.add (D.neg x) x = D.zero; rw [D.add_comm]; exact D.add_neg x
  add_comm := D.add_comm
  nsmul := nsmulRec
  zsmul := zsmulRec

section
variable (D : DioperadPreLie)

theorem hadd (x y : D.A) : D.add x y = x + y := rfl
theorem hneg (x : D.A) : D.neg x = -x := rfl
theorem hzero : D.zero = 0 := rfl

theorem comp_zero_left (y : D.A) : D.comp D.zero y = D.zero := by
  have h := D.comp_add_left D.zero D.zero y
  rw [D.zero_add] at h
  simp only [hadd, hzero] at h ⊢
  have : D.comp 0 y + D.comp 0 y - D.comp 0 y = D.comp 0 y - D.comp 0 y := by rw [← h]
  simpa using this

theorem comp_zero_right (x : D.A) : D.comp x D.zero = D.zero := by
  have h := D.comp_add_right x D.zero D.zero
  rw [D.zero_add] at h
  simp only [hadd, hzero] at h ⊢
  have : D.comp x 0 + D.comp x 0 - D.comp x 0 = D.comp x 0 - D.comp x 0 := by rw [← h]
  simpa using this

theorem comp_neg_left (x y : D.A) : D.comp (D.neg x) y = D.neg (D.comp x y) := by
  have h := D.comp_add_left x (D.neg x) y
  rw [D.add_neg, comp_zero_left] at h
  simp only [hadd, hzero, hneg] at h ⊢
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

theorem comp_neg_right (x y : D.A) : D.comp x (D.neg y) = D.neg (D.comp x y) := by
  have h := D.comp_add_right x y (D.neg y)
  rw [D.add_neg, comp_zero_right] at h
  simp only [hadd, hzero, hneg] at h ⊢
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

theorem sA (k : Nat) (x : D.A) : signAct D.neg k x = if Even k then x else -x := by
  unfold signAct
  simp only [Nat.even_iff]
  rfl

theorem comp_sA_left (k : Nat) (a b : D.A) :
    D.comp (signAct D.neg k a) b = signAct D.neg k (D.comp a b) := by
  unfold signAct; split_ifs
  · rfl
  · exact comp_neg_left D a b

theorem comp_sA_right (k : Nat) (a b : D.A) :
    D.comp a (signAct D.neg k b) = signAct D.neg k (D.comp a b) := by
  unfold signAct; split_ifs
  · rfl
  · exact comp_neg_right D a b

theorem elim (q r : Nat) (x y z : D.A) (hy : D.isHom q y) (hz : D.isHom r z) :
    D.comp (D.comp x y) z = D.add (D.comp x (D.comp y z))
      (signAct D.neg (q * r) (D.add (D.comp (D.comp x z) y) (D.neg (D.comp x (D.comp z y))))) := by
  rw [← D.preLie q r x y z hy hz]
  simp only [hadd, hneg]
  abel

theorem jacobi (p q r : Nat) (x y z : D.A) (hx : D.isHom p x) (hy : D.isHom q y) (hz : D.isHom r z) :
    dioBracket D p (q + r) x (dioBracket D q r y z) =
      D.add (dioBracket D (p + q) r (dioBracket D p q x y) z)
            (signAct D.neg (p * q) (dioBracket D q (p + r) y (dioBracket D p r x z))) := by
  unfold dioBracket
  simp only [D.comp_add_left, D.comp_add_right, comp_neg_left, comp_neg_right, comp_sA_left,
    comp_sA_right]
  simp only [elim D q r x y z hy hz, elim D p r y x z hx hz, elim D p q z x y hx hy]
  by_cases hp : Even p <;> by_cases hq : Even q <;> by_cases hr : Even r <;>
  simp [sA, Nat.even_add, Nat.even_mul, hp, hq, hr, hadd, hneg] <;> abel

theorem sA_zero (k : Nat) : signAct D.neg k D.zero = D.zero := by
  rw [sA]; split_ifs
  · rfl
  · simp [hzero]

theorem sA_sA (k : Nat) (x : D.A) : signAct D.neg k (signAct D.neg k x) = x := by
  rw [sA, sA]; split_ifs <;> simp

theorem hom_sA (p k : Nat) (x : D.A) (hx : D.isHom p x) : D.isHom p (signAct D.neg k x) := by
  unfold signAct; split_ifs
  · exact hx
  · exact D.hom_neg p x hx

theorem hom_br (p q : Nat) (x y : D.A) (hx : D.isHom p x) (hy : D.isHom q y) :
    D.isHom (p + q) (dioBracket D p q x y) := by
  unfold dioBracket
  refine D.hom_add _ _ _ (D.comp_hom p q x y hx hy) (D.hom_neg _ _ (hom_sA D _ _ _ ?_))
  rw [Nat.add_comm]; exact D.comp_hom q p y x hy hx

theorem br_zero_left (p q : Nat) (y : D.A) : dioBracket D p q D.zero y = D.zero := by
  unfold dioBracket
  rw [comp_zero_left, comp_zero_right, sA_zero]
  simp [hadd, hneg, hzero]

theorem br_zero_right (p q : Nat) (x : D.A) : dioBracket D p q x D.zero = D.zero := by
  unfold dioBracket
  rw [comp_zero_left, comp_zero_right, sA_zero]
  simp [hadd, hneg, hzero]

theorem mcDiff_add_left (a b : D.A) (k : Nat) (x : D.A) :
    mcDiff D (D.add a b) k x = D.add (mcDiff D a k x) (mcDiff D b k x) := by
  unfold mcDiff dioBracket
  simp only [D.comp_add_left, D.comp_add_right]
  by_cases h : Even k <;> simp [sA, h, hadd, hneg] <;> abel

theorem mcDiff_add_right (a : D.A) (k : Nat) (x y : D.A) :
    mcDiff D a k (D.add x y) = D.add (mcDiff D a k x) (mcDiff D a k y) := by
  unfold mcDiff dioBracket
  simp only [D.comp_add_left, D.comp_add_right]
  by_cases h : Even k <;> simp [sA, h, hadd, hneg] <;> abel

theorem mcDiff_sA_right (a : D.A) (k m : Nat) (x : D.A) :
    mcDiff D a k (signAct D.neg m x) = signAct D.neg m (mcDiff D a k x) := by
  unfold mcDiff dioBracket
  simp only [comp_sA_left, comp_sA_right]
  by_cases h : Even k <;> by_cases h' : Even m <;> simp [sA, h, h', hadd, hneg] <;> abel

theorem d2 (alpha : D.A) (h1 : D.isHom 1 alpha) (hα : D.comp alpha alpha = D.zero)
    (p : Nat) (x : D.A) (hx : D.isHom p x) :
    mcDiff D alpha (1 + p) (mcDiff D alpha p x) = D.zero := by
  have J := jacobi D 1 1 p alpha alpha x h1 h1 hx
  have h0 : dioBracket D 1 1 alpha alpha = D.zero := by
    unfold dioBracket; rw [hα, sA_zero]; simp [hadd, hneg, hzero]
  rw [h0, br_zero_left] at J
  unfold mcDiff
  apply D.two_torsion_free
  simp only [hadd, hzero, sA] at J ⊢
  norm_num at J
  rw [eq_neg_iff_add_eq_zero] at J
  exact J

theorem leib (alpha : D.A) (h1 : D.isHom 1 alpha)
    (p q : Nat) (x y : D.A) (hx : D.isHom p x) (hy : D.isHom q y) :
    mcDiff D alpha (p + q) (dioBracket D p q x y) =
      D.add (dioBracket D (1 + p) q (mcDiff D alpha p x) y)
            (signAct D.neg p (dioBracket D p (1 + q) x (mcDiff D alpha q y))) := by
  have J := jacobi D 1 p q alpha x y h1 hx hy
  rw [Nat.one_mul] at J
  exact J

abbrev M2 := Matrix (Fin 2) (Fin 2) ℤ

theorem m_ne : (!![0, 1; 0, 0] : M2) ≠ 0 := by
  intro h
  have := congrFun (congrFun h 0) 1
  simp at this

theorem m_sq1 : (!![0, 1; 0, 0] : M2) * !![0, 1; 0, 0] = 0 := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two]

theorem m_sq2 : (!![0, 0; 1, 0] : M2) * !![0, 0; 1, 0] = 0 := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two]

theorem m_br1 : (!![0, 1; 0, 0] : M2) * !![0, 1; 0, 0] +
    -(signAct Neg.neg (1 * 1) ((!![0, 1; 0, 0] : M2) * !![0, 1; 0, 0])) = 0 := by
  unfold signAct
  refine Matrix.ext fun i j => ?_
  rw [Matrix.add_apply, Matrix.neg_apply, if_neg (by norm_num), Matrix.neg_apply, Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two]

theorem m_df : (!![0, 1; 0, 0] : M2) * !![1, 0; 0, 0] +
    -(signAct Neg.neg (1 * 0) ((!![1, 0; 0, 0] : M2) * !![0, 1; 0, 0])) ≠ 0 := by
  unfold signAct
  intro h
  have := congrFun (congrFun h 0) 1
  rw [Matrix.add_apply, Matrix.neg_apply, if_pos (by norm_num), Matrix.mul_apply, Matrix.mul_apply] at this
  simp [Fin.sum_univ_two] at this

theorem m_br2 : (!![0, 1; 0, 0] : M2) * !![0, 0; 1, 0] +
    -(signAct Neg.neg (1 * 1) ((!![0, 0; 1, 0] : M2) * !![0, 1; 0, 0])) ≠ 0 := by
  unfold signAct
  intro h
  have := congrFun (congrFun h 0) 0
  rw [Matrix.add_apply, Matrix.neg_apply, if_neg (by norm_num), Matrix.neg_apply, Matrix.mul_apply, Matrix.mul_apply] at this
  simp [Fin.sum_univ_two] at this

theorem m_sum : ((!![0, 1; 0, 0] : M2) + !![0, 0; 1, 0]) * ((!![0, 1; 0, 0] : M2) + !![0, 0; 1, 0]) ≠ 0 := by
  intro h
  have := congrFun (congrFun h 0) 0
  rw [Matrix.mul_apply] at this
  simp [Fin.sum_univ_two] at this

def W : DioperadPreLie where
  A := Matrix (Fin 2) (Fin 2) ℤ
  zero := 0
  add := (· + ·)
  neg := (- ·)
  isHom := fun _ _ => True
  isBiHom := fun _ _ _ => True
  comp := (· * ·)
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_neg := add_neg_cancel
  two_torsion_free := fun x h => by
    ext i j
    have := congrFun (congrFun h i) j
    simp only [Matrix.add_apply, Matrix.zero_apply] at this
    simp only [Matrix.zero_apply]
    omega
  hom_zero := fun _ => trivial
  hom_add := fun _ _ _ _ _ => trivial
  hom_neg := fun _ _ _ => trivial
  bihom_to_hom := fun _ _ _ _ => trivial
  comp_add_left := fun a b c => add_mul a b c
  comp_add_right := fun a b c => mul_add a b c
  comp_hom := fun _ _ _ _ _ _ => trivial
  comp_bihom := fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  preLie := fun q r x y z _ _ => by
    simp only [mul_assoc, add_neg_cancel]
    unfold signAct; split_ifs <;> simp

end
end OMA.Aux_mo_268891

theorem OMA.solution : type_of% @OMA.S_mo_268891.main := by
  open OMA.S_mo_268891 OMA.Aux_mo_268891 in
  refine ⟨?_, fun D p q r x y z hx hy hz => jacobi D p q r x y z hx hy hz, ?_, ?_, ?_⟩
  · intro D p q x y
    unfold dioBracket
    rw [Nat.mul_comm q p]
    by_cases h : Even (p * q) <;> simp [sA, h, hadd, hneg]
    all_goals abel
  · intro D alpha h1 hα
    exact ⟨fun p x hx => d2 D alpha h1 hα p x hx, fun p q x y hx hy => leib D alpha h1 p q x y hx hy⟩
  · intro D mu delta hmu hdel hmm hdd hbr
    have hm1 : D.isHom 1 mu := D.bihom_to_hom 2 1 mu hmu
    have hd1 : D.isHom 1 delta := D.bihom_to_hom 1 2 delta hdel
    have hMC : D.comp (D.add mu delta) (D.add mu delta) = D.zero := by
      rw [D.comp_add_left, D.comp_add_right, D.comp_add_right, hmm, hdd]
      unfold dioBracket at hbr
      simp only [sA, hadd, hneg, hzero] at hbr ⊢
      norm_num at hbr
      rw [zero_add, add_zero]
      exact hbr
    have hα1 : D.isHom 1 (D.add mu delta) := D.hom_add 1 _ _ hm1 hd1
    refine ⟨hMC, fun p x hx => ⟨mcDiff_add_left D mu delta p x, ?_⟩, ?_, ?_⟩
    · have h := d2 D (D.add mu delta) hα1 hMC p x hx
      simp only [mcDiff_add_left, mcDiff_add_right, d2 D mu hm1 hmm p x hx,
        d2 D delta hd1 hdd p x hx] at h
      simp only [hadd, hzero, zero_add, add_zero] at h ⊢
      exact (add_comm _ _).trans h
    · intro p q x y hx hy cx cy
      unfold IsMcCocycle at *
      rw [leib D _ hα1 p q x y hx hy, cx, cy, br_zero_left, br_zero_right, sA_zero, D.zero_add]
    · rintro p q x y hx hy cx ⟨u, hu, hq, hdu⟩
      unfold IsMcCocycle at cx
      obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at hu hdu
      refine ⟨signAct D.neg p (dioBracket D p q' x u), ?_, by omega, ?_⟩
      · rw [show p + (q' + 1) - 1 = p + q' by omega]
        exact hom_sA D _ _ _ (hom_br D p q' x u hx hu)
      · rw [show p + (q' + 1) - 1 = p + q' by omega, mcDiff_sA_right, leib D _ hα1 p q' x u hx hu,
          cx, br_zero_left, hdu, D.zero_add, sA_sA, Nat.add_comm 1 q']
  · refine ⟨W, !![0, 1; 0, 0], !![0, 1; 0, 0], !![0, 0; 1, 0], !![1, 0; 0, 0],
      trivial, trivial, trivial, trivial, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact m_ne
    · exact m_ne
    · exact m_sq1
    · exact m_sq1
    · exact m_br1
    · exact m_df
    · exact m_sq2
    · exact m_br2
    · exact m_sum
