import OMAStatements.S_mo_237252
import Mathlib

open Matrix OMA.S_mo_237252

private def mat (a x t : ℚ) : Matrix (Fin 4) (Fin 4) ℚ := !![a,x,0,0;0,1,0,0;0,0,1,t;0,0,0,1]
private lemma mm (a x t b y s : ℚ) : mat a x t * mat b y s = mat (a*b) (x+a*y) (t+s) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mat, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
private lemma mone : mat 1 0 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [mat, Matrix.one_apply]
private def u (n : ℤ) (x : ℚ) : GL (Fin 4) ℚ where
  val := mat ((-1)^n) x n
  inv := mat ((-1)^(-n)) (-((-1)^(-n))*x) (-n)
  val_inv := by rw [mm]; simp [← mul_assoc, zpow_ne_zero n (show (-1:ℚ) ≠ 0 by norm_num), mone]
  inv_val := by rw [mm]; simp [zpow_ne_zero n (show (-1:ℚ) ≠ 0 by norm_num), mone]
private lemma um (n k : ℤ) (x y : ℚ) : u n x * u k y = u (n+k) (x+(-1)^n*y) := by
  apply Units.ext; change mat _ _ _ * mat _ _ _ = mat _ _ _; rw [mm]; simp [zpow_add₀ (show (-1:ℚ) ≠ 0 by norm_num)]
private def G : Subgroup (GL (Fin 4) ℚ) where
  carrier := {g | ∃ n x, u n x = g}
  one_mem' := ⟨0,0,Units.ext (by change mat _ _ _ = 1; simpa using mone)⟩
  mul_mem' := by rintro _ _ ⟨n,x,rfl⟩ ⟨k,y,rfl⟩; exact ⟨_,_,(um n k x y).symm⟩
  inv_mem' := by rintro _ ⟨n,x,rfl⟩; exact ⟨-n,_,Units.ext (by rfl)⟩
private def g (n : ℤ) (x : ℚ) : G := ⟨u n x, n,x,rfl⟩
private lemma gg (n k : ℤ) (x y : ℚ) : g n x * g k y = g (n+k) (x+(-1)^n*y) := Subtype.ext (um ..)
private def proj : G →* Multiplicative ℚ := MonoidHom.mk' (fun a => Multiplicative.ofAdd (a.val.val 2 3)) (by
  rintro ⟨_,n,x,rfl⟩ ⟨_,k,y,rfl⟩; change Multiplicative.ofAdd (((u n x * u k y).val) 2 3) = _; rw [um]; change ((n+k : ℤ) : ℚ) = n+k; push_cast; rfl)
private def tr (x : Multiplicative ℚ) : GL (Fin 4) ℚ := u 0 x.toAdd
private def transH : Multiplicative ℚ →* GL (Fin 4) ℚ := MonoidHom.mk' tr (by intro a b; unfold tr; rw [um]; simp)
private lemma tri (x : ℚ) : IsUpperUnitriangular (u 0 x).val := by
  intro i j h; fin_cases i <;> fin_cases j <;> norm_num [u,mat] at *
private lemma kn : IsUnip ℚ proj.ker := by
  refine ⟨4,G.subtype.comp proj.ker.subtype, Subtype.val_injective.comp Subtype.val_injective, ?_⟩
  rintro ⟨⟨_,n,x,rfl⟩,h⟩; change (n : ℚ) = 0 at h; have hn : n = 0 := by exact_mod_cast h
  subst n; exact tri x
private lemma qt : IsUnip ℚ (G ⧸ proj.ker) := by
  let e := QuotientGroup.quotientKerEquivRange proj
  refine ⟨4,transH.comp (proj.range.subtype.comp e.toMonoidHom), ?_, fun a => tri _⟩
  have ht : Function.Injective transH := by
    intro x y h
    exact congrArg (fun z : GL (Fin 4) ℚ => z.val 0 1) h
  intro x y h
  apply e.injective
  apply Subtype.ext
  apply ht
  exact h
private lemma uniqueSq {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℚ} (ha : IsUpperUnitriangular A) (hb : IsUpperUnitriangular B) (h : A*A=B*B) : A=B := by
  ext i j
  suffices aux : ∀ d : ℕ, ∀ i j : Fin m, j.val-i.val = d → A i j = B i j by exact aux _ i j rfl
  intro d; induction d using Nat.strong_induction_on with
  | h d ih =>
    intro i j hd
    by_cases le : j ≤ i
    · rw [ha i j le,hb i j le]
    have lt : i < j := lt_of_not_ge le
    have term (k : Fin m) : A i k*A k j-B i k*B k j = if k=i ∨ k=j then A i j-B i j else 0 := by
      by_cases hi : k=i
      · subst k; simp [ha i i le_rfl,hb i i le_rfl]
      by_cases hj : k=j
      · subst k; simp [ha j j le_rfl,hb j j le_rfl]
      simp only [hi,hj,or_self,if_false]
      by_cases ki : k < i
      · simp [ha i k ki.le,hb i k ki.le,Ne.symm hi]
      by_cases jk : j < k
      · simp [ha k j jk.le,hb k j jk.le,hj]
      have ik : i < k := lt_of_le_of_ne (le_of_not_gt ki) (Ne.symm hi)
      have kj : k < j := lt_of_le_of_ne (le_of_not_gt jk) hj
      rw [ih _ (by omega) i k rfl,ih _ (by omega) k j rfl,sub_self]
    have s := congrArg (fun M : Matrix (Fin m) (Fin m) ℚ => M i j) h
    simp only [Matrix.mul_apply] at s
    have z := sub_eq_zero.mpr s
    rw [← Finset.sum_sub_distrib] at z
    simp_rw [term] at z
    have split (k : Fin m) : (if k=i ∨ k=j then A i j-B i j else 0) = (if k=i then A i j-B i j else 0)+(if k=j then A i j-B i j else 0) := by split_ifs <;> simp_all
    simp_rw [split] at z
    simp [Finset.sum_add_distrib] at z
    linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_237252.main) := by
  intro h
  obtain ⟨m,f,hf,ht⟩ := h ℚ 4 (by decide) G proj.ker kn qt
  have sq : g 1 0 * g 1 0 = g 1 1 * g 1 1 := by rw [gg,gg]; norm_num
  have eq := congrArg f sq
  simp only [map_mul] at eq
  have he := hf (Units.ext (uniqueSq (ht _) (ht _) (congrArg Units.val eq)))
  have bad := congrArg (fun a : G => a.val.val 0 1) he
  norm_num [g,u,mat] at bad
