import OMAStatements.S_mo_408349

noncomputable section
open Matrix
open scoped Matrix
namespace OMA.S_mo_408349

theorem zero_size {h : Bool} (A : Object h) (hA : A.size = 0) : A = empty h := by
  rcases A with ⟨n,M,hM⟩
  change n = 0 at hA
  subst n
  have hm : M = 0 := Subsingleton.elim _ _
  subst M
  rfl

theorem scalar_invariant {h : Bool} {a b : R} (e : equivalent (scalar h a) (scalar h b)) :
    a = b := by
  obtain ⟨_,P,Q,hPQ,_,_,he⟩ := e
  change Matrix (Fin 1) (Fin 1) R at P Q
  change P * Q = (1 : Matrix (Fin 1) (Fin 1) R) at hPQ
  change P * (Matrix.of (fun _ _ : Fin 1 => b)) * Q = Matrix.of (fun _ _ : Fin 1 => a) at he
  have hu : P 0 0 * Q 0 0 = 1 := by
    simpa [Matrix.mul_apply,scalar] using congrArg (fun M : Matrix (Fin 1) (Fin 1) R => M 0 0) hPQ
  have hv : P 0 0 * b * Q 0 0 = a := by
    simpa [Matrix.mul_apply,scalar] using congrArg (fun M : Matrix (Fin 1) (Fin 1) R => M 0 0) he
  calc
    a = P 0 0 * b * Q 0 0 := hv.symm
    _ = b * (P 0 0 * Q 0 0) := by ring
    _ = b := by rw [hu,mul_one]

theorem block_scalar (h : Bool) (a b : R) :
    (block (scalar h a) (scalar h b)).mat = !![a,0;0,b] := by
  ext i j <;> fin_cases i <;> fin_cases j <;> rfl

theorem collision (h : Bool) :
    equivalent (block (scalar h (0,0)) (scalar h (1,1)))
      (block (scalar h (0,1)) (scalar h (1,0))) := by
  let P : Matrix (Fin 2) (Fin 2) R := !![(1,0),(0,1);(0,1),(1,0)]
  have hP : P * P = 1 := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [P,Matrix.mul_fin_two,Matrix.one_apply]
  have hstar : P = Pᴴ := by
    ext i j <;> fin_cases i <;> fin_cases j <;> simp [P,Matrix.conjTranspose_apply]
  refine ⟨rfl,P,P,hP,hP,fun _ => hstar,?_⟩
  rw [block_scalar,block_scalar]
  change P * (!![(0,1),0;0,(1,0)] : Matrix (Fin 2) (Fin 2) R) * P = !![(0,0),0;0,(1,1)]
  ext i j <;> fin_cases i <;> fin_cases j <;> norm_num [P,Matrix.mul_apply,Fin.sum_univ_two]

theorem nonfree (h : Bool) (I : Type*) : ¬ FreeLabels h I := by
  rintro ⟨f,onto,eqv,hzero,hblock⟩
  have singleton_label (r : R) : ∃ i : I, f (scalar h r) = {i} := by
    have nonzero : f (scalar h r) ≠ 0 := by
      intro hz
      have he := ((eqv _ _).mp (hz.trans hzero.symm)).1
      exact Nat.one_ne_zero he
    obtain ⟨i,hi⟩ := Multiset.exists_mem_of_ne_zero nonzero
    obtain ⟨s,hs⟩ := Multiset.exists_cons_of_mem hi
    obtain ⟨A,hA⟩ := onto ({i} : Multiset I)
    obtain ⟨B,hB⟩ := onto s
    have he : f (block A B) = f (scalar h r) := by
      rw [hblock,hA,hB,hs,Multiset.singleton_add]
    have dim := ((eqv _ _).mp he).1
    change A.size + B.size = 1 at dim
    have ha : A.size ≠ 0 := by
      intro hz
      rw [zero_size A hz,hzero] at hA
      simpa using hA
    have hb : B.size = 0 := by omega
    rw [zero_size B hb,hzero] at hB
    exact ⟨i,by simpa [←hB] using hs⟩
  obtain ⟨a,ha⟩ := singleton_label (0,0)
  obtain ⟨b,hb⟩ := singleton_label (1,1)
  obtain ⟨c,hc⟩ := singleton_label (0,1)
  obtain ⟨d,hd⟩ := singleton_label (1,0)
  have he := (eqv _ _).mpr (collision h)
  simp only [hblock,ha,hb,hc,hd] at he
  have ht : a ∈ ({c} : Multiset I) + {d} := by rw [←he]; simp
  have heither : a = c ∨ a = d := by simpa using ht
  rcases heither with h1 | h2
  · have t := scalar_invariant <| (eqv _ _).mp (ha.trans ((congrArg _ h1).trans hc.symm))
    have z : (0:ℝ) = 1 := congrArg Prod.snd t
    exact zero_ne_one z
  · have t := scalar_invariant <| (eqv _ _).mp (ha.trans ((congrArg _ h2).trans hd.symm))
    have z : (0:ℝ) = 1 := congrArg Prod.fst t
    exact zero_ne_one z

theorem full : IsArtinianRing R ∧ (∀ h : Bool, equivalent (block (scalar h (0,0)) (scalar h (1,1)))
    (block (scalar h (0,1)) (scalar h (1,0)))) ∧
    (∀ (I : Type*), ¬ FreeLabels false I) ∧ (∀ (I : Type*), ¬ FreeLabels true I) := by
  exact ⟨inferInstance,collision,nonfree false,nonfree true⟩

end OMA.S_mo_408349

theorem OMA.solution : type_of% @OMA.S_mo_408349.main := by
  exact OMA.S_mo_408349.full
