import OMAStatements.S_mo_285183
import Mathlib

open OMA.S_mo_285183

namespace OMA.P_mo_285183

lemma mk_eq (z w : ℂ) : ellMk z = ellMk w ↔ GaussianLattice (z-w) :=
  Quotient.eq

noncomputable def ellNeg : EllCurve → EllCurve :=
  Quotient.lift (fun z => ellMk (-z)) (by
    intro x y h
    apply (mk_eq _ _).2
    obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ := h
    refine ⟨⟨-m, ?_⟩, ⟨-n, ?_⟩⟩ <;>
      simp_all [Complex.sub_re, Complex.sub_im] <;> linarith)

noncomputable instance : AddCommGroup EllCurve where
  add := ellAdd
  zero := ellZero
  neg := ellNeg
  nsmul := ellNsmul
  zsmul := fun z x => match z with
    | Int.ofNat n => ellNsmul n x
    | Int.negSucc n => ellNeg (ellNsmul (n+1) x)
  add_assoc := by
    intro x y z
    induction x using Quotient.inductionOn
    induction y using Quotient.inductionOn
    induction z using Quotient.inductionOn
    exact congrArg ellMk (add_assoc _ _ _)
  zero_add := by
    intro x
    induction x using Quotient.inductionOn
    exact congrArg ellMk (zero_add _)
  add_zero := by
    intro x
    induction x using Quotient.inductionOn
    exact congrArg ellMk (add_zero _)
  add_comm := by
    intro x y
    induction x using Quotient.inductionOn
    induction y using Quotient.inductionOn
    exact congrArg ellMk (add_comm _ _)
  neg_add_cancel := by
    intro x
    induction x using Quotient.inductionOn
    exact congrArg ellMk (neg_add_cancel _)

@[simp] lemma mk_add (z w : ℂ) : ellMk z + ellMk w = ellMk (z+w) := rfl
@[simp] lemma mk_zero : ellMk 0 = 0 := rfl
lemma mk_nsmul (n : ℕ) (z : ℂ) : n • ellMk z = ellMk ((n : ℂ)*z) := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, ih, mk_add]; congr 1; push_cast; ring

lemma torsor {G X : Type} [AddGroup G] [Infinite G] [AddCommGroup X]
    (f : G →+ X) (hf : Function.Injective f) :
    let act := fun g x => x + f g
    FreeAddAction G X act ∧ Function.Injective (actionGraph act) ∧
    (∀ x y : X, OrbitRel act x y ↔ ∃ p : G × X, actionGraph act p = (x,y)) ∧
    (∀ x : X, Function.Bijective (fun n : G => (⟨act n x, ⟨n,rfl⟩⟩ : {y : X // OrbitRel act x y}))) ∧
    DiagonalNotQuasiCompact G X := by
  dsimp only
  refine ⟨⟨by simp, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro g h x
    change x + f (g+h) = (x+f h)+f g
    rw [map_add]; abel
  · intro g x h; apply hf; simpa using add_left_cancel (h.trans (add_zero x).symm)
  · rintro ⟨g,x⟩ ⟨h,y⟩ eq
    have hxy := congrArg Prod.fst eq
    change x = y at hxy
    subst y
    apply Prod.ext (hf (add_left_cancel (congrArg Prod.snd eq))) rfl
  · intro x y
    constructor
    · rintro ⟨g,rfl⟩; exact ⟨(g,x),rfl⟩
    · rintro ⟨⟨g,z⟩,h⟩
      have h1 := congrArg Prod.fst h
      change z = x at h1
      subst z
      exact ⟨g, congrArg Prod.snd h⟩
  · intro x
    refine ⟨fun g h eq => hf (add_left_cancel (congrArg Subtype.val eq)), ?_⟩
    rintro ⟨y,g,rfl⟩; exact ⟨g,rfl⟩
  · intro s
    obtain ⟨g,hg⟩ := Infinite.exists_notMem_finset s
    exact ⟨(g,0),hg⟩

lemma sqrt_kernel (r : ℝ) (hr : Irrational r) (n m : ℤ) (h : (n : ℝ)*r = m) : n = 0 := by
  by_contra hn
  exact (hr.intCast_mul hn).ne_int m h

noncomputable def affHom : ℤ →+ ℂ := Int.castAddHom ℂ

noncomputable def sqrtHom : ℤ →+ EllCurve where
  toFun n := ellMk ((n : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ))
  map_zero' := by simp
  map_add' := by intros; rw [mk_add]; congr 1; push_cast; ring

noncomputable def z2Hom : (ℤ × ℤ) →+ EllCurve where
  toFun v := ellMk ((v.1 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) +
    (v.2 : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) * Complex.I)
  map_zero' := by simp
  map_add' := by intros; rw [mk_add]; congr 1; simp only [Prod.fst_add, Prod.snd_add]; push_cast; ring

lemma sqrt_inj : Function.Injective sqrtHom := by
  intro x y h
  have ⟨⟨m,hm⟩,_⟩ := (mk_eq _ _).1 h
  have he : ((x-y : ℤ) : ℝ) * Real.sqrt 2 = m := by
    simp [Complex.sub_re, Complex.mul_re] at hm
    push_cast
    linarith
  have := sqrt_kernel _ irrational_sqrt_two _ _ he
  omega

lemma z2_inj : Function.Injective z2Hom := by
  intro x y h
  have ⟨⟨m,hm⟩,⟨n,hn⟩⟩ := (mk_eq _ _).1 h
  simp [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im] at hm hn
  have hx : ((x.1-y.1 : ℤ) : ℝ) * Real.sqrt 2 = m := by push_cast; linarith
  have hy : ((x.2-y.2 : ℤ) : ℝ) * Real.sqrt 3 = n := by push_cast; linarith
  have := sqrt_kernel _ irrational_sqrt_two _ _ hx
  have := sqrt_kernel _ (by norm_num : Irrational (Real.sqrt 3)) _ _ hy
  exact Prod.ext (by omega) (by omega)

noncomputable def torsionPt (i : Fin 4) : ℂ :=
  ⟨(i.val % 2 : ℕ) / 2, (i.val / 2 : ℕ) / 2⟩

lemma torsion_four : ∃ t : Fin 4 → EllCurve, Function.Injective t ∧ ∀ i, ellNsmul 2 (t i) = ellZero := by
  refine ⟨fun i => ellMk (torsionPt i), ?_, ?_⟩
  · intro i j h
    obtain ⟨⟨m,hm⟩,⟨n,hn⟩⟩ := (mk_eq _ _).1 h
    simp only [Complex.sub_re, Complex.sub_im, torsionPt] at hm hn
    have h1 : ((i.val % 2 : ℕ) : ℤ) - ((j.val % 2 : ℕ) : ℤ) = 2*m := by
      exact_mod_cast (show ((i.val % 2 : ℕ) : ℝ) - ((j.val % 2 : ℕ) : ℝ) = 2*(m : ℝ) by linarith)
    have h2 : ((i.val / 2 : ℕ) : ℤ) - ((j.val / 2 : ℕ) : ℤ) = 2*n := by
      exact_mod_cast (show ((i.val / 2 : ℕ) : ℝ) - ((j.val / 2 : ℕ) : ℝ) = 2*(n : ℝ) by linarith)
    apply Fin.ext
    omega
  · intro i
    change (2 : ℕ) • ellMk (torsionPt i) = ellMk 0
    rw [mk_nsmul,mk_eq]
    refine ⟨⟨Int.ofNat (i.val % 2), ?_⟩,⟨Int.ofNat (i.val / 2), ?_⟩⟩ <;>
      simp [torsionPt, Complex.mul_re, Complex.mul_im] <;> ring_nf <;> norm_cast

lemma p_eq_of_det (p q : ℂ × ℂ) (hp : p.1 ≠ 0 ∨ p.2 ≠ 0)
    (hq : q.1 ≠ 0 ∨ q.2 ≠ 0) (h : p.1*q.2-p.2*q.1 = 0) : P1Eq p q := by
  rcases hp with hp|hp
  · have he : q.2 = q.1/p.1*p.2 := by field_simp; linear_combination h
    have hn : q.1 ≠ 0 := by
      intro hz; rcases hq with hq|hq <;> simp_all
    exact ⟨q.1/p.1, div_ne_zero hn hp, by field_simp, he⟩
  · have he : q.1 = q.2/p.2*p.1 := by field_simp; linear_combination -h
    have hn : q.2 ≠ 0 := by
      intro hz; rcases hq with hq|hq <;> simp_all
    exact ⟨q.2/p.2, div_ne_zero hn hp, he, by field_simp⟩

lemma mob_nonzero (M : GL2C) (p : ℂ × ℂ) (hp : p.1 ≠ 0 ∨ p.2 ≠ 0) :
    (mobiusVec M p).1 ≠ 0 ∨ (mobiusVec M p).2 ≠ 0 := by
  by_contra! h
  simp only [mobiusVec] at h
  have h1 : (M.a*M.d-M.b*M.c)*p.1 = 0 := by
    linear_combination M.d*h.1-M.b*h.2
  have h2 : (M.a*M.d-M.b*M.c)*p.2 = 0 := by
    linear_combination M.a*h.2-M.c*h.1
  exact hp.elim (fun hp => mul_ne_zero M.det_ne_zero hp h1) (fun hp => mul_ne_zero M.det_ne_zero hp h2)

lemma fixed (M : GL2C) : ∃ p : ℂ × ℂ, (p.1 ≠ 0 ∨ p.2 ≠ 0) ∧ P1Eq p (mobiusVec M p) := by
  by_cases hc : M.c = 0
  · refine ⟨(1,0),by simp, p_eq_of_det _ _ (by simp) (mob_nonzero _ _ (by simp)) ?_⟩
    simp [mobiusVec,hc]
  · obtain ⟨x,hx⟩ := exists_quadratic_eq_zero (b := M.d-M.a) (c := -M.b) hc (IsAlgClosed.exists_eq_mul_self _)
    refine ⟨(x,1),by simp,p_eq_of_det _ _ (by simp) (mob_nonzero _ _ (by simp)) ?_⟩
    simp only [mobiusVec, Prod.fst, Prod.snd, mul_one, one_mul]
    linear_combination hx

lemma trace_eq (M : GL2C) (p q : ℂ × ℂ) (l k : ℂ)
    (h : p.1*q.2-p.2*q.1 ≠ 0)
    (hp : (mobiusVec M p).1 = l*p.1) (hp' : (mobiusVec M p).2 = l*p.2)
    (hq : (mobiusVec M q).1 = k*q.1) (hq' : (mobiusVec M q).2 = k*q.2) :
    l+k = M.a+M.d := by
  simp only [mobiusVec] at hp hp' hq hq'
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (l+k-(M.a+M.d))*(p.1*q.2-p.2*q.1) = 0 by
    linear_combination -q.2*hp + q.1*hp' + p.2*hq - p.1*hq')).resolve_right h

lemma rigidity (M : GL2C) (p q r : ℂ × ℂ)
    (hp : p.1 ≠ 0 ∨ p.2 ≠ 0) (hq : q.1 ≠ 0 ∨ q.2 ≠ 0) (hr : r.1 ≠ 0 ∨ r.2 ≠ 0)
    (hpq : ¬ P1Eq p q) (hpr : ¬ P1Eq p r) (hqr : ¬ P1Eq q r)
    (fp : P1Eq p (mobiusVec M p)) (fq : P1Eq q (mobiusVec M q))
    (fr : P1Eq r (mobiusVec M r)) :
    ∀ s : ℂ × ℂ, (s.1 ≠ 0 ∨ s.2 ≠ 0) → P1Eq s (mobiusVec M s) := by
  obtain ⟨l,hl,h1,h2⟩ := fp
  obtain ⟨k,hk,h3,h4⟩ := fq
  obtain ⟨j,hj,h5,h6⟩ := fr
  have dpq : p.1*q.2-p.2*q.1 ≠ 0 := fun h => hpq (p_eq_of_det _ _ hp hq h)
  have dpr : p.1*r.2-p.2*r.1 ≠ 0 := fun h => hpr (p_eq_of_det _ _ hp hr h)
  have dqr : q.1*r.2-q.2*r.1 ≠ 0 := fun h => hqr (p_eq_of_det _ _ hq hr h)
  have t1 := trace_eq _ _ _ _ _ dpq h1 h2 h3 h4
  have t2 := trace_eq _ _ _ _ _ dpr h1 h2 h5 h6
  have t3 := trace_eq _ _ _ _ _ dqr h3 h4 h5 h6
  have hkl : k = l := by linear_combination t3-t2
  subst k
  simp only [mobiusVec] at h1 h2 h3 h4
  have ha : M.a = l := sub_eq_zero.mp ((mul_eq_zero.mp (show (M.a-l)*(p.1*q.2-p.2*q.1) = 0 by linear_combination q.2*h1-p.2*h3)).resolve_right dpq)
  have hb : M.b = 0 := (mul_eq_zero.mp (show M.b*(p.1*q.2-p.2*q.1) = 0 by linear_combination p.1*h3-q.1*h1)).resolve_right dpq
  have hc : M.c = 0 := (mul_eq_zero.mp (show M.c*(p.1*q.2-p.2*q.1) = 0 by linear_combination q.2*h2-p.2*h4)).resolve_right dpq
  have hd : M.d = l := sub_eq_zero.mp ((mul_eq_zero.mp (show (M.d-l)*(p.1*q.2-p.2*q.1) = 0 by linear_combination p.1*h4-q.1*h2)).resolve_right dpq)
  intro s _
  exact ⟨l,hl,by simp [mobiusVec,ha,hb],by simp [mobiusVec,hc,hd]⟩

lemma finite_translation (S : Finset EllCurve) (a : EllCurve) (_ : S.Nonempty)
    (h : ∀ x ∈ S, ellAdd x a ∈ S) : ellNsmul S.card a = ellZero := by
  classical
  change ∀ x ∈ S, x+a ∈ S at h
  have inj : Function.Injective (fun x : EllCurve => x+a) := fun _ _ h => add_right_cancel h
  have he : S.image (fun x => x+a) = S := Finset.eq_of_subset_of_card_le
    (by simpa only [Finset.image_subset_iff] using h) (by rw [Finset.card_image_of_injective _ inj])
  have hs := congrArg (fun T : Finset EllCurve => T.sum id) he
  rw [Finset.sum_image (fun x _ y _ h => inj h)] at hs
  simp only [Function.comp_apply, id_eq, Finset.sum_add_distrib, Finset.sum_const] at hs
  change S.card • a = 0
  exact add_left_cancel (hs.trans (add_zero _).symm)

lemma torsion_rep (N : ℕ) (hN : 0 < N) (a : EllCurve) (ha : ellNsmul N a = ellZero) :
    ∃ j k : Fin N, a = ellMk (((j.val : ℂ) / (N : ℂ)) + ((k.val : ℂ) / (N : ℂ)) * Complex.I) := by
  induction a using Quotient.inductionOn with
  | _ z =>
    change N • ellMk z = ellMk 0 at ha
    rw [mk_nsmul,mk_eq] at ha
    obtain ⟨⟨m,hm⟩,⟨n,hn⟩⟩ := ha
    simp [Complex.mul_re,Complex.mul_im] at hm hn
    have hpos : (0 : ℤ) < N := by exact_mod_cast hN
    let j := m % (N : ℤ)
    let k := n % (N : ℤ)
    have hj : 0 ≤ j ∧ j < N := ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ hpos⟩
    have hk : 0 ≤ k ∧ k < N := ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ hpos⟩
    have ej : (j.toNat : ℤ) = j := Int.toNat_of_nonneg hj.1
    have ek : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk.1
    refine ⟨⟨j.toNat, by omega⟩,⟨k.toNat,by omega⟩,(mk_eq _ _).2 ?_⟩
    have hm' : (m : ℝ) = (N : ℝ)*(m / (N : ℤ) : ℤ) + j := by exact_mod_cast (Int.mul_ediv_add_emod m (N : ℤ)).symm
    have hn' : (n : ℝ) = (N : ℝ)*(n / (N : ℤ) : ℤ) + k := by exact_mod_cast (Int.mul_ediv_add_emod n (N : ℤ)).symm
    have ej' : (j.toNat : ℝ) = j := by exact_mod_cast ej
    have ek' : (k.toNat : ℝ) = k := by exact_mod_cast ek
    have hp : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    refine ⟨⟨m / (N : ℤ),?_⟩,⟨n / (N : ℤ),?_⟩⟩ <;>
      simp [Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,ej',ek'] <;>
      field_simp <;> linarith

end OMA.P_mo_285183

open OMA.P_mo_285183

theorem OMA.solution : type_of% @OMA.S_mo_285183.main := by
  have h1 := torsor affHom (by intro a b h; change (a : ℂ) = (b : ℂ) at h; exact_mod_cast h)
  have h2 := torsor sqrtHom sqrt_inj
  have h3 := torsor z2Hom z2_inj
  refine ⟨?_,⟨torsion_four,?_,?_⟩,?_,?_,fixed,rigidity,finite_translation,torsion_rep⟩
  · unfold affTranslate
    exact h1
  · intro z h; linear_combination h/2
  · intro z h
    exact (mul_eq_zero.mp (show (z-1)*(z+1)=0 by linear_combination h)).imp sub_eq_zero.mp (fun h => by linear_combination h)
  · unfold ellSqrt2Action
    exact h2
  · unfold ellZ2Action
    exact ⟨h3.1,h3.2.1,h3.2.2.2.2⟩
