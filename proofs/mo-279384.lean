import OMAStatements.S_mo_279384
import Mathlib

open OMA.S_mo_279384
open scoped BigOperators
namespace OMA.P_mo_279384

lemma fs {R : Type} [AddCommMonoid R] (n : Nat) (f : Fin n → R) :
    finSum n f = ∑ i, f i := by
  induction n with
  | zero => simp [finSum]
  | succ n ih => rw [finSum, Fin.sum_univ_castSucc, ih]; rfl

def rh {k K : Type} [CommRing k] [CommRing K] (ι : RingMap k K) : k →+* K :=
  { toFun := ι.toFun, map_one' := ι.map_one, map_mul' := ι.map_mul,
    map_zero' := ι.map_zero, map_add' := ι.map_add }

lemma finiteContain {k K : Type} [CommRing k] [CommRing K] (ι : RingMap k K)
    (s : Set K) (hs : s.Finite) (hi : ∀ x ∈ s, IsAlgOver ι x) :
    ∃ S : K → Prop, FinSpanSubalg ι S ∧ ∀ x ∈ s, S x := by
  classical
  letI : Algebra k K := (rh ι).toAlgebra
  have hI : ∀ x ∈ s, IsIntegral k x := by
    intro x hx
    obtain ⟨d,c,hd,hc⟩ := hi x hx
    refine ⟨Polynomial.X ^ d - ∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (i : Nat),
      Polynomial.monic_X_pow_sub (Polynomial.degree_sum_fin_lt c), ?_⟩
    rw [fs] at hc
    change Polynomial.eval₂ (rh ι) x _ = 0
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_finset_sum, Polynomial.eval₂_mul, Polynomial.eval₂_C]
    exact sub_eq_zero.mpr hc
  let L := Algebra.adjoin k s
  obtain ⟨n,b,hb⟩ := Submodule.fg_iff_exists_fin_generating_family.mp (fg_adjoin_of_finite hs hI)
  refine ⟨fun x => x ∈ L, ⟨⟨fun a => L.algebraMap_mem a, fun x y => L.add_mem,
    fun x => L.neg_mem, fun x y => L.mul_mem⟩, n,b,?_,?_⟩, fun x hx => Algebra.subset_adjoin hx⟩
  · intro i
    change b i ∈ L.toSubmodule
    rw [← hb]
    exact Submodule.subset_span ⟨i,rfl⟩
  · intro x hx
    change x ∈ L.toSubmodule at hx
    rw [← hb] at hx
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hx
    refine ⟨c, ?_⟩
    rw [fs]
    exact hc.symm

lemma inverseMem {k K : Type} [Field k] [Field K] (ι : RingMap k K)
    (S : K → Prop) (x : K) (hS : IsSubalg ι S) (hx : S x)
    (h : HasNonzeroConstPoly ι x) : S x⁻¹ := by
  classical
  obtain ⟨hmap,hadd,hneg,hmul⟩ := hS
  obtain ⟨d,c,hc,he⟩ := h
  have hz : S 0 := ι.map_zero ▸ hmap 0
  have ho : S 1 := ι.map_one ▸ hmap 1
  have hp (n : Nat) : S (x ^ n) := by
    induction n with
    | zero => simpa using ho
    | succ n ih => rw [pow_succ]; exact hmul _ _ ih hx
  let a := c (0 : Fin (d+1))
  let b := x ^ d + ∑ i : Fin d, ι.toFun (c i.succ) * x ^ (i : Nat)
  have hb : S b := by
    apply hadd _ _ (hp d)
    apply Finset.sum_induction _ S (fun _ _ => hadd _ _) hz
    intro i _
    exact hmul _ _ (hmap _) (hp i)
  have hc' : a ≠ 0 := by intro ha; apply hc; change ι.toFun a = 0; rw [ha,ι.map_zero]
  have hprod : ι.toFun a⁻¹ * ι.toFun a = 1 := by
    rw [← ι.map_mul, inv_mul_cancel₀ hc', ι.map_one]
  rw [fs, Fin.sum_univ_succ] at he
  have hrel : x * b = -ι.toFun a := by
    dsimp [b]
    rw [mul_add, Finset.mul_sum]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ] at he
    rw [show (∑ i : Fin d, x * (ι.toFun (c i.succ) * x ^ (i : Nat))) =
      (∑ i : Fin d, ι.toFun (c i.succ) * (x ^ (i : Nat) * x)) from
        Finset.sum_congr rfl (fun _ _ => by ring)]
    dsimp [a]
    linear_combination he
  have hinv : x * (-(ι.toFun a⁻¹) * b) = 1 := by
    calc
      _ = -(ι.toFun a⁻¹ * (x * b)) := by ring
      _ = 1 := by rw [hrel, mul_neg, neg_neg, hprod]
  rw [inv_eq_of_mul_eq_one_right hinv]
  exact hmul _ _ (hneg _ (hmap _)) hb

def unitVec {R : Type} [CommRing R] {r : Nat} (i : Fin r) (j : Fin r) : R :=
  if i = j then 1 else 0

lemma expandHom {R N : Type} [CommRing R] [AddCommGroup N]
    {act : ModAction R N} {r m : Nat} {M : Fin r → Fin m → R}
    (f : CokerHom act M) (v : Fin r → R) :
    f.toFun (cokerMk M v) =
      ∑ i, act.smul (v i) (f.toFun (cokerMk M (unitVec i))) := by
  classical
  let F : (Fin r → R) →+ N :=
    { toFun := fun v => f.toFun (cokerMk M v)
      map_zero' := by
        have h := f.map_smul 0 (cokerMk M (fun _ => 0))
        change f.toFun (cokerMk M (fun _ => (0 : R) * 0)) =
          act.smul 0 (f.toFun (cokerMk M (fun _ => 0))) at h
        change f.toFun (cokerMk M (fun _ => 0)) = 0
        simpa [act.zero_smul] using h
      map_add' := fun v w => f.map_add (cokerMk M v) (cokerMk M w) }
  have hv : v = ∑ i, v i • (unitVec i : Fin r → R) := by
    funext j
    simp [Finset.sum_apply, unitVec, mul_ite, Finset.sum_ite_eq', eq_comm]
  calc
    f.toFun (cokerMk M v) = F v := rfl
    _ = F (∑ i, v i • (unitVec i : Fin r → R)) := congrArg F hv
    _ = _ := by rw [map_sum]; exact Finset.sum_congr rfl (fun i _ =>
      f.map_smul (v i) (cokerMk M (unitVec i)))

lemma homExt {R N : Type} [CommRing R] [AddCommGroup N] {act : ModAction R N}
    {r m : Nat} {M : Fin r → Fin m → R} {f g : CokerHom act M}
    (h : f.toFun = g.toFun) : f = g := by
  cases f; cases g; cases h; rfl

lemma partThree : Part3 := by
  classical
  intro A B N _ _ _ φ act r m M T f
  letI : Module B N :=
    { smul := act.smul, smul_zero := act.smul_zero, zero_smul := act.zero_smul,
      one_smul := act.one_smul, smul_add := act.smul_add, add_smul := act.add_smul,
      mul_smul := act.mul_smul }
  let E : (Fin r → B) →ₗ[B] N :=
    { toFun := fun v => ∑ i, v i • f.toFun (cokerMk M (unitVec i))
      map_add' := by intro v w; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by intro a v; simp [Finset.smul_sum, mul_smul] }
  have he (v : Fin r → A) : E (fun i => φ.toFun (v i)) = f.toFun (cokerMk M v) :=
    (expandHom f v).symm
  have hf0 : f.toFun (cokerMk M (fun _ => 0)) = 0 := by
    rw [expandHom]; simp [restrictAction, φ.map_zero, act.zero_smul]
  have hcol (j : Fin m) : E (fun i => φ.toFun (M i j)) = 0 := by
    rw [he, ← hf0]
    congr 1
    apply Quotient.sound
    refine ⟨unitVec j, fun i => ?_⟩
    simp [fs, unitVec, mul_ite, Finset.sum_ite_eq, eq_comm]
  let g : CokerHom act T :=
    { toFun := Quotient.lift E (by
        intro v w h
        obtain ⟨u,hu⟩ := h
        have hh : v - w = ∑ j, u j • (fun i => φ.toFun (M i j)) := by
          funext i
          simpa [fs, Finset.sum_apply, mul_comm] using hu i
        have hzero := congrArg E hh
        simp [map_sum, hcol, smul_zero] at hzero
        exact sub_eq_zero.mp hzero)
      map_add := by
        intro x y
        induction x using Quotient.inductionOn
        induction y using Quotient.inductionOn
        exact E.map_add _ _
      map_smul := by
        intro a x
        induction x using Quotient.inductionOn
        exact E.map_smul a _ }
  have hg (x : Coker A r m M) : g.toFun (baseChangeMap φ M x) = f.toFun x := by
    induction x using Quotient.inductionOn with
    | _ v => exact he v
  refine ⟨g,hg,?_⟩
  intro h hh
  apply homExt
  funext x
  induction x using Quotient.inductionOn with
  | _ v =>
    change h.toFun (cokerMk T v) = g.toFun (cokerMk T v)
    rw [expandHom h, expandHom g]
    apply Finset.sum_congr rfl
    intro i _
    have hu : baseChangeMap φ M (cokerMk M (unitVec i)) = cokerMk T (unitVec i) := by
      change cokerMk T (fun j => φ.toFun (unitVec i j)) = _
      congr 1
      funext j
      by_cases hij : i = j <;> simp [unitVec, hij, φ.map_one, φ.map_zero]
    rw [← hu, hh, hg]

end OMA.P_mo_279384

open OMA.P_mo_279384

theorem OMA.solution : type_of% @OMA.S_mo_279384.main := by
  refine ⟨⟨?_, ?_⟩, ?_, partThree, ?_⟩
  · intro k K _ _ ι s f hf
    obtain ⟨S,hS,h⟩ := finiteContain ι (Set.range f) (Set.finite_range _) (by rintro _ ⟨i,rfl⟩; exact hf i)
    exact ⟨S,hS,fun i => h _ ⟨i,rfl⟩⟩
  · intro k K _ _ ι S x hS hx h
    exact inverseMem ι S x hS hx h
  · intro k K _ _ ι r m p M hM
    let f : Fin r × Fin m × Fin p → K := fun t => M t.1 t.2.1 t.2.2
    obtain ⟨S,hS,h⟩ := finiteContain ι (Set.range f) (Set.finite_range _) (by rintro _ ⟨⟨i,j,l⟩,rfl⟩; exact hM i j l)
    exact ⟨S,fun i j l => ⟨M i j l,h _ ⟨(i,j,l),rfl⟩⟩,hS,fun _ _ _ => rfl⟩
  · intro k K _ _ ι N r m M g hM hg hid hcoc
    let f : (Fin N × Fin r × Fin m) ⊕ (Fin N × Fin N × Fin r × Fin r) → K
      | .inl (a,i,j) => M a i j
      | .inr (a,b,i,j) => g a b i j
    obtain ⟨S,hS,h⟩ := finiteContain ι (Set.range f) (Set.finite_range _) (by
      rintro _ ⟨t,rfl⟩
      cases t with
      | inl t => exact hM t.1 t.2.1 t.2.2
      | inr t => exact hg t.1 t.2.1 t.2.2.1 t.2.2.2)
    refine ⟨S,fun a i j => ⟨M a i j,h _ ⟨.inl (a,i,j),rfl⟩⟩,
      fun a b i j => ⟨g a b i j,h _ ⟨.inr (a,b,i,j),rfl⟩⟩,hS,
      fun _ _ _ => rfl,fun _ _ _ _ => rfl,?_,?_⟩
    · intro a i j
      exact congrFun (congrFun (hid a) i) j
    · intro a b c i j
      exact congrFun (congrFun (hcoc a b c) i) j
