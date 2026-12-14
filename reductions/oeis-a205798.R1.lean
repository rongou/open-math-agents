import OMAStatements.S_oeis_a205798
import Mathlib

/-! Power moments for the prime-field trace code of Schmidt and White
(All Two-Weight Irreducible Cyclic Codes?, 2002). We count the relations
Tr(α ξ^i) = t Tr(α ξ^j) for all field scalars t; this computes the
second moment without constructing a projective-coordinate quotient. -/

namespace OMA.R_oeis_a205798_R1
open OMA.S_oeis_a205798
open scoped BigOperators Classical
variable {p m len : ℕ} [Fact p.Prime]

private theorem traceZeros [Fintype (GaloisField p m)] (hm : 0 < m) (x : GaloisField p m) :
    (∑ α : GaloisField p m, if Algebra.trace (ZMod p) _ (α*x)=0 then (1:ℤ) else 0) =
    if x=0 then (p:ℤ)^m else (p:ℤ)^(m-1) := by
  classical
  by_cases hx : x=0
  · have card : Fintype.card (GaloisField p m)=p^m := by
      simpa only [Nat.card_eq_fintype_card] using GaloisField.card p m hm.ne'
    simp [hx,card]
  rw [if_neg hx]
  let f := Algebra.traceForm (ZMod p) (GaloisField p m) x
  have fn : f ≠ 0 := by
    intro hz
    apply hx
    apply (traceForm_nondegenerate (ZMod p) (GaloisField p m)).1 x
    intro y
    exact LinearMap.congr_fun hz y
  have dim := Module.Dual.finrank_ker_add_one_of_ne_zero fn
  rw [GaloisField.finrank p hm.ne'] at dim
  have card : Fintype.card (LinearMap.ker f) = p^(m-1) := by
    rw [Module.card_eq_pow_finrank (K := ZMod p),ZMod.card]
    congr 1
    omega
  have h : (Finset.univ.filter (fun α => Algebra.trace (ZMod p) _ (α*x)=0)).card =
      Fintype.card (LinearMap.ker f) := by
    rw [Fintype.card_subtype]
    congr 1
    ext α
    simp [f,Algebra.traceForm_apply,mul_comm,LinearMap.mem_ker]
  rw [Finset.sum_boole,h,card,Nat.cast_pow]

/-- At the minimal extension degree permitted by len, a nonzero trace
multiplier gives a nonzero word. -/
theorem weightZeroIff (hm : 0 < m) (hl : 1 < len)
    (minimal : ∀ d : ℕ, 0 < d → d < m → ¬ len ∣ p^d-1)
    {ξ : GaloisField p m} (prim : IsPrimitiveRoot ξ len) (α : GaloisField p m) :
    weight (len := len) ξ α=0 ↔ α=0 := by
  classical
  let K := ZMod p
  let F := GaloisField p m
  have lpos : 0 < len := by omega
  have xn := (prim.isUnit lpos.ne').ne_zero
  let E := IntermediateField.adjoin K ({ξ} : Set F)
  let d := Module.finrank K E
  let x : E := ⟨ξ,IntermediateField.subset_adjoin K _ (Set.mem_singleton ξ)⟩
  have dx : d = m := by
    have dpos : 0 < d := Module.finrank_pos
    have dsmall : d ≤ m := by
      have h := IntermediateField.finrank_le_of_le_right (show E ≤ ⊤ by exact le_top)
      simpa [d,K,F,IntermediateField.finrank_top',GaloisField.finrank p hm.ne'] using h
    by_contra neq
    apply minimal d dpos (by omega)
    apply (prim.pow_eq_one_iff_dvd _).mp
    let : Fintype E := Fintype.ofFinite _
    have c : Fintype.card E=p^d := by rw [Module.card_eq_pow_finrank (K := K)]; simp [K,d,ZMod.card]
    have xnz : x ≠ 0 := by intro h; exact xn (congrArg (fun z : E => (z:F)) h)
    have h := FiniteField.pow_card_sub_one_eq_one x xnz
    rw [c] at h
    exact congrArg (fun z : E => (z:F)) h
  have top : E=⊤ := IntermediateField.eq_of_le_of_finrank_le le_top (by
    rw [IntermediateField.finrank_top',GaloisField.finrank p hm.ne']
    exact dx.ge)
  constructor
  · intro h
    have all (i : Fin len) : Algebra.trace K F (α*ξ^i.val)=0 := by
      by_contra no
      have positive := Finset.card_pos.mpr (show (Finset.univ.filter (fun j : Fin len =>
        Algebra.trace K F (α*ξ^j.val)≠0)).Nonempty from ⟨i,by simp [no]⟩)
      change (Finset.univ.filter (fun j : Fin len => Algebra.trace K F (α*ξ^j.val)≠0)).card=0 at h
      omega
    let f := Algebra.traceForm K F α
    have whole : (⊤ : Submodule K F) ≤ LinearMap.ker f := by
      have span : (Algebra.adjoin K ({ξ}:Set F)).toSubmodule ≤ LinearMap.ker f := by
        rw [Algebra.adjoin_eq_span,←Submonoid.powers_eq_closure,Submodule.span_le]
        rintro _ ⟨i,rfl⟩
        change Algebra.trace K F (α*ξ^i)=0
        have hred := pow_mod_orderOf ξ i
        rw [←prim.eq_orderOf] at hred
        rw [←hred]
        exact all ⟨_,Nat.mod_lt i lpos⟩
      rw [←IntermediateField.adjoin_toSubalgebra] at span
      change E.toSubalgebra.toSubmodule ≤ _ at span
      simpa [top] using span
    apply (traceForm_nondegenerate K F).1 α
    intro y
    exact whole (show y∈(⊤ : Submodule K F) from trivial)
  · rintro rfl
    simp [weight]

private theorem scalarTest (x y : ZMod p) :
    (∑ t : ZMod p, if x=t*y then (1:ℤ) else 0) =
      (p:ℤ)*(if x=0 then 1 else 0)*(if y=0 then 1 else 0) +
      (1-(if y=0 then 1 else 0)) := by
  classical
  by_cases yh : y=0
  · by_cases xh : x=0 <;> simp [xh,yh,ZMod.card]
  · have eq (t : ZMod p) : x=t*y ↔ t=x/y := by
      exact eq_comm.trans (eq_div_iff yh).symm
    simp [eq,yh]

private theorem atWord (v : Fin len → ZMod p) :
    let z := ∑ i, if v i=0 then (1:ℤ) else 0
    (∑ j, ∑ i, ∑ t : ZMod p, if v i=t*v j then (1:ℤ) else 0) =
      (p:ℤ)*z^2+len*(len-z) := by
  classical
  let f (i : Fin len) : ℤ := if v i=0 then 1 else 0
  let z := ∑ i, f i
  have h (j : Fin len) : (∑ i, ∑ t : ZMod p, if v i=t*v j then (1:ℤ) else 0) =
      p*z*f j+len*(1-f j) := by
    simp only [scalarTest]
    change (∑ i : Fin len, ((p:ℤ)*f i*f j+(1-f j)))= (p:ℤ)*z*f j+len*(1-f j)
    rw [Finset.sum_add_distrib,←Finset.sum_mul,←Finset.mul_sum]
    simp [z]
    ring
  simp only [h,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  change p*z*z+len*(len-z)=_
  ring

private theorem uniqueColumn {ξ : GaloisField p m} (hl : 1 < len)
    (scalar : p-1 ∣ len) (prim : IsPrimitiveRoot ξ len) (j : Fin len) (t : ZMod p) (ht : t≠0) :
    ∃! i : Fin len, ξ^i.val = algebraMap (ZMod p) _ t * ξ^j.val := by
  classical
  let : NeZero len := ⟨by omega⟩
  have tp : t^len=1 := by
    obtain ⟨s,hs⟩ := scalar
    rw [hs,pow_mul,ZMod.pow_card_sub_one_eq_one ht,one_pow]
  have target : (algebraMap (ZMod p) (GaloisField p m) t * ξ^j.val)^len=1 := by
    rw [mul_pow,←map_pow,tp,map_one,pow_right_comm,prim.pow_eq_one,one_pow,one_mul]
  obtain ⟨i,hi,eq⟩ := prim.eq_pow_of_pow_eq_one target
  exact ⟨⟨i,hi⟩,eq,fun j hj => Fin.ext (prim.pow_inj j.isLt hi (hj.trans eq.symm))⟩

private theorem columnZeros [Fintype (GaloisField p m)] (hm : 0 < m) (hl : 1 < len)
    (scalar : p-1 ∣ len) {ξ : GaloisField p m} (prim : IsPrimitiveRoot ξ len) (j : Fin len) :
    (∑ t : ZMod p, ∑ i : Fin len, ∑ α : GaloisField p m,
      if Algebra.trace (ZMod p) _ (α*ξ^i.val)= t*Algebra.trace (ZMod p) _ (α*ξ^j.val)
        then (1:ℤ) else 0) =
    (p:ℤ)*len*p^(m-1)+(p-1)*(p^m-p^(m-1)) := by
  classical
  let N := (p:ℤ)^m
  let L := (p:ℤ)^(m-1)
  have nx := (prim.isUnit (by omega : len≠0)).ne_zero
  have inner (i : Fin len) (t : ZMod p) :
      (∑ α : GaloisField p m, if Algebra.trace (ZMod p) _ (α*ξ^i.val)=
        t*Algebra.trace (ZMod p) _ (α*ξ^j.val) then (1:ℤ) else 0) =
      L+(if ξ^i.val=algebraMap (ZMod p) _ t*ξ^j.val then N-L else 0) := by
    have test (α : GaloisField p m) : Algebra.trace (ZMod p) _ (α*ξ^i.val)=
        t*Algebra.trace (ZMod p) _ (α*ξ^j.val) ↔
        Algebra.trace (ZMod p) _ (α*(ξ^i.val-algebraMap (ZMod p) _ t*ξ^j.val))=0 := by
      rw [mul_sub,map_sub,sub_eq_zero]
      rw [show α*(algebraMap (ZMod p) _ t*ξ^j.val)=t • (α*ξ^j.val) by rw [Algebra.smul_def]; ring,
        map_smul,smul_eq_mul]
    simp_rw [test]
    rw [traceZeros hm]
    by_cases h : ξ^i.val=algebraMap (ZMod p) _ t*ξ^j.val
    · simp [h,N,L]
    · simp [sub_ne_zero.mpr h,h,L]
  have col (t : ZMod p) : (∑ i : Fin len, (if ξ^i.val=algebraMap (ZMod p) _ t*ξ^j.val then N-L else 0)) =
      if t=0 then 0 else N-L := by
    by_cases ht : t=0
    · simp [ht,pow_ne_zero _ nx]
    · obtain ⟨k,hk,unique⟩ := uniqueColumn hl scalar prim j t ht
      have iffK (i : Fin len) : ξ^i.val=algebraMap (ZMod p) _ t*ξ^j.val ↔ i=k :=
        ⟨unique i,fun e => e ▸ hk⟩
      simp [ht,iffK]
  simp only [inner,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,col,
    nsmul_eq_mul,ZMod.card]
  have rest : (∑ t : ZMod p, if t=0 then (0:ℤ) else N-L) = (p-1)*(N-L) := by
    calc
      _ = ∑ t : ZMod p, ((N-L)-(if t=0 then N-L else 0)) := by
        apply Finset.sum_congr rfl
        intro t _
        by_cases ht : t=0 <;> simp [ht]
      _ = _ := by simp [Finset.sum_sub_distrib,ZMod.card]; ring
  rw [rest]
  dsimp [N,L]
  ring

/-- Exact first and second power moments, with the original code length
including all nonzero prime-field scalar multiples of each projective column. -/
theorem traceWeightMoments [Fintype (GaloisField p m)] (hm : 0 < m) (hl : 1 < len)
    (scalar : p-1 ∣ len) {ξ : GaloisField p m} (prim : IsPrimitiveRoot ξ len) :
    let w := fun α => (weight (len := len) ξ α : ℤ)
    let L := (p:ℤ)^m-(p:ℤ)^(m-1)
    (∑ α, w α)=len*L ∧ (p:ℤ)*(∑ α, (w α)^2)=(p-1)*len*(len+1)*L := by
  classical
  let K := ZMod p
  let F := GaloisField p m
  let v (α : F) (i : Fin len) := Algebra.trace K F (α*ξ^i.val)
  let Z (α : F) := ∑ i, (if v α i=0 then (1:ℤ) else 0)
  let w (α : F) : ℤ := weight (len := len) ξ α
  let N := (p:ℤ)^m
  let h := (p:ℤ)^(m-1)
  have nx := (prim.isUnit (by omega : len≠0)).ne_zero
  have card : (Fintype.card F:ℤ)=N := by
    dsimp only [N]
    exact_mod_cast (show Fintype.card F=p^m by simpa [F] using GaloisField.card p m hm.ne')
  have zw (α) : Z α+w α=len := by
    have split := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin len))) (fun i => v α i=0)
    change Z α+((Finset.univ.filter (fun i => v α i≠0)).card:ℤ)=_
    dsimp [Z]
    rw [Finset.sum_boole,←Nat.cast_add,split,Finset.card_univ,Fintype.card_fin]
  have zsum : (∑ α, Z α) = len*h := by
    dsimp only [Z]
    rw [Finset.sum_comm]
    simp only [v,K,F,traceZeros hm,if_neg (pow_ne_zero _ nx),Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,h]
  have wsum : (∑ α, w α)=len*(N-h) := by
    have sw (α) : w α=(len:ℤ)-Z α := by have := zw α; omega
    simp only [sw,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,card,nsmul_eq_mul,zsum]
    ring
  refine ⟨wsum,?_⟩
  let M (α : F) (j i : Fin len) (t : K) : ℤ := if v α i=t*v α j then 1 else 0
  have A (α) : (∑ j, ∑ i, ∑ t, M α j i t)=p*(Z α)^2+len*(len-Z α) := atWord (v α)
  have B (j) : (∑ α, ∑ i, ∑ t, M α j i t)=(p:ℤ)*len*h+(p-1)*(N-h) := by
    calc
      _ = ∑ i, ∑ α, ∑ t, M α j i t := Finset.sum_comm
      _ = ∑ i, ∑ t, ∑ α, M α j i t := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ t, ∑ i, ∑ α, M α j i t := Finset.sum_comm
      _ = _ := columnZeros hm hl scalar prim j
  have both : (∑ α, ((p:ℤ)*(Z α)^2+len*(len-Z α))) =
      len*(p*len*h+(p-1)*(N-h)) := by
    simp_rw [←A]
    rw [Finset.sum_comm]
    simp only [B,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have expansion (α) : (p:ℤ)*(Z α)^2+len*(len-Z α)=
      (p:ℤ)*len^2+((len:ℤ)-2*p*len)*w α+p*(w α)^2 := by
    have s : Z α=(len:ℤ)-w α := by have := zw α; omega
    rw [s]
    ring
  simp only [expansion,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    card,nsmul_eq_mul,wsum] at both
  change (p:ℤ)*(∑ α, (w α)^2)=(p-1)*len*(len+1)*(N-h)
  linarith only [both]

private theorem rotateWeight (hl : 1 < len) {ξ : GaloisField p m} (prim : IsPrimitiveRoot ξ len)
    (α : GaloisField p m) (a : Fin len) :
    weight (len := len) ξ (α*ξ^a.val)=weight (len := len) ξ α := by
  classical
  let : NeZero len := ⟨by omega⟩
  let e := Equiv.addLeft a
  apply Finset.card_bijective e e.bijective
  intro i
  have poweq : ξ^(e i).val = ξ^a.val * ξ^i.val := by
    change ξ^((a.val+i.val)%len)=_
    simpa only [←prim.eq_orderOf,pow_add] using pow_mod_orderOf ξ (a.val+i.val)
  simp [poweq,mul_assoc]

/-- Every positive weight level comprises complete length-len orbits. -/
theorem lengthDvdMultiplicity [Fintype (GaloisField p m)] (hl : 1 < len)
    {ξ : GaloisField p m} (prim : IsPrimitiveRoot ξ len) {b : ℕ} (hb : 0 < b) :
    len ∣ (Finset.univ.filter (fun α => weight (len := len) ξ α=b)).card := by
  classical
  let : NeZero len := ⟨by omega⟩
  let F := GaloisField p m
  let S := Finset.univ.filter (fun α : F => weight (len := len) ξ α=b)
  let f (α : F) := α^len
  change len ∣ S.card
  rw [Finset.card_eq_sum_card_image f S]
  apply Finset.dvd_sum
  intro y hy
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
  have wx := (Finset.mem_filter.mp hx).2
  have xnz : x≠0 := by
    rintro rfl
    simp [weight] at wx
    omega
  have size : (S.filter (fun z => f z=f x)).card = len := by
    rw [←Fintype.card_fin len,←Finset.card_univ]
    symm
    apply Finset.card_bij (fun i _ => x*ξ^i.val)
    · intro i _
      have root : (ξ^i.val)^len=1 := by rw [pow_right_comm,prim.pow_eq_one,one_pow]
      simp [S,f,rotateWeight hl prim x i,wx,mul_pow,root]
    · intro i _ j _ eq
      exact Fin.ext (prim.pow_inj i.isLt j.isLt (mul_left_cancel₀ xnz eq))
    · intro z hz
      have zpow : z^len=x^len := (Finset.mem_filter.mp hz).2
      have ratio : (z/x)^len=1 := by rw [div_pow,zpow,div_self (pow_ne_zero _ xnz)]
      obtain ⟨i,hi,eq⟩ := prim.eq_pow_of_pow_eq_one ratio
      exact ⟨⟨i,hi⟩,Finset.mem_univ _,by simpa only [mul_comm x] using (eq_div_iff xnz).mp eq⟩
  rw [size]

/-- The nonzero symbols in every word occur equally often. -/
theorem scalarDvdWeight (hl : 1 < len) (scalar : p-1 ∣ len) {ξ : GaloisField p m}
    (prim : IsPrimitiveRoot ξ len) (α : GaloisField p m) : p-1 ∣ weight (len := len) ξ α := by
  classical
  let : NeZero len := ⟨by omega⟩
  let v (i : Fin len) := Algebra.trace (ZMod p) _ (α*ξ^i.val)
  let S := Finset.univ.filter (fun i => v i≠0)
  let T := (Finset.univ : Finset (ZMod p)).erase 0
  have maps : (S : Set (Fin len)).MapsTo v T := by
    intro i hi
    exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hi).2,Finset.mem_univ _⟩
  have eq (t : ZMod p) (ht : t∈T) :
      (S.filter (fun i => v i=t)).card = (S.filter (fun i => v i=1)).card := by
    have tn := (Finset.mem_erase.mp ht).1
    obtain ⟨a,ha,_⟩ := uniqueColumn hl scalar prim (0 : Fin len) t tn
    have col : ξ^a.val=algebraMap (ZMod p) _ t := by simpa using ha
    let e := Equiv.addLeft a
    have val (i : Fin len) : v (e i)=t*v i := by
      have ex : ξ^(e i).val = ξ^a.val*ξ^i.val := by
        change ξ^((a.val+i.val)%len)=_
        simpa only [←prim.eq_orderOf,pow_add] using pow_mod_orderOf ξ (a.val+i.val)
      dsimp only [v]
      rw [ex,col,show α*(algebraMap (ZMod p) _ t*ξ^i.val)=t • (α*ξ^i.val) by rw [Algebra.smul_def]; ring,
        map_smul,smul_eq_mul]
    symm
    apply Finset.card_bijective e e.bijective
    intro i
    simp [S,val,tn]
  change p-1 ∣ S.card
  rw [Finset.card_eq_sum_card_fiberwise maps]
  have same := Finset.sum_congr rfl eq
  rw [same,Finset.sum_const,nsmul_eq_mul]
  have tc : T.card=p-1 := by simp [T,ZMod.card]
  rw [tc]
  exact dvd_mul_right _ _

private theorem twoPointSum {X : Type*} [Zero X] [DecidableEq X] [Fintype X] (f : X→ℕ)
    {a b : ℕ} (a0 : 0 < a) (ab : a < b) (hz : ∀ x, f x=0 ↔ x=0)
    (ht : ∀ x, x≠0 → f x=a ∨ f x=b) (g : ℕ→ℤ) (g0 : g 0=0) :
    (∑ x, g (f x))=((Fintype.card X:ℤ)-1)*g a+
      ((Finset.univ.filter (fun x => f x=b)).card:ℤ)*(g b-g a) := by
  classical
  have point (x) : g (f x)=g a-(if x=0 then g a else 0)+(if f x=b then g b-g a else 0) := by
    by_cases h : x=0
    · simp [h,(hz 0).2 rfl,g0,show 0≠b by omega]
    · rcases ht x h with ha|hb
      · simp [h,ha,ab.ne]
      · simp [h,hb]
  simp only [point,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  ring

/-- Two nonzero weights force an integral multiplicity c among the u cyclic
classes, and normalized weights A and A+h satisfying both moment equations. -/
theorem twoWeightParameters (hm : 0 < m) (hl : 1 < len) (divides : len ∣ p^m-1)
    (scalar : p-1 ∣ len) (minimal : ∀ d : ℕ, 0 < d → d < m → ¬ len ∣ p^d-1)
    {ξ : GaloisField p m} (prim : IsPrimitiveRoot ξ len) {a b : ℕ} (a0 : 0 < a)
    (ab : a < b) (two : {w : ℕ | 0 < w ∧ ∃ α, weight (len := len) ξ α=w}={a,b}) :
    let u := (p^m-1)/len
    ∃ A h c : ℕ, 0 < A ∧ 0 < h ∧ 0 < c ∧ c < u ∧
      a=(p-1)*A ∧ b=(p-1)*(A+h) ∧ u*A+c*h=p^(m-1) ∧
      p*c*(u-c)*h^2=(u-1)*p^(m-1) := by
  classical
  let : Fintype (GaloisField p m) := Fintype.ofFinite _
  let f := weight (len := len) ξ
  let u := (p^m-1)/len
  have p2 := (Fact.out : Nat.Prime p).two_le
  have ppos : 0 < p-1 := by omega
  have ap : a∈({a,b}:Set ℕ) := by simp
  have bp : b∈({a,b}:Set ℕ) := by simp
  rw [←two] at ap bp
  obtain ⟨_,x,hx⟩ := ap
  obtain ⟨_,y,hy⟩ := bp
  have az := weightZeroIff hm hl minimal prim
  have part (z) (nz : z≠0) : f z=a ∨ f z=b := by
    have pos : 0 < f z := Nat.pos_of_ne_zero ((az z).not.mpr nz)
    have mem : f z ∈ {w : ℕ | 0 < w ∧ ∃ α, f α=w} := ⟨pos,z,rfl⟩
    rw [two] at mem
    exact mem
  obtain ⟨A,hA⟩ := hx ▸ scalarDvdWeight hl scalar prim x
  obtain ⟨B,hB⟩ := hy ▸ scalarDvdWeight hl scalar prim y
  have Apos : 0 < A := by
    by_contra! low
    have zero : A=0 := by omega
    simp [zero] at hA
    omega
  have AB : A < B := by exact (Nat.mul_lt_mul_left ppos).mp (hA ▸ hB ▸ ab)
  let h := B-A
  have hpos : 0 < h := Nat.sub_pos_of_lt AB
  have Bh : B=A+h := by dsimp [h]; omega
  let counts := Finset.univ.filter (fun α => f α=b)
  obtain ⟨c,hc⟩ := lengthDvdMultiplicity hl prim (lt_trans a0 ab)
  change counts.card=len*c at hc
  have cp0 : 0 < counts.card := Finset.card_pos.mpr ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩⟩
  have cp : 0 < c := by
    by_contra! low
    have zero : c=0 := by omega
    rw [zero,Nat.mul_zero] at hc
    exact cp0.ne' hc
  have proper : counts.card < Fintype.card (GaloisField p m)-1 := by
    let T := (Finset.univ : Finset (GaloisField p m)).erase 0
    have sub : counts ⊆ T := by
      intro z hz
      have fb := (Finset.mem_filter.mp hz).2
      have nz : z≠0 := by
        rintro rfl
        change weight (len := len) ξ 0=b at fb
        rw [(az 0).2 rfl] at fb
        omega
      exact Finset.mem_erase.mpr ⟨nz,Finset.mem_univ _⟩
    have xt : x∈T := Finset.mem_erase.mpr ⟨fun h => by rw [h,(az 0).2 rfl] at hx; omega,Finset.mem_univ _⟩
    have xc : x∉counts := fun hc => ab.ne (hx.symm.trans (Finset.mem_filter.mp hc).2)
    have card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun h => xc (h ▸ xt)⟩)
    simpa [T] using card
  have size : Fintype.card (GaloisField p m)=p^m := by simpa using GaloisField.card p m hm.ne'
  have lenU : len*u=p^m-1 := Nat.mul_div_cancel' divides
  have cu : c < u := by
    rw [hc,size,←lenU] at proper
    exact (Nat.mul_lt_mul_left (by omega : 0 < len)).mp proper
  refine ⟨A,h,c,Apos,hpos,cp,cu,hA,Bh ▸ hB,?_⟩
  have s1 := twoPointSum f a0 ab az part (fun n => (n:ℤ)) (by simp)
  have s2 := twoPointSum f a0 ab az part (fun n => (n:ℤ)^2) (by simp)
  obtain ⟨t1,t2⟩ := traceWeightMoments hm hl scalar prim
  let P := (p:ℤ)
  let U := (u:ℤ)
  let C := (c:ℤ)
  let H := (h:ℤ)
  let D := (A:ℤ)
  let L := (p^(m-1):ℤ)
  let M := (len:ℤ)
  have npos : 0 < p^m := by positivity
  have sizeZ : (Fintype.card (GaloisField p m):ℤ)-1 = M*U := by
    rw [size]
    dsimp only [M,U]
    simpa only [Nat.cast_mul,Nat.cast_sub npos,Nat.cast_one] using congrArg (fun z : ℕ => (z:ℤ)) lenU.symm
  have pm : (p:ℤ)^m=P*L := by
    change (p:ℤ)^m=p*(p:ℤ)^(m-1)
    rw [←pow_succ',Nat.sub_add_cancel hm]
  have first : M*U*((P-1)*D)+(M*C)*((P-1)*(D+H)-(P-1)*D)=M*(P*L-L) := by
    change (∑ z, (f z:ℤ))=_ at t1
    rw [s1,sizeZ,show (Finset.univ.filter (fun z => f z=b)).card=len*c from hc,hA,hB,Bh,pm] at t1
    push_cast [Nat.cast_sub (by omega : 1≤p)] at t1
    exact t1
  have second : P*(M*U*((P-1)*D)^2+(M*C)*(((P-1)*(D+H))^2-((P-1)*D)^2))=
      (P-1)*M*(M+1)*(P*L-L) := by
    change _*(∑ z, (f z:ℤ)^2)=_ at t2
    rw [s2,sizeZ,show (Finset.univ.filter (fun z => f z=b)).card=len*c from hc,hA,hB,Bh,pm] at t2
    push_cast [Nat.cast_sub (by omega : 1≤p)] at t2
    exact t2
  have mpos : 0 < M := by dsimp [M]; exact_mod_cast (show 0 < len by omega)
  have pred : 0 < P-1 := by dsimp [P]; omega
  have fac : M*(P-1) ≠ 0 := mul_ne_zero mpos.ne' pred.ne'
  have mean : U*D+C*H=L := by
    apply mul_left_cancel₀ fac
    linear_combination first
  have fac2 : M*(P-1)^2 ≠ 0 := mul_ne_zero mpos.ne' (pow_ne_zero _ pred.ne')
  have raw : P*(U*D^2+C*(2*D*H+H^2))=(M+1)*L := by
    apply mul_left_cancel₀ fac2
    linear_combination second
  have multU : M*U=P*L-1 := by rw [←sizeZ,size,Nat.cast_pow,pm]
  have variance : P*C*(U-C)*H^2=(U-1)*L := by
    linear_combination U*raw + L*multU - P*(U*D+C*H+L)*mean
  constructor
  · dsimp only [U,D,C,H,L] at mean
    exact_mod_cast mean
  · have u1 : 1≤u := by omega
    dsimp [P,C,U,H,L] at variance
    exact_mod_cast (show (p:ℤ)*c*((u-c:ℕ):ℤ)*(h:ℤ)^2=((u-1:ℕ):ℤ)*(p:ℤ)^(m-1) by
      simpa only [Nat.cast_sub cu.le,Nat.cast_sub u1,Nat.cast_one] using variance)

private theorem restrictions {u c h : ℕ} (hm : 0 < m) (odd : Odd m)
    (hc : 0 < c) (cu : c < u) (hh : 0 < h)
    (variance : p*c*(u-c)*h^2=(u-1)*p^(m-1)) :
    p < u ∧ ∀ r : ℕ, r.Prime → let v := padicValNat r (c*(u-c))
      let w := padicValNat r (u-1)
      if r=p then v%2≠w%2 else v≤w ∧ v%2=w%2 := by
  have up : 0 < u-1 := by omega
  have dpos : 0 < u-c := by omega
  have prime := (Fact.out : Nat.Prime p)
  have cond (r : ℕ) (hr : r.Prime) : let v := padicValNat r (c*(u-c))
      let w := padicValNat r (u-1)
      if r=p then v%2≠w%2 else v≤w ∧ v%2=w%2 := by
    let : Fact r.Prime := ⟨hr⟩
    have eq : p*(c*(u-c))*h^2=(u-1)*p^(m-1) := by simpa only [Nat.mul_assoc] using variance
    have v := congrArg (padicValNat r) eq
    have v1 := padicValNat.mul (p := r) (mul_ne_zero prime.ne_zero (mul_ne_zero hc.ne' dpos.ne')) (pow_ne_zero 2 hh.ne')
    have v2 := padicValNat.mul (p := r) prime.ne_zero (mul_ne_zero hc.ne' dpos.ne')
    have v3 := padicValNat.mul (p := r) up.ne' (pow_ne_zero (m-1) prime.ne_zero)
    rw [v1,v2,v3,padicValNat.pow h 2,padicValNat.pow p (m-1)] at v
    obtain ⟨t,mt⟩ := odd
    by_cases same : r=p
    · subst r
      simp only [padicValNat_self,mul_one] at v
      dsimp only
      rw [if_pos rfl]
      have check : 1+padicValNat p (c*(u-c))+2*padicValNat p h=padicValNat p (u-1)+(m-1) := v
      omega
    · have ndiv : ¬ r ∣ p := fun d => same ((Nat.prime_dvd_prime_iff_eq hr prime).mp d)
      rw [padicValNat.eq_zero_of_not_dvd ndiv] at v
      simp only [if_neg same]
      omega
  refine ⟨?_,cond⟩
  by_contra! pu
  have h := cond p prime
  dsimp only at h
  rw [if_pos rfl] at h
  have n1 : ¬ p ∣ c := Nat.not_dvd_of_pos_of_lt hc (by omega)
  have n2 : ¬ p ∣ u-c := Nat.not_dvd_of_pos_of_lt dpos (by omega)
  have n3 : ¬ p ∣ u-1 := Nat.not_dvd_of_pos_of_lt up (by omega)
  rw [padicValNat.eq_zero_of_not_dvd (show ¬ p ∣ c*(u-c) by
    rw [prime.dvd_mul]; tauto),padicValNat.eq_zero_of_not_dvd n3] at h
  exact h rfl

set_option maxHeartbeats 3500000 in
/-- Uniform finite-index sieve in odd extension degree. The candidates are
ordered pairs (characteristic, index). The extension degree is unbounded. -/
theorem oddSmallIndex {p u c : ℕ} (hp : p.Prime) (hu : u ≤ 50) (pu : p < u) (nd : ¬ p ∣ u)
    (nonsemi : ∀ j : ℕ, ¬ u ∣ p^j+1) (cp : 0 < c) (cu : c < u)
    (tests : ∀ r : ℕ, r.Prime → let v := padicValNat r (c*(u-c))
      let w := padicValNat r (u-1)
      if r=p then v%2≠w%2 else v≤w ∧ v%2=w%2) :
    (p,u) ∈ ([(2,7),(7,9),(3,11),(3,13),(17,19),(5,19),(5,22),(11,25),(7,27),(5,31),(7,31),(2,31),(31,33),(7,37),(11,43),(41,46),(37,49),(11,49)] : List (ℕ×ℕ)) := by
  let primes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47]
  let pairs : List (ℕ×ℕ) := [(2,7),(7,9),(3,11),(3,13),(17,19),(5,19),(5,22),(11,25),(7,27),(5,31),(7,31),(2,31),(31,33),(7,37),(11,43),(41,46),(37,49),(11,49)]
  let test (p u c r : ℕ) : Bool :=
    let v := padicValNat r (c*(u-c))
    let w := padicValNat r (u-1)
    if r=p then decide (v%2≠w%2) else decide (v≤w ∧ v%2=w%2)
  let passes (p u : ℕ) : Bool :=
    decide (p.Prime ∧ ¬ p ∣ u) &&
    (List.range 12).all (fun j => decide (¬ u ∣ p^j+1)) &&
    (List.range u).any (fun c => decide (0 < c) && primes.all (test p u c))
  let row (u : ℕ) := (List.range u).all (fun p => !(passes p u) || decide ((p,u)∈pairs))
  have checked : (List.range 51).all row=true := by decide +kernel
  have prs : primes.all (fun r => decide r.Prime)=true := by decide +kernel
  have localPass (r) (mem : r∈primes) : test p u c r=true := by
    have testR := tests r (of_decide_eq_true (List.all_eq_true.mp prs r mem))
    by_cases same : r=p <;> simpa [test,same] using testR
  have yes : passes p u=true := by
    have semi := List.all_eq_true.mpr (fun j (_ : j∈List.range 12) => decide_eq_true (nonsemi j))
    have hit := List.any_eq_true.mpr (show ∃ x ∈ List.range u, (decide (0 < x) && primes.all (test p u x))=true from
      ⟨c,List.mem_range.mpr cu,by simp [cp,List.all_eq_true.mpr localPass]⟩)
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨hp,nd⟩,semi⟩,hit⟩
  have line := List.all_eq_true.mp checked u (List.mem_range.mpr (by omega))
  have pass := List.all_eq_true.mp line p (List.mem_range.mpr pu)
  simpa [yes,pairs] using pass

/-- In odd degree at small index, exclude the thirteen remaining characteristic-index pairs. -/
def H1 : Prop := ∀ (p m len : ℕ) [Fact p.Prime],
    0 < m → 1 < len → len ∣ p^m-1 → p-1 ∣ len →
    (∀ d : ℕ, 0 < d → d < m → ¬ len ∣ p^d-1) →
    let u := (p^m-1)/len
    (∀ j : ℕ, ¬ u ∣ p^j+1) → Odd m → (p,u)∈([(2,7),(7,9),(3,13),(5,22),(11,25),(7,27),(5,31),(7,31),(2,31),(31,33),(41,46),(37,49),(11,49)] : List (ℕ×ℕ)) →
    ∀ (ξ : GaloisField p m), IsPrimitiveRoot ξ len →
    ∀ A h c : ℕ, 0 < A → 0 < h → 0 < c → c < u →
    u*A+c*h=p^(m-1) → p*c*(u-c)*h^2=(u-1)*p^(m-1) →
    {v : ℕ | 0 < v ∧ ∃ α, weight (len := len) ξ α=v}≠{(p-1)*A,(p-1)*(A+h)}

/-- Classify the large-index odd-degree cases after the strict characteristic bound and the moment sieve. -/
def H2 : Prop := ∀ (p m len : ℕ) [Fact p.Prime],
    0 < m → 1 < len → len ∣ p^m-1 → p-1 ∣ len →
    (∀ d : ℕ, 0 < d → d < m → ¬ len ∣ p^d-1) →
    let u := (p^m-1)/len
    (∀ j : ℕ, ¬ u ∣ p^j+1) → Odd m → 50 < u → p < u →
    ∀ (ξ : GaloisField p m), IsPrimitiveRoot ξ len →
    ∀ A h c : ℕ, 0 < A → 0 < h → 0 < c → c < u →
    u*A+c*h=p^(m-1) → p*c*(u-c)*h^2=(u-1)*p^(m-1) →
    {v : ℕ | 0 < v ∧ ∃ α, weight (len := len) ξ α=v}={(p-1)*A,(p-1)*(A+h)} → u∈({11,19,35,37,43,67,107,133,163,323,499}:Finset ℕ)

/-- Classify the even-degree trace codes whose normalized weights and cyclic multiplicities obey both moment identities. -/
def H3 : Prop := ∀ (p m len : ℕ) [Fact p.Prime],
    0 < m → 1 < len → len ∣ p^m-1 → p-1 ∣ len →
    (∀ d : ℕ, 0 < d → d < m → ¬ len ∣ p^d-1) →
    let u := (p^m-1)/len
    (∀ j : ℕ, ¬ u ∣ p^j+1) → Even m →
    ∀ (ξ : GaloisField p m), IsPrimitiveRoot ξ len →
    ∀ A h c : ℕ, 0 < A → 0 < h → 0 < c → c < u →
    u*A+c*h=p^(m-1) → p*c*(u-c)*h^2=(u-1)*p^(m-1) →
    {v : ℕ | 0 < v ∧ ∃ α, weight (len := len) ξ α=v}={(p-1)*A,(p-1)*(A+h)} → u∈({11,19,35,37,43,67,107,133,163,323,499}:Finset ℕ)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a205798.main := by
  intro small large evenCase p m len inst hm hl divides scalar minimal ξ prim u nonsemi realized
  classical
  obtain ⟨a,b,a0,ab,levels⟩ := realized
  obtain ⟨A,h,c,Apos,hpos,cp,cu,wa,wb,mean,var⟩ := twoWeightParameters hm hl divides scalar minimal prim a0 ab levels
  rw [wa,wb] at levels
  rcases Nat.even_or_odd m with even|odd
  · exact evenCase p m len hm hl divides scalar minimal nonsemi even ξ prim A h c Apos hpos cp cu mean var levels
  obtain ⟨pu,tests⟩ := restrictions hm odd cp cu hpos var
  by_cases hu : u ≤ 50
  · have prime := (Fact.out : Nat.Prime p)
    have nd : ¬ p ∣ u := by
      intro pd
      have prod : len*u=p^m-1 := Nat.mul_div_cancel' divides
      have d1 : p ∣ p^m-1 := prod ▸ dvd_mul_of_dvd_right pd len
      have d2 : p ∣ p^m := dvd_pow_self p hm.ne'
      have pos : 0 < p^m := pow_pos prime.pos _
      have d := Nat.dvd_sub d2 d1
      rw [show p^m-(p^m-1)=1 by omega] at d
      exact prime.not_dvd_one d
    have candidates := oddSmallIndex (c := c) prime hu pu nd nonsemi cp cu tests
    have split : ([(2,7),(7,9),(3,11),(3,13),(17,19),(5,19),(5,22),(11,25),(7,27),(5,31),(7,31),(2,31),(31,33),(7,37),(11,43),(41,46),(37,49),(11,49)] : List (ℕ×ℕ)).all
      (fun z => decide (z.2∈({11,19,35,37,43,67,107,133,163,323,499}:Finset ℕ) ∨ z∈([(2,7),(7,9),(3,13),(5,22),(11,25),(7,27),(5,31),(7,31),(2,31),(31,33),(41,46),(37,49),(11,49)] : List (ℕ×ℕ))))=true := by decide +kernel
    rcases of_decide_eq_true (List.all_eq_true.mp split (p,u) candidates) with ok|other
    · exact ok
    · exact False.elim (small p m len hm hl divides scalar minimal nonsemi odd other ξ prim A h c Apos hpos cp cu mean var levels)
  · exact large p m len hm hl divides scalar minimal nonsemi odd (by omega) pu ξ prim A h c Apos hpos cp cu mean var levels

end OMA.R_oeis_a205798_R1
