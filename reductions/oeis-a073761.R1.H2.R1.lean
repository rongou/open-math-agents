import OMAReductions.R_oeis_a073761_R1
import Mathlib
-- Credit: @Aranduil
namespace OMA.R_oeis_a073761_R1_H2_R1
open OMA.S_oeis_a073761 Finset
lemma ten_ne_zero (p : ℕ) (hc : p.Coprime 10) (hp : p.Prime) : (10 : ZMod p) ≠ 0 := by
  intro h
  have hd : p ∣ 10 := (ZMod.natCast_eq_zero_iff 10 p).mp (by norm_cast at h ⊢)
  have := hc.gcd_eq_one
  rw [Nat.gcd_eq_left hd] at this
  exact hp.ne_one this
lemma half_neg {p h : ℕ} (hp : p.Prime) (hh : 0<h) (e : per p=2*h) :
    p ∣ 10^h+1 := by
  have : Fact p.Prime := ⟨hp⟩
  have sq : ((10:ZMod p)^h)^2=1 := by rw [←pow_mul,Nat.mul_comm h 2,←e];exact pow_orderOf_eq_one _
  have hn : (10:ZMod p)^h ≠ 1 := by
    intro bad
    have d := orderOf_dvd_of_pow_eq_one bad
    change per p ∣ h at d
    rw [e] at d
    have := Nat.le_of_dvd hh d
    omega
  have v := (sq_eq_one_iff.mp sq).resolve_left hn
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [v]
  ring

lemma complement {p h i : ℕ} (hp : p.Prime) (hc : p.Coprime 10) (hh : p ∣ 10^h+1) (hi : 0 < i) :
    10^(h+i)/p%10 + 10^i/p%10 = 9 := by
  have : Fact p.Prime := ⟨hp⟩
  let x := 10^i
  let y := 10^(h+i)
  have eqxy : y+x=(10^h+1)*x := by dsimp [x,y];rw [pow_add];ring
  obtain ⟨t,ht⟩ := hh
  have eqt : y+x=p*(t*x) := by rw [eqxy,ht,Nat.mul_assoc]
  have z : x%p ≠ 0 := by
    intro hz
    have yd := Nat.dvd_of_mod_eq_zero hz
    have hx := (ZMod.natCast_eq_zero_iff x p).mpr yd
    have nn := pow_ne_zero i (ten_ne_zero p hc hp)
    apply nn
    simpa [x] using hx
  have rem : (y%p+x%p)%p=0 := by rw [←Nat.add_mod,eqt,Nat.mul_mod_right]
  have ly := Nat.mod_lt y hp.pos
  have lx := Nat.mod_lt x hp.pos
  have full : p≤y%p+x%p := by
    by_contra! less
    rw [Nat.mod_eq_of_lt less] at rem
    omega
  rw [Nat.mod_eq_sub_mod full,Nat.mod_eq_of_lt (by omega)] at rem
  have last : y/p+x/p+1=t*x := by
    have ey := Nat.mod_add_div y p
    have ex := Nat.mod_add_div x p
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    calc p*(y/p+x/p+1) = p*(y/p)+p*(x/p)+(y%p+x%p) := by rw [show y%p+x%p=p by omega];ring
         _ = y+x := by omega
         _ = _ := eqt
  have divt : 10 ∣ t*x := dvd_mul_of_dvd_right (by exact dvd_pow_self 10 hi.ne') t
  rw [←last] at divt
  change y/p%10 + x/p%10=9
  omega

lemma leading_bound {p k : ℕ} (hk : 0<k) (e : per p=10*k) (eqd : Equi p) :
    p ≤ 10^(k+1) := by
  by_contra! large
  let Z := (Icc 1 (per p)).filter fun i => 10^i/p%10=0
  have sub : Icc 1 (k+1) ⊆ Z := by
    intro i hi
    obtain ⟨i0,ii⟩ := mem_Icc.mp hi
    have lt : 10^i<p := (Nat.pow_le_pow_right (by decide : 0<10) ii).trans_lt large
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨i0,by omega⟩,by rw [Nat.div_eq_of_lt lt]⟩
  have sz := card_le_card sub
  have cnt := eqd 0 (by decide)
  change 10*Z.card=per p at cnt
  rw [Nat.card_Icc] at sz
  omega

lemma count_halves {p h d : ℕ} (hp : p.Prime) (hc : p.Coprime 10) (hd : d<10)
    (hh : p ∣ 10^h+1) :
    ((Icc 1 (2*h)).filter (fun i => 10^i/p%10=d)).card =
    ((Icc 1 h).filter (fun i => 10^i/p%10=d)).card +
    ((Icc 1 h).filter (fun i => 10^i/p%10=9-d)).card := by
  let A := Icc 1 h
  let sh := fun i : ℕ => h+i
  have inj : Function.Injective sh := fun _ _ e => Nat.add_left_cancel e
  have span : Icc 1 (2*h)=A ∪ A.image sh := by
    ext i
    simp only [A,sh,mem_Icc,mem_union,mem_image]
    constructor
    · rintro ⟨il,iu⟩
      by_cases small : i≤h
      · exact Or.inl ⟨il,small⟩
      · exact Or.inr ⟨i-h,⟨by omega,by omega⟩,by omega⟩
    · rintro (⟨h1,h2⟩|⟨j,⟨h1,h2⟩,rfl⟩) <;> omega
  have dis : Disjoint A (A.image sh) := by
    rw [disjoint_left]
    intro i hi hj
    obtain ⟨j,jmem,rfl⟩ := mem_image.mp hj
    obtain ⟨lo,up⟩ := mem_Icc.mp jmem
    have := (mem_Icc.mp hi).2
    dsimp [sh] at this
    omega
  have right : (A.image sh).filter (fun i => 10^i/p%10=d) =
      (A.filter (fun i => 10^i/p%10=9-d)).image sh := by
    ext i
    simp only [mem_filter,mem_image]
    constructor
    · rintro ⟨⟨j,hj,rfl⟩,v⟩
      have c := complement hp hc hh (show 0<j from (mem_Icc.mp hj).1)
      change 10^(h+j)/p%10=d at v
      exact ⟨j,⟨hj,by omega⟩,rfl⟩
    · rintro ⟨j,⟨hj,v⟩,rfl⟩
      have c := complement hp hc hh (show 0<j from (mem_Icc.mp hj).1)
      exact ⟨⟨j,hj,rfl⟩,by change 10^(h+j)/p%10=d;omega⟩
  rw [span,filter_union,card_union_of_disjoint (dis.mono (filter_subset _ _) (filter_subset _ _)),
    right,card_image_of_injective _ inj]



lemma digit_residue {p i : ℕ} (hp : p%10=1) (hi : 0 < i) (d : ℕ) (hd : d<10) :
    (10^i%p)%10=d ↔ 10^i/p%10=(10-d)%10 := by
  let x := 10^i
  have a := Nat.mod_add_div x p
  have divt : 10 ∣ x := dvd_pow_self 10 hi.ne'
  have r : x%10=0 := Nat.mod_eq_zero_of_dvd divt
  have s := congrArg (·%10) a
  change (x%p+p*(x/p))%10=x%10 at s
  rw [Nat.add_mod,Nat.mul_mod,hp,one_mul,Nat.mod_mod,r] at s
  change (x%p)%10=d ↔ x/p%10=(10-d)%10
  omega

lemma residue_count {p d : ℕ} (hp : p%10=1) (hd : d<10) (e : Equi p) :
    10*((Icc 1 (per p)).filter fun i => (10^i%p)%10=d).card=per p := by
  have same : ((Icc 1 (per p)).filter fun i => (10^i%p)%10=d) =
      ((Icc 1 (per p)).filter fun i => 10^i/p%10=(10-d)%10) := by
    ext i
    simp only [mem_filter]
    exact and_congr_right (fun m => digit_residue hp (mem_Icc.mp m).1 d hd)
  rw [same]
  exact e _ (Nat.mod_lt _ (by decide))

lemma five_count {p d : ℕ} (hp : p%10=1) (hd : d<5) (e : Equi p) :
    5*((Icc 1 (per p)).filter fun i => (10^i%p)%5=d).card=per p := by
  let A := Icc 1 (per p)
  let L := A.filter fun i => (10^i%p)%10=d
  let R := A.filter fun i => (10^i%p)%10=d+5
  have union : (A.filter fun i => (10^i%p)%5=d)=L ∪ R := by
    ext i
    simp only [L,R,mem_union,mem_filter]
    have v := Nat.mod_mod_of_dvd (10^i%p) (by decide : 5∣10)
    have u := Nat.mod_lt (10^i%p) (by decide : 0<10)
    by_cases hi : i ∈ A <;> simp only [hi,true_and,false_and,or_self]
    omega
  have dis : Disjoint L R := by
    rw [disjoint_left]
    intro i hi hj
    have := (mem_filter.mp hi).2
    have := (mem_filter.mp hj).2
    omega
  change 5*((A.filter fun i => (10^i%p)%5=d).card)=per p
  rw [union,card_union_of_disjoint dis]
  have cl := residue_count hp (show d<10 by omega) e
  have cr := residue_count hp (show d+5<10 by omega) e
  change 10*L.card=per p at cl
  change 10*R.card=per p at cr
  omega

lemma square_orbit {p L : ℕ} (hp : p.Prime) (hL : 0<L) (e : per p=L) (idx : p=2*L+1) :
    (Icc 1 L).image (fun i => 10^i%p) =
    (Icc 1 (p-1)).filter (fun a : ℕ => (a:ZMod p)^(p/2)=1) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero L := ⟨hL.ne'⟩
  have hroot : IsPrimitiveRoot (10:ZMod p) L := e ▸ IsPrimitiveRoot.orderOf _
  have half : p/2=L := by omega
  ext a
  simp only [mem_image,mem_Icc,mem_filter,half]
  constructor
  · rintro ⟨i,⟨il,iu⟩,rfl⟩
    have v : ((10^i%p:ℕ):ZMod p)=(10:ZMod p)^i := by simp
    have q : (((10^i%p:ℕ):ZMod p))^L=1 := by rw [v,←pow_mul,Nat.mul_comm,pow_mul,hroot.pow_eq_one,one_pow]
    refine ⟨⟨?_,by have := Nat.mod_lt (10^i) hp.pos;omega⟩,q⟩
    by_contra! h
    rw [show 10^i%p=0 by omega,Nat.cast_zero,zero_pow hL.ne'] at q
    exact zero_ne_one q
  · rintro ⟨⟨al,au⟩,poweq⟩
    obtain ⟨i,il,eq⟩ := hroot.eq_pow_of_pow_eq_one poweq
    have lift (j : ℕ) (v : (10:ZMod p)^j=(a:ZMod p)) : 10^j%p=a := by
      have vc : ((10^j:ℕ):ZMod p)=(a:ZMod p) := by simpa using v
      have := congrArg ZMod.val vc
      simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt (by omega : a<p)] using this
    by_cases h : i=0
    · subst i
      exact ⟨L,⟨hL,le_rfl⟩,lift L (hroot.pow_eq_one.trans (by simpa using eq))⟩
    · exact ⟨i,⟨by omega,il.le⟩,lift i eq⟩

lemma orbit_inj {p L : ℕ} (hp : p.Prime) (hc : p.Coprime 10) (e : per p=L) :
    Set.InjOn (fun i : ℕ => 10^i%p) ↑(Icc 1 L) := by
  have : Fact p.Prime := ⟨hp⟩
  intro i hi j hj eq
  obtain ⟨il,iu⟩ := mem_Icc.mp hi
  obtain ⟨jl,ju⟩ := mem_Icc.mp hj
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i≠0 by omega)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j≠0 by omega)
  have f : (10:ZMod p)^(i+1)=(10:ZMod p)^(j+1) := by
    simpa using congrArg (fun n : ℕ => (n:ZMod p)) eq
  rw [pow_succ,pow_succ] at f
  apply congrArg Nat.succ
  exact pow_injOn_Iio_orderOf (show i < orderOf (10:ZMod p) by change i<per p;omega)
    (show j < orderOf (10:ZMod p) by change j<per p;omega) (mul_right_cancel₀ (ten_ne_zero p hc hp) f)

lemma square_five_count {p L d : ℕ} (hp : p.Prime) (hc : p.Coprime 10)
    (hL : 0<L) (e : per p=L) (idx : p=2*L+1) (p1 : p%10=1) (hd : d<5) (eqd : Equi p) :
    5*((Icc 1 (p-1)).filter (fun a : ℕ => (a:ZMod p)^(p/2)=1 ∧ a%5=d)).card=L := by
  let A := Icc 1 L
  let r := fun i : ℕ => 10^i%p
  have same : (Icc 1 (p-1)).filter (fun a : ℕ => (a:ZMod p)^(p/2)=1 ∧ a%5=d) =
      (A.filter (fun i => (r i)%5=d)).image r := by
    have old := square_orbit hp hL e idx
    ext a
    simp only [mem_filter,mem_image,mem_Icc]
    constructor
    · rintro ⟨m,hs,v⟩
      have ap : a ∈ (Icc 1 L).image r := by rw [show (Icc 1 L).image r=_ from old];exact mem_filter.mpr ⟨mem_Icc.mpr m,hs⟩
      obtain ⟨i,hi,ri⟩ := mem_image.mp ap
      exact ⟨i,⟨hi,ri ▸ v⟩,ri⟩
    · rintro ⟨i,⟨hi,v⟩,rfl⟩
      have ap : r i ∈ (Icc 1 L).image r := mem_image.mpr ⟨i,hi,rfl⟩
      rw [show (Icc 1 L).image r=_ from old] at ap
      exact ⟨mem_Icc.mp (mem_filter.mp ap).1,(mem_filter.mp ap).2,v⟩
  rw [same,card_image_of_injOn ((orbit_inj hp hc e).mono (by exact_mod_cast filter_subset _ _))]
  simpa only [A,r,←e] using five_count p1 hd eqd

/-- Uniform residues modulo five in the quadratic residues would annihilate the
first generalized Bernoulli number of the product of the quadratic character
modulo p and a primitive odd quartic character modulo five. -/
def H1 : Prop := ∀ p k : ℕ, p.Prime → 0<k → p=20*k+1 →
    ∃ d : ℕ, d<5 ∧ 5*((Icc 1 (p-1)).filter
      (fun a : ℕ => (a:ZMod p)^(p/2)=1 ∧ a%5=d)).card ≠ 10*k

/-- For larger index, search prime divisors of one explicit integer per k.
The denominator bound and the five first-half digit tests are necessary. -/
def H2 : Prop := ∀ p k : ℕ, p.Prime → 0<k → 20*k+1<p → p≤10^(k+1) →
    p ∣ 10^(5*k)+1 → ∃ d : ℕ, d<5 ∧
    ((Icc 1 (5*k)).filter (fun i => 10^i/p%10=d)).card +
      ((Icc 1 (5*k)).filter (fun i => 10^i/p%10=9-d)).card ≠ k

theorem main : H1 → H2 → OMA.R_oeis_a073761_R1.H2 := by
  intro quad large p hp hc hdiv eqd
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k,e⟩ := hdiv
  have po := hp.one_lt
  have dv := ZMod.orderOf_dvd_card_sub_one (ten_ne_zero p hc hp)
  change per p ∣ p-1 at dv
  have perpos := Nat.pos_of_dvd_of_pos dv (by omega)
  obtain ⟨m,em⟩ := dv
  have kpos : 0<k := by omega
  by_contra nf
  have m2 : 2 ≤ m := by
    by_contra! h
    interval_cases m <;> simp_all <;> omega
  have base : p%10=1 := by
    have : p=10*(k*m)+1 := by rw [←Nat.mul_assoc,←e,←em];omega
    omega
  by_cases two : m=2
  · have idx : p=20*k+1 := by subst m;omega
    obtain ⟨d,hd,diff⟩ := quad p k hp kpos idx
    exact diff (square_five_count hp hc (by omega) e (by omega) base hd eqd)
  · have big : 20*k+1<p := by
      have h := Nat.mul_le_mul_left (10*k) (show 3 ≤ m by omega)
      rw [←e,←em] at h
      omega
    have hdv := half_neg hp (show 0<5*k by omega) (show per p=2*(5*k) by omega)
    obtain ⟨d,hd,diff⟩ := large p k hp kpos big (leading_bound kpos e eqd) hdv
    have half := count_halves hp hc (show d<10 by omega) hdv
    have cnt := eqd d (by omega)
    rw [show per p=2*(5*k) by omega,half] at cnt
    omega

end OMA.R_oeis_a073761_R1_H2_R1
