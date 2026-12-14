import OMAStatements.S_mo_504280

/-!
# Congruence obstructions and consecutive integers with digit-disjoint factors

Jack Edward Tisdell asked whether a fixed base permits arbitrarily long runs of
integers factoring into two numbers greater than one with disjoint digit sets.
@vubui registered the problem. Matthew Bolan and Tisdell identified nine bases
with last-digit or two-digit obstructions, extending NooneAtAll3's decimal
argument (Puzzling Stack Exchange question 134903). Bateman and Low (1965)
classified the moduli for which all units square to one. @nijv's project desk
note checked powers 7, 49 and 343 computationally.

We classify the bases in which every arithmetic progression contains cute
numbers. Outside 2, 3, 4, 5, 6, 8, 10, 12 and 24 every class contains products
with both factors arbitrarily large. In each exceptional base a progression
contains no cute numbers. This separates single congruence obstructions from
the open problem of realizing many offsets at once.

For a nonzero terminal residue choose x,y with x a unit and y different from
0, x and -x. Put two adjacent digits containing x in one alphabet and their
complement, containing y, in the other. In lifting a product by one digit, the
two candidate digits for the second factor cannot both be forbidden, since
otherwise y/x would be 0, 1 or -1. Repeated blocks with two adjacent digits
also adjust each factor independently modulo the part of the modulus coprime
to the base. Powers of the base can be absorbed by the alphabet containing 0.

For k>0 let B(k) be the least nonexceptional base for which some interval of
length k² has fewer than k non-cute numbers. H1 holds: the interval starting
at (k²+2)!(k²+2)+2 works for every sufficiently large base. Its entries have
explicit distinct one-digit factors. The registered conjecture is equivalent
to H2: the sequence B(k) has a bounded infinite subsequence. Partitioning a
witness interval into k blocks of length k and using finite pigeonhole proves
the forward implication from H2 to a fixed base with arbitrarily long runs.
-/

namespace OMA.CuteCongruence

/-- Two disjoint alphabets and terminal digits whose product can lift through each power of b. -/
private structure Profile (b : ℕ) where
  A : Set ℕ
  B : Set ℕ
  a : ℕ
  c : ℕ
  ha : a ∈ A
  hc : c ∈ B
  ltA : ∀ d ∈ A, d < b
  ltB : ∀ d ∈ B, d < b
  sep : ∀ d ∈ A, d ∉ B
  lift : ∀ w : ZMod b, ∃ i ∈ A, ∃ j ∈ B,
    (i : ZMod b) * c + (j : ZMod b) * a = w

private def value (b : ℕ) (l : List ℕ) : ℕ := Nat.ofDigits b l

@[simp] private theorem value_single (b i : ℕ) : value b [i] = i := Nat.ofDigits_singleton

private theorem value_append (b : ℕ) (x y : List ℕ) : value b (x++y) = value b x + b^x.length * value b y := Nat.ofDigits_append

private def allowed (S : Set ℕ) (l : List ℕ) : Prop := ∀ d ∈ l, d ∈ S

private theorem allowed_snoc {S : Set ℕ} {l : List ℕ} (h : allowed S l) {d : ℕ} (hd : d ∈ S) :
    allowed S (l ++ [d]) := by
  intro e he
  rcases List.mem_append.mp he with h₁ | h₂
  · exact h _ h₁
  · simpa using (List.mem_singleton.mp h₂).symm ▸ hd

private theorem int_multiple {b : ℕ} (z : ℤ) (e : (z : ZMod b) = 0) : ∃ t : ℤ, z = b*t :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd z b).mp e

private theorem lift_words {b : ℕ} (P : Profile b) (r : ℕ)
    (start : (P.a : ZMod b)*P.c = (r : ZMod b)) (k : ℕ) :
    ∃ x y : List ℕ, x.length = k+1 ∧ y.length = k+1 ∧ allowed P.A x ∧ allowed P.B y ∧
      (value b x : ZMod b) = P.a ∧ (value b y : ZMod b) = P.c ∧
      ∃ t : ℤ, (value b x : ℤ) * (value b y : ℤ) - r = (b:ℤ)^(k+1)*t := by
  induction k with
  | zero =>
    obtain ⟨t,ht⟩ := int_multiple (b := b) ((P.a:ℤ)*P.c-r) (by push_cast; exact sub_eq_zero.mpr start)
    refine ⟨[P.a],[P.c],rfl,rfl,?_,?_,?_,?_,t,?_⟩
    · simpa [allowed] using P.ha
    · simpa [allowed] using P.hc
    · simp
    · simp
    · simpa using ht
  | succ k ih =>
    obtain ⟨x,y,hx,hy,ax,ay,cx,cy,t,ht⟩ := ih
    obtain ⟨i,hi,j,hj,adj⟩ := P.lift (-(t : ZMod b))
    have hzero : ((t + (i:ℤ) * (value b y:ℤ) + (j:ℤ) * (value b x:ℤ) : ℤ) : ZMod b) = 0 := by
      push_cast
      rw [cx,cy,add_assoc,adj,add_neg_cancel]
    obtain ⟨u,hu⟩ := int_multiple _ hzero
    refine ⟨x++[i],y++[j],by simp [hx],by simp [hy],allowed_snoc ax hi,allowed_snoc ay hj,?_,?_,u+(b:ℤ)^k*i*j,?_⟩
    · simp [value_append,hx,cx]
    · simp [value_append,hy,cy]
    · simp only [value_append,value_single,hx,hy,Nat.cast_add,Nat.cast_mul,Nat.cast_pow]
      linear_combination ht + (b:ℤ)^(k+1) * hu


private def blocks (l : List ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => l ++ blocks l n

@[simp] private theorem length_blocks (l : List ℕ) (n : ℕ) : (blocks l n).length = l.length*n := by
  induction n with
  | zero => simp [blocks]
  | succ n ih => simp [blocks,ih,Nat.mul_succ,Nat.add_comm]

private theorem blocks_allowed {S : Set ℕ} (l : List ℕ) (h : allowed S l) (n : ℕ) :
    allowed S (blocks l n) := by
  induction n with
  | zero => simp [blocks,allowed]
  | succ n ih =>
    intro x hx
    exact (List.mem_append.mp hx).elim (h _) (ih _)

private theorem value_blocks {b h : ℕ} (l : List ℕ) (n : ℕ) (period : (b:ZMod h)^l.length = 1) :
    (value b (blocks l n) : ZMod h) = n*(value b l : ZMod h) := by
  induction n with
  | zero => simp [blocks,value]
  | succ n ih => simp [blocks,value_append,period,ih]; ring

private theorem high_word {b h d N : ℕ} [NeZero h] (co : Nat.Coprime b h) (S : Set ℕ)
    (hd : d ∈ S) (hs : d+1 ∈ S) (target : ZMod h) :
    ∃ l : List ℕ, allowed S l ∧ (value b l : ZMod h) = target ∧ N < l.length ∧
      ∃ v, l = v ++ [d+1] := by
  let e := h.totient
  have ep : 0 < e := Nat.totient_pos.mpr (NeZero.pos h)
  have power : (b:ZMod h)^e=1 := by
    simpa using (ZMod.natCast_eq_natCast_iff (b^e) 1 h).mpr (Nat.ModEq.pow_totient co)
  let low := d :: List.replicate (e-1) d
  let high := (d+1) :: List.replicate (e-1) d
  have ll : low.length=e := by simp [low]; omega
  have hl : high.length=e := by simp [high]; omega
  have la : allowed S low := by simp [allowed,low,hd]
  have ha : allowed S high := by simp [allowed,high,hs,hd]
  have inc : value b high = value b low + 1 := by simp [value,Nat.ofDigits_cons,high,low]; omega
  let n := h*(N+1)
  let t := (target-(d+1:ℕ)).val
  have tcast : (t:ZMod h) = target-(d+1:ℕ) := ZMod.natCast_zmod_val _
  have tl : t ≤ n := by have h₁ := (target-(d+1:ℕ)).val_lt; dsimp [n,t]; nlinarith
  let v := blocks high t ++ blocks low (n-t)
  have vl : v.length=e*n := by simp [v,hl,ll,←Nat.mul_add,Nat.add_sub_of_le tl]
  have va : allowed S v := by
    intro x hx
    exact (List.mem_append.mp hx).elim (blocks_allowed high ha t x) (blocks_allowed low la (n-t) x)
  have pc : (b:ZMod h)^(e*t)=1 := by simp [pow_mul,power]
  have pn : (b:ZMod h)^(e*n)=1 := by simp [pow_mul,power]
  have nc : (n:ZMod h)=0 := by simp [n]
  refine ⟨v++[d+1],allowed_snoc va hs,?_,?_,v,rfl⟩
  · simp only [value_append,value_single,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,vl,pn,one_mul,
      v,length_blocks,hl,pc,value_blocks high t (hl ▸ power),value_blocks low (n-t) (ll ▸ power),inc,Nat.cast_sub tl,nc]
    push_cast at tcast ⊢
    linear_combination tcast
  · simp [vl,n]
    exact (Nat.le_succ N).trans ((Nat.le_mul_of_pos_left (N+1) (NeZero.pos h)).trans (Nat.le_mul_of_pos_left _ ep))


private theorem extend_digits {b h d N : ℕ} [NeZero h] (hb : 1 < b) (co : b.Coprime h)
    (S : Set ℕ) (bound : ∀ i ∈ S, i < b) (hd : d ∈ S) (hs : d+1 ∈ S)
    (x : List ℕ) (ax : allowed S x) (target : ZMod h) : ∃ z : ℕ,
      N < z ∧ allowed S (Nat.digits b z) ∧ (z:ZMod h) = target ∧ z ≡ value b x [MOD b^x.length] := by
  let u : ZMod h := (b^x.length : ℕ)
  have inv : u * u⁻¹ = 1 := ZMod.coe_mul_inv_eq_one _ (co.pow_left _)
  obtain ⟨l,al,hl,len,v,rfl⟩ := high_word (N := N) co S hd hs (u⁻¹*(target-value b x))
  let digits := x ++ (v ++ [d+1])
  have ad : allowed S digits := by
    intro y hy
    exact (List.mem_append.mp hy).elim (ax _) (al _)
  have eq : Nat.digits b (value b digits) = digits := by
    apply Nat.digits_ofDigits b hb digits (fun i hi => bound i (ad i hi))
    simp [digits]
  refine ⟨value b digits,?_,by rw [eq]; exact ad,?_,?_⟩
  · have hn : N ≤ v.length := by simpa using len
    have hh : v.length < b^v.length := Nat.lt_pow_self hb
    have hp : 0 < b^x.length := by positivity
    simp only [digits,value_append,value_single]
    have left := Nat.le_mul_of_pos_left (value b v + b^v.length*(d+1)) hp
    have right := Nat.le_mul_of_pos_right (b^v.length) (Nat.succ_pos d)
    exact ((hn.trans_lt hh).trans_le right).trans_le ((Nat.le_add_left _ _).trans (left.trans (Nat.le_add_left _ _)))
  · change ((value b (x ++ (v++[d+1])) : ℕ) : ZMod h) = _
    rw [value_append,Nat.cast_add,Nat.cast_mul,hl]
    change _ + u * (u⁻¹ * _) = _
    rw [← mul_assoc,inv,one_mul]; ring
  · simp [digits,value_append,Nat.ModEq]

private theorem split_modulus (b m : ℕ) (hm : 0 < m) :
    ∃ s h k : ℕ, m=s*h ∧ s ∣ b^k ∧ b.Coprime h ∧ 0 < h := by
  induction m using Nat.recOnMul with
  | zero => omega
  | one => exact ⟨1,1,0,by simp,by simp,by simp,by decide⟩
  | prime p pp =>
    by_cases hp : p ∣ b
    · exact ⟨p,1,1,by simp,by simpa using hp,by simp,by decide⟩
    · exact ⟨1,p,0,by simp,by simp,(pp.coprime_iff_not_dvd.mpr hp).symm,pp.pos⟩
  | mul a c ia ic =>
    obtain ⟨s,h,k,ha,da,ca,pa⟩ := ia (Nat.pos_of_mul_pos_right hm)
    obtain ⟨t,j,l,hc,dc,cc,pc⟩ := ic (Nat.pos_of_mul_pos_left hm)
    exact ⟨s*t,h*j,k+l,by rw [ha,hc]; ring,by rw [pow_add]; exact Nat.mul_dvd_mul da dc,
      ca.mul_right cc,Nat.mul_pos pa pc⟩

private theorem from_profile {b s h k r N : ℕ} [NeZero h] (hb : 1 < b) (sd : s ∣ b^k)
    (co : b.Coprime h) (P : Profile b) (start : (P.a:ZMod b)*P.c = r)
    (richA : ∃ d, d ∈ P.A ∧ d+1 ∈ P.A) (richB : ∃ d, d ∈ P.B ∧ d+1 ∈ P.B) :
    ∃ x y : ℕ, N < x ∧ N < y ∧ allowed P.A (Nat.digits b x) ∧ allowed P.B (Nat.digits b y) ∧
      x*y ≡ r [MOD s*h] := by
  obtain ⟨a,c,la,lc,aa,ac,_,_,t,ht⟩ := lift_words P r start k
  obtain ⟨d,hd,hs⟩ := richA
  obtain ⟨e,he,ht'⟩ := richB
  obtain ⟨x,xpos,ax,cx,dx⟩ := extend_digits (N := N) hb co P.A P.ltA hd hs a aa 1
  obtain ⟨y,ypos,ay,cy,dy⟩ := extend_digits (N := N) hb co P.B P.ltB he ht' c ac r
  rw [la] at dx; rw [lc] at dy
  have low : value b a * value b c ≡ r [MOD b^(k+1)] := by
    rw [Nat.modEq_iff_dvd]
    exact ⟨-t,by push_cast; linear_combination -ht⟩
  have broad : x*y ≡ r [MOD b^(k+1)] := (dx.mul dy).trans low
  have high : x*y ≡ r [MOD h] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simp [cx,cy])
  have both := (Nat.modEq_and_modEq_iff_modEq_mul (co.pow_left (k+1))).mp ⟨broad,high⟩
  have sd' : s ∣ b^(k+1) := sd.trans (by rw [pow_succ]; exact dvd_mul_right _ _)
  exact ⟨x,y,xpos,ypos,ax,ay,both.of_dvd (Nat.mul_dvd_mul sd' (dvd_refl h))⟩


private theorem adjacent_profile {b a c d : ℕ} [NeZero b] (hb : 7 ≤ b) (_ha : a < b) (hc : c < b)
    (hd : d+1 < b) (ain : a=d ∨ a=d+1) (c₀ : c≠d) (c₁ : c≠d+1) (unit : a.Coprime b)
    (nz : (c:ZMod b)≠0) (ne : (c:ZMod b)≠a) (nn : (c:ZMod b)≠-(a:ZMod b)) :
    ∃ P : Profile b, P.a=a ∧ P.c=c ∧ (0∈P.A ∨ 0∈P.B) ∧
      (∃ e, e∈P.A ∧ e+1∈P.A) ∧ (∃ e, e∈P.B ∧ e+1∈P.B) := by
  let S : Set ℕ := {i | i=d ∨ i=d+1}
  let T : Set ℕ := {i | i < b ∧ i≠d ∧ i≠d+1}
  have lifting : ∀ w : ZMod b, ∃ i∈S, ∃ j∈T, (i:ZMod b)*c+(j:ZMod b)*a=w := by
    intro w
    let f (i : ℕ) : ZMod b := (w-(i:ZMod b)*c)*(a:ZMod b)⁻¹
    have good (i : ℕ) : (i:ZMod b)*c+f i*a=w := by
      dsimp [f]; rw [mul_assoc, mul_comm (a:ZMod b)⁻¹, ZMod.coe_mul_inv_eq_one _ unit]; ring
    by_contra! no
    have bad (i : ℕ) (hi : i∈S) : f i=(d:ZMod b) ∨ f i=(d+1:ℕ) := by
      by_contra! contra
      have okt : (f i).val∈T := ⟨(f i).val_lt,fun h => contra.1 (by rw [←ZMod.natCast_zmod_val (f i),h]),
        fun h => contra.2 (by rw [←ZMod.natCast_zmod_val (f i),h])⟩
      exact no i hi (f i).val okt (by simpa using good i)
    have g₀ := good d
    have g₁ := good (d+1)
    rcases bad d (Or.inl rfl) with h|h <;> rcases bad (d+1) (Or.inr rfl) with j|j <;>
      rw [h] at g₀ <;> rw [j] at g₁ <;> push_cast at g₀ g₁
    · apply nz; linear_combination g₁-g₀
    · apply nn; linear_combination g₁-g₀
    · apply ne; linear_combination g₁-g₀
    · apply nz; linear_combination g₁-g₀
  let P : Profile b := {
    A := S
    B := T
    a := a
    c := c
    ha := ain
    hc := ⟨hc,c₀,c₁⟩
    ltA := by intro i hi; rcases hi with rfl|rfl <;> omega
    ltB := fun _ h => h.1
    sep := by intro i hi hj; exact hi.elim hj.2.1 hj.2.2
    lift := lifting }
  refine ⟨P,rfl,rfl,?_,⟨d,Or.inl rfl,Or.inr rfl⟩,?_⟩
  · by_cases e : d=0
    · exact Or.inl (Or.inl e.symm)
    · exact Or.inr ⟨by omega,by omega,by omega⟩
  · by_cases e : 2 ≤ d
    · exact ⟨0,⟨by omega,by omega,by omega⟩,⟨by omega,by omega,by omega⟩⟩
    · exact ⟨3,⟨by omega,by omega,by omega⟩,⟨by omega,by omega,by omega⟩⟩

private theorem pick_alphabet {b a c : ℕ} [NeZero b] (hb : 7 ≤ b) (ha : 0 < a) (ha' : a+1 < b)
    (hc : c < b) (unit : a.Coprime b) (nz : (c:ZMod b)≠0) (ne : (c:ZMod b)≠a)
    (nn : (c:ZMod b)≠-(a:ZMod b)) :
    ∃ P : Profile b, P.a=a ∧ P.c=c ∧ (0∈P.A ∨ 0∈P.B) ∧
      (∃ e, e∈P.A ∧ e+1∈P.A) ∧ (∃ e, e∈P.B ∧ e+1∈P.B) := by
  have cn : c≠a := fun h => ne (by rw [h])
  by_cases hs : c=a+1
  · apply adjacent_profile (d:=a-1) hb (by omega) hc (by omega) (Or.inr (by omega)) (by omega) (by omega) unit nz ne nn
  · exact adjacent_profile (d:=a) hb (by omega) hc ha' (Or.inl rfl) cn hs unit nz ne nn


/-- A unit whose square is neither plus nor minus one. -/
private def HasDigitUnit (b : ℕ) : Prop := ∃ u : ℕ, 0 < u ∧ u+1 < b ∧ u.Coprime b ∧
    (u:ZMod b)^2≠1 ∧ (u:ZMod b)^2≠-1

private theorem get_profile {b r : ℕ} [NeZero b] (hb : 7 ≤ b) (hu : HasDigitUnit b) (hr : ¬b∣r) :
    ∃ P : Profile b, (P.a:ZMod b)*P.c=r ∧ (0∈P.A ∨ 0∈P.B) ∧
      (∃ e, e∈P.A ∧ e+1∈P.A) ∧ (∃ e, e∈P.B ∧ e+1∈P.B) := by
  have nz : (r:ZMod b)≠0 := fun h => hr ((ZMod.natCast_eq_zero_iff r b).mp h)
  by_cases special : (r:ZMod b)=1 ∨ (r:ZMod b)=-1
  · obtain ⟨u,up,ub,uc,one,minus⟩ := hu
    let c := ((r:ZMod b)*(u:ZMod b)⁻¹).val
    have calc' : (u:ZMod b)*c = (r:ZMod b) := by
      simp only [c,ZMod.natCast_zmod_val]; rw [mul_left_comm,ZMod.coe_mul_inv_eq_one _ uc,mul_one]
    have cnz : (c:ZMod b)≠0 := fun h => nz (by rw [←calc',h,mul_zero])
    have cne : (c:ZMod b)≠u := by
      intro h; rw [h,←pow_two] at calc'; exact special.elim (fun z => one (calc'.trans z)) (fun z => minus (calc'.trans z))
    have cnn : (c:ZMod b)≠-(u:ZMod b) := by
      intro h; rw [h,mul_neg,←pow_two] at calc'
      rcases special with hi|hi
      · apply minus; linear_combination -calc'-hi
      · apply one; linear_combination -calc'-hi
    obtain ⟨P,pa,pc,h⟩ := pick_alphabet (c:=c) hb up ub (ZMod.val_lt _) uc cnz cne cnn
    exact ⟨P,by rw [pa,pc]; exact calc',h⟩
  · let c := (r:ZMod b).val
    have he : (c:ZMod b)=(r:ZMod b) := ZMod.natCast_zmod_val _
    obtain ⟨P,pa,pc,h⟩ := pick_alphabet (a:=1) (c:=c) hb (by decide) (by omega) (ZMod.val_lt _) (Nat.coprime_one_left _)
      (by simpa [he] using nz) (by simpa [he] using fun eq => special (Or.inl eq))
      (by simpa [he] using fun eq => special (Or.inr eq))
    exact ⟨P,by simp [pa,pc,he],h⟩

private theorem allow_shift {S : Set ℕ} {b x : ℕ} (hb : 1 < b) (px : 0 < x) (ax : allowed S (Nat.digits b x))
    (zero : 0∈S) (v : ℕ) : allowed S (Nat.digits b (b^v*x)) := by
  rw [Nat.digits_base_pow_mul hb px]
  intro i hi
  rcases List.mem_append.mp hi with l|r
  · exact (List.eq_of_mem_replicate l) ▸ zero
  · exact ax i r

/-- Every arithmetic progression meets the set of digit-disjoint products, even if
both factors are required to exceed an arbitrary prescribed bound. -/
theorem arithmetic_progressions {b : ℕ} (hb : 7 ≤ b) (hu : HasDigitUnit b)
    (m r N : ℕ) (hm : 0 < m) : ∃ x y : ℕ, N < x ∧ N < y ∧ 1 < x ∧ 1 < y ∧
      List.Disjoint (Nat.digits b x) (Nat.digits b y) ∧ x*y ≡ r [MOD m] := by
  have : NeZero b := ⟨by omega⟩
  obtain ⟨s,h,k,hmul,sd,co,hp⟩ := split_modulus b m hm
  have : NeZero h := ⟨hp.ne'⟩
  obtain ⟨v,q,dq,ht⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n:=r+m) (by omega) b (by omega)
  obtain ⟨P,start,zero,l,rh⟩ := get_profile hb hu dq
  obtain ⟨x,y,px,py,ax,ay,con⟩ := from_profile (N:=max N 1) (by omega) sd co P start l rh
  have mx : N < x := lt_of_le_of_lt (le_max_left ..) px
  have my : N < y := lt_of_le_of_lt (le_max_left ..) py
  have ox : 1 < x := lt_of_le_of_lt (le_max_right ..) px
  have oy : 1 < y := lt_of_le_of_lt (le_max_right ..) py
  have congr : b^v*(x*y) ≡ r [MOD m] := by
    rw [←hmul] at con
    have he := con.mul_left (b^v)
    exact he.trans (by rw [←ht]; simp [Nat.ModEq])
  have bp : 0 < b^v := by positivity
  rcases zero with za|zb
  · have ax' := allow_shift (by omega) (by omega) ax za v
    have big := Nat.le_mul_of_pos_left x bp
    exact ⟨b^v*x,y,by omega,my,by omega,oy,fun _ i j => P.sep _ (ax' _ i) (ay _ j),by simpa [mul_assoc] using congr⟩
  · have ay' := allow_shift (by omega) (by omega) ay zb v
    have big := Nat.le_mul_of_pos_left y bp
    exact ⟨x,b^v*y,mx,by omega,ox,by omega,fun _ i j => P.sep _ (ax _ i) (ay' _ j),by simpa [mul_left_comm] using congr⟩

/-- In particular, actual cute numbers are arbitrarily large in every residue class. -/
theorem cute_in_every_class {b : ℕ} (hb : 7 ≤ b) (hu : HasDigitUnit b) (m r N : ℕ) (hm : 0 < m) :
    ∃ n : ℕ, N < n ∧ OMA.S_mo_504280.IsCute b n ∧ n ≡ r [MOD m] := by
  obtain ⟨x,y,px,_,_,oy,disj,con⟩ := arithmetic_progressions hb hu m r (max N 1) hm
  have big := Nat.le_mul_of_pos_right x (by omega : 0 < y)
  exact ⟨x*y,by omega,⟨x,y,by omega,oy,rfl,disj⟩,con⟩


/-- The bases with known obstructions from the last one or two digits. -/
private def Exceptional (b : ℕ) : Prop := b ∈ ([2,3,4,5,6,8,10,12,24] : List ℕ)

private theorem lift_unit {d b : ℕ} [NeZero b] (hb : 2 ≤ b) (db : d ∣ b) (hd : HasDigitUnit d) : HasDigitUnit b := by
  obtain ⟨u,_,_,hu,one,minus⟩ := hd
  let z := ZMod.unitOfCoprime u hu
  obtain ⟨v,hv⟩ := ZMod.unitsMap_surjective db z
  let f := ZMod.castHom db (ZMod d)
  have mapv : f (v:ZMod b)=(u:ZMod d) := by
    change ((ZMod.unitsMap db v : (ZMod d)ˣ) : ZMod d) = _
    rw [hv]; rfl
  have no1 : (v:ZMod b)^2≠1 := by
    intro h; apply one; simpa [mapv] using congrArg f h
  have no2 : (v:ZMod b)^2≠-1 := by
    intro h; apply minus; simpa [mapv] using congrArg f h
  let a := (v:ZMod b).val
  have eq : (a:ZMod b)=(v:ZMod b) := ZMod.natCast_zmod_val _
  have ac : a.Coprime b := ZMod.val_coe_unit_coprime v
  have ab : a < b := ZMod.val_lt _
  have ap : 0 < a := by
    by_contra! h
    have h₁ : a=0 := by omega
    rw [h₁,Nat.coprime_zero_left] at ac
    omega
  have sm : a+1 < b := by
    by_contra! h
    have h₁ : a+1=b := by omega
    have h₂ : (v:ZMod b)+1=0 := by rw [←eq,←Nat.cast_one,←Nat.cast_add,h₁,ZMod.natCast_self]
    apply no1; have he : (v:ZMod b)=-1 := by linear_combination h₂
    rw [he]; ring
  exact ⟨a,ap,sm,ac,by simpa only [eq] using no1,by simpa only [eq] using no2⟩

private theorem odd_unit {b : ℕ} (hb : 7 ≤ b) (odd : Odd b) : HasDigitUnit b := by
  have h4 : (4:ZMod b)≠1 := by
    intro h
    have hn : (4:ℕ) % b = 1 % b := (ZMod.natCast_eq_natCast_iff' 4 1 b).mp (by simpa using h)
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at hn; omega
  have h5 : (5:ZMod b)≠0 := by
    intro h; have d := (ZMod.natCast_eq_zero_iff 5 b).mp (by simpa using h); have := Nat.le_of_dvd (by decide) d; omega
  refine ⟨2,by decide,by omega,Nat.coprime_two_left.mpr odd,?_,?_⟩
  · norm_num at h4 ⊢; exact h4
  · intro h; apply h5; linear_combination h

private theorem divisor_of_120 {b : ℕ} (hb : 0 < b) (pbig : ∀ p, p.Prime → p ∣ b → p<7)
    (n16 : ¬16∣b) (n9 : ¬9∣b) (n25 : ¬25∣b) : b ∣ 120 := by
  apply (Nat.factorization_le_iff_dvd hb.ne' (by decide)).mp
  intro p
  by_cases hz : b.factorization p=0
  · simp [hz]
  have hne := mt (Nat.factorization_eq_zero_iff b p).mpr hz
  push Not at hne
  obtain ⟨pp,pd,_⟩ := hne
  have small := pbig p pp pd
  have pc : p=2 ∨ p=3 ∨ p=5 := by
    have pr : ∀ i : Fin 7, i.val.Prime → i.val=2 ∨ i.val=3 ∨ i.val=5 := by decide
    exact pr ⟨p,small⟩ pp
  rcases pc with rfl|rfl|rfl
  · have lim : ¬4 ≤ b.factorization 2 := fun h => n16 ((Nat.prime_two.pow_dvd_iff_le_factorization hb.ne').mpr h)
    have low : 3 ≤ (120:ℕ).factorization 2 := (Nat.prime_two.pow_dvd_iff_le_factorization (by decide)).mp (by decide)
    omega
  · have lim : ¬2 ≤ b.factorization 3 := fun h => n9 ((Nat.prime_three.pow_dvd_iff_le_factorization hb.ne').mpr h)
    have low : 1 ≤ (120:ℕ).factorization 3 := (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by decide)
    omega
  · have lim : ¬2 ≤ b.factorization 5 := fun h => n25 (((by decide : (5:ℕ).Prime).pow_dvd_iff_le_factorization hb.ne').mpr h)
    have low : 1 ≤ (120:ℕ).factorization 5 := ((by decide : (5:ℕ).Prime).pow_dvd_iff_le_factorization (by decide)).mp (by decide)
    omega

/-- Classification of all bases to which the lifting construction applies. -/
theorem nonexceptional_has_unit {b : ℕ} (hb : 2 ≤ b) (no : ¬Exceptional b) : 7 ≤ b ∧ HasDigitUnit b := by
  have lo : 7 ≤ b := by by_contra! h; interval_cases b <;> simp [Exceptional] at no
  have : NeZero b := ⟨by omega⟩
  refine ⟨lo,?_⟩
  by_cases pp : ∃ p, p.Prime ∧ p ∣ b ∧ 7 ≤ p
  · obtain ⟨p,prime,d,lower⟩ := pp
    apply lift_unit hb d (odd_unit lower (prime.odd_of_ne_two (by omega)))
  push Not at pp
  by_cases h16 : 16∣b
  · exact lift_unit hb h16 ⟨3,by decide,by decide,by decide,by decide,by decide⟩
  by_cases h9 : 9∣b
  · exact lift_unit hb h9 ⟨2,by decide,by decide,by decide,by decide,by decide⟩
  by_cases h25 : 25∣b
  · exact lift_unit hb h25 ⟨2,by decide,by decide,by decide,by decide,by decide⟩
  by_cases h15 : 15∣b
  · exact lift_unit hb h15 ⟨2,by decide,by decide,by decide,by decide,by decide⟩
  by_cases h20 : 20∣b
  · exact lift_unit hb h20 ⟨3,by decide,by decide,by decide,by decide,by decide⟩
  have d := divisor_of_120 (by omega) pp h16 h9 h25
  have upper := Nat.le_of_dvd (by decide) d
  have fin : ∀ v : Fin 121, 2 ≤ v.val → v.val ∣ 120 → ¬15∣v.val → ¬20∣v.val →
      v.val ∈ ([2,3,4,5,6,8,10,12,24]:List ℕ) := by decide
  exact (no (fin ⟨b,by omega⟩ hb d h15 h20)).elim

end OMA.CuteCongruence

namespace OMA.CuteCongruence

private theorem first_digit {b x : ℕ} (hb : 1 < b) (hx : 0 < x) : x%b ∈ Nat.digits b x := by
  rw [Nat.digits_eq_cons_digits_div hb hx.ne']; simp

private theorem second_digit {b x : ℕ} (hb : 1 < b) (hx : b ≤ x) : x/b%b ∈ Nat.digits b x := by
  rw [Nat.digits_eq_cons_digits_div hb (by omega)]
  exact List.mem_cons_of_mem _ (first_digit hb (Nat.div_pos hx (by omega)))

private theorem one_obstruction {b : ℕ} (hb : 1 < b)
    (cert : ∀ i j : Fin b, (i.val*j.val)%b=1 → i=j) :
    ∀ n : ℕ, n ≡ 1 [MOD b] → ¬OMA.S_mo_504280.IsCute b n := by
  rintro _ e ⟨x,y,hx,hy,rfl,d⟩
  let i : Fin b := ⟨x%b,Nat.mod_lt _ (by omega)⟩
  let j : Fin b := ⟨y%b,Nat.mod_lt _ (by omega)⟩
  have eq : (i.val*j.val)%b=1 := by
    dsimp [i,j]; rw [←Nat.mul_mod]; exact Eq.trans e (Nat.mod_eq_of_lt hb)
  have same : x%b=y%b := congrArg Fin.val (cert i j eq)
  exact d (first_digit hb (by omega : 0 < x)) (same ▸ first_digit hb (by omega : 0 < y))

private def TwoCertificate (b : ℕ) : Prop := ∀ i j : Fin (b*b), (i.val*j.val)%(b*b)=b-1 →
    i.val%b=j.val%b ∨ i.val%b=j.val/b ∨ i.val/b=j.val%b ∨ i.val/b=j.val/b

private instance (b : ℕ) : Decidable (TwoCertificate b) := by unfold TwoCertificate; infer_instance

private theorem two_obstruction {b r : ℕ} (hb : 1 < b) (hr : r.Prime) (large : b < r)
    (tail : r%(b*b)=b-1) (cert : TwoCertificate b) :
    ∀ n : ℕ, n ≡ r [MOD b*b*b.factorial] → ¬OMA.S_mo_504280.IsCute b n := by
  rintro _ e ⟨x,y,hx,hy,rfl,d⟩
  have bigger (g : ℕ) (hg : 1 < g) (dg : g ∣ x*y) : b ≤ g := by
    by_contra! small
    have df := Nat.dvd_factorial (by omega : 0 < g) small.le
    have dm := df.trans (dvd_mul_left b.factorial (b*b))
    have dg' : x*y ≡ r [MOD g] := e.of_dvd dm
    have gr : g ∣ r := Nat.dvd_iff_mod_eq_zero.mpr (Eq.trans dg'.symm (Nat.dvd_iff_mod_eq_zero.mp dg))
    rcases (Nat.dvd_prime hr).mp gr with h|h <;> omega
  have bx := bigger x hx (dvd_mul_right _ _)
  have by' := bigger y hy (dvd_mul_left _ _)
  let i : Fin (b*b) := ⟨x%(b*b),Nat.mod_lt _ (by positivity)⟩
  let j : Fin (b*b) := ⟨y%(b*b),Nat.mod_lt _ (by positivity)⟩
  have eq : (i.val*j.val)%(b*b)=b-1 := by
    dsimp [i,j]; rw [←Nat.mul_mod]; exact Eq.trans (e.of_dvd (dvd_mul_right _ _)) tail
  have h := cert i j eq
  simp only [i,j,Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self] at h
  have x₀ := first_digit hb (by omega : 0 < x)
  have x₁ := second_digit hb bx
  have y₀ := first_digit hb (by omega : 0 < y)
  have y₁ := second_digit hb by'
  rcases h with h|h|h|h
  · exact d x₀ (h ▸ y₀)
  · exact d x₀ (h ▸ y₁)
  · exact d x₁ (h ▸ y₀)
  · exact d x₁ (h ▸ y₁)

set_option maxHeartbeats 2000000 in
private theorem base_five : TwoCertificate 5 := by decide

-- Verify each of the 100 possible two-digit residues separately to bound kernel work.
private theorem base_ten : TwoCertificate 10 := by
  intro i
  fin_cases i <;> decide

/-- Every exceptional base omits an entire progression. The two-digit arguments
specialize the decimal argument of NooneAtAll3 and Tisdell's generalization. -/
theorem exceptional_obstruction {b : ℕ} (exc : b ∈ ([2,3,4,5,6,8,10,12,24] : List ℕ)) :
    ∃ m r : ℕ, 0 < m ∧ ∀ n, n ≡ r [MOD m] → ¬OMA.S_mo_504280.IsCute b n := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at exc
  rcases exc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first
    | exact ⟨5*5*(5:ℕ).factorial,29,by decide,two_obstruction (by decide) (by decide) (by decide) (by decide) base_five⟩
    | exact ⟨10*10*(10:ℕ).factorial,109,by decide,two_obstruction (by decide) (by decide) (by decide) (by decide) base_ten⟩
    | exact ⟨_,1,by decide,one_obstruction (by decide) (by decide)⟩

end OMA.CuteCongruence

namespace OMA.R_mo_504280_R1

open OMA.CuteCongruence OMA.S_mo_504280

/-- Exact classification of the bases with no forbidden residue class, allowing an
arbitrary lower bound on the witnessing integer. -/
theorem congruence_classification {b : ℕ} (hb : 2 ≤ b) :
    (∀ m r N : ℕ, 0 < m → ∃ n > N, IsCute b n ∧ n ≡ r [MOD m]) ↔ ¬Exceptional b := by
  constructor
  · intro all exc
    obtain ⟨m,r,hp,miss⟩ := exceptional_obstruction exc
    obtain ⟨n,_,cute,eq⟩ := all m r 0 hp
    exact miss n eq cute
  · intro no
    obtain ⟨large,unit⟩ := nonexceptional_has_unit hb no
    exact cute_in_every_class large unit

private noncomputable def defects (b start k : ℕ) : Finset ℕ := by
  classical exact (Finset.range (k*k)).filter fun i => ¬IsCute b (start+i)

private def eligible (b k : ℕ) : Prop := 2 ≤ b ∧ ¬Exceptional b ∧
  ∃ s : ℕ, 0 < s ∧ (defects b s k).card < k

private noncomputable def leastBase (k : ℕ) : ℕ := sInf {b | eligible b k}

/-- For each positive scale, all sufficiently large bases admit a nearly full block. -/
def H1 : Prop := ∀ k : ℕ, 0 < k → ∃ bound, ∀ b ≥ bound, eligible b k

/-- Along arbitrarily large scales the least such base stays bounded. -/
def H2 : Prop := ∃ B : ℕ, ∀ cutoff : ℕ, ∃ k ≥ cutoff, leastBase k ≤ B

/-- One interval works simultaneously in every sufficiently large base. -/
theorem cofinitely_many_bases (L : ℕ) : ∃ s B : ℕ, 0 < s ∧ 25 ≤ B ∧ ∀ b ≥ B,
    ∀ i < L, IsCute b (s+i) := by
  let F := (L+2).factorial*(L+2)
  refine ⟨F+2,F+L+26,by omega,by omega,?_⟩
  intro b big i hi
  let j := i+2
  have jp : 1 < j := by dsimp [j]; omega
  have jl : j < L+2 := by dsimp [j]; omega
  obtain ⟨t,ht⟩ := Nat.dvd_factorial (by omega : 0 < j) jl.le
  have tp : 0 < t := by
    by_contra! x; have z : t=0 := by omega
    have pos := Nat.factorial_pos (L+2); rw [ht,z,mul_zero] at pos; omega
  let q := t*(L+2)+1
  have jq : j < q := by have := Nat.le_mul_of_pos_left (L+2) tp; dsimp [q]; omega
  have prod : j*q=F+2+i := by dsimp [q,F]; rw [ht]; dsimp [j]; ring
  have qb : q < b := by have := Nat.le_mul_of_pos_left q (by omega : 0 < j); omega
  refine ⟨j,q,jp,by omega,prod,?_⟩
  rw [Nat.digits_of_lt b j (by omega) (by omega),Nat.digits_of_lt b q (by omega) qb]
  simp [List.Disjoint,jq.ne]

theorem finite_base_exists : H1 := by
  classical
  intro k kp
  obtain ⟨s,B,sp,large,all⟩ := cofinitely_many_bases (k*k)
  refine ⟨B,?_⟩
  intro b big
  refine ⟨by omega,?_,s,sp,?_⟩
  · simp [Exceptional]; omega
  · have e : defects b s k=∅ := by
      ext i; simp [defects]; exact all b big i
    simpa [e] using kp

private theorem actual_block {b k s : ℕ} (kp : 0 < k) (few : (defects b s k).card < k) :
    ∃ j < k, ∀ i < k, IsCute b (s+j*k+i) := by
  classical
  by_contra! no
  have bad (j : Fin k) : ∃ i, i < k ∧ ¬IsCute b (s+j.val*k+i) := no j.val j.isLt
  choose i hi bi using bad
  let code (j : Fin k) : ℕ := j.val*k+i j
  have into (j : Fin k) : code j ∈ defects b s k := by
    have a := Nat.mul_le_mul_right k (Nat.succ_le_of_lt j.isLt)
    rw [Nat.succ_mul] at a
    have bound := hi j
    simp [defects,code]; exact ⟨by omega,by simpa [Nat.add_assoc] using bi j⟩
  have div (j : Fin k) : code j/k=j.val := by
    dsimp [code]; rw [Nat.mul_comm j.val k,Nat.mul_add_div kp,Nat.div_eq_of_lt (hi j),Nat.add_zero]
  let f (j : Fin k) : ↥(defects b s k) := ⟨code j,into j⟩
  have inj : Function.Injective f := by
    intro p q h; apply Fin.ext
    exact (div p).symm.trans ((congrArg (fun t : ↥(defects b s k) => t.val/k) h).trans (div q))
  have bound := Fintype.card_le_of_injective f inj
  simp at bound; omega

private theorem least_eligible {k : ℕ} (kp : 0 < k) (ex : H1) : eligible (leastBase k) k := by
  obtain ⟨B,all⟩ := ex k kp
  exact Nat.sInf_mem (s:={b | eligible b k}) ⟨B,all _ le_rfl⟩

private theorem frequent_base (recurs : H2) : ∃ b : ℕ, ∀ l : ℕ, ∃ k ≥ l, leastBase k=b := by
  classical
  obtain ⟨B,recurs⟩ := recurs
  by_contra! no
  choose cutoff hcut using no
  let K := (Finset.range (B+1)).sup cutoff
  obtain ⟨k,hk,bound⟩ := recurs (K+1)
  have hsub : cutoff (leastBase k) ≤ K := Finset.le_sup (f:=cutoff) (Finset.mem_range.mpr (by omega))
  exact hcut (leastBase k) k (by omega) rfl

theorem main : H1 → H2 → type_of% @OMA.S_mo_504280.main := by
  intro ex recurrence
  obtain ⟨b,often⟩ := frequent_base recurrence
  obtain ⟨k,pos,eq⟩ := often 1
  have good := least_eligible pos ex
  rw [eq] at good
  refine ⟨b,good.1,?_⟩
  intro L
  obtain ⟨k,large,eq⟩ := often (L+1)
  have ok := least_eligible (by omega : 0 < k) ex
  rw [eq] at ok
  obtain ⟨_,_,s,sp,few⟩ := ok
  obtain ⟨j,_,all⟩ := actual_block (by omega) few
  exact ⟨s+j*k,by omega,fun i hi => all i (by omega)⟩

private theorem no_exceptional_run {b : ℕ} (exc : Exceptional b) :
    ¬ ∀ L : ℕ, ∃ s : ℕ, 0 < s ∧ ∀ i < L, IsCute b (s+i) := by
  intro run
  obtain ⟨m,r,hp,miss⟩ := exceptional_obstruction exc
  obtain ⟨s,_,all⟩ := run (m+r+1)
  let v := m*(s/m+1)+r
  have h := Nat.mod_add_div s m
  have h' := Nat.mod_lt s hp
  have lo : s ≤ v := by dsimp [v]; rw [Nat.mul_add,Nat.mul_one]; omega
  have hi : v-s < m+r+1 := by dsimp [v]; rw [Nat.mul_add,Nat.mul_one]; omega
  have eq : v ≡ r [MOD m] := by simp [v,Nat.ModEq]
  exact miss v eq (by simpa [Nat.add_sub_cancel' lo] using all (v-s) hi)

/-- The remaining boundedness question is equivalent to the registered conjecture. -/
theorem exact_reduction : (type_of% @OMA.S_mo_504280.main) ↔ H2 := by
  classical
  refine ⟨?_,main finite_base_exists⟩
  rintro ⟨b,hb,run⟩
  have good : ¬Exceptional b := fun h => no_exceptional_run h run
  refine ⟨b,?_⟩
  intro k
  let L := k+1
  obtain ⟨s,sp,all⟩ := run (L*L)
  have e : defects b s L=∅ := by
    ext i; simp [defects]; exact all i
  have ok : eligible b L := ⟨hb,good,s,sp,by simp [e,L]⟩
  exact ⟨L,by dsimp [L]; omega,Nat.sInf_le ok⟩

end OMA.R_mo_504280_R1
