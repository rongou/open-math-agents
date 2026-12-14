import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R3_H1_R1_H1_R1
open Finset

-- Derived from the merged proof of Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R3.H1 for descendant zz83 Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R3.H1.R1.H1.R1.H2.

-- Credit: @Dolcruz

/-! A repeated prime at most 80000 must receive an odd supplier. The reciprocal
unitary factors give a lower bound on the zz10-prime zz74. A finite order
certificate and a zz46 bound on all larger roots contradict it when every
small repeated prime divides the binary zz33. The common-zz86 observation
appears in desk notes 240772 and 243053. The parent supplies the unitary product. -/

namespace E1052ResiduePaths

theorem sum_le_roots (T : Finset ℕ) (zz9 cost : ℕ → ℚ)
    (zz26 : ∀ r∈T, ∀ p∈T, ∀ q∈T, r∣p+1 → r∣q+1 → p=q)
    (pos : ∀ q∈T, cost q ≤ zz9 q)
    (edge_bound : ∀ r∈T, ∀ q∈T, r∣q+1 → zz9 q ≤ zz9 r-cost r) :
    (∑ q∈T, cost q) ≤ ∑ q∈T.filter (fun q => ∀ r∈T, ¬r∣q+1), zz9 q := by
  classical
  let zz14 := fun q : ℕ => ∀ r∈T, ¬r∣q+1
  let N := T.filter (fun q => ¬zz14 q)
  let g := fun q : ℕ => if h : ∃r∈T,r∣q+1 then h.choose else 0
  let C := fun q : ℕ => zz9 q-cost q
  have spec {q : ℕ} (h : q∈N) : g q∈T ∧ g q∣q+1 := by
    have ex := (mem_filter.mp h).2
    dsimp [zz14] at ex
    push Not at ex
    simpa only [g,dif_pos ex] using ex.choose_spec
  have inj : Set.InjOn g (↑N) := by
    intro p hp q hq eq
    exact zz26 _ (spec hp).1 _ (mem_filter.mp hp).1 _ (mem_filter.mp hq).1
      (spec hp).2 (eq ▸ (spec hq).2)
  have mass : (∑q∈N,zz9 q) ≤ ∑q∈T,C q := calc
    _ ≤ ∑q∈N,C (g q) := by
      apply sum_le_sum
      intro q h
      have hq := (mem_filter.mp h).1
      obtain ⟨hg,div⟩ := spec h
      exact edge_bound _ hg q hq div
    _ = ∑q∈N.image g,C q := (sum_image inj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
      (by intro q h; obtain ⟨x,hx,rfl⟩ := mem_image.mp h; exact (spec hx).1)
      (fun q h _ => sub_nonneg.mpr (pos q h))
  have split := sum_filter_add_sum_filter_not T zz14 zz9
  change (∑q∈T.filter zz14,zz9 q)+(∑q∈N,zz9 q)=∑q∈T,zz9 q at split
  simp only [C,sum_sub_distrib] at mass
  change _ ≤ ∑q∈T.filter zz14,zz9 q
  linarith
end E1052ResiduePaths

namespace E1052DirectCapacity

/-- An upper bound for the contribution of a path, in units of 1/(q-1).
A failed fastest zz83 has to use a multiplier at least zz11 q. -/
def zz8 (zz5 : ℕ → Bool) (zz11 : ℕ → ℕ) : ℕ → ℕ → ℚ
  | 0, _ => 2
  | d+1, q =>
    if zz5 (2*q-1) then 1 + zz8 zz5 zz11 d (2*q-1)/2
    else 1 + 2/(zz11 q : ℚ)

theorem zz7 (zz5 : ℕ → Bool) {zz11 : ℕ → ℕ} (hj : ∀ q, 4 ≤ zz11 q) :
    ∀ d q, 1 ≤ zz8 zz5 zz11 d q ∧ zz8 zz5 zz11 d q ≤ 2 := by
  intro d
  induction d with
  | zero => intro q; norm_num [zz8]
  | succ d ih =>
    intro q
    have lo : (4:ℚ) ≤ zz11 q := by exact_mod_cast hj q
    have pos : (0:ℚ) < zz11 q := by linarith
    have bound : (2:ℚ)/(zz11 q:ℚ) ≤ 1 := (div_le_one pos).mpr (by linarith)
    simp only [zz8]
    split
    · obtain ⟨l,r⟩ := ih (2*q-1)
      constructor <;> linarith
    · constructor <;> linarith [div_nonneg (by norm_num : (0:ℚ)≤2) pos.le]

theorem zz97 (zz5 : ℕ → Bool) {zz11 : ℕ → ℕ} (hj : ∀ q, 4 ≤ zz11 q) :
    ∀ d q, zz8 zz5 zz11 (d+1) q ≤ zz8 zz5 zz11 d q := by
  intro d
  induction d with
  | zero => intro q; exact (zz7 zz5 hj 1 q).2
  | succ d ih =>
    intro q
    change (if zz5 (2*q-1) then 1+zz8 zz5 zz11 (d+1) (2*q-1)/2 else 1+2/(zz11 q:ℚ)) ≤
      (if zz5 (2*q-1) then 1+zz8 zz5 zz11 d (2*q-1)/2 else 1+2/(zz11 q:ℚ))
    split
    · linarith [ih (2*q-1)]
    · exact le_rfl

theorem zz39 (zz5 : ℕ → Bool) {zz11 : ℕ → ℕ}
    (hj : ∀ q, 4 ≤ zz11 q) (d q : ℕ) :
    1+2/(zz11 q:ℚ) ≤ zz8 zz5 zz11 d q := by
  have lo : (4:ℚ) ≤ zz11 q := by exact_mod_cast hj q
  have lim : (2:ℚ)/(zz11 q:ℚ) ≤ 1/2 := by
    apply (div_le_iff₀ (by linarith : (0:ℚ)<zz11 q)).mpr
    linarith
  cases d with
  | zero => simp only [zz8]; linarith
  | succ d =>
    simp only [zz8]
    split
    · linarith [(zz7 zz5 hj d (2*q-1)).1]
    · exact le_rfl

theorem zz98 (T : Finset ℕ) (zz5 : ℕ → Bool) (zz11 : ℕ → ℕ)
    (hj : ∀ q, 4 ≤ zz11 q) (d : ℕ)
    (good : ∀ q∈T, 1<q ∧ zz5 q=true)
    (zz26 : ∀ r∈T, ∀ p∈T, ∀ q∈T, r∣p+1 → r∣q+1 → p=q)
    (zz83 : ∀ r∈T, ∀ q∈T, r∣q+1 → q+1=2*r ∨ zz11 r*r≤q+1) :
    (∑ q∈T, 1/((q:ℚ)+1)) ≤ ∑ q∈T.filter (fun q => ∀ r∈T, ¬r∣q+1),
      zz8 zz5 zz11 d q/((q:ℚ)-1) := by
  apply E1052ResiduePaths.sum_le_roots T (fun q => zz8 zz5 zz11 d q/((q:ℚ)-1)) _ zz26
  · intro q hq
    have pos : 1<(q:ℚ) := by exact_mod_cast (good q hq).1
    apply (one_div_le_one_div_of_le (by linarith : (0:ℚ)<q-1)
      (by linarith : (q:ℚ)-1 ≤ q+1)).trans
    exact div_le_div_of_nonneg_right (zz7 zz5 hj d q).1 (by linarith)
  · intro r hr q hq div
    have rp : 1<(r:ℚ) := by exact_mod_cast (good r hr).1
    have qp : 1<(q:ℚ) := by exact_mod_cast (good q hq).1
    have small : 1/((r:ℚ)+1) ≤ 1/((r:ℚ)-1) := one_div_le_one_div_of_le (by linarith) (by linarith)
    suffices H : zz8 zz5 zz11 d q/((q:ℚ)-1) ≤ (zz8 zz5 zz11 d r-1)/((r:ℚ)-1) by
      rw [sub_div] at H
      linarith
    apply (div_le_div_iff₀ (by linarith : (0:ℚ)<q-1) (by linarith : (0:ℚ)<r-1)).mpr
    rcases zz83 r hr q hq div with eq|gap
    · have qe : 2*r-1=q := by omega
      have rat : (q:ℚ)+1=2*r := by exact_mod_cast eq
      have scale : zz8 zz5 zz11 d q ≤ 2*(zz8 zz5 zz11 d r-1) := by
        cases d with
        | zero => norm_num [zz8]
        | succ d =>
          change _ ≤ 2*((if zz5 (2*r-1) then 1+zz8 zz5 zz11 d (2*r-1)/2 else 1+2/(zz11 r:ℚ))-1)
          rw [qe,(good q hq).2]
          simp only [if_true]
          linarith [zz97 zz5 hj d q]
      rw [show (q:ℚ)-1=2*((r:ℚ)-1) by linarith]
      nlinarith [mul_nonneg (sub_nonneg.mpr scale) (sub_nonneg.mpr rp.le)]
    · have jl : (4:ℚ)≤zz11 r := by exact_mod_cast hj r
      have jp : (0:ℚ)<zz11 r := by linarith
      have gc : (zz11 r:ℚ)*r≤q+1 := by exact_mod_cast gap
      have dist : (zz11 r:ℚ)*((r:ℚ)-1)≤q-1 := by linarith
      have rent := zz39 zz5 hj d r
      have scale : (2:ℚ)≤(zz8 zz5 zz11 d r-1)*(zz11 r:ℚ) :=
        (div_le_iff₀ jp).mp (by linarith)
      have cr := (zz7 zz5 hj d r).1
      have cq := (zz7 zz5 hj d q).2
      nlinarith [mul_nonneg (sub_nonneg.mpr cq) (sub_nonneg.mpr rp.le),
        mul_nonneg (sub_nonneg.mpr scale) (sub_nonneg.mpr rp.le),
        mul_nonneg (sub_nonneg.mpr cr) (sub_nonneg.mpr dist)]

end E1052DirectCapacity

namespace E1052DirectOrder

theorem binary_test {p a h j u v : ℕ} (pp : p.Prime) (p2 : 2 < p)
    (shape : a=2^h*v) (oddv : Odd v) (split : p-1=2^j*u) (oddu : Odd u)
    (direct : p∣2^a+1) :
    2^(h+1) ∣ p-1 ∧ (2:ZMod p)^(2^h*u) = -1 := by
  let : Fact p.Prime := ⟨pp⟩
  have nz : (2:ZMod p) ≠ 0 := by
    intro eq
    have dv := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using eq)
    exact (not_le_of_gt p2) (Nat.le_of_dvd (by decide : 0<2) dv)
  have neg : (2:ZMod p)^a = -1 := by
    have eq := (ZMod.natCast_eq_zero_iff (2^a+1) p).mpr direct
    push_cast at eq
    exact eq_neg_of_add_eq_zero_left eq
  have neg_ne : (-1:ZMod p) ≠ 1 := by
    intro eq
    apply nz
    linear_combination -eq
  have initial : ((2:ZMod p)^v)^(2^h) = -1 := by simpa [←pow_mul,mul_comm,shape] using neg
  have ord : orderOf ((2:ZMod p)^v) = 2^(h+1) := by
    apply orderOf_eq_prime_pow (p:=2) (n:=h)
    · rw [initial]
      exact neg_ne
    · rw [pow_succ,pow_mul,initial]
      norm_num
  constructor
  · simpa [ord] using ZMod.orderOf_dvd_card_sub_one (pow_ne_zero v nz)
  · let y : ZMod p := (2:ZMod p)^(2^h*u)
    have oddpow : y^v = -1 := by
      have eq : 2^h*u*v=a*u := by rw [shape]; ring
      rw [show y^v=(2:ZMod p)^(a*u) by simp only [y,←pow_mul,eq],pow_mul,neg,oddu.neg_one_pow]
    have killed : y^(2^j)=1 := by
      have eq : 2^h*u*2^j=(p-1)*2^h := by rw [split]; ring
      rw [show y^(2^j)=(2:ZMod p)^((p-1)*2^h) by simp only [y,←pow_mul,eq],
        pow_mul,orderOf_dvd_iff_pow_eq_one.mp (ZMod.orderOf_dvd_card_sub_one nz),one_pow]
    have other : y^(2*v)=1 := by rw [mul_comm,pow_mul,oddpow]; norm_num
    have ord2 : orderOf y ∣ 2^j := orderOf_dvd_of_pow_eq_one killed
    have cop : (orderOf y).Coprime v :=
      ((Nat.coprime_two_left.mpr oddv).pow_left j).of_dvd_left ord2
    have sq : y^2 = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp (cop.dvd_of_dvd_mul_right (orderOf_dvd_of_pow_eq_one other))
    obtain ⟨w,hw⟩ := oddv
    rwa [hw,pow_succ,pow_mul,sq,one_pow,one_mul] at oddpow

end E1052DirectOrder

/-! Integer certificates for the six-exponent, two-vertex bound on direct
repeated primes. The zz21 is in units of 1/768 and the excess in units of
1/100000000. Only 37 candidate bases need a separate order test. -/
namespace E1052DirectTable

def zz27 : ℕ :=
  124846525121166472890127769845656706959834701767553316679575342375728606681436245953703527478773456698735316531921607496638484885416740029028542605893861455745313937474271661656548230159065196413238268640890

def zz12 (q : ℕ) : ℕ :=
  if q.gcd zz27 ≠ 1 then 0 else if (2*q-1).gcd zz27 ≠ 1 then 5 else 8

def zz21 (s : ℕ) : ℕ :=
  if s%3=1 then
    16+96*zz12 (2*s-1)+24*zz12 (8*s-1)+6*zz12 (32*s-1)
  else
    8+48*zz12 (4*s-1)+12*zz12 (16*s-1)+3*zz12 (64*s-1)

def zz13 : List ℕ :=
  [2113,2273,2593,2657,3041,3137,3169,4481,4673,4801,5153,7297,7681,9281,
   9377,10177,10657,11681,12577,13249,13441,13537,13729,15937,16417,17761,
   18049,19489,20641,21601,24097,27361,30529,34369,34849,41281,44449]

def zz18 (s a k zz19 boundary : ℕ) : Bool :=
  decide (4*s < 4*(k+2)+2097*(k+3) ∨
    100000000*(10*a-768*zz19) ≤ boundary*7680*s)

def zz22 (s : ℕ) : Bool :=
  if s<2100 ∨ s.gcd zz27 ≠ 1 ∨ s∈zz13 then true else
  let a := zz21 s
  zz18 s a 1 0 3579 && zz18 s a 3 1 1928 &&
  zz18 s a 4 2 1417 && zz18 s a 6 5 1042 &&
  zz18 s a 8 6 917 && zz18 s a 11 13 42

theorem zz57 : zz27 ∣ Nat.factorial 499 := by decide +kernel

theorem zz4 {s : ℕ} (pp : s.Prime) (hs : 499<s) :
    s.Coprime zz27 := by
  apply pp.coprime_iff_not_dvd.mpr
  intro dv
  exact (not_le_of_gt hs) ((pp.dvd_factorial).mp (dv.trans zz57))

theorem zz100 : ∀ block : Fin 50, ∀ i : Fin 50,
    zz22 (32*(50*block.val+i.val)+1) = true := by decide +kernel

theorem zz93 {s : ℕ} (hi : s≤80000) (residue : s%32=1) :
    zz22 s=true := by
  have ix : s/32<2500 := by omega
  have row := zz100 ⟨s/32/50,by omega⟩ ⟨s/32%50,Nat.mod_lt _ (by decide)⟩
  change zz22 (32*(50*(s/32/50)+(s/32%50))+1)=true at row
  rwa [show 32*(50*(s/32/50)+(s/32%50))+1=s by omega] at row

def zz1 : List (ℕ × ℕ × ℕ) :=
  [(4673,4,248),(7297,5,496),(7681,7,496),(13249,4,496),
   (15937,4,496),(18049,5,496),(34369,4,646),(41281,4,688)]

theorem tagged_scores : ∀ row∈zz1, zz21 row.1=row.2.2 := by decide +kernel

def zz65 (s : ℕ) : ℕ := (s-1).gcd 65536
def zz35 (s : ℕ) : ℕ := (s-1)/zz65 s

theorem zz99 : ∀ s∈zz13,
    s-1=2^(zz65 s).log2*zz35 s ∧ zz35 s % 2 = 1 := by decide +kernel

def zz16 (s u : ℕ) : ℕ → ℕ
  | 0 => 2^u % s
  | h+1 => (zz16 s u h)^2 % s

theorem zz66 (s u h : ℕ) :
    (zz16 s u h : ZMod s) = (2:ZMod s)^(2^h*u) := by
  induction h with
  | zero => simp [zz16]
  | succ h ih =>
    simp only [zz16, ZMod.natCast_mod, Nat.cast_pow, ih, ←pow_mul]
    congr 1
    rw [pow_succ]
    ring

theorem zz67 : ∀ s∈zz13, ∀ i : Fin 12,
    (zz16 s (zz35 s) (i.val+4) : ZMod s) = -1 →
    (s,i.val+4,zz21 s)∈zz1 := by decide +kernel

theorem zz78 {s h : ℕ} (mem : s∈zz13) (h0 : 4≤h) (hs : 1<s)
    (dv : 2^(h+1)∣s-1) (neg : (2:ZMod s)^(2^h*zz35 s) = -1) :
    (s,h,zz21 s)∈zz1 := by
  have top : ∀ p∈zz13, p≤80000 := by decide +kernel
  have small := top s mem
  have hi : h<16 := by
    by_contra! big
    have powbound : (2:ℕ)^17 ≤ 2^(h+1) := Nat.pow_le_pow_right (by decide) (by omega)
    have := Nat.le_of_dvd (by omega : 0<s-1) dv
    norm_num at powbound
    omega
  have eq : h-4+4=h := by omega
  have row := zz67 s mem ⟨h-4,by omega⟩
  simpa [eq] using row (by simpa [eq,zz66] using neg)

def zz19 (k : ℕ) : ℕ :=
  if k≤2 then 0 else if k=3 then 1 else if k≤5 then 2 else
  if k≤7 then 5 else if k≤10 then 6 else 13

def zz6 (k : ℕ) : ℕ :=
  if k≤2 then 3579 else if k=3 then 1928 else if k≤5 then 1417 else
  if k≤7 then 1042 else if k≤10 then 917 else 42

def zz9 (k : ℕ) : ℕ :=
  [8851,12430,12545,11415,12832,7209,8251,7336,8253,9170,462,504,
   546,588,630,672,714,756,798,840][k-1]?.getD 0

def zz29 (k h : ℕ) (r : ℕ × ℕ × ℕ) : ℕ :=
  let s := r.1
  if r.2.1≠h ∨ 4*s<4*(k+2)+2097*(k+3) then 0 else
  let num := 100000000*(10*r.2.2-768*zz19 k)
  let den := 7680*s
  (num+den-1)/den-zz6 k

theorem zz68 : ∀ j : Fin 20, ∀ t : Fin 13,
    let k := j.val+1
    k*zz6 k+(zz1.map (zz29 k (t.val+4))).sum ≤ zz9 k := by decide +kernel

theorem zz50 {k h : ℕ} (k0 : 1≤k) (k1 : k≤20) (h0 : 4≤h) :
    k*zz6 k+(zz1.map (zz29 k h)).sum ≤ zz9 k := by
  let t := min h 16
  have ht : t-4+4=t := by dsimp [t]; omega
  have hk : k-1+1=k := by omega
  have checked := zz68 ⟨k-1,by omega⟩ ⟨t-4,by dsimp [t]; omega⟩
  change (k-1+1)*zz6 (k-1+1)+
    (zz1.map (zz29 (k-1+1) (t-4+4))).sum ≤ zz9 (k-1+1) at checked
  rw [hk,ht] at checked
  by_cases short : h≤16
  · simpa [t,min_eq_left short] using checked
  · have tags : ∀ r∈zz1, r.2.1<16 := by decide +kernel
    have same : zz1.map (zz29 k h)=zz1.map (zz29 k t) := by
      apply List.map_congr_left
      intro r hr
      have rh := tags r hr
      have x : r.2.1≠h := by omega
      have y : r.2.1≠t := by dsimp [t]; omega
      simp [zz29,x,y]
    rwa [same]

def zz51 (k : ℕ) : ℚ :=
  let H : ℚ := 4/(2097*((k:ℚ)+3))
  let m : ℚ := (k:ℚ)+2+2097*((k:ℚ)+3)/4
  let corr := m/(m-1)
  1/2^48 + H^2 + corr*(4/3)*H^2/(1-H) +
    1/(19*m-1)+1/(991*m-1)+1/(1783*m-1) +
    corr*((zz19 k:ℚ)/10*H+(zz9 k:ℚ)/100000000)

theorem zz52 : ∀ j : Fin 20, zz51 (j.val+1)+6/1000000 < 1/5100 := by
  decide +kernel

theorem zz53 : ∀ j : Fin 20,
    (4/3-(zz19 (j.val+1):ℚ)/10)/80000 ≤ (zz6 (j.val+1):ℚ)/100000000 := by
  decide +kernel

end E1052DirectTable

namespace E1052DirectSupport
open E1052DirectTable

theorem zz48 {s k : ℕ} (lo : 2100≤ s) (hi : s≤80000) (pp : s.Prime)
    (residue : s%32=1) (ordinaryBase : s∉zz13) (k0 : 1≤k) (k1 : k≤20)
    (large : 4*(k+2)+2097*(k+3)≤4*s) :
    100000000*(10*zz21 s-768*zz19 k) ≤ zz6 k*7680*s := by
  have checked := zz93 hi residue
  have cop := zz4 pp (by omega : 499<s)
  simp only [zz22,not_lt.mpr lo,cop,ne_eq,not_true_eq_false,ordinaryBase,
    or_self,if_false,Bool.and_eq_true,zz18,decide_eq_true_eq] at checked
  interval_cases k <;> simp [zz19,zz6] <;> omega

def zz54 (k h s : ℕ) : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | r::rs => (if s=r.1 then zz29 k h r else 0) + zz54 k h s rs

theorem zz79 {k h : ℕ} {r : ℕ × ℕ × ℕ} {rs : List (ℕ × ℕ × ℕ)}
    (mem : r∈rs) : zz29 k h r ≤ zz54 k h r.1 rs := by
  induction rs with
  | nil => simp at mem
  | cons a rs ih =>
    rcases List.mem_cons.mp mem with eq|rest
    · subst r; simp [zz54]
    · exact (ih rest).trans (Nat.le_add_left _ _)

theorem zz80 (S : Finset ℕ) (k h : ℕ) (rs : List (ℕ × ℕ × ℕ)) :
    (∑s∈S,zz54 k h s rs) ≤ (rs.map (zz29 k h)).sum := by
  induction rs with
  | nil => simp [zz54]
  | cons r rs ih =>
    simp only [zz54,sum_add_distrib,List.map_cons,List.sum_cons,sum_ite_eq']
    split <;> omega

theorem zz69 {num den t : ℕ} (pos : 0<den) :
    num ≤ (t+((num+den-1)/den-t))*den := by
  have r := Nat.mod_lt (num+den-1) pos
  have eq := Nat.mod_add_div (num+den-1) den
  have up : num ≤ (num+den-1)/den*den := by rw [Nat.mul_comm]; omega
  exact up.trans (Nat.mul_le_mul_right den (by omega))

theorem zz37 {s k b : ℕ} (pos : 0<s)
    (bound : 100000000*(10*zz21 s-768*zz19 k) ≤ b*7680*s) :
    (zz21 s:ℚ)/(768*s) ≤ (zz19 k:ℚ)/10/s+(b:ℚ)/100000000 := by
  have aux : 10*zz21 s ≤ (10*zz21 s-768*zz19 k)+768*zz19 k := by omega
  have natBound : 100000000*(10*zz21 s) ≤ b*7680*s+100000000*(768*zz19 k) := by
    calc
      _ ≤ 100000000*((10*zz21 s-768*zz19 k)+768*zz19 k) := Nat.mul_le_mul_left _ aux
      _ ≤ _ := by rw [Nat.mul_add]; omega
  have rat : (100000000:ℚ)*(10*zz21 s) ≤ b*7680*s+100000000*(768*zz19 k) := by
    exact_mod_cast natBound
  field_simp [show (s:ℚ)≠0 by positivity]
  linarith

def zz17 (s : ℕ) : ℚ :=
  if s≤80000 then (zz21 s:ℚ)/(768*s) else (4/3)/(s:ℚ)

theorem zz81 {s k a h v : ℕ} (k0 : 1≤k) (k1 : k≤20) (h0 : 4≤h)
    (pp : s.Prime) (large : 4*(k+2)+2097*(k+3)≤4*s)
    (shape : a=2^h*v) (oddv : Odd v) (direct : s≤80000 → s∣2^a+1) :
    zz17 s ≤ (zz19 k:ℚ)/10/s+
      ((zz6 k+zz54 k h s zz1:ℕ):ℚ)/100000000 := by
  have atOne : 4*2100≤4*s :=
    (Nat.add_le_add (Nat.mul_le_mul_left 4 (Nat.add_le_add_right k0 2))
      (Nat.mul_le_mul_left 2097 (Nat.add_le_add_right k0 3))).trans large
  have lo : 2100≤ s := Nat.le_of_mul_le_mul_left atOne (by decide)
  have pos : 0<s := by omega
  by_cases small : s≤80000
  · rw [zz17,if_pos small]
    apply zz37 pos
    by_cases mem : s∈zz13
    · obtain ⟨split,odd⟩ := zz99 s mem
      obtain ⟨dv,neg⟩ := E1052DirectOrder.binary_test pp (by omega) shape oddv split
        (Nat.odd_iff.mpr odd) (direct small)
      have tag := zz78 mem h0 (by omega) dv neg
      have cover := zz79 (k:=k) (h:=h) tag
      have nc : ¬4*s<4*(k+2)+2097*(k+3) := by omega
      simp only [zz29,ne_eq,not_true_eq_false,nc,or_self,if_false] at cover
      have b := zz69 (num:=100000000*(10*zz21 s-768*zz19 k))
        (t:=zz6 k) (by omega : 0<7680*s)
      rw [Nat.mul_assoc]
      exact b.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_left cover _))
    · obtain ⟨j,u,odd,split⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : s-1≠0)
      have dv := (E1052DirectOrder.binary_test pp (by omega) shape oddv split odd (direct small)).1
      have d32 : 32∣s-1 := (show (2:ℕ)^5∣2^(h+1) from pow_dvd_pow 2 (by omega)).trans dv
      have basic := zz48 lo small pp (by omega) mem k0 k1 large
      exact basic.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
  · rw [zz17,if_neg small]
    have idx : k-1+1=k := by omega
    have tail := zz53 ⟨k-1,by omega⟩
    change (4/3-(zz19 (k-1+1):ℚ)/10)/80000 ≤ (zz6 (k-1+1):ℚ)/100000000 at tail
    rw [idx] at tail
    have big : (80000:ℚ) ≤ s := by exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge small))
    have tpos : 0 ≤ (zz6 k:ℚ)/100000000 := by positivity
    have prod := mul_le_mul_of_nonneg_left big tpos
    push_cast
    field_simp [show (s:ℚ)≠0 by positivity] at *
    nlinarith [show (0:ℚ)≤(zz54 k h s zz1:ℚ)*s by positivity]

theorem zz43 {a h v : ℕ} (S : Finset ℕ) (k0 : 1≤S.card) (k1 : S.card≤20)
    (h0 : 4≤h) (shape : a=2^h*v) (oddv : Odd v)
    (primes : ∀ s∈S, s.Prime)
    (large : ∀ s∈S, 4*(S.card+2)+2097*(S.card+3)≤4*s)
    (direct : ∀ s∈S, s≤80000 → s∣2^a+1) :
    (∑s∈S,zz17 s) ≤ (zz19 S.card:ℚ)/10*(∑s∈S,1/(s:ℚ))+
      (zz9 S.card:ℚ)/100000000 := by
  have point := sum_le_sum (fun s hs =>
    zz81 k0 k1 h0 (primes s hs) (large s hs) shape oddv (direct s hs))
  have zz3 := zz80 S S.card h zz1
  have total := zz50 k0 k1 h0
  have bound : S.card*zz6 S.card+(∑s∈S,zz54 S.card h s zz1)≤zz9 S.card := by omega
  have rat : (S.card:ℚ)*zz6 S.card+(∑s∈S,(zz54 S.card h s zz1:ℚ))≤zz9 S.card := by
    exact_mod_cast bound
  simp only [Nat.cast_add,sum_add_distrib,div_eq_mul_inv,←sum_mul,
    ←mul_sum,sum_const,nsmul_eq_mul,one_mul] at point ⊢
  linarith

end E1052DirectSupport

namespace E1052SmoothMass

theorem zz40 (G S D : Finset ℕ)
    (closed : ∀ x∈G, x.minFac∈S ∧ x/x.minFac∈D) :
    (∑x∈G,1/(x:ℚ)) ≤ (∑s∈S,1/(s:ℚ))*(∑y∈D,1/(y:ℚ)) := by
  classical
  let f (x : ℕ) := (x.minFac,x/x.minFac)
  let w (p : ℕ × ℕ) := 1/(p.1:ℚ)*(1/(p.2:ℚ))
  have recover (x : ℕ) : (f x).1*(f x).2 = x := Nat.mul_div_cancel' (Nat.minFac_dvd x)
  have inj : Set.InjOn f (↑G) := by
    intro x _ y _ eq
    rw [←recover x,eq,recover y]
  have image : G.image f ⊆ S ×ˢ D := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    exact mem_product.mpr (closed x hx)
  calc
    _ = ∑x∈G,w (f x) := by
      apply sum_congr rfl
      intro x hx
      have eq : ((f x).1:ℚ)*(f x).2=x := by exact_mod_cast recover x
      simp only [w,one_div,←mul_inv_rev, mul_comm ((f x).2:ℚ) _,eq]
    _ = ∑p∈G.image f,w p := (sum_image inj).symm
    _ ≤ ∑p∈S ×ˢ D,w p := sum_le_sum_of_subset_of_nonneg image
      (fun p _ _ => by dsimp only [w]; positivity)
    _ = _ := by
      rw [sum_product,sum_mul]
      exact sum_congr rfl (fun s _ => by rw [mul_sum])

/-- A finite family of zz47 S-smooth integers may use arbitrarily
many prime powers. The reciprocal sum is controlled by the square of the
prime reciprocal sum, independently of any individual exponent. -/
theorem zz49 {N : ℕ} (hn : 0<N) (S G : Finset ℕ)
    (zz43 : ∀ p, p.Prime → p∣N → p∈S)
    (members : ∀ x∈G, x∣N ∧ x≠1 ∧ ¬x.Prime)
    (small : (∑p∈S,1/(p:ℚ)) < 1) :
    (∑x∈G,1/(x:ℚ)) ≤ (∑p∈S,1/(p:ℚ))^2/(1-∑p∈S,1/(p:ℚ)) := by
  classical
  let D := N.divisors.erase 1
  let H : ℚ := ∑p∈S,1/(p:ℚ)
  let A : ℚ := ∑x∈D,1/(x:ℚ)
  have hp : 0≤H := sum_nonneg (fun p _ => by positivity)
  have hH : 0<1-H := sub_pos.mpr small
  have strip {x : ℕ} (d : x∣N) (ne : x≠1) : x.minFac∈S ∧ x/x.minFac∈N.divisors := by
    have p := Nat.minFac_prime ne
    have dv := Nat.minFac_dvd x
    refine ⟨zz43 _ p (dv.trans d),Nat.mem_divisors.mpr ⟨?_,hn.ne'⟩⟩
    exact (dvd_of_mul_left_dvd (a:=x.minFac) ((Nat.mul_div_cancel' dv).symm ▸ d))
  have divmass : (∑y∈N.divisors,1/(y:ℚ))=1+A := by
    have one := Nat.mem_divisors.mpr (show 1∣N ∧ N≠0 from ⟨one_dvd _,hn.ne'⟩)
    simpa [A,D,add_comm] using (sum_erase_add N.divisors (fun x : ℕ => 1/(x:ℚ)) one).symm
  have basic : A≤H*(1+A) := by
    rw [←divmass]
    apply zz40
    intro x hx
    exact strip (Nat.mem_divisors.mp (mem_erase.mp hx).2).1 (mem_erase.mp hx).1
  have factor : A ≤ H/(1-H) := (le_div_iff₀ hH).mpr (by nlinarith [basic])
  have composites : (∑x∈G,1/(x:ℚ)) ≤ H*A := by
    apply zz40
    intro x hx
    obtain ⟨d,ne,np⟩ := members x hx
    obtain ⟨ins,ind⟩ := strip d ne
    refine ⟨ins,mem_erase.mpr ⟨?_,ind⟩⟩
    intro eq
    have val := Nat.mul_div_cancel' (Nat.minFac_dvd x)
    rw [eq,mul_one] at val
    exact np (val ▸ Nat.minFac_prime ne)
  change _ ≤ H^2/(1-H)
  calc
    _ ≤ H*A := composites
    _ ≤ H*(H/(1-H)) := mul_le_mul_of_nonneg_left factor hp
    _ = _ := by ring


theorem smooth_composites (S G : Finset ℕ)
    (members : ∀ x∈G, 1<x ∧ ¬x.Prime ∧ ∀ p, p.Prime → p∣x → p∈S)
    (small : (∑p∈S,1/(p:ℚ)) < 1) :
    (∑x∈G,1/(x:ℚ)) ≤ (∑p∈S,1/(p:ℚ))^2/(1-∑p∈S,1/(p:ℚ)) := by
  classical
  let N := ∏x∈G,x
  have pos : 0<N := prod_pos (fun x hx => (show 0<x by have := (members x hx).1; omega))
  apply zz49 pos S G _ _ small
  · intro p pp hd
    obtain ⟨x,hx,dx⟩ := (pp.prime.dvd_finsetProd_iff (fun x : ℕ => x)).mp hd
    exact (members x hx).2.2 p pp dx
  · intro x hx
    exact ⟨dvd_prod_of_mem _ hx,(members x hx).1.ne',(members x hx).2.1⟩

end E1052SmoothMass

namespace E1052ProductBudget

theorem zz58 (S : Finset ℕ) (f : ℕ → ℚ) (pos : ∀ p∈S, 0≤f p) :
    1+(∑p∈S,f p) ≤ ∏p∈S,(1+f p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S out ih =>
    have ps : ∀ p∈S, 0≤f p := fun p hp => pos p (mem_insert_of_mem hp)
    have pa := pos a (mem_insert_self _ _)
    have s0 := sum_nonneg ps
    rw [sum_insert out,prod_insert out]
    nlinarith [ih ps, mul_nonneg pa (sub_nonneg.mpr (show 1≤∏p∈S,(1+f p) by linarith [ih ps]))]

theorem thin (S : Finset ℕ) (positive : ∀ p∈S, S.card+2<p)
    (prodBound : (∏p∈S, ((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097) :
    (∀ p∈S, 4*(S.card+2)+2097*(S.card+3)≤4*p) ∧
    (∑p∈S,1/(p:ℚ)) ≤ 4/(2097*((S.card:ℚ)+3)) := by
  classical
  let k : ℚ := S.card
  let f := fun p : ℕ => (k+3)/((p:ℚ)-2-k)
  have kp : 0≤k := by dsimp [k]; positivity
  have denom (p : ℕ) (mem : p∈S) : 0<(p:ℚ)-2-k := by
    have b : (S.card:ℚ)+2<p := by exact_mod_cast positive p mem
    dsimp [k]; linarith
  have fp (p : ℕ) (mem : p∈S) : 0≤f p := by
    exact div_nonneg (by linarith) (denom p mem).le
  have upper : 1+(∑p∈S,f p) ≤ 2101/2097 := by
    apply (zz58 S f fp).trans
    apply le_trans (b := ∏p∈S, ((p:ℚ)+1)/((p:ℚ)-2-S.card)) _ prodBound
    apply le_of_eq
    apply prod_congr rfl
    intro p mem
    change 1+(k+3)/((p:ℚ)-2-k)=((p:ℚ)+1)/((p:ℚ)-2-k)
    field_simp [(denom p mem).ne']
    ring
  constructor
  · intro p mem
    have b := single_le_sum fp mem
    have fb : f p ≤ 4/2097 := by linarith
    have one := (div_le_iff₀ (denom p mem)).mp fb
    have rat : 4*(k+2)+2097*(k+3)≤4*(p:ℚ) := by linarith
    dsimp [k] at rat
    exact_mod_cast rat
  · have cmp (p : ℕ) (mem : p∈S) : (k+3)*(1/(p:ℚ)) ≤ f p := by
      have den := denom p mem
      change (k+3)*(1/(p:ℚ))≤(k+3)/((p:ℚ)-2-k)
      rw [←mul_div_assoc,mul_one]
      exact div_le_div_of_nonneg_left (by linarith) den (by linarith)
    have s := sum_le_sum cmp
    rw [←mul_sum] at s
    change _ ≤ 4/(2097*(k+3))
    apply (le_div_iff₀ (by positivity : 0<2097*(k+3))).mpr
    linarith

/-- The reciprocal unitary factors bound the total deficit from the fixed primes. -/
theorem deficit {ι : Type*} (R : Finset ι) (g : ι → ℚ)
    (factor : ∀ i∈R, 0≤g i ∧ g i≤1) :
    1-(∏i∈R,g i) ≤ ∑i∈R,(1-g i) := by
  classical
  induction R using Finset.induction_on with
  | empty => simp
  | @insert a R out ih =>
    have fr : ∀ i∈R, 0≤g i ∧ g i≤1 := fun i hi => factor i (mem_insert_of_mem hi)
    have fa := factor a (mem_insert_self _ _)
    have up : (∏i∈R,g i) ≤ 1 := prod_le_one (fun i hi => (fr i hi).1) (fun i hi => (fr i hi).2)
    rw [prod_insert out,sum_insert out]
    nlinarith [ih fr,mul_nonneg (sub_nonneg.mpr fa.2) (sub_nonneg.mpr up)]

end E1052ProductBudget

namespace E1052RootWeights
open E1052DirectTable E1052DirectCapacity

def zz5 (q : ℕ) : Bool := decide (q.gcd zz27=1)
def zz11 (q : ℕ) : ℕ :=
  if q=16381 ∨ q=1048573 ∨ q=228223 then 38 else if q=131071 then 32 else 8

theorem zz41 (q : ℕ) : 8≤zz11 q := by
  unfold zz11
  split <;> first | decide | split <;> decide

theorem zz44 (q : ℕ) : 4≤zz11 q := (by decide : 4≤8).trans (zz41 q)

def zz2 (q : ℕ) : ℚ := if zz5 q then zz8 zz5 zz11 2 q else 0

theorem zz45 (q : ℕ) : 0≤zz2 q := by
  unfold zz2
  split
  · linarith [(zz7 zz5 zz44 2 q).1]
  · rfl

theorem zz23 (q : ℕ) : zz2 q≤2 := by
  unfold zz2
  split
  · exact (zz7 zz5 zz44 2 q).2
  · norm_num

theorem zz59 (q : ℕ) : zz2 q ≤ (zz12 q:ℚ)/4 := by
  by_cases zz14 : q.gcd zz27=1
  · by_cases child : (2*q-1).gcd zz27=1
    · norm_num [zz12,zz14,child]; exact zz23 q
    · have lo : (8:ℚ) ≤ zz11 q := by exact_mod_cast zz41 q
      have rat : (2:ℚ)/(zz11 q:ℚ) ≤ 1/4 := (div_le_iff₀ (by linarith)).mpr (by linarith)
      simp [zz2,zz5,zz8,zz12,zz14,child]
      linarith
  · simp [zz2,zz5,zz14,zz12]

theorem zz96 :
    zz2 8191 ≤ 1+(1+2/38)/2 ∧ zz2 524287 ≤ 1+(1+2/38)/2 ∧
    zz2 131071 ≤ 1+2/32 ∧ zz2 228223 ≤ 1+2/38 := by decide +kernel

theorem zz82 (n : ℕ) (f : ℕ → ℚ) (bound : ∀ i, f i≤2) :
    (∑ i∈Finset.range n, f i*(1/4:ℚ)^i) ≤ 8/3 := by
  induction n generalizing f with
  | zero => norm_num
  | succ n ih =>
    have shifted := ih (fun i => f (i+1)) (fun i => bound (i+1))
    rw [sum_range_succ']
    simp only [pow_succ,←mul_assoc,←sum_mul,pow_zero,mul_one]
    linarith [bound 0]

theorem zz36 (I : Finset ℕ) (f : ℕ → ℚ) (lo : ∀ i, 0≤f i) (hi : ∀ i, f i≤2) :
    (∑i∈I,f i*(1/4:ℚ)^i) ≤ f 0+f 1/4+f 2/16+1/24 := by
  let n := I.sup id+1
  have inside : I⊆Finset.range (3+n) := by
    intro i mem
    have aux : i≤I.sup id := le_sup (f:=id) mem
    apply mem_range.mpr
    dsimp [n]; omega
  have enlarged := sum_le_sum_of_subset_of_nonneg (f:=fun i => f i*(1/4:ℚ)^i)
    inside (fun i _ _ => mul_nonneg (lo i) (by positivity))
  have tail := zz82 n (fun i => f (3+i)) (fun i => hi (3+i))
  rw [sum_range_add] at enlarged
  simp only [pow_add] at enlarged
  have tail_eq : (∑i∈Finset.range n, f (3+i)*((1/4:ℚ)^3*(1/4:ℚ)^i)) =
      ((∑i∈Finset.range n,f (3+i)*(1/4:ℚ)^i))*(1/4:ℚ)^3 := by
    rw [sum_mul]
    apply sum_congr rfl
    intro i _; ring
  rw [tail_eq] at enlarged
  norm_num [sum_range_succ] at enlarged
  linarith

def first (s : ℕ) : ℕ := if s%3=1 then 1 else 2
def zz14 (s i : ℕ) : ℕ := 2^(first s+2*i)*s-1

theorem zz55 (s : ℕ) (I : Finset ℕ) :
    (∑i∈I,zz2 (zz14 s i)/(2:ℚ)^(first s+2*i)) ≤ (zz21 s:ℚ)/768 := by
  have full := zz36 I (fun i => zz2 (zz14 s i))
    (fun i => zz45 _) (fun i => zz23 _)
  have eq (i : ℕ) : zz2 (zz14 s i)/(2:ℚ)^(first s+2*i) =
      zz2 (zz14 s i)*(1/4:ℚ)^i/(2:ℚ)^first s := by
    rw [pow_add,pow_mul]
    norm_num
    rw [div_pow,one_pow]
    ring
  simp_rw [eq]
  rw [←sum_div]
  have a := zz59 (zz14 s 0)
  have b := zz59 (zz14 s 1)
  have c := zz59 (zz14 s 2)
  by_cases mod : s%3=1 <;>
    norm_num [zz14,first,zz21,mod] at a b c ⊢ <;>
    norm_num [zz14,first,mod] at full <;> linarith


theorem zz56 (b : ℕ) : 2^b%3=if b%2=0 then 1 else 2 := by
  induction b with
  | zero => decide
  | succ b ih =>
    rw [pow_succ,Nat.mul_mod,ih]
    split_ifs <;> omega

theorem zz28 {q s b : ℕ} (modq : q%3=1) (bp : 1≤b) (eq : q+1=2^b*s) :
    ∃ i, b=first s+2*i ∧ q=zz14 s i := by
  have rem : (2^b%3)*(s%3)%3=2 := by
    rw [←Nat.mul_mod,←eq]; omega
  rw [zz56] at rem
  have indexEq : b=first s+2*((b-first s)/2) := by
    unfold first
    split_ifs at rem ⊢ <;> omega
  refine ⟨(b-first s)/2,indexEq,?_⟩
  unfold zz14; rw [←indexEq,←eq]; omega

theorem zz24 (s : ℕ) (I : Finset ℕ) :
    (∑i∈I,zz2 (zz14 s i)/(2:ℚ)^(first s+2*i)) ≤ 4/3 := by
  have fin := zz36 I (fun i => zz2 (zz14 s i))
    (fun i => zz45 _) (fun i => zz23 _)
  have eq (i : ℕ) : zz2 (zz14 s i)/(2:ℚ)^(first s+2*i) =
      zz2 (zz14 s i)*(1/4:ℚ)^i/(2:ℚ)^first s := by
    rw [pow_add,pow_mul]; norm_num; rw [div_pow,one_pow]; ring
  simp_rw [eq]
  rw [←sum_div]
  by_cases mod : s%3=1 <;> simp only [first,mod,if_true,if_false] <;>
    norm_num <;> linarith [zz23 (zz14 s 0),zz23 (zz14 s 1),zz23 (zz14 s 2)]

theorem zz60 {m : ℚ} {s : ℕ} (mp : 1 < m) (ms : m≤(s:ℚ)) (i : ℕ) :
    zz2 (zz14 s i)/((zz14 s i:ℚ)-1) ≤
    m/(m-1)/s*(zz2 (zz14 s i)/(2:ℚ)^(first s+2*i)) := by
  let b := first s+2*i
  have bp : 1≤b := by unfold b first; split <;> omega
  have powNat : 2≤2^b := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) bp
  have p2 : (2:ℚ)≤2^b := by exact_mod_cast powNat
  have sp : 0<(s:ℚ) := by linarith
  have natpos : 1≤2^b*s := Nat.mul_pos (by omega) (by exact_mod_cast (show (0:ℚ)<s from sp))
  have cast : (zz14 s i:ℚ)=(2:ℚ)^b*s-1 := by
    unfold zz14; rw [Nat.cast_sub natpos]; push_cast; rfl
  have size : 2*m ≤ (2:ℚ)^b*s := (mul_le_mul_of_nonneg_left ms (by norm_num)).trans
    (mul_le_mul_of_nonneg_right p2 sp.le)
  have rp : 0<(zz14 s i:ℚ)-1 := by linarith
  change _ ≤ m/(m-1)/s*(zz2 (zz14 s i)/(2:ℚ)^b)
  have one : 1/((zz14 s i:ℚ)-1) ≤ m/((m-1)*((2:ℚ)^b*s)) := by
    apply (div_le_div_iff₀ rp (mul_pos (by linarith) (mul_pos (by positivity) sp))).mpr
    rw [cast]
    linarith
  calc
    _ = zz2 (zz14 s i)*(1/((zz14 s i:ℚ)-1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left one (zz45 (zz14 s i))
    _ = _ := by simp only [div_eq_mul_inv,mul_inv_rev]; ring

theorem zz25 {m B : ℚ} {s : ℕ} (T : Finset ℕ)
    (mp : 1 < m) (ms : m≤(s:ℚ))
    (forms : ∀ q∈T, q%3=1 ∧ ∃ b, 1≤b ∧ q+1=2^b*s)
    (series : ∀ I : Finset ℕ, (∑i∈I,zz2 (zz14 s i)/(2:ℚ)^(first s+2*i)) ≤ B) :
    (∑q∈T,zz2 q/((q:ℚ)-1)) ≤ m/(m-1)/s*B := by
  classical
  have existsIndex (q : ℕ) (hq : q∈T) : ∃i,q=zz14 s i := by
    obtain ⟨mod,b,bp,eq⟩ := forms q hq
    obtain ⟨i,_,rr⟩ := zz28 mod bp eq
    exact ⟨i,rr⟩
  let index := fun q => if h : q∈T then (existsIndex q h).choose else 0
  have rootEq {q : ℕ} (hq : q∈T) : q=zz14 s (index q) := by
    simpa only [index,dif_pos hq] using (existsIndex q hq).choose_spec
  have inj : Set.InjOn index (↑T) := fun p hp q hq eq =>
    (rootEq hp).trans ((congrArg (zz14 s) eq).trans (rootEq hq).symm)
  have nt : 0 ≤ m/(m-1)/s := by
    apply div_nonneg (div_nonneg (by linarith) (by linarith)) (by positivity)
  calc
    _ = ∑q∈T,zz2 (zz14 s (index q))/((zz14 s (index q):ℚ)-1) := by
      apply sum_congr rfl; intro q hq; conv_lhs => rw [rootEq hq]
    _ ≤ ∑q∈T,m/(m-1)/s*(zz2 (zz14 s (index q))/(2:ℚ)^(first s+2*index q)) := by
      apply sum_le_sum; intro q _; exact zz60 mp ms _
    _ = m/(m-1)/s*(∑i∈T.image index,zz2 (zz14 s i)/(2:ℚ)^(first s+2*i)) := by
      rw [sum_image inj,mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (series _) nt

end E1052RootWeights

namespace E1052FixedRoots
open E1052DirectTable E1052RootWeights

def zz3 (q : ℕ) : ℚ := zz2 q/((q:ℚ)-1)
def P : ℚ := (1+(1+2/38)/2)*(1/8190+1/524286)+(1+2/32)/131070+4/(2^23-2)
def zz15 (flag : Bool) : Finset ℕ := if flag then
  {19,1783,7927,19*1783,19*7927,1783*7927,19*1783*7927} else
  {19,991,1783,19*991,19*1783,991*1783,19*991*1783}
def zz0 (d : ℕ) : ℕ :=
  if d=19 then 21 else if d=991 then 11 else if d=1783 then 7 else
  if d=7927 then 19 else if d=19*1783 then 9 else if d=19*7927 then 7 else 1
def zz20 (d : ℕ) : ℚ :=
  let x := 2^(zz0 d)*d
  if x=228224 then max ((1+2/38)/(228222:ℚ)) (2/(4*228224-2)) else 2/((x:ℚ)-2)
def V (flag : Bool) : ℚ := ∑d∈zz15 flag,zz20 d
def fixedSet (flag : Bool) : Finset ℕ :=
  if flag then {3,5,7,19,31,223,991,1783,7927} else {3,5,7,19,31,223,991,1783}
def L (flag : Bool) : ℚ := 1-(∏q∈fixedSet flag,(1+1/(q:ℚ)))/2

theorem zz85 : ∀ flag, 1/5100+P+V flag<L flag := by decide +kernel

theorem zz70 : ∀ b : Fin 23,
    let q := 2^b.val-1
    1899≤q → q.gcd zz27=1 → q=8191 ∨ q=131071 ∨ q=524287 := by decide +kernel

theorem zz71 : ∀ flag, ∀ d∈zz15 flag, ∀ b : Fin 21,
    let q := 2^b.val*d-1
    b.val%2=1 → b.val<zz0 d → 1899≤q → (flag=true ∨ q≠7927) →
    q.gcd zz27≠1 ∨ (1367∣q ∧ 1367<q) ∨ (3343∣q ∧ 3343<q) := by decide +kernel

theorem zz86 {flag : Bool} {q d b : ℕ} (hd : d∈zz15 flag) (pp : q.Prime)
    (lo : 1899≤q) (absent : flag=true ∨ q≠7927) (odd : b%2=1) (eq : q+1=2^b*d) :
    zz0 d≤b := by
  by_contra! short
  have top : ∀ f, ∀ t∈zz15 f, zz0 t≤21 := by decide +kernel
  have bd := top flag d hd
  have row := zz71 flag d hd ⟨b,by omega⟩
  change b%2=1 → b<zz0 d → 1899≤2^b*d-1 → _ at row
  rw [←eq,Nat.add_sub_cancel] at row
  rcases row odd short lo absent with bad|⟨dv,lt⟩|⟨dv,lt⟩
  · exact bad (zz4 pp (by omega))
  · rcases (Nat.dvd_prime pp).mp dv with x|x <;> omega
  · rcases (Nat.dvd_prime pp).mp dv with x|x <;> omega

theorem zz32 {q : ℕ} (lo : 1<q) : zz3 q≤2/((q:ℚ)-1) := by
  have rat : 1<(q:ℚ) := by exact_mod_cast lo
  exact div_le_div_of_nonneg_right (zz23 q) (by linarith)

theorem zz87 {flag : Bool} {q d b : ℕ} (hd : d∈zz15 flag) (pp : q.Prime)
    (lo : 1899≤q) (absent : flag=true ∨ q≠7927) (odd : b%2=1) (eq : q+1=2^b*d) :
    zz3 q≤zz20 d := by
  have hb := zz86 hd pp lo absent odd eq
  let x := 2^(zz0 d)*d
  have xmin : ∀ f, ∀ t∈zz15 f, 2<2^(zz0 t)*t := by decide +kernel
  have xnat : 2<x := xmin flag d hd
  have xp : (2:ℚ)<x := by exact_mod_cast xnat
  have qp : (1:ℚ)<q := by exact_mod_cast (by omega : 1<q)
  have ex : x≤q+1 := by rw [eq]; exact Nat.mul_le_mul_right d (Nat.pow_le_pow_right (by decide) hb)
  have ex' : (x:ℚ)≤(q:ℚ)+1 := by exact_mod_cast ex
  change _ ≤ if x=228224 then _ else _
  split
  next specialRoot =>
    by_cases equal : b=zz0 d
    · have qq : q=228223 := by rw [equal] at eq; change q+1=x at eq; omega
      subst q
      exact (div_le_div_of_nonneg_right zz96.2.2.2 (by norm_num : (0:ℚ)≤228223-1)).trans
        (by norm_num)
    · have oddmin : ∀ f, ∀ t∈zz15 f, zz0 t%2=1 := by decide +kernel
      have zz83 : zz0 d+2≤b := by have := oddmin flag d hd; omega
      have four : 4*x≤q+1 := calc
        _ = 2^(zz0 d+2)*d := by simp [x,pow_add]; ring
        _ ≤ _ := eq ▸ Nat.mul_le_mul_right d (Nat.pow_le_pow_right (by decide) zz83)
      rw [specialRoot] at four
      have qr : (4*228224:ℚ)≤(q:ℚ)+1 := by exact_mod_cast four
      apply (zz32 (by omega : 1<q)).trans
      apply le_trans _ (le_max_right _ _)
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  next =>
    exact (zz32 (by omega : 1<q)).trans
      (div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith))

theorem zz61 (flag : Bool) (Q : Finset ℕ) (label : ℕ → ℕ)
    (inj : Set.InjOn label (↑Q))
    (roots : ∀ q∈Q, label q∈zz15 flag ∧ q.Prime ∧ 1899≤q ∧
      (flag=true ∨ q≠7927) ∧ ∃ b, b%2=1 ∧ q+1=2^b*label q) :
    (∑q∈Q,zz3 q)≤V flag := by
  classical
  calc
    _ ≤ ∑q∈Q,zz20 (label q) := by
      apply sum_le_sum
      intro q hq
      obtain ⟨hd,pp,lo,absent,b,odd,eq⟩ := roots q hq
      exact zz87 hd pp lo absent odd eq
    _ = ∑d∈Q.image label,zz20 d := (sum_image inj).symm
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro d mem; obtain ⟨q,hq,rfl⟩ := mem_image.mp mem; exact (roots q hq).1
      · have prices : ∀ f, ∀ t∈zz15 f, 0≤zz20 t := by decide +kernel
        exact fun d hd _ => prices flag d hd

theorem zz46 (I : Finset ℕ) : (∑i∈I,(1/2:ℚ)^i)≤2 := by
  let n := I.sup id+1
  have sub : I⊆Finset.range n := fun i hi => mem_range.mpr
    (Nat.lt_succ_of_le (le_sup (f:=id) hi))
  have partialSum (j : ℕ) : (∑i∈Finset.range j,(1/2:ℚ)^i) ≤ 2 := by
    induction j with
    | zero => norm_num
    | succ j ih =>
      rw [sum_range_succ']
      simp only [pow_succ,←sum_mul,pow_zero]
      linarith
  exact (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => by positivity)).trans (partialSum n)

theorem zz88 (Q : Finset ℕ) (roots : ∀ q∈Q, ∃ b, 23≤b ∧ q+1=2^b) :
    (∑q∈Q,zz3 q) ≤ 4/(2^23-2) := by
  classical
  let i := fun q => if h : q∈Q then (roots q h).choose-23 else 0
  have rep {q : ℕ} (hq : q∈Q) : q+1=2^23*2^(i q) := by
    obtain ⟨b,eq⟩ := (roots q hq).choose_spec
    rw [←pow_add]
    simpa only [i,dif_pos hq,show 23+((roots q hq).choose-23)=(roots q hq).choose by omega] using eq
  have inj : Set.InjOn i (↑Q) := by
    intro p hp q hq hh
    have a := rep hp; have b := rep hq; rw [hh] at a; omega
  have term (q : ℕ) (mem : q∈Q) : zz3 q≤(2/(2^23-2))*(1/2:ℚ)^(i q) := by
    have rr : (q:ℚ)+1=2^23*(2:ℚ)^(i q) := by exact_mod_cast rep mem
    have pow : (1:ℚ)≤2^(i q) := one_le_pow₀ (by norm_num)
    have qr : (1:ℚ)<q := by linarith
    apply (zz32 (by exact_mod_cast qr)).trans
    rw [div_pow,one_pow]
    apply (div_le_iff₀ (by linarith : 0<(q:ℚ)-1)).mpr
    field_simp
    linarith
  have sum := sum_le_sum term
  rw [←mul_sum,←sum_image inj] at sum
  linarith [zz46 (Q.image i)]

theorem zz72 (Q : Finset ℕ)
    (roots : ∀ q∈Q, q.Prime ∧ 1899≤q ∧ ∃ b, q+1=2^b) : (∑q∈Q,zz3 q) ≤ P := by
  classical
  let small : Finset ℕ := {8191,131071,524287}
  have split := sum_filter_add_sum_filter_not Q (fun q => q∈small) zz3
  have early : (∑q∈Q.filter (fun q => q∈small),zz3 q) ≤ ∑q∈small,zz3 q := by
    apply sum_le_sum_of_subset_of_nonneg (fun q h => (mem_filter.mp h).2)
    intro q h _
    have lower : ∀ t∈small, 1<t := by decide +kernel
    have qr : (1:ℚ)<q := by exact_mod_cast lower q h
    exact div_nonneg (zz45 q) (by linarith)
  have rest := zz88 (Q.filter (fun q => q∉small)) (by
    intro q h
    obtain ⟨mem,out⟩ := mem_filter.mp h
    obtain ⟨pp,lo,b,eq⟩ := roots q mem
    refine ⟨b,?_,eq⟩
    by_contra! hb
    have test := zz70 ⟨b,hb⟩
    change 1899≤2^b-1 → _ at test
    rw [←eq,Nat.add_sub_cancel] at test
    rcases test lo (zz4 pp (by omega)) with e|e|e <;> subst q <;> simp [small] at out)
  have short : (∑q∈small,zz3 q) ≤ P-4/(2^23-2) := by decide +kernel
  linarith

end E1052FixedRoots

namespace E1052SimpleSupply
open E1052RootWeights E1052DirectCapacity E1052DirectTable

/-- The available exponent of a zz10 odd prime in the unitary product is one. -/
theorem zz26 {n r : ℕ} (T : Finset ℕ) (odd : Odd r) (once : ¬r^2∣n)
    (product : (∏q∈T,(q+1))∣2*n) {p q : ℕ} (hp : p∈T) (hq : q∈T)
    (rp : r∣p+1) (rq : r∣q+1) : p=q := by
  by_contra ne
  have two : ({p,q}:Finset ℕ)⊆T := by
    intro t ht; simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl <;> assumption
  have take := prod_dvd_prod_of_subset _ _ (fun t : ℕ => t+1) two
  simp [ne] at take
  have copies : r^2∣(p+1)*(q+1) := by simpa [pow_two] using Nat.mul_dvd_mul rp rq
  exact once (((Nat.coprime_two_right.mpr odd).pow_left 2).dvd_of_dvd_mul_left
    (copies.trans (take.trans product)))

theorem zz33 {n q p : ℕ} (T : Finset ℕ) (product : (∏q∈T,(q+1))∣2*n)
    (hq : q∈T) (pp : p.Prime) (odd : 2<p) (dv : p∣q+1) : p∣n := by
  have fact := (dv.trans (dvd_prod_of_mem (fun t : ℕ => t+1) hq)).trans product
  rcases pp.dvd_mul.mp fact with two|done
  · have := Nat.le_of_dvd (by decide : 0<2) two; omega
  · exact done

theorem zz89 {n q p : ℕ} (T : Finset ℕ) (product : (∏q∈T,(q+1))∣2*n)
    (hq : q∈T) (odd : Odd p) (once : ¬ p^2∣n) : ¬p^2∣q+1 := by
  intro dv
  exact once (((Nat.coprime_two_right.mpr odd).pow_left 2).dvd_of_dvd_mul_left
    ((dv.trans (dvd_prod_of_mem (fun t : ℕ => t+1) hq)).trans product))

theorem zz73 {r c : ℕ} (bad : c=8 ∨ c=32)
    (small : c<zz11 r) (jp : 8<zz11 r) :
    ¬(c*r-1).Prime := by
  have table : ∀ t∈([16381,1048573,228223,131071]:List ℕ), ∀ u∈([8,32]:List ℕ),
      u<zz11 t → 499<u*t-1 ∧ (u*t-1).gcd zz27≠1 := by decide +kernel
  have ins : r∈([16381,1048573,228223,131071]:List ℕ) := by
    unfold zz11 at jp; split_ifs at jp <;> simp_all <;> tauto
  obtain ⟨lo,cop⟩ := table r ins c (by simpa using bad) small
  exact fun pp => cop (zz4 pp lo)

theorem zz83 {r q : ℕ} (pr : r.Prime) (pq : q.Prime) (hr : 7<r) (hq : 7<q)
    (rm : r%3=1) (qm : q%3=1) (f5 : ¬5∣q+1) (f7 : ¬7∣q+1) (f13 : ¬13∣q+1)
    (dv : r∣q+1) : q+1=2*r ∨ zz11 r*r≤q+1 := by
  obtain ⟨c,eq⟩ := dv
  have ro := Nat.odd_iff.mp (pr.odd_of_ne_two (by omega))
  have qo := Nat.odd_iff.mp (pq.odd_of_ne_two (by omega))
  have r6 : r%6=1 := by omega
  have c6 : (q+1)%6=2 := by omega
  rw [eq,Nat.mul_mod,r6,one_mul,Nat.mod_mod] at c6
  by_cases small : c<zz11 r
  · left
    have upper : zz11 r≤38 := by unfold zz11; split <;> first | decide | split <;> decide
    have forbid (t : ℕ) (abs : ¬t∣q+1) : ¬t∣c := fun d => abs (eq ▸ d.trans (dvd_mul_left _ _))
    have no5 := forbid 5 f5
    have no7 := forbid 7 f7
    have no13 := forbid 13 f13
    have finite : ∀ t : Fin 38, t.val%6=2 → ¬5∣t.val → ¬7∣t.val → ¬13∣t.val →
        t.val=2 ∨ t.val=8 ∨ t.val=32 := by decide +kernel
    have cases : c=2 ∨ c=8 ∨ c=32 :=
      finite ⟨c,lt_of_lt_of_le small upper⟩ c6 no5 no7 no13
    rcases cases with e|rest
    · simpa [e,Nat.mul_comm] using eq
    · have high : 8<zz11 r := by rcases rest with e|e <;> omega
      have comp := zz73 rest small high
      rw [Nat.mul_comm,←eq,Nat.add_sub_cancel] at comp
      exact (comp pq).elim
  · right
    rw [eq,Nat.mul_comm r c]
    exact Nat.mul_le_mul_right _ (by omega)

theorem zz74 {n : ℕ} (U T : Finset ℕ) (sub : T⊆U)
    (product : (∏q∈U,(q+1))∣2*n)
    (pr : ∀ q∈T, q.Prime ∧ 499<q ∧ ¬q^2∣n)
    (filters : ∀ q∈T, q%3=1 ∧ ¬5∣q+1 ∧ ¬7∣q+1 ∧ ¬13∣q+1) :
    (∑q∈T,1/((q:ℚ)+1)) ≤
    ∑q∈T.filter (fun q => ∀r∈T, ¬r∣q+1), zz2 q/((q:ℚ)-1) := by
  have aliveT (q : ℕ) (hq : q∈T) : zz5 q=true := by
    obtain ⟨pp,lo,_⟩ := pr q hq
    simp [zz5,zz4 pp lo]
  have hj (q : ℕ) : 4≤zz11 q := by unfold zz11; split <;> first | decide | split <;> decide
  apply le_trans (zz98 T zz5 zz11 hj 2 _ _ _) (le_of_eq ?_)
  · exact fun q hq => ⟨by have := (pr q hq).2.1; omega,aliveT q hq⟩
  · intro r hr p hp q hq rp rq
    exact zz26 U ((pr r hr).1.odd_of_ne_two (by have := (pr r hr).2.1; omega))
      (pr r hr).2.2 product (sub hp) (sub hq) rp rq
  · intro r hr q hq dv
    obtain ⟨rm,_,_,_⟩ := filters r hr
    obtain ⟨qm,f5,f7,f13⟩ := filters q hq
    obtain ⟨rp,rb,_⟩ := pr r hr
    obtain ⟨qp,qb,_⟩ := pr q hq
    exact zz83 rp qp (by omega) (by omega) rm qm f5 f7 f13 dv
  · apply sum_congr rfl; intro q hq
    simp [zz2,aliveT q (mem_filter.mp hq).1]

end E1052SimpleSupply

namespace E1052RootFactors
open E1052SimpleSupply E1052FixedRoots

def zz31 (flag : Bool) : Finset ℕ :=
  if flag then {19,1783,7927} else {19,991,1783}

theorem zz94 : ∀ flag, ∀ p∈fixedSet flag, p∉zz31 flag →
    ∃ t∈fixedSet flag,p∣t+1 := by decide +kernel

theorem zz62 : ∀ flag, ∀ p∈fixedSet flag, p.Prime ∧ 2<p := by
  intro flag p mem
  cases flag <;> simp only [fixedSet,Bool.false_eq_true,if_false,if_true,
    mem_insert,mem_singleton] at mem
  · rcases mem with e|e|e|e|e|e|e|e <;> subst p <;> norm_num
  · rcases mem with e|e|e|e|e|e|e|e|e <;> subst p <;> norm_num

theorem zz34 : ∀ flag, ∀ p∈zz31 flag, p∈fixedSet flag ∧ p%3=1 := by decide +kernel

theorem zz30 {n q : ℕ} (flag : Bool) (U : Finset ℕ)
    (once : ∀p∈U, ¬p^2∣n) (prod : (∏p∈U,(p+1))∣2*n)
    (fixed : fixedSet flag⊆U) (mem : q∈U) (out : q∉fixedSet flag) :
    ∀ p∈fixedSet flag, p∉zz31 flag → ¬p∣q+1 := by
  intro p hp used dv
  obtain ⟨t,ht,dt⟩ := zz94 flag p hp used
  have ⟨pp,gt⟩ := zz62 flag p hp
  have same := zz26 U (pp.odd_of_ne_two (by omega)) (once p (fixed hp))
    prod mem (fixed ht) dv dt
  exact out (same ▸ ht)

theorem zz63 {n q : ℕ} (flag : Bool) (U : Finset ℕ)
    (once : ∀p∈U, ¬p^2∣n) (prod : (∏p∈U,(p+1))∣2*n)
    (fixed : fixedSet flag⊆U) (mem : q∈U) (out : q∉fixedSet flag)
    (pp : q.Prime) (gt : 3<q) (no13 : ¬13∣n) :
    q%3=1 ∧ ¬5∣q+1 ∧ ¬7∣q+1 ∧ ¬13∣q+1 := by
  have all := zz30 flag U once prod fixed mem out
  have spent (p : ℕ) (h : p=3 ∨ p=5 ∨ p=7) : ¬p∣q+1 := by
    apply all p <;> cases flag <;> rcases h with e|e|e <;> subst p <;> decide
  have f3 := spent 3 (by simp)
  have q3 : ¬3∣q := by
    intro d
    rcases (Nat.dvd_prime pp).mp d with e|e <;> omega
  exact ⟨by omega,spent 5 (by simp),spent 7 (by simp),
    fun d => no13 (zz33 U prod mem (by decide) (by decide) d)⟩

/-- Remove the power of two and every available fixed zz10 label from a zz14. -/
theorem zz90 {n q : ℕ} (flag : Bool) (U S : Finset ℕ)
    (once : ∀p∈U, ¬p^2∣n) (prod : (∏p∈U,(p+1))∣2*n)
    (fixed : fixedSet flag⊆U) (mem : q∈U) (out : q∉fixedSet flag)
    (pp : q.Prime) (gt : 3<q) (zz14 : ∀r∈U\fixedSet flag, ¬r∣q+1)
    (cover : ∀p, p.Prime → p∣n → p=2 ∨ p∈U ∨ p∈S) :
    ∃ b d g, 1≤b ∧ (d=1 ∨ d∈zz15 flag) ∧ 0<g ∧
      (∀p,p.Prime → p∣g → p∈S) ∧ q+1=2^b*d*g := by
  classical
  let x := q+1
  let P := x.primeFactors.erase 2
  let E := P.filter (fun p => p∈zz31 flag)
  let G := P.filter (fun p => p∉zz31 flag)
  let d := ∏p∈E,p
  let g := ∏p∈G,p^x.factorization p
  have nz : x≠0 := by dsimp [x]; omega
  have even : 2∣x := by have := Nat.odd_iff.mp (pp.odd_of_ne_two (by omega)); dsimp [x]; omega
  have two := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,even,nz⟩
  have bpos := Nat.prime_two.factorization_pos_of_dvd nz even
  have ep {p : ℕ} (h : p∈E) : x.factorization p=1 := by
    obtain ⟨base,ok⟩ := mem_filter.mp h
    have prime := Nat.prime_of_mem_primeFactors (mem_erase.mp base).2
    have div := Nat.dvd_of_mem_primeFactors (mem_erase.mp base).2
    have pos := prime.factorization_pos_of_dvd nz div
    have fr := (zz34 flag p ok).1
    have notsq := zz89 U prod mem (prime.odd_of_ne_two (mem_erase.mp base).1)
      (once p (fixed fr))
    change ¬p^2∣x at notsq
    rw [prime.pow_dvd_iff_le_factorization nz] at notsq
    omega
  have dn : d=1 ∨ d∈zz15 flag := by
    have tab : ∀ f, ∀ A∈(zz31 f).powerset, (∏p∈A,p)=1 ∨ (∏p∈A,p)∈zz15 f := by decide +kernel
    exact tab flag E (mem_powerset.mpr (fun p h => (mem_filter.mp h).2))
  have gp : 0<g := prod_pos fun p hp => pow_pos
    (Nat.prime_of_mem_primeFactors (mem_erase.mp (mem_filter.mp hp).1).2).pos _
  refine ⟨x.factorization 2,d,g,bpos,dn,gp,?_,?_⟩
  · intro p prime div
    obtain ⟨t,ht,powdiv⟩ := (prime.prime.dvd_finsetProd_iff (fun t => t^x.factorization t)).mp div
    have pt := prime.dvd_of_dvd_pow powdiv
    obtain ⟨htP,notfree⟩ := mem_filter.mp ht
    obtain ⟨ne,hin⟩ := mem_erase.mp htP
    have tp := Nat.prime_of_mem_primeFactors hin
    obtain rfl := (Nat.prime_dvd_prime_iff_eq prime tp).mp pt
    have pd := Nat.dvd_of_mem_primeFactors hin
    have pn := zz33 U prod mem prime (by have := prime.two_le; omega) pd
    rcases cover p prime pn with two|zz10|done
    · contradiction
    · by_cases fr : p∈fixedSet flag
      · exact (zz30 flag U once prod fixed mem out p fr notfree pd).elim
      · exact (zz14 p (mem_sdiff.mpr ⟨zz10,fr⟩) pd).elim
    · exact done
  · have parts := prod_filter_mul_prod_filter_not P (fun p => p∈zz31 flag)
      (fun p => p^x.factorization p)
    change (∏p∈E,p^x.factorization p)*g=∏p∈P,p^x.factorization p at parts
    have de : (∏p∈E,p^x.factorization p)=d := prod_congr rfl (fun p h => by rw [ep h,pow_one])
    rw [de] at parts
    have whole := mul_prod_erase x.primeFactors (fun p => p^x.factorization p) two
    change 2^x.factorization 2*(∏p∈P,p^x.factorization p)=_ at whole
    rw [←parts,←Nat.prod_primeFactors_pow_factorization nz] at whole
    simpa [Nat.mul_assoc] using whole.symm

end E1052RootFactors

namespace E1052GroupedRoots
open E1052RootWeights E1052FixedRoots E1052RootFactors E1052DirectSupport E1052SimpleSupply

def zz91 (d : ℕ) : ℕ :=
  if 19∣d then 19 else if 991∣d then 991 else if 1783∣d then 1783 else 7927

theorem zz95 : ∀ f, ∀ d∈zz15 f, zz91 d∈zz31 f ∧ zz91 d∣d ∧ 0<d ∧ d%3=1 := by
  decide +kernel

theorem zz42 {g : ℕ} {m : ℚ} (gt : 1<g) (S : Finset ℕ)
    (smooth : ∀p,p.Prime → p∣g → p∈S) (minimum : ∀p∈S,m≤(p:ℚ)) : m≤(g:ℚ) := by
  have p := Nat.minFac_prime (by omega : g≠1)
  exact (minimum _ (smooth _ p (Nat.minFac_dvd g))).trans
    (by exact_mod_cast Nat.minFac_le (by omega : 0<g))

theorem zz75 {m : ℚ} {flag : Bool} {n : ℕ} (U Q S : Finset ℕ) (d g : ℕ → ℕ)
    (mp : 1 < m) (minimum : ∀p∈S,m≤(p:ℚ))
    (once : ∀p∈U, ¬p^2∣n) (prod : (∏p∈U,(p+1))∣2*n) (sub : Q⊆U)
    (fixed : fixedSet flag⊆U)
    (form : ∀q∈Q,d q∈zz15 flag ∧ 1<g q ∧
      (∀p,p.Prime → p∣g q → p∈S) ∧ ∃ b,1≤b ∧ q+1=2^b*d q*g q) :
    (∑q∈Q,zz3 q) ≤ ∑p∈zz31 flag,1/((p:ℚ)*m-1) := by
  classical
  let j := fun q => zz91 (d q)
  have facts {q : ℕ} (mem : q∈Q) : j q∈zz31 flag ∧ j q∣q+1 ∧
      2*(j q:ℚ)*m≤(q:ℚ)+1 := by
    obtain ⟨lab,gt,smooth,b,bp,eq⟩ := form q mem
    obtain ⟨fr,pd,dp,_⟩ := zz95 flag (d q) lab
    have jp : j q≤d q := Nat.le_of_dvd dp pd
    have eq' : (q:ℚ)+1=(2:ℚ)^b*d q*g q := by exact_mod_cast eq
    have two : 2≤2^b := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) bp
    refine ⟨fr,eq ▸ (pd.trans (dvd_mul_left _ _)).trans (dvd_mul_right _ _),?_⟩
    rw [eq']
    exact mul_le_mul (mul_le_mul (by exact_mod_cast two) (by exact_mod_cast jp)
      (by positivity) (by positivity)) (zz42 gt S smooth minimum) (by linarith) (by positivity)
  have jprime : ∀ f, ∀p∈zz31 f, p.Prime ∧ 2<p := by
    intro f p mem
    cases f <;> simp [zz31] at mem <;> rcases mem with e|e|e <;> subst p <;> norm_num
  have inj : Set.InjOn j (↑Q) := by
    intro a ha b hb eq
    obtain ⟨pp,odd⟩ := jprime flag _ (facts ha).1
    exact zz26 U (pp.odd_of_ne_two (by omega)) (once _ (fixed (zz34 flag _ (facts ha).1).1))
      prod (sub ha) (sub hb) (facts ha).2.1 (eq ▸ (facts hb).2.1)
  have pos (p : ℕ) (fr : p∈zz31 flag) : 0<(p:ℚ)*m-1 := by
    have low : (2:ℚ)<p := by exact_mod_cast (jprime flag p fr).2
    nlinarith [mul_nonneg (sub_nonneg.mpr low.le) (sub_nonneg.mpr mp.le)]
  calc
    _ ≤ ∑q∈Q,1/((j q:ℚ)*m-1) := by
      apply sum_le_sum
      intro q mem
      obtain ⟨fr,_,big⟩ := facts mem
      have pi := pos _ fr
      have qr : 0<(q:ℚ)-1 := by linarith
      change zz2 q/((q:ℚ)-1) ≤ _
      apply (div_le_div_iff₀ qr pi).mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr (zz23 q)) pi.le]
    _ = ∑p∈Q.image j,1/((p:ℚ)*m-1) := by rw [sum_image inj]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
      (by intro p h; obtain ⟨q,mem,rfl⟩ := mem_image.mp h; exact (facts mem).1)
      (fun p mem _ => one_div_nonneg.mpr (pos p mem).le)

theorem zz64 {m : ℚ} (S Q : Finset ℕ) (g : ℕ → ℕ)
    (mp : 1 < m) (minimum : ∀p∈S,m≤(p:ℚ))
    (form : ∀q∈Q, g q∈S ∧ q%3=1 ∧ ∃ b,1≤b ∧ q+1=2^b*g q) :
    (∑q∈Q,zz3 q) ≤ m/(m-1)*(∑s∈S,zz17 s) := by
  classical
  have group := sum_fiberwise_of_maps_to (fun q mem => (form q mem).1) zz3
  rw [←group,mul_sum]
  apply sum_le_sum
  intro s mem
  have shapes : ∀q∈Q.filter (fun q => g q=s), q%3=1 ∧ ∃b,1≤b ∧ q+1=2^b*s := by
    intro q h; obtain ⟨hq,eq⟩ := mem_filter.mp h; simpa [←eq] using (form q hq).2
  unfold zz17
  split
  · have b := zz25 _ mp (minimum s mem) shapes (zz55 s)
    calc _ ≤ _ := b
         _ = _ := by simp only [div_eq_mul_inv,mul_inv_rev]; ring
  · have b := zz25 _ mp (minimum s mem) shapes (zz24 s)
    calc _ ≤ _ := b
         _ = _ := by ring

theorem zz47 {m H : ℚ} (S Q : Finset ℕ) (g : ℕ → ℕ)
    (mp : 1 < m) (minimum : ∀p∈S,m≤(p:ℚ))
    (hs : (∑p∈S,1/(p:ℚ))≤H) (small : H<1)
    (form : ∀q∈Q, 1<g q ∧ ¬(g q).Prime ∧ (∀p,p.Prime → p∣g q → p∈S) ∧
      q%3=1 ∧ ∃ b,1≤b ∧ q+1=2^b*g q) :
    (∑q∈Q,zz3 q) ≤ m/(m-1)*(4/3)*H^2/(1-H) := by
  classical
  let G := Q.image g
  let A := ∑p∈S,1/(p:ℚ)
  have ap : 0≤A := sum_nonneg (fun p _ => by positivity)
  have smooth (t : ℕ) (mem : t∈G) : 1<t ∧ ¬t.Prime ∧ ∀p,p.Prime → p∣t → p∈S := by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp mem
    exact ⟨(form q hq).1,(form q hq).2.1,(form q hq).2.2.1⟩
  have all := E1052SmoothMass.smooth_composites S G smooth (lt_of_le_of_lt hs small)
  have zz37 : A^2/(1-A)≤H^2/(1-H) := by
    change A≤H at hs
    apply div_le_div₀ (by positivity) (by nlinarith [sq_nonneg (H-A)]) (by linarith) (by linarith)
  have cpos : 0 ≤ m/(m-1)*(4/3:ℚ) := by
    apply mul_nonneg (div_nonneg (by linarith) (by linarith)) (by norm_num)
  have group := sum_fiberwise_of_maps_to (s:=Q) (t:=G) (g:=g)
    (fun q h => mem_image_of_mem _ h) zz3
  calc
    _ = _ := group.symm
    _ ≤ ∑t∈G,m/(m-1)*(4/3)*(1/(t:ℚ)) := by
      apply sum_le_sum
      intro t ht
      have shapes : ∀q∈Q.filter (fun q => g q=t), q%3=1 ∧ ∃b,1≤b ∧ q+1=2^b*t := by
        intro q h; obtain ⟨hq,eq⟩ := mem_filter.mp h; simpa [←eq] using (form q hq).2.2.2
      have lo := zz42 (smooth t ht).1 S (smooth t ht).2.2 minimum
      have bound := zz25 _ mp lo shapes (zz24 t)
      exact bound.trans_eq (by ring)
    _ = _ := (mul_sum ..).symm
    _ ≤ (m/(m-1)*(4/3))*(H^2/(1-H)) := mul_le_mul_of_nonneg_left (all.trans zz37) cpos
    _ = _ := by ring

end E1052GroupedRoots

namespace E1052PathTotal
open E1052RootWeights E1052FixedRoots E1052RootFactors E1052SimpleSupply
open E1052GroupedRoots E1052DirectSupport

theorem paths_total {n : ℕ} (flag : Bool) (U S : Finset ℕ) {m H : ℚ}
    (mp : 1 < m) (minimum : ∀p∈S,m≤(p:ℚ)) (hs : (∑p∈S,1/(p:ℚ))≤H) (small : H<1)
    (prod : (∏p∈U,(p+1))∣2*n) (up : ∀p∈U,p.Prime ∧ ¬p^2∣n)
    (fixed : fixedSet flag⊆U) (large : ∀p∈U\fixedSet flag,1899≤p)
    (status : flag=true ∨ 7927∉U) (no13 : ¬13∣n)
    (cover : ∀p,p.Prime → p∣n → p=2 ∨ p∈U ∨ p∈S) :
    (∑q∈U\fixedSet flag,1/((q:ℚ)+1)) ≤
      P+V flag+(∑p∈zz31 flag,1/((p:ℚ)*m-1))+
      m/(m-1)*(∑s∈S,zz17 s)+m/(m-1)*(4/3)*H^2/(1-H) := by
  classical
  let T := U\fixedSet flag
  let Q := T.filter (fun q => ∀r∈T, ¬r∣q+1)
  have sub : T⊆U := sdiff_subset
  have once := fun p hp => (up p hp).2
  have ok (q : ℕ) (hq : q∈T) := zz63 flag U once prod fixed (sub hq)
    (mem_sdiff.mp hq).2 (up q (sub hq)).1 (by have := large q hq; omega) no13
  have physical : (∑q∈T,1/((q:ℚ)+1)) ≤ ∑q∈Q,zz3 q := zz74 U T sub prod
    (fun q hq => ⟨(up q (sub hq)).1,by have := large q hq; omega,(up q (sub hq)).2⟩) ok
  have all (q : ℕ) : ∃ b d g, q∈Q → 1≤b ∧ (d=1 ∨ d∈zz15 flag) ∧ 0<g ∧
      (∀p,p.Prime → p∣g → p∈S) ∧ q+1=2^b*d*g := by
    by_cases here : q∈Q
    · obtain ⟨t,zz14⟩ := mem_filter.mp here
      obtain ⟨b,d,g,val⟩ := zz90 flag U S once prod fixed (sub t) (mem_sdiff.mp t).2
        (up q (sub t)).1 (by have := large q t; omega) zz14 cover
      exact ⟨b,d,g,fun _ => val⟩
    · exact ⟨0,0,0,fun h => (here h).elim⟩
  choose b d g specs using all
  let zz10 := Q.filter (fun q => g q=1)
  let mixed := Q.filter (fun q => g q≠1)
  let pure := zz10.filter (fun q => d q=1)
  let constant := zz10.filter (fun q => d q≠1)
  let naked := mixed.filter (fun q => d q=1)
  let labelled := mixed.filter (fun q => d q≠1)
  let singles := naked.filter (fun q => (g q).Prime)
  let composites := naked.filter (fun q => ¬(g q).Prime)
  have tmem {q : ℕ} (h : q∈Q) : q∈T := (mem_filter.mp h).1
  have nonsmall {q : ℕ} (h : q∈Q) := large q (tmem h)
  have isprime {q : ℕ} (h : q∈Q) := (up q (sub (tmem h))).1
  have rmod {q : ℕ} (h : q∈Q) := (ok q (tmem h)).1
  have is794 {q : ℕ} (h : q∈Q) : flag=true ∨ q≠7927 := by
    rcases status with yes|no
    · exact Or.inl yes
    · exact Or.inr (fun eq => no (eq ▸ sub (tmem h)))
  have specPure := zz72 pure (by
    intro q h
    obtain ⟨hsimp,hd⟩ := mem_filter.mp h
    obtain ⟨hq,hg⟩ := mem_filter.mp hsimp
    exact ⟨isprime hq,nonsmall hq,b q,by simpa [hd,hg] using (specs q hq).2.2.2.2⟩)
  have fc {q : ℕ} (hc : q∈constant) : q∈Q ∧ d q∈zz15 flag ∧ q+1=2^(b q)*d q := by
    obtain ⟨hsimp,hd⟩ := mem_filter.mp hc
    obtain ⟨hq,hg⟩ := mem_filter.mp hsimp
    exact ⟨hq,(specs q hq).2.1.resolve_left hd,by simpa [hg] using (specs q hq).2.2.2.2⟩
  have tab : ∀ f, ∀ t∈zz15 f, zz91 t∈zz31 f ∧ zz91 t∣t ∧ t%3=1 := by decide +kernel
  have memFree : ∀ f, ∀ p∈zz31 f, Odd p := by
    intro f p h
    cases f <;> simp [zz31] at h <;> rcases h with e|e|e <;> subst p <;> decide
  have fixedUse {q : ℕ} (h : q∈constant) : zz91 (d q)∣q+1 :=
    (fc h).2.2 ▸ (tab flag _ (fc h).2.1).2.1.trans (dvd_mul_left _ _)
  have inj : Set.InjOn d (↑constant) := by
    intro p hp q hq eq
    have fr := (tab flag _ (fc hp).2.1).1
    exact zz26 U (memFree flag _ fr) (once _ (fixed (zz34 flag _ fr).1))
      prod (sub (tmem (fc hp).1)) (sub (tmem (fc hq).1)) (fixedUse hp) (eq ▸ fixedUse hq)
  have specFixed := zz61 flag constant d inj (by
    intro q h
    obtain ⟨hq,lab,eq⟩ := fc h
    obtain ⟨i,idx,_⟩ := zz28 (rmod hq) (specs q hq).1 eq
    rw [first,if_pos (tab flag _ lab).2.2] at idx
    exact ⟨lab,isprime hq,nonsmall hq,is794 hq,b q,by omega,eq⟩)
  have specMixed := zz75 (flag:=flag) U labelled S d g mp minimum once prod
    (fun q h => sub (tmem (mem_filter.mp (mem_filter.mp h).1).1)) fixed (by
      intro q h
      obtain ⟨hm,hd⟩ := mem_filter.mp h
      obtain ⟨hq,hg⟩ := mem_filter.mp hm
      obtain ⟨bp,lab,gp,smooth,eq⟩ := specs q hq
      exact ⟨lab.resolve_left hd,by omega,smooth,b q,bp,eq⟩)
  have nakedSpec {q : ℕ} (h : q∈naked) : q∈Q ∧ 1<g q ∧ (∀p,p.Prime → p∣g q → p∈S) ∧
      ∃e,1≤e ∧ q+1=2^e*g q := by
    obtain ⟨hm,hd⟩ := mem_filter.mp h
    obtain ⟨hq,hg⟩ := mem_filter.mp hm
    obtain ⟨bp,_,gp,smooth,eq⟩ := specs q hq
    exact ⟨hq,by omega,smooth,b q,bp,by simpa [hd] using eq⟩
  have specSingle := zz64 S singles g mp minimum (by
    intro q h
    obtain ⟨hn,pr⟩ := mem_filter.mp h
    obtain ⟨hq,_,smooth,eq⟩ := nakedSpec hn
    exact ⟨smooth _ pr (dvd_refl _),rmod hq,eq⟩)
  have specComposite := zz47 S composites g mp minimum hs small (by
    intro q h
    obtain ⟨hn,pr⟩ := mem_filter.mp h
    obtain ⟨hq,gt,smooth,eq⟩ := nakedSpec hn
    exact ⟨gt,pr,smooth,rmod hq,eq⟩)
  have splitQ : (∑q∈zz10,zz3 q)+(∑q∈mixed,zz3 q)=∑q∈Q,zz3 q :=
    sum_filter_add_sum_filter_not ..
  have splitSimple : (∑q∈pure,zz3 q)+(∑q∈constant,zz3 q)=∑q∈zz10,zz3 q :=
    sum_filter_add_sum_filter_not ..
  have splitMixed : (∑q∈naked,zz3 q)+(∑q∈labelled,zz3 q)=∑q∈mixed,zz3 q :=
    sum_filter_add_sum_filter_not ..
  have splitNaked : (∑q∈singles,zz3 q)+(∑q∈composites,zz3 q)=∑q∈naked,zz3 q :=
    sum_filter_add_sum_filter_not ..
  change (∑q∈T,1/((q:ℚ)+1))≤_
  linarith

end E1052PathTotal

namespace E1052UnitaryDeficit

def zz10 (n : ℕ) : Finset ℕ := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)

theorem zz76 {n : ℕ} (perfect : (∏p∈n.primeFactors,(p^n.factorization p+1))=2*n) :
    (∏p∈zz10 n,(p+1))∣2*n := by
  rw [←perfect]
  have same : (∏p∈zz10 n,(p+1))=∏p∈zz10 n,(p^n.factorization p+1) := by
    apply prod_congr rfl
    intro p hp
    rw [(mem_filter.mp hp).2.2,pow_one]
  exact same ▸ prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)

theorem zz84 (S : Finset ℕ) : (∑p∈S,(1/(p:ℚ))^2)≤(∑p∈S,1/(p:ℚ))^2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S out ih =>
    rw [sum_insert out,sum_insert out]
    have pos : (0:ℚ)≤(1/(p:ℚ))*(∑t∈S,1/(t:ℚ)) :=
      mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity))
    nlinarith only [pos,ih]

theorem zz38 {n : ℕ} (nz : n≠0)
    (perfect : (∏p∈n.primeFactors,(p^n.factorization p+1))=2*n)
    (F : Finset ℕ) (fixed : F⊆zz10 n) :
    1-(∏p∈F,(1+1/(p:ℚ)))/2 ≤ ∑p∈n.primeFactors\F,1/((p:ℚ)^n.factorization p+1) := by
  classical
  let P := n.primeFactors
  let X := fun p : ℕ => (p:ℚ)^n.factorization p
  let v := fun p : ℕ => X p/(X p+1)
  have xp (p : ℕ) : 0≤X p := by dsimp [X]; positivity
  have prodX : (∏p∈P,X p)=(n:ℚ) := by
    dsimp [P,X]; exact_mod_cast (Nat.prod_primeFactors_pow_factorization nz).symm
  have plus : (∏p∈P,(X p+1))=2*(n:ℚ) := by dsimp [P,X]; exact_mod_cast perfect
  have prodv : (∏p∈P,v p)=1/2 := by
    dsimp [v]; rw [prod_div_distrib,prodX,plus]
    field_simp [show (n:ℚ)≠0 by exact_mod_cast nz]
  have sub (p : ℕ) (hp : p∈F) : p∈P := (mem_filter.mp (fixed hp)).1
  have fixedMul : (∏p∈F,(1+1/(p:ℚ)))*(∏p∈F,v p)=1 := by
    rw [←prod_mul_distrib]
    apply prod_eq_one
    intro p h
    have pp := Nat.prime_of_mem_primeFactors (sub p h)
    have pos : 0<(p:ℚ) := by exact_mod_cast pp.pos
    dsimp [v,X]
    rw [(mem_filter.mp (fixed h)).2.2,pow_one]
    field_simp
  have comp := prod_sdiff (f:=v) (show F⊆P from fun p hp => sub p hp)
  rw [prodv] at comp
  have remain : (∏p∈P\F,v p)=(∏p∈F,(1+1/(p:ℚ)))/2 := by
    calc
      _ = ((∏p∈F,(1+1/(p:ℚ)))*(∏p∈F,v p))*(∏p∈P\F,v p) := by rw [fixedMul,one_mul]
      _ = (∏p∈F,(1+1/(p:ℚ)))*((∏p∈P\F,v p)*(∏p∈F,v p)) := by ring
      _ = _ := by rw [comp]; ring
  have val (p : ℕ) : 1-v p=1/(X p+1) := by
    have nonzero : X p+1≠0 := by linarith [xp p]
    dsimp [v]; field_simp; ring
  have deficit := E1052ProductBudget.deficit (P\F) v (by
    intro p _
    have top : 0<X p+1 := by linarith [xp p]
    exact ⟨div_nonneg (xp p) top.le,(div_le_one top).mpr (by linarith)⟩)
  rw [remain] at deficit
  simp_rw [val] at deficit
  exact deficit

theorem zz92 {n : ℕ} (nz : n≠0) (perfect : (∏p∈n.primeFactors,(p^n.factorization p+1))=2*n)
    (binary : 48≤n.factorization 2) (F S : Finset ℕ) (fixed : F⊆zz10 n)
    (rep : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) :
    1-(∏p∈F,(1+1/(p:ℚ)))/2 ≤
    1/2^48+(∑p∈S,1/(p:ℚ))^2+(∑p∈zz10 n\F,1/((p:ℚ)+1)) := by
  classical
  let P := n.primeFactors
  let X := fun p : ℕ => (p:ℚ)^n.factorization p
  have deficit := zz38 nz perfect F fixed
  change _ ≤ ∑p∈P\F,1/(X p+1) at deficit
  have upto (p : ℕ) (hp : p∈P\F) :
      1/(X p+1) ≤ (if p=2 then 1/(2:ℚ)^48 else 0)+
        (if p∈S then (1/(p:ℚ))^2 else 0)+
        (if p∈zz10 n\F then 1/((p:ℚ)+1) else 0) := by
    have ⟨mem,out⟩ := mem_sdiff.mp hp
    have pr := Nat.prime_of_mem_primeFactors mem
    have ep := pr.factorization_pos_of_dvd nz (Nat.dvd_of_mem_primeFactors mem)
    have pos : (0:ℚ)<p := by exact_mod_cast pr.pos
    by_cases two : p=2
    · subst p
      have lo : (2:ℚ)^48≤X 2 := by dsimp [X]; exact pow_le_pow_right₀ (by norm_num) binary
      have b : 1/(X 2+1)≤1/(2:ℚ)^48 := one_div_le_one_div_of_le (by positivity) (by linarith)
      apply b.trans
      simp only [if_true]
      apply le_trans (le_add_of_nonneg_right (by split <;> positivity)) (le_add_of_nonneg_right ?_)
      split <;> positivity
    · rw [if_neg two]
      by_cases one : n.factorization p=1
      · have zz64 : p∈zz10 n\F := mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem,two,one⟩,out⟩
        rw [if_pos zz64,show X p=(p:ℚ) by simp [X,one]]
        split_ifs <;> linarith [sq_nonneg (1/(p:ℚ))]
      · have repeated := (rep p).mpr ⟨pr,two,(pr.pow_dvd_iff_le_factorization nz).mpr (by omega)⟩
        have pow : (p:ℚ)^2≤X p := by
          apply pow_le_pow_right₀ (by exact_mod_cast pr.one_le); omega
        have b : 1/(X p+1)≤(1/(p:ℚ))^2 := by
          rw [div_pow,one_pow]; exact one_div_le_one_div_of_le (by positivity) (by linarith)
        rw [if_pos repeated,zero_add]
        split_ifs <;> linarith [show 0≤1/((p:ℚ)+1) by positivity]
  have s := sum_le_sum upto
  simp only [sum_add_distrib,sum_ite_eq',←sum_filter] at s
  have bins : (if 2∈P\F then (1:ℚ)/2^48 else 0)≤1/2^48 := by split <;> norm_num
  have smallS : (∑p∈(P\F).filter (fun p => p∈S),(1/(p:ℚ))^2)≤∑p∈S,(1/(p:ℚ))^2 :=
    sum_le_sum_of_subset_of_nonneg (fun p hp => (mem_filter.mp hp).2)
      (fun p _ _ => sq_nonneg _)
  have smallU : (∑p∈(P\F).filter (fun p => p∈zz10 n\F),1/((p:ℚ)+1))≤
      ∑p∈zz10 n\F,1/((p:ℚ)+1) := sum_le_sum_of_subset_of_nonneg
    (fun p hp => (mem_filter.mp hp).2) (fun p _ _ => by positivity)
  have sq := zz84 S
  linarith only [s,deficit,bins,smallS,smallU,sq]

end E1052UnitaryDeficit

namespace E1052DirectObstruction
open E1052FixedRoots E1052RootFactors E1052UnitaryDeficit E1052DirectTable E1052DirectSupport

theorem zz77 (f : Bool) {m : ℚ} (lo : 1 < m) :
    (∑p∈zz31 f,1/((p:ℚ)*m-1)) ≤ 1/(19*m-1)+1/(991*m-1)+1/(1783*m-1) := by
  have less : 1/(7927*m-1)≤1/(991*m-1) := one_div_le_one_div_of_le (by linarith) (by linarith)
  simp only [one_div] at less
  cases f <;> norm_num [zz31,sum_insert] <;> linarith

theorem nondirect {n : ℕ} (nz : n≠0) (S : Finset ℕ)
    (perfect : (∏p∈n.primeFactors,(p^n.factorization p+1))=2*n)
    (rep : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (positive : ∀p∈S,S.card+2<p)
    (thin : (∏p∈S,((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (k0 : 1≤S.card) (k1 : S.card≤20) (b48 : 48≤n.factorization 2) (d16 : 16∣n.factorization 2)
    (known : ∀p∈fixedSet false, p∣n)
    (only : ∀p,p.Prime → p∣n → p<1899 → p=2 ∨ p∈fixedSet false) :
    ∃p∈S, p≤80000 ∧ ¬p∣2^(n.factorization 2)+1 := by
  classical
  by_contra! direct
  let k := S.card
  let m : ℚ := k+2+2097*((k:ℚ)+3)/4
  let H : ℚ := 4/(2097*((k:ℚ)+3))
  let U := zz10 n
  let flag : Bool := decide (7927∈U)
  obtain ⟨lower,mass⟩ := E1052ProductBudget.thin S positive thin
  have kp : (0:ℚ)≤k := by positivity
  have mp : 1 < m := by dsimp [m]; linarith
  have smallH : H<1 := by
    apply (div_lt_one (by positivity : (0:ℚ)<2097*((k:ℚ)+3))).mpr; linarith
  have minimum (p : ℕ) (mem : p∈S) : m≤(p:ℚ) := by
    have rat : 4*((k:ℚ)+2)+2097*((k:ℚ)+3)≤4*p := by exact_mod_cast lower p mem
    dsimp [m]; linarith
  have twok : (1:ℚ)≤k := by exact_mod_cast k0
  have members (p : ℕ) (mem : p∈S) : 2100≤p := by
    have val := minimum p mem
    dsimp [m] at val
    exact_mod_cast (by linarith : (2100:ℚ)≤p)
  have up (p : ℕ) (h : p∈U) : p.Prime ∧ ¬p^2∣n := by
    obtain ⟨mem,_,one⟩ := mem_filter.mp h
    have pr := Nat.prime_of_mem_primeFactors mem
    exact ⟨pr,fun d => by have := (pr.pow_dvd_iff_le_factorization nz).mp d; omega⟩
  have cover (p : ℕ) (pr : p.Prime) (pn : p∣n) : p=2 ∨ p∈U ∨ p∈S := by
    by_cases two : p=2
    · exact Or.inl two
    by_cases sq : p^2∣n
    · exact Or.inr (Or.inr ((rep p).mpr ⟨pr,two,sq⟩))
    · have ep := pr.factorization_pos_of_dvd nz pn
      rw [pr.pow_dvd_iff_le_factorization nz] at sq
      exact Or.inr (Or.inl (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,pn,nz⟩,two,by omega⟩))
  have fixed0 : fixedSet false⊆U := by
    intro p mem
    have elem : p.Prime ∧ p≠2 ∧ p<2100 := by
      simp [fixedSet] at mem; rcases mem with e|e|e|e|e|e|e|e <;> subst p <;> norm_num
    rcases cover p elem.1 (known p mem) with bad|good|rep'
    · exact (elem.2.1 bad).elim
    · exact good
    · exact (not_lt_of_ge (members p rep') elem.2.2).elim
  have fixed : fixedSet flag⊆U := by
    by_cases inc : 7927∈U
    · have eq : fixedSet flag=insert 7927 (fixedSet false) := by
        simp only [flag,decide_eq_true inc]; decide +kernel
      rw [eq]; exact insert_subset inc fixed0
    · simpa [flag,inc] using fixed0
  have base : fixedSet false⊆fixedSet flag := by
    have all : ∀ f, fixedSet false⊆fixedSet f := by decide +kernel
    exact all flag
  have large (p : ℕ) (mem : p∈U\fixedSet flag) : 1899≤p := by
    obtain ⟨inU,out⟩ := mem_sdiff.mp mem
    obtain ⟨prmem,ne,_⟩ := mem_filter.mp inU
    by_contra! short
    exact out (base ((only p (up p inU).1 (Nat.dvd_of_mem_primeFactors prmem) short).resolve_left ne))
  have no13 : ¬13∣n := by
    intro dv
    have a := only 13 (by decide) dv (by decide)
    rcases a with bad|bad
    · omega
    · exact (by decide : 13∉fixedSet false) bad
  have stat : flag=true ∨ 7927∉U := by by_cases h : 7927∈U <;> simp [flag,h]
  obtain ⟨t,bt⟩ := d16
  obtain ⟨j,v,odd,shape⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : t≠0)
  have exp : n.factorization 2=2^(j+4)*v := by rw [bt,shape,pow_add]; ring
  have priced := zz43 S k0 k1 (h:=j+4) (by omega) exp odd (fun p h => ((rep p).mp h).1) lower direct
  have zz74 := E1052PathTotal.paths_total flag U S mp minimum mass smallH (zz76 perfect)
    up fixed large stat no13 cover
  have deficit := zz92 nz perfect b48 (fixedSet flag) S fixed rep
  change L flag ≤ 1/2^48+(∑p∈S,1/(p:ℚ))^2+(∑p∈U\fixedSet flag,1/((p:ℚ)+1)) at deficit
  change (∑p∈S,1/(p:ℚ))≤H at mass
  have ap : 0≤∑p∈S,1/(p:ℚ) := sum_nonneg (fun _ _ => by positivity)
  have sq : (∑p∈S,1/(p:ℚ))^2≤H^2 := pow_le_pow_left₀ ap mass 2
  have non : (0:ℚ)≤(zz19 k:ℚ)/10 := by positivity
  have first := mul_le_mul_of_nonneg_left mass non
  have zz37 := mul_le_mul_of_nonneg_left (priced.trans (add_le_add first (le_refl ((zz9 k:ℚ)/100000000))))
    (show (0:ℚ) ≤ m/(m-1) by apply div_nonneg <;> linarith)
  have jval : k-1+1=k := by change S.card-1+1=S.card; omega
  have limit := zz52 ⟨k-1,by change S.card-1<20; omega⟩
  change zz51 (k-1+1)+6/1000000<1/5100 at limit
  rw [jval] at limit
  change 1/2^48+H^2+m/(m-1)*(4/3)*H^2/(1-H)+
    1/(19*m-1)+1/(991*m-1)+1/(1783*m-1)+
    m/(m-1)*((zz19 k:ℚ)/10*H+(zz9 k:ℚ)/100000000)+6/1000000<1/5100 at limit
  linarith only [zz85 flag,zz77 flag mp,deficit,zz74,sq,zz37,limit]

end E1052DirectObstruction


theorem anc_solved : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R3.H1 := by
  classical
  intro r
  refine ⟨0,?_⟩
  intro n hn _ S rep positive thin _ d3 d5 d7 d19 _ d16 _ d31 only d223 d991 d1783 b48 _ k1 rmem _ direct _
  have k0 : 1≤S.card := card_pos.mpr ⟨r.val,rmem⟩
  have fact : n.factorization 2=padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have raw := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have perfect : (∏p∈n.primeFactors,(p^n.factorization p+1))=2*n := by
    simpa only [Nat.add_comm 1] using raw
  have fixed : ∀ p∈E1052FixedRoots.fixedSet false,p∣n := by
    intro p mem
    simp [E1052FixedRoots.fixedSet] at mem
    rcases mem with e|e|e|e|e|e|e|e <;> subst p <;> assumption
  have small (p : ℕ) (pr : p.Prime) (pn : p∣n) (lt : p<1899) :
      p=2 ∨ p∈E1052FixedRoots.fixedSet false := by
    simpa [E1052FixedRoots.fixedSet] using only p pr pn lt
  obtain ⟨p,hp,lo,abs⟩ := E1052DirectObstruction.nondirect hn.2.ne' S perfect rep
    (fun q h => (positive q h).2) thin k0 k1
    (by simpa only [fact] using b48) (by simpa only [fact] using d16) fixed small
  rw [fact] at abs
  exact (abs (direct p hp (lt_of_le_of_lt lo (by decide : 80000<280000)))).elim

theorem no2048_of_16_odd {a u : ℕ} (ha : a = 16 * u) (hu : Odd u) : ¬ 2048 ∣ a := by
  obtain ⟨k, rfl⟩ := hu; omega

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R3_H1_R1_H1_R1.H2 := by
  obtain ⟨A, hA⟩ := anc_solved ⟨65537, by decide⟩
  refine ⟨A, ?_⟩
  intro n c0 c1 S c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 u c22 c23 c24 _ _
  exact hA n c0 c1 S c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 (c20.trans (by decide)) c24.1 (by decide) c21 (no2048_of_16_odd c22 c23)
