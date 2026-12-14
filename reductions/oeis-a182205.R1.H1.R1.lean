import OMAReductions.R_oeis_a182205_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-
For the amusical permutation (OEIS A006368), prescribe n steps by using a
base-four input word and inverting the successive affine branches. This
parametrizes starting residues modulo 4^n bijectively. The parity process
on a full residue system has the exact distribution of n fair coin flips.

The contribution to A182205 is an explicit exceptional set, an exponential
bound uniform over all late prefix lengths in any finite horizon, and a
kernel-checked verification of every prefix through 4096 for seed 40.
Eventual avoidance by this particular integer remains open.
Source: https://oeis.org/A182205 and https://oeis.org/A006368
-/

namespace OMA.R_oeis_a182205_R1_H1_R1
open OMA.S_oeis_a182205 Finset
open scoped BigOperators

private def twist (M y b : ℕ) : ℕ :=
  ((3:ZMod M)⁻¹*((y:ZMod M)-(b:ZMod M))).val

private theorem twist_small {M : ℕ} (p : 0<M) (y b : ℕ) : twist M y b<M := by
  let : NeZero M := ⟨p.ne'⟩
  exact ZMod.val_lt _

private theorem twist_character {M : ℕ} (p : 0<M) (h : Nat.Coprime 3 M) (u y b : ℕ) :
    u%M=twist M y b ↔ (3*u+b)%M=y%M := by
  let : NeZero M := ⟨p.ne'⟩
  let z : ZMod M := (3:ZMod M)⁻¹
  have inv : (3:ZMod M)*z=1 := ZMod.coe_mul_inv_eq_one 3 h
  have eq : u%M=twist M y b ↔ (u:ZMod M)=z*((y:ZMod M)-b) := by
    change u%M=(z*((y:ZMod M)-b)).val ↔ _
    rw [←ZMod.val_natCast]
    constructor
    · intro e; simpa only [ZMod.natCast_zmod_val] using congrArg (fun w : ℕ => (w:ZMod M)) e
    · exact congrArg ZMod.val
  rw [eq,←ZMod.natCast_eq_natCast_iff']
  push_cast
  constructor
  · intro hx
    rw [hx,←mul_assoc,inv,one_mul,sub_add_cancel]
  · intro hx
    calc (u:ZMod M)=z*(3*u) := by rw [←mul_assoc,mul_comm z,inv,one_mul]
         _ = _ := by rw [←hx]; ring

private def offset (d : ℕ) := if d<2 then 0 else if d=2 then 1 else 2

/-- Four inverse branches above a prescribed next residue. Two are even.
The last two use the odd input classes one and three modulo four. -/
private def lift (M d y : ℕ) :=
  let u := twist M y (offset d)
  if d=0 then 2*u else if d=1 then 2*(u+M) else if d=2 then 4*u+1 else 4*u+3

private def tag (M x : ℕ) :=
  if x%2=0 then if x/2<M then 0 else 1 else if x%4=1 then 2 else 3

private theorem translate_g (t x : ℕ) :
    g (4*t+x)=(if x%2=0 then 6*t else 3*t)+g x := by
  unfold g; split_ifs <;> omega

private theorem g_remainder (M x : ℕ) : g (x%(4*M))%M=g x%M := by
  have eq : x=4*(M*(x/(4*M)))+x%(4*M) := by rw [←Nat.mul_assoc]; exact (Nat.div_add_mod _ _).symm
  conv_rhs => rw [eq,translate_g]
  split_ifs <;> simp [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm,Nat.add_mod]

private theorem lift_data {M d y : ℕ} (p : 0<M) (h : Nat.Coprime 3 M) (dd : d<4) :
    lift M d y<4*M ∧ tag M (lift M d y)=d ∧ g (lift M d y)%M=y%M := by
  let u := twist M y (offset d)
  have small : u<M := twist_small p _ _
  have next : (3*u+offset d)%M=y%M :=
    (twist_character p h _ _ _).mp (Nat.mod_eq_of_lt small)
  have ve (t : ℕ) : g (2*t)=3*t := by unfold g; split_ifs <;> omega
  have vone (t : ℕ) : g (4*t+1)=3*t+1 := by unfold g; split_ifs <;> omega
  have vthree (t : ℕ) : g (4*t+3)=3*t+2 := by unfold g; split_ifs <;> omega
  rcases (show d=0 ∨ d=1 ∨ d=2 ∨ d=3 by omega) with rfl|rfl|rfl|rfl
  · change 2*u<4*M ∧ tag M (2*u)=0 ∧ g (2*u)%M=y%M
    refine ⟨by omega,by unfold tag; split_ifs <;> omega,?_⟩
    rw [ve]; simpa only [offset,show 0<2 by decide,if_true,Nat.add_zero] using next
  · change 2*(u+M)<4*M ∧ tag M (2*(u+M))=1 ∧ g (2*(u+M))%M=y%M
    refine ⟨by omega,by unfold tag; split_ifs <;> omega,?_⟩
    rw [ve, Nat.mul_add]
    simpa [offset,Nat.add_mod] using next
  · change 4*u+1<4*M ∧ tag M (4*u+1)=2 ∧ g (4*u+1)%M=y%M
    refine ⟨by omega,by unfold tag; split_ifs <;> omega,?_⟩
    rw [vone]; exact next
  · change 4*u+3<4*M ∧ tag M (4*u+3)=3 ∧ g (4*u+3)%M=y%M
    refine ⟨by omega,by unfold tag; split_ifs <;> omega,?_⟩
    rw [vthree]; exact next

private def pack : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, i => lift (4^n) (i%4) (pack n (i/4))

private def score : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, i => (if i%4<2 then 1 else 0) + score n (i/4)

private def visits : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, x => (if x%2=0 then 1 else 0) + visits n (g x)

private theorem visits_sum (n x : ℕ) : visits n x =
    ∑ k ∈ range n, if (g^[k] x)%2=0 then 1 else 0 := by
  induction n generalizing x with
  | zero => simp [visits]
  | succ n ih =>
    rw [visits,ih,sum_range_succ']
    simp only [Function.iterate_succ_apply,Function.iterate_zero_apply]
    exact Nat.add_comm _ _

private theorem cop (n : ℕ) : Nat.Coprime 3 (4^n) := (by decide : Nat.Coprime 3 4).pow_right n

private theorem pack_data (n i : ℕ) : pack (n+1) i < 4*(4^n) ∧
    tag (4^n) (pack (n+1) i)=i%4 ∧ g (pack (n+1) i)%(4^n)=pack n (i/4)%(4^n) :=
  lift_data (by positivity) (cop n) (Nat.mod_lt _ (by decide))

private theorem pack_lt (n i : ℕ) : pack n i<4^n := by
  cases n with
  | zero => simp [pack]
  | succ n => rw [pow_succ']; exact (pack_data n i).1

private theorem visits_mod (n x : ℕ) : visits n (x%(4^n))=visits n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',visits,visits]
    have par : (x%(4*4^n))%2=x%2 := Nat.mod_mod_of_dvd x (dvd_mul_of_dvd_left (by decide : 2∣4) _)
    rw [par,←ih (g (x%(4*4^n))),g_remainder,ih]

/-- Reading the four inverse branches converts the entire orbit parity
count into a count of digits zero or one in the ordinary base-four index. -/
theorem packed_visits (n i : ℕ) : visits n (pack n i)=score n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    obtain ⟨_,digit,next⟩ := pack_data n i
    have parity : (pack (n+1) i)%2=0 ↔ i%4<2 := by
      rw [←digit]; unfold tag; split_ifs <;> omega
    rw [visits,score,if_congr parity rfl rfl,←visits_mod n (g _),next,visits_mod,ih]

private theorem pack_inj (n : ℕ) {i j : ℕ} (hi : i<4^n) (hj : j<4^n)
    (eq : pack n i=pack n j) : i=j := by
  induction n generalizing i j with
  | zero => norm_num at hi hj; omega
  | succ n ih =>
    have di := pack_data n i
    have dj := pack_data n j
    have digit : i%4=j%4 := di.2.1.symm.trans ((congrArg (tag (4^n)) eq).trans dj.2.1)
    have rem : pack n (i/4)%(4^n)=pack n (j/4)%(4^n) :=
      di.2.2.symm.trans ((congrArg (fun z => g z%(4^n)) eq).trans dj.2.2)
    rw [Nat.mod_eq_of_lt (pack_lt _ _),Nat.mod_eq_of_lt (pack_lt _ _)] at rem
    rw [pow_succ'] at hi hj
    have tail := ih (by omega : i/4<4^n) (by omega : j/4<4^n) rem
    omega

theorem packed_bijection (n : ℕ) :
    Function.Bijective (fun i : Fin (4^n) => (⟨pack n i.val,pack_lt _ _⟩ : Fin (4^n))) := by
  have inj : Function.Injective (fun i : Fin (4^n) => (⟨pack n i.val,pack_lt _ _⟩ : Fin (4^n))) :=
    fun a b e => Fin.ext (pack_inj n a.isLt b.isLt (congrArg Fin.val e))
  exact ⟨inj,Finite.surjective_of_injective inj⟩

private def exceptional (n : ℕ) : Finset ℕ :=
  (((range (4^n)).filter fun i => 12*score n i < 5*n).image (pack n))

/-- Explicit inverse residues characterize failure for any seed. -/
theorem exceptional_iff (n x : ℕ) : x%(4^n) ∈ exceptional n ↔ 12*visits n x < 5*n := by
  constructor
  · rintro hx
    obtain ⟨i,hi,eq⟩ := mem_image.mp hx
    have h := (mem_filter.mp hi).2
    rwa [←packed_visits,eq,visits_mod] at h
  · intro low
    let r : Fin (4^n) := ⟨x%(4^n),Nat.mod_lt _ (by positivity)⟩
    obtain ⟨i,e⟩ := (packed_bijection n).2 r
    have eq : pack n i.val=x%(4^n) := congrArg Fin.val e
    apply mem_image.mpr
    refine ⟨i.val,mem_filter.mpr ⟨mem_range.mpr i.isLt,?_⟩,eq⟩
    rwa [←packed_visits,eq,visits_mod]

private theorem sum_blocks (N : ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ range (4*N),f i) =
      ∑ j ∈ range N,(f (4*j)+f (4*j+1)+f (4*j+2)+f (4*j+3)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 4*(N+1)=4*N+4 by omega,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,ih,sum_range_succ]
    omega

private theorem score_digit (n j d : ℕ) (hd : d<4) : score (n+1) (4*j+d) =
    (if d<2 then 1 else 0)+score n j := by
  rw [score,show (4*j+d)%4=d by omega,show (4*j+d)/4=j by omega]

private theorem score_le (n i : ℕ) : score n i≤n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => have := ih (i/4); rw [score]; split_ifs <;> omega

private def tally (n k : ℕ) : ℕ := ∑ i ∈ range (4^n), if score n i=k then 1 else 0

private theorem split_tally (n k : ℕ) : tally (n+1) k =
    2*(∑ i ∈ range (4^n), if score n i+1=k then 1 else 0)+2*tally n k := by
  unfold tally
  rw [pow_succ',sum_blocks,Finset.mul_sum,Finset.mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [←show 4*i+0=4*i by omega,score_digit _ _ 0 (by decide)]
  rw [score_digit _ _ 1 (by decide),score_digit _ _ 2 (by decide),score_digit _ _ 3 (by decide)]
  norm_num [Nat.add_comm]
  split_ifs <;> omega

private theorem tally_formula (n k : ℕ) : tally n k=2^n*n.choose k := by
  induction n generalizing k with
  | zero => cases k <;> simp [tally,score]
  | succ n ih =>
    rw [split_tally,ih,pow_succ]
    cases k with
    | zero => simp [Nat.mul_comm]
    | succ k =>
      simp only [Nat.add_left_inj]
      change 2*tally n k + 2*(2^n*n.choose (k+1)) = _
      rw [ih,Nat.choose_succ_succ]; ring

/-- Exactly 2^n times choose(n,k) residue classes modulo 4^n have k
even inputs during the first n steps. -/
theorem binomial_count (n k : ℕ) :
    ((range (4^n)).filter fun x => visits n x=k).card=2^n*n.choose k := by
  let W := (range (4^n)).filter fun i => score n i=k
  have image : W.image (pack n)=(range (4^n)).filter fun x => visits n x=k := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact mem_filter.mpr ⟨mem_range.mpr (pack_lt _ _),(packed_visits n i).trans (mem_filter.mp hi).2⟩
    · intro hx
      obtain ⟨bound,hit⟩ := mem_filter.mp hx
      let r : Fin (4^n) := ⟨x,mem_range.mp bound⟩
      obtain ⟨i,h⟩ := (packed_bijection n).2 r
      have e : pack n i=x := congrArg Fin.val h
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr i.isLt,(packed_visits n i).symm.trans (e.symm ▸ hit)⟩,e⟩
  have inj : Set.InjOn (pack n) (W:Set ℕ) := fun _ hi _ hj => pack_inj n
    (mem_range.mp (mem_filter.mp hi).1) (mem_range.mp (mem_filter.mp hj).1)
  rw [←image,card_image_of_injOn inj]
  have id : W.card=tally n k := by simp [W,tally,Finset.sum_boole]
  exact id.trans (tally_formula n k)

private theorem raw_card (n : ℕ) : (exceptional n).card =
    ((range (4^n)).filter fun i => 12*score n i<5*n).card := by
  apply card_image_of_injOn
  exact fun _ hi _ hj => pack_inj n (mem_range.mp (mem_filter.mp hi).1) (mem_range.mp (mem_filter.mp hj).1)

theorem exceptional_count (n : ℕ) :
    (exceptional n).card = 2^n*∑ k ∈ (range (n+1)).filter (fun k => 12*k<5*n),n.choose k := by
  let K := (range (n+1)).filter fun k => 12*k<5*n
  have sets : ((range (4^n)).filter fun i => 12*score n i<5*n) =
      ((range (4^n)).filter fun i => score n i ∈ K) := by
    ext i
    simp only [K,mem_filter,mem_range]
    have := score_le n i
    omega
  rw [raw_card,sets,←sum_card_fiberwise_eq_card_filter,Finset.mul_sum]
  apply sum_congr rfl
  intro k _
  have cnt : ((range (4^n)).filter fun i => score n i=k).card=tally n k := by simp [tally,Finset.sum_boole]
  exact cnt.trans (tally_formula _ _)

private def mass (n k : ℕ) := 2^k*3^(n-k)

private theorem mass_even (n k : ℕ) : mass (n+1) (k+1)=2*mass n k := by
  simp only [mass,Nat.add_sub_add_right,pow_succ]; ring

private theorem mass_odd {n k : ℕ} (h : k≤n) : mass (n+1) k=3*mass n k := by
  rw [mass,mass,show n+1-k=(n-k)+1 by omega,pow_succ]; ring

private theorem mass_total (n : ℕ) : (∑ i ∈ range (4^n), mass n (score n i))=10^n := by
  induction n with
  | zero => simp [score,mass]
  | succ n ih =>
    rw [pow_succ' (4:ℕ),sum_blocks,pow_succ' (10:ℕ),←ih,Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    rw [←show 4*i+0=4*i by omega,score_digit _ _ 0 (by decide)]
    rw [score_digit _ _ 1 (by decide),score_digit _ _ 2 (by decide),score_digit _ _ 3 (by decide)]
    norm_num only [show 0<2 by decide,show 1<2 by decide,show ¬2<2 by decide,show ¬3<2 by decide,
      if_pos,if_neg,zero_add,Nat.add_comm 1 (score n i)]
    rw [mass_even,mass_odd (score_le n i)]
    ring

private theorem mass_decreases {n s k : ℕ} (h : s≤k) (bound : k≤n) : mass n k ≤ mass n s := by
  let d := k-s
  have a : k=s+d := by dsimp [d]; omega
  have b : n-s=(n-k)+d := by dsimp [d]; omega
  calc mass n k = (2^s*3^(n-k))*2^d := by
         unfold mass
         conv_lhs => lhs; rw [a,pow_add]
         ring
       _ ≤ (2^s*3^(n-k))*3^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 2≤3) _)
       _ = mass n s := by rw [mass,b,pow_add]; ring

/-- An integer exponential-moment estimate for the proportion of exceptional
starting residues, valid at every horizon including zero. -/
theorem exponential_bound (n : ℕ) :
    (exceptional n).card*mass n (5*n/12) ≤ 10^n := by
  let B := (range (4^n)).filter fun i => 12*score n i<5*n
  have equiv : (exceptional n).card=B.card := raw_card n
  rw [equiv,←mass_total]
  calc B.card*mass n (5*n/12) = ∑ _i ∈ B,mass n (5*n/12) := by simp
       _ ≤ ∑ i ∈ B,mass n (score n i) := sum_le_sum fun i hi =>
         mass_decreases (by have := (mem_filter.mp hi).2; omega) (by omega)
       _ ≤ ∑ i ∈ range (4^n),mass n (score n i) := sum_le_sum_of_subset (filter_subset _ _)

/-- The normalized exceptional fraction contracts by this rational bound
at horizons 12t. The base 244140625/286654464 is strictly below one. -/
theorem twelfth_density (t : ℕ) :
    ((exceptional (12*t)).card:ℚ) / (4:ℚ)^(12*t) ≤ (244140625/286654464:ℚ)^t := by
  have h := exponential_bound (12*t)
  change (exceptional (12*t)).card*(2^(5*(12*t)/12)*3^(12*t-5*(12*t)/12)) ≤ 10^(12*t) at h
  rw [show 5*(12*t)/12=5*t by omega,show 12*t-5*t=7*t by omega,pow_mul,pow_mul,←mul_pow,pow_mul] at h
  rw [div_le_iff₀ (by positivity),div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  have q : ((exceptional (12*t)).card:ℚ)*((2:ℚ)^5*3^7)^t ≤ ((10:ℚ)^12)^t := by exact_mod_cast h
  have mult := mul_le_mul_of_nonneg_right q (by positivity : (0:ℚ) ≤ (4096:ℚ)^t)
  rw [mul_assoc,←mul_pow,←mul_pow] at mult
  rw [pow_mul,←mul_pow]
  norm_num1 at mult ⊢
  exact mult


private def rate : ℚ := 244140625/286654464

private theorem rate_positive : 0<rate := by norm_num [rate]
private theorem rate_lt_one : rate<1 := by norm_num [rate]

theorem uniform_density (n : ℕ) :
    ((exceptional n).card:ℚ)/(4:ℚ)^n ≤ rate^(n/12) := by
  let q := n/12
  let j := n%12
  have rem : j<12 := Nat.mod_lt _ (by decide)
  have dec : n=12*q+j := (Nat.div_add_mod _ _).symm
  have a : 5*n/12=5*q+5*j/12 := by omega
  have b : n-5*n/12=7*q+(j-5*j/12) := by omega
  have prod : mass n (5*n/12)=(2^5*3^7)^q*mass j (5*j/12) := by
    unfold mass
    rw [b,a,pow_add,pow_add,pow_mul,pow_mul,mul_pow]
    ring
  have tail : 10^j ≤ 4^j*mass j (5*j/12) := by
    have small : ∀ a : Fin 12, 10^a.val ≤ 4^a.val*mass a.val (5*a.val/12) := by decide
    exact small ⟨j,rem⟩
  have bound := exponential_bound n
  rw [prod,show 10^n=(10^12)^q*10^j by rw [dec,pow_add,pow_mul]] at bound
  have more := bound.trans (Nat.mul_le_mul_left ((10^12)^q) tail)
  have cap : (exceptional n).card*(2^5*3^7)^q ≤ (10^12)^q*4^j := by
    apply (mul_le_mul_iff_left₀ (by dsimp [mass]; positivity : 0 < mass j (5*j/12))).mp
    simpa only [Nat.mul_assoc] using more
  have qc : ((exceptional n).card:ℚ)*((2:ℚ)^5*3^7)^q ≤ ((10:ℚ)^12)^q*4^j := by exact_mod_cast cap
  have cmp := mul_le_mul_of_nonneg_right qc (by positivity : (0:ℚ) ≤ (4096:ℚ)^q)
  change ((exceptional n).card:ℚ)/(4:ℚ)^n ≤ (244140625/286654464:ℚ)^q
  rw [div_le_iff₀ (by positivity),div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  rw [show (4:ℚ)^n=(4^12)^q*4^j by rw [dec,pow_add,pow_mul]]
  rw [mul_assoc,←mul_pow,show ((10:ℚ)^12)^q*4^j*4096^q=
    (((10:ℚ)^12)*4096)^q*4^j by rw [mul_pow]; ring] at cmp
  rw [←mul_assoc,←mul_pow]
  norm_num1 at cmp ⊢
  exact cmp

private theorem lift_count (n H : ℕ) (h : n≤H) :
    ((range (4^H)).filter fun x => x%(4^n) ∈ exceptional n).card ≤
      4^(H-n)*(exceptional n).card := by
  let S := (range (4^H)).filter fun x => x%(4^n) ∈ exceptional n
  let f := fun x : ℕ => (x/(4^n),x%(4^n))
  have pos : 0 < 4^n := by positivity
  have inj : Function.Injective f := by
    intro x y e
    have d : x/(4^n)=y/(4^n) := congrArg Prod.fst e
    have r : x%(4^n)=y%(4^n) := congrArg Prod.snd e
    calc x = 4^n*(x/(4^n))+x%(4^n) := (Nat.div_add_mod _ _).symm
         _ = y := by rw [d,r,Nat.div_add_mod]
  have subset : S.image f ⊆ range (4^(H-n)) ×ˢ exceptional n := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨lo,ok⟩ := mem_filter.mp hx
    refine mem_product.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul pos).mpr ?_),ok⟩
    simpa only [←pow_add,Nat.sub_add_cancel h] using mem_range.mp lo
  have c := card_le_card subset
  rwa [card_product,card_range,card_image_of_injective _ inj] at c

/-- A single population modulo 4^H can be tested at many prefix lengths.
The bound is independent of how large that common population is. -/
theorem window_bound (K : Finset ℕ) (H : ℕ) (hs : ∀ n ∈ K,n≤H) :
    (((K.biUnion fun n => (range (4^H)).filter fun x => x%(4^n) ∈ exceptional n).card:ℚ)/(4:ℚ)^H)
       ≤ ∑ n ∈ K,rate^(n/12) := by
  rw [div_le_iff₀ (by positivity),sum_mul]
  let F := fun n => (range (4^H)).filter fun x => x%(4^n) ∈ exceptional n
  have upper : ((K.biUnion F).card:ℚ) ≤ ∑ n ∈ K,((F n).card:ℚ) := by exact_mod_cast card_biUnion_le (s:=K) (t:=F)
  apply upper.trans
  apply sum_le_sum
  intro n hn
  have h := hs n hn
  have c : (((range (4^H)).filter fun x => x%4^n ∈ exceptional n).card:ℚ) ≤
      (4:ℚ)^(H-n)*(exceptional n).card := by exact_mod_cast lift_count n H h
  have e := (div_le_iff₀ (by positivity : 0<(4:ℚ)^n)).mp (uniform_density n)
  apply c.trans
  have cap := mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ (4:ℚ)^(H-n))
  convert cap using 1
  rw [show (4:ℚ)^H=4^(H-n)*4^n by rw [←pow_add,Nat.sub_add_cancel h]]
  ring

private theorem geom (N : ℕ) : (1-rate)*(∑ i ∈ range N,rate^i)=1-rate^N := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ,mul_add,ih,pow_succ]; ring

private theorem block_sum (N t : ℕ) :
    (∑ i ∈ range (12*N),rate^((12*t+i)/12))=12*rate^t*(∑ k ∈ range N,rate^k) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 12*(N+1)=12*N+12 by omega,sum_range_add,ih,sum_range_succ (fun k => rate^k) N,mul_add]
    congr 1
    have last : (∑ i ∈ range 12,rate^((12*t+(12*N+i))/12)) = ∑ _i ∈ range 12,rate^(t+N) := by
      apply sum_congr rfl
      intro i hi
      rw [show (12*t+(12*N+i))/12=t+N by have := mem_range.mp hi; omega]
    rw [last]; simp [pow_add]; ring

/-- Fraction of starting residues that violate the bound at *any* prefix
from 12t to H. This uniform tail tends to zero as t increases. -/
theorem any_late_failure (t H : ℕ) :
    (((Icc (12*t) H).biUnion fun n => (range (4^H)).filter fun x =>
      x%(4^n) ∈ exceptional n).card:ℚ)/(4:ℚ)^H ≤ (12/(1-rate))*rate^t := by
  let K := Icc (12*t) H
  let J := (range (12*(H+1))).image fun i => 12*t+i
  have subset : K ⊆ J := by
    intro n hn
    obtain ⟨lo,hi⟩ := mem_Icc.mp hn
    exact mem_image.mpr ⟨n-12*t,mem_range.mpr (by omega),by omega⟩
  have w := window_bound K H (fun _ hn => (mem_Icc.mp hn).2)
  apply w.trans
  apply (sum_le_sum_of_subset_of_nonneg subset (fun _ _ _ => pow_nonneg rate_positive.le _)).trans
  unfold J
  rw [sum_image (fun _ _ _ _ he => Nat.add_left_cancel he),block_sum]
  have den : 0<1-rate := sub_pos.mpr rate_lt_one
  rw [div_mul_eq_mul_div,le_div_iff₀ den]
  have id := geom (H+1)
  have sm : (1-rate)*(∑ i ∈ range (H+1),rate^i)≤1 := by rw [id]; have := pow_nonneg rate_positive.le (H+1); linarith
  have endBound := mul_le_mul_of_nonneg_left sm (mul_nonneg (by norm_num : (0:ℚ) ≤ 12) (pow_nonneg rate_positive.le t))
  linarith only [endBound]

private def parityWord : ℕ → ℕ → List Bool
  | 0, _ => []
  | n+1,x => decide (x%2=0) :: parityWord n (g x)

private def digitWord : ℕ → ℕ → List Bool
  | 0, _ => []
  | n+1,i => decide (i%4<2) :: digitWord n (i/4)

private theorem word_mod (n x : ℕ) : parityWord n (x%(4^n))=parityWord n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',parityWord,parityWord]
    have par : (x%(4*4^n))%2=x%2 := Nat.mod_mod_of_dvd x (dvd_mul_of_dvd_left (by decide : 2∣4) _)
    rw [par,←ih (g (x%(4*4^n))),g_remainder,ih]

private theorem packed_word (n i : ℕ) : parityWord n (pack n i)=digitWord n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    obtain ⟨_,digit,next⟩ := pack_data n i
    have parity : (pack (n+1) i)%2=0 ↔ i%4<2 := by
      rw [←digit]; unfold tag; split_ifs <;> omega
    have same : decide ((pack (n+1) i)%2=0)=decide (i%4<2) := by by_cases h : i%4<2 <;> simp [parity,h]
    rw [parityWord,digitWord,same,←word_mod n (g _),next,word_mod,ih]

private theorem digit_word_count (w : List Bool) :
    (∑ i ∈ range (4^w.length), if digitWord w.length i=w then 1 else 0)=2^w.length := by
  induction w with
  | nil => simp [digitWord]
  | cons b w ih =>
    rw [List.length_cons,pow_succ' (4:ℕ),sum_blocks,pow_succ' (2:ℕ),←ih,mul_sum]
    apply sum_congr rfl
    intro i _
    have eq (d : ℕ) (hd : d<4) :
        digitWord (w.length+1) (4*i+d)=decide (d<2)::digitWord w.length i := by
      rw [digitWord,show (4*i+d)%4=d by omega,show (4*i+d)/4=i by omega]
    rw [←show 4*i+0=4*i by omega,eq 0 (by decide),eq 1 (by decide),eq 2 (by decide),eq 3 (by decide)]
    cases b <;> by_cases tail : digitWord w.length i=w <;> simp [tail]

/-- Every specified ordered pattern of n parities occurs in exactly 2^n
starting residue classes modulo 4^n. -/
theorem word_count (w : List Bool) :
    ((range (4^w.length)).filter fun x => parityWord w.length x=w).card=2^w.length := by
  let n := w.length
  let f : Fin (4^n) → Fin (4^n) := fun i => ⟨pack n i,pack_lt _ _⟩
  let e := Equiv.ofBijective f (packed_bijection n)
  have changeVar := Equiv.sum_comp e (fun x : Fin (4^n) => if parityWord n x=w then (1:ℕ) else 0)
  change (∑ i : Fin (4^n),if parityWord n (pack n i)=w then 1 else 0)=_ at changeVar
  simp only [packed_word] at changeVar
  have sums (v : ℕ → ℕ) : (∑ i : Fin (4^n),v i.val)=∑ i ∈ range (4^n),v i := Fin.sum_univ_eq_sum_range v _
  rw [sums (fun i => if digitWord n i=w then 1 else 0),sums (fun i => if parityWord n i=w then 1 else 0)] at changeVar
  have h := digit_word_count w
  change (∑ i ∈ range (4^n),if digitWord n i=w then 1 else 0)=2^n at h
  rw [changeVar] at h
  simpa [n,Finset.sum_boole] using h

private def prefixCheck : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,t,e,_ => decide (5*t≤12*e)
  | n+1,t,e,x => decide (5*t≤12*e) && prefixCheck n (t+1) (e+(if x%2=0 then 1 else 0)) (g x)

private theorem prefix_sound (n t e x : ℕ) (h : prefixCheck n t e x=true) :
    ∀ i : ℕ, i≤n → 5*(t+i)≤12*(e+visits i x) := by
  induction n generalizing t e x with
  | zero =>
    intro i hi
    have : i=0 := by omega
    simpa [this,visits,prefixCheck] using h
  | succ n ih =>
    simp only [prefixCheck,Bool.and_eq_true,decide_eq_true_eq] at h
    intro i hi
    cases i with
    | zero => simpa [visits] using h.1
    | succ j =>
      have r := ih _ _ _ h.2 j (by omega)
      rw [visits]
      omega

set_option maxRecDepth 16384 in
private theorem prefix_cert : prefixCheck 4096 0 0 40=true := by decide +kernel

/-- Every prefix through length 4096 meets the threshold at the actual seed. -/
theorem initial_prefix (n : ℕ) (hn : n≤4096) : 5*n ≤ 12*visits n 40 := by
  simpa using prefix_sound _ _ _ _ prefix_cert n hn

/-- Exact finite counting and geometric decay of the exceptional residue set. -/
def H1 : Prop := (∀ n x : ℕ, x%(4^n) ∈ exceptional n ↔ 12*visits n x<5*n) ∧
  (∀ w : List Bool, ((range (4^w.length)).filter fun x => parityWord w.length x=w).card=2^w.length) ∧
  (∀ t : ℕ, ((exceptional (12*t)).card:ℚ)/(4:ℚ)^(12*t) ≤ (244140625/286654464:ℚ)^t)

theorem H1_holds : H1 := ⟨exceptional_iff,word_count,twelfth_density⟩

/-- Residue-level avoidance by the particular seed is the remaining question. -/
def H2 : Prop := ∃ N : ℕ, ∀ n ≥ N, 40%(4^n) ∉ exceptional n

theorem main : H1 → H2 → OMA.R_oeis_a182205_R1.H1 := by
  rintro ⟨criterion,_⟩ ⟨N,h⟩
  refine ⟨N,fun n hn => ?_⟩
  change 5*n ≤ 12*(∑ i ∈ range n, if (g^[i] 40)%2=0 then (1:ℕ) else 0)
  rw [←visits_sum]
  exact Nat.le_of_not_lt (fun e => h n hn ((criterion n 40).mpr e))

theorem equivalent : H2 ↔ OMA.R_oeis_a182205_R1.H1 := by
  refine ⟨main H1_holds,?_⟩
  rintro ⟨N,h⟩
  refine ⟨N,fun n hn ex => ?_⟩
  have low := (exceptional_iff n 40).mp ex
  rw [visits_sum] at low
  exact (not_lt_of_ge (h n hn)) low

end OMA.R_oeis_a182205_R1_H1_R1
