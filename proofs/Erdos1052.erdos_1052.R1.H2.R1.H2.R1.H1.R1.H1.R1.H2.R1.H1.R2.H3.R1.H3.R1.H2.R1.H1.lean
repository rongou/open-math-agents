import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H3_R1_H3_R1_H2_R1

/-! The Q-component in the three-repeated-prime branch with 16381. -/
namespace OMA.Triple16381
open Finset
private theorem component {n r : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (pr : r.Prime) (dr : r∣n) :
    (1+r^(n.factorization r))∣2*n := by
  rw [←OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul h]
  exact dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨pr,dr,h.2.ne'⟩)

private theorem from_component {n r c : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (pr : r.Prime) (dr : r∣n) (pc : c.Prime) (c2 : c≠2) (dv : c∣r^(n.factorization r)+1) : c∣n := by
  have prod := dv.trans (Nat.add_comm .. ▸ component h pr dr)
  exact (pc.dvd_mul.mp prod).resolve_left (fun hit => c2 ((Nat.prime_dvd_prime_iff_eq pc Nat.prime_two).mp hit))

private theorem pair_supply {n r s y : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rp : r.Prime) (rn : r∣n) (sp : s.Prime) (sn : s∣n) (rs : r≠s)
    (yr : y∣r^(n.factorization r)+1) (ys : y∣s^(n.factorization s)+1) : y^2∣2*n := by
  have sub : ({r,s}:Finset ℕ)⊆n.primeFactors := by
    intro u m
    simp only [mem_insert,mem_singleton] at m
    rcases m with rfl|rfl
    · exact Nat.mem_primeFactors.mpr ⟨rp,rn,h.2.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨sp,sn,h.2.ne'⟩
  rw [←OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul h]
  apply dvd_trans _ (prod_dvd_prod_of_subset _ _ (fun x : ℕ => 1+x^(n.factorization x)) sub)
  simpa only [prod_insert (notMem_singleton.mpr rs),prod_singleton,pow_two,Nat.add_comm 1] using Nat.mul_dvd_mul yr ys

private def residue (b m : ℕ) : ℕ → ℕ
  | 0 => b%m
  | s+1 => let r:=residue b m s; (r*r)%m

private theorem residue_eq (b m s : ℕ) : b^(2^s)%m=residue b m s := by
  induction s with
  | zero => simp [residue]
  | succ s ih =>
    rw [pow_succ (2:ℕ) s,pow_mul,pow_two,Nat.mul_mod,ih]
    rfl

abbrev P : ℕ := 59649589127497217
abbrev Q : ℕ := 5704689200685129054721
abbrev F : Finset ℕ := {3,5,7,19,31,223,607,3967,8191}
abbrev rows : Finset (ℕ×ℕ×ℕ) := {(114689,14,7),(147457,36,18),(163841,40,20),
  (188417,46,23),(286721,70,35),(319489,78,39),(417793,6,3)}

structure Data (n : ℕ) (S : Finset ℕ) : Prop where
  perfect : Erdos1052.IsUnitaryPerfect n
  kernel : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n
  lower : ∀p∈S, 25000≤p
  five : 5∣n
  small : ∀p : ℕ,p.Prime → p≠2 → p∣n → n.factorization p=1 → p<50000 → p∈insert 16381 F
  qmem : Q∈S
  expo : 4096∣n.factorization Q

private theorem simple {n p : ℕ} {S : Finset ℕ} (D : Data n S) (pp : p.Prime)
    (p2 : p≠2) (pn : p∣n) (out : p∉S) : n.factorization p=1 := by
  have pos := pp.factorization_pos_of_dvd D.perfect.2.ne' pn
  have no : ¬2≤n.factorization p := fun le => out ((D.kernel p).mpr
    ⟨pp,p2,(pp.pow_dvd_iff_le_factorization D.perfect.2.ne').mpr le⟩)
  omega

private theorem red_member {n p : ℕ} {S : Finset ℕ} (D : Data n S) (pp : p.Prime)
    (p2 : p≠2) (p5 : p≠5) (div : p∣n) (red : p%3=2) : p∈S := by
  by_contra outside
  have fiveOut : 5∉S := fun hm => (by decide : ¬25000≤5) (D.lower 5 hm)
  have fiveOne := simple D (by decide : Nat.Prime 5) (by decide) D.five fiveOut
  have one := simple D pp p2 div outside
  have k : 3∣p^(n.factorization p)+1 := by rw [one,pow_one]; omega
  have l : 3∣5^(n.factorization 5)+1 := by rw [fiveOne];decide
  have sq := pair_supply D.perfect pp div (by decide) D.five p5 k l
  have nd := (show Nat.Coprime (3^2) 2 from by decide).dvd_of_dvd_mul_left sq
  have inc := (D.kernel 3).mpr ⟨by decide,by decide,nd⟩
  exact (by decide : ¬25000≤3) (D.lower 3 inc)

private theorem qsource {n p : ℕ} {S : Finset ℕ} (D : Data n S) (pp : p.Prime)
    (p2 : p≠2) (hit : p∣Q^(n.factorization Q)+1) : p∣n := by
  have ⟨qp,_,sq⟩ := (D.kernel Q).mp D.qmem
  exact from_component D.perfect qp ((dvd_pow_self Q (by decide : 2≠0)).trans sq) pp p2 hit

private theorem no_small {n p : ℕ} {S : Finset ℕ} (D : Data n S) (pp : p.Prime)
    (p2 : p≠2) (bound : p<25000) (absent : p∉insert 16381 F) : ¬p∣n := by
  intro pn
  have out : p∉S := fun hm => (Nat.not_le_of_gt bound) (D.lower p hm)
  exact absent (D.small p pp p2 pn (simple D pp p2 pn out) (by omega))

private theorem in_by_child {n p c : ℕ} {S : Finset ℕ} (D : Data n S) (pp : p.Prime)
    (p2 : p≠2) (pn : p∣n) (cp : c.Prime) (c2 : c≠2) (d : c∣p+1) (off : ¬c∣n) : p∈S := by
  by_contra outside
  exact off (from_component D.perfect pp pn cp c2 (by rwa [simple D pp p2 pn outside,pow_one]))

private theorem mod_at (b m s r : ℕ) :
    (b^(2^s*r)+1)%m=((residue b m s)^r+1)%m := by
  have eq : b^(2^s)≡residue b m s [MOD m] := by
    change b^(2^s)%m=(residue b m s)%m
    rw [←residue_eq,Nat.mod_mod]
  simpa only [Nat.ModEq,pow_mul] using (eq.pow r).add_right 1

private theorem source_at {e r : ℕ} (exp : 4096∣e) (phase : (e/4096)%(2*r)=r) :
    Q^(4096*r)+1∣Q^e+1 := by
  let x:=e/4096
  let k:=x/(2*r)
  have rep : r+2*r*k=x := by simpa only [k,x,phase] using Nat.mod_add_div x (2*r)
  have exactE : (4096*r)*(2*k+1)=e := calc
    (4096*r)*(2*k+1)=4096*(r+2*r*k) := by ring
    _ = 4096*x := by rw [rep]
    _ = e := Nat.mul_div_cancel' exp
  have od : Odd (2*k+1) := ⟨k,rfl⟩
  have dv := od.nat_add_dvd_pow_add_pow (Q^(4096*r)) 1
  rwa [one_pow,←pow_mul,exactE] at dv

private theorem positive_row {n r z : ℕ} {S : Finset ℕ} (D : Data n S)
    (phase : (n.factorization Q/4096)%(2*r)=r)
    (cert : ((residue Q z 12)^r+1)%z=0) : z∣Q^(n.factorization Q)+1 := by
  apply dvd_trans _ (source_at D.expo phase)
  exact Nat.dvd_of_mod_eq_zero ((mod_at Q z 12 r).trans cert)

private theorem red_split {n z r : ℕ} {S : Finset ℕ} (D : Data n S)
    (phase : (n.factorization Q/4096)%(2*r)=r)
    (only : ∀p∈S,p∣Q^(n.factorization Q)+1 → p=z)
    (c6 : ((residue Q (6*z) 12)^r+1)%(6*z)=4*z)
    (csq : ((residue Q (z^2) 12)^r+1)%(z^2)≠0) : False := by
  let A:=Q^(4096*r)+1
  let v:=A/(6*z)
  let B:=2+3*v
  have dA : A∣Q^(n.factorization Q)+1 := source_at D.expo phase
  have rem : A%(6*z)=4*z := (mod_at Q (6*z) 12 r).trans c6
  have rep : A=2*z*B := by
    have x := Nat.mod_add_div A (6*z)
    rw [rem] at x
    change 4*z+(6*z)*v=A at x
    rw [←x]
    dsimp only [B]
    ring
  obtain ⟨p,pp,pB,red⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 B
    (by dsimp only [B]; omega)
  have pA : p∣A := rep ▸ dvd_mul_of_dvd_right pB _
  have p2 : p≠2 := by
    rintro rfl
    obtain ⟨k,hk⟩ := pB
    have four : 4∣A := ⟨z*k,by rw [rep,hk];ring⟩
    have m : A%4=2 := by
      change (Q^(4096*r)+1)%4=2
      rw [Nat.add_mod,Nat.pow_mod]
      norm_num [Q]
    omega
  have p5 : p≠5 := by
    rintro rfl
    have rem5 := Nat.mod_eq_zero_of_dvd pA
    change (Q^(4096*r)+1)%5=0 at rem5
    rw [Nat.add_mod,Nat.pow_mod] at rem5
    norm_num [Q] at rem5
  have pf := pA.trans dA
  have incl := red_member D pp p2 p5 (qsource D pp p2 pf) red
  have eq := only p incl pf
  subst p
  obtain ⟨k,hk⟩ := pB
  have square : z^2∣A := ⟨2*k,by rw [rep,hk];ring⟩
  exact csq ((mod_at Q (z^2) 12 r).symm.trans (Nat.mod_eq_zero_of_dvd square))
namespace SeventeenPratt
def modPow (m a : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % m
  | fuel+1, e =>
    if e=0 then 1 % m else
      let r := modPow m a fuel (e/2)
      (r*r*(a^(e%2))) % m
theorem modPow_lt (m a fuel e : Nat) (hm : 0 < m) :
    modPow m a fuel e < m := by
  cases fuel with
  | zero => exact Nat.mod_lt _ hm
  | succ fuel =>
    simp only [modPow]
    split <;> exact Nat.mod_lt _ hm
theorem modPow_modEq (m a fuel e : Nat) (he : e < 2^fuel) :
    modPow m a fuel e ≡ a^e [MOD m] := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e=0 := by simpa using he
    simp [he0,modPow,Nat.ModEq]
  | succ fuel ih =>
    by_cases he0 : e=0
    · simp [he0,modPow,Nat.ModEq]
    · have hh : e/2 < 2^fuel := by rw [pow_succ] at he; omega
      let r := modPow m a fuel (e/2)
      have hr : r ≡ a^(e/2) [MOD m] := ih (e/2) hh
      simp only [modPow,if_neg he0]
      change (r*r*a^(e%2))%m ≡ a^e [MOD m]
      calc
        (r*r*a^(e%2))%m ≡ r*r*a^(e%2) [MOD m] := by simp [Nat.ModEq]
        _ ≡ a^(e/2)*a^(e/2)*a^(e%2) [MOD m] :=
          (hr.mul hr).mul (Nat.ModEq.refl _)
        _ ≡ a^e [MOD m] := by
          rw [← pow_add,← pow_add]
          have heq : e/2+e/2+e%2=e := by omega
          rw [heq]
theorem modPow_correct (m a fuel e : Nat) (hm : 0 < m) (he : e < 2^fuel) :
    modPow m a fuel e = a^e % m := by
  have h := modPow_modEq m a fuel e he
  change modPow m a fuel e % m = a^e % m at h
  rwa [Nat.mod_eq_of_lt (modPow_lt m a fuel e hm)] at h






theorem certify (n g bits : ℕ) (fs : List ℕ) (hn : 1<n)
    (power : n-1 < 2^bits) (decomp : fs.prod = n-1)
    (primes : ∀ p ∈ fs, Nat.Prime p)
    (check : modPow n g bits (n-1) = 1 ∧
      fs.all (fun p => !(modPow n g bits ((n-1)/p) == 1)) = true) : n.Prime := by
  have translate (e : ℕ) (he : e < 2^bits) :
      (g : ZMod n)^e = 1 ↔ modPow n g bits e = 1 := by
    rw [modPow_correct _ _ _ _ (by omega) he]
    simpa only [Nat.cast_pow, Nat.cast_one, Nat.mod_eq_of_lt hn] using
      (ZMod.natCast_eq_natCast_iff' (g^e) 1 n)
  apply lucas_primality n (g : ZMod n) ((translate (n-1) power).mpr check.1)
  intro p hp hd
  rw [←decomp] at hd
  obtain ⟨q,hq,d⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  have eq := (Nat.prime_dvd_prime_iff_eq hp (primes q hq)).mp d
  subst q
  have test := List.all_eq_true.mp check.2 p hq
  have notone : modPow n g bits ((n-1)/p) ≠ 1 := by simpa using test
  exact fun h => notone ((translate _ (lt_of_le_of_lt (Nat.div_le_self _ _) power)).mp h)



end SeventeenPratt



private theorem prime2 : Nat.Prime 2 := by norm_num

private theorem prime3 : Nat.Prime 3 := by norm_num

private theorem prime5 : Nat.Prime 5 := by norm_num

private theorem prime7 : Nat.Prime 7 := by norm_num

private theorem prime13 : Nat.Prime 13 := by norm_num

private theorem prime17 : Nat.Prime 17 := by norm_num

private theorem prime23 : Nat.Prime 23 := by norm_num

private theorem prime114689 : Nat.Prime 114689 := by norm_num

private theorem prime147457 : Nat.Prime 147457 := by norm_num

private theorem prime163841 : Nat.Prime 163841 := by norm_num

private theorem prime188417 : Nat.Prime 188417 := by norm_num

private theorem prime319489 : Nat.Prime 319489 := by norm_num

private theorem prime417793 : Nat.Prime 417793 := by norm_num

private theorem q_mod3 (e : ℕ) : (Q^e+1)%3=2 := by rw [Nat.add_mod,Nat.pow_mod];norm_num [Q]
private theorem q_mod5 (e : ℕ) : (Q^e+1)%5=2 := by rw [Nat.add_mod,Nat.pow_mod];norm_num [Q]

private theorem ban_red {n z c r : ℕ} {S : Finset ℕ} (D : Data n S)
    (only : ∀p∈S,p∣Q^(n.factorization Q)+1 → p=z)
    (pc : c.Prime) (n2 : c≠2) (n5 : c≠5) (cl : c%3=2)
    (w : ((residue Q c 12)^r+1)%c=0)
    (m : ((residue Q (6*c) 12)^r+1)%(6*c)=4*c)
    (sq : ((residue Q (c^2) 12)^r+1)%(c^2)≠0) :
    n.factorization Q/4096%(2*r)≠r := by
  intro phase
  have hit := positive_row D phase w
  have mem := red_member D pc n2 n5 (qsource D pc n2 hit) cl
  have eq := only c mem hit
  subst z
  exact red_split D phase only m sq

private theorem forced {n c r d : ℕ} {S : Finset ℕ} (D : Data n S)
    (phase : n.factorization Q/4096%(2*r)=r)
    (cp : c.Prime) (c2 : c≠2) (cert : ((residue Q c 12)^r+1)%c=0)
    (dp : d.Prime) (d2 : d≠2) (dl : d<25000) (no : d∉insert 16381 F) (dc : d∣c+1) :
    c∈S ∧ c∣Q^(n.factorization Q)+1 := by
  have hit := positive_row D phase cert
  exact ⟨in_by_child D cp c2 (qsource D cp c2 hit) dp d2 dc (no_small D dp d2 dl no),hit⟩

private theorem first {n : ℕ} {S : Finset ℕ} (D : Data n S)
    (phase : n.factorization Q/4096%36=18) : 147457∈S ∧ 147457∣Q^(n.factorization Q)+1 :=
  forced (c:=147457) (d:=17) (r:=18) D phase prime147457 (by decide)
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem second {n : ℕ} {S : Finset ℕ} (D : Data n S)
    (phase : n.factorization Q/4096%6=3) : 417793∈S ∧ 417793∣Q^(n.factorization Q)+1 :=
  forced (c:=417793) (d:=13) (r:=3) D phase prime417793 (by decide)
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem seventh {n : ℕ} {S : Finset ℕ} (D : Data n S)
    (phase : n.factorization Q/4096%78=39) : 319489∈S ∧ 319489∣Q^(n.factorization Q)+1 :=
  forced (c:=319489) (d:=43) (r:=39) D phase prime319489 (by decide)
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The full Q-component can meet the repeated support at precisely two prime
and exponent pairs. Every odd divisor which is prime is one modulo three. -/
theorem q_restrictions {n z : ℕ} {S : Finset ℕ} (D : Data n S)
    (sup : ∀r∈S,r∣Q^(n.factorization Q)+1 → r=z ∧
      ∃t∈rows,t.1=z ∧ n.factorization Q/4096%t.2.1=t.2.2) :
    let x:=n.factorization Q/4096
    let A:=Q^(n.factorization Q)+1
    (x%14≠7 ∧ x%40≠20 ∧ x%46≠23 ∧ x%78≠39) ∧
    ((x%36=18 → z=147457) ∧ (x%6=3 → z=417793)) ∧
    (∀p∈S,p∣A ↔ (p=147457 ∧ x%36=18) ∨ (p=417793 ∧ x%6=3)) ∧
    (∀p,p.Prime → p≠2 → p∣A → p%3=1) := by
  let x:=n.factorization Q/4096
  let A:=Q^(n.factorization Q)+1
  have only (p : ℕ) (inS : p∈S) (hit : p∣A) := (sup p inS hit).1
  have b14 : x%14≠7 := ban_red (c:=114689) (r:=7) D only prime114689 (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have b40 : x%40≠20 := ban_red (c:=163841) (r:=20) D only prime163841 (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have b46 : x%46≠23 := ban_red (c:=188417) (r:=23) D only prime188417 (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have b78 : x%78≠39 := by
    intro w
    obtain ⟨s,sd⟩ := seventh D w
    obtain ⟨t,td⟩ := second D (by change x%6=3;omega)
    exact (by decide : (319489:ℕ)≠417793) ((only 319489 s sd).trans (only 417793 t td).symm)
  have b70 : x%70≠35 := by omega
  have cut (p : ℕ) (inS : p∈S) : p∣A ↔ (p=147457 ∧ x%36=18) ∨ (p=417793 ∧ x%6=3) := by
    constructor
    · intro hit
      obtain ⟨rfl,t,ht,eq,cl⟩ := sup p inS hit
      simp only [rows,mem_insert,mem_singleton] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact (b14 cl).elim
      · exact Or.inl ⟨eq.symm,cl⟩
      · exact (b40 cl).elim
      · exact (b46 cl).elim
      · exact (b70 cl).elim
      · exact (b78 cl).elim
      · exact Or.inr ⟨eq.symm,cl⟩
    · rintro (⟨rfl,h⟩|⟨rfl,h⟩)
      · exact (first D h).2
      · exact (second D h).2
  refine ⟨⟨b14,b40,b46,b78⟩,⟨fun h => (only _ (first D h).1 (first D h).2).symm,
    fun h => (only _ (second D h).1 (second D h).2).symm⟩,cut,?_⟩
  intro p pp p2 hit
  have m3 : A%3=2 := q_mod3 _
  have m5 : A%5=2 := q_mod5 _
  have fiveOff : ¬5∣A := fun dv => (by decide : (2:ℕ)≠0) (m5.symm.trans (Nat.mod_eq_zero_of_dvd dv))
  have no3 : p%3≠0 := by
    intro eq
    have ep := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp (Nat.dvd_of_mod_eq_zero eq)
    have no := Nat.mod_eq_zero_of_dvd (show 3∣A from ep.symm ▸ hit)
    omega
  have no2 : p%3≠2 := by
    intro red
    have p5 : p≠5 := fun ep => fiveOff (ep ▸ hit)
    have inS := red_member D pp p2 p5 (qsource D pp p2 hit) red
    obtain ⟨rfl,_⟩|⟨rfl,_⟩ := (cut p inS).mp hit
    · exact (by decide : 147457%3≠2) red
    · exact (by decide : 417793%3≠2) red
  omega

private theorem binary_clash {z a v : ℕ} (zp : z.Prime) (z2 : z≠2)
    (ha : a%256=128) (evenV : Even v) (d : z∣2^(128*v)+1) : ¬z∣2^a+1 := by
  let : Fact z.Prime := ⟨zp⟩
  let u:=a/256
  have au : a=128*(2*u+1) := by dsimp [u];omega
  have neg {j : ℕ} (hit : z∣2^j+1) : (2:ZMod z)^j = -1 := by
    have w := (ZMod.natCast_eq_zero_iff _ _).mpr hit
    push_cast at w
    exact eq_neg_of_add_eq_zero_left w
  intro da
  have eq : ((2:ZMod z)^(128*v))^(2*u+1)=((2:ZMod z)^(128*(2*u+1)))^v := by
    rw [←pow_mul,←pow_mul]
    congr 1
    ring
  have ou : Odd (2*u+1) := ⟨u,rfl⟩
  rw [neg d,←au,neg da,ou.neg_one_pow,evenV.neg_one_pow] at eq
  have nd : ¬z∣2 := fun hit => z2 ((Nat.prime_dvd_prime_iff_eq zp Nat.prime_two).mp hit)
  apply nd ((ZMod.natCast_eq_zero_iff 2 z).mp ?_)
  push_cast
  linear_combination -eq

private theorem binary_cert {z v k r : ℕ} (e : 128*v=2^k*r)
    (w : ((residue 2 z k)^r+1)%z=0) : z∣2^(128*v)+1 := by
  rw [e]
  exact Nat.dvd_of_mod_eq_zero ((mod_at 2 z k r).trans w)

/-- No odd prime, including a repeated prime, can occur in both the binary
component and the full component of the larger Fermat factor Q. -/
theorem binary_coprime {n z : ℕ} {S : Finset ℕ} (D : Data n S)
    (ha : padicValNat 2 n%256=128)
    (sup : ∀r∈S,r∣Q^(n.factorization Q)+1 → r=z ∧
      ∃t∈rows,t.1=z ∧ n.factorization Q/4096%t.2.1=t.2.2) :
    Nat.Coprime (2^(padicValNat 2 n)+1) (Q^(n.factorization Q)+1) := by
  apply Nat.coprime_of_dvd
  intro p pp f q
  have p2 : p≠2 := by
    rintro rfl
    have even := dvd_pow_self 2 (show padicValNat 2 n≠0 by omega)
    omega
  have n2 : 2∣n := by
    by_contra no
    have zero:=padicValNat.eq_zero_of_not_dvd no
    omega
  have ea : n.factorization 2=padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have ⟨qp,_,sq⟩ := (D.kernel Q).mp D.qmem
  have qn := (dvd_pow_self Q (by decide : 2≠0)).trans sq
  have first : p∣2^(n.factorization 2)+1 := (congrArg (fun a : ℕ => p∣2^a+1) ea).mpr f
  have two := pair_supply (y:=p) D.perfect Nat.prime_two n2 qp qn (by decide : (2:ℕ)≠Q) first q
  have cop : Nat.Coprime (p^2) 2 := ((Nat.coprime_primes pp Nat.prime_two).mpr p2).pow_left 2
  have inc := (D.kernel p).mpr ⟨pp,p2,cop.dvd_of_dvd_mul_left two⟩
  obtain ⟨_,_,cut,_⟩ := q_restrictions D sup
  obtain ⟨rfl,_⟩|⟨rfl,_⟩ := (cut p inc).mp q
  · exact binary_clash (v:=72) pp (by decide) ha (by decide)
      (binary_cert (k:=10) (r:=9) (by decide) (by decide +kernel)) f
  · exact binary_clash (v:=272) pp (by decide) ha (by decide)
      (binary_cert (k:=11) (r:=17) (by decide) (by decide +kernel)) f

end OMA.Triple16381

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H3_R1_H3_R1_H2_R1.H1 := by
  dsimp only [OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H3_R1_H3_R1_H2_R1.H1]
  intro n z S hn ker lo five loc qm dq ha cover
  let D : OMA.Triple16381.Data n S := ⟨hn,ker,lo,five,loc,qm,dq⟩
  obtain ⟨b,c,m,p⟩ := OMA.Triple16381.q_restrictions D cover
  exact ⟨b,c,m,p,OMA.Triple16381.binary_coprime D ha cover⟩
