import OMAStatements.S_oeis_a113191

-- Credit: @ordinarybob

namespace OMA.R_oeis_a113191_R2

open OMA.S_oeis_a113191

private theorem fib_shift (start t : ℕ) :
    (Nat.fib (start+(t+1)),Nat.fib (start+(t+1)+1)) =
    (Nat.fib start*Nat.fib t+Nat.fib (start+1)*Nat.fib (t+1),
     Nat.fib start*Nat.fib (t+1)+Nat.fib (start+1)*(Nat.fib t+Nat.fib (t+1))) := by
  apply Prod.ext
  · exact (show Nat.fib (start+(t+1)) = _ by rw [← Nat.add_assoc,Nat.fib_add])
  · exact (show Nat.fib (start+(t+1)+1) = _ by rw [Nat.fib_add start (t+1),Nat.fib_add_two (n:=t)])

private theorem quintuple (t : ℕ) :
    let back := Nat.fib t; let front := Nat.fib (t+1)
    Nat.fib (5*(t+1)) = 5*front*(back^4+2*front*back^3+4*front^2*back^2+3*front^3*back+front^4) := by
  let back := Nat.fib t
  let front := Nat.fib (t+1)
  let jump := fun z : ℕ × ℕ => (z.1*back+z.2*front,z.1*front+z.2*(back+front))
  let pair := fun j : ℕ => (Nat.fib (j*(t+1)),Nat.fib (j*(t+1)+1))
  have step (j : ℕ) : pair (j+1) = jump (pair j) := by
    dsimp only [pair,jump,back,front]; rw [Nat.succ_mul]; exact fib_shift _ _
  have base : pair 0 = (0,1) := by simp [pair]
  have fifth : pair 5 = jump (jump (jump (jump (jump (0,1))))) := by
    rw [step 4,step 3,step 2,step 1,step 0,base]
  have number := congrArg Prod.fst fifth
  dsimp only [pair,jump,back,front] at number
  rw [number]; ring

private theorem linear_unit (t : ℕ) : ¬ 5 ∣ Nat.fib t+3*Nat.fib (t+1) := by
  induction t with
  | zero => decide
  | succ t ih =>
    intro h
    rw [Nat.fib_add_two (n:=t)] at h
    have eq : 3*(Nat.fib t+3*Nat.fib (t+1)) =
        (Nat.fib (t+1)+3*(Nat.fib t+Nat.fib (t+1)))+5*Nat.fib (t+1) := by ring
    have hd : 5 ∣ 3*(Nat.fib t+3*Nat.fib (t+1)) := by rw [eq]; exact dvd_add h (dvd_mul_right _ _)
    exact ih (((by decide : Nat.Prime 5).dvd_mul.mp hd).resolve_left (by decide))

theorem quintuple_unit {k : ℕ} (positive : 0 < k) :
    ∃ unit : ℕ, (¬ 5 ∣ unit) ∧ Nat.fib (5*k) = 5*Nat.fib k*unit := by
  cases k with
  | zero => omega
  | succ t =>
    let b := Nat.fib t
    let f := Nat.fib (t+1)
    let unit := b^4+2*f*b^3+4*f^2*b^2+3*f^3*b+f^4
    refine ⟨unit,?_,quintuple t⟩
    intro divides
    have eq : (b+3*f)^4 = unit+5*(2*f*b^3+10*f^2*b^2+21*f^3*b+16*f^4) := by dsimp only [unit]; ring
    have hd : 5 ∣ (b+3*f)^4 := by rw [eq]; exact dvd_add divides (dvd_mul_right _ _)
    exact linear_unit t ((by decide : Nat.Prime 5).dvd_of_dvd_pow hd)

theorem fib_order_five (n : ℕ) (positive : 0 < n) : (Nat.fib n).factorization 5 = n.factorization 5 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases divides : 5 ∣ n
    · obtain ⟨k,rfl⟩ := divides
      have pos : 0 < k := by omega
      have fp : Nat.fib k ≠ 0 := (Nat.fib_pos.mpr pos).ne'
      obtain ⟨unit,hu,eq⟩ := quintuple_unit pos
      have unitNZ : unit ≠ 0 := fun zero => hu (by simp [zero])
      rw [eq]
      simp only [Nat.factorization_mul (Nat.mul_ne_zero (by decide : 5≠0) fp) unitNZ,
        Nat.factorization_mul (by decide : 5≠0) fp,Nat.factorization_mul (by decide : 5≠0) pos.ne',
        Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hu,Nat.add_zero,ih k (by omega) pos]
    · have cop := ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr divides).symm
      have f5 : Nat.fib 5 = 5 := by decide
      have gcdOne : Nat.gcd (Nat.fib n) 5 = 1 := by rw [←f5,←Nat.fib_gcd,cop.gcd_eq_one]; decide
      have hd : ¬ 5 ∣ Nat.fib n := fun h => by have contradiction := Nat.gcd_eq_right h; omega
      rw [Nat.factorization_eq_zero_of_not_dvd hd,Nat.factorization_eq_zero_of_not_dvd divides]

private theorem fib_bridge (n : ℕ) : lucas (n+2)+lucas n = 5*Nat.fib (n+1) := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n first second =>
    change lucas (n+4)+lucas (n+2) = 5*Nat.fib (n+3)
    change lucas (n+3)+lucas (n+1) = 5*Nat.fib (n+2) at second
    have high : lucas (n+4) = lucas (n+2)+lucas (n+3) := rfl
    have low : lucas (n+2) = lucas n+lucas (n+1) := rfl
    have fib : Nat.fib (n+3) = Nat.fib (n+1)+Nat.fib (n+2) := Nat.fib_add_two
    omega

private theorem products (u v : ℕ) (le : v ≤ u) :
    ((lucas (u+v) : ℤ)+(-1:ℤ)^v*(lucas (u-v):ℤ) = (lucas u:ℤ)*lucas v) ∧
    ((lucas (u+v) : ℤ)-(-1:ℤ)^v*(lucas (u-v):ℤ) = 5*(Nat.fib u:ℤ)*Nat.fib v) := by
  induction v using Nat.twoStepInduction with
  | zero => simp [lucas]; ring
  | one =>
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : u ≠ 0)
    have recurrence : (lucas (t+2):ℤ) = lucas t+(lucas (t+1):ℤ) := by
      exact_mod_cast (show lucas (t+2) = lucas t+lucas (t+1) from rfl)
    have bridge : (lucas (t+2):ℤ)+lucas t = 5*(Nat.fib (t+1):ℤ) := by exact_mod_cast fib_bridge t
    simp only [pow_one,Nat.succ_sub_one,show lucas 1=1 from rfl,Nat.fib_one,Nat.cast_one,mul_one,
      neg_one_mul,sub_neg_eq_add]
    exact ⟨by linarith only [recurrence],bridge⟩
  | more v first second =>
    obtain ⟨a0,b0⟩ := first (by omega)
    obtain ⟨a1,b1⟩ := second (by omega)
    have low : (lucas (u-v):ℤ) = lucas (u-(v+2))+(lucas (u-(v+1)):ℤ) := by
      exact_mod_cast (show lucas (u-v) = lucas (u-(v+2))+lucas (u-(v+1)) from by
        rw [show u-v = (u-(v+2))+2 by omega,show u-(v+1) = (u-(v+2))+1 by omega]; rfl)
    have high : (lucas (u+(v+2)):ℤ) = lucas (u+v)+(lucas (u+(v+1)):ℤ) := by
      exact_mod_cast (show lucas (u+(v+2)) = lucas (u+v)+lucas (u+(v+1)) from rfl)
    have lc : (lucas (v+2):ℤ) = lucas v+(lucas (v+1):ℤ) := by
      exact_mod_cast (show lucas (v+2) = lucas v+lucas (v+1) from rfl)
    have fc : (Nat.fib (v+2):ℤ) = Nat.fib v+(Nat.fib (v+1):ℤ) := by exact_mod_cast Nat.fib_add_two
    rw [low] at a0 b0
    rw [pow_succ] at a1 b1
    constructor
    · rw [high,lc,pow_succ,pow_succ]; linear_combination a0+a1
    · rw [high,fc,pow_succ,pow_succ]; linear_combination b0+b1

theorem even_difference (u k : ℕ) (le : 2*k ≤ u) :
    lucas (u+2*k)-lucas (u-2*k) = 5*Nat.fib u*Nat.fib (2*k) := by
  have eq := (products u (2*k) le).2
  rw [pow_mul] at eq; norm_num at eq
  have natural : lucas (u+2*k) = 5*Nat.fib u*Nat.fib (2*k)+lucas (u-2*k) := by
    exact_mod_cast (show (lucas (u+2*k):ℤ) = 5*(Nat.fib u:ℤ)*Nat.fib (2*k)+lucas (u-2*k)
      from by linarith only [eq])
  omega

theorem odd_difference (u k : ℕ) (le : 2*k+1 ≤ u) :
    lucas (u+(2*k+1))-lucas (u-(2*k+1)) = lucas u*lucas (2*k+1) := by
  have eq := (products u (2*k+1) le).1
  rw [pow_succ,pow_mul] at eq; norm_num at eq
  have natural : lucas (u+(2*k+1)) = lucas u*lucas (2*k+1)+lucas (u-(2*k+1)) := by
    exact_mod_cast (show (lucas (u+(2*k+1)):ℤ) = (lucas u:ℤ)*lucas (2*k+1)+lucas (u-(2*k+1))
      from by linarith only [eq])
  omega

theorem even_order (u k : ℕ) (pos : 0 < k) (le : 2*k ≤ u) :
    (lucas (u+2*k)-lucas (u-2*k)).factorization 5 = 1+u.factorization 5+(2*k).factorization 5 := by
  have hu : 0 < u := by omega
  have hv : 0 < 2*k := by omega
  have fu := (Nat.fib_pos.mpr hu).ne'
  have fv := (Nat.fib_pos.mpr hv).ne'
  rw [even_difference u k le,Nat.factorization_mul (Nat.mul_ne_zero (by decide : 5≠0) fu) fv,
    Nat.factorization_mul (by decide : 5≠0) fu]
  simp only [Finsupp.add_apply,(by decide : Nat.Prime 5).factorization_self,fib_order_five u hu,
    fib_order_five (2*k) hv]

private theorem modular_pair (q n : ℕ) :
    (lucas n%q,lucas (n+1)%q) = Nat.rec (motive:=fun _ => ℕ × ℕ) (2%q,1%q)
      (fun _ z => (z.2,(z.1+z.2)%q)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only; rw [←ih]
    apply Prod.ext
    · rfl
    · exact Nat.add_mod (lucas n) (lucas (n+1)) q

private theorem reduce_period (q t : ℕ) (pos : 0 < t)
    (cycle : Nat.rec (motive:=fun _ => ℕ × ℕ) (2%q,1%q)
      (fun _ z => (z.2,(z.1+z.2)%q)) t = (2%q,1%q)) (n : ℕ) :
    lucas n%q = lucas (n%t)%q := by
  have base := (modular_pair q t).trans cycle
  have shift (s : ℕ) : lucas (s+t)%q = lucas s%q := by
    induction s using Nat.twoStepInduction with
    | zero => simpa only [Nat.zero_add,show lucas 0=2 from rfl] using congrArg Prod.fst base
    | one => simpa only [Nat.add_comm 1 t,show lucas 1=1 from rfl] using congrArg Prod.snd base
    | more s first second =>
      rw [show s+2+t=(s+t)+2 by omega]
      change (lucas (s+t)+lucas (s+t+1))%q = (lucas s+lucas (s+1))%q
      rw [Nat.add_mod,Nat.add_mod (lucas s) (lucas (s+1)),first,show s+t+1=(s+1)+t by omega,second]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n<t
    · rw [Nat.mod_eq_of_lt small]
    · obtain ⟨k,rfl⟩ : ∃ k, n=k+t := ⟨n-t,by omega⟩
      rw [shift,ih k (by omega),Nat.add_mod_right]

theorem lucas_mod_eight (n : ℕ) : lucas n%8 = lucas (n%12)%8 := reduce_period 8 12 (by decide) (by decide) n

theorem lucas_mod_twentyseven (n : ℕ) : lucas n%27 = lucas (n%72)%27 := reduce_period 27 72 (by decide) (by decide) n

private theorem lucas_positive (n : ℕ) : 0 < lucas n := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n first second => change 0 < lucas n+lucas (n+1); omega

theorem lucas_two_order (n : ℕ) : (lucas n).factorization 2 =
    if n%6=0 then 1 else if n%6=3 then 2 else 0 := by
  have classes : ∀ j : Fin 12,
      (j.val%6=0 → lucas j.val%8=2) ∧ (j.val%6=3 → lucas j.val%8=4) ∧
      (j.val%6≠0 → j.val%6≠3 → (lucas j.val%8)%2=1) := by decide
  obtain ⟨first,second,third⟩ := classes ⟨n%12,Nat.mod_lt _ (by decide)⟩
  dsimp only at first second third
  have rem : n%12%6=n%6 := by omega
  rw [rem,←lucas_mod_eight] at first second third
  have check (e : ℕ) : 2^e ∣ lucas n ↔ e ≤ (lucas n).factorization 2 :=
    Nat.prime_two.pow_dvd_iff_le_factorization (lucas_positive n).ne'
  have c1 := check 1; have c2 := check 2; have c3 := check 3
  norm_num at c1 c2 c3
  split_ifs <;> omega

private theorem order_divides {x a p : ℕ} (eq : x=a^p) (q : ℕ) : p ∣ x.factorization q := by
  refine ⟨a.factorization q,?_⟩
  simp [eq,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]

private theorem prime_power {x : ℕ} (power : IsPerfectPower x) (nonsquare : ¬ IsSquare x) :
    ∃ a p : ℕ, 1<a ∧ p.Prime ∧ 3≤p ∧ ¬ IsSquare a ∧ x=a^p := by
  obtain ⟨b,r,hb,hr,eq⟩ := power
  have prime := Nat.minFac_prime (by omega : r≠1)
  obtain ⟨k,hk⟩ := Nat.minFac_dvd r
  have knz : k≠0 := by intro zero; simp [zero] at hk; omega
  have eq' : x=(b^k)^r.minFac := by rw [←pow_mul,Nat.mul_comm k r.minFac,←hk]; exact eq
  have base : ¬ IsSquare (b^k) := by intro h; apply nonsquare; rw [eq']; exact h.pow _
  have notTwo : r.minFac≠2 := by intro h; apply nonsquare; rw [eq',h]; exact IsSquare.sq _
  exact ⟨b^k,r.minFac,one_lt_pow₀ hb knz,prime,by have := prime.two_le; omega,base,eq'⟩

private theorem prime_cube_divides {q x a p : ℕ} (prime : q.Prime) (large : 3≤p)
    (eq : x=a^p) (divides : q ∣ x) : q^3 ∣ x := by
  rw [eq] at divides ⊢
  exact pow_dvd_pow_of_dvd_of_le (prime.dvd_of_dvd_pow divides) large

private theorem odd_order_cases {u v a p : ℕ} (odd : v%2=1) (prime : p.Prime) (large : 3≤p)
    (eq : lucas u*lucas v=a^p) : (u%3≠0 ∧ v%3≠0) ∨ (u%6=0 ∧ v%6=3 ∧ p=3) := by
  have divides := order_divides eq 2
  rw [Nat.factorization_mul (lucas_positive u).ne' (lucas_positive v).ne',Finsupp.add_apply] at divides
  simp only [lucas_two_order] at divides
  have classify {s : ℕ} (small : s≤4) (dvd : p ∣ s) : s=0 ∨ (s=3 ∧ p=3) := by
    by_cases zero : s=0
    · exact Or.inl zero
    · have bound := Nat.le_of_dvd (by omega : 0<s) dvd
      have ne4 : p≠4 := fun h => (by decide : ¬Nat.Prime 4) (h ▸ prime)
      have hp : p=3 := by omega
      rw [hp] at dvd
      exact Or.inr ⟨by omega,hp⟩
  have only := classify (by split_ifs <;> decide) divides
  have v0 : v%6≠0 := by
    intro zero
    have nested := Nat.mod_mod_of_dvd v (by decide : 2 ∣ 6)
    rw [zero,odd] at nested; contradiction
  have noThree (s : ℕ) (zero : s%6≠0) (three : s%6≠3) : s%3≠0 := by
    have table : ∀ j : Fin 6, j.val≠0 → j.val≠3 → j.val%3≠0 := by decide
    rw [←Nat.mod_mod_of_dvd s (by decide : 3 ∣ 6)]
    exact table ⟨s%6,Nat.mod_lt _ (by decide)⟩ zero three
  by_cases v3 : v%6=3
  · by_cases u0 : u%6=0
    · right; refine ⟨u0,v3,?_⟩; simpa [v0,v3,u0] using only
    · by_cases u3 : u%6=3 <;> norm_num [v0,v3,u0,u3] at only
  · by_cases u0 : u%6=0
    · norm_num [v0,v3,u0] at only
    · by_cases u3 : u%6=3
      · norm_num [v0,v3,u0,u3] at only
      · exact Or.inl ⟨noThree u u0 u3,noThree v v0 v3⟩

private theorem odd_gap_sieves {m n a p : ℕ} (base : 1<a) (large : 3≤p)
    (eq : lucas m-lucas n=a^p) :
    (lucas (m%12)%2=lucas (n%12)%2 → lucas (m%12)%8=lucas (n%12)%8) ∧
    (lucas (m%72)%3=lucas (n%72)%3 → lucas (m%72)%27=lucas (n%72)%27) := by
  have positive := pow_pos (by omega : 0<a) p
  have ordered : lucas n≤lucas m := by omega
  constructor
  · intro same
    have upper := lucas_mod_eight m; have lower := lucas_mod_eight n
    have d : 2 ∣ lucas m-lucas n := by omega
    have e : 8 ∣ lucas m-lucas n := prime_cube_divides Nat.prime_two large eq d
    omega
  · intro same
    have upper := lucas_mod_twentyseven m; have lower := lucas_mod_twentyseven n
    have d : 3 ∣ lucas m-lucas n := by omega
    have e : 27 ∣ lucas m-lucas n := prime_cube_divides (by decide : Nat.Prime 3) large eq d
    omega

def H1 : Prop := ∀ u k a p : ℕ, 0 < k → 2*k ≤ u → 1 < a → Nat.Prime p → 3 ≤ p →
  p ∣ 1+u.factorization 5+(2*k).factorization 5 → ¬ IsSquare a → 5*Nat.fib u*Nat.fib (2*k) ≠ a^p

def H2 : Prop := ∀ u v a p : ℕ, v%2 = 1 → v ≤ u → u%3 ≠ 0 → v%3 ≠ 0 → 1 < a →
  Nat.Prime p → 3 ≤ p → ¬ IsSquare a → lucas u*lucas v ≠ a^p

def H3 : Prop := ∀ u v a : ℕ, u%6 = 0 → v%6 = 3 → v ≤ u → 1 < a → ¬ IsSquare a → lucas u*lucas v ≠ a^3

def H4 : Prop := ∀ m n a p : ℕ, 1 < m → n < m → (m-n)%2 = 1 → 1 < a → Nat.Prime p → 3 ≤ p → ¬ IsSquare a →
  (lucas (m%12)%2=lucas (n%12)%2 → lucas (m%12)%8=lucas (n%12)%8) →
  (lucas (m%72)%3=lucas (n%72)%3 → lucas (m%72)%27=lucas (n%72)%27) →
  lucas m-lucas n=a^p → (m=7 ∧ n=0) ∨ (m=5 ∧ n=2)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a113191.main := by
  intro first second third fourth m n hm hn power nonsquare
  obtain ⟨a,p,base,prime,large,notSquare,eq⟩ := prime_power power nonsquare
  by_cases oddGap : (m-n)%2=1
  · obtain ⟨two,three⟩ := odd_gap_sieves base large eq
    exact fourth m n a p hm hn oddGap base prime large notSquare two three eq
  · let v := (m-n)/2
    let u := n+v
    have upper : u+v=m := by dsimp [u,v]; omega
    have lower : u-v=n := by dsimp [u]; omega
    have pv : 0<v := by dsimp [v]; omega
    have vu : v≤u := by dsimp [u]; omega
    let k := v/2
    by_cases even : v%2=0
    · have index : 2*k=v := by dsimp [k]; omega
      have pk : 0<k := by omega
      have le : 2*k≤u := by omega
      have power' : lucas (u+2*k)-lucas (u-2*k)=a^p := by rw [index,upper,lower]; exact eq
      have divides := order_divides power' 5
      rw [even_order u k pk le] at divides
      rw [even_difference u k le] at power'
      exact False.elim (first u k a p pk le base prime large divides notSquare power')
    · have index : 2*k+1=v := by dsimp [k]; omega
      have le : 2*k+1≤u := by omega
      have power' : lucas (u+(2*k+1))-lucas (u-(2*k+1))=a^p := by rw [index,upper,lower]; exact eq
      rw [odd_difference u k le,index] at power'
      rcases odd_order_cases (by omega : v%2=1) prime large power' with ⟨hu,hv⟩ | ⟨hu,hv,rfl⟩
      · exact False.elim (second u v a p (by omega) vu hu hv base prime large notSquare power')
      · exact False.elim (third u v a hu hv vu base notSquare power')

end OMA.R_oeis_a113191_R2
