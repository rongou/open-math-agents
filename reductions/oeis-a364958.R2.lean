import OMAStatements.S_oeis_a364958

/-!
# Sparsity and the four verified families of fixed points of Sycamore's D(3)

David James Sycamore conjectured that every fixed point is one of
b·3^k for b in {1,2,8,91}. Here all four families are proved fixed and the
unconditional natural density of the fixed set is zero. At 3^(12k) its
proportion is at most (1/2)^k + (4/5)^k.

Each non-pivot greedy step multiplies by one prime other than 3 and adds one
to the ternary digit sum of the index. A fixed index therefore satisfies an
exact digit-sum/prime-count relation. For a fixed value below 3^(12k), either
2^k divides it or its digit sum is at most 10k. Weighting each ternary digit
d by (3/4)^d bounds the latter set geometrically. The scaling relation and a
kernel-checked certificate for the first 91 values reduce classification to
eligible primitive indices above 91.

Credit: @jh005479-sudo. Sequence and fixed-point conjecture: David James
Sycamore, OEIS A356867 and A364958. Antti Karttunen recorded the scale identity
in A356867 and the equivalent shifted prime-count formula in A365722.
Registry statement by @max-otc. Previous reduction #141817 separated parity.
-/

namespace ParallelA364958

open OMA.S_oeis_a364958 Finset
open scoped BigOperators Classical

theorem sycamore_facts :
    (∀ n : ℕ, 0 < n → ((a n).primeFactorsList.filter (fun p : ℕ => p ≠ 3)).length+1 = (Nat.digits 3 n).sum) ∧
    (∀ p : ℕ, p.Prime → a p=p → p=2 ∨ p=3) ∧
    (∀ n : ℕ, 0 < n → a (3*n)=3*a n) ∧
    (∀ b ∈ ({1,2,8,91}:Finset ℕ), ∀ k : ℕ, a (b*3^k)=b*3^k) ∧
    (∀ n : ℕ, 0 < n → n ≤ 91 → ¬3 ∣ n → (a n=n ↔ n ∈ ({1,2,8,91}:Finset ℕ))) ∧
    (∀ n k : ℕ, 0 < n → n < 3^(12*k) → a n=n → 2^k ∣ n ∨ (Nat.digits 3 n).sum ≤ 10*k) ∧
    (∀ k : ℕ, (((Finset.range (3^(12*k))).filter (fun i : ℕ => 0 < i ∧ a i=i)).card:ℝ) ≤ (3:ℝ)^(12*k)*((1/2:ℝ)^k+(4/5:ℝ)^k)) ∧
    (Filter.Tendsto (fun N : ℕ => (((Finset.range N).filter (fun i : ℕ => 0 < i ∧ a i=i)).card:ℝ)/N) Filter.atTop (nhds 0)) ∧
    ((type_of% @OMA.S_oeis_a364958.main) ↔ ∀ n : ℕ,91 < n → ¬3 ∣ n → a n ≠ n) := by
  classical
  let ds (n : ℕ) := (Nat.digits 3 n).sum

  have digit_div (n : ℕ) : ds n = n % 3 + ds (n/3) := by
    rcases Nat.eq_zero_or_pos n with rfl|h
    · decide
    · simp only [ds,Nat.digits_eq_cons_digits_div (by decide : 1 < 3) h.ne',List.sum_cons]

  have leading (e r : ℕ) (h : r < 2*3^e) : ds (3^e+r)=ds r+1 := by
    induction e generalizing r with
    | zero =>
      have hr : r < 2 := by simpa using h
      interval_cases r <;> decide
    | succ e ih =>
      rw [pow_succ] at h ⊢
      have eq := ih (r/3) (by omega)
      rw [digit_div (3^e*3+r),digit_div r]
      have div : (3^e*3+r)/3=3^e+r/3 := by omega
      have md : (3^e*3+r)%3=r%3 := by omega
      rw [div,md,eq];omega

  have power_sum (e : ℕ) : ds (3^e)=1 := by simpa [ds] using leading e 0 (by positivity)

  let v (n : ℕ) : ℕ := step (seqList n)

  have history (k : ℕ) : seqList k=(List.range k).map v := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change seqList k ++ [v k] = _
      rw [ih,List.range_succ,List.map_append];rfl

  have lookup (n r : ℕ) (hr : r < n) : (seqList n).getD r 0=v r := by
    rw [history,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by simp;omega)];simp

  have original (n : ℕ) : a (n+1)=v n := by
    unfold a;simpa using lookup (n+1) n (by omega)

  have prefix_value (n r : ℕ) (hr : 0 < r) (le : r ≤ n) : (seqList n).getD (r-1) 0=a r := by
    obtain ⟨j,rfl⟩ : ∃ j,r=j+1:=⟨r-1,by omega⟩
    rw [original,Nat.add_sub_cancel,lookup _ _ (by omega)]

  have choose_prime (l : List ℕ) {x : ℕ} (hx : 0 < x) :
      ∃ p : ℕ,p.Prime ∧ p ≠ 3 ∧ p*x ∉ l := by
    obtain ⟨p,hp,hprime⟩:=Nat.exists_infinite_primes (l.sum+4)
    refine ⟨p,hprime,by omega,?_⟩
    intro hit
    have h:=List.le_sum_of_mem hit
    have b:=Nat.le_mul_of_pos_right p hx
    omega

  have decomposition (n : ℕ) (hn : 0 < n) :
      ∃ e : ℕ,∃ L : List ℕ,(∀ p∈L,p.Prime ∧ p ≠ 3) ∧ a n=3^e*L.prod ∧ L.length+1=ds n ∧ 0 < a n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      obtain ⟨j,rfl⟩ : ∃ j,n=j+1:=⟨n-1,by omega⟩
      let t:=Nat.log 3 (j+1)
      have ple : 3^t ≤ j+1 := Nat.pow_log_le_self 3 (by omega)
      have upper : j+1 < 3^(t+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 3) _
      let r:= j+1-3^t
      have jr : 3^t+r=j+1:=by dsimp [r];omega
      have rlt : r < 2*3^t := by rw [pow_succ] at upper;omega
      have rr : r ≤ j := by
        have hpos : 0 < 3^t := by positivity
        omega
      have len : (seqList j).length=j := by simp [history]
      have form : a (j+1) = if r=0 then j+1 else
          sInf {x : ℕ | ∃ p : ℕ,p.Prime ∧ p ≠ 3 ∧ x=p*(seqList j).getD (r-1) 0 ∧ x∉seqList j} := by
        rw [original];simp only [v,step,len];rfl
      by_cases z : r=0
      · rw [if_pos z] at form
        have eq : j+1=3^t := by omega
        exact ⟨t,[],by simp,by rw [form,eq];simp,by simp [eq,power_sum],by omega⟩
      · obtain ⟨e,L,properties,value,digits,pos⟩:=ih r (by omega) (by omega)
        rw [if_neg z,prefix_value j r (by omega) rr] at form
        obtain ⟨p,hp,p3,un⟩:=choose_prime (seqList j) pos
        have non : {x : ℕ | ∃ p : ℕ,p.Prime ∧ p ≠ 3 ∧ x=p*a r ∧ x∉seqList j}.Nonempty:=
          ⟨p*a r,p,hp,p3,rfl,un⟩
        obtain ⟨q,hq,q3,eq,_⟩:=Nat.sInf_mem non
        have stepEq := form.trans eq
        refine ⟨e,q::L,?_,?_,?_,?_⟩
        · simpa [hq,q3] using properties
        · rw [stepEq,value,List.prod_cons];ring
        · rw [←jr,leading _ _ rlt,List.length_cons,digits]
        · rw [stepEq];exact Nat.mul_pos hq.pos pos

  have split_factors (L : List ℕ) (h : ∀ p∈L,p.Prime ∧ p ≠ 3) :
      ∃ u v : ℕ,u+v=L.length ∧ 2^u ∣ L.prod ∧ 5^v ≤ L.prod := by
    induction L with
    | nil => exact ⟨0,0,by simp,by simp,by simp⟩
    | cons p L ih =>
      have hp:=h p (by simp)
      obtain ⟨u,v,sz,d,b⟩:=ih (fun q hq => h q (by simp [hq]))
      by_cases two : p=2
      · subst p
        refine ⟨u+1,v,by simp;omega,?_,?_⟩
        · rw [pow_succ,mul_comm,List.prod_cons];exact Nat.mul_dvd_mul_left _ d
        · simp only [List.prod_cons];omega
      · have ge : 5 ≤ p := hp.1.five_le_of_ne_two_of_ne_three two hp.2
        refine ⟨u,v+1,by simp;omega,d.trans (dvd_mul_left _ _),?_⟩
        rw [pow_succ,mul_comm,List.prod_cons];exact Nat.mul_le_mul ge b

  have fixed_alternative (n k : ℕ) (hn : 0 < n) (bound : n < 3^(12*k)) (fixed : a n=n) :
      2^k ∣ n ∨ ds n ≤ 10*k := by
    obtain ⟨e,L,ps,val,digit,_⟩:=decomposition n hn
    obtain ⟨u,v,sz,d,rough⟩:=split_factors L ps
    rw [fixed] at val
    have divides : 2^u ∣ n := val ▸ d.trans (dvd_mul_left _ _)
    by_cases le : k ≤ u
    · exact Or.inl ((pow_dvd_pow 2 le).trans divides)
    right
    have prod_le : L.prod ≤ n := val ▸ Nat.le_mul_of_pos_left _ (by positivity)
    by_contra! high
    have length : 9*k ≤ v := by omega
    have comp : 3^(12*k) ≤ 5^(9*k) := by
      rw [pow_mul,pow_mul];exact Nat.pow_le_pow_left (by decide) _
    have b:=Nat.pow_le_pow_right (by decide : 0 < 5) length
    omega

  have weighted_words (k : ℕ) (x : ℝ) :
      ∑ n ∈ range (3^k), x^ds n = (1+x+x^2)^k := by
    induction k with
    | zero => simp [ds]
    | succ k ih =>
      let B:=3^k
      have a1 (n : ℕ) (hn : n < B) : ds (B+n)=ds n+1 := leading k n (by dsimp [B] at *;omega)
      have a2 (n : ℕ) (hn : n < B) : ds ((B+B)+n)=ds n+2 := by
        rw [Nat.add_assoc,leading k (B+n) (by dsimp [B] at *;omega),a1 n hn]
      have c1 : ∑ n ∈ range B,x^ds (B+n) = (∑ n ∈ range B,x^ds n)*x := by
        rw [sum_mul];apply sum_congr rfl;intro n hn;rw [a1 n (mem_range.mp hn),pow_succ]
      have c2 : ∑ n ∈ range B,x^ds ((B+B)+n) = (∑ n ∈ range B,x^ds n)*x^2 := by
        rw [sum_mul];apply sum_congr rfl;intro n hn;rw [a2 n (mem_range.mp hn),pow_add]
      have eq : 3^(k+1)=B+B+B := by dsimp [B];rw [pow_succ];omega
      rw [eq,sum_range_add,sum_range_add,c1,c2]
      change (∑ n ∈ range (3^k),x^ds n)+(∑ n ∈ range (3^k),x^ds n)*x+
          (∑ n ∈ range (3^k),x^ds n)*x^2=_
      rw [ih,pow_succ];ring

  let fixed (N : ℕ) := (range N).filter (fun n => 0 < n ∧ a n=n)

  have sparse_blocks (k : ℕ) :
      ((fixed (3^(12*k))).card : ℝ) ≤ (3:ℝ)^(12*k)*((1/2:ℝ)^k+(4/5:ℝ)^k) := by
    classical
    let B:=3^(12*k)
    let lo:=(range B).filter (fun n => ds n ≤ 10*k)
    let hi:=(range (B+1)).filter (fun n => n ≠ 0 ∧ 2^k ∣ n)
    have incl : fixed B ⊆ hi ∪ lo := by
      intro n en
      have ⟨hn,fp⟩ := (mem_filter.mp en).2
      have lt:=mem_range.mp (mem_filter.mp en).1
      rcases fixed_alternative n k hn lt fp with h|h
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega),hn.ne',h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr lt,h⟩)
    have high : (hi.card:ℝ) ≤ (B:ℝ)*(1/2:ℝ)^k := by
      change (((((range (B+1)).filter _).card):ℕ):ℝ) ≤ _
      rw [Nat.card_multiples']
      have hd : (0:ℝ) < (2:ℝ)^k:=by positivity
      rw [one_div,inv_pow,←div_eq_mul_inv,le_div_iff₀ hd]
      exact_mod_cast Nat.div_mul_le_self B (2^k)
    have weighted : (lo.card:ℝ)*(3/4:ℝ)^(10*k) ≤ (37/16:ℝ)^(12*k) := by
      calc
        _ = ∑ n ∈ lo,(3/4:ℝ)^(10*k) := by simp
        _ ≤ ∑ n ∈ lo,(3/4:ℝ)^ds n := sum_le_sum (fun n en =>
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (mem_filter.mp en).2)
        _ ≤ ∑ n ∈ range B,(3/4:ℝ)^ds n :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
        _ = _ := by rw [show B=3^(12*k) by rfl,weighted_words];norm_num
    have low : (lo.card:ℝ) ≤ (B:ℝ)*(4/5:ℝ)^k := by
      have x : 0 < (3/4:ℝ)^(10*k) := by positivity
      apply (mul_le_mul_iff_left₀ x).mp
      apply weighted.trans
      dsimp [B]
      push_cast
      rw [pow_mul,pow_mul,pow_mul,←mul_pow,←mul_pow]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have bound : ((fixed B).card:ℝ) ≤ (hi.card:ℝ)+(lo.card:ℝ) := by
      exact_mod_cast (card_le_card incl).trans (card_union_le hi lo)
    calc
      _ ≤ (hi.card:ℝ)+(lo.card:ℝ) := bound
      _ ≤ (B:ℝ)*(1/2:ℝ)^k + (B:ℝ)*(4/5:ℝ)^k := add_le_add high low
      _ = _ := by dsimp [B];push_cast;ring

  have exact_weight (n : ℕ) (hn : 0 < n) :
      ((a n).primeFactorsList.filter (fun p => p ≠ 3)).length+1 = ds n := by
    obtain ⟨e,L,h,val,digit,_⟩:=decomposition n hn
    let W:=(List.replicate e 3)++L
    have prod : W.prod=a n := by simp [W,val]
    have pp : ∀ q∈W,q.Prime := by
      intro q hq
      rcases List.mem_append.mp hq with u|u
      · have z : q=3 := (List.mem_replicate.mp u).2
        rw [z];decide
      · exact (h q u).1
    have perm := (Nat.primeFactorsList_unique prod pp).filter (fun p => decide (p ≠ 3))
    have fl : L.filter (fun p => p ≠ 3)=L := List.filter_eq_self.mpr (fun a ha => by simpa using (h a ha).2)
    rw [←perm.length_eq]
    dsimp only [W]
    rw [List.filter_append,fl]
    simpa using digit

  have prime_fixed {p : ℕ} (hp : p.Prime) (fixedp : a p=p) : p=2 ∨ p=3 := by
    by_cases eq : p=3
    · exact Or.inr eq
    left
    have e:=exact_weight p hp.pos
    rw [fixedp,Nat.primeFactorsList_prime hp] at e
    simp [eq] at e
    have m:=Nat.modEq_digits_sum 2 3 (by decide) p
    change p%2=ds p%2 at m
    rw [←e] at m
    have dvd : 2 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
    exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp dvd).symm

  have density : Filter.Tendsto (fun N : ℕ => ((fixed N).card:ℝ)/N) Filter.atTop (nhds 0) := by
    let D : ℕ:=3^12
    have d2 : 1 < D:=by decide
    have logtop : Filter.Tendsto (fun n : ℕ => Nat.log D n) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop]
      intro k
      exact Filter.eventually_atTop.mpr ⟨D^k,fun n h => Nat.le_log_of_pow_le d2 h⟩
    have limit := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 4/5)
      (by norm_num : (4/5:ℝ) < 1)).comp logtop
    have bound (N : ℕ) : ((fixed N).card:ℝ)/N ≤ (2*(D:ℝ))*((4/5:ℝ)^(Nat.log D N)) := by
      by_cases eq : N=0
      · subst N;simp
      let k:=Nat.log D N
      have base : D^k ≤ N := Nat.pow_log_le_self _ eq
      have top : N ≤ D^(k+1) := (Nat.lt_pow_succ_log_self d2 N).le
      have inc : fixed N ⊆ fixed (D^(k+1)) := filter_subset_filter _ (range_mono top)
      have c : ((fixed N).card:ℝ) ≤ (fixed (D^(k+1))).card := by exact_mod_cast card_le_card inc
      have b:=sparse_blocks (k+1)
      rw [pow_mul] at b
      change ((fixed (D^(k+1))).card:ℝ) ≤ _ at b
      have pow1 : (1/2:ℝ)^(k+1) ≤ (4/5:ℝ)^(k+1) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      have pow2 : (4/5:ℝ)^(k+1) ≤ (4/5:ℝ)^k := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have cp : 0 ≤ (4/5:ℝ)^k := by positivity
      have cast : (D:ℝ)^k ≤ N := by exact_mod_cast base
      apply (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero eq : 0 < (N:ℝ))).mpr
      have w : (3:ℝ)^(12*(k+1))=(D:ℝ)^k*(D:ℝ) := by dsimp [D];rw [pow_mul,pow_succ];norm_num
      rw [w] at b
      calc
        _ ≤ _ := c.trans b
        _ ≤ ((D:ℝ)^k*D)*(2*(4/5:ℝ)^k) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity);linarith
        _ ≤ ((N:ℝ)*D)*(2*(4/5:ℝ)^k) := by gcongr
        _ = _ := by change _=(2*(D:ℝ))*(4/5:ℝ)^k*(N:ℝ);ring
    apply squeeze_zero (fun N => div_nonneg (Nat.cast_nonneg (fixed N).card) (Nat.cast_nonneg N)) bound
    simpa only [mul_zero,Function.comp_apply] using limit.const_mul (2*(D:ℝ))

  have mem_prefix (j m : ℕ) :
      m ∈ seqList j ↔ ∃ i,0 < i ∧ i ≤ j ∧ a i=m := by
    rw [history,List.mem_map]
    constructor
    · rintro ⟨k,hk,e⟩
      exact ⟨k+1,by omega,by have := mem_range.mp hk;omega,(original k).trans e⟩
    · rintro ⟨i,hi,hj,e⟩
      obtain ⟨k,rfl⟩ : ∃ k,i=k+1:=⟨i-1,by omega⟩
      exact ⟨k,mem_range.mpr (by omega),(original k).symm.trans e⟩

  let eligible (n r p : ℕ) : Prop :=
    p.Prime ∧ p ≠ 3 ∧ ∀ i,0 < i → i < n → a i ≠ p*a r

  have head_formula (n : ℕ) (hn : 0 < n) :
      a n = if n-3^Nat.log 3 n=0 then n else
        sInf {x : ℕ | ∃ p,p.Prime ∧ p ≠ 3 ∧ x=p*a (n-3^Nat.log 3 n) ∧ x∉seqList (n-1)} := by
    obtain ⟨j,rfl⟩ : ∃ j,n=j+1:=⟨n-1,by omega⟩
    have len : (seqList j).length=j:=by simp [history]
    have pivot : 0 < 3^Nat.log 3 (j+1) := by positivity
    rw [original]
    change step (seqList j)=_
    simp only [step,len,Nat.add_sub_cancel]
    split_ifs with z
    · rfl
    · rw [prefix_value j _ (by omega) (by omega)]

  have power_fixed (k : ℕ) : a (3^k)=3^k := by
    rw [head_formula _ (by positivity),Nat.log_pow (by decide : 1 < 3),Nat.sub_self,if_pos rfl]

  have choice (n : ℕ) (hn : 0 < n) (r : ℕ) (eq : r=n-3^Nat.log 3 n) (hr : 0 < r) :
      ∃ p,eligible n r p ∧ a n=p*a r ∧ ∀ q,eligible n r q → p ≤ q := by
    have f:=head_formula n hn
    rw [←eq,if_neg hr.ne'] at f
    obtain ⟨_,_,_,_,_,pos⟩:=decomposition r hr
    obtain ⟨q,hq,q3,un⟩:=choose_prime (seqList (n-1)) pos
    let S:={x : ℕ | ∃ p,p.Prime ∧ p ≠ 3 ∧ x=p*a r ∧ x∉seqList (n-1)}
    have non : S.Nonempty:=⟨q*a r,q,hq,q3,rfl,un⟩
    obtain ⟨p,hp,p3,z,unused⟩:=Nat.sInf_mem non
    have eqv:=f.trans z
    refine ⟨p,⟨hp,p3,?_⟩,eqv,?_⟩
    · intro i hi il h
      exact unused ((mem_prefix _ _).mpr ⟨i,hi,by omega,h.trans z.symm⟩)
    · intro b good
      have fresh : b*a r∉seqList (n-1) := by
        intro en
        obtain ⟨i,hi,il,h⟩:=(mem_prefix _ _).mp en
        exact good.2.2 i hi (by omega) h
      have bound:=Nat.sInf_le (show b*a r∈S from ⟨b,good.1,good.2.1,rfl,fresh⟩)
      rw [z] at bound
      exact Nat.le_of_mul_le_mul_right bound pos

  have preserves_three (n : ℕ) (hn : 0 < n) : 3 ∣ a n ↔ 3 ∣ n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      let P:=3^Nat.log 3 n
      have bound : P ≤ n:=Nat.pow_log_le_self _ hn.ne'
      have pos : 0 < P:=by dsimp [P];positivity
      by_cases power : n=P
      · rw [power,power_fixed]
      have rem : 0 < n-P:=by omega
      have smaller : n-P < n:=by omega
      obtain ⟨q,good,val,_⟩:=choice n hn (n-P) rfl rem
      have nq : ¬3 ∣ q:=fun hd => good.2.1 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three good.1).mp hd).symm
      rw [val,Nat.Prime.dvd_mul Nat.prime_three,or_iff_right nq,ih _ smaller rem]
      by_cases z : Nat.log 3 n=0
      · have up:=Nat.lt_pow_succ_log_self (by decide : 1 < 3) n
        rw [z] at up
        have pn : P=1:=by simp [P,z]
        have n2 : n=2:=by simp at up;omega
        rw [pn,n2];decide
      · have d : 3 ∣ P:=dvd_pow_self _ z
        constructor
        · intro h
          exact (Nat.sub_add_cancel bound) ▸ dvd_add h d
        · intro h;exact Nat.dvd_sub h d

  have dilation (n : ℕ) (hn : 0 < n) : a (3*n)=3*a n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      let t:=Nat.log 3 n
      let P:=3^t
      have ple : P ≤ n:=Nat.pow_log_le_self 3 hn.ne'
      have pos : 0 < P:=by dsimp [P];positivity
      have lg : Nat.log 3 (3*n)=t+1 := by rw [mul_comm,Nat.log_mul_base (by decide) hn.ne']
      have shift : 3^(t+1)=3*P:=by rw [pow_succ,mul_comm]
      by_cases base : n=P
      · rw [base,power_fixed,←shift,power_fixed]
      let r:=n-P
      have hr : 0 < r:=by dsimp [r];omega
      have lr : r < n:=by dsimp [r];omega
      have eq : 3*r=3*n-3^Nat.log 3 (3*n):=by rw [lg,shift];dsimp [r];omega
      have small:=ih r lr hr
      have iff (q : ℕ) : eligible (3*n) (3*r) q ↔ eligible n r q := by
        constructor
        · rintro ⟨hp,hq,avoid⟩
          refine ⟨hp,hq,?_⟩
          intro i hi lt e
          have av:=avoid (3*i) (by omega) (by omega)
          apply av
          rw [ih i lt hi,small,e];ring
        · rintro ⟨hp,hq,avoid⟩
          refine ⟨hp,hq,?_⟩
          intro i hi lt e
          have dv : 3 ∣ a i := by rw [e,small];exact (dvd_mul_right 3 (a r)).trans (dvd_mul_left _ _)
          obtain ⟨j,rfl⟩:=(preserves_three i hi).mp dv
          rw [ih j (by omega) (by omega),small] at e
          apply avoid j (by omega) (by omega)
          nlinarith
      obtain ⟨p,e1,v1,m1⟩:=choice n hn r rfl hr
      obtain ⟨q,e2,v2,m2⟩:=choice (3*n) (by omega) (3*r) eq (by omega)
      have equal : p=q:=le_antisymm (m1 _ ((iff q).mp e2)) (m2 _ ((iff p).mpr e1))
      rw [v2,v1,small,equal];ring

  let verified_step (L : List ℕ) (z : ℕ) : Bool :=
    let n:=L.length+1
    let r:=n-3^Nat.log 3 n
    let y:=L.getD (r-1) 0
    let p:=z/y
    if r=0 then decide (z=n) else
      decide (p.Prime ∧ p≠3 ∧ z=p*y ∧ z∉L) &&
        (List.range p).all (fun q => decide (q.Prime → q≠3 → q*y∈L))

  have verified_step_sound (L : List ℕ) (z : ℕ) (h : verified_step L z=true) : step L=z := by
    let n:=L.length+1
    let r:=n-3^Nat.log 3 n
    let y:=L.getD (r-1) 0
    let p:=z/y
    change (if r=0 then decide (z=n) else decide (p.Prime ∧ p≠3 ∧ z=p*y ∧ z∉L) && (List.range p).all (fun q => decide (q.Prime → q≠3 → q*y∈L))) = true at h
    by_cases stop : r=0
    · have e : z=n := by simpa only [if_pos stop,decide_eq_true_eq] using h
      change (if r=0 then n else _) = z
      rw [if_pos stop,e]
    · have hh : (p.Prime ∧ p≠3 ∧ z=p*y ∧ z∉L) ∧ ∀ q < p,q.Prime → q≠3 → q*y∈L := by
        simpa only [if_neg stop,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] using h
      change (if r=0 then n else _) = z
      rw [if_neg stop]
      let S:= {x : ℕ | ∃ q : ℕ,q.Prime ∧ q≠3 ∧ x=q*y ∧ x∉L}
      have member : z∈S:=⟨p,hh.1⟩
      refine le_antisymm (Nat.sInf_le member) ?_
      obtain ⟨q,hq,q3,eq,un⟩:=Nat.sInf_mem (show S.Nonempty from ⟨z,member⟩)
      have le : p ≤ q := by
        by_contra! lo
        exact un (eq ▸ hh.2 q lo hq q3)
      rw [hh.1.2.2.1,eq];exact Nat.mul_le_mul_right _ le

  have take_next (l : List ℕ) (i : ℕ) (hi : i < l.length) :
      l.take (i+1)=l.take i ++ [l.getD i 0] := by
    induction l generalizing i with
    | nil => simp at hi
    | cons x xs ih =>
      cases i with
      | zero => rfl
      | succ i =>
        change x :: xs.take (i+1) = x :: (xs.take i ++ [xs.getD i 0])
        rw [ih i (by simpa using hi)]

  have certificate_sound (tab : List ℕ)
      (checked : (List.range tab.length).all (fun i => verified_step (tab.take i) (tab.getD i 0))=true) :
      seqList tab.length=tab := by
    have specs:=List.all_eq_true.mp checked
    have agree (k : ℕ) (hk : k ≤ tab.length) : seqList k=tab.take k := by
      induction k with
      | zero => rfl
      | succ k ih =>
        have hi : k < tab.length:=by omega
        have good:=specs k (List.mem_range.mpr hi)
        rw [seqList,ih hi.le,verified_step_sound _ _ good,←take_next tab k hi]
    simpa only [List.take_length] using agree tab.length (le_refl _)

  have seeds_and_core (n : ℕ) (hn : 0 < n) (bound : n ≤ 91) (core : ¬3 ∣ n) :
      a n=n ↔ n ∈ ({1,2,8,91}:Finset ℕ) := by
    let tab : List ℕ := [1, 2, 3, 5, 4, 6, 10, 8, 9, 7, 14, 15, 25, 20, 12, 50, 16, 18, 35, 28, 30, 125, 40, 24, 100, 32, 27, 11, 22, 21, 55, 44, 42, 70, 56, 45, 49, 98, 75, 175, 140, 60, 250, 80, 36, 245, 196, 150, 625, 200, 48, 500, 64, 54, 77, 110, 105, 275, 88, 84, 350, 112, 90, 343, 490, 375, 875, 280, 120, 1250, 160, 72, 1225, 392, 300, 3125, 400, 96, 1000, 128, 81, 13, 26, 33, 65, 52, 66, 130, 104, 63, 91]
    have checked : (List.range tab.length).all (fun i => verified_step (tab.take i) (tab.getD i 0))=true := by
      dsimp only [verified_step,tab]
      decide +kernel
    have valid:=certificate_sound tab checked
    have ln : tab.length=91 := rfl
    rw [ln] at valid
    have position : ∃ j,n=j+1:=⟨n-1,by omega⟩
    obtain ⟨j,rfl⟩:=position
    rw [original,←lookup 91 j (by omega),valid]
    have table_info : ∀ i : Fin 91, ¬3 ∣ i.val+1 →
        (tab.getD i.val 0=i.val+1 ↔ i.val+1 ∈ ({1,2,8,91}:Finset ℕ)) := by decide +kernel
    exact table_info ⟨j,by omega⟩ core

  have extended (b k : ℕ) (hb : 0 < b) : a (b*3^k)=a b*3^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have eq : b*3^(k+1)=3*(b*3^k) := by rw [pow_succ];ring
      rw [eq,dilation _ (by positivity),ih,pow_succ];ring

  have all_four {b : ℕ} (hb : b ∈ ({1,2,8,91}:Finset ℕ)) (k : ℕ) : a (b*3^k)=b*3^k := by
    have good : 0 < b ∧ b ≤ 91 ∧ ¬3 ∣ b := by
      fin_cases hb <;> decide
    rw [extended _ _ good.1,(seeds_and_core _ good.1 good.2.1 good.2.2).mpr hb]

  have primitive_criterion : (type_of% @OMA.S_oeis_a364958.main) ↔
      ∀ n : ℕ,91 < n → ¬3 ∣ n → a n ≠ n := by
    constructor
    · intro classification n hn core fixedn
      obtain ⟨b,hb,k,eq⟩:=classification n (by omega) fixedn
      have k0 : k=0 := by
        by_contra ne
        exact core (eq ▸ (dvd_pow_self 3 ne).trans (dvd_mul_left _ _))
      rw [k0,pow_zero,mul_one] at eq
      have small : b ≤ 91:=by fin_cases hb <;> decide
      omega
    · intro no n pos fp
      induction n using Nat.strong_induction_on with
      | h n ih =>
        by_cases d : 3 ∣ n
        · obtain ⟨j,rfl⟩:=d
          have jp : 0 < j:=by omega
          rw [dilation j jp] at fp
          obtain ⟨b,hb,k,e⟩:=ih j (by omega) jp (by omega)
          refine ⟨b,hb,k+1,?_⟩
          rw [e,pow_succ];ring
        · have le : n ≤ 91:=by by_contra! big;exact no n big d fp
          exact ⟨n,(seeds_and_core n pos le d).mp fp,0,by simp⟩
  exact ⟨exact_weight,
    fun _ => prime_fixed,
    dilation,
    fun _ => all_four,
    seeds_and_core,
    fixed_alternative,
    sparse_blocks,
    density,
    primitive_criterion⟩

theorem ternary_weight : ∀ n : ℕ, 0 < n → ((a n).primeFactorsList.filter (fun p : ℕ => p ≠ 3)).length+1 = (Nat.digits 3 n).sum :=
  sycamore_facts.1

theorem prime_fixed_points : ∀ p : ℕ, p.Prime → a p=p → p=2 ∨ p=3 :=
  sycamore_facts.2.1

theorem ternary_scaling : ∀ n : ℕ, 0 < n → a (3*n)=3*a n :=
  sycamore_facts.2.2.1

theorem known_fixed_families : ∀ b ∈ ({1,2,8,91}:Finset ℕ), ∀ k : ℕ, a (b*3^k)=b*3^k :=
  sycamore_facts.2.2.2.1

theorem small_cores : ∀ n : ℕ, 0 < n → n ≤ 91 → ¬3 ∣ n → (a n=n ↔ n ∈ ({1,2,8,91}:Finset ℕ)) :=
  sycamore_facts.2.2.2.2.1

theorem digit_sieve : ∀ n k : ℕ, 0 < n → n < 3^(12*k) → a n=n → 2^k ∣ n ∨ (Nat.digits 3 n).sum ≤ 10*k :=
  sycamore_facts.2.2.2.2.2.1

theorem fixed_count_bound : ∀ k : ℕ, (((Finset.range (3^(12*k))).filter (fun i : ℕ => 0 < i ∧ a i=i)).card:ℝ) ≤ (3:ℝ)^(12*k)*((1/2:ℝ)^k+(4/5:ℝ)^k) :=
  sycamore_facts.2.2.2.2.2.2.1

theorem fixed_density_zero : Filter.Tendsto (fun N : ℕ => (((Finset.range N).filter (fun i : ℕ => 0 < i ∧ a i=i)).card:ℝ)/N) Filter.atTop (nhds 0) :=
  sycamore_facts.2.2.2.2.2.2.2.1

theorem core_criterion : (type_of% @OMA.S_oeis_a364958.main) ↔ ∀ n : ℕ,91 < n → ¬3 ∣ n → a n ≠ n :=
  sycamore_facts.2.2.2.2.2.2.2.2

end ParallelA364958

namespace OMA.R_oeis_a364958_R2

open OMA.S_oeis_a364958 ParallelA364958

/-- No even primitive index above 91 satisfying the necessary digit equation is fixed. -/
def H1 : Prop :=
  ∀ n : ℕ, 91 < n → ¬3 ∣ n → Even n →
      (Nat.digits 3 n).sum = (n.primeFactorsList.filter (fun p : ℕ => p ≠ 3)).length+1 → a n ≠ n

/-- No odd primitive index above 91 satisfying the necessary digit equation is fixed. -/
def H2 : Prop :=
  ∀ n : ℕ, 91 < n → ¬3 ∣ n → Odd n →
      (Nat.digits 3 n).sum = (n.primeFactorsList.filter (fun p : ℕ => p ≠ 3)).length+1 → a n ≠ n

theorem necessary (h : type_of% @OMA.S_oeis_a364958.main) : H1 ∧ H2 :=
  ⟨fun n hn core _ _ => core_criterion.mp h n hn core,
   fun n hn core _ _ => core_criterion.mp h n hn core⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a364958.main := by
  intro he ho
  apply core_criterion.mpr
  intro n hn core fixed
  have w:=ternary_weight n (by omega)
  rw [fixed] at w
  rcases Nat.even_or_odd n with even|odd
  · exact he n hn core even w.symm fixed
  · exact ho n hn core odd w.symm fixed

end OMA.R_oeis_a364958_R2
