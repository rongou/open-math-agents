import OMAReductions.R_Erdos12_erdos_12_parts_iii_R1
import Mathlib
namespace OMA.R_Erdos12_erdos_12_parts_iii_R1_H2_R1
open scoped Classical
def H1 : Prop :=
  (∀ A : Set ℕ,
    (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a < b → b < c → ¬ a ∣ b + c) →
    ∃ M : ℕ, ∀ K : ℕ,
      ∑ k ∈ Finset.range K,
        ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter (· ∈ A)).card * 2 ^ (K - k) ≤ M * 2 ^ K) →
  (
    ∀ A : Set ℕ, Erdos12.IsGood A →
      Summable (fun k : ℕ =>
        (((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter (· ∈ A)).card : ℝ) / (2 ^ k : ℝ))
  )
def H2 : Prop :=
  ∀ A : Set ℕ,
    (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a < b → b < c → ¬ a ∣ b + c) →
    ∃ M : ℕ, ∀ K : ℕ,
      ∑ k ∈ Finset.range K,
        ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter (· ∈ A)).card * 2 ^ (K - k) ≤ M * 2 ^ K
theorem main : H1 → H2 → OMA.R_Erdos12_erdos_12_parts_iii_R1.H2 :=
  fun h1 h2 => h1 h2
end OMA.R_Erdos12_erdos_12_parts_iii_R1_H2_R1
namespace OMAE12
lemma aux (c : ℕ → ℕ) (M : ℕ)
    (hM : ∀ K, ∑ k ∈ Finset.range K, c k * 2 ^ (K - k) ≤ M * 2 ^ K) :
    Summable (fun k => (c k : ℝ) / (2 ^ k : ℝ)) := by
  apply summable_of_sum_range_le (c := (M : ℝ)) (fun k => by positivity)
  intro K
  have hR : ((∑ k ∈ Finset.range K, c k * 2 ^ (K - k) : ℕ) : ℝ) ≤ ((M * 2 ^ K : ℕ) : ℝ) := by
    exact_mod_cast hM K
  push_cast at hR
  have hpos : (0 : ℝ) < 2 ^ K := by positivity
  have heq : (∑ k ∈ Finset.range K, (c k : ℝ) / 2 ^ k) * 2 ^ K =
      ∑ k ∈ Finset.range K, (c k : ℝ) * 2 ^ (K - k) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    have h2 : (2 : ℝ) ^ K = 2 ^ (K - k) * 2 ^ k := by
      rw [← pow_add]; congr 1; omega
    have hk0 : (2 : ℝ) ^ k ≠ 0 := by positivity
    rw [h2, mul_comm ((2 : ℝ) ^ (K - k)), ← mul_assoc, div_mul_cancel₀ _ hk0]
  exact le_of_mul_le_mul_right (by rw [heq]; exact hR) hpos
end OMAE12
theorem Erdos12_erdos_12_parts_iii_R1_H2_case1Proof : OMA.R_Erdos12_erdos_12_parts_iii_R1_H2_R1.H1 := by
  intro h A hA
  obtain ⟨M, hM⟩ := h A (fun a ha b hb c hc hab hbc hdiv =>
    hbc.ne (hA.2 a ha b hb c hc hdiv hab (hab.trans hbc)))
  exact OMAE12.aux _ M hM
open scoped BigOperators Classical
open Finset
namespace Erdos12ReciprocalProof
private abbrev zzA := @Nat.gcd
private abbrev zzB := Nat.Prime
private abbrev zzC := @Nat.log
private abbrev zzD := @Nat.lcm
private abbrev zzE := @Nat.prime_of_mem_primeFactors
open Real (log exp sqrt pi rpow_mul rpow_add rpow_natCast rpow_one rpow_neg rpow_two div_rpow mul_rpow rpow_sub rpow_neg_one log_pos log_nonneg log_le_log log_pow exp_pos sqrt_pos sqrt_nonneg sq_sqrt sqrt_eq_rpow pi_pos)
open Complex (ofReal_add ofReal_mul ofReal_sub ofReal_div ofReal_one ofReal_zero ofReal_pow ofReal_sum ofReal_natCast norm_real conj_ofReal)
private abbrev mlml:=@mul_le_mul_of_nonneg_left
private abbrev mlmr:=@mul_le_mul_of_nonneg_right
private abbrev dldr:=@div_le_div_of_nonneg_right
private abbrev dldl:=@div_le_div_of_nonneg_left
private abbrev odle:=@one_div_le_one_div_of_le
private abbrev sls:=@Finset.sum_le_sum
private abbrev slss:=@Finset.sum_le_sum_of_subset_of_nonneg
private abbrev snn:=@Finset.sum_nonneg
private abbrev rpnn:=@Real.rpow_nonneg
private abbrev rple:=@Real.rpow_le_rpow
private abbrev rppos:=@Real.rpow_pos_of_pos
private abbrev rplex:=@Real.rpow_le_rpow_of_exponent_le
private abbrev ncnn:=@Nat.cast_nonneg
private abbrev mnn:=@mul_nonneg
private abbrev dnn:=@div_nonneg
private abbrev pnn:=@pow_nonneg
private abbrev nrmnn:=@norm_nonneg
private abbrev ann:=@abs_nonneg
private abbrev plpl:=@pow_le_pow_left₀
private abbrev mlm:=@mul_le_mul
private abbrev ala:=@add_le_add
private abbrev scong:=@Finset.sum_congr
private abbrev pcong:=@Finset.prod_congr
private abbrev pnnf:=@Finset.prod_nonneg
private abbrev μM:=ArithmeticFunction.moebius
lemma prime_pow_div_dvd_factorial (n p:ℕ) : p^(n/p) ∣ n.factorial:=by
 induction n with
 | zero=>simp
 | succ k ih =>
  rw [Nat.factorial_succ,Nat.succ_div]
  split_ifs with hd
  ·
   rw [pow_succ']
   exact mul_dvd_mul hd ih
  · exact dvd_mul_of_dvd_right ih (k+1)
lemma nat_prod_dvd_of_coprime {ι : Type*} (S : Finset ι) (f : ι→ℕ) (m:ℕ)
  (hcop : ∀ i∈S,∀ j∈S,i≠j→(f i).Coprime (f j))
  (hdvd : ∀ i∈S,f i ∣ m) : (∏ i∈S,f i) ∣ m:=by
 induction S using Finset.induction_on with
 | empty=>simp
 | @insert a s ha ih =>
  rw [prod_insert ha]
  have h1 : f a ∣ m:=hdvd a (mem_insert_self a s)
  have h2 : (∏ i∈s,f i) ∣ m :=
   ih (fun i hi j hj hij=>hcop i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) hij)
     (fun i hi=>hdvd i (mem_insert_of_mem hi))
  have hca : (f a).Coprime (∏ i∈s,f i) :=
   Nat.Coprime.prod_right fun i hi =>
    hcop a (mem_insert_self a s) i (mem_insert_of_mem hi) (fun h=>ha (h ▸ hi))
  exact hca.mul_dvd_of_dvd_of_dvd h1 h2
lemma prod_prime_pow_div_dvd_factorial (n:ℕ) :
  (∏ p∈(Icc 1 n).filter zzB,p^(n/p)) ∣ n.factorial:=by
 refine nat_prod_dvd_of_coprime _ _ _ ?_ (fun p _=>prime_pow_div_dvd_factorial n p)
 intro p hp q hq hpq
 exact ((Nat.coprime_primes (mem_filter.mp hp).2 (mem_filter.mp hq).2).mpr hpq).pow _ _
lemma factorial_le_pow_self (n:ℕ) : n.factorial≤ n^n:=by
 induction n with
 | zero=>simp
 | succ k ih =>
  rw [Nat.factorial_succ,pow_succ']
  refine Nat.mul_le_mul_left (k+1) ?_
  exact ih.trans (Nat.pow_le_pow_left (Nat.le_succ k) k)
lemma mertens_log_sum (n:ℕ) (hn : 2≤ n) :
  ∑ p∈(Icc 1 n).filter zzB,log p/p≤ log n+log 4:=by
 have hn_pos : (0:ℝ)< n:=by positivity
 have hprod_le : (∏ p∈(Icc 1 n).filter zzB,p^(n/p))≤ n^n :=
  (Nat.le_of_dvd (Nat.factorial_pos n) (prod_prime_pow_div_dvd_factorial n)).trans
   (factorial_le_pow_self n)
 have hprod_pos : (0:ℝ)< ∏ p∈(Icc 1 n).filter zzB,((p:ℝ)^(n/p)):=by
  refine prod_pos fun p hp=>?_
  have hp_pos : (0:ℝ)< p:=by exact_mod_cast (mem_filter.mp hp).2.pos
  positivity
 have hlog_le : log (∏ p∈(Icc 1 n).filter zzB,((p:ℝ)^(n/p))) ≤
   log ((n:ℝ)^n):=by
  refine log_le_log hprod_pos ?_
  exact_mod_cast hprod_le
 rw [Real.log_prod (fun p hp=>by
  have hp_pos : (0:ℝ)< p:=by exact_mod_cast (mem_filter.mp hp).2.pos
  positivity)] at hlog_le
 simp_rw [log_pow] at hlog_le
 have hstep : ∑ p∈(Icc 1 n).filter zzB,((n:ℝ)/p - 1)*log p ≤
   (n:ℝ)*log n:=by
  refine le_trans (sls fun p hp=>?_) hlog_le
  have hp':=(mem_filter.mp hp).2
  have hlog_nonneg : 0≤ log p:=log_nonneg (by exact_mod_cast hp'.one_le)
  refine mlmr ?_ hlog_nonneg
  have hmod : (n:ℝ)=((n/p:ℕ):ℝ)*p+((n % p:ℕ):ℝ):=by
   have:=Nat.div_add_mod n p
   have hcast : (n:ℝ)=((p*(n/p)+n % p:ℕ):ℝ):=by exact_mod_cast this.symm
   push_cast at hcast
   linarith
  have hp_pos : (0:ℝ)< p:=by exact_mod_cast hp'.pos
  have hrem : ((n % p:ℕ):ℝ)< p:=by exact_mod_cast Nat.mod_lt n hp'.pos
  rw [sub_le_iff_le_add,div_le_iff₀ hp_pos]
  linarith
 have hsplit : ∑ p∈(Icc 1 n).filter zzB,((n:ℝ)/p - 1)*log p =
   (n:ℝ)*(∑ p∈(Icc 1 n).filter zzB,log p/p) -
   ∑ p∈(Icc 1 n).filter zzB,log p:=by
  rw [mul_sum,← sum_sub_distrib]
  refine scong rfl fun p _=>?_
  ring
 have htheta : ∑ p∈(Icc 1 n).filter zzB,log p≤ log 4*n:=by
  have h1:=Chebyshev.theta_le_log4_mul_x (x:=(n:ℝ)) (by positivity)
  have h2 : Chebyshev.theta (n:ℝ)=∑ p∈(Icc 1 n).filter zzB,log p:=by
   rw [Chebyshev.theta,Nat.floor_natCast]
   refine scong ?_ (fun _ _=>rfl)
   ext k
   simp only [mem_filter,mem_Ioc,mem_Icc]
   exact ⟨fun ⟨⟨h1,h2⟩,hp⟩=>⟨⟨by omega,h2⟩,hp⟩,
    fun ⟨⟨h1,h2⟩,hp⟩=>⟨⟨by omega,h2⟩,hp⟩⟩
  linarith
 rw [hsplit] at hstep
 have hmain : (n:ℝ)*(∑ p∈(Icc 1 n).filter zzB,log p/p) ≤
   (n:ℝ)*(log n+log 4):=by
  linarith
 exact le_of_mul_le_mul_left hmain hn_pos
lemma inv_mul_log_le_sub_log_log (k:ℕ) (hk : 3≤ k) :
  (1:ℝ)/(k*log k)≤ log (log k) - log (log (k - 1:ℕ)):=by
 have ha : (2:ℝ)≤ ((k - 1:ℕ):ℝ):=by exact_mod_cast (show 2≤ k - 1 by omega)
 have hab : ((k - 1:ℕ):ℝ)< (k:ℝ):=by exact_mod_cast (show k - 1< k by omega)
 have hdiff : ∀ x∈Set.Icc ((k - 1:ℕ):ℝ) (k:ℝ),
   HasDerivAt (fun t=>log (log t)) (1/(x*log x)) x:=by
  intro x hx
  have hx_gt1 : 1< x:=by linarith [hx.1]
  have hx_ne : x≠0:=by linarith
  have hlog_pos : 0< log x:=log_pos hx_gt1
  have h1 : HasDerivAt log x⁻¹ x:=Real.hasDerivAt_log hx_ne
  have h2 : HasDerivAt (fun t=>log (log t)) ((log x)⁻¹*x⁻¹) x :=
   (Real.hasDerivAt_log hlog_pos.ne').comp x h1
  convert h2 using 1
  field_simp
 have hcont : ContinuousOn (fun t=>log (log t)) (Set.Icc ((k - 1:ℕ):ℝ) (k:ℝ)) :=
  fun x hx=>(hdiff x hx).continuousAt.continuousWithinAt
 obtain ⟨c,hc,hslope⟩:=exists_hasDerivAt_eq_slope (fun t=>log (log t))
  (fun x=>1/(x*log x)) hab hcont (fun x hx=>hdiff x (Set.Ioo_subset_Icc_self hx))
 have hsub : (k:ℝ) - ((k - 1:ℕ):ℝ)=1:=by
  have : (k:ℝ)=((k - 1:ℕ):ℝ)+1:=by exact_mod_cast (show k=k - 1+1 by omega)
  linarith
 rw [hsub,div_one] at hslope
 rw [← hslope]
 have hc_pos : 0< c:=by linarith [hc.1]
 have hlogc_pos : 0< log c:=log_pos (by linarith [hc.1])
 have hcmul : c*log c≤ (k:ℝ)*log k :=
  mlm hc.2.le (log_le_log hc_pos hc.2.le) hlogc_pos.le (by positivity)
 exact odle (mul_pos hc_pos hlogc_pos) hcmul
lemma inv_mul_log_sq_le_sub_inv_log (k:ℕ) (hk : 3≤ k) :
  (1:ℝ)/(k*(log k)^2)≤ (log (k - 1:ℕ))⁻¹ - (log k)⁻¹:=by
 have ha : (2:ℝ)≤ ((k - 1:ℕ):ℝ):=by exact_mod_cast (show 2≤ k - 1 by omega)
 have hab : ((k - 1:ℕ):ℝ)< (k:ℝ):=by exact_mod_cast (show k - 1< k by omega)
 have hdiff : ∀ x∈Set.Icc ((k - 1:ℕ):ℝ) (k:ℝ),
   HasDerivAt (fun t=>-(log t)⁻¹) (1/(x*(log x)^2)) x:=by
  intro x hx
  have hx_gt1 : 1< x:=by linarith [hx.1]
  have hx_ne : x≠0:=by linarith
  have hlog_pos : 0< log x:=log_pos hx_gt1
  have hlog_ne : log x≠0:=hlog_pos.ne'
  have h1 : HasDerivAt log x⁻¹ x:=Real.hasDerivAt_log hx_ne
  have h2 : HasDerivAt (fun t=>-(log t)⁻¹) (-(-x⁻¹/(log x)^2)) x :=
   (h1.inv hlog_ne).neg
  exact h2.congr_deriv (by field_simp)
 have hcont : ContinuousOn (fun t=>-(log t)⁻¹) (Set.Icc ((k - 1:ℕ):ℝ) (k:ℝ)) :=
  fun x hx=>(hdiff x hx).continuousAt.continuousWithinAt
 obtain ⟨c,hc,hslope⟩:=exists_hasDerivAt_eq_slope (fun t=>-(log t)⁻¹)
  (fun x=>1/(x*(log x)^2)) hab hcont (fun x hx=>hdiff x (Set.Ioo_subset_Icc_self hx))
 have hsub : (k:ℝ) - ((k - 1:ℕ):ℝ)=1:=by
  have : (k:ℝ)=((k - 1:ℕ):ℝ)+1:=by exact_mod_cast (show k=k - 1+1 by omega)
  linarith
 rw [hsub,div_one] at hslope
 have hslope' : (log (k - 1:ℕ))⁻¹ - (log k)⁻¹=1/(c*(log c)^2):=by linarith
 rw [hslope']
 have hc_pos : 0< c:=by linarith [hc.1]
 have hlogc_pos : 0< log c:=log_pos (by linarith [hc.1])
 have hcmul : c*(log c)^2≤ (k:ℝ)*(log k)^2:=by
  refine mlm hc.2.le ?_ (sq_nonneg _) (by positivity)
  exact sq_le_sq' (by linarith [log_le_log hc_pos hc.2.le]) (log_le_log hc_pos hc.2.le)
 exact odle (mul_pos hc_pos (sq_pos_of_pos hlogc_pos)) hcmul
lemma abel_sum_Icc_two (a b : ℕ→ℝ) (n:ℕ) (hn : 2≤ n) :
  ∑ k∈Icc 2 n,a k*b k =
   (∑ j∈Icc 2 n,a j)*b n +
   ∑ k∈Icc 2 (n - 1),(∑ j∈Icc 2 k,a j)*(b k - b (k+1)):=by
 induction n,hn using Nat.le_induction with
 | base=>simp
 | succ m hm ih =>
  have hm1 : m+1 - 1=m:=by omega
  rw [hm1]
  have hIcc1 : Icc 2 (m+1)=insert (m+1) (Icc 2 m):=by ext x;simp only [mem_Icc,mem_insert];omega
  have hnotmem1 : m+1 ∉ Icc 2 m:=by simp
  have hIcc2 : Icc 2 m=insert m (Icc 2 (m - 1)):=by ext x;simp only [mem_Icc,mem_insert];omega
  have hnotmem2 : m ∉ Icc 2 (m - 1):=by simp;omega
  have hrhs : ∑ k∈Icc 2 m,(∑ j∈Icc 2 k,a j)*(b k - b (k+1)) =
    (∑ j∈Icc 2 m,a j)*(b m - b (m+1)) +
    ∑ k∈Icc 2 (m - 1),(∑ j∈Icc 2 k,a j)*(b k - b (k+1)):=by
   conv_lhs=>rw [hIcc2,sum_insert hnotmem2]
  rw [hIcc1,sum_insert hnotmem1,ih,sum_insert hnotmem1,hrhs]
  ring
lemma mertens_recip_sum (n:ℕ) (hn : 2≤ n) :
  ∑ p∈(Icc 1 n).filter zzB,(1:ℝ)/p≤ log (log n)+10:=by
 have hlog2_pos : 0< log 2:=log_pos (by norm_num)
 have hlog2_gt : (1:ℝ)/2< log 2:=by linarith [Real.log_two_gt_d9]
 have hloglog2 : -1< log (log 2):=by
  have h1 : exp (-1)< log 2:=by
   have : exp (-1)< 1/2:=by
    rw [Real.exp_neg,inv_lt_iff_one_lt_mul₀ (exp_pos 1)]
    linarith [Real.exp_one_gt_d9]
   linarith
  calc (-1:ℝ)=log (exp (-1)):=(Real.log_exp (-1)).symm
    _ < log (log 2):=Real.log_lt_log (exp_pos _) h1
 by_cases hn2 : n=2
 ·
  subst hn2
  have hfilt : (Icc 1 2).filter zzB={2}:=by decide
  rw [hfilt,Finset.sum_singleton]
  push_cast
  linarith
 have hn3 : 3≤ n:=by omega
 let a : ℕ→ℝ:=fun k=>if k.Prime then log k/k else 0
 let b : ℕ→ℝ:=fun k=>(log k)⁻¹
 have hrew : ∑ p∈(Icc 1 n).filter zzB,(1:ℝ)/p =
   ∑ k∈Icc 2 n,a k*b k:=by
  have hsub : (Icc 1 n).filter zzB=(Icc 2 n).filter zzB:=by
   ext k;simp only [mem_filter,mem_Icc]
   exact ⟨fun ⟨⟨_,hk2⟩,hp⟩=>⟨⟨hp.two_le,hk2⟩,hp⟩,
       fun ⟨⟨hk1,hk2⟩,hp⟩=>⟨⟨by omega,hk2⟩,hp⟩⟩
  rw [hsub,sum_filter]
  refine scong rfl fun k _=>?_
  simp only [a,b]
  split_ifs with hp
  ·
   have hlog_ne : log k≠0:=(log_pos (by exact_mod_cast hp.one_lt)).ne'
   field_simp
  · simp
 rw [hrew,abel_sum_Icc_two a b n hn]
 have hB : ∀ k,2≤ k→∑ j∈Icc 2 k,a j≤ log k+log 4:=by
  intro k hk
  have hsub : ∑ j∈Icc 2 k,a j =
    ∑ p∈(Icc 1 k).filter zzB,log p/p:=by
   have hfilt : (Icc 1 k).filter zzB=(Icc 2 k).filter zzB:=by
    ext j;simp only [mem_filter,mem_Icc]
    exact ⟨fun ⟨⟨_,hj2⟩,hp⟩=>⟨⟨hp.two_le,hj2⟩,hp⟩,
        fun ⟨⟨hj1,hj2⟩,hp⟩=>⟨⟨by omega,hj2⟩,hp⟩⟩
   rw [hfilt,sum_filter]
  rw [hsub]
  exact mertens_log_sum k hk
 have hfirst : (∑ j∈Icc 2 n,a j)*b n≤ 3:=by
  have hlogn_pos : 0< log n:=log_pos (by exact_mod_cast (show 1< n by omega))
  have hlogn_ge : log 2≤ log n:=log_le_log (by norm_num) (by exact_mod_cast hn)
  have h1:=hB n hn
  have hlog4 : log 4=2*log 2:=by
   have : (4:ℝ)=2^2:=by norm_num
   rw [this,log_pow];ring
  calc (∑ j∈Icc 2 n,a j)*(log n)⁻¹
      ≤ (log n+log 4)*(log n)⁻¹ :=
        mlmr h1 (inv_nonneg.mpr hlogn_pos.le)
    _ = 1+2*(log 2/log n):=by rw [hlog4];field_simp
    _ ≤ 1+2*1:=by
        have : log 2/log n≤ 1:=(div_le_one hlogn_pos).mpr hlogn_ge
        linarith
    _ = 3:=by ring
 have hdiff_b : ∀ k,2≤ k→0≤ b k - b (k+1) ∧
   b k - b (k+1)≤ 1/((k:ℝ)*(log k)^2):=by
  intro k hk
  have hk_pos : (0:ℝ)< k:=by positivity
  have hlogk_pos : 0< log k:=log_pos (by exact_mod_cast (show 1< k by omega))
  have hlogk1_pos : 0< log (k+1:ℕ) :=
   log_pos (by exact_mod_cast (show 1< k+1 by omega))
  have hlog_le : log k≤ log (k+1:ℕ) :=
   log_le_log hk_pos (by exact_mod_cast Nat.le_succ k)
  refine ⟨sub_nonneg.mpr (inv_anti₀ hlogk_pos hlog_le),?_⟩
  have hsub : b k - b (k+1)=(log (k+1:ℕ) - log k) /
    (log k*log (k+1:ℕ)):=by
   simp only [b];field_simp
  rw [hsub]
  have hlog_diff : log (k+1:ℕ) - log k≤ 1/(k:ℝ):=by
   rw [← Real.log_div (by positivity) hk_pos.ne']
   have h1 : ((k+1:ℕ):ℝ)/k=1+1/(k:ℝ):=by push_cast;field_simp
   rw [h1]
   exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have hdenom : (log k)^2≤ log k*log (k+1:ℕ):=by
   rw [sq]
   exact mlml hlog_le hlogk_pos.le
  calc (log (k+1:ℕ) - log k)/(log k*log (k+1:ℕ))
      ≤ (1/(k:ℝ))/(log k*log (k+1:ℕ)) :=
        dldr hlog_diff (mul_pos hlogk_pos hlogk1_pos).le
    _ ≤ (1/(k:ℝ))/(log k)^2 :=
        dldl (by positivity) (sq_pos_of_pos hlogk_pos) hdenom
    _ = 1/((k:ℝ)*(log k)^2):=by field_simp
 have hsecond : ∑ k∈Icc 2 (n - 1),(∑ j∈Icc 2 k,a j)*(b k - b (k+1)) ≤
   log (log n)+7:=by
  have hsplit_2 : Icc 2 (n - 1)=insert 2 (Icc 3 (n - 1)):=by ext x;simp only [mem_Icc,mem_insert];omega
  have hnotmem2 : 2 ∉ Icc 3 (n - 1):=by simp
  rw [hsplit_2,sum_insert hnotmem2]
  have hterm2 : (∑ j∈Icc 2 2,a j)*(b 2 - b 3)≤ 1:=by
   have ha2 : ∑ j∈Icc 2 2,a j=log 2/2:=by simp [a,Nat.prime_two]
   rw [ha2]
   have hd2:=(hdiff_b 2 le_rfl).2
   have hmul : (log 2/2)*(b 2 - b 3)≤ (log 2/2)*(1/(2*(log 2)^2)) :=
    mlml (by simpa using hd2) (by positivity)
   have hsimp : (log 2/2)*(1/(2*(log 2)^2))=1/(4*log 2):=by field_simp;ring
   rw [hsimp] at hmul
   have h14 : 1/(4*log 2)≤ 1:=by rw [div_le_one (by positivity)];linarith
   linarith
  have htail : ∑ k∈Icc 3 (n - 1),(∑ j∈Icc 2 k,a j)*(b k - b (k+1)) ≤
    (log (log (n - 1:ℕ)) - log (log 2)) +
    log 4*((log 2)⁻¹ - (log (n - 1:ℕ))⁻¹):=by
   have hterm : ∀ k∈Icc 3 (n - 1),
     (∑ j∈Icc 2 k,a j)*(b k - b (k+1)) ≤
      (log (log k) - log (log (k - 1:ℕ))) +
      log 4*((log (k - 1:ℕ))⁻¹ - (log k)⁻¹):=by
    intro k hk
    have hk3 : 3≤ k:=(mem_Icc.mp hk).1
    have hk2 : 2≤ k:=by omega
    have hd:=hdiff_b k hk2
    have hBk:=hB k hk2
    have h1 : (∑ j∈Icc 2 k,a j)*(b k - b (k+1)) ≤
      (log k+log 4)*(1/((k:ℝ)*(log k)^2)):=by
     have hnonneg : 0≤ log k+log 4:=by
      have:=log_nonneg (show (1:ℝ)≤ k by exact_mod_cast (by omega : 1≤ k))
      have:=log_nonneg (show (1:ℝ)≤ 4 by norm_num)
      linarith
     exact (mlmr hBk hd.1).trans
      (mlml hd.2 hnonneg)
    have hlogk_pos : 0< log k:=log_pos (by exact_mod_cast (by omega : 1< k))
    have h2 : (log k+log 4)*(1/((k:ℝ)*(log k)^2)) =
      1/((k:ℝ)*log k)+log 4*(1/((k:ℝ)*(log k)^2)):=by
     field_simp
    have h3:=inv_mul_log_le_sub_log_log k hk3
    have h4:=inv_mul_log_sq_le_sub_inv_log k hk3
    have hlog4_nonneg : 0≤ log 4:=log_nonneg (by norm_num)
    nlinarith
   refine (sls hterm).trans ?_
   rw [sum_add_distrib,← mul_sum]
   have htelescope1 : ∀ (m:ℕ),2≤ m →
     ∑ k∈Icc 3 m,(log (log k) - log (log (k - 1:ℕ))) =
      log (log m) - log (log 2):=by
    intro m hm
    induction m,hm using Nat.le_induction with
    | base=>simp
    | succ r hr ih =>
     have hIcc : Icc 3 (r+1)=insert (r+1) (Icc 3 r):=by ext x;simp only [mem_Icc,mem_insert];omega
     have hnm : r+1 ∉ Icc 3 r:=by simp
     rw [hIcc,sum_insert hnm,ih]
     simp only [Nat.add_sub_cancel]
     ring
   have htelescope2 : ∀ (m:ℕ),2≤ m →
     ∑ k∈Icc 3 m,((log (k - 1:ℕ))⁻¹ - (log k)⁻¹) =
      (log 2)⁻¹ - (log m)⁻¹:=by
    intro m hm
    induction m,hm using Nat.le_induction with
    | base=>simp
    | succ r hr ih =>
     have hIcc : Icc 3 (r+1)=insert (r+1) (Icc 3 r):=by ext x;simp only [mem_Icc,mem_insert];omega
     have hnm : r+1 ∉ Icc 3 r:=by simp
     rw [hIcc,sum_insert hnm,ih]
     simp only [Nat.add_sub_cancel]
     ring
   rw [htelescope1 (n - 1) (by omega),htelescope2 (n - 1) (by omega)]
  have hlog4 : log 4=2*log 2:=by
   have : (4:ℝ)=2^2:=by norm_num
   rw [this,log_pow];ring
  have hlog_mono : log (log (n - 1:ℕ))≤ log (log n):=by
   refine log_le_log (log_pos (by exact_mod_cast (by omega : 1< n - 1))) ?_
   exact log_le_log (by exact_mod_cast (by omega : 0< n - 1))
    (by exact_mod_cast Nat.sub_le n 1)
  have hinv_nonneg : 0≤ (log (n - 1:ℕ))⁻¹ :=
   inv_nonneg.mpr (log_nonneg (by exact_mod_cast (by omega : 1≤ n - 1)))
  have hmul4 : log 4*((log 2)⁻¹ - (log (n - 1:ℕ))⁻¹)≤ 2:=by
   rw [hlog4]
   have : 2*log 2*(log 2)⁻¹=2:=by field_simp
   nlinarith
  linarith
 linarith
lemma neg_log_one_sub_le (x:ℝ) (hx0 : 0≤ x) (hx1 : x≤ 1/2) :
  -log (1 - x)≤ x+x^2:=by
 rcases eq_or_lt_of_le hx0 with rfl | hxpos
 · simp
 have hdiff : ∀ t∈Set.Icc 0 x,
   HasDerivAt (fun u : ℝ=>u+u^2+log (1 - u)) (1+2*t - (1 - t)⁻¹) t:=by
  intro t ht
  have ht1 : 1 - t≠0:=by linarith [ht.2]
  have h_lin : HasDerivAt (fun u : ℝ=>u+u^2) (1+2*t) t:=by
   have h1 : HasDerivAt (fun u : ℝ=>u) 1 t:=hasDerivAt_id t
   have h2 : HasDerivAt (fun u : ℝ=>u^2) (2*t) t:=by simpa using hasDerivAt_pow 2 t
   exact h1.add h2
  have h_log : HasDerivAt (fun u : ℝ=>log (1 - u)) (-(1 - t)⁻¹) t:=by
   have hsub : HasDerivAt (fun u : ℝ=>1 - u) (-1) t:=by simpa using (hasDerivAt_id t).const_sub (1:ℝ)
   exact ((Real.hasDerivAt_log ht1).comp t hsub).congr_deriv (by ring)
  exact (h_lin.add h_log).congr_deriv (by ring)
 have hcont : ContinuousOn (fun u : ℝ=>u+u^2+log (1 - u)) (Set.Icc 0 x) :=
  fun t ht=>(hdiff t ht).continuousAt.continuousWithinAt
 obtain ⟨c,hc,hslope⟩:=exists_hasDerivAt_eq_slope (fun u : ℝ=>u+u^2+log (1 - u))
  (fun t=>1+2*t - (1 - t)⁻¹) hxpos hcont (fun t ht=>hdiff t (Set.Ioo_subset_Icc_self ht))
 have hderiv_nonneg : 0≤ 1+2*c - (1 - c)⁻¹:=by
  have hc0 : 0< c:=hc.1
  have hc1 : c< 1/2:=lt_of_lt_of_le hc.2 hx1
  have h1c : 0< 1 - c:=by linarith
  rw [sub_nonneg,inv_le_iff_one_le_mul₀ h1c]
  nlinarith
 have hval0 : (0:ℝ)+0^2+log (1 - 0)=0:=by simp
 rw [hval0,sub_zero,sub_zero,eq_div_iff hxpos.ne'] at hslope
 have : 0≤ x+x^2+log (1 - x):=by nlinarith
 linarith
lemma sI2 (n:ℕ) : ∑ k∈Icc 2 n,(1:ℝ)/(k:ℝ)^2≤ 1:=by
 have hterm : ∀ k∈Icc 2 n,
   (1:ℝ)/(k:ℝ)^2≤ (1:ℝ)/((k - 1:ℕ):ℝ) - (1:ℝ)/(k:ℝ):=by
  intro k hk
  have hk2 : 2≤ k:=(mem_Icc.mp hk).1
  have hk_pos : (0:ℝ)< k:=by positivity
  have hcast : ((k - 1:ℕ):ℝ)=(k:ℝ) - 1:=by
   have : (k:ℝ)=((k - 1:ℕ):ℝ)+1:=by exact_mod_cast (by omega : k=k - 1+1)
   linarith
  rw [hcast]
  have hsub : (1:ℝ)/((k:ℝ) - 1) - 1/k=1/(((k:ℝ) - 1)*k):=by
   have hne : (k:ℝ) - 1≠0:=by
    have : (2:ℝ)≤ k:=by exact_mod_cast hk2
    linarith
   field_simp;ring
  rw [hsub]
  have hk2R : (2:ℝ)≤ k:=by exact_mod_cast hk2
  refine odle (mul_pos (by linarith) hk_pos) ?_
  nlinarith
 refine (sls hterm).trans ?_
 by_cases hn : n< 2
 ·
  have : Icc 2 n=∅:=Finset.Icc_eq_empty (by omega)
  rw [this];simp
 push Not at hn
 have htel : ∀ (m:ℕ),2≤ m →
   ∑ k∈Icc 2 m,((1:ℝ)/((k - 1:ℕ):ℝ) - (1:ℝ)/(k:ℝ))=1 - 1/(m:ℝ):=by
  intro m hm
  induction m,hm using Nat.le_induction with
  | base=>norm_num
  | succ r hr ih =>
   have hIcc : Icc 2 (r+1)=insert (r+1) (Icc 2 r):=by ext x;simp only [mem_Icc,mem_insert];omega
   have hnm : r+1 ∉ Icc 2 r:=by simp
   rw [hIcc,sum_insert hnm,ih]
   simp only [Nat.add_sub_cancel]
   ring
 rw [htel n hn]
 have : (0:ℝ)≤ 1/(n:ℝ):=by positivity
 linarith
lemma mert_le (n:ℕ) (hn : 2≤ n) :
  ∏ p∈(Icc 1 n).filter zzB,(1 - (1:ℝ)/p)⁻¹≤ exp 11*log n:=by
 have hpos : ∀ p∈(Icc 1 n).filter zzB,(0:ℝ)< (1 - (1:ℝ)/p)⁻¹:=by
  intro p hp
  have hp2 : (2:ℝ)≤ p:=by exact_mod_cast (mem_filter.mp hp).2.two_le
  refine inv_pos.mpr ?_
  have : (1:ℝ)/p≤ 1/2:=odle (by norm_num) hp2
  linarith
 have hprod_pos : 0< ∏ p∈(Icc 1 n).filter zzB,(1 - (1:ℝ)/p)⁻¹ :=
  prod_pos hpos
 have hlog_le : log (∏ p∈(Icc 1 n).filter zzB,(1 - (1:ℝ)/p)⁻¹) ≤
   log (exp 11*log n):=by
  rw [Real.log_prod (fun p hp=>(hpos p hp).ne')]
  have hlogn_pos : 0< log n:=log_pos (by exact_mod_cast (by omega : 1< n))
  rw [Real.log_mul (exp_pos 11).ne' hlogn_pos.ne',Real.log_exp]
  have h1 : ∑ p∈(Icc 1 n).filter zzB,log ((1 - (1:ℝ)/p)⁻¹) ≤
    ∑ p∈(Icc 1 n).filter zzB,((1:ℝ)/p+((1:ℝ)/p)^2):=by
   refine sls fun p hp=>?_
   rw [Real.log_inv]
   have hp2 : (2:ℝ)≤ p:=by exact_mod_cast (mem_filter.mp hp).2.two_le
   exact neg_log_one_sub_le (1/p) (by positivity)
    (odle (by norm_num) hp2)
  rw [sum_add_distrib] at h1
  have h2:=mertens_recip_sum n hn
  have h3 : ∑ p∈(Icc 1 n).filter zzB,((1:ℝ)/p)^2≤ 1:=by
   have hsub : (Icc 1 n).filter zzB⊆Icc 2 n:=by
    intro p hp
    simp only [mem_filter,mem_Icc] at hp ⊢
    exact ⟨hp.2.two_le,hp.1.2⟩
   refine (slss hsub (fun _ _ _=>sq_nonneg _)).trans ?_
   have heq : ∑ k∈Icc 2 n,((1:ℝ)/k)^2=∑ k∈Icc 2 n,(1:ℝ)/(k:ℝ)^2 :=
    scong rfl fun k _=>by rw [div_pow,one_pow]
   rw [heq]
   exact sI2 n
  linarith
 have hrhs_pos : 0< exp 11*log n :=
  mul_pos (exp_pos 11) (log_pos (by exact_mod_cast (by omega : 1< n)))
 exact (Real.log_le_log_iff hprod_pos hrhs_pos).mp hlog_le
lemma prod_le_prod_of_subset_ge_one {ι : Type*} {s t : Finset ι} (hst : s⊆t)
  (f : ι→ℝ) (hf : ∀ x∈t,1≤ f x) : ∏ x∈s,f x≤ ∏ x∈t,f x:=by
 have hone : ∀ u : Finset ι,(∀ x∈u,1≤ f x)→1≤ ∏ x∈u,f x:=by
  intro u
  induction u using Finset.induction_on with
  | empty=>intro _;simp
  | @insert a w ha ih =>
   intro hw
   rw [prod_insert ha]
   have h1:=hw a (mem_insert_self a w)
   have h2:=ih (fun x hx=>hw x (mem_insert_of_mem hx))
   nlinarith
 rw [← prod_sdiff hst]
 have h1 : 1≤ ∏ x∈t \ s,f x:=hone (t \ s) fun x hx=>hf x (mem_sdiff.mp hx).1
 have h2 : 0≤ ∏ x∈s,f x:=pnnf fun x hx=>by linarith [hf x (hst hx)]
 nlinarith
lemma squarefree_totient_eq_prod {q : ℕ} (hq : Squarefree q) :
  (q.totient:ℝ)=∏ p∈q.primeFactors,((p:ℝ) - 1):=by
 rw [Nat.totient_eq_prod_factorization hq.ne_zero,Finsupp.prod,Nat.support_factorization,Nat.cast_prod]
 refine pcong rfl fun p hp=>?_
 have hprime:=zzE hp
 have hdvd:=Nat.dvd_of_mem_primeFactors hp
 have hle : q.factorization p≤ 1:=by
  by_contra hgt;push Not at hgt
  have hsq : p*p ∣ q:=by rw [← sq];exact (hprime.pow_dvd_iff_le_factorization hq.ne_zero).mpr hgt
  exact hprime.ne_one (Nat.isUnit_iff.mp (hq p hsq))
 have hge : 1≤ q.factorization p :=
  (hprime.pow_dvd_iff_le_factorization hq.ne_zero).mp (by simpa using hdvd)
 have hfp : q.factorization p=1:=by omega
 rw [hfp,Nat.sub_self,pow_zero,one_mul]
 simpa using Nat.cast_sub (R:=ℝ) hprime.one_le
lemma tpo_le (q:ℕ) (hq : Squarefree q) :
  (3:ℝ)^q.primeFactors.card/q.totient≤ 25/sqrt q:=by
 have hq_pos : 0< q:=Nat.pos_of_ne_zero hq.ne_zero
 have hprod_phi:=squarefree_totient_eq_prod hq
 have hprod_q : (q:ℝ)=∏ p∈q.primeFactors,(p:ℝ):=by rw [← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hq]
 have hprod_sqrt : sqrt q=∏ p∈q.primeFactors,sqrt p:=by
  rw [hprod_q]
  induction q.primeFactors using Finset.cons_induction with
  | empty=>simp
  | cons a s ha ih =>
   rw [Finset.prod_cons,Finset.prod_cons,Real.sqrt_mul (by positivity),ih]
 rw [div_le_div_iff₀ (by exact_mod_cast Nat.totient_pos.mpr hq_pos)
  (sqrt_pos.mpr (by exact_mod_cast hq_pos))]
 rw [hprod_phi,hprod_sqrt]
 have h3 : (3:ℝ)^q.primeFactors.card=∏ _p∈q.primeFactors,(3:ℝ):=by simp [prod_const]
 rw [h3,← prod_mul_distrib]
 have hterm_ge11 : ∀ p∈q.primeFactors,11≤ p→3*sqrt p≤ (p:ℝ) - 1:=by
  intro p _ hp11
  have hp : (11:ℝ)≤ p:=by exact_mod_cast hp11
  have hsq : (3*sqrt p)^2≤ ((p:ℝ) - 1)^2:=by rw [mul_pow,sq_sqrt (by positivity)];nlinarith
  nlinarith [sqrt_nonneg p]
 have hsplit : ∏ p∈q.primeFactors,(3*sqrt p) =
   (∏ p∈q.primeFactors.filter (·< 11),(3*sqrt p)) *
   (∏ p∈q.primeFactors.filter (fun p=>¬p< 11),(3*sqrt p)) :=
  (prod_filter_mul_prod_filter_not q.primeFactors (·< 11) _).symm
 have hsplit_rhs : ∏ p∈q.primeFactors,((p:ℝ) - 1) =
   (∏ p∈q.primeFactors.filter (·< 11),((p:ℝ) - 1)) *
   (∏ p∈q.primeFactors.filter (fun p=>¬p< 11),((p:ℝ) - 1)) :=
  (prod_filter_mul_prod_filter_not q.primeFactors (·< 11) _).symm
 rw [hsplit,hsplit_rhs,← mul_assoc]
 refine mlm ?_ ?_ (pnnf fun p _=>by positivity) ?_
 ·
  have hsub : q.primeFactors.filter (·< 11)⊆({2,3,5,7} : Finset ℕ):=by
   intro p hp
   have hprime:=zzE (mem_filter.mp hp).1
   have hlt:=(mem_filter.mp hp).2
   interval_cases p <;> first | (exfalso;revert hprime;decide) | simp
  have hpos_small : ∀ p∈({2,3,5,7} : Finset ℕ),(0:ℝ)< (p:ℝ) - 1:=by
   intro p hp;simp only [mem_insert,mem_singleton] at hp
   rcases hp with rfl | rfl | rfl | rfl <;> norm_num
  have hge1 : ∀ p∈({2,3,5,7} : Finset ℕ),(1:ℝ)≤ 3*sqrt p/((p:ℝ) - 1):=by
   intro p hp;simp only [mem_insert,mem_singleton] at hp
   rcases hp with rfl | rfl | rfl | rfl
   · norm_num;nlinarith [sqrt_nonneg 2,sq_sqrt (show (0:ℝ)≤ 2 by norm_num)]
   · norm_num;nlinarith [sqrt_nonneg 3,sq_sqrt (show (0:ℝ)≤ 3 by norm_num)]
   · norm_num;nlinarith [sqrt_nonneg 5,sq_sqrt (show (0:ℝ)≤ 5 by norm_num)]
   · norm_num;nlinarith [sqrt_nonneg 7,sq_sqrt (show (0:ℝ)≤ 7 by norm_num)]
  have hdiv_le : ∏ p∈q.primeFactors.filter (·< 11),(3*sqrt p/((p:ℝ) - 1))≤ 25:=by
   refine (prod_le_prod_of_subset_ge_one hsub _ hge1).trans ?_
   have hprod4 : ∏ p∈({2,3,5,7} : Finset ℕ),(3*sqrt p/((p:ℝ) - 1)) =
     (27/16:ℝ)*(sqrt 2*sqrt 3*sqrt 5*sqrt 7):=by
    norm_num [prod_insert,Finset.prod_singleton];ring
   rw [hprod4]
   have hsq : (sqrt 2*sqrt 3*sqrt 5*sqrt 7)^2=210:=by
    have h2:=sq_sqrt (show (0:ℝ)≤ 2 by norm_num)
    have h3:=sq_sqrt (show (0:ℝ)≤ 3 by norm_num)
    have h5:=sq_sqrt (show (0:ℝ)≤ 5 by norm_num)
    have h7:=sq_sqrt (show (0:ℝ)≤ 7 by norm_num)
    nlinarith [mul_pow (sqrt 2*sqrt 3*sqrt 5) (sqrt 7) 2,
     mul_pow (sqrt 2*sqrt 3) (sqrt 5) 2,
     mul_pow (sqrt 2) (sqrt 3) 2]
   have hsqrt_le : sqrt 2*sqrt 3*sqrt 5*sqrt 7≤ 14.5:=by nlinarith [sqrt_nonneg 2,sqrt_nonneg 3,sqrt_nonneg 5,sqrt_nonneg 7]
   linarith
  have hden_pos : 0< ∏ p∈q.primeFactors.filter (·< 11),((p:ℝ) - 1) :=
   prod_pos fun p hp=>hpos_small p (hsub hp)
  rw [prod_div_distrib,div_le_iff₀ hden_pos] at hdiv_le
  linarith
 ·
  refine prod_le_prod (fun p _=>by positivity) fun p hp=>?_
  have hge11 : 11≤ p:=by have:=(mem_filter.mp hp).2;omega
  exact hterm_ge11 p (mem_filter.mp hp).1 hge11
 ·
  refine mnn (by norm_num) (pnnf fun p hp=>?_)
  have hprime:=zzE (mem_filter.mp hp).1
  have : (1:ℝ)≤ p:=by exact_mod_cast hprime.one_le
  linarith
lemma tpo_5 (q:ℕ) (hq : Squarefree q) :
  (3:ℝ)^q.primeFactors.card/q.totient≤ 5:=by
 have hq_pos : 0< q:=Nat.pos_of_ne_zero hq.ne_zero
 rw [div_le_iff₀ (by exact_mod_cast Nat.totient_pos.mpr hq_pos),squarefree_totient_eq_prod hq]
 have h3 : (3:ℝ)^q.primeFactors.card=∏ _p∈q.primeFactors,(3:ℝ):=by simp [prod_const]
 rw [h3]
 have hsplit : ∏ p∈q.primeFactors,(3:ℝ) =
   (∏ p∈q.primeFactors.filter (·< 5),(3:ℝ)) *
   (∏ p∈q.primeFactors.filter (fun p=>¬p< 5),(3:ℝ)) :=
  (prod_filter_mul_prod_filter_not q.primeFactors (·< 5) _).symm
 have hsplit_r : ∏ p∈q.primeFactors,((p:ℝ) - 1) =
   (∏ p∈q.primeFactors.filter (·< 5),((p:ℝ) - 1)) *
   (∏ p∈q.primeFactors.filter (fun p=>¬p< 5),((p:ℝ) - 1)) :=
  (prod_filter_mul_prod_filter_not q.primeFactors (·< 5) _).symm
 rw [hsplit,hsplit_r,← mul_assoc]
 refine mlm ?_ ?_ (pnnf fun _ _=>by norm_num) ?_
 ·
  have hsub : q.primeFactors.filter (·< 5)⊆({2,3} : Finset ℕ):=by
   intro p hp
   have hprime:=zzE (mem_filter.mp hp).1
   have hlt:=(mem_filter.mp hp).2
   interval_cases p <;> first | (exfalso;revert hprime;decide) | simp
  have hge1 : ∀ p∈({2,3} : Finset ℕ),(1:ℝ)≤ 3/((p:ℝ) - 1):=by
   intro p hp;simp only [mem_insert,mem_singleton] at hp
   rcases hp with rfl | rfl <;> norm_num
  have hdiv : ∏ p∈q.primeFactors.filter (·< 5),((3:ℝ)/((p:ℝ) - 1))≤ 5:=by
   refine (prod_le_prod_of_subset_ge_one hsub _ hge1).trans ?_
   norm_num [prod_insert,Finset.prod_singleton]
  have hden_pos : 0< ∏ p∈q.primeFactors.filter (·< 5),((p:ℝ) - 1):=by
   refine prod_pos fun p hp=>?_
   have hmem:=hsub hp
   simp only [mem_insert,mem_singleton] at hmem
   rcases hmem with rfl | rfl <;> norm_num
  rw [prod_div_distrib,div_le_iff₀ hden_pos] at hdiv
  linarith
 ·
  refine prod_le_prod (fun _ _=>by norm_num) fun p hp=>?_
  have hge5 : 5≤ p:=by have:=(mem_filter.mp hp).2;omega
  have : (5:ℝ)≤ p:=by exact_mod_cast hge5
  linarith
 ·
  refine mnn (by norm_num) (pnnf fun p hp=>?_)
  have hprime:=zzE (mem_filter.mp hp).1
  have : (1:ℝ)≤ p:=by exact_mod_cast hprime.one_le
  linarith
lemma sum_le_euler_prod (P : Finset ℕ) (hP : ∀ p∈P,p.Prime) (E:ℕ)
  (f : ℕ→ℝ) (hf0 : ∀ n,0≤ f n) (hf1 : f 1=1)
  (hfmul : ∀ a b,a.Coprime b→f (a*b)≤ f a*f b)
  (S : Finset ℕ)
  (hS : ∀ n∈S,0< n∧(∀ p∈n.primeFactors,p∈P)∧(∀ p∈P,n.factorization p≤ E)) :
  ∑ n∈S,f n≤ ∏ p∈P,∑ e∈range (E+1),f (p^e):=by
 induction P using Finset.induction_on generalizing S with
 | empty =>
  have hS1 : S⊆{1}:=by
   intro n hn
   have ⟨hpos,hpf,_⟩:=hS n hn
   rw [mem_singleton]
   by_contra hne
   obtain ⟨p,hp,hdvd⟩:=Nat.exists_prime_and_dvd hne
   have : p∈n.primeFactors:=Nat.mem_primeFactors.mpr ⟨hp,hdvd,hpos.ne'⟩
   exact notMem_empty p (hpf p this)
  refine (slss hS1 (fun _ _ _=>hf0 _)).trans ?_
  simp [hf1]
 | @insert p Q hpQ ih =>
  have hp : p.Prime:=hP p (mem_insert_self p Q)
  have hQ : ∀ q∈Q,q.Prime:=fun q hq=>hP q (mem_insert_of_mem hq)
  rw [prod_insert hpQ]
  let S_e (e:ℕ) : Finset ℕ:=(S.filter (fun n=>n.factorization p=e)).image (fun n=>n/p^e)
  have hpart : ∑ n∈S,f n ≤
    ∑ e∈range (E+1),f (p^e)*∑ m∈S_e e,f m:=by
   have hfib : ∑ n∈S,f n =
     ∑ e∈range (E+1),∑ n∈S.filter (fun n=>n.factorization p=e),f n:=by
    rw [← sum_fiberwise_of_maps_to (g:=fun n=>n.factorization p)]
    intro n hn
    exact mem_range.mpr (Nat.lt_succ_of_le ((hS n hn).2.2 p (mem_insert_self p Q)))
   rw [hfib]
   refine sls fun e _=>?_
   rw [mul_sum]
   have hinj : Set.InjOn (fun n=>n/p^e) (S.filter (fun n=>n.factorization p=e) : Set ℕ):=by
    intro a ha b hb hab
    simp only [mem_coe,mem_filter] at ha hb
    dsimp only at hab
    have ha_pos:=(hS a ha.1).1
    have hb_pos:=(hS b hb.1).1
    have hda : p^e ∣ a:=(hp.pow_dvd_iff_le_factorization ha_pos.ne').mpr (by omega)
    have hdb : p^e ∣ b:=(hp.pow_dvd_iff_le_factorization hb_pos.ne').mpr (by omega)
    calc a=p^e*(a/p^e):=(Nat.mul_div_cancel' hda).symm
      _ = p^e*(b/p^e):=by rw [hab]
      _ = b:=Nat.mul_div_cancel' hdb
   rw [sum_image (fun a ha b hb h=>hinj ha hb h)]
   refine sls fun n hn=>?_
   have hnS:=(mem_filter.mp hn).1
   have hne:=(mem_filter.mp hn).2
   have hpos:=(hS n hnS).1
   have hdvd : p^e ∣ n:=(hp.pow_dvd_iff_le_factorization hpos.ne').mpr (by omega)
   have hcop : (p^e).Coprime (n/p^e):=by
    refine Nat.Coprime.pow_left e (hp.coprime_iff_not_dvd.mpr ?_)
    intro hd
    have hmul : p^(e+1) ∣ n:=by
     rw [pow_succ,← Nat.mul_div_cancel' hdvd]
     exact mul_dvd_mul_left (p^e) hd
    have hle:=(hp.pow_dvd_iff_le_factorization hpos.ne').mp hmul
    omega
   have heq : n=p^e*(n/p^e):=(Nat.mul_div_cancel' hdvd).symm
   conv_lhs=>rw [heq]
   exact hfmul (p^e) (n/p^e) hcop
  refine hpart.trans ?_
  rw [sum_mul]
  refine sls fun e _=>?_
  refine mlml ?_ (hf0 (p^e))
  refine ih hQ (S_e e) ?_
  intro m hm
  obtain ⟨n,hn,rfl⟩:=mem_image.mp hm
  have hnS:=(mem_filter.mp hn).1
  have hne:=(mem_filter.mp hn).2
  have ⟨hn_pos,hpf,hexp⟩:=hS n hnS
  have hdvd : p^e ∣ n:=(hp.pow_dvd_iff_le_factorization hn_pos.ne').mpr (by omega)
  have hm_pos : 0< n/p^e:=Nat.div_pos (Nat.le_of_dvd hn_pos hdvd) (pow_pos hp.pos e)
  have hndvd_p : ¬ p ∣ n/p^e:=by
   intro hd
   have hmul : p^(e+1) ∣ n:=by
    rw [pow_succ,← Nat.mul_div_cancel' hdvd]
    exact mul_dvd_mul_left (p^e) hd
   have hle:=(hp.pow_dvd_iff_le_factorization hn_pos.ne').mp hmul
   omega
  refine ⟨hm_pos,?_,?_⟩
  ·
   intro q hq
   have hqprime:=zzE hq
   have hqdvd : q ∣ n:=(Nat.dvd_of_mem_primeFactors hq).trans (Nat.div_dvd_of_dvd hdvd)
   have hqmem : q∈insert p Q:=hpf q (Nat.mem_primeFactors.mpr ⟨hqprime,hqdvd,hn_pos.ne'⟩)
   rcases mem_insert.mp hqmem with rfl | hqQ
   · exact absurd (Nat.dvd_of_mem_primeFactors hq) hndvd_p
   · exact hqQ
  ·
   intro q hqQ
   have hfact_le : (n/p^e).factorization q≤ n.factorization q :=
    (Nat.factorization_le_iff_dvd hm_pos.ne' hn_pos.ne').mpr (Nat.div_dvd_of_dvd hdvd) q
   exact hfact_le.trans (hexp q (mem_insert_of_mem hqQ))
lemma sq_norm_eq_mul_conj (z:ℂ) : ((‖z‖^2:ℝ):ℂ)=z*starRingEnd ℂ z:=by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,ofReal_pow]
noncomputable def eC (t:ℝ):ℂ:=
 Complex.exp (2*pi*Complex.I*t)
lemma eC0 : eC 0=1:=by simp [eC]
lemma eCa (x y:ℝ) : eC (x+y)=eC x*eC y:=by simp only [eC,ofReal_add,mul_add,Complex.exp_add]
lemma eCj (x:ℝ) : starRingEnd ℂ (eC x)=eC (-x):=by
 simp only [eC,Complex.ofReal_neg,mul_neg]
 rw [← Complex.exp_conj]
 congr 1
 simp [Complex.conj_I,conj_ofReal,map_ofNat]
lemma neC (t:ℝ) : ‖eC t‖=1:=by
 simp only [eC]
 have : (2*pi*Complex.I*(t:ℂ))=((2*pi*t:ℝ):ℂ)*Complex.I:=by push_cast;ring
 rw [this,Complex.norm_exp_ofReal_mul_I]
lemma eCi (k:ℤ) : eC (k:ℝ)=1:=by
 simp only [eC]
 have : (2*pi*Complex.I*((k:ℝ):ℂ))=(k:ℤ)*(2*pi*Complex.I):=by push_cast;ring
 rw [this,Complex.exp_int_mul_two_pi_mul_I]
lemma eCai (t:ℝ) (k:ℤ) : eC (t+k)=eC t:=by rw [eCa,eCi,mul_one]
lemma eCnm (n:ℕ) (t:ℝ) : eC (n*t)=(eC t)^n:=by
 induction n with
 | zero=>simp [eC0]
 | succ k ih =>
  push_cast
  rw [add_mul,one_mul,eCa,ih,pow_succ]
noncomputable def dI (t:ℝ):ℝ:= |t - round t|
lemma dI_nn (t:ℝ) : 0≤ dI t:=ann _
lemma dI_h (t:ℝ) : dI t≤ 1/2:=abs_sub_round t
lemma dI_asi (t:ℝ) (k:ℤ) : dI t≤ |t - k| := by
 unfold dI
 rcases eq_or_ne (round t) k with h | hne
 · rw [h]
 ·
  have hge1 : (1:ℝ)≤ |((round t - k:ℤ):ℝ)| := by
   have : 1≤ |round t - k| := Int.one_le_abs (sub_ne_zero.mpr hne)
   exact_mod_cast this
  have hhalf : |t - round t| ≤ 1/2:=abs_sub_round t
  have htri : |((round t - k:ℤ):ℝ)| ≤ |t - round t| + |t - k| := by
   have : ((round t - k:ℤ):ℝ)=(t - k) - (t - round t):=by push_cast;ring
   rw [this]
   calc |(t - k) - (t - round t)| ≤ |t - k| + |t - round t| := abs_sub _ _
     _ = |t - round t| + |t - k| := add_comm _ _
  linarith
lemma dI_ai (t:ℝ) (k:ℤ) : dI (t+k)=dI t:=by
 unfold dI
 rw [round_add_intCast]
 push_cast
 ring_nf
lemma dI_neg (t:ℝ) : dI (-t)=dI t:=by
 refine le_antisymm ?_ ?_
 ·
  calc dI (-t)≤ |-t - (-(round t):ℤ)| := dI_asi (-t) (-round t)
    _ = |-(t - round t)| := by push_cast;ring_nf
    _ = dI t:=abs_neg _
 ·
  calc dI t≤ |t - (-(round (-t)):ℤ)| := dI_asi t (-round (-t))
    _ = |-(-t - round (-t))| := by push_cast;ring_nf
    _ = dI (-t):=abs_neg _
lemma dI_eqh {t : ℝ} (ht : |t| ≤ 1/2) : dI t = |t| := by
 refine le_antisymm (by simpa using dI_asi t 0) ?_
 unfold dI
 rcases eq_or_ne (round t) 0 with h0 | hne
 · simp [h0]
 ·
  have hge1 : (1:ℝ)≤ |(round t:ℝ)| := by
   have : 1≤ |round t| := Int.one_le_abs hne
   exact_mod_cast this
  have htri : |(round t:ℝ)| - |t| ≤ |t - round t| := by
   have:=abs_sub_abs_le_abs_sub (round t:ℝ) t
   rw [abs_sub_comm] at this
   exact this
  linarith
lemma dI_al (x y:ℝ) : dI (x+y)≤ dI x+dI y:=by
 calc dI (x+y)≤ |(x+y) - (round x+round y:ℤ)| :=
       dI_asi (x+y) (round x+round y)
   _ = |(x - round x)+(y - round y)| := by push_cast;ring_nf
   _ ≤ |x - round x| + |y - round y| := abs_add_le _ _
lemma norm_eChar_sub_one (x:ℝ) : ‖eC x - 1‖=2 * |Real.sin (pi*x)| := by
 have h1 : eC x - 1=eC (x/2)*(eC (x/2) - eC (-(x/2))):=by
  rw [mul_sub,← eCa,← eCa]
  have ha : x/2+x/2=x:=by ring
  have hb : x/2+-(x/2)=0:=by ring
  rw [ha,hb,eC0]
 rw [h1,norm_mul,neC,one_mul]
 have h2 : eC (x/2) - eC (-(x/2))=2*Complex.I*Real.sin (pi*x):=by
  have hsin : (Real.sin (pi*x):ℂ) =
    (Complex.exp ((pi*x:ℂ)*Complex.I) -
     Complex.exp (-((pi*x:ℂ)*Complex.I)))/(2*Complex.I):=by
   rw [Complex.ofReal_sin,Complex.sin]
   have harg : -(((pi*x:ℝ):ℂ)*Complex.I)=-((pi*x:ℝ):ℂ)*Complex.I:=by ring
   push_cast at harg ⊢
   rw [← harg]
   have hI : Complex.I^2=-1:=Complex.I_sq
   have h2I : (2:ℂ)*Complex.I≠0:=by simp [Complex.I_ne_zero]
   field_simp
   linear_combination (Complex.exp (-(↑pi*↑x*Complex.I)) -
    Complex.exp (↑pi*↑x*Complex.I))*hI
  rw [hsin]
  have ha1 : eC (x/2)=Complex.exp ((pi*x:ℂ)*Complex.I):=by simp only [eC];congr 1;push_cast;ring
  have ha2 : eC (-(x/2))=Complex.exp (-((pi*x:ℂ)*Complex.I)):=by simp only [eC];congr 1;push_cast;ring
  rw [ha1,ha2]
  have h2I : (2:ℂ)*Complex.I≠0:=by simp [Complex.I_ne_zero]
  field_simp
 rw [h2,norm_mul,norm_mul,Complex.norm_ofNat,Complex.norm_I,mul_one,norm_real,
  Real.norm_eq_abs]
lemma abs_sin_eq_abs_sin_abs (x:ℝ) : |Real.sin x| = abs (Real.sin |x|):=by
 rcases le_total 0 x with h | h
 · rw [abs_of_nonneg h]
 · rw [abs_of_nonpos h,Real.sin_neg,abs_neg]
lemma four_mul_distInt_le_norm_eChar_sub_one (t:ℝ) : 4*dI t≤ ‖eC t - 1‖:=by
 set u:=t - round t
 have hu_le : |u| ≤ 1/2:=abs_sub_round t
 have he : eC t=eC u:=by
  have : t=u+(round t:ℤ):=by ring
  rw [this,eCai]
 rw [he,norm_eChar_sub_one]
 have hpiu : |pi*u| ≤ pi/2:=by
  rw [abs_mul,abs_of_pos pi_pos]
  nlinarith [pi_pos]
 have hsin : 2/pi * |pi*u| ≤ |Real.sin (pi*u)| := by
  rw [abs_sin_eq_abs_sin_abs]
  have hsin_nonneg : 0≤ Real.sin |pi*u| :=
   Real.sin_nonneg_of_nonneg_of_le_pi (ann _) (by linarith [pi_pos])
  rw [abs_of_nonneg hsin_nonneg]
  exact Real.mul_le_sin (ann _) hpiu
 rw [abs_mul,abs_of_pos pi_pos] at hsin
 have hpi_ne : pi≠0:=pi_pos.ne'
 have : 2 * |u| ≤ |Real.sin (pi*u)| := by
  have heq : 2/pi*(pi * |u|)=2 * |u| := by field_simp
  linarith
 change 4 * |u| ≤ 2 * |Real.sin (pi*u)|
 linarith
lemma norm_sum_eChar_range_le (a:ℤ) (L:ℕ) (t:ℝ) (ht : 0< dI t) :
  ‖∑ k∈range L,eC ((a+k:ℤ)*t)‖≤ 1/(2*dI t):=by
 have hne : eC t≠1:=by
  intro h
  have:=four_mul_distInt_le_norm_eChar_sub_one t
  rw [h,sub_self,norm_zero] at this
  linarith
 have hfact : ∑ k∈range L,eC ((a+k:ℤ)*t) =
   eC (a*t)*∑ k∈range L,(eC t)^k:=by
  rw [mul_sum]
  refine scong rfl fun k _=>?_
  push_cast
  rw [add_mul,eCa,eCnm]
 rw [hfact,norm_mul,neC,one_mul,geom_sum_eq hne,norm_div]
 have hnum : ‖(eC t)^L - 1‖≤ 2:=by
  calc ‖(eC t)^L - 1‖≤ ‖(eC t)^L‖+‖(1:ℂ)‖:=norm_sub_le _ _
    _ = 1^L+1:=by rw [norm_pow,neC,norm_one]
    _ = 2:=by norm_num
 have hden:=four_mul_distInt_le_norm_eChar_sub_one t
 calc ‖(eC t)^L - 1‖/‖eC t - 1‖
     ≤ 2/(4*dI t):=div_le_div₀ (by norm_num) hnum (by positivity) hden
   _ = 1/(2*dI t):=by ring
lemma sum_eChar_div_nat (q:ℕ) (hq : 0< q) (n:ℤ) :
  ∑ a∈range q,eC ((a:ℝ)*n/q)=if (q:ℤ) ∣ n then (q:ℂ) else 0:=by
 split_ifs with hd
 ·
  obtain ⟨m,rfl⟩:=hd
  have hterm : ∀ a∈range q,eC ((a:ℝ)*((q:ℤ)*m:ℤ)/q)=1:=by
   intro a _
   have hqne : (q:ℝ)≠0:=by positivity
   have heq : (a:ℝ)*(((q:ℤ)*m:ℤ):ℝ)/q=((a*m:ℤ):ℝ):=by push_cast;field_simp
   rw [heq,eCi]
  rw [scong rfl hterm]
  simp
 ·
  have hne : eC ((n:ℝ)/q)≠1:=by
   intro h1
   have h0:=four_mul_distInt_le_norm_eChar_sub_one ((n:ℝ)/q)
   rw [h1,sub_self,norm_zero] at h0
   have hd0 : dI ((n:ℝ)/q)=0:=le_antisymm (by linarith) (dI_nn _)
   unfold dI at hd0
   rw [abs_eq_zero,sub_eq_zero] at hd0
   have hqne : (q:ℝ)≠0:=by positivity
   have hmul : (n:ℝ)=((round ((n:ℝ)/q)*(q:ℤ):ℤ):ℝ):=by
    push_cast
    exact (div_eq_iff hqne).mp hd0
   have hint : n=round ((n:ℝ)/q)*(q:ℤ):=by exact_mod_cast hmul
   exact hd ⟨round ((n:ℝ)/q),by linarith⟩
  have hrew : ∑ a∈range q,eC ((a:ℝ)*n/q) =
    ∑ a∈range q,(eC ((n:ℝ)/q))^a:=by
   refine scong rfl fun a _=>?_
   rw [← eCnm]
   congr 1;ring
  rw [hrew,geom_sum_eq hne]
  have hpow : (eC ((n:ℝ)/q))^q=1:=by
   rw [← eCnm]
   have hqne : (q:ℝ)≠0:=by positivity
   have : (q:ℝ)*((n:ℝ)/q)=(n:ℝ):=by field_simp
   rw [this,eCi]
  rw [hpow,sub_self,zero_div]
noncomputable def fK (H:ℕ) (t:ℝ):ℝ:=
 if H=0 then 0 else (1/(H:ℝ))*‖∑ k∈range H,eC ((k:ℝ)*t)‖^2
lemma fejerK_nonneg (H:ℕ) (t:ℝ) : 0≤ fK H t:=by
 unfold fK
 split_ifs <;> positivity
lemma fejerK_zero (H:ℕ) (hH : 0< H) : fK H 0=H:=by
 unfold fK
 rw [if_neg hH.ne']
 have hsum : ∑ k∈range H,eC ((k:ℝ)*0)=(H:ℂ):=by simp [eC0]
 rw [hsum,Complex.norm_natCast]
 have hH' : (H:ℝ)≠0:=by positivity
 field_simp
lemma fejerK_le_inv_distInt_sq (H:ℕ) (hH : 0< H) (t:ℝ) (ht : 0< dI t) :
  fK H t≤ 1/(4*(H:ℝ)*(dI t)^2):=by
 unfold fK
 rw [if_neg hH.ne']
 have hgeom : ‖∑ k∈range H,eC ((k:ℝ)*t)‖≤ 1/(2*dI t):=by simpa using norm_sum_eChar_range_le 0 H t ht
 have hsq : ‖∑ k∈range H,eC ((k:ℝ)*t)‖^2≤ (1/(2*dI t))^2 :=
  sq_le_sq' (by linarith [nrmnn (∑ k∈range H,eC ((k:ℝ)*t))]) hgeom
 calc (1/(H:ℝ))*‖∑ k∈range H,eC ((k:ℝ)*t)‖^2
     ≤ (1/(H:ℝ))*(1/(2*dI t))^2:=mlml hsq (by positivity)
   _ = 1/(4*(H:ℝ)*(dI t)^2):=by ring
lemma fejerK_eq_sum (H:ℕ) (hH : 0< H) (t:ℝ) :
  (fK H t:ℂ)=∑ h∈Finset.Ioo (-(H:ℤ)) (H:ℤ),
   ((1 - |(h:ℝ)| / (H:ℝ):ℝ):ℂ)*eC ((h:ℝ)*t):=by
 have hHne : (H:ℝ)≠0:=by positivity
 have hnorm_sq : ((‖∑ k∈range H,eC ((k:ℝ)*t)‖^2:ℝ):ℂ) =
   ∑ a∈range H,∑ b∈range H,eC (((a:ℤ) - (b:ℤ):ℤ)*t):=by
  rw [sq_norm_eq_mul_conj]
  rw [map_sum,sum_mul]
  refine scong rfl fun a _=>?_
  rw [mul_sum]
  refine scong rfl fun b _=>?_
  rw [eCj,← eCa]
  congr 1;push_cast;ring
 unfold fK
 rw [if_neg hH.ne',ofReal_mul,hnorm_sq]
 rw [← Finset.sum_product']
 have hmap : ∀ p∈range H ×ˢ range H,
   ((p.1:ℤ) - (p.2:ℤ))∈Finset.Ioo (-(H:ℤ)) (H:ℤ):=by
  intro ⟨a,b⟩ hp
  simp only [mem_product,mem_range,mem_Ioo] at hp ⊢
  omega
 rw [← sum_fiberwise_of_maps_to hmap]
 rw [mul_sum]
 refine scong rfl fun h hh=>?_
 have hfib_eq : ∑ p∈(range H ×ˢ range H).filter (fun p=>(p.1:ℤ) - (p.2:ℤ)=h),
   eC (((p.1:ℤ) - (p.2:ℤ):ℤ)*t) =
   (((range H ×ˢ range H).filter (fun p=>(p.1:ℤ) - (p.2:ℤ)=h)).card:ℂ) *
   eC ((h:ℝ)*t):=by
  rw [scong rfl (fun p hp=>by
   have:=(mem_filter.mp hp).2
   rw [this])]
  simp [sum_const]
 rw [hfib_eq,← mul_assoc]
 congr 1
 have hcard : (((range H ×ˢ range H).filter
   (fun p=>(p.1:ℤ) - (p.2:ℤ)=h)).card:ℝ)=(H:ℝ) - |(h:ℝ)| := by
  have hh1:=(mem_Ioo.mp hh).1
  have hh2:=(mem_Ioo.mp hh).2
  by_cases h0 : 0≤ h
  ·
   lift h to ℕ using h0
   have hlt : h< H:=by exact_mod_cast hh2
   have heq_set : (range H ×ˢ range H).filter (fun p=>(p.1:ℤ) - (p.2:ℤ)=h) =
     (range (H - h)).image (fun b=>(b+h,b)):=by
    ext ⟨a,b⟩
    simp only [mem_filter,mem_product,mem_range,mem_image]
    constructor
    ·
     rintro ⟨⟨ha,hb⟩,hab⟩
     exact ⟨b,by omega,Prod.ext (by omega) (by omega)⟩
    ·
     rintro ⟨b',hb',hpair⟩
     injection hpair with h1 h2
     subst h1 h2
     exact ⟨⟨by omega,by omega⟩,by omega⟩
   rw [heq_set,card_image_of_injective _ (fun x y hxy=>by injection hxy)]
   rw [card_range]
   simp only [Int.cast_natCast,abs_of_nonneg (ncnn (α:=ℝ) h)]
   exact_mod_cast Nat.cast_sub hlt.le
  ·
   push Not at h0
   have hneg : 0≤ -h:=by omega
   lift (-h) to ℕ using hneg with k hk
   have hkeq : h=-(k:ℤ):=by omega
   have hlt : k< H:=by omega
   have heq_set : (range H ×ˢ range H).filter (fun p=>(p.1:ℤ) - (p.2:ℤ)=h) =
     (range (H - k)).image (fun a=>(a,a+k)):=by
    ext ⟨a,b⟩
    simp only [mem_filter,mem_product,mem_range,mem_image]
    constructor
    ·
     rintro ⟨⟨ha,hb⟩,hab⟩
     exact ⟨a,by omega,Prod.ext (by omega) (by omega)⟩
    ·
     rintro ⟨a',ha',hpair⟩
     injection hpair with h1 h2
     subst h1 h2
     exact ⟨⟨by omega,by omega⟩,by omega⟩
   rw [heq_set,card_image_of_injective _ (fun x y hxy=>by injection hxy)]
   rw [card_range,hkeq]
   simp only [Int.cast_neg,Int.cast_natCast,abs_neg,abs_of_nonneg (ncnn (α:=ℝ) k)]
   exact_mod_cast Nat.cast_sub hlt.le
 have hcardC : (((range H ×ˢ range H).filter
   (fun p=>(p.1:ℤ) - (p.2:ℤ)=h)).card:ℂ)=(((H:ℝ) - |(h:ℝ)|:ℝ):ℂ):=by
  exact_mod_cast hcard
 rw [hcardC]
 have hHneC : (H:ℂ)≠0:=by exact_mod_cast hHne
 push_cast
 field_simp
lemma fejerK_ge_of_distInt_le (H:ℕ) (hH : 0< H) (t:ℝ)
  (ht : dI t≤ 1/(2*(H:ℝ))) : (H:ℝ)/3≤ fK H t:=by
 have hH_pos : (0:ℝ)< H:=by positivity
 set u:=t - round t
 have hu_le : |u| ≤ 1/(2*(H:ℝ)):=ht
 have he : fK H t=fK H u:=by
  unfold fK
  split_ifs with h0
  · rfl
  ·
   congr 3
   refine scong rfl fun k _=>?_
   have hkt : (k:ℝ)*t=(k:ℝ)*u+(((k:ℤ)*round t:ℤ):ℝ):=by simp only [u];push_cast;ring
   rw [hkt,eCai]
 rw [he]
 by_cases hu0 : u=0
 · rw [hu0,fejerK_zero H hH];linarith
 have hne : eC u≠1:=by
  intro h1
  have:=four_mul_distInt_le_norm_eChar_sub_one u
  rw [h1,sub_self,norm_zero] at this
  have hu_half : |u| ≤ 1/2:=hu_le.trans (by
   have : (1:ℝ)≤ H:=by exact_mod_cast hH
   rw [div_le_div_iff₀ (by positivity) (by norm_num)];linarith)
  rw [dI_eqh hu_half] at this
  exact hu0 (abs_eq_zero.mp (le_antisymm (by linarith) (ann u)))
 have hsum_eq : ‖∑ k∈range H,eC ((k:ℝ)*u)‖ =
   |Real.sin (pi*H*u)| / |Real.sin (pi*u)| := by
  have h1 : ∑ k∈range H,eC ((k:ℝ)*u) =
    ∑ k∈range H,(eC u)^k :=
   scong rfl fun k _=>eCnm k u
  rw [h1,geom_sum_eq hne,norm_div,← eCnm,norm_eChar_sub_one ((H:ℝ)*u),
   norm_eChar_sub_one u]
  have harg : pi*((H:ℝ)*u)=pi*H*u:=by ring
  rw [harg]
  ring
 unfold fK
 rw [if_neg hH.ne',hsum_eq]
 have hpiHu : |pi*H*u| ≤ pi/2:=by
  rw [abs_mul,abs_mul,abs_of_pos pi_pos,abs_of_pos hH_pos]
  calc pi*H * |u| ≤ pi*H*(1/(2*H)) :=
        mlml hu_le (by positivity)
    _ = pi/2:=by field_simp
 have hsin_num : 2*(H:ℝ) * |u| ≤ |Real.sin (pi*H*u)| := by
  rw [abs_sin_eq_abs_sin_abs]
  have hnn : 0≤ Real.sin |pi*H*u| :=
   Real.sin_nonneg_of_nonneg_of_le_pi (ann _) (by linarith [pi_pos])
  rw [abs_of_nonneg hnn]
  have hmul:=Real.mul_le_sin (ann _) hpiHu
  rw [abs_mul,abs_mul,abs_of_pos pi_pos,abs_of_pos hH_pos] at hmul ⊢
  have hpi_ne : pi≠0:=pi_pos.ne'
  have heq : 2/pi*(pi*H * |u|)=2*H * |u| := by field_simp
  linarith
 have hsin_den : |Real.sin (pi*u)| ≤ pi * |u| := by
  have:=Real.abs_sin_le_abs (x:=pi*u)
  rwa [abs_mul,abs_of_pos pi_pos] at this
 have hsin_den_pos : 0< |Real.sin (pi*u)| := by
  rw [abs_pos]
  have hpiu_pos : 0< |pi*u| := by
   rw [abs_mul,abs_of_pos pi_pos]
   exact mul_pos pi_pos (abs_pos.mpr hu0)
  have hpiu_lt : |pi*u| < pi:=by
   rw [abs_mul,abs_of_pos pi_pos]
   have h1 : |u| ≤ 1/2:=hu_le.trans (by
    have : (1:ℝ)≤ H:=by exact_mod_cast hH
    rw [div_le_div_iff₀ (by positivity) (by norm_num)];linarith)
   nlinarith [pi_pos]
  intro h0
  have hsp:=Real.sin_pos_of_pos_of_lt_pi hpiu_pos hpiu_lt
  have habs : abs (Real.sin |pi*u|)=0:=by rw [← abs_sin_eq_abs_sin_abs,h0,abs_zero]
  rw [abs_of_pos hsp] at habs
  linarith
 have hratio : 2*(H:ℝ)/pi≤ |Real.sin (pi*H*u)| / |Real.sin (pi*u)| := by
  have hu_pos : 0< |u| := abs_pos.mpr hu0
  calc 2*(H:ℝ)/pi=(2*(H:ℝ) * |u|)/(pi * |u|):=by field_simp
    _ ≤ |Real.sin (pi*H*u)| / |Real.sin (pi*u)| :=
        div_le_div₀ (by positivity) hsin_num hsin_den_pos hsin_den
 have hpos_lhs : 0≤ 2*(H:ℝ)/pi:=by positivity
 have hsq : (2*(H:ℝ)/pi)^2 ≤
   (|Real.sin (pi*H*u)| / |Real.sin (pi*u)|)^2 :=
  sq_le_sq' (by linarith) hratio
 have hpi_lt : pi< 3.2:=lt_trans Real.pi_lt_d2 (by norm_num)
 have h4pi : (1:ℝ)/3≤ 4/pi^2:=by
  rw [div_le_div_iff₀ (by norm_num) (sq_pos_of_pos pi_pos)]
  nlinarith [pi_pos]
 calc (H:ℝ)/3=(H:ℝ)*(1/3):=by ring
   _ ≤ (H:ℝ)*(4/pi^2):=mlml h4pi hH_pos.le
   _ = (1/(H:ℝ))*(2*(H:ℝ)/pi)^2:=by field_simp;ring
   _ ≤ (1/(H:ℝ))*(|Real.sin (pi*H*u)| / |Real.sin (pi*u)|)^2 :=
       mlml hsq (by positivity)
lemma one_le_fejerK_of_distInt_le {δ : ℝ} (hδ0 : 0< δ) (hδ1 : δ≤ 1/4) (t:ℝ)
  (ht : dI t≤ δ) : 1≤ 12*δ*fK ⌊1/(2*δ)⌋₊ t:=by
 set H:=⌊1/(2*δ)⌋₊
 have h2le : (2:ℝ)≤ 1/(2*δ):=by rw [le_div_iff₀ (by positivity)];linarith
 have hH2 : 2≤ H:=Nat.le_floor h2le
 have hH_pos : 0< H:=by omega
 have hH_le : (H:ℝ)≤ 1/(2*δ):=Nat.floor_le (by positivity)
 have hH_ge : 1/(4*δ)≤ (H:ℝ):=by
  have hlt:=Nat.lt_floor_add_one (1/(2*δ))
  have h1 : 1≤ 1/(4*δ):=by rw [le_div_iff₀ (by positivity)];linarith
  have hsub : 1/(2*δ) - 1/(4*δ)=1/(4*δ):=by field_simp;ring
  linarith
 have htH : dI t≤ 1/(2*(H:ℝ)):=by
  refine ht.trans ?_
  rw [le_div_iff₀ (by positivity)]
  have : 2*δ*(H:ℝ)≤ 1:=by
   have:=mlml hH_le (show (0:ℝ)≤ 2*δ by positivity)
   have hne : (2*δ)≠0:=by positivity
   rwa [mul_one_div_cancel hne] at this
  linarith
 have hfejer:=fejerK_ge_of_distInt_le H hH_pos t htH
 calc (1:ℝ)=12*δ*(1/(4*δ)/3):=by field_simp;ring
   _ ≤ 12*δ*((H:ℝ)/3):=by gcongr
   _ ≤ 12*δ*fK H t:=mlml hfejer (by positivity)
lemma min_one_inv_sq_le_dyadic_fejerK (N:ℕ) (hN : 1≤ N) (t:ℝ) :
  min (1:ℝ) (if dI t=0 then 1 else 1/((N:ℝ)*dI t)^2) ≤
   48*∑ j∈range (zzC 2 N+2),
    (4:ℝ)⁻¹^j*(fK (max 1 (N/2^j)) t/(max 1 (N/2^j):ℕ)):=by
 have hterm_nn : ∀ j,0≤ (4:ℝ)⁻¹^j*(fK (max 1 (N/2^j)) t/(max 1 (N/2^j):ℕ)) :=
  fun j=>mnn (by positivity) (dnn (fejerK_nonneg _ _) (by positivity))
 by_cases ht0 : dI t≤ 1/(2*(N:ℝ))
 ·
  have hmem : 0∈range (zzC 2 N+2):=mem_range.mpr (by omega)
  have h0 : max 1 (N/2^0)=N:=by simp [max_eq_right hN]
  have hfj:=fejerK_ge_of_distInt_le N hN t ht0
  have hsingle : (1:ℝ)/3 ≤
    (4:ℝ)⁻¹^0*(fK (max 1 (N/2^0)) t/(max 1 (N/2^0):ℕ)):=by
   rw [h0,pow_zero,one_mul,le_div_iff₀ (by positivity)]
   linarith
  have hsum:=single_le_sum (fun j _=>hterm_nn j) hmem
  calc min (1:ℝ) (if dI t=0 then 1 else 1/((N:ℝ)*dI t)^2)
      ≤ 1:=min_le_left _ _
    _ ≤ 48*(1/3):=by norm_num
    _ ≤ 48*_:=mlml (hsingle.trans hsum) (by norm_num)
 ·
  push Not at ht0
  have hd_pos : 0< dI t:=lt_trans (by positivity) ht0
  have hd_half : dI t≤ 1/2:=dI_h t
  set m:=⌊2*(N:ℝ)*dI t⌋₊
  have hm1 : 1≤ m:=Nat.le_floor (by
   have : (1:ℝ)< 2*(N:ℝ)*dI t:=by rwa [div_lt_iff₀ (by positivity),mul_comm] at ht0
   push_cast;linarith)
  have hm_le_N : m≤ N:=by
   refine Nat.floor_le_of_le ?_
   have : 2*(N:ℝ)*dI t≤ N:=by nlinarith
   exact this
  set j:=zzC 2 m+1
  have hj_mem : j∈range (zzC 2 N+2):=by
   rw [mem_range]
   have : zzC 2 m≤ zzC 2 N:=Nat.log_mono_right hm_le_N
   omega
  have h2j_le : 2^(j - 1)≤ m:=by
   simp only [j,Nat.add_sub_cancel]
   exact Nat.pow_log_le_self 2 (by omega)
  have hm_lt_2j : m< 2^j:=Nat.lt_pow_succ_log_self (by norm_num) m
  have h2j_gt : 2*(N:ℝ)*dI t< (2^j:ℕ):=by
   have h1 : 2*(N:ℝ)*dI t< (m:ℝ)+1:=Nat.lt_floor_add_one _
   have h2 : m+1≤ 2^j:=hm_lt_2j
   have h3 : (m:ℝ)+1≤ (2^j:ℕ):=by exact_mod_cast h2
   linarith
  have h2jm1_le : (2^(j - 1):ℕ)≤ 2*(N:ℝ)*dI t:=by
   have h1 : (2^(j - 1):ℕ)≤ (m:ℝ):=by exact_mod_cast h2j_le
   exact h1.trans (Nat.floor_le (by positivity))
  set Nj:=max 1 (N/2^j)
  have hNj_pos : 0< Nj:=Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hdist_Nj : dI t≤ 1/(2*(Nj:ℝ)):=by
   by_cases hdiv : N/2^j=0
   ·
    have : Nj=1:=by simp [Nj,hdiv]
    rw [this];simpa using hd_half
   ·
    have hNj_eq : Nj=N/2^j:=max_eq_right (Nat.pos_of_ne_zero hdiv)
    rw [hNj_eq,le_div_iff₀ (by positivity)]
    have hle : (N/2^j:ℕ)*(2^j:ℕ)≤ N:=Nat.div_mul_le_self N (2^j)
    have hleR : ((N/2^j:ℕ):ℝ)*(2^j:ℕ)≤ N:=by exact_mod_cast hle
    have h2j_pos : (0:ℝ)< (2^j:ℕ):=by positivity
    nlinarith
  have hfj:=fejerK_ge_of_distInt_le Nj hNj_pos t hdist_Nj
  have hsingle : (1/3:ℝ)*(4:ℝ)⁻¹^j ≤
    (4:ℝ)⁻¹^j*(fK Nj t/(Nj:ℝ)):=by
   rw [mul_comm (1/3:ℝ)]
   refine mlml ?_ (by positivity)
   rw [le_div_iff₀ (by positivity)]
   linarith
  have hsum:=single_le_sum (fun i _=>hterm_nn i) hj_mem
  have h4j : 1/((N:ℝ)*dI t)^2≤ 16*(4:ℝ)⁻¹^j:=by
   have hpow : (2^j:ℝ)=2*((2^(j - 1):ℕ):ℝ):=by
    have hj1 : j=j - 1+1:=by omega
    conv_lhs=>rw [hj1,pow_succ']
    push_cast;ring
   have hlow : (2^j:ℝ)/4≤ (N:ℝ)*dI t:=by linarith
   have hsq : ((2^j:ℝ)/4)^2≤ ((N:ℝ)*dI t)^2 :=
    sq_le_sq' (by linarith [mul_pos (show (0:ℝ)< N by positivity) hd_pos]) hlow
   calc 1/((N:ℝ)*dI t)^2
       ≤ 1/((2^j:ℝ)/4)^2:=odle (by positivity) hsq
     _ = 16*(4:ℝ)⁻¹^j:=by
         rw [inv_pow]
         have h4 : (4:ℝ)^j=(2^j:ℝ)^2:=by rw [← pow_mul,mul_comm,pow_mul];norm_num
         rw [h4];field_simp;ring
  have hmin_le : min (1:ℝ) (if dI t=0 then 1 else 1/((N:ℝ)*dI t)^2) ≤
    16*(4:ℝ)⁻¹^j:=by
   rw [if_neg hd_pos.ne']
   exact (min_le_right _ _).trans h4j
  calc min (1:ℝ) (if dI t=0 then 1 else 1/((N:ℝ)*dI t)^2)
      ≤ 16*(4:ℝ)⁻¹^j:=hmin_le
    _ = 48*((1/3:ℝ)*(4:ℝ)⁻¹^j):=by ring
    _ ≤ 48*_:=mlml (hsingle.trans hsum) (by norm_num)
lemma sum_fejerK_separated {ι : Type*} (S : Finset ι) (θ : ι→ℝ) (N M:ℕ)
  (hN : 0< N) (hM : 0< M)
  (hsep : ∀ r∈S,∀ s∈S,r≠s→1/(N:ℝ)≤ dI (θ r - θ s))
  (r : ι) (hr : r∈S) :
  ∑ s∈S,fK M (θ r - θ s)≤ (M:ℝ)+4*(N:ℝ)^2/(M:ℝ):=by
 have hsplit : ∑ s∈S,fK M (θ r - θ s) =
   fK M 0+∑ s∈S.erase r,fK M (θ r - θ s):=by
  rw [← add_sum_erase S (fun s=>fK M (θ r - θ s)) hr,sub_self]
 rw [hsplit,fejerK_zero M hM]
 suffices htail : ∑ s∈S.erase r,fK M (θ r - θ s)≤ 4*(N:ℝ)^2/(M:ℝ) by linarith
 let side (s : ι) : Bool:=decide (0≤ (θ r - θ s) - round (θ r - θ s))
 let bucket (s : ι):ℕ:= ⌊(N:ℝ)*dI (θ r - θ s)⌋₊
 have hbucket_ge1 : ∀ s∈S.erase r,1≤ bucket s:=by
  intro s hs
  have hne : r≠s:=(mem_erase.mp hs).1.symm
  have hsep_s:=hsep r hr s (mem_of_mem_erase hs) hne
  refine Nat.le_floor ?_
  push_cast
  rwa [div_le_iff₀ (by positivity),mul_comm] at hsep_s
 have hinj : Set.InjOn (fun s=>(side s,bucket s)) (S.erase r : Set ι):=by
  intro s₁ hs₁ s₂ hs₂ heq
  have hside : side s₁=side s₂:=congrArg Prod.fst heq
  have hbuck : bucket s₁=bucket s₂:=congrArg Prod.snd heq
  by_contra hne
  set u₁:=(θ r - θ s₁) - round (θ r - θ s₁)
  set u₂:=(θ r - θ s₂) - round (θ r - θ s₂)
  have hdiff_lt : |u₁ - u₂| < 1/(N:ℝ):=by
   have h1_lo : (bucket s₁:ℝ)≤ (N:ℝ) * |u₁| := Nat.floor_le (mnn (by positivity) (ann _))
   have h1_hi : (N:ℝ) * |u₁| < (bucket s₁:ℝ)+1:=Nat.lt_floor_add_one _
   have h2_lo : (bucket s₁:ℝ)≤ (N:ℝ) * |u₂| := by rw [hbuck];exact Nat.floor_le (mnn (by positivity) (ann _))
   have h2_hi : (N:ℝ) * |u₂| < (bucket s₁:ℝ)+1:=by rw [hbuck];exact Nat.lt_floor_add_one _
   have hsgn : (0≤ u₁∧0≤ u₂)∨(u₁< 0∧u₂< 0):=by
    simp only [side,decide_eq_decide] at hside
    by_cases h : 0≤ u₁
    · exact Or.inl ⟨h,hside.mp h⟩
    ·
     push Not at h
     exact Or.inr ⟨h,not_le.mp (fun h2=>(not_le.mpr h) (hside.mpr h2))⟩
   have habs : |u₁ - u₂| = abs (|u₁| - |u₂|):=by
    rcases hsgn with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · rw [abs_of_nonneg h1,abs_of_nonneg h2]
    · rw [abs_of_neg h1,abs_of_neg h2,show -u₁ - -u₂=-(u₁ - u₂) by ring,abs_neg]
   rw [habs,lt_div_iff₀ (by positivity),mul_comm]
   have hmul_abs : (N:ℝ)*abs (|u₁| - |u₂|)=abs ((N:ℝ) * |u₁| - (N:ℝ) * |u₂|):=by rw [← mul_sub,abs_mul,abs_of_pos (show (0:ℝ)< N by positivity)]
   rw [hmul_abs,abs_lt]
   constructor <;> linarith
  have hdist_le : dI (θ s₁ - θ s₂)≤ |u₁ - u₂| := by
   have hrel : θ s₁ - θ s₂=-(u₁ - u₂) - (round (θ r - θ s₁) - round (θ r - θ s₂):ℤ):=by simp only [u₁,u₂];push_cast;ring
   have : dI (θ s₁ - θ s₂)=dI (-(u₁ - u₂)):=by rw [hrel,sub_eq_add_neg,← Int.cast_neg,dI_ai]
   rw [this,dI_neg]
   exact (dI_asi (u₁ - u₂) 0).trans (by simp)
  have hsep12:=hsep s₁ (mem_of_mem_erase hs₁) s₂ (mem_of_mem_erase hs₂) hne
  linarith
 have hterm : ∀ s∈S.erase r,
   fK M (θ r - θ s)≤ ((N:ℝ)^2/(4*(M:ℝ)))*(1/((bucket s:ℝ)^2)):=by
  intro s hs
  have hb1:=hbucket_ge1 s hs
  have hd_ge : (bucket s:ℝ)/(N:ℝ)≤ dI (θ r - θ s):=by
   rw [div_le_iff₀ (by positivity),mul_comm]
   exact Nat.floor_le (mnn (by positivity) (dI_nn _))
  have hd_pos : 0< dI (θ r - θ s) :=
   lt_of_lt_of_le (div_pos (by exact_mod_cast hb1) (by positivity)) hd_ge
  refine (fejerK_le_inv_distInt_sq M hM _ hd_pos).trans ?_
  have hbn_nn : (0:ℝ)≤ (bucket s:ℝ)/(N:ℝ):=by positivity
  have hsq : ((bucket s:ℝ)/(N:ℝ))^2≤ (dI (θ r - θ s))^2 :=
   sq_le_sq' (by linarith) hd_ge
  calc 1/(4*(M:ℝ)*(dI (θ r - θ s))^2)
      ≤ 1/(4*(M:ℝ)*((bucket s:ℝ)/(N:ℝ))^2) :=
        odle (by positivity) (mlml hsq (by positivity))
    _ = ((N:ℝ)^2/(4*(M:ℝ)))*(1/(bucket s:ℝ)^2):=by
        have : (bucket s:ℝ)≠0:=by exact_mod_cast (show bucket s≠0 by omega)
        field_simp
 refine (sls hterm).trans ?_
 rw [← mul_sum]
 have hbuck_le : ∀ s∈S.erase r,bucket s≤ N:=by
  intro s _
  refine Nat.floor_le_of_le ?_
  have:=dI_h (θ r - θ s)
  nlinarith
 have hsub : (S.erase r).image (fun s=>(side s,bucket s)) ⊆
   ({true,false} : Finset Bool) ×ˢ Icc 1 N:=by
  intro x hx
  obtain ⟨s,hs,rfl⟩:=mem_image.mp hx
  refine mem_product.mpr ⟨by cases side s <;> simp,mem_Icc.mpr ⟨hbucket_ge1 s hs,hbuck_le s hs⟩⟩
 have hsum_inv : ∑ s∈S.erase r,(1:ℝ)/(bucket s:ℝ)^2≤ 4:=by
  have heq : ∑ s∈S.erase r,(1:ℝ)/(bucket s:ℝ)^2 =
    ∑ p∈(S.erase r).image (fun s=>(side s,bucket s)),(1:ℝ)/(p.2:ℝ)^2:=by
   rw [sum_image (fun a ha b hb h=>hinj ha hb h)]
  rw [heq]
  refine (slss hsub (fun _ _ _=>by positivity)).trans ?_
  rw [Finset.sum_product]
  simp only [sum_insert,Finset.mem_singleton,Bool.true_eq_false,not_false_eq_true,
   Finset.sum_singleton]
  have hIcc1 : ∑ k∈Icc 1 N,(1:ℝ)/(k:ℝ)^2≤ 2:=by
   have hsp : Icc 1 N=insert 1 (Icc 2 N):=by ext x;simp only [mem_Icc,mem_insert];omega
   rw [hsp,sum_insert (by simp)]
   have:=sI2 N
   norm_num at this ⊢
   linarith
  linarith
 calc ((N:ℝ)^2/(4*(M:ℝ)))*∑ s∈S.erase r,(1:ℝ)/(bucket s:ℝ)^2
     ≤ ((N:ℝ)^2/(4*(M:ℝ)))*4:=mlml hsum_inv (by positivity)
   _ = (N:ℝ)^2/(M:ℝ):=by ring
   _ ≤ 4*(N:ℝ)^2/(M:ℝ):=by
       have hpos : (0:ℝ)≤ (N:ℝ)^2/(M:ℝ):=by positivity
       have h4 : 4*(N:ℝ)^2/(M:ℝ)=4*((N:ℝ)^2/(M:ℝ)):=by ring
       linarith
lemma fejer_large_sieve_dual {ι : Type*} (S : Finset ι) (θ : ι→ℝ) (c : ι→ℂ)
  (N M:ℕ) (hN : 0< N) (hM : 0< M)
  (hsep : ∀ r∈S,∀ s∈S,r≠s→1/(N:ℝ)≤ dI (θ r - θ s)) :
  ∑ n∈Finset.Ioo (-(M:ℤ)) (M:ℤ),
   (1 - |(n:ℝ)| / (M:ℝ))*‖∑ r∈S,c r*eC ((n:ℝ)*θ r)‖^2 ≤
   ((M:ℝ)+4*(N:ℝ)^2/(M:ℝ))*∑ r∈S,‖c r‖^2:=by
 have hlhs : ((∑ n∈Finset.Ioo (-(M:ℤ)) (M:ℤ),
   (1 - |(n:ℝ)| / (M:ℝ))*‖∑ r∈S,c r*eC ((n:ℝ)*θ r)‖^2:ℝ):ℂ) =
   ∑ r∈S,∑ s∈S,c r*starRingEnd ℂ (c s)*(fK M (θ r - θ s):ℂ):=by
  rw [ofReal_sum]
  have hexp : ∀ n∈Finset.Ioo (-(M:ℤ)) (M:ℤ),
    (((1 - |(n:ℝ)| / (M:ℝ))*‖∑ r∈S,c r*eC ((n:ℝ)*θ r)‖^2:ℝ):ℂ) =
    ∑ r∈S,∑ s∈S,c r*starRingEnd ℂ (c s) *
     ((((1 - |(n:ℝ)| / (M:ℝ)):ℝ):ℂ)*eC ((n:ℝ)*(θ r - θ s))):=by
   intro n _
   rw [ofReal_mul,sq_norm_eq_mul_conj,map_sum,sum_mul,mul_sum]
   refine scong rfl fun r _=>?_
   rw [mul_sum,mul_sum]
   refine scong rfl fun s _=>?_
   rw [map_mul,eCj]
   have hmul : eC ((n:ℝ)*θ r)*eC (-((n:ℝ)*θ s))=eC ((n:ℝ)*(θ r - θ s)):=by rw [← eCa];congr 1;ring
   calc (((1 - |(n:ℝ)| / (M:ℝ)):ℝ):ℂ) *
         (c r*eC ((n:ℝ)*θ r)*(starRingEnd ℂ (c s)*eC (-((n:ℝ)*θ s))))
       = c r*starRingEnd ℂ (c s) *
         ((((1 - |(n:ℝ)| / (M:ℝ)):ℝ):ℂ)*(eC ((n:ℝ)*θ r)*eC (-((n:ℝ)*θ s)))):=by ring
     _ = _:=by rw [hmul]
  rw [scong rfl hexp]
  rw [sum_comm]
  refine scong rfl fun r _=>?_
  rw [sum_comm]
  refine scong rfl fun s _=>?_
  rw [← mul_sum,← fejerK_eq_sum M hM (θ r - θ s)]
 have hlhs_re : ∑ n∈Finset.Ioo (-(M:ℤ)) (M:ℤ),
   (1 - |(n:ℝ)| / (M:ℝ))*‖∑ r∈S,c r*eC ((n:ℝ)*θ r)‖^2 ≤
   ∑ r∈S,∑ s∈S,‖c r‖*‖c s‖*fK M (θ r - θ s):=by
  have hre:=congrArg Complex.re hlhs
  simp only [Complex.ofReal_re] at hre
  rw [hre]
  calc (∑ r∈S,∑ s∈S,c r*starRingEnd ℂ (c s)*(fK M (θ r - θ s):ℂ)).re
      ≤ ‖∑ r∈S,∑ s∈S,c r*starRingEnd ℂ (c s)*(fK M (θ r - θ s):ℂ)‖ :=
        Complex.re_le_norm _
    _ ≤ ∑ r∈S,‖∑ s∈S,c r*starRingEnd ℂ (c s)*(fK M (θ r - θ s):ℂ)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ r∈S,∑ s∈S,‖c r*starRingEnd ℂ (c s)*(fK M (θ r - θ s):ℂ)‖ :=
        sls fun r _=>norm_sum_le _ _
    _ = ∑ r∈S,∑ s∈S,‖c r‖*‖c s‖*fK M (θ r - θ s):=by
        refine scong rfl fun r _=>scong rfl fun s _=>?_
        rw [norm_mul,norm_mul,RCLike.norm_conj,norm_real,Real.norm_eq_abs,
          abs_of_nonneg (fejerK_nonneg M _)]
 have hschur : ∑ r∈S,∑ s∈S,‖c r‖*‖c s‖*fK M (θ r - θ s) ≤
   ∑ r∈S,‖c r‖^2*(∑ s∈S,fK M (θ r - θ s)):=by
  have h1 : ∑ r∈S,∑ s∈S,‖c r‖*‖c s‖*fK M (θ r - θ s) ≤
    ∑ r∈S,∑ s∈S,((‖c r‖^2+‖c s‖^2)/2)*fK M (θ r - θ s):=by
   refine sls fun r _=>sls fun s _=>?_
   refine mlmr ?_ (fejerK_nonneg M _)
   nlinarith [sq_nonneg (‖c r‖ - ‖c s‖)]
  refine h1.trans (le_of_eq ?_)
  have hsym : ∀ r s,fK M (θ s - θ r)=fK M (θ r - θ s):=by
   intro r s
   unfold fK
   split_ifs with h0
   · rfl
   ·
    congr 2
    have hconj : (∑ k∈range M,eC ((k:ℝ)*(θ s - θ r))) =
      starRingEnd ℂ (∑ k∈range M,eC ((k:ℝ)*(θ r - θ s))):=by
     rw [map_sum]
     refine scong rfl fun k _=>?_
     rw [eCj];congr 1;ring
    rw [hconj,RCLike.norm_conj]
  have hsplit : ∑ r∈S,∑ s∈S,((‖c r‖^2+‖c s‖^2)/2)*fK M (θ r - θ s) =
    (1/2)*(∑ r∈S,∑ s∈S,‖c r‖^2*fK M (θ r - θ s)) +
    (1/2)*(∑ r∈S,∑ s∈S,‖c s‖^2*fK M (θ r - θ s)):=by
   rw [mul_sum,mul_sum,← sum_add_distrib]
   refine scong rfl fun r _=>?_
   rw [mul_sum,mul_sum,← sum_add_distrib]
   refine scong rfl fun s _=>?_
   ring
  rw [hsplit]
  have hswap : ∑ r∈S,∑ s∈S,‖c s‖^2*fK M (θ r - θ s) =
    ∑ r∈S,∑ s∈S,‖c r‖^2*fK M (θ r - θ s):=by
   rw [sum_comm]
   refine scong rfl fun r _=>scong rfl fun s _=>?_
   rw [hsym]
  rw [hswap]
  have hfact : ∑ r∈S,∑ s∈S,‖c r‖^2*fK M (θ r - θ s) =
    ∑ r∈S,‖c r‖^2*∑ s∈S,fK M (θ r - θ s) :=
   scong rfl fun r _=>(mul_sum _ _ _).symm
  rw [hfact];ring
 refine (hlhs_re.trans hschur).trans ?_
 rw [mul_sum]
 refine sls fun r hr=>?_
 rw [mul_comm (‖c r‖^2)]
 exact mlmr (sum_fejerK_separated S θ N M hN hM hsep r hr) (sq_nonneg _)
lemma large_sieve_dual_Ioo {ι : Type*} (S : Finset ι) (θ : ι→ℝ) (c : ι→ℂ)
  (N L:ℕ) (hN : 0< N) (hLN : L≤ N)
  (hsep : ∀ r∈S,∀ s∈S,r≠s→1/(N:ℝ)≤ dI (θ r - θ s)) :
  ∑ n∈Finset.Ioo (-(L:ℤ)) (L:ℤ),‖∑ r∈S,c r*eC ((n:ℝ)*θ r)‖^2 ≤
   12*(N:ℝ)*∑ r∈S,‖c r‖^2:=by
 have h2N : 0< 2*N:=by omega
 have h1 : ∑ n∈Finset.Ioo (-(L:ℤ)) (L:ℤ),‖∑ r∈S,c r*eC ((n:ℝ)*θ r)‖^2 ≤
   2*∑ n∈Finset.Ioo (-((2*N:ℕ):ℤ)) ((2*N:ℕ):ℤ),
    (1 - |(n:ℝ)| / ((2*N:ℕ):ℝ))*‖∑ r∈S,c r*eC ((n:ℝ)*θ r)‖^2:=by
  rw [mul_sum]
  have hsub : Finset.Ioo (-(L:ℤ)) (L:ℤ) ⊆
    Finset.Ioo (-((2*N:ℕ):ℤ)) ((2*N:ℕ):ℤ):=by
   intro n hn;simp only [mem_Ioo] at hn ⊢;omega
  refine (sls fun n hn=>?_).trans
   (slss hsub fun n hn _=>?_)
  ·
   have hmem:=mem_Ioo.mp hn
   have hlo : -(N:ℝ)≤ (n:ℝ):=by exact_mod_cast (by omega : -(N:ℤ)≤ n)
   have hhi : (n:ℝ)≤ (N:ℝ):=by exact_mod_cast (by omega : n≤ (N:ℤ))
   have habs : |(n:ℝ)| ≤ (N:ℝ):=abs_le.mpr ⟨hlo,hhi⟩
   have hw : 1/2≤ 1 - |(n:ℝ)| / ((2*N:ℕ):ℝ):=by
    have h2 : |(n:ℝ)| / ((2*N:ℕ):ℝ)≤ 1/2:=by
     push_cast
     rw [div_le_iff₀ (by positivity)]
     linarith
    linarith
   nlinarith [sq_nonneg ‖∑ r∈S,c r*eC ((n:ℝ)*θ r)‖]
  ·
   have hmem:=mem_Ioo.mp hn
   have hlo : -((2*N:ℕ):ℝ)≤ (n:ℝ):=by exact_mod_cast (by omega : -((2*N:ℕ):ℤ)≤ n)
   have hhi : (n:ℝ)≤ ((2*N:ℕ):ℝ):=by exact_mod_cast (by omega : n≤ ((2*N:ℕ):ℤ))
   have habs : |(n:ℝ)| ≤ ((2*N:ℕ):ℝ):=abs_le.mpr ⟨hlo,hhi⟩
   have hw : 0≤ 1 - |(n:ℝ)| / ((2*N:ℕ):ℝ):=by
    have : |(n:ℝ)| / ((2*N:ℕ):ℝ)≤ 1:=(div_le_one (by positivity)).mpr habs
    linarith
   exact mnn (by norm_num) (mnn hw (sq_nonneg _))
 have h2:=fejer_large_sieve_dual S θ c N (2*N) hN h2N hsep
 have hconst : ((2*N:ℕ):ℝ)+4*(N:ℝ)^2/((2*N:ℕ):ℝ)=4*(N:ℝ):=by
  push_cast
  have hNne : (N:ℝ)≠0:=by positivity
  field_simp;ring
 rw [hconst] at h2
 have hnn : 0≤ ∑ r∈S,‖c r‖^2:=snn fun _ _=>sq_nonneg _
 nlinarith
lemma ls_prim {ι : Type*} (S : Finset ι) (θ : ι→ℝ) (a : ℕ→ℂ)
  (N Q:ℕ) (hN : 0< N) (hQ : 0< Q)
  (hsep : ∀ r∈S,∀ s∈S,r≠s→1/(Q:ℝ)≤ dI (θ r - θ s)) :
  ∑ r∈S,‖∑ n∈Icc N (2*N),a n*eC ((n:ℝ)*θ r)‖^2 ≤
   (4*(N:ℝ)+8*(Q:ℝ))*∑ n∈Icc N (2*N),‖a n‖^2:=by
 set F : ι→ℂ:=fun r=>∑ n∈Icc N (2*N),a n*eC ((n:ℝ)*θ r)
 set c : ι→ℂ:=fun r=>starRingEnd ℂ (F r)
 have hsum_eq : ((∑ r∈S,‖F r‖^2:ℝ):ℂ) =
   ∑ n∈Icc N (2*N),a n*(∑ r∈S,c r*eC ((n:ℝ)*θ r)):=by
  rw [ofReal_sum]
  calc ∑ r∈S,((‖F r‖^2:ℝ):ℂ)
      = ∑ r∈S,F r*c r:=scong rfl fun r _=>sq_norm_eq_mul_conj _
    _ = ∑ r∈S,∑ n∈Icc N (2*N),a n*(c r*eC ((n:ℝ)*θ r)):=by
        refine scong rfl fun r _=>?_
        simp only [F,sum_mul]
        refine scong rfl fun n _=>by ring
    _ = ∑ n∈Icc N (2*N),a n*(∑ r∈S,c r*eC ((n:ℝ)*θ r)):=by
        rw [sum_comm]
        refine scong rfl fun n _=>(mul_sum _ _ _).symm
 have hcs : (∑ r∈S,‖F r‖^2)^2 ≤
   (∑ n∈Icc N (2*N),‖a n‖^2) *
   (∑ n∈Icc N (2*N),‖∑ r∈S,c r*eC ((n:ℝ)*θ r)‖^2):=by
  have hre:=congrArg Complex.re hsum_eq
  simp only [Complex.ofReal_re] at hre
  have hle : ∑ r∈S,‖F r‖^2 ≤
    ∑ n∈Icc N (2*N),‖a n‖*‖∑ r∈S,c r*eC ((n:ℝ)*θ r)‖:=by
   rw [hre]
   calc (∑ n∈Icc N (2*N),a n*∑ r∈S,c r*eC ((n:ℝ)*θ r)).re
       ≤ ‖∑ n∈Icc N (2*N),a n*∑ r∈S,c r*eC ((n:ℝ)*θ r)‖ :=
         Complex.re_le_norm _
     _ ≤ ∑ n∈Icc N (2*N),‖a n*∑ r∈S,c r*eC ((n:ℝ)*θ r)‖ :=
         norm_sum_le _ _
     _ = ∑ n∈Icc N (2*N),‖a n‖*‖∑ r∈S,c r*eC ((n:ℝ)*θ r)‖ :=
         scong rfl fun _ _=>norm_mul _ _
  have hnn : 0≤ ∑ r∈S,‖F r‖^2:=snn fun _ _=>sq_nonneg _
  exact (sq_le_sq' (by linarith) hle).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
 set c' : ι→ℂ:=fun r=>c r*eC ((N:ℝ)*θ r)
 set M_f:ℕ:= max (2*N) (2*Q)
 have hM_ge_N : 2*N≤ M_f:=le_max_left _ _
 have hM_ge_Q : 2*Q≤ M_f:=le_max_right _ _
 have hM_le : M_f≤ 2*N+2*Q:=max_le (by omega) (by omega)
 have hM_pos : 0< M_f:=by omega
 have hshift : ∑ n∈Icc N (2*N),‖∑ r∈S,c r*eC ((n:ℝ)*θ r)‖^2 ≤
   2*∑ k∈Finset.Ioo (-(M_f:ℤ)) (M_f:ℤ),
    (1 - |(k:ℝ)| / (M_f:ℝ))*‖∑ r∈S,c' r*eC ((k:ℝ)*θ r)‖^2:=by
  have hrew : ∑ n∈Icc N (2*N),‖∑ r∈S,c r*eC ((n:ℝ)*θ r)‖^2 =
    ∑ k∈Icc (0:ℤ) (N:ℤ),‖∑ r∈S,c' r*eC ((k:ℝ)*θ r)‖^2:=by
   refine sum_bij (fun n _=>((n - N:ℕ):ℤ)) ?_ ?_ ?_ ?_
   · intro n hn;simp only [mem_Icc] at hn ⊢;omega
   · intro n₁ hn₁ n₂ hn₂ h;simp only [mem_Icc] at hn₁ hn₂;omega
   ·
    intro k hk
    simp only [mem_Icc] at hk
    refine ⟨N+k.toNat,mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
   ·
    intro n hn
    congr 2
    refine scong rfl fun r _=>?_
    have hnN : N≤ n:=(mem_Icc.mp hn).1
    simp only [c',mul_assoc]
    congr 1
    rw [← eCa]
    congr 1
    have : ((n - N:ℕ):ℝ)=(n:ℝ) - N:=Nat.cast_sub hnN
    push_cast;rw [this];ring
  rw [hrew,mul_sum]
  have hsub : Icc (0:ℤ) (N:ℤ)⊆Finset.Ioo (-(M_f:ℤ)) (M_f:ℤ):=by intro k hk;simp only [mem_Icc,mem_Ioo] at hk ⊢;omega
  refine (sls fun k hk=>?_).trans
   (slss hsub fun k hk _=>?_)
  ·
   have hk':=mem_Icc.mp hk
   have habs : |(k:ℝ)| ≤ N:=by rw [abs_of_nonneg (by exact_mod_cast hk'.1)];exact_mod_cast hk'.2
   have hM_ge_NR : 2*(N:ℝ)≤ (M_f:ℝ):=by exact_mod_cast hM_ge_N
   have hw : 1/2≤ 1 - |(k:ℝ)| / (M_f:ℝ):=by
    have : |(k:ℝ)| / (M_f:ℝ)≤ 1/2:=by rw [div_le_iff₀ (by positivity)];linarith
    linarith
   nlinarith [sq_nonneg ‖∑ r∈S,c' r*eC ((k:ℝ)*θ r)‖]
  ·
   have hk':=mem_Ioo.mp hk
   have hlo : -(M_f:ℝ)≤ (k:ℝ):=by exact_mod_cast (by omega : -(M_f:ℤ)≤ k)
   have hhi : (k:ℝ)≤ (M_f:ℝ):=by exact_mod_cast (by omega : k≤ (M_f:ℤ))
   have habs : |(k:ℝ)| ≤ (M_f:ℝ):=abs_le.mpr ⟨hlo,hhi⟩
   have hw : 0≤ 1 - |(k:ℝ)| / (M_f:ℝ):=by
    have : |(k:ℝ)| / (M_f:ℝ)≤ 1:=(div_le_one (by positivity)).mpr habs
    linarith
   exact mnn (by norm_num) (mnn hw (sq_nonneg _))
 have hdual:=fejer_large_sieve_dual S θ c' Q M_f hQ hM_pos hsep
 have hc'_norm : ∑ r∈S,‖c' r‖^2=∑ r∈S,‖F r‖^2:=by
  refine scong rfl fun r _=>?_
  simp only [c',c,norm_mul,neC,mul_one,RCLike.norm_conj]
 rw [hc'_norm] at hdual
 have hconst_le : 2*((M_f:ℝ)+4*(Q:ℝ)^2/(M_f:ℝ))≤ 4*(N:ℝ)+8*(Q:ℝ):=by
  have hM_leR : (M_f:ℝ)≤ 2*(N:ℝ)+2*(Q:ℝ):=by exact_mod_cast hM_le
  have hM_ge_QR : 2*(Q:ℝ)≤ (M_f:ℝ):=by exact_mod_cast hM_ge_Q
  have hdiv : 4*(Q:ℝ)^2/(M_f:ℝ)≤ 2*(Q:ℝ):=by
   rw [div_le_iff₀ (by positivity)]
   nlinarith
  linarith
 have hcomb : (∑ r∈S,‖F r‖^2)^2 ≤
   (∑ n∈Icc N (2*N),‖a n‖^2) *
   ((4*(N:ℝ)+8*(Q:ℝ))*∑ r∈S,‖F r‖^2):=by
  refine hcs.trans (mlml ?_ (snn fun _ _=>sq_nonneg _))
  refine hshift.trans ?_
  nlinarith [snn (s:=S) (f:=fun r=>‖F r‖^2) (fun _ _=>sq_nonneg _)]
 by_cases hF0 : ∑ r∈S,‖F r‖^2=0
 ·
  rw [hF0]
  exact mnn (by positivity) (snn fun _ _=>sq_nonneg _)
 ·
  have hFpos : 0< ∑ r∈S,‖F r‖^2 :=
   lt_of_le_of_ne (snn fun _ _=>sq_nonneg _) (Ne.symm hF0)
  nlinarith
noncomputable def sG (D:ℕ):ℝ:=
 ∑ r∈(Icc 1 D).filter Squarefree,(1:ℝ)/r.totient
lemma sG_ge1 (D:ℕ) (hD : 1≤ D) : 1≤ sG D:=by
 unfold sG
 have h1 : 1∈(Icc 1 D).filter Squarefree:=by simp [mem_filter,mem_Icc,hD]
 have hle:=single_le_sum (f:=fun r : ℕ=>(1:ℝ)/r.totient)
  (fun _ _=>by positivity) h1
 simpa using hle
lemma sG_pos (D:ℕ) (hD : 1≤ D) : 0< sG D :=
 lt_of_lt_of_le zero_lt_one (sG_ge1 D hD)
def rad (n:ℕ):ℕ:= ∏ p∈n.primeFactors,p
lemma rad_squarefree (n:ℕ) : Squarefree (rad n):=by
 unfold rad
 rw [Nat.squarefree_iff_prime_squarefree]
 intro p hp hpp
 have hmem : ∀ q∈n.primeFactors,zzB q:=fun q hq=>zzE hq
 by_cases hpin : p∈n.primeFactors
 ·
  rw [← Finset.mul_prod_erase n.primeFactors (fun q=>q) hpin] at hpp
  have hd : p ∣ ∏ q∈n.primeFactors.erase p,q:=(mul_dvd_mul_iff_left hp.ne_zero).mp hpp
  obtain ⟨q,hq,hqp⟩:=(hp.prime.dvd_finsetProd_iff _).mp hd
  have hqprime:=hmem q (mem_of_mem_erase hq)
  have hpeq : p=q:=(Nat.prime_dvd_prime_iff_eq hp hqprime).mp hqp
  exact (mem_erase.mp hq).1 hpeq.symm
 ·
  have hd : p ∣ ∏ q∈n.primeFactors,q:=(dvd_mul_right p p).trans hpp
  obtain ⟨q,hq,hqp⟩:=(hp.prime.dvd_finsetProd_iff _).mp hd
  have hpeq:=(Nat.prime_dvd_prime_iff_eq hp (hmem q hq)).mp hqp
  exact hpin (hpeq ▸ hq)
lemma rad_dvd (n:ℕ) : rad n ∣ n:=Nat.prod_primeFactors_dvd n
lemma rad_pos (n:ℕ) : 0< rad n:=by
 unfold rad
 exact prod_pos fun p hp=>(zzE hp).pos
lemma rad_primeFactors (n:ℕ) : (rad n).primeFactors=n.primeFactors:=by
 ext p
 simp only [Nat.mem_primeFactors]
 constructor
 ·
  rintro ⟨hp,hd,_⟩
  obtain ⟨q,hq,hqp⟩:=(hp.prime.dvd_finsetProd_iff _).mp hd
  have hpeq:=(Nat.prime_dvd_prime_iff_eq hp (zzE hq)).mp hqp
  rw [hpeq]
  exact Nat.mem_primeFactors.mp hq
 ·
  intro hp
  have hmem : p∈n.primeFactors:=Nat.mem_primeFactors.mpr hp
  exact ⟨hp.1,Finset.dvd_prod_of_mem (fun q=>q) hmem,(rad_pos n).ne'⟩
lemma selbergG_ge_log (D:ℕ) (hD : 1≤ D) : log D≤ sG D:=by
 have hlog : log D≤ ∑ n∈Icc 1 D,(1:ℝ)/n:=by
  have h1:=log_add_one_le_harmonic D
  push_cast at h1
  have h2 : log D≤ log ((D:ℝ)+1) :=
   log_le_log (by positivity) (by linarith)
  have h3 : (harmonic D:ℝ)=∑ n∈Icc 1 D,(1:ℝ)/n:=by rw [harmonic_eq_sum_Icc];push_cast;simp only [one_div]
  linarith
 refine hlog.trans ?_
 have hmap : ∀ n∈Icc 1 D,rad n∈(Icc 1 D).filter Squarefree:=by
  intro n hn
  have hn1:=(mem_Icc.mp hn).1
  have hnD:=(mem_Icc.mp hn).2
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨rad_pos n,?_⟩,rad_squarefree n⟩
  exact (Nat.le_of_dvd (by omega) (rad_dvd n)).trans hnD
 rw [← sum_fiberwise_of_maps_to hmap]
 unfold sG
 refine sls fun r hr=>?_
 have hr_sq:=(mem_filter.mp hr).2
 have hr_pos : 0< r:=(mem_Icc.mp (mem_filter.mp hr).1).1
 let M_r : Finset ℕ:=((Icc 1 D).filter (fun n=>rad n=r)).image (fun n=>n/r)
 have hinj : Set.InjOn (fun n=>n/r) (((Icc 1 D).filter (fun n=>rad n=r)) : Set ℕ):=by
  intro a ha b hb hab
  simp only [mem_coe,mem_filter] at ha hb
  dsimp only at hab
  have hda : r ∣ a:=ha.2 ▸ rad_dvd a
  have hdb : r ∣ b:=hb.2 ▸ rad_dvd b
  calc a=r*(a/r):=(Nat.mul_div_cancel' hda).symm
    _ = r*(b/r):=by rw [hab]
    _ = b:=Nat.mul_div_cancel' hdb
 have hfib_eq : ∑ n∈(Icc 1 D).filter (fun n=>rad n=r),(1:ℝ)/n =
   ((1:ℝ)/r)*∑ m∈M_r,(1:ℝ)/m:=by
  rw [mul_sum,sum_image (fun a ha b hb h=>hinj ha hb h)]
  refine scong rfl fun n hn=>?_
  have hdn : r ∣ n:=(mem_filter.mp hn).2 ▸ rad_dvd n
  have hcast : (n:ℝ)=(r:ℝ)*((n/r:ℕ):ℝ):=by exact_mod_cast (Nat.mul_div_cancel' hdn).symm
  rw [hcast];ring
 rw [hfib_eq]
 have heuler : ∑ m∈M_r,(1:ℝ)/m ≤
   ∏ p∈r.primeFactors,∑ e∈range (D+1),(1:ℝ)/(p^e:ℕ):=by
  refine sum_le_euler_prod r.primeFactors (fun p hp=>zzE hp) D
   (fun m=>(1:ℝ)/m) (fun _=>by positivity) (by simp) ?_ M_r ?_
  · intro a b _;push_cast;ring_nf;exact le_rfl
  ·
   intro m hm
   obtain ⟨n,hn,rfl⟩:=mem_image.mp hm
   have hnI:=(mem_filter.mp hn).1
   have hrad:=(mem_filter.mp hn).2
   have hn_pos : 0< n:=(mem_Icc.mp hnI).1
   have hdn : r ∣ n:=hrad ▸ rad_dvd n
   have hm_pos : 0< n/r:=Nat.div_pos (Nat.le_of_dvd hn_pos hdn) hr_pos
   refine ⟨hm_pos,?_,?_⟩
   ·
    intro p hp
    have hprime:=zzE hp
    have hpdvd : p ∣ n:=(Nat.dvd_of_mem_primeFactors hp).trans (Nat.div_dvd_of_dvd hdn)
    have : p∈n.primeFactors:=Nat.mem_primeFactors.mpr ⟨hprime,hpdvd,hn_pos.ne'⟩
    rw [← hrad,rad_primeFactors]
    exact this
   ·
    intro p hp
    have hprime:=zzE hp
    have hpow : p^(n/r).factorization p≤ n/r :=
     Nat.le_of_dvd hm_pos (Nat.ordProj_dvd (n/r) p)
    have hle1 : (n/r).factorization p< p^(n/r).factorization p :=
     Nat.lt_pow_self hprime.one_lt
    have hle2 : n/r≤ n:=Nat.div_le_self n r
    have hle3 : n≤ D:=(mem_Icc.mp hnI).2
    omega
 have hgeom : ∏ p∈r.primeFactors,∑ e∈range (D+1),(1:ℝ)/(p^e:ℕ) ≤
   ∏ p∈r.primeFactors,((p:ℝ)/((p:ℝ) - 1)):=by
  refine prod_le_prod (fun _ _=>snn fun _ _=>by positivity) fun p hp=>?_
  have hprime:=zzE hp
  have hp1 : (1:ℝ)< p:=by exact_mod_cast hprime.one_lt
  have hrew : ∑ e∈range (D+1),(1:ℝ)/(p^e:ℕ) =
    ∑ e∈range (D+1),((1:ℝ)/p)^e :=
   scong rfl fun e _=>by push_cast;rw [one_div_pow]
  rw [hrew,geom_sum_eq (by
   have : (1:ℝ)/p< 1:=(div_lt_one (by positivity)).mpr hp1
   linarith)]
  have hden_pos : 0< 1 - (1:ℝ)/p:=by
   have : (1:ℝ)/p< 1:=(div_lt_one (by positivity)).mpr hp1
   linarith
  have hnum_le : 1 - ((1:ℝ)/p)^(D+1)≤ 1:=by
   have : (0:ℝ)≤ ((1:ℝ)/p)^(D+1):=by positivity
   linarith
  have hrew2 : ((((1:ℝ)/p)^(D+1) - 1)/((1:ℝ)/p - 1)) =
    (1 - ((1:ℝ)/p)^(D+1))/(1 - (1:ℝ)/p):=by
   rw [show ((1:ℝ)/p)^(D+1) - 1=-(1 - ((1:ℝ)/p)^(D+1)) by ring,
     show (1:ℝ)/p - 1=-(1 - (1:ℝ)/p) by ring,neg_div_neg_eq]
  rw [hrew2]
  calc (1 - ((1:ℝ)/p)^(D+1))/(1 - (1:ℝ)/p)
      ≤ 1/(1 - (1:ℝ)/p):=dldr hnum_le hden_pos.le
    _ = (p:ℝ)/((p:ℝ) - 1):=by
        have hpne : (p:ℝ)≠0:=by positivity
        have hp1ne : (p:ℝ) - 1≠0:=by linarith
        field_simp
 have hprod_eq : ((1:ℝ)/r)*∏ p∈r.primeFactors,((p:ℝ)/((p:ℝ) - 1)) =
   (1:ℝ)/r.totient:=by
  rw [prod_div_distrib,← squarefree_totient_eq_prod hr_sq]
  have hr_prod : ∏ p∈r.primeFactors,(p:ℝ)=(r:ℝ):=by rw [← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hr_sq]
  rw [hr_prod]
  have hrne : (r:ℝ)≠0:=by positivity
  have hphne : (r.totient:ℝ)≠0:=by exact_mod_cast (Nat.totient_pos.mpr hr_pos).ne'
  field_simp
 calc ((1:ℝ)/r)*∑ m∈M_r,(1:ℝ)/m
     ≤ ((1:ℝ)/r)*∏ p∈r.primeFactors,((p:ℝ)/((p:ℝ) - 1)) :=
       mlml (heuler.trans hgeom) (by positivity)
   _ = (1:ℝ)/r.totient:=hprod_eq
noncomputable def selbergZ (D r:ℕ):ℝ:=
 if r∈(Icc 1 D).filter Squarefree then
  (μM r:ℝ)/(r.totient*sG D)
 else 0
noncomputable def sL (D d:ℕ):ℝ:=
 if d∈(Icc 1 D).filter Squarefree then
  (d:ℝ)*∑ r∈(Icc 1 D).filter (fun r=>d ∣ r),
   (μM (r/d):ℝ)*selbergZ D r
 else 0
lemma selbergLam_eq_zero_of_not_mem (D d:ℕ) (hd : d ∉ (Icc 1 D).filter Squarefree) :
  sL D d=0:=by
 simp [sL,hd]
lemma selbergLam_formula (D d:ℕ) (hd : d∈(Icc 1 D).filter Squarefree) :
  sL D d =
   (μM d:ℝ)*((d:ℝ)/d.totient)/sG D *
   ∑ m∈(Icc 1 (D/d)).filter (fun m=>Squarefree m∧d.Coprime m),
    (1:ℝ)/m.totient:=by
 have hd_sq:=(mem_filter.mp hd).2
 have hd_pos : 0< d:=(mem_Icc.mp (mem_filter.mp hd).1).1
 unfold sL
 rw [if_pos hd]
 have hsum_eq : ∑ r∈(Icc 1 D).filter (fun r=>d ∣ r),
   (μM (r/d):ℝ)*selbergZ D r =
   ∑ m∈(Icc 1 (D/d)).filter (fun m=>Squarefree m∧d.Coprime m),
    (μM d:ℝ)/(d.totient*m.totient*sG D):=by
  have hfilt : ∑ r∈(Icc 1 D).filter (fun r=>d ∣ r),
    (μM (r/d):ℝ)*selbergZ D r =
    ∑ r∈((Icc 1 D).filter (fun r=>d ∣ r)).filter Squarefree,
     (μM (r/d):ℝ)*selbergZ D r:=by
   symm
   refine sum_subset (filter_subset _ _) ?_
   intro r hr hrnot
   have hnsq : ¬ Squarefree r:=fun hsq=>hrnot (mem_filter.mpr ⟨hr,hsq⟩)
   have hz0 : selbergZ D r=0:=by unfold selbergZ;rw [if_neg];intro hm;exact hnsq (mem_filter.mp hm).2
   rw [hz0,mul_zero]
  rw [hfilt]
  refine sum_bij (fun r _=>r/d) ?_ ?_ ?_ ?_
  ·
   intro r hr
   have hr1:=(mem_filter.mp hr).1
   have hsq:=(mem_filter.mp hr).2
   have hIcc:=(mem_filter.mp hr1).1
   have hdvd:=(mem_filter.mp hr1).2
   have hmul : d*(r/d)=r:=Nat.mul_div_cancel' hdvd
   have hm_pos : 0< r/d:=Nat.div_pos (Nat.le_of_dvd (mem_Icc.mp hIcc).1 hdvd) hd_pos
   have hm_le : r/d≤ D/d:=Nat.div_le_div_right (mem_Icc.mp hIcc).2
   have hcop : d.Coprime (r/d):=(Nat.squarefree_mul_iff.mp (hmul.symm ▸ hsq)).1
   have hmsq : Squarefree (r/d):=(Nat.squarefree_mul_iff.mp (hmul.symm ▸ hsq)).2.2
   exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hm_pos,hm_le⟩,hmsq,hcop⟩
  ·
   intro r₁ hr₁ r₂ hr₂ h
   have hd1:=(mem_filter.mp (mem_filter.mp hr₁).1).2
   have hd2:=(mem_filter.mp (mem_filter.mp hr₂).1).2
   calc r₁=d*(r₁/d):=(Nat.mul_div_cancel' hd1).symm
     _ = d*(r₂/d):=by rw [h]
     _ = r₂:=Nat.mul_div_cancel' hd2
  ·
   intro m hm
   have hmI:=(mem_filter.mp hm).1
   have ⟨hmsq,hcop⟩:=(mem_filter.mp hm).2
   have hdm_le : d*m≤ D:=by
    have:=Nat.mul_le_mul_left d (mem_Icc.mp hmI).2
    exact this.trans (Nat.mul_div_le D d)
   have hdm_pos : 1≤ d*m:=Nat.mul_pos hd_pos (mem_Icc.mp hmI).1
   have hdm_sq : Squarefree (d*m):=Nat.squarefree_mul_iff.mpr ⟨hcop,hd_sq,hmsq⟩
   refine ⟨d*m,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hdm_pos,hdm_le⟩,dvd_mul_right d m⟩,hdm_sq⟩,?_⟩
   exact Nat.mul_div_right m hd_pos
  ·
   intro r hr
   have hr1:=(mem_filter.mp hr).1
   have hsq:=(mem_filter.mp hr).2
   have hIcc:=(mem_filter.mp hr1).1
   have hdvd:=(mem_filter.mp hr1).2
   have hmul : d*(r/d)=r:=Nat.mul_div_cancel' hdvd
   have hcop : d.Coprime (r/d):=(Nat.squarefree_mul_iff.mp (hmul.symm ▸ hsq)).1
   have hmsq : Squarefree (r/d):=(Nat.squarefree_mul_iff.mp (hmul.symm ▸ hsq)).2.2
   have hrz : selbergZ D r=(μM r:ℝ)/(r.totient*sG D):=by unfold selbergZ;rw [if_pos (mem_filter.mpr ⟨hIcc,hsq⟩)]
   have htot : (r.totient:ℝ)=(d.totient:ℝ)*((r/d).totient:ℝ):=by exact_mod_cast (hmul ▸ Nat.totient_mul hcop)
   have hmu : (μM r:ℝ) =
     (μM d:ℝ)*(μM (r/d):ℝ):=by
    exact_mod_cast (hmul ▸ ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop)
   have hmusq : (μM (r/d):ℝ)^2=1:=by
    have hor:=ArithmeticFunction.moebius_eq_or (r/d)
    have hne : μM (r/d)≠0 :=
     ArithmeticFunction.moebius_ne_zero_iff_squarefree.mpr hmsq
    rcases hor with h0 | h1 | hm1
    · exact absurd h0 hne
    · simp [h1]
    · simp [hm1]
   rw [hrz,htot,hmu]
   calc (μM (r/d):ℝ) *
         ((μM d:ℝ)*(μM (r/d):ℝ) /
           ((d.totient:ℝ)*((r/d).totient:ℝ)*sG D))
       = (μM (r/d):ℝ)^2 *
         ((μM d:ℝ)/((d.totient:ℝ)*((r/d).totient:ℝ)*sG D)):=by ring
     _ = (μM d:ℝ)/((d.totient:ℝ)*((r/d).totient:ℝ)*sG D):=by rw [hmusq,one_mul]
 rw [hsum_eq,mul_sum,mul_sum]
 refine scong rfl fun m _=>?_
 ring
lemma sL_1 (D:ℕ) (hD : 1≤ D) : sL D 1=1:=by
 have h1 : 1∈(Icc 1 D).filter Squarefree:=by simp [mem_filter,mem_Icc,hD]
 rw [selbergLam_formula D 1 h1]
 have hfilt : (Icc 1 (D/1)).filter (fun m=>Squarefree m∧Nat.Coprime 1 m) =
   (Icc 1 D).filter Squarefree:=by
  ext m;simp [Nat.coprime_one_left_eq_true]
 rw [hfilt]
 have hsumG : ∑ m∈(Icc 1 D).filter Squarefree,(1:ℝ)/m.totient=sG D:=rfl
 rw [hsumG]
 have hG:=(sG_pos D hD).ne'
 simp only [ArithmeticFunction.moebius_apply_one,Int.cast_one,Nat.totient_one,Nat.cast_one,
  div_one,mul_one]
 field_simp
lemma squarefree_div_totient_eq_sum_divisors (d:ℕ) (hd : Squarefree d) :
  (d:ℝ)/d.totient=∑ u∈d.divisors,(1:ℝ)/u.totient:=by
 have hd_pos : 0< d:=Nat.pos_of_ne_zero hd.ne_zero
 have hprod : (d:ℝ)/d.totient=∏ p∈d.primeFactors,(1+(1:ℝ)/((p:ℝ) - 1)):=by
  rw [squarefree_totient_eq_prod hd]
  have hd_prod : (d:ℝ)=∏ p∈d.primeFactors,(p:ℝ):=by rw [← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hd]
  rw [hd_prod,← prod_div_distrib]
  refine pcong rfl fun p hp=>?_
  have hp1 : (1:ℝ)< p:=by exact_mod_cast (zzE hp).one_lt
  have hne : (p:ℝ) - 1≠0:=by linarith
  field_simp;ring
 rw [hprod,Finset.prod_one_add]
 refine sum_bij (fun s _=>∏ p∈s,p) ?_ ?_ ?_ ?_
 ·
  intro s hs
  have hsub:=mem_powerset.mp hs
  refine Nat.mem_divisors.mpr ⟨?_,hd.ne_zero⟩
  rw [← Nat.prod_primeFactors_of_squarefree hd]
  exact prod_dvd_prod_of_subset _ _ id hsub
 ·
  intro s₁ hs₁ s₂ hs₂ hprod_eq
  have hsub1:=mem_powerset.mp hs₁
  have hsub2:=mem_powerset.mp hs₂
  ext p
  have hp_mem : ∀ s⊆d.primeFactors,p∈s↔p.Prime∧p ∣ ∏ q∈s,q:=by
   intro s hsub
   constructor
   ·
    intro hps
    exact ⟨zzE (hsub hps),Finset.dvd_prod_of_mem (fun q=>q) hps⟩
   ·
    rintro ⟨hp,hdvd⟩
    obtain ⟨q,hq,hqp⟩:=(hp.prime.dvd_finsetProd_iff _).mp hdvd
    have hqprime:=zzE (hsub hq)
    have:=(Nat.prime_dvd_prime_iff_eq hp hqprime).mp hqp
    exact this ▸ hq
  rw [hp_mem s₁ hsub1,hp_mem s₂ hsub2,hprod_eq]
 ·
  intro u hu
  have hud:=Nat.dvd_of_mem_divisors hu
  have hu_sq : Squarefree u:=hd.squarefree_of_dvd hud
  refine ⟨u.primeFactors,mem_powerset.mpr (Nat.primeFactors_mono hud hd.ne_zero),?_⟩
  exact Nat.prod_primeFactors_of_squarefree hu_sq
 ·
  intro s hs
  have hsub:=mem_powerset.mp hs
  have hsq : Squarefree (∏ p∈s,p) :=
   hd.squarefree_of_dvd (by
    rw [← Nat.prod_primeFactors_of_squarefree hd]
    exact prod_dvd_prod_of_subset _ _ id hsub)
  have hpf : (∏ p∈s,p).primeFactors=s:=by
   ext p
   have hpos : 0< ∏ q∈s,q :=
    prod_pos fun q hq=>(zzE (hsub hq)).pos
   simp only [Nat.mem_primeFactors]
   constructor
   ·
    rintro ⟨hp,hdvd,_⟩
    obtain ⟨q,hq,hqp⟩:=(hp.prime.dvd_finsetProd_iff _).mp hdvd
    have:=(Nat.prime_dvd_prime_iff_eq hp (zzE (hsub hq))).mp hqp
    exact this ▸ hq
   ·
    intro hps
    exact ⟨zzE (hsub hps),Finset.dvd_prod_of_mem (fun q=>q) hps,hpos.ne'⟩
  rw [squarefree_totient_eq_prod hsq,hpf,prod_div_distrib,prod_const_one]
lemma asL_le1 (D d:ℕ) (hD : 1≤ D) : |sL D d| ≤ 1:=by
 by_cases hd : d∈(Icc 1 D).filter Squarefree
 ·
  rw [selbergLam_formula D d hd]
  have hd_sq:=(mem_filter.mp hd).2
  have hG_pos:=sG_pos D hD
  have hmu_le : |(μM d:ℝ)| ≤ 1:=by
   rcases ArithmeticFunction.moebius_eq_or d with h | h | h <;> simp [h]
  have hsum_nn : 0≤ ∑ m∈(Icc 1 (D/d)).filter (fun m=>Squarefree m∧d.Coprime m),
    (1:ℝ)/m.totient:=snn fun _ _=>by positivity
  have hprod_le : ((d:ℝ)/d.totient) *
    ∑ m∈(Icc 1 (D/d)).filter (fun m=>Squarefree m∧d.Coprime m),
     (1:ℝ)/m.totient≤ sG D:=by
   rw [squarefree_div_totient_eq_sum_divisors d hd_sq,sum_mul]
   simp_rw [mul_sum]
   rw [← Finset.sum_product']
   let P_d:=d.divisors ×ˢ (Icc 1 (D/d)).filter (fun m=>Squarefree m∧d.Coprime m)
   have hinj : Set.InjOn (fun p : ℕ × ℕ=>p.1*p.2) (P_d : Set (ℕ × ℕ)):=by
    intro ⟨u₁,m₁⟩ h1 ⟨u₂,m₂⟩ h2 heq
    simp only [mem_coe,P_d,mem_product,Nat.mem_divisors,mem_filter] at h1 h2
    dsimp only at heq
    have hcop1 : u₁.Coprime m₁:=h1.2.2.2.coprime_dvd_left h1.1.1
    have hcop2 : u₂.Coprime m₂:=h2.2.2.2.coprime_dvd_left h2.1.1
    have hcop12 : u₁.Coprime m₂:=h2.2.2.2.coprime_dvd_left h1.1.1
    have hcop21 : u₂.Coprime m₁:=h1.2.2.2.coprime_dvd_left h2.1.1
    have hu12 : u₁ ∣ u₂:=hcop12.dvd_of_dvd_mul_right (heq ▸ dvd_mul_right u₁ m₁)
    have hu21 : u₂ ∣ u₁:=hcop21.dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right u₂ m₂)
    have hu : u₁=u₂:=Nat.dvd_antisymm hu12 hu21
    have hu_pos : 0< u₁:=Nat.pos_of_ne_zero (fun h0=>by simp [h0] at h1)
    have hm : m₁=m₂:=Nat.eq_of_mul_eq_mul_left hu_pos (hu ▸ heq)
    exact Prod.ext hu hm
   have hterm : ∀ p∈P_d,(1:ℝ)/p.1.totient*((1:ℝ)/p.2.totient) =
     (1:ℝ)/(p.1*p.2).totient:=by
    intro ⟨u,m⟩ hp
    simp only [P_d,mem_product,Nat.mem_divisors,mem_filter] at hp
    have hcop : u.Coprime m:=hp.2.2.2.coprime_dvd_left hp.1.1
    rw [Nat.totient_mul hcop];push_cast;ring
   have heq_img : ∑ p∈P_d,(1:ℝ)/p.1.totient*((1:ℝ)/p.2.totient) =
     ∑ r∈P_d.image (fun p=>p.1*p.2),(1:ℝ)/r.totient:=by
    rw [sum_image (fun a ha b hb h=>hinj ha hb h)]
    exact scong rfl hterm
   rw [heq_img]
   refine slss ?_ (fun _ _ _=>by positivity)
   intro r hr
   obtain ⟨⟨u,m⟩,hp,rfl⟩:=mem_image.mp hr
   simp only [P_d,mem_product,Nat.mem_divisors,mem_filter,mem_Icc] at hp
   have hu_pos : 0< u:=Nat.pos_of_ne_zero (fun h0=>by rw [h0,zero_dvd_iff] at hp;exact hp.1.2 hp.1.1)
   have hu_le : u≤ d:=Nat.le_of_dvd (Nat.pos_of_ne_zero hp.1.2) hp.1.1
   have hum_le : u*m≤ D:=(Nat.mul_le_mul hu_le hp.2.1.2).trans (Nat.mul_div_le D d)
   have hcop : u.Coprime m:=hp.2.2.2.coprime_dvd_left hp.1.1
   have hu_sq : Squarefree u:=hd_sq.squarefree_of_dvd hp.1.1
   have hum_sq : Squarefree (u*m):=Nat.squarefree_mul_iff.mpr ⟨hcop,hu_sq,hp.2.2.1⟩
   exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hu_pos hp.2.1.1,hum_le⟩,hum_sq⟩
  have hmain : |(μM d:ℝ)*((d:ℝ)/d.totient)/sG D *
    ∑ m∈(Icc 1 (D/d)).filter (fun m=>Squarefree m∧d.Coprime m),(1:ℝ)/m.totient| ≤ 1:=by
   have hre : (μM d:ℝ)*((d:ℝ)/d.totient)/sG D *
     ∑ m∈(Icc 1 (D/d)).filter (fun m=>Squarefree m∧d.Coprime m),(1:ℝ)/m.totient =
     (μM d:ℝ)*((((d:ℝ)/d.totient) *
      ∑ m∈(Icc 1 (D/d)).filter (fun m=>Squarefree m∧d.Coprime m),(1:ℝ)/m.totient) /
      sG D):=by ring
   rw [hre,abs_mul,abs_of_nonneg (dnn (mnn (by positivity) hsum_nn) hG_pos.le)]
   have hdiv : (((d:ℝ)/d.totient) *
     ∑ m∈(Icc 1 (D/d)).filter (fun m=>Squarefree m∧d.Coprime m),(1:ℝ)/m.totient) /
     sG D≤ 1:=(div_le_one hG_pos).mpr hprod_le
   nlinarith [ann (μM d:ℝ)]
  exact hmain
 · rw [selbergLam_eq_zero_of_not_mem D d hd,abs_zero];norm_num
lemma sum_selbergLam_div_eq_selbergZ (D r:ℕ) (hr : 1≤ r) :
  ∑ d∈(Icc 1 D).filter (fun d=>r ∣ d),sL D d/d=selbergZ D r:=by
 have h1 : ∑ d∈(Icc 1 D).filter (fun d=>r ∣ d),sL D d/d =
   ∑ d∈(Icc 1 D).filter (fun d=>r ∣ d),
    ∑ t∈(Icc 1 D).filter (fun t=>d ∣ t),
     (μM (t/d):ℝ)*selbergZ D t:=by
  refine scong rfl fun d hd=>?_
  have hdI:=(mem_filter.mp hd).1
  have hd_pos : (0:ℝ)< d:=by exact_mod_cast (mem_Icc.mp hdI).1
  by_cases hsq : Squarefree d
  ·
   unfold sL
   rw [if_pos (mem_filter.mpr ⟨hdI,hsq⟩)]
   field_simp
  ·
   rw [selbergLam_eq_zero_of_not_mem D d (fun h=>hsq (mem_filter.mp h).2),zero_div]
   symm
   refine Finset.sum_eq_zero fun t ht=>?_
   have hdt:=(mem_filter.mp ht).2
   have htz0 : selbergZ D t=0:=by
    unfold selbergZ;rw [if_neg]
    intro hmem
    exact hsq ((mem_filter.mp hmem).2.squarefree_of_dvd hdt)
   rw [htz0,mul_zero]
 rw [h1]
 have hswap : ∑ d∈(Icc 1 D).filter (fun d=>r ∣ d),
   ∑ t∈(Icc 1 D).filter (fun t=>d ∣ t),
    (μM (t/d):ℝ)*selbergZ D t =
   ∑ t∈(Icc 1 D).filter (fun t=>r ∣ t),
    (∑ d∈(Icc 1 D).filter (fun d=>r ∣ d∧d ∣ t),
     (μM (t/d):ℝ))*selbergZ D t:=by
  have hl : ∀ d∈(Icc 1 D).filter (fun d=>r ∣ d),
    ∑ t∈(Icc 1 D).filter (fun t=>d ∣ t),
     (μM (t/d):ℝ)*selbergZ D t =
    ∑ t∈Icc 1 D,if d ∣ t then (μM (t/d):ℝ)*selbergZ D t else 0 :=
   fun d _=>sum_filter _ _
  have hpush : ∑ d∈Icc 1 D,
    (if r ∣ d then ∑ t∈Icc 1 D,
     if d ∣ t then (μM (t/d):ℝ)*selbergZ D t else 0 else 0) =
    ∑ d∈Icc 1 D,∑ t∈Icc 1 D,
     if r ∣ d then (if d ∣ t then (μM (t/d):ℝ)*selbergZ D t else 0) else 0 :=
   scong rfl fun d _=>by split_ifs <;> simp
  rw [scong rfl hl,sum_filter,hpush,sum_comm]
  have hr1 : ∑ t∈Icc 1 D,∑ d∈Icc 1 D,
    (if r ∣ d then (if d ∣ t then (μM (t/d):ℝ)*selbergZ D t else 0) else 0) =
    ∑ t∈(Icc 1 D).filter (fun t=>r ∣ t),
     ∑ d∈(Icc 1 D).filter (fun d=>r ∣ d∧d ∣ t),
      (μM (t/d):ℝ)*selbergZ D t:=by
   rw [sum_filter]
   refine scong rfl fun t _=>?_
   split_ifs with hrt
   ·
    rw [sum_filter]
    refine scong rfl fun d _=>?_
    by_cases h1 : r ∣ d <;> by_cases h2 : d ∣ t <;> simp [h1,h2]
   ·
    refine Finset.sum_eq_zero fun d _=>?_
    split_ifs with h1 h2
    · exact absurd (h1.trans h2) hrt
    · rfl
    · rfl
  rw [hr1]
  refine scong rfl fun t _=>(sum_mul _ _ _).symm
 rw [hswap]
 have hinner : ∀ t∈(Icc 1 D).filter (fun t=>r ∣ t),
   ∑ d∈(Icc 1 D).filter (fun d=>r ∣ d∧d ∣ t),
    (μM (t/d):ℝ)=if t=r then 1 else 0:=by
  intro t ht
  have htI:=(mem_filter.mp ht).1
  have hrt:=(mem_filter.mp ht).2
  have ht_pos : 0< t:=(mem_Icc.mp htI).1
  have hbij : ∑ d∈(Icc 1 D).filter (fun d=>r ∣ d∧d ∣ t),
    (μM (t/d):ℝ) =
    ∑ u∈(t/r).divisors,(μM u:ℝ):=by
   refine sum_bij (fun d _=>t/d) ?_ ?_ ?_ ?_
   ·
    intro d hd
    have ⟨hrd,hdt⟩:=(mem_filter.mp hd).2
    have hd_pos : 0< d:=(mem_Icc.mp (mem_filter.mp hd).1).1
    have htr_pos : 0< t/r:=Nat.div_pos (Nat.le_of_dvd ht_pos hrt) hr
    refine Nat.mem_divisors.mpr ⟨?_,htr_pos.ne'⟩
    obtain ⟨a,rfl⟩:=hrd
    obtain ⟨b,hb⟩:=hdt
    have ha_pos : 0< a:=Nat.pos_of_ne_zero (fun h0=>by simp [h0] at hd_pos)
    have hdiv1 : t/(r*a)=b:=by rw [hb];exact Nat.mul_div_right b (Nat.mul_pos hr ha_pos)
    have hdiv2 : t/r=a*b:=by rw [hb,mul_assoc];exact Nat.mul_div_right (a*b) hr
    rw [hdiv1,hdiv2]
    exact dvd_mul_left b a
   ·
    intro d₁ hd₁ d₂ hd₂ h
    have h1:=(mem_filter.mp hd₁).2.2
    have h2:=(mem_filter.mp hd₂).2.2
    have h1_pos : 0< t/d₁:=Nat.div_pos (Nat.le_of_dvd ht_pos h1) (mem_Icc.mp (mem_filter.mp hd₁).1).1
    have hmul1 : d₁*(t/d₁)=t:=Nat.mul_div_cancel' h1
    have hmul2 : d₂*(t/d₂)=t:=Nat.mul_div_cancel' h2
    rw [← h] at hmul2
    exact Nat.eq_of_mul_eq_mul_right h1_pos (hmul1.trans hmul2.symm)
   ·
    intro u hu
    have hud:=Nat.dvd_of_mem_divisors hu
    have hu_pos : 0< u:=Nat.pos_of_ne_zero (fun h0=>by
     rw [h0,zero_dvd_iff] at hud
     exact (Nat.div_pos (Nat.le_of_dvd ht_pos hrt) hr).ne' hud)
    obtain ⟨a,ha⟩:=hud
    have hta : t=(r*a)*u:=by
     have:=(Nat.mul_div_cancel' hrt).symm
     rw [ha] at this
     linarith
    have ha_pos : 0< a:=by
     rcases Nat.eq_zero_or_pos a with rfl | hpos
     · simp at hta;omega
     · exact hpos
    have hra_pos : 1≤ r*a:=Nat.mul_pos hr ha_pos
    have hra_le : r*a≤ D :=
     (Nat.le_of_dvd ht_pos ⟨u,hta⟩).trans (mem_Icc.mp htI).2
    refine ⟨r*a,mem_filter.mpr ⟨mem_Icc.mpr ⟨hra_pos,hra_le⟩,dvd_mul_right r a,⟨u,hta⟩⟩,?_⟩
    rw [hta]
    exact Nat.mul_div_right u hra_pos
   · intro _ _;rfl
  rw [hbij]
  have hmu_sum : ∑ u∈(t/r).divisors,(μM u:ℤ)=if t/r=1 then 1 else 0:=by
   have hz:=congrArg (fun f=>f (t/r)) ArithmeticFunction.moebius_mul_coe_zeta
   rw [ArithmeticFunction.mul_apply,ArithmeticFunction.one_apply,
     Nat.sum_divisorsAntidiagonal (f:=fun x y=>μM x*(ArithmeticFunction.zeta : ArithmeticFunction ℤ) y)] at hz
   rw [← hz]
   refine scong rfl fun d hd=>?_
   have hd_pos : 0< t/r/d :=
    Nat.div_pos (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd ht_pos hrt) hr) (Nat.dvd_of_mem_divisors hd))
     (Nat.pos_of_mem_divisors hd)
   simp [ArithmeticFunction.natCoe_apply,ArithmeticFunction.zeta_apply,hd_pos.ne']
  have hcast : ∑ u∈(t/r).divisors,(μM u:ℝ) =
    ((∑ u∈(t/r).divisors,(μM u:ℤ):ℤ):ℝ):=by push_cast;rfl
  rw [hcast,hmu_sum]
  have hiff : t/r=1↔t=r:=by
   constructor
   ·
    intro h1;calc t=r*(t/r):=(Nat.mul_div_cancel' hrt).symm
     _ = r:=by rw [h1,mul_one]
   · rintro rfl;exact Nat.div_self hr
  by_cases heq : t=r
  · rw [if_pos heq,if_pos (hiff.mpr heq)];norm_num
  · rw [if_neg heq,if_neg (mt hiff.mp heq)];norm_num
 rw [scong rfl (fun t ht=>by rw [hinner t ht])]
 by_cases hrD : r≤ D
 ·
  have hrmem : r∈(Icc 1 D).filter (fun t=>r ∣ t) :=
   mem_filter.mpr ⟨mem_Icc.mpr ⟨hr,hrD⟩,dvd_refl r⟩
  rw [sum_eq_single r]
  · simp
  · intro t _ hne;simp [hne]
  · intro habs;exact absurd hrmem habs
 ·
  have hzero : ∀ t∈(Icc 1 D).filter (fun t=>r ∣ t),
    (if t=r then (1:ℝ) else 0)*selbergZ D t=0:=by
   intro t ht
   have htD:=(mem_Icc.mp (mem_filter.mp ht).1).2
   have hne : t≠r:=by omega
   simp [hne]
  rw [Finset.sum_eq_zero hzero]
  unfold selbergZ
  rw [if_neg]
  intro hmem
  exact hrD (mem_Icc.mp (mem_filter.mp hmem).1).2
noncomputable def sN (D n:ℕ):ℝ:=
 sG D*(∑ d∈(Icc 1 D).filter (fun d=>d ∣ n),sL D d)^2
lemma sN_nn (D n:ℕ) (hD : 1≤ D) : 0≤ sN D n :=
 mnn (sG_pos D hD).le (sq_nonneg _)
lemma sN_sift (D n:ℕ) (hD : 1≤ D) (hn : 1≤ n)
  (hsift : ∀ p∈n.primeFactors,D< p) : sN D n=sG D:=by
 unfold sN
 have hfilt : (Icc 1 D).filter (fun d=>d ∣ n)={1}:=by
  ext d
  simp only [mem_filter,mem_Icc,mem_singleton]
  constructor
  ·
   rintro ⟨⟨hd1,hdD⟩,hdn⟩
   by_contra hne
   obtain ⟨p,hp,hpd⟩:=Nat.exists_prime_and_dvd hne
   have hpn : p ∣ n:=hpd.trans hdn
   have hp_mem : p∈n.primeFactors:=Nat.mem_primeFactors.mpr ⟨hp,hpn,by omega⟩
   have hgt:=hsift p hp_mem
   have hle : p≤ d:=Nat.le_of_dvd (by omega) hpd
   omega
  ·
   rintro rfl
   exact ⟨⟨le_rfl,hD⟩,one_dvd n⟩
 rw [hfilt,Finset.sum_singleton,sL_1 D hD,one_pow,mul_one]
lemma sN_exp (D n:ℕ) :
  sN D n=sG D *
   ∑ a∈Icc 1 D,∑ b∈Icc 1 D,
    if zzD a b ∣ n then sL D a*sL D b else 0:=by
 unfold sN
 congr 1
 rw [sq,sum_filter,sum_mul]
 refine scong rfl fun a _=>?_
 rw [mul_sum]
 by_cases ha : a ∣ n
 ·
  rw [if_pos ha]
  refine scong rfl fun b _=>?_
  by_cases hb : b ∣ n
  · simp [hb,Nat.lcm_dvd ha hb]
  ·
   have hnlcm : ¬ zzD a b ∣ n:=fun h=>hb ((Nat.dvd_lcm_right a b).trans h)
   simp [hb,hnlcm]
 ·
  rw [if_neg ha]
  refine scong rfl fun b _=>?_
  have hnlcm : ¬ zzD a b ∣ n:=fun h=>ha ((Nat.dvd_lcm_left a b).trans h)
  simp [hnlcm]
noncomputable def sS (D q:ℕ):ℝ:=
 ∑ a∈Icc 1 D,∑ b∈Icc 1 D,
  if q ∣ zzD a b then sL D a*sL D b/(zzD a b:ℝ) else 0
lemma sS_0nsq (D q:ℕ) (hq : ¬ Squarefree q) : sS D q=0:=by
 unfold sS
 refine Finset.sum_eq_zero fun a ha=>Finset.sum_eq_zero fun b hb=>?_
 split_ifs with hdvd
 ·
  by_cases ha_sq : Squarefree a
  ·
   by_cases hb_sq : Squarefree b
   ·
    exfalso
    have hlcm_sq : Squarefree (zzD a b):=by
     rw [Nat.squarefree_iff_prime_squarefree]
     intro p hp hpp
     have hlcm_ne : zzD a b≠0:=Nat.lcm_ne_zero ha_sq.ne_zero hb_sq.ne_zero
     have h2le : 2≤ (zzD a b).factorization p :=
      (hp.pow_dvd_iff_le_factorization hlcm_ne).mp (by rwa [sq])
     rw [Nat.factorization_lcm ha_sq.ne_zero hb_sq.ne_zero,Finsupp.sup_apply] at h2le
     rcases le_max_iff.mp h2le with h | h
     ·
      exact hp.ne_one (Nat.isUnit_iff.mp (ha_sq p (by
       rw [← sq];exact (hp.pow_dvd_iff_le_factorization ha_sq.ne_zero).mpr h)))
     ·
      exact hp.ne_one (Nat.isUnit_iff.mp (hb_sq p (by
       rw [← sq];exact (hp.pow_dvd_iff_le_factorization hb_sq.ne_zero).mpr h)))
    exact hq (hlcm_sq.squarefree_of_dvd hdvd)
   · rw [selbergLam_eq_zero_of_not_mem D b (fun h=>hb_sq (mem_filter.mp h).2),mul_zero,zero_div]
  · rw [selbergLam_eq_zero_of_not_mem D a (fun h=>ha_sq (mem_filter.mp h).2),zero_mul,zero_div]
 · rfl
lemma gcd_indicator_lcm_identity (q a b:ℕ) (hq : Squarefree q) (ha : Squarefree a) (hb : Squarefree b) :
  (if q ∣ zzD a b then (zzA a b:ℝ) else 0) =
   (∑ g∈(zzA a b).divisors.filter (fun g=>g.Coprime q),(g.totient:ℝ)) *
   ∏ p∈q.primeFactors,
    ((if p ∣ a then (1:ℝ) else 0)+(if p ∣ b then (1:ℝ) else 0) +
     ((p:ℝ) - 2)*(if p ∣ a then (1:ℝ) else 0)*(if p ∣ b then (1:ℝ) else 0)):=by
 set m:=zzA a b
 have hm_sq : Squarefree m:=ha.squarefree_of_dvd (Nat.gcd_dvd_left a b)
 have hm_pos : 0< m:=Nat.pos_of_ne_zero hm_sq.ne_zero
 have ha_pos : 0< a:=Nat.pos_of_ne_zero ha.ne_zero
 have hb_pos : 0< b:=Nat.pos_of_ne_zero hb.ne_zero
 have hlcm_ne : zzD a b≠0:=Nat.lcm_ne_zero ha.ne_zero hb.ne_zero
 by_cases hdvd : q ∣ zzD a b
 ·
  rw [if_pos hdvd]
  set m_cop:=∏ p∈m.primeFactors.filter (fun p=>p ∉ q.primeFactors),p
  set m_q:=∏ p∈m.primeFactors.filter (fun p=>p∈q.primeFactors),p
  have hm_eq : m=m_cop*m_q:=by
   rw [← Nat.prod_primeFactors_of_squarefree hm_sq]
   exact (prod_filter_mul_prod_filter_not m.primeFactors (fun p=>p ∉ q.primeFactors) id).symm
    |>.trans (by simp [m_cop,m_q])
  have hdiv_eq : m.divisors.filter (fun g=>g.Coprime q)=m_cop.divisors:=by
   have hm_cop_pos : 0< m_cop :=
    prod_pos fun p hp=>(zzE (mem_filter.mp hp).1).pos
   have hm_cop_dvd : m_cop ∣ m:=⟨m_q,hm_eq⟩
   have hm_cop_cop : m_cop.Coprime q:=by
    refine Nat.Coprime.prod_left fun p hp=>?_
    have hprime:=zzE (mem_filter.mp hp).1
    have hnotq:=(mem_filter.mp hp).2
    refine hprime.coprime_iff_not_dvd.mpr fun hpq=>hnotq ?_
    exact Nat.mem_primeFactors.mpr ⟨hprime,hpq,hq.ne_zero⟩
   ext g
   simp only [mem_filter,Nat.mem_divisors]
   constructor
   ·
    rintro ⟨⟨hgm,_⟩,hgq⟩
    have hg_sq : Squarefree g:=hm_sq.squarefree_of_dvd hgm
    refine ⟨?_,hm_cop_pos.ne'⟩
    rw [← Nat.prod_primeFactors_of_squarefree hg_sq]
    refine prod_dvd_prod_of_subset _ _ id ?_
    intro p hp
    have hprime:=zzE hp
    have hpg : p ∣ g:=Nat.dvd_of_mem_primeFactors hp
    refine mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hprime,hpg.trans hgm,hm_pos.ne'⟩,?_⟩
    intro hpq
    have hpdvdq : p ∣ q:=Nat.dvd_of_mem_primeFactors hpq
    have h1 : p ∣ Nat.gcd g q:=Nat.dvd_gcd hpg hpdvdq
    rw [hgq.gcd_eq_one] at h1
    exact hprime.ne_one (Nat.dvd_one.mp h1)
   ·
    rintro ⟨hgd,_⟩
    exact ⟨⟨hgd.trans hm_cop_dvd,hm_pos.ne'⟩,hm_cop_cop.coprime_dvd_left hgd⟩
  have hsum_cop : (∑ g∈m.divisors.filter (fun g=>g.Coprime q),(g.totient:ℝ))=(m_cop:ℝ):=by
   rw [hdiv_eq]
   exact_mod_cast Nat.sum_totient m_cop
  have hprod_q : ∏ p∈q.primeFactors,
    ((if p ∣ a then (1:ℝ) else 0)+(if p ∣ b then (1:ℝ) else 0) +
     ((p:ℝ) - 2)*(if p ∣ a then (1:ℝ) else 0)*(if p ∣ b then (1:ℝ) else 0))=(m_q:ℝ):=by
   have hterm : ∀ p∈q.primeFactors,
      ((if p ∣ a then (1:ℝ) else 0)+(if p ∣ b then (1:ℝ) else 0) +
       ((p:ℝ) - 2)*(if p ∣ a then (1:ℝ) else 0)*(if p ∣ b then (1:ℝ) else 0)) =
      if p ∣ m then (p:ℝ) else 1:=by
    intro p hp
    have hprime:=zzE hp
    have hp_lcm : p ∣ zzD a b:=(Nat.dvd_of_mem_primeFactors hp).trans hdvd
    have hor : p ∣ a∨p ∣ b:=by
      have:=(hp_lcm.trans (Nat.lcm_dvd_mul a b))
      exact hprime.dvd_mul.mp this
    by_cases hpa : p ∣ a <;> by_cases hpb : p ∣ b
    ·
      have hpm : p ∣ m:=Nat.dvd_gcd hpa hpb
      simp [hpa,hpb,hpm];ring
    ·
      have hpm : ¬ p ∣ m:=fun h=>hpb (h.trans (Nat.gcd_dvd_right a b))
      simp [hpa,hpb,hpm]
    ·
      have hpm : ¬ p ∣ m:=fun h=>hpa (h.trans (Nat.gcd_dvd_left a b))
      simp [hpa,hpb,hpm]
    · exfalso;rcases hor with h | h <;> contradiction
   rw [pcong rfl hterm,Finset.prod_ite,prod_const_one,mul_one]
   have hfilt_eq : q.primeFactors.filter (fun p=>p ∣ m)=m.primeFactors.filter (fun p=>p∈q.primeFactors):=by
    ext p
    simp only [mem_filter,Nat.mem_primeFactors]
    exact ⟨fun ⟨⟨hp,hpq,hq0⟩,hpm⟩=>⟨⟨hp,hpm,hm_pos.ne'⟩,hp,hpq,hq0⟩,
        fun ⟨⟨hp,hpm,_⟩,_,hpq,hq0⟩=>⟨⟨hp,hpq,hq0⟩,hpm⟩⟩
   rw [hfilt_eq]
   simp [m_q,Nat.cast_prod]
  rw [hsum_cop,hprod_q]
  exact_mod_cast hm_eq
 ·
  rw [if_neg hdvd]
  have hex : ∃ p∈q.primeFactors,¬ p ∣ a∧¬ p ∣ b:=by
   by_contra hall
   push Not at hall
   have hqdvd : q ∣ zzD a b:=by
    rw [← Nat.prod_primeFactors_of_squarefree hq]
    refine nat_prod_dvd_of_coprime _ _ _ ?_ ?_
    ·
      intro p hp r hr hpr
      exact (Nat.coprime_primes (zzE hp) (zzE hr)).mpr hpr
    ·
      intro p hp
      by_cases hpa : p ∣ a
      · exact hpa.trans (Nat.dvd_lcm_left a b)
      · exact (hall p hp hpa).trans (Nat.dvd_lcm_right a b)
   exact hdvd hqdvd
  obtain ⟨p,hp,hpa,hpb⟩:=hex
  have hzero : ∏ r∈q.primeFactors,
    ((if r ∣ a then (1:ℝ) else 0)+(if r ∣ b then (1:ℝ) else 0) +
     ((r:ℝ) - 2)*(if r ∣ a then (1:ℝ) else 0)*(if r ∣ b then (1:ℝ) else 0))=0:=by
   refine prod_eq_zero hp ?_
   simp [hpa,hpb]
  rw [hzero,mul_zero]
lemma selbergS_one (D:ℕ) (hD : 1≤ D) : sS D 1=1/sG D:=by
 unfold sS
 have h1 : ∀ a∈Icc 1 D,∀ b∈Icc 1 D,
   (if 1 ∣ zzD a b then sL D a*sL D b/(zzD a b:ℝ) else 0) =
   ∑ g∈Icc 1 D,(g.totient:ℝ) *
    (if g ∣ a then sL D a/(a:ℝ) else 0) *
    (if g ∣ b then sL D b/(b:ℝ) else 0):=by
  intro a ha b hb
  rw [if_pos (one_dvd _)]
  have ha_pos : 0< a:=(mem_Icc.mp ha).1
  have hb_pos : 0< b:=(mem_Icc.mp hb).1
  have hab_gcd : (zzA a b:ℝ)/((a:ℝ)*b)=1/(zzD a b:ℝ):=by
   have hmul : (zzA a b:ℝ)*(zzD a b:ℝ)=(a:ℝ)*b:=by exact_mod_cast Nat.gcd_mul_lcm a b
   have hlcm_ne : (zzD a b:ℝ)≠0:=by exact_mod_cast Nat.lcm_ne_zero ha_pos.ne' hb_pos.ne'
   have ha_ne : (a:ℝ)≠0:=by positivity
   have hb_ne : (b:ℝ)≠0:=by positivity
   field_simp
   linarith
  have htot : (zzA a b:ℝ)=∑ g∈Icc 1 D,
    if g ∣ a∧g ∣ b then (g.totient:ℝ) else 0:=by
   have hsub : (zzA a b).divisors=(Icc 1 D).filter (fun g=>g ∣ a∧g ∣ b):=by
    ext g
    simp only [Nat.mem_divisors,mem_filter,mem_Icc,Nat.dvd_gcd_iff]
    constructor
    ·
     rintro ⟨⟨hga,hgb⟩,hne⟩
     have hg_pos : 0< g:=Nat.pos_of_ne_zero (fun h0=>by rw [h0,zero_dvd_iff] at hga;omega)
     have hg_le : g≤ D:=(Nat.le_of_dvd ha_pos hga).trans (mem_Icc.mp ha).2
     exact ⟨⟨hg_pos,hg_le⟩,hga,hgb⟩
    ·
     rintro ⟨_,hga,hgb⟩
     exact ⟨⟨hga,hgb⟩,(Nat.gcd_pos_of_pos_left b ha_pos).ne'⟩
   rw [← sum_filter,← hsub]
   exact_mod_cast (Nat.sum_totient (zzA a b)).symm
  calc sL D a*sL D b/(zzD a b:ℝ)
      = sL D a*sL D b*(1/(zzD a b:ℝ)):=by ring
    _ = sL D a*sL D b*((zzA a b:ℝ)/((a:ℝ)*b)):=by rw [← hab_gcd]
    _ = (zzA a b:ℝ)*(sL D a/a)*(sL D b/b):=by ring
    _ = (∑ g∈Icc 1 D,if g ∣ a∧g ∣ b then (g.totient:ℝ) else 0) *
        (sL D a/a)*(sL D b/b):=by rw [htot]
    _ = ∑ g∈Icc 1 D,(g.totient:ℝ) *
        (if g ∣ a then sL D a/a else 0) *
        (if g ∣ b then sL D b/b else 0):=by
        rw [sum_mul,sum_mul]
        refine scong rfl fun g _=>?_
        by_cases hga : g ∣ a <;> by_cases hgb : g ∣ b <;> simp [hga,hgb]
 rw [scong rfl fun a ha=>scong rfl fun b hb=>h1 a ha b hb]
 have hswap : ∑ a∈Icc 1 D,∑ b∈Icc 1 D,∑ g∈Icc 1 D,
   (g.totient:ℝ)*(if g ∣ a then sL D a/a else 0) *
    (if g ∣ b then sL D b/b else 0) =
   ∑ g∈Icc 1 D,(g.totient:ℝ) *
    (∑ a∈(Icc 1 D).filter (fun a=>g ∣ a),sL D a/a) *
    (∑ b∈(Icc 1 D).filter (fun b=>g ∣ b),sL D b/b):=by
  calc ∑ a∈Icc 1 D,∑ b∈Icc 1 D,∑ g∈Icc 1 D,
        (g.totient:ℝ)*(if g ∣ a then sL D a/a else 0) *
          (if g ∣ b then sL D b/b else 0)
      = ∑ a∈Icc 1 D,∑ g∈Icc 1 D,∑ b∈Icc 1 D,
        (g.totient:ℝ)*(if g ∣ a then sL D a/a else 0) *
          (if g ∣ b then sL D b/b else 0) :=
        scong rfl fun a _=>sum_comm
    _ = ∑ g∈Icc 1 D,∑ a∈Icc 1 D,∑ b∈Icc 1 D,
        (g.totient:ℝ)*(if g ∣ a then sL D a/a else 0) *
          (if g ∣ b then sL D b/b else 0):=sum_comm
    _ = _:=by
        refine scong rfl fun g _=>?_
        simp_rw [← mul_sum]
        rw [← sum_mul,← mul_sum,sum_filter]
 rw [hswap]
 have hterm_g : ∀ g∈Icc 1 D,
   (g.totient:ℝ) *
    (∑ a∈(Icc 1 D).filter (fun a=>g ∣ a),sL D a/a) *
    (∑ b∈(Icc 1 D).filter (fun b=>g ∣ b),sL D b/b) =
   if Squarefree g then (1:ℝ)/(g.totient*(sG D)^2) else 0:=by
  intro g hg
  have hg1 : 1≤ g:=(mem_Icc.mp hg).1
  rw [sum_selbergLam_div_eq_selbergZ D g hg1]
  unfold selbergZ
  by_cases hsq : Squarefree g
  ·
   rw [if_pos (mem_filter.mpr ⟨hg,hsq⟩),if_pos hsq]
   have hmusq : (μM g:ℝ)^2=1:=by
    have hne:=ArithmeticFunction.moebius_ne_zero_iff_squarefree.mpr hsq
    rcases ArithmeticFunction.moebius_eq_or g with h0 | h1 | hm1
    · exact absurd h0 hne
    · simp [h1]
    · simp [hm1]
   have hphi_ne : (g.totient:ℝ)≠0:=by exact_mod_cast (Nat.totient_pos.mpr hg1).ne'
   have hG_ne : sG D≠0:=(sG_pos D hD).ne'
   calc (g.totient:ℝ)*((μM g:ℝ)/((g.totient:ℝ)*sG D)) *
         ((μM g:ℝ)/((g.totient:ℝ)*sG D))
       = (μM g:ℝ)^2/((g.totient:ℝ)*sG D^2):=by field_simp
     _ = 1/((g.totient:ℝ)*sG D^2):=by rw [hmusq]
  · rw [if_neg (fun h=>hsq (mem_filter.mp h).2),if_neg hsq];ring
 rw [scong rfl hterm_g,← sum_filter]
 have hfact : ∑ g∈(Icc 1 D).filter Squarefree,(1:ℝ)/(g.totient*sG D^2) =
   (∑ g∈(Icc 1 D).filter Squarefree,(1:ℝ)/g.totient)/sG D^2:=by
  rw [sum_div]
  refine scong rfl fun g _=>by ring
 rw [hfact]
 change sG D/sG D^2=1/sG D
 have hG_ne : sG D≠0:=(sG_pos D hD).ne'
 field_simp
lemma selbergS_eq_sum_fin3 (D q:ℕ) (hq : Squarefree q) :
  sS D q =
   ∑ f : q.primeFactors→Fin 3,
    (∏ p∈(Finset.univ : Finset q.primeFactors).filter (fun p=>f p=2),((p.1:ℝ) - 2)) *
    ∑ g∈(Icc 1 D).filter (fun g=>g.Coprime q),
     (g.totient:ℝ) *
     selbergZ D (g*∏ p∈(Finset.univ : Finset q.primeFactors).filter (fun p=>f p=0∨f p=2),p.1) *
     selbergZ D (g*∏ p∈(Finset.univ : Finset q.primeFactors).filter (fun p=>f p=1∨f p=2),p.1):=by
 let term (a b:ℕ) (p : q.primeFactors) (k : Fin 3):ℝ:=
  match k with
  | ⟨0,_⟩=>if p.1 ∣ a then 1 else 0
  | ⟨1,_⟩=>if p.1 ∣ b then 1 else 0
  | ⟨2,_⟩=>if p.1 ∣ a∧p.1 ∣ b then (p.1:ℝ) - 2 else 0
 let Af (f : q.primeFactors→Fin 3):ℕ:=
  ∏ p∈(Finset.univ : Finset q.primeFactors).filter (fun p=>f p=0∨f p=2),p.1
 let Bf (f : q.primeFactors→Fin 3):ℕ:=
  ∏ p∈(Finset.univ : Finset q.primeFactors).filter (fun p=>f p=1∨f p=2),p.1
 let cf (f : q.primeFactors→Fin 3):ℝ:=
  ∏ p∈(Finset.univ : Finset q.primeFactors).filter (fun p=>f p=2),((p.1:ℝ) - 2)
 have hqprod : q=∏ p∈(Finset.univ : Finset q.primeFactors),p.1 :=
  (Nat.prod_primeFactors_of_squarefree hq).symm.trans
   (Finset.prod_coe_sort q.primeFactors (fun p=>p)).symm
 have hS_dvd_q : ∀ (S : Finset q.primeFactors),(∏ p∈S,p.1) ∣ q:=fun S=>by
  calc ∏ p∈S,p.1 ∣ ∏ p∈(Finset.univ : Finset q.primeFactors),p.1 :=
        prod_dvd_prod_of_subset _ _ (fun p : q.primeFactors=>p.1) (subset_univ S)
    _ = q:=hqprod.symm
 have hAf_dvd_q : ∀ f,Af f ∣ q:=fun f=>hS_dvd_q _
 have hBf_dvd_q : ∀ f,Bf f ∣ q:=fun f=>hS_dvd_q _
 have hAf_pos : ∀ f,0< Af f:=fun f =>
  prod_pos fun p _=>(zzE p.2).pos
 have hBf_pos : ∀ f,0< Bf f:=fun f =>
  prod_pos fun p _=>(zzE p.2).pos
 have hdvd_subprod : ∀ (S : Finset q.primeFactors) (x:ℕ),
   (∏ p∈S,p.1) ∣ x↔∀ p∈S,p.1 ∣ x:=by
  intro S x
  constructor
  · intro h p hp;exact (Finset.dvd_prod_of_mem (fun r : q.primeFactors=>r.1) hp).trans h
  ·
   intro hall
   refine nat_prod_dvd_of_coprime S (fun r=>r.1) x ?_ hall
   intro p _ r _ hne
   have hp':=zzE p.2
   have hr':=zzE r.2
   exact (Nat.coprime_primes hp' hr').mpr (fun heq=>hne (Subtype.ext heq))
 have hprod_term : ∀ (a b:ℕ) (f : q.primeFactors→Fin 3),
   ∏ p : q.primeFactors,term a b p (f p) =
   if Af f ∣ a∧Bf f ∣ b then cf f else 0:=by
  intro a b f
  by_cases hAB : Af f ∣ a∧Bf f ∣ b
  ·
   rw [if_pos hAB]
   have hA:=(hdvd_subprod _ a).mp hAB.1
   have hB:=(hdvd_subprod _ b).mp hAB.2
   have hval : ∀ p : q.primeFactors,term a b p (f p)=if f p=2 then (p.1:ℝ) - 2 else 1:=by
    intro p
    by_cases h0 : f p=0
    ·
     have hpa : p.1 ∣ a:=hA p (mem_filter.mpr ⟨mem_univ p,Or.inl h0⟩)
     rw [h0];simp [term,hpa]
    ·
     by_cases h1 : f p=1
     ·
       have hpb : p.1 ∣ b:=hB p (mem_filter.mpr ⟨mem_univ p,Or.inl h1⟩)
       rw [h1];simp [term,hpb]
     ·
       have h2 : f p=2:=Fin.ext (by
         have hlt:=(f p).isLt
         have hv0 : (f p).val≠0:=fun h=>h0 (Fin.ext h)
         have hv1 : (f p).val≠1:=fun h=>h1 (Fin.ext h)
         omega)
       have hpa : p.1 ∣ a:=hA p (mem_filter.mpr ⟨mem_univ p,Or.inr h2⟩)
       have hpb : p.1 ∣ b:=hB p (mem_filter.mpr ⟨mem_univ p,Or.inr h2⟩)
       rw [h2];simp [term,hpa,hpb]
   rw [pcong rfl fun p _=>hval p,Finset.prod_ite,prod_const_one,mul_one]
  ·
   rw [if_neg hAB]
   have hex : ∃ p : q.primeFactors,term a b p (f p)=0:=by
    by_contra hall
    push Not at hall
    apply hAB
    constructor
    ·
     rw [hdvd_subprod]
     intro p hp
     have hne:=hall p
     rcases (mem_filter.mp hp).2 with h0 | h2
     · simp only [term,h0] at hne;by_contra hna;simp [hna] at hne
     · simp only [term,h2] at hne;by_contra hna;simp [hna] at hne
    ·
     rw [hdvd_subprod]
     intro p hp
     have hne:=hall p
     rcases (mem_filter.mp hp).2 with h1 | h2
     · simp only [term,h1] at hne;by_contra hnb;simp [hnb] at hne
     · simp only [term,h2] at hne;by_contra hnb;simp [hnb] at hne
   obtain ⟨p,hp0⟩:=hex
   exact prod_eq_zero (mem_univ p) hp0
 change sS D q =
   ∑ f : q.primeFactors→Fin 3,cf f *
    ∑ g∈(Icc 1 D).filter (fun g=>g.Coprime q),
     (g.totient:ℝ)*selbergZ D (g*Af f)*selbergZ D (g*Bf f)
 unfold sS
 have hterm_ab : ∀ a∈Icc 1 D,∀ b∈Icc 1 D,
   (if q ∣ zzD a b then sL D a*sL D b/(zzD a b:ℝ) else 0) =
   ∑ f : q.primeFactors→Fin 3,cf f *
    ∑ g∈(Icc 1 D).filter (fun g=>g.Coprime q),
     (g.totient:ℝ) *
     (if g*Af f ∣ a then sL D a/a else 0) *
     (if g*Bf f ∣ b then sL D b/b else 0):=by
  intro a ha b hb
  by_cases ha_sq : Squarefree a
  ·
   by_cases hb_sq : Squarefree b
   ·
    have ha_pos : 0< a:=(mem_Icc.mp ha).1
    have hb_pos : 0< b:=(mem_Icc.mp hb).1
    have hab_gcd : (zzA a b:ℝ)/((a:ℝ)*b)=1/(zzD a b:ℝ):=by
     have hmul : (zzA a b:ℝ)*(zzD a b:ℝ)=(a:ℝ)*b:=by exact_mod_cast Nat.gcd_mul_lcm a b
     have hlcm_ne : (zzD a b:ℝ)≠0:=by exact_mod_cast Nat.lcm_ne_zero ha_pos.ne' hb_pos.ne'
     have ha_ne : (a:ℝ)≠0:=by positivity
     have hb_ne : (b:ℝ)≠0:=by positivity
     field_simp;linarith
    have hid:=gcd_indicator_lcm_identity q a b hq ha_sq hb_sq
    have hprod_sum : ∏ p∈q.primeFactors,
       ((if p ∣ a then (1:ℝ) else 0)+(if p ∣ b then (1:ℝ) else 0) +
        ((p:ℝ) - 2)*(if p ∣ a then (1:ℝ) else 0)*(if p ∣ b then (1:ℝ) else 0)) =
       ∑ f : q.primeFactors→Fin 3,if Af f ∣ a∧Bf f ∣ b then cf f else 0:=by
     have hattach : ∏ p∈q.primeFactors,
         ((if p ∣ a then (1:ℝ) else 0)+(if p ∣ b then (1:ℝ) else 0) +
          ((p:ℝ) - 2)*(if p ∣ a then (1:ℝ) else 0)*(if p ∣ b then (1:ℝ) else 0)) =
         ∏ p : q.primeFactors,∑ k : Fin 3,term a b p k:=by
       rw [← Finset.prod_attach q.primeFactors]
       refine pcong rfl fun p _=>?_
       rw [Fin.sum_univ_three]
       simp only [term]
       by_cases hpa : p.1 ∣ a <;> by_cases hpb : p.1 ∣ b <;> simp [hpa,hpb]
     rw [hattach,Fintype.prod_sum]
     exact scong rfl fun f _=>hprod_term a b f
    have hg_sum : ∑ g∈(zzA a b).divisors.filter (fun g=>g.Coprime q),(g.totient:ℝ) =
       ∑ g∈(Icc 1 D).filter (fun g=>g.Coprime q),
         if g ∣ a∧g ∣ b then (g.totient:ℝ) else 0:=by
     rw [← sum_filter]
     refine scong ?_ fun _ _=>rfl
     ext g
     simp only [mem_filter,Nat.mem_divisors,mem_Icc,Nat.dvd_gcd_iff]
     constructor
     ·
       rintro ⟨⟨⟨hga,hgb⟩,_⟩,hgq⟩
       have hg_pos : 0< g:=Nat.pos_of_ne_zero (fun h0=>by rw [h0,zero_dvd_iff] at hga;omega)
       have hg_le : g≤ D:=(Nat.le_of_dvd ha_pos hga).trans (mem_Icc.mp ha).2
       exact ⟨⟨⟨hg_pos,hg_le⟩,hgq⟩,hga,hgb⟩
     ·
       rintro ⟨⟨_,hgq⟩,hga,hgb⟩
       exact ⟨⟨⟨hga,hgb⟩,(Nat.gcd_pos_of_pos_left b ha_pos).ne'⟩,hgq⟩
    have hlhs : (if q ∣ zzD a b then sL D a*sL D b/(zzD a b:ℝ) else 0) =
       (if q ∣ zzD a b then (zzA a b:ℝ) else 0) *
       (sL D a/a)*(sL D b/b):=by
     split_ifs
     ·
       calc sL D a*sL D b/(zzD a b:ℝ)
           = sL D a*sL D b*(1/(zzD a b:ℝ)):=by ring
         _ = sL D a*sL D b*((zzA a b:ℝ)/((a:ℝ)*b)):=by rw [← hab_gcd]
         _ = (zzA a b:ℝ)*(sL D a/a)*(sL D b/b):=by ring
     · ring
    rw [hlhs,hid,hprod_sum,hg_sum]
    rw [mul_sum,sum_mul,sum_mul]
    refine scong rfl fun f _=>?_
    rw [sum_mul,sum_mul,sum_mul,mul_sum]
    refine scong rfl fun g hg=>?_
    have hgq:=(mem_filter.mp hg).2
    have hcopA : g.Coprime (Af f):=hgq.coprime_dvd_right (hAf_dvd_q f)
    have hcopB : g.Coprime (Bf f):=hgq.coprime_dvd_right (hBf_dvd_q f)
    have hdivA : g*Af f ∣ a↔g ∣ a∧Af f ∣ a :=
     ⟨fun h=>⟨(dvd_mul_right g _).trans h,(dvd_mul_left _ g).trans h⟩,
      fun ⟨h1,h2⟩=>hcopA.mul_dvd_of_dvd_of_dvd h1 h2⟩
    have hdivB : g*Bf f ∣ b↔g ∣ b∧Bf f ∣ b :=
     ⟨fun h=>⟨(dvd_mul_right g _).trans h,(dvd_mul_left _ g).trans h⟩,
      fun ⟨h1,h2⟩=>hcopB.mul_dvd_of_dvd_of_dvd h1 h2⟩
    by_cases hga : g ∣ a <;> by_cases hgb : g ∣ b <;>
     by_cases hAa : Af f ∣ a <;> by_cases hBb : Bf f ∣ b <;>
     simp [hdivA,hdivB,hga,hgb,hAa,hBb,mul_assoc,mul_left_comm,mul_comm]
   ·
    have hb0 : sL D b=0 :=
     selbergLam_eq_zero_of_not_mem D b (fun h=>hb_sq (mem_filter.mp h).2)
    simp [hb0]
  ·
   have ha0 : sL D a=0 :=
    selbergLam_eq_zero_of_not_mem D a (fun h=>ha_sq (mem_filter.mp h).2)
   simp [ha0]
 rw [scong rfl fun a ha=>scong rfl fun b hb=>hterm_ab a ha b hb]
 have hstep1 : ∑ a∈Icc 1 D,∑ b∈Icc 1 D,∑ f : q.primeFactors→Fin 3,
   cf f*∑ g∈(Icc 1 D).filter (fun g=>g.Coprime q),
    (g.totient:ℝ)*(if g*Af f ∣ a then sL D a/a else 0) *
     (if g*Bf f ∣ b then sL D b/b else 0) =
   ∑ f : q.primeFactors→Fin 3,cf f *
    ∑ g∈(Icc 1 D).filter (fun g=>g.Coprime q),(g.totient:ℝ) *
     (∑ a∈(Icc 1 D).filter (fun a=>g*Af f ∣ a),sL D a/a) *
     (∑ b∈(Icc 1 D).filter (fun b=>g*Bf f ∣ b),sL D b/b):=by
  calc _ = ∑ a∈Icc 1 D,∑ f : q.primeFactors→Fin 3,∑ b∈Icc 1 D,
        cf f*∑ g∈(Icc 1 D).filter (fun g=>g.Coprime q),
          (g.totient:ℝ)*(if g*Af f ∣ a then sL D a/a else 0) *
            (if g*Bf f ∣ b then sL D b/b else 0) :=
        scong rfl fun a _=>sum_comm
    _ = ∑ f : q.primeFactors→Fin 3,∑ a∈Icc 1 D,∑ b∈Icc 1 D,
        cf f*∑ g∈(Icc 1 D).filter (fun g=>g.Coprime q),
          (g.totient:ℝ)*(if g*Af f ∣ a then sL D a/a else 0) *
            (if g*Bf f ∣ b then sL D b/b else 0):=sum_comm
    _ = ∑ f : q.primeFactors→Fin 3,cf f *
        ∑ a∈Icc 1 D,∑ b∈Icc 1 D,
          ∑ g∈(Icc 1 D).filter (fun g=>g.Coprime q),
            (g.totient:ℝ)*(if g*Af f ∣ a then sL D a/a else 0) *
              (if g*Bf f ∣ b then sL D b/b else 0):=by
        refine scong rfl fun f _=>?_
        simp_rw [← mul_sum]
    _ = _:=by
        refine scong rfl fun f _=>?_
        congr 1
        calc _ = ∑ a∈Icc 1 D,∑ g∈(Icc 1 D).filter (fun g=>g.Coprime q),
              ∑ b∈Icc 1 D,(g.totient:ℝ) *
                (if g*Af f ∣ a then sL D a/a else 0) *
                (if g*Bf f ∣ b then sL D b/b else 0) :=
              scong rfl fun a _=>sum_comm
          _ = ∑ g∈(Icc 1 D).filter (fun g=>g.Coprime q),
              ∑ a∈Icc 1 D,∑ b∈Icc 1 D,(g.totient:ℝ) *
                (if g*Af f ∣ a then sL D a/a else 0) *
                (if g*Bf f ∣ b then sL D b/b else 0):=sum_comm
          _ = _:=by
              refine scong rfl fun g _=>?_
              simp_rw [← mul_sum]
              rw [← sum_mul,← mul_sum,sum_filter,sum_filter]
 rw [hstep1]
 refine scong rfl fun f _=>?_
 congr 1
 refine scong rfl fun g hg=>?_
 have hg1 : 1≤ g:=(mem_Icc.mp (mem_filter.mp hg).1).1
 rw [sum_selbergLam_div_eq_selbergZ D (g*Af f) (Nat.mul_pos hg1 (hAf_pos f)),
   sum_selbergLam_div_eq_selbergZ D (g*Bf f) (Nat.mul_pos hg1 (hBf_pos f))]
lemma asS_le (D q:ℕ) (hD : 1≤ D) (hq : Squarefree q) :
  |sS D q| ≤ (3:ℝ)^q.primeFactors.card/(q.totient*sG D):=by
 let Af (f : q.primeFactors→Fin 3):ℕ:=
  ∏ p∈(Finset.univ : Finset q.primeFactors).filter (fun p=>f p=0∨f p=2),p.1
 let Bf (f : q.primeFactors→Fin 3):ℕ:=
  ∏ p∈(Finset.univ : Finset q.primeFactors).filter (fun p=>f p=1∨f p=2),p.1
 let Wf (f : q.primeFactors→Fin 3):ℕ:=
  ∏ p∈(Finset.univ : Finset q.primeFactors).filter (fun p=>f p=2),p.1
 let cf (f : q.primeFactors→Fin 3):ℝ:=
  ∏ p∈(Finset.univ : Finset q.primeFactors).filter (fun p=>f p=2),((p.1:ℝ) - 2)
 have hqprod : q=∏ p∈(Finset.univ : Finset q.primeFactors),p.1 :=
  (Nat.prod_primeFactors_of_squarefree hq).symm.trans
   (Finset.prod_coe_sort q.primeFactors (fun p=>p)).symm
 have hS_dvd_q : ∀ (S : Finset q.primeFactors),(∏ p∈S,p.1) ∣ q:=fun S=>by
  calc ∏ p∈S,p.1 ∣ ∏ p∈(Finset.univ : Finset q.primeFactors),p.1 :=
        prod_dvd_prod_of_subset _ _ (fun p : q.primeFactors=>p.1) (subset_univ S)
    _ = q:=hqprod.symm
 have hAf_dvd_q : ∀ f,Af f ∣ q:=fun f=>hS_dvd_q _
 have hBf_dvd_q : ∀ f,Bf f ∣ q:=fun f=>hS_dvd_q _
 have hAf_pos : ∀ f,0< Af f:=fun f =>
  prod_pos fun p _=>(zzE p.2).pos
 have hBf_pos : ∀ f,0< Bf f:=fun f =>
  prod_pos fun p _=>(zzE p.2).pos
 have hWf_pos : ∀ f,0< Wf f:=fun f =>
  prod_pos fun p _=>(zzE p.2).pos
 have hGpos : 0< sG D:=sG_pos D hD
 have hpf_sub : ∀ (S : Finset q.primeFactors),
   (∏ p∈S,p.1).primeFactors=S.image (fun p : q.primeFactors=>p.1):=by
  intro S
  have hpos : 0< ∏ p∈S,p.1 :=
   prod_pos fun p _=>(zzE p.2).pos
  ext r
  simp only [Nat.mem_primeFactors,mem_image]
  constructor
  ·
   rintro ⟨hr,hrdvd,_⟩
   obtain ⟨p,hpS,hrp⟩:=(hr.prime.dvd_finsetProd_iff _).mp hrdvd
   have hreq:=(Nat.prime_dvd_prime_iff_eq hr (zzE p.2)).mp hrp
   exact ⟨p,hpS,hreq.symm⟩
  ·
   rintro ⟨p,hpS,rfl⟩
   exact ⟨zzE p.2,
    Finset.dvd_prod_of_mem (fun x : q.primeFactors=>x.1) hpS,hpos.ne'⟩
 have htot_sub : ∀ (S : Finset q.primeFactors),
   ((∏ p∈S,p.1).totient:ℝ)=∏ p∈S,((p.1:ℝ) - 1):=by
  intro S
  have hsqS : Squarefree (∏ p∈S,p.1):=hq.squarefree_of_dvd (hS_dvd_q S)
  rw [squarefree_totient_eq_prod hsqS,hpf_sub S,
    Finset.prod_image (fun x _ y _ h=>Subtype.ext h)]
 rw [selbergS_eq_sum_fin3 D q hq]
 have hbound_f : ∀ f : q.primeFactors→Fin 3,
   |cf f*∑ g∈(Icc 1 D).filter (fun g=>g.Coprime q),
    (g.totient:ℝ)*selbergZ D (g*Af f)*selbergZ D (g*Bf f)| ≤
   1/(q.totient*sG D):=by
  intro f
  have hfin3 : ∀ p : q.primeFactors,f p=0∨f p=1∨f p=2:=fun p=>by
   have hlt:=(f p).isLt
   have hor : (f p).val=0∨(f p).val=1∨(f p).val=2:=by omega
   rcases hor with h | h | h
   · exact Or.inl (Fin.ext h)
   · exact Or.inr (Or.inl (Fin.ext h))
   · exact Or.inr (Or.inr (Fin.ext h))
  have hphi_prod : ((Af f).totient:ℝ)*((Bf f).totient:ℝ)=(q.totient:ℝ)*((Wf f).totient:ℝ):=by
   rw [htot_sub,htot_sub,htot_sub,squarefree_totient_eq_prod hq,
     ← Finset.prod_coe_sort q.primeFactors (fun p=>(p:ℝ) - 1)]
   have hU : ((Finset.univ : Finset q.primeFactors).filter (fun p=>f p=0∨f p=2)) ∪
     ((Finset.univ : Finset q.primeFactors).filter (fun p=>f p=1∨f p=2)) =
     (Finset.univ : Finset q.primeFactors):=by
    ext p;simp only [mem_univ,mem_union,mem_filter,true_and,iff_true]
    rcases hfin3 p with h | h | h <;> simp [h]
   have hI : ((Finset.univ : Finset q.primeFactors).filter (fun p=>f p=0∨f p=2)) ∩
     ((Finset.univ : Finset q.primeFactors).filter (fun p=>f p=1∨f p=2)) =
     (Finset.univ : Finset q.primeFactors).filter (fun p=>f p=2):=by
    ext p;simp only [mem_inter,mem_filter,mem_univ,true_and]
    rcases hfin3 p with h | h | h <;> simp [h]
   have hmul:=Finset.prod_union_inter
    (s₁:=(Finset.univ : Finset q.primeFactors).filter (fun p=>f p=0∨f p=2))
    (s₂:=(Finset.univ : Finset q.primeFactors).filter (fun p=>f p=1∨f p=2))
    (f:=fun p : q.primeFactors=>(p.1:ℝ) - 1)
   rw [hU,hI] at hmul
   exact hmul.symm
  have hcf_le : |cf f| ≤ ((Wf f).totient:ℝ):=by
   rw [htot_sub]
   simp only [cf]
   rw [Finset.abs_prod]
   refine prod_le_prod (fun _ _=>ann _) fun p _=>?_
   have hp2 : (2:ℝ)≤ p.1:=by exact_mod_cast (zzE p.2).two_le
   rw [abs_of_nonneg (by linarith)]
   linarith
  have hterm_g : ∀ g∈(Icc 1 D).filter (fun g=>g.Coprime q),
    |(g.totient:ℝ)*selbergZ D (g*Af f)*selbergZ D (g*Bf f)| ≤
    if Squarefree g then
     (1:ℝ)/(g.totient*((Af f).totient:ℝ)*((Bf f).totient:ℝ)*sG D^2)
    else 0:=by
   intro g hg
   have hgI:=(mem_filter.mp hg).1
   have hgq:=(mem_filter.mp hg).2
   have hcopA : g.Coprime (Af f):=hgq.coprime_dvd_right (hAf_dvd_q f)
   have hcopB : g.Coprime (Bf f):=hgq.coprime_dvd_right (hBf_dvd_q f)
   by_cases hg_sq : Squarefree g
   ·
    rw [if_pos hg_sq]
    have hgphi_pos : (0:ℝ)< g.totient:=by exact_mod_cast Nat.totient_pos.mpr (mem_Icc.mp hgI).1
    have hAphi_pos : (0:ℝ)< (Af f).totient:=by exact_mod_cast Nat.totient_pos.mpr (hAf_pos f)
    have hBphi_pos : (0:ℝ)< (Bf f).totient:=by exact_mod_cast Nat.totient_pos.mpr (hBf_pos f)
    have hZA : |selbergZ D (g*Af f)| ≤ 1/((g.totient:ℝ)*((Af f).totient:ℝ)*sG D):=by
     unfold selbergZ
     split_ifs with hm
     ·
      rw [Nat.totient_mul hcopA,abs_div]
      have hmu : |(μM (g*Af f):ℝ)| ≤ 1:=by
       rcases ArithmeticFunction.moebius_eq_or (g*Af f) with h | h | h <;> simp [h]
      have hden_pos : 0< (g.totient:ℝ)*((Af f).totient:ℝ)*sG D:=by positivity
      push_cast;rw [abs_of_pos hden_pos]
      exact dldr hmu hden_pos.le
     · rw [abs_zero];positivity
    have hZB : |selbergZ D (g*Bf f)| ≤ 1/((g.totient:ℝ)*((Bf f).totient:ℝ)*sG D):=by
     unfold selbergZ
     split_ifs with hm
     ·
      rw [Nat.totient_mul hcopB,abs_div]
      have hmu : |(μM (g*Bf f):ℝ)| ≤ 1:=by
       rcases ArithmeticFunction.moebius_eq_or (g*Bf f) with h | h | h <;> simp [h]
      have hden_pos : 0< (g.totient:ℝ)*((Bf f).totient:ℝ)*sG D:=by positivity
      push_cast;rw [abs_of_pos hden_pos]
      exact dldr hmu hden_pos.le
     · rw [abs_zero];positivity
    rw [abs_mul,abs_mul,abs_of_nonneg (ncnn _)]
    calc (g.totient:ℝ) * |selbergZ D (g*Af f)| * |selbergZ D (g*Bf f)|
        ≤ (g.totient:ℝ)*(1/((g.totient:ℝ)*((Af f).totient:ℝ)*sG D)) *
          (1/((g.totient:ℝ)*((Bf f).totient:ℝ)*sG D)):=by
          gcongr
      _ = 1/((g.totient:ℝ)*((Af f).totient:ℝ)*((Bf f).totient:ℝ)*sG D^2):=by field_simp
   ·
    rw [if_neg hg_sq]
    have hZ0 : selbergZ D (g*Af f)=0:=by
     unfold selbergZ;rw [if_neg]
     intro hm;exact hg_sq ((mem_filter.mp hm).2.squarefree_of_dvd (dvd_mul_right g _))
    simp [hZ0]
  rw [abs_mul]
  have hsum_le : |∑ g∈(Icc 1 D).filter (fun g=>g.Coprime q),
    (g.totient:ℝ)*selbergZ D (g*Af f)*selbergZ D (g*Bf f)| ≤
    1/(((Af f).totient:ℝ)*((Bf f).totient:ℝ)*sG D):=by
   calc |∑ g∈(Icc 1 D).filter (fun g=>g.Coprime q),
         (g.totient:ℝ)*selbergZ D (g*Af f)*selbergZ D (g*Bf f)|
       ≤ ∑ g∈(Icc 1 D).filter (fun g=>g.Coprime q),
         |(g.totient:ℝ)*selbergZ D (g*Af f)*selbergZ D (g*Bf f)| :=
         Finset.abs_sum_le_sum_abs _ _
     _ ≤ ∑ g∈(Icc 1 D).filter (fun g=>g.Coprime q),
         if Squarefree g then
           (1:ℝ)/(g.totient*((Af f).totient:ℝ)*((Bf f).totient:ℝ)*sG D^2)
         else 0:=sls hterm_g
     _ = ∑ g∈((Icc 1 D).filter (fun g=>g.Coprime q)).filter Squarefree,
         (1:ℝ)/(g.totient*((Af f).totient:ℝ)*((Bf f).totient:ℝ)*sG D^2):=by
         rw [← sum_filter]
     _ ≤ ∑ g∈(Icc 1 D).filter Squarefree,
         (1:ℝ)/(g.totient*((Af f).totient:ℝ)*((Bf f).totient:ℝ)*sG D^2):=by
         refine slss ?_ (fun _ _ _=>by positivity)
         intro g hg;simp only [mem_filter] at hg ⊢;exact ⟨hg.1.1,hg.2⟩
     _ = sG D/(((Af f).totient:ℝ)*((Bf f).totient:ℝ)*sG D^2):=by
         unfold sG;rw [sum_div]
         refine scong rfl fun g _=>by ring
     _ = 1/(((Af f).totient:ℝ)*((Bf f).totient:ℝ)*sG D):=by
         have hG_ne:=hGpos.ne'
         have hA_ne : ((Af f).totient:ℝ)≠0:=by exact_mod_cast (Nat.totient_pos.mpr (hAf_pos f)).ne'
         have hB_ne : ((Bf f).totient:ℝ)≠0:=by exact_mod_cast (Nat.totient_pos.mpr (hBf_pos f)).ne'
         field_simp
  have hW_ne : ((Wf f).totient:ℝ)≠0:=by exact_mod_cast (Nat.totient_pos.mpr (hWf_pos f)).ne'
  calc |cf f| * |∑ g∈(Icc 1 D).filter (fun g=>g.Coprime q),
          (g.totient:ℝ)*selbergZ D (g*Af f)*selbergZ D (g*Bf f)|
      ≤ ((Wf f).totient:ℝ)*(1/(((Af f).totient:ℝ)*((Bf f).totient:ℝ)*sG D)) :=
        mlm hcf_le hsum_le (ann _) (ncnn _)
    _ = ((Wf f).totient:ℝ)*(1/((q.totient:ℝ)*((Wf f).totient:ℝ)*sG D)):=by rw [hphi_prod]
    _ = 1/((q.totient:ℝ)*sG D):=by
        rw [show ((Wf f).totient:ℝ)*(1/((q.totient:ℝ)*((Wf f).totient:ℝ)*sG D)) =
            (((Wf f).totient:ℝ)/((Wf f).totient:ℝ))*(1/((q.totient:ℝ)*sG D)) by ring,
            div_self hW_ne,one_mul]
 calc |∑ f : q.primeFactors→Fin 3,cf f *
         ∑ g∈(Icc 1 D).filter (fun g=>g.Coprime q),
           (g.totient:ℝ)*selbergZ D (g*Af f)*selbergZ D (g*Bf f)|
     ≤ ∑ f : q.primeFactors→Fin 3,
         |cf f*∑ g∈(Icc 1 D).filter (fun g=>g.Coprime q),
           (g.totient:ℝ)*selbergZ D (g*Af f)*selbergZ D (g*Bf f)| :=
       Finset.abs_sum_le_sum_abs _ _
   _ ≤ ∑ _f : q.primeFactors→Fin 3,(1:ℝ)/(q.totient*sG D) :=
       sls fun f _=>hbound_f f
   _ = (3:ℝ)^q.primeFactors.card/(q.totient*sG D):=by
       rw [sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
         Fintype.card_coe,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
       ring
lemma norm_eChar_sub_eChar_le (x y:ℝ) : ‖eC x - eC y‖≤ 2*pi * |x - y| := by
 have h1 : eC x - eC y=eC y*(eC (x - y) - 1):=by rw [mul_sub,mul_one,← eCa];congr 1;ring
 rw [h1,norm_mul,neC,one_mul,norm_eChar_sub_one]
 have hsin:=Real.abs_sin_le_abs (x:=pi*(x - y))
 rw [abs_mul,abs_of_pos pi_pos] at hsin
 linarith
lemma norm_sum_dvd_eChar_sub_div_le (M d:ℕ) (hd : 1≤ d) (β:ℝ) :
  ‖(∑ n∈(Icc M (2*M)).filter (fun n=>d ∣ n),eC ((n:ℝ)*β)) -
   (1/(d:ℂ))*(∑ n∈Icc M (2*M),eC ((n:ℝ)*β))‖ ≤
   2+4*pi*(M:ℝ) * |β| + 2*pi*(d:ℝ) * |β| := by
 have hd_pos : (0:ℝ)< d:=by positivity
 have hdC : (d:ℂ)≠0:=by exact_mod_cast hd_pos.ne'
 set S_d:=(Icc M (2*M)).filter (fun n=>d ∣ n)
 set B:=S_d.biUnion (fun m=>Ico m (m+d))
 have hdisj : (S_d : Set ℕ).PairwiseDisjoint (fun m=>Ico m (m+d)):=by
  intro m₁ hm₁ m₂ hm₂ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  have h1:=mem_Ico.mp hx1
  have h2:=mem_Ico.mp hx2
  obtain ⟨k₁,rfl⟩:=(mem_filter.mp hm₁).2
  obtain ⟨k₂,rfl⟩:=(mem_filter.mp hm₂).2
  have hk : k₁≠k₂:=fun h=>hne (by rw [h])
  rcases lt_or_gt_of_ne hk with hlt | hgt
  ·
   have : d*k₁+d≤ d*k₂:=by nlinarith
   omega
  ·
   have : d*k₂+d≤ d*k₁:=by nlinarith
   omega
 have hstep1 : ‖(d:ℂ)*(∑ m∈S_d,eC ((m:ℝ)*β)) - ∑ n∈B,eC ((n:ℝ)*β)‖ ≤
   (S_d.card:ℝ)*(d:ℝ)*(2*pi*(d:ℝ) * |β|):=by
  rw [sum_biUnion hdisj,mul_sum,← sum_sub_distrib]
  calc ‖∑ m∈S_d,((d:ℂ)*eC ((m:ℝ)*β) - ∑ n∈Ico m (m+d),eC ((n:ℝ)*β))‖
      ≤ ∑ m∈S_d,‖(d:ℂ)*eC ((m:ℝ)*β) - ∑ n∈Ico m (m+d),eC ((n:ℝ)*β)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _m∈S_d,(d:ℝ)*(2*pi*(d:ℝ) * |β|):=by
        refine sls fun m _=>?_
        have hcard : (Ico m (m+d)).card=d:=by simp
        have hdm : (d:ℂ)*eC ((m:ℝ)*β)=∑ _n∈Ico m (m+d),eC ((m:ℝ)*β):=by rw [sum_const,hcard,nsmul_eq_mul]
        rw [hdm,← sum_sub_distrib]
        calc ‖∑ n∈Ico m (m+d),(eC ((m:ℝ)*β) - eC ((n:ℝ)*β))‖
            ≤ ∑ n∈Ico m (m+d),‖eC ((m:ℝ)*β) - eC ((n:ℝ)*β)‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _n∈Ico m (m+d),(2*pi*(d:ℝ) * |β|):=by
              refine sls fun n hn=>?_
              refine (norm_eChar_sub_eChar_le _ _).trans ?_
              have hm_le : m≤ n:=(mem_Ico.mp hn).1
              have hn_lt : n< m+d:=(mem_Ico.mp hn).2
              have habs : |(m:ℝ)*β - (n:ℝ)*β| ≤ (d:ℝ) * |β| := by
                rw [← sub_mul,abs_mul]
                refine mlmr ?_ (ann β)
                have hmR : (m:ℝ)≤ n:=by exact_mod_cast hm_le
                have hnR : (n:ℝ)< (m:ℝ)+d:=by exact_mod_cast hn_lt
                rw [abs_sub_comm,abs_of_nonneg (by linarith)]
                linarith
              nlinarith [pi_pos]
          _ = (d:ℝ)*(2*pi*(d:ℝ) * |β|):=by rw [sum_const,hcard,nsmul_eq_mul]
    _ = (S_d.card:ℝ)*((d:ℝ)*(2*pi*(d:ℝ) * |β|)):=by rw [sum_const,nsmul_eq_mul]
    _ = _:=by ring
 have hB_sdiff : (B \ Icc M (2*M)).card≤ d:=by
  have hsub : B \ Icc M (2*M)⊆Ioc (2*M) (2*M+d):=by
   intro n hn
   obtain ⟨hB,hnotI⟩:=mem_sdiff.mp hn
   obtain ⟨m,hm,hnm⟩:=mem_biUnion.mp hB
   have hmI:=mem_Icc.mp (mem_filter.mp hm).1
   have hnm':=mem_Ico.mp hnm
   refine mem_Ioc.mpr ⟨?_,by omega⟩
   by_contra hle;push Not at hle
   exact hnotI (mem_Icc.mpr ⟨by omega,hle⟩)
  exact (card_le_card hsub).trans (by simp)
 have hI_sdiff : (Icc M (2*M) \ B).card≤ d:=by
  have hsub : Icc M (2*M) \ B⊆Ico M (M+d):=by
   intro n hn
   obtain ⟨hI,hnotB⟩:=mem_sdiff.mp hn
   have hI':=mem_Icc.mp hI
   refine mem_Ico.mpr ⟨hI'.1,?_⟩
   by_contra hge;push Not at hge
   set m:=d*(n/d)
   have hm_le : m≤ n:=Nat.mul_div_le n d
   have hn_lt : n< m+d:=by
    have:=Nat.div_add_mod n d
    have:=Nat.mod_lt n (by omega : 0< d)
    omega
   have hm_ge : M≤ m:=by omega
   have hm_mem : m∈S_d:=mem_filter.mpr ⟨mem_Icc.mpr ⟨hm_ge,by omega⟩,dvd_mul_right d _⟩
   exact hnotB (mem_biUnion.mpr ⟨m,hm_mem,mem_Ico.mpr ⟨hm_le,hn_lt⟩⟩)
  exact (card_le_card hsub).trans (by simp)
 have hstep2 : ‖(∑ n∈B,eC ((n:ℝ)*β)) - ∑ n∈Icc M (2*M),eC ((n:ℝ)*β)‖≤ 2*(d:ℝ):=by
  have hdiff : (∑ n∈B,eC ((n:ℝ)*β)) - ∑ n∈Icc M (2*M),eC ((n:ℝ)*β) =
    (∑ n∈B \ Icc M (2*M),eC ((n:ℝ)*β)) -
    (∑ n∈Icc M (2*M) \ B,eC ((n:ℝ)*β)):=by
   have h1 : ∑ n∈B \ (B ∩ Icc M (2*M)),eC ((n:ℝ)*β) +
     ∑ n∈B ∩ Icc M (2*M),eC ((n:ℝ)*β)=∑ n∈B,eC ((n:ℝ)*β) :=
    sum_sdiff inter_subset_left
   have h2 : ∑ n∈Icc M (2*M) \ (Icc M (2*M) ∩ B),eC ((n:ℝ)*β) +
     ∑ n∈Icc M (2*M) ∩ B,eC ((n:ℝ)*β)=∑ n∈Icc M (2*M),eC ((n:ℝ)*β) :=
    sum_sdiff inter_subset_left
   rw [sdiff_inter_self_left] at h1 h2
   rw [inter_comm] at h2
   linear_combination -h1+h2
  rw [hdiff]
  calc ‖(∑ n∈B \ Icc M (2*M),eC ((n:ℝ)*β)) -
          (∑ n∈Icc M (2*M) \ B,eC ((n:ℝ)*β))‖
      ≤ ‖∑ n∈B \ Icc M (2*M),eC ((n:ℝ)*β)‖ +
        ‖∑ n∈Icc M (2*M) \ B,eC ((n:ℝ)*β)‖:=norm_sub_le _ _
    _ ≤ (B \ Icc M (2*M)).card+(Icc M (2*M) \ B).card:=by
        gcongr
        ·
          calc ‖∑ n∈B \ Icc M (2*M),eC ((n:ℝ)*β)‖
              ≤ ∑ _n∈B \ Icc M (2*M),‖eC ((_:ℝ)*β)‖:=norm_sum_le _ _
            _ = _:=by simp [neC]
        ·
          calc ‖∑ n∈Icc M (2*M) \ B,eC ((n:ℝ)*β)‖
              ≤ ∑ _n∈Icc M (2*M) \ B,‖eC ((_:ℝ)*β)‖:=norm_sum_le _ _
            _ = _:=by simp [neC]
    _ ≤ (d:ℝ)+(d:ℝ):=by gcongr
    _ = 2*(d:ℝ):=by ring
 have hSd_card : (S_d.card:ℝ)*(d:ℝ)≤ 2*(M:ℝ)+(d:ℝ):=by
  have hsub : S_d⊆(Icc (M/d) (2*M/d)).image (fun k=>d*k):=by
   intro m hm
   have hmI:=mem_Icc.mp (mem_filter.mp hm).1
   obtain ⟨k,rfl⟩:=(mem_filter.mp hm).2
   refine mem_image.mpr ⟨k,mem_Icc.mpr ⟨?_,?_⟩,rfl⟩
   ·
    have h1 : d*(M/d)≤ d*k:=(Nat.mul_div_le M d).trans hmI.1
    exact Nat.le_of_mul_le_mul_left h1 hd
   · exact (Nat.mul_div_right k hd) ▸ Nat.div_le_div_right hmI.2
  have hcard_le : S_d.card≤ 2*M/d - M/d+1:=by
   refine (card_le_card hsub).trans ((Finset.card_image_le).trans ?_)
   rw [Nat.card_Icc];omega
  have hnat : S_d.card*d≤ 2*M+d:=by
   have h1 : (2*M/d - M/d)*d≤ 2*M:=by
    calc (2*M/d - M/d)*d≤ (2*M/d)*d:=Nat.mul_le_mul_right d (Nat.sub_le _ _)
      _ = d*(2*M/d):=Nat.mul_comm _ _
      _ ≤ 2*M:=Nat.mul_div_le (2*M) d
   calc S_d.card*d≤ (2*M/d - M/d+1)*d:=Nat.mul_le_mul_right d hcard_le
     _ = (2*M/d - M/d)*d+d:=by ring
     _ ≤ 2*M+d:=by omega
  exact_mod_cast hnat
 have hcomb : ‖(d:ℂ)*((∑ m∈S_d,eC ((m:ℝ)*β)) -
   (1/(d:ℂ))*(∑ n∈Icc M (2*M),eC ((n:ℝ)*β)))‖ ≤
   (d:ℝ)*(2+4*pi*(M:ℝ) * |β| + 2*pi*(d:ℝ) * |β|):=by
  have hrew : (d:ℂ)*((∑ m∈S_d,eC ((m:ℝ)*β)) -
    (1/(d:ℂ))*(∑ n∈Icc M (2*M),eC ((n:ℝ)*β))) =
    ((d:ℂ)*(∑ m∈S_d,eC ((m:ℝ)*β)) - ∑ n∈B,eC ((n:ℝ)*β)) +
    ((∑ n∈B,eC ((n:ℝ)*β)) - ∑ n∈Icc M (2*M),eC ((n:ℝ)*β)):=by
   rw [mul_sub,← mul_assoc,mul_one_div_cancel hdC,one_mul];ring
  rw [hrew]
  refine (norm_add_le _ _).trans ((ala hstep1 hstep2).trans ?_)
  have hpi_nn : 0≤ 2*pi*(d:ℝ) * |β| := by positivity
  nlinarith
 rw [norm_mul,Complex.norm_natCast] at hcomb
 exact le_of_mul_le_mul_left hcomb hd_pos
lemma distInt_mul_rat_add_ge (d q:ℕ) (a:ℤ) (β:ℝ)
  (hq : 1≤ q) (hcop : Int.gcd a q=1) (hqd : ¬ q ∣ d)
  (hdβ : (d:ℝ) * |β| ≤ 1/(4*(q:ℝ))) :
  3/(4*(q:ℝ))≤ dI ((d:ℝ)*((a:ℝ)/q+β)):=by
 have hq_pos : (0:ℝ)< q:=by positivity
 have hda : 1/(q:ℝ)≤ dI ((d:ℝ)*((a:ℝ)/q)):=by
  unfold dI
  set r:=round ((d:ℝ)*((a:ℝ)/q))
  have hne : (d:ℤ)*a - r*(q:ℤ)≠0:=by
   intro h0
   have hq_dvd_da : (q:ℤ) ∣ (d:ℤ)*a:=⟨r,by linarith⟩
   have hcop_int : IsCoprime (q:ℤ) a:=by
    have h1 : (Int.gcd a q:ℤ)=1:=by exact_mod_cast hcop
    have h2:=Int.gcd_eq_gcd_ab a q
    rw [h1] at h2
    exact ⟨Int.gcdB a q,Int.gcdA a q,by linarith⟩
   exact hqd (Int.ofNat_dvd.mp (hcop_int.dvd_of_dvd_mul_right hq_dvd_da))
  have hge1 : (1:ℝ)≤ |(((d:ℤ)*a - r*(q:ℤ):ℤ):ℝ)| := by exact_mod_cast Int.one_le_abs hne
  have hrew : (d:ℝ)*((a:ℝ)/q) - (r:ℝ)=(((d:ℤ)*a - r*(q:ℤ):ℤ):ℝ)/(q:ℝ):=by push_cast;field_simp
  rw [hrew,abs_div,abs_of_pos hq_pos]
  exact dldr hge1 hq_pos.le
 have hdb : dI ((d:ℝ)*β)≤ 1/(4*(q:ℝ)):=by
  calc dI ((d:ℝ)*β)≤ |(d:ℝ)*β - (0:ℤ)| := dI_asi _ 0
    _ = (d:ℝ) * |β| := by simp [abs_mul]
    _ ≤ 1/(4*(q:ℝ)):=hdβ
 have htri:=dI_al ((d:ℝ)*((a:ℝ)/q+β)) (-((d:ℝ)*β))
 have harg : (d:ℝ)*((a:ℝ)/q+β)+-((d:ℝ)*β)=(d:ℝ)*((a:ℝ)/q):=by ring
 rw [harg,dI_neg] at htri
 have hq_sub : 1/(q:ℝ) - 1/(4*(q:ℝ))=3/(4*(q:ℝ)):=by ring
 linarith
lemma norm_sum_Icc_dvd_eChar_le (A B d:ℕ) (hd : 1≤ d) (α:ℝ)
  (hdist : 0< dI ((d:ℝ)*α)) :
  ‖∑ n∈(Icc A B).filter (fun n=>d ∣ n),eC ((n:ℝ)*α)‖ ≤
   1/(2*dI ((d:ℝ)*α)):=by
 set k0:=(A+d - 1)/d
 set k1:=B/d
 have hk0_le : ∀ k,A≤ d*k→k0≤ k:=by
  intro k hAk
  have hlt : A+d - 1< (k+1)*d:=by rw [add_mul,one_mul,mul_comm];omega
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hd).mpr hlt)
 have hA_le_dk0 : A≤ d*k0:=by
  have hdm:=Nat.div_add_mod (A+d - 1) d
  change d*k0+(A+d - 1) % d=A+d - 1 at hdm
  have hmod:=Nat.mod_lt (A+d - 1) hd
  omega
 have hbij : ∑ n∈(Icc A B).filter (fun n=>d ∣ n),eC ((n:ℝ)*α) =
   ∑ j∈range (k1+1 - k0),eC (((k0:ℤ)+(j:ℤ):ℤ)*((d:ℝ)*α)):=by
  refine sum_bij (fun n _=>n/d - k0) ?_ ?_ ?_ ?_
  ·
   intro n hn
   have hnI:=mem_Icc.mp (mem_filter.mp hn).1
   obtain ⟨k,rfl⟩:=(mem_filter.mp hn).2
   have hk_eq : d*k/d=k:=Nat.mul_div_right k hd
   have hk_ge : k0≤ k:=hk0_le k hnI.1
   have hk_le : k≤ k1:=hk_eq ▸ Nat.div_le_div_right hnI.2
   rw [hk_eq,mem_range];omega
  ·
   intro n₁ hn₁ n₂ hn₂ h
   obtain ⟨k₁,rfl⟩:=(mem_filter.mp hn₁).2
   obtain ⟨k₂,rfl⟩:=(mem_filter.mp hn₂).2
   have hk1_ge : k0≤ k₁:=hk0_le k₁ (mem_Icc.mp (mem_filter.mp hn₁).1).1
   have hk2_ge : k0≤ k₂:=hk0_le k₂ (mem_Icc.mp (mem_filter.mp hn₂).1).1
   rw [Nat.mul_div_right _ hd,Nat.mul_div_right _ hd] at h
   have : k₁=k₂:=by omega
   rw [this]
  ·
   intro j hj
   have hj':=mem_range.mp hj
   have hm_ge : A≤ d*(k0+j):=hA_le_dk0.trans (Nat.mul_le_mul_left d (Nat.le_add_right k0 j))
   have hm_le : d*(k0+j)≤ B:=(Nat.mul_le_mul_left d (by omega : k0+j≤ k1)).trans (Nat.mul_div_le B d)
   refine ⟨d*(k0+j),mem_filter.mpr ⟨mem_Icc.mpr ⟨hm_ge,hm_le⟩,dvd_mul_right d _⟩,?_⟩
   rw [Nat.mul_div_right _ hd];omega
  ·
   intro n hn
   obtain ⟨k,rfl⟩:=(mem_filter.mp hn).2
   have hk_ge : k0≤ k:=hk0_le k (mem_Icc.mp (mem_filter.mp hn).1).1
   rw [Nat.mul_div_right _ hd]
   congr 1
   have hadd : ((k0:ℤ)+((k - k0:ℕ):ℤ):ℝ)=(k:ℝ):=by exact_mod_cast (by omega : k0+(k - k0)=k)
   push_cast at hadd ⊢
   rw [hadd];ring
 rw [hbij]
 exact norm_sum_eChar_range_le (k0:ℤ) (k1+1 - k0) ((d:ℝ)*α) hdist
noncomputable def nHI (D M:ℕ) (α:ℝ):ℂ:=
 ∑ n∈Icc M (2*M),(sN D n:ℂ)*eC ((n:ℝ)*α)
lemma nHI_sub (D M q:ℕ) (a:ℤ) (β:ℝ)
  (hD : 1≤ D) (hq : 1≤ q) (hcop : Int.gcd a q=1)
  (hβ : (D:ℝ)^2 * |β| ≤ 1/(4*(q:ℝ))) :
  ‖nHI D M ((a:ℝ)/q+β) -
   ((sG D*sS D q:ℝ):ℂ)*∑ n∈Icc M (2*M),eC ((n:ℝ)*β)‖ ≤
   sG D*(D:ℝ)^2*((q:ℝ)+2+4*pi*(M:ℝ) * |β| + 2*pi*(D:ℝ)^2 * |β|):=by
 have hG_pos : 0< sG D:=sG_pos D hD
 have hq_pos : (0:ℝ)< q:=by positivity
 have hexp : nHI D M ((a:ℝ)/q+β) =
   (sG D:ℂ)*∑ u∈Icc 1 D,∑ v∈Icc 1 D,
    ((sL D u*sL D v:ℝ):ℂ) *
    ∑ n∈(Icc M (2*M)).filter (fun n=>zzD u v ∣ n),
      eC ((n:ℝ)*((a:ℝ)/q+β)):=by
  unfold nHI
  have hre : ∀ n∈Icc M (2*M),
    (sN D n:ℂ)*eC ((n:ℝ)*((a:ℝ)/q+β)) =
    (sG D:ℂ)*∑ u∈Icc 1 D,∑ v∈Icc 1 D,
      ((sL D u*sL D v:ℝ):ℂ) *
       (if zzD u v ∣ n then eC ((n:ℝ)*((a:ℝ)/q+β)) else 0):=by
   intro n _
   rw [sN_exp,ofReal_mul,mul_assoc]
   congr 1
   rw [ofReal_sum,sum_mul]
   refine scong rfl fun u _=>?_
   rw [ofReal_sum,sum_mul]
   refine scong rfl fun v _=>?_
   split_ifs <;> push_cast <;> ring
  rw [scong rfl hre,← mul_sum]
  congr 1
  rw [sum_comm]
  refine scong rfl fun u _=>?_
  rw [sum_comm]
  refine scong rfl fun v _=>?_
  rw [← mul_sum,sum_filter]
 have hmain_exp : ((sG D*sS D q:ℝ):ℂ)*∑ n∈Icc M (2*M),eC ((n:ℝ)*β) =
   (sG D:ℂ)*∑ u∈Icc 1 D,∑ v∈Icc 1 D,
    ((sL D u*sL D v:ℝ):ℂ) *
    (if q ∣ zzD u v then (1/(zzD u v:ℂ))*∑ n∈Icc M (2*M),eC ((n:ℝ)*β) else 0):=by
  unfold sS
  rw [ofReal_mul,mul_assoc]
  congr 1
  rw [ofReal_sum,sum_mul]
  refine scong rfl fun u _=>?_
  rw [ofReal_sum,sum_mul]
  refine scong rfl fun v _=>?_
  split_ifs <;> push_cast <;> ring
 rw [hexp,hmain_exp,← mul_sub,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos hG_pos]
 rw [← sum_sub_distrib]
 have hterm : ∀ u∈Icc 1 D,∀ v∈Icc 1 D,
   ‖((sL D u*sL D v:ℝ):ℂ) *
    ((∑ n∈(Icc M (2*M)).filter (fun n=>zzD u v ∣ n),eC ((n:ℝ)*((a:ℝ)/q+β))) -
     (if q ∣ zzD u v then (1/(zzD u v:ℂ))*∑ n∈Icc M (2*M),eC ((n:ℝ)*β) else 0))‖ ≤
   (q:ℝ)+2+4*pi*(M:ℝ) * |β| + 2*pi*(D:ℝ)^2 * |β| := by
  intro u hu v hv
  set d:=zzD u v
  have hu1:=(mem_Icc.mp hu).1
  have hv1:=(mem_Icc.mp hv).1
  have huD:=(mem_Icc.mp hu).2
  have hvD:=(mem_Icc.mp hv).2
  have hd_pos : 1≤ d:=Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
  have hd_le : d≤ D*D :=
   (Nat.le_of_dvd (Nat.mul_pos hu1 hv1) (Nat.lcm_dvd_mul u v)).trans (Nat.mul_le_mul huD hvD)
  have hd_leR : (d:ℝ)≤ (D:ℝ)^2:=by rw [sq];exact_mod_cast hd_le
  rw [norm_mul,norm_real,Real.norm_eq_abs,abs_mul]
  have hlam : |sL D u| * |sL D v| ≤ 1:=by
   have h1:=asL_le1 D u hD
   have h2:=asL_le1 D v hD
   nlinarith [ann (sL D u),ann (sL D v)]
  refine (mlmr hlam (nrmnn _)).trans ?_
  rw [one_mul]
  by_cases hqd : q ∣ d
  ·
   rw [if_pos hqd]
   have hphase : ∀ n∈(Icc M (2*M)).filter (fun n=>d ∣ n),
      eC ((n:ℝ)*((a:ℝ)/q+β))=eC ((n:ℝ)*β):=by
    intro n hn
    have hqn : q ∣ n:=hqd.trans (mem_filter.mp hn).2
    obtain ⟨k,rfl⟩:=hqn
    have hrew : ((q*k:ℕ):ℝ)*((a:ℝ)/q+β)=((q*k:ℕ):ℝ)*β+((k*a:ℤ):ℝ):=by push_cast;field_simp;ring
    rw [hrew,eCai]
   rw [scong rfl hphase]
   refine (norm_sum_dvd_eChar_sub_div_le M d hd_pos β).trans ?_
   have : 2*pi*(d:ℝ) * |β| ≤ 2*pi*(D:ℝ)^2 * |β| := by gcongr
   linarith
  ·
   rw [if_neg hqd,sub_zero]
   have hdβ : (d:ℝ) * |β| ≤ 1/(4*(q:ℝ)) :=
    (mlmr hd_leR (ann β)).trans hβ
   have hdist : 3/(4*(q:ℝ))≤ dI ((d:ℝ)*((a:ℝ)/q+β)) :=
    distInt_mul_rat_add_ge d q a β hq hcop hqd hdβ
   have hdist_pos : 0< dI ((d:ℝ)*((a:ℝ)/q+β)):=lt_of_lt_of_le (by positivity) hdist
   refine (norm_sum_Icc_dvd_eChar_le M (2*M) d hd_pos ((a:ℝ)/q+β) hdist_pos).trans ?_
   have hbound_q : 1/(2*dI ((d:ℝ)*((a:ℝ)/q+β)))≤ (q:ℝ):=by
    calc 1/(2*dI ((d:ℝ)*((a:ℝ)/q+β)))
        ≤ 1/(2*(3/(4*(q:ℝ)))) :=
          odle (by positivity) (by linarith)
      _ = 2/3*(q:ℝ):=by field_simp;ring
      _ ≤ (q:ℝ):=by linarith
   have hrest : (0:ℝ)≤ 2+4*pi*(M:ℝ) * |β| + 2*pi*(D:ℝ)^2 * |β| := by positivity
   linarith
 have hsum_bound : ‖∑ u∈Icc 1 D,∑ v∈Icc 1 D,
   ((sL D u*sL D v:ℝ):ℂ) *
    ((∑ n∈(Icc M (2*M)).filter (fun n=>zzD u v ∣ n),eC ((n:ℝ)*((a:ℝ)/q+β))) -
     (if q ∣ zzD u v then (1/(zzD u v:ℂ))*∑ n∈Icc M (2*M),eC ((n:ℝ)*β) else 0))‖ ≤
   (D:ℝ)^2*((q:ℝ)+2+4*pi*(M:ℝ) * |β| + 2*pi*(D:ℝ)^2 * |β|):=by
  calc _ ≤ ∑ u∈Icc 1 D,‖∑ v∈Icc 1 D,_‖:=norm_sum_le _ _
    _ ≤ ∑ u∈Icc 1 D,∑ v∈Icc 1 D,‖_‖:=sls fun _ _=>norm_sum_le _ _
    _ ≤ ∑ _u∈Icc 1 D,∑ _v∈Icc 1 D,
          ((q:ℝ)+2+4*pi*(M:ℝ) * |β| + 2*pi*(D:ℝ)^2 * |β|) :=
        sls fun u hu=>sls fun v hv=>hterm u hu v hv
    _ = (D:ℝ)^2*((q:ℝ)+2+4*pi*(M:ℝ) * |β| + 2*pi*(D:ℝ)^2 * |β|):=by simp [sum_const,Nat.card_Icc];ring
 have hsub_eq : ∑ u∈Icc 1 D,∑ v∈Icc 1 D,
   ((sL D u*sL D v:ℝ):ℂ) *
    ((∑ n∈(Icc M (2*M)).filter (fun n=>zzD u v ∣ n),eC ((n:ℝ)*((a:ℝ)/q+β))) -
     (if q ∣ zzD u v then (1/(zzD u v:ℂ))*∑ n∈Icc M (2*M),eC ((n:ℝ)*β) else 0)) =
   ∑ u∈Icc 1 D,(∑ v∈Icc 1 D,((sL D u*sL D v:ℝ):ℂ) *
    ∑ n∈(Icc M (2*M)).filter (fun n=>zzD u v ∣ n),eC ((n:ℝ)*((a:ℝ)/q+β)) -
    ∑ v∈Icc 1 D,((sL D u*sL D v:ℝ):ℂ) *
    if q ∣ zzD u v then (1/(zzD u v:ℂ))*∑ n∈Icc M (2*M),eC ((n:ℝ)*β) else 0):=by
  refine scong rfl fun u _=>?_
  rw [← sum_sub_distrib]
  exact scong rfl fun v _=>mul_sub _ _ _
 rw [← hsub_eq]
 rw [mul_assoc]
 exact mlml hsum_bound hG_pos.le
noncomputable def triWeight (N n:ℕ):ℝ:=
 if N=0 then 0 else ((range N).filter (fun k=>k≤ n∧n - k≤ 2*N)).card/(N:ℝ)
lemma triWeight_nonneg (N n:ℕ) : 0≤ triWeight N n:=by unfold triWeight;split_ifs <;> positivity
lemma triWeight_le_one (N n:ℕ) : triWeight N n≤ 1:=by
 unfold triWeight
 split_ifs with h0
 · norm_num
 ·
  rw [div_le_one (by positivity)]
  exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
lemma triWeight_eq_one_of_mem_Icc (N n:ℕ) (hN : 1≤ N) (hn : n∈Icc N (2*N)) :
  triWeight N n=1:=by
 unfold triWeight
 rw [if_neg (by omega)]
 have hn':=mem_Icc.mp hn
 have hfilt : (range N).filter (fun k=>k≤ n∧n - k≤ 2*N)=range N:=by ext k;simp only [mem_filter,mem_range,and_iff_left_iff_imp];omega
 rw [hfilt,card_range,div_self (by positivity)]
lemma sum_triWeight_eChar (N:ℕ) (hN : 1≤ N) (β:ℝ) :
  ∑ n∈Icc 0 (3*N),(triWeight N n:ℂ)*eC ((n:ℝ)*β) =
   (1/(N:ℂ))*(∑ a∈Icc 0 (2*N),eC ((a:ℝ)*β)) *
    (∑ k∈range N,eC ((k:ℝ)*β)):=by
 have hprod : (∑ a∈Icc 0 (2*N),eC ((a:ℝ)*β)) *
   (∑ k∈range N,eC ((k:ℝ)*β)) =
   ∑ p∈Icc 0 (2*N) ×ˢ range N,eC (((p.1+p.2:ℕ):ℝ)*β):=by
  rw [Finset.sum_mul_sum,← Finset.sum_product']
  refine scong rfl fun ⟨a,k⟩ _=>?_
  rw [← eCa];congr 1;push_cast;ring
 rw [mul_assoc,hprod]
 have hmap : ∀ p∈Icc 0 (2*N) ×ˢ range N,p.1+p.2∈Icc 0 (3*N):=by intro ⟨a,k⟩ hp;simp only [mem_product,mem_Icc,mem_range] at hp ⊢;omega
 rw [← sum_fiberwise_of_maps_to hmap,mul_sum]
 refine scong rfl fun n hn=>?_
 have hfib : ∑ p∈(Icc 0 (2*N) ×ˢ range N).filter (fun p=>p.1+p.2=n),
   eC (((p.1+p.2:ℕ):ℝ)*β) =
   (((range N).filter (fun k=>k≤ n∧n - k≤ 2*N)).card:ℂ)*eC ((n:ℝ)*β):=by
  rw [scong rfl (fun p hp=>by rw [(mem_filter.mp hp).2]),sum_const,nsmul_eq_mul]
  congr 1
  have hbij : ((Icc 0 (2*N) ×ˢ range N).filter (fun p=>p.1+p.2=n)).card =
    ((range N).filter (fun k=>k≤ n∧n - k≤ 2*N)).card:=by
   refine Finset.card_bij (fun p _=>p.2) ?_ ?_ ?_
   ·
    intro ⟨a,k⟩ hp
    simp only [mem_filter,mem_product,mem_Icc,mem_range] at hp ⊢
    omega
   ·
    intro ⟨a₁,k₁⟩ h1 ⟨a₂,k₂⟩ h2 hk
    simp only [mem_filter] at h1 h2
    dsimp only at hk
    exact Prod.ext (by omega) hk
   ·
    intro k hk
    simp only [mem_filter,mem_range] at hk
    exact ⟨(n - k,k),mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,hk.2.2⟩,
     mem_range.mpr hk.1⟩,by omega⟩,rfl⟩
  exact_mod_cast hbij
 rw [hfib,← mul_assoc]
 congr 1
 unfold triWeight
 rw [if_neg (by omega)]
 push_cast;ring
lemma norm_sum_triWeight_eChar_le (N:ℕ) (hN : 1≤ N) (β:ℝ) :
  ‖∑ n∈Icc 0 (3*N),(triWeight N n:ℂ)*eC ((n:ℝ)*β)‖ ≤
   3*(N:ℝ)*min (1:ℝ) (if dI β=0 then 1 else 1/((N:ℝ)*dI β)^2):=by
 have h1 : ‖∑ n∈Icc 0 (3*N),(triWeight N n:ℂ)*eC ((n:ℝ)*β)‖≤ 3*(N:ℝ):=by
  rw [sum_triWeight_eChar N hN β,norm_mul,norm_mul,norm_div,norm_one,Complex.norm_natCast]
  have hb1 : ‖∑ a∈Icc 0 (2*N),eC ((a:ℝ)*β)‖≤ 3*(N:ℝ):=by
   calc _ ≤ ∑ _a∈Icc 0 (2*N),‖eC ((_:ℝ)*β)‖:=norm_sum_le _ _
     _ = (2*N+1:ℕ):=by simp [neC]
     _ ≤ 3*(N:ℝ):=by push_cast;linarith [show (1:ℝ)≤ N by exact_mod_cast hN]
  have hb2 : ‖∑ k∈range N,eC ((k:ℝ)*β)‖≤ (N:ℝ):=by
   calc _ ≤ ∑ _k∈range N,‖eC ((_:ℝ)*β)‖:=norm_sum_le _ _
     _ = (N:ℝ):=by simp [neC]
  calc (1/(N:ℝ))*‖∑ a∈Icc 0 (2*N),eC ((a:ℝ)*β)‖ *
        ‖∑ k∈range N,eC ((k:ℝ)*β)‖
      ≤ (1/(N:ℝ))*(3*(N:ℝ))*(N:ℝ):=by gcongr
    _ = 3*(N:ℝ):=by field_simp
 by_cases h0 : dI β=0
 · simp [h0,h1]
 ·
  rw [if_neg h0]
  have hd_pos : 0< dI β:=lt_of_le_of_ne (dI_nn β) (Ne.symm h0)
  have h2 : ‖∑ n∈Icc 0 (3*N),(triWeight N n:ℂ)*eC ((n:ℝ)*β)‖ ≤
    3*(N:ℝ)*(1/((N:ℝ)*dI β)^2):=by
   rw [sum_triWeight_eChar N hN β,norm_mul,norm_mul,norm_div,norm_one,Complex.norm_natCast]
   have hIcc : ∑ a∈Icc 0 (2*N),eC ((a:ℝ)*β) =
     ∑ k∈range (2*N+1),eC (((0:ℤ)+(k:ℤ):ℤ)*β):=by
    refine scong ?_ fun k _=>by simp
    ext k;simp only [mem_Icc,mem_range];omega
   have hb1 : ‖∑ a∈Icc 0 (2*N),eC ((a:ℝ)*β)‖≤ 1/(2*dI β):=by rw [hIcc];exact norm_sum_eChar_range_le 0 (2*N+1) β hd_pos
   have hb2 : ‖∑ k∈range N,eC ((k:ℝ)*β)‖≤ 1/(2*dI β):=by simpa using norm_sum_eChar_range_le 0 N β hd_pos
   calc (1/(N:ℝ))*‖∑ a∈Icc 0 (2*N),eC ((a:ℝ)*β)‖ *
         ‖∑ k∈range N,eC ((k:ℝ)*β)‖
       ≤ (1/(N:ℝ))*(1/(2*dI β))*(1/(2*dI β)):=by gcongr
     _ = (1/4)*((N:ℝ)*(1/((N:ℝ)*dI β)^2)):=by
         have hNne : (N:ℝ)≠0:=by positivity
         have hdne : dI β≠0:=hd_pos.ne'
         field_simp;ring
     _ ≤ 3*(N:ℝ)*(1/((N:ℝ)*dI β)^2):=by
         have : (0:ℝ)≤ (N:ℝ)*(1/((N:ℝ)*dI β)^2):=by positivity
         linarith
  rw [mul_min_of_nonneg _ _ (by positivity)]
  exact le_min (by linarith) h2
noncomputable def nHT (D N:ℕ) (α:ℝ):ℂ:=
 ∑ n∈Icc 0 (3*N),((triWeight N n*sN D n:ℝ):ℂ)*eC ((n:ℝ)*α)
lemma abs_triWeight_sub_le (N m n:ℕ) (hN : 1≤ N) (hmn : m≤ n) :
  |triWeight N m - triWeight N n| ≤ ((n - m:ℕ):ℝ)/(N:ℝ):=by
 have hNpos : (0:ℝ)< N:=by positivity
 unfold triWeight
 rw [if_neg (by omega),if_neg (by omega),← sub_div,abs_div,abs_of_pos hNpos]
 refine dldr ?_ hNpos.le
 set A:=(range N).filter (fun k=>k≤ m∧m - k≤ 2*N)
 set B:=(range N).filter (fun k=>k≤ n∧n - k≤ 2*N)
 have hAB : (A \ B).card≤ n - m:=by
  have hsub : A \ B⊆Ico (m - 2*N) (n - 2*N):=by
   intro k hk
   obtain ⟨hA,hnotB⟩:=mem_sdiff.mp hk
   simp only [A,B,mem_filter,mem_range] at hA hnotB
   refine mem_Ico.mpr ⟨by omega,?_⟩
   by_contra hge;push Not at hge
   exact hnotB ⟨hA.1,by omega,by omega⟩
  exact (card_le_card hsub).trans (by simp;omega)
 have hBA : (B \ A).card≤ n - m:=by
  have hsub : B \ A⊆Ioc m n:=by
   intro k hk
   obtain ⟨hB,hnotA⟩:=mem_sdiff.mp hk
   simp only [A,B,mem_filter,mem_range] at hB hnotA
   refine mem_Ioc.mpr ⟨?_,hB.2.1⟩
   by_contra hle;push Not at hle
   exact hnotA ⟨hB.1,hle,by omega⟩
  exact (card_le_card hsub).trans (by simp)
 have h1 : (A.card:ℝ) - (B.card:ℝ)≤ ((n - m:ℕ):ℝ):=by
  have hnat : A.card≤ B.card+(A \ B).card:=by
   have:=Finset.card_sdiff_add_card_inter A B
   have:=card_le_card (Finset.inter_subset_right (s₁:=A) (s₂:=B))
   omega
  have : A.card≤ B.card+(n - m):=hnat.trans (Nat.add_le_add_left hAB _)
  have hR : (A.card:ℝ)≤ (B.card:ℝ)+((n - m:ℕ):ℝ):=by exact_mod_cast this
  linarith
 have h2 : (B.card:ℝ) - (A.card:ℝ)≤ ((n - m:ℕ):ℝ):=by
  have hnat : B.card≤ A.card+(B \ A).card:=by
   have:=Finset.card_sdiff_add_card_inter B A
   have:=card_le_card (Finset.inter_subset_right (s₁:=B) (s₂:=A))
   omega
  have : B.card≤ A.card+(n - m):=hnat.trans (Nat.add_le_add_left hBA _)
  have hR : (B.card:ℝ)≤ (A.card:ℝ)+((n - m:ℕ):ℝ):=by exact_mod_cast this
  linarith
 exact abs_le.mpr ⟨by linarith,h1⟩
lemma norm_sum_triWeight_dvd_sub_div_le (N d:ℕ) (hN : 1≤ N) (hd : 1≤ d) (β:ℝ) :
  ‖(∑ n∈(Icc 0 (3*N)).filter (fun n=>d ∣ n),(triWeight N n:ℂ)*eC ((n:ℝ)*β)) -
   (1/(d:ℂ))*∑ n∈Icc 0 (3*N),(triWeight N n:ℂ)*eC ((n:ℝ)*β)‖ ≤
   12+30*(N:ℝ) * |β| + 10*(d:ℝ) * |β| := by
 set S_d:=(Icc 0 (3*N)).filter (fun n=>d ∣ n)
 by_cases hdN : N< d
 ·
  have hSd_le : S_d.card≤ 4:=by
   have hsub : S_d⊆(range 4).image (fun k=>d*k):=by
    intro m hm
    obtain ⟨k,rfl⟩:=(mem_filter.mp hm).2
    have hm2:=(mem_Icc.mp (mem_filter.mp hm).1).2
    refine mem_image.mpr ⟨k,mem_range.mpr ?_,rfl⟩
    nlinarith
   exact (card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  have h1 : ‖∑ n∈S_d,(triWeight N n:ℂ)*eC ((n:ℝ)*β)‖≤ 4:=by
   calc _ ≤ ∑ n∈S_d,‖(triWeight N n:ℂ)*eC ((n:ℝ)*β)‖:=norm_sum_le _ _
     _ ≤ ∑ _n∈S_d,(1:ℝ):=by
         refine sls fun n _=>?_
         rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg (triWeight_nonneg N n),
           neC,mul_one]
         exact triWeight_le_one N n
     _ = (S_d.card:ℝ):=by simp
     _ ≤ 4:=by exact_mod_cast hSd_le
  have h2 : ‖(1/(d:ℂ))*∑ n∈Icc 0 (3*N),(triWeight N n:ℂ)*eC ((n:ℝ)*β)‖≤ 4:=by
   rw [norm_mul,norm_div,norm_one,Complex.norm_natCast]
   have hsum : ‖∑ n∈Icc 0 (3*N),(triWeight N n:ℂ)*eC ((n:ℝ)*β)‖≤ 3*(N:ℝ)+1:=by
    calc _ ≤ ∑ n∈Icc 0 (3*N),‖(triWeight N n:ℂ)*eC ((n:ℝ)*β)‖:=norm_sum_le _ _
      _ ≤ ∑ _n∈Icc 0 (3*N),(1:ℝ):=by
          refine sls fun n _=>?_
          rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg (triWeight_nonneg N n),
            neC,mul_one]
          exact triWeight_le_one N n
      _ = (3*N+1:ℕ):=by simp
      _ = 3*(N:ℝ)+1:=by push_cast;ring
   calc (1/(d:ℝ))*‖∑ n∈Icc 0 (3*N),(triWeight N n:ℂ)*eC ((n:ℝ)*β)‖
       ≤ (1/(d:ℝ))*(3*(N:ℝ)+1):=mlml hsum (by positivity)
     _ ≤ 4:=by
         rw [one_div_mul_eq_div,div_le_iff₀ (by positivity)]
         have : (N:ℝ)+1≤ d:=by exact_mod_cast hdN
         linarith [show (1:ℝ)≤ N by exact_mod_cast hN]
  have hsub : ‖(∑ n∈S_d,(triWeight N n:ℂ)*eC ((n:ℝ)*β)) -
    (1/(d:ℂ))*∑ n∈Icc 0 (3*N),(triWeight N n:ℂ)*eC ((n:ℝ)*β)‖≤ 8 :=
   (norm_sub_le _ _).trans (by linarith)
  have hpos_rest : (0:ℝ)≤ 30*(N:ℝ) * |β| + 10*(d:ℝ) * |β| := by positivity
  linarith
 push Not at hdN
 set B:=S_d.biUnion (fun m=>Ico m (m+d))
 have hdisj : (S_d : Set ℕ).PairwiseDisjoint (fun m=>Ico m (m+d)):=by
  intro m₁ hm₁ m₂ hm₂ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  have h1:=mem_Ico.mp hx1;have h2:=mem_Ico.mp hx2
  obtain ⟨k₁,rfl⟩:=(mem_filter.mp hm₁).2
  obtain ⟨k₂,rfl⟩:=(mem_filter.mp hm₂).2
  have hk : k₁≠k₂:=fun h=>hne (by rw [h])
  rcases lt_or_gt_of_ne hk with hlt | hgt <;> nlinarith
 have hI_sub_B : Icc 0 (3*N)⊆B:=by
  intro n hn
  have hn':=mem_Icc.mp hn
  set m:=d*(n/d)
  have hm_le : m≤ n:=Nat.mul_div_le n d
  have hn_lt : n< m+d:=by
   have:=Nat.div_add_mod n d;have:=Nat.mod_lt n hd;omega
  exact mem_biUnion.mpr ⟨m,mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,by omega⟩,dvd_mul_right d _⟩,
   mem_Ico.mpr ⟨hm_le,hn_lt⟩⟩
 have hB_sdiff : (B \ Icc 0 (3*N)).card≤ d:=by
  have hsub : B \ Icc 0 (3*N)⊆Ioc (3*N) (3*N+d):=by
   intro n hn
   obtain ⟨hB,hnotI⟩:=mem_sdiff.mp hn
   obtain ⟨m,hm,hnm⟩:=mem_biUnion.mp hB
   have hmI:=mem_Icc.mp (mem_filter.mp hm).1
   have hnm':=mem_Ico.mp hnm
   refine mem_Ioc.mpr ⟨?_,by omega⟩
   by_contra hle;push Not at hle
   exact hnotI (mem_Icc.mpr ⟨Nat.zero_le _,hle⟩)
  exact (card_le_card hsub).trans (by simp)
 have hSd_card : (S_d.card:ℝ)*(d:ℝ)≤ 3*(N:ℝ)+(d:ℝ):=by
  have hsub : S_d⊆(range (3*N/d+1)).image (fun k=>d*k):=by
   intro m hm
   obtain ⟨k,rfl⟩:=(mem_filter.mp hm).2
   have hm2:=(mem_Icc.mp (mem_filter.mp hm).1).2
   refine mem_image.mpr ⟨k,mem_range.mpr ?_,rfl⟩
   have : k≤ 3*N/d:=(Nat.mul_div_right k hd) ▸ Nat.div_le_div_right hm2
   omega
  have hc : S_d.card≤ 3*N/d+1 :=
   (card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  have hnat : S_d.card*d≤ 3*N+d:=by
   calc S_d.card*d≤ (3*N/d+1)*d:=Nat.mul_le_mul_right d hc
     _ = d*(3*N/d)+d:=by ring
     _ ≤ 3*N+d:=Nat.add_le_add_right (Nat.mul_div_le (3*N) d) d
  exact_mod_cast hnat
 have hstep1 : ‖(d:ℂ)*(∑ m∈S_d,(triWeight N m:ℂ)*eC ((m:ℝ)*β)) -
   ∑ n∈B,(triWeight N n:ℂ)*eC ((n:ℝ)*β)‖ ≤
   (S_d.card:ℝ)*(d:ℝ)*((d:ℝ)/(N:ℝ)+2*pi*(d:ℝ) * |β|):=by
  rw [sum_biUnion hdisj,mul_sum,← sum_sub_distrib]
  calc _ ≤ ∑ m∈S_d,‖(d:ℂ)*((triWeight N m:ℂ)*eC ((m:ℝ)*β)) -
        ∑ n∈Ico m (m+d),(triWeight N n:ℂ)*eC ((n:ℝ)*β)‖:=norm_sum_le _ _
    _ ≤ ∑ _m∈S_d,(d:ℝ)*((d:ℝ)/(N:ℝ)+2*pi*(d:ℝ) * |β|):=by
        refine sls fun m _=>?_
        have hcard : (Ico m (m+d)).card=d:=by simp
        have hdm : (d:ℂ)*((triWeight N m:ℂ)*eC ((m:ℝ)*β)) =
            ∑ _n∈Ico m (m+d),(triWeight N m:ℂ)*eC ((m:ℝ)*β):=by
          rw [sum_const,hcard,nsmul_eq_mul]
        rw [hdm,← sum_sub_distrib]
        calc _ ≤ ∑ n∈Ico m (m+d),
              ‖(triWeight N m:ℂ)*eC ((m:ℝ)*β) - (triWeight N n:ℂ)*eC ((n:ℝ)*β)‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _n∈Ico m (m+d),((d:ℝ)/(N:ℝ)+2*pi*(d:ℝ) * |β|):=by
              refine sls fun n hn=>?_
              have hmn : m≤ n:=(mem_Ico.mp hn).1
              have hlt : n< m+d:=(mem_Ico.mp hn).2
              have hsplit : (triWeight N m:ℂ)*eC ((m:ℝ)*β) -
                  (triWeight N n:ℂ)*eC ((n:ℝ)*β) =
                  ((triWeight N m - triWeight N n:ℝ):ℂ)*eC ((m:ℝ)*β) +
                  (triWeight N n:ℂ)*(eC ((m:ℝ)*β) - eC ((n:ℝ)*β)):=by
                push_cast;ring
              rw [hsplit]
              refine (norm_add_le _ _).trans (ala ?_ ?_)
              ·
                rw [norm_mul,norm_real,Real.norm_eq_abs,neC,mul_one]
                refine (abs_triWeight_sub_le N m n hN hmn).trans ?_
                exact dldr (by exact_mod_cast (show n - m≤ d by omega)) (by positivity)
              ·
                rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg (triWeight_nonneg N n)]
                calc triWeight N n*‖eC ((m:ℝ)*β) - eC ((n:ℝ)*β)‖
                    ≤ 1*(2*pi * |(m:ℝ)*β - (n:ℝ)*β|) :=
                      mlm (triWeight_le_one N n) (norm_eChar_sub_eChar_le _ _) (nrmnn _) (by norm_num)
                  _ = 2*pi * |(m:ℝ) - n| * |β| := by rw [one_mul,← sub_mul,abs_mul];ring
                  _ ≤ 2*pi*(d:ℝ) * |β| := by
                      have hmnR : (m:ℝ)≤ n:=by exact_mod_cast hmn
                      have hltR : (n:ℝ)< (m:ℝ)+d:=by exact_mod_cast hlt
                      have habs : |(m:ℝ) - n| ≤ d:=by
                        rw [abs_sub_comm,abs_of_nonneg (by linarith)]
                        linarith
                      gcongr
          _ = (d:ℝ)*((d:ℝ)/(N:ℝ)+2*pi*(d:ℝ) * |β|):=by rw [sum_const,hcard,nsmul_eq_mul]
    _ = (S_d.card:ℝ)*(d:ℝ)*((d:ℝ)/(N:ℝ)+2*pi*(d:ℝ) * |β|):=by rw [sum_const,nsmul_eq_mul];ring
 have hstep2 : ‖(∑ n∈B,(triWeight N n:ℂ)*eC ((n:ℝ)*β)) -
   ∑ n∈Icc 0 (3*N),(triWeight N n:ℂ)*eC ((n:ℝ)*β)‖≤ (d:ℝ):=by
  rw [← sum_sdiff hI_sub_B,add_sub_cancel_right]
  calc _ ≤ ∑ n∈B \ Icc 0 (3*N),‖(triWeight N n:ℂ)*eC ((n:ℝ)*β)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _n∈B \ Icc 0 (3*N),(1:ℝ):=by
        refine sls fun n _=>?_
        rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg (triWeight_nonneg N n),
          neC,mul_one]
        exact triWeight_le_one N n
    _ = (B \ Icc 0 (3*N)).card:=by simp
    _ ≤ (d:ℝ):=by exact_mod_cast hB_sdiff
 have hcomb : ‖(d:ℂ)*((∑ n∈S_d,(triWeight N n:ℂ)*eC ((n:ℝ)*β)) -
   (1/(d:ℂ))*∑ n∈Icc 0 (3*N),(triWeight N n:ℂ)*eC ((n:ℝ)*β))‖ ≤
   (d:ℝ)*(12+30*(N:ℝ) * |β| + 10*(d:ℝ) * |β|):=by
  have hdC : (d:ℂ)≠0:=by exact_mod_cast (by omega : d≠0)
  have hrew : (d:ℂ)*((∑ n∈S_d,(triWeight N n:ℂ)*eC ((n:ℝ)*β)) -
    (1/(d:ℂ))*∑ n∈Icc 0 (3*N),(triWeight N n:ℂ)*eC ((n:ℝ)*β)) =
    ((d:ℂ)*(∑ m∈S_d,(triWeight N m:ℂ)*eC ((m:ℝ)*β)) -
     ∑ n∈B,(triWeight N n:ℂ)*eC ((n:ℝ)*β)) +
    ((∑ n∈B,(triWeight N n:ℂ)*eC ((n:ℝ)*β)) -
     ∑ n∈Icc 0 (3*N),(triWeight N n:ℂ)*eC ((n:ℝ)*β)):=by
   rw [mul_sub,← mul_assoc,mul_one_div_cancel hdC,one_mul]
   ring
  rw [hrew]
  refine (norm_add_le _ _).trans ((ala hstep1 hstep2).trans ?_)
  have hpi_lt : pi< 3.2:=lt_trans Real.pi_lt_d2 (by norm_num)
  have hN_pos : (0:ℝ)< N:=by positivity
  have hdNR : (d:ℝ)/(N:ℝ)≤ 1:=(div_le_one hN_pos).mpr (by exact_mod_cast hdN)
  have h1 : (S_d.card:ℝ)*(d:ℝ)*((d:ℝ)/(N:ℝ)+2*pi*(d:ℝ) * |β|) ≤
    (3*(N:ℝ)+(d:ℝ))*((d:ℝ)/(N:ℝ)+2*pi*(d:ℝ) * |β|) :=
   mlmr hSd_card (by positivity)
  have h2 : (3*(N:ℝ)+(d:ℝ))*((d:ℝ)/(N:ℝ))=3*(d:ℝ)+(d:ℝ)*((d:ℝ)/(N:ℝ)):=by field_simp
  have h3 : (3*(N:ℝ)+(d:ℝ))*(2*pi*(d:ℝ) * |β|) =
    (d:ℝ)*(6*pi*(N:ℝ) * |β| + 2*pi*(d:ℝ) * |β|):=by ring
  have h4 : 6*pi*(N:ℝ) * |β| ≤ 30*(N:ℝ) * |β| := by nlinarith [mnn hN_pos.le (ann β)]
  have h5 : 2*pi*(d:ℝ) * |β| ≤ 10*(d:ℝ) * |β| := by nlinarith [mnn (show (0:ℝ)≤ (d:ℝ) by positivity) (ann β)]
  nlinarith
 rw [norm_mul,Complex.norm_natCast] at hcomb
 exact le_of_mul_le_mul_left hcomb (by positivity)
lemma norm_nuHatTri_le_of_rat (D N q:ℕ) (a:ℤ) (β:ℝ)
  (hD : 1≤ D) (hN : 1≤ N) (hq : 1≤ q) (hcop : Int.gcd a q=1)
  (hβ : (D:ℝ)^2 * |β| ≤ 1/(4*(q:ℝ))) :
  ‖nHT D N ((a:ℝ)/q+β)‖ ≤
   3*(N:ℝ)*(sG D * |sS D q|) *
    min (1:ℝ) (if dI β=0 then 1 else 1/((N:ℝ)*dI β)^2) +
   sG D*(D:ℝ)^2*(4*(q:ℝ)+12+30*(N:ℝ) * |β| + 10*(D:ℝ)^2 * |β|):=by
 have hG_pos : 0< sG D:=sG_pos D hD
 suffices hdiff : ‖nHT D N ((a:ℝ)/q+β) -
   ((sG D*sS D q:ℝ):ℂ) *
    ∑ n∈Icc 0 (3*N),(triWeight N n:ℂ)*eC ((n:ℝ)*β)‖ ≤
   sG D*(D:ℝ)^2*(4*(q:ℝ)+12+30*(N:ℝ) * |β| + 10*(D:ℝ)^2 * |β|) by
  have htri:=norm_add_le
   (nHT D N ((a:ℝ)/q+β) - ((sG D*sS D q:ℝ):ℂ) *
    ∑ n∈Icc 0 (3*N),(triWeight N n:ℂ)*eC ((n:ℝ)*β))
   (((sG D*sS D q:ℝ):ℂ) *
    ∑ n∈Icc 0 (3*N),(triWeight N n:ℂ)*eC ((n:ℝ)*β))
  rw [sub_add_cancel] at htri
  refine htri.trans ?_
  rw [norm_mul,norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos hG_pos]
  have hmain_bd:=norm_sum_triWeight_eChar_le N hN β
  have hmul : sG D * |sS D q| *
    ‖∑ n∈Icc 0 (3*N),(triWeight N n:ℂ)*eC ((n:ℝ)*β)‖ ≤
    3*(N:ℝ)*(sG D * |sS D q|) *
      min (1:ℝ) (if dI β=0 then 1 else 1/((N:ℝ)*dI β)^2):=by
   have:=mlml hmain_bd (mnn hG_pos.le (ann (sS D q)))
   linarith
  linarith
 have hexp : nHT D N ((a:ℝ)/q+β) -
   ((sG D*sS D q:ℝ):ℂ) *
    ∑ n∈Icc 0 (3*N),(triWeight N n:ℂ)*eC ((n:ℝ)*β) =
   (sG D:ℂ)*∑ u∈Icc 1 D,∑ v∈Icc 1 D,
    ((sL D u*sL D v:ℝ):ℂ) *
    ((∑ n∈(Icc 0 (3*N)).filter (fun n=>zzD u v ∣ n),
       (triWeight N n:ℂ)*eC ((n:ℝ)*((a:ℝ)/q+β))) -
     (if q ∣ zzD u v then (1/(zzD u v:ℂ)) *
       ∑ n∈Icc 0 (3*N),(triWeight N n:ℂ)*eC ((n:ℝ)*β) else 0)):=by
  have h1 : nHT D N ((a:ℝ)/q+β) =
    (sG D:ℂ)*∑ u∈Icc 1 D,∑ v∈Icc 1 D,
      ((sL D u*sL D v:ℝ):ℂ) *
      ∑ n∈(Icc 0 (3*N)).filter (fun n=>zzD u v ∣ n),
       (triWeight N n:ℂ)*eC ((n:ℝ)*((a:ℝ)/q+β)):=by
   unfold nHT
   have hre : ∀ n∈Icc 0 (3*N),
      ((triWeight N n*sN D n:ℝ):ℂ)*eC ((n:ℝ)*((a:ℝ)/q+β)) =
      (sG D:ℂ)*∑ u∈Icc 1 D,∑ v∈Icc 1 D,
       ((sL D u*sL D v:ℝ):ℂ) *
        (if zzD u v ∣ n then (triWeight N n:ℂ)*eC ((n:ℝ)*((a:ℝ)/q+β)) else 0):=by
    intro n _
    rw [sN_exp]
    have hsw : triWeight N n*(sG D*∑ a∈Icc 1 D,∑ b∈Icc 1 D,
        if zzD a b ∣ n then sL D a*sL D b else 0) =
       sG D*(triWeight N n*∑ a∈Icc 1 D,∑ b∈Icc 1 D,
        if zzD a b ∣ n then sL D a*sL D b else 0):=by ring
    rw [hsw,ofReal_mul,ofReal_mul,mul_assoc]
    congr 1
    rw [ofReal_sum,mul_sum,sum_mul]
    refine scong rfl fun u _=>?_
    rw [ofReal_sum,mul_sum,sum_mul]
    refine scong rfl fun v _=>?_
    split_ifs <;> push_cast <;> ring
   rw [scong rfl hre,← mul_sum]
   congr 1
   rw [sum_comm]
   refine scong rfl fun u _=>?_
   rw [sum_comm]
   refine scong rfl fun v _=>?_
   rw [← mul_sum,sum_filter]
  have h2 : ((sG D*sS D q:ℝ):ℂ) *
    ∑ n∈Icc 0 (3*N),(triWeight N n:ℂ)*eC ((n:ℝ)*β) =
    (sG D:ℂ)*∑ u∈Icc 1 D,∑ v∈Icc 1 D,
      ((sL D u*sL D v:ℝ):ℂ) *
      (if q ∣ zzD u v then (1/(zzD u v:ℂ)) *
       ∑ n∈Icc 0 (3*N),(triWeight N n:ℂ)*eC ((n:ℝ)*β) else 0):=by
   unfold sS
   rw [ofReal_mul,mul_assoc]
   congr 1
   rw [ofReal_sum,sum_mul]
   refine scong rfl fun u _=>?_
   rw [ofReal_sum,sum_mul]
   refine scong rfl fun v _=>?_
   split_ifs <;> push_cast <;> ring
  rw [h1,h2,← mul_sub]
  congr 1
  rw [← sum_sub_distrib]
  refine scong rfl fun u _=>?_
  rw [← sum_sub_distrib]
  refine scong rfl fun v _=>(mul_sub _ _ _).symm
 rw [hexp,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos hG_pos,mul_assoc]
 refine mlml ?_ hG_pos.le
 have hterm : ∀ u∈Icc 1 D,∀ v∈Icc 1 D,
   ‖((sL D u*sL D v:ℝ):ℂ) *
    ((∑ n∈(Icc 0 (3*N)).filter (fun n=>zzD u v ∣ n),
       (triWeight N n:ℂ)*eC ((n:ℝ)*((a:ℝ)/q+β))) -
     (if q ∣ zzD u v then (1/(zzD u v:ℂ)) *
       ∑ n∈Icc 0 (3*N),(triWeight N n:ℂ)*eC ((n:ℝ)*β) else 0))‖ ≤
   4*(q:ℝ)+12+30*(N:ℝ) * |β| + 10*(D:ℝ)^2 * |β| := by
  intro u hu v hv
  set d:=zzD u v
  have hu1:=(mem_Icc.mp hu).1
  have hv1:=(mem_Icc.mp hv).1
  have huD:=(mem_Icc.mp hu).2
  have hvD:=(mem_Icc.mp hv).2
  have hd_pos : 1≤ d:=Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
  have hd_le : d≤ D*D :=
   (Nat.le_of_dvd (Nat.mul_pos hu1 hv1) (Nat.lcm_dvd_mul u v)).trans (Nat.mul_le_mul huD hvD)
  have hd_leR : (d:ℝ)≤ (D:ℝ)^2:=by rw [sq];exact_mod_cast hd_le
  rw [norm_mul,norm_real,Real.norm_eq_abs,abs_mul]
  have hlam : |sL D u| * |sL D v| ≤ 1:=by
   have h1:=asL_le1 D u hD
   have h2:=asL_le1 D v hD
   nlinarith [ann (sL D u),ann (sL D v)]
  refine (mlmr hlam (nrmnn _)).trans ?_
  rw [one_mul]
  by_cases hqd : q ∣ d
  ·
   rw [if_pos hqd]
   have hphase : ∀ n∈(Icc 0 (3*N)).filter (fun n=>d ∣ n),
      (triWeight N n:ℂ)*eC ((n:ℝ)*((a:ℝ)/q+β)) =
      (triWeight N n:ℂ)*eC ((n:ℝ)*β):=by
    intro n hn
    obtain ⟨k,rfl⟩:=hqd.trans (mem_filter.mp hn).2
    congr 1
    have hrew : ((q*k:ℕ):ℝ)*((a:ℝ)/q+β)=((q*k:ℕ):ℝ)*β+((k*a:ℤ):ℝ):=by push_cast;field_simp;ring
    rw [hrew,eCai]
   rw [scong rfl hphase]
   refine (norm_sum_triWeight_dvd_sub_div_le N d hN hd_pos β).trans ?_
   have : 10*(d:ℝ) * |β| ≤ 10*(D:ℝ)^2 * |β| := by gcongr
   have hq_nn : (0:ℝ)≤ 4*(q:ℝ):=by positivity
   linarith
  ·
   rw [if_neg hqd,sub_zero]
   have hdβ : (d:ℝ) * |β| ≤ 1/(4*(q:ℝ)) :=
    (mlmr hd_leR (ann β)).trans hβ
   have hdist : 3/(4*(q:ℝ))≤ dI ((d:ℝ)*((a:ℝ)/q+β)) :=
    distInt_mul_rat_add_ge d q a β hq hcop hqd hdβ
   have hdist_pos : 0< dI ((d:ℝ)*((a:ℝ)/q+β)):=lt_of_lt_of_le (by positivity) hdist
   have hrew_tri : ∑ n∈(Icc 0 (3*N)).filter (fun n=>d ∣ n),
      (triWeight N n:ℂ)*eC ((n:ℝ)*((a:ℝ)/q+β)) =
      (1/(N:ℂ))*∑ r∈range N,
       ∑ n∈(Icc r (r+2*N)).filter (fun n=>d ∣ n),
        eC ((n:ℝ)*((a:ℝ)/q+β)):=by
    have hterm_n : ∀ n∈(Icc 0 (3*N)).filter (fun n=>d ∣ n),
       (triWeight N n:ℂ)*eC ((n:ℝ)*((a:ℝ)/q+β)) =
       (1/(N:ℂ))*∑ r∈range N,
        if r≤ n∧n≤ r+2*N then eC ((n:ℝ)*((a:ℝ)/q+β)) else 0:=by
      intro n _
      unfold triWeight
      rw [if_neg (by omega),← sum_filter,sum_const,nsmul_eq_mul]
      have hfeq : (range N).filter (fun r=>r≤ n∧n≤ r+2*N) =
        (range N).filter (fun k=>k≤ n∧n - k≤ 2*N):=by
       ext k;simp only [mem_filter,mem_range];omega
      rw [hfeq];push_cast;ring
    rw [scong rfl hterm_n,← mul_sum,sum_comm]
    congr 1
    refine scong rfl fun r hr=>?_
    have hrN:=mem_range.mp hr
    rw [← sum_filter]
    refine scong ?_ fun _ _=>rfl
    ext n;simp only [mem_filter,mem_Icc];omega
   rw [hrew_tri,norm_mul,norm_div,norm_one,Complex.norm_natCast]
   have hinner_r : ∀ r∈range N,
      ‖∑ n∈(Icc r (r+2*N)).filter (fun n=>d ∣ n),
       eC ((n:ℝ)*((a:ℝ)/q+β))‖≤ (q:ℝ):=by
    intro r _
    refine (norm_sum_Icc_dvd_eChar_le r (r+2*N) d hd_pos ((a:ℝ)/q+β) hdist_pos).trans ?_
    calc 1/(2*dI ((d:ℝ)*((a:ℝ)/q+β)))
        ≤ 1/(2*(3/(4*(q:ℝ)))) :=
          odle (by positivity) (by linarith)
      _ = 2/3*(q:ℝ):=by field_simp;ring
      _ ≤ (q:ℝ):=by linarith
   calc (1/(N:ℝ))*‖∑ r∈range N,_‖
       ≤ (1/(N:ℝ))*∑ r∈range N,‖_‖:=mlml (norm_sum_le _ _) (by positivity)
     _ ≤ (1/(N:ℝ))*∑ _r∈range N,(q:ℝ) :=
         mlml (sls hinner_r) (by positivity)
     _ = (q:ℝ):=by rw [sum_const,card_range,nsmul_eq_mul];field_simp
     _ ≤ 4*(q:ℝ)+12+30*(N:ℝ) * |β| + 10*(D:ℝ)^2 * |β| := by
         have : (0:ℝ)≤ 30*(N:ℝ) * |β| + 10*(D:ℝ)^2 * |β| := by positivity
         linarith
 calc ‖∑ u∈Icc 1 D,∑ v∈Icc 1 D,_‖
     ≤ ∑ u∈Icc 1 D,‖∑ v∈Icc 1 D,_‖:=norm_sum_le _ _
   _ ≤ ∑ u∈Icc 1 D,∑ v∈Icc 1 D,‖_‖:=sls fun _ _=>norm_sum_le _ _
   _ ≤ ∑ _u∈Icc 1 D,∑ _v∈Icc 1 D,
         (4*(q:ℝ)+12+30*(N:ℝ) * |β| + 10*(D:ℝ)^2 * |β|) :=
       sls fun u hu=>sls fun v hv=>hterm u hu v hv
   _ = (D:ℝ)^2*(4*(q:ℝ)+12+30*(N:ℝ) * |β| + 10*(D:ℝ)^2 * |β|):=by simp [sum_const,Nat.card_Icc];ring
lemma selbergG_le_mertens (D:ℕ) (hD : 2≤ D) : sG D≤ exp 11*log D:=by
 unfold sG
 let P_D:=(Icc 1 D).filter zzB
 have heuler : ∑ r∈(Icc 1 D).filter Squarefree,(1:ℝ)/r.totient ≤
   ∏ p∈P_D,∑ e∈range 2,(1:ℝ)/(p^e).totient:=by
  refine sum_le_euler_prod P_D (fun p hp=>(mem_filter.mp hp).2) 1
   (fun m=>(1:ℝ)/m.totient) (fun _=>by positivity) (by simp) ?_
   ((Icc 1 D).filter Squarefree) ?_
  · intro a b hcop;rw [Nat.totient_mul hcop];push_cast;ring_nf;exact le_rfl
  ·
   intro r hr
   have hrI:=mem_Icc.mp (mem_filter.mp hr).1
   have hr_sq:=(mem_filter.mp hr).2
   refine ⟨hrI.1,?_,?_⟩
   ·
    intro p hp
    have hprime:=zzE hp
    have hle:=(Nat.le_of_dvd hrI.1 (Nat.dvd_of_mem_primeFactors hp)).trans hrI.2
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hprime.pos,hle⟩,hprime⟩
   ·
    intro p hp
    have hprime:=(mem_filter.mp hp).2
    by_contra hgt;push Not at hgt
    have h2le : 2≤ r.factorization p:=by omega
    have hpp : p*p ∣ r:=by rw [← sq];exact (hprime.pow_dvd_iff_le_factorization (by omega)).mpr h2le
    exact hprime.ne_one (Nat.isUnit_iff.mp (hr_sq p hpp))
 have hprod_eq : ∏ p∈P_D,∑ e∈range 2,(1:ℝ)/(p^e).totient =
   ∏ p∈P_D,(1 - (1:ℝ)/p)⁻¹:=by
  refine pcong rfl fun p hp=>?_
  have hprime:=(mem_filter.mp hp).2
  have hp1 : (1:ℝ)< p:=by exact_mod_cast hprime.one_lt
  rw [sum_range_succ,Finset.sum_range_one,pow_zero,pow_one,
   Nat.totient_one,Nat.totient_prime hprime]
  have hsub : ((p - 1:ℕ):ℝ)=(p:ℝ) - 1:=by
   have h1 : 1≤ p:=hprime.pos
   exact_mod_cast Nat.cast_sub (R:=ℝ) h1
  rw [hsub]
  have hpne : (p:ℝ)≠0:=by positivity
  have hp1ne : (p:ℝ) - 1≠0:=by linarith
  field_simp;ring
 calc ∑ r∈(Icc 1 D).filter Squarefree,(1:ℝ)/r.totient
     ≤ ∏ p∈P_D,∑ e∈range 2,(1:ℝ)/(p^e).totient:=heuler
   _ = ∏ p∈(Icc 1 D).filter zzB,(1 - (1:ℝ)/p)⁻¹:=hprod_eq
   _ ≤ exp 11*log D:=mert_le D hD
lemma rlog_rp {x ε : ℝ} (hx : 1≤ x) (hε : 0< ε) :
  log x≤ x^ε/ε:=by
 have hx_pos : 0< x:=by linarith
 have h1 : log (x^ε)≤ x^ε - 1:=Real.log_le_sub_one_of_pos (rppos hx_pos ε)
 rw [Real.log_rpow hx_pos] at h1
 rw [le_div_iff₀ hε]
 linarith
lemma fejerK_add_int (M:ℕ) (t:ℝ) (k:ℤ) : fK M (t+k)=fK M t:=by
 unfold fK
 have hsum : ∑ j∈range M,eC ((j:ℝ)*(t+k)) =
   ∑ j∈range M,eC ((j:ℝ)*t):=by
  refine scong rfl fun j _=>?_
  rw [mul_add,show (j:ℝ)*(k:ℝ)=(((j:ℤ)*k:ℤ):ℝ) by push_cast;ring,eCai]
 rw [hsum]
noncomputable def wQ (Q n:ℕ):ℝ:=
 ∑ q∈(Icc 1 Q).filter (fun q=>Squarefree q∧q ∣ n),
  (q:ℝ)*(3:ℝ)^q.primeFactors.card/(q.totient:ℝ)
lemma wQ_nonneg (Q n:ℕ) : 0≤ wQ Q n :=
 snn fun _ _=>by positivity
lemma wQ_zero_le (Q:ℕ) : wQ Q 0≤ 5*(Q:ℝ)^2:=by
 unfold wQ
 calc ∑ q∈(Icc 1 Q).filter (fun q=>Squarefree q∧q ∣ 0),
       (q:ℝ)*(3:ℝ)^q.primeFactors.card/(q.totient:ℝ)
     ≤ ∑ _q∈(Icc 1 Q).filter (fun q=>Squarefree q∧q ∣ 0),5*(Q:ℝ):=by
       refine sls fun q hq=>?_
       have hqI:=mem_Icc.mp (mem_filter.mp hq).1
       have hqsq:=(mem_filter.mp hq).2.1
       have h5:=tpo_5 q hqsq
       have hqQ : (q:ℝ)≤ Q:=by exact_mod_cast hqI.2
       calc (q:ℝ)*(3:ℝ)^q.primeFactors.card/(q.totient:ℝ)
           = (q:ℝ)*((3:ℝ)^q.primeFactors.card/(q.totient:ℝ)):=by ring
         _ ≤ (Q:ℝ)*5:=mlm hqQ h5 (by positivity) (by positivity)
         _ = 5*(Q:ℝ):=by ring
   _ = (((Icc 1 Q).filter (fun q=>Squarefree q∧q ∣ 0)).card:ℝ)*(5*(Q:ℝ)):=by rw [sum_const,nsmul_eq_mul]
   _ ≤ (Q:ℝ)*(5*(Q:ℝ)):=by
       have hcard : ((Icc 1 Q).filter (fun q=>Squarefree q∧q ∣ 0)).card≤ Q:=by
         refine (Finset.card_filter_le _ _).trans ?_
         simp
       exact mlmr (by exact_mod_cast hcard) (by positivity)
   _ = 5*(Q:ℝ)^2:=by ring
lemma sum_wQ_pow_eight_le (Q L:ℕ) (hQ : 2≤ Q) :
  ∑ n∈Icc 1 L,(wQ Q n)^8≤ (L:ℝ)*(exp 11*log Q)^((7:ℝ)^8):=by
 set S_Q:=(Icc 1 Q).filter Squarefree
 set P_Q:=(Icc 1 Q).filter zzB
 set F_Q:=Fintype.piFinset (fun _ : Fin 8=>S_Q)
 let g (q:ℕ):ℝ:= (q:ℝ)*(3:ℝ)^q.primeFactors.card/(q.totient:ℝ)
 have hg_nn : ∀ q,0≤ g q:=fun q=>by positivity
 have hexp_n : ∀ n∈Icc 1 L,
   (wQ Q n)^8=∑ f∈F_Q,if (Finset.univ : Finset (Fin 8)).lcm f ∣ n then ∏ i : Fin 8,g (f i) else 0:=by
  intro n _
  have hw : wQ Q n=∑ q∈S_Q,if q ∣ n then g q else 0:=by
   unfold wQ
   rw [← sum_filter]
   refine scong ?_ fun _ _=>rfl
   ext q;simp only [S_Q,mem_filter];tauto
  rw [hw]
  calc (∑ q∈S_Q,if q ∣ n then g q else 0)^8
      = ∏ _i : Fin 8,∑ q∈S_Q,if q ∣ n then g q else 0:=by rw [prod_const,Finset.card_univ,Fintype.card_fin]
    _ = ∑ f∈F_Q,∏ i : Fin 8,(if f i ∣ n then g (f i) else 0) :=
          Finset.prod_univ_sum (t:=fun _ : Fin 8=>S_Q) (f:=fun _ q=>if q ∣ n then g q else 0)
    _ = ∑ f∈F_Q,if (Finset.univ : Finset (Fin 8)).lcm f ∣ n then ∏ i : Fin 8,g (f i) else 0:=by
          refine scong rfl fun f _=>?_
          by_cases hall : ∀ i : Fin 8,f i ∣ n
          ·
            have hlcm : (Finset.univ : Finset (Fin 8)).lcm f ∣ n:=Finset.lcm_dvd fun i _=>hall i
            rw [if_pos hlcm]
            exact pcong rfl fun i _=>if_pos (hall i)
          ·
            have hnlcm : ¬ (Finset.univ : Finset (Fin 8)).lcm f ∣ n:=fun h =>
              hall fun i=>(Finset.dvd_lcm (mem_univ i)).trans h
            rw [if_neg hnlcm]
            push Not at hall
            obtain ⟨i,hi⟩:=hall
            exact prod_eq_zero (mem_univ i) (if_neg hi)
 have hlcm_eq : ∀ f∈F_Q,
   (Finset.univ : Finset (Fin 8)).lcm f=∏ p∈P_Q.filter (fun p=>∃ i : Fin 8,p ∣ f i),p:=by
  intro f hf
  have hfS : ∀ i,f i∈S_Q:=fun i=>(Fintype.mem_piFinset.mp hf) i
  refine Nat.dvd_antisymm ?_ ?_
  ·
   refine Finset.lcm_dvd fun i _=>?_
   have hiI:=mem_Icc.mp (mem_filter.mp (hfS i)).1
   have hi_sq:=(mem_filter.mp (hfS i)).2
   rw [← Nat.prod_primeFactors_of_squarefree hi_sq]
   refine prod_dvd_prod_of_subset _ _ id ?_
   intro p hp
   have hprime:=zzE hp
   have hpd:=Nat.dvd_of_mem_primeFactors hp
   exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hprime.pos,(Nat.le_of_dvd hiI.1 hpd).trans hiI.2⟩,hprime⟩,⟨i,hpd⟩⟩
  ·
   refine nat_prod_dvd_of_coprime _ id _ ?_ ?_
   ·
    intro p hp r hr hne
    exact (Nat.coprime_primes (mem_filter.mp (mem_filter.mp hp).1).2
     (mem_filter.mp (mem_filter.mp hr).1).2).mpr hne
   ·
    intro p hp
    obtain ⟨i,hpi⟩:=(mem_filter.mp hp).2
    exact hpi.trans (Finset.dvd_lcm (mem_univ i))
 have hsum_L : ∑ n∈Icc 1 L,(wQ Q n)^8 ≤
   (L:ℝ)*∑ f∈F_Q,(1/(((Finset.univ : Finset (Fin 8)).lcm f:ℕ):ℝ))*∏ i : Fin 8,g (f i):=by
  rw [scong rfl hexp_n,sum_comm,mul_sum]
  refine sls fun f hf=>?_
  set m:=(Finset.univ : Finset (Fin 8)).lcm f
  have hm_pos : 0< m:=by
   rw [show m=∏ p∈P_Q.filter (fun p=>∃ i : Fin 8,p ∣ f i),p from hlcm_eq f hf]
   exact prod_pos fun p hp=>(mem_filter.mp (mem_filter.mp hp).1).2.pos
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have hcard : ((Icc 1 L).filter (fun n=>m ∣ n)).card≤ L/m:=by
   have hsub : (Icc 1 L).filter (fun n=>m ∣ n)⊆(Icc 1 (L/m)).image (fun k=>m*k):=by
    intro n hn
    have hnI:=mem_Icc.mp (mem_filter.mp hn).1
    obtain ⟨k,rfl⟩:=(mem_filter.mp hn).2
    have hk1 : 1≤ k:=Nat.pos_of_ne_zero (fun h0=>by simp [h0] at hnI)
    have hk2 : k≤ L/m:=(Nat.mul_div_right k hm_pos) ▸ Nat.div_le_div_right hnI.2
    exact mem_image.mpr ⟨k,mem_Icc.mpr ⟨hk1,hk2⟩,rfl⟩
   exact (card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  have hcardR : (((Icc 1 L).filter (fun n=>m ∣ n)).card:ℝ)≤ (L:ℝ)/(m:ℝ):=by
   calc (((Icc 1 L).filter (fun n=>m ∣ n)).card:ℝ)≤ ((L/m:ℕ):ℝ):=by exact_mod_cast hcard
     _ ≤ (L:ℝ)/(m:ℝ):=by
         rw [le_div_iff₀ (by positivity)]
         exact_mod_cast Nat.div_mul_le_self L m
  calc (((Icc 1 L).filter (fun n=>m ∣ n)).card:ℝ)*∏ i : Fin 8,g (f i)
      ≤ ((L:ℝ)/(m:ℝ))*∏ i : Fin 8,g (f i) :=
        mlmr hcardR (pnnf fun _ _=>hg_nn _)
    _ = (L:ℝ)*(1/(m:ℝ)*∏ i : Fin 8,g (f i)):=by ring
 let localTerm (p:ℕ) (I : Finset (Fin 8)):ℝ:=
  if I=∅ then 1 else (1/(p:ℝ))*(3*(p:ℝ)/((p:ℝ) - 1))^I.card
 have hlt_nn : ∀ p∈P_Q,∀ I : Finset (Fin 8),0≤ localTerm p I:=fun p hp I=>by
  have hp1 : (1:ℝ)< p:=by exact_mod_cast (mem_filter.mp hp).2.one_lt
  unfold localTerm;split_ifs
  · norm_num
  ·
   have : (0:ℝ)< (p:ℝ) - 1:=by linarith
   positivity
 let Φ (f : Fin 8→ℕ) (p : P_Q) : Finset (Fin 8):=(Finset.univ : Finset (Fin 8)).filter (fun i=>p.1 ∣ f i)
 have hΦ_inj : Set.InjOn Φ (F_Q : Set (Fin 8→ℕ)):=by
  intro f₁ hf₁ f₂ hf₂ heq
  ext i
  have h1:=Fintype.mem_piFinset.mp hf₁ i
  have h2:=Fintype.mem_piFinset.mp hf₂ i
  have hsq1:=(mem_filter.mp h1).2
  have hsq2:=(mem_filter.mp h2).2
  have hpf_eq : (f₁ i).primeFactors=(f₂ i).primeFactors:=by
   ext p
   simp only [Nat.mem_primeFactors]
   constructor
   ·
    rintro ⟨hp,hpd,_⟩
    have hpI : p∈P_Q:=mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,
     (Nat.le_of_dvd (mem_Icc.mp (mem_filter.mp h1).1).1 hpd).trans (mem_Icc.mp (mem_filter.mp h1).1).2⟩,hp⟩
    have hmem : i∈Φ f₁ ⟨p,hpI⟩:=mem_filter.mpr ⟨mem_univ i,hpd⟩
    rw [congrFun heq ⟨p,hpI⟩] at hmem
    exact ⟨hp,(mem_filter.mp hmem).2,hsq2.ne_zero⟩
   ·
    rintro ⟨hp,hpd,_⟩
    have hpI : p∈P_Q:=mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,
     (Nat.le_of_dvd (mem_Icc.mp (mem_filter.mp h2).1).1 hpd).trans (mem_Icc.mp (mem_filter.mp h2).1).2⟩,hp⟩
    have hmem : i∈Φ f₂ ⟨p,hpI⟩:=mem_filter.mpr ⟨mem_univ i,hpd⟩
    rw [← congrFun heq ⟨p,hpI⟩] at hmem
    exact ⟨hp,(mem_filter.mp hmem).2,hsq1.ne_zero⟩
  rw [← Nat.prod_primeFactors_of_squarefree hsq1,← Nat.prod_primeFactors_of_squarefree hsq2,hpf_eq]
 have hΦ_val : ∀ f∈F_Q,
   (1/(((Finset.univ : Finset (Fin 8)).lcm f:ℕ):ℝ))*∏ i : Fin 8,g (f i) =
   ∏ p : P_Q,localTerm p.1 (Φ f p):=by
  intro f hf
  have hfS : ∀ i,f i∈S_Q:=fun i=>Fintype.mem_piFinset.mp hf i
  have h1 : ∏ p : P_Q,localTerm p.1 (Φ f p) =
    (∏ p : P_Q,if Φ f p=∅ then (1:ℝ) else 1/(p.1:ℝ)) *
    (∏ p : P_Q,(3*(p.1:ℝ)/((p.1:ℝ) - 1))^(Φ f p).card):=by
   rw [← prod_mul_distrib]
   refine pcong rfl fun p _=>?_
   unfold localTerm
   by_cases hemp : Φ f p=∅
   · simp [hemp]
   · rw [if_neg hemp,if_neg hemp]
  have hm_prod : ∏ p : P_Q,(if Φ f p=∅ then (1:ℝ) else 1/(p.1:ℝ)) =
    1/(((Finset.univ : Finset (Fin 8)).lcm f:ℕ):ℝ):=by
   rw [hlcm_eq f hf,Nat.cast_prod]
   have hfilt : 1/(∏ p∈P_Q.filter (fun p=>∃ i : Fin 8,p ∣ f i),(p:ℝ)) =
     ∏ p∈P_Q,if (∃ i : Fin 8,p ∣ f i) then (1/(p:ℝ)) else 1:=by
    rw [Finset.prod_ite,prod_const_one,mul_one,prod_div_distrib,prod_const_one]
   rw [hfilt,← Finset.prod_coe_sort P_Q (fun p=>if (∃ i : Fin 8,p ∣ f i) then (1/(p:ℝ)) else 1)]
   refine pcong rfl fun p _=>?_
   have hiff : Φ f p=∅↔¬ ∃ i : Fin 8,p.1 ∣ f i:=by simp [Φ,Finset.eq_empty_iff_forall_notMem]
   by_cases hex : ∃ i : Fin 8,p.1 ∣ f i
   · rw [if_pos hex,if_neg (mt hiff.mp (not_not.mpr hex))]
   · rw [if_neg hex,if_pos (hiff.mpr hex)]
  have hg_prod : ∏ p : P_Q,(3*(p.1:ℝ)/((p.1:ℝ) - 1))^(Φ f p).card =
    ∏ i : Fin 8,g (f i):=by
   have hpow : ∀ p : P_Q,(3*(p.1:ℝ)/((p.1:ℝ) - 1))^(Φ f p).card =
     ∏ i : Fin 8,if p.1 ∣ f i then 3*(p.1:ℝ)/((p.1:ℝ) - 1) else 1:=fun p=>by
    rw [Finset.prod_ite,prod_const_one,mul_one,prod_const]
   rw [pcong rfl fun p _=>hpow p,Finset.prod_comm]
   refine pcong rfl fun i _=>?_
   have hiI:=mem_Icc.mp (mem_filter.mp (hfS i)).1
   have hi_sq:=(mem_filter.mp (hfS i)).2
   rw [Finset.prod_coe_sort P_Q (fun p=>if p ∣ f i then 3*(p:ℝ)/((p:ℝ) - 1) else 1),
     Finset.prod_ite,prod_const_one,mul_one]
   have hpf_eq : P_Q.filter (fun p=>p ∣ f i)=(f i).primeFactors:=by
    ext p;simp only [P_Q,mem_filter,mem_Icc,Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨_,hp⟩,hpd⟩;exact ⟨hp,hpd,hi_sq.ne_zero⟩
    · rintro ⟨hp,hpd,_⟩;exact ⟨⟨⟨hp.pos,(Nat.le_of_dvd hiI.1 hpd).trans hiI.2⟩,hp⟩,hpd⟩
   rw [hpf_eq]
   simp only [g]
   have hfi : (f i:ℝ)=∏ p∈(f i).primeFactors,(p:ℝ):=by rw [← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hi_sq]
   rw [squarefree_totient_eq_prod hi_sq,hfi,prod_div_distrib,prod_mul_distrib,prod_const]
   ring
  rw [h1,hm_prod,hg_prod]
 have heuler : ∑ f∈F_Q,(1/(((Finset.univ : Finset (Fin 8)).lcm f:ℕ):ℝ))*∏ i : Fin 8,g (f i) ≤
   ∏ p∈P_Q,∑ I : Finset (Fin 8),localTerm p I:=by
  rw [scong rfl hΦ_val]
  have himg : ∑ f∈F_Q,∏ p : P_Q,localTerm p.1 (Φ f p) =
    ∑ ψ∈F_Q.image Φ,∏ p : P_Q,localTerm p.1 (ψ p) :=
   (sum_image (f:=fun ψ : P_Q→Finset (Fin 8)=>∏ p : P_Q,localTerm p.1 (ψ p))
    (fun a ha b hb h=>hΦ_inj ha hb h)).symm
  rw [himg]
  have hsub : ∑ ψ∈F_Q.image Φ,∏ p : P_Q,localTerm p.1 (ψ p) ≤
    ∑ ψ : P_Q→Finset (Fin 8),∏ p : P_Q,localTerm p.1 (ψ p) :=
   slss (subset_univ _) fun ψ _ _ =>
    pnnf fun p _=>hlt_nn p.1 p.2 (ψ p)
  refine hsub.trans ?_
  rw [← Fintype.prod_sum,Finset.prod_coe_sort P_Q (fun p=>∑ I : Finset (Fin 8),localTerm p I)]
 set E8:ℝ:= (7:ℝ)^8
 have hE8_nn : 0≤ E8:=by positivity
 have hlocal : ∀ p∈P_Q,∑ I : Finset (Fin 8),localTerm p I≤ ((1 - (1:ℝ)/p)⁻¹)^E8:=by
  intro p hp
  have hprime:=(mem_filter.mp hp).2
  have hp2 : (2:ℝ)≤ p:=by exact_mod_cast hprime.two_le
  have hfrac : 3*(p:ℝ)/((p:ℝ) - 1)≤ 6:=by rw [div_le_iff₀ (by linarith)];linarith
  have hsum6 : ∑ I : Finset (Fin 8),(6:ℝ)^I.card=E8:=by
   have h1 : ∑ I∈(Finset.univ : Finset (Fin 8)).powerset,(6:ℝ)^I.card=(1+6:ℝ)^8:=by
    have:=Finset.prod_one_add (s:=(Finset.univ : Finset (Fin 8))) (f:=fun _=>(6:ℝ))
    rw [prod_const,Finset.card_univ,Fintype.card_fin] at this
    rw [this]
    refine scong rfl fun I _=>by rw [prod_const]
   rw [Finset.powerset_univ] at h1
   rw [h1];simp only [E8];norm_num
  have hsplit : ∑ I : Finset (Fin 8),localTerm p I≤ 1+E8/(p:ℝ):=by
   rw [← add_sum_erase _ _ (mem_univ (∅ : Finset (Fin 8)))]
   have h0 : localTerm p ∅=1:=by simp [localTerm]
   rw [h0]
   refine ala le_rfl ?_
   calc ∑ I∈Finset.univ.erase (∅ : Finset (Fin 8)),localTerm p I
       ≤ ∑ I∈Finset.univ.erase (∅ : Finset (Fin 8)),(1/(p:ℝ))*(6:ℝ)^I.card:=by
         refine sls fun I hI=>?_
         have hne : I≠∅:=(mem_erase.mp hI).1
         simp only [localTerm,if_neg hne]
         refine mlml ?_ (by positivity)
         exact plpl (dnn (by positivity) (by linarith)) hfrac I.card
     _ ≤ ∑ I : Finset (Fin 8),(1/(p:ℝ))*(6:ℝ)^I.card :=
         slss (erase_subset _ _) fun _ _ _=>by positivity
     _ = (1/(p:ℝ))*∑ I : Finset (Fin 8),(6:ℝ)^I.card:=(mul_sum _ _ _).symm
     _ = E8/(p:ℝ):=by rw [hsum6];ring
  have h1sub_pos : 0< 1 - (1:ℝ)/p:=by
   have : 1/(p:ℝ)≤ 1/2:=odle (by norm_num) hp2
   linarith
  have hlog_ge : 1/(p:ℝ)≤ log ((1 - (1:ℝ)/p)⁻¹):=by
   rw [Real.log_inv]
   have hle:=Real.log_le_sub_one_of_pos h1sub_pos
   linarith
  calc ∑ I : Finset (Fin 8),localTerm p I
      ≤ 1+E8/(p:ℝ):=hsplit
    _ ≤ exp (E8/(p:ℝ)):=by linarith [Real.add_one_le_exp (E8/(p:ℝ))]
    _ ≤ exp (E8*log ((1 - (1:ℝ)/p)⁻¹)):=by
        refine Real.exp_le_exp.mpr ?_
        have:=mlml hlog_ge hE8_nn
        linarith [show E8/(p:ℝ)=E8*(1/(p:ℝ)) by ring]
    _ = ((1 - (1:ℝ)/p)⁻¹)^E8:=by rw [Real.rpow_def_of_pos (inv_pos.mpr h1sub_pos),mul_comm]
 have hprod_le : ∏ p∈P_Q,∑ I : Finset (Fin 8),localTerm p I≤ (exp 11*log Q)^E8:=by
  have hfac_nn : ∀ p∈P_Q,0≤ (1 - (1:ℝ)/p)⁻¹:=fun p hp=>by
   have hp2 : (2:ℝ)≤ p:=by exact_mod_cast (mem_filter.mp hp).2.two_le
   have : 1/(p:ℝ)≤ 1/2:=odle (by norm_num) hp2
   exact inv_nonneg.mpr (by linarith)
  calc ∏ p∈P_Q,∑ I : Finset (Fin 8),localTerm p I
      ≤ ∏ p∈P_Q,((1 - (1:ℝ)/p)⁻¹)^E8 :=
        prod_le_prod (fun p hp=>snn fun I _=>hlt_nn p hp I) hlocal
    _ = (∏ p∈P_Q,(1 - (1:ℝ)/p)⁻¹)^E8:=Real.finsetProd_rpow P_Q _ hfac_nn E8
    _ ≤ (exp 11*log Q)^E8 :=
        rple (pnnf hfac_nn) (mert_le Q hQ) hE8_nn
 exact hsum_L.trans (mlml (heuler.trans hprod_le) (ncnn L))
noncomputable def bourgainPsi (Q₁ M:ℕ) (α:ℝ):ℝ:=
 ∑ q∈(Icc 1 Q₁).filter Squarefree,
  ((3:ℝ)^q.primeFactors.card/(q.totient:ℝ)) *
   ∑ a∈range q,fK M (α - (a:ℝ)/q)/(M:ℝ)
lemma bourgainPsi_nonneg (Q₁ M:ℕ) (α:ℝ) : 0≤ bourgainPsi Q₁ M α :=
 snn fun _ _ =>
  mnn (by positivity) (snn fun _ _=>dnn (fejerK_nonneg _ _) (by positivity))
lemma bg_psi_eq {ι : Type*} (S : Finset ι) (θ : ι→ℝ) (Q₁ M:ℕ) (hM : 1≤ M) :
  ∑ r∈S,∑ s∈S,bourgainPsi Q₁ M (θ r - θ s) =
   (1/(M:ℝ))*∑ n∈Finset.Ioo (-(M:ℤ)) (M:ℤ),
    (1 - |(n:ℝ)| / (M:ℝ))*wQ Q₁ n.natAbs*‖∑ r∈S,eC ((n:ℝ)*θ r)‖^2:=by
 have hMpos : 0< M:=hM
 suffices hC : ((∑ r∈S,∑ s∈S,bourgainPsi Q₁ M (θ r - θ s):ℝ):ℂ) =
   (((1/(M:ℝ))*∑ n∈Finset.Ioo (-(M:ℤ)) (M:ℤ),
    (1 - |(n:ℝ)| / (M:ℝ))*wQ Q₁ n.natAbs*‖∑ r∈S,eC ((n:ℝ)*θ r)‖^2:ℝ):ℂ) by
  exact Complex.ofReal_injective hC
 have hfejer : ∀ q : ℕ,1≤ q→∀ r s,
   ((∑ a∈range q,fK M (θ r - θ s - (a:ℝ)/q)/(M:ℝ):ℝ):ℂ) =
   (1/(M:ℂ))*∑ n∈Finset.Ioo (-(M:ℤ)) (M:ℤ),
    ((1 - |(n:ℝ)| / (M:ℝ):ℝ):ℂ)*(if q ∣ n.natAbs then (q:ℂ) else 0) *
    (eC ((n:ℝ)*θ r)*starRingEnd ℂ (eC ((n:ℝ)*θ s))):=by
  intro q hq r s
  rw [ofReal_sum]
  have hterm : ∀ a∈range q,
    ((fK M (θ r - θ s - (a:ℝ)/q)/(M:ℝ):ℝ):ℂ) =
    (1/(M:ℂ))*∑ n∈Finset.Ioo (-(M:ℤ)) (M:ℤ),
     ((1 - |(n:ℝ)| / (M:ℝ):ℝ):ℂ) *
     (eC ((n:ℝ)*θ r)*starRingEnd ℂ (eC ((n:ℝ)*θ s))) *
     eC (((-n:ℤ):ℝ)*(a:ℝ)/(q:ℝ)):=by
   intro a _
   rw [ofReal_div,fejerK_eq_sum M hMpos,ofReal_natCast,div_eq_mul_inv,mul_comm,
     ← one_div]
   congr 1
   refine scong rfl fun n _=>?_
   rw [mul_assoc]
   congr 1
   rw [eCj,← eCa,← eCa]
   congr 1;push_cast;ring
  rw [scong rfl hterm,← mul_sum,sum_comm]
  congr 1
  refine scong rfl fun n _=>?_
  rw [← mul_sum]
  have hsum_a : ∑ a∈range q,eC (((-n:ℤ):ℝ)*(a:ℝ)/(q:ℝ)) =
    if q ∣ n.natAbs then (q:ℂ) else 0:=by
   have hs:=sum_eChar_div_nat q hq (-n)
   have heq_sum : ∑ a∈range q,eC (((-n:ℤ):ℝ)*(a:ℝ)/(q:ℝ)) =
     ∑ a∈range q,eC ((a:ℝ)*((-n:ℤ):ℝ)/(q:ℝ)) :=
    scong rfl fun a _=>by congr 1;ring
   rw [heq_sum,hs]
   have hiff : (q:ℤ) ∣ -n↔q ∣ n.natAbs:=by rw [dvd_neg,Int.ofNat_dvd_left]
   by_cases h : q ∣ n.natAbs
   · rw [if_pos (hiff.mpr h),if_pos h]
   · rw [if_neg (mt hiff.mp h),if_neg h]
  rw [hsum_a];ring
 have hpsi_eq : ∀ r s,((bourgainPsi Q₁ M (θ r - θ s):ℝ):ℂ) =
   (1/(M:ℂ))*∑ n∈Finset.Ioo (-(M:ℤ)) (M:ℤ),
    ((1 - |(n:ℝ)| / (M:ℝ):ℝ):ℂ)*(wQ Q₁ n.natAbs:ℂ) *
    (eC ((n:ℝ)*θ r)*starRingEnd ℂ (eC ((n:ℝ)*θ s))):=by
  intro r s
  unfold bourgainPsi
  rw [ofReal_sum]
  have hre : ∀ q∈(Icc 1 Q₁).filter Squarefree,
    ((((3:ℝ)^q.primeFactors.card/(q.totient:ℝ)) *
     ∑ a∈range q,fK M (θ r - θ s - (a:ℝ)/q)/(M:ℝ):ℝ):ℂ) =
    (1/(M:ℂ))*∑ n∈Finset.Ioo (-(M:ℤ)) (M:ℤ),
     ((1 - |(n:ℝ)| / (M:ℝ):ℝ):ℂ) *
     (if q ∣ n.natAbs then (((q:ℝ)*(3:ℝ)^q.primeFactors.card/(q.totient:ℝ):ℝ):ℂ) else 0) *
     (eC ((n:ℝ)*θ r)*starRingEnd ℂ (eC ((n:ℝ)*θ s))):=by
   intro q hq
   have hq1 : 1≤ q:=(mem_Icc.mp (mem_filter.mp hq).1).1
   rw [ofReal_mul,hfejer q hq1 r s,← mul_assoc,mul_comm _ (1/(M:ℂ)),mul_assoc,mul_sum]
   congr 1
   refine scong rfl fun n _=>?_
   split_ifs <;> push_cast <;> ring
  rw [scong rfl hre,← mul_sum,sum_comm]
  congr 1
  refine scong rfl fun n _=>?_
  have hwC : (wQ Q₁ n.natAbs:ℂ) =
    ∑ q∈(Icc 1 Q₁).filter Squarefree,
     if q ∣ n.natAbs then (((q:ℝ)*(3:ℝ)^q.primeFactors.card/(q.totient:ℝ):ℝ):ℂ) else 0:=by
   unfold wQ
   rw [ofReal_sum,← sum_filter]
   refine scong ?_ fun _ _=>rfl
   ext q;simp only [mem_filter];tauto
  rw [hwC,mul_sum,sum_mul]
 rw [ofReal_sum]
 simp_rw [ofReal_sum,hpsi_eq]
 simp_rw [← mul_sum]
 rw [ofReal_mul,ofReal_div,ofReal_one,ofReal_natCast,ofReal_sum]
 congr 1
 calc ∑ r∈S,∑ s∈S,∑ n∈Finset.Ioo (-(M:ℤ)) (M:ℤ),
       ((1 - |(n:ℝ)| / (M:ℝ):ℝ):ℂ)*(wQ Q₁ n.natAbs:ℂ) *
       (eC ((n:ℝ)*θ r)*starRingEnd ℂ (eC ((n:ℝ)*θ s)))
     = ∑ r∈S,∑ n∈Finset.Ioo (-(M:ℤ)) (M:ℤ),∑ s∈S,
       ((1 - |(n:ℝ)| / (M:ℝ):ℝ):ℂ)*(wQ Q₁ n.natAbs:ℂ) *
       (eC ((n:ℝ)*θ r)*starRingEnd ℂ (eC ((n:ℝ)*θ s))) :=
       scong rfl fun _ _=>sum_comm
   _ = ∑ n∈Finset.Ioo (-(M:ℤ)) (M:ℤ),∑ r∈S,∑ s∈S,
       ((1 - |(n:ℝ)| / (M:ℝ):ℝ):ℂ)*(wQ Q₁ n.natAbs:ℂ) *
       (eC ((n:ℝ)*θ r)*starRingEnd ℂ (eC ((n:ℝ)*θ s))):=sum_comm
   _ = ∑ n∈Finset.Ioo (-(M:ℤ)) (M:ℤ),
       (((1 - |(n:ℝ)| / (M:ℝ))*wQ Q₁ n.natAbs*‖∑ r∈S,eC ((n:ℝ)*θ r)‖^2:ℝ):ℂ):=by
       refine scong rfl fun n _=>?_
       simp_rw [← mul_sum]
       rw [ofReal_mul,ofReal_mul,sq_norm_eq_mul_conj,map_sum,sum_mul]
lemma bg_psi_le {ι : Type*} (S : Finset ι) (θ : ι→ℝ) (N M Q₁:ℕ)
  (hM : 1≤ M) (hMN : M≤ N) (hQ₁ : 2≤ Q₁)
  (hsep : ∀ r∈S,∀ s∈S,r≠s→1/(N:ℝ)≤ dI (θ r - θ s)) :
  ∑ r∈S,∑ s∈S,bourgainPsi Q₁ M (θ r - θ s) ≤
   (wQ Q₁ 0/(M:ℝ))*(S.card:ℝ)^2 +
   2*(12*(N:ℝ)/(M:ℝ))^((7:ℝ)/8)*(S.card:ℝ)^((9:ℝ)/8) *
    (exp 11*log Q₁)^((7^8:ℝ)/8):=by
 rw [bg_psi_eq S θ Q₁ M hM]
 set G : ℤ→ℂ:=fun n=>∑ r∈S,eC ((n:ℝ)*θ r)
 have hG0 : ‖G 0‖^2=(S.card:ℝ)^2:=by simp [G,eC0]
 have hGneg : ∀ k : ℕ,‖G (-(k:ℤ))‖^2=‖G (k:ℤ)‖^2:=fun k=>by
  have hconj : G (-(k:ℤ))=starRingEnd ℂ (G (k:ℤ)):=by
   simp only [G,map_sum]
   refine scong rfl fun r _=>?_
   rw [eCj];congr 1;push_cast;ring
  rw [hconj,RCLike.norm_conj]
 have hsplit : ∑ n∈Finset.Ioo (-(M:ℤ)) (M:ℤ),
   (1 - |(n:ℝ)| / (M:ℝ))*wQ Q₁ n.natAbs*‖G n‖^2 =
   wQ Q₁ 0*(S.card:ℝ)^2 +
   2*∑ k∈Icc 1 (M - 1),(1 - (k:ℝ)/(M:ℝ))*wQ Q₁ k*‖G (k:ℤ)‖^2:=by
  have h0mem : (0:ℤ)∈Finset.Ioo (-(M:ℤ)) (M:ℤ):=mem_Ioo.mpr ⟨by omega,by omega⟩
  rw [← add_sum_erase _ _ h0mem]
  have ht0 : (1 - |((0:ℤ):ℝ)| / (M:ℝ))*wQ Q₁ (0:ℤ).natAbs*‖G 0‖^2 =
    wQ Q₁ 0*(S.card:ℝ)^2:=by
   simp [hG0]
  rw [ht0]
  congr 1
  let posS : Finset ℤ:=(Icc 1 (M - 1)).image (fun k : ℕ=>(k:ℤ))
  let negS : Finset ℤ:=(Icc 1 (M - 1)).image (fun k : ℕ=>-(k:ℤ))
  have hdisj : Disjoint posS negS:=by
   rw [Finset.disjoint_left]
   intro x hx1 hx2
   obtain ⟨k1,hk1,rfl⟩:=mem_image.mp hx1
   obtain ⟨k2,hk2,h2⟩:=mem_image.mp hx2
   have:=(mem_Icc.mp hk1).1;have:=(mem_Icc.mp hk2).1;omega
  have hunion : (Finset.Ioo (-(M:ℤ)) (M:ℤ)).erase 0=posS ∪ negS:=by
   ext x
   simp only [mem_erase,mem_Ioo,mem_union,posS,negS,mem_image,mem_Icc]
   constructor
   ·
    rintro ⟨hx0,hlo,hhi⟩
    by_cases hpos : 0< x
    · left;exact ⟨x.toNat,⟨by omega,by omega⟩,by omega⟩
    · right;exact ⟨(-x).toNat,⟨by omega,by omega⟩,by omega⟩
   · rintro (⟨k,⟨hk1,hk2⟩,rfl⟩ | ⟨k,⟨hk1,hk2⟩,rfl⟩) <;> omega
  rw [hunion,Finset.sum_union hdisj]
  have hpos_eq : ∑ n∈posS,(1 - |(n:ℝ)| / (M:ℝ))*wQ Q₁ n.natAbs*‖G n‖^2 =
    ∑ k∈Icc 1 (M - 1),(1 - (k:ℝ)/(M:ℝ))*wQ Q₁ k*‖G (k:ℤ)‖^2:=by
   rw [sum_image (fun a _ b _ h=>by omega)]
   refine scong rfl fun k _=>by simp
  have hneg_eq : ∑ n∈negS,(1 - |(n:ℝ)| / (M:ℝ))*wQ Q₁ n.natAbs*‖G n‖^2 =
    ∑ k∈Icc 1 (M - 1),(1 - (k:ℝ)/(M:ℝ))*wQ Q₁ k*‖G (k:ℤ)‖^2:=by
   rw [sum_image (fun a _ b _ h=>by omega)]
   refine scong rfl fun k _=>by simp [hGneg k]
  rw [hpos_eq,hneg_eq];ring
 rw [hsplit,mul_add]
 have hzero_eq : (1/(M:ℝ))*(wQ Q₁ 0*(S.card:ℝ)^2)=(wQ Q₁ 0/(M:ℝ))*(S.card:ℝ)^2:=by ring
 rw [hzero_eq]
 refine ala le_rfl ?_
 set U:=∑ k∈Icc 1 (M - 1),wQ Q₁ k*‖G (k:ℤ)‖^2
 set A:=∑ k∈Icc 1 (M - 1),‖G (k:ℤ)‖^2
 set B:=∑ k∈Icc 1 (M - 1),(wQ Q₁ k)^8
 have hdrop : ∑ k∈Icc 1 (M - 1),(1 - (k:ℝ)/(M:ℝ))*wQ Q₁ k*‖G (k:ℤ)‖^2≤ U:=by
  refine sls fun k _=>?_
  have hk_nn : 0≤ (k:ℝ)/(M:ℝ):=by positivity
  have hw : 0≤ wQ Q₁ k*‖G (k:ℤ)‖^2:=mnn (wQ_nonneg Q₁ k) (sq_nonneg _)
  nlinarith
 have hU_nn : 0≤ U:=snn fun k _=>mnn (wQ_nonneg Q₁ k) (sq_nonneg _)
 have hA_nn : 0≤ A:=snn fun _ _=>sq_nonneg _
 have hB_nn : 0≤ B:=snn fun _ _=>pnn (wQ_nonneg Q₁ _) 8
 have hU8 : U^8≤ A^7*(S.card:ℝ)^2*B:=by
  set U2:=∑ k∈Icc 1 (M - 1),(wQ Q₁ k)^2*‖G (k:ℤ)‖^2
  set U4:=∑ k∈Icc 1 (M - 1),(wQ Q₁ k)^4*‖G (k:ℤ)‖^2
  set U8:=∑ k∈Icc 1 (M - 1),(wQ Q₁ k)^8*‖G (k:ℤ)‖^2
  have hcs1 : U^2≤ A*U2:=by
   have:=Finset.sum_mul_sq_le_sq_mul_sq (Icc 1 (M - 1))
    (fun k=>‖G (k:ℤ)‖) (fun k=>wQ Q₁ k*‖G (k:ℤ)‖)
   have hlhs : ∑ k∈Icc 1 (M - 1),‖G (k:ℤ)‖*(wQ Q₁ k*‖G (k:ℤ)‖)=U :=
    scong rfl fun _ _=>by ring
   have hrhs : ∑ k∈Icc 1 (M - 1),(wQ Q₁ k*‖G (k:ℤ)‖)^2=U2 :=
    scong rfl fun _ _=>by ring
   rw [hlhs,hrhs] at this;exact this
  have hcs2 : U2^2≤ A*U4:=by
   have:=Finset.sum_mul_sq_le_sq_mul_sq (Icc 1 (M - 1))
    (fun k=>‖G (k:ℤ)‖) (fun k=>(wQ Q₁ k)^2*‖G (k:ℤ)‖)
   have hlhs : ∑ k∈Icc 1 (M - 1),‖G (k:ℤ)‖*((wQ Q₁ k)^2*‖G (k:ℤ)‖)=U2 :=
    scong rfl fun _ _=>by ring
   have hrhs : ∑ k∈Icc 1 (M - 1),((wQ Q₁ k)^2*‖G (k:ℤ)‖)^2=U4 :=
    scong rfl fun _ _=>by ring
   rw [hlhs,hrhs] at this;exact this
  have hcs3 : U4^2≤ A*U8:=by
   have:=Finset.sum_mul_sq_le_sq_mul_sq (Icc 1 (M - 1))
    (fun k=>‖G (k:ℤ)‖) (fun k=>(wQ Q₁ k)^4*‖G (k:ℤ)‖)
   have hlhs : ∑ k∈Icc 1 (M - 1),‖G (k:ℤ)‖*((wQ Q₁ k)^4*‖G (k:ℤ)‖)=U4 :=
    scong rfl fun _ _=>by ring
   have hrhs : ∑ k∈Icc 1 (M - 1),((wQ Q₁ k)^4*‖G (k:ℤ)‖)^2=U8 :=
    scong rfl fun _ _=>by ring
   rw [hlhs,hrhs] at this;exact this
  have hU8_le : U8≤ (S.card:ℝ)^2*B:=by
   rw [mul_sum]
   refine sls fun k _=>?_
   have hG_le : ‖G (k:ℤ)‖≤ S.card:=by
    calc ‖∑ r∈S,eC (((k:ℤ):ℝ)*θ r)‖
        ≤ ∑ r∈S,‖eC (((k:ℤ):ℝ)*θ r)‖:=norm_sum_le _ _
      _ = S.card:=by simp [neC]
   have hGsq : ‖G (k:ℤ)‖^2≤ (S.card:ℝ)^2 :=
    sq_le_sq' (by linarith [nrmnn (G (k:ℤ))]) hG_le
   nlinarith [pnn (wQ_nonneg Q₁ k) 8]
  calc U^8=(U^2)^4:=by ring
    _ ≤ (A*U2)^4:=plpl (sq_nonneg U) hcs1 4
    _ = A^4*(U2^2)^2:=by ring
    _ ≤ A^4*(A*U4)^2:=mlml (plpl (sq_nonneg U2) hcs2 2) (pnn hA_nn 4)
    _ = A^6*U4^2:=by ring
    _ ≤ A^6*(A*U8):=mlml hcs3 (pnn hA_nn 6)
    _ = A^7*U8:=by ring
    _ ≤ A^7*((S.card:ℝ)^2*B):=mlml hU8_le (pnn hA_nn 7)
    _ = A^7*(S.card:ℝ)^2*B:=by ring
 have hA_le : A≤ 12*(N:ℝ)*(S.card:ℝ):=by
  have hls:=large_sieve_dual_Ioo S θ (fun _=>(1:ℂ)) N M (by omega) hMN hsep
  simp only [one_mul,norm_one,one_pow,sum_const,nsmul_eq_mul,mul_one] at hls
  have hsub : (Icc 1 (M - 1)).image (fun k : ℕ=>(k:ℤ))⊆Finset.Ioo (-(M:ℤ)) (M:ℤ):=by
   intro x hx;obtain ⟨k,hk,rfl⟩:=mem_image.mp hx
   have:=mem_Icc.mp hk;exact mem_Ioo.mpr ⟨by omega,by omega⟩
  have hA_eq : A=∑ n∈(Icc 1 (M - 1)).image (fun k : ℕ=>(k:ℤ)),‖G n‖^2:=by rw [sum_image (fun a _ b _ h=>by omega)]
  rw [hA_eq]
  exact (slss hsub fun _ _ _=>sq_nonneg _).trans hls
 have hB_le : B≤ (M:ℝ)*(exp 11*log Q₁)^((7:ℝ)^8):=by
  refine (sum_wQ_pow_eight_le Q₁ (M - 1) hQ₁).trans ?_
  have hlog_nn : 0≤ log Q₁:=log_nonneg (by exact_mod_cast (by omega : 1≤ Q₁))
  refine mlmr ?_ (rpnn (mnn (exp_pos 11).le hlog_nn) _)
  exact_mod_cast Nat.sub_le M 1
 have hlog_nn : 0≤ log Q₁:=log_nonneg (by exact_mod_cast (by omega : 1≤ Q₁))
 have hE_nn : 0≤ exp 11*log Q₁:=mnn (exp_pos 11).le hlog_nn
 have hpow8 : ((1/(M:ℝ))*U)^8 ≤
   ((12*(N:ℝ)/(M:ℝ))^((7:ℝ)/8)*(S.card:ℝ)^((9:ℝ)/8) *
    (exp 11*log Q₁)^((7^8:ℝ)/8))^8:=by
  have hR_eq : ((12*(N:ℝ)/(M:ℝ))^((7:ℝ)/8)*(S.card:ℝ)^((9:ℝ)/8) *
    (exp 11*log Q₁)^((7^8:ℝ)/8))^8 =
    (12*(N:ℝ)/(M:ℝ))^7*(S.card:ℝ)^9*(exp 11*log Q₁)^((7:ℝ)^8):=by
   rw [mul_pow,mul_pow]
   have ha : ((12*(N:ℝ)/(M:ℝ))^((7:ℝ)/8))^(8:ℕ)=(12*(N:ℝ)/(M:ℝ))^7:=by
    rw [← rpow_natCast,← rpow_mul (by positivity)]
    norm_num
   have hb : ((S.card:ℝ)^((9:ℝ)/8))^(8:ℕ)=(S.card:ℝ)^9:=by
    rw [← rpow_natCast,← rpow_mul (by positivity)]
    norm_num
   have hc : ((exp 11*log Q₁)^((7^8:ℝ)/8))^(8:ℕ) =
     (exp 11*log Q₁)^((7:ℝ)^8):=by
    rw [← rpow_natCast,← rpow_mul hE_nn]
    congr 1;push_cast;ring
   rw [ha,hb,hc]
  rw [hR_eq]
  have hMne : (M:ℝ)≠0:=by positivity
  calc ((1/(M:ℝ))*U)^8=(1/(M:ℝ)^8)*U^8:=by ring
    _ ≤ (1/(M:ℝ)^8)*(A^7*(S.card:ℝ)^2*B) :=
        mlml hU8 (by positivity)
    _ ≤ (1/(M:ℝ)^8)*((12*(N:ℝ)*(S.card:ℝ))^7*(S.card:ℝ)^2 *
          ((M:ℝ)*(exp 11*log Q₁)^((7:ℝ)^8))):=by
        refine mlml ?_ (by positivity)
        exact mlm (mlmr (plpl hA_nn hA_le 7) (sq_nonneg _))
          hB_le hB_nn (by positivity)
    _ = (12*(N:ℝ)/(M:ℝ))^7*(S.card:ℝ)^9*(exp 11*log Q₁)^((7:ℝ)^8):=by field_simp
 have h1M_U : (1/(M:ℝ))*U ≤
   (12*(N:ℝ)/(M:ℝ))^((7:ℝ)/8)*(S.card:ℝ)^((9:ℝ)/8) *
    (exp 11*log Q₁)^((7^8:ℝ)/8):=by
  by_contra hlt;push Not at hlt
  have hgt:=pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 8≠0)
  linarith
 calc (1/(M:ℝ))*(2*∑ k∈Icc 1 (M - 1),(1 - (k:ℝ)/(M:ℝ))*wQ Q₁ k*‖G (k:ℤ)‖^2)
     = 2*((1/(M:ℝ))*∑ k∈Icc 1 (M - 1),(1 - (k:ℝ)/(M:ℝ))*wQ Q₁ k*‖G (k:ℤ)‖^2):=by ring
   _ ≤ 2*((1/(M:ℝ))*U):=by gcongr
   _ ≤ 2*((12*(N:ℝ)/(M:ℝ))^((7:ℝ)/8)*(S.card:ℝ)^((9:ℝ)/8) *
         (exp 11*log Q₁)^((7^8:ℝ)/8)):=by gcongr
   _ = _:=by ring
noncomputable def sieveD (N:ℕ):ℕ:= Nat.floor ((N:ℝ)^((1:ℝ)/40))
noncomputable def bN0:ℕ:=
 max (2^80)
  (max (Nat.ceil ((2940*exp 11)^(60:ℕ)))
   (max (Nat.ceil (((32:ℝ)*(200:ℝ)^(20:ℕ))^(15:ℕ)))
    (Nat.ceil (((100000:ℝ)*(5760256:ℝ)^(2:ℕ)*(200:ℝ)^(100:ℕ))^(2:ℕ)))))
lemma bN0_ge : 2^80≤ bN0:=le_max_left _ _
lemma sD_bd (N:ℕ) (hN : 2^80≤ N) :
  2≤ sieveD N ∧
  (sieveD N:ℝ)≤ (N:ℝ)^((1:ℝ)/40) ∧
  (N:ℝ)^((1:ℝ)/40)≤ 2*(sieveD N:ℝ) ∧
  (1/80:ℝ)*log N≤ sG (sieveD N) ∧
  sG (sieveD N)≤ exp 11*log N:=by
 have hNpos : (0:ℝ)< N:=by positivity
 have hNge : ((2:ℝ)^80)≤ (N:ℝ):=by exact_mod_cast hN
 have h4le : (4:ℝ)≤ (N:ℝ)^((1:ℝ)/40):=by
  have h2 : ((2:ℝ)^80)^((1:ℝ)/40)=4:=by
   rw [← rpow_natCast,← rpow_mul (by norm_num)]
   norm_num
  rw [← h2]
  exact rple (by positivity) hNge (by norm_num)
 have hD4 : 4≤ sieveD N:=Nat.le_floor h4le
 have hD2 : 2≤ sieveD N:=by omega
 have hD_le : (sieveD N:ℝ)≤ (N:ℝ)^((1:ℝ)/40):=Nat.floor_le (by positivity)
 have hD_ge : (N:ℝ)^((1:ℝ)/40)≤ 2*(sieveD N:ℝ):=by
  have hlt:=Nat.lt_floor_add_one ((N:ℝ)^((1:ℝ)/40))
  change (N:ℝ)^((1:ℝ)/40)< (sieveD N:ℝ)+1 at hlt
  have h1 : (1:ℝ)≤ (sieveD N:ℝ):=by exact_mod_cast (by omega : 1≤ sieveD N)
  linarith
 have hlog_ge : (1/80:ℝ)*log N≤ sG (sieveD N):=by
  have h1:=selbergG_ge_log (sieveD N) (by omega)
  have hlog2 : log 2≤ (1/80:ℝ)*log N:=by
   have h80 : (80:ℝ)*log 2≤ log N:=by
    calc (80:ℝ)*log 2=((80:ℕ):ℝ)*log 2:=by norm_num
      _ = log ((2:ℝ)^(80:ℕ)):=(log_pow 2 80).symm
      _ ≤ log N:=log_le_log (by positivity) hNge
   linarith
  have hlogD : log ((N:ℝ)^((1:ℝ)/40))≤ log (2*(sieveD N:ℝ)) :=
   log_le_log (by positivity) hD_ge
  rw [Real.log_rpow hNpos,Real.log_mul (by norm_num) (by positivity)] at hlogD
  linarith
 have hlog_le : sG (sieveD N)≤ exp 11*log N:=by
  refine (selbergG_le_mertens (sieveD N) hD2).trans ?_
  refine mlml ?_ (exp_pos 11).le
  refine log_le_log (by positivity) ?_
  calc (sieveD N:ℝ)≤ (N:ℝ)^((1:ℝ)/40):=hD_le
    _ ≤ (N:ℝ)^(1:ℝ):=rplex (by exact_mod_cast (by omega : 1≤ N)) (by norm_num)
    _ = (N:ℝ):=rpow_one _
 exact ⟨hD2,hD_le,hD_ge,hlog_ge,hlog_le⟩
lemma div_max_one_div_pow_two_le (N j:ℕ) (_hN : 1≤ N) :
  (N:ℝ)/((max 1 (N/2^j):ℕ):ℝ)≤ 2*(2:ℝ)^j:=by
 by_cases h0 : N/2^j=0
 ·
  have hlt : N< 2^j:=(Nat.div_eq_zero_iff_lt (by positivity)).mp h0
  have hmax : max 1 (N/2^j)=1:=by simp [h0]
  rw [hmax,Nat.cast_one,div_one]
  have hR : (N:ℝ)< (2:ℝ)^j:=by exact_mod_cast hlt
  linarith [show (0:ℝ)≤ (2:ℝ)^j by positivity]
 ·
  have hpos : 1≤ N/2^j:=Nat.pos_of_ne_zero h0
  have hmax : max 1 (N/2^j)=N/2^j:=max_eq_right hpos
  rw [hmax,div_le_iff₀ (by positivity)]
  have hnat : N≤ 2*2^j*(N/2^j):=by
   have hdm:=Nat.div_add_mod N (2^j)
   have hmod:=Nat.mod_lt N (show 0< 2^j by positivity)
   have h1 : 2^j*(N/2^j+1)≤ 2*2^j*(N/2^j):=by nlinarith
   nlinarith
  exact_mod_cast hnat
lemma norm_nuHatTri_div_le_bourgain (N Q₁:ℕ) (hN : bN0≤ N) (hQ₁ : 2≤ Q₁) (α:ℝ) :
  ‖nHT (sieveD N) N α‖/(N:ℝ) ≤
   144*∑ j∈range (zzC 2 N+2),
    (4:ℝ)⁻¹^j*bourgainPsi Q₁ (max 1 (N/2^j)) α +
   75/sqrt Q₁+(N:ℝ)^(-(1:ℝ)/6):=by
 have hN80 : 2^80≤ N:=bN0_ge.trans hN
 have hNpos : (0:ℝ)< N:=by positivity
 have hNge1 : (1:ℝ)≤ N:=by exact_mod_cast (by omega : 1≤ N)
 set D:=sieveD N
 obtain ⟨hD2,hD_le,_,_,hG_le⟩:=sD_bd N hN80
 set Q₀:=Nat.floor ((N:ℝ)^((1:ℝ)/4))
 have hQ₀_ge : 4≤ Q₀:=Nat.le_floor (by
  have h2 : ((2:ℝ)^80)^((1:ℝ)/4)=2^20:=by rw [← rpow_natCast,← rpow_mul (by norm_num)];norm_num
  have hle : ((2:ℝ)^80)^((1:ℝ)/4)≤ (N:ℝ)^((1:ℝ)/4) :=
   rple (by positivity) (by exact_mod_cast hN80) (by norm_num)
  linarith [show (4:ℝ)≤ (2:ℝ)^20 by norm_num])
 obtain ⟨r,hrapprox,hrden⟩:=Real.exists_rat_abs_sub_le_and_den_le α (show 0< Q₀ by omega)
 set a:ℤ:= r.num
 set q:ℕ:= r.den
 set β:ℝ:= α - (a:ℝ)/q
 have hq1 : 1≤ q:=r.pos
 have hq_pos : (0:ℝ)< q:=by positivity
 have hcop : Int.gcd a q=1:=r.reduced
 have hrat_eq : (r:ℝ)=(a:ℝ)/q:=by rw [Rat.cast_def]
 have hα_eq : α=(a:ℝ)/q+β:=by ring
 have hβ_le : |β| ≤ 1/((N:ℝ)^((1:ℝ)/4)*q):=by
  have h1 : |β| ≤ 1/(((Q₀:ℝ)+1)*q):=by simpa [β,hrat_eq] using hrapprox
  have hlt : (N:ℝ)^((1:ℝ)/4)< (Q₀:ℝ)+1:=Nat.lt_floor_add_one _
  refine h1.trans (odle (by positivity) ?_)
  nlinarith
 have hDsq_le : (D:ℝ)^2≤ (N:ℝ)^((1:ℝ)/20):=by
  calc (D:ℝ)^2≤ ((N:ℝ)^((1:ℝ)/40))^2:=plpl (by positivity) hD_le 2
    _ = (N:ℝ)^((1:ℝ)/20):=by rw [← rpow_natCast,← rpow_mul hNpos.le];norm_num
 have hN15 : (4:ℝ)≤ (N:ℝ)^((1:ℝ)/5):=by
  have h2 : ((2:ℝ)^80)^((1:ℝ)/5)=2^16:=by rw [← rpow_natCast,← rpow_mul (by norm_num)];norm_num
  have hle : ((2:ℝ)^80)^((1:ℝ)/5)≤ (N:ℝ)^((1:ℝ)/5) :=
   rple (by positivity) (by exact_mod_cast hN80) (by norm_num)
  linarith [show (4:ℝ)≤ (2:ℝ)^16 by norm_num]
 have hD2β : (D:ℝ)^2 * |β| ≤ 1/(4*(q:ℝ)):=by
  calc (D:ℝ)^2 * |β| ≤ (N:ℝ)^((1:ℝ)/20)*(1/((N:ℝ)^((1:ℝ)/4)*q)) :=
        mlm hDsq_le hβ_le (ann β) (by positivity)
    _ = 1/((N:ℝ)^((1:ℝ)/5)*q):=by
        have hmul : (N:ℝ)^((1:ℝ)/20)*(N:ℝ)^((1:ℝ)/5)=(N:ℝ)^((1:ℝ)/4):=by rw [← rpow_add hNpos];norm_num
        have h1 : (N:ℝ)^((1:ℝ)/20)≠0:=(rppos hNpos _).ne'
        have h2 : (N:ℝ)^((1:ℝ)/5)≠0:=(rppos hNpos _).ne'
        have h3 : (N:ℝ)^((1:ℝ)/4)≠0:=(rppos hNpos _).ne'
        rw [← hmul];field_simp
    _ ≤ 1/(4*(q:ℝ)):=odle (by positivity) (by nlinarith)
 have hmain:=norm_nuHatTri_le_of_rat D N q a β (by omega) (by omega) hq1 hcop hD2β
 rw [← hα_eq] at hmain
 have herr_le : sG D*(D:ℝ)^2*(4*(q:ℝ)+12+30*(N:ℝ) * |β| + 10*(D:ℝ)^2 * |β|)/(N:ℝ) ≤
   (N:ℝ)^(-(1:ℝ)/6):=by
  have hq_le : (q:ℝ)≤ (N:ℝ)^((1:ℝ)/4) :=
   (by exact_mod_cast hrden : (q:ℝ)≤ Q₀).trans (Nat.floor_le (by positivity))
  have hN14_le_34 : (N:ℝ)^((1:ℝ)/4)≤ (N:ℝ)^((3:ℝ)/4) :=
   rplex hNge1 (by norm_num)
  have h1_le_34 : (1:ℝ)≤ (N:ℝ)^((3:ℝ)/4) :=
   Real.one_le_rpow hNge1 (by norm_num)
  have hNβ : (N:ℝ) * |β| ≤ (N:ℝ)^((3:ℝ)/4):=by
   have hq1R : (1:ℝ)≤ q:=by exact_mod_cast hq1
   have hβ1 : |β| ≤ 1/(N:ℝ)^((1:ℝ)/4) :=
    hβ_le.trans (odle (by positivity) (by nlinarith [rppos hNpos ((1:ℝ)/4)]))
   calc (N:ℝ) * |β| ≤ (N:ℝ)*(1/(N:ℝ)^((1:ℝ)/4)):=mlml hβ1 hNpos.le
     _ = ((N:ℝ)^((3:ℝ)/4)*(N:ℝ)^((1:ℝ)/4))*(1/(N:ℝ)^((1:ℝ)/4)):=by
         have h34 : (N:ℝ)^((3:ℝ)/4)*(N:ℝ)^((1:ℝ)/4)=(N:ℝ):=by rw [← rpow_add hNpos];norm_num
         rw [h34]
     _ = (N:ℝ)^((3:ℝ)/4):=by
         have hne : (N:ℝ)^((1:ℝ)/4)≠0:=(rppos hNpos _).ne'
         field_simp
  have hD2β_le : (D:ℝ)^2 * |β| ≤ 1:=by
   have hq1R : (1:ℝ)≤ q:=by exact_mod_cast hq1
   refine hD2β.trans ?_
   rw [div_le_one (by positivity)];linarith
  have hparen : 4*(q:ℝ)+12+30*(N:ℝ) * |β| + 10*(D:ℝ)^2 * |β| ≤ 56*(N:ℝ)^((3:ℝ)/4):=by linarith
  have hlogN : log N≤ 60*(N:ℝ)^((1:ℝ)/60):=by
   have:=rlog_rp hNge1 (by norm_num : (0:ℝ)< 1/60)
   linarith
  have hN60 : 2940*exp 11≤ (N:ℝ)^((1:ℝ)/60):=by
   have hceil : (2940*exp 11)^(60:ℕ)≤ (N:ℝ):=by
    have h1 : Nat.ceil ((2940*exp 11)^(60:ℕ))≤ N :=
     ((le_max_left _ _).trans (le_max_right _ _)).trans hN
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
   calc 2940*exp 11=((2940*exp 11)^(60:ℕ))^((1:ℝ)/60):=by
         rw [← rpow_natCast,← rpow_mul (by positivity)];norm_num
     _ ≤ (N:ℝ)^((1:ℝ)/60):=rple (by positivity) hceil (by norm_num)
  have hD2β_le3 : 10*((D:ℝ)^2 * |β|)≤ 3:=by
   have hq1R : (1:ℝ)≤ q:=by exact_mod_cast hq1
   have : 1/(4*(q:ℝ))≤ 1/4:=odle (by norm_num) (by linarith)
   linarith
  have hparen49 : 4*(q:ℝ)+12+30*(N:ℝ) * |β| + 10*(D:ℝ)^2 * |β| ≤ 49*(N:ℝ)^((3:ℝ)/4):=by linarith
  calc sG D*(D:ℝ)^2*(4*(q:ℝ)+12+30*(N:ℝ) * |β| + 10*(D:ℝ)^2 * |β|)/(N:ℝ)
      ≤ (exp 11*(60*(N:ℝ)^((1:ℝ)/60)))*(N:ℝ)^((1:ℝ)/20)*(49*(N:ℝ)^((3:ℝ)/4))/(N:ℝ):=by
        refine dldr ?_ hNpos.le
        refine mlm (mlm (hG_le.trans (mlml hlogN (exp_pos 11).le))
          hDsq_le (by positivity) (by positivity)) hparen49 (by positivity) (by positivity)
    _ = (2940*exp 11)*((N:ℝ)^((1:ℝ)/60)*(N:ℝ)^((1:ℝ)/20)*(N:ℝ)^((3:ℝ)/4)/(N:ℝ)):=by ring
    _ ≤ (N:ℝ)^((1:ℝ)/60)*((N:ℝ)^((1:ℝ)/60)*(N:ℝ)^((1:ℝ)/20)*(N:ℝ)^((3:ℝ)/4)/(N:ℝ)) :=
        mlmr hN60 (by positivity)
    _ = (N:ℝ)^(-(1:ℝ)/6):=by
        rw [← rpow_add hNpos,← rpow_add hNpos]
        rw [mul_div_assoc',← rpow_add hNpos]
        conv_lhs=>rhs;rw [← rpow_one (N:ℝ)]
        rw [← rpow_sub hNpos]
        congr 1;norm_num
 have hmain_le : 3*(sG D * |sS D q|) *
   min (1:ℝ) (if dI β=0 then 1 else 1/((N:ℝ)*dI β)^2) ≤
   144*∑ j∈range (zzC 2 N+2),
    (4:ℝ)⁻¹^j*bourgainPsi Q₁ (max 1 (N/2^j)) α+75/sqrt Q₁:=by
  have hsum_nn : 0≤ 144*∑ j∈range (zzC 2 N+2),
    (4:ℝ)⁻¹^j*bourgainPsi Q₁ (max 1 (N/2^j)) α :=
   mnn (by norm_num) (snn fun _ _=>mnn (by positivity) (bourgainPsi_nonneg _ _ _))
  by_cases hsq : Squarefree q
  ·
   have hS:=asS_le D q (by omega) hsq
   have hGS : sG D * |sS D q| ≤ (3:ℝ)^q.primeFactors.card/(q.totient:ℝ):=by
    have hGpos:=sG_pos D (by omega)
    calc sG D * |sS D q|
        ≤ sG D*((3:ℝ)^q.primeFactors.card/(q.totient*sG D)) :=
          mlml hS hGpos.le
      _ = (3:ℝ)^q.primeFactors.card/(q.totient:ℝ):=by
          have hne:=hGpos.ne';field_simp
   by_cases hq_le : q≤ Q₁
   ·
    have hq_mem : q∈(Icc 1 Q₁).filter Squarefree :=
     mem_filter.mpr ⟨mem_Icc.mpr ⟨hq1,hq_le⟩,hsq⟩
    set a':ℕ:= (a % (q:ℤ)).toNat
    have ha'_lt : a'< q:=by
     have h1 : 0≤ a % (q:ℤ):=Int.emod_nonneg a (by exact_mod_cast (by omega : q≠0))
     have h2 : a % (q:ℤ)< (q:ℤ):=Int.emod_lt_of_pos a (by exact_mod_cast hq1)
     omega
    have ha'_mem : a'∈range q:=mem_range.mpr ha'_lt
    have hfejer_eq : ∀ M,fK M β=fK M (α - (a':ℝ)/q):=fun M=>by
     have hmod : (a':ℤ)=a % (q:ℤ):=Int.toNat_of_nonneg (Int.emod_nonneg a (by exact_mod_cast (by omega : q≠0)))
     have hdiv : (a:ℤ)=(q:ℤ)*(a/(q:ℤ))+(a':ℤ):=by rw [hmod];exact (Int.mul_ediv_add_emod a (q:ℤ)).symm
     have hshift : α - (a':ℝ)/q=β+((a/(q:ℤ):ℤ):ℝ):=by
      have hdivR : (a:ℝ)=(q:ℝ)*((a/(q:ℤ):ℤ):ℝ)+(a':ℝ):=by exact_mod_cast hdiv
      have hqne : (q:ℝ)≠0:=hq_pos.ne'
      simp only [β]
      rw [hdivR];field_simp;ring
     rw [hshift,fejerK_add_int]
    have hdyad:=min_one_inv_sq_le_dyadic_fejerK N (by omega) β
    have hpsi_ge : ∀ j,
      ((3:ℝ)^q.primeFactors.card/(q.totient:ℝ)) *
       (fK (max 1 (N/2^j)) β/((max 1 (N/2^j):ℕ):ℝ)) ≤
      bourgainPsi Q₁ (max 1 (N/2^j)) α:=fun j=>by
     unfold bourgainPsi
     set Nj:=max 1 (N/2^j)
     have hinner : fK Nj β/(Nj:ℝ) ≤
       ∑ r∈range q,fK Nj (α - (r:ℝ)/q)/(Nj:ℝ):=by
      rw [hfejer_eq Nj]
      exact single_le_sum (f:=fun r : ℕ=>fK Nj (α - (r:ℝ)/q)/(Nj:ℝ))
       (fun _ _=>dnn (fejerK_nonneg _ _) (ncnn _)) ha'_mem
     have hmul:=mlml hinner (show (0:ℝ)≤ (3:ℝ)^q.primeFactors.card/q.totient by positivity)
     exact hmul.trans (single_le_sum
      (f:=fun q' : ℕ=>((3:ℝ)^q'.primeFactors.card/(q'.totient:ℝ)) *
       ∑ r∈range q',fK Nj (α - (r:ℝ)/q')/(Nj:ℝ))
      (fun _ _=>mnn (by positivity)
       (snn fun _ _=>dnn (fejerK_nonneg _ _) (ncnn _))) hq_mem)
    have h1 : 3*(sG D * |sS D q|) *
      min (1:ℝ) (if dI β=0 then 1 else 1/((N:ℝ)*dI β)^2) ≤
      144*∑ j∈range (zzC 2 N+2),
       (4:ℝ)⁻¹^j*bourgainPsi Q₁ (max 1 (N/2^j)) α:=by
     have hmin_nn : 0≤ min (1:ℝ) (if dI β=0 then 1 else 1/((N:ℝ)*dI β)^2) :=
      le_min (by norm_num) (by split_ifs <;> positivity)
     calc 3*(sG D * |sS D q|) *
           min (1:ℝ) (if dI β=0 then 1 else 1/((N:ℝ)*dI β)^2)
         ≤ 3*((3:ℝ)^q.primeFactors.card/(q.totient:ℝ)) *
           (48*∑ j∈range (zzC 2 N+2),
             (4:ℝ)⁻¹^j*(fK (max 1 (N/2^j)) β/((max 1 (N/2^j):ℕ):ℝ))) :=
           mlm (mlml hGS (by norm_num)) hdyad hmin_nn (by positivity)
       _ = 144*∑ j∈range (zzC 2 N+2),
             (4:ℝ)⁻¹^j*(((3:ℝ)^q.primeFactors.card/(q.totient:ℝ)) *
               (fK (max 1 (N/2^j)) β/((max 1 (N/2^j):ℕ):ℝ))):=by
           rw [show 3*((3:ℝ)^q.primeFactors.card/(q.totient:ℝ)) *
               (48*∑ j∈range (zzC 2 N+2),
                 (4:ℝ)⁻¹^j*(fK (max 1 (N/2^j)) β/((max 1 (N/2^j):ℕ):ℝ))) =
               144*(((3:ℝ)^q.primeFactors.card/(q.totient:ℝ)) *
                 ∑ j∈range (zzC 2 N+2),
                   (4:ℝ)⁻¹^j*(fK (max 1 (N/2^j)) β/((max 1 (N/2^j):ℕ):ℝ))) by ring]
           congr 1;rw [mul_sum]
           refine scong rfl fun j _=>by ring
       _ ≤ 144*∑ j∈range (zzC 2 N+2),
             (4:ℝ)⁻¹^j*bourgainPsi Q₁ (max 1 (N/2^j)) α:=by
           refine mlml (sls fun j _=>?_) (by norm_num)
           exact mlml (hpsi_ge j) (by positivity)
    linarith [show (0:ℝ)≤ 75/sqrt Q₁ by positivity]
   ·
    push Not at hq_le
    have h3:=tpo_le q hsq
    have hsqrt : sqrt Q₁≤ sqrt q:=Real.sqrt_le_sqrt (by exact_mod_cast hq_le.le)
    have h25 : (3:ℝ)^q.primeFactors.card/(q.totient:ℝ)≤ 25/sqrt Q₁ :=
     h3.trans (dldl (by norm_num) (sqrt_pos.mpr (by positivity)) hsqrt)
    have hmin1 : min (1:ℝ) (if dI β=0 then 1 else 1/((N:ℝ)*dI β)^2)≤ 1:=min_le_left _ _
    have h1 : 3*(sG D * |sS D q|) *
      min (1:ℝ) (if dI β=0 then 1 else 1/((N:ℝ)*dI β)^2)≤ 75/sqrt Q₁:=by
     calc _ ≤ 3*(25/sqrt Q₁)*1 :=
           mlm (mlml (hGS.trans h25) (by norm_num)) hmin1
             (le_min (by norm_num) (by split_ifs <;> positivity)) (by positivity)
       _ = 75/sqrt Q₁:=by ring
    linarith
  ·
   rw [sS_0nsq D q hsq,abs_zero,mul_zero,mul_zero,zero_mul]
   linarith [show (0:ℝ)≤ 75/sqrt Q₁ by positivity]
 calc ‖nHT D N α‖/(N:ℝ)
     ≤ (3*(N:ℝ)*(sG D * |sS D q|) *
         min (1:ℝ) (if dI β=0 then 1 else 1/((N:ℝ)*dI β)^2) +
         sG D*(D:ℝ)^2*(4*(q:ℝ)+12+30*(N:ℝ) * |β| + 10*(D:ℝ)^2 * |β|))/(N:ℝ) :=
       dldr hmain hNpos.le
   _ = 3*(sG D * |sS D q|) *
         min (1:ℝ) (if dI β=0 then 1 else 1/((N:ℝ)*dI β)^2) +
       sG D*(D:ℝ)^2*(4*(q:ℝ)+12+30*(N:ℝ) * |β| + 10*(D:ℝ)^2 * |β|)/(N:ℝ):=by
       have hNne : (N:ℝ)≠0:=hNpos.ne'
       field_simp
   _ ≤ (144*∑ j∈range (zzC 2 N+2),
         (4:ℝ)⁻¹^j*bourgainPsi Q₁ (max 1 (N/2^j)) α+75/sqrt Q₁) +
       (N:ℝ)^(-(1:ℝ)/6):=ala hmain_le herr_le
   _ = _:=by ring
lemma csG_le (N:ℕ) (hN : bN0≤ N)
  (Q : Finset ℕ) (hQsub : Q⊆Icc N (2*N))
  (hsift : ∀ q∈Q,∀ p∈q.primeFactors,sieveD N< p) :
  (Q.card:ℝ)*sG (sieveD N)≤ 4*(N:ℝ):=by
 have hN80 : 2^80≤ N:=bN0_ge.trans hN
 have hNpos : (0:ℝ)< N:=by positivity
 set D:=sieveD N
 obtain ⟨hD2,hD_le,_,_,hG_le⟩:=sD_bd N hN80
 have hsub3 : Q⊆Icc 0 (3*N):=fun q hq=>by
  have:=mem_Icc.mp (hQsub hq);exact mem_Icc.mpr ⟨Nat.zero_le _,by omega⟩
 have hsum_le : (Q.card:ℝ)*sG D≤ ‖nHT D N 0‖:=by
  have hre : (nHT D N 0).re=∑ n∈Icc 0 (3*N),triWeight N n*sN D n:=by
   unfold nHT
   simp [eC0]
  calc (Q.card:ℝ)*sG D
      = ∑ _q∈Q,sG D:=by rw [sum_const,nsmul_eq_mul]
    _ = ∑ q∈Q,triWeight N q*sN D q:=by
        refine scong rfl fun q hq=>?_
        have hqI:=hQsub hq
        have hq1 : 1≤ q:=by have:=(mem_Icc.mp hqI).1;omega
        rw [triWeight_eq_one_of_mem_Icc N q (by omega) hqI,
            sN_sift D q (by omega) hq1 (hsift q hq),one_mul]
    _ ≤ ∑ n∈Icc 0 (3*N),triWeight N n*sN D n :=
        slss hsub3 fun n _ _ =>
          mnn (triWeight_nonneg N n) (sN_nn D n (by omega))
    _ = (nHT D N 0).re:=hre.symm
    _ ≤ ‖nHT D N 0‖:=Complex.re_le_norm _
 have h0:=norm_nuHatTri_le_of_rat D N 1 0 0 (by omega) (by omega) le_rfl (by simp) (by simp)
 have hd0 : dI 0=0:=by unfold dI;simp
 simp only [Int.cast_zero,Nat.cast_one,zero_div,add_zero,hd0,↓reduceIte,
  min_self,mul_one,abs_zero,mul_zero,selbergS_one D (by omega)] at h0
 have hGpos:=sG_pos D (by omega)
 have hGinv : sG D * |(1:ℝ)/sG D| = 1:=by rw [abs_of_pos (one_div_pos.mpr hGpos),mul_one_div_cancel hGpos.ne']
 rw [hGinv,mul_one] at h0
 have herr : sG D*(D:ℝ)^2*16≤ (N:ℝ):=by
  have hDsq : (D:ℝ)^2≤ (N:ℝ)^((1:ℝ)/20):=by
   calc (D:ℝ)^2≤ ((N:ℝ)^((1:ℝ)/40))^2:=plpl (by positivity) hD_le 2
     _ = (N:ℝ)^((1:ℝ)/20):=by rw [← rpow_natCast,← rpow_mul hNpos.le];norm_num
  have hlogN : log N≤ 60*(N:ℝ)^((1:ℝ)/60):=by
   have:=rlog_rp (show (1:ℝ)≤ N by exact_mod_cast (by omega : 1≤ N)) (by norm_num : (0:ℝ)< 1/60)
   linarith
  have hN60 : 2940*exp 11≤ (N:ℝ)^((1:ℝ)/60):=by
   have hceil : (2940*exp 11)^(60:ℕ)≤ (N:ℝ):=by
    have h1 : Nat.ceil ((2940*exp 11)^(60:ℕ))≤ N :=
     ((le_max_left _ _).trans (le_max_right _ _)).trans hN
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
   calc 2940*exp 11=((2940*exp 11)^(60:ℕ))^((1:ℝ)/60):=by
         rw [← rpow_natCast,← rpow_mul (by positivity)];norm_num
     _ ≤ (N:ℝ)^((1:ℝ)/60):=rple (by positivity) hceil (by norm_num)
  have hNge1 : (1:ℝ)≤ N:=by exact_mod_cast (by omega : 1≤ N)
  calc sG D*(D:ℝ)^2*16
      ≤ (exp 11*(60*(N:ℝ)^((1:ℝ)/60)))*(N:ℝ)^((1:ℝ)/20)*16:=by gcongr;exact hG_le.trans (mlml hlogN (exp_pos 11).le)
    _ = (960*exp 11)*((N:ℝ)^((1:ℝ)/60)*(N:ℝ)^((1:ℝ)/20)):=by ring
    _ ≤ (N:ℝ)^((1:ℝ)/60)*((N:ℝ)^((1:ℝ)/60)*(N:ℝ)^((1:ℝ)/20)):=by
        refine mlmr ?_ (by positivity)
        linarith [exp_pos 11]
    _ = (N:ℝ)^((1:ℝ)/12):=by rw [← rpow_add hNpos,← rpow_add hNpos];congr 1;norm_num
    _ ≤ (N:ℝ)^(1:ℝ):=rplex hNge1 (by norm_num)
    _ = (N:ℝ):=rpow_one _
 calc (Q.card:ℝ)*sG D≤ ‖nHT D N 0‖:=hsum_le
   _ ≤ 3*(N:ℝ)+sG D*(D:ℝ)^2*(4*1+12+0+0):=by linarith
   _ = 3*(N:ℝ)+sG D*(D:ℝ)^2*16:=by ring
   _ ≤ 4*(N:ℝ):=by linarith
noncomputable def bourgainClvl:ℝ:=
 max (48*exp 11*4)
  ((110592:ℝ)^2*(exp 11*(100*(7^8:ℝ)))^((7^8:ℝ)/7)*5760256*4)
lemma bourgainClvl_pos : 0< bourgainClvl:=by
 unfold bourgainClvl
 exact lt_of_lt_of_le (by positivity) (le_max_left _ _)
lemma bg_lvlf (R lam:ℝ) (Q₁:ℕ) (hR_pos : 0< R) (hlam : 0< lam)
  (hlam_le4 : lam≤ 4) (hQ₁_ge2 : 2≤ Q₁) (hQ₁_le : (Q₁:ℝ)≤ 5760256/lam^4)
  (hmain_R : R^2*lam^2 ≤
   110592*R^((9:ℝ)/8)*(exp 11*log Q₁)^((7^8:ℝ)/8)) :
  R≤ bourgainClvl*lam^(-(12:ℝ)/5):=by
 have hlogQ₁_pos : 0< log Q₁:=log_pos (by exact_mod_cast (by omega : 1< Q₁))
 have hEL_pos : 0< exp 11*log Q₁:=mul_pos (exp_pos 11) hlogQ₁_pos
 have hR78 : R^((7:ℝ)/8) ≤
   110592*lam^(-2:ℝ)*(exp 11*log Q₁)^((7^8:ℝ)/8):=by
  have hRsplit : R^2=R^((9:ℝ)/8)*R^((7:ℝ)/8):=by rw [← rpow_add hR_pos];norm_num
  have hR98_pos : 0< R^((9:ℝ)/8):=rppos hR_pos _
  have h1 : R^((7:ℝ)/8)*lam^2 ≤
    110592*(exp 11*log Q₁)^((7^8:ℝ)/8):=by
   have h2 : R^((9:ℝ)/8)*(R^((7:ℝ)/8)*lam^2) ≤
     R^((9:ℝ)/8)*(110592*(exp 11*log Q₁)^((7^8:ℝ)/8)):=by
    linarith [show R^2*lam^2=R^((9:ℝ)/8)*(R^((7:ℝ)/8)*lam^2) by
     rw [hRsplit];ring]
   exact le_of_mul_le_mul_left h2 hR98_pos
  have hlam_neg2 : (lam^2)⁻¹=lam^(-2:ℝ):=by rw [← rpow_natCast,← rpow_neg hlam.le];norm_num
  calc R^((7:ℝ)/8)=(R^((7:ℝ)/8)*lam^2)*(lam^2)⁻¹:=by field_simp
    _ ≤ (110592*(exp 11*log Q₁)^((7^8:ℝ)/8))*(lam^2)⁻¹ :=
        mlmr h1 (inv_nonneg.mpr (sq_nonneg lam))
    _ = 110592*lam^(-2:ℝ)*(exp 11*log Q₁)^((7^8:ℝ)/8):=by rw [hlam_neg2];ring
 have hR_pow : R ≤
   (110592:ℝ)^2*lam^(-(16:ℝ)/7)*(exp 11*log Q₁)^((7^8:ℝ)/7):=by
  have h1:=rple (rpnn hR_pos.le _) hR78 (by norm_num : (0:ℝ)≤ 8/7)
  rw [← rpow_mul hR_pos.le,show ((7:ℝ)/8)*(8/7)=1 by norm_num,rpow_one] at h1
  rw [mul_rpow (mnn (by norm_num) (rpnn hlam.le _)) (rpnn hEL_pos.le _),
    mul_rpow (by norm_num) (rpnn hlam.le _),
    ← rpow_mul hlam.le,← rpow_mul hEL_pos.le] at h1
  have h110 : (110592:ℝ)^((8:ℝ)/7)≤ (110592:ℝ)^(2:ℕ):=by
   rw [← rpow_natCast]
   exact rplex (by norm_num) (by norm_num)
  have he1 : (-2:ℝ)*(8/7)=-(16:ℝ)/7:=by norm_num
  have he2 : ((7^8:ℝ)/8)*(8/7)=(7^8:ℝ)/7:=by ring
  rw [he1,he2] at h1
  refine h1.trans ?_
  exact mlmr (mlmr h110 (rpnn hlam.le _))
   (rpnn hEL_pos.le _)
 set ε:ℝ:= 1/(100*(7^8:ℝ))
 have hε_pos : 0< ε:=by simp only [ε];positivity
 have hlogQ₁_bd : log Q₁≤ (100*(7^8:ℝ))*(Q₁:ℝ)^ε:=by
  have:=rlog_rp (show (1:ℝ)≤ Q₁ by exact_mod_cast (by omega : 1≤ Q₁)) hε_pos
  calc log Q₁≤ (Q₁:ℝ)^ε/ε:=this
    _ = (100*(7^8:ℝ))*(Q₁:ℝ)^ε:=by simp only [ε];field_simp
 have hC1_nn : 0≤ exp 11*(100*(7^8:ℝ)):=by positivity
 have hE_bd : (exp 11*log Q₁)^((7^8:ℝ)/7) ≤
   (exp 11*(100*(7^8:ℝ)))^((7^8:ℝ)/7)*5760256*lam^(-(4:ℝ)/700):=by
  calc (exp 11*log Q₁)^((7^8:ℝ)/7)
      ≤ (exp 11*((100*(7^8:ℝ))*(Q₁:ℝ)^ε))^((7^8:ℝ)/7) :=
        rple hEL_pos.le (mlml hlogQ₁_bd (exp_pos 11).le) (by positivity)
    _ = ((exp 11*(100*(7^8:ℝ)))*(Q₁:ℝ)^ε)^((7^8:ℝ)/7):=by congr 1;ring
    _ = (exp 11*(100*(7^8:ℝ)))^((7^8:ℝ)/7)*((Q₁:ℝ)^ε)^((7^8:ℝ)/7) :=
        mul_rpow hC1_nn (rpnn (ncnn Q₁) _)
    _ = (exp 11*(100*(7^8:ℝ)))^((7^8:ℝ)/7)*(Q₁:ℝ)^((1:ℝ)/700):=by
        rw [← rpow_mul (ncnn Q₁)]
        congr 2;simp only [ε];ring
    _ ≤ (exp 11*(100*(7^8:ℝ)))^((7^8:ℝ)/7)*(5760256/lam^4)^((1:ℝ)/700) :=
        mlml (rple (ncnn Q₁) hQ₁_le (by norm_num))
          (rpnn hC1_nn _)
    _ ≤ (exp 11*(100*(7^8:ℝ)))^((7^8:ℝ)/7)*(5760256*lam^(-(4:ℝ)/700)):=by
        refine mlml ?_ (rpnn hC1_nn _)
        rw [div_rpow (by norm_num) (pnn hlam.le 4)]
        have h576 : (5760256:ℝ)^((1:ℝ)/700)≤ 5760256:=by
          calc (5760256:ℝ)^((1:ℝ)/700)≤ (5760256:ℝ)^(1:ℝ) :=
                rplex (by norm_num) (by norm_num)
            _ = 5760256:=rpow_one _
        have hlam_eq : ((lam^4)^((1:ℝ)/700))⁻¹=lam^(-(4:ℝ)/700):=by
          rw [← rpow_natCast,← rpow_mul hlam.le,← rpow_neg hlam.le]
          congr 1;norm_num
        rw [div_eq_mul_inv,hlam_eq]
        exact mlmr h576 (rpnn hlam.le _)
    _ = _:=by ring
 have hlam_final : lam^(-(16:ℝ)/7)*lam^(-(4:ℝ)/700)≤ 4*lam^(-(12:ℝ)/5):=by
  rw [← rpow_add hlam]
  have hle1 : (lam/4)^((76:ℝ)/700)≤ 1 :=
   Real.rpow_le_one (dnn hlam.le (by norm_num)) ((div_le_one (by norm_num)).mpr hlam_le4) (by norm_num)
  have h4 : (4:ℝ)^((76:ℝ)/700)≤ 4:=by
   calc (4:ℝ)^((76:ℝ)/700)≤ (4:ℝ)^(1:ℝ):=rplex (by norm_num) (by norm_num)
     _ = 4:=rpow_one 4
  have hlam_diff : lam^((76:ℝ)/700)≤ 4:=by
   rw [div_rpow hlam.le (by norm_num)] at hle1
   have:=(div_le_one (rppos (by norm_num : (0:ℝ)< 4) _)).mp hle1
   linarith
  calc lam^(-(16:ℝ)/7+-(4:ℝ)/700)
      = lam^((76:ℝ)/700)*lam^(-(12:ℝ)/5):=by rw [← rpow_add hlam];congr 1;norm_num
    _ ≤ 4*lam^(-(12:ℝ)/5):=mlmr hlam_diff (rpnn hlam.le _)
 calc R
     ≤ (110592:ℝ)^2*lam^(-(16:ℝ)/7) *
         ((exp 11*(100*(7^8:ℝ)))^((7^8:ℝ)/7)*5760256*lam^(-(4:ℝ)/700)) :=
       hR_pow.trans (mlml hE_bd (mnn (by norm_num) (rpnn hlam.le _)))
   _ = (110592:ℝ)^2*(exp 11*(100*(7^8:ℝ)))^((7^8:ℝ)/7)*5760256 *
         (lam^(-(16:ℝ)/7)*lam^(-(4:ℝ)/700)):=by ring
   _ ≤ (110592:ℝ)^2*(exp 11*(100*(7^8:ℝ)))^((7^8:ℝ)/7)*5760256 *
         (4*lam^(-(12:ℝ)/5)) :=
       mlml hlam_final (mnn (mnn (by norm_num) (rpnn hC1_nn _)) (by norm_num))
   _ = ((110592:ℝ)^2*(exp 11*(100*(7^8:ℝ)))^((7^8:ℝ)/7)*5760256*4) *
         lam^(-(12:ℝ)/5):=by ring
   _ ≤ bourgainClvl*lam^(-(12:ℝ)/5) :=
       mlmr (le_max_right _ _) (rpnn hlam.le _)
lemma bg_cs {ι : Type*} (N D:ℕ) (hN : 1≤ N) (hD : 2≤ D)
  (Q : Finset ℕ) (hQsub : Q⊆Icc N (2*N))
  (hsift : ∀ q∈Q,∀ p∈q.primeFactors,D< p)
  (hQG : (Q.card:ℝ)*sG D≤ 4*(N:ℝ))
  (S : Finset ι) (θ : ι→ℝ) (lam:ℝ) (hlam : 0< lam)
  (hS : ∀ r∈S,lam≤ ‖((sG D/(N:ℝ):ℝ):ℂ)*∑ q∈Q,eC ((q:ℝ)*θ r)‖) :
  ((S.card:ℝ)*lam)^2≤ 4*∑ r∈S,∑ s∈S,‖nHT D N (θ r - θ s)‖/(N:ℝ):=by
 have hNpos : (0:ℝ)< N:=by positivity
 have hGpos : 0< sG D:=sG_pos D (by omega)
 let z : ι→ℂ:=fun r=>((sG D/(N:ℝ):ℝ):ℂ)*∑ q∈Q,eC ((q:ℝ)*θ r)
 let c : ι→ℂ:=fun r=>if z r=0 then 1 else ((‖z r‖:ℝ):ℂ)/z r
 have hc_norm : ∀ r∈S,‖c r‖=1:=fun r hr=>by
  have hz0 : z r≠0:=by intro h0;have:=hS r hr;simp only [z,h0,norm_zero] at this;linarith
  simp only [c,if_neg hz0,norm_div,norm_real,Real.norm_eq_abs,abs_of_pos (norm_pos_iff.mpr hz0)]
  exact div_self (norm_pos_iff.mpr hz0).ne'
 have hc_mul : ∀ r∈S,c r*z r=((‖z r‖:ℝ):ℂ):=fun r hr=>by
  have hz0 : z r≠0:=by intro h0;have:=hS r hr;simp only [z,h0,norm_zero] at this;linarith
  simp only [c,if_neg hz0]
  exact div_mul_cancel₀ _ hz0
 have hlin : (S.card:ℝ)*lam≤ (1/(N:ℝ))*∑ q∈Q,sG D*‖∑ r∈S,c r*eC ((q:ℝ)*θ r)‖:=by
  have h1 : (S.card:ℝ)*lam≤ ∑ r∈S,‖z r‖:=by
   rw [← nsmul_eq_mul,← sum_const]
   exact sls fun r hr=>hS r hr
  have hsum_eq : ((∑ r∈S,‖z r‖:ℝ):ℂ) =
    ((1/(N:ℝ):ℝ):ℂ)*∑ q∈Q,(sG D:ℂ)*∑ r∈S,c r*eC ((q:ℝ)*θ r):=by
   rw [ofReal_sum]
   calc ∑ r∈S,((‖z r‖:ℝ):ℂ)
       = ∑ r∈S,c r*z r:=scong rfl fun r hr=>(hc_mul r hr).symm
     _ = ∑ r∈S,∑ q∈Q,((1/(N:ℝ):ℝ):ℂ)*((sG D:ℂ)*(c r*eC ((q:ℝ)*θ r))):=by
         refine scong rfl fun r _=>?_
         simp only [z,mul_sum]
         refine scong rfl fun q _=>by push_cast;ring
     _ = ∑ q∈Q,∑ r∈S,((1/(N:ℝ):ℝ):ℂ)*((sG D:ℂ)*(c r*eC ((q:ℝ)*θ r))) :=
         sum_comm
     _ = ((1/(N:ℝ):ℝ):ℂ)*∑ q∈Q,(sG D:ℂ)*∑ r∈S,c r*eC ((q:ℝ)*θ r):=by
         rw [mul_sum]
         refine scong rfl fun q _=>?_
         rw [mul_sum,mul_sum]
  have hre:=congrArg Complex.re hsum_eq
  simp only [Complex.ofReal_re] at hre
  refine h1.trans ?_
  rw [hre]
  calc (((1/(N:ℝ):ℝ):ℂ)*∑ q∈Q,(sG D:ℂ)*∑ r∈S,c r*eC ((q:ℝ)*θ r)).re
      ≤ ‖((1/(N:ℝ):ℝ):ℂ)*∑ q∈Q,(sG D:ℂ)*∑ r∈S,c r*eC ((q:ℝ)*θ r)‖ :=
        Complex.re_le_norm _
    _ = (1/(N:ℝ))*‖∑ q∈Q,(sG D:ℂ)*∑ r∈S,c r*eC ((q:ℝ)*θ r)‖:=by rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos (one_div_pos.mpr hNpos)]
    _ ≤ (1/(N:ℝ))*∑ q∈Q,‖(sG D:ℂ)*∑ r∈S,c r*eC ((q:ℝ)*θ r)‖ :=
        mlml (norm_sum_le _ _) (by positivity)
    _ = (1/(N:ℝ))*∑ q∈Q,sG D*‖∑ r∈S,c r*eC ((q:ℝ)*θ r)‖:=by
        congr 1;refine scong rfl fun q _=>?_
        rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos hGpos]
 have hsq : ((S.card:ℝ)*lam)^2 ≤
   ((Q.card:ℝ)*sG D/(N:ℝ)) *
   ((1/(N:ℝ))*∑ n∈Icc 0 (3*N),
    triWeight N n*sN D n*‖∑ r∈S,c r*eC ((n:ℝ)*θ r)‖^2):=by
  have hcs:=Finset.sum_mul_sq_le_sq_mul_sq Q
   (fun _=>sqrt (sG D))
   (fun q=>sqrt (sG D)*‖∑ r∈S,c r*eC ((q:ℝ)*θ r)‖)
  have h1 : ∑ q∈Q,sqrt (sG D)*(sqrt (sG D)*‖∑ r∈S,c r*eC ((q:ℝ)*θ r)‖) =
    ∑ q∈Q,sG D*‖∑ r∈S,c r*eC ((q:ℝ)*θ r)‖ :=
   scong rfl fun q _=>by rw [← mul_assoc,Real.mul_self_sqrt hGpos.le]
  have h2 : ∑ _q∈Q,(sqrt (sG D))^2=(Q.card:ℝ)*sG D:=by rw [sum_const,nsmul_eq_mul,sq_sqrt hGpos.le]
  have h3 : ∑ q∈Q,(sqrt (sG D)*‖∑ r∈S,c r*eC ((q:ℝ)*θ r)‖)^2 ≤
    ∑ n∈Icc 0 (3*N),triWeight N n*sN D n*‖∑ r∈S,c r*eC ((n:ℝ)*θ r)‖^2:=by
   have heqQ : ∑ q∈Q,(sqrt (sG D)*‖∑ r∈S,c r*eC ((q:ℝ)*θ r)‖)^2 =
     ∑ q∈Q,triWeight N q*sN D q*‖∑ r∈S,c r*eC ((q:ℝ)*θ r)‖^2:=by
    refine scong rfl fun q hq=>?_
    have hqI:=hQsub hq
    have hq1 : 1≤ q:=by have:=(mem_Icc.mp hqI).1;omega
    rw [mul_pow,sq_sqrt hGpos.le,triWeight_eq_one_of_mem_Icc N q (by omega) hqI,
      sN_sift D q (by omega) hq1 (hsift q hq),one_mul]
   rw [heqQ]
   refine slss (fun q hq=>by
    have:=mem_Icc.mp (hQsub hq);exact mem_Icc.mpr ⟨Nat.zero_le _,by omega⟩)
    fun n _ _=>mnn (mnn (triWeight_nonneg N n) (sN_nn D n (by omega))) (sq_nonneg _)
  rw [h1,h2] at hcs
  have hsum_nn : 0≤ (1/(N:ℝ))*∑ q∈Q,sG D*‖∑ r∈S,c r*eC ((q:ℝ)*θ r)‖ :=
   mnn (by positivity) (snn fun _ _=>mnn hGpos.le (nrmnn _))
  have hsl_nn : 0≤ (S.card:ℝ)*lam:=by positivity
  calc ((S.card:ℝ)*lam)^2
      ≤ ((1/(N:ℝ))*∑ q∈Q,sG D*‖∑ r∈S,c r*eC ((q:ℝ)*θ r)‖)^2 :=
        sq_le_sq' (by linarith) hlin
    _ = (1/(N:ℝ)^2)*(∑ q∈Q,sG D*‖∑ r∈S,c r*eC ((q:ℝ)*θ r)‖)^2:=by ring
    _ ≤ (1/(N:ℝ)^2)*(((Q.card:ℝ)*sG D) *
          ∑ n∈Icc 0 (3*N),triWeight N n*sN D n*‖∑ r∈S,c r*eC ((n:ℝ)*θ r)‖^2) :=
        mlml (hcs.trans (mlml h3 (by positivity))) (by positivity)
    _ = ((Q.card:ℝ)*sG D/(N:ℝ)) *
          ((1/(N:ℝ))*∑ n∈Icc 0 (3*N),
            triWeight N n*sN D n*‖∑ r∈S,c r*eC ((n:ℝ)*θ r)‖^2):=by ring
 have hexp : (1/(N:ℝ))*∑ n∈Icc 0 (3*N),
    triWeight N n*sN D n*‖∑ r∈S,c r*eC ((n:ℝ)*θ r)‖^2 ≤
   ∑ r∈S,∑ s∈S,‖nHT D N (θ r - θ s)‖/(N:ℝ):=by
  have hC : ((∑ n∈Icc 0 (3*N),
     triWeight N n*sN D n*‖∑ r∈S,c r*eC ((n:ℝ)*θ r)‖^2:ℝ):ℂ) =
    ∑ r∈S,∑ s∈S,c r*starRingEnd ℂ (c s)*nHT D N (θ r - θ s):=by
   rw [ofReal_sum]
   calc ∑ n∈Icc 0 (3*N),
         ((triWeight N n*sN D n*‖∑ r∈S,c r*eC ((n:ℝ)*θ r)‖^2:ℝ):ℂ)
       = ∑ n∈Icc 0 (3*N),∑ r∈S,∑ s∈S,
           c r*starRingEnd ℂ (c s)*(((triWeight N n*sN D n:ℝ):ℂ)*eC ((n:ℝ)*(θ r - θ s))):=by
         refine scong rfl fun n _=>?_
         rw [ofReal_mul,sq_norm_eq_mul_conj,map_sum,sum_mul]
         simp_rw [mul_sum]
         refine scong rfl fun r _=>scong rfl fun s _=>?_
         rw [map_mul,eCj]
         have he : eC ((n:ℝ)*θ r)*eC (-((n:ℝ)*θ s))=eC ((n:ℝ)*(θ r - θ s)):=by rw [← eCa];congr 1;ring
         calc ((triWeight N n*sN D n:ℝ):ℂ) *
               (c r*eC ((n:ℝ)*θ r)*(starRingEnd ℂ (c s)*eC (-((n:ℝ)*θ s))))
             = c r*starRingEnd ℂ (c s)*(((triWeight N n*sN D n:ℝ):ℂ) *
                 (eC ((n:ℝ)*θ r)*eC (-((n:ℝ)*θ s)))):=by ring
           _ = c r*starRingEnd ℂ (c s)*(((triWeight N n*sN D n:ℝ):ℂ) *
                 eC ((n:ℝ)*(θ r - θ s))):=by rw [he]
     _ = ∑ r∈S,∑ n∈Icc 0 (3*N),∑ s∈S,
           c r*starRingEnd ℂ (c s)*(((triWeight N n*sN D n:ℝ):ℂ)*eC ((n:ℝ)*(θ r - θ s))) :=
         sum_comm
     _ = ∑ r∈S,∑ s∈S,∑ n∈Icc 0 (3*N),
           c r*starRingEnd ℂ (c s)*(((triWeight N n*sN D n:ℝ):ℂ)*eC ((n:ℝ)*(θ r - θ s))) :=
         scong rfl fun _ _=>sum_comm
     _ = ∑ r∈S,∑ s∈S,c r*starRingEnd ℂ (c s)*nHT D N (θ r - θ s):=by
         refine scong rfl fun r _=>scong rfl fun s _=>?_
         unfold nHT;rw [← mul_sum]
  have hre:=congrArg Complex.re hC
  simp only [Complex.ofReal_re] at hre
  have hle : ∑ n∈Icc 0 (3*N),
     triWeight N n*sN D n*‖∑ r∈S,c r*eC ((n:ℝ)*θ r)‖^2 ≤
    ∑ r∈S,∑ s∈S,‖nHT D N (θ r - θ s)‖:=by
   rw [hre]
   calc (∑ r∈S,∑ s∈S,c r*starRingEnd ℂ (c s)*nHT D N (θ r - θ s)).re
       ≤ ‖∑ r∈S,∑ s∈S,c r*starRingEnd ℂ (c s)*nHT D N (θ r - θ s)‖:=Complex.re_le_norm _
     _ ≤ ∑ r∈S,‖∑ s∈S,c r*starRingEnd ℂ (c s)*nHT D N (θ r - θ s)‖:=norm_sum_le _ _
     _ ≤ ∑ r∈S,∑ s∈S,‖c r*starRingEnd ℂ (c s)*nHT D N (θ r - θ s)‖ :=
         sls fun _ _=>norm_sum_le _ _
     _ = ∑ r∈S,∑ s∈S,‖nHT D N (θ r - θ s)‖:=by
         refine scong rfl fun r hr=>scong rfl fun s hs=>?_
         rw [norm_mul,norm_mul,RCLike.norm_conj,hc_norm r hr,hc_norm s hs,one_mul,one_mul]
  calc (1/(N:ℝ))*∑ n∈Icc 0 (3*N),
        triWeight N n*sN D n*‖∑ r∈S,c r*eC ((n:ℝ)*θ r)‖^2
      ≤ (1/(N:ℝ))*∑ r∈S,∑ s∈S,‖nHT D N (θ r - θ s)‖ :=
        mlml hle (by positivity)
    _ = ∑ r∈S,∑ s∈S,‖nHT D N (θ r - θ s)‖/(N:ℝ):=by
        rw [mul_sum]
        refine scong rfl fun r _=>?_
        rw [mul_sum]
        refine scong rfl fun s _=>by ring
 have h4 : (Q.card:ℝ)*sG D/(N:ℝ)≤ 4:=(div_le_iff₀ hNpos).mpr hQG
 refine hsq.trans (mlm h4 hexp ?_ (by norm_num))
 exact mnn (by positivity) (snn fun n _ =>
  mnn (mnn (triWeight_nonneg N n) (sN_nn D n (by omega))) (sq_nonneg _))
lemma bg_lvl {ι : Type*} (N:ℕ) (hN : bN0≤ N)
  (Q : Finset ℕ) (hQsub : Q⊆Icc N (2*N))
  (hsift : ∀ q∈Q,∀ p∈q.primeFactors,sieveD N< p)
  (S : Finset ι) (θ : ι→ℝ)
  (hsep : ∀ r∈S,∀ s∈S,r≠s→1/(N:ℝ)≤ dI (θ r - θ s))
  (lam:ℝ) (hlam : 0< lam)
  (hS : ∀ r∈S,lam≤ ‖((sG (sieveD N)/(N:ℝ):ℝ):ℂ)*∑ q∈Q,eC ((q:ℝ)*θ r)‖) :
  (S.card:ℝ)≤ bourgainClvl*lam^(-(12:ℝ)/5):=by
 by_cases hS0 : S.card=0
 ·
  rw [hS0,Nat.cast_zero]
  exact mnn bourgainClvl_pos.le (rpnn hlam.le _)
 have hSpos : 0< S.card:=Nat.pos_of_ne_zero hS0
 have hSR_pos : (0:ℝ)< S.card:=by positivity
 have hN80 : 2^80≤ N:=bN0_ge.trans hN
 have hNpos : (0:ℝ)< N:=by positivity
 have hNge1 : (1:ℝ)≤ N:=by exact_mod_cast (by omega : 1≤ N)
 set D:=sieveD N
 obtain ⟨hD2,_,_,_,hG_le⟩:=sD_bd N hN80
 have hGpos : 0< sG D:=sG_pos D (by omega)
 have hQG:=csG_le N hN Q hQsub hsift
 obtain ⟨r0,hr0⟩:=card_pos.mp hSpos
 have hlam_le4 : lam≤ 4:=by
  have hr:=hS r0 hr0
  rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos (div_pos hGpos hNpos)] at hr
  have htri : ‖∑ q∈Q,eC ((q:ℝ)*θ r0)‖≤ Q.card:=by
   calc _ ≤ ∑ _q∈Q,‖eC ((_:ℝ)*θ r0)‖:=norm_sum_le _ _
     _ = Q.card:=by simp [neC]
  calc lam≤ (sG D/(N:ℝ))*‖∑ q∈Q,eC ((q:ℝ)*θ r0)‖:=hr
    _ ≤ (sG D/(N:ℝ))*Q.card:=mlml htri (by positivity)
    _ = ((Q.card:ℝ)*sG D)/(N:ℝ):=by ring
    _ ≤ (4*(N:ℝ))/(N:ℝ):=dldr hQG hNpos.le
    _ = 4:=by field_simp
 have hlogN_pos : 0< log N:=log_pos (by exact_mod_cast (by omega : 1< N))
 by_cases hcase1 : lam≤ (log N)^(-10:ℝ)
 ·
  let a : ℕ→ℂ:=fun n=>if n∈Q then ((sG D/(N:ℝ):ℝ):ℂ) else 0
  have hls:=ls_prim S θ a N N (by omega) (by omega) hsep
  have ha_sum : ∀ r∈S,∑ n∈Icc N (2*N),a n*eC ((n:ℝ)*θ r) =
    ((sG D/(N:ℝ):ℝ):ℂ)*∑ q∈Q,eC ((q:ℝ)*θ r):=fun r _=>by
   simp only [a,ite_mul,zero_mul,← sum_filter]
   have hfeq : (Icc N (2*N)).filter (fun n=>n∈Q)=Q:=by ext n;simp only [mem_filter];exact ⟨fun h=>h.2,fun h=>⟨hQsub h,h⟩⟩
   rw [hfeq,mul_sum]
  have ha_l2 : ∑ n∈Icc N (2*N),‖a n‖^2=(Q.card:ℝ)*(sG D/(N:ℝ))^2:=by
   have hterm : ∀ n∈Icc N (2*N),‖a n‖^2=if n∈Q then (sG D/(N:ℝ))^2 else 0:=fun n _=>by
    simp only [a];split_ifs
    · rw [norm_real,Real.norm_eq_abs,abs_of_pos (div_pos hGpos hNpos)]
    · simp
   rw [scong rfl hterm,← sum_filter]
   have hfeq : (Icc N (2*N)).filter (fun n=>n∈Q)=Q:=by ext n;simp only [mem_filter];exact ⟨fun h=>h.2,fun h=>⟨hQsub h,h⟩⟩
   rw [hfeq,sum_const,nsmul_eq_mul]
  have hlhs : (S.card:ℝ)*lam^2≤ ∑ r∈S,‖∑ n∈Icc N (2*N),a n*eC ((n:ℝ)*θ r)‖^2:=by
   rw [← nsmul_eq_mul,← sum_const]
   refine sls fun r hr=>?_
   rw [ha_sum r hr]
   exact sq_le_sq' (by linarith [nrmnn (((sG D/(N:ℝ):ℝ):ℂ)*∑ q∈Q,eC ((q:ℝ)*θ r))]) (hS r hr)
  have hRlam2 : (S.card:ℝ)*lam^2≤ 48*exp 11*log N:=by
   calc (S.card:ℝ)*lam^2
       ≤ (4*(N:ℝ)+8*(N:ℝ))*((Q.card:ℝ)*(sG D/(N:ℝ))^2):=by rw [← ha_l2];exact hlhs.trans hls
     _ = 12*((Q.card:ℝ)*sG D/(N:ℝ))*sG D:=by
         have hNne:=hNpos.ne';field_simp;ring
     _ ≤ 12*4*(exp 11*log N):=by
         have hdiv : (Q.card:ℝ)*sG D/(N:ℝ)≤ 4:=(div_le_iff₀ hNpos).mpr hQG
         exact mlm (mlml hdiv (by norm_num)) hG_le hGpos.le (by norm_num)
     _ = 48*exp 11*log N:=by ring
  have hlog_lam : log N≤ lam^(-(1:ℝ)/10):=by
   have h1 : lam^((1:ℝ)/10)≤ ((log N)^(-10:ℝ))^((1:ℝ)/10) :=
    rple hlam.le hcase1 (by norm_num)
   rw [← rpow_mul hlogN_pos.le] at h1
   norm_num at h1
   rw [rpow_neg_one] at h1
   have hpow_eq : lam^(-(1:ℝ)/10)=1/lam^((1:ℝ)/10):=by rw [neg_div,rpow_neg hlam.le,← one_div]
   rw [hpow_eq,le_div_iff₀ (rppos hlam _)]
   calc log N*lam^((1:ℝ)/10)≤ log N*(log N)⁻¹ :=
         mlml h1 hlogN_pos.le
     _ = 1:=mul_inv_cancel₀ hlogN_pos.ne'
  have hlam_pow : lam^(-(21:ℝ)/10)≤ 4*lam^(-(12:ℝ)/5):=by
   have hle1 : (lam/4)^((3:ℝ)/10)≤ 1 :=
    Real.rpow_le_one (by positivity) ((div_le_one (by norm_num)).mpr hlam_le4) (by norm_num)
   have h4 : (4:ℝ)^((3:ℝ)/10)≤ 4:=by
    calc (4:ℝ)^((3:ℝ)/10)≤ (4:ℝ)^(1:ℝ):=rplex (by norm_num) (by norm_num)
      _ = 4:=rpow_one 4
   have hsplit : lam^((3:ℝ)/10)≤ 4:=by
    rw [div_rpow hlam.le (by norm_num)] at hle1
    have:=(div_le_one (rppos (by norm_num : (0:ℝ)< 4) _)).mp hle1
    linarith
   calc lam^(-(21:ℝ)/10)=lam^((3:ℝ)/10)*lam^(-(12:ℝ)/5):=by
         rw [← rpow_add hlam];congr 1;norm_num
     _ ≤ 4*lam^(-(12:ℝ)/5):=mlmr hsplit (rpnn hlam.le _)
  have hR : (S.card:ℝ)≤ 48*exp 11*lam^(-(21:ℝ)/10):=by
   have hlam2_eq : (lam^2)⁻¹=lam^(-2:ℝ):=by rw [← rpow_natCast,← rpow_neg hlam.le];norm_num
   calc (S.card:ℝ)=((S.card:ℝ)*lam^2)*(lam^2)⁻¹:=by field_simp
     _ ≤ (48*exp 11*log N)*(lam^2)⁻¹:=mlmr hRlam2 (by positivity)
     _ ≤ (48*exp 11*lam^(-(1:ℝ)/10))*lam^(-2:ℝ):=by
         rw [hlam2_eq]
         exact mlmr (mlml hlog_lam (by positivity)) (rpnn hlam.le _)
     _ = 48*exp 11*(lam^(-(1:ℝ)/10)*lam^(-2:ℝ)):=by ring
     _ = 48*exp 11*lam^(-(21:ℝ)/10):=by rw [← rpow_add hlam];congr 2;norm_num
  calc (S.card:ℝ)≤ 48*exp 11*lam^(-(21:ℝ)/10):=hR
    _ ≤ 48*exp 11*(4*lam^(-(12:ℝ)/5)):=mlml hlam_pow (by positivity)
    _ = (48*exp 11*4)*lam^(-(12:ℝ)/5):=by ring
    _ ≤ bourgainClvl*lam^(-(12:ℝ)/5) :=
        mlmr (le_max_left _ _) (rpnn hlam.le _)
 ·
  push Not at hcase1
  have hcs_nu : ((S.card:ℝ)*lam)^2≤ 4*∑ r∈S,∑ s∈S,‖nHT D N (θ r - θ s)‖/(N:ℝ) :=
   bg_cs N D (by omega) hD2 Q hQsub hsift hQG S θ lam hlam hS
  set Q₁:=Nat.ceil ((5760000:ℝ)/lam^4)
  have hQ₁_ge_val : (5760000:ℝ)/lam^4≤ Q₁:=Nat.le_ceil _
  have hQ₁_ge2 : 2≤ Q₁:=by
   have hlam4 : lam^4≤ 256:=by
    calc lam^4≤ 4^4:=plpl hlam.le hlam_le4 4
      _ = 256:=by norm_num
   have hbig : (2:ℝ)≤ (5760000:ℝ)/lam^4:=by rw [le_div_iff₀ (pow_pos hlam 4)];linarith
   exact_mod_cast hbig.trans hQ₁_ge_val
  have hQ₁_le : (Q₁:ℝ)≤ 5760256/lam^4:=by
   have hlt : (Q₁:ℝ)< (5760000:ℝ)/lam^4+1:=Nat.ceil_lt_add_one (by positivity)
   have hlam4 : lam^4≤ 256:=by
    calc lam^4≤ 4^4:=plpl hlam.le hlam_le4 4
      _ = 256:=by norm_num
   have h1 : (1:ℝ)≤ 256/lam^4:=(le_div_iff₀ (pow_pos hlam 4)).mpr (by linarith)
   have hadd : (5760000:ℝ)/lam^4+256/lam^4=5760256/lam^4:=by ring
   linarith
  have hlam_inv_log : lam⁻¹≤ (log N)^(10:ℕ):=by
   have h1 : (log N)^(-10:ℝ)=((log N)^(10:ℕ))⁻¹:=by rw [← rpow_natCast,← rpow_neg hlogN_pos.le];norm_num
   rw [h1] at hcase1
   have hpos1 : 0< ((log N)^(10:ℕ))⁻¹:=inv_pos.mpr (pow_pos hlogN_pos 10)
   have:=inv_anti₀ hpos1 hcase1.le
   rwa [inv_inv] at this
  have hQ₁_le_log : (Q₁:ℝ)≤ 5760256*(log N)^(40:ℕ):=by
   calc (Q₁:ℝ)≤ 5760256/lam^4:=hQ₁_le
     _ = 5760256*(lam⁻¹)^4:=by rw [inv_pow,div_eq_mul_inv]
     _ ≤ 5760256*((log N)^(10:ℕ))^4 :=
         mlml (plpl (by positivity) hlam_inv_log 4) (by norm_num)
     _ = 5760256*(log N)^(40:ℕ):=by ring
  have hsum_all : ∑ r∈S,∑ s∈S,‖nHT D N (θ r - θ s)‖/(N:ℝ) ≤
    144*(4*wQ Q₁ 0/(N:ℝ)*(S.card:ℝ)^2 +
     96*(S.card:ℝ)^((9:ℝ)/8)*(exp 11*log Q₁)^((7^8:ℝ)/8)) +
    (S.card:ℝ)^2*(75/sqrt Q₁+(N:ℝ)^(-(1:ℝ)/6)):=by
   set C_err:ℝ:= 75/sqrt Q₁+(N:ℝ)^(-(1:ℝ)/6)
   have hpt : ∑ r∈S,∑ s∈S,‖nHT D N (θ r - θ s)‖/(N:ℝ) ≤
     ∑ r∈S,∑ s∈S,(144*∑ j∈range (zzC 2 N+2),
       (4:ℝ)⁻¹^j*bourgainPsi Q₁ (max 1 (N/2^j)) (θ r - θ s)+C_err) :=
    sls fun r _=>sls fun s _=>by
     simpa only [D,C_err,add_assoc] using norm_nuHatTri_div_le_bourgain N Q₁ hN hQ₁_ge2 (θ r - θ s)
   refine hpt.trans ?_
   simp_rw [sum_add_distrib]
   have hconst_sum : ∑ _r∈S,∑ _s∈S,C_err=(S.card:ℝ)^2*C_err:=by simp [sum_const,nsmul_eq_mul];ring
   rw [hconst_sum]
   refine ala ?_ le_rfl
   have hswap : ∑ r∈S,∑ s∈S,144*∑ j∈range (zzC 2 N+2),
      (4:ℝ)⁻¹^j*bourgainPsi Q₁ (max 1 (N/2^j)) (θ r - θ s) =
     144*∑ j∈range (zzC 2 N+2),(4:ℝ)⁻¹^j *
      ∑ r∈S,∑ s∈S,bourgainPsi Q₁ (max 1 (N/2^j)) (θ r - θ s):=by
    simp_rw [← mul_sum]
    congr 1
    calc ∑ r∈S,∑ s∈S,∑ j∈range (zzC 2 N+2),
          (4:ℝ)⁻¹^j*bourgainPsi Q₁ (max 1 (N/2^j)) (θ r - θ s)
        = ∑ r∈S,∑ j∈range (zzC 2 N+2),∑ s∈S,
          (4:ℝ)⁻¹^j*bourgainPsi Q₁ (max 1 (N/2^j)) (θ r - θ s) :=
          scong rfl fun _ _=>sum_comm
      _ = ∑ j∈range (zzC 2 N+2),∑ r∈S,∑ s∈S,
          (4:ℝ)⁻¹^j*bourgainPsi Q₁ (max 1 (N/2^j)) (θ r - θ s):=sum_comm
      _ = _:=by
          refine scong rfl fun j _=>?_
          simp_rw [← mul_sum]
   rw [hswap]
   refine mlml ?_ (by norm_num)
   have hgeom2 : ∑ j∈range (zzC 2 N+2),((2:ℝ)⁻¹)^j≤ 2:=by
    rw [geom_sum_eq (by norm_num : (2:ℝ)⁻¹≠1)]
    have hnn : (0:ℝ)≤ ((2:ℝ)⁻¹)^(zzC 2 N+2):=by positivity
    have hnum : (((2:ℝ)⁻¹)^(zzC 2 N+2) - 1)/((2:ℝ)⁻¹ - 1) =
      2*(1 - ((2:ℝ)⁻¹)^(zzC 2 N+2)):=by ring
    linarith only [hnn,hnum]
   have hterm_j : ∀ j∈range (zzC 2 N+2),
     (4:ℝ)⁻¹^j*∑ r∈S,∑ s∈S,bourgainPsi Q₁ (max 1 (N/2^j)) (θ r - θ s) ≤
     ((2:ℝ)⁻¹)^j*(2*wQ Q₁ 0/(N:ℝ)*(S.card:ℝ)^2 +
      48*(S.card:ℝ)^((9:ℝ)/8)*(exp 11*log Q₁)^((7^8:ℝ)/8)):=by
    intro j _
    set M:=max 1 (N/2^j)
    have hM1 : 1≤ M:=le_max_left _ _
    have hMN : M≤ N:=max_le (by omega) (Nat.div_le_self N _)
    have hpsi:=bg_psi_le S θ N M Q₁ hM1 hMN hQ₁_ge2 hsep
    have hNM : (N:ℝ)/(M:ℝ)≤ 2*(2:ℝ)^j:=div_max_one_div_pow_two_le N j (by omega)
    have hpart1 : (4:ℝ)⁻¹^j*(wQ Q₁ 0/(M:ℝ))≤ ((2:ℝ)⁻¹)^j*(2*wQ Q₁ 0/(N:ℝ)):=by
     have h1M : 1/(M:ℝ)≤ 2*(2:ℝ)^j/(N:ℝ):=by
      rw [div_le_div_iff₀ (by positivity) hNpos,one_mul]
      exact (div_le_iff₀ (by positivity)).mp hNM
     have h42 : (4:ℝ)⁻¹^j*(2:ℝ)^j=((2:ℝ)⁻¹)^j:=by rw [← mul_pow];congr 1;norm_num
     calc (4:ℝ)⁻¹^j*(wQ Q₁ 0/(M:ℝ))
         = (4:ℝ)⁻¹^j*wQ Q₁ 0*(1/(M:ℝ)):=by ring
       _ ≤ (4:ℝ)⁻¹^j*wQ Q₁ 0*(2*(2:ℝ)^j/(N:ℝ)) :=
           mlml h1M (mnn (by positivity) (wQ_nonneg _ _))
       _ = ((4:ℝ)⁻¹^j*(2:ℝ)^j)*(2*wQ Q₁ 0/(N:ℝ)):=by ring
       _ = ((2:ℝ)⁻¹)^j*(2*wQ Q₁ 0/(N:ℝ)):=by rw [h42]
    have hpart2 : (4:ℝ)⁻¹^j*(2*(12*(N:ℝ)/(M:ℝ))^((7:ℝ)/8))≤ ((2:ℝ)⁻¹)^j*48:=by
     have h12 : (12*(N:ℝ)/(M:ℝ))^((7:ℝ)/8)≤ (24:ℝ)*(2:ℝ)^j:=by
      calc (12*(N:ℝ)/(M:ℝ))^((7:ℝ)/8)
          = (12*((N:ℝ)/(M:ℝ)))^((7:ℝ)/8):=by ring_nf
        _ ≤ (24*(2:ℝ)^j)^((7:ℝ)/8) :=
            rple (by positivity) (by linarith) (by norm_num)
        _ ≤ (24*(2:ℝ)^j)^(1:ℝ) :=
            rplex (by
              have : (1:ℝ)≤ (2:ℝ)^j:=one_le_pow₀ (by norm_num)
              linarith) (by norm_num)
        _ = 24*(2:ℝ)^j:=rpow_one _
     have h42 : (4:ℝ)⁻¹^j*(2:ℝ)^j=((2:ℝ)⁻¹)^j:=by rw [← mul_pow];congr 1;norm_num
     calc (4:ℝ)⁻¹^j*(2*(12*(N:ℝ)/(M:ℝ))^((7:ℝ)/8))
         ≤ (4:ℝ)⁻¹^j*(2*(24*(2:ℝ)^j)) :=
           mlml (mlml h12 (by norm_num)) (by positivity)
       _ = ((4:ℝ)⁻¹^j*(2:ℝ)^j)*48:=by ring
       _ = ((2:ℝ)⁻¹)^j*48:=by rw [h42]
    have hlogQ₁_nn : 0≤ log Q₁:=log_nonneg (by exact_mod_cast (by omega : 1≤ Q₁))
    have hE_nn : 0≤ (S.card:ℝ)^((9:ℝ)/8)*(exp 11*log Q₁)^((7^8:ℝ)/8) :=
     mnn (rpnn (ncnn _) _) (rpnn (mnn (exp_pos 11).le hlogQ₁_nn) _)
    calc (4:ℝ)⁻¹^j*∑ r∈S,∑ s∈S,bourgainPsi Q₁ M (θ r - θ s)
        ≤ (4:ℝ)⁻¹^j*((wQ Q₁ 0/(M:ℝ))*(S.card:ℝ)^2 +
            2*(12*(N:ℝ)/(M:ℝ))^((7:ℝ)/8)*(S.card:ℝ)^((9:ℝ)/8) *
              (exp 11*log Q₁)^((7^8:ℝ)/8)) :=
          mlml hpsi (by positivity)
      _ = ((4:ℝ)⁻¹^j*(wQ Q₁ 0/(M:ℝ)))*(S.card:ℝ)^2 +
          ((4:ℝ)⁻¹^j*(2*(12*(N:ℝ)/(M:ℝ))^((7:ℝ)/8))) *
            ((S.card:ℝ)^((9:ℝ)/8)*(exp 11*log Q₁)^((7^8:ℝ)/8)):=by ring
      _ ≤ (((2:ℝ)⁻¹)^j*(2*wQ Q₁ 0/(N:ℝ)))*(S.card:ℝ)^2 +
          (((2:ℝ)⁻¹)^j*48) *
            ((S.card:ℝ)^((9:ℝ)/8)*(exp 11*log Q₁)^((7^8:ℝ)/8)) :=
          ala (mlmr hpart1 (sq_nonneg _))
            (mlmr hpart2 hE_nn)
      _ = _:=by ring
   calc ∑ j∈range (zzC 2 N+2),
         (4:ℝ)⁻¹^j*∑ r∈S,∑ s∈S,bourgainPsi Q₁ (max 1 (N/2^j)) (θ r - θ s)
       ≤ ∑ j∈range (zzC 2 N+2),
           ((2:ℝ)⁻¹)^j*(2*wQ Q₁ 0/(N:ℝ)*(S.card:ℝ)^2 +
             48*(S.card:ℝ)^((9:ℝ)/8)*(exp 11*log Q₁)^((7^8:ℝ)/8)) :=
         sls hterm_j
     _ = (∑ j∈range (zzC 2 N+2),((2:ℝ)⁻¹)^j) *
           (2*wQ Q₁ 0/(N:ℝ)*(S.card:ℝ)^2 +
             48*(S.card:ℝ)^((9:ℝ)/8)*(exp 11*log Q₁)^((7^8:ℝ)/8)) :=
         (sum_mul _ _ _).symm
     _ ≤ 2*(2*wQ Q₁ 0/(N:ℝ)*(S.card:ℝ)^2 +
           48*(S.card:ℝ)^((9:ℝ)/8)*(exp 11*log Q₁)^((7^8:ℝ)/8)):=by
         refine mlmr hgeom2 ?_
         have hlogQ₁_nn : 0≤ log Q₁:=log_nonneg (by exact_mod_cast (by omega : 1≤ Q₁))
         exact add_nonneg (mnn (dnn (mnn (by norm_num) (wQ_nonneg _ _)) hNpos.le) (sq_nonneg _))
           (mnn (mnn (by norm_num) (rpnn (ncnn _) _))
             (rpnn (mnn (exp_pos 11).le hlogQ₁_nn) _))
     _ = 4*wQ Q₁ 0/(N:ℝ)*(S.card:ℝ)^2 +
           96*(S.card:ℝ)^((9:ℝ)/8)*(exp 11*log Q₁)^((7^8:ℝ)/8):=by ring
  have herr1 : 4*(75/sqrt Q₁)≤ lam^2/8:=by
   have hsqQ : 2400/lam^2≤ sqrt Q₁:=by
    calc 2400/lam^2=sqrt ((2400/lam^2)^2):=(Real.sqrt_sq (by positivity)).symm
      _ = sqrt ((5760000:ℝ)/lam^4):=by congr 1;ring
      _ ≤ sqrt Q₁:=Real.sqrt_le_sqrt hQ₁_ge_val
   calc 4*(75/sqrt Q₁)=300/sqrt Q₁:=by ring
     _ ≤ 300/(2400/lam^2):=dldl (by norm_num) (by positivity) hsqQ
     _ = lam^2/8:=by field_simp;ring
  have herr2 : 4*(N:ℝ)^(-(1:ℝ)/6)≤ lam^2/8:=by
   have hlog20 : (log N)^(20:ℕ)≤ (200:ℝ)^(20:ℕ)*(N:ℝ)^((1:ℝ)/10):=by
    have hl:=rlog_rp hNge1 (by norm_num : (0:ℝ)< 1/200)
    have hNp : ((N:ℝ)^((1:ℝ)/200))^(20:ℕ)=(N:ℝ)^((1:ℝ)/10):=by rw [← rpow_natCast,← rpow_mul hNpos.le];norm_num
    calc (log N)^(20:ℕ)≤ ((N:ℝ)^((1:ℝ)/200)/(1/200))^(20:ℕ) :=
          plpl hlogN_pos.le hl 20
      _ = (200:ℝ)^(20:ℕ)*((N:ℝ)^((1:ℝ)/200))^(20:ℕ):=by ring
      _ = (200:ℝ)^(20:ℕ)*(N:ℝ)^((1:ℝ)/10):=by rw [hNp]
   have hN15 : (32:ℝ)*(200:ℝ)^(20:ℕ)≤ (N:ℝ)^((1:ℝ)/15):=by
    set K:ℝ:= (32:ℝ)*(200:ℝ)^(20:ℕ)
    have hceil : K^(15:ℕ)≤ (N:ℝ):=by
     have h1 : Nat.ceil (K^(15:ℕ))≤ N :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hN
     exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    calc K=(K^(15:ℕ))^((1:ℝ)/15):=by
          rw [← rpow_natCast,← rpow_mul (by positivity)];norm_num
      _ ≤ (N:ℝ)^((1:ℝ)/15):=rple (by positivity) hceil (by norm_num)
   have h32 : 32*(log N)^(20:ℕ)≤ (N:ℝ)^((1:ℝ)/6):=by
    calc 32*(log N)^(20:ℕ)≤ (32*(200:ℝ)^(20:ℕ))*(N:ℝ)^((1:ℝ)/10):=by linarith
      _ ≤ (N:ℝ)^((1:ℝ)/15)*(N:ℝ)^((1:ℝ)/10):=mlmr hN15 (by positivity)
      _ = (N:ℝ)^((1:ℝ)/6):=by rw [← rpow_add hNpos];norm_num
   have hlam2_ge : ((log N)^(20:ℕ))⁻¹≤ lam^2:=by
    have hinv2 : (lam^2)⁻¹≤ (log N)^(20:ℕ):=by
     calc (lam^2)⁻¹=(lam⁻¹)^2:=(inv_pow lam 2).symm
       _ ≤ ((log N)^(10:ℕ))^2:=plpl (by positivity) hlam_inv_log 2
       _ = (log N)^(20:ℕ):=by ring
    have:=inv_anti₀ (inv_pos.mpr (pow_pos hlam 2)) hinv2
    rwa [inv_inv] at this
   have hdiv : (N:ℝ)^(-(1:ℝ)/6)=((N:ℝ)^((1:ℝ)/6))⁻¹:=by rw [neg_div,rpow_neg hNpos.le]
   rw [hdiv]
   calc 4*((N:ℝ)^((1:ℝ)/6))⁻¹≤ 4*(32*(log N)^(20:ℕ))⁻¹ :=
         mlml (inv_anti₀ (by positivity) h32) (by norm_num)
     _ = ((log N)^(20:ℕ))⁻¹/8:=by ring
     _ ≤ lam^2/8:=dldr hlam2_ge (by norm_num)
  have herr3 : 4*(144*(4*wQ Q₁ 0/(N:ℝ)))≤ lam^2/8:=by
   have hlog100 : (log N)^(100:ℕ)≤ (200:ℝ)^(100:ℕ)*(N:ℝ)^((1:ℝ)/2):=by
    have hl:=rlog_rp hNge1 (by norm_num : (0:ℝ)< 1/200)
    have hNp : ((N:ℝ)^((1:ℝ)/200))^(100:ℕ)=(N:ℝ)^((1:ℝ)/2):=by rw [← rpow_natCast,← rpow_mul hNpos.le];norm_num
    calc (log N)^(100:ℕ)≤ ((N:ℝ)^((1:ℝ)/200)/(1/200))^(100:ℕ) :=
          plpl hlogN_pos.le hl 100
      _ = (200:ℝ)^(100:ℕ)*((N:ℝ)^((1:ℝ)/200))^(100:ℕ):=by ring
      _ = (200:ℝ)^(100:ℕ)*(N:ℝ)^((1:ℝ)/2):=by rw [hNp]
   have hN12 : (100000:ℝ)*(5760256:ℝ)^(2:ℕ)*(200:ℝ)^(100:ℕ)≤ (N:ℝ)^((1:ℝ)/2):=by
    set K:ℝ:= (100000:ℝ)*(5760256:ℝ)^(2:ℕ)*(200:ℝ)^(100:ℕ)
    have hceil : K^(2:ℕ)≤ (N:ℝ):=by
     have h1 : Nat.ceil (K^(2:ℕ))≤ N :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hN
     exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    calc K=(K^(2:ℕ))^((1:ℝ)/2):=by
          rw [← rpow_natCast,← rpow_mul (by positivity)];norm_num
      _ ≤ (N:ℝ)^((1:ℝ)/2):=rple (by positivity) hceil (by norm_num)
   have hbigN : 100000*(5760256:ℝ)^2*(log N)^(100:ℕ)≤ (N:ℝ):=by
    calc 100000*(5760256:ℝ)^2*(log N)^(100:ℕ)
        ≤ (100000*(5760256:ℝ)^2*(200:ℝ)^(100:ℕ))*(N:ℝ)^((1:ℝ)/2):=by
          have:=mlml hlog100 (show (0:ℝ)≤ 100000*(5760256:ℝ)^2 by positivity)
          linarith
      _ ≤ (N:ℝ)^((1:ℝ)/2)*(N:ℝ)^((1:ℝ)/2):=mlmr hN12 (by positivity)
      _ = (N:ℝ):=by rw [← rpow_add hNpos];norm_num
   have hlam2_ge : ((log N)^(20:ℕ))⁻¹≤ lam^2:=by
    have hinv2 : (lam^2)⁻¹≤ (log N)^(20:ℕ):=by
     calc (lam^2)⁻¹=(lam⁻¹)^2:=(inv_pow lam 2).symm
       _ ≤ ((log N)^(10:ℕ))^2:=plpl (by positivity) hlam_inv_log 2
       _ = (log N)^(20:ℕ):=by ring
    have:=inv_anti₀ (inv_pos.mpr (pow_pos hlam 2)) hinv2
    rwa [inv_inv] at this
   have hQ₁sq : (Q₁:ℝ)^2≤ (5760256:ℝ)^2*(log N)^(80:ℕ):=by
    calc (Q₁:ℝ)^2≤ (5760256*(log N)^(40:ℕ))^2:=plpl (by positivity) hQ₁_le_log 2
      _ = (5760256:ℝ)^2*(log N)^(80:ℕ):=by ring
   calc 4*(144*(4*wQ Q₁ 0/(N:ℝ)))
       ≤ 4*(144*(4*(5*(Q₁:ℝ)^2)/(N:ℝ))):=by gcongr;exact wQ_zero_le Q₁
     _ = 11520*(Q₁:ℝ)^2/(N:ℝ):=by ring
     _ ≤ 11520*((5760256:ℝ)^2*(log N)^(80:ℕ))/(N:ℝ):=by gcongr
     _ ≤ (100000/8)*(5760256:ℝ)^2*(log N)^(80:ℕ)/(N:ℝ):=by
         have hnn : (0:ℝ)≤ (5760256:ℝ)^2*(log N)^(80:ℕ)/(N:ℝ):=by positivity
         have h1 : 11520*((5760256:ℝ)^2*(log N)^(80:ℕ))/(N:ℝ) =
             11520*((5760256:ℝ)^2*(log N)^(80:ℕ)/(N:ℝ)):=by ring
         have h2 : (100000/8)*(5760256:ℝ)^2*(log N)^(80:ℕ)/(N:ℝ) =
             (100000/8)*((5760256:ℝ)^2*(log N)^(80:ℕ)/(N:ℝ)):=by ring
         rw [h1,h2];nlinarith
     _ ≤ ((log N)^(20:ℕ))⁻¹/8:=by
         rw [div_le_div_iff₀ hNpos (by norm_num)]
         have h80_20 : (log N)^(80:ℕ)*(log N)^(20:ℕ)=(log N)^(100:ℕ):=by ring
         have hne : (log N)^(20:ℕ)≠0:=(pow_pos hlogN_pos 20).ne'
         have hmul : 100000*(5760256:ℝ)^2*(log N)^(80:ℕ)*(log N)^(20:ℕ)≤ (N:ℝ):=by rw [mul_assoc,h80_20];exact hbigN
         calc 100000/8*(5760256:ℝ)^2*(log N)^(80:ℕ)*8
             = 100000*(5760256:ℝ)^2*(log N)^(80:ℕ):=by ring
           _ ≤ (N:ℝ)/(log N)^(20:ℕ):=(le_div_iff₀ (pow_pos hlogN_pos 20)).mpr hmul
           _ = ((log N)^(20:ℕ))⁻¹*(N:ℝ):=by rw [div_eq_mul_inv,mul_comm]
     _ ≤ lam^2/8:=dldr hlam2_ge (by norm_num)
  have hmain_R : (S.card:ℝ)^2*lam^2 ≤
    110592*(S.card:ℝ)^((9:ℝ)/8)*(exp 11*log Q₁)^((7^8:ℝ)/8):=by
   have hcomb:=hcs_nu.trans (mlml hsum_all (by norm_num))
   have hsq_eq : ((S.card:ℝ)*lam)^2=(S.card:ℝ)^2*lam^2:=by ring
   rw [hsq_eq] at hcomb
   have herr_sum : 4*(144*(4*wQ Q₁ 0/(N:ℝ)))+4*(75/sqrt Q₁)+4*(N:ℝ)^(-(1:ℝ)/6) ≤
     (1/2)*lam^2:=by linarith only [herr1,herr2,herr3,sq_nonneg lam]
   have herr_R : (S.card:ℝ)^2*(4*(144*(4*wQ Q₁ 0/(N:ℝ)))+4*(75/sqrt Q₁)+4*(N:ℝ)^(-(1:ℝ)/6)) ≤
     (1/2)*((S.card:ℝ)^2*lam^2):=by
    have h1:=mlml herr_sum (sq_nonneg (S.card:ℝ))
    linarith only [h1]
   linarith only [hcomb,herr_R]
  exact bg_lvlf (S.card:ℝ) lam Q₁ hSR_pos hlam hlam_le4 hQ₁_ge2 hQ₁_le hmain_R
noncomputable def bCr:ℝ:=
 bourgainClvl*16/(1 - (2:ℝ)^(-(1:ℝ)/10))
lemma bCr_pos : 0< bCr:=by
 unfold bCr
 have hlt : (2:ℝ)^(-(1:ℝ)/10)< 1:=by
  calc (2:ℝ)^(-(1:ℝ)/10)< (2:ℝ)^(0:ℝ):=Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
    _ = 1:=Real.rpow_zero 2
 exact div_pos (mul_pos bourgainClvl_pos (by norm_num)) (by linarith)
lemma bg_rest {ι : Type*} (N:ℕ) (hN : bN0≤ N)
  (Q : Finset ℕ) (hQsub : Q⊆Icc N (2*N))
  (hsift : ∀ q∈Q,∀ p∈q.primeFactors,sieveD N< p)
  (S : Finset ι) (θ : ι→ℝ)
  (hsep : ∀ r∈S,∀ s∈S,r≠s→1/(N:ℝ)≤ dI (θ r - θ s)) :
  ∑ r∈S,‖((sG (sieveD N)/(N:ℝ):ℝ):ℂ)*∑ q∈Q,eC ((q:ℝ)*θ r)‖^((5:ℝ)/2) ≤
   bCr:=by
 have hN80 : 2^80≤ N:=bN0_ge.trans hN
 have hNpos : (0:ℝ)< N:=by positivity
 set D:=sieveD N
 obtain ⟨hD2,_,_,_,_⟩:=sD_bd N hN80
 have hGpos : 0< sG D:=sG_pos D (by omega)
 have hQG:=csG_le N hN Q hQsub hsift
 let x : ι→ℝ:=fun r=>‖((sG D/(N:ℝ):ℝ):ℂ)*∑ q∈Q,eC ((q:ℝ)*θ r)‖
 have hx_le4 : ∀ r∈S,x r≤ 4:=fun r _=>by
  simp only [x,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos (div_pos hGpos hNpos)]
  have htri : ‖∑ q∈Q,eC ((q:ℝ)*θ r)‖≤ Q.card:=by
   calc _ ≤ ∑ _q∈Q,‖eC ((_:ℝ)*θ r)‖:=norm_sum_le _ _
     _ = Q.card:=by simp [neC]
  calc (sG D/(N:ℝ))*‖∑ q∈Q,eC ((q:ℝ)*θ r)‖
      ≤ (sG D/(N:ℝ))*Q.card:=mlml htri (by positivity)
    _ = ((Q.card:ℝ)*sG D)/(N:ℝ):=by ring
    _ ≤ (4*(N:ℝ))/(N:ℝ):=dldr hQG hNpos.le
    _ = 4:=by field_simp
 set Spos:=S.filter (fun r=>0< x r)
 have hdrop0 : ∑ r∈S,(x r)^((5:ℝ)/2)=∑ r∈Spos,(x r)^((5:ℝ)/2):=by
  symm
  refine sum_subset (filter_subset _ _) fun r hr hnot=>?_
  have hx0 : x r=0:=le_antisymm (not_lt.mp fun hp=>hnot (mem_filter.mpr ⟨hr,hp⟩)) (nrmnn _)
  rw [hx0,Real.zero_rpow (by norm_num)]
 rw [show (∑ r∈S,‖((sG D/(N:ℝ):ℝ):ℂ)*∑ q∈Q,eC ((q:ℝ)*θ r)‖^((5:ℝ)/2)) =
   ∑ r∈Spos,(x r)^((5:ℝ)/2) from hdrop0]
 by_cases hemp : Spos=∅
 · rw [hemp,Finset.sum_empty];exact bCr_pos.le
 have hne : Spos.Nonempty:=Finset.nonempty_iff_ne_empty.mpr hemp
 obtain ⟨rmin,hrmin,hmin_le⟩:=Spos.exists_min_image x hne
 have hxmin_pos : 0< x rmin:=(mem_filter.mp hrmin).2
 obtain ⟨K_max,hK_max⟩:=exists_nat_gt (4/x rmin)
 have hlow_all : ∀ r∈Spos,4*((2:ℝ)⁻¹)^(K_max+1)< x r:=fun r hr=>by
  have hxr : x rmin≤ x r:=hmin_le r hr
  have h2pow : (K_max:ℝ)< (2:ℝ)^(K_max+1):=by
   have : K_max< 2^(K_max+1):=(Nat.lt_two_pow_self).trans (Nat.pow_lt_pow_right (by norm_num) (by omega))
   exact_mod_cast this
  have hlt : 4/x rmin< (2:ℝ)^(K_max+1):=hK_max.trans h2pow
  have h1 : 4*((2:ℝ)⁻¹)^(K_max+1)< x rmin:=by
   rw [inv_pow,← div_eq_mul_inv,div_lt_iff₀ (by positivity)]
   have:=(div_lt_iff₀ hxmin_pos).mp hlt
   linarith
  exact h1.trans_le hxr
 let bucket (k:ℕ) : Finset ι :=
  Spos.filter (fun r=>4*((2:ℝ)⁻¹)^(k+1)< x r∧x r≤ 4*((2:ℝ)⁻¹)^k)
 have hcov : Spos⊆(range (K_max+1)).biUnion bucket:=by
  intro r hr
  have hex : ∃ k≤ K_max,4*((2:ℝ)⁻¹)^(k+1)< x r:=⟨K_max,le_rfl,hlow_all r hr⟩
  set k:=Nat.find hex
  have hk_spec:=Nat.find_spec hex
  have hk_le : k≤ K_max:=hk_spec.1
  have hk_gt : 4*((2:ℝ)⁻¹)^(k+1)< x r:=hk_spec.2
  have hk_upper : x r≤ 4*((2:ℝ)⁻¹)^k:=by
   rcases Nat.eq_zero_or_pos k with hk0 | hkpos
   · rw [hk0,pow_zero,mul_one];exact hx_le4 r (mem_filter.mp hr).1
   ·
    have hnot:=Nat.find_min hex (show k - 1< k by omega)
    push Not at hnot
    have hle:=hnot (by omega)
    rwa [Nat.sub_add_cancel hkpos] at hle
  exact mem_biUnion.mpr ⟨k,mem_range.mpr (by omega),mem_filter.mpr ⟨hr,hk_gt,hk_upper⟩⟩
 have hsum_buckets : ∑ r∈Spos,(x r)^((5:ℝ)/2) ≤
   ∑ k∈range (K_max+1),∑ r∈bucket k,(x r)^((5:ℝ)/2):=by
  have hbiU : ∀ s : Finset ℕ,∑ r∈s.biUnion bucket,(x r)^((5:ℝ)/2) ≤
    ∑ k∈s,∑ r∈bucket k,(x r)^((5:ℝ)/2):=by
   intro s
   induction s using Finset.induction_on with
   | empty=>simp
   | insert a s ha ih =>
    rw [Finset.biUnion_insert,sum_insert ha]
    have hu:=sum_union_inter (s₁:=bucket a) (s₂:=s.biUnion bucket) (f:=fun r=>(x r)^((5:ℝ)/2))
    have hnn : 0≤ ∑ r∈bucket a ∩ s.biUnion bucket,(x r)^((5:ℝ)/2) :=
     snn fun _ _=>rpnn (nrmnn _) _
    linarith
  calc ∑ r∈Spos,(x r)^((5:ℝ)/2)
      ≤ ∑ r∈(range (K_max+1)).biUnion bucket,(x r)^((5:ℝ)/2) :=
        slss hcov fun _ _ _=>rpnn (nrmnn _) _
    _ ≤ ∑ k∈range (K_max+1),∑ r∈bucket k,(x r)^((5:ℝ)/2):=hbiU _
 have hbucket_le : ∀ k∈range (K_max+1),
   ∑ r∈bucket k,(x r)^((5:ℝ)/2) ≤
   bourgainClvl*16*((2:ℝ)^(-(1:ℝ)/10))^k:=by
  intro k _
  set lamk:ℝ:= 4*((2:ℝ)⁻¹)^(k+1)
  have hlamk_pos : 0< lamk:=by positivity
  have hcard:=bg_lvl N hN Q hQsub hsift (bucket k) θ
   (fun r hr s hs hne=>hsep r (mem_filter.mp (mem_filter.mp hr).1).1 s (mem_filter.mp (mem_filter.mp hs).1).1 hne)
   lamk hlamk_pos (fun r hr=>(mem_filter.mp hr).2.1.le)
  have hupper : ∀ r∈bucket k,(x r)^((5:ℝ)/2)≤ (2*lamk)^((5:ℝ)/2):=fun r hr=>by
   have h1:=(mem_filter.mp hr).2.2
   have h2 : 4*((2:ℝ)⁻¹)^k=2*lamk:=by simp only [lamk,pow_succ];ring
   rw [h2] at h1
   exact rple (nrmnn _) h1 (by norm_num)
  have hpow_comb : lamk^(-(12:ℝ)/5)*(2*lamk)^((5:ℝ)/2)≤ 16*((2:ℝ)^(-(1:ℝ)/10))^k:=by
   rw [mul_rpow (by norm_num) hlamk_pos.le]
   have h25 : (2:ℝ)^((5:ℝ)/2)*(4:ℝ)^((1:ℝ)/10)≤ 16:=by
    have h1 : (2:ℝ)^((5:ℝ)/2)≤ 8:=by
     calc (2:ℝ)^((5:ℝ)/2)≤ (2:ℝ)^(3:ℝ):=rplex (by norm_num) (by norm_num)
       _ = 8:=by norm_num
    have h2 : (4:ℝ)^((1:ℝ)/10)≤ 2:=by
     calc (4:ℝ)^((1:ℝ)/10)≤ (4:ℝ)^((1:ℝ)/2):=rplex (by norm_num) (by norm_num)
       _ = 2:=by rw [← sqrt_eq_rpow];norm_num
    calc (2:ℝ)^((5:ℝ)/2)*(4:ℝ)^((1:ℝ)/10)
        ≤ 8*2:=mlm h1 h2 (rpnn (by norm_num) _) (by norm_num)
      _ = 16:=by norm_num
   have hlamk_10 : lamk^((1:ℝ)/10)≤ (4:ℝ)^((1:ℝ)/10)*((2:ℝ)^(-(1:ℝ)/10))^k:=by
    simp only [lamk]
    rw [mul_rpow (by norm_num) (by positivity)]
    refine mlml ?_ (rpnn (by norm_num) _)
    rw [← rpow_natCast,← rpow_mul (by positivity)]
    have hbase : ((2:ℝ)⁻¹)^(((k+1:ℕ):ℝ)*((1:ℝ)/10)) =
      (2:ℝ)^(-(1:ℝ)/10)*((2:ℝ)^(-(1:ℝ)/10))^k:=by
     rw [Real.inv_rpow (by norm_num),← rpow_neg (by norm_num),
       ← rpow_natCast,← rpow_mul (by norm_num),← rpow_add (by norm_num)]
     congr 1;push_cast;ring
    rw [hbase]
    have hlt1 : (2:ℝ)^(-(1:ℝ)/10)≤ 1:=by
     calc (2:ℝ)^(-(1:ℝ)/10)≤ (2:ℝ)^(0:ℝ):=rplex (by norm_num) (by norm_num)
       _ = 1:=Real.rpow_zero 2
    calc (2:ℝ)^(-(1:ℝ)/10)*((2:ℝ)^(-(1:ℝ)/10))^k
        ≤ 1*((2:ℝ)^(-(1:ℝ)/10))^k:=mlmr hlt1 (by positivity)
      _ = ((2:ℝ)^(-(1:ℝ)/10))^k:=one_mul _
   calc lamk^(-(12:ℝ)/5)*((2:ℝ)^((5:ℝ)/2)*lamk^((5:ℝ)/2))
       = (2:ℝ)^((5:ℝ)/2)*(lamk^(-(12:ℝ)/5)*lamk^((5:ℝ)/2)):=by ring
     _ = (2:ℝ)^((5:ℝ)/2)*lamk^((1:ℝ)/10):=by rw [← rpow_add hlamk_pos];congr 2;norm_num
     _ ≤ (2:ℝ)^((5:ℝ)/2)*((4:ℝ)^((1:ℝ)/10)*((2:ℝ)^(-(1:ℝ)/10))^k) :=
         mlml hlamk_10 (rpnn (by norm_num) _)
     _ = ((2:ℝ)^((5:ℝ)/2)*(4:ℝ)^((1:ℝ)/10))*((2:ℝ)^(-(1:ℝ)/10))^k:=by ring
     _ ≤ 16*((2:ℝ)^(-(1:ℝ)/10))^k:=mlmr h25 (by positivity)
  calc ∑ r∈bucket k,(x r)^((5:ℝ)/2)
      ≤ ∑ _r∈bucket k,(2*lamk)^((5:ℝ)/2):=sls hupper
    _ = ((bucket k).card:ℝ)*(2*lamk)^((5:ℝ)/2):=by rw [sum_const,nsmul_eq_mul]
    _ ≤ (bourgainClvl*lamk^(-(12:ℝ)/5))*(2*lamk)^((5:ℝ)/2) :=
        mlmr hcard (rpnn (by positivity) _)
    _ = bourgainClvl*(lamk^(-(12:ℝ)/5)*(2*lamk)^((5:ℝ)/2)):=by ring
    _ ≤ bourgainClvl*(16*((2:ℝ)^(-(1:ℝ)/10))^k) :=
        mlml hpow_comb bourgainClvl_pos.le
    _ = bourgainClvl*16*((2:ℝ)^(-(1:ℝ)/10))^k:=by ring
 set ρ:ℝ:= (2:ℝ)^(-(1:ℝ)/10)
 have hρ_nn : 0≤ ρ:=rpnn (by norm_num) _
 have hρ_lt1 : ρ< 1:=by
  calc ρ< (2:ℝ)^(0:ℝ):=Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
    _ = 1:=Real.rpow_zero 2
 have hgeom : ∑ k∈range (K_max+1),ρ^k≤ 1/(1 - ρ):=by
  rw [geom_sum_eq hρ_lt1.ne]
  rw [show (ρ^(K_max+1) - 1)/(ρ - 1)=(1 - ρ^(K_max+1))/(1 - ρ) by
   rw [show ρ^(K_max+1) - 1=-(1 - ρ^(K_max+1)) by ring,
     show ρ - 1=-(1 - ρ) by ring,neg_div_neg_eq]]
  exact dldr (by linarith [pnn hρ_nn (K_max+1)]) (by linarith)
 calc ∑ r∈Spos,(x r)^((5:ℝ)/2)
     ≤ ∑ k∈range (K_max+1),∑ r∈bucket k,(x r)^((5:ℝ)/2):=hsum_buckets
   _ ≤ ∑ k∈range (K_max+1),(bourgainClvl*16*ρ^k):=sls hbucket_le
   _ = bourgainClvl*16*∑ k∈range (K_max+1),ρ^k:=(mul_sum _ _ _).symm
   _ ≤ bourgainClvl*16*(1/(1 - ρ)):=mlml hgeom (mnn bourgainClvl_pos.le (by norm_num))
   _ = bCr:=by unfold bCr;ring
lemma fh_rp {ι : Type*} (T : Finset ι) (u v : ι→ℝ)
  (hu : ∀ i∈T,0≤ u i) (hv : ∀ i∈T,0≤ v i)
  (p q:ℝ) (hp : 1< p) (hq : 1< q) (hpq : 1/p+1/q=1) :
  ∑ i∈T,u i*v i ≤
   (∑ i∈T,(u i)^p)^(1/p)*(∑ i∈T,(v i)^q)^(1/q):=by
 have hp0 : 0< p:=by linarith
 have hq0 : 0< q:=by linarith
 set Ap:=∑ i∈T,(u i)^p
 set Bq:=∑ i∈T,(v i)^q
 have hAp_nn : 0≤ Ap:=snn fun i hi=>rpnn (hu i hi) _
 have hBq_nn : 0≤ Bq:=snn fun i hi=>rpnn (hv i hi) _
 set A:=Ap^(1/p)
 set B:=Bq^(1/q)
 by_cases hAp0 : Ap=0
 ·
  have hu0 : ∀ i∈T,u i=0:=fun i hi=>by
   have h0:=(Finset.sum_eq_zero_iff_of_nonneg (fun j hj=>rpnn (hu j hj) p)).mp hAp0 i hi
   exact (Real.rpow_eq_zero (hu i hi) hp0.ne').mp h0
  have hlhs : ∑ i∈T,u i*v i=0:=Finset.sum_eq_zero fun i hi=>by rw [hu0 i hi,zero_mul]
  rw [hlhs];exact mnn (rpnn hAp_nn _) (rpnn hBq_nn _)
 by_cases hBq0 : Bq=0
 ·
  have hv0 : ∀ i∈T,v i=0:=fun i hi=>by
   have h0:=(Finset.sum_eq_zero_iff_of_nonneg (fun j hj=>rpnn (hv j hj) q)).mp hBq0 i hi
   exact (Real.rpow_eq_zero (hv i hi) hq0.ne').mp h0
  have hlhs : ∑ i∈T,u i*v i=0:=Finset.sum_eq_zero fun i hi=>by rw [hv0 i hi,mul_zero]
  rw [hlhs];exact mnn (rpnn hAp_nn _) (rpnn hBq_nn _)
 have hAp_pos : 0< Ap:=lt_of_le_of_ne hAp_nn (Ne.symm hAp0)
 have hBq_pos : 0< Bq:=lt_of_le_of_ne hBq_nn (Ne.symm hBq0)
 have hA_pos : 0< A:=rppos hAp_pos _
 have hB_pos : 0< B:=rppos hBq_pos _
 have hA_pow : A^p=Ap:=by simp only [A];rw [← rpow_mul hAp_pos.le,one_div_mul_cancel hp0.ne',rpow_one]
 have hB_pow : B^q=Bq:=by simp only [B];rw [← rpow_mul hBq_pos.le,one_div_mul_cancel hq0.ne',rpow_one]
 have hterm : ∀ i∈T,(u i/A)*(v i/B)≤ (1/p)*(u i/A)^p+(1/q)*(v i/B)^q:=by
  intro i hi
  have h1:=Real.geom_mean_le_arith_mean2_weighted (by positivity : 0≤ 1/p) (by positivity : 0≤ 1/q)
   (rpnn (dnn (hu i hi) hA_pos.le) p)
   (rpnn (dnn (hv i hi) hB_pos.le) q) hpq
  rw [← rpow_mul (dnn (hu i hi) hA_pos.le),mul_one_div_cancel hp0.ne',rpow_one,
    ← rpow_mul (dnn (hv i hi) hB_pos.le),mul_one_div_cancel hq0.ne',rpow_one] at h1
  exact h1
 have hsum:=sls hterm
 have hlhs_eq : ∑ i∈T,(u i/A)*(v i/B)=(∑ i∈T,u i*v i)/(A*B):=by
  rw [sum_div]
  refine scong rfl fun _ _=>by ring
 have hrhs_eq : ∑ i∈T,((1/p)*(u i/A)^p+(1/q)*(v i/B)^q)=1:=by
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  have h1 : ∑ i∈T,(u i/A)^p=1:=by
   calc ∑ i∈T,(u i/A)^p
       = ∑ i∈T,(u i)^p/A^p:=scong rfl fun i hi=>div_rpow (hu i hi) hA_pos.le p
     _ = Ap/A^p:=(sum_div _ _ _).symm
     _ = 1:=by rw [hA_pow,div_self hAp_pos.ne']
  have h2 : ∑ i∈T,(v i/B)^q=1:=by
   calc ∑ i∈T,(v i/B)^q
       = ∑ i∈T,(v i)^q/B^q:=scong rfl fun i hi=>div_rpow (hv i hi) hB_pos.le q
     _ = Bq/B^q:=(sum_div _ _ _).symm
     _ = 1:=by rw [hB_pow,div_self hBq_pos.ne']
  rw [h1,h2,mul_one,mul_one,hpq]
 rw [hlhs_eq,hrhs_eq] at hsum
 exact (div_le_one (mul_pos hA_pos hB_pos)).mp hsum
noncomputable def pM0:ℕ:= max bN0 ((2^16)^100)
lemma card_sq_le_sum_eChar_sq_mod_prime (p:ℕ) (hp : p.Prime) (hp3 : 3≤ p)
  (Q : Finset ℕ) (hQgt : ∀ q∈Q,p< q) (hQprime : ∀ q∈Q,q.Prime)
  (hgood : ∀ q₁∈Q,∀ q₂∈Q,p ∣ q₁+q₂→q₁=q₂) :
  (Q.card:ℝ)^2 ≤
   ∑ a∈Icc 1 (p - 1),‖∑ q∈Q,eC ((q:ℝ)*((a:ℝ)/(p:ℝ)))‖^2:=by
 have hndvd : ∀ q₁∈Q,∀ q₂∈Q,¬ ((p:ℤ) ∣ ((q₁+q₂:ℕ):ℤ)):=by
  intro q₁ hq₁ q₂ hq₂ hd
  have hdn : p ∣ q₁+q₂:=by exact_mod_cast hd
  have heq : q₁=q₂:=hgood q₁ hq₁ q₂ hq₂ hdn
  subst heq
  have h2q : p ∣ 2*q₁:=by simpa [two_mul] using hdn
  rcases hp.dvd_mul.mp h2q with h2 | hq
  · have:=Nat.le_of_dvd (by omega) h2;omega
  ·
   rcases (hQprime q₁ hq₁).eq_one_or_self_of_dvd p hq with h1 | hself
   · exact hp.ne_one h1
   · have:=hQgt q₁ hq₁;omega
 have hsum0 : ∑ a∈range p,(∑ q∈Q,eC ((q:ℝ)*((a:ℝ)/(p:ℝ))))^2=0:=by
  calc ∑ a∈range p,(∑ q∈Q,eC ((q:ℝ)*((a:ℝ)/(p:ℝ))))^2
      = ∑ a∈range p,∑ q₁∈Q,∑ q₂∈Q,
          eC ((a:ℝ)*(((q₁+q₂:ℕ):ℤ):ℝ)/(p:ℝ)):=by
        refine scong rfl fun a _=>?_
        rw [sq,sum_mul]
        refine scong rfl fun q₁ _=>?_
        rw [mul_sum]
        refine scong rfl fun q₂ _=>?_
        rw [← eCa];congr 1;push_cast;ring
    _ = ∑ q₁∈Q,∑ a∈range p,∑ q₂∈Q,
          eC ((a:ℝ)*(((q₁+q₂:ℕ):ℤ):ℝ)/(p:ℝ)):=sum_comm
    _ = ∑ q₁∈Q,∑ q₂∈Q,∑ a∈range p,
          eC ((a:ℝ)*(((q₁+q₂:ℕ):ℤ):ℝ)/(p:ℝ)) :=
        scong rfl fun _ _=>sum_comm
    _ = ∑ q₁∈Q,∑ q₂∈Q,(0:ℂ):=by
        refine scong rfl fun q₁ hq₁=>scong rfl fun q₂ hq₂=>?_
        rw [sum_eChar_div_nat p hp.pos ((q₁+q₂:ℕ):ℤ),if_neg (hndvd q₁ hq₁ q₂ hq₂)]
    _ = 0:=by simp
 have hrange : range p=insert 0 (Icc 1 (p - 1)):=by ext a;simp only [mem_range,mem_insert,mem_Icc];omega
 have h0not : (0:ℕ) ∉ Icc 1 (p - 1):=by simp
 rw [hrange,sum_insert h0not] at hsum0
 have ha0 : (∑ q∈Q,eC ((q:ℝ)*(((0:ℕ):ℝ)/(p:ℝ))))^2=((Q.card:ℝ)^2:ℂ):=by simp [eC0]
 rw [ha0] at hsum0
 have heq : ((Q.card:ℝ)^2:ℂ) =
   -(∑ a∈Icc 1 (p - 1),(∑ q∈Q,eC ((q:ℝ)*((a:ℝ)/(p:ℝ))))^2) :=
  eq_neg_of_add_eq_zero_left hsum0
 calc (Q.card:ℝ)^2
     = ‖(((Q.card:ℝ)^2:ℝ):ℂ)‖:=by rw [norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
   _ = ‖-(∑ a∈Icc 1 (p - 1),(∑ q∈Q,eC ((q:ℝ)*((a:ℝ)/(p:ℝ))))^2)‖:=by rw [← heq];norm_cast
   _ = ‖∑ a∈Icc 1 (p - 1),(∑ q∈Q,eC ((q:ℝ)*((a:ℝ)/(p:ℝ))))^2‖:=norm_neg _
   _ ≤ ∑ a∈Icc 1 (p - 1),‖(∑ q∈Q,eC ((q:ℝ)*((a:ℝ)/(p:ℝ))))^2‖:=norm_sum_le _ _
   _ = ∑ a∈Icc 1 (p - 1),‖∑ q∈Q,eC ((q:ℝ)*((a:ℝ)/(p:ℝ)))‖^2:=by
       refine scong rfl fun _ _=>norm_pow _ 2
lemma prime_frac_sep (M:ℕ) (hM : 1≤ M) (P : Finset ℕ)
  (hP : P⊆(Icc M (2*M)).filter zzB) :
  let S : Finset (Σ _ : ℕ,ℕ):=P.sigma (fun p=>Icc 1 (p - 1))
  let θ : (Σ _ : ℕ,ℕ)→ℝ:=fun x=>(x.2:ℝ)/(x.1:ℝ)
  ∀ r∈S,∀ s∈S,r≠s→1/((4*M^2:ℕ):ℝ)≤ dI (θ r - θ s):=by
 intro S θ r hr s hs hne
 rcases r with ⟨p₁,a₁⟩
 rcases s with ⟨p₂,a₂⟩
 have hp₁_mem:=mem_filter.mp (hP (mem_sigma.mp hr).1)
 have hp₂_mem:=mem_filter.mp (hP (mem_sigma.mp hs).1)
 have hp₁ : p₁.Prime:=hp₁_mem.2
 have hp₂ : p₂.Prime:=hp₂_mem.2
 have hp₁_bd:=mem_Icc.mp hp₁_mem.1
 have hp₂_bd:=mem_Icc.mp hp₂_mem.1
 have ha₁_bd:=mem_Icc.mp (mem_sigma.mp hr).2
 have ha₂_bd:=mem_Icc.mp (mem_sigma.mp hs).2
 dsimp only at ha₁_bd ha₂_bd
 have hndvd : ¬ ((p₁*p₂:ℤ) ∣ (a₁:ℤ)*p₂ - (a₂:ℤ)*p₁):=by
  intro hd
  by_cases hpeq : p₁=p₂
  ·
   subst hpeq
   have h1 : (p₁:ℤ) ∣ (a₁:ℤ) - (a₂:ℤ):=by
    obtain ⟨k,hk⟩:=hd
    refine ⟨k,?_⟩
    have hp0 : (p₁:ℤ)≠0:=by exact_mod_cast hp₁.ne_zero
    nlinarith
   have hne_a : a₁≠a₂:=fun h=>hne (by subst h;rfl)
   obtain ⟨k,hk⟩:=h1
   have hk0 : k≠0:=fun h=>hne_a (by rw [h,mul_zero] at hk;omega)
   have hlt : |(a₁:ℤ) - (a₂:ℤ)| < (p₁:ℤ):=by rw [abs_lt];constructor <;> omega
   have hge : (p₁:ℤ)≤ |(a₁:ℤ) - (a₂:ℤ)| := by
    rw [hk,abs_mul,abs_of_pos (by exact_mod_cast hp₁.pos)]
    have : (1:ℤ)≤ |k| := Int.one_le_abs hk0
    nlinarith
   omega
  ·
   have hp₁_dvd : (p₁:ℤ) ∣ (a₁:ℤ)*p₂:=by
    have h1 : (p₁:ℤ) ∣ (a₁:ℤ)*p₂ - (a₂:ℤ)*p₁:=(dvd_mul_right _ _).trans hd
    have h2 : (p₁:ℤ) ∣ (a₂:ℤ)*p₁:=dvd_mul_left _ _
    have:=dvd_add h1 h2
    simpa using this
   have hp₁_nat : p₁ ∣ a₁*p₂:=by exact_mod_cast hp₁_dvd
   rcases hp₁.dvd_mul.mp hp₁_nat with hda | hdp
   · have:=Nat.le_of_dvd (by omega) hda;omega
   ·
    rcases hp₂.eq_one_or_self_of_dvd p₁ hdp with h1 | hself
    · exact hp₁.ne_one h1
    · exact hpeq hself
 unfold dI
 set k:ℤ:= round (θ ⟨p₁,a₁⟩ - θ ⟨p₂,a₂⟩)
 have hnum_ne : (a₁:ℤ)*p₂ - (a₂:ℤ)*p₁ - k*(p₁*p₂:ℤ)≠0:=by
  intro h0
  apply hndvd
  exact ⟨k,by linarith⟩
 have hnum_ge1 : (1:ℝ)≤ |(((a₁:ℤ)*p₂ - (a₂:ℤ)*p₁ - k*(p₁*p₂:ℤ):ℤ):ℝ)| := by exact_mod_cast Int.one_le_abs hnum_ne
 have hp₁_pos : (0:ℝ)< p₁:=by exact_mod_cast hp₁.pos
 have hp₂_pos : (0:ℝ)< p₂:=by exact_mod_cast hp₂.pos
 have hdiff_eq : θ ⟨p₁,a₁⟩ - θ ⟨p₂,a₂⟩ - (k:ℝ) =
   (((a₁:ℤ)*p₂ - (a₂:ℤ)*p₁ - k*(p₁*p₂:ℤ):ℤ):ℝ)/((p₁:ℝ)*p₂):=by
  simp only [θ];push_cast;field_simp
 rw [hdiff_eq,abs_div,abs_of_pos (mul_pos hp₁_pos hp₂_pos)]
 have hden_le : (p₁:ℝ)*p₂≤ ((4*M^2:ℕ):ℝ):=by
  have : p₁*p₂≤ 4*M^2:=by nlinarith [hp₁_bd.2,hp₂_bd.2]
  exact_mod_cast this
 calc 1/((4*M^2:ℕ):ℝ)
     ≤ 1/((p₁:ℝ)*p₂):=odle (mul_pos hp₁_pos hp₂_pos) hden_le
   _ ≤ |(((a₁:ℤ)*p₂ - (a₂:ℤ)*p₁ - k*(p₁*p₂:ℤ):ℤ):ℝ)| / ((p₁:ℝ)*p₂) :=
       dldr hnum_ge1 (mul_pos hp₁_pos hp₂_pos).le
noncomputable def fRpC:ℝ:= (80:ℝ)^((5:ℝ)/2)*2*bCr
lemma fRpC_pos : 0< fRpC:=by
 unfold fRpC
 exact mul_pos (mul_pos (rppos (by norm_num) _) (by norm_num)) bCr_pos
lemma far_rep (M N:ℕ) (hM : pM0≤ M) (hfar : 4*M^2≤ N)
  (P Q : Finset ℕ)
  (hP : P⊆(Icc M (2*M)).filter zzB)
  (hQ : Q⊆(Icc N (2*N)).filter zzB)
  (hgood : ∀ p∈P,∀ q₁∈Q,∀ q₂∈Q,p ∣ q₁+q₂→q₁=q₂) :
  ((P.card:ℝ)*log M/(M:ℝ))*((Q.card:ℝ)*log N/(N:ℝ))^((5:ℝ)/2) ≤
   fRpC*log M/(M:ℝ)^((3:ℝ)/4):=by
 have hM_bg : bN0≤ M:=(le_max_left _ _).trans hM
 have hM_big : (2^16)^100≤ M:=(le_max_right _ _).trans hM
 have hM1 : 1≤ M:=by
  have : 1≤ (2^16)^100:=Nat.one_le_pow 100 (2^16) (by norm_num)
  omega
 have hMN : M≤ N:=by
  have hsq : M≤ M^2:=Nat.le_self_pow (by norm_num) M
  omega
 have hN_bg : bN0≤ N:=hM_bg.trans hMN
 have hN80 : 2^80≤ N:=bN0_ge.trans hN_bg
 have hMpos : (0:ℝ)< M:=by positivity
 have hNpos : (0:ℝ)< N:=by positivity
 have hlogM_nn : 0≤ log M:=log_nonneg (by exact_mod_cast hM1)
 have hlogN_nn : 0≤ log N:=log_nonneg (by exact_mod_cast (hM1.trans hMN))
 set D:=sieveD N
 obtain ⟨_,hD_le,_,hG_ge,_⟩:=sD_bd N hN80
 have hGpos : 0< sG D:=sG_pos D (by
  have:=(sD_bd N hN80).1;omega)
 have hQsub : Q⊆Icc N (2*N):=fun q hq=>(mem_filter.mp (hQ hq)).1
 have hsift : ∀ q∈Q,∀ r∈q.primeFactors,D< r:=by
  intro q hq r hr
  have hq_mem:=mem_filter.mp (hQ hq)
  have hreq : r=q:=by rw [hq_mem.2.primeFactors] at hr;exact mem_singleton.mp hr
  subst hreq
  have hDN : (D:ℝ)< (N:ℝ):=by
   have hNgt1 : (1:ℝ)< (N:ℝ):=by
    have : 1< 2^80:=by norm_num
    exact_mod_cast (lt_of_lt_of_le this hN80)
   calc (D:ℝ)≤ (N:ℝ)^((1:ℝ)/40):=hD_le
     _ < (N:ℝ)^(1:ℝ):=Real.rpow_lt_rpow_of_exponent_lt hNgt1 (by norm_num)
     _ = (N:ℝ):=rpow_one _
  have hDltN : D< N:=by exact_mod_cast hDN
  exact lt_of_lt_of_le hDltN (mem_Icc.mp hq_mem.1).1
 set S : Finset (Σ _ : ℕ,ℕ):=P.sigma (fun p=>Icc 1 (p - 1))
 set θ : (Σ _ : ℕ,ℕ)→ℝ:=fun x=>(x.2:ℝ)/(x.1:ℝ)
 have hsep : ∀ r∈S,∀ s∈S,r≠s→1/(N:ℝ)≤ dI (θ r - θ s):=by
  intro r hr s hs hne
  have h1:=prime_frac_sep M hM1 P hP r hr s hs hne
  have h2 : 1/(N:ℝ)≤ 1/((4*M^2:ℕ):ℝ) :=
   odle (by positivity) (by exact_mod_cast hfar)
  exact h2.trans h1
 have hrest:=bg_rest N hN_bg Q hQsub hsift S θ hsep
 have hprime_lb : ∀ p∈P,
   ((sG D/(N:ℝ))*(Q.card:ℝ))^((5:ℝ)/2) ≤
   (2*(M:ℝ)^((1:ℝ)/4)) *
    ∑ a∈Icc 1 (p - 1),
     ‖((sG D/(N:ℝ):ℝ):ℂ)*∑ q∈Q,eC ((q:ℝ)*((a:ℝ)/(p:ℝ)))‖^((5:ℝ)/2):=by
  intro p hp
  have hp_mem:=mem_filter.mp (hP hp)
  have hp3 : 3≤ p:=by
   have h3M : 3≤ M:=by
    have : 3≤ (2^16)^100:=by
     calc 3≤ 2^16:=by norm_num
       _ ≤ (2^16)^100:=Nat.le_self_pow (by norm_num) (2^16)
    omega
   exact h3M.trans (mem_Icc.mp hp_mem.1).1
  have hQgt : ∀ q∈Q,p< q:=fun q hq=>by
   have hp2M : p≤ 2*M:=(mem_Icc.mp hp_mem.1).2
   have hqN : N≤ q:=(mem_Icc.mp (mem_filter.mp (hQ hq)).1).1
   have hsq : M≤ M^2:=Nat.le_self_pow (by norm_num) M
   omega
  have hQpr : ∀ q∈Q,q.Prime:=fun q hq=>(mem_filter.mp (hQ hq)).2
  have horth:=card_sq_le_sum_eChar_sq_mod_prime p hp_mem.2 hp3 Q hQgt hQpr (hgood p hp)
  let F : ℕ→ℝ:=fun a =>
   ‖((sG D/(N:ℝ):ℝ):ℂ)*∑ q∈Q,eC ((q:ℝ)*((a:ℝ)/(p:ℝ)))‖
  have hF_sq : ((sG D/(N:ℝ))*(Q.card:ℝ))^2≤ ∑ a∈Icc 1 (p - 1),(F a)^2:=by
   have hsc:=mlml horth (sq_nonneg (sG D/(N:ℝ)))
   rw [mul_sum] at hsc
   have hrhs : ∑ a∈Icc 1 (p - 1),(sG D/(N:ℝ))^2 *
      ‖∑ q∈Q,eC ((q:ℝ)*((a:ℝ)/(p:ℝ)))‖^2 =
     ∑ a∈Icc 1 (p - 1),(F a)^2:=by
    refine scong rfl fun a _=>?_
    simp only [F,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos (div_pos hGpos hNpos),mul_pow]
   rw [hrhs] at hsc
   linarith [show ((sG D/(N:ℝ))*(Q.card:ℝ))^2 =
    (sG D/(N:ℝ))^2*(Q.card:ℝ)^2 by ring]
  have hhol:=fh_rp (Icc 1 (p - 1)) (fun a=>(F a)^2) (fun _=>(1:ℝ))
   (fun _ _=>sq_nonneg _) (fun _ _=>zero_le_one) ((5:ℝ)/4) 5 (by norm_num) (by norm_num) (by norm_num)
  simp only [mul_one,Real.one_rpow,sum_const,nsmul_eq_mul] at hhol
  have hF52 : ∑ a∈Icc 1 (p - 1),((F a)^2)^((5:ℝ)/4) =
    ∑ a∈Icc 1 (p - 1),(F a)^((5:ℝ)/2):=by
   refine scong rfl fun a _=>?_
   rw [← rpow_natCast,← rpow_mul (nrmnn _)]
   congr 1;norm_num
  rw [hF52] at hhol
  have hcomb : ((sG D/(N:ℝ))*(Q.card:ℝ))^2 ≤
    (∑ a∈Icc 1 (p - 1),(F a)^((5:ℝ)/2))^(1/((5:ℝ)/4)) *
    (((Icc 1 (p - 1)).card:ℝ)^(1/(5:ℝ))):=hF_sq.trans hhol
  have hpow:=rple (sq_nonneg _) hcomb (by norm_num : (0:ℝ)≤ 5/4)
  rw [← rpow_natCast,← rpow_mul (mnn (dnn hGpos.le hNpos.le) (ncnn _)),
    mul_rpow (rpnn (snn fun _ _=>rpnn (nrmnn _) _) _)
     (rpnn (ncnn _) _),
    ← rpow_mul (snn fun _ _=>rpnn (nrmnn _) _),
    ← rpow_mul (ncnn _)] at hpow
  have he1 : ((2:ℕ):ℝ)*((5:ℝ)/4)=(5:ℝ)/2:=by norm_num
  have he2 : 1/((5:ℝ)/4)*((5:ℝ)/4)=1:=by norm_num
  have he3 : 1/(5:ℝ)*((5:ℝ)/4)=(1:ℝ)/4:=by norm_num
  rw [he1,he2,he3,rpow_one] at hpow
  have hcard_le : ((Icc 1 (p - 1)).card:ℝ)≤ 2*(M:ℝ):=by
   have : (Icc 1 (p - 1)).card≤ 2*M:=by rw [Nat.card_Icc];have:=(mem_Icc.mp hp_mem.1).2;omega
   exact_mod_cast this
  have hcard_rpow : ((Icc 1 (p - 1)).card:ℝ)^((1:ℝ)/4)≤ 2*(M:ℝ)^((1:ℝ)/4):=by
   calc ((Icc 1 (p - 1)).card:ℝ)^((1:ℝ)/4)
       ≤ (2*(M:ℝ))^((1:ℝ)/4):=rple (ncnn _) hcard_le (by norm_num)
     _ = (2:ℝ)^((1:ℝ)/4)*(M:ℝ)^((1:ℝ)/4):=mul_rpow (by norm_num) hMpos.le
     _ ≤ 2*(M:ℝ)^((1:ℝ)/4):=by
         refine mlmr ?_ (rpnn hMpos.le _)
         calc (2:ℝ)^((1:ℝ)/4)≤ (2:ℝ)^(1:ℝ):=rplex (by norm_num) (by norm_num)
           _ = 2:=rpow_one 2
  calc ((sG D/(N:ℝ))*(Q.card:ℝ))^((5:ℝ)/2)
      ≤ (∑ a∈Icc 1 (p - 1),(F a)^((5:ℝ)/2))*((Icc 1 (p - 1)).card:ℝ)^((1:ℝ)/4):=hpow
    _ ≤ (∑ a∈Icc 1 (p - 1),(F a)^((5:ℝ)/2))*(2*(M:ℝ)^((1:ℝ)/4)) :=
        mlml hcard_rpow (snn fun _ _=>rpnn (nrmnn _) _)
    _ = (2*(M:ℝ)^((1:ℝ)/4))*∑ a∈Icc 1 (p - 1),(F a)^((5:ℝ)/2):=mul_comm _ _
 have hsumP:=sls hprime_lb
 rw [sum_const,nsmul_eq_mul,← mul_sum] at hsumP
 have hsigma : ∑ p∈P,∑ a∈Icc 1 (p - 1),
    ‖((sG D/(N:ℝ):ℝ):ℂ)*∑ q∈Q,eC ((q:ℝ)*((a:ℝ)/(p:ℝ)))‖^((5:ℝ)/2) =
   ∑ r∈S,‖((sG D/(N:ℝ):ℝ):ℂ)*∑ q∈Q,eC ((q:ℝ)*θ r)‖^((5:ℝ)/2):=by
  rw [sum_sigma]
 rw [hsigma] at hsumP
 have hPQ : (P.card:ℝ)*((sG D/(N:ℝ))*(Q.card:ℝ))^((5:ℝ)/2) ≤
   2*(M:ℝ)^((1:ℝ)/4)*bCr :=
  hsumP.trans (mlml hrest (by positivity))
 have hbeta_le : ((Q.card:ℝ)*log N/(N:ℝ))^((5:ℝ)/2) ≤
   (80:ℝ)^((5:ℝ)/2)*((sG D/(N:ℝ))*(Q.card:ℝ))^((5:ℝ)/2):=by
  have h1 : (Q.card:ℝ)*log N/(N:ℝ)≤ 80*((sG D/(N:ℝ))*(Q.card:ℝ)):=by
   have hmul : (Q.card:ℝ)*(1/80*log N)≤ (Q.card:ℝ)*sG D :=
    mlml hG_ge (ncnn _)
   have hdiv:=dldr hmul hNpos.le
   linarith [show (Q.card:ℝ)*(1/80*log N)/(N:ℝ)=((Q.card:ℝ)*log N/(N:ℝ))/80 by ring,
        show (Q.card:ℝ)*sG D/(N:ℝ)=(sG D/(N:ℝ))*(Q.card:ℝ) by ring]
  calc ((Q.card:ℝ)*log N/(N:ℝ))^((5:ℝ)/2)
      ≤ (80*((sG D/(N:ℝ))*(Q.card:ℝ)))^((5:ℝ)/2) :=
        rple (by positivity) h1 (by norm_num)
    _ = (80:ℝ)^((5:ℝ)/2)*((sG D/(N:ℝ))*(Q.card:ℝ))^((5:ℝ)/2) :=
        mul_rpow (by norm_num) (mnn (dnn hGpos.le hNpos.le) (ncnn _))
 have hMsplit : (M:ℝ)^((1:ℝ)/4)/(M:ℝ)=1/(M:ℝ)^((3:ℝ)/4):=by
  rw [div_eq_div_iff hMpos.ne' (rppos hMpos _).ne',one_mul,← rpow_add hMpos]
  norm_num
 calc ((P.card:ℝ)*log M/(M:ℝ))*((Q.card:ℝ)*log N/(N:ℝ))^((5:ℝ)/2)
     = (log M/(M:ℝ))*((P.card:ℝ)*((Q.card:ℝ)*log N/(N:ℝ))^((5:ℝ)/2)):=by ring
   _ ≤ (log M/(M:ℝ))*((P.card:ℝ)*((80:ℝ)^((5:ℝ)/2)*((sG D/(N:ℝ))*(Q.card:ℝ))^((5:ℝ)/2))) :=
       mlml (mlml hbeta_le (ncnn _)) (dnn hlogM_nn hMpos.le)
   _ = (log M/(M:ℝ))*(80:ℝ)^((5:ℝ)/2)*((P.card:ℝ)*((sG D/(N:ℝ))*(Q.card:ℝ))^((5:ℝ)/2)):=by ring
   _ ≤ (log M/(M:ℝ))*(80:ℝ)^((5:ℝ)/2)*(2*(M:ℝ)^((1:ℝ)/4)*bCr) :=
       mlml hPQ (mnn (dnn hlogM_nn hMpos.le) (rpnn (by norm_num) _))
   _ = fRpC*log M*((M:ℝ)^((1:ℝ)/4)/(M:ℝ)):=by unfold fRpC;ring
   _ = fRpC*log M/(M:ℝ)^((3:ℝ)/4):=by rw [hMsplit];ring
lemma med_rep (M N:ℕ) (hM : pM0≤ M)
  (hmed_lo : (M:ℝ)^((101:ℝ)/100)≤ (N:ℝ)) (hmed_hi : N≤ 4*M^2)
  (P Q : Finset ℕ)
  (hP : P⊆(Icc M (2*M)).filter zzB)
  (hQ : Q⊆(Icc N (2*N)).filter zzB)
  (hgood : ∀ p∈P,∀ q₁∈Q,∀ q₂∈Q,p ∣ q₁+q₂→q₁=q₂) :
  ((P.card:ℝ)*log M/(M:ℝ))*((Q.card:ℝ)*log N/(N:ℝ)) ≤
   144*(log M)^2*(M:ℝ)^(-(1:ℝ)/100):=by
 have hM_big : (2^16)^100≤ M:=(le_max_right _ _).trans hM
 have hM4 : 4≤ M:=by
  have : 4≤ (2^16)^100:=by
   calc 4≤ 2^16:=by norm_num
     _ ≤ (2^16)^100:=Nat.le_self_pow (by norm_num) (2^16)
  omega
 have hMpos : (0:ℝ)< M:=by positivity
 have hM100 : (2:ℝ)< (M:ℝ)^((1:ℝ)/100):=by
  have h216 : ((2^16:ℕ):ℝ)^(100:ℕ)≤ (M:ℝ):=by exact_mod_cast (le_max_right _ _).trans hM
  have h1:=rple (by positivity) h216 (by norm_num : (0:ℝ)≤ 1/100)
  rw [← rpow_natCast,← rpow_mul (by positivity)] at h1
  have hpow : ((2^16:ℕ):ℝ)^(((100:ℕ):ℝ)*((1:ℝ)/100))=(2^16:ℝ):=by push_cast;norm_num
  rw [hpow] at h1
  have : (2:ℝ)< (2^16:ℝ):=by norm_num
  linarith
 have h2M_lt_N : 2*M< N:=by
  have h1 : (2:ℝ)*(M:ℝ)< (N:ℝ):=by
   calc (2:ℝ)*(M:ℝ)< (M:ℝ)^((1:ℝ)/100)*(M:ℝ):=mul_lt_mul_of_pos_right hM100 hMpos
     _ = (M:ℝ)^((101:ℝ)/100):=by
         nth_rw 2 [← rpow_one (M:ℝ)]
         rw [← rpow_add hMpos];norm_num
     _ ≤ (N:ℝ):=hmed_lo
  exact_mod_cast h1
 have hNpos : (0:ℝ)< N:=by exact_mod_cast (by omega : 0< N)
 have hlogM_nn : 0≤ log M:=log_nonneg (by exact_mod_cast (by omega : 1≤ M))
 by_cases hQ0 : Q.card=0
 · rw [hQ0];simp;positivity
 have hQpos : (0:ℝ)< Q.card:=by exact_mod_cast Nat.pos_of_ne_zero hQ0
 set S : Finset (Σ _ : ℕ,ℕ):=P.sigma (fun p=>Icc 1 (p - 1))
 set θ : (Σ _ : ℕ,ℕ)→ℝ:=fun x=>(x.2:ℝ)/(x.1:ℝ)
 have hsep:=prime_frac_sep M (by omega) P hP
 let a : ℕ→ℂ:=fun n=>if n∈Q then 1 else 0
 have h4M2_pos : 0< 4*M^2:=mul_pos (by norm_num) (pow_pos (by omega : 0< M) 2)
 have hls:=ls_prim S θ a N (4*M^2) (by omega) h4M2_pos hsep
 have ha_sum : ∀ r∈S,∑ n∈Icc N (2*N),a n*eC ((n:ℝ)*θ r) =
   ∑ q∈Q,eC ((q:ℝ)*θ r):=fun r _=>by
  simp only [a,ite_mul,one_mul,zero_mul,← sum_filter]
  congr 1;ext q;simp only [mem_filter]
  exact ⟨fun h=>h.2,fun h=>⟨(mem_filter.mp (hQ h)).1,h⟩⟩
 have ha_l2 : ∑ n∈Icc N (2*N),‖a n‖^2=(Q.card:ℝ):=by
  have h1 : ∑ n∈Icc N (2*N),‖a n‖^2=∑ _n∈(Icc N (2*N)).filter (·∈Q),(1:ℝ):=by
   rw [sum_filter]
   refine scong rfl fun n _=>by simp only [a];split_ifs <;> simp
  rw [h1,sum_const,nsmul_eq_mul,mul_one]
  congr 2;ext q;simp only [mem_filter]
  exact ⟨fun h=>h.2,fun h=>⟨(mem_filter.mp (hQ h)).1,h⟩⟩
 have hrhs_le : ∑ r∈S,‖∑ q∈Q,eC ((q:ℝ)*θ r)‖^2≤ 48*(M:ℝ)^2*(Q.card:ℝ):=by
  have h1 : ∑ r∈S,‖∑ q∈Q,eC ((q:ℝ)*θ r)‖^2 ≤
    (4*(N:ℝ)+8*((4*M^2:ℕ):ℝ))*(Q.card:ℝ):=by
   rw [← ha_l2]
   calc ∑ r∈S,‖∑ q∈Q,eC ((q:ℝ)*θ r)‖^2
       = ∑ r∈S,‖∑ n∈Icc N (2*N),a n*eC ((n:ℝ)*θ r)‖^2 :=
         scong rfl fun r hr=>by rw [ha_sum r hr]
     _ ≤ _:=hls
  have h4N : (N:ℝ)≤ 4*(M:ℝ)^2:=by exact_mod_cast hmed_hi
  have hcoeff : 4*(N:ℝ)+8*((4*M^2:ℕ):ℝ)≤ 48*(M:ℝ)^2:=by push_cast;linarith
  exact h1.trans (mlmr hcoeff hQpos.le)
 have hlhs_ge : (P.card:ℝ)*(Q.card:ℝ)^2≤ ∑ r∈S,‖∑ q∈Q,eC ((q:ℝ)*θ r)‖^2:=by
  have hsum:=sls fun p hp =>
   card_sq_le_sum_eChar_sq_mod_prime p (mem_filter.mp (hP hp)).2
    (by have:=(mem_Icc.mp (mem_filter.mp (hP hp)).1).1;omega)
    Q (fun q hq=>by
     have hp2M:=(mem_Icc.mp (mem_filter.mp (hP hp)).1).2
     have hqN:=(mem_Icc.mp (mem_filter.mp (hQ hq)).1).1
     omega)
    (fun q hq=>(mem_filter.mp (hQ hq)).2) (hgood p hp)
  rw [sum_const,nsmul_eq_mul] at hsum
  simpa only [S,θ,sum_sigma] using hsum
 have hPQ : (P.card:ℝ)*(Q.card:ℝ)≤ 48*(M:ℝ)^2:=by
  have h1 : (P.card:ℝ)*(Q.card:ℝ)*(Q.card:ℝ)≤ 48*(M:ℝ)^2*(Q.card:ℝ):=by linarith [hlhs_ge.trans hrhs_le]
  exact le_of_mul_le_mul_right h1 hQpos
 have hlogN_le : log N≤ 3*log M:=by
  have hNM3 : (N:ℝ)≤ (M:ℝ)^(3:ℕ):=by
   have hM3 : 4*M^2≤ M^3:=by
    calc 4*M^2≤ M*M^2:=Nat.mul_le_mul_right _ hM4
      _ = M^3:=by ring
   exact_mod_cast hmed_hi.trans hM3
  calc log N≤ log ((M:ℝ)^(3:ℕ)):=log_le_log hNpos hNM3
    _ = 3*log M:=by rw [log_pow];norm_num
 have hMN_rpow : (M:ℝ)/(N:ℝ)≤ (M:ℝ)^(-(1:ℝ)/100):=by
  rw [div_le_iff₀ hNpos,neg_div,rpow_neg hMpos.le]
  calc (M:ℝ)=(M:ℝ)^(-(1:ℝ)/100)*(M:ℝ)^((101:ℝ)/100):=by
        rw [← rpow_add hMpos];norm_num
    _ = ((M:ℝ)^((1:ℝ)/100))⁻¹*(M:ℝ)^((101:ℝ)/100):=by rw [neg_div,rpow_neg hMpos.le]
    _ ≤ ((M:ℝ)^((1:ℝ)/100))⁻¹*(N:ℝ) :=
        mlml hmed_lo (inv_nonneg.mpr (rpnn hMpos.le _))
 have hlogN_nn : 0≤ log N:=log_nonneg (by exact_mod_cast (by omega : 1≤ N))
 calc ((P.card:ℝ)*log M/(M:ℝ))*((Q.card:ℝ)*log N/(N:ℝ))
     = ((P.card:ℝ)*(Q.card:ℝ))*(log M*log N/((M:ℝ)*(N:ℝ))):=by ring
   _ ≤ (48*(M:ℝ)^2)*(log M*log N/((M:ℝ)*(N:ℝ))) :=
       mlmr hPQ (dnn (mnn hlogM_nn hlogN_nn) (mul_pos hMpos hNpos).le)
   _ = 48*log M*log N*((M:ℝ)/(N:ℝ)):=by field_simp
   _ ≤ 48*log M*(3*log M)*(M:ℝ)^(-(1:ℝ)/100) :=
       mlm (mlml hlogN_le (mnn (by norm_num) hlogM_nn))
         hMN_rpow (dnn hMpos.le hNpos.le) (by positivity)
   _ = 144*(log M)^2*(M:ℝ)^(-(1:ℝ)/100):=by ring
lemma sI34 (n:ℕ) :
  ∑ k∈Icc 1 n,(k:ℝ)^(-(3:ℝ)/4)≤ 4*(n:ℝ)^((1:ℝ)/4):=by
 have hstep : ∀ k : ℕ,1≤ k →
   (k:ℝ)^(-(3:ℝ)/4)≤ 4*((k:ℝ)^((1:ℝ)/4) - ((k - 1:ℕ):ℝ)^((1:ℝ)/4)):=by
  intro k hk
  have hk_pos : (0:ℝ)< k:=by exact_mod_cast hk
  have hkm1 : ((k - 1:ℕ):ℝ)=(k:ℝ) - 1:=by simpa using (Nat.cast_sub hk : ((k - 1:ℕ):ℝ)=(k:ℝ) - (1:ℕ))
  have hamgm:=Real.geom_mean_le_arith_mean2_weighted (by norm_num : (0:ℝ)≤ 1/4)
   (by norm_num : (0:ℝ)≤ 3/4) (ncnn (k - 1)) hk_pos.le (by norm_num)
  rw [hkm1] at hamgm
  have hdiff : (1:ℝ)≤ 4*((k:ℝ) - ((k - 1:ℕ):ℝ)^((1:ℝ)/4)*(k:ℝ)^((3:ℝ)/4)):=by rw [hkm1];linarith
  have hk34_pos : 0< (k:ℝ)^((3:ℝ)/4):=rppos hk_pos _
  have hneg : (k:ℝ)^(-(3:ℝ)/4)=1/(k:ℝ)^((3:ℝ)/4):=by rw [neg_div,rpow_neg hk_pos.le,one_div]
  rw [hneg,div_le_iff₀ hk34_pos]
  have hprod : 4*((k:ℝ)^((1:ℝ)/4) - ((k - 1:ℕ):ℝ)^((1:ℝ)/4))*(k:ℝ)^((3:ℝ)/4) =
    4*((k:ℝ) - ((k - 1:ℕ):ℝ)^((1:ℝ)/4)*(k:ℝ)^((3:ℝ)/4)):=by
   have hk1 : (k:ℝ)^((1:ℝ)/4)*(k:ℝ)^((3:ℝ)/4)=(k:ℝ):=by rw [← rpow_add hk_pos];norm_num
   linarith [show 4*((k:ℝ)^((1:ℝ)/4) - ((k - 1:ℕ):ℝ)^((1:ℝ)/4))*(k:ℝ)^((3:ℝ)/4) =
    4*((k:ℝ)^((1:ℝ)/4)*(k:ℝ)^((3:ℝ)/4) - ((k - 1:ℕ):ℝ)^((1:ℝ)/4)*(k:ℝ)^((3:ℝ)/4)) by ring]
  linarith
 induction n with
 | zero=>simp
 | succ m ih =>
  have hIcc : Icc 1 (m+1)=insert (m+1) (Icc 1 m):=by ext x;simp only [mem_Icc,mem_insert];omega
  have hnot : m+1 ∉ Icc 1 m:=by simp
  rw [hIcc,sum_insert hnot]
  have h1:=hstep (m+1) (by omega)
  simp only [Nat.add_sub_cancel] at h1
  linarith
noncomputable def c34:ℝ:=
 ∏ p∈(Icc 1 84).filter zzB,max 1 (3*(p:ℝ)^((3:ℝ)/4)/((p:ℝ) - 1))
lemma c34_ge_one : 1≤ c34:=by
 unfold c34
 exact Finset.one_le_prod fun _ _=>le_max_left _ _
lemma tpo_rp (q:ℕ) (hq : 1≤ q) (hsq : Squarefree q) :
  (3:ℝ)^q.primeFactors.card/(q.totient:ℝ)≤ c34*(q:ℝ)^(-(3:ℝ)/4):=by
 have hq_pos : (0:ℝ)< q:=by exact_mod_cast hq
 have hq34_pos : 0< (q:ℝ)^((3:ℝ)/4):=rppos hq_pos _
 rw [neg_div,rpow_neg hq_pos.le,← div_eq_mul_inv,le_div_iff₀ hq34_pos]
 have htot:=squarefree_totient_eq_prod hsq
 have hqprod : (q:ℝ)=∏ p∈q.primeFactors,(p:ℝ):=by rw [← Nat.cast_prod];exact_mod_cast (Nat.prod_primeFactors_of_squarefree hsq).symm
 have hq34 : (q:ℝ)^((3:ℝ)/4)=∏ p∈q.primeFactors,(p:ℝ)^((3:ℝ)/4):=by rw [hqprod,← Real.finsetProd_rpow _ _ (fun _ _=>ncnn _)]
 have hlhs : (3:ℝ)^q.primeFactors.card/(q.totient:ℝ)*(q:ℝ)^((3:ℝ)/4) =
   ∏ p∈q.primeFactors,(3*(p:ℝ)^((3:ℝ)/4)/((p:ℝ) - 1)):=by
  rw [htot,hq34,← prod_const (b:=(3:ℝ))]
  rw [div_mul_eq_mul_div,← prod_mul_distrib,← prod_div_distrib]
 rw [hlhs]
 set S_lo:=q.primeFactors.filter (·≤ 84)
 set S_hi:=q.primeFactors.filter (fun p=>¬ p≤ 84)
 have hsplit : ∏ p∈q.primeFactors,(3*(p:ℝ)^((3:ℝ)/4)/((p:ℝ) - 1)) =
   (∏ p∈S_lo,(3*(p:ℝ)^((3:ℝ)/4)/((p:ℝ) - 1))) *
   (∏ p∈S_hi,(3*(p:ℝ)^((3:ℝ)/4)/((p:ℝ) - 1))) :=
  (prod_filter_mul_prod_filter_not q.primeFactors (·≤ 84) _).symm
 rw [hsplit]
 have hhi_le : ∏ p∈S_hi,(3*(p:ℝ)^((3:ℝ)/4)/((p:ℝ) - 1))≤ 1:=by
  refine prod_le_one (fun p hp=>?_) (fun p hp=>?_)
  ·
   have hp2 : (2:ℝ)≤ p:=by exact_mod_cast (zzE (mem_filter.mp hp).1).two_le
   exact dnn (mnn (by norm_num) (rpnn (by linarith) _)) (by linarith)
  ·
   have hp85 : (85:ℝ)≤ p:=by exact_mod_cast (by have:=(mem_filter.mp hp).2;omega : 85≤ p)
   rw [div_le_one (by linarith)]
   have hpow4 : (3*(p:ℝ)^((3:ℝ)/4))^(4:ℕ)≤ ((p:ℝ) - 1)^(4:ℕ):=by
    have h1 : (3*(p:ℝ)^((3:ℝ)/4))^(4:ℕ)=81*(p:ℝ)^(3:ℕ):=by
     rw [mul_pow,← rpow_natCast ((p:ℝ)^((3:ℝ)/4)),← rpow_mul (by linarith)]
     norm_num
    rw [h1]
    have hdiff : ((p:ℝ) - 1)^(4:ℕ) - 81*(p:ℝ)^(3:ℕ) =
      (p:ℝ)^(3:ℕ)*((p:ℝ) - 85)+6*(p:ℝ)^2 - 4*(p:ℝ)+1:=by ring
    have hp3_nn : 0≤ (p:ℝ)^(3:ℕ)*((p:ℝ) - 85):=mnn (by positivity) (by linarith)
    nlinarith
   by_contra hlt;push Not at hlt
   have hgt:=pow_lt_pow_left₀ hlt (by linarith) (by norm_num : 4≠0)
   linarith
 have hlo_le : ∏ p∈S_lo,(3*(p:ℝ)^((3:ℝ)/4)/((p:ℝ) - 1))≤ c34:=by
  have hsub : S_lo⊆(Icc 1 84).filter zzB:=fun p hp=>by
   have hp1:=mem_filter.mp hp
   have hpr:=zzE hp1.1
   exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.one_le,hp1.2⟩,hpr⟩
  have hprod_le : ∏ p∈S_lo,max 1 (3*(p:ℝ)^((3:ℝ)/4)/((p:ℝ) - 1))≤ c34:=by
   unfold c34
   rw [← prod_sdiff hsub]
   have h1 : 1≤ ∏ p∈((Icc 1 84).filter zzB) \ S_lo,
     max 1 (3*(p:ℝ)^((3:ℝ)/4)/((p:ℝ) - 1)):=Finset.one_le_prod fun _ _=>le_max_left _ _
   have h2 : 0≤ ∏ p∈S_lo,max 1 (3*(p:ℝ)^((3:ℝ)/4)/((p:ℝ) - 1)) :=
    pnnf fun _ _=>le_trans zero_le_one (le_max_left _ _)
   nlinarith
  calc ∏ p∈S_lo,(3*(p:ℝ)^((3:ℝ)/4)/((p:ℝ) - 1))
      ≤ ∏ p∈S_lo,max 1 (3*(p:ℝ)^((3:ℝ)/4)/((p:ℝ) - 1)):=by
        refine prod_le_prod (fun p hp=>?_) (fun _ _=>le_max_right _ _)
        have hp2 : (2:ℝ)≤ p:=by exact_mod_cast (zzE (mem_filter.mp hp).1).two_le
        exact dnn (mnn (by norm_num) (rpnn (by linarith) _)) (by linarith)
    _ ≤ c34:=hprod_le
 have hlo_nn : 0≤ ∏ p∈S_lo,(3*(p:ℝ)^((3:ℝ)/4)/((p:ℝ) - 1)) :=
  pnnf fun p hp=>by
   have hp2 : (2:ℝ)≤ p:=by exact_mod_cast (zzE (mem_filter.mp hp).1).two_le
   exact dnn (mnn (by norm_num) (rpnn (by linarith) _)) (by linarith)
 calc (∏ p∈S_lo,(3*(p:ℝ)^((3:ℝ)/4)/((p:ℝ) - 1))) *
       (∏ p∈S_hi,(3*(p:ℝ)^((3:ℝ)/4)/((p:ℝ) - 1)))
     ≤ (∏ p∈S_lo,(3*(p:ℝ)^((3:ℝ)/4)/((p:ℝ) - 1)))*1:=mlml hhi_le hlo_nn
   _ ≤ c34:=by linarith
noncomputable def divC18:ℝ:= (20:ℝ)^(256:ℝ)
lemma divC18_pos : 0< divC18:=rppos (by norm_num) _
lemma card_divisors_le_rpow (q:ℕ) (hq : 1≤ q) :
  (q.divisors.card:ℝ)≤ divC18*(q:ℝ)^((1:ℝ)/8):=by
 have hq0 : q≠0:=by omega
 have hq_pos : (0:ℝ)< q:=by exact_mod_cast hq
 have hdiv_eq : (q.divisors.card:ℝ)=∏ p∈q.primeFactors,((q.factorization p:ℝ)+1):=by
  have h1:=Nat.card_divisors hq0
  rw [h1,Nat.cast_prod]
  refine pcong rfl fun p _=>by push_cast;rfl
 have hq_fact : (q:ℝ)=∏ p∈q.primeFactors,(p:ℝ)^(q.factorization p):=by
  have h1:=Nat.prod_factorization_pow_eq_self hq0
  rw [Finsupp.prod,Nat.support_factorization] at h1
  exact_mod_cast h1.symm
 have hq18 : (q:ℝ)^((1:ℝ)/8)=∏ p∈q.primeFactors,((p:ℝ)^((1:ℝ)/8))^(q.factorization p):=by
  rw [hq_fact,← Real.finsetProd_rpow _ _ (fun _ _=>pnn (ncnn _) _)]
  refine pcong rfl fun p _=>?_
  rw [← rpow_natCast,← rpow_mul (ncnn _),mul_comm,
    rpow_mul (ncnn _),rpow_natCast]
 rw [← div_le_iff₀ (rppos hq_pos _),hdiv_eq,hq18,← prod_div_distrib]
 set S_lo:=q.primeFactors.filter (·< 256)
 set S_hi:=q.primeFactors.filter (fun p=>¬ p< 256)
 rw [← prod_filter_mul_prod_filter_not q.primeFactors (·< 256)]
 have hhi_le : ∏ p∈S_hi,(((q.factorization p:ℝ)+1)/((p:ℝ)^((1:ℝ)/8))^(q.factorization p))≤ 1:=by
  refine prod_le_one (fun _ _=>by positivity) (fun p hp=>?_)
  have hp256 : (256:ℝ)≤ (p:ℝ):=by exact_mod_cast (by have:=(mem_filter.mp hp).2;omega : 256≤ p)
  have hp18 : (2:ℝ)≤ (p:ℝ)^((1:ℝ)/8):=by
   have h256 : (256:ℝ)^((1:ℝ)/8)=2:=by
    rw [show (256:ℝ)=(2:ℝ)^(8:ℕ) by norm_num,← rpow_natCast,← rpow_mul (by norm_num)]
    norm_num
   rw [← h256]
   exact rple (by norm_num) hp256 (by norm_num)
  have hpow_ge : ((q.factorization p:ℝ)+1)≤ ((p:ℝ)^((1:ℝ)/8))^(q.factorization p):=by
   have h2k : q.factorization p+1≤ 2^(q.factorization p):=Nat.lt_two_pow_self
   calc ((q.factorization p:ℝ)+1)≤ (2:ℝ)^(q.factorization p):=by exact_mod_cast h2k
     _ ≤ ((p:ℝ)^((1:ℝ)/8))^(q.factorization p):=plpl (by norm_num) hp18 _
  exact (div_le_one (pow_pos (by linarith) _)).mpr hpow_ge
 have hlog2 : (1:ℝ)/2≤ log 2:=by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have hexp1 : exp 1< 4:=lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hsq : (exp ((1:ℝ)/2))^2=exp 1:=by rw [sq,← Real.exp_add];norm_num
  nlinarith [exp_pos ((1:ℝ)/2)]
 have hlo_le : ∏ p∈S_lo,(((q.factorization p:ℝ)+1)/((p:ℝ)^((1:ℝ)/8))^(q.factorization p))≤ divC18:=by
  have hterm : ∀ p∈S_lo,
    ((q.factorization p:ℝ)+1)/((p:ℝ)^((1:ℝ)/8))^(q.factorization p)≤ 20:=by
   intro p hp
   have hp2 : (2:ℝ)≤ (p:ℝ):=by exact_mod_cast (zzE (mem_filter.mp hp).1).two_le
   set k:=q.factorization p
   have h218 : (2:ℝ)^((1:ℝ)/8)≤ (p:ℝ)^((1:ℝ)/8) :=
    rple (by norm_num) hp2 (by norm_num)
   have hden_ge : 1+(k:ℝ)/16≤ ((p:ℝ)^((1:ℝ)/8))^k:=by
    have h1 : 1+(k:ℝ)/16≤ exp ((k:ℝ)*(log 2/8)):=by
     have:=Real.add_one_le_exp ((k:ℝ)*(log 2/8))
     have hkm : (k:ℝ)/16≤ (k:ℝ)*(log 2/8):=by nlinarith [ncnn (α:=ℝ) k]
     linarith
    have h2 : exp ((k:ℝ)*(log 2/8))=((2:ℝ)^((1:ℝ)/8))^k:=by
     rw [← rpow_natCast,← rpow_mul (by norm_num),Real.rpow_def_of_pos (by norm_num : (0:ℝ)< 2)]
     congr 1;ring
    calc 1+(k:ℝ)/16≤ ((2:ℝ)^((1:ℝ)/8))^k:=by linarith
      _ ≤ ((p:ℝ)^((1:ℝ)/8))^k:=plpl (by positivity) h218 k
   rw [div_le_iff₀ (by linarith [ncnn (α:=ℝ) k])]
   nlinarith [ncnn (α:=ℝ) k]
  have hcard_le : S_lo.card≤ 256:=by
   calc S_lo.card≤ (range 256).card :=
         card_le_card (fun p hp=>mem_range.mpr (mem_filter.mp hp).2)
     _ = 256:=card_range 256
  calc ∏ p∈S_lo,(((q.factorization p:ℝ)+1)/((p:ℝ)^((1:ℝ)/8))^(q.factorization p))
      ≤ ∏ _p∈S_lo,(20:ℝ):=prod_le_prod (fun _ _=>by positivity) hterm
    _ = (20:ℝ)^S_lo.card:=prod_const _
    _ = (20:ℝ)^(S_lo.card:ℝ):=(rpow_natCast 20 _).symm
    _ ≤ divC18:=rplex (by norm_num) (by exact_mod_cast hcard_le)
 have hlo_nn : 0≤ ∏ p∈S_lo,(((q.factorization p:ℝ)+1)/((p:ℝ)^((1:ℝ)/8))^(q.factorization p)) :=
  pnnf fun _ _=>by positivity
 calc (∏ p∈S_lo,_)*(∏ p∈S_hi,_)≤ (∏ p∈S_lo,_)*1:=mlml hhi_le hlo_nn
   _ ≤ divC18:=by linarith
noncomputable def Wp (K p s:ℕ):ℝ:=
 (1/(((K/4)*p:ℕ):ℝ)) *
  ∑ a∈Icc 1 ((K/4)*p),∑ b∈Icc ((K/4)*p) (4*K*p),
   if a+b=s then (1:ℝ) else 0
lemma Wp_nonneg (K p s:ℕ) : 0≤ Wp K p s:=by
 unfold Wp
 refine mnn (by positivity) (snn fun _ _=>snn fun _ _=>?_)
 split_ifs <;> norm_num
lemma Wp_le_one (K p s:ℕ) (hK : 64≤ K) (hp : 1≤ p) : Wp K p s≤ 1:=by
 unfold Wp
 set L₁:=(K/4)*p
 have hL₁ : 1≤ L₁:=Nat.mul_pos (by omega) hp
 have hL₁_pos : (0:ℝ)< L₁:=by exact_mod_cast hL₁
 have hinner : ∀ a∈Icc 1 L₁,
   ∑ b∈Icc L₁ (4*K*p),(if a+b=s then (1:ℝ) else 0)≤ 1:=fun a _=>by
  by_cases hmem : a≤ s∧s - a∈Icc L₁ (4*K*p)
  ·
   have hsum : ∑ b∈Icc L₁ (4*K*p),(if a+b=s then (1:ℝ) else 0)=1:=by
    rw [sum_eq_single (s - a)]
    · rw [if_pos (by omega)]
    · intro b _ hne;rw [if_neg (by omega)]
    · intro hnot;exact absurd hmem.2 hnot
   linarith
  ·
   have hsum : ∑ b∈Icc L₁ (4*K*p),(if a+b=s then (1:ℝ) else 0)=0:=by
    refine Finset.sum_eq_zero fun b hb=>if_neg fun hab=>hmem ⟨by omega,by rwa [show s - a=b by omega]⟩
   linarith
 calc (1/(L₁:ℝ))*∑ a∈Icc 1 L₁,∑ b∈Icc L₁ (4*K*p),(if a+b=s then (1:ℝ) else 0)
     ≤ (1/(L₁:ℝ))*∑ _a∈Icc 1 L₁,(1:ℝ) :=
       mlml (sls hinner) (by positivity)
   _ = (1/(L₁:ℝ))*(L₁:ℝ):=by rw [sum_const,Nat.card_Icc];simp
   _ = 1:=one_div_mul_cancel hL₁_pos.ne'
lemma Wp_eq_one (K p s:ℕ) (hK : 64≤ K) (hp : 1≤ p) (hlo : K*p≤ s) (hhi : s≤ 4*K*p) :
  Wp K p s=1:=by
 unfold Wp
 set L₁:=(K/4)*p
 have hL₁ : 1≤ L₁:=Nat.mul_pos (by omega) hp
 have hL₁_pos : (0:ℝ)< L₁:=by exact_mod_cast hL₁
 have h2L₁ : 2*L₁≤ K*p:=by
  have : 2*(K/4)≤ K:=by omega
  calc 2*L₁=(2*(K/4))*p:=by ring
    _ ≤ K*p:=Nat.mul_le_mul_right p this
 have hinner : ∀ a∈Icc 1 L₁,
   ∑ b∈Icc L₁ (4*K*p),(if a+b=s then (1:ℝ) else 0)=1:=fun a ha=>by
  have ha_bd:=mem_Icc.mp ha
  have hmem : s - a∈Icc L₁ (4*K*p):=mem_Icc.mpr ⟨by omega,by omega⟩
  rw [sum_eq_single (s - a)]
  · rw [if_pos (by omega)]
  · intro b _ hne;rw [if_neg (by omega)]
  · intro hnot;exact absurd hmem hnot
 rw [scong rfl hinner,sum_const,Nat.card_Icc]
 simp [hL₁_pos.ne']
lemma Wp_eq_zero_of_gt (K p s:ℕ) (_hK : 64≤ K) (hs : 5*K*p< s) : Wp K p s=0:=by
 unfold Wp
 have hsum0 : ∑ a∈Icc 1 ((K/4)*p),∑ b∈Icc ((K/4)*p) (4*K*p),
   (if a+b=s then (1:ℝ) else 0)=0:=by
  refine Finset.sum_eq_zero fun a ha=>Finset.sum_eq_zero fun b hb=>if_neg ?_
  have ha2:=(mem_Icc.mp ha).2
  have hb2:=(mem_Icc.mp hb).2
  have hL₁_le : (K/4)*p≤ K*p:=Nat.mul_le_mul_right p (Nat.div_le_self K 4)
  have h5 : K*p+4*K*p=5*K*p:=by ring
  omega
 rw [hsum0,mul_zero]
noncomputable def WpHat (K p:ℕ) (ξ:ℝ):ℂ:=
 ∑ s∈Icc 1 (5*K*p),(Wp K p s:ℂ)*eC ((s:ℝ)*ξ)
lemma WpHat_eq_sum_of_le (K p B:ℕ) (hK : 64≤ K) (hB : 5*K*p≤ B) (ξ:ℝ) :
  ∑ s∈Icc 1 B,(Wp K p s:ℂ)*eC ((s:ℝ)*ξ)=WpHat K p ξ:=by
 unfold WpHat
 symm
 refine sum_subset (fun s hs=>mem_Icc.mpr ⟨(mem_Icc.mp hs).1,(mem_Icc.mp hs).2.trans hB⟩) ?_
 intro s hs hnot
 have hgt : 5*K*p< s:=by
  have:=mem_Icc.mp hs
  by_contra hle;push Not at hle
  exact hnot (mem_Icc.mpr ⟨this.1,hle⟩)
 rw [Wp_eq_zero_of_gt K p s hK hgt,ofReal_zero,zero_mul]
lemma WpHat_eq_prod (K p:ℕ) (_hK : 64≤ K) (_hp : 1≤ p) (ξ:ℝ) :
  WpHat K p ξ=(1/(((K/4)*p:ℕ):ℂ)) *
   (∑ a∈Icc 1 ((K/4)*p),eC ((a:ℝ)*ξ)) *
   (∑ b∈Icc ((K/4)*p) (4*K*p),eC ((b:ℝ)*ξ)):=by
 unfold WpHat Wp
 set L₁:=(K/4)*p
 have hL₁_le : L₁≤ K*p:=Nat.mul_le_mul_right p (Nat.div_le_self K 4)
 have hrew : ∑ s∈Icc 1 (5*K*p),
    (((1/(L₁:ℝ))*∑ a∈Icc 1 L₁,∑ b∈Icc L₁ (4*K*p),
      if a+b=s then (1:ℝ) else 0:ℝ):ℂ)*eC ((s:ℝ)*ξ) =
   (1/(L₁:ℂ))*∑ s∈Icc 1 (5*K*p),
    ∑ a∈Icc 1 L₁,∑ b∈Icc L₁ (4*K*p),
     (if a+b=s then eC ((s:ℝ)*ξ) else 0):=by
  rw [mul_sum]
  refine scong rfl fun s _=>?_
  rw [ofReal_mul,ofReal_div,ofReal_one,ofReal_natCast,
    mul_assoc,ofReal_sum,sum_mul]
  congr 1
  refine scong rfl fun a _=>?_
  rw [ofReal_sum,sum_mul]
  refine scong rfl fun b _=>?_
  split_ifs <;> simp
 rw [hrew,sum_comm]
 have hswap : ∑ a∈Icc 1 L₁,∑ s∈Icc 1 (5*K*p),
    ∑ b∈Icc L₁ (4*K*p),(if a+b=s then eC ((s:ℝ)*ξ) else 0) =
   ∑ a∈Icc 1 L₁,∑ b∈Icc L₁ (4*K*p),
    eC ((a:ℝ)*ξ)*eC ((b:ℝ)*ξ):=by
  refine scong rfl fun a ha=>?_
  rw [sum_comm]
  refine scong rfl fun b hb=>?_
  have ha_bd:=mem_Icc.mp ha
  have hb_bd:=mem_Icc.mp hb
  have h5 : K*p+4*K*p=5*K*p:=by ring
  have hmem : a+b∈Icc 1 (5*K*p):=mem_Icc.mpr ⟨by omega,by omega⟩
  rw [sum_eq_single (a+b)]
  · rw [if_pos rfl,← eCa];congr 1;push_cast;ring
  · intro s _ hne;exact if_neg (Ne.symm hne)
  · intro hnot;exact absurd hmem hnot
 rw [hswap]
 have hprod : ∑ a∈Icc 1 L₁,∑ b∈Icc L₁ (4*K*p),
    eC ((a:ℝ)*ξ)*eC ((b:ℝ)*ξ) =
   (∑ a∈Icc 1 L₁,eC ((a:ℝ)*ξ)) *
   (∑ b∈Icc L₁ (4*K*p),eC ((b:ℝ)*ξ)):=by
  rw [sum_mul]
  refine scong rfl fun a _=>(mul_sum _ _ _).symm
 rw [hprod,← mul_assoc]
lemma norm_WpHat_le_trivial (K p:ℕ) (hK : 64≤ K) (hp : 1≤ p) (ξ:ℝ) :
  ‖WpHat K p ξ‖≤ 4*(K:ℝ)*(p:ℝ):=by
 rw [WpHat_eq_prod K p hK hp ξ,norm_mul,norm_mul]
 set L₁:=(K/4)*p
 have hL₁ : 1≤ L₁:=Nat.mul_pos (by omega) hp
 have hL₁_pos : (0:ℝ)< L₁:=by exact_mod_cast hL₁
 have h1 : ‖(1:ℂ)/(L₁:ℂ)‖=1/(L₁:ℝ):=by rw [norm_div,norm_one,Complex.norm_natCast]
 have h2 : ‖∑ a∈Icc 1 L₁,eC ((a:ℝ)*ξ)‖≤ (L₁:ℝ):=by
  calc _ ≤ ∑ _a∈Icc 1 L₁,‖eC ((_:ℝ)*ξ)‖:=norm_sum_le _ _
    _ = (L₁:ℝ):=by simp [neC,Nat.card_Icc]
 have h3 : ‖∑ b∈Icc L₁ (4*K*p),eC ((b:ℝ)*ξ)‖≤ 4*(K:ℝ)*(p:ℝ):=by
  have hcard : (Icc L₁ (4*K*p)).card≤ 4*K*p:=by rw [Nat.card_Icc];omega
  calc _ ≤ ∑ _b∈Icc L₁ (4*K*p),‖eC ((_:ℝ)*ξ)‖:=norm_sum_le _ _
    _ = ((Icc L₁ (4*K*p)).card:ℝ):=by simp [neC]
    _ ≤ 4*(K:ℝ)*(p:ℝ):=by exact_mod_cast hcard
 rw [h1]
 calc 1/(L₁:ℝ)*‖∑ a∈Icc 1 L₁,eC ((a:ℝ)*ξ)‖ *
       ‖∑ b∈Icc L₁ (4*K*p),eC ((b:ℝ)*ξ)‖
     ≤ 1/(L₁:ℝ)*(L₁:ℝ)*(4*(K:ℝ)*(p:ℝ)) :=
       mlm (mlml h2 (by positivity)) h3 (nrmnn _) (by positivity)
   _ = 4*(K:ℝ)*(p:ℝ):=by field_simp
lemma norm_sum_Icc_eChar_le (a b:ℕ) (ξ:ℝ) (hξ : 0< dI ξ) :
  ‖∑ n∈Icc a b,eC ((n:ℝ)*ξ)‖≤ 1/(2*dI ξ):=by
 by_cases hab : b< a
 ·
  have : Icc a b=∅:=Finset.Icc_eq_empty_of_lt hab
  rw [this,Finset.sum_empty,norm_zero];positivity
 push Not at hab
 have hrew : ∑ n∈Icc a b,eC ((n:ℝ)*ξ) =
   ∑ k∈range (b+1 - a),eC ((((a:ℤ)+(k:ℤ):ℤ):ℝ)*ξ):=by
  refine sum_bij (fun n _=>n - a) (fun n hn=>mem_range.mpr (by have:=mem_Icc.mp hn;omega))
   (fun n₁ hn₁ n₂ hn₂ h=>by have:=mem_Icc.mp hn₁;have:=mem_Icc.mp hn₂;omega)
   (fun k hk=>⟨a+k,mem_Icc.mpr ⟨by omega,by have:=mem_range.mp hk;omega⟩,by omega⟩)
   (fun n hn=>by
    have:=(mem_Icc.mp hn).1
    congr 1;congr 1
    exact_mod_cast (by omega : (n:ℤ)=(a:ℤ)+((n - a:ℕ):ℤ)))
 rw [hrew]
 exact norm_sum_eChar_range_le (a:ℤ) (b+1 - a) ξ hξ
lemma norm_WpHat_le_inv_distSq (K p:ℕ) (hK : 64≤ K) (hp : 1≤ p) (ξ:ℝ) (hξ : 0< dI ξ) :
  ‖WpHat K p ξ‖≤ 2/((K:ℝ)*(p:ℝ)*(dI ξ)^2):=by
 rw [WpHat_eq_prod K p hK hp ξ,norm_mul,norm_mul]
 set L₁:=(K/4)*p
 have hL₁_ge : (K:ℝ)*(p:ℝ)/8≤ (L₁:ℝ):=by
  have h1 : K≤ 8*(K/4):=by omega
  have h2 : K*p≤ 8*L₁:=by
   calc K*p≤ (8*(K/4))*p:=Nat.mul_le_mul_right p h1
     _ = 8*L₁:=by ring
  have h3 : (K:ℝ)*(p:ℝ)≤ 8*(L₁:ℝ):=by exact_mod_cast h2
  linarith
 have hL₁_pos : (0:ℝ)< L₁:=by
  have : 0< (K:ℝ)*(p:ℝ)/8:=by positivity
  linarith
 have h1 : ‖(1:ℂ)/(L₁:ℂ)‖=1/(L₁:ℝ):=by rw [norm_div,norm_one,Complex.norm_natCast]
 have h2:=norm_sum_Icc_eChar_le 1 L₁ ξ hξ
 have h3:=norm_sum_Icc_eChar_le L₁ (4*K*p) ξ hξ
 rw [h1]
 calc 1/(L₁:ℝ)*‖∑ a∈Icc 1 L₁,eC ((a:ℝ)*ξ)‖ *
       ‖∑ b∈Icc L₁ (4*K*p),eC ((b:ℝ)*ξ)‖
     ≤ 1/(L₁:ℝ)*(1/(2*dI ξ))*(1/(2*dI ξ)) :=
       mlm (mlml h2 (by positivity)) h3 (nrmnn _) (by positivity)
   _ = 1/(4*(L₁:ℝ)*(dI ξ)^2):=by ring
   _ ≤ 1/(4*((K:ℝ)*(p:ℝ)/8)*(dI ξ)^2) :=
       odle (by positivity) (by nlinarith [sq_nonneg (dI ξ)])
   _ = 2/((K:ℝ)*(p:ℝ)*(dI ξ)^2):=by ring
noncomputable def D_trig (K M:ℕ) (P : Finset ℕ) (θ:ℝ):ℂ:=
 ∑ s∈Icc 1 (10*K*M),
  ((∑ p∈P,((if p ∣ s then (1:ℝ) else 0) - 1/(p:ℝ))*Wp K p s:ℝ):ℂ)*eC ((s:ℝ)*θ)
lemma D_trig_eq_sum_WpHat (K M:ℕ) (hK : 64≤ K) (hM : 1≤ M) (P : Finset ℕ)
  (hP : P⊆Icc M (2*M)) (θ:ℝ) :
  D_trig K M P θ=∑ p∈P,(1/(p:ℂ))*∑ a∈Icc 1 (p - 1),WpHat K p (θ - (a:ℝ)/(p:ℝ)):=by
 unfold D_trig
 have hinner : ∀ s∈Icc 1 (10*K*M),
   ((∑ p∈P,((if p ∣ s then (1:ℝ) else 0) - 1/(p:ℝ))*Wp K p s:ℝ):ℂ)*eC ((s:ℝ)*θ) =
   ∑ p∈P,(1/(p:ℂ))*∑ a∈Icc 1 (p - 1),
    (Wp K p s:ℂ)*eC ((s:ℝ)*(θ - (a:ℝ)/(p:ℝ))):=by
  intro s _
  rw [ofReal_sum,sum_mul]
  refine scong rfl fun p hp=>?_
  have hp1 : 1≤ p:=by have:=(mem_Icc.mp (hP hp)).1;omega
  have hp_pos : (0:ℝ)< p:=by exact_mod_cast hp1
  have hp_neC : (p:ℂ)≠0:=by exact_mod_cast (by omega : p≠0)
  have horth : ∑ a∈Icc 1 (p - 1),eC (-((s:ℝ)*(a:ℝ)/(p:ℝ))) =
    (if p ∣ s then (p:ℂ) else 0) - 1:=by
   have hfull:=sum_eChar_div_nat p hp1 (-(s:ℤ))
   have hrange : range p=insert 0 (Icc 1 (p - 1)):=by ext a;simp only [mem_range,mem_insert,mem_Icc];omega
   have h0not : (0:ℕ) ∉ Icc 1 (p - 1):=by simp
   rw [hrange,sum_insert h0not] at hfull
   have ha0 : eC (((0:ℕ):ℝ)*((-(s:ℤ):ℤ):ℝ)/(p:ℝ))=1:=by simp [eC0]
   rw [ha0] at hfull
   have hsum_eq : ∑ a∈Icc 1 (p - 1),eC ((a:ℝ)*((-(s:ℤ):ℤ):ℝ)/(p:ℝ)) =
     ∑ a∈Icc 1 (p - 1),eC (-((s:ℝ)*(a:ℝ)/(p:ℝ))) :=
    scong rfl fun a _=>by congr 1;push_cast;ring
   rw [hsum_eq] at hfull
   have hdvd : ((p:ℤ) ∣ -(s:ℤ))↔p ∣ s:=by rw [dvd_neg];exact_mod_cast Iff.rfl
   simp only [hdvd] at hfull
   exact eq_sub_of_add_eq' hfull
  have hcoeff : (((if p ∣ s then (1:ℝ) else 0) - 1/(p:ℝ):ℝ):ℂ) =
    (1/(p:ℂ))*∑ a∈Icc 1 (p - 1),eC (-((s:ℝ)*(a:ℝ)/(p:ℝ))):=by
   rw [horth]
   split_ifs
   · push_cast;field_simp
   · push_cast;field_simp;ring
  calc ((((if p ∣ s then (1:ℝ) else 0) - 1/(p:ℝ))*Wp K p s:ℝ):ℂ)*eC ((s:ℝ)*θ)
      = ((((if p ∣ s then (1:ℝ) else 0) - 1/(p:ℝ):ℝ):ℂ))*((Wp K p s:ℂ)*eC ((s:ℝ)*θ)):=by rw [ofReal_mul];ring
    _ = (1/(p:ℂ))*(∑ a∈Icc 1 (p - 1),eC (-((s:ℝ)*(a:ℝ)/(p:ℝ)))) *
          ((Wp K p s:ℂ)*eC ((s:ℝ)*θ)):=by rw [hcoeff]
    _ = (1/(p:ℂ))*∑ a∈Icc 1 (p - 1),
          (Wp K p s:ℂ)*eC ((s:ℝ)*(θ - (a:ℝ)/(p:ℝ))):=by
        rw [mul_assoc,sum_mul]
        congr 1
        refine scong rfl fun a _=>?_
        have he : eC (-((s:ℝ)*(a:ℝ)/(p:ℝ)))*eC ((s:ℝ)*θ) =
            eC ((s:ℝ)*(θ - (a:ℝ)/(p:ℝ))):=by
          rw [← eCa];congr 1;ring
        calc eC (-((s:ℝ)*(a:ℝ)/(p:ℝ)))*((Wp K p s:ℂ)*eC ((s:ℝ)*θ))
            = (Wp K p s:ℂ)*(eC (-((s:ℝ)*(a:ℝ)/(p:ℝ)))*eC ((s:ℝ)*θ)):=by ring
          _ = (Wp K p s:ℂ)*eC ((s:ℝ)*(θ - (a:ℝ)/(p:ℝ))):=by rw [he]
 rw [scong rfl hinner,sum_comm]
 refine scong rfl fun p hp=>?_
 rw [← mul_sum]
 congr 1
 rw [sum_comm]
 refine scong rfl fun a _=>?_
 have hp2M : p≤ 2*M:=(mem_Icc.mp (hP hp)).2
 exact WpHat_eq_sum_of_le K p (10*K*M) hK (by nlinarith) _
lemma n_orth (K M:ℕ) (hK : 64≤ K) (hM : pM0≤ M)
  (P Q : Finset ℕ)
  (hP : P⊆(Icc M (2*M)).filter zzB)
  (hQ : Q⊆(Icc (K*M) (2*(K*M))).filter zzB)
  (hgood : ∀ p∈P,∀ q₁∈Q,∀ q₂∈Q,p ∣ q₁+q₂→q₁=q₂) :
  (Q.card:ℝ)^2*((P.card:ℝ)/(2*(M:ℝ))) ≤
   (1/((64*K*M:ℕ):ℝ))*∑ j∈range (64*K*M),
    ‖∑ q∈Q,eC ((q:ℝ)*((j:ℝ)/((64*K*M:ℕ):ℝ)))‖^2 *
     ‖D_trig K M P ((j:ℝ)/((64*K*M:ℕ):ℝ))‖:=by
 set L:=64*K*M
 have hM_big : (2^16)^100≤ M:=(le_max_right _ _).trans hM
 have hM3 : 3≤ M:=by
  have : 3≤ (2^16)^100:=by
   calc 3≤ 2^16:=by norm_num
     _ ≤ (2^16)^100:=Nat.le_self_pow (by norm_num) (2^16)
  omega
 have hL_pos : 0< L:=by positivity
 have hL_posR : (0:ℝ)< L:=by positivity
 have hndvd : ∀ p∈P,∀ q₁∈Q,∀ q₂∈Q,¬ (p ∣ q₁+q₂):=by
  intro p hp q₁ hq₁ q₂ hq₂ hd
  have hp_mem:=mem_filter.mp (hP hp)
  have hq₁_mem:=mem_filter.mp (hQ hq₁)
  have heq:=hgood p hp q₁ hq₁ q₂ hq₂ hd
  subst heq
  have h2q : p ∣ 2*q₁:=by simpa [two_mul] using hd
  rcases hp_mem.2.dvd_mul.mp h2q with h2 | hq
  · have:=(mem_Icc.mp hp_mem.1).1;have:=Nat.le_of_dvd (by omega) h2;omega
  ·
   rcases hq₁_mem.2.eq_one_or_self_of_dvd p hq with h1 | hself
   · exact hp_mem.2.ne_one h1
   ·
    have hp2M:=(mem_Icc.mp hp_mem.1).2
    have hqKM:=(mem_Icc.mp hq₁_mem.1).1
    have : 2*M< K*M:=by nlinarith
    omega
 set coeff : ℕ→ℝ:=fun s=>∑ p∈P,((if p ∣ s then (1:ℝ) else 0) - 1/(p:ℝ))*Wp K p s
 have hid : (1/(L:ℂ))*∑ j∈range L,
    (∑ q∈Q,eC ((q:ℝ)*((j:ℝ)/(L:ℝ))))^2 *
     starRingEnd ℂ (D_trig K M P ((j:ℝ)/(L:ℝ))) =
   -(((Q.card:ℝ)^2*∑ p∈P,(1/(p:ℝ)):ℝ):ℂ):=by
  have hexp : ∑ j∈range L,
     (∑ q∈Q,eC ((q:ℝ)*((j:ℝ)/(L:ℝ))))^2 *
      starRingEnd ℂ (D_trig K M P ((j:ℝ)/(L:ℝ))) =
    ∑ q₁∈Q,∑ q₂∈Q,∑ s∈Icc 1 (10*K*M),
     (coeff s:ℂ)*∑ j∈range L,
      eC ((j:ℝ)*((((q₁+q₂:ℕ):ℤ) - (s:ℤ):ℤ):ℝ)/(L:ℝ)):=by
   have hterm : ∀ j∈range L,
     (∑ q∈Q,eC ((q:ℝ)*((j:ℝ)/(L:ℝ))))^2 *
      starRingEnd ℂ (D_trig K M P ((j:ℝ)/(L:ℝ))) =
     ∑ q₁∈Q,∑ q₂∈Q,∑ s∈Icc 1 (10*K*M),
      (coeff s:ℂ)*eC ((j:ℝ)*((((q₁+q₂:ℕ):ℤ) - (s:ℤ):ℤ):ℝ)/(L:ℝ)):=by
    intro j _
    rw [sq,sum_mul,sum_mul]
    refine scong rfl fun q₁ _=>?_
    rw [mul_sum,sum_mul]
    refine scong rfl fun q₂ _=>?_
    unfold D_trig
    rw [map_sum,mul_sum]
    refine scong rfl fun s _=>?_
    rw [map_mul,conj_ofReal,eCj]
    have he : eC ((q₁:ℝ)*((j:ℝ)/(L:ℝ)))*eC ((q₂:ℝ)*((j:ℝ)/(L:ℝ))) *
      eC (-((s:ℝ)*((j:ℝ)/(L:ℝ)))) =
      eC ((j:ℝ)*((((q₁+q₂:ℕ):ℤ) - (s:ℤ):ℤ):ℝ)/(L:ℝ)):=by
     rw [← eCa,← eCa];congr 1;push_cast;ring
    calc eC ((q₁:ℝ)*((j:ℝ)/(L:ℝ)))*eC ((q₂:ℝ)*((j:ℝ)/(L:ℝ))) *
          ((coeff s:ℂ)*eC (-((s:ℝ)*((j:ℝ)/(L:ℝ)))))
        = (coeff s:ℂ)*(eC ((q₁:ℝ)*((j:ℝ)/(L:ℝ)))*eC ((q₂:ℝ)*((j:ℝ)/(L:ℝ))) *
            eC (-((s:ℝ)*((j:ℝ)/(L:ℝ))))):=by ring
      _ = _:=by rw [he]
   rw [scong rfl hterm,sum_comm]
   refine scong rfl fun q₁ _=>?_
   rw [sum_comm]
   refine scong rfl fun q₂ _=>?_
   rw [sum_comm]
   refine scong rfl fun s _=>(mul_sum _ _ _).symm
  rw [hexp]
  have hinner : ∀ q₁∈Q,∀ q₂∈Q,
    ∑ s∈Icc 1 (10*K*M),(coeff s:ℂ) *
     ∑ j∈range L,eC ((j:ℝ)*((((q₁+q₂:ℕ):ℤ) - (s:ℤ):ℤ):ℝ)/(L:ℝ)) =
    (L:ℂ)*(-((∑ p∈P,1/(p:ℝ):ℝ):ℂ)):=by
   intro q₁ hq₁ q₂ hq₂
   have hq₁_bd:=mem_Icc.mp (mem_filter.mp (hQ hq₁)).1
   have hq₂_bd:=mem_Icc.mp (mem_filter.mp (hQ hq₂)).1
   have hmem : q₁+q₂∈Icc 1 (10*K*M):=mem_Icc.mpr ⟨by nlinarith,by nlinarith⟩
   rw [sum_eq_single (q₁+q₂)]
   ·
    rw [sum_eChar_div_nat L hL_pos,if_pos (by simp)]
    have hcs : coeff (q₁+q₂)=-(∑ p∈P,1/(p:ℝ)):=by
     simp only [coeff,← Finset.sum_neg_distrib]
     refine scong rfl fun p hp=>?_
     have hp_bd:=mem_Icc.mp (mem_filter.mp (hP hp)).1
     have hwp:=Wp_eq_one K p (q₁+q₂) hK (by omega) (by nlinarith) (by nlinarith)
     rw [if_neg (hndvd p hp q₁ hq₁ q₂ hq₂),hwp];ring
    rw [hcs,Complex.ofReal_neg];ring
   ·
    intro s hs hne
    rw [sum_eChar_div_nat L hL_pos,if_neg]
    · ring
    ·
     intro hd
     obtain ⟨t,ht⟩:=hd
     have hs_bd:=mem_Icc.mp hs
     have ht0 : t=0:=by
      by_contra htne
      have h1 : (1:ℤ)≤ |t| := Int.one_le_abs htne
      have habs : (L:ℤ)≤ |(L:ℤ)*t| := by rw [abs_mul,abs_of_pos (by exact_mod_cast hL_pos)];nlinarith
      have hlt : |(((q₁+q₂:ℕ):ℤ) - (s:ℤ))| < (L:ℤ):=by
       have hq12 : (((q₁+q₂:ℕ):ℤ))≤ 4*(K:ℤ)*(M:ℤ):=by
        have : q₁+q₂≤ 4*K*M:=by nlinarith [hq₁_bd.2,hq₂_bd.2]
        exact_mod_cast this
       have hs_hi : (s:ℤ)≤ 10*(K:ℤ)*(M:ℤ):=by exact_mod_cast hs_bd.2
       have hL_eq : (L:ℤ)=64*(K:ℤ)*(M:ℤ):=by simp only [L];push_cast;ring
       have hKM_pos : (0:ℤ)< (K:ℤ)*(M:ℤ):=by positivity
       rw [abs_lt];constructor <;> nlinarith
      linarith [show |(((q₁+q₂:ℕ):ℤ) - (s:ℤ))| = |(L:ℤ)*t| by rw [ht]]
     rw [ht0,mul_zero] at ht
     exact hne (by omega)
   · intro hnot;exact absurd hmem hnot
  have hsumQ : ∑ q₁∈Q,∑ q₂∈Q,∑ s∈Icc 1 (10*K*M),(coeff s:ℂ) *
     ∑ j∈range L,eC ((j:ℝ)*((((q₁+q₂:ℕ):ℤ) - (s:ℤ):ℤ):ℝ)/(L:ℝ)) =
    (L:ℂ)*(-(((Q.card:ℝ)^2*∑ p∈P,(1/(p:ℝ)):ℝ):ℂ)):=by
   rw [scong rfl fun q₁ hq₁=>scong rfl fun q₂ hq₂=>hinner q₁ hq₁ q₂ hq₂]
   simp only [sum_const,nsmul_eq_mul,ofReal_mul,ofReal_pow,ofReal_natCast]
   ring
  rw [hsumQ]
  have hLne : (L:ℂ)≠0:=by exact_mod_cast hL_pos.ne'
  field_simp
 have hnorm_id : (Q.card:ℝ)^2*∑ p∈P,(1/(p:ℝ)) ≤
   (1/(L:ℝ))*∑ j∈range L,
    ‖∑ q∈Q,eC ((q:ℝ)*((j:ℝ)/(L:ℝ)))‖^2*‖D_trig K M P ((j:ℝ)/(L:ℝ))‖:=by
  have h1:=congrArg norm hid
  rw [norm_neg,norm_real,Real.norm_eq_abs,
    abs_of_nonneg (mnn (sq_nonneg _) (snn fun _ _=>by positivity))] at h1
  rw [← h1,norm_mul,norm_div,norm_one,Complex.norm_natCast]
  refine mlml ?_ (by positivity)
  calc ‖∑ j∈range L,(∑ q∈Q,eC ((q:ℝ)*((j:ℝ)/(L:ℝ))))^2 *
          starRingEnd ℂ (D_trig K M P ((j:ℝ)/(L:ℝ)))‖
      ≤ ∑ j∈range L,‖(∑ q∈Q,eC ((q:ℝ)*((j:ℝ)/(L:ℝ))))^2 *
          starRingEnd ℂ (D_trig K M P ((j:ℝ)/(L:ℝ)))‖:=norm_sum_le _ _
    _ = ∑ j∈range L,‖∑ q∈Q,eC ((q:ℝ)*((j:ℝ)/(L:ℝ)))‖^2 *
          ‖D_trig K M P ((j:ℝ)/(L:ℝ))‖:=by
        refine scong rfl fun j _=>by rw [norm_mul,norm_pow,RCLike.norm_conj]
 have hP_lb : (P.card:ℝ)/(2*(M:ℝ))≤ ∑ p∈P,(1/(p:ℝ)):=by
  calc (P.card:ℝ)/(2*(M:ℝ))=∑ _p∈P,(1/(2*(M:ℝ))):=by
        rw [sum_const,nsmul_eq_mul];ring
    _ ≤ ∑ p∈P,(1/(p:ℝ)):=sls fun p hp=>by
        have hp_bd:=mem_Icc.mp (mem_filter.mp (hP hp)).1
        exact odle (by exact_mod_cast (by omega : 0< p)) (by exact_mod_cast hp_bd.2)
 exact (mlml hP_lb (sq_nonneg _)).trans hnorm_id
noncomputable def nCC:ℝ:= 80*(36+1+24*c34+48*c34*divC18+2400)
lemma nCC_pos : 0< nCC:=by
 unfold nCC
 have hc:=c34_ge_one
 have hd:=divC18_pos
 nlinarith
lemma nHI_mb (M q m:ℕ) (a:ℤ) (θ β:ℝ)
  (hM : pM0≤ M) (hq1 : 1≤ q) (hq_le : q≤ ⌊(M:ℝ)^((1:ℝ)/2)⌋₊)
  (hcop : Int.gcd a q=1) (hθ_eq : β=θ - (a:ℝ)/(q:ℝ))
  (hβ_le : |β| ≤ 1/((q:ℝ)*(M:ℝ)^((1:ℝ)/2)))
  (hm1 : 1≤ m) (hm_le : (m:ℝ)≤ (M:ℝ)^((1:ℝ)/50)) :
  let D:=sieveD M
  ‖nHI D M ((m:ℝ)*θ)‖ ≤
   (sG D * |sS D (q/zzA m q)|) *
    ‖∑ n∈Icc M (2*M),eC ((n:ℝ)*((m:ℝ)*β))‖ +
   sG D*(D:ℝ)^2*(30*(M:ℝ)^((1:ℝ)/2)*(m:ℝ)):=by
 intro D
 have hM_bg : bN0≤ M:=(le_max_left _ _).trans hM
 have hM80 : 2^80≤ M:=bN0_ge.trans hM_bg
 have hM_gt1 : 1< M:=lt_of_lt_of_le (by norm_num : 1< 2^80) hM80
 have hMpos : (0:ℝ)< M:=by exact_mod_cast (by omega : 0< M)
 have hMge1 : (1:ℝ)≤ M:=by exact_mod_cast (by omega : 1≤ M)
 have hq_pos : (0:ℝ)< q:=by exact_mod_cast hq1
 obtain ⟨hD2,hD_le,_,_,_⟩:=sD_bd M hM80
 have hGpos : 0< sG D:=sG_pos D (by omega)
 have hD2_le : (D:ℝ)^2≤ (M:ℝ)^((1:ℝ)/20):=by
  calc (D:ℝ)^2≤ ((M:ℝ)^((1:ℝ)/40))^2:=plpl (ncnn _) hD_le 2
    _ = (M:ℝ)^((1:ℝ)/20):=by rw [← rpow_natCast,← rpow_mul hMpos.le];norm_num
 set d:=zzA m q
 have hd_pos : 0< d:=Nat.gcd_pos_of_pos_left q hm1
 set q':=q/d
 have hq'1 : 1≤ q':=Nat.div_pos (Nat.le_of_dvd hq1 (Nat.gcd_dvd_right m q)) hd_pos
 set a':ℤ:= ((m/d:ℕ):ℤ)*a
 have hcop' : Int.gcd a' q'=1:=by
  have hc1 : (m/d).Coprime q':=Nat.coprime_div_gcd_div_gcd hd_pos
  have hc2 : a.natAbs.Coprime q' :=
   (Nat.Coprime.symm (by simpa [Int.gcd] using hcop)).coprime_dvd_left (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right m q)) |>.symm
  have ha' : a'.natAbs=(m/d)*a.natAbs:=by simp only [a'];rw [Int.natAbs_mul,Int.natAbs_natCast]
  rw [Int.gcd,ha']
  exact (hc1.mul_left hc2).gcd_eq_one
 have harg : (m:ℝ)*θ=(a':ℝ)/(q':ℝ)+(m:ℝ)*β:=by
  have hd_mul_q : d*q'=q:=Nat.mul_div_cancel' (Nat.gcd_dvd_right m q)
  have hd_mul_m : d*(m/d)=m:=Nat.mul_div_cancel' (Nat.gcd_dvd_left m q)
  have hd_ne : (d:ℝ)≠0:=by exact_mod_cast hd_pos.ne'
  have hq'_ne : (q':ℝ)≠0:=by exact_mod_cast (by omega : q'≠0)
  have hq_eq : (q:ℝ)=(d:ℝ)*(q':ℝ):=by exact_mod_cast hd_mul_q.symm
  have hm_eq : (m:ℝ)=(d:ℝ)*((m/d:ℕ):ℝ):=by exact_mod_cast hd_mul_m.symm
  have ha'_eq : (a':ℝ)=((m/d:ℕ):ℝ)*(a:ℝ):=by simp only [a',Int.cast_mul,Int.cast_natCast]
  rw [hθ_eq,ha'_eq,hq_eq,hm_eq];field_simp;ring
 have hβ_check : (D:ℝ)^2 * |(m:ℝ)*β| ≤ 1/(4*(q':ℝ)):=by
  have hM_huge : (4:ℝ)*(M:ℝ)^((1:ℝ)/20)*(M:ℝ)^((1:ℝ)/50)≤ (M:ℝ)^((1:ℝ)/2):=by
   have h1 : (4:ℝ)≤ (M:ℝ)^((43:ℝ)/100):=by
    have h216 : ((2^16:ℕ):ℝ)^(100:ℕ)≤ (M:ℝ):=by exact_mod_cast (le_max_right _ _).trans hM
    have hpow:=rple (by positivity) h216 (by norm_num : (0:ℝ)≤ 43/100)
    rw [← rpow_natCast,← rpow_mul (by positivity)] at hpow
    have hge : ((2^16:ℕ):ℝ)^(1:ℝ)≤ ((2^16:ℕ):ℝ)^(((100:ℕ):ℝ)*((43:ℝ)/100)) :=
     rplex (by norm_num) (by norm_num)
    rw [rpow_one] at hge
    have h4le : (4:ℝ)≤ ((2^16:ℕ):ℝ):=by norm_num
    linarith
   calc (4:ℝ)*(M:ℝ)^((1:ℝ)/20)*(M:ℝ)^((1:ℝ)/50)
       ≤ (M:ℝ)^((43:ℝ)/100)*(M:ℝ)^((1:ℝ)/20)*(M:ℝ)^((1:ℝ)/50) :=
         mlmr (mlmr h1 (rpnn hMpos.le _)) (rpnn hMpos.le _)
     _ = (M:ℝ)^((1:ℝ)/2):=by rw [← rpow_add hMpos,← rpow_add hMpos];congr 1;norm_num
  have hq'_le_q : (q':ℝ)≤ (q:ℝ):=by exact_mod_cast Nat.div_le_self q d
  rw [abs_mul,abs_of_nonneg (ncnn m)]
  calc (D:ℝ)^2*((m:ℝ) * |β|)
      ≤ (M:ℝ)^((1:ℝ)/20)*((M:ℝ)^((1:ℝ)/50)*(1/((q:ℝ)*(M:ℝ)^((1:ℝ)/2)))) :=
        mlm hD2_le (mlm hm_le hβ_le (ann _) (by positivity)) (by positivity) (by positivity)
    _ ≤ 1/(4*(q:ℝ)):=by
        rw [le_div_iff₀ (by positivity)]
        have hne : (q:ℝ)*(M:ℝ)^((1:ℝ)/2)≠0:=by positivity
        calc (M:ℝ)^((1:ℝ)/20)*((M:ℝ)^((1:ℝ)/50)*(1/((q:ℝ)*(M:ℝ)^((1:ℝ)/2))))*(4*(q:ℝ))
            = (4*(M:ℝ)^((1:ℝ)/20)*(M:ℝ)^((1:ℝ)/50))/(M:ℝ)^((1:ℝ)/2):=by field_simp
          _ ≤ 1:=(div_le_one (rppos hMpos _)).mpr hM_huge
    _ ≤ 1/(4*(q':ℝ)):=odle (by positivity) (by linarith)
 have happrox:=nHI_sub D M q' a' ((m:ℝ)*β) (by omega) hq'1 hcop' hβ_check
 rw [← harg] at happrox
 have herr_bd : (q':ℝ)+2+4*pi*(M:ℝ) * |(m:ℝ)*β| + 2*pi*(D:ℝ)^2 * |(m:ℝ)*β| ≤
   30*(M:ℝ)^((1:ℝ)/2)*(m:ℝ):=by
  have hq'_le : (q':ℝ)≤ (M:ℝ)^((1:ℝ)/2) :=
   ((Nat.cast_le (α:=ℝ)).mpr ((Nat.div_le_self q d).trans hq_le)).trans (Nat.floor_le (by positivity))
  have hm1R : (1:ℝ)≤ (m:ℝ):=by exact_mod_cast hm1
  have hM12_ge1 : (1:ℝ)≤ (M:ℝ)^((1:ℝ)/2):=Real.one_le_rpow hMge1 (by norm_num)
  have hMmβ : (M:ℝ) * |(m:ℝ)*β| ≤ (M:ℝ)^((1:ℝ)/2)*(m:ℝ):=by
   rw [abs_mul,abs_of_nonneg (ncnn m)]
   have hq1R : (1:ℝ)≤ q:=by exact_mod_cast hq1
   have hβ1 : |β| ≤ 1/(M:ℝ)^((1:ℝ)/2):=hβ_le.trans
    (odle (rppos hMpos _)
     (by nlinarith [rppos hMpos ((1:ℝ)/2)]))
   calc (M:ℝ)*((m:ℝ) * |β|)
       ≤ (M:ℝ)*((m:ℝ)*(1/(M:ℝ)^((1:ℝ)/2))) :=
         mlml (mlml hβ1 (ncnn m)) hMpos.le
     _ = ((M:ℝ)/(M:ℝ)^((1:ℝ)/2))*(m:ℝ):=by ring
     _ = (M:ℝ)^((1:ℝ)/2)*(m:ℝ):=by congr 1;rw [div_eq_iff (rppos hMpos _).ne',← rpow_add hMpos];norm_num
  have hD2_le_M : (D:ℝ)^2≤ (M:ℝ):=hD2_le.trans (by
   calc (M:ℝ)^((1:ℝ)/20)≤ (M:ℝ)^(1:ℝ):=rplex hMge1 (by norm_num)
     _ = (M:ℝ):=rpow_one _)
  have hpi_le : pi< 4:=lt_trans Real.pi_lt_d2 (by norm_num)
  have hD2mβ : (D:ℝ)^2 * |(m:ℝ)*β| ≤ (M:ℝ)^((1:ℝ)/2)*(m:ℝ) :=
   (mlmr hD2_le_M (ann _)).trans hMmβ
  have h4pi : 4*pi*((M:ℝ) * |(m:ℝ)*β|)≤ 16*((M:ℝ)^((1:ℝ)/2)*(m:ℝ)) :=
   mlm (by linarith) hMmβ (by positivity) (by norm_num)
  have h2pi : 2*pi*((D:ℝ)^2 * |(m:ℝ)*β|)≤ 8*((M:ℝ)^((1:ℝ)/2)*(m:ℝ)) :=
   mlm (by linarith) hD2mβ (by positivity) (by norm_num)
  have hMm_ge1 : (1:ℝ)≤ (M:ℝ)^((1:ℝ)/2)*(m:ℝ):=by nlinarith
  have hq'_Mm : (q':ℝ)≤ (M:ℝ)^((1:ℝ)/2)*(m:ℝ):=by nlinarith
  linarith only [h4pi,h2pi,hMm_ge1,hq'_Mm]
 have htri:=norm_sub_norm_le (nHI D M ((m:ℝ)*θ))
  (((sG D*sS D q':ℝ):ℂ)*∑ n∈Icc M (2*M),eC ((n:ℝ)*((m:ℝ)*β)))
 rw [norm_mul,norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos hGpos] at htri
 have herr_mul:=mlml herr_bd (mnn hGpos.le (sq_nonneg (D:ℝ)))
 linarith only [happrox,htri,herr_mul]
lemma cpf_st (K M q:ℕ) (a:ℤ) (θ β:ℝ)
  (hK : 64≤ K) (hM : pM0≤ M) (hK_hi : (K:ℝ)≤ (M:ℝ)^((1:ℝ)/100))
  (P : Finset ℕ) (hP : P⊆(Icc M (2*M)).filter zzB)
  (hq1 : 1≤ q) (hq_le : q≤ ⌊(M:ℝ)^((1:ℝ)/2)⌋₊) (hcop : Int.gcd a q=1)
  (hθ_eq : β=θ - (a:ℝ)/(q:ℝ))
  (hβ_le : |β| ≤ 1/((q:ℝ)*(M:ℝ)^((1:ℝ)/2))) :
  let δ:ℝ:= (K:ℝ)^(-(1:ℝ)/3)
  let H:ℕ:= ⌊1/(2*δ)⌋₊
  let D:ℕ:= sieveD M
  ((P.filter (fun p : ℕ=>dI ((p:ℝ)*θ)≤ δ)).card:ℝ)*sG D ≤
   37*(K:ℝ)^(-(1:ℝ)/24)*(M:ℝ) +
   24*δ*∑ h∈Icc 1 (H - 1),
    (sG D * |sS D (q/zzA h q)|) *
     ‖∑ n∈Icc M (2*M),eC ((n:ℝ)*((h:ℝ)*β))‖:=by
 intro δ H D
 have hM_bg : bN0≤ M:=(le_max_left _ _).trans hM
 have hM80 : 2^80≤ M:=bN0_ge.trans hM_bg
 have hM_gt1 : 1< M:=lt_of_lt_of_le (by norm_num : 1< 2^80) hM80
 have hMpos : (0:ℝ)< M:=by exact_mod_cast (by omega : 0< M)
 have hMge1 : (1:ℝ)≤ M:=by exact_mod_cast (by omega : 1≤ M)
 have hlogM_pos : 0< log M:=log_pos (by exact_mod_cast hM_gt1)
 have hKpos : (0:ℝ)< K:=by positivity
 have hK64R : (64:ℝ)≤ K:=by exact_mod_cast hK
 have hq_pos : (0:ℝ)< q:=by exact_mod_cast hq1
 have hδ_pos : 0< δ:=rppos hKpos _
 have hδ_le4 : δ≤ 1/4:=by
  have h64 : (64:ℝ)^(-(1:ℝ)/3)=1/4:=by
   rw [show (64:ℝ)=(4:ℝ)^(3:ℕ) by norm_num,← rpow_natCast,
     ← rpow_mul (by norm_num),show ((3:ℕ):ℝ)*(-(1:ℝ)/3)=-1 by norm_num,
     rpow_neg_one,one_div]
  rw [← h64];exact Real.rpow_le_rpow_of_nonpos (by norm_num) hK64R (by norm_num)
 have hH_ge2 : 2≤ H:=Nat.le_floor (show (2:ℝ)≤ 1/(2*δ) by rw [le_div_iff₀ (by positivity)];linarith)
 have hH_le : (H:ℝ)≤ 1/(2*δ):=Nat.floor_le (by positivity)
 have hδH_le : δ*(H:ℝ)≤ 1/2:=by
  have:=mlml hH_le hδ_pos.le
  have hne : δ≠0:=hδ_pos.ne'
  calc δ*(H:ℝ)≤ δ*(1/(2*δ)):=this
    _ = 1/2:=by field_simp
 have h1_div_δ : 1/δ=(K:ℝ)^((1:ℝ)/3):=by simp only [δ,neg_div,rpow_neg hKpos.le,one_div,inv_inv]
 have hH_le_M : (H:ℝ)≤ (M:ℝ)^((1:ℝ)/300):=by
  have hK13 : (K:ℝ)^((1:ℝ)/3)≤ (M:ℝ)^((1:ℝ)/300):=by
   have h1:=rple hKpos.le hK_hi (by norm_num : (0:ℝ)≤ 1/3)
   rw [← rpow_mul hMpos.le] at h1
   simpa only [show ((1:ℝ)/100)*((1:ℝ)/3)=(1:ℝ)/300 by norm_num] using h1
  calc (H:ℝ)≤ (1/δ)/2:=by linarith [show 1/(2*δ)=(1/δ)/2 by ring]
    _ ≤ (K:ℝ)^((1:ℝ)/3):=by rw [h1_div_δ];linarith [rpnn hKpos.le ((1:ℝ)/3)]
    _ ≤ (M:ℝ)^((1:ℝ)/300):=hK13
 obtain ⟨hD2,hD_le,_,_,hG_le⟩:=sD_bd M hM80
 have hGpos : 0< sG D:=sG_pos D (by omega)
 have hD_lt_M : D< M:=by
  have : (D:ℝ)< M:=calc (D:ℝ)≤ (M:ℝ)^((1:ℝ)/40):=hD_le
   _ < (M:ℝ)^(1:ℝ):=Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hM_gt1) (by norm_num)
   _ = M:=rpow_one _
  exact_mod_cast this
 have hD2_le : (D:ℝ)^2≤ (M:ℝ)^((1:ℝ)/20):=by
  calc (D:ℝ)^2≤ ((M:ℝ)^((1:ℝ)/40))^2:=plpl (ncnn _) hD_le 2
    _ = (M:ℝ)^((1:ℝ)/20):=by rw [← rpow_natCast,← rpow_mul hMpos.le];norm_num
 have hfejer_sum : ((P.filter (fun p : ℕ=>dI ((p:ℝ)*θ)≤ δ)).card:ℝ)*sG D ≤
   12*δ*(‖nHI D M 0‖+2*∑ h∈Icc 1 (H - 1),‖nHI D M ((h:ℝ)*θ)‖):=by
  have h1 : ((P.filter (fun p : ℕ=>dI ((p:ℝ)*θ)≤ δ)).card:ℝ)*sG D ≤
    ∑ n∈Icc M (2*M),sN D n*(12*δ*fK H ((n:ℝ)*θ)):=by
   have hsub : P.filter (fun p : ℕ=>dI ((p:ℝ)*θ)≤ δ)⊆Icc M (2*M) :=
    fun p hp=>(mem_filter.mp (hP (mem_filter.mp hp).1)).1
   calc ((P.filter (fun p : ℕ=>dI ((p:ℝ)*θ)≤ δ)).card:ℝ)*sG D
       = ∑ _p∈P.filter (fun p : ℕ=>dI ((p:ℝ)*θ)≤ δ),sG D:=by rw [sum_const,nsmul_eq_mul]
     _ ≤ ∑ p∈P.filter (fun p : ℕ=>dI ((p:ℝ)*θ)≤ δ),
           sN D p*(12*δ*fK H ((p:ℝ)*θ)):=by
         refine sls fun p hp=>?_
         have hp_f:=mem_filter.mp hp
         have hp_mem:=mem_filter.mp (hP hp_f.1)
         have hsift_p : ∀ r∈p.primeFactors,D< r:=fun r hr=>by
           rw [hp_mem.2.primeFactors] at hr;rw [mem_singleton.mp hr]
           exact lt_of_lt_of_le hD_lt_M (mem_Icc.mp hp_mem.1).1
         have hnu_p:=sN_sift D p (by omega) hp_mem.2.one_le hsift_p
         have hfk:=one_le_fejerK_of_distInt_le hδ_pos hδ_le4 ((p:ℝ)*θ) hp_f.2
         rw [hnu_p];nlinarith
     _ ≤ ∑ n∈Icc M (2*M),sN D n*(12*δ*fK H ((n:ℝ)*θ)) :=
         slss hsub fun n _ _ =>
           mnn (sN_nn D n (by omega)) (mnn (by positivity) (fejerK_nonneg H _))
  have h2C : ((∑ n∈Icc M (2*M),sN D n*fK H ((n:ℝ)*θ):ℝ):ℂ) =
    ∑ h∈Finset.Ioo (-(H:ℤ)) (H:ℤ),((1 - |(h:ℝ)| / (H:ℝ):ℝ):ℂ)*nHI D M ((h:ℝ)*θ):=by
   rw [ofReal_sum]
   calc ∑ n∈Icc M (2*M),((sN D n*fK H ((n:ℝ)*θ):ℝ):ℂ)
       = ∑ n∈Icc M (2*M),∑ h∈Finset.Ioo (-(H:ℤ)) (H:ℤ),
           ((1 - |(h:ℝ)| / (H:ℝ):ℝ):ℂ)*((sN D n:ℂ)*eC ((n:ℝ)*((h:ℝ)*θ))):=by
         refine scong rfl fun n _=>?_
         rw [ofReal_mul,fejerK_eq_sum H (by omega),mul_sum]
         refine scong rfl fun h _=>?_
         have : (h:ℝ)*((n:ℝ)*θ)=(n:ℝ)*((h:ℝ)*θ):=by ring
         rw [this];ring
     _ = ∑ h∈Finset.Ioo (-(H:ℤ)) (H:ℤ),∑ n∈Icc M (2*M),
           ((1 - |(h:ℝ)| / (H:ℝ):ℝ):ℂ)*((sN D n:ℂ)*eC ((n:ℝ)*((h:ℝ)*θ))) :=
         sum_comm
     _ = _:=scong rfl fun h _=>by unfold nHI;rw [← mul_sum]
  have h2 : ∑ n∈Icc M (2*M),sN D n*fK H ((n:ℝ)*θ) ≤
    ‖nHI D M 0‖+2*∑ h∈Icc 1 (H - 1),‖nHI D M ((h:ℝ)*θ)‖:=by
   have hre:=congrArg Complex.re h2C
   simp only [Complex.ofReal_re] at hre
   rw [hre]
   have hle : (∑ h∈Finset.Ioo (-(H:ℤ)) (H:ℤ),
      ((1 - |(h:ℝ)| / (H:ℝ):ℝ):ℂ)*nHI D M ((h:ℝ)*θ)).re ≤
     ∑ h∈Finset.Ioo (-(H:ℤ)) (H:ℤ),‖nHI D M ((h:ℝ)*θ)‖:=by
    calc _ ≤ ‖∑ h∈Finset.Ioo (-(H:ℤ)) (H:ℤ),
            ((1 - |(h:ℝ)| / (H:ℝ):ℝ):ℂ)*nHI D M ((h:ℝ)*θ)‖:=Complex.re_le_norm _
      _ ≤ ∑ h∈Finset.Ioo (-(H:ℤ)) (H:ℤ),
            ‖((1 - |(h:ℝ)| / (H:ℝ):ℝ):ℂ)*nHI D M ((h:ℝ)*θ)‖:=norm_sum_le _ _
      _ ≤ ∑ h∈Finset.Ioo (-(H:ℤ)) (H:ℤ),‖nHI D M ((h:ℝ)*θ)‖:=by
          refine sls fun h hh=>?_
          rw [norm_mul,norm_real,Real.norm_eq_abs]
          have hmem:=mem_Ioo.mp hh
          have habs_le : |(h:ℝ)| ≤ (H:ℝ):=abs_le.mpr ⟨by exact_mod_cast (by omega : -(H:ℤ)≤ h),by exact_mod_cast (by omega : h≤ H)⟩
          have hw1 : |1 - |(h:ℝ)| / (H:ℝ)| ≤ 1:=by
            have hdiv_nn : 0≤ |(h:ℝ)| / (H:ℝ):=by positivity
            have hdiv_le : |(h:ℝ)| / (H:ℝ)≤ 1:=(div_le_one (by positivity)).mpr habs_le
            rw [abs_of_nonneg (by linarith)];linarith
          calc |1 - |(h:ℝ)| / (H:ℝ)| * ‖nHI D M ((h:ℝ)*θ)‖
              ≤ 1*‖nHI D M ((h:ℝ)*θ)‖:=mlmr hw1 (nrmnn _)
            _ = ‖nHI D M ((h:ℝ)*θ)‖:=one_mul _
   refine hle.trans ?_
   have h0mem : (0:ℤ)∈Finset.Ioo (-(H:ℤ)) (H:ℤ):=mem_Ioo.mpr ⟨by omega,by omega⟩
   rw [← add_sum_erase _ _ h0mem]
   simp only [Int.cast_zero,zero_mul]
   refine ala le_rfl ?_
   let posS : Finset ℤ:=(Icc 1 (H - 1)).image (fun k : ℕ=>(k:ℤ))
   let negS : Finset ℤ:=(Icc 1 (H - 1)).image (fun k : ℕ=>-(k:ℤ))
   have hdisj : Disjoint posS negS:=Finset.disjoint_left.mpr fun x hx1 hx2=>by
    obtain ⟨k1,hk1,rfl⟩:=mem_image.mp hx1
    obtain ⟨k2,hk2,h2⟩:=mem_image.mp hx2
    have:=(mem_Icc.mp hk1).1;have:=(mem_Icc.mp hk2).1;omega
   have hunion : (Finset.Ioo (-(H:ℤ)) (H:ℤ)).erase 0=posS ∪ negS:=by
    ext x;simp only [mem_erase,mem_Ioo,mem_union,posS,negS,mem_image,mem_Icc]
    constructor
    ·
     rintro ⟨hx0,hlo,hhi⟩
     by_cases hp : 0< x
     · left;exact ⟨x.toNat,⟨by omega,by omega⟩,by omega⟩
     · right;exact ⟨(-x).toNat,⟨by omega,by omega⟩,by omega⟩
    · rintro (⟨k,⟨hk1,hk2⟩,rfl⟩ | ⟨k,⟨hk1,hk2⟩,rfl⟩) <;> omega
   have hneg_norm : ∀ k : ℕ,‖nHI D M (-(k:ℝ)*θ)‖=‖nHI D M ((k:ℝ)*θ)‖:=fun k=>by
    have hc : nHI D M (-(k:ℝ)*θ)=starRingEnd ℂ (nHI D M ((k:ℝ)*θ)):=by
     unfold nHI;rw [map_sum]
     refine scong rfl fun n _=>?_
     rw [map_mul,conj_ofReal,eCj];congr 2;ring
    rw [hc,RCLike.norm_conj]
   rw [hunion,Finset.sum_union hdisj,
     sum_image (fun a _ b _ h=>by omega),
     sum_image (fun a _ b _ h=>by omega)]
   simp only [Int.cast_neg,Int.cast_natCast,hneg_norm]
   linarith
  have hfactor : ∑ n∈Icc M (2*M),sN D n*(12*δ*fK H ((n:ℝ)*θ)) =
    12*δ*∑ n∈Icc M (2*M),sN D n*fK H ((n:ℝ)*θ):=by
   rw [mul_sum];refine scong rfl fun _ _=>by ring
  rw [hfactor] at h1
  exact h1.trans (mlml h2 (by positivity))
 have hM_small : (1000:ℝ)*exp 11*log M*(M:ℝ)^((1:ℝ)/20)≤ (M:ℝ)^((1:ℝ)/4):=by
  have hlog:=rlog_rp hMge1 (by norm_num : (0:ℝ)< 1/20)
  have h216 : ((2^16:ℕ):ℝ)^(100:ℕ)≤ (M:ℝ):=by exact_mod_cast (le_max_right _ _).trans hM
  have hM10 : (2:ℝ)^(160:ℕ)≤ (M:ℝ)^((3:ℝ)/20):=by
   have h1:=rple (by positivity) h216 (by norm_num : (0:ℝ)≤ 3/20)
   rw [← rpow_natCast,← rpow_mul (by positivity)] at h1
   have hpow : ((2^16:ℕ):ℝ)^(((100:ℕ):ℝ)*((3:ℝ)/20))=(2:ℝ)^(240:ℕ):=by
    rw [show ((2^16:ℕ):ℝ)=(2:ℝ)^(16:ℕ) by norm_num,← rpow_natCast,
      ← rpow_mul (by norm_num)]
    norm_num
   rw [hpow] at h1
   have hle : (2:ℝ)^(160:ℕ)≤ (2:ℝ)^(240:ℕ):=pow_le_pow_right₀ (by norm_num) (by norm_num)
   linarith
  have hexp11 : exp 11≤ (3:ℝ)^(11:ℕ):=by
   rw [show (11:ℝ)=((11:ℕ):ℝ)*1 by norm_num,Real.exp_nat_mul]
   exact plpl (exp_pos 1).le (lt_trans Real.exp_one_lt_d9 (by norm_num)).le 11
  have hconst : (1000:ℝ)*exp 11*20≤ (2:ℝ)^(160:ℕ):=by
   have h311 : (3:ℝ)^(11:ℕ)≤ (2:ℝ)^(100:ℕ):=by norm_num
   have h2160 : (1000:ℝ)*(2:ℝ)^(100:ℕ)*20≤ (2:ℝ)^(160:ℕ):=by norm_num
   nlinarith
  calc (1000:ℝ)*exp 11*log M*(M:ℝ)^((1:ℝ)/20)
      ≤ (1000:ℝ)*exp 11*((M:ℝ)^((1:ℝ)/20)/(1/20))*(M:ℝ)^((1:ℝ)/20):=by
        have:=mlml hlog (by positivity : 0≤ (1000:ℝ)*exp 11)
        exact mlmr this (rpnn hMpos.le _)
    _ = ((1000:ℝ)*exp 11*20)*((M:ℝ)^((1:ℝ)/20)*(M:ℝ)^((1:ℝ)/20)):=by ring
    _ ≤ (M:ℝ)^((3:ℝ)/20)*((M:ℝ)^((1:ℝ)/20)*(M:ℝ)^((1:ℝ)/20)) :=
        mlmr (hconst.trans hM10) (by positivity)
    _ = (M:ℝ)^((1:ℝ)/4):=by rw [← rpow_add hMpos,← rpow_add hMpos];congr 1;norm_num
 have hnu0 : ‖nHI D M 0‖≤ 3*(M:ℝ):=by
  have happrox:=nHI_sub D M 1 0 0 (by omega) le_rfl (by simp) (by simp)
  simp only [Int.cast_zero,Nat.cast_one,div_one,add_zero,abs_zero,mul_zero,eC0,
   sum_const,Nat.card_Icc,nsmul_eq_mul,mul_one,selbergS_one D (by omega)] at happrox
  have hG1 : sG D*(1/sG D)=1:=mul_one_div_cancel hGpos.ne'
  rw [hG1,ofReal_one,one_mul] at happrox
  have hcard : ‖(((2*M+1 - M:ℕ):ℂ))‖≤ 2*(M:ℝ):=by rw [Complex.norm_natCast];exact_mod_cast (by omega : 2*M+1 - M≤ 2*M)
  have herr : sG D*(D:ℝ)^2*3≤ (M:ℝ):=by
   have hM14_le : (M:ℝ)^((1:ℝ)/4)≤ (M:ℝ):=by
    calc (M:ℝ)^((1:ℝ)/4)≤ (M:ℝ)^(1:ℝ):=rplex hMge1 (by norm_num)
      _ = (M:ℝ):=rpow_one _
   calc sG D*(D:ℝ)^2*3
       ≤ (exp 11*log M)*(M:ℝ)^((1:ℝ)/20)*3 :=
         mlmr (mlm hG_le hD2_le (sq_nonneg _) (by positivity)) (by norm_num)
     _ ≤ (1000:ℝ)*exp 11*log M*(M:ℝ)^((1:ℝ)/20):=by
         have : 0≤ exp 11*log M*(M:ℝ)^((1:ℝ)/20):=by positivity
         linarith
     _ ≤ (M:ℝ)^((1:ℝ)/4):=hM_small
     _ ≤ (M:ℝ):=hM14_le
  have htri:=norm_sub_norm_le (nHI D M 0) (((2*M+1 - M:ℕ):ℂ))
  linarith
 have hterm_h : ∀ h∈Icc 1 (H - 1),
   ‖nHI D M ((h:ℝ)*θ)‖ ≤
    (sG D * |sS D (q/zzA h q)|) *
     ‖∑ n∈Icc M (2*M),eC ((n:ℝ)*((h:ℝ)*β))‖ +
    sG D*(D:ℝ)^2*(30*(M:ℝ)^((1:ℝ)/2)*(H:ℝ)):=by
  intro h hh
  have hh_bd:=mem_Icc.mp hh
  have hh_le_H : (h:ℝ)≤ (H:ℝ):=by exact_mod_cast (by omega : h≤ H)
  have hh_le_M : (h:ℝ)≤ (M:ℝ)^((1:ℝ)/50) :=
   (hh_le_H.trans hH_le_M).trans (rplex hMge1 (by norm_num))
  have h1:=nHI_mb M q h a θ β hM hq1 hq_le hcop hθ_eq hβ_le hh_bd.1 hh_le_M
  dsimp only at h1
  refine h1.trans (ala le_rfl ?_)
  exact mlml (mlml hh_le_H (by positivity)) (mnn hGpos.le (sq_nonneg _))
 have herr_sum_le : 24*δ*∑ _h∈Icc 1 (H - 1),
    sG D*(D:ℝ)^2*(30*(M:ℝ)^((1:ℝ)/2)*(H:ℝ)) ≤
   (K:ℝ)^(-(1:ℝ)/24)*(M:ℝ):=by
  rw [sum_const,Nat.card_Icc,nsmul_eq_mul]
  have hK24 : (M:ℝ)^(-(1:ℝ)/5)≤ (K:ℝ)^(-(1:ℝ)/24):=by
   have h1 : (K:ℝ)^((1:ℝ)/24)≤ (M:ℝ)^((1:ℝ)/5):=by
    calc (K:ℝ)^((1:ℝ)/24)≤ ((M:ℝ)^((1:ℝ)/100))^((1:ℝ)/24) :=
          rple hKpos.le hK_hi (by norm_num)
      _ = (M:ℝ)^((1:ℝ)/2400):=by rw [← rpow_mul hMpos.le];norm_num
      _ ≤ (M:ℝ)^((1:ℝ)/5):=rplex hMge1 (by norm_num)
   rw [neg_div,rpow_neg hMpos.le,neg_div,rpow_neg hKpos.le]
   exact inv_anti₀ (rppos hKpos _) h1
  calc 24*δ*(((H - 1+1 - 1:ℕ):ℝ)*(sG D*(D:ℝ)^2*(30*(M:ℝ)^((1:ℝ)/2)*(H:ℝ))))
      ≤ 24*δ*((H:ℝ)*((exp 11*log M)*(M:ℝ)^((1:ℝ)/20)*(30*(M:ℝ)^((1:ℝ)/2)*(M:ℝ)^((1:ℝ)/300)))):=by
        refine mlml (mlm (by exact_mod_cast (by omega : H - 1+1 - 1≤ H)) ?_ (by positivity) (by positivity)) (by positivity)
        exact mlm (mlm hG_le hD2_le (sq_nonneg _) (by positivity))
          (mlml hH_le_M (by positivity)) (by positivity) (by positivity)
    _ = (δ*(H:ℝ))*(720*exp 11*log M*(M:ℝ)^((1:ℝ)/20)) *
          ((M:ℝ)^((1:ℝ)/2)*(M:ℝ)^((1:ℝ)/300)):=by ring
    _ ≤ (1/2)*(M:ℝ)^((1:ℝ)/4)*((M:ℝ)^((1:ℝ)/2)*(M:ℝ)^((1:ℝ)/300)):=by
        have h720 : 720*exp 11*log M*(M:ℝ)^((1:ℝ)/20)≤ (M:ℝ)^((1:ℝ)/4):=by
          have : 0≤ exp 11*log M*(M:ℝ)^((1:ℝ)/20):=by positivity
          linarith
        exact mlmr (mlm hδH_le h720 (by positivity) (by norm_num)) (by positivity)
    _ ≤ (M:ℝ)^((4:ℝ)/5):=by
        have hnn : 0≤ (M:ℝ)^((1:ℝ)/4)*((M:ℝ)^((1:ℝ)/2)*(M:ℝ)^((1:ℝ)/300)) :=
          mnn (rpnn hMpos.le _) (mnn (rpnn hMpos.le _) (rpnn hMpos.le _))
        have hle1 : (1/2)*(M:ℝ)^((1:ℝ)/4)*((M:ℝ)^((1:ℝ)/2)*(M:ℝ)^((1:ℝ)/300)) ≤
            (M:ℝ)^((1:ℝ)/4)*((M:ℝ)^((1:ℝ)/2)*(M:ℝ)^((1:ℝ)/300)):=by
          linarith only [hnn]
        have hpow : (M:ℝ)^((1:ℝ)/4)*((M:ℝ)^((1:ℝ)/2)*(M:ℝ)^((1:ℝ)/300)) =
            (M:ℝ)^((226:ℝ)/300):=by
          rw [← rpow_add hMpos,← rpow_add hMpos];congr 1;norm_num
        have hexp : (M:ℝ)^((226:ℝ)/300)≤ (M:ℝ)^((4:ℝ)/5) :=
          rplex hMge1 (by norm_num)
        linarith only [hle1,hpow,hexp]
    _ = (M:ℝ)^(-(1:ℝ)/5)*(M:ℝ):=by
        nth_rw 3 [← rpow_one (M:ℝ)]
        rw [← rpow_add hMpos];congr 1;norm_num
    _ ≤ (K:ℝ)^(-(1:ℝ)/24)*(M:ℝ):=mlmr hK24 hMpos.le
 have hδ_le_K24 : δ≤ (K:ℝ)^(-(1:ℝ)/24) :=
  rplex (by linarith) (by norm_num)
 have h0term : 12*δ*‖nHI D M 0‖≤ 36*(K:ℝ)^(-(1:ℝ)/24)*(M:ℝ):=by
  calc 12*δ*‖nHI D M 0‖≤ 12*δ*(3*(M:ℝ)):=mlml hnu0 (by positivity)
    _ = 36*δ*(M:ℝ):=by ring
    _ ≤ 36*(K:ℝ)^(-(1:ℝ)/24)*(M:ℝ) :=
        mlmr (mlml hδ_le_K24 (by norm_num)) hMpos.le
 have htot_sum : 2*∑ h∈Icc 1 (H - 1),‖nHI D M ((h:ℝ)*θ)‖ ≤
   2*(∑ h∈Icc 1 (H - 1),
    (sG D * |sS D (q/zzA h q)|) *
     ‖∑ n∈Icc M (2*M),eC ((n:ℝ)*((h:ℝ)*β))‖ +
    ∑ _h∈Icc 1 (H - 1),
     sG D*(D:ℝ)^2*(30*(M:ℝ)^((1:ℝ)/2)*(H:ℝ))):=by
  rw [← sum_add_distrib]
  exact mlml (sls hterm_h) (by norm_num)
 have h1:=hfejer_sum.trans (mlml (ala le_rfl htot_sum) (by positivity))
 linarith only [h1,h0term,herr_sum_le]
lemma sdg_rp (q B:ℕ) (hq1 : 1≤ q) :
  ∑ m∈Icc 1 B,((q/zzA m q:ℕ):ℝ)^(-(3:ℝ)/4) ≤
   divC18*(B:ℝ)*(q:ℝ)^(-(5:ℝ)/8):=by
 have hq_pos : (0:ℝ)< q:=by exact_mod_cast hq1
 have hrew : ∑ m∈Icc 1 B,((q/zzA m q:ℕ):ℝ)^(-(3:ℝ)/4) =
   (q:ℝ)^(-(3:ℝ)/4)*∑ m∈Icc 1 B,(zzA m q:ℝ)^((3:ℝ)/4):=by
  rw [mul_sum]
  refine scong rfl fun m hm=>?_
  have hd_pos : 0< zzA m q:=Nat.gcd_pos_of_pos_left q (mem_Icc.mp hm).1
  have hdiv_eq : ((q/zzA m q:ℕ):ℝ)=(q:ℝ)/(zzA m q:ℝ):=by
   rw [eq_div_iff (by exact_mod_cast hd_pos.ne')]
   exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right m q)
  rw [hdiv_eq,div_rpow hq_pos.le (by exact_mod_cast hd_pos.le),div_eq_mul_inv,
    ← rpow_neg (by exact_mod_cast hd_pos.le)]
  congr 2;norm_num
 rw [hrew]
 have hfiber : ∑ m∈Icc 1 B,(zzA m q:ℝ)^((3:ℝ)/4) ≤
   ∑ d∈q.divisors,(d:ℝ)^((3:ℝ)/4)*(((Icc 1 B).filter (fun m=>d ∣ m)).card:ℝ):=by
  have hle : ∑ m∈Icc 1 B,(zzA m q:ℝ)^((3:ℝ)/4) ≤
    ∑ m∈Icc 1 B,∑ d∈q.divisors,if d ∣ m then (d:ℝ)^((3:ℝ)/4) else 0:=by
   refine sls fun m _=>?_
   have hd_mem : zzA m q∈q.divisors:=Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right m q,by omega⟩
   have h1:=single_le_sum (f:=fun d=>if d ∣ m then (d:ℝ)^((3:ℝ)/4) else 0)
    (fun d _=>by split_ifs <;> positivity) hd_mem
   rwa [if_pos (Nat.gcd_dvd_left m q)] at h1
  refine hle.trans ?_
  rw [sum_comm]
  refine sls fun d _=>?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
 have hcard_dvd : ∀ d∈q.divisors,(((Icc 1 B).filter (fun m=>d ∣ m)).card:ℝ)≤ (B:ℝ)/(d:ℝ):=by
  intro d hd
  have hd_pos : 0< d:=Nat.pos_of_mem_divisors hd
  have hsub : (Icc 1 B).filter (fun m=>d ∣ m)⊆(Icc 1 (B/d)).image (fun k=>d*k):=by
   intro m hm
   have hm1:=mem_filter.mp hm
   have hm_bd:=mem_Icc.mp hm1.1
   obtain ⟨k,hk⟩:=hm1.2
   refine mem_image.mpr ⟨k,mem_Icc.mpr ⟨?_,?_⟩,hk.symm⟩
   ·
    by_contra h0
    push Not at h0
    have hk0 : k=0:=by omega
    subst hk0;rw [mul_zero] at hk;omega
   · exact (Nat.le_div_iff_mul_le hd_pos).mpr (by rw [mul_comm];omega)
  have hc : ((Icc 1 B).filter (fun m=>d ∣ m)).card≤ B/d:=by
   calc _ ≤ ((Icc 1 (B/d)).image (fun k=>d*k)).card:=card_le_card hsub
     _ ≤ (Icc 1 (B/d)).card:=Finset.card_image_le
     _ = B/d:=by rw [Nat.card_Icc,Nat.add_sub_cancel]
  calc (((Icc 1 B).filter (fun m=>d ∣ m)).card:ℝ)
      ≤ ((B/d:ℕ):ℝ):=by exact_mod_cast hc
    _ ≤ (B:ℝ)/(d:ℝ):=Nat.cast_div_le
 have hsum_d : ∑ d∈q.divisors,(d:ℝ)^((3:ℝ)/4)*(((Icc 1 B).filter (fun m=>d ∣ m)).card:ℝ) ≤
   (B:ℝ)*(q.divisors.card:ℝ):=by
  calc _ ≤ ∑ d∈q.divisors,(d:ℝ)^((3:ℝ)/4)*((B:ℝ)/(d:ℝ)) :=
        sls fun d hd=>mlml (hcard_dvd d hd) (rpnn (ncnn _) _)
    _ ≤ ∑ _d∈q.divisors,(B:ℝ):=sls fun d hd=>by
        have hd1 : (1:ℝ)≤ d:=by exact_mod_cast Nat.pos_of_mem_divisors hd
        have hd34 : (d:ℝ)^((3:ℝ)/4)≤ (d:ℝ):=by
          calc (d:ℝ)^((3:ℝ)/4)≤ (d:ℝ)^(1:ℝ):=rplex hd1 (by norm_num)
            _ = (d:ℝ):=rpow_one _
        rw [mul_div_assoc',div_le_iff₀ (by linarith),mul_comm (B:ℝ) (d:ℝ)]
        exact mlmr hd34 (ncnn B)
    _ = (B:ℝ)*(q.divisors.card:ℝ):=by rw [sum_const,nsmul_eq_mul,mul_comm]
 calc (q:ℝ)^(-(3:ℝ)/4)*∑ m∈Icc 1 B,(zzA m q:ℝ)^((3:ℝ)/4)
     ≤ (q:ℝ)^(-(3:ℝ)/4)*((B:ℝ)*(divC18*(q:ℝ)^((1:ℝ)/8))) :=
       mlml ((hfiber.trans hsum_d).trans
         (mlml (card_divisors_le_rpow q hq1) (ncnn B))) (rpnn hq_pos.le _)
   _ = divC18*(B:ℝ)*((q:ℝ)^(-(3:ℝ)/4)*(q:ℝ)^((1:ℝ)/8)):=by ring
   _ = divC18*(B:ℝ)*(q:ℝ)^(-(5:ℝ)/8):=by rw [← rpow_add hq_pos];congr 2;norm_num
lemma cpf_mn (K M q:ℕ) (a:ℤ) (θ β:ℝ)
  (hK : 64≤ K) (hM : pM0≤ M) (hK_hi : (K:ℝ)≤ (M:ℝ)^((1:ℝ)/100))
  (hθ : 1/(4*(M:ℝ))≤ dI θ)
  (hq1 : 1≤ q) (hθ_eq : β=θ - (a:ℝ)/(q:ℝ))
  (hβ_le : |β| ≤ 1/((q:ℝ)*(M:ℝ)^((1:ℝ)/2)))
  (hB4 : ¬ (2≤ q∧(q:ℝ)≤ ((⌊1/(2*(K:ℝ)^(-(1:ℝ)/3))⌋₊:ℕ):ℝ)^((1:ℝ)/2) ∧
   |β| ≤ 1/(10*(q:ℝ)*(M:ℝ)))) :
  let δ:ℝ:= (K:ℝ)^(-(1:ℝ)/3)
  let H:ℕ:= ⌊1/(2*δ)⌋₊
  let D:ℕ:= sieveD M
  24*δ*∑ h∈Icc 1 (H - 1),
   (sG D * |sS D (q/zzA h q)|) *
    ‖∑ n∈Icc M (2*M),eC ((n:ℝ)*((h:ℝ)*β))‖ ≤
   (24*c34+48*c34*divC18+2400)*(K:ℝ)^(-(1:ℝ)/24)*(M:ℝ):=by
 intro δ H D
 have hM_bg : bN0≤ M:=(le_max_left _ _).trans hM
 have hM80 : 2^80≤ M:=bN0_ge.trans hM_bg
 have hMpos : (0:ℝ)< M:=by exact_mod_cast (by omega : 0< M)
 have hMge1 : (1:ℝ)≤ M:=by exact_mod_cast (by omega : 1≤ M)
 have hKpos : (0:ℝ)< K:=by positivity
 have hK64R : (64:ℝ)≤ K:=by exact_mod_cast hK
 have hq_pos : (0:ℝ)< q:=by exact_mod_cast hq1
 have hδ_pos : 0< δ:=rppos hKpos _
 have hδ_le4 : δ≤ 1/4:=by
  have h64 : (64:ℝ)^(-(1:ℝ)/3)=1/4:=by
   rw [show (64:ℝ)=(4:ℝ)^(3:ℕ) by norm_num,← rpow_natCast,
     ← rpow_mul (by norm_num),show ((3:ℕ):ℝ)*(-(1:ℝ)/3)=-1 by norm_num,
     rpow_neg_one,one_div]
  rw [← h64];exact Real.rpow_le_rpow_of_nonpos (by norm_num) hK64R (by norm_num)
 have hH_ge2 : 2≤ H:=Nat.le_floor (show (2:ℝ)≤ 1/(2*δ) by rw [le_div_iff₀ (by positivity)];linarith)
 have hH_le : (H:ℝ)≤ 1/(2*δ):=Nat.floor_le (by positivity)
 have hH_ge : 1/(4*δ)≤ (H:ℝ):=by
  have hlt:=Nat.lt_floor_add_one (1/(2*δ))
  have h1 : 1≤ 1/(4*δ):=by rw [le_div_iff₀ (by positivity)];linarith
  have hsub : 1/(2*δ) - 1/(4*δ)=1/(4*δ):=by field_simp;ring
  linarith
 have hδH_le : δ*(H:ℝ)≤ 1/2:=by
  have:=mlml hH_le hδ_pos.le
  have hne : δ≠0:=hδ_pos.ne'
  calc δ*(H:ℝ)≤ δ*(1/(2*δ)):=this
    _ = 1/2:=by field_simp
 have h1_div_δ : 1/δ=(K:ℝ)^((1:ℝ)/3):=by simp only [δ,neg_div,rpow_neg hKpos.le,one_div,inv_inv]
 have hH_le_M : (H:ℝ)≤ (M:ℝ)^((1:ℝ)/300):=by
  have hK13 : (K:ℝ)^((1:ℝ)/3)≤ (M:ℝ)^((1:ℝ)/300):=by
   have h1:=rple hKpos.le hK_hi (by norm_num : (0:ℝ)≤ 1/3)
   rw [← rpow_mul hMpos.le] at h1
   simpa only [show ((1:ℝ)/100)*((1:ℝ)/3)=(1:ℝ)/300 by norm_num] using h1
  calc (H:ℝ)≤ (1/δ)/2:=by linarith [show 1/(2*δ)=(1/δ)/2 by ring]
    _ ≤ (K:ℝ)^((1:ℝ)/3):=by rw [h1_div_δ];linarith [rpnn hKpos.le ((1:ℝ)/3)]
    _ ≤ (M:ℝ)^((1:ℝ)/300):=hK13
 obtain ⟨hD2,_,_,_,_⟩:=sD_bd M hM80
 have hGpos : 0< sG D:=sG_pos D (by omega)
 have hc34_nn : 0≤ c34:=le_trans zero_le_one c34_ge_one
 have hGS_rpow : ∀ n : ℕ,1≤ n→sG D * |sS D n| ≤ c34*(n:ℝ)^(-(3:ℝ)/4):=fun n hn=>by
  by_cases hsq : Squarefree n
  ·
   have h1:=asS_le D n (by omega) hsq
   have h2:=tpo_rp n hn hsq
   have h3 : sG D * |sS D n| ≤ (3:ℝ)^n.primeFactors.card/(n.totient:ℝ):=by
    have hmul:=mlml h1 hGpos.le
    have hrew : sG D*((3:ℝ)^n.primeFactors.card/((n.totient:ℝ)*sG D)) =
      (3:ℝ)^n.primeFactors.card/(n.totient:ℝ):=by field_simp [hGpos.ne']
    linarith
   exact h3.trans h2
  ·
   rw [sS_0nsq D n hsq,abs_zero,mul_zero]
   exact mnn hc34_nn (rpnn (ncnn n) _)
 have hGS_five : ∀ n : ℕ,1≤ n→sG D * |sS D n| ≤ 5:=fun n hn=>by
  by_cases hsq : Squarefree n
  ·
   have h1:=asS_le D n (by omega) hsq
   have h2:=tpo_5 n hsq
   have h3 : sG D * |sS D n| ≤ (3:ℝ)^n.primeFactors.card/(n.totient:ℝ):=by
    have hmul:=mlml h1 hGpos.le
    have hrew : sG D*((3:ℝ)^n.primeFactors.card/((n.totient:ℝ)*sG D)) =
      (3:ℝ)^n.primeFactors.card/(n.totient:ℝ):=by field_simp [hGpos.ne']
    linarith
   exact h3.trans h2
  · rw [sS_0nsq D n hsq,abs_zero,mul_zero];norm_num
 have hnorm_triv : ∀ x : ℝ,‖∑ n∈Icc M (2*M),eC ((n:ℝ)*x)‖≤ 2*(M:ℝ):=fun x=>by
  calc ‖∑ n∈Icc M (2*M),eC ((n:ℝ)*x)‖
      ≤ ∑ _n∈Icc M (2*M),‖eC ((_:ℝ)*x)‖:=norm_sum_le _ _
    _ = ((Icc M (2*M)).card:ℝ):=by simp [neC]
    _ ≤ 2*(M:ℝ):=by rw [Nat.card_Icc];exact_mod_cast (by omega : 2*M+1 - M≤ 2*M)
 by_cases hB1 : (M:ℝ)^((1:ℝ)/4)< (q:ℝ)
 ·
  have hterm_B1 : ∀ h∈Icc 1 (H - 1),
    (sG D * |sS D (q/zzA h q)|) *
     ‖∑ n∈Icc M (2*M),eC ((n:ℝ)*((h:ℝ)*β))‖ ≤
    2*c34*(K:ℝ)^(-(1:ℝ)/24)*(M:ℝ):=by
   intro h hh
   have hh_bd:=mem_Icc.mp hh
   set d:=zzA h q
   have hd_pos : 0< d:=Nat.gcd_pos_of_pos_left q (by omega)
   have hd_le_h : (d:ℝ)≤ (H:ℝ):=by exact_mod_cast (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left h q)).trans (by omega : h≤ H)
   have hq'1 : 1≤ q/d:=Nat.div_pos (Nat.le_of_dvd hq1 (Nat.gcd_dvd_right h q)) hd_pos
   have hq'_ge : (M:ℝ)^((1:ℝ)/5)≤ ((q/d:ℕ):ℝ):=by
    have hmul : ((q/d:ℕ):ℝ)*(d:ℝ)=(q:ℝ):=by exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right h q)
    rw [← mul_le_mul_iff_of_pos_right (show (0:ℝ)< d by exact_mod_cast hd_pos),hmul]
    calc (M:ℝ)^((1:ℝ)/5)*(d:ℝ)
        ≤ (M:ℝ)^((1:ℝ)/5)*(M:ℝ)^((1:ℝ)/300) :=
          mlml (hd_le_h.trans hH_le_M) (rpnn hMpos.le _)
      _ = (M:ℝ)^((61:ℝ)/300):=by rw [← rpow_add hMpos];congr 1;norm_num
      _ ≤ (M:ℝ)^((1:ℝ)/4):=rplex hMge1 (by norm_num)
      _ ≤ (q:ℝ):=hB1.le
   have hq'_rpow : ((q/d:ℕ):ℝ)^(-(3:ℝ)/4)≤ (K:ℝ)^(-(1:ℝ)/24):=by
    have h1 : (K:ℝ)^((1:ℝ)/24)≤ ((q/d:ℕ):ℝ)^((3:ℝ)/4):=by
     calc (K:ℝ)^((1:ℝ)/24)≤ ((M:ℝ)^((1:ℝ)/100))^((1:ℝ)/24) :=
           rple hKpos.le hK_hi (by norm_num)
       _ = (M:ℝ)^((1:ℝ)/2400):=by rw [← rpow_mul hMpos.le];norm_num
       _ ≤ (M:ℝ)^((3:ℝ)/20):=rplex hMge1 (by norm_num)
       _ = ((M:ℝ)^((1:ℝ)/5))^((3:ℝ)/4):=by rw [← rpow_mul hMpos.le];congr 1;norm_num
       _ ≤ ((q/d:ℕ):ℝ)^((3:ℝ)/4):=rple (by positivity) hq'_ge (by norm_num)
    rw [neg_div,rpow_neg (by positivity),neg_div,rpow_neg hKpos.le]
    exact inv_anti₀ (rppos hKpos _) h1
   calc (sG D * |sS D (q/d)|)*‖∑ n∈Icc M (2*M),eC ((n:ℝ)*((h:ℝ)*β))‖
       ≤ (c34*((q/d:ℕ):ℝ)^(-(3:ℝ)/4))*(2*(M:ℝ)) :=
         mlm (hGS_rpow (q/d) hq'1) (hnorm_triv _) (nrmnn _)
           (mnn hc34_nn (rpnn (ncnn _) _))
     _ ≤ (c34*(K:ℝ)^(-(1:ℝ)/24))*(2*(M:ℝ)) :=
         mlmr (mlml hq'_rpow hc34_nn) (by positivity)
     _ = 2*c34*(K:ℝ)^(-(1:ℝ)/24)*(M:ℝ):=by ring
  calc 24*δ*∑ h∈Icc 1 (H - 1),
          (sG D * |sS D (q/zzA h q)|) *
            ‖∑ n∈Icc M (2*M),eC ((n:ℝ)*((h:ℝ)*β))‖
      ≤ 24*δ*∑ _h∈Icc 1 (H - 1),(2*c34*(K:ℝ)^(-(1:ℝ)/24)*(M:ℝ)) :=
        mlml (sls hterm_B1) (by positivity)
    _ = 24*δ*(((H - 1:ℕ):ℝ)*(2*c34*(K:ℝ)^(-(1:ℝ)/24)*(M:ℝ))):=by rw [sum_const,Nat.card_Icc,nsmul_eq_mul,show H - 1+1 - 1=H - 1 by omega]
    _ ≤ 24*(1/2)*(2*c34*(K:ℝ)^(-(1:ℝ)/24)*(M:ℝ)):=by
        have hH1 : ((H - 1:ℕ):ℝ)≤ (H:ℝ):=by exact_mod_cast Nat.sub_le H 1
        have h1 : δ*((H - 1:ℕ):ℝ)≤ 1/2:=(mlml hH1 hδ_pos.le).trans hδH_le
        have hc_nn : 0≤ 2*c34*(K:ℝ)^(-(1:ℝ)/24)*(M:ℝ) :=
          mnn (mnn (mnn (by norm_num) hc34_nn) (rpnn hKpos.le _)) hMpos.le
        have h2:=mlmr (mlml h1 (by norm_num : (0:ℝ)≤ 24)) hc_nn
        linarith only [h2]
    _ = 24*c34*(K:ℝ)^(-(1:ℝ)/24)*(M:ℝ):=by ring
    _ ≤ (24*c34+48*c34*divC18+2400)*(K:ℝ)^(-(1:ℝ)/24)*(M:ℝ):=by
        have hpos : 0≤ 48*c34*divC18:=mnn (mnn (by norm_num) hc34_nn) divC18_pos.le
        refine mlmr (mlmr (by linarith only [hpos]) (rpnn hKpos.le _)) hMpos.le
 push Not at hB1
 by_cases hB2 : (H:ℝ)^((1:ℝ)/2)< (q:ℝ)
 ·
  have hsum_gcd : ∑ h∈Icc 1 (H - 1),((q/zzA h q:ℕ):ℝ)^(-(3:ℝ)/4) ≤
    divC18*(H:ℝ)*(q:ℝ)^(-(5:ℝ)/8) :=
   (sdg_rp q (H - 1) hq1).trans
    (mlmr (mlml (by exact_mod_cast Nat.sub_le H 1) divC18_pos.le)
     (rpnn hq_pos.le _))
  have hq58_le : (q:ℝ)^(-(5:ℝ)/8)≤ 2*(K:ℝ)^(-(1:ℝ)/24):=by
   have hH_pos : (0:ℝ)< H:=by exact_mod_cast (by omega : 0< H)
   have hH_ge_K : (K:ℝ)^((1:ℝ)/3)/4≤ (H:ℝ):=by rw [← h1_div_δ];linarith [show 1/(4*δ)=(1/δ)/4 by ring]
   have h1 : (K:ℝ)^((1:ℝ)/24)/2≤ (q:ℝ)^((5:ℝ)/8):=by
    have hpow : ((K:ℝ)^((1:ℝ)/3)/4)^((5:ℝ)/16)≤ (q:ℝ)^((5:ℝ)/8):=by
     calc ((K:ℝ)^((1:ℝ)/3)/4)^((5:ℝ)/16)
         ≤ (H:ℝ)^((5:ℝ)/16):=rple (by positivity) hH_ge_K (by norm_num)
       _ = ((H:ℝ)^((1:ℝ)/2))^((5:ℝ)/8):=by rw [← rpow_mul hH_pos.le];norm_num
       _ ≤ (q:ℝ)^((5:ℝ)/8):=rple (by positivity) hB2.le (by norm_num)
    rw [div_rpow (by positivity) (by norm_num),← rpow_mul hKpos.le] at hpow
    have h4 : (4:ℝ)^((5:ℝ)/16)≤ 2:=by
     calc (4:ℝ)^((5:ℝ)/16)≤ (4:ℝ)^((1:ℝ)/2):=rplex (by norm_num) (by norm_num)
       _ = 2:=by rw [← sqrt_eq_rpow];norm_num
    have hKexp : (K:ℝ)^((1:ℝ)/24)≤ (K:ℝ)^((1:ℝ)/3*((5:ℝ)/16)) :=
     rplex (by linarith) (by norm_num)
    calc (K:ℝ)^((1:ℝ)/24)/2
        ≤ (K:ℝ)^((1:ℝ)/3*((5:ℝ)/16))/(4:ℝ)^((5:ℝ)/16) :=
          div_le_div₀ (by positivity) hKexp (by positivity) h4
      _ ≤ (q:ℝ)^((5:ℝ)/8):=hpow
   rw [neg_div,rpow_neg hq_pos.le,neg_div,rpow_neg hKpos.le]
   have hinv:=inv_anti₀ (by positivity : 0< (K:ℝ)^((1:ℝ)/24)/2) h1
   rw [inv_div,div_eq_mul_inv (2:ℝ)] at hinv
   exact hinv
  calc 24*δ*∑ h∈Icc 1 (H - 1),
          (sG D * |sS D (q/zzA h q)|) *
            ‖∑ n∈Icc M (2*M),eC ((n:ℝ)*((h:ℝ)*β))‖
      ≤ 24*δ*∑ h∈Icc 1 (H - 1),
          (c34*((q/zzA h q:ℕ):ℝ)^(-(3:ℝ)/4))*(2*(M:ℝ)):=by
        refine mlml (sls fun h hh=>?_) (by positivity)
        have hq'1 : 1≤ q/zzA h q :=
          Nat.div_pos (Nat.le_of_dvd hq1 (Nat.gcd_dvd_right h q)) (Nat.gcd_pos_of_pos_left q (by have:=(mem_Icc.mp hh).1;omega))
        exact mlm (hGS_rpow _ hq'1) (hnorm_triv _) (nrmnn _)
          (mnn hc34_nn (rpnn (ncnn _) _))
    _ = 48*c34*(M:ℝ)*δ*∑ h∈Icc 1 (H - 1),((q/zzA h q:ℕ):ℝ)^(-(3:ℝ)/4):=by rw [← sum_mul,← mul_sum];ring
    _ ≤ 48*c34*(M:ℝ)*δ*(divC18*(H:ℝ)*(q:ℝ)^(-(5:ℝ)/8)) :=
        mlml hsum_gcd (mnn (mnn (mnn (by norm_num) hc34_nn) hMpos.le) hδ_pos.le)
    _ = 48*c34*divC18*(δ*(H:ℝ))*(q:ℝ)^(-(5:ℝ)/8)*(M:ℝ):=by ring
    _ ≤ 48*c34*divC18*(1/2)*(2*(K:ℝ)^(-(1:ℝ)/24))*(M:ℝ):=by
        have h48_nn : 0≤ 48*c34*divC18:=mnn (mnn (by norm_num) hc34_nn) divC18_pos.le
        exact mlmr
          (mlm (mlml hδH_le h48_nn) hq58_le (rpnn hq_pos.le _)
            (mnn h48_nn (by norm_num)))
          hMpos.le
    _ = 48*c34*divC18*(K:ℝ)^(-(1:ℝ)/24)*(M:ℝ):=by ring
    _ ≤ (24*c34+48*c34*divC18+2400)*(K:ℝ)^(-(1:ℝ)/24)*(M:ℝ):=by
        refine mlmr (mlmr (by linarith only [hc34_nn]) (rpnn hKpos.le _)) hMpos.le
 push Not at hB2
 have hβ_gt : 1/(10*(q:ℝ)*(M:ℝ))< |β| := by
  by_cases hqeq1 : q=1
  ·
   have hdist_eq : dI θ = |β| := by
    have h1 : θ=(a:ℝ)+β:=by rw [hθ_eq,hqeq1,Nat.cast_one,div_one];ring
    have hβ_half : |β| ≤ 1/2:=hβ_le.trans (by
     have h2M : (2:ℝ)≤ (M:ℝ)^((1:ℝ)/2):=by
      have h4M : 4≤ M:=le_trans (by norm_num : 4≤ 2^80) hM80
      have h4:=rple (by norm_num) (show (4:ℝ)≤ (M:ℝ) by exact_mod_cast h4M) (by norm_num : (0:ℝ)≤ 1/2)
      rwa [← sqrt_eq_rpow,show sqrt 4=2 by norm_num] at h4
     rw [hqeq1,Nat.cast_one,one_mul]
     exact odle (by norm_num) h2M)
    rw [h1,add_comm,dI_ai,dI_eqh hβ_half]
   rw [hqeq1,Nat.cast_one,mul_one,← hdist_eq]
   have h4_10 : 1/(10*(M:ℝ))< 1/(4*(M:ℝ)) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
   linarith
  ·
   have hq2 : 2≤ q:=by omega
   by_contra hle;push Not at hle
   exact hB4 ⟨hq2,hB2,hle⟩
 have hterm_B35 : ∀ h∈Icc 1 (H - 1),
   (sG D * |sS D (q/zzA h q)|) *
    ‖∑ n∈Icc M (2*M),eC ((n:ℝ)*((h:ℝ)*β))‖ ≤
   25*(q:ℝ)*(M:ℝ)*(h:ℝ)^(-(3:ℝ)/4):=by
  intro h hh
  have hh_bd:=mem_Icc.mp hh
  have hh_pos : (0:ℝ)< h:=by exact_mod_cast (by omega : 0< h)
  have hh_ge1 : (1:ℝ)≤ h:=by exact_mod_cast hh_bd.1
  have hq'1 : 1≤ q/zzA h q :=
   Nat.div_pos (Nat.le_of_dvd hq1 (Nat.gcd_dvd_right h q)) (Nat.gcd_pos_of_pos_left q (by omega))
  have hhβ_half : |(h:ℝ)*β| ≤ 1/2:=by
   rw [abs_mul,abs_of_pos hh_pos]
   have hh_le : (h:ℝ)≤ (M:ℝ)^((1:ℝ)/300) :=
    (show (h:ℝ)≤ (H:ℝ) by exact_mod_cast (by omega : h≤ H)).trans hH_le_M
   have hq1R : (1:ℝ)≤ q:=by exact_mod_cast hq1
   have hβ1 : |β| ≤ 1/(M:ℝ)^((1:ℝ)/2):=hβ_le.trans
    (odle (rppos hMpos _)
     (by nlinarith only [hq1R,rppos hMpos ((1:ℝ)/2)]))
   have h2M : (2:ℝ)*(M:ℝ)^((1:ℝ)/300)≤ (M:ℝ)^((1:ℝ)/2):=by
    have h1 : (2:ℝ)≤ (M:ℝ)^((149:ℝ)/300):=by
     have h216 : ((2^16:ℕ):ℝ)^(100:ℕ)≤ (M:ℝ):=by exact_mod_cast (le_max_right _ _).trans hM
     have:=rple (by positivity) h216 (by norm_num : (0:ℝ)≤ 149/300)
     rw [← rpow_natCast,← rpow_mul (by positivity)] at this
     have hge : ((2^16:ℕ):ℝ)^(1:ℝ)≤ ((2^16:ℕ):ℝ)^(((100:ℕ):ℝ)*((149:ℝ)/300)) :=
      rplex (by norm_num) (by norm_num)
     rw [rpow_one] at hge
     have : (2:ℝ)≤ ((2^16:ℕ):ℝ):=by norm_num
     linarith
    calc (2:ℝ)*(M:ℝ)^((1:ℝ)/300)≤ (M:ℝ)^((149:ℝ)/300)*(M:ℝ)^((1:ℝ)/300) :=
          mlmr h1 (rpnn hMpos.le _)
      _ = (M:ℝ)^((1:ℝ)/2):=by rw [← rpow_add hMpos];congr 1;norm_num
   calc (h:ℝ) * |β| ≤ (M:ℝ)^((1:ℝ)/300)*(1/(M:ℝ)^((1:ℝ)/2)) :=
         mlm hh_le hβ1 (ann _) (by positivity)
     _ ≤ 1/2:=by rw [mul_one_div,div_le_iff₀ (rppos hMpos _)];linarith
  have hdist_gt : (h:ℝ)/(10*(q:ℝ)*(M:ℝ))< dI ((h:ℝ)*β):=by
   rw [dI_eqh hhβ_half,abs_mul,abs_of_pos hh_pos]
   have:=mul_lt_mul_of_pos_left hβ_gt hh_pos
   linarith [show (h:ℝ)*(1/(10*(q:ℝ)*(M:ℝ)))=(h:ℝ)/(10*(q:ℝ)*(M:ℝ)) by ring]
  have hsum_le:=norm_sum_Icc_eChar_le M (2*M) ((h:ℝ)*β) (lt_trans (by positivity) hdist_gt)
  have hinv_le : 1/(2*dI ((h:ℝ)*β))≤ 5*(q:ℝ)*(M:ℝ)*(h:ℝ)^(-(3:ℝ)/4):=by
   have h1 : 1/(2*dI ((h:ℝ)*β))≤ 5*(q:ℝ)*(M:ℝ)/(h:ℝ):=by
    have hle:=odle (by positivity : 0< 2*((h:ℝ)/(10*(q:ℝ)*(M:ℝ))))
     (show 2*((h:ℝ)/(10*(q:ℝ)*(M:ℝ)))≤ 2*dI ((h:ℝ)*β) by linarith)
    calc 1/(2*dI ((h:ℝ)*β))≤ 1/(2*((h:ℝ)/(10*(q:ℝ)*(M:ℝ)))):=hle
      _ = 5*(q:ℝ)*(M:ℝ)/(h:ℝ):=by field_simp;ring
   have h2 : 1/(h:ℝ)≤ (h:ℝ)^(-(3:ℝ)/4):=by
    rw [neg_div,rpow_neg hh_pos.le,one_div]
    exact inv_anti₀ (rppos hh_pos _) (by
     calc (h:ℝ)^((3:ℝ)/4)≤ (h:ℝ)^(1:ℝ):=rplex hh_ge1 (by norm_num)
       _ = (h:ℝ):=rpow_one _)
   calc 1/(2*dI ((h:ℝ)*β))≤ 5*(q:ℝ)*(M:ℝ)*(1/(h:ℝ)):=by linarith [show 5*(q:ℝ)*(M:ℝ)/(h:ℝ)=5*(q:ℝ)*(M:ℝ)*(1/(h:ℝ)) by ring]
     _ ≤ 5*(q:ℝ)*(M:ℝ)*(h:ℝ)^(-(3:ℝ)/4):=mlml h2 (by positivity)
  calc (sG D * |sS D (q/zzA h q)|) *
        ‖∑ n∈Icc M (2*M),eC ((n:ℝ)*((h:ℝ)*β))‖
      ≤ 5*(5*(q:ℝ)*(M:ℝ)*(h:ℝ)^(-(3:ℝ)/4)) :=
        mlm (hGS_five _ hq'1) (hsum_le.trans hinv_le) (nrmnn _) (by norm_num)
    _ = 25*(q:ℝ)*(M:ℝ)*(h:ℝ)^(-(3:ℝ)/4):=by ring
 have hH_pos : (0:ℝ)< H:=by exact_mod_cast (by omega : 0< H)
 have hH_neg14 : (H:ℝ)^(-(1:ℝ)/4)≤ 2*(K:ℝ)^(-(1:ℝ)/24):=by
  have hH_ge_K : (K:ℝ)^((1:ℝ)/3)/4≤ (H:ℝ):=by rw [← h1_div_δ];linarith [show 1/(4*δ)=(1/δ)/4 by ring]
  have h1 : (K:ℝ)^((1:ℝ)/24)/2≤ (H:ℝ)^((1:ℝ)/4):=by
   have hpow:=rple (by positivity) hH_ge_K (by norm_num : (0:ℝ)≤ 1/4)
   rw [div_rpow (by positivity) (by norm_num),← rpow_mul hKpos.le] at hpow
   have h4 : (4:ℝ)^((1:ℝ)/4)≤ 2:=by
    calc (4:ℝ)^((1:ℝ)/4)≤ (4:ℝ)^((1:ℝ)/2):=rplex (by norm_num) (by norm_num)
      _ = 2:=by rw [← sqrt_eq_rpow];norm_num
   have hKexp : (K:ℝ)^((1:ℝ)/24)≤ (K:ℝ)^((1:ℝ)/3*((1:ℝ)/4)) :=
    rplex (by linarith) (by norm_num)
   exact (div_le_div₀ (by positivity) hKexp (by positivity) h4).trans hpow
  rw [neg_div,rpow_neg hH_pos.le,neg_div,rpow_neg hKpos.le]
  have hinv:=inv_anti₀ (by positivity : 0< (K:ℝ)^((1:ℝ)/24)/2) h1
  rwa [inv_div,div_eq_mul_inv (2:ℝ)] at hinv
 calc 24*δ*∑ h∈Icc 1 (H - 1),
         (sG D * |sS D (q/zzA h q)|) *
           ‖∑ n∈Icc M (2*M),eC ((n:ℝ)*((h:ℝ)*β))‖
     ≤ 24*δ*∑ h∈Icc 1 (H - 1),(25*(q:ℝ)*(M:ℝ)*(h:ℝ)^(-(3:ℝ)/4)) :=
       mlml (sls hterm_B35) (by positivity)
   _ = 600*δ*(q:ℝ)*(M:ℝ)*∑ h∈Icc 1 (H - 1),(h:ℝ)^(-(3:ℝ)/4):=by rw [← mul_sum];ring
   _ ≤ 600*δ*(H:ℝ)^((1:ℝ)/2)*(M:ℝ)*(4*((H - 1:ℕ):ℝ)^((1:ℝ)/4)) :=
       mlm (mlmr (mlml hB2 (by positivity)) hMpos.le)
         (sI34 (H - 1)) (snn fun _ _=>rpnn (ncnn _) _) (by positivity)
   _ ≤ 600*δ*(H:ℝ)^((1:ℝ)/2)*(M:ℝ)*(4*(H:ℝ)^((1:ℝ)/4)):=by
       refine mlml (mlml ?_ (by norm_num)) (by positivity)
       exact rple (ncnn _) (by exact_mod_cast Nat.sub_le H 1) (by norm_num)
   _ = 2400*(δ*(H:ℝ))*(H:ℝ)^(-(1:ℝ)/4)*(M:ℝ):=by
       have hHpow : (H:ℝ)^((1:ℝ)/2)*(H:ℝ)^((1:ℝ)/4)=(H:ℝ)*(H:ℝ)^(-(1:ℝ)/4):=by
         nth_rw 3 [← rpow_one (H:ℝ)]
         rw [← rpow_add hH_pos,← rpow_add hH_pos];congr 1;norm_num
       rw [show 600*δ*(H:ℝ)^((1:ℝ)/2)*(M:ℝ)*(4*(H:ℝ)^((1:ℝ)/4)) =
         2400*δ*((H:ℝ)^((1:ℝ)/2)*(H:ℝ)^((1:ℝ)/4))*(M:ℝ) by ring,hHpow];ring
   _ ≤ 2400*(1/2)*(2*(K:ℝ)^(-(1:ℝ)/24))*(M:ℝ) :=
       mlmr (mlm (mlml hδH_le (by norm_num)) hH_neg14
         (rpnn hH_pos.le _) (by norm_num)) hMpos.le
   _ = 2400*(K:ℝ)^(-(1:ℝ)/24)*(M:ℝ):=by ring
   _ ≤ (24*c34+48*c34*divC18+2400)*(K:ℝ)^(-(1:ℝ)/24)*(M:ℝ):=by
       have hpos : 0≤ 48*c34*divC18:=mnn (mnn (by norm_num) hc34_nn) divC18_pos.le
       refine mlmr (mlmr (by linarith only [hc34_nn,hpos]) (rpnn hKpos.le _)) hMpos.le
lemma cpd_le (K M:ℕ) (hK : 64≤ K) (hM : pM0≤ M)
  (hK_hi : (K:ℝ)≤ (M:ℝ)^((1:ℝ)/100))
  (P : Finset ℕ) (hP : P⊆(Icc M (2*M)).filter zzB)
  (θ:ℝ) (hθ : 1/(4*(M:ℝ))≤ dI θ) :
  ((P.filter (fun p : ℕ=>dI ((p:ℝ)*θ)≤ (K:ℝ)^(-(1:ℝ)/3))).card:ℝ) ≤
   nCC*(K:ℝ)^(-(1:ℝ)/24)*((M:ℝ)/log M):=by
 have hM_bg : bN0≤ M:=(le_max_left _ _).trans hM
 have hM80 : 2^80≤ M:=bN0_ge.trans hM_bg
 have hM_gt1 : 1< M:=lt_of_lt_of_le (by norm_num : 1< 2^80) hM80
 have hMpos : (0:ℝ)< M:=by exact_mod_cast (by omega : 0< M)
 have hMge1 : (1:ℝ)≤ M:=by exact_mod_cast (by omega : 1≤ M)
 have hlogM_pos : 0< log M:=log_pos (by exact_mod_cast hM_gt1)
 have hKpos : (0:ℝ)< K:=by positivity
 have hK64R : (64:ℝ)≤ K:=by exact_mod_cast hK
 set δ:ℝ:= (K:ℝ)^(-(1:ℝ)/3)
 have hδ_pos : 0< δ:=rppos hKpos _
 have hδ_le4 : δ≤ 1/4:=by
  have h64 : (64:ℝ)^(-(1:ℝ)/3)=1/4:=by
   rw [show (64:ℝ)=(4:ℝ)^(3:ℕ) by norm_num,← rpow_natCast,
     ← rpow_mul (by norm_num),show ((3:ℕ):ℝ)*(-(1:ℝ)/3)=-1 by norm_num,
     rpow_neg_one,one_div]
  rw [← h64]
  exact Real.rpow_le_rpow_of_nonpos (by norm_num) hK64R (by norm_num)
 set H:ℕ:= ⌊1/(2*δ)⌋₊
 have hH_ge2 : 2≤ H:=Nat.le_floor (show (2:ℝ)≤ 1/(2*δ) by rw [le_div_iff₀ (by positivity)];linarith)
 have hH_le : (H:ℝ)≤ 1/(2*δ):=Nat.floor_le (by positivity)
 have hH_ge : 1/(4*δ)≤ (H:ℝ):=by
  have hlt:=Nat.lt_floor_add_one (1/(2*δ))
  have h1 : 1≤ 1/(4*δ):=by rw [le_div_iff₀ (by positivity)];linarith
  have hsub : 1/(2*δ) - 1/(4*δ)=1/(4*δ):=by field_simp;ring
  linarith
 have hδH_le : δ*(H:ℝ)≤ 1/2:=by
  have:=mlml hH_le hδ_pos.le
  have hne : δ≠0:=hδ_pos.ne'
  calc δ*(H:ℝ)≤ δ*(1/(2*δ)):=this
    _ = 1/2:=by field_simp
 have h1_div_δ : 1/δ=(K:ℝ)^((1:ℝ)/3):=by simp only [δ,neg_div,rpow_neg hKpos.le,one_div,inv_inv]
 have hH_le_M : (H:ℝ)≤ (M:ℝ)^((1:ℝ)/300):=by
  have hK13 : (K:ℝ)^((1:ℝ)/3)≤ (M:ℝ)^((1:ℝ)/300):=by
   have h1:=rple hKpos.le hK_hi (by norm_num : (0:ℝ)≤ 1/3)
   rw [← rpow_mul hMpos.le] at h1
   simpa only [show ((1:ℝ)/100)*((1:ℝ)/3)=(1:ℝ)/300 by norm_num] using h1
  calc (H:ℝ)≤ (1/δ)/2:=by linarith [show 1/(2*δ)=(1/δ)/2 by ring]
    _ ≤ (K:ℝ)^((1:ℝ)/3):=by rw [h1_div_δ];linarith [rpnn hKpos.le ((1:ℝ)/3)]
    _ ≤ (M:ℝ)^((1:ℝ)/300):=hK13
 set Q₀:ℕ:= ⌊(M:ℝ)^((1:ℝ)/2)⌋₊
 have hQ₀_pos : 0< Q₀:=lt_of_lt_of_le Nat.zero_lt_one
  (Nat.le_floor (show ((1:ℕ):ℝ)≤ (M:ℝ)^((1:ℝ)/2) by simp;exact Real.one_le_rpow hMge1 (by norm_num)))
 obtain ⟨r,hr_approx,hr_den⟩:=Real.exists_rat_abs_sub_le_and_den_le θ hQ₀_pos
 set q:ℕ:= r.den
 set a:ℤ:= r.num
 set β:ℝ:= θ - (a:ℝ)/(q:ℝ)
 have hq1 : 1≤ q:=r.pos
 have hq_pos : (0:ℝ)< q:=by exact_mod_cast hq1
 have hcop : Int.gcd a q=1:=r.reduced
 have hr_eq : (r:ℝ)=(a:ℝ)/(q:ℝ):=Rat.cast_def r
 have hβ_le : |β| ≤ 1/((q:ℝ)*(M:ℝ)^((1:ℝ)/2)):=by
  have hlt : (M:ℝ)^((1:ℝ)/2)< (Q₀:ℝ)+1:=Nat.lt_floor_add_one _
  calc |β| = |θ - (r:ℝ)| := by rw [hr_eq]
    _ ≤ 1/(((Q₀:ℝ)+1)*(q:ℝ)):=hr_approx
    _ ≤ 1/((M:ℝ)^((1:ℝ)/2)*(q:ℝ)) :=
        odle (by positivity) (mlmr hlt.le hq_pos.le)
    _ = 1/((q:ℝ)*(M:ℝ)^((1:ℝ)/2)):=by ring
 by_cases hB4 : 2≤ q∧(q:ℝ)≤ (H:ℝ)^((1:ℝ)/2) ∧ |β| ≤ 1/(10*(q:ℝ)*(M:ℝ))
 ·
  rcases hB4 with ⟨hq2,hq_le_H,hβ_small⟩
  have hempty : P.filter (fun p : ℕ=>dI ((p:ℝ)*θ)≤ δ)=∅:=by
   rw [filter_eq_empty_iff]
   intro p hp
   push Not
   have hp_mem:=mem_filter.mp (hP hp)
   have hp_bd:=mem_Icc.mp hp_mem.1
   have hq_lt_M : q< M:=by
    have hM12_lt : (M:ℝ)^((1:ℝ)/2)< (M:ℝ):=by
     calc (M:ℝ)^((1:ℝ)/2)< (M:ℝ)^(1:ℝ) :=
           Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hM_gt1) (by norm_num)
       _ = (M:ℝ):=rpow_one _
    have hqR : (q:ℝ)≤ (M:ℝ)^((1:ℝ)/2) :=
     ((Nat.cast_le (α:=ℝ)).mpr hr_den).trans (Nat.floor_le (by positivity))
    exact_mod_cast (lt_of_le_of_lt hqR hM12_lt)
   have hndvd_pq : ¬ (q ∣ p):=by
    intro hd
    rcases hp_mem.2.eq_one_or_self_of_dvd q hd with h1 | hself <;> omega
   have hndvd_pa : ¬ ((q:ℤ) ∣ (p:ℤ)*a):=by
    intro hd
    have hnat : q ∣ p*a.natAbs:=by
     have:=Int.natAbs_dvd_natAbs.mpr hd
     simpa [Int.natAbs_mul] using this
    have hcop_nat : q.Coprime a.natAbs:=Nat.Coprime.symm (by simpa [Int.gcd] using hcop)
    exact hndvd_pq (hcop_nat.dvd_of_dvd_mul_right hnat)
   have hd_aq : 1/(q:ℝ)≤ dI ((p:ℝ)*((a:ℝ)/(q:ℝ))):=by
    unfold dI
    set k:ℤ:= round ((p:ℝ)*((a:ℝ)/(q:ℝ)))
    have hne : (p:ℤ)*a - k*(q:ℤ)≠0:=fun h0=>hndvd_pa ⟨k,by linarith⟩
    have hge1 : (1:ℝ)≤ |(((p:ℤ)*a - k*(q:ℤ):ℤ):ℝ)| := by exact_mod_cast Int.one_le_abs hne
    have heq : (p:ℝ)*((a:ℝ)/(q:ℝ)) - (k:ℝ)=(((p:ℤ)*a - k*(q:ℤ):ℤ):ℝ)/(q:ℝ):=by push_cast;field_simp
    rw [heq,abs_div,abs_of_pos hq_pos]
    exact dldr hge1 hq_pos.le
   have hpβ_le : |(p:ℝ)*β| ≤ 1/(5*(q:ℝ)):=by
    rw [abs_mul,abs_of_nonneg (ncnn p)]
    calc (p:ℝ) * |β| ≤ (2*(M:ℝ))*(1/(10*(q:ℝ)*(M:ℝ))) :=
          mlm (by exact_mod_cast hp_bd.2) hβ_small (ann _) (by positivity)
      _ = 1/(5*(q:ℝ)):=by field_simp;ring
   have hd_pθ : 4/(5*(q:ℝ))≤ dI ((p:ℝ)*θ):=by
    have htri:=dI_al ((p:ℝ)*θ) (-((p:ℝ)*β))
    have hsum : (p:ℝ)*θ+-((p:ℝ)*β)=(p:ℝ)*((a:ℝ)/(q:ℝ)):=by simp only [β];ring
    rw [hsum,dI_neg] at htri
    have hdist_β : dI ((p:ℝ)*β)≤ |(p:ℝ)*β| := by
     by_cases h12 : |(p:ℝ)*β| ≤ 1/2
     · rw [dI_eqh h12]
     · exact (abs_sub_round _).trans (by linarith)
    linarith [show 1/(q:ℝ) - 1/(5*(q:ℝ))=4/(5*(q:ℝ)) by field_simp;ring]
   have hq_K16 : (q:ℝ)≤ (K:ℝ)^((1:ℝ)/6):=by
    calc (q:ℝ)≤ (H:ℝ)^((1:ℝ)/2):=hq_le_H
      _ ≤ ((K:ℝ)^((1:ℝ)/3))^((1:ℝ)/2):=by
          refine rple (ncnn _) ?_ (by norm_num)
          calc (H:ℝ)≤ (1/δ)/2:=by linarith [show 1/(2*δ)=(1/δ)/2 by ring]
            _ ≤ (K:ℝ)^((1:ℝ)/3):=by rw [h1_div_δ];linarith [rpnn hKpos.le ((1:ℝ)/3)]
      _ = (K:ℝ)^((1:ℝ)/6):=by rw [← rpow_mul hKpos.le];norm_num
   have hK16_ge2 : (2:ℝ)≤ (K:ℝ)^((1:ℝ)/6):=by
    have h64 : (64:ℝ)^((1:ℝ)/6)=2:=by
     rw [show (64:ℝ)=(2:ℝ)^(6:ℕ) by norm_num,← rpow_natCast,← rpow_mul (by norm_num)]
     norm_num
    rw [← h64];exact rple (by norm_num) hK64R (by norm_num)
   have hδ_lt : δ< 4/(5*(q:ℝ)):=by
    have hK13 : (K:ℝ)^((1:ℝ)/3)=(K:ℝ)^((1:ℝ)/6)*(K:ℝ)^((1:ℝ)/6):=by rw [← rpow_add hKpos];norm_num
    have hδ_eq : δ=1/((K:ℝ)^((1:ℝ)/6)*(K:ℝ)^((1:ℝ)/6)):=by rw [← hK13,← h1_div_δ,one_div_one_div]
    rw [hδ_eq,div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [rppos hKpos ((1:ℝ)/6)]
   linarith
  rw [hempty,card_empty,Nat.cast_zero]
  exact mnn (mnn nCC_pos.le (rpnn hKpos.le _)) (dnn hMpos.le hlogM_pos.le)
 set D:=sieveD M
 obtain ⟨_,_,_,hG_ge,_⟩:=sD_bd M hM80
 have hfejer:=cpf_st K M q a θ β hK hM hK_hi P hP hq1 hr_den hcop rfl hβ_le
 have hS_main_le:=cpf_mn K M q a θ β hK hM hK_hi hθ hq1 rfl hβ_le hB4
 dsimp only at hfejer hS_main_le
 have hcomb : ((P.filter (fun p : ℕ=>dI ((p:ℝ)*θ)≤ δ)).card:ℝ)*sG D ≤
   (36+1+24*c34+48*c34*divC18+2400)*(K:ℝ)^(-(1:ℝ)/24)*(M:ℝ):=by
  dsimp only [δ,D]
  linarith only [hfejer,hS_main_le]
 have hfinal : ((P.filter (fun p : ℕ=>dI ((p:ℝ)*θ)≤ δ)).card:ℝ)*(1/80*log M) ≤
   (36+1+24*c34+48*c34*divC18+2400)*(K:ℝ)^(-(1:ℝ)/24)*(M:ℝ) :=
  (mlml hG_ge (ncnn _)).trans hcomb
 rw [show nCC*(K:ℝ)^(-(1:ℝ)/24)*((M:ℝ)/log M) =
   (nCC*(K:ℝ)^(-(1:ℝ)/24)*(M:ℝ))/log M by ring,
   le_div_iff₀ hlogM_pos]
 unfold nCC
 linarith only [hfinal]
noncomputable def nLC:ℝ:= 10240+640+4*nCC
lemma nLC_pos : 0< nLC:=by unfold nLC;linarith [nCC_pos]
lemma norm_D_trig_le (K M:ℕ) (hK : 64≤ K) (hM : pM0≤ M)
  (hK_hi : (K:ℝ)≤ (M:ℝ)^((1:ℝ)/100))
  (P : Finset ℕ) (hP : P⊆(Icc M (2*M)).filter zzB) (θ:ℝ) :
  ‖D_trig K M P θ‖≤ nLC*(K:ℝ)^(-(1:ℝ)/24)*((K:ℝ)*(M:ℝ)/log M):=by
 have hM_bg : bN0≤ M:=(le_max_left _ _).trans hM
 have hM80 : 2^80≤ M:=bN0_ge.trans hM_bg
 have hM_gt1 : 1< M:=lt_of_lt_of_le (by norm_num : 1< 2^80) hM80
 have hMpos : (0:ℝ)< M:=by exact_mod_cast (by omega : 0< M)
 have hKpos : (0:ℝ)< K:=by positivity
 have hK64R : (64:ℝ)≤ K:=by exact_mod_cast hK
 have hlogM_pos : 0< log M:=log_pos (by exact_mod_cast hM_gt1)
 have hPsub : P⊆Icc M (2*M):=fun p hp=>(mem_filter.mp (hP hp)).1
 have hP_card : (P.card:ℝ)≤ 320*((M:ℝ)/log M):=by
  obtain ⟨_,hD_le,_,hG_ge,_⟩:=sD_bd M hM80
  have hD_lt_M : sieveD M< M:=by
   have : (sieveD M:ℝ)< M:=calc (sieveD M:ℝ)≤ (M:ℝ)^((1:ℝ)/40):=hD_le
    _ < (M:ℝ)^(1:ℝ):=Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hM_gt1) (by norm_num)
    _ = M:=rpow_one _
   exact_mod_cast this
  have hsiftP : ∀ p∈P,∀ r∈p.primeFactors,sieveD M< r:=fun p hp r hr=>by
   have hp_mem:=mem_filter.mp (hP hp)
   rw [hp_mem.2.primeFactors] at hr;rw [mem_singleton.mp hr]
   exact lt_of_lt_of_le hD_lt_M (mem_Icc.mp hp_mem.1).1
  have hPG:=csG_le M hM_bg P hPsub hsiftP
  have h1:=(mlml hG_ge (ncnn P.card)).trans hPG
  rw [show 320*((M:ℝ)/log M)=(320*(M:ℝ))/log M by ring,le_div_iff₀ hlogM_pos]
  linarith
 have htail_p : ∀ p∈P,
   let a₀:ℕ:= (round ((p:ℝ)*θ) % (p:ℤ)).toNat
   (1/(p:ℝ))*∑ a∈(Icc 1 (p - 1)).erase a₀,‖WpHat K p (θ - (a:ℝ)/(p:ℝ))‖≤ 32/(K:ℝ):=by
  intro p hp a₀
  have hp_mem:=mem_filter.mp (hP hp)
  have hp_pos : 0< p:=hp_mem.2.pos
  have hp_posR : (0:ℝ)< p:=by exact_mod_cast hp_pos
  let m : ℕ→ℕ:=fun a=>min ((a+p - a₀) % p) ((a₀+p - a) % p)
  have ha₀_lt : a₀< p:=by
   have h1 : 0≤ round ((p:ℝ)*θ) % (p:ℤ):=Int.emod_nonneg _ (by exact_mod_cast hp_pos.ne')
   have h2 : round ((p:ℝ)*θ) % (p:ℤ)< (p:ℤ):=Int.emod_lt_of_pos _ (by exact_mod_cast hp_pos)
   omega
  have hm_dist : ∀ a∈(Icc 1 (p - 1)).erase a₀,
    1≤ m a∧(m a:ℝ)/(2*(p:ℝ))≤ dI (θ - (a:ℝ)/(p:ℝ)):=by
   intro a ha
   have ha_ne : a≠a₀:=(mem_erase.mp ha).1
   have ha_bd:=mem_Icc.mp (mem_erase.mp ha).2
   have hm1 : 1≤ m a:=by
    have h1 : 0< (a+p - a₀) % p:=by
     have : ¬ p ∣ (a+p - a₀):=fun ⟨k,hk⟩=>by
      have hlt : a+p - a₀< 2*p:=by omega
      have hk2 : k< 2:=by nlinarith
      have : k=0∨k=1:=by omega
      rcases this with rfl | rfl <;> omega
     exact Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero this)
    have h2 : 0< (a₀+p - a) % p:=by
     have : ¬ p ∣ (a₀+p - a):=fun ⟨k,hk⟩=>by
      have hlt : a₀+p - a< 2*p:=by omega
      have hk2 : k< 2:=by nlinarith
      have : k=0∨k=1:=by omega
      rcases this with rfl | rfl <;> omega
     exact Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero this)
    exact le_min h1 h2
   refine ⟨hm1,?_⟩
   set k:=round ((p:ℝ)*θ)
   set u:=(p:ℝ)*θ - (k:ℝ)
   have hu : |u| ≤ 1/2:=abs_sub_round _
   set r:=round (θ - (a:ℝ)/(p:ℝ))
   have harg : (p:ℝ)*(θ - (a:ℝ)/(p:ℝ) - (r:ℝ))=((k - (a:ℤ) - (p:ℤ)*r:ℤ):ℝ)+u:=by simp only [u];push_cast;field_simp;ring
   set z:ℤ:= k - (a:ℤ) - (p:ℤ)*r
   have hk_mod : k % (p:ℤ)=(a₀:ℤ):=by
    have hnn : 0≤ k % (p:ℤ):=Int.emod_nonneg _ (by exact_mod_cast hp_pos.ne')
    exact (Int.toNat_of_nonneg hnn).symm
   have hz_ge : (m a:ℝ)≤ |(z:ℝ)| := by
    have hmod : z % (p:ℤ)=((a₀+p - a) % p:ℕ):=by
     have h1 : z % (p:ℤ)=((a₀:ℤ)+(p:ℤ) - (a:ℤ)) % (p:ℤ):=by
      simp only [z]
      rw [Int.sub_emod,Int.mul_emod_right,sub_zero,Int.emod_emod,Int.sub_emod,hk_mod]
      have : ((a₀:ℤ)+(p:ℤ) - (a:ℤ)) % (p:ℤ)=((a₀:ℤ) - (a:ℤ)) % (p:ℤ):=by rw [show (a₀:ℤ)+(p:ℤ) - (a:ℤ)=((a₀:ℤ) - (a:ℤ))+(p:ℤ) by ring,Int.add_emod_right]
      rw [this,Int.sub_emod];simp only [Int.emod_emod,← Int.sub_emod]
     rw [h1]
     have hnn : (a₀:ℤ)+(p:ℤ) - (a:ℤ)=((a₀+p - a:ℕ):ℤ):=by omega
     rw [hnn];exact_mod_cast rfl
    have hz_abs : (m a:ℤ)≤ |z| := by
     by_cases hz_nn : 0≤ z
     ·
      rw [abs_of_nonneg hz_nn]
      have hdiv_eq : (p:ℤ)*(z/(p:ℤ))+z % (p:ℤ)=z:=Int.mul_ediv_add_emod z (p:ℤ)
      have hq_nn : 0≤ z/(p:ℤ):=Int.ediv_nonneg hz_nn (by omega)
      by_cases hq0 : z/(p:ℤ)=0
      ·
       rw [hq0,mul_zero,zero_add,hmod] at hdiv_eq
       have : (m a:ℤ)≤ ((a₀+p - a) % p:ℕ):=by exact_mod_cast min_le_right _ _
       omega
      ·
       have hle : (p:ℤ)≤ z:=by
        have hrem_nn:=Int.emod_nonneg z (show (p:ℤ)≠0 by exact_mod_cast hp_pos.ne')
        have hq1 : (1:ℤ)≤ z/(p:ℤ):=by omega
        have hp_posZ : (0:ℤ)< (p:ℤ):=by exact_mod_cast hp_pos
        nlinarith only [hdiv_eq,hrem_nn,hq1,hp_posZ]
       have hm_lt : (m a:ℤ)≤ (p:ℤ):=by
        have : m a≤ (a+p - a₀) % p:=min_le_left _ _
        have : (a+p - a₀) % p< p:=Nat.mod_lt _ hp_pos
        omega
       omega
     ·
      push Not at hz_nn
      rw [abs_of_neg hz_nn]
      have hneg_mod : (-z) % (p:ℤ)=((a+p - a₀) % p:ℕ):=by
       have h1 : (-z) % (p:ℤ)=((a:ℤ)+(p:ℤ) - (a₀:ℤ)) % (p:ℤ):=by
        have hz_eq : -z=(a:ℤ) - k+(p:ℤ)*r:=by simp only [z];ring
        rw [hz_eq,Int.add_emod,Int.mul_emod_right,add_zero,Int.emod_emod,Int.sub_emod,hk_mod]
        have : ((a:ℤ)+(p:ℤ) - (a₀:ℤ)) % (p:ℤ)=((a:ℤ) - (a₀:ℤ)) % (p:ℤ):=by rw [show (a:ℤ)+(p:ℤ) - (a₀:ℤ)=((a:ℤ) - (a₀:ℤ))+(p:ℤ) by ring,Int.add_emod_right]
        rw [this,Int.sub_emod];simp only [Int.emod_emod,← Int.sub_emod]
       rw [h1]
       have hnn : (a:ℤ)+(p:ℤ) - (a₀:ℤ)=((a+p - a₀:ℕ):ℤ):=by omega
       rw [hnn];exact_mod_cast rfl
      have hdiv_eq : (p:ℤ)*((-z)/(p:ℤ))+(-z) % (p:ℤ)=-z:=Int.mul_ediv_add_emod (-z) (p:ℤ)
      have hq_nn : 0≤ (-z)/(p:ℤ):=Int.ediv_nonneg (by omega) (by omega)
      by_cases hq0 : (-z)/(p:ℤ)=0
      ·
       rw [hq0,mul_zero,zero_add,hneg_mod] at hdiv_eq
       have : (m a:ℤ)≤ ((a+p - a₀) % p:ℕ):=by exact_mod_cast min_le_left _ _
       omega
      ·
       have hle : (p:ℤ)≤ -z:=by
        have hrem_nn:=Int.emod_nonneg (-z) (show (p:ℤ)≠0 by exact_mod_cast hp_pos.ne')
        have hq1 : (1:ℤ)≤ (-z)/(p:ℤ):=by omega
        have hp_posZ : (0:ℤ)< (p:ℤ):=by exact_mod_cast hp_pos
        nlinarith only [hdiv_eq,hrem_nn,hq1,hp_posZ]
       have hm_lt : (m a:ℤ)≤ (p:ℤ):=by
        have : m a≤ (a+p - a₀) % p:=min_le_left _ _
        have : (a+p - a₀) % p< p:=Nat.mod_lt _ hp_pos
        omega
       omega
    exact_mod_cast hz_abs
   have habs_ge : (m a:ℝ)/2≤ |(p:ℝ)*(θ - (a:ℝ)/(p:ℝ) - (r:ℝ))| := by
    rw [harg]
    have htri:=abs_sub_abs_le_abs_sub (z:ℝ) (-u)
    rw [sub_neg_eq_add,abs_neg] at htri
    have hm1R : (1:ℝ)≤ m a:=by exact_mod_cast hm1
    linarith
   unfold dI
   rw [abs_mul,abs_of_pos hp_posR] at habs_ge
   rw [div_le_iff₀ (by positivity)]
   linarith
  have hterm_le : ∀ a∈(Icc 1 (p - 1)).erase a₀,
    (1/(p:ℝ))*‖WpHat K p (θ - (a:ℝ)/(p:ℝ))‖≤ 8/((K:ℝ)*(m a:ℝ)^2):=by
   intro a ha
   obtain ⟨hm1,hmd⟩:=hm_dist a ha
   have hm_pos : (0:ℝ)< m a:=by exact_mod_cast hm1
   have hdist_pos : 0< dI (θ - (a:ℝ)/(p:ℝ)):=lt_of_lt_of_le (by positivity) hmd
   have hw:=norm_WpHat_le_inv_distSq K p hK hp_pos _ hdist_pos
   have hsq : ((m a:ℝ)/(2*(p:ℝ)))^2≤ (dI (θ - (a:ℝ)/(p:ℝ)))^2 :=
    sq_le_sq' (by linarith [show 0≤ (m a:ℝ)/(2*(p:ℝ)) by positivity]) hmd
   calc (1/(p:ℝ))*‖WpHat K p (θ - (a:ℝ)/(p:ℝ))‖
       ≤ (1/(p:ℝ))*(2/((K:ℝ)*(p:ℝ)*(dI (θ - (a:ℝ)/(p:ℝ)))^2)) :=
         mlml hw (by positivity)
     _ ≤ (1/(p:ℝ))*(2/((K:ℝ)*(p:ℝ)*((m a:ℝ)/(2*(p:ℝ)))^2)) :=
         mlml (dldl (by norm_num) (by positivity)
           (mlml hsq (by positivity))) (by positivity)
     _ = 8/((K:ℝ)*(m a:ℝ)^2):=by field_simp;ring
  rw [mul_sum]
  have hsum1:=sls hterm_le
  have hfiber : ∑ a∈(Icc 1 (p - 1)).erase a₀,8/((K:ℝ)*(m a:ℝ)^2) ≤
    ∑ k∈Icc 1 p,16/((K:ℝ)*(k:ℝ)^2):=by
   have hmap : ∀ a∈(Icc 1 (p - 1)).erase a₀,m a∈Icc 1 p:=fun a ha=>by
    refine mem_Icc.mpr ⟨(hm_dist a ha).1,?_⟩
    exact (min_le_left _ _).trans (Nat.mod_lt _ hp_pos).le
   have hby:=sum_fiberwise_of_maps_to hmap (fun a=>8/((K:ℝ)*(m a:ℝ)^2))
   rw [← hby]
   refine sls fun k hk=>?_
   have hcard2 : (((Icc 1 (p - 1)).erase a₀).filter (fun a=>m a=k)).card≤ 2:=by
    have hsub : ((Icc 1 (p - 1)).erase a₀).filter (fun a=>m a=k) ⊆
      {(a₀+k) % p,(a₀+p - k % p) % p}:=by
     intro a ha
     have ha1:=mem_filter.mp ha
     have ha_bd:=mem_Icc.mp (mem_erase.mp ha1.1).2
     have hmeq : min ((a+p - a₀) % p) ((a₀+p - a) % p)=k:=ha1.2
     simp only [mem_insert,mem_singleton]
     rcases min_cases ((a+p - a₀) % p) ((a₀+p - a) % p) with ⟨hL,_⟩ | ⟨hR,_⟩
     ·
      left
      have h1 : (a+p - a₀) % p=k:=by omega
      have h2 : a % p=(a₀+k) % p:=by
       rw [← h1,Nat.add_mod,Nat.mod_mod,← Nat.add_mod]
       have : a₀+(a+p - a₀)=a+p:=by omega
       rw [this,Nat.add_mod_right]
      rwa [Nat.mod_eq_of_lt (by omega)] at h2
     ·
      right
      have h1 : (a₀+p - a) % p=k:=by omega
      have hk_lt : k< p:=by rw [← h1];exact Nat.mod_lt _ hp_pos
      have h2 : a % p=(a₀+p - k % p) % p:=by
       rw [Nat.mod_eq_of_lt hk_lt,← h1]
       by_cases hle : a≤ a₀
       ·
        have : (a₀+p - a) % p=a₀ - a:=by
         rw [show a₀+p - a=(a₀ - a)+p by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
        rw [this,show a₀+p - (a₀ - a)=a+p by omega,Nat.add_mod_right]
       ·
        have : (a₀+p - a) % p=a₀+p - a:=Nat.mod_eq_of_lt (by omega)
        rw [this,show a₀+p - (a₀+p - a)=a by omega]
      rwa [Nat.mod_eq_of_lt (by omega)] at h2
    exact (card_le_card hsub).trans card_le_two
   have hcongr : ∑ a∈((Icc 1 (p - 1)).erase a₀).filter (fun a=>m a=k),
      8/((K:ℝ)*(m a:ℝ)^2) =
     ((((Icc 1 (p - 1)).erase a₀).filter (fun a=>m a=k)).card:ℝ) *
      (8/((K:ℝ)*(k:ℝ)^2)):=by
    rw [scong rfl fun a ha=>by rw [(mem_filter.mp ha).2],sum_const,nsmul_eq_mul]
   rw [hcongr]
   calc _ ≤ 2*(8/((K:ℝ)*(k:ℝ)^2)) :=
         mlmr (by exact_mod_cast hcard2) (by positivity)
     _ = 16/((K:ℝ)*(k:ℝ)^2):=by ring
  have hinvsq : ∑ k∈Icc 1 p,(1:ℝ)/((k:ℝ)^2)≤ 2:=by
   have htele : ∀ n : ℕ,∑ k∈Icc 1 (n+1),(1:ℝ)/((k:ℝ)^2)≤ 2 - 1/((n+1:ℕ):ℝ):=by
    intro n
    induction n with
    | zero=>simp;norm_num
    | succ j ihj =>
     have hI : Icc 1 (j+1+1)=insert (j+2) (Icc 1 (j+1)):=by ext x;simp only [mem_Icc,mem_insert];omega
     rw [hI,sum_insert (by simp)]
     have hj1 : (1:ℝ)≤ (j+1:ℕ):=by exact_mod_cast (by omega : 1≤ j+1)
     have hstep : (1:ℝ)/((j+2:ℕ):ℝ)^2≤ 1/((j+1:ℕ):ℝ) - 1/((j+2:ℕ):ℝ):=by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity),div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
     linarith
   have h1:=htele (p - 1)
   have hp_eq : p - 1+1=p:=by omega
   rw [hp_eq] at h1
   linarith [show (0:ℝ)≤ 1/(p:ℝ) by positivity]
  refine hsum1.trans (hfiber.trans ?_)
  have hrew : ∑ k∈Icc 1 p,16/((K:ℝ)*(k:ℝ)^2) =
    (16/(K:ℝ))*∑ k∈Icc 1 p,(1:ℝ)/((k:ℝ)^2):=by
   rw [mul_sum];refine scong rfl fun _ _=>by ring
  rw [hrew]
  calc (16/(K:ℝ))*∑ k∈Icc 1 p,(1:ℝ)/((k:ℝ)^2)
      ≤ (16/(K:ℝ))*2:=mlml hinvsq (by positivity)
    _ = 32/(K:ℝ):=by ring
 rw [D_trig_eq_sum_WpHat K M hK (by omega) P hPsub θ]
 have hnorm_sum : ‖∑ p∈P,(1/(p:ℂ))*∑ a∈Icc 1 (p - 1),WpHat K p (θ - (a:ℝ)/(p:ℝ))‖ ≤
   ∑ p∈P,(1/(p:ℝ))*∑ a∈Icc 1 (p - 1),‖WpHat K p (θ - (a:ℝ)/(p:ℝ))‖:=by
  calc _ ≤ ∑ p∈P,‖(1/(p:ℂ))*∑ a∈Icc 1 (p - 1),WpHat K p (θ - (a:ℝ)/(p:ℝ))‖:=norm_sum_le _ _
    _ ≤ ∑ p∈P,(1/(p:ℝ))*∑ a∈Icc 1 (p - 1),‖WpHat K p (θ - (a:ℝ)/(p:ℝ))‖:=by
        refine sls fun p _=>?_
        rw [norm_mul,norm_div,norm_one,Complex.norm_natCast]
        exact mlml (norm_sum_le _ _) (by positivity)
 refine hnorm_sum.trans ?_
 have hK24_ge : (1:ℝ)/(K:ℝ)≤ (K:ℝ)^(-(1:ℝ)/24)*(K:ℝ):=by
  have h1 : (K:ℝ)^((1:ℝ)/24)≤ (K:ℝ)^(2:ℕ):=by rw [← rpow_natCast];exact rplex (by linarith) (by norm_num)
  rw [neg_div,rpow_neg hKpos.le,div_le_iff₀ hKpos,mul_assoc,← sq,inv_mul_eq_div,
    one_le_div (rppos hKpos _)]
  exact h1
 by_cases hA : dI θ< 1/(4*(M:ℝ))
 ·
  have hterm_A : ∀ p∈P,
    (1/(p:ℝ))*∑ a∈Icc 1 (p - 1),‖WpHat K p (θ - (a:ℝ)/(p:ℝ))‖≤ 32/(K:ℝ):=by
   intro p hp
   have hp_bd:=mem_Icc.mp (mem_filter.mp (hP hp)).1
   set k:=round θ
   have hpu_lt : |(p:ℝ)*θ - ((p:ℤ)*k:ℤ)| < 1/2:=by
    have : (p:ℝ)*θ - ((p:ℤ)*k:ℤ)=(p:ℝ)*(θ - k):=by push_cast;ring
    rw [this,abs_mul,abs_of_nonneg (ncnn p)]
    have hpk : |θ - k| = dI θ:=rfl
    rw [hpk]
    calc (p:ℝ)*dI θ≤ (2*(M:ℝ))*dI θ :=
          mlmr (by exact_mod_cast hp_bd.2) (dI_nn _)
      _ < (2*(M:ℝ))*(1/(4*(M:ℝ))):=mul_lt_mul_of_pos_left hA (by positivity)
      _ = 1/2:=by field_simp;ring
   have ha₀_zero : (round ((p:ℝ)*θ) % (p:ℤ)).toNat=0:=by
    have hreq : round ((p:ℝ)*θ)=(p:ℤ)*k:=by
     rw [round_eq]
     exact Int.floor_eq_iff.mpr ⟨by linarith [(abs_lt.mp hpu_lt).1],by linarith [(abs_lt.mp hpu_lt).2]⟩
    rw [hreq,Int.mul_emod_right];rfl
   have hnot0 : (round ((p:ℝ)*θ) % (p:ℤ)).toNat ∉ Icc 1 (p - 1):=by rw [ha₀_zero];simp
   have h1:=htail_p p hp
   dsimp only at h1
   rwa [Finset.erase_eq_of_notMem hnot0] at h1
  calc ∑ p∈P,(1/(p:ℝ))*∑ a∈Icc 1 (p - 1),‖WpHat K p (θ - (a:ℝ)/(p:ℝ))‖
      ≤ ∑ _p∈P,(32/(K:ℝ)):=sls hterm_A
    _ = (P.card:ℝ)*(32/(K:ℝ)):=by rw [sum_const,nsmul_eq_mul]
    _ ≤ (320*((M:ℝ)/log M))*(32/(K:ℝ)) :=
        mlmr hP_card (by positivity)
    _ = 10240*(1/(K:ℝ))*((M:ℝ)/log M):=by ring
    _ ≤ 10240*((K:ℝ)^(-(1:ℝ)/24)*(K:ℝ))*((M:ℝ)/log M) :=
        mlmr (mlml hK24_ge (by norm_num)) (by positivity)
    _ = 10240*(K:ℝ)^(-(1:ℝ)/24)*((K:ℝ)*(M:ℝ)/log M):=by ring
    _ ≤ nLC*(K:ℝ)^(-(1:ℝ)/24)*((K:ℝ)*(M:ℝ)/log M):=by
        unfold nLC
        have:=nCC_pos
        refine mlmr (mlmr (by linarith) (rpnn hKpos.le _)) (by positivity)
 ·
  push Not at hA
  set δ:ℝ:= (K:ℝ)^(-(1:ℝ)/3)
  have hK13_le : (K:ℝ)^(-(1:ℝ)/3)≤ (K:ℝ)^(-(1:ℝ)/24)*(K:ℝ):=by
   have h1 : (K:ℝ)^(-(1:ℝ)/3)≤ (K:ℝ)^(-(1:ℝ)/24) :=
    rplex (by linarith) (by norm_num)
   have hKge1 : (1:ℝ)≤ K:=by linarith
   nlinarith [rpnn hKpos.le (-(1:ℝ)/24)]
  have hterm_B : ∀ p∈P,
    (1/(p:ℝ))*∑ a∈Icc 1 (p - 1),‖WpHat K p (θ - (a:ℝ)/(p:ℝ))‖ ≤
     32/(K:ℝ)+2*(K:ℝ)^(-(1:ℝ)/3) +
     (if dI ((p:ℝ)*θ)≤ δ then 4*(K:ℝ) else 0):=by
   intro p hp
   have hp_mem:=mem_filter.mp (hP hp)
   have hp_pos : 0< p:=hp_mem.2.pos
   have hp_posR : (0:ℝ)< p:=by exact_mod_cast hp_pos
   set a₀:ℕ:= (round ((p:ℝ)*θ) % (p:ℤ)).toNat
   have ht:=htail_p p hp
   dsimp only at ht
   by_cases ha₀_mem : a₀∈Icc 1 (p - 1)
   ·
    rw [← add_sum_erase _ _ ha₀_mem,mul_add]
    have ha₀_bd : (1/(p:ℝ))*‖WpHat K p (θ - (a₀:ℝ)/(p:ℝ))‖ ≤
      2*(K:ℝ)^(-(1:ℝ)/3)+(if dI ((p:ℝ)*θ)≤ δ then 4*(K:ℝ) else 0):=by
     split_ifs with hnear
     ·
      have htriv:=norm_WpHat_le_trivial K p hK hp_pos (θ - (a₀:ℝ)/(p:ℝ))
      have h1 : (1/(p:ℝ))*‖WpHat K p (θ - (a₀:ℝ)/(p:ℝ))‖≤ 4*(K:ℝ):=by
       calc (1/(p:ℝ))*‖WpHat K p (θ - (a₀:ℝ)/(p:ℝ))‖
           ≤ (1/(p:ℝ))*(4*(K:ℝ)*(p:ℝ)):=mlml htriv (by positivity)
         _ = 4*(K:ℝ):=by field_simp
      linarith [rpnn hKpos.le (-(1:ℝ)/3)]
     ·
      push Not at hnear
      have hdist_eq : dI (θ - (a₀:ℝ)/(p:ℝ))=dI ((p:ℝ)*θ)/(p:ℝ):=by
       set k:=round ((p:ℝ)*θ)
       set u:=(p:ℝ)*θ - (k:ℝ)
       have hdiv : k=(p:ℤ)*(k/(p:ℤ))+(a₀:ℤ):=by
        have hnn : 0≤ k % (p:ℤ):=Int.emod_nonneg _ (by exact_mod_cast hp_pos.ne')
        have h1:=Int.mul_ediv_add_emod k (p:ℤ)
        have h2 : (a₀:ℤ)=k % (p:ℤ):=Int.toNat_of_nonneg hnn
        linarith
       have harg : θ - (a₀:ℝ)/(p:ℝ)=u/(p:ℝ)+((k/(p:ℤ):ℤ):ℝ):=by
        have hdivR : (k:ℝ)=(p:ℝ)*((k/(p:ℤ):ℤ):ℝ)+(a₀:ℝ):=by exact_mod_cast hdiv
        simp only [u];field_simp;linarith
       have hu_half : |u/(p:ℝ)| ≤ 1/2:=by
        rw [abs_div,abs_of_pos hp_posR]
        have hu12 : |u| ≤ 1/2:=abs_sub_round _
        have hp1 : (1:ℝ)≤ p:=by exact_mod_cast hp_pos
        rw [div_le_iff₀ hp_posR];linarith
       rw [harg,dI_ai,dI_eqh hu_half,abs_div,abs_of_pos hp_posR]
       rfl
      have hdist_gt : δ/(p:ℝ)< dI (θ - (a₀:ℝ)/(p:ℝ)):=by rw [hdist_eq];exact div_lt_div_of_pos_right hnear hp_posR
      have hdist_pos : 0< dI (θ - (a₀:ℝ)/(p:ℝ)):=lt_trans (by positivity) hdist_gt
      have hw:=norm_WpHat_le_inv_distSq K p hK hp_pos _ hdist_pos
      have hsq : (δ/(p:ℝ))^2≤ (dI (θ - (a₀:ℝ)/(p:ℝ)))^2 :=
       sq_le_sq' (by linarith [show 0≤ δ/(p:ℝ) by positivity]) hdist_gt.le
      have hδsq : (K:ℝ)*δ^2=(K:ℝ)^((1:ℝ)/3):=by
       simp only [δ];rw [← rpow_natCast,← rpow_mul hKpos.le]
       nth_rw 1 [← rpow_one (K:ℝ)]
       rw [← rpow_add hKpos];congr 1;norm_num
      have hinv : 2/((K:ℝ)^((1:ℝ)/3))=2*(K:ℝ)^(-(1:ℝ)/3):=by rw [neg_div,rpow_neg hKpos.le,div_eq_mul_inv]
      calc (1/(p:ℝ))*‖WpHat K p (θ - (a₀:ℝ)/(p:ℝ))‖
          ≤ (1/(p:ℝ))*(2/((K:ℝ)*(p:ℝ)*(dI (θ - (a₀:ℝ)/(p:ℝ)))^2)) :=
            mlml hw (by positivity)
        _ ≤ (1/(p:ℝ))*(2/((K:ℝ)*(p:ℝ)*(δ/(p:ℝ))^2)) :=
            mlml (dldl (by norm_num) (by positivity)
              (mlml hsq (by positivity))) (by positivity)
        _ = 2/((K:ℝ)*δ^2):=by field_simp
        _ = 2*(K:ℝ)^(-(1:ℝ)/3)+0:=by rw [hδsq,hinv,add_zero]
    linarith
   ·
    rw [← Finset.erase_eq_of_notMem ha₀_mem]
    have hif_nn : 0≤ (if dI ((p:ℝ)*θ)≤ δ then 4*(K:ℝ) else 0):=by split_ifs <;> positivity
    linarith [rpnn hKpos.le (-(1:ℝ)/3)]
  have hcnt:=cpd_le K M hK hM hK_hi P hP θ hA
  calc ∑ p∈P,(1/(p:ℝ))*∑ a∈Icc 1 (p - 1),‖WpHat K p (θ - (a:ℝ)/(p:ℝ))‖
      ≤ ∑ p∈P,(32/(K:ℝ)+2*(K:ℝ)^(-(1:ℝ)/3) +
          (if dI ((p:ℝ)*θ)≤ δ then 4*(K:ℝ) else 0)):=sls hterm_B
    _ = (P.card:ℝ)*(32/(K:ℝ))+(P.card:ℝ)*(2*(K:ℝ)^(-(1:ℝ)/3)) +
          4*(K:ℝ)*((P.filter (fun p : ℕ=>dI ((p:ℝ)*θ)≤ δ)).card:ℝ):=by
        rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,
            nsmul_eq_mul,nsmul_eq_mul,← sum_filter,sum_const,nsmul_eq_mul]
        ring
    _ ≤ (320*((M:ℝ)/log M))*(32/(K:ℝ)) +
          (320*((M:ℝ)/log M))*(2*(K:ℝ)^(-(1:ℝ)/3)) +
          4*(K:ℝ)*(nCC*(K:ℝ)^(-(1:ℝ)/24)*((M:ℝ)/log M)) :=
        ala (ala (mlmr hP_card (by positivity))
          (mlmr hP_card (by positivity)))
          (mlml hcnt (by positivity))
    _ ≤ 10240*((K:ℝ)^(-(1:ℝ)/24)*(K:ℝ))*((M:ℝ)/log M) +
          640*((K:ℝ)^(-(1:ℝ)/24)*(K:ℝ))*((M:ℝ)/log M) +
          4*nCC*(K:ℝ)^(-(1:ℝ)/24)*((K:ℝ)*(M:ℝ)/log M):=by
        have h1 : (320*((M:ℝ)/log M))*(32/(K:ℝ)) ≤
            10240*((K:ℝ)^(-(1:ℝ)/24)*(K:ℝ))*((M:ℝ)/log M):=by
          have:=mlmr (mlml hK24_ge (by norm_num : (0:ℝ)≤ 10240))
            (dnn hMpos.le hlogM_pos.le)
          linarith [show (320*((M:ℝ)/log M))*(32/(K:ℝ)) =
            10240*(1/(K:ℝ))*((M:ℝ)/log M) by ring]
        have h2 : (320*((M:ℝ)/log M))*(2*(K:ℝ)^(-(1:ℝ)/3)) ≤
            640*((K:ℝ)^(-(1:ℝ)/24)*(K:ℝ))*((M:ℝ)/log M):=by
          have:=mlmr (mlml hK13_le (by norm_num : (0:ℝ)≤ 640))
            (dnn hMpos.le hlogM_pos.le)
          linarith [show (320*((M:ℝ)/log M))*(2*(K:ℝ)^(-(1:ℝ)/3)) =
            640*(K:ℝ)^(-(1:ℝ)/3)*((M:ℝ)/log M) by ring]
        have h3 : 4*(K:ℝ)*(nCC*(K:ℝ)^(-(1:ℝ)/24)*((M:ℝ)/log M)) =
            4*nCC*(K:ℝ)^(-(1:ℝ)/24)*((K:ℝ)*(M:ℝ)/log M):=by ring
        linarith only [h1,h2,h3]
    _ = nLC*(K:ℝ)^(-(1:ℝ)/24)*((K:ℝ)*(M:ℝ)/log M):=by unfold nLC;ring
lemma sI32 (n:ℕ) :
  ∑ k∈Icc 1 n,(k:ℝ)^(-(3:ℝ)/2)≤ 3:=by
 have htele : ∀ m : ℕ,∑ k∈Icc 1 (m+1),(k:ℝ)^(-(3:ℝ)/2)≤ 3 - 2/sqrt ((m+1:ℕ):ℝ):=by
  intro m
  induction m with
  | zero=>simp;norm_num
  | succ j ih =>
   have hI : Icc 1 (j+1+1)=insert (j+2) (Icc 1 (j+1)):=by ext x;simp only [mem_Icc,mem_insert];omega
   rw [hI,sum_insert (by simp)]
   have hj1 : (0:ℝ)< ((j+1:ℕ):ℝ):=by positivity
   have hj2 : (0:ℝ)< ((j+2:ℕ):ℝ):=by positivity
   have hs1 : 0< sqrt ((j+1:ℕ):ℝ):=sqrt_pos.mpr hj1
   have hs2 : 0< sqrt ((j+2:ℕ):ℝ):=sqrt_pos.mpr hj2
   have hpow : ((j+2:ℕ):ℝ)^(-(3:ℝ)/2)=1/(((j+2:ℕ):ℝ)*sqrt ((j+2:ℕ):ℝ)):=by
    rw [neg_div,rpow_neg hj2.le,sqrt_eq_rpow,one_div]
    congr 1;nth_rw 2 [← rpow_one ((j+2:ℕ):ℝ)];rw [← rpow_add hj2];congr 1;norm_num
   have hstep : ((j+2:ℕ):ℝ)^(-(3:ℝ)/2) ≤
     2/sqrt ((j+1:ℕ):ℝ) - 2/sqrt ((j+2:ℕ):ℝ):=by
    rw [hpow,div_sub_div _ _ hs1.ne' hs2.ne',div_le_div_iff₀ (by positivity) (by positivity)]
    have hdiff_sq : (sqrt ((j+2:ℕ):ℝ) - sqrt ((j+1:ℕ):ℝ)) *
      (sqrt ((j+2:ℕ):ℝ)+sqrt ((j+1:ℕ):ℝ))=1:=by
     have h1 : (sqrt ((j+2:ℕ):ℝ))^2=((j+2:ℕ):ℝ):=sq_sqrt hj2.le
     have h2 : (sqrt ((j+1:ℕ):ℝ))^2=((j+1:ℕ):ℝ):=sq_sqrt hj1.le
     have hd : ((j+2:ℕ):ℝ) - ((j+1:ℕ):ℝ)=1:=by push_cast;ring
     nlinarith only [h1,h2,hd]
    have hsum_le : sqrt ((j+1:ℕ):ℝ)*(sqrt ((j+2:ℕ):ℝ)+sqrt ((j+1:ℕ):ℝ)) ≤
      2*((j+2:ℕ):ℝ):=by
     have hle1 : sqrt ((j+1:ℕ):ℝ)≤ sqrt ((j+2:ℕ):ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast (by omega : j+1≤ j+2))
     have h1 : (sqrt ((j+2:ℕ):ℝ))^2=((j+2:ℕ):ℝ):=sq_sqrt hj2.le
     have h2 : (sqrt ((j+1:ℕ):ℝ))^2=((j+1:ℕ):ℝ):=sq_sqrt hj1.le
     have h3 : ((j+1:ℕ):ℝ)≤ ((j+2:ℕ):ℝ):=by exact_mod_cast (by omega : j+1≤ j+2)
     nlinarith only [hle1,h1,h2,h3,hs1,hs2]
    have hmul:=mlmr hsum_le hs2.le
    have hpos_sum : 0< sqrt ((j+2:ℕ):ℝ)+sqrt ((j+1:ℕ):ℝ):=by linarith
    have hprod_le : 1*(sqrt ((j+1:ℕ):ℝ)*sqrt ((j+2:ℕ):ℝ)) *
       (sqrt ((j+2:ℕ):ℝ)+sqrt ((j+1:ℕ):ℝ)) ≤
      (2*sqrt ((j+2:ℕ):ℝ) - 2*sqrt ((j+1:ℕ):ℝ)) *
       (((j+2:ℕ):ℝ)*sqrt ((j+2:ℕ):ℝ)) *
       (sqrt ((j+2:ℕ):ℝ)+sqrt ((j+1:ℕ):ℝ)):=by
     have hrhs : (2*sqrt ((j+2:ℕ):ℝ) - 2*sqrt ((j+1:ℕ):ℝ)) *
        (((j+2:ℕ):ℝ)*sqrt ((j+2:ℕ):ℝ)) *
        (sqrt ((j+2:ℕ):ℝ)+sqrt ((j+1:ℕ):ℝ)) =
       2*((sqrt ((j+2:ℕ):ℝ) - sqrt ((j+1:ℕ):ℝ)) *
        (sqrt ((j+2:ℕ):ℝ)+sqrt ((j+1:ℕ):ℝ))) *
        (((j+2:ℕ):ℝ)*sqrt ((j+2:ℕ):ℝ)):=by ring
     rw [hrhs,hdiff_sq]
     linarith only [hmul]
    rw [mul_comm (sqrt ((j+1:ℕ):ℝ)) 2]
    exact le_of_mul_le_mul_right hprod_le hpos_sum
   linarith
 cases n with
 | zero=>simp
 | succ m=>linarith [htele m,show (0:ℝ)≤ 2/sqrt ((m+1:ℕ):ℝ) by positivity]
lemma p4_eq (L B:ℕ) (hL : 1≤ L) (hBL : 2*B< L) (c : ℕ→ℝ) :
  (1/(L:ℝ))*∑ j∈range L,
    ‖∑ s∈Icc 1 B,(c s:ℂ)*eC ((s:ℝ)*((j:ℝ)/(L:ℝ)))‖^4 =
   ∑ s₁∈Icc 1 B,∑ s₂∈Icc 1 B,∑ s₃∈Icc 1 B,∑ s₄∈Icc 1 B,
    if s₁+s₂=s₃+s₄ then c s₁*c s₂*c s₃*c s₄ else 0:=by
 have hL_pos : 0< L:=by omega
 have hLneC : (L:ℂ)≠0:=by exact_mod_cast hL_pos.ne'
 set P : ℕ→ℂ:=fun j=>∑ s∈Icc 1 B,(c s:ℂ)*eC ((s:ℝ)*((j:ℝ)/(L:ℝ)))
 have hC : (((1/(L:ℝ))*∑ j∈range L,‖P j‖^4:ℝ):ℂ) =
   (((∑ s₁∈Icc 1 B,∑ s₂∈Icc 1 B,∑ s₃∈Icc 1 B,∑ s₄∈Icc 1 B,
     if s₁+s₂=s₃+s₄ then c s₁*c s₂*c s₃*c s₄ else 0:ℝ):ℂ)):=by
  rw [ofReal_mul,ofReal_div,ofReal_one,ofReal_natCast,ofReal_sum]
  have hj_term : ∀ j∈range L,
    ((‖P j‖^4:ℝ):ℂ) =
    ∑ s₁∈Icc 1 B,∑ s₂∈Icc 1 B,∑ s₃∈Icc 1 B,∑ s₄∈Icc 1 B,
     ((c s₁*c s₂*c s₃*c s₄:ℝ):ℂ) *
      eC ((j:ℝ)*((((s₁+s₂:ℕ):ℤ) - ((s₃+s₄:ℕ):ℤ):ℤ):ℝ)/(L:ℝ)):=by
   intro j _
   have hpow4 : ((‖P j‖^4:ℝ):ℂ)=P j*P j*starRingEnd ℂ (P j)*starRingEnd ℂ (P j):=by
    have h1 : ‖P j‖^4=(‖P j‖^2)^2:=by ring
    rw [h1,ofReal_pow,sq_norm_eq_mul_conj];ring
   rw [hpow4]
   have hconj : starRingEnd ℂ (P j)=∑ s∈Icc 1 B,(c s:ℂ)*eC (-((s:ℝ)*((j:ℝ)/(L:ℝ)))):=by
    simp only [P,map_sum]
    refine scong rfl fun s _=>by rw [map_mul,conj_ofReal,eCj]
   rw [hconj];simp only [P]
   rw [mul_assoc,mul_assoc,sum_mul]
   refine scong rfl fun s₁ _=>?_
   rw [sum_mul,mul_sum]
   refine scong rfl fun s₂ _=>?_
   rw [sum_mul,mul_sum,mul_sum]
   refine scong rfl fun s₃ _=>?_
   rw [mul_sum,mul_sum,mul_sum]
   refine scong rfl fun s₄ _=>?_
   have he : eC ((s₁:ℝ)*((j:ℝ)/(L:ℝ)))*eC ((s₂:ℝ)*((j:ℝ)/(L:ℝ))) *
     eC (-((s₃:ℝ)*((j:ℝ)/(L:ℝ))))*eC (-((s₄:ℝ)*((j:ℝ)/(L:ℝ)))) =
     eC ((j:ℝ)*((((s₁+s₂:ℕ):ℤ) - ((s₃+s₄:ℕ):ℤ):ℤ):ℝ)/(L:ℝ)):=by
    rw [← eCa,← eCa,← eCa];congr 1;push_cast;ring
   rw [← he];push_cast;ring
  rw [scong rfl hj_term,sum_comm]
  have hswap : ∑ s₁∈Icc 1 B,∑ j∈range L,∑ s₂∈Icc 1 B,
     ∑ s₃∈Icc 1 B,∑ s₄∈Icc 1 B,
      ((c s₁*c s₂*c s₃*c s₄:ℝ):ℂ) *
       eC ((j:ℝ)*((((s₁+s₂:ℕ):ℤ) - ((s₃+s₄:ℕ):ℤ):ℤ):ℝ)/(L:ℝ)) =
    ∑ s₁∈Icc 1 B,∑ s₂∈Icc 1 B,∑ s₃∈Icc 1 B,∑ s₄∈Icc 1 B,
     ((c s₁*c s₂*c s₃*c s₄:ℝ):ℂ) *
      ∑ j∈range L,
       eC ((j:ℝ)*((((s₁+s₂:ℕ):ℤ) - ((s₃+s₄:ℕ):ℤ):ℤ):ℝ)/(L:ℝ)):=by
   refine scong rfl fun s₁ _=>?_
   rw [sum_comm]
   refine scong rfl fun s₂ _=>?_
   rw [sum_comm]
   refine scong rfl fun s₃ _=>?_
   rw [sum_comm]
   refine scong rfl fun s₄ _=>(mul_sum _ _ _).symm
  rw [hswap,mul_sum]
  simp_rw [ofReal_sum]
  refine scong rfl fun s₁ hs₁=>?_
  rw [mul_sum]
  refine scong rfl fun s₂ hs₂=>?_
  rw [mul_sum]
  refine scong rfl fun s₃ hs₃=>?_
  rw [mul_sum]
  refine scong rfl fun s₄ hs₄=>?_
  rw [sum_eChar_div_nat L hL_pos]
  have hdvd : ((L:ℤ) ∣ (((s₁+s₂:ℕ):ℤ) - ((s₃+s₄:ℕ):ℤ)))↔s₁+s₂=s₃+s₄:=by
   constructor
   ·
    rintro ⟨t,ht⟩
    have h1:=mem_Icc.mp hs₁;have h2:=mem_Icc.mp hs₂
    have h3:=mem_Icc.mp hs₃;have h4:=mem_Icc.mp hs₄
    have ht0 : t=0:=by
     by_contra htne
     have h1t : (1:ℤ)≤ |t| := Int.one_le_abs htne
     have habs : (L:ℤ)≤ |(L:ℤ)*t| := by rw [abs_mul,abs_of_pos (by exact_mod_cast hL_pos)];nlinarith
     have hlt : |(((s₁+s₂:ℕ):ℤ) - ((s₃+s₄:ℕ):ℤ))| < (L:ℤ):=by rw [abs_lt];constructor <;> omega
     linarith [show |(((s₁+s₂:ℕ):ℤ) - ((s₃+s₄:ℕ):ℤ))| = |(L:ℤ)*t| by rw [ht]]
    rw [ht0,mul_zero] at ht;omega
   · intro h;rw [h,sub_self];exact dvd_zero _
  simp only [hdvd]
  split_ifs
  · push_cast;field_simp [hLneC]
  · simp
 exact_mod_cast hC
lemma p4_mo (L B:ℕ) (hL : 1≤ L) (hBL : 2*B< L) (c₁ c₂ : ℕ→ℝ)
  (h0 : ∀ s∈Icc 1 B,0≤ c₁ s) (hle : ∀ s∈Icc 1 B,c₁ s≤ c₂ s) :
  (1/(L:ℝ))*∑ j∈range L,
    ‖∑ s∈Icc 1 B,(c₁ s:ℂ)*eC ((s:ℝ)*((j:ℝ)/(L:ℝ)))‖^4 ≤
   (1/(L:ℝ))*∑ j∈range L,
    ‖∑ s∈Icc 1 B,(c₂ s:ℂ)*eC ((s:ℝ)*((j:ℝ)/(L:ℝ)))‖^4:=by
 rw [p4_eq L B hL hBL c₁,p4_eq L B hL hBL c₂]
 refine sls fun s₁ hs₁=>sls fun s₂ hs₂ =>
  sls fun s₃ hs₃=>sls fun s₄ hs₄=>?_
 split_ifs
 ·
  exact mlm (mlm (mlm (hle s₁ hs₁) (hle s₂ hs₂) (h0 s₂ hs₂) ((h0 s₁ hs₁).trans (hle s₁ hs₁)))
   (hle s₃ hs₃) (h0 s₃ hs₃) (mnn ((h0 s₁ hs₁).trans (hle s₁ hs₁)) ((h0 s₂ hs₂).trans (hle s₂ hs₂))))
   (hle s₄ hs₄) (h0 s₄ hs₄) (mnn (mnn ((h0 s₁ hs₁).trans (hle s₁ hs₁)) ((h0 s₂ hs₂).trans (hle s₂ hs₂)))
    ((h0 s₃ hs₃).trans (hle s₃ hs₃)))
 · exact le_refl 0
lemma Fnu_pt (K M q:ℕ) (a:ℤ) (θ β:ℝ)
  (hK : 64≤ K) (hM : pM0≤ M) (hK_hi : (K:ℝ)≤ (M:ℝ)^((1:ℝ)/100))
  (hq1 : 1≤ q) (hq_le : q≤ ⌊(M:ℝ)^((1:ℝ)/2)⌋₊) (hcop : Int.gcd a q=1)
  (hθ_eq : β=θ - (a:ℝ)/(q:ℝ)) (hβ_le : |β| ≤ 1/((q:ℝ)*(M:ℝ)^((1:ℝ)/2))) :
  let D:=sieveD M
  let r:ℕ:= ⌊((64*K*M:ℕ):ℝ) * |β|⌋₊
  ‖∑ m∈Icc 1 (10*K),nHI D M ((m:ℝ)*θ)‖/sG D ≤
   (256*c34*divC18)*((K:ℝ)*(M:ℝ)/sG D)*(q:ℝ)^(-(5:ℝ)/8) *
    ((r+1:ℕ):ℝ)^(-(3:ℝ)/4)+(M:ℝ)^((3:ℝ)/5):=by
 intro D r
 have hM_bg : bN0≤ M:=(le_max_left _ _).trans hM
 have hM80 : 2^80≤ M:=bN0_ge.trans hM_bg
 have hM_gt1 : 1< M:=lt_of_lt_of_le (by norm_num : 1< 2^80) hM80
 have hMpos : (0:ℝ)< M:=by exact_mod_cast (by omega : 0< M)
 have hMge1 : (1:ℝ)≤ M:=by exact_mod_cast (by omega : 1≤ M)
 have hKpos : (0:ℝ)< K:=by positivity
 have hq_pos : (0:ℝ)< q:=by exact_mod_cast hq1
 obtain ⟨hD2,hD_le,_,_,_⟩:=sD_bd M hM80
 have hGpos : 0< sG D:=sG_pos D (by omega)
 have hD2_le : (D:ℝ)^2≤ (M:ℝ)^((1:ℝ)/20):=by
  calc (D:ℝ)^2≤ ((M:ℝ)^((1:ℝ)/40))^2:=plpl (ncnn _) hD_le 2
    _ = (M:ℝ)^((1:ℝ)/20):=by rw [← rpow_natCast,← rpow_mul hMpos.le];norm_num
 have h10K_le_M : (10*K:ℝ)≤ (M:ℝ)^((1:ℝ)/50):=by
  have h10M : (10:ℝ)≤ (M:ℝ)^((1:ℝ)/100):=by
   have h216 : ((2^16:ℕ):ℝ)^(100:ℕ)≤ (M:ℝ):=by exact_mod_cast (le_max_right _ _).trans hM
   have hpow:=rple (by positivity) h216 (by norm_num : (0:ℝ)≤ 1/100)
   rw [← rpow_natCast,← rpow_mul (by positivity)] at hpow
   have hge : ((2^16:ℕ):ℝ)^(((100:ℕ):ℝ)*((1:ℝ)/100))=(2^16:ℝ):=by push_cast;norm_num
   rw [hge] at hpow
   have : (10:ℝ)≤ (2^16:ℝ):=by norm_num
   linarith
  calc (10*K:ℝ)≤ (M:ℝ)^((1:ℝ)/100)*(M:ℝ)^((1:ℝ)/100) :=
        mlm h10M hK_hi hKpos.le (by positivity)
    _ = (M:ℝ)^((1:ℝ)/50):=by rw [← rpow_add hMpos];congr 1;norm_num
 have hterm : ∀ m∈Icc 1 (10*K),
   ‖nHI D M ((m:ℝ)*θ)‖/sG D ≤
    (c34/sG D)*((q/zzA m q:ℕ):ℝ)^(-(3:ℝ)/4) *
     ‖∑ n∈Icc M (2*M),eC ((n:ℝ)*((m:ℝ)*β))‖ +
    (D:ℝ)^2*(30*(M:ℝ)^((1:ℝ)/2)*(10*(K:ℝ))):=by
  intro m hm
  have hm_bd:=mem_Icc.mp hm
  have hm_le_10K : (m:ℝ)≤ 10*(K:ℝ):=by exact_mod_cast hm_bd.2
  have h1:=nHI_mb M q m a θ β hM hq1 hq_le hcop hθ_eq hβ_le hm_bd.1 (hm_le_10K.trans h10K_le_M)
  dsimp only at h1
  have hdiv:=dldr h1 hGpos.le
  have hGS : sG D * |sS D (q/zzA m q)| / sG D ≤
    (c34/sG D)*((q/zzA m q:ℕ):ℝ)^(-(3:ℝ)/4):=by
   have hq'1 : 1≤ q/zzA m q:=Nat.div_pos (Nat.le_of_dvd hq1 (Nat.gcd_dvd_right m q)) (Nat.gcd_pos_of_pos_left q hm_bd.1)
   rw [mul_div_cancel_left₀ _ hGpos.ne']
   by_cases hsq : Squarefree (q/zzA m q)
   ·
    have hs1:=asS_le D (q/zzA m q) (by omega) hsq
    have hs2:=tpo_rp (q/zzA m q) hq'1 hsq
    have hrew : (3:ℝ)^(q/zzA m q).primeFactors.card/(((q/zzA m q).totient:ℝ)*sG D) =
      ((3:ℝ)^(q/zzA m q).primeFactors.card/((q/zzA m q).totient:ℝ))/sG D:=by ring
    rw [hrew] at hs1
    calc |sS D (q/zzA m q)| ≤ _:=hs1
      _ ≤ (c34*((q/zzA m q:ℕ):ℝ)^(-(3:ℝ)/4))/sG D:=dldr hs2 hGpos.le
      _ = (c34/sG D)*((q/zzA m q:ℕ):ℝ)^(-(3:ℝ)/4):=by ring
   ·
    rw [sS_0nsq D _ hsq,abs_zero]
    exact mnn (dnn (le_trans zero_le_one c34_ge_one) hGpos.le) (rpnn (ncnn _) _)
  have herr_m : sG D*(D:ℝ)^2*(30*(M:ℝ)^((1:ℝ)/2)*(m:ℝ))/sG D ≤
    (D:ℝ)^2*(30*(M:ℝ)^((1:ℝ)/2)*(10*(K:ℝ))):=by
   rw [show sG D*(D:ℝ)^2*(30*(M:ℝ)^((1:ℝ)/2)*(m:ℝ))/sG D =
    (D:ℝ)^2*(30*(M:ℝ)^((1:ℝ)/2)*(m:ℝ)) by field_simp [hGpos.ne']]
   exact mlml (mlml hm_le_10K (by positivity)) (sq_nonneg _)
  rw [add_div,mul_div_right_comm] at hdiv
  exact hdiv.trans (ala (mlmr hGS (nrmnn _)) herr_m)
 have herr_sum : ∑ _m∈Icc 1 (10*K),(D:ℝ)^2*(30*(M:ℝ)^((1:ℝ)/2)*(10*(K:ℝ))) ≤
   (M:ℝ)^((3:ℝ)/5):=by
  rw [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
  have h3000 : (3000:ℝ)≤ (M:ℝ)^((3:ℝ)/100):=by
   have h216 : ((2^16:ℕ):ℝ)^(100:ℕ)≤ (M:ℝ):=by exact_mod_cast (le_max_right _ _).trans hM
   have hpow:=rple (by positivity) h216 (by norm_num : (0:ℝ)≤ 3/100)
   rw [← rpow_natCast,← rpow_mul (by positivity)] at hpow
   have hge : ((2^16:ℕ):ℝ)^(1:ℝ)≤ ((2^16:ℕ):ℝ)^(((100:ℕ):ℝ)*((3:ℝ)/100)) :=
    rplex (by norm_num) (by norm_num)
   rw [rpow_one] at hge
   have : (3000:ℝ)≤ ((2^16:ℕ):ℝ):=by norm_num
   linarith
  have hK2 : (K:ℝ)^2≤ (M:ℝ)^((1:ℝ)/50):=by
   calc (K:ℝ)^2≤ ((M:ℝ)^((1:ℝ)/100))^2:=plpl hKpos.le hK_hi 2
     _ = (M:ℝ)^((1:ℝ)/50):=by rw [← rpow_natCast,← rpow_mul hMpos.le];norm_num
  calc ((10*K:ℕ):ℝ)*((D:ℝ)^2*(30*(M:ℝ)^((1:ℝ)/2)*(10*(K:ℝ))))
      = 3000*(K:ℝ)^2*(D:ℝ)^2*(M:ℝ)^((1:ℝ)/2):=by push_cast;ring
    _ ≤ (M:ℝ)^((3:ℝ)/100)*(M:ℝ)^((1:ℝ)/50)*(M:ℝ)^((1:ℝ)/20)*(M:ℝ)^((1:ℝ)/2) :=
        mlmr (mlm (mlm h3000 hK2 (sq_nonneg _) (by positivity)) hD2_le (sq_nonneg _) (by positivity))
          (rpnn hMpos.le _)
    _ = (M:ℝ)^((3:ℝ)/5):=by rw [← rpow_add hMpos,← rpow_add hMpos,← rpow_add hMpos];congr 1;norm_num
 have hnorm_triv : ∀ x : ℝ,‖∑ n∈Icc M (2*M),eC ((n:ℝ)*x)‖≤ 2*(M:ℝ):=fun x=>by
  calc _ ≤ ∑ _n∈Icc M (2*M),‖eC ((_:ℝ)*x)‖:=norm_sum_le _ _
    _ = ((Icc M (2*M)).card:ℝ):=by simp [neC]
    _ ≤ 2*(M:ℝ):=by rw [Nat.card_Icc];exact_mod_cast (by omega : 2*M+1 - M≤ 2*M)
 have hmain_sum : ∑ m∈Icc 1 (10*K),
    ((q/zzA m q:ℕ):ℝ)^(-(3:ℝ)/4) *
     ‖∑ n∈Icc M (2*M),eC ((n:ℝ)*((m:ℝ)*β))‖ ≤
   (256*divC18)*((K:ℝ)*(M:ℝ))*(q:ℝ)^(-(5:ℝ)/8)*((r+1:ℕ):ℝ)^(-(3:ℝ)/4):=by
  by_cases hr0 : r=0
  ·
   rw [hr0,zero_add,Nat.cast_one,Real.one_rpow,mul_one]
   have h1:=sdg_rp q (10*K) hq1
   calc ∑ m∈Icc 1 (10*K),((q/zzA m q:ℕ):ℝ)^(-(3:ℝ)/4) *
           ‖∑ n∈Icc M (2*M),eC ((n:ℝ)*((m:ℝ)*β))‖
       ≤ ∑ m∈Icc 1 (10*K),((q/zzA m q:ℕ):ℝ)^(-(3:ℝ)/4)*(2*(M:ℝ)) :=
         sls fun m _=>mlml (hnorm_triv _) (rpnn (ncnn _) _)
     _ = (2*(M:ℝ))*∑ m∈Icc 1 (10*K),((q/zzA m q:ℕ):ℝ)^(-(3:ℝ)/4):=by rw [← sum_mul,mul_comm]
     _ ≤ (2*(M:ℝ))*(divC18*((10*K:ℕ):ℝ)*(q:ℝ)^(-(5:ℝ)/8)) :=
         mlml h1 (by positivity)
     _ = (20*divC18)*((K:ℝ)*(M:ℝ))*(q:ℝ)^(-(5:ℝ)/8):=by push_cast;ring
     _ ≤ (256*divC18)*((K:ℝ)*(M:ℝ))*(q:ℝ)^(-(5:ℝ)/8):=by
         have hnn : 0≤ divC18*((K:ℝ)*(M:ℝ))*(q:ℝ)^(-(5:ℝ)/8) :=
           mnn (mnn divC18_pos.le (by positivity)) (rpnn hq_pos.le _)
         linarith only [hnn]
  ·
   have hr1 : 1≤ r:=Nat.pos_of_ne_zero hr0
   have hβ_lb : ((r+1:ℕ):ℝ)/(128*(K:ℝ)*(M:ℝ))≤ |β| := by
    have hfl : (r:ℝ)≤ ((64*K*M:ℕ):ℝ) * |β| := Nat.floor_le (by positivity)
    have hr_half : ((r+1:ℕ):ℝ)≤ 2*(r:ℝ):=by exact_mod_cast (by omega : r+1≤ 2*r)
    rw [div_le_iff₀ (by positivity)]
    push_cast at hfl;linarith
   have hβ_pos : 0< |β| := lt_of_lt_of_le (by positivity) hβ_lb
   have hpt_m : ∀ m∈Icc 1 (10*K),
     ‖∑ n∈Icc M (2*M),eC ((n:ℝ)*((m:ℝ)*β))‖ ≤
      32*(K:ℝ)^((3:ℝ)/4)*(M:ℝ)*((r+1:ℕ):ℝ)^(-(3:ℝ)/4)*(m:ℝ)^(-(3:ℝ)/4):=by
    intro m hm
    have hm_bd:=mem_Icc.mp hm
    have hm_pos : (0:ℝ)< m:=by exact_mod_cast hm_bd.1
    have hmβ_half : |(m:ℝ)*β| ≤ 1/2:=by
     rw [abs_mul,abs_of_pos hm_pos]
     have hm_le : (m:ℝ)≤ (M:ℝ)^((1:ℝ)/50):=(by exact_mod_cast hm_bd.2 : (m:ℝ)≤ 10*K).trans h10K_le_M
     have hq1R : (1:ℝ)≤ q:=by exact_mod_cast hq1
     have hβ1 : |β| ≤ 1/(M:ℝ)^((1:ℝ)/2):=hβ_le.trans
      (odle (rppos hMpos _) (by nlinarith only [hq1R,rppos hMpos ((1:ℝ)/2)]))
     have h2M : (2:ℝ)*(M:ℝ)^((1:ℝ)/50)≤ (M:ℝ)^((1:ℝ)/2):=by
      have h1 : (2:ℝ)≤ (M:ℝ)^((12:ℝ)/25):=by
       have h216 : ((2^16:ℕ):ℝ)^(100:ℕ)≤ (M:ℝ):=by exact_mod_cast (le_max_right _ _).trans hM
       have hpow:=rple (by positivity) h216 (by norm_num : (0:ℝ)≤ 12/25)
       rw [← rpow_natCast,← rpow_mul (by positivity)] at hpow
       have hge : ((2^16:ℕ):ℝ)^(1:ℝ)≤ ((2^16:ℕ):ℝ)^(((100:ℕ):ℝ)*((12:ℝ)/25)) :=
        rplex (by norm_num) (by norm_num)
       rw [rpow_one] at hge
       have : (2:ℝ)≤ ((2^16:ℕ):ℝ):=by norm_num
       linarith
      calc (2:ℝ)*(M:ℝ)^((1:ℝ)/50)≤ (M:ℝ)^((12:ℝ)/25)*(M:ℝ)^((1:ℝ)/50) :=
            mlmr h1 (rpnn hMpos.le _)
        _ = (M:ℝ)^((1:ℝ)/2):=by rw [← rpow_add hMpos];congr 1;norm_num
     calc (m:ℝ) * |β| ≤ (M:ℝ)^((1:ℝ)/50)*(1/(M:ℝ)^((1:ℝ)/2)) :=
           mlm hm_le hβ1 (ann _) (by positivity)
       _ ≤ 1/2:=by rw [mul_one_div,div_le_iff₀ (rppos hMpos _)];linarith
    have hdist_eq : dI ((m:ℝ)*β)=(m:ℝ) * |β| := by rw [dI_eqh hmβ_half,abs_mul,abs_of_pos hm_pos]
    have hY : ‖∑ n∈Icc M (2*M),eC ((n:ℝ)*((m:ℝ)*β))‖ ≤
      64*(K:ℝ)*(M:ℝ)/((m:ℝ)*((r+1:ℕ):ℝ)):=by
     have h1:=norm_sum_Icc_eChar_le M (2*M) ((m:ℝ)*β) (by rw [hdist_eq];exact mul_pos hm_pos hβ_pos)
     rw [hdist_eq] at h1
     refine h1.trans ?_
     rw [div_le_div_iff₀ (by positivity) (by positivity)]
     have h2:=mlml hβ_lb (show (0:ℝ)≤ 128*(K:ℝ)*(M:ℝ)*(m:ℝ) by positivity)
     have hlhs : 128*(K:ℝ)*(M:ℝ)*(m:ℝ)*(((r+1:ℕ):ℝ)/(128*(K:ℝ)*(M:ℝ))) =
       (m:ℝ)*((r+1:ℕ):ℝ):=by field_simp
     linarith
    set X:=‖∑ n∈Icc M (2*M),eC ((n:ℝ)*((m:ℝ)*β))‖
    have hX_le1 : X≤ 2*(M:ℝ):=hnorm_triv _
    have hX_eq : X=X^((1:ℝ)/4)*X^((3:ℝ)/4):=by
     by_cases hX0 : X=0
     · simp [hX0]
     ·
      have hXpos : 0< X:=lt_of_le_of_ne (nrmnn _) (Ne.symm hX0)
      rw [← rpow_add hXpos];norm_num
    have h2_64 : (2:ℝ)^((1:ℝ)/4)*(64:ℝ)^((3:ℝ)/4)≤ 32:=by
     rw [show (64:ℝ)=(2:ℝ)^(6:ℕ) by norm_num,← rpow_natCast,← rpow_mul (by norm_num),
       ← rpow_add (by norm_num)]
     calc (2:ℝ)^((1:ℝ)/4+((6:ℕ):ℝ)*((3:ℝ)/4))
         ≤ (2:ℝ)^(5:ℝ):=rplex (by norm_num) (by norm_num)
       _ = 32:=by norm_num
    calc X=X^((1:ℝ)/4)*X^((3:ℝ)/4):=hX_eq
      _ ≤ (2*(M:ℝ))^((1:ℝ)/4)*(64*(K:ℝ)*(M:ℝ)/((m:ℝ)*((r+1:ℕ):ℝ)))^((3:ℝ)/4) :=
          mlm (rple (nrmnn _) hX_le1 (by norm_num))
            (rple (nrmnn _) hY (by norm_num)) (rpnn (nrmnn _) _) (by positivity)
      _ = ((2:ℝ)^((1:ℝ)/4)*(64:ℝ)^((3:ℝ)/4)) *
            (K:ℝ)^((3:ℝ)/4)*(M:ℝ)*((r+1:ℕ):ℝ)^(-(3:ℝ)/4)*(m:ℝ)^(-(3:ℝ)/4):=by
          rw [mul_rpow (by norm_num) hMpos.le,div_rpow (by positivity) (by positivity),
              mul_rpow (by positivity) hMpos.le,mul_rpow (by norm_num) hKpos.le,
              mul_rpow hm_pos.le (by positivity),
              neg_div,rpow_neg (by positivity),rpow_neg hm_pos.le]
          have hM1 : (M:ℝ)^((1:ℝ)/4)*(M:ℝ)^((3:ℝ)/4)=(M:ℝ):=by rw [← rpow_add hMpos];norm_num
          have hdiv_eq : ((64:ℝ)^((3:ℝ)/4)*(K:ℝ)^((3:ℝ)/4)*(M:ℝ)^((3:ℝ)/4)) /
                ((m:ℝ)^((3:ℝ)/4)*((r+1:ℕ):ℝ)^((3:ℝ)/4)) =
              (64:ℝ)^((3:ℝ)/4)*(K:ℝ)^((3:ℝ)/4)*(M:ℝ)^((3:ℝ)/4) *
                (((r+1:ℕ):ℝ)^((3:ℝ)/4))⁻¹*((m:ℝ)^((3:ℝ)/4))⁻¹:=by
            rw [div_eq_mul_inv,mul_inv];ring
          rw [hdiv_eq]
          calc (2:ℝ)^((1:ℝ)/4)*(M:ℝ)^((1:ℝ)/4) *
                ((64:ℝ)^((3:ℝ)/4)*(K:ℝ)^((3:ℝ)/4)*(M:ℝ)^((3:ℝ)/4) *
                  (((r+1:ℕ):ℝ)^((3:ℝ)/4))⁻¹*((m:ℝ)^((3:ℝ)/4))⁻¹)
              = ((2:ℝ)^((1:ℝ)/4)*(64:ℝ)^((3:ℝ)/4))*(K:ℝ)^((3:ℝ)/4) *
                  ((M:ℝ)^((1:ℝ)/4)*(M:ℝ)^((3:ℝ)/4)) *
                  (((r+1:ℕ):ℝ)^((3:ℝ)/4))⁻¹*((m:ℝ)^((3:ℝ)/4))⁻¹:=by ring
            _ = _:=by rw [hM1]
      _ ≤ 32*(K:ℝ)^((3:ℝ)/4)*(M:ℝ)*((r+1:ℕ):ℝ)^(-(3:ℝ)/4)*(m:ℝ)^(-(3:ℝ)/4):=by
          have hrest_nn : 0≤ (K:ℝ)^((3:ℝ)/4)*(M:ℝ)*((r+1:ℕ):ℝ)^(-(3:ℝ)/4)*(m:ℝ)^(-(3:ℝ)/4):=by positivity
          have h1:=mlmr h2_64 hrest_nn
          linarith only [h1]
   have hsum_m : ∑ m∈Icc 1 (10*K),
      ((q/zzA m q:ℕ):ℝ)^(-(3:ℝ)/4)*(m:ℝ)^(-(3:ℝ)/4) ≤
     8*divC18*(K:ℝ)^((1:ℝ)/4)*(q:ℝ)^(-(5:ℝ)/8):=by
    have hrew : ∑ m∈Icc 1 (10*K),
       ((q/zzA m q:ℕ):ℝ)^(-(3:ℝ)/4)*(m:ℝ)^(-(3:ℝ)/4) =
      (q:ℝ)^(-(3:ℝ)/4)*∑ m∈Icc 1 (10*K),
       (zzA m q:ℝ)^((3:ℝ)/4)*(m:ℝ)^(-(3:ℝ)/4):=by
     rw [mul_sum]
     refine scong rfl fun m hm=>?_
     have hd_pos : 0< zzA m q:=Nat.gcd_pos_of_pos_left q (mem_Icc.mp hm).1
     have hdiv_eq : ((q/zzA m q:ℕ):ℝ)=(q:ℝ)/(zzA m q:ℝ):=by
      rw [eq_div_iff (by exact_mod_cast hd_pos.ne')]
      exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right m q)
     rw [hdiv_eq,div_rpow hq_pos.le (by exact_mod_cast hd_pos.le),div_eq_mul_inv,
       ← rpow_neg (by exact_mod_cast hd_pos.le),show -(-(3:ℝ)/4)=(3:ℝ)/4 by norm_num]
     ring
    rw [hrew]
    have hfiber : ∑ m∈Icc 1 (10*K),(zzA m q:ℝ)^((3:ℝ)/4)*(m:ℝ)^(-(3:ℝ)/4) ≤
      ∑ d∈q.divisors,∑ u∈Icc 1 (10*K/d),(u:ℝ)^(-(3:ℝ)/4):=by
     have h1 : ∑ m∈Icc 1 (10*K),(zzA m q:ℝ)^((3:ℝ)/4)*(m:ℝ)^(-(3:ℝ)/4) ≤
       ∑ m∈Icc 1 (10*K),∑ d∈q.divisors,
        if d ∣ m then (d:ℝ)^((3:ℝ)/4)*(m:ℝ)^(-(3:ℝ)/4) else 0:=by
      refine sls fun m _=>?_
      have hd_mem : zzA m q∈q.divisors:=Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right m q,by omega⟩
      have hsing:=single_le_sum
       (f:=fun d=>if d ∣ m then (d:ℝ)^((3:ℝ)/4)*(m:ℝ)^(-(3:ℝ)/4) else 0)
       (fun d _=>by split_ifs <;> positivity) hd_mem
      rwa [if_pos (Nat.gcd_dvd_left m q)] at hsing
     refine h1.trans ?_
     rw [sum_comm]
     refine sls fun d hd=>?_
     have hd_pos : 0< d:=Nat.pos_of_mem_divisors hd
     have hd_posR : (0:ℝ)< d:=by exact_mod_cast hd_pos
     rw [← sum_filter]
     have hsub : (Icc 1 (10*K)).filter (fun m=>d ∣ m) ⊆
       (Icc 1 (10*K/d)).image (fun u=>d*u):=by
      intro m hm
      have hm1:=mem_filter.mp hm
      have hm_bd:=mem_Icc.mp hm1.1
      obtain ⟨u,hu⟩:=hm1.2
      refine mem_image.mpr ⟨u,mem_Icc.mpr ⟨?_,?_⟩,hu.symm⟩
      ·
       by_contra h0;push Not at h0
       have hu0 : u=0:=by omega
       subst hu0;rw [mul_zero] at hu;omega
      · exact (Nat.le_div_iff_mul_le hd_pos).mpr (by rw [mul_comm];omega)
     calc ∑ m∈(Icc 1 (10*K)).filter (fun m=>d ∣ m),
             (d:ℝ)^((3:ℝ)/4)*(m:ℝ)^(-(3:ℝ)/4)
         ≤ ∑ m∈(Icc 1 (10*K/d)).image (fun u=>d*u),
             (d:ℝ)^((3:ℝ)/4)*(m:ℝ)^(-(3:ℝ)/4) :=
           slss hsub fun _ _ _=>by positivity
       _ = ∑ u∈Icc 1 (10*K/d),(u:ℝ)^(-(3:ℝ)/4):=by
           rw [sum_image (fun a _ b _ h=>Nat.eq_of_mul_eq_mul_left hd_pos h)]
           refine scong rfl fun u hu=>?_
           have hu_pos : (0:ℝ)< u:=by exact_mod_cast (mem_Icc.mp hu).1
           rw [Nat.cast_mul,mul_rpow hd_posR.le hu_pos.le,← mul_assoc,
               ← rpow_add hd_posR,show ((3:ℝ)/4)+(-(3:ℝ)/4)=0 by norm_num,
               Real.rpow_zero,one_mul]
    have hsum_u : ∑ d∈q.divisors,∑ u∈Icc 1 (10*K/d),(u:ℝ)^(-(3:ℝ)/4) ≤
      8*(K:ℝ)^((1:ℝ)/4)*(q.divisors.card:ℝ):=by
     calc _ ≤ ∑ d∈q.divisors,4*((10*K/d:ℕ):ℝ)^((1:ℝ)/4) :=
           sls fun d _=>sI34 (10*K/d)
       _ ≤ ∑ _d∈q.divisors,8*(K:ℝ)^((1:ℝ)/4):=sls fun d _=>by
           have hdiv_le : ((10*K/d:ℕ):ℝ)≤ 16*(K:ℝ):=by
             have : 10*K/d≤ 16*K:=(Nat.div_le_self (10*K) d).trans (by omega)
             exact_mod_cast this
           calc 4*((10*K/d:ℕ):ℝ)^((1:ℝ)/4)
               ≤ 4*(16*(K:ℝ))^((1:ℝ)/4) :=
                 mlml (rple (ncnn _) hdiv_le (by norm_num)) (by norm_num)
             _ = 4*((16:ℝ)^((1:ℝ)/4)*(K:ℝ)^((1:ℝ)/4)):=by rw [mul_rpow (by norm_num) hKpos.le]
             _ = 8*(K:ℝ)^((1:ℝ)/4):=by
                 have h16 : (16:ℝ)^((1:ℝ)/4)=2:=by rw [show (16:ℝ)=(2:ℝ)^(4:ℕ) by norm_num,← rpow_natCast,← rpow_mul (by norm_num)];norm_num
                 rw [h16];ring
       _ = 8*(K:ℝ)^((1:ℝ)/4)*(q.divisors.card:ℝ):=by rw [sum_const,nsmul_eq_mul,mul_comm]
    calc (q:ℝ)^(-(3:ℝ)/4)*∑ m∈Icc 1 (10*K),(zzA m q:ℝ)^((3:ℝ)/4)*(m:ℝ)^(-(3:ℝ)/4)
        ≤ (q:ℝ)^(-(3:ℝ)/4)*(8*(K:ℝ)^((1:ℝ)/4)*(divC18*(q:ℝ)^((1:ℝ)/8))) :=
          mlml ((hfiber.trans hsum_u).trans
            (mlml (card_divisors_le_rpow q hq1) (by positivity))) (rpnn hq_pos.le _)
      _ = 8*divC18*(K:ℝ)^((1:ℝ)/4)*((q:ℝ)^(-(3:ℝ)/4)*(q:ℝ)^((1:ℝ)/8)):=by ring
      _ = 8*divC18*(K:ℝ)^((1:ℝ)/4)*(q:ℝ)^(-(5:ℝ)/8):=by rw [← rpow_add hq_pos];congr 2;norm_num
   calc ∑ m∈Icc 1 (10*K),((q/zzA m q:ℕ):ℝ)^(-(3:ℝ)/4) *
           ‖∑ n∈Icc M (2*M),eC ((n:ℝ)*((m:ℝ)*β))‖
       ≤ ∑ m∈Icc 1 (10*K),((q/zzA m q:ℕ):ℝ)^(-(3:ℝ)/4) *
           (32*(K:ℝ)^((3:ℝ)/4)*(M:ℝ)*((r+1:ℕ):ℝ)^(-(3:ℝ)/4)*(m:ℝ)^(-(3:ℝ)/4)) :=
         sls fun m hm=>mlml (hpt_m m hm) (rpnn (ncnn _) _)
     _ = (32*(K:ℝ)^((3:ℝ)/4)*(M:ℝ)*((r+1:ℕ):ℝ)^(-(3:ℝ)/4)) *
           ∑ m∈Icc 1 (10*K),((q/zzA m q:ℕ):ℝ)^(-(3:ℝ)/4)*(m:ℝ)^(-(3:ℝ)/4):=by
         rw [mul_sum];refine scong rfl fun _ _=>by ring
     _ ≤ (32*(K:ℝ)^((3:ℝ)/4)*(M:ℝ)*((r+1:ℕ):ℝ)^(-(3:ℝ)/4)) *
           (8*divC18*(K:ℝ)^((1:ℝ)/4)*(q:ℝ)^(-(5:ℝ)/8)) :=
         mlml hsum_m (by positivity)
     _ = (256*divC18)*((K:ℝ)^((3:ℝ)/4)*(K:ℝ)^((1:ℝ)/4))*(M:ℝ) *
           (q:ℝ)^(-(5:ℝ)/8)*((r+1:ℕ):ℝ)^(-(3:ℝ)/4):=by ring
     _ = (256*divC18)*((K:ℝ)*(M:ℝ))*(q:ℝ)^(-(5:ℝ)/8)*((r+1:ℕ):ℝ)^(-(3:ℝ)/4):=by rw [← rpow_add hKpos,show ((3:ℝ)/4+(1:ℝ)/4)=1 by norm_num,rpow_one];ring
 have htri : ‖∑ m∈Icc 1 (10*K),nHI D M ((m:ℝ)*θ)‖/sG D ≤
   ∑ m∈Icc 1 (10*K),‖nHI D M ((m:ℝ)*θ)‖/sG D:=by
  rw [← sum_div]
  exact dldr (norm_sum_le _ _) hGpos.le
 refine htri.trans ((sls hterm).trans ?_)
 rw [sum_add_distrib]
 refine ala ?_ herr_sum
 have hc34_nn : 0≤ c34/sG D:=dnn (le_trans zero_le_one c34_ge_one) hGpos.le
 calc ∑ m∈Icc 1 (10*K),(c34/sG D)*((q/zzA m q:ℕ):ℝ)^(-(3:ℝ)/4) *
         ‖∑ n∈Icc M (2*M),eC ((n:ℝ)*((m:ℝ)*β))‖
     = (c34/sG D)*∑ m∈Icc 1 (10*K),((q/zzA m q:ℕ):ℝ)^(-(3:ℝ)/4) *
         ‖∑ n∈Icc M (2*M),eC ((n:ℝ)*((m:ℝ)*β))‖:=by
       rw [mul_sum];refine scong rfl fun _ _=>by ring
   _ ≤ (c34/sG D)*((256*divC18)*((K:ℝ)*(M:ℝ))*(q:ℝ)^(-(5:ℝ)/8) *
         ((r+1:ℕ):ℝ)^(-(3:ℝ)/4)):=mlml hmain_sum hc34_nn
   _ = (256*c34*divC18)*((K:ℝ)*(M:ℝ)/sG D)*(q:ℝ)^(-(5:ℝ)/8) *
         ((r+1:ℕ):ℝ)^(-(3:ℝ)/4):=by ring
noncomputable def n4C:ℝ:=
 8*(1000*(320:ℝ)^4+12*(256*c34*divC18*80)^4+64)
lemma n4C_pos : 0< n4C:=by
 unfold n4C
 have hc:=le_trans zero_le_one c34_ge_one
 have hd:=divC18_pos.le
 have h1 : 0≤ 12*(256*c34*divC18*80)^4:=mnn (by norm_num) (pnn (by nlinarith) 4)
 linarith
lemma fm_Fnu (K M:ℕ) (hK : 64≤ K) (hM : pM0≤ M)
  (hK_hi : (K:ℝ)≤ (M:ℝ)^((1:ℝ)/100)) :
  let L:=64*K*M
  let D:=sieveD M
  (1/(L:ℝ))*∑ j∈range L,
    (‖∑ m∈Icc 1 (10*K),nHI D M ((m:ℝ)*((j:ℝ)/(L:ℝ)))‖/sG D)^4 ≤
   (12*(256*c34*divC18*80)^4+64)*((K:ℝ)*(M:ℝ))^3/(log M)^4:=by
 intro L D
 have hM_bg : bN0≤ M:=(le_max_left _ _).trans hM
 have hM80 : 2^80≤ M:=bN0_ge.trans hM_bg
 have hM_gt1 : 1< M:=lt_of_lt_of_le (by norm_num : 1< 2^80) hM80
 have hMpos : (0:ℝ)< M:=by exact_mod_cast (by omega : 0< M)
 have hMge1 : (1:ℝ)≤ M:=by exact_mod_cast (by omega : 1≤ M)
 have hKpos : (0:ℝ)< K:=by positivity
 have hL_pos : 0< L:=by dsimp only [L];exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by omega)
 have hL_posR : (0:ℝ)< L:=by exact_mod_cast hL_pos
 have hlogM_pos : 0< log M:=log_pos (by exact_mod_cast hM_gt1)
 obtain ⟨hD2,_,_,hG_ge,_⟩:=sD_bd M hM80
 have hGpos : 0< sG D:=sG_pos D (by omega)
 have hc34_nn : 0≤ c34:=le_trans zero_le_one c34_ge_one
 set Q₀:ℕ:= ⌊(M:ℝ)^((1:ℝ)/2)⌋₊
 have hQ₀_pos : 0< Q₀:=lt_of_lt_of_le Nat.zero_lt_one
  (Nat.le_floor (show ((1:ℕ):ℝ)≤ (M:ℝ)^((1:ℝ)/2) by simp;exact Real.one_le_rpow hMge1 (by norm_num)))
 have hdir : ∀ j : ℕ,∃ r : ℚ,|((j:ℝ)/(L:ℝ)) - (r:ℝ)| ≤ 1/(((Q₀:ℝ)+1)*(r.den:ℝ))∧r.den≤ Q₀ :=
  fun j=>Real.exists_rat_abs_sub_le_and_den_le ((j:ℝ)/(L:ℝ)) hQ₀_pos
 choose rj hrj_approx hrj_den using hdir
 let key : ℕ→ℕ × ℕ × ℕ:=fun j =>
  ((rj j).den,((rj j).num % ((rj j).den:ℤ)).toNat,⌊(L:ℝ) * |((j:ℝ)/(L:ℝ)) - ((rj j):ℝ)|⌋₊)
 set C0:ℝ:= 256*c34*divC18*80
 have hC0_nn : 0≤ C0:=mnn (mnn (mnn (by norm_num) hc34_nn) divC18_pos.le) (by norm_num)
 have hpt_j : ∀ j∈range L,
   (‖∑ m∈Icc 1 (10*K),nHI D M ((m:ℝ)*((j:ℝ)/(L:ℝ)))‖/sG D)^4 ≤
    8*(C0*((K:ℝ)*(M:ℝ)/log M))^4 *
     ((key j).1:ℝ)^(-(5:ℝ)/2)*(((key j).2.2+1:ℕ):ℝ)^(-3:ℝ) +
    8*(M:ℝ)^((12:ℝ)/5):=by
  intro j _
  set q:=(rj j).den;set a:=(rj j).num;set β:=(j:ℝ)/(L:ℝ) - (a:ℝ)/(q:ℝ)
  have hq1 : 1≤ q:=(rj j).pos
  have hq_pos : (0:ℝ)< q:=by exact_mod_cast hq1
  have hr_eq : ((rj j):ℝ)=(a:ℝ)/(q:ℝ):=Rat.cast_def (rj j)
  have hβ_le : |β| ≤ 1/((q:ℝ)*(M:ℝ)^((1:ℝ)/2)):=by
   have hlt : (M:ℝ)^((1:ℝ)/2)< (Q₀:ℝ)+1:=Nat.lt_floor_add_one _
   calc |β| = |(j:ℝ)/(L:ℝ) - ((rj j):ℝ)| := by rw [hr_eq]
     _ ≤ 1/(((Q₀:ℝ)+1)*(q:ℝ)):=hrj_approx j
     _ ≤ 1/((M:ℝ)^((1:ℝ)/2)*(q:ℝ)) :=
         odle (by positivity) (mlmr hlt.le hq_pos.le)
     _ = 1/((q:ℝ)*(M:ℝ)^((1:ℝ)/2)):=by ring
  have hpt:=Fnu_pt K M q a ((j:ℝ)/(L:ℝ)) β hK hM hK_hi hq1 (hrj_den j) (rj j).reduced rfl hβ_le
  dsimp only at hpt
  have hkey1 : (key j).1=q:=rfl
  have hkey3 : (key j).2.2=⌊(L:ℝ) * |β|⌋₊:=by simp only [key,β,hr_eq]
  have hG80 : (K:ℝ)*(M:ℝ)/sG D≤ 80*((K:ℝ)*(M:ℝ)/log M):=by
   rw [show 80*((K:ℝ)*(M:ℝ)/log M)=(K:ℝ)*(M:ℝ)/(1/80*log M) by ring]
   exact dldl (by positivity) (by positivity) hG_ge
  have hX_le : ‖∑ m∈Icc 1 (10*K),nHI D M ((m:ℝ)*((j:ℝ)/(L:ℝ)))‖/sG D ≤
    (C0*((K:ℝ)*(M:ℝ)/log M))*(q:ℝ)^(-(5:ℝ)/8)*(((key j).2.2+1:ℕ):ℝ)^(-(3:ℝ)/4) +
    (M:ℝ)^((3:ℝ)/5):=by
   refine hpt.trans (ala ?_ le_rfl)
   rw [hkey3]
   have h1:=mlml hG80 (mnn (mnn (by norm_num : (0:ℝ)≤ 256) hc34_nn) divC18_pos.le)
   have h2:=mlmr
    (mlmr h1 (rpnn hq_pos.le (-(5:ℝ)/8)))
    (rpnn (ncnn (⌊(L:ℝ) * |β|⌋₊+1)) (-(3:ℝ)/4))
   linarith only [h2,show (256*c34*divC18)*(80*((K:ℝ)*(M:ℝ)/log M))*(q:ℝ)^(-(5:ℝ)/8) *
     (((⌊(L:ℝ) * |β|⌋₊+1:ℕ):ℝ)^(-(3:ℝ)/4)) =
    (C0*((K:ℝ)*(M:ℝ)/log M))*(q:ℝ)^(-(5:ℝ)/8) *
     (((⌊(L:ℝ) * |β|⌋₊+1:ℕ):ℝ)^(-(3:ℝ)/4)) by dsimp only [C0];ring]
  set A:=(C0*((K:ℝ)*(M:ℝ)/log M))*(q:ℝ)^(-(5:ℝ)/8)*(((key j).2.2+1:ℕ):ℝ)^(-(3:ℝ)/4)
  set E:=(M:ℝ)^((3:ℝ)/5)
  have hpow4 : (A+E)^4≤ 8*(A^4+E^4):=by
   have hsq1 : (A+E)^2≤ 2*(A^2+E^2):=by nlinarith only [sq_nonneg (A - E)]
   have hsq2 : (A^2+E^2)^2≤ 2*(A^4+E^4):=by nlinarith only [sq_nonneg (A^2 - E^2)]
   have hp2:=plpl (sq_nonneg (A+E)) hsq1 2
   nlinarith only [hp2,hsq2]
  have hA4 : A^4=(C0*((K:ℝ)*(M:ℝ)/log M))^4 *
    (q:ℝ)^(-(5:ℝ)/2)*(((key j).2.2+1:ℕ):ℝ)^(-3:ℝ):=by
   simp only [A,mul_pow]
   have hq4 : ((q:ℝ)^(-(5:ℝ)/8))^(4:ℕ)=(q:ℝ)^(-(5:ℝ)/2):=by rw [← rpow_natCast,← rpow_mul hq_pos.le];congr 1;norm_num
   have hr4 : ((((key j).2.2+1:ℕ):ℝ)^(-(3:ℝ)/4))^(4:ℕ)=(((key j).2.2+1:ℕ):ℝ)^(-3:ℝ):=by rw [← rpow_natCast,← rpow_mul (ncnn _)];congr 1;norm_num
   rw [hq4,hr4]
  have hE4 : E^4=(M:ℝ)^((12:ℝ)/5):=by simp only [E];rw [← rpow_natCast,← rpow_mul hMpos.le];congr 1;norm_num
  have hle4:=(plpl (dnn (nrmnn _) hGpos.le) hX_le 4).trans hpow4
  rw [hA4,hE4] at hle4;rw [hkey1];linarith only [hle4]
 let T_keys : Finset (ℕ × ℕ × ℕ) :=
  (Icc 1 Q₀).biUnion fun q=>(range q).biUnion fun a' =>
   (range L).image fun rk=>(q,a',rk)
 have hmaps : ∀ j∈range L,key j∈T_keys:=by
  intro j _
  simp only [T_keys,mem_biUnion,mem_Icc,mem_range,mem_image,key]
  refine ⟨(rj j).den,⟨(rj j).pos,hrj_den j⟩,((rj j).num % ((rj j).den:ℤ)).toNat,?_,
   ⌊(L:ℝ) * |((j:ℝ)/(L:ℝ)) - ((rj j):ℝ)|⌋₊,?_,rfl⟩
  ·
   have h1:=Int.emod_nonneg (rj j).num (show ((rj j).den:ℤ)≠0 by exact_mod_cast (rj j).pos.ne')
   have h2:=Int.emod_lt_of_pos (rj j).num (show (0:ℤ)< ((rj j).den:ℤ) by exact_mod_cast (rj j).pos)
   omega
  ·
   have hlt : |((j:ℝ)/(L:ℝ)) - ((rj j):ℝ)| < 1:=by
    have h1:=hrj_approx j
    have hQ1 : (2:ℝ)≤ (Q₀:ℝ)+1:=by exact_mod_cast (by omega : 2≤ Q₀+1)
    have hq1R : (1:ℝ)≤ ((rj j).den:ℝ):=by exact_mod_cast (rj j).pos
    have hden : (2:ℝ)≤ ((Q₀:ℝ)+1)*((rj j).den:ℝ):=by nlinarith only [hQ1,hq1R]
    have hle : 1/(((Q₀:ℝ)+1)*((rj j).den:ℝ))≤ 1/2:=odle (by norm_num) hden
    linarith only [h1,hle]
   exact (Nat.floor_lt (mnn hL_posR.le (ann _))).mpr
    (by simpa only [mul_one] using mul_lt_mul_of_pos_left hlt hL_posR)
 have hfiber12 : ∀ t∈T_keys,((range L).filter (fun j=>key j=t)).card≤ 12:=by
  intro ⟨q,a',rk⟩ _
  let x0:ℝ:= (L:ℝ)*(a':ℝ)/(q:ℝ)
  let pts : Finset ℝ:={x0+(rk:ℝ),x0 - (rk:ℝ) - 1,x0+(L:ℝ)+(rk:ℝ),
   x0+(L:ℝ) - (rk:ℝ) - 1,x0 - (L:ℝ)+(rk:ℝ),x0 - (L:ℝ) - (rk:ℝ) - 1}
  let cand : Finset ℕ:=pts.biUnion fun y=>{⌊y⌋.toNat,⌊y⌋.toNat+1}
  have hcard_cand : cand.card≤ 12:=by
   calc cand.card≤ ∑ _y∈pts,2:=card_biUnion_le.trans (sls fun _ _=>card_le_two)
     _ = pts.card*2:=by rw [sum_const,smul_eq_mul]
     _ ≤ 6*2:=Nat.mul_le_mul_right 2 (by
         exact card_insert_le _ _ |>.trans (Nat.add_le_add_right
           (card_insert_le _ _ |>.trans (Nat.add_le_add_right
             (card_insert_le _ _ |>.trans (Nat.add_le_add_right
               (card_insert_le _ _ |>.trans (Nat.add_le_add_right
                 (card_insert_le _ _ |>.trans (Nat.add_le_add_right (by simp) 1)) 1)) 1)) 1)) 1))
     _ = 12:=by norm_num
  refine (card_le_card ?_).trans hcard_cand
  intro j hj
  have hj1:=mem_filter.mp hj
  have hjL:=mem_range.mp hj1.1
  have hkeq:=hj1.2
  have hq_eq : (rj j).den=q:=congrArg Prod.fst hkeq
  have ha'_eq : ((rj j).num % ((rj j).den:ℤ)).toNat=a':=congrArg (fun p=>p.2.1) hkeq
  have hrk_eq : ⌊(L:ℝ) * |((j:ℝ)/(L:ℝ)) - ((rj j):ℝ)|⌋₊=rk:=congrArg (fun p=>p.2.2) hkeq
  have hq_pos : 0< q:=by rw [← hq_eq];exact (rj j).pos
  have hq_posR : (0:ℝ)< q:=by exact_mod_cast hq_pos
  set a:=(rj j).num
  set β:=(j:ℝ)/(L:ℝ) - ((rj j):ℝ)
  have hβ_lt : |β| < 1/2:=by
   have h1:=hrj_approx j
   have hQ2 : (3:ℝ)≤ (Q₀:ℝ)+1:=by
    have h4M : 4≤ M:=le_trans (by norm_num : 4≤ 2^80) hM80
    have h2 : (2:ℝ)≤ (M:ℝ)^((1:ℝ)/2):=by
     have:=rple (by norm_num) (show (4:ℝ)≤ M by exact_mod_cast h4M) (by norm_num : (0:ℝ)≤ 1/2)
     rwa [← sqrt_eq_rpow,show sqrt 4=2 by norm_num] at this
    have hQge2 : 2≤ Q₀:=Nat.le_floor (show ((2:ℕ):ℝ)≤ (M:ℝ)^((1:ℝ)/2) by simpa using h2)
    exact_mod_cast (by omega : 3≤ Q₀+1)
   have hq1R : (1:ℝ)≤ ((rj j).den:ℝ):=by exact_mod_cast (rj j).pos
   have hden : (3:ℝ)≤ ((Q₀:ℝ)+1)*((rj j).den:ℝ):=by nlinarith only [hQ2,hq1R]
   have hle : 1/(((Q₀:ℝ)+1)*((rj j).den:ℝ))≤ 1/3:=odle (by norm_num) hden
   linarith only [h1,hle]
  set t:ℤ:= a/(q:ℤ)
  have ha_eq : a=(q:ℤ)*t+(a':ℤ):=by
   have hnn:=Int.emod_nonneg a (show (q:ℤ)≠0 by exact_mod_cast hq_pos.ne')
   have h1:=Int.mul_ediv_add_emod a (q:ℤ)
   have h2 : (a':ℤ)=a % (q:ℤ):=by rw [← ha'_eq,hq_eq];exact Int.toNat_of_nonneg hnn
   linarith only [h1,h2]
  have hj_eq : (j:ℝ)=x0+(t:ℝ)*(L:ℝ)+(L:ℝ)*β:=by
   have hr_def : ((rj j):ℝ)=(a:ℝ)/(q:ℝ):=by rw [Rat.cast_def,hq_eq]
   have haR : (a:ℝ)=(q:ℝ)*(t:ℝ)+(a':ℝ):=by exact_mod_cast ha_eq
   simp only [β,hr_def,x0];rw [haR];field_simp;ring
  have ha'_lt : (a':ℝ)< (q:ℝ):=by
   have h1:=Int.emod_lt_of_pos a (show (0:ℤ)< (q:ℤ) by exact_mod_cast hq_pos)
   have hnn:=Int.emod_nonneg a (show (q:ℤ)≠0 by exact_mod_cast hq_pos.ne')
   have : a'< q:=by rw [← ha'_eq,hq_eq];omega
   exact_mod_cast this
  have hx0_bd : 0≤ x0∧x0< (L:ℝ):=by
   refine ⟨dnn (mnn hL_posR.le (ncnn _)) hq_posR.le,?_⟩
   simp only [x0];rw [div_lt_iff₀ hq_posR];nlinarith only [hL_posR,ha'_lt]
  have hjR_lt : (j:ℝ)< (L:ℝ):=by exact_mod_cast hjL
  have ht_cases : t=0∨t=1∨t=-1:=by
   have hlt2 : |(t:ℝ)| < 2:=by
    rw [abs_lt]
    have hβ1:=(abs_lt.mp hβ_lt).1;have hβ2:=(abs_lt.mp hβ_lt).2
    have hj0 : (0:ℝ)≤ j:=ncnn j
    constructor <;> nlinarith only [hj_eq,hx0_bd.1,hx0_bd.2,hjR_lt,hj0,hβ1,hβ2,hL_posR]
   have htZ : |t| < 2:=by exact_mod_cast hlt2
   rcases abs_lt.mp htZ with ⟨h1,h2⟩
   omega
  have hrk_lo : (rk:ℝ)≤ (L:ℝ) * |β| := by rw [← hrk_eq];exact Nat.floor_le (mnn hL_posR.le (ann _))
  have hrk_hi : (L:ℝ) * |β| < (rk:ℝ)+1:=by rw [← hrk_eq];exact Nat.lt_floor_add_one _
  have hmem_of : ∀ y∈pts,y≤ (j:ℝ)→(j:ℝ)≤ y+1→j∈cand:=fun y hy hlo hhi=>by
   refine mem_biUnion.mpr ⟨y,hy,?_⟩
   simp only [mem_insert,mem_singleton]
   have hfl_le : (⌊y⌋:ℝ)≤ y:=Int.floor_le y
   have hlt_fl : y< (⌊y⌋:ℝ)+1:=Int.lt_floor_add_one y
   have hfl_le_j : ⌊y⌋≤ (j:ℤ):=by exact_mod_cast (hfl_le.trans hlo)
   have hj_lt_fl2 : (j:ℤ)< ⌊y⌋+2:=by exact_mod_cast (show (j:ℝ)< (⌊y⌋:ℝ)+2 by linarith only [hlt_fl,hhi])
   omega
  by_cases hβ_nn : 0≤ β
  ·
   rw [abs_of_nonneg hβ_nn] at hrk_lo hrk_hi
   rcases ht_cases with ht | ht | ht
   · rw [ht] at hj_eq;exact hmem_of (x0+rk) (by simp [pts]) (by push_cast at hj_eq;linarith only [hj_eq,hrk_lo]) (by push_cast at hj_eq;linarith only [hj_eq,hrk_hi])
   · rw [ht] at hj_eq;exact hmem_of (x0+L+rk) (by simp [pts]) (by push_cast at hj_eq;linarith only [hj_eq,hrk_lo]) (by push_cast at hj_eq;linarith only [hj_eq,hrk_hi])
   · rw [ht] at hj_eq;exact hmem_of (x0 - L+rk) (by simp [pts]) (by push_cast at hj_eq;linarith only [hj_eq,hrk_lo]) (by push_cast at hj_eq;linarith only [hj_eq,hrk_hi])
  ·
   push Not at hβ_nn
   rw [abs_of_neg hβ_nn] at hrk_lo hrk_hi
   rcases ht_cases with ht | ht | ht
   · rw [ht] at hj_eq;exact hmem_of (x0 - rk - 1) (by simp [pts]) (by push_cast at hj_eq;linarith only [hj_eq,hrk_hi]) (by push_cast at hj_eq;linarith only [hj_eq,hrk_lo])
   · rw [ht] at hj_eq;exact hmem_of (x0+L - rk - 1) (by simp [pts]) (by push_cast at hj_eq;linarith only [hj_eq,hrk_hi]) (by push_cast at hj_eq;linarith only [hj_eq,hrk_lo])
   · rw [ht] at hj_eq;exact hmem_of (x0 - L - rk - 1) (by simp [pts]) (by push_cast at hj_eq;linarith only [hj_eq,hrk_hi]) (by push_cast at hj_eq;linarith only [hj_eq,hrk_lo])
 have hsum_j:=sls hpt_j
 rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at hsum_j
 have hmain_keys : ∑ j∈range L,
    8*(C0*((K:ℝ)*(M:ℝ)/log M))^4 *
     ((key j).1:ℝ)^(-(5:ℝ)/2)*(((key j).2.2+1:ℕ):ℝ)^(-3:ℝ) ≤
   768*(C0*((K:ℝ)*(M:ℝ)/log M))^4:=by
  rw [← sum_fiberwise_of_maps_to hmaps]
  have hterm_t : ∀ t∈T_keys,
    ∑ j∈(range L).filter (fun j=>key j=t),
     8*(C0*((K:ℝ)*(M:ℝ)/log M))^4 *
      ((key j).1:ℝ)^(-(5:ℝ)/2)*(((key j).2.2+1:ℕ):ℝ)^(-3:ℝ) ≤
    96*(C0*((K:ℝ)*(M:ℝ)/log M))^4 *
     (t.1:ℝ)^(-(5:ℝ)/2)*((t.2.2+1:ℕ):ℝ)^(-3:ℝ):=by
   intro t ht
   have hcongr : ∑ j∈(range L).filter (fun j=>key j=t),
      8*(C0*((K:ℝ)*(M:ℝ)/log M))^4 *
       ((key j).1:ℝ)^(-(5:ℝ)/2)*(((key j).2.2+1:ℕ):ℝ)^(-3:ℝ) =
     ((((range L).filter (fun j=>key j=t)).card:ℝ)) *
      (8*(C0*((K:ℝ)*(M:ℝ)/log M))^4 *
       (t.1:ℝ)^(-(5:ℝ)/2)*((t.2.2+1:ℕ):ℝ)^(-3:ℝ)):=by
    rw [scong rfl fun j hj=>by rw [(mem_filter.mp hj).2],sum_const,nsmul_eq_mul]
   rw [hcongr]
   have hnn : 0≤ 8*(C0*((K:ℝ)*(M:ℝ)/log M))^4 *
     (t.1:ℝ)^(-(5:ℝ)/2)*((t.2.2+1:ℕ):ℝ)^(-3:ℝ) :=
    mnn (mnn (mnn (by norm_num) (pnn (mnn hC0_nn (by positivity)) 4))
     (rpnn (ncnn _) _)) (rpnn (ncnn _) _)
   calc _ ≤ 12*(8*(C0*((K:ℝ)*(M:ℝ)/log M))^4 *
           (t.1:ℝ)^(-(5:ℝ)/2)*((t.2.2+1:ℕ):ℝ)^(-3:ℝ)) :=
         mlmr (by exact_mod_cast hfiber12 t ht) hnn
     _ = _:=by ring
  refine (sls hterm_t).trans ?_
  have hbiU : ∀ {α β : Type} [DecidableEq β] (S : Finset α) (f : α→Finset β) (g : β→ℝ),
    (∀ b,0≤ g b)→∑ b∈S.biUnion f,g b≤ ∑ a∈S,∑ b∈f a,g b:=by
   intro α β _ S f g hg
   induction S using Finset.induction_on with
   | empty=>simp
   | @insert a s ha ih =>
    rw [Finset.biUnion_insert,sum_insert ha]
    have hu:=sum_union_inter (s₁:=f a) (s₂:=s.biUnion f) (f:=g)
    have hi : 0≤ ∑ b∈f a ∩ s.biUnion f,g b:=snn fun b _=>hg b
    linarith
  have hsum_T : ∑ t∈T_keys,(t.1:ℝ)^(-(5:ℝ)/2)*((t.2.2+1:ℕ):ℝ)^(-3:ℝ)≤ 8:=by
   have h1:=hbiU (Icc 1 Q₀)
    (fun q : ℕ=>(range q).biUnion fun a' : ℕ=>(range L).image fun rk : ℕ=>(q,a',rk))
    (fun t : ℕ × ℕ × ℕ=>(t.1:ℝ)^(-(5:ℝ)/2)*((t.2.2+1:ℕ):ℝ)^(-3:ℝ)) (fun _=>by positivity)
   refine h1.trans ?_
   have h2 : ∑ q∈Icc 1 Q₀,∑ t∈(range q).biUnion (fun a' : ℕ=>(range L).image fun rk : ℕ=>(q,a',rk)),
      (t.1:ℝ)^(-(5:ℝ)/2)*((t.2.2+1:ℕ):ℝ)^(-3:ℝ) ≤
     (∑ q∈Icc 1 Q₀,(q:ℝ)^(-(3:ℝ)/2)) *
     (∑ rk∈range L,((rk+1:ℕ):ℝ)^(-3:ℝ)):=by
    rw [sum_mul]
    refine sls fun q hq=>?_
    have hq_pos : (0:ℝ)< q:=by exact_mod_cast (mem_Icc.mp hq).1
    have hinner:=hbiU (range q) (fun a' : ℕ=>(range L).image fun rk : ℕ=>(q,a',rk))
     (fun t : ℕ × ℕ × ℕ=>(t.1:ℝ)^(-(5:ℝ)/2)*((t.2.2+1:ℕ):ℝ)^(-3:ℝ)) (fun _=>by positivity)
    refine hinner.trans ?_
    have him : ∀ a'∈range q,
      ∑ t∈(range L).image (fun rk=>(q,a',rk)),
       (t.1:ℝ)^(-(5:ℝ)/2)*((t.2.2+1:ℕ):ℝ)^(-3:ℝ) =
      (q:ℝ)^(-(5:ℝ)/2)*∑ rk∈range L,((rk+1:ℕ):ℝ)^(-3:ℝ):=fun a' _=>by
     rw [sum_image (fun x _ y _ h=>by injection h with _ h2;injection h2),mul_sum]
    rw [scong rfl him,sum_const,card_range,nsmul_eq_mul,← mul_assoc]
    have hqpow : (q:ℝ)*(q:ℝ)^(-(5:ℝ)/2)=(q:ℝ)^(-(3:ℝ)/2):=by nth_rw 1 [← rpow_one (q:ℝ)];rw [← rpow_add hq_pos];congr 1;norm_num
    rw [hqpow]
   have hrk_sum : ∑ rk∈range L,((rk+1:ℕ):ℝ)^(-3:ℝ)≤ 2:=by
    have hrew : ∑ rk∈range L,((rk+1:ℕ):ℝ)^(-3:ℝ) =
      ∑ k∈Icc 1 L,(k:ℝ)^(-3:ℝ):=by
     refine sum_bij (fun rk _=>rk+1) (fun rk hrk=>mem_Icc.mpr ⟨by omega,by have:=mem_range.mp hrk;omega⟩)
      (fun _ _ _ _ h=>by omega) (fun k hk=>⟨k - 1,mem_range.mpr (by have:=mem_Icc.mp hk;omega),by have:=(mem_Icc.mp hk).1;omega⟩)
      (fun _ _=>rfl)
    rw [hrew]
    have hI1 : Icc 1 L=insert 1 (Icc 2 L):=by ext k;simp only [mem_Icc,mem_insert];omega
    rw [hI1,sum_insert (by simp)]
    have hinv2 : ∑ k∈Icc 2 L,(k:ℝ)^(-3:ℝ)≤ ∑ k∈Icc 2 L,(1:ℝ)/((k:ℝ)^2) :=
     sls fun k hk=>by
      have hk1 : (1:ℝ)≤ k:=by exact_mod_cast (by have:=(mem_Icc.mp hk).1;omega : 1≤ k)
      calc (k:ℝ)^(-3:ℝ)≤ (k:ℝ)^(-2:ℝ):=rplex hk1 (by norm_num)
        _ = 1/((k:ℝ)^2):=by rw [rpow_neg (by linarith),rpow_two,one_div]
    have h2L:=sI2 L
    have h1 : ((1:ℕ):ℝ)^(-3:ℝ)=1:=by norm_num
    linarith only [hinv2,h2L,h1]
   refine h2.trans ?_
   calc _ ≤ 3*2:=mlm (sI32 Q₀) hrk_sum
         (snn fun _ _=>rpnn (ncnn _) _) (by norm_num)
     _ ≤ 8:=by norm_num
  have hfac_eq : ∑ t∈T_keys,96*(C0*((K:ℝ)*(M:ℝ)/log M))^4 *
     (t.1:ℝ)^(-(5:ℝ)/2)*((t.2.2+1:ℕ):ℝ)^(-3:ℝ) =
    96*(C0*((K:ℝ)*(M:ℝ)/log M))^4 *
     ∑ t∈T_keys,(t.1:ℝ)^(-(5:ℝ)/2)*((t.2.2+1:ℕ):ℝ)^(-3:ℝ):=by
   rw [mul_sum];refine scong rfl fun _ _=>by ring
  rw [hfac_eq]
  calc _ ≤ 96*(C0*((K:ℝ)*(M:ℝ)/log M))^4*8 :=
        mlml hsum_T (mnn (by norm_num) (pnn (mnn hC0_nn (by positivity)) 4))
    _ = 768*(C0*((K:ℝ)*(M:ℝ)/log M))^4:=by ring
 have herr_4 : 8*(M:ℝ)^((12:ℝ)/5)≤ 64*((K:ℝ)*(M:ℝ))^3/(log M)^4:=by
  have hlog4 : (log M)^4≤ (M:ℝ)^((3:ℝ)/5):=by
   have hl:=rlog_rp hMge1 (by norm_num : (0:ℝ)< 1/20)
   have h16 : (160000:ℝ)≤ (M:ℝ)^((2:ℝ)/5):=by
    have h216 : ((2^16:ℕ):ℝ)^(100:ℕ)≤ (M:ℝ):=by exact_mod_cast (le_max_right _ _).trans hM
    have hpow:=rple (by positivity) h216 (by norm_num : (0:ℝ)≤ 2/5)
    rw [← rpow_natCast,← rpow_mul (by positivity)] at hpow
    have hge : ((2^16:ℕ):ℝ)^(2:ℝ)≤ ((2^16:ℕ):ℝ)^(((100:ℕ):ℝ)*((2:ℝ)/5)) :=
     rplex (by norm_num) (by norm_num)
    have : (160000:ℝ)≤ ((2^16:ℕ):ℝ)^(2:ℝ):=by norm_num
    linarith
   calc (log M)^4≤ ((M:ℝ)^((1:ℝ)/20)/(1/20))^4:=plpl hlogM_pos.le hl 4
     _ = 160000*((M:ℝ)^((1:ℝ)/20))^(4:ℕ):=by ring
     _ = 160000*(M:ℝ)^((1:ℝ)/5):=by congr 1;rw [← rpow_natCast,← rpow_mul hMpos.le];norm_num
     _ ≤ (M:ℝ)^((2:ℝ)/5)*(M:ℝ)^((1:ℝ)/5):=mlmr h16 (rpnn hMpos.le _)
     _ = (M:ℝ)^((3:ℝ)/5):=by rw [← rpow_add hMpos];congr 1;norm_num
  rw [le_div_iff₀ (pow_pos hlogM_pos 4)]
  have hK3 : (1:ℝ)≤ (K:ℝ)^3:=one_le_pow₀ (by exact_mod_cast (by omega : 1≤ K))
  calc 8*(M:ℝ)^((12:ℝ)/5)*(log M)^4
      ≤ 8*(M:ℝ)^((12:ℝ)/5)*(M:ℝ)^((3:ℝ)/5):=mlml hlog4 (by positivity)
    _ = 8*(M:ℝ)^3:=by rw [mul_assoc,← rpow_add hMpos];norm_num
    _ ≤ 64*((K:ℝ)^3*(M:ℝ)^3):=by nlinarith only [hK3,pnn hMpos.le 3]
    _ = 64*((K:ℝ)*(M:ℝ))^3:=by ring
 calc (1/(L:ℝ))*∑ j∈range L,
         (‖∑ m∈Icc 1 (10*K),nHI D M ((m:ℝ)*((j:ℝ)/(L:ℝ)))‖/sG D)^4
     ≤ (1/(L:ℝ))*(768*(C0*((K:ℝ)*(M:ℝ)/log M))^4+(L:ℝ)*(8*(M:ℝ)^((12:ℝ)/5))) :=
       mlml (hsum_j.trans (ala hmain_keys le_rfl)) (by positivity)
   _ = 12*C0^4*((K:ℝ)*(M:ℝ))^3/(log M)^4+8*(M:ℝ)^((12:ℝ)/5):=by
       have hL_eq : (L:ℝ)=64*(K:ℝ)*(M:ℝ):=by simp only [L];push_cast;ring
       rw [mul_add,← mul_assoc (1/(L:ℝ)) (L:ℝ),one_div_mul_cancel hL_posR.ne',one_mul,hL_eq]
       field_simp;ring
   _ ≤ 12*C0^4*((K:ℝ)*(M:ℝ))^3/(log M)^4+64*((K:ℝ)*(M:ℝ))^3/(log M)^4 :=
       ala le_rfl herr_4
   _ = (12*(256*c34*divC18*80)^4+64)*((K:ℝ)*(M:ℝ))^3/(log M)^4:=by simp only [C0];ring
lemma fm_Dt (K M:ℕ) (hK : 64≤ K) (hM : pM0≤ M)
  (hK_hi : (K:ℝ)≤ (M:ℝ)^((1:ℝ)/100))
  (P : Finset ℕ) (hP : P⊆(Icc M (2*M)).filter zzB) :
  (1/((64*K*M:ℕ):ℝ))*∑ j∈range (64*K*M),
    ‖D_trig K M P ((j:ℝ)/((64*K*M:ℕ):ℝ))‖^4 ≤
   n4C*((K:ℝ)*(M:ℝ))^3/(log M)^4:=by
 set L:=64*K*M
 have hM_bg : bN0≤ M:=(le_max_left _ _).trans hM
 have hM80 : 2^80≤ M:=bN0_ge.trans hM_bg
 have hM_gt1 : 1< M:=lt_of_lt_of_le (by norm_num : 1< 2^80) hM80
 have hMpos : (0:ℝ)< M:=by exact_mod_cast (by omega : 0< M)
 have hMge1 : (1:ℝ)≤ M:=by exact_mod_cast (by omega : 1≤ M)
 have hKpos : (0:ℝ)< K:=by positivity
 have hL_pos : 0< L:=by positivity
 have hL_posR : (0:ℝ)< L:=by exact_mod_cast hL_pos
 have hlogM_pos : 0< log M:=log_pos (by exact_mod_cast hM_gt1)
 set D:=sieveD M
 obtain ⟨hD2,hD_le,_,hG_ge,_⟩:=sD_bd M hM80
 have hGpos : 0< sG D:=sG_pos D (by omega)
 have hD_lt_M : D< M:=by
  have : (D:ℝ)< M:=calc (D:ℝ)≤ (M:ℝ)^((1:ℝ)/40):=hD_le
   _ < (M:ℝ)^(1:ℝ):=Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hM_gt1) (by norm_num)
   _ = M:=rpow_one _
  exact_mod_cast this
 have hPsub : P⊆Icc M (2*M):=fun p hp=>(mem_filter.mp (hP hp)).1
 have hP_card : (P.card:ℝ)≤ 320*((M:ℝ)/log M):=by
  have hsiftP : ∀ p∈P,∀ r∈p.primeFactors,D< r:=fun p hp r hr=>by
   have hp_mem:=mem_filter.mp (hP hp)
   rw [hp_mem.2.primeFactors] at hr;rw [mem_singleton.mp hr]
   exact lt_of_lt_of_le hD_lt_M (mem_Icc.mp hp_mem.1).1
  have hPG:=csG_le M hM_bg P hPsub hsiftP
  have h1:=(mlml hG_ge (ncnn P.card)).trans hPG
  rw [show 320*((M:ℝ)/log M)=(320*(M:ℝ))/log M by ring,le_div_iff₀ hlogM_pos]
  linarith
 let h_c : ℕ→ℝ:=fun s=>∑ p∈P,(if p ∣ s then (1:ℝ) else 0)*Wp K p s
 let m_c : ℕ→ℝ:=fun s=>∑ p∈P,(1/(p:ℝ))*Wp K p s
 let H_t : ℝ→ℂ:=fun θ=>∑ s∈Icc 1 (10*K*M),(h_c s:ℂ)*eC ((s:ℝ)*θ)
 let M_a : ℝ→ℂ:=fun θ=>∑ s∈Icc 1 (10*K*M),(m_c s:ℂ)*eC ((s:ℝ)*θ)
 have hsplit_D : ∀ θ : ℝ,‖D_trig K M P θ‖^4≤ 8*(‖H_t θ‖^4+‖M_a θ‖^4):=fun θ=>by
  have heq : D_trig K M P θ=H_t θ - M_a θ:=by
   unfold D_trig
   simp only [H_t,M_a,← sum_sub_distrib]
   refine scong rfl fun s _=>?_
   rw [← sub_mul,← ofReal_sub]
   congr 2;simp only [h_c,m_c,← sum_sub_distrib]
   refine scong rfl fun _ _=>by ring
  rw [heq]
  have h1 : ‖H_t θ - M_a θ‖≤ ‖H_t θ‖+‖M_a θ‖:=norm_sub_le _ _
  have hpow : ‖H_t θ - M_a θ‖^4≤ (‖H_t θ‖+‖M_a θ‖)^4:=plpl (nrmnn _) h1 4
  have ha:=nrmnn (H_t θ);have hb:=nrmnn (M_a θ)
  have h8 : (‖H_t θ‖+‖M_a θ‖)^4≤ 8*(‖H_t θ‖^4+‖M_a θ‖^4):=by
   have hsq1 : (‖H_t θ‖+‖M_a θ‖)^2≤ 2*(‖H_t θ‖^2+‖M_a θ‖^2):=by nlinarith [sq_nonneg (‖H_t θ‖ - ‖M_a θ‖)]
   have hsq2 : (‖H_t θ‖^2+‖M_a θ‖^2)^2≤ 2*(‖H_t θ‖^4+‖M_a θ‖^4):=by nlinarith [sq_nonneg (‖H_t θ‖^2 - ‖M_a θ‖^2)]
   nlinarith [plpl (by positivity) hsq1 2]
  exact hpow.trans h8
 have hM_a_4 : (1/(L:ℝ))*∑ j∈range L,‖M_a ((j:ℝ)/(L:ℝ))‖^4 ≤
   1000*(320:ℝ)^4*((K:ℝ)*(M:ℝ))^3/(log M)^4:=by
  rw [p4_eq L (10*K*M) hL_pos (by dsimp only [L];nlinarith) m_c]
  have hmc_le : ∀ s,m_c s≤ 320/log M:=fun s=>by
   have h1 : m_c s≤ (P.card:ℝ)/(M:ℝ):=by
    calc m_c s≤ ∑ _p∈P,(1/(M:ℝ)):=sls fun p hp=>by
          have hp1 : 1≤ p:=by have:=(mem_Icc.mp (hPsub hp)).1;omega
          have hpM : (M:ℝ)≤ p:=by exact_mod_cast (mem_Icc.mp (hPsub hp)).1
          calc (1/(p:ℝ))*Wp K p s≤ (1/(p:ℝ))*1:=mlml (Wp_le_one K p s hK hp1) (by positivity)
            _ = 1/(p:ℝ):=mul_one _
            _ ≤ 1/(M:ℝ):=odle hMpos hpM
      _ = (P.card:ℝ)/(M:ℝ):=by rw [sum_const,nsmul_eq_mul];ring
   refine h1.trans ?_
   rw [div_le_div_iff₀ hMpos hlogM_pos]
   have:=(le_div_iff₀ hlogM_pos).mp (show (P.card:ℝ)≤ (320*(M:ℝ))/log M by linarith [show 320*((M:ℝ)/log M)=(320*(M:ℝ))/log M by ring])
   linarith
  have hmc_nn : ∀ s,0≤ m_c s:=fun s=>snn fun p _=>mnn (by positivity) (Wp_nonneg K p s)
  have hinner : ∀ s₁∈Icc 1 (10*K*M),∀ s₂∈Icc 1 (10*K*M),
    ∀ s₃∈Icc 1 (10*K*M),
    ∑ s₄∈Icc 1 (10*K*M),(if s₁+s₂=s₃+s₄ then m_c s₁*m_c s₂*m_c s₃*m_c s₄ else 0) ≤
    (320/log M)^4:=by
   intro s₁ _ s₂ _ s₃ _
   by_cases hmem : s₃≤ s₁+s₂∧s₁+s₂ - s₃∈Icc 1 (10*K*M)
   ·
    rw [sum_eq_single (s₁+s₂ - s₃)]
    ·
     rw [if_pos (by omega)]
     have h4:=plpl (by positivity) (le_refl (320/log M)) 4
     have hprod : m_c s₁*m_c s₂*m_c s₃*m_c (s₁+s₂ - s₃) ≤
         (320/log M)*(320/log M)*(320/log M)*(320/log M) :=
       mlm (mlm (mlm (hmc_le s₁) (hmc_le s₂) (hmc_nn s₂) (by positivity))
         (hmc_le s₃) (hmc_nn s₃) (by positivity)) (hmc_le _) (hmc_nn _) (by positivity)
     linarith [show (320/log M)^4=(320/log M)*(320/log M)*(320/log M)*(320/log M) by ring]
    · intro s₄ _ hne;exact if_neg (by omega)
    · intro hnot;exact absurd hmem.2 hnot
   ·
    rw [Finset.sum_eq_zero fun s₄ hs₄=>if_neg fun heq=>hmem ⟨by omega,by rwa [show s₁+s₂ - s₃=s₄ by omega]⟩]
    positivity
  calc ∑ s₁∈Icc 1 (10*K*M),∑ s₂∈Icc 1 (10*K*M),∑ s₃∈Icc 1 (10*K*M),
          ∑ s₄∈Icc 1 (10*K*M),(if s₁+s₂=s₃+s₄ then m_c s₁*m_c s₂*m_c s₃*m_c s₄ else 0)
      ≤ ∑ _s₁∈Icc 1 (10*K*M),∑ _s₂∈Icc 1 (10*K*M),∑ _s₃∈Icc 1 (10*K*M),
          (320/log M)^4 :=
        sls fun s₁ hs₁=>sls fun s₂ hs₂=>sls fun s₃ hs₃=>hinner s₁ hs₁ s₂ hs₂ s₃ hs₃
    _ = ((10*K*M:ℕ):ℝ)^3*(320/log M)^4:=by simp only [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul];ring
    _ = 1000*(320:ℝ)^4*((K:ℝ)*(M:ℝ))^3/(log M)^4:=by push_cast;ring
 let b_c : ℕ→ℝ:=fun s =>
  (1/sG D)*∑ m∈Icc 1 (10*K),∑ n∈Icc M (2*M),
   if m*n=s then sN D n else 0
 let h_ext : ℕ→ℝ:=fun s=>if s≤ 10*K*M then h_c s else 0
 have hHt_eq : ∀ θ : ℝ,H_t θ=∑ s∈Icc 1 (20*K*M),(h_ext s:ℂ)*eC ((s:ℝ)*θ):=fun θ=>by
  simp only [H_t]
  have hc_ext : ∑ s∈Icc 1 (10*K*M),(h_c s:ℂ)*eC ((s:ℝ)*θ) =
    ∑ s∈Icc 1 (10*K*M),(h_ext s:ℂ)*eC ((s:ℝ)*θ) :=
   scong rfl fun s hs=>by simp [h_ext,(mem_Icc.mp hs).2]
  rw [hc_ext]
  refine sum_subset (fun s hs=>mem_Icc.mpr ⟨(mem_Icc.mp hs).1,by have:=(mem_Icc.mp hs).2;nlinarith⟩) ?_
  intro s hs hnot
  have hgt : ¬ s≤ 10*K*M:=fun hle=>hnot (mem_Icc.mpr ⟨(mem_Icc.mp hs).1,hle⟩)
  simp [h_ext,if_neg hgt]
 have hFnu_eq : ∀ θ : ℝ,
   ∑ s∈Icc 1 (20*K*M),(b_c s:ℂ)*eC ((s:ℝ)*θ) =
   (1/(sG D:ℂ))*∑ m∈Icc 1 (10*K),nHI D M ((m:ℝ)*θ):=fun θ=>by
  have hb_pull : ∀ s∈Icc 1 (20*K*M),
    (b_c s:ℂ)*eC ((s:ℝ)*θ) =
    (1/(sG D:ℂ)) *
     ((∑ m∈Icc 1 (10*K),∑ n∈Icc M (2*M),
       ((if m*n=s then sN D n else 0:ℝ):ℂ))*eC ((s:ℝ)*θ)):=fun s _=>by
   simp only [b_c,ofReal_mul,ofReal_div,ofReal_one,ofReal_sum,mul_assoc]
  rw [scong rfl hb_pull,← mul_sum]
  congr 1
  simp_rw [sum_mul]
  rw [sum_comm]
  refine scong rfl fun m hm=>?_
  rw [sum_comm]
  unfold nHI
  refine scong rfl fun n hn=>?_
  have hm_bd:=mem_Icc.mp hm;have hn_bd:=mem_Icc.mp hn
  have hmem : m*n∈Icc 1 (20*K*M):=mem_Icc.mpr ⟨Nat.mul_pos hm_bd.1 (by omega),by nlinarith⟩
  rw [sum_eq_single (m*n)]
  · rw [if_pos rfl];congr 1;push_cast;ring
  · intro s _ hne;rw [if_neg (Ne.symm hne),ofReal_zero,zero_mul]
  · intro hnot;exact absurd hmem hnot
 have h_le_b : ∀ s∈Icc 1 (20*K*M),h_ext s≤ b_c s:=fun s hs=>by
  by_cases hs10 : s≤ 10*K*M
  ·
   simp only [h_ext,if_pos hs10,h_c,b_c]
   rw [mul_sum]
   have h1 : ∑ p∈P,(if p ∣ s then (1:ℝ) else 0)*Wp K p s ≤
     ∑ p∈P,if p ∣ s then (1:ℝ) else 0:=sls fun p hp=>by
    split_ifs
    ·
     have hp1 : 1≤ p:=by have:=(mem_Icc.mp (hPsub hp)).1;omega
     linarith [Wp_le_one K p s hK hp1]
    · simp
   refine h1.trans ?_
   rw [← sum_filter]
   have hsub_P : P.filter (fun p=>p ∣ s)⊆Icc M (2*M):=fun p hp=>hPsub (mem_filter.mp hp).1
   calc ∑ _p∈P.filter (fun p=>p ∣ s),(1:ℝ)
       ≤ ∑ p∈P.filter (fun p=>p ∣ s),
           (1/sG D)*∑ m∈Icc 1 (10*K),if m*p=s then sN D p else 0:=by
         refine sls fun p hp=>?_
         have hp_f:=mem_filter.mp hp
         have hp_mem:=mem_filter.mp (hP hp_f.1)
         have hp_bd:=mem_Icc.mp hp_mem.1
         have hsift_p : ∀ r∈p.primeFactors,D< r:=fun r hr=>by
           rw [hp_mem.2.primeFactors] at hr;rw [mem_singleton.mp hr]
           exact lt_of_lt_of_le hD_lt_M hp_bd.1
         have hnu_p:=sN_sift D p (by omega) hp_mem.2.one_le hsift_p
         obtain ⟨m0,hm0⟩:=hp_f.2
         have hm0_mem : m0∈Icc 1 (10*K):=by
           refine mem_Icc.mpr ⟨?_,?_⟩
           ·
             by_contra h0;push Not at h0;have : m0=0:=by omega
             subst this;simp at hm0;have:=(mem_Icc.mp hs).1;omega
           ·
             have : p*m0≤ 10*K*M:=by linarith
             have : M*m0≤ 10*K*M:=(Nat.mul_le_mul_right m0 hp_bd.1).trans this
             nlinarith
         have hsing:=single_le_sum (f:=fun m=>if m*p=s then sN D p else 0)
           (fun m _=>by split_ifs;exact sN_nn D p (by omega);exact le_refl 0) hm0_mem
         rw [if_pos (by linarith)] at hsing
         have hmul:=mlml hsing (show 0≤ 1/sG D by positivity)
         nth_rw 1 [hnu_p] at hmul
         rw [one_div_mul_cancel hGpos.ne'] at hmul
         exact hmul
     _ ≤ ∑ n∈Icc M (2*M),
           (1/sG D)*∑ m∈Icc 1 (10*K),if m*n=s then sN D n else 0 :=
         slss hsub_P fun n _ _ =>
           mnn (by positivity) (snn fun _ _=>by split_ifs;exact sN_nn D n (by omega);exact le_refl 0)
     _ = ∑ m∈Icc 1 (10*K),(1/sG D)*∑ n∈Icc M (2*M),if m*n=s then sN D n else 0:=by simp_rw [← mul_sum];rw [sum_comm]
  ·
   simp only [h_ext,if_neg hs10,b_c]
   exact mnn (by positivity) (snn fun _ _=>snn fun n _=>by
    split_ifs;exact sN_nn D n (by omega);exact le_refl 0)
 have hHt_le_Fnu : (1/(L:ℝ))*∑ j∈range L,‖H_t ((j:ℝ)/(L:ℝ))‖^4 ≤
   (1/(L:ℝ))*∑ j∈range L,
    (‖∑ m∈Icc 1 (10*K),nHI D M ((m:ℝ)*((j:ℝ)/(L:ℝ)))‖/sG D)^4:=by
  have hmono:=p4_mo L (20*K*M) hL_pos (by dsimp only [L];nlinarith) h_ext b_c
   (fun s _=>by simp only [h_ext];split_ifs;exact snn fun p _=>mnn (by split_ifs <;> norm_num) (Wp_nonneg K p s);exact le_refl 0)
   h_le_b
  have hlhs : ∀ j∈range L,‖H_t ((j:ℝ)/(L:ℝ))‖^4 =
    ‖∑ s∈Icc 1 (20*K*M),(h_ext s:ℂ)*eC ((s:ℝ)*((j:ℝ)/(L:ℝ)))‖^4:=fun j _=>by
   rw [hHt_eq]
  have hrhs : ∀ j∈range L,
    ‖∑ s∈Icc 1 (20*K*M),(b_c s:ℂ)*eC ((s:ℝ)*((j:ℝ)/(L:ℝ)))‖^4 =
    (‖∑ m∈Icc 1 (10*K),nHI D M ((m:ℝ)*((j:ℝ)/(L:ℝ)))‖/sG D)^4:=fun j _=>by
   rw [hFnu_eq,norm_mul,norm_div,norm_one,norm_real,Real.norm_eq_abs,abs_of_pos hGpos,one_div_mul_eq_div]
  rw [scong rfl hlhs]
  refine hmono.trans_eq ?_
  congr 1;exact scong rfl hrhs
 have hFnu_4:=fm_Fnu K M hK hM hK_hi
 dsimp only at hFnu_4
 have hsum_split : (1/(L:ℝ))*∑ j∈range L,‖D_trig K M P ((j:ℝ)/(L:ℝ))‖^4 ≤
   8*((1/(L:ℝ))*∑ j∈range L,‖H_t ((j:ℝ)/(L:ℝ))‖^4 +
      (1/(L:ℝ))*∑ j∈range L,‖M_a ((j:ℝ)/(L:ℝ))‖^4):=by
  have h1:=mlml
   (sls (s:=range L) fun j _=>hsplit_D ((j:ℝ)/(L:ℝ)))
   (dnn zero_le_one hL_posR.le)
  rw [← mul_sum,sum_add_distrib] at h1
  linarith only [h1]
 refine hsum_split.trans ?_
 have hcomb:=ala (hHt_le_Fnu.trans hFnu_4) hM_a_4
 calc 8*((1/(L:ℝ))*∑ j∈range L,‖H_t ((j:ℝ)/(L:ℝ))‖^4 +
           (1/(L:ℝ))*∑ j∈range L,‖M_a ((j:ℝ)/(L:ℝ))‖^4)
     ≤ 8*((12*(256*c34*divC18*80)^4+64)*((K:ℝ)*(M:ℝ))^3/(log M)^4 +
            1000*(320:ℝ)^4*((K:ℝ)*(M:ℝ))^3/(log M)^4) :=
       mlml hcomb (by norm_num)
   _ = n4C*((K:ℝ)*(M:ℝ))^3/(log M)^4:=by unfold n4C;ring
noncomputable def nRpC:ℝ:=
 12800*(nLC*bCr+(bCr)^((3:ℝ)/4)*(n4C)^((1:ℝ)/4))
lemma near_rep (K M:ℕ) (hK : 64≤ K) (hM : pM0≤ M)
  (hK_hi : (K:ℝ)≤ (M:ℝ)^((1:ℝ)/100))
  (P Q : Finset ℕ)
  (hP : P⊆(Icc M (2*M)).filter zzB)
  (hQ : Q⊆(Icc (K*M) (2*(K*M))).filter zzB)
  (hgood : ∀ p∈P,∀ q₁∈Q,∀ q₂∈Q,p ∣ q₁+q₂→q₁=q₂) :
  ((P.card:ℝ)*log M/(M:ℝ)) *
    ((Q.card:ℝ)*log ((K*M:ℕ):ℝ)/((K*M:ℕ):ℝ))^2 ≤
   nRpC*(K:ℝ)^(-(1:ℝ)/120):=by
 set N:=K*M
 set L:=64*K*M
 have hM_bg : bN0≤ M:=(le_max_left _ _).trans hM
 have hM80 : 2^80≤ M:=bN0_ge.trans hM_bg
 have hM_gt1 : 1< M:=lt_of_lt_of_le (by norm_num : 1< 2^80) hM80
 have hMpos : (0:ℝ)< M:=by exact_mod_cast (by omega : 0< M)
 have hKpos : (0:ℝ)< K:=by positivity
 have hN_ge_M : M≤ N:=Nat.le_mul_of_pos_left M (by omega)
 have hN_bg : bN0≤ N:=hM_bg.trans hN_ge_M
 have hN80 : 2^80≤ N:=bN0_ge.trans hN_bg
 have hNpos : (0:ℝ)< N:=by positivity
 have hL_pos : (0:ℝ)< L:=by positivity
 have hlogM_pos : 0< log M:=log_pos (by exact_mod_cast hM_gt1)
 have hlogN_nn : 0≤ log N:=log_nonneg (by exact_mod_cast (by omega : 1≤ N))
 set DN:=sieveD N
 obtain ⟨hDN2,hDN_le,_,hGN_ge,_⟩:=sD_bd N hN80
 have hGN_pos : 0< sG DN:=sG_pos DN (by omega)
 let fQ : ℕ→ℝ:=fun j =>
  ‖((sG DN/(N:ℝ):ℝ):ℂ)*∑ q∈Q,eC ((q:ℝ)*((j:ℝ)/(L:ℝ)))‖
 have hrest_64 : ∑ j∈range L,(fQ j)^((5:ℝ)/2)≤ 64*bCr:=by
  have hQsub : Q⊆Icc N (2*N):=fun q hq=>(mem_filter.mp (hQ hq)).1
  have hsiftQ : ∀ q∈Q,∀ r∈q.primeFactors,DN< r:=fun q hq r hr=>by
   have hq_mem:=mem_filter.mp (hQ hq)
   rw [hq_mem.2.primeFactors] at hr;rw [mem_singleton.mp hr]
   have hDN_lt_N : (DN:ℝ)< N:=calc (DN:ℝ)≤ (N:ℝ)^((1:ℝ)/40):=hDN_le
    _ < (N:ℝ)^(1:ℝ):=Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (lt_of_lt_of_le hM_gt1 hN_ge_M)) (by norm_num)
    _ = N:=rpow_one _
   exact lt_of_lt_of_le (by exact_mod_cast hDN_lt_N) (mem_Icc.mp hq_mem.1).1
  have hpart : ∑ j∈range L,(fQ j)^((5:ℝ)/2) =
    ∑ r∈range 64,∑ m∈range N,(fQ (64*m+r))^((5:ℝ)/2):=by
   have hL64N : L=64*N:=by dsimp only [L,N];ring
   rw [hL64N]
   have hind : ∀ n : ℕ,∑ j∈range (64*n),(fQ j)^((5:ℝ)/2) =
     ∑ r∈range 64,∑ m∈range n,(fQ (64*m+r))^((5:ℝ)/2):=by
    intro n;induction n with
    | zero=>simp
    | succ k ih =>
     rw [Nat.mul_succ,sum_range_add,ih]
     have hsucc : ∀ r : ℕ,∑ m∈range (k+1),(fQ (64*m+r))^((5:ℝ)/2) =
       (∑ m∈range k,(fQ (64*m+r))^((5:ℝ)/2))+(fQ (64*k+r))^((5:ℝ)/2) :=
      fun r=>sum_range_succ _ k
     rw [scong rfl fun r _=>hsucc r,sum_add_distrib]
   exact hind N
  rw [hpart]
  calc ∑ r∈range 64,∑ m∈range N,(fQ (64*m+r))^((5:ℝ)/2)
      ≤ ∑ _r∈range 64,bCr:=sls fun r _=>by
        let θr : ℕ→ℝ:=fun m=>((64*m+r:ℕ):ℝ)/(L:ℝ)
        have hsep : ∀ m₁∈range N,∀ m₂∈range N,m₁≠m₂→1/(N:ℝ)≤ dI (θr m₁ - θr m₂):=by
          intro m₁ hm₁ m₂ hm₂ hne
          have h1:=mem_range.mp hm₁;have h2:=mem_range.mp hm₂
          have hdiff : θr m₁ - θr m₂=(((m₁:ℤ) - (m₂:ℤ):ℤ):ℝ)/(N:ℝ):=by
            have hL64 : (L:ℝ)=64*(N:ℝ):=by simp only [L,N];push_cast;ring
            simp only [θr,hL64];push_cast;field_simp;ring
          rw [hdiff]
          unfold dI
          set k:=round ((((m₁:ℤ) - (m₂:ℤ):ℤ):ℝ)/(N:ℝ))
          have hneZ : (m₁:ℤ) - (m₂:ℤ) - k*(N:ℤ)≠0:=by
            intro h0
            have hdvd : (N:ℤ) ∣ (m₁:ℤ) - (m₂:ℤ):=⟨k,by linarith⟩
            obtain ⟨t,ht⟩:=hdvd
            have ht0 : t=0:=by
              by_contra htne
              have : (1:ℤ)≤ |t| := Int.one_le_abs htne
              have : (N:ℤ)≤ |(N:ℤ)*t| := by rw [abs_mul,abs_of_pos (by exact_mod_cast (by omega : 0< N))];nlinarith
              have : |(m₁:ℤ) - (m₂:ℤ)| < (N:ℤ):=by rw [abs_lt];constructor <;> omega
              linarith [show |(m₁:ℤ) - (m₂:ℤ)| = |(N:ℤ)*t| by rw [ht]]
            rw [ht0,mul_zero] at ht;exact hne (by omega)
          have hge1 : (1:ℝ)≤ |(((m₁:ℤ) - (m₂:ℤ) - k*(N:ℤ):ℤ):ℝ)| := by exact_mod_cast Int.one_le_abs hneZ
          have heq : (((m₁:ℤ) - (m₂:ℤ):ℤ):ℝ)/(N:ℝ) - (k:ℝ) =
              (((m₁:ℤ) - (m₂:ℤ) - k*(N:ℤ):ℤ):ℝ)/(N:ℝ):=by push_cast;field_simp
          rw [heq,abs_div,abs_of_pos hNpos]
          exact dldr hge1 hNpos.le
        exact bg_rest N hN_bg Q hQsub hsiftQ (range N) θr hsep
    _ = 64*bCr:=by rw [sum_const,card_range,nsmul_eq_mul];norm_num
 have horth_fQ : ((P.card:ℝ)/(2*(M:ℝ)))*((sG DN/(N:ℝ))*(Q.card:ℝ))^2 ≤
   (1/(L:ℝ))*∑ j∈range L,(fQ j)^2*‖D_trig K M P ((j:ℝ)/(L:ℝ))‖:=by
  have horth:=n_orth K M hK hM P Q hP hQ hgood
  have hmul:=mlml horth (sq_nonneg (sG DN/(N:ℝ)))
  have hlhs_eq : (sG DN/(N:ℝ))^2*((Q.card:ℝ)^2*((P.card:ℝ)/(2*(M:ℝ)))) =
    ((P.card:ℝ)/(2*(M:ℝ)))*((sG DN/(N:ℝ))*(Q.card:ℝ))^2:=by ring
  have hrhs_eq : (sG DN/(N:ℝ))^2 *
     ((1/(L:ℝ))*∑ j∈range L,
      ‖∑ q∈Q,eC ((q:ℝ)*((j:ℝ)/(L:ℝ)))‖^2*‖D_trig K M P ((j:ℝ)/(L:ℝ))‖) =
    (1/(L:ℝ))*∑ j∈range L,(fQ j)^2*‖D_trig K M P ((j:ℝ)/(L:ℝ))‖:=by
   rw [← mul_assoc,mul_comm ((sG DN/(N:ℝ))^2) (1/(L:ℝ)),mul_assoc,mul_sum]
   congr 1;refine scong rfl fun j _=>?_
   simp only [fQ,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos (div_pos hGN_pos hNpos),mul_pow]
   ring
  linarith only [hmul,hlhs_eq,hrhs_eq]
 set η:ℝ:= (K:ℝ)^(-(1:ℝ)/15)
 have hη_pos : 0< η:=rppos hKpos _
 set Maj:=(range L).filter (fun j=>η< fQ j)
 set Min:=(range L).filter (fun j=>¬ η< fQ j)
 have hsplit_sum : ∑ j∈range L,(fQ j)^2*‖D_trig K M P ((j:ℝ)/(L:ℝ))‖ =
   (∑ j∈Maj,(fQ j)^2*‖D_trig K M P ((j:ℝ)/(L:ℝ))‖) +
   (∑ j∈Min,(fQ j)^2*‖D_trig K M P ((j:ℝ)/(L:ℝ))‖) :=
  (sum_filter_add_sum_filter_not (range L) (fun j=>η< fQ j) _).symm
 have hMaj_le : (1/(L:ℝ))*∑ j∈Maj,(fQ j)^2*‖D_trig K M P ((j:ℝ)/(L:ℝ))‖ ≤
   (nLC*bCr/log M)*(K:ℝ)^(-(1:ℝ)/120):=by
  have hpt : ∀ j∈Maj,(fQ j)^2*‖D_trig K M P ((j:ℝ)/(L:ℝ))‖ ≤
    (nLC*(K:ℝ)^(-(1:ℝ)/24)*((K:ℝ)*(M:ℝ)/log M)) *
     (η^(-(1:ℝ)/2)*(fQ j)^((5:ℝ)/2)):=fun j hj=>by
   have hfgt : η< fQ j:=(mem_filter.mp hj).2
   have hfpos : 0< fQ j:=lt_trans hη_pos hfgt
   have hlinf:=norm_D_trig_le K M hK hM hK_hi P hP ((j:ℝ)/(L:ℝ))
   have hf2 : (fQ j)^2≤ η^(-(1:ℝ)/2)*(fQ j)^((5:ℝ)/2):=by
    have h1 : (fQ j)^(-(1:ℝ)/2)≤ η^(-(1:ℝ)/2) :=
     Real.rpow_le_rpow_of_nonpos hη_pos hfgt.le (by norm_num)
    calc (fQ j)^2=(fQ j)^(-(1:ℝ)/2)*(fQ j)^((5:ℝ)/2):=by
          rw [← rpow_add hfpos];norm_num
      _ ≤ η^(-(1:ℝ)/2)*(fQ j)^((5:ℝ)/2):=mlmr h1 (rpnn hfpos.le _)
   have hmul:=mlm hf2 hlinf (nrmnn _) (mnn (rpnn hη_pos.le _) (rpnn hfpos.le _))
   linarith only [hmul]
  have hsub_sum : ∑ j∈Maj,(fQ j)^((5:ℝ)/2)≤ 64*bCr :=
   (slss (filter_subset _ _) fun _ _ _=>rpnn (nrmnn _) _).trans hrest_64
  have hKexp : (K:ℝ)^(-(1:ℝ)/24)*η^(-(1:ℝ)/2)=(K:ℝ)^(-(1:ℝ)/120):=by simp only [η];rw [← rpow_mul hKpos.le,← rpow_add hKpos];congr 1;norm_num
  have hL64 : (L:ℝ)=64*(K:ℝ)*(M:ℝ):=by simp only [L];push_cast;ring
  calc (1/(L:ℝ))*∑ j∈Maj,(fQ j)^2*‖D_trig K M P ((j:ℝ)/(L:ℝ))‖
      ≤ (1/(L:ℝ))*((nLC*(K:ℝ)^(-(1:ℝ)/24)*((K:ℝ)*(M:ℝ)/log M)) *
          (η^(-(1:ℝ)/2)*∑ j∈Maj,(fQ j)^((5:ℝ)/2))):=by
        refine mlml ((sls hpt).trans_eq ?_) (by positivity)
        rw [← mul_sum,← mul_sum]
    _ ≤ (1/(L:ℝ))*((nLC*(K:ℝ)^(-(1:ℝ)/24)*((K:ℝ)*(M:ℝ)/log M)) *
          (η^(-(1:ℝ)/2)*(64*bCr))) :=
        mlml (mlml (mlml hsub_sum (rpnn hη_pos.le _))
          (mnn (mnn nLC_pos.le (rpnn hKpos.le _)) (by positivity))) (by positivity)
    _ = (nLC*bCr/log M)*((K:ℝ)^(-(1:ℝ)/24)*η^(-(1:ℝ)/2)):=by rw [hL64];field_simp
    _ = (nLC*bCr/log M)*(K:ℝ)^(-(1:ℝ)/120):=by rw [hKexp]
 have hMin_le : (1/(L:ℝ))*∑ j∈Min,(fQ j)^2*‖D_trig K M P ((j:ℝ)/(L:ℝ))‖ ≤
   ((bCr)^((3:ℝ)/4)*(n4C)^((1:ℝ)/4)/log M)*(K:ℝ)^(-(1:ℝ)/120):=by
  have hpt : ∀ j∈Min,(fQ j)^2*‖D_trig K M P ((j:ℝ)/(L:ℝ))‖ ≤
    η^((1:ℝ)/8)*((fQ j)^((15:ℝ)/8)*‖D_trig K M P ((j:ℝ)/(L:ℝ))‖):=fun j hj=>by
   have hfle : fQ j≤ η:=le_of_not_gt (mem_filter.mp hj).2
   have hf2 : (fQ j)^2≤ η^((1:ℝ)/8)*(fQ j)^((15:ℝ)/8):=by
    by_cases hf0 : fQ j=0
    · simp [hf0]
    ·
     have hfpos : 0< fQ j:=lt_of_le_of_ne (nrmnn _) (Ne.symm hf0)
     calc (fQ j)^2=(fQ j)^((1:ℝ)/8)*(fQ j)^((15:ℝ)/8):=by rw [← rpow_add hfpos];norm_num
       _ ≤ η^((1:ℝ)/8)*(fQ j)^((15:ℝ)/8) :=
           mlmr (rple hfpos.le hfle (by norm_num)) (rpnn hfpos.le _)
   have hmul:=mlmr hf2 (nrmnn (D_trig K M P ((j:ℝ)/(L:ℝ))))
   linarith only [hmul]
  have hhol:=fh_rp (range L) (fun j=>(fQ j)^((15:ℝ)/8))
   (fun j=>‖D_trig K M P ((j:ℝ)/(L:ℝ))‖)
   (fun _ _=>rpnn (nrmnn _) _) (fun _ _=>nrmnn _)
   ((4:ℝ)/3) 4 (by norm_num) (by norm_num) (by norm_num)
  have h15 : ∑ j∈range L,((fQ j)^((15:ℝ)/8))^((4:ℝ)/3) =
    ∑ j∈range L,(fQ j)^((5:ℝ)/2) :=
   scong rfl fun j _=>by rw [← rpow_mul (nrmnn _)];congr 1;norm_num
  have h4D : ∑ j∈range L,‖D_trig K M P ((j:ℝ)/(L:ℝ))‖^(4:ℝ) =
    ∑ j∈range L,‖D_trig K M P ((j:ℝ)/(L:ℝ))‖^(4:ℕ) :=
   scong rfl fun j _=>rpow_natCast _ 4
  rw [h15,h4D,show (1:ℝ)/((4:ℝ)/3)=(3:ℝ)/4 by norm_num] at hhol
  have h4mom:=fm_Dt K M hK hM hK_hi P hP
  have h4sum : ∑ j∈range L,‖D_trig K M P ((j:ℝ)/(L:ℝ))‖^(4:ℕ) ≤
    (L:ℝ)*(n4C*((K:ℝ)*(M:ℝ))^3/(log M)^4):=by
   have hmul:=mlml h4mom hL_pos.le
   rwa [← mul_assoc,mul_one_div_cancel hL_pos.ne',one_mul] at hmul
  have hη18 : η^((1:ℝ)/8)=(K:ℝ)^(-(1:ℝ)/120):=by simp only [η];rw [← rpow_mul hKpos.le];congr 1;norm_num
  have hsub_min : ∑ j∈Min,(fQ j)^((15:ℝ)/8)*‖D_trig K M P ((j:ℝ)/(L:ℝ))‖ ≤
    ∑ j∈range L,(fQ j)^((15:ℝ)/8)*‖D_trig K M P ((j:ℝ)/(L:ℝ))‖ :=
   slss (filter_subset _ _) fun _ _ _=>mnn (rpnn (nrmnn _) _) (nrmnn _)
  have hL64 : (L:ℝ)=64*((K:ℝ)*(M:ℝ)):=by simp only [L];push_cast;ring
  calc (1/(L:ℝ))*∑ j∈Min,(fQ j)^2*‖D_trig K M P ((j:ℝ)/(L:ℝ))‖
      ≤ (1/(L:ℝ))*(η^((1:ℝ)/8)*∑ j∈Min,(fQ j)^((15:ℝ)/8)*‖D_trig K M P ((j:ℝ)/(L:ℝ))‖):=by
        refine mlml ((sls hpt).trans_eq ?_) (by positivity)
        rw [← mul_sum]
    _ ≤ (1/(L:ℝ))*(η^((1:ℝ)/8)*((64*bCr)^((3:ℝ)/4) *
          ((L:ℝ)*(n4C*((K:ℝ)*(M:ℝ))^3/(log M)^4))^((1:ℝ)/4))):=by
        refine mlml (mlml ((hsub_min.trans hhol).trans ?_) (rpnn hη_pos.le _)) (by positivity)
        exact mlm (rple (snn fun _ _=>rpnn (nrmnn _) _) hrest_64 (by norm_num))
          (rple (snn fun _ _=>pnn (nrmnn _) 4) h4sum (by norm_num))
          (rpnn (snn fun _ _=>pnn (nrmnn _) 4) _)
          (rpnn (mnn (by norm_num) bCr_pos.le) _)
    _ = ((bCr)^((3:ℝ)/4)*(n4C)^((1:ℝ)/4)/log M)*(K:ℝ)^(-(1:ℝ)/120):=by
        rw [hη18,mul_rpow (by norm_num) bCr_pos.le,
            mul_rpow hL_pos.le (dnn (mnn n4C_pos.le (by positivity)) (by positivity)),
            div_rpow (mnn n4C_pos.le (by positivity)) (by positivity),
            mul_rpow n4C_pos.le (by positivity),
            ← rpow_natCast ((K:ℝ)*(M:ℝ)),← rpow_mul (by positivity),
            ← rpow_natCast (log M),← rpow_mul hlogM_pos.le]
        have h41 : ((4:ℕ):ℝ)*((1:ℝ)/4)=1:=by norm_num
        have h34 : ((3:ℕ):ℝ)*((1:ℝ)/4)=(3:ℝ)/4:=by norm_num
        rw [h41,h34,rpow_one]
        have hL_cancel : (1/(L:ℝ))*((64:ℝ)^((3:ℝ)/4)*((L:ℝ)^((1:ℝ)/4)*((K:ℝ)*(M:ℝ))^((3:ℝ)/4)))=1:=by
          have h64_eq : (64:ℝ)^((3:ℝ)/4)*((K:ℝ)*(M:ℝ))^((3:ℝ)/4)=(L:ℝ)^((3:ℝ)/4):=by rw [hL64,← mul_rpow (by norm_num) (mnn hKpos.le hMpos.le)]
          calc (1/(L:ℝ))*((64:ℝ)^((3:ℝ)/4)*((L:ℝ)^((1:ℝ)/4)*((K:ℝ)*(M:ℝ))^((3:ℝ)/4)))
              = (1/(L:ℝ))*((L:ℝ)^((1:ℝ)/4)*((64:ℝ)^((3:ℝ)/4)*((K:ℝ)*(M:ℝ))^((3:ℝ)/4))):=by ring
            _ = (1/(L:ℝ))*((L:ℝ)^((1:ℝ)/4)*(L:ℝ)^((3:ℝ)/4)):=by rw [h64_eq]
            _ = (1/(L:ℝ))*(L:ℝ):=by rw [← rpow_add hL_pos];norm_num
            _ = 1:=one_div_mul_cancel hL_pos.ne'
        calc (1/(L:ℝ))*((K:ℝ)^(-(1:ℝ)/120)*((64:ℝ)^((3:ℝ)/4)*bCr^((3:ℝ)/4) *
              ((L:ℝ)^((1:ℝ)/4)*(n4C^((1:ℝ)/4)*((K:ℝ)*(M:ℝ))^((3:ℝ)/4)/log M))))
            = ((1/(L:ℝ))*((64:ℝ)^((3:ℝ)/4)*((L:ℝ)^((1:ℝ)/4)*((K:ℝ)*(M:ℝ))^((3:ℝ)/4)))) *
              ((bCr^((3:ℝ)/4)*n4C^((1:ℝ)/4)/log M)*(K:ℝ)^(-(1:ℝ)/120)):=by ring
          _ = _:=by rw [hL_cancel,one_mul]
 have hcomb : ((P.card:ℝ)/(2*(M:ℝ)))*((sG DN/(N:ℝ))*(Q.card:ℝ))^2 ≤
   ((nLC*bCr+bCr^((3:ℝ)/4)*n4C^((1:ℝ)/4))/log M) *
    (K:ℝ)^(-(1:ℝ)/120):=by
  rw [hsplit_sum,mul_add] at horth_fQ
  have hadd:=ala hMaj_le hMin_le
  have hrew : nLC*bCr/log M*(K:ℝ)^(-(1:ℝ)/120) +
     bCr^((3:ℝ)/4)*n4C^((1:ℝ)/4)/log M*(K:ℝ)^(-(1:ℝ)/120) =
    ((nLC*bCr+bCr^((3:ℝ)/4)*n4C^((1:ℝ)/4))/log M) *
     (K:ℝ)^(-(1:ℝ)/120):=by ring
  linarith only [horth_fQ,hadd,hrew]
 have hbeta_sq : ((Q.card:ℝ)*log N/(N:ℝ))^2≤ 6400*((sG DN/(N:ℝ))*(Q.card:ℝ))^2:=by
  have h1 : (Q.card:ℝ)*log N/(N:ℝ)≤ 80*((sG DN/(N:ℝ))*(Q.card:ℝ)):=by
   have hmul:=mlml hGN_ge (ncnn Q.card)
   have hdiv:=dldr hmul hNpos.le
   linarith [show (Q.card:ℝ)*(1/80*log N)/(N:ℝ)=((Q.card:ℝ)*log N/(N:ℝ))/80 by ring,
        show (Q.card:ℝ)*sG DN/(N:ℝ)=(sG DN/(N:ℝ))*(Q.card:ℝ) by ring]
  have hsq:=plpl (by positivity) h1 2
  linarith [show (80*((sG DN/(N:ℝ))*(Q.card:ℝ)))^2=6400*((sG DN/(N:ℝ))*(Q.card:ℝ))^2 by ring]
 have hmul_log:=mlml hcomb (mnn (by norm_num : (0:ℝ)≤ 12800) hlogM_pos.le)
 have hlhs_ge : ((P.card:ℝ)*log M/(M:ℝ))*((Q.card:ℝ)*log N/(N:ℝ))^2 ≤
   12800*log M*(((P.card:ℝ)/(2*(M:ℝ)))*((sG DN/(N:ℝ))*(Q.card:ℝ))^2):=by
  have h1:=mlml hbeta_sq (dnn (mnn (ncnn P.card) hlogM_pos.le) hMpos.le)
  linarith only [h1,show ((P.card:ℝ)*log M/(M:ℝ))*(6400*((sG DN/(N:ℝ))*(Q.card:ℝ))^2) =
   12800*log M*(((P.card:ℝ)/(2*(M:ℝ)))*((sG DN/(N:ℝ))*(Q.card:ℝ))^2) by ring]
 have hrhs_eq : 12800*log M *
    (((nLC*bCr+bCr^((3:ℝ)/4)*n4C^((1:ℝ)/4))/log M) *
     (K:ℝ)^(-(1:ℝ)/120)) =
   nRpC*(K:ℝ)^(-(1:ℝ)/120):=by
  unfold nRpC;field_simp [hlogM_pos.ne']
 linarith only [hlhs_ge,hmul_log,hrhs_eq]
noncomputable def pR0:ℕ:= zzC 2 pM0+1
lemma primeChainM0_le_two_pow_R0 : pM0≤ 2^pR0 :=
 (Nat.lt_pow_succ_log_self (by norm_num : 1< 2) pM0).le
lemma primeChainR0_ge_two : 2≤ pR0:=by
 have h4 : 2^2≤ 2^pR0:=by
  have h1 : 4≤ (2^16)^100 :=
   le_trans (by norm_num : 4≤ 2^16) (Nat.le_self_pow (by norm_num) (2^16))
  exact h1.trans ((le_max_right _ _).trans primeChainM0_le_two_pow_R0)
 exact (Nat.pow_le_pow_iff_right (by norm_num : 1< 2)).mp h4
lemma pdd_le (M:ℕ) (hM : pM0≤ M) (P : Finset ℕ)
  (hP : P⊆(Icc M (2*M)).filter zzB) :
  (P.card:ℝ)*log M/(M:ℝ)≤ 320:=by
 have hM_bg : bN0≤ M:=(le_max_left _ _).trans hM
 have hM80 : 2^80≤ M:=bN0_ge.trans hM_bg
 have hM_gt1 : 1< M:=lt_of_lt_of_le (by norm_num : 1< 2^80) hM80
 have hMpos : (0:ℝ)< M:=by exact_mod_cast (by omega : 0< M)
 set D:=sieveD M
 obtain ⟨_,hD_le,_,hG_ge,_⟩:=sD_bd M hM80
 have hD_lt_M : D< M:=by
  have : (D:ℝ)< M:=calc (D:ℝ)≤ (M:ℝ)^((1:ℝ)/40):=hD_le
   _ < (M:ℝ)^(1:ℝ):=Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hM_gt1) (by norm_num)
   _ = M:=rpow_one _
  exact_mod_cast this
 have hPsub : P⊆Icc M (2*M):=fun p hp=>(mem_filter.mp (hP hp)).1
 have hsiftP : ∀ p∈P,∀ q∈p.primeFactors,D< q:=fun p hp q hq=>by
  have hp_mem:=mem_filter.mp (hP hp)
  rw [hp_mem.2.primeFactors] at hq;rw [mem_singleton.mp hq]
  exact lt_of_lt_of_le hD_lt_M (mem_Icc.mp hp_mem.1).1
 have hPG:=csG_le M hM_bg P hPsub hsiftP
 have h1:=(mlml hG_ge (ncnn P.card)).trans hPG
 rw [div_le_iff₀ hMpos]
 linarith
lemma sum_succ_mul_inv_two_pow_le (n:ℕ) :
  ∑ t∈range n,((t+1:ℕ):ℝ)*((2:ℝ)⁻¹)^t≤ 4:=by
 have heq : ∀ m : ℕ,∑ t∈range m,((t+1:ℕ):ℝ)*((2:ℝ)⁻¹)^t =
   4 - ((2*m+4:ℕ):ℝ)*((2:ℝ)⁻¹)^m:=by
  intro m;induction m with
  | zero=>norm_num
  | succ k ih =>
   rw [sum_range_succ,ih,pow_succ]
   push_cast;ring
 rw [heq n]
 have hnn : (0:ℝ)≤ ((2*n+4:ℕ):ℝ)*((2:ℝ)⁻¹)^n:=by positivity
 linarith
noncomputable def pBkC:ℕ:=
 768+2*(⌊4*fRpC⌋₊+1)+120*(⌊nRpC⌋₊+1)+5008
noncomputable def pChC:ℝ:= 1280*(pBkC:ℝ)
lemma pc_bd (P : ℕ→Finset ℕ)
  (hP : ∀ r,P r⊆(Icc (2^r) (2^(r+1) - 1)).filter zzB)
  (hgood : ∀ r s,r< s→∀ p∈P r,∀ q₁∈P s,∀ q₂∈P s,p ∣ q₁+q₂→q₁=q₂)
  (R:ℕ) :
  ∑ r∈Icc pR0 R,
   ((P r).card:ℝ)*log ((2^r:ℕ):ℝ)/((2^r:ℕ):ℝ)≤ pChC:=by
 let δ : ℕ→ℝ:=fun r=>((P r).card:ℝ)*log ((2^r:ℕ):ℝ)/((2^r:ℕ):ℝ)
 have hP2M : ∀ r,P r⊆(Icc (2^r) (2*2^r)).filter zzB:=fun r p hp=>by
  have h:=mem_filter.mp (hP r hp)
  have hb:=mem_Icc.mp h.1
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hb.1,?_⟩,h.2⟩
  have : 2^(r+1)=2*2^r:=by ring
  omega
 have hδ_le : ∀ r∈Icc pR0 R,δ r≤ 320:=fun r hr =>
  pdd_le (2^r)
   (primeChainM0_le_two_pow_R0.trans (Nat.pow_le_pow_right (by norm_num) (mem_Icc.mp hr).1))
   (P r) (hP2M r)
 have hδ_nn : ∀ r∈Icc pR0 R,0≤ δ r:=fun r _=>by
  dsimp only [δ]
  have h1 : (1:ℝ)≤ ((2^r:ℕ):ℝ):=by exact_mod_cast Nat.one_le_pow r 2 (by norm_num)
  exact dnn (mnn (ncnn _) (log_nonneg h1)) (by positivity)
 have h2pow : ∀ k : ℕ,((2^k:ℕ):ℝ)=(2:ℝ)^(k:ℝ):=fun k=>by
  rw [Nat.cast_pow,Nat.cast_ofNat,rpow_natCast]
 set C_far:ℕ:= ⌊4*fRpC⌋₊+1
 set C_near:ℕ:= ⌊nRpC⌋₊+1
 have hCfar_ge : 4*fRpC≤ (2:ℝ)^(C_far:ℝ):=by
  have h1 : 4*fRpC≤ (C_far:ℝ):=by dsimp only [C_far];push_cast;exact (Nat.lt_floor_add_one _).le
  have h2 : C_far≤ 2^C_far:=Nat.lt_two_pow_self.le
  exact h1.trans (by rw [← h2pow];exact_mod_cast h2)
 have hCnear_ge : nRpC≤ (2:ℝ)^(C_near:ℝ):=by
  have h1 : nRpC≤ (C_near:ℝ):=by dsimp only [C_near];push_cast;exact (Nat.lt_floor_add_one _).le
  have h2 : C_near≤ 2^C_near:=Nat.lt_two_pow_self.le
  exact h1.trans (by rw [← h2pow];exact_mod_cast h2)
 let J : ℕ→Finset ℕ:=fun t =>
  (Icc pR0 R).filter (fun r=>320*((2:ℝ)⁻¹)^(t+1)< δ r∧δ r≤ 320*((2:ℝ)⁻¹)^t)
 have hJ_card : ∀ t : ℕ,(J t).card≤ pBkC*(t+1):=by
  intro t
  set A_cut:ℕ:= max (8*(t+1)+2*C_far) (400*(t+1)+5000)
  set J_lo:=(J t).filter (fun r=>r≤ A_cut)
  set J_hi:=(J t).filter (fun r=>¬ r≤ A_cut)
  have hsplit : (J t).card=J_lo.card+J_hi.card:=by
   have h:=sum_filter_add_sum_filter_not (J t) (fun r=>r≤ A_cut) (fun _=>(1:ℕ))
   simpa only [sum_const,smul_eq_mul,mul_one] using h.symm
  have hlo_card : J_lo.card≤ A_cut+1:=by
   have hsub : J_lo⊆Icc 0 A_cut:=fun r hr=>mem_Icc.mpr ⟨Nat.zero_le r,(mem_filter.mp hr).2⟩
   exact (card_le_card hsub).trans (by rw [Nat.card_Icc];omega)
  have hhi_card : J_hi.card≤ 360*(t+1)+120*C_near+7:=by
   by_cases hne : J_hi.Nonempty
   ·
    set r₀:=J_hi.min' hne
    set r₁:=J_hi.max' hne
    have hr₀_mem : r₀∈J_hi:=min'_mem J_hi hne
    have hr₁_mem : r₁∈J_hi:=max'_mem J_hi hne
    have hsub : J_hi⊆Icc r₀ r₁:=fun r hr=>mem_Icc.mpr ⟨min'_le J_hi r hr,Finset.le_max' J_hi r hr⟩
    have hcard_le : J_hi.card≤ r₁ - r₀+1:=(card_le_card hsub).trans (by rw [Nat.card_Icc];omega)
    by_cases hlt : r₀< r₁
    ·
     have hr₀_J:=(mem_filter.mp hr₀_mem).1
     have hr₁_J:=(mem_filter.mp hr₁_mem).1
     have hr₀_gt : A_cut< r₀:=by have:=(mem_filter.mp hr₀_mem).2;omega
     have hr₀_R0 : pR0≤ r₀:=(mem_Icc.mp (mem_filter.mp hr₀_J).1).1
     have hM_ge : pM0≤ 2^r₀ :=
      primeChainM0_le_two_pow_R0.trans (Nat.pow_le_pow_right (by norm_num) hr₀_R0)
     have hδ0 : (2:ℝ)^(-((t+1:ℕ):ℝ))< δ r₀:=by
      have h1:=(mem_filter.mp hr₀_J).2.1
      have h2 : ((2:ℝ)⁻¹)^(t+1)=(2:ℝ)^(-((t+1:ℕ):ℝ)):=by rw [rpow_neg (by norm_num),rpow_natCast,inv_pow]
      have hpos : (0:ℝ)< ((2:ℝ)⁻¹)^(t+1):=by positivity
      linarith
     have hδ1 : (2:ℝ)^(-((t+1:ℕ):ℝ))< δ r₁:=by
      have h1:=(mem_filter.mp hr₁_J).2.1
      have h2 : ((2:ℝ)⁻¹)^(t+1)=(2:ℝ)^(-((t+1:ℕ):ℝ)):=by rw [rpow_neg (by norm_num),rpow_natCast,inv_pow]
      have hpos : (0:ℝ)< ((2:ℝ)⁻¹)^(t+1):=by positivity
      linarith
     have h2_pos : (0:ℝ)< (2:ℝ):=by norm_num
     have h2r₀_ge1 : (1:ℝ)≤ ((2^r₀:ℕ):ℝ):=by exact_mod_cast Nat.one_le_pow r₀ 2 (by norm_num)
     have h2r₀_pos : (0:ℝ)< ((2^r₀:ℕ):ℝ):=by linarith
     have hnot_far : ¬ (2*r₀+2≤ r₁):=by
      intro hfar
      have h4M2 : 4*(2^r₀)^2≤ 2^r₁:=by
       have : 4*(2^r₀)^2=2^(2*r₀+2):=by ring
       rw [this];exact Nat.pow_le_pow_right (by norm_num) hfar
      have hrep:=far_rep (2^r₀) (2^r₁) hM_ge h4M2 (P r₀) (P r₁) (hP2M r₀) (hP2M r₁) (hgood r₀ r₁ hlt)
      have hlhs : (2:ℝ)^(-4*((t+1:ℕ):ℝ))< δ r₀*(δ r₁)^((5:ℝ)/2):=by
       have h1 : ((2:ℝ)^(-((t+1:ℕ):ℝ)))^((5:ℝ)/2)< (δ r₁)^((5:ℝ)/2) :=
        Real.rpow_lt_rpow (rpnn h2_pos.le _) hδ1 (by norm_num)
       have hprod : (2:ℝ)^(-((t+1:ℕ):ℝ))*((2:ℝ)^(-((t+1:ℕ):ℝ)))^((5:ℝ)/2) <
         δ r₀*(δ r₁)^((5:ℝ)/2) :=
        mul_lt_mul'' hδ0 h1 (rpnn h2_pos.le _) (rpnn (rpnn h2_pos.le _) _)
       have hexp : (2:ℝ)^(-4*((t+1:ℕ):ℝ)) ≤
         (2:ℝ)^(-((t+1:ℕ):ℝ))*((2:ℝ)^(-((t+1:ℕ):ℝ)))^((5:ℝ)/2):=by
        rw [← rpow_mul h2_pos.le,← rpow_add h2_pos]
        exact rplex (by norm_num) (by linarith [show (0:ℝ)≤ ((t+1:ℕ):ℝ) by positivity])
       exact lt_of_le_of_lt hexp hprod
      have hrhs : fRpC*log ((2^r₀:ℕ):ℝ)/((2^r₀:ℕ):ℝ)^((3:ℝ)/4) ≤
        (2:ℝ)^(-4*((t+1:ℕ):ℝ)):=by
       have hlog:=rlog_rp h2r₀_ge1 (by norm_num : (0:ℝ)< 1/4)
       have hdiv : log ((2^r₀:ℕ):ℝ)/((2^r₀:ℕ):ℝ)^((3:ℝ)/4) ≤
         4*(2:ℝ)^(-(r₀:ℝ)/2):=by
        calc log ((2^r₀:ℕ):ℝ)/((2^r₀:ℕ):ℝ)^((3:ℝ)/4)
            ≤ (((2^r₀:ℕ):ℝ)^((1:ℝ)/4)/(1/4))/((2^r₀:ℕ):ℝ)^((3:ℝ)/4) :=
              dldr hlog (rpnn h2r₀_pos.le _)
          _ = 4*(((2^r₀:ℕ):ℝ)^((1:ℝ)/4)/((2^r₀:ℕ):ℝ)^((3:ℝ)/4)):=by ring
          _ = 4*(2:ℝ)^(-(r₀:ℝ)/2):=by
              congr 1;rw [← rpow_sub h2r₀_pos,h2pow,← rpow_mul h2_pos.le]
              congr 1;ring
       have hr₀_ge : 8*(t+1)+2*C_far≤ r₀:=le_trans (le_max_left _ _) hr₀_gt.le
       have hr₀R : 8*((t+1:ℕ):ℝ)+2*(C_far:ℝ)≤ (r₀:ℝ):=by exact_mod_cast hr₀_ge
       calc fRpC*log ((2^r₀:ℕ):ℝ)/((2^r₀:ℕ):ℝ)^((3:ℝ)/4)
           = fRpC*(log ((2^r₀:ℕ):ℝ)/((2^r₀:ℕ):ℝ)^((3:ℝ)/4)):=by ring
         _ ≤ fRpC*(4*(2:ℝ)^(-(r₀:ℝ)/2)) :=
             mlml hdiv fRpC_pos.le
         _ = (4*fRpC)*(2:ℝ)^(-(r₀:ℝ)/2):=by ring
         _ ≤ (2:ℝ)^(C_far:ℝ)*(2:ℝ)^(-(r₀:ℝ)/2) :=
             mlmr hCfar_ge (rpnn h2_pos.le _)
         _ = (2:ℝ)^((C_far:ℝ)+-(r₀:ℝ)/2):=(rpow_add h2_pos _ _).symm
         _ ≤ (2:ℝ)^(-4*((t+1:ℕ):ℝ)) :=
             rplex (by norm_num) (by linarith)
      dsimp only [δ] at hlhs;linarith
     have hnot_med : ¬ (101*r₀≤ 100*r₁):=by
      intro hmed
      have hmed_hi : 2^r₁≤ 4*(2^r₀)^2:=by
       have : 4*(2^r₀)^2=2^(2*r₀+2):=by ring
       rw [this];exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have hmed_lo : ((2^r₀:ℕ):ℝ)^((101:ℝ)/100)≤ ((2^r₁:ℕ):ℝ):=by
       rw [h2pow r₀,h2pow r₁,← rpow_mul h2_pos.le]
       refine rplex (by norm_num) ?_
       have h1 : (101:ℝ)*(r₀:ℝ)≤ 100*(r₁:ℝ):=by exact_mod_cast hmed
       linarith
      have hrep:=med_rep (2^r₀) (2^r₁) hM_ge hmed_lo hmed_hi (P r₀) (P r₁) (hP2M r₀) (hP2M r₁) (hgood r₀ r₁ hlt)
      have hlhs : (2:ℝ)^(-2*((t+1:ℕ):ℝ))< δ r₀*δ r₁:=by
       have hprod:=mul_lt_mul'' hδ0 hδ1 (rpnn h2_pos.le _) (rpnn h2_pos.le _)
       have hexp : (2:ℝ)^(-2*((t+1:ℕ):ℝ))=(2:ℝ)^(-((t+1:ℕ):ℝ))*(2:ℝ)^(-((t+1:ℕ):ℝ)):=by rw [← rpow_add h2_pos];congr 1;ring
       linarith
      have hrhs : 144*(log ((2^r₀:ℕ):ℝ))^2*((2^r₀:ℕ):ℝ)^(-(1:ℝ)/100) ≤
        (2:ℝ)^(-2*((t+1:ℕ):ℝ)):=by
       have hlog:=rlog_rp h2r₀_ge1 (by norm_num : (0:ℝ)< 1/400)
       have hlog2 : (log ((2^r₀:ℕ):ℝ))^2≤ 160000*((2^r₀:ℕ):ℝ)^((1:ℝ)/200):=by
        have hsq:=plpl (log_nonneg h2r₀_ge1) hlog 2
        calc (log ((2^r₀:ℕ):ℝ))^2
            ≤ (((2^r₀:ℕ):ℝ)^((1:ℝ)/400)/(1/400))^2:=hsq
          _ = 160000*(((2^r₀:ℕ):ℝ)^((1:ℝ)/400))^(2:ℕ):=by ring
          _ = 160000*((2^r₀:ℕ):ℝ)^((1:ℝ)/200):=by congr 1;rw [← rpow_natCast,← rpow_mul h2r₀_pos.le];norm_num
       have hr₀_ge : 400*(t+1)+5000≤ r₀:=le_trans (le_max_right _ _) hr₀_gt.le
       have hr₀R : 400*((t+1:ℕ):ℝ)+5000≤ (r₀:ℝ):=by exact_mod_cast hr₀_ge
       calc 144*(log ((2^r₀:ℕ):ℝ))^2*((2^r₀:ℕ):ℝ)^(-(1:ℝ)/100)
           ≤ 144*(160000*((2^r₀:ℕ):ℝ)^((1:ℝ)/200))*((2^r₀:ℕ):ℝ)^(-(1:ℝ)/100) :=
             mlmr (mlml hlog2 (by norm_num)) (rpnn h2r₀_pos.le _)
         _ = 23040000*(((2^r₀:ℕ):ℝ)^((1:ℝ)/200)*((2^r₀:ℕ):ℝ)^(-(1:ℝ)/100)):=by ring
         _ = 23040000*(2:ℝ)^(-(r₀:ℝ)/200):=by congr 1;rw [← rpow_add h2r₀_pos,h2pow,← rpow_mul h2_pos.le];congr 1;ring
         _ ≤ (2:ℝ)^(25:ℝ)*(2:ℝ)^(-(r₀:ℝ)/200) :=
             mlmr (by norm_num) (rpnn h2_pos.le _)
         _ = (2:ℝ)^((25:ℝ)+-(r₀:ℝ)/200):=(rpow_add h2_pos _ _).symm
         _ ≤ (2:ℝ)^(-2*((t+1:ℕ):ℝ)) :=
             rplex (by norm_num) (by linarith)
      dsimp only [δ] at hlhs;linarith
     have hgap : r₁ - r₀< 360*(t+1)+120*C_near+6:=by
      by_contra hge;push Not at hge
      set K:=2^(r₁ - r₀)
      have hK64 : 64≤ K:=by
       have : 2^6≤ 2^(r₁ - r₀):=Nat.pow_le_pow_right (by norm_num) (by omega)
       simpa using this
      have hKM : K*2^r₀=2^r₁:=by dsimp only [K];rw [← pow_add,Nat.sub_add_cancel hlt.le]
      have hK_hi : (K:ℝ)≤ ((2^r₀:ℕ):ℝ)^((1:ℝ)/100):=by
       dsimp only [K];rw [h2pow (r₁ - r₀),h2pow r₀,← rpow_mul h2_pos.le]
       refine rplex (by norm_num) ?_
       have h1 : 100*(r₁ - r₀)≤ r₀:=by omega
       have h2 : (100:ℝ)*((r₁ - r₀:ℕ):ℝ)≤ (r₀:ℝ):=by exact_mod_cast h1
       linarith
      have hQ : P r₁⊆(Icc (K*2^r₀) (2*(K*2^r₀))).filter zzB:=by rw [hKM];exact hP2M r₁
      have hrep:=near_rep K (2^r₀) hK64 hM_ge hK_hi (P r₀) (P r₁) (hP2M r₀) hQ (hgood r₀ r₁ hlt)
      rw [hKM] at hrep
      have hlhs : (2:ℝ)^(-3*((t+1:ℕ):ℝ))< δ r₀*(δ r₁)^2:=by
       have hsq : ((2:ℝ)^(-((t+1:ℕ):ℝ)))^2< (δ r₁)^2 :=
        pow_lt_pow_left₀ hδ1 (rpnn h2_pos.le _) (by norm_num)
       have hprod:=mul_lt_mul'' hδ0 hsq (rpnn h2_pos.le _) (sq_nonneg _)
       have hexp : (2:ℝ)^(-3*((t+1:ℕ):ℝ)) =
         (2:ℝ)^(-((t+1:ℕ):ℝ))*((2:ℝ)^(-((t+1:ℕ):ℝ)))^2:=by
        rw [← rpow_natCast,← rpow_mul h2_pos.le,← rpow_add h2_pos];congr 1;push_cast;ring
       linarith
      have hrhs : nRpC*(K:ℝ)^(-(1:ℝ)/120)≤ (2:ℝ)^(-3*((t+1:ℕ):ℝ)):=by
       have hgapR : 360*((t+1:ℕ):ℝ)+120*(C_near:ℝ)≤ ((r₁ - r₀:ℕ):ℝ):=by exact_mod_cast (by omega : 360*(t+1)+120*C_near≤ r₁ - r₀)
       calc nRpC*(K:ℝ)^(-(1:ℝ)/120)
           = nRpC*(2:ℝ)^(-((r₁ - r₀:ℕ):ℝ)/120):=by dsimp only [K];rw [h2pow,← rpow_mul h2_pos.le];congr 2;ring
         _ ≤ (2:ℝ)^(C_near:ℝ)*(2:ℝ)^(-((r₁ - r₀:ℕ):ℝ)/120) :=
             mlmr hCnear_ge (rpnn h2_pos.le _)
         _ = (2:ℝ)^((C_near:ℝ)+-((r₁ - r₀:ℕ):ℝ)/120):=(rpow_add h2_pos _ _).symm
         _ ≤ (2:ℝ)^(-3*((t+1:ℕ):ℝ)) :=
             rplex (by norm_num) (by linarith)
      dsimp only [δ] at hlhs;linarith
     omega
    ·
     have heq : r₀=r₁:=le_antisymm (min'_le J_hi r₁ hr₁_mem) (not_lt.mp hlt)
     omega
   · rw [not_nonempty_iff_eq_empty.mp hne,card_empty];omega
  have hA_le : A_cut≤ (408+2*C_far+5000)*(t+1):=by
   have ht1 : 1≤ t+1:=Nat.succ_pos t
   have h1 : 8*(t+1)+2*C_far≤ (408+2*C_far+5000)*(t+1) :=
    (Nat.add_le_add_left (Nat.le_mul_of_pos_right (2*C_far) ht1) (8*(t+1))).trans
     (by rw [← Nat.add_mul];exact Nat.mul_le_mul_right (t+1) (Nat.le_trans (Nat.add_le_add_right (by norm_num : 8≤ 408) _) (Nat.le_add_right _ _)))
   have h2 : 400*(t+1)+5000≤ (408+2*C_far+5000)*(t+1) :=
    (Nat.add_le_add_left (Nat.le_mul_of_pos_right 5000 ht1) (400*(t+1))).trans
     (by rw [← Nat.add_mul];exact Nat.mul_le_mul_right (t+1) (Nat.add_le_add_right (Nat.le_trans (by norm_num : 400≤ 408) (Nat.le_add_right _ _)) 5000))
   exact max_le h1 h2
  have hhi2 : 360*(t+1)+120*C_near+7≤ (360+120*C_near+7)*(t+1):=by
   have ht1 : 1≤ t+1:=Nat.succ_pos t
   calc 360*(t+1)+120*C_near+7
       = 360*(t+1)+(120*C_near+7):=by rw [Nat.add_assoc]
     _ ≤ 360*(t+1)+(120*C_near+7)*(t+1):=Nat.add_le_add_left (Nat.le_mul_of_pos_right _ ht1) _
     _ = (360+120*C_near+7)*(t+1):=by ring
  have hsum : (J t).card≤ (408+2*C_far+5000+1+360+120*C_near+7)*(t+1):=by
   calc (J t).card=J_lo.card+J_hi.card:=hsplit
     _ ≤ (A_cut+1)+(360*(t+1)+120*C_near+7):=Nat.add_le_add hlo_card hhi_card
     _ ≤ ((408+2*C_far+5000)*(t+1)+1*(t+1))+(360+120*C_near+7)*(t+1) :=
         Nat.add_le_add (Nat.add_le_add hA_le (by omega : 1≤ 1*(t+1))) hhi2
     _ = (408+2*C_far+5000+1+360+120*C_near+7)*(t+1):=by ring
  have hbkt_eq : 408+2*C_far+5000+1+360+120*C_near+7=pBkC:=by unfold pBkC;dsimp only [C_far,C_near];ring
  rwa [hbkt_eq] at hsum
 have hexT : ∀ r∈(Icc pR0 R).filter (fun r=>0< δ r),
   ∃ t : ℕ,320*((2:ℝ)⁻¹)^(t+1)< δ r:=fun r hr=>by
  have hpos : 0< δ r:=(mem_filter.mp hr).2
  obtain ⟨t,ht⟩:=exists_pow_lt_of_lt_one (show (0:ℝ)< δ r/320 by positivity) (by norm_num : (2:ℝ)⁻¹< 1)
  refine ⟨t,?_⟩
  have hpow : ((2:ℝ)⁻¹)^(t+1)≤ ((2:ℝ)⁻¹)^t:=by rw [pow_succ];nlinarith [pnn (by norm_num : (0:ℝ)≤ (2:ℝ)⁻¹) t]
  have hlt : ((2:ℝ)⁻¹)^(t+1)< δ r/320:=lt_of_le_of_lt hpow ht
  linarith
 choose tr htr using hexT
 set T:ℕ:= ((Icc pR0 R).filter (fun r=>0< δ r)).attach.sup (fun r=>tr r.1 r.2)
 have hcover : (Icc pR0 R).filter (fun r=>0< δ r)⊆(range (T+1)).biUnion J:=by
  intro r hr
  have hrI:=(mem_filter.mp hr).1
  have hltT : 320*((2:ℝ)⁻¹)^(T+1)< δ r:=by
   have hleT : tr r hr≤ T:=le_sup
    (f:=fun x : {x // x∈(Icc pR0 R).filter (fun r=>0< δ r)}=>tr x.1 x.2)
    (mem_attach _ ⟨r,hr⟩)
   have hpow : ((2:ℝ)⁻¹)^(T+1)≤ ((2:ℝ)⁻¹)^(tr r hr+1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
   linarith [htr r hr]
  have hex : ∃ t : ℕ,320*((2:ℝ)⁻¹)^(t+1)< δ r:=⟨T,hltT⟩
  classical
  set t0:=Nat.find hex
  have ht0_lt : 320*((2:ℝ)⁻¹)^(t0+1)< δ r:=Nat.find_spec hex
  have ht0_le_T : t0≤ T:=Nat.find_min' hex hltT
  have ht0_hi : δ r≤ 320*((2:ℝ)⁻¹)^t0:=by
   cases ht0 : t0 with
   | zero=>simpa using hδ_le r hrI
   | succ k =>
    have hnot:=Nat.find_min hex (show k< t0 by omega)
    push Not at hnot;exact hnot
  exact mem_biUnion.mpr ⟨t0,mem_range.mpr (by omega),mem_filter.mpr ⟨hrI,ht0_lt,ht0_hi⟩⟩
 have hbiU_le : ∀ (S : Finset ℕ),∑ r∈S.biUnion J,δ r≤ ∑ t∈S,∑ r∈J t,δ r:=by
  intro S
  induction S using Finset.induction_on with
  | empty=>simp
  | @insert t s ht ih =>
   rw [Finset.biUnion_insert,sum_insert ht]
   have hu:=sum_union_inter (s₁:=J t) (s₂:=s.biUnion J) (f:=δ)
   have hi : 0≤ ∑ r∈J t ∩ s.biUnion J,δ r :=
    snn fun r hr=>hδ_nn r (mem_filter.mp (mem_inter.mp hr).1).1
   linarith
 have hsum_pos : ∑ r∈Icc pR0 R,δ r =
   ∑ r∈(Icc pR0 R).filter (fun r=>0< δ r),δ r:=by
  symm
  refine sum_subset (filter_subset _ _) fun r hr hnot=>?_
  have hle0 : δ r≤ 0:=not_lt.mp (fun h=>hnot (mem_filter.mpr ⟨hr,h⟩))
  exact le_antisymm hle0 (hδ_nn r hr)
 calc ∑ r∈Icc pR0 R,δ r
     = ∑ r∈(Icc pR0 R).filter (fun r=>0< δ r),δ r:=hsum_pos
   _ ≤ ∑ r∈(range (T+1)).biUnion J,δ r :=
       slss hcover fun r hr _=>by
         obtain ⟨t,_,hrt⟩:=mem_biUnion.mp hr
         exact hδ_nn r (mem_filter.mp hrt).1
   _ ≤ ∑ t∈range (T+1),∑ r∈J t,δ r:=hbiU_le (range (T+1))
   _ ≤ ∑ t∈range (T+1),((J t).card:ℝ)*(320*((2:ℝ)⁻¹)^t) :=
       sls fun t _=>(sls fun r hr=>(mem_filter.mp hr).2.2).trans_eq
         (by rw [sum_const,nsmul_eq_mul])
   _ ≤ ∑ t∈range (T+1),((pBkC:ℝ)*((t+1:ℕ):ℝ))*(320*((2:ℝ)⁻¹)^t) :=
       sls fun t _=>mlmr (by exact_mod_cast hJ_card t) (by positivity)
   _ = 320*(pBkC:ℝ)*∑ t∈range (T+1),((t+1:ℕ):ℝ)*((2:ℝ)⁻¹)^t:=by rw [mul_sum];refine scong rfl fun _ _=>by ring
   _ ≤ 320*(pBkC:ℝ)*4 :=
       mlml (sum_succ_mul_inv_two_pow_le (T+1)) (by positivity)
   _ = pChC:=by unfold pChC;ring
def lpf (a:ℕ):ℕ:=
 if h : a.primeFactors.Nonempty then a.primeFactors.max' h else 0
lemma lpf_mem_primeFactors {a : ℕ} (ha : 2≤ a) : lpf a∈a.primeFactors:=by
 have hne : a.primeFactors.Nonempty:=Nat.nonempty_primeFactors.mpr (by omega)
 simp only [lpf,dif_pos hne]
 exact max'_mem _ hne
lemma le_lpf_of_mem_primeFactors {a q : ℕ} (hq : q∈a.primeFactors) : q≤ lpf a:=by
 have hne : a.primeFactors.Nonempty:=⟨q,hq⟩
 simp only [lpf,dif_pos hne]
 exact Finset.le_max' _ q hq
lemma sum_inv_le_euler_prod (P : Finset ℕ) (hP : ∀ p∈P,p.Prime)
  (S : Finset ℕ) (hS : ∀ n∈S,0< n∧∀ p∈n.primeFactors,p∈P) :
  ∑ n∈S,(1:ℝ)/(n:ℝ)≤ ∏ p∈P,(1 - (1:ℝ)/(p:ℝ))⁻¹:=by
 set E:=S.sup id
 have hS_exp : ∀ n∈S,0< n∧(∀ p∈n.primeFactors,p∈P)∧(∀ p∈P,n.factorization p≤ E):=fun n hn=>by
  refine ⟨(hS n hn).1,(hS n hn).2,fun p hp=>?_⟩
  have hprime:=hP p hp
  have hdvd : p^n.factorization p ∣ n:=Nat.ordProj_dvd n p
  have hle1 : p^n.factorization p≤ n:=Nat.le_of_dvd (hS n hn).1 hdvd
  have hle2 : n.factorization p≤ 2^n.factorization p:=Nat.lt_two_pow_self.le
  have hle3 : 2^n.factorization p≤ p^n.factorization p:=Nat.pow_le_pow_left hprime.two_le _
  have hle4 : n≤ E:=le_sup (f:=id) hn
  omega
 have h1:=sum_le_euler_prod P hP E (fun n=>(1:ℝ)/(n:ℝ))
  (fun _=>by positivity) (by norm_num)
  (fun a b _=>by push_cast;rw [one_div_mul_one_div]) S hS_exp
 refine h1.trans (prod_le_prod (fun _ _=>snn fun _ _=>by positivity) fun p hp=>?_)
 have hp2 : (2:ℝ)≤ (p:ℝ):=by exact_mod_cast (hP p hp).two_le
 have hq0 : (0:ℝ)≤ (1:ℝ)/(p:ℝ):=by positivity
 have hq1 : (1:ℝ)/(p:ℝ)≤ 1/2:=odle (by norm_num) hp2
 have hgeom : ∀ m : ℕ,(1 - (1:ℝ)/(p:ℝ))*∑ e∈range m,((1:ℝ)/(p:ℝ))^e =
   1 - ((1:ℝ)/(p:ℝ))^m:=by
  intro m;induction m with
  | zero=>simp
  | succ k ih=>rw [sum_range_succ,mul_add,ih,pow_succ];ring
 have heq : ∑ e∈range (E+1),(1:ℝ)/((p^e:ℕ):ℝ) =
   ∑ e∈range (E+1),((1:ℝ)/(p:ℝ))^e :=
  scong rfl fun e _=>by rw [Nat.cast_pow,one_div_pow]
 rw [heq]
 have hpos : 0< 1 - (1:ℝ)/(p:ℝ):=by linarith
 rw [← mul_le_mul_iff_of_pos_left hpos,hgeom (E+1),mul_inv_cancel₀ hpos.ne']
 linarith [pnn hq0 (E+1)]
lemma gsf_le (A : Set ℕ) (hA : Erdos12.IsGood A) (F_sf : Finset ℕ)
  (hFA : (F_sf : Set ℕ)⊆A)
  (hFsf : ∀ a∈F_sf,2≤ a∧2^pR0≤ lpf a∧¬ (lpf a)^2 ∣ a) :
  ∑ a∈F_sf,(1:ℝ)/(a:ℝ)≤ 2*exp 11*(2*pChC+320*640^2):=by
 set P_all : Finset ℕ:=F_sf.biUnion Nat.primeFactors
 set E:ℕ:= F_sf.sup id+1
 set R:ℕ:= zzC 2 (F_sf.sup id)+1
 have hP_all_prime : ∀ q∈P_all,q.Prime:=fun q hq=>by
  obtain ⟨_,_,hqp⟩:=mem_biUnion.mp hq
  exact zzE hqp
 let Ω:=P_all→Fin (E+1)
 let wQ : ℕ→Fin (E+1)→ℝ:=fun q k =>
  if (k:ℕ)< E then (1 - (1:ℝ)/(q:ℝ))*((1:ℝ)/(q:ℝ))^(k:ℕ)
  else ((1:ℝ)/(q:ℝ))^E
 have hwQ_nn : ∀ q : P_all,∀ k : Fin (E+1),0≤ wQ q.1 k:=fun q k=>by
  have hq2 : (2:ℝ)≤ (q.1:ℝ):=by exact_mod_cast (hP_all_prime q.1 q.2).two_le
  have h1 : (1:ℝ)/(q.1:ℝ)≤ 1/2:=odle (by norm_num) hq2
  dsimp only [wQ];split_ifs
  · exact mnn (by linarith) (by positivity)
  · positivity
 have hwQ_sum1 : ∀ q : P_all,∑ k : Fin (E+1),wQ q.1 k=1:=fun q=>by
  rw [Fin.sum_univ_castSucc]
  have hlast : wQ q.1 (Fin.last E)=((1:ℝ)/(q.1:ℝ))^E:=by simp [wQ]
  rw [hlast]
  have hhead : ∑ k : Fin E,wQ q.1 k.castSucc=∑ k∈range E,(((1:ℝ)/(q.1:ℝ))^k - ((1:ℝ)/(q.1:ℝ))^(k+1)):=by
   rw [← Fin.sum_univ_eq_sum_range]
   refine scong rfl fun k _=>?_
   simp only [wQ,Fin.val_castSucc,if_pos k.isLt,pow_succ];ring
  have htel : ∀ m : ℕ,∑ k∈range m,(((1:ℝ)/(q.1:ℝ))^k - ((1:ℝ)/(q.1:ℝ))^(k+1)) =
    1 - ((1:ℝ)/(q.1:ℝ))^m:=by
   intro m;induction m with
   | zero=>simp
   | succ j ih=>rw [sum_range_succ,ih];ring
  rw [hhead,htel E];ring
 have hwQ_sum_ge1 : ∀ q : P_all,∑ k : Fin (E+1),(if 1≤ (k:ℕ) then wQ q.1 k else 0)=(1:ℝ)/(q.1:ℝ):=fun q=>by
  have h0 : wQ q.1 0=1 - (1:ℝ)/(q.1:ℝ):=by
   have hEpos : 0< E:=Nat.succ_pos _
   simp [wQ,hEpos]
  have htot:=hwQ_sum1 q
  rw [← add_sum_erase _ _ (mem_univ (0 : Fin (E+1))),h0] at htot
  have heq : ∑ k : Fin (E+1),(if 1≤ (k:ℕ) then wQ q.1 k else 0) =
    ∑ k∈Finset.univ.erase (0 : Fin (E+1)),wQ q.1 k:=by
   rw [← sum_filter]
   refine scong ?_ fun _ _=>rfl
   ext k
   simp only [mem_filter,mem_univ,true_and,mem_erase,and_true,ne_eq,Fin.ext_iff]
   exact Nat.one_le_iff_ne_zero
  rw [heq];linarith
 let μ : Ω→ℝ:=fun ω=>∏ q : P_all,wQ q.1 (ω q)
 have hμ_nn : ∀ ω : Ω,0≤ μ ω:=fun ω=>pnnf fun q _=>hwQ_nn q (ω q)
 have hμ_sum1 : ∑ ω : Ω,μ ω=1:=by
  have h:=(Fintype.prod_sum (fun (q : P_all) (k : Fin (E+1))=>wQ q.1 k)).symm
  simpa only [μ,hwQ_sum1,prod_const_one] using h
 let D_lt : Ω→ℕ→ℕ:=fun ω B=>∏ q∈P_all.attach.filter (fun q=>q.1< B),q.1^(ω q:ℕ)
 have hD_pos : ∀ ω B,0< D_lt ω B:=fun ω B =>
  prod_pos fun q _=>pow_pos (hP_all_prime q.1 q.2).pos _
 have hmarg_a : ∀ a∈F_sf,
   (1:ℝ)/(a:ℝ) ≤
    2*exp 11*(log ((2^(zzC 2 (lpf a)):ℕ):ℝ)/((2^(zzC 2 (lpf a)):ℕ):ℝ)) *
     ∑ ω : Ω,(if D_lt ω (lpf a)=a/lpf a then μ ω else 0):=by
  intro a ha
  have ⟨ha2,hpR0,hnsq⟩:=hFsf a ha
  set p:=lpf a
  set d:=a/p
  set r:=zzC 2 p
  have hp_mem : p∈a.primeFactors:=lpf_mem_primeFactors ha2
  have hp_prime : p.Prime:=zzE hp_mem
  have hp_dvd : p ∣ a:=Nat.dvd_of_mem_primeFactors hp_mem
  have ha_eq : d*p=a:=Nat.div_mul_cancel hp_dvd
  have hd_pos : 0< d:=Nat.div_pos (Nat.le_of_dvd (by omega) hp_dvd) hp_prime.pos
  have hndvd_pd : ¬ p ∣ d:=fun hdvd=>hnsq (by rw [← ha_eq,sq];exact mul_dvd_mul_right hdvd p)
  have hd_pf : ∀ q∈d.primeFactors,q∈P_all∧q< p:=fun q hq=>by
   have hqp:=zzE hq
   have hqdvd : q ∣ a:=(Nat.dvd_of_mem_primeFactors hq).trans (by rw [← ha_eq];exact dvd_mul_right d p)
   have hqa : q∈a.primeFactors:=Nat.mem_primeFactors.mpr ⟨hqp,hqdvd,by omega⟩
   have hqP : q∈P_all:=mem_biUnion.mpr ⟨a,ha,hqa⟩
   have hqle : q≤ p:=le_lpf_of_mem_primeFactors hqa
   have hqne : q≠p:=fun heq=>hndvd_pd (heq ▸ Nat.dvd_of_mem_primeFactors hq)
   exact ⟨hqP,by omega⟩
  have hd_exp_lt : ∀ q : P_all,d.factorization q.1< E:=fun q=>by
   have hqp:=hP_all_prime q.1 q.2
   have h1 : q.1^d.factorization q.1≤ d:=Nat.le_of_dvd hd_pos (Nat.ordProj_dvd d q.1)
   have h2 : d.factorization q.1< 2^d.factorization q.1:=Nat.lt_two_pow_self
   have h3 : 2^d.factorization q.1≤ q.1^d.factorization q.1:=Nat.pow_le_pow_left hqp.two_le _
   have h4 : d≤ a:=Nat.div_le_self a p
   have h5 : a≤ F_sf.sup id:=le_sup (f:=id) ha
   dsimp only [E];omega
  let f_a : P_all→Fin (E+1)→ℝ:=fun q k =>
   if q.1< p then (if (k:ℕ)=d.factorization q.1 then wQ q.1 k else 0) else wQ q.1 k
  have hprod_eq : ∀ ω : Ω,∏ q : P_all,f_a q (ω q)≤ if D_lt ω p=d then μ ω else 0:=fun ω=>by
   by_cases hev : ∀ q : P_all,q.1< p→(ω q:ℕ)=d.factorization q.1
   ·
    have hD_eq : D_lt ω p=d:=by
     have h1 : D_lt ω p=∏ q∈P_all.filter (·< p),q^d.factorization q:=by
      dsimp only [D_lt]
      rw [pcong rfl fun q hq=>by rw [hev q (mem_filter.mp hq).2]]
      refine prod_bij (fun q _=>q.1)
       (fun q hq=>mem_filter.mpr ⟨q.2,(mem_filter.mp hq).2⟩)
       (fun q₁ _ q₂ _ h=>Subtype.ext h)
       (fun q hq=>⟨⟨q,(mem_filter.mp hq).1⟩,mem_filter.mpr ⟨mem_attach _ _,(mem_filter.mp hq).2⟩,rfl⟩)
       (fun _ _=>rfl)
     rw [h1]
     have hsub : d.primeFactors⊆P_all.filter (·< p):=fun q hq =>
      mem_filter.mpr (hd_pf q hq)
     have h2 : ∏ q∈P_all.filter (·< p),q^d.factorization q =
       ∏ q∈d.primeFactors,q^d.factorization q:=by
      symm
      refine prod_subset hsub fun q _ hnot=>?_
      have h0 : d.factorization q=0:=Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hnot)
      rw [h0,pow_zero]
     rw [h2]
     exact Nat.prod_factorization_pow_eq_self hd_pos.ne'
    rw [if_pos hD_eq]
    refine prod_le_prod (fun q _=>by dsimp only [f_a];split_ifs <;> first | exact hwQ_nn q (ω q) | exact le_refl 0) fun q _=>?_
    dsimp only [f_a];split_ifs <;> first | exact le_rfl | exact hwQ_nn q (ω q)
   ·
    push Not at hev
    obtain ⟨q0,hq0_lt,hq0_ne⟩:=hev
    have hzero : ∏ q : P_all,f_a q (ω q)=0 :=
     prod_eq_zero (mem_univ q0) (by simp [f_a,hq0_lt,hq0_ne])
    rw [hzero];split_ifs;exact hμ_nn ω;exact le_refl 0
  have hsum_fa : ∑ ω : Ω,∏ q : P_all,f_a q (ω q) =
    (∏ q∈P_all.filter (·< p),(1 - (1:ℝ)/(q:ℝ)))*((1:ℝ)/(d:ℝ)):=by
   rw [← Fintype.prod_sum]
   have hterm : ∀ q : P_all,∑ k : Fin (E+1),f_a q k =
     if q.1< p then (1 - (1:ℝ)/(q.1:ℝ))*((1:ℝ)/(q.1:ℝ))^d.factorization q.1 else 1:=fun q=>by
    by_cases hlt : q.1< p
    ·
     simp only [f_a,if_pos hlt]
     let k0 : Fin (E+1):=⟨d.factorization q.1,Nat.lt_succ_of_lt (hd_exp_lt q)⟩
     rw [sum_eq_single k0]
     · simp [k0,wQ,hd_exp_lt q]
     · intro k _ hne;rw [if_neg (fun h=>hne (Fin.ext h))]
     · intro h;exact absurd (mem_univ k0) h
    · simp only [f_a,if_neg hlt];exact hwQ_sum1 q
   rw [pcong rfl fun q _=>hterm q,← prod_filter]
   have hbij : ∏ q∈Finset.univ.filter (fun q : P_all=>q.1< p),
      (1 - (1:ℝ)/(q.1:ℝ))*((1:ℝ)/(q.1:ℝ))^d.factorization q.1 =
     ∏ q∈P_all.filter (·< p),(1 - (1:ℝ)/(q:ℝ))*((1:ℝ)/(q:ℝ))^d.factorization q :=
    prod_bij (fun q _=>q.1)
     (fun q hq=>mem_filter.mpr ⟨q.2,(mem_filter.mp hq).2⟩)
     (fun q₁ _ q₂ _ h=>Subtype.ext h)
     (fun q hq=>⟨⟨q,(mem_filter.mp hq).1⟩,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hq).2⟩,rfl⟩)
     (fun _ _=>rfl)
   rw [hbij,prod_mul_distrib]
   congr 1
   have hsub : d.primeFactors⊆P_all.filter (·< p):=fun q hq=>mem_filter.mpr (hd_pf q hq)
   have h2 : ∏ q∈P_all.filter (·< p),((1:ℝ)/(q:ℝ))^d.factorization q =
     ∏ q∈d.primeFactors,((1:ℝ)/(q:ℝ))^d.factorization q:=by
    symm
    refine prod_subset hsub fun q _ hnot=>?_
    have h0 : d.factorization q=0:=Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hnot)
    rw [h0,pow_zero]
   rw [h2]
   have h3 : ∏ q∈d.primeFactors,((1:ℝ)/(q:ℝ))^d.factorization q =
     1/((∏ q∈d.primeFactors,q^d.factorization q:ℕ):ℝ):=by
    rw [Nat.cast_prod,one_div,← prod_inv_distrib]
    refine pcong rfl fun q _=>by rw [Nat.cast_pow,one_div,inv_pow]
   have hd_prod : ∏ q∈d.primeFactors,q^d.factorization q=d :=
    Nat.prod_factorization_pow_eq_self hd_pos.ne'
   rw [h3,hd_prod]
  have hmert_lb : 1/(exp 11*log p)≤ ∏ q∈P_all.filter (·< p),(1 - (1:ℝ)/(q:ℝ)):=by
   have hsub : P_all.filter (·< p)⊆(Icc 1 p).filter zzB:=fun q hq=>by
    have h1:=mem_filter.mp hq
    have hqp:=hP_all_prime q h1.1
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hqp.one_le,h1.2.le⟩,hqp⟩
   have hpos : ∀ q∈(Icc 1 p).filter zzB,(0:ℝ)< 1 - (1:ℝ)/(q:ℝ):=fun q hq=>by
    have hq2 : (2:ℝ)≤ (q:ℝ):=by exact_mod_cast (mem_filter.mp hq).2.two_le
    have : (1:ℝ)/(q:ℝ)≤ 1/2:=odle (by norm_num) hq2
    linarith
   have hle1 : ∀ q∈(Icc 1 p).filter zzB,1 - (1:ℝ)/(q:ℝ)≤ 1:=fun q _=>by
    have : (0:ℝ)≤ (1:ℝ)/(q:ℝ):=by positivity
    linarith
   have hprod_ge : ∏ q∈(Icc 1 p).filter zzB,(1 - (1:ℝ)/(q:ℝ)) ≤
     ∏ q∈P_all.filter (·< p),(1 - (1:ℝ)/(q:ℝ)):=by
    rw [← prod_sdiff hsub]
    have hsdiff_le1 : ∏ q∈(Icc 1 p).filter zzB \ P_all.filter (·< p),(1 - (1:ℝ)/(q:ℝ))≤ 1 :=
     prod_le_one (fun q hq=>(hpos q (mem_sdiff.mp hq).1).le)
      (fun q hq=>hle1 q (mem_sdiff.mp hq).1)
    have hnn : 0≤ ∏ q∈P_all.filter (·< p),(1 - (1:ℝ)/(q:ℝ)) :=
     pnnf fun q hq=>(hpos q (hsub hq)).le
    nlinarith
   have hmert:=mert_le p hp_prime.two_le
   have hprod_pos : 0< ∏ q∈(Icc 1 p).filter zzB,(1 - (1:ℝ)/(q:ℝ)) :=
    prod_pos hpos
   have hinv_le : (∏ q∈(Icc 1 p).filter zzB,(1 - (1:ℝ)/(q:ℝ)))⁻¹≤ exp 11*log p:=by rwa [← prod_inv_distrib]
   have h1 : 1/(exp 11*log p)≤ ∏ q∈(Icc 1 p).filter zzB,(1 - (1:ℝ)/(q:ℝ)):=by
    rw [one_div,inv_le_comm₀ (mul_pos (exp_pos 11) (log_pos (by exact_mod_cast hp_prime.one_lt))) hprod_pos]
    exact hinv_le
   exact h1.trans hprod_ge
  have hprob_lb : (1/(exp 11*log p))*(1/(d:ℝ)) ≤
    ∑ ω : Ω,(if D_lt ω p=d then μ ω else 0):=by
   calc (1/(exp 11*log p))*(1/(d:ℝ))
       ≤ (∏ q∈P_all.filter (·< p),(1 - (1:ℝ)/(q:ℝ)))*(1/(d:ℝ)) :=
         mlmr hmert_lb (by positivity)
     _ = ∑ ω : Ω,∏ q : P_all,f_a q (ω q):=hsum_fa.symm
     _ ≤ ∑ ω : Ω,(if D_lt ω p=d then μ ω else 0):=sls fun ω _=>hprod_eq ω
  have hr_ge : pR0≤ r:=Nat.le_log_of_pow_le (by norm_num) hpR0
  have hr1 : 1≤ r:=le_trans (by have:=primeChainR0_ge_two;omega) hr_ge
  have h2r_le_p : 2^r≤ p:=Nat.pow_log_le_self 2 hp_prime.ne_zero
  have hp_lt_2r1 : p< 2^(r+1):=Nat.lt_pow_succ_log_self (by norm_num) p
  have hp_le_sq : p≤ (2^r)^2:=by
   have h1 : 2^(r+1)≤ (2^r)^2:=by
    rw [pow_succ',sq]
    exact Nat.mul_le_mul_right (2^r) (le_trans (by norm_num : 2≤ 2^1) (Nat.pow_le_pow_right (by norm_num) hr1))
   omega
  have h2r_pos : (0:ℝ)< ((2^r:ℕ):ℝ):=by positivity
  have hp_pos : (0:ℝ)< (p:ℝ):=by exact_mod_cast hp_prime.pos
  have hd_posR : (0:ℝ)< (d:ℝ):=by exact_mod_cast hd_pos
  have hlogp_pos : 0< log p:=log_pos (by exact_mod_cast hp_prime.one_lt)
  have hlogp_le : log p≤ 2*log ((2^r:ℕ):ℝ):=by
   calc log p≤ log (((2^r:ℕ):ℝ)^(2:ℕ)) :=
         log_le_log hp_pos (by exact_mod_cast hp_le_sq)
     _ = 2*log ((2^r:ℕ):ℝ):=by rw [log_pow];norm_num
  have hlog_pos : 0< log ((2^r:ℕ):ℝ):=by
   have : (1:ℝ)< ((2^r:ℕ):ℝ):=by
    have hlt : 1< 2^r:=lt_of_lt_of_le (by norm_num : 1< 2^1) (Nat.pow_le_pow_right (by norm_num) hr1)
    exact_mod_cast hlt
   exact log_pos this
  have haR : (a:ℝ)=(d:ℝ)*(p:ℝ):=by exact_mod_cast ha_eq.symm
  have hcomb1 : (1:ℝ)/(a:ℝ) ≤
    2*exp 11*(log ((2^r:ℕ):ℝ)/((2^r:ℕ):ℝ)) *
     ((1/(exp 11*log p))*(1/(d:ℝ))):=by
   rw [haR]
   have h1 : (p:ℝ)⁻¹≤ (((2^r:ℕ):ℝ))⁻¹:=inv_anti₀ h2r_pos (by exact_mod_cast h2r_le_p)
   have h2 : (1:ℝ)≤ 2*log ((2^r:ℕ):ℝ)/log p:=by rw [le_div_iff₀ hlogp_pos];linarith
   have h3 : (1:ℝ)/((d:ℝ)*(p:ℝ))≤ (1/(d:ℝ))*(1/((2^r:ℕ):ℝ)):=by rw [one_div_mul_one_div];exact odle (mul_pos hd_posR h2r_pos) (mlml (by exact_mod_cast h2r_le_p) hd_posR.le)
   have h4:=mlm h2 h3 (by positivity) (by positivity)
   have hexp_ne : exp 11≠0:=(exp_pos 11).ne'
   have heq : (2*log ((2^r:ℕ):ℝ)/log p)*((1/(d:ℝ))*(1/((2^r:ℕ):ℝ))) =
     2*exp 11*(log ((2^r:ℕ):ℝ)/((2^r:ℕ):ℝ)) *
      ((1/(exp 11*log p))*(1/(d:ℝ))):=by
    field_simp [hexp_ne,hlogp_pos.ne',h2r_pos.ne',hd_posR.ne']
   linarith [h4,heq]
  exact hcomb1.trans (mlml hprob_lb (by positivity))
 let Q_r : ℕ→Finset P_all:=fun r=>P_all.attach.filter (fun q=>2^r≤ q.1∧q.1< 2^(r+1))
 let t_r : Ω→ℕ→ℕ:=fun ω r=>((Q_r r).filter (fun q=>1≤ (ω q:ℕ))).card
 let S_r : Ω→ℕ→Finset ℕ:=fun ω r =>
  ((Icc (2^r) (2^(r+1) - 1)).filter zzB).filter (fun p=>D_lt ω p*p∈F_sf)
 let S0 : Ω→ℕ→Finset ℕ:=fun ω r=>(S_r ω r).filter (fun p=>D_lt ω p=D_lt ω (2^r))
 let S1 : Ω→ℕ→Finset ℕ:=fun ω r=>(S_r ω r).filter (fun p=>D_lt ω p=D_lt ω (2^(r+1)))
 let P_star : Ω→ℕ→Finset ℕ:=fun ω r =>
  if r∈Icc pR0 R∧t_r ω r≤ 1 then
   (if (S1 ω r).card≤ (S0 ω r).card then S0 ω r else S1 ω r)
  else ∅
 have hSr_le_2Pstar : ∀ ω : Ω,∀ r∈Icc pR0 R,t_r ω r≤ 1 →
   ((S_r ω r).card:ℝ)≤ 2*((P_star ω r).card:ℝ):=by
  intro ω r hr ht1
  have hsub : S_r ω r⊆S0 ω r ∪ S1 ω r:=by
   intro p hp
   have hp_mem:=mem_filter.mp (mem_filter.mp hp).1
   have hp_bd:=mem_Icc.mp hp_mem.1
   have hp_lt : p< 2^(r+1):=by have : 1≤ 2^(r+1):=Nat.one_le_pow _ 2 (by norm_num);omega
   by_cases hex : ∃ q∈Q_r r,q.1< p∧1≤ (ω q:ℕ)
   ·
    obtain ⟨q0,hq0_Q,hq0_lt,hq0_pos⟩:=hex
    have hD_eq : D_lt ω p=D_lt ω (2^(r+1)):=by
     dsimp only [D_lt]
     refine prod_subset (fun q hq=>mem_filter.mpr ⟨(mem_filter.mp hq).1,lt_trans (mem_filter.mp hq).2 hp_lt⟩) ?_
     intro q hq hnot
     have hq_lt : q.1< 2^(r+1):=(mem_filter.mp hq).2
     have hq_ge_p : p≤ q.1:=not_lt.mp (fun hlt=>hnot (mem_filter.mpr ⟨mem_attach _ _,hlt⟩))
     have hq_Q : q∈Q_r r:=mem_filter.mpr ⟨mem_attach _ _,le_trans hp_bd.1 hq_ge_p,hq_lt⟩
     have hq_ne : q≠q0:=fun heq=>by subst heq;omega
     have hω0 : (ω q:ℕ)=0:=by
      by_contra hne0
      have hge1 : 1≤ (ω q:ℕ):=by omega
      have hpair : ({q0,q} : Finset P_all)⊆(Q_r r).filter (fun x=>1≤ (ω x:ℕ)):=by
       intro x hx;simp only [mem_insert,mem_singleton] at hx
       rcases hx with rfl | rfl
       · exact mem_filter.mpr ⟨hq0_Q,hq0_pos⟩
       · exact mem_filter.mpr ⟨hq_Q,hge1⟩
      have hcard2 : 2≤ t_r ω r:=by
       have h1:=card_le_card hpair
       rw [card_pair (Ne.symm hq_ne)] at h1;exact h1
      omega
     rw [hω0,pow_zero]
    exact mem_union_right _ (mem_filter.mpr ⟨hp,hD_eq⟩)
   ·
    push Not at hex
    have hD_eq : D_lt ω p=D_lt ω (2^r):=by
     dsimp only [D_lt];symm
     refine prod_subset (fun q hq=>mem_filter.mpr ⟨(mem_filter.mp hq).1,lt_of_lt_of_le (mem_filter.mp hq).2 hp_bd.1⟩) ?_
     intro q hq hnot
     have hq_lt : q.1< p:=(mem_filter.mp hq).2
     have hq_ge : 2^r≤ q.1:=not_lt.mp (fun hlt=>hnot (mem_filter.mpr ⟨mem_attach _ _,hlt⟩))
     have hq_Q : q∈Q_r r:=mem_filter.mpr ⟨mem_attach _ _,hq_ge,lt_trans hq_lt hp_lt⟩
     have hlt1:=hex q hq_Q hq_lt
     have hω0 : (ω q:ℕ)=0:=by omega
     rw [hω0,pow_zero]
    exact mem_union_left _ (mem_filter.mpr ⟨hp,hD_eq⟩)
  have hcard : (S_r ω r).card≤ 2*(P_star ω r).card:=by
   have hu:=(card_le_card hsub).trans (card_union_le _ _)
   dsimp only [P_star]
   rw [if_pos ⟨hr,ht1⟩]
   split_ifs <;> omega
  exact_mod_cast hcard
 have hPstar_chain : ∀ ω : Ω,
   ∑ r∈Icc pR0 R,
    ((P_star ω r).card:ℝ)*log ((2^r:ℕ):ℝ)/((2^r:ℕ):ℝ)≤ pChC:=by
  intro ω
  refine pc_bd (P_star ω) ?_ ?_ R
  ·
   intro r p hp
   dsimp only [P_star] at hp
   split_ifs at hp with h1 h2
   · exact (mem_filter.mp (mem_filter.mp hp).1).1
   · exact (mem_filter.mp (mem_filter.mp hp).1).1
   · exact absurd hp (notMem_empty p)
  ·
   intro r s hrs p hp q₁ hq₁ q₂ hq₂ hdvd
   have hget : ∀ k x,x∈P_star ω k →
     ∃ B : ℕ,(B=2^k∨B=2^(k+1))∧x∈Icc (2^k) (2^(k+1) - 1) ∧
      D_lt ω x=D_lt ω B∧D_lt ω B*x∈A:=by
    intro k x hx
    dsimp only [P_star] at hx
    split_ifs at hx with h1 h2
    ·
     have hx1:=mem_filter.mp hx;have hx2:=mem_filter.mp hx1.1
     refine ⟨2^k,Or.inl rfl,(mem_filter.mp hx2.1).1,hx1.2,hFA ?_⟩
     rw [← hx1.2];exact hx2.2
    ·
     have hx1:=mem_filter.mp hx;have hx2:=mem_filter.mp hx1.1
     refine ⟨2^(k+1),Or.inr rfl,(mem_filter.mp hx2.1).1,hx1.2,hFA ?_⟩
     rw [← hx1.2];exact hx2.2
    · exact absurd hx (notMem_empty x)
   obtain ⟨B_r,hBr_eq,hp_bd,_,hAp⟩:=hget r p hp
   have hq_same : ∃ B_s : ℕ,(B_s=2^s∨B_s=2^(s+1)) ∧
     q₁∈Icc (2^s) (2^(s+1) - 1)∧q₂∈Icc (2^s) (2^(s+1) - 1) ∧
     D_lt ω B_s*q₁∈A∧D_lt ω B_s*q₂∈A:=by
    dsimp only [P_star] at hq₁ hq₂
    split_ifs at hq₁ hq₂ with h1 h2
    ·
     have h1a:=mem_filter.mp hq₁;have h1b:=mem_filter.mp h1a.1
     have h2a:=mem_filter.mp hq₂;have h2b:=mem_filter.mp h2a.1
     exact ⟨2^s,Or.inl rfl,(mem_filter.mp h1b.1).1,(mem_filter.mp h2b.1).1,
      hFA (h1a.2 ▸ h1b.2),hFA (h2a.2 ▸ h2b.2)⟩
    ·
     have h1a:=mem_filter.mp hq₁;have h1b:=mem_filter.mp h1a.1
     have h2a:=mem_filter.mp hq₂;have h2b:=mem_filter.mp h2a.1
     exact ⟨2^(s+1),Or.inr rfl,(mem_filter.mp h1b.1).1,(mem_filter.mp h2b.1).1,
      hFA (h1a.2 ▸ h1b.2),hFA (h2a.2 ▸ h2b.2)⟩
    · exact absurd hq₁ (notMem_empty q₁)
   obtain ⟨B_s,hBs_eq,hq₁_bd,hq₂_bd,hAq₁,hAq₂⟩:=hq_same
   have hBr_le_Bs : B_r≤ B_s:=by
    have h1 : 2^(r+1)≤ 2^s:=Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2^r≤ 2^(r+1):=Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2^s≤ 2^(s+1):=Nat.pow_le_pow_right (by norm_num) (by omega)
    rcases hBr_eq with rfl | rfl <;> rcases hBs_eq with rfl | rfl <;> omega
   have hDr_dvd_Ds : D_lt ω B_r ∣ D_lt ω B_s :=
    prod_dvd_prod_of_subset _ _ _ fun q hq =>
     mem_filter.mpr ⟨(mem_filter.mp hq).1,lt_of_lt_of_le (mem_filter.mp hq).2 hBr_le_Bs⟩
   have hDr_pos : 0< D_lt ω B_r:=hD_pos ω B_r
   have hDs_pos : 0< D_lt ω B_s:=hD_pos ω B_s
   have hDr_le_Ds : D_lt ω B_r≤ D_lt ω B_s:=Nat.le_of_dvd hDs_pos hDr_dvd_Ds
   have hp_lt_q1 : p< q₁:=by
    have h1:=(mem_Icc.mp hp_bd).2;have h2:=(mem_Icc.mp hq₁_bd).1
    have h3 : 2^(r+1)≤ 2^s:=Nat.pow_le_pow_right (by norm_num) (by omega)
    have h4 : 1≤ 2^(r+1):=Nat.one_le_pow _ 2 (by norm_num)
    omega
   have hp_lt_q2 : p< q₂:=by
    have h1:=(mem_Icc.mp hp_bd).2;have h2:=(mem_Icc.mp hq₂_bd).1
    have h3 : 2^(r+1)≤ 2^s:=Nat.pow_le_pow_right (by norm_num) (by omega)
    have h4 : 1≤ 2^(r+1):=Nat.one_le_pow _ 2 (by norm_num)
    omega
   have hlt1 : D_lt ω B_r*p< D_lt ω B_s*q₁ :=
    lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hp_lt_q1 hDr_pos) (Nat.mul_le_mul_right q₁ hDr_le_Ds)
   have hlt2 : D_lt ω B_r*p< D_lt ω B_s*q₂ :=
    lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hp_lt_q2 hDr_pos) (Nat.mul_le_mul_right q₂ hDr_le_Ds)
   have hdvdA : D_lt ω B_r*p ∣ D_lt ω B_s*q₁+D_lt ω B_s*q₂:=by
    rw [← mul_add]
    exact mul_dvd_mul hDr_dvd_Ds hdvd
   have heqA:=hA.2 (D_lt ω B_r*p) hAp (D_lt ω B_s*q₁) hAq₁ (D_lt ω B_s*q₂) hAq₂ hdvdA hlt1 hlt2
   exact Nat.eq_of_mul_eq_mul_left hDs_pos heqA
 have hcoll_r : ∀ r∈Icc pR0 R,
   ∑ ω : Ω,(if 2≤ t_r ω r then μ ω else 0)≤ (640:ℝ)^2*((1:ℝ)/(r:ℝ)^2):=by
  intro r hr
  have hpt : ∀ ω : Ω,(if 2≤ t_r ω r then μ ω else 0) ≤
    ∑ q₁∈Q_r r,∑ q₂∈(Q_r r).erase q₁,(if 1≤ (ω q₁:ℕ)∧1≤ (ω q₂:ℕ) then μ ω else 0):=fun ω=>by
   by_cases h2 : 2≤ t_r ω r
   ·
    rw [if_pos h2]
    set S:=(Q_r r).filter (fun q=>1≤ (ω q:ℕ))
    have hSc : S.card=t_r ω r:=rfl
    have hS_ne : S.Nonempty:=card_pos.mp (by omega)
    obtain ⟨q₁,hq₁⟩:=hS_ne
    have hSe_ne : (S.erase q₁).Nonempty:=card_pos.mp (by rw [card_erase_of_mem hq₁];omega)
    obtain ⟨q₂,hq₂⟩:=hSe_ne
    have hq₁_Q : q₁∈Q_r r:=(mem_filter.mp hq₁).1
    have hq₁_1 : 1≤ (ω q₁:ℕ):=(mem_filter.mp hq₁).2
    have hq₂_ne : q₂≠q₁:=(mem_erase.mp hq₂).1
    have hq₂_S : q₂∈S:=(mem_erase.mp hq₂).2
    have hq₂_Q : q₂∈(Q_r r).erase q₁:=mem_erase.mpr ⟨hq₂_ne,(mem_filter.mp hq₂_S).1⟩
    have hq₂_1 : 1≤ (ω q₂:ℕ):=(mem_filter.mp hq₂_S).2
    have h1 : μ ω≤ ∑ q₂'∈(Q_r r).erase q₁,(if 1≤ (ω q₁:ℕ)∧1≤ (ω q₂':ℕ) then μ ω else 0):=by
     have hs:=single_le_sum
      (f:=fun q₂'=>if 1≤ (ω q₁:ℕ)∧1≤ (ω q₂':ℕ) then μ ω else 0)
      (fun _ _=>by split_ifs;exact hμ_nn ω;exact le_refl 0) hq₂_Q
     rwa [if_pos ⟨hq₁_1,hq₂_1⟩] at hs
    have h2':=single_le_sum
     (f:=fun q₁'=>∑ q₂'∈(Q_r r).erase q₁',(if 1≤ (ω q₁':ℕ)∧1≤ (ω q₂':ℕ) then μ ω else 0))
     (fun _ _=>snn fun _ _=>by split_ifs;exact hμ_nn ω;exact le_refl 0) hq₁_Q
    exact h1.trans h2'
   ·
    rw [if_neg h2]
    exact snn fun _ _=>snn fun _ _=>by split_ifs;exact hμ_nn ω;exact le_refl 0
  have hpair_prob : ∀ q₁∈Q_r r,∀ q₂∈(Q_r r).erase q₁,
    ∑ ω : Ω,(if 1≤ (ω q₁:ℕ)∧1≤ (ω q₂:ℕ) then μ ω else 0) =
     ((1:ℝ)/(q₁.1:ℝ))*((1:ℝ)/(q₂.1:ℝ)):=fun q₁ _ q₂ hq₂=>by
   have hne : q₁≠q₂:=(mem_erase.mp hq₂).1.symm
   let g : P_all→Fin (E+1)→ℝ:=fun q k =>
    if q=q₁∨q=q₂ then (if 1≤ (k:ℕ) then wQ q.1 k else 0) else wQ q.1 k
   have hterm : ∀ ω : Ω,(if 1≤ (ω q₁:ℕ)∧1≤ (ω q₂:ℕ) then μ ω else 0)=∏ q : P_all,g q (ω q):=fun ω=>by
    by_cases h12 : 1≤ (ω q₁:ℕ)∧1≤ (ω q₂:ℕ)
    ·
     rw [if_pos h12]
     refine pcong rfl fun q _=>?_
     dsimp only [g];split_ifs with hq hlt
     · rfl
     · exfalso;rcases hq with rfl | rfl;exact hlt h12.1;exact hlt h12.2
     · rfl
    ·
     rw [if_neg h12];symm
     by_cases h1 : 1≤ (ω q₁:ℕ)
     ·
      have h2 : ¬ 1≤ (ω q₂:ℕ):=fun h=>h12 ⟨h1,h⟩
      exact prod_eq_zero (mem_univ q₂) (by simp [g,h2])
     · exact prod_eq_zero (mem_univ q₁) (by simp [g,h1])
   rw [scong rfl fun ω _=>hterm ω,← Fintype.prod_sum]
   have hfac : ∀ q : P_all,∑ k : Fin (E+1),g q k =
     if q=q₁∨q=q₂ then (1:ℝ)/(q.1:ℝ) else 1:=fun q=>by
    dsimp only [g];split_ifs with hq
    · exact hwQ_sum_ge1 q
    · exact hwQ_sum1 q
   rw [pcong rfl fun q _=>hfac q,← prod_filter]
   have hset : Finset.univ.filter (fun q : P_all=>q=q₁∨q=q₂)={q₁,q₂}:=by ext q;simp
   rw [hset,prod_pair hne]
  have hQr_sum : ∑ q∈Q_r r,(1:ℝ)/(q.1:ℝ)≤ 640/(r:ℝ):=by
   set Qr_nat : Finset ℕ:=(Q_r r).image Subtype.val
   have hQr_sub : Qr_nat⊆(Icc (2^r) (2*2^r)).filter zzB:=fun q hq=>by
    obtain ⟨⟨q',hq'P⟩,hq'mem,rfl⟩:=mem_image.mp hq
    have hb:=(mem_filter.mp hq'mem).2
    have h2r : 2^(r+1)=2*2^r:=by ring
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hb.1,by omega⟩,hP_all_prime q' hq'P⟩
   have hM_ge : pM0≤ 2^r :=
    primeChainM0_le_two_pow_R0.trans (Nat.pow_le_pow_right (by norm_num) (mem_Icc.mp hr).1)
   have hdens:=pdd_le (2^r) hM_ge Qr_nat hQr_sub
   have hcard_eq : (Q_r r).card=Qr_nat.card :=
    (card_image_of_injective _ Subtype.val_injective).symm
   have hr_ge2 : 2≤ r:=le_trans primeChainR0_ge_two (mem_Icc.mp hr).1
   have hr_pos : (0:ℝ)< (r:ℝ):=by exact_mod_cast (by omega : 0< r)
   have hlog2_ge : (1:ℝ)/2≤ log 2:=by linarith [Real.log_two_gt_d9]
   have hlog2r : (r:ℝ)/2≤ log ((2^r:ℕ):ℝ):=by rw [Nat.cast_pow,Nat.cast_ofNat,log_pow];nlinarith
   have h2r_pos : (0:ℝ)< ((2^r:ℕ):ℝ):=by positivity
   calc ∑ q∈Q_r r,(1:ℝ)/(q.1:ℝ)
       ≤ ∑ _q∈Q_r r,(1:ℝ)/((2^r:ℕ):ℝ) :=
         sls fun q hq=>odle h2r_pos (by exact_mod_cast (mem_filter.mp hq).2.1)
     _ = ((Qr_nat.card:ℝ)/((2^r:ℕ):ℝ)):=by rw [sum_const,nsmul_eq_mul,hcard_eq];ring
     _ ≤ 320/log ((2^r:ℕ):ℝ):=by
         rw [le_div_iff₀ (by linarith)];linarith [show (Qr_nat.card:ℝ)/((2^r:ℕ):ℝ)*log ((2^r:ℕ):ℝ) =
           (Qr_nat.card:ℝ)*log ((2^r:ℕ):ℝ)/((2^r:ℕ):ℝ) by ring]
     _ ≤ 320/((r:ℝ)/2):=dldl (by norm_num) (by positivity) hlog2r
     _ = 640/(r:ℝ):=by ring
  calc ∑ ω : Ω,(if 2≤ t_r ω r then μ ω else 0)
      ≤ ∑ ω : Ω,∑ q₁∈Q_r r,∑ q₂∈(Q_r r).erase q₁,(if 1≤ (ω q₁:ℕ)∧1≤ (ω q₂:ℕ) then μ ω else 0) :=
        sls fun ω _=>hpt ω
    _ = ∑ q₁∈Q_r r,∑ q₂∈(Q_r r).erase q₁,∑ ω : Ω,(if 1≤ (ω q₁:ℕ)∧1≤ (ω q₂:ℕ) then μ ω else 0):=by rw [sum_comm];refine scong rfl fun _ _=>sum_comm
    _ = ∑ q₁∈Q_r r,∑ q₂∈(Q_r r).erase q₁,((1:ℝ)/(q₁.1:ℝ))*((1:ℝ)/(q₂.1:ℝ)) :=
        scong rfl fun q₁ hq₁=>scong rfl fun q₂ hq₂=>hpair_prob q₁ hq₁ q₂ hq₂
    _ ≤ ∑ q₁∈Q_r r,∑ q₂∈Q_r r,((1:ℝ)/(q₁.1:ℝ))*((1:ℝ)/(q₂.1:ℝ)) :=
        sls fun q₁ _=>slss (erase_subset _ _) fun _ _ _=>by positivity
    _ = (∑ q∈Q_r r,(1:ℝ)/(q.1:ℝ))^2:=by rw [sq,sum_mul];refine scong rfl fun _ _=>(mul_sum _ _ _).symm
    _ ≤ (640/(r:ℝ))^2:=plpl (snn fun _ _=>by positivity) hQr_sum 2
    _ = (640:ℝ)^2*((1:ℝ)/(r:ℝ)^2):=by ring
 have hinner_ω : ∀ ω : Ω,
   ∑ a∈F_sf,(log ((2^(zzC 2 (lpf a)):ℕ):ℝ)/((2^(zzC 2 (lpf a)):ℕ):ℝ)) *
     (if D_lt ω (lpf a)=a/lpf a then (1:ℝ) else 0) ≤
    2*pChC+∑ r∈Icc pR0 R,(if 2≤ t_r ω r then (320:ℝ) else 0):=by
  intro ω
  have hmaps_r : ∀ a∈F_sf,zzC 2 (lpf a)∈Icc pR0 R:=fun a ha=>by
   have ⟨ha2,hpR0,_⟩:=hFsf a ha
   have hlo : pR0≤ zzC 2 (lpf a):=Nat.le_log_of_pow_le (by norm_num) hpR0
   have hple : lpf a≤ F_sf.sup id :=
    (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors (lpf_mem_primeFactors ha2))).trans (le_sup (f:=id) ha)
   have hhi : zzC 2 (lpf a)≤ R:=(Nat.log_mono_right hple).trans (Nat.le_succ _)
   exact mem_Icc.mpr ⟨hlo,hhi⟩
  rw [← sum_fiberwise_of_maps_to hmaps_r]
  have hfib_le : ∀ r∈Icc pR0 R,
    ∑ a∈F_sf.filter (fun a=>zzC 2 (lpf a)=r),
      (log ((2^(zzC 2 (lpf a)):ℕ):ℝ)/((2^(zzC 2 (lpf a)):ℕ):ℝ)) *
       (if D_lt ω (lpf a)=a/lpf a then (1:ℝ) else 0) ≤
     2*(((P_star ω r).card:ℝ)*log ((2^r:ℕ):ℝ)/((2^r:ℕ):ℝ)) +
      (if 2≤ t_r ω r then (320:ℝ) else 0):=by
   intro r hr
   have h2r_pos : (0:ℝ)< ((2^r:ℕ):ℝ):=by positivity
   have hlog_nn : 0≤ log ((2^r:ℕ):ℝ) :=
    log_nonneg (by exact_mod_cast Nat.one_le_pow r 2 (by norm_num))
   have hrew : ∑ a∈F_sf.filter (fun a=>zzC 2 (lpf a)=r),
      (log ((2^(zzC 2 (lpf a)):ℕ):ℝ)/((2^(zzC 2 (lpf a)):ℕ):ℝ)) *
       (if D_lt ω (lpf a)=a/lpf a then (1:ℝ) else 0) =
     (((F_sf.filter (fun a=>zzC 2 (lpf a)=r)).filter (fun a=>D_lt ω (lpf a)=a/lpf a)).card:ℝ) *
      log ((2^r:ℕ):ℝ)/((2^r:ℕ):ℝ):=by
    rw [scong rfl fun a ha=>by rw [(mem_filter.mp ha).2]]
    rw [← mul_sum,← sum_filter,sum_const,nsmul_eq_mul];ring
   rw [hrew]
   have hcard_le : ((F_sf.filter (fun a=>zzC 2 (lpf a)=r)).filter (fun a=>D_lt ω (lpf a)=a/lpf a)).card ≤
     (S_r ω r).card:=by
    refine card_le_card_of_injOn lpf ?_ ?_
    ·
     intro a ha
     simp only [mem_coe,S_r,mem_filter] at ha ⊢
     have ⟨⟨haF,hlog_eq⟩,hDeq⟩:=ha
     have ha2:=(hFsf a haF).1
     have hp_mem:=lpf_mem_primeFactors ha2
     have hp_prime:=zzE hp_mem
     have hp_dvd:=Nat.dvd_of_mem_primeFactors hp_mem
     have h2r_le : 2^r≤ lpf a:=by rw [← hlog_eq];exact Nat.pow_log_le_self 2 hp_prime.ne_zero
     have hlt : lpf a< 2^(r+1):=by rw [← hlog_eq];exact Nat.lt_pow_succ_log_self (by norm_num) (lpf a)
     have hprod : D_lt ω (lpf a)*lpf a=a:=by rw [hDeq];exact Nat.div_mul_cancel hp_dvd
     exact ⟨⟨mem_Icc.mpr ⟨h2r_le,by omega⟩,hp_prime⟩,hprod.symm ▸ haF⟩
    ·
     intro a₁ ha₁ a₂ ha₂ heq
     simp only [mem_coe,mem_filter] at ha₁ ha₂
     have hd1:=Nat.dvd_of_mem_primeFactors (lpf_mem_primeFactors (hFsf a₁ ha₁.1.1).1)
     have hd2:=Nat.dvd_of_mem_primeFactors (lpf_mem_primeFactors (hFsf a₂ ha₂.1.1).1)
     calc a₁=(a₁/lpf a₁)*lpf a₁:=(Nat.div_mul_cancel hd1).symm
       _ = D_lt ω (lpf a₁)*lpf a₁:=by rw [← ha₁.2]
       _ = D_lt ω (lpf a₂)*lpf a₂:=by rw [heq]
       _ = (a₂/lpf a₂)*lpf a₂:=by rw [ha₂.2]
       _ = a₂:=Nat.div_mul_cancel hd2
   have hSr_le : (((F_sf.filter (fun a=>zzC 2 (lpf a)=r)).filter (fun a=>D_lt ω (lpf a)=a/lpf a)).card:ℝ) *
      log ((2^r:ℕ):ℝ)/((2^r:ℕ):ℝ) ≤
     ((S_r ω r).card:ℝ)*log ((2^r:ℕ):ℝ)/((2^r:ℕ):ℝ) :=
    dldr (mlmr (by exact_mod_cast hcard_le) hlog_nn) h2r_pos.le
   refine hSr_le.trans ?_
   by_cases ht2 : 2≤ t_r ω r
   ·
    rw [if_pos ht2]
    have hM_ge : pM0≤ 2^r :=
     primeChainM0_le_two_pow_R0.trans (Nat.pow_le_pow_right (by norm_num) (mem_Icc.mp hr).1)
    have hSr_sub : S_r ω r⊆(Icc (2^r) (2*2^r)).filter zzB:=fun p hp=>by
     have h:=mem_filter.mp (mem_filter.mp hp).1
     have hb:=mem_Icc.mp h.1
     have h2r : 2^(r+1)=2*2^r:=by ring
     exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hb.1,by omega⟩,h.2⟩
    have h320:=pdd_le (2^r) hM_ge (S_r ω r) hSr_sub
    have hnn : 0≤ 2*(((P_star ω r).card:ℝ)*log ((2^r:ℕ):ℝ)/((2^r:ℕ):ℝ)) :=
     mnn (by norm_num) (dnn (mnn (ncnn _) hlog_nn) h2r_pos.le)
    linarith only [h320,hnn]
   ·
    rw [if_neg ht2,add_zero]
    have h2P:=hSr_le_2Pstar ω r hr (by omega)
    have hmul:=dldr (mlmr h2P hlog_nn) h2r_pos.le
    linarith [show 2*((P_star ω r).card:ℝ)*log ((2^r:ℕ):ℝ)/((2^r:ℕ):ℝ) =
     2*(((P_star ω r).card:ℝ)*log ((2^r:ℕ):ℝ)/((2^r:ℕ):ℝ)) by ring]
  calc ∑ r∈Icc pR0 R,
          ∑ a∈F_sf.filter (fun a=>zzC 2 (lpf a)=r),
            (log ((2^(zzC 2 (lpf a)):ℕ):ℝ)/((2^(zzC 2 (lpf a)):ℕ):ℝ)) *
              (if D_lt ω (lpf a)=a/lpf a then (1:ℝ) else 0)
      ≤ ∑ r∈Icc pR0 R,
          (2*(((P_star ω r).card:ℝ)*log ((2^r:ℕ):ℝ)/((2^r:ℕ):ℝ)) +
            (if 2≤ t_r ω r then (320:ℝ) else 0)):=sls hfib_le
    _ = 2*(∑ r∈Icc pR0 R,
            ((P_star ω r).card:ℝ)*log ((2^r:ℕ):ℝ)/((2^r:ℕ):ℝ)) +
          ∑ r∈Icc pR0 R,(if 2≤ t_r ω r then (320:ℝ) else 0):=by
        rw [sum_add_distrib,← mul_sum]
    _ ≤ 2*pChC+∑ r∈Icc pR0 R,(if 2≤ t_r ω r then (320:ℝ) else 0) :=
        ala (mlml (hPstar_chain ω) (by norm_num)) le_rfl
 have hcoll_sum : ∑ ω : Ω,μ ω*∑ r∈Icc pR0 R,(if 2≤ t_r ω r then (320:ℝ) else 0) ≤
   320*640^2:=by
  have hswap : ∑ ω : Ω,μ ω*∑ r∈Icc pR0 R,(if 2≤ t_r ω r then (320:ℝ) else 0) =
    ∑ r∈Icc pR0 R,320*∑ ω : Ω,(if 2≤ t_r ω r then μ ω else 0):=by
   simp_rw [mul_sum]
   rw [sum_comm]
   refine scong rfl fun r _=>?_
   refine scong rfl fun ω _=>by split_ifs <;> ring
  rw [hswap]
  have hsub2 : Icc pR0 R⊆Icc 2 R:=fun r hr =>
   mem_Icc.mpr ⟨le_trans primeChainR0_ge_two (mem_Icc.mp hr).1,(mem_Icc.mp hr).2⟩
  calc ∑ r∈Icc pR0 R,320*∑ ω : Ω,(if 2≤ t_r ω r then μ ω else 0)
      ≤ ∑ r∈Icc pR0 R,320*((640:ℝ)^2*((1:ℝ)/(r:ℝ)^2)) :=
        sls fun r hr=>mlml (hcoll_r r hr) (by norm_num)
    _ = 320*(640:ℝ)^2*∑ r∈Icc pR0 R,(1:ℝ)/(r:ℝ)^2:=by rw [mul_sum];refine scong rfl fun _ _=>by ring
    _ ≤ 320*(640:ℝ)^2*∑ r∈Icc 2 R,(1:ℝ)/(r:ℝ)^2 :=
        mlml (slss hsub2 fun _ _ _=>by positivity) (by norm_num)
    _ ≤ 320*(640:ℝ)^2*1:=mlml (sI2 R) (by norm_num)
    _ = 320*640^2:=by ring
 calc ∑ a∈F_sf,(1:ℝ)/(a:ℝ)
     ≤ ∑ a∈F_sf,2*exp 11 *
         (log ((2^(zzC 2 (lpf a)):ℕ):ℝ)/((2^(zzC 2 (lpf a)):ℕ):ℝ)) *
         ∑ ω : Ω,(if D_lt ω (lpf a)=a/lpf a then μ ω else 0):=sls hmarg_a
   _ = 2*exp 11*∑ ω : Ω,μ ω *
         ∑ a∈F_sf,(log ((2^(zzC 2 (lpf a)):ℕ):ℝ)/((2^(zzC 2 (lpf a)):ℕ):ℝ)) *
           (if D_lt ω (lpf a)=a/lpf a then (1:ℝ) else 0):=by
       rw [mul_sum]
       have h1 : ∀ a∈F_sf,
           2*exp 11*(log ((2^(zzC 2 (lpf a)):ℕ):ℝ)/((2^(zzC 2 (lpf a)):ℕ):ℝ)) *
               ∑ ω : Ω,(if D_lt ω (lpf a)=a/lpf a then μ ω else 0) =
           ∑ ω : Ω,2*exp 11*(μ ω *
             ((log ((2^(zzC 2 (lpf a)):ℕ):ℝ)/((2^(zzC 2 (lpf a)):ℕ):ℝ)) *
               (if D_lt ω (lpf a)=a/lpf a then (1:ℝ) else 0))):=fun a _=>by
         rw [mul_sum];refine scong rfl fun ω _=>by split_ifs <;> ring
       rw [scong rfl h1,sum_comm]
       refine scong rfl fun ω _=>?_
       rw [mul_sum,mul_sum]
   _ ≤ 2*exp 11*∑ ω : Ω,μ ω *
         (2*pChC+∑ r∈Icc pR0 R,(if 2≤ t_r ω r then (320:ℝ) else 0)) :=
       mlml (sls fun ω _=>mlml (hinner_ω ω) (hμ_nn ω)) (by positivity)
   _ = 2*exp 11*((∑ ω : Ω,μ ω)*(2*pChC) +
         ∑ ω : Ω,μ ω*∑ r∈Icc pR0 R,(if 2≤ t_r ω r then (320:ℝ) else 0)):=by
       congr 1;simp_rw [mul_add];rw [sum_add_distrib,← sum_mul]
   _ ≤ 2*exp 11*(2*pChC+320*640^2):=by
       rw [hμ_sum1,one_mul]
       exact mlml (ala le_rfl hcoll_sum) (by positivity)
noncomputable def erdos12TotalC:ℝ:=
 1+(∏ p∈(Icc 1 (2^pR0)).filter zzB,(1 - (1:ℝ)/(p:ℝ))⁻¹) +
  6*exp 11+2*exp 11*(2*pChC+320*640^2)
lemma good_finset_recip_sum_le (A : Set ℕ) (hA : Erdos12.IsGood A) (F : Finset ℕ) (hFA : (F : Set ℕ)⊆A) :
  ∑ a∈F,(1:ℝ)/(a:ℝ)≤ erdos12TotalC:=by
 set F_lt2:=F.filter (·< 2)
 set F_ge2:=F.filter (fun a=>¬ a< 2)
 have hsplit0 : ∑ a∈F,(1:ℝ)/(a:ℝ) =
   (∑ a∈F_lt2,(1:ℝ)/(a:ℝ))+(∑ a∈F_ge2,(1:ℝ)/(a:ℝ)) :=
  (sum_filter_add_sum_filter_not F (·< 2) _).symm
 have hlt2_le : ∑ a∈F_lt2,(1:ℝ)/(a:ℝ)≤ 1:=by
  have hsub : F_lt2⊆({0,1} : Finset ℕ):=fun a ha=>by
   have:=(mem_filter.mp ha).2;simp only [mem_insert,mem_singleton];omega
  exact (slss hsub fun _ _ _=>by positivity).trans (by norm_num)
 set F_lo:=F_ge2.filter (fun a=>lpf a< 2^pR0)
 set F_hi:=F_ge2.filter (fun a=>¬ lpf a< 2^pR0)
 set F_sq:=F_hi.filter (fun a=>(lpf a)^2 ∣ a)
 set F_sf:=F_hi.filter (fun a=>¬ (lpf a)^2 ∣ a)
 have hsplit1 : ∑ a∈F_ge2,(1:ℝ)/(a:ℝ) =
   (∑ a∈F_lo,(1:ℝ)/(a:ℝ))+(∑ a∈F_sq,(1:ℝ)/(a:ℝ))+(∑ a∈F_sf,(1:ℝ)/(a:ℝ)):=by
  rw [← sum_filter_add_sum_filter_not F_ge2 (fun a=>lpf a< 2^pR0),
    ← sum_filter_add_sum_filter_not F_hi (fun a=>(lpf a)^2 ∣ a),add_assoc]
 have hlo_le : ∑ a∈F_lo,(1:ℝ)/(a:ℝ) ≤
   ∏ p∈(Icc 1 (2^pR0)).filter zzB,(1 - (1:ℝ)/(p:ℝ))⁻¹:=by
  refine sum_inv_le_euler_prod ((Icc 1 (2^pR0)).filter zzB) (fun p hp=>(mem_filter.mp hp).2) F_lo ?_
  intro a ha
  have ha2 : 2≤ a:=by have:=(mem_filter.mp (mem_filter.mp ha).1).2;omega
  have hlpf_lt : lpf a< 2^pR0:=(mem_filter.mp ha).2
  refine ⟨by omega,fun q hq=>?_⟩
  have hqp:=zzE hq
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hqp.one_le,le_trans (le_lpf_of_mem_primeFactors hq) hlpf_lt.le⟩,hqp⟩
 have hsq_le : ∑ a∈F_sq,(1:ℝ)/(a:ℝ)≤ 6*exp 11:=by
  set P_sq:=F_sq.image lpf
  rw [← sum_fiberwise_of_maps_to (g:=lpf) (fun a ha=>mem_image_of_mem lpf ha)]
  have hfib : ∀ p∈P_sq,
    ∑ a∈F_sq.filter (fun a=>lpf a=p),(1:ℝ)/(a:ℝ)≤ 2*exp 11*(p:ℝ)^(-(3:ℝ)/2):=by
   intro p hp
   obtain ⟨a0,ha0_sq,rfl⟩:=mem_image.mp hp
   have ha0_2 : 2≤ a0:=by have:=(mem_filter.mp (mem_filter.mp (mem_filter.mp ha0_sq).1).1).2;omega
   have hp_prime : (lpf a0).Prime:=zzE (lpf_mem_primeFactors ha0_2)
   set Fp:=F_sq.filter (fun a=>lpf a=lpf a0)
   set Mp:=Fp.image (fun a=>a/(lpf a0)^2)
   have hinj : Set.InjOn (fun a=>a/(lpf a0)^2) (Fp : Set ℕ):=fun a ha b hb hab=>by
    simp only [mem_coe,Fp,mem_filter] at ha hb
    dsimp only at hab
    have hda : (lpf a0)^2 ∣ a:=ha.2 ▸ (mem_filter.mp ha.1).2
    have hdb : (lpf a0)^2 ∣ b:=hb.2 ▸ (mem_filter.mp hb.1).2
    calc a=(lpf a0)^2*(a/(lpf a0)^2):=(Nat.mul_div_cancel' hda).symm
      _ = (lpf a0)^2*(b/(lpf a0)^2):=by rw [hab]
      _ = b:=Nat.mul_div_cancel' hdb
   have hfac : ∑ a∈Fp,(1:ℝ)/(a:ℝ)=(1/((lpf a0:ℝ)^2))*∑ m∈Mp,(1:ℝ)/(m:ℝ):=by
    rw [sum_image (fun a ha b hb h=>hinj ha hb h),mul_sum]
    refine scong rfl fun a ha=>?_
    have hda : (lpf a0)^2 ∣ a:=(mem_filter.mp ha).2 ▸ (mem_filter.mp (mem_filter.mp ha).1).2
    have ha_eq : (a:ℝ)=((lpf a0:ℝ)^2)*((a/(lpf a0)^2:ℕ):ℝ):=by exact_mod_cast (Nat.mul_div_cancel' hda).symm
    rw [ha_eq,one_div_mul_one_div]
   rw [hfac]
   have hMp_le : ∑ m∈Mp,(1:ℝ)/(m:ℝ)≤ exp 11*log (lpf a0):=by
    refine (sum_inv_le_euler_prod ((Icc 1 (lpf a0)).filter zzB) (fun q hq=>(mem_filter.mp hq).2) Mp ?_).trans
     (mert_le (lpf a0) hp_prime.two_le)
    intro m hm
    obtain ⟨a,ha,rfl⟩:=mem_image.mp hm
    have ha2 : 2≤ a:=by have:=(mem_filter.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp ha).1).1).1).2;omega
    have hlpf_eq : lpf a=lpf a0:=(mem_filter.mp ha).2
    have hda : (lpf a0)^2 ∣ a:=hlpf_eq ▸ (mem_filter.mp (mem_filter.mp ha).1).2
    have hm_pos : 0< a/(lpf a0)^2:=Nat.div_pos (Nat.le_of_dvd (by omega) hda) (pow_pos hp_prime.pos 2)
    refine ⟨hm_pos,fun q hq=>?_⟩
    have hqp:=zzE hq
    have hqdvd : q ∣ a:=(Nat.dvd_of_mem_primeFactors hq).trans (Nat.div_dvd_of_dvd hda)
    have hqle : q≤ lpf a0:=hlpf_eq ▸ le_lpf_of_mem_primeFactors (Nat.mem_primeFactors.mpr ⟨hqp,hqdvd,by omega⟩)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hqp.one_le,hqle⟩,hqp⟩
   have hp_pos : (0:ℝ)< (lpf a0:ℝ):=by exact_mod_cast hp_prime.pos
   have hp_ge1 : (1:ℝ)≤ (lpf a0:ℝ):=by exact_mod_cast hp_prime.one_le
   have hlog_le : log (lpf a0)≤ 2*(lpf a0:ℝ)^((1:ℝ)/2):=by
    have h:=rlog_rp hp_ge1 (by norm_num : (0:ℝ)< 1/2)
    linarith [show (lpf a0:ℝ)^((1:ℝ)/2)/(1/2)=2*(lpf a0:ℝ)^((1:ℝ)/2) by ring]
   calc (1/((lpf a0:ℝ)^2))*∑ m∈Mp,(1:ℝ)/(m:ℝ)
       ≤ (1/((lpf a0:ℝ)^2))*(exp 11*(2*(lpf a0:ℝ)^((1:ℝ)/2))) :=
         mlml (hMp_le.trans (mlml hlog_le (exp_pos 11).le)) (by positivity)
     _ = 2*exp 11*((lpf a0:ℝ)^((1:ℝ)/2)/(lpf a0:ℝ)^(2:ℝ)):=by rw [rpow_two];ring
     _ = 2*exp 11*(lpf a0:ℝ)^(-(3:ℝ)/2):=by congr 1;rw [← rpow_sub hp_pos];congr 1;norm_num
  have hPsq_sub : P_sq⊆Icc 1 (P_sq.sup id):=fun p hp=>by
   obtain ⟨a0,ha0_sq,rfl⟩:=mem_image.mp hp
   have ha0_2 : 2≤ a0:=by have:=(mem_filter.mp (mem_filter.mp (mem_filter.mp ha0_sq).1).1).2;omega
   exact mem_Icc.mpr ⟨(zzE (lpf_mem_primeFactors ha0_2)).one_le,le_sup (f:=id) hp⟩
  calc ∑ p∈P_sq,∑ a∈F_sq.filter (fun a=>lpf a=p),(1:ℝ)/(a:ℝ)
      ≤ ∑ p∈P_sq,2*exp 11*(p:ℝ)^(-(3:ℝ)/2):=sls hfib
    _ = 2*exp 11*∑ p∈P_sq,(p:ℝ)^(-(3:ℝ)/2):=(mul_sum _ _ _).symm
    _ ≤ 2*exp 11*∑ k∈Icc 1 (P_sq.sup id),(k:ℝ)^(-(3:ℝ)/2) :=
        mlml (slss hPsq_sub fun _ _ _=>rpnn (ncnn _) _) (by positivity)
    _ ≤ 2*exp 11*3:=mlml (sI32 _) (by positivity)
    _ = 6*exp 11:=by ring
 have hsf_le : ∑ a∈F_sf,(1:ℝ)/(a:ℝ)≤ 2*exp 11*(2*pChC+320*640^2):=by
  refine gsf_le A hA F_sf ?_ ?_
  ·
   intro a ha
   exact hFA (mem_filter.mp (mem_filter.mp (mem_filter.mp ha).1).1).1
  ·
   intro a ha
   have h1:=mem_filter.mp ha
   have h2:=mem_filter.mp h1.1
   have h3:=mem_filter.mp h2.1
   exact ⟨by omega,by omega,h1.2⟩
 unfold erdos12TotalC
 linarith
end Erdos12ReciprocalProof
theorem Erdos12_erdos_12_parts_iii_R1_H2_case2Proof : OMA.R_Erdos12_erdos_12_parts_iii_R1_H2_R1.H2 := by
 intro A hA
 obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ F : Finset ℕ, (F : Set ℕ) ⊆ A → ∑ a ∈ F, (1:ℝ)/a ≤ C := by
  by_cases hi : A.Infinite
  · refine ⟨_, Erdos12ReciprocalProof.good_finset_recip_sum_le A ⟨hi, fun a ha b hb c hc hd h1 h2 => ?_⟩⟩
    by_contra hn
    rcases lt_or_gt_of_ne hn with h | h
    · exact hA a ha b hb c hc h1 h hd
    · exact hA a ha c hc b hb h2 h (by rwa [Nat.add_comm])
  · have hf := Set.not_infinite.mp hi
    refine ⟨∑ a ∈ hf.toFinset, (1:ℝ)/a, fun F hF => Finset.sum_le_sum_of_subset_of_nonneg
      (by intro x hx; simpa using hF hx) fun _ _ _ => by positivity⟩
 refine ⟨⌈2*C⌉₊, fun K => ?_⟩
 set b : ℕ → Finset ℕ := fun k => (Ico (2^k) (2^(k+1))).filter (· ∈ A) with hb
 have hd : Set.PairwiseDisjoint (↑(range K) : Set ℕ) b := by
  intro i _ j _ hij
  show Disjoint (b i) (b j)
  rw [Finset.disjoint_left]
  intro n h1 h2
  simp only [hb, mem_filter, mem_Ico] at h1 h2
  rcases lt_or_gt_of_ne hij with h | h
  · have : 2^(i+1) ≤ 2^j := Nat.pow_le_pow_right (by norm_num) h
    omega
  · have : 2^(j+1) ≤ 2^i := Nat.pow_le_pow_right (by norm_num) h
    omega
 have hS := hC ((range K).biUnion b) (by
  intro n hn
  rw [mem_coe, mem_biUnion] at hn
  obtain ⟨k, _, hk⟩ := hn
  simp only [hb, mem_filter] at hk
  exact hk.2)
 rw [sum_biUnion hd] at hS
 have ht : ∀ k ∈ range K, ((b k).card:ℝ) * 2^(K-k) ≤ 2^(K+1) * ∑ a ∈ b k, (1:ℝ)/a := by
  intro k hk
  have hk' := mem_range.mp hk
  have hl := Finset.card_nsmul_le_sum (b k) (fun a : ℕ => (1:ℝ)/a) (1/(2:ℝ)^(k+1)) fun a ha => by
   simp only [hb, mem_filter, mem_Ico] at ha
   have h1 : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
   have h2 : (2:ℝ)^k ≤ a := by exact_mod_cast ha.1.1
   have h3 : (a:ℝ) < 2^(k+1) := by exact_mod_cast ha.1.2
   exact one_div_le_one_div_of_le (by linarith) h3.le
  rw [nsmul_eq_mul] at hl
  have hp : (2:ℝ)^(K-k) * 2^(k+1) = 2^(K+1) := by rw [← pow_add]; congr 1; omega
  have hv : (2:ℝ)^(k+1) * (1/2^(k+1)) = 1 := by field_simp
  calc ((b k).card:ℝ) * 2^(K-k) = (b k).card * 2^(K-k) * (2^(k+1) * (1/2^(k+1))) := by rw [hv, mul_one]
   _ = (2^(K-k) * 2^(k+1)) * ((b k).card * (1/2^(k+1))) := by ring
   _ = 2^(K+1) * ((b k).card * (1/(2:ℝ)^(k+1))) := by rw [hp]
   _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)
 have hr : ∑ k ∈ range K, ((b k).card:ℝ) * 2^(K-k) ≤ (⌈2*C⌉₊:ℝ) * 2^K :=
  calc _ ≤ ∑ k ∈ range K, (2:ℝ)^(K+1) * ∑ a ∈ b k, (1:ℝ)/a := Finset.sum_le_sum ht
   _ = 2^(K+1) * ∑ k ∈ range K, ∑ a ∈ b k, (1:ℝ)/a := by rw [mul_sum]
   _ ≤ 2^(K+1) * C := mul_le_mul_of_nonneg_left hS (by positivity)
   _ = (2*C) * 2^K := by ring
   _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)
 have hn : ((∑ k ∈ range K, (b k).card * 2^(K-k) : ℕ) : ℝ) ≤ ((⌈2*C⌉₊ * 2^K : ℕ) : ℝ) := by
  push_cast; exact hr
 exact Nat.cast_le.mp hn
theorem OMA.solution : OMA.R_Erdos12_erdos_12_parts_iii_R1.H2 :=
  OMA.R_Erdos12_erdos_12_parts_iii_R1_H2_R1.main Erdos12_erdos_12_parts_iii_R1_H2_case1Proof Erdos12_erdos_12_parts_iii_R1_H2_case2Proof
