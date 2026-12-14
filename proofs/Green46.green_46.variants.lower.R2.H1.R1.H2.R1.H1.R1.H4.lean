import OMAReductions.R_Green46_green_46_variants_lower_R2_H1_R1_H2_R1_H1_R1
import Mathlib
noncomputable section
namespace OMA_FGKMT_H4
open Finset Real MeasureTheory
open Filter (Tendsto atTop eventually_ge_atTop)
open scoped BigOperators Classical
open Nat (Coprime totient_mul totient_prime totient_pos totient_one totient_le coprime_prod_left_iff coprime_prod_right_iff coprime_primes mul_div_cancel' div_pos div_dvd_of_dvd div_dvd_div floor_le le_floor mem_divisors mem_primesLE mem_primeFactors cast_prod cast_sub cast_one cast_zero cast_mul sub_le lcm_pos prime_two zero_le mod_lt)
open Fintype (card_coe card_prod mem_piFinset)
open Real (log_two_lt_d9 log_two_gt_d9 volume_Ioo norm_eq_abs)
abbrev Γ {n:ℕ} (h:Squarefree n):=ArithmeticFunction.moebius_apply_of_squarefree h
abbrev Δ {a b:ℕ} (h:Nat.Coprime a b):=ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h
abbrev Θ:=ArithmeticFunction.moebius
abbrev Ξ:=Finset
abbrev Φ:=ZMod
abbrev Ψ:=Fin
abbrev ϑ:=Nat.primesLE
abbrev ϕ {a b:ℕ} (h:Squarefree (a*b)):=Nat.squarefree_mul_iff.mp h
abbrev ϱ {n p:ℕ} (h:p∈n.primeFactors):=Nat.prime_of_mem_primeFactors h
abbrev ϖ {n p:ℕ} (h:p∈n.primeFactors):=Nat.dvd_of_mem_primeFactors h
abbrev ϵ {n:ℕ} (h:Squarefree n):=Nat.prod_primeFactors_of_squarefree h
abbrev ϰ {n:ℕ} (h:n≠0):=Nat.pos_of_ne_zero h
abbrev ς {a b c:ℕ} (h1:a∣b) (h2:a∣c):=Nat.dvd_gcd h1 h2
abbrev À (n k:ℕ):=Nat.div_le_self n k
abbrev Á (n:ℕ):=(Nat.cast_nonneg n:0≤(n:ℝ))
abbrev Â {m n:ℕ} (h:0<n) (d:m∣n):=Nat.le_of_dvd h d
abbrev Ã (a b:ℕ):=Nat.lcm_dvd_mul a b
abbrev Ä (a b:ℕ):=Nat.gcd_dvd_left a b
abbrev Å (a b:ℕ):=Nat.gcd_dvd_right a b
abbrev Æ:=@Fintype.piFinset
abbrev Ç (n:ℕ):=Fintype.card_fin n
abbrev È:=@Finset.induction_on
abbrev É {ι} {α:ι→ Type*} [Fintype ι] [DecidableEq ι] [∀ i,DecidableEq (α i)] {t:∀ i,Finset (α i)} {f:∀ i,α i} (h:f∈Fintype.piFinset t):=Fintype.mem_piFinset.mp h
abbrev Ê {ι} {α:ι→ Type*} [Fintype ι] [DecidableEq ι] [∀ i,DecidableEq (α i)] {t:∀ i,Finset (α i)} {f:∀ i,α i} (h:∀ i,f i∈t i):=Fintype.mem_piFinset.mpr h
abbrev Ë {α} {s:Finset α} {p:α→ Prop} [DecidablePred p] {a} (h:a∈s.filter p):=mem_filter.mp h
abbrev Ì {α} {s:Finset α} {p:α→ Prop} [DecidablePred p] {a} (h:a∈s∧p a):=mem_filter.mpr h
abbrev Í {α} [Preorder α] [LocallyFiniteOrder α] {a b x:α} (h:x∈Icc a b):=mem_Icc.mp h
abbrev Î {α} [Preorder α] [LocallyFiniteOrder α] {a b x:α} (h:a≤x∧x≤b):=mem_Icc.mpr h
abbrev Ï {α β} {s:Finset α} {t:Finset β} {p:α×β} (h:p∈s×ˢt):=mem_product.mp h
abbrev Ð {α β} {s:Finset α} {t:Finset β} {p:α×β} (h:p.1∈s∧p.2∈t):=mem_product.mpr h
abbrev Ñ {α} [DecidableEq α] {a b:α} {s:Finset α} (h:a∈s.erase b):=mem_erase.mp h
abbrev Ò {α} [DecidableEq α] {a b:α} {s:Finset α} (h:a≠b∧a∈s):=mem_erase.mpr h
abbrev Ó {α} {s t:Finset α} (h:s∈t.powerset):=mem_powerset.mp h
abbrev Ô {α} {s t:Finset α} (h:s⊆t):=mem_powerset.mpr h
abbrev Õ {n p:ℕ} (h:p∈Nat.primesLE n):=Nat.mem_primesLE.mp h
abbrev Ö {n p:ℕ} (h:p≤n∧p.Prime):=Nat.mem_primesLE.mpr h
abbrev Ø {α} [DecidableEq α] {a b:α} {s:Finset α} (h:a∈s):=mem_insert_of_mem (b:=b) h
abbrev Ù {α} [DecidableEq α] (a:α) (s:Finset α):=mem_insert_self a s
abbrev Ú {α} {s t:Finset α} {f:α→ ℝ} (h:s⊆t) (g:∀ x∈t,x∉s→0≤f x):=sum_le_sum_of_subset_of_nonneg h g
abbrev Û {a b c:ℝ} (h:a≤b) (hc:0≤c):=mul_le_mul_of_nonneg_right h hc
abbrev Ü {a b c:ℝ} (h:a≤b) (hc:0≤c):=mul_le_mul_of_nonneg_left h hc
abbrev Ý {a b c:ℝ} (h:a≤b) (hc:0≤c):=div_le_div_of_nonneg_right h hc
abbrev Þ {a b c:ℝ} (ha:0≤a) (hc:0<c) (h:c≤b):=div_le_div_of_nonneg_left ha hc h
abbrev ß {α} [Fintype α] (x:α):=Finset.mem_univ x
abbrev à {α} {s:Finset α} (f:α→ℕ) {a:α} (h:a∈s):=Finset.dvd_prod_of_mem f h
abbrev á {α β} [AddCommMonoid β] {s t:Finset α} {f g:α→ β} (h:s=t) (e:∀ x∈t,f x=g x):=Finset.sum_congr h e
abbrev â {α β} [CommMonoid β] {s t:Finset α} {f g:α→ β} (h:s=t) (e:∀ x∈t,f x=g x):=Finset.prod_congr h e
abbrev ã {a b:ℝ} (ha:0≤a) (hb:0≤b):=div_nonneg ha hb
abbrev ä {a b:ℝ} (ha:0≤a) (hb:0≤b):=mul_nonneg ha hb
abbrev å {α} {s:Finset α} {f:α→ ℝ} (h:∀ x∈s,0≤f x):=Finset.sum_nonneg h
abbrev æ {α} {s:Finset α} {f:α→ ℝ} (h:∀ x∈s,0≤f x):=Finset.prod_nonneg h
abbrev ç {α} {s:Finset α} {f g:α→ ℝ} (h:∀ x∈s,f x≤g x):=Finset.sum_le_sum h
abbrev è {α} {s:Finset α} {f g:α→ ℝ} (h0:∀ x∈s,0≤f x) (h1:∀ x∈s,f x≤g x):=Finset.prod_le_prod h0 h1
abbrev é {a b c d:ℝ} (h1:a≤b) (h2:c≤d) (hc:0≤c) (hb:0≤b):=mul_le_mul h1 h2 hc hb
abbrev ê {a b:ℝ} (ha:0≤a) (h:a≤b) (n:ℕ):=pow_le_pow_left₀ ha h n
abbrev ë {n m:ℕ} (h:n∣m):=Nat.mul_div_cancel' h
abbrev ì {α} (f:α→ ℝ) (s:Finset α):=Finset.abs_sum_le_sum_abs f s
abbrev í (a:ℝ):=sq_nonneg a
abbrev î {a:ℝ} (ha:0≤a) (n:ℕ):=pow_nonneg ha n
abbrev ï (a:ℝ):=abs_nonneg a
abbrev ð {a b:ℝ} (h:a≤b):=exp_le_exp.mpr h
abbrev ñ {a b:ℝ} (ha:0<a) (h:a≤b):=log_le_log ha h
abbrev ò {a:ℝ} (ha:1≤a):=log_nonneg ha
abbrev ó (x:ℝ):=add_one_le_exp x
abbrev ô {a b c d:ℝ} (hb:0<b) (hd:0<d):=div_le_div_iff₀ (a:=a) (c:=c) hb hd
abbrev õ {a b c:ℝ} (hc:0<c):=le_div_iff₀ (a:=a) (b:=b) hc
abbrev ö {a b c:ℝ} (hc:0<c):=div_le_iff₀ (a:=a) (b:=b) hc
abbrev ø {a b:ℝ} (hb:0<b):=div_le_one (a:=a) hb
abbrev ù {α} (f g:α→ℕ) {s:Finset α} (h:∀ a∈s,f a∣g a):=Finset.prod_dvd_prod_of_dvd f g h
abbrev ú {α} (s t:Finset α) (f:α→ℕ) (h:s⊆t):=Finset.prod_dvd_prod_of_subset s t f h
abbrev û {α} {t:Finset α} {s:α→ℕ} {x:ℕ} (h:∀ i∈t,Coprime (s i) x):=Nat.coprime_prod_left_iff.mpr h
abbrev ü {α} {t:Finset α} {s:α→ℕ} {x:ℕ} (h:∀ i∈t,Coprime x (s i)):=Nat.coprime_prod_right_iff.mpr h
abbrev ý {α} (s:Finset α) (p:α→ Prop) [DecidablePred p] (f:α→ ℝ):=sum_filter_add_sum_filter_not s p f
abbrev þ:=(zero_le_one:0≤(1:ℝ))
abbrev ÿ {a:ℝ} (h:0≤a):=abs_of_nonneg h
abbrev Ā (a b:ℝ):=abs_add_le a b
abbrev ā (x:ℝ):=exp_pos x
abbrev Ă {a b:ℕ} (h:a∣b):=Nat.div_dvd_of_dvd h
abbrev ă {n:ℕ} (h:0<n):=Nat.totient_pos.mpr h
abbrev Ą (a b:ℕ):=dvd_mul_left a b
abbrev ą (a b:ℕ):=dvd_mul_right a b
abbrev Ć {α β} (f:α→ β) {a b:α} (h:a=b):=congrArg f h
abbrev ć:=DecidableEq
abbrev Ĉ:=@AntitoneOn
abbrev ĉ:=@Set.InjOn
abbrev Ċ:=@Set.Icc
abbrev ċ:=@Set.Ioo
abbrev Č:=@Set.Ici
abbrev č:=@MeasureTheory.Integrable.of_bound
abbrev Ď:=Real.log_two_lt_d9
abbrev ď {a:ℝ} (h:0≤a):=Nat.floor_le h
abbrev Đ (m:ℕ) {n:ℕ} (h:0<n):=Nat.mul_div_cancel_left m h
abbrev đ:=@Finset.mem_filter
abbrev Ē:=@Finset.mul_sum
abbrev ē:=@Finset.sum_mul
abbrev Ĕ:=@Finset.sum_filter
abbrev ĕ:=@Finset.sum_sub_distrib
abbrev Ė:=@Nat.cast_prod
abbrev ė:=@Nat.cast_mul
abbrev Ę:=@Nat.cast_one
abbrev ę:=@Nat.cast_zero
abbrev Ě:=@Finset.card_univ
abbrev ě:=@Fintype.mem_piFinset
abbrev Ĝ:=@nsmul_eq_mul
abbrev ĝ:=@one_mul
abbrev Ğ:=@mul_one
abbrev ğ:=@mul_zero
abbrev Ġ:=@zero_add
abbrev ġ:=@Finset.mem_Icc
abbrev Ģ:=@Nat.mem_primesLE
abbrev ģ:=@Finset.prod_const
abbrev Ĥ:=@Finset.prod_const_one
abbrev ĥ:=@Finset.sum_const
abbrev Ħ:=@abs_mul
abbrev ħ:=@abs_div
abbrev Ĩ:=@mul_assoc
abbrev ĩ:=@mul_comm
abbrev Ī:=@Finset.prod_inv_distrib
abbrev ī:=@Finset.prod_mul_distrib
abbrev Ĭ:=@Finset.prod_div_distrib
abbrev ĭ:=@Finset.prod_pow
abbrev Į:=@one_div
abbrev į:=@pow_zero
abbrev İ:=@Real.exp_nat_mul
abbrev ı:=@Real.exp_add
abbrev Ĳ:=@Finset.sum_comm
abbrev ĳ:=@Finset.prod_one_add
abbrev Ĵ:=@sub_add_sub_cancel
abbrev ĵ:=@true_and
abbrev Ķ:=@smul_eq_mul
abbrev ķ:=@Real.rpow_natCast
abbrev ĸ:=@div_mul_eq_mul_div
abbrev Ĺ:=@Nat.squarefree_iff_prime_squarefree
abbrev ĺ:=@Nat.squarefree_mul_iff
lemma Ų (m : ℕ) : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by ext k; simp; omega
lemma ŷ (N : ℕ) : ∏ p ∈ ϑ N, (p : ℝ) ≤ 4 ^ N := by
  have h : ∏ p ∈ ϑ N, p = primorial N := by
    rw [primorial]; exact â (by ext p; simp [mem_primesLE]) λ _ _ ↦ rfl
  simpa using (show ((∏ p ∈ ϑ N, p : ℕ) : ℝ) ≤ ((4 ^ N : ℕ) : ℝ) by exact_mod_cast h.symm ▸ _root_.primorial_le_four_pow N)
lemma ŉ {s : Ξ ℕ} (h : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, p).primeFactors = s ∧ (∏ p ∈ s, p).totient = ∏ p ∈ s, (p - 1) ∧ Squarefree (∏ p ∈ s, p) := by
  induction s using È with
  | empty => simp
  | @insert p t hpt ih =>
    have d := h p (Ù _ _); have f := λ q b ↦ h q (Ø b)
    obtain ⟨j, c, g⟩ := ih f
    have a : Coprime p (∏ q ∈ t, q) := ü λ q b ↦ (coprime_primes d (f q b)).mpr λ e ↦ hpt (e ▸ b)
    refine ⟨?_, ?_, ?_⟩
    · rw [prod_insert hpt, Nat.primeFactors_mul d.ne_zero (prod_pos λ q b ↦ (f q b).pos).ne', d.primeFactors, j, insert_eq]
    · rw [prod_insert hpt, totient_mul a, totient_prime d, c, prod_insert hpt]
    · rw [prod_insert hpt, ĺ]; exact ⟨a, d.squarefree, g⟩
lemma Ἁ (N : ℕ) : log (N + 1 : ℝ) ≤ ∑ n ∈ Icc 1 N, (1 : ℝ) / n := by
  induction N with
  | zero => simp
  | succ m ih =>
    rw [Ų, sum_insert (by simp)]
    have a : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have b := log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < (m : ℝ) + 2) a)
    rw [log_div (by positivity) a.ne'] at b
    have : ((m : ℝ) + 2) / ((m : ℝ) + 1) - 1 = 1 / ((m : ℝ) + 1) := by field_simp; ring
    rw [show ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 by push_cast; ring]; push_cast; linarith
lemma ŭ (m : ℕ) (a : 1 ≤ m) :
    (1 : ℝ) / ((m : ℝ) + 1) ≤ log ((m : ℝ) + 1) - log (m : ℝ) := by
  have b : (0 : ℝ) < m := by positivity
  have c := log_le_sub_one_of_pos (div_pos b (by positivity : (0 : ℝ) < (m : ℝ) + 1))
  rw [log_div b.ne' (by positivity)] at c
  have : (m : ℝ) / ((m : ℝ) + 1) - 1 = -(1 / ((m : ℝ) + 1)) := by field_simp; ring
  linarith
lemma ų (M N : ℕ) (a : M ≤ N) :
    ∑ n ∈ Ioc M N, (1 : ℝ) / n ≤ if M = 0 then log ((max N 1 : ℕ) : ℝ) + 1 else log ((N : ℝ) / M) := by
  induction N with
  | zero =>
    obtain rfl : M = 0 := by omega
    simp
  | succ m ih =>
    rcases eq_or_lt_of_le a with rfl | hlt
    · rw [Ioc_self, sum_empty, if_neg (Nat.succ_ne_zero m), div_self (by positivity), log_one]
    · rw [show Ioc M (m + 1) = insert (m + 1) (Ioc M m) by ext k; simp; omega, sum_insert (by simp)]
      have b := ih (by omega); split_ifs at b ⊢ with h0
      · subst h0; rcases Nat.eq_zero_or_pos m with rfl | c; · simp
        rw [max_eq_left c] at b; rw [max_eq_left (by omega : 1 ≤ m + 1)]
        have := ŭ m c; push_cast at b this ⊢; linarith
      · have c : 1 ≤ m := by omega
        have d : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
        have := ŭ m c
        rw [log_div (by positivity) d.ne'] at b ⊢; push_cast at b this ⊢; linarith
lemma ţ (B : ℕ) :
    (∑ p ∈ ϑ B, log (p : ℝ) / p ≤ 3 * (Nat.log 2 B + 1 : ℝ)) ∧
    (∑ p ∈ ϑ B, (1 : ℝ) / p ≤ 4 * log (log ((B + 3 : ℕ) : ℝ)) + 10) := by
  have n : log (4 : ℝ) = 2 * log 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num
  have g : ∀ k : ℕ, ∑ p ∈ ϑ (2 ^ (k + 1)) \ ϑ (2 ^ k), log (p : ℝ) / p ≤ 2 * log 4 := λ k ↦ by
    have u : ∑ p ∈ ϑ (2 ^ (k + 1)) \ ϑ (2 ^ k), log (p : ℝ) / p ≤ (∑ p ∈ ϑ (2 ^ (k + 1)), log (p : ℝ)) / (2 ^ k : ℝ) := by
      rw [sum_div]
      refine (ç λ p a ↦ ?_).trans (Ú sdiff_subset λ _ _ _ ↦ by positivity)
      simp only [mem_sdiff, Ģ, not_and] at a
      exact Þ (ò (by exact_mod_cast a.1.2.one_le)) (by positivity) (by exact_mod_cast (not_le.mp λ h ↦ a.2 h a.1.2).le)
    have w : ∑ p ∈ ϑ (2 ^ (k + 1)), log (p : ℝ) ≤ log 4 * (2 ^ (k + 1) : ℝ) := by
      have v := Chebyshev.theta_le_log4_mul_x (x := ((2 ^ (k + 1) : ℕ) : ℝ)) (by positivity)
      rw [Chebyshev.theta_eq_sum_primesLE_log] at v; simpa using v
    refine u.trans ((Ý w (by positivity)).trans ?_); rw [pow_succ]; field_simp; linarith
  have d : ∀ k : ℕ, 1 ≤ k → ∑ p ∈ ϑ (2 ^ (k + 1)) \ ϑ (2 ^ k), (1 : ℝ) / p ≤ 4 / k := λ k γ ↦ by
    have b : 0 < log 2 := log_pos (by norm_num); have t : (0 : ℝ) < k := by positivity
    have u : ∑ p ∈ ϑ (2 ^ (k + 1)) \ ϑ (2 ^ k), (1 : ℝ) / p ≤
        (∑ p ∈ ϑ (2 ^ (k + 1)) \ ϑ (2 ^ k), log (p : ℝ) / p) / (k * log 2) := by
      rw [sum_div]; refine ç λ p a ↦ ?_; simp only [mem_sdiff, Ģ, not_and] at a
      have y : (k : ℝ) * log 2 ≤ log (p : ℝ) := by rw [← log_pow]; exact ñ (by positivity) (by exact_mod_cast (not_le.mp λ h ↦ a.2 h a.1.2).le)
      have q : (0 : ℝ) < p := by exact_mod_cast a.1.2.pos
      rw [div_div, õ (mul_pos q (mul_pos t b))]; have : (1 : ℝ) / p * (p * (k * log 2)) = k * log 2 := by field_simp [q.ne']
      linarith
    refine u.trans ((Ý (g k) (mul_pos t b).le).trans ?_); rw [n]; field_simp [b.ne']; linarith
  set K := Nat.log 2 B
  have e : ϑ B ⊆ ϑ (2 ^ (K + 1)) := λ p a ↦
    Ö ⟨(Õ a).1.trans (Nat.lt_pow_succ_log_self (by norm_num) B).le, (Õ a).2⟩
  have c : ∀ f : ℕ → ℝ, ∑ p ∈ ϑ (2 ^ (K + 1)), f p = f 2 + ∑ k ∈ Icc 1 K, ∑ p ∈ ϑ (2 ^ (k + 1)) \ ϑ (2 ^ k), f p := λ f ↦ by
    have s : ϑ 2 = {2} := by ext p; simp only [Ģ, mem_singleton]; exact ⟨λ ⟨u, v⟩ ↦ le_antisymm u v.two_le, λ h ↦ by subst h; exact ⟨le_rfl, prime_two⟩⟩
    induction K with
    | zero => simp [s]
    | succ m ih =>
      rw [Ų, sum_insert (by simp)]
      have δ : ϑ (2 ^ (m + 1)) ⊆ ϑ (2 ^ (m + 2)) := λ p a ↦
        Ö ⟨(Õ a).1.trans (Nat.pow_le_pow_right (by norm_num) (by omega)), (Õ a).2⟩
      linarith [ih, sum_sdiff δ (f := f)]
  constructor
  · refine (Ú e λ _ _ _ ↦ by positivity).trans ((c _).trans_le ?_)
    have ζ : 2 * log (4 : ℝ) ≤ 3 := by linarith [Ď]
    refine (add_le_add (by linarith [Ď] : log (2 : ℝ) / 2 ≤ 3) (ç λ k _ ↦ (g k).trans ζ)).trans_eq ?_
    simp; ring
  · have ε : (3 : ℝ) ≤ ((B + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ B + 3)
    have α : 1 ≤ log ((B + 3 : ℕ) : ℝ) := by rw [le_log_iff_exp_le (by linarith)]; linarith [Real.exp_one_lt_d9]
    have o : (K : ℝ) ≤ 2 * log ((B + 3 : ℕ) : ℝ) := by
      rcases eq_or_ne B 0 with rfl | hB; · simp only [K, Nat.log_zero_right, ę]; linarith
      have : (K : ℝ) * log 2 ≤ log ((B + 3 : ℕ) : ℝ) := by rw [← log_pow]; exact ñ (by positivity) (by exact_mod_cast (Nat.pow_log_le_self 2 hB).trans (by omega : B ≤ B + 3))
      nlinarith [log_two_gt_d9]
    have β : ∑ k ∈ Icc 1 K, (1 : ℝ) / k ≤ log ((max K 1 : ℕ) : ℝ) + 1 := by
      simpa [show Icc 1 K = Ioc 0 K by ext j; simp; omega] using ų 0 K (zero_le K)
    have z : log ((max K 1 : ℕ) : ℝ) ≤ log (log ((B + 3 : ℕ) : ℝ)) + 1 := by
      have r : ((max K 1 : ℕ) : ℝ) ≤ 2 * log ((B + 3 : ℕ) : ℝ) := by rw [Nat.cast_max, Ę, max_le_iff]; exact ⟨o, by linarith⟩
      linarith [ñ (by exact_mod_cast (by omega : 0 < max K 1)) r, log_mul (by norm_num : (2 : ℝ) ≠ 0) (by linarith : log ((B + 3 : ℕ) : ℝ) ≠ 0), Ď]
    refine (Ú e λ _ _ _ ↦ by positivity).trans ((c _).trans_le ?_)
    have l : ∑ k ∈ Icc 1 K, (4 : ℝ) / k = 4 * ∑ k ∈ Icc 1 K, (1 : ℝ) / k := by rw [Ē]; exact á rfl λ _ _ ↦ by ring
    refine (add_le_add le_rfl (ç λ k γ ↦ d k (Í γ).1)).trans ?_
    rw [l]; simp only [Nat.cast_ofNat]; linarith
def ŏ (P : Ξ ℕ) (N : ℕ) : ℝ := ∑ m ∈ (Icc 1 N).filter (λ m ↦ ∀ p ∈ P, ¬ p ∣ m), (1 : ℝ) / m
lemma ἢ (P : Ξ ℕ) {M N : ℕ} (h : M ≤ N) : ŏ P M ≤ ŏ P N :=
  Ú (λ m hm ↦ by simp only [đ, ġ] at hm ⊢; exact ⟨⟨hm.1.1, hm.1.2.trans h⟩, hm.2⟩) λ _ _ _ ↦ by positivity
lemma Ἔ {P : Ξ ℕ} {p : ℕ} (a : p.Prime) (b : p ∉ P) (c : ∀ q ∈ P, q.Prime) (N : ℕ) :
    ŏ (insert p P) N = ŏ P N - (1 / (p : ℝ)) * ŏ P (N / p) := by
  have g := ý ((Icc 1 N).filter (λ m ↦ ∀ q ∈ P, ¬ q ∣ m)) (λ m ↦ p ∣ m) (f := λ m : ℕ ↦ (1 : ℝ) / m)
  have n : ∑ m ∈ ((Icc 1 N).filter (λ m ↦ ∀ q ∈ P, ¬ q ∣ m)).filter (λ m ↦ ¬ p ∣ m), (1 : ℝ) / m = ŏ (insert p P) N :=
    á (by ext m; simp only [đ, mem_insert]; exact ⟨λ ⟨⟨hI, j⟩, n⟩ ↦ ⟨hI, λ q d ↦ by rcases d with rfl | d; exact n; exact j q d⟩, λ ⟨hI, j⟩ ↦ ⟨⟨hI, λ q d ↦ j q (Or.inr d)⟩, j p (Or.inl rfl)⟩⟩) λ _ _ ↦ rfl
  have j : ∑ m ∈ ((Icc 1 N).filter (λ m ↦ ∀ q ∈ P, ¬ q ∣ m)).filter (λ m ↦ p ∣ m), (1 : ℝ) / m = (1 / (p : ℝ)) * ŏ P (N / p) := by
    rw [ŏ, Ē]
    refine sum_nbij' (· / p) (p * ·) ?_ ?_ (λ m e ↦ ë (Ë e).2) (λ k _ ↦ Đ k a.pos) λ m e ↦ by
      rw [show (m : ℝ) = (p : ℝ) * ((m / p : ℕ) : ℝ) by exact_mod_cast (ë (Ë e).2).symm]; ring
    · intro m e; simp only [đ, ġ] at e ⊢
      exact ⟨⟨div_pos (Â (by omega) e.2) a.pos, Nat.div_le_div_right e.1.1.2⟩, λ q d h ↦ e.1.2 q d (h.trans (Ă e.2))⟩
    · intro k l; simp only [đ, ġ] at l ⊢
      refine ⟨⟨⟨Nat.mul_pos a.pos l.1.1, (Nat.mul_le_mul_left p l.1.2).trans (Nat.mul_div_le N p)⟩, λ q d h ↦ ?_⟩, ą p k⟩
      rcases (c q d).dvd_mul.mp h with hqp | hqk
      · exact b (((a.eq_one_or_self_of_dvd q hqp).resolve_left (c q d).ne_one) ▸ d)
      · exact l.2 q d hqk
  rw [j, n] at g; change _ = ŏ P N at g; linarith
lemma Ŵ (P : Ξ ℕ) (a : ∀ q ∈ P, q.Prime) (N : ℕ) :
    (∏ p ∈ P, (1 - 1 / (p : ℝ))) * log (N + 1 : ℝ) ≤ ŏ P N ∧
    ŏ P N ≤ (∏ p ∈ P, (1 - 1 / (p : ℝ))) * (log ((max N 1 : ℕ) : ℝ) + 1) + 2 * ∑ p ∈ P, log (p : ℝ) / ((p : ℝ) - 1) := by
  induction P using È generalizing N with
  | empty =>
    simp only [prod_empty, ĝ, sum_empty, ğ, add_zero, ŏ, notMem_empty, IsEmpty.forall_iff, implies_true, filter_true]
    exact ⟨Ἁ N, by simpa [show Icc 1 N = Ioc 0 N by ext j; simp; omega] using ų 0 N (zero_le N)⟩
  | @insert p s hp ih =>
    have b := a p (Ù _ _); have r := λ q t ↦ a q (Ø t)
    rw [Ἔ b hp r N, prod_insert hp, sum_insert hp]
    have w : (2 : ℝ) ≤ p := by exact_mod_cast b.two_le
    have l : (0 : ℝ) ≤ 1 - 1 / (p : ℝ) := by linarith [show (1 : ℝ) / p ≤ 1 by rw [ø (by linarith)]; linarith]
    have k := ih r N
    constructor
    · have := Ü k.1 l
      have := Ü (ἢ s (À N p)) (by positivity : (0 : ℝ) ≤ 1 / p)
      nlinarith
    · have d : ŏ s N - ŏ s (N / p) ≤ log (p : ℝ) + 1 := by
        have g : ŏ s N - ŏ s (N / p) ≤ ∑ m ∈ Ioc (N / p) N, (1 : ℝ) / m := by
          dsimp only [ŏ]
          have o : (Icc 1 (N / p)).filter (λ m ↦ ∀ q ∈ s, ¬ q ∣ m) ⊆ (Icc 1 N).filter (λ m ↦ ∀ q ∈ s, ¬ q ∣ m) := λ m c ↦ by
            simp only [đ, ġ] at c ⊢; exact ⟨⟨c.1.1, c.1.2.trans (À N p)⟩, c.2⟩
          rw [← sum_sdiff o]
          have y : ((Icc 1 N).filter (λ m ↦ ∀ q ∈ s, ¬ q ∣ m)) \ ((Icc 1 (N / p)).filter (λ m ↦ ∀ q ∈ s, ¬ q ∣ m)) ⊆ Ioc (N / p) N := λ m c ↦ by
            simp only [mem_sdiff, đ, ġ, mem_Ioc] at c ⊢
            exact ⟨by by_contra h; exact c.2 ⟨⟨c.1.1.1, by omega⟩, c.1.2⟩, c.1.1.2⟩
          linarith [Ú y (f := λ m : ℕ ↦ (1 : ℝ) / m) λ _ _ _ ↦ by positivity]
        refine g.trans ((ų (N / p) N (À N p)).trans ?_)
        split_ifs with h0
        · have v : N < p := by by_contra hge; exact (div_pos (not_lt.mp hge) b.pos).ne' h0
          linarith [ñ (by exact_mod_cast (by omega : 0 < max N 1)) (by exact_mod_cast max_le v.le b.one_le : ((max N 1 : ℕ) : ℝ) ≤ p)]
        · have x : 1 ≤ N / p := ϰ h0
          have u : (0 : ℝ) < N := by exact_mod_cast (Nat.lt_of_lt_of_le x (À N p))
          have h : (N : ℝ) / ((N / p : ℕ) : ℝ) ≤ 2 * p := by
            rw [ö (by positivity)]; have := Nat.div_add_mod N p; have := mod_lt N b.pos
            exact_mod_cast (by nlinarith : N ≤ 2 * p * (N / p))
          linarith [ñ (by positivity) h, log_mul (by norm_num : (2 : ℝ) ≠ 0) (by linarith : (p : ℝ) ≠ 0), Ď]
      have n : (1 / (p : ℝ)) * (log (p : ℝ) + 1) ≤ 2 * (log (p : ℝ) / ((p : ℝ) - 1)) := by
        rw [mul_div_assoc', one_div_mul_eq_div, ô (by linarith) (by linarith)]
        rcases eq_or_lt_of_le b.two_le with rfl | hp3
        · norm_num; linarith [log_two_gt_d9]
        · have : (3 : ℝ) ≤ p := by exact_mod_cast hp3
          have : (1 : ℝ) ≤ log (p : ℝ) := by rw [le_log_iff_exp_le (by linarith)]; linarith [Real.exp_one_lt_d9]
          nlinarith
      have e : 0 ≤ ∑ q ∈ s, log (q : ℝ) / ((q : ℝ) - 1) :=
        å λ q t ↦ by
          have : (2 : ℝ) ≤ q := by exact_mod_cast (r q t).two_le
          exact ã (ò (by linarith)) (by linarith)
      have := Ü k.2 l
      have := Ü d (by positivity : (0 : ℝ) ≤ 1 / p)
      have : (0 : ℝ) ≤ 1 / p := by positivity
      nlinarith
abbrev ŀ (K N : ℕ) := (Icc 1 N).filter (λ n ↦ Squarefree n ∧ n.Coprime K)
def Ş (K N : ℕ) : ℝ := ∑ n ∈ ŀ K N, (1 : ℝ) / n.totient
lemma Ō (n : ℕ) (a : n ≠ 0) :
    (n.totient : ℝ) / n = ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)) := by
  have h := Ć ((↑) : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors n); push_cast at h
  have b : (n.totient : ℝ) = (n : ℝ) * ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)) := by simpa [one_sub_div, Rat.cast_prod] using h
  rw [b, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr a)]
lemma ś {n : ℕ} (a : Squarefree n) :
    (1 : ℝ) / n.totient = (1 / (n : ℝ)) * ∑ d ∈ n.divisors, (1 : ℝ) / d.totient := by
  have c : n ≠ 0 := a.ne_zero
  have o : (n : ℝ) / n.totient = ∏ p ∈ n.primeFactors, (1 + 1 / ((p : ℝ) - 1)) := by
    rw [← inv_div, Ō n c, ← Ī]
    refine â rfl λ p b ↦ by
      have : (2 : ℝ) ≤ p := by exact_mod_cast (ϱ b).two_le
      field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]; ring
  have m : ∏ p ∈ n.primeFactors, (1 + 1 / ((p : ℝ) - 1)) = ∑ d ∈ n.divisors, (1 : ℝ) / d.totient := by
    rw [ĳ]
    refine sum_nbij (λ s ↦ ∏ p ∈ s, p) ?_ ?_ ?_ λ s j ↦ ?_
    · intro s j; exact mem_divisors.mpr ⟨(ϵ a) ▸ ú _ _ id (Ó j), c⟩
    · intro s₁ h s₂ g k
      rw [← (ŉ λ p b ↦ ϱ (Ó h b)).1,
        ← (ŉ λ p b ↦ ϱ (Ó g b)).1]; exact Ć Nat.primeFactors k
    · intro d l; obtain ⟨f, _⟩ := mem_divisors.mp (mem_coe.mp l)
      exact ⟨d.primeFactors, mem_coe.mpr (Ô (Nat.primeFactors_mono f c)), ϵ (a.squarefree_of_dvd f)⟩
    · have e : ∀ p ∈ s, p.Prime := λ _ b ↦ ϱ (Ó j b)
      rw [(ŉ e).2.1, Ė, Į, ← Ī]
      exact â rfl λ p b ↦ by rw [cast_sub (e p b).one_le, Ę, Į]
  rw [← m, ← o]; field_simp [Nat.cast_ne_zero.mpr c]
lemma ŵ (K a N : ℕ) (e : 1 ≤ K) (c : 2 ≤ a)
    (b : ∀ p : ℕ, p.Prime → p ≤ a → p ∣ K) :
    ŏ K.primeFactors N ≤ Ş K N ∧ Ş K N ≤ (1 + 2 / (a : ℝ)) * ŏ K.primeFactors N := by
  have ζ : ∀ m : ℕ, (∀ p ∈ K.primeFactors, ¬ p ∣ m) ↔ m.Coprime K := λ m ↦ by
    rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one]
    exact ⟨λ h ↦ by_contra λ h0 ↦ by obtain ⟨p, g, z⟩ := Nat.exists_prime_and_dvd h0; exact h p (mem_primeFactors.mpr ⟨g, z.trans (Ä K m), by omega⟩) (z.trans (Å K m)),
      λ h p g υ ↦ (ϱ g).not_dvd_one (h ▸ ς (ϖ g) υ)⟩
  set S := ŀ K N; set C := (Icc 1 N).filter (λ m ↦ m.Coprime K)
  have l : ŏ K.primeFactors N = ∑ m ∈ C, (1 : ℝ) / m := by dsimp only [ŏ, C]; congr 1; ext m; simp only [đ, ζ]
  constructor
  · rw [l, Ş]
    let u : ℕ → ℕ := λ m ↦ ∏ p ∈ m.primeFactors, p
    have γ : ∀ m ∈ C, u m ∈ S := λ m ν ↦ by
      simp only [C, S, đ, ġ] at ν ⊢; have y := Nat.prod_primeFactors_dvd m
      have v : ∀ p ∈ m.primeFactors, p.Prime := λ _ g ↦ ϱ g
      exact ⟨⟨prod_pos λ p g ↦ (v p g).pos, (Â (by omega) y).trans ν.1.2⟩, (ŉ v).2.2, ν.2.coprime_dvd_left y⟩
    rw [← sum_fiberwise_of_maps_to γ]; refine ç λ n o ↦ ?_
    have ψ : n ≠ 0 := (Ë o).2.1.ne_zero
    have ι : ∀ (P : Ξ ℕ), (∀ p ∈ P, p.Prime) → ∀ M : ℕ, ∑ q ∈ (Icc 1 M).filter (λ q ↦ q.primeFactors ⊆ P), (1 : ℝ) / q ≤ ∏ p ∈ P, (1 - 1 / (p : ℝ))⁻¹ := by
      intro P; induction P using È with
      | empty =>
        intro _ M; simp only [prod_empty]
        have θ : (Icc 1 M).filter (λ q ↦ q.primeFactors ⊆ ∅) ⊆ {1} := λ q σ ↦ by
          simp only [đ, ġ, subset_empty, mem_singleton] at σ ⊢; by_contra H
          obtain ⟨p, g, z⟩ := Nat.exists_prime_and_dvd H
          exact notMem_empty p (σ.2 ▸ mem_primeFactors.mpr ⟨g, z, by omega⟩)
        exact (Ú θ λ _ _ _ ↦ by positivity).trans (by simp)
      | @insert p s hps ih =>
        intro v M; have w := v p (Ù _ _); have Z := λ q σ ↦ v q (Ø σ)
        let f : ℕ × ℕ → ℕ := λ x ↦ p ^ x.1 * x.2
        have T : (Icc 1 M).filter (λ q ↦ q.primeFactors ⊆ insert p s) ⊆ ((range (M + 1)) ×ˢ (Icc 1 M).filter (λ r ↦ r.primeFactors ⊆ s)).image f := λ q σ ↦ by
          simp only [đ, ġ] at σ; set k := q.factorization p; set r := q / p ^ k
          have φ : p ^ k ∣ q := Nat.ordProj_dvd q p; have B : p ^ k * r = q := ë φ
          have h9 : k < M + 1 := by have := Nat.lt_two_pow_self (n := k); have := Nat.pow_le_pow_left w.two_le k; have := Â (by omega) φ; omega
          have L : r.primeFactors ⊆ s := λ t W ↦ by
            rcases mem_insert.mp (σ.2 (Nat.primeFactors_mono (Ă φ) (by omega) W)) with rfl | hts
            · exfalso
              have O : t ^ (k + 1) ∣ q := by rw [pow_succ, ← B]; exact mul_dvd_mul_left _ (ϖ W)
              have := (w.pow_dvd_iff_le_factorization (by omega)).mp O; omega
            · exact hts
          exact mem_image.mpr ⟨(k, r), Ð ⟨mem_range.mpr h9, Ì ⟨Î ⟨div_pos (Â (by omega) φ) (pow_pos w.pos _), (À q _).trans σ.1.2⟩, L⟩⟩, B⟩
        have k1 : (2 : ℝ) ≤ p := by exact_mod_cast w.two_le
        have D : 0 < 1 - 1 / (p : ℝ) := by linarith [show (1 : ℝ) / p ≤ 1 / 2 by rw [ô (by linarith) (by norm_num)]; linarith]
        have E : ∑ k ∈ range (M + 1), ((1 : ℝ) / p) ^ k ≤ (1 - 1 / (p : ℝ))⁻¹ := by
          rw [geom_sum_eq (by linarith : (1 : ℝ) / p ≠ 1), div_eq_mul_inv, show ((1 : ℝ) / p) ^ (M + 1) - 1 = -(1 - ((1 : ℝ) / p) ^ (M + 1)) by ring, show (1 : ℝ) / p - 1 = -(1 - 1 / (p : ℝ)) by ring, inv_neg, neg_mul_neg]
          exact mul_le_of_le_one_left (inv_nonneg.mpr D.le) (by linarith [î (by positivity : (0 : ℝ) ≤ 1 / p) (M + 1)])
        have ε : ∑ x ∈ (range (M + 1)) ×ˢ (Icc 1 M).filter (λ r ↦ r.primeFactors ⊆ s), (1 : ℝ) / f x =
            (∑ k ∈ range (M + 1), ((1 : ℝ) / p) ^ k) * ∑ r ∈ (Icc 1 M).filter (λ r ↦ r.primeFactors ⊆ s), (1 : ℝ) / r := by
          rw [sum_product, ē]; exact á rfl λ k _ ↦ by rw [Ē]; exact á rfl λ r _ ↦ by dsimp only [f]; push_cast; rw [one_div_pow]; ring
        refine (Ú T λ _ _ _ ↦ by positivity).trans ((sum_image_le_of_nonneg λ _ _ ↦ by positivity).trans ?_)
        rw [ε, prod_insert hps]; exact é E (ih Z M) (å λ _ _ ↦ by positivity) (inv_nonneg.mpr D.le)
    have Q : (C.filter (λ m ↦ u m = n)).image (· / n) ⊆ (Icc 1 N).filter (λ q ↦ q.primeFactors ⊆ n.primeFactors) := λ q σ ↦ by
      obtain ⟨m, ν, rfl⟩ := mem_image.mp σ; obtain ⟨h7, A⟩ := Ë ν
      have h6 := Í (Ë h7).1; have χ : n ∣ m := A ▸ Nat.prod_primeFactors_dvd m
      refine Ì ⟨Î ⟨div_pos (Â (by omega) χ) (ϰ ψ), (À m n).trans h6.2⟩, λ p g ↦ ?_⟩
      have υ := Nat.primeFactors_mono (Ă χ) (by omega) g
      exact mem_primeFactors.mpr ⟨ϱ υ, A ▸ à _ υ, ψ⟩
    have ξ : ĉ (· / n) (C.filter (λ m ↦ u m = n) : Set ℕ) := λ V h5 U h4 ω ↦ by
      have H : n ∣ V := (Ë h5).2 ▸ (Nat.prod_primeFactors_dvd V : u V ∣ V)
      have h2 : n ∣ U := (Ë h4).2 ▸ (Nat.prod_primeFactors_dvd U : u U ∣ U)
      dsimp only at ω; rw [← ë H, ← ë h2, ω]
    have R : ∑ m ∈ C.filter (λ m ↦ u m = n), (1 : ℝ) / m = (1 / (n : ℝ)) * ∑ q ∈ (C.filter (λ m ↦ u m = n)).image (· / n), (1 : ℝ) / q := by
      rw [sum_image ξ, Ē]; refine á rfl λ m ν ↦ ?_
      have χ : n ∣ m := (Ë ν).2 ▸ (Nat.prod_primeFactors_dvd m : u m ∣ m)
      rw [show (m : ℝ) = (n : ℝ) * ((m / n : ℕ) : ℝ) by exact_mod_cast (ë χ).symm]; ring
    rw [R]
    refine (Ü ((Ú Q λ _ _ _ ↦ by positivity).trans (ι n.primeFactors (λ _ g ↦ ϱ g) N)) (by positivity)).trans_eq ?_
    rw [Ī, ← Ō n ψ]; field_simp [Nat.cast_ne_zero.mpr ψ]
  · rw [l, Ş]
    have G : S ⊆ C := λ n o ↦ Ì ⟨(Ë o).1, (Ë o).2.2⟩
    have τ : ∑ n ∈ S, (1 : ℝ) / n.totient = ∑ d ∈ S, (1 / ((d : ℝ) * d.totient)) * ∑ m ∈ S.filter (λ m ↦ d * m ∈ S), (1 : ℝ) / m := by
      have H : ∑ n ∈ S, (1 : ℝ) / n.totient = ∑ n ∈ S, ∑ d ∈ S, if d ∣ n then (1 : ℝ) / ((n : ℝ) * d.totient) else 0 := by
        refine á rfl λ n o ↦ ?_; rw [ś (Ë o).2.1, Ē, ← Ĕ]
        refine á ?_ λ _ _ ↦ by ring
        ext d; simp only [đ, mem_divisors]
        refine ⟨λ ⟨α, _⟩ ↦ ⟨?_, α⟩, λ ⟨_, α⟩ ↦ ⟨α, (Ë o).2.1.ne_zero⟩⟩
        simp only [S, đ, ġ] at o ⊢
        exact ⟨⟨Nat.pos_of_dvd_of_pos α (by omega), (Â (by omega) α).trans o.1.2⟩, o.2.1.squarefree_of_dvd α, o.2.2.coprime_dvd_left α⟩
      rw [H, Ĳ]; refine á rfl λ d α ↦ ?_; rw [← Ĕ, Ē]
      refine sum_nbij' (· / d) (d * ·) ?_ (λ m ν ↦ Ì ⟨(Ë ν).2, ą d m⟩)
        (λ n o ↦ ë (Ë o).2) (λ m _ ↦ Đ m (Í (Ë α).1).1) λ n o ↦ by
          rw [show (n : ℝ) = (d : ℝ) * ((n / d : ℕ) : ℝ) by exact_mod_cast (ë (Ë o).2).symm]; ring
      intro n o; obtain ⟨κ, F⟩ := Ë o
      have h3 : n / d ∈ S := by
        simp only [S, đ, ġ] at κ α ⊢; have y := Ă F
        exact ⟨⟨div_pos (Â (by omega) F) (by omega), (À n d).trans κ.1.2⟩, κ.2.1.squarefree_of_dvd y, κ.2.2.coprime_dvd_left y⟩
      exact Ì ⟨h3, (ë F).symm ▸ κ⟩
    have η : ∑ d ∈ S, (1 : ℝ) / ((d : ℝ) * d.totient) ≤ 1 + 2 / (a : ℝ) := by
      set P := (ϑ N).filter (λ p ↦ a < p)
      have β : ∀ p ∈ P, p.Prime := λ p g ↦ (Õ (Ë g).1).2
      have δ : ∑ d ∈ S, (1 : ℝ) / ((d : ℝ) * d.totient) ≤ ∏ p ∈ P, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
        rw [ĳ]
        have θ : S ⊆ P.powerset.image (λ s ↦ ∏ p ∈ s, p) := λ d α ↦ by
          simp only [S, đ, ġ] at α
          refine mem_image.mpr ⟨d.primeFactors, Ô λ p g ↦ ?_, ϵ α.2.1⟩
          have w := ϱ g; have z := ϖ g
          refine Ì ⟨Ö ⟨(Â (by omega) z).trans α.1.2, w⟩, by_contra λ h8 ↦
            w.not_dvd_one (α.2.2.gcd_eq_one ▸ ς z (b p w (not_lt.mp h8)))⟩
        have ξ : ĉ (λ s ↦ ∏ p ∈ s, p) (P.powerset : Set (Ξ ℕ)) := λ s₁ Y s₂ X ω ↦ by
          rw [← (ŉ λ p g ↦ β p (Ó Y g)).1, ← (ŉ λ p g ↦ β p (Ó X g)).1]; exact Ć Nat.primeFactors ω
        refine (Ú θ λ _ _ _ ↦ by positivity).trans ?_; rw [sum_image ξ]
        refine ç λ s Z ↦ le_of_eq ?_; have v := λ p g ↦ β p (Ó Z g)
        rw [(ŉ v).2.1, Ė, Ė, ← ī, Į, ← Ī]
        exact â rfl λ p g ↦ by rw [cast_sub (v p g).one_le, Ę, Į]
      have J : ∑ m ∈ Ioc a N, (1 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) ≤ 1 / (a : ℝ) := by
        have k0 : ∀ n, a ≤ n → ∑ m ∈ Ioc a n, (1 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) = 1 / (a : ℝ) - 1 / (n : ℝ) := λ n o ↦ by
          induction n with
          | zero => omega
          | succ j ihj =>
            rcases eq_or_lt_of_le o with rfl | hlt; · simp
            rw [show Ioc a (j + 1) = insert (j + 1) (Ioc a j) by ext m; simp; omega, sum_insert (by simp), ihj (by omega)]
            have hj : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
            push_cast; field_simp [hj.ne', show (j : ℝ) + 1 ≠ 0 by linarith]; ring
        rcases le_or_gt N a with hND | hND
        · rw [show Ioc a N = ∅ by ext m; simp; omega, sum_empty]; positivity
        · rw [k0 N hND.le]; linarith [show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity]
      have ρ : exp (1 / (a : ℝ)) ≤ 1 + 2 / (a : ℝ) := by
        have k3 : (2 : ℝ) ≤ a := by exact_mod_cast c
        have W : 1 / (a : ℝ) ≤ 1 / 2 := by rw [ô (by linarith) (by norm_num)]; linarith
        have H : 1 - 1 / (a : ℝ) ≤ (exp (1 / (a : ℝ)))⁻¹ := by have := ó (-(1 / (a : ℝ))); rw [exp_neg] at this; linarith
        refine ((le_inv_comm₀ (by linarith) (ā _)).mp H).trans ?_; rw [inv_le_iff_one_le_mul₀' (by linarith)]
        have : (0 : ℝ) < 1 / (a : ℝ) := by positivity
        have : 2 / (a : ℝ) = 2 * (1 / (a : ℝ)) := by ring
        nlinarith
      refine δ.trans ((è (λ p g ↦ by
          have : (2 : ℝ) ≤ p := by exact_mod_cast (β p g).two_le
          linarith [ã þ (by nlinarith : (0 : ℝ) ≤ (p : ℝ) * ((p : ℝ) - 1))])
        λ p _ ↦ by linarith [ó (1 / ((p : ℝ) * ((p : ℝ) - 1)))]).trans ((exp_sum _ _).symm.trans_le ((ð
          ((Ú (λ p g ↦ mem_Ioc.mpr ⟨(Ë g).2, (Õ (Ë g).1).1⟩)
            λ m ν _ ↦ ã þ (by
              have : (2 : ℝ) ≤ m := by exact_mod_cast (by have := (mem_Ioc.mp ν).1; omega : 2 ≤ m)
              nlinarith)).trans J)).trans ρ)))
    rw [τ]
    exact (ç λ _ _ ↦ Ü (Ú ((filter_subset _ _).trans G) λ _ _ _ ↦ by positivity) (by positivity)).trans
      ((sum_mul _ _ _).symm.trans_le (Û η (å λ _ _ ↦ by positivity)))
lemma Ἐ {a b : ℝ} (d : 0 ≤ a) (c : a ≤ b) (k : ℕ) :
    (k : ℝ) / (k + 1 : ℝ) * (b ^ (k + 1) - a ^ (k + 1)) ≤ b * (b ^ k - a ^ k) := by
  rw [ĸ, ö (by positivity)]
  suffices h : (k + 1 : ℝ) * b * a ^ k ≤ b ^ (k + 1) + k * a ^ (k + 1) by nlinarith [pow_succ' b k]
  induction k with
  | zero => simp
  | succ m ih =>
    have j := ä (by linarith : 0 ≤ b - a) (sub_nonneg.mpr (ê d c (m + 1)))
    have g := Ü ih d
    have f : a * ((m + 1 : ℝ) * b * a ^ m) = (m + 1 : ℝ) * b * a ^ (m + 1) := by rw [pow_succ']; ring
    have e : a * (b ^ (m + 1) + m * a ^ (m + 1)) = a * b ^ (m + 1) + m * a ^ (m + 1 + 1) := by rw [pow_succ' a (m + 1)]; ring
    rw [pow_succ' b (m + 1), pow_succ' a (m + 1)]; push_cast; nlinarith
lemma ἔ {K c : ℕ} (e : 1 ≤ K) (d : 2 ≤ c)
    (b : ∀ p : ℕ, p.Prime → p ≤ c → p ∣ K) (N k : ℕ) :
    let E₀ := 1 + ∑ p ∈ K.primeFactors, log (p : ℝ) / ((p : ℝ) - 1)
    let cK := (K.totient : ℝ) / K
    ∑ n ∈ ŀ K N, (log (n : ℝ)) ^ k / n.totient ≤
      (1 + 2 * ((k + 1 : ℕ) : ℝ) / c) * cK * (log ((max N 1 : ℕ) : ℝ)) ^ (k + 1) / (k + 1 : ℝ) + 4 * E₀ * (log ((max N 1 : ℕ) : ℝ)) ^ k := by
  intro E₀ cK
  have o : ∀ p ∈ K.primeFactors, p.Prime := λ _ y ↦ ϱ y
  have g : ∏ p ∈ K.primeFactors, (1 - 1 / (p : ℝ)) = cK := (Ō K (by omega)).symm
  have x : 1 ≤ E₀ := le_add_of_nonneg_right (å λ p y ↦ by
    have : (2 : ℝ) ≤ p := by exact_mod_cast (o p y).two_le
    exact ã (ò (by linarith)) (by linarith))
  have s : ∀ m : ℕ, cK * log (m + 1 : ℝ) ≤ Ş K m := λ m ↦ (g ▸ (Ŵ K.primeFactors o m).1).trans (ŵ K c m e d b).1
  have h : ∀ m : ℕ, Ş K m ≤ (1 + 2 / (c : ℝ)) * cK * log ((max m 1 : ℕ) : ℝ) + 4 * E₀ := λ m ↦ by
    have ζ := (Ŵ K.primeFactors o m).2; rw [g] at ζ
    have ι : (2 : ℝ) ≤ c := by exact_mod_cast d
    have : 2 / (c : ℝ) ≤ 1 := by rw [ø (by linarith)]; linarith
    have ε : cK ≤ 1 := by dsimp only [cK]; rw [ø (by positivity)]; exact_mod_cast totient_le K
    have γ : ŏ K.primeFactors m ≤ cK * log ((max m 1 : ℕ) : ℝ) + 2 * E₀ := by dsimp only [E₀] at ζ ⊢; linarith
    have := (ŵ K c m e d b).2.trans (Ü γ (by positivity))
    nlinarith
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [į, pow_one, ę, Ġ, Ę, Ğ, div_one]; exact h N
  · rcases le_or_gt N 1 with hN1 | hN2
    · rw [sum_eq_zero λ n η ↦ by
        have := Í (Ë η).1
        have : n = 1 := by omega
        simp [this, zero_pow hk0]]
      have : 0 ≤ log ((max N 1 : ℕ) : ℝ) := ò (by exact_mod_cast le_max_right N 1); positivity
    · let a : ℕ → ℝ := λ m ↦ if Squarefree m ∧ m.Coprime K then (1 : ℝ) / m.totient else 0
      have l : ∀ m, Ş K m = ∑ j ∈ Icc 1 m, a j := λ m ↦ by dsimp only [Ş, a]; rw [Ĕ]
      have w : ∑ n ∈ ŀ K N, (log (n : ℝ)) ^ k / n.totient = ∑ m ∈ Icc 1 N, a m * (log (m : ℝ)) ^ k := by
        rw [Ĕ]; exact á rfl λ _ _ ↦ by dsimp only [a]; split_ifs <;> ring
      have q : ∀ M : ℕ, 1 ≤ M → ∑ m ∈ Icc 1 M, a m * (log (m : ℝ)) ^ k =
          Ş K M * (log (M : ℝ)) ^ k - ∑ m ∈ Icc 1 (M - 1), Ş K m * ((log (m + 1 : ℝ)) ^ k - (log (m : ℝ)) ^ k) := λ M θ ↦ by
        induction M with
        | zero => omega
        | succ j ih =>
          rcases Nat.eq_zero_or_pos j with rfl | hj; · simp [zero_pow hk0]
          rw [Ų, sum_insert (by simp), ih hj, Nat.add_sub_cancel, show Icc 1 j = insert j (Icc 1 (j - 1)) by ext m; simp; omega, sum_insert (by simp; omega)]
          have β : Ş K (j + 1) = Ş K j + a (j + 1) := by rw [l, l, Ų, sum_insert (by simp)]; ring
          rw [β]; push_cast; ring
      rw [w, q N (by omega), max_eq_left (by omega : 1 ≤ N)]
      have t : (k : ℝ) / (k + 1 : ℝ) * (log (N : ℝ)) ^ (k + 1) ≤ ∑ m ∈ Icc 1 (N - 1), log (m + 1 : ℝ) * ((log (m + 1 : ℝ)) ^ k - (log (m : ℝ)) ^ k) := by
        have f : ∀ M : ℕ, 1 ≤ M → ∑ m ∈ Icc 1 (M - 1), ((log (m + 1 : ℝ)) ^ (k + 1) - (log (m : ℝ)) ^ (k + 1)) = (log (M : ℝ)) ^ (k + 1) := λ M θ ↦ by
          induction M with
          | zero => omega
          | succ j ih =>
            rcases Nat.eq_zero_or_pos j with rfl | hj; · simp [zero_pow (Nat.succ_ne_zero k)]
            rw [Nat.add_sub_cancel, show Icc 1 j = insert j (Icc 1 (j - 1)) by ext m; simp; omega, sum_insert (by simp; omega), ih hj]; push_cast; ring
        rw [← f N (by omega), Ē]
        exact ç λ m z ↦ by
          have r : (1 : ℝ) ≤ m := by exact_mod_cast (Í z).1
          exact Ἐ (ò r) (ñ (by linarith) (by linarith)) k
      have u : cK * ((k : ℝ) / (k + 1 : ℝ) * (log (N : ℝ)) ^ (k + 1)) ≤ ∑ m ∈ Icc 1 (N - 1), Ş K m * ((log (m + 1 : ℝ)) ^ k - (log (m : ℝ)) ^ k) := by
        refine (Ü t (by positivity)).trans ?_; rw [Ē]
        refine ç λ m z ↦ ?_; have r : (1 : ℝ) ≤ m := by exact_mod_cast (Í z).1
        rw [← Ĩ]; exact Û (s m) (sub_nonneg.mpr (ê (ò r) (ñ (by linarith) (by linarith)) k))
      have v := h N; rw [max_eq_left (by omega : 1 ≤ N)] at v
      have δ := Û v (î (ò (show (1 : ℝ) ≤ N by exact_mod_cast (by omega : 1 ≤ N))) k)
      have α : ((1 + 2 / (c : ℝ)) * cK * log (N : ℝ) + 4 * E₀) * (log (N : ℝ)) ^ k - cK * ((k : ℝ) / (k + 1 : ℝ) * (log (N : ℝ)) ^ (k + 1)) =
          (1 + 2 * ((k + 1 : ℕ) : ℝ) / c) * cK * (log (N : ℝ)) ^ (k + 1) / (k + 1 : ℝ) + 4 * E₀ * (log (N : ℝ)) ^ k := by
        have : (k : ℝ) + 1 ≠ 0 := by positivity
        have : (c : ℝ) ≠ 0 := by positivity
        push_cast; rw [pow_succ]; field_simp; ring
      linarith
lemma ἒ (a : ℝ) (c : 0 ≤ a) (b : a ≤ 1) (v : ℝ) :
    ∫ l in ċ (0 : ℝ) 1, (if l < a then v else 0) = a * v := by
  rw [show (λ l : ℝ ↦ if l < a then v else 0) = (Set.Iio a).indicator (λ _ ↦ v) by ext l; simp [Set.indicator],
    integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio, setIntegral_const, Ķ,
    show Set.Iio a ∩ ċ (0 : ℝ) 1 = ċ 0 a by ext l; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioo]; exact ⟨λ ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, λ ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans_le b⟩⟩,
    Measure.real, volume_Ioo, ENNReal.toReal_ofReal (by linarith)]; ring
def Ť (h : ℝ → ℝ) (M l : ℝ) : ℝ := sSup ({0} ∪ {u ∈ Ċ 0 M | l < h u})
lemma ἓ {h : ℝ → ℝ} {M : ℝ} (b : 0 < M) (a : Ĉ h (Č 0)) :
    (∀ l, 0 ≤ Ť h M l ∧ Ť h M l ≤ M) ∧ Antitone (Ť h M) ∧
    (∀ {l u}, 0 ≤ u → u < Ť h M l → l < h u) ∧ (∀ {l u}, u ∈ Ċ 0 M → l < h u → u ≤ Ť h M l) := by
  have c : ∀ l, BddAbove ({0} ∪ {u ∈ Ċ 0 M | l < h u}) := λ _ ↦ ⟨M, λ u d ↦ by rcases d with rfl | ⟨⟨_, h2⟩, _⟩; exact b.le; exact h2⟩
  have e : ∀ l, ({0} ∪ {u ∈ Ċ 0 M | l < h u}).Nonempty := λ _ ↦ ⟨0, Or.inl rfl⟩
  refine ⟨λ l ↦ ⟨le_csSup (c l) (Or.inl rfl), csSup_le (e l) λ u d ↦ by rcases d with rfl | ⟨⟨_, h2⟩, _⟩; exact b.le; exact h2⟩,
    λ j g m ↦ csSup_le_csSup (c j) (e g) λ u d ↦ by rcases d with rfl | ⟨h1, h2⟩; exact Or.inl rfl; exact Or.inr ⟨h1, m.trans_lt h2⟩,
    λ {l u} d hlt ↦ by obtain ⟨v, k, f⟩ := (lt_csSup_iff (c l) (e l)).mp hlt; rcases k with rfl | ⟨⟨hv0, _⟩, hlv⟩; linarith; exact hlv.trans_le (a d hv0 f.le),
    λ {l u} d hlt ↦ le_csSup (c l) (Or.inr ⟨d, hlt⟩)⟩
lemma Ÿ {h : ℝ → ℝ} {M : ℝ} (f : 0 < M)
    (c : Measurable h) (e : ∀ u, 0 ≤ h u ∧ h u ≤ 1)
    (d : Ĉ h (Č 0)) (b : ∀ u, u < 0 ∨ M ≤ u → h u = 0) (k : ℕ) :
    ∫ l in ċ (0 : ℝ) 1, (Ť h M l) ^ (k + 1) / (k + 1 : ℝ) = ∫ u : ℝ, u ^ k * h u := by
  obtain ⟨m, _, g, j⟩ := ἓ f d
  have t : ∫ u in Ċ (0 : ℝ) M, ∫ l in ċ (0 : ℝ) 1, (if l < h u then u ^ k else 0) =
      ∫ l in ċ (0 : ℝ) 1, ∫ u in Ċ (0 : ℝ) M, (if l < h u then u ^ k else 0) := by
    have : IsFiniteMeasure (volume.restrict (Ċ (0 : ℝ) M)) := ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
    have : IsFiniteMeasure (volume.restrict (ċ (0 : ℝ) 1)) := ⟨by rw [Measure.restrict_apply_univ, volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
    refine integral_integral_swap (č (Measurable.ite (measurableSet_lt measurable_snd (c.comp measurable_fst)) (measurable_fst.pow_const k) measurable_const).aestronglyMeasurable (M ^ k) ?_)
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Ioo)] with p hp
    dsimp only [Function.uncurry]; rw [norm_eq_abs]; split_ifs
    · rw [ÿ (î hp.1.1 k)]; exact ê hp.1.1 hp.1.2 k
    · rw [abs_zero]; positivity
  have q : ∫ u in Ċ (0 : ℝ) M, ∫ l in ċ (0 : ℝ) 1, (if l < h u then u ^ k else 0) = ∫ u : ℝ, u ^ k * h u := by
    simp_rw [show ∀ u, ∫ l in ċ (0 : ℝ) 1, (if l < h u then u ^ k else 0) = u ^ k * h u from λ u ↦ by rw [ἒ (h u) (e u).1 (e u).2, mul_comm]]
    rw [← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Filter.Eventually.of_forall λ u ↦ ?_)
    by_cases hu : u ∈ Ċ 0 M; · simp [Set.indicator_of_mem hu]
    · rw [Set.indicator_of_notMem hu]; simp only [Set.mem_Icc, not_and_or, not_le] at hu
      dsimp only; rw [b u (hu.imp id le_of_lt), ğ]
  have o : ∫ l in ċ (0 : ℝ) 1, ∫ u in Ċ (0 : ℝ) M, (if l < h u then u ^ k else 0) =
      ∫ l in ċ (0 : ℝ) 1, (Ť h M l) ^ (k + 1) / (k + 1 : ℝ) := by
    refine setIntegral_congr_fun measurableSet_Ioo λ l _ ↦ ?_
    have n := m l
    have r : (λ u : ℝ ↦ if l < h u then u ^ k else 0) =ᵐ[volume.restrict (Ċ 0 M)] (Set.Iio (Ť h M l)).indicator (λ u ↦ u ^ k) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae (compl_mem_ae_iff.mpr (Real.volume_singleton (a := Ť h M l)))] with u hu hne
      by_cases hlt : u < Ť h M l
      · rw [if_pos (g hu.1 hlt), Set.indicator_of_mem (show u ∈ Set.Iio (Ť h M l) from hlt)]
      · rw [if_neg λ s ↦ hlt (lt_of_le_of_ne (j hu s) hne), Set.indicator_of_notMem (show u ∉ Set.Iio (Ť h M l) from hlt)]
    rw [integral_congr_ae r, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      show Set.Iio (Ť h M l) ∩ Ċ (0 : ℝ) M = Set.Ico 0 (Ť h M l) by
        ext u; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]; exact ⟨λ ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, λ ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.le.trans n.2⟩⟩,
      integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le n.1, integral_pow]; simp
  rw [← o, ← t, q]
lemma ť {K o : ℕ} (r : 2 ≤ o) {a M : ℝ} (m : 0 < a) (q : 0 < M)
    (e : ∀ p : ℕ, p.Prime → p ≤ o → p ∣ K)
    {h : ℝ → ℝ} (j : Measurable h) (d : ∀ u, 0 ≤ h u ∧ h u ≤ 1)
    (b : Ĉ h (Č 0)) (g : ∀ u, u < 0 ∨ M ≤ u → h u = 0) :
    let U : Ξ ℕ := (Icc 1 ⌊exp (M * a)⌋₊).filter (λ n : ℕ ↦ Squarefree n ∧ n.Coprime K)
    let E₀ := 1 + ∑ p ∈ K.primeFactors, log (p : ℝ) / ((p : ℝ) - 1)
    ((K.totient : ℝ) / K) * a * (∫ u : ℝ, h u) - 2 ≤
      ∑ n ∈ U, h (log (n : ℝ) / a) / (n.totient : ℝ) ∧
    ∀ k : ℕ,
      ∑ n ∈ U, (log (n : ℝ) / a) ^ k * h (log (n : ℝ) / a) / (n.totient : ℝ) ≤
        (1 + 2 * ((k + 1 : ℕ) : ℝ) / o) * ((K.totient : ℝ) / K) * a * (∫ u : ℝ, u ^ k * h u) + 4 * M ^ k * E₀ := by
  intro U E₀
  have E : 1 ≤ E₀ := le_add_of_nonneg_right (å λ p F ↦ by
    have : (2 : ℝ) ≤ p := by exact_mod_cast (ϱ F).two_le
    exact ã (ò (by linarith)) (by linarith))
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp only [Nat.totient_zero, ę, div_zero, zero_mul, zero_sub]
    refine ⟨by linarith [sum_nonneg (s := U) λ n _ ↦ ã (d (log (n : ℝ) / a)).1 (Á n.totient)], λ k ↦ ?_⟩
    have φ : U ⊆ {1} := λ n x ↦ by simp only [U, đ, Nat.coprime_zero_right, mem_singleton] at x ⊢; exact x.2.2
    refine (Ú φ λ n x _ ↦ by
      rw [mem_singleton.mp x]; simp; exact ä (î le_rfl _) (d 0).1).trans ?_
    simp only [sum_singleton, Ę, log_one, zero_div, totient_one, div_one]
    rcases eq_or_ne k 0 with rfl | hk0; · simp; linarith [(d 0).2]
    · simp [zero_pow hk0]; positivity
  · set c := Ť h M
    obtain ⟨t, β, τ, υ⟩ := ἓ q b
    have : IsFiniteMeasure (volume.restrict (ċ (0 : ℝ) 1)) := ⟨by rw [Measure.restrict_apply_univ, volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
    have η : volume.real (ċ (0 : ℝ) 1) = 1 := by rw [Measure.real, volume_Ioo]; norm_num
    have z : ∀ f : ℕ → ℝ, IntegrableOn (λ l ↦ ∑ n ∈ U, if l < h (log (n : ℝ) / a) then f n else 0) (ċ 0 1) := λ f ↦
      MeasureTheory.integrable_finsetSum _ λ n _ ↦ č (Measurable.ite measurableSet_Iio measurable_const measurable_const).aestronglyMeasurable |f n|
        (Filter.Eventually.of_forall λ _ ↦ by rw [norm_eq_abs]; split_ifs <;> simp)
    have y : ∀ k : ℕ, ∑ n ∈ U, (log (n : ℝ) / a) ^ k * h (log (n : ℝ) / a) / (n.totient : ℝ) =
        ∫ l in ċ (0 : ℝ) 1, ∑ n ∈ U, if l < h (log (n : ℝ) / a) then (log (n : ℝ) / a) ^ k / (n.totient : ℝ) else 0 := λ k ↦ by
      rw [MeasureTheory.integral_finsetSum]
      · exact á rfl λ n _ ↦ by rw [ἒ (h (log (n : ℝ) / a)) (d _).1 (d _).2]; ring
      · exact λ n _ ↦ č (Measurable.ite measurableSet_Iio measurable_const measurable_const).aestronglyMeasurable
          |(log (n : ℝ) / a) ^ k / (n.totient : ℝ)| (Filter.Eventually.of_forall λ _ ↦ by rw [norm_eq_abs]; split_ifs <;> simp)
    have D : ∀ p ∈ K.primeFactors, p.Prime := λ _ F ↦ ϱ F
    have ν : ∏ p ∈ K.primeFactors, (1 - 1 / (p : ℝ)) = (K.totient : ℝ) / K := (Ō K (by omega)).symm
    have ε : ∀ n ∈ U, log (n : ℝ) / a ∈ Ċ 0 M := λ n x ↦ by
      have ⟨hn1, hnM⟩ := Í (Ë x).1
      exact ⟨ã (ò (by exact_mod_cast hn1)) m.le, by rw [ö m, log_le_iff_le_exp (by exact_mod_cast (by omega : 0 < n))]; exact (show (n : ℝ) ≤ ⌊exp (M * a)⌋₊ by exact_mod_cast hnM).trans (ď (exp_nonneg _))⟩
    constructor
    · have χ := y 0; simp only [į, ĝ, Į] at χ
      have C := Ÿ q j d b g 0; simp only [pow_one, į, ĝ, ę, Ġ, div_one] at C
      rw [show (∑ n ∈ U, h (log (n : ℝ) / a) / (n.totient : ℝ)) = ∫ l in ċ (0 : ℝ) 1, ∑ n ∈ U, if l < h (log (n : ℝ) / a) then (n.totient : ℝ)⁻¹ else 0 by simpa [one_div] using χ]
      have κ : ∀ l ∈ ċ (0 : ℝ) 1, ((K.totient : ℝ) / K) * a * c l - 1 ≤ ∑ n ∈ U, if l < h (log (n : ℝ) / a) then (n.totient : ℝ)⁻¹ else 0 := λ l _ ↦ by
        set γ : ℕ := ⌊exp (c l * a)⌋₊; set ζ := ŀ K γ
        have θ : ζ ⊆ U := λ n x ↦ by
          simp only [ζ, U, đ, ġ] at x ⊢
          exact ⟨⟨x.1.1, x.1.2.trans (Nat.floor_mono (ð (Û (t l).2 m.le)))⟩, x.2⟩
        have ρ : ∀ n ∈ ζ, ¬ l < h (log (n : ℝ) / a) → n = γ := λ n x A ↦ by
          have B := Í (Ë x).1
          have H : log (n : ℝ) / a ≤ c l := by rw [ö m, log_le_iff_le_exp (by exact_mod_cast (by omega : 0 < n))]; exact (show (n : ℝ) ≤ γ by exact_mod_cast B.2).trans (ď (exp_nonneg _))
          have J : c l ≤ log (n : ℝ) / a := by_contra λ G ↦ A (τ (ã (ò (by exact_mod_cast B.1)) m.le) (not_le.mp G))
          have L : (n : ℝ) = exp (c l * a) := by rw [← (div_eq_iff m.ne').mp (le_antisymm H J), exp_log (by exact_mod_cast (by omega : 0 < n))]
          exact (show ⌊exp (c l * a)⌋₊ = n by rw [← L, Nat.floor_natCast]).symm
        have N : Ş K γ - 1 ≤ ∑ n ∈ ζ, if l < h (log (n : ℝ) / a) then (n.totient : ℝ)⁻¹ else 0 := by
          have ψ : Ş K γ - ∑ n ∈ ζ, (if l < h (log (n : ℝ) / a) then (n.totient : ℝ)⁻¹ else 0) = ∑ n ∈ ζ.filter (λ n : ℕ ↦ ¬ l < h (log (n : ℝ) / a)), (n.totient : ℝ)⁻¹ := by
            change ∑ n ∈ ζ, (1 : ℝ) / n.totient - _ = _; rw [← ĕ, sum_filter (s := ζ)]
            exact á rfl λ _ _ ↦ by split_ifs <;> simp [one_div]
          have Q : ∑ n ∈ ζ.filter (λ n : ℕ ↦ ¬ l < h (log (n : ℝ) / a)), (n.totient : ℝ)⁻¹ ≤ 1 := by
            refine (Ú (λ n x ↦ mem_singleton.mpr (ρ n (Ë x).1 (Ë x).2)) λ _ _ _ ↦ by positivity).trans ?_
            simp only [sum_singleton]; rcases eq_or_ne γ 0 with χ | χ; · simp [χ]
            exact inv_le_one_of_one_le₀ (by exact_mod_cast ă (ϰ χ))
          linarith
        have O : ((K.totient : ℝ) / K) * a * c l ≤ Ş K γ := by
          rw [show ((K.totient : ℝ) / K) * a * c l = ((K.totient : ℝ) / K) * (c l * a) by ring]
          exact (Ü (by rw [le_log_iff_exp_le (by positivity)]; exact (Nat.lt_floor_add_one _).le) (by positivity)).trans
            ((ν ▸ (Ŵ K.primeFactors D γ).1).trans (ŵ K o γ hK r e).1)
        linarith [Ú θ (f := λ n : ℕ ↦ if l < h (log (n : ℝ) / a) then (n.totient : ℝ)⁻¹ else 0) λ _ _ _ ↦ by split_ifs <;> positivity]
      have v : IntegrableOn (λ l ↦ ((K.totient : ℝ) / K) * a * c l) (ċ 0 1) :=
        (č β.measurable.aestronglyMeasurable M (Filter.Eventually.of_forall λ l ↦ by rw [norm_eq_abs, ÿ (t l).1]; exact (t l).2)).const_mul _
      have α := setIntegral_mono_on (v.sub (integrable_const 1)) (z λ n ↦ (n.totient : ℝ)⁻¹) measurableSet_Ioo κ
      dsimp only [Pi.sub_apply] at α
      rw [integral_sub v (integrable_const 1), integral_const_mul, C, setIntegral_const, Ķ, η] at α; linarith
    · intro k; rw [y k, ← Ÿ q j d b g k]
      have κ : ∀ l ∈ ċ (0 : ℝ) 1, (∑ n ∈ U, if l < h (log (n : ℝ) / a) then (log (n : ℝ) / a) ^ k / (n.totient : ℝ) else 0) ≤
          (1 + 2 * ((k + 1 : ℕ) : ℝ) / o) * ((K.totient : ℝ) / K) * a * ((c l) ^ (k + 1) / (k + 1 : ℝ)) + 4 * M ^ k * E₀ := λ l _ ↦ by
        set γ : ℕ := ⌊exp (c l * a)⌋₊; set ζ := ŀ K γ
        have ω : U.filter (λ n : ℕ ↦ l < h (log (n : ℝ) / a)) ⊆ ζ := λ n x ↦ by
          obtain ⟨ξ, P⟩ := Ë x; have ⟨hn1, _⟩ := Í (Ë ξ).1
          exact Ì ⟨Î ⟨hn1, le_floor <| by rw [← log_le_iff_le_exp (by exact_mod_cast (by omega : 0 < n))]; exact (ö m).mp (υ (ε n ξ) P)⟩, (Ë ξ).2⟩
        rw [← Ĕ]
        have ι : ∑ n ∈ U.filter (λ n : ℕ ↦ l < h (log (n : ℝ) / a)), (log (n : ℝ) / a) ^ k / (n.totient : ℝ) ≤ (1 / a ^ k) * ∑ n ∈ ζ, (log (n : ℝ)) ^ k / (n.totient : ℝ) := by
          rw [Ē]
          exact (Ú ω λ n x _ ↦ ã (î (ã (ò (by exact_mod_cast (Í (Ë x).1).1)) m.le) k) (Á _)).trans_eq
            (á rfl λ _ _ ↦ by rw [div_pow]; ring)
        have δ : log ((max γ 1 : ℕ) : ℝ) ≤ c l * a := by
          rcases le_or_gt γ 1 with h1 | h2; · rw [max_eq_right h1, Ę, log_one]; exact ä (t l).1 m.le
          · rw [max_eq_left (by omega : 1 ≤ γ), log_le_iff_le_exp (by positivity)]; exact ď (exp_nonneg _)
        have w : 0 ≤ log ((max γ 1 : ℕ) : ℝ) := ò (by exact_mod_cast le_max_right γ 1)
        have σ : ∑ n ∈ ζ, (log (n : ℝ)) ^ k / (n.totient : ℝ) ≤
            (1 + 2 * ((k + 1 : ℕ) : ℝ) / o) * ((K.totient : ℝ) / K) * (c l * a) ^ (k + 1) / (k + 1 : ℝ) + 4 * E₀ * (M * a) ^ k :=
          (ἔ hK r e γ k).trans (add_le_add
            (Ý (Ü (ê w δ (k + 1)) (by positivity)) (by positivity))
            (Ü (ê w (δ.trans (Û (t l).2 m.le)) k) (by positivity)))
        refine ι.trans ((Ü σ (by positivity)).trans_eq ?_)
        rw [mul_pow, mul_pow, pow_succ a k]; field_simp [m.ne']
      have v : IntegrableOn (λ l ↦ (c l) ^ (k + 1) / (k + 1 : ℝ)) (ċ 0 1) :=
        č ((β.measurable.pow_const (k + 1)).div_const _).aestronglyMeasurable (M ^ (k + 1) / (k + 1 : ℝ))
          (Filter.Eventually.of_forall λ l ↦ by rw [norm_eq_abs, ÿ (ã (î (t l).1 _) (by positivity))]; exact Ý (ê (t l).1 (t l).2 _) (by positivity))
      have α := setIntegral_mono_on (z λ n ↦ (log (n : ℝ) / a) ^ k / (n.totient : ℝ)) ((v.const_mul _).add (integrable_const _)) measurableSet_Ioo κ
      dsimp only [Pi.add_apply] at α
      rwa [integral_add (v.const_mul _) (integrable_const _), integral_const_mul, setIntegral_const, Ķ, η, ĝ] at α
lemma Ľ {ι : Type*} (s : Ξ ι) (d : ι → ℕ) (b : ∀ i ∈ s, 1 ≤ d i) :
    Squarefree (∏ i ∈ s, d i) ↔
      (∀ i ∈ s, Squarefree (d i)) ∧ (∀ i ∈ s, ∀ j ∈ s, i ≠ j → Coprime (d i) (d j)) := by
  induction s using È with
  | empty => simp
  | @insert a t ha ih =>
    rw [prod_insert ha, ĺ, ih λ i g ↦ b i (Ø g), coprime_prod_right_iff]
    constructor
    · rintro ⟨h, m, l, c⟩
      refine ⟨λ i g ↦ by rcases mem_insert.mp g with rfl | hit; exact m; exact l i hit, λ i g j k f ↦ ?_⟩
      rcases mem_insert.mp g with rfl | hit <;> rcases mem_insert.mp k with rfl | hjt
      · exact (f rfl).elim
      · exact h j hjt
      · exact (h i hit).symm
      · exact c i hit j hjt f
    · rintro ⟨n, c⟩
      exact ⟨λ j k ↦ c a (Ù _ _) j (Ø k) (λ e ↦ ha (e ▸ k)),
        n a (Ù _ _), λ i g ↦ n i (Ø g),
        λ i g j k f ↦ c i (Ø g) j (Ø k) f⟩
lemma ń {ι M : Type*} [CommMonoid M] (f : ℕ → M) (g : f 1 = 1)
    (e : ∀ a b, Coprime a b → f (a * b) = f a * f b)
    (s : Ξ ι) (d : ι → ℕ) (c : Squarefree (∏ i ∈ s, d i)) :
    f (∏ i ∈ s, d i) = ∏ i ∈ s, f (d i) := by
  induction s using È with
  | empty => simp [g]
  | @insert a t ha ih =>
    rw [prod_insert ha] at c ⊢
    obtain ⟨j, _, h⟩ := ϕ c
    rw [e _ _ j, prod_insert ha, ih h]
abbrev ἁ {ι : Type*} [Fintype ι] {d : ι → ℕ} (hsq : Squarefree (∏ i, d i)) :=
  ń Nat.totient totient_one (λ _ _ ↦ totient_mul) univ d hsq
lemma ň {s : Ξ ℕ} (a : ∀ p ∈ s, p.Prime) : (∏ p ∈ s, p).primeFactors = s := by
  induction s using È with
  | empty => simp
  | @insert p t hp ih =>
    have b := a p (Ù _ _); have d : ∀ q ∈ t, q.Prime := λ q c ↦ a q (Ø c)
    rw [prod_insert hp, Nat.primeFactors_mul b.ne_zero (prod_pos λ q c ↦ (d q c).pos).ne', b.primeFactors, ih d, insert_eq]
lemma ņ {n : ℕ} (a : Squarefree n) :
    n.divisors = n.primeFactors.powerset.image (λ s ↦ ∏ p ∈ s, p) := by
  ext d; rw [mem_divisors, mem_image]
  exact ⟨λ ⟨hd, hn0⟩ ↦ ⟨d.primeFactors, Ô (Nat.primeFactors_mono hd hn0), ϵ (a.squarefree_of_dvd hd)⟩,
    λ ⟨s, hs, h⟩ ↦ ⟨h ▸ (ϵ a) ▸ ú _ _ id (Ó hs), a.ne_zero⟩⟩
lemma Ŋ {P : Ξ ℕ} (hP : ∀ p ∈ P, p.Prime) :
    ĉ (λ s : Ξ ℕ ↦ ∏ p ∈ s, p) (P.powerset : Set (Ξ ℕ)) := λ s₁ hs₁ s₂ hs₂ heq ↦ by
  rw [← ň λ p hp ↦ hP p (Ó hs₁ hp), ← ň λ p hp ↦ hP p (Ó hs₂ hp)]
  exact Ć Nat.primeFactors heq
def ľ (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, (p - 2)
lemma Ἄ {a b : ℕ} (c : Coprime a b) : ľ (a * b) = ľ a * ľ b := by
  by_cases ha : a = 0; · subst ha; rw [(Nat.coprime_zero_left b).mp c]; simp [ľ]
  by_cases hb : b = 0; · subst hb; rw [(Nat.coprime_zero_right a).mp c]; simp [ľ]
  dsimp only [ľ]; rw [Nat.primeFactors_mul ha hb]
  exact prod_union (disjoint_left.mpr λ p d e ↦ (ϱ d).not_dvd_one
    (c.gcd_eq_one ▸ ς (ϖ d) (ϖ e)))
lemma ἂ {n : ℕ} (h2 : ¬ 2 ∣ n) : 0 < ľ n :=
  prod_pos λ p hp ↦ by
    have hne2 : p ≠ 2 := λ h ↦ h2 (h ▸ ϖ hp)
    have := (ϱ hp).two_le; omega
lemma Ń {n : ℕ} (a : Squarefree n) : n.totient = ∏ p ∈ n.primeFactors, (p - 1) := by
  conv_lhs => rw [← ϵ a]
  rw [ń Nat.totient totient_one (λ _ _ ↦ totient_mul) _ _ (by rwa [ϵ a])]
  exact â rfl λ p b ↦ totient_prime (ϱ b)
lemma ἆ {n : ℕ} (a : Squarefree n) (b : ¬ 2 ∣ n) :
    ∑ u ∈ n.divisors, (ľ u : ℝ) = (n.totient : ℝ) := by
  have d : ∀ p ∈ n.primeFactors, p.Prime := λ p c ↦ ϱ c
  rw [ņ a, sum_image (Ŋ d)]
  rw [á rfl λ s f ↦ show (ľ (∏ p ∈ s, p) : ℝ) = ∏ p ∈ s, ((p : ℝ) - 2) by
    have e := λ p c ↦ d p (Ó f c)
    dsimp only [ľ]; rw [ň e, cast_prod]
    exact â rfl λ p c ↦ by
      have g : p ≠ 2 := λ h ↦ b (h ▸ ϖ (Ó f c))
      have := (e p c).two_le; rw [cast_sub (by omega)]; norm_num,
    ← ĳ, Ń a, Ė]
  exact â rfl λ p c ↦ by rw [cast_sub (d p c).one_le, Ę]; ring
lemma Ŭ {n : ℕ} (a : Squarefree n) (b : ¬ 2 ∣ n) :
    (1 : ℝ) / ľ n = (1 / (n.totient : ℝ)) * ∑ d ∈ n.divisors, (1 : ℝ) / ľ d := by
  have f : ∀ p ∈ n.primeFactors, p.Prime := λ p c ↦ ϱ c
  have e : ∀ p ∈ n.primeFactors, 3 ≤ p := λ p c ↦ by
    have m : p ≠ 2 := λ h ↦ b (h ▸ ϖ c)
    have := (f p c).two_le; omega
  have o : (n.totient : ℝ) / ľ n = ∏ p ∈ n.primeFactors, (1 + 1 / ((p : ℝ) - 2)) := by
    rw [Ń a, ľ, Ė, Ė, ← Ĭ]
    refine â rfl λ p c ↦ ?_
    have q : (3 : ℝ) ≤ p := by exact_mod_cast e p c
    rw [cast_sub (by have := e p c; omega), cast_sub (by have := e p c; omega)]
    push_cast; field_simp [show (p : ℝ) - 2 ≠ 0 by linarith]; ring
  have j : ∏ p ∈ n.primeFactors, (1 + 1 / ((p : ℝ) - 2)) = ∑ d ∈ n.divisors, (1 : ℝ) / ľ d := by
    rw [ĳ, ņ a, sum_image (Ŋ f)]
    refine á rfl λ s k ↦ ?_
    dsimp only [ľ]; rw [ň λ p c ↦ f p (Ó k c), Ė, Į, ← Ī]
    exact â rfl λ p c ↦ by have := e p (Ó k c); rw [cast_sub (by omega), Į]; norm_num
  have g : (n.totient : ℝ) ≠ 0 := by exact_mod_cast (ă (ϰ a.ne_zero)).ne'
  have l : (ľ n : ℝ) ≠ 0 := by exact_mod_cast (ἂ b).ne'
  rw [← j, ← o]; field_simp
lemma Ő (a R c : ℕ) (b : c + 2 ≤ a) :
    ∑ p ∈ (ϑ R).filter (λ p ↦ a < p), (1 : ℝ) / ((p : ℝ) - c) ^ 2 ≤ 1 / ((a : ℝ) - c - 1) := by
  have f : (ϑ R).filter (λ p ↦ a < p) ⊆ Ioc a R := λ p g ↦ by
    simp only [đ, Ģ, mem_Ioc] at g ⊢; exact ⟨g.2, g.1.1⟩
  have e : ∀ n, a ≤ n → ∑ m ∈ Ioc a n, (1 : ℝ) / (((m : ℝ) - c) * ((m : ℝ) - c - 1)) = 1 / ((a : ℝ) - c) - 1 / ((n : ℝ) - c) := λ n h ↦ by
    induction n with
    | zero => omega
    | succ j ih =>
      rcases eq_or_lt_of_le h with rfl | hlt
      · simp
      · rw [show Ioc a (j + 1) = insert (j + 1) (Ioc a j) by ext m; simp; omega, sum_insert (by simp), ih (by omega)]
        have l : (c : ℝ) + 2 ≤ j := by exact_mod_cast (by omega : c + 2 ≤ j)
        push_cast; rw [show (j : ℝ) + 1 - c - 1 = (j : ℝ) - c by ring]
        field_simp [show (j : ℝ) - c ≠ 0 by linarith, show (j : ℝ) + 1 - c ≠ 0 by linarith]; ring
  have d : ∑ m ∈ Ioc a R, (1 : ℝ) / ((m : ℝ) - c) ^ 2 ≤ ∑ m ∈ Ioc a R, 1 / (((m : ℝ) - c) * ((m : ℝ) - c - 1)) :=
    ç λ m k ↦ by
      have : (c : ℝ) + 3 ≤ m := by have := (mem_Ioc.mp k).1; exact_mod_cast (by omega : c + 3 ≤ m)
      rw [sq]; exact Þ þ (by nlinarith) (by nlinarith)
  refine (Ú f λ _ _ _ ↦ by positivity).trans (d.trans ?_)
  have q : (c : ℝ) + 2 ≤ a := by exact_mod_cast b
  rcases le_or_gt R a with hRD | hRD
  · rw [show Ioc a R = ∅ by ext m; simp; omega, sum_empty]; exact ã þ (by linarith)
  · rw [e R hRD.le]; have o : (c : ℝ) + 2 ≤ R := by exact_mod_cast (by omega : c + 2 ≤ R)
    linarith [Þ þ (by linarith : (0 : ℝ) < (a : ℝ) - c - 1) (by linarith : (a : ℝ) - c - 1 ≤ (a : ℝ) - c),
      ã þ (by linarith : (0 : ℝ) ≤ (R : ℝ) - c)]
lemma Ŧ {K e R c : ℕ} (l : c + 2 ≤ e)
    (d : ∀ p : ℕ, p.Prime → p ≤ e → p ∣ K)
    (g : ℕ → ℝ) (k : g 1 = 1) (j : ∀ a b, Coprime a b → g (a * b) = g a * g b)
    (h : ∀ p : ℕ, p.Prime → e < p → (p : ℝ) - c ≤ g p) :
    ∑ n ∈ ŀ K R, (1 : ℝ) / (g n) ^ 2 ≤ exp (1 / ((e : ℝ) - c - 1)) := by
  set P := (ϑ R).filter (λ p ↦ e < p)
  have m : ∀ p ∈ P, p.Prime := λ p o ↦ (Õ (Ë o).1).2
  have v : ŀ K R ⊆ P.powerset.image (λ s ↦ ∏ p ∈ s, p) := λ n ε ↦ by
    obtain ⟨γ, r, z⟩ := Ë ε
    refine mem_image.mpr ⟨n.primeFactors, Ô λ p o ↦ ?_, ϵ r⟩
    have t := ϱ o; have x := ϖ o
    have β : e < p := by by_contra hle; exact t.not_dvd_one (z.gcd_eq_one ▸ ς x (d p t (not_lt.mp hle)))
    exact Ì ⟨Ö ⟨(Â (Í γ).1 x).trans (Í γ).2, t⟩, β⟩
  refine (Ú v λ _ _ _ ↦ by positivity).trans ?_
  rw [sum_image (Ŋ m)]
  refine (ç λ s w ↦ ?_).trans ((prod_one_add (f := λ p : ℕ ↦ (1 : ℝ) / ((p : ℝ) - c) ^ 2) P).symm.trans_le ((è (λ _ _ ↦ by positivity)
    λ p _ ↦ by linarith [ó (1 / ((p : ℝ) - c) ^ 2)]).trans ((exp_sum _ _).symm.trans_le (ð (Ő e R c l)))))
  have r : Squarefree (∏ p ∈ s, p) := (Ľ s id λ p o ↦ (m p (Ó w o)).one_le).mpr
    ⟨λ p o ↦ (m p (Ó w o)).squarefree, λ p o q δ α ↦ (coprime_primes (m p (Ó w o)) (m q (Ó w δ))).mpr α⟩
  rw [show ∏ p ∈ s, p = ∏ p ∈ s, id p from rfl, ń g k j s id r, ← ĭ, Į, ← Ī]
  refine è (λ _ _ ↦ by positivity) λ p o ↦ ?_
  have u := Ë (Ó w o)
  have y : (0 : ℝ) < (p : ℝ) - c := by have := u.2; exact_mod_cast (by omega : 0 < (p : ℤ) - c)
  rw [← Į]; exact Þ þ (sq_pos_of_pos y) (ê y.le (h p (Õ u.1).2 u.2) 2)
lemma ŧ {K d R : ℕ} (f : 4 ≤ d) (e : ∀ p : ℕ, p.Prime → p ≤ d → p ∣ K) :
    ∑ n ∈ ŀ K R, (1 : ℝ) / (n.totient : ℝ) ^ 2 ≤ exp (2 / (d : ℝ)) := by
  have k := Ŧ (R := R) (c := 1) (by omega) e (λ n ↦ (n.totient : ℝ)) (by simp)
    (λ a b h ↦ by rw [totient_mul h, ė]) (λ p g _ ↦ by rw [totient_prime g, cast_sub g.one_le, Ę])
  have j : (4 : ℝ) ≤ d := by exact_mod_cast f
  exact k.trans (ð (by push_cast; rw [ô (by linarith) (by linarith)]; linarith))
lemma ş {K d R : ℕ} (f : 6 ≤ d) (e : ∀ p : ℕ, p.Prime → p ≤ d → p ∣ K) :
    ∑ n ∈ ŀ K R, (1 : ℝ) / (ľ n : ℝ) ^ 2 ≤ exp (4 / (d : ℝ)) := by
  have k := Ŧ (R := R) (c := 2) (by omega) e (λ n ↦ (ľ n : ℝ)) (by simp [ľ])
    (λ a b h ↦ by rw [Ἄ h, ė]) (λ p g _ ↦ by dsimp only [ľ]; rw [g.primeFactors, prod_singleton, cast_sub (by omega)])
  have j : (6 : ℝ) ≤ d := by exact_mod_cast f
  exact k.trans (ð (by push_cast; rw [ô (by linarith) (by linarith)]; linarith))
lemma ź {ι : Type*} (s : Ξ ι) (a : ι → ℝ) (b : ∀ i ∈ s, 0 ≤ a i) (c : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  induction s using È with
  | empty => simp
  | @insert i t hi ih =>
    rw [sum_insert hi, prod_insert hi]
    have := b i (Ù _ _); have := c i (Ù _ _)
    have := ih (λ j d ↦ b j (Ø d)) (λ j d ↦ c j (Ø d))
    have := å λ j d ↦ b j (Ø d)
    nlinarith
lemma š {n K b : ℕ} (e : 4 ≤ b)
    (a : ∀ p : ℕ, p.Prime → p ≤ b → p ∣ K) (c : Squarefree n) (d : n.Coprime K) :
    1 - 2 / (b : ℝ) ≤ (ľ n : ℝ) * n / (n.totient : ℝ) ^ 2 ∧ (ľ n : ℝ) * n / (n.totient : ℝ) ^ 2 ≤ 1 := by
  have j : ∀ p ∈ n.primeFactors, p.Prime := λ p g ↦ ϱ g
  have f : ∀ p ∈ n.primeFactors, b < p := λ p g ↦ by
    by_contra hle; exact (j p g).not_dvd_one (d.gcd_eq_one ▸ ς (ϖ g) (a p (j p g) (not_lt.mp hle)))
  have h : (ľ n : ℝ) * n / (n.totient : ℝ) ^ 2 = ∏ p ∈ n.primeFactors, (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
    have l : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) := by conv_lhs => rw [← ϵ c]; rw [Ė]
    rw [Ń c, l]; dsimp only [ľ]
    rw [Ė, Ė, ← ī, ← ĭ, ← Ĭ]
    refine â rfl λ p g ↦ ?_
    have o : (4 : ℝ) ≤ p := by have := f p g; exact_mod_cast (by omega : 4 ≤ p)
    rw [cast_sub (by have := f p g; omega), cast_sub (by have := f p g; omega)]
    push_cast; field_simp [show (p : ℝ) - 1 ≠ 0 by linarith]; ring
  rw [h]; constructor
  · have s := ź n.primeFactors (λ p ↦ 1 / ((p : ℝ) - 1) ^ 2) (λ _ _ ↦ by positivity) λ p g ↦ by
      have o : (4 : ℝ) ≤ p := by have := f p g; exact_mod_cast (by omega : 4 ≤ p)
      rw [ø (by nlinarith)]; nlinarith
    have k : n.primeFactors ⊆ (ϑ n).filter (λ p ↦ b < p) := λ p g ↦
      Ì ⟨Ö ⟨Â (ϰ c.ne_zero) (ϖ g), j p g⟩, f p g⟩
    have m := (Ú k λ _ _ _ ↦ by positivity).trans (Ő b n 1 (by omega))
    have q : (4 : ℝ) ≤ b := by exact_mod_cast e
    have r : 1 / ((b : ℝ) - 1 - 1) ≤ 2 / (b : ℝ) := by rw [ô (by linarith) (by linarith)]; linarith
    linarith
  · exact prod_le_one (λ p g ↦ by
      have o : (4 : ℝ) ≤ p := by have := f p g; exact_mod_cast (by omega : 4 ≤ p)
      have : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 := by rw [ø (by nlinarith)]; nlinarith
      linarith) λ p _ ↦ by linarith [show (0 : ℝ) ≤ 1 / ((p : ℝ) - 1) ^ 2 by positivity]
lemma Œ (n : ℕ) :
    ∑ d ∈ n.divisors, (Θ d : ℝ) = if n = 1 then 1 else 0 := by
  have c : (∑ d ∈ n.divisors, Θ d : ℤ) = if n = 1 then 1 else 0 := by
    have a := Ć (λ f : ArithmeticFunction ℤ ↦ f n) ArithmeticFunction.moebius_mul_coe_zeta
    rwa [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at a
  have b := Ć ((↑) : ℤ → ℝ) c; push_cast at b; split_ifs at b ⊢ <;> simpa using b
lemma Ņ {t : ℝ} (a : 0 ≤ t) (b : t ≤ 1) : exp t - 1 ≤ 2 * t := by
  have c := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) (by linarith : 0 ≤ 1 - t) a (by ring)
  simp only [Ķ, ğ, Ğ, Ġ, exp_zero] at c
  have : exp 1 < 3 := lt_trans exp_one_lt_d9 (by norm_num)
  nlinarith
lemma Ň {α β : Type*} [ć β] (I : Ξ α) (S : α → Ξ β)
    (F : β → ℝ) (a : ∀ x, 0 ≤ F x) : ∑ x ∈ I.biUnion S, F x ≤ ∑ p ∈ I, ∑ x ∈ S p, F x := by
  induction I using È with
  | empty => simp
  | @insert p t hp ih =>
    rw [biUnion_insert, sum_insert hp]
    have := sum_union_inter (s₁ := S p) (s₂ := t.biUnion S) (f := F)
    linarith [sum_nonneg (s := S p ∩ t.biUnion S) λ x _ ↦ a x]
lemma ἃ {α : Type*} [ć α] (U : Ξ α)
    (w Y : α → ℝ) (d : ∀ a ∈ U, 0 ≤ w a) (m : ℕ) (b : ℝ)
    (e : 0 < ∑ a ∈ U, w a) (c : (m : ℝ) * ((∑ a ∈ U, w a * Y a) / ∑ a ∈ U, w a) < b) :
    let S := ∑ a ∈ U, w a
    let μ := (∑ a ∈ U, w a * Y a) / S
    let σ2 := (∑ a ∈ U, w a * (Y a) ^ 2) / S
    ∑ u ∈ (Æ (λ _ : Ψ m ↦ U)).filter (λ u ↦ b < ∑ i, Y (u i)), ∏ i, w (u i) ≤
      (m : ℝ) * σ2 / (b - m * μ) ^ 2 * S ^ m := by
  intro S μ σ2
  set Ω := Æ (λ _ : Ψ m ↦ U)
  have n : 0 < b - m * μ := sub_pos.mpr c
  have q : ∑ a ∈ U, w a * Y a = μ * S := (div_eq_iff e.ne').mp rfl
  have β : ∑ u ∈ Ω, (∏ i, w (u i)) * (∑ i, (Y (u i) - μ)) ^ 2 = (m : ℝ) * (∑ a ∈ U, w a * (Y a - μ) ^ 2) * S ^ (m - 1) := by
    have l : ∑ a ∈ U, w a * (Y a - μ) = 0 := by simp_rw [mul_sub, ĕ, ← ē]; rw [q]; change μ * S - S * μ = 0; ring
    rw [á rfl λ u _ ↦ by rw [sq, sum_mul_sum, mul_sum], Ĳ]
    have o : ∀ i : Ψ m, ∑ u ∈ Ω, (∏ k, w (u k)) * ∑ j, (Y (u i) - μ) * (Y (u j) - μ) =
        (∑ a ∈ U, w a * (Y a - μ) ^ 2) * S ^ (m - 1) := λ i ↦ by
      simp_rw [Ē]; rw [Ĳ]
      have z : ∀ j : Ψ m, ∑ u ∈ Ω, (∏ k, w (u k)) * ((Y (u i) - μ) * (Y (u j) - μ)) =
          if j = i then (∑ a ∈ U, w a * (Y a - μ) ^ 2) * S ^ (m - 1) else 0 := λ j ↦ by
        let g : Ψ m → α → ℝ := λ k a ↦ if k = i ∧ k = j then w a * (Y a - μ) ^ 2 else if k = i ∨ k = j then w a * (Y a - μ) else w a
        have v : ∀ u : Ψ m → α, (∏ k, w (u k)) * ((Y (u i) - μ) * (Y (u j) - μ)) = ∏ k, g k (u k) := λ u ↦ by
          by_cases hji : j = i
          · subst hji; rw [← mul_prod_erase univ _ (ß j), ← mul_prod_erase univ (λ k ↦ g k (u k)) (ß j),
              â rfl λ k p ↦ show g k (u k) = w (u k) by simp [g, (Ñ p).1]]
            simp only [g, and_self, ↓reduceIte]; ring
          · rw [← mul_prod_erase univ _ (ß i), ← mul_prod_erase (univ.erase i) _ (Ò ⟨hji, ß j⟩),
              ← mul_prod_erase univ (λ k ↦ g k (u k)) (ß i), ← mul_prod_erase (univ.erase i) _ (Ò ⟨hji, ß j⟩),
              â rfl λ k p ↦ show g k (u k) = w (u k) by simp [g, (Ñ p).1, (Ñ (Ñ p).2).1]]
            simp only [g, hji, Ne.symm hji, and_false, false_and, true_or, or_true, ↓reduceIte]; ring
        rw [á rfl λ u _ ↦ v u]; dsimp only [Ω]; rw [← prod_univ_sum (t := λ _ : Ψ m ↦ U) (f := g)]
        split_ifs with hji
        · subst hji; rw [← mul_prod_erase univ _ (ß j)]; congr 1
          · exact á rfl λ a _ ↦ by simp [g]
          · rw [â rfl λ k p ↦ show ∑ a ∈ U, g k a = S from á rfl λ a _ ↦ by simp [g, (Ñ p).1],
              ģ, card_erase_of_mem (ß j), Ě, Ç]
        · exact prod_eq_zero (ß i) (by convert l using 1; exact á rfl λ a _ ↦ by simp [g, Ne.symm hji])
      rw [á rfl λ j _ ↦ z j, sum_ite_eq' univ i, if_pos (ß i)]
    rw [á rfl λ i _ ↦ o i, ĥ, Ě, Ç, Ĝ]; ring
  have h : ∑ a ∈ U, w a * (Y a - μ) ^ 2 ≤ S * σ2 := by
    have x : ∑ a ∈ U, w a * (Y a - μ) ^ 2 = (∑ a ∈ U, w a * (Y a) ^ 2) - S * μ ^ 2 := by
      simp_rw [show ∀ a, w a * (Y a - μ) ^ 2 = w a * (Y a) ^ 2 - 2 * μ * (w a * Y a) + μ ^ 2 * w a from λ a ↦ by ring]
      rw [sum_add_distrib, ĕ, ← Ē, ← Ē, q]; change _ - 2 * μ * (μ * S) + μ ^ 2 * S = _; ring
    rw [x, mul_div_cancel₀ _ e.ne']; nlinarith [í μ]
  have r : (b - m * μ) ^ 2 * ∑ u ∈ Ω.filter (λ u ↦ b < ∑ i, Y (u i)), ∏ i, w (u i) ≤
      ∑ u ∈ Ω, (∏ i, w (u i)) * (∑ i, (Y (u i) - μ)) ^ 2 := by
    rw [Ē]
    refine (ç λ u y ↦ ?_).trans (Ú (filter_subset _ _) λ u y _ ↦
      ä (æ λ i _ ↦ d _ ((É y) i)) (í _))
    have γ := (Ë y).2
    rw [show ∑ i : Ψ m, (Y (u i) - μ) = (∑ i, Y (u i)) - m * μ by rw [sum_sub_distrib, ĥ, Ě, Ç, nsmul_eq_mul], ĩ]
    exact Ü (ê n.le (by linarith) 2) (æ λ i _ ↦ d _ ((É (Ë y).1) i))
  have s : (m : ℝ) * (∑ a ∈ U, w a * (Y a - μ) ^ 2) * S ^ (m - 1) ≤ (m : ℝ) * σ2 * S ^ m := by
    rcases eq_or_ne m 0 with rfl | hm0; · simp
    refine (Û (Ü h (Á m)) (by positivity)).trans_eq ?_
    rw [show (m : ℝ) * (S * σ2) * S ^ (m - 1) = (m : ℝ) * σ2 * (S * S ^ (m - 1)) by ring, ← pow_succ', Nat.sub_add_cancel (ϰ hm0)]
  rw [ĸ, õ (sq_pos_of_pos n), ĩ]; linarith
lemma ř {K l N : ℕ} (o : 4 ≤ l)
    (e : ∀ p : ℕ, p.Prime → p ≤ l → p ∣ K)
    (k j : ℕ → ℝ) (d : ∀ n, 0 ≤ k n) (c : ∀ n, 0 ≤ j n)
    (h : ∀ a b, 1 ≤ a → a ≤ b → k b ≤ k a) (g : ∀ a b, 1 ≤ a → a ≤ b → j b ≤ j a) :
    let U := ŀ K N
    ∑ ab ∈ (U ×ˢ U).filter (λ ab ↦ ¬ Coprime ab.1 ab.2), (k ab.1 / ab.1.totient) * (j ab.2 / ab.2.totient) ≤
      (2 / (l : ℝ)) * (∑ a ∈ U, k a / a.totient) * (∑ b ∈ U, j b / b.totient) := by
  intro U
  set P := (ϑ N).filter (λ p ↦ l < p)
  have ι : (U ×ˢ U).filter (λ ab ↦ ¬ Coprime ab.1 ab.2) ⊆
      P.biUnion (λ p ↦ (U.filter (λ a ↦ p ∣ a)) ×ˢ (U.filter (λ b ↦ p ∣ b))) := λ ab τ ↦ by
    obtain ⟨κ, ξ⟩ := Ë τ; obtain ⟨z, B⟩ := Ï κ
    obtain ⟨p, q, β⟩ := Nat.exists_prime_and_dvd ξ
    have r := β.trans (Ä _ _); have ν := β.trans (Å _ _)
    have ⟨u, _, t⟩ := Ë z
    have ρ : l < p := by by_contra hle; exact q.not_dvd_one (t.gcd_eq_one ▸ ς r (e p q (not_lt.mp hle)))
    exact mem_biUnion.mpr ⟨p, Ì ⟨Ö ⟨(Â (Í u).1 r).trans (Í u).2, q⟩, ρ⟩,
      Ð ⟨Ì ⟨z, r⟩, Ì ⟨B, ν⟩⟩⟩
  have s : ∀ p ∈ P, ∀ (f : ℕ → ℝ), (∀ n, 0 ≤ f n) → (∀ a b, 1 ≤ a → a ≤ b → f b ≤ f a) →
      ∑ a ∈ U.filter (λ a ↦ p ∣ a), f a / a.totient ≤ (1 / ((p : ℝ) - 1)) * ∑ a ∈ U, f a / a.totient := λ p δ f η σ ↦ by
    have q := (Õ (Ë δ).1).2
    have ε : (U.filter (λ a ↦ p ∣ a)).image (· / p) ⊆ U := λ m A ↦ by
      obtain ⟨a, z, rfl⟩ := mem_image.mp A; obtain ⟨y, r⟩ := Ë z
      obtain ⟨u, w, t⟩ := Ë y; have φ := Ă r
      exact Ì ⟨Î ⟨div_pos (Â (Í u).1 r) q.pos, (À a p).trans (Í u).2⟩,
        w.squarefree_of_dvd φ, t.coprime_dvd_left φ⟩
    have ζ : ĉ (· / p) (U.filter (λ a ↦ p ∣ a) : Set ℕ) := λ F ω E ψ θ ↦ by
      dsimp only at θ; rw [← ë (Ë ω).2, ← ë (Ë ψ).2, θ]
    trans ∑ a ∈ U.filter (λ a ↦ p ∣ a), (1 / ((p : ℝ) - 1)) * (f (a / p) / (a / p).totient)
    · refine ç λ a z ↦ ?_
      obtain ⟨y, r⟩ := Ë z; obtain ⟨u, w, _⟩ := Ë y
      have x : p * (a / p) = a := ë r
      have α : (a.totient : ℝ) = ((p : ℝ) - 1) * (a / p).totient := by
        have υ : a.totient = (p - 1) * (a / p).totient := by conv_lhs => rw [← x]; rw [totient_mul (ϕ (x.symm ▸ w)).1, totient_prime q]
        rw [υ, ė, cast_sub q.one_le, Ę]
      rw [α, one_div_mul_eq_div, div_div, mul_comm ((a / p).totient : ℝ)]
      have γ : (2 : ℝ) ≤ p := by exact_mod_cast q.two_le
      exact Ý (σ _ _ (div_pos (Â (Í u).1 r) q.pos) (À a p))
        (ä (by linarith) (Á _))
    · rw [← Ē, ← sum_image (f := λ m : ℕ ↦ f m / m.totient) ζ]
      have γ : (2 : ℝ) ≤ p := by exact_mod_cast q.two_le
      exact Ü (Ú ε λ _ _ _ ↦ ã (η _) (Á _)) (ã þ (by linarith))
  have υ : ∑ ab ∈ (U ×ˢ U).filter (λ ab ↦ ¬ Coprime ab.1 ab.2), (k ab.1 / ab.1.totient) * (j ab.2 / ab.2.totient) ≤
      ∑ p ∈ P, ∑ ab ∈ (U.filter (λ a ↦ p ∣ a)) ×ˢ (U.filter (λ b ↦ p ∣ b)), (k ab.1 / ab.1.totient) * (j ab.2 / ab.2.totient) :=
    (Ú ι λ _ _ _ ↦ ä (ã (d _) (Á _)) (ã (c _) (Á _))).trans
      (Ň P _ _ λ _ ↦ ä (ã (d _) (Á _)) (ã (c _) (Á _)))
  have D : ∑ p ∈ P, ∑ ab ∈ (U.filter (λ a ↦ p ∣ a)) ×ˢ (U.filter (λ b ↦ p ∣ b)), (k ab.1 / ab.1.totient) * (j ab.2 / ab.2.totient) ≤
      (∑ p ∈ P, (1 : ℝ) / ((p : ℝ) - 1) ^ 2) * (∑ a ∈ U, k a / a.totient) * (∑ b ∈ U, j b / b.totient) := by
    rw [ē, ē]; refine ç λ p δ ↦ ?_
    rw [sum_product]; dsimp only; rw [← sum_mul_sum]
    have γ : (2 : ℝ) ≤ p := by exact_mod_cast (Õ (Ë δ).1).2.two_le
    refine (é (s p δ k d h) (s p δ j c g)
      (å λ _ _ ↦ ã (c _) (Á _))
      (ä (ã þ (by linarith)) (å λ _ _ ↦ ã (d _) (Á _)))).trans_eq ?_
    rw [mul_mul_mul_comm, ← sq, one_div_pow]; ring
  have v : ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) - 1) ^ 2 ≤ 2 / (l : ℝ) := by
    have χ := Ő l N 1 (by omega); simp only [Ę] at χ
    have C : (4 : ℝ) ≤ l := by exact_mod_cast o
    exact χ.trans (by rw [ô (by linarith) (by linarith)]; linarith)
  exact υ.trans (D.trans (Û (Û v
    (å λ _ _ ↦ ã (d _) (Á _))) (å λ _ _ ↦ ã (c _) (Á _))))
lemma Ἅ {K o N m : ℕ} (q : 4 ≤ o)
    (l : ∀ p : ℕ, p.Prime → p ≤ o → p ∣ K)
    (c : ℕ → ℝ) (d : ∀ n, 0 ≤ c n) (e : ∀ a b, 1 ≤ a → a ≤ b → c b ≤ c a) :
    let U := ŀ K N
    let Ω := Æ (λ _ : Ψ m ↦ U)
    ∑ u ∈ Ω.filter (λ u ↦ ¬ Squarefree (∏ i, u i)), ∏ i, (c (u i) / (u i).totient) ≤
      (2 * (m : ℝ) ^ 2 / (o : ℝ)) * (∑ n ∈ U, c n / n.totient) ^ m := by
  intro U Ω
  set S := ∑ n ∈ U, c n / n.totient
  have ι : 0 ≤ S := å λ _ _ ↦ ã (d _) (Á _)
  set r := (univ : Ξ (Ψ m × Ψ m)).filter (λ s ↦ s.1 ≠ s.2)
  have ν : Ω.filter (λ u ↦ ¬ Squarefree (∏ i, u i)) ⊆
      r.biUnion (λ s ↦ Ω.filter (λ u ↦ ¬ Coprime (u s.1) (u s.2))) := λ u τ ↦ by
    obtain ⟨γ, z⟩ := Ë τ; have w := É γ
    rw [Ľ univ u (λ i _ ↦ (Í (Ë (w i)).1).1)] at z; push Not at z
    obtain ⟨i, _, j, _, θ, β⟩ := z (λ i _ ↦ (Ë (w i)).2.1)
    exact mem_biUnion.mpr ⟨(i, j), Ì ⟨ß _, θ⟩, Ì ⟨γ, β⟩⟩
  have y : ∀ s ∈ r, ∑ u ∈ Ω.filter (λ u ↦ ¬ Coprime (u s.1) (u s.2)), ∏ k, (c (u k) / (u k).totient) ≤ (2 / (o : ℝ)) * S ^ m := λ s θ ↦ by
    have α : s.1 ≠ s.2 := (Ë θ).2
    let η := {k : Ψ m // k ≠ s.1 ∧ k ≠ s.2}; let σ := Æ (λ _ : η ↦ U)
    have ζ : Fintype.card η = m - 2 := by
      have : Fintype.card η = ((univ.erase s.1).erase s.2).card := by
        rw [← card_coe]; exact Fintype.card_congr
          ⟨λ x ↦ ⟨x.1, Ò ⟨x.2.2, Ò ⟨x.2.1, ß _⟩⟩⟩,
           λ x ↦ ⟨x.1, (Ñ (Ñ x.2).2).1, (Ñ x.2).1⟩, λ _ ↦ rfl, λ _ ↦ rfl⟩
      rw [this, card_erase_of_mem (Ò ⟨α.symm, ß _⟩), card_erase_of_mem (ß _), Ě, Ç]; omega
    have ω : 2 ≤ m := by
      simpa using Fintype.card_le_of_injective (λ b : Bool ↦ if b then s.1 else s.2) (λ a b ξ ↦ by cases a <;> cases b <;> simp_all [α.symm])
    have δ : ∑ u ∈ Ω.filter (λ u ↦ ¬ Coprime (u s.1) (u s.2)), ∏ k, (c (u k) / (u k).totient) =
        (∑ κ ∈ (U ×ˢ U).filter (λ κ ↦ ¬ Coprime κ.1 κ.2), (c κ.1 / κ.1.totient) * (c κ.2 / κ.2.totient)) *
        ∑ v ∈ σ, ∏ k : η, (c (v k) / (v k).totient) := by
      rw [ē]; simp_rw [Ē, ← sum_product']
      refine sum_nbij' (λ u ↦ ((u s.1, u s.2), λ k : η ↦ u k.1))
        (λ x k ↦ if ρ : k = s.1 then x.1.1 else if h2 : k = s.2 then x.1.2 else x.2 ⟨k, ρ, h2⟩) ?_ ?_ ?_ ?_ ?_
      · intro u τ; obtain ⟨γ, β⟩ := Ë τ; have w := É γ
        exact Ð ⟨Ì ⟨Ð ⟨w _, w _⟩, β⟩, Ê λ k ↦ w k.1⟩
      · intro x χ; obtain ⟨ξ, ψ⟩ := Ï χ; obtain ⟨υ, β⟩ := Ë ξ; obtain ⟨B, A⟩ := Ï υ
        refine Ì ⟨Ê λ k ↦ ?_, by simp [α.symm, β]⟩
        split_ifs <;> [exact B; exact A; exact É ψ _]
      · intro u _; funext k; dsimp only; split_ifs with ρ h2; rw [ρ]; rw [h2]; rfl
      · intro x _; exact Prod.ext (Prod.ext (by simp) (by simp [α.symm])) (funext λ k ↦ by dsimp only; simp [k.2.1, k.2.2])
      · intro u _
        rw [← mul_prod_erase univ _ (ß s.1), ← mul_prod_erase (univ.erase s.1) _ (Ò ⟨α.symm, ß s.2⟩), ← Ĩ]
        congr 1; exact prod_bij (λ k φ ↦ (⟨k, (Ñ (Ñ φ).2).1, (Ñ φ).1⟩ : η))
          (λ _ _ ↦ ß _) (λ _ _ _ _ h ↦ Ć Subtype.val h) (λ k _ ↦ ⟨k.1, Ò ⟨k.2.2, Ò ⟨k.2.1, ß _⟩⟩, rfl⟩) (λ _ _ ↦ rfl)
    rw [δ, show ∑ v ∈ σ, ∏ k : η, (c (v k) / (v k).totient) = S ^ (m - 2) by
      dsimp only [σ]; rw [← prod_univ_sum (t := λ _ : η ↦ U) (f := λ _ n ↦ c n / (n.totient : ℝ)), ģ, Ě, ζ]]
    refine (Û (ř (N := N) q l c c d d e e) (î ι _)).trans_eq ?_
    rw [show (2 / (o : ℝ)) * S * S * S ^ (m - 2) = (2 / (o : ℝ)) * (S ^ 2 * S ^ (m - 2)) by ring, ← pow_add, show 2 + (m - 2) = m by omega]
  have ρ : ∑ u ∈ Ω.filter (λ u ↦ ¬ Squarefree (∏ i, u i)), ∏ k, (c (u k) / (u k).totient) ≤
      ∑ s ∈ r, ∑ u ∈ Ω.filter (λ u ↦ ¬ Coprime (u s.1) (u s.2)), ∏ k, (c (u k) / (u k).totient) :=
    (Ú ν λ _ _ _ ↦ æ λ _ _ ↦ ã (d _) (Á _)).trans
      (Ň r _ _ λ _ ↦ æ λ _ _ ↦ ã (d _) (Á _))
  have ε : (r.card : ℝ) ≤ (m : ℝ) ^ 2 := by
    have : r.card ≤ (univ : Ξ (Ψ m × Ψ m)).card := card_filter_le _ _
    simp only [Ě, card_prod, Ç] at this
    exact_mod_cast (by simpa [sq] using this : r.card ≤ m ^ 2)
  exact (ρ.trans ((ç y).trans_eq (by rw [ĥ, Ĝ]))).trans
    ((Û ε (by positivity)).trans_eq (by ring))
structure Ŏ (K : ℕ) where
  f : ℕ → ℝ
  g : ℕ → ℝ
  f1 : f 1 = 1
  g1 : g 1 = 1
  fpos : ∀ n, Squarefree n → n.Coprime K → 0 < f n
  gpos : ∀ n, Squarefree n → n.Coprime K → 0 < g n
  fmul : ∀ a b, Squarefree (a * b) → (a * b).Coprime K → f (a * b) = f a * f b
  gmul : ∀ a b, Squarefree (a * b) → (a * b).Coprime K → g (a * b) = g a * g b
  fg : ∀ n, Squarefree n → n.Coprime K → f n = ∑ u ∈ n.divisors, g u
lemma Ŏ.ἣ {ι : Type*} {K : ℕ} (M : Ŏ K) (s : Ξ ι) (d : ι → ℕ)
    (c : Squarefree (∏ i ∈ s, d i)) (b : (∏ i ∈ s, d i).Coprime K) : M.f (∏ i ∈ s, d i) = ∏ i ∈ s, M.f (d i) := by
  induction s using È with
  | empty => simp [M.f1]
  | @insert a t ha ih => rw [prod_insert ha] at c b ⊢; rw [M.fmul _ _ c b, prod_insert ha, ih (ϕ c).2.2 (Nat.coprime_mul_iff_left.mp b).2]
lemma Ŏ.Ἕ {ι : Type*} {K : ℕ} (M : Ŏ K) (s : Ξ ι) (d : ι → ℕ)
    (c : Squarefree (∏ i ∈ s, d i)) (b : (∏ i ∈ s, d i).Coprime K) : M.g (∏ i ∈ s, d i) = ∏ i ∈ s, M.g (d i) := by
  induction s using È with
  | empty => simp [M.g1]
  | @insert a t ha ih => rw [prod_insert ha] at c b ⊢; rw [M.gmul _ _ c b, prod_insert ha, ih (ϕ c).2.2 (Nat.coprime_mul_iff_left.mp b).2]
def Ŀ (ι : Type*) [Fintype ι] (K R : ℕ) : Ξ (ι → ℕ) :=
  (Æ (λ _ : ι ↦ Icc 1 R)).filter (λ d ↦ Squarefree (∏ i, d i) ∧ (∏ i, d i).Coprime K ∧ ∏ i, d i ≤ R)
lemma ļ {ι : Type*} [Fintype ι] {K R : ℕ} {d : ι → ℕ} (a : d ∈ Ŀ ι K R) :
    (∀ i, 1 ≤ d i) ∧ Squarefree (∏ i, d i) ∧ (∏ i, d i).Coprime K ∧ ∏ i, d i ≤ R := by
  obtain ⟨e, c, b, f⟩ := Ë a
  exact ⟨λ i ↦ (Í (É e i)).1, c, b, f⟩
lemma Ŕ {ι : Type*} [Fintype ι] {K R : ℕ} {v d : ι → ℕ}
    (b : v ∈ Ŀ ι K R) (a : ∀ i, 1 ≤ d i ∧ d i ∣ v i) : d ∈ Ŀ ι K R := by
  obtain ⟨k, g, f, h⟩ := ļ b
  have c : (∏ i, d i) ∣ (∏ i, v i) := ù _ _ λ i _ ↦ (a i).2
  have e : ∏ i, d i ≤ R := (Â (prod_pos λ i _ ↦ k i) c).trans h
  exact Ì ⟨Ê λ i ↦ Î ⟨(a i).1,
    (Â (prod_pos λ j _ ↦ (a j).1) (à d (ß i))).trans e⟩,
    g.squarefree_of_dvd c, f.coprime_dvd_left c, e⟩
def Ļ {r : ℕ} (i₀ : Ψ r) (d : {i : Ψ r // i ≠ i₀} → ℕ) (w0 : ℕ) : Ψ r → ℕ :=
  λ i ↦ if h : i = i₀ then w0 else d ⟨i, h⟩
lemma Ł {r : ℕ} (a : Ψ r) (d : {i : Ψ r // i ≠ a} → ℕ) (b : ℕ) :
    ∏ i : Ψ r, Ļ a d b i = b * ∏ i : {i : Ψ r // i ≠ a}, d i := by
  rw [← mul_prod_erase univ _ (ß a)]; congr 1
  · simp [Ļ]
  · exact prod_bij (λ i c ↦ (⟨i, (Ñ c).1⟩ : {i : Ψ r // i ≠ a})) (λ _ _ ↦ ß _)
      (λ _ _ _ _ h ↦ Ć Subtype.val h) (λ i _ ↦ ⟨i.1, Ò ⟨i.2, ß _⟩, rfl⟩)
      (λ i c ↦ by simp [Ļ, (Ñ c).1])
lemma ŋ {r : ℕ} (a : Ψ r) : Fintype.card {i : Ψ r // i ≠ a} = r - 1 := by
  simp [Fintype.card_subtype_compl]
lemma œ {ι : Type*} (s : Ξ ι) (f : ι → ℕ) (m : ℕ)
    (c : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Coprime (f i) (f j)) (b : ∀ i ∈ s, f i ∣ m) : (∏ i ∈ s, f i) ∣ m := by
  induction s using È with
  | empty => simp
  | @insert a t ha ih =>
    rw [prod_insert ha]
    exact (ü λ j d ↦ c a (Ù _ _) j (Ø d) (λ e ↦ ha (e ▸ d))).mul_dvd_of_dvd_of_dvd
      (b a (Ù _ _)) (ih (λ i h j d g ↦ c i (Ø h) j (Ø d) g) λ i h ↦ b i (Ø h))
lemma Ŝ {n : ℕ} (a : Squarefree n) : (Θ n : ℝ) ^ 2 = 1 := by
  rw [Γ a]; push_cast; simp [← pow_mul]
lemma ū {ι α : Type*} [Fintype ι] [ć ι] [CommMonoid α] (F : ι × ι → α) :
    ∏ p : ι × ι, F p = (∏ i, F (i, i)) * ∏ p ∈ univ.filter (λ p : ι × ι ↦ p.1 ≠ p.2), F p := by
  rw [← prod_filter_mul_prod_filter_not univ (λ p : ι × ι ↦ p.1 = p.2) F]; congr 1
  symm; exact prod_nbij (λ i ↦ (i, i)) (λ _ _ ↦ by simp) (λ _ _ _ _ h ↦ (Prod.mk.inj h).1)
    (λ p a ↦ by simp only [mem_coe, đ, ß, ĵ] at a; exact ⟨p.1, mem_coe.mpr (ß _), Prod.ext rfl a⟩)
    (λ _ _ ↦ rfl)
lemma ŕ {ι : Type*} [Fintype ι] [ć ι] {K R : ℕ}
    {v u : ι → ℕ} (f : v ∈ Ŀ ι K R) (c : u ∈ Ŀ ι K R) (b : ∀ i, v i ∣ u i) (F : ℕ → ℝ) :
    ∑ d ∈ (Ŀ ι K R).filter (λ d ↦ (∀ i, v i ∣ d i) ∧ (∀ i, d i ∣ u i)), F (∏ i, d i / v i) =
      ∑ k ∈ (∏ i, u i / v i).divisors, F k := by
  obtain ⟨m, _, _, _⟩ := ļ f; obtain ⟨z, y, _, _⟩ := ļ c
  let q : ι → ℕ := λ i ↦ u i / v i
  have g : ∀ i, v i * q i = u i := λ i ↦ ë (b i)
  have r : (∏ i, v i) * (∏ i, q i) = ∏ i, u i := by rw [← ī]; exact â rfl λ i _ ↦ g i
  have l := (ϕ (r.symm ▸ y)).2.2
  have h := (Ľ univ q λ i _ ↦ div_pos (Â (z i) (b i)) (m i)).mp l
  refine sum_nbij (λ d ↦ ∏ i, d i / v i) ?_ ?_ ?_ (λ _ _ ↦ rfl)
  · intro d τ; obtain ⟨_, n, o⟩ := Ë τ
    exact mem_divisors.mpr ⟨ù _ _ λ i _ ↦ div_dvd_div (n i) (o i), l.ne_zero⟩
  · intro ν ρ κ ξ β; dsimp only at β
    obtain ⟨_, x, δ⟩ := Ë ρ; obtain ⟨_, w, γ⟩ := Ë ξ
    funext i
    have p : ∀ d : ι → ℕ, (∀ j, v j ∣ d j) → (∀ j, d j ∣ u j) → d i / v i = Nat.gcd (∏ j, d j / v j) (q i) := λ d n o ↦ by
      rw [← mul_prod_erase univ (λ j ↦ d j / v j) (ß i), ĩ,
        (û λ j ζ ↦ (h.2 j (ß _) i (ß _) (Ñ ζ).1).coprime_dvd_left (div_dvd_div (n j) (o j))).gcd_mul_left_cancel,
        Nat.gcd_eq_left (div_dvd_div (n i) (o i))]
    have η : ν i / v i = κ i / v i := by rw [p ν x δ, p κ w γ, β]
    rw [← ë (x i), ← ë (w i), η]
  · intro k σ; obtain ⟨ε, _⟩ := mem_divisors.mp σ
    let d : ι → ℕ := λ i ↦ v i * Nat.gcd k (q i)
    have θ : d ∈ Ŀ ι K R := Ŕ c λ i ↦ ⟨Nat.mul_pos (m i) (Nat.gcd_pos_of_pos_right _ (div_pos (Â (z i) (b i)) (m i))),
      g i ▸ mul_dvd_mul_left (v i) (Å _ _)⟩
    refine ⟨d, mem_coe.mpr (Ì ⟨θ, λ i ↦ ą _ _, λ i ↦ g i ▸ mul_dvd_mul_left _ (Å _ _)⟩), ?_⟩
    dsimp only; rw [â rfl λ i _ ↦ Đ _ (m i)]
    have α : ∀ s : Ξ ι, ∏ i ∈ s, Nat.gcd k (q i) = Nat.gcd k (∏ i ∈ s, q i) := λ s ↦ by
      induction s using È with
      | empty => simp
      | @insert a t ha ih => rw [prod_insert ha, prod_insert ha, ih, (ü λ j ζ ↦ h.2 a (ß _) j (ß _) (λ e ↦ ha (e ▸ ζ))).gcd_mul]
    exact (α univ).trans (Nat.gcd_eq_left ε)
lemma Ἆ {ι : Type*} [Fintype ι] [ć ι]
    {K R : ℕ} (M : Ŏ K) (a : (ι → ℕ) → ℝ) :
    let S := Ŀ ι K R
    let y : (ι → ℕ) → ℝ := λ v ↦
      (Θ (∏ i, v i) : ℝ) * M.g (∏ i, v i) *
        ∑ d ∈ S.filter (λ d ↦ ∀ i, v i ∣ d i), a d / M.f (∏ i, d i)
    let rowP : (ι × ι → ℕ) → (ι → ℕ) := λ t i ↦ ∏ j, t (i, j)
    let colP : (ι × ι → ℕ) → (ι → ℕ) := λ t j ↦ ∏ i, t (i, j)
    let offDiag : Ξ (ι × ι) := univ.filter (λ p : ι × ι ↦ p.1 ≠ p.2)
    (∑ d ∈ S, ∑ e ∈ S, if (∀ i j : ι, i ≠ j → Coprime (d i) (e j)) then
        a d * a e / M.f (∏ i, Nat.lcm (d i) (e i)) else 0) =
      ∑ t ∈ (Ŀ (ι × ι) K R).filter (λ t ↦ rowP t ∈ S ∧ colP t ∈ S),
        (1 / ∏ i, M.g (t (i, i))) * (∏ p ∈ offDiag, (Θ (t p) : ℝ) / (M.g (t p)) ^ 2) *
          y (rowP t) * y (colP t) := by
  intro S y rowP colP offDiag
  set h := Ŀ (ι × ι) K R
  have l : ∀ t : ι × ι → ℕ, ∏ p : ι × ι, t p = ∏ i, rowP t i := λ t ↦ Fintype.prod_prod_type t
  have δ : ∀ t : ι × ι → ℕ, ∏ p : ι × ι, t p = ∏ j, colP t j := λ t ↦ Fintype.prod_prod_type_right t
  have J : ∀ d ∈ S, ∀ e ∈ S,
      (if (∀ i j : ι, i ≠ j → Coprime (d i) (e j)) then a d * a e / M.f (∏ i, Nat.lcm (d i) (e i)) else 0) =
      ∑ t ∈ h.filter (λ t ↦ (∀ i, rowP t i ∣ d i) ∧ (∀ j, colP t j ∣ e j)),
        (∏ i, M.g (t (i, i))) * (∏ p ∈ offDiag, (Θ (t p) : ℝ)) * (a d / M.f (∏ i, d i)) * (a e / M.f (∏ i, e i)) := λ d T e P ↦ by
    obtain ⟨q, m, c, G⟩ := ļ T; obtain ⟨B, β, z, _⟩ := ļ P
    let ψ := Æ (λ p : ι × ι ↦ (Nat.gcd (d p.1) (e p.2)).divisors)
    have h5 : ψ = h.filter (λ t ↦ (∀ i, rowP t i ∣ d i) ∧ (∀ j, colP t j ∣ e j)) := by
      ext t; simp only [ψ, h, Ŀ, ě, đ, ġ, mem_divisors, Nat.dvd_gcd_iff]
      constructor
      · intro ρ
        have ω := (Ľ univ e (λ j _ ↦ B j)).mp β
        have A := (Ľ univ d (λ i _ ↦ q i)).mp m
        have θ : ∀ i, rowP t i ∣ d i := λ i ↦ œ univ _ _
          (λ j₁ _ j₂ _ o ↦ ((ω.2 j₁ (ß _) j₂ (ß _) o).coprime_dvd_left (ρ (i, j₁)).1.2).coprime_dvd_right (ρ (i, j₂)).1.2) λ j _ ↦ (ρ (i, j)).1.1
        have χ : ∀ j, colP t j ∣ e j := λ j ↦ œ univ _ _
          (λ i₁ _ i₂ _ o ↦ ((A.2 i₁ (ß _) i₂ (ß _) o).coprime_dvd_left (ρ (i₁, j)).1.1).coprime_dvd_right (ρ (i₂, j)).1.1) λ i _ ↦ (ρ (i, j)).1.2
        have w : (∏ p, t p) ∣ (∏ i, d i) := (l t).symm ▸ ù _ _ λ i _ ↦ θ i
        have F : 0 < ∏ i, d i := prod_pos λ i _ ↦ q i
        exact ⟨⟨λ p ↦ ⟨Nat.pos_of_dvd_of_pos (ρ p).1.1 (q p.1), (Â (q p.1) (ρ p).1.1).trans ((Â F (à d (ß p.1))).trans G)⟩,
          m.squarefree_of_dvd w, c.coprime_dvd_left w, (Â F w).trans G⟩, θ, χ⟩
      · rintro ⟨_, θ, χ⟩ p
        exact ⟨⟨(à (λ j ↦ t (p.1, j)) (ß p.2)).trans (θ p.1),
          (à (λ i ↦ t (i, p.2)) (ß p.1)).trans (χ p.2)⟩, (Nat.gcd_pos_of_pos_left _ (q p.1)).ne'⟩
    have U : ∑ t ∈ ψ, (∏ i, M.g (t (i, i))) * (∏ p ∈ offDiag, (Θ (t p) : ℝ)) =
        if ∀ i j : ι, i ≠ j → Coprime (d i) (e j) then ∏ i, M.f (Nat.gcd (d i) (e i)) else 0 := by
      rw [á rfl λ t _ ↦ show (∏ i, M.g (t (i, i))) * (∏ p ∈ offDiag, (Θ (t p) : ℝ)) =
        ∏ p : ι × ι, if p.1 = p.2 then M.g (t p) else (Θ (t p) : ℝ) by
          rw [ū]; congr 1
          · exact â rfl λ _ _ ↦ by simp
          · exact â rfl λ p W ↦ by simp [(Ë W).2],
        ← prod_univ_sum (t := λ p : ι × ι ↦ (Nat.gcd (d p.1) (e p.2)).divisors) (f := λ p u ↦ if p.1 = p.2 then M.g u else (Θ u : ℝ)),
        ū]
      rw [prod_congr (s₁ := univ) rfl λ i _ ↦ show (∑ u ∈ (Nat.gcd (d i) (e i)).divisors, if (i, i).1 = (i, i).2 then M.g u else (Θ u : ℝ)) = M.f (Nat.gcd (d i) (e i)) by
          simp only [↓reduceIte]; have w := (Ä (d i) (e i)).trans (à d (ß i))
          exact (M.fg _ (m.squarefree_of_dvd w) (c.coprime_dvd_left w)).symm]
      rw [prod_congr (s₁ := offDiag) rfl λ p W ↦ show (∑ u ∈ (Nat.gcd (d p.1) (e p.2)).divisors, if p.1 = p.2 then M.g u else (Θ u : ℝ)) =
          if Coprime (d p.1) (e p.2) then 1 else 0 by simp only [(Ë W).2, ↓reduceIte]; exact Œ _]
      by_cases hcr : ∀ i j : ι, i ≠ j → Coprime (d i) (e j)
      · rw [if_pos hcr, prod_eq_one λ p W ↦ if_pos (hcr p.1 p.2 (Ë W).2), Ğ]
      · rw [if_neg hcr]; push Not at hcr; obtain ⟨i, j, o, h8⟩ := hcr
        rw [prod_eq_zero (Ì ⟨ß (i, j), o⟩) (if_neg h8), ğ]
    rw [← h5, ← ē, ← ē, U]; split_ifs with hcr
    · have b : (∏ i, M.f (Nat.gcd (d i) (e i))) * M.f (∏ i, Nat.lcm (d i) (e i)) = M.f (∏ i, d i) * M.f (∏ i, e i) := by
        have A := (Ľ univ d λ k _ ↦ q k).mp m
        have ω := (Ľ univ e λ k _ ↦ B k).mp β
        have σ : Squarefree (∏ i, Nat.lcm (d i) (e i)) :=
          (Ľ univ (λ i ↦ Nat.lcm (d i) (e i)) λ i _ ↦ lcm_pos (q i) (B i)).mpr
            ⟨λ i _ ↦ by
              rw [Ĺ]; intro s H k6
              have Q : d i ≠ 0 := by have := q i; omega
              have O : e i ≠ 0 := by have := B i; omega
              have D := (H.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero Q O)).mp (by rwa [sq])
              rw [Nat.factorization_lcm Q O] at D
              have hl : ∀ {n : ℕ}, n ≠ 0 → Squarefree n → n.factorization s ≤ 1 := λ hn h7 ↦ by
                by_contra X; exact H.not_isUnit (h7 s (by rw [← sq]; exact (H.pow_dvd_iff_le_factorization hn).mpr (by omega)))
              have := hl Q (A.1 i (ß _)); have := hl O (ω.1 i (ß _))
              change max ((d i).factorization s) ((e i).factorization s) ≥ 2 at D; omega,
            λ i _ j _ o ↦ ((((A.2 i (ß _) j (ß _) o).mul_right (hcr i j o)).coprime_dvd_right (Ã _ _)).mul_left
              (((hcr j i o.symm).symm.mul_right (ω.2 i (ß _) j (ß _) o)).coprime_dvd_right (Ã _ _))).coprime_dvd_left (Ã _ _)⟩
        have κ : (∏ i, Nat.lcm (d i) (e i)).Coprime K := û λ i _ ↦
          ((c.coprime_dvd_left (à d (ß i))).mul_left (z.coprime_dvd_left (à e (ß i)))).coprime_dvd_left (Ã _ _)
        rw [M.ἣ univ _ σ κ, M.ἣ univ d m c, M.ἣ univ e β z, ← ī, ← ī]
        refine â rfl λ i _ ↦ ?_
        have C := m.squarefree_of_dvd (à d (ß i)); have N := β.squarefree_of_dvd (à e (ß i))
        have φ := c.coprime_dvd_left (à d (ß i)); have E := z.coprime_dvd_left (à e (ß i))
        set r := Nat.gcd (d i) (e i); set ξ := d i / r; set ν := e i / r
        have α : r * ξ = d i := ë (Ä _ _)
        have ε : r * ν = e i := ë (Å _ _)
        have υ : Nat.lcm (d i) (e i) = r * (ξ * ν) :=
          Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left (e i) (q i)) (by
            have hm : r * Nat.lcm (d i) (e i) = d i * e i := Nat.gcd_mul_lcm (d i) (e i)
            change r * Nat.lcm (d i) (e i) = r * (r * (ξ * ν)); rw [hm, ← α, ← ε]; ring)
        have η : Squarefree (ξ * ν) := Nat.squarefree_mul_iff.mpr
          ⟨Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ (q i)), C.squarefree_of_dvd (α ▸ Ą _ _), N.squarefree_of_dvd (ε ▸ Ą _ _)⟩
        have x : (ξ * ν).Coprime K := (φ.coprime_dvd_left (α ▸ Ą _ _)).mul_left (E.coprime_dvd_left (ε ▸ Ą _ _))
        have τ : Squarefree (r * (ξ * ν)) := Nat.squarefree_mul_iff.mpr
          ⟨(ϕ (α.symm ▸ C)).1.mul_right (ϕ (ε.symm ▸ N)).1, C.squarefree_of_dvd (α ▸ ą _ _), η⟩
        rw [υ, M.fmul _ _ τ ((φ.coprime_dvd_left (α ▸ ą _ _)).mul_left x), M.fmul _ _ η x,
          ← α, ← ε, M.fmul _ _ (α.symm ▸ C) (α.symm ▸ φ), M.fmul _ _ (ε.symm ▸ N) (ε.symm ▸ E)]; ring
      have h4 := (M.fpos _ m c).ne'; have h3 := (M.fpos _ β z).ne'
      have L : M.f (∏ i, Nat.lcm (d i) (e i)) ≠ 0 := λ h0 ↦ mul_ne_zero h4 h3 (by rw [h0, ğ] at b; exact b.symm)
      field_simp [h4, h3, L]; linear_combination a d * a e * b.symm
    · simp
  rw [á rfl λ d T ↦ á rfl λ e P ↦ J d T e P]
  trans ∑ t ∈ h, ∑ d ∈ S, ∑ e ∈ S,
      if (∀ i, rowP t i ∣ d i) ∧ (∀ j, colP t j ∣ e j) then
        (∏ i, M.g (t (i, i))) * (∏ p ∈ offDiag, (Θ (t p) : ℝ)) * (a d / M.f (∏ i, d i)) * (a e / M.f (∏ i, e i)) else 0
  · simp_rw [Ĕ]; simp_rw [sum_comm (s := S) (t := h)]
  trans ∑ t ∈ h.filter (λ t ↦ rowP t ∈ S ∧ colP t ∈ S),
      (∏ i, M.g (t (i, i))) * (∏ p ∈ offDiag, (Θ (t p) : ℝ)) *
        (∑ d ∈ S.filter (λ d ↦ ∀ i, rowP t i ∣ d i), a d / M.f (∏ i, d i)) *
        (∑ e ∈ S.filter (λ e ↦ ∀ j, colP t j ∣ e j), a e / M.f (∏ i, e i))
  · rw [Ĕ]; refine á rfl λ t ρ ↦ ?_
    obtain ⟨V, _, _, _⟩ := ļ ρ
    by_cases hrc : rowP t ∈ S ∧ colP t ∈ S
    · rw [if_pos hrc, Ĕ, Ĕ, Ĩ, ē, Ē]
      refine á rfl λ d _ ↦ by rw [← Ĩ, Ē]; exact á rfl λ e _ ↦ by by_cases T : ∀ i, rowP t i ∣ d i <;> by_cases P : ∀ j, colP t j ∣ e j <;> simp [T, P]
    · rw [if_neg hrc]; refine sum_eq_zero λ d T ↦ sum_eq_zero λ e P ↦ if_neg λ ⟨h1, h2⟩ ↦ hrc
        ⟨Ŕ T λ i ↦ ⟨ϰ (prod_ne_zero_iff.mpr λ j _ ↦ by have := V (i, j); omega), h1 i⟩,
         Ŕ P λ j ↦ ⟨ϰ (prod_ne_zero_iff.mpr λ i _ ↦ by have := V (i, j); omega), h2 j⟩⟩
  refine á rfl λ t ρ ↦ ?_
  obtain ⟨_, ζ, γ, _⟩ := ļ (Ë ρ).1
  have X : M.g (∏ p, t p) = (∏ i, M.g (t (i, i))) * ∏ p ∈ offDiag, M.g (t p) := by rw [M.Ἕ univ t ζ γ, ū]
  have Z : ∏ i, M.g (t (i, i)) ≠ 0 := prod_ne_zero_iff.mpr λ i _ ↦ (M.gpos _ (ζ.squarefree_of_dvd (à t (ß (i, i)))) (γ.coprime_dvd_left (à t (ß (i, i))))).ne'
  have Y : ∏ p ∈ offDiag, M.g (t p) ≠ 0 := prod_ne_zero_iff.mpr λ p _ ↦ (M.gpos _ (ζ.squarefree_of_dvd (à t (ß p))) (γ.coprime_dvd_left (à t (ß p)))).ne'
  dsimp only [y]; rw [← l t, ← δ t, X, Ĭ, ĭ]
  set S1 := ∑ d ∈ S.filter (λ d ↦ ∀ i, rowP t i ∣ d i), a d / M.f (∏ i, d i)
  set S2 := ∑ e ∈ S.filter (λ e ↦ ∀ j, colP t j ∣ e j), a e / M.f (∏ i, e i)
  have h1 : (Θ (∏ p, t p) : ℝ) * ((∏ i, M.g (t (i, i))) * ∏ p ∈ offDiag, M.g (t p)) * S1 *
      ((Θ (∏ p, t p) : ℝ) * ((∏ i, M.g (t (i, i))) * ∏ p ∈ offDiag, M.g (t p)) * S2) =
      (∏ i, M.g (t (i, i))) ^ 2 * (∏ p ∈ offDiag, M.g (t p)) ^ 2 * S1 * S2 := by
    linear_combination (∏ i, M.g (t (i, i))) ^ 2 * (∏ p ∈ offDiag, M.g (t p)) ^ 2 * S1 * S2 * Ŝ ζ
  rw [mul_assoc _ ((Θ (∏ p, t p) : ℝ) * _ * S1), h1]; field_simp [Z, Y]
lemma Š {ι : Type*} [Fintype ι] [ć ι]
    {K R : ℕ} (r : 1 ≤ R) (M : Ŏ K) (c Y : (ι → ℕ) → ℝ)
    (b : ℝ) (o : 0 ≤ b)
    (m : ∀ u ∈ Ŀ ι K R, 0 ≤ Y u)
    (a : ∀ u ∈ Ŀ ι K R, ∀ v ∈ Ŀ ι K R, (∀ i, u i ∣ v i) → Y v ≤ Y u)
    (l : ∀ v ∈ Ŀ ι K R,
      |(Θ (∏ i, v i) : ℝ) * M.g (∏ i, v i) *
        ∑ d ∈ (Ŀ ι K R).filter (λ d ↦ ∀ i, v i ∣ d i), c d / M.f (∏ i, d i)| ≤ b * Y v) :
    let S := Ŀ ι K R
    let y : (ι → ℕ) → ℝ := λ v ↦
      (Θ (∏ i, v i) : ℝ) * M.g (∏ i, v i) *
        ∑ d ∈ S.filter (λ d ↦ ∀ i, v i ∣ d i), c d / M.f (∏ i, d i)
    |(∑ d ∈ S, ∑ e ∈ S, if (∀ i j : ι, i ≠ j → Coprime (d i) (e j)) then
        c d * c e / M.f (∏ i, Nat.lcm (d i) (e i)) else 0) -
      ∑ u ∈ S, (y u) ^ 2 / M.g (∏ i, u i)| ≤
      b ^ 2 * ((∑ n ∈ ŀ K R, (1 : ℝ) / (M.g n) ^ 2) ^ (Fintype.card ι * (Fintype.card ι - 1)) - 1) *
        ∑ u ∈ S, (Y u) ^ 2 / M.g (∏ i, u i) := by
  intro S y
  set ψ := Ŀ (ι × ι) K R
  set z : (ι × ι → ℕ) → (ι → ℕ) := λ t i ↦ ∏ j, t (i, j)
  set δ : (ι × ι → ℕ) → (ι → ℕ) := λ t j ↦ ∏ i, t (i, j)
  set w : Ξ (ι × ι) := univ.filter (λ p : ι × ι ↦ p.1 ≠ p.2)
  rw [Ἆ M c]
  set κ := ψ.filter (λ t ↦ z t ∈ S ∧ δ t ∈ S)
  set θ := κ.filter (λ t ↦ ¬ ∀ p ∈ w, t p = 1)
  have Q : ∑ t ∈ κ.filter (λ t ↦ ∀ p ∈ w, t p = 1), (1 / ∏ i, M.g (t (i, i))) *
        (∏ p ∈ w, (Θ (t p) : ℝ) / (M.g (t p)) ^ 2) * y (z t) * y (δ t) =
      ∑ u ∈ S, (y u) ^ 2 / M.g (∏ i, u i) := by
    symm; refine sum_nbij (λ u p ↦ if p.1 = p.2 then u p.1 else 1) ?_ ?_ ?_ ?_
    · intro u W; obtain ⟨V, α, x, D⟩ := ļ W
      have P : ∏ p : ι × ι, (if p.1 = p.2 then u p.1 else 1) = ∏ i, u i := by rw [ū, prod_eq_one λ p A ↦ if_neg (Ë A).2]; simp
      refine Ì ⟨Ì ⟨?_, by simpa [z] using W, by simpa [δ] using W⟩, λ p A ↦ if_neg (Ë A).2⟩
      simp only [ψ, Ŀ, đ, ě]
      refine ⟨λ p ↦ ?_, P.symm ▸ α, P.symm ▸ x, P.symm ▸ D⟩
      split_ifs; exact Î ⟨V _, (Â (prod_pos λ k _ ↦ V k) (à u (ß _))).trans D⟩; exact Î ⟨le_rfl, r⟩
    · intro _ _ _ _ C; funext i; simpa using congrFun C (i, i)
    · intro t G; obtain ⟨O, τ⟩ := Ë G; obtain ⟨_, β, _⟩ := Ë O
      have ρ : z t = λ i ↦ t (i, i) := funext λ i ↦ by
        dsimp only [z]; rw [← mul_prod_erase univ _ (ß i), prod_eq_one λ j hj ↦ τ (i, j) (Ì ⟨ß _, (Ñ hj).1.symm⟩), Ğ]
      refine ⟨λ i ↦ t (i, i), mem_coe.mpr (ρ ▸ β), funext λ p ↦ ?_⟩
      dsimp only; by_cases h : p.1 = p.2
      · rw [if_pos h, ← Prod.eta p, h]
      · rw [if_neg h, τ p (Ì ⟨ß _, h⟩)]
    · intro u W; obtain ⟨_, α, x, _⟩ := ļ W
      have ho : ∏ p ∈ w, (Θ (if p.1 = p.2 then u p.1 else 1) : ℝ) / (M.g (if p.1 = p.2 then u p.1 else 1)) ^ 2 = 1 :=
        prod_eq_one λ p A ↦ by simp [(Ë A).2, M.g1]
      dsimp only [z, δ]; simp only [prod_ite_eq, prod_ite_eq', ß, ↓reduceIte, ho, M.Ἕ univ u α x]; ring
  rw [← ý κ (λ t ↦ ∀ p ∈ w, t p = 1), Q, add_sub_cancel_left]
  let diagU (t : ι × ι → ℕ) (i : ι) := t (i, i); let offV (t : ι × ι → ℕ) (p : w) := t p.1
  let ω := (Æ (λ _ : w ↦ ŀ K R)).erase (λ _ ↦ 1)
  have υ : ∀ t ∈ θ, (diagU t, offV t) ∈ S ×ˢ ω := λ t G ↦ by
    obtain ⟨O, Z⟩ := Ë G; obtain ⟨N, β, _⟩ := Ë O; obtain ⟨J, ξ, L, X⟩ := ļ N
    exact Ð ⟨Ŕ β λ i ↦ ⟨J (i, i), à (λ j ↦ t (i, j)) (ß i)⟩,
      Ò ⟨λ h1 ↦ Z λ p A ↦ congrFun h1 ⟨p, A⟩, Ê λ p ↦ Ì
        ⟨Î ⟨J p.1, (Â (prod_pos λ q _ ↦ J q) (à t (ß p.1))).trans X⟩,
          ξ.squarefree_of_dvd (à t (ß p.1)), L.coprime_dvd_left (à t (ß p.1))⟩⟩⟩
  have h0 : ĉ (λ t ↦ (diagU t, offV t)) (θ : Set _) := λ _ _ _ _ C ↦ funext λ p ↦ by
    by_cases h : p.1 = p.2
    · rw [← Prod.eta p, h]; exact congrFun (Ć Prod.fst C) p.2
    · exact congrFun (Ć Prod.snd C) ⟨p, Ì ⟨ß _, h⟩⟩
  let F : (ι → ℕ) × (w → ℕ) → ℝ := λ U ↦ (b ^ 2 * (Y U.1) ^ 2 / M.g (∏ i, U.1 i)) * ∏ p : w, (1 : ℝ) / (M.g (U.2 p)) ^ 2
  have ν : ∀ t ∈ θ, |(1 / ∏ i, M.g (t (i, i))) * (∏ p ∈ w, (Θ (t p) : ℝ) / (M.g (t p)) ^ 2) * y (z t) * y (δ t)| ≤ F (diagU t, offV t) := λ t G ↦ by
    obtain ⟨N, β, χ⟩ := Ë (Ë G).1; obtain ⟨_, ξ, _, _⟩ := ļ N
    have B : diagU t ∈ S := (Ï (υ t G)).1; obtain ⟨_, α, x, _⟩ := ļ B
    have ε : |∏ p ∈ w, (Θ (t p) : ℝ) / (M.g (t p)) ^ 2| ≤ ∏ p : w, (1 : ℝ) / (M.g (offV t p)) ^ 2 := by
      rw [abs_prod, univ_eq_attach, ← prod_attach w]
      refine è (λ _ _ ↦ ï _) λ p _ ↦ ?_
      rw [ħ, ÿ (í (M.g (t p.1))), Γ (ξ.squarefree_of_dvd (à t (ß p.1)))]
      push_cast; simp [offV]
    have γ : 0 < ∏ i, M.g (t (i, i)) := by rw [← M.Ἕ univ (diagU t) α x]; exact M.gpos _ α x
    have h2 := (l _ β).trans (Ü (a _ B _ β λ i ↦ à (λ j ↦ t (i, j)) (ß i)) o)
    have h3 := (l _ χ).trans (Ü (a _ B _ χ λ j ↦ à (λ i ↦ t (i, j)) (ß j)) o)
    have σ : |y (z t) * y (δ t)| ≤ b ^ 2 * (Y (diagU t)) ^ 2 := by
      rw [Ħ]; exact (é h2 h3 (ï _) (ä o (m _ B))).trans_eq (by ring)
    rw [mul_assoc _ (y (z t)), Ħ, Ħ, abs_of_pos (one_div_pos.mpr γ)]
    refine (é (Ü ε (one_div_pos.mpr γ).le) σ (ï _)
      (ä (one_div_pos.mpr γ).le (æ λ _ _ ↦ by positivity))).trans_eq ?_
    dsimp only [F]; rw [← M.Ἕ univ (diagU t) α x]; ring
  have η : ∑ v ∈ ω, ∏ p : w, (1 : ℝ) / (M.g (v p)) ^ 2 =
      (∑ n ∈ ŀ K R, (1 : ℝ) / (M.g n) ^ 2) ^ (Fintype.card ι * (Fintype.card ι - 1)) - 1 := by
    have ζ : Fintype.card w = Fintype.card ι * (Fintype.card ι - 1) := by
      rw [card_coe]
      have E := card_filter_add_card_filter_not (s := (univ : Ξ (ι × ι))) (λ p : ι × ι ↦ p.1 = p.2)
      have φ : (univ.filter (λ p : ι × ι ↦ p.1 = p.2)).card = Fintype.card ι := by
        symm; exact card_bij (λ i _ ↦ (i, i)) (λ _ _ ↦ by simp) (λ _ _ _ _ h ↦ (Prod.mk.inj h).1)
          (λ p A ↦ by simp only [đ, ß, ĵ] at A; exact ⟨p.1, ß _, Prod.ext rfl A⟩)
      rw [Ě, card_prod, φ] at E; change Fintype.card ι + w.card = Fintype.card ι * Fintype.card ι at E
      have := Nat.mul_sub_left_distrib (Fintype.card ι) (Fintype.card ι) 1; rw [Ğ] at this; omega
    have T : (λ _ : w ↦ 1) ∈ Æ (λ _ : w ↦ ŀ K R) :=
      Ê λ _ ↦ Ì ⟨Î ⟨le_rfl, r⟩, squarefree_one, Nat.coprime_one_left _⟩
    rw [sum_erase_eq_sub T, ← prod_univ_sum (t := λ _ : w ↦ ŀ K R) (f := λ _ n ↦ (1 : ℝ) / (M.g n) ^ 2), ģ, Ě, ζ]; simp [M.g1]
  refine (ì _ _).trans ((ç ν).trans ((sum_image (f := F) h0).symm.trans_le ?_))
  refine (Ú (λ U H ↦ by obtain ⟨t, G, rfl⟩ := mem_image.mp H; exact υ t G) λ U H _ ↦ by
    obtain ⟨_, α, x, _⟩ := ļ (Ï H).1
    exact ä (ã (ä (í _) (í _)) (M.gpos _ α x).le) (æ λ _ _ ↦ by positivity)).trans_eq ?_
  dsimp only [F]; simp_rw [sum_product, ← Ē]; rw [← ē, η,
    show ∑ u ∈ S, b ^ 2 * (Y u) ^ 2 / M.g (∏ i, u i) = b ^ 2 * ∑ u ∈ S, (Y u) ^ 2 / M.g (∏ i, u i) by rw [mul_sum]; exact á rfl λ _ _ ↦ by ring]
  exact mul_right_comm _ _ _
lemma Ů {ι : Type*} [Fintype ι] [ć ι] {K R : ℕ}
    (M : Ŏ K) (y : (ι → ℕ) → ℝ) :
    let S := Ŀ ι K R
    let lam : (ι → ℕ) → ℝ := λ d ↦ (Θ (∏ i, d i) : ℝ) * M.f (∏ i, d i) *
      ∑ w ∈ S.filter (λ w ↦ ∀ i, d i ∣ w i), y w / M.g (∏ i, w i)
    ∀ v ∈ S, (Θ (∏ i, v i) : ℝ) * M.g (∏ i, v i) *
        ∑ d ∈ S.filter (λ d ↦ ∀ i, v i ∣ d i), lam d / M.f (∏ i, d i) = y v := by
  intro S lam v δ
  obtain ⟨γ, e, n, _⟩ := ļ δ
  set s := S.filter (λ w ↦ ∀ i, v i ∣ w i)
  have x : ∑ d ∈ s, lam d / M.f (∏ i, d i) =
      ∑ w ∈ s, (y w / M.g (∏ i, w i)) * ∑ d ∈ S.filter (λ d ↦ (∀ i, v i ∣ d i) ∧ (∀ i, d i ∣ w i)), (Θ (∏ i, d i) : ℝ) := by
    rw [á rfl λ d η ↦ show lam d / M.f (∏ i, d i) = ∑ w ∈ s, if ∀ i, d i ∣ w i then (y w / M.g (∏ i, w i)) * (Θ (∏ i, d i) : ℝ) else 0 by
      obtain ⟨ζ, b⟩ := Ë η; obtain ⟨_, α, o, _⟩ := ļ ζ
      dsimp only [lam]; rw [mul_div_right_comm, mul_div_cancel_right₀ _ (M.fpos _ α o).ne', Ē, ← sum_filter]
      exact á (by ext w; simp only [s, mem_filter]; exact ⟨λ ⟨l, a⟩ ↦ ⟨⟨l, λ i ↦ (b i).trans (a i)⟩, a⟩, λ ⟨⟨l, _⟩, a⟩ ↦ ⟨l, a⟩⟩) λ _ _ ↦ by ring,
      Ĳ]
    exact á rfl λ w _ ↦ by rw [← Ĕ, Ē]; exact á (by ext d; simp [s, mem_filter, and_assoc]) λ _ _ ↦ rfl
  have c : ∀ w ∈ s, (∑ d ∈ S.filter (λ d ↦ (∀ i, v i ∣ d i) ∧ (∀ i, d i ∣ w i)), (Θ (∏ i, d i) : ℝ)) =
      if w = v then (Θ (∏ i, v i) : ℝ) else 0 := λ w l ↦ by
    obtain ⟨u, m⟩ := Ë l; obtain ⟨_, t, _, _⟩ := ļ u
    have r : (∏ i, v i) * (∏ i, w i / v i) = ∏ i, w i := by rw [← ī]; exact â rfl λ i _ ↦ ë (m i)
    have q := ϕ (r.symm ▸ t)
    have β : ∑ d ∈ S.filter (λ d ↦ (∀ i, v i ∣ d i) ∧ (∀ i, d i ∣ w i)), (Θ (∏ i, d i) : ℝ) =
        (Θ (∏ i, v i) : ℝ) * ∑ k ∈ (∏ i, w i / v i).divisors, (Θ k : ℝ) := by
      rw [← ŕ δ u m (λ k ↦ (Θ k : ℝ)), Ē]
      refine á rfl λ d η ↦ ?_; obtain ⟨_, b, a⟩ := Ë η
      have p : ∏ i, d i = (∏ i, v i) * ∏ i, (d i / v i) := by rw [← ī]; exact â rfl λ i _ ↦ (ë (b i)).symm
      rw [p, Δ (q.1.coprime_dvd_right (ù _ _ λ i _ ↦ div_dvd_div (b i) (a i)))]; push_cast; rfl
    rw [β, Œ]
    by_cases hwe : w = v
    · subst hwe; rw [if_pos (prod_eq_one λ i _ ↦ Nat.div_self (γ i)), if_pos rfl, Ğ]
    · have z : ∏ i, w i / v i ≠ 1 := λ κ ↦ hwe (funext λ i ↦ by
        have θ : w i / v i = 1 := Nat.eq_one_of_dvd_one (κ ▸ à (λ j ↦ w j / v j) (ß i))
        rw [← ë (m i), θ, Ğ])
      rw [if_neg z, if_neg hwe, ğ]
  rw [x, á rfl λ w l ↦ by rw [c w l], sum_eq_single v (λ _ _ ε ↦ by rw [if_neg ε, mul_zero]) λ h ↦ (h (Ì ⟨δ, λ _ ↦ dvd_rfl⟩)).elim, if_pos rfl]
  rw [show (Θ (∏ i, v i) : ℝ) * M.g (∏ i, v i) * (y v / M.g (∏ i, v i) * (Θ (∏ i, v i) : ℝ)) =
    (Θ (∏ i, v i) : ℝ) ^ 2 * (M.g (∏ i, v i) * (y v / M.g (∏ i, v i))) by ring, Ŝ e, ĝ, mul_div_cancel₀ _ (M.gpos _ e n).ne']
lemma Ἑ {r K R : ℕ} (c : Ψ r) (y : (Ψ r → ℕ) → ℝ)
    (a : ∀ w ∈ Ŀ (Ψ r) K R, 0 ≤ y w)
    (b : ∀ u ∈ Ŀ (Ψ r) K R, ∀ w ∈ Ŀ (Ψ r) K R, (∀ i, u i ∣ w i) → y w ≤ y u) :
    let D := Ŀ (Ψ r) K R
    let D0 := Ŀ {i : Ψ r // i ≠ c} K R
    let Z : ({i : Ψ r // i ≠ c} → ℕ) → ℝ := λ v ↦
      ∑ w0 ∈ (Icc 1 R).filter (λ w0 ↦ Ļ c v w0 ∈ D), y (Ļ c v w0) / w0.totient
    (∀ u ∈ D0, 0 ≤ Z u) ∧ (∀ u ∈ D0, ∀ v ∈ D0, (∀ i, u i ∣ v i) → Z v ≤ Z u) := by
  intro D D0 Z
  refine ⟨λ _ _ ↦ å λ w0 d ↦ ã (a _ (Ë d).2) (Á _), λ u k v _ f ↦ ?_⟩
  have e : (Icc 1 R).filter (λ w0 ↦ Ļ c v w0 ∈ D) ⊆ (Icc 1 R).filter (λ w0 ↦ Ļ c u w0 ∈ D) := λ w0 d ↦ by
    obtain ⟨j, g⟩ := Ë d
    refine Ì ⟨j, Ŕ g λ i ↦ ?_⟩
    dsimp only [Ļ]; split_ifs with h; exact ⟨(Í j).1, dvd_rfl⟩; exact ⟨(ļ k).1 ⟨i, h⟩, f ⟨i, h⟩⟩
  exact (ç λ w0 d ↦ Ý
    (b _ (Ë (e d)).2 _ (Ë d).2 λ i ↦ by dsimp only [Ļ]; split_ifs with h; exact dvd_rfl; exact f ⟨i, h⟩) (Á _)).trans
    (Ú e λ w0 d _ ↦ ã (a _ (Ë d).2) (Á _))
lemma Ἂ {r K j R : ℕ} (x : 4 ≤ j) (o : 1 ≤ R)
    (e : ∀ p : ℕ, p.Prime → p ≤ j → p ∣ K)
    (c : Ψ r) (y : (Ψ r → ℕ) → ℝ)
    (l : ∀ w ∈ Ŀ (Ψ r) K R, 0 ≤ y w)
    (g : ∀ u ∈ Ŀ (Ψ r) K R, ∀ w ∈ Ŀ (Ψ r) K R, (∀ i, u i ∣ w i) → y w ≤ y u) :
    let D := Ŀ (Ψ r) K R
    let D0 := Ŀ {i : Ψ r // i ≠ c} K R
    let lam : (Ψ r → ℕ) → ℝ := λ d ↦
      (Θ (∏ i, d i) : ℝ) * (∏ i, d i : ℕ) *
        ∑ w ∈ D.filter (λ w ↦ ∀ i, d i ∣ w i), y w / ((∏ i, w i).totient : ℝ)
    let z : ({i : Ψ r // i ≠ c} → ℕ) → ℝ := λ v ↦
      (Θ (∏ i, v i) : ℝ) * (ľ (∏ i, v i) : ℝ) *
        ∑ d ∈ D0.filter (λ d ↦ ∀ i, v i ∣ d i), lam (Ļ c d 1) / ((∏ i, d i).totient : ℝ)
    let Z : ({i : Ψ r // i ≠ c} → ℕ) → ℝ := λ v ↦
      ∑ w0 ∈ (Icc 1 R).filter (λ w0 ↦ Ļ c v w0 ∈ D), y (Ļ c v w0) / (w0.totient : ℝ)
    ∀ v ∈ D0, |z v - Z v| ≤ (2 / (j : ℝ) + (exp (2 * ((r - 1 : ℕ) : ℝ) / j) - 1)) * Z v := by
  intro D D0 lam z Z v Y
  let G := {i : Ψ r // i ≠ c}
  obtain ⟨k0, S, X, _⟩ := ļ Y
  have φ : ∀ m : ℕ, Squarefree m → ∑ k ∈ m.divisors, (Θ k : ℝ) * ((k : ℝ) / k.totient) =
      (Θ m : ℝ) / m.totient := λ m ψ ↦ by
    have ω : ∀ p ∈ m.primeFactors, p.Prime := λ p ε ↦ ϱ ε
    rw [ņ ψ, sum_image (Ŋ ω)]
    have k4 : ∑ s ∈ m.primeFactors.powerset, (Θ (∏ p ∈ s, p) : ℝ) * (((∏ p ∈ s, p : ℕ) : ℝ) / ((∏ p ∈ s, p).totient : ℝ)) =
        ∏ p ∈ m.primeFactors, (1 + (-(p : ℝ) / ((p : ℝ) - 1))) := by
      rw [ĳ]; refine á rfl λ s hs ↦ ?_
      have ν := λ p ε ↦ ω p (Ó hs ε)
      have χ : Squarefree (∏ p ∈ s, p) := (Ľ s id λ p ε ↦ (ν p ε).one_le).mpr
        ⟨λ p ε ↦ (ν p ε).squarefree, λ p ε q hq h4 ↦ (coprime_primes (ν p ε) (ν q hq)).mpr h4⟩
      have k6 : (Θ (∏ p ∈ s, p) : ℝ) = (-1 : ℝ) ^ s.card := by
        rw [show ∏ p ∈ s, p = ∏ p ∈ s, id p from rfl, ń (λ k ↦ (Θ k : ℝ)) (by simp) (λ a b hc ↦ by rw [Δ hc, Int.cast_mul]) s id χ,
          show (∏ p ∈ s, (Θ (id p) : ℝ)) = ∏ _p ∈ s, (-1 : ℝ) from â rfl λ p ε ↦ by rw [id, ArithmeticFunction.moebius_apply_prime (ν p ε)]; norm_num, ģ]
      rw [← mul_div_assoc, k6, Ń χ, ň ν]
      push_cast; rw [Ĭ, prod_neg, show (∏ p ∈ s, ((p - 1 : ℕ) : ℝ)) = ∏ p ∈ s, ((p : ℝ) - 1) from â rfl λ p ε ↦ by rw [cast_sub (ν p ε).one_le, cast_one]]
    have k7 : (Θ m : ℝ) = (-1 : ℝ) ^ m.primeFactors.card := by
      have h3 : Squarefree (∏ p ∈ m.primeFactors, id p) := by simpa [ϵ ψ] using ψ
      conv_lhs => rw [← ϵ ψ]
      rw [show ∏ p ∈ m.primeFactors, p = ∏ p ∈ m.primeFactors, id p from rfl, ń (λ k ↦ (Θ k : ℝ)) (by simp) (λ a b hc ↦ by rw [Δ hc, Int.cast_mul]) m.primeFactors id h3,
        show (∏ p ∈ m.primeFactors, (Θ (id p) : ℝ)) = ∏ _p ∈ m.primeFactors, (-1 : ℝ) from â rfl λ p ε ↦ by rw [id, ArithmeticFunction.moebius_apply_prime (ω p ε)]; norm_num, ģ]
    rw [k4, k7, Ń ψ]; push_cast
    rw [show ((-1 : ℝ) ^ m.primeFactors.card) / ∏ p ∈ m.primeFactors, ((p - 1 : ℕ) : ℝ) = ∏ p ∈ m.primeFactors, (-1 / ((p : ℝ) - 1)) by
      rw [prod_div_distrib, ģ, show (∏ p ∈ m.primeFactors, ((p - 1 : ℕ) : ℝ)) = ∏ p ∈ m.primeFactors, ((p : ℝ) - 1) from â rfl λ p ε ↦ by rw [cast_sub (ω p ε).one_le, cast_one]]]
    refine â rfl λ p ε ↦ by
      have : (2 : ℝ) ≤ p := by exact_mod_cast (ω p ε).two_le
      field_simp [show (p : ℝ) - 1 ≠ 0 by linarith]; ring
  set σ := D0.filter (λ u ↦ ∀ i, v i ∣ u i)
  have k8 : z v = ((ľ (∏ i, v i) : ℝ) * (∏ i, v i : ℕ) / ((∏ i, v i).totient : ℝ) ^ 2) *
      ∑ u ∈ σ, ((Θ (∏ i, u i / v i) : ℝ) / ((∏ i, u i / v i).totient : ℝ) ^ 2) * Z u := by
    have L : ∑ d ∈ σ, lam (Ļ c d 1) / ((∏ i, d i).totient : ℝ) =
        ∑ u ∈ σ, (Z u / ((∏ i, u i).totient : ℝ)) * ∑ d ∈ D0.filter (λ d ↦ (∀ i, v i ∣ d i) ∧ (∀ i, d i ∣ u i)),
          (Θ (∏ i, d i) : ℝ) * (((∏ i, d i : ℕ) : ℝ) / ((∏ i, d i).totient : ℝ)) := by
      rw [á rfl λ d hd ↦ show lam (Ļ c d 1) / ((∏ i, d i).totient : ℝ) =
        ∑ u ∈ σ, if ∀ i, d i ∣ u i then (Z u / ((∏ i, u i).totient : ℝ)) * ((Θ (∏ i, d i) : ℝ) * (((∏ i, d i : ℕ) : ℝ) / ((∏ i, d i).totient : ℝ))) else 0 by
        obtain ⟨_, H⟩ := Ë hd; dsimp only [lam]; rw [Ł, one_mul]
        have a2 : ∑ w ∈ D.filter (λ w ↦ ∀ i, Ļ c d 1 i ∣ w i), y w / ((∏ i, w i).totient : ℝ) = ∑ u ∈ D0.filter (λ u ↦ ∀ i, d i ∣ u i), Z u / ((∏ i, u i).totient : ℝ) := by
          symm
          rw [show ∑ u ∈ D0.filter (λ u ↦ ∀ i, d i ∣ u i), Z u / ((∏ i, u i).totient : ℝ) =
            ∑ Q ∈ (D0.filter (λ u ↦ ∀ i, d i ∣ u i)).sigma (λ u ↦ (Icc 1 R).filter (λ w0 ↦ Ļ c u w0 ∈ D)),
              y (Ļ c Q.1 Q.2) / ((∏ i, Ļ c Q.1 Q.2 i).totient : ℝ) by
            rw [sum_sigma]; refine á rfl λ u _ ↦ by
              dsimp only [Z]; rw [sum_div]; exact á rfl λ w0 W ↦ by
                have T := (ļ (Ë W).2).2.1; rw [Ł] at T ⊢
                rw [totient_mul (ϕ T).1]; push_cast; ring]
          refine sum_nbij (λ Q ↦ Ļ c Q.1 Q.2) ?_ ?_ ?_ (λ _ _ ↦ rfl)
          · intro Q a0; obtain ⟨κ, W⟩ := mem_sigma.mp a0
            exact Ì ⟨(Ë W).2, λ i ↦ by dsimp only [Ļ]; split_ifs with h; exact one_dvd _; exact (Ë κ).2 ⟨i, h⟩⟩
          · intro a _ b _ A
            exact Sigma.ext (funext λ i ↦ by simpa [Ļ, i.2] using congrFun A i.1) (heq_of_eq (by simpa [Ļ] using congrFun A c))
          · intro w hw; obtain ⟨h9, a4⟩ := Ë hw; obtain ⟨τ, h8, V, υ⟩ := ļ h9
            let u : G → ℕ := λ i ↦ w i.1
            have ι : Ļ c u (w c) = w := funext λ i ↦ by dsimp only [Ļ, u]; split_ifs with h; rw [h]; rfl
            have γ : w c * ∏ i, u i = ∏ i, w i := by rw [← Ł, ι]
            have k3 : u ∈ D0 := by
              simp only [D0, Ŀ, đ, mem_piFinset]
              exact ⟨λ i ↦ Î ⟨τ i.1, (Â (prod_pos λ k _ ↦ τ k) (à w (ß i.1))).trans υ⟩,
                h8.squarefree_of_dvd (γ ▸ Ą _ _), V.coprime_dvd_left (γ ▸ Ą _ _),
                (Â (prod_pos λ k _ ↦ τ k) (γ ▸ Ą _ _)).trans υ⟩
            exact ⟨⟨u, w c⟩, mem_coe.mpr (mem_sigma.mpr ⟨Ì ⟨k3, λ i ↦ by simpa [Ļ, i.2] using a4 i.1⟩,
              Ì ⟨Î ⟨τ c, (Â (prod_pos λ k _ ↦ τ k) (à w (ß c))).trans υ⟩, ι.symm ▸ h9⟩⟩), ι⟩
        rw [a2, Ē, sum_div, ← sum_filter]
        exact á (by ext u; simp only [σ, mem_filter]; exact ⟨λ ⟨κ, ρ⟩ ↦ ⟨⟨κ, λ i ↦ (H i).trans (ρ i)⟩, ρ⟩, λ ⟨⟨κ, _⟩, ρ⟩ ↦ ⟨κ, ρ⟩⟩) λ _ _ ↦ by ring,
        Ĳ]
      exact á rfl λ u _ ↦ by rw [← Ĕ, Ē]; exact á (by ext d; simp [σ, mem_filter, and_assoc]) λ _ _ ↦ rfl
    have N : ∀ u ∈ σ, ∑ d ∈ D0.filter (λ d ↦ (∀ i, v i ∣ d i) ∧ (∀ i, d i ∣ u i)),
        (Θ (∏ i, d i) : ℝ) * (((∏ i, d i : ℕ) : ℝ) / ((∏ i, d i).totient : ℝ)) =
        (Θ (∏ i, v i) : ℝ) * (((∏ i, v i : ℕ) : ℝ) / ((∏ i, v i).totient : ℝ)) *
          ((Θ (∏ i, u i / v i) : ℝ) / ((∏ i, u i / v i).totient : ℝ)) := λ u κ ↦ by
      obtain ⟨δ, α⟩ := Ë κ; obtain ⟨_, β, _, _⟩ := ļ δ
      have η : (∏ i, v i) * (∏ i, u i / v i) = ∏ i, u i := by rw [← ī]; exact â rfl λ i _ ↦ ë (α i)
      have E := ϕ (η.symm ▸ β)
      rw [← φ (∏ i, u i / v i) E.2.2, ← ŕ Y δ α (λ k ↦ (Θ k : ℝ) * ((k : ℝ) / k.totient)), Ē]
      refine á rfl λ d hd ↦ ?_; obtain ⟨_, H, ρ⟩ := Ë hd
      have h6 : ∏ i, d i = (∏ i, v i) * ∏ i, (d i / v i) := by rw [← ī]; exact â rfl λ i _ ↦ (ë (H i)).symm
      have θ := E.1.coprime_dvd_right (ù _ _ λ i _ ↦ div_dvd_div (H i) (ρ i))
      rw [h6, Δ θ, totient_mul θ]; push_cast; ring
    change (Θ (∏ i, v i) : ℝ) * (ľ (∏ i, v i) : ℝ) * ∑ d ∈ σ, lam (Ļ c d 1) / ((∏ i, d i).totient : ℝ) = _
    rw [L, á rfl λ u κ ↦ by rw [N u κ], Ē, Ē]
    refine á rfl λ u κ ↦ ?_
    obtain ⟨δ, α⟩ := Ë κ; obtain ⟨_, β, _, _⟩ := ļ δ
    have η : (∏ i, v i) * (∏ i, u i / v i) = ∏ i, u i := by rw [← ī]; exact â rfl λ i _ ↦ ë (α i)
    rw [← η, totient_mul (ϕ (η.symm ▸ β)).1, ė]
    rw [show (Θ (∏ i, v i) : ℝ) * (ľ (∏ i, v i) : ℝ) *
      (Z u / (((∏ i, v i).totient : ℝ) * ((∏ i, u i / v i).totient : ℝ)) *
        ((Θ (∏ i, v i) : ℝ) * (((∏ i, v i : ℕ) : ℝ) / ((∏ i, v i).totient : ℝ)) *
          ((Θ (∏ i, u i / v i) : ℝ) / ((∏ i, u i / v i).totient : ℝ)))) =
      (Θ (∏ i, v i) : ℝ) ^ 2 *
        (((ľ (∏ i, v i) : ℝ) * (∏ i, v i : ℕ) / ((∏ i, v i).totient : ℝ) ^ 2) *
          ((Θ (∏ i, u i / v i) : ℝ) / ((∏ i, u i / v i).totient : ℝ) ^ 2 * Z u)) by ring,
      Ŝ S, ĝ]
  obtain ⟨ζ, C⟩ := Ἑ c y l g
  set P := (ľ (∏ i, v i) : ℝ) * (∏ i, v i : ℕ) / ((∏ i, v i).totient : ℝ) ^ 2
  have ξ := š x e S X
  set F := ∑ u ∈ σ.erase v, ((Θ (∏ i, u i / v i) : ℝ) / ((∏ i, u i / v i).totient : ℝ) ^ 2) * Z u
  have M : z v - Z v = (P - 1) * Z v + P * F := by
    have k9 : ∏ i, v i / v i = 1 := prod_eq_one λ i _ ↦ Nat.div_self (k0 i)
    rw [k8, ← add_sum_erase _ _ (Ì ⟨Y, λ _ ↦ dvd_rfl⟩), k9]
    simp only [ArithmeticFunction.moebius_apply_one, Int.cast_one, totient_one, Ę, one_pow, div_one, ĝ]; ring
  have h2 : |F| ≤ (exp (2 * ((r - 1 : ℕ) : ℝ) / j) - 1) * Z v := by
    let B := (Æ (λ _ : G ↦ ŀ K R)).erase (λ _ ↦ 1)
    have h5 : (σ.erase v).image (λ u i ↦ u i / v i) ⊆ B := λ q hq ↦ by
      obtain ⟨u, κ, rfl⟩ := mem_image.mp hq; obtain ⟨h4, a1⟩ := Ñ κ
      obtain ⟨δ, α⟩ := Ë a1; obtain ⟨k1, β, h0, k2⟩ := ļ δ
      exact Ò ⟨λ h1 ↦ h4 (funext λ i ↦ by rw [← ë (α i), congrFun h1 i, Ğ]),
        Ê λ i ↦ Ì ⟨Î ⟨div_pos (Â (k1 i) (α i)) (k0 i),
          (À _ _).trans ((Â (prod_pos λ k _ ↦ k1 k) (à u (ß i))).trans k2)⟩,
          β.squarefree_of_dvd ((Ă (α i)).trans (à u (ß i))),
          h0.coprime_dvd_left ((Ă (α i)).trans (à u (ß i)))⟩⟩
    have k5 : ĉ (λ (u : G → ℕ) i ↦ u i / v i) ((σ.erase v) : Set _) := λ u₁ h₁ u₂ h₂ A ↦ funext λ i ↦ by
      dsimp only at A; rw [← ë ((Ë (Ñ (mem_coe.mp h₁)).2).2 i),
        ← ë ((Ë (Ñ (mem_coe.mp h₂)).2).2 i), congrFun A i]
    have J : ∑ q ∈ B, ∏ i : G, (1 : ℝ) / ((q i).totient : ℝ) ^ 2 ≤ exp (2 * ((r - 1 : ℕ) : ℝ) / j) - 1 := by
      have h7 : (λ _ : G ↦ 1) ∈ Æ (λ _ : G ↦ ŀ K R) :=
        Ê λ _ ↦ Ì ⟨Î ⟨le_rfl, o⟩, squarefree_one, Nat.coprime_one_left _⟩
      rw [sum_erase_eq_sub h7, ← prod_univ_sum (t := λ _ : G ↦ ŀ K R) (f := λ _ n ↦ (1 : ℝ) / (n.totient : ℝ) ^ 2),
        ģ, Ě, ŋ c]
      simp only [totient_one, Ę, one_pow, div_one, Ĥ]
      have a7 := (ê (å λ _ _ ↦ by positivity) (ŧ (R := R) x e) (r - 1)).trans_eq (by rw [← İ, show ((r - 1 : ℕ) : ℝ) * (2 / (j : ℝ)) = 2 * ((r - 1 : ℕ) : ℝ) / j by ring])
      linarith
    refine (ì _ _).trans ?_
    trans ∑ u ∈ σ.erase v, (∏ i : G, (1 : ℝ) / ((u i / v i).totient : ℝ) ^ 2) * Z v
    · refine ç λ u κ ↦ ?_
      obtain ⟨δ, α⟩ := Ë (Ñ κ).2; obtain ⟨_, β, _, _⟩ := ļ δ
      have U := β.squarefree_of_dvd (ù _ _ λ i _ ↦ Ă (α i))
      rw [Ħ, ħ, ÿ (í ((∏ i, u i / v i).totient : ℝ)), ÿ (ζ u δ), ἁ U, Ė, ← ĭ,
        Γ U, Ĭ, Ĥ]
      push_cast; simp only [abs_pow, abs_neg, abs_one, one_pow]
      exact Ü (C v Y u δ α) (ã þ (æ λ _ _ ↦ í _))
    · rw [← ē, ← sum_image (f := λ q : G → ℕ ↦ ∏ i : G, (1 : ℝ) / ((q i).totient : ℝ) ^ 2) k5]
      exact Û ((Ú h5 λ _ _ _ ↦ æ λ _ _ ↦ by positivity).trans J) (ζ v Y)
  have O : |P - 1| ≤ 2 / (j : ℝ) := abs_le.mpr ⟨by linarith [ξ.1], by linarith [ξ.2, show (0 : ℝ) ≤ 2 / j by positivity]⟩
  refine (M ▸ Ā _ _).trans ?_
  rw [Ħ, Ħ, ÿ (ζ v Y), ÿ (by positivity : 0 ≤ P)]
  linarith [Û O (ζ v Y), é ξ.2 h2 (ï _) þ]
lemma Ż {r K g R : ℕ} (h : 6 ≤ g)
    (a : ∀ p : ℕ, p.Prime → p ≤ g → p ∣ K) (c : Ψ r)
    (Z : ({i : Ψ r // i ≠ c} → ℕ) → ℝ)
    (e : ∀ u ∈ Ŀ {i : Ψ r // i ≠ c} K R, 0 ≤ Z u)
    (b : ∀ u ∈ Ŀ {i : Ψ r // i ≠ c} K R, ∀ v ∈ Ŀ {i : Ψ r // i ≠ c} K R, (∀ i, u i ∣ v i) → Z v ≤ Z u) :
    let D0 := Ŀ {i : Ψ r // i ≠ c} K R
    let S_phi := ∑ u ∈ D0, (Z u) ^ 2 / ((∏ i, u i).totient : ℝ)
    let S_phi2 := ∑ u ∈ D0, (Z u) ^ 2 / (ľ (∏ i, u i) : ℝ)
    S_phi ≤ S_phi2 ∧ S_phi2 ≤ exp (4 * ((r - 1 : ℕ) : ℝ) / g) * S_phi := by
  intro D0 S_phi S_phi2
  let ν := {i : Ψ r // i ≠ c}
  have z : ∀ u ∈ D0, ¬ 2 ∣ ∏ i, u i := λ u o τ ↦
    prime_two.not_dvd_one ((ļ o).2.2.1.gcd_eq_one ▸ ς τ (a 2 prime_two (by omega)))
  have l : ∀ {n : ℕ}, Squarefree n → ľ n ≤ n.totient := λ ξ ↦ by rw [Ń ξ]; dsimp only [ľ]; exact prod_le_prod' λ _ _ ↦ by omega
  constructor
  · exact ç λ u o ↦ Þ (í _) (by exact_mod_cast ἂ (z u o)) (by exact_mod_cast l (ļ o).2.1)
  · rcases D0.eq_empty_or_nonempty with hemp | ⟨u0, m⟩
    · simp [S_phi2, S_phi, hemp]
    have ρ : (λ _ : ν ↦ 1) ∈ D0 := Ŕ m λ _ ↦ ⟨le_rfl, one_dvd _⟩
    have η : S_phi2 = ∑ d ∈ D0, (1 / (((∏ i, d i).totient : ℝ) * ľ (∏ i, d i))) *
        ∑ w ∈ D0.filter (λ w ↦ (λ i ↦ d i * w i) ∈ D0), (Z (λ i ↦ d i * w i)) ^ 2 / ((∏ i, w i).totient : ℝ) := by
      have υ : S_phi2 = ∑ u ∈ D0, ∑ d ∈ D0, if ∀ i, d i ∣ u i then (Z u) ^ 2 / (((∏ i, u i).totient : ℝ) * ľ (∏ i, d i)) else 0 := by
        refine á rfl λ u o ↦ ?_
        rw [div_eq_mul_one_div, Ŭ (ļ o).2.1 (z u o), ← Ĩ, Ē, ← Ĕ]
        have β := ŕ ρ o (λ _ ↦ one_dvd _) (λ k ↦ (Z u) ^ 2 * (1 / ((∏ i, u i).totient : ℝ)) * ((1 : ℝ) / ľ k))
        simp only [Nat.div_one, one_dvd, implies_true, ĵ] at β
        rw [← β]; exact á rfl λ _ _ ↦ by ring
      rw [υ, Ĳ]; refine á rfl λ d ε ↦ ?_
      rw [← Ĕ, Ē]
      refine sum_nbij' (λ u i ↦ u i / d i) (λ w i ↦ d i * w i) ?_ (λ w ζ ↦ Ì ⟨(Ë ζ).2, λ _ ↦ ą _ _⟩)
        (λ u o ↦ funext λ i ↦ ë ((Ë o).2 i))
        (λ _ _ ↦ funext λ i ↦ Đ _ ((ļ ε).1 i)) ?_
      · intro u o; obtain ⟨m, x⟩ := Ë o
        exact Ì ⟨Ŕ m λ i ↦ ⟨div_pos (Â ((ļ m).1 i) (x i)) ((ļ ε).1 i), Ă (x i)⟩,
          (funext λ i ↦ ë (x i) : (λ i ↦ d i * (u i / d i)) = u).symm ▸ m⟩
      · intro u o; obtain ⟨m, x⟩ := Ë o
        have θ : (λ i ↦ d i * (u i / d i)) = u := funext λ i ↦ ë (x i)
        have s : (∏ i, d i) * (∏ i, u i / d i) = ∏ i, u i := by rw [← ī]; exact Ć (Finset.prod univ) θ
        rw [θ, ← s, totient_mul (ϕ (s.symm ▸ (ļ m).2.1)).1, ė]; ring
    have y : D0 ⊆ Æ (λ _ : ν ↦ ŀ K R) := λ d ε ↦ by
      obtain ⟨ι, q, δ, κ⟩ := ļ ε
      exact Ê λ i ↦ Ì ⟨Î ⟨ι i,
        (Â (prod_pos λ k _ ↦ ι k) (à d (ß i))).trans κ⟩,
        q.squarefree_of_dvd (à d (ß i)), δ.coprime_dvd_left (à d (ß i))⟩
    have α : ∑ d ∈ D0, (1 : ℝ) / (((∏ i, d i).totient : ℝ) * ľ (∏ i, d i)) ≤ exp (4 * ((r - 1 : ℕ) : ℝ) / g) := by
      trans ∑ d ∈ D0, ∏ i, (1 : ℝ) / (ľ (d i) : ℝ) ^ 2
      · refine ç λ d ε ↦ ?_
        obtain ⟨_, q, _, _⟩ := ļ ε
        have j : 0 < (ľ (∏ i, d i) : ℝ) := by exact_mod_cast ἂ (z d ε)
        have γ : (ľ (∏ i, d i) : ℝ) = ∏ i, (ľ (d i) : ℝ) := by
          rw [← Ė]; exact_mod_cast ń ľ (by simp [ľ]) (λ _ _ σ ↦ Ἄ σ) univ d q
        refine (Þ þ (mul_pos j j) (Û (by exact_mod_cast l q) j.le)).trans_eq ?_
        rw [← sq, γ, Ĭ, Ĥ, ĭ]
      · refine (Ú y λ _ _ _ ↦ æ λ _ _ ↦ by positivity).trans ?_
        rw [← prod_univ_sum (t := λ _ : ν ↦ ŀ K R) (f := λ _ n ↦ (1 : ℝ) / (ľ n : ℝ) ^ 2), ģ, Ě, ŋ c]
        exact (ê (å λ _ _ ↦ by positivity) (ş h a) _).trans_eq (by rw [← İ]; congr 1; ring)
    rw [η]
    refine (ç λ d _ ↦ Ü
      ((ç λ w ζ ↦ Ý (ê (e _ (Ë ζ).2)
        (b w (Ë ζ).1 _ (Ë ζ).2 λ _ ↦ Ą _ _) 2) (Á _)).trans
        (Ú (filter_subset _ _) λ _ _ _ ↦ by positivity)) (by positivity)).trans ?_
    rw [← ē]; exact Û α (å λ _ _ ↦ by positivity)
lemma ἇ {r : ℕ} (a : 16 ≤ r) : (r : ℝ) ^ (1 / 4 : ℝ) ≤ (r : ℝ) / 4 := by
  have b : (16 : ℝ) ≤ r := by exact_mod_cast a
  refine le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by linarith) ?_
  rw [← ķ, ← rpow_mul (by linarith)]; norm_num
  have : (256 : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
  rw [show ((r : ℝ) / 4) ^ 4 = (r : ℝ) * (r : ℝ) * (r : ℝ) ^ 2 / 256 by ring]; nlinarith
lemma Ś {g : ℝ → ℝ} {α_s : ℝ} (hα : 0 < α_s) (hg_anti : Ĉ g (Č 0)) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    g (log (b : ℝ) / α_s) ≤ g (log (a : ℝ) / α_s) :=
  hg_anti (ã (ò (by exact_mod_cast ha)) hα.le) (ã (ò (by exact_mod_cast (ha.trans hab))) hα.le)
    (Ý (ñ (by exact_mod_cast (by omega : 0 < a)) (by exact_mod_cast hab)) hα.le)
lemma ż {ι : Type*} [Fintype ι] {r K R N : ℕ} {a B : ℝ} (g : 0 < a) (b : R = ⌊exp ((r : ℝ) * a)⌋₊) (f : B ≤ r)
    {u : ι → ℕ} (d : ∀ i, u i ∈ ŀ K N) (c : Squarefree (∏ i, u i)) (e : ∑ i, log (u i : ℝ) / a ≤ B) : u ∈ Ŀ ι K R := by
  have j : ∀ i, 1 ≤ u i := λ i ↦ (Í (Ë (d i)).1).1
  have h : ∏ i, u i ≤ R := by
    rw [b]; refine le_floor ?_
    have l : log ((∏ i, u i : ℕ) : ℝ) ≤ (r : ℝ) * a := by
      rw [Ė, log_prod λ i _ ↦ by exact_mod_cast (ϰ (by have := j i; omega)).ne']
      have := Û (e.trans f) g.le
      rwa [ē, á rfl λ i _ ↦ div_mul_cancel₀ _ g.ne'] at this
    rw [← exp_log (show (0 : ℝ) < (∏ i, u i : ℕ) by exact_mod_cast prod_pos λ i _ ↦ j i)]
    exact ð l
  simp only [Ŀ, đ, ě]
  exact ⟨λ i ↦ Î ⟨j i, (Â (prod_pos λ k _ ↦ j k) (à u (ß i))).trans h⟩,
    c, û λ i _ ↦ (Ë (d i)).2.2, h⟩
lemma Ũ {r K o m : ℕ} (j : 16 ≤ r) (k : m ≤ r) (t : 4 ≤ o)
    (d : ∀ p : ℕ, p.Prime → p ≤ o → p ∣ K)
    {c : ℝ} (q : 0 < c) {g : ℝ → ℝ} (l : ∀ u, 0 ≤ g u ∧ g u ≤ 1)
    (e : Ĉ g (Č 0)) (B : ℝ) :
    let U := ŀ K ⌊exp ((r : ℝ) ^ (1 / 4 : ℝ) * c)⌋₊
    let S2 := ∑ n ∈ U, (g (log (n : ℝ) / c)) ^ 2 / (n.totient : ℝ)
    let μ := (∑ n ∈ U, (log (n : ℝ) / c) * (g (log (n : ℝ) / c)) ^ 2 / (n.totient : ℝ)) / S2
    let σ2 := (∑ n ∈ U, (log (n : ℝ) / c) ^ 2 * (g (log (n : ℝ) / c)) ^ 2 / (n.totient : ℝ)) / S2
    0 < S2 → (m : ℝ) * μ + (r : ℝ) / 3 ≤ B → σ2 ≤ 2 * (r : ℝ) ^ (1 / 2 : ℝ) →
    ∑ u ∈ (Æ (λ _ : Ψ m ↦ U)).filter (λ u ↦ ¬ (Squarefree (∏ i, u i) ∧ ∑ i, log (u i : ℝ) / c ≤ B)),
        ∏ i, ((g (log (u i : ℝ) / c)) ^ 2 / ((u i).totient : ℝ)) ≤
      (2 * (r : ℝ) ^ 2 / (o : ℝ) + 18 / √(r : ℝ)) * S2 ^ m := by
  intro U S2 μ σ2 α τ ι
  set Ω := Æ (λ _ : Ψ m ↦ U)
  set w : ℕ → ℝ := λ n ↦ (g (log (n : ℝ) / c)) ^ 2 / (n.totient : ℝ)
  have v : ∀ n, 0 ≤ w n := λ n ↦ ã (í _) (Á _)
  set A := Ω.filter (λ u ↦ ¬ Squarefree (∏ i, u i)); set C := Ω.filter (λ u ↦ B < ∑ i, log (u i : ℝ) / c)
  have η : Ω.filter (λ u ↦ ¬ (Squarefree (∏ i, u i) ∧ ∑ i, log (u i : ℝ) / c ≤ B)) ⊆ A ∪ C := λ u κ ↦ by
    obtain ⟨ζ, β⟩ := Ë κ; rw [not_and_or, not_le] at β
    exact mem_union.mpr (β.imp (λ h ↦ Ì ⟨ζ, h⟩) (λ h ↦ Ì ⟨ζ, h⟩))
  have υ : ∑ u ∈ A, ∏ i, w (u i) ≤ (2 * (r : ℝ) ^ 2 / (o : ℝ)) * S2 ^ m := by
    have ξ := Ἅ (N := ⌊exp ((r : ℝ) ^ (1 / 4 : ℝ) * c)⌋₊) (m := m) t d
      (λ n ↦ (g (log (n : ℝ) / c)) ^ 2) (λ _ ↦ í _) λ a b ν θ ↦ ê (l _).1 (Ś q e ν θ) 2
    have : (m : ℝ) ≤ r := by exact_mod_cast k
    exact ξ.trans (Û (Ý (by nlinarith) (Á _)) (î α.le _))
  have σ : ∑ u ∈ C, ∏ i, w (u i) ≤ (18 / √(r : ℝ)) * S2 ^ m := by
    have ρ : (16 : ℝ) ≤ r := by exact_mod_cast j
    have z : (∑ a ∈ U, w a * (log (a : ℝ) / c)) / ∑ a ∈ U, w a = μ := by dsimp only [μ, S2, w]; congr 1; exact á rfl λ _ _ ↦ by ring
    have γ : (∑ a ∈ U, w a * (log (a : ℝ) / c) ^ 2) / ∑ a ∈ U, w a = σ2 := by dsimp only [σ2, S2, w]; congr 1; exact á rfl λ _ _ ↦ by ring
    have x := ἃ U w (λ n ↦ log (n : ℝ) / c) (λ _ _ ↦ v _) m B α (by rw [z]; linarith)
    dsimp only at x; rw [z, γ] at x
    have ε : (m : ℝ) * σ2 / (B - (m : ℝ) * μ) ^ 2 ≤ 18 / √(r : ℝ) := by
      have δ : (m : ℝ) ≤ r := by exact_mod_cast k
      have y : σ2 ≤ 2 * √(r : ℝ) := by rwa [sqrt_eq_rpow]
      refine (div_le_div₀ (by positivity) (é δ y (ã (å λ _ _ ↦ by positivity) α.le) (by linarith))
        (by positivity) (ê (by linarith) (by linarith : (r : ℝ) / 3 ≤ B - m * μ) 2)).trans_eq ?_
      rw [div_eq_div_iff (by positivity) (sqrt_pos.mpr (by linarith)).ne']
      nlinarith [mul_self_sqrt (by linarith : (0 : ℝ) ≤ r)]
    exact x.trans (Û ε (î α.le _))
  have := sum_union_inter (s₁ := A) (s₂ := C) (f := λ u ↦ ∏ i, w (u i))
  have := Ú η (f := λ u ↦ ∏ i, w (u i)) λ _ _ _ ↦ æ λ _ _ ↦ v _
  have := sum_nonneg (s := A ∩ C) (f := λ u ↦ ∏ i, w (u i)) λ _ _ ↦ æ λ _ _ ↦ v _
  linarith
lemma Ἇ {r K c R : ℕ} (m : 16 ≤ r) (z : 6 ≤ c) (x : 4 * r ^ 2 ≤ c)
    (s : 1 ≤ R) (b : ∀ p : ℕ, p.Prime → p ≤ c → p ∣ K)
    {a : ℝ} (q : 0 < a) (o : R = ⌊exp ((r : ℝ) * a)⌋₊)
    {g : ℝ → ℝ} (l : ∀ u, 0 ≤ g u ∧ g u ≤ 1) (h : Ĉ g (Č 0))
    (k : ∀ u, u < 0 ∨ (r : ℝ) ^ (1 / 4 : ℝ) ≤ u → g u = 0) :
    let U := ŀ K ⌊exp ((r : ℝ) ^ (1 / 4 : ℝ) * a)⌋₊
    let S2 := ∑ n ∈ U, (g (log (n : ℝ) / a)) ^ 2 / (n.totient : ℝ)
    let μ := (∑ n ∈ U, (log (n : ℝ) / a) * (g (log (n : ℝ) / a)) ^ 2 / (n.totient : ℝ)) / S2
    let σ2 := (∑ n ∈ U, (log (n : ℝ) / a) ^ 2 * (g (log (n : ℝ) / a)) ^ 2 / (n.totient : ℝ)) / S2
    0 < S2 → μ ≤ 1 / 3 → σ2 ≤ 2 * (r : ℝ) ^ (1 / 2 : ℝ) →
    let D := Ŀ (Ψ r) K R
    let y : (Ψ r → ℕ) → ℝ := λ d ↦ ∏ i : Ψ r, g (log (d i : ℝ) / a)
    let lam : (Ψ r → ℕ) → ℝ := λ d ↦ (Θ (∏ i, d i) : ℝ) * ((∏ i, d i : ℕ) : ℝ) *
      ∑ w ∈ D.filter (λ w ↦ ∀ i, d i ∣ w i), y w / ((∏ i, w i).totient : ℝ)
    |(∑ d ∈ D, ∑ e ∈ D, if (∀ i j : Ψ r, i ≠ j → Coprime (d i) (e j)) then
        lam d * lam e / ((∏ i, Nat.lcm (d i) (e i) : ℕ) : ℝ) else 0) - S2 ^ r| ≤
      (20 * (r : ℝ) ^ 2 / (c : ℝ) + 20 / √(r : ℝ)) * S2 ^ r := by
  intro U S2 μ σ2 E S G D y lam
  have V : (16 : ℝ) ≤ r := by exact_mod_cast m
  have O : 4 * (r : ℝ) ^ 2 ≤ c := by exact_mod_cast x
  have τ : (0 : ℝ) < c := by exact_mod_cast (by omega : 0 < c)
  let δ : Ŏ K := {
    f := λ n ↦ (n : ℝ), g := λ n ↦ (n.totient : ℝ), f1 := by simp, g1 := by simp
    fpos := λ n ν _ ↦ by exact_mod_cast ϰ ν.ne_zero
    gpos := λ n ν _ ↦ by exact_mod_cast ă (ϰ ν.ne_zero)
    fmul := λ _ _ _ _ ↦ by push_cast; rfl
    gmul := λ _ _ ν _ ↦ by rw [totient_mul (ϕ ν).1, ė]
    fg := λ n _ _ ↦ by exact_mod_cast (Nat.sum_totient n).symm }
  have ι : ∀ u ∈ D, 0 ≤ y u := λ _ _ ↦ æ λ _ _ ↦ (l _).1
  have κ : ∀ u ∈ D, ∀ v ∈ D, (∀ i, u i ∣ v i) → y v ≤ y u := λ u θ v F H ↦
    è (λ _ _ ↦ (l _).1) λ i _ ↦ Ś q h ((ļ θ).1 i) (Â ((ļ F).1 i) (H i))
  have ρ := Ů (R := R) δ y; dsimp only at ρ
  let γ : (Ψ r → ℕ) → ℝ := λ d ↦ (Θ (∏ i, d i) : ℝ) * δ.f (∏ i, d i) *
    ∑ w ∈ @Finset.filter _ (λ w ↦ ∀ i, d i ∣ w i) (λ _ ↦ Fintype.decidableForallFintype) (Ŀ (Ψ r) K R), y w / δ.g (∏ i, w i)
  have ξ : γ = lam := funext λ d ↦ by dsimp only [γ, lam, δ, D]; congr 1; exact á (filter_congr_decidable ..) λ _ _ ↦ rfl
  have β := Š s δ γ y 1 þ ι κ λ v F ↦ by rw [ρ v F, ĝ, ÿ (ι v F)]
  dsimp only at β
  set α := ∑ u ∈ D, (y u) ^ 2 / ((∏ i, u i).totient : ℝ)
  rw [show ∑ u ∈ Ŀ (Ψ r) K R, ((Θ (∏ i, u i) : ℝ) * δ.g (∏ i, u i) *
      ∑ d ∈ @Finset.filter _ (λ d ↦ ∀ i, u i ∣ d i) (λ _ ↦ Fintype.decidableForallFintype) (Ŀ (Ψ r) K R), γ d / δ.f (∏ i, d i)) ^ 2 / δ.g (∏ i, u i) = α from
    á rfl λ u θ ↦ by rw [ρ u θ], ξ] at β
  dsimp only [δ] at β
  have ζ : ∀ u ∈ D, (y u) ^ 2 / ((∏ i, u i).totient : ℝ) = ∏ i : Ψ r, ((g (log (u i : ℝ) / a)) ^ 2 / ((u i).totient : ℝ)) := λ u θ ↦ by
    dsimp only [y]; rw [ἁ (ļ θ).2.1, Ė, ← ĭ, Ĭ]
  set Ω := Æ (λ _ : Ψ r ↦ U)
  have η : ∑ u ∈ Ω, ∏ i : Ψ r, ((g (log (u i : ℝ) / a)) ^ 2 / ((u i).totient : ℝ)) = S2 ^ r := by
    dsimp only [Ω]; rw [← prod_univ_sum (t := λ _ : Ψ r ↦ U) (f := λ _ n ↦ (g (log (n : ℝ) / a)) ^ 2 / (n.totient : ℝ)), ģ, Ě, Ç]
  have σ : α ≤ S2 ^ r := by
    rw [← η, show α = ∑ u ∈ D.filter (λ u ↦ u ∈ Ω), ∏ i, ((g (log (u i : ℝ) / a)) ^ 2 / ((u i).totient : ℝ)) by
      rw [sum_filter]; refine á rfl λ u θ ↦ ?_
      by_cases hΩ : u ∈ Ω; · rw [if_pos hΩ, ζ u θ]
      · rw [if_neg hΩ]; simp only [Ω, ě, not_forall] at hΩ; obtain ⟨i, T⟩ := hΩ; obtain ⟨A, ω, φ, _⟩ := ļ θ
        have M : (r : ℝ) ^ (1 / 4 : ℝ) ≤ log (u i : ℝ) / a := by
          by_contra hlt; push Not at hlt
          exact T (Ì ⟨Î ⟨A i, le_floor (by rw [← exp_log (show (0 : ℝ) < u i by exact_mod_cast A i)]; exact (exp_lt_exp.mpr ((div_lt_iff₀ q).mp hlt)).le)⟩,
            ω.squarefree_of_dvd (à u (ß i)), φ.coprime_dvd_left (à u (ß i))⟩)
        dsimp only [y]; rw [prod_eq_zero (ß i) (k _ (Or.inr M))]; simp]
    exact Ú (λ _ θ ↦ (Ë θ).2) λ _ _ _ ↦ æ λ _ _ ↦ ã (í _) (Á _)
  have C : S2 ^ r - (2 * (r : ℝ) ^ 2 / (c : ℝ) + 18 / √(r : ℝ)) * S2 ^ r ≤ α := by
    have J := Ũ m le_rfl (by omega) b q l h (r : ℝ) E (by have := Ü S (Á r); linarith) G
    have υ := ý Ω (λ u ↦ Squarefree (∏ i, u i) ∧ ∑ i, log (u i : ℝ) / a ≤ (r : ℝ))
      (λ u ↦ ∏ i, ((g (log (u i : ℝ) / a)) ^ 2 / ((u i).totient : ℝ)))
    rw [η] at υ
    have N : ∑ u ∈ Ω.filter (λ u ↦ Squarefree (∏ i, u i) ∧ ∑ i, log (u i : ℝ) / a ≤ (r : ℝ)), ∏ i, ((g (log (u i : ℝ) / a)) ^ 2 / ((u i).totient : ℝ)) ≤ α := by
      rw [show α = ∑ u ∈ D, ∏ i, ((g (log (u i : ℝ) / a)) ^ 2 / ((u i).totient : ℝ)) from á rfl ζ]
      exact Ú (λ u θ ↦ ż q o le_rfl (É (Ë θ).1) (Ë θ).2.1 (Ë θ).2.2) λ _ _ _ ↦ æ λ _ _ ↦ ã (í _) (Á _)
    linarith
  have ε : (∑ n ∈ ŀ K R, (1 : ℝ) / (n.totient : ℝ) ^ 2) ^ (Fintype.card (Ψ r) * (Fintype.card (Ψ r) - 1)) - 1 ≤ 4 * (r : ℝ) ^ 2 / (c : ℝ) := by
    rw [Ç]
    have L : ((r * (r - 1) : ℕ) : ℝ) ≤ (r : ℝ) ^ 2 := by exact_mod_cast (by nlinarith [sub_le r 1] : r * (r - 1) ≤ r ^ 2)
    have P : (∑ n ∈ ŀ K R, (1 : ℝ) / (n.totient : ℝ) ^ 2) ^ (r * (r - 1)) ≤ exp (2 * (r : ℝ) ^ 2 / (c : ℝ)) :=
      (ê (å λ _ _ ↦ by positivity) (ŧ (by omega) b) _).trans
        ((exp_nat_mul _ _).symm.trans_le (ð ((Û L (by positivity)).trans_eq (by ring))))
    have W := Ņ (t := 2 * (r : ℝ) ^ 2 / (c : ℝ)) (by positivity) (by rw [ø τ]; nlinarith)
    linarith [show 2 * (2 * (r : ℝ) ^ 2 / (c : ℝ)) = 4 * (r : ℝ) ^ 2 / (c : ℝ) by ring]
  have ψ : |(∑ d ∈ D, ∑ e ∈ D, if (∀ i j : Ψ r, i ≠ j → Coprime (d i) (e j)) then lam d * lam e / ((∏ i, Nat.lcm (d i) (e i) : ℕ) : ℝ) else 0) - α| ≤
      (4 * (r : ℝ) ^ 2 / (c : ℝ)) * S2 ^ r := by
    rw [one_pow, ĝ] at β
    exact (by congr 2; exact á rfl λ _ _ ↦ á rfl λ _ _ ↦ by split_ifs <;> rfl : _ = _).trans_le
      (β.trans (é ε σ (å λ _ _ ↦ by positivity) (by positivity)))
  have χ : |α - S2 ^ r| ≤ (2 * (r : ℝ) ^ 2 / (c : ℝ) + 18 / √(r : ℝ)) * S2 ^ r :=
    abs_le.mpr ⟨by linarith, by linarith [show (0 : ℝ) ≤ (2 * (r : ℝ) ^ 2 / (c : ℝ) + 18 / √(r : ℝ)) * S2 ^ r by positivity]⟩
  have B := Ā ((∑ d ∈ D, ∑ e ∈ D, if (∀ i j : Ψ r, i ≠ j → Coprime (d i) (e j)) then lam d * lam e / ((∏ i, Nat.lcm (d i) (e i) : ℕ) : ℝ) else 0) - α) (α - S2 ^ r)
  rw [Ĵ] at B
  have Q := Û (add_le_add (Ý (by nlinarith : 6 * (r : ℝ) ^ 2 ≤ 20 * (r : ℝ) ^ 2) τ.le)
    (Ý (by norm_num : (18 : ℝ) ≤ 20) (sqrt_nonneg (r : ℝ)))) (î E.le r)
  linarith [show (4 * (r : ℝ) ^ 2 / (c : ℝ)) * S2 ^ r + (2 * (r : ℝ) ^ 2 / (c : ℝ) + 18 / √(r : ℝ)) * S2 ^ r = (6 * (r : ℝ) ^ 2 / (c : ℝ) + 18 / √(r : ℝ)) * S2 ^ r by ring]
lemma ů {r K b R : ℕ} (s : 16 ≤ r) (α : 6 ≤ b) (x : 4 * r ^ 2 ≤ b)
    (q : 1 ≤ R) (c : ∀ p : ℕ, p.Prime → p ≤ b → p ∣ K) (l : Ψ r) (y : (Ψ r → ℕ) → ℝ)
    (o : ∀ d ∈ Ŀ (Ψ r) K R, 0 ≤ y d)
    (m : ∀ u ∈ Ŀ (Ψ r) K R, ∀ w ∈ Ŀ (Ψ r) K R, (∀ i, u i ∣ w i) → y w ≤ y u) :
    let D := Ŀ (Ψ r) K R
    let lam : (Ψ r → ℕ) → ℝ := λ d ↦ (Θ (∏ i, d i) : ℝ) * ((∏ i, d i : ℕ) : ℝ) *
      ∑ w ∈ D.filter (λ w ↦ ∀ i, d i ∣ w i), y w / ((∏ i, w i).totient : ℝ)
    let Z : ({i : Ψ r // i ≠ l} → ℕ) → ℝ := λ v ↦
      ∑ w0 ∈ (Icc 1 R).filter (λ w0 ↦ Ļ l v w0 ∈ D), y (Ļ l v w0) / (w0.totient : ℝ)
    let S_Z2 := ∑ u ∈ Ŀ {i : Ψ r // i ≠ l} K R, (Z u) ^ 2 / ((∏ i, u i).totient : ℝ)
    |(∑ d ∈ D.filter (λ d ↦ d l = 1), ∑ e ∈ D.filter (λ e ↦ e l = 1),
        if (∀ i j : Ψ r, i ≠ j → Coprime (d i) (e j)) then lam d * lam e / ((∏ i, Nat.lcm (d i) (e i)).totient : ℝ) else 0) - S_Z2| ≤
      (108 * (r : ℝ) ^ 2 / (b : ℝ)) * S_Z2 := by
  intro D lam Z S_Z2
  let ξ := {i : Ψ r // i ≠ l}; set ψ := Ŀ ξ K R
  have hr : (16 : ℝ) ≤ r := by exact_mod_cast s
  have k0 : 4 * (r : ℝ) ^ 2 ≤ b := by exact_mod_cast x
  have γ : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have O : ∀ n : ℕ, n.Coprime K → ¬ 2 ∣ n := λ n J X ↦
    prime_two.not_dvd_one (J.gcd_eq_one ▸ ς X (c 2 prime_two (by omega)))
  let h5 : Ŏ K := {
    f := λ n ↦ (n.totient : ℝ), g := λ n ↦ (ľ n : ℝ), f1 := by simp, g1 := by simp [ľ]
    fpos := λ n ρ _ ↦ by exact_mod_cast ă (ϰ ρ.ne_zero)
    gpos := λ n ρ J ↦ by exact_mod_cast ἂ (O n J)
    fmul := λ _ _ ρ _ ↦ by rw [totient_mul (ϕ ρ).1, ė]
    gmul := λ _ _ ρ _ ↦ by rw [Ἄ (ϕ ρ).1, ė]
    fg := λ n ρ J ↦ by exact_mod_cast (ἆ ρ (O n J)).symm }
  have ω : (∑ d ∈ D.filter (λ d ↦ d l = 1), ∑ e ∈ D.filter (λ e ↦ e l = 1),
        if (∀ i j : Ψ r, i ≠ j → Coprime (d i) (e j)) then lam d * lam e / ((∏ i, Nat.lcm (d i) (e i)).totient : ℝ) else 0) =
      ∑ d ∈ ψ, ∑ e ∈ ψ, if (∀ i j : ξ, i ≠ j → Coprime (d i) (e j)) then
        lam (Ļ l d 1) * lam (Ļ l e 1) / ((∏ i, Nat.lcm (d i) (e i)).totient : ℝ) else 0 := by
    have N : ∀ (F : (Ψ r → ℕ) → ℝ), ∑ d ∈ D.filter (λ d ↦ d l = 1), F d = ∑ d ∈ ψ, F (Ļ l d 1) := λ F ↦ by
      symm; refine sum_nbij (λ d ↦ Ļ l d 1) ?_ (λ _ _ _ _ M ↦ funext λ i ↦ by simpa [Ļ, i.2] using congrFun M i.1) ?_ (λ _ _ ↦ rfl)
      · intro d hd; obtain ⟨G, E, χ, σ⟩ := ļ hd
        have φ : ∏ i, Ļ l d 1 i = ∏ i, d i := by rw [Ł, ĝ]
        simp only [D, Ŀ, đ, ě]
        refine ⟨⟨λ i ↦ ?_, φ.symm ▸ E, φ.symm ▸ χ, φ.symm ▸ σ⟩, by simp [Ļ]⟩
        dsimp only [Ļ]; split_ifs with h; exact Î ⟨le_rfl, q⟩
        exact Î ⟨G ⟨i, h⟩, (Â (prod_pos λ k _ ↦ G k) (à d (ß ⟨i, h⟩))).trans σ⟩
      · intro d hd; obtain ⟨h8, h1⟩ := Ë hd; obtain ⟨G, E, χ, σ⟩ := ļ h8
        let u : ξ → ℕ := λ i ↦ d i.1
        have M : Ļ l u 1 = d := funext λ i ↦ by dsimp only [Ļ, u]; split_ifs with h; rw [h, h1]; rfl
        have φ : ∏ i, u i = ∏ i, d i := by have := Ł l u 1; rw [ĝ, M] at this; exact this.symm
        exact ⟨u, mem_coe.mpr (by simp only [ψ, Ŀ, đ, ě]; exact ⟨λ i ↦ Î ⟨G i.1, (Â (prod_pos λ k _ ↦ G k) (à d (ß i.1))).trans σ⟩, φ.symm ▸ E, φ.symm ▸ χ, φ.symm ▸ σ⟩), M⟩
    rw [N]; refine á rfl λ d _ ↦ by
      rw [N]; refine á rfl λ e _ ↦ ?_
      have κ : (∀ i j : Ψ r, i ≠ j → Coprime (Ļ l d 1 i) (Ļ l e 1 j)) ↔ (∀ i j : ξ, i ≠ j → Coprime (d i) (e j)) :=
        ⟨λ h i j U ↦ by simpa [Ļ, i.2, j.2] using h i.1 j.1 λ eq ↦ U (Subtype.ext eq),
         λ h i j U ↦ by dsimp only [Ļ]; by_cases hi : i = l <;> by_cases hj : j = l <;> simp [hi, hj]; exact h ⟨i, hi⟩ ⟨j, hj⟩ λ eq ↦ U (Ć Subtype.val eq)⟩
      have C : (∏ i, Nat.lcm (Ļ l d 1 i) (Ļ l e 1 i)) = ∏ i, Nat.lcm (d i) (e i) := by
        rw [show (λ i ↦ Nat.lcm (Ļ l d 1 i) (Ļ l e 1 i)) = Ļ l (λ i ↦ Nat.lcm (d i) (e i)) 1 from funext λ i ↦ by dsimp only [Ļ]; split_ifs <;> simp, Ł, ĝ]
      rw [C]; by_cases J : ∀ i j : ξ, i ≠ j → Coprime (d i) (e j)
      · rw [if_pos (κ.mpr J), if_pos J]
      · rw [if_neg λ h ↦ J (κ.mp h), if_neg J]
  rw [ω]
  obtain ⟨η, τ⟩ := Ἑ l y o m
  set δ := 2 / (b : ℝ) + (exp (2 * ((r - 1 : ℕ) : ℝ) / (b : ℝ)) - 1)
  have k3 : ((r - 1 : ℕ) : ℝ) ≤ r := by exact_mod_cast sub_le r 1
  have Q : δ ≤ 6 * (r : ℝ) / (b : ℝ) := by
    have k2 := Ņ (t := 2 * ((r - 1 : ℕ) : ℝ) / (b : ℝ)) (by positivity) (by rw [ø γ]; nlinarith)
    have X : 2 / (b : ℝ) ≤ 2 * (r : ℝ) / (b : ℝ) := Ý (by linarith) γ.le
    have h3 : 4 * ((r - 1 : ℕ) : ℝ) / (b : ℝ) ≤ 4 * (r : ℝ) / (b : ℝ) := Ý (by linarith) γ.le
    dsimp only [δ]; linarith [show 2 * (2 * ((r - 1 : ℕ) : ℝ) / (b : ℝ)) = 4 * ((r - 1 : ℕ) : ℝ) / (b : ℝ) by ring, show 2 * (r : ℝ) / (b : ℝ) + 4 * (r : ℝ) / (b : ℝ) = 6 * (r : ℝ) / (b : ℝ) by ring]
  have P : 0 ≤ δ := by dsimp only [δ]; linarith [one_le_exp (by positivity : (0 : ℝ) ≤ 2 * ((r - 1 : ℕ) : ℝ) / b), show (0 : ℝ) ≤ 2 / b by positivity]
  have h6 : δ ≤ 1 := Q.trans (by rw [ø γ]; nlinarith)
  have υ := Ἂ (by omega) q c l y o m; dsimp only at υ
  set z : (ξ → ℕ) → ℝ := λ v ↦ (Θ (∏ i, v i) : ℝ) * (ľ (∏ i, v i) : ℝ) *
    ∑ d ∈ ψ.filter (λ d ↦ ∀ i, v i ∣ d i), lam (Ļ l d 1) / ((∏ i, d i).totient : ℝ)
  have A : ∀ v ∈ ψ, |z v| ≤ (1 + δ) * Z v := λ v hv ↦ by
    have X := abs_sub_abs_le_abs_sub (z v) (Z v); rw [ÿ (η v hv)] at X; linarith [υ v hv]
  have H := Š q h5 (λ d ↦ lam (Ļ l d 1)) Z (1 + δ) (by linarith) η τ A; dsimp only [h5] at H
  set ν := ∑ u ∈ ψ, (z u) ^ 2 / (ľ (∏ i, u i) : ℝ); set β := ∑ u ∈ ψ, (Z u) ^ 2 / (ľ (∏ i, u i) : ℝ)
  have ι : 0 ≤ S_Z2 := å λ _ _ ↦ by positivity
  have θ : 0 ≤ β := å λ _ _ ↦ ã (í _) (Á _)
  have ε := Ż α c l Z η τ; dsimp only at ε
  have L : exp (4 * ((r - 1 : ℕ) : ℝ) / (b : ℝ)) - 1 ≤ 8 * (r : ℝ) / (b : ℝ) := by
    have X := Ņ (t := 4 * ((r - 1 : ℕ) : ℝ) / (b : ℝ)) (by positivity) (by rw [ø γ]; nlinarith)
    have h3 : 8 * ((r - 1 : ℕ) : ℝ) / (b : ℝ) ≤ 8 * (r : ℝ) / (b : ℝ) := Ý (by linarith) γ.le
    linarith [show 2 * (4 * ((r - 1 : ℕ) : ℝ) / (b : ℝ)) = 8 * ((r - 1 : ℕ) : ℝ) / (b : ℝ) by ring]
  have ζ : β ≤ 2 * S_Z2 := ε.2.trans (Û (by linarith [show 8 * (r : ℝ) / (b : ℝ) ≤ 1 by rw [ø γ]; nlinarith]) ι)
  have k7 : |(∑ d ∈ ψ, ∑ e ∈ ψ, if (∀ i j : ξ, i ≠ j → Coprime (d i) (e j)) then lam (Ļ l d 1) * lam (Ļ l e 1) / ((∏ i, Nat.lcm (d i) (e i)).totient : ℝ) else 0) - ν| ≤
      (64 * (r : ℝ) ^ 2 / (b : ℝ)) * S_Z2 := by
    have V : ((Fintype.card ξ * (Fintype.card ξ - 1) : ℕ) : ℝ) ≤ (r : ℝ) ^ 2 := by
      rw [ŋ l]; exact_mod_cast (by nlinarith [sub_le r 1, sub_le (r - 1) 1] : (r - 1) * (r - 1 - 1) ≤ r ^ 2)
    have Y : (∑ n ∈ ŀ K R, (1 : ℝ) / (ľ n : ℝ) ^ 2) ^ (Fintype.card ξ * (Fintype.card ξ - 1)) - 1 ≤ 8 * (r : ℝ) ^ 2 / (b : ℝ) := by
      have k4 : (∑ n ∈ ŀ K R, (1 : ℝ) / (ľ n : ℝ) ^ 2) ^ (Fintype.card ξ * (Fintype.card ξ - 1)) ≤ exp (4 * (r : ℝ) ^ 2 / (b : ℝ)) :=
        (ê (å λ _ _ ↦ by positivity) (ş α c) _).trans
          ((exp_nat_mul _ _).symm.trans_le (ð ((Û V (by positivity)).trans_eq (by ring))))
      have X := Ņ (t := 4 * (r : ℝ) ^ 2 / (b : ℝ)) (by positivity) (by rw [ø γ]; linarith)
      linarith [show 2 * (4 * (r : ℝ) ^ 2 / (b : ℝ)) = 8 * (r : ℝ) ^ 2 / (b : ℝ) by ring]
    have B : 0 ≤ (∑ n ∈ ŀ K R, (1 : ℝ) / (ľ n : ℝ) ^ 2) ^ (Fintype.card ξ * (Fintype.card ξ - 1)) - 1 := by
      have W : 1 ∈ ŀ K R := Ì ⟨Î ⟨le_rfl, q⟩, squarefree_one, Nat.coprime_one_left _⟩
      have h0 : 1 ≤ ∑ n ∈ ŀ K R, (1 : ℝ) / (ľ n : ℝ) ^ 2 :=
        (by simp [ľ] : (1 : ℝ) = (1 : ℝ) / (ľ 1 : ℝ) ^ 2).trans_le (single_le_sum (f := λ n ↦ (1 : ℝ) / (ľ n : ℝ) ^ 2) (λ _ _ ↦ by positivity) W)
      linarith [one_le_pow₀ h0 (n := Fintype.card ξ * (Fintype.card ξ - 1))]
    exact H.trans ((é (é (by nlinarith : (1 + δ) ^ 2 ≤ 4) Y B (by norm_num)) ζ θ (by positivity)).trans_eq (by ring))
  have k6 : |ν - β| ≤ (36 * (r : ℝ) ^ 2 / (b : ℝ)) * S_Z2 := by
    rw [show ν - β = ∑ u ∈ ψ, ((z u) ^ 2 - (Z u) ^ 2) / (ľ (∏ i, u i) : ℝ) by rw [← sum_sub_distrib]; exact á rfl λ _ _ ↦ by ring]
    refine (ì _ _).trans ?_
    trans ∑ u ∈ ψ, (3 * δ) * ((Z u) ^ 2 / (ľ (∏ i, u i) : ℝ))
    · refine ç λ u hu ↦ ?_
      rw [ħ, abs_of_nonneg (a := (ľ (∏ i, u i) : ℝ)) (Á _), show (z u) ^ 2 - (Z u) ^ 2 = (z u - Z u) * (z u + Z u) by ring, Ħ, ← mul_div_assoc]
      have h4 : |z u + Z u| ≤ (2 + δ) * Z u := by have := Ā (z u) (Z u); rw [ÿ (η u hu)] at this; linarith [A u hu]
      exact Ý (((é (υ u hu) h4 (ï _) (ä P (η u hu))).trans_eq (by ring)).trans
        (Û (by nlinarith : δ * (2 + δ) ≤ 3 * δ) (í _))) (Á _)
    · rw [← Ē]
      refine (é (by linarith : 3 * δ ≤ 3 * (6 * (r : ℝ) / (b : ℝ))) ζ θ (by positivity)).trans ?_
      rw [show 3 * (6 * (r : ℝ) / (b : ℝ)) * (2 * S_Z2) = (36 * (r : ℝ) / (b : ℝ)) * S_Z2 by ring]
      exact Û (Ý (by nlinarith) γ.le) ι
  have k5 : |β - S_Z2| ≤ (8 * (r : ℝ) ^ 2 / (b : ℝ)) * S_Z2 := by
    rw [ÿ (by linarith [ε.1])]
    exact (by linarith [ε.2] : β - S_Z2 ≤ _).trans (Û (L.trans (Ý (by nlinarith) γ.le)) ι)
  have T := Ā ((∑ d ∈ ψ, ∑ e ∈ ψ, if (∀ i j : ξ, i ≠ j → Coprime (d i) (e j)) then lam (Ļ l d 1) * lam (Ļ l e 1) / ((∏ i, Nat.lcm (d i) (e i)).totient : ℝ) else 0) - ν) (ν - S_Z2)
  have S := Ā (ν - β) (β - S_Z2); rw [Ĵ] at T S
  linarith [show (64 * (r : ℝ) ^ 2 / (b : ℝ)) * S_Z2 + (36 * (r : ℝ) ^ 2 / (b : ℝ)) * S_Z2 + (8 * (r : ℝ) ^ 2 / (b : ℝ)) * S_Z2 = (108 * (r : ℝ) ^ 2 / (b : ℝ)) * S_Z2 by ring]
lemma Ž {r K q R : ℕ} (z : 16 ≤ r) (δ : 6 ≤ q)
    (m : ∀ p : ℕ, p.Prime → p ≤ q → p ∣ K)
    {c : ℝ} (γ : 0 < c) (β : R = ⌊exp ((r : ℝ) * c)⌋₊)
    {g : ℝ → ℝ} (j : ∀ u, 0 ≤ g u ∧ g u ≤ 1) (l : Ĉ g (Č 0))
    (α : ∀ u, u < 0 ∨ (r : ℝ) ^ (1 / 4 : ℝ) ≤ u → g u = 0) (o : Ψ r) :
    let U := ŀ K ⌊exp ((r : ℝ) ^ (1 / 4 : ℝ) * c)⌋₊
    let S2 := ∑ n ∈ U, (g (log (n : ℝ) / c)) ^ 2 / (n.totient : ℝ)
    let S1 := ∑ n ∈ U, g (log (n : ℝ) / c) / (n.totient : ℝ)
    let μ := (∑ n ∈ U, (log (n : ℝ) / c) * (g (log (n : ℝ) / c)) ^ 2 / (n.totient : ℝ)) / S2
    let σ2 := (∑ n ∈ U, (log (n : ℝ) / c) ^ 2 * (g (log (n : ℝ) / c)) ^ 2 / (n.totient : ℝ)) / S2
    0 < S2 → 0 < S1 → μ ≤ 1 / 3 → σ2 ≤ 2 * (r : ℝ) ^ (1 / 2 : ℝ) →
    let D := Ŀ (Ψ r) K R
    let y : (Ψ r → ℕ) → ℝ := λ d ↦ ∏ i : Ψ r, g (log (d i : ℝ) / c)
    let Z : ({i : Ψ r // i ≠ o} → ℕ) → ℝ := λ v ↦
      ∑ w0 ∈ (Icc 1 R).filter (λ w0 ↦ Ļ o v w0 ∈ D), y (Ļ o v w0) / (w0.totient : ℝ)
    let S_Z2 := ∑ u ∈ Ŀ {i : Ψ r // i ≠ o} K R, (Z u) ^ 2 / ((∏ i, u i).totient : ℝ)
    S_Z2 ≤ S2 ^ (r - 1) * S1 ^ 2 ∧ S2 ^ (r - 1) * S1 ^ 2 - S_Z2 ≤ (6 * (r : ℝ) ^ 2 / (q : ℝ) + 18 / √(r : ℝ)) * (S2 ^ (r - 1) * S1 ^ 2) := by
  intro U S2 S1 μ σ2 h8 c6 hμ a7 D y Z S_Z2
  let ζ := {i : Ψ r // i ≠ o}; set D0 := Ŀ ζ K R; set ν := Æ (λ _ : ζ ↦ U)
  set w : ℕ → ℝ := λ n ↦ (g (log (n : ℝ) / c)) ^ 2 / (n.totient : ℝ)
  set κ : ℕ → ℝ := λ n ↦ g (log (n : ℝ) / c) / (n.totient : ℝ)
  set M : ℝ := (r : ℝ) ^ (1 / 4 : ℝ)
  have hr : (16 : ℝ) ≤ r := by exact_mod_cast z
  have h9 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have b9 : M ≤ (r : ℝ) / 4 := ἇ z
  have ξ : ∑ v ∈ ν, ∏ i : ζ, w (v i) = S2 ^ (r - 1) := by
    dsimp only [ν]; rw [← prod_univ_sum (t := λ _ : ζ ↦ U) (f := λ _ n ↦ w n), ģ, Ě, ŋ o]
  have B : ∀ v, Z v = (∏ i : ζ, g (log (v i : ℝ) / c)) * ∑ w0 ∈ (Icc 1 R).filter (λ w0 ↦ Ļ o v w0 ∈ D), κ w0 := λ v ↦ by
    dsimp only [Z, κ]; rw [Ē]; refine á rfl λ w0 _ ↦ ?_
    have W : y (Ļ o v w0) = g (log (w0 : ℝ) / c) * ∏ i : ζ, g (log (v i : ℝ) / c) := by
      dsimp only [y]; rw [← mul_prod_erase univ _ (ß o)]; congr 1; · simp [Ļ]
      · exact prod_bij (λ i hi ↦ (⟨i, (Ñ hi).1⟩ : ζ)) (λ _ _ ↦ ß _) (λ _ _ _ _ h ↦ Ć Subtype.val h)
          (λ i _ ↦ ⟨i.1, Ò ⟨i.2, ß _⟩, rfl⟩) λ i hi ↦ by simp [Ļ, (Ñ hi).1]
    rw [W]; ring
  have A : ∀ n : ℕ, 1 ≤ n → Squarefree n → n.Coprime K → g (log (n : ℝ) / c) ≠ 0 → n ∈ U := λ n hn b2 hc P ↦ by
    have b4 : log (n : ℝ) / c < M := by by_contra h; exact P (α _ (Or.inr (not_lt.mp h)))
    refine Ì ⟨Î ⟨hn, le_floor ?_⟩, b2, hc⟩
    rw [← exp_log (show (0 : ℝ) < n by exact_mod_cast hn)]; exact (exp_lt_exp.mpr ((div_lt_iff₀ γ).mp b4)).le
  constructor
  · have h4 : ∀ v ∈ D0, (Z v) ^ 2 / ((∏ i, v i).totient : ℝ) ≤ if v ∈ ν then (∏ i : ζ, w (v i)) * S1 ^ 2 else 0 := λ v hv ↦ by
      rw [B v]
      have h7 : ∑ w0 ∈ (Icc 1 R).filter (λ w0 ↦ Ļ o v w0 ∈ D), κ w0 ≤ S1 := by
        rw [show ∑ w0 ∈ (Icc 1 R).filter (λ w0 ↦ Ļ o v w0 ∈ D), κ w0 =
            ∑ w0 ∈ ((Icc 1 R).filter (λ w0 ↦ Ļ o v w0 ∈ D)).filter (λ w0 ↦ w0 ∈ U), κ w0 by
          symm; rw [sum_filter]; refine á rfl λ w0 σ ↦ ?_
          by_cases hU : w0 ∈ U; · rw [if_pos hU]
          · rw [if_neg hU]; have k4 := ļ (Ë σ).2
            have ρ : w0 ∣ ∏ i, Ļ o v w0 i := by rw [Ł]; exact ą _ _
            have P : g (log (w0 : ℝ) / c) = 0 := by by_contra hne; exact hU (A w0 (Í (Ë σ).1).1 (k4.2.1.squarefree_of_dvd ρ) (k4.2.2.1.coprime_dvd_left ρ) hne)
            dsimp only [κ]; rw [P, zero_div]]
        exact Ú (λ _ h ↦ (Ë h).2) λ _ _ _ ↦ ã (j _).1 (Á _)
      by_cases hΩ : v ∈ ν
      · rw [if_pos hΩ, mul_pow, mul_div_right_comm, ἁ (ļ hv).2.1, Ė, ← ĭ, ← Ĭ]
        exact Ü (ê (å λ _ _ ↦ ã (j _).1 (Á _)) h7 2)
          (æ λ _ _ ↦ ã (í _) (Á _))
      · rw [if_neg hΩ]; simp only [ν, ě, not_forall] at hΩ; obtain ⟨i, hi⟩ := hΩ; obtain ⟨ι, ψ, h2, _⟩ := ļ hv
        have P : g (log (v i : ℝ) / c) = 0 := by by_contra hne; exact hi (A (v i) (ι i) (ψ.squarefree_of_dvd (à v (ß i))) (h2.coprime_dvd_left (à v (ß i))) hne)
        rw [prod_eq_zero (ß i) P]; simp
    trans ∑ v ∈ ν, (∏ i : ζ, w (v i)) * S1 ^ 2
    · refine (ç h4).trans ?_
      rw [← Ĕ]; exact Ú (λ _ h ↦ (Ë h).2) λ _ _ _ ↦ ä (æ λ _ _ ↦ ã (í _) (Á _)) (í _)
    · rw [← ē, ξ]
  · set ε := ν.filter (λ v ↦ Squarefree (∏ i, v i) ∧ ∑ i : ζ, log (v i : ℝ) / c ≤ (r : ℝ) - M)
    set η : (ζ → ℕ) → ℝ := λ v ↦ ∑ w0 ∈ U.filter (λ w0 ↦ ¬ Coprime w0 (∏ i, v i)), κ w0
    have φ : ε ⊆ D0 := λ u hu ↦ ż γ β (by linarith [rpow_nonneg (by linarith : (0 : ℝ) ≤ r) (1 / 4 : ℝ)]) (É (Ë hu).1) (Ë hu).2.1 (Ë hu).2.2
    have τ : ∑ v ∈ ν.filter (λ v ↦ ¬ (Squarefree (∏ i, v i) ∧ ∑ i : ζ, log (v i : ℝ) / c ≤ (r : ℝ) - M)), ∏ i : ζ, w (v i) ≤
        (2 * (r : ℝ) ^ 2 / (q : ℝ) + 18 / √(r : ℝ)) * S2 ^ (r - 1) := by
      let e : Ψ (r - 1) ≃ ζ := (Fintype.equivFinOfCardEq (ŋ o)).symm
      rw [show ∑ v ∈ ν.filter (λ v ↦ ¬ (Squarefree (∏ i, v i) ∧ ∑ i : ζ, log (v i : ℝ) / c ≤ (r : ℝ) - M)), ∏ i : ζ, w (v i) =
          ∑ u ∈ (Æ (λ _ : Ψ (r - 1) ↦ U)).filter (λ u ↦ ¬ (Squarefree (∏ i, u i) ∧ ∑ i, log (u i : ℝ) / c ≤ (r : ℝ) - M)), ∏ i : Ψ (r - 1), w (u i) by
        symm; refine sum_nbij (λ u i ↦ u (e.symm i)) ?_ (λ _ _ _ _ b7 ↦ funext λ k ↦ by simpa using congrFun b7 (e k)) ?_ λ u _ ↦ (e.symm.prod_comp (λ k ↦ w (u k))).symm
        · intro u hu; obtain ⟨b1, k7⟩ := Ë hu
          refine Ì ⟨Ê λ i ↦ É b1 _, ?_⟩
          rwa [e.symm.prod_comp u, e.symm.sum_comp (λ k ↦ log (u k : ℝ) / c)]
        · intro v hv; obtain ⟨C, k7⟩ := Ë hv
          refine ⟨λ k ↦ v (e k), mem_coe.mpr (Ì ⟨Ê λ k ↦ É C _, ?_⟩), funext λ i ↦ by simp⟩
          rwa [e.prod_comp v, e.sum_comp (λ i ↦ log (v i : ℝ) / c)]]
      have c3 : ((r - 1 : ℕ) : ℝ) ≤ r := by exact_mod_cast sub_le r 1
      have a8 : 0 ≤ μ := ã (å λ n hn ↦ ã (ä (ã (ò (by exact_mod_cast (Í (Ë hn).1).1)) γ.le) (í _)) (Á _)) h8.le
      exact Ũ z (sub_le r 1) (by omega) m γ j l ((r : ℝ) - M) h8 (by nlinarith) a7
    have h0 : ∀ v ∈ ε, (∏ i : ζ, w (v i)) * (S1 ^ 2 - 2 * S1 * η v) ≤ (Z v) ^ 2 / ((∏ i, v i).totient : ℝ) := λ v hv ↦ by
      obtain ⟨C, ψ, k8⟩ := Ë hv; have k5 := É C
      have L : U.filter (λ w0 ↦ Coprime w0 (∏ i, v i)) ⊆ (Icc 1 R).filter (λ w0 ↦ Ļ o v w0 ∈ D) := λ w0 σ ↦ by
        obtain ⟨G, a1⟩ := Ë σ; obtain ⟨k3, k2, a9⟩ := Ë G
        have ι : ∀ i, 1 ≤ v i := λ i ↦ (Í (Ë (k5 i)).1).1; have H : 1 ≤ w0 := (Í k3).1
        have ω : w0 * ∏ i, v i ≤ R := by
          rw [β]; refine le_floor ?_
          have b5 : log (w0 : ℝ) ≤ M * c := (ñ (by exact_mod_cast H) ((Nat.le_floor_iff (ā _).le).mp (Í k3).2)).trans_eq (log_exp _)
          have b6 : log ((∏ i, v i : ℕ) : ℝ) ≤ ((r : ℝ) - M) * c := by
            rw [Ė, log_prod λ i _ ↦ by exact_mod_cast (ϰ (by have := ι i; omega)).ne']
            have := Û k8 γ.le; rwa [ē, á rfl λ i _ ↦ div_mul_cancel₀ _ γ.ne'] at this
          rw [← exp_log (show (0 : ℝ) < (w0 * ∏ i, v i : ℕ) by exact_mod_cast Nat.mul_pos H (prod_pos λ i _ ↦ ι i)),
            ė, log_mul (by exact_mod_cast (by omega : w0 ≠ 0)) (by exact_mod_cast (prod_pos λ i _ ↦ ι i).ne')]
          exact ð (by linarith)
        have O : ∏ i, Ļ o v w0 i = w0 * ∏ i, v i := Ł o v w0
        refine Ì ⟨Î ⟨H, (Nat.le_mul_of_pos_right w0 (prod_pos λ i _ ↦ ι i)).trans ω⟩, ?_⟩
        simp only [D, Ŀ, đ, ě]
        refine ⟨λ i ↦ ?_, O.symm ▸ Nat.squarefree_mul_iff.mpr ⟨a1, k2, ψ⟩,
          O.symm ▸ a9.mul_left (û λ k _ ↦ (Ë (k5 k)).2.2), O.symm ▸ ω⟩
        dsimp only [Ļ]; split_ifs with h
        · exact Î ⟨H, (Nat.le_mul_of_pos_right w0 (prod_pos λ k _ ↦ ι k)).trans ω⟩
        · exact Î ⟨ι ⟨i, h⟩, ((Â (prod_pos λ k _ ↦ ι k) (à v (ß ⟨i, h⟩))).trans (Nat.le_mul_of_pos_left _ H)).trans ω⟩
      have c2 := ý U (λ w0 ↦ Coprime w0 (∏ i, v i)) κ
      have J : S1 - η v ≤ ∑ w0 ∈ (Icc 1 R).filter (λ w0 ↦ Ļ o v w0 ∈ D), κ w0 := by
        linarith [Ú L (f := κ) λ _ _ _ ↦ ã (j _).1 (Á _)]
      have T : 0 ≤ S1 - η v := by linarith [sum_nonneg (s := U.filter (λ w0 ↦ Coprime w0 (∏ i, v i))) (f := κ) λ _ _ ↦ ã (j _).1 (Á _)]
      rw [B v, mul_pow, mul_div_right_comm, ἁ ψ, Ė, ← ĭ, ← Ĭ]
      exact Ü (by nlinarith [ê T J 2, í (η v)]) (æ λ _ _ ↦ ã (í _) (Á _))
    have E : ∑ v ∈ ν, (∏ i : ζ, w (v i)) * η v ≤ (2 * (r : ℝ) / (q : ℝ)) * S2 ^ (r - 1) * S1 := by
      have Q : ∀ v : ζ → ℕ, η v ≤ ∑ i : ζ, ∑ w0 ∈ U.filter (λ w0 ↦ ¬ Coprime w0 (v i)), κ w0 := λ v ↦
        (Ú (λ w0 σ ↦ by
          obtain ⟨G, υ⟩ := Ë σ; rw [coprime_prod_right_iff] at υ; push Not at υ; obtain ⟨i, _, hi⟩ := υ
          exact mem_biUnion.mpr ⟨i, ß _, Ì ⟨G, hi⟩⟩) λ _ _ _ ↦ ã (j _).1 (Á _)).trans
        (Ň univ _ κ λ _ ↦ ã (j _).1 (Á _))
      have h1 : ∑ v ∈ ν, (∏ i : ζ, w (v i)) * η v ≤ ∑ i : ζ, ∑ v ∈ ν, (∏ k : ζ, w (v k)) * ∑ w0 ∈ U.filter (λ w0 ↦ ¬ Coprime w0 (v i)), κ w0 := by
        refine (ç λ v _ ↦ Ü (Q v) (æ λ _ _ ↦ ã (í _) (Á _))).trans_eq ?_
        simp_rw [Ē]; exact sum_comm
      have X : ∀ i : ζ, ∑ v ∈ ν, (∏ k : ζ, w (v k)) * ∑ w0 ∈ U.filter (λ w0 ↦ ¬ Coprime w0 (v i)), κ w0 ≤ (2 / (q : ℝ)) * S2 ^ (r - 1) * S1 := λ i ↦ by
        let V := {k : ζ // k ≠ i}; let Ω' := Æ (λ _ : V ↦ U)
        have Y : Fintype.card V = r - 2 := by
          have : Fintype.card V = Fintype.card ζ - 1 := by simp [V, Fintype.card_subtype_compl]
          rw [this, ŋ o]; omega
        have k9 : ∑ v ∈ ν, (∏ k : ζ, w (v k)) * ∑ w0 ∈ U.filter (λ w0 ↦ ¬ Coprime w0 (v i)), κ w0 =
            (∑ ab ∈ (U ×ˢ U).filter (λ ab ↦ ¬ Coprime ab.1 ab.2), w ab.1 * κ ab.2) * ∑ u ∈ Ω', ∏ k : V, w (u k) := by
          rw [ē]; simp_rw [Ē]
          trans ∑ F ∈ ν.sigma (λ v ↦ U.filter (λ w0 ↦ ¬ Coprime w0 (v i))), (∏ k : ζ, w (F.1 k)) * κ F.2
          · rw [sum_sigma]
          · simp_rw [← sum_product']
            refine sum_nbij' (λ F ↦ ((F.1 i, F.2), λ k : V ↦ F.1 k.1)) (λ x ↦ ⟨λ k ↦ if h : k = i then x.1.1 else x.2 ⟨k, h⟩, x.1.2⟩) ?_ ?_ ?_ ?_ ?_
            · intro F b0; obtain ⟨C, σ⟩ := mem_sigma.mp b0; obtain ⟨G, υ⟩ := Ë σ
              exact Ð ⟨Ì ⟨Ð ⟨É C _, G⟩, λ hc ↦ υ hc.symm⟩, Ê λ k ↦ É C k.1⟩
            · intro x hx; obtain ⟨S, hu⟩ := Ï hx; obtain ⟨O, υ⟩ := Ë S; obtain ⟨ha, hb⟩ := Ï O
              refine mem_sigma.mpr ⟨Ê λ k ↦ ?_, Ì ⟨hb, by simp [Nat.coprime_comm, υ]⟩⟩
              dsimp only; split_ifs <;> [exact ha; exact É hu _]
            · intro F _; exact Sigma.ext (funext λ k ↦ by dsimp only; split_ifs with h; rw [h]; rfl) (heq_of_eq rfl)
            · intro x _; exact Prod.ext (Prod.ext (by simp) rfl) (funext λ k ↦ by dsimp only; simp [k.2])
            · intro F _; rw [← mul_prod_erase univ (λ k ↦ w (F.1 k)) (ß i),
                show ∏ k ∈ univ.erase i, w (F.1 k) = ∏ k : V, w (F.1 k.1) from prod_bij (λ k hk ↦ (⟨k, (Ñ hk).1⟩ : V)) (λ _ _ ↦ ß _)
                  (λ _ _ _ _ h ↦ Ć Subtype.val h) (λ k _ ↦ ⟨k.1, Ò ⟨k.2, ß _⟩, rfl⟩) (λ _ _ ↦ rfl)]; ring
        rw [k9, show ∑ u ∈ Ω', ∏ k : V, w (u k) = S2 ^ (r - 2) by dsimp only [Ω']; rw [← prod_univ_sum (t := λ _ : V ↦ U) (f := λ _ n ↦ w n), ģ, Ě, Y]]
        have b3 := ř (N := ⌊exp (M * c)⌋₊) (by omega) m (λ n ↦ (g (log (n : ℝ) / c)) ^ 2) (λ n ↦ g (log (n : ℝ) / c))
          (λ _ ↦ í _) (λ _ ↦ (j _).1) (λ a b ha S ↦ ê (j _).1 (Ś γ l ha S) 2) (λ _ _ ha S ↦ Ś γ l ha S)
        refine (Û b3 (î h8.le _)).trans_eq ?_
        rw [show (2 / (q : ℝ)) * S2 * S1 * S2 ^ (r - 2) = (2 / (q : ℝ)) * (S2 * S2 ^ (r - 2)) * S1 by ring, ← pow_succ', show r - 2 + 1 = r - 1 by omega]
      exact ((h1.trans (ç λ i _ ↦ X i)).trans_eq (by rw [ĥ, Ě, ŋ o, Ĝ])).trans
        ((Û (show ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) by exact_mod_cast sub_le r 1) (by positivity)).trans_eq (by ring))
    have a3 : ∑ v ∈ ε, (∏ i : ζ, w (v i)) * (S1 ^ 2 - 2 * S1 * η v) ≤ S_Z2 :=
      (ç h0).trans (Ú φ λ _ _ _ ↦ by positivity)
    have a0 : ∑ v ∈ ε, (∏ i : ζ, w (v i)) * (S1 ^ 2 - 2 * S1 * η v) =
        (∑ v ∈ ε, ∏ i : ζ, w (v i)) * S1 ^ 2 - 2 * S1 * ∑ v ∈ ε, (∏ i : ζ, w (v i)) * η v := by
      simp_rw [mul_sub]; rw [ĕ, ← ē, mul_sum (s := ε)]; congr 1; exact á rfl λ _ _ ↦ by ring
    have χ : ∑ v ∈ ε, (∏ i : ζ, w (v i)) * η v ≤ (2 * (r : ℝ) / (q : ℝ)) * S2 ^ (r - 1) * S1 :=
      (Ú (filter_subset _ _) λ _ _ _ ↦ ä (æ λ _ _ ↦ ã (í _) (Á _))
        (å λ _ _ ↦ ã (j _).1 (Á _))).trans E
    have θ := ý ν (λ v ↦ Squarefree (∏ i, v i) ∧ ∑ i : ζ, log (v i : ℝ) / c ≤ (r : ℝ) - M) (λ v ↦ ∏ i : ζ, w (v i))
    rw [ξ] at θ
    have k1 : 2 * S1 * ∑ v ∈ ε, (∏ i : ζ, w (v i)) * η v ≤ (4 * (r : ℝ) ^ 2 / (q : ℝ)) * (S2 ^ (r - 1) * S1 ^ 2) :=
      ((Ü χ (by linarith)).trans_eq (by ring : 2 * S1 * ((2 * (r : ℝ) / (q : ℝ)) * S2 ^ (r - 1) * S1) = (4 * (r : ℝ) / (q : ℝ)) * (S2 ^ (r - 1) * S1 ^ 2))).trans
        (Û (Ý (by nlinarith) h9.le) (by positivity))
    have h5 := Û τ (í S1)
    have k6 : (∑ v ∈ ε, ∏ i : ζ, w (v i)) * S1 ^ 2 +
        (∑ v ∈ ν.filter (λ v ↦ ¬ (Squarefree (∏ i, v i) ∧ ∑ i : ζ, log (v i : ℝ) / c ≤ (r : ℝ) - M)), ∏ i : ζ, w (v i)) * S1 ^ 2 = S2 ^ (r - 1) * S1 ^ 2 := by rw [← add_mul, θ]
    linarith [show (4 * (r : ℝ) ^ 2 / (q : ℝ)) * (S2 ^ (r - 1) * S1 ^ 2) + (2 * (r : ℝ) ^ 2 / (q : ℝ) + 18 / √(r : ℝ)) * S2 ^ (r - 1) * S1 ^ 2 =
      (6 * (r : ℝ) ^ 2 / (q : ℝ) + 18 / √(r : ℝ)) * (S2 ^ (r - 1) * S1 ^ 2) by ring]
lemma ἄ {r K h R : ℕ} (l : 16 ≤ r) (t : 6 ≤ h) (q : 4 * r ^ 2 ≤ h)
    (o : 1 ≤ R) (a : ∀ p : ℕ, p.Prime → p ≤ h → p ∣ K)
    {c : ℝ} (s : 0 < c) (m : R = ⌊exp ((r : ℝ) * c)⌋₊)
    {g : ℝ → ℝ} (k : ∀ u, 0 ≤ g u ∧ g u ≤ 1) (b : Ĉ g (Č 0))
    (f : ∀ u, u < 0 ∨ (r : ℝ) ^ (1 / 4 : ℝ) ≤ u → g u = 0) :
    let M : ℝ := (r : ℝ) ^ (1 / 4 : ℝ)
    let U := (Icc 1 ⌊exp (M * c)⌋₊).filter (λ n ↦ Squarefree n ∧ n.Coprime K)
    let S2 := ∑ n ∈ U, (g (log (n : ℝ) / c)) ^ 2 / (n.totient : ℝ)
    let S1 := ∑ n ∈ U, g (log (n : ℝ) / c) / (n.totient : ℝ)
    let μ := (∑ n ∈ U, (log (n : ℝ) / c) * (g (log (n : ℝ) / c)) ^ 2 / (n.totient : ℝ)) / S2
    let σ2 := (∑ n ∈ U, (log (n : ℝ) / c) ^ 2 * (g (log (n : ℝ) / c)) ^ 2 / (n.totient : ℝ)) / S2
    0 < S2 → 0 < S1 → μ ≤ 1 / 3 → σ2 ≤ 2 * (r : ℝ) ^ (1 / 2 : ℝ) →
    let D := Ŀ (Ψ r) K R
    let y : (Ψ r → ℕ) → ℝ := λ d ↦ ∏ i : Ψ r, g (log (d i : ℝ) / c)
    let lam : (Ψ r → ℕ) → ℝ := λ d ↦ (Θ (∏ i, d i) : ℝ) * ((∏ i, d i : ℕ) : ℝ) *
      ∑ w ∈ D.filter (λ w ↦ ∀ i, d i ∣ w i), y w / ((∏ i, w i).totient : ℝ)
    |(∑ d ∈ D, ∑ e ∈ D, if (∀ i j : Ψ r, i ≠ j → Coprime (d i) (e j)) then lam d * lam e / ((∏ i, Nat.lcm (d i) (e i) : ℕ) : ℝ) else 0) - S2 ^ r| ≤
      (20 * (r : ℝ) ^ 2 / (h : ℝ) + 20 / √(r : ℝ)) * S2 ^ r ∧
    ∀ i₀ : Ψ r,
      |(∑ d ∈ D.filter (λ d ↦ d i₀ = 1), ∑ e ∈ D.filter (λ e ↦ e i₀ = 1),
          if (∀ i j : Ψ r, i ≠ j → Coprime (d i) (e j)) then lam d * lam e / ((∏ i, Nat.lcm (d i) (e i)).totient : ℝ) else 0) - S2 ^ (r - 1) * S1 ^ 2| ≤
        (200 * (r : ℝ) ^ 2 / (h : ℝ) + 20 / √(r : ℝ)) * (S2 ^ (r - 1) * S1 ^ 2) := by
  intro M U S2 S1 μ σ2 ε ι ξ γ D y lam
  refine ⟨Ἇ l t q o a s m k b f ε ξ γ, λ i₀ ↦ ?_⟩
  have α : ∀ d ∈ D, 0 ≤ y d := λ _ _ ↦ æ λ _ _ ↦ (k _).1
  have z : ∀ u ∈ D, ∀ w ∈ D, (∀ i, u i ∣ w i) → y w ≤ y u := λ u υ w τ θ ↦
    è (λ _ _ ↦ (k _).1) λ i _ ↦ Ś s b ((ļ υ).1 i) (Â ((ļ τ).1 i) (θ i))
  have σ := ů l t q o a i₀ y α z
  have η := Ž l t a s m k b f i₀ ε ι ξ γ
  dsimp only at σ η
  set Z : ({i : Ψ r // i ≠ i₀} → ℕ) → ℝ := λ v ↦ ∑ ζ ∈ (Icc 1 R).filter (λ ζ ↦ Ļ i₀ v ζ ∈ D), y (Ļ i₀ v ζ) / (ζ.totient : ℝ)
  set x := ∑ u ∈ Ŀ {i : Ψ r // i ≠ i₀} K R, (Z u) ^ 2 / ((∏ i, u i).totient : ℝ)
  have β : (0 : ℝ) < h := by exact_mod_cast (by omega : 0 < h)
  have ν : |(∑ d ∈ D.filter (λ d ↦ d i₀ = 1), ∑ e ∈ D.filter (λ e ↦ e i₀ = 1),
        if (∀ i j : Ψ r, i ≠ j → Coprime (d i) (e j)) then lam d * lam e / ((∏ i, Nat.lcm (d i) (e i)).totient : ℝ) else 0) - x| ≤
      (108 * (r : ℝ) ^ 2 / (h : ℝ)) * (S2 ^ (r - 1) * S1 ^ 2) := σ.trans (Ü η.1 (by positivity))
  have κ : |x - S2 ^ (r - 1) * S1 ^ 2| ≤ (6 * (r : ℝ) ^ 2 / (h : ℝ) + 18 / √(r : ℝ)) * (S2 ^ (r - 1) * S1 ^ 2) :=
    abs_le.mpr ⟨by linarith [η.2], by linarith [η.1, show (0 : ℝ) ≤ (6 * (r : ℝ) ^ 2 / (h : ℝ) + 18 / √(r : ℝ)) * (S2 ^ (r - 1) * S1 ^ 2) by positivity]⟩
  have δ := Ā ((∑ d ∈ D.filter (λ d ↦ d i₀ = 1), ∑ e ∈ D.filter (λ e ↦ e i₀ = 1),
      if (∀ i j : Ψ r, i ≠ j → Coprime (d i) (e j)) then lam d * lam e / ((∏ i, Nat.lcm (d i) (e i)).totient : ℝ) else 0) - x) (x - S2 ^ (r - 1) * S1 ^ 2)
  rw [Ĵ] at δ
  have ρ : (114 * (r : ℝ) ^ 2 / (h : ℝ) + 18 / √(r : ℝ)) * (S2 ^ (r - 1) * S1 ^ 2) ≤ (200 * (r : ℝ) ^ 2 / (h : ℝ) + 20 / √(r : ℝ)) * (S2 ^ (r - 1) * S1 ^ 2) :=
    Û (add_le_add (Ý (by nlinarith) β.le)
      (Ý (by norm_num) (sqrt_nonneg _))) (by positivity)
  linarith [show (108 * (r : ℝ) ^ 2 / (h : ℝ)) * (S2 ^ (r - 1) * S1 ^ 2) + (6 * (r : ℝ) ^ 2 / (h : ℝ) + 18 / √(r : ℝ)) * (S2 ^ (r - 1) * S1 ^ 2) =
    (114 * (r : ℝ) ^ 2 / (h : ℝ) + 18 / √(r : ℝ)) * (S2 ^ (r - 1) * S1 ^ 2) by ring]
lemma ũ {a b : ℤ} (d : a ≤ b) {m : ℕ} (e : 1 ≤ m) (c : Φ m) :
    |(((Icc a b).filter (λ n : ℤ ↦ (n : Φ m) = c)).card : ℝ) - ((b - a + 1 : ℤ) : ℝ) / m| ≤ 1 := by
  have : NeZero m := ⟨by omega⟩
  have s : 0 < m := by omega
  let h := (c - (a : Φ m)).val
  have w : h < m := ZMod.val_lt _
  let L := (b - a + 1).toNat
  have ε : (L : ℤ) = b - a + 1 := Int.toNat_of_nonneg (by omega)
  let q := L / m; let f := L % m
  have u : L = q * m + f := by rw [ĩ]; exact (Nat.div_add_mod L m).symm
  have o : f < m := mod_lt L s
  let K := if h < f then q + 1 else q
  have j : ((Icc a b).filter (λ n : ℤ ↦ (n : Φ m) = c)).card = K := by
    rw [← card_range K]; symm
    refine card_bij (λ k _ ↦ a + ((k * m + h : ℕ) : ℤ)) (λ k v ↦ ?_)
      (λ θ _ η _ δ ↦ Nat.eq_of_mul_eq_mul_right s (by omega)) (λ n y ↦ ?_)
    · rw [mem_range] at v
      have γ : k * m + h < L := by
        dsimp only [K] at v; split_ifs at v
        · rcases eq_or_lt_of_le (by omega : k ≤ q) with rfl | hlt
          · omega
          · have := Nat.mul_le_mul_right m hlt; nlinarith
        · have := Nat.mul_le_mul_right m v; nlinarith
      refine Ì ⟨Î ⟨by omega, by omega⟩, ?_⟩
      push_cast; rw [ZMod.natCast_self, ğ, Ġ, ZMod.natCast_zmod_val, add_sub_cancel]
    · rw [đ, ġ] at y
      let t := (n - a).toNat
      have z : (t : ℤ) = n - a := Int.toNat_of_nonneg (by omega)
      have g : (t : Φ m) = (h : Φ m) := by
        have ζ : ((t : ℤ) : Φ m) = (n : Φ m) - (a : Φ m) := by rw [z]; push_cast; rfl
        rw [ZMod.natCast_zmod_val, ← y.2]; simpa using ζ
      have p : t % m = h := by
        have := Ć ZMod.val g
        rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt w] at this
      have l : (t / m) * m + h = t := by rw [ĩ, ← p]; exact Nat.div_add_mod t m
      refine ⟨t / m, mem_range.mpr ?_, by omega⟩
      have β : t / m ≤ q := Nat.div_le_div_right (by omega)
      dsimp only [K]; split_ifs with hlt
      · omega
      · by_contra hge; rw [show t / m = q by omega] at l; omega
  rw [j, ← ε]
  have r : (0 : ℝ) < m := by positivity
  have x : ((L : ℤ) : ℝ) / m = (q : ℝ) + (f : ℝ) / m := by
    have : ((L : ℤ) : ℝ) = (q : ℝ) * m + f := by exact_mod_cast u
    rw [this, add_div, mul_div_cancel_right₀ _ r.ne']
  have α : (f : ℝ) / m ≤ 1 := (ø r).mpr (by exact_mod_cast o.le)
  rw [x]; dsimp only [K]; split_ifs <;> (push_cast; rw [abs_le]; constructor <;> linarith [show (0 : ℝ) ≤ (f : ℝ) / m by positivity])
lemma ŗ {ι : Type*} [ć ι] (s : Ξ ι) (m : ι → ℕ)
    (c : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Coprime (m i) (m j)) :
    Nonempty (Φ (∏ i ∈ s, m i) ≃+* (∀ i : s, Φ (m i.1))) := by
  induction s using È with
  | empty =>
    rw [prod_empty]
    exact ⟨RingEquiv.ofBijective (RingHom.pi λ i ↦ (Finset.notMem_empty i.1 i.2).elim)
      ⟨λ a b _ ↦ Subsingleton.elim a b, λ _ ↦ ⟨0, funext λ i ↦ (Finset.notMem_empty i.1 i.2).elim⟩⟩⟩
  | @insert i s hi ih =>
    obtain ⟨es⟩ := ih λ j d k n g ↦ c j (Ø d) k (Ø n) g
    have l : Coprime (m i) (∏ j ∈ s, m j) := ü λ j d ↦
      c i (Ù _ _) j (Ø d) (λ e ↦ hi (e ▸ d))
    let o : Φ (m i) × (∀ j : ↥s, Φ (m j.1)) ≃+* (∀ j : ↥(insert i s), Φ (m j.1)) :=
      { toFun := λ x j ↦ if h : j.1 = i then cast (Ć (λ k ↦ Φ (m k)) h.symm) x.1 else x.2 ⟨j.1, (mem_insert.mp j.2).resolve_left h⟩
        invFun := λ f ↦ (f ⟨i, Ù _ _⟩, λ j ↦ f ⟨j.1, Ø j.2⟩)
        left_inv := λ ⟨a, b⟩ ↦ Prod.ext (by simp) (funext λ j ↦ by dsimp only; rw [dif_neg (show j.1 ≠ i from λ h ↦ hi (h ▸ j.2))])
        right_inv := λ f ↦ funext λ ⟨j, d⟩ ↦ by dsimp only; split_ifs with h; subst h; rfl; rfl
        map_mul' := λ x y ↦ funext λ ⟨j, d⟩ ↦ by dsimp only; split_ifs with h; subst h; simp; simp [h]
        map_add' := λ x y ↦ funext λ ⟨j, d⟩ ↦ by dsimp only; split_ifs with h; subst h; simp; simp [h] }
    exact ⟨((ZMod.ringEquivCongr (prod_insert hi)).trans (ZMod.chineseRemainder l)).trans
      ((RingEquiv.prodCongr (RingEquiv.refl _) es).trans o)⟩
lemma ἤ {W : ℕ} (a : Squarefree W) :
    Nonempty (Φ W ≃+* (∀ s : W.primeFactors, Φ s.1)) := by
  obtain ⟨e⟩ := ŗ W.primeFactors id λ s d t c b ↦
    (coprime_primes (ϱ d) (ϱ c)).mpr b
  exact ⟨(ZMod.ringEquivCongr (ϵ a).symm).trans e⟩
lemma ἕ {ι : Type*} [ć ι] (s : Ξ ι) (m : ι → ℕ)
    (b : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Coprime (m i) (m j)) (a : ι → ℤ) :
    ∃ c : Φ (∏ i ∈ s, m i), ∀ n : ℤ,
      (n : Φ (∏ i ∈ s, m i)) = c ↔ ∀ i ∈ s, (m i : ℤ) ∣ n - a i := by
  obtain ⟨e⟩ := ŗ s m b
  refine ⟨e.symm (λ i ↦ (a i.1 : Φ (m i.1))), λ n ↦ ?_⟩
  rw [← e.injective.eq_iff, e.apply_symm_apply, funext_iff]
  simp only [map_intCast, Pi.intCast_apply, Subtype.forall]
  exact forall₂_congr λ i _ ↦ by rw [eq_comm, ZMod.intCast_eq_intCast_iff_dvd_sub]
lemma ž {ι : Type*} [ć ι] (s : Ξ ι) (m : ι → ℕ)
    (a : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Coprime (m i) (m j)) (u : ∀ i, (Φ (m i))ˣ) :
    ∃ U : (Φ (∏ i ∈ s, m i))ˣ, ∀ p : ℕ,
      (p : Φ (∏ i ∈ s, m i)) = (U : Φ (∏ i ∈ s, m i)) ↔
        ∀ i ∈ s, (p : Φ (m i)) = (u i : Φ (m i)) := by
  obtain ⟨e⟩ := ŗ s m a
  let U := Units.map e.symm.toRingHom.toMonoidHom
    ⟨λ i : s ↦ (u i.1 : Φ (m i.1)), λ i ↦ (↑(u i.1)⁻¹ : Φ (m i.1)),
      funext λ i ↦ Units.mul_inv _, funext λ i ↦ Units.inv_mul _⟩
  refine ⟨U, λ p ↦ ?_⟩
  have b : e (U : Φ (∏ i ∈ s, m i)) = λ i : ↥s ↦ (u i.1 : Φ (m i.1)) := e.apply_symm_apply _
  rw [← e.injective.eq_iff, b, funext_iff]; simp only [map_natCast, Pi.natCast_apply, Subtype.forall]
lemma ἠ {r W p : ℕ} [NeZero W] (d : Squarefree W)
    (c : ∀ s ∈ W.primeFactors, ¬ s ∣ p) (h : Ψ r → ℕ) :
    ((univ : Ξ (Φ W)).filter (λ a ↦ ∀ i : Ψ r, IsUnit (a + (h i : Φ W) * p))).card =
      ∏ s ∈ W.primeFactors, (s - (univ.image (λ i : Ψ r ↦ (h i : Φ s))).card) := by
  have : ∀ s : W.primeFactors, NeZero s.1 := λ s ↦ ⟨(ϱ s.2).ne_zero⟩
  obtain ⟨e⟩ := ἤ d
  let j : ∀ s : W.primeFactors, Ξ (Φ s.1) :=
    λ s ↦ univ.filter (λ a ↦ ∀ i : Ψ r, IsUnit (a + (h i : Φ s.1) * p))
  have f : ∀ a : Φ W, (∀ i, IsUnit (a + (h i : Φ W) * p)) ↔ e a ∈ Æ j := λ a ↦ by
    simp only [ě, j, đ, ß, ĵ]
    exact ⟨λ g s i ↦ by simpa using (g i).map (RingHom.comp (Pi.evalRingHom _ s) e.toRingHom),
      λ g i ↦ by simpa using (Pi.isUnit_iff.mpr λ s ↦ by simpa using g s i : IsUnit (e (a + (h i : Φ W) * p))).map e.symm.toRingHom⟩
  rw [card_bij (λ a _ ↦ e a) (λ a g ↦ (f a).mp (Ë g).2) (λ _ _ _ _ h ↦ e.injective h)
      (λ b q ↦ ⟨e.symm b, Ì ⟨ß _, (f _).mpr (by simpa using q)⟩, e.apply_symm_apply b⟩),
    Fintype.card_piFinset, univ_eq_attach, ← prod_attach W.primeFactors]
  refine â rfl λ s _ ↦ ?_
  have : Fact s.1.Prime := ⟨ϱ s.2⟩
  have m : (p : Φ s.1) ≠ 0 := λ o ↦ c s.1 s.2 ((ZMod.natCast_eq_zero_iff p s.1).mp o)
  let k := (univ.image (λ i : Ψ r ↦ (h i : Φ s.1))).image (λ x ↦ -(x * (p : Φ s.1)))
  have l : j s = univ \ k := by
    ext a; simp only [j, k, đ, ß, ĵ, mem_sdiff, mem_image, isUnit_iff_ne_zero, not_exists, not_and]
    exact ⟨λ g x ⟨i, hxi⟩ hax ↦ g i (by rw [← hax, ← hxi, neg_add_cancel]),
      λ g i o ↦ g (h i) ⟨i, rfl⟩ (eq_neg_of_add_eq_zero_left o).symm⟩
  rw [l, card_sdiff_of_subset (subset_univ _), Ě, ZMod.card,
    card_image_of_injective _ λ _ _ n ↦ mul_right_cancel₀ m (neg_inj.mp n)]
lemma ἡ {r W q : ℕ} [NeZero W] (d : Squarefree W)
    (c : ∀ s ∈ W.primeFactors, ¬ s ∣ q) (h : Ψ r → ℕ) (a : Ψ r) :
    ((univ : Ξ ((Φ W)ˣ)).filter (λ u : (Φ W)ˣ ↦ ∀ i : Ψ r, IsUnit ((q : Φ W) + ((h i : Φ W) - h a) * (u : Φ W)))).card =
      ∏ s ∈ W.primeFactors, (s - (univ.image (λ i : Ψ r ↦ (h i : Φ s))).card) := by
  have : ∀ s : W.primeFactors, NeZero s.1 := λ s ↦ ⟨(ϱ s.2).ne_zero⟩
  obtain ⟨e⟩ := ἤ d
  let α : (Φ W)ˣ ≃* (∀ s : W.primeFactors, (Φ s.1)ˣ) := (Units.mapEquiv e.toMulEquiv).trans MulEquiv.piUnits
  let p : ∀ s : W.primeFactors, Ξ ((Φ s.1)ˣ) :=
    λ s ↦ univ.filter (λ u : (Φ s.1)ˣ ↦ ∀ i : Ψ r, IsUnit ((q : Φ s.1) + ((h i : Φ s.1) - h a) * (u : Φ s.1)))
  have j : ∀ u : (Φ W)ˣ, (∀ i, IsUnit ((q : Φ W) + ((h i : Φ W) - h a) * (u : Φ W))) ↔ α u ∈ Æ p := λ u ↦ by
    simp only [ě, p, đ, ß, ĵ]
    exact ⟨λ l s i ↦ by simpa [α] using (l i).map (RingHom.comp (Pi.evalRingHom _ s) e.toRingHom),
      λ l i ↦ by simpa using (Pi.isUnit_iff.mpr λ s ↦ by simpa [α] using l s i : IsUnit (e ((q : Φ W) + (h i - h a) * u))).map e.symm.toRingHom⟩
  rw [card_bij (λ u _ ↦ α u) (λ u l ↦ (j u).mp (Ë l).2) (λ _ _ _ _ h ↦ α.injective h)
      (λ b ι ↦ ⟨α.symm b, Ì ⟨ß _, (j _).mpr (by simpa using ι)⟩, α.apply_symm_apply b⟩),
    Fintype.card_piFinset, univ_eq_attach, ← prod_attach W.primeFactors]
  refine â rfl λ s _ ↦ ?_
  have : Fact s.1.Prime := ⟨ϱ s.2⟩
  have v : (q : Φ s.1) ≠ 0 := λ δ ↦ c s.1 s.2 ((ZMod.natCast_eq_zero_iff q s.1).mp δ)
  let k := univ.image (λ i : Ψ r ↦ (h i : Φ s.1))
  let β := k.erase (h a : Φ s.1)
  have o : 1 ≤ k.card := card_pos.mpr ⟨_, mem_image_of_mem _ (ß a)⟩
  let f : Φ s.1 → Φ s.1 := λ x ↦ -(q : Φ s.1) * (x - (h a : Φ s.1))⁻¹
  let m : Ξ ((Φ s.1)ˣ) := univ.filter (λ u ↦ (u : Φ s.1) ∈ β.image f)
  have γ : p s = univ \ m := by
    ext u; simp only [p, m, β, k, đ, ß, ĵ, mem_sdiff, mem_image, mem_erase, isUnit_iff_ne_zero, not_exists, not_and]
    constructor
    · intro l x ⟨n, i, ε⟩ θ
      apply l i; rw [← θ, ε]; dsimp only [f]
      rw [mul_comm (x - (h a : Φ s.1)), Ĩ, inv_mul_cancel₀ (sub_ne_zero.mpr n), Ğ, add_neg_cancel]
    · intro l i δ
      have n : (h i : Φ s.1) ≠ (h a : Φ s.1) := λ w ↦ v (by simpa [w] using δ)
      have t := sub_ne_zero.mpr n
      refine l (h i) ⟨n, i, rfl⟩ (Eq.symm (mul_left_cancel₀ t ?_))
      dsimp only [f]; rw [mul_comm (-(q : Φ s.1)), ← Ĩ, mul_inv_cancel₀ t, ĝ]
      exact eq_neg_of_add_eq_zero_right δ
  have g : m.card = β.card :=
    (card_bij (λ (u : (Φ s.1)ˣ) _ ↦ (u : Φ s.1)) (λ _ l ↦ (Ë l).2) (λ _ _ _ _ h ↦ Units.ext h)
      λ y ζ ↦ by
        obtain ⟨x, η, rfl⟩ := mem_image.mp ζ
        exact ⟨Units.mk0 _ (mul_ne_zero (neg_ne_zero.mpr v) (inv_ne_zero (sub_ne_zero.mpr (Ñ η).1))), Ì ⟨ß _, ζ⟩, rfl⟩).trans
      (card_image_of_injOn λ _ _ _ _ w ↦ sub_left_inj.mp (inv_injective (mul_left_cancel₀ (neg_ne_zero.mpr v) w)))
  rw [γ, card_sdiff_of_subset (subset_univ _), Ě, ZMod.card_units_eq_totient,
    totient_prime (ϱ s.2), g, card_erase_of_mem (mem_image_of_mem _ (ß a))]
  have z : k.card ≤ s.1 := by simpa [ZMod.card] using card_le_univ k
  dsimp only [k] at o z ⊢; omega
def ł {r : ℕ} (h : Ψ r → ℕ) (T : Ξ ℤ) (W : ℕ)
    (D : Ξ (Ψ r → ℕ)) (lam : (Ψ r → ℕ) → ℝ) (p : ℕ) (n : ℤ) : ℝ :=
  if n ∈ T ∧ ∀ i : Ψ r, IsUnit ((n + (h i : ℤ) * p : ℤ) : Φ W) then
    (∑ d ∈ D.filter (λ d ↦ ∀ i : Ψ r, (d i : ℤ) ∣ n + (h i : ℤ) * p), lam d) ^ 2
  else 0
lemma ő {r K t R p : ℕ}
    (a : ∀ s : ℕ, s.Prime → s ≤ t → s ∣ K)
    (u : 2 * r ^ 2 ≤ t) (v : p.Prime) (w : R < p)
    (h : Ψ r → ℕ) (c : Function.Injective h) (b : ∀ i, h i ≤ 2 * r ^ 2)
    {d e : Ψ r → ℕ} (g : (∏ i, d i).Coprime K) (l : ∏ i, d i ≤ R) (f : ∀ i, 1 ≤ d i)
    {i j : Ψ r} (m : i ≠ j) {n : ℤ}
    (q : (d i : ℤ) ∣ n + (h i : ℤ) * p) (o : (e j : ℤ) ∣ n + (h j : ℤ) * p) :
    Coprime (d i) (e j) := by
  rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
  obtain ⟨s, y, β⟩ := Nat.exists_prime_and_dvd hne
  have x := β.trans (Ä _ _)
  have γ : s ≤ R := (Â (prod_pos λ k _ ↦ f k) (x.trans (à d (ß i)))).trans l
  have δ : t < s := by
    by_contra hle; exact y.not_dvd_one (g.gcd_eq_one ▸ ς (x.trans (à d (ß i))) (a s y (not_lt.mp hle)))
  have z : (s : ℤ) ∣ ((h i : ℤ) - h j) * p := by
    simpa [sub_mul, add_sub_add_left_eq_sub] using dvd_sub ((Int.natCast_dvd_natCast.mpr x).trans q) ((Int.natCast_dvd_natCast.mpr (β.trans (Å _ _))).trans o)
  have α : s ∣ ((h i : ℤ) - h j).natAbs * p := by have := Int.natCast_dvd.mp z; rwa [Int.natAbs_mul, Int.natAbs_natCast] at this
  rcases y.dvd_mul.mp α with h1 | h2
  · have := Â (ϰ λ ε ↦ m (c (by omega))) h1; have := b i; have := b j; omega
  · have := (v.eq_one_or_self_of_dvd s h2).resolve_left y.ne_one; omega
lemma Ř {r K R W : ℕ} (g : W ∣ K)
    {d e : Ψ r → ℕ}
    (b : (∀ i, 1 ≤ d i) ∧ Squarefree (∏ i, d i) ∧ (∏ i, d i).Coprime K ∧ ∏ i, d i ≤ R)
    (a : (∀ i, 1 ≤ e i) ∧ Squarefree (∏ i, e i) ∧ (∏ i, e i).Coprime K ∧ ∏ i, e i ≤ R)
    (c : ∀ i j : Ψ r, i ≠ j → Coprime (d i) (e j)) :
    let m : Ψ r → ℕ := λ i ↦ Nat.lcm (d i) (e i)
    let Q := ∏ i, m i
    (∀ i j, i ≠ j → Coprime (m i) (m j)) ∧ 1 ≤ Q ∧ Q ≤ R ^ 2 ∧
      Squarefree Q ∧ Q.Coprime K ∧ W.Coprime Q := by
  intro m Q
  have o : ∀ {f : Ψ r → ℕ}, Squarefree (∏ i, f i) → ∀ i j, i ≠ j → Coprime (f i) (f j) := λ {f} γ i j l ↦
    (ϕ (γ.squarefree_of_dvd (by have := ú {i, j} univ f (subset_univ _); rwa [prod_pair l] at this))).1
  have h : ∀ i j, i ≠ j → Coprime (m i) (m j) := λ i j l ↦
    ((((o b.2.1 i j l).mul_right (c i j l)).coprime_dvd_right (Ã _ _)).mul_left
      (((c j i l.symm).symm.mul_right (o a.2.1 i j l)).coprime_dvd_right (Ã _ _))).coprime_dvd_left (Ã _ _)
  have p : 1 ≤ Q := prod_pos λ i _ ↦ lcm_pos (b.1 i) (a.1 i)
  have x : Q ≤ R ^ 2 :=
    (prod_le_prod' λ i _ ↦ Â (Nat.mul_pos (b.1 i) (a.1 i)) (Ã _ _)).trans
      ((prod_mul_distrib.trans_le (Nat.mul_le_mul b.2.2.2 a.2.2.2)).trans_eq (sq R).symm)
  have k : Q.Coprime K := û λ i _ ↦
    ((b.2.2.1.coprime_dvd_left (à d (ß i))).mul_left
      (a.2.2.1.coprime_dvd_left (à e (ß i)))).coprime_dvd_left (Ã _ _)
  have w : Squarefree Q := by
    have y : ∀ i, Squarefree (m i) := λ i ↦ by
      have ι := b.2.1.squarefree_of_dvd (à d (ß i))
      have θ := a.2.1.squarefree_of_dvd (à e (ß i))
      rw [Ĺ]; intro s q ε
      have v : d i ≠ 0 := by have := b.1 i; omega
      have u : e i ≠ 0 := by have := a.1 i; omega
      have α := (q.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero v u)).mp (by rwa [sq])
      have γ : (m i).factorization s = max ((d i).factorization s) ((e i).factorization s) := by dsimp only [m]; rw [Nat.factorization_lcm v u]; rfl
      have δ : ∀ {n : ℕ}, n ≠ 0 → Squarefree n → n.factorization s ≤ 1 := λ ζ β ↦ by
        by_contra hgt; exact q.not_isUnit (β s (by rw [← sq]; exact (q.pow_dvd_iff_le_factorization ζ).mpr (by omega)))
      have := δ v ι; have := δ u θ; rw [γ] at α; omega
    have z : ∀ s : Ξ (Ψ r), Squarefree (∏ i ∈ s, m i) := λ s ↦ by
      induction s using È with
      | empty => simp
      | @insert i t hi ih =>
        rw [prod_insert hi, ĺ]
        exact ⟨ü λ j η ↦ h i j (λ e ↦ hi (e ▸ η)), y i, ih⟩
    exact z univ
  exact ⟨h, p, x, w, k, (k.coprime_dvd_right g).symm⟩
lemma Ű {α : Type*} {r : ℕ} (S : Ξ α) (P : α → Prop)
    (f : α → Ψ r → ℤ) (g : Ξ (Ψ r → ℕ)) (c : (Ψ r → ℕ) → ℝ) :
    ∑ x ∈ S, (if P x then (∑ d ∈ g.filter (λ d ↦ ∀ i, (d i : ℤ) ∣ f x i), c d) ^ 2 else 0) =
      ∑ d ∈ g, ∑ e ∈ g, c d * c e *
        ((S.filter (λ x ↦ P x ∧ ∀ i, ((Nat.lcm (d i) (e i) : ℕ) : ℤ) ∣ f x i)).card : ℝ) := by
  have h : ∀ (a b : ℕ) (z : ℤ), ((Nat.lcm a b : ℕ) : ℤ) ∣ z ↔ (a : ℤ) ∣ z ∧ (b : ℤ) ∣ z := λ a b z ↦ by
    rw [Int.natCast_dvd, Int.natCast_dvd, Int.natCast_dvd, Nat.lcm_dvd_iff]
  have j : ∀ x ∈ S, (if P x then (∑ d ∈ g.filter (λ d ↦ ∀ i, (d i : ℤ) ∣ f x i), c d) ^ 2 else 0) =
      ∑ d ∈ g, ∑ e ∈ g, if P x ∧ ∀ i, ((Nat.lcm (d i) (e i) : ℕ) : ℤ) ∣ f x i then c d * c e else 0 := λ x _ ↦ by
    by_cases hP : P x
    · rw [if_pos hP, sq, Ĕ, ē]
      refine á rfl λ d _ ↦ by
        rw [Ē]; refine á rfl λ e _ ↦ ?_
        simp only [hP, ĵ, h, forall_and]
        by_cases hd : ∀ i, (d i : ℤ) ∣ f x i <;> by_cases he : ∀ i, (e i : ℤ) ∣ f x i <;> simp [hd, he]
    · simp [hP]
  rw [á rfl j, Ĳ]
  refine á rfl λ d _ ↦ by
    rw [Ĳ]; exact á rfl λ e _ ↦ by rw [← Ĕ, ĥ, Ĝ, ĩ]
lemma Ἒ {r : ℕ} (D : Ξ (Ψ r → ℕ))
    (c : ∀ d ∈ D, Squarefree (∏ i, d i)) (Q : ℕ) (e : Squarefree Q) :
    ((D ×ˢ D).filter (λ de ↦
        (∀ i j : Ψ r, i ≠ j → Coprime (de.1 i) (de.2 j)) ∧
        (∏ i : Ψ r, Nat.lcm (de.1 i) (de.2 i)) = Q)).card ≤ (3 * r) ^ Q.primeFactors.card := by
  set F := (D ×ˢ D).filter (λ de ↦
    (∀ i j : Ψ r, i ≠ j → Coprime (de.1 i) (de.2 j)) ∧ (∏ i : Ψ r, Nat.lcm (de.1 i) (de.2 i)) = Q)
  rcases eq_or_ne r 0 with rfl | hr0
  · rcases F.eq_empty_or_nonempty with hemp | ⟨de, g⟩
    · simp [hemp]
    · have ρ : Q = 1 := by simpa using (Ë g).2.2.symm
      subst ρ
      simpa using card_le_one.mpr λ a _ b _ ↦ Prod.ext (funext λ i ↦ Fin.elim0 i) (funext λ i ↦ Fin.elim0 i)
  have x : ∀ de ∈ F, ∀ s ∈ Q.primeFactors, ∃ i : Ψ r, s ∣ Nat.lcm (de.1 i) (de.2 i) := λ de g s p ↦ by
    obtain ⟨i, _, n⟩ := (Prime.dvd_finsetProd_iff (ϱ p).prime _).mp
      ((Ë g).2.2.symm ▸ ϖ p)
    exact ⟨i, n⟩
  have t : ∀ de ∈ F, ∀ s ∈ Q.primeFactors, ∀ i j,
      s ∣ Nat.lcm (de.1 i) (de.2 i) → s ∣ Nat.lcm (de.1 j) (de.2 j) → i = j := λ de g s p i j n ψ ↦ by
    obtain ⟨w, β, _⟩ := Ë g; obtain ⟨A, ω⟩ := Ï w
    by_contra hne
    have q : ∀ {f : Ψ r → ℕ}, Squarefree (∏ k, f k) → Coprime (f i) (f j) := λ {f} hf ↦
      (ϕ (hf.squarefree_of_dvd (by have := ú {i, j} univ f (subset_univ _); rwa [prod_pair hne] at this))).1
    have γ : Coprime (Nat.lcm (de.1 i) (de.2 i)) (Nat.lcm (de.1 j) (de.2 j)) :=
      ((((q (c _ A)).mul_right (β i j hne)).coprime_dvd_right (Ã _ _)).mul_left
        ((((β j i (Ne.symm hne)).symm).mul_right (q (c _ ω))).coprime_dvd_right (Ã _ _))).coprime_dvd_left (Ã _ _)
    exact (ϱ p).not_dvd_one (γ.gcd_eq_one ▸ ς n ψ)
  let φ := {b : Bool × Bool // b ≠ (false, false)}
  have σ : Fintype.card φ = 3 := by decide
  let l : (Ψ r → ℕ) × (Ψ r → ℕ) → (Q.primeFactors → φ × Ψ r) := λ de s ↦
    if hmem : de ∈ F then
      let i := Classical.choose (x de hmem s.1 s.2)
      let b : Bool × Bool := (decide (s.1 ∣ de.1 i), decide (s.1 ∣ de.2 i))
      have δ : b ≠ (false, false) := λ υ ↦ by
        rcases (ϱ s.2).dvd_mul.mp ((Classical.choose_spec (x de hmem s.1 s.2)).trans (Ã _ _)) with ε | hb'
        · exact (by simpa [b] using Ć Prod.fst υ : ¬ s.1 ∣ de.1 i) ε
        · exact (by simpa [b] using Ć Prod.snd υ : ¬ s.1 ∣ de.2 i) hb'
      (⟨b, δ⟩, i)
    else (⟨(true, true), by decide⟩, ⟨0, ϰ hr0⟩)
  have z : ĉ l (F : Set _) := λ a ε b δ α ↦ by
    have o : ∀ de (g : de ∈ F) (i : Ψ r) (s : ℕ),
        (s ∈ (de.1 i).primeFactors ↔ ∃ p : s ∈ Q.primeFactors, (l de ⟨s, p⟩).2 = i ∧ (l de ⟨s, p⟩).1.1.1 = true) ∧
        (s ∈ (de.2 i).primeFactors ↔ ∃ p : s ∈ Q.primeFactors, (l de ⟨s, p⟩).2 = i ∧ (l de ⟨s, p⟩).1.1.2 = true) := λ de g i s ↦ by
      obtain ⟨w, _, ζ⟩ := Ë g; obtain ⟨θ, η⟩ := Ï w
      have y : ∀ {u : ℕ}, u ∣ Nat.lcm (de.1 i) (de.2 i) → s ∈ u.primeFactors →
          ∃ p : s ∈ Q.primeFactors, (l de ⟨s, p⟩).2 = i ∧ s ∣ u := λ χ v ↦ by
        have τ := (ϖ v).trans χ
        have m : s ∈ Q.primeFactors := mem_primeFactors.mpr ⟨ϱ v, ζ ▸ τ.trans (à _ (ß i)), e.ne_zero⟩
        exact ⟨m, by simp [l, g, t de g s m _ i (Classical.choose_spec (x de g s m)) τ], ϖ v⟩
      refine ⟨⟨λ h ↦ let ⟨m, n, hd⟩ := y (Nat.dvd_lcm_left _ _) h; ⟨m, n, by simp [l, g] at n ⊢; rw [n]; exact hd⟩,
        λ ⟨m, n, ht⟩ ↦ by simp only [l, g, ↓reduceDIte, decide_eq_true_eq] at n ht; rw [n] at ht; exact mem_primeFactors.mpr ⟨ϱ m, ht, ((c _ θ).squarefree_of_dvd (à de.1 (ß i))).ne_zero⟩⟩,
        ⟨λ h ↦ let ⟨m, n, hd⟩ := y (Nat.dvd_lcm_right _ _) h; ⟨m, n, by simp [l, g] at n ⊢; rw [n]; exact hd⟩,
        λ ⟨m, n, ht⟩ ↦ by simp only [l, g, ↓reduceDIte, decide_eq_true_eq] at n ht; rw [n] at ht; exact mem_primeFactors.mpr ⟨ϱ m, ht, ((c _ η).squarefree_of_dvd (à de.2 (ß i))).ne_zero⟩⟩⟩
    obtain ⟨ξ, ν⟩ := Ï (Ë ε).1
    obtain ⟨κ, ι⟩ := Ï (Ë δ).1
    refine Prod.ext (funext λ i ↦ ?_) (funext λ i ↦ ?_)
    · rw [← ϵ ((c _ ξ).squarefree_of_dvd (à a.1 (ß i))),
        ← ϵ ((c _ κ).squarefree_of_dvd (à b.1 (ß i)))]
      congr 1; ext s; rw [(o a ε i s).1, (o b δ i s).1, α]
    · rw [← ϵ ((c _ ν).squarefree_of_dvd (à a.2 (ß i))),
        ← ϵ ((c _ ι).squarefree_of_dvd (à b.2 (ß i)))]
      congr 1; ext s; rw [(o a ε i s).2, (o b δ i s).2, α]
  simpa [Fintype.card_pi, card_prod, Ç, σ] using card_le_card_of_injOn l (λ _ _ ↦ mem_coe.mpr (ß _)) z
lemma ſ {K d R r : ℕ} (c : ∀ s : ℕ, s.Prime → s ≤ d → s ∣ K) :
    ∑ Q ∈ (Icc 1 (R ^ 2)).filter (λ Q ↦ Squarefree Q ∧ Q.Coprime K),
        ((9 * (r : ℝ) ^ 2) ^ Q.primeFactors.card) / (Q.totient : ℝ) ≤
      exp (18 * (r : ℝ) ^ 2 * ∑ p ∈ ϑ (R ^ 2) \ ϑ d, (1 : ℝ) / p) := by
  set γ := (Icc 1 (R ^ 2)).filter (λ Q ↦ Squarefree Q ∧ Q.Coprime K)
  set P := ϑ (R ^ 2) \ ϑ d
  have n : ∀ s : Ξ ℕ, (∀ p ∈ s, p.Prime) → (∏ p ∈ s, p).totient = ∏ p ∈ s, (p - 1) := λ s ↦ by
    induction s using È with
    | empty => intro _; simp
    | @insert p t hpt ih =>
      intro k; have g := k p (Ù _ _)
      rw [prod_insert hpt, totient_mul (ü λ q x ↦
        (coprime_primes g (k q (Ø x))).mpr λ e ↦ hpt (e ▸ x)),
        totient_prime g, prod_insert hpt, ih λ q x ↦ k q (Ø x)]
  have j : ∀ Q ∈ γ, ((9 * (r : ℝ) ^ 2) ^ Q.primeFactors.card) / (Q.totient : ℝ) =
      ∏ p ∈ Q.primeFactors, (9 * (r : ℝ) ^ 2 / ((p : ℝ) - 1)) := λ Q β ↦ by
    have δ : (Q.totient : ℝ) = ∏ p ∈ Q.primeFactors, ((p : ℝ) - 1) := by
      conv_lhs => rw [← ϵ (Ë β).2.1, n _ λ p g ↦ ϱ g]
      rw [Ė]; exact â rfl λ p g ↦ by rw [cast_sub (ϱ g).one_le, Ę]
    rw [δ, Ĭ, ģ]
  have v : ĉ Nat.primeFactors (γ : Set ℕ) := λ a θ b η z ↦ by
    rw [← ϵ (Ë θ).2.1, ← ϵ (Ë η).2.1, z]
  have o : γ.image Nat.primeFactors ⊆ P.powerset := λ S α ↦ by
    obtain ⟨Q, β, rfl⟩ := mem_image.mp α; obtain ⟨w, _, m⟩ := Ë β
    refine Ô λ p g ↦ ?_
    have l := ϱ g; have u := ϖ g
    have ζ : d < p := by by_contra hle; exact l.not_dvd_one (m.gcd_eq_one ▸ ς u (c p l (not_lt.mp hle)))
    exact mem_sdiff.mpr ⟨Ö ⟨(Â (Í w).1 u).trans (Í w).2, l⟩, λ h ↦ by have := (Õ h).1; omega⟩
  rw [á rfl j, ← sum_image (f := λ S : Ξ ℕ ↦ ∏ p ∈ S, (9 * (r : ℝ) ^ 2 / ((p : ℝ) - 1))) v]
  refine (Ú o λ S α _ ↦ æ λ p g ↦ by
    have : (2 : ℝ) ≤ p := by exact_mod_cast (Õ (mem_sdiff.mp (Ó α g)).1).2.two_le
    exact ã (by positivity) (by linarith)).trans ((prod_one_add _).symm.trans_le ?_)
  rw [Ē, exp_sum]
  refine è (λ p g ↦ by
    have : (2 : ℝ) ≤ p := by exact_mod_cast (Õ (mem_sdiff.mp g).1).2.two_le
    have : 0 ≤ 9 * (r : ℝ) ^ 2 / ((p : ℝ) - 1) := ã (by positivity) (by linarith); linarith) λ p g ↦ by
    have ε : (2 : ℝ) ≤ p := by exact_mod_cast (Õ (mem_sdiff.mp g).1).2.two_le
    have y : 9 * (r : ℝ) ^ 2 / ((p : ℝ) - 1) ≤ 18 * (r : ℝ) ^ 2 * ((1 : ℝ) / p) := by
      rw [mul_one_div, ô (by linarith) (by linarith)]; nlinarith [í (r : ℝ)]
    linarith [ó (18 * (r : ℝ) ^ 2 * ((1 : ℝ) / p))]
lemma ű {x m : ℕ} (e : 4 ≤ x) (d : 1 ≤ m) (c : m ≤ x) (a : (Φ m)ˣ) :
    let P := (Ioc (x / 2) x).filter Nat.Prime
    |(((Ioc (x / 2) x).filter (λ p : ℕ ↦ p.Prime ∧ (p : Φ m) = a)).card : ℝ) -
      (P.card : ℝ) / m.totient| ≤ 2 * (x : ℝ) / m.totient := by
  intro P
  have f : (0 : ℝ) < m.totient := by exact_mod_cast ă (by omega)
  have g : (m.totient : ℝ) ≤ m := by exact_mod_cast totient_le m
  have u : (1 : ℝ) ≤ (x : ℝ) / m.totient := (one_le_div f).mpr (g.trans (by exact_mod_cast c))
  have t : (((Ioc (x / 2) x).filter (λ p : ℕ ↦ p.Prime ∧ (p : Φ m) = a)).card : ℝ) ≤ 2 * (x : ℝ) / m.totient := by
    have k : ((Ioc (x / 2) x).filter (λ p : ℕ ↦ p.Prime ∧ (p : Φ m) = a)).card ≤
        ((Icc ((x / 2 + 1 : ℕ) : ℤ) x).filter (λ n : ℤ ↦ (n : Φ m) = a)).card :=
      card_le_card_of_injOn (λ p : ℕ ↦ (p : ℤ)) (λ p o ↦ by simp only [mem_coe, đ, mem_Ioc, ġ] at o ⊢; exact ⟨⟨by omega, by omega⟩, by simpa using o.2.2⟩) (λ _ _ _ _ h ↦ Int.ofNat.inj h)
    have q := (abs_le.mp (ũ (a := ((x / 2 + 1 : ℕ) : ℤ)) (b := x) (by omega) d (a : Φ m))).2
    have j : (((x : ℤ) - ((x / 2 + 1 : ℕ) : ℤ) + 1 : ℤ) : ℝ) ≤ x := by exact_mod_cast (by omega : (x : ℤ) - ((x / 2 + 1 : ℕ) : ℤ) + 1 ≤ x)
    have l : (((Ioc (x / 2) x).filter (λ p : ℕ ↦ p.Prime ∧ (p : Φ m) = a)).card : ℝ) ≤
        (((Icc ((x / 2 + 1 : ℕ) : ℤ) x).filter (λ n : ℤ ↦ (n : Φ m) = a)).card : ℝ) := by exact_mod_cast k
    linarith [Ý j (by positivity : (0 : ℝ) ≤ m), Þ (Á x) f g,
      show 2 * (x : ℝ) / m.totient = (x : ℝ) / m.totient + (x : ℝ) / m.totient by ring]
  have s : (P.card : ℝ) / m.totient ≤ 2 * (x : ℝ) / m.totient := by
    have r : (P.card : ℝ) ≤ x := by exact_mod_cast (card_filter_le (Ioc (x / 2) x) Nat.Prime).trans (by rw [Nat.card_Ioc]; omega : (Ioc (x / 2) x).card ≤ x)
    linarith [Ý r f.le, show (0 : ℝ) ≤ (x : ℝ) / m.totient by positivity, show 2 * (x : ℝ) / m.totient = (x : ℝ) / m.totient + (x : ℝ) / m.totient by ring]
  rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) ((Ioc (x / 2) x).filter (λ p : ℕ ↦ p.Prime ∧ (p : Φ m) = a)).card,
    ã (Nat.cast_nonneg (α := ℝ) P.card) f.le]
lemma ἀ {r K ι R W B x f : ℕ}
    (v : Squarefree W) (t : W ∣ K) (β : B ∣ K) (δ : Coprime W B)
    (o : ∀ s : ℕ, s.Prime → s ≤ ι → s ∣ K)
    (η : 2 * r ^ 2 ≤ ι) (ρ : 1 ≤ R) (κ : R < x / 2) (σ : ι < x / 2)
    (α : ∀ s ∈ W.primeFactors, s ≤ ι) (θ : 2 * r ^ 2 * x ≤ f)
    (ε : W * R ^ 2 ≤ ⌊(x : ℝ) ^ (1 / 3 : ℝ)⌋₊)
    (h : Ψ r → ℕ) (γ : Function.Injective h) (y : ∀ i, h i ≤ 2 * r ^ 2)
    (D : Ξ (Ψ r → ℕ))
    (c : ∀ d ∈ D, (∀ i, 1 ≤ d i) ∧ Squarefree (∏ i, d i) ∧ (∏ i, d i).Coprime K ∧ ∏ i, d i ≤ R)
    (l : (Ψ r → ℕ) → ℝ) (Λ : ℝ) (ζ : 0 ≤ Λ) (ξ : ∀ d ∈ D, |l d| ≤ Λ)
    (M : ℕ → ℝ)
    (ν : ∀ m ∈ Icc 1 ⌊(x : ℝ) ^ (1 / 3 : ℝ)⌋₊, Coprime m B → ∀ a : (Φ m)ˣ,
      |(((Ioc (x / 2) x).filter (λ p : ℕ ↦ p.Prime ∧ (p : Φ m) = a)).card : ℝ) -
        (((Ioc (x / 2) x).filter Nat.Prime).card : ℝ) / m.totient| ≤ M m) :
    let P := (Ioc (x / 2) x).filter Nat.Prime
    let T := Icc (-(f : ℤ)) (f : ℤ)
    let G_W := ∏ s ∈ W.primeFactors, (s - (univ.image (λ i : Ψ r ↦ (h i : Φ s))).card)
    let Q1 := ∑ d ∈ D, ∑ e ∈ D,
      if (∀ i j : Ψ r, i ≠ j → Coprime (d i) (e j)) then
        l d * l e / ((∏ i, Nat.lcm (d i) (e i) : ℕ) : ℝ) else 0
    let Q2 (i₀ : Ψ r) := ∑ d ∈ D.filter (λ d ↦ d i₀ = 1), ∑ e ∈ D.filter (λ e ↦ e i₀ = 1),
      if (∀ i j : Ψ r, i ≠ j → Coprime (d i) (e j)) then
        l d * l e / ((∏ i, Nat.lcm (d i) (e i)).totient : ℝ) else 0
    let E_BV := ∑ m ∈ (Icc 1 ⌊(x : ℝ) ^ (1 / 3 : ℝ)⌋₊).filter (λ m ↦ Coprime m B), M m
    ∃ w : ℕ → ℤ → ℝ,
      (∀ p ∈ P, (∀ n, 0 ≤ w p n) ∧ (∀ n, n ∉ T → w p n = 0) ∧ (∀ n, w p n ≤ ((R : ℝ) * Λ) ^ 2) ∧
        |(∑ n ∈ T, w p n) - ((G_W : ℝ) / W) * (2 * (f : ℝ) + 1) * Q1| ≤ (W : ℝ) * (∑ d ∈ D, |l d|) ^ 2) ∧
      (∀ q ∈ (Ioc x f).filter Nat.Prime,
        |(∑ p ∈ P, ∑ i, w p ((q : ℤ) - (h i : ℤ) * p)) - ((G_W : ℝ) / W.totient) * P.card * ∑ i₀, Q2 i₀| ≤
          (r : ℝ) * W * Λ ^ 2 * √((2 * (x : ℝ) / W.totient) *
            exp (18 * (r : ℝ) ^ 2 * ∑ s ∈ ϑ (R ^ 2) \ ϑ ι, (1 : ℝ) / s) * E_BV)) := by
  intro P T G_W Q1 Q2 E_BV
  have : NeZero W := ⟨v.ne_zero⟩
  have υ : 1 ≤ W := ϰ v.ne_zero
  let cp (d e : Ψ r → ℕ) := ∀ i j : Ψ r, i ≠ j → Coprime (d i) (e j)
  let L (d e : Ψ r → ℕ) := ∏ i, Nat.lcm (d i) (e i)
  refine ⟨ł h T W D l, λ p hp ↦ ?_, λ q hq ↦ ?_⟩
  · have V := (Ë hp).2
    have f6 : R < p := κ.trans (mem_Ioc.mp (Ë hp).1).1
    have m4 : ∀ s ∈ W.primeFactors, ¬ s ∣ p := λ s hs b4 ↦ by
      have := (V.eq_one_or_self_of_dvd s b4).resolve_left (ϱ hs).ne_one
      have := α s hs; have := (mem_Ioc.mp (Ë hp).1).1; omega
    refine ⟨λ n ↦ by dsimp only [ł]; split_ifs <;> positivity,
      λ n hn ↦ by dsimp only [ł]; rw [if_neg λ h ↦ hn h.1], λ n ↦ ?_, ?_⟩
    · dsimp only [ł]; split_ifs with hcond
      · set F := D.filter (λ d ↦ ∀ i, (d i : ℤ) ∣ n + (h i : ℤ) * p)
        have e3 : F.card ≤ R := by
          have f1 : ĉ (λ d : Ψ r → ℕ ↦ ∏ i, d i) (F : Set _) := λ d Y e he e1 ↦ funext λ i ↦ by
            obtain ⟨h5, m0⟩ := Ë Y; obtain ⟨e2, g9⟩ := Ë he
            have ψ := c d h5; have a1 := c e e2
            have k5 : ∀ a b, a ≠ b → Coprime (d a) (e b) := λ a b m2 ↦
              ő o η V f6 h γ y ψ.2.2.1 ψ.2.2.2 ψ.1 m2 (m0 a) (g9 b)
            dsimp only at e1
            have h1 : d i ∣ e i := (ü λ j hj ↦ k5 i j (Ñ hj).1.symm).dvd_of_dvd_mul_right
              (by rw [mul_prod_erase univ e (ß i)]; exact e1 ▸ à d (ß i))
            have Z : e i ∣ d i := (ü λ j hj ↦ (k5 j i (Ñ hj).1).symm).dvd_of_dvd_mul_right
              (by rw [mul_prod_erase univ d (ß i)]; exact e1.symm ▸ à e (ß i))
            exact Nat.dvd_antisymm h1 Z
          simpa using card_le_card_of_injOn (λ d : Ψ r → ℕ ↦ ∏ i, d i) (λ d Y ↦
            Î ⟨prod_pos λ i _ ↦ Nat.lt_of_lt_of_le Nat.zero_lt_one ((c d (Ë Y).1).1 i), (c d (Ë Y).1).2.2.2⟩) f1
        have f5 : |∑ d ∈ F, l d| ≤ (R : ℝ) * Λ :=
          (ì _ _).trans ((ç λ d Y ↦ ξ d (Ë Y).1).trans (by
            rw [ĥ, Ĝ]; exact Û (by exact_mod_cast e3) ζ))
        rw [← sq_abs]; exact ê (ï _) f5 2
      · positivity
    · let cnt (d e : Ψ r → ℕ) := (T.filter (λ n ↦ (∀ i : Ψ r, IsUnit ((n + (h i : ℤ) * p : ℤ) : Φ W)) ∧
        ∀ i : Ψ r, ((Nat.lcm (d i) (e i) : ℕ) : ℤ) ∣ n + (h i : ℤ) * p)).card
      have a5 : ∑ n ∈ T, ł h T W D l p n = ∑ d ∈ D, ∑ e ∈ D, l d * l e * (cnt d e : ℝ) := by
        rw [á rfl λ n hn ↦ show ł h T W D l p n = if (∀ i : Ψ r, IsUnit ((n + (h i : ℤ) * p : ℤ) : Φ W)) then
          (∑ d ∈ D.filter (λ d ↦ ∀ i, (d i : ℤ) ∣ n + (h i : ℤ) * p), l d) ^ 2 else 0 by dsimp only [ł]; simp [hn]]
        convert Ű T (λ n ↦ ∀ i : Ψ r, IsUnit ((n + (h i : ℤ) * p : ℤ) : Φ W)) (λ n i ↦ n + (h i : ℤ) * p) D l
      have a8 : ∀ d ∈ D, ∀ e ∈ D, |(cnt d e : ℝ) - if cp d e then ((G_W : ℝ) / W) * (2 * (f : ℝ) + 1) / (L d e : ℝ) else 0| ≤ W := λ d Y e he ↦ by
        have ψ := c d Y; have a1 := c e he
        by_cases hcross : cp d e
        · rw [if_pos hcross]
          obtain ⟨X, ω, _, _, _, τ⟩ := Ř t ψ a1 hcross
          set m : Ψ r → ℕ := λ i ↦ Nat.lcm (d i) (e i); set Q := ∏ i, m i
          obtain ⟨c_Q, c5⟩ := ἕ univ m (λ i _ j _ h9 ↦ X i j h9) (λ i ↦ -((h i : ℤ) * p))
          let G1 := (univ : Ξ (Φ W)).filter (λ a ↦ ∀ i : Ψ r, IsUnit (a + (h i : Φ W) * p))
          have m7 : G1.card = G_W := ἠ v m4 h
          let A := ZMod.chineseRemainder τ
          have a0 : cnt d e = ∑ a ∈ G1, (T.filter (λ n : ℤ ↦ (n : Φ (W * Q)) = A.symm (a, c_Q))).card := by
            dsimp only [cnt]; rw [← card_biUnion]
            · congr 1; ext n; simp only [đ, mem_biUnion, G1, ß, ĵ]
              refine ⟨λ ⟨hnT, hU, hdvd⟩ ↦ ⟨(n : Φ W), λ i ↦ by simpa using hU i, hnT, A.injective (by
                  rw [map_intCast, A.apply_symm_apply]; exact Prod.ext rfl ((c5 n).mpr λ i _ ↦ by simpa [sub_neg_eq_add] using hdvd i))⟩,
                λ ⟨a, haU, hnT, hmod⟩ ↦ ?_⟩
              have Z := Ć A hmod; rw [map_intCast, A.apply_symm_apply] at Z
              have a4 : (n : Φ W) = a := Ć Prod.fst Z
              exact ⟨hnT, λ i ↦ by simpa [Int.cast_add, Int.cast_mul, Int.cast_natCast, a4] using haU i,
                λ i ↦ by simpa [sub_neg_eq_add] using (c5 n).mp (Ć Prod.snd Z) i (ß i)⟩
            · intro a₁ _ a₂ _ a2; rw [Function.onFun, disjoint_left]; intro n h1 Z
              exact a2 (Ć Prod.fst (A.symm.injective ((Ë h1).2.symm.trans (Ë Z).2)))
          rw [a0, Nat.cast_sum, show ((G_W : ℝ) / W) * (2 * (f : ℝ) + 1) / (L d e : ℝ) =
            ∑ _a ∈ G1, (((f : ℤ) - -(f : ℤ) + 1 : ℤ) : ℝ) / ((W * Q : ℕ) : ℝ) by
              rw [sum_const, m7, nsmul_eq_mul]; dsimp only [L, Q, m]; push_cast; ring, ← ĕ]
          refine (ì _ _).trans ((ç λ a _ ↦
            ũ (a := -(f : ℤ)) (b := f) (by omega) (Nat.mul_pos υ ω) _).trans ?_)
          simpa using (by exact_mod_cast (card_le_univ G1).trans_eq (ZMod.card W) : (G1.card : ℝ) ≤ W)
        · rw [if_neg hcross, sub_zero]
          have h0 : cnt d e = 0 := card_eq_zero.mpr (filter_eq_empty_iff.mpr λ n _ ⟨_, hdvd⟩ ↦ by
            dsimp only [cp] at hcross; push Not at hcross; obtain ⟨i, j, h9, c9⟩ := hcross
            exact c9 (ő o η V f6 h γ y ψ.2.2.1 ψ.2.2.2 ψ.1 h9
              ((Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_left _ _)).trans (hdvd i))
              ((Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_right _ _)).trans (hdvd j))))
          rw [h0, ę, abs_zero]; positivity
      rw [a5, show ((G_W : ℝ) / W) * (2 * (f : ℝ) + 1) * Q1 =
        ∑ d ∈ D, ∑ e ∈ D, l d * l e * (if cp d e then ((G_W : ℝ) / W) * (2 * (f : ℝ) + 1) / (L d e : ℝ) else 0) by
          dsimp only [Q1, cp, L]; simp_rw [mul_sum]; refine á rfl λ _ _ ↦ á rfl λ _ _ ↦ by split_ifs <;> ring,
        ← ĕ]
      have h6 : |∑ d ∈ D, ((∑ e ∈ D, l d * l e * (cnt d e : ℝ)) -
          ∑ e ∈ D, l d * l e * (if cp d e then ((G_W : ℝ) / W) * (2 * (f : ℝ) + 1) / (L d e : ℝ) else 0))| ≤
          ∑ d ∈ D, ∑ e ∈ D, |l d * l e| * (W : ℝ) :=
        (ì _ _).trans (ç λ d Y ↦ by
          rw [← ĕ]; exact (ì _ _).trans (ç λ e he ↦ by
            rw [← mul_sub, Ħ]; exact Ü (a8 d Y e he) (ï _)))
      refine h6.trans_eq ?_; simp_rw [Ħ, Ĩ, ← Ē]; rw [← ē, sq, ← ē]; ring
  · rw [Ĳ, Ē, ← ĕ]
    set g0 : ℝ := (W : ℝ) * Λ ^ 2 * √((2 * (x : ℝ) / W.totient) *
      exp (18 * (r : ℝ) ^ 2 * ∑ s ∈ ϑ (R ^ 2) \ ϑ ι, (1 : ℝ) / s) * E_BV)
    refine (ì _ _).trans ((sum_le_sum (g := λ _ ↦ g0) λ i₀ _ ↦ ?_).trans_eq
      (by rw [ĥ, Ě, Ç, Ĝ]; dsimp only [g0]; ring))
    have g2 : 4 ≤ x := by omega
    have b7 := mem_Ioc.mp (Ë hq).1; have h7 := (Ë hq).2
    have m3 : ∀ s ∈ W.primeFactors, ¬ s ∣ q := λ s hs b5 ↦ by
      have := (h7.eq_one_or_self_of_dvd s b5).resolve_left (ϱ hs).ne_one; have := α s hs; omega
    let D1 := D.filter (λ d ↦ d i₀ = 1)
    let φ (p : ℕ) (i : Ψ r) : ℤ := (q : ℤ) + ((h i : ℤ) - h i₀) * p
    let cnt2 (d e : Ψ r → ℕ) := (P.filter (λ p : ℕ ↦ (∀ i, IsUnit ((φ p i : ℤ) : Φ W)) ∧ ∀ i, ((Nat.lcm (d i) (e i) : ℕ) : ℤ) ∣ φ p i)).card
    have a5 : ∑ p ∈ P, ł h T W D l p ((q : ℤ) - (h i₀ : ℤ) * p) = ∑ d ∈ D1, ∑ e ∈ D1, l d * l e * (cnt2 d e : ℝ) := by
      rw [á rfl λ p hp ↦ show ł h T W D l p ((q : ℤ) - (h i₀ : ℤ) * p) =
        if (∀ i, IsUnit ((φ p i : ℤ) : Φ W)) then (∑ d ∈ D1.filter (λ d ↦ ∀ i, (d i : ℤ) ∣ φ p i), l d) ^ 2 else 0 by
          have e0 : (q : ℤ) - (h i₀ : ℤ) * p ∈ T := by
            have := (Nat.mul_le_mul (y i₀) (mem_Ioc.mp (Ë hp).1).2).trans θ; exact Î ⟨by omega, by omega⟩
          have k3 : ∀ i : Ψ r, (q : ℤ) - (h i₀ : ℤ) * p + (h i : ℤ) * p = φ p i := λ i ↦ by dsimp only [φ]; ring
          dsimp only [ł]; simp_rw [k3, e0, true_and]
          by_cases hU : ∀ i, IsUnit ((φ p i : ℤ) : Φ W)
          · rw [if_pos hU, if_pos hU]; congr 1; refine á ?_ λ _ _ ↦ rfl; ext d; simp only [D1, mem_filter]
            refine ⟨λ ⟨h5, hdvd⟩ ↦ ⟨⟨h5, ?_⟩, hdvd⟩, λ ⟨⟨h5, _⟩, hdvd⟩ ↦ ⟨h5, hdvd⟩⟩
            have ψ := c d h5
            have m1 : d i₀ ≤ R := (Â (prod_pos λ k _ ↦ ψ.1 k) (à d (ß i₀))).trans ψ.2.2.2
            rcases h7.eq_one_or_self_of_dvd _ (Int.natCast_dvd_natCast.mp (by simpa [φ] using hdvd i₀)) with h1 | hq'
            · exact h1
            · omega
          · rw [if_neg hU, if_neg hU]]
      convert Ű P (λ p ↦ ∀ i, IsUnit ((φ p i : ℤ) : Φ W)) φ D1 l
    let E (m : ℕ) : ℝ := min (M m) (2 * (x : ℝ) / m.totient)
    have b1 : ∀ m ∈ Icc 1 ⌊(x : ℝ) ^ (1 / 3 : ℝ)⌋₊, Coprime m B → 0 ≤ M m := λ m hm hB ↦ (ï _).trans (ν m hm hB 1)
    have b2 : ∀ m ∈ Icc 1 ⌊(x : ℝ) ^ (1 / 3 : ℝ)⌋₊, Coprime m B → 0 ≤ E m := λ m hm hB ↦ le_min (b1 m hm hB) (by positivity)
    have S : ⌊(x : ℝ) ^ (1 / 3 : ℝ)⌋₊ ≤ x := Nat.floor_le_of_le
      ((rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ x) : (1 : ℝ) ≤ x) (by norm_num : (1 / 3 : ℝ) ≤ 1)).trans_eq (rpow_one _))
    have a8 : ∀ d ∈ D1, ∀ e ∈ D1, |(cnt2 d e : ℝ) - if cp d e then ((G_W : ℝ) / W.totient) * P.card / ((L d e).totient : ℝ) else 0| ≤
        if cp d e then (W : ℝ) * E (W * L d e) else 0 := λ d Y e he ↦ by
      obtain ⟨h5, f4⟩ := Ë Y; obtain ⟨e2, f3⟩ := Ë he
      have ψ := c d h5; have a1 := c e e2
      by_cases hcross : cp d e
      · rw [if_pos hcross, if_pos hcross]
        obtain ⟨X, ω, a9, _, k4, τ⟩ := Ř t ψ a1 hcross
        set m : Ψ r → ℕ := λ i ↦ Nat.lcm (d i) (e i); set Q := ∏ i, m i
        have H : W * Q ∈ Icc 1 ⌊(x : ℝ) ^ (1 / 3 : ℝ)⌋₊ := Î ⟨Nat.mul_pos υ ω, (Nat.mul_le_mul_left W a9).trans ε⟩
        have U : Coprime (W * Q) B := δ.mul_left (k4.coprime_dvd_right β)
        have a6 : ∀ i : Ψ r, ∃ u : (Φ (m i))ˣ, ∀ p : ℕ, ((m i : ℤ) ∣ φ p i) ↔ (p : Φ (m i)) = u := λ i ↦ by
          by_cases hi : i = i₀
          · subst hi; have g7 : m i = 1 := by simp [m, f4, f3]
            exact ⟨1, λ p ↦ by rw [g7]; simp [Subsingleton.elim (p : Φ 1) 1]⟩
          · have a3 : 1 ≤ m i := lcm_pos (ψ.1 i) (a1.1 i)
            have h8 := k4.coprime_dvd_left (à m (ß i))
            have b6 : q.Coprime (m i) := h7.coprime_iff_not_dvd.mpr λ g4 ↦ by
              have := (Â ω (à m (ß i))).trans a9
              have := ((Nat.le_mul_of_pos_left _ υ).trans ε).trans S; have := Â a3 g4; have := b7.1; omega
            have c0 : (((h i : ℤ) - h i₀).natAbs).Coprime (m i) := by
              rw [Nat.coprime_iff_gcd_eq_one]; by_contra a2
              obtain ⟨s, b4, b5⟩ := Nat.exists_prime_and_dvd a2
              have g3 : ι < s := by by_contra hle; exact b4.not_dvd_one (h8.gcd_eq_one ▸ ς (b5.trans (Å _ _)) (o s b4 (not_lt.mp hle)))
              have e8 : ((h i : ℤ) - h i₀).natAbs ≠ 0 := λ h0 ↦ hi (γ (by exact_mod_cast sub_eq_zero.mp (Int.natAbs_eq_zero.mp h0)))
              have := Â (ϰ e8) (b5.trans (Ä _ _))
              have := y i; have := y i₀; omega
            have k9 : IsUnit (q : Φ (m i)) := (ZMod.isUnit_iff_coprime q (m i)).mpr b6
            have c2 : IsUnit (((h i : ℤ) - h i₀ : ℤ) : Φ (m i)) := by
              have hu := (ZMod.isUnit_iff_coprime _ (m i)).mpr c0
              rcases Int.natAbs_eq ((h i : ℤ) - h i₀) with hp | hn
              · rw [hp]; simpa using hu
              · rw [hn, Int.cast_neg]; simpa using hu.neg
            let ud := c2.unit; let u := (-1 : (Φ (m i))ˣ) * k9.unit * ud⁻¹
            refine ⟨u, λ p ↦ ?_⟩
            dsimp only [φ]; rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
            have k2 : (u : Φ (m i)) = -((q : Φ (m i)) * (↑ud⁻¹ : Φ (m i))) := by
              change ((-1 : Φ (m i)) * k9.unit) * ↑ud⁻¹ = _; rw [k9.unit_spec]; ring
            have h4 : (ud : Φ (m i)) = (h i : Φ (m i)) - h i₀ := by dsimp only [ud]; rw [c2.unit_spec]; push_cast; rfl
            refine ⟨λ h0 ↦ ?_, λ c8 ↦ by rw [c8, k2, ← h4, show (q : Φ (m i)) + ud * -(q * ↑ud⁻¹) = q - q * (ud * ↑ud⁻¹) by ring, Units.mul_inv]; ring⟩
            have Z := Ć (λ z : Φ (m i) ↦ (↑ud⁻¹ : Φ (m i)) * z) (show (ud : Φ (m i)) * p = -(q : Φ (m i)) by rw [h4]; exact eq_neg_of_add_eq_zero_right h0)
            rw [← Ĩ, Units.inv_mul, ĝ] at Z; rw [Z, k2]; ring
        let ui i := Classical.choose (a6 i)
        have hui i := Classical.choose_spec (a6 i)
        obtain ⟨u_Q, c3⟩ := ž univ m (λ i _ j _ h9 ↦ X i j h9) ui
        let G2 := (univ : Ξ ((Φ W)ˣ)).filter (λ u : (Φ W)ˣ ↦ ∀ i : Ψ r, IsUnit ((q : Φ W) + ((h i : Φ W) - h i₀) * (u : Φ W)))
        have m6 : G2.card = G_W := ἡ v m3 h i₀
        let A := ZMod.chineseRemainder τ
        let combU (uW : (Φ W)ˣ) : (Φ (W * Q))ˣ := Units.map A.symm.toMonoidHom
          ⟨((uW : Φ W), (u_Q : Φ Q)), ((↑uW⁻¹ : Φ W), (↑u_Q⁻¹ : Φ Q)), by ext <;> simp, by ext <;> simp⟩
        have hcv uW : A (combU uW : Φ (W * Q)) = ((uW : Φ W), (u_Q : Φ Q)) := A.apply_symm_apply _
        have a0 : cnt2 d e = ∑ uW ∈ G2, ((Ioc (x / 2) x).filter (λ p : ℕ ↦ p.Prime ∧ (p : Φ (W * Q)) = combU uW)).card := by
          dsimp only [cnt2]; rw [← card_biUnion]
          · congr 1; ext p; simp only [đ, mem_biUnion, P, G2, ß, ĵ]
            refine ⟨λ ⟨⟨hpI, V⟩, hU, hdvd⟩ ↦ ?_, λ ⟨uW, huW, hpI, V, hmod⟩ ↦ ?_⟩
            · have b8 : p.Coprime W := V.coprime_iff_not_dvd.mpr λ g6 ↦ by
                have := α p (mem_primeFactors.mpr ⟨V, g6, v.ne_zero⟩); have := (mem_Ioc.mp hpI).1; omega
              have c7 := (ZMod.isUnit_iff_coprime p W).mpr b8
              refine ⟨c7.unit, λ i ↦ by rw [c7.unit_spec]; simpa [φ] using hU i, hpI, V, A.injective ?_⟩
              rw [map_natCast, hcv]; exact Prod.ext c7.unit_spec.symm ((c3 p).mpr λ i _ ↦ (hui i p).mp (hdvd i))
            · have Z := Ć A hmod; rw [map_natCast, hcv] at Z
              have a4 : (p : Φ W) = (uW : Φ W) := Ć Prod.fst Z
              exact ⟨⟨hpI, V⟩, λ i ↦ by simpa [φ, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, a4] using huW i,
                λ i ↦ (hui i p).mpr ((c3 p).mp (Ć Prod.snd Z) i (ß i))⟩
          · intro u₁ _ u₂ _ a2; rw [Function.onFun, disjoint_left]; intro p h1 Z
            have h3 := Ć A ((Ë h1).2.2.symm.trans (Ë Z).2.2)
            rw [hcv, hcv] at h3; exact a2 (Units.ext (Ć Prod.fst h3))
        rw [a0, Nat.cast_sum, show ((G_W : ℝ) / W.totient) * P.card / ((L d e).totient : ℝ) =
          ∑ _uW ∈ G2, (P.card : ℝ) / (W * Q).totient by
            rw [sum_const, m6, Ĝ, totient_mul τ]; dsimp only [L, Q, m]; push_cast; ring, ← ĕ]
        have c1 : (G2.card : ℝ) ≤ W := by exact_mod_cast ((card_le_univ G2).trans_eq (ZMod.card_units_eq_totient W)).trans (totient_le W)
        refine (ì _ _).trans ((ç λ uW _ ↦
          le_min (ν _ H U (combU uW))
            (ű g2 (Nat.mul_pos υ ω) ((Í H).2.trans S) (combU uW))).trans ?_)
        rw [ĥ, Ĝ]; exact Û c1 (b2 _ H U)
      · rw [if_neg hcross, if_neg hcross, sub_zero]
        have h0 : cnt2 d e = 0 := card_eq_zero.mpr (filter_eq_empty_iff.mpr λ p hp ⟨_, hdvd⟩ ↦ by
          dsimp only [cp] at hcross; push Not at hcross; obtain ⟨i, j, h9, c9⟩ := hcross
          have k3 : ∀ k, φ p k = ((q : ℤ) - (h i₀ : ℤ) * p) + (h k : ℤ) * p := λ k ↦ by dsimp only [φ]; ring
          exact c9 (ő o η (Ë hp).2 (κ.trans (mem_Ioc.mp (Ë hp).1).1)
            h γ y ψ.2.2.1 ψ.2.2.2 ψ.1 h9
            (k3 i ▸ (Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_left _ _)).trans (hdvd i))
            (k3 j ▸ (Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_right _ _)).trans (hdvd j))))
        rw [h0, ę, abs_zero]
    set N := (D ×ˢ D).filter (λ C ↦ cp C.1 C.2)
    set Qs := (Icc 1 (R ^ 2)).filter (λ Q ↦ Squarefree Q ∧ Q.Coprime K)
    have G : ∀ C ∈ N, L C.1 C.2 ∈ Qs := λ C O ↦ by
      obtain ⟨g5, k5⟩ := Ë O; obtain ⟨h1, Z⟩ := Ï g5
      obtain ⟨_, m5, f8, f7, J, _⟩ := Ř t (c _ h1) (c _ Z) k5
      exact Ì ⟨Î ⟨m5, f8⟩, f7, J⟩
    have χ : ∀ Q ∈ Qs, 0 ≤ E (W * Q) := λ Q hQ ↦ by
      obtain ⟨b0, _, J⟩ := Ë hQ
      exact b2 _ (Î ⟨Nat.mul_pos υ (Í b0).1, (Nat.mul_le_mul_left W (Í b0).2).trans ε⟩)
        (δ.mul_left (J.coprime_dvd_right β))
    have c6 : |(∑ p ∈ P, ł h T W D l p ((q : ℤ) - (h i₀ : ℤ) * p)) - ((G_W : ℝ) / W.totient) * P.card * Q2 i₀| ≤
        (W : ℝ) * Λ ^ 2 * ∑ C ∈ N, E (W * L C.1 C.2) := by
      rw [a5, show ((G_W : ℝ) / W.totient) * P.card * Q2 i₀ =
        ∑ d ∈ D1, ∑ e ∈ D1, l d * l e * (if cp d e then ((G_W : ℝ) / W.totient) * P.card / ((L d e).totient : ℝ) else 0) by
          dsimp only [Q2, D1, cp, L]; simp_rw [mul_sum]; refine á rfl λ _ _ ↦ á rfl λ _ _ ↦ by split_ifs <;> ring,
        ← ĕ]
      have h6 : |∑ d ∈ D1, ((∑ e ∈ D1, l d * l e * (cnt2 d e : ℝ)) -
          ∑ e ∈ D1, l d * l e * (if cp d e then ((G_W : ℝ) / W.totient) * P.card / ((L d e).totient : ℝ) else 0))| ≤
          ∑ d ∈ D1, ∑ e ∈ D1, if cp d e then (W : ℝ) * Λ ^ 2 * E (W * L d e) else 0 :=
        (ì _ _).trans (ç λ d Y ↦ by
          rw [← ĕ]; refine (ì _ _).trans (ç λ e he ↦ ?_)
          rw [← mul_sub, Ħ]
          have f0 : |l d * l e| ≤ Λ ^ 2 := by rw [Ħ, sq]; exact é (ξ d (Ë Y).1) (ξ e (Ë he).1) (ï _) ζ
          have h1 := Ü (a8 d Y e he) (ï (l d * l e))
          split_ifs at h1 ⊢ with k5
          · have := Û f0 (ä (Á W) (χ _ (G (d, e) (Ì ⟨Ð ⟨(Ë Y).1, (Ë he).1⟩, k5⟩))))
            linarith
          · simpa using h1)
      refine h6.trans ?_; rw [← sum_product', ← Ĕ, Ē]
      exact Ú (λ C O ↦ by rw [đ, mem_product] at O ⊢; exact ⟨⟨(Ë O.1.1).1, (Ë O.1.2).1⟩, O.2⟩)
        (λ C O _ ↦ ä (by positivity) (χ _ (G C O)))
    have b9 : ∑ C ∈ N, E (W * L C.1 C.2) ≤ ∑ Q ∈ Qs, ((3 * (r : ℝ)) ^ Q.primeFactors.card) * E (W * Q) := by
      rw [← sum_fiberwise_of_maps_to G]
      refine ç λ Q hQ ↦ ?_
      rw [á rfl λ C O ↦ by rw [(Ë O).2], ĥ, Ĝ]
      have f2 : N.filter (λ C ↦ L C.1 C.2 = Q) = (D ×ˢ D).filter (λ C ↦ cp C.1 C.2 ∧ L C.1 C.2 = Q) := by ext C; simp [N, mem_filter, and_assoc]
      exact Û (by rw [f2]; exact_mod_cast Ἒ D (λ d Y ↦ (c d Y).2.1) Q (Ë hQ).2.1) (χ Q hQ)
    refine c6.trans (Ü (b9.trans ?_) (ä (Á W) (í Λ)))
    rw [← sqrt_sq (å λ Q hQ ↦ ä (by positivity) (χ Q hQ))]
    refine sqrt_le_sqrt ?_
    rw [á rfl λ Q hQ ↦ show ((3 * (r : ℝ)) ^ Q.primeFactors.card) * E (W * Q) =
      (((3 * (r : ℝ)) ^ Q.primeFactors.card) * √(E (W * Q))) * √(E (W * Q)) by rw [mul_assoc, mul_self_sqrt (χ Q hQ)]]
    refine (sum_mul_sq_le_sq_mul_sq Qs _ _).trans (é ?_ ?_ (å λ _ _ ↦ í _) (by positivity))
    · refine (ç λ Q hQ ↦ ?_).trans ((mul_sum _ _ _).symm.trans_le (Ü (ſ o) (by positivity)))
      have τ : W.Coprime Q := ((Ë hQ).2.2.coprime_dvd_right t).symm
      rw [mul_pow, sq_sqrt (χ Q hQ), ← pow_mul, mul_comm Q.primeFactors.card 2, pow_mul, show (3 * (r : ℝ)) ^ 2 = 9 * (r : ℝ) ^ 2 by ring]
      have f9 : E (W * Q) ≤ (2 * (x : ℝ) / W.totient) / Q.totient := (min_le_right _ _).trans_eq (by rw [totient_mul τ]; push_cast; ring)
      linarith [Ü f9 (by positivity : 0 ≤ (9 * (r : ℝ) ^ 2) ^ Q.primeFactors.card),
        show (9 * (r : ℝ) ^ 2) ^ Q.primeFactors.card * ((2 * (x : ℝ) / W.totient) / Q.totient) = (2 * (x : ℝ) / W.totient) * ((9 * (r : ℝ) ^ 2) ^ Q.primeFactors.card / Q.totient) by ring]
    · refine (ç λ Q hQ ↦ by rw [sq_sqrt (χ Q hQ)]; exact min_le_left _ _).trans
        ((sum_image λ a _ b _ h ↦ Nat.eq_of_mul_eq_mul_left υ h).symm.trans_le
          (Ú (λ m hm ↦ by
            obtain ⟨Q, hQ, rfl⟩ := mem_image.mp hm; obtain ⟨b0, _, J⟩ := Ë hQ
            exact Ì ⟨Î ⟨Nat.mul_pos υ (Í b0).1, (Nat.mul_le_mul_left W (Í b0).2).trans ε⟩,
              δ.mul_left (J.coprime_dvd_right β)⟩)
            λ m hm _ ↦ b1 m (Ë hm).1 (Ë hm).2))
lemma Ŗ {s c : ℝ} (hs : 10 ^ 6 ≤ s) {a b : ℕ} (hc : c ≤ 10 ^ 6) (hab : a + 1 ≤ b) :
    c * s ^ a ≤ s ^ b :=
  (Û (hc.trans hs) (by positivity)).trans
    ((pow_succ' s a).symm ▸ pow_le_pow_right₀ (by linarith) hab)
lemma spow' {s : ℝ} (hs : 10 ^ 6 ≤ s) {a b : ℕ} (hab : a ≤ b) : s ^ a ≤ s ^ b :=
  pow_le_pow_right₀ (by linarith) hab
lemma ŝ {s : ℝ} (a : 10 ^ 6 ≤ s) {b : ℕ} (c : 1 ≤ b) : s ≤ s ^ b := by
  simpa using spow' a c
lemma Ţ {t : ℝ} (b : 0 ≤ t) (a : t ≤ 1 / 2) : exp (-2 * t) ≤ 1 - t := by
  have c : 1 ≤ (1 - t) * exp (2 * t) :=
    (by nlinarith : (1 : ℝ) ≤ (1 - t) * (1 + 2 * t)).trans
      (Ü (by linarith [ó (2 * t)]) (by linarith))
  rw [show -2 * t = -(2 * t) by ring, exp_neg, inv_le_iff_one_le_mul₀' (ā _)]; linarith
lemma Ź (N : ℕ) (a : 1 ≤ N) : ∏ k ∈ Icc 2 N, (1 - (1 : ℝ) / k) = 1 / N := by
  induction N with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le (zero_le m) with rfl | hm
    · simp
    · rw [show Icc 2 (m + 1) = insert (m + 1) (Icc 2 m) by ext k; simp; omega, prod_insert (by simp), ih hm]
      have : (0 : ℝ) < m := by exact_mod_cast hm
      push_cast; field_simp; ring
lemma Ū {W b : ℕ} (c : 1 ≤ W) (d : 1 ≤ b)
    (a : ∀ s ∈ W.primeFactors, s ≤ b) : 1 / (b : ℝ) ≤ (W.totient : ℝ) / W := by
  have e : (0 : ℝ) < W := by exact_mod_cast c
  have f : (W.totient : ℝ) / W = ∏ p ∈ W.primeFactors, (1 - (1 : ℝ) / p) := by
    have l := Ć (λ q : ℚ ↦ (q : ℝ)) (Nat.totient_eq_mul_prod_factors W)
    push_cast at l; rw [l, mul_div_cancel_left₀ _ e.ne']
    exact â rfl λ _ _ ↦ by rw [Į]
  rw [f, ← Ź b d, ← prod_sdiff (λ p h ↦ Î ⟨(ϱ h).two_le, a p h⟩ : W.primeFactors ⊆ Icc 2 b)]
  have j : ∀ k : ℕ, 2 ≤ k → 0 ≤ 1 - (1 : ℝ) / k ∧ 1 - (1 : ℝ) / k ≤ 1 := λ k g ↦ by
    have : (2 : ℝ) ≤ k := by exact_mod_cast g
    exact ⟨by rw [sub_nonneg, ø (by linarith)]; linarith, by linarith [show (0 : ℝ) ≤ 1 / k by positivity]⟩
  exact mul_le_of_le_one_left (æ λ p h ↦ (j p (ϱ h).two_le).1)
    (prod_le_one (λ k g ↦ (j k (Í (mem_sdiff.mp g).1).1).1) (λ k g ↦ (j k (Í (mem_sdiff.mp g).1).1).2))
lemma ō {N : ℕ} {L U : ℝ} (a : U = log L) (b : (N : ℝ) + 3 ≤ exp L) :
    ∑ p ∈ ϑ N, (1 : ℝ) / p ≤ 4 * U + 10 := by
  have e := (ţ N).2
  have c : log ((N + 3 : ℕ) : ℝ) ≤ L := by push_cast; exact (log_le_iff_le_exp (by positivity)).mpr b
  have d : log (log ((N + 3 : ℕ) : ℝ)) ≤ U := a ▸ ñ (log_pos (by exact_mod_cast (by omega : 1 < N + 3))) c
  linarith
lemma Ŷ {W B a : ℕ} {U : ℝ} (j : 2 ≤ a) (e : 10 ≤ U) (c : log (a : ℝ) ≤ U)
    (b : Squarefree W) (d : ∀ s ∈ W.primeFactors, s ≤ a) (g : B = 1 ∨ B.Prime) :
    1 + ∑ p ∈ (W * B).primeFactors, log (p : ℝ) / ((p : ℝ) - 1) ≤ 4 * U ^ 2 + 2 := by
  have u : B ≠ 0 := by rcases g with rfl | hBp; exact one_ne_zero; exact hBp.ne_zero
  let f : ℕ → ℝ := λ p ↦ log (p : ℝ) / ((p : ℝ) - 1)
  have m : ∀ p : ℕ, p.Prime → 0 ≤ f p := λ p l ↦ by
    have : (2 : ℝ) ≤ p := by exact_mod_cast l.two_le
    exact ã (ò (by linarith)) (by linarith)
  have k : (W * B).primeFactors ⊆ ϑ a ∪ B.primeFactors := λ p l ↦ by
    rw [Nat.primeFactors_mul b.ne_zero u, mem_union] at l; rw [mem_union]
    exact l.imp (λ v ↦ Ö ⟨d p v, ϱ v⟩) id
  have n : ∑ p ∈ (W * B).primeFactors, f p ≤ (∑ p ∈ ϑ a, f p) + ∑ p ∈ B.primeFactors, f p := by
    have w := Ú k (f := f) λ p l _ ↦
      (mem_union.mp l).elim (λ h ↦ m p (Õ h).2) (λ h ↦ m p (ϱ h))
    have z := sum_union_inter (s₁ := ϑ a) (s₂ := B.primeFactors) (f := f)
    linarith [sum_nonneg (s := ϑ a ∩ B.primeFactors) (f := f) λ p l ↦ m p (Õ (mem_inter.mp l).1).2]
  have q : ∑ p ∈ B.primeFactors, f p ≤ 1 := by
    rcases g with rfl | hBp
    · simp
    · rw [hBp.primeFactors, sum_singleton]; have : (2 : ℝ) ≤ B := by exact_mod_cast hBp.two_le
      dsimp only [f]; rw [ø (by linarith)]; exact log_le_sub_one_of_pos (by linarith)
  have o : ∑ p ∈ ϑ a, f p ≤ 6 * (2 * U + 1) := by
    have r : ∀ p ∈ ϑ a, f p ≤ 2 * (log (p : ℝ) / p) := λ p l ↦ by
      have x : (2 : ℝ) ≤ p := by exact_mod_cast (Õ l).2.two_le
      dsimp only [f]; rw [mul_div_assoc', ô (by linarith) (by linarith)]
      nlinarith [ò (by linarith : (1 : ℝ) ≤ p)]
    have t : (Nat.log 2 a : ℝ) ≤ 2 * U := by
      have w : (Nat.log 2 a : ℝ) * log 2 ≤ log (a : ℝ) := by
        rw [← log_pow]; exact ñ (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 (by omega))
      nlinarith only [w, c, log_two_gt_d9]
    have y := (ç r).trans_eq (mul_sum _ _ _).symm
    linarith [(ţ a).1]
  nlinarith
lemma Ἓ {r W f : ℕ} {L U : ℝ} (d : 16 ≤ r) (g : U = log L) (b : (f : ℝ) + 3 ≤ exp L)
    (a : Squarefree W) (c : ∀ s ∈ W.primeFactors, s ≤ f)
    (h : Ψ r → ℕ) (e : ∀ i, (h i).Prime ∧ r < h i ∧ h i ≤ 2 * r ^ 2) :
    let G_W := ∏ s ∈ W.primeFactors, (s - (univ.image (λ i ↦ (h i : Φ s))).card)
    exp (-3 * (r : ℝ) ^ 2 - 2 * (r : ℝ) * (4 * U + 10)) ≤ (G_W : ℝ) / W := by
  intro G_W
  let ω : ℕ → ℕ := λ s ↦ (univ.image (λ i ↦ (h i : Φ s))).card
  have m : ∀ s, ω s ≤ r := λ s ↦ card_image_le.trans (by simp)
  have w : (G_W : ℝ) / W = ∏ s ∈ W.primeFactors, ((s - ω s : ℕ) : ℝ) / s := by
    dsimp only [G_W, ω]; conv_lhs => arg 2; rw [← ϵ a]
    rw [Ė, Ė, Ĭ]
  rw [w, ← prod_filter_mul_prod_filter_not W.primeFactors (λ s ↦ s ≤ 2 * r ^ 2)]
  set z := W.primeFactors.filter (λ s ↦ s ≤ 2 * r ^ 2)
  set ζ := W.primeFactors.filter (λ s ↦ ¬ s ≤ 2 * r ^ 2)
  have o : ∀ s ∈ W.primeFactors, ω s < s := λ s k ↦ by
    have n := ϱ k; have : NeZero s := ⟨n.ne_zero⟩
    by_cases hsr : s ≤ r
    · have ρ : (0 : Φ s) ∉ univ.image (λ i ↦ (h i : Φ s)) := by
        rw [mem_image]; rintro ⟨i, _, ι⟩
        have := ((e i).1.eq_one_or_self_of_dvd s ((ZMod.natCast_eq_zero_iff (h i) s).mp ι)).resolve_left n.ne_one
        have := (e i).2.1; omega
      have δ := card_le_card (s := univ.image (λ i ↦ (h i : Φ s))) (t := (univ : Ξ (Φ s)).erase 0)
        λ x ν ↦ Ò ⟨λ σ ↦ ρ (σ ▸ ν), ß x⟩
      rw [card_erase_of_mem (ß _), Ě, ZMod.card s] at δ; have := n.pos; exact lt_of_le_of_lt δ (by omega)
    · have := m s; omega
  have p : exp (-3 * (r : ℝ) ^ 2) ≤ ∏ s ∈ z, ((s - ω s : ℕ) : ℝ) / s := by
    have ξ : ∏ s ∈ z, (1 : ℝ) / s ≤ ∏ s ∈ z, ((s - ω s : ℕ) : ℝ) / s :=
      è (λ _ _ ↦ by positivity) λ s k ↦
        Ý (by exact_mod_cast (by have := o s (Ë k).1; omega : 1 ≤ s - ω s)) (Á s)
    have l : ∏ s ∈ z, (s : ℝ) ≤ (4 : ℝ) ^ (2 * r ^ 2) := by
      have q : z ⊆ ϑ (2 * r ^ 2) := λ s k ↦
        Ö ⟨(Ë k).2, ϱ (Ë k).1⟩
      have γ := Â (prod_pos λ s k ↦ (Õ k).2.pos) (ú _ _ id q)
      exact (show ∏ s ∈ z, (s : ℝ) ≤ ∏ s ∈ ϑ (2 * r ^ 2), (s : ℝ) by rw [← Ė, ← Ė]; exact_mod_cast γ).trans (ŷ (2 * r ^ 2))
    have y : (4 : ℝ) ^ (2 * r ^ 2) ≤ exp (3 * (r : ℝ) ^ 2) := by
      have θ : log (4 : ℝ) ≤ 3 / 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; push_cast; linarith [Ď]
      rw [← ķ, rpow_def_of_pos (by norm_num : (0 : ℝ) < 4), ĩ]
      exact ð (by push_cast; nlinarith [í (r : ℝ)])
    refine le_trans ?_ ξ
    rw [Ĭ, Ĥ, show -3 * (r : ℝ) ^ 2 = -(3 * (r : ℝ) ^ 2) by ring, exp_neg, Į,
      inv_le_inv₀ (ā _) (prod_pos λ s k ↦ by exact_mod_cast (ϱ (Ë k).1).pos)]
    exact l.trans y
  have ε : exp (-2 * (r : ℝ) * (4 * U + 10)) ≤ ∏ s ∈ ζ, ((s - ω s : ℕ) : ℝ) / s := by
    have η : ∀ s ∈ ζ, exp (-2 * ((r : ℝ) / s)) ≤ ((s - ω s : ℕ) : ℝ) / s := λ s k ↦ by
      have n := ϱ (Ë k).1
      have u : 2 * r ^ 2 < s := by have := (Ë k).2; omega
      have j : (0 : ℝ) < s := by exact_mod_cast n.pos
      have β : 1 - (r : ℝ) / s ≤ ((s - ω s : ℕ) : ℝ) / s := by
        rw [cast_sub (o s (Ë k).1).le, sub_div, div_self j.ne']
        linarith [Ý (by exact_mod_cast m s : (ω s : ℝ) ≤ r) j.le]
      have v : (r : ℝ) / s ≤ 1 / 2 := by
        rw [ö j]; have : 2 * (r : ℝ) ^ 2 ≤ s := by exact_mod_cast u.le
        have : (16 : ℝ) ≤ r := (by exact_mod_cast d); nlinarith
      exact (Ţ (by positivity) v).trans β
    have κ : ∑ s ∈ ζ, (1 : ℝ) / s ≤ 4 * U + 10 :=
      (Ú (λ s k ↦ Ö ⟨c s (Ë k).1, ϱ (Ë k).1⟩)
        λ _ _ _ ↦ by positivity).trans (ō g b)
    refine (ð (show -2 * (r : ℝ) * (4 * U + 10) ≤ -2 * (r : ℝ) * ∑ s ∈ ζ, (1 : ℝ) / s by nlinarith [Nat.cast_nonneg (α := ℝ) r])).trans ?_
    rw [Ē, exp_sum]; exact è (λ _ _ ↦ (ā _).le) λ s k ↦ by
      rw [show -2 * (r : ℝ) * ((1 : ℝ) / s) = -2 * ((r : ℝ) / s) by ring]; exact η s k
  rw [show -3 * (r : ℝ) ^ 2 - 2 * (r : ℝ) * (4 * U + 10) = (-3 * (r : ℝ) ^ 2) + (-2 * (r : ℝ) * (4 * U + 10)) by ring, ı]
  exact é p ε (ā _).le (æ λ _ _ ↦ by positivity)
lemma Ἃ {r K x R : ℕ} {c L U : ℝ} {g : ℝ → ℝ}
    (δ : 6 ≤ x) (e : ∀ p : ℕ, p.Prime → p ≤ x → p ∣ K)
    (z : 0 < c) (o : R = ⌊exp ((r : ℝ) * c)⌋₊) (j : (r : ℝ) * c = L / 10)
    (s : U = log L) (β : 1000 ≤ L) (v : (R : ℝ) + 3 ≤ exp L)
    (γ : 1 + ∑ p ∈ K.primeFactors, log (p : ℝ) / ((p : ℝ) - 1) ≤ 4 * U ^ 2 + 2)
    (α : 16 * U ^ 2 + 8 ≤ L / 2) (l : ∀ u, 0 ≤ g u ∧ g u ≤ 1) :
    let D := Ŀ (Ψ r) K R
    let y : (Ψ r → ℕ) → ℝ := λ d ↦ ∏ i, g (log (d i) / c)
    let lam : (Ψ r → ℕ) → ℝ := λ d ↦
      (Θ (∏ i, d i) : ℝ) * (∏ i, d i : ℕ) *
        ∑ w ∈ D.filter (λ w ↦ ∀ i, d i ∣ w i), y w / (∏ i, w i).totient
    let V := 4 * U + 10
    (∀ d ∈ D, |lam d| ≤ exp (2 * V + (r : ℝ) * U)) ∧
    ∑ d ∈ D, |lam d| ≤ (R : ℝ) * exp (2 * V + 2 * (r : ℝ) * U) := by
  intro D y lam V
  set ε := (Icc 1 R).filter (λ n ↦ Squarefree n ∧ n.Coprime K)
  set θ := ∑ n ∈ ε, (1 : ℝ) / n.totient
  have η : θ ≤ L := by
    let χ : ℝ := (r : ℝ) + 1
    let ζ : ℝ → ℝ := Set.indicator (Set.Ico (0 : ℝ) χ) (λ _ ↦ (1 : ℝ))
    have ξ : 0 < χ := by positivity
    have υ : ∀ u, 0 ≤ ζ u ∧ ζ u ≤ 1 := λ u ↦ by dsimp only [ζ, Set.indicator]; split_ifs <;> norm_num
    have A : Ĉ ζ (Č 0) := λ a ha b hb a3 ↦ by
      dsimp only [ζ, Set.indicator, Set.mem_Ico]; by_cases h : b < χ
      · rw [if_pos ⟨hb, h⟩, if_pos ⟨ha, a3.trans_lt h⟩]
      · rw [if_neg λ h' ↦ h h'.2]; split_ifs <;> norm_num
    have ω : ∀ u, u < 0 ∨ χ ≤ u → ζ u = 0 := λ u hu ↦ by
      dsimp only [ζ, Set.indicator, Set.mem_Ico]; rw [if_neg]; rintro ⟨_, _⟩; rcases hu with _ | _ <;> linarith
    have h0 : ∫ u : ℝ, ζ u = χ := by
      dsimp only [ζ]; rw [MeasureTheory.integral_indicator measurableSet_Ico, MeasureTheory.setIntegral_const,
        Ķ, Ğ, Real.volume_real_Ico_of_le ξ.le, sub_zero]
    have a2 := (ť (by omega) z ξ e (h := ζ)
      (measurable_const.indicator measurableSet_Ico) υ A ω).2 0
    simp only [į, Ġ, Ę, Ğ, ĝ, h0] at a2
    have h8 : ε ⊆ (Icc 1 ⌊exp (χ * c)⌋₊).filter (λ n ↦ Squarefree n ∧ n.Coprime K) := λ n hn ↦ by
      obtain ⟨ψ, h2⟩ := Ë hn
      exact Ì ⟨Î ⟨(Í ψ).1, (Í ψ).2.trans
        (o ▸ Nat.floor_mono (ð (by dsimp only [χ]; nlinarith)))⟩, h2⟩
    have h7 : θ ≤ ∑ n ∈ (Icc 1 ⌊exp (χ * c)⌋₊).filter (λ n ↦ Squarefree n ∧ n.Coprime K), ζ (log n / c) / n.totient := by
      dsimp only [θ]
      rw [á rfl λ (n : ℕ) hn ↦ show (1 : ℝ) / n.totient = ζ (log n / c) / n.totient by
        have ψ := Í (Ë hn).1
        have O : log (n : ℝ) / c < χ := by
          have : log (n : ℝ) / c ≤ r := (ö z).mpr ((log_le_iff_le_exp (by exact_mod_cast ψ.1)).mpr
            ((by exact_mod_cast ψ.2 : (n : ℝ) ≤ R).trans (o ▸ ď (exp_nonneg _))))
          dsimp only [χ]; linarith
        dsimp only [ζ, Set.indicator, Set.mem_Ico]; rw [if_pos ⟨ã (ò (by exact_mod_cast ψ.1)) z.le, O⟩]]
      exact Ú h8 λ _ _ _ ↦ ã (υ _).1 (Á _)
    have a4 : (K.totient : ℝ) / K ≤ 1 := by
      by_cases hK0 : K = 0; · simp [hK0]
      · rw [ø (by exact_mod_cast ϰ hK0)]; exact_mod_cast totient_le K
    have a5 : 1 + 2 / (x : ℝ) ≤ 2 := by
      have : (2 : ℝ) / x ≤ 1 := (ø (by exact_mod_cast (by omega : 0 < x))).mpr (by exact_mod_cast (by omega : 2 ≤ x))
      linarith
    have k3 : c * χ ≤ L / 5 := by
      have k7 : (1 : ℝ) ≤ r := by
        by_contra O; push Not at O
        have k8 : r = 0 := Nat.lt_one_iff.mp (by exact_mod_cast O)
        rw [k8] at j; simp at j; linarith
      have : c ≤ L / 10 := by linarith [le_mul_of_one_le_left z.le k7]
      dsimp only [χ]; nlinarith
    have a1 : (1 + 2 / (x : ℝ)) * ((K.totient : ℝ) / K) * c * χ ≤ L / 2 := by
      have ζ : ((K.totient : ℝ) / K) * (c * χ) ≤ L / 5 := by simpa using é a4 k3 (by positivity) (by positivity)
      have := é a5 ζ (by positivity) (by positivity); linarith
    linarith
  have φ : θ ^ r ≤ exp ((r : ℝ) * U) := by
    rw [İ, s, exp_log (by linarith)]
    exact ê (å λ _ _ ↦ by positivity) η r
  have σ : ∑ t ∈ Æ (λ _ : Ψ r ↦ ε), ∏ i : Ψ r, (1 : ℝ) / (t i).totient = θ ^ r := by
    rw [← prod_univ_sum (t := λ _ : Ψ r ↦ ε) (f := λ _ n ↦ (1 : ℝ) / n.totient), ģ, Ě, Ç]
  have κ : ∀ d ∈ D, |lam d| ≤ exp (2 * V + (r : ℝ) * U) := λ d hd ↦ by
    obtain ⟨ρ, G, _, ν⟩ := ļ hd
    set m := ∏ i, d i
    set F := D.filter (λ w ↦ ∀ i, d i ∣ w i)
    have k5 : |(Θ m : ℝ)| ≤ 1 := by rw [Γ G]; push_cast; simp
    have ι : 0 ≤ ∑ w ∈ F, y w / (∏ i, w i).totient := å λ _ _ ↦ ã (æ λ _ _ ↦ (l _).1) (Á _)
    have N : (m : ℝ) / m.totient ≤ exp (2 * V) := by
      have τ : 0 < m := prod_pos λ i _ ↦ ρ i
      have Z : (m : ℝ) / m.totient = ∏ p ∈ m.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
        have hq := Ć (λ q : ℚ ↦ (q : ℝ)) (Nat.totient_eq_mul_prod_factors m)
        push_cast at hq; rw [hq, div_mul_eq_div_div, div_self (by exact_mod_cast τ.ne'), Į, ← Ī]
        refine â rfl λ p S ↦ ?_
        have k0 : (2 : ℝ) ≤ p := by exact_mod_cast (ϱ S).two_le
        field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
      rw [Z]
      have C : m.primeFactors ⊆ ϑ R := λ p S ↦
        Ö ⟨(Â τ (ϖ S)).trans ν, ϱ S⟩
      have k9 : ∀ p ∈ m.primeFactors, (p : ℝ) / ((p : ℝ) - 1) ≤ exp (2 * ((1 : ℝ) / p)) := λ p S ↦ by
        have k0 : (2 : ℝ) ≤ p := by exact_mod_cast (ϱ S).two_le
        have ζ : (p : ℝ) / ((p : ℝ) - 1) ≤ 1 + 2 * ((1 : ℝ) / p) := by
          rw [ö (by linarith)]
          have : (2 : ℝ) / p ≤ 1 := (ø (by linarith)).mpr k0
          have : (1 + 2 * ((1 : ℝ) / p)) * ((p : ℝ) - 1) = p + 1 - 2 / p := by field_simp [show (p : ℝ) ≠ 0 by linarith]; ring
          linarith
        exact ζ.trans (by linarith [ó (2 * ((1 : ℝ) / p))])
      have k4 : ∑ p ∈ m.primeFactors, (1 : ℝ) / p ≤ V :=
        (Ú C λ _ _ _ ↦ by positivity).trans (ō s v)
      refine (è (λ p S ↦ by have : (2 : ℝ) ≤ p := (by exact_mod_cast (ϱ S).two_le); exact ã (by linarith) (by linarith)) k9).trans ?_
      rw [← exp_sum, ← Ē]; exact ð (by linarith)
    have J : ∑ w ∈ F, y w / (∏ i, w i).totient ≤ ((1 : ℝ) / m.totient) * θ ^ r := by
      have X : ∀ w ∈ F, y w / (∏ i, w i).totient ≤ ((1 : ℝ) / m.totient) * ∏ i : Ψ r, (1 : ℝ) / (w i / d i).totient := λ w hw ↦ by
        obtain ⟨W, E⟩ := Ë hw; obtain ⟨_, B, _, _⟩ := ļ W
        have Q : ∏ i, w i = m * ∏ i, (w i / d i) := by
          rw [← ī]; exact â rfl λ i _ ↦ (ë (E i)).symm
        have h9 := ϕ (Q ▸ B)
        rw [Q, totient_mul h9.1, ń Nat.totient totient_one (λ _ _ ↦ totient_mul) univ _ h9.2.2,
          ė, Ė, Ĭ, Ĥ, ← mul_div_mul_comm, ĝ]
        exact Ý (prod_le_one (λ _ _ ↦ (l _).1) (λ _ _ ↦ (l _).2)) (by positivity)
      have k1 : ĉ (λ (w : Ψ r → ℕ) i ↦ w i / d i) (F : Set (Ψ r → ℕ)) := λ w₁ h₁ w₂ h₂ k2 ↦ funext λ i ↦ by
        dsimp only at k2
        rw [← ë ((Ë (mem_coe.mp h₁)).2 i), ← ë ((Ë (mem_coe.mp h₂)).2 i), congrFun k2 i]
      have Y : F.image (λ w i ↦ w i / d i) ⊆ Æ (λ _ : Ψ r ↦ ε) := λ t ht ↦ by
        obtain ⟨w, hw, rfl⟩ := mem_image.mp ht; obtain ⟨W, E⟩ := Ë hw
        obtain ⟨h5, B, T, h6⟩ := ļ W
        exact Ê λ i ↦ Ì ⟨Î ⟨div_pos (Â (h5 i) (E i)) (ρ i),
          (À _ _).trans ((Â (prod_pos λ k _ ↦ h5 k) (à w (ß i))).trans h6)⟩,
          B.squarefree_of_dvd ((Ă (E i)).trans (à w (ß i))),
          T.coprime_dvd_left ((Ă (E i)).trans (à w (ß i)))⟩
      refine (ç X).trans ((mul_sum _ _ _).symm.trans_le ?_)
      rw [← σ, ← sum_image (f := λ t : Ψ r → ℕ ↦ ∏ i : Ψ r, (1 : ℝ) / (t i).totient) k1]
      exact Ü (Ú Y λ _ _ _ ↦ æ λ _ _ ↦ by positivity) (by positivity)
    dsimp only [lam]; rw [Ħ, Ħ, abs_of_nonneg (a := (m : ℝ)) (Á m), ÿ ι]
    have ζ := é ((Û k5 (Á m)).trans_eq (one_mul _)) J ι (Á _)
    rw [show (m : ℝ) * (((1 : ℝ) / m.totient) * θ ^ r) = ((m : ℝ) / m.totient) * θ ^ r by ring] at ζ
    exact ζ.trans ((é N φ (by positivity) (ā _).le).trans_eq (exp_add _ _).symm)
  have H : (D.card : ℝ) ≤ (R : ℝ) * exp ((r : ℝ) * U) := by
    have ζ : (D.card : ℝ) ≤ (R : ℝ) * ∑ d ∈ D, (1 : ℝ) / (∏ i, d i).totient := by
      rw [Ē, show (D.card : ℝ) = ∑ _d ∈ D, (1 : ℝ) by simp]
      refine ç λ d hd ↦ ?_
      obtain ⟨ρ, _, _, ν⟩ := ļ hd
      rw [mul_one_div, one_le_div (by exact_mod_cast ă (prod_pos λ i _ ↦ ρ i))]
      exact_mod_cast (totient_le _).trans ν
    have P : D ⊆ Æ (λ _ : Ψ r ↦ ε) := λ d hd ↦ by
      obtain ⟨ρ, G, h3, ν⟩ := ļ hd
      exact Ê λ i ↦ Ì ⟨Î ⟨ρ i,
        (Â (prod_pos λ k _ ↦ ρ k) (à d (ß i))).trans ν⟩,
        G.squarefree_of_dvd (à d (ß i)), h3.coprime_dvd_left (à d (ß i))⟩
    have M : ∑ d ∈ D, (1 : ℝ) / (∏ i, d i).totient ≤ θ ^ r := by
      rw [á rfl λ d hd ↦ show (1 : ℝ) / (∏ i, d i).totient = ∏ i : Ψ r, (1 : ℝ) / (d i).totient by
        rw [ń Nat.totient totient_one (λ _ _ ↦ totient_mul) univ d (ļ hd).2.1,
          Ė, Ĭ, prod_const_one], ← σ]
      exact Ú P λ _ _ _ ↦ æ λ _ _ ↦ by positivity
    exact ζ.trans (Ü (M.trans φ) (Á R))
  refine ⟨κ, ((ç κ).trans_eq (by rw [ĥ, Ĝ])).trans ?_⟩
  exact (Û H (ā _).le).trans_eq (by rw [Ĩ, ← ı]; congr 2; ring)
lemma ἅ (c b C a : ℝ) :
    ∀ᶠ x : ℕ in atTop,
      let X : ℝ := x; let L := log X; let U := log L; let s := L ^ (1 / 100 : ℝ)
      1000 ≤ L ∧ 10 ≤ U ∧ 1 ≤ log U ∧ U ≤ s ∧ 10 ^ 6 ≤ s ∧ 100 / c ≤ s ∧ 1000 / b ≤ s ∧ 100 * C ≤ s ∧ 10000 / a ≤ s := by
  have d : Tendsto (λ x : ℕ ↦ log (x : ℝ)) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have f := d.eventually (eventually_ge_atTop (1000 : ℝ))
  have e := (tendsto_log_atTop.comp d).eventually (eventually_ge_atTop (10 : ℝ))
  have j := (tendsto_log_atTop.comp (tendsto_log_atTop.comp d)).eventually (eventually_ge_atTop (1 : ℝ))
  have h : ∀ᶠ x : ℕ in atTop, log (log (x : ℝ)) ≤ (log (x : ℝ)) ^ (1 / 100 : ℝ) := by
    filter_upwards [d.eventually ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).bound one_pos), f, e] with x hbx hx1 hx2
    dsimp only [Function.comp] at hx2
    rwa [norm_eq_abs, norm_eq_abs, ĝ, ÿ (by linarith), ÿ (rpow_nonneg (by linarith) _)] at hbx
  have g := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).comp d).eventually
    (eventually_ge_atTop (max (10 ^ 6) (max (100 / c) (max (1000 / b) (max (100 * C) (10000 / a))))))
  filter_upwards [f, e, j, h, g] with x hx1 hx2 hx3 hx4 hx5
  simp only [max_le_iff] at hx5
  exact ⟨hx1, hx2, hx3, hx4, hx5.1, hx5.2.1, hx5.2.2.1, hx5.2.2.2.1, hx5.2.2.2.2⟩
lemma ἐ {r K j : ℕ} {c s U γ α : ℝ} {g : ℝ → ℝ}
    (θ : 16 ≤ r) (κ : 6 ≤ j) (h : ∀ p : ℕ, p.Prime → p ≤ j → p ∣ K)
    (o : 0 < c) (ι : 10 ≤ U) (η : U ≤ s) (d : 10 ^ 6 ≤ s)
    (β : (r : ℝ) ≤ s ^ 20) (x : (1 / 2 : ℝ) * s ^ 45 ≤ j)
    (ζ : 1 + ∑ p ∈ K.primeFactors, log (p : ℝ) / ((p : ℝ) - 1) ≤ 4 * U ^ 2 + 2)
    (q : s ^ 35 / 20 ≤ ((K.totient : ℝ) / K) * c)
    (k : Measurable g) (w : ∀ u, 0 ≤ g u ∧ g u ≤ 1)
    (l : Ĉ g (Č 0)) (e : ∀ u, u < 0 ∨ (r : ℝ) ^ (1 / 4 : ℝ) ≤ u → g u = 0)
    (y : γ = ∫ u : ℝ, (g u) ^ 2) (z : α = ∫ u : ℝ, g u)
    (t : 1 / (32 * s) ≤ γ) (v : 1 / s ≤ α)
    (ε : ∫ u : ℝ, u * (g u) ^ 2 ≤ (1 / 4 : ℝ) * γ)
    (δ : ∫ u : ℝ, u ^ 2 * (g u) ^ 2 ≤ (r : ℝ) ^ (1 / 2 : ℝ) * γ) :
    let U_1d := (Icc 1 ⌊exp ((r : ℝ) ^ (1 / 4 : ℝ) * c)⌋₊).filter (λ n ↦ Squarefree n ∧ n.Coprime K)
    let S2 := ∑ n ∈ U_1d, (g (log n / c)) ^ 2 / n.totient
    let S1 := ∑ n ∈ U_1d, g (log n / c) / n.totient
    let main2 := ((K.totient : ℝ) / K) * c * γ
    let main1 := ((K.totient : ℝ) / K) * c * α
    |S2 - main2| ≤ (1 / s ^ 20) * main2 ∧ |S1 - main1| ≤ (1 / s ^ 20) * main1 ∧
    1 ≤ S2 ∧ 0 < S1 ∧
    (∑ n ∈ U_1d, (log n / c) * (g (log n / c)) ^ 2 / n.totient) / S2 ≤ 1 / 3 ∧
    (∑ n ∈ U_1d, (log n / c) ^ 2 * (g (log n / c)) ^ 2 / n.totient) / S2 ≤ 2 * (r : ℝ) ^ (1 / 2 : ℝ) := by
  intro U_1d S2 S1 main2 main1
  have M : 0 < s := by linarith
  have D : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have φ : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  set χ : ℝ := (r : ℝ) ^ (1 / 4 : ℝ)
  have σ : 0 < χ := rpow_pos_of_pos D _
  have E : χ ≤ s ^ 5 :=
    (rpow_le_rpow D.le β (by norm_num)).trans_eq (by rw [← ķ, ← rpow_mul M.le]; norm_num)
  have ν : s ^ 34 / 640 ≤ main2 :=
    (show s ^ 34 / 640 = s ^ 35 / 20 * (1 / (32 * s)) by field_simp; ring).trans_le (é q t (by positivity) (by positivity))
  have ρ : s ^ 34 / 20 ≤ main1 :=
    (show s ^ 34 / 20 = s ^ 35 / 20 * (1 / s) by field_simp).trans_le (é q v (by positivity) (by positivity))
  have ξ : 0 < main2 := lt_of_lt_of_le (by positivity) ν
  have ψ : 0 < main1 := lt_of_lt_of_le (by positivity) ρ
  have h3 := ť (by omega) o σ h k w l e
  have O := ť (by omega) o σ h (k.pow_const 2)
    (λ u ↦ ⟨í _, by nlinarith [w u]⟩)
    (λ a ha b hb h8 ↦ ê (w _).1 (l ha hb h8) 2)
    (λ u hu ↦ by rw [e u hu]; norm_num)
  set J := 1 + ∑ p ∈ K.primeFactors, log (p : ℝ) / ((p : ℝ) - 1)
  have h9 : 0 ≤ J := by
    dsimp only [J]; linarith [sum_nonneg (s := K.primeFactors) (f := λ p : ℕ ↦ log (p : ℝ) / ((p : ℝ) - 1)) λ p hp ↦ by
      have : (2 : ℝ) ≤ p := by exact_mod_cast (ϱ hp).two_le
      exact ã (ò (by linarith)) (by linarith)]
  have V : 4 * J ≤ 20 * s ^ 2 := by nlinarith [ê (by linarith) η 2]
  have k5 : 2 / (j : ℝ) ≤ 1 / (2 * s ^ 20) := by
    rw [ô φ (by positivity)]; linarith [Ŗ d (by norm_num : (8 : ℝ) ≤ 10 ^ 6) (show 20 + 1 ≤ 45 by omega)]
  have υ : ∀ {S m : ℝ}, s ^ 34 / 640 ≤ m → m - 2 ≤ S → S ≤ (1 + 2 / (j : ℝ)) * m + 4 * J → |S - m| ≤ (1 / s ^ 20) * m := by
    intro S m hm C F
    have N : 0 < m := lt_of_lt_of_le (by positivity) hm
    have h0 : 20 * s ^ 2 ≤ (1 / (2 * s ^ 20)) * m := by
      refine le_trans ?_ (Ü hm (by positivity))
      rw [show (1 / (2 * s ^ 20)) * (s ^ 34 / 640) = s ^ 14 / 1280 by field_simp; ring]
      linarith [Ŗ d (by norm_num : (25600 : ℝ) ≤ 10 ^ 6) (show 2 + 1 ≤ 14 by omega)]
    have X := Û k5 N.le
    have k4 : (2 : ℝ) ≤ 20 * s ^ 2 := by nlinarith only [d]
    rw [abs_le]; constructor
    · linarith only [C, h0, k4, show (1 / s ^ 20) * m = 2 * ((1 / (2 * s ^ 20)) * m) by ring]
    · linarith only [F, V, h0, X, show (1 + 2 / (j : ℝ)) * m = m + (2 / (j : ℝ)) * m by ring,
        show (1 / (2 * s ^ 20)) * m + (1 / (2 * s ^ 20)) * m = (1 / s ^ 20) * m by ring]
  have ω : |S2 - main2| ≤ (1 / s ^ 20) * main2 := by
    have C := O.1; have F := O.2 0; simp only [į, Ġ, Ę, Ğ, ĝ, ← y] at C F
    exact υ ν C (by linarith [show (1 + 2 / (j : ℝ)) * ((K.totient : ℝ) / K) * c * γ = (1 + 2 / (j : ℝ)) * main2 by dsimp only [main2]; ring])
  have B : |S1 - main1| ≤ (1 / s ^ 20) * main1 := by
    have C := h3.1; have F := h3.2 0; simp only [į, Ġ, Ę, Ğ, ĝ, ← z] at C F
    exact υ (by linarith [ρ, show (0 : ℝ) ≤ s ^ 34 by positivity]) C
      (by linarith [show (1 + 2 / (j : ℝ)) * ((K.totient : ℝ) / K) * c * α = (1 + 2 / (j : ℝ)) * main1 by dsimp only [main1]; ring])
  have τ : 1 / s ^ 20 ≤ 1 / 10 := by
    rw [ô (by positivity) (by norm_num)]; linarith [ŝ d (show 1 ≤ 20 by omega)]
  have A : (9 / 10 : ℝ) * main2 ≤ S2 := by linarith [(abs_le.mp ω).1, Û τ ξ.le]
  have G : (1 : ℝ) ≤ S2 := by linarith [ŝ d (show 1 ≤ 34 by omega)]
  have H : 0 < S1 := by linarith [(abs_le.mp B).1, Û τ ψ.le]
  have P : (∑ n ∈ U_1d, (log n / c) * (g (log n / c)) ^ 2 / n.totient) / S2 ≤ 1 / 3 := by
    rw [ö (by linarith)]; have T := O.2 1; simp only [pow_one] at T; push_cast at T
    have k1 : 4 * χ * J ≤ 20 * s ^ 7 := by
      have := é E V (by positivity) (by positivity); linarith only [this, show 4 * χ * J = χ * (4 * J) by ring, show s ^ 5 * (20 * s ^ 2) = 20 * s ^ 7 by ring]
    have k3 : 1 + 2 * ((1 : ℝ) + 1) / j ≤ 11 / 10 := by
      have : 4 / (j : ℝ) ≤ 1 / 10 := by rw [ô φ (by norm_num)]; linarith only [x, d, ŝ d (show 1 ≤ 45 by omega)]
      linarith only [this]
    have Z : 0 ≤ ∫ u : ℝ, u * (g u) ^ 2 := MeasureTheory.integral_nonneg λ u ↦ by
      by_cases hu : u < 0; · simp [e u (Or.inl hu)]
      · push Not at hu; positivity
    have R : (1 + 2 * ((1 : ℝ) + 1) / j) * ((K.totient : ℝ) / K) * c * (∫ u : ℝ, u * (g u) ^ 2) ≤ (11 / 40 : ℝ) * main2 := by
      have h1 : ((K.totient : ℝ) / K) * c * (∫ u : ℝ, u * (g u) ^ 2) ≤ (1 / 4 : ℝ) * main2 := by
        have := Ü ε (by positivity : 0 ≤ ((K.totient : ℝ) / K) * c); dsimp only [main2]; linarith only [this]
      have := é k3 h1 (by positivity) (by norm_num)
      linarith only [this, show (1 + 2 * ((1 : ℝ) + 1) / j) * ((K.totient : ℝ) / K) * c * (∫ u : ℝ, u * (g u) ^ 2) =
        (1 + 2 * ((1 : ℝ) + 1) / j) * (((K.totient : ℝ) / K) * c * (∫ u : ℝ, u * (g u) ^ 2)) by ring]
    have Q : 20 * s ^ 7 ≤ (1 / 100 : ℝ) * main2 :=
      (by linarith only [Ŗ d (by norm_num : (2000 : ℝ) ≤ 10 ^ 6) (show 7 + 1 ≤ 33 by omega), Ŗ d (by norm_num : (640 : ℝ) ≤ 10 ^ 6) (show 33 + 1 ≤ 34 by omega)] : 20 * s ^ 7 ≤ (1 / 100 : ℝ) * (s ^ 34 / 640)).trans
        (Ü ν (by norm_num))
    linarith only [T, R, Q, k1, A, ξ]
  have L : (∑ n ∈ U_1d, (log n / c) ^ 2 * (g (log n / c)) ^ 2 / n.totient) / S2 ≤ 2 * (r : ℝ) ^ (1 / 2 : ℝ) := by
    rw [ö (by linarith)]; have Y := O.2 2; push_cast at Y
    have k0 : 4 * χ ^ 2 * J ≤ 20 * s ^ 12 := by
      have := é ((ê σ.le E 2).trans_eq (by ring) : χ ^ 2 ≤ s ^ 10) V (by positivity) (by positivity)
      linarith only [this, show 4 * χ ^ 2 * J = χ ^ 2 * (4 * J) by ring, show s ^ 10 * (20 * s ^ 2) = 20 * s ^ 12 by ring]
    have k2 : 1 + 2 * ((2 : ℝ) + 1) / j ≤ 3 / 2 := by
      have : 6 / (j : ℝ) ≤ 1 / 2 := by rw [ô φ (by norm_num)]; linarith only [x, d, ŝ d (show 1 ≤ 45 by omega)]
      linarith only [this]
    have W : (1 : ℝ) ≤ (r : ℝ) ^ (1 / 2 : ℝ) := one_le_rpow (by exact_mod_cast (by omega : 1 ≤ r)) (by norm_num)
    have R : (1 + 2 * ((2 : ℝ) + 1) / j) * ((K.totient : ℝ) / K) * c * (∫ u : ℝ, u ^ 2 * (g u) ^ 2) ≤ (3 / 2 : ℝ) * (r : ℝ) ^ (1 / 2 : ℝ) * main2 := by
      have h1 : ((K.totient : ℝ) / K) * c * (∫ u : ℝ, u ^ 2 * (g u) ^ 2) ≤ (r : ℝ) ^ (1 / 2 : ℝ) * main2 := by
        have := Ü δ (by positivity : 0 ≤ ((K.totient : ℝ) / K) * c); dsimp only [main2]; linarith only [this]
      have := é k2 h1 (ä (by positivity) (MeasureTheory.integral_nonneg λ _ ↦ by positivity)) (by norm_num)
      linarith only [this, show (1 + 2 * ((2 : ℝ) + 1) / j) * ((K.totient : ℝ) / K) * c * (∫ u : ℝ, u ^ 2 * (g u) ^ 2) =
        (1 + 2 * ((2 : ℝ) + 1) / j) * (((K.totient : ℝ) / K) * c * (∫ u : ℝ, u ^ 2 * (g u) ^ 2)) by ring]
    have Q : 20 * s ^ 12 ≤ (1 / 10 : ℝ) * (r : ℝ) ^ (1 / 2 : ℝ) * main2 := by
      have h1 : 20 * s ^ 12 ≤ (1 / 10 : ℝ) * (s ^ 34 / 640) := by
        linarith only [Ŗ d (by norm_num : (128000 : ℝ) ≤ 10 ^ 6) (show 12 + 1 ≤ 34 by omega)]
      have h2 := Û (Ü W (by norm_num : (0 : ℝ) ≤ 1 / 10)) ξ.le
      linarith only [h1, h2, ν]
    have h4 : (18 / 10 : ℝ) * (r : ℝ) ^ (1 / 2 : ℝ) * main2 ≤ 2 * (r : ℝ) ^ (1 / 2 : ℝ) * S2 := by
      have := Ü A (by positivity : 0 ≤ 2 * (r : ℝ) ^ (1 / 2 : ℝ))
      linarith only [this, show 2 * (r : ℝ) ^ (1 / 2 : ℝ) * ((9 / 10 : ℝ) * main2) = (18 / 10 : ℝ) * (r : ℝ) ^ (1 / 2 : ℝ) * main2 by ring]
    have h7 : 0 ≤ (r : ℝ) ^ (1 / 2 : ℝ) * main2 := by positivity
    linarith only [Y, R, Q, k0, h4, h7]
  exact ⟨ω, B, G, H, P, L⟩
lemma ἑ {r R W e : ℕ} {X L U y s w A q h a : ℝ}
    (p : 0 < L) (o : 0 < X) (g : X = exp L) (b : L = s ^ 100)
    (z : 10 ≤ U) (v : U ≤ s) (d : 10 ^ 6 ≤ s)
    (t : (r : ℝ) ≤ s ^ 20) (k : (R : ℝ) ≤ exp (L / 10)) (u : (W : ℝ) ≤ exp (2 * s ^ 45))
    (f : X ≤ y) (n : A = ((e : ℝ) / W) * w ^ r) (m : exp (-4 * s ^ 40) ≤ A)
    (c : 0 ≤ a) (j : a ≤ (R : ℝ) * exp (2 * (4 * U + 10) + 2 * (r : ℝ) * U))
    (l : |q - w ^ r| ≤ (1 / (8 * U ^ 4)) * w ^ r)
    (x : |h - ((e : ℝ) / W) * (2 * (⌊y⌋₊ : ℝ) + 1) * q| ≤ (W : ℝ) * a ^ 2) :
    ((R : ℝ) * exp (2 * (4 * U + 10) + (r : ℝ) * U)) ^ 2 ≤ X ^ (1 / 4 : ℝ) ∧
    |h - 2 * y * A| ≤ (1 / U ^ 4) * (2 * y * A) := by
  set V := 4 * U + 10
  have β : 0 < A := lt_of_lt_of_le (ā _) m
  have α : 0 < y := lt_of_lt_of_le o f
  have ω : V ≤ 5 * s := by dsimp only [V]; linarith
  have φ : (r : ℝ) * U ≤ s ^ 21 := by
    have := é t v (by linarith) (by positivity); linarith [show s ^ 20 * s = s ^ 21 by ring]
  constructor
  · rw [g, ← exp_mul]
    have ρ : (R : ℝ) * exp (2 * V + (r : ℝ) * U) ≤ exp (L / 10 + 2 * V + (r : ℝ) * U) :=
      (Û k (ā _).le).trans_eq (by rw [← ı]; congr 1; ring)
    refine (ê (by positivity) ρ 2).trans ((exp_nat_mul _ 2).symm.trans_le (ð ?_))
    rw [b]; linarith [Ŗ d (by norm_num : (500 : ℝ) ≤ 10 ^ 6) (show 99 + 1 ≤ 100 by omega),
      spow' d (show 21 ≤ 99 by omega), ŝ d (show 1 ≤ 99 by omega)]
  · set γ : ℝ := 2 * (⌊y⌋₊ : ℝ) + 1
    have θ : (W : ℝ) * a ^ 2 ≤ (1 / (4 * U ^ 4)) * (2 * y * A) := by
      have ι : (W : ℝ) * a ^ 2 ≤ exp (L / 4) := by
        have ν : a ^ 2 ≤ exp (2 * (L / 10 + 2 * V + 2 * (r : ℝ) * U)) :=
          (ê c (j.trans ((Û k (ā _).le).trans_eq
            (by rw [← ı]; congr 1; ring))) 2).trans_eq (exp_nat_mul _ 2).symm
        refine (é u ν (í _) (ā _).le).trans ((exp_add _ _).symm.trans_le (ð ?_))
        rw [b]; linarith [Ŗ d (by norm_num : (1000 : ℝ) ≤ 10 ^ 6) (show 45 + 1 ≤ 100 by omega),
          spow' d (show 21 ≤ 45 by omega), ŝ d (show 1 ≤ 45 by omega)]
      have σ : 4 * U ^ 4 ≤ exp (s ^ 40) := by
        have := ê (by linarith) v 4
        linarith [ó (s ^ 40), Ŗ d (by norm_num : (4 : ℝ) ≤ 10 ^ 6) (show 4 + 1 ≤ 40 by omega)]
      have η : exp (-s ^ 40) ≤ 1 / (4 * U ^ 4) := by rw [exp_neg, Į]; exact inv_anti₀ (by positivity) σ
      have κ : exp (L - 4 * s ^ 40) ≤ 2 * y * A := by
        have υ := é f m (ā _).le (by linarith)
        rw [g, ← ı, show L + -4 * s ^ 40 = L - 4 * s ^ 40 by ring] at υ; linarith [mul_pos α β]
      refine ι.trans (le_trans ?_ (é η κ (ā _).le (by positivity)))
      rw [← ı]; refine ð ?_; rw [b]
      linarith [Ŗ d (by norm_num : (100 : ℝ) ≤ 10 ^ 6) (show 40 + 1 ≤ 100 by omega)]
    have ζ : |((e : ℝ) / W) * γ * q - 2 * y * A| ≤ (3 / (4 * U ^ 4)) * (2 * y * A) := by
      have ξ : |γ - 2 * y| ≤ 2 := abs_le.mpr ⟨by dsimp only [γ]; linarith [Nat.lt_floor_add_one y], by dsimp only [γ]; linarith [ď α.le]⟩
      have τ : (2 : ℝ) ≤ (1 / (8 * U ^ 4)) * (2 * y) := by
        have B := ê (by linarith) v 4
        have υ : 8 * U ^ 4 ≤ y := by
          linarith [ó L, g, Ŗ d (by norm_num : (8 : ℝ) ≤ 10 ^ 6) (show 4 + 1 ≤ 100 by omega)]
        rw [show (1 / (8 * U ^ 4)) * (2 * y) = 2 * (y / (8 * U ^ 4)) by ring]
        linarith [(one_le_div (by positivity)).mpr υ]
      have δ : γ ≤ 2 * (2 * y) := by dsimp only [γ]; linarith [ď α.le, one_le_exp p.le]
      rw [show ((e : ℝ) / W) * γ * q - 2 * y * A = ((e : ℝ) / W) * γ * (q - w ^ r) + (γ - 2 * y) * A by rw [n]; ring]
      have ψ : |((e : ℝ) / W) * γ * (q - w ^ r)| ≤ (1 / (4 * U ^ 4)) * (2 * y * A) := by
        rw [Ħ, Ħ, ÿ (by positivity), ÿ (by positivity)]
        exact (é (Ü δ (by positivity)) l (ï _) (by positivity)).trans_eq (by rw [n]; ring)
      have χ : |(γ - 2 * y) * A| ≤ (1 / (8 * U ^ 4)) * (2 * y * A) := by
        rw [Ħ, ÿ β.le]; exact (Û (ξ.trans τ) β.le).trans_eq (by ring)
      have ε := Ā (((e : ℝ) / W) * γ * (q - w ^ r)) ((γ - 2 * y) * A)
      have C : (1 / (4 * U ^ 4) + 1 / (8 * U ^ 4)) * (2 * y * A) ≤ (3 / (4 * U ^ 4)) * (2 * y * A) :=
        Û (by field_simp; norm_num) (by positivity)
      linarith
    have ε := Ā (h - ((e : ℝ) / W) * γ * q) (((e : ℝ) / W) * γ * q - 2 * y * A)
    rw [Ĵ] at ε
    linarith [show (1 / (4 * U ^ 4)) * (2 * y * A) + (3 / (4 * U ^ 4)) * (2 * y * A) = (1 / U ^ 4) * (2 * y * A) by ring]
set_option maxHeartbeats 400000 in
lemma Ἀ {r W B p : ℕ}
    {m C l X L U s η γ α ρ θ h g A b d w q f : ℝ}
    (P : 16 ≤ r) (ζ : 1 ≤ W) (υ : (B : ℝ) ≠ 0)
    (β : ((W * B).totient : ℝ) / ((W * B : ℕ) : ℝ) = ((W.totient : ℝ) / W) * ((B.totient : ℝ) / B))
    (y : (1 / 2 : ℝ) ≤ (B.totient : ℝ) / B)
    (O : 0 < m) (R : 0 < C) (σ : 0 < l)
    (u : 0 < X) (ν : L = s ^ 100) (Q : 10 ≤ U) (F : U ≤ s)
    (o : 10 ^ 6 ≤ s) (D : 1000 / m ≤ s) (N : 100 * C ≤ s) (ω : 10000 / l ≤ s)
    (z : (r : ℝ) ≤ s ^ 20) (τ : (W : ℝ) ≤ exp (2 * s ^ 45))
    (κ : (1 / 10 : ℝ) * X / L ≤ b) (ξ : (r : ℝ) * η = L / 10)
    (δ : 0 < γ) (ε : l * (U / 10) * γ ≤ α ^ 2)
    (k : h = ((W * B).totient : ℝ) / ((W * B : ℕ) : ℝ) * η * α)
    (j : g = ((W * B).totient : ℝ) / ((W * B : ℕ) : ℝ) * η * γ)
    (c : 0 < h) (e : 0 < g) (ι : 0 < ρ) (x : 0 < θ)
    (H : |ρ - h| ≤ (1 / s ^ 20) * h)
    (G : |θ - g| ≤ (1 / s ^ 20) * g)
    (χ : A = ((p : ℝ) / W) * θ ^ r) (φ : exp (-4 * s ^ 40) ≤ A)
    (v : |d - (r : ℝ) * (θ ^ (r - 1) * ρ ^ 2)| ≤ (1 / (8 * U ^ 4)) * ((r : ℝ) * (θ ^ (r - 1) * ρ ^ 2)))
    (ψ : f ≤ 4 * U + 10) (J : 0 ≤ q) (K : q ≤ C * X * exp (-m * s ^ 50))
    (M : |w - ((p : ℝ) / W.totient) * b * d| ≤
      (r : ℝ) * W * (exp (2 * (4 * U + 10) + (r : ℝ) * U)) ^ 2 *
        √((2 * X / W.totient) * exp (18 * (r : ℝ) ^ 2 * f) * q)) :
    let M₂ := ((B.totient : ℝ) / B) * b * (L / 10) * (α ^ 2 / γ) * A
    |w - M₂| ≤ (1 / U ^ 4) * M₂ := by
  intro M₂
  set V := 4 * U + 10
  have h6 : 0 < s := by linarith
  have k8 : 0 < L := by rw [ν]; positivity
  have b8 : 0 < A := lt_of_lt_of_le (ā _) φ
  have b6 : 0 < b := lt_of_lt_of_le (by positivity) κ
  have k3 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have a4 : (W : ℝ) ≠ 0 := by exact_mod_cast (by omega : W ≠ 0)
  have k5 : (W.totient : ℝ) ≠ 0 := by exact_mod_cast (ă ζ).ne'
  have a0 : 0 < α ^ 2 := lt_of_lt_of_le (by positivity) ε
  have T : 0 < M₂ := by dsimp only [M₂]; have : (0 : ℝ) < (B.totient : ℝ) / B := lt_of_lt_of_le (by norm_num) y; positivity
  let S : ℝ := ((p : ℝ) / W.totient) * b * ((r : ℝ) * (θ ^ (r - 1) * ρ ^ 2))
  let Z : ℝ := ρ / h; let ρ₂ : ℝ := θ / g
  have h4 : S = M₂ * (Z ^ 2 / ρ₂) := by
    have k6 : θ ^ (r - 1) = θ ^ r / θ := (eq_div_iff x.ne').mpr (by rw [← pow_succ, show r - 1 + 1 = r by omega])
    dsimp only [S, M₂, Z, ρ₂]; rw [χ, k, j, β, ← ξ, k6]
    have k4 : ((W.totient : ℝ) / W * ((B.totient : ℝ) / B) * η * α) ≠ 0 := by rw [← β, ← k]; exact c.ne'
    have c4 : ((W.totient : ℝ) / W * ((B.totient : ℝ) / B) * η * γ) ≠ 0 := by rw [← β, ← j]; exact e.ne'
    have c7 : (B.totient : ℝ) ≠ 0 := λ h0 ↦ k4 (by simp [h0])
    have c0 : η ≠ 0 := λ h0 ↦ k4 (by simp [h0])
    have c1 : α ≠ 0 := λ h0 ↦ k4 (by simp [h0])
    field_simp [a4, k5, υ, c7, c0, c1, x.ne', δ.ne', k4, c4]
  have c9 : 1 / s ^ 20 ≤ 1 / 10 := by rw [ô (by positivity) (by norm_num)]; linarith [ŝ o (show 1 ≤ 20 by omega)]
  have a5 : |Z - 1| ≤ 1 / s ^ 20 := by dsimp only [Z]; rwa [div_sub_one c.ne', ħ, abs_of_pos c, ö c]
  have b9 : |ρ₂ - 1| ≤ 1 / s ^ 20 := by dsimp only [ρ₂]; rwa [div_sub_one e.ne', ħ, abs_of_pos e, ö e]
  have h7 : |Z ^ 2 / ρ₂ - 1| ≤ 1 / (4 * U ^ 4) := by
    have h9 : (1 / 2 : ℝ) ≤ ρ₂ := by linarith [(abs_le.mp b9).1]
    have b5 : Z ≤ 2 := by linarith [(abs_le.mp a5).2]
    have b4 : 0 ≤ Z := ã ι.le c.le
    have a9 : |Z ^ 2 - ρ₂| ≤ 4 / s ^ 20 := by
      rw [show Z ^ 2 - ρ₂ = (Z - 1) * (Z + 1) - (ρ₂ - 1) by ring]
      have h2 := abs_sub ((Z - 1) * (Z + 1)) (ρ₂ - 1)
      rw [Ħ, abs_of_nonneg (a := Z + 1) (by linarith)] at h2
      linarith [é a5 (by linarith : Z + 1 ≤ 3) (by linarith) (by positivity), show (1 / s ^ 20) * 3 + 1 / s ^ 20 = 4 / s ^ 20 by ring]
    have b0 : |Z ^ 2 / ρ₂ - 1| ≤ 8 / s ^ 20 := by
      rw [div_sub_one (by linarith), ħ, abs_of_pos (a := ρ₂) (by linarith)]
      exact (div_le_div₀ (by positivity) a9 (by norm_num) h9).trans_eq (by ring)
    refine b0.trans ?_
    rw [ô (by positivity) (by positivity)]
    linarith [ê (by linarith) F 4, Ŗ o (by norm_num : (32 : ℝ) ≤ 10 ^ 6) (show 4 + 1 ≤ 20 by omega)]
  have Y : |S - M₂| ≤ (1 / (4 * U ^ 4)) * M₂ := by
    rw [h4, show M₂ * (Z ^ 2 / ρ₂) - M₂ = M₂ * (Z ^ 2 / ρ₂ - 1) by ring, Ħ, abs_of_pos T, ĩ]
    exact Û h7 T.le
  have h3 : S ≤ 2 * M₂ := by
    have h2 : (1 / (4 * U ^ 4) : ℝ) ≤ 1 := (ø (by positivity)).mpr (by linarith [one_le_pow₀ (by linarith : (1 : ℝ) ≤ U) (n := 4)])
    linarith [(abs_le.mp Y).2, Û h2 T.le]
  have b1 : |((p : ℝ) / W.totient) * b * d - S| ≤ (1 / (4 * U ^ 4)) * M₂ := by
    rw [show ((p : ℝ) / W.totient) * b * d - S =
      ((p : ℝ) / W.totient) * b * (d - (r : ℝ) * (θ ^ (r - 1) * ρ ^ 2)) by dsimp only [S]; ring,
      Ħ, ÿ (by positivity)]
    refine (Ü v (by positivity)).trans ?_
    rw [show ((p : ℝ) / W.totient) * b * ((1 / (8 * U ^ 4)) * ((r : ℝ) * (θ ^ (r - 1) * ρ ^ 2))) = (1 / (8 * U ^ 4)) * S by dsimp only [S]; ring]
    linarith [Ü h3 (by positivity : 0 ≤ 1 / (8 * U ^ 4)), show (1 / (8 * U ^ 4)) * (2 * M₂) = (1 / (4 * U ^ 4)) * M₂ by ring]
  have b7 : (r : ℝ) * W * (exp (2 * V + (r : ℝ) * U)) ^ 2 *
      √((2 * X / W.totient) * exp (18 * (r : ℝ) ^ 2 * f) * q) ≤ (1 / (4 * U ^ 4)) * M₂ := by
    set E := s ^ 20 + 2 * s ^ 45 + 4 * V + 2 * (r : ℝ) * U + 9 * (r : ℝ) ^ 2 * V - (m / 2) * s ^ 50
    have a7 : (2 * X / W.totient) * exp (18 * (r : ℝ) ^ 2 * f) * q ≤
        2 * X * exp (18 * (r : ℝ) ^ 2 * V) * (C * X * exp (-m * s ^ 50)) := by
      gcongr; exact div_le_self (by positivity) (by exact_mod_cast ă ζ)
    have h8 : √(2 * X * exp (18 * (r : ℝ) ^ 2 * V) * (C * X * exp (-m * s ^ 50))) =
        X * √(2 * C) * exp (9 * (r : ℝ) ^ 2 * V - (m / 2) * s ^ 50) := by
      have a6 : 2 * X * exp (18 * (r : ℝ) ^ 2 * V) * (C * X * exp (-m * s ^ 50)) =
          X ^ 2 * (2 * C) * (exp (9 * (r : ℝ) ^ 2 * V - (m / 2) * s ^ 50)) ^ 2 := by
        rw [← İ]; push_cast
        have h1 : exp (18 * (r : ℝ) ^ 2 * V) * exp (-m * s ^ 50) = exp (2 * (9 * (r : ℝ) ^ 2 * V - (m / 2) * s ^ 50)) := by
          rw [← ı]; congr 1; ring
        rw [show 2 * X * exp (18 * (r : ℝ) ^ 2 * V) * (C * X * exp (-m * s ^ 50)) =
          X ^ 2 * (2 * C) * (exp (18 * (r : ℝ) ^ 2 * V) * exp (-m * s ^ 50)) by ring, h1]
      rw [a6, sqrt_mul (by positivity : 0 ≤ X ^ 2 * (2 * C)), sqrt_mul (í X), sqrt_sq u.le, sqrt_sq (ā _).le]
    have k2 : (r : ℝ) * W * (exp (2 * V + (r : ℝ) * U)) ^ 2 *
        √((2 * X / W.totient) * exp (18 * (r : ℝ) ^ 2 * f) * q) ≤ X * √(2 * C) * exp E := by
      have h1 := Ü (sqrt_le_sqrt a7) (by positivity : 0 ≤ (r : ℝ) * W * (exp (2 * V + (r : ℝ) * U)) ^ 2)
      rw [h8] at h1
      have c2 : (r : ℝ) * W ≤ exp (s ^ 20 + 2 * s ^ 45) := by
        rw [ı]; exact é (z.trans (by linarith only [ó (s ^ 20)])) τ (Á W) (ā _).le
      refine h1.trans ?_
      rw [← İ]; push_cast
      have h2 := Û c2 (by positivity : 0 ≤ exp (2 * (2 * V + (r : ℝ) * U)) * (X * √(2 * C) * exp (9 * (r : ℝ) ^ 2 * V - (m / 2) * s ^ 50)))
      rw [mul_assoc ((r : ℝ) * W)]
      refine h2.trans_eq ?_
      rw [show exp (s ^ 20 + 2 * s ^ 45) * (exp (2 * (2 * V + (r : ℝ) * U)) * (X * √(2 * C) * exp (9 * (r : ℝ) ^ 2 * V - (m / 2) * s ^ 50))) =
        X * √(2 * C) * (exp (s ^ 20 + 2 * s ^ 45) * exp (2 * (2 * V + (r : ℝ) * U)) * exp (9 * (r : ℝ) ^ 2 * V - (m / 2) * s ^ 50)) by ring,
        ← ı, ← ı]; exact Ć (λ t ↦ X * √(2 * C) * exp t) (by dsimp only [E]; ring)
    have k1 : X * √(2 * C) * exp E ≤ X * (l / (8000 * s ^ 3)) * exp (-4 * s ^ 40) := by
      have h1 : √(2 * C) ≤ (l / (8000 * s ^ 3)) * exp (s ^ 45) := by
        have a3 : √(2 * C) ≤ s := sqrt_le_iff.mpr ⟨h6.le, by nlinarith only [o, N]⟩
        have c8 : 8000 / l ≤ s := (Ý (by norm_num) σ.le).trans ω
        have hp := é a3 (Û c8 (by positivity : 0 ≤ s ^ 3)) (by positivity) h6.le
        have a8 : √(2 * C) * (8000 * s ^ 3 / l) ≤ exp (s ^ 45) := by
          linarith [hp, spow' o (show 5 ≤ 45 by omega), ó (s ^ 45),
            show √(2 * C) * (8000 * s ^ 3 / l) = √(2 * C) * ((8000 / l) * s ^ 3) by ring, show s * (s * s ^ 3) = s ^ 5 by ring]
        rw [ĸ, õ (by positivity)]
        have := Ü a8 σ.le
        rwa [show l * (√(2 * C) * (8000 * s ^ 3 / l)) = √(2 * C) * (8000 * s ^ 3) by field_simp [σ.ne']] at this
      have e1 : E + s ^ 45 ≤ -4 * s ^ 40 := by
        have c6 : V ≤ 5 * s := by dsimp only [V]; linarith
        have e3 : (r : ℝ) * U ≤ s ^ 21 := by linarith [é z F (by linarith) (by positivity), show s ^ 20 * s = s ^ 21 by ring]
        have c3 : (r : ℝ) ^ 2 ≤ s ^ 40 := by linarith [ê k3.le z 2, show (s ^ 20) ^ 2 = s ^ 40 by ring]
        have e0 : (r : ℝ) ^ 2 * V ≤ 5 * s ^ 41 := by linarith [é c3 c6 (by dsimp only [V]; linarith) (by positivity), show s ^ 40 * (5 * s) = 5 * s ^ 41 by ring]
        have e2 : 1000 ≤ m * s := by linarith only [(ö O).mp D, mul_comm s m]
        have e6 : 500 * s ^ 45 ≤ (m / 2) * s ^ 50 := by
          have := Û (by linarith : (500 : ℝ) ≤ (m / 2) * s) (by positivity : 0 ≤ s ^ 45)
          have := Ü (spow' o (show 46 ≤ 50 by omega)) (by positivity : 0 ≤ m / 2)
          linarith [show (m / 2) * s * s ^ 45 = (m / 2) * s ^ 46 by ring]
        dsimp only [E]
        linarith [spow' o (show 20 ≤ 45 by omega), spow' o (show 21 ≤ 45 by omega), spow' o (show 40 ≤ 45 by omega),
          spow' o (show 41 ≤ 45 by omega), ŝ o (show 1 ≤ 45 by omega)]
      refine (Û (Ü h1 u.le) (ā _).le).trans ?_
      rw [show X * (l / (8000 * s ^ 3) * exp (s ^ 45)) * exp E = X * (l / (8000 * s ^ 3)) * exp (E + s ^ 45) by rw [exp_add]; ring]
      gcongr
    have k0 : X * (l / (8000 * s ^ 3)) * exp (-4 * s ^ 40) ≤ (1 / (4 * U ^ 4)) * M₂ := by
      have e5 : X / 100 ≤ b * (L / 10) := by
        have := Û κ (by positivity : 0 ≤ L / 10)
        rwa [show (1 / 10 : ℝ) * X / L * (L / 10) = X / 100 by field_simp [k8.ne']; ring] at this
      have c5 : l / (8000 * s ^ 3) ≤ (1 / (4 * U ^ 4)) * ((1 / 2 : ℝ) * (l * (U / 10))) / 100 := by
        rw [show (1 / (4 * U ^ 4)) * ((1 / 2 : ℝ) * (l * (U / 10))) / 100 = l / (8000 * U ^ 3) by field_simp [show U ≠ 0 by linarith]; ring]
        gcongr
      have k7 : (1 / 2 : ℝ) * b * (L / 10) * (l * (U / 10)) * A ≤ M₂ := by
        dsimp only [M₂]; gcongr; exact (õ δ).mpr ε
      have h1 := Û (Ü c5 u.le) (ā (-4 * s ^ 40)).le
      rw [show X * ((1 / (4 * U ^ 4)) * ((1 / 2 : ℝ) * (l * (U / 10))) / 100) * exp (-4 * s ^ 40) =
        (1 / (4 * U ^ 4)) * ((1 / 2 : ℝ) * (X / 100) * (l * (U / 10)) * exp (-4 * s ^ 40)) by ring] at h1
      refine h1.trans (le_trans ?_ (Ü k7 (by positivity)))
      rw [show (1 / 2 : ℝ) * b * (L / 10) * (l * (U / 10)) * A = (1 / 2 : ℝ) * (b * (L / 10)) * (l * (U / 10)) * A by ring]
      gcongr
    exact (k2.trans k1).trans k0
  have a2 := Ā (w - ((p : ℝ) / W.totient) * b * d) (((p : ℝ) / W.totient) * b * d - M₂)
  have a1 := Ā (((p : ℝ) / W.totient) * b * d - S) (S - M₂)
  rw [Ĵ] at a2 a1
  have e7 : (3 / (4 * U ^ 4)) * M₂ ≤ (1 / U ^ 4) * M₂ := Û (by field_simp; norm_num) T.le
  linarith [show (1 / (4 * U ^ 4)) * M₂ + (1 / (4 * U ^ 4)) * M₂ + (1 / (4 * U ^ 4)) * M₂ = (3 / (4 * U ^ 4)) * M₂ by ring]
set_option maxHeartbeats 800000 in
theorem h4 :
    ∀ c c₁ c₂ C d₁ : ℝ, 0 < c → 0 < c₁ → 0 < c₂ → 0 < C → 0 < d₁ →
      ∀ᶠ x : ℕ in Filter.atTop,
        let X : ℝ := x
        let L := Real.log X
        let U := Real.log L
        let y := c * X * L * Real.log U / U
        let r := ⌊L ^ (1 / 5 : ℝ)⌋₊
        let P := (Finset.Ioc (x / 2) x).filter Nat.Prime
        let V := (Finset.Ioc x ⌊y⌋₊).filter Nat.Prime
        let T := Finset.Icc (-(⌊y⌋₊ : ℤ)) (⌊y⌋₊ : ℤ)
        (1 / 10 : ℝ) * X / L ≤ (P.card : ℝ) →
        ∀ (B : ℕ) (M : ℕ → ℝ) (H : Finset ℕ) (g : ℝ → ℝ),
          (B = 1 ∨ B.Prime) → (B : ℝ) ≤ Real.exp (c₁ * √L) →
          (∀ q ∈ Finset.Icc 1 ⌊X ^ (1 / 3 : ℝ)⌋₊, Nat.Coprime q B → ∀ a : (ZMod q)ˣ,
            |(((Finset.Ioc (x / 2) x).filter (fun p : ℕ => p.Prime ∧ (p : ZMod q) = (a : ZMod q))).card : ℝ) -
              (P.card : ℝ) / (q.totient : ℝ)| ≤ M q) →
          (∑ q ∈ (Finset.Icc 1 ⌊X ^ (1 / 3 : ℝ)⌋₊).filter (fun q => Nat.Coprime q B), M q) ≤
            C * X * Real.exp (-c₂ * √L) →
          H.card = r → (∀ h ∈ H, h.Prime ∧ r < h ∧ h ≤ 2 * r ^ 2) →
          Measurable g → (∀ u, 0 ≤ g u ∧ g u ≤ 1) → AntitoneOn g (Set.Ici 0) →
          (∀ u, u < 0 ∨ (r : ℝ) ^ (1 / 4 : ℝ) ≤ u → g u = 0) →
          let γ := ∫ u : ℝ, (g u) ^ 2
          let α := ∫ u : ℝ, g u
          (32 * Real.log r)⁻¹ ≤ γ →
          (∫ u : ℝ, u * (g u) ^ 2) ≤ (1 / 4) * γ →
          (∫ u : ℝ, u ^ 2 * (g u) ^ 2) ≤ (r : ℝ) ^ (1 / 2 : ℝ) * γ →
          d₁ * Real.log r * γ ≤ α ^ 2 →
          ∃ (w : ℕ → ℤ → ℝ) (A : ℝ), X ^ (-(1 / 20 : ℝ)) ≤ A ∧
            (∀ p ∈ P, (∀ n, 0 ≤ w p n) ∧ (∀ n, n ∉ T → w p n = 0) ∧ (∀ n, w p n ≤ X ^ (1 / 4 : ℝ)) ∧
              |(∑ n ∈ T, w p n) - 2 * y * A| ≤ (1 / U ^ 4) * (2 * y * A)) ∧
            (∀ q ∈ V,
              let M₂ := (B.totient : ℝ) / (B : ℝ) * (P.card : ℝ) * (L / 10) * (α ^ 2 / γ) * A
              |(∑ p ∈ P, ∑ h ∈ H, w p ((q : ℤ) - (h : ℤ) * p)) - M₂| ≤ (1 / U ^ 4) * M₂) := by
  intro c c₁ c₂ C d₁ hc _hc₁ n3 hC b8
  filter_upwards [ἅ c c₂ C d₁] with x hx
  intro X L U y r P V T a8 B M H g hB _hB_exp k5 b3 b0 k7
    hg_meas hg01 hg_anti hg_supp γ α hγ_ge hmom1 hmom2 hα2_ge
  let s : ℝ := L ^ (1 / 100 : ℝ)
  obtain ⟨c1, τ, b7, h6, f, m6, f7, m7, c4⟩ := hx
  have ρ : 0 < L := by linarith
  have b6 : 0 < s := by linarith
  have ζ : 0 < X := by
    by_contra hle; push Not at hle
    have : L = 0 := by dsimp only [L]; rw [le_antisymm hle (Á x), log_zero]
    linarith
  have G : X = exp L := (exp_log ζ).symm
  have ε : ∀ k : ℕ, L ^ ((k : ℝ) / 100 : ℝ) = s ^ k := λ k ↦ by
    dsimp only [s]; rw [← ķ, ← rpow_mul ρ.le]; congr 1; ring
  have b : L = s ^ 100 := by have := ε 100; norm_num at this; exact this
  have g2 : L ^ (1 / 5 : ℝ) = s ^ 20 := by have := ε 20; norm_num at this; exact this
  have e9 : L ^ (9 / 20 : ℝ) = s ^ 45 := by have := ε 45; norm_num at this; exact this
  have g3 : √L = s ^ 50 := by rw [sqrt_eq_rpow]; have := ε 50; norm_num at this; exact this
  let δ : ℕ := ⌊L ^ (9 / 20 : ℝ)⌋₊
  let c3 : Ξ ℕ := (ϑ δ).filter (λ p ↦ ¬ p ∣ B)
  let W : ℕ := ∏ p ∈ c3, p
  let K : ℕ := W * B
  let η : ℝ := (L / 10) / r
  let R : ℕ := ⌊exp ((r : ℝ) * η)⌋₊
  have a1 : (r : ℝ) = (⌊s ^ 20⌋₊ : ℝ) := by dsimp only [r]; rw [g2]
  have v : (r : ℝ) ≤ s ^ 20 := a1 ▸ ď (by positivity)
  have e5 : (1 / 2 : ℝ) * s ^ 20 ≤ r := by linarith [a1, Nat.lt_floor_add_one (s ^ 20), ŝ f (show 1 ≤ 20 by omega)]
  have k1 : 16 ≤ r := by exact_mod_cast (by linarith [ŝ f (show 1 ≤ 20 by omega)] : (16 : ℝ) ≤ r)
  have o : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have b2 : (δ : ℝ) = (⌊s ^ 45⌋₊ : ℝ) := by dsimp only [δ]; rw [e9]
  have h7 : (δ : ℝ) ≤ s ^ 45 := b2 ▸ ď (by positivity)
  have b1 : (1 / 2 : ℝ) * s ^ 45 ≤ δ := by linarith [b2, Nat.lt_floor_add_one (s ^ 45), ŝ f (show 1 ≤ 45 by omega)]
  have f0 : 6 ≤ δ := by exact_mod_cast (by linarith [ŝ f (show 1 ≤ 45 by omega)] : (6 : ℝ) ≤ δ)
  have N : (0 : ℝ) < δ := by exact_mod_cast (by omega : 0 < δ)
  have k0 : (r : ℝ) ^ 2 ≤ s ^ 40 := (ê o.le v 2).trans_eq (by ring)
  have h8 : 4 * r ^ 2 ≤ δ := by exact_mod_cast (by linarith [Ŗ f (by norm_num : (8 : ℝ) ≤ 10 ^ 6) (show 40 + 1 ≤ 45 by omega)] : (4 * r ^ 2 : ℝ) ≤ δ)
  have F : 0 < η := by dsimp only [η]; positivity
  have ν : (r : ℝ) * η = L / 10 := mul_div_cancel₀ (L / 10) o.ne'
  have e0 : (1 / 10 : ℝ) * s ^ 80 ≤ η := by
    dsimp only [η]; rw [õ o, b]
    linarith [Ü v (by positivity : (0 : ℝ) ≤ (1 / 10 : ℝ) * s ^ 80), show (1 / 10 : ℝ) * s ^ 80 * s ^ 20 = s ^ 100 / 10 by ring]
  have χ : δ ≤ R := le_floor (by
    rw [ν, b]
    linarith [Ŗ f (by norm_num : (10 : ℝ) ≤ 10 ^ 6) (show 45 + 1 ≤ 100 by omega), ó (s ^ 100 / 10)])
  have e8 : 1 ≤ R := (by omega : 1 ≤ δ).trans χ
  have φ : (R : ℝ) ≤ exp (L / 10) := by dsimp only [R]; rw [ν]; exact ď (exp_nonneg _)
  have Z : ((R ^ 2 : ℕ) : ℝ) ≤ exp (L / 5) := by
    push_cast; exact (ê (Á R) φ 2).trans_eq (by rw [← İ]; congr 1; ring)
  have a4 : ((R ^ 2 : ℕ) : ℝ) + 3 ≤ exp L := by
    have h1 := Ü (by linarith [ó (4 * L / 5)] : (4 : ℝ) ≤ exp (4 * L / 5)) (ā (L / 5)).le
    rw [← ı, show L / 5 + 4 * L / 5 = L by ring] at h1
    linarith [one_le_exp (by linarith : (0 : ℝ) ≤ L / 5)]
  have c0 : (R : ℝ) + 3 ≤ exp L := by linarith [show (R : ℝ) ≤ ((R ^ 2 : ℕ) : ℝ) by exact_mod_cast (by nlinarith [e8] : R ≤ R ^ 2)]
  have c2 : (δ : ℝ) + 3 ≤ exp L := by linarith [show (δ : ℝ) ≤ R by exact_mod_cast χ]
  have g1 : R < x / 2 := by
    have f2 := Û (by linarith [ó (9 * L / 10)] : (10 : ℝ) ≤ exp (9 * L / 10)) (ā (L / 10)).le
    rw [← ı, show 9 * L / 10 + L / 10 = L by ring] at f2
    have h2 : X ≤ 2 * ((x / 2 : ℕ) : ℝ) + 1 := by dsimp only [X]; exact_mod_cast (by omega : x ≤ 2 * (x / 2) + 1)
    exact_mod_cast (by rw [G] at h2; linarith [one_le_exp (by linarith : (0 : ℝ) ≤ L / 10)] : (R : ℝ) < ((x / 2 : ℕ) : ℝ))
  have ι : ∀ p ∈ c3, p.Prime := λ p hp ↦ (Õ (Ë hp).1).2
  have ξ : Squarefree W := (Ľ c3 id λ p hp ↦ (ι p hp).one_le).mpr
    ⟨λ p hp ↦ (ι p hp).squarefree, λ p hp q hq n2 ↦ (coprime_primes (ι p hp) (ι q hq)).mpr n2⟩
  have e7 : W.primeFactors = c3 := ň ι
  have k2 : 1 ≤ W := ϰ ξ.ne_zero
  have t : ∀ p ∈ W.primeFactors, p ≤ δ := λ p hp ↦ (Õ (Ë (e7 ▸ hp)).1).1
  have Q : W.Coprime B := û λ p hp ↦ by
    rcases hB with rfl | hBp
    · exact Nat.coprime_one_right p
    · exact (coprime_primes (ι p hp) hBp).mpr λ e ↦ (Ë hp).2 (e ▸ dvd_rfl)
  have l : ∀ p : ℕ, p.Prime → p ≤ δ → p ∣ K := λ p n0 n1 ↦ by
    by_cases hpB : p ∣ B
    · exact dvd_mul_of_dvd_right hpB W
    · exact dvd_mul_of_dvd_left (à id (Ì ⟨Ö ⟨n1, n0⟩, hpB⟩)) B
  have z : (W : ℝ) ≤ exp (2 * s ^ 45) := by
    have f8 : W ≤ ∏ p ∈ ϑ δ, p :=
      Â (prod_pos λ p hp ↦ (Õ hp).2.pos) (ú _ _ id (filter_subset _ _))
    have n4 : (W : ℝ) ≤ (4 : ℝ) ^ δ := (show (W : ℝ) ≤ ∏ p ∈ ϑ δ, (p : ℝ) by rw [← Ė]; exact_mod_cast f8).trans (ŷ δ)
    have e6 : log (4 : ℝ) ≤ 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; push_cast; linarith [Ď]
    refine n4.trans ((by rw [← ķ, rpow_def_of_pos (by norm_num : (0 : ℝ) < 4), ĩ] : (4 : ℝ) ^ δ = exp ((δ : ℝ) * log 4)).trans_le ?_)
    exact ð (by linarith [é h7 e6 (ò (by norm_num : (1 : ℝ) ≤ 4)) (by positivity)])
  have g0 : W * R ^ 2 ≤ ⌊X ^ (1 / 3 : ℝ)⌋₊ := le_floor (by
    rw [G, ← exp_mul]; push_cast
    refine ((é z (by exact_mod_cast Z) (í _) (ā _).le).trans_eq (exp_add _ _).symm).trans (ð ?_)
    rw [b]; linarith [Ŗ f (by norm_num : (20 : ℝ) ≤ 10 ^ 6) (show 45 + 1 ≤ 100 by omega)])
  have κ : 2 * r ^ 2 * x ≤ ⌊y⌋₊ := le_floor (by
    have f9 : s ^ 99 ≤ s ^ 100 * log U / U := by
      rw [õ (by linarith)]
      have h1 := Ü h6 (by positivity : 0 ≤ s ^ 99)
      have h2 := le_mul_of_one_le_right (by positivity : 0 ≤ s ^ 100) b7
      linarith [show s ^ 99 * s = s ^ 100 by ring]
    have e1 : c * s ^ 99 * X ≤ y := by
      dsimp only [y]; rw [b]
      linarith [Ü f9 (by positivity : 0 ≤ c * X),
        show c * X * (s ^ 100 * log U / U) = c * X * s ^ 100 * log U / U by ring, show c * X * s ^ 99 = c * s ^ 99 * X by ring]
    have p3 : 100 * s ^ 98 ≤ c * s ^ 99 := by
      linarith [Û ((ö hc).mp m6) (by positivity : 0 ≤ s ^ 98), show c * s * s ^ 98 = c * s ^ 99 by ring]
    push_cast
    exact (Û (by linarith [spow' f (show 40 ≤ 98 by omega), show (0 : ℝ) ≤ s ^ 98 by positivity] : (2 : ℝ) * (r : ℝ) ^ 2 ≤ c * s ^ 99) ζ.le).trans e1)
  have k9 : X ≤ y := by
    have h1 : ((2 * r ^ 2 * x : ℕ) : ℝ) ≤ y := (by exact_mod_cast κ : ((2 * r ^ 2 * x : ℕ) : ℝ) ≤ ⌊y⌋₊).trans (ď (by dsimp only [y]; positivity))
    push_cast at h1; linarith [Û (by nlinarith [show (1 : ℝ) ≤ r by exact_mod_cast (by omega : 1 ≤ r)] : (1 : ℝ) ≤ 2 * (r : ℝ) ^ 2) ζ.le]
  let eH : Ψ r ≃ ↥H := (Fintype.equivFinOfCardEq (by rw [card_coe]; exact b0)).symm
  let h : Ψ r → ℕ := λ i ↦ (eH i).1
  have E : ∀ i : Ψ r, (h i).Prime ∧ r < h i ∧ h i ≤ 2 * r ^ 2 := λ i ↦ k7 (eH i).1 (eH i).2
  have k6 : log (δ : ℝ) ≤ U := ñ N (h7.trans (by rw [b]; exact spow' f (by omega)))
  have f4 : log (r : ℝ) ≤ U := ñ o (v.trans (by rw [b]; exact spow' f (by omega)))
  have ω : U / 10 ≤ log (r : ℝ) := by
    have f2 : L ^ (1 / 10 : ℝ) = s ^ 10 := by have := ε 10; norm_num at this; exact this
    have h2 := ñ (rpow_pos_of_pos ρ _) (show L ^ (1 / 10 : ℝ) ≤ r by rw [f2]; linarith [Ŗ f (by norm_num : (2 : ℝ) ≤ 10 ^ 6) (show 10 + 1 ≤ 20 by omega)])
    rw [log_rpow ρ] at h2; linarith
  have k4 : 1 + ∑ p ∈ K.primeFactors, log (p : ℝ) / ((p : ℝ) - 1) ≤ 4 * U ^ 2 + 2 := Ŷ (by omega) τ k6 ξ t hB
  have f1 : (B : ℝ) ≠ 0 := by rcases hB with rfl | hBp; norm_num; exact_mod_cast hBp.ne_zero
  have h0 : (1 / 2 : ℝ) ≤ (B.totient : ℝ) / B := by
    rcases hB with rfl | hBp
    · norm_num
    · rw [totient_prime hBp, cast_sub hBp.one_lt.le, Ę]
      have g4 : (2 : ℝ) ≤ B := (by exact_mod_cast hBp.two_le)
      rw [õ (by linarith only [g4])]; linarith only [g4]
  have a9 : ((W * B).totient : ℝ) / ((W * B : ℕ) : ℝ) = ((W.totient : ℝ) / W) * ((B.totient : ℝ) / B) := by
    rw [totient_mul Q]; push_cast; ring
  have J : s ^ 35 / 20 ≤ ((K.totient : ℝ) / K) * η := by
    have n5 : 1 / (2 * s ^ 45) ≤ (K.totient : ℝ) / K := by
      dsimp only [K]; rw [a9]
      exact (show 1 / (2 * s ^ 45) = 1 / s ^ 45 * (1 / 2) by ring).trans_le
        (é ((Þ þ N h7).trans (Ū k2 (by omega) t)) h0 (by norm_num) (by positivity))
    exact (show s ^ 35 / 20 = 1 / (2 * s ^ 45) * ((1 / 10 : ℝ) * s ^ 80) by field_simp; ring).trans_le (é n5 e0 (by positivity) (by positivity))
  have σ : 1 / (32 * s) ≤ γ := by rw [Į]; exact (inv_anti₀ (by linarith) (by linarith)).trans hγ_ge
  have h9 : 0 < γ := lt_of_lt_of_le (by positivity) σ
  have O : 1 / s ≤ α := by
    have c9 : 0 ≤ α := MeasureTheory.integral_nonneg λ u ↦ (hg01 u).1
    have m2 : 1 / (32 * U) ≤ γ := by rw [Į]; exact (inv_anti₀ (by linarith) (by linarith)).trans hγ_ge
    have h1 : d₁ / 320 ≤ α ^ 2 := by
      have := (é (Ü ω b8.le) m2 (by positivity) (by positivity)).trans hα2_ge
      rwa [show d₁ * (U / 10) * (1 / (32 * U)) = d₁ / 320 by field_simp [show U ≠ 0 by linarith]; ring] at this
    have h3 : (1 / s) ^ 2 ≤ d₁ / 320 := by
      rw [div_pow, one_pow, ô (by positivity) (by norm_num)]
      linarith [Û ((ö b8).mp c4) b6.le, show d₁ * s * s = d₁ * s ^ 2 by ring]
    exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) c9 (h3.trans h1)
  obtain ⟨a2, a3, S, Y, c8, b5⟩ :=
    ἐ k1 f0 l F τ h6 f v b1 k4 J
      hg_meas hg01 hg_anti hg_supp rfl rfl σ O hmom1 hmom2
  set c7 := (Icc 1 ⌊exp ((r : ℝ) ^ (1 / 4 : ℝ) * η)⌋₊).filter (λ n ↦ Squarefree n ∧ n.Coprime K)
  set S2 := ∑ n ∈ c7, (g (log n / η)) ^ 2 / n.totient
  set S1 := ∑ n ∈ c7, g (log n / η) / n.totient
  set m0 := ((K.totient : ℝ) / K) * η * γ
  set m1 := ((K.totient : ℝ) / K) * η * α
  have υ : 0 < S2 := by linarith only [S]
  have a7 := ἄ k1 f0 h8 e8 l F rfl hg01 hg_anti hg_supp υ Y c8 b5
  dsimp only at a7
  set D := Ŀ (Ψ r) K R
  let f6 : (Ψ r → ℕ) → ℝ := λ d ↦ ∏ i, g (log (d i) / η)
  let k8 : (Ψ r → ℕ) → ℝ := λ d ↦ (Θ (∏ i, d i) : ℝ) * (∏ i, d i : ℕ) *
    ∑ w ∈ D.filter (λ w ↦ ∀ i, d i ∣ w i), f6 w / (∏ i, w i).totient
  have b9 : 16 * U ^ 2 + 8 ≤ L / 2 := by
    rw [b]; linarith [ê (by linarith only [τ]) h6 2, Ŗ f (by norm_num : (50 : ℝ) ≤ 10 ^ 6) (show 2 + 1 ≤ 100 by omega), show (8 : ℝ) ≤ s ^ 2 by nlinarith only [f]]
  have θ := Ἃ f0 l F rfl ν rfl c1 c0 k4 b9 hg01
  dsimp only at θ
  obtain ⟨w, m4, m3⟩ := ἀ ξ (ą W B) (Ą B W) Q l
    (by omega) e8 g1 (lt_of_le_of_lt χ g1) t κ g0 h (λ i j e ↦ eH.injective (Subtype.ext e)) (λ i ↦ (E i).2.2)
    D (λ _ hd ↦ ļ hd) k8 (exp (2 * (4 * U + 10) + (r : ℝ) * U)) (ā _).le θ.1 M k5
  set g7 : ℕ := ∏ p ∈ W.primeFactors, (p - (univ.image (λ i ↦ (h i : Φ p))).card)
  let A : ℝ := ((g7 : ℝ) / W) * S2 ^ r
  have k3 : exp (-4 * s ^ 40) ≤ (g7 : ℝ) / W := by
    refine (ð ?_).trans (Ἓ k1 rfl c2 ξ t h E)
    have m8 : (r : ℝ) * (4 * U + 10) ≤ 5 * s ^ 21 := by
      linarith only [é v (by linarith only [h6, f] : 4 * U + 10 ≤ 5 * s) (by linarith only [τ]) (by positivity), show s ^ 20 * (5 * s) = 5 * s ^ 21 by ring]
    linarith only [k0, m8, Ŗ f (by norm_num : (10 : ℝ) ≤ 10 ^ 6) (show 21 + 1 ≤ 40 by omega)]
  have β : exp (-4 * s ^ 40) ≤ A :=
    (mul_one _).symm.trans_le (é k3 (one_le_pow₀ S (n := r)) þ ((ā _).le.trans k3))
  have b4 : X ^ (-(1 / 20 : ℝ)) ≤ A := by
    rw [G, ← exp_mul]; refine (ð ?_).trans β; rw [b]
    linarith only [Ŗ f (by norm_num : (80 : ℝ) ≤ 10 ^ 6) (show 40 + 1 ≤ 100 by omega)]
  have ψ : 200 * (r : ℝ) ^ 2 / δ + 20 / √(r : ℝ) ≤ 1 / (8 * U ^ 4) := by
    have h1 : 200 * (r : ℝ) ^ 2 / δ ≤ 400 / s ^ 5 := by
      rw [ô N (by positivity)]
      linarith only [b1, Û k0 (by positivity : 0 ≤ s ^ 5), show s ^ 40 * s ^ 5 = s ^ 45 by ring]
    have h2 : 20 / √(r : ℝ) ≤ 40 / s ^ 10 := by
      have m5 : (1 / 2 : ℝ) * s ^ 10 ≤ √(r : ℝ) :=
        (le_sqrt (by positivity) o.le).mpr (by linarith only [e5, show ((1 / 2 : ℝ) * s ^ 10) ^ 2 = (1 / 4 : ℝ) * s ^ 20 by ring])
      rw [ô (sqrt_pos.mpr o) (by positivity)]; linarith only [m5]
    have n6 := Þ (by norm_num : (0 : ℝ) ≤ 40) (by positivity) (spow' f (show 5 ≤ 10 by omega))
    have g5 : 440 / s ^ 5 ≤ 1 / (8 * U ^ 4) := by
      rw [ô (by positivity) (by positivity)]
      linarith only [ê (by linarith only [τ]) h6 4, Ŗ f (by norm_num : (3520 : ℝ) ≤ 10 ^ 6) (show 4 + 1 ≤ 5 by omega)]
    linarith only [h1, h2, n6, g5, show 400 / s ^ 5 + 40 / s ^ 5 = 440 / s ^ 5 by ring]
  refine ⟨w, A, b4, λ p hp ↦ ?_, λ q hq ↦ ?_⟩
  · obtain ⟨e3, a0, e2, e4⟩ := m4 p hp
    have a6 : |(∑ d ∈ D, ∑ e ∈ D, if (∀ i j : Ψ r, i ≠ j → (d i).Coprime (e j)) then
          k8 d * k8 e / ((∏ i, (d i).lcm (e i) : ℕ) : ℝ) else 0) - S2 ^ r| ≤ (1 / (8 * U ^ 4)) * S2 ^ r :=
      a7.1.trans (Û (by linarith only [ψ, (show 0 ≤ 180 * (r : ℝ) ^ 2 / δ by positivity),
        (show 0 ≤ 20 / √(r : ℝ) by positivity), (show 200 * (r : ℝ) ^ 2 / δ = 20 * (r : ℝ) ^ 2 / δ + 180 * (r : ℝ) ^ 2 / δ by ring)]) (î υ.le r))
    have c5 := ἑ ρ ζ G b τ h6 f v φ z k9 rfl β (å λ _ _ ↦ ï _) θ.2 a6 e4
    exact ⟨e3, a0, λ n ↦ (e2 n).trans c5.1, c5.2⟩
  · rw [show (∑ p ∈ P, ∑ m ∈ H, w p ((q : ℤ) - (m : ℤ) * p)) = ∑ p ∈ P, ∑ i : Ψ r, w p ((q : ℤ) - (h i : ℤ) * p) from
      á rfl λ p _ ↦ by rw [← sum_coe_sort H]; exact (Equiv.sum_comp eH (λ m : ↥H ↦ w p ((q : ℤ) - (m.1 : ℤ) * p))).symm]
    have a5 : |(∑ i₀ : Ψ r, ∑ d ∈ D.filter (λ d ↦ d i₀ = 1), ∑ e ∈ D.filter (λ e ↦ e i₀ = 1),
          if (∀ i j : Ψ r, i ≠ j → (d i).Coprime (e j)) then k8 d * k8 e / ((∏ i, (d i).lcm (e i)).totient : ℝ) else 0) -
        (r : ℝ) * (S2 ^ (r - 1) * S1 ^ 2)| ≤ (1 / (8 * U ^ 4)) * ((r : ℝ) * (S2 ^ (r - 1) * S1 ^ 2)) := by
      set T0 := S2 ^ (r - 1) * S1 ^ 2
      rw [show (r : ℝ) * T0 = ∑ _i₀ : Ψ r, T0 by rw [sum_const, Ě, Ç, nsmul_eq_mul], ← ĕ]
      exact (ì _ _).trans ((ç λ i₀ _ ↦ (a7.2 i₀).trans (Û ψ (by positivity))).trans_eq (mul_sum _ _ _).symm)
    exact Ἀ k1 k2 f1 a9 h0 n3 hC b8 ζ b
      τ h6 f f7 m7 c4 v z a8 ν h9
      ((Û (Ü ω b8.le) h9.le).trans hα2_ge) rfl rfl
      (lt_of_lt_of_le (by positivity) (é J O (by positivity) (by positivity)))
      (lt_of_lt_of_le (by positivity) (é J σ (by positivity) (by positivity)))
      Y υ a3 a2 rfl β a5
      ((Ú sdiff_subset λ _ _ _ ↦ by positivity).trans (ō rfl a4))
      (å λ m hm ↦ (ï _).trans (k5 m (Ë hm).1 (Ë hm).2 1))
      (g3 ▸ b3) (m3 q hq)
end OMA_FGKMT_H4

theorem OMA.solution : OMA.R_Green46_green_46_variants_lower_R2_H1_R1_H2_R1_H1_R1.H4 :=
  OMA_FGKMT_H4.h4
