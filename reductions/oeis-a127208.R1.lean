import OMAStatements.S_oeis_a127208

/-!
# Dyadic separation and a modular sieve for Noe–Post Lucas coincidences

For orders 2 ≤ n < m, write L(n,k) for the registered n-step Lucas term.
After both initial Mersenne blocks, equality L(n,k)=L(m,j) forces
m < j < k, 2^n ≤ k and 2^(n+1)(2^(k-j)-1) ≤ k*2^(k-j).
The proof establishes strict ordering at a fixed index and a quantitative
bound on the deficit from 2^k-1. Independently, modulo 2^(e+1), period
2^e(n+1) always suffices, and L(n,k) is even precisely when n is even
and n+1 divides k. The reduction separates neighboring and nonneighboring
orders after an explicit screen. Both remaining unbounded cases are open.

The initial data here are -1,...,-1,n. Bravo, Bravo and Luca's 2014
classification concerns a different family initialized by 0,...,0,2,1.
Source: https://oeis.org/A127208 . Statement by Sudharsan Rajendiran.
-/

namespace OMA.S_oeis_a127208

theorem win_len {n : ℕ} (hn : 0 < n) (k : ℕ) : (window n k).length = n := by
  induction k with
  | zero => simp [window]; omega
  | succ k ih => simp [window, ih]; omega

theorem lucas_succ (n k : ℕ) : lucas n (k+1) = (window n k).sum := by
  simp [lucas, window]

theorem tail_entry {n k i : ℕ} (hn : 0 < n) (hi : i+1 < n) :
    (window n (k+1))[i]'(by rw [win_len hn]; omega) =
    (window n k)[i+1]'(by rw [win_len hn]; omega) := by
  simp only [window]
  rw [List.getElem_append_left (by simp [win_len hn]; omega), List.getElem_tail]

theorem shift_entry (k n i s : ℕ) (hn : 0 < n) (hi : i+s < n) :
    (window n (k+s))[i]'(by rw [win_len hn]; omega) =
    (window n k)[i+s]'(by rw [win_len hn]; omega) := by
  induction s generalizing i with
  | zero => simp
  | succ s ih =>
    rw [show k+(s+1)=(k+s)+1 by omega, tail_entry hn (by omega)]
    simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using ih (i+1) (by omega)

theorem last_entry {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (window n k)[n-1]'(by rw [win_len hn]; omega) = lucas n k := by
  rw [lucas, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]
  simp [win_len hn, show n-1<n by omega]

theorem head_initial {n k : ℕ} (hn : 0 < n) (hk : k+1<n) :
    (window n k)[0]'(by rw [win_len hn]; omega) = -1 := by
  have hs := shift_entry 0 n 0 k hn (by omega)
  simp only [Nat.zero_add] at hs
  rw [hs]; simp [window, List.getElem_append_left, show k<n-1 by omega]

theorem head_old {n k : ℕ} (hn : 0 < n) (hk : n-1 ≤ k) :
    (window n k)[0]'(by rw [win_len hn]; omega) = lucas n (k+1-n) := by
  have hs := shift_entry (k+1-n) n 0 (n-1) hn (by omega)
  simpa only [show k+1-n+(n-1)=k by omega, Nat.zero_add, last_entry hn] using hs

theorem sum_window_tail (l : List ℤ) (h : 0 < l.length) :
    l.tail.sum = l.sum - l[0] := by
  cases l with
  | nil => simp at h
  | cons x l => simp

theorem double_rec {n : ℕ} (hn : 0 < n) (k : ℕ) :
    lucas n (k+2)=2*lucas n (k+1) - (window n k)[0]'(by rw [win_len hn]; omega) := by
  rw [lucas_succ, lucas_succ, window, List.sum_append, sum_window_tail _ (by rw [win_len hn]; omega)]
  simp; ring

theorem lucas_zero (n : ℕ) : lucas n 0 = n := by simp [lucas, window]

theorem lucas_one {n : ℕ} (hn : 0 < n) : lucas n 1 = 1 := by
  rw [lucas_succ, window]; simp [List.sum_replicate, Nat.cast_sub (show 1 ≤ n by omega)]

end OMA.S_oeis_a127208

namespace OMA.S_oeis_a127208

theorem early {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    lucas n (k+1)=2*lucas n k+1 := by
  obtain ⟨i,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [double_rec (by omega),head_initial (by omega) (by omega)]; ring

theorem late {n k : ℕ} (hn : 2 ≤ n) (hk : n ≤ k) :
    lucas n (k+1)=2*lucas n k-lucas n (k-n) := by
  obtain ⟨i,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [double_rec (by omega),head_old (by omega) (by omega)]; rfl

theorem prefix_eq {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    lucas n k = 2^k - 1 := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : k=0
    · subst k; simpa using lucas_one (by omega : 0<n)
    · rw [early (by omega) (by omega), ih (by omega) (by omega), pow_succ]; ring

theorem below_first {n : ℕ} (hn : 2 ≤ n) : (n:ℤ) < (2:ℤ)^n-1 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; push_cast; omega

theorem strict_step {n : ℕ} (hn : 2 ≤ n) (k : ℕ) (hk : 1 ≤ k) :
    lucas n k < lucas n (k+1) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases he : k<n
    · rw [early hk he, prefix_eq hk (by omega)]
      have hp : 0 < (2:ℤ)^k := by positivity
      omega
    rw [late hn (by omega)]
    by_cases hkn : k=n
    · subst k; rw [Nat.sub_self, lucas_zero, prefix_eq (by omega) le_rfl]; have := below_first hn; omega
    have hj : 1 ≤ k-n := by omega
    have hji : k-n < k := by omega
    have step : ∀ d : ℕ, k-n+d < k → lucas n (k-n) < lucas n (k-n+d+1) := by
      intro d
      induction d with
      | zero => intro hd; simpa using ih (k-n) (by omega) hj
      | succ d h => intro hd; exact (h (by omega)).trans (ih (k-n+d+1) (by omega) (by omega))
    have hlt := step (k-(k-n)-1) (by omega)
    rw [show k-n+(k-(k-n)-1)+1=k by omega] at hlt
    omega

theorem strict_index {n i j : ℕ} (hn : 2 ≤ n) (hi : 1 ≤ i) (hij : i<j) :
    lucas n i < lucas n j := by
  obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ j by omega)
  subst j
  induction d with
  | zero => simpa using strict_step hn i hi
  | succ d ih => exact (ih (by omega)).trans (strict_step hn (i+1+d) (by omega))

theorem lucas_pos {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) : 0 < lucas n k := by
  by_cases h : k=1
  · subst k; rw [lucas_one (by omega)]; omega
  · have h1 := strict_index hn (by decide : 1≤1) (by omega : 1<k)
    rw [lucas_one (by omega)] at h1; omega

end OMA.S_oeis_a127208

namespace OMA.S_oeis_a127208

theorem defect_prefix {n k : ℕ} (hk : 1 ≤ k) (hkn : k≤n) : ((2:ℤ)^k - 1 - lucas n k)=0 := by
  simp [prefix_eq hk hkn]

theorem defect_succ {n k : ℕ} (hn : 2≤n) (hk : n≤k) :
    ((2:ℤ)^(k+1) - 1 - lucas n (k+1))=2*((2:ℤ)^k - 1 - lucas n k) + lucas n (k-n)+1 := by
  rw [late hn hk, pow_succ]; ring

theorem defect_first {n : ℕ} (hn : 2≤n) : ((2:ℤ)^(n+1) - 1 - lucas n (n+1)) = n+1 := by
  rw [defect_succ hn le_rfl,defect_prefix (by omega) le_rfl,Nat.sub_self,lucas_zero]; ring

theorem defect_pos {n k : ℕ} (hn : 2≤n) (hk : n<k) : 0 < ((2:ℤ)^k - 1 - lucas n k) := by
  induction k, hk using Nat.le_induction with
  | base => rw [defect_first hn]; positivity
  | succ k hk ih => rw [defect_succ hn (by omega)]; have h := lucas_pos hn (show 1≤k-n by omega); omega

theorem defect_nonneg {n k : ℕ} (hn : 2≤n) (hk : 1≤k) : 0 ≤ ((2:ℤ)^k - 1 - lucas n k) := by
  by_cases h : n<k
  · exact (defect_pos hn h).le
  · rw [defect_prefix hk (by omega)]

theorem defect_bound {n k : ℕ} (hn : 2≤n) (hk : 1≤k) :
    ((2:ℤ)^k - 1 - lucas n k) * (2:ℤ)^(n+1) ≤ (k:ℤ)*2^k := by
  by_cases h : k≤n
  · rw [defect_prefix hk h, zero_mul]; positivity
  have hnk : n+1 ≤ k := by omega
  clear h hk
  induction k, hnk using Nat.le_induction with
  | base => rw [defect_first hn]; push_cast; rfl
  | succ k hk ih =>
    rw [defect_succ hn (by omega), Nat.cast_succ, pow_succ (2:ℤ) k]
    have hs := defect_nonneg hn (by omega : 1≤k-n)
    have hl : lucas n (k-n)+1 ≤ (2:ℤ)^(k-n) := by omega
    have hp := mul_le_mul_of_nonneg_right hl (show 0≤(2:ℤ)^(n+1) by positivity)
    rw [← pow_add,show k-n+(n+1)=k+1 by omega,pow_succ (2:ℤ) k] at hp
    linarith only [ih,hp]

theorem dyadic_lower {n k : ℕ} (hn : 2≤n) (hk : 1≤k) (hf : k < 2^n) :
    (2:ℤ)^k < 2*(lucas n k+1) := by
  have h := defect_bound hn hk
  have he : (k:ℤ)<(2:ℤ)^n := by exact_mod_cast hf
  have hp := mul_lt_mul_of_pos_right he (show 0<(2:ℤ)^k by positivity)
  rw [pow_succ] at h
  by_contra! h'
  have hs := mul_le_mul_of_nonneg_right h' (show 0≤(2:ℤ)^n by positivity)
  nlinarith only [h,hp,hs]

end OMA.S_oeis_a127208

namespace OMA.S_oeis_a127208

theorem window_entry {n k i : ℕ} (hn : 2 ≤ n) (hk : n ≤ k+1) (hi : i<n) :
    (window n k)[i]'(by rw [win_len (by omega)]; omega) = lucas n (k+1-n+i) := by
  have hs := shift_entry (k+1-n+i) n i (n-1-i) (by omega) (by omega)
  simpa only [show k+1-n+i+(n-1-i)=k by omega, show i+(n-1-i)=n-1 by omega,
    last_entry (by omega : 0<n)] using hs

theorem interval_rec {n k : ℕ} (hn : 2 ≤ n) (hk : n ≤ k+1) :
    lucas n (k+1) = ∑ j ∈ Finset.Ico (k+1-n) (k+1), lucas n j := by
  have he : window n k = List.ofFn (fun i : Fin n => lucas n (k+1-n+i.val)) := by
    apply List.ext_getElem
    · simp [win_len (by omega : 0<n)]
    · intro i hi _; rw [List.getElem_ofFn]
      exact window_entry hn hk (by simpa [win_len (by omega : 0<n)] using hi)
  rw [lucas_succ,he,List.sum_ofFn,Finset.sum_Ico_eq_sum_range,show k+1-(k+1-n)=n by omega]
  rw [Fin.sum_univ_eq_sum_range (fun i => lucas n (k+1-n+i))]

theorem parameter_order {n m : ℕ} (hn : 2 ≤ n) (hnm : n < m) (k : ℕ) (hk : 1 ≤ k) :
    lucas n k ≤ lucas m k ∧ (n < k → lucas n k < lucas m k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases ha : k ≤ n
    · rw [prefix_eq hk ha,prefix_eq hk (by omega : k ≤ m)]; exact ⟨le_rfl,by omega⟩
    by_cases hb : k ≤ m
    · have h := defect_pos hn (by omega : n < k)
      rw [prefix_eq hk hb]; exact ⟨by omega,fun _ => by omega⟩
    obtain ⟨s,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
    rw [interval_rec hn (by omega),interval_rec (by omega : 2 ≤ m) (by omega)]
    have hcomp : (∑ j ∈ Finset.Ico (s+1-n) (s+1), lucas n j) ≤
        ∑ j ∈ Finset.Ico (s+1-n) (s+1), lucas m j := by
      apply Finset.sum_le_sum
      intro i hi; simp only [Finset.mem_Ico] at hi
      exact (ih i (by omega) (by omega)).1
    have hsub : Finset.Ico (s+1-n) (s+1) ⊆ Finset.Ico (s+1-m) (s+1) := by
      intro i hi; simp only [Finset.mem_Ico] at *; omega
    have hs : (∑ j ∈ Finset.Ico (s+1-n) (s+1), lucas m j) <
        ∑ j ∈ Finset.Ico (s+1-m) (s+1), lucas m j := by
      apply Finset.sum_lt_sum_of_subset hsub (i := s+1-m)
      · simp only [Finset.mem_Ico]; omega
      · simp only [Finset.mem_Ico]; omega
      · exact lucas_pos (by omega) (by omega)
      · intro i hi _; simp only [Finset.mem_Ico] at hi
        exact (lucas_pos (by omega) (by omega)).le
    exact ⟨(hcomp.trans_lt hs).le,fun _ => hcomp.trans_lt hs⟩

end OMA.S_oeis_a127208

namespace OMA.S_oeis_a127208

theorem lucas_law {n : ℕ} (hn : 2≤n) : (fun (n : ℕ) (f : ℕ → ℤ) => ∀ k, f (k+(n+1)) = 2*f (k+n)-f k) n (lucas n) := by
  let doublingLaw : ℕ → (ℕ → ℤ) → Prop := fun (n : ℕ) (f : ℕ → ℤ) => ∀ k, f (k+(n+1)) = 2*f (k+n)-f k
  change doublingLaw n (lucas n)
  intro k
  rw [show k+(n+1)=(k+n)+1 by omega,late hn (by omega),Nat.add_sub_cancel]

theorem law_sub_shift {n : ℕ} {f : ℕ → ℤ} (h : (fun (n : ℕ) (f : ℕ → ℤ) => ∀ k, f (k+(n+1)) = 2*f (k+n)-f k) n f) (s : ℕ) :
    (fun (n : ℕ) (f : ℕ → ℤ) => ∀ k, f (k+(n+1)) = 2*f (k+n)-f k) n (fun k => f (k+s)-f k) := by
  let doublingLaw : ℕ → (ℕ → ℤ) → Prop := fun (n : ℕ) (f : ℕ → ℤ) => ∀ k, f (k+(n+1)) = 2*f (k+n)-f k
  change doublingLaw n (fun k => f (k+s)-f k)
  intro k; dsimp
  rw [show k+(n+1)+s=(k+s)+(n+1) by omega,h (k+s),h k,show k+n+s=k+s+n by omega]; ring

theorem law_linear {n : ℕ} {f g : ℕ → ℤ} (hf : (fun (n : ℕ) (f : ℕ → ℤ) => ∀ k, f (k+(n+1)) = 2*f (k+n)-f k) n f) (hg : (fun (n : ℕ) (f : ℕ → ℤ) => ∀ k, f (k+(n+1)) = 2*f (k+n)-f k) n g) (c : ℤ) :
    (fun (n : ℕ) (f : ℕ → ℤ) => ∀ k, f (k+(n+1)) = 2*f (k+n)-f k) n (fun k => f k + c*g k) := by
  let doublingLaw : ℕ → (ℕ → ℤ) → Prop := fun (n : ℕ) (f : ℕ → ℤ) => ∀ k, f (k+(n+1)) = 2*f (k+n)-f k
  change doublingLaw n (fun k => f k + c*g k)
  intro k; dsimp; rw [hf k,hg k]; ring

theorem period_difference (n e : ℕ) (f : ℕ → ℤ) (hf : (fun (n : ℕ) (f : ℕ → ℤ) => ∀ k, f (k+(n+1)) = 2*f (k+n)-f k) n f) :
    ∃ g : ℕ → ℤ, (fun (n : ℕ) (f : ℕ → ℤ) => ∀ k, f (k+(n+1)) = 2*f (k+n)-f k) n g ∧ ∀ k,
      f (k+2^e*(n+1))-f k = 2^(e+1)*g k := by
  let doublingLaw : ℕ → (ℕ → ℤ) → Prop := fun (n : ℕ) (f : ℕ → ℤ) => ∀ k, f (k+(n+1)) = 2*f (k+n)-f k
  change ∃ g : ℕ → ℤ, doublingLaw n g ∧ ∀ k,
          f (k+2^e*(n+1))-f k = 2^(e+1)*g k
  induction e generalizing f with
  | zero =>
    refine ⟨fun k => f (k+n)-f k,law_sub_shift hf n,?_⟩
    intro k; simp only [pow_zero,one_mul,Nat.zero_add,pow_one]; rw [hf k]; ring
  | succ e ih =>
    obtain ⟨g,hg,hfg⟩:=ih f hf
    obtain ⟨h,hh,hgh⟩:=ih g hg
    refine ⟨fun k => g k+(2:ℤ)^e*h k,law_linear hg hh _,?_⟩
    intro k
    have heq : k+2^(e+1)*(n+1)=k+2^e*(n+1)+2^e*(n+1) := by rw [pow_succ]; ring
    rw [heq]
    have ha := hfg k
    have hb := hfg (k+2^e*(n+1))
    have hc := hgh k
    rw [pow_succ (2:ℤ) e] at ha hb hc
    rw [pow_succ (2:ℤ) (e+1),pow_succ (2:ℤ) e]
    linear_combination ha + hb + (2*(2:ℤ)^e)*hc

theorem mod_period {n : ℕ} (hn : 2≤n) (e k : ℕ) :
    lucas n (k+2^e*(n+1)) ≡ lucas n k [ZMOD (2:ℤ)^(e+1)] := by
  obtain ⟨g,_,h⟩:=period_difference n e (lucas n) (lucas_law hn)
  exact Int.ModEq.symm (Int.modEq_iff_dvd.mpr ⟨g k,h k⟩)

theorem period_residue {n : ℕ} (hn : 2≤n) (e k : ℕ) :
    lucas n k ≡ lucas n (k%(2^e*(n+1))) [ZMOD (2:ℤ)^(e+1)] := by
  let q := 2^e*(n+1)
  have hq : 0<q := by dsimp [q]; positivity
  change lucas n k ≡ lucas n (k%q) [ZMOD (2:ℤ)^(e+1)]
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k<q
    · rw [Nat.mod_eq_of_lt hk]
    have hp := mod_period hn e (k-q)
    change lucas n (k-q+q) ≡ lucas n (k-q) [ZMOD (2:ℤ)^(e+1)] at hp
    rw [Nat.sub_add_cancel (by omega)] at hp
    apply hp.trans
    have hrem : (k-q)%q = k%q := by
      conv_rhs => rw [← Nat.sub_add_cancel (by omega : q≤k), Nat.add_mod_right]
    rw [← hrem]; exact ih (k-q) (by omega)

end OMA.S_oeis_a127208

namespace OMA.S_oeis_a127208

theorem collision_index {n m k j : ℕ} (hn : 2 ≤ n) (hnm : n < m) (hk : n < k)
    (he : lucas n k = lucas m j) : j < k := by
  have h := (parameter_order hn hnm k (by omega)).2 hk
  by_contra! hle
  rcases hle.eq_or_lt with hkj|hkj
  · subst j; omega
  · have := strict_index (by omega : 2 ≤ m) (by omega : 1 ≤ k) hkj; omega

theorem collision_gap {n m k j : ℕ} (hn : 2 ≤ n) (hnm : n < m) (hk : n < k)
    (hj : 1 ≤ j) (he : lucas n k = lucas m j) :
    (2:ℤ)^(n+1)*(2^(k-j)-1) ≤ k*2^(k-j) := by
  have hjk := collision_index hn hnm hk he
  have hl := defect_bound hn (by omega : 1 ≤ k)
  have hu := defect_nonneg (by omega : 2 ≤ m) hj
  rw [he] at hl
  have hm := mul_le_mul_of_nonneg_right (show (2:ℤ)^k-2^j ≤ 2^k-1-lucas m j by omega)
    (show 0 ≤ (2:ℤ)^(n+1) by positivity)
  have h := hm.trans hl
  rw [show (2:ℤ)^k = 2^(k-j)*2^j by rw [← pow_add]; congr 1; omega] at h
  exact (mul_le_mul_iff_of_pos_right (show 0 < (2:ℤ)^j by positivity)).mp (by linear_combination h)

theorem collision_floor {n m k j : ℕ} (hn : 2 ≤ n) (hnm : n < m) (hk : n < k)
    (hj : 1 ≤ j) (he : lucas n k = lucas m j) : 2^n ≤ k := by
  have hjk := collision_index hn hnm hk he
  have hu := defect_nonneg (by omega : 2 ≤ m) hj
  by_contra! h
  have hl:=dyadic_lower hn (by omega : 1 ≤ k) h
  rw [he] at hl
  have hp : (2:ℤ)^(j+1) ≤ 2^k := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [pow_succ] at hp; omega

theorem collision_mod {n m k j : ℕ} (hn : 2 ≤ n) (hnm : n < m)
    (he : lucas n k = lucas m j) (e : ℕ) :
    lucas n (k%(2^e*(n+1))) ≡ lucas m (j%(2^e*(m+1))) [ZMOD (2:ℤ)^(e+1)] := by
  have h := (period_residue hn e k).symm; rw [he] at h
  exact h.trans (period_residue (by omega) e j)

theorem equal_parity {n k : ℕ} (hn : 2 ≤ n) :
    Even (lucas n k) ↔ Even n ∧ n+1 ∣ k := by
  have h := period_residue hn 0 k
  simp only [pow_zero, one_mul, Nat.zero_add,pow_one] at h
  have hv : Even (lucas n k) ↔ Even (lucas n (k%(n+1))) := by
    change lucas n k % 2 = lucas n (k%(n+1)) % 2 at h
    rw [Int.even_iff,Int.even_iff,h]
  rw [hv]
  by_cases hd : n+1 ∣ k
  · rw [Nat.mod_eq_zero_of_dvd hd,lucas_zero]; simp [hd]
  · have hj : 1 ≤ k%(n+1) := by
      have h' : k%(n+1) ≠ 0 := fun h0 => hd (Nat.dvd_of_mod_eq_zero h0)
      omega
    have hu := Nat.mod_lt k (show 0<n+1 by omega)
    rw [prefix_eq hj (by omega)]
    have h2 : Even ((2:ℤ)^(k%(n+1))) := Even.pow_of_ne_zero (by decide) (by omega)
    simp [hd]; omega

end OMA.S_oeis_a127208

namespace OMA.R_oeis_a127208_R1

open OMA.S_oeis_a127208

/- A finite arithmetic screen on a proposed pair of late indices. The gap
inequality holds at every scale, and the last line takes the period modulo 16. -/
/-- Classify the late surviving overlaps of neighboring orders. -/
def H1 : Prop := ∀ n k j : ℕ, 2 ≤ n → (fun (n m k j : ℕ) => m < j ∧ j < k ∧ 2^n ≤ k ∧ (2:ℤ)^(n+1)*(2^(k-j)-1) ≤ k*2^(k-j) ∧ lucas n (k%(8*(n+1))) ≡ lucas m (j%(8*(m+1))) [ZMOD 16]) n (n+1) k j →
  lucas n k = lucas (n+1) j →
  (n=2 ∧ lucas n k=11) ∨ (n=3 ∧ lucas n k=5071)

/-- Rule out late surviving overlaps when the two orders differ by at least two. -/
def H2 : Prop := ∀ n m k j : ℕ, 2 ≤ n → n+2 ≤ m →
  (fun (n m k j : ℕ) => m < j ∧ j < k ∧ 2^n ≤ k ∧ (2:ℤ)^(n+1)*(2^(k-j)-1) ≤ k*2^(k-j) ∧ lucas n (k%(8*(n+1))) ≡ lucas m (j%(8*(m+1))) [ZMOD 16]) n m k j → lucas n k ≠ lucas m j

theorem passed {n m k j : ℕ} (hn : 2 ≤ n) (hnm : n < m) (hk : n < k)
    (hj : m < j) (he : lucas n k = lucas m j) : (fun (n m k j : ℕ) => m < j ∧ j < k ∧ 2^n ≤ k ∧ (2:ℤ)^(n+1)*(2^(k-j)-1) ≤ k*2^(k-j) ∧ lucas n (k%(8*(n+1))) ≡ lucas m (j%(8*(m+1))) [ZMOD 16]) n m k j := by
  let screen : ℕ → ℕ → ℕ → ℕ → Prop := fun (n m k j : ℕ) => m < j ∧ j < k ∧ 2^n ≤ k ∧ (2:ℤ)^(n+1)*(2^(k-j)-1) ≤ k*2^(k-j) ∧ lucas n (k%(8*(n+1))) ≡ lucas m (j%(8*(m+1))) [ZMOD 16]
  change screen n m k j
  refine ⟨hj,collision_index hn hnm hk he,collision_floor hn hnm hk (by omega) he,
    collision_gap hn hnm hk (by omega) he,?_⟩
  simpa only [show (2:ℕ)^3=8 by decide,show (2:ℤ)^(3+1)=16 by decide] using collision_mod hn hnm he 3

theorem necessary (h : type_of% @OMA.S_oeis_a127208.main) : H1 ∧ H2 := by
  let screen : ℕ → ℕ → ℕ → ℕ → Prop := fun (n m k j : ℕ) => m < j ∧ j < k ∧ 2^n ≤ k ∧ (2:ℤ)^(n+1)*(2^(k-j)-1) ≤ k*2^(k-j) ∧ lucas n (k%(8*(n+1))) ≡ lucas m (j%(8*(m+1))) [ZMOD 16]
  have far {n m k j : ℕ} (hn : 2 ≤ n) (hnm : n < m) (hs : screen n m k j)
      (he : lucas n k = lucas m j) :
      (n=2 ∧ m=3 ∧ lucas n k=11) ∨ (n=3 ∧ m=4 ∧ lucas n k=5071) := by
    have hj := hs.1
    have hv := strict_index (by omega : 2 ≤ m) (by omega : 1 ≤ m) hj
    rw [prefix_eq (by omega) le_rfl,← he] at hv
    rcases h n m k j hn hnm (by have := hs.2.1; omega) (by omega) he with hm|h23|h34
    · obtain ⟨i,_,him,hi⟩:=hm
      have hp : (2:ℤ)^i ≤ 2^m := pow_le_pow_right₀ (by norm_num) him
      omega
    · rcases h23 with ⟨rfl,rfl,h7|h11⟩
      · norm_num at hv; omega
      · exact Or.inl ⟨rfl,rfl,h11⟩
    · exact Or.inr h34
  constructor
  · intro n k j hn hs he
    rcases far hn (by omega : n < n+1) hs he with h2|h3
    · exact Or.inl ⟨h2.1,h2.2.2⟩
    · exact Or.inr ⟨h3.1,h3.2.2⟩
  · intro n m k j hn hm hs he
    rcases far hn (by omega : n < m) hs he with h2|h3 <;> omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a127208.main := by
  intro h1 h2 n m k j hn hm hk hj he
  by_cases hk' : k ≤ n
  · exact Or.inl ⟨k,hk,by omega,prefix_eq hk hk'⟩
  by_cases hj' : j ≤ m
  · exact Or.inl ⟨j,hj,hj',he.trans (prefix_eq hj hj')⟩
  have hs := passed hn hm (by omega) (by omega) he
  by_cases hn' : m=n+1
  · subst m
    rcases h1 n k j hn hs he with ⟨rfl,h11⟩|⟨rfl,h5071⟩
    · exact Or.inr (Or.inl ⟨rfl,rfl,Or.inr h11⟩)
    · exact Or.inr (Or.inr ⟨rfl,rfl,h5071⟩)
  · exact False.elim (h2 n m k j hn (by omega) hs he)

end OMA.R_oeis_a127208_R1
