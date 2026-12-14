import OMAReductions.R_oeis_a380494_R1

namespace DigitMultiple
open OMA.S_oeis_a380494

noncomputable abbrev x (i : ℕ) := a (i+1)
def S (n : ℕ) := (Nat.digits 10 n).sum
abbrev D (n : ℕ) := S n + 1

theorem terms_length (k : ℕ) : (terms k).length = k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

private theorem stable {k n m : ℕ} (hkn : k ≤ n) (hm : m < k+1) :
    (terms n).reverse.getD m 0 = (terms k).reverse.getD m 0 := by
  induction n, hkn using Nat.le_induction with
  | base => rfl
  | succ n h ih =>
    rw [terms, List.reverse_cons, List.getD_append, ih]
    simp [terms_length]; omega

theorem x0 : x 0 = 1 := by rw [x,a,if_neg (by decide),stable (k:=0) (by decide) (by decide)]; rfl

theorem termStep (k : ℕ) : x (k+1) = next (terms k) := by
  rw [x,a,if_neg (by omega),stable (k := k+1) (by omega) (by omega)]
  rw [terms, List.reverse_cons, List.getD_append_right]
  · simp [terms_length,List.getD]
  · simp [terms_length]

theorem memTerms (k m : ℕ) : m ∈ terms k ↔ ∃ i ≤ k, x i = m := by
  induction k with
  | zero => simp [terms,x0,eq_comm]
  | succ k ih =>
    rw [terms,List.mem_cons,← termStep,ih]
    constructor
    · rintro (rfl|⟨i,hi,he⟩)
      · exact ⟨k+1,le_rfl,rfl⟩
      · exact ⟨i,by omega,he⟩
    · rintro ⟨i,hi,he⟩
      rcases le_or_gt i k with h|h
      · exact Or.inr ⟨i,h,he⟩
      · exact Or.inl (by simpa [show i=k+1 by omega] using he.symm)

private theorem head (k : ℕ) : (terms k).headD 0 = x k := by
  cases k with
  | zero => exact x0.symm
  | succ k => exact (termStep k).symm

def Eligible (k m : ℕ) := 0 < m ∧ (∀ i ≤ k, x i ≠ m) ∧ D (x k) ∣ m

theorem stepEq (k : ℕ) : x (k+1) = sInf {m | Eligible k m} := by
  rw [termStep,next,head]
  congr 1
  ext m
  simp [Eligible,D,S,memTerms]

theorem greedyLe {k m : ℕ} (h : Eligible k m) : x (k+1) ≤ m := by rw [stepEq]; exact Nat.sInf_le h

noncomputable def maxPrefix (i : ℕ) := (Finset.range (i+1)).sup x

theorem lePrefix {i k : ℕ} (h : k ≤ i) : x k ≤ maxPrefix i :=
  Finset.le_sup (f := x) (Finset.mem_range.mpr (by omega))

theorem step (k : ℕ) : Eligible k (x (k+1)) := by
  rw [stepEq]; apply Nat.sInf_mem (s:={m | Eligible k m})
  have hd : 0 < D (x k) := Nat.succ_pos _
  have hle := Nat.le_mul_of_pos_left (maxPrefix k+1) hd
  exact ⟨D (x k)*(maxPrefix k+1),Nat.mul_pos hd (by omega),
    fun j hj he => (show maxPrefix k < _ by omega).not_ge (he ▸ lePrefix hj),dvd_mul_right _ _⟩

theorem xpos (k : ℕ) : 0 < x k := by
  cases k with
  | zero => rw [x0]; decide
  | succ k => exact (step k).1

theorem xinj : Function.Injective x := by
  have before (i j : ℕ) (h : i < j) : x i ≠ x j := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    exact (step j).2.1 i (by omega)
  exact fun i j he => le_antisymm (le_of_not_gt (fun h => before j i h he.symm))
    (le_of_not_gt (fun h => before i j h he))

theorem sum_low {b : ℕ} (hb : b < 10) (u : ℕ) : S (b+10*u) = b+S u := by
  by_cases nz : b ≠ 0 ∨ u ≠ 0
  · simp [S,Nat.digits_add 10 (by decide) b u hb nz]
  · push Not at nz
    simp [nz.1,nz.2,S]

theorem splitDigits {k lo hi : ℕ} (h : lo < 10^k) : S (lo + 10^k*hi) = S lo + S hi := by
  induction k generalizing lo hi with
  | zero => simp_all [S]
  | succ k ih =>
    have hl : lo/10 < 10^k := by rw [pow_succ] at h; omega
    have re : lo = lo%10 + 10*(lo/10) := (Nat.mod_add_div _ _).symm
    calc S (lo+10^(k+1)*hi) = S (lo%10 + 10*(lo/10+10^k*hi)) := by congr 1; rw [pow_succ]; nlinarith
         _ = lo%10 + (S (lo/10) + S hi) := by rw [sum_low (Nat.mod_lt _ (by decide)),ih hl]
         _ = S lo + S hi := by
           conv_rhs => rw [re,sum_low (Nat.mod_lt _ (by decide))]
           omega

theorem complement {k u v : ℕ} (h : u+v+1=10^k) : S u + S v = 9*k := by
  induction k generalizing u v with
  | zero => simp_all [S]
  | succ k ih =>
    rw [pow_succ] at h
    have hlow : u%10+v%10 = 9 := by omega
    have hhi : u/10+v/10+1 = 10^k := by omega
    have low (n : ℕ) : S n = n%10+S (n/10) := by
      calc S n = S (n%10+10*(n/10)) := congrArg S (Nat.mod_add_div n 10).symm
           _ = _ := sum_low (Nat.mod_lt _ (by decide)) _
    have := ih hhi
    rw [low u,low v]
    omega

theorem witness_sum {k d : ℕ} (hp : 0 < d) (hd : d ≤ 10^k) : S (d*(10^k-1)) = 9*k := by
  have hten : 0 < 10^k := pow_pos (by decide) _
  have he : d*(10^k-1) = (10^k-d) + 10^k*(d-1) := by
    have h1 := Nat.sub_add_cancel hd
    have h2 := Nat.sub_add_cancel (show 1 ≤ d by omega)
    have h3 := Nat.sub_add_cancel (show 1 ≤ 10^k by omega)
    nlinarith
  rw [he,splitDigits (by omega)]
  exact complement (by omega)

theorem sum_bound {k n : ℕ} (hn : n < 10^k) : S n ≤ 9*k := by
  have h := complement (k:=k) (u:=n) (v:=10^k-n-1) (by omega)
  omega

def rep : ℕ → ℕ
  | 0 => 0
  | k+1 => 1+10*rep k

theorem rep_id (k : ℕ) : 9*rep k+1=10^k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [rep,pow_succ,← ih]; ring

theorem rep_sum (k : ℕ) : S (rep k)=k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [rep,sum_low (by decide),ih]; omega

theorem rep_pos {k : ℕ} (hk : 0 < k) : 0 < rep k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'; simp [rep]

theorem exp_bound (k : ℕ) (hk : 2 ≤ k) : 18*k+1 < 10^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ]; omega

theorem hit_trigger {i d : ℕ} (eq : D (x i) = d) (absent : ∀ j, x j ≠ d) : False := by
  have up := greedyLe (k:=i) (m:=d) ⟨by rw [← eq]; exact Nat.succ_pos _,fun j _ => absent j,eq ▸ dvd_refl _⟩
  have hd := (step i).2.2
  rw [eq] at hd
  exact absent (i+1) (le_antisymm up (Nat.le_of_dvd (xpos _) hd))

theorem powers_ten_occur (t : ℕ) (ht : 2 ≤ t) : ∃ i, x i = 10^t := by
  by_contra! absent
  let k := rep t
  have hvalue : 9*k+1=10^t := rep_id _
  have kbig : 2 ≤ k := by
    have h : 10^2 ≤ 10^t := Nat.pow_le_pow_right (by decide) ht
    norm_num at h
    omega
  have scale := exp_bound k kbig
  have forbidden {i : ℕ} (eq : S (x i) = 9*k) : False :=
    hit_trigger (i:=i) (d:=10^t) (by exact (congrArg (·+1) eq).trans hvalue) absent
  have limited {i : ℕ} (bound : D (x i) ≤ 18*k+1) : x (i+1) < 10^(2*k) := by
    let d := D (x i)
    have dp : 0 < d := Nat.succ_pos _
    have lt : d < 10^k := lt_of_le_of_lt bound scale
    have ten : 1 < 10^k := by omega
    let v := d*(10^k-1)
    have sumv : S v = 9*k := witness_sum dp lt.le
    have up := greedyLe (k:=i) (m:=v) ⟨Nat.mul_pos dp (by omega),
      fun j _ he => forbidden (he ▸ sumv), dvd_mul_right _ _⟩
    have hlt : v < 10^k*10^k := Nat.mul_lt_mul_of_lt_of_lt lt (by omega)
    rw [two_mul,pow_add]; exact up.trans_lt hlt
  have Dbound (i : ℕ) : D (x i) ≤ 18*k+1 := by
    induction i with
    | zero => rw [x0]; change 2 ≤ _; omega
    | succ i ih => have h := sum_bound (limited ih); dsimp [D]; omega
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 ((Filter.tendsto_atTop.1 xinj.nat_tendsto_atTop) (10^(2*k)))
  exact (limited (Dbound N)).not_ge (hN (N+1) (by omega))

theorem sum_shift {r : ℕ} (hr : 0 < r) (j : ℕ) : S (10^j*r)=S r := by
  simp [S,Nat.digits_base_pow_mul (by decide : 1 < 10) hr]

private theorem timesOfLarge {r : ℕ} (hr : 0 < r) (all : ∀ t, 2 ≤ t → ∃ j, x j = 10^t*r)
    (N : ℕ) : ∃ j ≥ N, D (x j) = S r+1 := by
  let t := maxPrefix N+2
  obtain ⟨j,hj⟩ := all t (by dsimp [t]; omega)
  have p : t < 10^t := Nat.lt_pow_self (by decide)
  have hle := Nat.le_mul_of_pos_right (10^t) hr
  refine ⟨j,?_,by rw [hj]; exact congrArg (·+1) (sum_shift hr _)⟩
  by_contra! h
  have := lePrefix (i:=N) h.le
  have less : maxPrefix N < t := by dsimp [t]; omega
  omega

theorem occurs_of_frequent {d m : ℕ} (hm : 0 < m) (hd : d ∣ m)
    (hits : ∀ N, ∃ j ≥ N, D (x j)=d) : ∃ i, x i=m := by
  by_contra! missing
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 ((Filter.tendsto_atTop.1 xinj.nat_tendsto_atTop) (m+1))
  obtain ⟨j,hj,he⟩ := hits N
  have up := greedyLe (k:=j) (m:=m) ⟨hm,fun i _ => missing i,he ▸ hd⟩
  have := hN (j+1) (by omega)
  omega

theorem all_pos (m : ℕ) (hm : 0 < m) : ∃ i, x i=m := by
  have two : ∀ n, 0 < n → 2 ∣ n → ∃ i, x i=n := by
    intro n hn h2
    apply occurs_of_frequent hn h2
    exact timesOfLarge (r:=1) (by decide) (by simpa using powers_ten_occur)
  by_cases h : m=1
  · exact ⟨0,x0.trans h.symm⟩
  have rp := rep_pos (show 0 < m-1 by omega)
  apply occurs_of_frequent hm (dvd_refl _)
  intro N
  obtain ⟨j,hj,he⟩ := timesOfLarge (r:=rep (m-1)) rp (fun t ht => two _ (Nat.mul_pos (by positivity) rp) (by
    apply dvd_mul_of_dvd_left _ _
    obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
    rw [pow_succ]; exact dvd_mul_of_dvd_right (by decide : 2 ∣ 10) _)) N
  exact ⟨j,hj,by rw [he,rep_sum]; omega⟩

end DigitMultiple

open DigitMultiple OMA.S_oeis_a380494 in
theorem OMA.solution : OMA.R_oeis_a380494_R1.H1 := by
  refine ⟨?_,?_,?_⟩
  · intro i hi
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ i from hi)
    exact xpos _
  · intro i hi j hj e
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ i from hi)
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ j from hj)
    exact congrArg (·+1) (xinj e)
  · intro m hm
    obtain ⟨i,hi⟩ := all_pos m (show 1 ≤ m from hm)
    exact ⟨i+1,by simp,hi⟩

