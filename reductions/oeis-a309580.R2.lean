import OMAStatements.S_oeis_a309580

-- Pell zeros and Moree's rank densities, @vick33.
namespace OMA.R_oeis_a309580_R2
open OMA.S_oeis_a309580 Filter Finset

open scoped Classical

/-- Moree 1996, Theorem 3, D=2 and e=0. -/
def H1 : Prop := Tendsto (fun N : ℕ => ((((range (N+1)).filter fun p => p.Prime ∧ Odd (sInf {i : ℕ | 0 < i ∧ p ∣ pell i})).card) : ℝ) / tot N) atTop (nhds (7/24))

/-- Complement of the e=0 and e=1 classes in the same theorem. -/
def H2 : Prop := Tendsto (fun N : ℕ => ((((range (N+1)).filter fun p => p.Prime ∧ (fun r => 4 ∣ r) (sInf {i : ℕ | 0 < i ∧ p ∣ pell i})).card) : ℝ) / tot N)
    atTop (nhds (5/12))

section
private lemma step (p n : ℕ) :
    ((pell ((n+1)+1) : ZMod p) - pell (n+1))=((pell (n+1) : ZMod p) - pell n)+2*(pell n : ZMod p) ∧ (pell (n+1) : ZMod p)=((pell (n+1) : ZMod p) - pell n)+(pell n : ZMod p) := by
  rw [pell]
  push_cast
  constructor <;> ring

private lemma addition (p n m : ℕ) :
    ((pell ((n+m)+1) : ZMod p) - pell (n+m))=((pell (n+1) : ZMod p) - pell n)*((pell (m+1) : ZMod p) - pell m)+2*(pell n : ZMod p)*(pell m : ZMod p) ∧
    (pell (n+m) : ZMod p)=((pell (n+1) : ZMod p) - pell n)*(pell m : ZMod p)+(pell n : ZMod p)*((pell (m+1) : ZMod p) - pell m) := by
  induction m with
  | zero => simp [pell]
  | succ m ih =>
    change ((pell (((n+m)+1)+1) : ZMod p) - pell ((n+m)+1))=_ ∧ (pell ((n+m)+1) : ZMod p)=_
    rw [(step p (n+m)).1,(step p (n+m)).2,(step p m).1,(step p m).2,ih.1,ih.2]
    constructor <;> ring

private lemma pellNorm (p n : ℕ) :
    ((pell (n+1) : ZMod p) - pell n)^2-2*(pell n : ZMod p)^2=(-1:ZMod p)^n := by
  induction n with
  | zero => simp [pell]
  | succ n ih =>
    rw [(step p n).1,(step p n).2,pow_succ (-1:ZMod p) n,← ih]
    ring

private lemma scalarPow (p r : ℕ) (h : (pell r : ZMod p)=0) (t : ℕ) :
    ((pell ((r*t)+1) : ZMod p) - pell (r*t))=((pell (r+1) : ZMod p) - pell r)^t ∧ (pell (r*t) : ZMod p)=0 := by
  induction t with
  | zero => simp [pell]
  | succ t ih =>
    rw [Nat.mul_succ,(addition p (r*t) r).1,(addition p (r*t) r).2,ih.1,ih.2,h,pow_succ]
    simp

private lemma yzero (p n : ℕ) : (pell n : ZMod p)=0 ↔ p ∣ pell n := by
  exact ZMod.natCast_eq_zero_iff _ _

private lemma state (p n : ℕ) :
    (pell n % p=0 ∧ pell (n+1)%p=1%p) ↔ (pell n : ZMod p)=0 ∧ ((pell (n+1) : ZMod p) - pell n)=1 := by
  have h : pell (n+1)%p=1%p ↔ (pell (n+1):ZMod p)=1 := by
    simpa [Nat.ModEq] using (ZMod.natCast_eq_natCast_iff (pell (n+1)) 1 p).symm
  rw [h,←Nat.dvd_iff_mod_eq_zero,← yzero]
  constructor <;> rintro ⟨hy,hx⟩ <;> refine ⟨hy,?_⟩
  · change (pell (n+1) : ZMod p)=1 at hx
    simpa only [hy,sub_zero] using hx
  · simpa only [hy,sub_zero] using hx

/-- If the scalar at the first positive zero has order s, the full period is r*s. -/
private lemma period_value (p r s : ℕ) (hr : 0<r) (hs : 0<s)
    (hz : ∀ n, p ∣ pell n ↔ r ∣ n)
    (ho : ∀ t : ℕ, ((pell (r+1) : ZMod p) - pell r)^t=1 ↔ s ∣ t) : per p=r*s := by
  have hy : (pell r : ZMod p)=0 := (yzero p r).2 ((hz r).2 dvd_rfl)
  have iff' (n : ℕ) : (pell n%p=0 ∧ pell (n+1)%p=1%p) ↔ r*s ∣ n := by
    rw [state]
    constructor
    · rintro ⟨h0,h1⟩
      obtain ⟨t,rfl⟩ := (hz n).1 ((yzero p n).1 h0)
      rw [(scalarPow p r hy t).1] at h1
      exact Nat.mul_dvd_mul_left r ((ho t).1 h1)
    · rintro ⟨t,rfl⟩
      rw [Nat.mul_assoc]
      exact ⟨(scalarPow p r hy (s*t)).2, (scalarPow p r hy (s*t)).1.trans
        ((ho _).2 (dvd_mul_right _ _))⟩
  have self : r*s ∈ {n : ℕ | 0<n ∧ pell n%p=0 ∧ pell (n+1)%p=1%p} :=
    ⟨Nat.mul_pos hr hs,(iff' _).2 dvd_rfl⟩
  apply le_antisymm (Nat.sInf_le self)
  have hm := Nat.sInf_mem (Set.nonempty_of_mem self)
  exact Nat.le_of_dvd hm.1 ((iff' _).1 hm.2)

private lemma zero_count (p r s : ℕ) (hr : 0<r) (hper : per p=r*s)
    (hz : ∀ n, p ∣ pell n ↔ r ∣ n) : zeros p=s := by
  classical
  unfold zeros
  rw [hper]
  have fin : (range (r*s)).filter (fun n => p ∣ pell n)=(range s).image (fun t => r*t) := by
    ext n
    constructor
    · intro h
      obtain ⟨hn,hd⟩ := mem_filter.mp h
      obtain ⟨t,rfl⟩ := (hz _).1 hd
      exact mem_image.mpr ⟨t,mem_range.mpr (Nat.lt_of_mul_lt_mul_left (mem_range.mp hn)),rfl⟩
    · intro h
      obtain ⟨t,ht,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp ht) hr),
        (hz _).2 (dvd_mul_right _ _)⟩
  rw [fin,card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hr h),card_range]


/-- The state consists of the Pell number and its companion, with the update acting invertibly. -/
private lemma cancel_step (p i j : ℕ) (hx : ((pell ((i+1)+1) : ZMod p) - pell (i+1))=((pell ((j+1)+1) : ZMod p) - pell (j+1)))
    (hy : (pell (i+1) : ZMod p)=(pell (j+1) : ZMod p)) : ((pell (i+1) : ZMod p) - pell i)=((pell (j+1) : ZMod p) - pell j) ∧ (pell i : ZMod p)=(pell j : ZMod p) := by
  rw [(step p i).1,(step p j).1] at hx
  rw [(step p i).2,(step p j).2] at hy
  constructor
  · linear_combination 2*hy-hx
  · linear_combination hx-hy

private lemma back (p i k : ℕ) (hx : ((pell (i+1) : ZMod p) - pell i)=((pell ((k+i)+1) : ZMod p) - pell (k+i)))
    (hy : (pell i : ZMod p)=(pell (k+i) : ZMod p)) : (pell 0 : ZMod p)=(pell k : ZMod p) := by
  induction i with
  | zero => simpa using hy
  | succ i ih =>
    obtain ⟨hx',hy'⟩ := cancel_step p i (k+i) hx hy
    exact ih hx' hy'

/-- All zeros are precisely the multiples of the first positive zero. -/
theorem rank_divisor (p : ℕ) (hp : p.Prime) :
    let r := sInf {i : ℕ | 0 < i ∧ p ∣ pell i}
    0 < r ∧ ∀ n : ℕ, p ∣ pell n ↔ r ∣ n := by
  let r := (sInf {i : ℕ | 0 < i ∧ p ∣ pell i})
  change 0<r ∧ ∀ n : ℕ, p ∣ pell n ↔ r ∣ n
  let _ : Fact p.Prime := ⟨hp⟩
  have _ : NeZero p := ⟨hp.ne_zero⟩
  let f (n : ℕ) := (((pell (n+1) : ZMod p) - pell n),(pell n : ZMod p))
  obtain ⟨i,j,hij,he⟩ := Finite.exists_ne_map_eq_of_infinite f
  have exist (i j : ℕ) (h : i<j) (he : f i=f j) :
      ∃ k : ℕ, 0<k ∧ p ∣ pell k := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt h)
    subst j
    have hc := back p i k (by simpa [f,Nat.add_comm] using congrArg Prod.fst he)
      (by simpa [f,Nat.add_comm] using congrArg Prod.snd he)
    exact ⟨k,by omega,(yzero p k).1 (by simpa [pell] using hc.symm)⟩
  have hex : ∃ k : ℕ, 0<k ∧ p ∣ pell k := by
    rcases lt_or_gt_of_ne hij with h|h
    · exact exist i j h he
    · exact exist j i h he.symm
  have hmin : r ∈ {n : ℕ | 0<n ∧ p ∣ pell n} := Nat.sInf_mem hex
  have hr := hmin.1
  have hy : (pell (r) : ZMod p)=0 := (yzero _ _).2 hmin.2
  have hxn : ((pell ((r)+1) : ZMod p) - pell (r))≠0 := by
    intro h
    have := pellNorm p (r)
    rw [h] at this
    simp only [hy,zero_pow (by decide : 2≠0),mul_zero,sub_zero] at this
    exact (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) this.symm
  refine ⟨hr,fun n => ⟨fun hn => ?_,fun hn => ?_⟩⟩
  · have h0 := (yzero p n).2 hn
    have hsplit : r*(n/r)+n%r=n := by simpa [Nat.add_comm] using Nat.mod_add_div n (r)
    rw [← hsplit,(addition p _ _).2,(scalarPow p _ hy _).1,(scalarPow p _ hy _).2] at h0
    simp [hxn] at h0
    have hmod := Nat.mod_lt n hr
    by_contra hn
    have hn' : 0<n%r := by
      by_contra! h
      exact hn (Nat.dvd_of_mod_eq_zero (by omega))
    have hm : n%r ∈ {m : ℕ | 0 < m ∧ p ∣ pell m} := ⟨hn',(yzero _ _).1 h0⟩
    exact (not_le_of_gt hmod) (Nat.sInf_le hm)
  · obtain ⟨t,rfl⟩ := hn
    exact (yzero _ _).1 (scalarPow p _ hy t).2

/-- An odd rank produces four zeros, rank 2 modulo 4 produces one, and rank 0 modulo 4 produces two. -/
theorem classify (p : ℕ) (hp : p.Prime) (hg : 2<p) :
    let r := sInf {i : ℕ | 0 < i ∧ p ∣ pell i}
    zeros p = if r%2=1 then 4 else if r%4=2 then 1 else 2 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact (2<p) := ⟨hg⟩
  let r := (sInf {i : ℕ | 0 < i ∧ p ∣ pell i})
  obtain ⟨hr,hz⟩ := rank_divisor p hp
  have hy : (pell r : ZMod p)=0 := (yzero _ _).2 ((hz r).2 dvd_rfl)
  have he (s : ℕ) (hs : 0<s) (ho : orderOf ((pell (r+1) : ZMod p) - pell r)=s) : zeros p=s := by
    apply zero_count p r s hr _ hz
    exact period_value p r s hr hs hz (fun t => ho ▸ orderOf_dvd_iff_pow_eq_one.symm)
  change zeros p=if r%2=1 then 4 else if r%4=2 then 1 else 2
  split_ifs with hodd htwo
  · have hnorm := pellNorm p r
    rw [hy, (Nat.odd_iff.mpr hodd).neg_one_pow] at hnorm
    simp only [zero_pow (by decide : 2≠0),mul_zero,sub_zero] at hnorm
    apply he 4 (by decide)
    rw [hy, sub_zero]
    apply orderOf_eq_prime_pow (p:=2) (n:=1)
    · simpa [hnorm] using (ZMod.neg_one_ne_one (n:=p))
    · change (pell (r+1) : ZMod p)^4=1
      calc
        (pell (r+1) : ZMod p)^4=((pell (r+1) : ZMod p)^2)^2 := by ring
        _=1 := by rw [hnorm]; norm_num
  all_goals
    let m := r/2
    have hm : m+m=r := by dsimp [m]; omega
    have hmpos : 0 < m := by dsimp [m,r] at *; omega
    have hne : (pell m : ZMod p)≠0 := by
      intro h
      have hh := Nat.le_of_dvd hmpos ((hz m).1 ((yzero _ _).1 h))
      dsimp [m,r] at *; omega
    have hadd := (addition p m m).2
    rw [hm,hy] at hadd
    have h2 : (2:ZMod p)≠0 := by
      intro e
      have d := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using e)
      have := Nat.le_of_dvd (by decide : 0<2) d
      omega
    have hx : ((pell (m+1) : ZMod p) - pell m)=0 := by
      have hprod : 2*((pell (m+1) : ZMod p) - pell m)*(pell m : ZMod p)=0 := by linear_combination -hadd
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hne)).resolve_left h2
    have hx2 := (addition p m m).1
    rw [hm,hx] at hx2
    have hn := pellNorm p m
    rw [hx] at hn
    have hs : ((pell (r+1) : ZMod p) - pell r) = -((-1:ZMod p)^m) := by linear_combination hx2-hn
  · have hmod : m%2=1 := by dsimp [m]; omega
    rw [(Nat.odd_iff.mpr hmod).neg_one_pow, neg_neg] at hs
    apply he 1 (by decide)
    simp [hs]
  · have hm2 : Even m := Nat.even_iff.mpr (by dsimp [m]; omega)
    rw [hm2.neg_one_pow] at hs
    apply he 2 (by decide)
    rw [hs]
    apply orderOf_eq_prime (p:=2)
    · norm_num
    · exact ZMod.neg_one_ne_one


theorem zeros_one_iff (p : ℕ) (hp : p.Prime) : zeros p=1 ↔ (sInf {i : ℕ | 0 < i ∧ p ∣ pell i})%4=2 := by
  rcases hp.eq_two_or_odd with ht|ho
  · subst p
    have hr : (sInf {i : ℕ | 0 < i ∧ 2 ∣ pell i})=2 := by
      obtain ⟨hr,h⟩ := rank_divisor 2 Nat.prime_two
      have hh := (h 2).1 (by decide)
      have hd := Nat.le_of_dvd (by decide : 0<2) hh
      have hne : (sInf {i : ℕ | 0 < i ∧ 2 ∣ pell i})≠1 := by
        intro he
        have hbad := (h 1).2 (by simp [he])
        exact (by decide : ¬2 ∣ pell 1) hbad
      omega
    have hh := (rank_divisor 2 Nat.prime_two).2
    rw [hr] at hh
    have hper : per 2=2*1 := period_value 2 2 1 (by decide) (by decide) hh (by
      intro t
      have he : ((pell (2+1) : ZMod 2) - pell 2)=1 := by decide
      simp [he])
    simp [hr,zero_count 2 2 1 (by decide) hper hh]
  · have hg : 2<p := by have := hp.two_le; omega
    rw [classify p hp hg]
    split_ifs <;> omega

private lemma split_counts (N : ℕ) :
    cnt N+(((range (N+1)).filter fun p => p.Prime ∧ Odd (sInf {i : ℕ | 0 < i ∧ p ∣ pell i})).card)+(((range (N+1)).filter fun p => p.Prime ∧ (fun r => 4 ∣ r) (sInf {i : ℕ | 0 < i ∧ p ∣ pell i})).card)=tot N := by
  classical
  simp only [cnt,tot,Finset.card_filter,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases prime : p.Prime
  · have h := zeros_one_iff _ prime
    by_cases ho : Odd (sInf {i : ℕ | 0 < i ∧ p ∣ pell i})
    · have hv := Nat.odd_iff.mp ho
      have hz : zeros p≠1 := by omega
      have hfour : ¬4 ∣ (sInf {i : ℕ | 0 < i ∧ p ∣ pell i}) := by omega
      simp [prime,ho,hz,hfour]
    · have hv := Nat.odd_iff.not.mp ho
      by_cases hf : 4 ∣ (sInf {i : ℕ | 0 < i ∧ p ∣ pell i})
      · have hz : zeros p≠1 := by omega
        simp [prime,ho,hz,hf]
      · have hz : zeros p=1 := by omega
        simp [prime,ho,hz,hf]
  · simp [prime]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a309580.main := by
  intro h1 h2
  have hc : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (nhds 1) := tendsto_const_nhds
  have h := (hc.sub h1).sub h2
  norm_num at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 2] with N hN
  have ht : 0 < tot N := by
    apply Finset.card_pos.mpr
    exact ⟨2,mem_filter.mpr ⟨mem_range.mpr (by omega),Nat.prime_two⟩⟩
  have ht' : (tot N:ℝ)≠0 := by positivity
  have hs : (cnt N:ℝ)+(((range (N+1)).filter fun p => p.Prime ∧ Odd (sInf {i : ℕ | 0 < i ∧ p ∣ pell i})).card)+(((range (N+1)).filter fun p => p.Prime ∧ (fun r => 4∣r) (sInf {i : ℕ | 0 < i ∧ p ∣ pell i})).card)=tot N := by
    exact_mod_cast split_counts N
  change 1-((((range (N+1)).filter fun p => p.Prime ∧ Odd (sInf {i : ℕ | 0 < i ∧ p ∣ pell i})).card):ℝ)/tot N-(((range (N+1)).filter fun p => p.Prime ∧ (fun r => 4∣r) (sInf {i : ℕ | 0 < i ∧ p ∣ pell i})).card)/tot N=(cnt N:ℝ)/tot N
  field_simp
  linarith

end
end OMA.R_oeis_a309580_R2
