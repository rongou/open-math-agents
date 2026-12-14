import OMAReductions.R_oeis_a387947_R2_H1_R1

/-! A387947: separate certified finite search from the pure-power and mixed
factor cases. For a prime power, cancel the common power from both shifts
before imposing a single unsigned or signed congruence. For mixed moduli
search a triangle of symmetric prime pairs. An unbounded family in every
odd divisibility class can be removed from the mixed residual. -/
-- Credit: @Deldor14
namespace OMA.R_oeis_a387947_R2_H1_R1_H2_R1

/-- For odd moduli the exact witness condition can be searched in the
triangle e*j > d*i+1, e*j+d*i < n, with two primes symmetric about e*j+1. -/
theorem centered_box {n : ℕ} (odd : Odd n) : (∃ D E R S : ℕ, 1 < D ∧ 1 < E ∧ n=D*E ∧ R.Prime ∧ S.Prime ∧ 2<S ∧ S<R ∧ R≤n ∧ D ∣ R-S ∧ E ∣ R+S-2) ↔
    ∃ d e i j : ℕ, 1 < d ∧ 1 < e ∧ n=d*e ∧ 0 < i ∧ 0 < j ∧
      d*i+1 < e*j ∧ d*i+e*j < n ∧
      (e*j+d*i+1).Prime ∧ (e*j-d*i+1).Prime := by
  constructor
  · rintro ⟨d,e,r,s,hd,he,eq,pr,ps,hs,sr,ub,diff,sum⟩
    have od := Odd.of_dvd_nat odd (show d ∣ n from ⟨e,eq⟩)
    have oe := Odd.of_dvd_nat odd (show e ∣ n from ⟨d,by simpa [Nat.mul_comm] using eq⟩)
    have ors := pr.odd_of_ne_two (by omega)
    have oss := ps.odd_of_ne_two (by omega)
    have difftwo : 2 ∣ r-s := by obtain ⟨x,hx⟩ := ors; obtain ⟨y,hy⟩ := oss; exact ⟨x-y,by omega⟩
    have sumtwo : 2 ∣ r+s-2 := by obtain ⟨x,hx⟩ := ors; obtain ⟨y,hy⟩ := oss; exact ⟨x+y,by omega⟩
    obtain ⟨i,ei⟩ := od.coprime_two_right.mul_dvd_of_dvd_of_dvd diff difftwo
    obtain ⟨j,ej⟩ := oe.coprime_two_right.mul_dvd_of_dvd_of_dvd sum sumtwo
    rw [show d*2*i=2*(d*i) by ring] at ei
    rw [show e*2*j=2*(e*j) by ring] at ej
    have ip : 0 < i := by
      by_contra! h
      have z : i = 0 := by omega
      simp only [z, Nat.mul_zero] at ei
      omega
    have jp : 0 < j := by
      by_contra! h
      have z : j = 0 := by omega
      simp only [z, Nat.mul_zero] at ej
      omega
    exact ⟨d,e,i,j,hd,he,eq,ip,jp,by omega,by omega,by rwa [show e*j+d*i+1=r by omega],
      by rwa [show e*j-d*i+1=s by omega]⟩
  · rintro ⟨d,e,i,j,hd,he,eq,ip,jp,low,hi,pr,ps⟩
    have di : 0<d*i := Nat.mul_pos (by omega) ip
    refine ⟨d,e,e*j+d*i+1,e*j-d*i+1,hd,he,eq,pr,ps,by omega,by omega,by omega,?_,?_⟩
    · exact ⟨2*i,by rw [show d*(2*i)=2*(d*i) by ring];omega⟩
    · exact ⟨2*j,by rw [show e*(2*j)=2*(e*j) by ring];omega⟩

/-- For n=p^(2*h+b), factorization with smaller factor A=p^h
reduces the two primes to one signed congruence between their multipliers.
Both orientations of the factor pair are retained. -/
theorem layers {p h b u v : ℕ} (pbig : 1 < p) (hpos : 0 < h) (uv : v < u)
    (ps : (p^h*v+1).Prime) (pr : (p^h*u+1).Prime)
    (lo : 2 < p^h*v+1) (hi : p^h*u+1 ≤ p^(2*h+b))
    (cong : p^b ∣ u-v ∨ p^b ∣ u+v) : (∃ D E R S : ℕ, 1 < D ∧ 1 < E ∧ (p^(2*h+b))=D*E ∧ R.Prime ∧ S.Prime ∧ 2<S ∧ S<R ∧ R≤(p^(2*h+b)) ∧ D ∣ R-S ∧ E ∣ R+S-2) := by
  let A := p^h
  let B := p^b
  have ha : 1 < A := Nat.one_lt_pow (by omega) pbig
  have hb : 0 < B := pow_pos (by omega) _
  have hab : 1 < A*B := lt_of_lt_of_le ha (Nat.le_mul_of_pos_right _ hb)
  have size : p^(2*h+b)=A*(A*B) := by
    dsimp [A,B]
    rw [show 2*h+b=h+(h+b) by omega,pow_add,pow_add]
  have o : A*v+1 < A*u+1 := by
    have := Nat.mul_lt_mul_of_pos_left uv (by omega : 0 < A)
    omega
  have diff : (A*u+1)-(A*v+1)=A*(u-v) := by
    rw [Nat.mul_sub]; omega
  have sum : (A*u+1)+(A*v+1)-2=A*(u+v) := by
    rw [Nat.mul_add];omega
  rcases cong with c|c
  · refine ⟨A*B,A,A*u+1,A*v+1,hab,ha,by simpa [Nat.mul_comm] using size,
      pr,ps,lo,o,hi,?_,?_⟩
    · rw [diff]
      exact Nat.mul_dvd_mul_left A c
    · rw [sum]
      exact dvd_mul_right A _
  · refine ⟨A,A*B,A*u+1,A*v+1,ha,hab,size,pr,ps,lo,o,hi,?_,?_⟩
    · rw [diff]
      exact dvd_mul_right A _
    · rw [sum]
      exact Nat.mul_dvd_mul_left A c


/-- Two factors separated by two. The second is 3k, so every prime
divisor of their product is no bigger than the smaller factor. -/
theorem twin_factors (k : ℕ) (large : 3 ≤ k) (odd : Odd k) (pr : (6*k-1).Prime) :
    let n := (3*k-2)*(3*k)
    6*k-1 ≤ n ∧ Odd n ∧ (∀ p : ℕ, p.Prime → 2<p → p ∣ n → ¬ n/p ∣ p-2) ∧ (∃ D E R S : ℕ, 1 < D ∧ 1 < E ∧ n=D*E ∧ R.Prime ∧ S.Prime ∧ 2<S ∧ S<R ∧ R≤n ∧ D ∣ R-S ∧ E ∣ R+S-2) := by
  let d := 3*k-2
  let e := 3*k
  change 6*k-1 ≤ d*e ∧ Odd (d*e) ∧ (∀ p : ℕ, p.Prime → 2<p → p ∣ (d*e) → ¬ (d*e)/p ∣ p-2) ∧ (∃ D E R S : ℕ, 1 < D ∧ 1 < E ∧ (d*e)=D*E ∧ R.Prime ∧ S.Prime ∧ 2<S ∧ S<R ∧ R≤(d*e) ∧ D ∣ R-S ∧ E ∣ R+S-2)
  have dp : 2 ≤ d := by dsimp [d]; omega
  have ep : 2 ≤ e := by dsimp [e]; omega
  have db : d ≤ e := by dsimp [d,e]; omega
  have bn : 6*k-1 ≤ d*e := by
    have := Nat.mul_le_mul_right e dp
    dsimp [e] at *; omega
  have od : Odd d := by obtain ⟨j,hj⟩ := odd; exact ⟨3*j,by dsimp [d];omega⟩
  have oe : Odd e := (by decide : Odd 3).mul odd
  refine ⟨bn,od.mul oe,?_,?_⟩
  · intro p hp big divides
    have smaller : p ≤ d := by
      rcases hp.dvd_mul.mp divides with h | h
      · exact Nat.le_of_dvd (by omega) h
      · change p ∣ 3*k at h
        rcases hp.dvd_mul.mp h with h3 | hk
        · have := Nat.le_of_dvd (by decide : 0<3) h3
          dsimp [d]; omega
        · have := Nat.le_of_dvd (by omega : 0<k) hk
          dsimp [d]; omega
    have quotient : e ≤ d*e/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by
      simpa [Nat.mul_comm] using Nat.mul_le_mul_right e smaller)
    intro impossible
    have := Nat.le_of_dvd (by omega : 0<p-2) impossible
    omega
  · refine ⟨d,e,6*k-1,3,by omega,by omega,rfl,pr,by decide,by decide,by omega,bn,?_,?_⟩
    · exact ⟨2,by dsimp [d];omega⟩
    · exact ⟨2,by dsimp [e];omega⟩

/-- Above every threshold, every prescribed odd multiple class contains
a modulus satisfying all the residual hypotheses, with a collision witness. -/
theorem arbitrarily_large_multiples (M N : ℕ) (odd : Odd M) :
    ∃ n : ℕ, N<n ∧ 3000<n ∧ M ∣ n ∧ Odd n ∧ (∀ p : ℕ, p.Prime → 2<p → p ∣ n → ¬ n/p ∣ p-2) ∧ (∃ D E R S : ℕ, 1 < D ∧ 1 < E ∧ n=D*E ∧ R.Prime ∧ S.Prime ∧ 2<S ∧ S<R ∧ R≤n ∧ D ∣ R-S ∧ E ∣ R+S-2) := by
  have pos := odd.pos
  have oddA : Odd (6*M-1) := ⟨3*M-1,by omega⟩
  have cop : (6*M-1).Coprime (12*M) := by
    rw [show 12*M=2*(6*M) by ring, Nat.coprime_mul_iff_right]
    refine ⟨oddA.coprime_two_right,?_⟩
    exact ((Nat.coprime_self_sub_right (m:=1) (n:=6*M) (by omega)).mpr (by simp)).symm
  obtain ⟨r,lb,pr,mod⟩ := Nat.forall_exists_prime_gt_and_modEq (N+3001+6*M)
    (q:=12*M) (a:=6*M-1) (by omega) cop
  obtain ⟨t,eq⟩ := (Nat.modEq_iff_dvd' (show 6*M-1≤r by omega)).mp mod.symm
  let k := M*(2*t+1)
  have ident : 6*k = 12*M*t+6*M := by dsimp [k];ring
  have rk : 6*k-1=r := by omega
  have ko : Odd k := odd.mul ⟨t,rfl⟩
  obtain ⟨bound,on,res,win⟩ := twin_factors k (by omega) ko (rk.symm ▸ pr)
  refine ⟨(3*k-2)*(3*k),by omega,by omega,?_,on,res,win⟩
  have mk : M ∣ k := ⟨2*t+1,rfl⟩
  exact mk.trans ((dvd_mul_left k 3).trans (dvd_mul_left (3*k) (3*k-2)))


/-- Finite search: using the least prime divisor suffices in this range. -/
def H1 : Prop := ∀ n : ℕ, 3001 ≤ n → n ≤ 68535 → Odd n → ¬ n.Prime →
    ∃ e r s : ℕ, 1<n.minFac ∧ n.minFac≤e ∧ n=n.minFac*e ∧ r.Prime ∧ s.Prime ∧
      2<s ∧ s<r ∧ r≤n ∧ n.minFac ∣ r-s ∧ e ∣ r+s-2

/-- For a pure prime power, seek two prime values with a common shift
factor and one congruence on their multipliers. -/
def H2 : Prop := ∀ p k : ℕ, p.Prime → Odd (p^k) → 2≤k → 68535 < p^k →
    ∃ h b u v : ℕ, 0 < h ∧ k=2*h+b ∧ v < u ∧
      (p^h*v+1).Prime ∧ (p^h*u+1).Prime ∧ 2 < p^h*v+1 ∧ p^h*u+1 ≤ p^k ∧
      (p^b ∣ u-v ∨ p^b ∣ u+v)

/-- The remaining mixed moduli, excluding the constructed family, require
two primes equidistant from the center e*j+1 in the bounded triangle. -/
def H3 : Prop := ∀ n : ℕ, 68535 < n → Odd n → (∀ p : ℕ, p.Prime → 2<p → p ∣ n → ¬ n/p ∣ p-2) →
    (¬ ∃ p k : ℕ, p.Prime ∧ n=p^k) →
    (¬ ∃ k : ℕ, 3≤k ∧ Odd k ∧ (6*k-1).Prime ∧ n=(3*k-2)*(3*k)) →
    ∃ d e i j : ℕ, 1 < d ∧ 1 < e ∧ n=d*e ∧ 0 < i ∧ 0 < j ∧
      d*i+1 < e*j ∧ d*i+e*j < n ∧
      (e*j+d*i+1).Prime ∧ (e*j-d*i+1).Prime

theorem main : H1 → H2 → H3 → OMA.R_oeis_a387947_R2_H1_R1.H2 := by
  intro small powers mixed n _hn odd residual lo
  have hc : ¬ n.Prime := by
    intro hp
    apply residual n hp (by omega) (dvd_refl n)
    simp [Nat.div_self (by omega : 0 < n)]
  by_cases cut : n ≤ 68535
  · obtain ⟨e,r,s,hd,le,fact,pr,ps,hs,sr,ub,a,b⟩ := small n (by omega) cut odd hc
    exact ⟨n.minFac,e,r,s,hd,by omega,fact,pr,ps,hs,sr,ub,a,b⟩
  by_cases family : ∃ k : ℕ, 3≤k ∧ Odd k ∧ (6*k-1).Prime ∧ n=(3*k-2)*(3*k)
  · obtain ⟨k,hk,ko,pr,rfl⟩ := family
    exact (twin_factors k hk ko pr).2.2.2
  by_cases pure : ∃ p k : ℕ, p.Prime ∧ n=p^k
  · obtain ⟨p,k,hp,rfl⟩ := pure
    have e2 : 2 ≤ k := by
      by_contra! bad
      interval_cases k <;> simp_all
    obtain ⟨h,b,u,v,hh,eq,uv,ps,pr,lb,ub,cong⟩ := powers p k hp odd e2 (by omega)
    rw [eq] at ub ⊢
    exact layers hp.one_lt hh uv ps pr lb ub cong
  · exact (centered_box odd).mpr (mixed n (by omega) odd residual pure family)

end OMA.R_oeis_a387947_R2_H1_R1_H2_R1
