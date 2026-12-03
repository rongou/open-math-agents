import OMAStatements.S_oeis_a380974

/-! A380974. The first hypothesis verifies membership in the five digit families. The second asks whether another input at least 167 qualifies. The finite prefix, strict ordering and rational generating function follow here. -/
namespace OMA.R_oeis_a380974_R1
open OMA.S_oeis_a380974 PowerSeries


private theorem power_form (k : ℕ) : ∃ r : ℕ, 10^(3+k)=90*r+10 := by
  induction k with
  | zero => exact ⟨11,by decide⟩
  | succ k ih =>
    obtain ⟨r,hr⟩:=ih
    exact ⟨10*r+1,by rw [Nat.add_succ,pow_succ,hr];ring⟩

private theorem enumerate
  (incl : ∀ k : ℕ, let t:=10^(3+k)
    P ((t+2)/6) ∧ P ((t+2)/3) ∧ P ((2*t+1)/3) ∧ P t ∧ P (t+1))
  (exhaust : ∀ m : ℕ, 167 ≤ m → P m → ∃ k : ℕ, let t:=10^(3+k)
    m=(t+2)/6 ∨ m=(t+2)/3 ∨ m=(2*t+1)/3 ∨ m=t ∨ m=t+1) :
  (∀ k : ℕ, let t:=10^(3+k)
    a (20+5*k)=(t+2)/6 ∧ a (21+5*k)=(t+2)/3 ∧ a (22+5*k)=(2*t+1)/3 ∧
    a (23+5*k)=t ∧ a (24+5*k)=t+1) ∧
  ((List.range 30).map (fun n => if n=0 then 0 else a n)) =
    [0,4,5,6,7,8,9,10,11,17,24,25,32,34,67,75,78,100,101,142,167,334,667,1000,1001,1667,3334,6667,10000,10001] := by
  let init : List ℕ := [4,5,6,7,8,9,10,11,17,24,25,32,34,67,75,78,100,101,142]
  let row (t j : ℕ) : ℕ := if j=0 then (t+2)/6 else if j=1 then (t+2)/3 else if j=2 then (2*t+1)/3 else if j=3 then t else t+1
  let f (n : ℕ) := if n<19 then init[n]?.getD 0 else row (10^(3+(n-19)/5)) ((n-19)%5)
  have small : ∀ x : Fin 167, P x ↔ (x:ℕ) ∈ init := by
    dsimp only [P,init]
    decide +kernel
  have row_eq (k j : ℕ) (hj : j<5) : f (19+5*k+j)=row (10^(3+k)) j := by
    dsimp only [f]
    rw [if_neg (by omega),show (19+5*k+j-19)/5=k by omega,show (19+5*k+j-19)%5=j by omega]
  have dec (n : ℕ) (hn : 19≤n) : ∃ k j : ℕ, j<5 ∧ n=19+5*k+j :=
    ⟨(n-19)/5,(n-19)%5,by omega,by omega⟩
  have mono : StrictMono f := by
    apply strictMono_nat_of_lt_succ
    intro n
    by_cases hn : n<19
    · interval_cases n <;> decide
    obtain ⟨k,j,hj,rfl⟩:=dec n (by omega)
    rw [row_eq k j hj]
    by_cases hl : j<4
    · rw [show (19+5*k+j)+1=19+5*k+(j+1) by omega,row_eq k (j+1) (by omega)]
      obtain ⟨r,hr⟩:=power_form k
      have h := Nat.pow_le_pow_right (by decide : 0<10) (by omega : 3≤3+k)
      rw [hr] at h ⊢
      interval_cases j <;> norm_num [row] <;> omega
    · have eq : j=4 := by omega
      subst j
      rw [show (19+5*k+4)+1=19+5*(k+1)+0 by omega,row_eq _ 0 (by decide)]
      obtain ⟨r,hr⟩:=power_form k
      change 10^(3+k)+1 < (10^(3+(k+1))+2)/6
      rw [show 3+(k+1)=(3+k)+1 by omega,pow_succ,hr]
      omega
  have maps (i : ℕ) : P (f i) := by
    by_cases hi : i<19
    · have hsmall : ∀ i : Fin 19, (f i)<167 ∧ (f i)∈init := by decide +kernel
      obtain ⟨hb,hm⟩:=hsmall ⟨i,hi⟩
      exact (small ⟨f i,hb⟩).2 hm
    obtain ⟨k,j,hj,rfl⟩:=dec i (by omega)
    rw [row_eq k j hj]
    obtain ⟨h₀,h₁,h₂,h₃,h₄⟩:=incl k
    interval_cases j <;> first | exact h₀ | exact h₁ | exact h₂ | exact h₃ | exact h₄
  have onto (m : ℕ) (hm : P m) : ∃ i, f i=m := by
    by_cases h0 : m<167
    · have hm' : m∈init := (small ⟨m,h0⟩).1 hm
      have witness : ∀ m : Fin 167, (m:ℕ)∈init → ∃ i : Fin 19, f i=m := by decide +kernel
      obtain ⟨i,h⟩:=witness ⟨m,h0⟩ hm'
      exact ⟨i,h⟩
    obtain ⟨k,hk⟩:=exhaust m (by omega) hm
    rcases hk with h|h|h|h|h
    · exact ⟨19+5*k+0,(row_eq k 0 (by decide)).trans h.symm⟩
    · exact ⟨19+5*k+1,(row_eq k 1 (by decide)).trans h.symm⟩
    · exact ⟨19+5*k+2,(row_eq k 2 (by decide)).trans h.symm⟩
    · exact ⟨19+5*k+3,(row_eq k 3 (by decide)).trans h.symm⟩
    · exact ⟨19+5*k+4,(row_eq k 4 (by decide)).trans h.symm⟩
  have inf : (Set.ofPred P).Infinite :=
    (Set.infinite_range_of_injective mono.injective).mono (by rintro _ ⟨i,rfl⟩;exact maps i)
  have idx (n : ℕ) : a (n+1) = f n := by
    have all (i : ℕ) : ∀ hf : Set.Finite (Set.ofPred P), i < hf.toFinset.card := fun hf => (inf hf).elim
    have h := Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn (p:=P) f
      (by intro m hm;obtain ⟨i,hi⟩:=onto m hm;exact ⟨i,all i,hi⟩)
      (fun i _ => maps i) (mono.strictMonoOn _) (all n)
    simpa [a] using h.symm
  constructor
  · intro k
    have near (j : ℕ) (hj : j<5) : a (20+5*k+j)=row (10^(3+k)) j := by
      rw [show 20+5*k+j=19+5*k+j+1 by omega,idx,row_eq k j hj]
    exact ⟨by simpa [row] using near 0 (by decide),
      by simpa [row,show 20+5*k+1=21+5*k by omega] using near 1 (by decide),
      by simpa [row,show 20+5*k+2=22+5*k by omega] using near 2 (by decide),
      by simpa [row,show 20+5*k+3=23+5*k by omega] using near 3 (by decide),
      by simpa [row,show 20+5*k+4=24+5*k by omega] using near 4 (by decide)⟩
  · have hh : (fun n => if n=0 then 0 else a n) = (fun n => if n=0 then 0 else f (n-1)) := by
      funext n
      cases n with
      | zero => rfl
      | succ n => simp [idx]
    rw [hh]
    decide +kernel

set_option maxHeartbeats 1600000 in
private theorem gf (f : ℕ → ℕ)
    (small : (List.range 30).map f = [0,4,5,6,7,8,9,10,11,17,24,25,32,34,67,75,78,100,101,142,167,334,667,1000,1001,1667,3334,6667,10000,10001])
    (rec : ∀ n : ℕ, 30≤n → (f n:ℤ)-11*(f (n-5):ℤ)+10*(f (n-10):ℤ)=0) :
    (PowerSeries.mk fun n => (f n:ℤ)) * (1-11*X^5+10*X^10) = 4 * X + 5 * X ^ 2 + 6 * X ^ 3 + 7 * X ^ 4 + 8 * X ^ 5 - 35 * X ^ 6 - 45 * X ^ 7 - 55 * X ^ 8
        - 60 * X ^ 9 - 64 * X ^ 10 - 34 * X ^ 11 - 28 * X ^ 12 - 27 * X ^ 13 - 50 * X ^ 14
        - 109 * X ^ 15 - 107 * X ^ 16 - 152 * X ^ 17 - 163 * X ^ 18 - 425 * X ^ 19 - 418 * X ^ 20
        - 274 * X ^ 21 - 113 * X ^ 22 + 229 * X ^ 23 + 109 * X ^ 24 + 580 * X ^ 25 + 440 * X ^ 26
        + 330 * X ^ 27 + 10 * X ^ 28 + 410 * X ^ 29 := by
  let A : PowerSeries ℤ := PowerSeries.mk fun n => (f n:ℤ)
  have comp : A*(1-11*X^5+10*X^10)=A-C 11*(A*X^5)+C 10*(A*X^10) := by simp;ring
  have sm (i : ℕ) (h : i<30) : f i=([0,4,5,6,7,8,9,10,11,17,24,25,32,34,67,75,78,100,101,142,167,334,667,1000,1001,1667,3334,6667,10000,10001] : List ℕ)[i]?.getD 0 := by
    have hh := congrArg (fun l : List ℕ => l[i]?.getD 0) small
    simpa [List.getElem?_range h] using hh
  apply PowerSeries.ext
  intro n
  change coeff n (A*(1-11*X^5+10*X^10))=_
  have shape : (C 4 * X ^ 1 + C 5 * X ^ 2 + C 6 * X ^ 3 + C 7 * X ^ 4 + C 8 * X ^ 5 - C 35 * X ^ 6 - C 45 * X ^ 7 - C 55 * X ^ 8
        - C 60 * X ^ 9 - C 64 * X ^ 10 - C 34 * X ^ 11 - C 28 * X ^ 12 - C 27 * X ^ 13 - C 50 * X ^ 14
        - C 109 * X ^ 15 - C 107 * X ^ 16 - C 152 * X ^ 17 - C 163 * X ^ 18 - C 425 * X ^ 19 - C 418 * X ^ 20
        - C 274 * X ^ 21 - C 113 * X ^ 22 + C 229 * X ^ 23 + C 109 * X ^ 24 + C 580 * X ^ 25 + C 440 * X ^ 26
        + C 330 * X ^ 27 + C 10 * X ^ 28 + C 410 * X ^ 29 : PowerSeries ℤ) = 4 * X + 5 * X ^ 2 + 6 * X ^ 3 + 7 * X ^ 4 + 8 * X ^ 5 - 35 * X ^ 6 - 45 * X ^ 7 - 55 * X ^ 8
        - 60 * X ^ 9 - 64 * X ^ 10 - 34 * X ^ 11 - 28 * X ^ 12 - 27 * X ^ 13 - 50 * X ^ 14
        - 109 * X ^ 15 - 107 * X ^ 16 - 152 * X ^ 17 - 163 * X ^ 18 - 425 * X ^ 19 - 418 * X ^ 20
        - 274 * X ^ 21 - 113 * X ^ 22 + 229 * X ^ 23 + 109 * X ^ 24 + 580 * X ^ 25 + 440 * X ^ 26
        + 330 * X ^ 27 + 10 * X ^ 28 + 410 * X ^ 29 := by simp
  rw [comp,←shape]
  simp only [map_add,map_sub,coeff_C_mul_X_pow]
  simp only [coeff_C_mul,coeff_mul_X_pow',A,coeff_mk]
  by_cases h : n<30
  · interval_cases n <;> norm_num [sm]
  · have h30 : 30≤n := by omega
    simpa only [if_pos (by omega : 5≤n),if_pos (by omega : 10≤n), if_neg (by omega : n≠1),if_neg (by omega : n≠2),if_neg (by omega : n≠3),if_neg (by omega : n≠4),if_neg (by omega : n≠5),if_neg (by omega : n≠6),if_neg (by omega : n≠7),if_neg (by omega : n≠8),if_neg (by omega : n≠9),if_neg (by omega : n≠10),if_neg (by omega : n≠11),if_neg (by omega : n≠12),if_neg (by omega : n≠13),if_neg (by omega : n≠14),if_neg (by omega : n≠15),if_neg (by omega : n≠16),if_neg (by omega : n≠17),if_neg (by omega : n≠18),if_neg (by omega : n≠19),if_neg (by omega : n≠20),if_neg (by omega : n≠21),if_neg (by omega : n≠22),if_neg (by omega : n≠23),if_neg (by omega : n≠24),if_neg (by omega : n≠25),if_neg (by omega : n≠26),if_neg (by omega : n≠27),if_neg (by omega : n≠28),if_neg (by omega : n≠29),add_zero,sub_zero,zero_add,sub_self] using rec n h30

def H1 : Prop := ∀ k : ℕ, let t:=10^(3+k)
    P ((t+2)/6) ∧ P ((t+2)/3) ∧ P ((2*t+1)/3) ∧ P t ∧ P (t+1)
def H2 : Prop := ∀ m : ℕ, 167 ≤ m → P m → ∃ k : ℕ, let t:=10^(3+k)
    m=(t+2)/6 ∨ m=(t+2)/3 ∨ m=(2*t+1)/3 ∨ m=t ∨ m=t+1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a380974.main := by
  intro h1 h2
  obtain ⟨blocks,small⟩:=enumerate h1 h2
  refine ⟨blocks,?_⟩
  let f (n : ℕ) := if n=0 then 0 else a n
  have step_rec (n : ℕ) (hn : 30≤n) :
      (f n:ℤ)-11*(f (n-5):ℤ)+10*(f (n-10):ℤ)=0 := by
    let k:=(n-30)/5
    let j:=(n-30)%5
    have hj : j<5 := by dsimp [j];omega
    have hn' : n=30+5*k+j := by dsimp [k,j];omega
    have h0:=blocks k
    have h5:=blocks (k+1)
    have h10:=blocks (k+2)
    obtain ⟨r,hr⟩:=power_form k
    have he1 : 10^(3+(k+1))=10*(90*r+10) := by rw [show 3+(k+1)=3+k+1 by omega,pow_succ,hr];ring
    have he2 : 10^(3+(k+2))=100*(90*r+10) := by rw [show 3+(k+2)=3+k+2 by omega,pow_add,hr];ring
    dsimp only at h0 h5 h10
    rw [hr] at h0
    rw [he1] at h5
    rw [he2] at h10
    simp only [f,if_neg (by omega : n≠0),if_neg (by omega : n-5≠0),if_neg (by omega : n-10≠0)]
    obtain ⟨a0,a1,a2,a3,a4⟩:=h0
    obtain ⟨b0,b1,b2,b3,b4⟩:=h5
    obtain ⟨c0,c1,c2,c3,c4⟩:=h10
    interval_cases j
    · rw [show n=20+5*(k+2) by omega, show 20+5*(k+2)-5=20+5*(k+1) by omega, show 20+5*(k+2)-10=20+5*k by omega,c0,b0,a0]
      omega
    · rw [show n=21+5*(k+2) by omega, show 21+5*(k+2)-5=21+5*(k+1) by omega, show 21+5*(k+2)-10=21+5*k by omega,c1,b1,a1]
      omega
    · rw [show n=22+5*(k+2) by omega, show 22+5*(k+2)-5=22+5*(k+1) by omega, show 22+5*(k+2)-10=22+5*k by omega,c2,b2,a2]
      omega
    · rw [show n=23+5*(k+2) by omega, show 23+5*(k+2)-5=23+5*(k+1) by omega, show 23+5*(k+2)-10=23+5*k by omega,c3,b3,a3]
      omega
    · rw [show n=24+5*(k+2) by omega, show 24+5*(k+2)-5=24+5*(k+1) by omega, show 24+5*(k+2)-10=24+5*k by omega,c4,b4,a4]
      omega
  have result:=gf f small step_rec
  simpa [f,apply_ite] using result
end OMA.R_oeis_a380974_R1
