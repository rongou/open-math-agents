import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R1_H3_R1_H2_R1_H2_R1

/-!
The eligible roots have multiplicative order exactly 2^(s+1) times a power
of q. Lifting the exponent produces a primitive root prime at every positive
level: otherwise the prime factorization forces X^q+1 to divide (X+1)q.
The fifth Fermat number has an explicit chain avoiding every admissible
exception. At the other indices, first construct a chain and then replace
it only when a newly forbidden prime lies on it.
-/
-- Credit: @gearashi

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1


private theorem seed_order_at {s q r j : ℕ} (hr : r.Prime) (hr₂ : r≠2) (hq : q.Prime)
    (hit : r∣2^(2^s*q^j)+1) : ∃ k ≤ j, orderOf (2 : ZMod r)=2^(s+1)*q^k := by
  let : Fact r.Prime := ⟨hr⟩
  have ne : (1 : ZMod r) ≠ -1 := by
    intro h
    have z : (2 : ZMod r)=0 := by linear_combination h
    have d : r∣2 := (ZMod.natCast_eq_zero_iff 2 r).mp z
    have := Nat.le_of_dvd (by decide : 0<2) d
    have := hr.two_le
    omega
  let E := 2^s*q^j
  have z := (ZMod.natCast_eq_zero_iff (2^E+1) r).mpr hit
  push_cast at z
  have minus : (2 : ZMod r)^E = -1 := eq_neg_of_add_eq_zero_left z
  have sq : (2 : ZMod r)^(2*E)=1 := by rw [Nat.mul_comm,pow_mul,minus]; norm_num
  have all := orderOf_dvd_of_pow_eq_one sq
  have none : ¬orderOf (2 : ZMod r) ∣ E := by
    intro d
    exact ne ((orderOf_dvd_iff_pow_eq_one.mp d).symm.trans minus)
  have scaled : 2*E=2^(s+1)*q^j := by dsimp [E]; rw [pow_succ]; ring
  rw [scaled] at all
  obtain ⟨a,b,ha,hb,e⟩ := exists_dvd_and_dvd_of_dvd_mul all
  obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ha
  obtain ⟨k,hk,rfl⟩ := (Nat.dvd_prime_pow hq).mp hb
  have ix : i=s+1 := by
    by_contra bad
    exact none (e ▸ Nat.mul_dvd_mul (pow_dvd_pow 2 (by omega)) (pow_dvd_pow q hk))
  exact ⟨k,hk,ix ▸ e⟩

private theorem order_seed_at {s q r j : ℕ} (hr : r.Prime) (hq : q.Prime)
    (ord : orderOf (2 : ZMod r)=2^(s+1)*q^j) : r∣2^(2^s*q^j)+1 := by
  let : Fact r.Prime := ⟨hr⟩
  let E := 2^s*q^j
  have pos : 0 < E := Nat.mul_pos (pow_pos (by decide : 0 < 2) _) (pow_pos hq.pos _)
  have e : orderOf (2 : ZMod r)=E*2 := by rw [ord,pow_succ]; dsimp [E]; ring
  have sq : ((2 : ZMod r)^E)^2=1 := by rw [←pow_mul,←e,pow_orderOf_eq_one]
  have no : (2 : ZMod r)^E ≠ 1 := by
    intro h
    have d := orderOf_dvd_of_pow_eq_one h
    rw [e] at d
    have := Nat.le_of_dvd pos d
    omega
  have minus := (sq_eq_one_iff.mp sq).resolve_left no
  apply (ZMod.natCast_eq_zero_iff (2^E+1) r).mp
  push_cast
  rw [minus,neg_add_cancel]

theorem order_seed {s q r : ℕ} (hr : r.Prime) (hr₂ : r≠2) (hq : q.Prime) :
    (∃ j : ℕ, r∣2^(2^s*q^j)+1) ↔ ∃ j : ℕ, orderOf (2 : ZMod r)=2^(s+1)*q^j := by
  constructor
  · rintro ⟨j,h⟩
    obtain ⟨k,_,hk⟩ := seed_order_at hr hr₂ hq h
    exact ⟨k,hk⟩
  · rintro ⟨j,h⟩
    exact ⟨j,order_seed_at hr hq h⟩

private theorem fresh_power {x n : ℕ} (hx : 3 ≤ x) (evenX : Even x)
    (hn : 3 ≤ n) (oddN : Odd n) :
    ∃ p : ℕ, p.Prime ∧ p∣x^n+1 ∧ ¬p∣x+1 := by
  have growth (k : ℕ) (hk : 3 ≤ k) : (x+1)*k < x^k+1 := by
    induction k, hk using Nat.le_induction with
    | base =>
      have sq : 9 ≤ x*x := Nat.mul_le_mul hx hx
      nlinarith [Nat.mul_le_mul_right x sq]
    | succ k hk ih =>
      rw [pow_succ]
      nlinarith [show x+1 ≤ x^k by nlinarith]
  by_contra! no
  have divide : x^n+1∣(x+1)*n := by
    apply (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mp
    intro p
    by_cases e : (x^n+1).factorization p=0
    · simp [e]
    have pp : p.Prime := by
      by_contra np
      exact e (Nat.factorization_eq_zero_of_not_prime _ np)
    have pd := Nat.dvd_of_factorization_pos e
    have old := no p pp pd
    have ne : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr ((evenX.pow_of_ne_zero (by omega : n≠0)).add_odd odd_one))
        (even_iff_two_dvd.mpr pd)
    have nx : ¬p∣x := by
      intro d
      have one : p∣1 := by simpa only [Nat.dvd_add_right d] using old
      exact pp.not_dvd_one one
    let : Fact p.Prime := ⟨pp⟩
    have v := padicValNat.pow_add_pow (x:=x) (y:=1) (pp.odd_of_ne_two ne) old nx oddN
    simp only [one_pow] at v
    rw [Nat.factorization_def _ pp,Nat.factorization_def _ pp,padicValNat.mul (by omega) (by omega),v]
  exact (Nat.not_le_of_lt (growth n hn)) (Nat.le_of_dvd (by positivity) divide)

/-- Each positive level has a primitive prime, identified by its exact order. -/
theorem primitive_layer (s j q : ℕ) (sp : 1 ≤ s) (qp : q.Prime) (q₂ : q≠2) :
    ∃ r : ℕ, r.Prime ∧ orderOf (2 : ZMod r)=2^(s+1)*q^(j+1) := by
  let ex := 2^s*q^j
  let X := 2^ex
  have ep : 0 < ex := Nat.mul_pos (pow_pos (by decide : 0<2) s) (pow_pos qp.pos j)
  have s2 : 2 ≤ 2^s := Nat.le_self_pow (by omega : s≠0) 2
  have e2 : 2 ≤ ex := by dsimp [ex]; nlinarith [pow_pos qp.pos j]
  have xl : 3 ≤ X := by
    have h := Nat.pow_le_pow_right (by decide : 0<2) e2
    change 2^2 ≤ X at h
    omega
  have xe : Even X := (by decide : Even 2).pow_of_ne_zero (by omega : ex≠0)
  have qo := qp.odd_of_ne_two q₂
  have q3 : 3 ≤ q := by have := qp.two_le; omega
  obtain ⟨r,rp,layer,previous⟩ := fresh_power xl xe q3 qo
  have newLevel : X^q=2^(2^s*q^(j+1)) := by
    dsimp [X,ex]
    rw [←pow_mul,pow_succ q,Nat.mul_assoc]
  have r₂ : r≠2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr ((xe.pow_of_ne_zero qp.ne_zero).add_odd odd_one))
      (even_iff_two_dvd.mpr layer)
  rw [newLevel] at layer
  obtain ⟨k,hk,ord⟩ := seed_order_at rp r₂ qp layer
  have eq : k=j+1 := by
    by_contra h
    have le : k ≤ j := by omega
    have old := order_seed_at rp qp ord
    let W := 2^(2^s*q^k)
    have chain : W+1 ∣ W^(q^(j-k))+1 := by
      simpa only [one_pow] using (show Odd (q^(j-k)) from qo.pow).nat_add_dvd_pow_add_pow W 1
    have en : W^(q^(j-k))=X := by
      dsimp [W,X,ex]
      rw [←pow_mul,Nat.mul_assoc,←pow_add, Nat.add_sub_of_le le]
    rw [en] at chain
    exact previous (old.trans chain)
  exact ⟨r,rp,eq ▸ ord⟩

theorem small_seed {s c κ : ℕ} (hs : 2 ≤ s) (lo : 2101*κ+6299≤4*c)
    (bound : c ≤ (Nat.fermatNumber s).primeFactors.sup id) : 4 ≤ s := by
  by_contra! h
  interval_cases s
  · norm_num [Nat.fermatNumber] at bound
    omega
  · norm_num [Nat.fermatNumber] at bound
    omega

theorem fifth {κ c : ℕ} (lo : 2101*κ+6299≤4*c)
    (D : Finset ℕ) (big : ∀ p∈D, 2101*κ+6299≤4*p) :
    c ∉ ({641,107} : Finset ℕ) ∧ Disjoint ({641,107} : Finset ℕ) D ∧
    (∃ r∈({641,107} : Finset ℕ), r∣2^(2^5)+1) ∧
    ∀ p ∈ ({641,107} : Finset ℕ), p.Prime ∧ p≠2 ∧
      ((∃ b : ℕ,b.Prime ∧ b≠2 ∧ 4*b<2101*κ+6299 ∧ b^2∣p+1) ∨
        ∃ r∈({641,107} : Finset ℕ), r<p ∧ r∣p+1) := by
  refine ⟨?_,Finset.disjoint_left.mpr ?_,⟨641,by decide,by decide +kernel⟩,?_⟩
  · simp only [Finset.mem_insert,Finset.mem_singleton]
    omega
  · intro p hC hD
    have := big p hD
    simp only [Finset.mem_insert,Finset.mem_singleton] at hC
    omega
  · intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact ⟨by norm_num,by decide,Or.inr ⟨107,by decide,by decide,by decide⟩⟩
    · exact ⟨by norm_num,by decide,Or.inl ⟨3,by norm_num,by decide,by omega,by decide⟩⟩

/-- Find one chain with a root of the prescribed multiplicative order. -/
def H1 : Prop := ∀ s c κ q : ℕ, 4 ≤ s → s ≠ 5 → 0 < κ →
  c ≤ (Nat.fermatNumber s).primeFactors.sup id → 2101*κ+6299 ≤ 4*c →
  q.Prime → q ≠ 2 → (s=6 → q=3 → 3≤κ) →
  (∀ j : ℕ, ∃ r : ℕ, r.Prime ∧ orderOf (2 : ZMod r)=2^(s+1)*q^(j+1)) →
  let chain := fun C : Finset ℕ => c ∉ C ∧
    (∃ r ∈ C, ∃ j : ℕ, orderOf (2 : ZMod r) = 2^(s+1)*q^j) ∧
    ∀ p ∈ C, p.Prime ∧ p≠2 ∧
      ((∃ b : ℕ, b.Prime ∧ b≠2 ∧ 4*b<2101*κ+6299 ∧ b^2∣p+1) ∨
        ∃ r ∈ C, r<p ∧ r∣p+1)
  ∃ C, chain C

/-- Replace a previously certified chain if a newly forbidden large prime hits it. -/
def H2 : Prop := ∀ s c κ q : ℕ, 4 ≤ s → s ≠ 5 → 0 < κ →
  c ≤ (Nat.fermatNumber s).primeFactors.sup id → 2101*κ+6299 ≤ 4*c →
  q.Prime → q ≠ 2 → (s=6 → q=3 → 3≤κ) →
  (∀ j : ℕ, ∃ r : ℕ, r.Prime ∧ orderOf (2 : ZMod r)=2^(s+1)*q^(j+1)) →
  let chain := fun C : Finset ℕ => c ∉ C ∧
    (∃ r ∈ C, ∃ j : ℕ, orderOf (2 : ZMod r) = 2^(s+1)*q^j) ∧
    ∀ p ∈ C, p.Prime ∧ p≠2 ∧
      ((∃ b : ℕ, b.Prime ∧ b≠2 ∧ 4*b<2101*κ+6299 ∧ b^2∣p+1) ∨
        ∃ r ∈ C, r<p ∧ r∣p+1)
  ∀ E : Finset ℕ, E.card < κ-1 → (∀ v∈E, v.Prime ∧ 2101*κ+6299≤4*v) →
  ∀ C, chain C → Disjoint C E →
  ∀ p∈C, p ∉ E → 2101*κ+6299≤4*p →
    ∃ C', chain C' ∧ Disjoint C' (insert p E)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  classical
  intro start repair s c κ q hs pos cap lo qp q₂ extra D card allowed
  have hs' := small_seed hs lo cap
  by_cases s5 : s=5
  · subst s
    obtain ⟨hc,hd,root,step⟩ := fifth lo D (fun p hp => (allowed p hp).2)
    exact ⟨0,{641,107},hc,hd,by simpa only [pow_zero,mul_one] using root,step⟩
  have supply (j : ℕ) := primitive_layer s j q (by omega) qp q₂
  let chain := fun C : Finset ℕ => c ∉ C ∧
    (∃ r ∈ C, ∃ j : ℕ, orderOf (2 : ZMod r) = 2^(s+1)*q^j) ∧
    ∀ p ∈ C, p.Prime ∧ p≠2 ∧
      ((∃ b : ℕ, b.Prime ∧ b≠2 ∧ 4*b<2101*κ+6299 ∧ b^2∣p+1) ∨
        ∃ r ∈ C, r<p ∧ r∣p+1)
  have build (E : Finset ℕ) (size : E.card≤κ-1)
      (large : ∀ p∈E, p.Prime ∧ 2101*κ+6299≤4*p) :
      ∃ C, chain C ∧ Disjoint C E := by
    induction E using Finset.induction_on with
    | empty =>
      obtain ⟨C,hC⟩ := start s c κ q hs' s5 pos cap lo qp q₂ extra supply
      exact ⟨C,hC,Finset.disjoint_empty_right _⟩
    | @insert p E hp ih =>
      have cardEq := Finset.card_insert_of_notMem hp
      have oldsize : E.card<κ-1 := by omega
      have oldlarge (v) (hv : v∈E) := large v (Finset.mem_insert_of_mem hv)
      obtain ⟨C,hC,hD⟩ := ih oldsize.le oldlarge
      by_cases hit : p∈C
      · exact repair s c κ q hs' s5 pos cap lo qp q₂ extra supply E oldsize oldlarge
          C hC hD p hit hp (large p (Finset.mem_insert_self ..)).2
      · refine ⟨C,hC,Finset.disjoint_left.mpr ?_⟩
        intro v hv hm
        rcases Finset.mem_insert.mp hm with rfl|h
        · exact hit hv
        · exact Finset.disjoint_left.mp hD hv h
  obtain ⟨C,⟨hc,⟨r,hr,exp⟩,step⟩,hd⟩ := build D card allowed
  obtain ⟨j,hj⟩ := (order_seed (step r hr).1 (step r hr).2.1 qp).mpr exp
  exact ⟨j,C,hc,hd,⟨r,hr,hj⟩,step⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
