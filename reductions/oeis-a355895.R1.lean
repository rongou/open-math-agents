import OMAStatements.S_oeis_a355895

/-!
# Prime recurrence in the squarefree Two-Up sequence

Every prime divides infinitely many terms. Its first multiple is the prime
itself, and prime terms occur in increasing order. Successive multiples of
a fixed prime are more than a factor of two apart in position.
The exact conjectured indices of the even terms reduce to comparisons
against eligible odd primes and a restricted class of odd composites.
Credit: @jh005479-sudo. Original statement: Sudharsan Rajendiran.
-/

namespace ParallelA355895

open OMA.S_oeis_a355895

theorem squarefree_two_up_facts :
    let admissible (n m : ℕ) : Prop := 0 < m ∧ Squarefree m ∧
      (∀ i, 0 < i → i < n → a i ≠ m) ∧
      ∀ i, 0 < i → i < n → n ≤ 2*i → m.Coprime (a i)
    (∀ p : ℕ, p.Prime → ∀ u : ℕ, ∃ n ≥ u, 0 < n ∧ p ∣ a n) ∧
    (∀ p i : ℕ, p.Prime → 0 < i → p ∣ a i → (∀ j, 0 < j → j < i → ¬ p ∣ a j) → a i=p) ∧
    (∀ p q : ℕ, p.Prime → q.Prime → p < q → ∃ i j, 0 < i ∧ i < j ∧ a i=p ∧ a j=q) ∧
    (∀ p i j : ℕ, p.Prime → 0 < i → i < j → p ∣ a i → p ∣ a j → 2*i < j) ∧
    (∀ u : ℕ, ∃ n ≥ u, 0 < n ∧ Even (a n)) ∧
    ((type_of% @OMA.S_oeis_a355895.main) ↔ (∀ k : ℕ, 3 ≤ k → Even (a (2^k-1)))) ∧
    ((type_of% @OMA.S_oeis_a355895.main) ↔ (∀ k : ℕ, 3 ≤ k → ∀ m : ℕ, m.Prime → admissible (2^k-1) m →
    ∃ e, Even e ∧ admissible (2^k-1) e ∧ e ≤ m) ∧ (∀ k : ℕ, 3 ≤ k → ∀ m : ℕ, ¬ Even m → ¬ m.Prime → admissible (2^k-1) m →
    (∀ p, p.Prime → p ∣ m → ∃ j, 0 < j ∧ j < 2^k-1 ∧ a j=2*p) →
    ∃ e, Even e ∧ admissible (2^k-1) e ∧ e ≤ m)) := by
  intro admissible
  have fresh {l : List ℕ} (positive : ∀ t ∈ l, 0 < t) :
      ∃ m : ℕ, 0 < m ∧ Squarefree m ∧ m ∉ l ∧
        ∀ t ∈ l.take ((l.length+1)/2), m.Coprime t := by
    obtain ⟨p,hbound,hp⟩ := Nat.exists_infinite_primes (l.toFinset.sup id+1)
    have large (t : ℕ) (ht : t ∈ l) : t < p := by
      have h := Finset.le_sup (s:=l.toFinset) (f:=id) (b:=t) (List.mem_toFinset.mpr ht)
      dsimp at h
      omega
    refine ⟨p,hp.pos,hp.squarefree,fun h => (large _ h).false,?_⟩
    intro t ht
    have hm := List.mem_of_mem_take ht
    exact hp.coprime_iff_not_dvd.mpr fun hd => (large t hm).not_ge (Nat.le_of_dvd (positive t hm) hd)

  have terms_positive (k : ℕ) : ∀ t ∈ terms k, 0 < t := by
    induction k with
    | zero => simp [terms]
    | succ k ih =>
      intro t ht
      rcases List.mem_cons.mp ht with rfl|h
      · exact (Nat.sInf_mem (s:={m : ℕ | 0 < m ∧ Squarefree m ∧ m ∉ terms k ∧
          ∀ t ∈ (terms k).take (((terms k).length+1)/2), m.Coprime t}) (fresh ih)).1
      · exact ih t h

  have term_length (k : ℕ) : (terms k).length=k+1 := by
    induction k with
    | zero => rfl
    | succ k ih => simp [terms,ih]

  have at_one : a 1=1 := rfl

  have at_next (k : ℕ) : a (k+2)=OMA.S_oeis_a355895.next (terms k) := by
    simp [a,terms]

  have window (k w x : ℕ) :
      x ∈ (terms k).take w ↔ ∃ i, 0 < i ∧ i ≤ k+1 ∧ k+1 < i+w ∧ a i=x := by
    induction k generalizing w with
    | zero =>
      cases w with
      | zero => simp; omega
      | succ w =>
        simp only [terms,List.take_succ_cons,List.take_nil,List.mem_singleton]
        constructor
        · rintro rfl; exact ⟨1,by omega,by omega,by omega,at_one⟩
        · rintro ⟨i,hi,hj,_,e⟩
          have : i=1 := by omega
          simpa [this,at_one] using e.symm
    | succ k ih =>
      cases w with
      | zero => simp; omega
      | succ w =>
        change x ∈ OMA.S_oeis_a355895.next (terms k) :: (terms k).take w ↔ _
        rw [List.mem_cons,← at_next,ih]
        constructor
        · rintro (rfl|⟨i,hi,hj,hl,e⟩)
          · exact ⟨k+2,by omega,by omega,by omega,rfl⟩
          · exact ⟨i,hi,by omega,by omega,e⟩
        · rintro ⟨i,hi,hj,hl,e⟩
          by_cases eq : i=k+2
          · exact Or.inl (eq ▸ e.symm)
          · exact Or.inr ⟨i,hi,by omega,by omega,e⟩

  have previous (k x : ℕ) :
      x ∈ terms k ↔ ∃ i, 0 < i ∧ i ≤ k+1 ∧ a i=x := by
    have w := window k (k+1) x
    rw [← term_length k,List.take_length,term_length] at w
    constructor
    · intro h
      obtain ⟨i,hi,hj,_,e⟩ := w.mp h
      exact ⟨i,hi,hj,e⟩
    · rintro ⟨i,hi,hj,e⟩
      exact w.mpr ⟨i,hi,hj,by omega,e⟩

  have agrees (k m : ℕ) :
      admissible (k+2) m ↔ 0 < m ∧ Squarefree m ∧ m ∉ terms k ∧
      ∀ t ∈ (terms k).take (((terms k).length+1)/2), m.Coprime t := by
    constructor
    · rintro ⟨hp,hs,hu,hc⟩
      refine ⟨hp,hs,fun h => ?_,fun t ht => ?_⟩
      · obtain ⟨i,hi,hj,e⟩ := (previous _ _).mp h
        exact hu i hi (by omega) e
      · obtain ⟨i,hi,hj,hw,rfl⟩ := (window _ _ _).mp ht
        rw [term_length] at hw
        exact hc _ hi (by omega) (by omega)
    · rintro ⟨hp,hs,hu,hc⟩
      refine ⟨hp,hs,fun i hi hj e => hu ((previous _ _).mpr ⟨i,hi,by omega,e⟩),?_⟩
      intro i hi hj hw
      apply hc (a i) ((window _ _ _).mpr _)
      exact ⟨i,hi,by omega,by rw [term_length];omega,rfl⟩

  have greedy {n : ℕ} (hn : 0 < n) :
      admissible n (a n) ∧ ∀ m, admissible n m → a n ≤ m := by
    obtain rfl|⟨k,rfl⟩ : n=1 ∨ ∃ k,n=k+2 := by
      by_cases h : n=1
      · exact Or.inl h
      · exact Or.inr ⟨n-2,by omega⟩
    · refine ⟨⟨by decide,by simp [at_one],by omega,by omega⟩,?_⟩
      exact fun m h => h.1
    · rw [at_next]
      exact ⟨(agrees k _).mpr (Nat.sInf_mem (fresh (terms_positive k))), fun m h => Nat.sInf_le ((agrees k _).mp h)⟩

  have big (b : ℕ) : ∃ t, 0 < t ∧ ∀ i ≥ t, b < a i := by
    induction b with
    | zero => exact ⟨1,by decide,fun i h => (greedy (by omega : 0 < i)).1.1⟩
    | succ b ih =>
      obtain ⟨t,ht,H⟩ := ih
      by_cases he : ∃ j ≥ t, a j=b+1
      · obtain ⟨j,hj,he⟩ := he
        refine ⟨j+1,by omega,?_⟩
        intro i hi
        have h := H i (by omega)
        have dif := (greedy (by omega : 0 < i)).1.2.2.1 j (by omega) (by omega)
        omega
      · exact ⟨t,ht,fun i hi => by have h := H i hi; have hh : a i≠b+1 := fun eq => he ⟨i,hi,eq⟩; omega⟩

  have primes_recur {p : ℕ} (hp : p.Prime) (u : ℕ) : ∃ n ≥ u, 0 < n ∧ p ∣ a n := by
    by_contra! no
    let B := (Finset.range (u+1)).sup a
    obtain ⟨q,hqbig,hq⟩ := Nat.exists_infinite_primes (max B p + 1)
    have pq : p<q := by omega
    have small (i : ℕ) (hi : i<u) : a i < q := by
      have hb : a i ≤ B := Finset.le_sup (s:=Finset.range (u+1)) (f:=a) (Finset.mem_range.mpr (by omega : i<u+1))
      omega
    have unused (i : ℕ) (hi : 0 < i) : a i ≠ p*q := by
      intro eq
      by_cases h : i<u
      · have hlt := small i h
        have hqle : q ≤ p*q := Nat.le_mul_of_pos_left _ hp.pos
        omega
      · exact no i (by omega) hi (eq ▸ dvd_mul_right p q)
    have sq : Squarefree (p*q) :=
      (Nat.squarefree_mul ((Nat.coprime_primes hp hq).mpr pq.ne)).mpr ⟨hp.squarefree,hq.squarefree⟩
    have test {i : ℕ} (hi : 0 < i) (hu : 2*u ≤ i)
        (qfree : ∀ j, 0 < j → j < i → i ≤ 2*j → q.Coprime (a j)) : a i ≤ p*q := by
      apply (greedy hi).2
      refine ⟨Nat.mul_pos hp.pos hq.pos,sq,fun j hj _ => unused j hj,?_⟩
      intro j hj hij hwin
      exact Nat.coprime_mul_iff_left.mpr ⟨hp.coprime_iff_not_dvd.mpr (no j (by omega) hj),qfree _ hj hij hwin⟩
    obtain ⟨v,hv,H⟩ := big (p*q)
    let t := max v (2*u+1)
    have no_q (i : ℕ) (hi : t ≤ i) : ¬ q ∣ a i := by
      intro hd
      have hi' : 0 < i := by dsimp [t] at hi; omega
      have hle := test hi' (by dsimp [t] at hi;omega) (fun j hj hij hw =>
        ((greedy hi').1.2.2.2 j hj hij hw).coprime_dvd_left hd)
      have hgt := H i (by dsimp [t] at hi;omega)
      omega
    have hle := test (i:=2*t+1) (by omega) (by dsimp [t];omega) (fun j _ _ hw =>
      hq.coprime_iff_not_dvd.mpr (no_q j (by omega)))
    have hgt := H (2*t+1) (by dsimp [t];omega)
    omega

  have first_prime {p i : ℕ} (hp : p.Prime) (hi : 0 < i) (hd : p ∣ a i)
      (first : ∀ j, 0 < j → j < i → ¬ p ∣ a j) : a i=p := by
    have hle := (greedy hi).2 p ⟨hp.pos,hp.squarefree,
      fun j hj hlt eq => first j hj hlt (eq ▸ dvd_refl p),
      fun j hj hlt _ => hp.coprime_iff_not_dvd.mpr (first j hj hlt)⟩
    exact le_antisymm hle (Nat.le_of_dvd (greedy hi).1.1 hd)

  have primes_in_order {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p<q) :
      ∃ i j, 0 < i ∧ i < j ∧ a i=p ∧ a j=q := by
    classical
    have ever (r : ℕ) (hr : r.Prime) : ∃ i, 0 < i ∧ r ∣ a i := by
      obtain ⟨i,_,hi,hd⟩ := primes_recur hr 0
      exact ⟨i,hi,hd⟩
    let l := Nat.find (ever p hp)
    let h := Nat.find (ever q hq)
    have lspec : 0 < l ∧ p ∣ a l := Nat.find_spec (ever p hp)
    have hspec : 0 < h ∧ q ∣ a h := Nat.find_spec (ever q hq)
    have lfirst (j : ℕ) (hj : 0 < j) (hb : j<l) : ¬p ∣ a j := fun hd => Nat.find_min (ever p hp) hb ⟨hj,hd⟩
    have hfirst (j : ℕ) (hj : 0 < j) (hb : j<h) : ¬q ∣ a j := fun hd => Nat.find_min (ever q hq) hb ⟨hj,hd⟩
    have lp := first_prime hp lspec.1 lspec.2 lfirst
    have hq' := first_prime hq hspec.1 hspec.2 hfirst
    refine ⟨l,h,lspec.1,?_,lp,hq'⟩
    by_contra! hn
    have small := (greedy hspec.1).2 p ⟨hp.pos,hp.squarefree,
      fun j hj hb eq => lfirst j hj (by omega) (eq ▸ dvd_refl p),
      fun j hj hb _ => hp.coprime_iff_not_dvd.mpr (lfirst j hj (by omega))⟩
    omega

  have spacing {p i j : ℕ} (hp : p.Prime) (hi : 0 < i) (hij : i<j)
      (h₁ : p ∣ a i) (h₂ : p ∣ a j) : 2*i < j := by
    by_contra! h
    have hcop := ((greedy (by omega : 0 < j)).1.2.2.2 i hi hij h).coprime_dvd_left h₂
    exact hp.coprime_iff_not_dvd.mp hcop h₁

  have at_two : a 2=2 := by
    have cand : admissible 2 2 := by
      refine ⟨by decide,Nat.prime_two.squarefree,?_,?_⟩
      · intro i hi hj
        have : i=1 := by omega
        simp [this,at_one]
      · intro i hi hj _
        have : i=1 := by omega
        simp [this,at_one]
    have hc := (greedy (n:=2) (by decide)).2 2 cand
    have ha := (greedy (n:=2) (by decide)).1
    have hd := ha.2.2.1 1 (by decide) (by decide)
    rw [at_one] at hd
    have positive := ha.1
    omega

  have schedule (release : ∀ k : ℕ, 3 ≤ k → Even (a (2^k-1))) :
      type_of% @OMA.S_oeis_a355895.main := by
    intro n hn
    constructor
    · intro ev
      by_cases h2 : n=2
      · exact Or.inl h2
      have dvdn := even_iff_two_dvd.mp ev
      have dvd2 : 2 ∣ a 2 := by simp [at_two]
      have dvd7 : 2 ∣ a 7 := even_iff_two_dvd.mp (release 3 (by decide))
      have hn7 : 7 ≤ n := by
        by_contra! hn7
        by_cases h1 : n=1
        · simp [h1,at_one] at dvdn
        by_cases h4 : n≤4
        · have := spacing Nat.prime_two (i:=2) (by decide) (by omega : 2<n) dvd2 dvdn
          omega
        · have := spacing Nat.prime_two hn (by omega : n<7) dvdn dvd7
          omega
      let k := Nat.log 2 (n+1)
      have hlow : 2^k ≤ n+1 := Nat.pow_log_le_self _ (by omega)
      have hupp : n+1 < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) (n+1)
      have hk : 3≤k := by
        by_contra! h
        have hb : (2:ℕ)^(k+1) ≤ 2^3 := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hp : (2:ℕ)^3 ≤ 2^k := Nat.pow_le_pow_right (by decide) hk
      have d := even_iff_two_dvd.mp (release k hk)
      by_cases eq : n=2^k-1
      · exact Or.inr ⟨k,hk,eq⟩
      have bad := spacing Nat.prime_two (by omega : 0 < 2^k-1) (by omega : 2^k-1<n) d dvdn
      rw [pow_succ] at hupp
      omega
    · rintro (rfl|⟨k,hk,rfl⟩)
      · simp [at_two]
      · exact release k hk

  have available_prime (n : ℕ) : ∃ p : ℕ, p.Prime ∧ admissible n p := by
    obtain ⟨p,hmax,hp⟩ := Nat.exists_infinite_primes ((Finset.range n).sup a+1)
    have hlt (i : ℕ) (hi : i<n) : a i < p := by
      have h := Finset.le_sup (s:=Finset.range n) (f:=a) (Finset.mem_range.mpr hi)
      omega
    exact ⟨p,hp,hp.pos,hp.squarefree,fun i _ hi => (hlt i hi).ne,
      fun i hi hj _ => hp.coprime_iff_not_dvd.mpr fun hd =>
        (hlt i hj).not_ge (Nat.le_of_dvd (greedy hi).1.1 hd)⟩

  have supported {n c e : ℕ} (_hn : 0 < n) (he : admissible n e) (even_e : Even e)
      (hc : admissible n c) (odd_c : ¬ Even c) (composite : ¬ c.Prime)
      (wins : ∀ z, admissible n z → c ≤ z) :
      ∀ p, p.Prime → p ∣ c → ∃ j, 0 < j ∧ j < n ∧ a j=2*p := by
    intro p hp hd
    by_contra! unpaired
    have hp2 : 2≠p := fun eq => odd_c (even_iff_two_dvd.mpr (eq ▸ hd))
    have hsq : Squarefree (2*p) :=
      (Nat.squarefree_mul ((Nat.coprime_primes Nat.prime_two hp).mpr hp2)).mpr ⟨Nat.prime_two.squarefree,hp.squarefree⟩
    have candidate : admissible n (2*p) := by
      refine ⟨by have := hp.pos;omega,hsq,unpaired,?_⟩
      intro i hi hb hw
      exact Nat.coprime_mul_iff_left.mpr
        ⟨(he.2.2.2 i hi hb hw).coprime_dvd_left (even_iff_two_dvd.mp even_e),
          (hc.2.2.2 i hi hb hw).coprime_dvd_left hd⟩
    have le := wins _ candidate
    obtain ⟨b,hb⟩ := hd
    have pos : 0 < c := hc.1
    have bpos : 0 < b := Nat.pos_of_ne_zero (fun eq => pos.ne' (by simpa [eq] using hb))
    have b1 : b ≠ 1 := fun eq => composite (by simpa [hb,eq] using hp)
    have b2 : b ≠ 2 := by
      rintro rfl
      exact odd_c (even_iff_two_dvd.mpr (by rw [hb,mul_comm];exact dvd_mul_right _ _))
    have hlt := Nat.mul_lt_mul_of_pos_left (show 2 < b by omega) hp.pos
    rw [mul_comm 2 p] at le
    omega

  have competitive_schedule
      (prime_case : ∀ k : ℕ, 3 ≤ k → ∀ m : ℕ, m.Prime → admissible (2^k-1) m →
        ∃ e, Even e ∧ admissible (2^k-1) e ∧ e ≤ m)
      (composite_case : ∀ k : ℕ, 3 ≤ k → ∀ m : ℕ, ¬ Even m → ¬ m.Prime → admissible (2^k-1) m →
        (∀ p, p.Prime → p ∣ m → ∃ j, 0 < j ∧ j < 2^k-1 ∧ a j=2*p) →
        ∃ e, Even e ∧ admissible (2^k-1) e ∧ e ≤ m) :
      type_of% @OMA.S_oeis_a355895.main := by
    apply schedule
    intro k hk
    let n := 2^k-1
    have hp : (2:ℕ)^3 ≤ 2^k := Nat.pow_le_pow_right (by decide) hk
    have hn : 0 < n := by dsimp [n];omega
    obtain ⟨cand,minimal⟩ := greedy hn
    obtain ⟨q,hq,hqadm⟩ := available_prime n
    obtain ⟨e,he,hcand,_⟩ := prime_case k hk q hq hqadm
    by_contra! odd
    have get : ∃ z, Even z ∧ admissible n z ∧ z ≤ a n := by
      by_cases prime : (a n).Prime
      · exact prime_case k hk _ prime cand
      · exact composite_case k hk _ odd prime cand (supported hn hcand he cand odd prime minimal)
    obtain ⟨z,hz,hza,hzle⟩ := get
    exact odd (le_antisymm (minimal _ hza) hzle ▸ hz)
  have necessity (h : type_of% @OMA.S_oeis_a355895.main) (k : ℕ) (hk : 3 ≤ k) (m : ℕ)
      (hm : admissible (2^k-1) m) : ∃ e, Even e ∧ admissible (2^k-1) e ∧ e ≤ m := by
    have hp : (2:ℕ)^3 ≤ 2^k := Nat.pow_le_pow_right (by decide) hk
    have hn : 0 < 2^k-1 := by omega
    exact ⟨a _,(h _ hn).mpr (Or.inr ⟨k,hk,rfl⟩),(greedy hn).1,(greedy hn).2 _ hm⟩
  exact ⟨fun _ hp u => primes_recur hp u, fun _ _ hp hi hd H => first_prime hp hi hd H, fun _ _ hp hq h => primes_in_order hp hq h, fun _ _ _ hp hi hij h₁ h₂ => spacing hp hi hij h₁ h₂, fun u => by obtain ⟨n,hn,hp,hd⟩ := primes_recur Nat.prime_two u; exact ⟨n,hn,hp,even_iff_two_dvd.mpr hd⟩, ⟨fun h k hk => (h _ (by have hb : (2:ℕ)^3 ≤ 2^k := Nat.pow_le_pow_right (by decide) hk; omega)).mpr (Or.inr ⟨k,hk,rfl⟩),schedule⟩, ⟨fun h => ⟨fun k hk m _ hm => necessity h k hk m hm, fun k hk m _ _ hm _ => necessity h k hk m hm⟩,fun h => competitive_schedule h.1 h.2⟩⟩

theorem prime_divisors_recur :
    ∀ p : ℕ, p.Prime → ∀ u : ℕ, ∃ n ≥ u, 0 < n ∧ p ∣ a n :=
  squarefree_two_up_facts.1

theorem first_multiple_is_prime :
    ∀ p i : ℕ, p.Prime → 0 < i → p ∣ a i → (∀ j, 0 < j → j < i → ¬ p ∣ a j) → a i=p :=
  squarefree_two_up_facts.2.1

theorem prime_terms_in_order :
    ∀ p q : ℕ, p.Prime → q.Prime → p < q → ∃ i j, 0 < i ∧ i < j ∧ a i=p ∧ a j=q :=
  squarefree_two_up_facts.2.2.1

theorem prime_occurrence_spacing :
    ∀ p i j : ℕ, p.Prime → 0 < i → i < j → p ∣ a i → p ∣ a j → 2*i < j :=
  squarefree_two_up_facts.2.2.2.1

theorem even_terms_recur :
    ∀ u : ℕ, ∃ n ≥ u, 0 < n ∧ Even (a n) :=
  squarefree_two_up_facts.2.2.2.2.1

theorem dyadic_release_criterion :
    (type_of% @OMA.S_oeis_a355895.main) ↔ (∀ k : ℕ, 3 ≤ k → Even (a (2^k-1))) :=
  squarefree_two_up_facts.2.2.2.2.2.1

theorem competitor_criterion :
    let admissible (n m : ℕ) : Prop := 0 < m ∧ Squarefree m ∧
      (∀ i, 0 < i → i < n → a i ≠ m) ∧
      ∀ i, 0 < i → i < n → n ≤ 2*i → m.Coprime (a i)
    (type_of% @OMA.S_oeis_a355895.main) ↔ (∀ k : ℕ, 3 ≤ k → ∀ m : ℕ, m.Prime → admissible (2^k-1) m →
        ∃ e, Even e ∧ admissible (2^k-1) e ∧ e ≤ m) ∧ (∀ k : ℕ, 3 ≤ k → ∀ m : ℕ, ¬ Even m → ¬ m.Prime → admissible (2^k-1) m →
        (∀ p, p.Prime → p ∣ m → ∃ j, 0 < j ∧ j < 2^k-1 ∧ a j=2*p) →
        ∃ e, Even e ∧ admissible (2^k-1) e ∧ e ≤ m) :=
  squarefree_two_up_facts.2.2.2.2.2.2

end ParallelA355895

namespace OMA.R_oeis_a355895_R1

open OMA.S_oeis_a355895 ParallelA355895

/-- Eligible primes at the predicted even indices have a weakly smaller even competitor. -/
def H1 : Prop :=
  let admissible (n m : ℕ) : Prop := 0 < m ∧ Squarefree m ∧
    (∀ i, 0 < i → i < n → a i ≠ m) ∧
    ∀ i, 0 < i → i < n → n ≤ 2*i → m.Coprime (a i)
  ∀ k : ℕ, 3 ≤ k → ∀ m : ℕ, m.Prime → admissible (2^k-1) m →
      ∃ e, Even e ∧ admissible (2^k-1) e ∧ e ≤ m

/-- Odd composites whose every prime factor was previously paired with 2 have an even competitor. -/
def H2 : Prop :=
  let admissible (n m : ℕ) : Prop := 0 < m ∧ Squarefree m ∧
    (∀ i, 0 < i → i < n → a i ≠ m) ∧
    ∀ i, 0 < i → i < n → n ≤ 2*i → m.Coprime (a i)
  ∀ k : ℕ, 3 ≤ k → ∀ m : ℕ, ¬ Even m → ¬ m.Prime → admissible (2^k-1) m →
      (∀ p, p.Prime → p ∣ m → ∃ j, 0 < j ∧ j < 2^k-1 ∧ a j=2*p) →
      ∃ e, Even e ∧ admissible (2^k-1) e ∧ e ≤ m

theorem necessary (h : type_of% @OMA.S_oeis_a355895.main) : H1 ∧ H2 :=
  competitor_criterion.mp h

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a355895.main :=
  fun primes composites => competitor_criterion.mpr ⟨primes, composites⟩

end OMA.R_oeis_a355895_R1
