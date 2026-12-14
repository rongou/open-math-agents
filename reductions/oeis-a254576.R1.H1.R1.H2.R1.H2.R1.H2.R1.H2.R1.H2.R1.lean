import OMAReductions.R_oeis_a254576_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @k-karthik-pai
namespace OMA.R_oeis_a254576_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/- Compare the Euler ratio in the low primes and the remaining factors.
The low-prime check uses the support exclusions at 7, 11, and 13.
The tail uses the same telescoping inequality as the 5-divisible branch
(PR 272494). The retained congruence records the equation at each factor. -/

lemma single (b q : ℕ) (h : b+3 ≤ q) :
    b * q^2 ≤ (b+2) * (q-1)^2 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [show b+3+k-1 = b+2+k by omega]
  calc
    _ ≤ b * (b+3+k)^2 + (3*b + 2*b*k + 2*k^2 + 8*k + 8) := Nat.le_add_right _ _
    _ = _ := by ring

lemma spaced (s : Finset ℕ) (b : ℕ)
    (hs : ∀ q ∈ s, b+3 ≤ q ∧ q % 2 = 1) :
    b * (∏ q ∈ s, q)^2 ≤ (b + 2*s.card) * (∏ q ∈ s, (q-1))^2 := by
  induction s using Finset.induction_on_min generalizing b with
  | empty => simp
  | insert q s lt ih =>
    have nq : q ∉ s := fun h => (lt_self_iff_false q).mp (lt q h)
    obtain ⟨lo, res⟩ := hs q (Finset.mem_insert_self _ _)
    have tail := ih (b+2) (by
      intro r hr
      have h := lt r hr
      have hr' := hs r (Finset.mem_insert_of_mem hr)
      exact ⟨by omega, hr'.2⟩)
    rw [Finset.prod_insert nq, Finset.prod_insert nq, Finset.card_insert_of_notMem nq,
        mul_pow, mul_pow, ← mul_assoc]
    calc
      _ ≤ ((b+2)*(q-1)^2) * (∏ r ∈ s, r)^2 :=
        Nat.mul_le_mul_right _ (single b q lo)
      _ = (q-1)^2 * ((b+2) * (∏ r ∈ s, r)^2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ tail
      _ = _ := by ring

private theorem subsetBound (s t : Finset ℕ) (sub : s ⊆ t) (C : ℕ)
    (bound : 200 * (∏ q ∈ t, q) ≤ C * ∏ q ∈ t, (q-1))
    (pos : ∀ q ∈ t, 0 < q) :
    200 * (∏ q ∈ s, q) ≤ C * ∏ q ∈ s, (q-1) := by
  have hp : 0 < ∏ q ∈ t \ s, q :=
    Finset.prod_pos fun q h => pos q (Finset.mem_sdiff.mp h).1
  have le : (∏ q ∈ t \ s, (q-1)) ≤ ∏ q ∈ t \ s, q :=
    Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun q _ => Nat.sub_le _ _)
  apply Nat.le_of_mul_le_mul_left _ hp
  rw [mul_left_comm _ 200, mul_left_comm _ C, Finset.prod_sdiff sub]
  exact bound.trans (Nat.mul_le_mul_left C (by
    rw [← Finset.prod_sdiff (f := fun q => q-1) sub]
    exact Nat.mul_le_mul_right _ le))

private theorem noSmallDiv {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    q = p ∨ q % p ≠ 0 := by
  by_cases he : q = p
  · exact Or.inl he
  · right
    intro h
    exact he (((Nat.dvd_prime hq).mp (Nat.dvd_of_mod_eq_zero h)).resolve_left hp.ne_one).symm

private def wheel (q : ℕ) : Prop :=
  q % 2 = 1 ∧ q % 3 ≠ 0 ∧ q % 5 ≠ 0 ∧ q ≠ 1 ∧
  (q = 7 ∨ q % 7 ≠ 0) ∧ (q = 11 ∨ q % 11 ≠ 0)  ∧
  (q = 13 ∨ q % 13 ≠ 0) ∧ (q = 17 ∨ q % 17 ≠ 0)  ∧
  (q = 19 ∨ q % 19 ≠ 0) ∧ (q = 23 ∨ q % 23 ≠ 0)  ∧
  (q = 29 ∨ q % 29 ≠ 0) ∧ (q = 31 ∨ q % 31 ≠ 0)

private instance (q : ℕ) : Decidable (wheel q) := by unfold wheel; infer_instance

private def screen (p q : ℕ) (member : Bool) : Prop :=
  if member then q%p ≠ 1 else q ≠ p

private instance (p q : ℕ) (member : Bool) : Decidable (screen p q member) := by
  unfold screen
  infer_instance

private def headSet (u v w : Bool) : Finset ℕ :=
  (Finset.range 1024).filter fun q => wheel q ∧ screen 7 q u ∧ screen 11 q v ∧ screen 13 q w

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem headBound (u v w : Bool) :
    200 * (∏ q ∈ headSet u v w, q) ≤ (if w then 493 else 483) * ∏ q ∈ headSet u v w, (q-1) := by
  cases u <;> cases v <;> cases w <;> decide +kernel

private theorem cutoff (s : Finset ℕ) (hp : ∀ q ∈ s, q.Prime ∧ Odd q)
    (no3 : 3 ∉ s) (no5 : 5 ∉ s) (excl : ∀ r ∈ s, ∀ q ∈ s, q%r ≠ 1) :
    let T := s.filter (fun q => q < 1024)
    200 * (∏ q ∈ T, q) ≤ (if 13 ∈ s then 493 else 483) * ∏ q ∈ T, (q-1) := by
  let u := decide (7 ∈ s)
  let v := decide (11 ∈ s)
  let w := decide (13 ∈ s)
  have h := headBound u v w
  have hs (r q : ℕ) (hq : q ∈ s) : screen r q (decide (r ∈ s)) := by
    by_cases hr : r ∈ s
    · simpa [screen,hr] using excl r hr q hq
    · simpa [screen,hr] using (show q ≠ r from fun h => hr (h ▸ hq))
  have sub : s.filter (fun q => q < 1024) ⊆ headSet u v w := by
    intro q hq
    obtain ⟨m,lt⟩ := Finset.mem_filter.mp hq
    have h3 := (noSmallDiv Nat.prime_three (hp q m).1).resolve_left (fun h => no3 (h ▸ m))
    have h5 := (noSmallDiv (by decide : (5:ℕ).Prime) (hp q m).1).resolve_left (fun h => no5 (h ▸ m))
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lt, ?_, hs 7 q m, hs 11 q m, hs 13 q m⟩
    exact ⟨Nat.odd_iff.mp (hp q m).2,h3,h5,(hp q m).1.ne_one,
      noSmallDiv (by decide : (7:ℕ).Prime) (hp q m).1, noSmallDiv (by decide : (11:ℕ).Prime) (hp q m).1,
      noSmallDiv (by decide : (13:ℕ).Prime) (hp q m).1, noSmallDiv (by decide : (17:ℕ).Prime) (hp q m).1,
      noSmallDiv (by decide : (19:ℕ).Prime) (hp q m).1, noSmallDiv (by decide : (23:ℕ).Prime) (hp q m).1,
      noSmallDiv (by decide : (29:ℕ).Prime) (hp q m).1, noSmallDiv (by decide : (31:ℕ).Prime) (hp q m).1⟩
  have pos : ∀ q ∈ headSet u v w, 0 < q := by
    intro q hq
    have hq' : wheel q := (Finset.mem_filter.mp hq).2.1
    have := hq'.1
    omega
  simpa [w] using subsetBound _ _ sub (if w then 493 else 483) h pos

private theorem estimate (s : Finset ℕ) (hp : ∀ q ∈ s, q.Prime ∧ Odd q)
    (no3 : 3 ∉ s) (no5 : 5 ∉ s) (excl : ∀ r ∈ s, ∀ q ∈ s, q%r ≠ 1)
    (few : (s.filter (fun q => 1024 ≤ q)).card ≤ if 13 ∈ s then 243 else 273) :
    200 * (∏ q ∈ s, q) < 599 * ∏ q ∈ s, (q-1) := by
  let u := s.filter (fun q => q < 1024)
  let v := s \ u
  let C := if 13 ∈ s then 493 else 483
  have sub : u ⊆ s := Finset.filter_subset _ _
  have sm : 200 * (∏ q ∈ u, q) ≤ C * ∏ q ∈ u, (q-1) := cutoff s hp no3 no5 excl
  have lg := spaced v 1022 (by
    intro q hq
    obtain ⟨mem,out⟩ := Finset.mem_sdiff.mp hq
    have lo : ¬ q < 1024 := fun h => out (Finset.mem_filter.mpr ⟨mem,h⟩)
    have res := Nat.odd_iff.mp (hp q mem).2
    exact ⟨by omega,res⟩)
  have size : v.card ≤ if 13 ∈ s then 243 else 273 := by
    apply le_trans (Finset.card_le_card _) few
    intro q hq
    obtain ⟨mem,out⟩ := Finset.mem_sdiff.mp hq
    exact Finset.mem_filter.mpr ⟨mem, le_of_not_gt (fun h => out (Finset.mem_filter.mpr ⟨mem,h⟩))⟩
  have num : (1022+2*v.card) * C^2 < 1022*599^2 := by
    by_cases h : 13 ∈ s <;> simp [h,C] at size ⊢ <;> norm_num at * <;> omega
  let D := ∏ q ∈ s, (q-1)
  have pos : 0 < D := Finset.prod_pos fun q h => by have := (hp q h).1.two_le; omega
  have splitP : (∏ q ∈ s, q) = (∏ q ∈ v, q) * ∏ q ∈ u, q := (Finset.prod_sdiff sub).symm
  have splitD : D = (∏ q ∈ v, (q-1)) * ∏ q ∈ u, (q-1) := (Finset.prod_sdiff sub).symm
  change _ < 599 * D
  apply lt_of_not_ge
  intro rev
  have hlt : 1022 * (200 * (∏ q ∈ s, q))^2 < 1022 * (599 * D)^2 := by
    calc
      _ = (1022 * (∏ q ∈ v, q)^2) * (200 * ∏ q ∈ u, q)^2 := by rw [splitP]; ring
      _ ≤ _ := Nat.mul_le_mul lg (Nat.pow_le_pow_left sm 2)
      _ = ((1022+2*v.card)*C^2)*D^2 := by rw [splitD]; ring
      _ < (1022*599^2) * D^2 := Nat.mul_lt_mul_of_pos_right num (by positivity)
      _ = _ := by ring
  exact (not_le_of_gt hlt) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left rev 2))

private theorem totientProduct {n : ℕ} (sf : Squarefree n) (hn : 0 < n) :
    n.totient = ∏ q ∈ n.primeFactors, (q-1) := by
  rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree sf,
    Nat.div_self hn, one_mul]

private theorem atEachPrime {n : ℕ} (sf : Squarefree n) (hn : 0 < n)
    (eq : n+1=3*n.totient) :
    ∀ q ∈ n.primeFactors, q ∣ 3*(∏ r ∈ n.primeFactors.erase q, (r-1))+1 := by
  intro q hq
  let D := ∏ r ∈ n.primeFactors.erase q, (r-1)
  have part : n.totient = (q-1)*D := by
    rw [totientProduct sf hn, ← Finset.mul_prod_erase n.primeFactors (fun r => r-1) hq]
  have qsub : q-1+1=q := by have := (Nat.prime_of_mem_primeFactors hq).two_le; omega
  rw [part] at eq
  have bridge : n+(3*D+1) = q*(3*D) := by
    nlinarith only [eq, congrArg (fun x : ℕ => x*(3*D)) qsub]
  have hd : q ∣ n+(3*D+1) := by rw [bridge]; exact dvd_mul_right _ _
  exact (Nat.dvd_add_iff_right (Nat.dvd_of_mem_primeFactors hq)).mpr hd

def H1 : Prop :=
  ∀ n : ℕ, n ≠ 0 → Squarefree n → n%96=95 → ¬3 ∣ n → ¬5 ∣ n →
    98 ≤ n.primeFactors.card → 13 ∈ n.primeFactors →
    244 ≤ (n.primeFactors.filter (fun q => 1024 ≤ q)).card →
    (∀ r ∈ n.primeFactors, ∀ q ∈ n.primeFactors, q%r ≠ 1) →
    (∀ q ∈ n.primeFactors, q ∣ 3*(∏ r ∈ n.primeFactors.erase q, (r-1))+1) →
    3*2^n.primeFactors.card ∣ n+1 →
    n+1 ≠ 3*n.totient

def H2 : Prop :=
  ∀ n : ℕ, n ≠ 0 → Squarefree n → n%96=95 → ¬3 ∣ n → ¬5 ∣ n →
    98 ≤ n.primeFactors.card → 13 ∉ n.primeFactors →
    274 ≤ (n.primeFactors.filter (fun q => 1024 ≤ q)).card →
    (∀ r ∈ n.primeFactors, ∀ q ∈ n.primeFactors, q%r ≠ 1) →
    (∀ q ∈ n.primeFactors, q ∣ 3*(∏ r ∈ n.primeFactors.erase q, (r-1))+1) →
    3*2^n.primeFactors.card ∣ n+1 →
    n+1 ≠ 3*n.totient

theorem main : H1 → H2 → OMA.R_oeis_a254576_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn0 sf nres no3 no5 card _ eqn
  have hn : 0 < n := by omega
  have no3' : 3 ∉ n.primeFactors := fun h => no3 (Nat.dvd_of_mem_primeFactors h)
  have no5' : 5 ∉ n.primeFactors := fun h => no5 (Nat.dvd_of_mem_primeFactors h)
  have primes : ∀ q ∈ n.primeFactors, q.Prime ∧ Odd q := by
    intro q hq
    have prime := Nat.prime_of_mem_primeFactors hq
    refine ⟨prime, ?_⟩
    rcases prime.eq_two_or_odd with rfl | h
    · have d := Nat.mod_eq_zero_of_dvd (Nat.dvd_of_mem_primeFactors hq)
      omega
    · exact Nat.odd_iff.mpr h
  have exclude : ∀ r ∈ n.primeFactors, ∀ q ∈ n.primeFactors, q % r ≠ 1 := by
    intro r hr q hq hc
    have rpos := (primes r hr).1.two_le
    have qpos := (primes q hq).1.two_le
    have div : r ∣ q-1 := by
      refine ⟨q/r, ?_⟩
      have spec := Nat.mod_add_div q r
      omega
    have dt := Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hq)
    rw [Nat.totient_prime (primes q hq).1] at dt
    have ds : r ∣ n+1 := by
      rw [eqn]
      exact dvd_mul_of_dvd_right (div.trans dt) 3
    have done : r ∣ 1 := (Nat.dvd_add_iff_right (Nat.dvd_of_mem_primeFactors hr)).mpr ds
    have := Nat.le_of_dvd (by decide : 0 < 1) done
    omega
  have size : (if 13 ∈ n.primeFactors then 244 else 274) ≤
      (n.primeFactors.filter (fun q => 1024 ≤ q)).card := by
    by_contra! few
    have f : (n.primeFactors.filter (fun q => 1024 ≤ q)).card ≤
        if 13 ∈ n.primeFactors then 243 else 273 := by
      by_cases h : 13 ∈ n.primeFactors <;> simp [h] at few ⊢ <;> omega
    have bound := estimate n.primeFactors primes no3' no5' exclude f
    rw [Nat.prod_primeFactors_of_squarefree sf, ← totientProduct sf hn] at bound
    have big : 1024 ≤ n := by
      calc
        1024 = 2^10 := by decide
        _ ≤ 2^n.primeFactors.card := Nat.pow_le_pow_right (by decide) (by omega)
        _ = ∏ q ∈ n.primeFactors, 2 := by rw [Finset.prod_const]
        _ ≤ ∏ q ∈ n.primeFactors, q :=
          Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun q hq => (primes q hq).1.two_le)
        _ = n := Nat.prod_primeFactors_of_squarefree sf
    omega
  have powDvd : 2^n.primeFactors.card ∣ n.totient := by
    rw [totientProduct sf hn, ← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro q hq
    have := Nat.odd_iff.mp (primes q hq).2
    omega
  have div : 3*2^n.primeFactors.card ∣ n+1 := by
    rw [eqn]
    exact Nat.mul_dvd_mul_left 3 powDvd
  by_cases h : 13 ∈ n.primeFactors
  · exact h1 n hn0 sf nres no3 no5 card h (by simpa [h] using size)
      exclude (atEachPrime sf hn eqn) div eqn
  · exact h2 n hn0 sf nres no3 no5 card h (by simpa [h] using size)
      exclude (atEachPrime sf hn eqn) div eqn

end OMA.R_oeis_a254576_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1


