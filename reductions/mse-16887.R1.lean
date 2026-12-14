import OMAStatements.S_mse_16887

/-!
# A dyadic circle method reduction of mse-16887

Author: Ethan
Credit: @Ethant35

First, both signed projections of a solution are multiples of 40.
The prime factor argument is global. Local congruences alone would
allow both coordinates to be 10 modulo 20. A separate descent excludes
the whole diagonal. Projected sieving plus a kernel calculation then
puts the larger coordinate at least 40960.

After dividing both coordinates by 20, split z into four residues modulo
160000. In each dyadic shell use two quartic exponential sums and a sum
of four quadratics. The period is larger than each exponent being
compared, so orthogonality detects exact equality. The zero mode has
mass 2/625 at every scale. The two remaining analytic questions ask
for a lower mean on short rational arcs and a one-sided subsequential
bound off them. Together they are sufficient even for unbounded
positive blocks. Neither estimate is claimed here.

The motivation for a logarithmic count is the heuristic in
https://math.stackexchange.com/a/1867554 . The normalization and
the finite identities below do not assume that heuristic.
-/

namespace OMA.R_mse_16887_R1

lemma inert_pair {p : ℕ} [Fact p.Prime] (h2 : ¬ IsSquare (2 : ZMod p))
    (z t : ZMod p) (h : z^2 = 2*t^2) : z = 0 ∧ t = 0 := by
  by_cases ht : t = 0
  · rw [ht] at h
    simp at h
    exact ⟨h, ht⟩
  · exfalso
    apply h2
    refine ⟨z/t, ?_⟩
    rw [← pow_two, div_pow, h]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero 2 ht)).symm

lemma inert_nat {p z t : ℕ} [Fact p.Prime] (h2 : ¬ IsSquare (2 : ZMod p))
    (h : z^2 ≡ 2*t^2 [MOD p]) : p ∣ z ∧ p ∣ t := by
  have hv := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  push_cast at hv
  obtain ⟨hz,ht⟩ := inert_pair h2 _ _ hv
  exact ⟨(ZMod.natCast_eq_zero_iff _ _).mp hz, (ZMod.natCast_eq_zero_iff _ _).mp ht⟩

lemma incompatible_minus_three {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (h3 : p % 3 = 2) (u : ZMod p) : u^2 ≠ -3 := by
  intro h
  have nh : (2 : ZMod p) ≠ 0 := by
    have : ¬p ∣ 2 := fun hd => hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp hd)
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp this
  let w := (u-1)/2
  have hw : w^2 + w + 1 = 0 := by
    dsimp [w]
    field_simp
    linear_combination h
  have hw3 : w^3 = 1 := by linear_combination (w-1)*hw
  have hw1 : w ≠ 1 := by
    intro he
    rw [he] at hw
    have hzero : (3 : ZMod p) = 0 := by linear_combination hw
    have hd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using hzero)
    have heq := (Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).mp hd
    omega
  have hw0 : w ≠ 0 := by intro h0; rw [h0] at hw3; simp at hw3
  have dv := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hw0)
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [orderOf_eq_prime hw3 hw1] at dv
  omega

lemma projected_sieve {q r z t p : ℕ} [Fact p.Prime]
    (h : z^2 + q^4 = 2*t^2 + 1) (he : 4*t = 3*q^2+r^2)
    (hp : p % 8 = 3 ∨ p % 8 = 5) (hr : q^4 ≡ 1 [MOD p]) :
    p ∣ z ∧ p ∣ t ∧ q^4 ≡ 1 [MOD p^2] ∧ p % 3 ≠ 2 := by
  have hp2 : p ≠ 2 := by omega
  have h2 : ¬ IsSquare (2 : ZMod p) := by rw [ZMod.exists_sq_eq_two_iff hp2]; omega
  have hn : z^2 ≡ 2*t^2 [MOD p] := by
    apply Nat.ModEq.add_right_cancel' 1
    apply (hr.symm.add_left _).trans
    rw [h]
  obtain ⟨hz,ht⟩ := inert_nat h2 hn
  refine ⟨hz,ht,?_,?_⟩
  · have hz2 : z^2 ≡ 0 [MOD p^2] := Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow_of_dvd hz 2)
    have ht2 : 2*t^2 ≡ 0 [MOD p^2] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd ht 2) _)
    apply Nat.ModEq.add_left_cancel hz2
    rw [h]
    exact ht2.add_right _
  · intro hp3
    have hq : (q:ZMod p)^4 = 1 := by
      have hh := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hr
      simpa using hh
    have hnq : (q:ZMod p) ≠ 0 := by intro hq0; rw [hq0] at hq; simp at hq
    have hte : (t:ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr ht
    have he' : 4*(t:ZMod p) = 3*(q:ZMod p)^2 + (r:ZMod p)^2 := by
      have hk := congrArg (fun a : ℕ => (a : ZMod p)) he
      simpa using hk
    rw [hte, mul_zero] at he'
    apply incompatible_minus_three hp2 hp3 ((r:ZMod p)/q)
    rw [div_pow]
    apply (div_eq_iff (pow_ne_zero 2 hnq)).mpr
    linear_combination -he'

lemma pm_one_mul {a b : ℕ} (h : a % 8 = 1 ∨ a % 8 = 7)
    (h' : b % 8 = 1 ∨ b % 8 = 7) : (a*b) % 8 = 1 ∨ (a*b) % 8 = 7 := by
  rw [Nat.mul_mod]
  rcases h with h | h <;> rcases h' with h' | h' <;> rw [h,h'] <;> decide

/-- Remove split prime factors singly and inert ones in pairs. The cofactor
is required to avoid only the inert primes in the current divisor. -/
lemma norm_component (n d z t : ℕ) (hn : ¬2 ∣ n) (hnorm : z^2 + n*d = 2*t^2)
    (hc : ∀ p : ℕ, p.Prime → ¬ IsSquare (2 : ZMod p) → p ∣ n → ¬ p ∣ d) :
    n % 8 = 1 ∨ n % 8 = 7 := by
  induction n using Nat.strong_induction_on generalizing d z t with
  | h n ih =>
    by_cases hn1 : n = 1
    · rw [hn1]; decide
    obtain ⟨p,hp,hpn⟩ := Nat.exists_prime_and_dvd hn1
    let _ : Fact p.Prime := ⟨hp⟩
    have hp2 : p ≠ 2 := fun e => hn (e ▸ hpn)
    have pos : 0 < n := by omega
    have pgt := hp.one_lt
    by_cases h2 : IsSquare (2 : ZMod p)
    · obtain ⟨m,hm⟩ := hpn
      have hmpos : 0 < m := Nat.pos_of_ne_zero (by intro he; rw [hm,he,mul_zero] at pos; omega)
      have hml : m < n := by rw [hm]; nlinarith
      have hm2 : ¬ 2 ∣ m := fun he => hn (hm ▸ dvd_mul_of_dvd_right he _)
      have hnorm' : z^2 + m*(p*d) = 2*t^2 := by rw [hm] at hnorm; rw [mul_left_comm, ← mul_assoc]; exact hnorm
      have hcm : ∀ l : ℕ, l.Prime → ¬ IsSquare (2 : ZMod l) → l ∣ m → ¬ l ∣ p*d := by
        intro l hl hl2 hld hv
        rcases hl.dvd_mul.mp hv with he | he
        · have := (Nat.prime_dvd_prime_iff_eq hl hp).mp he
          subst l
          exact hl2 h2
        · exact hc l hl hl2 (hm ▸ dvd_mul_of_dvd_right hld _) he
      rw [hm]
      exact pm_one_mul ((ZMod.exists_sq_eq_two_iff hp2).mp h2) (ih m hml (p*d) z t hm2 hnorm' hcm)
    · have hmod : z^2 ≡ 2*t^2 [MOD p] := by
        have hm : n*d ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hpn _)
        rw [← hnorm]
        simpa using (hm.symm.add_left (z^2))
      obtain ⟨hz,ht⟩ := inert_nat h2 hmod
      have hpp : p^2 ∣ n*d := by
        apply (Nat.dvd_add_iff_right (pow_dvd_pow_of_dvd hz 2)).mpr
        rw [hnorm]
        exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd ht 2) _
      have hpn2 := ((hp.coprime_iff_not_dvd.mpr (hc p hp h2 hpn)).pow_left 2).dvd_of_dvd_mul_right hpp
      obtain ⟨m,hm⟩ := hpn2
      obtain ⟨v,rfl⟩ := hz
      obtain ⟨w,rfl⟩ := ht
      have hmp : 0 < m := Nat.pos_of_ne_zero (by intro he; rw [hm,he,mul_zero] at pos; omega)
      have hml : m < n := by
        rw [hm]
        exact lt_mul_of_one_lt_left hmp (Nat.one_lt_pow (by decide) pgt)
      have hm2 : ¬ 2 ∣ m := fun he => hn (hm ▸ dvd_mul_of_dvd_right he _)
      have hnm : v^2 + m*d = 2*w^2 := by
        apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2)
        rw [hm] at hnorm
        convert hnorm using 1 <;> ring
      have hcm : ∀ l : ℕ, l.Prime → ¬ IsSquare (2 : ZMod l) → l ∣ m → ¬ l ∣ d :=
        fun l hl h2l hld => hc l hl h2l (hm ▸ dvd_mul_of_dvd_right hld _)
      have hp8 : (p^2)%8 = 1 := by
        have ho := hp.odd_of_ne_two hp2
        rw [Nat.odd_iff] at ho
        rw [Nat.pow_mod]
        have test : ∀ q : Fin 8, q.val%2=1 → q.val^2%8=1 := by decide
        exact test ⟨p%8, by omega⟩ (by change p%8%2=1; omega)
      rw [hm]
      exact pm_one_mul (Or.inl hp8) (ih m hml d v w hm2 hnm hcm)

lemma odd_factor_four {n p : ℕ} (hn : ¬ 2 ∣ n) (hp : p.Prime) (hd : p ∣ n) :
    ¬ p ∣ 4 := by
  intro h
  have hd2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2^2 from h)
  have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd2
  exact hn (this ▸ hd)

lemma projection_eight {q z t : ℕ} (he : 2 ∣ q) (h : z^2 + q^4 = 2*t^2 + 1) : 8 ∣ q := by
  cases q with
  | zero => simp
  | succ k =>
    have hk : ¬ 2 ∣ k := by omega
    have hk' : ¬ 2 ∣ k+2 := by omega
    have hm : k%8=1 ∨ k%8=7 := by
      apply norm_component k ((k+2)*((k+1)^2+1)) z t hk
      · nlinarith
      intro p hp _ hpk hd
      rw [show (k+2)*((k+1)^2+1) = 4+k*(k^2+4*k+6) by ring] at hd
      exact odd_factor_four hk hp hpk ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_left hpk _)).mpr hd)
    have hn : (k+2)%8=1 ∨ (k+2)%8=7 := by
      apply norm_component (k+2) (k*((k+1)^2+1)) z t hk'
      · nlinarith
      intro p hp _ hpk hd
      have hs : p ∣ k*((k+1)^2+1)+4 := by
        rw [show k*((k+1)^2+1)+4 = (k+2)*(k^2+2) by ring]
        exact dvd_mul_of_dvd_left hpk _
      exact odd_factor_four hk' hp hpk ((Nat.dvd_add_iff_right hd).mpr hs)
    omega

set_option maxHeartbeats 1200000 in
lemma base_ten {x y z : ℕ} (h : x^4+y^4+1=z^2) : 10 ∣ x ∧ 10 ∣ y := by
  have tab : ∀ a b c : Fin 20, a.val^4 + b.val^4 + 1 ≡ c.val^2 [MOD 20] →
      10 ∣ a.val ∧ 10 ∣ b.val := by decide +kernel
  have e : (x%20)^4+(y%20)^4+1 ≡ (z%20)^2 [MOD 20] := by
    apply ((((Nat.mod_modEq x 20).pow 4).add ((Nat.mod_modEq y 20).pow 4)).add_right 1).trans
    rw [h]
    exact ((Nat.mod_modEq z 20).pow 2).symm
  have t := tab ⟨x%20,by omega⟩ ⟨y%20,by omega⟩ ⟨z%20,by omega⟩ e
  dsimp only at t
  omega

lemma both_projections {x y z : ℕ} (hxy : y ≤ x) (h : x^4+y^4+1=z^2) :
    (∃ t, z^2+(x+y)^4=2*t^2+1 ∧ 4*t=3*(x+y)^2+(x-y)^2) ∧
    (∃ t, z^2+(x-y)^4=2*t^2+1 ∧ 4*t=3*(x-y)^2+(x+y)^2) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hxy
  rw [Nat.add_sub_cancel_left]
  constructor
  · refine ⟨d^2+3*d*y+3*y^2,?_,by ring⟩
    rw [← h]
    ring
  · refine ⟨d^2+d*y+y^2,?_,by ring⟩
    rw [← h]
    ring

lemma forty {x y z : ℕ} (hxy : y ≤ x) (h : x^4+y^4+1=z^2) :
    40 ∣ x+y ∧ 40 ∣ x-y := by
  obtain ⟨hx,hy⟩ := base_ten h
  obtain ⟨⟨t,ht,_⟩,⟨w,hw,_⟩⟩ := both_projections hxy h
  have hm := projection_eight (by omega : 2 ∣ x+y) ht
  have hn := projection_eight (by omega : 2 ∣ x-y) hw
  omega

set_option maxHeartbeats 1800000 in
lemma three_screen {q r z : ℕ} (h : q^4+6*q^2*r^2+r^4+8=8*z^2) :
    3 ∣ q ∨ (q^4 % 9 = 1 ∧ q^4 % 27 ≠ 1) := by
  have tab : ∀ a b c : Fin 27,
      a.val^4+6*a.val^2*b.val^2+b.val^4+8 ≡ 8*c.val^2 [MOD 27] →
      3 ∣ a.val ∨ (a.val^4 % 9 = 1 ∧ a.val^4 % 27 ≠ 1) := by decide +kernel
  have eq := Nat.mod_modEq q 27
  have er := Nat.mod_modEq r 27
  have ez := Nat.mod_modEq z 27
  have ht : (q%27)^4+6*(q%27)^2*(r%27)^2+(r%27)^4+8 ≡ 8*(z%27)^2 [MOD 27] := by
    apply ((((eq.pow 4).add (((eq.pow 2).mul_left 6).mul (er.pow 2))).add (er.pow 4)).add_right 8).trans
    rw [h]
    exact ((ez.pow 2).mul_left 8).symm
  have h0 := tab ⟨q%27, by omega⟩ ⟨r%27, by omega⟩ ⟨z%27, by omega⟩ ht
  dsimp only at h0
  have h1 : (q%27)^4%9 = q^4%9 := (eq.pow 4).of_dvd (by decide : 9 ∣ 27)
  have h2 : (q%27)^4%27 = q^4%27 := eq.pow 4
  rw [h1,h2] at h0
  omega

lemma projection_admissible {q r z : ℕ}
    (ht : ∃ t, z^2 + q^4 = 2*t^2 + 1 ∧ 4*t = 3*q^2+r^2) :
  (3 ∣ q ∨ (q^4 % 9 = 1 ∧ q^4 % 27 ≠ 1)) ∧
  ∀ p : ℕ, p.Prime → (p%8 = 3 ∨ p%8 = 5) → q^4 ≡ 1 [MOD p] →
    q^4 ≡ 1 [MOD p^2] ∧ p%3 ≠ 2 := by
  obtain ⟨t,h,he⟩ := ht
  refine ⟨three_screen (r := r) (z := z) ?_,?_⟩
  · have hsq := congrArg (fun k : ℕ => k^2) he
    nlinarith only [hsq,h]
  · intro p hp h2 hr
    let _ : Fact p.Prime := ⟨hp⟩
    exact (projected_sieve h he h2 hr).2.2

lemma projected_formula {u v : ℕ} (h : v ≤ u) :
    (20*(u+v))^4 + (20*(u-v))^4 + 1 = 320000*(u^4+6*u^2*v^2+v^4)+1 := by
  obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/mo-206492.lean#L467-L475 (via LTS Wiki)
private lemma exists_pow_of_coprime_mul_eq_pow {m n c k : ℕ}
    (hcop : Nat.Coprime m n) (h : m * n = c ^ k) :
    ∃ a b : ℕ, m = a ^ k ∧ n = b ^ k := by
  have hm : ∃ a, m = a ^ k := exists_eq_pow_of_mul_eq_pow (isUnit_iff_eq_one.mpr hcop) h
  have hn : ∃ b, n = b ^ k :=
    exists_eq_pow_of_mul_eq_pow (isUnit_iff_eq_one.mpr hcop.symm) (by rw [mul_comm, h])
  rcases hm with ⟨a, ha⟩
  rcases hn with ⟨b, hb⟩
  exact ⟨a, b, ha, hb⟩

lemma split_eight_fourth {a b t : ℕ} (hc : Nat.Coprime a b) (hb : ¬ 2 ∣ b)
    (h : a*b = 8*t^4) : ∃ u v : ℕ, a=8*u^4 ∧ b=v^4 := by
  have h8b : Nat.Coprime 8 b := (Nat.prime_two.coprime_iff_not_dvd.mpr hb).pow_left 3
  have ha : 8 ∣ a := h8b.dvd_of_dvd_mul_right (by rw [h]; exact dvd_mul_right _ _)
  obtain ⟨d,rfl⟩ := ha
  have hd : Nat.Coprime d b := Nat.Coprime.of_dvd_left (dvd_mul_left _ _) hc
  have he : d*b = t^4 := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 8) (by rwa [← mul_assoc])
  obtain ⟨u,v,hu,hv⟩ := exists_pow_of_coprime_mul_eq_pow hd he
  exact ⟨u,v,by rw [hu],hv⟩

/-- A fourth power cannot be one above eight times a nonzero fourth
power. The two consecutive factors after halving are coprime. -/
lemma fourth_eight {v u : ℕ} (hv : v^4=8*u^4+1) : u=0 := by
  have h4 : v^2%4 = 1 := by
    have h := congrArg (fun i : ℕ => i%4) hv
    change v^4%4 = (8*u^4+1)%4 at h
    rw [Nat.pow_mod] at h
    rw [Nat.pow_mod]
    have tab : ∀ r : Fin 4, r.val^4%4 = 1 → r.val^2%4 = 1 := by decide
    exact tab ⟨v%4,by omega⟩ (by dsimp only; omega)
  obtain ⟨d,hd⟩ : ∃ d : ℕ, v^2=4*d+1 := ⟨v^2/4,by omega⟩
  have hc : Nat.Coprime d (2*d+1) :=
    Nat.Coprime.of_dvd_left (dvd_mul_left _ _ : d ∣ 2*d)
      (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _))
  have hp : d*(2*d+1)=u^4 := by
    have he := congrArg (fun i : ℕ => i^2) hd
    nlinarith only [he,hv]
  obtain ⟨b,_,hd',_⟩ := exists_pow_of_coprime_mul_eq_pow hc hp
  have hlt : 2*b^2 < v := by
    by_contra! hh
    nlinarith only [hd,hd',Nat.pow_le_pow_left hh 2]
  have hb : b=0 := by
    have hq := Nat.pow_le_pow_left (show 2*b^2+1 ≤ v by omega) 2
    nlinarith only [hq,hd,hd',Nat.zero_le b]
  rw [hb] at hd'
  rw [hd'] at hp
  simpa using hp.symm

/-- Exclude the full diagonal, with no bound on the coordinates. -/
lemma no_diagonal {x z : ℕ} (hx : 0 < x) (h : x^4+x^4+1=z^2) : False := by
  have hx2 : 2 ∣ x := dvd_trans (by decide : 2 ∣ 10) (base_ten h).1
  obtain ⟨t,rfl⟩ := hx2
  have hz : z%2 = 1 := by
    have he : z^2=32*t^4+1 := by rw [← h]; ring
    have he2 : z^2%2=1 := by omega
    rw [Nat.pow_mod] at he2
    rcases Nat.mod_two_eq_zero_or_one z with h0 | h1
    · rw [h0] at he2
      contradiction
    exact h1
  obtain ⟨a,rfl⟩ : ∃ a : ℕ, z=2*a+1 := ⟨z/2,by omega⟩
  have hc : Nat.Coprime a (a+1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have hp : a*(a+1)=8*t^4 := by nlinarith only [h]
  by_cases ha : 2 ∣ a
  · obtain ⟨u,v,hu,hv⟩ := split_eight_fourth hc (by omega) hp
    have hz0 := fourth_eight (show v^4 = 8*u^4+1 by omega)
    rw [hz0] at hu
    norm_num at hu
    rw [hu] at hp
    simp at hp
    omega
  · obtain ⟨u,v,hu,hv⟩ := split_eight_fourth hc.symm ha (by rwa [mul_comm])
    have bad : (v^4+1)%8=0 := by omega
    rw [Nat.add_mod,Nat.pow_mod] at bad
    have tab : ∀ r : Fin 8, (r.val^4%8+1%8)%8≠0 := by decide
    exact tab ⟨v%8,by omega⟩ bad

/- The next certificate works with two lists of individual residues.
Only surviving pairs need an exact square test. Every computation in
this lemma is checked by the kernel. -/
set_option maxRecDepth 8000 in
set_option maxHeartbeats 6400000 in
lemma lower_block {x y z : ℕ} (hy : 0 < y) (hxy : y ≤ x) (h : x^4+y^4+1=z^2) :
    40960 ≤ x := by
  by_contra! hx
  have hlt : y < x := lt_of_le_of_ne hxy (by
    intro h0
    subst y
    exact no_diagonal hy h)
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := forty hxy h
  have hu0 : 0 < u := by omega
  have hv0 : 0 < v := by omega
  have huv : v < u := by omega
  have hs : u+v < 2048 := by omega
  have hm := both_projections hxy h
  have hh := projection_admissible hm.1
  have hk := projection_admissible hm.2
  rw [hu] at hh
  rw [hv] at hk
  let ps : List ℕ := [11,13,19,29,37,43,53,59,61,67,83,101,107,109,131,139,149,157,163,173,179,181,197,211,227,229,251]
  let ok := fun i : ℕ =>
    decide (0 < i ∧ (3 ∣ 40*i ∨ ((40*i)^4%9=1 ∧ (40*i)^4%27≠1)) ∧
      ∀ p ∈ ps, (40*i)^4 ≡ 1 [MOD p] → (40*i)^4 ≡ 1 [MOD p^2] ∧ p%3 ≠ 2)
  let us := (List.range 2048).filter ok
  let vs := (List.range 1024).filter ok
  let tests : List ℕ := [7,13,23,31,47,71,61,67]
  let pass := fun s : ℕ => ∀ p ∈ tests, (s%p)^((p-1)/2)%p ≤ 1
  have square_pass : ∀ n : ℕ, pass (n^2) := by
    have tab : ∀ p ∈ tests, 0 < p ∧ ∀ t ∈ List.range p, (t^2%p)^((p-1)/2)%p ≤ 1 := by
      unfold tests
      decide +kernel
    intro n p hp
    have ht := (tab p hp).2 (n%p) (List.mem_range.mpr (Nat.mod_lt _ (tab p hp).1))
    rw [← Nat.pow_mod n 2 p] at ht
    exact ht
  have cert : ∀ i ∈ us, ∀ l ∈ vs, l < i → i+l < 2048 →
      let s := 320000*(i^4+6*i^2*l^2+l^4)+1
      pass s → Nat.sqrt s ^ 2 ≠ s := by
    unfold us vs ok ps pass tests
    decide +kernel
  have prime : ∀ p ∈ ps, p.Prime ∧ (p%8=3 ∨ p%8=5) := by unfold ps; decide +kernel
  have hi : u ∈ us := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (by omega),decide_eq_true ⟨hu0,hh.1,?_⟩⟩
    exact fun p hp => hh.2 p (prime p hp).1 (prime p hp).2
  have hj : v ∈ vs := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (by omega),decide_eq_true ⟨hv0,hk.1,?_⟩⟩
    exact fun p hp => hk.2 p (prime p hp).1 (prime p hp).2
  have he : 320000*(u^4+6*u^2*v^2+v^4)+1 = z^2 := by
    rw [← projected_formula huv.le, show 20*(u+v)=x by omega,show 20*(u-v)=y by omega]
    exact h
  exact cert u hi v hj huv hs (by rw [he]; exact square_pass z) (by rw [he,Nat.sqrt_eq'])

open Finset

/- A square congruent to 1 modulo 320000 has only four possible residues
modulo 160000. Check the two prime powers separately, then combine by CRT. -/
set_option maxHeartbeats 1000000 in
lemma roots_320 {z : ℕ} (hz : z^2 ≡ 1 [MOD 320000]) :
    z%160000 ∈ ({1,21249,138751,159999} : Finset ℕ) := by
  have h2 : z%256 = 1 ∨ z%256 = 255 := by
    have tab : ∀ r : Fin 512, r.val^2%512 = 1 → r.val%256 = 1 ∨ r.val%256 = 255 :=
      by decide +kernel
    have h0 := (((Nat.mod_modEq z 512).pow 2).trans (hz.of_dvd (by decide : 512 ∣ 320000)))
    have t := tab ⟨z%512,by omega⟩ h0
    dsimp only at t
    omega
  have h5 : z%625 = 1 ∨ z%625 = 624 := by
    have tab : ∀ r : Fin 625, r.val^2%625 = 1 → r.val = 1 ∨ r.val = 624 :=
      by decide +kernel
    have h0 := (((Nat.mod_modEq z 625).pow 2).trans (hz.of_dvd (by decide : 625 ∣ 320000)))
    exact tab ⟨z%625,by omega⟩ h0
  simp only [mem_insert,mem_singleton]
  rcases h2 with h2|h2 <;> rcases h5 with h5|h5
  · exact Or.inl ((Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 256 625)).mp
      (show z ≡ 1 [MOD 256] ∧ z ≡ 1 [MOD 625] from ⟨h2,h5⟩))
  · exact Or.inr (Or.inl ((Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 256 625)).mp
      (show z ≡ 21249 [MOD 256] ∧ z ≡ 21249 [MOD 625] from ⟨h2,h5⟩)))
  · exact Or.inr (Or.inr (Or.inl ((Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 256 625)).mp
      (show z ≡ 138751 [MOD 256] ∧ z ≡ 138751 [MOD 625] from ⟨h2,h5⟩))))
  · exact Or.inr (Or.inr (Or.inr ((Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 256 625)).mp
      (show z ≡ 159999 [MOD 256] ∧ z ≡ 159999 [MOD 625] from ⟨h2,h5⟩))))

lemma root_data {r : ℕ} (hr : r ∈ ({1,21249,138751,159999} : Finset ℕ)) :
    160000*((r^2-1)/160000)+1 = r^2 ∧ r < 160000 ∧ (r^2-1)/160000 < 160000 := by
  simp only [mem_insert,mem_singleton] at hr
  rcases hr with rfl|rfl|rfl|rfl <;> decide

lemma root_equation {r : ℕ} (hr : r ∈ ({1,21249,138751,159999} : Finset ℕ))
    (a b k : ℕ) :
    a^4+b^4 = 160000*k^2+2*r*k+(r^2-1)/160000 ↔
    (20*a)^4+(20*b)^4+1 = (160000*k+r)^2 := by
  have h := (root_data hr).1
  constructor
  · intro he
    linear_combination 160000*he+h
  · intro he
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 160000)
    linear_combination he-h

lemma left_width {D a b : ℕ} (hD : 0 < D) (ha : a < 2*(8*D)) (hb : b ≤ 2*(8*D)) :
    a^4+b^4 < 160000*(D^2)^2 := by
  have hl := Nat.pow_le_pow_left ha.le 4
  have hr := Nat.pow_le_pow_left hb 4
  have hp := pow_pos hD 4
  nlinarith only [hl,hr,hp]

lemma right_width {L r k : ℕ} (hr : r ∈ ({1,21249,138751,159999} : Finset ℕ)) (hk : k < L) :
    160000*k^2+2*r*k+(r^2-1)/160000 < 160000*L^2 := by
  obtain ⟨_,hu,hv⟩ := root_data hr
  have hp := Nat.mul_le_mul_right k hu.le
  have hl := Nat.pow_le_pow_left (show k+1 ≤ L by omega) 2
  nlinarith only [hp,hl,hv]

lemma shell_cover {x y z : ℕ} (hy : 0 < y) (hxy : y ≤ x) (he : x^4+y^4+1=z^2) :
    ∃ j a b r k : ℕ, x = 20*a ∧ y = 20*b ∧ z = 160000*k+r ∧
      a ∈ Ico (8*(256*2^j)) (2*(8*(256*2^j))) ∧ b ∈ Icc 1 (2*(8*(256*2^j))) ∧
      r ∈ ({1,21249,138751,159999} : Finset ℕ) ∧ k < (256*2^j)^2 ∧
      a^4+b^4 = 160000*k^2+2*r*k+(r^2-1)/160000 := by
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := forty hxy he
  let a := u+v
  let b := u-v
  have ex : x = 20*a := by dsimp [a]; omega
  have ey : y = 20*b := by dsimp [b]; omega
  have first := lower_block hy hxy he
  have ha : 2048 ≤ a := by omega
  rw [ex,ey] at he
  have hz : z^2 ≡ 1 [MOD 320000] := by
    rw [← he]
    dsimp [a,b]
    rw [projected_formula (show v ≤ u by omega)]
    exact Nat.ModEq.modulus_mul_add
  let r := z%160000
  let k := z/160000
  have hr : r ∈ ({1,21249,138751,159999} : Finset ℕ) := roots_320 hz
  have ez : z = 160000*k+r := (Nat.div_add_mod z 160000).symm
  have eq := (root_equation hr a b k).mpr (by rwa [← ez])
  let j := Nat.log 2 (a/2048)
  have lo : 2^j ≤ a/2048 := Nat.pow_log_le_self _ (by omega)
  have hi : a/2048 < 2^j*2 := by
    rw [← pow_succ]
    exact Nat.lt_pow_succ_log_self (by decide) _
  refine ⟨j,a,b,r,k,ex,ey,ez,mem_Ico.mpr ⟨by omega,by omega⟩,mem_Icc.mpr ⟨by omega,by omega⟩,hr,?_,eq⟩
  have w := left_width (show 0 < 256*2^j by positivity) (show a < 2*(8*(256*2^j)) by omega)
    (show b ≤ 2*(8*(256*2^j)) by omega)
  by_contra! h
  have hw := Nat.pow_le_pow_left h 2
  omega

/-- A finite character sum with two exponents strictly inside one period.
No primality or coprimality condition on M is required. -/
lemma character_integral {M u v : ℕ} (hm : 0 < M) {w : ℂ} (hw : IsPrimitiveRoot w M)
    (hu : u < M) (hv : v < M) :
    (∑ h ∈ range M, (w^u/w^v)^h) = if u = v then (M : ℂ) else 0 := by
  have hn := pow_ne_zero v (hw.ne_zero hm.ne')
  by_cases h : u = v
  · rw [if_pos h,h,div_self hn]
    simp
  · have hne : w^u / w^v ≠ 1 := fun e => h (hw.pow_inj hu hv ((div_eq_one_iff_eq hn).mp e))
    rw [if_neg h,geom_sum_eq hne,div_pow,pow_right_comm w u M,pow_right_comm w v M,hw.pow_eq_one]
    simp


lemma expand_three (A B R K : Finset ℕ) (u v : ℕ → ℂ) (g : ℕ → ℕ → ℂ) :
    (∑ a ∈ A, u a) * (∑ b ∈ B, v b) * (∑ r ∈ R, ∑ k ∈ K, g r k) =
    ∑ a ∈ A, ∑ b ∈ B, ∑ r ∈ R, ∑ k ∈ K, u a * v b * g r k := by
  rw [sum_mul,sum_mul]
  refine sum_congr rfl (fun a _ => ?_)
  rw [Finset.mul_sum B v (u a),sum_mul]
  refine sum_congr rfl (fun b _ => ?_)
  rw [mul_sum]
  refine sum_congr rfl (fun r _ => ?_)
  rw [mul_sum]

/-- The real normalized sum of three separated trigonometric polynomials
counts equalities of the exponents when both sides lie inside the period. -/
lemma fourier_count (M : ℕ) (hm : 0 < M) (w : ℂ) (hw : IsPrimitiveRoot w M)
    (A B R K : Finset ℕ) (f : ℕ → ℕ → ℕ)
    (hl : ∀ a ∈ A, ∀ b ∈ B, a^4+b^4 < M)
    (hr : ∀ r ∈ R, ∀ k ∈ K, f r k < M) :
    (∑ h ∈ range M, ((∑ a ∈ A, (w^(a^4))^h) *
      (∑ b ∈ B, (w^(b^4))^h) * (∑ r ∈ R, ∑ k ∈ K, ((w^(f r k))⁻¹)^h)).re / M) =
    ∑ a ∈ A, ∑ b ∈ B, ∑ r ∈ R, ∑ k ∈ K, if a^4+b^4 = f r k then (1:ℝ) else 0 := by
  rw [← Finset.sum_div,← Complex.re_sum]
  simp only [expand_three]
  rw [Finset.sum_comm,Complex.re_sum,Finset.sum_div]
  apply sum_congr rfl
  intro a ha
  rw [Finset.sum_comm,Complex.re_sum,Finset.sum_div]
  apply sum_congr rfl
  intro b hb
  rw [Finset.sum_comm,Complex.re_sum,Finset.sum_div]
  apply sum_congr rfl
  intro r hrr
  rw [Finset.sum_comm,Complex.re_sum,Finset.sum_div]
  apply sum_congr rfl
  intro k hk
  simp only [← mul_pow,← pow_add,← div_eq_mul_inv]
  rw [character_integral hm hw (hl a ha b hb) (hr r hrr k hk)]
  split_ifs
  · rw [Complex.natCast_re,div_self (by positivity)]
  · simp

lemma center_weight (D : ℕ) (hD : 0 < D) (w : ℂ) (f : ℕ → ℕ → ℕ) :
    ((∑ a ∈ Ico (8*D) (2*(8*D)), (w^(a^4))^(0:ℕ)) *
      (∑ b ∈ Icc 1 (2*(8*D)), (w^(b^4))^(0:ℕ)) *
      (∑ r ∈ ({1,21249,138751,159999} : Finset ℕ),
       ∑ k ∈ range (D^2), ((w^(f r k))⁻¹)^(0:ℕ))).re / (↑(160000*(D^2)^2 : ℕ) : ℝ) =
      2/625 := by
  have card : ({1,21249,138751,159999} : Finset ℕ).card = 4 := by decide
  simp only [pow_zero, sum_const, nsmul_eq_mul, mul_one, card_range, card,
    Nat.card_Ico,Nat.card_Icc,show 2*(8*D)-8*D=8*D by omega, Nat.add_sub_cancel]
  simp only [Complex.mul_re, Complex.mul_im, Complex.natCast_re, Complex.natCast_im]
  push_cast
  field_simp
  ring

/-- An eventual lower bound for the first sequence and arbitrarily good
one-sided bounds for the second force positive combined terms arbitrarily
far out. The second estimate does not need to hold at every cutoff. -/
lemma positive_blocks (A B : ℕ → ℝ)
    (hA : ∃ c : ℝ, 0 < c ∧ ∃ J : ℕ, ∀ n : ℕ, J < n → c*n ≤ ∑ j ∈ range n, A j)
    (hB : ∀ ε : ℝ, 0 < ε → ∀ J : ℕ, ∃ n : ℕ, J < n ∧ -(ε*n) ≤ ∑ j ∈ range n, B j)
    (t : ℕ) : ∃ j : ℕ, t < j ∧ 0 < A j + B j := by
  obtain ⟨c,hc,J,hA⟩ := hA
  let S := ∑ j ∈ range (t+1), (A j + B j)
  obtain ⟨K,hK⟩ := exists_nat_gt (S/(c/2))
  obtain ⟨n,hn,hb⟩ := hB (c/2) (by positivity) (J+K+t)
  have ha := hA n (by omega)
  have hlt : S < (n:ℝ)*(c/2) := by
    apply (div_lt_iff₀ (by positivity : 0 < c/2)).mp
    exact lt_trans hK (by exact_mod_cast (show K < n by omega))
  by_contra! h
  have htail : (∑ j ∈ Ico (t+1) n, (A j+B j)) ≤ 0 :=
    sum_nonpos (fun j hj => h j (mem_Ico.mp hj).1)
  have htot : S + (∑ j ∈ Ico (t+1) n, (A j+B j)) =
      (∑ j ∈ range n, A j) + ∑ j ∈ range n, B j := by
    rw [← sum_add_distrib]
    exact sum_range_add_sum_Ico _ (by omega)
  linarith only [hlt,ha,hb,htot,htail]

lemma count_pos (A B R K : Finset ℕ) (f : ℕ → ℕ → ℕ) :
    (0 < ∑ a ∈ A, ∑ b ∈ B, ∑ r ∈ R, ∑ k ∈ K, if a^4+b^4 = f r k then (1:ℝ) else 0) ↔
      ∃ a ∈ A, ∃ b ∈ B, ∃ r ∈ R, ∃ k ∈ K, a^4+b^4 = f r k := by
  have he : ∀ a b r k : ℕ, 0 ≤ (if a^4+b^4 = f r k then (1:ℝ) else 0) := by
    intro a b r k
    split <;> norm_num
  rw [sum_pos_iff_of_nonneg (fun a _ => sum_nonneg (fun b _ =>
    sum_nonneg (fun r _ => sum_nonneg (fun k _ => he a b r k))))]
  refine exists_congr (fun a => and_congr_right (fun _ => ?_))
  rw [sum_pos_iff_of_nonneg (fun b _ => sum_nonneg (fun r _ => sum_nonneg (fun k _ => he a b r k)))]
  refine exists_congr (fun b => and_congr_right (fun _ => ?_))
  rw [sum_pos_iff_of_nonneg (fun r _ => sum_nonneg (fun k _ => he a b r k))]
  refine exists_congr (fun r => and_congr_right (fun _ => ?_))
  rw [sum_pos_iff_of_nonneg (fun k _ => he a b r k)]
  refine exists_congr (fun k => and_congr_right (fun _ => ?_))
  by_cases h : a^4+b^4=f r k <;> simp [h]

/-- Positive Fourier mass on one block is equivalent to an actual solution
in that block. The partition can be any decidable predicate on frequencies. -/
lemma block_iff (D : ℕ) (hD : 0 < D) (w : ℂ) (hw : IsPrimitiveRoot w (160000*(D^2)^2))
    (p : ℕ → Prop) [DecidablePred p] :
    let M : ℕ := 160000*(D^2)^2
    let R : Finset ℕ := {1,21249,138751,159999}
    let f := fun r k : ℕ => 160000*k^2+2*r*k+(r^2-1)/160000
    let T := fun h : ℕ => ((∑ a ∈ Ico (8*D) (2*(8*D)), (w^(a^4))^h) *
      (∑ b ∈ Icc 1 (2*(8*D)), (w^(b^4))^h) *
      (∑ r ∈ R, ∑ k ∈ range (D^2), ((w^(f r k))⁻¹)^h)).re / M
    0 < (2/625 + ∑ h ∈ ((range M).erase 0).filter p, T h) +
        ∑ h ∈ ((range M).erase 0).filter (fun h => ¬p h), T h ↔
    ∃ a ∈ Ico (8*D) (2*(8*D)), ∃ b ∈ Icc 1 (2*(8*D)), ∃ r ∈ R, ∃ k ∈ range (D^2),
        a^4 + b^4 = f r k := by
  intro M R f T
  have hm : 0 < M := by dsimp [M]; positivity
  have e0 : T 0 = 2/625 := center_weight D hD w f
  rw [add_assoc,sum_filter_add_sum_filter_not,← e0,add_comm, sum_erase_add _ _ (mem_range.mpr hm)]
  have eq := fourier_count M hm w hw (Ico (8*D) (2*(8*D))) (Icc 1 (2*(8*D))) R (range (D^2)) f
    (fun _ ha _ hb => left_width hD (mem_Ico.mp ha).2 (mem_Icc.mp hb).2)
    (fun _ hr _ hk => right_width hr (mem_range.mp hk))
  exact (congrArg (fun v : ℝ => 0 < v) eq).to_iff.trans (count_pos _ _ _ _ _)

/-- A positive lower mean for the major arcs. The zero frequency has
already been evaluated. The remaining short arcs are centered at a/q
with q at most j+1, of width (j+1)/(q M) on either side. -/
def H1 : Prop :=
  let D := fun j : ℕ => 256*(2:ℕ)^j
  let M : ℕ → ℕ := fun j : ℕ => 160000*((D j)^2)^2
  let w := fun j : ℕ => Complex.exp (2 * Real.pi * Complex.I / (M j : ℂ))
  let R : Finset ℕ := {1,21249,138751,159999}
  let f := fun r k : ℕ => 160000*k^2+2*r*k+(r^2-1)/160000
  let T := fun j h : ℕ =>
    ((∑ a ∈ Ico (8*D j) (2*(8*D j)), ((w j)^(a^4))^h) *
     (∑ b ∈ Icc 1 (2*(8*D j)), ((w j)^(b^4))^h) *
     (∑ r ∈ R, ∑ k ∈ range ((D j)^2), (((w j)^(f r k))⁻¹)^h)).re / M j
  let major : ℕ → ℕ → Bool := fun j h : ℕ =>
    (List.range (j+1)).any (fun b => (List.range (b+2)).any (fun a =>
      decide (((b+1)*h-a*M j) + (a*M j-(b+1)*h) ≤ j+1)))
  let A : ℕ → ℝ := fun j : ℕ => 2/625 + ∑ h ∈ ((range (M j)).erase 0).filter (fun h => major j h), T j h
  ∃ c : ℝ, 0 < c ∧ ∃ J : ℕ, ∀ n : ℕ, J < n → c*n ≤ ∑ j ∈ range n, A j

/-- A one-sided estimate on the complementary frequencies along a
subsequence. It allows positive bias and cancellation between scales. -/
def H2 : Prop :=
  let D := fun j : ℕ => 256*(2:ℕ)^j
  let M : ℕ → ℕ := fun j : ℕ => 160000*((D j)^2)^2
  let w := fun j : ℕ => Complex.exp (2 * Real.pi * Complex.I / (M j : ℂ))
  let R : Finset ℕ := {1,21249,138751,159999}
  let f := fun r k : ℕ => 160000*k^2+2*r*k+(r^2-1)/160000
  let T := fun j h : ℕ =>
    ((∑ a ∈ Ico (8*D j) (2*(8*D j)), ((w j)^(a^4))^h) *
     (∑ b ∈ Icc 1 (2*(8*D j)), ((w j)^(b^4))^h) *
     (∑ r ∈ R, ∑ k ∈ range ((D j)^2), (((w j)^(f r k))⁻¹)^h)).re / M j
  let major : ℕ → ℕ → Bool := fun j h : ℕ =>
    (List.range (j+1)).any (fun b => (List.range (b+2)).any (fun a =>
      decide (((b+1)*h-a*M j) + (a*M j-(b+1)*h) ≤ j+1)))
  let B : ℕ → ℝ := fun j : ℕ => ∑ h ∈ ((range (M j)).erase 0).filter (fun h => ¬major j h), T j h
  ∀ ε : ℝ, 0 < ε → ∀ J : ℕ, ∃ n : ℕ, J < n ∧ -(ε*n) ≤ ∑ j ∈ range n, B j

/-- No positive solution is lost by the arithmetic normalization. After
ordering the variables its larger coordinate selects a unique dyadic
shell. Conversely a positive block supplies a solution in that shell. -/
lemma mass_equivalence :
  let D := fun j : ℕ => 256*(2:ℕ)^j
  let M : ℕ → ℕ := fun j : ℕ => 160000*((D j)^2)^2
  let w := fun j : ℕ => Complex.exp (2 * Real.pi * Complex.I / (M j : ℂ))
  let R : Finset ℕ := {1,21249,138751,159999}
  let f := fun r k : ℕ => 160000*k^2+2*r*k+(r^2-1)/160000
  let T := fun j h : ℕ =>
    ((∑ a ∈ Ico (8*D j) (2*(8*D j)), ((w j)^(a^4))^h) *
     (∑ b ∈ Icc 1 (2*(8*D j)), ((w j)^(b^4))^h) *
     (∑ r ∈ R, ∑ k ∈ range ((D j)^2), (((w j)^(f r k))⁻¹)^h)).re / M j
  let major : ℕ → ℕ → Bool := fun j h : ℕ =>
    (List.range (j+1)).any (fun b => (List.range (b+2)).any (fun a =>
      decide (((b+1)*h-a*M j) + (a*M j-(b+1)*h) ≤ j+1)))
  let A : ℕ → ℝ := fun j : ℕ => 2/625 + ∑ h ∈ ((range (M j)).erase 0).filter (fun h => major j h), T j h
  let B : ℕ → ℝ := fun j : ℕ => ∑ h ∈ ((range (M j)).erase 0).filter (fun h => ¬major j h), T j h
  (∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ x^4+y^4+1=z^2) ↔
    ∃ j : ℕ, 0 < A j+B j := by
  intro D M w R f T major A B
  constructor
  · rintro ⟨x,y,z,hx,hy,h⟩
    have hs : ∃ a b : ℕ, 0 < b ∧ b ≤ a ∧ a^4+b^4+1=z^2 := by
      rcases le_total y x with he | he
      · exact ⟨x,y,hy,he,h⟩
      · exact ⟨y,x,hx,he,by rwa [add_comm (y^4) (x^4)]⟩
    obtain ⟨a,b,hb,he,hq⟩ := hs
    obtain ⟨j,i,l,r,k,_,_,_,hi,hl,hr,hk,hf⟩ := shell_cover hb he hq
    have hd : 0 < D j := by dsimp [D]; positivity
    have hm : M j ≠ 0 := by dsimp [M]; positivity
    exact ⟨j,(block_iff (D j) hd (w j) (Complex.isPrimitiveRoot_exp (M j) hm)
      (fun h => major j h)).mpr ⟨i,hi,l,hl,r,hr,k,mem_range.mpr hk,hf⟩⟩
  · rintro ⟨j,hj⟩
    have hd : 0 < D j := by dsimp [D]; positivity
    have hm : M j ≠ 0 := by dsimp [M]; positivity
    obtain ⟨a,ha,b,hb,r,hr,k,_,he⟩ :=
      (block_iff (D j) hd (w j) (Complex.isPrimitiveRoot_exp (M j) hm) (fun h => major j h)).mp hj
    have ha' := (mem_Ico.mp ha).1
    have hb' := (mem_Icc.mp hb).1
    exact ⟨20*a,20*b,160000*k+r,by omega,by omega,(root_equation hr a b k).mp he⟩

/-- These estimates would in fact give positive blocks at unbounded
scales, stronger than what is needed to answer the question. -/
lemma positive_at_large_scales (h₁ : H1) (h₂ : H2) (t : ℕ) :
  let D := fun j : ℕ => 256*(2:ℕ)^j
  let M : ℕ → ℕ := fun j : ℕ => 160000*((D j)^2)^2
  let w := fun j : ℕ => Complex.exp (2 * Real.pi * Complex.I / (M j : ℂ))
  let R : Finset ℕ := {1,21249,138751,159999}
  let f := fun r k : ℕ => 160000*k^2+2*r*k+(r^2-1)/160000
  let T := fun j h : ℕ =>
    ((∑ a ∈ Ico (8*D j) (2*(8*D j)), ((w j)^(a^4))^h) *
     (∑ b ∈ Icc 1 (2*(8*D j)), ((w j)^(b^4))^h) *
     (∑ r ∈ R, ∑ k ∈ range ((D j)^2), (((w j)^(f r k))⁻¹)^h)).re / M j
  let major : ℕ → ℕ → Bool := fun j h : ℕ =>
    (List.range (j+1)).any (fun b => (List.range (b+2)).any (fun a =>
      decide (((b+1)*h-a*M j) + (a*M j-(b+1)*h) ≤ j+1)))
  let A : ℕ → ℝ := fun j : ℕ => 2/625 + ∑ h ∈ ((range (M j)).erase 0).filter (fun h => major j h), T j h
  let B : ℕ → ℝ := fun j : ℕ => ∑ h ∈ ((range (M j)).erase 0).filter (fun h => ¬major j h), T j h
  ∃ j : ℕ, t < j ∧ 0 < A j+B j := by
  intro D M w R f T major A B
  exact positive_blocks A B h₁ h₂ t

theorem main : H1 → H2 → type_of% @OMA.S_mse_16887.main := by
  intro h₁ h₂
  obtain ⟨j,_,hj⟩ := positive_at_large_scales h₁ h₂ 0
  exact mass_equivalence.mpr ⟨j,hj⟩

end OMA.R_mse_16887_R1
