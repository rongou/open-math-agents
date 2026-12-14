import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2_H3_R1

/-! In the distinct-donor branch of PR 48701, the ten forced simple primes
and the two simple primes below 126943 consume almost the entire abundancy.
The endpoint sieve bounds the ordered witnesses by 63367 and 63391.
If 126943 itself is simple, all remaining extra simple primes exceed 1889198.
If 131071 is simple, the corresponding floor is 1286303. In particular the
two primes cannot both be simple. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2_H3_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

private theorem donor_ceiling {z : ℕ} (pz : z.Prime) (pq : (2*z-1).Prime)
    (upper : z ≤ 63472) (residue : z%3=1) : z ≤ 63367 ∨ z = 63391 := by
  by_cases low : z ≤ 63367
  · exact Or.inl low
  right
  let trial : List ℕ := [2, 5, 7, 11, 19, 23, 29, 61, 71, 103]
  have cert : (List.range 105).all (fun i =>
      let u := 63368+i
      decide (u=63391 ∨ u%3≠1) ||
        trial.any (fun d => decide (u%d=0 ∨ (2*u-1)%d=0))) = true := by decide
  have hit := List.all_eq_true.mp cert (z-63368) (List.mem_range.mpr (by omega))
  dsimp only at hit
  rw [show 63368 + (z-63368) = z by omega] at hit
  rcases Bool.or_eq_true_iff.mp hit with eq | test
  · exact (of_decide_eq_true eq).resolve_right (by omega)
  obtain ⟨d, hd, bad⟩ := List.any_eq_true.mp test
  have bounds : trial.all (fun j => decide (2 ≤ j ∧ j ≤ 103)) = true := by decide
  have range := of_decide_eq_true (List.all_eq_true.mp bounds d hd)
  rcases of_decide_eq_true bad with hx | hy
  · have := (Nat.dvd_prime pz).mp (Nat.dvd_of_mod_eq_zero hx)
    omega
  · have := (Nat.dvd_prime pq).mp (Nat.dvd_of_mod_eq_zero hy)
    omega

private theorem rational_abundance {P A : Finset ℕ} (inP : A ⊆ P)
    (pos : ∀ p ∈ P, 0 < p)
    (bound : ∏ p ∈ A, (p + 1) < 2 * ∏ p ∈ A, p) :
    ∏ p ∈ A, (1 + 1 / (p : ℚ)) < 2 := by
  have h : ((∏ p ∈ A, (p + 1) : ℕ) : ℚ) < ((2 * ∏ p ∈ A, p : ℕ) : ℚ) := by exact_mod_cast bound
  simp only [Nat.cast_mul, Nat.cast_prod, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at h
  have hpos : 0 < ∏ p ∈ A, (p : ℚ) := Finset.prod_pos (fun p hp => by exact_mod_cast pos p (inP hp))
  calc
    _ = ∏ p ∈ A, (((p : ℚ) + 1) / (p : ℚ)) := by
      apply Finset.prod_congr rfl
      intro p hp
      have hp0 : (p : ℚ) ≠ 0 := ne_of_gt (by exact_mod_cast pos p (inP hp))
      rw [add_div, div_self hp0]
    _ = (∏ p ∈ A, ((p : ℚ) + 1)) / ∏ p ∈ A, (p : ℚ) := Finset.prod_div_distrib _ _
    _ < 2 := (div_lt_iff₀ hpos).mpr h

private theorem gap_of_mass {P : Finset ℕ} {a b c q M : ℕ}
    (forced : ({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ) ⊆ P)
    (pa : a ∈ P) (pb : b ∈ P) (pc : c ∈ P) (pq : q ∈ P)
    (lo : 19423 < a) (ab : a < b) (alo : a ≤ 126733) (bhi : b ≤ 126781) (cl : 126943 ≤ c)
    (ql : 19423 < q) (qa : q ≠ a) (qb : q ≠ b) (qc : q ≠ c)
    (mass : ∀ T ⊆ P, ∏ p ∈ T, (1 + 1 / (p : ℚ)) < 2)
    (cost : (2 : ℚ) ≤ (1 + 1 / (M : ℚ)) * ((1 + 1 / (c : ℚ)) *
      ((1 + 1 / 126781) * ((1 + 1 / 126733) * (281474976710656 / 140740892133313))))) :
    M < q := by
  let B : Finset ℕ := {3,5,7,19,31,223,607,3967,8191,19423}
  let w := fun p : ℕ => (1 : ℚ) + 1 / (p : ℚ)
  have out {p : ℕ} (hp : 19423 < p) : p ∉ B := by
    simp only [B, Finset.mem_insert, Finset.mem_singleton]
    omega
  have h := mass (insert q (insert c (insert b (insert a B))))
    (Finset.insert_subset pq (Finset.insert_subset pc (Finset.insert_subset pb (Finset.insert_subset pa forced))))
  change ∏ t ∈ insert q (insert c (insert b (insert a B))), w t < 2 at h
  rw [Finset.prod_insert (by simp [qa, qb, qc, out ql]),
      Finset.prod_insert (by simp [show c ≠ b by omega, show c ≠ a by omega, out (by omega : 19423 < c)]),
      Finset.prod_insert (by simp [show b ≠ a by omega, out (by omega : 19423 < b)]),
      Finset.prod_insert (out lo)] at h
  have base : ∏ p ∈ B, w p = 281474976710656 / 140740892133313 := by
    norm_num [B, w, Finset.prod_insert]
  rw [base] at h
  have mono {i j : ℕ} (hp : 0 < i) (hle : i ≤ j) : w j ≤ w i := by
    dsimp [w]
    gcongr
  by_contra! hq
  have ma := mono (by omega : 0 < a) alo
  have mb := mono (by omega : 0 < b) bhi
  have mq := mono (by omega : 0 < q) hq
  have val : (2 : ℚ) ≤ w q * (w c * (w b * (w a * (281474976710656 / 140740892133313)))) := by
    change 2 ≤ w M * (w c * (w 126781 * (w 126733 * (281474976710656 / 140740892133313)))) at cost
    apply cost.trans
    have nonneg (t : ℕ) : 0 ≤ w t := by dsimp [w]; positivity
    gcongr
  exact (not_le_of_gt h) val

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    let extra := fun q : ℕ => 19423 < q ∧ q.Prime ∧ q ∣ n ∧ ¬ q ^ 2 ∣ n
    let window := fun q : ℕ => extra q ∧ q < 126943
    ∀ x ∈ S, ∀ y ∈ S, 41249 ≤ x → x < y → y ≤ 63472 → x%3=1 → y%3=1 →
    25000*(x+y)+125000 ≤ x*y → window (2*x-1) → window (2*y-1) → 100000 ≤ 2*y-1 →
    (∀ q, window q → q=2*x-1 ∨ q=2*y-1) →
    extra 126943 →
    (∀ q, extra q → q ≠ 2*x-1 → q ≠ 2*y-1 → q ≠ 126943 → 1889198 < q) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    let extra := fun q : ℕ => 19423 < q ∧ q.Prime ∧ q ∣ n ∧ ¬ q ^ 2 ∣ n
    let window := fun q : ℕ => extra q ∧ q < 126943
    ∀ x ∈ S, ∀ y ∈ S, 41249 ≤ x → x < y → y ≤ 63472 → x%3=1 → y%3=1 →
    25000*(x+y)+125000 ≤ x*y → window (2*x-1) → window (2*y-1) → 100000 ≤ 2*y-1 →
    (∀ q, window q → q=2*x-1 ∨ q=2*y-1) →
    extra 131071 →
    (∀ q, extra q → q ≠ 2*x-1 → q ≠ 2*y-1 → q ≠ 131071 → 1286303 < q) →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    let extra := fun q : ℕ => 19423 < q ∧ q.Prime ∧ q ∣ n ∧ ¬ q ^ 2 ∣ n
    let window := fun q : ℕ => extra q ∧ q < 126943
    ∀ x ∈ S, ∀ y ∈ S, 41249 ≤ x → x < y → y ≤ 63472 → x%3=1 → y%3=1 →
    25000*(x+y)+125000 ≤ x*y → window (2*x-1) → window (2*y-1) → 100000 ≤ 2*y-1 →
    (∀ q, window q → q=2*x-1 ∨ q=2*y-1) →
    ¬ extra 126943 → ¬ extra 131071 →
    padicValNat 2 n ≤ A

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2_H3_R1.H2 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩ ⟨C,hC⟩
  refine ⟨max A (max B C), ?_⟩
  intro n hn ns S hS hadm hprod h4 h3 h5 h7 h19 hall h16 h64 h31 h223 h607 h3967
    h48 thin floorS h8191 h7933 h16381 h19423 hsmall extra window pair
  obtain ⟨x,hx,y,hy,xlo,xy,yhi,xmod,ymod,capacity,wa,wb,bylo,win⟩ := pair
  have aextra : extra (2*x-1) := wa.1
  have bextra : extra (2*y-1) := wb.1
  have ab : 2*x-1 < 2*y-1 := by clear * - xlo xy; omega
  have ux := donor_ceiling ((hS x).mp hx).1 aextra.2.1 (le_trans (le_of_lt xy) yhi) xmod
  have uy := donor_ceiling ((hS y).mp hy).1 bextra.2.1 yhi ymod
  have xa : 2*x-1 ≤ 126733 := by clear * - ux uy xy; omega
  have yb : 2*y-1 ≤ 126781 := by clear * - uy; omega
  have hm2 : 2 ∣ n := dvd_of_one_le_padicValNat (le_trans (by norm_num) h48)
  obtain ⟨K,K',P,hP,hK,hKK,_,E,mem⟩ := setup7 hn hS hm2
  have adm : ∀ z ∈ S, Nat.Prime z ∧ 128 ≤ z ∧ S.card+3 ≤ z :=
    fun z hz => ⟨((hS z).mp hz).1, hadm z hz⟩
  have mass (T : Finset ℕ) (incl : T ⊆ P) : ∏ p ∈ T, (1 + 1 / (p : ℚ)) < 2 :=
    rational_abundance incl (fun p hp => (hP p hp).1.pos) (S_abund hP (K_pos adm hK) hKK E incl)
  let core : Finset ℕ := {3,5,7,19,31,223,607,3967,8191,19423}
  have forced : core ⊆ P := by
    intro p hp
    have cert : ∀ j ∈ core, j.Prime ∧ j ≠ 2 ∧ j < 25000 := by
      intro j hj
      simp only [core, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
    obtain ⟨pr,h2,low⟩ := cert p hp
    refine (mem p).mpr ⟨pr,h2,?_,fun hh => (not_le.mpr low) (floorS p hh)⟩
    simp only [core, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  have member {p : ℕ} (hp : extra p) : p ∈ P := by
    obtain ⟨lo,pr,dv,simple⟩ := hp
    exact (mem p).mpr ⟨pr,by clear * - lo; omega,dv,fun hs => simple ((hS p).mp hs).2.2⟩
  have gap {c M : ℕ} (hc : extra c) (low : 126943 ≤ c)
      (cost : (2 : ℚ) ≤ (1 + 1 / (M : ℚ)) * ((1 + 1 / (c : ℚ)) *
        ((1 + 1 / 126781) * ((1 + 1 / 126733) * (281474976710656 / 140740892133313))))) :
      ∀ q, extra q → q ≠ 2*x-1 → q ≠ 2*y-1 → q ≠ c → M < q := by
    intro q hq qa qb qc
    exact gap_of_mass forced (member aextra) (member bextra) (member hc) (member hq)
      aextra.1 ab xa yb low hq.1 qa qb qc mass cost
  by_cases h126 : extra 126943
  · have bound := hA n hn ns S hS hadm hprod h4 h3 h5 h7 h19 hall h16 h64 h31 h223 h607
      h3967 h48 thin floorS h8191 h7933 h16381 h19423 hsmall x hx y hy xlo xy yhi xmod ymod
      capacity wa wb bylo win h126 (gap h126 (by decide) (by norm_num))
    exact bound.trans (le_max_left _ _)
  by_cases h131 : extra 131071
  · have bound := hB n hn ns S hS hadm hprod h4 h3 h5 h7 h19 hall h16 h64 h31 h223 h607
      h3967 h48 thin floorS h8191 h7933 h16381 h19423 hsmall x hx y hy xlo xy yhi xmod ymod
      capacity wa wb bylo win h131 (gap h131 (by decide) (by norm_num))
    exact bound.trans ((le_max_left _ _).trans (le_max_right _ _))
  have bound := hC n hn ns S hS hadm hprod h4 h3 h5 h7 h19 hall h16 h64 h31 h223 h607
    h3967 h48 thin floorS h8191 h7933 h16381 h19423 hsmall x hx y hy xlo xy yhi xmod ymod
    capacity wa wb bylo win h126 h131
  exact bound.trans ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2_H3_R1_H2_R1
