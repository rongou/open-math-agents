import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H2_R1_H2_R2

/-! The balance characterizes the primes reachable from the prime divisors of F. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H2_R1_H2_R2.H1 := by
  classical
  intro F u v hF P hp bal
  let good := fun q : ℕ => q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 139
  let edge := fun p q : ℕ => good q ∧ q ∣ p+1
  let reach := fun q : ℕ => ∃ r, good r ∧ r ∣ F ∧ Relation.ReflTransGen edge r q
  have noTwo {q : ℕ} (hq : good q) (n : ℕ) : ¬ q ∣ 2^n := by
    intro h
    exact hq.2.1 ((Nat.dvd_prime Nat.prime_two).mp (hq.1.dvd_of_dvd_pow h) |>.resolve_left hq.1.ne_one)
  have noConst {q : ℕ} (hq : good q) : ¬ q ∣ 1565001 := by
    rw [show (1565001:ℕ) = 3^4*139^2 by decide]
    intro h
    rcases hq.1.dvd_mul.mp h with h | h
    · exact hq.2.2.1 (((Nat.dvd_prime (by decide : Nat.Prime 3)).mp
        (hq.1.dvd_of_dvd_pow h)).resolve_left hq.1.ne_one)
    · exact hq.2.2.2 (((Nat.dvd_prime (by decide : Nat.Prime 139)).mp
        (hq.1.dvd_of_dvd_pow h)).resolve_left hq.1.ne_one)
  have member {q : ℕ} (hq : good q)
      (hd : q ∣ F*2^u*(∏ p ∈ P, (p+1))) : q ∈ P := by
    rw [bal] at hd
    have hprod := (hq.1.dvd_mul.mp hd).resolve_left
      (fun h => (hq.1.dvd_mul.mp h).elim (noTwo hq v) (noConst hq))
    obtain ⟨p, hm, hdvd⟩ := (hq.1.prime.dvd_finsetProd_iff _).mp hprod
    have he := ((Nat.dvd_prime (hp p hm).1).mp hdvd).resolve_left hq.1.ne_one
    exact he ▸ hm
  have smaller {p q : ℕ} (hg : good p) (e : edge p q) : q < p := by
    have hl := Nat.le_of_dvd (Nat.succ_pos p) e.2
    have ho := hg.1.odd_of_ne_two hg.2.1
    have hq := e.1.1.odd_of_ne_two e.1.2.1
    obtain ⟨a, ha⟩ := ho
    obtain ⟨b, hb⟩ := hq
    by_contra! h
    have he : q = p := by omega
    have hd := e.2
    rw [he, Nat.dvd_add_self_left] at hd
    exact hg.1.not_dvd_one hd
  have visit (q : ℕ) (hm : q ∈ P) : reach q := by
    let n := P.max' ⟨q, hm⟩ - q
    generalize hn : n = k
    change P.max' _ - q = k at hn
    induction k using Nat.strong_induction_on generalizing q with
    | h k ih =>
      have hq := hp q hm
      by_cases hd : q ∣ F
      · exact ⟨q, hq, hd, .refl⟩
      have hprod : q ∣ ∏ p ∈ P, p := Finset.dvd_prod_of_mem _ hm
      have hb := dvd_mul_of_dvd_right hprod (2^v*1565001)
      rw [← bal] at hb
      have hs := (hq.1.dvd_mul.mp hb).resolve_left
        (fun h => (hq.1.dvd_mul.mp h).elim hd (noTwo hq u))
      obtain ⟨p, hP, hdiv⟩ := (hq.1.prime.dvd_finsetProd_iff _).mp hs
      have he : edge p q := ⟨hq, hdiv⟩
      have hlt := smaller (hp p hP) he
      have hle := Finset.le_max' P p hP
      obtain ⟨r, hr, hf, path⟩ := ih (P.max' ⟨p,hP⟩ - p) (by omega) p hP rfl
      exact ⟨r, hr, hf, path.tail he⟩
  have follow {r q} (hr : good r) (hd : r ∣ F) (path : Relation.ReflTransGen edge r q) :
      q ∈ P ∧ q ≤ F := by
    induction path with
    | refl =>
      exact ⟨member hr (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _), Nat.le_of_dvd hF hd⟩
    | tail path e ih =>
      obtain ⟨hm, hl⟩ := ih
      exact ⟨member e.1 (dvd_mul_of_dvd_right (e.2.trans (Finset.dvd_prod_of_mem (fun i : ℕ => i+1) hm)) _),
        (smaller (hp _ hm) e).le.trans hl⟩
  ext q
  rw [Finset.mem_filter, Finset.mem_range]
  constructor
  · intro hm
    obtain ⟨r, hr, hd, path⟩ := visit q hm
    refine ⟨Nat.lt_succ_of_le (follow hr hd path).2, r, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2, hd, ?_⟩
    exact Relation.ReflTransGen.mono (fun _ _ h => ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2, h.2⟩) _ _ path
  · rintro ⟨_, r, hpr, h2, h3, h139, hd, path⟩
    apply (follow (q := q) (r := r) ⟨hpr, h2, h3, h139⟩ hd ?_).1
    exact Relation.ReflTransGen.mono (fun _ _ h => ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩, h.2.2.2.2⟩) _ _ path
