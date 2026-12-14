import OMAStatements.S_oeis_a379441

/-!
Permutation criterion for A379441. The proof uses the strategy of the A379440
proof at https://github.com/lefttosolve2/open-math-agents/pull/252135.
Here the exponents constrained by the greedy rule belong to the previous term,
so we require a new prime to occur only to the first power.
-/
-- Adapted from @ilpoli, desk notes #2390656, #2390658, #2390659,
-- #2390661, #2390662 and #2390663 on https://lefttosolve.com/p/oeis-a379441.
-- The last section proves the first-square and recurrent-move reduction.
namespace OMA.R_oeis_a379441_R2
open OMA.S_oeis_a379441 Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/155880 (@perturbedmuffin)
lemma a_one : a 1 = 1 := rfl

lemma a_two : a 2 = 2 := rfl

lemma a_add_three (k : ℕ) : a (k + 3) = next (terms k) := by
  show (if k + 3 ≤ 2 then k + 3 else (terms (k + 3 - 2)).headD 0) = next (terms k)
  rw [if_neg (by omega), show k + 3 - 2 = k + 1 by omega]
  rfl

lemma mem_terms : ∀ k i, 1 ≤ i → i ≤ k + 2 → a i ∈ terms k := by
  intro k
  induction k with
  | zero =>
    intro i hi hik
    interval_cases i
    · rw [a_one]
      exact List.mem_cons_of_mem _ (List.mem_singleton_self 1)
    · rw [a_two]
      exact List.mem_cons_self
  | succ k ih =>
    intro i hi hik
    show a i ∈ next (terms k) :: terms k
    rcases Nat.lt_or_ge i (k + 3) with h | h
    · exact List.mem_cons_of_mem _ (ih i hi (by omega))
    · obtain rfl : i = k + 3 := by omega
      rw [a_add_three]
      exact List.mem_cons_self

lemma ne_of_lt' (h1 : (∀ k : ℕ, 0 < next (terms k) ∧ next (terms k) ∉ terms k)) (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) : a i ≠ a j := by
  rcases Nat.lt_or_ge j 3 with h | h
  · obtain rfl : i = 1 := by omega
    obtain rfl : j = 2 := by omega
    rw [a_one, a_two]
    omega
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 3 := ⟨j - 3, by omega⟩
    rw [a_add_three]
    intro heq
    have hmem := mem_terms k i hi (by omega)
    rw [heq] at hmem
    exact (h1 k).2 hmem

-- The radical witness follows @perturbedmuffin and the earlier work by @ANaka.
private theorem exists_unused_admissible (L : List ℕ) {h : ℕ} (hh : 1 < h) :
    ∃ m : ℕ, m ∉ L ∧ Adm h m := by
  let rad := ∏ p ∈ h.primeFactors, p
  let q := h * (L.sum + 1) + 1
  have hhpos : 0 < h := by omega
  have hradpos : 0 < rad := by
    exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hqpos : 0 < q := by dsimp [q]; omega
  have hq_large : L.sum < q := by
    have h := Nat.le_mul_of_pos_left (L.sum + 1) hhpos
    dsimp [q]
    omega
  refine ⟨h * rad * q, ?_, by positivity, ?_, ?_⟩
  · intro hmem
    have hle := List.le_sum_of_mem hmem
    exact (hq_large.trans_le (Nat.le_mul_of_pos_left q (by positivity : 0 < h * rad))).not_ge hle
  · have hd : h ∣ h * rad * q := ⟨rad * q, by rw [mul_assoc]⟩
    rw [Nat.gcd_eq_right hd]
    omega
  · intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ h := Nat.dvd_of_mem_primeFactors hp
    have hrad : rad.factorization p = 1 := by
      dsimp [rad]
      rw [Nat.factorization_prod_apply (fun l hl => (Nat.prime_of_mem_primeFactors hl).ne_zero)]
      rw [Finset.sum_eq_single p]
      · exact hprime.factorization_self
      · intro l hl hne
        rw [(Nat.prime_of_mem_primeFactors hl).factorization]
        simp [hne.symm]
      · exact fun h => (h hp).elim
    have hq : q.factorization p = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      show ¬ p ∣ h * (L.sum + 1) + 1
      rw [Nat.dvd_add_right (dvd_mul_of_dvd_left hp_dvd _)]
      exact hprime.not_dvd_one
    rw [Nat.factorization_mul (mul_ne_zero hhpos.ne' hradpos.ne') hqpos.ne',
      Nat.factorization_mul hhpos.ne' hradpos.ne', Finsupp.add_apply, Finsupp.add_apply, hrad, hq]
    push_cast
    simp

private theorem next_spec (L : List ℕ) (h : 1 < L.headD 0) :
    next L ∉ L ∧ Adm (L.headD 0) (next L) := by
  exact Nat.sInf_mem (exists_unused_admissible L h)

theorem heads (k : ℕ) : 1 < (terms k).headD 0 := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨hnew, hpos, _⟩ := next_spec (terms k) ih
    have hm : 1 ∈ terms k := by simpa only [a_one] using mem_terms k 1 le_rfl (by omega)
    have hne : next (terms k) ≠ 1 := fun e => hnew (e.symm ▸ hm)
    change 1 < next (terms k)
    omega

lemma step_ok : (∀ k : ℕ, 0 < next (terms k) ∧ next (terms k) ∉ terms k) := fun k => ⟨(next_spec _ (heads k)).2.1, (next_spec _ (heads k)).1⟩

lemma seen_mem {k m : ℕ} (hm : m ∈ terms k) (hm1 : 1 < m) : (∃ k, (terms k).headD 0 = m) := by
  induction k with
  | zero =>
    simp [terms] at hm
    exact ⟨0, show 2 = m by omega⟩
  | succ k ih =>
    rw [terms, List.mem_cons] at hm
    exact hm.elim (fun h => ⟨k+1,h.symm⟩) ih

lemma head_eq (k : ℕ) : (terms k).headD 0 = a (k+2) := by
  cases k with
  | zero => rfl
  | succ k => exact (a_add_three k).symm

lemma step {k h m : ℕ} (hk : (terms k).headD 0 = h) (ad : Adm h m) (un : m ∉ terms k) :
    Adm h (next (terms k)) ∧ next (terms k) ≤ m := by
  subst h
  have he : ∃ v, v ∉ terms k ∧ Adm ((terms k).headD 0) v := ⟨m, un, ad⟩
  exact ⟨(Nat.sInf_mem he).2,Nat.sInf_le (s := {v | v ∉ terms k ∧ Adm ((terms k).headD 0) v}) ⟨un,ad⟩⟩

lemma common {m h p : ℕ} (pp : p.Prime) (a : p ∣ m) (b : p ∣ h) : Nat.gcd m h ≠ 1 :=
  Nat.not_coprime_of_dvd_of_dvd pp.one_lt a b

lemma transport {h m r : ℕ} (hh : 1 < h) (ad : Adm h m) (pr : r.Prime) (rh : h < r)
    (rm : m < r) : Adm (h*r) m ∧ Adm h (m*r) := by
  have hn : h ≠ 0 := by omega
  have mn := ad.1.ne'
  have r1 := pr.one_lt
  have rc : ¬r ∣ h := Nat.not_dvd_of_pos_of_lt (by omega) rh
  have f (p : ℕ) (hp : p ∈ h.primeFactors) : r.factorization p = 0 := by
    have ne : p ≠ r := fun e => rc (e ▸ Nat.dvd_of_mem_primeFactors hp)
    rw [pr.factorization]
    simp [ne]
  constructor
  · refine ⟨ad.1,fun hc => ad.2.1 (Nat.Coprime.of_dvd_right (dvd_mul_right h r) hc),?_⟩
    intro p hp
    rw [Nat.factorization_mul hn pr.ne_zero,Finsupp.add_apply]
    rw [Nat.primeFactors_mul hn pr.ne_zero,Finset.mem_union,pr.primeFactors,Finset.mem_singleton] at hp
    rcases hp with hp|rfl
    · rw [f p hp,add_zero]
      exact ad.2.2 p hp
    · rw [pr.factorization_self,Nat.factorization_eq_zero_of_not_dvd rc,
        Nat.factorization_eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt ad.1 rm)]
      decide
  · refine ⟨Nat.mul_pos ad.1 pr.pos,fun hc => ad.2.1 (Nat.Coprime.of_dvd_left (dvd_mul_right m r) hc),?_⟩
    intro p hp
    rw [Nat.factorization_mul mn pr.ne_zero,Finsupp.add_apply,f p hp,add_zero]
    exact ad.2.2 p hp

lemma esc (b : ℕ) : ∃ t, ∀ k ≥ t, b < next (terms k) := by
    induction b with
    | zero => exact ⟨0,fun k _ => (step_ok k).1⟩
    | succ b ih =>
      obtain ⟨t,ht⟩ := ih
      by_cases e : ∃ i ≥ t, next (terms i) = b+1
      · obtain ⟨i,hi,he⟩ := e
        refine ⟨i+1,fun k hk => ?_⟩
        have ne := ne_of_lt' step_ok (i+3) (k+3) (by omega) (by omega)
        rw [a_add_three,a_add_three,he] at ne
        have := ht k (by omega)
        omega
      · push Not at e
        exact ⟨t,fun k hk => by have := ht k hk; have := e k hk; omega⟩

lemma force {h m : ℕ} (hh : 1 < h) (mh : (∀ B : ℕ, ∃ q > B, Nat.Prime q ∧ ∃ k, (terms k).headD 0 = h * q)) (ad : Adm h m) : (∃ k, (terms k).headD 0 = m) := by
  have hm : 1 < m := lt_of_le_of_ne ad.1 (fun e => ad.2.1 (by rw [← e]; simp))
  by_contra miss
  have many (t : ℕ) : ∃ k ≥ t, next (terms k) ≤ m := by
    obtain ⟨q,hq,pq,k,hk⟩ := mh ((terms t).sum+h+m)
    refine ⟨k,?_,(step hk (transport hh ad pq (by omega) (by omega)).1
      (fun he => miss (seen_mem he hm))).2⟩
    by_contra! hkt
    rw [head_eq] at hk
    have hm' := mem_terms t (k+2) (by omega) (by omega)
    rw [hk] at hm'
    have := List.le_sum_of_mem hm'
    have := Nat.le_mul_of_pos_left q (show 0<h by omega)
    omega
  obtain ⟨t,ht⟩ := esc m
  obtain ⟨k,hk,hkm⟩ := many t
  exact (ht k hk).not_ge hkm
lemma propagate {h m : ℕ} (hh : 1 < h) (mh : (∀ B : ℕ, ∃ q > B, Nat.Prime q ∧ ∃ k, (terms k).headD 0 = h * q)) (ad : Adm h m) : (∀ B : ℕ, ∃ q > B, Nat.Prime q ∧ ∃ k, (terms k).headD 0 = m * q) := by
  intro B
  obtain ⟨q,hq,pq⟩ := Nat.exists_infinite_primes (h+m+B+1)
  exact ⟨q,by omega,pq,force hh mh (transport hh ad pq (by omega) (by omega)).2⟩

lemma pair_val {p q : ℕ} (pp : p.Prime) (pq : q.Prime) (ne : p ≠ q) (i j : ℕ) :
    (p^i*q^j).factorization p = i ∧ (p^i*q^j).factorization q = j := by
  rw [Nat.factorization_mul (pow_ne_zero _ pp.ne_zero) (pow_ne_zero _ pq.ne_zero),
    Nat.factorization_pow,Nat.factorization_pow,pp.factorization,pq.factorization]
  simp [ne,Ne.symm ne]

lemma prime_move {p m : ℕ} (pp : p.Prime) (hm : 0 < m) (val : m.factorization p = 2) :
    Adm p m := by
  refine ⟨hm,common pp (Nat.dvd_of_factorization_pos (by omega : m.factorization p ≠ 0)) dvd_rfl,?_⟩
  rw [pp.primeFactors]
  simpa only [Finset.mem_singleton,forall_eq,val,pp.factorization_self] using
    (by decide : ((↑(2:ℕ) : ℤ) - ↑(1:ℕ)).natAbs = 1)

lemma pair_move {p q m : ℕ} (pp : p.Prime) (pq : q.Prime) (ne : p ≠ q) (i j : ℕ)
    (hm : 0 < m) (vp : m.factorization p = i) (vq : m.factorization q = j) (hj : 0 < j) :
    Adm (p^(i+1)*q^(j+1)) m := by
  refine ⟨hm, common pq (Nat.dvd_of_factorization_pos (by omega : m.factorization q ≠ 0))
    (dvd_mul_of_dvd_right (dvd_pow_self q (by omega : j+1 ≠ 0)) _),?_⟩
  intro r hr
  rw [Nat.primeFactors_mul (pow_ne_zero _ pp.ne_zero) (pow_ne_zero _ pq.ne_zero),
    Nat.primeFactors_pow _ (by omega : i+1 ≠ 0),Nat.primeFactors_pow _ (by omega : j+1 ≠ 0),
    pp.primeFactors,pq.primeFactors,Finset.mem_union,Finset.mem_singleton,Finset.mem_singleton] at hr
  obtain ⟨h1,h2⟩ := pair_val pp pq ne (i+1) (j+1)
  rcases hr with rfl|rfl <;> omega

lemma spread {p q m : ℕ} (pp : p.Prime) (pq : q.Prime) (ne : p ≠ q) (mp : (∀ B : ℕ, ∃ q > B, Nat.Prime q ∧ ∃ k, (terms k).headD 0 = p * q))
    (hm : 0 < m) (nd : ¬ p ∣ m) (dv : q ∣ m) : (∀ B : ℕ, ∃ q > B, Nat.Prime q ∧ ∃ k, (terms k).headD 0 = m * q) ∧ (∃ k, (terms k).headD 0 = m) := by
  let e := m.factorization q
  have ep : 0 < e := (Nat.Prime.factorization_pos_of_dvd pq hm.ne' dv)
  have ppos := pp.pos
  have qpos := pq.pos
  have a1 : Adm p (p^2*q^(e+2)) :=
    prime_move pp (by positivity) (pair_val pp pq ne 2 (e+2)).1
  have a2 : Adm (p^2*q^(e+2)) (p^1*q^(e+1)) :=
    pair_move pp pq ne 1 (e+1) (by positivity) (pair_val pp pq ne 1 (e+1)).1
      (pair_val pp pq ne 1 (e+1)).2 (by omega)
  have a3 : Adm (p^1*q^(e+1)) m :=
    pair_move pp pq ne 0 e hm (Nat.factorization_eq_zero_of_not_dvd nd) rfl ep
  have h1 : 1 < p^2*q^(e+2) := by
    exact (one_lt_pow₀ pp.one_lt (by decide : 2 ≠ 0)).trans_le (Nat.le_mul_of_pos_right _ (by positivity))
  have h2 : 1 < p^1*q^(e+1) := by
    exact (one_lt_pow₀ pp.one_lt (by decide : 1 ≠ 0)).trans_le (Nat.le_mul_of_pos_right _ (by positivity))
  have middle := propagate h1 (propagate pp.one_lt mp a1) a2
  exact ⟨propagate h2 middle a3,force h2 middle a3⟩

lemma all_seen {p : ℕ} (pp : p.Prime) (mp : (∀ B : ℕ, ∃ q > B, Nat.Prime q ∧ ∃ k, (terms k).headD 0 = p * q)) (m : ℕ) (hm : 1 < m) : (∃ k, (terms k).headD 0 = m) := by
  obtain ⟨q,pq,qd⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
  obtain ⟨r,hr,pr⟩ := Nat.exists_infinite_primes (p+q+m+1)
  have mr := spread pp pr (by omega) mp pr.pos
    ((Nat.prime_dvd_prime_iff_eq pp pr).not.mpr (by omega)) (dvd_refl r)
  exact (spread pr pq (by omega) mr.1 (by omega : 0 < m)
    (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) qd).2

lemma follow {h m : ℕ} (sh : (∃ k, (terms k).headD 0 = h)) (hm : 1 < m) (ad : Adm h m) (miss : ¬(∃ k, (terms k).headD 0 = m)) :
    ∃ k, (terms k).headD 0 = h ∧ Adm h (next (terms k)) ∧ next (terms k) < m := by
  obtain ⟨k,hk⟩ := sh
  obtain ⟨ok,le⟩ := step hk ad (fun ht => miss (seen_mem ht hm))
  exact ⟨k,hk,ok,lt_of_le_of_ne le (fun e => miss ⟨k+1,e⟩)⟩

lemma exp_drop {p h m : ℕ} (pr : p.Prime) (ad : Adm h m) (v : h.factorization p = 2) :
    p ∣ m := by
  have pm := ad.2.2 p (Nat.mem_primeFactors.mpr ⟨pr,Nat.dvd_of_factorization_pos (by omega : h.factorization p ≠ 0),
    by intro e; rw [e] at v; simp at v⟩)
  exact Nat.dvd_of_factorization_pos (by omega)

lemma exp_rise {p m : ℕ} (pr : p.Prime) (ad : Adm p m) : p^2 ∣ m := by
  have pd : p ∣ m := by
    by_contra no
    exact ad.2.1 ((pr.coprime_iff_not_dvd.mpr no).symm.gcd_eq_one)
  have f := ad.2.2 p (by simp [pr.primeFactors])
  have := pr.factorization_pos_of_dvd ad.1.ne' pd
  rw [pr.factorization_self] at f
  exact (Nat.Prime.pow_dvd_iff_le_factorization pr ad.1.ne').mpr (by omega)

lemma either_multiple {p : ℕ} (pr : p.Prime) (hp : 3 < p) (sp : (∃ k, (terms k).headD 0 = p)) :
    (∃ k, (terms k).headD 0 = (2*p)) ∨ (∃ k, (terms k).headD 0 = (3*p)) := by
  by_contra! no
  have pv := pr.pos
  have sq : (p^2).factorization p = 2 := by simp [Nat.factorization_pow,pr.factorization_self]
  have v2 := pair_val Nat.prime_two pr (by omega) 1 1
  have v3 := pair_val Nat.prime_three pr (by omega) 1 1
  have vd := pair_val Nat.prime_two pr (by omega) 1 2
  simp only [pow_one] at v2 v3 vd
  have a2 : Adm (p^2) (2*p) := by
    refine ⟨by omega,common pr (dvd_mul_left _ _) (dvd_pow_self _ (by decide : 2 ≠ 0)),?_⟩
    rw [Nat.primeFactors_pow _ (by decide : 2 ≠ 0),pr.primeFactors]
    intro r hr
    rw [Finset.mem_singleton] at hr
    subst r
    omega
  have ss : (∃ k, (terms k).headD 0 = (p^2)) := by
    by_contra miss
    obtain ⟨k,hk,ad,lt⟩ := follow sp (one_lt_pow₀ pr.one_lt (by decide : 2 ≠ 0))
      (prime_move pr (by positivity) sq) miss
    exact lt.not_ge (Nat.le_of_dvd ad.1 (exp_rise pr ad))
  obtain ⟨i,hi,ai,li⟩ := follow ss (by omega : 1 < 2*p) a2 (not_exists.mpr no.1)
  have ei : next (terms i) = p := by
    obtain ⟨c,hc⟩ := exp_drop pr ai sq
    have := ai.1
    rcases c with _|_|c
    · simp at hc; omega
    · simpa using hc
    · have := Nat.mul_le_mul_left p (show 2 ≤ c+1+1 by omega)
      omega
  have sd : (∃ k, (terms k).headD 0 = (2*p^2)) := by
    by_contra miss
    have pp := one_lt_pow₀ pr.one_lt (by decide : 2 ≠ 0)
    obtain ⟨k,hk,ad,lt⟩ := follow sp (by omega : 1 < 2*p^2) (prime_move pr (by positivity) vd.2) miss
    obtain ⟨c,hc⟩ := exp_rise pr ad
    have hn := ad.1
    have eq : next (terms k) = p^2 := by
      rcases c with _|_|c
      · simp at hc; omega
      · simpa using hc
      · have := Nat.mul_le_mul_left (p^2) (show 2 ≤ c+1+1 by omega)
        omega
    have he : a (k+2) = a (i+3) := by rw [← head_eq,hk,a_add_three,ei]
    have he' : a (k+3) = a (i+2) := by rw [← head_eq i,hi,a_add_three,eq]
    by_cases h : k < i+1
    · exact ne_of_lt' step_ok _ _ (by omega) (by omega) he
    · exact ne_of_lt' step_ok _ _ (by omega) (by omega) he'.symm
  have a3 : Adm (2*p^2) (3*p) := by
    have val : (3*p).factorization 2 = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      rw [Nat.prime_two.dvd_mul,Nat.prime_dvd_prime_iff_eq Nat.prime_two pr]
      omega
    simpa only [Nat.zero_add,pow_one] using (pair_move Nat.prime_two pr (by omega) 0 1
      (by omega : 0 < 3*p) val v3.2 (by decide))
  obtain ⟨j,hj,aj,lj⟩ := follow sd (by omega : 1 < 3*p) a3 (not_exists.mpr no.2)
  have ej : next (terms j) = p := by
    obtain ⟨c,hc⟩ := exp_drop pr aj vd.2
    have := aj.1
    rcases c with _|_|_|c
    · simp at hc; omega
    · simpa using hc
    · exact False.elim (no.1 (j+1) (hc.trans (mul_comm _ _)))
    · have := Nat.mul_le_mul_left p (show 3 ≤ c+1+1+1 by omega)
      omega
  have same : a (i+3) = a (j+3) := by rw [a_add_three,a_add_three,ei,ej]
  rcases Nat.lt_trichotomy i j with l|rfl|l
  · exact ne_of_lt' step_ok _ _ (by omega) (by omega) same
  · have := sq
    have := one_lt_pow₀ pr.one_lt (by decide : 2 ≠ 0)
    omega
  · exact ne_of_lt' step_ok _ _ (by omega) (by omega) same.symm
theorem coverage (many : (∀ B : ℕ, ∃ p > B, Nat.Prime p ∧ (∃ k, (terms k).headD 0 = p))) : (∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n = m) := by
  have cases : (∀ B : ℕ, ∃ q > B, Nat.Prime q ∧ ∃ k, (terms k).headD 0 = 2 * q) ∨ (∀ B : ℕ, ∃ q > B, Nat.Prime q ∧ ∃ k, (terms k).headD 0 = 3 * q) := by
    by_contra h
    push Not at h
    obtain ⟨⟨b,hb⟩,⟨c,hc⟩⟩ := h
    obtain ⟨p,hp,pr,sp⟩ := many (b+c+3)
    exact (either_multiple pr (by omega) sp).elim (not_exists.mpr (hb p (by omega) pr)) (not_exists.mpr (hc p (by omega) pr))
  intro m hm
  rcases eq_or_lt_of_le hm with rfl|hm'
  · exact ⟨1,by decide,a_one⟩
  have sm := cases.elim (fun h => all_seen Nat.prime_two h m hm')
    (fun h => all_seen Nat.prime_three h m hm')
  obtain ⟨k,hk⟩ := sm
  exact ⟨k+2,by omega,(head_eq k).symm.trans hk⟩

theorem permutation (many : (∀ B : ℕ, ∃ p > B, Nat.Prime p ∧ (∃ k, (terms k).headD 0 = p))) : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  have h1 := step_ok
  have h3 := coverage many
  refine ⟨?_,?_,?_⟩
  · intro n hn
    have hn' : 1 ≤ n := hn
    show 1 ≤ a n
    rcases Nat.lt_or_ge n 3 with h | h
    · interval_cases n
      · rw [a_one]
      · rw [a_two]
        omega
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
      rw [a_add_three]
      exact (h1 k).1
  · intro i hi j hj hij
    have hi' : 1 ≤ i := hi
    have hj' : 1 ≤ j := hj
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact ne_of_lt' h1 i j hi' h hij
    · exact ne_of_lt' h1 j i hj' h hij.symm
  · intro m hm
    obtain ⟨n, hn, e⟩ := h3 m hm
    exact ⟨n, hn, e⟩

/-- Multiplication by a fresh prime square preserves a move, even when
the new prime occurs once in the previous term. -/
lemma square_extension {h m p : ℕ} (ad : Adm h m) (pr : p.Prime) (big : m < p) :
    Adm h (m*p^2) := by
  refine ⟨Nat.mul_pos ad.1 (pow_pos pr.pos _),fun hc =>
    ad.2.1 (Nat.Coprime.of_dvd_left (dvd_mul_right m _) hc),?_⟩
  intro r hr
  have he := ad.2.2 r hr
  rw [Nat.factorization_mul ad.1.ne' (pow_ne_zero _ pr.ne_zero),
    Finsupp.add_apply,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  by_cases e : r = p
  · subst r
    rw [Nat.factorization_eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt ad.1 big)] at he ⊢
    rw [pr.factorization_self]
    omega
  · rw [pr.factorization]
    simpa [e,Ne.symm e] using he

lemma recurrent_hit {m : ℕ} (recurs : ∀ t : ℕ, ∃ k ≥ t, Adm ((terms k).headD 0) m) :
    ∃ k, (terms k).headD 0 = m := by
  by_contra miss
  obtain ⟨t,ht⟩ := esc m
  obtain ⟨k,hk,ad⟩ := recurs t
  have hm : 1 < m := lt_of_le_of_ne ad.1 (fun e => ad.2.1 (by rw [← e]; simp))
  exact (ht k hk).not_ge (step rfl ad (fun h => miss (seen_mem h hm))).2

lemma head_mem (k : ℕ) : (terms k).headD 0 ∈ terms k := by
  cases k with
  | zero => decide
  | succ k => exact List.mem_cons_self

lemma first_square {p : ℕ} (hp : 2 < p) {l : ℕ}
    (has : ∃ x ∈ terms l, p^2 ∣ x) :
    ∃ k, p^2 ∣ next (terms k) ∧ ∀ x ∈ terms k, ¬p^2 ∣ x := by
  have bound : 2 < p^2 := by nlinarith
  induction l with
  | zero =>
    obtain ⟨x,hx,dx⟩ := has
    simp [terms] at hx
    rcases hx with rfl|rfl <;> have := Nat.le_of_dvd (by decide) dx <;> omega
  | succ l ih =>
    by_cases earlier : ∃ x ∈ terms l, p^2 ∣ x
    · exact ih earlier
    push Not at earlier
    obtain ⟨x,hx,dx⟩ := has
    rw [terms,List.mem_cons] at hx
    rcases hx with rfl|mem
    · exact ⟨l,dx,earlier⟩
    exact False.elim (earlier _ mem dx)

lemma before_prime {p : ℕ} (pr : p.Prime) (hp : 2 < p) {l : ℕ} (mem : p ∈ terms l) :
    ∃ x ∈ terms l, p^2 ∣ x := by
  induction l with
  | zero => simp [terms,show p ≠ 2 by omega,show p ≠ 1 by omega] at mem
  | succ l ih =>
    rw [terms,List.mem_cons] at mem
    rcases mem with e|mem
    · have ad := (next_spec _ (heads l)).2
      rw [← e] at ad
      have dv : p ∣ (terms l).headD 0 := by
        by_contra no
        exact ad.2.1 (pr.coprime_iff_not_dvd.mpr no).gcd_eq_one
      have pos := heads l
      have v := pr.factorization_pos_of_dvd (by omega) dv
      have f := ad.2.2 p (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩)
      rw [pr.factorization_self] at f
      exact ⟨_,List.mem_cons_of_mem _ (head_mem l),
        (Nat.Prime.pow_dvd_iff_le_factorization pr (by omega)).mpr (by omega)⟩
    obtain ⟨x,hx,dx⟩ := ih mem
    exact ⟨x,List.mem_cons_of_mem _ hx,dx⟩

lemma triple {p k : ℕ} (pr : p.Prime) (hp : 2 < p)
    (sq : next (terms k) = p^2) (fresh : ∀ x ∈ terms k, ¬p^2 ∣ x) :
    a (k+3) = p^2 ∧ a (k+4) = p ∧ a (k+5) = 2*p^2 := by
  have large : p < p^2 := by nlinarith
  have ps : (p^2).factorization p = 2 := by simp [Nat.factorization_pow,pr.factorization_self]
  have ad : Adm (p^2) p := by
    refine ⟨pr.pos,common pr dvd_rfl (dvd_pow_self _ (by decide : 2 ≠ 0)),?_⟩
    intro r hr
    rw [Nat.primeFactors_pow _ (by decide : 2 ≠ 0),pr.primeFactors,Finset.mem_singleton] at hr
    subst r
    rw [ps,pr.factorization_self]
    decide
  have unused : p ∉ terms (k+1) := by
    rw [terms,List.mem_cons,sq]
    rintro (e|mem)
    · omega
    obtain ⟨x,hx,dx⟩ := before_prime pr hp mem
    exact fresh x hx dx
  obtain ⟨ok,le⟩ := step (k:=k+1) sq ad unused
  have mid := le_antisymm le (Nat.le_of_dvd ok.1 (exp_drop pr ok ps))
  have free : 2*p^2 ∉ terms (k+2) := by
    rw [show k+2=k+1+1 by rfl,terms,List.mem_cons,mid,terms,List.mem_cons,sq]
    rintro (e|e|mem)
    · omega
    · omega
    exact fresh _ mem (dvd_mul_left _ _)
  have val := (pair_val Nat.prime_two pr (by omega) 1 2).2
  rw [pow_one] at val
  obtain ⟨ok',le'⟩ := step (k:=k+2) mid (prime_move pr (by omega) val) free
  have ne := (step_ok (k+2)).2
  obtain ⟨c,hc⟩ := exp_rise pr ok'
  have last : next (terms (k+2)) = 2*p^2 := by
    have := ok'.1
    rcases c with _|_|c
    · simp at hc; omega
    · simp only [zero_add,mul_one] at hc
      exact False.elim (ne (hc.symm ▸ (show p^2 ∈ terms (k+2) by
        rw [terms,terms,sq];simp)))
    · have := Nat.mul_le_mul_left (p^2) (show 2 ≤ c+1+1 by omega)
      omega
  exact ⟨(a_add_three k).trans sq,(a_add_three (k+1)).trans mid,(a_add_three (k+2)).trans last⟩

/-- The first term divisible by an odd prime square is that square.
No existence of such a term is assumed. -/
def H1 : Prop := ∀ p k : ℕ, p.Prime → 2 < p →
    p^2 ∣ next (terms k) → (∀ x ∈ terms k, ¬p^2 ∣ x) → next (terms k) = p^2

/-- Some fixed move is admissible arbitrarily late. It may already be used.
For example, infinitely many even squarefree heads would allow m = 4. -/
def H2 : Prop := ∃ m : ℕ, ∀ t : ℕ, ∃ k ≥ t, Adm ((terms k).headD 0) m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a379441.main := by
  intro first recurrent
  obtain ⟨m,hm⟩ := recurrent
  have many : ∀ B : ℕ, ∃ p > B, Nat.Prime p ∧ ∃ k, (terms k).headD 0 = p := by
    intro B
    obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes (B+m+3)
    have visits : ∀ t : ℕ, ∃ k ≥ t, Adm ((terms k).headD 0) (m*p^2) := by
      intro t
      obtain ⟨k,hk,ad⟩ := hm t
      exact ⟨k,hk,square_extension ad pr (by omega)⟩
    obtain ⟨l,hl⟩ := recurrent_hit visits
    obtain ⟨k,div,fresh⟩ := first_square (show 2 < p by omega)
      ⟨_,head_mem l,hl.symm ▸ dvd_mul_left (p^2) m⟩
    have odd : 2 < p := by omega
    have mid := (triple pr odd (first p k pr odd div fresh) fresh).2.1
    exact ⟨p,by omega,pr,k+2,(head_eq _).trans mid⟩
  have perm := permutation many
  refine ⟨?_,perm⟩
  intro n hn pr hp
  obtain ⟨k,div,fresh⟩ := first_square hp (before_prime pr hp (mem_terms n n hn (by omega)))
  obtain ⟨left,mid,right⟩ := triple pr hp (first _ k pr hp div fresh) fresh
  have eq : k+4 = n := perm.2.1 (show 1 ≤ k+4 by omega) hn mid
  subst n
  exact ⟨left,right⟩

end OMA.R_oeis_a379441_R2
