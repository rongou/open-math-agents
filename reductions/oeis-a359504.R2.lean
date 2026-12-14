import OMAStatements.S_oeis_a359504
import Mathlib

/-!
# A359504: a finite-exception reduction and rank bounds for every prime

For every bound x, a uniform bound B for the available representatives gives
rank at most B+2 to every prime through x. The greedy rule can introduce
only distinct primes through B+1 until it has found every prime through x.
The modulus 5 requires a separate argument via 6 and 14.

H1 is a consequence of Booker and Pomerance, *Squarefree smooth numbers and
Euclidean prime generators*, Theorem 1 (https://arxiv.org/abs/1607.01557).
H2 follows from Munsch and Shparlinski, *On smooth square-free numbers in
arithmetic progressions*, Theorem 1.4 (https://arxiv.org/abs/1710.04705).
Both cited analytic results are explicit hypotheses in this formalization.
They leave a finite prefix verification H3. A finite check of small smooth
representatives is an alternative. No explicit analytic cutoff is asserted.

Air-crypto's earlier reduction, https://github.com/lefttosolve2/open-math-agents/pull/143255,
records the least-missing-prime small-product criterion. This file proves
the greedy rank bound, the finite-index result, and an obstruction to every
fixed linear witness bound using Dirichlet's theorem in arithmetic progressions.
-/

namespace OMA.R_oeis_a359504_R2
open OMA.S_oeis_a359504

private theorem product_candidate (l : List ℕ) (hl : ∀ q ∈ l, Nat.Prime q) :
    ((∏ q ∈ l.toFinset, q) ∈ prods l ∧ ∃ q : ℕ, q.Prime ∧ q ∣ (∏ q ∈ l.toFinset, q)+1 ∧ q ∉ l) := by
  classical
  let u := ∏ q ∈ l.toFinset, q
  have hu : 0 < u := Finset.prod_pos fun q hq => (hl q (List.mem_toFinset.mp hq)).pos
  obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd (n := u+1) (by omega)
  refine ⟨Finset.mem_image.mpr ⟨l.toFinset, Finset.mem_powerset.mpr (by rfl), rfl⟩, q, hq, hd, ?_⟩
  intro hm
  have hd' : q ∣ u := Finset.dvd_prod_of_mem id (List.mem_toFinset.mpr hm)
  exact hq.not_dvd_one ((Nat.dvd_add_iff_right hd').mpr hd)

private theorem next_spec (l : List ℕ) (hl : ∀ q ∈ l, Nat.Prime q) :
    (next l).Prime ∧ next l ∣ firstP l + 1 ∧ next l ∉ l := by
  have hh : ({u | (u ∈ prods l ∧ ∃ q : ℕ, q.Prime ∧ q ∣ u+1 ∧ q ∉ l)} : Set ℕ).Nonempty := ⟨_,product_candidate l hl⟩
  have hu : ((firstP l) ∈ prods l ∧ ∃ q : ℕ, q.Prime ∧ q ∣ (firstP l)+1 ∧ q ∉ l) := Nat.sInf_mem hh
  exact Nat.sInf_mem (s := {q | q.Prime ∧ q ∣ firstP l + 1 ∧ q ∉ l}) hu.2

private theorem terms_primes (j : ℕ) : ∀ q ∈ terms j, Nat.Prime q := by
  induction j with
  | zero => simp [terms]
  | succ j ih =>
    intro q hq
    rcases List.mem_append.mp hq with h | h
    · exact ih q h
    · simpa only [List.mem_singleton.mp h] using (next_spec _ ih).1

private theorem terms_nodup (j : ℕ) : (terms j).Nodup := by
  induction j with
  | zero => simp [terms]
  | succ j ih =>
    rw [terms, List.nodup_append]
    refine ⟨ih, by simp, ?_⟩
    intro a ha b hb he
    rw [List.mem_singleton.mp hb] at he
    exact (next_spec _ (terms_primes j)).2.2 (he ▸ ha)

private theorem terms_length (j : ℕ) : (terms j).length = j := by
  induction j with
  | zero => rfl
  | succ j ih => simp [terms, ih]

private theorem terms_mono {i j : ℕ} (h : i ≤ j) : terms i ⊆ terms j := by
  induction j, h using Nat.le_induction with
  | base => exact fun _ h => h
  | succ j _ ih =>
    intro p hp
    exact List.mem_append_left _ (ih hp)

private theorem least_missing_prime (l : List ℕ) : ∃ p : ℕ, p.Prime ∧ p ∉ l := by
  obtain ⟨p,hp,hpp⟩ := Nat.exists_infinite_primes (l.toFinset.sup id+1)
  refine ⟨p,hpp,?_⟩
  intro hm
  have hh := Finset.le_sup (f := id) (List.mem_toFinset.mpr hm)
  simp only [id_eq] at hh
  omega

/-- If every prefix missing a prime through x admits a candidate of size ≤B,
then every prime through x occurs among the first B+2 terms. -/
theorem rank_bound (x B : ℕ)
    (hB : ∀ j, (∃ p ≤ x, p.Prime ∧ p ∉ terms j) →
        ∃ u ≤ B, (u ∈ prods (terms j) ∧ ∃ q : ℕ, q.Prime ∧ q ∣ u+1 ∧ q ∉ (terms j))) :
    ∀ p ≤ x, p.Prime → p ∈ terms (B+2) := by
  intro p hpx hpp
  by_contra hm
  have hstep (i : ℕ) (hi : i < B+2) : next (terms i) ≤ B+1 := by
    obtain ⟨u,hu,hc⟩ := hB i ⟨p,hpx,hpp,fun hp => hm (terms_mono (by omega : i ≤ B+2) hp)⟩
    have ha : firstP (terms i) ≤ u := Nat.sInf_le hc
    have hb := Nat.le_of_dvd (Nat.succ_pos _) (next_spec _ (terms_primes i)).2.1
    omega
  have he (j : ℕ) (hj : j ≤ B+2) : ∀ q ∈ terms j, q ∈ Finset.Icc 1 (B+1) := by
    induction j with
    | zero => simp [terms]
    | succ j ih =>
      intro q hq
      rcases List.mem_append.mp hq with h | h
      · exact ih (by omega) q h
      · have hq' := List.mem_singleton.mp h
        subst q
        exact Finset.mem_Icc.mpr ⟨(next_spec _ (terms_primes j)).1.pos, hstep j (by omega)⟩
  have hsub : (terms (B+2)).toFinset ⊆ Finset.Icc 1 (B+1) :=
    fun q hq => he _ le_rfl q (List.mem_toFinset.mp hq)
  have hc := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup (terms_nodup _), terms_length, Nat.card_Icc] at hc
  omega


/-- An arithmetic witness for the missing residue −1 uses only earlier primes. -/
private theorem from_rep (l : List ℕ) {q u : ℕ} (hp : q.Prime) (hm : q ∉ l)
    (hprev : ∀ r < q, r.Prime → r ∈ l)
    (hr : (Squarefree u ∧ (∀ r ∈ u.primeFactors, r < q) ∧ q ∣ u+1)) :
    (u ∈ prods l ∧ ∃ q : ℕ, q.Prime ∧ q ∣ u+1 ∧ q ∉ l) := by
  refine ⟨Finset.mem_image.mpr ⟨u.primeFactors, Finset.mem_powerset.mpr ?_,
    Nat.prod_primeFactors_of_squarefree hr.1⟩, q,hp,hr.2.2,hm⟩
  intro r hrf
  exact List.mem_toFinset.mpr (hprev r (hr.2.1 r hrf) (Nat.prime_of_mem_primeFactors hrf))

private theorem least_missing_below (l : List ℕ) {x : ℕ}
    (h : ∃ p ≤ x, p.Prime ∧ p ∉ l) :
    ∃ q ≤ x, q.Prime ∧ q ∉ l ∧ ∀ r < q, r.Prime → r ∈ l := by
  classical
  obtain ⟨p,hpx,hp,hm⟩ := h
  have hex : ∃ q : ℕ, q.Prime ∧ q ∉ l := ⟨p,hp,hm⟩
  let q := Nat.find hex
  refine ⟨q,(Nat.find_min' hex ⟨hp,hm⟩).trans hpx,(Nat.find_spec hex).1,(Nat.find_spec hex).2,?_⟩
  intro r hr hrp
  by_contra hn
  exact (not_le_of_gt hr) (Nat.find_min' hex ⟨hrp,hn⟩)

private theorem small_candidate (l : List ℕ) {q : ℕ} (hq : q.Prime)
    (hm : q ∉ l) (hprev : ∀ r < q, r.Prime → r ∈ l) (hsmall : q < 11) :
    ∃ u ≤ 14, (u ∈ prods l ∧ ∃ q : ℕ, q.Prime ∧ q ∣ u+1 ∧ q ∉ l) ∧ u < q^2 := by
  have hq' := hq.two_le
  interval_cases q <;> try norm_num at hq
  · refine ⟨1, by decide, from_rep l (by decide : Nat.Prime 2) hm hprev ?_, by decide⟩
    refine ⟨squarefree_one, ?_, by decide⟩
    intro r hr
    exact Nat.lt_succ_of_le (Nat.le_of_mem_primeFactors hr)
  · refine ⟨2, by decide, from_rep l (by decide : Nat.Prime 3) hm hprev ?_, by decide⟩
    refine ⟨Nat.squarefree_two, ?_, by decide⟩
    intro r hr
    exact Nat.lt_succ_of_le (Nat.le_of_mem_primeFactors hr)
  · by_cases h7 : 7 ∈ l
    · refine ⟨14,by decide,?_,by decide⟩
      have h2 := hprev 2 (by decide) (by decide)
      refine ⟨Finset.mem_image.mpr ⟨{2,7}, Finset.mem_powerset.mpr ?_, by decide⟩,
                5,by decide,by decide,hm⟩
      simp [Finset.insert_subset_iff, h2,h7]
    · refine ⟨6,by decide,?_,by decide⟩
      have h2 := hprev 2 (by decide) (by decide)
      have h3 := hprev 3 (by decide) (by decide)
      refine ⟨Finset.mem_image.mpr ⟨{2,3}, Finset.mem_powerset.mpr ?_, by decide⟩,
                7,by decide,by decide,h7⟩
      simp [Finset.insert_subset_iff,h2,h3]
  · refine ⟨6, by decide, from_rep l (by decide : Nat.Prime 7) hm hprev ?_, by decide⟩
    refine ⟨(Nat.squarefree_mul (m := 2) (n := 3) (by decide)).mpr
        ⟨Nat.squarefree_two, Nat.prime_three.squarefree⟩, ?_, by decide⟩
    intro r hr
    exact Nat.lt_succ_of_le (Nat.le_of_mem_primeFactors hr)

/-- A rank bound uniform over all primes through x, with no accumulation of
cost at successive primes and no assumed correctness of the conjecture. -/
theorem rank_of_representatives (x B : ℕ) (h14 : 14 ≤ B)
    (hB : ∀ q ≤ x, 11 ≤ q → q.Prime → ∃ u ≤ B, (Squarefree u ∧ (∀ r ∈ u.primeFactors, r < q) ∧ q ∣ u+1)) :
    ∀ p ≤ x, p.Prime → p ∈ terms (B+2) := by
  apply rank_bound
  intro j hj
  obtain ⟨q,hqx,hp,hm,hprev⟩ := least_missing_below _ hj
  by_cases hq : 11 ≤ q
  · obtain ⟨u,hu,hr⟩ := hB q hqx hq hp
    exact ⟨u,hu,from_rep _ hp hm hprev hr⟩
  · obtain ⟨u,hu,hc,_⟩ := small_candidate _ hp hm hprev (by omega)
    exact ⟨u,hu.trans h14,hc⟩

/-- Each squarefree representative using only primes smaller than q divides q!. -/
theorem rep_le_factorial {q u : ℕ} (h : (Squarefree u ∧ (∀ r ∈ u.primeFactors, r < q) ∧ q ∣ u+1)) : u ≤ q.factorial := by
  have hsubset : u.primeFactors ⊆ Finset.Ico 1 (q+1) := by
    intro r hr
    exact Finset.mem_Ico.mpr ⟨(Nat.prime_of_mem_primeFactors hr).pos,lt_trans (h.2.1 r hr) (Nat.lt_succ_self _)⟩
  have hd := Finset.prod_dvd_prod_of_subset _ _ (fun r : ℕ => r) hsubset
  rw [Nat.prod_primeFactors_of_squarefree h.1, Finset.prod_Ico_id_eq_factorial] at hd
  exact Nat.le_of_dvd (Nat.factorial_pos _) hd

/-- Specialization of Booker and Pomerance, Theorem 1 (2017), to residue −1. -/
def H1 : Prop :=
  ∀ q : ℕ, 11 ≤ q → q.Prime → ∃ u, (Squarefree u ∧ (∀ r ∈ u.primeFactors, r < q) ∧ q ∣ u+1)

theorem all_primes_occur_by (h : H1) (x : ℕ) :
    ∀ q ≤ x, q.Prime → q ∈ terms (max 14 x.factorial + 2) := by
  apply rank_of_representatives x (max 14 x.factorial) (le_max_left ..)
  intro q hqx h11 hp
  obtain ⟨u,hr⟩ := h q h11 hp
  exact ⟨u, (rep_le_factorial hr).trans ((Nat.factorial_le hqx).trans (le_max_right ..)),hr⟩

private theorem safe_candidate {j q u : ℕ} (hp : q.Prime)
    (hprev : ∀ r < q, r.Prime → r ∈ terms j)
    (hc : (u ∈ prods (terms j) ∧ ∃ q : ℕ, q.Prime ∧ q ∣ u+1 ∧ q ∉ (terms j))) (hu : u < q^2) :
    (((firstP (terms j) + 1).primeFactors.filter (fun p => p ∉ terms j)).card ≤ 1) := by
  by_contra! h
  have hh : 1 < ((firstP (terms j)+1).primeFactors.filter (fun p => p ∉ terms j)).card :=
    h
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hh
  obtain ⟨ha, ham⟩ := Finset.mem_filter.mp ha
  obtain ⟨hb, hbm⟩ := Finset.mem_filter.mp hb
  obtain ⟨hap, had, _⟩ := Nat.mem_primeFactors.mp ha
  obtain ⟨hbp, hbd, _⟩ := Nat.mem_primeFactors.mp hb
  have hqa : q ≤ a := le_of_not_gt (fun h => ham (hprev a h hap))
  have hqb : q ≤ b := le_of_not_gt (fun h => hbm (hprev b h hbp))
  have hcop := hap.coprime_iff_not_dvd.mpr (fun hd => hab ((Nat.prime_dvd_prime_iff_eq hap hbp).mp hd))
  have hl := Nat.le_of_dvd (Nat.succ_pos (firstP (terms j))) (hcop.mul_dvd_of_dvd_of_dvd had hbd)
  have he : firstP (terms j) ≤ u := Nat.sInf_le hc
  have hpos := hp.pos
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have hb' : q+1 ≤ b := by omega
    nlinarith [Nat.mul_le_mul hqa hb']
  · have ha' : q+1 ≤ a := by omega
    nlinarith [Nat.mul_le_mul ha' hqb]

/-- Munsch and Shparlinski, Theorem 1.4 (2020), implies this statement
because its exponent 3/2+o(1) is eventually smaller than 2. -/
def H2 : Prop :=
  ∃ Q, (∀ p : ℕ, Q ≤ p → 11 ≤ p → p.Prime →
      ∃ v, (Squarefree v ∧ (∀ r ∈ v.primeFactors, r < p) ∧ p ∣ v+1) ∧ v < p^2)

/-- Actual sequence indices needing inspection form a finite prefix. -/
def H3 : Prop :=
  let Q : ℕ := (sInf {c : ℕ | (∀ p : ℕ, c ≤ p → 11 ≤ p → p.Prime →
      ∃ v, (Squarefree v ∧ (∀ r ∈ v.primeFactors, r < p) ∧ p ∣ v+1) ∧ v < p^2)})
  ∀ j < (max 14 Q.factorial + 2), (((firstP (terms j) + 1).primeFactors.filter (fun p => p ∉ terms j)).card ≤ 1)

theorem safe_tail (ha : H1) {Q : ℕ}
    (hg : (∀ p : ℕ, Q ≤ p → 11 ≤ p → p.Prime →
      ∃ v, (Squarefree v ∧ (∀ r ∈ v.primeFactors, r < p) ∧ p ∣ v+1) ∧ v < p^2)) :
    ∀ j ≥ (max 14 Q.factorial + 2), (((firstP (terms j) + 1).primeFactors.filter (fun p => p ∉ terms j)).card ≤ 1) := by
  intro j hj
  obtain ⟨p,hp,hm⟩ := least_missing_prime (terms j)
  obtain ⟨q, _, hq, hqm, hprev⟩ := least_missing_below (terms j) ⟨p,le_rfl,hp,hm⟩
  have hbig : Q ≤ q := by
    by_contra! hs
    exact hqm (terms_mono hj (all_primes_occur_by ha _ q hs.le hq))
  by_cases h11 : 11 ≤ q
  · obtain ⟨u, hr, hu⟩ := hg q hbig h11 hq
    exact safe_candidate hq hprev (from_rep _ hq hqm hprev hr) hu
  · obtain ⟨u, _, hc, hu⟩ := small_candidate _ hq hqm hprev (by omega)
    exact safe_candidate hq hprev hc hu

theorem finite_bad_indices (ha : H1) (hb : H2) :
    {j | ¬ (((firstP (terms j) + 1).primeFactors.filter (fun p => p ∉ terms j)).card ≤ 1)}.Finite := by
  obtain ⟨Q,hg⟩ := hb
  apply (Finset.range ((max 14 Q.factorial + 2))).finite_toSet.subset
  intro j hj
  exact Finset.mem_range.mpr (lt_of_not_ge fun h => hj (safe_tail ha hg j h))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a359504.main := by
  intro ha hb hc j
  let Q : ℕ := (sInf {c : ℕ | (∀ p : ℕ, c ≤ p → 11 ≤ p → p.Prime →
      ∃ v, (Squarefree v ∧ (∀ r ∈ v.primeFactors, r < p) ∧ p ∣ v+1) ∧ v < p^2)})
  have hg : (∀ p : ℕ, Q ≤ p → 11 ≤ p → p.Prime →
      ∃ v, (Squarefree v ∧ (∀ r ∈ v.primeFactors, r < p) ∧ p ∣ v+1) ∧ v < p^2) := Nat.sInf_mem hb
  rcases lt_or_ge j ((max 14 Q.factorial + 2)) with hs | ht
  · exact hc j hs
  · exact safe_tail ha hg j ht

/-- A direct arithmetic alternative to verifying a prefix of the greedy sequence.
For each prime below the analytic cutoff it suffices to produce one small representative. -/
theorem of_finite_residue_check {Q : ℕ}
    (hg : (∀ p : ℕ, Q ≤ p → 11 ≤ p → p.Prime →
      ∃ v, (Squarefree v ∧ (∀ r ∈ v.primeFactors, r < p) ∧ p ∣ v+1) ∧ v < p^2))
    (hc : ∀ q < Q, 11 ≤ q → q.Prime → ∃ u, (Squarefree u ∧ (∀ r ∈ u.primeFactors, r < q) ∧ q ∣ u+1) ∧ u < q^2) :
    ∀ j, (((firstP (terms j) + 1).primeFactors.filter (fun p => p ∉ terms j)).card ≤ 1) := by
  intro j
  obtain ⟨p,hp,hm⟩ := least_missing_prime (terms j)
  obtain ⟨q, _, hq, hqm, hprev⟩ := least_missing_below (terms j) ⟨p,le_rfl,hp,hm⟩
  by_cases h11 : 11 ≤ q
  · have hs : ∃ u, (Squarefree u ∧ (∀ r ∈ u.primeFactors, r < q) ∧ q ∣ u+1) ∧ u < q^2 := by
      rcases lt_or_ge q Q with h | h
      · exact hc q h h11 hq
      · exact hg q h h11 hq
    obtain ⟨u, hr, hu⟩ := hs
    exact safe_candidate hq hprev (from_rep _ hq hqm hprev hr) hu
  · obtain ⟨u, _, hu, hs⟩ := small_candidate _ hq hqm hprev (by omega)
    exact safe_candidate hq hprev hu hs

/-- At modulus 8861 the first successful multiplier is 22. -/
theorem multiplier_8861 :
    (Squarefree (22*8861-1) ∧ (∀ r ∈ (22*8861-1).primeFactors, r < 8861) ∧ 8861 ∣ (22*8861-1)+1) ∧
      ∀ k ∈ Finset.Icc 1 21, ¬ (Squarefree (k*8861-1) ∧ (∀ r ∈ (k*8861-1).primeFactors, r < 8861) ∧ 8861 ∣ (k*8861-1)+1) := by
  decide +kernel

/-- Congruence classes giving simultaneous square divisors for every one
of the finitely many possible multipliers. -/
private theorem progression (L : ℕ) :
    ∃ M a : ℕ, 0 < M ∧ a.Coprime M ∧
      ∀ p : ℕ, 1 < p → p ≡ a [MOD M] →
        ∀ k : ℕ, 0 < k → k ≤ L → ¬ Squarefree (k*p-1) := by
  induction L with
  | zero => exact ⟨1,1,by decide,by decide,by omega⟩
  | succ L ih =>
    obtain ⟨M,a,hM,ha,hprev⟩ := ih
    obtain ⟨r, hr, hrp⟩ := Nat.exists_infinite_primes (max M (L+1) + 1)
    have hMr : M < r := by omega
    have hLr : L+1 < r := by omega
    have cop {z : ℕ} (hpos : 0 < z) (hlt : z < r) : z.Coprime (r*r) := by
      have hh := (hrp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hpos hlt)).symm
      exact hh.mul_right hh
    have hsq : 1 < r*r := by nlinarith [hrp.two_le]
    obtain ⟨b, _, hb⟩ := Nat.exists_mul_mod_eq_one_of_coprime (cop (Nat.succ_pos L) hLr) hsq
    have hb' : (L+1)*b ≡ 1 [MOD r*r] := by
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt hsq] using hb
    let c := Nat.chineseRemainder (cop hM hMr) a b
    have hcM : c.val.Coprime M := c.property.1.gcd_eq.trans ha
    have hbr : b.Coprime (r*r) := Nat.coprime_of_mul_modEq_one (L+1) (by simpa only [mul_comm b (L+1)] using hb')
    have hcr : c.val.Coprime (r*r) := c.property.2.gcd_eq.trans hbr
    refine ⟨M*(r*r),c.val, Nat.mul_pos hM (by omega),hcM.mul_right hcr, ?_⟩
    intro p hp hpc k hk hkL
    have hpM := (hpc.of_dvd (dvd_mul_right M (r*r))).trans c.property.1
    by_cases hle : k ≤ L
    · exact hprev p hp hpM k hk hle
    · have hke : k = L+1 := by omega
      subst k
      have hpr := (hpc.of_dvd (dvd_mul_left (r*r) M)).trans c.property.2
      have hK := (hpr.mul_left (L+1)).trans hb'
      have hpos : 1 ≤ (L+1)*p := Nat.mul_pos (Nat.succ_pos _) (by omega)
      have hd : r*r ∣ (L+1)*p - 1 :=
        (Nat.modEq_iff_dvd' hpos).mp hK.symm
      exact fun hs => Nat.squarefree_iff_prime_squarefree.mp hs r hrp hd

/-- No constant linear bound for squarefree representatives of −1 can
replace the subquadratic estimate: for every L, arbitrarily large prime
moduli have no squarefree representative at most L times the modulus. -/
theorem arbitrarily_large_rep_ratio (L X : ℕ) :
    ∃ p > X, p.Prime ∧ ∀ u : ℕ, Squarefree u → p ∣ u+1 → L*p < u := by
  obtain ⟨M,a,hM,ha,h⟩ := progression L
  obtain ⟨p,hpX,hp,hpa⟩ := Nat.forall_exists_prime_gt_and_modEq X hM.ne' ha
  refine ⟨p,hpX,hp,?_⟩
  intro u hu hd
  obtain ⟨k,hk⟩ := hd
  have hkpos : 0 < k := by by_contra! hz; simp [show k = 0 by omega] at hk
  by_contra! hsmall
  have hkle : k ≤ L := by
    by_contra! hkL
    have hb := Nat.mul_le_mul_right p hkL
    rw [Nat.succ_mul] at hb
    nlinarith [hp.two_le]
  have hu' : k*p-1 = u := by rw [mul_comm, ← hk]; omega
  exact h p hp.one_lt hpa k hkpos hkle (hu' ▸ hu)

end OMA.R_oeis_a359504_R2
