import OMAReductions.R_oeis_a352968_R2

-- Step oeis-a352968.R2.H2 of reduction oeis-a352968.R2.
-- The body below is the ACCEPTED root proof proofs/oeis-a352968.lean vendored verbatim, except: line 1 is the
-- reduction import (the root imported OMAStatements.S_oeis_a352968, which the reduction imports); and its final theorem is renamed (OMA.solution -> oma_root_main_oeis_a352968).
-- The step is derived from the root proof in the tail after it. All credit for the proof goes
-- to its authors. Assembled by @poyih (Claude Code, claude-opus-5-5).

/-!
A352968. The greedy rule using the smaller of the preceding two terms is a permutation.

The initial history, prime and reciprocal-sum lemmas below are adapted from the public
reduction by @i-qedaudit, which credits @perturbedmuffin for the history lemmas.
See https://lefttosolve.com/r/21755 and
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a352968.R2.lean
(Git blob 1ea1cd31e44199e7cbcc2ed36616d3756b83f987, Apache-2.0).
We reuse the unconditional lemmas through missing_reciprocal_bound and the first part
of omissions_density_zero, changing the namespace and line wrapping. The proof below
does not require either of the two remaining hypotheses in that reduction.

If an omitted number has prime factor p, all late controlling minima avoid p. For a
sufficiently large prime q, each occurrence of pq, p²q or p³q must then be controlled
by q itself. A larger controlling multiple kq would give a prime factor r of k. Two
numbers supported on p and r between kq and (k+1)q create incompatible demands on the
order of the sequence. Since q can control at most two positions, the omitted numbers
would have divergent reciprocal sum.
-/

/-! ## History, greedy choice and the reciprocal bound from R2 -/

namespace A352968
open OMA.S_oeis_a352968

-- The index conventions and history identities are from perturbedmuffin's reduction R1.
lemma length_terms (j : ℕ) : (terms j).length = j + 3 := by
  induction j with
  | zero => rfl
  | succ j ih => simp [terms, ih]

lemma rev_terms_succ (j : ℕ) :
    (terms (j + 1)).reverse = (terms j).reverse ++ [next (terms j)] := by
  simp [terms]

lemma stable (k m i : ℕ) (hkm : k ≤ m) (hi : i < k + 3) :
    (terms m).reverse.getD i 0 = (terms k).reverse.getD i 0 := by
  induction m, hkm using Nat.le_induction with
  | base => rfl
  | succ m hkm ih =>
    rw [rev_terms_succ, List.getD_append _ _ _ _ (by simp [length_terms]; omega), ih]

lemma a_eq (k i : ℕ) (hi : 1 ≤ i) (hik : i ≤ k + 3) : a i = (terms k).reverse.getD (i - 1) 0 := by
  unfold a
  rw [if_neg (by omega)]
  rcases le_total i k with h | h
  · exact (stable i k (i - 1) h (by omega)).symm
  · exact stable k i (i - 1) h (by omega)

lemma a_one : a 1 = 1 := by
  rw [a_eq 0 1 le_rfl (by omega)]
  rfl

lemma a_two : a 2 = 2 := by
  rw [a_eq 0 2 (by omega) (by omega)]
  rfl

lemma a_three : a 3 = 3 := by
  rw [a_eq 0 3 (by omega) (by omega)]
  rfl

lemma a_add_four (k : ℕ) : a (k + 4) = next (terms k) := by
  rw [a_eq (k + 1) (k + 4) (by omega) (by omega), rev_terms_succ,
    List.getD_append_right _ _ _ _ (by simp [length_terms])]
  simp [length_terms]

lemma mem_terms (k i : ℕ) (hi : 1 ≤ i) (hik : i ≤ k + 3) : a i ∈ terms k := by
  rw [a_eq k i hi hik, List.getD_eq_getElem _ _ (by simp [length_terms]; omega)]
  exact List.mem_reverse.mp (List.getElem_mem _)

lemma get_pair (n : ℕ) :
    (terms n).getD 0 0=a (n+3) ∧ (terms n).getD 1 0=a (n+2) := by
  cases n with
  | zero => exact ⟨a_three.symm,a_two.symm⟩
  | succ n =>
    constructor
    · exact (a_add_four n).symm
    · cases n with
      | zero => exact a_three.symm
      | succ n => exact (a_add_four n).symm

lemma hist_iff {v n : ℕ} : v ∈ terms n ↔ ∃ i, 1 ≤ i ∧ i ≤ n+3 ∧ a i=v := by
  constructor
  · intro hv
    obtain ⟨t,ht,he⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mpr hv)
    have hb : t < n+3 := by simpa [length_terms] using ht
    refine ⟨t+1,by omega,by omega,?_⟩
    rw [a_eq n (t+1) (by omega) (by omega)]
    exact (List.getD_eq_getElem _ 0 ht).trans he
  · rintro ⟨i,hi,hn,he⟩
    exact he ▸ mem_terms n i hi hn

lemma entry_le_sum {L : List ℕ} {v : ℕ} (h : v ∈ L) : v ≤ L.sum := by
  induction L with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl|h
    · simp
    · exact (ih h).trans (by simp)

lemma select_if {L : List ℕ} {c : ℕ} (h : 1 < c) (he : min (L.getD 1 0) (L.getD 0 0)=c) :
    0 < next L ∧ next L ∉ L ∧ 1 < (next L).gcd c := by
  rw [← he]
  apply Nat.sInf_mem (s := {v : ℕ | 0 < v ∧ v ∉ L ∧ 1 < v.gcd (min (L.getD 1 0) (L.getD 0 0))})
  have hle : L.sum < (L.sum+1)*c := by
    have hmult := Nat.mul_le_mul_left (L.sum+1) (show 1 ≤ c by omega)
    simp only [Nat.mul_one] at hmult
    omega
  refine ⟨(L.sum+1)*c,by omega,fun hh => hle.not_ge (entry_le_sum hh),?_⟩
  rw [he,Nat.gcd_eq_right (dvd_mul_left c _)]
  exact h

lemma good_pairs (n : ℕ) : 1 < a (n+2) ∧ 1 < a (n+3) := by
  induction n with
  | zero => simp [a_two,a_three]
  | succ n ih =>
    refine ⟨ih.2,?_⟩
    have pair := get_pair n
    have hh := select_if (L:=terms n) (lt_min ih.1 ih.2) (by rw [pair.1,pair.2])
    rw [← a_add_four] at hh
    have one := mem_terms n 1 (by decide) (by omega)
    rw [a_one] at one
    have hne : a (n+4) ≠ 1 := fun he => hh.2.1 (he ▸ one)
    change 1 < a (n+4)
    omega

lemma selected (n : ℕ) :
    0 < a (n+4) ∧ a (n+4) ∉ terms n ∧ 1 < (a (n+4)).gcd (min (a (n+2)) (a (n+3))) := by
  obtain ⟨h1,h2⟩ := good_pairs n
  obtain ⟨he1,he2⟩ := get_pair n
  have hb := select_if (L:=terms n) (lt_min h1 h2) (by rw [he1,he2])
  rwa [← a_add_four] at hb

lemma eligible {n v : ℕ} (hv : 0 < v) (hnew : v ∉ terms n)
    (hcop : 1 < v.gcd (min (a (n+2)) (a (n+3)))) : a (n+4) ≤ v := by
  rw [a_add_four]
  apply Nat.sInf_le
  obtain ⟨h1,h2⟩ := get_pair n
  exact ⟨hv,hnew,by simpa only [h1,h2] using hcop⟩

lemma prime_eligible {n p v : ℕ} (hp : p.Prime) (hv : 0 < v) (hnew : v ∉ terms n)
    (hd : p ∣ min (a (n+2)) (a (n+3))) (hpv : p ∣ v) : a (n+4) ≤ v :=
  eligible hv hnew
    (hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hv) (Nat.dvd_gcd hpv hd)))

lemma distinct {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : a i ≠ a j := by
  rcases Nat.lt_or_ge j 4 with h|h
  · interval_cases j <;> interval_cases i <;> simp [a_one,a_two,a_three]
  · obtain ⟨k,rfl⟩ : ∃ k, j=k+4 := ⟨j-4,by omega⟩
    intro he
    exact (selected k).2.1 (he ▸ mem_terms k i hi (by omega))

lemma positive {i : ℕ} (hi : 1 ≤ i) : 0 < a i := by
  by_cases h : 4 ≤ i
  · obtain ⟨k,rfl⟩ : ∃ k, i=k+4 := ⟨i-4,by omega⟩
    exact (selected k).1
  · interval_cases i <;> simp [a_one,a_two,a_three]

lemma escape (m : ℕ) : ∃ N, ∀ n ≥ N, m < a (n+4) := by
  have inj : Function.Injective (fun i => a (i+4)) := by
    intro i j he
    rcases lt_trichotomy i j with h|h|h
    · exact (distinct (by omega) (by omega) he).elim
    · exact h
    · exact (distinct (by omega) (by omega) he.symm).elim
  exact Filter.eventually_atTop.mp (inj.nat_tendsto_atTop.eventually (Filter.eventually_gt_atTop m))

/-- A linearly bounded sequence of distinct integers cannot eventually avoid
every fixed modulus coprime to F. The proof uses disjoint integer dilates. -/
lemma dilation_packing {c : ℕ → ℕ} {C F : ℕ} (hf : 0 < F)
    (inj : Function.Injective c) (bound : ∀ i, c i ≤ C*(i+1))
    (avoid : ∀ L, 0 < L → F.Coprime L → ∃ N, ∀ j ≥ N, (c j).Coprime L) : False := by
  classical
  let A := 4*F*C
  let K := A+2
  let d := fun z : ℕ => z*F+1
  let L := (Finset.range (2^K)).prod d
  have dpos (z : ℕ) : 0 < d z := Nat.succ_pos _
  have hL : 0 < L := Finset.prod_pos (fun z _ => dpos z)
  have hcop : F.Coprime L := Nat.Coprime.prod_right (fun i _ =>
    (Nat.coprime_mul_right_add_right F 1 i).mpr (Nat.coprime_one_right _))
  obtain ⟨N,hN⟩ := avoid L hL hcop
  let M := 2^K*(N+1)
  have mpos : 0 < M := Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) (Nat.succ_pos _)
  let scale := fun h t : ℕ => 2^h + t % (2^h)
  have near (h t : ℕ) : 2^h ≤ scale h t ∧ scale h t < 2^(h+1) := by
    have hh := Nat.mod_lt t (Nat.pow_pos (by decide : 0 < 2) (n:=h))
    dsimp [scale]
    rw [pow_succ]
    omega
  have divL {h : ℕ} (hk : h < K) (t : ℕ) : d (scale h t) ∣ L :=
    Finset.dvd_prod_of_mem d (Finset.mem_range.mpr
      ((near h t).2.trans_le (Nat.pow_le_pow_right (by decide) (show h+1 ≤ K by omega))))
  let code := fun h t : ℕ => c (N + t/2^h) * d (scale h t)
  have upper {h t : ℕ} (hk : h < K) (ht : t < M) : code h t ≤ A*M := by
    let z := 2^h
    have zp : 0 < z := Nat.pow_pos (by decide : 0 < 2)
    have hz : z ≤ 2^K := Nat.pow_le_pow_right (by decide) hk.le
    have ens : z*(N+1) ≤ M := Nat.mul_le_mul_right (N+1) hz
    have rest : z*(t/z) ≤ t := Nat.mul_div_le _ _
    have hs : z*(N + t/z + 1) ≤ 2*M := by nlinarith only [ens,rest,ht]
    have hnear := (near h t).2
    rw [pow_succ] at hnear
    have small : scale h t + 1 ≤ 2*z := by dsimp [z]; omega
    have hb : d (scale h t) ≤ 2*F*z := by
      have := Nat.mul_le_mul_right F small
      dsimp only [d]
      nlinarith only [this,hf]
    have hh := Nat.mul_le_mul (bound (N+t/z)) hb
    change c (N+t/z)*d (scale h t) ≤ (4*F*C)*M
    nlinarith only [hh,Nat.mul_le_mul_left (2*F*C) hs]
  have unique {h k t s : ℕ} (hh : h < K) (hk : k < K)
      (eq : code h t=code k s) : h=k ∧ t=s := by
    have gcd_eq := congrArg (fun x : ℕ => x.gcd L) eq
    change (c (N+t/2^h)*d (scale h t)).gcd L=(c (N+s/2^k)*d (scale k s)).gcd L at gcd_eq
    rw [Nat.gcd_mul_of_coprime_of_dvd (hN _ (Nat.le_add_right _ _)) (divL hh t),
      Nat.gcd_mul_of_coprime_of_dvd (hN _ (Nat.le_add_right _ _)) (divL hk s)] at gcd_eq
    have scaled : scale h t=scale k s := by
      apply Nat.eq_of_mul_eq_mul_right hf
      exact Nat.add_right_cancel gcd_eq
    have same : h=k := by
      rcases lt_trichotomy h k with hlt|h0|hlt
      · have hb := Nat.pow_le_pow_right (by decide : 0 < 2) (show h+1 ≤ k by omega)
        exact False.elim (((near h t).2.trans_le (hb.trans (near k s).1)).ne scaled)
      · exact h0
      · have hb := Nat.pow_le_pow_right (by decide : 0 < 2) (show k+1 ≤ h by omega)
        exact False.elim (((near k s).2.trans_le (hb.trans (near h t).1)).ne scaled.symm)
    subst k
    have modulo : t % 2^h = s % 2^h := Nat.add_left_cancel scaled
    change c (N+t/2^h)*d (scale h t)=c (N+s/2^h)*d (scale h s) at eq
    rw [scaled] at eq
    have quotient := Nat.add_left_cancel (inj (Nat.eq_of_mul_eq_mul_right (dpos _) eq))
    exact ⟨rfl,by simpa only [← modulo,← quotient,Nat.mod_add_div] using
      (Nat.mod_add_div s (2^h)).symm.symm⟩
  let f : Fin K × Fin M → Fin (A*M+1) := fun v => ⟨code v.1.val v.2.val,by
    have := upper v.1.isLt v.2.isLt
    omega⟩
  have finj : Function.Injective f := by
    intro v w he
    obtain ⟨h,t⟩ := unique v.1.isLt w.1.isLt (congrArg Fin.val he)
    exact Prod.ext (Fin.ext h) (Fin.ext t)
  have hc := Fintype.card_le_of_injective f finj
  simp only [Fintype.card_prod,Fintype.card_fin] at hc
  change (A+2)*M ≤ A*M+1 at hc
  nlinarith only [hc,mpos]

lemma controlling_prime (n : ℕ) :
    ∃ p, p.Prime ∧ p ∣ min (a (n+2)) (a (n+3)) ∧ p ∣ a (n+4) ∧
      ∃ i, 1 ≤ i ∧ i ≤ n+4 ∧ a i=p := by
  have share := (selected n).2.2
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd share.ne'
  have hctrl := hd.trans (Nat.gcd_dvd_right _ _)
  have hval := hd.trans (Nat.gcd_dvd_left _ _)
  refine ⟨p,hp,hctrl,hval,?_⟩
  by_cases used : p ∈ terms n
  · obtain ⟨i,hi,hb,he⟩ := hist_iff.mp used
    exact ⟨i,hi,by omega,he⟩
  · exact ⟨n+4,by omega,le_rfl,le_antisymm (prime_eligible hp hp.pos used hctrl dvd_rfl)
      (Nat.le_of_dvd (selected n).1 hval)⟩

lemma some_multiple_free (n p : ℕ) (hp : 0 < p) :
    ∃ d, 1 ≤ d ∧ d ≤ n+4 ∧ p*d ∉ terms n := by
  by_contra! h
  have sub : (Finset.Icc 1 (n+4)).image (fun i => p*i) ⊆ (terms n).toFinset := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact List.mem_toFinset.mpr (h i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2)
  have hc := (Finset.card_le_card sub).trans (List.toFinset_card_le _)
  rw [Finset.card_image_of_injective _ (fun _ _ he ↦ Nat.eq_of_mul_eq_mul_left hp he),
    length_terms] at hc
  simp at hc

lemma step_bound {B : ℕ} (bound : ∀ i, 1 ≤ i → (a i).Prime → a i ≤ B) (n : ℕ) :
    a (n+4) ≤ B*(n+4) := by
  obtain ⟨p,hp,hctrl,_,i,hi,_,hei⟩ := controlling_prime n
  obtain ⟨d,hd,hd',hfree⟩ := some_multiple_free n p hp.pos
  have hpb : p ≤ B := hei ▸ bound i hi (hei ▸ hp)
  exact (prime_eligible hp (Nat.mul_pos hp.pos hd) hfree hctrl (dvd_mul_right p d)).trans
    (Nat.mul_le_mul hpb hd')

lemma different_pairs {i j : ℕ} (h : i < j) :
    min (a (2*i+4)) (a (2*i+5)) ≠ min (a (2*j+4)) (a (2*j+5)) := by
  have left := min_choice (a (2*i+4)) (a (2*i+5))
  have right := min_choice (a (2*j+4)) (a (2*j+5))
  rcases left with hl|hl <;> rcases right with hr|hr <;>
    rw [hl,hr] <;> apply distinct <;> omega

lemma prime_bound_avoids {B : ℕ} (bound : ∀ i, 1 ≤ i → (a i).Prime → a i ≤ B)
    {L : ℕ} (hL : 0 < L) (cop : B.factorial.Coprime L) :
    ∃ N, ∀ j ≥ N, (min (a (2*j+4)) (a (2*j+5))).Coprime L := by
  obtain ⟨N,hN⟩ := escape L
  refine ⟨N,fun j hj => ?_⟩
  apply Nat.coprime_of_dvd
  intro p hp hctrl hdiv
  have high : B < p := by
    by_contra! h
    have hd := Nat.dvd_gcd (Nat.dvd_factorial hp.pos h) hdiv
    rw [cop.gcd_eq_one] at hd
    exact hp.not_dvd_one hd
  have free : p ∉ terms (2*j+2) := by
    intro hx
    obtain ⟨i,hi,_,he⟩ := hist_iff.mp hx
    exact high.not_ge (he ▸ bound i hi (he ▸ hp))
  have hnext := prime_eligible (n:=2*j+2) hp hp.pos free hctrl dvd_rfl
  exact (hN (2*j+2) (by omega)).not_ge (hnext.trans (Nat.le_of_dvd hL hdiv))

/-- Prime-valued terms are unbounded. -/
lemma unbounded_prime (B : ℕ) : ∃ i, 1 ≤ i ∧ (a i).Prime ∧ B < a i := by
  by_contra! h
  let c := fun j => min (a (2*j+4)) (a (2*j+5))
  have inj : Function.Injective c := by
    intro i j he
    rcases lt_trichotomy i j with hij|hij|hij
    · exact (different_pairs hij he).elim
    · exact hij
    · exact (different_pairs hij he.symm).elim
  apply dilation_packing (c:=c) (F:=B.factorial) (C:=4*(B+1)) (Nat.factorial_pos B) inj
  · intro j
    exact (min_le_left _ _).trans ((step_bound h (2*j)).trans (by nlinarith))
  · intro L hL cop
    exact prime_bound_avoids h hL cop

lemma step_prime_controller {n p : ℕ} (hp : p.Prime)
    (hctrl : min (a (n+2)) (a (n+3))=p) : p ∣ a (n+4) := by
  obtain ⟨q,hq,hd,hval,_⟩ := controlling_prime n
  rw [hctrl] at hd
  have he := (Nat.dvd_prime hp).mp hd
  rcases he with he|he
  · exact (hq.ne_one he).elim
  · exact he ▸ hval

lemma prime_step_drops {n p : ℕ} (he : a (n+4)=p) (hp : p.Prime) :
    p < min (a (n+2)) (a (n+3)) := by
  obtain ⟨q,hq,hd,hval,_⟩ := controlling_prime n
  rw [he] at hval
  obtain hbad|hqp := (Nat.dvd_prime hp).mp hval
  · exact (hq.ne_one hbad).elim
  subst q
  have pos := (lt_min (good_pairs n).1 (good_pairs n).2)
  apply lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd)
  intro eq
  rcases min_choice (a (n+2)) (a (n+3)) with h|h
  · exact distinct (i:=n+2) (j:=n+4) (by omega) (by omega) (h.symm.trans (eq.symm.trans he.symm))
  · exact distinct (i:=n+3) (j:=n+4) (by omega) (by omega) (h.symm.trans (eq.symm.trans he.symm))

/-- Every permanently missing positive number is coprime to all sufficiently late minima. -/
lemma omitted_coprime {m : ℕ} (hm : 0 < m) (miss : ∀ n, m ∉ terms n) :
    ∃ N, ∀ n ≥ N, (min (a (n+2)) (a (n+3))).Coprime m := by
  obtain ⟨N,hN⟩ := escape m
  refine ⟨N,fun n hn => Nat.coprime_of_dvd (fun p hp hd hmdiv => ?_)⟩
  exact (hN n hn).not_ge (prime_eligible hp hm (miss n) hd hmdiv)

/-- An even controller occurs beyond every proposed cutoff. -/
lemma late_even_control (N : ℕ) : ∃ n ≥ N, 2 ∣ min (a (n+2)) (a (n+3)) := by
  by_contra! odd
  obtain ⟨i,hi,hp,hlarge⟩ := unbounded_prime ((terms (N+3)).sum+2)
  let p := a i
  have hist (j : ℕ) (hj : 1 ≤ j) (hb : j ≤ N+6) : a j < p := by
    have he := entry_le_sum (mem_terms (N+3) j hj (by omega))
    dsimp [p]; omega
  have ilate : N+6 < i := by
    by_contra! hh
    exact (hist i hi hh).false
  obtain ⟨d,hd⟩ : ∃ d, i=d+4 := ⟨i-4,by omega⟩
  have he : a (d+4)=p := congrArg a hd.symm
  have pp : p.Prime := hp
  have pp0 := pp.pos
  have free : 2*p ∉ terms d := by
    intro hh
    obtain ⟨j,hj,hb,hjval⟩ := hist_iff.mp hh
    have jlate : N+6 < j := by
      by_contra! hx
      have := hist j hj hx
      omega
    obtain ⟨k,rfl⟩ : ∃ k, j=k+4 := ⟨j-4,by omega⟩
    obtain ⟨q,hq,hctrl,hval,u,hu,huk,hue⟩ := controlling_prime k
    rw [hjval] at hval
    rcases hq.dvd_mul.mp hval with htwo|hprime
    · rcases (Nat.dvd_prime Nat.prime_two).mp htwo with hbad|hgood
      · exact hq.ne_one hbad
      · exact odd k (by omega) (hgood ▸ hctrl)
    · rcases (Nat.dvd_prime pp).mp hprime with hbad|hgood
      · exact hq.ne_one hbad
      · exact distinct hu (show u < i by omega) (hue.trans hgood)
  have drop := prime_step_drops he pp
  have drop' := drop.trans_le (min_le_right _ _)
  have ctrl₁ : min (a ((d+1)+2)) (a ((d+1)+3))=p := by
    change min (a (d+3)) (a (d+4))=p
    rw [he,min_eq_right drop'.le]
  have free₁ : 2*p ∉ terms (d+1) := by
    change 2*p ∉ next (terms d) :: terms d
    rw [← a_add_four,he]
    simpa [show 2*p ≠ p by omega] using free
  have upper := prime_eligible (n:=d+1) pp (show 0 < 2*p by omega) free₁
    (ctrl₁ ▸ dvd_rfl) (dvd_mul_left p 2)
  have div₁ := step_prime_controller pp ctrl₁
  obtain ⟨k,hk⟩ := div₁
  have val₁ : a (d+5)=2*p := by
    have diff := distinct (i:=d+4) (j:=d+5) (by omega) (by omega)
    rw [he] at diff
    have pos := (selected (d+1)).1
    change a (d+5)=p*k at hk
    change a (d+5) ≤ 2*p at upper
    change 0 < a (d+5) at pos
    have htwo : 2 ≤ k := by
      by_contra! ht
      interval_cases k <;> simp_all
    exact le_antisymm upper (by rw [hk]; have := Nat.mul_le_mul_left p htwo; omega)
  have ctrl₂ : min (a ((d+2)+2)) (a ((d+2)+3))=p := by
    change min (a (d+4)) (a (d+5))=p
    rw [he,val₁,min_eq_left (by omega)]
  obtain ⟨t,ht⟩ := step_prime_controller pp ctrl₂
  change a (d+6)=p*t at ht
  have pos := (selected (d+2)).1
  change 0 < a (d+6) at pos
  have d₁ := distinct (i:=d+4) (j:=d+6) (by omega) (by omega)
  have d₂ := distinct (i:=d+5) (j:=d+6) (by omega) (by omega)
  rw [he] at d₁
  rw [val₁] at d₂
  have hthree : 3 ≤ t := by
    by_contra! hb
    interval_cases t <;> simp_all [mul_comm]
  have bigger : 2*p ≤ a (d+6) := by
    rw [ht]
    have := Nat.mul_le_mul_left p (show 2 ≤ t by omega)
    omega
  apply odd (d+3) (by omega)
  change 2 ∣ min (a (d+5)) (a (d+6))
  rw [val₁,min_eq_left bigger]
  exact dvd_mul_right _ _

lemma evens_covered {m : ℕ} (hm : 0 < m) (hm2 : 2 ∣ m) : ∃ i, 1 ≤ i ∧ a i=m := by
  by_contra! miss
  have absent (n) : m ∉ terms n := by
    intro hx
    obtain ⟨i,hi,_,he⟩ := hist_iff.mp hx
    exact miss i hi he
  obtain ⟨N,hN⟩ := omitted_coprime hm absent
  obtain ⟨n,hn,hd⟩ := late_even_control N
  have h := Nat.dvd_gcd hd hm2
  rw [(hN n hn).gcd_eq_one] at h
  exact Nat.prime_two.not_dvd_one h

lemma equal_index {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (he : a i=a j) : i=j := by
  rcases lt_trichotomy i j with h|h|h
  · exact (distinct hi h he).elim
  · exact h
  · exact (distinct hj h he.symm).elim

/-- Use the pair starting at each even term. A bit specifies which member was the minimum. -/
lemma even_minima (D : Finset ℕ) (pos : ∀ d ∈ D, 0 < d)
    (miss : ∀ d ∈ D, ∀ n, d ∉ terms n) :
    ∃ (c : ℕ → ℕ) (s : ℕ → Bool) (N : ℕ),
      Function.Injective (fun k => (c k,s k)) ∧ (∀ k, c k ≤ 2*(k+1)) ∧
      ∀ k ≥ N, (c k).Coprime (D.prod id) := by
  classical
  have cover (k : ℕ) := evens_covered (m:=2*(k+1)) (by omega) (dvd_mul_right _ _)
  choose i hi he using cover
  let s := fun k => decide (a (i k) ≤ a (i k+1))
  let c := fun k => min (a (i k)) (a (i k+1))
  let v := fun k => i k + (if s k then 0 else 1)
  have val (k) : a (v k)=c k := by
    by_cases hh : a (i k) ≤ a (i k+1)
    · simp [v,s,c,hh]
    · simp [v,s,c,hh,min_eq_right (le_of_not_ge hh)]
  have iv (k) : 1 ≤ v k := (hi k).trans (Nat.le_add_right _ _)
  have hfor (d : ℕ) (hd : d ∈ D) := omitted_coprime (pos d hd) (miss d hd)
  have all : ∃ n₀, ∀ n ≥ n₀, (min (a (n+2)) (a (n+3))).Coprime (D.prod id) := by
    choose! e h using hfor
    refine ⟨D.sup e,fun n hn => Nat.Coprime.prod_right (fun d hd => ?_)⟩
    exact h d hd n ((Finset.le_sup hd).trans hn)
  obtain ⟨n₀,h₀⟩ := all
  refine ⟨c,s,(terms n₀).sum+1,?_,fun k => (min_le_left _ _).trans_eq (he k),?_⟩
  · intro j k hpair
    have hv := equal_index (iv j) (iv k)
      ((val j).trans ((congrArg Prod.fst hpair).trans (val k).symm))
    have hs : s j=s k := congrArg Prod.snd hpair
    change i j + (if s j then 0 else 1) = i k + (if s k then 0 else 1) at hv
    rw [hs] at hv
    have hh := congrArg a (Nat.add_right_cancel hv)
    rw [he,he] at hh
    omega
  · intro k hk
    have late : n₀+2 ≤ i k := by
      by_contra! hb
      have hle := entry_le_sum (mem_terms n₀ (i k) (hi k) (by omega))
      rw [he] at hle
      omega
    obtain ⟨n,hn,hni⟩ : ∃ n ≥ n₀, i k=n+2 := ⟨i k-2,by omega,by omega⟩
    simpa only [c,hni] using h₀ n hn

/-- If encoded minima below 2k eventually avoid every divisor in D, distinct
dilates give a uniform bound on the harmonic mass of D. -/
lemma reciprocal_packing (D : Finset ℕ) (pos : ∀ d ∈ D, 0 < d)
    (c : ℕ → ℕ) (s : ℕ → Bool) (N : ℕ) (inj : Function.Injective (fun k => (c k,s k)))
    (bound : ∀ k, c k ≤ 2*(k+1)) (avoid : ∀ k ≥ N, (c k).Coprime (D.prod id)) :
    ∑ d ∈ D, (1 : ℝ)/d ≤ 4 := by
  classical
  let L := D.prod id
  have hL : 0 < L := Finset.prod_pos (fun d hd => pos d hd)
  have hdvd {d : ℕ} (hd : d ∈ D) : d ∣ L := Finset.dvd_prod_of_mem id hd
  have scaled : (∑ d ∈ D, L/d) ≤ 4*L := by
    let T := 4*N*L+3
    let f := fun d j : ℕ => (c (N+j)*d,s (N+j))
    let block := fun d : ℕ => (Finset.range (T*(L/d))).image (f d)
    have injd {d : ℕ} (hd : d ∈ D) : Function.Injective (f d) := by
      intro a b he
      have hfst : c (N+a)=c (N+b) := Nat.eq_of_mul_eq_mul_right (pos d hd) (congrArg Prod.fst he)
      have hsnd : s (N+a)=s (N+b) := congrArg Prod.snd he
      exact Nat.add_left_cancel (inj (Prod.ext hfst hsnd))
    have recover {d : ℕ} (hd : d ∈ D) (j : ℕ) : ((f d j).1).gcd L=d :=
      Nat.gcd_mul_of_coprime_of_dvd (avoid (N+j) (Nat.le_add_right _ _)) (hdvd hd)
    have disj : (D : Set ℕ).PairwiseDisjoint block := by
      intro d hd e he hne
      apply Finset.disjoint_left.mpr
      intro x hx hy
      obtain ⟨j,_,hx⟩ := Finset.mem_image.mp hx
      obtain ⟨k,_,hy⟩ := Finset.mem_image.mp hy
      exact hne ((recover hd j).symm.trans
        ((congrArg (fun p : ℕ × Bool ↦ p.1.gcd L) (hx.trans hy.symm)).trans (recover he k)))
    let box := Finset.range (2*(N*L + T*L)+1) ×ˢ (Finset.univ : Finset Bool)
    have sub : D.biUnion block ⊆ box := by
      apply Finset.biUnion_subset.mpr
      intro d hd x hx
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
      refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_,Finset.mem_univ _⟩
      have hj' := Finset.mem_range.mp hj
      have h1 := Nat.mul_le_mul_right d (bound (N+j))
      have h2 := Nat.mul_le_mul_right d (show j+1 ≤ T*(L/d) by omega)
      have h3 := Nat.mul_le_mul_left N (Nat.le_of_dvd hL (hdvd hd))
      have h4 : T*(L/d)*d=T*L := by rw [Nat.mul_assoc,Nat.div_mul_cancel (hdvd hd)]
      change c (N+j)*d < 2*(N*L+T*L)+1
      nlinarith only [h1,h2,h3,h4]
    have hc := Finset.card_le_card sub
    rw [Finset.card_biUnion disj] at hc
    have block_card {d : ℕ} (hd : d ∈ D) : (block d).card = T*(L/d) := by
      simp only [block,Finset.card_image_of_injective _ (injd hd),Finset.card_range]
    simp only [box,Finset.card_product,Finset.card_range,Finset.card_univ,Fintype.card_bool] at hc
    rw [Finset.sum_congr rfl (fun d hd => block_card hd),← Finset.mul_sum] at hc
    by_contra! gt
    have hh := Nat.mul_le_mul_left T (show 4*L+1 ≤ ∑ d ∈ D, L/d by omega)
    dsimp only [T] at hh hc
    nlinarith only [hh,hc]
  have cast_bound : (∑ d ∈ D, ((L/d : ℕ) : ℝ)) ≤ 4*(L:ℝ) := by exact_mod_cast scaled
  have hmul : (L:ℝ) * (∑ d ∈ D, (1 : ℝ)/d) = ∑ d ∈ D, ((L/d : ℕ) : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    rw [Nat.cast_div (hdvd hd) (by exact_mod_cast (pos d hd).ne')]
    ring
  have hp : (0 : ℝ) < L := by exact_mod_cast hL
  nlinarith only [hmul,cast_bound,hp]

/-- Any finite collection of missing positive integers has reciprocal sum at most four. -/
lemma missing_reciprocal_bound (D : Finset ℕ) (pos : ∀ d ∈ D, 0 < d)
    (miss : ∀ d ∈ D, ∀ i, 1 ≤ i → a i ≠ d) : ∑ d ∈ D, (1 : ℝ)/d ≤ 4 := by
  have absent (d : ℕ) (hd : d ∈ D) (n : ℕ) : d ∉ terms n := by
    intro hx
    obtain ⟨i,hi,_,he⟩ := hist_iff.mp hx
    exact miss d hd i hi he
  obtain ⟨c,s,N,inj,bound,avoid⟩ := even_minima D pos absent
  exact reciprocal_packing D pos c s N inj bound avoid

end A352968

/-! ## Short intervals and two prescribed prime factors -/

namespace A352968
open Finset Filter
open OMA.S_oeis_a352968
open scoped Classical

def Supported (p r x : ℕ) := ∀ t : ℕ, t.Prime → t ∣ x → t = p ∨ t = r

variable {p r K x y k : ℕ}

lemma Supported.mul (hx : Supported p r x) (hy : Supported p r y) : Supported p r (x*y) := by
  intro t ht hd
  exact (ht.dvd_mul.mp hd).elim (hx t ht) (hy t ht)

lemma Supported.pow (hx : Supported p r x) (i : ℕ) : Supported p r (x^i) := by
  intro t ht hd
  exact hx t ht (ht.dvd_of_dvd_pow hd)

lemma supp_left (hp : p.Prime) : Supported p r p := by
  intro t ht hd
  exact Or.inl ((Nat.dvd_prime hp).mp hd |>.resolve_left ht.ne_one)

lemma supp_right (hr : r.Prime) : Supported p r r := by
  intro t ht hd
  exact Or.inr ((Nat.dvd_prime hr).mp hd |>.resolve_left ht.ne_one)

/-- Two products supported on p and r with ratio strictly between 1 and 1 + 1/K. -/
lemma close_ratio (hp : p.Prime) (hr : r.Prime) (hne : p ≠ r) (hk : 0 < K) :
    ∃ M N : ℕ, 0 < N ∧ N < M ∧ K*M < (K+1)*N ∧ Supported p r M ∧ Supported p r N := by
  let B := fun i : ℕ ↦ r ^ Nat.log r (p^i)
  let f := fun i : ℕ ↦ K * p^i / B i
  have hp0 := hp.pos
  have hr0 := hr.pos
  have hpos (i) : 0 < B i := pow_pos hr0 _
  have hle (i) : B i ≤ p^i := Nat.pow_log_le_self _ (by positivity)
  have hlt (i) : p^i < r * B i := by
    unfold B
    rw [← pow_succ']
    exact Nat.lt_pow_succ_log_self hr.one_lt _
  have hf (i) : f i < K * r := by
    rw [show f i = K * p^i / B i from rfl, Nat.div_lt_iff_lt_mul (hpos i), mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left (hlt i) hk
  have hcard : (range (K*r)).card < (range (K*r+1)).card := by simp
  obtain ⟨i,_,j,_,hij,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hcard
    (f := f) (fun i _ ↦ mem_range.mpr (hf i))
  have hcop := (Nat.coprime_primes hp hr).mpr hne
  have separated (u v : ℕ) (heq : p^u * B v = p^v * B u) : u ≤ v := by
    apply (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp
    have hc : (p^u).Coprime (B u) := (hcop.pow_left u).pow_right _
    exact hc.dvd_of_dvd_mul_right (heq ▸ dvd_mul_right (p^u) (B v))
  have hne' : p^i * B j ≠ p^j * B i :=
    fun h ↦ hij (le_antisymm (separated i j h) (separated j i h.symm))
  have near (u v : ℕ) (h : f u = f v) :
      K*(p^u * B v) < (K+1)*(p^v * B u) := by
    have h1 : K*p^u < B u * (f u + 1) := Nat.lt_mul_div_succ _ (hpos u)
    have h2 : B v * f v ≤ K*p^v := Nat.mul_div_le _ _
    rw [h] at h1
    linarith only [Nat.mul_lt_mul_of_pos_right h1 (hpos v),
      Nat.mul_le_mul_left (B u) h2,Nat.mul_le_mul_left (B u) (hle v)]
  have hs (u v : ℕ) : Supported p r (p^u * B v) :=
    ((supp_left hp).pow u).mul ((supp_right hr).pow _)
  rcases lt_or_gt_of_ne hne' with h | h
  · exact ⟨_,_,Nat.mul_pos (pow_pos hp0 i) (hpos j),h,near j i he.symm,hs _ _,hs _ _⟩
  · exact ⟨_,_,Nat.mul_pos (pow_pos hp0 j) (hpos i),h,near i j he,hs _ _,hs _ _⟩

/-- Every sufficiently large multiplicative interval contains a supported multiple of r. -/
lemma supported_near (hp : p.Prime) (hr : r.Prime) (hne : p ≠ r) (hk : 0 < K) :
    ∀ᶠ X : ℕ in atTop, ∃ y : ℕ, X < y ∧ K*y < (K+1)*X ∧ r ∣ y ∧ Supported p r y := by
  obtain ⟨M,N,hN,hMN,hclose,hM',hN'⟩ := close_ratio hp hr hne hk
  have hratio : 1 < (M:ℝ)/N :=
    (one_lt_div (by positivity : (0:ℝ) < N)).mpr (by exact_mod_cast hMN)
  obtain ⟨L,hL⟩ := pow_unbounded_of_one_lt (p:ℝ) hratio
  rw [div_pow,lt_div_iff₀ (by positivity)] at hL
  have hL' : p*N^L < M^L := by exact_mod_cast hL
  have hp0 := hp.pos
  have hr0 := hr.pos
  have hM := hN.trans hMN
  let U := r*N^L
  have hU : 0 < U := by unfold U; positivity
  filter_upwards [eventually_ge_atTop U] with X hX
  let d := Nat.log p (X/U)
  have hd : p^d ≤ X/U := Nat.pow_log_le_self _ (Nat.div_pos hX hU).ne'
  have hd' : X/U < p^(d+1) := Nat.lt_pow_succ_log_self hp.one_lt _
  let B := fun i : ℕ ↦ r * (p^d * M^i * N^(L-i))
  have h0 : B 0 ≤ X := by
    have h := (Nat.le_div_iff_mul_le hU).mp hd
    unfold U at h
    simp only [B, pow_zero, mul_one,Nat.sub_zero]
    linarith only [h]
  have hend : X < B L := by
    have h := (Nat.div_lt_iff_lt_mul hU).mp hd'
    unfold U at h
    rw [pow_succ] at h
    simp only [B,Nat.sub_self,pow_zero,mul_one]
    linarith only [h, Nat.mul_lt_mul_of_pos_left hL' (show 0 < r*p^d by positivity)]
  have hex : ∃ i, X < B i := ⟨L,hend⟩
  let i := Nat.find hex
  have hi : X < B i := Nat.find_spec hex
  have hiL : i ≤ L := Nat.find_min' hex hend
  have hi0 : 0 < i := Nat.pos_of_ne_zero (fun h ↦ by rw [h] at hi; omega)
  have hprev : B (i-1) ≤ X := le_of_not_gt (Nat.find_min hex (show i-1 < i by omega))
  have he : N * B i = M * B (i-1) := by
    unfold B
    rw [show L-(i-1) = (L-i)+1 by omega,pow_succ N]
    nth_rw 1 [show i = i-1+1 by omega]
    rw [pow_succ M]
    ring
  refine ⟨B i,hi,?_,dvd_mul_right _ _,(supp_right hr).mul
    ((((supp_left hp).pow d).mul (hM'.pow i)).mul (hN'.pow _))⟩
  apply Nat.lt_of_mul_lt_mul_left (a := N)
  have hprevpos : 0 < B (i-1) := by unfold B; positivity
  linarith only [Nat.mul_lt_mul_of_pos_right hclose hprevpos, Nat.mul_le_mul_left ((K+1)*N) hprev,
    congrArg (fun z ↦ K*z) he]

lemma supported_pair (hp : p.Prime) (hr : r.Prime) (hne : p ≠ r) (hk : 0 < k) :
    ∀ᶠ q : ℕ in atTop, ∃ y z : ℕ, k*q < y ∧ y < z ∧ z < (k+1)*q ∧
      r ∣ y ∧ r ∣ z ∧ Supported p r y ∧ Supported p r z := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp (supported_near hp hr hne (show 0 < 4*k by positivity))
  filter_upwards [eventually_ge_atTop B,eventually_gt_atTop 0] with q hq hq0
  have hq' := hq.trans (Nat.le_mul_of_pos_left q hk)
  obtain ⟨y,hy,hy',hyr,hys⟩ := hB _ hq'
  obtain ⟨z,hz,hz',hzr,hzs⟩ := hB y (hq'.trans hy.le)
  refine ⟨y,z,hy,hz,?_,hyr,hzr,hys,hzs⟩
  apply Nat.lt_of_mul_lt_mul_left (a := (4*k)^2)
  have h : (4*k+1)^2*(k*q) < (4*k)^2*((k+1)*q) := by
    have h' : (4*k+1)^2*k < (4*k)^2*(k+1) := by nlinarith
    rw [← mul_assoc, ← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right h' hq0
  linarith only [h,Nat.mul_lt_mul_of_pos_left hy' (show 0 < 4*k+1 by positivity),
    Nat.mul_lt_mul_of_pos_left hz' (show 0 < 4*k by positivity)]

end A352968

/-! ## Two required candidates competing for one position -/

namespace A352968
open Finset Filter
open OMA.S_oeis_a352968

noncomputable abbrev ctrl (n : ℕ) := min (a (n+2)) (a (n+3))

def Appears (x : ℕ) := ∃ i, 1 ≤ i ∧ a i = x

def Gap (p k q : ℕ) := ∃ r y z : ℕ, r.Prime ∧ r ∣ k ∧ k*q < y ∧ y < z ∧
  z < (k+1)*q ∧ r ∣ y ∧ r ∣ z ∧ Supported p r y ∧ Supported p r z

variable {N n p q r k j x y : ℕ}

lemma uniform_gaps (hp : p.Prime) :
    ∀ᶠ q in atTop, ∀ k ∈ range (p^3), 1 < k → ¬p ∣ k → Gap p k q := by
  apply (Finset.eventually_all _).mpr
  intro k _
  by_cases h : 1 < k ∧ ¬p ∣ k
  · obtain ⟨r,hr,hrk⟩ := Nat.exists_prime_and_dvd h.1.ne'
    have hne : p ≠ r := fun he ↦ h.2 (he ▸ hrk)
    filter_upwards [supported_pair hp hr hne (Nat.zero_lt_of_lt h.1)] with q hq
    obtain ⟨y,z,hyz⟩ := hq
    exact fun _ _ ↦ ⟨r,y,z,hr,hrk,hyz⟩
  · exact Eventually.of_forall (fun _ hk hpk ↦ (h ⟨hk,hpk⟩).elim)

lemma appears_late (hx : (terms N).sum < x) (h : Appears x) :
    ∃ d ≥ N, a (d+4) = x := by
  obtain ⟨i,hi,he⟩ := h
  have hi' : N+3 < i := by
    by_contra! hle
    exact hx.not_ge (entry_le_sum (hist_iff.mpr ⟨i,hi,hle,he⟩))
  exact ⟨i-4,by omega,by rwa [show i-4+4 = i by omega]⟩

lemma ctrl_pos (n : ℕ) : 0 < ctrl n :=
  Nat.zero_lt_of_lt (lt_min (good_pairs n).1 (good_pairs n).2)

lemma ctrl_location (n : ℕ) :
    ∃ i, n+2 ≤ i ∧ i ≤ n+3 ∧ a i = ctrl n := by
  rcases min_choice (a (n+2)) (a (n+3)) with h | h
  · exact ⟨n+2,le_rfl,by omega,h.symm⟩
  · exact ⟨n+3,by omega,le_rfl,h.symm⟩

lemma supported_ctrl (hs : Supported p r (a (n+4))) (havoid : ¬p ∣ ctrl n) :
    r ∣ ctrl n := by
  obtain ⟨t,ht,hd,hv,_⟩ := controlling_prime n
  rcases hs t ht hv with h | h
  · exact (havoid (h ▸ hd)).elim
  · exact h ▸ hd

/-- A candidate supported on p and r, larger than the controlling minimum but smaller
than the selected term, must occur in the single slot just before that term. -/
lemma forced_slot (havoid : ∀ d ≥ N, ¬p ∣ ctrl d) (hr : r.Prime) (hd : r ∣ ctrl n)
    (hlarge : (terms N).sum < y) (hlo : ctrl n < y) (hhi : y < a (n+4))
    (hy : r ∣ y) (hs : Supported p r y) : a (n+3) = y := by
  have hmem : y ∈ terms n := by
    by_contra hnew
    exact hhi.not_ge (prime_eligible hr (Nat.zero_lt_of_lt hlo) hnew hd hy)
  obtain ⟨i,hi,hib,he⟩ := hist_iff.mp hmem
  obtain ⟨d,hdN,hd'⟩ := appears_late hlarge ⟨i,hi,he⟩
  have hei : i = d+4 := equal_index hi (by omega) (he.trans hd'.symm)
  have hrd : r ∣ ctrl d := supported_ctrl (p := p) (hd'.symm ▸ hs) (havoid d hdN)
  by_cases hil : i ≤ n+2
  · have hunused : ctrl n ∉ terms d := by
      intro hused
      obtain ⟨u,hu,hub,heu⟩ := hist_iff.mp hused
      obtain ⟨v,hvl,_,hev⟩ := ctrl_location n
      exact distinct hu (show u < v by omega) (heu.trans hev.symm)
    have hle := prime_eligible hr (ctrl_pos n) hunused hrd hd
    rw [hd'] at hle
    exact (hlo.not_ge hle).elim
  · rwa [show n+3 = i by omega]

/-- If a number p^j q occurs, its controller must be q itself. -/
lemma ctrl_eq_prime (hp : p.Prime) (havoid : ∀ d ≥ N, ¬p ∣ ctrl d)
    (hq : q.Prime) (hlarge : (terms N).sum < q)
    (hg : ∀ k ∈ range (p^3), 1 < k → ¬p ∣ k → Gap p k q)
    (hj : 1 ≤ j) (hj' : j ≤ 3) (h : Appears (p^j*q)) :
    ∃ n, ctrl n = q ∧ a (n+4) = p^j*q := by
  have hqle := Nat.le_mul_of_pos_left q (pow_pos hp.pos j)
  obtain ⟨n,hn,he⟩ := appears_late (hlarge.trans_le hqle) h
  have hs : Supported p q (p^j*q) := ((supp_left hp).pow j).mul (supp_right hq)
  have hd : q ∣ ctrl n := supported_ctrl (p := p) (he.symm ▸ hs) (havoid n hn)
  have hprev : a (n+3) < a (n+4) := by
    by_contra! hle
    apply havoid (n+1) (by omega)
    change p ∣ min (a (n+3)) (a (n+4))
    rw [min_eq_right hle,he]
    exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega : j ≠ 0)) _
  have hlt : ctrl n < p^j*q := (lt_of_le_of_lt (min_le_right _ _) hprev).trans_eq he
  obtain ⟨k,hk⟩ := hd
  rw [mul_comm] at hk
  have hkpos : 0 < k := by
    by_contra! hz
    have hpos := ctrl_pos n
    rw [hk,show k = 0 by omega,zero_mul] at hpos
    omega
  have hkl : k < p^j := (Nat.mul_lt_mul_right hq.pos).mp (hk ▸ hlt)
  have hpk : ¬p ∣ k := fun hk' ↦ havoid n hn (hk.symm ▸ dvd_mul_of_dvd_left hk' q)
  refine ⟨n,?_,he⟩
  by_cases hk1 : k = 1
  · rw [hk,hk1,one_mul]
  obtain ⟨r,y,z,hr,hrk,hky,hyz,hzq,hry,hrz,hsy,hsz⟩ :=
    hg k (mem_range.mpr (hkl.trans_le (Nat.pow_le_pow_right hp.pos hj'))) (by omega) hpk
  have hrc : r ∣ ctrl n := hk.symm ▸ dvd_mul_of_dvd_left hrk q
  have hcy : ctrl n < y := hk.symm ▸ hky
  have hny := (hlarge.trans_le (Nat.le_mul_of_pos_left q hkpos)).trans hky
  have hza : z < a (n+4) := by
    rw [he]
    exact hzq.trans_le (Nat.mul_le_mul_right _ hkl)
  have hy' := forced_slot havoid hr hrc hny hcy (hyz.trans hza) hry hsy
  have hz' := forced_slot havoid hr hrc (hny.trans hyz) (hcy.trans hyz) hza hrz hsz
  exact (hyz.ne (hy'.symm.trans hz')).elim

lemma same_ctrl {i j : ℕ} (hi : ctrl i = q) (hj : ctrl j = q) :
    i ≤ j+1 ∧ j ≤ i+1 := by
  obtain ⟨u,hul,huh,heu⟩ := ctrl_location i
  obtain ⟨v,hvl,hvh,hev⟩ := ctrl_location j
  have huv : u = v := equal_index (by omega) (by omega)
    ((heu.trans hi).trans (hev.trans hj).symm)
  omega

/-- The three multiples cannot all occur. A single value of q can control only two slots. -/
lemma missing_triple (hp : p.Prime) (havoid : ∀ d ≥ N, ¬p ∣ ctrl d) :
    ∀ᶠ q in atTop, q.Prime →
      ¬ Appears (p^1*q) ∨ ¬ Appears (p^2*q) ∨ ¬ Appears (p^3*q) := by
  filter_upwards [eventually_gt_atTop (terms N).sum,uniform_gaps hp] with q hlarge hg
  intro hq
  by_contra! h
  obtain ⟨i,hi,hei⟩ := ctrl_eq_prime hp havoid hq hlarge hg le_rfl (by decide) h.1
  obtain ⟨j,hj,hej⟩ := ctrl_eq_prime hp havoid hq hlarge hg (by decide) (by decide) h.2.1
  obtain ⟨k,hk,hek⟩ := ctrl_eq_prime hp havoid hq hlarge hg (by decide) (by decide) h.2.2
  have h12 := Nat.mul_lt_mul_of_pos_right
    (Nat.pow_lt_pow_right hp.one_lt (show 1 < 2 by decide)) hq.pos
  have h23 := Nat.mul_lt_mul_of_pos_right
    (Nat.pow_lt_pow_right hp.one_lt (show 2 < 3 by decide)) hq.pos
  have hij : i ≠ j := by rintro rfl; omega
  have hjk : j ≠ k := by rintro rfl; omega
  have hik : i ≠ k := by rintro rfl; omega
  have h1 := same_ctrl hi hj
  have h2 := same_ctrl hi hk
  have h3 := same_ctrl hj hk
  omega

end A352968

/-! ## Divergence of the prime reciprocal sum and surjectivity -/

namespace A352968
open Filter
open OMA.S_oeis_a352968
open scoped Classical

noncomputable def omittedWeight (n : ℕ) : ℝ :=
  if 0 < n ∧ ¬ Appears n then 1 / (n:ℝ) else 0

lemma omittedWeight_nonneg (n : ℕ) : 0 ≤ omittedWeight n := by
  unfold omittedWeight
  split <;> positivity

-- Adapted from the initial summability argument of R2's omissions_density_zero.
lemma summable_omitted : Summable omittedWeight := by
  apply summable_of_sum_le (c := 4) omittedWeight_nonneg
  intro D
  let S := fun d : ℕ ↦ 0 < d ∧ ¬ Appears d
  have pos (d) (hd : d ∈ D.filter S) := (Finset.mem_filter.mp hd).2.1
  have miss (d) (hd : d ∈ D.filter S) (i) (hi : 1 ≤ i) (he : a i = d) : False :=
    (Finset.mem_filter.mp hd).2.2 ⟨i,hi,he⟩
  simpa only [omittedWeight,S,Finset.sum_filter] using
    missing_reciprocal_bound (D.filter S) pos miss

variable {p q j N : ℕ}

lemma omitted_lower (hp : p.Prime) (hq : q.Prime) (hj : j ≤ 3)
    (h : ¬ Appears (p^j*q)) : 1 / (q:ℝ) ≤ (p:ℝ)^3 * omittedWeight (p^j*q) := by
  have hp0 := hp.pos
  have hq0 := hq.pos
  rw [omittedWeight,if_pos ⟨by positivity,h⟩,← mul_div_assoc,mul_one,Nat.cast_mul,Nat.cast_pow]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [one_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.pow_le_pow_right hp0 hj) (by positivity)

/-- The missing triple would force convergence of the sum of reciprocals of primes. -/
lemma no_avoidance (hp : p.Prime) (havoid : ∀ d ≥ N, ¬p ∣ ctrl d) : False := by
  have hsum (j : ℕ) : Summable (fun q : ℕ ↦ omittedWeight (p^j*q)) :=
    summable_omitted.comp_injective (i := fun q : ℕ ↦ p^j*q)
      (fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos j) h)
  have ht := (((hsum 1).add (hsum 2)).add (hsum 3)).mul_left ((p:ℝ)^3)
  apply not_summable_one_div_on_primes
  apply Summable.of_norm_bounded_eventually ht
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [missing_triple hp havoid] with q hq
  have h1 := omittedWeight_nonneg (p^1*q)
  have h2 := omittedWeight_nonneg (p^2*q)
  have h3 := omittedWeight_nonneg (p^3*q)
  by_cases h : q.Prime
  · rw [Set.indicator_of_mem (show q ∈ {q : ℕ | q.Prime} from h),
      Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    rcases hq h with h' | h' | h'
    · exact (omitted_lower hp h (by decide) h').trans
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    · exact (omitted_lower hp h (by decide) h').trans
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    · exact (omitted_lower hp h (by decide) h').trans
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  · rw [Set.indicator_of_notMem (show q ∉ {q : ℕ | q.Prime} from h),norm_zero]
    positivity

lemma all_values (m : ℕ) (hm : 1 ≤ m) : Appears m := by
  by_contra h
  have hm1 : m ≠ 1 := by
    rintro rfl
    exact h ⟨1,le_rfl,a_one⟩
  obtain ⟨p,hp,hpm⟩ := Nat.exists_prime_and_dvd hm1
  have miss (n : ℕ) : m ∉ terms n := by
    intro hu
    obtain ⟨i,hi,_,he⟩ := hist_iff.mp hu
    exact h ⟨i,hi,he⟩
  obtain ⟨N,hN⟩ := omitted_coprime hm miss
  apply no_avoidance hp (N := N)
  intro d hd hd'
  exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hd',hpm⟩ (hN d hd)

end A352968

theorem oma_root_main_oeis_a352968 : type_of% @OMA.S_oeis_a352968.main := by
  exact ⟨fun _ hi ↦ A352968.positive hi,
    fun _ hi _ hj he ↦ A352968.equal_index hi hj he,
    fun m hm ↦ A352968.all_values m hm⟩

-- Tail (Claude Code): the conclusion of H2 holds with e := k + 1: p ^ (k + 1) occurs at a positive index (root's
-- SurjOn) and p ^ k < p ^ (k + 1) since 1 < p.
theorem OMA.solution : OMA.R_oeis_a352968_R2.H2 := by
  intro p _ hp3 _ k _ _
  have hlt : p ^ k < p ^ (k + 1) := by
    first
      | exact Nat.pow_lt_pow_right (by omega) (by omega)
      | (have h0 : 0 < p ^ k := Nat.one_le_pow k p (by omega)
         rw [Nat.pow_succ]
         nlinarith)
  have hpos : 1 ≤ p ^ (k + 1) := Nat.one_le_pow (k + 1) p (by omega)
  obtain ⟨j, hj, hjm⟩ := oma_root_main_oeis_a352968.surjOn (show p ^ (k + 1) ∈ {m : ℕ | 1 ≤ m} from hpos)
  refine ⟨j, k + 1, hj, by omega, hjm, ?_⟩
  rw [hjm]
  exact hlt
