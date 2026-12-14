import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2_H2_R1_H1_R1

/-! The remaining product is bounded on both sides. Its least prime can therefore
be peeled within an explicit finite interval at each step.

Finite search adapted from proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H1.R2.H1.R1.H2.lean (Apache-2.0).
Uses the merged reciprocal bounds and prime ledger from reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H1.R2.H2.R1.lean (Apache-2.0).
-/

namespace NoEleven
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2_H2_R1

private lemma terminal_bound {T : Finset ℕ} {F : List ℕ} {k B : ℕ}
    (positive : 2 ≤ B) (floor : ∀ p ∈ T, B ≤ p)
    (pr : ∀ p ∈ T, p.Prime ∧ 13 < p) (fpr : ∀ p ∈ F, Nat.Prime p)
    (unique : ∀ q ∈ T, ∀ i ∈ T, ∀ j ∈ T, q ∣ i+1 → q ∣ j+1 → i=j)
    (div : (∏ p∈T, (p+1)) ∣ 2^k * F.prod * ∏ p∈T, p) :
    (∑ p∈T, 1/((p:ℚ)+1)) ≤ (2*F.length+8:ℚ)/(B-1) := by
  classical
  let E := T.filter (fun p => ¬ ∃ q∈T, q ∣ p+1)
  have sub : E ⊆ T := Finset.filter_subset _ _
  have child : ∀ i∈T \ E, ∃ q∈T, q ∣ i+1 := by
    intro i hi
    obtain ⟨ht,he⟩ := Finset.mem_sdiff.mp hi
    by_contra h
    exact he (Finset.mem_filter.mpr ⟨ht,h⟩)
  obtain ⟨w,charge,pot,_,_⟩ := six_caps T E sub (fun p hp ↦ ⟨(pr p hp).1, by have := (pr p hp).2; omega⟩) child unique
  let M := E.filter (fun p => ∃ e : ℕ, p+1=2^e)
  let P := E \ M
  have msub : M ⊆ E := Finset.filter_subset _ _
  have psub : P ⊆ E := Finset.sdiff_subset
  have W (p : ℕ) (hp : p∈P) : ∃ q : ℕ, q.Prime ∧ q≠2 ∧ q ∣ p+1 := by
    by_contra! h
    exact (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨psub hp,plain_leaf h⟩)
  choose! q hq using W
  let A := ∏ p∈P,q p
  have adiv : A ∣ F.prod := by
    have d₁ : A ∣ ∏ p∈T,(p+1) :=
      (Finset.prod_dvd_prod_of_dvd _ _ (fun p hp => (hq p hp).2.2)).trans
        (Finset.prod_dvd_prod_of_subset _ _ _ (psub.trans sub))
    have c₂ : A.Coprime (2^k) := Nat.Coprime.pow_right _ (Nat.Coprime.prod_left (fun p hp =>
      (Nat.coprime_primes (hq p hp).1 Nat.prime_two).mpr (hq p hp).2.1))
    have ct : A.Coprime (∏ r∈T,r) := Nat.Coprime.prod_left (fun p hp =>
      Nat.Coprime.prod_right (fun r hr => (Nat.coprime_primes (hq p hp).1 (pr r hr).1).mpr (by
        rintro eq
        exact (Finset.mem_filter.mp (psub hp)).2 ⟨r,hr,eq ▸ (hq p hp).2.2⟩)))
    exact c₂.dvd_of_dvd_mul_left (ct.dvd_of_dvd_mul_right (d₁.trans div))
  have count : P.card ≤ F.length := by
    have hF := Nat.primeFactorsList_unique (l:=F) rfl fpr
    have nz : F.prod ≠ 0 := by
      intro z
      exact (fpr 0 (List.prod_eq_zero_iff.mp z)).ne_zero rfl
    have L := (Nat.primeFactorsList_sublist_of_dvd adiv nz).length_le
    have hP := Nat.primeFactorsList_unique (l:=P.toList.map q)
      (show (P.toList.map q).prod = A by simp [A]) (by
        intro x hx
        obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
        exact (hq p (by simpa using hp)).1)
    simpa using hP.length_eq.le.trans (L.trans hF.length_eq.ge)
  have bq : (2:ℚ) ≤ B := by exact_mod_cast positive
  have paid : (∑ p∈P,w p) ≤ (P.card:ℚ)*(2/(B-1)) := by
    have each (p : ℕ) (hp : p∈P) : w p ≤ 2/(B-1) := by
      have f : (B:ℚ) ≤ p := by exact_mod_cast floor p (sub (psub hp))
      exact (pot p (psub hp)).trans ((div_le_div_iff₀ (by linarith) (by linarith)).mpr (by linarith))
    simpa using Finset.sum_le_sum each
  have pure : (∑ p∈M,w p) ≤ 8/((B:ℚ)-1) := by
    have h := pure_tail M (B.log2+1) (by
      intro p hp
      obtain ⟨he,e,eq⟩ := Finset.mem_filter.mp hp
      refine ⟨e,?_,eq⟩
      by_contra! bad
      have hpow := Nat.pow_le_pow_right (n:=2) (by decide) (show e ≤ B.log2 by omega)
      have hlog := Nat.log2_self_le (show B ≠ 0 by omega)
      have := floor p (sub he)
      omega)
    have g : (B:ℚ) < 2^(B.log2+1) := by exact_mod_cast (Nat.lt_log2_self (n:=B))
    exact (Finset.sum_le_sum (fun p hp => (pot p (msub hp)).trans (pot_four (by have := (pr p (sub (msub hp))).2; omega)))).trans
      (h.trans ((div_le_div_iff₀ (by positivity) (by linarith)).mpr (by linarith)))
  have cnt : (P.card:ℚ) ≤ F.length := by exact_mod_cast count
  have pay := paid.trans (mul_le_mul_of_nonneg_right cnt (div_nonneg (by norm_num) (by linarith : (0:ℚ) ≤ B-1)))
  have z := Finset.sum_sdiff msub (f:=w)
  change (∑ p∈P,w p) + (∑ p∈M,w p) = _ at z
  calc
    _ ≤ _ := charge
    _ = _ := z.symm
    _ ≤ _ := add_le_add pay pure
    _ = _ := by ring

/-- Assign each available prime factor either to the next successor or to the remainder. -/
private def splits : List ℕ → List (ℕ × List ℕ)
  | [] => [(1,[])]
  | p :: F =>
    let rest := splits F
    rest.map (fun t => (p*t.1,t.2)) ++ rest.map (fun t => (t.1,p::t.2))

private lemma split_divisor {F : List ℕ} (pr : ∀ p ∈ F, Nat.Prime p) {u : ℕ}
    (du : u ∣ F.prod) : ∃ G, (u,G) ∈ splits F ∧ F.prod = u*G.prod ∧
      ∀ p ∈ G, Nat.Prime p := by
  induction F generalizing u with
  | nil =>
    have : u=1 := Nat.dvd_one.mp du
    subst u
    exact ⟨[],by decide,rfl,by simp⟩
  | cons p F ih =>
    have hp := pr p (by simp)
    have hf : ∀ q∈F,Nat.Prime q := fun q hq => pr q (by simp [hq])
    change u ∣ p*F.prod at du
    by_cases h : p ∣ u
    · obtain ⟨v,rfl⟩ := h
      have dv := (Nat.dvd_of_mul_dvd_mul_left hp.pos du)
      obtain ⟨G,mem,eq,pg⟩ := ih hf dv
      refine ⟨G,List.mem_append_left _ (List.mem_map.mpr ⟨(v,G),mem,rfl⟩),?_,pg⟩
      simp [eq,Nat.mul_assoc]
    · have dv := (hp.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_left du
      obtain ⟨G,mem,eq,pg⟩ := ih hf dv
      refine ⟨p::G,List.mem_append_right _ (List.mem_map.mpr ⟨(u,G),mem,rfl⟩),?_,?_⟩
      · simp [eq]; ac_rfl
      · simpa [hp] using And.intro hp pg

private def scale : ℕ := 4096

/-- The search removes primes in increasing order. The two inequalities enclose
the product of reciprocals on the remaining support. -/
private structure Profile (lo : ℕ) (F : List ℕ) (a b : ℕ) (T : Finset ℕ) (k : ℕ) : Prop where
  prime : ∀ p∈T, p.Prime ∧ 13<p
  floor : ∀ p∈T, lo≤p
  factors : ∀ p∈F, Nat.Prime p
  unique : ∀ q∈T, ∀ i∈T, ∀ j∈T, q∣i+1 → q∣j+1 → i=j
  dvd : (∏ p∈T,(p+1)) ∣ 2^k * F.prod * ∏ p∈T,p
  pos : 0<b
  lower : (a:ℚ) < b * ∏ p∈T,(p:ℚ)/(p+1)
  upper : (b:ℚ)*scale*(∏ p∈T,(p:ℚ)/(p+1)) ≤ a*(scale+1:ℚ)

private lemma find_next {lo F a b T k B} (h : Profile lo F a b T k) (hB : 2≤B)
    (gap : a*(scale+1)*(B-1)+(2*F.length+8)*b*scale < b*scale*(B-1)) :
    ∃ p∈T, p<B ∧ ∀ r∈T,p≤r := by
  classical
  have existsBelow : ∃ p∈T,p<B := by
    by_contra! large
    have bound := terminal_bound hB large h.prime h.factors h.unique h.dvd
    have cost := (loss_sum T).trans bound
    have bq : (0:ℚ)<b := by exact_mod_cast h.pos
    have Bq : (2:ℚ)≤B := by exact_mod_cast hB
    have gapQ : (a:ℚ)*(scale+1)*((B:ℚ)-1)+(2*(F.length:ℚ)+8)*b*scale < b*scale*((B:ℚ)-1) := by
      rw [←Nat.cast_one (R:=ℚ), ←Nat.cast_sub (show 1≤B by omega)]
      exact_mod_cast gap
    have S : (0:ℚ)<scale := by norm_num [scale]
    have hcost := mul_le_mul_of_nonneg_right ((le_div_iff₀ (by linarith : (0:ℚ)<B-1)).mp cost)
        (show 0≤(b:ℚ)*scale by positivity)
    have hu := mul_le_mul_of_nonneg_right h.upper (show (0:ℚ)≤B-1 by linarith)
    linarith
  obtain ⟨r,hr,rb⟩ := existsBelow
  have ne : T.Nonempty := ⟨r,hr⟩
  exact ⟨T.min' ne,T.min'_mem ne,lt_of_le_of_lt (T.min'_le _ hr) rb,fun _ x => T.min'_le _ x⟩

private lemma peel_min {lo F a b T k p} (h : Profile lo F a b T k)
    (hp : p∈T) (least : ∀ r∈T,p≤r) :
    ∃ e u G, p+1=2^e*u ∧ (u,G)∈splits F ∧
      Profile (p+1) (p::G) (a*(p+1)) (b*p) (T.erase p) k := by
  classical
  let u := ordCompl[2] (p+1)
  let e := (p+1).factorization 2
  have pow : 2^e*u=p+1 := Nat.ordProj_mul_ordCompl_eq_self _ _
  have ud : u ∣ p+1 := Nat.ordCompl_dvd _ _
  have ut : u.Coprime (∏ r∈T,r) := Nat.Coprime.prod_right (fun r hr =>
    ((h.prime r hr).1.coprime_iff_not_dvd.mpr (by
      intro dv
      have mul := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le
        (h.prime r hr).1 (by have := (h.prime r hr).2; omega)
        (h.prime p hp).1 (by have := (h.prime p hp).2; omega) (dv.trans ud)
      have := least r hr
      have := (h.prime p hp).2
      omega)).symm)
  have u2 := (Nat.coprime_ordCompl Nat.prime_two (Nat.succ_ne_zero p)).symm.pow_right k
  have uF : u ∣ F.prod := u2.dvd_of_dvd_mul_left (ut.dvd_of_dvd_mul_right
    ((ud.trans (Finset.dvd_prod_of_mem (fun r => r+1) hp)).trans h.dvd))
  obtain ⟨G,mem,eq,pr⟩ := split_divisor h.factors uF
  let R := T.erase p
  have sub : R⊆T := Finset.erase_subset _ _
  have d := h.dvd
  rw [←Finset.mul_prod_erase _ (fun r => r+1) hp,←Finset.mul_prod_erase _ (fun r : ℕ => r) hp] at d
  have d' : u*(∏ r∈R,(r+1)) ∣ u*(2^k*(p::G).prod*∏ r∈R,r) := by
    have v := (mul_dvd_mul_right ud (∏ r∈R,(r+1))).trans d
    simpa only [eq,id_eq,List.prod_cons,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using v
  have up : 0<u := Nat.pos_of_ne_zero (fun z => by rw [z,mul_zero] at pow; omega)
  refine ⟨e,u,G,pow.symm,mem,fun r hr => h.prime r (sub hr),?_,?_,?_,
    Nat.dvd_of_mul_dvd_mul_left up d',
    Nat.mul_pos h.pos (h.prime p hp).1.pos,?_,?_⟩
  · intro r hr
    have := least r (sub hr)
    have := (Finset.mem_erase.mp hr).1
    omega
  · intro r hr
    rcases List.mem_cons.mp hr with rfl|hr
    · exact (h.prime _ hp).1
    · exact pr _ hr
  · exact fun q hq i hi j hj => h.unique q (sub hq) i (sub hi) j (sub hj)
  · have z := h.lower
    rw [←Finset.mul_prod_erase _ (fun r : ℕ => (r:ℚ)/(r+1)) hp] at z
    push_cast
    field_simp at z
    linarith
  · have z := h.upper
    rw [←Finset.mul_prod_erase _ (fun r : ℕ => (r:ℚ)/(r+1)) hp] at z
    push_cast
    field_simp at z
    linarith

private def cutoff (n a b : ℕ) : ℕ :=
  (2*n+8)*b*scale / (b*scale-a*(scale+1))+3

/-- Check successively doubled successors, stopping once the numerical cutoff is passed. -/
private def powersOK (B : ℕ) (test : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | t+1, u => Nat.blt B u || (test (u-1) && powersOK B test t (u+u))

private lemma powers_sound {B test t u e} (ok : powersOK B test t u = true)
    (he : e<t) (hb : 2^e*u ≤ B) : test (2^e*u-1) = true := by
  induction t generalizing u e with
  | zero => omega
  | succ t ih =>
    have hu : u≤B := (Nat.le_mul_of_pos_left u (by positivity : 0<2^e)).trans hb
    simp [powersOK,show ¬ B<u by omega] at ok
    rcases e with _|e
    · simpa using ok.1
    · rw [pow_succ,Nat.mul_assoc,two_mul] at hb ⊢
      exact ih ok.2 (by omega) hb

private def search : ℕ → ℕ → List ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | fuel+1, lo, F, a, b =>
    let B := cutoff F.length a b
    Nat.ble b a ||
      (Nat.ble 2 B && Nat.blt B (2^10) &&
       Nat.blt (a*(scale+1)*(B-1)+(2*F.length+8)*b*scale) (b*scale*(B-1)) &&
       (splits F).eraseDups.all (fun t => powersOK B (fun p =>
         Nat.blt p lo || Nat.ble (b*p) (a*(p+1)) || !decide p.Prime ||
           search fuel (p+1) (p::t.2) (a*(p+1)) (b*p)) 10 t.1))

private lemma search_sound {fuel lo F a b T k} (h : Profile lo F a b T k)
    (ok : search fuel lo F a b = true) : False := by
  induction fuel generalizing lo F a b T with
  | zero => simp [search] at ok
  | succ fuel ih =>
    have prod₁ : (∏ p∈T,(p:ℚ)/(p+1)) ≤ 1 := Finset.prod_le_one (fun _ _ => by positivity)
      (fun _ _ => (div_le_one (by positivity)).mpr (by linarith))
    have ab : a<b := by
      have z := h.lower.trans_le (mul_le_mul_of_nonneg_left prod₁ (Nat.cast_nonneg b))
      exact_mod_cast (by simpa using z : (a:ℚ)<b)
    simp only [search,Bool.or_eq_true,Nat.ble_eq,Bool.and_eq_true,Nat.blt_eq] at ok
    obtain ⟨⟨⟨two,cap⟩,gap⟩,sieve⟩ := ok.resolve_left (by omega)
    obtain ⟨p,hp,small,least⟩ := find_next h two gap
    obtain ⟨e,u,G,eq,mem,child⟩ := peel_min h hp least
    have up : 0<u := Nat.pos_of_ne_zero (fun z => by simp [z] at eq)
    have eB : 2^e ≤ p+1 := eq ▸ Nat.le_mul_of_pos_right _ up
    have eSmall : e<10 := by
      by_contra! bad
      have z := Nat.pow_le_pow_right (n:=2) (by decide) bad
      omega
    have one := powers_sound (List.all_eq_true.mp sieve (u,G) (by simpa using mem)) eSmall (show 2^e*u≤_ by omega)
    rw [←eq,Nat.add_sub_cancel] at one
    have smallProd : (∏ r∈T.erase p,(r:ℚ)/(r+1)) ≤ 1 := Finset.prod_le_one (fun _ _ => by positivity)
      (fun _ _ => (div_le_one (by positivity)).mpr (by linarith))
    have fits : a*(p+1)<b*p := by
      have z := child.lower.trans_le (mul_le_mul_of_nonneg_left smallProd (Nat.cast_nonneg _))
      simpa only [mul_one,Nat.cast_lt] using z
    have floor := h.floor p hp
    exact ih child (by
      simpa [show ¬p<lo by omega,show ¬b*p≤a*(p+1) by omega,(h.prime p hp).1] using one)

set_option maxHeartbeats 1500000 in
private theorem checked : search 16 23 [3,3,3,3] 2048 2430 = true := by decide +kernel

end NoEleven

open NoEleven
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2_H2_R1_H1_R1.H3 := by
  classical
  refine ⟨0, ?_⟩
  intro d t u M hd odd _ tp ht hu htu hM U hU _ bal no11 _ _
  have hM0 : M ≠ 0 := by rintro rfl; simp at hM
  have primes (p : ℕ) (hp : p ∈ U) : p.Prime ∧ 3 < p :=
    ⟨(hU p hp).1, by have := (hU p hp).2.1; omega⟩
  obtain ⟨_, edge, unique, _⟩ := ledger_data (b := 5) (mul_ne_zero hM0 hu.ne') primes bal
  have minp (p : ℕ) (hp : p ∈ U) : 23 ≤ p := by
    obtain ⟨pr, lower, ban, _, no5⟩ := hU p hp
    have no13 : p ≠ 13 := by
      rintro rfl
      have h7 := edge 13 hp 7 (by decide) (by decide) (by decide)
      have := (hU 7 h7).2.1
      omega
    have no17 : p ≠ 17 := by rintro rfl; exact ban (by decide)
    have no19 : p ≠ 19 := by rintro rfl; exact no5 (by decide)
    have n11 : p ≠ 11 := fun h ↦ no11 (h ▸ hp)
    by_contra! small
    have table : ∀ x : Fin 23, 11 ≤ x.val → x.val.Prime →
        x.val = 11 ∨ x.val = 13 ∨ x.val = 17 ∨ x.val = 19 := by decide
    rcases table ⟨p, small⟩ lower pr with h | h | h | h <;> contradiction
  have tr : 3 ∣ t * M := hM ▸ (by simpa using odd.nat_add_dvd_pow_add_pow (x:=2) (y:=1))
  have nt : ¬ 3 ∣ t := fun h ↦ by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three tp).mp h
    omega
  obtain ⟨v, hv⟩ := (Nat.prime_three.dvd_mul.mp tr).resolve_left nt
  have div : (∏ r ∈ U, (r+1)) ∣ 2^(d-11) * ([3,3,3,3] : List ℕ).prod * ∏ r ∈ U, r := by
    have eq : 3 * ((v*u)*(∏ r ∈ U,(r+1))) = 3 * (2^(d-11)*81*∏ r ∈ U,r) := by
      rw [hv] at bal
      linear_combination bal
    exact (Nat.eq_of_mul_eq_mul_left (by decide : 0<3) eq) ▸ dvd_mul_left _ _
  have full : (2 ^ d + 1) * (t + 1) * (∏ r ∈ U, (r + 1)) =
      2 ^ (d - 11) * 2430 * t * (∏ r ∈ U, r) := by
    rw [hM, htu]
    linear_combination 10 * t * bal
  have castFull := congrArg (Nat.cast : ℕ → ℚ) full
  push_cast at castFull
  have shift : (2:ℚ)^d = 2^(d-11)*2048 := by
    rw [show (2048:ℚ) = 2^11 by norm_num, ←pow_add,Nat.sub_add_cancel (by omega)]
  have pos : (0:ℚ) < ∏ r ∈ U, ((r:ℚ)+1) := Finset.prod_pos (fun _ _ ↦ by positivity)
  have ex : (2:ℚ)^d*t*(2430*∏ r∈U,(r:ℚ)/(r+1)) = 2048*(2^d+1)*(t+1) := by
    rw [Finset.prod_div_distrib]
    field_simp
    linear_combination (norm := ring_nf) -2048*castFull + 2430*t*(∏ r∈U,(r:ℚ))*shift
  have htq : (6449:ℚ) ≤ t := by exact_mod_cast ht
  have hdq : (524288:ℚ) ≤ 2^d := by
    exact_mod_cast (Nat.pow_le_pow_right (n:=2) (by decide) hd)
  have productPos : (0:ℚ) < 2^d*t := mul_pos (by positivity) (by linarith)
  apply False.elim
  apply search_sound (T:=U) (k:=d-11) _ checked
  refine ⟨fun p hp ↦ ⟨(hU p hp).1, by have := minp p hp; omega⟩,
    minp, by decide, unique, div, by decide, ?_, ?_⟩
  · norm_num only [Nat.cast_ofNat]
    apply lt_of_mul_lt_mul_left (a:=(2:ℚ)^d*t) _ productPos.le
    rw [ex]
    linarith only [hdq, htq]
  · norm_num only [Nat.cast_ofNat, scale]
    apply le_of_mul_le_mul_left (a:=(2:ℚ)^d*t) _ productPos
    have bound := mul_nonneg (sub_nonneg.mpr hdq) (sub_nonneg.mpr htq)
    linarith only [show (2:ℚ)^d*t*(2430*4096*(∏ r∈U,(r:ℚ)/(r+1))) =
        4096*(2048*(2^d+1)*(t+1)) by linear_combination 4096*ex,
      show 4096 * (2048*((2:ℚ)^d+1)*(t+1)) ≤ 2^d*t*(2048*(4096+1)) by linarith only [bound, htq, hdq]]
