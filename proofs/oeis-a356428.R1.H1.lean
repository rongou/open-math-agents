import OMAReductions.R_oeis_a356428_R1

/-!
# A concrete 22-phase greatest-prime-factor trajectory

The first 77 transitions are certified by factorizations into the displayed prime
and factors no larger than it. In the last state `p*c` one has `1 ≤ c ≤ p`, so
all remaining steps use the same p. The Lucas primality certificates verify their
predecessor factorizations and modular powers inside Lean. The binary-power fold
follows the repository's reduction Arxiv.2607.05739.tan_arctan_sum_not_integer.R1.H2.R1.
The starting value is a witness, with no claim of minimality.
-/

namespace GpfRecord
open OMA.S_oeis_a356428

private lemma all_factors_le {p r : ℕ} (hr : r.Prime) (cs : List ℕ)
    (hs : ∀ c ∈ cs, 0 < c ∧ c ≤ p) (hd : r ∣ cs.prod) : r ≤ p := by
  induction cs with
  | nil => exact (hr.not_dvd_one (by simpa using hd)).elim
  | cons c cs ih =>
    rw [List.prod_cons] at hd
    rcases hr.dvd_mul.mp hd with hc|hc
    · have h := hs c (by simp)
      exact (Nat.le_of_dvd h.1 hc).trans h.2
    · exact ih (fun d hm => hs d (by simp [hm])) hc

lemma gpf_cert (p : ℕ) (cs : List ℕ) (hp : p.Prime)
    (hs : ∀ c ∈ cs, 0 < c ∧ c ≤ p) : gpf (p * cs.prod) = p := by
  have hpos : 0 < cs.prod := List.prod_pos (fun c hc => (hs c hc).1)
  have hn := (Nat.mul_pos hp.pos hpos).ne'
  unfold gpf
  apply le_antisymm
  · apply List.max_le_of_forall_le
    intro r hr
    obtain ⟨hrp, hd⟩ := (Nat.mem_primeFactorsList hn).mp hr
    rcases hrp.dvd_mul.mp hd with h|h
    · exact Nat.le_of_dvd hp.pos h
    · exact all_factors_le hrp cs hs h
  · apply List.le_max_of_le _ (le_refl p)
    exact (Nat.mem_primeFactorsList hn).mpr ⟨hp,dvd_mul_right _ _⟩

lemma prepend {x p f : ℕ} {qs : List ℕ} (hx : 1 < x) (hg : gpf x = p)
    (h : qs <+: gpfs f (x-p)) : p :: qs <+: gpfs (f+1) x := by
  rw [gpfs,if_neg (not_le_of_gt hx), hg]
  exact List.cons_prefix_cons.mpr ⟨rfl,h⟩

private lemma binary_power (m g e : ℕ) :
    ((e.bits.foldr (fun b x => (if b then x*x*g else x*x)%m) 1 : ℕ) : ZMod m) = (g : ZMod m)^e := by
  induction e using Nat.binaryRec' with
  | zero => simp
  | bit b n hb ih =>
    rw [Nat.bits_append_bit n b hb, List.foldr_cons, ZMod.natCast_mod]
    cases b <;> simp [Nat.bit_val,Nat.cast_mul,ih,two_mul,pow_add]

private lemma lucas_from_factors (p g : ℕ) (fs : List ℕ)
    (hf : fs.prod = p-1) (hprime : ∀ q ∈ fs, q.Prime)
    (hc : let v (e : ℕ) := e.bits.foldr (fun b x => (if b then x*x*g else x*x)%p) 1
      v (p-1)=1 ∧ fs.all (fun q => decide ((v ((p-1)/q) : ZMod p) ≠ 1))=true) : p.Prime := by
  let v (e : ℕ) := e.bits.foldr (fun b x => (if b then x*x*g else x*x)%p) 1
  change v (p-1)=1 ∧ fs.all (fun q => decide ((v ((p-1)/q) : ZMod p) ≠ 1))=true at hc
  have hpow (e : ℕ) : (v e : ZMod p) = (g : ZMod p)^e := binary_power p g e
  apply lucas_primality p (g : ZMod p)
  · rw [←hpow,hc.1,Nat.cast_one]
  · intro q hq hd
    obtain hmem := mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq)
      (fun b hb => Nat.prime_iff.mp (hprime b hb)) (hf ▸ hd)
    have ht := of_decide_eq_true (List.all_eq_true.mp hc.2 q hmem)
    simpa only [v,binary_power] using ht

private def mod_power (p g e : ℕ) := e.bits.foldr (fun b x => (if b then x*x*g else x*x)%p) 1

private def check_row (s : List ℕ) (r : ℕ × ℕ × List ℕ) :=
  if r.2.2.prod = r.1-1 ∧ r.2.2.all (fun q => q ∈ s) = true ∧
     mod_power r.1 r.2.1 (r.1-1) = 1 ∧
     r.2.2.all (fun q => decide ((mod_power r.1 r.2.1 ((r.1-1)/q) : ZMod r.1) ≠ 1)) = true
  then r.1 :: s else s

private lemma primes_from_rows (rows : List (ℕ × ℕ × List ℕ)) :
    ∀ s : List ℕ, (∀ p ∈ s, p.Prime) → ∀ p ∈ rows.foldl check_row s, p.Prime := by
  induction rows with
  | nil => exact fun s h => h
  | cons row rows ih =>
    intro s hs
    rw [List.foldl_cons]
    apply ih
    unfold check_row
    split
    · rename_i h
      intro p hp
      rcases List.mem_cons.mp hp with rfl|hm
      · exact lucas_from_factors _ _ _ h.1
          (fun q hq => hs q (of_decide_eq_true (List.all_eq_true.mp h.2.1 q hq))) h.2.2
      · exact hs p hm
    · exact hs

private lemma certified_block (old new : List ℕ) (rs : List (ℕ × ℕ × List ℕ))
    (h : ∀ p ∈ old, p.Prime) (he : rs.foldl check_row old = new) : ∀ p ∈ new, p.Prime :=
  he ▸ primes_from_rows rs old h

private lemma terminal_mem (p f : ℕ) (hp : p.Prime) : ∀ c ≤ p, ∀ q ∈ gpfs f (p*c), q=p := by
  induction f with
  | zero => simp [gpfs]
  | succ f ih =>
    intro c hc
    cases c with
    | zero => simp [gpfs]
    | succ c =>
      have hpos : 1 < p*(c+1) := by nlinarith [hp.two_le]
      have hg : gpf (p*(c+1)) = p := by
        simpa using gpf_cert p [c+1] hp (by simpa using hc)
      intro q h
      rw [gpfs, if_neg (not_le_of_gt hpos), hg, Nat.mul_succ, Nat.add_sub_cancel, List.mem_cons] at h
      exact h.elim id (ih c (by omega) q)

private lemma terminal_set {p f c : ℕ} (hp : p.Prime) (hf : 0 < f)
    (hc : 0 < c) (hle : c ≤ p) : (gpfs f (p*c)).toFinset = ([p] : List ℕ).toFinset := by
  ext q
  simp only [List.mem_toFinset, List.mem_singleton]
  constructor
  · exact terminal_mem p f hp c hle q
  · intro he
    subst q
    obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hf.ne'
    have hpos : 1 < p*c := by nlinarith [hp.two_le]
    have hg : gpf (p*c) = p := by
      simpa using gpf_cert p [c] hp (by simpa using And.intro hc hle)
    simp [gpfs, not_le_of_gt hpos, hg]

private lemma grow {p f x : ℕ} {qs : List ℕ} (hx : 1 < x) (hg : gpf x = p)
    (h : (gpfs f (x-p)).toFinset = qs.toFinset) : (gpfs (f+1) x).toFinset = (p::qs).toFinset := by
  simp [gpfs, not_le_of_gt hx, hg, h]



set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma stored_primes : ∀ p ∈ ([48120983,182704573,654500417,7589732701,35144173133,509367930437,1779504422401,1973800730443,2372672563201,2537743796281,2768117990401,2768447777761,3044929789441,3076053086401,3425546013121,3515489241601,3996470348641,4218587089921,4995587935801,5624782786561,7493381903701,11249565573121] : List ℕ), p.Prime := by
  have h0 : ∀ p ∈ ([2] : List ℕ), p.Prime := by simpa using Nat.prime_two
  have h1 := certified_block [2] [13,11,7,5,3,2]
    [(3,2,[2]),(5,2,[2,2]),(7,3,[2,3]),(11,2,[2,5]),(13,2,[2,2,3])] h0 (by decide +kernel)
  have h2 := certified_block [13,11,7,5,3,2] [31,29,23,19,17,13,11,7,5,3,2]
    [(17,3,[2,2,2,2]),(19,2,[2,3,3]),(23,5,[2,11]),(29,2,[2,2,7]),(31,3,[2,3,5])] h1 (by decide +kernel)
  have h3 := certified_block [31,29,23,19,17,13,11,7,5,3,2] [79,67,53,41,37,31,29,23,19,17,13,11,7,5,3,2]
    [(37,2,[2,2,3,3]),(41,6,[2,2,2,5]),(53,2,[2,2,13]),(67,2,[2,3,11]),(79,3,[2,3,13])] h2 (by decide +kernel)
  have h4 := certified_block [79,67,53,41,37,31,29,23,19,17,13,11,7,5,3,2] [109,107,103,101,89,79,67,53,41,37,31,29,23,19,17,13,11,7,5,3,2]
    [(89,3,[2,2,2,11]),(101,2,[2,2,5,5]),(103,5,[2,3,17]),(107,2,[2,53]),(109,6,[2,2,3,3,3])] h3 (by decide +kernel)
  have h5 := certified_block [109,107,103,101,89,79,67,53,41,37,31,29,23,19,17,13,11,7,5,3,2] [373,349,263,151,131,109,107,103,101,89,79,67,53,41,37,31,29,23,19,17,13,11,7,5,3,2]
    [(131,2,[2,5,13]),(151,6,[2,3,5,5]),(263,5,[2,131]),(349,2,[2,2,3,29]),(373,2,[2,2,3,31])] h4 (by decide +kernel)
  have h6 := certified_block [373,349,263,151,131,109,107,103,101,89,79,67,53,41,37,31,29,23,19,17,13,11,7,5,3,2] [1069,929,809,631,607,373,349,263,151,131,109,107,103,101,89,79,67,53,41,37,31,29,23,19,17,13,11,7,5,3,2]
    [(607,3,[2,3,101]),(631,3,[2,3,3,5,7]),(809,3,[2,2,2,101]),(929,3,[2,2,2,2,2,29]),(1069,6,[2,2,3,89])] h5 (by decide +kernel)
  have h7 := certified_block [1069,929,809,631,607,373,349,263,151,131,109,107,103,101,89,79,67,53,41,37,31,29,23,19,17,13,11,7,5,3,2] [6977,6311,3083,1777,1409,1069,929,809,631,607,373,349,263,151,131,109,107,103,101,89,79,67,53,41,37,31,29,23,19,17,13,11,7,5,3,2]
    [(1409,3,[2,2,2,2,2,2,2,11]),(1777,5,[2,2,2,2,3,37]),(3083,2,[2,23,67]),(6311,7,[2,5,631]),(6977,3,[2,2,2,2,2,2,109])] h6 (by decide +kernel)
  have h8 := certified_block [6977,6311,3083,1777,1409,1069,929,809,631,607,373,349,263,151,131,109,107,103,101,89,79,67,53,41,37,31,29,23,19,17,13,11,7,5,3,2] [271489,114143,109903,12829,12641,6977,6311,3083,1777,1409,1069,929,809,631,607,373,349,263,151,131,109,107,103,101,89,79,67,53,41,37,31,29,23,19,17,13,11,7,5,3,2]
    [(12641,3,[2,2,2,2,2,5,79]),(12829,2,[2,2,3,1069]),(109903,3,[2,3,13,1409]),(114143,5,[2,7,31,263]),(271489,31,[2,2,2,2,2,2,2,3,7,101])] h7 (by decide +kernel)
  have h9 := certified_block [271489,114143,109903,12829,12641,6977,6311,3083,1777,1409,1069,929,809,631,607,373,349,263,151,131,109,107,103,101,89,79,67,53,41,37,31,29,23,19,17,13,11,7,5,3,2] [52125937,48120983,2299919,1716343,1085957,271489,114143,109903,12829,12641,6977,6311,3083,1777,1409,1069,929,809,631,607,373,349,263,151,131,109,107,103,101,89,79,67,53,41,37,31,29,23,19,17,13,11,7,5,3,2]
    [(1085957,2,[2,2,271489]),(1716343,17,[2,3,41,6977]),(2299919,13,[2,373,3083]),(48120983,7,[2,7,13,17,103,151]),(52125937,7,[2,2,2,2,3,1085957])] h8 (by decide +kernel)
  have h10 := certified_block [52125937,48120983,2299919,1716343,1085957,271489,114143,109903,12829,12641,6977,6311,3083,1777,1409,1069,929,809,631,607,373,349,263,151,131,109,107,103,101,89,79,67,53,41,37,31,29,23,19,17,13,11,7,5,3,2] [35144173133,8786043283,7589732701,654500417,182704573,52125937,48120983,2299919,1716343,1085957,271489,114143,109903,12829,12641,6977,6311,3083,1777,1409,1069,929,809,631,607,373,349,263,151,131,109,107,103,101,89,79,67,53,41,37,31,29,23,19,17,13,11,7,5,3,2]
    [(182704573,5,[2,2,3,3,3,3,607,929]),(654500417,3,[2,2,2,2,2,2,809,12641]),(7589732701,2,[2,2,3,5,5,11,2299919]),(8786043283,2,[2,3,12829,114143]),(35144173133,2,[2,2,8786043283])] h9 (by decide +kernel)
  have h11 := certified_block [35144173133,8786043283,7589732701,654500417,182704573,52125937,48120983,2299919,1716343,1085957,271489,114143,109903,12829,12641,6977,6311,3083,1777,1409,1069,929,809,631,607,373,349,263,151,131,109,107,103,101,89,79,67,53,41,37,31,29,23,19,17,13,11,7,5,3,2] [2537743796281,2372672563201,1973800730443,1779504422401,509367930437,35144173133,8786043283,7589732701,654500417,182704573,52125937,48120983,2299919,1716343,1085957,271489,114143,109903,12829,12641,6977,6311,3083,1777,1409,1069,929,809,631,607,373,349,263,151,131,109,107,103,101,89,79,67,53,41,37,31,29,23,19,17,13,11,7,5,3,2]
    [(509367930437,2,[2,2,19,101,107,349,1777]),(1779504422401,11,[2,2,2,2,2,2,2,2,2,3,3,3,3,5,5,1716343]),(1973800730443,2,[2,3,6311,52125937]),(2372672563201,11,[2,2,2,2,2,2,2,2,2,2,2,3,3,3,5,5,1716343]),(2537743796281,19,[2,2,2,3,3,5,7,7,7,11,17,109903])] h10 (by decide +kernel)
  have h12 := certified_block [2537743796281,2372672563201,1973800730443,1779504422401,509367930437,35144173133,8786043283,7589732701,654500417,182704573,52125937,48120983,2299919,1716343,1085957,271489,114143,109903,12829,12641,6977,6311,3083,1777,1409,1069,929,809,631,607,373,349,263,151,131,109,107,103,101,89,79,67,53,41,37,31,29,23,19,17,13,11,7,5,3,2] [3425546013121,3076053086401,3044929789441,2768447777761,2768117990401,2537743796281,2372672563201,1973800730443,1779504422401,509367930437,35144173133,8786043283,7589732701,654500417,182704573,52125937,48120983,2299919,1716343,1085957,271489,114143,109903,12829,12641,6977,6311,3083,1777,1409,1069,929,809,631,607,373,349,263,151,131,109,107,103,101,89,79,67,53,41,37,31,29,23,19,17,13,11,7,5,3,2]
    [(2768117990401,34,[2,2,2,2,2,2,2,2,2,2,3,3,5,5,7,1716343]),(2768447777761,67,[2,2,2,2,2,3,3,3,5,7,7,7,17,109903]),(3044929789441,31,[2,2,2,2,2,2,2,2,2,3,3,5,7,11,1716343]),(3076053086401,82,[2,2,2,2,2,2,3,5,5,7,7,7,17,109903]),(3425546013121,19,[2,2,2,2,2,2,3,3,3,3,5,7,11,1716343])] h11 (by decide +kernel)
  have h13 := certified_block [3425546013121,3076053086401,3044929789441,2768447777761,2768117990401,2537743796281,2372672563201,1973800730443,1779504422401,509367930437,35144173133,8786043283,7589732701,654500417,182704573,52125937,48120983,2299919,1716343,1085957,271489,114143,109903,12829,12641,6977,6311,3083,1777,1409,1069,929,809,631,607,373,349,263,151,131,109,107,103,101,89,79,67,53,41,37,31,29,23,19,17,13,11,7,5,3,2] [5624782786561,4995587935801,4218587089921,3996470348641,3515489241601,3425546013121,3076053086401,3044929789441,2768447777761,2768117990401,2537743796281,2372672563201,1973800730443,1779504422401,509367930437,35144173133,8786043283,7589732701,654500417,182704573,52125937,48120983,2299919,1716343,1085957,271489,114143,109903,12829,12641,6977,6311,3083,1777,1409,1069,929,809,631,607,373,349,263,151,131,109,107,103,101,89,79,67,53,41,37,31,29,23,19,17,13,11,7,5,3,2]
    [(3515489241601,22,[2,2,2,2,2,2,2,2,2,3,5,5,7,7,17,109903]),(3996470348641,47,[2,2,2,2,2,3,3,3,5,7,7,11,1716343]),(4218587089921,11,[2,2,2,2,2,2,2,2,2,2,3,3,5,7,7,17,109903]),(4995587935801,13,[2,2,2,3,3,3,5,5,7,7,11,1716343]),(5624782786561,19,[2,2,2,2,2,2,2,2,2,2,2,2,3,5,7,7,17,109903])] h12 (by decide +kernel)
  have h14 := certified_block [5624782786561,4995587935801,4218587089921,3996470348641,3515489241601,3425546013121,3076053086401,3044929789441,2768447777761,2768117990401,2537743796281,2372672563201,1973800730443,1779504422401,509367930437,35144173133,8786043283,7589732701,654500417,182704573,52125937,48120983,2299919,1716343,1085957,271489,114143,109903,12829,12641,6977,6311,3083,1777,1409,1069,929,809,631,607,373,349,263,151,131,109,107,103,101,89,79,67,53,41,37,31,29,23,19,17,13,11,7,5,3,2] [11249565573121,7493381903701,5624782786561,4995587935801,4218587089921,3996470348641,3515489241601,3425546013121,3076053086401,3044929789441,2768447777761,2768117990401,2537743796281,2372672563201,1973800730443,1779504422401,509367930437,35144173133,8786043283,7589732701,654500417,182704573,52125937,48120983,2299919,1716343,1085957,271489,114143,109903,12829,12641,6977,6311,3083,1777,1409,1069,929,809,631,607,373,349,263,151,131,109,107,103,101,89,79,67,53,41,37,31,29,23,19,17,13,11,7,5,3,2]
    [(7493381903701,6,[2,2,3,3,3,3,5,5,7,7,11,1716343]),(11249565573121,11,[2,2,2,2,2,2,2,2,2,2,2,2,2,3,5,7,7,17,109903])] h13 (by decide +kernel)
  intro p hp
  exact h14 p ((by decide : ∀ q ∈ ([48120983,182704573,654500417,7589732701,35144173133,509367930437,1779504422401,1973800730443,2372672563201,2537743796281,2768117990401,2768447777761,3044929789441,3076053086401,3425546013121,3515489241601,3996470348641,4218587089921,4995587935801,5624782786561,7493381903701,11249565573121] : List ℕ), q ∈ ([11249565573121,7493381903701,5624782786561,4995587935801,4218587089921,3996470348641,3515489241601,3425546013121,3076053086401,3044929789441,2768447777761,2768117990401,2537743796281,2372672563201,1973800730443,1779504422401,509367930437,35144173133,8786043283,7589732701,654500417,182704573,52125937,48120983,2299919,1716343,1085957,271489,114143,109903,12829,12641,6977,6311,3083,1777,1409,1069,929,809,631,607,373,349,263,151,131,109,107,103,101,89,79,67,53,41,37,31,29,23,19,17,13,11,7,5,3,2] : List ℕ)) p hp)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma record22 : a 84297291090297519315242596 = 22 := by
  have known : ∀ p ∈ ([48120983,182704573,654500417,7589732701,35144173133,509367930437,1779504422401,1973800730443,2372672563201,2537743796281,2768117990401,2768447777761,3044929789441,3076053086401,3425546013121,3515489241601,3996470348641,4218587089921,4995587935801,5624782786561,7493381903701,11249565573121] : List ℕ), p.Prime := stored_primes
  have value : (gpfs 84297291090297519315242596 84297291090297519315242596).toFinset = ([48120983,182704573,654500417,7589732701,35144173133,509367930437,509367930437,509367930437,509367930437,1779504422401,1779504422401,1779504422401,1779504422401,1779504422401,1779504422401,1779504422401,1779504422401,1779504422401,1973800730443,1973800730443,1973800730443,1973800730443,1973800730443,1973800730443,2372672563201,2372672563201,2372672563201,2372672563201,2372672563201,2372672563201,2372672563201,2372672563201,2372672563201,2372672563201,2372672563201,2372672563201,2372672563201,2372672563201,2372672563201,2372672563201,2372672563201,2372672563201,2372672563201,2372672563201,2372672563201,2372672563201,2372672563201,2372672563201,2372672563201,2372672563201,2372672563201,2372672563201,2372672563201,2372672563201,2372672563201,2372672563201,2372672563201,2372672563201,2372672563201,2372672563201,2372672563201,2372672563201,2372672563201,2372672563201,2537743796281,2537743796281,2768117990401,2768447777761,3044929789441,3076053086401,3425546013121,3515489241601,3996470348641,4218587089921,4995587935801,5624782786561,7493381903701,11249565573121] : List ℕ).toFinset := by
    apply grow (p := 48120983) (by decide) (gpf_cert 48120983 [2,2,53,2857,1386283,2086321] (known _ (by decide)) (by decide))
    apply grow (p := 182704573) (by decide) (gpf_cert 182704573 [7,149,9192749,48120983] (known _ (by decide)) (by decide))
    apply grow (p := 654500417) (by decide) (gpf_cert 654500417 [2,2,2,2,5,821,10733,182704573] (known _ (by decide)) (by decide))
    apply grow (p := 7589732701) (by decide) (gpf_cert 7589732701 [409,41491,654500417] (known _ (by decide)) (by decide))
    apply grow (p := 35144173133) (by decide) (gpf_cert 35144173133 [2,158017,7589732701] (known _ (by decide)) (by decide))
    apply grow (p := 509367930437) (by decide) (gpf_cert 509367930437 [17,277,35144173133] (known _ (by decide)) (by decide))
    apply grow (p := 509367930437) (by decide) (gpf_cert 509367930437 [2,2,2,2,2,3,127,3733,3636211] (known _ (by decide)) (by decide))
    apply grow (p := 509367930437) (by decide) (gpf_cert 509367930437 [5,7,97,48746365621] (known _ (by decide)) (by decide))
    apply grow (p := 509367930437) (by decide) (gpf_cert 509367930437 [2,11,37,203309473321] (known _ (by decide)) (by decide))
    apply grow (p := 1779504422401) (by decide) (gpf_cert 1779504422401 [3,31,509367930437] (known _ (by decide)) (by decide))
    apply grow (p := 1779504422401) (by decide) (gpf_cert 1779504422401 [2,2,2,2,5,69403,8531911] (known _ (by decide)) (by decide))
    apply grow (p := 1779504422401) (by decide) (gpf_cert 1779504422401 [71663,661027553] (known _ (by decide)) (by decide))
    apply grow (p := 1779504422401) (by decide) (gpf_cert 1779504422401 [2,3,23,631,544009021] (known _ (by decide)) (by decide))
    apply grow (p := 1779504422401) (by decide) (gpf_cert 1779504422401 [7,11,13,283,6301,26539] (known _ (by decide)) (by decide))
    apply grow (p := 1779504422401) (by decide) (gpf_cert 1779504422401 [2,2,227,733,2617,27197] (known _ (by decide)) (by decide))
    apply grow (p := 1779504422401) (by decide) (gpf_cert 1779504422401 [3,3,5,1052693722903] (known _ (by decide)) (by decide))
    apply grow (p := 1779504422401) (by decide) (gpf_cert 1779504422401 [2,977,32057,756253] (known _ (by decide)) (by decide))
    apply grow (p := 1779504422401) (by decide) (gpf_cert 1779504422401 [29,4129,395614013] (known _ (by decide)) (by decide))
    apply grow (p := 1973800730443) (by decide) (gpf_cert 1973800730443 [2,2,2,3,1779504422401] (known _ (by decide)) (by decide))
    apply grow (p := 1973800730443) (by decide) (gpf_cert 1973800730443 [599,142453,500509] (known _ (by decide)) (by decide))
    apply grow (p := 1973800730443) (by decide) (gpf_cert 1973800730443 [2,61,83,58393,72229] (known _ (by decide)) (by decide))
    apply grow (p := 1973800730443) (by decide) (gpf_cert 1973800730443 [3,9473,1502801159] (known _ (by decide)) (by decide))
    apply grow (p := 1973800730443) (by decide) (gpf_cert 1973800730443 [2,2,5,7,11,27732536453] (known _ (by decide)) (by decide))
    apply grow (p := 1973800730443) (by decide) (gpf_cert 1973800730443 [13,17,17,31,366697057] (known _ (by decide)) (by decide))
    apply grow (p := 2372672563201) (by decide) (gpf_cert 2372672563201 [2,3,3,1973800730443] (known _ (by decide)) (by decide))
    apply grow (p := 2372672563201) (by decide) (gpf_cert 2372672563201 [31,1146077843483] (known _ (by decide)) (by decide))
    apply grow (p := 2372672563201) (by decide) (gpf_cert 2372672563201 [2,2,89,2551,39121487] (known _ (by decide)) (by decide))
    apply grow (p := 2372672563201) (by decide) (gpf_cert 2372672563201 [3,17,1297,537112993] (known _ (by decide)) (by decide))
    apply grow (p := 2372672563201) (by decide) (gpf_cert 2372672563201 [2,5,167,521,40833971] (known _ (by decide)) (by decide))
    apply grow (p := 2372672563201) (by decide) (gpf_cert 2372672563201 [7,7,725069656081] (known _ (by decide)) (by decide))
    apply grow (p := 2372672563201) (by decide) (gpf_cert 2372672563201 [2,2,2,2,2,2,3,13,19,67,2543,4397] (known _ (by decide)) (by decide))
    apply grow (p := 2372672563201) (by decide) (gpf_cert 2372672563201 [23,1544713615129] (known _ (by decide)) (by decide))
    apply grow (p := 2372672563201) (by decide) (gpf_cert 2372672563201 [2,313,56754653591] (known _ (by decide)) (by decide))
    apply grow (p := 2372672563201) (by decide) (gpf_cert 2372672563201 [3,3,5,161783,4880119] (known _ (by decide)) (by decide))
    apply grow (p := 2372672563201) (by decide) (gpf_cert 2372672563201 [2,2,11,73,12073,916189] (known _ (by decide)) (by decide))
    apply grow (p := 2372672563201) (by decide) (gpf_cert 2372672563201 [199,8951,19945787] (known _ (by decide)) (by decide))
    apply grow (p := 2372672563201) (by decide) (gpf_cert 2372672563201 [2,3,7,373,881,1237,2081] (known _ (by decide)) (by decide))
    apply grow (p := 2372672563201) (by decide) (gpf_cert 2372672563201 [3889,19079,478831] (known _ (by decide)) (by decide))
    apply grow (p := 2372672563201) (by decide) (gpf_cert 2372672563201 [2,2,2,5,888210328699] (known _ (by decide)) (by decide))
    apply grow (p := 2372672563201) (by decide) (gpf_cert 2372672563201 [3,1289,14897,616741] (known _ (by decide)) (by decide))
    apply grow (p := 2372672563201) (by decide) (gpf_cert 2372672563201 [2,53,3181,105367403] (known _ (by decide)) (by decide))
    apply grow (p := 2372672563201) (by decide) (gpf_cert 2372672563201 [419623,84667459] (known _ (by decide)) (by decide))
    apply grow (p := 2372672563201) (by decide) (gpf_cert 2372672563201 [2,2,3,3,3,6311,52125937] (known _ (by decide)) (by decide))
    apply grow (p := 2372672563201) (by decide) (gpf_cert 2372672563201 [5,7,13,78084424501] (known _ (by decide)) (by decide))
    apply grow (p := 2372672563201) (by decide) (gpf_cert 2372672563201 [2,17,1187,12721,69203] (known _ (by decide)) (by decide))
    apply grow (p := 2372672563201) (by decide) (gpf_cert 2372672563201 [3,11,29,47,789888907] (known _ (by decide)) (by decide))
    apply grow (p := 2372672563201) (by decide) (gpf_cert 2372672563201 [2,2,2,2,2220525821747] (known _ (by decide)) (by decide))
    apply grow (p := 2372672563201) (by decide) (gpf_cert 2372672563201 [70423,504500137] (known _ (by decide)) (by decide))
    apply grow (p := 2372672563201) (by decide) (gpf_cert 2372672563201 [2,3,5,5,236856087653] (known _ (by decide)) (by decide))
    apply grow (p := 2372672563201) (by decide) (gpf_cert 2372672563201 [19,37,487,103774709] (known _ (by decide)) (by decide))
    apply grow (p := 2372672563201) (by decide) (gpf_cert 2372672563201 [2,2,7,1268871898141] (known _ (by decide)) (by decide))
    apply grow (p := 2372672563201) (by decide) (gpf_cert 2372672563201 [3,3,59,229,11681,25013] (known _ (by decide)) (by decide))
    apply grow (p := 2372672563201) (by decide) (gpf_cert 2372672563201 [2,61463,289022771] (known _ (by decide)) (by decide))
    apply grow (p := 2372672563201) (by decide) (gpf_cert 2372672563201 [5,41,317,546717137] (known _ (by decide)) (by decide))
    apply grow (p := 2372672563201) (by decide) (gpf_cert 2372672563201 [2,2,2,3,23,5483,11738659] (known _ (by decide)) (by decide))
    apply grow (p := 2372672563201) (by decide) (gpf_cert 2372672563201 [181,1123,174790361] (known _ (by decide)) (by decide))
    apply grow (p := 2372672563201) (by decide) (gpf_cert 2372672563201 [2,11,13,31,163,24584449] (known _ (by decide)) (by decide))
    apply grow (p := 2372672563201) (by decide) (gpf_cert 2372672563201 [3,7,151,11204166871] (known _ (by decide)) (by decide))
    apply grow (p := 2372672563201) (by decide) (gpf_cert 2372672563201 [2,2,5,103,17246802499] (known _ (by decide)) (by decide))
    apply grow (p := 2372672563201) (by decide) (gpf_cert 2372672563201 [4093,64661,134243] (known _ (by decide)) (by decide))
    apply grow (p := 2372672563201) (by decide) (gpf_cert 2372672563201 [2,3,3,397,739,1063,6329] (known _ (by decide)) (by decide))
    apply grow (p := 2372672563201) (by decide) (gpf_cert 2372672563201 [17,17,122935685633] (known _ (by decide)) (by decide))
    apply grow (p := 2372672563201) (by decide) (gpf_cert 2372672563201 [2,2,2,2,2,1110262910873] (known _ (by decide)) (by decide))
    apply grow (p := 2372672563201) (by decide) (gpf_cert 2372672563201 [3,5,2368560876529] (known _ (by decide)) (by decide))
    apply grow (p := 2537743796281) (by decide) (gpf_cert 2537743796281 [2,7,2372672563201] (known _ (by decide)) (by decide))
    apply grow (p := 2537743796281) (by decide) (gpf_cert 2537743796281 [67,641327,773057] (known _ (by decide)) (by decide))
    apply grow (p := 2768117990401) (by decide) (gpf_cert 2768117990401 [2,2,3,2537743796281] (known _ (by decide)) (by decide))
    apply grow (p := 2768447777761) (by decide) (gpf_cert 2768447777761 [11,2768117990401] (known _ (by decide)) (by decide))
    apply grow (p := 3044929789441) (by decide) (gpf_cert 3044929789441 [2,5,2768447777761] (known _ (by decide)) (by decide))
    apply grow (p := 3076053086401) (by decide) (gpf_cert 3076053086401 [3,3,3044929789441] (known _ (by decide)) (by decide))
    apply grow (p := 3425546013121) (by decide) (gpf_cert 3425546013121 [2,2,2,3076053086401] (known _ (by decide)) (by decide))
    apply grow (p := 3515489241601) (by decide) (gpf_cert 3515489241601 [7,3425546013121] (known _ (by decide)) (by decide))
    apply grow (p := 3996470348641) (by decide) (gpf_cert 3996470348641 [2,3,3515489241601] (known _ (by decide)) (by decide))
    apply grow (p := 4218587089921) (by decide) (gpf_cert 4218587089921 [5,3996470348641] (known _ (by decide)) (by decide))
    apply grow (p := 4995587935801) (by decide) (gpf_cert 4995587935801 [2,2,4218587089921] (known _ (by decide)) (by decide))
    apply grow (p := 5624782786561) (by decide) (gpf_cert 5624782786561 [3,4995587935801] (known _ (by decide)) (by decide))
    apply grow (p := 7493381903701) (by decide) (gpf_cert 7493381903701 [2,5624782786561] (known _ (by decide)) (by decide))
    exact terminal_set (p := 11249565573121) (f := 84297291090297519315242519) (c := 7493381903701) (known _ (by decide)) (by decide) (by decide) (by decide)
  unfold a
  rw [value]
  decide

end GpfRecord

theorem OMA.solution : OMA.R_oeis_a356428_R1.H1 := by
  intro B hb
  refine ⟨84297291090297519315242596, ?_⟩
  rw [GpfRecord.record22]
  omega
