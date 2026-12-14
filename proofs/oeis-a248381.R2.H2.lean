import OMAReductions.R_oeis_a248381_R2

-- Step oeis-a248381.R2.H2 of reduction oeis-a248381.R2.
-- The body below is the ACCEPTED root proof proofs/oeis-a248381.lean vendored verbatim, except: line 1 is the
-- reduction import (the root imported OMAStatements.S_oeis_a248381, which the reduction imports); and its final theorem is renamed (OMA.solution -> oma_root_main_oeis_a248381).
-- The step is derived from the root proof in the tail after it. All credit for the proof goes
-- to its authors. Assembled by @poyih (Claude Code, claude-opus-5-5).

-- Problem: oeis-a248381
-- Credit: @FahadSirafy

/-!
# Positions of the multiples of three in OEIS A247665

This proof works directly with the greedy sequence starting at 2.
It adapts the record and prime-counting arguments from our work on
A354159 and A354255 to the new sequence and a different prime.

A candidate surviving a pair of choices must exceed all past values
if it is coprime to the dropped term and earlier terms have at most
two distinct prime factors. Bounds for the prime-counting function
give many possible partners for a prime missing from the window.
This closes the induction on the number of prime factors.

At position 1855 the value is 3 * 193, with 3^7 still unused. Keeping
a suitable unused power of 3 in reserve forces another multiple at
each successive position 2*j+1. Coprimality excludes the intervening
positions. The finite calculations, including 3071 greedy choices,
are checked by the kernel.

Statement by Sudharsan Rajendiran. Background: OEIS A247665 and A248381,
the project notes by @KishanBagaria and the proposed subdivision in
PR 216207. No reduction or proposed substep is imported.
Developed with ChatGPT for Fahad Sirafy.
-/

/-! ## Greedy construction, spacing, divisors and record values -/

section
open OMA.S_oeis_a248381
namespace TwoUp

noncomputable abbrev A247665 := OMA.S_oeis_a248381.a

def OK (n m : ℕ) : Prop :=
  2 ≤ m ∧ (∀ i : ℕ, 0 < i → i ≤ n → A247665 i ≠ m) ∧
    ∀ i : ℕ, 0 < i → i ≤ n → n < 2*i → Nat.Coprime m (A247665 i)

noncomputable def build : ℕ → List ℕ
  | 0 => []
  | n+1 => terms n

lemma build_succ (n : ℕ) : build (n+1) = build n ++ [OMA.S_oeis_a248381.next (build n)] := by
  cases n with
  | zero =>
    have h : OMA.S_oeis_a248381.next [] = 2 := by
      unfold OMA.S_oeis_a248381.next
      apply le_antisymm
      · exact Nat.sInf_le ⟨le_rfl,by simp,by simp⟩
      · exact le_csInf ⟨2,le_rfl,by simp,by simp⟩ fun _ hm => hm.1
    rw [show build 0 = [] by rfl,h]
    rfl
  | succ n => simp only [build,terms]

lemma build_length (n : ℕ) : (build n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [build_succ, ih]

lemma build_entry (n i : ℕ) (hi : i < (build n).length) : (build n)[i] = A247665 (i+1) := by
  rw [build_length] at hi
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : i < n
    · simp only [build_succ, List.getElem_append_left (show i < (build n).length by rw [build_length]; exact h)]
      exact ih (by rw [build_length]; exact h) h
    · have he : n = i := by omega
      subst n
      have ha : A247665 (i+1) = (build (i+1)).getLastD 0 := by rfl
      rw [ha, List.getLastD_eq_getLast?,List.getLast?_eq_getElem?,build_length,Nat.add_sub_cancel,
        List.getElem?_eq_getElem (by rw [build_length];omega)]
      rfl

lemma mem_build_drop (n d m : ℕ) :
    m ∈ (build n).drop d ↔ ∃ i : ℕ, d < i ∧ i ≤ n ∧ A247665 i = m := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [List.getElem_drop, build_entry]
    rw [List.length_drop, build_length] at hj
    exact ⟨d+j+1, by omega, by omega, rfl⟩
  · rintro ⟨i, hd, hi, rfl⟩
    refine ⟨i-d-1, by rw [List.length_drop, build_length]; omega, ?_⟩
    rw [List.getElem_drop, build_entry, show d+(i-d-1)+1 = i by omega]

lemma greedy_sInf (n : ℕ) : A247665 (n+1) = sInf {m | OK n m} := by
  change (build (n+1)).getLastD 0 = _
  rw [build_succ,List.getLastD_concat]
  unfold OMA.S_oeis_a248381.next
  congr 1
  ext m
  simp only [Set.mem_ofPred_eq, OK]
  have hm : m ∈ build n ↔ ∃ i : ℕ, 0 < i ∧ i ≤ n ∧ A247665 i = m := by
    simpa using mem_build_drop n 0 m
  rw [hm]
  refine and_congr_right fun _ => and_congr ?_ ?_
  · simp only [not_exists, not_and]
  · constructor
    · intro h i hi hin hw
      have hlen := build_length n
      have hi' : i-1 < (build n).length := by omega
      have w := h (i-1) hi' (by omega)
      rw [List.getD_eq_getElem _ _ hi',build_entry, Nat.sub_add_cancel hi] at w
      exact w
    · intro h i hi hw
      rw [List.getD_eq_getElem _ _ hi,build_entry]
      have := build_length n
      exact h (i+1) (by omega) (by omega) (by omega)

lemma chosen (n : ℕ) : IsLeast {m | OK n m} (A247665 (n+1)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨p, hp, hp'⟩ := Nat.exists_infinite_primes ((build n).sum + 1)
    have hlt (i : ℕ) (hi : 0 < i) (hin : i ≤ n) : A247665 i < p := by
      have hm : A247665 i ∈ (build n).drop 0 := (mem_build_drop _ _ _).mpr ⟨i, hi, hin, rfl⟩
      rw [List.drop_zero] at hm
      exact lt_of_le_of_lt (List.le_sum_of_mem hm) hp
    have hok : OK n p := by
      refine ⟨hp'.two_le, fun i hi hin => (hlt i hi hin).ne, ?_⟩
      intro i hi hin _
      have hpos : 0 < A247665 i := by
        cases i with
        | zero => omega
        | succ j => exact lt_of_lt_of_le (by decide : 0 < 2) (ih j (by omega)).1.1
      exact hp'.coprime_iff_not_dvd.mpr fun h => (hlt i hi hin).not_ge (Nat.le_of_dvd hpos h)
    rw [greedy_sInf]
    exact ⟨Nat.sInf_mem ⟨p, hok⟩, fun _ hm => Nat.sInf_le hm⟩

lemma first : A247665 1 = 2 := by rfl

lemma twoTerm {n : ℕ} (hn : 0 < n) : 2 ≤ A247665 n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact (chosen k).1.1

lemma posTerm {n : ℕ} (hn : 0 < n) : 0 < A247665 n :=
  lt_of_lt_of_le (by decide : 0 < 2) (twoTerm hn)

lemma different {i j : ℕ} (hi : 0 < i) (hij : i < j) : A247665 i ≠ A247665 j := by
  cases j with
  | zero => omega
  | succ j => exact (chosen j).1.2.1 i hi (by omega)

lemma spacing {i j d : ℕ} (hi : 0 < i) (hij : i < j) (hd : 1 < d)
    (di : d ∣ A247665 i) (dj : d ∣ A247665 j) : 2*i < j := by
  by_contra! hh
  cases j with
  | zero => omega
  | succ j =>
    exact Nat.not_coprime_of_dvd_of_dvd hd dj di
      ((chosen j).1.2.2 i hi (by omega) (by omega))

lemma divisorOccurs {n d : ℕ} (hn : 0 < n) (hd : 2 ≤ d) (dv : d ∣ A247665 n) :
    ∃ i, 0 < i ∧ i ≤ n ∧ A247665 i = d := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  by_contra! h
  have good : OK k d := by
    exact ⟨hd, fun i hi h' => h i hi (by omega), fun i hi hi' hi'' =>
      Nat.Coprime.coprime_dvd_left dv ((chosen k).1.2.2 i hi hi' hi'')⟩
  exact h _ hn le_rfl (le_antisymm ((chosen k).2 good) (Nat.le_of_dvd (posTerm hn) dv))

lemma primeIndex {n : ℕ} (hn : 0 < n) (hp : (A247665 n).Prime) : n ≤ A247665 n := by
  have hl : ∀ i, 0 < i → i ≤ n → A247665 i ≤ A247665 n := by
    intro i hi hin
    rcases eq_or_lt_of_le hin with rfl|hlt
    · exact le_rfl
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    apply (chosen k).2
    refine ⟨hp.two_le, fun j hj hjk => different hj (by omega), ?_⟩
    intro j hj hjk _
    apply hp.coprime_iff_not_dvd.mpr
    intro dv
    obtain ⟨r,hr,hrj,he⟩ := divisorOccurs hj hp.two_le dv
    exact different hr (by omega) he
  have hc : (Finset.Icc 1 n).card ≤ (Finset.Icc 1 (A247665 n)).card := by
    apply Finset.card_le_card_of_injOn A247665
    · intro i h
      obtain ⟨i1,i2⟩ := Finset.mem_Icc.mp h
      exact Finset.mem_Icc.mpr ⟨posTerm i1, hl i i1 i2⟩
    · intro i h j h' e
      obtain ⟨i1,_⟩ := Finset.mem_Icc.mp h
      obtain ⟨j1,_⟩ := Finset.mem_Icc.mp h'
      rcases lt_trichotomy i j with hij|he|hji
      · exact (different i1 hij e).elim
      · exact he
      · exact (different j1 hji e.symm).elim
  simpa [Nat.card_Icc] using hc

def Fresh (i d : ℕ) : Prop := ∀ j, 0 < j → j ≤ i → A247665 j ≠ d

end TwoUp
end

section
open OMA.S_oeis_a248381
namespace TwoUp

def Thin (j : ℕ) : Prop :=
  ∀ x y z : ℕ, Nat.Coprime x y → Nat.Coprime x z → Nat.Coprime y z →
    Nat.Coprime x (A247665 j) ∨ Nat.Coprime y (A247665 j) ∨ Nat.Coprime z (A247665 j)

lemma rec_back {j m : ℕ} (h : OK (2*j+1) m) : OK (2*j) m := by
  exact ⟨h.1, fun i hi hn => h.2.1 i hi (by omega),
    fun i hi hn hd => h.2.2 i hi (by omega) (by omega)⟩

lemma rec_all_lt {j m : ℕ} (t : ∀ i : ℕ, 0 < i → i ≤ j → Thin i)
    (h : OK (2*j) m) (h' : Nat.Coprime m (A247665 j)) :
    ∀ i : ℕ, 0 < i → i ≤ 2*j → A247665 i < m := by
  induction j generalizing m with
  | zero => omega
  | succ j ih =>
    rw [show 2 * (j+1) = 2*j+1+1 by omega] at h
    have hm : OK (2*j+1) m := by
      refine ⟨h.1, fun i hi hn => h.2.1 i hi (by omega), ?_⟩
      intro i hi hn hd
      by_cases he : i = j+1
      · exact he.symm ▸ h'
      · exact h.2.2 i hi (by omega) (by omega)
    have hx : OK (2*j) (A247665 (2*j+1)) := (chosen _).1
    have hy : OK (2*j+1) (A247665 (2*j+1+1)) := (chosen _).1
    have hxm : A247665 (2*j+1) < m :=
      lt_of_le_of_ne ((chosen _).2 (rec_back hm)) (h.2.1 _ (by omega) (by omega))
    have hym : A247665 (2*j+1+1) < m :=
      lt_of_le_of_ne ((chosen _).2 hm) (h.2.1 _ (by omega) (by omega))
    intro i hi hin
    by_cases he : i = 2*j+1+1
    · exact he.symm ▸ hym
    by_cases he' : i = 2*j+1
    · exact he'.symm ▸ hxm
    have hj : 0 < j := by omega
    have hint := t j hj (by omega) m (A247665 (2*j+1)) (A247665 (2*j+1+1))
      (hm.2.2 _ (by omega) (by omega) (by omega))
      (h.2.2 _ (by omega) (by omega) (by omega))
      (hy.2.2 _ (by omega) (by omega) (by omega)).symm
    have tt : ∀ k : ℕ, 0 < k → k ≤ j → Thin k := fun k hk hk' => t k hk (by omega)
    rcases hint with ht | ht | ht
    · exact ih tt (rec_back hm) ht i hi (by omega)
    · exact (ih tt hx ht i hi (by omega)).trans hxm
    · exact (ih tt (rec_back hy) ht i hi (by omega)).trans hym

lemma record {j m : ℕ} (t : ∀ i : ℕ, 0 < i → i ≤ j → Thin i)
    (h : OK (2*j) m) (h' : Nat.Coprime m (A247665 j)) : 2*j < m := by
  have hc : (Finset.Icc 1 (2*j)).card ≤ (Finset.Ico 1 m).card := by
    apply Finset.card_le_card_of_injOn A247665
    · intro i hi
      obtain ⟨hpos, hi'⟩ := Finset.mem_Icc.mp hi
      exact Finset.mem_Ico.mpr ⟨posTerm hpos, rec_all_lt t h h' i hpos hi'⟩
    · intro i hi k hk he
      obtain ⟨hi, _⟩ := Finset.mem_Icc.mp hi
      obtain ⟨hk, _⟩ := Finset.mem_Icc.mp hk
      rcases lt_trichotomy i k with hlt | heq | hlt
      · exact (different hi hlt he).elim
      · exact heq
      · exact (different hk hlt he.symm).elim
  rw [Nat.card_Icc, Nat.card_Ico] at hc
  have := h.1
  omega

end TwoUp
end

section
open OMA.S_oeis_a248381
namespace TwoUp

noncomputable def V (j : ℕ) : ℕ := (Finset.Icc 1 (2*j)).sup A247665
noncomputable def X (j : ℕ) : ℕ := Nat.sqrt (V j)
def Few (n : ℕ) : Prop := (A247665 n).primeFactors.card ≤ 2
def Free (j p : ℕ) : Prop :=
  ∀ i : ℕ, j ≤ i → i ≤ 2*j → ¬p ∣ A247665 i

lemma leV {j i : ℕ} (hi : 0 < i) (h : i ≤ 2*j) : A247665 i ≤ V j :=
  Finset.le_sup (f := A247665) (Finset.mem_Icc.mpr ⟨hi,h⟩)

end TwoUp
end

section
open OMA.S_oeis_a248381
namespace TwoUp

lemma multBound (p : ℕ) (hp : p.Prime) (n : ℕ) :
    2^((Finset.Icc 1 n).filter (fun i => p ∣ A247665 i)).card ≤ n+1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let S := (Finset.Icc 1 n).filter (fun i => p ∣ A247665 i)
    change 2^S.card ≤ n+1
    by_cases h : S.Nonempty
    · let k := S.max' h
      have hk : k ∈ S := S.max'_mem h
      obtain ⟨hk',hd⟩ := Finset.mem_filter.mp hk
      obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hk'
      have sub : S.erase k ⊆ (Finset.Icc 1 ((k-1)/2)).filter (fun i => p ∣ A247665 i) := by
        intro i hi
        obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hi
        have hle : i ≤ k := Finset.le_max' S i hmem
        obtain ⟨hi',d⟩ := Finset.mem_filter.mp hmem
        obtain ⟨i1,_⟩ := Finset.mem_Icc.mp hi'
        have := spacing i1 (lt_of_le_of_ne hle hne) hp.one_lt d hd
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨i1,by omega⟩,d⟩
      have le := (Nat.pow_le_pow_right (by decide : 0 < 2) (Finset.card_le_card sub)).trans
        (ih ((k-1)/2) (by omega))
      rw [← Finset.card_erase_add_one hk,pow_succ]
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty,pow_zero]
      omega

lemma usedBound (j p : ℕ) (hp : p.Prime) :
    ((Finset.Icc 1 (2*j+1)).filter (fun i => p ∣ A247665 i)).card ≤ Nat.log 2 (2*j+2) :=
  (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (multBound p hp (2*j+1))
end TwoUp
end

section
open OMA.S_oeis_a248381
namespace TwoUp

lemma primeBefore {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hlt : p ≤ A247665 n) :
    ∃ i, 0 < i ∧ i ≤ n ∧ A247665 i = p := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  by_contra! no
  have ok : OK k p := by
    refine ⟨hp.two_le,fun i hi hi' => no i hi (by omega),?_⟩
    intro i hi hi' _
    apply hp.coprime_iff_not_dvd.mpr
    intro d
    obtain ⟨r,hr,hr',eq⟩ := divisorOccurs hi hp.two_le d
    exact no r hr (by omega) eq
  exact no _ hn le_rfl (le_antisymm ((chosen k).2 ok) hlt)

lemma vCount {j : ℕ} (hj : 2 ≤ j) :
    j+1 ≤ Nat.primeCounting (V j) ∧ Nat.primeCounting (V j) ≤ 2*j := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  have pf (i : ℕ) (hi : j ≤ i) : (A247665 i).minFac.Prime :=
    Nat.minFac_prime (by have := twoTerm (n:=i) (by omega); omega)
  constructor
  · have hc : (Finset.Icc j (2*j)).card ≤ (Nat.primesLE (V j)).card := by
      apply Finset.card_le_card_of_injOn (fun i => (A247665 i).minFac)
      · intro i h
        obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp h
        exact Nat.mem_primesLE.mpr ⟨(Nat.minFac_le (posTerm (by omega))).trans (leV (by omega) hu),pf i hl⟩
      · intro i hi k hk e
        obtain ⟨hi,hi'⟩ := Finset.mem_Icc.mp hi
        obtain ⟨hk,hk'⟩ := Finset.mem_Icc.mp hk
        change (A247665 i).minFac = (A247665 k).minFac at e
        have d : (A247665 i).minFac ∣ A247665 k := e.symm ▸ Nat.minFac_dvd (A247665 k)
        have d' := Nat.minFac_dvd (A247665 i)
        rcases lt_trichotomy i k with h|h|h
        · have := spacing (by omega) h (pf i hi).one_lt d' d
          omega
        · exact h
        · have := spacing (by omega) h (pf i hi).one_lt d d'
          omega
    rw [Nat.card_Icc] at hc
    omega
  · have ne : (Finset.Icc 1 (2*j)).Nonempty :=
      ⟨1,Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩⟩
    obtain ⟨i,hi,e⟩ := Finset.exists_mem_eq_sup _ ne A247665
    obtain ⟨hi,hi'⟩ := Finset.mem_Icc.mp hi
    have hs : Nat.primesLE (V j) ⊆ (Finset.Icc 1 (2*j)).image A247665 := by
      intro p h
      obtain ⟨hl,hp⟩ := Nat.mem_primesLE.mp h
      obtain ⟨k,hk,hk',eq⟩ := primeBefore hi hp (hl.trans_eq e)
      exact Finset.mem_image.mpr ⟨k,Finset.mem_Icc.mpr ⟨hk,hk'.trans hi'⟩,eq⟩
    have hc := (Finset.card_le_card hs).trans Finset.card_image_le
    simpa [Nat.card_Icc] using hc

end TwoUp
end

/-! ## Interval bounds and induction data -/

section
open OMA.S_oeis_a248381
namespace TwoUp.Proof

def NoPair (n : ℕ) : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p < q → q ≤ 49 → p ∣ A247665 n → q ∣ A247665 n → False

def Starts : Prop :=
  (∀ n : ℕ, 0 < n → n ≤ 3071 → Few n) ∧
  (∀ n : ℕ, 1535 ≤ n → n ≤ 3071 → NoPair n) ∧
  25600 ≤ V 1535 ∧
  (∀ n : ℕ, 13 < n → n ≤ 1855 → (3 ∣ A247665 n ↔
    n = 28 ∨ n = 57 ∨ n = 115 ∨ n = 231 ∨ n = 463 ∨ n = 927 ∨ n = 1855)) ∧
  A247665 1855 = 579 ∧ Fresh 1855 2187

noncomputable def Y (j : ℕ) : ℕ :=
  if X j < 243 then min 728 (16*X j/5) else if X j < 3087 then 3*X j else 7*X j

def Bounds : Prop := ∀ j : ℕ, 1535 ≤ j →
  160 ≤ X j ∧ Y j < j ∧
  2*Nat.primeCounting (X j) + Nat.log 2 (2*j+2) + 2 < Nat.primeCounting (Y j) ∧
  (if X j < 2048 then 16 else 49) * (j+1) ≤ 6*V j

def Partners : Prop :=
  ∀ j : ℕ, 1535 ≤ j → ∀ p : ℕ, p.Prime → ∀ n : ℕ, 2*j ≤ n → n ≤ 2*j+1 →
    (n = 2*j+1 → Few (2*j+1)) →
    ∃ s : ℕ, s.Prime ∧ X j < s ∧ s ≤ Y j ∧ Free j s ∧
      (n = 2*j+1 → ¬ s ∣ A247665 (2*j+1)) ∧ Fresh n (p*s)

lemma yLe (j : ℕ) : Y j ≤ 7*X j := by
  unfold Y
  split_ifs <;> omega

lemma yLow {j : ℕ} (hx : 160 ≤ X j) : 49*Y j ≤ V j := by
  apply le_trans _ (Nat.sqrt_le (V j))
  change 49 * Y j ≤ X j * X j
  unfold Y
  split_ifs with a b
  · have h : 49*min 728 (16*X j / 5) ≤ 160*X j := by omega
    exact h.trans (Nat.mul_le_mul_right (X j) hx)
  · nlinarith
  · nlinarith

end TwoUp.Proof
end

/-! ## Explicit estimates via Chebyshev functions -/

section
open Real
namespace TwoUp

lemma pi_simple (n : ℕ) : 3 * n.primeCounting ≤ n + 9 := by
  have h : Nat.primeCounting 6 = 3 := by decide
  by_cases h6 : n < 6
  · have := Nat.monotone_primeCounting h6.le
    omega
  have h' := Nat.primeCounting_add_le (a:=6) (k:=6) (by decide) le_rfl (n-6)
  rw [show 6 + (n - 6) = n by omega, h, show Nat.totient 6 = 2 by decide] at h'
  omega

lemma pi_integral (y : ℝ) (hy : 2 ≤ y) :
    (∫ t in (2:ℝ)..y, (Nat.primeCounting ⌊t⌋₊ : ℝ) / t) ≤ y/3 + 3 * log y := by
  have hpos (t : ℝ) (ht : t ∈ Set.uIcc 2 y) : 0 < t := by
    rw [Set.uIcc_of_le hy] at ht
    linarith [ht.1]
  have hi : ContinuousOn (fun t : ℝ => t⁻¹) (Set.uIcc 2 y) :=
    continuousOn_id.inv₀ (fun t ht => (hpos t ht).ne')
  have hm : Monotone (fun t : ℝ => (Nat.primeCounting ⌊t⌋₊ : ℝ)) :=
    fun _ _ h => Nat.cast_le.mpr (Nat.monotone_primeCounting (Nat.floor_mono h))
  have hp : IntervalIntegrable (fun t : ℝ => (Nat.primeCounting ⌊t⌋₊ : ℝ) / t)
      MeasureTheory.volume 2 y := by
    simp_rw [div_eq_mul_inv]
    exact hm.intervalIntegrable.mul_continuousOn hi
  have hh : IntervalIntegrable (fun t : ℝ => 3 * t⁻¹) MeasureTheory.volume 2 y :=
    (continuousOn_const.mul hi).intervalIntegrable
  have maj : (∫ t in (2:ℝ)..y, (Nat.primeCounting ⌊t⌋₊ : ℝ) / t) ≤
      ∫ t in (2:ℝ)..y, (1:ℝ)/3 + 3 * t⁻¹ := by
    refine intervalIntegral.integral_mono_on hy hp (intervalIntegrable_const.add hh) ?_
    intro t ht
    have ht' : 0 < t := by linarith [ht.1]
    have h : 3 * (Nat.primeCounting ⌊t⌋₊ : ℝ) ≤ (⌊t⌋₊ : ℝ) + 9 := by
      exact_mod_cast pi_simple ⌊t⌋₊
    have hf := Nat.floor_le ht'.le
    change (Nat.primeCounting ⌊t⌋₊ : ℝ)/t ≤ (1:ℝ)/3 + 3 * t⁻¹
    field_simp
    linarith
  rw [intervalIntegral.integral_add intervalIntegrable_const hh, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, integral_inv (by
        rw [Set.uIcc_of_le hy]; simp), smul_eq_mul, Real.log_div (by linarith) (by norm_num)] at maj
  linarith [Real.log_two_gt_d9]

lemma log_aux {y : ℝ} (hy : 512 ≤ y) : 6 < log y ∧ 80 * log y < y ∧ 13 * log y ^ 2 ≤ y := by
  have h0 : 0 < y := by linarith
  have h := Real.log_le_log (by norm_num : (0:ℝ) < 2^9) (show (2:ℝ)^9 ≤ y by linarith)
  rw [Real.log_pow] at h
  norm_num at h
  have lo : 6 < log y := by linarith [Real.log_two_gt_d9]
  have he : Real.log 512 < 6.25 := by
    rw [show (512:ℝ) = 2^9 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  have hs := Real.log_le_sub_one_of_pos (show 0 < y/512 by positivity)
  rw [Real.log_div h0.ne' (by norm_num)] at hs
  have hl : 1 ≤ Real.sqrt (y/512) := Real.one_le_sqrt.mpr (by linarith)
  have h2 := Real.log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one hl)
  rw [Real.log_sqrt (by positivity), Real.log_div h0.ne' (by norm_num)] at h2
  have h3 : Real.log y ≤ 6.25 * Real.sqrt (y/512) := by linarith
  have h4 := pow_le_pow_left₀ (by linarith : 0 ≤ Real.log y) h3 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at h4
  exact ⟨lo, by linarith, by linarith⟩

lemma pi_upper (x : ℕ) (hx : 512 ≤ x) : (Nat.primeCounting x : ℝ)*Real.log x < 1.8*x := by
  have hx' : (512:ℝ) ≤ x := by exact_mod_cast hx
  have h : (2:ℝ) ≤ x := by linarith
  have hθ := Chebyshev.theta_eq_primeCounting_mul_log_sub_integral h
  rw [Nat.floor_natCast] at hθ
  have hθ' := Chebyshev.theta_le_log4_mul_x (by positivity : (0:ℝ) ≤ x)
  rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow] at hθ'
  norm_num at hθ'
  have hlo := (log_aux hx').2.1
  linarith only [hlo, hx', hθ', hθ, pi_integral x h,
    mul_le_mul_of_nonneg_right Real.log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) x)]

lemma count16 (v : ℕ) (hv : 100000 ≤ v) :
    16 * v.sqrt < Nat.primeCounting v := by
  have hp : (100000:ℝ) ≤ v := by exact_mod_cast hv
  have hs : (316:ℝ) ≤ Real.sqrt v := Real.le_sqrt_of_sq_le (by linarith)
  have hs0 : (0:ℝ) < Real.sqrt v := by linarith
  have hu : 25 * Real.log v < Real.sqrt v := by
    have hh := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt v / 2^8 by positivity)
    rw [Real.log_div hs0.ne' (by positivity),Real.log_sqrt (by positivity),Real.log_pow] at hh
    norm_num at hh
    linarith [Real.log_two_lt_d9]
  have hl := Chebyshev.pi_ge v
  have hpos := Real.log_pos (show (1:ℝ) < v by linarith)
  have hr : (v.sqrt : ℝ) ≤ Real.sqrt v := by
    apply Real.le_sqrt_of_sq_le
    rw [sq]
    exact_mod_cast Nat.sqrt_le v
  have hh := Real.log_le_log (show (0:ℝ) < v + 1 by positivity) (show (v:ℝ) + 1 ≤ 2 * v by linarith)
  rw [Real.log_mul (by norm_num) (by linarith)] at hh
  have hs1 := Real.sq_sqrt (show 0 ≤ (v:ℝ) by positivity)
  have hs2 : Real.sqrt v ≤ v := by nlinarith
  have he : 16 * (v.sqrt : ℝ) < (Nat.primeCounting v : ℝ) := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 16)) ?_
    apply lt_of_lt_of_le _ hl
    rw [lt_div_iff₀ hpos]
    nlinarith only [mul_lt_mul_of_pos_left hu hs0,hs1,hs2,hu,hh,Real.log_two_lt_d9,
      mul_lt_mul_of_pos_left Real.log_two_gt_d9 (show (0:ℝ) < v by linarith),hp]
  exact_mod_cast he

lemma log_index (x : ℕ) (hx : 512 ≤ x) : (Nat.log 2 ((x+1)^2) : ℝ) ≤ 4 * Real.log x := by
  have hx' : (512:ℝ) ≤ x := by exact_mod_cast hx
  have hp : (0:ℝ) < x := by linarith
  have hr := (log_aux hx').1
  have hpow : (2:ℝ)^Nat.log 2 ((x+1)^2) ≤ ((x:ℝ)+1)^2 := by
    exact_mod_cast Nat.pow_log_le_self 2 (show (x+1)^2 ≠ 0 by positivity)
  have hm := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hm
  norm_num at hm
  have hh := Real.log_le_log (show (0:ℝ) < x + 1 by positivity) (show (x:ℝ) + 1 ≤ 2 * x by linarith)
  rw [Real.log_mul (by norm_num) hp.ne'] at hh
  linarith [Real.log_two_lt_d9, mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
    (Nat.cast_nonneg (α := ℝ) (Nat.log 2 ((x+1)^2)))]

lemma lower_gap (x k : ℕ) (r d : ℝ) (hx : 512 ≤ x)
    (hk : 2 ≤ k) (hk' : k ≤ 8)
    (dpos : 0 < d) (hlog : Real.log (k*x : ℝ) ≤ d * Real.log x)
    (hkbig : r*d+0.03 < (k : ℝ)*0.693) :
    r * x < (Nat.primeCounting (k*x) : ℝ) * Real.log x := by
  have hx' : (512:ℝ) ≤ x := by exact_mod_cast hx
  have hk1 : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hk2 : (k:ℝ) ≤ 8 := by exact_mod_cast hk'
  have hpos : (0:ℝ) < x := by linarith
  have hl := Chebyshev.pi_ge (k*x)
  rw [Nat.cast_mul] at hl
  have hi : 0 < Real.log (k*x : ℝ) := Real.log_pos (by nlinarith)
  have hle := (div_le_iff₀ hi).mp hl
  have ha := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) (Nat.primeCounting (k*x)))
  have hL := Real.log_le_log (show (0:ℝ) < k*x+1 by positivity) (show (k*x:ℝ)+1 ≤ 2^4*x by nlinarith)
  rw [Real.log_mul (by norm_num) hpos.ne', Real.log_pow] at hL
  norm_num at hL
  have hL' : Real.log (k*x+1 : ℝ) ≤ 0.03 * x := by
    linarith [(log_aux hx').2.1,Real.log_two_lt_d9]
  have h2 : (0.693:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h3 := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ k*x by positivity)
  apply lt_of_mul_lt_mul_left _ dpos.le
  linarith only [mul_lt_mul_of_pos_right hkbig hpos,hle,h3,ha,hL']

lemma finish_gap (x k : ℕ) (r : ℝ) (hx : 512 ≤ x)
    (hr : r * x < (Nat.primeCounting (k*x) : ℝ) * Real.log x)
    (hclose : (4 * Real.log x + 4) * Real.log x ≤ (r - 3.6) * x) :
    2 * Nat.primeCounting x + Nat.log 2 ((x+1)^2) + 4 < Nat.primeCounting (k*x) := by
  have lp := (log_aux (show (512:ℝ) ≤ x by exact_mod_cast hx)).1
  have hu := pi_upper x hx
  have lg := mul_le_mul_of_nonneg_right (log_index x hx) (by linarith : 0 ≤ Real.log x)
  have le : 2 * (Nat.primeCounting x : ℝ) + (Nat.log 2 ((x+1)^2) : ℝ) + 4 <
      (Nat.primeCounting (k*x) : ℝ) := by
    apply lt_of_mul_lt_mul_right _ (by linarith : 0 ≤ Real.log x)
    linarith only [hu,hr,lg,hclose]
  exact_mod_cast le

lemma count7 (x : ℕ) (hx : 2048 ≤ x) :
    2 * Nat.primeCounting x + Nat.log 2 ((x+1)^2) + 4 < Nat.primeCounting (7*x) := by
  have hx' : (2048:ℝ) ≤ x := by exact_mod_cast hx
  have h0 : 0 < (x:ℝ) := by linarith
  have h := Real.log_le_log (by norm_num : (0:ℝ) < 2^11) (show (2:ℝ)^11 ≤ x by linarith)
  rw [Real.log_pow] at h
  norm_num at h
  have lo : 7 < Real.log x := by linarith [Real.log_two_gt_d9]
  have hr : Real.log ((7:ℕ)*x : ℝ) ≤ (14/11) * Real.log x := by
    rw [Real.log_mul (by norm_num) h0.ne']
    have h7 := Real.log_le_log (by norm_num : (0:ℝ) < ((7:ℕ):ℝ)) (show ((7:ℕ):ℝ) ≤ (2:ℝ)^3 by norm_num)
    rw [Real.log_pow] at h7
    norm_num at h7 ⊢
    linarith
  have he : Real.log 2048 < 7.8 := by
    rw [show (2048:ℝ) = 2^11 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  have hl : 1 ≤ Real.sqrt (x/2048) := Real.one_le_sqrt.mpr (by linarith)
  have h2 := Real.log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one hl)
  rw [Real.log_sqrt (by positivity), Real.log_div h0.ne' (by norm_num)] at h2
  have h3 : Real.log x ≤ 7.8 * Real.sqrt (x/2048) := by linarith
  have h4 := pow_le_pow_left₀ (by linarith : 0 ≤ Real.log x) h3 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at h4
  have hx512 : 512 ≤ x := by omega
  apply finish_gap x 7 3.75 hx512
    (lower_gap x 7 3.75 (14/11) hx512 (by decide) (by decide) (by norm_num) hr (by norm_num))
  nlinarith only [h4,lo,mul_le_mul_of_nonneg_right lo.le (show 0 ≤ Real.log x by linarith)]

end TwoUp
end

section
open Real OMA.S_oeis_a248381
namespace TwoUp.Proof

lemma count7lower (v : ℕ) (hv : 25600 ≤ v) :
    7 * v.sqrt < Nat.primeCounting v := by
  have hp : (25600:ℝ) ≤ v := by exact_mod_cast hv
  have hs : (160:ℝ) ≤ Real.sqrt v := Real.le_sqrt_of_sq_le (by linarith)
  have hs0 : (0:ℝ) < Real.sqrt v := by linarith
  have hu : 13 * Real.log v < Real.sqrt v := by
    have hh := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt v / 2^7 by positivity)
    rw [Real.log_div hs0.ne' (by positivity),Real.log_sqrt (by positivity),Real.log_pow] at hh
    norm_num at hh
    linarith [Real.log_two_lt_d9]
  have hl := Chebyshev.pi_ge v
  have hpos := Real.log_pos (show (1:ℝ) < v by linarith)
  have hr : (v.sqrt : ℝ) ≤ Real.sqrt v := by
    apply Real.le_sqrt_of_sq_le
    rw [sq]
    exact_mod_cast Nat.sqrt_le v
  have hh := Real.log_le_log (show (0:ℝ) < v + 1 by positivity) (show (v:ℝ) + 1 ≤ 2 * v by linarith)
  rw [Real.log_mul (by norm_num) (by linarith)] at hh
  have hs1 := Real.sq_sqrt (show 0 ≤ (v:ℝ) by positivity)
  have hs2 : Real.sqrt v ≤ v := by nlinarith
  have he : 7 * (v.sqrt : ℝ) < (Nat.primeCounting v : ℝ) := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 7)) ?_
    apply lt_of_lt_of_le _ hl
    rw [lt_div_iff₀ hpos]
    nlinarith only [mul_lt_mul_of_pos_left hu hs0,hs1,hs2,hu,hh,Real.log_two_lt_d9,
      mul_lt_mul_of_pos_left Real.log_two_gt_d9 (show (0:ℝ) < v by linarith),hp]
  exact_mod_cast he

lemma smallV {v j : ℕ} (hv : 25600 ≤ v) (hl : j+1 ≤ Nat.primeCounting v) :
    16 * (j+1) ≤ 6*v := by
  have hu := pi_upper v (by omega)
  have h0 : (25600:ℝ) ≤ v := by exact_mod_cast hv
  have he := Real.log_le_log (by norm_num : (0:ℝ) < 2^14) (show (2:ℝ)^14 ≤ v by linarith)
  rw [Real.log_pow] at he
  norm_num at he
  have he' : 9 ≤ Real.log v := by linarith [Real.log_two_gt_d9]
  have hj : (j:ℝ)+1 ≤ Nat.primeCounting v := by exact_mod_cast hl
  have hg := mul_le_mul_of_nonneg_left he' (Nat.cast_nonneg (α := ℝ) v.primeCounting)
  have : 16 * ((j:ℝ)+1) ≤ 6 * v := by linarith
  exact_mod_cast this

lemma largeV {v j : ℕ} (hv : 4194304 ≤ v) (hl : j+1 ≤ Nat.primeCounting v) :
    49 * (j+1) ≤ 6*v := by
  have hu := pi_upper v (by omega)
  have h0 : (4194304:ℝ) ≤ v := by exact_mod_cast hv
  have he := Real.log_le_log (by norm_num : (0:ℝ) < 2^22) (show (2:ℝ)^22 ≤ v by linarith)
  rw [Real.log_pow] at he
  norm_num at he
  have he' : 15 ≤ Real.log v := by linarith [Real.log_two_gt_d9]
  have hj : (j:ℝ)+1 ≤ Nat.primeCounting v := by exact_mod_cast hl
  have hg := mul_le_mul_of_nonneg_left he' (Nat.cast_nonneg (α := ℝ) v.primeCounting)
  have : 49 * ((j:ℝ)+1) ≤ 6 * v := by linarith
  exact_mod_cast this

end TwoUp.Proof

namespace TwoUp

def midY (x : ℕ) := if x < 243 then min 728 (16*x/5) else 3*x

lemma midY_mono : Monotone midY := by
  intro x y h
  unfold midY
  split <;> split <;> omega

namespace Proof

lemma boundsFromStarts (mid : ∀ x : ℕ, 160 ≤ x → x < 3087 →
    2*Nat.primeCounting x + Nat.log 2 ((x+1)^2) + 2 < Nat.primeCounting (midY x))
    (st : Starts) : Bounds := by
  intro j hj
  obtain ⟨hl,hu⟩ := vCount (j := j) (by omega)
  have hv : 25600 ≤ V j := by
    refine st.2.2.1.trans ?_
    unfold V
    apply Finset.sup_mono
    exact Finset.Icc_subset_Icc le_rfl (by omega)
  have hx : 160 ≤ X j := Nat.le_sqrt.mpr hv
  have h0 := smallV hv hl
  have hh : V j < (X j+1)^2 := by
    rw [sq]
    exact Nat.lt_succ_sqrt _
  have ht : 2*j+2 ≤ (X j+1)^2 := by omega
  have hlog : Nat.log 2 (2*j+2) ≤ Nat.log 2 ((X j+1)^2) := Nat.log_mono_right ht
  refine ⟨hx,?_,?_,?_⟩
  · unfold Y
    by_cases h : X j < 3087
    · have hcount : 7 * X j < Nat.primeCounting (V j) := count7lower _ hv
      rw [if_pos h]
      split <;> omega
    · have hxl : 2048 ≤ X j := by omega
      have hvv : 4194304 ≤ V j := Nat.le_sqrt.mp hxl
      have hcount : 16 * X j < Nat.primeCounting (V j) := count16 _ (by omega)
      rw [if_neg h, if_neg (by omega : ¬ X j < 243)]
      omega
  · unfold Y
    by_cases h : X j < 3087
    · rw [if_pos h]
      have hm := mid (X j) hx h
      unfold midY at hm
      omega
    · rw [if_neg h, if_neg (by omega : ¬ X j < 243)]
      have hm := count7 (X j) (by omega)
      omega
  · split
    · exact h0
    · have hxl : 2048 ≤ X j := by omega
      exact largeV (Nat.le_sqrt.mp hxl) hl

end Proof
end TwoUp
end

/-! ## Prime counts in the middle range -/

section
namespace TwoUp
namespace PiSieve

/-- One bit in each of n consecutive b-bit cells, at the low end. -/
def ones (b n : ℕ) : ℕ := (2^(b*n)-1)/(2^b-1)

lemma ones_succ {b : ℕ} (hb : 0 < b) (n : ℕ) :
    ones b (n+1) = 2^b * ones b n + 1 := by
  have hh : (2^b - 1)*ones b n = 2^(b*n)-1 :=
    Nat.mul_div_cancel' (Nat.pow_sub_one_dvd_pow_sub_one 2 (dvd_mul_right _ _))
  refine Nat.div_eq_of_eq_mul_right (by have := Nat.one_lt_two_pow hb.ne'; omega) ?_
  rw [Nat.mul_succ b n, pow_add, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (2^b-1),
    Nat.mul_assoc, hh, Nat.mul_one, Nat.mul_sub, Nat.mul_one, Nat.mul_comm (2^(b*n))]
  have h := Nat.le_mul_of_pos_right (2^b) (Nat.two_pow_pos (b*n))
  have h' := Nat.two_pow_pos b
  omega

lemma bitOne (i : ℕ) : (1:ℕ).testBit i = true ↔ i = 0 := by
  change (2^0 : ℕ).testBit i = true ↔ i = 0
  rw [Nat.testBit_two_pow, decide_eq_true_eq, eq_comm]

lemma ones_bit {b : ℕ} (hb : 0 < b) (n i : ℕ) :
    (ones b n).testBit i = true ↔ b ∣ i ∧ i < b*n := by
  induction n generalizing i with
  | zero => simp [ones]
  | succ n ih =>
    rw [ones_succ hb, Nat.testBit_two_pow_mul_add _ (Nat.one_lt_two_pow hb.ne'), Nat.mul_succ]
    split
    · rw [bitOne]
      constructor
      · rintro rfl
        exact ⟨dvd_zero _, by omega⟩
      · rintro ⟨h,_⟩
        by_contra hne
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) h
        omega
    · obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le (by omega : b ≤ i)
      rw [Nat.add_sub_cancel_left, ih, Nat.dvd_add_right (dvd_refl b)]
      omega

/-- The stride d marks its multiples except d, by toggling that bit. -/
def flag (b n d : ℕ) := ones (b*d) (n/d+1) ^^^ 2^(b*d)

lemma flag_bit {b n d i : ℕ} (hb : 0 < b) (hd : 0 < d) (hi : i ≤ n) :
    (flag b n d).testBit (b*i) = true ↔ d ∣ i ∧ i ≠ d := by
  have h := ones_bit (Nat.mul_pos hb hd) (n/d+1) (b*i)
  have lt : b*i < b*d*(n/d+1) := by
    rw [Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left (hi.trans_lt (Nat.lt_mul_div_succ n hd)) hb
  rw [Nat.mul_dvd_mul_iff_left hb, and_iff_left lt] at h
  rw [flag, Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases he : i = d
  · subst i
    simp [h.mpr (dvd_refl d)]
  · have hne : b*d ≠ b*i := fun h => he (Nat.eq_of_mul_eq_mul_left hb h.symm)
    simpa [hne, he] using h

def mask (b n : ℕ) : ℕ → ℕ
  | 0 => ones b 2
  | k+1 => mask b n k ||| flag b n (k+2)

lemma mask_bit {b n : ℕ} (hb : 0 < b) (k i : ℕ) (hi : i ≤ n) :
    (mask b n k).testBit (b*i) = true ↔
      i < 2 ∨ ∃ d, 2 ≤ d ∧ d ≤ k+1 ∧ d ∣ i ∧ i ≠ d := by
  induction k with
  | zero =>
    rw [mask, ones_bit hb, and_iff_right (dvd_mul_right _ _), Nat.mul_lt_mul_left hb]
    exact ⟨Or.inl, by rintro (h|⟨d,l,u,_⟩); exact h; omega⟩
  | succ k ih =>
    rw [mask, Nat.testBit_or, Bool.or_eq_true, ih, flag_bit hb (by omega) hi]
    constructor
    · rintro ((h|⟨d,l,u,dv,ne⟩)|⟨dv,ne⟩)
      · exact Or.inl h
      · exact Or.inr ⟨d,l,by omega,dv,ne⟩
      · exact Or.inr ⟨k+2,by omega,le_rfl,dv,ne⟩
    · rintro (h|⟨d,l,u,dv,ne⟩)
      · exact Or.inl (Or.inl h)
      · by_cases he : d = k+2
        · subst d
          exact Or.inr ⟨dv,ne⟩
        · exact Or.inl (Or.inr ⟨d,l,by omega,dv,ne⟩)

lemma mask_prime {b n k i : ℕ} (hb : 0 < b) (hk : n ≤ (k+1)^2) (hi : i ≤ n) :
    ¬(mask b n k).testBit (b*i) = true ↔ i.Prime := by
  rw [mask_bit hb k i hi]
  constructor
  · intro h
    have lo : 2 ≤ i := le_of_not_gt fun hh => h (Or.inl hh)
    by_contra np
    have hm := Nat.minFac_prime (show i ≠ 1 by omega)
    have he : i.minFac ≠ i := fun e => np (e ▸ hm)
    have hsq := (Nat.minFac_sq_le_self (by omega : 0 < i) np).trans (hi.trans hk)
    have hl : i.minFac ≤ k+1 := by nlinarith
    exact h (Or.inr ⟨i.minFac,hm.two_le,hl,Nat.minFac_dvd i,he.symm⟩)
  · rintro hp (h|⟨d,l,_,dv,hd⟩)
    · exact hp.two_le.not_gt h
    · rcases (Nat.dvd_prime hp).mp dv with h|h <;> omega
def packed (b n k : ℕ) : ℕ :=
  let start := ones b (n+1)
  start ^^^ (start &&& mask b n k)

lemma packed_bit {b n k i : ℕ} (hb : 0 < b) (hk : n ≤ (k+1)^2) (hi : i ≤ n) :
    (packed b n k).testBit (b*i) = true ↔ i.Prime := by
  have h : (ones b (n+1)).testBit (b*i) = true := by
    rw [ones_bit hb, Nat.mul_lt_mul_left hb]
    exact ⟨dvd_mul_right _ _,by omega⟩
  simp only [packed, Nat.testBit_xor, Nat.testBit_and, h]
  rw [← mask_prime hb hk hi]
  cases (mask b n k).testBit (b*i) <;> decide

lemma packed_empty {b : ℕ} (hb : 0 < b) (n k t : ℕ) (ht : ¬ b ∣ t) :
    (packed b n k).testBit t = false := by
  have h : (ones b (n+1)).testBit t = false := by
    rw [← Bool.not_eq_true,ones_bit hb]
    exact fun e => ht e.1
  simp [packed,Nat.testBit_xor,Nat.testBit_and,h]

def low (b n k i : ℕ) : ℕ := packed b n k % 2^(b*i)

lemma low_succ {b n k i : ℕ} (hb : 0 < b) (hk : n ≤ (k+1)^2) (hi : i ≤ n) :
    low b n k (i+1) = 2^(b*i) * (if i.Prime then 1 else 0) + low b n k i := by
  have hlt : low b n k i < 2^(b*i) := Nat.mod_lt _ (Nat.two_pow_pos _)
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_two_pow_mul_add _ hlt]
  simp only [low,Nat.testBit_mod_two_pow, Nat.mul_succ]
  split
  · have h : t < b*i+b := by omega
    simp [h,show t < b*i by omega]
  · by_cases ht : t = b*i
    · subst t
      have h : b*i < b*i+b := by omega
      have e := packed_bit hb hk hi
      rw [Nat.sub_self]
      by_cases hp : i.Prime
      · simp [h, hp, e.mpr hp]
      · have hm : (packed b n k).testBit (b*i) = false := by rw [← Bool.not_eq_true]; exact mt e.mp hp
        simp [h,hp,hm]
    · have h1 : (if i.Prime then (1:ℕ) else 0).testBit (t-b*i) = false := by
        apply Nat.testBit_eq_false_of_lt
        split
        · exact Nat.one_lt_two_pow (by omega)
        · exact Nat.two_pow_pos _
      rw [h1]
      by_cases hu : t < b*i+b
      · have hnd : ¬ b ∣ t := by
          rintro ⟨u,rfl⟩
          have hu' : b*u < b*(i+1) := by rwa [Nat.mul_succ]
          have le := (Nat.mul_lt_mul_left hb).mp hu'
          exact (show b*u > b*i by omega).not_ge (Nat.mul_le_mul_left _ (show u ≤ i by omega))
        simp [packed_empty hb n k t hnd]
      · simp [hu]

lemma low_count {b n k : ℕ} (hb : 0 < b) (hk : n ≤ (k+1)^2)
    (i : ℕ) (hi : i ≤ n+1) :
    low b n k i ≡ Nat.count Nat.Prime i [MOD 2^b-1] := by
  induction i with
  | zero => simp [low,Nat.ModEq,Nat.mod_one]
  | succ i ih =>
    rw [low_succ hb hk (by omega : i ≤ n), Nat.count_succ, Nat.add_comm (Nat.count _ _)]
    have he := (Nat.modEq_sub (show 1 ≤ 2^b from Nat.two_pow_pos b)).pow i
    rw [one_pow, ← pow_mul] at he
    have he' := he.mul_right (if i.Prime then 1 else 0)
    rw [one_mul] at he'
    exact he'.add (ih (by omega))

def piCheck (b n k x : ℕ) := low b n k (x+1) % (2^b-1)

lemma piCheck_eq {b n k : ℕ} (hb : 0 < b) (hk : n ≤ (k+1)^2) (hw : n+1 < 2^b-1)
    {x : ℕ} (hx : x ≤ n) : piCheck b n k x = Nat.primeCounting x := by
  have le : Nat.count Nat.Prime (x+1) < 2^b-1 :=
    lt_of_le_of_lt (Nat.count_le _ ) (by omega)
  exact Eq.trans (low_count hb hk (x+1) (by omega)) (Nat.mod_eq_of_lt le)
end PiSieve
end TwoUp
end

section
namespace TwoUp
open PiSieve

lemma midInterval (x lo hi z : ℕ) (hl : lo ≤ x) (hh : x ≤ hi) (hc : hi < 3087)
    (test : (hi+1)^2 < 2^(z+1) ∧
      2 * piCheck 14 9261 96 hi + z + 2 < piCheck 14 9261 96 (midY lo)) :
    2*Nat.primeCounting x + Nat.log 2 ((x+1)^2) + 2 < Nat.primeCounting (midY x) := by
  obtain ⟨powt,ct⟩ := test
  have eq : ∀ y ≤ 9261, piCheck 14 9261 96 y = Nat.primeCounting y :=
    fun _ h => piCheck_eq (by decide) (by decide) (by decide) h
  rw [eq hi (by omega), eq (midY lo) (by unfold midY; split <;> omega)] at ct
  have hz : Nat.log 2 ((x+1)^2) < z+1 :=
    Nat.log_lt_of_lt_pow (by positivity) ((Nat.pow_le_pow_left (by omega : x+1 ≤ hi+1) 2).trans_lt powt)
  have hi1 := Nat.monotone_primeCounting hh
  have lo1 := Nat.monotone_primeCounting (midY_mono hl)
  omega

lemma midCount (x : ℕ) (hx : 160 ≤ x) (hx' : x < 3087) :
    2*Nat.primeCounting x + Nat.log 2 ((x+1)^2) + 2 < Nat.primeCounting (midY x) := by
  by_cases h178 : x ≤ 178
  · exact midInterval x 160 178 14 (by omega) h178 (by decide) (by decide +kernel)
  by_cases h192 : x ≤ 192
  · exact midInterval x 179 192 15 (by omega) h192 (by decide) (by decide +kernel)
  by_cases h222 : x ≤ 222
  · exact midInterval x 193 222 15 (by omega) h222 (by decide) (by decide +kernel)
  by_cases h256 : x ≤ 256
  · exact midInterval x 223 256 16 (by omega) h256 (by decide) (by decide +kernel)
  by_cases h276 : x ≤ 276
  · exact midInterval x 257 276 16 (by omega) h276 (by decide) (by decide +kernel)
  by_cases h310 : x ≤ 310
  · exact midInterval x 277 310 16 (by omega) h310 (by decide) (by decide +kernel)
  by_cases h348 : x ≤ 348
  · exact midInterval x 311 348 16 (by omega) h348 (by decide) (by decide +kernel)
  by_cases h396 : x ≤ 396
  · exact midInterval x 349 396 17 (by omega) h396 (by decide) (by decide +kernel)
  by_cases h456 : x ≤ 456
  · exact midInterval x 397 456 17 (by omega) h456 (by decide) (by decide +kernel)
  by_cases h540 : x ≤ 540
  · exact midInterval x 457 540 18 (by omega) h540 (by decide) (by decide +kernel)
  by_cases h652 : x ≤ 652
  · exact midInterval x 541 652 18 (by omega) h652 (by decide) (by decide +kernel)
  by_cases h786 : x ≤ 786
  · exact midInterval x 653 786 19 (by omega) h786 (by decide) (by decide +kernel)
  by_cases h976 : x ≤ 976
  · exact midInterval x 787 976 19 (by omega) h976 (by decide) (by decide +kernel)
  by_cases h1228 : x ≤ 1228
  · exact midInterval x 977 1228 20 (by omega) h1228 (by decide) (by decide +kernel)
  by_cases h1558 : x ≤ 1558
  · exact midInterval x 1229 1558 21 (by omega) h1558 (by decide) (by decide +kernel)
  by_cases h2010 : x ≤ 2010
  · exact midInterval x 1559 2010 21 (by omega) h2010 (by decide) (by decide +kernel)
  by_cases h2620 : x ≤ 2620
  · exact midInterval x 2011 2620 22 (by omega) h2620 (by decide) (by decide +kernel)
  by_cases h3086 : x ≤ 3086
  · exact midInterval x 2621 3086 23 (by omega) h3086 (by decide) (by decide +kernel)
  omega
end TwoUp
end

/-! ## Free primes, partner products and the two-factor bound -/

section
open OMA.S_oeis_a248381
namespace TwoUp.Proof

open scoped Classical

/-- A blocked prime above the square root must occur in a composite term.
Its least prime factor identifies the term, by spacing. The term contains
only one prime above the square root, so this assignment is injective. -/
lemma lockedBound (b : Bounds) (j : ℕ) (hj : 1535 ≤ j) :
    (((Finset.Ioc (X j) (Y j)).filter Nat.Prime).filter (fun s => ¬ Free j s)).card ≤
      Nat.primeCounting (X j) := by
  let L := ((Finset.Ioc (X j) (Y j)).filter Nat.Prime).filter (fun s => ¬ Free j s)
  have aux : ∀ s ∈ L, ∃ i : ℕ, j ≤ i ∧ i ≤ 2*j ∧ s ∣ A247665 i ∧
      s.Prime ∧ X j < s ∧ (A247665 i).minFac ∈ Nat.primesLE (X j) := by
    intro s hs
    obtain ⟨hm, hn⟩ := Finset.mem_filter.mp hs
    obtain ⟨hu, hp⟩ := Finset.mem_filter.mp hm
    obtain ⟨hl, hr⟩ := Finset.mem_Ioc.mp hu
    unfold Free at hn
    push Not at hn
    obtain ⟨i, hi, hi', hd⟩ := hn
    have hpos : 0 < i := by omega
    have hne : A247665 i ≠ 1 := by
      intro he
      rw [he] at hd
      exact hp.not_dvd_one hd
    have hnp : ¬ (A247665 i).Prime := by
      intro h
      have hsi := (Nat.prime_dvd_prime_iff_eq hp h).mp hd
      have := primeIndex hpos h
      have := (b j hj).2.1
      omega
    refine ⟨i,hi,hi',hd,hp,hl,Nat.mem_primesLE.mpr ⟨?_,Nat.minFac_prime hne⟩⟩
    exact Nat.le_sqrt'.mpr ((Nat.minFac_sq_le_self (posTerm hpos) hnp).trans (leV hpos hi'))
  choose! idx hidx using aux
  rw [← Nat.primesLE_card_eq_primeCounting]
  apply Finset.card_le_card_of_injOn (fun s => (A247665 (idx s)).minFac)
  · intro s hs
    exact (hidx s hs).2.2.2.2.2
  · intro s hs t ht he
    change (A247665 (idx s)).minFac = (A247665 (idx t)).minFac at he
    obtain ⟨his,his',hds,hps,hls,hms⟩ := hidx s hs
    obtain ⟨hit,hit',hdt,hpt,hlt,_⟩ := hidx t ht
    have hd := (Nat.mem_primesLE.mp hms).2.one_lt
    have hsd := Nat.minFac_dvd (A247665 (idx s))
    have htd : (A247665 (idx s)).minFac ∣ A247665 (idx t) := by rw [he]; exact Nat.minFac_dvd _
    have hei : idx s = idx t := by
      rcases lt_trichotomy (idx s) (idx t) with h|h|h
      · have := spacing (by omega) h hd hsd htd
        omega
      · exact h
      · have := spacing (by omega) h hd htd hsd
        omega
    by_contra hne
    rw [← hei] at hdt
    have hdiv := ((Nat.coprime_primes hps hpt).mpr hne).mul_dvd_of_dvd_of_dvd hds hdt
    have hu : s*t ≤ V j :=
      (Nat.le_of_dvd (posTerm (by omega : 0 < idx s)) hdiv).trans (leV (by omega) his')
    exact (Nat.lt_succ_sqrt (V j)).not_ge ((Nat.mul_le_mul hls hlt).trans hu)

open Classical in
/-- Discard small and blocked primes, previous partners, and any prime factors of the new term. -/
lemma partners (b : Bounds) : Partners := by
  intro j hj p hp n _ hn hfew
  let locked := ((Finset.Ioc (X j) (Y j)).filter Nat.Prime).filter (fun s => ¬ Free j s)
  let used := ((Finset.Icc 1 (2*j+1)).filter (fun i => p ∣ A247665 i)).image (fun i => A247665 i / p)
  let extra := if n = 2*j+1 then (A247665 (2*j+1)).primeFactors else ∅
  have hlocked : locked.card ≤ Nat.primeCounting (X j) := lockedBound b j hj
  have hused : used.card ≤ Nat.log 2 (2*j+2) := Finset.card_image_le.trans (usedBound j p hp)
  have hextra : extra.card ≤ 2 := by
    unfold extra
    split
    · exact hfew ‹_›
    · simp
  have small : (Nat.primesLE (X j) ∪ locked ∪ used ∪ extra).card <
      (Nat.primesLE (Y j)).card := by
    rw [Nat.primesLE_card_eq_primeCounting]
    have h₁ := Finset.card_union_le (Nat.primesLE (X j)) locked
    rw [Nat.primesLE_card_eq_primeCounting] at h₁
    have h₂ := Finset.card_union_le (Nat.primesLE (X j) ∪ locked) used
    have h₃ := Finset.card_union_le (Nat.primesLE (X j) ∪ locked ∪ used) extra
    have h₄ := (b j hj).2.2.1
    omega
  obtain ⟨s,hs,hout⟩ := Finset.exists_mem_notMem_of_card_lt_card small
  obtain ⟨hle,hprime⟩ := Nat.mem_primesLE.mp hs
  simp only [Finset.mem_union,not_or] at hout
  obtain ⟨⟨⟨h₀,h₁⟩,h₂⟩,h₃⟩ := hout
  have hlt : X j < s := lt_of_not_ge fun h => h₀ (Nat.mem_primesLE.mpr ⟨h,hprime⟩)
  refine ⟨s,hprime,hlt,hle,?_,?_,?_⟩
  · by_contra bad
    exact h₁ (Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlt,hle⟩,hprime⟩,bad⟩)
  · intro eq hd
    apply h₃
    unfold extra
    rw [if_pos eq]
    exact Nat.mem_primeFactors.mpr ⟨hprime,hd,(posTerm (by omega)).ne'⟩
  · intro i hi hin heq
    apply h₂
    exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hi,hin.trans hn⟩,heq.symm ▸ dvd_mul_right p s⟩,
      by rw [heq,Nat.mul_div_cancel_left _ hp.pos]⟩

end TwoUp.Proof
end

section
open OMA.S_oeis_a248381
namespace TwoUp.Proof

open scoped Classical

lemma fewThin {n : ℕ} (hn : 0 < n) (hf : Few n) : Thin n := by
  intro x y z xy xz yz
  by_contra! no
  obtain ⟨p,hp,dpx,dp⟩ := Nat.Prime.not_coprime_iff_dvd.mp no.1
  obtain ⟨q,hq,dqy,dq⟩ := Nat.Prime.not_coprime_iff_dvd.mp no.2.1
  obtain ⟨r,hr,drz,dr⟩ := Nat.Prime.not_coprime_iff_dvd.mp no.2.2
  have nz := (posTerm hn).ne'
  apply (not_lt_of_ge hf)
  refine Finset.two_lt_card.mpr ⟨p,Nat.mem_primeFactors.mpr ⟨hp,dp,nz⟩,q,
    Nat.mem_primeFactors.mpr ⟨hq,dq,nz⟩,r,Nat.mem_primeFactors.mpr ⟨hr,dr,nz⟩,?_,?_,?_⟩
  · rintro rfl; exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt dpx dqy xy
  · rintro rfl; exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt dpx drz xz
  · rintro rfl; exact Nat.not_coprime_of_dvd_of_dvd hq.one_lt dqy drz yz

lemma bigFree (_b : Bounds) (par : Partners) {j p : ℕ} (hj : 1535 ≤ j) (hp : p.Prime)
    (hf : Free j p) (thin : ∀ i : ℕ, 0 < i → i ≤ j → Few i) : V j < p*Y j := by
  obtain ⟨s,hs,_,hs',hsf,_,fresh⟩ := par j hj p hp (2*j) le_rfl (by omega) (by omega)
  have cp (i : ℕ) (hl : j ≤ i) (hr : i ≤ 2*j) : Nat.Coprime (p*s) (A247665 i) :=
    (hp.coprime_iff_not_dvd.mpr (hf i hl hr)).mul_left (hs.coprime_iff_not_dvd.mpr (hsf i hl hr))
  have ok : OK (2*j) (p*s) := ⟨hp.two_le.trans (Nat.le_mul_of_pos_right _ hs.pos), fresh,
    fun i _ hr h => cp i (by omega) hr⟩
  have vl : V j < p*s := by
    refine (Finset.sup_lt_iff (show (⊥ : ℕ) < p*s from Nat.mul_pos hp.pos hs.pos)).mpr ?_
    intro i hi
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hi
    exact rec_all_lt (fun k h h' => fewThin h (thin k h h')) ok (cp j le_rfl (by omega)) i hl hu
  exact vl.trans_le (Nat.mul_le_mul_left p hs')

lemma freeLarge (b : Bounds) (par : Partners) {j p : ℕ} (hj : 1535 ≤ j)
    (hp : p.Prime) (hf : Free j p) (thin : ∀ i : ℕ, 0 < i → i ≤ j → Few i) :
    49 < p ∧ X j < 7*p := by
  have hu := bigFree b par hj hp hf thin
  constructor
  · exact Nat.lt_of_mul_lt_mul_right ((yLow (b j hj).1).trans_lt hu)
  · have hl : X j * X j ≤ V j := Nat.sqrt_le _
    exact Nat.lt_of_mul_lt_mul_right (hl.trans_lt (hu.trans_le (by
      rw [mul_comm 7 p, mul_assoc]
      exact Nat.mul_le_mul_left p (yLe j))))

end TwoUp.Proof
end

section
open OMA.S_oeis_a248381
namespace TwoUp.Proof

open scoped Classical

lemma ind_old (b : Bounds) (par : Partners) {j n p : ℕ}
    (hj : 1535 ≤ j) (hn : 2*j < n) (hn' : n ≤ 2*j+2)
    (small : ∀ i : ℕ, 0 < i → i ≤ j → Few i)
    (hp : p.Prime) (dp : p ∣ A247665 n) (cp : Nat.Coprime p (A247665 j)) :
    49 < p ∧ X j < 7*p := by
  have hf : Free j p := by
    intro i hi hi' d
    have := spacing (by omega : 0 < i) (show i<n by omega) hp.one_lt d dp
    exact hp.coprime_iff_not_dvd.mp cp ((show i=j by omega) ▸ d)
  exact freeLarge b par hj hp hf small

lemma ind_upper (par : Partners) {j n p : ℕ}
    (hj : 1535 ≤ j) (hn : 2*j < n) (hn' : n ≤ 2*j+2)
    (earlier : ∀ i : ℕ, 0 < i → i < n → Few i)
    (hp : p.Prime) (dp : p ∣ A247665 n) : A247665 n ≤ p*(7*X j) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  obtain ⟨s,hs,_,b,free,prev,fresh⟩ := par j hj p hp k (by omega) (by omega)
    (fun _ => earlier _ (by omega) (by omega))
  have ok : OK k (p*s) := by
    refine ⟨hp.two_le.trans (Nat.le_mul_of_pos_right _ hs.pos), fresh, ?_⟩
    intro i hi hi' hw
    refine Nat.Coprime.mul_left
      (Nat.Coprime.coprime_dvd_left dp ((chosen k).1.2.2 i hi hi' hw))
      (hs.coprime_iff_not_dvd.mpr ?_)
    by_cases ht : i ≤ 2*j
    · exact free i (by omega) ht
    · rw [show i=2*j+1 by omega]
      exact prev (by omega)
  exact ((chosen k).2 ok).trans (Nat.mul_le_mul_left _ (b.trans (yLe j)))

lemma ind_noPair (b : Bounds) (par : Partners) {j n : ℕ}
    (hj : 1535 ≤ j) (hn : 2*j < n) (hn' : n ≤ 2*j+2)
    (small : ∀ i : ℕ, 0 < i → i ≤ j → Few i)
    (prev : NoPair j) : NoPair n := by
  have back : ∀ p : ℕ, p.Prime → p ≤ 49 → p ∣ A247665 n → p ∣ A247665 j := by
    intro p hp hsm dp
    by_contra h
    have := ind_old b par hj hn hn' small hp dp (hp.coprime_iff_not_dvd.mpr h)
    omega
  intro p q hp hq lt hb dp dq
  exact prev p q hp hq lt hb (back p hp (by omega) dp) (back q hq hb dq)

lemma ind_exclude {n j p q r : ℕ} (hn : 0 < n) (hr : X j < 7*r)
    (hp : p.Prime) (hq : q.Prime) (hpq : Nat.Coprime p q)
    (hpr : Nat.Coprime p r) (hqr : Nat.Coprime q r)
    (dp : p ∣ A247665 n) (dq : q ∣ A247665 n) (dr : r ∣ A247665 n)
    (ub : ∀ s : ℕ, s.Prime → s ∣ A247665 n → A247665 n ≤ s*(7*X j)) (np : NoPair n) : False := by
  have pair : ∀ x y : ℕ, x.Prime → x ∣ A247665 n → y ∣ A247665 n → Nat.Coprime x y →
      Nat.Coprime x r → Nat.Coprime y r → y ≤ 49 := by
    intro x y hx dx dy hxy hxr hyr
    have td := (hxy.mul_right hxr).mul_dvd_of_dvd_of_dvd dx (hyr.mul_dvd_of_dvd_of_dvd dy dr)
    have hle := Nat.le_of_mul_le_mul_left
      ((Nat.le_of_dvd (posTerm hn) td).trans (ub x hx dx)) hx.pos
    have hlt : y*r < 49*r := hle.trans_lt (by omega)
    have := Nat.lt_of_mul_lt_mul_right hlt
    omega
  have psmall := pair q p hq dq dp hpq.symm hqr hpr
  have qsmall := pair p q hp dp dq hpq hpr hqr
  rcases lt_or_gt_of_ne ((Nat.coprime_primes hp hq).mp hpq) with lt|lt
  · exact np p q hp hq lt qsmall dp dq
  · exact np q p hq hp lt psmall dq dp

lemma ind_few (b : Bounds) (par : Partners) {j n : ℕ}
    (hj : 1535 ≤ j) (hn : 2*j < n) (hn' : n ≤ 2*j+2)
    (earlier : ∀ i : ℕ, 0 < i → i < n → Few i) (np : NoPair n) : Few n := by
  have small : ∀ i : ℕ, 0 < i → i ≤ j → Few i :=
    fun i hi hi' => earlier i hi (by omega)
  have th := fewThin (show 0 < j by omega) (small j (by omega) le_rfl)
  have up : ∀ s : ℕ, s.Prime → s ∣ A247665 n → A247665 n ≤ s*(7*X j) :=
    fun _ => ind_upper par hj hn hn' earlier
  have old : ∀ p : ℕ, p.Prime → p ∣ A247665 n → Nat.Coprime p (A247665 j) → X j < 7*p :=
    fun _ hp dp cp => (ind_old b par hj hn hn' small hp dp cp).2
  unfold Few
  by_contra! h
  obtain ⟨p,hp,q,hq,r,hr,pq,pr,qr⟩ := Finset.two_lt_card.mp h
  obtain ⟨hp,dp,_⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨hq,dq,_⟩ := Nat.mem_primeFactors.mp hq
  obtain ⟨hr,dr,_⟩ := Nat.mem_primeFactors.mp hr
  have cpq := (Nat.coprime_primes hp hq).mpr pq
  have cpr := (Nat.coprime_primes hp hr).mpr pr
  have cqr := (Nat.coprime_primes hq hr).mpr qr
  have hn0 : 0 < n := by omega
  rcases th p q r cpq cpr cqr with h1|h1|h1
  · exact ind_exclude hn0 (old _ hp dp h1) hq hr cqr cpq.symm cpr.symm dq dr dp up np
  · exact ind_exclude hn0 (old _ hq dq h1) hp hr cpr cpq cqr.symm dp dr dq up np
  · exact ind_exclude hn0 (old _ hr dr h1) hp hq cpq cpr cqr dp dq dr up np

lemma ind_both (b : Bounds) (st : Starts) (par : Partners) (n : ℕ) (hn : 0 < n) :
    Few n ∧ (1535 ≤ n → NoPair n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hle : n ≤ 3071
    · exact ⟨st.1 n hn hle, fun hl => st.2.1 n hl hle⟩
    let j := (n-1)/2
    have hj : 1535 ≤ j := by unfold j; omega
    have lo : 2*j < n := by unfold j; omega
    have hi : n ≤ 2*j+2 := by unfold j; omega
    have earlier : ∀ i : ℕ, 0 < i → i < n → Few i :=
      fun i h1 h2 => (ih i h2 h1).1
    have prev := (ih j (by omega) (by omega)).2 hj
    have np := ind_noPair b par hj lo hi (fun i h1 h2 => earlier i h1 (by omega)) prev
    exact ⟨ind_few b par hj lo hi earlier np,fun _ => np⟩

end TwoUp.Proof
end

/-! ## A missing power of three controls the next multiple of three -/

section
namespace TwoUp.Proof

/-- A missing power of three is kept in reserve. Below the first cutoff
the bound is fixed. Above it a fresh product gives the bound 9Y. -/
noncomputable def cap3 (j : ℕ) := if X j < 243 then 2187 else 9*Y j

lemma cap3mono {i j : ℕ} (h : i ≤ j) : cap3 i ≤ cap3 j := by
  have hv : V i ≤ V j := by
    apply Finset.sup_le
    intro k hk
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hk
    exact Finset.le_sup (f := A247665) (Finset.mem_Icc.mpr ⟨hl, by omega⟩)
  have hx : X i ≤ X j := Nat.le_sqrt'.mpr (by rw [sq]; exact (Nat.sqrt_le (V i)).trans hv)
  unfold cap3 Y
  split_ifs <;> omega

lemma cap3Free (b : Bounds) (par : Partners) (st : Starts) {j p : ℕ} (hj : 1535 ≤ j)
    (hp : p.Prime) (hf : Free j p) : cap3 j ≤ p^2 := by
  have thin : ∀ i, 0 < i → i ≤ j → Few i :=
    fun i hi _ => (ind_both b st par i hi).1
  obtain ⟨hl,hu⟩ := freeLarge b par hj hp hf thin
  unfold cap3
  split
  · exact (show 2187 ≤ (50:ℕ)^2 by decide).trans (Nat.pow_le_pow_left hl 2)
  · rename_i h
    by_cases h₁ : X j < 3087
    · have e : Y j = 3 * X j := by simp [Y,h,h₁]
      have hlt := bigFree b par hj hp hf thin
      rw [e,← mul_assoc] at hlt
      have hx : X j * X j ≤ V j := Nat.sqrt_le _
      have he := Nat.lt_of_mul_lt_mul_right (hx.trans_lt hlt)
      rw [e]
      have ht : 81 ≤ p := by omega
      have hv := Nat.mul_le_mul_left p ht
      nlinarith only [he,hv]
    · have e : Y j = 7 * X j := by simp [Y,h,h₁]
      rw [e]
      have ht : 441 ≤ p := by omega
      have hv := Nat.mul_le_mul_left p ht
      nlinarith only [hu,hv]

/-- At the release of a term containing 3 we can choose a fresh product
3s. In particular the next term is too small to be a new record. -/
lemma release3 (b : Bounds) (st : Starts) (par : Partners) {j : ℕ}
    (hj : 1535 ≤ j) (hd : 3 ∣ A247665 j) :
    A247665 (2*j+1) ≤ 3*Y j ∧ ¬(A247665 (2*j+1)).Prime := by
  obtain ⟨s,hs,_,hs',free,_,fresh⟩ :=
    par j hj 3 Nat.prime_three (2*j) le_rfl (by omega) (by omega)
  have ok : OK (2*j) (3*s) := by
    refine ⟨by have := hs.pos; omega, fresh, ?_⟩
    intro i _ hi hw
    exact (Nat.prime_three.coprime_iff_not_dvd.mpr fun d =>
      (not_lt_of_ge hi) (spacing (by omega) (by omega) (by decide) hd d)).mul_left
      (hs.coprime_iff_not_dvd.mpr (free i (by omega) hi))
  have top := ((chosen _).2 ok).trans (Nat.mul_le_mul_left _ hs')
  refine ⟨top, ?_⟩
  intro hp
  have cp : Nat.Coprime (A247665 (2*j+1)) (A247665 j) := by
    apply hp.coprime_iff_not_dvd.mpr
    intro dv
    obtain ⟨r,hr,hr',e⟩ := divisorOccurs (show 0 < j by omega) hp.two_le dv
    exact different hr (by omega) e
  have lt : V j < A247665 (2*j+1) := by
    refine (Finset.sup_lt_iff (show (⊥ : ℕ) < A247665 (2*j+1) from hp.pos)).mpr ?_
    intro i hi
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hi
    exact rec_all_lt (fun k hk _ => fewThin hk (ind_both b st par k hk).1)
      (chosen (2*j)).1 cp i hl hu
  have := yLow (b j hj).1
  omega

/-- If the power in reserve is used, the next power fits under the new cap. -/
lemma cap3next {r j : ℕ} (h : 3^r ≤ 3*Y j) : 3^(r+1) ≤ cap3 (2*j+1) := by
  apply le_trans _ (cap3mono (show j ≤ 2*j+1 by omega))
  unfold cap3
  split
  · rename_i hx
    have hy : Y j ≤ 728 := by simp [Y,hx]
    have hr : r < 7 := by
      by_contra! ge
      have ht := Nat.pow_le_pow_right (show (0:ℕ) < 3 by decide) ge
      norm_num at ht
      omega
    exact (Nat.pow_le_pow_right (show (0:ℕ) < 3 by decide) (show r+1 ≤ 7 by omega)).trans (by decide)
  · rw [pow_succ]
    omega

end TwoUp.Proof
end

section
namespace TwoUp.Proof

/-- The reserve power is unused. A small non-3 factor of the last
multiple of three would be a possible obstruction at its release. -/
def Stock3 (j : ℕ) : Prop :=
  3 ∣ A247665 j ∧ ∃ r : ℕ, 0 < r ∧ 3^r ≤ cap3 j ∧ Fresh j (3^r) ∧
    ∀ p : ℕ, p.Prime → p ≠ 3 → p^2 < 3^r → ¬ p ∣ A247665 j

lemma stock3Start (st : Starts) : Stock3 1855 := by
  obtain ⟨e,hf⟩ := st.2.2.2.2
  refine ⟨by rw [e]; decide, 7, by decide, ?_, hf, ?_⟩
  · unfold cap3 Y
    norm_num
    split_ifs <;> omega
  · intro p hp ne hlt dv
    rw [e, show (579:ℕ) = 3*193 by decide] at dv
    rcases hp.dvd_mul.mp dv with h|h
    · exact ne ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h)
    · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 193)).mp h] at hlt
      exact (by decide : ¬ (193:ℕ)^2 < 3^7) hlt

lemma stock3Step (b : Bounds) (st : Starts) (par : Partners)
    {j : ℕ} (hj : 1535 ≤ j) (old : Stock3 j) : Stock3 (2*j+1) := by
  obtain ⟨hd,r,hr,hcap,hfresh,hex⟩ := old
  have h0 : 0 < j := by omega
  have two : 2 ≤ 3^r := by
    have := Nat.pow_le_pow_right (show (0:ℕ) < 3 by decide) hr
    norm_num at this
    omega
  have fresh : Fresh (2*j) (3^r) := by
    intro i hi hi' e
    by_cases h : i ≤ j
    · exact hfresh i hi h e
    have d : 3 ∣ A247665 i := e.symm ▸ dvd_pow_self 3 hr.ne'
    exact hi'.not_gt (spacing h0 (by omega) (by decide) hd d)
  have ready : OK (2*j) (3^r) := by
    refine ⟨two,fresh,?_⟩
    intro i _ hi hw
    apply Nat.Coprime.pow_left
    exact Nat.prime_three.coprime_iff_not_dvd.mpr fun d =>
      hi.not_gt (spacing h0 (by omega) (by decide) hd d)
  have nosmall : ∀ p : ℕ, p.Prime → p ≠ 3 → p^2 < 3^r → ¬ p ∣ A247665 (2*j+1) := by
    intro p hp ne lt dv
    have hfree : Free j p := by
      intro i hi hi' d
      have hs := spacing (by omega : 0 < i) (show i < 2*j+1 by omega) hp.one_lt d dv
      exact hex p hp ne lt ((show i = j by omega) ▸ d)
    exact lt.not_ge (hcap.trans (cap3Free b par st hj hp hfree))
  obtain ⟨ub,np⟩ := release3 b st par hj hd
  constructor
  · by_contra bad
    have lt : A247665 (2*j+1) < 3^r :=
      lt_of_le_of_ne ((chosen _).2 ready) (fun e => bad (e.symm ▸ dvd_pow_self 3 hr.ne'))
    have ne : A247665 (2*j+1) ≠ 1 := by
      have h2 : 2 ≤ A247665 (2*j+1) := (chosen (2*j)).1.1
      omega
    have dv := Nat.minFac_dvd (A247665 (2*j+1))
    have hs := (Nat.minFac_sq_le_self (posTerm (show 0 < 2*j+1 by omega)) np).trans_lt lt
    exact nosmall _ (Nat.minFac_prime ne) (fun e => bad (by rw [e] at dv; exact dv)) hs dv
  · by_cases e : A247665 (2*j+1) = 3^r
    · refine ⟨r+1, by omega, cap3next (e ▸ ub), ?_, ?_⟩
      · intro i hi hi' he
        by_cases h : i ≤ 2*j
        · have dv : 3^r ∣ A247665 i := by rw [he,pow_succ]; exact dvd_mul_right _ _
          obtain ⟨k,hk,hki,hke⟩ := divisorOccurs hi two dv
          exact fresh k hk (hki.trans h) hke
        · rw [show i = 2*j+1 by omega, e, pow_succ] at he
          omega
      · intro p hp ne _ dv
        rw [e] at dv
        exact ne ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow dv))
    · refine ⟨r,hr,hcap.trans (cap3mono (by omega)),?_,nosmall⟩
      intro i hi hi' he
      by_cases h : i ≤ 2*j
      · exact fresh i hi h he
      · exact e (by rwa [show 2*j+1 = i by omega])

def index3 (k : ℕ) : ℕ := 29*2^k-1

lemma index3Step (k : ℕ) : index3 (k+1) = 2*index3 k+1 := by
  unfold index3
  rw [pow_succ]
  have : 0 < 2^k := by positivity
  omega

lemma index3big {k : ℕ} (hk : 6 ≤ k) : 1855 ≤ index3 k := by
  have h := Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) hk
  norm_num at h
  unfold index3
  omega

lemma threeAtIndex (b : Bounds) (st : Starts) (par : Partners)
    (k : ℕ) : 3 ∣ A247665 (index3 k) := by
  by_cases hk : k < 6
  · have h := st.2.2.2.1
    apply (h (index3 k) (by interval_cases k <;> decide) (by interval_cases k <;> decide)).mpr
    interval_cases k <;> decide
  · have aux : ∀ i, 6 ≤ i → Stock3 (index3 i) := by
      intro i hi
      induction i, hi using Nat.le_induction with
      | base => exact stock3Start st
      | succ i hi ih =>
        rw [index3Step]
        exact stock3Step b st par (by have := index3big hi; omega) ih
    exact (aux k (by omega)).1

theorem threePositions (b : Bounds) (st : Starts) (par : Partners)
    (n : ℕ) (hn : 13 < n) :
    3 ∣ A247665 n ↔ ∃ k : ℕ, n = 29*2^k-1 := by
  constructor
  · intro hd
    have hb : ∃ k, n ≤ index3 k := by
      refine ⟨n,?_⟩
      have := Nat.lt_two_pow_self (n:=n)
      unfold index3
      omega
    have hle := Nat.find_spec hb
    refine ⟨Nat.find hb,le_antisymm hle ?_⟩
    change index3 (Nat.find hb) ≤ n
    cases hk : Nat.find hb with
    | zero =>
      rw [hk] at hle
      have : index3 0 = 28 := rfl
      have g := (st.2.2.2.1 n hn (by omega)).mp hd
      omega
    | succ k =>
      have hlt : index3 k < n := lt_of_not_ge (Nat.find_min hb (show k < Nat.find hb by omega))
      rw [index3Step]
      have hpos : 0 < index3 k := by
        unfold index3
        have : 0 < 2^k := by positivity
        omega
      exact spacing hpos hlt (by decide) (threeAtIndex b st par k) hd
  · rintro ⟨k,rfl⟩
    exact threeAtIndex b st par k

end TwoUp.Proof
end

/-! ## A checked finite sequence certificate -/

section
namespace TwoUp
def bx (seed n : ℕ) := (seed >>> (56*n)) % 65536
def bp (seed n : ℕ) := (seed >>> (56*n+16)) % 65536
def bq (seed n : ℕ) := (seed >>> (56*n+32)) % 65536
def br (seed n : ℕ) := (seed >>> (56*n+48)) % 256
def bseed : ℕ := 0x10000696b696b01000069656965010000694f694f010000694969490100006947694701000069436943010000692f692f0100006929692901000069176917010000690d690d010000690b690b0100006901690101000068ff68ff01000068ef68ef01000068ed68ed01000068e168e101000068d768d701000068d168d101000068c568c501000068bd68bd01000068b168b1010000689f689f0100006899689902000000a367c90100f1004944b90100006887688701000068716871010000686b686b0100006869686901000068636863010000685d685d0100006859685901000068576857010000684d684d010000684b684b01000068456845010000683f683f010000683b683b01000068396839010000682d682d0100006817681701000068116811010000680968090100006803680301000067e567e501000067df67df01000067cd67cd01000067c167c101000067bd67bd01000067ab67ab01000067916791010000678567850100006781678101000067796779010000676f676f010000675b675b0100006751675101000067456745010000673f673f010000673767370100006731673101000067276727010000671f671f01000067196719010000671367130100006703670301000066f566f501000066eb66eb01000066e366e301000066d166d101000066cd66cd01000066c566c501000066b966b901000066b566b5010000669b669b0100006697669701000066956695010000668b668b01000066896689010000667d667d0100006673667301000066616661010000665b665b010000664d664d0100006647664701000066416641010000663b663b0100006631663101000066296629010000661d661d010000660766070100006601660101000065ff65ff01000065fb65fb01000065f365f301000065e365e301000065c565c501000065b965b901000065ad65ad01000065a565a501000065a165a101000065936593010000658f658f010000658d658d010000657d657d01000065716571010000655f655f0100006557655701000065536553010000654d654d010000654b654b010000653f653f01000065396539010000652f652f0100006521652101000065116511010000650b650b01000064f964f901000064f764f701000064f164f101000064db64db01000064c964c901000064c764c701000064c164c101000064ab64ab01000064a364a3010000649f649f01000064936493010000648d648d010000648564850100006475647501000064676467010000645d645d010000644f644f010000644964490100006443644301000064396439010000642b642b01000064276427010000642164210100006415641501000064096409010000640364030100006401640101000063f563f501000063ef63ef01000063eb63eb01000063e963e90100ef006b63e501000063d963d901000063c563c501000063c163c101000063b363b3010000637f637f010000637d637d0100006377637701000063716371010000636d636d01000063676367010000635f635f010000634f634f0100006343634301000063416341010000632f632f010000631d631d01000063176317010000630d630d0100006305630501000062ff62ff01000062fb62fb01000062e962e901000062dd62dd01000062db62db01000062d762d701000062d562d501000062ad62ad01000062a562a5010000629f629f010000629b629b01000062956295010000628d628d0100006283628301000062656265010000625f625f0100006253625301000062516251010000624b624b01000062416241010000623b623b0100006227622701000062216221010000621d621d010000621762170100006209620901000061ff61ff01000061f161f101000061e161e101000061cd61cd01000061c961c9020000009d60490100e9001d1a6501000061c761c701000061b561b5010000619d619d0100006193619301000061916191010000618b618b0100006187618701000061796179010000616f616f010000615b615b0100006157615701000061556155010000614b614b01000061396139010000612d612d010000611b611b01000061136113010000610f610f0100006109610901000060f560f501000060e960e901000060df60df01000060d960d901000060cd60cd01000060bf60bf01000060bb60bb01000060ad60ad010000609d609d010000608560850100006079607901000060736073010000606b606b01000060656065010000605f605f0100006053605301000060376037010000602f602f01000060236023010000601160110100005ffb5ffb0100005fe75fe70100005fe35fe30100005fd55fd50100005fcf5fcf0100005fc55fc50100005fbd5fbd0100005fb35fb30100005fa15fa10100005f995f990100005f955f950100005f7b5f7b0100005f775f770100005f655f650100005f635f630100005f5d5f5d0100005f575f570100005f475f470100005f3b5f3b0100005f355f350100005f335f330100005f275f270100005f115f110100005f095f090100005efd5efd0100005ed95ed90100005ebb5ebb0100005eb75eb70100005eaf5eaf0100005ea55ea50100005e9f5e9f0100005e8b5e8b0100005e855e850100005e755e750100005e735e730100005e695e690100005e575e570100005e495e490100005e455e450100005e395e390100005e315e310100005e2d5e2d0100005e2b5e2b0100005e275e270100005e215e210100005e1b5e1b0100005e135e130100005e0d5e0d0100005e075e070100005dfd5dfd0100005df15df10100005deb5deb0100005ddd5ddd0100005dd75dd70100005dd35dd30100005dc75dc70100005dc15dc10100005db95db90100005dad5dad0100005da95da90100005da35da30100005d955d950100005d795d790100005d6d5d6d0100005d675d670100005d655d650100005d5b5d5b0100005d555d550100005d4f5d4f0100005d475d470100005d415d410100005d3d5d3d0100005d315d310100005d195d190100005d175d170100005d135d130100005d0b5d0b0100005d055d050100005cf95cf90100005ced5ced0100005cdd5cdd0100005cd75cd70100005cd15cd10100005cc95cc90100005cc35cc30100005cbf5cbf0100005cbd5cbd0100005ca75ca70100005c895c890100005c875c870100005c7d5c7d0100005c775c770100005c755c750100005c6f5c6f0100005c515c510100005c4d5c4d0100005c4b5c4b0100005c475c470100005c395c390100005c335c330100005c2f5c2f0100005c295c290100005c1d5c1d0100005c0f5c0f0100005c0b5c0b0100005c095c090100005c055c050100005bfd5bfd0100005bf35bf30100005bf15bf10100005beb5beb0100005bd55bd50100005bc95bc90100005bb15bb10100005ba35ba30100005b975b970100005b875b870100005b795b790100005b675b670100005b4b5b4b0100005b495b490100005b3d5b3d0100005b2b5b2b0100005b255b250100005b1f5b1f0100005b195b190100005b0f5b0f0100005b015b010100005afd5afd0100005afb5afb0100005aef5aef0100005ae55ae50100005ad35ad30100005abb5abb0100005aa95aa90100005aa35aa30100005aa15aa10100005a9d5a9d0100005a955a950100005a855a850100005a7f5a7f0100005a775a770100005a675a670100005a5b5a5b0100005a4d5a4d0100005a3b5a3b0100005a2f5a2f0100005a295a290100005a1f5a1f0100005a175a170100005a135a130100005a115a110100005a0d5a0d0100005a015a0101000059ff59ff01000059f559f501000059f359f301000059ed59ed01000059e959e901000059e359e301000059db59db01000059d159d101000059bd59bd01000059b359b301000059b159b1010000599f599f0100e500473f83020000006729710100e30029245b0100005999599901000059895989010000597b597b01000059755975010000595d595d01000059575957010000594d594d0100df000b0995010000594b594b0100005945594501000059215921010000591b591b0100005917591702000000975911010000590359030100d30043373901000058ff58ff01000058f958f901000058f158f101000058df58df01000058d558d501000058d358d301000058c758c701000058c158c101000058bd58bd01000058b558b501000058ab58ab01000058a958a901000058a358a301000058975897010000588d588d010000587b587b01000058735873010000586f586f010000586d586d010000585d585d010000585b585b01000058555855010000582d582d010000582b582b0100005827582701000058155815010000580f580f010000580d580d0100005803580301000057ef57ef01000057e557e501000057d357d301000057d157d101000057c557c501000057b557b501000057af57af01000057a957a901000057a157a101000057895789010000577d577d01000057775777010000576d576d01000057615761010000575f575f010000574d574d0100005747574701000057235723010000571f571f01000057135713010000570b570b01000057075707010000570557050100005701570101000056ff56ff01000056f356f301000056e756e701000056d556d5020000009556b901000056b156b101000056ad56ad010000569b569b010000568f568f010000568d568d01000056895689010000568356830100005675567501000056715671010000566b566b010000565f565f010000565d565d010000564d564d010000564b564b010000563f563f0100005639563901000056335633010000562f562f010000562356230100005617561701000056155615010000560f560f010000560b560b01000055fd55fd01000055f355f301000055ed55ed01000055e755e701000055d955d901000055c955c901000055b755b701000055b155b101000055a955a9010000559755970100005585558501000055795579010000556f556f0100005567556701000055635563010000555b555b01000055515551010000554f554f010000553d553d01000055395539010000552b552b01000055275527010000551b551b010000550d550d0100005507550701000054fd54fd01000054f754f701000054eb54eb01000054e954e901000054df54df01000054d154d101000054c554c501000054b354b301000054a954a9010000549d549d01000054915491010000548f548f01000054715471010000546d546d010000546b546b01000054615461010000545f545f01000054555455010000545354530100005449544901000054415441010000543b543b0100005437543701000054355435010000541954190100005413541301000054115411010000540d540d01000053ff53ff01000053fb53fb01000053f553f501000053f353f301000053ef53ef01000053e953e901000053db53db01000053b953b901000053ab53ab010000539f539f0100005399539901000053955395010000538f538f01000053875387010000538353830100005381538101000053635363010000535d535d010000534b534b01000053475347010000534553450100005341534101000053235323010000531d531d0100005315531501000052ff52ff01000052eb52eb01000052e552e501000052db52db01000052c952c901000052c752c701000052c352c301000052bb52bb01000052b152b101000052ab52ab01000052a552a5010000529d529d01000052975297010000529352930100005281528101000052735273010000526d526d01000052615261010000524b524b010000524552450100005243524301000052275227010000521f521f010000521b521b0100005219521901000052155215010000521352130100005209520901000051f751f701000051f551f501000051e351e301000051df51df01000051d351d301000051cb51cb01000051c151c101000051b951b901000051a751a701000051a351a301000051a151a101000051975197010000518f518f01000051895189010000517951790100005171517101000051495149010000514751470100005135513501000051255125010000512351230100005117511701000051115111010000510d510d010000510b510b0100005107510701000050fb50fb01000050ef50ef01000050ed50ed01000050e350e301000050d550d501000050c950c901000050b750b701000050a150a1010000509f509f01000050935093010000508350830100005077507701000050715071010000505350530100005047504701000050455045010000503f503f0100005035503501000050295029010000501d501d010000501b501b010000500350030100004fff4fff0100004ffd4ffd0100004fdb4fdb0100004fd94fd90100004fcf4fcf0100004fbb4fbb0100004fb74fb70100004faf4faf0100004fa94fa90100004fa54fa50100004f914f910100004f874f870100004f854f850100004f814f810100004f7b4f7b0100004f754f750100004f6d4f6d0100004f674f670100004f634f630100004f494f490100004f3f4f3f0100004f2d4f2d0100004f254f250100004f194f190100004f094f090100004f074f070100004efb4efb0100004ee94ee90100004ed74ed70100004ed14ed10100004ecd4ecd0100004ec14ec10100004eb54eb50100004eb34eb30100004eaf4eaf0100004ea14ea10100004e9b4e9b0100004e954e950100004e914e910100004e8b4e8b0100004e854e850100004e794e790100004e674e670100004e5f4e5f0100004e534e530100004e4f4e4f0100004e3d4e3d0100004e374e370100004e354e350100004e2b4e2b0100004e1d4e1d0100004e194e190100004e174e170100004e0b4e0b0100004e054e050100004dfb4dfb0100004df94df90100004ded4ded0100004de14de10100004dd74dd70100004dcf4dcf0100004dc94dc90100004db34db30100004db14db10100004d9b4d9b0100004d954d950100004d8d4d8d0100004d834d830100004d814d810100004d6b4d6b0100004d654d650100004d594d590100004d514d510100004d414d410100004d334d330100004d2f4d2f0100004d294d290100004d274d270100004d1b4d1b0100004d0f4d0f0100004d054d050100004cfd4cfd0100004cf34cf30100004cf14cf10100004ce74ce70100004ce14ce10100004ccd4ccd0100004c994c990100004c934c930100004c8d4c8d0100004c7f4c7f0100004c794c790100004c734c730100004c674c670100004c614c610100004c574c570100004c554c550100004c4b4c4b0100004c334c330100004c2d4c2d0100004c214c210100004c1b4c1b0100004c154c150100004c0f4c0f0100004c0d4c0d0100004c074c070100004c014c010100004bf74bf70100004bf14bf10100004be94be90100004be54be50100004be34be30100004bdf4bdf0100004bdd4bdd0100004bd94bd90100004bcb4bcb0100004bbf4bbf0100004bbb4bbb0100004bb54bb50100004bb34bb30100004bad4bad0100004b854b850100004b774b770100004b6d4b6d0100004b654b650100004b594b590100004b494b490100004b434b430100004b3b4b3b0100004b314b310100004b254b250100004b1f4b1f0100004b134b130100004b0d4b0d0100004b0b4b0b0100004b074b070100004aef4aef0100004aed4aed0100004adb4adb0100004ad54ad50100004ac54ac50100004ac34ac30100004ab14ab10100004a8f4a8f0100004a894a890100004a874a870100004a814a810100004a7d4a7d0100004a6b4a6b0100004a5d4a5d0100004a574a570100004a454a450100004a414a410100004a394a390100004a234a230100004a1d4a1d0100004a0f4a0f0100004a034a0301000049e749e701000049e549e501000049e149e101000049df49df01000049d349d301000049b549b501000049ab49ab0100004997499701000049734973010000496d496d01000049694969010000496349630100004955495501000049454945010000493d493d01000049374937010000492b492b010000491f491f01000049194919010000490d490d0100c700251cc3020000006527d901008b00170c7d0100004903490301000048f748f701000048ef48ef01000048e548e501000048cd48cd01000048b948b901000048a148a1010000489b489b0100004897489701000048794879010000486d486d010000486b486b010000485b485b010000485948590100004855485501000048474847010000483d483d01000048314831010000481d481d0100004819481901000048134813010000480b480b010000480748070100004801480101000047fb47fb01000047ed47ed01000047e147e101000047dd47dd01000047cb47cb01000047c347c301000047bf47bf01000047b147b101000047a547a501000047994799010000478947890100004787478701000047834783010000477d477d01000047714771010000476f476f010000475d475d01000047514751010000474d474d010000474b474b0100004739473901000047354735010000472f472f010000472947290100004723472301000047174717010000470f470f0100004705470501000046f946f901000046e546e501000046df46df01000046d546d501000046d346d301000046cf46cf01000046c946c901000046c746c701000046b146b101000046a946a9010000469d469d010000468d468d010000468b468b01000046814681010000467f467f010000467b467b01000046794679010000465d465d0100004645464501000046434643010000463d463d010000463946390100004633463301000046274627010000462546250100004613461301000046094609010000460346030100004601460101000045f745f701000045f545f501000045ef45ef01000045e345e301000045d945d901000045c745c701000045bb45bb01000045af45af01000045ad45ad01000045a345a3010000458f458f010000457f457f010000457d457d01000045774577010000456145610100004555455501000045534553010000454945490100004541454101000045314531010000452b452b01000045134513010000451145110100004505450501000044fb44fb01000044f944f901000044db44db01000044d744d701000044c944c901000044bf44bf01000044bd44bd01000044ad44ad01000044ab44ab01000044a544a501000044a144a1010000448f448f01000044834483010000446f446f0100c50007056301000044654465010000445944590100004453445301000044514451010000444b444b01000044454445010000443f443f010000443b443b010000442944290100004423442301000044174417010000440b440b0100004409440901000043f943f901000043f143f101000043ed43ed01000043eb43eb01000043e743e701000043e143e101000043cf43cf01000043c743c701000043bd43bd01000043b543b501000043af43af01000043a943a901000043a543a501000043934393010000438d438d010000438b438b0100004369436901000043574357010000434f434f0100004339433901000043374337010000433343330100004327432701000043254325010000431f431f010000430f430f0100004307430701000042f142f101000042e342e301000042dd42dd01000042d342d301000042cb42cb01000042c542c501000042b542b5010000429d429d0100004297429701000042914291010000428942890100004285428501000042834283010000427d427d0100004273427301000042614261010000425b425b010000425542550100004253425301000042434243010000422f422f01000042294229020000003d0e890800000002010001000042234223010000421f421f01000042194219010000420742070100004205420501000041f941f901000041f341f301000041ef41ef01000041e741e701000041cb41cb01000041bf41bf01000041bd41bd01000041b741b701000041ab41ab01000041934193010000417b417b01000041774177010000416b416b0100004165416501000041594159010000413f413f010000413b413b0100004135413501000041334133010000412141210100004115411501000041114111010000410b410b0100004109410901000040f940f901000040f740f701000040eb40eb01000040df40df01000040db40db01000040bd40bd01000040b740b701000040b140b101000040a940a901000040a340a30100004091409101000040874087010000406d406d0100004067406701000040614061010000405d405d0100004045404501000040434043010000403f403f01000040314031010000402b402b0100004025402501000040214021010000401b401b0100003ffd3ffd0100003ff13ff10100003feb3feb0100003fe93fe90100003fdd3fdd0100003fd33fd30100003fcd3fcd0100003fbf3fbf0100003fad3fad0100003f913f910100003f8b3f8b0100003f7d3f7d0100003f793f790100003f673f670100003f653f650100003f5f3f5f0100003f593f590100003f413f410100003f3d3f3d0100003f3b3f3b0100003f373f370100003f0d3f0d0100003f0b3f0b0100003eff3eff0100003eef3eef0100003ee73ee70100003ee13ee10100003edb3edb0100003ed73ed70100003ec93ec90100003ec53ec50100003ec33ec30100003ebf3ebf0100003ebd3ebd0100003eb93eb90100003ea13ea10100003e873e870100003e813e810100003e773e770100003e653e650100003e633e630100003e573e570100003e413e410100003e333e330100003e2f3e2f0100003e293e290100003e233e230100003e1d3e1d0100003e113e110100003e0f3e0f0100003e093e090100003e053e050100003df33df30100003dcf3dcf0100003dc93dc90100003dc13dc10100003dbb3dbb0100003db53db50100003daf3daf0100003dab3dab0100003d9d3d9d0100003d973d970100003d913d910100003d853d850100003d7b3d7b0100003d793d790100003d753d750100003d733d730100003d6f3d6f0100003d433d430100003d3f3d3f0100003d373d370100003d333d330100003d2d3d2d0100003d213d210100003d1f3d1f0100003d1b3d1b0100003d193d190100003d0d3d0d0100003d033d030100003cf73cf70100003cf13cf10100003cdf3cdf0100003cdd3cdd0100003cd13cd10100003cc73cc70100003cbf3cbf0100003cb53cb50100003ca73ca70100003c973c970100003c893c890100003c853c850100003c713c710100003c6b3c6b0100003c653c650100003c5b3c5b0100003c533c530100003c4f3c4f0100003c433c430100003c353c350100003c293c290100003c1f3c1f0100003c173c170100003c113c110100003c0d3c0d0100003c013c010100003bff3bff0100003bf53bf50100003be33be30100003be13be10100003bd73bd70100003bd13bd10100003bcb3bcb0100003bc33bc30100003bb93bb90100003bb73bb70100003bad3bad0100003ba73ba70100003ba53ba50100003b9f3b9f010089003b1f930100003b9b3b9b010083001309b90100003b893b890100003b813b810100003b7b3b7b0100003b713b710100003b5f3b5f0100003b593b590100003b533b530100003b453b450100003b393b390100003b2d3b2d0100003b233b230100003b213b210100003b1b3b1b0100003b113b110100003b033b030100c1000302430100003afd3afd0100003af33af30100003aeb3aeb0100003ae53ae50100003ae13ae10100003ad53ad50100003acd3acd0100003ab73ab70100003aa93aa90100003aa53aa50100003a873a870100003a793a790100003a6d3a6d0100003a673a670100003a633a630100003a5b3a5b0100003a513a510100003a4b3a4b0100003a313a310100003a2b3a2b0100003a273a270100003a1f3a1f0100003a153a150100003a133a130100003a033a0301000039fb39fb01000039ef39ef01000039eb39eb01000039e539e501000039dd39dd020000006124c101007f00351a4b01000039cd39cd01000039bf39bf01000039bb39bb01000039b339b301000039af39af01000039a739a701000039a139a1010000399b399b0100003995399501000039913991010000398b398b01000039833983010000397d397d01000039793979010000396b396b0100bf00110caf010000395b395b010000394d394d01000039413941010000393d393d010000392f392f010000392939290100003925392501000039233923010000391d391d010000390139010100b5002f213b02000000591ef101000038ff38ff01000038e338e302000000531ae90400000005027101000038e138e101000038dd38dd01000038d738d701000038d538d501000038cf38cf01000038c938c901000038c538c501000038b738b701000038a738a701000038993899010000388f388f010000387d387d01000038713871010000386f386f01000038653865010000385f385f0100003857385701000038533853010000384b384b0100003847384701000038413841010000383538350100003833383301000038213821010000380b380b0100003805380501000037f737f701000037f337f301000037f137f101000037df37df01000037d537d501000037c937c901000037ab37ab01000037a937a901000037a337a3010000378d378d010000377f377f0100003775377501000037613761010000375d375d010000374f374f0100003749374901000037453745010000373f373f010000371b371b01000037073707010000370337030100003701370101000036f736f701000036e936e901000036e336e301000036d136d101000036cd36cd01000036bb36bb01000036b936b901000036af36af01000036ad36ad010000368f368f010000368b368b010000366d366d010000366b366b010000366136610100003659365901000036533653010000364f364f010000364d364d010000363b363b0100003637363701000036353635010000363136310100003623362301000036113611010000360736070100003605360501000035ef35ef01000035e735e701000035dd35dd01000035d535d501000035c335c301000035bf35bf01000035bd35bd01000035b735b701000035a135a1010000359b359b01000035993599010000358f358f010000358d358d01000035813581010000357d357d010000357b357b0100003577357701000035713571010000356f356f010000356535650100003551355101000035413541010000353b353b01000035333533010000352d352d010000351d351d010000351735170100003509350901000034ff34ff01000034f134f101000034e134e101000034d334d301000034c934c901000034bb34bb01000034af34af01000034a534a5010000349d349d0100003497349701000034913491010000348b348b01000034813481010000346d346d0100003469346901000034633463020000007131e10100b3001f15ad01000034573457010000345534550100003445344501000034373437010000341b341b0100003419341901000034133413010000340f340f0100003401340101000033fd33fd01000033f133f101000033eb33eb01000033d333d301000033cb33cb01000033c133c101000033b933b901000033ad33ad01000033a333a301000033a133a101000033833383010000337f337f0100003379337901000033733373010000336b336b01000033673367010000335f335f010000335b335b010000334733470100003341334101000033353335010000332f332f010000332b332b01000033253325010000330733070100ad002b1d0f020000004f186101000032f932f901000032f332f3020000006d2e690100a7000d087b01000032ed32ed01000032e932e901000032d132d101000032cf32cf01000032cb32cb01000032c932c901000032b732b701000032b332b301000032ad32ad01000032a732a7010000329f329f01000032993299010000328d328d010000327b327b0100003277327701000032753275010000326f326f010000326b326b01000032633263010000325d325d010000325932590100003235323501000032293229010000321d321d01000032173217010000321532150100003209320901000031ff31ff01000031f731f701000031ed31ed01000031db31db01000031d531d501000031c731c701000031c331c301000031b131b101000031a931a9010000319f319f0100003199319901000031913191010000317f317f01000031733173010000316d316d0100003167316701000031613161010000315d315d010000314b314b010000314531450100003143314301000031393139010000312d312d010000312731270100003121312101000031193119010000310931090100003103310301000030fd30fd01000030fb30fb01000030ef30ef01000030e530e501000030df30df01000030d730d701000030d130d101000030cb30cb01000030c730c701000030bf30bf01000030b930b901000030a930a901000030a330a3010000309530950100003091309101000030853085010000307d307d010000307930790100003071307101000030673067010000305b305b0100003059305901000030553055010000303b303b010000303730370100003029302901000030233023010000300d300d010000300130010100002ff92ff90100002ff52ff50100002fed2fed0100002fe72fe70100002fdd2fdd0100002fdb2fdb0100002fd12fd10100002fcf2fcf0100002fc32fc30100002fb32fb30100002fab2fab0100002fa52fa50100002f832f830100002f812f810100002f7d2f7d0100002f752f750100002f6f2f6f0100002f572f570100002f512f510100002f4d2f4d0100002f4b2f4b0100002f452f450100002f412f410100a300492e7b0100002f292f290100002f272f270100002f112f110100002f0b2f0b0100002f092f090100002f052f050100002eeb2eeb0100002ee72ee70100002ed32ed30100002ecd2ecd0100002ec32ec30100002ec12ec10100002eb72eb70100002eb12eb10100002ea52ea50100002ea32ea30100002e9d2e9d0100002e972e970100002e932e930100002e852e850100002e7f2e7f0100002e792e790100002e6f2e6f0100002e5b2e5b0100002e572e570100002e3f2e3f0100002e392e390100002e372e370100002e332e330100002e2d2e2d0100002e252e250100002e1f2e1f0100002e192e190100002e0d2e0d0100002e072e070100002e032e030100002e012e010100002ddf2ddf0100002dd32dd30100002dc72dc70100002dc52dc50100002db52db50100002db32db30100002da92da90100002da12da10100002d9d2d9d0100002d892d890100002d712d710100002d652d650100002d612d610100002d4d2d4d0100002d492d490100002d432d430100002d3b2d3b0100002d1f2d1f0100002d1d2d1d0100002d072d070100002cff2cff0100002cef2cef0100002ce92ce90100002ce32ce30100002ce12ce10100002cdb2cdb0100002ccf2ccf0100002ccb2ccb020000006b2cb90100002cb72cb70100002cb32cb30100002cad2cad0100002c9f2c9f0100002c932c930100002c872c870100002c812c810100002c772c770100002c692c690100002c592c590100002c572c570100002c412c410100002c392c390100002c352c350100002c2f2c2f0100002c232c230100002c172c170100002c0f2c0f0100002c092c090100002bfd2bfd0100002bf92bf901009d001d11c90100002bf32bf30100002beb2beb0100002be72be70100002bcd2bcd0100002bbd2bbd0100002ba92ba90100002ba52ba50100002ba32ba30100002b992b990100002b972b970100002b8d2b8d0100002b7b2b7b0100002b6f2b6f0100002b6d2b6d0100002b692b690100002b552b550100002b4f2b4f0100002b4b2b4b0100002b3f2b3f0100002b3d2b3d0100002b332b330100002b312b310100002b272b270100002b132b130100002afb2afb0100002af12af10100002aeb2aeb0100002ae32ae30100002add2add0100002acd2acd0100002ac52ac50100002abb2abb0100002ab92ab90100002a9d2a9d0100002a972a970100002a8b2a8b0100002a892a890100002a832a830100002a732a730100002a6d2a6d0100002a6b2a6b0100002a652a650100002a5f2a5f0100002a552a550100002a4f2a4f0100002a2f2a2f0100002a252a250100002a1d2a1d0100002a132a130100002a012a0101000029f329f301000029ed29ed01000029e929e901000029e329e301000029d729d701000029d529d501000029c329c301000029bf29bf01000029ab29ab01000029a729a701000029a129a1010000299b299b010000298f298f010000298729870100002983298301000029752975010000296f296f0100002969296901000029652965010000295d295d01000029472947010000293f293f010000292329230100002921292101000029112911010000290529050100002903290301000028f728f701000028ed28ed01000028df28df01000028db28db01000028d928d901000028d528d501000028c128c101000028bd28bd01000028bb28bb010000289f289f0100002897289701000028812881010000287528750100002867286701000028612861010000285d285d010000285b285b0100002851285101000028492849010000283f283f010000283d283d0100002831283101000028212821010000281f281f010000281b281b020000004713b10100670029107f01000028132813010000280d280d01000028072807030000000b05330100002803280301000027ef27ef01000027e327e30100970043278501000027d127d101000027c527c501000027c127c101000027b927b901000027b327b301000027af27af01000027a727a7010000279d279d010000279b279b01000027952795010000277f277f0100002777277701000027732773010000276d276d010000276b276b010000275f275f0100002755275501000027532753010000274d274d0100002737273701000027352735010000271927190100002717271701000026f526f501000026ef26ef01000026dd26dd01000026d526d501000026cb26cb01000026c926c901000026c326c301000026b326b301000026ad26ad010000269f269f010000269b269b010000268f268f0100002683268301000026812681010000267b267b010000266f266f01000026692669010000266526650100002659265901000026532653010000264b264b010000263f263f010000263b263b01000026352635010000262926290100002627262701000026152615010000260f260f010000260b260b0100002605260501000025f925f901000025f725f701000025e125e101000025d925d901000025cf25cf01000025cd25cd01000025bd25bd01000025b125b101000025ab25ab010000259f259f010000259d259d0100002597259701000025932593010000258d258d0100002581258101000025732573010000254f254f010000254b254b01000025432543010000253d253d01000025312531010000252725270100002519251901000025132513010000250725070100002501250101000024fb24fb01000024f724f701000024f524f501000024df24df01000024dd24dd01000024d924d901000024d724d701000024cd24cd01000024cb24cb01000024c524c501000024bb24bb01000024b524b501000024af24af01000024a124a1010000249b249b01000024852485010000247f247f010000247d247d01000024792479010000246b246b01000024672467010000245f245f010000244d244d0100002443244301000024412441010000243d243d010000242924290100002419241901000024172417010000240b240b0100002405240501000023f923f901000023f323f301000023ef23ef01000023e323e301000023dd23dd01000023d523d501000023c923c901000023c523c501000023bf23bf01000023b123b101000023ad23ad01000023a723a701000023952395010000238f238f01000023832383010000236b236b01000023632363010000235923590100002353235301000023512351010000234523450100002335233501000023332333010000232f232f0100002329232901000023272327010000230b230b010000230923090100002303230301000022f722f701000022ed22ed01000022e522e501000022e122e101000022db22db01000022bd22bd01000022b722b701000022a322a3010000229f229f010000229d229d010000229122910100002287228701000022852285010000227f227f01000022752275010000227322730100002267226701000022632263010000224f224f010000224b224b0100002239223901000022312231010000222b222b0100002225222501000022212221010000221b221b010000220f220f010000220922090100002203220301000021fb21fb01000021f521f501000021f121f101000021e921e901000021e521e501000021dd21dd01000021d721d701000021c721c701000021c121c101000021b521b501000021b321b301000021af21af01000021a121a1010000219721970100002195219501000021852185010000217d217d01000021732173010000215f215f010000215b215b01000021592159010000214f214f01000021492149010000214121410100002135213501000021132113010000210d210d01000020ff20ff01000020fb20fb01000020ef20ef01000020ed20ed01000020e720e701000020e320e301000020c520c501000020c320c301000020b920b901000020b120b101000020ab20ab010095002515890100650017091301000020a120a101000020892089010000207d207d01000020772077010000206920690100002065206501000020632063010000205f205f01000020512051010000204d204d0100002047204701000020332033010000202d202d0100002029202901000020272027010000201d201d010000201b201b010000201120110100001fff1fff0100001ff31ff30100001feb1feb0100001fe71fe70100001fe11fe10100001fd31fd30100001fbb1fbb0100001fb51fb50100001faf1faf0100001fa51fa50100001f9d1f9d0100001f991f990100001f971f970100001f911f910100001f851f850100001f7b1f7b0100001f751f750100001f671f670100001f511f510100001f4b1f4b0100001f491f490100001f391f390100001f1b1f1b0100001f0f1f0f0100001f0d1f0d0100001f011f010100001efd1efd0100001ef71ef70100001eef1eef0100001ee31ee30100001edd1edd0100001ecb1ecb0100001ec71ec70100001ec51ec50100001ec11ec10100001ebb1ebb0100001ead1ead0100001ea11ea10100001e951e950100001e8f1e8f0100001e891e8901008b000703cd0100001e711e710100001e6d1e6d0100001e4f1e4f0100001e4d1e4d0100001e491e490100001e3d1e3d0100001e2f1e2f0100001e2b1e2b0100001e251e250100001e171e170100001e131e130100001e0b1e0b0100001e071e070100001e011e010100001df91df90100001df51df50100001de11de10100001ddb1ddb0100001dd71dd70100001dc51dc50100001db71db70100001db31db30100001da71da70100001da51da50100001d9f1d9f0100001d991d990100001d951d950100001d891d890100001d871d870100001d7d1d7d0100001d7b1d7b02003d000200f40100001d751d750100001d711d710100001d691d690100001d631d630100001d5d1d5d0100001d531d530100001d4b1d4b0100001d411d410100001d3f1d3f0100001d391d390100001d351d350100001d231d230100001d211d210100001d1b1d1b0100001d091d090100001cf91cf90100001cf31cf30100001ce11ce10100001cc91cc90100001cb71cb70100001cb51cb50100001ca51ca50100001ca31ca30100001c991c990100001c8d1c8d0100001c8b1c8b0100001c811c810100001c731c730100001c551c550100001c4f1c4f0100001c4b1c4b0100001c451c450100001c3d1c3d0100001c331c330100001c2d1c2d0100001c2b1c2b0100001c271c270100001c191c190100001c131c130100001c091c090100001bf71bf70100001bef1bef0100001bd91bd90100001bd71bd70100001bd11bd10100001bc51bc50100001bbf1bbf0100001ba71ba70100001b9d1b9d0100001b911b910100001b831b830100001b7f1b7f0100001b731b730100001b6b1b6b0100001b651b650100001b591b590100001b551b550100001b4f1b4f0100001b471b470100001b411b410100001b3b1b3b0100001b371b370100001b311b310100001b2f1b2f0100001b251b250100001b231b230100001b051b050100001aff1aff0100001afb1afb0100001af31af30100001ae31ae30100001ad71ad70100001ad51ad50100001acf1acf0100001ac91ac90100001ab91ab90100001ab11ab10100001aad1aad0100001aab1aab0100001aa71aa70100001a931a930100001a891a890100001a871a870100001a7d1a7d0100001a7b1a7b0100001a6b1a6b020000003b0d9901008900130a2b0100001a691a690100001a511a510100001a4d1a4d0100001a3f1a3f0100001a351a350100001a2f1a2f0100001a2d1a2d010083000301890100001a231a230100001a211a210100001a171a170100001a111a110100001a051a050100001a031a0301000019fd19fd01000019ed19ed01000019db19db01000019cf19cf01000019c719c701000019b519b501000019b119b101000019ab19ab01000019a919a90100610035141501000019a319a30100001999199901000019971997010000199319930100001981198101000019791979010000195b195b01007f0011086f0100001951195101000019491949010000194519450100001933193301000019311931010059002f1057010000191b191b0100530005019f0100001915191501000018fd18fd01000018f518f501000018eb18eb01000018e518e501000018df18df01000018d918d901000018d718d701000018d118d101000018c718c701000018c118c101000018b918b901000018b318b301000018ad18ad01000018a718a7010000189d189d010000189b189b010000188f188f01000018851885010000187f187f010000187d187d01000018771877010000187118710100001867186701000018551855010000184d184d0100001849184901000018431843010000183b183b0100001837183701000018351835010000181d181d010000181318130100001807180701000017ff17ff01000017f517f501000017f317f301000017e917e901000017e117e101000017d517d501000017cb17cb01000017c917c901000017bf17bf01000017b917b901000017b317b301000017a517a5010000179f179f010000179b179b01000017951795010000178d178d010000177b177b0100001777177701000017631763010000175d175d01000017411741010000173317330100001727172701000017231723010000170f170f010071001f0daf0100001709170901000016f916f901000016f716f701000016ed16ed01000016eb16eb01000016e516e501000016e116e101000016db16db01000016d916d901000016d316d301000016cf16cf01000016c316c301000016bd16bd01000016b516b501000016af16af01000016a916a9010000169f169f01004f002b0d450100001697169701006d000d05890100001693169301000016751675010000166f166f010000166d166d0100001669166901000016551655010000164f164f01000016451645010000163d163d010000163916390100001633163301000016251625010000161b161b010000161916190100001615161501000016131613010000160f160f010000160916090100001607160701000015f715f701000015d715d701000015cd15cd01000015c515c501000015c115c101000015bb15bb01000015b515b5010000159b159b0100001597159701000015911591010000158f158f01000015831583010000157f157f010000157d157d010000156b156b0100001567156701000015651565010000155f155f010000154915490100001543154301000015411541010000153d153d01000015371537010000152b152b0100001529152901000015251525010000151f151f0100001517151701000015111511010000150b150b0100001505150501000014e714e701000014e314e301000014d514d5020000004914d101000014cb14cb01000014bd14bd01000014b714b701000014b114b101000014a114a1010000149f149f01000014991499010000148d148d0100001475147501000014711471010000146f146f010000146b146b01000014591459010000144d144d01000014451445010000143b143b01000014331433010000142f142f01000014211421010000141b141b01000013ff13ff01000013f913f901000013f313f301000013ed13ed01000013eb13eb01000013df13df01000013d913d901000013d513d501000013c313c301000013bb13bb01000013af13af010000139f139f010000139d139d0100001393139301000013911391010000138b138b0100001387138701000013811381010000137b137b010000136d136d0100001369136901000013671367010000135d135d01006b001d0c1f01000013571357010000134f134f01000013491349010000134513450100001343134301000013371337010000132d132d0100001327132701000013191319010000130d130d0100001307130701000012fd12fd01000012df12df01000012d112d101000012cd12cd01000012c112c101000012bf12bf01000012b912b901000012b512b501000012b312b301000012af12af01000012971297010000128f128f010000127d127d010000127912790100001273127301000012711271010000125f125f0100001253125301000012471247010000124112410100001237123701000012311231010000122b122b0100001229122901000012231223010000121f121f010000121d121d010000120d120d01000011fb11fb01000011f511f501000011ef11ef01000011e711e701000011d711d701000011d111d101000011c511c501000011c311c301000011ab11ab01000011a711a701000011a511a501000011a111a101004700290b5f010000119b119b010067000b046d010000118d118d020000004311890100001183118301000011811181010000116f116f0100001169116901000011631163010000115f115f01000011591159010000114711470100001145114501000011391139010000112d112d0100001127112701000011151115010000110b110b0100001105110501000010fd10fd01000010f310f301000010f110f101000010e710e701000010c910c901000010c110c101000010bb10bb01000010b110b101000010af10af01000010a510a501000010a310a3010000109d109d01000010931093010000109110910100001087108701000010851085010000107b107b01000010791079010000107310730100001069106901000010511051010000103f103f010000103d103d01000010391039010000102b102b0100001025102501000010211021010000101f101f010000100f100f010000100310030100000ffd0ffd0100000ffb0ffb0100000fef0fef0100000fe90fe90100000fd90fd90100000fd30fd30100000fd10fd10100000fbb0fbb0100000fb50fb50100000fb30fb30100000fad0fad0100000fa70fa70100000fa30fa30100000fa10fa10100000f950f950100000f7f0f7f0100000f6b0f6b0100000f670f670100000f5b0f5b0100000f590f590100000f530f530100000f4f0f4f0100000f4d0f4d0100000f470f470100000f430f430100000f310f310100000f290f290100000f250f250100000f170f170100000f0d0f0d0100000f0b0f0b0100000f070f070100000ef90ef90100000eef0eef0100000eed0eed0100000edb0edb0100000ed50ed50100000ed10ed10100000ec30ec30100000eb90eb90100000eb70eb70100000eb10eb10100000e9b0e9b0100000e950e950100000e8f0e8f0100000e870e870100000e7d0e7d0100000e750e750100000e710e710100000e6b0e6b0100000e5d0e5d0100000e590e590100000e570e570100000e4b0e4b0100000e3b0e3b0100000e350e350100000e2f0e2f0100000e270e27010025001703530100000e210e210100000e1d0e1d0100000e170e170100000e090e090100000dff0dff0100000dfd0dfd0100000df30df30100000de70de70100000de50de50100000ddb0ddb0100000dd50dd50100000dd30dd30100000dcd0dcd0100000dc90dc90100000dc70dc70100000dbd0dbd0100000db70db70100000dab0dab0100000da30da30100000d8d0d8d0100000d8b0d8b0100000d870d870100000d850d850100000d810d810100000d790d790100000d690d690100000d550d550100000d4f0d4f0100000d3f0d3f010065000702c30100000d3d0d3d0100000d2d0d2d0100000d2b0d2b0100000d210d210100000d1f0d1f0100000d130d130100000d0f0d0f0100000d030d030100000d010d010100000cfb0cfb0100000cf70cf70100000cf10cf10100000ceb0ceb0100000ce50ce50100000ce30ce301003d0002007a0100000cc70cc70100000cbb0cbb0100000cb90cb90100000cb50cb50100000cb30cb30100000c9d0c9d0100000c950c950100000c910c910100000c890c890100000c830c830100000c770c770100000c730c730100000c6d0c6d0100000c610c610100000c5f0c5f0100000c5b0c5b0100000c410c410100000c310c310100000c2f0c2f0100000c250c250100000c110c110100000c0b0c0b0100000c070c070100000bfb0bfb0100000bf50bf50100000be90be90100000be10be10100000bdd0bdd0100000bcf0bcf0100000bcb0bcb0100000bc30bc30100000bb90bb90100000bb70bb70100000b9b0b9b0100000b990b990100000b930b930100000b8d0b8d0100000b890b890100000b7b0b7b0100000b6f0b6f0100000b650b650100000b5d0b5d0100000b570b5701003b001304610100000b510b510100000b470b470100000b3f0b3f050000000300f30100000b2d0b2d0100000b290b290100000b230b230100000b1b0b1b0100000b150b150100000b110b110100000b030b0302000000350af90100000af30af30100000af10af10100000aed0aed010061001106710100000ae70ae70100000ae50ae5020000002f08a1010059000501bd0100000ad90ad90100000acf0acf0100000ac10ac10100000abd0abd0100000ab50ab50100000aab0aab0100000aa90aa90100000a9f0a9f0100000a990a990100000a970a970100000a930a930100000a8b0a8b0100000a850a850100000a810a810100000a7f0a7f0100000a7b0a7b0100000a750a750100000a6f0a6f0100000a670a670100000a630a630100000a610a610100000a570a570100000a490a490100000a3d0a3d0100000a390a390100000a310a310100000a210a210100000a1f0a1f0100000a130a13010053001f0a0d01000009fd09fd01000009f709f701000009f509f501000009ef09ef01000009eb09eb01000009e309e301000009d909d901000009c709c7020000002b073901004f000d040301000009ad09ad01000009a909a901000009a309a3010000099b099b010000098f098f01000009890989010000098509850100000977097701000009710971010000096b096b010000095f095f0100000959095901000009550955010000094f094f010000094d094d010000094909490100000943094301000009350935010000092f092f010000092b092b0100000925092501000009230923010000091d091d010000090709070100000905090501000008f908f901000008f508f501000008ef08ef01000008e908e901000008e108e101000008dd08dd01000008db08db01000008cb08cb01000008c308c301000008bf08bf01000008bd08bd01000008ad08ad01000008a508a5010000089f089f010000089b089b010000088308830100000871087101000008690869010000085f085f010000085d085d010000085908590100000853085301000008510851010049001d084501000008410841010000083f083f010000083308330100000829082901000008270827010000082308230100000821082101000008150815010000080f080f0100000805080501000007f707f701000007ed07ed01000007eb07eb01000007e107e101000007db07db01000007d307d301000007cf07cf01000007cd07cd01000007c907c901000007c307c301000007bb07bb01000007b507b5010000079f079f010000079d079d010000078d078d02000000290691010047000b030d010000078b078b0100000779077901000007730773010000076d076d01000007610761010000075707570100000755075501000007510751010000074f074f010000074b074b010000074507450100000737073701000007270727010000071f071f010000071307130100000709070901000006fd06fd01000006fb06fb01000006f706f701000006f106f101000006df06df01000006d906d901000006d306d301000006cd06cd01000006c506c501000006bb06bb01000006b906b901000006ad06ad01000006a306a301000006a106a1010000069d069d0100000685068501000006830683010000067f067f0100000679067901000006650665010000065b065b0100000655065501000006530653010000064d064d010000064906490100000647064701000006410641010000063d063d010000062f062f010000062b062b01000006230623010000061f061f0100000617061701000006110611010000060d060d010000060706070100430017060501000005fb05fb01000005f305f301000005e705e701000005db05db01000005d505d501000005d105d101000005cf05cf01000005cb05cb01000005c905c901000005bf05bf01000005b305b301000005ad05ad01000005ab05ab020000002505590300000007015701000005a705a7010000059f059f010000059905990100000595059501000005930593010000058f058f01000005810581070000000200800100000577057701000005650565010000055d055d0100000557055701000005510551010000052f052f0100000529052901000005270527010000051b051b010000051705170100000515051501000005110511010000050b050b010000050905090100000503050301000004ff04ff01000004fd04fd01000004eb04eb01000004e104e101000004d504d501000004cf04cf01003d0013048701000004cd04cd01003b000300b101000004c704c701000004c104c101000004bd04bd01000004b104b101000004a904a90100350011038501000004a304a301002f000500eb010000049d049d01000004930493010000048b048b01000004810481010000047f047f0100000469046901000004630463010000045d045d01000004550455010000044f044f010000044904490100000445044501000004430443010000043f043f010000042d042d0100000427042701000004250425010000041b041b020000001f03c101002b000d022f01000004190419010000040f040f010000040904090100000407040701000003fd03fd01000003fb03fb01000003f503f501000003f103f101000003e503e501000003df03df01000003d703d701000003d103d101000003cb03cb01000003c703c701000003b903b901000003b303b301000003ad03ad01000003a903a901000003a103a101000003970397010000038f038f010000038b038b010000037703770100000373037301000003710371010000036d036d010000035f035f010000035b035b0100000359035901000003550355020000001d034901000003470347010000033d033d010000033b033b0100000337033701000003350335010000032b032b010029000b01c301000003290329010000031d031d01000003130313010000030503050100000301030101000002f902f901000002f502f501000002ef02ef01000002e702e701000002e302e301000002dd02dd01000002d702d701000002cf02cf01000002c502c501000002bd02bd01000002b302b301000002ab02ab01000002a502a501000002a102a10100000295029501000002930293010000028d028d01000002870287010000028302830100000281028101000002770277010000026b026b0100000269026901000002650265010000025f025f0100000259025901000002570257020000001702110100250007010301000002510251010000024b024b0100000241024106000000020040010000023b023b0100000239023901000002330233010000022d022d01000002230223010000021d021d010000020b020b0100000209020901000001fd01fd01000001f701f7020000001301690400000003005101000001f301f301000001eb01eb020000001101210300000005007d01000001e701e701000001df01df01000001d301d301000001cf01cf01000001cd01cd01000001c901c901000001c101c101000001bb01bb01000001b701b701001f000d019301000001b101b101000001af01af01000001a501a501000001a301a30100000199019901000001910191010000018d018d01000001850185010000017f017f010000017b017b01000001750175010000016f016f0100000167016701000001610161010000015d015d010000015b015b01000001510151010000014b014b01001d000b013f010000013d013d01000001390139010000013701370100000133013301000001250125010000011b011b0100000119011901000001150115010000010f010f010000010d010d010000010701070100000101010101000000fb00fb01000000f100f101000000ef00ef01000000e900e9010017000700a101000000e500e50500000002002001000000e300e301000000df00df01000000d300d301000000c700c701000000c500c50100130003003901000000c100c10100110005005501000000bf00bf01000000b500b501000000b300b301000000ad00ad020000000d00a901000000a700a701000000a300a3010000009d009d0100000097009701000000950095010000008b008b0100000089008901000000830083010000007f007f020000000b007901000000710071010000006d006d010000006b006b01000000670067010000006500650100000061006101000000590059020000000700310400000002001001000000530053010000004f004f0300000003001b02000000050019010000004900490100000047004701000000430043010000003d003d010000003b003b01000000350035010000002f002f010000002b002b0100000029002901000000250025010000001f001f0100070002000e010000001d001d0100050003000f010000001700170100000013001301000000110011010000000d000d010000000b000b0300000002000802000000030009010000000700070100000005000502000000020004010000000300030100000002000200000000000000
end TwoUp
end

section
namespace TwoUp
def bc : ℕ := 26987
def bw (t : ℕ) : ℕ := (1:ℕ) <<< (4*t)
def beam (t p : ℕ) : ℕ := (bw t - 1) / (bw p - 1)
def bd (m k : ℕ) : ℕ := m / 16^k % 16
def bmark (p v : ℕ) : ℕ := if p ∣ v then 1 else 0

lemma bw_eq (t : ℕ) : bw t = 16^t := by
  rw [bw, Nat.shiftLeft_eq, one_mul, Nat.pow_mul]

lemma bd_lt (m k : ℕ) : bd m k < 16 := Nat.mod_lt _ (by decide)

lemma bd_add {m n k : ℕ} (h : ∀ i ≤ k, bd m i + bd n i < 16) :
    bd (m + n) k = bd m k + bd n k := by
  have aux : (m+n)/16^k = m/16^k + n/16^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [pow_succ, ← Nat.div_div_eq_div_mul]
      rw [ih (fun i hi => h i (by omega)), Nat.add_div (by decide : 0 < 16)]
      have hk := h k (by omega)
      unfold bd at hk
      rw [if_neg (by omega), Nat.add_zero]
  unfold bd
  rw [aux,Nat.add_mod]; exact Nat.mod_eq_of_lt (h k le_rfl)

lemma bd_mul {m n k : ℕ} (h : ∀ i ≤ k, n * bd m i < 16) :
    bd (n * m) k = n * bd m k := by
  induction n generalizing k with
  | zero => simp [bd]
  | succ n ih =>
    have hh (i : ℕ) (hi : i ≤ k) : n * bd m i < 16 := by
      have := h i hi
      rw [Nat.succ_mul] at this
      omega
    have aux (i : ℕ) (hi : i ≤ k) : bd (n*m) i = n*bd m i := by
      exact ih (k:=i) (fun r hr => hh r (by omega))
    rw [Nat.succ_mul,bd_add (fun i hi => by rw [aux i hi, ← Nat.succ_mul]; exact h i hi),
      aux k le_rfl,Nat.succ_mul]

lemma bd_and (m n k : ℕ) : bd (m &&& n) k = bd m k &&& bd n k := by
  unfold bd
  have hr (x : ℕ) : x / 16^k = x >>> (4*k) := by
    rw [Nat.shiftRight_eq_div_pow,Nat.pow_mul]
  rw [hr,hr,hr,Nat.shiftRight_and_distrib]
  exact Nat.and_mod_two_pow (n:=4)

lemma beam_div {k t : ℕ} (h : k ≤ t) (p : ℕ) : beam t p / 16^k = beam (t-k) p := by
  simp only [beam,bw_eq]
  rw [Nat.div_div_eq_div_mul, mul_comm (_ - 1), ← Nat.div_div_eq_div_mul]
  congr 1
  have e : 16^(t-k)*16^k = 16^t := Nat.pow_sub_mul_pow _ h
  have l : 0 < 16^k := by positivity
  have r : 0 < 16^(t-k) := by positivity
  apply Nat.div_eq_of_lt_le
  · rw [Nat.sub_mul,one_mul,e]; omega
  · rw [Nat.sub_add_cancel r,e]; exact Nat.sub_lt (by positivity) (by decide)

lemma beam_low {p t : ℕ} (ht : 0 < t) : beam t p % 16 = bmark p t := by
  by_cases hp : p = 0
  · simp [hp,beam,bw_eq,bmark,ht.ne']
  induction t using Nat.strong_induction_on with
  | h t ih =>
    rcases lt_trichotomy t p with hl|he|hg
    · have h : 16^t - 1 < 16^p - 1 := by
        have := Nat.pow_lt_pow_of_lt (by decide : 1 < 16) hl
        have : 0 < 16^t := by positivity
        omega
      simp [beam,bw_eq,Nat.div_eq_of_lt h,bmark,show ¬p ∣ t from fun e => hl.not_ge (Nat.le_of_dvd ht e)]
    · subst p
      have h : 0 < 16^t - 1 := by
        have := Nat.pow_lt_pow_of_lt (by decide : 1 < 16) ht
        simp only [pow_zero] at this
        omega
      simp [beam,bw_eq,Nat.div_self h,bmark]
    · have h : 0 < 16^p - 1 := by
        have := Nat.pow_lt_pow_of_lt (by decide : 1 < 16) (Nat.pos_of_ne_zero hp)
        simp only [pow_zero] at this
        omega
      have heq : beam t p = beam (t-p) p + 16^(t-p) := by
        simp only [beam,bw_eq]
        have eq : 16^t - 1 = (16^(t-p)-1) + 16^(t-p)*(16^p-1) := by
          have e := Nat.pow_sub_mul_pow 16 hg.le
          have : 0 < 16^(t-p) := by positivity
          rw [Nat.mul_sub,mul_one,e]
          have := Nat.pow_le_pow_right (by decide : 0 < 16) (show t-p ≤ t by omega)
          omega
        rw [eq,Nat.add_mul_div_right _ _ h]
      have hh : 16 ∣ 16^(t-p) := dvd_pow_self 16 (by omega)
      have ht' : p ∣ t-p ↔ p ∣ t := Nat.dvd_sub_iff_left hg.le (dvd_refl p)
      rw [heq,Nat.add_mod,Nat.mod_eq_zero_of_dvd hh,Nat.add_zero,Nat.mod_mod,
        ih (t-p) (by omega) (by omega)]
      simp [bmark,ht']

lemma bd_beam {k t : ℕ} (h : k < t) (p : ℕ) : bd (beam t p) k = bmark p (t-k) := by
  rw [bd,beam_div h.le,beam_low (by omega)]

lemma bd_beam_one {k t : ℕ} (h : k < t) : bd (beam t 1) k = 1 := by
  simp [bd_beam h,bmark]

lemma bd_beam_le {k t : ℕ} (h : k < t) (p : ℕ) : bd (beam t p) k ≤ 1 := by
  rw [bd_beam h,bmark]; split <;> omega

lemma bd_beam_scale {k t n : ℕ} (h : k < t) (hn : n < 16) : bd (n * beam t 1) k = n := by
  rw [bd_mul (fun i hi => by rw [bd_beam_one (by omega),Nat.mul_one]; exact hn),
      bd_beam_one h,Nat.mul_one]

lemma bd_flash (k j : ℕ) : bd (bw j) k = if j=k then 1 else 0 := by
  rw [bw_eq,bd]
  rcases lt_trichotomy j k with hl|he|hg
  · rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_of_lt (by decide : 1 < 16) hl), if_neg hl.ne]
  · subst j
    rw [Nat.div_self (by positivity),if_pos rfl]
  · have ht : 16 ∣ 16^(j-k) := dvd_pow_self 16 (by omega)
    have heq : 16^j / 16^k = 16^(j-k) := by
      exact Nat.div_eq_of_eq_mul_right (by positivity) (by rw [mul_comm,Nat.pow_sub_mul_pow _ hg.le])
    rw [heq,Nat.mod_eq_zero_of_dvd ht,if_neg hg.ne']
end TwoUp
namespace TwoUp
def bLow (m : ℕ) : Bool := (m &&& (8 * beam bc 1)) == 0
def bselect (m x : ℕ) : Bool :=
  (((m + 7 * beam bc 1) &&& (8 * beam bc 1)) >>> (4 * (bc - x))) ==
    8 * beam (x-1) 1 * 16

lemma bbit {u : ℕ} (h : u < 16) : (u &&& 8 = 0) ↔ u < 8 := by
  interval_cases u <;> decide

lemma bd_low {m k : ℕ} (h : bLow m = true) (hk : k < bc) : bd m k < 8 := by
  have he := congrArg (fun z => bd z k) (beq_iff_eq.mp h)
  rw [bd_and, bd_beam_scale hk (by decide : 8 < 16)] at he
  apply (bbit (bd_lt m k)).mp
  simpa [bd] using he

lemma bd_move (m d k : ℕ) : bd (m >>> (4*d)) k = bd m (d+k) := by
  unfold bd
  rw [Nat.shiftRight_eq_div_pow,Nat.pow_mul,Nat.div_div_eq_div_mul,pow_add]

lemma bd_move16 (m k : ℕ) : bd (m*16) (k+1) = bd m k := by
  unfold bd
  rw [pow_succ,mul_comm (16^k),← Nat.div_div_eq_div_mul,Nat.mul_div_cancel _ (by decide)]

lemma bselect_sound {m x v : ℕ} (h : bselect m x = true) (l : bLow m = true)
    (hv : 0 < v) (hvx : v ≤ x) (hx : x ≤ bc) :
    bd m (bc-v) = 0 ↔ v = x := by
  have hk : bc-v < bc := by omega
  have he := congrArg (fun z => bd z (x-v)) (beq_iff_eq.mp h)
  have no (i : ℕ) (hi : i ≤ bc-v) : bd m i + bd (7 * beam bc 1) i < 16 := by
    have h' : i < bc := by omega
    rw [bd_beam_scale h' (by decide : 7 < 16)]
    have := bd_low l h'
    omega
  rw [bd_move,show bc-x+(x-v)=bc-v by omega,bd_and,bd_add no,
    bd_beam_scale hk (by decide : 7 < 16), bd_beam_scale hk (by decide : 8 < 16)] at he
  have ht := bd_low l hk
  have hiff : (bd m (bc-v) + 7 &&& 8 = 0) ↔ bd m (bc-v) = 0 := by
    rw [bbit (by omega)]; omega
  rw [← hiff, he]
  rcases hvx.eq_or_lt with rfl|lt
  · rw [Nat.sub_self]; simp [bd]
  · obtain ⟨k,hk'⟩ := Nat.exists_eq_succ_of_ne_zero (show x-v ≠ 0 by omega)
    rw [hk',bd_move16,bd_beam_scale (show k < x-1 by omega) (by decide : 8 < 16)]
    omega

end TwoUp
namespace TwoUp

def bsum (w : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ Finset.Icc (n/2+1) n, w i

lemma bsum_step (w : ℕ → ℕ) (n : ℕ) :
    bsum w (n+1) + (if (n+1)%2 = 0 then w ((n+1)/2) else 0) = bsum w n + w (n+1) := by
  unfold bsum
  have top : Finset.Icc (n/2+1) (n+1) = insert (n+1) (Finset.Icc (n/2+1) n) := by
    ext i
    simp only [Finset.mem_Icc,Finset.mem_insert]
    omega
  have ht : (∑ i ∈ Finset.Icc (n/2+1) (n+1), w i) =
      (∑ i ∈ Finset.Icc (n/2+1) n, w i) + w (n+1) := by
    rw [top, Finset.sum_insert (by simp), add_comm]
  rw [← ht]
  split
  · rename_i he
    have bot : Finset.Icc (n/2+1) (n+1) =
        insert ((n+1)/2) (Finset.Icc ((n+1)/2+1) (n+1)) := by
      ext i
      simp only [Finset.mem_Icc,Finset.mem_insert]
      omega
    rw [bot, Finset.sum_insert (by simp), add_comm]
  · rw [add_zero,show (n+1)/2 = n/2 by omega]

lemma bsum_zero (w : ℕ → ℕ) (n : ℕ) : bsum w n = 0 ↔
    ∀ i : ℕ, 0 < i → i ≤ n → n < 2*i → w i = 0 := by
  rw [bsum, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  constructor
  · intro h i hi hi' h2
    exact h i (Finset.mem_Icc.mpr ⟨by omega,hi'⟩)
  · intro h i hi
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hi
    exact h i (by omega) hu (by omega)

def bused (x : ℕ → ℕ) (v n : ℕ) : ℕ := ∑ i ∈ Finset.Icc 1 n, if x i = v then 1 else 0

lemma bused_step (x : ℕ → ℕ) (v n : ℕ) :
    bused x v (n+1) = bused x v n + (if x (n+1) = v then 1 else 0) := by
  have top : Finset.Icc 1 (n+1) = insert (n+1) (Finset.Icc 1 n) := by
    ext i
    simp only [Finset.mem_Icc,Finset.mem_insert]
    omega
  unfold bused
  rw [top, Finset.sum_insert (by simp), add_comm]

lemma bused_zero (x : ℕ → ℕ) (v n : ℕ) : bused x v n = 0 ↔
    ∀ i : ℕ, 0 < i → i ≤ n → x i ≠ v := by
  rw [bused, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp only [Finset.mem_Icc,ite_eq_right_iff,one_ne_zero,imp_false]
  constructor
  · exact fun h i hi hi' => h i ⟨hi,hi'⟩
  · exact fun h i hi => h i hi.1 hi.2

end TwoUp

namespace TwoUp

def bgood (p : ℕ) : Bool :=
  p == 0 || if p < 257 then decide (Nat.Prime p)
    else decide (p < 65536) && Nat.gcd p (Nat.factorial 256) == 1

lemma bprime_valid {p : ℕ} (h : bgood p = true) : p = 0 ∨ p.Prime := by
  rw [bgood, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h|h
  · exact Or.inl h
  right
  split at h
  · exact of_decide_eq_true h
  · rw [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨hhigh,hg⟩ := h
    by_contra hn
    have hp := Nat.minFac_prime (show p ≠ 1 by omega)
    have hsq := Nat.minFac_sq_le_self (show 0 < p by omega) hn
    have hle : p.minFac ≤ 256 := by nlinarith
    have hd := Nat.dvd_gcd (Nat.minFac_dvd p) (Nat.dvd_factorial hp.pos hle)
    rw [hg] at hd
    exact hp.not_dvd_one hd

lemma bmark_iff {v p q r : ℕ} (hv : 0 < v) (hp : p = 0 ∨ p.Prime)
    (hq : q = 0 ∨ q.Prime) (hr : p = 0 ↔ r = 0) :
    bmark p v + bmark q v = 0 ↔ Nat.Coprime v (p^r * max 1 q) := by
  have eq (d : ℕ) : bmark d v = 0 ↔ ¬d ∣ v := by simp [bmark]
  rw [Nat.add_eq_zero_iff, eq, eq, Nat.coprime_mul_iff_right]
  constructor <;> rintro ⟨h1,h2⟩
  · constructor
    · rcases hp with h|h
      · rw [hr.mp h, pow_zero]
        exact Nat.coprime_one_right _
      · exact (h.coprime_iff_not_dvd.mpr h1).symm.pow_right _
    · rcases hq with h|h
      · rw [h, max_eq_left (by decide : 0 ≤ (1:ℕ))]
        exact Nat.coprime_one_right _
      · rw [max_eq_right h.one_le]
        exact (h.coprime_iff_not_dvd.mpr h2).symm
  · constructor
    · rcases hp with h|h
      · simp [h,hv.ne']
      · have hr0 : r ≠ 0 := mt hr.mpr h.ne_zero
        exact h.coprime_iff_not_dvd.mp (Nat.Coprime.coprime_dvd_right (dvd_pow_self p hr0) h1).symm
    · rcases hq with h|h
      · simp [h,hv.ne']
      · rw [max_eq_right h.one_le] at h2
        exact h.coprime_iff_not_dvd.mp h2.symm
end TwoUp

namespace TwoUp

def bwgt (s v i : ℕ) : ℕ := bmark (bp s i) v + bmark (bq s i) v
def bValid (s n m : ℕ) : Prop := ∀ v : ℕ, 2 ≤ v → v ≤ bc →
  bd m (bc-v) = bused (bx s) v n + bsum (bwgt s v) n
def bFact (s i : ℕ) : Prop := (bp s i = 0 ∨ (bp s i).Prime) ∧
  (bq s i = 0 ∨ (bq s i).Prime) ∧ bx s i = (bp s i)^(br s i) * max 1 (bq s i) ∧
  (bp s i = 0 ↔ br s i = 0)
def bReady (s i m : ℕ) : Prop := 2 ≤ bx s i ∧ bx s i ≤ bc ∧
  (∀ v : ℕ, 2 ≤ v → v ≤ bx s i → (bd m (bc-v) = 0 ↔ v = bx s i))

def bray (s i : ℕ) := beam bc (bp s i) + beam bc (bq s i)
def badd (s i m : ℕ) := m + bray s i + bw (bc - bx s i)
def bremove (s i : ℕ) := if i % 2 = 0 then bray s (i/2) else 0
def bnext (s i m : ℕ) := badd s i m - bremove s i

def btest (s i m : ℕ) : Bool :=
  (decide (2 ≤ bx s i) && decide (bx s i ≤ bc) && bLow m && bselect m (bx s i)) &&
  (bgood (bp s i) && bgood (bq s i) && bx s i == (bp s i)^(br s i) * max 1 (bq s i) &&
     (bp s i == 0) == (br s i == 0)) &&
  (bLow (bnext s i m) && decide (bremove s i ≤ badd s i m))

def bLoop (s n m : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => btest s (n+1) m && bLoop s (n+1) (bnext s (n+1) m) k

lemma bd_ray {s i k : ℕ} (hk : k < bc) :
    bd (bray s i) k = bwgt s (bc-k) i := by
  have aux (t : ℕ) (ht : t ≤ k) : bd (beam bc (bp s i)) t + bd (beam bc (bq s i)) t < 16 := by
    have l := bd_beam_le (ht.trans_lt hk) (bp s i)
    have r := bd_beam_le (ht.trans_lt hk) (bq s i)
    omega
  rw [bray, bd_add aux, bd_beam hk, bd_beam hk, bwgt]

lemma bd_ray_le {s i k : ℕ} (hk : k < bc) : bd (bray s i) k ≤ 2 := by
  rw [bd_ray hk,bwgt,bmark,bmark]
  split <;> split <;> omega

lemma bd_wadd {s i m k : ℕ} (hm : bLow m = true) (hk : k < bc) :
    bd (m + bray s i) k = bd m k + bd (bray s i) k := by
  apply bd_add
  intro r hr
  have h := hr.trans_lt hk
  have := bd_low hm h
  have := bd_ray_le (s:=s) (i:=i) h
  omega

lemma bd_added {s i m v : ℕ} (hm : bLow m = true) (hv : 0 < v) (hu : v ≤ bc)
    (hx : bx s i ≤ bc) : bd (badd s i m) (bc-v) =
      bd m (bc-v) + bwgt s v i + (if bx s i = v then 1 else 0) := by
  have hk : bc-v < bc := by omega
  have aux (t : ℕ) (ht : t ≤ bc-v) :
      bd (m + bray s i) t + bd (bw (bc - bx s i)) t < 16 := by
    have h := ht.trans_lt hk
    rw [bd_wadd hm h, bd_flash]
    have := bd_low hm h
    have := bd_ray_le (s:=s) (i:=i) h
    split <;> omega
  rw [badd,bd_add aux,bd_wadd hm hk,bd_ray hk,bd_flash, Nat.sub_sub_self hu]
  simp only [show bc - bx s i = bc - v ↔ bx s i = v by omega]

lemma bd_removed {s i z v : ℕ} (hm : bLow z = true) (hv : 0 < v) (hu : v ≤ bc) :
    bd (z + bremove s i) (bc-v) = bd z (bc-v) +
      (if i % 2 = 0 then bwgt s v (i/2) else 0) := by
  have hk : bc-v < bc := by omega
  unfold bremove
  split
  · rw [bd_wadd hm hk, bd_ray hk,Nat.sub_sub_self hu]
  · simp

lemma btest_sound {s n m : ℕ} (hm : bValid s n m) (ht : btest s (n+1) m = true) :
    bReady s (n+1) m ∧ bFact s (n+1) ∧ bValid s (n+1) (bnext s (n+1) m) := by
  simp only [btest,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ht
  obtain ⟨⟨⟨⟨⟨hl,hu⟩,low⟩,hs⟩,⟨⟨⟨hp,hq⟩,hx⟩,he⟩⟩,hz,hr⟩ := ht
  have hiff : bp s (n+1) = 0 ↔ br s (n+1) = 0 := by
    rw [← beq_iff_eq,he,beq_iff_eq]
  refine ⟨⟨hl,hu,fun v hv hu' => bselect_sound hs low (by omega : 0 < v) hu' hu⟩,
    ⟨bprime_valid hp,bprime_valid hq,hx,hiff⟩,?_⟩
  intro v hv hv'
  have heq : bnext s (n+1) m + bremove s (n+1) = badd s (n+1) m := Nat.sub_add_cancel hr
  have hd := congrArg (fun z => bd z (bc-v)) heq
  rw [bd_removed hz (by omega : 0 < v) hv',bd_added low (by omega : 0 < v) hv' hu,hm v hv hv'] at hd
  rw [bused_step]
  have := bsum_step (bwgt s v) n
  omega

end TwoUp
open OMA.S_oeis_a248381
namespace TwoUp

lemma bChosen {s n m : ℕ} (hm : bValid s n m) (hf : ∀ i, 0 < i → i ≤ n → bFact s i)
    (prev : ∀ i, 0 < i → i ≤ n → A247665 i = bx s i) (hr : bReady s (n+1) m) :
    A247665 (n+1) = bx s (n+1) := by
  obtain ⟨hl,hu,ready⟩ := hr
  have valid (v : ℕ) (hv : 2 ≤ v) (hx : v ≤ bx s (n+1)) :
      OK n v ↔ v = bx s (n+1) := by
    have eq : ∀ i, 0 < i → i ≤ n →
        (bwgt s v i = 0 ↔ Nat.Coprime v (A247665 i)) := by
      intro i hi hi'
      obtain ⟨hp,hq,he,hr'⟩ := hf i hi hi'
      rw [prev _ hi hi',he]
      exact bmark_iff (by omega : 0 < v) hp hq hr'
    rw [← ready v hv hx,hm v hv (hx.trans hu),Nat.add_eq_zero_iff,bused_zero,bsum_zero]
    constructor
    · intro h
      exact ⟨fun i hi hin => (prev i hi hin) ▸ h.2.1 i hi hin,
        fun i hi hin win => (eq i hi hin).mpr (h.2.2 i hi hin win)⟩
    · rintro ⟨fresh,free⟩
      refine ⟨hv,?_,fun i hi hin win => (eq i hi hin).mp (free i hi hin win)⟩
      intro i hi hin
      rw [prev i hi hin]
      exact fresh i hi hin
  exact (valid _ (chosen n).1.1 ((chosen n).2 ((valid _ hl le_rfl).mpr rfl))).mp (chosen n).1
end TwoUp
open OMA.S_oeis_a248381
namespace TwoUp

lemma bLoop_sound {s n m : ℕ} (hm : bValid s n m)
    (hf : ∀ i, 0 < i → i ≤ n → bFact s i)
    (prev : ∀ i, 0 < i → i ≤ n → A247665 i = bx s i) (k : ℕ)
    (ht : bLoop s n m k = true) :
    ∀ i : ℕ, 0 < i → i ≤ n+k → bFact s i ∧ A247665 i = bx s i := by
  induction k generalizing n m with
  | zero => exact fun i hi hi' => ⟨hf i hi hi',prev i hi hi'⟩
  | succ k ih =>
    rw [bLoop,Bool.and_eq_true] at ht
    obtain ⟨ready,fact,valid⟩ := btest_sound hm ht.1
    have chosen' := bChosen hm hf prev ready
    have hf' : ∀ i, 0 < i → i ≤ n+1 → bFact s i := by
      intro i hi hu
      rcases hu.eq_or_lt with rfl|hl
      · exact fact
      · exact hf i hi (by omega)
    have prev' : ∀ i, 0 < i → i ≤ n+1 → A247665 i = bx s i := by
      intro i hi hu
      rcases hu.eq_or_lt with rfl|hl
      · exact chosen'
      · exact prev i hi (by omega)
    intro i hi hu
    exact ih valid hf' prev' ht.2 i hi (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
lemma b_certified : bLoop bseed 0 (bw (bc-1)) 3071 = true := by decide +kernel

lemma bVerified : ∀ i, 0 < i → i ≤ 3071 → bFact bseed i ∧ A247665 i = bx bseed i := by
  have h : bValid bseed 0 (bw (bc-1)) := by
    intro v hv hu
    rw [bd_flash, if_neg (by omega), eq_comm,Nat.add_eq_zero_iff,bused_zero,bsum_zero]
    constructor <;> intros <;> omega
  exact bLoop_sound h (by intros; omega) (by intros;omega) 3071 b_certified

lemma seed_match : ∀ n : ℕ, 0 < n → n ≤ 3071 → A247665 n = bx bseed n :=
  fun n hn hu => (bVerified n hn hu).2

lemma seed_factors : ∀ n : ℕ, 0 < n → n ≤ 3071 →
    (bp bseed n = 0 ∨ (bp bseed n).Prime) ∧ (bq bseed n = 0 ∨ (bq bseed n).Prime) ∧
    bx bseed n = (bp bseed n)^(br bseed n) * max 1 (bq bseed n) := by
  intro n hn hu
  obtain ⟨hp,hq,hx,_⟩ := (bVerified n hn hu).1
  exact ⟨hp,hq,hx⟩
end TwoUp
end

section
open OMA.S_oeis_a248381
namespace TwoUp.Proof

def cert (n : ℕ) : Bool :=
  bx bseed n != 2187 && (n < 1535 || bq bseed n == 0 || bq bseed n > 49) &&
    (n ≤ 13 || 1855 < n || ((bx bseed n % 3 == 0) ==
      (n == 28 || n == 57 || n == 115 || n == 231 || n == 463 || n == 927 || n == 1855)))

def sweep : ℕ → Bool
  | 0 => true
  | i+1 => cert (i+1) && sweep i

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
lemma sweep_checked : sweep 3071 := by decide +kernel

lemma takeCert {n : ℕ} (hn : 0 < n) (h : n ≤ 3071) :
    bx bseed n ≠ 2187 ∧ (1535 ≤ n → bq bseed n = 0 ∨ 49 < bq bseed n) ∧
    (13 < n → n ≤ 1855 → (3 ∣ bx bseed n ↔
      n = 28 ∨ n = 57 ∨ n = 115 ∨ n = 231 ∨ n = 463 ∨ n = 927 ∨ n = 1855)) := by
  have all (k : ℕ) (hk : n ≤ k) (c : sweep k) : cert n := by
    induction k with
    | zero => omega
    | succ k ih =>
      rw [sweep,Bool.and_eq_true] at c
      rcases Nat.eq_or_lt_of_le hk with hh | lt
      · exact hh.symm ▸ c.1
      · exact ih (by omega) c.2
  have g := all _ h sweep_checked
  simp [cert] at g
  rw [Nat.dvd_iff_mod_eq_zero]
  grind

lemma factorIn {x p q r t : ℕ} (hx : 0 < x)
    (hp : p = 0 ∨ p.Prime) (hq : q = 0 ∨ q.Prime) (eq : x = p^r * max 1 q)
    (ht : t.Prime) (d : t ∣ x) : t = p ∨ t = q := by
  have hh : 0 < p^r := Nat.pos_of_mul_pos_right (by rw [← eq]; exact hx : 0 < p^r * max 1 q)
  rw [eq] at d
  rcases ht.dvd_mul.mp d with hd|hd
  · rcases hp with h0|hpp
    · subst p
      cases r with
      | zero => exact (ht.not_dvd_one hd).elim
      | succ n => simp at hh
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq ht hpp).mp (ht.dvd_of_dvd_pow hd))
  · rcases hq with h0|hqp
    · rw [h0, max_eq_left (by decide : 0 ≤ 1)] at hd
      exact (ht.not_dvd_one hd).elim
    · rw [max_eq_right hqp.pos] at hd
      exact Or.inr ((Nat.prime_dvd_prime_iff_eq ht hqp).mp hd)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
lemma makeStarts (sm : ∀ n : ℕ, 0 < n → n ≤ 3071 → A247665 n = bx bseed n)
    (sf : ∀ n : ℕ, 0 < n → n ≤ 3071 →
      (bp bseed n = 0 ∨ (bp bseed n).Prime) ∧
      (bq bseed n = 0 ∨ (bq bseed n).Prime) ∧
      bx bseed n = (bp bseed n)^(br bseed n) * max 1 (bq bseed n)) :
    Starts := by
  have loc (n : ℕ) (hn : 0 < n) (hu : n ≤ 3071) (t : ℕ) (ht : t.Prime) (d : t ∣ A247665 n) :
      t = bp bseed n ∨ t = bq bseed n := by
    obtain ⟨hp,hq,hx⟩ := sf n hn hu
    exact factorIn (posTerm hn) hp hq ((sm n hn hu).trans hx) ht d
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro n hn hu
    apply le_trans _ (@Finset.card_le_two ℕ _ (bp bseed n) (bq bseed n))
    apply Finset.card_le_card
    intro t ht
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp ht
    simpa only [Finset.mem_insert,Finset.mem_singleton] using loc n hn hu t hp hd
  · intro n hn hu p q hp hq lt hb dp dq
    have l := loc n (by omega) hu
    have g := (takeCert (by omega) hu).2.1 hn
    have := hp.pos
    rcases l p hp dp with c|c <;> rcases l q hq dq with d|d <;> omega
  · apply le_trans _ (leV (j:=1535) (i:=3070) (by decide) (by decide))
    rw [sm 3070 (by decide) (by decide)]
    decide +kernel
  · intro n hn hu
    rw [sm n (by omega) (by omega)]
    exact (takeCert (by omega) (by omega : n ≤ 3071)).2.2 hn hu
  · rw [sm 1855 (by decide) (by decide)]
    decide +kernel
  · intro n hn hu
    rw [sm n hn (by omega)]
    exact (takeCert hn (by omega)).1

theorem initialConditions : Starts := makeStarts seed_match seed_factors
end TwoUp.Proof
end

theorem oma_root_main_oeis_a248381 : type_of% @OMA.S_oeis_a248381.main := by
  have b := TwoUp.Proof.boundsFromStarts TwoUp.midCount TwoUp.Proof.initialConditions
  exact TwoUp.Proof.threePositions b TwoUp.Proof.initialConditions (TwoUp.Proof.partners b)

-- Step tail: by the root (`∀ n, 13 < n → (3 ∣ a n ↔ ∃ k, n = 29 * 2 ^ k - 1)`), the hits i < j (i ≥ 28) are
-- i = 29 * 2 ^ k - 1 and j = 29 * 2 ^ m - 1 with k < m; if m ≥ k + 2 the index 29 * 2 ^ (k + 1) - 1 lies strictly
-- between them and is a hit (root, backward direction), contradicting the no-hit-between hypothesis. So m = k + 1,
-- i.e. j + 1 = 2 * (i + 1), whence i + 1 ∣ 2 * (i + 1) = j + 1.
theorem OMA.solution : OMA.R_oeis_a248381_R2.H2 := by
  intro i j hi hij hai haj hgap
  obtain ⟨k, hk⟩ := (oma_root_main_oeis_a248381 i (by omega)).mp hai
  obtain ⟨m, hm⟩ := (oma_root_main_oeis_a248381 j (by omega)).mp haj
  have hP : 1 ≤ 2 ^ k := by
    first
      | exact Nat.one_le_two_pow
      | exact Nat.two_pow_pos k
  have e1 : 2 ^ (k + 1) = 2 ^ k * 2 := by
    first
      | exact Nat.pow_succ 2 k
      | exact Nat.pow_succ
      | rfl
  have e2 : 2 ^ (k + 2) = 2 ^ (k + 1) * 2 := by
    first
      | exact Nat.pow_succ 2 (k + 1)
      | exact Nat.pow_succ
      | rfl
  have hkm : k < m := by
    by_contra hcon
    have hle : 2 ^ m ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hm1 : m = k + 1 := by
    by_contra hne
    have hle : 2 ^ (k + 2) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
    have hmid : 3 ∣ OMA.S_oeis_a248381.a (29 * 2 ^ (k + 1) - 1) :=
      (oma_root_main_oeis_a248381 (29 * 2 ^ (k + 1) - 1) (by omega)).mpr ⟨k + 1, rfl⟩
    exact hgap (29 * 2 ^ (k + 1) - 1) (by omega) (by omega) hmid
  subst hm1
  first
    | exact ⟨2, by omega⟩
    | (rw [show j + 1 = (i + 1) * 2 by omega]; exact Nat.dvd_mul_right (i + 1) 2)
