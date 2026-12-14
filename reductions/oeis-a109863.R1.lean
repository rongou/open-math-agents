import OMAStatements.S_oeis_a109863

namespace OMA.R_oeis_a109863_R1

open OMA.S_oeis_a109863

/-- Abundance of source palindromes whose complements are prime after
sieving the source up to its cube root. -/
def H1 : Prop := ∀ B : ℕ, ∃ X ≥ B,
  let S := (Finset.Ico X (2*X)).filter fun p =>
    (Nat.digits 10 p).reverse = Nat.digits 10 p ∧ (tensComplement p).Prime ∧ p < p.minFac^3
  X.sqrt.sqrt < S.card

/-- A parity estimate on the same sifted set. The counted cofactor is
prime precisely for the surviving semiprimes, including prime squares. -/
def H2 : Prop := ∃ T : ℕ, ∀ X ≥ T,
  let S := (Finset.Ico X (2*X)).filter fun p =>
    (Nat.digits 10 p).reverse = Nat.digits 10 p ∧ (tensComplement p).Prime ∧ p < p.minFac^3
  2*(S.filter fun p => (p / p.minFac).Prime).card ≤ S.card + X.sqrt.sqrt

lemma nines (l : List ℕ) (digits : ∀ d ∈ l, d < 10) :
    Nat.ofDigits 10 l + Nat.ofDigits 10 (l.map (9-·)) + 1 = 10^l.length := by
  induction l with
  | nil => decide
  | cons a l ih =>
    have ha := digits a (by simp)
    have h := ih (fun d hd => digits d (by simp [hd]))
    simp only [List.map_cons, Nat.ofDigits_cons, List.length_cons, pow_succ]
    omega

/-- In a palindromic word all discarded high-end zeros are paired with
low-end zeros. This recovers its original length from its nonzero value. -/
lemma palindrome_width {l : List ℕ} (pal : l.Palindrome)
    (digits : ∀ d ∈ l, d < 10) (pos : 0 < Nat.ofDigits 10 l) :
    let D := Nat.digits 10 (Nat.ofDigits 10 l)
    l.length = D.length + (D.takeWhile (· == 0)).length := by
  induction pal with
  | nil => simp at pos
  | singleton a =>
    have an : a ≠ 0 := by simpa using pos.ne'
    have normal := Nat.digits_ofDigits 10 (by decide) [a] digits (by simp [an])
    dsimp only
    rw [normal]
    simp [an]
  | @cons_concat a m ihp ih =>
    by_cases az : a = 0
    · subst a
      have eq : Nat.ofDigits 10 (0 :: (m ++ [0])) = 10*Nat.ofDigits 10 m := by
        simp [Nat.ofDigits_cons]
      rw [eq] at pos ⊢
      have hpos : 0 < Nat.ofDigits 10 m := Nat.pos_of_mul_pos_left pos
      have h := ih (fun d hd => digits d (by simp [hd])) hpos
      rw [Nat.digits_base_mul (by decide) hpos]
      simp only [List.length_cons, List.length_append, List.length_nil,
        List.takeWhile_cons, beq_self_eq_true, ↓reduceIte] at *
      omega
    · have normal := Nat.digits_ofDigits 10 (by decide) (a :: (m ++ [a])) digits
          (by
            intro hn
            change ((a :: m) ++ [a]).getLast _ ≠ 0
            rw [List.getLast_append_of_right_ne_nil _ _ (by simp)]
            exact az)
      dsimp only
      rw [normal]
      simp [az]

/-- Width, padded palindrome and unique inverse, all read from the output q. -/
lemma decode {p q : ℕ} (hp : IsA109862 p) (hq : q = tensComplement p) :
    let D := Nat.digits 10 (q-1)
    let z := (D.takeWhile (· == 0)).length
    (Nat.digits 10 p).length = D.length + z ∧
      (D ++ List.replicate z 0).Palindrome ∧ p = 10^(D.length+z)-q := by
  let u := Nat.digits 10 p
  let v := u.map (9-·)
  have uv := nines u (fun _ hd => Nat.digits_lt_base (by decide) hd)
  change Nat.ofDigits 10 u + Nat.ofDigits 10 v + 1 = 10^u.length at uv
  have val : Nat.ofDigits 10 u = p := Nat.ofDigits_digits _ _
  rw [val] at uv
  change q = 10^u.length-p at hq
  have qprime : q.Prime := by
    change q = tensComplement p at hq
    exact hq ▸ hp.2.2
  have mag : Nat.ofDigits 10 v = q-1 := by omega
  have hv : v.Palindrome := (List.Palindrome.of_reverse_eq hp.2.1).map (9-·)
  have bound : ∀ d ∈ v, d < 10 := by
    intro d hd
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hd
    omega
  have positive : 0 < Nat.ofDigits 10 v := by have := qprime.two_le; omega
  have width := palindrome_width hv bound positive
  dsimp only at *
  rw [mag] at width
  have uvlen : v.length = u.length := List.length_map _
  let D := Nat.digits 10 (q-1)
  let z := (D.takeWhile (· == 0)).length
  have len : u.length = D.length+z := uvlen ▸ width
  have recover : D ++ List.replicate z 0 = v := by
    apply Nat.ofDigits_inj_of_len_eq (b:=10) (by decide)
    · simpa [D,z] using width.symm
    · intro a ha
      rcases List.mem_append.mp ha with h | h
      · exact Nat.digits_lt_base (by decide) h
      · have hh := (List.mem_replicate.mp h).2
        omega
    · exact bound
    · rw [Nat.ofDigits_append_replicate_zero, Nat.ofDigits_digits, mag]
  refine ⟨len, recover ▸ hv, ?_⟩
  change p = 10^(D.length+z)-q
  rw [← len]
  omega

lemma injective_complement : Set.InjOn tensComplement {p | IsA109862 p} := by
  intro p hp r hr eq
  exact (decode hp rfl).2.2.trans (eq ▸ (decode hr rfl).2.2.symm)

/-- 71 illustrates why the restored high zero matters. -/
lemma padded_example : IsA109862 929 ∧ tensComplement 929 = 71 ∧
    ¬ (Nat.digits 10 (71-1)).Palindrome := by
  unfold IsA109862 tensComplement
  decide +kernel

lemma cofactor_criterion {p : ℕ} (big : 1 < p) (rough : p < p.minFac^3) :
    (p / p.minFac).Prime ↔ ¬ p.Prime := by
  constructor
  · intro h hp
    rw [hp.minFac_eq, Nat.div_self hp.pos] at h
    exact Nat.not_prime_one h
  · intro hp
    let a := p.minFac
    obtain ⟨r, eq⟩ := Nat.minFac_dvd p
    change p = a*r at eq
    have apos : 0 < a := Nat.minFac_pos _
    have ar : a < p := (Nat.not_prime_iff_minFac_lt big).mp hp
    have rbig : 1 < r := by
      by_contra! h
      have small : a*r ≤ a*1 := Nat.mul_le_mul_left _ h
      omega
    have q : p / p.minFac = r := by
      change p / a = r
      conv_lhs => rw [eq]
      exact Nat.mul_div_cancel_left _ apos
    rw [q]
    by_contra bad
    have rp := Nat.minFac_prime rbig.ne'
    have div : r.minFac ∣ p := eq ▸ dvd_mul_of_dvd_right (Nat.minFac_dvd r) a
    have le : a ≤ r.minFac := Nat.minFac_le_of_dvd rp.two_le div
    have lower := (Nat.pow_le_pow_left le 2).trans (Nat.minFac_sq_le_self (by omega) bad)
    change p < a^3 at rough
    have h := Nat.mul_le_mul_left a lower
    nlinarith

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a109863.main := by
  intro many ⟨T, few⟩
  suffices source : {p : ℕ | IsA109862 p}.Infinite by
    have img := (Set.infinite_image_iff injective_complement).mpr source
    exact img.mono (by rintro q ⟨p,hp,rfl⟩; exact ⟨p,hp,rfl⟩)
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨X,large,abundance⟩ := many (max T (B+2))
  have bound := few X (by omega)
  let S := (Finset.Ico X (2*X)).filter fun p =>
    (Nat.digits 10 p).reverse = Nat.digits 10 p ∧ (tensComplement p).Prime ∧ p < p.minFac^3
  change X.sqrt.sqrt < S.card at abundance
  change 2*(S.filter fun p => (p/p.minFac).Prime).card ≤ S.card + X.sqrt.sqrt at bound
  by_contra! fail
  have all : (S.filter fun p => (p / p.minFac).Prime) = S := by
    apply Finset.filter_true_of_mem
    intro p mem
    obtain ⟨interval, pal, comp, rough⟩ := Finset.mem_filter.mp mem
    have low := (Finset.mem_Ico.mp interval).1
    apply (cofactor_criterion (by omega) rough).mpr
    intro hp
    have belongs : IsA109862 p := ⟨hp,pal,comp⟩
    have := fail p belongs
    omega
  rw [all] at bound
  omega

end OMA.R_oeis_a109863_R1
