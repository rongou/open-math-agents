import OMAReductions.R_Erdos848_erdos_848_R3_H2_R1_H2_R1
import Mathlib

/-! In case III.1, the diagonal counts have a shorter interval starting at the witness.
For large prime squares in the mixed counts, the complementary quotient is bounded
by a multiple of that same witness. The two estimates can be added before bounding
uniformly in the witness. -/

namespace OMA.Erdos848CaseIII1

open Finset

private lemma exists_prime_sq_dvd {n : ℕ} (h : ¬ Squarefree n) :
    ∃ p, p.Prime ∧ p * p ∣ n := by
  rw [Nat.squarefree_iff_prime_squarefree] at h
  push Not at h
  obtain ⟨p, hp, hd⟩ := h
  exact ⟨p, hp, hd⟩

private lemma square_dvd_modEq {a b c p : ℕ} (hp : p.Prime)
    (ha : p * p ∣ a * b + 1) (hc : p * p ∣ c * b + 1) : a ≡ c [MOD p * p] := by
  have hpb : ¬ p ∣ b := by
    intro h
    have h₁ : p ∣ a * b + 1 := (dvd_mul_right p p).trans ha
    exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_right h a)).mp h₁)
  have hcop := (Nat.Prime.coprime_iff_not_dvd hp).mpr hpb
  have hcop₂ : Nat.Coprime (p*p) b := by simpa [pow_two] using hcop.pow_left 2
  apply Nat.ModEq.cancel_right_of_coprime hcop₂
  apply Nat.ModEq.add_right_cancel' 1
  simp only [Nat.ModEq, Nat.mod_eq_zero_of_dvd ha, Nat.mod_eq_zero_of_dvd hc]

/-- A residue class has at most `⌊(U-L)/m⌋+1` representatives in `[L,U]`. -/
private lemma card_congruent {S : Finset ℕ} {L U m : ℕ} (_hm : 0 < m)
    (hI : S ⊆ Icc L U) (hS : ∀ a ∈ S, ∀ b ∈ S, a ≡ b [MOD m]) :
    S.card ≤ (U-L)/m+1 := by
  rw [← card_range ((U-L)/m+1)]
  apply card_le_card_of_injOn (fun a => (a-L)/m)
  · intro a ha
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (Nat.sub_le_sub_right (mem_Icc.mp (hI ha)).2 L)))
  · intro a ha b hb he
    have haL := (mem_Icc.mp (hI ha)).1
    have hbL := (mem_Icc.mp (hI hb)).1
    have hh := Nat.ModEq.sub haL hbL (hS a ha b hb) (Nat.ModEq.refl L)
    have h₁ := Nat.div_add_mod (a-L) m
    have h₂ := Nat.div_add_mod (b-L) m
    change (a-L)/m = (b-L)/m at he
    change (a-L)%m = (b-L)%m at hh
    rw [he, hh] at h₁
    omega

private lemma card_cover {S P : Finset ℕ} {C : ℕ → Finset ℕ} {L : Finset ℕ}
    (h : ∀ a ∈ S, (∃ p ∈ P, a ∈ C p) ∨ a ∈ L) :
    S.card ≤ (∑ p ∈ P, (C p).card) + L.card :=
  calc
    S.card ≤ (P.biUnion C ∪ L).card := card_le_card (fun a ha => by
      simpa only [mem_union, mem_biUnion] using h a ha)
    _ ≤ _ := (card_union_le _ _).trans (Nat.add_le_add_right card_biUnion_le _)

private lemma card_residues {S R : Finset ℕ} {U m : ℕ} (hm : 0 < m)
    (hI : S ⊆ Icc 1 U) (hR : ∀ a ∈ S, a % m ∈ R) :
    S.card ≤ R.card * (U/m+1) := by
  have h := card_cover (P := R) (C := fun r => S.filter (fun a => a%m=r)) (L := ∅)
    (fun a ha => Or.inl ⟨a%m, hR a ha, mem_filter.mpr ⟨ha,rfl⟩⟩)
  simp only [card_empty, add_zero] at h
  apply h.trans
  calc
    _ ≤ ∑ _ ∈ R, (U/m+1) := sum_le_sum (fun r _ => by
      apply (card_congruent (L := 1) hm (by exact fun a ha => hI (mem_filter.mp ha).1) _).trans
      · exact Nat.succ_le_succ (Nat.div_le_div_right (Nat.sub_le _ _))
      · intro a ha b hb
        exact (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
    _ = _ := by simp

private def star (a : ℕ) : Prop := a % 25 ≠ 7 ∧ a % 25 ≠ 18
private instance : DecidablePred star := fun a => inferInstanceAs (Decidable (a%25 ≠ 7 ∧ a%25 ≠ 18))

-- The elementary mod-25 and diagonal prime exclusions are from Erdos848.erdos_848.R1.H2.R1.H1.

private lemma not_25_dvd_of_isStar_7_18 {a b : ℕ}
    (ha : a % 25 = 7 ∨ a % 25 = 18) (hb : b % 25 ≠ 7 ∧ b % 25 ≠ 18) :
    ¬ 25 ∣ a * b + 1 := by
  intro h25
  have hm : (a * b + 1) % 25 = 0 := Nat.mod_eq_zero_of_dvd h25
  have h1 : ((a % 25) * (b % 25) + 1) % 25 = 0 := by
    have : (a * b) % 25 = ((a % 25) * (b % 25)) % 25 := Nat.mul_mod a b 25
    omega
  have hchk : ∀ y : Fin 25, (7 * y.val + 1) % 25 = 0 ∨ (18 * y.val + 1) % 25 = 0 →
      y.val = 7 ∨ y.val = 18 := by decide
  have hy : (7 * (b % 25) + 1) % 25 = 0 ∨ (18 * (b % 25) + 1) % 25 = 0 := by
    rcases ha with h7 | h18
    · left; rwa [h7] at h1
    · right; rwa [h18] at h1
  rcases hchk ⟨b % 25, Nat.mod_lt _ (by decide)⟩ hy with h7 | h18
  · exact hb.1 h7
  · exact hb.2 h18

private lemma diag_prime_mod4_ge13 {a p : ℕ} (hstar : a % 25 ≠ 7 ∧ a % 25 ≠ 18)
    (hp : p.Prime) (hdvd : p * p ∣ a * a + 1) : p % 4 = 1 ∧ 13 ≤ p := by
  have hp1 : p ∣ a * a + 1 := dvd_trans (dvd_mul_left p p) hdvd
  have hne2 : p ≠ 2 := by
    intro h2; subst h2
    have hmod : (a * a + 1) % 4 = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have : (a % 4) * (a % 4) % 4 = (a * a) % 4 := (Nat.mul_mod a a 4).symm
    have ha4 : a % 4 < 4 := Nat.mod_lt a (by decide)
    interval_cases (a % 4) <;> omega
  have hne5 : p ≠ 5 := by
    intro h5; subst h5
    have h25 : (a * a + 1) % 25 = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have hchk : ∀ x : Fin 25, (x.val * x.val + 1) % 25 = 0 → x.val = 7 ∨ x.val = 18 := by decide
    have hmod : ((a % 25) * (a % 25) + 1) % 25 = 0 := by
      have : (a * a) % 25 = ((a % 25) * (a % 25)) % 25 := Nat.mul_mod a a 25
      omega
    rcases hchk ⟨a % 25, Nat.mod_lt _ (by decide)⟩ hmod with h7 | h18
    · exact hstar.1 h7
    · exact hstar.2 h18
  have hmod4 : p % 4 = 1 := by
    have : Fact p.Prime := ⟨hp⟩
    have hsq : IsSquare (-1 : ZMod p) := by
      refine ⟨(a : ZMod p), ?_⟩
      have h0 : ((a * a + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hp1
      push_cast at h0
      linear_combination -h0
    have hne3 : p % 4 ≠ 3 := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp hsq
    have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hne2)
    omega
  have hge13 : 13 ≤ p := by
    by_contra hlt
    push Not at hlt
    have : p ≤ 12 := by omega
    interval_cases p <;> first | omega | exact absurd hp (by decide)
  exact ⟨hmod4, hge13⟩

private def mixRes (first : Bool) : Finset ℕ :=
  if first then {32,57,82,18,68,93} else {7,43}

private def mixClass (first : Bool) (a : ℕ) : Prop :=
  (a % 25 = 7 ∨ a % 25 = 18) ∧ (if first then a % 4 = 1 ∨ a % 2 = 0 else a % 4 = 3)

private instance (first : Bool) : DecidablePred (mixClass first) := fun a => by
  unfold mixClass
  split <;> infer_instance

private def cofactorClass (first : Bool) (d : ℕ) : Prop :=
  if first then d % 4 ≠ 0 else d % 4 = 2

private instance (first : Bool) : DecidablePred (cofactorClass first) := fun d => by
  unfold cofactorClass
  split <;> infer_instance


private lemma mix_residue {f : Bool} {a : ℕ} (ha : mixClass f a) : a % 100 ∈ mixRes f := by
  cases f <;> simp only [mixClass, mixRes, Bool.false_eq_true,
    if_false, if_true, mem_insert, mem_singleton] at ha ⊢ <;> omega

private lemma mix_remainder {f : Bool} {a b : ℕ}
    (hb : b % 4 = if f then 1 else 3) (ha : mixClass f a) : cofactorClass f (a*b+1) := by
  have he : (a*b+1)%4 = ((a%4)*(b%4)+1)%4 := by
    rw [Nat.add_mod (a*b), Nat.mul_mod a b]
    omega
  cases f <;> simp only [mixClass, cofactorClass, Bool.false_eq_true,
    if_true, if_false] at * <;> rw [hb] at he <;> omega

private def mixed (f : Bool) (N b : ℕ) : Finset ℕ :=
  (Icc 1 N).filter (fun a => mixClass f a ∧ ¬ Squarefree (a*b+1))

private def mixedPrime (f : Bool) (N b p : ℕ) : Finset ℕ :=
  (mixed f N b).filter (fun a => p*p ∣ a*b+1)

private lemma mixedPrime_card {f : Bool} {N b p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hp5 : p ≠ 5) :
    (mixedPrime f N b p).card ≤
      min ((mixRes f).card * (N/(100*(p*p))+1)) (N/(p*p)+1) := by
  have hI : mixedPrime f N b p ⊆ Icc 1 N := fun a ha => (mem_filter.mp (mem_filter.mp ha).1).1
  have hmod : ∀ a ∈ mixedPrime f N b p, ∀ c ∈ mixedPrime f N b p, a ≡ c [MOD p*p] :=
    fun _ ha _ hc => square_dvd_modEq hp (mem_filter.mp ha).2 (mem_filter.mp hc).2
  have hpp := Nat.mul_pos hp.pos hp.pos
  apply le_min
  · have hcop : Nat.Coprime 100 (p*p) := by
      have hp100 : Nat.Coprime 100 p := by
        have h₂ := (Nat.coprime_primes Nat.prime_two hp).mpr hp2.symm
        have h₅ := (Nat.coprime_primes (by decide : Nat.Prime 5) hp).mpr hp5.symm
        simpa [show 100 = 2^2*5^2 by decide] using (h₂.pow_left 2).mul_left (h₅.pow_left 2)
      exact hp100.mul_right hp100
    have h := card_cover (S := mixedPrime f N b p) (P := mixRes f)
      (C := fun r => (mixedPrime f N b p).filter (fun a => a%100=r)) (L := ∅)
      (fun a ha => Or.inl ⟨a%100, mix_residue (mem_filter.mp (mem_filter.mp ha).1).2.1,
        mem_filter.mpr ⟨ha,rfl⟩⟩)
    simp only [card_empty, add_zero] at h
    calc
      _ ≤ ∑ r ∈ mixRes f, ((mixedPrime f N b p).filter (fun a => a%100=r)).card := h
      _ ≤ ∑ _ ∈ mixRes f, (N/(100*(p*p))+1) := sum_le_sum (fun r _ => ?_)
      _ = _ := by simp
    · refine (card_congruent (Nat.mul_pos (by decide) hpp) (fun _ ha => hI (mem_filter.mp ha).1)
        (fun a ha c hc => (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
          ⟨(mem_filter.mp ha).2.trans (mem_filter.mp hc).2.symm,
            hmod a (mem_filter.mp ha).1 c (mem_filter.mp hc).1⟩)).trans ?_
      exact Nat.succ_le_succ (Nat.div_le_div_right (Nat.sub_le _ _))
  · exact (card_congruent hpp hI hmod).trans
      (Nat.succ_le_succ (Nat.div_le_div_right (Nat.sub_le _ _)))


-- The prime-power and CRT root counts are from Erdos848.erdos_848.R3.H3.R1.H1.R1.H1.

def sqrtCount (b c : ℕ) : ℕ := ((range b).filter (fun x => x * x % b = c % b)).card

private theorem sqrtCount_mul_le {b₁ b₂ : ℕ} (h : Nat.Coprime b₁ b₂) (c : ℕ) :
    sqrtCount (b₁ * b₂) c ≤ sqrtCount b₁ c * sqrtCount b₂ c := by
  unfold sqrtCount
  rw [← card_product]
  apply card_le_card_of_injOn (fun x => (x % b₁, x % b₂))
  · intro x hx
    simp only [coe_filter, Set.mem_ofPred_eq, mem_range] at hx
    have hb₁ : 0 < b₁ := Nat.pos_of_ne_zero (by rintro rfl; simp at hx)
    have hb₂ : 0 < b₂ := Nat.pos_of_ne_zero (by rintro rfl; simp at hx)
    have hmod := hx.2
    simp only [coe_product, coe_filter, Set.mem_prod, Set.mem_ofPred_eq, mem_range]
    refine ⟨⟨Nat.mod_lt _ hb₁, ?_⟩, ⟨Nat.mod_lt _ hb₂, ?_⟩⟩
    · have : x * x % b₁ = c % b₁ := by
        have := congrArg (· % b₁) hmod
        simpa [Nat.mod_mod_of_dvd _ (dvd_mul_right b₁ b₂)] using this
      rw [← Nat.mul_mod]; exact this
    · have : x * x % b₂ = c % b₂ := by
        have := congrArg (· % b₂) hmod
        simpa [Nat.mod_mod_of_dvd _ (dvd_mul_left b₂ b₁)] using this
      rw [← Nat.mul_mod]; exact this
  · intro x hx y hy hxy
    simp only [coe_filter, Set.mem_ofPred_eq, mem_range] at hx hy
    simp only [Prod.mk.injEq] at hxy
    have h1 : x ≡ y [MOD b₁] := hxy.1
    have h2 : x ≡ y [MOD b₂] := hxy.2
    have h12 : x ≡ y [MOD b₁ * b₂] := (Nat.modEq_and_modEq_iff_modEq_mul h).mp ⟨h1, h2⟩
    unfold Nat.ModEq at h12
    rwa [Nat.mod_eq_of_lt hx.1, Nat.mod_eq_of_lt hy.1] at h12

private theorem sqrtCount_oddPrimePow_le {p e c : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (hpc : ¬ p ∣ c) :
    sqrtCount (p ^ e) c ≤ 2 := by
  unfold sqrtCount
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp only [pow_zero]
    calc ((range 1).filter (fun x => x * x % 1 = c % 1)).card ≤ (range 1).card := card_filter_le _ _
      _ ≤ 2 := by simp
  set P := p ^ e with hP
  set S := (range P).filter (fun x => x * x % P = c % P)
  by_cases hS : S = ∅
  · rw [hS]; simp
  obtain ⟨x₀, hx₀⟩ := nonempty_iff_ne_empty.mpr hS
  have hPpos : 0 < P := pow_pos hp.pos e
  have hpP : p ∣ P := dvd_pow_self p he.ne'
  -- solutions are not divisible by p
  have hnd : ∀ z, z * z % P = c % P → ¬ p ∣ z := by
    intro z hz hpz
    apply hpc
    have h2 : (z * z) % P % p = c % P % p := by rw [hz]
    rw [Nat.mod_mod_of_dvd _ hpP, Nat.mod_mod_of_dvd _ hpP] at h2
    exact Nat.dvd_of_mod_eq_zero (h2 ▸ Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hpz z))
  simp only [S, mem_filter, mem_range] at hx₀
  have hx0 := hnd x₀ hx₀.2
  have key : ∀ y ∈ S, y = x₀ ∨ y = P - x₀ := by
    intro y hy
    simp only [S, mem_filter, mem_range] at hy
    -- (P : ℤ) ∣ (x₀ - y)(x₀ + y)
    have hmod : y * y ≡ x₀ * x₀ [MOD P] := by unfold Nat.ModEq; rw [hx₀.2, hy.2]
    have hdvd : (P : ℤ) ∣ ((x₀ : ℤ) - y) * ((x₀ : ℤ) + y) := by
      have := (Nat.modEq_iff_dvd.mp hmod)
      push_cast at this
      have e1 : ((x₀ : ℤ) - y) * ((x₀ : ℤ) + y) = (x₀ : ℤ) * x₀ - y * y := by ring
      rw [e1]; exact this
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    -- p cannot divide both factors
    have hnot : ¬ ((p : ℤ) ∣ (x₀ : ℤ) - y ∧ (p : ℤ) ∣ (x₀ : ℤ) + y) := by
      rintro ⟨h1, h2⟩
      have h3 : (p : ℤ) ∣ 2 * (x₀ : ℤ) := by
        have := dvd_add h1 h2; rw [show (x₀ : ℤ) - y + (x₀ + y) = 2 * x₀ by ring] at this; exact this
      rcases hpZ.dvd_or_dvd h3 with h4 | h4
      · have : p ∣ 2 := by exact_mod_cast h4
        exact hodd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
      · exact hx0 (by exact_mod_cast h4)
    have hPZ : (P : ℤ) = (p : ℤ) ^ e := by rw [hP]; norm_cast
    by_cases hu : (p : ℤ) ∣ (x₀ : ℤ) - y
    · -- then p ∤ x₀ + y, so P ∣ x₀ - y, hence y = x₀
      have hv : ¬ (p : ℤ) ∣ (x₀ : ℤ) + y := fun hv => hnot ⟨hu, hv⟩
      have hcop : IsCoprime ((p : ℤ) ^ e) ((x₀ : ℤ) + y) :=
        IsCoprime.pow_left ((Prime.coprime_iff_not_dvd hpZ).mpr hv)
      have : (P : ℤ) ∣ (x₀ : ℤ) - y := by
        rw [hPZ] at hdvd ⊢; exact hcop.dvd_of_dvd_mul_right hdvd
      left
      have hlt : |(x₀ : ℤ) - y| < (P : ℤ) := by
        rw [abs_lt]; constructor <;> omega
      have := Int.eq_zero_of_abs_lt_dvd this hlt
      omega
    · -- P ∣ x₀ + y, and 0 < x₀ + y < 2P, so y = P - x₀
      have hcop : IsCoprime ((p : ℤ) ^ e) ((x₀ : ℤ) - y) :=
        IsCoprime.pow_left ((Prime.coprime_iff_not_dvd hpZ).mpr hu)
      have h1 : (P : ℤ) ∣ (x₀ : ℤ) + y := by
        rw [hPZ] at hdvd ⊢; exact hcop.dvd_of_dvd_mul_left hdvd
      have h2 : P ∣ x₀ + y := by exact_mod_cast h1
      right
      obtain ⟨k, hk⟩ := h2
      have hx0pos : 0 < x₀ := Nat.pos_of_ne_zero (fun h => hx0 (h ▸ dvd_zero p))
      rcases k with _ | _ | k
      · omega
      · omega
      · nlinarith
  calc S.card ≤ ({x₀, P - x₀} : Finset ℕ).card := by
        apply card_le_card; intro y hy
        rcases key y hy with h | h <;> simp [h]
    _ ≤ 2 := Finset.card_le_two


private lemma sqrtCount_odd_le : ∀ b c : ℕ, ¬ 2 ∣ b → Nat.Coprime c b →
    sqrtCount b c ≤ 2 ^ b.primeFactors.card := by
  intro b
  induction b using Nat.recOnPosPrimePosCoprime with
  | zero => intro c hb; exact (hb (dvd_zero _)).elim
  | one =>
    intro c _ _
    unfold sqrtCount
    exact (card_filter_le (range 1) _).trans (by simp)
  | prime_pow p n hp hn =>
    intro c ho hc
    have hpp : p ∣ p ^ n := dvd_pow_self p hn.ne'
    have hp2 : p ≠ 2 := fun h => ho (h ▸ hpp)
    have hpc : ¬ p ∣ c := fun hd => hp.not_dvd_one (hc ▸ Nat.dvd_gcd hd hpp)
    simpa [Nat.primeFactors_prime_pow hn.ne' hp] using sqrtCount_oddPrimePow_le (e := n) hp hp2 hpc
  | coprime a b ha hb hab iha ihb =>
    intro c ho hc
    have hna : ¬ 2 ∣ a := fun h => ho (dvd_mul_of_dvd_left h b)
    have hnb : ¬ 2 ∣ b := fun h => ho (dvd_mul_of_dvd_right h a)
    rw [Nat.Coprime.primeFactors_mul hab, card_union_of_disjoint hab.disjoint_primeFactors, pow_add]
    exact (sqrtCount_mul_le hab c).trans (Nat.mul_le_mul
      (iha c hna (Nat.Coprime.coprime_mul_right_right hc)) (ihb c hnb (Nat.Coprime.coprime_mul_left_right hc)))

private def cofactorRoots (b d : ℕ) : Finset ℕ :=
  (range b).filter (fun s => s*s*d % b = 1 % b)

private lemma cofactorRoots_card (b d : ℕ) (hb : ¬ 2 ∣ b) :
    (cofactorRoots b d).card ≤ 2 ^ b.primeFactors.card := by
  by_cases hn : (cofactorRoots b d).Nonempty
  · obtain ⟨x, hx⟩ := hn
    have hxmod : x*x*d ≡ 1 [MOD b] := (mem_filter.mp hx).2
    have hcop : Nat.Coprime (x*x*d) b := by simpa [Nat.Coprime] using hxmod.gcd_eq
    refine le_trans (b := sqrtCount b (x*x)) ?_ (sqrtCount_odd_le _ _ hb hcop.coprime_mul_right)
    apply card_le_card
    intro y hy
    have hymod : y*y*d ≡ 1 [MOD b] := (mem_filter.mp hy).2
    exact mem_filter.mpr ⟨(mem_filter.mp hy).1,
      Nat.ModEq.cancel_right_of_coprime hcop.coprime_mul_left.symm (hymod.trans hxmod.symm)⟩
  · simp [not_nonempty_iff_eq_empty.mp hn]

private lemma cofactorRoots_flip {b d s : ℕ} (hb : 1 < b) (hs : s ∈ cofactorRoots b d) :
    b-s ∈ cofactorRoots b d ∧ 0 < s ∧ s < b := by
  obtain ⟨hslt, hmod⟩ := mem_filter.mp hs
  have hlt : s < b := mem_range.mp hslt
  have hpos : 0 < s := by
    by_contra! h
    have hs0 : s = 0 := by omega
    simp [hs0, Nat.mod_eq_of_lt hb] at hmod
  refine ⟨mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩, hpos, hlt⟩
  have he : (((b-s)*(b-s)*d : ℕ) : ZMod b) = ((s*s*d : ℕ) : ZMod b) := by
    push_cast [Nat.cast_sub (show s ≤ b by omega), ZMod.natCast_self]
    ring
  exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp he).trans hmod

private lemma cofactorRoots_parity_card {b d i R : ℕ} (hb : 1 < b) (hodd : b % 2 = 1)
    (hR : 2^b.primeFactors.card ≤ 2*R) :
    ((cofactorRoots b d).filter (fun s => s % 2 = i)).card ≤ R := by
  let S := cofactorRoots b d
  let T := S.filter (fun s => s % 2 = i)
  have hc : T.card ≤ (S.filter (fun s => ¬ s % 2 = i)).card := by
    apply card_le_card_of_injOn (fun s => b-s)
    · intro s hs
      have ⟨hsS, hsi⟩ := mem_filter.mp hs
      have ⟨hmem, hpos, hlt⟩ := cofactorRoots_flip hb hsS
      exact mem_filter.mpr ⟨hmem, by change (b-s)%2 ≠ i; omega⟩
    · intro x hx y hy he
      have hx' := (cofactorRoots_flip hb (mem_filter.mp hx).1).2.2
      have hy' := (cofactorRoots_flip hb (mem_filter.mp hy).1).2.2
      change b-x=b-y at he
      omega
  have he := card_filter_add_card_filter_not (s := S) (p := fun s => s % 2 = i)
  have hu := (cofactorRoots_card b d (by omega)).trans hR
  change T.card + (S.filter (fun s => ¬ s % 2 = i)).card = S.card at he
  change T.card ≤ R
  change S.card ≤ 2*R at hu
  omega

private lemma card_odd_roots {b d X R : ℕ} (hb : 1 < b) (hodd : b%2=1)
    (hR : 2^b.primeFactors.card ≤ 2*R) :
    ((Icc 1 X).filter (fun p => p%2 = 1 ∧ p%b ∈ cofactorRoots b d)).card ≤ R*(X/b+1) := by
  let S := (Icc 1 X).filter (fun p => p%2 = 1 ∧ p%b ∈ cofactorRoots b d)
  rw [show R*(X/b+1) = ∑ _ ∈ range (X/b+1), R by simp [Nat.mul_comm]]
  rw [card_eq_sum_card_fiberwise (f := fun p => p/b) (t := range (X/b+1))
    (fun p hp => mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Icc.mp (mem_filter.mp hp).1).2)) :
      (S : Set ℕ).MapsTo (fun p => p/b) (range (X/b+1)))]
  refine sum_le_sum (fun j _ => (card_le_card_of_injOn (fun p => p%b)
    (t := (cofactorRoots b d).filter (fun s => s%2 = 1-j%2)) ?_ ?_).trans
    (cofactorRoots_parity_card hb hodd hR))
  · intro p hp
    obtain ⟨hps, hj⟩ := mem_filter.mp hp
    obtain ⟨_, hpo, hr⟩ := mem_filter.mp hps
    have he := Nat.div_add_mod p b
    rw [hj] at he
    have hjm : (b*j)%2 = j%2 := by rw [Nat.mul_mod, hodd, one_mul, Nat.mod_mod]
    exact mem_filter.mpr ⟨hr, by change (p%b)%2=1-j%2; omega⟩
  · intro p hp q hq he
    have h₁ := Nat.div_add_mod p b
    have h₂ := Nat.div_add_mod q b
    change p%b=q%b at he
    rw [(mem_filter.mp hp).2, he] at h₁
    rw [(mem_filter.mp hq).2] at h₂
    omega


-- The comparison with a product of the smallest primes is from Erdos848.erdos_848.R3.H3.R1.H1.R1.H1.
/-- The product of `k` distinct permitted primes is at least the product of the first `k`. -/
private lemma min_prime_product {P : ℕ → Prop} (l : List ℕ)
    (hl : ∀ i : Fin l.length, ∀ q : Fin 24, P q → q.val < l[i.val]! → q.val ∈ l.take i.val)
    (hmax : ∀ q ∈ l, q < 24) :
    ∀ S : Finset ℕ, (∀ p ∈ S, P p) → S.card ≤ l.length →
      (l.take S.card).prod ≤ ∏ p ∈ S, p := by
  intro S
  induction S using Finset.induction_on_max with
  | empty => intro _ _; simp
  | insert a s hlt ih =>
    intro hS hc
    have hna : a ∉ s := fun ha => (lt_irrefl a) (hlt a ha)
    rw [card_insert_of_notMem hna, prod_insert hna] at *
    have hsc : s.card < l.length := by omega
    have ha : l[s.card] ≤ a := by
      by_contra! h
      have hsub : insert a s ⊆ (l.take s.card).toFinset := by
        intro q hq
        have hqa : q ≤ a := (mem_insert.mp hq).elim (fun h => h.le) (fun h => (hlt q h).le)
        have hl24 := hmax _ (List.getElem_mem hsc)
        exact List.mem_toFinset.mpr (hl ⟨s.card,hsc⟩ ⟨q,by omega⟩ (hS q hq) (by change q < l[s.card]!; rw [getElem!_pos l s.card hsc]; exact hqa.trans_lt h))
      have h₁ := card_le_card hsub
      rw [card_insert_of_notMem hna] at h₁
      have h₂ := List.toFinset_card_le (l.take s.card)
      simp only [List.length_take] at h₂
      omega
    rw [List.prod_take_succ l s.card hsc, mul_comm a]
    exact Nat.mul_le_mul (ih (fun q hq => hS q (mem_insert_of_mem hq)) hsc.le) ha

private lemma factor_bound {b : ℕ} (hb : 0 < b) (P : ℕ → Prop) (l : List ℕ)
    (hl : ∀ i : Fin l.length, ∀ q : Fin 24, P q → q.val < l[i.val]! → q.val ∈ l.take i.val)
    (hmax : ∀ q ∈ l, q < 24) (hall : ∀ q ∈ b.primeFactors, P q) (hprod : b < l.prod) :
    b.primeFactors.card < l.length := by
  by_contra! h
  obtain ⟨T, hTs, hTc⟩ := exists_subset_card_eq h
  have h₁ := min_prime_product l hl hmax T (fun q hq => hall q (hTs hq)) hTc.le
  rw [hTc, List.take_length] at h₁
  have h₂ := (prod_dvd_prod_of_subset _ _ _ hTs).trans (Nat.prod_primeFactors_dvd b)
  exact (not_le_of_gt hprod) (h₁.trans (Nat.le_of_dvd hb h₂))

private lemma factor_bounds {b : ℕ} (hb : 1 < b) (hodd : b % 2 = 1) (hU : b ≤ 6156319) :
    b.primeFactors.card ≤ 7 ∧
      (b < 4849845 → b.primeFactors.card ≤ 6) ∧
      (¬ 3 ∣ b → b.primeFactors.card ≤ 6) ∧
      (¬ 5 ∣ b → b.primeFactors.card ≤ 6) ∧
      (¬ 3 ∣ b → ¬ 5 ∣ b → b.primeFactors.card ≤ 5) := by
  have base : ∀ q ∈ b.primeFactors, q.Prime ∧ q ≠ 2 := by
    intro q hq
    have h := Nat.mem_primeFactors.mp hq
    exact ⟨h.1, by rintro rfl; exact (by omega : ¬ 2 ∣ b) h.2.1⟩
  have exclude (q p : ℕ) (hq : q ∈ b.primeFactors) (hp : ¬ p ∣ b) : q ≠ p := by
    rintro rfl
    exact hp (Nat.mem_primeFactors.mp hq).2.1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact Nat.le_of_lt_succ (factor_bound (by omega) (fun q => q.Prime ∧ q≠2)
      [3,5,7,11,13,17,19,23] (by decide) (by decide) base (by change b < 111546435; omega))
  · intro h
    exact Nat.le_of_lt_succ (factor_bound (by omega) (fun q => q.Prime ∧ q≠2)
      [3,5,7,11,13,17,19] (by decide) (by decide) base h)
  · intro h
    exact Nat.le_of_lt_succ (factor_bound (by omega) (fun q => (q.Prime ∧ q≠2) ∧ q≠3)
      [5,7,11,13,17,19,23] (by decide) (by decide)
      (fun q hq => ⟨base q hq, exclude q 3 hq h⟩) (by change b < 37182145; omega))
  · intro h
    exact Nat.le_of_lt_succ (factor_bound (by omega) (fun q => (q.Prime ∧ q≠2) ∧ q≠5)
      [3,7,11,13,17,19,23] (by decide) (by decide)
      (fun q hq => ⟨base q hq, exclude q 5 hq h⟩) (by change b < 22309287; omega))
  · intro h₃ h₅
    exact Nat.le_of_lt_succ (factor_bound (by omega) (fun q => (q.Prime ∧ q≠2) ∧ q≠3 ∧ q≠5)
      [7,11,13,17,19,23] (by decide) (by decide)
      (fun q hq => ⟨base q hq, exclude q 3 hq h₃, exclude q 5 hq h₅⟩)
      (by change b < 7436429; omega))

private def cofactorWeight (b : ℕ) : ℕ := 2 ^ (b.primeFactors.card - 1)

private def cofactorMod (t v : Bool) : ℕ := 4 * (if t then 3 else 1) * (if v then 5 else 1)

private def cofactorKeep (f t v : Bool) (d : ℕ) : Prop :=
  cofactorClass f d ∧ (t = true → d%3 = 1) ∧ (v = true → d%5 = 1 ∨ d%5 = 4)

private instance (f t v : Bool) : DecidablePred (cofactorKeep f t v) :=
  fun d => inferInstanceAs (Decidable (cofactorClass f d ∧ (t = true → d%3 = 1) ∧
    (v = true → d%5 = 1 ∨ d%5 = 4)))

private lemma cofactorMod_pos (t v : Bool) : 0 < cofactorMod t v := by cases t <;> cases v <;> decide

private lemma cofactorKeep_mod (f t v : Bool) (d : ℕ) (h : cofactorKeep f t v d) :
    cofactorKeep f t v (d % cofactorMod t v) := by
  have h₄ : 4 ∣ cofactorMod t v := by cases t <;> cases v <;> decide
  have h₃ : t = true → 3 ∣ cofactorMod t v := by cases t <;> cases v <;> decide
  have h₅ : v = true → 5 ∣ cofactorMod t v := by cases t <;> cases v <;> decide
  refine ⟨?_, fun ht => ?_, fun hv => ?_⟩
  · have hc := h.1
    cases f <;> simpa [cofactorClass, Nat.mod_mod_of_dvd _ h₄] using hc
  · simpa only [Nat.mod_mod_of_dvd _ (h₃ ht)] using h.2.1 ht
  · simpa only [Nat.mod_mod_of_dvd _ (h₅ hv)] using h.2.2 hv

/-- The moduli 3 and 5 restrict the quotient when they divide the witness. The same
prime factors increase the bound on the number of roots, so the two effects are counted together. -/
private lemma cofactor_card {f : Bool} {b M : ℕ} (hb : 1 < b) (hodd : b%2=1) (hU : b ≤ 6156319) :
    cofactorWeight b * ((Icc 1 M).filter (cofactorKeep f (decide (3∣b)) (decide (5∣b)))).card ≤
      (if f then 12 else 4)*M+384 := by
  have ⟨h₇, _, h₃, h₅, h₀⟩ := factor_bounds hb hodd hU
  let t := decide (3 ∣ b)
  let v := decide (5 ∣ b)
  let m := cofactorMod t v
  let R := (range m).filter (cofactorKeep f t v)
  have hh : ((Icc 1 M).filter (cofactorKeep f t v)).card ≤ R.card*(M/m+1) := by
    apply card_residues (cofactorMod_pos _ _) (filter_subset _ _)
    intro d hd
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (cofactorMod_pos _ _)),
      cofactorKeep_mod _ _ _ _ (mem_filter.mp hd).2⟩
  have powBound (k : ℕ) (hk : b.primeFactors.card ≤ k+1) : cofactorWeight b ≤ 2^k :=
    Nat.pow_le_pow_right (by decide) (by omega)
  apply (Nat.mul_le_mul_left _ hh).trans
  have finish (A C : ℕ) (hR : cofactorWeight b * R.card ≤ A)
      (hAm : A ≤ C*m) (hAr : A ≤ 384) : cofactorWeight b * (R.card*(M/m+1)) ≤ C*M+384 := by
    rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ hR).trans (by
      rw [Nat.mul_add, Nat.mul_one]
      have hm := Nat.div_mul_le_self M m
      have h₁ := Nat.mul_le_mul_right (M/m) hAm
      have h₂ := Nat.mul_le_mul_left C hm
      rw [Nat.mul_assoc, Nat.mul_comm m] at h₁
      exact Nat.add_le_add (h₁.trans h₂) hAr)
  by_cases ht : 3 ∣ b <;> by_cases hv : 5 ∣ b
  all_goals
    have et : t = decide (3 ∣ b) := rfl
    have ev : v = decide (5 ∣ b) := rfl
    simp only [ht, hv, decide_true, decide_false] at et ev
  · have hW : cofactorWeight b ≤ 64 := powBound 6 h₇
    cases f
    · have hcard : R.card ≤ 2 := by dsimp [R,m]; rw [et,ev]; decide
      exact finish 128 4 (Nat.mul_le_mul hW hcard)
        (by change 128 ≤ 4 * cofactorMod t v; rw [et,ev]; decide) (by decide)
    · have hcard : R.card ≤ 6 := by dsimp [R,m]; rw [et,ev]; decide
      exact finish 384 12 (Nat.mul_le_mul hW hcard)
        (by change 384 ≤ 12 * cofactorMod t v; rw [et,ev]; decide) (by decide)
  · have hW : cofactorWeight b ≤ 32 := powBound 5 (h₅ hv)
    cases f
    · have hcard : R.card ≤ 1 := by dsimp [R,m]; rw [et,ev]; decide
      exact finish 32 4 (Nat.mul_le_mul hW hcard)
        (by change 32 ≤ 4 * cofactorMod t v; rw [et,ev]; decide) (by decide)
    · have hcard : R.card ≤ 3 := by dsimp [R,m]; rw [et,ev]; decide
      exact finish 96 12 (Nat.mul_le_mul hW hcard)
        (by change 96 ≤ 12 * cofactorMod t v; rw [et,ev]; decide) (by decide)
  · have hW : cofactorWeight b ≤ 32 := powBound 5 (h₃ ht)
    cases f
    · have hcard : R.card ≤ 2 := by dsimp [R,m]; rw [et,ev]; decide
      exact finish 64 4 (Nat.mul_le_mul hW hcard)
        (by change 64 ≤ 4 * cofactorMod t v; rw [et,ev]; decide) (by decide)
    · have hcard : R.card ≤ 6 := by dsimp [R,m]; rw [et,ev]; decide
      exact finish 192 12 (Nat.mul_le_mul hW hcard)
        (by change 192 ≤ 12 * cofactorMod t v; rw [et,ev]; decide) (by decide)
  · have hW : cofactorWeight b ≤ 16 := powBound 4 (h₀ ht hv)
    cases f
    · have hcard : R.card ≤ 1 := by dsimp [R,m]; rw [et,ev]; decide
      exact finish 16 4 (Nat.mul_le_mul hW hcard)
        (by change 16 ≤ 4 * cofactorMod t v; rw [et,ev]; decide) (by decide)
    · have hcard : R.card ≤ 3 := by dsimp [R,m]; rw [et,ev]; decide
      exact finish 48 12 (Nat.mul_le_mul hW hcard)
        (by change 48 ≤ 12 * cofactorMod t v; rw [et,ev]; decide) (by decide)

private lemma odd_square_mod_four {p : ℕ} (h : p % 2 = 1) : (p*p)%4 = 1 := by
  rw [Nat.mul_mod]
  have h₄ : p%4 = 1 ∨ p%4 = 3 := by omega
  rcases h₄ with h₄ | h₄ <;> rw [h₄]

private lemma cofactor_keep {f : Bool} {a b d p : ℕ} (hp : p.Prime) (hp5 : 5 < p)
    (hb : b % 4 = if f then 1 else 3) (ha : mixClass f a) (he : p*p*d=a*b+1) :
    cofactorKeep f (decide (3∣b)) (decide (5∣b)) d := by
  have hpodd := (Nat.Prime.mod_two_eq_one_iff_ne_two hp).2 (by omega)
  have hfour : d%4 = (a*b+1)%4 := by
    rw [← he, Nat.mul_mod (p*p), odd_square_mod_four hpodd, one_mul, Nat.mod_mod]
  refine ⟨?_, fun h₃ => ?_, fun h₅ => ?_⟩
  · have hc := mix_remainder hb ha
    cases f <;> simpa [cofactorClass, hfour] using hc
  · have h₃' := of_decide_eq_true h₃
    have hp₃ : p%3 ≠ 0 := by
      intro hp0
      rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hp0) with h | h <;> omega
    have hh : ((p%3)*(p%3)*(d%3))%3=1 := by
      have h : (p*p*d)%3 = 1 := by
        rw [he, Nat.add_mod, Nat.mul_mod a b, Nat.mod_eq_zero_of_dvd h₃', mul_zero]
        decide
      have hm := ((Nat.mod_modEq p 3).mul (Nat.mod_modEq p 3)).mul (Nat.mod_modEq d 3)
      exact (show _ % 3 = (p*p*d)%3 from hm).trans h
    have hchk : ∀ x y : Fin 3, x.val ≠ 0 → (x.val*x.val*y.val)%3=1 → y.val=1 := by decide
    exact hchk ⟨_,Nat.mod_lt _ (by decide)⟩ ⟨_,Nat.mod_lt _ (by decide)⟩ hp₃ hh
  · have h₅' := of_decide_eq_true h₅
    have hp₅ : p%5 ≠ 0 := by
      intro hp0
      rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hp0) with h | h <;> omega
    have hh : ((p%5)*(p%5)*(d%5))%5=1 := by
      have h : (p*p*d)%5 = 1 := by
        rw [he, Nat.add_mod, Nat.mul_mod a b, Nat.mod_eq_zero_of_dvd h₅', mul_zero]
        decide
      have hm := ((Nat.mod_modEq p 5).mul (Nat.mod_modEq p 5)).mul (Nat.mod_modEq d 5)
      exact (show _ % 5 = (p*p*d)%5 from hm).trans h
    have hchk : ∀ x y : Fin 5, x.val ≠ 0 → (x.val*x.val*y.val)%5=1 → y.val=1 ∨ y.val=4 := by decide
    exact hchk ⟨_,Nat.mod_lt _ (by decide)⟩ ⟨_,Nat.mod_lt _ (by decide)⟩ hp₅ hh


open Real

-- The reciprocal-square-root estimate is from Erdos848.erdos_848.R3.H3.R1.H1.R1.H1.
private lemma sum_inv_sqrt_le (M : ℕ) : ∑ m ∈ Icc 1 M, (1 / √(m : ℝ)) ≤ 2 * √(M : ℝ) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hM : (0 : ℝ) ≤ M := by positivity
    have key : 1 / √((M + 1 : ℕ) : ℝ) ≤ 2 * √((M + 1 : ℕ) : ℝ) - 2 * √(M : ℝ) := by
      push_cast
      have h1 : 0 < √((M : ℝ) + 1) := Real.sqrt_pos.mpr (by linarith)
      rw [div_le_iff₀ h1]
      have hsq : √(M : ℝ) * √((M : ℝ) + 1) ≤ (M : ℝ) + 1 / 2 := by
        rw [← Real.sqrt_mul hM]
        rw [Real.sqrt_le_left (by linarith)]
        nlinarith
      have e1 : √((M : ℝ) + 1) * √((M : ℝ) + 1) = (M : ℝ) + 1 := Real.mul_self_sqrt (by linarith)
      nlinarith
    linarith

private lemma sum_sqrt_quotients (K b T : ℕ) (hb : 0 < b) (hT : 0 < T) :
    let M := K/(T*T)
    (∑ d ∈ Icc 1 M, ((Nat.sqrt (K/d) / b : ℕ) : ℝ)) ≤ 2*(K:ℝ)/(b*T) := by
  intro M
  have hM : (M : ℝ) ≤ (K:ℝ)/(T:ℝ)^2 := by
    change ((K/(T*T) : ℕ) : ℝ) ≤ _
    have hh := (Nat.cast_div_le (α := ℝ) (m := K) (n := T*T))
    simpa [pow_two] using hh
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hrootM : √(M:ℝ) ≤ √(K:ℝ) / T := by
    rw [← Real.sqrt_sq hT'.le, ← Real.sqrt_div]
    · apply Real.sqrt_le_sqrt
      simpa only [Real.sq_sqrt hT'.le, Real.sqrt_sq hT'.le] using hM
    · positivity
  have hterm (d : ℕ) (hd : d ∈ Icc 1 M) :
      (↑(Nat.sqrt (K/d) / b : ℕ) : ℝ) ≤ (√(K:ℝ)/b) * (1/√(d:ℝ)) := by
    have hbnd : (Nat.sqrt (K/d) : ℝ) ≤ √((K:ℝ)/d) :=
      Real.nat_sqrt_le_real_sqrt.trans (Real.sqrt_le_sqrt Nat.cast_div_le)
    calc
      _ ≤ (Nat.sqrt (K/d) : ℝ)/b := Nat.cast_div_le
      _ ≤ √((K:ℝ)/d)/b := div_le_div_of_nonneg_right hbnd hb'.le
      _ = _ := by
        rw [Real.sqrt_div (by positivity)]
        ring
  calc
    _ ≤ ∑ d ∈ Icc 1 M, (√(K:ℝ)/b) * (1/√(d:ℝ)) := sum_le_sum hterm
    _ ≤ (√(K:ℝ)/b) * (2 * √(M:ℝ)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_inv_sqrt_le M) (by positivity)
    _ ≤ (√(K:ℝ)/b) * (2 * (√(K:ℝ)/T)) := by gcongr
    _ = _ := by
      have hs := Real.mul_self_sqrt (show (0:ℝ) ≤ K by positivity)
      field_simp
      linarith

private noncomputable def mixedLarge (f : Bool) (N b T : ℕ) : Finset ℕ := by
  classical
  exact (mixed f N b).filter (fun a => ∃ p, p.Prime ∧ T ≤ p ∧ p*p ∣ a*b+1)

/-- Count a large square divisor by its complementary quotient and its odd root modulo `b`. -/
private lemma mixedLarge_card {f : Bool} {N b T R : ℕ}
    (hb : 1 < b) (hbU : b ≤ 6156319) (hT : 6 ≤ T)
    (hmod : b % 4 = if f then 1 else 3) (hR : cofactorWeight b ≤ R) :
    ((mixedLarge f N b T).card : ℝ) ≤
      ((if f then 12 else 4 : ℕ) : ℝ) * ((N:ℝ)*b+1)/T^2 + 384 + R*(2*((N:ℝ)+1)/T) := by
  classical
  have hodd : b % 2 = 1 := by cases f <;> simp at hmod <;> omega
  have hfpos : 0 < b.primeFactors.card := card_pos.mpr (Nat.nonempty_primeFactors.mpr hb)
  have hW : 2^b.primeFactors.card = 2*cofactorWeight b := by
    dsimp [cofactorWeight]
    rw [← pow_succ']
    congr 1
    omega
  let K := N*b+1
  let M := K/(T*T)
  let D := (Icc 1 M).filter (cofactorKeep f (decide (3∣b)) (decide (5∣b)))
  let P (d : ℕ) := (Icc 1 (Nat.sqrt (K/d))).filter (fun p => p%2 = 1 ∧ p%b ∈ cofactorRoots b d)
  have hcover : (mixedLarge f N b T).card ≤ (D.sigma P).card := by
    calc
      _ ≤ ((D.sigma P).image (fun x => (x.2*x.2*x.1-1)/b)).card := by
        apply card_le_card
        intro a ha
        obtain ⟨hm, p, hp, hpT, hd⟩ := mem_filter.mp ha
        obtain ⟨haI, haC, _⟩ := mem_filter.mp hm
        obtain ⟨d, he⟩ := hd
        have hK : a*b+1 ≤ K := Nat.add_le_add_right (Nat.mul_le_mul_right _ (mem_Icc.mp haI).2) 1
        have hd₁ : 1 ≤ d := by
          by_contra! h
          have hz : d=0 := by omega
          simp [hz] at he
        have hdM : d ≤ M := by
          apply (Nat.le_div_iff_mul_le (by positivity)).mpr
          calc
            d*(T*T) ≤ d*(p*p) := Nat.mul_le_mul_left d (Nat.mul_le_mul hpT hpT)
            _ = a*b+1 := by rw [he, mul_comm d]
            _ ≤ K := hK
        refine mem_image.mpr ⟨⟨d,p⟩, mem_sigma.mpr ⟨?_, ?_⟩, ?_⟩
        · exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hd₁,hdM⟩, cofactor_keep hp (by omega) hmod haC he.symm⟩
        · refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos, ?_⟩,
            (Nat.Prime.mod_two_eq_one_iff_ne_two hp).2 (by omega), ?_⟩
          · apply Nat.le_sqrt.mpr
            apply (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr
            simpa only [← he] using hK
          · refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
            have h₁ : p*p*d ≡ 1 [MOD b] := by
              rw [← he]
              exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left b a)).add_right 1
            exact (((Nat.mod_modEq p b).mul (Nat.mod_modEq p b)).mul_right d).trans h₁
        · simp only
          rw [← he, Nat.add_sub_cancel, Nat.mul_div_cancel _ (by omega)]
      _ ≤ _ := card_image_le
  have hcount : (D.sigma P).card ≤ cofactorWeight b * D.card +
      cofactorWeight b * ∑ d ∈ Icc 1 M, Nat.sqrt (K/d) / b := by
    rw [card_sigma]
    calc
      _ ≤ ∑ d ∈ D, cofactorWeight b * (Nat.sqrt (K/d)/b+1) :=
        sum_le_sum (fun d _ => card_odd_roots hb hodd hW.le)
      _ = cofactorWeight b * D.card + cofactorWeight b * ∑ d ∈ D, Nat.sqrt (K/d) / b := by
        simp only [Nat.mul_add, Nat.mul_one, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, Nat.cast_id]
        rw [Nat.mul_comm D.card (cofactorWeight b)]
        exact Nat.add_comm _ _
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _))) _
  have hMC := cofactor_card (f := f) (M := M) hb hodd hbU
  have hM : (M:ℝ) ≤ ((N:ℝ)*b+1)/T^2 := by
    change ((K/(T*T) : ℕ) : ℝ) ≤ _
    simpa [K, pow_two] using (Nat.cast_div_le (α := ℝ) (m := K) (n := T*T))
  have hterm := sum_sqrt_quotients K b T (by omega) (by omega)
  have hN : 2*(K:ℝ)/(b*T) ≤ 2*((N:ℝ)+1)/T := by
    have hb' : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
    have hT' : (0:ℝ) < T := by exact_mod_cast (show 0 < T by omega)
    rw [div_mul_eq_div_div]
    apply div_le_div_of_nonneg_right _ hT'.le
    apply (div_le_iff₀ (by linarith : (0:ℝ)<b)).mpr
    push_cast [K]
    nlinarith
  calc
    _ ≤ ((cofactorWeight b * D.card + cofactorWeight b * ∑ d ∈ Icc 1 M, Nat.sqrt (K/d)/b : ℕ) : ℝ) := by
      exact_mod_cast hcover.trans hcount
    _ ≤ _ := by
      push_cast only [Nat.cast_add, Nat.cast_mul, Nat.cast_sum]
      have hmain : (cofactorWeight b:ℝ)*D.card ≤ ((if f then 12 else 4 : ℕ):ℝ)*M + 384 := by
        exact_mod_cast hMC
      have hmain' := mul_le_mul_of_nonneg_left hM (show (0:ℝ) ≤ ((if f then 12 else 4 : ℕ):ℝ) by positivity)
      have hR' : (cofactorWeight b:ℝ) ≤ R := by exact_mod_cast hR
      have hrest : (cofactorWeight b:ℝ) * (∑ d ∈ Icc 1 M, ((Nat.sqrt (K/d)/b : ℕ):ℝ)) ≤
          R*(2*((N:ℝ)+1)/T) := mul_le_mul hR' (hterm.trans hN) (by positivity) (by positivity)
      rw [mul_div_assoc]
      exact add_le_add (hmain.trans (add_le_add hmain' (le_refl (384:ℝ)))) hrest

private def mixPrimes (Y : ℕ) : Finset ℕ :=
  (Nat.primesLE Y).filter (fun p => p ≠ 2 ∧ p ≠ 5)

private lemma mixed_cover {f : Bool} {N b Y : ℕ} (hstar : star b)
    (hmod : b % 4 = if f then 1 else 3) :
    (mixed f N b).card ≤ (∑ p ∈ mixPrimes Y, (mixedPrime f N b p).card) +
      (mixedLarge f N b (Y+1)).card := by
  classical
  apply card_cover
  intro a ha
  obtain ⟨_, hac, hns⟩ := mem_filter.mp ha
  obtain ⟨p,hp,hd⟩ := exists_prime_sq_dvd hns
  by_cases hY : p ≤ Y
  · have hn₂ : p ≠ 2 := by
      rintro rfl
      have h := mix_remainder hmod hac
      have hd' : (a*b+1)%4 = 0 := Nat.mod_eq_zero_of_dvd hd
      cases f <;> simp [cofactorClass, hd'] at h
    have hn₅ : p ≠ 5 := by
      rintro rfl
      exact not_25_dvd_of_isStar_7_18 hac.1 hstar hd
    exact Or.inl ⟨p, mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hY,hp⟩,hn₂,hn₅⟩,
      mem_filter.mpr ⟨ha,hd⟩⟩
  · exact Or.inr (mem_filter.mpr ⟨ha, p, hp, by omega, hd⟩)


private def diagPrimes (Y : ℕ) : Finset ℕ :=
  (Nat.primesLE Y).filter (fun p => p % 4 = 1 ∧ 13 ≤ p)

private def diagLocal (r N b : ℕ) : Finset ℕ :=
  (Icc 1 N).filter (fun x => b ≤ x ∧ x%4 = r ∧ star x ∧ ¬ Squarefree (x*x+1))

private noncomputable def diagTail (N : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 N).filter (fun x => x%2=1 ∧ star x ∧ ∃ p, p.Prime ∧ 200<p ∧ p*p ∣ x*x+1)

private lemma diagonal_root {x m : ℕ} (hm : 1 < m) (h : m ∣ x*x+1) :
    x % m ∈ cofactorRoots m (m-1) := by
  have hzero := (ZMod.natCast_eq_zero_iff (x*x+1) m).mpr h
  push_cast at hzero
  have hneg : (x:ZMod m) * x = -1 := eq_neg_of_add_eq_zero_left hzero
  have hun : (((x*x*(m-1) : ℕ)) : ZMod m) = (1:ℕ) := by
    push_cast [Nat.cast_sub (show 1 ≤ m by omega), ZMod.natCast_self]
    rw [hneg]
    ring
  have hm' := (ZMod.natCast_eq_natCast_iff _ _ _).mp hun
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by omega)),
    (((Nat.mod_modEq x m).mul (Nat.mod_modEq x m)).mul_right (m-1)).trans hm'⟩

private lemma diagLocalPrime_card {r N b p : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2) :
    ((diagLocal r N b).filter (fun x => p*p ∣ x*x+1)).card ≤ 2*((N-b)/(4*(p*p))+1) := by
  let S := (diagLocal r N b).filter (fun x => p*p ∣ x*x+1)
  let m := p*p
  let R := cofactorRoots m (m-1)
  have hm : 1 < m := by dsimp [m]; nlinarith [hp.two_le]
  have hpodd := (Nat.Prime.mod_two_eq_one_iff_ne_two hp).2 hp₂
  have hmod : m % 4 = 1 := odd_square_mod_four hpodd
  have hCard : R.card ≤ 2 := by
    have h := cofactorRoots_card m (m-1) (by omega : ¬ 2 ∣ m)
    simpa [R,m,← pow_two,Nat.primeFactors_prime_pow (by decide : (2:ℕ) ≠ 0) hp] using h
  have hcop : Nat.Coprime 4 m := by
    rw [show (4:ℕ)=2^2 by decide, show m=p^2 by simp [m,pow_two]]
    have he := (Nat.coprime_primes Nat.prime_two hp).mpr hp₂.symm
    exact (he.pow_left 2).pow_right 2
  have h : S.card ≤ ∑ t ∈ R, (S.filter (fun x => x%m=t)).card :=
    (card_le_card (show S ⊆ R.biUnion (fun t => S.filter (fun x => x%m=t)) from
      fun x hx => mem_biUnion.mpr ⟨x%m, diagonal_root hm (mem_filter.mp hx).2,
        mem_filter.mpr ⟨hx,rfl⟩⟩)).trans card_biUnion_le
  calc
    _ ≤ _ := h
    _ ≤ ∑ _ ∈ R, ((N-b)/(4*m)+1) := sum_le_sum (fun t _ => by
      apply card_congruent (Nat.mul_pos (by decide) (by omega : 0 < m))
      · intro x hx
        obtain ⟨hI,hb,hr,_,_⟩ := mem_filter.mp (mem_filter.mp (mem_filter.mp hx).1).1
        exact mem_Icc.mpr ⟨hb,(mem_Icc.mp hI).2⟩
      · intro x hx y hy
        have hx₄ := (mem_filter.mp (mem_filter.mp (mem_filter.mp hx).1).1).2.2.1
        have hy₄ := (mem_filter.mp (mem_filter.mp (mem_filter.mp hy).1).1).2.2.1
        exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
          ⟨hx₄.trans hy₄.symm, (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm⟩)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ hCard

private lemma diagTailPrime_card {N p : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2) :
    ((diagTail N).filter (fun x => p*p ∣ x*x+1)).card ≤ N/(p*p)+1 := by
  classical
  let m := p*p
  have hm : 1 < m := by dsimp [m]; nlinarith [hp.two_le]
  have hmod : m%4 = 1 := odd_square_mod_four ((Nat.Prime.mod_two_eq_one_iff_ne_two hp).2 hp₂)
  have hw : 2^m.primeFactors.card ≤ 2*1 := by
    simp [m, ← pow_two, Nat.primeFactors_prime_pow (by decide : (2:ℕ) ≠ 0) hp]
  have hh := card_odd_roots (d := m-1) (X := N) hm (by omega) hw
  rw [one_mul] at hh
  apply le_trans _ hh
  apply card_le_card
  intro x hx
  obtain ⟨ht,hp⟩ := mem_filter.mp hx
  obtain ⟨hi,ho,_,_⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨hi,ho,diagonal_root hm hp⟩

private lemma diag_local_cover {N b r : ℕ} (hr : r = 1 ∨ r = 3) :
    (diagLocal r N b).card ≤
      (∑ p ∈ diagPrimes 200, ((diagLocal r N b).filter (fun x => p*p ∣ x*x+1)).card) +
      ((diagTail N).filter (fun x => x%4=r)).card := by
  classical
  apply card_cover
  intro x hx
  obtain ⟨hi, _, hmod, hstar, hns⟩ := mem_filter.mp hx
  obtain ⟨p,hp,hd⟩ := exists_prime_sq_dvd hns
  by_cases h200 : p ≤ 200
  · have ⟨hp₄,hp₁₃⟩ := diag_prime_mod4_ge13 hstar hp hd
    exact Or.inl ⟨p, mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨h200,hp⟩,hp₄,hp₁₃⟩,
      mem_filter.mpr ⟨hx,hd⟩⟩
  · exact Or.inr (mem_filter.mpr ⟨mem_filter.mpr ⟨hi, by omega, hstar, p, hp, by omega, hd⟩, hmod⟩)

private lemma diag_tail_split (N : ℕ) :
    ((diagTail N).filter (fun x => x%4=1)).card + ((diagTail N).filter (fun x => x%4=3)).card ≤
      (diagTail N).card := by
  have hdis : Disjoint ((diagTail N).filter (fun x => x%4=1)) ((diagTail N).filter (fun x => x%4=3)) := by
    rw [disjoint_left]
    intro x h₁ h₃
    have h := (mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₃).2
    omega
  rw [← card_union_of_disjoint hdis]
  exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))

-- The elementary gap between diagonal solutions is from Erdos848.erdos_848.R3.H3.R1.H2.

private theorem diagonal_gap {d n m p q : ℕ} (pp : 2 ≤ p) (pq : p < q) (narrow : q ≤ 2*p)
    (hn : n^2+1=d*p^2) (hm : m^2+1=d*q^2) : False := by
  have dp : 0 < d := by
    cases d with
    | zero => simp at hn
    | succ d => omega
  have coord {k t : ℕ} (hk : 2 ≤ k) (eq : t^2+1=d*k^2) : k ≤ t := by
    have pd : k^2 ≤ d*k^2 := by simpa using Nat.mul_le_mul_right (k^2) dp
    have sq2 : 4 ≤ k^2 := Nat.pow_le_pow_left hk 2
    have pos : 0 < t := by
      cases t with
      | zero => simp at eq; omega
      | succ t => omega
    by_contra! h
    have sq := Nat.pow_le_pow_left (show t+1 ≤ k by omega) 2
    nlinarith only [sq,pd,eq,pos]
  have pm := coord pp hn
  have prod : (m*p)^2+ p^2 = (n*q)^2+ q^2 := by
    have a := congrArg (· * p^2) hm
    have b := congrArg (· * q^2) hn
    nlinarith only [a,b]
  have sq_lt := Nat.pow_lt_pow_left pq (by decide : 2 ≠ 0)
  have det : n*q < m*p := by
    by_contra! h
    have leq := Nat.pow_le_pow_left h 2
    omega
  have detsq := Nat.pow_le_pow_left (show n*q + 1 ≤ m*p by omega) 2
  have hmul := Nat.mul_le_mul_right q pm
  have qt := Nat.mul_le_mul_right q narrow
  nlinarith only [detsq,prod,qt,hmul]

private lemma odd_square_mod_eight {x : ℕ} (hx : x % 2 = 1) : (x*x)%8=1 := by
  have hk : ∀ a : Fin 8, a.val%2=1 → (a.val*a.val)%8=1 := by decide
  rw [Nat.mul_mod]
  exact hk ⟨x%8,Nat.mod_lt _ (by decide)⟩ (by change (x%8)%2=1; omega)

private noncomputable def diagLarge (N : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 N).filter (fun x => x%2=1 ∧ ∃ p, p.Prime ∧ N/40 < p ∧ p*p ∣ x*x+1)

set_option maxRecDepth 4096 in
/-- For an odd diagonal entry, the quotient is 2 modulo 8. The gap lemma gives
at most one entry per quotient in each of six dyadic intervals for the square divisor. -/
private lemma diagLarge_card {N : ℕ} (hN : 200 ≤ N) : (diagLarge N).card ≤ 1200 := by
  classical
  let S := diagLarge N
  let T := N/40+1
  let p (x : ℕ) := if hx : x ∈ S then ((mem_filter.mp hx).2.2).choose else 1
  let d (x : ℕ) := (x*x+1)/(p x*p x)
  have hp (x : ℕ) (hx : x ∈ S) : (p x).Prime ∧ T ≤ p x ∧ p x*p x ∣ x*x+1 := by
    simpa only [p, dif_pos hx, T, Nat.succ_le_iff] using ((mem_filter.mp hx).2.2).choose_spec
  have he (x : ℕ) (hx : x ∈ S) : x^2+1=d x*(p x)^2 := by
    simpa only [d,pow_two] using (Nat.div_mul_cancel (hp x hx).2.2).symm
  have hT : 0 < T := by dsimp [T]; omega
  have hxp (x : ℕ) (hx : x ∈ S) : p x ≤ N := by
    have hdiv := Nat.le_of_dvd (Nat.succ_pos _) (hp x hx).2.2
    have hI := (mem_Icc.mp (mem_filter.mp hx).1).2
    have hm := Nat.mul_le_mul hI hI
    by_contra! h
    have hl := Nat.mul_le_mul (show N+1≤p x by omega) (show N+1≤p x by omega)
    nlinarith
  have hquot (x : ℕ) (hx : x ∈ S) : 1 ≤ p x/T ∧ p x/T < 40 := by
    refine ⟨(Nat.le_div_iff_mul_le hT).mpr (by simpa using (hp x hx).2.1),
      (Nat.div_lt_iff_lt_mul hT).mpr ?_⟩
    have := hxp x hx
    dsimp [T]
    omega
  have hd (x : ℕ) (hx : x ∈ S) : d x < 1600 ∧ d x % 8 = 2 := by
    have hI := (mem_Icc.mp (mem_filter.mp hx).1).2
    have hxl := Nat.pow_le_pow_left hI 2
    have hTp := (hp x hx).2.1
    have hpp := (hp x hx).1
    refine ⟨?_,?_⟩
    · by_contra! h
      have hpN : N+1 ≤ 40 * p x := by dsimp [T] at hTp; omega
      have hpow := Nat.pow_le_pow_left hpN 2
      have hmul := Nat.mul_le_mul_right ((p x)^2) h
      nlinarith only [hxl,hpow,hmul,he x hx,hN]
    · have hodd := (Nat.Prime.mod_two_eq_one_iff_ne_two hpp).2 (by dsimp [T] at hTp; omega)
      have hxodd := (mem_filter.mp hx).2.1
      have he₈ := congrArg (· % 8) (he x hx)
      simpa only [pow_two, Nat.add_mod (x*x) 1 8, odd_square_mod_eight hxodd,
        Nat.mul_mod (d x) (p x*p x) 8, odd_square_mod_eight hodd, mul_one, Nat.mod_mod] using he₈.symm
  let key (x : ℕ) := (d x/8, Nat.log 2 (p x/T))
  have maps : (S : Set ℕ).MapsTo key ((range 200).product (range 6)) := by
    intro x hx
    have hd' : d x/8 ∈ range 200 := mem_range.mpr (by have := (hd x hx).1; omega)
    have hp' : Nat.log 2 (p x/T) ∈ range 6 := by
      apply mem_range.mpr
      exact (Nat.log_lt_iff_lt_pow (by decide) (by have := (hquot x hx).1; omega)).mpr
        ((hquot x hx).2.trans (by decide))
    exact Finset.mem_product.mpr ⟨hd', hp'⟩
  have inj : Set.InjOn key S := by
    intro x hx y hy hxy
    have e₁ : d x/8=d y/8 := congrArg Prod.fst hxy
    have e₂ := congrArg Prod.snd hxy
    change Nat.log 2 (p x/T)=Nat.log 2 (p y/T) at e₂
    have eD : d x=d y := by have := (hd x hx).2; have := (hd y hy).2; omega
    have interval (z : ℕ) (hz : z ∈ S) :
        2^(Nat.log 2 (p z/T))*T ≤ p z ∧ p z < 2*(2^(Nat.log 2 (p z/T))*T) := by
      have hz1 := (hquot z hz).1
      refine ⟨(Nat.le_div_iff_mul_le hT).mp (Nat.pow_log_le_self _ (by omega)), ?_⟩
      have ht := (Nat.div_lt_iff_lt_mul hT).mp (Nat.lt_pow_succ_log_self (by decide : 1<2) (p z/T))
      simpa [pow_succ, mul_assoc, mul_comm 2] using ht
    have hxint := interval x hx
    have hyint := interval y hy
    rw [← e₂] at hyint
    have hx2 := (hp x hx).1.two_le
    have hy2 := (hp y hy).1.two_le
    have hex := he x hx
    have hey := he y hy
    rw [eD] at hex
    rcases lt_trichotomy (p x) (p y) with h | h | h
    · exact (diagonal_gap hx2 h (by omega) hex hey).elim
    · rw [h] at hex
      exact (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp (by omega)
    · exact (diagonal_gap hy2 h (by omega) hey hex).elim
  simpa using card_le_card_of_injOn key maps inj

private lemma diag_tail_cover {N U : ℕ} (hNU : N ≤ U) :
    (diagTail N).card ≤
      (∑ p ∈ (diagPrimes (U/40)).filter (fun p => 200<p),
        ((diagTail N).filter (fun x => p*p ∣ x*x+1)).card) + (diagLarge N).card := by
  classical
  apply card_cover
  intro x hx
  obtain ⟨hI,hodd,hstar,p,hp,h200,hd⟩ := mem_filter.mp hx
  by_cases hcut : p ≤ U/40
  · have ⟨hp₄,hp₁₃⟩ := diag_prime_mod4_ge13 hstar hp hd
    exact Or.inl ⟨p,mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hcut,hp⟩, hp₄,hp₁₃⟩,h200⟩,
      mem_filter.mpr ⟨hx,hd⟩⟩
  · have := Nat.div_le_div_right (c := 40) hNU
    exact Or.inr (mem_filter.mpr ⟨hI,hodd,p,hp,by omega,hd⟩)


-- The bit sieve and population count are from Erdos848.erdos_848.R3.H3.R1.H1.R1.H1.
namespace Sieve

-- Repeat a bit at multiples of p, using binary doubling.
def rep (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => let x := rep p k; x ||| (x <<< (p*2^k))
lemma rep_sound {p k i : ℕ} (h : (rep p k).testBit i = true) : p ∣ i := by
  induction k generalizing i with
  | zero => cases i with
    | zero => exact dvd_zero _
    | succ i => simp [rep, Nat.testBit_add_one] at h
  | succ k ih =>
    simp only [rep, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨h1,h2⟩
    · exact ih h
    · have := dvd_add (dvd_mul_right p (2^k)) (ih h2)
      rwa [Nat.add_sub_of_le h1] at this

def bad (w p : ℕ) := rep p ((w / p).log2 + 1) <<< (2*p)
lemma bad_false (w p n : ℕ) (hp : 2 ≤ p) (hn : n.Prime) : (bad w p).testBit n = false := by
  simp only [bad, Nat.testBit_shiftLeft, Bool.and_eq_false_imp, decide_eq_true_eq]
  intro h1
  apply Bool.eq_false_iff.mpr
  intro h2
  have hd := dvd_add (dvd_mul_left p 2) (rep_sound h2)
  rw [Nat.add_sub_of_le h1] at hd
  rcases (Nat.dvd_prime hn).mp hd with h | h <;> omega

def cover (w : ℕ) : List ℕ → ℕ
  | [] => 0
  | p::ps => bad w p ||| cover w ps
lemma cover_false {w n : ℕ} {ps : List ℕ} (h : ∀ p ∈ ps, 2 ≤ p) (hn : n.Prime) :
    (cover w ps).testBit n = false := by
  induction ps with
  | nil => simp [cover]
  | cons p ps ih => simp [cover, bad_false w p n (h p (by simp)) hn, ih (fun q hq => h q (by simp [hq]))]

def mask (w : ℕ) (ps : List ℕ) (u : Bool) :=
  let b := cover w ps ||| (if u then rep 4 (w.log2+1) <<< 3 else 0)
  (2^w-1) ^^^ (b % (2^w))
lemma mask_true {w n : ℕ} {ps : List ℕ} {u : Bool} (hp : ∀ p ∈ ps, 2 ≤ p) (hn : n.Prime)
    (hw : n < w) (hu : u = true → n%4 = 1) : (mask w ps u).testBit n = true := by
  have h : (if u then rep 4 (w.log2+1) <<< 3 else 0).testBit n = false := by
    cases u with
    | false => simp
    | true =>
      simp only [↓reduceIte, Nat.testBit_shiftLeft, Bool.and_eq_false_imp, decide_eq_true_eq]
      intro hn3
      apply Bool.eq_false_iff.mpr
      intro ht
      have := rep_sound ht
      have := hu rfl
      omega
  simp [mask, Nat.testBit_mod_two_pow, hw, cover_false hp hn, h]

-- SWAR popcount (log-depth, kernel friendly)
def fsum (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | K+1, y => y % 2^b + fsum b K (y / 2^b)
def msk (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | K+1 => 2^(2*b) * msk b K + (2^b - 1)
def mskD (b : ℕ) : ℕ → ℕ
  | 0 => 2^b - 1
  | n+1 => let m := mskD b n; m ||| (m <<< (2*b*2^n))
def stp (m b y : ℕ) : ℕ := (y &&& m) + ((y >>> b) &&& m)
def go : ℕ → ℕ → ℕ → ℕ
  | 0, b, y => y % 2^b
  | n+1, b, y => go n (2*b) (stp (mskD b n) b y)

lemma and_split (y c m s : ℕ) (hc : c < 2^s) :
    y &&& (2^s * m + c) = 2^s * ((y >>> s) &&& m) + (y &&& c) := by
  apply Nat.eq_of_testBit_eq; intro j
  have h1 : y &&& c < 2^s := Nat.and_lt_two_pow _ hc
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ hc, Nat.testBit_two_pow_mul_add _ h1]
  split_ifs with hj
  · simp
  · simp [Nat.testBit_shiftRight]; congr 2; omega

lemma msk_lt (b K : ℕ) : msk b K < 2^(2*b*K) := by
  induction K with
  | zero => simp [msk]
  | succ K ih =>
    simp only [msk]
    have : 2^b - 1 < 2^(2*b) := lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos _) one_pos) (Nat.pow_le_pow_right (by norm_num) (by omega))
    calc 2^(2*b) * msk b K + (2^b - 1) < 2^(2*b) * msk b K + 2^(2*b) := by omega
      _ = 2^(2*b) * (msk b K + 1) := by ring
      _ ≤ 2^(2*b) * 2^(2*b*K) := Nat.mul_le_mul_left _ ih
      _ = 2^(2*b*(K+1)) := by rw [← pow_add]; ring_nf

lemma msk_add (b K L : ℕ) : msk b (L + K) = 2^(2*b*K) * msk b L + msk b K := by
  induction K with
  | zero => simp [msk]
  | succ K ih =>
    rw [← add_assoc, msk, ih, msk]
    rw [show 2*b*(K+1) = 2*b + 2*b*K by ring, pow_add]; ring

lemma mskD_eq (b n : ℕ) : mskD b n = msk b (2^n) := by
  induction n with
  | zero => simp [mskD, msk]
  | succ n ih =>
    simp only [mskD, ih]
    rw [pow_succ, mul_two, msk_add, Nat.shiftLeft_eq, mul_comm (msk b (2^n)), Nat.or_comm]
    exact (Nat.two_pow_add_eq_or_of_lt (msk_lt b _) _).symm

lemma stp_msk (b K y : ℕ) (hb : 1 ≤ b) :
    stp (msk b (K+1)) b y = 2^(2*b) * stp (msk b K) b (y / 2^(2*b)) + (y % 2^b + (y / 2^b) % 2^b) := by
  have hc : 2^b - 1 < 2^(2*b) := lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos _) one_pos) (Nat.pow_le_pow_right (by norm_num) (by omega))
  simp only [stp, msk, and_split _ _ _ _ hc, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  rw [Nat.div_div_eq_div_mul, ← pow_add, show b + 2*b = 2*b + b by ring, pow_add, ← Nat.div_div_eq_div_mul]
  ring

lemma fsum_stp (b K y : ℕ) (hb : 1 ≤ b) : fsum (2*b) K (stp (msk b K) b y) = fsum b (2*K) y := by
  induction K generalizing y with
  | zero => simp [fsum]
  | succ K ih =>
    rw [stp_msk b K y hb, show 2*(K+1) = (2*K+1)+1 by ring, fsum, fsum, fsum]
    have hlt : y % 2^b + (y / 2^b) % 2^b < 2^(2*b) := by
      have := Nat.mod_lt y (Nat.two_pow_pos b); have := Nat.mod_lt (y / 2^b) (Nat.two_pow_pos b)
      have : 2^b + 2^b ≤ 2^(2*b) := by
        rw [← two_mul, ← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hlt, add_zero, ih,
      Nat.div_div_eq_div_mul, ← pow_add, show b + b = 2*b by ring]
    ring

lemma go_eq (n b y : ℕ) (hb : 1 ≤ b) : go n b y = fsum b (2^n) y := by
  induction n generalizing b y with
  | zero => simp [go, fsum]
  | succ n ih =>
    rw [go, ih _ _ (by omega), mskD_eq, fsum_stp b _ y hb, pow_succ]; ring_nf

lemma fsum_one (K y : ℕ) : fsum 1 K y = Nat.count (fun i => y.testBit i = true) K := by
  induction K generalizing y with
  | zero => simp [fsum]
  | succ K ih =>
    rw [fsum, ih, Nat.count_succ']
    simp only [Nat.testBit_zero, decide_eq_true_eq, pow_one, ← Nat.testBit_div_two]
    split_ifs <;> omega

def popc (n y : ℕ) : ℕ := go n 1 y
lemma popc_eq (n y : ℕ) : popc n y = Nat.count (fun i => y.testBit i = true) (2^n) := by
  rw [popc, go_eq n 1 y le_rfl, fsum_one]

private def divisors : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,
  83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,
  211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317]

private def upper (u : Bool) (Y : ℕ) : ℕ := popc 18 (mask (Y+1) divisors u)

private lemma card_upper {u : Bool} {Y : ℕ} (hY : Y < 262144) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p ≤ Y ∧ p.Prime ∧ (u = true → p%4=1)) : S.card ≤ upper u Y := by
  rw [upper, popc_eq, Nat.count_eq_card_filter_range]
  apply card_le_card
  intro p hp
  obtain ⟨hl, hprime, hu⟩ := hS p hp
  have hd : ∀ q ∈ divisors, 2 ≤ q := by decide
  exact mem_filter.mpr ⟨mem_range.mpr (by norm_num; omega), mask_true hd hprime (by omega) hu⟩

end Sieve

private def trial : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47]

private def candidate (p : ℕ) : Bool :=
  decide (2 ≤ p) && trial.all (fun q => p == q || p % q != 0)

private lemma prime_candidate {p : ℕ} (hp : p.Prime) : candidate p = true := by
  simp only [candidate, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨hp.two_le, List.all_eq_true.mpr (fun q hq => ?_)⟩
  have h2 : ∀ q ∈ trial, 2 ≤ q := by decide
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
  by_cases hd : p % q = 0
  · rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hd) with he | he
    · have := h2 q hq; omega
    · exact Or.inl he.symm
  · exact Or.inr hd

private def acc (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => acc g n + g n

private lemma acc_eq (g : ℕ → ℕ) (n : ℕ) : acc g n = ∑ p ∈ range n, g p := by
  induction n with
  | zero => rfl
  | succ n ih => rw [acc, ih, sum_range_succ]

private def mass (keep : ℕ → Bool) (g : ℕ → ℕ) (B : ℕ) : ℕ :=
  acc (fun p => if candidate p && keep p then g p else 0) (B+1)

private lemma mass_le {S : Finset ℕ} {keep : ℕ → Bool} {g : ℕ → ℕ} {B : ℕ}
    (hS : ∀ p ∈ S, p ≤ B ∧ p.Prime ∧ keep p = true) :
    ∑ p ∈ S, g p ≤ mass keep g B := by
  rw [mass, acc_eq]
  calc
    _ = ∑ p ∈ S, if candidate p && keep p then g p else 0 := by
      apply sum_congr rfl
      intro p hp
      have ⟨_, hpr, hk⟩ := hS p hp
      simp [prime_candidate hpr, hk]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun p hp => mem_range.mpr (by have := (hS p hp).1; omega))
      (fun _ _ _ => Nat.zero_le _)

private def weight (p : ℕ) : ℕ := 10000000000/(p*p)+1

private lemma inv_sq_weight {p : ℕ} (hp : 0 < p) :
    1/(p:ℝ)^2 ≤ (weight p:ℝ)/10000000000 := by
  have h : 10000000000 ≤ weight p * (p*p) := by
    have hl := Nat.lt_div_mul_add (a := 10000000000) (b := p*p) (by positivity)
    simpa [weight, Nat.add_mul] using hl.le
  have h' : (10000000000:ℝ) ≤ (weight p:ℝ) * (p:ℝ)^2 := by
    exact_mod_cast (show 10000000000 ≤ weight p * p^2 by simpa [pow_two] using h)
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

private lemma reciprocal_mass {S : Finset ℕ} {keep : ℕ → Bool} {B C : ℕ}
    (hS : ∀ p ∈ S, p ≤ B ∧ p.Prime ∧ keep p = true) (hC : mass keep weight B ≤ C) :
    ∑ p ∈ S, 1/(p:ℝ)^2 ≤ (C:ℝ)/10000000000 := by
  calc
    _ ≤ ∑ p ∈ S, (weight p:ℝ)/10000000000 := sum_le_sum (fun p hp => inv_sq_weight (hS p hp).2.1.pos)
    _ = ((∑ p ∈ S, weight p : ℕ):ℝ)/10000000000 := by rw [Nat.cast_sum, sum_div]
    _ ≤ _ := by gcongr; exact_mod_cast (mass_le hS).trans hC

private def mixKeep (p : ℕ) : Bool := decide (p≠2 ∧ p≠5)
private def diagKeep (p : ℕ) : Bool := decide (p%4=1 ∧ 13≤p)
private def past200 (keep : ℕ → Bool) (p : ℕ) : Bool := decide (200<p) && keep p

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma mix_small_cert : mass mixKeep weight 200 ≤ 1615100000 ∧ mass mixKeep (fun _ => 1) 200 ≤ 44 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma mix_middle_cert : mass (past200 mixKeep) weight 2500 ≤ 7100000 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma diag_small_cert : mass diagKeep weight 200 ≤ 135000000 ∧ mass diagKeep (fun _ => 1) 200 ≤ 20 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma diag_middle_cert : mass (past200 diagKeep) weight 2500 ≤ 3400000 := by
  decide +kernel


private lemma mix_spec {Y p : ℕ} (hp : p ∈ mixPrimes Y) :
    p ≤ Y ∧ p.Prime ∧ p ≠ 2 ∧ p ≠ 5 := by
  obtain ⟨h, h₂, h₅⟩ := mem_filter.mp hp
  exact ⟨(Nat.mem_primesLE.mp h).1,(Nat.mem_primesLE.mp h).2,h₂,h₅⟩

private lemma diag_spec {Y p : ℕ} (hp : p ∈ diagPrimes Y) :
    p ≤ Y ∧ p.Prime ∧ p%4=1 ∧ 13≤p := by
  obtain ⟨h, h₄, h₁₃⟩ := mem_filter.mp hp
  exact ⟨(Nat.mem_primesLE.mp h).1,(Nat.mem_primesLE.mp h).2,h₄,h₁₃⟩

private lemma cast_div_sq (N k : ℕ) {p : ℕ} :
    ((N/(k*(p*p)) : ℕ):ℝ) ≤ ((N:ℝ)/k)*(1/(p:ℝ)^2) := by
  have h := (Nat.cast_div_le (α := ℝ) (m := N) (n := k*(p*p)))
  push_cast at h
  exact h.trans_eq (by ring)

private lemma mix_sum_bound {f : Bool} {N b Y : ℕ} (hN : N ≤ 6156319) (hY : Y < 262144) :
    ((∑ p ∈ mixPrimes Y, (mixedPrime f N b p).card : ℕ) : ℝ) ≤
      (mixRes f).card * ((16151/10000000 : ℝ)*N+44) + (71/100000 : ℝ)*N + Sieve.upper false Y := by
  let S := mixPrimes Y
  let A := S.filter (fun p => p≤200)
  let B := S.filter (fun p => 200<p ∧ p≤2500)
  let t : ℝ := (mixRes f).card
  let u (p : ℕ) := t * ((N:ℝ)/100*(1/(p:ℝ)^2)+1)
  let v (p : ℕ) := (N:ℝ)*(1/(p:ℝ)^2)
  have hA (p : ℕ) (hp : p ∈ A) : p ≤ 200 ∧ p.Prime ∧ mixKeep p = true := by
    obtain ⟨h, h₂, h₅⟩ := (mix_spec (mem_filter.mp hp).1).2
    exact ⟨(mem_filter.mp hp).2,h,by simp [mixKeep,h₂,h₅]⟩
  have hB (p : ℕ) (hp : p ∈ B) : p ≤ 2500 ∧ p.Prime ∧ past200 mixKeep p = true := by
    obtain ⟨h, h₂, h₅⟩ := (mix_spec (mem_filter.mp hp).1).2
    obtain ⟨hlo,hhi⟩ := (mem_filter.mp hp).2
    exact ⟨hhi,h,by simp [past200,mixKeep,hlo,h₂,h₅]⟩
  have hsa := reciprocal_mass hA mix_small_cert.1
  have hsb := reciprocal_mass hB mix_middle_cert
  have hca : A.card ≤ 44 := by simpa using (mass_le hA (g := fun _ => 1)).trans mix_small_cert.2
  have hca' : (A.card:ℝ) ≤ 44 := by exact_mod_cast hca
  have hpi : (S.card:ℝ) ≤ Sieve.upper false Y := by
    exact_mod_cast Sieve.card_upper hY (S := S) (fun p hp =>
      ⟨(mix_spec hp).1,(mix_spec hp).2.1,by simp⟩)
  have hsumu : ∑ p ∈ A, u p ≤ t*((16151/10000000 : ℝ)*N+44) := by
    dsimp [u]
    rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have ht := mul_le_mul_of_nonneg_left hsa (show (0:ℝ) ≤ N/100 by positivity)
    linarith
  have hsumv : ∑ p ∈ B,v p ≤ (71/100000:ℝ)*N := by
    dsimp [v]
    rw [← mul_sum]
    have ht := mul_le_mul_of_nonneg_left hsb (show (0:ℝ) ≤ N by positivity)
    linarith
  have hpoint (p : ℕ) (hp : p ∈ S) :
      ((mixedPrime f N b p).card:ℝ) ≤ (1 : ℝ) + (if p≤200 then u p else 0) +
        (if 200<p ∧ p≤2500 then v p else 0) := by
    obtain ⟨_,hpr,h₂,h₅⟩ := mix_spec hp
    have hbnd := mixedPrime_card (f := f) (N := N) (b := b) hpr h₂ h₅
    by_cases h : p≤200
    · have hsmall : ((mixedPrime f N b p).card:ℝ) ≤ t*((↑(N/(100*(p*p)) : ℕ):ℝ)+1) := by
        dsimp [t]
        exact_mod_cast hbnd.trans (min_le_left _ _)
      have ht := mul_le_mul_of_nonneg_left (add_le_add_right (cast_div_sq N 100 (p := p)) 1)
        (show 0≤t by positivity)
      have h' : ¬(200<p ∧ p≤2500) := by omega
      rw [if_pos h, if_neg h', add_zero]
      dsimp [u]
      linarith
    · by_cases h' : p≤2500
      · have hbnd' : ((mixedPrime f N b p).card:ℝ) ≤ (↑(N/(p*p) : ℕ):ℝ)+1 := by
          exact_mod_cast hbnd.trans (min_le_right _ _)
        have ht := cast_div_sq N 1 (p := p)
        simp only [one_mul, Nat.cast_one, div_one] at ht
        rw [if_neg h, if_pos (show 200<p ∧ p≤2500 by omega), add_zero]
        dsimp [v]
        linarith
      · have hpbig : N < p*p := by
          have hh := Nat.mul_le_mul (show 2501 ≤ p by omega) (show 2501 ≤ p by omega)
          omega
        rw [Nat.div_eq_of_lt hpbig] at hbnd
        rw [if_neg h, if_neg (by omega : ¬(200<p ∧ p≤2500)), add_zero, add_zero]
        exact_mod_cast hbnd.trans (min_le_right _ _)
  calc
    _ = ∑ p ∈ S, ((mixedPrime f N b p).card:ℝ) := Nat.cast_sum ..
    _ ≤ ∑ p ∈ S, ((1 : ℝ) + (if p≤200 then u p else 0) +
        (if 200<p ∧ p≤2500 then v p else 0)) := sum_le_sum hpoint
    _ = (S.card:ℝ) + (∑ p ∈ A,u p) + (∑ p ∈ B,v p) := by
      simp only [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, A, B]
    _ ≤ _ := by dsimp [t] at hsumu; linarith

private lemma diag_local_sum_bound {N b r : ℕ} (hbN : b≤N) :
    ((∑ p ∈ diagPrimes 200, ((diagLocal r N b).filter (fun x => p*p ∣ x*x+1)).card : ℕ):ℝ) ≤
      (27/4000:ℝ)*((N:ℝ)-b) + 40 := by
  let S := diagPrimes 200
  have hS (p : ℕ) (hp : p ∈ S) : p ≤ 200 ∧ p.Prime ∧ diagKeep p = true := by
    obtain ⟨hl, hpr, h₄, h₁₃⟩ := diag_spec hp
    exact ⟨hl,hpr,by simp [diagKeep,h₄,h₁₃]⟩
  have hrec := reciprocal_mass hS diag_small_cert.1
  have hc : S.card ≤ 20 := by simpa using (mass_le hS (g := fun _ => 1)).trans diag_small_cert.2
  have hc' : (S.card:ℝ) ≤ 20 := by exact_mod_cast hc
  have hprod := mul_le_mul_of_nonneg_left hrec (show (0:ℝ) ≤ (↑(N-b):ℝ)/2 by positivity)
  have hterm (p : ℕ) (hp : p ∈ S) :
      (((diagLocal r N b).filter (fun x => p*p ∣ x*x+1)).card : ℝ) ≤
        ((↑(N-b):ℝ)/2)*(1/(p:ℝ)^2)+2 := by
    obtain ⟨_, hpr, _, h₁₃⟩ := diag_spec hp
    have h₁ := cast_div_sq (N-b) 4 (p := p)
    have h₂ : (((diagLocal r N b).filter (fun x => p*p ∣ x*x+1)).card : ℝ) ≤
        2*((↑((N-b)/(4*(p*p)) : ℕ):ℝ)+1) := by
      exact_mod_cast diagLocalPrime_card (r := r) (N := N) (b := b) hpr (by omega)
    linarith
  calc
    _ = ∑ p ∈ S, (((diagLocal r N b).filter (fun x => p*p ∣ x*x+1)).card : ℝ) := Nat.cast_sum ..
    _ ≤ ∑ p ∈ S, (((↑(N-b):ℝ)/2)*(1/(p:ℝ)^2)+2) := sum_le_sum hterm
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      rw [Nat.cast_sub hbN] at hprod ⊢
      linarith

private lemma diag_tail_bound {N U : ℕ} (hN : 200≤N) (hNU : N≤U) (hU : U≤6156319)
    (hcut : U/40 < 262144) :
    ((diagTail N).card:ℝ) ≤ (34/100000:ℝ)*N + Sieve.upper true (U/40) + 1200 := by
  let S := (diagPrimes (U/40)).filter (fun p => 200<p)
  let B := S.filter (fun p => p≤2500)
  have hB (p : ℕ) (hp : p ∈ B) : p ≤ 2500 ∧ p.Prime ∧ past200 diagKeep p = true := by
    obtain ⟨hs,hp2500⟩ := mem_filter.mp hp
    obtain ⟨h, hp200⟩ := mem_filter.mp hs
    obtain ⟨_, hpr, h₄,h₁₃⟩ := diag_spec h
    exact ⟨hp2500,hpr,by simp [past200,diagKeep,hp200,h₄,h₁₃]⟩
  have hpi : (S.card:ℝ) ≤ Sieve.upper true (U/40) := by
    exact_mod_cast Sieve.card_upper hcut (S := S) (fun p hp => by
      obtain ⟨hl,hpr,h₄,_⟩ := diag_spec (mem_filter.mp hp).1
      exact ⟨hl,hpr,fun _ => h₄⟩)
  have hrec := reciprocal_mass hB diag_middle_cert
  have hc := mul_le_mul_of_nonneg_left hrec (show (0:ℝ) ≤ N by positivity)
  have hterm (p : ℕ) (hp : p ∈ S) : (((diagTail N).filter (fun x => p*p ∣ x*x+1)).card:ℝ) ≤
      (1:ℝ)+(if p≤2500 then (N:ℝ)*(1/(p:ℝ)^2) else 0) := by
    obtain ⟨_,hpr,_,h₁₃⟩ := diag_spec (mem_filter.mp hp).1
    have hd := diagTailPrime_card (N := N) hpr (by omega)
    by_cases hb : p≤2500
    · have hd' : (((diagTail N).filter (fun x => p*p ∣ x*x+1)).card:ℝ) ≤
          ((↑(N/(p*p) : ℕ)):ℝ)+1 := by exact_mod_cast hd
      have he := cast_div_sq N 1 (p := p)
      simp only [one_mul, Nat.cast_one, div_one] at he
      rw [if_pos hb]
      linarith
    · have hpbig : N < p*p := by
        have hh := Nat.mul_le_mul (show 2501 ≤ p by omega) (show 2501 ≤ p by omega)
        omega
      rw [Nat.div_eq_of_lt hpbig] at hd
      rw [if_neg hb, add_zero]
      exact_mod_cast hd
  have hS : ((∑ p ∈ S, ((diagTail N).filter (fun x => p*p ∣ x*x+1)).card : ℕ):ℝ) ≤
      (34/100000:ℝ)*N + Sieve.upper true (U/40) := by
    calc
      _ = ∑ p ∈ S, (((diagTail N).filter (fun x => p*p ∣ x*x+1)).card:ℝ) := Nat.cast_sum ..
      _ ≤ ∑ p ∈ S, ((1:ℝ)+(if p≤2500 then (N:ℝ)*(1/(p:ℝ)^2) else 0)) := sum_le_sum hterm
      _ ≤ _ := by
        simp only [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, ← mul_sum]
        change (S.card:ℝ) + (N:ℝ)*(∑ p ∈ B, 1/(p:ℝ)^2) ≤ _
        linarith
  have h := (diag_tail_cover hNU).trans (Nat.add_le_add_left (diagLarge_card hN) _)
  have h' : ((diagTail N).card:ℝ) ≤ ((∑ p ∈ S, ((diagTail N).filter (fun x => p*p ∣ x*x+1)).card : ℕ):ℝ) + 1200 := by
    exact_mod_cast h
  linarith


private def rootBudget (U : ℕ) : ℕ := if U < 4849845 then 32 else 64
private def roundError (U Y : ℕ) : ℕ := 2 * rootBudget U * (U+1)/(Y+1)+1

private lemma rootBudget_le {b U : ℕ} (hb : 1 < b) (hodd : b % 2 = 1)
    (hbU : b≤U) (hU : U≤6156319) : cofactorWeight b ≤ rootBudget U := by
  obtain ⟨h₇, h₆, _, _, _⟩ := factor_bounds hb hodd (hbU.trans hU)
  unfold rootBudget cofactorWeight
  split_ifs with h
  · have hh := h₆ (by omega)
    exact Nat.pow_le_pow_right (by decide) (show b.primeFactors.card-1≤5 by omega)
  · exact Nat.pow_le_pow_right (by decide) (show b.primeFactors.card-1≤6 by omega)

private lemma round_error_bound {N U Y : ℕ} (hNU : N≤U) :
    (rootBudget U:ℝ)*(2*((N:ℝ)+1)/(↑Y+1)) ≤ roundError U Y := by
  have hNU' : (N:ℝ)≤U := by exact_mod_cast hNU
  let n := 2 * rootBudget U * (U+1)
  let t := Y+1
  have hn : n ≤ roundError U Y * t := by
    change n ≤ (n/t+1)*t
    rw [add_mul, one_mul]
    exact (Nat.lt_div_mul_add (a := n) (by positivity : 0<t)).le
  have hn' : (2*(rootBudget U:ℝ)*((U:ℝ)+1)) ≤ (roundError U Y:ℝ)*(↑Y+1) := by
    exact_mod_cast hn
  have hy : (0:ℝ)<(↑Y+1) := by positivity
  rw [← mul_div_assoc, div_le_iff₀ hy]
  calc
    _ = (2*(rootBudget U:ℝ))*((N:ℝ)+1) := by ring
    _ ≤ 2*(rootBudget U:ℝ)*((U:ℝ)+1) :=
      mul_le_mul_of_nonneg_left (add_le_add hNU' (le_refl (1:ℝ))) (by positivity)
    _ ≤ _ := hn'

private lemma witness_bound {f : Bool} {N U b Y : ℕ} (hb : 1<b) (hbN : b≤N) (hs : star b)
    (hmod : b%4 = if f then 1 else 3) (hNU : N≤U) (hU : U≤6156319)
    (hYlo : 5≤Y) (hYhi : Y<262144)
    (hY : 4000*(if f then 12 else 4 : ℕ)*U ≤ 27*(Y+1)^2) :
    ((mixed f N b).card:ℝ) + (diagLocal (if f then 1 else 3) N b).card ≤
      (mixRes f).card*((16151/10000000:ℝ)*N+44) + (71/100000:ℝ)*N +
      (27/4000:ℝ)*N + Sieve.upper false Y + 425 + roundError U Y +
      ((diagTail N).filter (fun x => x%4=(if f then 1 else 3))).card := by
  let T := Y+1
  let c : ℝ := ((if f then 12 else 4 : ℕ):ℝ)
  have hodd : b%2=1 := by cases f <;> simp at hmod <;> omega
  have hR := rootBudget_le hb hodd (hbN.trans hNU) hU
  have hbig := mixedLarge_card (f := f) (N := N) (T := T) hb (hbN.trans (hNU.trans hU)) (by dsimp [T]; omega) hmod hR
  have hmid := mix_sum_bound (f := f) (b := b) (hNU.trans hU) hYhi
  have hcov : ((mixed f N b).card:ℝ) ≤
      ((∑ p ∈ mixPrimes Y, (mixedPrime f N b p).card : ℕ):ℝ) + (mixedLarge f N b T).card := by
    exact_mod_cast mixed_cover (Y := Y) hs hmod
  have hcovD : ((diagLocal (if f then 1 else 3) N b).card:ℝ) ≤
      ((∑ p ∈ diagPrimes 200, ((diagLocal (if f then 1 else 3) N b).filter
        (fun x => p*p ∣ x*x+1)).card : ℕ):ℝ) +
      ((diagTail N).filter (fun x => x%4=(if f then 1 else 3))).card := by
    exact_mod_cast (diag_local_cover (b := b) (N := N) (r := if f then 1 else 3)
      (by cases f <;> simp))
  have hd := diag_local_sum_bound (r := if f then 1 else 3) hbN
  have hY' : (4000:ℝ)*c*U ≤ 27*(T:ℝ)^2 := by
    dsimp [T,c]
    exact_mod_cast hY
  have hT : (0:ℝ) < (T:ℝ)^2 := by dsimp [T]; positivity
  have hNU' : (N:ℝ) ≤ U := by exact_mod_cast hNU
  have hc : 0≤c := by dsimp [c]; positivity
  have hycoef : c*(N:ℝ)/(T:ℝ)^2 ≤ 27/4000 := by
    apply (div_le_iff₀ hT).mpr
    have ht := mul_le_mul_of_nonneg_left hNU' (show (0:ℝ) ≤ 4000*c by positivity)
    linarith
  have hconst : c/(T:ℝ)^2 ≤ 1 := by
    apply (div_le_iff₀ hT).mpr
    have ht : (6:ℝ)≤T := by exact_mod_cast (show 6≤T by dsimp [T]; omega)
    have hc' : c≤12 := by cases f <;> norm_num [c]
    nlinarith
  have haz : c*((N:ℝ)*b+1)/(T:ℝ)^2 ≤ (27/4000:ℝ)*b+1 := by
    calc
      _ = (c*(N:ℝ)/(T:ℝ)^2)*b+c/(T:ℝ)^2 := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hycoef (by positivity)) hconst
  have herror := round_error_bound (Y := Y) hNU
  change ((mixedLarge f N b T).card:ℝ) ≤
    c*((N:ℝ)*b+1)/(T:ℝ)^2 + 384 + (rootBudget U:ℝ)*(2*((N:ℝ)+1)/(T:ℝ)) at hbig
  have hTcast : (T:ℝ) = (Y:ℝ)+1 := by simp [T]
  rw [← hTcast] at herror
  change c*((N:ℝ)*b+1)/(T:ℝ)^2 ≤ (27/4000:ℝ)*b+1 at haz
  linarith

/-- The selected prime cutoffs make the coefficient of each witness at most `27/4000`.
After adding the four counts, the coefficient of `N` is `17613/625000`. -/
private def intervalCert (L U Y1 Y3 : ℕ) : Prop :=
  200≤L ∧ U≤6156319 ∧ 5≤Y1 ∧ 5≤Y3 ∧ Y1<262144 ∧ Y3<262144 ∧ U/40<262144 ∧
  4000*12*U ≤ 27*(Y1+1)^2 ∧ 4000*4*U ≤ 27*(Y3+1)^2 ∧
  625000*(Sieve.upper false Y1 + Sieve.upper false Y3 + Sieve.upper true (U/40) +
    2402 + roundError U Y1 + roundError U Y3)+150000 ≤ 7387*L

private instance (L U Y1 Y3 : ℕ) : Decidable (intervalCert L U Y1 Y3) := by
  unfold intervalCert
  infer_instance

private lemma interval_bound {L U Y1 Y3 N b₁ b₃ : ℕ} (hc : intervalCert L U Y1 Y3)
    (hL : L≤N) (hNU : N≤U)
    (hb₁ : 1<b₁) (hb₁N : b₁≤N) (hs₁ : star b₁) (hm₁ : b₁%4=1)
    (hb₃ : 1<b₃) (hb₃N : b₃≤N) (hs₃ : star b₃) (hm₃ : b₃%4=3) :
    (mixed true N b₁).card + (mixed false N b₃).card +
      (diagLocal 1 N b₁).card + (diagLocal 3 N b₃).card ≤ (N+18)/25 := by
  obtain ⟨hLlo,hU,hy1',hy3',hy1,hy3,hYd,hs1,hs3,hnum⟩ := hc
  have h₁ := witness_bound (f := true) hb₁ hb₁N hs₁ hm₁ hNU hU hy1' hy1 hs1
  have h₃ := witness_bound (f := false) hb₃ hb₃N hs₃ hm₃ hNU hU hy3' hy3 hs3
  have hm := diag_tail_bound (hLlo.trans hL) hNU hU hYd
  have hd : (((diagTail N).filter (fun x => x%4=1)).card:ℝ) +
      ((diagTail N).filter (fun x => x%4=3)).card ≤ (diagTail N).card := by
    exact_mod_cast diag_tail_split N
  have hm1 : (mixRes true).card = 6 := by decide
  have hm3 : (mixRes false).card = 2 := by decide
  simp only [if_true, Bool.false_eq_true, if_false, hm1, hm3, Nat.cast_ofNat] at h₁ h₃
  have hnum' : (625000:ℝ)*((Sieve.upper false Y1:ℝ) + Sieve.upper false Y3 + Sieve.upper true (U/40) +
      2402 + roundError U Y1 + roundError U Y3)+150000 ≤ 7387*(L:ℝ) := by exact_mod_cast hnum
  have hL' : (L:ℝ)≤N := by exact_mod_cast hL
  have hf : (N:ℝ) ≤ 25*(↑((N+18)/25 : ℕ):ℝ)+6 := by
    exact_mod_cast (show N≤25*((N+18)/25)+6 by omega)
  exact_mod_cast (show ((mixed true N b₁).card:ℝ) + (mixed false N b₃).card +
    (diagLocal 1 N b₁).card + (diagLocal 3 N b₃).card ≤ (↑((N+18)/25 : ℕ):ℝ) by linarith)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma interval₁ : intervalCert 1792580 1850000 58000 34000 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma interval₂ : intervalCert 1850001 2100000 62000 36000 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma interval₃ : intervalCert 2100001 2700000 70000 40000 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma interval₄ : intervalCert 2700001 3700000 82000 47000 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma interval₅ : intervalCert 3700001 4849844 93000 54000 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma interval₆ : intervalCert 4849845 5400000 98000 57000 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma interval₇ : intervalCert 5400001 6156319 105000 61000 := by decide +kernel

private lemma witness_gt_one {b : ℕ} (hb : 1≤b) (h : ¬ Squarefree (b*b+1)) : 1<b := by
  by_contra! hle
  have he : b=1 := by omega
  subst b
  exact h Nat.prime_two.squarefree

private theorem prove_H2 : OMA.R_Erdos848_erdos_848_R3_H2_R1_H2_R1.H2 := by
  intro N hN hNu b₁ b₃ h₁ hb₁ hsq₁ hs₁ hm₁ h₃ hb₃ hsq₃ hs₃ hm₃
  have hg1 := witness_gt_one h₁ hsq₁
  have hg3 := witness_gt_one h₃ hsq₃
  have hd₁ : ((Icc 1 N).filter (fun x => b₁ ≤ x ∧ x%4=1 ∧ (x%25≠7 ∧ x%25≠18) ∧
      ¬ Squarefree (x*x+1) ∧ ¬ Squarefree (x*b₁+1))).card ≤ (diagLocal 1 N b₁).card := by
    apply card_le_card
    intro x hx
    obtain ⟨hI,hb,h4,hs,hq,_⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hI,hb,h4,hs,hq⟩
  have hd₃ : ((Icc 1 N).filter (fun x => b₃ ≤ x ∧ x%4=3 ∧ (x%25≠7 ∧ x%25≠18) ∧
      ¬ Squarefree (x*x+1) ∧ ¬ Squarefree (x*b₃+1))).card ≤ (diagLocal 3 N b₃).card := by
    apply card_le_card
    intro x hx
    obtain ⟨hI,hb,h4,hs,hq,_⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hI,hb,h4,hs,hq⟩
  have hmain : (mixed true N b₁).card + (mixed false N b₃).card +
      (diagLocal 1 N b₁).card + (diagLocal 3 N b₃).card ≤ (N+18)/25 := by
    have hwin {L U Y1 Y3 : ℕ} (hc : intervalCert L U Y1 Y3) (hlo : L≤N) (hhi : N≤U) :=
      interval_bound hc hlo hhi hg1 hb₁ hs₁ hm₁ hg3 hb₃ hs₃ hm₃
    by_cases h : N≤1850000
    · exact hwin interval₁ hN h
    by_cases h' : N≤2100000
    · exact hwin interval₂ (by omega) h'
    by_cases h' : N≤2700000
    · exact hwin interval₃ (by omega) h'
    by_cases h' : N≤3700000
    · exact hwin interval₄ (by omega) h'
    by_cases h' : N≤4849844
    · exact hwin interval₅ (by omega) h'
    by_cases h' : N≤5400000
    · exact hwin interval₆ (by omega) h'
    exact hwin interval₇ (by omega) hNu
  change (mixed true N b₁).card + (mixed false N b₃).card + _ + _ ≤ _
  omega

end OMA.Erdos848CaseIII1

theorem OMA.solution : OMA.R_Erdos848_erdos_848_R3_H2_R1_H2_R1.H2 :=
  OMA.Erdos848CaseIII1.prove_H2
