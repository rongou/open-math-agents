import OMAReductions.R_oeis_a003459_R1
import Mathlib

/-!
# Length restrictions for permutable decimal primes

The first step asks for Slinko's primitive-root obstruction and a concrete
lower bound obtained by certifying 203 primes at which 10 is a primitive
root. See *Absolute Primes*, Lemma 6 (https://arxiv.org/abs/1811.08613)
and @semyonfox's desk note #1135083. The second step asks for a composite
permutation among the remaining digit pairs and lengths.
-/

namespace OMA.R_oeis_a003459_R1_H2_R1

def H1 : Prop := ∀ k a b : ℕ, 3 ≤ k → a ∈ ([1,3,7,9] : List ℕ) →
  b ∈ ([1,3,7,9] : List ℕ) → a ≠ b →
  (∀ l : List ℕ, l.Perm (b :: List.replicate k a) → (Nat.ofDigits (α := ℕ) 10 l).Prime) →
  10^525 < k+1 ∧
  ∀ q : ℕ, q.Prime → 11 ≤ q → q-1 ≤ k+1 → IsPrimitiveRoot (10 : ZMod q) (q-1) → q-1 ∣ k+1

def H2 : Prop := ∀ k a b : ℕ, a ∈ ([1,3,7,9] : List ℕ) → b ∈ ([1,3,7,9] : List ℕ) → a ≠ b →
  10^525 < k+1 →
  (∀ q : ℕ, q.Prime → 11 ≤ q → q-1 ≤ k+1 → IsPrimitiveRoot (10 : ZMod q) (q-1) → q-1 ∣ k+1) →
  ∃ j ≤ k, ¬(Nat.ofDigits (α := ℕ) 10 (List.replicate j a ++ b :: List.replicate (k-j) a)).Prime

section Proof

private theorem position_perm {j k : ℕ} (hj : j ≤ k) (a b : ℕ) :
    (List.replicate j a ++ b :: List.replicate (k-j) a).Perm (b :: List.replicate k a) := by
  have e : j+(k-j)=k := by omega
  conv_rhs => rw [← e,List.replicate_add]
  exact List.perm_middle

set_option maxRecDepth 8192 in
private theorem at_least_four_digits {p : ℕ} (hp : 991 < p)
    (hperm : ∀ l : List ℕ, l.Perm (Nat.digits 10 p) → (Nat.ofDigits (α := ℕ) 10 l).Prime) :
    4 ≤ (Nat.digits 10 p).length := by
  by_contra! hs
  have hb := Nat.lt_base_pow_length_digits (b := 10) (m := p) (by decide)
  have hh : (10:ℕ) ^ (Nat.digits 10 p).length ≤ 10^3 := Nat.pow_le_pow_right (by decide) (by omega)
  have h1000 : p < 1000 := by norm_num at hh; omega
  have hp' := hperm _ (List.Perm.refl _)
  rw [Nat.ofDigits_digits] at hp'
  have small : ∀ i : Fin 8, (992+i.val).Prime → 992+i.val = 997 := by decide
  let i : Fin 8 := ⟨p-992,by omega⟩
  have he : 992+i.val = p := by dsimp [i]; omega
  have eq := small i (he ▸ hp')
  have hp997 : p = 997 := by omega
  rw [hp997] at hperm
  exact (by decide : ¬(Nat.ofDigits (α := ℕ) 10 [9,9,7]).Prime)
    (hperm [9,9,7] (by decide))

private theorem repunit_mul (k a : ℕ) :
    Nat.ofDigits (α := ℕ) 10 (List.replicate k a) =
      a * Nat.ofDigits (α := ℕ) 10 (List.replicate k 1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.replicate_succ,List.replicate_succ,Nat.ofDigits_cons,Nat.ofDigits_cons,ih]; ring

private theorem repunit_formula (k : ℕ) :
    Nat.ofDigits (α := ℕ) 10 (List.replicate k 1) = (10^k-1)/9 := by
  have h : 9 * Nat.ofDigits (α := ℕ) 10 (List.replicate k 1) + 1 = 10^k := by
    induction k with
    | zero => simp
    | succ k ih => rw [List.replicate_succ,Nat.ofDigits_cons,pow_succ,← ih]; ring
  omega

/-- Any near-repdigit permutable prime beyond 991 is either a repunit or has a
digit count divisible by the certified common divisor and by the order of
every admissible primitive-root prime. -/
private theorem near_repdigit_alternative (bound : H1) {p : ℕ} (hp : 991 < p)
    (hperm : ∀ l : List ℕ, l.Perm (Nat.digits 10 p) → (Nat.ofDigits (α := ℕ) 10 l).Prime)
    (digits : ∀ x ∈ Nat.digits 10 p, x ∈ ([1,3,7,9] : List ℕ))
    (shape : ∃ a : ℕ, (Nat.digits 10 p).length ≤ (Nat.digits 10 p).count a + 1) :
    (∃ k : ℕ, p = (10^k-1)/9) ∨
    ∃ k a b : ℕ, a ∈ ([1,3,7,9] : List ℕ) ∧ b ∈ ([1,3,7,9] : List ℕ) ∧ a ≠ b ∧
      (Nat.digits 10 p).Perm (b :: List.replicate k a) ∧ 10^525 < k+1 ∧
      ∀ q : ℕ, q.Prime → 11 ≤ q → q-1 ≤ k+1 → IsPrimitiveRoot (10 : ZMod q) (q-1) → q-1 ∣ k+1 := by
  let l := Nat.digits 10 p
  have hl : 4 ≤ l.length := at_least_four_digits hp hperm
  obtain ⟨a,ha⟩ := shape
  change l.length ≤ l.count a + 1 at ha
  have am : a ∈ l := List.count_pos_iff.mp (by omega)
  have ad := digits a am
  by_cases h : ∀ x ∈ l, a = x
  · left
    have eqcount := List.count_eq_length.mpr h
    have hrep := List.replicate_count_eq_of_count_eq_length eqcount
    have hval : p = a * Nat.ofDigits (α := ℕ) 10 (List.replicate (l.count a) 1) := by
      calc p = Nat.ofDigits (α := ℕ) 10 l := (Nat.ofDigits_digits ..).symm
           _ = _ := (congrArg (Nat.ofDigits (α := ℕ) 10) hrep).symm.trans (repunit_mul _ _)
    have pprime := hperm _ (List.Perm.refl _)
    rw [Nat.ofDigits_digits] at pprime
    have a1 : a = 1 := by
      rcases (Nat.dvd_prime pprime).mp ⟨_,hval⟩ with e|e
      · exact e
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at ad
        omega
    exact ⟨l.count a,by simpa [a1,repunit_formula] using hval⟩
  · right
    push Not at h
    obtain ⟨b,bl,ab⟩ := h
    let k := (l.erase b).length
    have ec : (l.erase b).count a = (l.erase b).length := by
      have c := List.count_le_length (a := a) (l := l.erase b)
      rw [List.count_erase_of_ne ab, List.length_erase_of_mem bl] at c ⊢
      omega
    have he := List.replicate_count_eq_of_count_eq_length ec
    rw [ec] at he
    have pm : l.Perm (b :: List.replicate k a) := by
      dsimp only [k]; rw [he]; exact List.perm_cons_erase bl
    have pk : ∀ v : List ℕ, v.Perm (b :: List.replicate k a) → (Nat.ofDigits (α := ℕ) 10 v).Prime :=
      fun v hv => hperm v (hv.trans pm.symm)
    have bdig := digits b bl
    have lo : 3 ≤ k := by have := pm.length_eq; simp only [List.length_cons,List.length_replicate] at this; omega
    obtain ⟨large,order⟩ := bound k a b lo ad bdig ab pk
    exact ⟨k,a,b,ad,bdig,ab,pm,large,order⟩

end Proof

theorem main : H1 → H2 → OMA.R_oeis_a003459_R1.H2 := by
  intro bound remaining p hp hperm hshape
  rcases near_repdigit_alternative bound hp hperm hshape.1 hshape.2 with done|⟨k,a,b,ha,hb,hne,pm,large,order⟩
  · exact done
  · obtain ⟨j,hj,hn⟩ := remaining k a b ha hb hne large order
    exact (hn (hperm _ ((position_perm hj a b).trans pm.symm))).elim

end OMA.R_oeis_a003459_R1_H2_R1
