import OMAStatements.S_oeis_a157656

/-!
# Finite upper-bound tests for the unary labyrinth conjecture

For sizes 20, 21, and every size from 24 on, a start room branches into
disjoint coprime cycles. We use specific partitions through size 36, then
three neighboring cycle lengths with even middle length.

For every conjectured equality size the directed cycle with the shortcut
from the last room to the second attains the required lower bound (with
an edgeless graph at size one). Its binary masks change at time (n-1)^2 and
then become constant. Earlier equality between two rows would repeat that
last change beyond stabilization. Only the two finite upper bounds remain.

The constructions are due to contributors to OEIS A157656. The uniform
cutoffs, the finite verification, and the reduction are supplied here.
-/

namespace OMA.R_oeis_a157656_R1

section
open OMA.S_oeis_a157656

/-- One branch per cycle. At time k+1 each branch occupies position k modulo its length. -/
lemma cycle_bound {ι : Type} [Fintype ι] (d : ι → ℕ) (hd : ∀ i, 0 < d i)
    (n p : ℕ) (rooms : 1 + ∑ i, d i ≤ n)
    (period : ∀ t : ℕ, (∀ i, d i ∣ t) → p ∣ t) : p ≤ a n := by
  classical
  let V := Option ((i : ι) × Fin (d i))
  have space : Fintype.card V ≤ n := by simpa [V, Nat.add_comm] using rooms
  let e : V ↪ Fin n := (Fintype.equivFin V).toEmbedding.trans (Fin.castLEEmb space)
  let s := e none
  let v (i : ι) (t : ℕ) := e (some ⟨i, ⟨t % d i, Nat.mod_lt _ (hd i)⟩⟩)
  have distinct (i : ι) (t : ℕ) : s ≠ v i t := by
    intro h
    have hh := e.injective h
    cases hh
  have decode (i j : ι) (t u : ℕ) (h : v i t = v j u) :
      i = j ∧ t % d i = u % d j := by
    have h' := Option.some.inj (e.injective h)
    exact ⟨congrArg Sigma.fst h', congrArg (fun x : (i : ι) × Fin (d i) => x.2.val) h'⟩
  have same (i : ι) {k t : ℕ} (h : k ≡ t [MOD d i]) : v i k = v i t := by
    unfold v
    congr 3
    exact Fin.ext h
  let E : Fin n → Fin n → Prop := fun x y =>
    (x = s ∧ ∃ i, y = v i 0) ∨
    ∃ i t, x = v i t ∧ y = v i (t+1)
  have orbit (k : ℕ) : reach E s (k+1) = Set.range (fun i => v i k) := by
    induction k with
    | zero =>
      ext y
      change (∃ x ∈ ({s} : Set (Fin n)), E x y) ↔ _
      simp only [Set.mem_singleton_iff, exists_eq_left]
      constructor
      · rintro (⟨_,i,rfl⟩ | ⟨i,t,hs,_⟩)
        · exact ⟨i,rfl⟩
        · exact (distinct i t hs).elim
      · rintro ⟨i,rfl⟩
        exact Or.inl ⟨rfl,i,rfl⟩
    | succ k ih =>
      ext y
      change (∃ x ∈ reach E s (k+1), E x y) ↔ _
      rw [ih]
      constructor
      · rintro ⟨x,⟨i,rfl⟩,h⟩
        rcases h with ⟨h,_⟩ | ⟨j,t,h,rfl⟩
        · exact (distinct i k h.symm).elim
        · obtain ⟨rfl,ht⟩ := decode _ _ _ _ h
          exact ⟨i,same i ((show k ≡ t [MOD d i] from ht).add_right 1)⟩
      · rintro ⟨i,rfl⟩
        exact ⟨v i k,⟨i,rfl⟩,Or.inr ⟨i,k,rfl,rfl⟩⟩
  let f (k : Fin p) := reach E s (k.val+1)
  have inj : Function.Injective f := by
    intro k j h
    have eqs : Set.range (fun i => v i k.val) = Set.range (fun i => v i j.val) :=
      (orbit _).symm.trans (h.trans (orbit _))
    have res (i : ι) : k.val ≡ j.val [MOD d i] := by
      obtain ⟨l,hl⟩ := eqs ▸ (Set.mem_range_self i : v i k.val ∈ Set.range (fun t => v t k.val))
      obtain ⟨rfl,hm⟩ := decode _ _ _ _ hl
      exact hm.symm
    have hz : k.val ≡ j.val [MOD p] := by
      rcases le_total k.val j.val with h | h
      · exact (Nat.modEq_iff_dvd' h).2 (period _ (fun i => (res i).dvd'))
      · exact ((Nat.modEq_iff_dvd' h).2 (period _ (fun i => (res i).symm.dvd'))).symm
    exact Fin.ext (by simpa [Nat.ModEq,Nat.mod_eq_of_lt k.isLt,Nat.mod_eq_of_lt j.isLt] using hz)
  have sub : Set.range f ⊆ Set.range (reach E s) := by rintro _ ⟨k,rfl⟩; exact ⟨_,rfl⟩
  have lo := Set.ncard_le_ncard sub
  rw [Set.ncard_range_of_injective inj] at lo
  have bounded : BddAbove {m : ℕ | ∃ (E : Fin n → Fin n → Prop) (s : Fin n), numDistinct E s = m} := by
    refine ⟨Nat.card (Set (Fin n)), ?_⟩
    rintro _ ⟨F,y,rfl⟩
    exact Set.ncard_le_card _
  exact (show p ≤ numDistinct E s by simpa [numDistinct] using lo).trans
    (le_csSup bounded ⟨E,s,rfl⟩)
end

section
open OMA.S_oeis_a157656

lemma outside (n : ℕ) (hn : n = 20 ∨ n = 21 ∨ 24 ≤ n) : (n-1)^2+2 < a n := by
  by_cases small : n ≤ 23
  · have h := cycle_bound (ι := Fin 4) ![3,4,5,7] (by decide) n 420
      (by simp [Fin.sum_univ_succ]; omega) (by
        intro t h
        exact (Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd (h 0) (h 1)) (h 2)) (h 3)))
    rcases hn with rfl | rfl | hl <;> omega
  by_cases small₂ : n ≤ 29
  · have h := cycle_bound (ι := Fin 4) ![3,5,7,8] (by decide) n 840
      (by simp [Fin.sum_univ_succ]; omega) (by
        intro t h
        exact (Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd (h 0) (h 1)) (h 2)) (h 3)))
    have hb : (n-1)^2 ≤ 28^2 := Nat.pow_le_pow_left (by omega) _
    omega
  by_cases small₃ : n ≤ 36
  · have h := cycle_bound (ι := Fin 5) ![2,3,5,7,11] (by decide) n 2310
      (by simp [Fin.sum_univ_succ]; omega) (by
        intro t h
        exact (Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd (h 0) (h 1)) (h 2)) (h 3)) (h 4)))
    have hb : (n-1)^2 ≤ 35^2 := Nat.pow_le_pow_left (by omega) _
    omega
  let j := (n-1)/6 - 1
  have hj : 5 ≤ j := by dsimp [j]; omega
  have room : 1 + (2*j+1) + (2*j+2) + (2*j+3) ≤ n := by dsimp [j]; omega
  have hb : n-1 ≤ 6*j+11 := by dsimp [j]; omega
  have cop₁ : (2*j+1).Coprime (2*j+2) := by
    change Nat.Coprime (2*j+1) ((2*j+1)+1)
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have cop₂ : (2*j+1).Coprime (2*j+3) := by
    change Nat.Coprime (2*j+1) ((2*j+1)+2)
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_two_right.mpr ⟨j, by omega⟩)
  have cop₃ : (2*j+2).Coprime (2*j+3) := by
    change Nat.Coprime (2*j+2) ((2*j+2)+1)
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have h := cycle_bound (ι := Fin 3) ![2*j+1,2*j+2,2*j+3]
    (by intro i; fin_cases i <;> simp) n ((2*j+1)*(2*j+2)*(2*j+3))
    (by simpa [Fin.sum_univ_succ, Nat.add_assoc] using room) (by
      intro t h
      exact (cop₂.mul_left cop₃).mul_dvd_of_dvd_of_dvd (cop₁.mul_dvd_of_dvd_of_dvd (h 0) (h 1)) (h 2))
  have sq := Nat.pow_le_pow_left hb 2
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hj
  rw [hk] at sq h
  nlinarith [Nat.zero_le (k^3), Nat.zero_le (k^2)]
end

section
open OMA.S_oeis_a157656

lemma shift_eq {n : ℕ} {E : Fin n → Fin n → Prop} {s : Fin n} {k l : ℕ}
    (h : reach E s k = reach E s l) (j : ℕ) : reach E s (k+j) = reach E s (l+j) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    exact congrArg (fun Z : Set (Fin n) => {v | ∃ u ∈ Z, E u v}) ih

lemma last_change {n : ℕ} (E : Fin n → Fin n → Prop) (s : Fin n) (K : ℕ)
    (change : reach E s K ≠ reach E s (K+1))
    (fixed : reach E s (K+1) = reach E s (K+2)) : K+2 ≤ a n := by
  classical
  have constant (t : ℕ) (ht : K+1 ≤ t) : reach E s t = reach E s (K+1) := by
    induction t,ht using Nat.le_induction with
    | base => rfl
    | succ t ht ih =>
      have e := shift_eq fixed (t-(K+1))
      rw [show K+1+(t-(K+1))=t by omega, show K+2+(t-(K+1))=t+1 by omega] at e
      exact e.symm.trans ih
  let f (i : Fin (K+2)) := reach E s i.val
  have neq (i j : Fin (K+2)) (hij : i < j) : f i ≠ f j := by
    intro h
    have hi : i.val ≤ K := by omega
    have hs := shift_eq h (K-i.val)
    have a₁ : i.val + (K-i.val) = K := by omega
    have h₁ := constant (j.val+(K-i.val)) (by omega)
    exact change ((a₁ ▸ hs).trans h₁)
  have inj : Function.Injective f := by
    intro i j h
    rcases lt_trichotomy i j with hij | hij | hij
    · exact (neq _ _ hij h).elim
    · exact hij
    · exact (neq _ _ hij h.symm).elim
  have sub : Set.range f ⊆ Set.range (reach E s) := by rintro _ ⟨i,rfl⟩; exact ⟨_,rfl⟩
  have lo := Set.ncard_le_ncard sub
  rw [Set.ncard_range_of_injective inj] at lo
  have bounded : BddAbove {m : ℕ | ∃ (F : Fin n → Fin n → Prop) (y : Fin n), numDistinct F y = m} := by
    refine ⟨Nat.card (Set (Fin n)), ?_⟩
    rintro _ ⟨F,y,rfl⟩
    exact Set.ncard_le_card _
  exact (show K+2 ≤ numDistinct E s by simpa [numDistinct] using lo).trans
    (le_csSup bounded ⟨E,s,rfl⟩)


end

section
open OMA.S_oeis_a157656

lemma known_lower (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ 23) : (n-1)^2+2 ≤ a n := by
  rcases eq_or_lt_of_le hn with rfl | hn
  · let E : Fin 1 → Fin 1 → Prop := fun _ _ => False
    apply last_change E 0 0
    · intro h
      have h' : (0 : Fin 1) ∈ reach E 0 1 := h ▸ (Set.mem_singleton _)
      rcases h' with ⟨_,_,h'⟩
      exact h'
    · ext j
      simp [reach,E]
  let walkBits (m : ℕ) : ℕ → ℕ := Nat.rec 1 (fun _ u =>
    ((u <<< 1) % (2^m)) ||| (if u.testBit (m-1) then 3 else 0))
  let edges (m : ℕ) (i j : Fin m) : Prop :=
    (0 < j.val ∧ i.val = j.val-1) ∨ (i.val = m-1 ∧ j.val < 2)
  have bit_reach (n : ℕ) (hn : 0<n) (k : ℕ) (j : Fin n) :
      j ∈ reach (edges n) ⟨0,hn⟩ k ↔ (walkBits n k).testBit j.val = true := by
    induction k generalizing j with
    | zero =>
      change j = ⟨0,hn⟩ ↔ (1 : ℕ).testBit j.val = true
      rw [show (1:ℕ) = 2^0 from rfl, Nat.testBit_two_pow]
      simp [Fin.ext_iff,eq_comm]
    | succ k ih =>
      change (∃ i, i ∈ reach (edges n) ⟨0,hn⟩ k ∧ edges n i j) ↔ _
      change (∃ i, i ∈ reach (edges n) ⟨0,hn⟩ k ∧ edges n i j) ↔
        ((((walkBits n k <<< 1) % (2^n)) ||| (if (walkBits n k).testBit (n-1) then 3 else 0)).testBit j.val = true)
      simp only [Nat.testBit_or, Nat.testBit_mod_two_pow, decide_eq_true j.isLt,
        Bool.true_and, Nat.testBit_shiftLeft, Bool.or_eq_true]
      split_ifs with h
      all_goals simp only [show (3:ℕ) = 2^2-1 from rfl, Nat.testBit_two_pow_sub_one,
        Nat.zero_testBit, decide_eq_true_eq, Bool.false_eq_true, or_false, Bool.and_eq_true,
        decide_eq_true_eq, edges] at *
      all_goals constructor
      all_goals first
      | rintro ⟨i,hi,hij⟩
        have b := (ih i).1 hi
        rcases hij with ⟨hj,hi⟩ | ⟨hi,hj⟩ <;> simp_all <;> omega
      | intro h₁
        first
        | obtain ⟨ht,hb⟩ | ht := h₁
          · exact ⟨⟨j.val-1,by omega⟩,(ih _).2 hb,Or.inl ⟨by omega,rfl⟩⟩
          · exact ⟨⟨n-1,by omega⟩,(ih _).2 h,Or.inr ⟨rfl,ht⟩⟩
        | obtain ⟨ht,hb⟩ := h₁
          exact ⟨⟨j.val-1,by omega⟩,(ih _).2 hb,Or.inl ⟨by omega,rfl⟩⟩
  let K := (n-1)^2
  let s : Fin n := ⟨0, by omega⟩
  have cert : (walkBits n K).testBit 0 = false ∧
      (walkBits n (K+1)).testBit 0 = true ∧ walkBits n (K+1) = walkBits n (K+2) := by
    dsimp [K]
    interval_cases n <;> decide +kernel
  apply last_change (edges n) s K
  · intro h
    have p := (bit_reach n (by omega) (K+1) s).2 cert.2.1
    rw [← h] at p
    have q := (bit_reach n (by omega) K s).1 p
    exact Bool.noConfusion (cert.1.symm.trans q)
  · ext j
    exact (bit_reach n (by omega) (K+1) j).trans (cert.2.2 ▸ (bit_reach n (by omega) (K+2) j).symm)
end

section
open OMA.S_oeis_a157656

def H1 : Prop := ∀ n ∈ Finset.Icc 1 19, ∀ (E : Fin n → Fin n → Prop) (s : Fin n),
  numDistinct E s ≤ (n-1)^2+2

def H2 : Prop := ∀ n ∈ ({22,23} : Finset ℕ), ∀ (E : Fin n → Fin n → Prop) (s : Fin n),
  numDistinct E s ≤ (n-1)^2+2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a157656.main := by
  intro h₁ h₂
  ext n
  simp only [Set.mem_ofPred_eq,Set.mem_union,Set.mem_Icc,Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · rintro ⟨hn,eqn⟩
    by_contra! h
    have h' : n=20 ∨ n=21 ∨ 24≤n := by omega
    have lo := outside n h'
    omega
  · intro h
    have hn : 1 ≤ n := by omega
    have hu : n ≤ 23 := by omega
    refine ⟨hn, le_antisymm ?_ (known_lower n hn hu)⟩
    apply csSup_le
    · exact ⟨_,(fun _ _ => False),⟨0,by omega⟩,rfl⟩
    · rintro _ ⟨E,s,rfl⟩
      rcases h with hl | ha
      · exact h₁ n (Finset.mem_Icc.mpr hl) E s
      · exact h₂ n (by simpa using ha) E s
end

end OMA.R_oeis_a157656_R1
