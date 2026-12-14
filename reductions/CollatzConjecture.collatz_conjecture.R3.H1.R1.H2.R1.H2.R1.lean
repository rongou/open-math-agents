import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H1_R1_H2_R1

-- Credit: @HrBDev
-- Density zero on any one dyadic residue class suffices.
namespace OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R1_H2_R1_H2_R1
open CollatzConjecture Finset Filter
open scoped Classical

private lemma select {b a c r : ℕ} (ha : Odd a) (hr : r < 2^b) :
    ∃ i < 2^b, (a*i+c) % 2^b = r := by
  have hp : 0 < 2^b := by positivity
  let f : Fin (2^b) → Fin (2^b) := fun i => ⟨(a*i.val+c)%2^b,Nat.mod_lt _ hp⟩
  have inj : Function.Injective f := by
    intro i j eq
    have h : a*i.val+c ≡ a*j.val+c [MOD 2^b] := congrArg Fin.val eq
    have cop : Nat.Coprime (2^b) a := (Nat.coprime_two_left.mpr ha).pow_left b
    have e := Nat.ModEq.cancel_left_of_coprime cop (Nat.ModEq.add_right_cancel' c h)
    apply Fin.ext
    change i.val % 2^b = j.val % 2^b at e
    rwa [Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] at e
  obtain ⟨i,hi⟩ := (Finite.injective_iff_surjective.mp inj) ⟨r,hr⟩
  exact ⟨i.val,i.isLt,congrArg Fin.val hi⟩

private lemma partition (q N : ℕ) (p : ℕ → Prop) :
    ((range (q*N)).filter p).card =
      ∑ i ∈ range q, ((range N).filter (fun k => p (q*k+i))).card := by
  simp only [card_filter]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ,sum_range_add,ih]
    simp_rw [sum_range_succ]
    rw [sum_add_distrib]

private lemma pull (A C N : ℕ)
    (f : ℕ → ℕ) (hf : ∀ k, ∃ t, collatzStep^[t] (f k) = A*k+C) :
    ((range N).filter (fun k => ∀ t, collatzStep^[t] (f k) ≠ 1)).card ≤
      ((range N).filter (fun k => ∀ t, collatzStep^[t] (A*k+C) ≠ 1)).card := by
  apply card_le_card
  intro k hk
  obtain ⟨h,hn⟩ := mem_filter.mp hk
  obtain ⟨t,ht⟩ := hf k
  exact mem_filter.mpr ⟨h,fun s hs => hn (s+t) (by rw [Function.iterate_add_apply,ht,hs])⟩

private lemma special {b r a c i : ℕ} (ha : Odd a) (hi : (a*i+c)%2^b = r)
    (zero : ∀ d : ℕ, 0 < d → ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K →
      d * ((range (2^K)).filter (fun x =>
        x % 2^b = r ∧ ∀ t : ℕ, collatzStep^[t] x ≠ 1)).card ≤ 2^K)
    (D : ℕ) (hD : 0 < D) :
    ∀ᶠ K : ℕ in atTop, D * ((range (2^K)).filter (fun k =>
      ∀ t, collatzStep^[t] (a*(2^b*k+i)+c) ≠ 1)).card ≤ 2^K := by
  let L := a*2^b+(a*i+c)
  obtain ⟨M,hM⟩ := zero (2^L*D) (by positivity)
  filter_upwards [eventually_ge_atTop M] with K hK
  have bound := hM (L+K) (by omega)
  rw [pow_add 2 L K,mul_assoc] at bound
  have small := Nat.le_of_mul_le_mul_left bound (by positivity)
  apply le_trans _ small
  apply Nat.mul_le_mul_left
  apply card_le_card_of_injOn (fun k => a*(2^b*k+i)+c)
  · intro k hk
    obtain ⟨hk,hn⟩ := mem_filter.mp hk
    have uk := mem_range.mp hk
    refine mem_filter.mpr ⟨mem_range.mpr ?_,?_,hn⟩
    · calc
        a*(2^b*k+i)+c = a*2^b*k+(a*i+c) := by ring
        _ ≤ a*2^b*2^K+(a*i+c)*2^K :=
          Nat.add_le_add (Nat.mul_le_mul_left _ uk.le) (Nat.le_mul_of_pos_right _ (by positivity))
        _ = L*2^K := by unfold L; ring
        _ < 2^L*2^K := Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by positivity)
    · change (a*(2^b*k+i)+c)%2^b = r
      rw [mul_add,add_assoc, mul_left_comm a (2^b),Nat.mul_add_mod,hi]
  · intro x _ y _ e
    have pos : 0 < a := ha.pos
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^b)
      (Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_left pos (Nat.add_right_cancel e)))

private lemma improve {b D l : ℕ} (hq : 2^b ≤ D-l-1)
    (f : ℕ → ℕ) (i : ℕ) (hi : i < 2^b) (N : ℕ)
    (small : D*f i ≤ N) (all : ∀ j ∈ range (2^b), D*f j ≤ (D-l)*N) :
    D * ∑ j ∈ range (2^b), f j ≤ (D-l-1)*(2^b*N) := by
  let s := range (2^b)
  have mem : i ∈ s := mem_range.mpr hi
  have h : ∑ j ∈ s.erase i, D*f j ≤ ∑ _j ∈ s.erase i, (D-l)*N :=
    sum_le_sum fun j hj => all j (mem_of_mem_erase hj)
  rw [sum_const,smul_eq_mul,card_erase_of_mem mem,card_range] at h
  rw [mul_sum,← add_sum_erase s _ mem]
  refine (Nat.add_le_add small h).trans ?_
  rw [← mul_assoc,← one_add_mul,← mul_assoc]
  apply Nat.mul_le_mul_right
  have pos : 0 < (2:ℕ)^b := by positivity
  have e : 2^b - 1 + 1 = (2:ℕ)^b := by omega
  have u : D-l-1+1 = D-l := by omega
  nlinarith

/-- A binary block on an odd-slope progression has an odd-slope image. -/
def H1 : Prop :=
  ∀ b a c : ℕ, Odd a → ∃ A C : ℕ, Odd A ∧
    ∀ k : ℕ, ∃ t : ℕ, collatzStep^[t] (a*(2^b*k)+c) = A*k+C

/-- Find one binary class in which the exceptional starts have density zero. -/
def H2 : Prop :=
  ∃ b r : ℕ, 0 < b ∧ r < 2^b ∧
    ∀ d : ℕ, 0 < d → ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K →
      d * ((range (2^K)).filter (fun x =>
        x % 2^b = r ∧ ∀ t : ℕ, collatzStep^[t] x ≠ 1)).card ≤ 2^K

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R1_H2_R1.H2 := by
  intro block input d hd
  obtain ⟨b,r,_,hr,zero⟩ := input
  let D := 2^b * (4*d)
  have pos : 0 < D := by unfold D; positivity
  have qle : 2^b ≤ D := Nat.le_mul_of_pos_right _ (by omega)
  have gain (l : ℕ) (hl : l ≤ D - 2^b) (a c : ℕ) (ha : Odd a) :
      ∀ᶠ K : ℕ in atTop, D * ((range (2^K)).filter (fun k =>
        ∀ t, collatzStep^[t] (a*k+c) ≠ 1)).card ≤ (D-l)*2^K := by
    induction l generalizing a c with
    | zero =>
      apply Eventually.of_forall
      intro K
      rw [Nat.sub_zero]
      exact Nat.mul_le_mul_left _ ((card_filter_le _ _).trans (card_range _).le)
    | succ l ih =>
      obtain ⟨i,hi,eq⟩ := select (c := c) ha hr
      have all : ∀ᶠ K : ℕ in atTop, ∀ j ∈ range (2^b),
          D * ((range (2^K)).filter (fun k =>
            ∀ t, collatzStep^[t] (a*(2^b*k+j)+c) ≠ 1)).card ≤ (D-l)*2^K := by
        rw [eventually_all_finset]
        intro j _
        obtain ⟨A,C,hA,reach⟩ := block b a (a*j+c) ha
        filter_upwards [ih (by omega) A C hA] with K hK
        refine le_trans (Nat.mul_le_mul_left _ (pull A C _ _ ?_)) hK
        intro k
        rw [mul_add,add_assoc]
        exact reach k
      obtain ⟨M,hM⟩ := eventually_atTop.1 (all.and (special ha eq zero D pos))
      apply eventually_atTop.2
      refine ⟨b+M,fun K hK => ?_⟩
      obtain ⟨N,rfl⟩ := Nat.exists_eq_add_of_le (show b ≤ K by omega)
      rw [pow_add,partition,← Nat.sub_sub]
      exact improve (by omega) _ i hi (2^N) (hM N (by omega)).2 (hM N (by omega)).1
  obtain ⟨M,hM⟩ := eventually_atTop.1 (gain (D-2^b) le_rfl 3 2 (by decide))
  refine ⟨M,fun K hK => ?_⟩
  have e := hM K hK
  rw [Nat.sub_sub_self qle,show D = 2^b*(4*d) from rfl,mul_assoc] at e
  have small := Nat.le_of_mul_le_mul_left e (by positivity)
  refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) small
  intro k hk
  obtain ⟨h,g⟩ := mem_filter.mp hk
  exact mem_filter.mpr ⟨mem_range.mpr (mem_Ico.mp h).2,g⟩

end OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R1_H2_R1_H2_R1
