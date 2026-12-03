import OMAStatements.S_oeis_a353709
import Mathlib

namespace OMA.BitPairHistory
open OMA.S_oeis_a353709

private theorem len (n : ℕ) : (terms n).length = n+2 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [terms,ih,Nat.add_assoc]

private theorem at_one (n : ℕ) : a n = (terms n).getD 1 0 := by
  unfold a
  rw [List.getD_reverse n (by rw [len]; omega), len]
  congr 1
  omega

private theorem at_zero (n : ℕ) : a (n+1) = (terms n).getD 0 0 := by
  rw [at_one,terms]
  rfl

private theorem at_next (n : ℕ) : a (n+2) = next (terms n) := by
  rw [at_zero (n+1),terms]
  rfl

private theorem disjoint_low {x y k : ℕ} (hx : x<2^k) (hy : 2^k ∣ y) : x &&& y = 0 := by
  have hm : (2^k - 1) &&& y = 0 := by
    rw [Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_zero_of_dvd hy]
  calc x &&& y = (x &&& (2^k-1)) &&& y := by rw [Nat.and_two_pow_sub_one_of_lt_two_pow hx]
       _ = 0 := by rw [Nat.and_assoc,hm,Nat.and_zero]

private theorem candidate (l : List ℕ) :
    next l ∉ l ∧ next l &&& l.getD 0 0 = 0 ∧ next l &&& l.getD 1 0 = 0 := by
  let M := l.sum + l.getD 0 0 + l.getD 1 0 + 1
  have upper : M<2^M := Nat.lt_two_pow_self
  apply Nat.sInf_mem (s := {m : ℕ | m ∉ l ∧ m &&& l.getD 0 0 = 0 ∧ m &&& l.getD 1 0 = 0})
  refine ⟨2^M, ?_, ?_, ?_⟩
  · intro h
    have hh := List.single_le_sum (fun v (_ : v ∈ l) => Nat.zero_le v) _ h
    have : l.sum < 2^M := lt_of_le_of_lt (by dsimp [M]; omega) upper
    omega
  · rw [Nat.and_comm]
    apply disjoint_low (k := M) _ (dvd_refl _)
    dsimp [M] at upper ⊢
    omega
  · rw [Nat.and_comm]
    apply disjoint_low (k := M) _ (dvd_refl _)
    dsimp [M] at upper ⊢
    omega

private theorem mem_terms {x n : ℕ} : x ∈ terms n ↔ ∃ i < n+2, a i = x := by
  induction n with
  | zero =>
    have h0 : a 0 = 0 := rfl
    have h1 : a 1 = 1 := rfl
    simp only [terms,List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · rintro (rfl|rfl)
      · exact ⟨1,by decide,h1⟩
      · exact ⟨0,by decide,h0⟩
    · rintro ⟨i,hi,e⟩
      interval_cases i <;> simp_all
  | succ n ih =>
    rw [terms,List.mem_cons,ih,← at_next]
    constructor
    · rintro (rfl|⟨i,hi,rfl⟩)
      · exact ⟨n+2,by omega,rfl⟩
      · exact ⟨i,by omega,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      by_cases H : i=n+2
      · simp [H]
      · exact Or.inr ⟨i,by omega,rfl⟩

private theorem distinct {i j : ℕ} (h : i<j) : a i ≠ a j := by
  match j with
  | 0 => omega
  | 1 =>
    have : i=0 := by omega
    subst i
    decide
  | j+2 =>
    intro e
    have hm : a (j+2) ∈ terms j := mem_terms.mpr ⟨i,h,e⟩
    rw [at_next] at hm
    exact (candidate _).1 hm

theorem injective_values : Function.Injective a := by
  intro i j h
  rcases lt_trichotomy i j with l|e|g
  · exact (distinct l h).elim
  · exact e
  · exact (distinct g h.symm).elim

private theorem submask_before {n x y : ℕ} (hx : x = a (n+2)) (hy : y &&& x = y)
    (hne : y ≠ x) : ∃ i < n+2, a i = y := by
  apply mem_terms.mp
  by_contra hm
  have he : next (terms n) = x := (at_next n).symm.trans hx.symm
  have h := candidate (terms n)
  rw [he] at h
  have inherit {z : ℕ} (hh : x &&& z = 0) : y &&& z = 0 := by
    calc y &&& z = (y &&& x) &&& z := by rw [hy]
         _ = 0 := by rw [Nat.and_assoc,hh,Nat.and_zero]
  have lexy : x ≤ y := he ▸ (Nat.sInf_le (s := {m : ℕ | m ∉ terms n ∧
    m &&& (terms n).getD 0 0 = 0 ∧ m &&& (terms n).getD 1 0 = 0})
    ⟨hm,inherit h.2.1,inherit h.2.2⟩)
  have leyx : y ≤ x := hy ▸ (Nat.and_le_right (n := y) (m := x))
  exact hne (le_antisymm leyx lexy)

theorem surjective_of_pairs
    (h : ∀ k N : ℕ, ∃ i ≥ N, 2^k ∣ a i ∧ 2^k ∣ a (i+1)) :
    Function.Surjective a := by
  intro x
  by_contra missing
  have escape : Filter.Tendsto a Filter.atTop Filter.atTop := by
    simpa only [← Nat.cofinite_eq_atTop] using injective_values.tendsto_cofinite
  obtain ⟨N,hN⟩ := (Filter.tendsto_atTop_atTop.mp escape) (x+1)
  obtain ⟨i,hi,h0,h1⟩ := h x N
  have absent : x ∉ terms i := fun hm => by
    obtain ⟨j,_,hj⟩ := mem_terms.mp hm
    exact missing ⟨j,hj⟩
  have hle : next (terms i) ≤ x := Nat.sInf_le (s := {m : ℕ |
    m ∉ terms i ∧ m &&& (terms i).getD 0 0 = 0 ∧ m &&& (terms i).getD 1 0 = 0})
    ⟨absent, by rw [← at_zero]; exact disjoint_low Nat.lt_two_pow_self h1,
     by rw [← at_one]; exact disjoint_low Nat.lt_two_pow_self h0⟩
  rw [← at_next] at hle
  exact (not_le_of_gt (hN (i+2) (by omega))) hle

theorem pairs_of_surjective (hs : Function.Surjective a) (k N : ℕ) :
    ∃ i ≥ N, 2^k ∣ a i ∧ 2^k ∣ a (i+1) := by
  let K := (terms N).sum+k+2
  let x := 2^K-1
  have big : (terms N).sum < x := by
    have hk : K < 2^K := Nat.lt_two_pow_self
    dsimp [x]
    have : (terms N).sum + 2 ≤ K := by dsimp [K];omega
    omega
  obtain ⟨j,hj⟩ := hs x
  have late : N+2 ≤ j := by
    by_contra! hj'
    have hm : x ∈ terms N := mem_terms.mpr ⟨j,hj',hj⟩
    exact (not_le_of_gt big) (List.single_le_sum (fun v _ => Nat.zero_le v) _ hm)
  obtain ⟨i,rfl⟩ : ∃ i, j=i+2 := ⟨j-2,by omega⟩
  have h := (candidate (terms i)).2
  rw [← at_next,hj,← at_zero,← at_one] at h
  have dvd_of {v : ℕ} (hd : x &&& v = 0) : 2^k ∣ v := by
    rw [Nat.and_comm,show x = 2^K-1 from rfl,Nat.and_two_pow_sub_one_eq_mod] at hd
    exact dvd_trans (pow_dvd_pow 2 (show k ≤ K by dsimp [K];omega)) (Nat.dvd_of_mod_eq_zero hd)
  exact ⟨i,by omega,dvd_of h.2,dvd_of h.1⟩

private theorem submask_occurs {i y : ℕ} (hy : y &&& a i = y) : ∃ j, a j = y := by
  by_cases he : y = a i
  · exact ⟨i,he.symm⟩
  cases i with
  | zero =>
    change y &&& 0 = y at hy
    exact ⟨0,by change 0 = y; simpa using hy⟩
  | succ i =>
    cases i with
    | zero =>
      have h : y ≤ 1 := hy ▸ (Nat.and_le_right (n := y) (m := a 1))
      interval_cases y
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
    | succ i =>
      obtain ⟨j,_,hj⟩ := submask_before (n := i) rfl hy he
      exact ⟨j,hj⟩

private theorem first_power_after (k N : ℕ) : ∃ i ≥ N, 2^k ∣ a (i+1) := by
  let K := (terms N).sum + k + 2
  have hbig : (terms N).sum < 2^K := lt_of_le_of_lt (by dsimp [K];omega) Nat.lt_two_pow_self
  have escape : Filter.Tendsto a Filter.atTop Filter.atTop := by
    simpa only [← Nat.cofinite_eq_atTop] using injective_values.tendsto_cofinite
  obtain ⟨M,hM⟩ := Filter.tendsto_atTop_atTop.mp escape (2^K)
  have ex : ∃ n, 2^K ≤ a n := ⟨M,hM M le_rfl⟩
  let j := Nat.find ex
  have late : N+2 ≤ j := by
    by_contra! early
    have h := List.single_le_sum (fun v _ => Nat.zero_le v) _ (mem_terms.mpr ⟨j,early,rfl⟩)
    exact (not_le_of_gt hbig) ((Nat.find_spec ex).trans h)
  obtain ⟨i,hi⟩ : ∃ i, j=i+2 := ⟨j-2,by omega⟩
  have pre (z) (hz : z ∈ terms i) : z < 2^K := by
    obtain ⟨l,hl,rfl⟩ := mem_terms.mp hz
    exact lt_of_not_ge (Nat.find_min ex (show l<j by omega))
  have hu : next (terms i) ≤ 2^K := by
    apply Nat.sInf_le (s := {m : ℕ | m ∉ terms i ∧ m &&& (terms i).getD 0 0 = 0 ∧ m &&& (terms i).getD 1 0 = 0})
    refine ⟨fun h => (lt_irrefl _) (pre _ h),?_,?_⟩
    · rw [Nat.and_comm,← at_zero]
      exact disjoint_low (pre _ (mem_terms.mpr ⟨i+1,by omega,rfl⟩)) (dvd_refl _)
    · rw [Nat.and_comm,← at_one]
      exact disjoint_low (pre _ (mem_terms.mpr ⟨i,by omega,rfl⟩)) (dvd_refl _)
  have hlo : 2^K ≤ a (i+2) := hi ▸ (Nat.find_spec ex : 2^K ≤ a j)
  rw [← at_next] at hu
  exact ⟨i+1,by omega,(le_antisymm hu hlo).symm ▸ pow_dvd_pow 2 (show k ≤ K by dsimp [K];omega)⟩

/-- The attained masks form an additive basis of order two without binary carries. -/
theorem two_mask_cover (m : ℕ) : ∃ i j, a i &&& a j = 0 ∧ a i ||| a j = m := by
  have escape : Filter.Tendsto a Filter.atTop Filter.atTop := by
    simpa only [← Nat.cofinite_eq_atTop] using injective_values.tendsto_cofinite
  obtain ⟨N,hN⟩ := Filter.tendsto_atTop_atTop.mp escape (m+1)
  obtain ⟨i,hi,hpow⟩ := first_power_after m N
  let b := m &&& a i
  let c := m ^^^ b
  have hb : b &&& a i = b := by simp [b]
  obtain ⟨j,hj⟩ := submask_occurs hb
  have hc0 : c &&& a i = 0 := by simp [c,Nat.and_xor_distrib_right,hb,b]
  have props : c &&& m = c ∧ b &&& c = 0 ∧ b ||| c = m := by
    refine ⟨?_,?_,?_⟩ <;> apply Nat.eq_of_testBit_eq <;> intro t <;>
      simp only [b,c,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,Nat.zero_testBit] <;>
      cases m.testBit t <;> cases (a i).testBit t <;> rfl
  have cm : c ≤ m := props.1 ▸ (Nat.and_le_right (n := c) (m := m))
  have hc : c ∈ terms i := by
    by_contra absent
    have ub : next (terms i) ≤ c := Nat.sInf_le (s := {u : ℕ | u ∉ terms i ∧
      u &&& (terms i).getD 0 0 = 0 ∧ u &&& (terms i).getD 1 0 = 0})
      ⟨absent, by rw [← at_zero]; exact disjoint_low (cm.trans_lt Nat.lt_two_pow_self) hpow,
       by rwa [← at_one]⟩
    rw [← at_next] at ub
    have := hN (i+2) (by omega)
    omega
  obtain ⟨l,_,hl⟩ := mem_terms.mp hc
  exact ⟨j,l,hj ▸ hl ▸ props.2⟩

end OMA.BitPairHistory

namespace OMA.R_oeis_a353709_R2
open OMA.S_oeis_a353709
open OMA.BitPairHistory
open Filter

/-- At every binary precision, two multiples of that power of two recur
within a window of three consecutive sequence entries. -/
def H1 : Prop := ∀ k : ℕ, ∃ᶠ i in atTop, 2^k ∣ a i ∧
  (2^k ∣ a (i+1) ∨ 2^k ∣ a (i+2))

/-- If windows with one intervening nonmultiple recur, adjacent pairs of
multiples also recur at the same precision. -/
def H2 : Prop := ∀ k : ℕ,
  (∃ᶠ i in atTop, 2^k ∣ a i ∧ ¬ 2^k ∣ a (i+1) ∧ 2^k ∣ a (i+2)) →
  ∃ᶠ i in atTop, 2^k ∣ a i ∧ 2^k ∣ a (i+1)

theorem window_criterion : Function.Bijective a ↔ H1 ∧ H2 := by
  constructor
  · intro hab
    have adj (k : ℕ) : ∃ᶠ i in atTop, 2^k ∣ a i ∧ 2^k ∣ a (i+1) :=
      frequently_atTop.mpr (pairs_of_surjective hab.2 k)
    exact ⟨fun k => (adj k).mono (fun _ h => ⟨h.1,Or.inl h.2⟩),fun k _ => adj k⟩
  · rintro ⟨windows,upgrade⟩
    refine ⟨injective_values,surjective_of_pairs ?_⟩
    intro k
    apply frequently_atTop.mp
    have split : ∃ᶠ i in atTop,
        (2^k ∣ a i ∧ 2^k ∣ a (i+1)) ∨
        (2^k ∣ a i ∧ ¬ 2^k ∣ a (i+1) ∧ 2^k ∣ a (i+2)) :=
      (windows k).mono (fun i hw => by
        by_cases hd : 2^k ∣ a (i+1)
        · exact Or.inl ⟨hw.1,hd⟩
        · exact Or.inr ⟨hw.1,hd,hw.2.resolve_left hd⟩)
    exact (frequently_or_distrib.mp split).elim id (upgrade k)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a353709.main :=
  fun h₁ h₂ => window_criterion.mpr ⟨h₁,h₂⟩

end OMA.R_oeis_a353709_R2
