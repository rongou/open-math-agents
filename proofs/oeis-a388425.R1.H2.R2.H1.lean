import OMAReductions.R_oeis_a388425_R1_H2_R2
import Mathlib

-- Step oeis-a388425.R1.H2.R2.H1: hypothesis H1 of reduction oeis-a388425.R1.H2.R2 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_oeis_a388425
open OMA.S_oeis_a388425 ParallelA388425

namespace OMA.AuxStep
def W : ℕ → Finset ℕ := Nat.rec {0} (fun k s => s ∪ s.image (fun j => 2*3^k+j))

lemma block : ∀ r : Fin 11, ((W 5).filter (fun b => (r.val+b)%11 = 0)).card +
    (if r.val = 0 then 1 else 0) = 3 := by
  decide +kernel

lemma bound {a k : ℕ} (h : a ∈ W k) : a < 3^k := by
  induction k generalizing a with
  | zero => simpa [W] using h
  | succ k ih =>
    change a ∈ W k ∪ (W k).image (fun j => 2*3^k+j) at h
    rw [pow_succ]
    rcases Finset.mem_union.mp h with h|h
    · have := ih h
      omega
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
      have := ih hj
      omega

lemma step (k : ℕ) (f : ℕ → ℕ) :
    ∑ a ∈ W (k+1), f a = (∑ a ∈ W k, f a) + ∑ a ∈ W k, f (2*3^k+a) := by
  change ∑ a ∈ W k ∪ (W k).image (fun j => 2*3^k+j), f a = _
  rw [Finset.sum_union, Finset.sum_image]
  · intro a _ b _ h
    dsimp at h
    omega
  · rw [Finset.disjoint_left]
    intro a ha hm
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hm
    have := bound ha
    omega

lemma splitSum (n : ℕ) (f : ℕ → ℕ) :
    ∑ a ∈ W (5+n), f a = ∑ a ∈ W n, ∑ b ∈ W 5, f (243*a+b) := by
  induction n generalizing f with
  | zero => simp [W]
  | succ n ih =>
    rw [← Nat.add_assoc, step, step n, ih, ih]
    simp only [pow_add]
    refine congrArg (_ + ·) ?_
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    apply congrArg f
    ring

def C (n : ℕ) := ∑ a ∈ W n, if a%11 = 0 then 1 else 0

lemma recC (n : ℕ) : C (5+n) + C n = 2^n * 3 := by
  have card : (W n).card = 2^n := by
    induction n with
    | zero => simp [W]
    | succ n ih =>
      simpa [ih, pow_succ, mul_two] using step n (fun _ => 1)
  unfold C
  rw [splitSum, ← Finset.sum_add_distrib, ← card, ← smul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro a _
  have h := block ⟨a%11, Nat.mod_lt _ (by decide)⟩
  rw [Finset.card_filter] at h
  dsimp only at h
  simp_rw [show ∀ b : ℕ, (243*a+b)%11 = (a%11+b)%11 by intro b; omega]
  exact h

lemma formula (j : ℕ) : 11*C (10*j) = 32^(2*j) + 10 := by
  induction j with
  | zero => decide +kernel
  | succ j ih =>
    have h := recC (10*j)
    have g := recC (5+10*j)
    rw [pow_add, show 5+(5+10*j) = 10*(j+1) by ring] at g
    rw [show (2:ℕ)^(10*j) = 32^(2*j) by rw [pow_mul, pow_mul]; rfl] at h g
    rw [Nat.mul_succ 2, pow_add]
    norm_num at g ⊢
    omega

lemma grid (k q : ℕ) (hk : 0 < k) (hq : 0 < q) (he : q*11+1=3^k) :
    OMA.S_oeis_a388425.A368558 q = C k := by
  rw [ParallelA388425.periodic_digit_count k q 11 hk hq he]
  change ((Finset.range (q+1)).filter (fun i => i*11 ∈ W k)).card = _
  unfold C
  rw [← Finset.card_filter]
  apply Finset.card_bij (fun i _ => i*11)
  · intro i hi
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, by omega⟩
  · intro i _ j _ h
    omega
  · intro b hb
    obtain ⟨hw,hm⟩ := Finset.mem_filter.mp hb
    have := bound hw
    have e : b/11*11=b := by omega
    exact ⟨b/11, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by rwa [e]⟩, e⟩

end OMA.AuxStep

theorem OMA.solution : OMA.R_oeis_a388425_R1_H2_R2.H1 := by
  intro j hj
  have hmod : (3:ℕ)^10 ≡ 1 [MOD 11] := by decide
  have hp : (3:ℕ)^(10*j) ≡ 1 [MOD 11] := by
    rw [pow_mul]
    exact (hmod.pow j).trans (by norm_num)
  have h10 : (3:ℕ)^10 ≤ 3^(10*j) := Nat.pow_le_pow_right (by decide) (by omega)
  norm_num at h10
  change 3^(10*j) % 11 = 1 % 11 at hp
  rw [OMA.AuxStep.grid (10*j) _ (by omega) (by omega) (by omega)]
  have := OMA.AuxStep.formula j
  have hpos : 0 < (32:ℕ)^(2*j) := by positivity
  omega
