import OMAReductions.R_Erdos396_erdos_396_R4_H2_R4_H2_R3_H1_R2_H2_R1
import Mathlib

open Finset
open scoped Classical

/- A power p^e with e ≥ 2 contains the square of d = p^(e/2), with
p^e ≤ d^3. It is enough to count large square divisors, without any
primality restriction. The reciprocal-square bound telescopes. -/
private lemma tail (D M : ℕ) (hD : 0<D) :
    D * (∑ i ∈ range M, M/(D+i+1)^2) ≤ M := by
  let q := fun i : ℕ => M/(D+i+1)^2
  have step (i : ℕ) :
      (q i:ℚ) ≤ (M:ℚ)/((D+i:ℕ):ℚ) - (M:ℚ)/((D+i+1:ℕ):ℚ) := by
    have bound : q i*(D+i)*(D+i+1) ≤ M := by
      rw [mul_assoc]
      apply le_trans _ (Nat.div_mul_le_self M ((D+i+1)^2))
      apply Nat.mul_le_mul_left (q i)
      rw [sq]
      exact Nat.mul_le_mul_right (D+i+1) (Nat.le_succ (D+i))
    have b : (q i:ℚ)*(D+i)*(D+i+1) ≤ M := by exact_mod_cast bound
    push_cast
    field_simp
    linarith
  have telescopes (k : ℕ) :
      ((∑ i ∈ range k, q i : ℕ):ℚ) + (M:ℚ)/((D+k:ℕ):ℚ) ≤ (M:ℚ)/D := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ,Nat.cast_add,← Nat.add_assoc]
      linarith only [ih,step k]
  have lower : (0:ℚ) ≤ (M:ℚ)/((D+M:ℕ):ℚ) := by positivity
  have up := (le_add_of_nonneg_right lower).trans (telescopes M)
  have h := (le_div_iff₀ (by positivity : (0:ℚ)<D)).mp up
  rw [mul_comm]
  exact_mod_cast h

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R4_H2_R3_H1_R2_H2_R1.H1 := by
  intro L c
  let D := 2*c*L+1
  have hD : 0<D := Nat.succ_pos _
  refine ⟨D^3,L,?_⟩
  intro N hN
  let M := N+L
  let hit (j i : ℕ) := (range N).filter fun x => (D+i+1)^2 ∣ x+j+1
  have few (j : ℕ) (hj : j ∈ range L) (i : ℕ) :
      (hit j i).card ≤ M / (D+i+1)^2 := by
    rw [← Nat.card_multiples]
    apply card_le_card_of_injOn (fun x => x+j)
    · intro x hx
      obtain ⟨hx,hd⟩ := mem_filter.mp (show x ∈ hit j i from hx)
      have := mem_range.mp hx
      have := mem_range.mp hj
      exact mem_filter.mpr ⟨mem_range.mpr (by dsimp [M];omega),hd⟩
    · exact fun _ _ _ _ e => Nat.add_right_cancel e
  let W := (range L).biUnion fun j => (range M).biUnion (hit j)
  have count : W.card ≤ L*(∑ i ∈ range M, M/(D+i+1)^2) := by
    apply card_biUnion_le.trans
    conv => rhs; rw [← card_range L,← smul_eq_mul,← sum_const]
    exact sum_le_sum fun j hj => card_biUnion_le.trans (sum_le_sum fun i _ => few j hj i)
  have small : c*W.card ≤ N := by
    have h := tail D M hD
    have mul := Nat.mul_le_mul_left c count
    have le := Nat.mul_le_mul_right (∑ i ∈ range M, M/(D+i+1)^2) (show 2*c*L ≤ D by simp [D])
    rw [mul_assoc, mul_assoc] at le
    dsimp only [M] at h le mul
    omega
  refine le_trans (Nat.mul_le_mul_left c (card_le_card ?_)) small
  intro x hx
  obtain ⟨hx,j,hj,p,e,hp,he,hb,div⟩ := mem_filter.mp hx
  let d := p^(e/2)
  have square : d^2 ∣ x+j+1 := by
    dsimp [d]
    rw [← pow_mul]
    exact (pow_dvd_pow p (by omega : e/2*2 ≤ e)).trans div
  have dlarge : D < d := by
    have high : p^e ≤ d^3 := by
      dsimp [d]
      rw [← pow_mul]
      exact Nat.pow_le_pow_right hp.pos (by omega)
    by_contra! le
    exact hb.not_ge (high.trans (Nat.pow_le_pow_left le _))
  have dsmall : d ≤ M := by
    have ll := Nat.le_of_dvd (by omega : 0 < x+j+1) square
    have l : d ≤ d^2 := Nat.le_self_pow (by decide) d
    have := mem_range.mp hx
    dsimp [M]; omega
  refine mem_biUnion.mpr ⟨j,mem_range.mpr hj,mem_biUnion.mpr
    ⟨d-D-1,mem_range.mpr (by omega),mem_filter.mpr ⟨hx,?_⟩⟩⟩
  rw [show D+(d-D-1)+1=d by omega]
  exact square
