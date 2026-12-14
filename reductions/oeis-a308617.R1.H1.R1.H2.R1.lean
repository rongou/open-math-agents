import OMAReductions.R_oeis_a308617_R1_H1_R1
import Mathlib

-- Source: reductions/oeis-a308617.R1.H1.R1.lean
namespace OMA.R_oeis_a308617_R1_H1_R1_H2_R1

open Nat Finset OMA.S_oeis_a308617

private def Hits (p i : ℕ) : Finset ℕ :=
  (Icc (i / 2) (2 * i)).filter (fun x => p ∣ x ∧ a088387 x = p ∧
    ∀ t ∈ Icc (min i x) (max i x), ¬ t.Prime)

private def Exclude (C : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ p : ℕ, p.Prime → 8 < p → ∀ i ∈ ((Icc 1 p).lcm id).divisors,
    i.factorization p = 1 → a088387 i = p →
    ∀ x ∈ Hits p i, p^2 ∣ x → p^2 ≤ x → C p i x → (Hits p i).card ≤ 2

def H1 : Prop := Exclude (fun p i x => x + p ≤ i)

def H2 : Prop := Exclude (fun p i x => i + p ≤ x)

theorem main : H1 → H2 → OMA.R_oeis_a308617_R1_H1_R1.H2 := by
  intro left right p hp big i hi val seed x y z hx hy hz xy xz yz
  have triple : 2 < (Hits p i).card :=
    Finset.two_lt_card_iff.mpr ⟨x, y, z, hx, hy, hz, xy, xz, yz⟩
  have ip : p ∣ i := Nat.dvd_of_factorization_pos (by omega : i.factorization p ≠ 0)
  have one (w : ℕ) (hw : w ∈ Hits p i) : w.factorization p = 1 := by
    obtain ⟨_,hd,hlabel,_⟩ := Finset.mem_filter.mp hw
    have pos : 1 < w := by
      by_contra! small
      rw [a088387, if_pos small] at hlabel
      omega
    have nz : w ≠ 0 := by omega
    have lo := hp.factorization_pos_of_dvd nz hd
    by_contra ne
    have square : p^2 ∣ w := (hp.pow_dvd_iff_le_factorization nz).mpr (by omega)
    have lower := Nat.le_of_dvd (by omega : 0 < w) square
    have diff : w ≠ i := by intro h; subst w; exact ne val
    rcases lt_or_gt_of_ne diff with lt | gt
    · have gap := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) (Nat.dvd_sub ip hd)
      exact (not_le_of_gt triple) (left p hp big i hi val seed w hw square lower (by omega))
    · have gap := Nat.le_of_dvd (Nat.sub_pos_of_lt gt) (Nat.dvd_sub hd ip)
      exact (not_le_of_gt triple) (right p hp big i hi val seed w hw square lower (by omega))
  exact ⟨one x hx, one y hy, one z hz⟩

end OMA.R_oeis_a308617_R1_H1_R1_H2_R1
