import OMAReductions.R_oeis_a398603_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-!
# Comparing finite arithmetic progressions of sums of two squares

Credit: @connoranderson. The candidate endpoints and differences are the public
OEIS A093365 and A093366 data. The positive representations below are direct
integer certificates. For length at least 22, primes 3, 7, and 11 divide the
difference of every progression of sums of two squares. This permits the
remaining comparison to concentrate on axis squares.
-/

namespace OMA.R_oeis_a398603_R1_H1_R2

open OMA.S_oeis_a398603

private def endpoint : ℕ → ℕ
  | 13 => 2225
  | 14 => 2309
  | 15 => 2393
  | 16 => 2477
  | 17 => 2561
  | 18 => 2645
  | 19 => 2729
  | 20 => 2813
  | 21 => 2897
  | 22 => 71633
  | 23 => 479581
  | 24 => 664445
  | 25 => 685697
  | 26 => 1141625
  | 27 => 1184129
  | 28 => 4281133
  | 29 => 4344889
  | 30 => 4408645
  | 31 => 25371361
  | 32 => 26143825
  | 33 => 33344305
  | 34 => 852688273
  | 35 => 1138267241
  | 36 => 3106000349
  | 37 => 3131438993
  | _ => 0

private def difference : ℕ → ℕ
  | 13 => 84
  | 14 => 84
  | 15 => 84
  | 16 => 84
  | 17 => 84
  | 18 => 84
  | 19 => 84
  | 20 => 84
  | 21 => 84
  | 22 => 2772
  | 23 => 21252
  | 24 => 21252
  | 25 => 21252
  | 26 => 42504
  | 27 => 42504
  | 28 => 63756
  | 29 => 63756
  | 30 => 63756
  | 31 => 772464
  | 32 => 772464
  | 33 => 825132
  | 34 => 12517428
  | 35 => 25034856
  | 36 => 25438644
  | 37 => 25438644
  | _ => 0


private theorem primeSquare {p v : ℕ} (hp : p.Prime) (h3 : p % 4 = 3)
    (hv : P1 v) (hd : p ∣ v) : p^2 ∣ v := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,y,e⟩ := hv
  subst v
  have e : (x : ZMod p)^2 = -(y : ZMod p)^2 := by
    apply eq_neg_of_add_eq_zero_left
    simpa using (ZMod.natCast_eq_zero_iff _ _).2 hd
  have hx : (x : ZMod p) = 0 := by
    by_contra h
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq h e h3
  have hy : (y : ZMod p) = 0 := by
    by_contra h
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' h e h3
  obtain ⟨u, hu⟩ := (ZMod.natCast_eq_zero_iff _ _).1 hx
  obtain ⟨w, hw⟩ := (ZMod.natCast_eq_zero_iff _ _).1 hy
  exact ⟨u^2+w^2, by rw [hu,hw]; ring⟩

/-- A prime 3 modulo 4 divides the difference of every sufficiently long
arithmetic progression of sums of two squares. -/
theorem forcedDivisor {p a d n : ℕ} (hp : p.Prime) (h3 : p % 4 = 3)
    (hlen : 2*p ≤ n) (hs : ∀ i < n, P1 (a + i*d)) : p ∣ d := by
  let : Fact p.Prime := ⟨hp⟩
  by_contra hnd
  have hnz : (d : ZMod p) ≠ 0 := fun h => hnd ((ZMod.natCast_eq_zero_iff _ _).1 h)
  let j := (-(a : ZMod p)/(d : ZMod p)).val
  have hj : j < p := ZMod.val_lt _
  have first : p ∣ a+j*d := by
    apply (ZMod.natCast_eq_zero_iff _ _).1
    push_cast
    dsimp [j]
    rw [ZMod.natCast_zmod_val, div_mul_cancel₀ _ hnz, add_neg_cancel]
  have hrewrite : a+(j+p)*d = (a+j*d)+p*d := by ring
  have second : p ∣ a+(j+p)*d := by
    rw [hrewrite]
    exact dvd_add first (dvd_mul_right p d)
  have f := primeSquare hp h3 (hs j (by omega)) first
  have s := primeSquare hp h3 (hs (j+p) (by omega)) second
  rw [hrewrite] at s
  have residue := (Nat.dvd_add_right f).1 s
  rw [pow_two] at residue
  exact hnd (Nat.dvd_of_mul_dvd_mul_left hp.pos residue)

private theorem forwardRep {n m d : ℕ} (hlen : d*(n-1) ≤ m)
    (hrep : ∀ i < n, P1 (m - d*i)) : ∀ j < n, P1 (m-d*(n-1)+j*d) := by
  intro j hj
  have e : m-d*(n-1)+j*d = m-d*(n-1-j) := by
    rw [Nat.mul_sub d (n-1) j, Nat.mul_comm j d]
    have := Nat.mul_le_mul_left d (show j ≤ n-1 by omega)
    omega
  rw [e]
  exact hrep _ (by omega)

theorem stepMultiple {n m d : ℕ} (hn : 22 ≤ n) (hlen : d*(n-1) ≤ m)
    (hrep : ∀ i < n, P1 (m-d*i)) : 231 ∣ d := by
  have f := forwardRep hlen hrep
  have h3 := forcedDivisor (p:=3) (by decide) (by decide) (by omega : 2*3 ≤ n) f
  have h7 := forcedDivisor (p:=7) (by decide) (by decide) (by omega : 2*7 ≤ n) f
  have h11 := forcedDivisor (p:=11) (by decide) (by decide) (by omega : 2*11 ≤ n) f
  have h21 : 21 ∣ d := (by decide : Nat.Coprime 3 7).mul_dvd_of_dvd_of_dvd h3 h7
  exact (by decide : Nat.Coprime 21 11).mul_dvd_of_dvd_of_dvd h21 h11

private theorem upper13 : ∀ i < 13, P2 (2225 - 84*i) := by
  intro i hi
  interval_cases i
  · exact ⟨4, 47, by decide, by decide, by decide⟩
  · exact ⟨5, 46, by decide, by decide, by decide⟩
  · exact ⟨11, 44, by decide, by decide, by decide⟩
  · exact ⟨23, 38, by decide, by decide, by decide⟩
  · exact ⟨17, 40, by decide, by decide, by decide⟩
  · exact ⟨19, 38, by decide, by decide, by decide⟩
  · exact ⟨11, 40, by decide, by decide, by decide⟩
  · exact ⟨26, 31, by decide, by decide, by decide⟩
  · exact ⟨23, 32, by decide, by decide, by decide⟩
  · exact ⟨5, 38, by decide, by decide, by decide⟩
  · exact ⟨4, 37, by decide, by decide, by decide⟩
  · exact ⟨25, 26, by decide, by decide, by decide⟩
  · exact ⟨16, 31, by decide, by decide, by decide⟩

private theorem upper14 : ∀ i < 14, P2 (2309 - 84*i) := by
  intro i hi
  interval_cases i
  · exact ⟨10, 47, by decide, by decide, by decide⟩
  · exact ⟨4, 47, by decide, by decide, by decide⟩
  · exact ⟨5, 46, by decide, by decide, by decide⟩
  · exact ⟨11, 44, by decide, by decide, by decide⟩
  · exact ⟨23, 38, by decide, by decide, by decide⟩
  · exact ⟨17, 40, by decide, by decide, by decide⟩
  · exact ⟨19, 38, by decide, by decide, by decide⟩
  · exact ⟨11, 40, by decide, by decide, by decide⟩
  · exact ⟨26, 31, by decide, by decide, by decide⟩
  · exact ⟨23, 32, by decide, by decide, by decide⟩
  · exact ⟨5, 38, by decide, by decide, by decide⟩
  · exact ⟨4, 37, by decide, by decide, by decide⟩
  · exact ⟨25, 26, by decide, by decide, by decide⟩
  · exact ⟨16, 31, by decide, by decide, by decide⟩

private theorem upper15 : ∀ i < 15, P2 (2393 - 84*i) := by
  intro i hi
  interval_cases i
  · exact ⟨32, 37, by decide, by decide, by decide⟩
  · exact ⟨10, 47, by decide, by decide, by decide⟩
  · exact ⟨4, 47, by decide, by decide, by decide⟩
  · exact ⟨5, 46, by decide, by decide, by decide⟩
  · exact ⟨11, 44, by decide, by decide, by decide⟩
  · exact ⟨23, 38, by decide, by decide, by decide⟩
  · exact ⟨17, 40, by decide, by decide, by decide⟩
  · exact ⟨19, 38, by decide, by decide, by decide⟩
  · exact ⟨11, 40, by decide, by decide, by decide⟩
  · exact ⟨26, 31, by decide, by decide, by decide⟩
  · exact ⟨23, 32, by decide, by decide, by decide⟩
  · exact ⟨5, 38, by decide, by decide, by decide⟩
  · exact ⟨4, 37, by decide, by decide, by decide⟩
  · exact ⟨25, 26, by decide, by decide, by decide⟩
  · exact ⟨16, 31, by decide, by decide, by decide⟩

private theorem upper16 : ∀ i < 16, P2 (2477 - 84*i) := by
  intro i hi
  interval_cases i
  · exact ⟨19, 46, by decide, by decide, by decide⟩
  · exact ⟨32, 37, by decide, by decide, by decide⟩
  · exact ⟨10, 47, by decide, by decide, by decide⟩
  · exact ⟨4, 47, by decide, by decide, by decide⟩
  · exact ⟨5, 46, by decide, by decide, by decide⟩
  · exact ⟨11, 44, by decide, by decide, by decide⟩
  · exact ⟨23, 38, by decide, by decide, by decide⟩
  · exact ⟨17, 40, by decide, by decide, by decide⟩
  · exact ⟨19, 38, by decide, by decide, by decide⟩
  · exact ⟨11, 40, by decide, by decide, by decide⟩
  · exact ⟨26, 31, by decide, by decide, by decide⟩
  · exact ⟨23, 32, by decide, by decide, by decide⟩
  · exact ⟨5, 38, by decide, by decide, by decide⟩
  · exact ⟨4, 37, by decide, by decide, by decide⟩
  · exact ⟨25, 26, by decide, by decide, by decide⟩
  · exact ⟨16, 31, by decide, by decide, by decide⟩

private theorem upper17 : ∀ i < 17, P2 (2561 - 84*i) := by
  intro i hi
  interval_cases i
  · exact ⟨25, 44, by decide, by decide, by decide⟩
  · exact ⟨19, 46, by decide, by decide, by decide⟩
  · exact ⟨32, 37, by decide, by decide, by decide⟩
  · exact ⟨10, 47, by decide, by decide, by decide⟩
  · exact ⟨4, 47, by decide, by decide, by decide⟩
  · exact ⟨5, 46, by decide, by decide, by decide⟩
  · exact ⟨11, 44, by decide, by decide, by decide⟩
  · exact ⟨23, 38, by decide, by decide, by decide⟩
  · exact ⟨17, 40, by decide, by decide, by decide⟩
  · exact ⟨19, 38, by decide, by decide, by decide⟩
  · exact ⟨11, 40, by decide, by decide, by decide⟩
  · exact ⟨26, 31, by decide, by decide, by decide⟩
  · exact ⟨23, 32, by decide, by decide, by decide⟩
  · exact ⟨5, 38, by decide, by decide, by decide⟩
  · exact ⟨4, 37, by decide, by decide, by decide⟩
  · exact ⟨25, 26, by decide, by decide, by decide⟩
  · exact ⟨16, 31, by decide, by decide, by decide⟩

private theorem upper18 : ∀ i < 18, P2 (2645 - 84*i) := by
  intro i hi
  interval_cases i
  · exact ⟨23, 46, by decide, by decide, by decide⟩
  · exact ⟨25, 44, by decide, by decide, by decide⟩
  · exact ⟨19, 46, by decide, by decide, by decide⟩
  · exact ⟨32, 37, by decide, by decide, by decide⟩
  · exact ⟨10, 47, by decide, by decide, by decide⟩
  · exact ⟨4, 47, by decide, by decide, by decide⟩
  · exact ⟨5, 46, by decide, by decide, by decide⟩
  · exact ⟨11, 44, by decide, by decide, by decide⟩
  · exact ⟨23, 38, by decide, by decide, by decide⟩
  · exact ⟨17, 40, by decide, by decide, by decide⟩
  · exact ⟨19, 38, by decide, by decide, by decide⟩
  · exact ⟨11, 40, by decide, by decide, by decide⟩
  · exact ⟨26, 31, by decide, by decide, by decide⟩
  · exact ⟨23, 32, by decide, by decide, by decide⟩
  · exact ⟨5, 38, by decide, by decide, by decide⟩
  · exact ⟨4, 37, by decide, by decide, by decide⟩
  · exact ⟨25, 26, by decide, by decide, by decide⟩
  · exact ⟨16, 31, by decide, by decide, by decide⟩

private theorem upper19 : ∀ i < 19, P2 (2729 - 84*i) := by
  intro i hi
  interval_cases i
  · exact ⟨5, 52, by decide, by decide, by decide⟩
  · exact ⟨23, 46, by decide, by decide, by decide⟩
  · exact ⟨25, 44, by decide, by decide, by decide⟩
  · exact ⟨19, 46, by decide, by decide, by decide⟩
  · exact ⟨32, 37, by decide, by decide, by decide⟩
  · exact ⟨10, 47, by decide, by decide, by decide⟩
  · exact ⟨4, 47, by decide, by decide, by decide⟩
  · exact ⟨5, 46, by decide, by decide, by decide⟩
  · exact ⟨11, 44, by decide, by decide, by decide⟩
  · exact ⟨23, 38, by decide, by decide, by decide⟩
  · exact ⟨17, 40, by decide, by decide, by decide⟩
  · exact ⟨19, 38, by decide, by decide, by decide⟩
  · exact ⟨11, 40, by decide, by decide, by decide⟩
  · exact ⟨26, 31, by decide, by decide, by decide⟩
  · exact ⟨23, 32, by decide, by decide, by decide⟩
  · exact ⟨5, 38, by decide, by decide, by decide⟩
  · exact ⟨4, 37, by decide, by decide, by decide⟩
  · exact ⟨25, 26, by decide, by decide, by decide⟩
  · exact ⟨16, 31, by decide, by decide, by decide⟩

private theorem upper20 : ∀ i < 20, P2 (2813 - 84*i) := by
  intro i hi
  interval_cases i
  · exact ⟨2, 53, by decide, by decide, by decide⟩
  · exact ⟨5, 52, by decide, by decide, by decide⟩
  · exact ⟨23, 46, by decide, by decide, by decide⟩
  · exact ⟨25, 44, by decide, by decide, by decide⟩
  · exact ⟨19, 46, by decide, by decide, by decide⟩
  · exact ⟨32, 37, by decide, by decide, by decide⟩
  · exact ⟨10, 47, by decide, by decide, by decide⟩
  · exact ⟨4, 47, by decide, by decide, by decide⟩
  · exact ⟨5, 46, by decide, by decide, by decide⟩
  · exact ⟨11, 44, by decide, by decide, by decide⟩
  · exact ⟨23, 38, by decide, by decide, by decide⟩
  · exact ⟨17, 40, by decide, by decide, by decide⟩
  · exact ⟨19, 38, by decide, by decide, by decide⟩
  · exact ⟨11, 40, by decide, by decide, by decide⟩
  · exact ⟨26, 31, by decide, by decide, by decide⟩
  · exact ⟨23, 32, by decide, by decide, by decide⟩
  · exact ⟨5, 38, by decide, by decide, by decide⟩
  · exact ⟨4, 37, by decide, by decide, by decide⟩
  · exact ⟨25, 26, by decide, by decide, by decide⟩
  · exact ⟨16, 31, by decide, by decide, by decide⟩

private theorem upper21 : ∀ i < 21, P2 (2897 - 84*i) := by
  intro i hi
  interval_cases i
  · exact ⟨31, 44, by decide, by decide, by decide⟩
  · exact ⟨2, 53, by decide, by decide, by decide⟩
  · exact ⟨5, 52, by decide, by decide, by decide⟩
  · exact ⟨23, 46, by decide, by decide, by decide⟩
  · exact ⟨25, 44, by decide, by decide, by decide⟩
  · exact ⟨19, 46, by decide, by decide, by decide⟩
  · exact ⟨32, 37, by decide, by decide, by decide⟩
  · exact ⟨10, 47, by decide, by decide, by decide⟩
  · exact ⟨4, 47, by decide, by decide, by decide⟩
  · exact ⟨5, 46, by decide, by decide, by decide⟩
  · exact ⟨11, 44, by decide, by decide, by decide⟩
  · exact ⟨23, 38, by decide, by decide, by decide⟩
  · exact ⟨17, 40, by decide, by decide, by decide⟩
  · exact ⟨19, 38, by decide, by decide, by decide⟩
  · exact ⟨11, 40, by decide, by decide, by decide⟩
  · exact ⟨26, 31, by decide, by decide, by decide⟩
  · exact ⟨23, 32, by decide, by decide, by decide⟩
  · exact ⟨5, 38, by decide, by decide, by decide⟩
  · exact ⟨4, 37, by decide, by decide, by decide⟩
  · exact ⟨25, 26, by decide, by decide, by decide⟩
  · exact ⟨16, 31, by decide, by decide, by decide⟩

private theorem upper22 : ∀ i < 22, P2 (71633 - 2772*i) := by
  intro i hi
  interval_cases i
  · exact ⟨148, 223, by decide, by decide, by decide⟩
  · exact ⟨94, 245, by decide, by decide, by decide⟩
  · exact ⟨133, 220, by decide, by decide, by decide⟩
  · exact ⟨154, 199, by decide, by decide, by decide⟩
  · exact ⟨104, 223, by decide, by decide, by decide⟩
  · exact ⟨157, 182, by decide, by decide, by decide⟩
  · exact ⟨155, 176, by decide, by decide, by decide⟩
  · exact ⟨50, 223, by decide, by decide, by decide⟩
  · exact ⟨76, 209, by decide, by decide, by decide⟩
  · exact ⟨74, 203, by decide, by decide, by decide⟩
  · exact ⟨52, 203, by decide, by decide, by decide⟩
  · exact ⟨71, 190, by decide, by decide, by decide⟩
  · exact ⟨55, 188, by decide, by decide, by decide⟩
  · exact ⟨109, 154, by decide, by decide, by decide⟩
  · exact ⟨8, 181, by decide, by decide, by decide⟩
  · exact ⟨98, 143, by decide, by decide, by decide⟩
  · exact ⟨41, 160, by decide, by decide, by decide⟩
  · exact ⟨22, 155, by decide, by decide, by decide⟩
  · exact ⟨91, 116, by decide, by decide, by decide⟩
  · exact ⟨14, 137, by decide, by decide, by decide⟩
  · exact ⟨8, 127, by decide, by decide, by decide⟩
  · exact ⟨14, 115, by decide, by decide, by decide⟩

private theorem upper23 : ∀ i < 23, P2 (479581 - 21252*i) := by
  intro i hi
  interval_cases i
  · exact ⟨59, 690, by decide, by decide, by decide⟩
  · exact ⟨52, 675, by decide, by decide, by decide⟩
  · exact ⟨126, 649, by decide, by decide, by decide⟩
  · exact ⟨33, 644, by decide, by decide, by decide⟩
  · exact ⟨38, 627, by decide, by decide, by decide⟩
  · exact ⟨235, 564, by decide, by decide, by decide⟩
  · exact ⟨63, 590, by decide, by decide, by decide⟩
  · exact ⟨84, 569, by decide, by decide, by decide⟩
  · exact ⟨107, 546, by decide, by decide, by decide⟩
  · exact ⟨312, 437, by decide, by decide, by decide⟩
  · exact ⟨105, 506, by decide, by decide, by decide⟩
  · exact ⟨28, 495, by decide, by decide, by decide⟩
  · exact ⟨291, 374, by decide, by decide, by decide⟩
  · exact ⟨51, 448, by decide, by decide, by decide⟩
  · exact ⟨63, 422, by decide, by decide, by decide⟩
  · exact ⟨40, 399, by decide, by decide, by decide⟩
  · exact ⟨110, 357, by decide, by decide, by decide⟩
  · exact ⟨224, 261, by decide, by decide, by decide⟩
  · exact ⟨18, 311, by decide, by decide, by decide⟩
  · exact ⟨63, 268, by decide, by decide, by decide⟩
  · exact ⟨150, 179, by decide, by decide, by decide⟩
  · exact ⟨117, 140, by decide, by decide, by decide⟩
  · exact ⟨74, 81, by decide, by decide, by decide⟩

private theorem upper24 : ∀ i < 24, P2 (664445 - 21252*i) := by
  intro i hi
  interval_cases i
  · exact ⟨43, 814, by decide, by decide, by decide⟩
  · exact ⟨467, 652, by decide, by decide, by decide⟩
  · exact ⟨146, 775, by decide, by decide, by decide⟩
  · exact ⟨8, 775, by decide, by decide, by decide⟩
  · exact ⟨454, 611, by decide, by decide, by decide⟩
  · exact ⟨316, 677, by decide, by decide, by decide⟩
  · exact ⟨223, 698, by decide, by decide, by decide⟩
  · exact ⟨55, 716, by decide, by decide, by decide⟩
  · exact ⟨85, 698, by decide, by decide, by decide⟩
  · exact ⟨316, 611, by decide, by decide, by decide⟩
  · exact ⟨55, 670, by decide, by decide, by decide⟩
  · exact ⟨247, 608, by decide, by decide, by decide⟩
  · exact ⟨190, 611, by decide, by decide, by decide⟩
  · exact ⟨355, 512, by decide, by decide, by decide⟩
  · exact ⟨401, 454, by decide, by decide, by decide⟩
  · exact ⟨76, 583, by decide, by decide, by decide⟩
  · exact ⟨187, 538, by decide, by decide, by decide⟩
  · exact ⟨85, 544, by decide, by decide, by decide⟩
  · exact ⟨170, 503, by decide, by decide, by decide⟩
  · exact ⟨121, 496, by decide, by decide, by decide⟩
  · exact ⟨146, 467, by decide, by decide, by decide⟩
  · exact ⟨8, 467, by decide, by decide, by decide⟩
  · exact ⟨190, 401, by decide, by decide, by decide⟩
  · exact ⟨100, 407, by decide, by decide, by decide⟩

private theorem upper25 : ∀ i < 25, P2 (685697 - 21252*i) := by
  intro i hi
  interval_cases i
  · exact ⟨289, 776, by decide, by decide, by decide⟩
  · exact ⟨43, 814, by decide, by decide, by decide⟩
  · exact ⟨467, 652, by decide, by decide, by decide⟩
  · exact ⟨146, 775, by decide, by decide, by decide⟩
  · exact ⟨8, 775, by decide, by decide, by decide⟩
  · exact ⟨454, 611, by decide, by decide, by decide⟩
  · exact ⟨316, 677, by decide, by decide, by decide⟩
  · exact ⟨223, 698, by decide, by decide, by decide⟩
  · exact ⟨55, 716, by decide, by decide, by decide⟩
  · exact ⟨85, 698, by decide, by decide, by decide⟩
  · exact ⟨316, 611, by decide, by decide, by decide⟩
  · exact ⟨55, 670, by decide, by decide, by decide⟩
  · exact ⟨247, 608, by decide, by decide, by decide⟩
  · exact ⟨190, 611, by decide, by decide, by decide⟩
  · exact ⟨355, 512, by decide, by decide, by decide⟩
  · exact ⟨401, 454, by decide, by decide, by decide⟩
  · exact ⟨76, 583, by decide, by decide, by decide⟩
  · exact ⟨187, 538, by decide, by decide, by decide⟩
  · exact ⟨85, 544, by decide, by decide, by decide⟩
  · exact ⟨170, 503, by decide, by decide, by decide⟩
  · exact ⟨121, 496, by decide, by decide, by decide⟩
  · exact ⟨146, 467, by decide, by decide, by decide⟩
  · exact ⟨8, 467, by decide, by decide, by decide⟩
  · exact ⟨190, 401, by decide, by decide, by decide⟩
  · exact ⟨100, 407, by decide, by decide, by decide⟩

private theorem upper26 : ∀ i < 26, P2 (1141625 - 42504*i) := by
  intro i hi
  interval_cases i
  · exact ⟨56, 1067, by decide, by decide, by decide⟩
  · exact ⟨140, 1039, by decide, by decide, by decide⟩
  · exact ⟨704, 749, by decide, by decide, by decide⟩
  · exact ⟨8, 1007, by decide, by decide, by decide⟩
  · exact ⟨547, 820, by decide, by decide, by decide⟩
  · exact ⟨151, 952, by decide, by decide, by decide⟩
  · exact ⟨176, 925, by decide, by decide, by decide⟩
  · exact ⟨71, 916, by decide, by decide, by decide⟩
  · exact ⟨77, 892, by decide, by decide, by decide⟩
  · exact ⟨308, 815, by decide, by decide, by decide⟩
  · exact ⟨133, 836, by decide, by decide, by decide⟩
  · exact ⟨41, 820, by decide, by decide, by decide⟩
  · exact ⟨539, 584, by decide, by decide, by decide⟩
  · exact ⟨28, 767, by decide, by decide, by decide⟩
  · exact ⟨188, 715, by decide, by decide, by decide⟩
  · exact ⟨217, 676, by decide, by decide, by decide⟩
  · exact ⟨280, 619, by decide, by decide, by decide⟩
  · exact ⟨199, 616, by decide, by decide, by decide⟩
  · exact ⟨28, 613, by decide, by decide, by decide⟩
  · exact ⟨143, 560, by decide, by decide, by decide⟩
  · exact ⟨32, 539, by decide, by decide, by decide⟩
  · exact ⟨55, 496, by decide, by decide, by decide⟩
  · exact ⟨56, 451, by decide, by decide, by decide⟩
  · exact ⟨148, 377, by decide, by decide, by decide⟩
  · exact ⟨77, 340, by decide, by decide, by decide⟩
  · exact ⟨8, 281, by decide, by decide, by decide⟩

private theorem upper27 : ∀ i < 27, P2 (1184129 - 42504*i) := by
  intro i hi
  interval_cases i
  · exact ⟨473, 980, by decide, by decide, by decide⟩
  · exact ⟨56, 1067, by decide, by decide, by decide⟩
  · exact ⟨140, 1039, by decide, by decide, by decide⟩
  · exact ⟨704, 749, by decide, by decide, by decide⟩
  · exact ⟨8, 1007, by decide, by decide, by decide⟩
  · exact ⟨547, 820, by decide, by decide, by decide⟩
  · exact ⟨151, 952, by decide, by decide, by decide⟩
  · exact ⟨176, 925, by decide, by decide, by decide⟩
  · exact ⟨71, 916, by decide, by decide, by decide⟩
  · exact ⟨77, 892, by decide, by decide, by decide⟩
  · exact ⟨308, 815, by decide, by decide, by decide⟩
  · exact ⟨133, 836, by decide, by decide, by decide⟩
  · exact ⟨41, 820, by decide, by decide, by decide⟩
  · exact ⟨539, 584, by decide, by decide, by decide⟩
  · exact ⟨28, 767, by decide, by decide, by decide⟩
  · exact ⟨188, 715, by decide, by decide, by decide⟩
  · exact ⟨217, 676, by decide, by decide, by decide⟩
  · exact ⟨280, 619, by decide, by decide, by decide⟩
  · exact ⟨199, 616, by decide, by decide, by decide⟩
  · exact ⟨28, 613, by decide, by decide, by decide⟩
  · exact ⟨143, 560, by decide, by decide, by decide⟩
  · exact ⟨32, 539, by decide, by decide, by decide⟩
  · exact ⟨55, 496, by decide, by decide, by decide⟩
  · exact ⟨56, 451, by decide, by decide, by decide⟩
  · exact ⟨148, 377, by decide, by decide, by decide⟩
  · exact ⟨77, 340, by decide, by decide, by decide⟩
  · exact ⟨8, 281, by decide, by decide, by decide⟩

private theorem upper28 : ∀ i < 28, P2 (4281133 - 63756*i) := by
  intro i hi
  interval_cases i
  · exact ⟨738, 1933, by decide, by decide, by decide⟩
  · exact ⟨304, 2031, by decide, by decide, by decide⟩
  · exact ⟨711, 1910, by decide, by decide, by decide⟩
  · exact ⟨349, 1992, by decide, by decide, by decide⟩
  · exact ⟨78, 2005, by decide, by decide, by decide⟩
  · exact ⟨232, 1977, by decide, by decide, by decide⟩
  · exact ⟨1086, 1649, by decide, by decide, by decide⟩
  · exact ⟨965, 1704, by decide, by decide, by decide⟩
  · exact ⟨186, 1933, by decide, by decide, by decide⟩
  · exact ⟨1145, 1548, by decide, by decide, by decide⟩
  · exact ⟨722, 1767, by decide, by decide, by decide⟩
  · exact ⟨531, 1816, by decide, by decide, by decide⟩
  · exact ⟨619, 1770, by decide, by decide, by decide⟩
  · exact ⟨87, 1856, by decide, by decide, by decide⟩
  · exact ⟨718, 1695, by decide, by decide, by decide⟩
  · exact ⟨272, 1803, by decide, by decide, by decide⟩
  · exact ⟨246, 1789, by decide, by decide, by decide⟩
  · exact ⟨216, 1775, by decide, by decide, by decide⟩
  · exact ⟨25, 1770, by decide, by decide, by decide⟩
  · exact ⟨925, 1488, by decide, by decide, by decide⟩
  · exact ⟨507, 1658, by decide, by decide, by decide⟩
  · exact ⟨1044, 1361, by decide, by decide, by decide⟩
  · exact ⟨74, 1695, by decide, by decide, by decide⟩
  · exact ⟨389, 1632, by decide, by decide, by decide⟩
  · exact ⟨45, 1658, by decide, by decide, by decide⟩
  · exact ⟨668, 1497, by decide, by decide, by decide⟩
  · exact ⟨186, 1609, by decide, by decide, by decide⟩
  · exact ⟨1011, 1240, by decide, by decide, by decide⟩

private theorem upper29 : ∀ i < 29, P2 (4344889 - 63756*i) := by
  intro i hi
  interval_cases i
  · exact ⟨780, 1933, by decide, by decide, by decide⟩
  · exact ⟨738, 1933, by decide, by decide, by decide⟩
  · exact ⟨304, 2031, by decide, by decide, by decide⟩
  · exact ⟨711, 1910, by decide, by decide, by decide⟩
  · exact ⟨349, 1992, by decide, by decide, by decide⟩
  · exact ⟨78, 2005, by decide, by decide, by decide⟩
  · exact ⟨232, 1977, by decide, by decide, by decide⟩
  · exact ⟨1086, 1649, by decide, by decide, by decide⟩
  · exact ⟨965, 1704, by decide, by decide, by decide⟩
  · exact ⟨186, 1933, by decide, by decide, by decide⟩
  · exact ⟨1145, 1548, by decide, by decide, by decide⟩
  · exact ⟨722, 1767, by decide, by decide, by decide⟩
  · exact ⟨531, 1816, by decide, by decide, by decide⟩
  · exact ⟨619, 1770, by decide, by decide, by decide⟩
  · exact ⟨87, 1856, by decide, by decide, by decide⟩
  · exact ⟨718, 1695, by decide, by decide, by decide⟩
  · exact ⟨272, 1803, by decide, by decide, by decide⟩
  · exact ⟨246, 1789, by decide, by decide, by decide⟩
  · exact ⟨216, 1775, by decide, by decide, by decide⟩
  · exact ⟨25, 1770, by decide, by decide, by decide⟩
  · exact ⟨925, 1488, by decide, by decide, by decide⟩
  · exact ⟨507, 1658, by decide, by decide, by decide⟩
  · exact ⟨1044, 1361, by decide, by decide, by decide⟩
  · exact ⟨74, 1695, by decide, by decide, by decide⟩
  · exact ⟨389, 1632, by decide, by decide, by decide⟩
  · exact ⟨45, 1658, by decide, by decide, by decide⟩
  · exact ⟨668, 1497, by decide, by decide, by decide⟩
  · exact ⟨186, 1609, by decide, by decide, by decide⟩
  · exact ⟨1011, 1240, by decide, by decide, by decide⟩

private theorem upper30 : ∀ i < 30, P2 (4408645 - 63756*i) := by
  intro i hi
  interval_cases i
  · exact ⟨106, 2097, by decide, by decide, by decide⟩
  · exact ⟨780, 1933, by decide, by decide, by decide⟩
  · exact ⟨738, 1933, by decide, by decide, by decide⟩
  · exact ⟨304, 2031, by decide, by decide, by decide⟩
  · exact ⟨711, 1910, by decide, by decide, by decide⟩
  · exact ⟨349, 1992, by decide, by decide, by decide⟩
  · exact ⟨78, 2005, by decide, by decide, by decide⟩
  · exact ⟨232, 1977, by decide, by decide, by decide⟩
  · exact ⟨1086, 1649, by decide, by decide, by decide⟩
  · exact ⟨965, 1704, by decide, by decide, by decide⟩
  · exact ⟨186, 1933, by decide, by decide, by decide⟩
  · exact ⟨1145, 1548, by decide, by decide, by decide⟩
  · exact ⟨722, 1767, by decide, by decide, by decide⟩
  · exact ⟨531, 1816, by decide, by decide, by decide⟩
  · exact ⟨619, 1770, by decide, by decide, by decide⟩
  · exact ⟨87, 1856, by decide, by decide, by decide⟩
  · exact ⟨718, 1695, by decide, by decide, by decide⟩
  · exact ⟨272, 1803, by decide, by decide, by decide⟩
  · exact ⟨246, 1789, by decide, by decide, by decide⟩
  · exact ⟨216, 1775, by decide, by decide, by decide⟩
  · exact ⟨25, 1770, by decide, by decide, by decide⟩
  · exact ⟨925, 1488, by decide, by decide, by decide⟩
  · exact ⟨507, 1658, by decide, by decide, by decide⟩
  · exact ⟨1044, 1361, by decide, by decide, by decide⟩
  · exact ⟨74, 1695, by decide, by decide, by decide⟩
  · exact ⟨389, 1632, by decide, by decide, by decide⟩
  · exact ⟨45, 1658, by decide, by decide, by decide⟩
  · exact ⟨668, 1497, by decide, by decide, by decide⟩
  · exact ⟨186, 1609, by decide, by decide, by decide⟩
  · exact ⟨1011, 1240, by decide, by decide, by decide⟩

private theorem upper31 : ∀ i < 31, P2 (25371361 - 772464*i) := by
  intro i hi
  interval_cases i
  · exact ⟨1860, 4681, by decide, by decide, by decide⟩
  · exact ⟨3444, 3569, by decide, by decide, by decide⟩
  · exact ⟨2448, 4223, by decide, by decide, by decide⟩
  · exact ⟨2305, 4212, by decide, by decide, by decide⟩
  · exact ⟨112, 4719, by decide, by decide, by decide⟩
  · exact ⟨2304, 4025, by decide, by decide, by decide⟩
  · exact ⟨2169, 4004, by decide, by decide, by decide⟩
  · exact ⟨33, 4468, by decide, by decide, by decide⟩
  · exact ⟨335, 4368, by decide, by decide, by decide⟩
  · exact ⟨496, 4263, by decide, by decide, by decide⟩
  · exact ⟨364, 4185, by decide, by decide, by decide⟩
  · exact ⟨1001, 3984, by decide, by decide, by decide⟩
  · exact ⟨2532, 3113, by decide, by decide, by decide⟩
  · exact ⟨2760, 2777, by decide, by decide, by decide⟩
  · exact ⟨852, 3719, by decide, by decide, by decide⟩
  · exact ⟨1545, 3376, by decide, by decide, by decide⟩
  · exact ⟨1876, 3081, by decide, by decide, by decide⟩
  · exact ⟨1127, 3312, by decide, by decide, by decide⟩
  · exact ⟨1945, 2772, by decide, by decide, by decide⟩
  · exact ⟨924, 3137, by decide, by decide, by decide⟩
  · exact ⟨1080, 2959, by decide, by decide, by decide⟩
  · exact ⟨71, 3024, by decide, by decide, by decide⟩
  · exact ⟨1913, 2172, by decide, by decide, by decide⟩
  · exact ⟨1640, 2217, by decide, by decide, by decide⟩
  · exact ⟨649, 2532, by decide, by decide, by decide⟩
  · exact ⟨985, 2256, by decide, by decide, by decide⟩
  · exact ⟨831, 2144, by decide, by decide, by decide⟩
  · exact ⟨233, 2112, by decide, by decide, by decide⟩
  · exact ⟨945, 1688, by decide, by decide, by decide⟩
  · exact ⟨264, 1703, by decide, by decide, by decide⟩
  · exact ⟨100, 1479, by decide, by decide, by decide⟩

private theorem upper32 : ∀ i < 32, P2 (26143825 - 772464*i) := by
  intro i hi
  interval_cases i
  · exact ⟨516, 5087, by decide, by decide, by decide⟩
  · exact ⟨1860, 4681, by decide, by decide, by decide⟩
  · exact ⟨3444, 3569, by decide, by decide, by decide⟩
  · exact ⟨2448, 4223, by decide, by decide, by decide⟩
  · exact ⟨2305, 4212, by decide, by decide, by decide⟩
  · exact ⟨112, 4719, by decide, by decide, by decide⟩
  · exact ⟨2304, 4025, by decide, by decide, by decide⟩
  · exact ⟨2169, 4004, by decide, by decide, by decide⟩
  · exact ⟨33, 4468, by decide, by decide, by decide⟩
  · exact ⟨335, 4368, by decide, by decide, by decide⟩
  · exact ⟨496, 4263, by decide, by decide, by decide⟩
  · exact ⟨364, 4185, by decide, by decide, by decide⟩
  · exact ⟨1001, 3984, by decide, by decide, by decide⟩
  · exact ⟨2532, 3113, by decide, by decide, by decide⟩
  · exact ⟨2760, 2777, by decide, by decide, by decide⟩
  · exact ⟨852, 3719, by decide, by decide, by decide⟩
  · exact ⟨1545, 3376, by decide, by decide, by decide⟩
  · exact ⟨1876, 3081, by decide, by decide, by decide⟩
  · exact ⟨1127, 3312, by decide, by decide, by decide⟩
  · exact ⟨1945, 2772, by decide, by decide, by decide⟩
  · exact ⟨924, 3137, by decide, by decide, by decide⟩
  · exact ⟨1080, 2959, by decide, by decide, by decide⟩
  · exact ⟨71, 3024, by decide, by decide, by decide⟩
  · exact ⟨1913, 2172, by decide, by decide, by decide⟩
  · exact ⟨1640, 2217, by decide, by decide, by decide⟩
  · exact ⟨649, 2532, by decide, by decide, by decide⟩
  · exact ⟨985, 2256, by decide, by decide, by decide⟩
  · exact ⟨831, 2144, by decide, by decide, by decide⟩
  · exact ⟨233, 2112, by decide, by decide, by decide⟩
  · exact ⟨945, 1688, by decide, by decide, by decide⟩
  · exact ⟨264, 1703, by decide, by decide, by decide⟩
  · exact ⟨100, 1479, by decide, by decide, by decide⟩

private theorem upper33 : ∀ i < 33, P2 (33344305 - 825132*i) := by
  intro i hi
  interval_cases i
  · exact ⟨1692, 5521, by decide, by decide, by decide⟩
  · exact ⟨1087, 5598, by decide, by decide, by decide⟩
  · exact ⟨2595, 4996, by decide, by decide, by decide⟩
  · exact ⟨1395, 5378, by decide, by decide, by decide⟩
  · exact ⟨156, 5479, by decide, by decide, by decide⟩
  · exact ⟨1198, 5271, by decide, by decide, by decide⟩
  · exact ⟨77, 5328, by decide, by decide, by decide⟩
  · exact ⟨2059, 4830, by decide, by decide, by decide⟩
  · exact ⟨343, 5160, by decide, by decide, by decide⟩
  · exact ⟨1274, 4929, by decide, by decide, by decide⟩
  · exact ⟨2091, 4552, by decide, by decide, by decide⟩
  · exact ⟨1027, 4818, by decide, by decide, by decide⟩
  · exact ⟨2345, 4236, by decide, by decide, by decide⟩
  · exact ⟨758, 4695, by decide, by decide, by decide⟩
  · exact ⟨604, 4629, by decide, by decide, by decide⟩
  · exact ⟨581, 4542, by decide, by decide, by decide⟩
  · exact ⟨7, 4488, by decide, by decide, by decide⟩
  · exact ⟨2015, 3906, by decide, by decide, by decide⟩
  · exact ⟨923, 4200, by decide, by decide, by decide⟩
  · exact ⟨691, 4146, by decide, by decide, by decide⟩
  · exact ⟨84, 4103, by decide, by decide, by decide⟩
  · exact ⟨23, 4002, by decide, by decide, by decide⟩
  · exact ⟨2576, 2925, by decide, by decide, by decide⟩
  · exact ⟨2485, 2862, by decide, by decide, by decide⟩
  · exact ⟨1076, 3519, by decide, by decide, by decide⟩
  · exact ⟨1233, 3346, by decide, by decide, by decide⟩
  · exact ⟨1252, 3213, by decide, by decide, by decide⟩
  · exact ⟨1750, 2829, by decide, by decide, by decide⟩
  · exact ⟨1353, 2900, by decide, by decide, by decide⟩
  · exact ⟨946, 2919, by decide, by decide, by decide⟩
  · exact ⟨131, 2928, by decide, by decide, by decide⟩
  · exact ⟨362, 2763, by decide, by decide, by decide⟩
  · exact ⟨1041, 2420, by decide, by decide, by decide⟩

private theorem upper34 : ∀ i < 34, P2 (852688273 - 12517428*i) := by
  intro i hi
  interval_cases i
  · exact ⟨16383, 24172, by decide, by decide, by decide⟩
  · exact ⟨522, 28981, by decide, by decide, by decide⟩
  · exact ⟨10419, 26816, by decide, by decide, by decide⟩
  · exact ⟨183, 28550, by decide, by decide, by decide⟩
  · exact ⟨6969, 27460, by decide, by decide, by decide⟩
  · exact ⟨5517, 27562, by decide, by decide, by decide⟩
  · exact ⟨2019, 27812, by decide, by decide, by decide⟩
  · exact ⟨774, 27649, by decide, by decide, by decide⟩
  · exact ⟨185, 27432, by decide, by decide, by decide⟩
  · exact ⟨12645, 24086, by decide, by decide, by decide⟩
  · exact ⟨3907, 26688, by decide, by decide, by decide⟩
  · exact ⟨9607, 24954, by decide, by decide, by decide⟩
  · exact ⟨9201, 24856, by decide, by decide, by decide⟩
  · exact ⟨12678, 23005, by decide, by decide, by decide⟩
  · exact ⟨8716, 24525, by decide, by decide, by decide⟩
  · exact ⟨11423, 23118, by decide, by decide, by decide⟩
  · exact ⟨1380, 25505, by decide, by decide, by decide⟩
  · exact ⟨12261, 22126, by decide, by decide, by decide⟩
  · exact ⟨6320, 24237, by decide, by decide, by decide⟩
  · exact ⟨15625, 19254, by decide, by decide, by decide⟩
  · exact ⟨8807, 22908, by decide, by decide, by decide⟩
  · exact ⟨1546, 24237, by decide, by decide, by decide⟩
  · exact ⟨2691, 23876, by decide, by decide, by decide⟩
  · exact ⟨6070, 22977, by decide, by decide, by decide⟩
  · exact ⟨9799, 21360, by decide, by decide, by decide⟩
  · exact ⟨3258, 23003, by decide, by decide, by decide⟩
  · exact ⟨3604, 22677, by decide, by decide, by decide⟩
  · exact ⟨3126, 22471, by decide, by decide, by decide⟩
  · exact ⟨2295, 22292, by decide, by decide, by decide⟩
  · exact ⟨4365, 21694, by decide, by decide, by decide⟩
  · exact ⟨4988, 21267, by decide, by decide, by decide⟩
  · exact ⟨6318, 20609, by decide, by decide, by decide⟩
  · exact ⟨3756, 20929, by decide, by decide, by decide⟩
  · exact ⟨843, 20950, by decide, by decide, by decide⟩

private theorem upper35 : ∀ i < 35, P2 (1138267241 - 25034856*i) := by
  intro i hi
  interval_cases i
  · exact ⟨16621, 29360, by decide, by decide, by decide⟩
  · exact ⟨2368, 33281, by decide, by decide, by decide⟩
  · exact ⟨9923, 31460, by decide, by decide, by decide⟩
  · exact ⟨14872, 29017, by decide, by decide, by decide⟩
  · exact ⟨8564, 31061, by decide, by decide, by decide⟩
  · exact ⟨10231, 30140, by decide, by decide, by decide⟩
  · exact ⟨2816, 31307, by decide, by decide, by decide⟩
  · exact ⟨6793, 30280, by decide, by decide, by decide⟩
  · exact ⟨15053, 26672, by decide, by decide, by decide⟩
  · exact ⟨17204, 24839, by decide, by decide, by decide⟩
  · exact ⟨2084, 29725, by decide, by decide, by decide⟩
  · exact ⟨935, 29360, by decide, by decide, by decide⟩
  · exact ⟨17020, 23413, by decide, by decide, by decide⟩
  · exact ⟨4972, 28073, by decide, by decide, by decide⟩
  · exact ⟨6451, 27316, by decide, by decide, by decide⟩
  · exact ⟨5924, 26975, by decide, by decide, by decide⟩
  · exact ⟨6317, 26416, by decide, by decide, by decide⟩
  · exact ⟨14017, 22720, by decide, by decide, by decide⟩
  · exact ⟨5668, 25603, by decide, by decide, by decide⟩
  · exact ⟨1991, 25664, by decide, by decide, by decide⟩
  · exact ⟨11261, 22600, by decide, by decide, by decide⟩
  · exact ⟨1361, 24712, by decide, by decide, by decide⟩
  · exact ⟨10180, 21997, by decide, by decide, by decide⟩
  · exact ⟨5143, 23152, by decide, by decide, by decide⟩
  · exact ⟨2419, 23056, by decide, by decide, by decide⟩
  · exact ⟨1279, 22600, by decide, by decide, by decide⟩
  · exact ⟨4037, 21704, by decide, by decide, by decide⟩
  · exact ⟨13648, 16615, by decide, by decide, by decide⟩
  · exact ⟨1867, 20828, by decide, by decide, by decide⟩
  · exact ⟨8041, 18644, by decide, by decide, by decide⟩
  · exact ⟨2860, 19469, by decide, by decide, by decide⟩
  · exact ⟨88, 19031, by decide, by decide, by decide⟩
  · exact ⟨8440, 16307, by decide, by decide, by decide⟩
  · exact ⟨368, 17663, by decide, by decide, by decide⟩
  · exact ⟨7024, 15419, by decide, by decide, by decide⟩

private theorem upper36 : ∀ i < 36, P2 (3106000349 - 25438644*i) := by
  intro i hi
  interval_cases i
  · exact ⟨26885, 48818, by decide, by decide, by decide⟩
  · exact ⟨448, 55501, by decide, by decide, by decide⟩
  · exact ⟨3031, 55190, by decide, by decide, by decide⟩
  · exact ⟨19009, 51656, by decide, by decide, by decide⟩
  · exact ⟨38147, 39358, by decide, by decide, by decide⟩
  · exact ⟨37648, 39515, by decide, by decide, by decide⟩
  · exact ⟨2159, 54302, by decide, by decide, by decide⟩
  · exact ⟨8396, 53455, by decide, by decide, by decide⟩
  · exact ⟨21746, 49291, by decide, by decide, by decide⟩
  · exact ⟨22627, 48632, by decide, by decide, by decide⟩
  · exact ⟨25322, 47015, by decide, by decide, by decide⟩
  · exact ⟨17812, 50089, by decide, by decide, by decide⟩
  · exact ⟨7315, 52414, by decide, by decide, by decide⟩
  · exact ⟨24244, 46771, by decide, by decide, by decide⟩
  · exact ⟨7087, 51958, by decide, by decide, by decide⟩
  · exact ⟨9980, 51233, by decide, by decide, by decide⟩
  · exact ⟨6821, 51502, by decide, by decide, by decide⟩
  · exact ⟨15124, 49445, by decide, by decide, by decide⟩
  · exact ⟨15566, 49049, by decide, by decide, by decide⟩
  · exact ⟨2023, 51172, by decide, by decide, by decide⟩
  · exact ⟨10, 50963, by decide, by decide, by decide⟩
  · exact ⟨8960, 49915, by decide, by decide, by decide⟩
  · exact ⟨8390, 49759, by decide, by decide, by decide⟩
  · exact ⟨18631, 46624, by decide, by decide, by decide⟩
  · exact ⟨19093, 46162, by decide, by decide, by decide⟩
  · exact ⟨800, 49693, by decide, by decide, by decide⟩
  · exact ⟨5863, 49094, by decide, by decide, by decide⟩
  · exact ⟨12215, 47644, by decide, by decide, by decide⟩
  · exact ⟨14179, 46826, by decide, by decide, by decide⟩
  · exact ⟨5717, 48328, by decide, by decide, by decide⟩
  · exact ⟨3185, 48298, by decide, by decide, by decide⟩
  · exact ⟨3713, 47996, by decide, by decide, by decide⟩
  · exact ⟨20779, 43130, by decide, by decide, by decide⟩
  · exact ⟨13744, 45581, by decide, by decide, by decide⟩
  · exact ⟨30217, 36442, by decide, by decide, by decide⟩
  · exact ⟨29972, 36295, by decide, by decide, by decide⟩

private theorem upper37 : ∀ i < 37, P2 (3131438993 - 25438644*i) := by
  intro i hi
  interval_cases i
  · exact ⟨7807, 55412, by decide, by decide, by decide⟩
  · exact ⟨26885, 48818, by decide, by decide, by decide⟩
  · exact ⟨448, 55501, by decide, by decide, by decide⟩
  · exact ⟨3031, 55190, by decide, by decide, by decide⟩
  · exact ⟨19009, 51656, by decide, by decide, by decide⟩
  · exact ⟨38147, 39358, by decide, by decide, by decide⟩
  · exact ⟨37648, 39515, by decide, by decide, by decide⟩
  · exact ⟨2159, 54302, by decide, by decide, by decide⟩
  · exact ⟨8396, 53455, by decide, by decide, by decide⟩
  · exact ⟨21746, 49291, by decide, by decide, by decide⟩
  · exact ⟨22627, 48632, by decide, by decide, by decide⟩
  · exact ⟨25322, 47015, by decide, by decide, by decide⟩
  · exact ⟨17812, 50089, by decide, by decide, by decide⟩
  · exact ⟨7315, 52414, by decide, by decide, by decide⟩
  · exact ⟨24244, 46771, by decide, by decide, by decide⟩
  · exact ⟨7087, 51958, by decide, by decide, by decide⟩
  · exact ⟨9980, 51233, by decide, by decide, by decide⟩
  · exact ⟨6821, 51502, by decide, by decide, by decide⟩
  · exact ⟨15124, 49445, by decide, by decide, by decide⟩
  · exact ⟨15566, 49049, by decide, by decide, by decide⟩
  · exact ⟨2023, 51172, by decide, by decide, by decide⟩
  · exact ⟨10, 50963, by decide, by decide, by decide⟩
  · exact ⟨8960, 49915, by decide, by decide, by decide⟩
  · exact ⟨8390, 49759, by decide, by decide, by decide⟩
  · exact ⟨18631, 46624, by decide, by decide, by decide⟩
  · exact ⟨19093, 46162, by decide, by decide, by decide⟩
  · exact ⟨800, 49693, by decide, by decide, by decide⟩
  · exact ⟨5863, 49094, by decide, by decide, by decide⟩
  · exact ⟨12215, 47644, by decide, by decide, by decide⟩
  · exact ⟨14179, 46826, by decide, by decide, by decide⟩
  · exact ⟨5717, 48328, by decide, by decide, by decide⟩
  · exact ⟨3185, 48298, by decide, by decide, by decide⟩
  · exact ⟨3713, 47996, by decide, by decide, by decide⟩
  · exact ⟨20779, 43130, by decide, by decide, by decide⟩
  · exact ⟨13744, 45581, by decide, by decide, by decide⟩
  · exact ⟨30217, 36442, by decide, by decide, by decide⟩
  · exact ⟨29972, 36295, by decide, by decide, by decide⟩

private theorem witnessed (n : ℕ) (hlo : 13 ≤ n) (hhi : n ≤ 37) :
    0 < difference n ∧ difference n*(n-1) ≤ endpoint n ∧
    ∀ i < n, P2 (endpoint n - difference n*i) := by
  interval_cases n
  · exact ⟨by decide, by decide, upper13⟩
  · exact ⟨by decide, by decide, upper14⟩
  · exact ⟨by decide, by decide, upper15⟩
  · exact ⟨by decide, by decide, upper16⟩
  · exact ⟨by decide, by decide, upper17⟩
  · exact ⟨by decide, by decide, upper18⟩
  · exact ⟨by decide, by decide, upper19⟩
  · exact ⟨by decide, by decide, upper20⟩
  · exact ⟨by decide, by decide, upper21⟩
  · exact ⟨by decide, by decide, upper22⟩
  · exact ⟨by decide, by decide, upper23⟩
  · exact ⟨by decide, by decide, upper24⟩
  · exact ⟨by decide, by decide, upper25⟩
  · exact ⟨by decide, by decide, upper26⟩
  · exact ⟨by decide, by decide, upper27⟩
  · exact ⟨by decide, by decide, upper28⟩
  · exact ⟨by decide, by decide, upper29⟩
  · exact ⟨by decide, by decide, upper30⟩
  · exact ⟨by decide, by decide, upper31⟩
  · exact ⟨by decide, by decide, upper32⟩
  · exact ⟨by decide, by decide, upper33⟩
  · exact ⟨by decide, by decide, upper34⟩
  · exact ⟨by decide, by decide, upper35⟩
  · exact ⟨by decide, by decide, upper36⟩
  · exact ⟨by decide, by decide, upper37⟩

/-- Exact lower bounds on endpoints in the first range. -/
def H1 : Prop := ∀ n : ℕ, 13 ≤ n → n ≤ 30 → ∀ m d : ℕ, 0 < d →
  d*(n-1) ≤ m → (∀ i < n, P1 (m-d*i)) → endpoint n ≤ m

/-- In the remaining range a progression below the positive endpoint cannot
contain an axis square with no positive-coordinate representation. Only steps
that are multiples of 231 need be considered. -/
def H2 : Prop := ∀ n : ℕ, 30 < n → n ≤ 37 → ∀ m k : ℕ, 0 < k →
  (231*k)*(n-1) ≤ m → m < endpoint n → (∀ i < n, P1 (m-(231*k)*i)) →
  ¬ ∃ i t : ℕ, i < n ∧ m-(231*k)*i = t^2 ∧ ¬ P2 (t^2)

theorem main : H1 → H2 → OMA.R_oeis_a398603_R1.H1 := by
  intro early late n hn hmax m d hd hlen hrep
  by_cases clean : ∀ i < n, P2 (m-d*i)
  · exact ⟨m,d,le_rfl,hd,hlen,clean⟩
  have hb : endpoint n ≤ m := by
    by_cases small : n ≤ 30
    · exact early n hn small m d hd hlen hrep
    · by_contra! smaller
      obtain ⟨k, hk⟩ := stepMultiple (by omega : 22 ≤ n) hlen hrep
      subst d
      have hbad := late n (by omega) hmax m k (by omega) hlen smaller hrep
      push Not at clean
      obtain ⟨i,hi,hp⟩ := clean
      obtain ⟨x,y,hxy⟩ := hrep i hi
      have hsq : ∃ t : ℕ, m-231*k*i=t^2 := by
        by_cases hx : x=0
        · exact ⟨y,by simpa [hx] using hxy.symm⟩
        by_cases hy : y=0
        · exact ⟨x,by simpa [hy] using hxy.symm⟩
        exact (hp ⟨x,y,Nat.pos_of_ne_zero hx,Nat.pos_of_ne_zero hy,hxy⟩).elim
      obtain ⟨t,ht⟩ := hsq
      exact hbad ⟨i,t,hi,ht,ht ▸ hp⟩
  obtain ⟨hd',hlen',cert⟩ := witnessed n hn hmax
  exact ⟨endpoint n,difference n,hb,hd',hlen',cert⟩

end OMA.R_oeis_a398603_R1_H1_R2


namespace OMACombCase1


set_option maxHeartbeats 0 in
section
set_option maxRecDepth 8192 in
section

namespace A398603Lower
open OMA.S_oeis_a398603 OMA.R_oeis_a398603_R1_H1_R2

private def rep (q a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => 2^q * rep q a n + a

private theorem rep_geom (q a n : ℕ) : (2^q-1)*rep q a n + a = a*2^(q*n) := by
  have hB : 2^q-1+1 = 2^q := Nat.sub_add_cancel (Nat.two_pow_pos q)
  induction n with
  | zero => simp [rep]
  | succ n ih =>
    rw [rep, Nat.mul_succ, pow_add, ← mul_assoc, ← ih]
    nlinarith only [congrArg (fun z : ℕ => z*a) hB]

private theorem rep_scale (q a n : ℕ) : rep q a n = a * rep q 1 n := by
  induction n with
  | zero => simp [rep]
  | succ n ih => rw [rep,rep,ih]; ring

private theorem rep_eq {q : ℕ} (hq : 0 < q) (a n : ℕ) :
    rep q a n = a * ((2^(q*n)-1)/(2^q-1)) := by
  have h : 0 < 2^q-1 := by
    have := Nat.pow_lt_pow_right (by decide : 1 < 2) hq
    simpa using Nat.sub_pos_of_lt this
  have H := rep_geom q 1 n
  simp only [one_mul] at H
  have K : (2^q-1) * rep q 1 n = 2^(q*n)-1 := by omega
  have hdiv := Nat.eq_div_of_mul_eq_right h.ne' K
  rw [rep_scale,hdiv]

private theorem rep_bit {q a n i : ℕ} (hq : 0 < q) (ha : a < 2^q) (hi : i < q*n) :
    (rep q a n).testBit i = a.testBit (i%q) := by
  induction n generalizing i with
  | zero => simp at hi
  | succ n ih =>
    rw [rep, Nat.testBit_two_pow_mul_add _ ha]
    by_cases hz : i < q
    · simp [hz,Nat.mod_eq_of_lt hz]
    · have hstep : i-q < q*n := by rw [Nat.mul_succ] at hi; omega
      have he : i-q+q=i := by omega
      rw [if_neg hz, ih hstep]
      conv_rhs => rw [← he, Nat.add_mod, Nat.mod_self, add_zero, Nat.mod_mod]

private def repeatMask (w q a : ℕ) : ℕ :=
  a * ((2^(q*(w/q+1))-1)/(2^q-1))

private def lowBits (w : ℕ) : ℕ := 2^w-1

private def okPrimeMask (w p : ℕ) : ℕ :=
  lowBits w ^^^ (repeatMask w p 1 ^^^ repeatMask w (p*p) 1)

private def allowed (w : ℕ) (ps : List ℕ) : ℕ :=
  ps.foldl (fun x p => x &&& okPrimeMask w p) (lowBits w &&& repeatMask w 8 55)

private def runMask (d S : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => S
  | f+1, n =>
    if n ≤ 1 then S else
    let r := runMask d S f (n/2)
    let t := r &&& (r >>> ((n/2)*d))
    if n%2 == 0 then t else t &&& (S >>> ((n-1)*d))

private def checkRuns (w n stride steps : ℕ) (ps : List ℕ) : Bool :=
  let S := allowed w ps
  (List.range steps).all (fun k => runMask (stride*(k+1)) S 5 n == 0)

private def sievePrimes : List ℕ :=
  [3, 7, 11, 19, 23, 31, 43, 47, 59, 67, 71, 79, 83, 103, 107, 127, 131, 139, 151, 163, 167, 179, 191, 199, 211, 223, 227, 239, 251, 263, 271, 283, 307, 311, 331, 347, 359, 367, 379, 383, 419, 431, 439, 443, 463, 467, 479, 487, 491, 499, 503, 523, 571, 787, 1303]
private theorem repeatMask_bit {w q a i : ℕ} (hq : 0 < q) (ha : a < 2^q)
    (hi : i < w) : (repeatMask w q a).testBit i = a.testBit (i%q) := by
  have hr := Nat.mod_add_div w q
  have hb := Nat.mod_lt w hq
  have hbound : i < q*(w/q+1) := by rw [Nat.mul_succ]; omega
  rw [repeatMask, ← rep_eq hq, rep_bit hq ha hbound]

private theorem lowBits_bit (w i : ℕ) : (lowBits w).testBit i = decide (i < w) := by
  have h := Nat.testBit_two_pow_sub_succ (x := 0) (n := w) (by positivity) i
  simpa [lowBits] using h

private theorem multipleBit {w q i : ℕ} (hq : 0 < q) (hi : i < w) :
    (repeatMask w q 1).testBit i = decide (q ∣ i) := by
  have hq' : 1 < 2^q := by
    simpa using Nat.pow_lt_pow_right (by decide : 1 < 2) hq
  rw [repeatMask_bit hq hq' hi]
  have hbit : (2^0 : ℕ).testBit (i%q) = decide (0 = i%q) := Nat.testBit_two_pow
  simpa only [pow_zero, Nat.dvd_iff_mod_eq_zero, eq_comm] using hbit

private theorem p1Good8 {v : ℕ} (hv : P1 v) : (55 : ℕ).testBit (v%8) = true := by
  obtain ⟨x, y, rfl⟩ := hv
  have htab : ∀ a b : Fin 8, (55 : ℕ).testBit ((a.val^2+b.val^2)%8) = true := by decide
  have h := htab ⟨x%8, Nat.mod_lt _ (by decide)⟩ ⟨y%8, Nat.mod_lt _ (by decide)⟩
  change (55 : ℕ).testBit (((x%8)^2+(y%8)^2)%8) = true at h
  rw [Nat.add_mod ((x%8)^2), ← Nat.pow_mod x, ← Nat.pow_mod y, ← Nat.add_mod] at h
  exact h

-- Same quadratic-residue obstruction as `primeSquare` in the imported reduction.
private theorem divSquare {p v : ℕ} (hp : p.Prime) (h3 : p%4 = 3)
    (hv : P1 v) (hd : p ∣ v) : p*p ∣ v := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, y, rfl⟩ := hv
  have e : (x : ZMod p)^2 = -(y : ZMod p)^2 := by
    apply eq_neg_of_add_eq_zero_left
    simpa using (ZMod.natCast_eq_zero_iff _ _).2 hd
  have hx : (x : ZMod p) = 0 := by
    by_contra h
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq h e h3
  have hy : (y : ZMod p) = 0 := by
    by_contra h
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' h e h3
  obtain ⟨u, hu⟩ := (ZMod.natCast_eq_zero_iff _ _).1 hx
  obtain ⟨z, hz⟩ := (ZMod.natCast_eq_zero_iff _ _).1 hy
  exact ⟨u^2+z^2, by rw [hu,hz]; ring⟩

private theorem okPrimeBit {w p i : ℕ} (hi : i < w) (hp : p.Prime) (h3 : p%4=3)
    (hs : P1 i) : (okPrimeMask w p).testBit i = true := by
  rw [okPrimeMask, Nat.testBit_xor, Nat.testBit_xor, lowBits_bit,
      multipleBit hp.pos hi, multipleBit (Nat.mul_pos hp.pos hp.pos) hi]
  by_cases hd : p ∣ i
  · have hq := divSquare hp h3 hs hd
    simp [hi, hd, hq]
  · have hn : ¬ p*p ∣ i := fun h => hd ((dvd_mul_right p p).trans h)
    simp [hi, hd, hn]

private theorem foldMaskBit (w i : ℕ) (ps : List ℕ) (S : ℕ)
    (hS : S.testBit i = true) (hps : ∀ p ∈ ps, (okPrimeMask w p).testBit i = true) :
    (ps.foldl (fun x p => x &&& okPrimeMask w p) S).testBit i = true := by
  induction ps generalizing S with
  | nil => exact hS
  | cons p ps ih =>
    simp only [List.foldl_cons]
    apply ih
    · simp [Nat.testBit_and, hS, hps p List.mem_cons_self]
    · exact fun q hq => hps q (List.mem_cons_of_mem _ hq)

private theorem sievePrimeOK : sievePrimes.all (fun p => decide (p.Prime ∧ p%4=3)) = true := by
  decide +kernel

private theorem allowedBit {w i : ℕ} (hi : i < w) (hs : P1 i) :
    (allowed w sievePrimes).testBit i = true := by
  unfold allowed
  apply foldMaskBit
  · rw [Nat.testBit_and, lowBits_bit, repeatMask_bit (by decide) (by decide) hi, p1Good8 hs]
    simp [hi]
  · intro p hp
    have H := of_decide_eq_true (List.all_eq_true.mp sievePrimeOK p hp)
    exact okPrimeBit hi H.1 H.2 hs

private theorem runSound (d S f n a : ℕ) (hpos : 0 < n) (hbound : n ≤ 2^f)
    (hs : ∀ j < n, S.testBit (a+j*d) = true) : (runMask d S f n).testBit a = true := by
  induction f generalizing a n with
  | zero =>
    simpa [runMask] using hs 0 hpos
  | succ f ih =>
    by_cases h : n ≤ 1
    · simpa [runMask,h] using hs 0 hpos
    have hpos' : 0 < n/2 := by omega
    have hbound' : n/2 ≤ 2^f := by rw [pow_succ] at hbound; omega
    have h0 := ih (n/2) a hpos' hbound' fun j hj => hs j (by omega)
    have h1 := ih (n/2) (a+(n/2)*d) hpos' hbound' (fun j hj => by
      rw [show a+(n/2)*d+j*d=a+(n/2+j)*d by ring]
      exact hs _ (by omega))
    have h2 := hs (n-1) (by omega)
    rw [Nat.add_comm a] at h1 h2
    rw [runMask, if_neg h]
    by_cases he : n%2=0
    · simp [he, Nat.testBit_and, Nat.testBit_shiftRight, h0, h1]
    · simp [he, Nat.testBit_and, Nat.testBit_shiftRight, h0, h1, h2]

private theorem forceFour {n a d : ℕ} (hn : 8 ≤ n) (hs : ∀ j < n, P1 (a+j*d)) : 4 ∣ d := by
  have tab : ∀ A D : Fin 8,
      (∀ j : Fin 8, (55 : ℕ).testBit ((A.val+j.val*D.val)%8) = true) → D.val%4=0 := by decide
  have hz := tab ⟨a%8, Nat.mod_lt _ (by decide)⟩ ⟨d%8, Nat.mod_lt _ (by decide)⟩ (fun j => by
    have hj : j.val < n := j.isLt.trans_le hn
    have h := p1Good8 (hs j.val hj)
    change (55 : ℕ).testBit ((a%8+j.val*(d%8))%8) = true
    rwa [Nat.add_mod (a%8), Nat.mod_mod, Nat.mul_mod j.val (d%8), Nat.mod_mod,
      ← Nat.mul_mod j.val d, ← Nat.add_mod])
  change (d%8)%4=0 at hz
  exact Nat.dvd_of_mod_eq_zero (by omega)

private theorem forceStride {n a d : ℕ} (hn : 13 ≤ n) (hs : ∀ j < n, P1 (a+j*d)) :
    (if n < 14 then 12 else if n < 22 then 84 else 924) ∣ d := by
  have h4 := forceFour (by omega) hs
  have h3 := forcedDivisor (p:=3) (by decide) (by decide) (by omega : 2*3 ≤ n) hs
  have h12 : 12 ∣ d := (by decide : Nat.Coprime 4 3).mul_dvd_of_dvd_of_dvd h4 h3
  by_cases h14 : n < 14
  · simpa [h14] using h12
  have h7 := forcedDivisor (p:=7) (by decide) (by decide) (by omega : 2*7 ≤ n) hs
  have h84 : 84 ∣ d := (by decide : Nat.Coprime 12 7).mul_dvd_of_dvd_of_dvd h12 h7
  by_cases h22 : n < 22
  · simpa [h14,h22] using h84
  have h11 := forcedDivisor (p:=11) (by decide) (by decide) (by omega : 2*11 ≤ n) hs
  have h924 : 924 ∣ d := (by decide : Nat.Coprime 84 11).mul_dvd_of_dvd_of_dvd h84 h11
  simpa [h14,h22] using h924

private theorem excludeBefore {n b stride steps m d : ℕ} (hn : 13 ≤ n) (hN : n ≤ 32)
    (hstride : stride = (if n < 14 then 12 else if n < 22 then 84 else 924))
    (hsteps : b ≤ stride*(steps+1)*(n-1))
    (hchecked : checkRuns b n stride steps sievePrimes = true)
    (hd : 0 < d) (hlen : d*(n-1) ≤ m) (hrep : ∀ i < n, P1 (m-d*i)) : b ≤ m := by
  by_contra! hmb
  let a := m-d*(n-1)
  have hf (j : ℕ) (hj : j < n) : P1 (a+j*d) := by
    have hJ := Nat.mul_le_mul_left d (show j ≤ n-1 by omega)
    have he : a+j*d = m-d*(n-1-j) := by
      dsimp [a]
      rw [Nat.mul_sub d (n-1) j, Nat.mul_comm j d]
      omega
    rw [he]
    exact hrep _ (by omega)
  have hbits (j : ℕ) (hj : j < n) : (allowed b sievePrimes).testBit (a+j*d) = true := by
    have hJ := Nat.mul_le_mul_left d (show j ≤ n-1 by omega)
    apply allowedBit _ (hf j hj)
    dsimp [a]
    rw [Nat.mul_comm j d]
    omega
  have hz := runSound d (allowed b sievePrimes) 5 n a (by omega) (by simpa using hN) hbits
  obtain ⟨k,hk⟩ := hstride ▸ forceStride hn hf
  have hkp : 0 < k := by
    by_contra! hp
    have he : k = 0 := by omega
    simp [he] at hk
    omega
  have hku : k ≤ steps := by
    by_contra! hg
    have hm := Nat.mul_le_mul_left stride (show steps+1 ≤ k by omega)
    have hm' := Nat.mul_le_mul_right (n-1) hm
    rw [← hk] at hm'
    omega
  have hindex : k-1 ∈ List.range steps := List.mem_range.mpr (by omega)
  have hh := List.all_eq_true.mp hchecked _ hindex
  have hzero : runMask d (allowed b sievePrimes) 5 n = 0 := by
    have t := beq_iff_eq.mp hh
    rwa [Nat.sub_add_cancel hkp, ← hk] at t
  simp [hzero] at hz

private theorem c13 :
    checkRuns 2225 13 12 15 sievePrimes = true := by decide +kernel
private theorem c14 :
    checkRuns 2309 14 84 2 sievePrimes = true := by decide +kernel
private theorem c15 :
    checkRuns 2393 15 84 2 sievePrimes = true := by decide +kernel
private theorem c16 :
    checkRuns 2477 16 84 1 sievePrimes = true := by decide +kernel
private theorem c17 :
    checkRuns 2561 17 84 1 sievePrimes = true := by decide +kernel
private theorem c18 :
    checkRuns 2645 18 84 1 sievePrimes = true := by decide +kernel
private theorem c19 :
    checkRuns 2729 19 84 1 sievePrimes = true := by decide +kernel
private theorem c20 :
    checkRuns 2813 20 84 1 sievePrimes = true := by decide +kernel
private theorem c21 :
    checkRuns 2897 21 84 1 sievePrimes = true := by decide +kernel
private theorem c22 :
    checkRuns 71633 22 924 3 sievePrimes = true := by decide +kernel
private theorem c23 :
    checkRuns 479581 23 924 23 sievePrimes = true := by decide +kernel
private theorem c24 :
    checkRuns 664445 24 924 31 sievePrimes = true := by decide +kernel
private theorem c25 :
    checkRuns 685697 25 924 30 sievePrimes = true := by decide +kernel
private theorem c26 :
    checkRuns 1141625 26 924 49 sievePrimes = true := by decide +kernel
private theorem c27 :
    checkRuns 1184129 27 924 49 sievePrimes = true := by decide +kernel
private theorem c28 :
    checkRuns 4281133 28 924 171 sievePrimes = true := by decide +kernel
private theorem c29 :
    checkRuns 4344889 29 924 167 sievePrimes = true := by decide +kernel
private theorem c30 :
    checkRuns 4408645 30 924 164 sievePrimes = true := by decide +kernel

end A398603Lower

open A398603Lower in
theorem oeis_a398603_R1_H1_case1Proof : OMA.R_oeis_a398603_R1_H1_R2.H1 := by
  intro n hn hN
  intro m d hd hlen hrep
  interval_cases n
  · exact excludeBefore (n := 13) (b := 2225) (stride := 12) (steps := 15)
      (by decide) (by decide) rfl (by decide) (c13) hd hlen hrep
  · exact excludeBefore (n := 14) (b := 2309) (stride := 84) (steps := 2)
      (by decide) (by decide) rfl (by decide) (c14) hd hlen hrep
  · exact excludeBefore (n := 15) (b := 2393) (stride := 84) (steps := 2)
      (by decide) (by decide) rfl (by decide) (c15) hd hlen hrep
  · exact excludeBefore (n := 16) (b := 2477) (stride := 84) (steps := 1)
      (by decide) (by decide) rfl (by decide) (c16) hd hlen hrep
  · exact excludeBefore (n := 17) (b := 2561) (stride := 84) (steps := 1)
      (by decide) (by decide) rfl (by decide) (c17) hd hlen hrep
  · exact excludeBefore (n := 18) (b := 2645) (stride := 84) (steps := 1)
      (by decide) (by decide) rfl (by decide) (c18) hd hlen hrep
  · exact excludeBefore (n := 19) (b := 2729) (stride := 84) (steps := 1)
      (by decide) (by decide) rfl (by decide) (c19) hd hlen hrep
  · exact excludeBefore (n := 20) (b := 2813) (stride := 84) (steps := 1)
      (by decide) (by decide) rfl (by decide) (c20) hd hlen hrep
  · exact excludeBefore (n := 21) (b := 2897) (stride := 84) (steps := 1)
      (by decide) (by decide) rfl (by decide) (c21) hd hlen hrep
  · exact excludeBefore (n := 22) (b := 71633) (stride := 924) (steps := 3)
      (by decide) (by decide) rfl (by decide) (c22) hd hlen hrep
  · exact excludeBefore (n := 23) (b := 479581) (stride := 924) (steps := 23)
      (by decide) (by decide) rfl (by decide) (c23) hd hlen hrep
  · exact excludeBefore (n := 24) (b := 664445) (stride := 924) (steps := 31)
      (by decide) (by decide) rfl (by decide) (c24) hd hlen hrep
  · exact excludeBefore (n := 25) (b := 685697) (stride := 924) (steps := 30)
      (by decide) (by decide) rfl (by decide) (c25) hd hlen hrep
  · exact excludeBefore (n := 26) (b := 1141625) (stride := 924) (steps := 49)
      (by decide) (by decide) rfl (by decide) (c26) hd hlen hrep
  · exact excludeBefore (n := 27) (b := 1184129) (stride := 924) (steps := 49)
      (by decide) (by decide) rfl (by decide) (c27) hd hlen hrep
  · exact excludeBefore (n := 28) (b := 4281133) (stride := 924) (steps := 171)
      (by decide) (by decide) rfl (by decide) (c28) hd hlen hrep
  · exact excludeBefore (n := 29) (b := 4344889) (stride := 924) (steps := 167)
      (by decide) (by decide) rfl (by decide) (c29) hd hlen hrep
  · exact excludeBefore (n := 30) (b := 4408645) (stride := 924) (steps := 164)
      (by decide) (by decide) rfl (by decide) (c30) hd hlen hrep

end
end

end OMACombCase1


namespace OMACombCase2


namespace Axis398
open OMA.S_oeis_a398603
-- Adapted from the upstream reductions by their credited authors.
private theorem prime_not_square {p : ℕ} (hp : p.Prime) (b : ℕ) : b^2 ≠ p := by
  intro h
  have hd : b ∣ p := ⟨b, by simpa [pow_two] using h.symm⟩
  rcases (Nat.dvd_prime hp).1 hd with e | e
  · subst b
    have one : p = 1 := by simpa using h.symm
    exact hp.ne_one one
  · subst b
    nlinarith [hp.two_le, Nat.mul_self_le_mul_self hp.two_le]

theorem good_prime_square {p t : ℕ} (hp : p.Prime) (hr : p%4=1)
    (ht : t ≠ 0) (hd : p ∣ t) : P2 (t^2) := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,y,h⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  have ordered (a b : ℕ) (hab : b ≤ a) (hs : a^2+b^2=p) : P2 (t^2) := by
    have hb : 0 < b := by
      by_contra! z
      have e : b=0 := by omega
      exact prime_not_square hp a (by simpa [e] using hs)
    have hne : b ≠ a := by
      rintro rfl
      omega
    obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hab
    obtain ⟨s,rfl⟩ := hd
    have hc : 0 < c := by omega
    have hpos : 0 < s := by contrapose! ht; simp [show s=0 by omega]
    refine ⟨s*((2*b+c)*c), s*(2*(b+c)*b), by positivity, by positivity, ?_⟩
    rw [← hs]
    ring
  rcases le_total y x with hle | hle
  · exact ordered x y hle h
  · exact ordered y x hle (by simpa [Nat.add_comm] using h)


theorem primeSquare {p v : ℕ} (hp : p.Prime) (h3 : p % 4 = 3)
    (hv : P1 v) (hd : p ∣ v) : p^2 ∣ v := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,y,e⟩ := hv
  subst v
  have e : (x : ZMod p)^2 = -(y : ZMod p)^2 := by
    apply eq_neg_of_add_eq_zero_left
    simpa using (ZMod.natCast_eq_zero_iff _ _).2 hd
  have hx : (x : ZMod p) = 0 := by
    by_contra h
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq h e h3
  have hy : (y : ZMod p) = 0 := by
    by_contra h
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' h e h3
  obtain ⟨u, hu⟩ := (ZMod.natCast_eq_zero_iff _ _).1 hx
  obtain ⟨w, hw⟩ := (ZMod.natCast_eq_zero_iff _ _).1 hy
  exact ⟨u^2+w^2, by rw [hu,hw]; ring⟩

/-- A prime 3 modulo 4 divides the difference of every sufficiently long
arithmetic progression of sums of two squares. -/
theorem forcedDivisor {p a d n : ℕ} (hp : p.Prime) (h3 : p % 4 = 3)
    (hlen : 2*p ≤ n) (hs : ∀ i < n, P1 (a + i*d)) : p ∣ d := by
  let : Fact p.Prime := ⟨hp⟩
  by_contra hnd
  have hnz : (d : ZMod p) ≠ 0 := fun h => hnd ((ZMod.natCast_eq_zero_iff _ _).1 h)
  let j := (-(a : ZMod p)/(d : ZMod p)).val
  have hj : j < p := ZMod.val_lt _
  have first : p ∣ a+j*d := by
    apply (ZMod.natCast_eq_zero_iff _ _).1
    push_cast
    dsimp [j]
    rw [ZMod.natCast_zmod_val, div_mul_cancel₀ _ hnz, add_neg_cancel]
  have hrewrite : a+(j+p)*d = (a+j*d)+p*d := by ring
  have second : p ∣ a+(j+p)*d := by
    rw [hrewrite]
    exact dvd_add first (dvd_mul_right p d)
  have f := primeSquare hp h3 (hs j (by omega)) first
  have s := primeSquare hp h3 (hs (j+p) (by omega)) second
  rw [hrewrite] at s
  have residue := (Nat.dvd_add_right f).1 s
  rw [pow_two] at residue
  exact hnd (Nat.dvd_of_mul_dvd_mul_left hp.pos residue)


end Axis398

namespace Axis398
open OMA.S_oeis_a398603

private theorem cancel_square {p v : ℕ} (hp : 0 < p) (h : P1 (p^2*v)) : P1 v := by
  by_cases hv : v = 0
  · exact ⟨0,0,by simp [hv]⟩
  have toCrit {a : ℕ} : P1 a ↔ ∃ x y : ℕ, a = x^2+y^2 := by
    unfold P1
    simp only [eq_comm]
  rw [toCrit, Nat.eq_sq_add_sq_iff] at h ⊢
  intro q hq hmod
  haveI : Fact q.Prime := ⟨Nat.prime_of_mem_primeFactors hq⟩
  have hq' := Nat.primeFactors_mono (dvd_mul_left v (p^2)) (mul_ne_zero (by positivity) hv) hq
  obtain ⟨u,hu⟩ := h q hq' hmod
  rw [padicValNat.mul (by positivity) hv, padicValNat.pow] at hu
  exact ⟨u - padicValNat q p, by omega⟩

private theorem mod8 {v : ℕ} (h : P1 v) : v%8 ∈ ([0,1,2,4,5] : List ℕ) := by
  obtain ⟨x,y,rfl⟩ := h
  have tab : ∀ a b : Fin 8, (a.val^2+b.val^2)%8 ∈ ([0,1,2,4,5] : List ℕ) := by decide
  have := tab ⟨x%8,by omega⟩ ⟨y%8,by omega⟩
  simpa only [Nat.add_mod, Nat.pow_mod x, Nat.pow_mod y, Nat.mod_mod] using this

private theorem four_step {n a d : ℕ} (hn : 8 ≤ n) (h : ∀ i<n, P1 (a+i*d)) : 4 ∣ d := by
  have tab : ∀ x y : Fin 8, (∀ i : Fin 8, (x.val+i.val*y.val)%8 ∈ ([0,1,2,4,5] : List ℕ)) →
      y.val%4=0 := by decide
  have e := tab ⟨a%8,by omega⟩ ⟨d%8,by omega⟩ (by
    intro i
    have h' := mod8 (h i.val (by omega))
    simpa only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod] using h')
  exact Nat.dvd_of_mod_eq_zero (by change d%8%4=0 at e; omega)

private structure Bad (n E d a i t : ℕ) : Prop where
  positive : 0 < d
  posIndex : i < n
  cap : a+(n-1)*d < E
  axis : a+i*d = t^2
  badAxis : ¬ P2 (t^2)
  rep : ∀ j<n, P1 (a+j*d)

private theorem Bad.shrink {n E d a i t p : ℕ} (h : Bad n E d a i t)
    (hp : 1<p) (ht : p ∣ t) (hd : p^2 ∣ d) :
    ∃ d' < d, ∃ a' t', Bad n E d' a' i t' := by
  obtain ⟨s,rfl⟩ := ht
  obtain ⟨v,rfl⟩ := hd
  obtain ⟨u,hu⟩ : p^2 ∣ a := by
    have hsum : p^2 ∣ a+i*(p^2*v) := by rw [h.axis, mul_pow]; exact dvd_mul_right _ _
    exact (Nat.dvd_add_iff_left (by exact ⟨i*v,by ring⟩ : p^2 ∣ i*(p^2*v))).mpr hsum
  subst a
  have hv : 0<v := by have := h.positive; by_contra! hz; simp [show v=0 by omega] at this
  have hp2 : 1<p^2 := by nlinarith
  have scale (j) : p^2*u+j*(p^2*v) = p^2*(u+j*v) := by ring
  refine ⟨v, by nlinarith, u,s, hv, h.posIndex, ?_, ?_, ?_, ?_⟩
  · have hb := h.cap
    rw [scale] at hb
    exact lt_of_le_of_lt (by nlinarith [Nat.mul_le_mul_right (u+(n-1)*v) (show 1≤p^2 by omega)]) hb
  · have ha := h.axis
    rw [scale,mul_pow] at ha
    exact Nat.eq_of_mul_eq_mul_left (by positivity) ha
  · rintro ⟨x,y,hx,hy,e⟩
    apply h.badAxis
    refine ⟨p*x,p*y,by positivity,by positivity,?_⟩
    rw [mul_pow,mul_pow,mul_pow,← Nat.mul_add,e]
  · intro j hj
    apply cancel_square (p:=p) (by omega)
    simpa only [← scale] using h.rep j hj

private theorem sq_div_step {n E d a i t p : ℕ} (h : Bad n E d a i t)
    (hn : 2≤n) (hp : p.Prime) (hp3 : p%4=3) (ht : p∣t) (hd : p∣d) : p^2∣d := by
  have hpt : p∣a+i*d := h.axis ▸ dvd_pow ht (by decide : 2 ≠ 0)
  have ha : p∣a := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hd i)).mpr hpt
  have h0 := primeSquare hp hp3 (by simpa using h.rep 0 (by omega)) ha
  have h1 := primeSquare hp hp3 (by simpa using h.rep 1 (by omega)) (dvd_add ha hd)
  exact (Nat.dvd_add_iff_right h0).mpr h1

theorem normalized {n E m d i t : ℕ} (hn : 31≤n) (hd : 0<d)
    (hb : d*(n-1) ≤ m) (hc : m<E) (hs : ∀ j<n, P1 (m-d*j))
    (hi : i<n) (he : m-d*i=t^2) (hbad : ¬ P2 (t^2)) :
    ∃ t k L R : ℕ, 0<t ∧ 0<k ∧ L+R=n-1 ∧ 924*k*L ≤ t^2 ∧
      t^2+924*k*R<E ∧ Nat.Coprime t 462 ∧ (∀ p : ℕ, p.Prime → p%4=1 → ¬ p∣t) ∧
      (∀ j ≤ L, P1 (t^2-924*k*j)) ∧ (∀ j ≤ R, P1 (t^2+924*k*j)) := by
  classical
  let base := m-d*(n-1)
  have rewind (j : ℕ) (hj : j≤n-1) : base+j*d=m-d*(n-1-j) := by
    rw [Nat.mul_sub]
    have := Nat.mul_le_mul_left d hj
    dsimp [base]
    rw [Nat.mul_comm j d]
    omega
  have witness : ∃ v, ∃ a b c, Bad n E v a b c := by
    refine ⟨d,base,n-1-i,t,hd,by omega,?_,?_,hbad,?_⟩
    · simpa only [rewind _ le_rfl,Nat.sub_self,Nat.mul_zero,Nat.sub_zero] using hc
    · rw [rewind _ (by omega),show n-1-(n-1-i)=i by omega,he]
    · intro j hj
      rw [rewind _ (by omega)]
      exact hs _ (by omega)
  let v := Nat.find witness
  obtain ⟨a,b,c,h⟩ := Nat.find_spec witness
  change Bad n E v a b c at h
  have minv {p} (hp : 1<p) (ht : p∣c) (hd' : p^2∣v) : False := by
    obtain ⟨w,hw,u,s,hs'⟩ := h.shrink hp ht hd'
    exact (Nat.find_min witness hw) ⟨u,b,s,hs'⟩
  have f4 := four_step (by omega : 8≤n) h.rep
  have f3 := forcedDivisor (p:=3) (by decide) (by decide) (by omega : 2*3≤n) h.rep
  have f7 := forcedDivisor (p:=7) (by decide) (by decide) (by omega : 2*7≤n) h.rep
  have f11 := forcedDivisor (p:=11) (by decide) (by decide) (by omega : 2*11≤n) h.rep
  have nodvd2 : ¬2∣c := fun ht => minv (p:=2) (by decide) ht f4
  have notdiv {p} (pp : p.Prime) (p3 : p%4=3) (pd : p∣v) : ¬p∣c :=
    fun ht => minv pp.one_lt ht (sq_div_step h (by omega) pp p3 ht pd)
  have hc' : 0<c := by by_contra! hz; exact nodvd2 (by simp [show c=0 by omega])
  have cop : c.Coprime 462 := by
    rw [Nat.coprime_comm,show 462=2*3*7*11 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨Nat.prime_two.coprime_iff_not_dvd.mpr nodvd2,
      Nat.prime_three.coprime_iff_not_dvd.mpr (notdiv (by decide) (by decide) f3)⟩,
      (by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr (notdiv (by decide) (by decide) f7)⟩,
      (by decide : Nat.Prime 11).coprime_iff_not_dvd.mpr (notdiv (by decide) (by decide) f11)⟩
  have f12 := (by decide : Nat.Coprime 4 3).mul_dvd_of_dvd_of_dvd f4 f3
  have f84 := (by decide : Nat.Coprime 12 7).mul_dvd_of_dvd_of_dvd f12 f7
  obtain ⟨k,hk⟩ := (by decide : Nat.Coprime 84 11).mul_dvd_of_dvd_of_dvd f84 f11
  change v=924*k at hk
  have posv := h.positive
  have bi := h.posIndex
  have ax := h.axis
  have cap := h.cap
  refine ⟨c,k,b,n-1-b,hc',by omega,by omega,?_,?_,cop,?_,?_,?_⟩
  · rw [← hk,Nat.mul_comm,← ax]; omega
  · rw [← hk,← ax,Nat.mul_comm v,Nat.sub_mul]
    have := Nat.mul_le_mul_right v (show b≤n-1 by omega)
    omega
  · intro p pp hmod ht
    exact h.badAxis (good_prime_square pp hmod (by omega) ht)
  · intro j hj
    have rep := h.rep (b-j) (by omega)
    rw [Nat.sub_mul] at rep
    rw [← hk,Nat.mul_comm v,← ax]
    have := Nat.mul_le_mul_right v hj
    convert rep using 1 <;> omega
  · intro j hj
    have rep := h.rep (b+j) (by omega)
    rw [Nat.add_mul] at rep
    simpa only [← hk,← ax,Nat.mul_comm v j,Nat.add_assoc] using rep

end Axis398

namespace Axis398

def axisAllowed (t : ℕ) : Bool :=
  t.gcd 462 == 1 && t.primeFactorsList.all (fun p => p%4 != 1)

theorem axisAllowed_of_normalized {t : ℕ} (ht : t.Coprime 462)
    (hp : ∀ p : ℕ, p.Prime → p%4=1 → ¬ p∣t) : axisAllowed t = true := by
  simp only [axisAllowed, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, bne_iff_ne]
  refine ⟨ht,?_⟩
  intro p h he
  obtain ⟨hprime,hd,-⟩ := Nat.mem_primeFactorsList'.mp h
  exact hp p hprime he hd

-- A half-open interval, recursing on its length to keep kernel evaluation structural.
def axisInterval (check : ℕ → Bool) : ℕ → ℕ → Bool
  | _, 0 => true
  | lo, len+1 =>
    (!axisAllowed (lo+len) || check (lo+len)) && axisInterval check lo len

theorem axisInterval_sound {check : ℕ → Bool} {lo len t : ℕ}
    (hw : axisInterval check lo len = true) (hlo : lo ≤ t) (hhi : t < lo+len)
    (ha : axisAllowed t = true) : check t = true := by
  induction len with
  | zero => omega
  | succ len ih =>
    simp only [axisInterval,Bool.and_eq_true] at hw
    by_cases h : t=lo+len
    · subst t
      simpa [ha] using hw.1
    · exact ih hw.2 (by omega)

end Axis398

namespace Axis398

private def smallPrimorial : ℕ :=
  4445236185272185438169240794291312557432222642727183809026451438704160103479600800432029464270

private def smoothModulus : ℕ := smallPrimorial^16
private def forbiddenModulus : ℕ := 11589122610236931717902429173797881169952625070
private def forbiddenPrimes : List ℕ :=
  [5,13,17,29,37,41,53,61,73,89,97,101,109,113,137,149,157,173,181,193,197,229,233]

private theorem small_prime_divides (p : ℕ) (hp : p.Prime) (hle : p ≤ 236) :
    p ∣ smallPrimorial := by
  have h : ∀ i : Fin 237, i.val.Prime → i.val ∣ smallPrimorial := by decide +kernel
  exact h ⟨p, by omega⟩ hp

private theorem coprime_forbidden {t : ℕ} (ht : t.Coprime 462)
    (hh : ∀ p : ℕ, p.Prime → p%4=1 → ¬ p∣t) : t.Coprime forbiddenModulus := by
  have he : forbiddenModulus = 462 * forbiddenPrimes.prod := by decide +kernel
  have hn : forbiddenPrimes.all (fun p => decide (p.Prime ∧ p%4=1)) = true := by decide +kernel
  rw [he, Nat.coprime_mul_iff_right, Nat.coprime_list_prod_right_iff]
  refine ⟨ht, fun p h => ?_⟩
  have hc : p.Prime ∧ p%4=1 := of_decide_eq_true (List.all_eq_true.mp hn p h)
  exact (hc.1.coprime_iff_not_dvd.mpr (hh p hc.1 hc.2)).symm

private theorem residual_is_one_or_prime {t : ℕ} (hpos : 0 < t) (ht : t < 55960) :
    (t / t.gcd smoothModulus = 1) ∨ (t / t.gcd smoothModulus).Prime := by
  let g := t.gcd smoothModulus
  let r := t/g
  change r = 1 ∨ r.Prime
  by_contra! h
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hpos
  have hgt : g ≤ t := Nat.le_of_dvd hpos (Nat.gcd_dvd_left _ _)
  have hr : 0 < r := Nat.div_pos hgt hg
  have hrt : r ≤ t := Nat.div_le_self _ _
  let p := r.minFac
  have hp : p.Prime := Nat.minFac_prime h.1
  have hpr : p ∣ r := Nat.minFac_dvd _
  have hsq : p^2 ≤ r := Nat.minFac_sq_le_self hr h.2
  have hp236 : p ≤ 236 := by
    by_contra! hbig
    have hbig2 := Nat.pow_le_pow_left (show 237 ≤ p by omega) 2
    norm_num at hbig2
    omega
  have hm : p^16 ∣ smoothModulus := pow_dvd_pow_of_dvd (small_prime_divides p hp hp236) 16
  have hcop : r.Coprime (smoothModulus / g) := Nat.coprime_div_gcd_div_gcd hg
  have hpco : p.Coprime (smoothModulus / g) := hcop.coprime_dvd_left hpr
  have he : (smoothModulus/g)*g = smoothModulus :=
    Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  rw [← he] at hm
  have hpg : p^16 ∣ g := (hpco.pow_left 16).dvd_of_dvd_mul_left hm
  have hlow := Nat.pow_le_pow_left hp.two_le 16
  norm_num at hlow
  have := Nat.le_of_dvd hg hpg
  omega

def axisGateFast (t : ℕ) : Bool :=
  let r := t / t.gcd smoothModulus
  t.gcd forbiddenModulus == 1 && (r == 1 || r % 4 != 1)

theorem axisGateFast_of_normalized {t : ℕ} (hpos : 0<t) (ht : t<55960)
    (hc : t.Coprime 462) (hh : ∀ p : ℕ, p.Prime → p%4=1 → ¬ p∣t) :
    axisGateFast t = true := by
  have hcop := coprime_forbidden hc hh
  change t.gcd forbiddenModulus = 1 at hcop
  simp only [axisGateFast, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne]
  refine ⟨hcop,?_⟩
  rcases residual_is_one_or_prime hpos ht with h | h
  · exact Or.inl h
  · exact Or.inr (fun hr => hh _ h hr (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)))

theorem axisGateFast_of_allowed {t : ℕ} (ht : 1 ≤ t) (hb : t<55960)
    (ha : axisAllowed t = true) : axisGateFast t = true := by
  simp only [axisAllowed, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, bne_iff_ne] at ha
  apply axisGateFast_of_normalized ht hb ha.1
  intro p hp hmod hd
  exact ha.2 p ((Nat.mem_primeFactorsList_iff_dvd (by omega) hp).2 hd) hmod

def axisIntervalFast (check : ℕ → Bool) : ℕ → ℕ → Bool
  | _, 0 => true
  | lo, len+1 => (!axisGateFast (lo+len) || check (lo+len)) && axisIntervalFast check lo len

theorem axisIntervalFast_sound {check : ℕ → Bool} {lo len t : ℕ}
    (hw : axisIntervalFast check lo len = true) (hlo : lo ≤ t) (hhi : t < lo+len)
    (ha : axisGateFast t = true) : check t = true := by
  induction len with
  | zero => omega
  | succ len ih =>
    simp only [axisIntervalFast, Bool.and_eq_true] at hw
    by_cases h : t=lo+len
    · subst t
      simpa [ha] using hw.1
    · exact ih hw.2 (by omega)

end Axis398

namespace Axis398
def mark : List ℕ → ℕ
  | [] => 0
  | a :: xs => 2^a ||| mark xs

theorem mark_bit {j : ℕ} {xs : List ℕ} (hj : j ∈ xs) :
    (mark xs).testBit j = true := by
  induction xs with
  | nil => simp at hj
  | cons a xs ih =>
    rcases List.mem_cons.mp hj with rfl | h
    · simp [mark, Nat.testBit_or, Nat.testBit_two_pow]
    · simp [mark, Nat.testBit_or, ih h]

def tile (w b : ℕ) : ℕ → ℕ
  | 0 => b
  | s+1 =>
    let z := tile w b s
    z ||| (z <<< (w * 2^s))

theorem tile_bit {w b u q : ℕ} (s : ℕ) (hu : u < w)
    (hb : b.testBit u = true) (hq : q < 2^s) :
    (tile w b s).testBit (u+w*q) = true := by
  induction s generalizing q with
  | zero =>
    have : q=0 := by simpa using hq
    simp [this, tile, hb]
  | succ s ih =>
    by_cases h : q < 2^s
    · simp [tile, Nat.testBit_or, ih h]
    · have hlt : q - 2^s < 2^s := by rw [pow_succ] at hq; omega
      have ha := ih hlt
      have hsum : u + w*q = (u+w*(q-2^s)) + w*2^s := by
        rw [Nat.add_assoc, ← Nat.mul_add, Nat.sub_add_cancel (by omega : 2^s ≤ q)]
      rw [tile, Nat.testBit_or, Nat.testBit_shiftLeft, hsum]
      simp [ha]

def allSet (check : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, v => v == 0
  | fuel+1, v => if v = 0 then true else
    let j := v.log2
    check j && allSet check fuel (v ^^^ 2^j)

theorem allSet_sound {check : ℕ → Bool} {v j fuel : ℕ}
    (h : allSet check fuel v = true) (hb : v.testBit j = true) : check j = true := by
  induction fuel generalizing v with
  | zero =>
    have hz : v=0 := by simpa [allSet] using h
    simp [hz] at hb
  | succ fuel ih =>
    have hn : v ≠ 0 := by intro e; simp [e] at hb
    simp only [allSet, if_neg hn, Bool.and_eq_true] at h
    by_cases hj : v.log2=j
    · simpa [hj] using h.1
    · apply ih h.2
      simp [Nat.testBit_xor, Nat.testBit_two_pow, hj, hb]
end Axis398



namespace Axis398
structure FastWheel where
 p : Nat
 bad : Nat
 lefts : Nat
 rights : Nat
 depth : Nat

def FastWheel.coeff (w : FastWheel) (right : Bool) (j : Nat) : Nat :=
 ((if right then w.rights else w.lefts) >>> (j*12)) % 4096

def FastWheel.slot (w : FastWheel) (t : Nat) (right : Bool) (j : Nat) : Nat :=
 let m:=w.p*w.p
 let c:=w.coeff right j
 let full:=2^m-1
 if c=0 then full else
   let r:=t*t*c%m
   (full ^^^ (w.bad <<< (r%w.p))) ||| 2^r

def FastWheel.side (w : FastWheel) (t : Nat) (d : Bool) : Nat → Nat
 | 0 => 2^(w.p*w.p)-1
 | j+1 => w.side t d j &&& w.slot t d (j+1)

def FastWheel.mult (w : FastWheel) : Nat :=
 let m:=w.p*w.p
 (2^(m*2^w.depth)-1)/(2^m-1)

def FastWheel.window (w : FastWheel) (t l r : Nat) : Nat :=
 (w.side t false l &&& w.side t true r) * w.mult
end Axis398

namespace Axis398
def FastWheel.wideCoeff (w : FastWheel) (d : Bool) (j : Nat) : Nat :=
 ((if d then w.rights else w.lefts) >>> (j*16)) % 65536
def FastWheel.wideSkip (w : FastWheel) (a : Nat) : Nat :=
 (2^(w.p*w.p)-1) ^^^ (w.bad <<< a)
def FastWheel.wideSlot (w : FastWheel) (t : Nat) (d : Bool) (j : Nat) : Nat :=
 let m:=w.p*w.p
 let c:=w.wideCoeff d j
 if c=0 then 2^m-1 else
   let r:=t*t*c%m
   w.wideSkip (r%w.p) ||| 2^r
def FastWheel.wideSide (w : FastWheel) (t : Nat) (d : Bool) : Nat → Nat
 | 0 => 2^(w.p*w.p)-1
 | j+1 => w.wideSide t d j &&& w.wideSlot t d (j+1)
def FastWheel.wideWindow (w : FastWheel) (t l r : Nat) : Nat :=
 (w.wideSide t false l &&& w.wideSide t true r) * w.mult
def wide67 : FastWheel := ⟨67,0x40000000000000000800000000000000010000000000000000200000000000000004000000000000000080000000000000001000000000000000020000000000000000400000000000000008000000000000000100000000000000002000000000000000040000000000000000800000000000000010000000000000000200000000000000004000000000000000080000000000000001000000000000000020000000000000000400000000000000008000000000000000100000000000000002000000000000000040000000000000000800000000000000010000000000000000200000000000000004000000000000000080000000000000001000000000000000020000000000000000400000000000000008000000000000000100000000000000002000000000000000040000000000000000800000000000000010000000000000000200000000000000004000000000000000080000000000000001000000000000000020000000000000000400000000000000008000000000000000100000000000000002000000000000000040000000000000000800000000000000010000000000000000200000000000000004000000000000000080000000000000001000000000000000020000000000000000400000000000000008000000000000000100000000000000002000000000000000040000000000000000800000000000000010000000000000000200000000000000004000000000000000080000000000000001,0xb20c3d0a050f1b0def08ba0b5b0f600aea0c9e07b5031b010b07300de408b508440065016402810a55052d044b0f6a02160a3f108802c803210896042c0f87064208580c84077f0000,0x10d7054c0784026e039a08cf062e0229069f04eb09d40e6e107e0a5903a508d40945112410250f0807340c5c0d3e021f0f73074a01010ec10e6808f30d5d02020b47093105050a0a0000,5⟩
def wide71 : FastWheel := ⟨71,0x4000000000000000008000000000000000010000000000000000020000000000000000040000000000000000080000000000000000100000000000000000200000000000000000400000000000000000800000000000000001000000000000000002000000000000000004000000000000000008000000000000000010000000000000000020000000000000000040000000000000000080000000000000000100000000000000000200000000000000000400000000000000000800000000000000001000000000000000002000000000000000004000000000000000008000000000000000010000000000000000020000000000000000040000000000000000080000000000000000100000000000000000200000000000000000400000000000000000800000000000000001000000000000000002000000000000000004000000000000000008000000000000000010000000000000000020000000000000000040000000000000000080000000000000000100000000000000000200000000000000000400000000000000000800000000000000001000000000000000002000000000000000004000000000000000008000000000000000010000000000000000020000000000000000040000000000000000080000000000000000100000000000000000200000000000000000400000000000000000800000000000000001000000000000000002000000000000000004000000000000000008000000000000000010000000000000000020000000000000000040000000000000000080000000000000000100000000000000000200000000000000000400000000000000000800000000000000001,0xbef06a604870ecf0fe306df0e5204a11228095910860d3f080e0a1e0c5e11a501ca081a042d090e0c1508f3109f0d5b101c050b0394085a04790d8d0c87072808f2055d11e410170000,0x7c20d0b0f2a04e203ce0cd2055f0f1001890a58032b06720ba309930753020c11e70b970f840aa3079c0abe0312065603950ea6101d0b570f380624072a0c890abf0e5401cd039a0000,5⟩
def wide79 : FastWheel := ⟨79,0x40000000000000000000800000000000000000010000000000000000000200000000000000000004000000000000000000080000000000000000001000000000000000000020000000000000000000400000000000000000008000000000000000000100000000000000000002000000000000000000040000000000000000000800000000000000000010000000000000000000200000000000000000004000000000000000000080000000000000000001000000000000000000020000000000000000000400000000000000000008000000000000000000100000000000000000002000000000000000000040000000000000000000800000000000000000010000000000000000000200000000000000000004000000000000000000080000000000000000001000000000000000000020000000000000000000400000000000000000008000000000000000000100000000000000000002000000000000000000040000000000000000000800000000000000000010000000000000000000200000000000000000004000000000000000000080000000000000000001000000000000000000020000000000000000000400000000000000000008000000000000000000100000000000000000002000000000000000000040000000000000000000800000000000000000010000000000000000000200000000000000000004000000000000000000080000000000000000001000000000000000000020000000000000000000400000000000000000008000000000000000000100000000000000000002000000000000000000040000000000000000000800000000000000000010000000000000000000200000000000000000004000000000000000000080000000000000000001000000000000000000020000000000000000000400000000000000000008000000000000000000100000000000000000002000000000000000000040000000000000000000800000000000000000010000000000000000000200000000000000000004000000000000000000080000000000000000001,0xd55082410fc12fa1824021d015f0d300a2d01860195152607cf0e82041605710e3f0c6e0249099717e702be145a032a0f9e082c041d0492176d105306db083a16790db6149110c10000,0xb0c103d07650567003d164417020b310e3416db16cc033b109209df144b12f00a220bf316180eca007a15a30407153708c31035144413cf00f4080e1186102701e80aab03d007a00000,5⟩
def wide83 : FastWheel := ⟨83,0x4000000000000000000008000000000000000000010000000000000000000020000000000000000000040000000000000000000080000000000000000000100000000000000000000200000000000000000000400000000000000000000800000000000000000001000000000000000000002000000000000000000004000000000000000000008000000000000000000010000000000000000000020000000000000000000040000000000000000000080000000000000000000100000000000000000000200000000000000000000400000000000000000000800000000000000000001000000000000000000002000000000000000000004000000000000000000008000000000000000000010000000000000000000020000000000000000000040000000000000000000080000000000000000000100000000000000000000200000000000000000000400000000000000000000800000000000000000001000000000000000000002000000000000000000004000000000000000000008000000000000000000010000000000000000000020000000000000000000040000000000000000000080000000000000000000100000000000000000000200000000000000000000400000000000000000000800000000000000000001000000000000000000002000000000000000000004000000000000000000008000000000000000000010000000000000000000020000000000000000000040000000000000000000080000000000000000000100000000000000000000200000000000000000000400000000000000000000800000000000000000001000000000000000000002000000000000000000004000000000000000000008000000000000000000010000000000000000000020000000000000000000040000000000000000000080000000000000000000100000000000000000000200000000000000000000400000000000000000000800000000000000000001000000000000000000002000000000000000000004000000000000000000008000000000000000000010000000000000000000020000000000000000000040000000000000000000080000000000000000000100000000000000000000200000000000000000000400000000000000000000800000000000000000001,0x1ac61ac5146f136c09f0158b1abf19d01abc11c20e4d0ff30d400eff02391aad1aaa05681aa30df513e01a951a8f01b11a8004721a6b1a5d0cd71a351a1719ed19ae1945187315fd0000,0x230024067a077d10f9055e002a0119002d09270c9c0af60da90bea18b0003c003f158100460cf407090054005a193800691677007e008c0e1200b400d200fc013b01a4027604ec0000,5⟩
end Axis398

namespace Axis398
theorem liftSlot {p v k T c : ℕ} {a : ℤ}
    (hval : (T:ℤ)=(v:ℤ)+a*(k:ℤ))
    (hinv : a*(c:ℤ) ≡ 1 [ZMOD (p:ℤ)^2])
    (hlift : p ∣ v → p^2 ∣ v)
    (hk : k ≡ T*c [MOD p]) : k ≡ T*c [MOD p^2] := by
  obtain ⟨z,hz⟩ := Int.modEq_iff_add_fac.mp hinv
  have hn := Int.modEq_iff_add_fac.mp (Int.natCast_modEq_iff.mpr hk)
  obtain ⟨w,hw⟩ := hn
  push_cast at hw
  have hdiv : (p:ℤ) ∣ v := by
    refine ⟨a*w + p*z*T, ?_⟩
    linear_combination a*hw - hval + T*hz
  have hdiv' : p ∣ v := by exact_mod_cast hdiv
  obtain ⟨b,hb⟩ := hlift hdiv'
  apply Int.natCast_modEq_iff.mp
  apply Int.modEq_iff_add_fac.mpr
  refine ⟨(b:ℤ)*c-z*k,?_⟩
  have hbi : (v:ℤ)=(p:ℤ)^2*b := by exact_mod_cast hb
  push_cast
  linear_combination c*hval - k*hz + c*hbi

structure Wheel where
  p : ℕ
  skip : Array ℕ
  leftInv : Array ℕ
  rightInv : Array ℕ

def Wheel.coef (w : Wheel) (right : Bool) (j : ℕ) : ℕ :=
  (if right then w.rightInv else w.leftInv).getD j 0

def signOffset (right : Bool) (j : ℕ) : ℤ :=
  if right then -(924*(j:ℤ)) else 924*(j:ℤ)

def Wheel.Valid (w : Wheel) : Prop :=
  (∀ a : Fin w.p, ∀ b : Fin (w.p^2), b.val % w.p ≠ a.val →
    (w.skip.getD a.val 0).testBit b.val = true) ∧
  ∀ d : Bool, ∀ j : Fin 37, w.coef d j=0 ∨
    signOffset d j * (w.coef d j : ℤ) ≡ 1 [ZMOD (w.p:ℤ)^2]

def Wheel.slot (w : Wheel) (t : ℕ) (right : Bool) (j : ℕ) : ℕ :=
  let c := w.coef right j
  if c=0 then 2^(w.p^2)-1 else
    let r := (t^2*c) % (w.p^2)
    w.skip.getD (r % w.p) 0 ||| 2^r

theorem Wheel.slot_bit {w : Wheel} (hw : w.Valid) (hp : 0<w.p)
    {t k j v : ℕ} {d : Bool} (hj : j<37)
    (hv : (t^2:ℕ) = (v:ℤ) + signOffset d j*k)
    (hlift : w.p ∣ v → w.p^2 ∣ v) :
    (w.slot t d j).testBit (k%(w.p^2))=true := by
  let c := w.coef d j
  let M := w.p^2
  have hm : 0<M := Nat.pow_pos hp
  have hu : k%M<M := Nat.mod_lt _ hm
  let U:=k%M
  let r:=t^2*c % M
  have hh : w.p ∣ M := ⟨w.p, by simp [M,pow_two]⟩
  by_cases hc : c=0
  · simpa [Wheel.slot,←show c=w.coef d j from rfl,hc,Nat.testBit_two_pow_sub_one,M] using hu
  · change ((if c=0 then 2^M-1 else w.skip.getD (r%w.p) 0 ||| 2^r).testBit U) = true
    rw [if_neg hc, Nat.testBit_or]
    by_cases he : U%w.p=r%w.p
    · have hsmall : k ≡ t^2*c [MOD w.p] := by
        simpa [U,r,Nat.mod_mod_of_dvd _ hh,Nat.ModEq] using he
      have hi := (hw.2 d ⟨j,hj⟩).resolve_left hc
      have hlarge := liftSlot hv hi hlift hsmall
      have hre : r=U := hlarge.symm
      simp [hre]
    · have hskip := hw.1 ⟨r%w.p,Nat.mod_lt _ hp⟩ ⟨U,hu⟩ he
      change (w.skip.getD (r%w.p) 0).testBit U = true at hskip
      rw [hskip, Bool.true_or]
end Axis398

namespace Axis398
def Wheel.side (w : Wheel) (t : ℕ) (d : Bool) : ℕ → ℕ
  | 0 => 2^(w.p^2)-1
  | j+1 => w.side t d j &&& w.slot t d (j+1)

def Wheel.window (w : Wheel) (t left right lim : ℕ) : ℕ :=
  let m:=w.p^2
  tile m (w.side t false left &&& w.side t true right) ((lim/m).log2+1)

end Axis398

namespace Axis398
def skipBase (p a : ℕ) : ℕ :=
  (tile p ((2^p-1) ^^^ 2^a) (p.log2+1)) % (2^(p^2))

theorem skipBase_bit {p u a : ℕ} (hp : 0 < p) (hu : u < p^2) (ha : u%p ≠ a) :
    (skipBase p a).testBit u=true := by
  have hb : ((2^p-1) ^^^ 2^a).testBit (u%p)=true := by
    simp [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow,
      Nat.mod_lt _ hp,Ne.symm ha]
  have hdiv : u/p < p := (Nat.div_lt_iff_lt_mul hp).2 (by simpa [pow_two] using hu)
  have ht := tile_bit (p.log2+1) (Nat.mod_lt u hp) hb
    (hdiv.trans (Nat.lt_log2_self (n:=p)))
  simpa [skipBase,Nat.testBit_mod_two_pow,hu,Nat.mod_add_div] using ht

theorem Wheel.valid_compact {w : Wheel} (hp : 0<w.p)
    (ht : ∀ a : Fin w.p, w.skip.getD a.val 0=skipBase w.p a.val)
    (hc : ∀ d : Bool, ∀ j : Fin 37, w.coef d j=0 ∨
      signOffset d j * (w.coef d j : ℤ) ≡ 1 [ZMOD (w.p:ℤ)^2]) : w.Valid := by
  refine ⟨?_,hc⟩
  intro a b h
  rw [ht]
  exact skipBase_bit hp b.isLt h
end Axis398

namespace Axis398
def wheel19 : Wheel := ⟨19,Array.ofFn (fun a : Fin 19 => ((2^(19*19)-1) ^^^ (((2^(19*19)-1)/(2^19-1)) <<< a.val))),#[0x0,0x54,0x2a,0x1c,0x15,0x59,0xe,0xc,0xbf,0xfa,0xe1,0x12f,0x7,0x3e,0x6,0x96,0x114,0x119,0x7d,0x0,0x125,0x4,0x14c,0xc0,0xb8,0x5a,0x1f,0x144,0x3,0x153,0x4b,0x1a,0x8a,0x65,0x141,0xdb,0xf3],#[0x0,0x115,0x13f,0x14d,0x154,0x110,0x15b,0x15d,0xaa,0x6f,0x88,0x3a,0x162,0x12b,0x163,0xd3,0x55,0x50,0xec,0x0,0x44,0x165,0x1d,0xa9,0xb1,0x10f,0x14a,0x25,0x166,0x16,0x11e,0x14f,0xdf,0x104,0x28,0x8e,0x76]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem valid19 : wheel19.Valid := by
  apply Wheel.valid_compact (by decide) <;>
  decide +kernel
def wheel23 : Wheel := ⟨23,Array.ofFn (fun a : Fin 23 => ((2^(23*23)-1) ^^^ (((2^(23*23)-1)/(2^23-1)) <<< a.val))),#[0x0,0x4b,0x12e,0x19,0x97,0xf,0x115,0x139,0x154,0x169,0x110,0x67,0x193,0x174,0x1a5,0x5,0xaa,0xa0,0x1bd,0xab,0x88,0x1c9,0x13c,0x0,0x1d2,0x3,0xba,0x1d9,0x1db,0xb9,0x10b,0x9c,0x55,0x183,0x50,0x17c,0x1e7],#[0x0,0x1c6,0xe3,0x1f8,0x17a,0x202,0xfc,0xd8,0xbd,0xa8,0x101,0x1aa,0x7e,0x9d,0x6c,0x20c,0x167,0x171,0x54,0x166,0x189,0x48,0xd5,0x0,0x3f,0x20e,0x157,0x38,0x36,0x158,0x106,0x175,0x1bc,0x8e,0x1c1,0x95,0x2a]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem valid23 : wheel23.Valid := by
  apply Wheel.valid_compact (by decide) <;>
  decide +kernel
def wheel31 : Wheel := ⟨31,Array.ofFn (fun a : Fin 31 => ((2^(31*31)-1) ^^^ (((2^(31*31)-1)/(2^31-1)) <<< a.val))),#[0x0,0x3a7,0x3b4,0x278,0x1da,0xbb,0x13c,0x334,0xed,0x213,0x23e,0x55,0x9e,0x3bf,0x19a,0x2bf,0x257,0x37,0x2ea,0x22b,0x11f,0x392,0x20b,0xa6,0x4f,0x266,0x3c0,0xb1,0xcd,0x2b7,0x340,0x0,0x30c,0x29d,0x1fc,0xa4,0x175],#[0x0,0x1a,0xd,0x149,0x1e7,0x306,0x285,0x8d,0x2d4,0x1ae,0x183,0x36c,0x323,0x2,0x227,0x102,0x16a,0x38a,0xd7,0x196,0x2a2,0x2f,0x1b6,0x31b,0x372,0x15b,0x1,0x310,0x2f4,0x10a,0x81,0x0,0xb5,0x124,0x1c5,0x31d,0x24c]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem valid31 : wheel31.Valid := by
  apply Wheel.valid_compact (by decide) <;>
  decide +kernel
def wheel43 : Wheel := ⟨43,Array.ofFn (fun a : Fin 43 => ((2^(43*43)-1) ^^^ (((2^(43*43)-1)/(2^43-1)) <<< a.val))),#[0x0,0x737,0x738,0x4d0,0x39c,0x455,0x268,0x210,0x1ce,0x403,0x5c7,0x150,0x134,0x2c7,0x108,0x3da,0xe7,0x366,0x59e,0x4f1,0x680,0xb0,0xa8,0x415,0x9a,0x6a5,0x500,0x627,0x84,0x1fe,0x1ed,0x686,0x410,0x70,0x1b3,0x4bf,0x2cf],#[0x0,0x2,0x1,0x269,0x39d,0x2e4,0x4d1,0x529,0x56b,0x336,0x172,0x5e9,0x605,0x472,0x631,0x35f,0x652,0x3d3,0x19b,0x248,0xb9,0x689,0x691,0x324,0x69f,0x94,0x239,0x112,0x6b5,0x53b,0x54c,0xb3,0x329,0x6c9,0x586,0x27a,0x46a]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem valid43 : wheel43.Valid := by
  apply Wheel.valid_compact (by decide) <;>
  decide +kernel
def wheel47 : Wheel := ⟨47,Array.ofFn (fun a : Fin 47 => ((2^(47*47)-1) ^^^ (((2^(47*47)-1)/(2^47-1)) <<< a.val))),#[0x0,0x202,0x101,0x66c,0x4d1,0x74e,0x336,0x185,0x6b9,0x224,0x3a7,0x352,0x19b,0x4cd,0x513,0x830,0x7ad,0x226,0x112,0x6eb,0x624,0x362,0x1a9,0x5b7,0x51e,0x176,0x6b7,0x397,0x6da,0x5b9,0x418,0x5e9,0x827,0x6dc,0x113,0x735,0x89],#[0x0,0x69f,0x7a0,0x235,0x3d0,0x153,0x56b,0x71c,0x1e8,0x67d,0x4fa,0x54f,0x706,0x3d4,0x38e,0x71,0xf4,0x67b,0x78f,0x1b6,0x27d,0x53f,0x6f8,0x2ea,0x383,0x72b,0x1ea,0x50a,0x1c7,0x2e8,0x489,0x2b8,0x7a,0x1c5,0x78e,0x16c,0x818]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem valid47 : wheel47.Valid := by
  apply Wheel.valid_compact (by decide) <;>
  decide +kernel
def wheel59 : Wheel := ⟨59,Array.ofFn (fun a : Fin 59 => ((2^(59*59)-1) ^^^ (((2^(59*59)-1)/(2^59-1)) <<< a.val))),#[0x0,0x849,0xaf1,0x2c3,0xc45,0xc89,0x82e,0x12f,0xcef,0x574,0xd11,0x968,0x417,0x5de,0x764,0x8b6,0xd44,0xd49,0x2ba,0xbe3,0xd55,0x65,0x4b4,0x517,0x8d8,0x53a,0x2ef,0xae2,0x3b2,0xc02,0x45b,0x125,0x6a2,0x7ab,0xd71,0x5ad,0x15d],#[0x0,0x550,0x2a8,0xad6,0x154,0x110,0x56b,0xc6a,0xaa,0x825,0x88,0x431,0x982,0x7bb,0x635,0x4e3,0x55,0x50,0xadf,0x1b6,0x44,0xd34,0x8e5,0x882,0x4c1,0x85f,0xaaa,0x2b7,0x9e7,0x197,0x93e,0xc74,0x6f7,0x5ee,0x28,0x7ec,0xc3c]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem valid59 : wheel59.Valid := by
  apply Wheel.valid_compact (by decide) <;>
  decide +kernel
end Axis398

namespace Axis398
def axisLimit (t l r : Nat) : Nat :=
  let maxk:=112966
  let a:=t*t
  min (if l=0 then maxk else a/(924*l)) (if r=0 then maxk else (3131438992-a)/(924*r))

def maskGroup (t b : Nat) : Nat :=
  let l:=5*b
  let r:=30-(l+4)
  let lim:=axisLimit t l r
  let capmask:= ((2^(lim+1)-1) ^^^ 1)
  capmask &&& wheel19.window t l r lim &&& wheel23.window t l r lim &&&
    wheel31.window t l r lim &&& wheel43.window t l r lim &&&
    wheel47.window t l r lim &&& wheel59.window t l r lim

def axisMask (t : Nat) : Nat :=
  (List.range 7).foldl (fun acc b => acc ||| maskGroup t b) 0
end Axis398

namespace Axis398
def fast19 : FastWheel := ⟨19,0x40000800010000200004000080001000020000400008000100002000040000800010000200004000080001,0xf30db14106508a01a04b15300314401f05a0b80c014c00412500007d11911409600603e00712f0e10fa0bf00c00e05901501c02a054000,0x7608e0281040df14f11e01616602514a10f0b10a901d1650440000ec0500550d316312b16203a08806f0aa15d15b11015414d13f115000,9⟩
def fast23 : FastWheel := ⟨23,0x4000008000010000020000040000080000100000200000400000800001000002000004000008000010000020000040000080000100000200000400000800001,0x1e717c05018305509c10b0b91db1d90ba0031d200013c1c90880ab1bd0a00aa0051a517419306711016915413911500f09701912e04b000,0x2a0951c108e1bc17510615803603815720e03f0000d504818916605417116720c06c09d07e1aa1010a80bd0d80fc20217a1f80e31c6000,8⟩
def fast31 : FastWheel := ⟨31,0x40000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001,0x1750a41fc29d30c0003402b70cd0b13c026604f0a620b39211f22b2ea0372572bf19a3bf09e05523e2130ed33413c0bb1da2783b43a7000,0x24c31d1c51240b500008110a2f431000115b37231b1b602f2a21960d738a16a10222700232336c1831ae2d408d2853061e714900d01a000,8⟩
def fast43 : FastWheel := ⟨43,0x40000000000800000000010000000000200000000004000000000080000000001000000000020000000000400000000008000000000100000000002000000000040000000000800000000010000000000200000000004000000000080000000001000000000020000000000400000000008000000000100000000002000000000040000000000800000000010000000000200000000004000000000080000000001000000000020000000000400000000008000000000100000000002000000000040000000000800000000010000000000200000000004000000000080000000001,0x2cf4bf1b30704106861ed1fe0846275006a509a4150a80b06804f159e3660e73da1082c71341505c74031ce21026845539c4d0738737000,0x46a27a5866c93290b354c53b6b511223909469f3246916890b924819b3d365235f6314726055e917233656b5294d12e439d269001002000,7⟩
def fast47 : FastWheel := ⟨47,0x4000000000008000000000010000000000020000000000040000000000080000000000100000000000200000000000400000000000800000000001000000000002000000000004000000000008000000000010000000000020000000000040000000000080000000000100000000000200000000000400000000000800000000001000000000002000000000004000000000008000000000010000000000020000000000040000000000080000000000100000000000200000000000400000000000800000000001000000000002000000000004000000000008000000000010000000000020000000000040000000000080000000000100000000000200000000000400000000000800000000001,0x897351136dc8275e94185b96da3976b717651e5b71a93626246eb1122267ad8305134cd19b3523a72246b918533674e4d166c101202000,0x81816c78e1c507a2b84892e81c750a1ea72b3832ea6f853f27d1b678f67b0f407138e3d470654f4fa67d1e871c56b1533d02357a069f000,6⟩
def fast59 : FastWheel := ⟨59,0x4000000000000008000000000000010000000000000020000000000000040000000000000080000000000000100000000000000200000000000000400000000000000800000000000001000000000000002000000000000004000000000000008000000000000010000000000000020000000000000040000000000000080000000000000100000000000000200000000000000400000000000000800000000000001000000000000002000000000000004000000000000008000000000000010000000000000020000000000000040000000000000080000000000000100000000000000200000000000000400000000000000800000000000001000000000000002000000000000004000000000000008000000000000010000000000000020000000000000040000000000000080000000000000100000000000000200000000000000400000000000000800000000000001000000000000002000000000000004000000000000008000000000000010000000000000020000000000000040000000000000080000000000000100000000000000200000000000000400000000000000800000000000001,0x15d5add717ab6a212545bc023b2ae22ef53a8d85174b4065d55be32bad49d448b67645de417968d11574cef12f82ec89c452c3af1849000,0xc3c7ec0285ee6f7c7493e1979e72b7aaa85f4c18828e5d340441b6adf0500554e36357bb9824310888250aac6a56b110154ad62a8550000,6⟩
end Axis398

namespace Axis398
def fastGroup (t b : Nat) : Nat :=
  let l:=5*b
  let r:=30-(l+4)
  let lim:=axisLimit t l r
  let capmask:= ((2^(lim+1)-1) ^^^ 1)
  capmask &&& fast19.window t l r &&& fast23.window t l r &&&
    fast31.window t l r &&& fast43.window t l r &&&
    fast47.window t l r &&& fast59.window t l r

def fastMask (t : Nat) : Nat :=
  (List.range 7).foldl (fun acc b => acc ||| fastGroup t b) 0
end Axis398

namespace Axis398
abbrev Inert := {p : ℕ // p.Prime ∧ p % 4 = 3}
end Axis398





namespace Axis398
def strongGroup (t b : Nat) : Nat :=
  let l:=5*b
  let r:=30-(l+4)
  fastGroup t b &&& wide67.wideWindow t l r &&& wide71.wideWindow t l r &&&
    wide79.wideWindow t l r &&& wide83.wideWindow t l r
def strongMask (t : Nat) : Nat :=
  (List.range 7).foldl (fun acc b => acc ||| strongGroup t b) 0
end Axis398

namespace Axis398
def stripe (p : Nat) : Nat := (2^(p*8192)-1)/(2^p-1)
def axisGuard (p t l r bits : Nat) : Nat :=
 if t%p=0 ∧ p ≤ max l r then bits &&& stripe p else bits
def guardedGroup (t b : Nat) : Nat :=
 let l:=5*b
 let r:=30-(l+4)
 axisGuard 23 t l r (axisGuard 19 t l r (strongGroup t b))
def guardedMask (t : Nat) : Nat :=
 (List.range 7).foldl (fun acc b => acc ||| guardedGroup t b) 0
end Axis398

namespace Axis398.HintData
def hintRules : Array (Inert × Nat) := #[
  (⟨19,by decide +kernel⟩,0x1209060e0f03080702110c0b1004050d0a0100),
  (⟨23,by decide +kernel⟩,0x160b0f1109130d14051002150712030a040e06080c0100),
  (⟨31,by decide +kernel⟩,0x1e0f0a170605161b18030e12130b021d140c0d111c0704091a190815100100),
  (⟨43,by decide +kernel⟩,0x2a150e2011070610131e271921031408051f090f02291c220c262317280a12040d181b25241a0b1d160100),
  (⟨47,by decide +kernel⟩,0x2e171f231c2714291a0e112b120a192c0b0d2a072620022d0f09280522240316251d041e2115061b08130c10180100),
  (⟨59,by decide +kernel⟩,0x3a1d272c2f312a160d3510360915370b34241f380e08291b2122182802391323191a2012332d031c170730042632052b062e25110a0c0f141e0100),
  (⟨67,by decide +kernel⟩,0x42211632280b131934140627242b3a2e3f1a070a3303203508123e371e1d361702412c0d26250c05313b0e234010393c29041509181f1c3d2f0f2a30381b112d220100),
  (⟨71,by decide +kernel⟩,0x46232f350e3b0a3e3f073a413c05341f194338271b1d2544111e1526161a10332b300245171c14372d312132293603222a2c200f042e2813420b060d4008093d0c391218240100),
  (⟨79,by decide +kernel⟩,0x4e271a3b3f0d2d4523472b2e063e154a4139364b0f3d18173c03261f31321c2543480944201b024d342f0b46070c2a331d1e30294c13383712400419160e053a11492124082c0a2242101435280100),
  (⟨83,by decide +kernel⟩,0x5229373e2145471f2e3a0f4c334d0b392717301d4f31122649432b50142f0846053d40354a18113802511b423b091e13164e0d4b243f0328100a2d41220436233c2c1a48062007441925340c0e32151c2a0100),
  (⟨103,by decide +kernel⟩,0x6633224d29112c5a50481c3c5f16302d06284124310e5e1e46633d0b47185d4a4e03321440544212054c5b07102f2e0f15230265445258393857600c1b6255251327533564191d0a4f205c2a04214909593643263f613a3751082b4b1f170d3b563e1a45340100),
  (⟨107,by decide +kernel⟩,0x6a35475040593d285f2044624a5439142c652d1038225d314d25672a3b52450a5e1637681a4c60083c1c66111364424e185c5648026923150f531d2907585a054f2f630b1f510334550d612619304104461e3a0e49335b3e063f5732172109274b0c432e122b1b24360100),
  (⟨127,by decide +kernel⟩,0x7e3f2a5f4c15126f0e26174a27096e7770071413064b0b2542532f442337567b32381d43180a0d4960033e654f451b5239217a6973571e223151635b662b027d5419241c2e4e5d61280c16055e462d643a301a417c1f367275673c62474d0429485c3b502c3d5a7434796c6b780f0811765835685971106d6a332055400100),
  (⟨131,by decide +kernel⟩,0x824157621a6d38311d0d77780a1c605a4d503e486a7d4a3c6e05610e0930262d7f6874282e1f2f24733543802025271e083771442a7232076c466f1849134f5802812b34703a6b143d177c5111593f124c7b655c5e6303404e105f5464555b0f1b04565d537a75227e15473906193b453336292367790b0c7666524b1669212c420100),
  (⟨139,by decide +kernel⟩,0x8a452e686f1777346c7d65512081251a313675845678066e321024867358820d505e871b0f8039423d2b2a3c6903443711196d0876123043277f6a2c29414b4c3e28382f02895c53634d3f404a625f210c64485b7915831e727a544788224f61604e49520b7c70042d3b7e09331805677b591d8513350716555a71660a6b3a260e1f5714741c235d460100),
  (⟨151,by decide +kernel⟩,0x964b32711e192b84430f60583a610a42476d8f537330692c061d7b7c1a057021206f4582669378755185071868806a1672034a5a5e898c3e620d574e63388b5c48100983236e11415b330295643c56862974148e874f3b0c5f3449408a35590b0e393d4d9425812d172f7f901246221f0431155228777627927d1b1c7a916b2e672444082a50558d365d3f378854136c7e7926654c0100),
  (⟨163,by decide +kernel⟩,0xa251367a411b5d3d12724a5f19804c7073093c391f2555810d5e0640762615384f8b9556161e756e9f614864867c34929958932f7b035020143b3a13085c771c05795a97899c652b600b710f7f8c213702a16c82172494329843783e071a0c492a9e872c479b9069688f8353a02874104b0a116f271d3f5b4204352e858d4d0e18546b8e7d2d639d4596224e7e846a679a303357238a4459319166468862296d520100),
  (⟨167,by decide +kernel⟩,0xa6536f7d648b8f9225325b994d9b59496c667b199f811da0147a44a11780467856363e330991896039a342948d6287505c0a243d3f2255a4295f96403423353c952ba21b791f7f6d1058769c0d985d30867002a53721774a0f9a0b314f973a28882e8c057c126b7284736711487e035285686a839d4b5720451a1365046e471e169e746971512f61279006632d93078a26088e2c413b5e4e0c5a0e4c758215181c432a38540100),
  (⟨179,by decide +kernel⟩,0xb25977868f9533439fa141a43773a77b15a971aa117a46528875359325ad7f978d642eae1d924e5530629a3daf236329544407941b740da39d6c5bb02c997da50ba00832531779574c6869495627918489184531284d487802b13b6b668b826e9b2a2f228c5d6a4a4b675c3a9c6081ab13a80e361a870358471610a63f981fac6f5f8a509004761951835e65219605854f261c34068e207e3e2b616d39a209420a9e380c407c0f72121470801e242d3c5a0100),
  (⟨191,by decide +kernel⟩,0xbe5f7f8f269f6da76a1334af2c968cb392350a69641a53b75416634b4f469ab951493c7aa0058e94b132970dae8941bb982ab00b12917d8543877b23484d61bc2f8839849b1e4e3d22501c623e471d4a21b81719b6ab5a666757aaa4738002bd3f4c1b15685859651409a6a8079e75a278815da36f9d8271a1243b863790035e72779c44387c3a422eadb40f9527047e3611b2288d0e2b31ba1f4583766e06257970745ca96b086ca55b56b58a2d0c332993108bac55185220993040600100),
  (⟨199,by decide +kernel⟩,0xc66342959f218eae16b3127499473557750bb2bdb409ad3abfb08c87307e4d8f069e6c692b5933c2a55a256854ba7f1d86c327580f467ba7c018ac3f898a3cab9603624f7c360e98a97982901f7d446171b6bb2d67761034262aa45d5ca39b72504302c58477552c246b6a239da193b751609a0c115666834aa837454e1e2fb9914b7865c4311c8b3d3e881baf07204c81b86fa00441aa480d735fa26d2205946e9c5e5b29c1387a4997403b17088d1abe130a15bc527092802e53b514b11939a6283285640100),
  (⟨211,by decide +kernel⟩,0xd269469e2a231e4fa415737b920f0e913e526f740aa337a787497d71500722b2b31f062939a1773a24059dbb4b85cabd9bad5b8ecfa817a22528766d53119059c6c394799f03687e1a862dba89a5081d70123d6c8bb861c7408f33ac9865bfc857b782c05e977f4702d18c543c7513511c7c0b146e3b27a044930c721b486796c163b6cb2e4a19a64db9556bd0345a3f100d7a43c280665dabae31bc2b044578263816094e881836ceaf995c329aaacdb42021b1cc8362568a4c2c9c30c95f64819542c5c4415860be2f84b5b0a9358d6a0100)]
private def hintRow0 : List (Nat × Nat) := [(127,0x500001006008020),(2413,0x2),(2921,0x40),(3937,0x28341c00580602014028220183ff000802012028020000e0700a0),(5461,0x4200042703ff10040),(5969,0x4200140583ff1000008040),(7493,0x10960100402004010140),(8509,0x109c01084010000),(9017,0x84000060),(10033,0x42004201006010040),(10541,0x109401081010840),(13081,0x1e358042),(13589,0x4210842),(16129,0x210842),(16637,0x10842108421088150000),(17653,0x10842),(19177,0x42987ff89441),(20701,0x50042ffc421007310840),(21209,0x10002109431a04210865),(22733,0x10840000421080001440),(24257,0x108429180210802),(25273,0x108e602c420896059042101a0),(26797,0x42100420986020440),(28321,0x421080270e00ffc4000842181c31084001440),(28829,0x1004210842),(30353,0x4210802108a8109e5),(31877,0x48310841),(33401,0x108421084200000),(34417,0x8008802108421094510842088a310040),(35941,0x13c423bc421084010842200411000d),(38989,0x10842280425a042108021006f),(39497,0x4210842790400884200802),(42037,0x421184010842108200184010802),(44069,0x4210842515a410a461004208002),(45593,0x100400144203480),(45847,0x14010842108411094510842108422804200c0208042009650880210822108c3108120344208803ffc0200402008421082210822108050080202c0000000),(46609,0x4000442ffe41108421144010842),(48133,0x108641080028c420084210002),(48641,0x401082210842035c21800210842008021086520442),(53213,0x108421008e00c2b6c442),(54737,0x1c420080200842),(55499,0x143108021080251042108031080810802ffc42108020080210064008423a4400084279c0203c8d100422804000000)]
private def hintRow1 : List (Nat × Nat) := [(1,0x140),(2033,0x0),(2287,0x81e010040),(6859,0x70000),(9907,0x1084240040),(10669,0x421b8a01004210042181a010000),(11939,0x401acc350002),(13463,0x401084010840),(14479,0x221084001042),(17273,0x1451094309442108425846010822104220884220c221084210842104020004208840108c45004010822088200800008020),(19051,0x628421084010842),(19559,0x1084210842),(21337,0x6004108c2260c0210865100ef1084210820110041088a0082048002),(23623,0x1084208842109a560c4000840),(25147,0x2884258c4251c4270040),(27179,0x2904210842594422a94423c2200802),(28703,0x42108021084210820),(28957,0x42108c01084210842004241084208842108426886b20c2022d011004210808088421084210442080231084210402200423002210840590226944208842100265102223442109000882008842690401904008c22100400882208822),(31751,0x1080410842),(35561,0x421084202842108421084210841108421084213c421088a10822514a152424),(36577,0x22c421906210842ffc831084b1088b1084210842794022806b4c84000160),(37339,0x842108221084219c0200941),(37847,0x4210842104421084210842108a0),(39371,0x22089c310841108420882c10841),(40133,0x4210842ffc41208421084200c411940010842),(40387,0x108422848708842108421092e0084010000),(41911,0x4210802108020816300440),(42673,0x108421b442109065106000842),(43943,0x8042108427ac421b002),(44959,0x8219fff),(46483,0x421044208842108411092a10980108e0008ab088221082010041444201084210802104425b913108c710842108221084210842088221080210841104221082242c422984200949088220282079c4110840108220a8200a4421080210802108420804010842028421080210842108421084210826109ea10960108426042210442108421084208842088227216f108424a042404421084110809004097280a10820088421084200842088021084268801080223a8120c042109e50884280842088421083008842108412c841108421084010841108425312a10842108424984200442088ec1044208042108e510442800420a0223842a109692c0421082e08840088221084110842108425a02010842088411084251441108421090c3302010842104013844208842109b00080010842108420304210842798000084210842008c100bff00841ffc42005651004200842108421080210842108420080110402ffd0910842000425144210800108003a8013b00110842008421000a10141108ea10413108420184110927104410144110842008411090010bff0080d494421092b0040202d01ffd811080a000000084200041008aa3840000802020ed008401044200800000400040b108021080910442008410080210802104410080e514421084110841824421044210042108405880a008401000000000),(49531,0xa110a64109a2),(50293,0xa10842108011084001042290421004252c42083ff1004200800),(51563,0x24d3100258c421004210841),(52579,0x108011082b),(53087,0xf108ad)]
private def hintRow2 : List (Nat × Nat) := [(383,0x40),(1399,0x421804038040),(1907,0x405804010000),(4447,0x26),(8257,0x105ca1084210020),(13591,0x412042209040),(14353,0x242cc640100329989513ff4006b2a46458160003ff18060200001820b38080),(18671,0x68fff5a44289144),(19687,0x9201004210005),(20957,0x188400944238c42100021084210842108422200c129430804000800),(21211,0x20c421800018040108421004210888),(24767,0x290ae108681084210860),(25021,0x16619c220302050c4010440108831084010842),(25783,0x108060080200842008420084203842108021084d3280a008224800a00804108020080210842108421080270042109a71086b10842ffc021084010842108420084210802108021b0421080638c42101835384210803100421084200c42108427a442008421a00c00842100023ac40008421080e00d8039002108425004280c4200803008c3108e3109601080210042228420080200802108420084010802008420084210842008421098304c40510421004210842108421084210842109460098010842108021086710bff100031c8021084222c42109e010842008421080210842108030080403002008021000202c0e00842108831804210883008420084200840108023ac9070c420240210842108426004252403255ab108ca5904010902008424a80410842008420084210802008421088c19260008421080a00842ffc4019003108420204200c42108400096810042108401080458bff128021084220c8d1084230c0a100020884210bff10002ffc4200840109730092d100061084210042108401089110802108691084210842100021098610842024420080202c4200842008420080210802108420084010bff5a0671086a1006a100421084202c02108021084260c426904048c4010903109c41084000842ffc421080600802023ff1084210840020021080d70c421008affc42008426246b108021080210804108e31080230180500421014310d0d43042ffc0210880108875984200842109441084210802101431000210802730e6100420188b108421016d10943008021084210004108021b54921c0c108401000271c4210842400020306002c420084060c020096010842009e010842ffc40108021006010963100400192c10842008021084210842200401000200c02108c0534400084048042019401080210040108420090a008021004210040034891000202804108421086f1080288002010022344200963008426900250006100020084000806108021084000842109403806b100400084200860008020084000807008406800250040020022000c180c010040100022000d1004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),(29339,0x1084210842ffc6b),(30101,0x85594af004ab63486204ad1948e3ac6019cea50246014a819c8350c201ac60333ff693ffffca08cfff82004195c5501c708143200c1ffd23ffcc950c6500d8b19809),(33403,0x24108220888c41002),(33911,0x4242c021084200840),(36451,0x4210842108421092400842),(37721,0x1044210842108a21a84210aa10084258fff089441084001000),(39499,0x108411084232c4010842),(40769,0xb10842108801080140cc3088420a8421084210842),(41023,0x6d1088a1a842483ff00002),(43817,0x10842108021084010842109c56a804108424b44222842104e93accd10840108421084002c4000802103ff),(44071,0x670ac420084210842),(44579,0x108421080431c02),(44833,0x108221082c108694b442108e400840),(46103,0x42088425106a108009900b),(46357,0x2109a31084210c41ffc4210041),(47119,0x109a31a4421080100c02108401080b),(51691,0x4210842108421084202c4200002),(52961,0x190c31000a004421080b),(54739,0x1004210801ffc425144208002108421096000840108400080000000)]
private def hintRow3 : List (Nat × Nat) := [(1019,0x1004000040),(1273,0x40),(2543,0x40),(3559,0x401004030160),(5591,0x4008000),(6607,0x0),(10163,0x20139842),(12449,0x421104220080),(12703,0x51c4058020),(17783,0x29822008421a842100421084010040),(19561,0x91835906bffc6a410a30ac80194c07206b98d4451c606a56801180500c308164181a0),(20323,0xc421084010460),(22609,0x401b44208083008c00884210842088221084268442109e5108424ac6d58c401014c2404220023100ab0a0226104010bff2ac4010022590425804208840108400882208c2000020080200000000020080200802008020),(23371,0x10842ffe20100421084210802),(23879,0x109641004211c42),(26927,0x1084260822108a31088110840),(27943,0x4210a27791c030040),(29213,0x42504421944260d80108421044018041),(33023,0x6108c42618421084229042109a0),(33277,0x1210842ffd41ffc6410842008021a000),(34039,0x4208064008601000310020),(37087,0x1084212c021086002c4220c0a108421084210803),(38611,0x4271c22101c868842100421084010802ffc421080852040),(39119,0x421084210842108e600e63ffc4232c42108020004010004),(39881,0x1086d500044a96100c4240da3109e0020420084228040100644380210842008421086410923108022304210840108a3108420042410820108c4108421904271440),(41659,0x1092b108021086510802),(42421,0x613ff108421084210842109431084258c0200442),(43691,0x100421084019042103ff00800),(45977,0xd108421086b108421084210842105070802223c421082208842104411094310842108420802810042108020884210842105c00884210842088421084210840108041080201802284421b041105490044111402101a200841018ab108421084123041004c110842104410081300002008020100000840310406000a),(49279,0x1182200842008a000801),(49787,0x1acc800442),(50041,0x8168042330420080408802)]
private def hintRow4 : List (Nat × Nat) := [(131,0x40),(1909,0x20),(2671,0x10000100001004020000),(4703,0x1004108000),(7243,0x18410040),(10799,0x80d80),(12323,0x5004258122),(13339,0x42),(14101,0x10bff1080288040100421084210040),(17911,0x2101cc3800110042),(18673,0x1495104220c40108421080410ab010481),(20197,0x4258c421084010020108411940200842028c208840ffc400080000000),(20959,0x421054061042109e15004110042),(21467,0x1084210842100801086d1004210000),(22483,0x42108420084210020),(24007,0x10a108221a0421080010802),(28579,0x10842328221080f),(29849,0x420084210842100424108c4a0400100c0890300840108420086b004cc0084210040180421084000400000000000000000),(30103,0x22100421084110880),(31627,0x42330421098b1014300802),(32897,0xa110842108600884e080a41084210020a10421802410040),(33151,0x42108421098ba2042438421084210800),(36961,0x8201044220c41108010884208ca40984259022108a410802100a400840993ff0820d104221084283841088421084208c420b4223bc42108220904208842385a50084259801108421082210840008230906c1094010822088421080210810108420096600042611840080202840),(38231,0x1084210864055641084241042),(40517,0x1ac87ffc0f50c03191453ac834948151c043306a0202a585412008300d630b02300d4922ce30948b21614714e63806c695812a86c018072286919bff50000),(40771,0x420ac4210bff10842190035204218042108421084210402),(45343,0x420088a0082410800),(46867,0x42020402888e008c110840),(50423,0x1604344200042),(51439,0x1004210822108420280101442),(52963,0x4210802),(54487,0x40310421088544042108421044200802108411040223c0200401)]
private def hintRow5 : List (Nat × Nat) := [(1783,0x1004010040),(3053,0x100401002020040000401004000000),(3307,0x0),(4577,0x421082008040),(4831,0xa0200001004010040),(6863,0x406004010040),(7879,0x104422004108000),(8387,0x103ff),(9403,0x31120),(12451,0x1084188c4010060),(12959,0x1084228040),(16007,0xa441000),(20071,0x422a8421084232c8510842),(20833,0xffd63390421084010842109e61004210c40),(22103,0x922280719d4351d63250a620ca12248a38ce03a46409881204c46998304ced080ab1842848407684a15106d31c6109c6008d60019a0392530183158c83190805a8b220d873918828fff09166ffc050054628dc01a40150d48428a3093ff70c640a067704835200d8942321423206450050a22ce39d0a722a015300161a6308025ffc201b469610c5900805146b1814399c2459c853286a2006f1bc005206c1822b281a388188014ec324866012fffc83524aa69025380a01942062080ffcaa8b0a7500800a160080035808019020183ffa800305029601c550180190299018032c2450069090232290f80024200ab000a018023080e00a82609023500298bcc31942309829098a008c2509828200230802008020080200802008020080200002008020080200802008020000200802008020080200802008020080200800008020000200800008020080200802008020080200002008020080200002008020080200002008020),(22357,0x2c108225858709c421002210040),(23627,0x4200200),(27691,0x163684421080229d81),(29723,0xaa009c81084210442109a31080200802),(29977,0x606010101cceffcea5106a190258b561ffc6b50c64190243b08300dc7684600146b00d6391d8079061801660814069588814831900890c6029a0600525481076ac80),(31247,0x421096010840),(32771,0x1044110862290c4009605116010aa110842080c5),(35311,0x1042010802108411086158d2010802),(38867,0x10980108a4),(39629,0x10025108221044208801108220804108802108401084222c41108601084230c8a10842108420886b108ab0986a22822108422802008042088420884210826088ea18bff1048a108410884208842429a41084252c22104400b44210842108221086010880100eb60040180421088a108421084210002100020080000160100401004010000),(39883,0x42109841084210aaa1086a),(44963,0x1084210872108421bc0210803),(45217,0x42088ec108421084210802),(45979,0x1800159c421084208842),(46741,0x2b422100420084221442108421084268842100422092010442108420092d0900908800008ea),(50551,0x2a32984061842108421084000002108a4),(51059,0x10405108421080f),(52583,0xb010802),(55631,0xa)]
private def hintRow6 : List (Nat × Nat) := [(2927,0x804010040),(3943,0x3ff10020),(4451,0x10140),(6991,0x4200840),(7499,0x42601002022008060),(10039,0x1004179442),(11309,0x20804010840),(12071,0x421084210002),(17659,0x42598421082010822),(18929,0x10442534011050b1088d10bff088420884210940190200ac421082210029088231002008020080200802008000),(19183,0x10840),(20707,0x10940108021084220022),(22739,0x1080288c6000840108020006020060),(23501,0x8421084200c421084223945),(26549,0x104425a4ac48c420bc4210802104421004210820),(28073,0x22108021086a1a820790426004010842),(29089,0x2280067280651004210029601031080200802008041084210802100420c46a2004202c235b8026a58000000),(29851,0x21086a10842684421084261ca610820),(31883,0x1601084221c4248c6c00842108029144010802),(34169,0x421086d108420158350c421084250c4210842108421086f008421804251842109431004200803),(38741,0x160108201044210866108420084a080611004220c831084210842008426a40201042100423002001440108081082228c2210002100021046c70c021004000ca01000110002),(39503,0x220096330c4210842108020880b),(39757,0x1110410842010c728041109ec00842104410044200000),(40519,0x4200584108421840010900),(42043,0x109a408c421094310840104421084210842),(45599,0x10840108421084240c411b042),(47123,0x421084002c02ffc4210800),(48647,0x10840109e75b1210384221c421b842),(48901,0x2200842a284271082108421086600442108021080700860),(49663,0x9c3108401afff001a0),(52711,0x24b84210442),(53981,0x222384218442108420884110822108221086910842004020080d884410000100401),(54997,0x1048510842108421080600802)]
private def hintRow7 : List (Nat × Nat) := [(1531,0x585e010040),(2039,0x20),(5087,0x16000220600201004078160),(9151,0x790428994010040),(9913,0x41108c410822108410a807100228b84010020),(13723,0x108421098110840),(16517,0x400084010163108421004038042),(18803,0x8410040010842),(19819,0x2810084208042),(20327,0x4110842104400884051fff),(21851,0x401084210842),(24391,0x421084210802080a0),(25661,0x10042105aa194411084210800),(26423,0x18e108411096110842),(27947,0x42108420104110801),(28709,0x3461108421084200c026a0022c840108402a8425144210802194401904202963008421084060c4200840584421096000000),(33281,0x420084210801108231044a108cd08827108421090a10822109631084110842594420882728042089285904210842108ed0b441108420040550c42008440888310442108271084210bff088421080c103ff1082240d640884259442088801000201c009900010000),(35059,0x4210825ffc42108a2280411084200a231080c00802),(36583,0x8027a44228c4210042),(38869,0x4210842108424286200842188421084510826108c0500e110801104421056c1080270002),(39631,0x1451084262042008071080258c42),(40393,0x334e56006d510601b12d1c8831802afffff88483ffc03194e15a7ff090865050c1a9a900d4b6800bffe6928c0030c6b290641990b0114000dc3335430140069c0a03920),(41917,0x18842108851084202c021080300842108420080104002),(43949,0x427104010842),(44203,0x1004210002108201084110800),(44711,0x4208c421080210842),(47251,0x420004238864),(50807,0x89111096e2c84200840108e0104420804200467104424282200c4210842108c3108420b842104200a041108e21084251441088256a422028421090e104420884208842108411084210802019470084240442688421044100842008411084010442185651804210800108420084201441008420384151441008421040b005a10280510441008000040200002004010000100401000000040100401004010040100401)]
private def hintRow8 : List (Nat × Nat) := [(643,0x80),(1151,0x260),(5977,0x14410000),(7247,0x28060),(8263,0x3ff10960),(9787,0x8019d8010040),(11311,0x4f10842),(12581,0x1084210842184421040020000701600882010820),(14867,0x1004220fff1084210840),(18677,0x63484100c64008820140400800),(19693,0x1084219842108401084210840108401b042502690096a),(20963,0x880210842),(23249,0x109e012c42108421044250c40),(27059,0xe419180201c428c4200840),(27821,0x108421084110809108e410842108421004220042ffc42108424240110042624425104210840),(29599,0x8842008423a84221842180421004010800),(31123,0x10842015a4101a25804010840),(32647,0x108611088f100201084250c42),(34171,0x4220c42100421088d010421096610802),(34679,0x421088502c42190421b087590600054300184),(37981,0x26800610842108400086810866109c510802100421084242840108016104168fff2cc401a4421084210040008021a420005200040200805),(39251,0x1084210944088421082251c42),(41791,0x8042108250044211042088410804259042104810ac7110822108241a84210822108221086101842108e010842109a120c42100421082708842088421084018441088221084208c22108650884210842108808a44261c221046e100201082d008431042010944104225844210840088011084208801304401040510042080220084210842088a710800008c4109d3008000088a1004210842108cb008421086400c02008d400840108421084210003008021000000000),(42299,0x28310842010831ac021084221801),(44839,0x21084201002724401098620405),(45601,0x2a86d08d4720ce03c070080640ac034b123080664808b81d2d1820028c6b035a81996d1846002c65014ed61d030318350cca1918338c6019c034ad80),(49411,0x108421084210842),(49919,0xcd1080210842090021140300002),(50173,0x4210842108420044201000),(50681,0x10842108421a80b22c42108420084110060),(52967,0x1084200802)]
private def hintRow9 : List (Nat × Nat) := [(263,0x100401002010060),(1279,0x2a0580c010140100a0),(1787,0x4000040),(2803,0x40),(4327,0x1006008080),(5851,0x5898010000),(6359,0x1401008010040),(7883,0x1a710040),(8137,0x421000010040),(12709,0x842104421004260440),(14233,0x10842443ff398421044041802),(16519,0x8308842180a31086010842),(17027,0x1084200900),(18043,0x1094401944),(20837,0x10843108422004110060),(21599,0x110421084010840),(22361,0x1082210842510cc89042080421094409000),(26171,0x1884280c2210861108201086008943),(26933,0x8160091480884190c420886710841004401004210422108c2108221080b108420888a49864088220884209c42180421002210040080031084210842600225004210065108200894808040000221002210002ffc40088220802000000),(27949,0x423300200807008421ac4210802108020100208842008420084210842108811002220c4010002014401000000000),(28711,0x421a8421004210840),(30997,0x108421084229c02),(33791,0x1084209022100401084210960324831016310840),(34807,0x4210880108cb3904210842),(36077,0x4210842584425104210842108422804210a66108421000010000),(37601,0x51084038002008432bc0a0084259c420884b7002358040180410082310440008061080208040028421080288c400080210422009b0108421086010842108034004210840180400044002c00),(39887,0x84210442100616104210822108425112c),(40903,0x420084210042),(41411,0x10842109e424842108421000201c00),(43951,0x6700c83108421004210842008420040000002),(47507,0x6c108421004261c42108021080200800),(48523,0x3ff1080210a281006c10802),(49031,0x60008421080010080),(50047,0x261442108421000b00802),(52333,0x421044210842108421b002108421084210442),(55127,0x10842100000100002801)]
private def hintRow10 : List (Nat × Nat) := [(2423,0x100e0),(3947,0x140),(5471,0x5004010040),(6233,0x420884000020),(8011,0x4010040),(8773,0x30c811a880011c00106628180500a03802018080200a0),(11059,0x6004200000),(12583,0x8c8310800),(14107,0x2a51080210020),(16139,0x42080401098010442),(18679,0x1904251042108421022050501),(21727,0x84251c40),(22489,0x108ca108e61280d1082210820104e91084251c42ffc42),(23251,0x4210842),(27569,0x6810440100a000a40108cc0480210802108420880410822103ff00c400820001040100400000000000),(27823,0x190421084010a20ffc40),(29093,0x421084210842100421084208963080401bbff180685180200800),(29347,0x10842109511088753fff10842),(30871,0x80025a2844080721084019402),(31379,0x1084210842108421082368002),(33157,0x421080210842108421c04210042100421096a10869005e4),(34681,0x1c4108a01c3ff08c421080211c4208800),(35443,0x4210842108421010b108a4100a400842108224c442920421084108c229104210a0009040104420084210842100201094708842008401082260c42088401088508842104021084110841108410542210822091e3a9442690222a8421044210842104810884210442108421094919162008e41082210442088421092a0044210423108421084010a800884210882109a3108200084208002800201000000c4210842088401082310880220225a042100e0ffc026804000c0a00802108400086058040),(35951,0x700422ac42190011084210842),(41539,0x4220842108653491410800),(43063,0x22008426b0421084249442109480184000842),(44333,0x1004200842108a1108221088100842108411084210bff108021080210840),(44587,0x421084210866108420800210822),(46619,0x450304210042108421084210842),(46873,0x21080201c411092710842108400884010842108021084223842080420084240402100600084208012100021084218402014020080000000),(49667,0x1086b1096310842),(50429,0x420b40210800494a012804),(50683,0x108423a44210802),(53731,0x42104421080210800),(55763,0x1ac42)]
private def hintRow11 : List (Nat × Nat) := [(2551,0x18000),(4583,0x421004010040),(8647,0x42180a0),(9917,0x42480421002b300401004260400),(12203,0x1004010842),(13219,0x42),(16013,0x40004421084210965109a0),(16267,0x4010825109e3200401096a),(17791,0x1004248c4010803),(21347,0x1088c1040510042),(22871,0x1084230c4210842),(23887,0x8802108221a0481000000002),(25411,0x423100200a64105451004210802),(25919,0x10042),(29983,0x10842100020b00a108411080110807),(30491,0x421080110842108221a4401084250c22),(33793,0x8842328421046c0b10a2816c10842280420bc42109cb1084258840108008004212800),(36587,0x51094310842088421084210040),(42683,0x4208842009a32844210822),(44207,0x2210842104421080210802),(46493,0x8002080421084010801108021000200c0a108400084200840089a02144210842214403900228042100020084210aa01080210802124420080000000),(46747,0xca109801084200841ffc4203042),(48271,0x109450884230c0208000),(48779,0x22100421080201c40),(49541,0x210901108021084210800),(51827,0x108221b4011080e10840),(52589,0x421004233de8094420088b008421084210841),(54367,0x42228420080300800)]
private def hintRow12 : List (Nat × Nat) := [(139,0x10040),(647,0x4090040),(3187,0x1004010040),(7759,0x0),(9283,0x3ff008421046010840),(9791,0x80c00),(11569,0x64104611044040c4020c23109441002208802080000802008020),(14617,0x108427004210067100421082000000),(15887,0x540496454804210842),(16903,0x421086b),(18427,0x6c100425a000),(19189,0xa960190a329cc01b06718143629470ac6051060000e07812019600417ff69ce01940a),(25031,0x10822105e050c4010442),(27317,0x108421084210842108ea0084210842108421084200840108400004250042),(28841,0x50c021094152442),(32143,0x84210842ffc42108200986d),(37223,0x1c01080a10a4a10842108421084000808),(38239,0x4210842108422184108842108ec1088d6004210bff),(38747,0x21084210880094421086a00c4128c11),(39001,0x892a108021084120442108411080f109615a042108d15a84259802100420040010842),(43319,0x42108421a04218042108420040010000),(44843,0x1088a1086a0a84000442108421084201042),(46621,0xc42108420884208842108650084208822618221096300842109a4108411088b10842108425a02310441008422346a1084010602088420884210802008401080b10841200421080100c42100421040a0380b109e101002104020088300842104000001100800),(48907,0x21840318840),(53479,0x1a500842),(53987,0x4210442ffc02000421080200802),(55511,0x0)]
private def hintRow13 : List (Nat × Nat) := [(1283,0x4010040),(3569,0x2a3826010040101605804068040),(3823,0x40100400002010000),(5347,0x4258c40),(6871,0x186108421844210040),(10427,0x108000804010080),(11189,0x42000049204010040),(11443,0x6400042),(12967,0x1084210840),(14237,0x1e61080210842088421084810042100220084210802080200802000020),(16777,0x421084210960200221090028c42000000000000000),(17539,0x4210842108401002010104),(18047,0x4210842),(19571,0x1004000842),(22111,0x10842610421080000802),(22619,0x420b4427004200140),(23381,0x10841108651900200040),(24397,0x1811c921199a900c113a96551fff334e01bd0020c6a1986400ca040140728655006160c8550060ffc0001400),(25667,0xffc40180421084200040),(26683,0x1088b080421d042080aa1084260c02),(27191,0x10842108421084210042),(28969,0x6419c42104421084210a40108401062310000),(32779,0x424a042350030084208c4218040),(33287,0x421014710842028011086530042),(34049,0x401018410842108a010aa400880),(34303,0x1084208c4210842),(39383,0x5a4421084a0806e0044253d40),(43193,0x42108421084200842108421ad03108a91096710842108411a9401092000800),(44971,0x421080810842100aa00802),(48527,0x10840104421046a1084200042),(49289,0x1084210822109c00800469040a8d232804210822695431a8aa108421080259002514423444218440104400a8225a08120022108406a1c3108425904208842008421846b00840008421080210802104021086110441008ca0248110405104021080800802004010040100000),(50051,0x4250842108420086cffc01),(52337,0x108221084150c0a5940e),(54623,0x4210802)]
private def hintRow14 : List (Nat × Nat) := [(4967,0x1008010040),(5221,0x4210020),(6491,0x83ff00000),(7507,0x16551c40),(8777,0x20c6100040),(9539,0x1080000040),(14873,0x1092a),(16397,0x42014a0008421080110bff108421084259c0203c02),(16651,0x4218442a004200823),(17159,0x14039187),(19699,0xb04010842108421004278c40),(22493,0x611084010001),(22747,0x22101401080210964088050044110842108205844210841ffc281084120504108221084210842038423a0422404020964108411082200842088043b10a10402338421004201022580240084738040100400884251a8a12440108a71084010042088021008a000a041020108240884009267081c4080405100a102061002408960100a00804010949094221082208840080200802008020080000802008020080200802008000080200802008020),(27827,0x1084210862),(28843,0x108421088a0084210841108a41040110800),(30367,0x42108421a04200140),(31891,0x4210a24000a31ac42108421084210042),(33923,0xa010421084240c0210842),(34939,0xa08c422244210842),(35447,0x10421084210842088421080f),(35701,0x84208802008421084250cc3108671084208841009440304210802008421080400842180021080210003100421084210442100a01014410060),(37987,0x405b8401084258c6410801103ff),(39511,0x1084210402108e11086a108421100210800),(41543,0x28210842104221080f),(43067,0x421084030142ffc4280c42),(47639,0x4220c4058d2b108801984210840),(47893,0x10801ffc421840f0044208c05000650884219560),(50179,0xb0080d008401084018042104402040110822104421080210842100201000100000),(54751,0x420080200802),(55259,0x4200802),(55513,0x1084202c02)]
private def hintRow15 : List (Nat × Nat) := [(523,0x20080),(1031,0x58020),(3317,0x181a400060200e050080700a0300a050140),(3571,0x4210060),(4079,0x3004008100),(4841,0xc338060),(6619,0x10040),(7127,0xa984010000),(11191,0x181430300c42c600adc15a46c69803a81a32cd153106450140030013000c1942000000),(11699,0x108420004010000),(14747,0x204201002210042),(19319,0x108429984201842190201084210042),(20081,0x1004210945108421012058042),(21859,0x421300210842),(22367,0x2108aa58169),(24907,0x5804110840108421084061042),(26431,0x104421088510040103ff1084210000),(27193,0x1084210042009e408ca00086010000),(28463,0x4b09042008421080261800),(31511,0x80194421084010bff100e1594420084100402),(32273,0x108eb109c80884108842108420904020860),(34813,0x311490b6a41908b2008b8111102c6b1988150c651ac8b52141181aa28e24510721916a028073050450c252848bad0a1094003a8e359fff0900020060034859106c518e058000),(36083,0x4210842103ff620a0108691044090c00),(37607,0x108421080651042108429946510840),(41417,0x140210842108421002610963088421086a1c842298421082010842),(42179,0x1004210842248c30944210802),(42941,0x4210bff00442090221084210822108421004210869088421044210bff008421080219982108421084208041105a008866104a321442080024a84208c42108020806100822095a308864328611084001c410084119182008421040100842ffc02104412846b00842100400344010842100400104050006),(46751,0x421080200802100a31086c2a891),(54371,0x2)]
private def hintRow16 : List (Nat × Nat) := [(1667,0x20),(2683,0x10440280801004010040),(3191,0x2804010040),(3953,0x102001004058040081c008020),(6493,0x25004010120209a0680c010040),(8779,0x3ff),(10303,0x143108a4),(11573,0x421080010840),(11827,0xa41084200040),(13859,0x42108025144210040),(15383,0x1084210042),(15637,0x4210840604021086c100240880100800),(16399,0x8e4540c23080c02c4652056361946590605316562fff027ff238e351143380234014750c2718407604e522c24ffd402a8e301d060a40c0bd630988a3b8100b8205107108cadffca128cc808d25080802b0cd690c5180805a4a00282808fffffd2a28c24280e0281651a82000083232662bc266a86a08c2350023180c00a14460167280030a1400802060028181600ac20080200802008020080200802008020080200802008020000200800008020080200002008020000200802008020),(17161,0x8110842108422900010042),(17923,0x42108420084050802),(19447,0x4210a007004258fff00400),(21733,0x4210842108c01084210802),(22241,0x4208822088421082210bff5942220c421084200c22108421082220c4210820584050802210842009231086b108241884210824ffc2208ca0088220886508a60080200802008000080200002008020),(23003,0x7080a10bff20d6401040),(24019,0x2108421080208802a0005),(24527,0x59042008681004210040),(27067,0x108021cd011082010840),(28337,0x1a91044210841108401004210841104201084250042),(28591,0x108421088b),(34687,0x401004240c94108420084210440198221814052040),(40021,0x604b0810a4252288528432380018052a49cea1b005218c51902560dc158c6c1850a610ca5000369c651a98d519235188a584e34556300ce40186d199660006022800),(42307,0x10842800250144200c0210820),(44593,0x108401084220020108030094800402214421080260802108421088a3c0420080210802108420080210aab1082b108011084400c032ac420412b0080200000),(45863,0x421084210842004423b060),(46117,0x108421080018002),(47387,0x10842208855b04202c00),(49927,0x42108402084210042),(54499,0x421a84000812)]
private def hintRow17 : List (Nat × Nat) := [(271,0x80),(1541,0x20),(3319,0x4000000),(5351,0x108422804048020),(6367,0x18042),(9923,0x4210bff),(10939,0x6088040),(11447,0x8421084210080),(13733,0x1503b42affd2032960200006014081560500a0180c028000),(15511,0x1804210020),(19321,0x1aa04108021094010800),(19829,0x42008420104110842100aa10040),(21353,0x43),(23131,0x25146058000),(25163,0x6519042ac8220004210842),(26687,0x500423104210841),(28211,0x4210842088e0),(31259,0x421084210a61128405844000c03),(32783,0x220884228cad38d61),(35323,0x21442100221004210840),(35831,0x1086c104411084210802109a0),(36847,0x8ca1080210842109c0),(38117,0x22250841108221a8420094510842108421084012ccb1084210842101832ac4008022128201084208840),(38371,0x108420080210bff10842),(41927,0x108425088c5804210842014af1084110000),(42943,0x641080200842233ff108200084210800),(43451,0x204421084208949108420084210810),(45229,0x32fff21c08a00cb38c2a1b4233c0ac00c6149c611a10371c602b083204642046ea906a0900a00c83ffce542800590612a80a20d2d028802286e1c060),(46499,0x423880210842108aa00bff),(47261,0x1084210802088742b84210802108221084200803108420886b),(48023,0xe43384202160),(48277,0x411050a20c4210820100aa10842100f010842184421084208963108021084210842080411084210bff10984089a108d400080108862108421a80110842580410080d1044200802108021004210842008c130442008421080110481104011040110402),(49547,0x4210842108421084208014),(51071,0x3a842108081080222c4100802),(53611,0x421080443802)]
private def hintRow18 : List (Nat × Nat) := [(907,0x10000),(3193,0x20600e060060801602000048080001e0),(4463,0x1088010040),(5987,0x40),(6241,0x125080401004050020),(8527,0x4000040),(10051,0x1084210802109461084248c42008405004200802780e40300201442008424ac42008d020942ffc4002c021a8b21000210840008060080210000000000000000000),(10559,0x108421004010840),(13099,0x421080108945),(13861,0x83610422004010000),(15131,0x1094410840),(15893,0x100ec08842580051084220c422144200c850882350da6009c4088403a84008822088200800008020),(20719,0x200421080010842),(21227,0x60),(22751,0x10a281080118a2551842103ff),(23767,0x108411084049840),(24529,0x1080210402108421084110842008201080258c42108021080d101835982050001),(25799,0x85108427080210842100e5),(29863,0x10d1084201000109a0),(31133,0x420984210842108421080d10842),(31387,0x10928108801900100802),(32911,0x221084259142300421980025440),(33673,0x108020444032948),(36467,0x2421042210842008022844228042584415a44210842),(37229,0x50c421089000442088421000259c4210842),(37483,0x108420084218003680421044210842005430084208147),(37991,0x1a3108421086a6804210824),(40531,0x1084210842109ec10842108411094789022180c0),(41039,0x10a00108421084210842000410080200840),(42817,0x1084010842024420884200842108421084200842108080004008000),(43579,0x42510421b0426084210042),(44087,0x1086819042108101a40a),(46373,0x21080210842109a32044200042108420884221ce30084210840),(47897,0x10842013ff08040),(50437,0x400a31ad8848ca0228c5fffff3a90480cc3215e3a0de70190b1b0075106568c0d1ac03010852a0032b411028030c46028c20),(51199,0x4239963108421a404),(52469,0x42108421084210802),(53231,0x210822)]
private def hintRow19 : List (Nat × Nat) := [(1543,0x2010000),(3067,0x80),(4591,0x5004008000),(5099,0x40),(7639,0x40),(8147,0x10040),(8401,0x607ff08cc0581400008040060000809000000080),(8909,0x1082010040),(10687,0x425844010041),(11449,0x40),(12211,0x10a621084210140),(14243,0x108421084210822),(15259,0x420884210040),(15767,0x80405804210842),(17291,0x42108425144010000),(18307,0x12b080425806d),(21863,0x42008001044010442),(23641,0xeb634431082210961108c210842ffc4210c61101a05804200402),(29483,0x108231088b1004010161),(29737,0x100420084210220),(31261,0x10040109450a842590421084210946109601084010164109c41084210040),(32531,0x420084200c421098410040400611a04210822),(33547,0x109eb2904228c4a848421094110802),(38119,0x201080e108421084210800108421004210840),(38627,0x3ff0304210802108220b04210940008241082231c01104021084210842104c03484200840008420884251c03208221084200bff0044269005008601080110842108400082260090280421004010040),(38881,0xc4210842109861086a0084210842089411086a109e7),(40151,0x1084210842238201088008801008651080e),(40913,0x10840108021094710aa400842108c010107),(41929,0x88244804222842ffc42204421084208946108a10a8425104250c401080210bff40c414844208822108421084210822109001090541022080421094808842090221280a1084210822108021083110842200ab1a8aa484402188310842108420084210842108021084210842008401018810840108001080210800180022a440),(43453,0xb842100870206d10842108c0108026804251002235631000200a2700bff089c41000201042108021084251402108021096550042005e01104282da000842104420088a480c002402),(47771,0x8d8701c2723824090641b92820487284072041268ca0220250b1636000a18568ffc67010280a40408fff2286b4a9a1190096112560cec60c2a3a9842046550c231ac0302c9223401182205824509c2e20c0109180ffd8440dc41906b580201a48808184095a3004830808affca40ad0b3a881614ea290010b4651806affc2089c294042508c6a83494584ed080830908358423004e120583028202302708ceb6958408ca12048a185406808151401584241852b1916024ca408c611a12329145285e3595012048a2302701fff034835846022c2950d8008c610a024191c9080240140a380800a0834100a0a0a11814320c6b58c231a8eb68c61ffc2458d48594a450c6b524aa1846b5248120c8e6ac81ffc232302468027285e5690703906affce3495a158c20514ad6c08c1ad4700425ffc295a424505a7713ff0a1a95856018024504ea50c81039635b14920c2350d8422de3080814b86f0a0202802c2046043ce41b143204235906a51c67ffd692b5c850fff08d40ffc0a28ca04ac64207ff5146100ca06106c03583384642048a02144ffd28680031a80b504055b46a7100b74c672506701584224ad610ea19c8a4106178ca10046171061280853926802c034312b1a901184e170c141918f00c0b001c70164b2840419cec2bc003bd8920585590e3004031ac000106422c8a015410007200c0402c004150400c04180031a8641a00c00004044801840b1900448c03614e13b001606041a8614a800005001a80402c0901c8a2140822c11aa1412b8a72018100c61ffc080306102bff2050103861005210280e1ac0001c83385410000540c07193ff79404180032a40a204a11a80402544180006040300c6100c050300401461000032840000c072840400d4438c01443ff010050048f5840d1a90128461185654040c784e004d41605412a80b410eb4800b0500a40c6a405c102c0c010e150521587ff3848b524605041004ce11848103d63228ea00407034035800100c0302bff0000902c600000a0280e010031800902c0000000),(48787,0x1080a1004210804),(50311,0x83108020a160108a0),(53359,0x4202c4d1084210842194c318824)]
private def hintRow20 : List (Nat × Nat) := [(1163,0x2008140),(2179,0x40),(2687,0x100),(4211,0x0),(5227,0x421082008060),(8783,0xe310842),(10561,0x42100000884000040),(11831,0x186),(13609,0x303c8b684055806c195882900102286200803018060c60191c4381e01808052d4008260),(14117,0x3104420081358001),(14879,0x8842594401044210040108c010002),(17419,0x108421904051042),(21991,0x4010801190ea1004010840),(24023,0x8010042108a15084208020),(28087,0x8421084263842108602282e0006b1080200002),(29357,0x1441a864229acac5ea20c0328030428f4480121a42841d431a605928643a5252296d184123348301d4439060013ff024e3081436a4805180a00fff68061181605056a301c18186761405),(29611,0x240c6451c4250c00),(30119,0x10984100f042c400b0421084258c025104210000),(31643,0x420098a108423104210aa010802),(31897,0x4b042088023804408e441004200840),(33421,0x8025844210842108401028008042100401080100842134a30084261002500401084210002108401094160c421088310140ffc021084210002ffc4208810008400800210802100400000000000),(34183,0x8420082210842500421004210042),(36977,0x1084210822108220044210842109a42004210042),(39517,0x10041111c250188108421084210842108221084208842108424a840008420c84208840),(40787,0x421084210842108420bc421084210842),(43073,0x4050042201210a44210c4200802008021880210842390201080210842008021084229002108421084200842008401084200405),(44851,0x1080b10802100421080201040),(48407,0x4220442090c7628021004208920),(50693,0xb0421004202c22108422a84210842),(54503,0x1084210000)]
private def hintRow21 : List (Nat × Nat) := [(1291,0x40),(3323,0x402010010040),(4339,0x10000),(5609,0x2010840),(9419,0x4008842),(11959,0x58280),(18817,0x8720d0b2bbff3ac8a5a5a0051402a88328ce41986b1a1600806540080ffd4920c2058c0018005005c01854951803),(21611,0x6219c4280040),(23389,0x42100831002210806108670884200801008421088310bff500420a8a008040108020080000000),(23897,0x104411004210842194cd22c2041c421a081500020084219042108021a8cc0006400842390421a842003ff008240804010822100801806608840914230a02008020000200802008000080200802008020),(24151,0x1084210885109281084010440),(24659,0x1044250023108c200c4210840),(26183,0xa10842008a000ca9),(28723,0x61c41a084010842108401004250c40),(29231,0xc108967108221004210842),(31771,0x421084250c422a042008421004110802),(34819,0x108420804210803109c5),(35327,0x1084229c4010042088423900208801),(36089,0x1084200e032404200949500a4),(36343,0x1084220c421058300802004421004069402),(41677,0x4210842108491082b1086003c42109a310800),(43963,0x108401084210bff108201082502042),(49043,0x78d40108421082910830088421084240c62108421084200842),(53869,0x221084000802),(54631,0x854acab00843)]
private def hintRow22 : List (Nat × Nat) := [(911,0x20040),(3197,0x59c00),(5483,0x5004008000),(9547,0x18160),(11071,0x108e81b8200086258000),(11579,0x401088318041),(13103,0x421084051442),(14627,0x1471084010842),(14881,0x1084210842314400904253042320423904060023088400802218022088260002008020),(15643,0xc2108c010840),(17167,0x4210042),(18437,0x42104220880510080),(18691,0xc12a04019567),(21739,0x802068c42100400888110042),(22247,0x4200802109441044200802),(26057,0x41050421004030c42009e0),(29867,0x10842200421084010042000421094450c03),(31391,0x1084210862100aa1044201042),(33931,0x1b44259464190411084210802108401004251802),(34439,0xc411084a108801084010842),(35963,0x523ff10a03108a45904010983ffcc020043),(36979,0x42108421082650042108400c00210800),(38249,0x4233c016106a10842104220a022010a208822109e310442108421089008801108410100310822100421084278442080412d08f1082210881714420884210042104421082b108421084210040108001084218042581261080300042ffc421092c4444010bff1012058040000100080200802),(39773,0x7008321492090a0198835042a90d2e1ad836900e20e450d14620c20504a1498896b805280a33288688c6c49ca320c91013ff0102038c80180ef20c0060c032b4000316051861194c0),(43837,0x10aa3008200084210842),(47393,0x421084210842108001044210842),(49171,0x4210842008411084200bff22c42),(51203,0x31084210840),(52727,0x42108421084200840),(54251,0x108420084202c02)]
private def hintRow23 : List (Nat × Nat) := [(7643,0x108411804010000),(10691,0x105601082018100),(12977,0x81631080200800),(15263,0x4210842),(15517,0x210842000421090010160100021018058c42),(16787,0x621084210040),(18311,0x108421000200842100000884250042),(20597,0x100220884210840ffc411004210144),(23899,0x4210042020424904010800),(24407,0x25a04210800),(25423,0x108ee28c42109e010004),(25931,0x21bca41084010842),(26947,0x1080210042),(28979,0x3ff1084210042009411004000c02),(32027,0x42088021bd87),(32281,0x422004000842ffc021084210825ffc60108421080208042008422048500842108405a0021082a100011088c10040008201004259002400020000000000),(36599,0x1000210802108651084219c82180ea),(39139,0x802199000804010940),(41933,0x420044210042109c0104c11084000440500421080202c420046010042ffc8010802108221084258c4200ce908140081a4010c4108401089010842109401040200840),(42187,0x108421084210a0410820),(43711,0x10842190425004210841a104210840),(44981,0x1431d46a20c830996021c93031e40914640c836902448d432b5c019080229c7180a41acb521c673348600c80014100906a1ac680040b),(46759,0x210802108021084210842008421084250042ffc4010842108024c802030421000279042100428822500842011401080210843108021080d1084200842ffc0a00ca01084310842009a301c42714401080210842108022340e10002109a41084210840108021084210842ffc0310842008420080710802008421088a6a534340021080210802898407000350042108452b442108426940210842108421084200940108026084203d40038021084201948108420884210002010021084210bff68e4910802103ff1086000842620420080210144109ed201a31089210042108427b8421098610145328021080c108421000210842008081084200906021031084038c42109e9108400084210842108423004210a8424402100021084210862108c36a8518244210802ffc420080d018421084200802008421080201d802084210865108420084210042108a410804700421084200c401004200c420084210805108684a842820420184200c02014421a442290ac234421080213c8c1004210802310420086000c421084220c42108021080a38042108421084210042509e01084210002010420184260c4200c4210842109c300842100420084200802108a410842198420080240042009401004210bff010401000310802010401084200802008421084200840109c71086d11042100051084210c021080410842300026904210804008a448002100021000210042008021084d10840100a0108429004210840100883284200860100021084210002980421000d10840ffc400081048042100427804220040108024144000802100400084000ea000802100021000a00c6000804008e00080a008021000300805008021000290002008000000000000000000000000000000000000000000000000000000002),(49807,0x1084204c4220c01ffc02),(51839,0x4210842008e402c40),(52601,0x420a042108201088650c4210801088421096008841108201080120441100421080220406ffc411044110802108401040000400004010040000401),(55141,0x1084200807),(55903,0xd)]
private def hintRow24 : List (Nat × Nat) := [(151,0x4010040),(659,0x20101801008008040),(4723,0x40100c0),(5231,0x10840),(6247,0x4200000),(7009,0x1084010840101c010020),(9803,0x10842),(12343,0x1084010840),(15391,0x10805108426140010840),(18439,0x4210042180421014000000),(18947,0x10841100401018b),(19963,0x108801a14349820),(21487,0x308042),(22249,0x42ffc4280c020880210c421094410826010420080200800),(23011,0x2ffc421086010040),(27583,0x4210801108421086008840),(30631,0x19001109400084210800),(31139,0x1804200c42108421080051042),(33679,0x8a108426184010842280047b002103ff1084201200),(40283,0x541041088691044208c20),(41299,0x1eb08842008aa50c42108a3),(43331,0x2108024b84210802109451044210800),(45109,0x1084200842104421084238042000421084200c421080b),(47903,0x210842108031084200c42),(50189,0x315402294702caa02483198652840721401229eb683ff02c061c88b1ac661a99421c6a1a80400c8a0016801cca1900601803),(50951,0x2108424b84268c4210820),(52729,0x108415904210802109041c801),(53237,0x4200842),(54253,0x421084200c02)]
private def hintRow25 : List (Nat × Nat) := [(787,0x22010060),(2311,0x40),(2819,0x40180401014010040),(5867,0x58464100c0),(6883,0x1084210840),(8153,0x80c6450e60ffd40600000816120000180e000020),(9931,0x1086028040),(11201,0x8841088420884110842108020880008020),(12217,0x304020084200802),(12979,0x20110140),(13487,0x1651084228000),(14503,0x4106018042),(16789,0xffc422884210800),(17551,0x1a84210840),(18059,0x108421904218442),(19583,0x200440100010004010960),(19837,0x10842093ff10060),(20599,0x4210842100021086410003),(21107,0x421084210842008420004068000),(21869,0x108c01084b1abff1084210840008011900201000),(22123,0x421084010802),(25171,0x100108001086010284),(25679,0x18402240421084210842),(28219,0x2a100c5100c21000210842),(31267,0x882200983108421000210842108421084210840),(35839,0x1084210442088421080121442),(37109,0x4210842108931084212405108421084281842108221004221d451080410842),(37363,0x108421086a1084208041088421084210874),(37871,0x4210a63104428108510441100421080010840),(39649,0x221291401848c28ca448da53ac831ac2b3386600565ffda808e216a0a4400870b40a28c6b5156198489503ff08c03711841b543191814286032a63180c0200065900402c03038e0),(42443,0x10002337ff10842108421084210842),(44983,0x14710842108671040b),(45491,0x1082a100830284200022),(46253,0x4210822080421080c08842108421084210910310221ac0250d441096110907134425cc0200842098421084210904108420884130c221a402690011084270442104420084200842008411084210042104021088c3044201e4310042108c000842),(46507,0x108421c442108404bc421080010020),(48539,0xa0108802b16a10842),(48793,0x42308423ac421084201840108021084268c42230611084210842),(50317,0x18710842608420080510402),(51841,0xffda6108ca1084210842108a000842),(54889,0x4),(55397,0xda320fff1840000c0300c000280a)]
private def hintRow26 : List (Nat × Nat) := [(1423,0x40),(1931,0x10020000403002010100),(9043,0x640894018080),(9551,0xa408000),(10567,0x88405804000160),(13361,0x7202c615c519127201405022448fff513ff20c00ffd66601c150000),(15139,0x1082210960ffc00),(15647,0x1a84229042ffc42580a3),(17933,0x81844220104010042),(20219,0xd815104060ca9),(20473,0x40109ee1084100042),(23521,0x210842108855a96110842108071084129c421004210402),(26569,0x308e010801100421084210842),(29363,0x8940109209140298040),(32411,0x2a128431004020c414282010842),(33427,0x400086032c401804251000),(34189,0x1084210864108411004200840),(35713,0x42108011094010944188020004210840),(37237,0x88412a422110221b8810804208823108221082210940108411084270569ffc420b8221042502c4210842108205010a104421044010841710c110823104221044258c42100422284208826204a10804210822108221084210bff10840088421002210842108421012a58c6200000),(38761,0x10842108421816a0884010860),(39269,0x108420302a1094110842108421084010840),(40031,0x421084058c4068c0d10941),(41047,0x1086a1082208802109aeffc4210860),(42571,0x1044010042108411084200802109a31080308842),(44857,0x540c641906f8b14550109614e3005c550d63ffc6421420ffcc71a92b50ca1311c120cc30b8880118318461200803206502c0a028030002a1a80a5806b3800402c00),(47143,0x1108a41084201002),(52223,0x1084220c421084222c4210800),(53239,0xa34051a842)]
private def hintRow27 : List (Nat × Nat) := [(3583,0x41108e1),(4091,0x50040),(5107,0x10820),(8663,0x1080010060),(9679,0x10042108cb),(14251,0x1084202842298c0),(14759,0x428004210042),(16537,0x684420804208c4320441008421098410841714420884008841520421084210800109e0024225802008c20080200802000020),(17299,0x42010428104210040),(17807,0x421084003c40),(18569,0x95830340a710818114530d66601632010488d2700566200241a005500a058140),(20093,0x1084270c41008420004010460),(20347,0x108430080210840),(21871,0x4200c42108200504210842100a050060),(24919,0x42108421004210000),(26951,0x429006010a2260002),(27967,0x421bc0420946590421090b10042),(30761,0x4258042109c100964108021084210402108a8100011084210802088601080210042a95441084050042080c010040004421007410060008000000000000),(31777,0xca5008610802390221008d108425144210802280c0108ca088a910840),(36349,0x18022007ff10842088421084200800),(37619,0x421084210822518421a4421084210842),(40921,0x18310842080021080220d09108420080c30000),(43207,0x1084210842a984010842108411080d10402),(44477,0x60c4200c421028b108801084210944108420806439802108023847010840),(47779,0x423b042108421014b10842),(49811,0x4258042),(50573,0x2108232000210802),(51589,0x2208841284428090900829088410886410842108422a822108220884210bff28083108411084071401010021084210802108021080f009411048e0104100401004010040100401),(52097,0x681b8c0108421004222c2210841),(52859,0x421084200906),(55399,0x8)]
private def hintRow28 : List (Nat × Nat) := [(1171,0x10040),(3203,0x10040),(4219,0x3804010040),(5743,0x2008020),(11839,0x108421004210840),(12347,0x42088421084000180),(14887,0x830004051042),(16157,0x41100c0),(16411,0x84208042),(18443,0x41108003804110001),(20729,0x4200802021471084210842038426000f0080a),(20983,0x2108e610bff29009),(21491,0x40108021040210842),(28603,0x4210842),(32159,0x109641080028d2159800),(37747,0x420886b49c401084210842108421122b10c01),(39779,0x6a10842089442804210180),(40541,0x108421940162842018020280210c4010861),(43081,0x22109c55004410940108421004210800008029811100440),(44351,0x19206108421086100842),(46129,0x10842108425904a0884210880),(49939,0x52c011084200802),(51971,0x108422c0020084210802),(53749,0x2202042108021080200801),(54511,0x421084261c421a460),(55273,0x3822141e442ace3018640180e010120280a)]
private def hintRow29 : List (Nat × Nat) := [(283,0x10040),(3331,0x10040),(4601,0x100404804000040),(6379,0x10040),(10189,0x41104421090c088225804208800),(10697,0x84210800),(12983,0x4210140),(13999,0x10840),(15523,0x4201d4433802108400104210842918421084001002014015000d1000b1082000000),(17047,0x84210842109a0),(19079,0x442100421802249402),(22889,0x1084210842109831084010042105451004060c00),(23143,0x421084238c4210840),(25429,0x1084230c423280e10840108401a842),(26699,0x31c65218412ac22109861094300c42),(30001,0x4200881008421004273042030021084210802108223804150c53100421084100c42018022c0021094008842008a810020008020080000000000000000000000),(30763,0x1084259442108421080210040),(31271,0x842008421018810842ffc02),(32033,0x400ac4220440109a31084b2bc42100421a0423afff),(33557,0x10842100421084210881108420884208c22104420042b10842108421002010841090aa1084219c225956a008400944122840008010884110805108e01084200842088231080210840108421006f0004210840108421096009842108420082251040100421084008c0d0884210840088021080218002500c0),(33811,0x4210442),(34319,0x3ff021c7088411084000bff03c421080510802),(38891,0x210822190a010842108681002210065),(39653,0x2008420a402108400252c109240104023040104400084229042080221084210822108101084200842108420054010042109c000401300421800210000),(40669,0x20084220842108401082228042521401282c1844700840),(44987,0x8842108223100168802),(46511,0x1d6230084210842104420084100860),(47527,0x42108421082a),(48289,0x10842108027a04210842108e5108420bc8a2290c10bff),(49559,0x421084110842109a4),(53369,0x84294003100221088b),(53623,0x2302019842108c310804),(55147,0x421086210842)]
private def hintRow30 : List (Nat × Nat) := [(919,0x8140100400804018040),(1427,0x14010040),(3713,0x10040580600002028000),(3967,0x2010040),(7523,0x4210860),(8539,0x6010820),(9301,0x1e502440),(11587,0x10968),(13619,0x1084070180),(17683,0x42104401000a10800),(18191,0x38c4210822108411084000042),(19207,0x14b2984210849),(19969,0x10842104021084201442124224a84210822108f0109247804210860180a4108420100000042),(20731,0x1084200842984405144210000),(25303,0x800421ac42101470094150d60),(27589,0x421084271420108421080110842108a6008a650041514420090110002),(28351,0x78042108421082210842),(28859,0x10842108421ac4210840281e11084010940),(29621,0x4250c0200808088a2108441800710842089a0088421084210803108021ac301094710042ffc4200c60008410088a100415b402008431004000840434650046110060008000000000000000000000000000),(31907,0x108421082e1084010bff0084110802),(34193,0x18ec030ac098812c4ac040aa618eb4a0a4230a1229200296508cb0200892a92722d6772fff02c6b29da5ffd2022c6751804ac92428424200802806d514674c0c31806018460),(36479,0x10842100421084200802),(37241,0x423286b008424b0421084210a00),(38257,0x201082b089c558c4258c42108421084210bff1080219c6d10840),(39019,0x1044200888108c010423208020b040),(40543,0x67101eb108221084208800),(41051,0x8a108425a44210a4608042100a0),(42067,0x1b06a4116444164684065808d58c03ffc64004831b1406042350c242286a32c3222c29005ee09086a13ff4302d034d0ffd41090ca091a61a806004201c50309180445400106148009190800102700e033a88018549ffd460b88a50de652023520c19046420c70091c709181018c008d8a1a88353c290a40108d60098eb78d6d68c601814000c6022bff82c8d010e1235406996a0806b40cc160c6162541ffda16198101c2affce31ac87590012202402bff09987025631a941a0028080804a9613a12a08c6c60c264102672d6122cc421c23040040b40f391633aa2862c8022111580203b001083ff50c6061260ffc0708de4381a108166243ff204232064908cc11ac6c3050d1a8c320d40190016046a08cc420c8960461ffc23004eb08d131906022c0a004835112c080e01c0271d640798201a82f183ff024e168d480a0cb3a5a04916c407ff58cf308d6361a21184e609c27098831848d02c6c4b0ee80d44424e1020686463008c241b541029a6431c3500e80986401c6420d4408d605242448c24ffda420c601a82908c230902e200c13a8d102c8358c615002378068090640a08319d40028ed09023741630308e42544004813986122c2c0803268dea08003300ea08d6819064238201a88349c6a543ffffd4409c81204ce0806e00d400a06b20c2a0286451c8b09cc31ac8c1846102963180011a8ea0902078c23ffc203802cffc2322480604801814301a44ffce15006143181ffc0423c6f50d230414308d21004862282751220401803a82a8d0e1424031a8cc4048a4ac6022861004234a94108c0d011435b4615994358c6968cec1900308e8319d645a9c1624cc004245100a1a96050d8908c8138187184cf1816708cca6910b49dc72246120c0100d832188009c6d3106808c0c59004020ca718883b00a000080480350e800000022d0400cc12340400c715980f183ff4048c230702046148c6801d4133c070100040068028092040a0010120c6c628086a80a990cc40c8703c8100583786844b24b2280648fff1a94c00d0d1a08e307ff21c04524c1198810246023015184ea03ce11b8075100b029c10201160cc179c64204814846000083034093848100d810280c22c0a00c86ffc802027140409184cc050646a000238c40000088e8401ccd5006c01c6a00060040046806000070430806980b32c6e1a80d180890108c0346b23d430114058000028037108602807028ed40c0632c800000b6008020c0c00c6a30d803908c1b86a028cf0180d01c0020c0a1806060c606240001011028605a00b00c0affc0e500002000001bfffffff180100380c9000a580602016000000),(43591,0x108421080278c4210842),(46639,0x108221944200442ffc420282228c42),(47147,0x4048c42088423a5021080220442008425346b10802),(47401,0x4048c421084200842),(47909,0x944220442088411084210a00108421084010921108220c427088011084138442110420944242842303ff484421a481000051b0021084210442108420246633441108050094301042102816ad4118041008421000001041108020084200c02ffc41108021044102c40),(48163,0x3144210842108c8),(51719,0x8dea10945108071080201442),(54767,0x42108021bc00)]
private def hintRow31 : List (Nat × Nat) := [(31,0x200801800018060ffc80083ff503ff180e0180607006058080),(2063,0x20),(3079,0x4010000),(3841,0x8000),(4603,0x108401004000040),(6889,0x42200001000010140),(8413,0x40),(9937,0x8804202c0202c4210000),(13493,0x4210820),(15271,0x1086790c23),(19589,0x108424b0401080290c221804000000),(19843,0x4008840ffc401084210800),(21113,0x108422144288440103ff59c00025c010842600801082210042),(23399,0x42380421084010180),(24923,0x4401088610842108421004010002),(25939,0x4110a0151c426804210bff71c421004202000),(28733,0x10842008421082e104421004270042000401086730002),(29749,0x10842104221a84260c420884252c40),(30257,0x108420a8021044210a83015c000002),(31019,0x7ffc421084010a2e08842100c000540),(35083,0x10b10420109e400842100411084225440),(35591,0x6140250c071084210002),(36607,0x42505c8108421084230042),(38639,0x4280964108ee108021004210802),(40163,0x421084210842013ff510031086d08801),(41179,0x421084010920108a31044210840),(41687,0x10803108421084200820104220080300da7),(42703,0x108821098761002108a0108021086e00042),(45751,0x10801109862d4231008e10820),(48799,0x1084319c42584021884210002),(49307,0x41002580e11b6664380010c410082200002)]
private def hintRow32 : List (Nat × Nat) := [(2699,0x100c0),(6509,0x400884201822),(6763,0x18100860),(9557,0x202842),(9811,0x6c10020),(13367,0x42),(14129,0x8b004420082310842108201000118042),(14891,0x41108427a00010842),(15907,0x1084010127),(16669,0x42108e1),(17431,0x108861084200906),(17939,0x8421b84250086),(19463,0x21090c1084268086),(20479,0x1004051c40),(22003,0x42108a60884210840),(22511,0x4210800108a4080a310a00),(24289,0x42ffc421086443042219c010000),(25813,0x3ff10842008421084078c42),(28099,0x421084000442109a7103ff10802),(28607,0x2adc831442008401080110842),(29369,0x2b109c4108421084210a8210842108420084211c0000820280421004210801),(31147,0x421084258450100c3214421080210840),(33179,0x108421084210042108a3108421000400c00),(33433,0x41290421084210083108420884002c6b10440),(34703,0x421084210866009a81084210842),(36481,0xffc0310a031004210861),(36989,0x200841080421090010802100420084210842108421082d108401084e00c4218042),(37243,0x418426104212461108400904210842),(38513,0x220800210842108041084200802108051980210402008421000200441180021084010842108420914510442504421a84030c0a1004219842102671084201860108026244001140),(38767,0xc9004c3108424101200042),(42323,0x40008420882510a0b10842109611004200405),(44609,0x32d446042a60e2320c803946942bff3040a4a10a030803958900d44890a31806c698644282352c0a1c4a70180622cab00de11a86c2282a08c002a82008c0118001),(47911,0x598421002210840),(49943,0x1080250c421084210842014424c4420880500840),(55277,0x4202802)]
private def hintRow33 : List (Nat × Nat) := [(1303,0x20),(1811,0x18020),(2573,0x22d81180200014018060081802806060080180c0580001800058000),(7907,0x1004020000),(8923,0x4010180),(11971,0xa05000260020),(12479,0x10860),(15527,0x108403b44210800),(15781,0x4210842108911004b1004210040100a4),(17813,0x421080b100021084250c421004010042ffc4110842),(18829,0x14400c0210840109047204004040580800816000000),(20861,0x42108221082212840898410284218442ffc421084010842108421084208822108421904150c431004250c42480200884008842088023a8270884220c42480420802008020080200802008020),(21877,0x20042108421084290c40),(22639,0x108421080210860),(24671,0x50c4210842109231094010842),(27211,0xa4108d110842108421094811c40),(28481,0x2814710842290421084210aa41a92b2bc400086b0082a2a8025182711c020080910842108400080210802a00401800000000),(29243,0x108421084210802108604046410980),(30259,0x8c10c4200841ffc4210840),(31021,0x200c42109440880210842108411086010aad),(34577,0x1080210822637ff10840109491088310800),(35339,0x8421099410840108421080210802),(37879,0x1094933841101431094310bff00842),(40927,0x141108481084151401),(41689,0x82442109c50a802108401044630c4210842584421014000842108011080310840),(42451,0x42108421084250ce420840),(43213,0x421080308841108ce10bff108c51000210bff108641088308002),(44483,0x223b80011163ffc421080b),(49817,0x12a01a1c04b46e5240d010656a5261c42300c000354d0100103411190040402b01c032a880),(52103,0x42ffc02ffc32)]
private def hintRow34 : List (Nat × Nat) := [(2447,0x10020),(3463,0x401000000040),(4987,0x401004010040),(7019,0x10002),(7781,0xe82316058540500a07010060000),(8543,0x12b100222004010000),(8797,0x0),(10067,0x421084010040),(11083,0x40),(14639,0x202251040108026a440),(18449,0xc4203c2000a0078c2b104021b04210002008420341200027),(19211,0x104421ac42204421084110840),(20989,0x1822004218007),(21751,0x41108421084231c40),(22259,0x830108420244250042),(22513,0x10802108423d0411084210865100421084210805),(24799,0x64108421080208802),(25307,0x108420a8e54b84010040),(26069,0x1004210842008a410000),(27847,0xaa44210442001e310842),(29879,0x1048550c0510813),(33689,0x109210884210802108223044210822108421a8421000410000),(35213,0x1104021044108822080023a842089a310943400421084208841088224384220cce108e11080110042108411082208861190021082430c4208022ffc42088661006b0884208042380421082210826008022302008022108420882251440088401080420c42200405000210002101a0),(37753,0x1009d4108020086b01064108401084210842008021908000442009641080210442008021104259040108020084010c4210940108201080272c41600603008600c4210002),(39023,0x10842109204904210a0810042),(40039,0x40104423344210842000425904018040),(42071,0x8360c020904220c421084248042),(45119,0x10842108421984a),(46643,0x108426b0420884210840),(46897,0x1b001100411844210840108221090610842104420884210841104420884108820109231084108d210ac421a8a31b442098424288610842584af11002a1c42109c310842008411b8021084151000109451080222bff1804110081028421048a0080a104421084010800),(47659,0x200108420084210842),(50707,0x4210842108222a8021084210880),(55787,0x80a)]
private def hintRow35 : List (Nat × Nat) := [(1051,0x1004010040),(1559,0x804028040),(3083,0x10040),(3337,0x108401004000040680a000060),(4099,0x10000),(5623,0x421004010040),(6131,0xa42000040),(8417,0x100420084200040),(11719,0x84210002),(12227,0x8810842),(12989,0x3846108fff70fffffde45014050c8020000580a07958039000),(13751,0x12088c310042),(14513,0x10822180425804240c42108420344208840344000882408822108040804210180580400ac200802008020),(14767,0x421082269d407204210040),(23911,0x1088b1004210042109440084020000),(24419,0x10842104421004210843),(25943,0x884250cc300842100400084000083),(26959,0x221084210888108421084210842),(27721,0x1082010802588421000210945100020080262085508c3a104b10042008420000000000),(31531,0x401084508a69008001080210002),(32293,0x1084210842108421084210842108401088510842008422822610802),(33563,0x4219c42580021084000842),(35341,0x100422044110963109ab5041130c2210842108421096310807),(39659,0x401084210841109e310803),(39913,0x20ca020c4223c4210842109c400800),(40421,0x10042108421084210842100041082240000),(41183,0x1084208842),(45247,0x14010842008421084210040),(46009,0x22008421084212842108e400840),(46771,0x2210bff08840088ab1080100002),(47279,0x3ff10880594e5108021b44208042108420088108840),(51089,0x6244210840008021084a108021a80200040),(51343,0x108010080210442),(54137,0x3ff004ab00842ffc42)]
private def hintRow36 : List (Nat × Nat) := [(163,0x8220),(2449,0x18050240600c04818028080281c07014050060000c018060381a0),(3719,0x10080),(5497,0x2210426),(8291,0x0),(10831,0x108a01094058020),(14387,0x42108421004210840),(16927,0x1096010840),(18197,0xa408fff28d675046a51544099c70110020460301600988071467200086908b7002708ce009800),(18451,0x108021084221842),(18959,0x4210002109e11054050042),(20483,0x42ffc2200889),(21499,0x1084010960),(23531,0x1088e1084192442),(24547,0x421004010840),(27341,0x1c021044210840ffced1092d1080218002102a410042ffc020080210065007ff1084210040018000000000000),(30643,0x2108425040258842a84c21080010840),(31151,0x4210060028420084208842080404044110840),(34453,0x10802108c40084210842),(36739,0x1bc40108421096910840),(38009,0x4088440ffc4219802ffc42500421c820310421804010802),(41819,0xa4690662200400c1160c0a034c304865031400100f70143ffc8840128584a100d631980a5a4ac081402a94148c035010f33864238c05a01023891498aa20c056148b514a40348140060281480348e500c01814000520010690046c029891acaaffc06703ff33c030308622c603200150c2e007ff180231aa2850d468102433403615635016950d6e6008b2b10a190280100600c0b205c03302302223591a31900a1a9201b3ffa9860287ff1800c28cc01840140cc300c0300c0958c2300c6f2a866403ff02c6100d49280235800c28004490a000d0b037ff2002000c03201645800320d6e7186b513ff2900322d45180aa494a9024a050c0bffc60ffde35802820fff20d802280303c0affd00607ff20c600100b02868185a05180908d4b011a82281000caa0290630fff00c860280b0400419404ffc0570d648bda020c8022545095c31ad6620c80180010240a7816168004ffda000d400348100c645b06a185042908302c0c99bff0148050240180ad5802500c01182640300e0110a1bd8900d435000a3280500c0100d6100d490a8651a88032481483ff18143ffd63ffda14306b58120200045006d9800a521c0401210300b00409004052000a1800000000),(44867,0x421080452442108aaffc830a84210802),(45629,0x41100401084208842),(47407,0x42108421b082088021084200800),(53503,0xffc2210802),(54011,0xffc67),(55789,0x1ac4c0040e02bff)]
private def hintRow37 : List (Nat × Nat) := [(1307,0x10040),(3847,0x422802010000),(5879,0x4210840100a0),(8419,0x440500400012018000),(11467,0x4248c411080000040),(12737,0x4210842105c328e00101e060160),(13499,0x80),(16547,0x108001084008180),(17309,0x10a4310840500021044210822096a01080228c40200400104200000),(19087,0x421084210042101a0),(19849,0x42108410084210842107ff108220888510422100611084210042088c078042090400902410820080200002008020),(20611,0x1a82010842108421084010042),(22643,0x10010840418a000840),(25183,0x10042109831084210980),(28993,0x690421004210800515c939860),(32041,0x10842108a010bff188407b7ff00800),(32803,0x58c02109441084200822198cb3204210840),(33311,0x42100420884208842108c410042),(34327,0x590421082210840),(35851,0x3141004420884260c4210800),(40423,0x22c851084010041100ec109a0),(41947,0x1491084210842108011944200002),(43217,0x4151442008a3080ea1002210860108021a842108221084110881ffc66088e410bff108411082008a231080508822109011084210841104610880258c65088410890b108021080200822194421084110042108422800210442188421a8021044203c0210002008022ac02ffca21084200c02),(45503,0x80210842ffc611a44210842180421a80110801),(51599,0x10842108a0),(54139,0x1004200842),(54647,0x108426100f),(55409,0x201000),(55663,0x2)]
private def hintRow38 : List (Nat × Nat) := [(419,0x4000040),(3467,0x1000008040),(4483,0x4228040),(6007,0x41),(7277,0x2),(8039,0x4010040),(11087,0x8201042010800),(12611,0x109481002010a90),(13373,0x420804208020),(13627,0x10842),(17183,0x1411004210842190001084210809),(18199,0x1094379147193ff),(18961,0x10802109491b042107ff1084018040100006004260002),(20231,0x42109831008121842),(21247,0x10840105431004250c4210802),(23279,0x84010800),(25819,0x10842108421084010842),(26581,0x31042108421086210802518421000200842008220084269580100400b401080402280e00d8410802ffc4000000),(27089,0x4188042108cd180421084282c016184200842),(27851,0x2228042108421004230040),(28867,0x421084208842108401004210840),(30391,0x12c42108410882000842),(32423,0x4202842108021084210842),(34201,0x8842034410884210822108420884228c42080421008338042100420884252042108221084010422088413b84221c0208c0a004420084210822108241082410861108011082231002108421986a1004210842108404984078c42614221084210185109c4180641004251c6010220108420884000d430084210840),(34963,0x42109447b0021084210842108ca1084210842),(36233,0x42180413800110842108681088700802100421084210842108021086010802108425844220041008421804200c4210842100420804010840008411008010042108020080168000),(38011,0x420084210822190a6108421094001802),(40297,0x10842ffc4210802108403544210881100231088300986008021080210000),(45631,0xffc025184110822108020004200442009e0),(48679,0x4210842108420080200802),(49949,0x10820100421a88500a05108a31080010869),(53759,0x10802)]
private def hintRow39 : List (Nat × Nat) := [(547,0x806000160),(2579,0x102a0),(5119,0x41),(7151,0x4210180),(8167,0x10840),(12739,0x1084210822),(13501,0x108420884000442088421056810842088020886c08842090400004010820080200802008020),(14771,0x42),(15787,0x81228402296110042),(20359,0x28469108420884200647),(21629,0x108a01020b22c4210842),(22391,0x1084210802),(25439,0xc4008802804010801),(30011,0x43d2348c4200842108422094510002),(31027,0x842108020080259442108021084210842014601a8400280203442008420104200802108420080b10802108421098010842101c010002008421b3ff02a200088010842108421084223d401080210802009061084210889230420084010bff79442109699984030c425804210804108421004200842100421080d1184210840008421084010840400021000c0080210842008694144251042100051084200c42109481006410802598ac90042108024104210802108420208c1084010042008420084210842108021086a108420100210002ffcb31086d53042008421080210842108421084203042108023286652402009451080240da00084200842008421d44010bff30042108423384210842109801004002d061084010842ffd8000842108421090a10842580421084268c421088d70c401090010842108021084262c421bc421084251042ffc42008020088a00842100421bc42108d010842108421080200840108420280500ca0614421080b1000210842108021086a1084200943101cd108831004500c42008801084210802108400098410842180420084019442100ab108427004200842108425144210042109681080210042228420240222c0252164108421800228d0a18042008425a0020080c10983228421080210042108401080230c0260c6d008421088500842008cb02442010421084043c42108427884200bff5944230143008421a865108421088a1084210842010421080210842100421084010802102001080510002300401080210960109ee1014310842011480200228c421004250c6a10842288402084210960108421c8490094244405100405000410804100600084b599601086a10c03790421094010842109686a84200842108401080910842109e90084210c42100421d042108421080210842ffc021084a100021ac42108420084200840108423100210a061084250c421080210966109460084010042108021ac0222c4283042108420084259442108421084210802100a003c420084010804100021080210042108401084200842008021094410840108401088a10840018501004010840100421014610040008401086010040100a010880008608904010002180421084200da01004030002008401008b180421080200c40280404bc401016a10040010421000210040100420080210002108421ac40109431804010840100400084200842108020280a014020084204580008420158a0080c10842109401084210840008425000200fff00842008021180200c0202a600084210002008420080210140009c050002100402004010002028401000e2004000c0210060009601001018040000000000000000000000000000000000000006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),(31789,0x802108422ac4150c8710990100411104210000),(33821,0x52563333ff50c874000320091190a3018061ad0a38060194a15814450008813ff200005812720d4019831ffcc8244ea611650280988060),(34583,0x4210842108421a842108421b022),(36107,0x1aa1084180fff109411044200040),(37123,0x290421084210925108421046a),(39917,0x411092d100ca1080228c0102800),(47029,0x420806410842108ea20c60),(47791,0x10442ffc641080200842100a0),(48299,0x42108421084200864300410086c),(48553,0x108421084210842100411a842088411046a0806d104421084208842105e301c4201402109611ac41108420084260c4289c6120002048421084110801108020080200842008610044150441280420244100c411040100400),(49061,0xc3108610884290ca1108420244210802108421044000840),(49823,0x1630904210842388011080250c4200002),(50839,0x1804110842108401084010840),(51347,0xc401082d03009000ac),(52109,0x10802128421080209d0a),(52363,0x42104ca),(53887,0x11228421840e),(55157,0x421080240042)]
private def hintRow40 : List (Nat × Nat) := [(167,0x160),(2707,0x2804010040),(4231,0x28040),(6263,0x10840),(8549,0x401096010040),(8803,0x1084208040),(9311,0x1084010000),(13883,0x108e0),(14137,0x108421084210940),(16931,0x109640084210220),(19471,0x16110842108421084210800),(19979,0xb11010a10840),(21503,0x411094110948),(23027,0x421098710aa038042),(23281,0x42d6a024191252bd2602a8372004180012a8643bc2018461214701b88e181e44c1d12b0200054160dc1204a090c0120000),(24043,0x200221084229802),(24551,0xffc4210842100c0),(26837,0x108421044210bff100026a0221084210842108461a0421084261c4210960),(27091,0x1084128d4b1080a10004),(28361,0x10864108eb100420886400003108421002400840),(29123,0x2108401082210820108e0),(30139,0x4210841108405906e1094250000),(31663,0x10842005e21096010802ffc4250002),(35473,0x1088a00802008020884000885380401c401038406004000c42180221084209869008020084210842108ca70042108710804030002),(39029,0x6b39563018aa0bd491acc5414a1202a6180651a8e5710a93c0e36a886010c051801431845186051541754850040a51ca000c0b0946b011a3055400100402020),(39791,0x89661084202c4110842),(40553,0x4210042108411d441100421004210002),(42331,0x891080210842108852840200842),(42839,0x4269c420144210861100420084000003),(43601,0x108428a0421084210042030421084203042),(45887,0x258c427084010042108422a90c),(48173,0x10921108421084210842108423b842188021080b1b04210840),(50459,0x10802008020084200493),(52999,0xc20284210803),(53507,0x1044210842)]
private def hintRow41 : List (Nat × Nat) := [(3343,0x10040),(3851,0x10800),(6899,0x10840000401000010040),(7153,0x108220804230020),(7661,0x804010040),(8423,0x18040101e0),(9439,0xc41004010040),(11471,0x181a06184010840),(12487,0x4210022),(14011,0x238040),(14519,0x4249422),(16297,0xca10842290400884051c408122010842),(17821,0x84210042),(18583,0x14910800),(20107,0x1084651842108c2),(23663,0x421086b10822080601084210080),(26203,0x2108421084210842009431080b),(26711,0x10022108401084201842),(27473,0x10441108421084010842200401084210842181c310060),(28489,0x4aa6b09ceb0ad44ffc833908341bff09bff310871980929003ffc8019001382871a1645a86030d03190aa3a603298852008001d601a8041900a),(28997,0x842108416104110042),(29251,0x1084202a2610842ffc4210842),(29759,0x10802108421082610842),(30521,0x184268c40108201004210802108021084249c4110822008021844210840284a40884203442fffff1092310841104426216408c4210881ffc221086002040108421004208842100401080022842108220884008842108421940219028ffc4210a005200200802),(32299,0xffc4200842108651090a5488d101c0),(35093,0x8421084210842108284a0402348b5044242c01004420096a10802108891040110842108401086a01c421084251147604011004010002108401000210002),(36871,0x42108021084200401102601084210800),(37379,0x70e63109c910540),(38141,0x427a042108424054010944109a8100421060410842108c50800410040),(38903,0xffc421048010842),(40427,0x421084210442ffc4210000),(41443,0x4210841108421084210a0110842),(42967,0x1084210842108c300842180420004210860),(44237,0x231b4ae090c038c6a2ac0d1bc839946b500e320d6022963093ff183ff298aa228035106a0900418086510c40048a0108a02c8a23caa2b4f00302001c854aa25ffc60510e400560),(44491,0x42108871904221442221a1),(45761,0x580421084210842108421002a1084210483),(46523,0x224b8000100b),(50587,0x100421962b3ac429854010842),(55667,0x2)]
private def hintRow42 : List (Nat × Nat) := [(1439,0x58040),(2201,0x18080281400008000060180a00014050180ffc80),(5503,0x4060060),(6011,0x41),(7027,0x159d6018000),(9059,0x6010842),(9313,0x421044218160581601004050142),(12107,0x4210820),(12361,0xa54610884210440694011080009520),(15409,0x181088021002000000),(17441,0x21804218060),(19219,0x4200820),(19727,0x42108421082210944),(20743,0x22109c51096300020),(24553,0x42ffc4110842108411084210842609a210042ffca02342010842),(25061,0x42004021006a0084200842080425984000842ffc0200842100421000210080180401008000000),(26839,0x1084220441088425a4401084120d66),(28871,0x12210842195a310040109431086a),(33697,0x201c8691437340528c8f1986e195801808819227501654956430c73490e11ad49005811906422865480aa28cae280ca58c648a4a319085000642280000c030100358060),(35983,0x8c91080a50c425204010802),(37507,0x2259040108421044000842),(40301,0x1080210802104411084210042),(41317,0x4210842a9042108001084210002),(43349,0x6004208842108404a842108410080000002),(44111,0x10842108421084210803108c0),(44873,0x4210842108221a842088421082200842108421084209c032bbffffc4108802088421ac421044110840104251a8611c42010842710421044200842008420080240002108041094390c076100218440000021040210c021904000802008020080200160),(45127,0x421004251042109231084100c421084200c6e),(50207,0x108420090f1080200840),(52747,0x1aced1086e),(54017,0x108401080f008021004210000),(54779,0x4310801)]
private def hintRow43 : List (Nat × Nat) := [(43,0x10040),(1567,0x18000),(5377,0x20),(6901,0x4010a0058040),(7409,0xa0704a07016020080601403008080000),(8171,0x407008068040),(9187,0x1004208040),(10711,0x2261c00),(12743,0x108ad10840708a158c42),(13759,0x1044200040108a0),(15791,0x42008421084000042),(18839,0x10842),(21379,0x802510042004cf),(24173,0x804200842ffc4210841585e908842088401086100bff108611080268d601084210842938601084260c22108420806008822510421084210802108400804208822080200882008000080200802008000),(25951,0x42108422004210920),(26459,0x1244210842080ed62060),(27221,0x108021084210842),(27983,0x5204210842109a5594c4),(35603,0x500421080211c421084200400),(35857,0x109441086b104415904138c42514420984210820108ca081c4284221082010842109a008bff24c02108c5100020082208042104421088610842104421082228c421084008802108410882228c42218421084208840108c11045059060108201000a10822410221002010948108e95004008883108e510842000401084230040108421084210140),(38651,0x1094810809109c4),(39667,0x10924190421a042191a4280c51084200080),(43223,0x108a01080208842108421084240c08),(45763,0x4210842108424a80a),(46271,0x1108020044210852),(47287,0x4210842088420ad810880a),(48557,0x11042088421b0421082b00801),(51859,0x95006500c42),(53891,0x10804),(54907,0x4209c020000200802)]
private def hintRow44 : List (Nat × Nat) := [(1187,0x10040),(2203,0x10000781c0),(2711,0x100401008010000),(3473,0x10020),(3727,0x4010040),(4489,0xffc4010040),(4997,0x1084220c00),(7283,0x210040),(8807,0x42),(10331,0x840),(14141,0x104241096251040),(15157,0x10842108020884210842108420884158042088b00a822108425002a0882240c20080200800008000081a3),(15919,0x4018100),(16427,0x108410004210042),(17443,0x108021082010842),(21761,0x1084210842109e310a02100421002018040),(23539,0x88426ac6b10c2229042ffc42),(24301,0xa966000d406050b10bff108c01080208842228a60084001440108020080a108423004000400),(28111,0x10841109891080c),(28619,0x420882270ca01084289400),(31159,0x221084260c221084231002),(31667,0x10842008421084200840),(33191,0x64108422384210940),(33953,0x420084c00c420880200880108021004208822108015300100840414400094f088421004212c6408042108423980310040608401000110800),(35731,0x421048a108421086a204420884210940),(37001,0x1ac68108201084210803),(43097,0x81e558c42228412284210001),(44113,0x985250910e19164285921aca130c037188b1ad84691472806020d67187ff08c8b1ac2528c05580aa580cb1a5a552c041ac101854b219630900401c8a380ab60c6a),(45637,0x1001084210bff08c420884210842088421004210840108a61084219442003ff),(46399,0x109e42184010842004421008d),(50971,0x3a8021084210842),(51479,0x2140251022),(53003,0x1080219441ffc0200806),(53257,0xb088401080110822100c110804)]
private def hintRow45 : List (Nat × Nat) := [(1823,0x16010040),(2077,0x24d7000008000400e0280608014018080400600800008080401602818008180),(3347,0x1000108040101a0),(4363,0x1084258040),(4871,0x181a0000e0),(5633,0x10bff08120),(7411,0x480e0000832802010040),(7919,0x1804010100),(10459,0x108402808b),(12491,0x10842108406004010042),(14269,0x1098f00822290401080200800),(15031,0x28c20),(18587,0x201084261d631004050c20),(18841,0x42a8060),(19603,0x1084210802),(22651,0x8010240),(23159,0x42499c8108c000840),(23921,0x287ff2c4421004201402504421082351041108021818b10442100021004210000000000000000000),(24683,0x42108011054d39442109e110820108a1),(26461,0x421080100842109635000010020008400200211420),(29509,0x8892009831084210a8410bff1044223002108221084210841108421094110827108b14384210842100221804210842694020000210842088200944208842109e310a8509422100220000310006),(30271,0xa451c6910bff0a08352440),(32303,0x104410084110842310021ac6e10a4610860),(33827,0x4010865108421082208842291231a442),(34843,0x108421088b0084222082108021004210042),(37129,0x10842108cd1084219042109eaffc43108421004010000),(38399,0x83ff0304200842298422c8a01080252c201084001440108400800259802108421000210802108020880262840428420242202c023c04210402594020084052d881084210842109a700802105ab1080a088421084013001109602a4ea1084002c021084210165108426001429c4200a070084031c415180510822088423b8011096010141108a038002108421080200801484020080210805108400084210842009a9020421084202a000ac42300a710806008401084210842100421004210042ffc4010960108e8100d0108420044210802018401094700942008423404200bff10841108516a44001c4210440108401004210840480aa10802300020a8421080210040108420884245442580420ac424a9a7109c652141108021004208040280421084010841108021002b1014500840108411004228040ffc020080700840014024000210002100020084010009015800080a0080b00802),(40939,0x42108420084010002108420084200a61),(42463,0x8d852806d1084210842109e300840),(43987,0x1090510842108421088610840108421b442),(45257,0x108401084210842104a0),(47543,0x42100421095159802),(50591,0x10842009601080d1a820),(51607,0x2252a10840),(53639,0x421b802),(55163,0x100000080c),(55417,0x108421a809)]
private def hintRow46 : List (Nat × Nat) := [(1951,0x4210040),(2459,0x2050020),(4237,0x800),(4999,0x4228c427044000060),(5507,0x40),(8809,0x10822108011084068020),(11857,0x8425804210042),(12619,0x20040),(13127,0x100420004030080),(14143,0x105c8104a038042),(15667,0x4228c4150c411004010040),(17191,0x601084242c405086a10040),(20747,0x811084288c40100420088310801),(22271,0x100401084210842108201084010880),(23033,0x184cc1b0642282a68c6a72c858248a824865100720486591897906e50d80001c1083ff),(25573,0x421082218402100421084210840),(29383,0x1e1108411a042115892800410842000401084010c42),(32177,0x108421082208969088421082219c4210820108421082270c42185021087108041108aa0882008852108421084148042108641080b104021092310842088221092a18442008421088110842080422186408842108670802210842108600084209442089a0108400882208c001092b08022088421004b00040100221002210040008a000840),(32939,0x42100420042a1086a109a3),(33193,0x2208842103ff1004210a4310842108421996810880108421080210900ffc601004000c420054410841108021080252402014021000a10941100401904018003028030000000000),(33701,0xea0a4423882010842108221084210840),(37003,0x4210940),(37511,0x4210842108423a9a410a4e1084200042),(40559,0x10842108641084210842108420a44220066),(42083,0x1044210042100421084103c420884210842),(43607,0x42100021084038d6300842),(43861,0x1084210980081a00084259866108421084260d4810823108220a42d088021082210802108201002210187108221093209c655244222842088423840228563104425804220c421082250c22ffc411084279402108421848a108ab108e502c42104421080238c4102caf00bff00042108021084200860240021080200000),(44623,0x421004258042108426340000802),(45131,0x210944088423a842108421b44173c02),(46147,0x1080208c401086c0090a10800),(48179,0x884210801),(53513,0x100420104202c42),(54529,0x20d6608d6a0308701d6e2340a04d213ac643280b1a80a02c110282b01003),(55037,0x108420080703802),(55291,0x201002),(55799,0x2)]
private def hintRow47 : List (Nat × Nat) := [(47,0x40),(1063,0x8040),(1571,0x0),(6143,0x41),(7159,0x190000004008020),(11477,0x401084210aaa108231002908820),(11731,0x40108401004000060),(12239,0x42108027a042),(13763,0xcc1084210000),(14017,0x510e828041ffc40),(14779,0x14400042),(15287,0x6710940),(16811,0x10842200201094000842),(17827,0xc42514201acad),(21383,0x1096301c4200802),(22907,0x108e91044000842ffcc51084200802),(25447,0xa108422904210822198021080210880),(27479,0x10bff100241006a28c0a),(28241,0x18330d0309023218a933a7120c8f200a349d4619960699a7190c060460ffd4308ce0791407a060011a00048000000),(31289,0x22108681040210848ffc421084210840),(31543,0x401082b108400280210040),(32051,0x228021084210841708421084000080),(34591,0x42101c310844008421004200c0710840),(35099,0xe01080210842),(39163,0x611a04210842),(39671,0x420804211842080202b042ffc240084210002),(42719,0x204184a110802109e400841),(45259,0x421084200842108421080210042),(45767,0x42108411084210842),(47291,0x4259c4010875108402184200842108f000842ffc42088428004008c021b1461ac0221c640080160002880041084000802100400080500000),(49831,0x160108421042710868108420104219440),(52879,0x8421ac7009002),(54403,0x1bc41814421088e0080221c02)]
private def hintRow48 : List (Nat × Nat) := [(683,0x4010060),(1699,0x601802010040),(2207,0x10040),(2461,0x40),(6779,0x4210840),(8303,0x1661080210040ffc4222842008400084000c0c10946009f3008400184210842100401080200842000000000000000),(8557,0x4210042003ff),(9319,0x8842),(11351,0x92c401084210840),(13129,0x1080a1004000840ffc40),(15923,0x421006a08042),(17701,0xa16ac80090600148c3800319cca0810052563a00a3902492000450c6748ce062963ffd8460000),(18209,0x108001084000842),(25829,0x8c40108421084209c70004081082358c42109431080110042104026884210042108c2089611044210842128412044100c420802210842088424aa6300c2210040108420014410042088421006c1082c500201084010022088420802008020080200802008000),(26083,0x694a31084008946),(26591,0x7184268c42108eb5148128c42),(28877,0x421084210802004401084210041088421084021409),(29131,0xa100c20108a139042108421944210842),(29893,0x884409c42108421084210842),(32687,0x108422006e1084210985108421082000842),(33703,0x2410606140210840),(34211,0x10a441084210905108021080210042),(35227,0x1082210bff1018418020),(38783,0x83108421004210842),(39037,0x40108400082218002),(39799,0x38c5062fff10842100a300800),(40561,0x400884210842108ac10842088424ad604304010947080420084210860108427000210960),(41323,0x818242b228e82158a228803ade50b8042ac28890ab045052001432d45310f254540600a1228aa004b53116c092244a8ca081b028106ffc8804ce42350043406491493110b590a74312d8a02a5048601bff32d0559a6c015a023c89544055b031229e43a8c85a7ff4808e3a8c108004013ff20232491a421d045950a53481a90e001d450208b030c16808b3942022800640044917029c0a894040200a0152a),(42593,0x10442004421084210842108951084110802),(44371,0x614421ac42008aa),(44879,0x1044210842000411084210823),(47419,0x42108641084210bff108421082200972108a3),(49451,0x2310887008421080010840),(51991,0x1084228000),(52753,0x420894578dc628c4210860),(55547,0x22800)]
private def hintRow49 : List (Nat × Nat) := [(811,0x1004010040),(1319,0x20),(2843,0x100e0),(5129,0x601804209822),(6907,0x200814300040),(8431,0x1088010040),(10463,0x2010a031084258140),(11987,0x42108421004010040083ff),(13003,0x14310820),(22147,0x4881984000842),(22909,0x30524515a419bff5186708e0a8a4a42a8242146158143490611818078003201c71a1435800358d400814478020),(23671,0x108421084220c0010842),(24179,0x880b101640144210840),(25703,0x70c421050b0884218440ffc4210002),(28751,0x421088308042500853b7ff),(31799,0x1084210842290421080a),(34847,0x10842108021084210442),(35863,0x108401084210842108810096051006),(37133,0x104420282910963108661084203842ffc410084210880),(39419,0x42108b10886a300041084248c40),(40181,0x108421082059c421084218442008225984110842108a811042088421084a5884208121108421084208c400104200802108421984121442108422844210022100421092b008421086650042108411b46510890108ab0882b088401084210424214c068c0400842300422800281042100421084200969108021804210c000080210040),(41959,0x41ffc421084272c4200000),(42467,0x4229de518440108a3100423986b0000c10022),(43229,0x42108421082b108c010840ffc40),(43991,0x1088a108421084221c221004008008),(45007,0x421004221402),(46531,0x2945032a418532055405814031cc1180241ad8b194013100a599845806a0106029005ffe0330d4550fff20401730042840700ce3028061a8031800a994290b7ff195c78006558c0d638e58986f00c010140b78d400160658080380049806b88cef01c6908143246241808b00c8350c2a794035180160c641a887180ea2b40398003980e32248300cab083ff02a8531566ffc0350c741908cffeaa280200042350185ffd800800a50c80828805a5ea700041802b04403ffd63a846b018642186029c8002947010600248f1b24750060531430040620020518612288a50004591a0539602018422c832140401bff2000324bff50c8650161281491982002c0d984072b08b02c04005c000c6d1a5636a96322c0362c653a81321d80334035100102c800286f00411335471808101a802340302491014205240a23060034091c0c3090802808b18089193ff3000b2400e481803a881ffc0e1a8ec0546000c14183ff5000c1a81128c0a028206800a00c04ffc0702c03200010280b00c01000000000000000000000000000000000000000000000000000000000000),(48563,0x10802089451080200442ffc42008e5),(50087,0x42108221084230c2250002),(52373,0x14610842008220284289c0500442),(52627,0x1084210802),(54151,0x108804b002)]
private def hintRow50 : List (Nat × Nat) := [(431,0x4000180),(1447,0x160),(2209,0x1004010240),(2971,0x40103ff),(5003,0x4010020),(9067,0x4271e60),(12877,0x1092a100421040220040),(15671,0x4248442109c4),(18211,0x42109061006810842),(18719,0x4210042008a110840),(20497,0x40190e3104421884228c02),(21767,0x691084210840108021006550842),(22783,0xa8421082510144108401084010040),(23291,0x4270c7358c40104e3204420884210960),(24053,0x1088a008421094352c40104401080258c42),(26339,0x104422808d1084110823),(28117,0xc40718149205806d42a191e51a7ff58cc80b12b28de378d680208b185643140bffc8c1bde71906400160011465b5202b56800d6330543ffc0b01c00),(28879,0x42088420096469042),(29387,0x3ff108421082520c221084010a4d008421006b),(30403,0x1084250c4010800008421084010802),(30911,0x2004210802108f410864109c0),(31673,0x280ae104051084210802108401000210841108ed02c021006b088411004002c0700840110421084100801ffc02108400084000801229c00080b180021000200000),(37769,0x42100422004118042108421094710000),(41579,0x21c421084010842390420884210842100421084050020),(43103,0x83108421ac42ffc421004210100),(43357,0x42108421080affca3130420084200400),(44119,0x28042109c3108404100220d411084200802),(46913,0x122008421084210842108421084250042108420081303440),(49199,0x1088b02442109430886510040),(49961,0x108411084210842034660204210842108c310041028422b0430084200842),(50723,0x50c2210073010831084200842),(50977,0x8221088050c02108451800400860108021084222c42ffc0400800),(54533,0x110442108221084222a47108e4690421086a0086600800105a100401),(54787,0x80100800)]
private def hintRow51 : List (Nat × Nat) := [(1829,0x3818058080580e0800809008000240380c070140503ff),(2083,0x6804018000),(2591,0x10840),(3607,0x1004008040),(5639,0x1084220040),(5893,0x42108400004018000),(8179,0x1084200040),(10211,0x42),(11989,0x420240350c40108411084200000),(13259,0x4210440108e4),(14783,0x42009c0),(20879,0x108401ac421084210042),(22657,0x621461084200140),(24943,0x1084210842108022a84010842),(28499,0x1084220c421080d2984210802),(31039,0x8420b8031004210842428022a008),(31547,0x2080401b8421046410840108400004210002),(32563,0x42108421084200842101201084200481),(33071,0x26c442108421084210841301401044200801),(33833,0x1096420c616a1c40884200842184423080210a6e088422002410822108421840210866109061044210842234420802210163a844210842108421084108042104b000c426886a100221ac2291442108421088a100421016302c0030c42008221080010842490001000210842100401080b),(37643,0x10842108421080c1082610002),(39421,0x8842094421084200c421084210842280022b48310842),(45263,0x420882a380421080210802),(45517,0x2310842108021084210442108221088110822088220044051c40108221082322c420884210842108411084188c221080210bff1086410042108200880210802108c410842108421080e0048310042008401084202802108611844210841009261084200c42008421080200081008021040210441108411044220402190c1104410084202c4010060),(46279,0x1088a42c021088d5a8020040208002),(48311,0x8),(49073,0x741b9400506a30c0430c03011872d424028c351e4359ccf004040810ea1fff0348c20d0a02c003280a0202300023010a701c80),(50597,0x8d108423c0421084201140088ad10010108401080200802088401b802108080080000000),(52883,0x840),(53899,0x62008420000a0080c),(54661,0xab0206c0880200800008ad00802),(55169,0x401084210800008020098e0080a)]
private def hintRow52 : List (Nat × Nat) := [(179,0x10040),(2719,0x40),(3481,0x1002010040),(4243,0x10040),(7037,0x46701525580002018028180a014000020080602806000240),(9323,0x40500c020040),(10847,0x109c800860),(11863,0xa310804),(13133,0x10820088ac109860d44210022108640884008020),(16943,0x108420884229cc010860),(17959,0x421014110804),(19483,0x422204210183),(19991,0x421081010840),(22531,0x1086030c021080102842),(23039,0x842108e009041ffc534184202003),(25579,0x842ffd0c108421084210842100420822062c4200800),(27103,0x8c41108a31a4421086410802),(27611,0x421084210840),(28627,0x1084220842108a91be800884210822),(30659,0x1491600010a8c709c082140d2252a610a60c1855248c524084ac0509d6821626230272001061081004e64cc240a4a12142432e0852c285202409c0868148a1424098012294499004ffd4442d07618812a885616210248c0916d6ade12014140584394883856d511c422da00908032c255a5282020520425611c6280012848b433ff007ff0948c54c81290e15048b5a960014e06142751086720ef2b48d01d2a0952e01164390876b02423121ffc2658200507ff6800122caa59d450a184503ff70024098ed9a42f251504adc461826ffe8003c2c59424014a78900124fff3148b0b4e494c275188851cc5ffc8b690875014dffda65842600481220344ac0409581ffea633bff381c523146214ce0b1006a925010040280142820a062a02cd5ffd41594245812101081205a031ceb3a8245316442c2502026097ff487ff32ce5004860914159624ffc9409c01201693a4ed69825231482aa4172d443a424203ff4b8e10a3ff3b4243848a284e529cc82b1a02016a4a88c08141ffd460b94535024284cb006070800100424200014b5a63b4c09282401c2b0980a010a65b8ec715732288a0296008161230200340a238cc0c8e482c81ffca1090e1510ea0b00a5108009cc4ffc815a48a71144081852000a6cc8a393ff63bff2bd415258422c2850584018eb094250808f2bc2a6242088147013ff221cd69a0921c0961226345855008022c25081e03914e5a1eb64d463c888293ff08005924ea228123108059824394aa241c8882442c1a02298d591476a0202a3ff3008022d64201602a88a32cc02800cffd4731494537ff090ad51fff510ca094284820642d27400cb534e05a4209a1405456400080390ca4316a4912a7b180334a82828a500a40a9a424da5098a70ac804ac062150a2015539028580c4700242bfff0a52a3282040085601640b0a030029629cb200070900a2a8a45a566500cc69000500294302a381643814008027094263a807218122acb422d86590ca7002a700ce5a0c5518ae0a160000aa080800b5600808709014680800a42e5b4006810020144881c021425610c022d890000709d6023c80098c068027400002002051540310c0ffc242818f000eaffc2e0a940094a009024083ff71c86012a003da002424092000a540311453a8256816761260510200802621960383ff781400c10580160090a000025701c451540091a009820094e051c24718200c020580ab690200802d09940401482ac80510ab0a8806008a000e0081660b180200267b5672002051824035a432a0f80160003ff5118020000080806948050180280e0095042014458000481400814058028380a420080097ff0b82c5a56520027400c06ac8060140600a0280285816009208090802002d091640c02409d2d0300048160781600914020020700803008078200981200c405090259d50a0800048027099a009bff52d6009c004008069c2a3802509da0000292802a09824091400388f500060100701404ffc0602810010000100058000018000440502000580057800658006),(30913,0x40108020b042008201048822c421a442008021004200840109611008c0084210842300020080210442109491bc42008a4088422004000c0601040008000000000000),(32183,0x1080110842108421084210442108a0),(32437,0x2009c9328001084210020),(33199,0x108421004261c42108402914010801ffc02),(40819,0x8d10842108421a44210842208a0),(41581,0x42214420084210842380421094e108421084010125104401084161442088016044210842008411080242c20),(43867,0x1084210143190020084218002),(48947,0x425888000803),(51487,0x230c31082210c40)]
private def hintRow53 : List (Nat × Nat) := [(307,0x160100a010040),(1577,0x160),(1831,0xffc40),(2339,0x401008010020),(3863,0x4018140),(4117,0x10820),(5387,0x40),(6911,0x53802228940),(7927,0x8800),(10721,0x60842218421092a10940),(11483,0x421004010040),(13007,0x1014408c80),(16309,0x21084210842600a71084010800),(16817,0x1821084200a6b108800098058042),(17579,0x510427348010002),(20627,0x3ff1084210042108a0),(23167,0x42109686100030040),(24691,0x2c40108427a8400814000c4200800),(26723,0x4211c4210442108cd10146),(27739,0x2c42108421004218041),(30533,0x42008420098f0094019442020400086a108420082260c4210126100400084203100100410000000000),(42979,0x1831044b089641084210841),(43487,0x141108021084200bff108421004210042),(45011,0x4010842108041084210840100421080401002011871084202440108831008000842109601080240d8000c665800210842108021088301442108421004230c421080f10840108ac10840180420080610bff00963100ce018420100210802498403d04210042108020080703c021088310840108421084210985108020380210042108021080210a021084200864108ac108a610802108401084c6a4021000800c42008421084000842108023a00c108024080321442190420080221840010ab1084210042108c01000310c0210042108711080210860108090084200842108421086d030cf10842008426806b6818759c0b108420088010806180a4008421004229d0c1080210840108420084210840108420256800802108021004200842030421080210842008421004010842108870084259d07108401900c0084210842108021086b400421080210803108851080f10804ab4021080210842109801004210842190420084200967100021008000842108cb28c42100421004210842010890098400c42108420084243042ffc0210802108421084200bff108421084200802108421084210842100421084010042008031b442008420084210842008401084200c42102030140238042234032804252802342440084210865100421984210004108426be041084200802008401004210840114021004210960108422200200c4210802008e41084210842008421084200842108c71084279c4c10842594421880b108ac0084210803008e36884000842008026800e1084210060020021a008108420084200805ffc0210842108421080220c0410002108020084000802008a0008031088d2812c3400200c4210042008421000c18042ffc40580421084210842200a310042108401080210840100420104200840ffc4280c11108420090b100428201243c03180401080210002108400340210880108600080c00802600021000201806008420080202c020084000802008020084068040008090080200840008021000f01002100000000000000000000000000000000000000000000000000000000000000000000010040),(46027,0x10042108421080210800),(46789,0x10442104421088510840104ae0080d1084200002),(50599,0x104410940310841),(52631,0x84210802),(53393,0x20240110802),(55171,0x421084200802)]
private def hintRow54 : List (Nat × Nat) := [(2467,0x40),(7039,0x421084210840),(7547,0x4210000),(8563,0x8300040),(10849,0x200bff1098e100421b00100000),(12119,0x1090010080),(16183,0x421004218060),(16691,0x10842108425004210280),(17453,0x11288cce70cc360c66538a030467527ff58c6688c237288380d4402a60000c02814341481221a4000a05806460d402916668121),(17707,0x84210020),(19231,0x10bff00c42201ac1004000842),(19739,0x421a8401084210842),(22279,0x4210944100c31082410843),(22787,0x20108641084210860),(25327,0x1726054001d6422c08011e70100b2a960004900808088188029e5881415040b611c4220e5718aa22c0668200018072a8ae20220234ae30004010ce0bd802b004020e0ffd443c180010090100823dab69804043ff910800282b035072188affca059001004a0221840390b094804100729dc92380a3b009584cb5048b03005448802a8096c40b303ff01a2702c010188133dc449004591c12200532dc533e20080a10c0a03296500481ffdc4501675940a015607c592ffc8c4ad6801e89011a56b9402854060140415a604901714062ace50914e3342affc8029cc0201845860559c04218ca21405ffc0c098802cc2a3140b51d45004043542002d440a82b2140b0100b0116050025014f00c0877a085028a058146200c0080e03800c5940430020a800a014aa2808b280270108061520225000242508149028082042521ce9ffc0b02d0e049440300a018279a8eb51406ffce00056008005080c0010c001d80014200054000000000000000000000000000000000000000000000000000000000000000000000000000000000),(31169,0x10842a0d238a5641084210842008851082010040),(34471,0x10bff104021086a68c22),(35741,0x20108e600842ffc4210aab10842109c0),(38789,0x1098008946108426a82c108420884250564108402a403),(39043,0x1082e214021084220c421002000c40204201080f),(39551,0x1084210840ffc4208c0a30c4200003),(43361,0x1084008fff1004219002109891081110840),(44123,0x4110862108401080010842),(44377,0x1084b580421000210800100a0),(45139,0x42108421084210842),(46663,0x42214ea1000d1008d0080329040),(48187,0x860108421818558c6c),(48949,0xffd690802558c81505830a1eb2a1407823021d45ffc6101c0300ca4024672a0040900558c8e04c6100fff303ff2ac00014030800f00c24),(49711,0x42108425904241042008421084010007),(53267,0x234420080200000)]
private def hintRow55 : List (Nat × Nat) := [(563,0x2000100),(817,0x2),(1579,0x1006010000),(6151,0x40840),(6659,0x14008020),(6913,0x81200a060161181c398060281408802080140580000810018160),(9199,0x19020),(10723,0x29ca4),(11993,0x108421084020040),(15803,0x10bff10964),(17327,0x108421004010040),(19867,0x86510843),(21137,0x4208c20108421044260c2208840109b068c2228c4108945088411080a108421002010842109878184210023101e01082209020090200800008020080200802008042),(21391,0x42100e41084208945),(24439,0x66108421084020c42008e2),(25709,0x100221080228d6010840581875056030c421084258040),(27487,0x1431844260c20680a018140),(29773,0x10042108021000258560104422244050402008421080120042104601080b008420884219002100401080210040100020000000000),(30281,0x228425104219042108421004210003),(32059,0x401084210840204404a840108d000842),(32821,0x422086f0084108842108221080c008221082220c22108422a8231044248042108400886affc410944200402104209004210488104220084208040ffc4169042108425044258c021082b180422016008842100602a80a088421080361422614406802210842088401080010820088201996498c2208040781c6108050084050802),(35107,0x10a108421088d101430804210a2600406),(37139,0x3008a028c412808c1086a10806),(37901,0x47144610842),(39679,0x2210860100421004251840),(41203,0xa31084242842100421084010842),(42727,0x421000274041108421086a1084200840),(47807,0x10825108420ac7122c42124021082c0086a00840),(48823,0x23c421084259c0310842),(49331,0x4208c40),(51617,0x4210842008025806b504400180300022),(51871,0x1084200964108020040010805),(52379,0x108ab1086a),(54157,0x9c264a143690d002601214614a86c32ce50000b00c8a03c0948c881a807003ff),(54919,0xb10800)]
private def hintRow56 : List (Nat × Nat) := [(691,0x40),(3739,0x1002010000),(6533,0x4280802500201084060000),(8311,0x4210040),(8819,0x3240010040),(9073,0x10820100421014810948),(10343,0x108429804210840),(11867,0x2218060),(14407,0x1096a10840),(17201,0x42008e00098010042),(18979,0x241081310860),(19741,0x1c568002008a41002210000),(21011,0x10807ffc22180220804158c0f10842),(22027,0x20090221080110183ffc2210980),(25583,0x4179042088401084261c0200820),(27107,0x41100c0108201088000c40),(28123,0x884218160),(28631,0x1851088b108423a84010002),(30409,0x42108401084210840108420084235442000051004208842),(30917,0x41108421084210842108220084210802108411058510842308429044110842005a000802),(33203,0x944258042109041084210940),(35489,0x1082210802088661084251820080e51084200842008a400442090231082b108421084210bff10bff185611084210804109c010842108837904202fff58c420884010842180420080210042290220b422108421006810042100021080200800),(36251,0xffc82108401080210042103ff),(38791,0x4273da3195d510842108205102210840),(40823,0x1080210442108420084010862),(44887,0x1a110042108425108d0882210861),(45649,0x42108411080a51c02088241088a01c0a08c4200842),(46411,0x10842108404bc421084210840),(46919,0x42190021086e00842),(49459,0x421084201c42),(54539,0x2c0088b01000)]
private def hintRow57 : List (Nat × Nat) := [(311,0x4000020),(1327,0x6000060),(2851,0x1004010040),(3359,0x40),(7169,0x10040),(10979,0x1084110842),(11233,0x23180021ac401002b1944010042),(11741,0x83990421020000040),(12503,0x40),(14789,0x4210040108421084218042198421088b1014708802100200802000020),(15551,0x141290a610042103ff),(16567,0x10842),(19361,0x5104b10860108021004210042008400084210000000000000000000),(20123,0x4258040108421a042),(21139,0x10842),(21647,0x10bff),(24187,0x200842008ea1084210842108021004200802ffc8a10840108420080200c401006038020008400080b1000000000),(26473,0x108011084208c420084110811108ca08841704421086b0804220442080220904200804108421084208841ffc40108401084110822090413904c109650a84408c421a04208822108a30884208822108422802308842088260802010023000400004210060101400882210840500220902008000),(27743,0x10885424402004159440),(28759,0x1084110842108411084210840),(31553,0x426a842108429a0202b40500182008a0),(33331,0x108225100210842),(34093,0x104420a428ffc40),(35363,0x10842231e6108401080210002),(36887,0x223384200c421084251946),(39173,0x10842101e11084208842008020084142e64008401088b100801084212c0210842),(44507,0x10042108421084210860),(45523,0x4210840108401004010802000021080110002),(48317,0x40c4239802004026b841ffc2c10002106032b02210442104401084220460580231000a0904210842108421084200000),(48571,0x9a458042008aa00c225bc611084008800),(52127,0xc11082528440),(54667,0x1080202c02)]
private def hintRow58 : List (Nat × Nat) := [(439,0xa0),(947,0x40),(4757,0x4010080),(5011,0x60),(5519,0x144200020),(5773,0x6608020),(7043,0x4210040),(8059,0x400ac42),(9329,0x421084202c80),(10091,0xa44258040),(13393,0x420806d1082219c42),(15679,0x4110802),(16187,0x42000c520c42),(17203,0xffc42298417c04210803),(20759,0x1084061860),(22283,0x1084200943048641008a00060),(22537,0xce11c40332bff514e105460205835906849c80001690a008ffd40600683006589e0e0a8aa001405140028d002800033060610a040005),(24569,0x1084271040194421094031c0222c4010040108201000200000),(26347,0x800222042108426800268001),(32443,0x40108662c442100421a04210802),(33967,0x7a842108421084110842),(35237,0x108421084210842108e4104421080202802),(35491,0xe28c2210842140e4188e028c221808a00808),(35999,0x10880400021090010840),(39047,0x1a842108a01ac42),(40063,0x108421086c30c2c00842108421086000801),(47429,0x1084100940010421082b10042108220014610880),(49207,0x42108421088a108421804200842),(49969,0x395c4008421800220c420884210840),(51239,0x14110881108420044000842),(54287,0x710042108b000802)]
private def hintRow59 : List (Nat × Nat) := [(59,0x7004010180),(1583,0x804010040),(5647,0x30040),(8441,0x10842109c610026),(9203,0x4210a400022010840),(10981,0x42108601000008000),(11743,0x81401004010022),(12251,0x40),(13267,0x104420892029d43),(15299,0x61220426a165),(15553,0x1082210900),(16823,0x831004058085),(20633,0x6e1084210861015476944210802),(20887,0x4010bff1084210842),(24443,0x10a491086000842),(28253,0x4220442ffc42281c8104421010a10802008031900310bff32067008420080388040009e0010420b0421080b008031084200d600000000000),(30539,0x411084220dc0),(32063,0x8420884252ceb5004210841),(33587,0x421046b108230b82210042),(33841,0x108421004233441105e06afff285a510800100420888a10802),(34603,0x10a871086d08822108421084110948),(35111,0x4260042091621084220c40),(38413,0x1080410842108021084270442009a500802),(40699,0x221084210842108421084210841),(42223,0x1098823842108421084210bff00002),(44509,0x4208901108411b042108423380110840108cb),(45779,0x42108421004208800),(47303,0x40200c0210862108425b00c),(47557,0x4210802088421090c0084013402104428300158c42008ae1004200842008020884000980108400000000000),(49843,0x4210840108421080210842),(51113,0x421084200842088421084200802034cb00c421004200407),(55177,0x1084152422104611046150400)]
private def hintRow60 : List (Nat × Nat) := [(1457,0x6840001e2060000080a0183ff380e018160303ff380009000000100181606014050160),(6791,0x42108400804020060),(9839,0x401004210000),(12379,0x108421080210a20),(13903,0xe0),(14411,0x2108611000230000),(15427,0x4220a2310842),(16697,0x108421084210864108641094010842),(20507,0x22505431084210960),(21523,0x190e41082210842108401084010040),(22031,0x5144210883),(22793,0x88030942210825524401004220141224421044209c2708042100aa108811012410442228402004210842088251082008824108200894008c40080200802008020080200802008020),(24571,0x4345110bff10442101c0),(26857,0x108021080251c423980019c42),(32191,0x10983100421084110842108020184210880),(32953,0x61ffc80303ff42881aa580240cd680853308a328c52c020590c42c9e808285480a428c8a514604b900414646018458d417b4205956958164ffc885846a20c00180070148002000),(34477,0x2280610422108221b44261001104861044208840088420049410442108052904a088421044110822098421082268c41108421000210823108810886710842100421a8421086010bff1082210842108400804210040108421096c3884010840080420096000071088801080010860ffc42108040080200800),(35747,0x108421b4411a8422a842108221004210c02),(38287,0x842530425104211040),(41843,0x45088c300842108421d405108420008701c03),(42859,0x1c010841108a010928018e408042),(44383,0x8e108425a42c008ca10842),(45653,0x100a00920180cc10840108421080241800),(47431,0x422004204800108aa00442),(47939,0x1084200840),(48701,0x8c93419e31912578da022fff313ff183ff02c87228861b06e4988b1b8aa7800cffc64010053292b2b06700c06),(49463,0x4208842108421084210c4200005),(49717,0x1082fffc6a194421080c1ac02),(52511,0x10842ffc6b),(53527,0x4250c2410442),(55051,0x108020200202802)]
private def hintRow61 : List (Nat × Nat) := [(823,0x100103ff),(2347,0x10080),(5903,0x40),(6157,0x401000008060100400804010040),(8189,0x4200842),(8443,0x42008421080020c40),(8951,0x109230006010080),(9967,0x421084058040),(11491,0x10840),(13523,0x40),(13777,0x42ffc220102210820094420804003180580600904008c220002230022088200802008020),(16063,0x42),(18349,0x42210980108201098000002),(21143,0x421084010800000421084010042),(22159,0x420804208002000a428040),(26731,0x421084200cce109401084210800),(27239,0x108021904219886684421004269442),(27493,0x8ae50c4010822008021086b1080200802090022304210802a104210103108400092b500400000000000),(34351,0x1084068442ffc4201042),(35621,0x842100421084210002),(36383,0x4209864104420ac831094400a4010842),(37907,0x70c42110421a808),(38161,0x235cb194a41c8643288b19112314013208cffd2370c0370d4358d6432fff291201b0816a0e419427287ff439249bc3220012010232a00560403718801b80000460710803040951009),(38923,0x1098410066108420884210842108a9),(41971,0x10442604410042530003108421084071445781431084218042008427144270c02008411084210842020425000210822008421ac420084010842108425800210842104421080100901116231000b004a31086d10842008021002210a4700840008081a442008031344210842680420884200801009e01094500801008020800510842ffc420080f1004000801),(42733,0x833ac011008510864ffc422904122402),(47051,0x8871044202c81),(49337,0x4210840),(50353,0x421090062c42108421080208805108c50080010005),(52639,0x10925080411090310842),(53147,0x4210800),(54163,0x1)]
private def hintRow62 : List (Nat × Nat) := [(443,0x4000020),(1459,0x1004000040),(3491,0x1002010040),(4507,0x4118040181601806010020),(9587,0xc4210040),(10349,0x421082a10841109e01048010840),(11873,0x644a161a8c61390601846071800180e120061),(14159,0xe01084029161),(14921,0x20042109400884000040108425804210020),(15683,0x4290022000801004110042),(16699,0x420c04210bff10442),(17207,0x420806010022),(17461,0x101001410842008010084221c22108400084000802),(18223,0x42304421084020042),(18731,0x42108402004210800),(27113,0x842104411804200820114ae088641084110840108421086021842089680089010bff00802108421080310940600000000000000),(27367,0x103ff6044108842108411084200042),(28129,0xac4219c221084100441088030884202c8a10802108421084210842108421002010402590610048b108421084040c22108421904209042088421082210040108a052042108420804050022089cb8aca008840224425104010023102680942200040000200800000000),(29399,0x420884242c0c10984108021084210802),(34733,0x421084268c42440421080210042109e3108421800200042),(37019,0x83108421986410042100420082d),(38543,0x22310841108011084010042108220004010000),(43369,0x14020c0300c8a0110b4802b2143572c04504e50b144328cc2a46dffd416a0835108e0c4efffc61081636a4056a48a298850106d6100341948ffc04001800002e00c03),(44131,0x42ffce31084210842),(45401,0x601104228412104221080210842108421080208801),(47941,0x1a8421080b1080b10042),(49211,0x25a842108420084210861),(50227,0x108431084219c4200c420000a),(51497,0x804201c421084210842108223304a10840108421ac2e088420984210042008021084200841108021040300401004010040100400),(52259,0x108cb0084230c0210860),(53783,0x221088a1000200800),(54799,0x8c4210bff)]
private def hintRow63 : List (Nat × Nat) := [(571,0x6010040),(1333,0x20480a00814088140ffde028080501405802068200203ff48020501004016028120000a04008080020),(4127,0x680e0),(5651,0x4000040),(8191,0x42108a02804010040),(8699,0x1014010040),(10223,0xaa8421004210220),(11239,0x884210040),(12763,0x422046c10840),(15557,0x4210042109401082338140),(16319,0xe031244),(18859,0x4210960108405144200c4061c40),(21653,0x1084201c011084210840108421000110867ffc2308004),(23431,0x108422284002042ffc42),(25463,0x42108401084200400),(26479,0x40008420004000820),(26987,0xca108021084000546),(29527,0x108421084200442100421818410840),(31051,0x1a42228c42108421004010a20),(33083,0x4060c2b1080061c425022b1084210000),(34607,0x420088c1084219042054831084238042),(34861,0x4010842514601090c08840108421084210a0908802),(36131,0x4261c421084010842306a528c425004010842),(36893,0x14e108321080279c421084200802105461084010020),(37909,0x108425a4221080281c42108200082230822),(38671,0x1084210842),(39433,0x10841a0c42108a05184210865408421040110820108425b8420144230c4019402),(41719,0x103ff228040c56700a6c10864),(42227,0x1082459c821094510042),(42481,0x411082210842511001082010841008411ad62009420096410442108421084010042108e57102208842228421084210861104401084b10440108421042e0882a089c3088421bc220044200842105224b00100842108426140a73c0222802108001084000988108620286d1800050ce6000021000200002),(46037,0x8d138402820615a08f31040100022800210842109c30888c108021004200840108420080a10842008c14804500c0200802),(47053,0xd1084010042),(47561,0x85108421086c19440),(48577,0xaa591461b8aa514230900a292a008c0a90ca61ac83ffc705100f1abff190095806a23081ffc010a8ab1a800290710100b3280328c05ffcd21b00a00c01),(49339,0x4210842100e810949ffc42),(52387,0x4231c422280a),(54419,0x220c42)]
private def hintRow64 : List (Nat × Nat) := [(191,0x1004008080),(2731,0x421004010020),(5779,0x4210040),(6287,0x10040),(6541,0xa351080900600018060c601806020080),(9589,0x3ff580407ad60600421004010000),(10097,0x10ab41084210802109431044010820),(10859,0x2641004268040),(13399,0x40),(14923,0x42694a0),(16447,0x28040),(17971,0x40088c01086958042),(19241,0x108420084208c421024058868),(20257,0x103ff10a80ffc42103ff104421004010960),(21019,0x4421080210003),(21781,0x7008c427904208947108421086609401108411084220c20184429282210820088cf9c400100000150bffc275802210024088231018008040101c8109600802208840080000802008020),(22289,0x24061c23518e01920a1916019148598a030080ffca0383ff1848018012),(22543,0x42108001084210802),(26099,0x194222abff00982100003224310842),(29147,0x421082a09042104421080211000),(30671,0x10842108426204210842088401080010442),(31687,0x4233495100200088c),(33211,0x2044210402300024948000c42ffd64109450104218085),(36767,0x20a84208842008421084210842108420884010000),(37783,0x42208421098058842080401084010802),(42863,0x23100f1092a10869),(45403,0x4251c405380238040),(47689,0x3aca81004210842100420104210802),(54547,0x860086c)]
private def hintRow65 : List (Nat × Nat) := [(827,0x40),(2351,0x10040),(8447,0x60),(9463,0x4210040),(10987,0x4208842),(11749,0x580c358d485806061860019e008da0080a0),(12511,0x10842108601084210842),(14543,0x19840),(15559,0x6503402108420004218042908c0),(16067,0x108501086700840),(16321,0x421002251c4210000),(20639,0x420084251842),(23687,0x4210842109c01016a),(24449,0x1086f100c41042410842088201084010841104201084100442108220884210842108420884220040108421084048c221082012c22108281080008842088401006008962088021002200822200271014009420080200802000020080200002008020),(25973,0x10006008420084000842108420042202c42030421082a1080500842100e00242300000),(26227,0xc3090421084210842),(27497,0x2a228015048508d4703405229482222b78e40594a068c85292631b0831c881200e323d40401c3282252206000403),(27751,0x1ac4a1080210842109450a84259020),(31307,0x40328421084250c8f108021094328c00),(32323,0x4258c4210440239631080900802),(32831,0x42088421044008144108cc10802),(35879,0x42008421ad710c0423804200840),(36133,0x8b108424044210840108070b664088420888a38c421088010042404a7100231084218022108421044210865108420044208c7310842109001004208802108421044020842109a41082210822108421084100446128421084210823100221048310042110400084000000600400884208d691000519040100421002208802008025300410002000021806038c040004210800),(41467,0xffc4210842108a31084010800),(43499,0x10842108614904000883108421080210840),(45277,0x88220084268042104400484010802100046800d1084210442008021084259002008220086a00c420880210402100200182000000),(47563,0x1088a10842100421084200802008c028c04),(48833,0x4208842714d128042100421044210bff1bc4210862108420044d0084203000109c0),(49849,0x30042000ab10800108422a80410000),(54167,0x1c0040080c),(55691,0x42)]
private def hintRow66 : List (Nat × Nat) := [(4003,0x10040),(5527,0x1e0),(6289,0x4410840),(7559,0x180),(10099,0x426114078042),(10607,0x40),(13147,0x41109430800010800),(15941,0x108201000d108020082270003ffc00),(16703,0x500842118421084210020),(16957,0x3ff92d44fffff28ca7301a620d6378da30c88000060304231840300d4330020),(19751,0x22684413214010840),(22291,0x4210040108021004010842),(25339,0x4200c42104020ac0210002),(25847,0x108ab7044228c401004210842),(26101,0x23042108420082210842008421004208842380a0),(26863,0x10840100c4620405010f00460),(28387,0x42108641086b1018610143),(29149,0x421b042108061080290440108420084c),(29657,0x42534b3104421084010860100401084008040100400082b52002),(34483,0x4210802108422804210903),(36007,0x10802108a31090310848088421082218020),(36769,0x4250042108c0088a6088421082010a0510802),(38039,0xc442184421082a1098310842108401004010402ffc42),(39563,0x4210840108e010842109a91010a10840),(42611,0x424a840108420308f),(43627,0x291c010860108421084210842),(45659,0x2d108422ada210842108400200310840),(50231,0x108421080a1080310800),(53279,0x5c042108420082200102)]
private def hintRow67 : List (Nat × Nat) := [(67,0x180e010060),(2099,0x1004010040),(3623,0x10040),(4639,0x421004010040),(5147,0xc4010080100401018010160),(5909,0x0),(6163,0x10040),(7687,0x405b980),(9719,0x10040),(10481,0x69842009601804010042),(11243,0x8c421004210840),(13529,0x42105c000042),(15307,0x411080710842),(16831,0x38040),(18101,0x2200842108221044310841108650880e0060d109c3088421002262c42088022bc4210824108021002c100401082200042088220802008020080200002008020),(21911,0x421080c690423c0a110842ffc421004280c01),(25213,0x8221084260140100010080e3000210842108401a84210008088400084010403100000000000000),(28261,0x42108427182009042109411084210840008023804210802),(29023,0x4210842108421082210860),(29531,0x421084210842108654b9660004210104),(31309,0x821058838c20ffc83108651084438440),(32579,0x7aca4108021084210548004c3),(36643,0x250c421084210842108426124a1082004803),(37913,0x901a8242040a8bbff094605016359a03418ea245e3090a35100a4c48a73c070b0643302b58ce31abff448003108040c80a0d4001c7060d44a8c05),(38167,0x690421b442108423284210040),(44263,0x104420880210006),(44771,0x1a9233a4a40a800),(47819,0x28190108420346e1084210842),(50359,0xa310842180421080209060),(50867,0x10832a94221082c32842),(52391,0xa04212802),(53153,0x4232402108016a8400888c10842088226042222c42ffca71054310442108410040100401),(53407,0x40008424ac420186f),(54169,0x2ffd82108401056300800),(55439,0x801)]
private def hintRow68 : List (Nat × Nat) := [(4259,0x100a01004010040),(5783,0x194401004000040),(8831,0x163108400894010000),(10609,0x1ac80103ff),(14419,0x84158000),(16451,0xcc108401004008042),(17467,0x100411084200842),(21023,0x1808b6a442108e0),(22039,0x10842188429a0420044058c4210842),(22801,0x1000301188),(23563,0x42108421ac4210442ffc42510e510064),(24071,0x4220040580c010840),(24833,0x842008021084200804008e30080208042108421000269d681000d00802ffc00594000000000000),(25087,0x4210883108421a3ff008422004110820),(27373,0x7030c2affd2f300250814d184aeffced50d0a200cb2846b5809182e092980449c0e58160024600288b3014120c055a0808000e5814000060),(28643,0x1c300802108c930c601084210802),(31183,0x2180421084120c2208bff),(32707,0xffc403386441840),(34231,0x10842104401984210842108021b031),(34739,0x42010421b4812a565300401b4421044210842100401a44200442),(35501,0x100421084010042109c5381e010920),(36263,0x100830044261022228421a88d1000a108421084210042),(38803,0xa320c4210864108221044210040),(41851,0x22842104011084210842109e0),(42359,0x100422984210bff00022008c1),(42613,0x421084211d05108221088910946108c010440008421096500840100401080010800),(47947,0x10840108422a84200c42108421090a),(48709,0x123108023a4421b442ffcee1046502002),(50233,0x8421084210802),(51503,0x4212ccc0000affc01)]
private def hintRow69 : List (Nat × Nat) := [(1847,0x4010160),(3371,0x4008040),(5149,0x10820),(7181,0x21094010042100410016010040),(9467,0x108221084010140),(12007,0x5804208160),(23437,0x19c20080020bc4210022108421084220c220804229c420048128024108278a042108421084201620108430084208842138420804228c600a42210822088422904010042088021090a0908a1082610025190220202208822100200802008020080200802008020),(28771,0x108426292010060),(29279,0x4008421084210842537ff100ea6124010802108426004210042108421084288c40108401088580042020421084222c4210803028021086a02c022b84210880108401080a108421084210842108685104210042008eb00802ffc421080d2444018042108425944210082108400084210803108431084210840108420104210042194030080210949108021084210840008421004000862009e210842428420084218a031080b10860100421084200842109756804200842008021084210842100051086000842008421084228c4210bff009f400802101401904210842008020104010887500024804000802009a01080210802034801084210802101070088524442108421084200842108e81084210842108400280219c02220850288a10842600af508020088300bff0080200842008421084210042108425900258c42ffc0c60140108090280210802008420098e10840009481006a10802109201084200c421086410042108400080220c0243c021080259c0400842108420084000c421084210868008421956000c6c1086a52442108421080d00c42108420086b58c4200842108600084210980508421081000842108021084250c025809110042008021000e1088a10002008021088c2a44210802009631090c1b0421080300842108421004310842088026004203442108023adc750002008ef1080200842108421084310042108a310840108ac100020104270842108421080400814030650084010842109800084210842108402ad0a108a20084210040108021b802028420144210802600021000200c6a00a2590c42108421090a108421086b5004210842ffc42108421080210042108030080a48c4280c021084218042008402b44210842100401006b101601084200842008021804210842109481b402280421000200842108401080311402108401084020040108021000c50c421084010002180400086000840108400084019c400080400802010401804010940108421000210040014021024700802109800080a008420084210802109e31080400842108020080d10802008421080200842610021800200840009600284200bff100070114300802009800084210010100031084202c03580400140204004680030084250060008400501300c02280041800b100020216000840008400284020180180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),(30803,0x12affc6b00e2410842194a40084230842),(32327,0x818439042008422916310840),(32581,0x124285676186c09da631148083ff28c8c0b0e6028ce591e64802e28068ffc0050ca061945307ff0196808060),(33343,0x4210842108e4108421080a43c42088020082210842),(33851,0x422a8423996310842),(36899,0x3ff0880bffc410084219402108425104210842),(39439,0x10813108021084259042),(42487,0x4210040008241084210842),(44519,0x2a8421084200842108411004270003),(46297,0x42108ea108201084210840234021940310042),(47059,0x8021084210483),(48329,0x16440c0b035a501bffa91444116628cec1a823223ff9ad411acee198941918058d442b524181a920c112a02b005012492d0286722c240a8c30280e48ca8214e302904),(51377,0x4210842108421044210802109cf1081002c42),(51631,0x10842),(54679,0x21080200802)]
private def hintRow70 : List (Nat × Nat) := [(3499,0x1004200040),(4007,0x41108401000008000),(4769,0x10842),(5531,0x2300000),(6547,0x40),(10103,0x1004210820),(11119,0x108011802010040),(13151,0x4210800ffc42),(15437,0x42410220a020108403004010040108c5),(20771,0x4010822),(21787,0x298260a44260042),(23311,0x108ca69002089e069460),(23819,0x4210840100ea109eb6804250040),(24581,0x42109c7100401084258c4210842ffc021004238400),(25343,0xfffff1014769066500401084219c4010041),(27883,0x108401aca410842109600084210840),(30931,0x42108201084210802108421004239042100421084210001),(33217,0x42140021c4031ac4010984108421094400840),(34487,0x108041084200800),(36011,0x108021044410042109a31088010bff),(40583,0x10c401094310804108421044210802101a610008),(42869,0x1004010860108411098319c4210800),(44393,0x4210842ffc40108420084200c83),(44647,0x4210822108420084b10842),(46171,0x421084108cac),(46679,0x1088a108401086010865),(48203,0x108011001500841008425196d008027d54f58144108427b402108420084010807108420884259002104020082210802ffc4210442008c0108e4104420084200801108421080210801108021004210920008041080210840004401000a22c4010a6000802044411084259842008421088b10842518023ac421094010820ffc82010eb10004100023804250041108e01080200802101610040210822108423098020042005800080102980008420080c0280200000000000000000000),(48457,0x4210422108425184210842109270086c108421004210422),(49727,0x10842109e409886108020084010440),(49981,0x108021084200c40),(52267,0x22008ca),(53029,0x84200802100421804210842108070084210842108021080300042),(53791,0x800)]
private def hintRow71 : List (Nat × Nat) := [(71,0x1004000000),(1087,0x100200004010040),(1849,0x1601002010040),(3119,0x0),(4643,0x400804010000),(4897,0x401014058000701a010060),(5659,0x14020040),(7691,0x1c010840181e0),(8453,0x280200c018067a01c31004050120),(8707,0x50c00),(10739,0x42800),(12263,0x11086010040),(14041,0x1108401080200800),(17089,0x243069108421082210842108422084220c420ac2210840108420804210840108280802250042228201002208822100221004060020080200802000020080200802008020),(17851,0x10842680001004248d40),(20899,0x601088070040),(21407,0x10840108421080210960),(25217,0x421004b380401004210842),(25471,0x421ac426902010840618421004200480),(28519,0x18064108420084268042108401086b004a91080210842580cd100421b44202442004651082200840024420044010802080031000203c431806928c20000000000000000),(29027,0x42108011092401160),(31567,0xa07108421004210882194425844000802),(33091,0x6a3386a1106b08822),(33599,0x423b8290084208044),(37663,0x1b440100a4108222044110842),(40457,0x4248420108425044210bff104201082261041008422b0420884280c4259c2510842590421004200923108423882220fff628201084208842108420104210864104421084204042108421082b10842108ec108420814e08022109401084202c42008020284228c401004270c421084410042100401000000c42100051000200c04688421004000000),(41473,0x2a108421004210943108412284210822481a4100423804260002),(42743,0xa8021084010802),(43759,0x60108421084210823),(44267,0x26108420084210842108421080242801),(44521,0x1008c6844258d441084210907108421080210802),(46807,0x8425a4421082210860),(48077,0x10ca1080402484210864ffca410002),(50363,0x423802200842108421080212925108cb10840),(52141,0x221086c1084209442081a90882210820095a518042740421084103de41098330c410084250801108a410442104411084110bff00842030091840100401),(52903,0x10842108020080c),(53411,0x108831084200800)]
private def hintRow72 : List (Nat × Nat) := [(199,0x40),(961,0x280c04000018080501a0),(1723,0x2010020),(4009,0x40),(5279,0x40),(6803,0x10940),(9343,0x1044050160),(9851,0x40580c0),(12391,0x421044210042),(12899,0x1c51804210842),(13661,0x25984210840100020080158000),(14423,0x4208042),(15439,0x204421084010842),(16963,0x6210842108421084202442),(17471,0x42109c4),(19757,0x200086a0088a108411098110887180eb00825108010082019042104421002210040108401084208842080402804008822088220882208020080200802008020),(20011,0xa37004010800),(23059,0x4210807),(23567,0x108400104000002),(25853,0x92108421b44200842),(26107,0x1096a1006410803),(27631,0x10002424021004079440),(29663,0x108421094f),(31441,0x200884010bff1b4221042210022190420ac426a82008c423bc28080420904210822ffc2460c41284421084210842088421084210822108421084210041986a3121005b1c40002230042088220884208c4208bff080ae2002710822108221084220c2232822088e010800100a060080),(31949,0x4344200442510ca008421084200042008221000010bff100ab10040),(32203,0x4219c421080610940),(34997,0xca1080310bff02a641084200085108400104010800),(35251,0x4210905ffc02),(35759,0x78c4210842108021080200842),(36521,0x10442a24420b04211c42108411084108fff500421084210842108421012d10a67),(38299,0x1481840a108a4108ccffd4608c0200960),(42617,0x104009440084210842008220040240c401084010802100091092600822228a0190a01084200ca808960108020084200c420080210803801600084210805),(47951,0x108e32ac6402c42610101900b),(49729,0x4210802108e45a404108ea),(51253,0x421084200842),(51761,0x420094410842000041080001042),(54809,0x2282210840108420302210842100a7108411084200801)]
private def hintRow73 : List (Nat × Nat) := [(4391,0xa0),(5407,0x120180c0),(6169,0x1c4180e05000008060200c01800080180201400006000000),(8201,0x40680401080010040),(8963,0x80),(10487,0x4208042),(10741,0x4421ac421b84008840103ff0802008000),(11503,0x214406890310040),(12011,0x10163),(14551,0x225006008a24),(17599,0x44210040100a0),(21409,0x5844210840108ae10842108021004220c4231180),(22171,0x108425a8421004071c40),(22679,0x10bff10842108422004210822),(24203,0x420884210bff109625204210802),(25219,0x421094210842089a0),(29791,0x3014a4182646196821cc51b7ff5846a1924d32c2bffe2150c30fffff5954340c8d5000002c807006bffc29ffd60204a3ffce0200034800b62c00),(32839,0x42108221084210802),(33347,0x41520421804232c42839c100140),(34109,0x890751c42008421084210442089e410820108c11082210842100220b5600904220c421084200c2263429104421094848e231088108065204850884208842108021084208c4210801108421084200c2200841305401086010aac6904010842a30022024019022090401004250042088601084258c8010002100421004010000),(34871,0x1096a1004210802384421084203842104203144010842),(36649,0x890421084110940108425a042088025904208002),(38173,0x1090b1002210842108421040110042108401084210840010041084010002),(38681,0x1086e1004210841104420094028e4612c6b1084210146102a1108421bc0210000),(39443,0x1086b00840ffc4000802108031084210042),(40459,0x40428421084210840109651082209002),(41983,0x421084210881108421080608042),(42491,0x10842108681080310842108221084210042),(48079,0x2238002108420884202440),(49603,0x42108421ac4220e2322822),(50111,0x8421084210802108421092010801),(51889,0x50c42004867800210042105a6088420884223001),(52397,0x1080c124001080a1084208842),(53413,0x700a302bff000ea6b8ac60c9540d630100a20c050000f00cae0406f01000)]
private def hintRow74 : List (Nat × Nat) := [(1471,0x1006000040),(1979,0x1004010180),(6043,0x180),(6551,0x42007ff10040),(7313,0x108421bd855802010040),(9091,0x1098010040),(9853,0x10042),(11377,0x12c5054700cca48080a0283200006006020080000c0),(12647,0x109644804258000),(15187,0x401084258c401084010085),(18743,0x10864108421004200c07),(19759,0x1084219c4208006),(21283,0x42108401082258042),(22553,0x108011b0421086a100422982201c421080310001108e5389a238c40028020080200800),(22807,0x108e31084269ca310442),(25093,0x42109461008929c42108421082232840108421084230c220044210842089a400842108401004110401109c408840108400884010800088421084210820108401002408c223c80310828089aa01840088301800010042088220804009402500220b0200802008020080200802008020),(26617,0x4222c06109401090e0284280042108421000008842),(28141,0x23e24108421084228080),(29411,0x9310822030031804210bff00944),(30427,0x4210442010401084210949103ff10000),(33221,0x100421084219842108408942010840),(35507,0x5a0421096410bff1084210802),(36523,0x108ab10842108421044059442088426bc409c860),(38047,0x804248c42240421084210802),(41603,0x109441d0401004010842108422004210040),(41857,0x20042008421084a68c42ffc0210842108021080219402018421144200c411006b2482200c4232842008440094630c42108e8005200084200840004422142200842),(44651,0x821084200842380421b042108400080a),(45667,0xce008424b8421056300042),(47699,0x1004210842108421080e),(47953,0x1802100421084010842108ab10440),(49223,0x422ac4200002),(51509,0x10021084210842194421084210842088421082000800)]
private def hintRow75 : List (Nat × Nat) := [(1091,0x40),(2869,0x60),(3631,0x140),(4139,0x1e0080800804010140),(4393,0x2210020),(6679,0x0),(11251,0x421084210842),(12521,0x10801080411084219002108411084210800),(15823,0x42101c01094070002),(19379,0x1080a19042088c0),(20903,0x10842108040892420d4010840),(24967,0x2108427144010923a0140109a7),(30047,0x4248c4210840100401044110944),(31063,0x40108421080220c22),(32587,0x12310820108421082d58c42108421084008002),(34873,0x2abff1092b10442108401084210842108420884200948108220800022c4268002),(37159,0x42108420184248042),(38429,0x26310842504420080a1080228842108416a0421044208040),(39191,0x42088425144210842229441094410bff10220),(42239,0x84260c421084251ce1108421084210802ffc20),(46811,0x50c421044210402),(50621,0x10842108421044208c8b008421004208802),(51383,0x42108421084210842),(53923,0x4210842ffc4202823)]
private def hintRow76 : List (Nat × Nat) := [(3251,0x10080),(5029,0x40100009804000020),(5791,0x4210040),(6299,0x210000),(7061,0x811084210822100220002008020),(7823,0x108205000010020),(8839,0x206004010820),(11887,0x38000103ff),(13157,0x1084200820108421a40058040),(13411,0x1084088040),(15443,0x842108a850040),(16967,0x10822100422b00210842008421004200ea01004200842024cb0084200a40008020000000000),(19507,0x108021084010842),(20777,0x10042108e1304421000210060),(21031,0x421080210000008421016002440),(23063,0x2108421084210bff1084200822088c0),(25603,0x1080219042108021004278040),(26111,0xc4108421004219422104401004210842),(27127,0xa8461040151442109415104238042),(27889,0x714421086d4800101c00),(29413,0x401080a1084210874034425004259c40008602844218040181a300802),(31699,0xffc4289420088421082210809),(33223,0x108420080258042108002008100840),(34747,0xc4210842791805106010842108420098220c4010842),(36271,0xb108421090d100021080219c02109860084210042028026a08650c022800210842ffc02108021000310842109e300bff0084200842008021084210042034020080260c42008420080288c421080210840108021a8eb180021080f1004200dc41084200840108420084010842109862a804033ff10802500420104210802008421084258042108600080600864230c468042108420080b1096000842028e2228060096410842108022284210802108641086010842100426140220c641b442109860146a02c02298421084b1088a10842ffc020084200842100420208038c4010842108421084200c4200c42109480084220c421a84210872108423a8e01084200802014421084200842280421080f1080200840108420086270c0a0080220002108421000200842108a800c420084240c4210842108402a8423d002108b0108421080700842008aa1080750c83108421096310042108421084201442308421944012980108021004200802520a00084200840109633a0401080210842ffc4222842500421088210842008e410942ffc4200c4210842ffc021084010842008421086d1080210042008420084278fff1080e1084210842014400084229c4000c420080b10842108421088c0084030003101407100b008422084210842108106004210042108421086b1080210042108a010842108421080f100420084210bff1804210842008401084210802008421a8021080370c0f10842009481b46c1004221880518421084200805108421080210840108aa00842108421084210802008060096000c4200844108403ac4231064100421084200c4010842108020284279c021084210842008420304200842008421808c108424008000802108401004200842100421080310802010421084200842108d378c422c8021080310802108e41004200802108421a842108641804200802108031000210a601016000842020471004260c42008421000a20c0210842008c510842108421086b0086410842ffc0200c4210042234e05900201042108421084210983600421080200a04ffc4250c0210807108031000228004008421084200802103ff10842009601000a108e310802108425000200940028406104220c4220c670084affc0b108021000c00d0010842108421096000840108ad00c401080210842228421090b2084210842008021084201002108421088d1084000bff3b40210804100020085003442108423a80202c42008606184210842580021000200868108024284220842008cf00840618aa108021001210980100044004210042108423004000ca010225028420084200bff10842100422000210883100e2200421084051c42180421080210842100421084210842100401080260042108021004201460ffcd11088010040108420080288002100400086000802008680084201c4200c42009c0108401804003040100401080822c4210263034061080200980108421804000883100401096040042014030096070d681084200842016000080201c0303002ffc021084200c020286dffc425800200c0210804010421086d1a9405804210802109601000210840100021080b00802180020080300da010040108421080300c020000000000000000000000000000000000000000000000000000000),(36779,0x108421084199042ffc001804220c03),(38303,0x108425048102d844acea1080000842),(39827,0xda128c401084510842),(41351,0x4210842108420088a00802),(42113,0x109a010842088423040208a6559c401044200822208422042908822088421084210842108400d04210541088221084251020008801080210822080420888a10820190021882b1c4e410802108ec08c4208842108421080210801088421084110c4210802100421080a105e210842108401084210961008421000218040030401000510000100801080200811),(43891,0xe51086e10802510421b0425804260842108020184100440),(48463,0x2a6044210042108021084210803),(50749,0x42100420884200802108600084010bff3100200842080023980110803004410140200d6000000),(51511,0x8841010420084202842),(52781,0x110842108421080c0080500842),(53797,0x2270441109c31084010842108220804208861105631004252000008411044210441008020040100401),(54559,0x210a67)]
private def hintRow77 : List (Nat × Nat) := [(331,0x4068040),(839,0x401018010060),(4903,0x4110040),(6427,0x10840),(7697,0x42680421084210040),(7951,0x2220c22),(11761,0x1000210944983ff69000),(14809,0x108401080848040),(20143,0x421084210842108e310842),(27763,0x1e379c0322842500a041400),(29287,0x2008221084210040a9442),(30049,0x4240c021089128fff),(31319,0x1022c4231022108422300b004045904210bff100b05902210040),(32843,0x1891084220c421084010842100a11084028060),(33097,0x94220b4011084250842108e3108220800410822004421004210842104411084010840108601084220c6a1ac421084effc220540110803104425184210842204422b42210042108422304002c4020c880a842198670a44208042ffc42108650944218022088a7109400884010bff08820100001080200002100c0200400084210000),(34367,0x20109a6104221084210842088020084010802),(37669,0x108420100a109630044290183109a300c42),(38431,0x147108421000010022),(40717,0x83008041080200841a1402808201084200944100011082210807ffc4081042108020044200994580421004210802108420084210002100420084a1084200840108020084200809100070084220000),(41479,0x8c4210842108020084210946108421a842),(43003,0x401082e108421086f),(46051,0x8710842108eb108421090402840),(46559,0x4120c4250042108423244250c0302bff),(47321,0x421044210842108423c4020086c10842),(50623,0x235046530c61284a31ac6121464180250812500c8e5006922464510230b029228af8046c0806122c2433e2408d4b40141248d01842368c2a605200802a2b02518001485a4ffc6030c2020fff0040508001519634047508d400ac6a58546023ff183ff0ad0004bff60c8920fff184ca2906140563500b51902328cca5208cffcca0986a419c02918020d41181450116003c8350c860ad414b40b0a51259424090a1080c4fffffffd49080c17908328540214817980d2a00325024200af1902422ca3220a108c86184091802408c200a8815a4610a00108c615118340401ffc0b5054455000204122ad6041003199a8000a800c61204aa405631940a499441846d681838cd40030ca59001ffc88ffea12040b5800300c0102da41ac121948cffcc55024451120185836a1a1284001840641481514752040570c0531225913ff180015988322c6188c0a2010e003ff2040a48d2102864590c552dc5010a3298a11b40a195e00010101061307ff238612d40b1800b00d410454c00ccb01801ffc0a0140520c0c18403680611bc8a004030100a030810280102c011aca102c12185c3038050200b000810380b0100b8840a01008684034040a704012040402803200c102d410300101401004010040100401004010040100401004010040100400004010040100401000010040100400004010040000001004010040100401004010040100401004010040100401004010040100400004000040100401),(51131,0x10802108422982200880),(52147,0x33c021084200480)]
private def hintRow78 : List (Nat × Nat) := [(713,0x0),(967,0x18040100400004010000),(4523,0x28ca0),(6047,0x4010040),(10111,0xe0),(10873,0x429804210040),(11381,0x1088010842108025986d),(12143,0x42300e008842),(13159,0x40),(14429,0x42100421082210100),(14683,0x10880),(16969,0xa20108421084240c421800110842),(19763,0x100405016378040),(22303,0x10088a10842),(22811,0x4210042a202008000),(23827,0x10842109641a5631084230040),(24589,0x1084210842100201084210002),(30431,0x42108427a0e1428420084208800),(32209,0x148185c3192286062320020ffe080b0604292548c8dffd600ad612b4b041c6b3ada55a644285464810030007524e440d8530001ffd2e73546411430814309c00199701a3ff59420),(32971,0x4210842108421086a1094341c4032840),(33479,0x421088b50002),(36527,0x71c428844260c6a00441),(40591,0x10842108420a44210886108422804000802),(46433,0x421084010842108421084210842108401090e10840),(46687,0x4210840108ca1088d10801),(47449,0xe31082a090411084210804204421080110842108a308842005ed10042108421a8410084258c421082510041088421084208802014420086121842108412b8421380510800304420004210806184015104212c4210842009d5104021040110403008021040500440104428044110404008420080000000),(51767,0x1010086a),(52783,0x108421080208002),(54053,0x8c42008ea)]
private def hintRow79 : List (Nat × Nat) := [(79,0x401002010040),(587,0x10040),(1349,0x40),(2111,0x1004010020),(4651,0x807000000260),(5921,0x681824808fff68ca4200c0001c00802060140),(7699,0x1906010040),(14303,0x16610842),(15319,0x42288221004208000),(16843,0x840),(17351,0x162),(18113,0x108734044010842100201082000163),(18367,0x401080028041),(19891,0x42109e858c42108e400042),(20399,0x108221084110840),(20653,0x14000c021094850c0100901100425804200402),(22177,0x1084200c72108420884059040),(23447,0x1084268ca20004010862194a010802),(24209,0x1084210840525e710042100405304010840100c0),(24971,0x1084210fff108421090e),(26749,0x4113c41108421080110842108421080211c42108420a84200822080441084218442108221084208040108203b042109401082228020228220882558c4210040108a01092e08040108220882000024090400b42000020),(28019,0x6b1046504440108406a040789836a802),(29797,0x504421084110040),(30559,0x8d108411a4405144210960),(32083,0x108422a842438411080110842),(35131,0x10442108400804200841108400080210842108420080258842108ec00807028a0100421090a02c42088021084201442100051088f01bff10842108427980d00842108421080201c0e728424b3ff1080293c420904222420710420244510841008021084200802108400080bffced008201082299440108021080a008422304010880108401080dffc4210442610801000c1004010801280406000200805),(39449,0x100420084010802124420084210842),(39703,0x1080210841ffc411040510802),(41227,0x10910841088820884220002),(41989,0x1084210842108441080210802),(42751,0x2200842ffd232a40310842),(46307,0x21004210926),(48847,0x2ac421080210800),(50117,0x22088421094410520108221084261042108421084208042108420106101040108421006b1808300842109490280d0084100042104eb1090b1104201041109412040300801104410040100401),(53419,0x421080702c10),(53927,0x108401080300802)]
private def hintRow80 : List (Nat × Nat) := [(1223,0x1a0),(2239,0x4050040),(4271,0x140),(6049,0x10840500421002008020),(6557,0xa81811020020140500c0),(9859,0x2182710900),(11129,0x5a5c06040a4816688d8b1808858d6538fff70141ffc61080200808018140180a0501e4),(11383,0x2080020),(12907,0x10840),(14431,0x288a40004210040),(14939,0x421082000c421006610842),(17987,0x22108401084250c4210400),(21797,0x10442109c340842108421014210042),(22051,0x60c42108020804210842),(24083,0x22755631804210806108e41000100840),(29417,0x421044208042100400884210841104a410422104421084c1086a1084200874108410880e08041030011096020c02104b01048012842108220802258042108220882208c22180021096310822100020940010040108220884200c4210023580421ad450800c100400804008024089840942200802),(29671,0x421b442108423104210963),(32719,0x1084120840008428a44210802),(34751,0x800407029ca0218388c04490801a864010044018020d675052a410805006000c2008dc138c6b019675246401204204eb02583ffc042000850c0101a6c7194720c8a493ff00c8b5102720ce8400c4903ff5a7ff5800bffc043a8cb03fff1a18400d401a80122d8a4ac0b1a06850fff19c6f2000bffc0630cc06040c08c013900d1d0011986140c0150c8100c0360d8953c7119a24ffd4000ce83bd40ffc89191a4ffdc36108ba9dc00afff690cf301e030c6708c0b181a000d8301c6650fff198045018042c03ffc603306affc0150c23005c800d480046b0c064180c9ffc0338d673c88d010cc48fff7040a910c40280bffc0a02d40010c05182022c6d1906e010809008c181a901fff5800f004e0392a06902cffd44090e41902050003181844c1401b80408d80011645800301164428065a5432046061ce3201433a1a4301600186a0450b300046108a3ac0400fff180ccffc230280a0286400c076b1ab0208019fff018c418486501002342020c0c0062300cc8500096808119c0301d43029c9180662400309da30194422d0a20d83191633816323060005400402b02c01400c7180138810b0114402004019811800400c0e590612016122e00ffc0b00c2a40089180231998080c60220068810a1900603180600110100a1c1400056402c01501c050d6001d4100404413ff00e6002941ffc034000108001500c00800a1800358180181400456001c6070140034030800800c00000000000000000000000000000000),(37799,0x421084010867),(39323,0x41088421084200842108421016400042),(39577,0x421084220c020084210842104429904060c401080243842108420516330c4200840088420080210020108411092000811693ff0086a1a8401084008841108061080b108420312000900ffc02),(40847,0x8a0710865008422048300041),(41101,0x201086a100a01086530c011082210423109631084210822088a31098310842108421084200c22088a10b40210869008221082500822108421088a50c421046410041280c309c42108031084200842103ff0082210842088421084210bff108227b042108601086a104421004228c4238c0200842185831044210842108a010804108cd1080010800),(41863,0x4608842108e300c42),(48721,0x108421086410842008403004132842104422ac0050c00),(49229,0xb00842108411004208822040021084200c6e1086b910420880410002008402004210000),(49991,0x4210803080421082a2b00c),(54563,0x84210802),(55579,0x80c)]
private def hintRow81 : List (Nat × Nat) := [(5923,0x42),(8717,0x22005430048138c20610401082008020),(8971,0x42101a0),(9479,0x1816310000),(11003,0x1084010940),(12527,0x200bff0804232600),(14051,0x4210842),(17099,0x4421044268c422800210842),(18877,0x201042108420084210aa7697ff200422004210842),(20147,0x42109401088a109631004068402),(20401,0x104421084010963108816a42010802100c1088a3ffc4210422008651084210107108401082218042190230880c08840100220804208c23089c009c2200c400802210024080205802008020080000802000000),(21163,0x1084210140),(23449,0x42108aa1094110086),(25481,0x108041044210842a0c4010842108401084251c02),(27259,0x421084210c420014908000),(27767,0x42109836044270c4209c20),(28529,0x8c291080a70c42098201084260ccb1084008841088421082000842),(30307,0x10404108421086410042),(33101,0x42109c410842108401044258400180201080210942),(33863,0x10853108421084210840104427b442000af00002),(39197,0x221084210841ffc427182020c8b00802008421096310802108420880c00c05634021088013442108424045001041100421084222cac1008600842108021098100842109c5008020080118040),(39451,0x21080200842108421088310800),(40721,0x411080affc4252d8722842034021004210842008420084222c4200442000421082210934104420098050000),(42499,0x108421080210802088220087200940),(44531,0x30ca41904012820109cb100421084200002),(47833,0x642908c4014451560ffd6719141238d51a0072cc346846b3a0cd034e429ce802c8a0a0ac0208c204ce199450340b),(49103,0x4202042088421084251442),(50119,0x8842109001080202802),(50627,0x8f1084210841008421304210842),(53929,0x21080204802),(55453,0x4238041)]
private def hintRow82 : List (Nat × Nat) := [(463,0x28000),(971,0x40),(1987,0x8040),(3511,0x40),(4019,0x10000),(9353,0x108401814038040),(11131,0x4210940),(13163,0x64109801084100080),(14941,0x1084218442100271000000860),(19259,0x4210840180421084210842),(21799,0x10840108420804228184108600884250003),(22307,0x1004010022580422144219400),(23831,0x42008421084240042108401084210840),(24847,0x1888a1954170d435104221c42ffc421084210800),(26371,0x42108d01084010842),(26879,0x4210842),(27133,0x2852d841084010bff4b0801082a10042ffc42109a5514801009300801),(27641,0x7158a10842),(28403,0x8a1044210840701601084219442),(29927,0x108421082a1084000042),(32467,0x2054410bff0884210842108421000210404),(34499,0x10829108021006a0884010881),(34753,0x10842008ca1042208801108e11084210bff108b310a6a08840108021084010820490a1108c41084102864088221046a108420080208842108420082210801108424c0421080324c241094400c60ab4c3108421088010842ffc4210802510a40882298022108401000010822400428004210802001670084200000),(37039,0x4110842200221084260c42108421080758080),(37547,0x421006410042428421084110802),(37801,0x98c4210842108420884210842),(40087,0x1084010842109c029000),(41611,0x904210842108640040203041),(45167,0x71c272ad602a8e9694030280c4b0ac029c0a154008c011ac0c185eb183ff1a9a501547180af329202b4cfffc605212758c614346c2bda7005c0601142ac0b000ec19405480616846a2a8610246affc67341281a80a305a7030cb4040b00da100066185031b420280ec1946c0040000c03183ff02003),(46183,0x3ff1084204c4619c4219041),(46691,0x10842180421084200402),(48469,0x1004010842108220080cffc02008421940100c41ffca310006100621004210842008421082251440320426000200800),(49739,0x1014710842108e1108420044210003),(51263,0x1084210802),(54311,0x88421b80b00802)]
private def hintRow83 : List (Nat × Nat) := [(83,0x14008040),(1607,0x10040),(7703,0x1084200842),(8719,0x421084240080100c0),(9227,0x421810000020),(9481,0x42109e0),(10243,0x4110a03ffc0058020190402806010840),(13291,0x42101401044210060),(13799,0x4210800),(16339,0x10842001401084210842),(18371,0xc110842109c0),(19387,0x42088803a88a),(21419,0x9c42108421084201802),(22943,0x5098a10840),(24721,0xe000842104005216308042408424004000842),(26753,0x83531e521a2560c681d48a514a12c02342bff186672186458d4329c202b16069c850b8cc41160595470002800d27502a31806528000),(32849,0x4210842100421b44252040),(35389,0x59c4010842108c4290421084210988008221080210842108421080210822),(36151,0x91c4220d67108401080058440),(37421,0xac60ca4108221086b108aa108221084008042180222884110842108a0190201046b22842108420886228022428421004210802109c3108420880d200427284210842088421088d108c3089211084110820088011084223c021086510841038424004208802108ea100021084210842100c0108421004210160248401084220042100030080200000),(38183,0x108401004260c421082210442008220080210840),(39199,0x1000250842080221884210888008421092f),(41231,0x1084210040108420900210920),(44279,0x2202672c41008421a80d088451012410869),(46819,0x42108041080201042108020046a),(48089,0x6a108911081102c42108420082b1080223c425bca009c8300c4210842100400082000441008400080500000),(51899,0x842108421084210802)]
private def hintRow84 : List (Nat × Nat) := [(211,0x4018040),(719,0x1806078040),(2243,0x40),(3259,0x40),(3767,0x583ff003ff10040),(4783,0x842),(9101,0xffc4210800),(10117,0x42),(12911,0x14310940108271014410900),(15451,0x22),(15959,0x42108221044210800),(16213,0xa3220e340065239438148071dc850e0088140491400120660d8320c6869140),(16721,0x8b105610882261842100410882010822004421012303c0a10840100401014508c8d108001082200020080200802008020),(17483,0x42028ab108c410042),(20023,0x108421084210000),(21293,0x221084061867),(23071,0x70c42ffda0),(26119,0x108831084210842),(26627,0x108420084222c0b31c4200402),(28151,0xffc42108406840b108021004210040),(29167,0x42108421a98610aa01084210801),(31453,0x42100421004003042108421004208c42),(31961,0xc00cab68c0a22d415358362fff524605800a584201b0a3195e74146738226690eb6066050dc15914058ca6181e050caaffc06684095008020006),(33739,0x8751084229040ffc4210840),(35771,0x1046c3900210842a004050c40),(36787,0x1088a1b4c410842ffc60080401001360000),(38057,0x1109601804200462008413100200842080e300c02088421084010842108421004219042a04423d04210842011c003842008411004221c01108421054310802108020086410002),(40343,0x1084210bff10802598400884091042),(42629,0x116221084200bff1084258042109831094510842108421098970040),(43391,0xaa3abff10903009ae108421084200c4210040100c0),(44153,0x1084210842108401a04359c4210bff108428012f088420084210802),(46439,0x8420444250c42009e95808b108425800a10802),(47963,0x1088020c4210822),(50503,0x3002210802108200a803),(51773,0x10820088221084210842008401044210841108426b042184801000232882008005000200842108021844100c410084110441004010040100400),(52027,0x40108421084202402),(53297,0x2304210402104401080210c8b0080710801),(53551,0x23344310800),(54059,0x4110883108060080b10801)]
private def hintRow85 : List (Nat × Nat) := [(2371,0x18010040),(2879,0x10140),(5419,0x10820),(5927,0x78c40),(8213,0x380402818158040108401004010020),(8467,0x40),(10499,0x140),(13547,0x18469083444a4025601980329d8d23163730605114002866200a001d44418a42c0832900c1a0683ad801a0a0201632a40b710a352150214041aca47908500c8702864224090350d00d490408b02945313ff00fff7816000d4301003494c51ac1550004580832294428cc0180643a00402fff180061a40701060190e83a805700ec40cc019d2081104804a0503ff045485014098d46ffda301fff244e002003511642006c50005580080108748143200b200d45ffc032a80404403218685146b28c9558fff194060348b013ff2a480010af5000a231ca181a06108000c0e1a80c1906b23e49017ff0106c1bc6003dc0698644a225300c0ffc0a3ac6072065011405100b0180749404580a36012affc602a464ffc685b88300fff39900790c3ffcaaffde3010e0310031a403218e520d60928e0590f06006c4000400d60928662280f02c03018030108d2000e503ff42dc001060592045c008683ff00c0c7248700d0b180040106a68086595c01ac6a58c05218041b16720003014030316058c8550c640108a50c041800f20e0950d00611a3230052812a20c8d010d0203ff018673abff5818631480ffc0a5814300fffffd6a6000450d8340004280806800f1bc091800a02d6618080198e01808a623ff18060027ff029801b808501c36100b68c6a03c0b5800303160ffc03780072a80e2300700d805140550240400642ac8800c6800c80203ff0140900cc00240d181c0014a0180602000f0100701000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000802008020),(14563,0x10042108a0),(15833,0x108421084210840),(16087,0x84218041108421084010040),(18119,0x50041108801084010842),(18373,0x421bc40228cb2006500812008c8100a3008421004000000),(18881,0x104020884110042),(21421,0x288158920d44381a60010affd66200c5a8d6059000080805008050001),(22691,0x421081410442),(23453,0x10842108a308040108a0100421082010442105a10090f),(28279,0x420282210842320e010042),(29803,0x108422004220c4210820),(31327,0x100810888600842108400904218800),(33359,0x4020042100231044210822100421004250000),(34883,0x205004210802),(35899,0x880210842088671084240001),(37423,0x401084210c4010042108421084182800),(40217,0x10442108600042310801),(40471,0x108411086e0082409840),(44027,0x4229042310420084210842),(46567,0x1004208842108421084210842100422040a00802),(48091,0x10842108422144208c40),(50123,0x30c02108cd0084210871),(51647,0x108421082200c0208802),(53171,0x108401084210842),(55711,0x10002)]
private def hintRow86 : List (Nat × Nat) := [(467,0xa010000),(1483,0x22000040100c0),(5039,0x40),(5293,0x401002018040),(8087,0xc710842),(8341,0x21088710840),(9103,0x4120c0010080),(10627,0x84010880100a0),(12659,0x401096020000),(15199,0x4210040),(16469,0x414c1e21084010800),(17231,0x4252022109630800110840),(17993,0xc2519041108420084008842004021084200800),(21803,0x815004208800),(23327,0x1084010869618421084210800),(24851,0xe610842100611004210802),(25867,0x42194421084110802),(26629,0x1284a9667446a00c6805560225491a02050c6700ea4091e300149ffc83185c02aca4515440002098d4009085183ff70000),(28153,0x629a01084510842109430d4421a44210bff10842105891084250402),(29423,0x108e013840518a44384081042089a19984210002),(29677,0x42108421084211822100424184000bff10801),(31963,0x414021004018009),(33233,0x410842108e3108421088c1084210800),(33487,0x108421084248d6410842104415b483108423bd64),(35773,0x100108032ac4239462108421104208040),(38567,0x422148b1084100801108001084210003),(39329,0x402108420084241442ffc021084208bff1086a10042108421a40210840),(42377,0x219411a82d384913b4691a14434031181031b06040d23ffd807008e30e6158cc321401ffc6419c811aa2cffca4505011a86a3980d410660048358c731c94b198b208fff1808000cca638a41806001006),(46187,0x421080222c42108221084200842ffc02),(47711,0x40104423946102840),(51013,0x4041c021082010814),(52537,0x42108e600c54),(53299,0x108021b84200c42),(55331,0x10802)]
private def hintRow87 : List (Nat × Nat) := [(1103,0x10040),(1357,0x40),(2881,0x208960202a01002040040001401010020160),(3643,0x200804010040),(5167,0x10020),(6691,0x1804058040),(7961,0x4200800),(8977,0x42108221084218042),(9739,0x88040),(10247,0x4140c428004018020),(12533,0x10841108a010840),(17359,0x109641904008840),(19391,0x22404210842),(20407,0x8421084210842),(24979,0x842200421080200c02),(27011,0x108424b424109a700c4010802),(28027,0x10842089831084210a21108471a96010840),(30059,0x106d2c5c50084210040),(31583,0x10110842109a010101108e3),(33107,0x10842108421086e1096710840),(34123,0x4210842108421084200862),(34631,0x4210802020221084259042230001084259420),(36409,0x6510842184e41080110442390421086408040108aa10861108421080d108422b040108031084210842088020802230c4210842184831014010802008421084110840104e31082210160088425a02210842108241096409c421084062c2210840100420886910840108420882208842009421000200800001000004210802),(37171,0x108021002610822108423200210842),(40981,0xea288421084210802008c5100420080a),(47077,0x842109e30090c0040410802),(49363,0x22442310803108201086a),(49871,0x18802108423ac00),(52919,0x420bc02),(54443,0x61),(54697,0x420c00102c420080c)]
private def hintRow88 : List (Nat × Nat) := [(1231,0x401802010080),(4787,0x40680005800020000),(5041,0x14010040),(5549,0x20d656006020280401c0180c058000),(6311,0x180000004010040),(10883,0x980c2),(13931,0x9e81088b4ac6000060),(14947,0x12408842),(15709,0x108420884210842108021088108842180422c04210c4010842088405902310820080200802008000),(16979,0x421084010842),(17233,0x2108030090108042108021084230c02108090044010800),(18503,0x50ce5100422180810940),(22567,0x1096a58d80),(24091,0x109440804231061100404a8421082010842),(27647,0x4250c4251842100021004e),(28663,0x126940b108401084210842428a008842),(30187,0x3858341040ffc420944208840),(31457,0x1c658d4303c02008421004224042108422044200802),(34759,0x84200842108421084200842105421084210842),(35267,0x18010840108421096210842),(36791,0x108421004200802),(39077,0x1084210822190c4180ef4c4221088b1007200842008022ad65088220804230842108205314110841088021084110060610410898310442108011084210bff1084210842204411082058c0210402004421004010842108420042a108411084208c40008221084210a6808822109ae0144100c4281c42108421044278c2212900380421aa8068c020084219002109480080000c035000a),(39839,0x2108a0590a410964088021084200840),(42379,0x108851010332fff08842108421084218160),(45173,0x842910041088a108021084200040),(45427,0xa80044210842108425004241842108a010842),(47459,0x108024284a0804100840290a61b8423906510800),(49999,0x10842230641084242c64),(50761,0x1090a10022108010884210822108421098300a2f108421004253840108421084110842088421044210a83ffc42007ff1a80a1044200442108020080b008021008a1040100401004010040100401),(51269,0x421a42e100420304103c41),(53047,0x421096310bff0004209041),(55079,0x4200002)]
private def hintRow89 : List (Nat × Nat) := [(1867,0x28040),(3391,0x100),(4661,0x1096010040),(6947,0x10008040),(7963,0x401004210000),(10757,0x18180205a5400a3580e018060500206020518020),(11519,0x1ac024bc65),(13043,0x18041100420896310880),(15583,0x4250140),(16091,0x8010800108422000210800),(16853,0x407a009108020084210bff1000000165),(17107,0x41108025844261842),(17869,0x42108421094122940),(19139,0x4210960108401080210802),(20663,0x2108425104061c0210842),(23203,0x421080310042ffe0008040),(25489,0x10840109431084218540108221804210020),(26251,0x1084210842008611082210842),(26759,0x10420ffc671084210800),(28283,0x4230088f108421084258c421084210800),(30061,0x108420880a1086500842094421084210903108611044210861088270880b0884110960228421084210842108420044210822104420884208042008021084200c421082b1002a10840088425806a10022108021088d108835884210840190000884008826088220884000020008800882200805009e0),(32093,0x411084220c4010841108421b0600c002ffc4228c00),(33871,0x89404109633acad6002210800),(34633,0x42108221086b1084208127a9c22ffc031086b10820108401046b),(36919,0x14600966610421010010001),(39713,0x1084058693109211084c7144208822),(41491,0x14510042108425900200842),(41999,0x42108421006a03c01008661084010802),(45809,0x22310803008420216650402108421084210842108401080d1080420c01104a00080000040),(50381,0x42108831096120c0210442108421084219002008a8),(51397,0x10841698421084010802),(52667,0xffc02185630884210842),(54953,0x4208800),(55207,0x904200802)]
private def hintRow90 : List (Nat × Nat) := [(1487,0x40),(2503,0x20000101a0),(4027,0x10140),(6313,0x1044239140100e010000),(6821,0x80c),(7583,0x10040),(8599,0x14c08240),(9869,0x6010040),(10631,0x51d60),(13171,0x108002084210042),(13679,0x10a8810805),(18251,0x10840),(19267,0x42780421046410840),(21299,0x3280a310421010c109402084210841108021080201042524100080210020108220084210180080000000000000),(23077,0x4110842108ad5986d1084010040ad0021084000842008421804100840),(27649,0x484421044201002100422982210846304420084210140),(28411,0x421084210840108421084251000),(29681,0x42008421084240c421084210840101651004210840),(32729,0x108641084208022108421844208841310411084010804104e360bff1084100442008425b0410886800842284429002210822080204804150042390231082210842108c3108221882428020094400886128442108420982210042200420804210822100420884208842108001082810842088420882200bff109c010840088400284000c421004000040100e0),(32983,0x108a91082310840100421044058840),(39079,0x1082c0084210842108424992a),(43651,0x3ff1ac421944210044104420104210840),(44159,0x10842680421084230c46108421084210042),(44413,0x1080210840108421a8411084110842ffc4210842525240a9251044218481130411ac41324420882208c42108424986410020094220a46020c40108400882710042088422a4a61084201042108220884222c42108411084058c42104021c441108e020d49008421046a10842008811084200bff1044210bff8904110841785e773c00100401800600042180405004000002),(45937,0x108951084234042188421004202c2202c0d10842),(47207,0x108a31084210842108aa10ea5),(47461,0xc5184ca50c60899a3ffc252b183005441a86a0914068d431a921191465a88709ca4507ff033ff007ffffc014812c0202b390042006e00000),(48731,0x10042108c330ceb108240085410802),(49493,0x10842ffc42108241016a1080110842024110300203c401000a),(49747,0x102088c01804110840),(54319,0x108420080a00c00),(55843,0xb)]
private def hintRow91 : List (Nat × Nat) := [(599,0x10140),(3901,0x20806010020),(4663,0x2018040),(5171,0x1004010060),(8219,0xa4),(9743,0x4299c40),(12029,0x888350c6510544015c0100200802008020),(12791,0x1056510885),(13807,0xc0),(15331,0x10940081e510940),(17617,0x2340affd6030440),(18379,0x10880),(20411,0x108e510964),(21173,0x2350ceea8fff4320a28025600a4fffff3006060080050a1003ff000006056079d4058d40681e001140),(23459,0x42491c51044001440),(23713,0x22089830042241042224242800232981108401846a0084208842194424b402081070082408829088223000008040100400b002088a008020080200806008020),(25999,0x842008421084222842),(28031,0x4230ca41084210842),(31079,0x426004210442388221084110060),(32603,0x421084230e0000822108401082b),(33619,0x7a1281914210883004421084210022),(34127,0x1240098800442ffc00),(34889,0x30d6510842ffc0210880008400084100800),(37937,0x109a8109431080d0a042108241084210040104421084000802),(38699,0x411082208042),(43271,0x50c020084210842),(45049,0x6b10002108420204210802109471082268042008401013410042584400044200c42104ea10842108805a4402b08010802100021096e108401004000000000000000000000),(47843,0x421086234c4222822108401084200842),(48859,0x109943c44262c021084210860),(49367,0x421084210842105a3),(50383,0x1430042210842108424906d),(50891,0x2046210840),(51907,0x2000300c02),(52669,0xffc8668d0059867ffc6488cc8228640150e040e300c030056affc0a00d2a00005ffceb23c0028003),(53939,0x1442),(54701,0x842108d010bff)]
private def hintRow92 : List (Nat × Nat) := [(727,0x10040),(2251,0x0),(3013,0x22c83),(4283,0x4260020),(5807,0x5044050000),(6823,0x261084010000),(7331,0x1084048040),(9617,0x1c008824008c40004000000),(9871,0x40),(11903,0x8421044210042),(12919,0x31080020040),(14951,0x42),(15713,0x44010402028021084210800),(17491,0x1084210802108421000370002),(20539,0x842108420086a00842820073b442030421080210802108020240510803ffc4250042108c23c4c510802614425a00c1084010042108401084029c4200842108ac524e910842108420096210a46708650090c1080202842ffc42040421004210840108421a04210a0700842109b11084001c42100021084200802108021a0025000210842108401000210865108420084228042008423ac4210802100421084210842ffc4201c42108420084250c40109471000210842108420286c4944200802508400284200842181401b042108a01004210842008021084210a20108420080200842108421098910802008420084242cb400842009a91080210842108420084210042580420098510bff10802024425c443108e629c681ac4232c4210042100420084010842008602b842108070086e394421084210042100021080250c421000210c423280210842108401004200c020340300842108421084210843008421a84210842108420084260040100c0108421086a108020080768dc0008408001110002498021084001442109232a84210966ffd401084000c4258c424a8421094040c4200949008080080200c42100021084000c4010842108cd0086018002008400084259a631086670040108401ac42014420086b008421014001c0a108401080a100400084210860108c010842108401956310042008400084010042008421084018225ffc40008404800210005100021084210842034421080210a00008681000210040108120190c0180b00803103ff0086810186980420080228002008401018010180100600140210002ffc400284000c022800201840180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180000000000000000000000000022),(22063,0x4210042108421094410442),(22571,0x284208842),(25111,0x41c820884008842),(27143,0x4210960190421084210002),(29683,0x42108401b4421084051840),(32477,0x420884a10842108411094650c6f10802104421084210a811006010ab080180ffc00),(34763,0x108404104010a28106431080210842),(37811,0x420a022108641060210800),(40351,0x3a4421084210802530021092010861),(43399,0x442614424884210840),(43907,0x22108c3104420882428c20180421082510422028421084210842008421084291c22104221086b1008600c421084210842108e3088421096308826105030064400442520421082210822091e3109631084208842088cb10422105e40984200822204423a842109641046610822088420804261442194411080210842009441b840109e320c4210841108e4109451080200a4d104420084200802284421906b100421808c00840008401080210040100020380300800),(44669,0x51c221088301402108020088a1080a108911082b1096010820108421084100842108421096059c0500841108401080200802010a0100c31080310040000000000000000),(46447,0x10866108ca088421084210840),(48479,0x1080200402),(52543,0x3ff0884238c2e00842),(53051,0x5844210802228852c842)]
private def hintRow93 : List (Nat × Nat) := [(347,0x10000),(1871,0x60c4010040),(2887,0x40),(4919,0x40),(7459,0x160),(9491,0x840),(11269,0x4210802108425244050140),(12539,0x109c318442),(13301,0x5344210800008400806d08842),(14317,0x31020108e200842),(16603,0x35144018040),(18127,0x4210842104406800210842),(21683,0x108421084000540),(22699,0x1084210865108426a402),(24223,0x108420884210840),(25747,0x2044201c423804010842),(27271,0x4210442108421084210040),(27779,0x42108414804210880),(29303,0x42083ff108421086110842),(30319,0x104201086900402),(31589,0x8700c8bffc050a8aa527ff180c842c8023067818ab2a886599a45916302c6868d43580af09c6442c6008147180caffd870008001006),(34637,0x194400144210802088021094110840008421080510802313ff1082201042100021b8451080210802008425990018042034421004200800),(36923,0xa3108402184210842108422a04298c4010842109c3),(38447,0x108a41084210802ffcc010842),(39463,0xa20c0a01d307901319d4302960690040346a5002a18460083ff50140a8004095a7628036900300c0408c680426419004395036108bffc251a4201814e00464781871ad601a06a5102970da3010ac285403a9e960c0a2b06419008ffc0821c8ba17ff1b14000c0a091600900862860229433918300407ffd632388300ce55240303c6b281e77008b1b00308c0300d4000d8170d44525403b0ac40c83013ff604e522c01580032a90001c05a9c645800402805380047800358c2d2142b194a438c69681050282a0280b1aaa00380a03903201a521d43190040046bffd2d7ac28080010106b281a300c724cce00900b4286500fff1a8855910100d4c1b1c360420190ea1b080483ff50008ffc6700d4c229610b5440382048ce30cd6400523ffda568003180095116001c6118012500a00280408025501872ac8008d430342e005c00040769143ffd6000c80005217800501da7200a342ca450c60513ff8280354d001814301c6a72980029470100a3806000c042042571601680035006b50c035146a28d28515a150da1614610100a20c2a011431800828caa182244b460280a4500605016860140390a05040402550190012200a02a28500272308a190054340a09c0a02c244100a1902f18020012404156500c0b590034014001c8001013010901800a014030802300c600255200c0303060020010b1400048000c60380204806028060200a0028e004420),(39971,0x423a84210bff108421040504961),(41749,0x1084110842108401084220ca01084000041),(43019,0x24ac4250c4210842108421082228003),(44543,0x8042100421088a10842008420080219065),(47591,0x3ff60d411088ca1c41108e320c42),(50131,0x10bff10865108c3),(52163,0x421080210847)]
private def hintRow94 : List (Nat × Nat) := [(983,0x1030004020040),(1999,0x40),(6571,0x80),(7079,0x103),(9619,0x1084210000),(14699,0x108023118010983),(14953,0x10803109e6108a00c44201060),(16223,0x42011841084110903601c4),(17239,0x42105440a8220944210802),(17747,0x4228d20681001096008800),(18001,0x42008611084228c20ffc40108401004269580),(18509,0x521431084210002),(20287,0x42110421084020042108421046038042),(24859,0x1084210141),(25367,0x4249042108423002010820109441084210842),(26891,0x300200046e10042),(29177,0x14171c41109431082210845),(32479,0x10820088031088b108421084210885108c0),(32987,0x421084208842108421082200042),(34511,0x40109c052042108611080210842),(35527,0x1092a7044258c4210042),(36797,0x2430c60190f450ca7994603a80479141435c62308523d0bffc6c1800b32d20194a100d6362c2a19ce3ffc0051d4000423080a05010d097ff00c006026318000),(37559,0x10041104091084210842104400882008842108400804210442108421044210442109831082010842108421082210441104a408802109aa008421a02210861108021004200c6b20c0108862104220088310004088220884208022184021084258c421086410822108c010840108c08104200842190220804210862108420044210842109a6108a0314421808008040681205116452042108420882210042100021084200bff100021080010923180001000210802108640098000000),(39337,0xc5e410842108421004200862009ea00880),(40099,0x108421084159c0b1082218442),(42131,0x42218421086549c6c1080200860),(42893,0x8842488423204210822ffc4210802000421000210802),(43909,0x108421804211041008420080228c0210402600420084010802108421a802100241084260c0258c0200842008cb008420084002c4210406008020040200800),(45179,0x868108423240210042100421084230003),(46703,0x2ac1090b1004223002108c0),(50767,0x42108421ac231080c),(51529,0x681080210969),(52291,0x1820084210804),(53561,0x40100421082200800),(54323,0x1084200000),(55339,0x1084200802)]
private def hintRow95 : List (Nat × Nat) := [(1619,0x4010040),(3397,0x1004020020100401004010000),(4159,0x40),(5683,0x401088010020),(7207,0x10040),(8731,0x421902210800),(9239,0x40),(11017,0x10802108020884010822108220882008020),(11779,0x615002008020),(14827,0x1084210040),(17621,0x1084208800ad0423804148042),(22447,0xb44018000),(23971,0x42ffc2b10442),(25241,0x1084080442108421080010841008021084210840501c0100420096410842),(26003,0x40184279163108410bc03),(27527,0x4110442024401084210842),(32099,0x6410109390426c002),(33623,0x108421086a109e650040180411044200963),(33877,0x100601080200964108e010822008421b0891002d1084210842008020040288042108421082d10802108401004008802380a308004418c20040000000),(36671,0xa65108410086508842100426b022),(38957,0x108420892710842108421086b),(39719,0x42108401084210442108245b00200c002292310841),(39973,0x428a802108421a84210440108421004210800),(41243,0x8421804200842),(42767,0x14974442108426ac021092410822010025944228002),(43783,0x42108420088510842),(45307,0x8842108427940a0084208842108ac1808550c0d),(46069,0x1b44222c4208042008021080228c410886100c421088c1054310822108421004209c221042208964090420046110820108411c44200888108c10884110824008611086a108401084100842100aa10923718a3284411084210442108661084210841108c0104411080b004425044200802008401000000000),(46577,0xb4665a44200842109a178c420895010841008421ac4210802),(46831,0x58c421084110842108421082b108c0),(47339,0x4250c22108421804008040),(48101,0x420084210842ffc4210442),(50387,0xa01086c10842),(54959,0x4210802)]
private def hintRow96 : List (Nat × Nat) := [(223,0x401800010040),(1747,0x60),(3271,0x6010080),(3779,0x2000010040),(5303,0x10060),(6827,0x6144210840),(10891,0x60a0020),(11399,0x4110060),(11653,0x42104421084210842400021004010002),(12923,0x614c442),(14447,0x40),(15209,0x1e010041108421084210042),(15971,0x4110193),(16987,0x421a0610884210042),(19781,0x9c94610842108654804210840),(20543,0x109c46804210aa320002),(21559,0x42010421084210802),(22067,0x4210842109602004210042),(25369,0x1090b2186b028200816538d4d08842108220942210842088420116008842518c3108411042210822080421014060040108022080308042583ff60022000221000008bff08860090200882008020080200802008020),(28163,0x10840108421080210842ffca010842),(29179,0x2a0427ac4210840),(29941,0x842108421080205042100e010800),(30703,0x108e00884210bff18042),(31211,0x401904010842108423ac421084208c4110442022471084208842088201086410842080421084210802108401084010842ffc02108421086d1084212c226b8221098310042080231084210842107ff10842108021082210442100425984218442104420882208c4010840108002004210a86108421004b10823008800986b1004210800088421004220c2c32c426804208c421004219c2709042108221a8221088008822780c0109041082008c4208842108231004008140080200a422088401014f108ea108021000200000),(33751,0x421084210842008201084221441),(34259,0x420084238e2350c4200440),(37307,0x408b04021c4210801108aa81c420000110164),(39847,0x1004208c421080230c42),(41879,0x6a1084210004088021088710840),(43403,0x42089031084210822108a310842008421080e),(44927,0x21084210842108cf0a92e109a81080210842),(45943,0xc81004240c42020030a84223c83),(46451,0x108424904010842109640000a1046210802),(47213,0x3ff00c838a94422ceb331e4428041906920467503ff08c602246b2040c50c6c50c6028e000908322bff23bff50d03501f0028671c0ac00e40004081ac2a),(48991,0x4210961108421082210823108601084210840),(49499,0x108025884202ca402442),(51277,0x109a61094b10826008c910842)]
private def hintRow97 : List (Nat × Nat) := [(859,0x4018060),(1367,0x40),(2383,0x810040300a040040),(3907,0x80020),(5177,0xc32800008000000e06014000000080a050080),(5431,0x4210040),(5939,0x1004000040),(11527,0x14510840),(12797,0x421084138e0090c67),(13813,0x2c80a50c60),(15083,0x108401080000140),(16607,0x421084210042),(17623,0x78c271084201004),(18131,0x41),(19909,0x221084212c020804110822108021004110085201855880201c00),(21179,0x421004242c4110a441084000042),(23719,0x1084210823100401084058d66),(25243,0x2210840108421004210140),(30323,0x4258c422084200c4210840183ff180421080000583),(31847,0x4208002108021b54708808),(32101,0x10842298030894310042100a360c4210800),(35911,0x108040c842293ff504201084223402),(38959,0x10840108026880262c00),(40483,0x42108411084210802108421080201822),(41753,0x108421080210945108a2108427844210402108e500840108811000210822),(42769,0x2108045a40210820104421802029c0200946108420084210042008022ac40100601080110842008041841000c02),(44801,0x4061842018220a840088a85152c1084210840),(47087,0x5244051442100421084120860),(47849,0x1496110842108421080110823028412004200840),(48611,0x4200820108021c92c03c0208042),(49627,0x108641084200804109e3),(51151,0x2518420884200042),(51659,0x10842108022a80002bff)]
private def hintRow98 : List (Nat × Nat) := [(479,0x8060103ff),(2003,0x1002010040),(3019,0x281a0),(3527,0x980a010060),(5051,0x26100201804010020),(6067,0x10960),(7591,0x4010000),(9623,0x884218042),(10639,0x10801),(12163,0x411088300040),(12671,0x10840),(13687,0x401084050022108c5),(18259,0x68d43604711ace4054064282358cc32988500c06334ca8100423945600e11906b0a3ff5900958026585070294b2000e1906760008005403a4803018402a600106000c8038c2402c03014a040003500000000000000000000000000000),(19021,0x2000403108425084250121584223284222023100421042508842108221006208a8718042190421006060860108aa10822500400888008020080200800008020),(19529,0x1098610860108401086010563),(22577,0x40410bff51841),(23339,0xc3108421094110840),(24863,0x421042008a4c1084210460108425844209805088421044231c4210442088201082288c4210801108204084258c421080210820004421086610840088a0108c1108427042200c2010800684421004250c42080225816529c40080421004210042108401002208c420882200822108651082a08842109a5108401802308820108201082000040500401000810026180020a54038160a802008020080200802008020080200802000000),(26387,0x206006a10841),(28927,0x422344210840108111084210002),(32737,0x26101c2ffd4000c40082811008000802100421084219042108420880e2b0041088d10802108421090b00842104428a46a100420084008da31080e1000200000000000000000000),(35023,0x405884240c401004229c420004218222),(35531,0x42108424114644802109c010842),(41627,0x421084028fff108621004200840),(42643,0x1084210964108421a40a7ac021004200800),(43151,0x4210842105261088310bff10928),(44929,0x2104030080a18442108420084210820),(45691,0x8c421086200402),(46199,0x4010842104602282610842),(46961,0x4202c8061442108021084010802),(49501,0x10842108011ac421006c1010b1084210860),(50009,0x9221084210842104411084210804108421004000842108420288f108cd01c42),(50263,0x401084233c4210840),(51787,0x10842185a4),(53819,0x108421084210802),(54073,0x88831082210842108421082200a46101031804229c410080a10802008140084100401),(55343,0x4204002)]
private def hintRow99 : List (Nat × Nat) := [(607,0x2006010020),(2131,0x804010040),(3401,0x22),(5179,0x10040),(6703,0x42),(7211,0x18410840),(10259,0x500940),(11021,0x3ff10040),(11783,0x2200842),(12799,0x108421012000042100e818000),(13561,0x1052461440ffc00081a000005),(14323,0x25),(14831,0x1084058d40),(15593,0x354e1b8894108658c6032483720e418000083ffffd83800c100000),(19403,0x420880010042),(21181,0x4210842108081084210842),(21943,0x425b44220c40),(23213,0x411084110442108421084010469),(28547,0x4210842381c500800),(28801,0x2109400058e02c40108425944210a0451002),(30071,0x421044210822),(32611,0x106a42442108420080a29bff00c42),(33119,0x2210444100c310000),(33373,0x126108a4008421b8a60944210409100a41082a08c421d4420808a10802108411844208840108411088a109611080210804100421082060d40108411a842108421084010822498651080210822100a0018221084210802100401084010800428830242b108420884210802000401804010000),(37183,0x420804010842100252304270c04584020084210842108a652822100421084200a63104a0580021016410802008c110801108400884268042008420804000a6918042008e01080b00bff),(37691,0x42108421084209c4010002),(38707,0x10842008420882200d40),(40231,0x18842108420804b10840),(40739,0x10bff290421080200060),(41501,0x1084204d869010a1082e08805108021ac42008e50884230402),(43787,0x4223842108f1ffc421080210802),(46327,0x1084210842088672a82220040),(51407,0x504421080251c2210822),(51661,0x1084200840108401080200442108421a44002801108401084210842108021040100000)]
private def hintRow100 : List (Nat × Nat) := [(227,0x1000010020),(2767,0x5804050000),(4799,0x40103ff),(5053,0x16102c6000103080a018180181a020020),(5561,0x10040100401004060040),(6323,0x4108040),(8863,0x1851080010180),(9371,0x10840),(15467,0x10928),(15721,0x4200965108421004210840),(19531,0x10842511ab281a0),(21563,0x62109219402210823),(23087,0x2a022820100010048310802),(24103,0xffc4041042108421084110002),(24611,0x2a442108421acec1084010842),(27913,0x1a20804110225108421084010904220421084210820),(30707,0x8c6710802109e9ac4422818462c40),(31723,0x1044210840108423148c109a310842),(33247,0x4210842108421a800),(34009,0x8c4228c4208040109412b0011084219042100400800290802),(35279,0x1084208842108a032c42),(36041,0x1108285004200842088420242010980108220880210822108423ac41088421084010041108823384110442109201082210825100421082000402108221084210802088421084210842091401082271442784e21040620ca6100421304241c20108001804210002109641082210984100421004280c220304200840008c000000),(38327,0x108421084000963414421080210420),(39343,0x10842108422284210ab410802),(40867,0x9a144108421084210842004421084210842),(42391,0x3ff08c8210042000a35004200495),(42899,0x1084108deb080420084210002ffc02),(44677,0x79c420884220022108421084210824108ca10880109cd4340210840),(45439,0x62020511401080210002),(46201,0x1080310a89100e05898710842108421084210840108690000a),(48233,0x88610064108021084210802),(48487,0x10842628421088c1084049003),(51281,0xa1000200802108401084251442108421004000800),(53821,0x84210042),(54583,0x6100c02)]
private def hintRow101 : List (Nat × Nat) := [(863,0x4010040),(1879,0xffc4020040),(3149,0x604804010060000201000010240),(3911,0xa004000000),(6451,0x1084200140),(6959,0x10040),(10007,0x8310840),(10261,0xc06500a300248200a02002060185580202800000003),(12293,0x2223014108200204210800),(14071,0x4210005),(16103,0x1b0422ac42),(17627,0x1835a442),(26009,0x612240b180881b9415006b3acc020ca358ce66280322cc30b966080a9203ff30c661a46649d481862068d60301417a54018140),(26263,0x10bff02803311400044032da038041),(29311,0x421084208842108421084218042),(29819,0xffde31084210442),(31597,0x108811008008802108421086a1000210840010a310842101c00880210a0310842524413108710040108421000210042010020080100800000000000000000),(32359,0x1084210840108421004050c40),(35407,0x1088510042008401004210803),(36931,0x401098830027108043200800442),(39979,0x38042508253814032842),(40487,0x221084010840ffc220084251002009e0),(40741,0x4221ce4108801080382002),(47599,0x4018023108421086520442),(49123,0x42614423a82a10840),(50647,0x100e800841),(52933,0x1088a23442108421084210842328021080203402),(55219,0x2f10802)]
private def hintRow102 : List (Nat × Nat) := [(991,0x10080),(1499,0x1004010080),(3023,0x500e0),(4547,0x6004010040),(5563,0x108001000010040),(7849,0x23088601000010040),(12167,0x4220c4108c423ad6308c4261042088225802008020),(13183,0x10140),(13691,0x421844270020),(15469,0xffc651a96073065185070940a096a4ffd6620160ffd4458144ffd60593ff00dc4200c4),(16231,0x210121),(24359,0x1080a38442690421084208042),(24613,0x1084210842100420084048000),(26137,0x4200402108421044210842100f0108221084200800),(27407,0x200421084210840700424ad61),(27661,0x108421984200842),(29693,0x10840080425056c225443a84208844100641088b0b80200c0310583184021044210842108421054408842038c500480104421084110842104420044248442008405914018042108220880200040415451082210842108421084208822080020884210042088a058042114025000310822100220a02200c00),(29947,0x42004421ac02104421004210842),(33503,0xa4711c509042109c310842),(34519,0x108421086210820),(35027,0x1842b042004422352420440),(36551,0x8150c420bc421000310801),(37567,0x2210862108241084270002008411086b00040),(38837,0x1080619042088422044210a2810bff03002),(42139,0x4210bff1084210940),(43409,0x10013428425844230c4202160088420800259c01),(44171,0x8842109c80084222c00),(50521,0x425818030041005a510442004a000c40100201084210842108420080000000),(51283,0x421080210822ffcc72180309c020286a00401),(52807,0x1ac0300802),(54331,0x100420080b)]
private def hintRow103 : List (Nat × Nat) := [(103,0x401804058040),(1627,0x10040),(3659,0x8020),(6199,0x28010000),(7723,0x10020320a020040),(8231,0xc0),(10771,0x100e658000),(11279,0x10840),(11533,0x7108421084010842100a01000000000),(14327,0x108c5),(15089,0x4228042100401084210bff),(18899,0x33b04219080ffc02),(19153,0x3ff10620108400884200802),(22963,0x42108426904268c60003ff),(25757,0x149108425244210842680401084231042a18422044278440514400800220040),(29059,0x65108830084010142109a8),(29567,0x58d2210440),(31091,0x42104422504220c42109201002210802),(34393,0x108425804219fff10842190420080208000),(38711,0x98421084210842ffc05580420884210841),(39727,0x42108420104210842108af1084210842108422182210040),(40489,0x2108031084038822008421080248c67ffd0320020108c0008401000a1084020c421082310841080421084201020108021084200c4210802ffc021084209405214a0100421004010bff10960510421004200a4003400),(41759,0x410042108425950a10842008221044010841),(43283,0x10842009c54a80100801),(45823,0x2010842109ca00842),(48871,0x104008151400388040),(52681,0xc561108c718422),(53951,0x421004200841),(55729,0x4284210440)]
private def hintRow104 : List (Nat × Nat) := [(739,0x10020),(7597,0x149000400004010040),(8867,0x1605904210020),(9883,0x4110800),(10391,0x210840),(11153,0x22c41),(12169,0x4210802108221018010000),(16487,0x20d86108425204289ce0),(17249,0x1084210842089620084040c42108425894910805),(20551,0x2a108401090060008),(21059,0x2210802),(23599,0x10822108420084208840),(24107,0x41108424a80210842108421084028002),(25631,0x420080308040108401084208042200d002c0210860108400084203daa0104210840008911084110822008420880222c80108020080b100021000200000000000000000000),(26647,0x1a86a108423c4426a4a070042),(29441,0x21842108428b442108421084010042101601080210180),(30203,0x8110842108421004200842),(31219,0x421ac6b00842588221b082),(31727,0x10022108e31088370c65088421086710842108053804010040),(34267,0x4210820ffc41108421082350e0310842108c4),(35029,0x42100421088510904088421b802285811092308864207ff00840108420042210841100e010822108421042224483108421084208842008421800210802108410882489c42109431044110802104420882c00948108422144008c401002210145108221a98a108420804208840914421082200040088429b04208c401a842100406800000842500424808210040),(36299,0x42108421084510864754421040210040),(38839,0x1084210842008420b94210842088c7108421082210840),(39601,0x4238c021084200827),(40109,0x421b04000c021080302ce000804108071084200840108421080210802008021084010a87104427180e01842004421080600442100e110842798011080210080),(41887,0x20422b4421084210840),(43157,0x108ab108421b0420084210842ffda4008c0),(43411,0x601b4616984258c40108021006c),(44173,0x2402c421086b1080303000),(48491,0x1084202c42108e0108a0),(51031,0x42030420880210802),(51539,0x100461084271c40),(55603,0x22)]
private def hintRow105 : List (Nat × Nat) := [(359,0x8000),(1121,0x40),(3407,0x4150220),(4423,0x0),(4931,0x100400002010040),(11027,0x108021029210040),(12043,0x1084218104),(13567,0x420884210840),(15091,0x210040),(15853,0x621094310840101a610c4010042),(17123,0x4210041),(21187,0x1044210625108e308842),(21949,0x10860108020804058c42088000080058002),(25759,0x4210840108421084210860),(26267,0x10889284421184210842311c710042),(27029,0x421a84010bff00002088a410840),(27283,0x18002104421844220440),(27791,0x42108411004210202),(28807,0x2108a2108421080210083),(30077,0x4210402108421084210963008400088b10842108070b4011084210223108421004010840100a0108a00092000000),(30839,0x219c0a008201084210842),(32363,0x108023344d21442108050084221842),(37951,0x8c108412004210842),(38459,0x1281084279442108401128300c02),(39983,0x4210885104641a80000022109433a040),(41507,0x1090563c421082a10bff),(42269,0xc0108401000210bff108421090c1084208822108420880203ce4),(46841,0x2c020280615b8263108028c6178c653a86483060494012347040c83080c53d46008023ffce321490521c101005018ec03960),(48619,0x1002208042088420084210a3310040),(50651,0x108421084200020),(53699,0x1040bffc02),(53953,0x10802)]
private def hintRow106 : List (Nat × Nat) := [(487,0x1804010080),(2011,0x0),(2773,0x405000060040081401804018040),(5059,0x40),(9631,0x4008840),(10139,0x100425004210145),(10393,0x651084210002),(13187,0x421084208842),(15727,0x108001084228c40),(16997,0x68c421084210841088a0104401084210842100226800209c22580220882008020080200802008020),(20807,0x8840108400806010842),(24617,0x42584221084210400),(26903,0x12b10842108401082220040),(27919,0x42100428104010924),(29443,0x21084210c411084200042100e0),(32491,0x10310842300421000290040),(32999,0x401088c00bff51c0210842100021088319402),(34523,0x3ff1080210042103ff10840008420088c590021080210842028025984203040108026000210869ffc0b1084000842028402284210802108021000200842228021008310842108425004053042108420084210887a08405106effc0319042508071098451c420084b0084210042200421098352c400084023c421084228ce4008401084251c42ffc0200842108021084200842109c310002183ff2144210865108400096a108c310842108021284010bff1080203802100422348b0084033842108021004222c021080261d4910bff02c02008420080210842108b301c0610042108052804220c021080251442108421080210842108420084200840109cc1094000842109c0008421a8401080201d8200c42108027b5461080210a03018401084210002180421096910802600421080b108030086510c4210842108091904200842108421086b100425800a1098310842108420080250c421080300842108421080210840108022444210811108421084210840108025b0421080262c40280421904200a0300840108a310042a0c4200842108418b4421088d008029ac421080a1084c108026100a1084203402109450084238c421080200c420086b51c0203042008421084200802108021084211042108020080220c020084031c4210860100421098600840108421004200c4210842108020084210842108021084010882100421086b00945108a31104210802100421084200802101421084214442108421004210042100421084210940500020084221ca710842298027984210842511e21084210842009a00084218002008041306710842108057004210840109a310842108420084200865108a310842517ff1094022842108421080223802008421080200842ffc401084258c423a840108021080c81e600100200c4210bff100401a8421088e008020084200842109a31094310840008422b4020300310003008041080a008402304200802600021004000802008420080220c4210802190422004210060100401084201080214023884210802108025980200c42008425008588c020084200842710421084210842100c32904010842200401084210042ffd8a1086000842108cb109a710a200080210042108402284210840108421084068c4010a031080d040421004210042108404ac40010021084258c42114020244210040198421084010842009a01084010bff00860100421cc421000278c0a10040100021004010bff108421092a10806201e0108021804050c429144000840108425c0404a80260802101e6100401084210042310eb100401004010040100e0108800104019080103ff1800210042180421004210840100400084000c80008401004010840200401000503442101804804270002008e30100900842008427800202802008020080a0340900842008021084202a400080200944100031086a00842008021008a101e00084000802600400086904040100021094010040100420140a1000200d200084000dc00080500920100021000a1000200c0200802009e01000200ca01004000c0210040008040080e5004000d20008050080a0104010004000000000000000000000000000000000000000000000000000000000000000000000000000),(34777,0x421084220042088420087200943104641884110000),(36301,0x32480ffc6520d8419d281942320c8520c6a3808a036098146d19d045a0e31bcef2908028ccd080c4790681a06a1b080214eb20c03595aa0164018163a0140),(37571,0x4210842514c310842109a10804010842),(40111,0x108425b0421084203802),(43159,0x1a410842),(43921,0x41187ff080020004210822),(44683,0x20842108420a88a1840210803),(45191,0x184426a00d108420b8420882200c0700840),(48239,0x4421080210842),(48493,0x401084110842184410244228c4b108421080301000),(49001,0x200c40008021a7ff1804210842ffc041084208011380421084210860104421814900c422304210822ffc021084000c0200000),(51287,0x10842108421987300840),(54589,0x3108830080d0080200802),(55351,0x802)]
private def hintRow107 : List (Nat × Nat) := [(107,0x2010040),(1123,0x4010040),(2647,0x40),(4679,0x40),(6203,0x1084228040),(7219,0x100401022010140),(7727,0x88021084210040),(7981,0x108421082208820),(10267,0x100400284210060),(11537,0x100a01094358c8010840),(16363,0xa84251c02109a6),(16871,0x4210842),(19919,0x10842108421084210800),(27031,0x210802008401086410842),(27539,0x101891a8221900910842),(29063,0x4210842217ff0104210842),(29317,0x4252487008071094510840108425084200842108420880603422044420080a59c600044270002108021004210842108411004200000),(32873,0x42291a51084210842008421084210842189a310042ffc42),(34651,0x8820110221004201c6060002),(35159,0x31c42108421052a5b06c00842109a51080020000),(36683,0x10842108421084200842104421088600042),(36937,0x1084210164104400284210842108421092e10bff1090b0802210565109a61048008842384b000800),(37699,0x12110802108e4184420084220042),(43033,0x690084221527088421084088c22108420802208840108421006b108400142210840108225240208842109100884258c726018b100021048110867104420884221c42088421082f08842108021080b1a8e81804210842108421084201801108ca104021004010802014420080c108401080b50000),(45319,0x42008a80206a610423102000802),(45827,0xc12ac421c042109b008042108421082210020),(47351,0xa651094310042108041052d108e410802),(49891,0x41042108420000010860),(53701,0x108421084010c4210800),(54209,0x4228c220000110800)]
private def hintRow108 : List (Nat × Nat) := [(743,0x40),(1759,0x20),(2267,0x40),(6077,0x60040),(8363,0x421084210000),(9887,0x1084210840),(10649,0x4208842108022a840100222242210820),(10903,0x8840),(11411,0x42),(15221,0x10358ca8004802286119ca050d460300518000181a01bc6930ce82800030006),(18523,0x108f010841101e0),(19031,0x801084000002),(20047,0x42613ff090425004008822),(22079,0x40510021002010040),(22333,0x10822088223d04210841088a110842109211082f10442108461084c08042088221082368c20680231082410842100220904208940080220812090060088406804009420ffc24108220802008020080200802008020),(23603,0x109f2108245180000442),(25127,0x101072b4425182210904),(27413,0x42108425848a108421084010040),(28937,0x1090a080421b5e0101a7611040040278c6d00c6010822108201800210022100021080100440104024000133c22108022004210840280020060000801200000000000000),(29191,0x1088a5004220c4230001),(30461,0x108f01096610040108601084200842194871084218140),(31223,0x16410842104031084298c42),(36557,0x42028421904210bff5b4221086c01042),(44939,0x1080311842438421004210840),(45193,0x42ffc42108421084210808108421084210801ffc420ac42091200040b),(45701,0x100403ac2210842007ff1086910823510221040120042108221084210842104421084010422088221b442109a2100421084210801108221184220c2210822108421944200042238021084210842008421004200842104403bc42108401084220a41ffc8c10842008420280c0080058441104020080000840),(48241,0x58cc2088421084110861090021800210822108020086630d492000210842008220904210842108400340000000),(49003,0x4a842100421094c0080e),(50527,0xc420080dffc6a40042),(52051,0x4220c02008221080200c42),(53321,0x1084210042),(54083,0x10842008020280100c02),(54337,0x108e310842108a00080200802)]
private def hintRow109 : List (Nat × Nat) := [(2903,0x41100401004010020),(3919,0x401002010040),(4681,0x1805188070160200805806020060),(5443,0x304e008180),(6967,0x4230040),(7729,0x1084208140),(8999,0xa010040a8040),(9253,0x100159040),(9761,0x1292410842109c01004070040),(13063,0x420882048c42),(16111,0x42108ab1084010840),(16619,0x42008421084201c42),(16873,0x8c00730ca000018b04219840),(18143,0x43a0c4262842),(20429,0x20fff78c8e08c6532c8a614e13b8801902520e672210b50140500647960350c613808068c20000a05008028e600154001003),(21191,0x2222c4230820),(22969,0x4511424584420004030442),(24239,0x401084228c4209da328d66),(25001,0x4010842108e219442ffc8910822108420884000881108421804218442080420884010581108403112610880108221004208c420884200900080220a0c0101430882308840080200802000000080200802008020),(25763,0xad1084059c427244210a8450c4010883),(31859,0x421048e104423404210c4208842),(35923,0x19042108421084200842),(37447,0x1d480892c488021096301442100421044201c221084200442),(38209,0x63a842009841084d1800f0084208040108421304059085104200284200842008420084210880108421004229042004200080219c8310042108ed10842010834804200940108a862842304641082010165380402016000940),(38971,0x50ea010842100401084240041328420000302002),(42019,0x109461044308841103ff50042428421080d),(42527,0x26ad670884210442109410802261d8200824108890884210442088421096f10442088420096a10842100421004210841012a2a9525108221082210842904040880e088c50908b08841108220880e0a84208822ffd01108426d44110442108410904210441604421084208042710081082210822291885254021822108420888d1082810082104a16204208880108420204210842100f4108422982210841108425914710804103ff1002a0880110842104427844208080108020004210842008421080201c40004421004210842108023044210a00108421084210006108421048b0080cffc4251cb5008eb1024810bff108041084200840108801096910165100401004223042108e800802100022800200800),(42781,0x421086010842108421080d1088a),(43543,0x4221d6310042108421004141460),(46591,0x6b50c811084210842),(48623,0x1080200883),(49639,0x400180233c00),(50147,0x1c71084210840),(52687,0x42109830080268c42004011084210bff70042108421084210007780421084010bff1086a109ee108427b8421004110842699011080210842108401004210813109800880200440008029000000000),(53957,0x42008ea00c02)]
private def hintRow110 : List (Nat × Nat) := [(491,0x40),(3539,0x20001c0),(6079,0x80),(7603,0x4210020),(8111,0x4210040),(8873,0x284210804),(9127,0x4258040),(10651,0x201084210040),(11159,0x861084018040),(14207,0x421a7ff),(15731,0x1004210940),(16747,0x30c42108406aa87),(18017,0x420894b100401084210842109405818010842514201084268002),(21319,0xb84030d24100401084010042),(22081,0x10842a1a041084210840a8c41180c01084208060),(25637,0x1b9aa091ee00caa3a9711a8675042f028907260a3806041540290ca6240318143581a058c0758003ffc0089080),(26399,0x842108421a94f108411080420d60),(28177,0x38c021a80408042008ea10842100022ac24109e650c421084048c40108421084060065108400000000000),(30971,0x163108a0394805044200804),(33511,0x3ff384010814e1806b1b06a0312b40c20505e098068ffc61030e330c6a6386a08c25398b31a425314cc3040550403095438c82b30065094a04842628c271a403684cb59820ffe2ea9ccc5858a080251adc6985e72a9e060c237946a00c2370c203842c0accd605c0ffea338423ffc012b8e3305a718627194cb184aa1806550c6130545018610b470404c32a00300d4600d8b0042932c0e184a3004131800708fff1a46b6a1c370cc1384616b826918e1614c7099270ac0a2c8ca41603081d15a14632d6a2b1a0597ff50d6342dc70818339506580610802760c6a5146a3cdc10bc05338cc03403a3932284272c9610042a52c2640d2a580ea0a023ffc2878c0a4ac236a5431ad80884c08154308d63387ff018d4099460a46749cc00ae20315a709d892b80348cca401b208c60a8d001abffac180625ab1ac2318423083ff60d6908d83ffce068c015058619563185e04152d09ea509d8868c2d31d63684081a40d8246151caa30c6018420185215046a08d604d00a68d2108c6042875080606282028deb029a57b5a61a1a7018ad19c2308121080e6834ab480a3ffca109bff68d462a8209bc268186001c0351d4170c281a8680b0693940d58d200a0ea5b401ffca3018cf28c03194c11a820a80280a9070a4254a8010b5e1184601a9a80300e90c2060d4038c617994332943583ff00da3380301bc6708c6102c6bffc2802c2650c203046a0b0c1ffc014a801430230042360403818ea09d00184055042078d01180250494019961704e308026181612ac2b0b46628c6f59a83ffc6119406605666ac690046a0994119a653a46008027518231a025485431c8010802309ca31b0ab094c9518231b5003bbff4296650c6d0a00161431604ca38466fffffffc65500671810a02c2508c232b86c098250abff2a8261b8e10806061943505a958c2518023031478802351d2151a481ac29628280800c3a90000da309d800020f038a090168ffdc36966b1a00b2a98619688194a019caf1a9406016658da0001a068d0a00cc3081a6520c0000121a96640ced02d687946e01520580263006041cc00c0e050c23180c3196031a9066181308146095800812654d631ae0358209181a60946a01d4003d43701474806089bff31c23ffe03396096942390d800958733e2e1b8600c3ff1a9405a0e30986a38fff5142b8142919d430ace9680c51a02f181a73006da006070c6a0824c0afff1982800c231b060001a0001c5081a6ffc234954628020500aa59860047ff00000080f409860334aa0140008d0050163824a342a0009d40094281bc2589c001806052026081ab081805002008d65581ecaa82bffca758d483c4a3199600b243594230814b08d430bd4008c231b543ffcc908dec5000b0950b00c0019940ffc280a1400b563703ff7012340c607b0693002709cca0942c0ac23800090982608c08328a06a8a0099800480050c0d01d6340cc003983425606a86a281a362006015a01a540ffc0031403001636012001927701c000c032800318003180c37000d6956061c00023ff180a328d40000a01800b001407a4e360000000ae048e0703ffffc00000000000000000),(34019,0x4110842100421004210842108421080f),(35543,0x4210945008421096001842),(36559,0x21c0d109621084110945),(38083,0x3ff10802088423302d228c7),(39607,0x108420304210040),(41131,0x84210042580421084210822),(44179,0x89109622ac400b0051098522c2400802),(44687,0x10842100421944251c4210842),(45449,0x411084210840108261018b108421a842104421080010842),(46973,0x50a041084018440),(48751,0x2cc4235042ffc02),(49513,0x2aa82058002100411080201442100420c4420080410804),(53323,0x10822200441080202c42),(53831,0x301080210802)]
private def hintRow111 : List (Nat × Nat) := [(619,0x806010060),(2143,0x1024010000),(4429,0x401004028000ffc00683ff),(8747,0x104000004050080),(10271,0x1491004030040),(11287,0x108621094401020),(14843,0x284208103088424bc4210840),(15097,0x22cc788c8b0008050004620244148028000181a0ffda06946619fff70205002a0),(15859,0x1084010822),(17383,0x1086610842108400004210842),(17891,0x4210822080421a802),(18653,0x104c00304250022108411080120c4209002108813a8421086109860108230104200842108025004210022501a00904208820080200802008000),(20431,0x10442189841006610802),(20939,0x8c4200d6210a80),(28051,0x2212442080ab10a2910400),(28559,0x1084201042108421080e108041084008840),(30337,0x10402088421082290c411844200c4220023100031042008a0308962404220888309c4060c4208042598421a80210864108420084010813108421884208802008425006b0882210822108423a4041084010822080420884209e40100220a8a409422100201002200802),(31607,0x10042108425154110842),(31861,0x420884210842108421080010800),(34147,0xffc4510842108427844210040),(35417,0xa10822108b210440),(35671,0x421084220c422904210840),(39227,0x10842108420084210800),(40751,0x5186c50842008421084010840),(42529,0x421084210840108021084210442108421086f10800),(43291,0x42108421086a108421084001042089a070060),(48371,0x14910bffffc4260442),(50657,0x6004110a26108020280b0544210840),(51419,0x10842108421080a00802),(53959,0x18210804)]
private def hintRow112 : List (Nat × Nat) := [(239,0x40180c0),(5827,0x511a700060),(7097,0x42108601016010040),(7351,0x804030040),(9637,0x51c02108221a4001004228c40),(11923,0x10c4210040),(13193,0x29042514601084210042),(19543,0x1080258004),(20051,0x197ff10842),(21067,0x84210842104423004208c40),(21829,0x420896010842109e010bff1084068042),(23099,0x421090575568),(23861,0x14450c4009c41),(24623,0x50441009e410860),(25639,0x109201a8851084251d44608421084010001),(26909,0x108401008510883100c3108411942010040),(28687,0x68c42108420880200802),(30211,0x1086062442101a43b4021084258001),(30973,0x6c088402a46210842108421084010002108021086a1084210042088428144218060),(33767,0x108a710840109271084210800),(35291,0x100a6108421080190c42ffc0210042),(36053,0x1445006a71128180665180a22d6400d843306003d85ffc8b29146613ff719a73288542d86000c3341a420c6608c806048530d20001c501e2a),(36307,0x4230d45108a3108427b84210822),(37069,0x221084110842008421088302c42108030080232c42108421004210842028423b042108406b8420044010005108021080200842104423ac42428420044101c601000110830100031904258440),(37831,0x10960608426054010a65108421080803402),(39863,0x10802104428344278c4210064108420000010000),(40879,0xffc421ac2260c65108421044250c41008032a442),(41387,0x421804210842109421095510804900425086c0096e),(42403,0x80d1086b1084210842),(45959,0x2210921108021080200bff00840),(46721,0x22010421000210822038421086128042100c0240121086b184c90080559042008420080500c401084208945008420156601420008000000000000),(50023,0x1ac40),(55103,0x200800)]
private def hintRow113 : List (Nat × Nat) := [(2399,0x10040),(3923,0x1086010040),(6971,0x108a0800a0),(9511,0x40),(11797,0x2108011004058c20),(14083,0x1080030040),(14591,0x1c96823680),(15607,0x421b44208840),(19163,0x40103ff1094410802),(20941,0x4410802200401004010940),(23227,0x420080600840108e010042),(25513,0x58101ffd05414a368e0732060518c30308a58c861b8c420c650952b5a56019141180e858c2328169381800054030d406800f),(26783,0x2108421090c1004219bff),(27037,0x28042009a000c400084210822108421080200842108021082052442008401084218004008400000000000),(27799,0x421080300c425944240c22008a01084210842),(28307,0x864108423a080100421044230042),(32371,0x10842108e310c421804208860),(34403,0x400084210065008421080200042),(35419,0x1040884218804108420086c18800),(36689,0x100021004258c021094008042108420040a0888a10822004010100a00442108400044310842004427980d100aa0904238c40600406004008022ffd4000801),(36943,0x842ffc8110842),(39737,0x2e108032b0221082210842008601092b),(40499,0x108035844220c422804010842),(40753,0x421086a189671088310163108031084c00840),(42023,0x421182200842108420080b),(42277,0x20a1088a108421ac01108881080210bff0084020040),(44309,0x1084210842008424ac4251042100221088b10042),(44563,0x4210842108421088b),(48119,0x4210842008420084502800),(52183,0x651a8421080000fff),(52691,0x1086e108021844210802ffc8b014ae)]
private def hintRow114 : List (Nat × Nat) := [(1511,0x1031002058040),(4051,0x4000060),(7607,0x42ffc42),(8623,0x10040),(15227,0x18410882),(15989,0x51042108421084210220),(17513,0x15904210840),(21323,0x22b82208842),(24371,0x840104201084010040),(26149,0x4210842000421084201042601e100842),(29959,0x714ec1a9001096420c8a10842),(30467,0x421040210000),(30721,0x6a239201a8c471bff2c5ae204a0204607360affc72428e1a8c0680464300a35114951ca089d813000b013ff0100400c85019c018003),(31991,0x421084010840),(34277,0x108420204210840108221008110440),(36563,0x4260842108021004210a091092c),(37579,0x1084210842108421084210c40),(38341,0x420a822690414cc42008411046a08842104235852471da41042270fff108420a84208823108201084108842004421084210a001082210442088021044200842108a3088420882020442088421044038c41108021080c50c411082250c4110842100000084210842508401004238000008091016000802),(39103,0x884010c421084200803),(40373,0x121ac420084159c42109464344110842014050084210840),(40627,0x4210822108a3),(45707,0x4210842108222984210840),(46469,0x23141194803948362c20614a33b8d3484664146a00d09090c029085037ff0910bffc8b0190029947038080102348c701a80d290a72340a098d20280a030692312a410c040c0c010e0),(46723,0x108423044010840008e3),(48247,0x514801104200800),(51041,0x80210442108550094410842108421040200442004022800a),(51803,0x4248c01),(53327,0x21c42108ea),(54851,0x4200802),(55613,0x10801)]
private def hintRow115 : List (Nat × Nat) := [(3163,0x8018040),(3671,0x40680c0),(6211,0x20083ff),(6719,0x42),(6973,0x210840),(8243,0x10a82),(9767,0x4210803),(13831,0x180),(16117,0x4202c420144210126103ff00842),(16879,0x2009631080223842),(17387,0x10842),(18911,0xa3108a21004210842),(19673,0x421084210840100a010802),(19927,0x401010078026100a010040),(24499,0x1090309c42108a4100e010040),(32119,0x20c8b1084210042008421084219042),(32881,0x86010421084219040108421004209440),(36437,0x421084290c4274842108420094040c4200800),(36691,0x10bff108831082310802),(37199,0x10842108425144210a0b108021080282842),(38723,0x108640082c28c421a44210013),(41009,0x411084218040107ff108421082210822684421084210842108413d4220044240c0210802680221082210822108420884210822108a70084098c42088601048b013ff104226a44210840108421082209041104410bc0a105a310802008001084268c42108421056000cc3108421080418042380e40084200c40),(41263,0x420884222042108021b40000810),(41771,0x800421088c10842ffc4200842),(42787,0x4010842008e60804201400),(44819,0x401084210040594cb1112a),(45581,0x4249442008422b44241c420b84210820108421084258c4010a8a10bff30402100420044209042108020084002c60108423804110807008022800700000),(48883,0x4010842108420944200042),(49391,0x84010840008420082243840),(51677,0x1bc811b9680cbff58c6a08d240800b2040a29164ffd6c59bff028011940a00c8042c6b028704982b1ac0dffc813a80b),(54979,0x108640100000802),(55487,0x801)]
private def hintRow116 : List (Nat × Nat) := [(751,0x20040),(1259,0x40),(2021,0x100200802010040100401012010040102008004028040),(5323,0x4010040),(9641,0x41dc6080a0220255016851c206012001ca0800a000160380a030020),(11927,0x10963),(13451,0x90c421808010080),(15991,0x4a088411082410822),(20309,0x42ffc0b08841080420882a0d0426044000822088251084210842100420b0421082c108400882210040880220882210022580200802000020080200800008000),(20563,0x4210146108405884010842),(24881,0x4210842108021004218042),(25643,0x421058110c00108024ac42),(28183,0x108421004200840108221084210c42108206004200c40),(31231,0x8221090d504421004210841),(35041,0x1080c48442104832282210840),(35549,0x100a6030031040b10402314420084210842ffc40108421084202c040080210bff10042089230804250c20008401a8040080208040),(35803,0x420888a108411086c108021084210042),(37073,0x22104ab08949108a2510421086000883109c410802),(38851,0x1084238442108423a3ff00840),(39359,0x108a21040100a291a8421084210405),(40883,0x258dc02ac0228c4200842),(41137,0x350485714652300d230e5ffc816a604748a31842451c607b8b038c673c43438c001b4ca1c064181490146a42c032000550fff),(42407,0x41109431084210842108011080110842),(45709,0x328421082210841104425148d10842611a6a10c400842a1041008800000210002),(46471,0x42108411084200c4210840),(51043,0x5804210042108010000261c42),(51551,0x100ac0d0a1108c8),(52567,0x12b108421084210802),(54091,0x42109401080100800),(54853,0x80210947008401084278180)]
private def hintRow117 : List (Nat × Nat) := [(4943,0x68040),(9007,0x2006510800),(10277,0x4269842100421084068040),(10531,0x4010040),(11293,0x10442108021088310842100c010842108201084008000),(14087,0x2210840),(14849,0x228ad38c64524885106520d64ffd8051600194c560e282000000561011a51800060006),(20183,0x4200d65108401080010062),(20437,0x5304110822),(24247,0x8200842108e10884010460),(25771,0x1000a08840800401084110864),(27803,0x647ad0b2404200840),(29327,0x421080d10842108421082210840),(30851,0x42004421084050c4010945100c0108421084a18042),(32629,0x108672aa89108411084221c40105450080210002),(33391,0x2230020086458042),(35423,0x108e010822),(36947,0x22109a5614cb1084121c420804210460),(37963,0x422382010042108421086b20422000c01084000804),(41011,0x4210841109610208310042),(41519,0x1084210865330425bc42254401800a),(44059,0x1088a1082c28c42108421084210003),(46091,0x842104401096122842),(49139,0xc210042108420b400),(49901,0x10841024421084200802),(50917,0x10bff328420884210244108ec0084110813),(51679,0x421084219c4210042),(54727,0x1080c0080200002)]
private def hintRow118 : List (Nat × Nat) := [(499,0x14000040),(2531,0x40),(3547,0x10000),(4309,0x6068c005806018000080001806030160ffc0060020),(5833,0x822),(7103,0x5106050040),(8627,0x691b42210842),(8881,0x10840),(9643,0x20c425a840),(10151,0x70040),(11929,0x1084208000),(13961,0x641082010842410422a8400804208042109890882208c2201020080200002008020),(14723,0x108071084210042),(15739,0x42108041004210840),(18533,0x420804210842108c8),(18787,0x108201084210947),(20057,0x5048a3116349d49ffc8b6994408d60ffc25680e05002040dc368007),(22343,0x42108420042049842180a020000),(22597,0x4210801088425046910893109611814810842109e01086010040),(25391,0x108421a82010840),(26407,0x4200840),(28439,0x4200840),(29963,0x10840108020280200442105440086218802428421084201c0210042108e61000210842109652408310840008021a84200880100401080310842104402814000842101400140200000000000000000000),(32503,0x421096128c421804210840),(34789,0x184401ad80108a02008b52442108620a8421844231c4000842008e321c400084200802008020084203c421086a00842100401084088c405804010842009a000802),(35297,0x42300427c4401a84210802108ec00961008421944270842102231092700107),(39107,0x14310842109631084268842),(40123,0x421084200802),(41647,0x10842088421084200fff10842),(44441,0x10842008830084210980108020080b10885008424b8221084010105008600a8420ac02710020880210a662004d100420484210802328421004200802008010041300000),(45457,0x98c020880323c42008021084210802),(46219,0x3ff10842104801ac40108a30000210802),(46727,0x108421084210bff),(47743,0x10840129811084210420),(49013,0x108421096010442108220880209042108422b4410b0220080209042088420804210804108641084000946108421086a10001018413044200802008411840203c4102842204020300100401004010040100400),(51553,0x1e3727ffffd40495a31b164235436b80338dcf2902a3ac014302423406ffccd01c8a22c8b04c050346f339c0),(52061,0x1084210842108022804300841),(54347,0x108cb0040b)]
private def hintRow119 : List (Nat × Nat) := [(2659,0x4010040),(3167,0x42088c0),(4691,0x8020),(9517,0xffc6a30000810835016081da020160ffd40001e000060),(13327,0x10949108cd10a2500060),(14851,0x108c34ac421084250042),(15359,0x1ac421bc421080233c42),(16883,0x842105451094358da0),(19423,0x80710842103ff),(20947,0x2910842109891096320040101c3),(24757,0x8829042ffc42103ff10842009ca0a842108421b0421902210803108c0108420084000000),(27043,0x108c310bff10040109ca),(27551,0x220088a1082a008201084229042),(28313,0x1084210820108421804210042100831086100580104420084108842598421082009442100021ac4208842108a3008c00a8810a82208c42581640004208842108060896008a401004208c00044420884208820108231002008c22100400884008842700220882210022),(29329,0x24108601084210bff0004110942),(30091,0x108020a8401084200862a804210842),(33647,0x108421084228c4239452),(34409,0x3108420a8121008a0800e10042109e30084200802108620046422c4242c020080241040108851080b10842108c000802108422b46e01442088400082019042080421080218420008401012000000),(35171,0x2a31084210842108cb108eb09002),(36187,0x10bff108a61080001002),(38219,0x108e61084210bff10842),(38473,0x108410ac42108401084250495108aa10841108420096600802),(40759,0x70c42109831084210840),(42283,0x10860018a31084203c02),(47363,0x42108420084210842108431002010842),(48887,0x511a01a247011a029dc770c032b0c5201600b081017ff011e738fff51c03028e6400a300da0090ea00c2e20c20180652398190e402ad632000500c050b0cb518720440a2488a02c12180801b0a02b48640c01014ae00d61600600050d300eaffc061a88160ce320c0a0911238420214a40296071405028a7ffd41014c0380600100609ea023407520040900319ca050163038042a80a0054002883311430806c00d63518017186a010865801040c04021eb180042808b50d6031c6600d400400600eaa03460038808a8301b1432002671403004e00118a501e01a0081988e229c0080a432c851ac609800affc0d28c0b090e32ac03ffc801986050003ffc0400403500e002801500600040701c00000000000000000000000000000000000ea),(49649,0x8842108221080200802),(50411,0x104031006b1084210842),(51427,0x1261004200bff0082a02c00),(52951,0x1083349c42008c0),(54221,0x1404220800010420084200802),(54983,0x420080a)]
private def hintRow120 : List (Nat × Nat) := [(3803,0x2010040),(6343,0x802000040),(7613,0x4210840),(7867,0x40109c0),(9391,0x2004028040),(11423,0x1084210800),(13201,0x4210842110421004210042),(13963,0x2344210040ffc4210842),(17011,0x1084210bff40040),(17519,0x4210842),(19297,0xe3100421086009c411084208822034a41084229c4200823ffc021080210842108420a04008bff1084009442088220882008020080200002008020),(20821,0x10842108ab10802108428800150042108422804000842),(22091,0x10b51402108225008020800),(24377,0x86a0804210842534421000210842100011084210840100025004000800000000000000000),(24631,0x108421084200842108c410842),(25393,0x421084208bff108421002410802),(25901,0x10841108421c04210026105801044220c00),(30473,0x3ff504c42008060087191a0199a979923199631a0248102378ce121460513ff281438914019944404a43854350060203ffffc03),(30727,0x10840108421080210867),(32251,0x4241042108420884210042ffc4270180),(34283,0x199c40080e10864228410104410040),(40633,0x3108421084110802108c348040),(41903,0x42108284144210983108420b44100002),(43427,0x424844210800004aa),(46729,0x42104a11080220cae1084210842104ce180a0),(47491,0x10042088011082010402),(49523,0x2108421082022800),(50539,0xffc4210903100420088a0084211c80),(51047,0x1048d0904202c42108a340c42),(51809,0x108f210a431098e),(52571,0x1080184842ffc42),(55619,0x10802),(55873,0xc)]
private def hintRow121 : List (Nat × Nat) := [(883,0xa008020),(3931,0x10880),(7487,0x427804010040),(9011,0x884210840),(11551,0x4040c40),(15107,0x1080410042),(16631,0x10842501c0),(19933,0x1d7ff218615206e32926584808918141189011a3ffda140d20391837016008dc750544680805b540),(21457,0x16741c42108891048529c42109e11082210002),(22727,0x4010840008021084210842108421004210040),(23489,0x26108401084208a23108801084258000),(23743,0x40108421068210945),(24251,0x4100842108e5104805c4421804000880),(27299,0x100ea5a04000c42),(27553,0x4230c91109a01084210842108421096410030ffc40228421004249c42),(30347,0x68c411089408c421084210842),(30601,0x14610842108421084064c4210040),(32887,0x4210842100221084210802),(34919,0x421804200865108424a080),(35681,0x1e40a3ff1a8a40829300c735114102a840906520fff240a15014d38da342ca450c60639456102320c6a19d405118370e44280e45008351940580c0),(37967,0x421086affc4210842108401084208842),(40507,0x842008251084229042108648100110882),(45587,0x221044210d4200842010220144010000),(47111,0x12758402104421040200842),(49397,0x1084210841598424294510842100400882210040108411004210867),(50159,0x210042028421004200042),(51683,0x410e4108425944200880),(51937,0x288420084248042),(55493,0x2)]
private def hintRow122 : List (Nat × Nat) := [(503,0x4018020),(2027,0x6000000),(4567,0x1004018040),(6091,0x2510040),(6599,0x80),(8123,0x12010040),(10663,0x108612912010800),(11171,0x50d4010842),(12949,0x8842784401044210c42089641082208022580420a4200802008020),(13711,0x4010840),(14981,0x84262160620401004200400),(16759,0x421084200042),(18791,0x1080210842109ec10bff00802ffc4210842ffc42500425140210842108420080b008421080210842100421080210842108420080210042508e83d48a1096410a421104200840101e0008421080210842108402180468042100420084210882108023208a108021088affc02600421084078004108420088c108421080410802008a61080200842108401084010885108421084210842017ff1096403bff10040ffc4200802108c5008ac1080200802108420080e0084239100100423144200842a104210842109841000c200c0100400080200842108021084f1088c10802108e21084210842510040084210842100420104010842108021080d4a8406014024c42108421088810842100421008b12042109441088a032800088d1084210805494b01084200bff10842238400088a480021080210807108401004200842030421084200bff030420084200840108421084210967009861084210842109a010842008421080201802008420080410a45008429904a108401004210804108851080210085008401004210002100420144010802109c7300421090b10042380e030042008401084010802100401080a280041010010002700021000800848009251080b008422ac42038020144200842ffc422bc42700065140202442100020080a103ff0084210802100022004050002302207016010040200020480250040600a0009601020010080009400100910080008400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),(20569,0x110842108421084210842009a00084278dc2),(21839,0x108421084210842),(24379,0x421ac42228420088158042101410084218040),(25141,0x20d66ffc645192b498af5bfff591e820d4768c00495a8000605cc835827179670502261806000e2e501a3394a470060180e0),(25903,0x42108c010143),(27427,0x10343042100421082218442),(29713,0x42200421080250822108401084108042585440a801001c83282220042108e4100421000200001),(30221,0x42008aa1084219ca010022108a01080110842328021004110020),(30983,0x4208c426244229840ffc4210842),(32507,0x4200842040421096810842),(34031,0x108421084200860),(36317,0x1084208842008420ac2009075088014044208c4210840080421084210842088a31a9411006a10022108422ac4523002100201084208042108221044208c421084208842108421092a108421084252c401008040c420882200824090421003210842080a33a8421084251187108421080402c00),(36571,0x58c64ffc0279840),(37841,0x1084210842108201088510840108221086a10842),(38603,0x108400a4221084209042008406a4a108802),(39619,0x42102044ac427124e10802108020800250000),(40127,0x421084261c4429c4250c401084244802),(40889,0x1440190aa25a322ca3191a3501a072069305430100438c6120c832ac0420d836a06a70d0021d44324a450fff5900c080c008c6f09165a14015a080280c0),(41143,0x842104421084210800),(41651,0x1084210842100021084201c4210840),(42667,0x421004210842095871082000842),(44699,0x884210bff10841028421000322c420040000801),(48001,0x420804638402104421046e108424a802108651082209441188a4194421084220c271a820088420884110442108eb109451044210042100411800200805004413844100842008a10084110842104e1100410084100000),(48509,0x3146c108c808842),(50287,0x198420884210bff),(51049,0x4210800008411080208c04198021080a),(52573,0x822538421900110006100cb100800084210840),(54097,0x1084209c42108424544212c4242c02)]
private def hintRow123 : List (Nat × Nat) := [(631,0x20020),(2663,0x10900),(5711,0x821804010080),(11299,0x10842001a0),(11807,0x1080210040),(12823,0x4218065),(13331,0x1098a20442),(14347,0x2a04200022),(17903,0x40108421084250180),(18157,0x42108400049310042ffc600004200c05),(18919,0x4200822100421086500040),(19427,0x42109a51082300400),(20443,0x3284200842),(23237,0x42108021804c1084261040108651080159042108400080200000),(24253,0x21088e109220100228c40),(25523,0x4200842594421ac60108424ad68),(26539,0x108ea1080250c4210842),(27301,0x421b0220404210861104221086a4ac42108402804210855108420bc4108c421042210bff20c222c1c110440100461086d1084250c42590401096510060088421804209423088ec00880080c01084210bff0880810022088221002c19c40100020a54008c240944008c400802008000),(28571,0x4270c421084010402),(29587,0x22090201b180108400804210844),(30857,0x1084210842109661090310842108400084210040),(34159,0x1044208911108421080200803),(34667,0x10803108421044240c02),(34921,0x1096a10842108421084210042108420a14e40c42505832b0220096810840188421044258011),(35429,0xa080623042108ac108a0100428818351040),(36191,0x421284210842108411082202842104402b042088e058000),(37969,0xb4861084242d2551c4210bff10801108421004210840108421088e1084210a4810442108403b1641084010842108e11080a),(39239,0x10862108424b86a08042108427906010842),(40763,0xa80210842108421084249042108421084210042),(42541,0x10a220144201c8610842009841080209442504401084210842008421082210862780401004210802234406020000840180421084210ab3101a01000a00840),(46097,0x311491ad40504692b5693b3ff2208a28c611b9a54848019d832a831002618248050c8d1908b34c803a4040ac03004a8021204cbff1806000481705070158028000),(46351,0x108421084210842008c1108cb100b5234222a0420002000802),(48383,0x6c5a4861c042108a6),(50161,0x4210842ffc42008421093500860),(50669,0x42109851084110822108621084210822104221042208042108223840210842300421802368c4110422108201084299c0c00c4228c4200c420184210802107ff380403b84200802109e60346e0084160401004010000000401),(50923,0x4b00c0b19402),(51431,0x421080202800)]
private def hintRow124 : List (Nat × Nat) := [(251,0x10040),(2537,0x1004010020101406000010000080401004010020),(2791,0x5004000080),(3299,0x2010020),(4061,0x1fff02ce06008050220203ff18140),(5839,0x40),(8887,0x1084008042),(13967,0x10842),(14983,0x1086560200),(18539,0x108401018100000),(20063,0x6e20c41),(21587,0x42088e41002029840400e0),(27683,0x180e560cc12b1c501de00a58608de3083ff00d003acaa7054b44c0832c0370068ffca6ffd0901c6a0307568c06681688180c02fff029250294008c036186b018660140952141339c358d0501d033b5c3180070186d584011940efffff33ce351daa2ac0100c074240c1d14000ca3004231b1a01840900c711ac0828da12a1405040500c601a8016a160780a303da00346a4306a50006ffc2850fff380ca00de00280a2b4203806d18403fffff32d81020aa88009a80011bc0f034ee60d80301cc0300e99c67028c70a80a018a3014080040a1ac0e28140699031814758cab68e0300c0d1980370d403a06930ce0036676a0033afff184201d3ff41c66ffc2a50060194ac50c014a8602a92a1a9a001da0329615000a01d6058c206c0aa48c2500c200180e880a053fff50160681405800118143034602a8a074060180604280b7000c6000b181c602c034814168068180d4500034d00500c06534060316050003038603016600c0300c6508003080a002c05080601800c00d60180a000c605012002c000000000000000000000000000000000000000000000000000000000000000000000000),(29207,0x60510c750c4230140),(29969,0x1040100842ffc227102210042108420804110841109a308842108020892321c2423481504041084219002108a3105c2108221040129022189c8100222084290c8a1082360042000020884210840130420884209c221084228c2208140089037004008822000220804218040088420bc22),(30223,0x108c11000450042100c2ffd616c04200bff),(36319,0x203ff108420082251002),(38351,0x1030b8421084232d431084210864),(39367,0x210841105831104289c4010802),(41399,0x84210842100421002a10820),(41653,0x184c3108241080108842108021084018402100421084210823088301084210842108242c00d10442104a01084219842080421084210802008421084210842100421042210822109a11096410841101404a842094420886b04042108221082230842108421080200c0210bff10885108420084010042100420080810203020001084210840),(42923,0x42107ff20c2410841),(45971,0x42108424a8421084210a4300c02),(49019,0x4240e40108420044260c4208002),(49781,0xe251425108420084250c453880210800),(50543,0x180108031818f02840),(50797,0x3a84200842008411084210880),(52067,0x6c8421000202802),(53591,0x1084210800),(55877,0x2c0e)]
private def hintRow125 : List (Nat × Nat) := [(379,0x4010000),(887,0x1602006010040),(2411,0x4010040),(3173,0x20),(4189,0x8401000000040100401004010040),(4951,0x1e0),(6983,0x401004030040),(10793,0x109c2880421044010002),(11047,0x421004210060),(13333,0x100221082050040),(14857,0x10802109e38806410842),(15619,0x6d),(16127,0x4210a03108421080038442),(20953,0x2210841109231084210442004020a0421086410822108420b0420084010840108420884012800080001084208843088420806b0b04001002089e010023000000802008020080000802008020),(23747,0x2220042104401004210800),(24763,0x421084130042),(28319,0x421008c1040210842624e4),(30859,0x8843088421084290c02100427908e),(31621,0x100a400442ffc4210040),(37463,0x10bff1bc651088a108a110803),(43051,0x42104420cc4223962108cd190421080010002),(45083,0x5204262402098400086600842),(46099,0x4210861ffc22),(47623,0x2210842100421004209042108421004222801),(48131,0x222004219402101b110842),(50671,0x9c44244210842100420b802),(51433,0x1a00044200c0210802184021084240002108421084210a501000000000),(53719,0x430080100802),(55243,0x5)]
private def hintRow126 : List (Nat × Nat) := [(1523,0x400004010020),(2539,0x1004010040),(10159,0x108420084200040),(10667,0x10442100a2),(10921,0x231084268963a804058000),(14477,0x5048a200e508080200a071c60500002822408144),(14731,0x10963108a0),(16763,0x6072c420084110800),(18287,0x108420880200842),(19049,0x42109481084201042587ff10822108401044210880),(22097,0x42008a402c4210022508c41080428c20108404004260c0200802100400000000000),(22859,0x421080258c8310842108425884010bff),(24637,0x42034421084210840108425044220842),(27431,0x40108420082210840108421084210943),(28447,0x4232bff00c42),(32003,0x1007058042180422004210840),(34543,0x5182225402681631006010802),(35051,0x190021084210992088e469042),(35813,0x311a05c440081c61080a108421004210842120421044259842),(36067,0x108421084208841),(37591,0x108421094410842ffc00),(39623,0x4208050108c33044210840),(40639,0x42008420314550824100021084210440),(41401,0x42006041080250c4258c0210040108025888310040018421002a1096003c0210842108430082210842008420084203bff1084210944108400080201442108ed1080200000),(45973,0x184ea18506218aa08c06219432382bffc812b9661b99418104190723280c005402a4ab0b14904c0a390086c08a2b8031b3ff00caaffc241a0c720c203280a020015006f),(48259,0x10840108221000a),(48767,0xa1109436a0425856508842),(49783,0x4210802109c0),(50291,0x100020080b02840),(51053,0x4108420204220c42108aa1a442108420086b0104210842190011084d10002108a30044208000000000000d),(51307,0x4421080210862)]
def hintedAxes : Array (List (Nat × Nat)) := #[hintRow0,hintRow1,hintRow2,hintRow3,hintRow4,hintRow5,hintRow6,hintRow7,hintRow8,hintRow9,hintRow10,hintRow11,hintRow12,hintRow13,hintRow14,hintRow15,hintRow16,hintRow17,hintRow18,hintRow19,hintRow20,hintRow21,hintRow22,hintRow23,hintRow24,hintRow25,hintRow26,hintRow27,hintRow28,hintRow29,hintRow30,hintRow31,hintRow32,hintRow33,hintRow34,hintRow35,hintRow36,hintRow37,hintRow38,hintRow39,hintRow40,hintRow41,hintRow42,hintRow43,hintRow44,hintRow45,hintRow46,hintRow47,hintRow48,hintRow49,hintRow50,hintRow51,hintRow52,hintRow53,hintRow54,hintRow55,hintRow56,hintRow57,hintRow58,hintRow59,hintRow60,hintRow61,hintRow62,hintRow63,hintRow64,hintRow65,hintRow66,hintRow67,hintRow68,hintRow69,hintRow70,hintRow71,hintRow72,hintRow73,hintRow74,hintRow75,hintRow76,hintRow77,hintRow78,hintRow79,hintRow80,hintRow81,hintRow82,hintRow83,hintRow84,hintRow85,hintRow86,hintRow87,hintRow88,hintRow89,hintRow90,hintRow91,hintRow92,hintRow93,hintRow94,hintRow95,hintRow96,hintRow97,hintRow98,hintRow99,hintRow100,hintRow101,hintRow102,hintRow103,hintRow104,hintRow105,hintRow106,hintRow107,hintRow108,hintRow109,hintRow110,hintRow111,hintRow112,hintRow113,hintRow114,hintRow115,hintRow116,hintRow117,hintRow118,hintRow119,hintRow120,hintRow121,hintRow122,hintRow123,hintRow124,hintRow125,hintRow126]
end Axis398.HintData

namespace Axis398
namespace Hint
open OMA.S_oeis_a398603

def row (t : Nat) : Nat := ((HintData.hintedAxes.getD (t%127) []).lookup t).getD 0
def rule (i : Nat) : Inert × Nat := HintData.hintRules.getD i (⟨19,by decide⟩,0)
def cut (p v high j : Nat) : Nat :=
 if j≤high ∧ v%p=0 ∧ v%(p*p)≠0 then j-1 else high

def side (rule : Inert × Nat) (right : Bool) (A D high : Nat) : Nat :=
 let p:=rule.1.val
 let s:=D%p
 let u:=((A%p)*((rule.2 >>> (8*s))%256))%p
 let j:=if s=0 then 1 else if u=0 then p else if right then p-u else u
 let value:=fun j => if right then A+D*j else A-D*j
 cut p (value (j+p)) (cut p (value j) high j) (j+p)

def reject (t k h : Nat) : Bool :=
 if h=1023 then false else
 let A:=t*t
 let D:=924*k
 let l:=min 30 (A/D)
 let r:=min 30 ((3131438992-A)/D)
 decide (side (rule (h%32)) false A D l + side (rule (h/32)) true A D r < 30)

end Hint
end Axis398



namespace Axis398
open OMA.S_oeis_a398603

theorem mod4_factor {a b : ℕ} (hc : a.Coprime b) (h : P1 (a*b)) : a%4≠3 := by
  intro ha
  have ab : b≠0 := by
    rintro rfl
    simp at hc
    omega
  have aa : a≠0 := by omega
  obtain ⟨x,y,hxy⟩:=h
  have H:=Nat.eq_sq_add_sq_iff.mp (⟨x,y,hxy.symm⟩ : ∃x y, a*b=x^2+y^2)
  have ex : ∃u v : ℕ, a=u^2+v^2 := by
    apply Nat.eq_sq_add_sq_iff.mpr
    intro p hp h3
    have pr:=Nat.prime_of_mem_primeFactors hp
    letI : Fact p.Prime:=⟨pr⟩
    have hm : p∈(a*b).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨pr,dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors hp) b,mul_ne_zero aa ab⟩
    have nb := (pr.coprime_iff_not_dvd).mp (hc.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp))
    simpa [padicValNat.mul aa ab,padicValNat.eq_zero_of_not_dvd nb] using H p hm h3
  obtain ⟨u,v,e⟩:=ex
  have test : ∀ i j : Fin 4, (i.val^2+j.val^2)%4≠3 := by decide
  apply test ⟨u%4,Nat.mod_lt _ (by decide)⟩ ⟨v%4,Nat.mod_lt _ (by decide)⟩
  simpa [e,Nat.add_mod,Nat.pow_mod] using ha

def isBadFactor (v p : ℕ) : Bool :=
  decide (p%4=3 ∧ v%p=0 ∧ Nat.gcd p (v/p)=1)

theorem isBadFactor_false {v : ℕ} (hv : P1 v) (p : ℕ) : isBadFactor v p=false := by
  unfold isBadFactor
  rw [decide_eq_false_iff_not]
  rintro ⟨hp,hd,hg⟩
  have he : p*(v/p)=v:=Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hd)
  exact mod4_factor (show p.Coprime (v/p) from hg) (by rw [he]; exact hv) hp
end Axis398

namespace Axis398
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hintExceptions : Array (List (Nat × Nat)) := #[
  [(3219269274,0x1ac0000056dc7),(3506057858,0x25c000005fe27),(3506090990,0x4c0000041e61),(5283791211,0xbc000014be41)],
  [(3523539,0x122c0000000020),(3464482219,0x14c0000082dc8),(3464486988,0x5c000003bee1),(3760334915,0x1b26c0000046c45),(3983430241,0x11f0c000000aca3),(4156971641,0x11c00001a8ce1)],
  [(3219274296,0x316c0000004cc3),(3776632346,0x4c0000038e64),(3786792324,0xac0000241e04),(4553572224,0x317c0000004c85),(5219218200,0x4c000005bce3)],
  [(3552856560,0xac0000167d6a),(3786819684,0x31c0000077e82),(3856445829,0x13c000003bea2),(3895235369,0x14c00000ddce5),(5709581590,0xac000178ac66)],
  [(1853099370,0xbc000003eea3),(3401447086,0x9dc000096ade3),(3506071667,0xac0000052dc5),(5989382586,0x1e7c01)],
  [(4753579569,0x10c000004ce63),(5524236415,0xbc00150b5d45),(5545294311,0x4c000007cda3)],
  [(1801355471,0x4c0000073e67),(2339222367,0xac0000469e43),(2513266269,0x14c0000497e83)],
  [(3526865514,0x893c000000ac2f),(4459372682,0x4c0000f73e61),(4753574551,0x4c0000056ee5)],
  [(4644468366,0x14c000008cea9),(4725613905,0x4c0000172e64),(4852413332,0xec0002071d63),(5398155604,0xac00006b8e45),(5954140684,0x973c01)],
  [(2135648318,0x4c0000052f43),(2252462212,0x34c00005fce85),(3128180630,0x10c00016cae21),(4415734326,0x5c0000041ee4),(5164223354,0x4c00000b9ec1),(5258070748,0x61dc05)],
  [(500573577,0x50bc0000000020),(3366421548,0x4c000003bd22),(3569561370,0x11c00000ced42),(4098693215,0xac000006ee04),(4986820822,0x5c000004cc62),(5720440610,0xec00001f3d87)],
  [(3128183393,0xec0000340e01),(4725640012,0xbc00000a4da1),(5150685922,0x5c0001a05dc6),(5258012016,0x28c00001f6de4)],
  [(1530824916,0x29c00001d2e42),(2123412071,0x13c000003be46),(3353562318,0x236c000000bc67),(3987940722,0x5c00005ded21),(4010291770,0xbc00005abdc2),(4564428988,0x34c000003ed44),(4568313966,0x14c0000043c81),(5461201035,0x51ac0000ab8de1)],
  [(5720410493,0x5c000059bee1),(5839521539,0x29c000005fd86)],
  [(1530816384,0x4c00000cee66),(2305325578,0xbc0000a51ec1),(2320941543,0x4c0000037e64),(3128219540,0x4c000006be61),(3177254649,0xac0000236e63),(4575071641,0x19c000005bd81),(4753644587,0x10c0000059e01),(4805609368,0xbc0000113dea)],
  [(4096469360,0x5bc07),(4472269572,0xec000005edc8),(5668225085,0x1fc000009dd83)],
  [(1584002282,0x27dc0000000060),(2461288948,0x10fc000004cc2a),(2497653326,0x1ac0000728ec1),(2600267397,0x46c0000088c22),(2991473738,0x13c00000a0e28),(3308550994,0x4c000025de63),(3464477716,0x14c0000052e63),(3611617681,0x5c000004cd43),(3786750923,0x13c0000074d81),(4846955345,0x4c0000068f81),(4852336534,0x20c000124ae05)],
  [(1530815634,0x25c00007c3e21),(3464533941,0x4c000003ee0b),(3685118012,0xac0000068e04),(3901177306,0x4c00000cde65)],
  [(2197577557,0xcac0000005ce2),(3063808928,0x11c0000176e08),(3415294519,0x97c04),(3723764734,0x41c000000ec25),(4883094327,0x5c00010d5ec2),(5489229709,0xbc00000a1ca1)],
  [(1916144059,0xddc000000ac6b),(2168426920,0x10c000004cf41),(4748188354,0xec0000077d43),(5461187488,0x10c0000082d48),(5503236765,0xec0000043d08),(5994338094,0xac0000196caf)],
  [(2320937031,0x4c000003ee61),(2594927376,0x1b7c03),(2840951050,0x2fc000018bd65),(3872187813,0xbc0000077e45),(3878059958,0x43c0000010c61),(3969862706,0x31c0000593e41),(5143451609,0x5c0000769ee5),(5258050679,0x4c00006d1e63)],
  [(2164307259,0x20c0000532e83),(3786792343,0xac0001fc4d41),(5398148840,0x1fc0000704e02)],
  [(3760820621,0x22c000003ee05)],
  [(2123410827,0x4c0000142e67),(5524257266,0x4c0000385e61),(5891971513,0xbc0000cf4d66)],
  [(1530820661,0x22c0000097dc1),(2297009456,0x6fdc00000d1c82),(2392618368,0xac00000e5f41),(2446138094,0x8cc000000bcc1),(3448916477,0x4c0000188d21),(3821817137,0x1fc0000361ee3),(4564433518,0x4c0000263e43),(5720430584,0x4c00000cae26),(5951611122,0x28c0000056c23)],
  [(3316280046,0x10c000007cee8),(3464566579,0x2cc0000041ec1),(3786763482,0xec0000ab8e89),(4796073136,0xac0000187d61),(4852359133,0xac0001090e08)],
  [(2180574072,0xbc000098ed86),(4233344691,0x4c00005fcc62),(4280388617,0xec0000109e24),(5839519544,0xac00003fbc64)],
  [(3786817700,0x5c000016aee1),(4321115376,0x179c09),(5531310370,0x4c0000079cc9),(5720409754,0x1fc0000457e61),(5896765868,0x17cc01),(6181222913,0xec00029a4de2)],
  [(1530817653,0x4c0000077e64),(3401455895,0x14c000006dd89),(4107464177,0x7c0000220ca3),(4312226212,0xac00001d2ce6),(4428639259,0x5c0000074e23)],
  [(1853095881,0x19c00006b8d41),(1922266963,0xec0000068ec8),(2570418992,0x4c00000a0ea5),(3092473139,0x1861c000000ad07),(3386502320,0x38c00000f1cae),(3533704282,0x17cc0000013c47),(3573228499,0x7c000006df61),(3863860395,0x5c00000f7e81),(3926905320,0x4c00000b9e62),(4900727590,0x11c0000844f41),(5258079302,0x379c02),(5531264439,0x4c00000ddc64)],
  [(2392575704,0xac0000041e66),(2420610145,0x623c00001c9c63),(2647755858,0x109c000000acc1),(2733157102,0x2fc0000103e21),(2756877606,0x10c000100fe83)],
  [(164669083,0x1b4c0000000060),(1762096837,0x278c000004ccc1),(1904410574,0x1fc0000167e45),(3419330612,0xbc000040af24),(3786787333,0x4c0000037d61),(3913573206,0xbc000003bde5),(5222751807,0x106c0000565c63),(5736024217,0x2fc00003b0d83)],
  [(2723641945,0x20c00004eefc1),(3128217801,0x5bc00004f0cee),(3901152723,0x11c00000b9de4)],
  [(212359085,0x989c0000000080),(740267807,0x1c4c00000f2c61),(2133129557,0x11c0000092ee1),(2861959763,0x4c0000037e61),(3812548971,0xec0000038c6a),(4098657596,0xec0000f4de05),(4244252405,0xac00003a1e03),(5398133792,0x19c000005be01),(5618040665,0x6d3c000000bd07)],
  [(3537951960,0x34c000032cc82),(4174572547,0x1aec0000014ee2),(4644473914,0x2fc0000155d84),(4753586124,0xac0000124ec2),(4883543382,0x25c00004a5d82),(5252652687,0x4c0000e48d61),(5682525829,0x20c000063ac81)],
  [(2662661749,0x11c0000284fa1),(3411153287,0xec0000169e41),(4788637271,0xac000006bc26),(5363159203,0xac0000052cc4)],
  [(3506126919,0x4c0001735e65),(3632194681,0x43c0000469e88),(5285138364,0x22c000013fde4)],
  [(1530822682,0x28c0000095e41),(3506067182,0x4c00000ece61),(4459353385,0x1fc00002c8e05),(5592714016,0xec0000103de4)],
  [(3248930735,0x13c00000f5f03),(3366437891,0xbc000005ff63)],
  [(1621958023,0x4eec00000000a0),(3464572868,0x46c01),(3740025790,0x19c0000133dc3),(3786750695,0xac000123de62),(3786774540,0x5c0000d63ee6),(3969879291,0x4c00000b3e62),(4578503087,0x28c0000effda2),(4601060959,0x5c0002000de1),(5251024455,0x19c0000619f82)],
  [(2862003946,0xec0000043e42),(2897074670,0x185c01),(3464485772,0x5c000003bee3),(3605543003,0xec0000037e4b),(4690372282,0x34c0000041e22),(5110880363,0x5c0000cacf23),(5951642011,0xbc000071cc29)],
  [(4706187291,0x59c03),(4753637586,0x4c0000172ec5),(4793575451,0x10c000004cd43),(5483103826,0xbc000003ec63),(6117550502,0x5c00001aec62)],
  [(3320738074,0x1ac0000038c86),(5398132044,0xac00000f5e63),(6117492271,0x11c00002d5c23)],
  [(4910234229,0x5c00004b7e43),(5477020341,0xec000216de03),(5531237345,0x10c0000074e63)],
  [(2265323236,0x7c000004cf81),(3786781573,0x14c000008ee87)],
  [(1530814407,0xac0000095e48),(2446870282,0xbc000006bf43),(3649793555,0x7ac0000007c21),(3926913619,0x4c000003be61),(4459389035,0x4c000008ce61),(4776430649,0x5fc000000ecaa)],
  [(4098698020,0x4c0000adee68),(4883604638,0x13c00006dae01),(5411927259,0x5c0000037cc1)],
  [(3471483659,0x10c00001fdd24),(3552896764,0xbc000007ce42),(3786812198,0x1fc000008edea),(4005148564,0x74c01),(4870703239,0x10c0001517c6b)],
  [(3464513892,0x5c0000844ee4),(4725641806,0x48dc02),(5258052464,0xec0000886e27)],
  [(1530823196,0x1eec0000025c50),(1853091885,0x4c00000b8ec1),(2210399923,0x2cc0000043d43),(3219288901,0xec000018ad21),(3308577131,0x13c000005fdc2),(3940656626,0x4c0000856d61),(4725605663,0x5c000019fde8),(5524283396,0xbc0000188de8)],
  [(3538397,0x173c0000000040),(5086292162,0x4c000007ce61),(5508907137,0x11c0000113d42),(5720409526,0xac00001c7d67)],
  [(206787656,0x46c0000000100),(1257626013,0x8cc0000082c21),(3901107562,0xbc000009de25)],
  [(2126326472,0x9ac000000bc46),(3115346541,0x5c00000fee03),(3560792476,0x7ac0000005c22),(3786810697,0x28c0001b5ce81),(3926876478,0x14c0000122e07),(5537129077,0x10c00000f1ded),(5839587089,0x20c00003d9c88),(5940554098,0x4dc08)],
  [(2109877188,0xaac000000bca3),(4126928499,0x11c000007ace2)],
  [(3128203265,0x4c0000043e64)],
  [(1530815421,0x4c00007eee62),(1530823202,0x4c00000b3e66),(3026529692,0x5b3c000000bc47),(3464549792,0x5c000033aee4),(3581991939,0x5c000007cf21),(3610309257,0x5c00000d1e4a),(3895995449,0xac0000b9fe83),(3980705188,0xec00000f7e81),(4472301740,0xec00013eee02),(4725628259,0xbc00003b0de8),(4903198962,0x1c4c000000bc21),(5358373657,0x14c00000a1c24)],
  [(4169608793,0x59c00002c0cc7),(5829576209,0x22c000004cea5)],
  [(3464512144,0x34c0001393ec2)],
  [(4017078354,0x4c00000cde63),(4444192755,0x3b0c0000004c22),(4753622794,0x5c0002377ee1)],
  [(1467762719,0x1ac000024bc61),(2142609853,0xac000048af43),(2294920669,0x29c0000056e25),(3752892321,0x5c000008cce6),(3863851389,0xbc0000046ea1),(4146091602,0x11c0000187d26),(4322228844,0x4c000005ee02),(5258036411,0x1fc00002a4e02),(5363160482,0x1fc0000671da4),(5398192803,0xbc0000a9cd84)],
  [(2497679223,0xbc0000586ec2),(4932571740,0x28c00004c9d02),(5489239038,0x14c0000cacd82)],
  [(2282290853,0x4c000008ce62),(4098688999,0x13c0000155e02),(5400412900,0xbc000006bf05),(5699394813,0xbc00001a0e06),(6068000110,0x28c0000038e81),(6192391443,0x106c04)],
  [(507287628,0x118c00000000a0),(1710740511,0xacc0000004d01),(3043519136,0x5c000031cee1),(3443452496,0x11c00001f6c2a),(3464534488,0x13c0000038e21),(4937150735,0x19c0000092d61)],
  [(1897161475,0x2b3c0000046c22),(3464504620,0x22c0000539de2),(3708815470,0x4c000006dee4),(4290513492,0x5c0000043e64),(4396082586,0xbc00008cce03),(4725623498,0x4c00000d7e65)],
  [(2913503397,0xbc0000046e45),(4538460078,0xac0000149e89),(4771257558,0x79c02),(5195021611,0x14c00025c3dc5)],
  [(2123384263,0x13c000004ce41),(2497668184,0x20c000013ae42),(2863767246,0x5c0000059ce2),(3308535732,0x13c00000a0de6),(4741383790,0x4c000003eea5),(5398217658,0xec00000ecd28),(5825538381,0xbc000009aca4)],
  [(2320907961,0x4c00000e3e63),(3177232362,0x2fc00002dec83),(3401483794,0x11c000007ce66),(3926884524,0x2fc000006ee42),(3926901341,0x4c0000457e64)],
  [(2123392548,0x13c0000d9ae0c),(2621990243,0xbc0000a0fee1),(4753615524,0x20c000006bea1),(4777353598,0xec0000656de9)],
  [(2063281312,0x5c0000917dcb),(3175254735,0x7ac0000010d25),(3192596074,0x38c0000992c83)],
  [(1028413835,0x20c00000c4dc7),(2123389789,0x25c000004cde1),(2471219816,0xac00004f0de5),(2497649363,0xbc00000a0e83),(3128203782,0x4c00005e6e67),(3786794148,0x5c0000046ee3),(4620522274,0x4c00000b5e07),(4876123857,0x5c000017cd01),(5734659568,0xbc0000038e06)],
  [(1530819201,0x4c000098ee62),(2056598941,0x163c0000000060),(3287576735,0x278c00000a1c62)],
  [(1748042885,0xbc0000118fc1),(3464513413,0x23bc0000056cca),(3471548943,0x37fc000000ec89),(3821779785,0x11c0000095d69),(4459384292,0xbc00002c6e43)],
  [(425725188,0x3bc0000000040),(1530820960,0x10c00003c2db0),(1748027073,0x4cc0000004c21),(2861961810,0x4c000007ce62),(3901175353,0x25c00003d3de9),(4122373119,0xac000004cec3)],
  [(2051795055,0x3d4c0000019d22),(2497659407,0x4c0000fb6e0b)],
  [(1075476591,0x10fc0000028c21),(2012923188,0xfec000002fc61),(3443547135,0x4dc01),(4339150526,0x4c000004ce65),(4725568038,0x95c0000013c8e)],
  [(1748066483,0xd6c0000000080),(2546687992,0xbc0000056c22),(3464494341,0x5c000074fee2),(3786767548,0x20c000005fea5),(4262524243,0x25c0000131e22),(4339159312,0x1fc00000bbdc5),(4486495810,0x29c0000110cc2)],
  [(2913501903,0x4c00000b9e61),(5283779741,0x4c0000146e69),(5720424612,0x5c0002b3dee2)],
  [(1916157169,0xbc000025ae44),(4989343188,0x1ac0000268de5),(5456743089,0x1bec07)],
  [(2869436094,0xdcc000000ec65),(3089575895,0x14c000006de05),(3786792400,0x34c0000b74e87),(3858616301,0x46c0000013c81),(3926872739,0x10c000003ede2),(5446983206,0x4c0000395e61),(5933793439,0xbc0000935ce1)],
  [(2866744120,0x5c0000c08ee3),(3464484556,0x13c0000392d82),(3786829298,0x14c00000d6e81),(3901182388,0x4c0000041e65),(4247849030,0x5c0001be0f01),(5141852547,0x10c000016cfc1),(5398228716,0x1e7c06)],
  [(1530819462,0x13c000009ddc7),(3128206554,0x4c00000b5e63),(3933944164,0xbc0000c31de5),(4098627774,0x2fc00000aada3),(4133233395,0x368c0000226c62),(4790185484,0x13c00000b5d66),(5611965759,0xac0000232d41)],
  [(1853101706,0x5c000005eee3),(2466717641,0x5bc000000ad8b),(3708800930,0xac000087ee82),(3895955064,0xec000058ce01),(4753679794,0x4dc01)],
  [(150700231,0xf5c0000000040),(2241633141,0x4c00000ecf21),(3366401791,0x37c0000088c81),(3426553188,0xac0000041e01),(3698462994,0x5c000031dee4),(3776637446,0x7c000013ade2)],
  [(3315359687,0xac0000fa1ea3),(3471495241,0x2fc000003bea5),(4201788777,0x6bc03),(5080427078,0x10c0000f88ca2),(5655835542,0xac00001bec41)],
  [(3786808721,0x13c000013fe26)],
  [(150652544,0xb5c0000000120),(2913514713,0x4c0000146e66),(3464481801,0x22c00005efe02),(3786766303,0x4c00000b9e81),(4098655891,0xac0000545e01),(5157082982,0x1fc00000b3d43)],
  [(425698094,0x3bc0000000080),(3786774838,0x5c00002d5ee1),(3786791153,0x1fc000019fe61),(4291923633,0x4c00000fee68),(4575328737,0xac000003be44),(6035678614,0xac000016ff81)],
  [(2518746433,0x5c0000097f83),(3926891071,0x4c0000052e66)],
  [(2642984406,0x4c0000effe63),(4714269287,0x25c00000c4ee3),(4788646862,0x4c00017d8c69),(5238395188,0x10c0000302c47)],
  [(669084514,0x13fc000000bc43),(2320930323,0x232c000000ac6e),(4069347880,0x97c01),(4480390751,0xac00000f2e4c),(4753602996,0x22c000008cd84),(4998807657,0xac0000079ca1),(5283774232,0x31c0000043e04),(6100544547,0x1ac0002d9bd02)],
  [(2603447641,0xec0000f2ff22),(5086312533,0xec0000043da1),(5413796249,0xbc000004dd26)],
  [(921302870,0x56c000000ac41),(2607055767,0x4c00013acf23),(2703080084,0x10c0000041e22),(3639645671,0x5c0000068ea4),(5283821422,0x1fc0000122de1),(5503275491,0xbc000007ccef)],
  [(1509851938,0x1fc0000073fc1),(1706009944,0xac0000056fa1),(2138991470,0xec0000056e82),(4578423071,0xbc000027bd21),(4753675538,0x14c000019fda7)],
  [(2913499912,0x19c0000052e41),(3032594392,0x14c0000421ec4),(4038792901,0x4c000003ee41),(4444221655,0x20c0001202c87),(4753645670,0x7cc01),(5026636784,0x4c00007e5c21),(5258073844,0x3ec03)],
  [(1530813452,0xbc0000088e01),(1990730792,0xbc00006e0d85),(5489277475,0x20c000019fd03),(5710912734,0x4c0000142ea1)],
  [(542389258,0x41c00000000e0),(1853103226,0x1fc0000538de1),(3464502644,0xbc00004a5dc7),(4017109013,0xbc0000bd5e47),(4478128243,0xec00000f5dc3),(4703892452,0x340c0000004cb4)],
  [(2180583429,0x22c0000043ea2),(3699284782,0x4c000027ae62),(5157000665,0x2cc0000068f63),(5575372987,0x1ac00003b6c8b)],
  [(4374379403,0xbc0000073dc5)],
  [(2890440547,0x19c0000196f42),(3448960978,0x5c000005eee4),(3577986022,0x4c0000302ee2),(4753572634,0xbc0000077e05),(5446955616,0xbc00000ece23),(5465949790,0x88c0000005c29),(5524252321,0x4c0002be8e63)],
  [(1245375755,0xb3bc00008b6cc1),(1530826007,0x4c000003be66),(3128219123,0x13c00000e3e45),(3443506247,0xec0000097e87),(4339185440,0x42ec01),(4720172818,0x14c0000581e04),(4817095213,0xac0000043ce3),(5413751580,0x41ec000005bca2),(5887660413,0xac000009acc3)],
  [(3619822955,0x106c01),(3786755274,0x5c00002feee7),(4753598740,0x11c0000113d61)],
  [(2320911761,0x4c00020cce63),(2882975308,0x3b0c000001acc2),(3901115895,0x4c0000196e62),(4102017048,0x4c00012c4e81),(4327854298,0xac0000248e03),(4742818542,0x28c000011fde3),(5363148476,0x19c0000248e21)],
  [(2659950263,0xe3c0000011d21),(3464503404,0x5c00003c2ee4),(3681681405,0x10fc0000e7ac85),(4098690797,0x10c0000046e02),(4725552755,0x5c0000118e05),(5664807807,0x7c000017cec7)],
  [(1887066546,0x3bc0000000040),(3308528240,0x4c00007e5e61),(3464483074,0x5c00001c9ee1),(3681742148,0xbc00000d1f02),(3969845470,0x4c000006de68),(4459373280,0x31c000005ee08),(5398127085,0x28c00001a0ec1),(5753624409,0x37c000000acc3)],
  [(2308482244,0xbc0000043e41),(2861999743,0x4c000003ee66),(3464539048,0x1fc0000082ea5),(4725608479,0x4c000013fe62),(5720418114,0x2cc00000a0dc1)],
  [(2242948153,0x203c0000010c2e),(2913512474,0xac0000584e01),(4344565129,0x13c00002b3e41),(5487686146,0xbc0000149ca2),(6103268666,0x4c00002e4c22)],
  [(2252431185,0xcadc0000052d26),(2777703654,0x214c0000005c84),(2913521260,0xac00003a3e21),(4176620528,0xec00001b4dc4),(5070674245,0x5c000003eee7),(5086290461,0x29c000032eda4),(5405144295,0x10c000007dea1)],
  [(1530823003,0x10c00000e2e2b),(2266467106,0x5c00001c7e22),(2606150426,0x1a0c0000005ce4),(5299432383,0xac0002444da6)],
  [(1075423413,0xac0000140c2b),(4706863803,0x11c0000b50dc3),(5252628414,0xa6ac04),(5283790064,0x4c0000f6be65),(5377787807,0x10c00000cdd02)],
  [(5363109077,0x10c00000f1f23),(5736025550,0x4c0000079deb)],
  [(1198892072,0x146c0000000020),(2126368196,0x19c00006a4f82),(2152563560,0x5ec0000068c24),(2374249270,0x97c0000005c93),(3852558197,0xbc00000d1da3)],
  [(2821740856,0x41c000001ac44),(3926961877,0x4c0000059e62),(5837561829,0x13c0000163c41)],
  [(2513236255,0x13c0000052d92),(2831925935,0xec00000b9e47),(3668811641,0xb9c000001ac43),(3786816530,0x1ac0000187ea7),(4292613156,0xac00001f4de2),(5943939144,0x7c0000188d22)],
  [(2123383558,0x11c000003ede4),(2194844011,0xecc0000167ce2),(3523779073,0x7c000006eec4),(3901099341,0x22c000076dda1),(5103929995,0xec000005ed65)],
  [(2554849547,0x5c0000124ee8),(3926878548,0x4c00002b9e65)],
  [(1467768799,0x20c0000169fa2),(3274639236,0xbc0000185f83),(4753680079,0x77c07),(5825494757,0xbc000007ce63)],
  [(1916151184,0x38c000004dc45),(2489110892,0x4c0000629ee1),(2861975157,0x4c0000e99e61),(5156313447,0x10c0000043e25)],
  [(1257618800,0x1fac0000013ce1),(3366443743,0x13c0000575f44),(3639708447,0x41c00000b3c28),(3926878802,0x19c000006ddc4),(4828869641,0x13c0000037f41),(4847686107,0x4c0000043dc5),(4998863156,0xac0000074d64),(5051021960,0x29c00000d7e83),(5556392388,0x1154c02)],
  [(1593420657,0xac00003b6cc4),(3128194544,0x19c000018bda8),(3669988837,0xac0000278e64),(5068866555,0x142c0000f31c43),(6119842460,0x5c0000052c21)],
  [(1530818246,0xac0000a3de02),(2385795530,0x20c0000287ea2),(4312211745,0xac00020ffe82),(5103965392,0x5fc05),(5720451763,0x4c9c0b)],
  [(5398154963,0x4c0000253e24)],
  [(1530816993,0x25c0000041e25),(3464489116,0x5c000003eee6),(3786852934,0x3ec01),(4753586713,0xac0000046dc6)],
  [(3182464011,0xac00000ecf23),(3506055470,0x29c000005fe22),(4098686550,0xbc0000037dc1),(4967859641,0x17ec000000ac64),(5070673508,0x5c000008eee3)],
  [(2807765188,0xec00000ddea3),(3464519991,0xbc0000250e85),(3469470464,0x11c000008cc62),(4156095020,0x22c0000494f06),(4516764952,0x34c000083bc81),(5208969740,0xac00000e3d02)],
  [(1483589338,0x4dc000000bd2f),(5251022783,0xac000004df25),(5252628932,0x14c00000e3e41),(5720407341,0xac0000cacda1),(6121098219,0x4c0000664e61)],
  [(1757351274,0x457c000014bcc1),(2056268429,0xac0000179da4),(2602821682,0x5c00000f1fa1),(2708740670,0x11c00006c8d41),(2863777848,0xac00000a4d82),(3464488869,0x34c0000037e22),(4956348784,0xac000037fe81)],
  [(3926929764,0x5c0000f5cdc3),(4077409535,0x4c00007eeec9),(5016432161,0x11c00006d3ea8),(5720409351,0xec000009de01)],
  [(4482863641,0x2cc00001f6e82),(5258032463,0xac00001d5e22)],
  [(2541316394,0x271c000003ec41),(3926926503,0x4c00000ace62),(4753587473,0xac000003ee81),(5018740610,0xbc00004e4de4),(5282474593,0x25c000003bdc3)],
  [(458956641,0x8ec0000000180),(1821263408,0x5bc0000000080),(1972197740,0x10c00003f4f64),(2551227381,0xac00001dce06),(3055909065,0x1fc0000230e21),(3464493391,0x5c0000fb5ee2),(5398151709,0x5c0000167ee5)],
  [(3786845664,0x22c000015dea3),(4195618742,0x4c0000b2dde5),(5193427325,0x5c0000395c68),(5503231354,0xbc0000124e01)],
  [(2640950094,0xac0000103f62),(4074018279,0xac00000ceda4),(4725601478,0x4c0000056e61),(5489250404,0xbc00005f2c25)],
  [(2123392362,0x10c0000038dc8),(4098720696,0x4c00004f7e67),(5720406847,0x5c0000074ee4)],
  [(164687759,0x1d3c0000000080),(3506076816,0x4c0000088e63),(3611671261,0xec0000059e63),(4098666983,0x10c00000f1e47),(4753595510,0x19c0000109d22),(4753601534,0x4c0000052d63)],
  [(248809406,0xd1c00000000a0),(1706038349,0x50bc0000000080),(3786831863,0xec0000113e83),(3954702420,0x5c000025af03),(4074024055,0x1ac00001c7cc1),(4096365565,0x37c00000bbda1)],
  [(2123399895,0x13c00001b4e01),(2931160314,0xec0000052ee6),(3464504943,0x10c00000a4d42)],
  [(2242289058,0xbc000048aea2),(4098659456,0x4c000018ae61),(4332557320,0x7c00004abd81),(4480369965,0x5c0002210dc6),(5252656805,0x14c8c01)],
  [(2546724700,0x3bc000000ac43),(2904475753,0x403c0000004c42),(2913507737,0xbc0000082da1),(5398161757,0x4c000087ee08),(5811286673,0x25c00001face5)],
  [(445559023,0x4c00000f7f81),(1509865036,0xbbc0000010c21),(3093167012,0x5c0000046ca1),(5266871188,0x34c000003ed05)],
  [(1509831152,0x5fc0000029c22),(2916871139,0xf7c0000013c46),(3786782672,0x5c00001bdee1),(4459366288,0x4c00000b3e65),(5258010889,0xbc000041eda2),(5258039754,0xec00000d1da1),(5398153476,0x1fc0000b15e48)],
  [(2588726039,0x11c0000656e64),(3901154086,0xec000009add1),(4753620115,0x10c0000056e24)],
  [(1748017102,0x4cc000000bc41),(5839508866,0xbc0001171f63)],
  [(4753679604,0x379c03)],
  [(2825121607,0x28c0000052dc2),(3369551902,0x268c0000020e4b),(3401444464,0x13c000008cc62),(3464497923,0xbc000005ed42),(3926883597,0x11c000034fe04),(3926902422,0xac0000392da8),(4725615797,0xbc0001e6adc5),(5720431205,0x497c03)],
  [(3739994269,0xac0001d9ce21),(3926893889,0xac0000302e47),(4098641894,0x2cc0000052e21),(4459369807,0x4c0000c85e61)],
  [(3113530147,0x82c0000088c44),(3314207659,0x4c0000068e49),(3401441956,0xd22c000000ac4a),(3620704763,0xac0000368f23),(4318806294,0x11c000005fec3),(5671391580,0x22c000041ed42)],
  [(992135376,0x7cc0000000040),(1747997529,0x4c000007dca6),(2700400463,0x20c0000263ea5),(2797545495,0xac0000c40e42),(3464495918,0x19c0000095e43),(3927163214,0x14bc0000010c4a),(5110926151,0x4c0000037c23),(5504187680,0x25c0000637d23),(6271389511,0xac0000059e4b)],
  [(967001743,0x5ec0000000080),(2165467507,0x25c000005fee2),(3128194824,0x13c00009dada5),(3786758082,0x4c00001e7d83),(4984797899,0x14c00000f1ee3),(5951371038,0x1f0c000036dc82)],
  [(1530819530,0x13c0000880e02),(3786833383,0x34c000011fea9),(4089154851,0x4c00000fee01),(4669521820,0xec00001eeca3),(4914054805,0x4c00002a5f41)],
  [(1225939369,0x4c0000392e62),(1530822543,0xac00000bbdc3),(2562745791,0x11c0000142c46),(3105138970,0x2fc00001aeea3),(3480746163,0x7dc00010b2ca1),(3750814382,0x1ac0000088e41),(3961704582,0x1ac000010fe06),(4575346621,0x5bc02),(4725605512,0x4c000038ee61),(4866604511,0x25c000006df24)],
  [(1329002982,0xac000005ee46),(2123401918,0x2cc0000088de2),(2392569298,0x209c0000004c82),(3192622511,0x4c00000bbe62),(3323524282,0x10c0000041f61),(3464509476,0x4c0000046d61),(4390223078,0x5c0001163ea1),(4669551440,0xbc0000103ec4)],
  [(3926891888,0x4c00001a8e64),(5209233569,0xbc0000583ee2),(5258029726,0x4c000289ae63)],
  [(3089567937,0xec00006a1de1),(3979120471,0x1fc0000163dc9),(4725591459,0x4c000040fe64),(4788656966,0x217c02)],
  [(947834385,0x56c0000000180),(3926880093,0x1ac0000d70de5),(4158094516,0x14c00000b8d82),(4312250684,0x11c000003ef42),(5164287252,0xb9c01),(5194966480,0x31c000061dce2),(5270251671,0x4c000003bd03),(5363155054,0x14c00001cdd83)],
  [(1135768628,0x4c0000074e61),(2671478494,0x3fec00001fdd02),(3760348120,0x5c000013fe27),(4207803059,0x2fc0001ed7da6),(5537121649,0x4c0000451e64)],
  [(3926898167,0x11c000033de43),(4031987600,0xec0000361d26),(4169589565,0x5c0000037d47),(4753615612,0xac000007cd8e),(5018746159,0x3c2c04)],
  [(949319555,0x82c000000ec21),(2000281153,0x5c000018af81),(3128187303,0x22c0000037d85),(3200310145,0xac0000343e66),(4051864542,0x194c000003ecc9),(5040840937,0xbc000025dc26),(5343909381,0x1fc0000424da6)],
  [(1354639376,0x3bbc0000000060),(2354141958,0x145c000000bc64),(2861963903,0x4c000003be63),(2913503490,0x4c0000451e6c),(3786809045,0x5c0000c49ee4),(4753608335,0xbc000007cd22)],
  [(933721413,0xac0000140d61),(1705132012,0x5c000008cfc1),(3926959163,0xac00000a0e44),(4469290094,0xec000005ed63),(5335098279,0x11c0000082da1)],
  [(2497650457,0xec0000038dc2),(2588552617,0x92c0000019c24),(3003712892,0x4c0000629e65)],
  [(3308595314,0x4c0000041e61),(3415243206,0x101c0000004c25),(4284182616,0x4c0000046d0b),(5683152953,0x11dbc06)],
  [(5195013676,0x20c00003fbe01)],
  [(1121342662,0x7c00001e7fc1),(3191292223,0x22c0000188f03),(3786767133,0x4c0000331ec1),(4558793937,0x19c00000cada2)],
  [(1530824063,0x1ac0000371e01),(3760810722,0x5c000003bee2),(4303383617,0x7c000022fe86),(4388657353,0x4c00000b9e83),(5432759121,0x10c000006ed61)],
  [(2861974201,0xbc0000103da4),(2949216279,0xf2fc000000ad02),(4571677518,0x2408c0000014c49)],
  [(2583158884,0x1e7c0000010c86),(3054309729,0xac00006bfec2),(3317379064,0x5c000003bf43),(4494413695,0x34c00015f4f23),(5720417924,0x236c0000068c6b),(5725633955,0x6ec01)],
  [(1532467865,0x73c0000004c42),(3214552397,0xf5c0000020c21),(4098657227,0x25c000032ce01),(4339088119,0x19c0000092de1)],
  [(3786761867,0x11c0000038de7),(3901102658,0x4c00000ece61),(3914020875,0xbc0000052da3),(3927099230,0x20c000006ddc3),(5106866247,0x103c06)],
  [(3918968086,0x11c00006fbe01),(3926925790,0x4c0000a0fe64),(5398198183,0x56c01)],
  [(1083557380,0x5c000080cea3),(4098626106,0x4c00001c7e62),(4634025170,0x2fc0000046e82),(4725569137,0x4c000003be63),(6304253968,0x73c02)],
  [(3128206393,0xec000009ade5),(3219265930,0xec0000385f44),(3420673350,0x5c000004df83),(3728909382,0x20c0000056e61)],
  [(335822107,0x4cdc0000000020),(2570961294,0xa7cc0000a75c64),(2806173896,0x4c0000248e63),(4564443454,0x19c000003eea2),(5398162544,0x29c000007dda3)],
  [(206949170,0x953c0000000060),(2123383868,0x19c000034fda4),(3387425139,0x4c0001478c22),(3552840163,0x13c000007dd41),(3751575939,0x5c0000491f03),(3786777183,0x4c0000106dc7),(3926908977,0x11c0000704e21),(4295039382,0x1c7c0000dc6cc3),(4564428646,0x14c00004e7d67),(4761738993,0xac0001846c4a)],
  [(3395618282,0x14c000027bec8),(3881730735,0x10c0000298f03)],
  [(4805632871,0xa0c03),(5531312525,0x5c0000038ca1)],
  [(1157472870,0x7c0000056f81),(2330853945,0xbc0000082ca7),(3009178935,0x46c01),(3387413345,0x5c00000fee41),(4669534397,0xec0000052c41),(4725585709,0xbc0000379e44),(5720433998,0x22c0000880d41)],
  [(2327498076,0x10c000003eea2),(2360258094,0x4d5c000000ac84),(3023105169,0x31c00001facc3),(3506073847,0x19c0000fb6e22),(4459346496,0x31c000025ada2),(5795003087,0x4c0000106dc1),(5819880952,0xac0000092c21)],
  [(3750846789,0x4c0000871e61),(4788673808,0xac0000059d84),(5825494819,0x20c0002329ee3),(5887681826,0xac0000038c66),(5937372547,0x13c000007dce2)],
  [(1608340408,0x4c000006bde4),(3401486416,0xbc00006dff62)],
  [(2371160282,0x88c0000563c64),(3347214193,0xac0000068dc8),(3569635584,0x5c0000052e86),(4459340475,0x4c00003b6e6a),(4753620656,0xac000087ede1),(5106821581,0x1fac000060eec3),(5209046100,0xbc000005ed47)],
  [(500555926,0x937c0000000080),(2265778686,0x11c000045bd88),(2266499558,0x14c0000043f63),(3464472358,0x5c00001c9ee3),(4725606547,0x4c0000059e6a),(5283840085,0x3d0c02)],
  [(2731564407,0xbc00000cde61),(3620650081,0x13c00002dbee2),(3714731156,0xac000005ff01),(4459377374,0xac000013ae46),(5628289394,0x28c00002e4ca3)],
  [(1768133287,0xbc000006eeaa),(2289041619,0x4c00010b2d25),(2774271556,0xd6c0000038d86),(2986785726,0x41c0000316c61),(3639669858,0x31c0000109f04),(4753653289,0xac0000088e2b)],
  [(2320915859,0x4c00004c1e63),(3009124978,0xc4c0000208c62),(4363104318,0x4c00001bee01),(4883135154,0xbc0000038c24),(5103904212,0x10c0000082d42),(5953646640,0x7c0000037de2)],
  [(3177322840,0x13c000004df01),(3698392314,0xac00001bed81),(4196092433,0x2fc0000220d26),(4323098684,0xec000179cc82),(4335977996,0x4c0000041de2),(4900738538,0x14c0001a5ae82),(5398135700,0x2fc0000353d28),(5953638107,0x4c00000b8e62)],
  [(1530819065,0xbc000003be41),(2774549667,0x46ac0000005c28),(3821834617,0xec00000e2f83),(4364853790,0x14c00000ece41),(5398143482,0xac0002374e63),(6093333162,0x320c01)],
  [(3181076547,0xac0000dc6f04),(3464493448,0x11c0000767e27),(3824069271,0x25c0000079c64),(4010292948,0xbc00000f1e82),(4031961778,0xbc000007cea5),(5261268916,0x11c00000d6d22),(5503232665,0x538c0000014cc4),(5951666253,0x20c0000f4cc67)],
  [(1486156127,0x10fc0000000040),(2746024523,0xac000074fdc2)],
  [(1762076412,0x6ec0000000020),(2913511302,0x4c0000052e62),(3085071559,0x11c00000f1e6b),(3695923984,0x13c00003a6d62),(3786826144,0x14c0000052e85),(4158157301,0x95c01),(4753593306,0x2fc000032ce61),(4753621920,0xac0000041d41)],
  [(2797549303,0x5cb9c000000aca4)],
  [(3926917027,0x29c000008cdc5),(4603523169,0xac000049cc63),(5398160806,0x4c0000142d83)],
  [(458894957,0x5c0000038ec4),(2123392672,0x22c000005ee0d),(2734955929,0x5c0000043ca2),(3506103229,0xac0000232dc2),(3539087641,0x1ac00002cfea3),(4284228831,0x14c0000424d44),(5086324431,0x54ac01),(5435467188,0x14c0000187e01)],
  [(4063827740,0xec0000073fc1),(4063884968,0x1ba4c000064cc24),(4884962443,0x2578c02)],
  [(1551836809,0x1ac000007cdcb),(2834885055,0x3d4c0000019c68),(2866758541,0x5c000098eee2)],
  [(2289089070,0x10c0000037f63),(2392559051,0xbc0000041de1),(2523686722,0x5dec0000073da1),(4295059484,0x1ac0000167f42),(4635666735,0x10c00003a6ee1),(4805636405,0xe5c04),(4883548311,0xbc000005fd23)],
  [(1343269114,0xac00008d4fa1),(2731552875,0x4c000008ed45),(2861980256,0x4c000042ee67),(3085042450,0x5c0000abeee1),(4429265169,0x7c0000082e01)],
  [(1530815813,0x10c000027dde9),(2913510557,0xbc0000155da1),(3284138412,0xec00001c7e2a),(3305417188,0x3bc000000ac82),(3579106584,0x4c0000043e64),(3901113229,0x20c0000b77dc4),(4080107353,0xec0000037e41)],
  [(2913482195,0x20c00000e5e0a),(3535697641,0xb9c000001ac81),(4805580184,0x31c0001397e25)],
  [(1577853968,0x6ec0000005ce3),(2518726464,0x8fcc0000082c43),(3066074885,0x46c0000007c42),(5477007695,0xbc000007ada3),(6185508909,0x4c00001fde64)],
  [(1679981602,0x9dc0000214dc9),(4830904078,0x6a1c000000ecc3)],
  [(1213745338,0x4dc000000bdca),(1415571677,0x38c000000ac68),(1530816821,0xec000005be43),(2514142704,0xac000006be25),(3805808282,0x28c0000092e81),(3901099930,0xac0000220e21),(4685771361,0xec000037ff45),(4725643715,0xac000009adc1),(4899368094,0x20c0000e92e41)],
  [(2320943487,0x4c000005fe65),(2756959854,0x82c02),(3448902347,0x4c000005bd63),(5180770721,0xbc0002977de5),(5524291329,0x19c0000944da3)],
  [(2320922655,0x4c0000037e63),(2939054582,0x2cc0000146f82),(3448901595,0x10c0000172e42),(3926906999,0xbc000005fe47),(4104074094,0x117dc000000ac61),(4459341753,0x4c00000dde63),(4619335177,0xac0000043daa),(4725597784,0x14c0000637e24),(5252636540,0x4c0000208dc1)],
  [(1556803356,0x34c0000460dca),(3066049539,0x31c000022fca3),(4098710978,0x4c00002c6e64),(4900766920,0xcec06),(5254455789,0x4c000049ccc8)],
  [(3644436370,0x806c0000028d06),(3901156660,0x4c0000185e64),(3926889933,0xbc00000b3e05),(4648492845,0xbc000036ad21)],
  [(2861969975,0xbc0000187e23),(3089542890,0x10c000042eda2)],
  [(3464477906,0x5c000003bee1),(4753575503,0x19c00000aae6b),(5283769329,0xbc000004dde2)],
  [(1853091541,0xbc0000563da2),(3786745090,0x11c00000f7e04),(4951409939,0x5c0000074d82),(5858035242,0x6bc0000025c41),(6045841223,0xbc00004a3f22)],
  [(4457100078,0x179c000005fd06)],
  [(3544078,0x6dc0000000200),(3093159051,0x10c0000103f42),(4420492733,0x5c00019cfe81)],
  [(1677954537,0x3ec0000028ce8),(3464487699,0x5c000007aee1),(3647758612,0xac0000124e22),(4010315311,0x19c00000a4d81),(4753594332,0xbc0000cbcd42),(4998808531,0x13c0000179e61),(5068875181,0x2fc000005bc62)],
  [(3311269268,0x10c000004dce4),(3681721172,0x10c0000316f21),(4788877654,0x5c000006ee23),(5342540984,0x34c000006dce1)],
  [(2840939194,0x5c000006eda1),(3723693142,0x13c00000d1e05)],
  [(3926880655,0x5c0000046e41),(4678385197,0x2fc0000c50e43),(5086255679,0x20c0000b2cde2),(5720448343,0x22c0000074d71)],
  [(636546756,0x59c0000000020),(3366412716,0x13c00001bdd21),(4364934390,0x4c000007ae61),(5218686041,0xaac0000013ca1)],
  [(1943940748,0x19c000009dd61),(3317398190,0xb5c00001fac61),(4173935188,0x19c0000079e61),(4298511006,0xac00000cee01),(4725572948,0x13c0000037e23),(4738001966,0x10c0000385e84)],
  [(2776542136,0xac00004eec61),(2967722059,0x7c00001b4e41),(3569570110,0x1fc0001b76da7),(3942500890,0xd7c000000ac83),(4729855260,0x31c0000185e21),(4852585726,0x5f2c000000bc41),(5258030544,0x1ac0000491e21),(5455333612,0x25c0000169d64)],
  [(3443544266,0x4a3c04),(3464535647,0x5c000009aee4),(5760444193,0x248c08)],
  [(4601479555,0x7c0000cb2f43),(5283801720,0x13c0001db7da4)],
  [(674552428,0x320c0000000080),(3128227024,0x11c0000128e02),(3334528191,0xbc000007de85),(3501126680,0x79c000003bc2a),(4057976706,0xec0000268ec3),(4207848053,0x4c000089fea4),(4459330224,0x4c0001de9e61),(4571652222,0x11c000029ed61),(4876808735,0xac0001d41c42),(5398205764,0x14c0002b0dd23)],
  [(617136681,0x62cc0000000040),(3144077926,0xac00000aaf61)],
  [(2497672858,0x10c000102dec5),(2861983796,0x4c0000038e64),(3438347064,0x538c000019fca7),(3464507539,0x14c0000257d8a),(3505158997,0x28c000004cd02),(5103894712,0xac0000095c24),(5293093743,0x5bc02),(5459840573,0x4c00001a0e64)],
  [(3308545176,0x4c000003ee61),(3639629236,0xbc000003bf23),(3786783508,0x10c0000230e65),(4130972027,0x10c00000a4ea1),(4145953715,0x10c0000037e41),(5720417981,0xac000009de05)],
  [(2774497246,0x34c000004cd62),(3786797565,0x4c0000037e07)],
  [(54225762,0xe5c0000000080),(93086837,0x4dc0000000020),(4725584503,0x5c000034ade2)],
  [(938239982,0xec00001e7dc8),(3366422767,0x25c0000236eaa),(3901168729,0x14c000015ddc1),(4497323347,0x25c0000149c84),(5524236635,0x13c000004dde6)],
  [(444947424,0x41c0000000100),(1852867417,0x1ac00003ece42),(4098706483,0xac0000077dc7),(4098722045,0xbc00001f4e22),(6259873711,0x10c00000d6ca4)],
  [(487012013,0x3ec0000000020),(2744665649,0xac0000077d8b),(4535058187,0x7c000007de22),(5018677959,0x22c0000079d65)],
  [(859611976,0x30bc0000000020),(4322219726,0xbc0000041e27),(4737984409,0xec000030bd67),(5335072496,0x1fc0000983e01)],
  [(5324966735,0xbc00003adc81),(5720437817,0x58cc05),(6006303725,0xcf4c01)],
  [(3626563188,0x19c00000e5e22),(4648588502,0x41c05),(5524286338,0x95cc07)],
  [(1530818860,0x4c000016fe67),(1530824131,0x4c0000176e61),(3366458164,0x37c000006bc25),(4132590735,0x31c000046ae84),(4607136857,0x19c00001f4c64),(5280223979,0xac0000074cc2)],
  [(2289055725,0x11c00000b3c62),(2475995003,0x1ac0000155ee4),(3526877787,0x4c0000131d63),(3786841248,0x8c0c01),(3886456120,0x13c0000214e22),(5398126210,0x5c0000709ee2),(5537168413,0x61dc01),(5699394984,0x14c00026eddc6)],
  [(2900396346,0xac00007ebda1),(2913492020,0x13c00008c0de2),(3464496507,0x14c00008d4d42),(5398164363,0x11c00000e3e63)],
  [(1621899735,0xac0000392de1),(3878087280,0x20c0000073d04),(3901111510,0xbc0001079e21),(4459322709,0x4c00001c7e63)],
  [(3464555996,0x14c000017eea4),(3786853048,0x7dc01),(3969833303,0x11c0000343dc5),(4669559306,0x34c000172fce3),(5258086536,0x3fec09)],
  [(1048982197,0x4c000022fee5),(1530813343,0x4c0000052e63),(3647771941,0x51ac0000029cad),(3723696429,0xb5c000000ac22)],
  [(733523641,0xb9c0000000060),(4098634206,0x4c0000163e61),(4753584319,0x20c0000079e86),(4786613911,0x5c0000181f22),(4850308424,0xac0000079e25),(5070032318,0x10c000004ce43),(5258017513,0xac0000754dc7),(5465940391,0x2cc00001f6c61)],
  [(1605435896,0x248c00000000e0),(3143813641,0xb9c00004d3c2b),(4290305086,0x28c000009dc62),(4947973780,0xec0000097f23),(5398191476,0x106fc05)],
  [(3786743114,0xac0000056dc2),(4963113850,0x1ac0000088f21),(5086318455,0x29c0000037dc4),(5398161608,0xec0001db7d22)],
  [(3907229892,0xac000004cd21),(3926946444,0x4c0000407e61),(4158128488,0xb8c00005a5c86),(4725607611,0x10c000005bda2)],
  [(2034139381,0x38c0000029d01),(3128183623,0x14c00002bce21)],
  [(2173123102,0x5bc000000bc87),(2314606531,0x362c000009ad43),(5412430459,0x5c000010fda4)],
  [(701917727,0x43c0000000060),(3023793980,0xbc0000133d04),(4738465340,0xac000086be21),(4956374002,0x4c0000203d63)],
  [(3181340908,0x5c00000a4f25),(4575273675,0x7c0000146de1),(4634069421,0x11c000016ae65)],
  [(2357305901,0x5c000003bee5),(3464490997,0x10c000052dda5),(4773088282,0xec0000b80d62)],
  [(1467766671,0xac0000046e22),(1785752547,0x37c000002cc22),(2599373063,0x1366c0000004c84),(3740047583,0x5c000006eee1),(3958295848,0xac000003bd83)],
  [(2167013014,0x4c00000a0f83),(4564458841,0xa0c000000aca1),(4638348221,0xac0000208de6),(4899809399,0xac0000776e85),(5009691928,0x20c000005edc2),(5335129743,0xec0000043dc6),(5518160198,0xec0000109d82),(5951597038,0x5c00001f0e42)],
  [(5335123720,0x3c1c01)],
  [(3308552482,0x43c000007cc4f),(3464513089,0x5c0000043ee1),(5720412737,0x5c000003bee2)],
  [(3786748396,0x5c0000932ee5),(3901118554,0xac0000037da2),(4012345188,0x353c0000010ce1)]]
end Axis398

namespace Axis398
def tip (v j high p : Nat) : Nat :=
 if 0<j ∧ j≤high ∧ isBadFactor v p=true then j-1 else high

def exceptional (t k : Nat) : Bool :=
 let key:=t*113000+k
 let c:=((hintExceptions.getD (key%251) []).lookup key).getD 0
 let j:=c%32
 let i:=(c>>>5)%32
 let p:=(c>>>10)%4294967296
 let q:=c>>>42
 let a:=t*t
 let d:=924*k
 let l:=tip (a-d*j) j (min 30 (a/d)) p
 let r:=tip (a+d*i) i (min 30 ((3131438992-a)/d)) q
 decide (l+r<30)

def thinReject (t k h : Nat) : Bool :=
 if h=1023 then exceptional t k else Hint.reject t k h

def topIndex : Nat → Nat → Nat
 | 0,_ => 0
 | f+1,b =>
   let s:=2^f
   let x:=b >>> s
   if x=0 then topIndex f b else s + topIndex f x

def thinSet (t : Nat) : Nat → Nat → Nat → Bool
  | 0,b,_ => b==0
  | f+1,b,h => if b=0 then true else
    let j:=topIndex 17 b
    thinReject t j (h%1024) && thinSet t f (b ^^^ (2^j)) (h >>> 10)

end Axis398

namespace Axis398

private theorem double_tile {x i : ℕ} (h : x < 2^i) :
    x ||| (x <<< i) = x*2^i+x := by
  rw [Nat.or_comm,← Nat.shiftLeft_add_eq_or_of_lt h,Nat.shiftLeft_eq]

theorem tile_lt {w b : ℕ} (hb : b<2^w) (s : ℕ) :
    tile w b s < 2^(w*2^s) := by
  induction s with
  | zero => simpa [tile] using hb
  | succ s ih =>
    rw [tile,double_tile ih,show w*2^(s+1)=w*2^s+w*2^s by ring,pow_add]
    have h := Nat.mul_le_mul_right (2^(w*2^s)) (Nat.succ_le_of_lt ih)
    nlinarith

theorem tile_product {w b : ℕ} (hw : 0<w) (hb : b<2^w) (s : ℕ) :
    tile w b s = b * tile w 1 s := by
  have hone : 1<(2:ℕ)^w := Nat.one_lt_pow (by omega) (by decide)
  induction s with
  | zero => simp [tile]
  | succ s ih =>
    rw [tile,double_tile (tile_lt hb s),tile,double_tile (tile_lt hone s),ih]
    ring

end Axis398

namespace Axis398
open OMA.S_oeis_a398603

theorem Wheel.side_bit {w : Wheel} (hw : w.Valid) (hp : w.p.Prime) (hr : w.p%4=3)
    {t k h : ℕ} {d : Bool} (hlen : h<37)
    (reps : ∀j≤h, ∃ v, P1 v ∧ (t^2:ℕ) = (v:ℤ)+signOffset d j*k) :
    (w.side t d h).testBit (k%(w.p^2))=true := by
  induction h with
  | zero =>
    simp [side, Nat.testBit_two_pow_sub_one,Nat.mod_lt _ (Nat.pow_pos hp.pos)]
  | succ h ih =>
    obtain ⟨v,hrep,he⟩:=reps (h+1) le_rfl
    have hbit := w.slot_bit hw hp.pos hlen he (primeSquare hp hr hrep)
    have hprev:=ih (by omega) (fun j hj => reps j (by omega))
    simp [side,Nat.testBit_and,hprev,hbit]

theorem Wheel.window_bit {w : Wheel} (hw : w.Valid) (hp : w.p.Prime) (hr : w.p%4=3)
    {t k left right lim : ℕ} (hkl : k≤lim) (hl : left<37) (hr' : right<37)
    (hb : 924*k*left≤t^2)
    (hle : ∀j≤left, P1 (t^2-924*k*j))
    (hre : ∀j≤right, P1 (t^2+924*k*j)) :
    (w.window t left right lim).testBit k=true := by
  have a : (w.side t false left).testBit (k%(w.p^2))=true := by
    apply w.side_bit hw hp hr hl
    intro j hj
    refine ⟨_,hle j hj,?_⟩
    have hm := Nat.le_trans (Nat.mul_le_mul_left (924*k) hj) hb
    rw [Int.natCast_sub hm]
    push_cast
    simp [signOffset]
    ring
  have b : (w.side t true right).testBit (k%(w.p^2))=true := by
    apply w.side_bit hw hp hr hr'
    intro j hj
    refine ⟨_,hre j hj,?_⟩
    push_cast
    simp [signOffset]
    ring
  let m:=w.p^2
  have hm : 0 < m := Nat.pow_pos hp.pos
  have hd : k/m < 2^((lim/m).log2+1) :=
    (Nat.div_le_div_right hkl).trans_lt (Nat.lt_log2_self)
  have := tile_bit ((lim/m).log2+1) (Nat.mod_lt k hm)
    (b:=(w.side t false left &&& w.side t true right))
    (by dsimp only [m]; rw [Nat.testBit_and,a,b]; rfl) hd
  simpa only [Wheel.window, m, Nat.mod_add_div] using this
end Axis398

namespace Axis398
structure WheelRefines (f : FastWheel) (w : Wheel) : Prop where
  prime_eq : f.p=w.p
  coeff_eq : ∀ d : Bool, ∀ j : Fin 37, f.coeff d j = w.coef d j
  skip_eq : ∀ r : Fin w.p, (2^(w.p^2)-1) ^^^ (f.bad <<< r.val) = w.skip.getD r.val 0
  factor_eq : f.mult = tile (w.p^2) 1 f.depth
  depth_eq : (131071/(w.p^2)).log2+1=f.depth

theorem WheelRefines.slot_eq {f : FastWheel} {w : Wheel} (h : WheelRefines f w)
    (hp : 0<w.p) (t : ℕ) (d : Bool) {j : ℕ} (hj : j<37) :
    f.slot t d j = w.slot t d j := by
  have hc := h.coeff_eq d ⟨j,hj⟩
  change f.coeff d j=w.coef d j at hc
  by_cases z : w.coef d j=0
  · simp [FastWheel.slot,Wheel.slot,h.prime_eq,hc,z,pow_two]
  · have hs := h.skip_eq ⟨((t^2*w.coef d j)%(w.p^2))%w.p,Nat.mod_lt _ hp⟩
    simp only [Fin.val_mk] at hs
    simpa only [FastWheel.slot,Wheel.slot,h.prime_eq,hc,if_neg z,← pow_two] using
      congrArg (fun x => x ||| 2^((t^2*w.coef d j)%(w.p^2))) hs

theorem WheelRefines.side_eq {f : FastWheel} {w : Wheel} (h : WheelRefines f w)
    (hp : 0<w.p) (t : ℕ) (d : Bool) {j : ℕ} (hj : j<37) :
    f.side t d j = w.side t d j := by
  induction j with
  | zero => simp [FastWheel.side,Wheel.side,h.prime_eq,pow_two]
  | succ j ih => rw [FastWheel.side,Wheel.side,h.slot_eq hp t d hj,ih (by omega)]

theorem Wheel.side_lt (w : Wheel) (t : ℕ) (d : Bool) (j : ℕ) :
    w.side t d j < 2^(w.p^2) := by
  induction j with
  | zero =>
    simp only [side]
    have := Nat.two_pow_pos (w.p^2)
    omega
  | succ j ih => exact Nat.and_le_left.trans_lt ih

theorem WheelRefines.window_eq {f : FastWheel} {w : Wheel} (h : WheelRefines f w)
    (hp : 0<w.p) (t l r : ℕ) (hl : l<37) (hr : r<37) :
    f.window t l r = w.window t l r 131071 := by
  simp only [FastWheel.window, Wheel.window]
  rw [h.side_eq hp t false hl,h.side_eq hp t true hr,h.factor_eq,h.depth_eq]
  symm
  exact tile_product (Nat.pow_pos hp) (Nat.and_le_left.trans_lt (w.side_lt t false l)) _

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem refine19 : WheelRefines fast19 wheel19 := by constructor <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem refine23 : WheelRefines fast23 wheel23 := by constructor <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem refine31 : WheelRefines fast31 wheel31 := by constructor <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem refine43 : WheelRefines fast43 wheel43 := by constructor <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem refine47 : WheelRefines fast47 wheel47 := by constructor <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem refine59 : WheelRefines fast59 wheel59 := by constructor <;> decide +kernel
end Axis398

namespace Axis398
def FastWheel.spec (f : FastWheel) : Wheel where
  p:=f.p
  skip:=Array.ofFn fun a : Fin f.p => f.wideSkip a.val
  leftInv:=Array.ofFn fun j : Fin 37 => f.wideCoeff false j.val
  rightInv:=Array.ofFn fun j : Fin 37 => f.wideCoeff true j.val

theorem FastWheel.spec_coef (f : FastWheel) (d : Bool) {j : ℕ} (hj : j<37) :
    f.spec.coef d j=f.wideCoeff d j := by
  cases d <;> simp [Wheel.coef, spec, Array.getD, hj]
theorem FastWheel.spec_skip (f : FastWheel) {j : ℕ} (hj : j<f.p) :
    f.spec.skip.getD j 0=f.wideSkip j := by
  simp [spec,Array.getD,hj]

structure WideOk (f : FastWheel) : Prop where
  pp : f.p.Prime
  mod4 : f.p%4=3
  skips : ∀ a : Fin f.p, f.wideSkip a.val=skipBase f.p a.val
  coefs : ∀ d : Bool, ∀ j : Fin 37, f.wideCoeff d j=0 ∨
    signOffset d j * (f.wideCoeff d j : ℤ) ≡ 1 [ZMOD (f.p:ℤ)^2]
  factor_eq : f.mult = tile (f.p^2) 1 f.depth
  depth_eq : (131071/(f.p^2)).log2+1=f.depth

theorem WideOk.valid {f : FastWheel} (h : WideOk f) : f.spec.Valid := by
  apply Wheel.valid_compact h.pp.pos
  · intro a
    exact (f.spec_skip a.isLt).trans (h.skips a)
  · intro d j
    rw [f.spec_coef d j.isLt]
    exact h.coefs d j

theorem WideOk.slot_eq {f : FastWheel} (h : WideOk f) (t : ℕ) (d : Bool) {j : ℕ} (hj : j<37) :
    f.wideSlot t d j = f.spec.slot t d j := by
  simp only [FastWheel.wideSlot,Wheel.slot,f.spec_coef d hj]
  change (if _=0 then (2^(f.p*f.p)-1) else _) =
    (if _=0 then (2^(f.p^2)-1) else _)
  rw [←pow_two]
  by_cases z : f.wideCoeff d j=0
  · rw [if_pos z,if_pos z]
  · rw [if_neg z,if_neg z,pow_two t,show f.spec.p=f.p from rfl,f.spec_skip (Nat.mod_lt _ h.pp.pos)]

theorem WideOk.side_eq {f : FastWheel} (h : WideOk f) (t : ℕ) (d : Bool) {j : ℕ} (hj : j<37) :
    f.wideSide t d j = f.spec.side t d j := by
  induction j with
  | zero => simp [FastWheel.wideSide,Wheel.side,FastWheel.spec,pow_two]
  | succ j ih => rw [FastWheel.wideSide,Wheel.side,h.slot_eq t d hj,ih (by omega)]

theorem WideOk.window_eq {f : FastWheel} (h : WideOk f) (t l r : ℕ) (hl : l<37) (hr : r<37) :
    f.wideWindow t l r = f.spec.window t l r 131071 := by
  simp only [FastWheel.wideWindow,Wheel.window,h.side_eq t false hl,h.side_eq t true hr,h.factor_eq]
  change _=tile (f.p^2) _ ((131071/(f.p^2)).log2+1)
  rw [h.depth_eq]
  symm
  exact tile_product (Nat.pow_pos h.pp.pos) (Nat.and_le_left.trans_lt (f.spec.side_lt t false l)) _

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem ok67 : WideOk wide67 := by constructor <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem ok71 : WideOk wide71 := by constructor <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem ok79 : WideOk wide79 := by constructor <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem ok83 : WideOk wide83 := by constructor <;> decide +kernel
end Axis398

namespace Axis398
open OMA.S_oeis_a398603

theorem maskGroup_bit {t k L R : ℕ} (hk : 0<k) (hlen : L+R=30)
    (hL : 924*k*L ≤ t^2) (hR : t^2+924*k*R<3131438993)
    (hle : ∀j≤L, P1 (t^2-924*k*j)) (hre : ∀j≤R, P1 (t^2+924*k*j)) :
    (maskGroup t (L/5)).testBit k=true := by
  let l:=5*(L/5)
  let r:=30-(l+4)
  have hl : l≤L := by dsimp [l]; omega
  have hr : r≤R := by dsimp [r,l]; omega
  have hll : l<37 := by omega
  have hrr : r<37 := by omega
  have hlb := (Nat.mul_le_mul_left (924*k) hl).trans hL
  have hrb := Nat.mul_le_mul_left (924*k) hr
  have hkbound : k≤112966 := by
    have split : 924*k*30=924*k*L+924*k*R := by rw [← Nat.mul_add,hlen]
    omega
  have hkl : k≤axisLimit t l r := by
    apply le_min
    · by_cases z : l=0
      · simpa [z] using hkbound
      · simp only [if_neg z]
        apply (Nat.le_div_iff_mul_le (by omega : 0<924*l)).mpr
        simpa [pow_two,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hlb
    · by_cases z : r=0
      · simpa [z] using hkbound
      · simp only [if_neg z]
        apply (Nat.le_div_iff_mul_le (by omega : 0<924*r)).mpr
        have h : 924*k*r≤3131438992-t^2 := by omega
        simpa [pow_two,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h
  have base : (((2^(axisLimit t l r+1)-1) ^^^ 1).testBit k)=true := by
    have z : Nat.testBit 1 k = false := Nat.testBit_eq_false_of_lt
      (by simpa using Nat.one_lt_two_pow (Nat.ne_of_gt hk))
    simp [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,show k<axisLimit t l r+1 by omega,z]
  have hw (w : Wheel) (v : w.Valid) (pp : w.p.Prime) (h3 : w.p%4=3) :=
    w.window_bit v pp h3 hkl hll hrr hlb (fun j hj => hle j (hj.trans hl))
      (fun j hj => hre j (hj.trans hr))
  unfold maskGroup
  simp only [Nat.testBit_and, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨base,hw _ valid19 (by decide) (by decide)⟩,
    hw _ valid23 (by decide) (by decide)⟩,hw _ valid31 (by decide) (by decide)⟩,
    hw _ valid43 (by decide) (by decide)⟩,hw _ valid47 (by decide) (by decide)⟩,
    hw _ valid59 (by decide) (by decide)⟩

theorem union_bit {f : ℕ→ℕ} {ls : List ℕ} {acc j : ℕ}
    (h : acc.testBit j=true ∨ ∃ b∈ls,(f b).testBit j=true) :
    (ls.foldl (fun x b => x ||| f b) acc).testBit j=true := by
  induction ls generalizing acc with
  | nil => simpa using h
  | cons b ls ih =>
    apply ih
    rcases h with ha | ⟨i,hi,he⟩
    · left; simp [Nat.testBit_or,ha]
    · rcases List.mem_cons.mp hi with rfl | hl
      · left; simp [Nat.testBit_or,he]
      · exact Or.inr ⟨_,hl,he⟩

theorem axisMask_bit {t k L R : ℕ} (hk : 0<k) (hlen : L+R=30)
    (hL : 924*k*L ≤ t^2) (hR : t^2+924*k*R<3131438993)
    (hle : ∀j≤L, P1 (t^2-924*k*j)) (hre : ∀j≤R, P1 (t^2+924*k*j)) :
    (axisMask t).testBit k=true := by
  apply union_bit
  exact Or.inr ⟨_,List.mem_range.mpr (by omega : L/5<7),
    maskGroup_bit hk hlen hL hR hle hre⟩

end Axis398

namespace Axis398
open OMA.S_oeis_a398603

theorem fastGroup_bit {t k L R : ℕ} (hk : 0<k) (hlen : L+R=30)
    (hL : 924*k*L ≤ t^2) (hR : t^2+924*k*R<3131438993)
    (hle : ∀j≤L, P1 (t^2-924*k*j)) (hre : ∀j≤R, P1 (t^2+924*k*j)) :
    (fastGroup t (L/5)).testBit k=true := by
  let l:=5*(L/5)
  let r:=30-(l+4)
  have hl : l≤L := by dsimp [l]; omega
  have hr : r≤R := by dsimp [r,l]; omega
  have hll : l<37 := by omega
  have hrr : r<37 := by omega
  have hlb := (Nat.mul_le_mul_left (924*k) hl).trans hL
  have hrb := Nat.mul_le_mul_left (924*k) hr
  have hkbound : k≤112966 := by
    have split : 924*k*30=924*k*L+924*k*R := by rw [← Nat.mul_add,hlen]
    omega
  have hkl : k≤axisLimit t l r := by
    apply le_min
    · by_cases z : l=0
      · simpa [z] using hkbound
      · simp only [if_neg z]
        apply (Nat.le_div_iff_mul_le (by omega : 0<924*l)).mpr
        simpa [pow_two,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hlb
    · by_cases z : r=0
      · simpa [z] using hkbound
      · simp only [if_neg z]
        apply (Nat.le_div_iff_mul_le (by omega : 0<924*r)).mpr
        have h : 924*k*r≤3131438992-t^2 := by omega
        simpa [pow_two,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h
  have base : (((2^(axisLimit t l r+1)-1) ^^^ 1).testBit k)=true := by
    have z : Nat.testBit 1 k = false := Nat.testBit_eq_false_of_lt
      (by simpa using Nat.one_lt_two_pow (Nat.ne_of_gt hk))
    simp [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,show k<axisLimit t l r+1 by omega,z]
  have hw (f : FastWheel) (w : Wheel) (hf : WheelRefines f w) (v : w.Valid)
      (pp : w.p.Prime) (h3 : w.p%4=3) : (f.window t l r).testBit k=true := by
    rw [hf.window_eq pp.pos _ _ _ hll hrr]
    exact w.window_bit v pp h3 (by omega : k ≤ 131071) hll hrr hlb
      (fun j hj => hle j (hj.trans hl)) (fun j hj => hre j (hj.trans hr))
  unfold fastGroup
  simp only [Nat.testBit_and, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨base,hw _ _ refine19 valid19 (by decide) (by decide)⟩,
    hw _ _ refine23 valid23 (by decide) (by decide)⟩,hw _ _ refine31 valid31 (by decide) (by decide)⟩,
    hw _ _ refine43 valid43 (by decide) (by decide)⟩,hw _ _ refine47 valid47 (by decide) (by decide)⟩,
    hw _ _ refine59 valid59 (by decide) (by decide)⟩

theorem fastMask_bit {t k L R : ℕ} (hk : 0<k) (hlen : L+R=30)
    (hL : 924*k*L ≤ t^2) (hR : t^2+924*k*R<3131438993)
    (hle : ∀j≤L, P1 (t^2-924*k*j)) (hre : ∀j≤R, P1 (t^2+924*k*j)) :
    (fastMask t).testBit k=true := by
  apply union_bit
  exact Or.inr ⟨_,List.mem_range.mpr (by omega : L/5<7),
    fastGroup_bit hk hlen hL hR hle hre⟩

end Axis398

namespace Axis398
open OMA.S_oeis_a398603

theorem strongGroup_bit {t k L R : ℕ} (hk : 0<k) (hlen : L+R=30)
    (hL : 924*k*L ≤ t^2) (hR : t^2+924*k*R<3131438993)
    (hle : ∀j≤L, P1 (t^2-924*k*j)) (hre : ∀j≤R, P1 (t^2+924*k*j)) :
    (strongGroup t (L/5)).testBit k=true := by
  let l:=5*(L/5)
  let r:=30-(l+4)
  have hl : l≤L := by dsimp [l]; omega
  have hr : r≤R := by dsimp [r,l]; omega
  have hll : l<37 := by omega
  have hrr : r<37 := by omega
  have split : 924*k*30=924*k*L+924*k*R := by rw [← Nat.mul_add,hlen]
  have hw (f : FastWheel) (h : WideOk f) : (f.wideWindow t l r).testBit k=true := by
    rw [h.window_eq _ _ _ hll hrr]
    exact f.spec.window_bit h.valid h.pp h.mod4 (by omega : k ≤ 131071) hll hrr
      ((Nat.mul_le_mul_left (924*k) hl).trans hL)
      (fun j hj => hle j (hj.trans hl)) (fun j hj => hre j (hj.trans hr))
  unfold strongGroup
  simp only [Nat.testBit_and, Bool.and_eq_true]
  exact ⟨⟨⟨⟨fastGroup_bit hk hlen hL hR hle hre,hw _ ok67⟩,
    hw _ ok71⟩,hw _ ok79⟩,hw _ ok83⟩

theorem strongMask_bit {t k L R : ℕ} (hk : 0<k) (hlen : L+R=30)
    (hL : 924*k*L ≤ t^2) (hR : t^2+924*k*R<3131438993)
    (hle : ∀j≤L, P1 (t^2-924*k*j)) (hre : ∀j≤R, P1 (t^2+924*k*j)) :
    (strongMask t).testBit k=true := by
  apply union_bit
  exact Or.inr ⟨_,List.mem_range.mpr (by omega : L/5<7),strongGroup_bit hk hlen hL hR hle hre⟩

end Axis398

namespace Axis398
open OMA.S_oeis_a398603

theorem at_prime {p t k L R : ℕ} (hp : p.Prime) (h3 : p%4=3) (h924 : ¬p∣924)
    (ht : p∣t) (hw : p ≤ max L R) (hL : 924*k*L≤t^2)
    (hle : ∀j≤L, P1 (t^2-924*k*j)) (hre : ∀j≤R, P1 (t^2+924*k*j)) : p∣k := by
  have ha : p^2∣t^2 := pow_dvd_pow_of_dvd ht 2
  have ha1 : p∣t^2 := ht.trans (by simp [pow_two])
  have hd : p∣924*k*p := dvd_mul_left _ _
  have both : p^2∣924*k*p := by
    rcases le_max_iff.mp hw with hh | hh
    · have hsmall := (Nat.mul_le_mul_left (924*k) hh).trans hL
      have b := primeSquare hp h3 (hle p hh) (Nat.dvd_sub ha1 hd)
      have bb := Nat.dvd_sub ha b
      rwa [show t^2-(t^2-924*k*p)=924*k*p by omega] at bb
    · have b := primeSquare hp h3 (hre p hh) (dvd_add ha1 hd)
      exact (Nat.dvd_add_right ha).mp b
  rw [pow_two] at both
  exact (hp.dvd_mul.mp (Nat.dvd_of_mul_dvd_mul_right hp.pos both)).resolve_left h924

theorem guard_bit {p t k L R l r bits : ℕ} (hp : p.Prime) (h3 : p%4=3)
    (h924 : ¬p∣924) (hp16 : 16≤p) (hs : stripe p=tile p 1 13)
    (hbase : bits.testBit k=true) (hlim : k<131072) (hl : l≤L) (hr : r≤R)
    (hL : 924*k*L≤t^2) (hle : ∀j≤L, P1 (t^2-924*k*j))
    (hre : ∀j≤R, P1 (t^2+924*k*j)) : (axisGuard p t l r bits).testBit k=true := by
  unfold axisGuard
  split_ifs with h
  · have hh:=at_prime hp h3 h924 (Nat.dvd_of_mod_eq_zero h.1)
        (h.2.trans (max_le_max hl hr)) hL hle hre
    obtain ⟨q,rfl⟩:=hh
    have hu : q<2^13 := by
      have h := Nat.mul_le_mul_right q hp16
      norm_num
      omega
    have hb := tile_bit (b:=1) (u:=0) 13 hp.pos (by decide : Nat.testBit 1 0=true) hu
    simpa [Nat.testBit_and,hbase,hs] using hb
  · exact hbase

theorem guardedGroup_bit {t k L R : ℕ} (hk : 0<k) (hlen : L+R=30)
    (hL : 924*k*L ≤ t^2) (hR : t^2+924*k*R<3131438993)
    (hle : ∀j≤L, P1 (t^2-924*k*j)) (hre : ∀j≤R, P1 (t^2+924*k*j)) :
    (guardedGroup t (L/5)).testBit k=true := by
  let l:=5*(L/5)
  let r:=30-(l+4)
  have hl : l≤L := by dsimp [l]; omega
  have hr : r≤R := by dsimp [r,l]; omega
  have split : 924*k*30=924*k*L+924*k*R := by rw [← Nat.mul_add,hlen]
  have hkbound : k<131072 := by omega
  have base := strongGroup_bit hk hlen hL hR hle hre
  have go (p : ℕ) {bits : ℕ} (pp : p.Prime) (r3 : p%4=3) (h924 : ¬p∣924)
      (hp16 : 16≤p) (s : stripe p=tile p 1 13) (hb : bits.testBit k=true) :=
    guard_bit pp r3 h924 hp16 s hb hkbound hl hr hL hle hre
  exact go 23 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (go 19 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) base)

theorem guardedMask_bit {t k L R : ℕ} (hk : 0<k) (hlen : L+R=30)
    (hL : 924*k*L ≤ t^2) (hR : t^2+924*k*R<3131438993)
    (hle : ∀j≤L, P1 (t^2-924*k*j)) (hre : ∀j≤R, P1 (t^2+924*k*j)) :
    (guardedMask t).testBit k=true := by
  apply union_bit
  exact Or.inr ⟨_,List.mem_range.mpr (by omega : L/5<7),guardedGroup_bit hk hlen hL hR hle hre⟩

end Axis398

namespace Axis398
open OMA.S_oeis_a398603
namespace Hint

theorem cut_ge {p v high j n : ℕ} (hp : Inert) (he : p=hp.val) (hn : n≤high)
    (hr : j≤n → P1 v) : n≤cut p v high j := by
  subst p
  unfold cut
  split
  · rename_i h
    by_contra! hh
    have hj : j≤n := by omega
    obtain ⟨_,hd,hs⟩:=h
    have hx:=primeSquare hp.property.1 hp.property.2 (hr hj) (Nat.dvd_of_mod_eq_zero hd)
    exact hs (Nat.mod_eq_zero_of_dvd (by simpa [pow_two] using hx))
  · exact hn

theorem side_ge (rr : Inert × Nat) (right : Bool) {A D high n : Nat} (hn : n≤high)
    (reps : ∀ j≤n, P1 (if right then A+D*j else A-D*j)) :
    n≤ side rr right A D high := by
  unfold side
  apply cut_ge rr.1 rfl _ (fun hj => reps _ hj)
  exact cut_ge rr.1 rfl hn (fun hj => reps _ hj)

theorem reject_false {t k L R : Nat} (hk : 0<k) (hlen : L+R=30)
    (hL : 924*k*L≤t^2) (hR : t^2+924*k*R<3131438993)
    (hle : ∀j≤L, P1 (t^2-924*k*j)) (hre : ∀j≤R, P1 (t^2+924*k*j)) (h : Nat) :
    reject t k h=false := by
  unfold reject
  split
  · rfl
  · have hd : 0<924*k := by omega
    rw [pow_two] at hL hR hle hre
    have hl : L≤ min 30 (t*t/(924*k)) :=
      le_min (by omega) ((Nat.le_div_iff_mul_le hd).2 (by simpa [Nat.mul_comm] using hL))
    have hr : R≤ min 30 ((3131438992-t*t)/(924*k)) := by
      apply le_min (by omega)
      apply (Nat.le_div_iff_mul_le hd).2
      rw [Nat.mul_comm]; omega
    have a:=side_ge (rule (h%32)) false hl (by simpa using hle)
    have b:=side_ge (rule (h/32)) true hr (by simpa using hre)
    simp only [decide_eq_false_iff_not]
    omega

end Hint
end Axis398

namespace Axis398
open OMA.S_oeis_a398603

theorem tip_ge {v j high p n : Nat} (hn : n≤high) (hr : j≤n → P1 v) :
    n≤tip v j high p := by
  unfold tip
  split
  · rename_i h
    by_contra! hne
    have := isBadFactor_false (hr (by omega)) p
    simp [this] at h
  · exact hn

theorem exceptional_false {t k L R : Nat} (hk : 0<k) (hlen : L+R=30)
    (hL : 924*k*L≤t^2) (hR : t^2+924*k*R<3131438993)
    (hle : ∀j≤L, P1 (t^2-924*k*j)) (hre : ∀j≤R, P1 (t^2+924*k*j)) :
    exceptional t k=false := by
  unfold exceptional
  rw [pow_two] at hL hR hle hre
  have hd : 0<924*k := by omega
  have hl : L≤ min 30 (t*t/(924*k)) :=
    le_min (by omega) ((Nat.le_div_iff_mul_le hd).2 (by simpa [Nat.mul_comm] using hL))
  have hr : R≤ min 30 ((3131438992-t*t)/(924*k)) := by
    apply le_min (by omega)
    apply (Nat.le_div_iff_mul_le hd).2
    rw [Nat.mul_comm]; omega
  dsimp only
  apply decide_eq_false_iff_not.mpr
  intro bad
  exact (by omega : ¬L+R<30)
    (Nat.lt_of_le_of_lt (Nat.add_le_add (tip_ge hl (hle _)) (tip_ge hr (hre _))) bad)

theorem thinSet_sound {t f b h k : Nat} (hh : thinSet t f b h=true) (hb : b.testBit k=true) :
    ∃ c, thinReject t k c=true := by
  induction f generalizing b h with
  | zero =>
    have hz : b=0 := by simpa [thinSet] using hh
    simp [hz] at hb
  | succ f ih =>
    have hn : b≠0 := by intro e; simp [e] at hb
    simp only [thinSet,if_neg hn,Bool.and_eq_true] at hh
    by_cases hj : topIndex 17 b=k
    · exact ⟨_,hj ▸ hh.1⟩
    · apply ih hh.2
      simp [Nat.testBit_xor,Nat.testBit_two_pow,hj,hb]

end Axis398

namespace Axis398
open OMA.S_oeis_a398603

def fullCheck (t : Nat) : Bool := thinSet t 1024 (guardedMask t%2^112967) (Hint.row t)

theorem fullCheck_excludes {t k L R : ℕ} (hc : fullCheck t=true) (hk : 0<k)
    (hlen : L+R=30) (hL : 924*k*L≤t^2) (hR : t^2+924*k*R<3131438993)
    (hle : ∀j≤L, P1 (t^2-924*k*j)) (hre : ∀j≤R, P1 (t^2+924*k*j)) : False := by
  have split : 924*k*30=924*k*L+924*k*R := by rw [← Nat.mul_add,hlen]
  have lim : k<112967 := by omega
  have bit:=guardedMask_bit hk hlen hL hR hle hre
  obtain ⟨a,ha⟩:=thinSet_sound hc (k:=k) (by simpa only [Nat.testBit_mod_two_pow,decide_eq_true lim,Bool.true_and] using bit)
  have r : thinReject t k a=false := by
    unfold thinReject
    split
    · exact exceptional_false hk hlen hL hR hle hre
    · exact Hint.reject_false hk hlen hL hR hle hre a
  exact Bool.noConfusion (r.symm.trans ha)
end Axis398

namespace Axis398
open OMA.S_oeis_a398603

def axisCap : ℕ → ℕ
  | 31 => 25371361
  | 32 => 26143825
  | 33 => 33344305
  | 34 => 852688273
  | 35 => 1138267241
  | 36 => 3106000349
  | 37 => 3131438993
  | _ => 0

def NoAxis (n E : ℕ) : Prop :=
  ¬ ∃ t k L R : ℕ, 0<t ∧ 0<k ∧ L+R=n-1 ∧ 924*k*L ≤ t^2 ∧
    t^2+924*k*R<E ∧ Nat.Coprime t 462 ∧ (∀ p : ℕ, p.Prime → p%4=1 → ¬ p∣t) ∧
    (∀ j ≤ L, P1 (t^2-924*k*j)) ∧ (∀ j ≤ R, P1 (t^2+924*k*j))

theorem finish_checked_axes (checks : ∀ n, 31 ≤ n → n ≤ 37 → NoAxis n (axisCap n)) :
    OMA.R_oeis_a398603_R1_H1_R2.H2 := by
  intro n hn hu m k hk hm hb hr
  rintro ⟨i,t,hi,he,hp⟩
  have hl : m < axisCap n := by interval_cases n <;> exact hb
  exact checks n (by omega) hu (normalized (by omega) (by positivity) hm hl hr hi he hp)

theorem finish_one_axis_check (check : NoAxis 31 3131438993) :
    OMA.R_oeis_a398603_R1_H1_R2.H2 := by
  apply finish_checked_axes
  intro n hn hu
  have cap : axisCap n ≤ 3131438993 := by interval_cases n <;> decide
  rintro ⟨t,k,L,R,ht,hk,hlen,hl,hr,hcop,hpr,hlrep,hrrep⟩
  let l := min L 30
  have hl' : l ≤ L := min_le_left _ _
  have hl30 : l ≤ 30 := min_le_right _ _
  have hr' : 30-l ≤ R := by dsimp [l]; omega
  apply check
  refine ⟨t,k,l,30-l,ht,hk,by omega,?_,?_,hcop,hpr,?_,?_⟩
  · exact (Nat.mul_le_mul_left _ hl').trans hl
  · exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left _ hr') _) (lt_of_lt_of_le hr cap)
  · exact fun j hj => hlrep j (hj.trans hl')
  · exact fun j hj => hrrep j (hj.trans hr')

end Axis398

namespace Axis398
open OMA.S_oeis_a398603

theorem finish_from_axis_checks (check : ℕ → Bool)
    (covered : ∀ t, 1 ≤ t → t < 55960 → axisAllowed t = true → check t = true)
    (excludes : ∀ {t k L R : ℕ}, check t = true → 0 < k → L+R=30 →
      924*k*L ≤ t^2 → t^2+924*k*R<3131438993 →
      (∀ j ≤ L, P1 (t^2-924*k*j)) → (∀ j ≤ R, P1 (t^2+924*k*j)) → False) :
    OMA.R_oeis_a398603_R1_H1_R2.H2 := by
  apply finish_one_axis_check
  rintro ⟨t,k,L,R,ht,hk,hlen,hl,hr,hcop,hpr,hlrep,hrrep⟩
  have htbound : t < 55960 := by
    by_contra! h
    have hsq := Nat.pow_le_pow_left h 2
    change 3131521600 ≤ t^2 at hsq
    omega
  exact excludes (covered t ht htbound (axisAllowed_of_normalized hcop hpr)) hk hlen hl hr hlrep hrrep

end Axis398

namespace Axis398

private def coveredRange (lo hi : ℕ) : Prop :=
  ∀ t, lo ≤ t → t < hi → axisGateFast t = true → fullCheck t = true

private theorem coverBlock (lo len : ℕ)
    (h : axisIntervalFast fullCheck lo len = true) : coveredRange lo (lo+len) :=
  fun _ hl hh hg => axisIntervalFast_sound h hl hh hg

private theorem coverJoin {a b c : ℕ} (h₁ : coveredRange a b) (h₂ : coveredRange b c) :
    coveredRange a c := by
  intro t ha hc hg
  by_cases hb : t < b
  · exact h₁ t ha hb hg
  · exact h₂ t (Nat.le_of_not_gt hb) hc hg

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_1_129 : coveredRange 1 129 :=
  coverBlock 1 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_129_257 : coveredRange 129 257 :=
  coverBlock 129 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_257_385 : coveredRange 257 385 :=
  coverBlock 257 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_385_513 : coveredRange 385 513 :=
  coverBlock 385 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_513_641 : coveredRange 513 641 :=
  coverBlock 513 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_641_769 : coveredRange 641 769 :=
  coverBlock 641 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_769_897 : coveredRange 769 897 :=
  coverBlock 769 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_897_1025 : coveredRange 897 1025 :=
  coverBlock 897 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_1025_1153 : coveredRange 1025 1153 :=
  coverBlock 1025 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_1153_1281 : coveredRange 1153 1281 :=
  coverBlock 1153 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_1281_1409 : coveredRange 1281 1409 :=
  coverBlock 1281 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_1409_1537 : coveredRange 1409 1537 :=
  coverBlock 1409 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_1537_1665 : coveredRange 1537 1665 :=
  coverBlock 1537 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_1665_1793 : coveredRange 1665 1793 :=
  coverBlock 1665 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_1793_1921 : coveredRange 1793 1921 :=
  coverBlock 1793 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_1921_2049 : coveredRange 1921 2049 :=
  coverBlock 1921 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_2049_2177 : coveredRange 2049 2177 :=
  coverBlock 2049 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_2177_2305 : coveredRange 2177 2305 :=
  coverBlock 2177 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_2305_2433 : coveredRange 2305 2433 :=
  coverBlock 2305 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_2433_2561 : coveredRange 2433 2561 :=
  coverBlock 2433 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_2561_2689 : coveredRange 2561 2689 :=
  coverBlock 2561 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_2689_2817 : coveredRange 2689 2817 :=
  coverBlock 2689 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_2817_2945 : coveredRange 2817 2945 :=
  coverBlock 2817 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_2945_3073 : coveredRange 2945 3073 :=
  coverBlock 2945 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_3073_3201 : coveredRange 3073 3201 :=
  coverBlock 3073 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_3201_3329 : coveredRange 3201 3329 :=
  coverBlock 3201 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_3329_3457 : coveredRange 3329 3457 :=
  coverBlock 3329 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_3457_3585 : coveredRange 3457 3585 :=
  coverBlock 3457 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_3585_3713 : coveredRange 3585 3713 :=
  coverBlock 3585 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_3713_3841 : coveredRange 3713 3841 :=
  coverBlock 3713 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_3841_3969 : coveredRange 3841 3969 :=
  coverBlock 3841 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_3969_4097 : coveredRange 3969 4097 :=
  coverBlock 3969 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_4097_4225 : coveredRange 4097 4225 :=
  coverBlock 4097 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_4225_4353 : coveredRange 4225 4353 :=
  coverBlock 4225 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_4353_4481 : coveredRange 4353 4481 :=
  coverBlock 4353 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_4481_4609 : coveredRange 4481 4609 :=
  coverBlock 4481 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_4609_4737 : coveredRange 4609 4737 :=
  coverBlock 4609 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_4737_4865 : coveredRange 4737 4865 :=
  coverBlock 4737 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_4865_4993 : coveredRange 4865 4993 :=
  coverBlock 4865 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_4993_5121 : coveredRange 4993 5121 :=
  coverBlock 4993 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_5121_5249 : coveredRange 5121 5249 :=
  coverBlock 5121 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_5249_5377 : coveredRange 5249 5377 :=
  coverBlock 5249 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_5377_5505 : coveredRange 5377 5505 :=
  coverBlock 5377 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_5505_5633 : coveredRange 5505 5633 :=
  coverBlock 5505 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_5633_5761 : coveredRange 5633 5761 :=
  coverBlock 5633 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_5761_5889 : coveredRange 5761 5889 :=
  coverBlock 5761 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_5889_6017 : coveredRange 5889 6017 :=
  coverBlock 5889 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_6017_6145 : coveredRange 6017 6145 :=
  coverBlock 6017 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_6145_6273 : coveredRange 6145 6273 :=
  coverBlock 6145 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_6273_6401 : coveredRange 6273 6401 :=
  coverBlock 6273 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_6401_6529 : coveredRange 6401 6529 :=
  coverBlock 6401 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_6529_6657 : coveredRange 6529 6657 :=
  coverBlock 6529 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_6657_6785 : coveredRange 6657 6785 :=
  coverBlock 6657 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_6785_6913 : coveredRange 6785 6913 :=
  coverBlock 6785 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_6913_7041 : coveredRange 6913 7041 :=
  coverBlock 6913 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_7041_7169 : coveredRange 7041 7169 :=
  coverBlock 7041 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_7169_7297 : coveredRange 7169 7297 :=
  coverBlock 7169 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_7297_7425 : coveredRange 7297 7425 :=
  coverBlock 7297 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_7425_7553 : coveredRange 7425 7553 :=
  coverBlock 7425 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_7553_7681 : coveredRange 7553 7681 :=
  coverBlock 7553 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_7681_7809 : coveredRange 7681 7809 :=
  coverBlock 7681 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_7809_7937 : coveredRange 7809 7937 :=
  coverBlock 7809 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_7937_8065 : coveredRange 7937 8065 :=
  coverBlock 7937 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_8065_8193 : coveredRange 8065 8193 :=
  coverBlock 8065 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_8193_8321 : coveredRange 8193 8321 :=
  coverBlock 8193 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_8321_8449 : coveredRange 8321 8449 :=
  coverBlock 8321 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_8449_8577 : coveredRange 8449 8577 :=
  coverBlock 8449 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_8577_8705 : coveredRange 8577 8705 :=
  coverBlock 8577 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_8705_8833 : coveredRange 8705 8833 :=
  coverBlock 8705 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_8833_8961 : coveredRange 8833 8961 :=
  coverBlock 8833 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_8961_9089 : coveredRange 8961 9089 :=
  coverBlock 8961 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_9089_9217 : coveredRange 9089 9217 :=
  coverBlock 9089 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_9217_9345 : coveredRange 9217 9345 :=
  coverBlock 9217 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_9345_9473 : coveredRange 9345 9473 :=
  coverBlock 9345 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_9473_9601 : coveredRange 9473 9601 :=
  coverBlock 9473 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_9601_9729 : coveredRange 9601 9729 :=
  coverBlock 9601 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_9729_9857 : coveredRange 9729 9857 :=
  coverBlock 9729 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_9857_9985 : coveredRange 9857 9985 :=
  coverBlock 9857 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_9985_10113 : coveredRange 9985 10113 :=
  coverBlock 9985 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_10113_10241 : coveredRange 10113 10241 :=
  coverBlock 10113 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_10241_10369 : coveredRange 10241 10369 :=
  coverBlock 10241 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_10369_10497 : coveredRange 10369 10497 :=
  coverBlock 10369 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_10497_10625 : coveredRange 10497 10625 :=
  coverBlock 10497 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_10625_10753 : coveredRange 10625 10753 :=
  coverBlock 10625 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_10753_10881 : coveredRange 10753 10881 :=
  coverBlock 10753 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_10881_11009 : coveredRange 10881 11009 :=
  coverBlock 10881 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_11009_11137 : coveredRange 11009 11137 :=
  coverBlock 11009 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_11137_11265 : coveredRange 11137 11265 :=
  coverBlock 11137 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_11265_11393 : coveredRange 11265 11393 :=
  coverBlock 11265 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_11393_11521 : coveredRange 11393 11521 :=
  coverBlock 11393 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_11521_11649 : coveredRange 11521 11649 :=
  coverBlock 11521 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_11649_11777 : coveredRange 11649 11777 :=
  coverBlock 11649 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_11777_11905 : coveredRange 11777 11905 :=
  coverBlock 11777 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_11905_12033 : coveredRange 11905 12033 :=
  coverBlock 11905 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_12033_12161 : coveredRange 12033 12161 :=
  coverBlock 12033 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_12161_12289 : coveredRange 12161 12289 :=
  coverBlock 12161 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_12289_12417 : coveredRange 12289 12417 :=
  coverBlock 12289 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_12417_12545 : coveredRange 12417 12545 :=
  coverBlock 12417 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_12545_12673 : coveredRange 12545 12673 :=
  coverBlock 12545 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_12673_12801 : coveredRange 12673 12801 :=
  coverBlock 12673 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_12801_12929 : coveredRange 12801 12929 :=
  coverBlock 12801 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_12929_13057 : coveredRange 12929 13057 :=
  coverBlock 12929 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_13057_13185 : coveredRange 13057 13185 :=
  coverBlock 13057 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_13185_13313 : coveredRange 13185 13313 :=
  coverBlock 13185 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_13313_13441 : coveredRange 13313 13441 :=
  coverBlock 13313 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_13441_13547 : coveredRange 13441 13547 :=
  coverBlock 13441 106 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_13547_13548 : coveredRange 13547 13548 :=
  coverBlock 13547 1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_13548_13676 : coveredRange 13548 13676 :=
  coverBlock 13548 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_13676_13804 : coveredRange 13676 13804 :=
  coverBlock 13676 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_13804_13932 : coveredRange 13804 13932 :=
  coverBlock 13804 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_13932_14060 : coveredRange 13932 14060 :=
  coverBlock 13932 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_14060_14188 : coveredRange 14060 14188 :=
  coverBlock 14060 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_14188_14316 : coveredRange 14188 14316 :=
  coverBlock 14188 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_14316_14444 : coveredRange 14316 14444 :=
  coverBlock 14316 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_14444_14572 : coveredRange 14444 14572 :=
  coverBlock 14444 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_14572_14700 : coveredRange 14572 14700 :=
  coverBlock 14572 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_14700_14828 : coveredRange 14700 14828 :=
  coverBlock 14700 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_14828_14939 : coveredRange 14828 14939 :=
  coverBlock 14828 111 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_14939_15067 : coveredRange 14939 15067 :=
  coverBlock 14939 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_15067_15195 : coveredRange 15067 15195 :=
  coverBlock 15067 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_15195_15323 : coveredRange 15195 15323 :=
  coverBlock 15195 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_15323_15451 : coveredRange 15323 15451 :=
  coverBlock 15323 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_15451_15579 : coveredRange 15451 15579 :=
  coverBlock 15451 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_15579_15707 : coveredRange 15579 15707 :=
  coverBlock 15579 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_15707_15835 : coveredRange 15707 15835 :=
  coverBlock 15707 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_15835_15963 : coveredRange 15835 15963 :=
  coverBlock 15835 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_15963_16091 : coveredRange 15963 16091 :=
  coverBlock 15963 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_16091_16219 : coveredRange 16091 16219 :=
  coverBlock 16091 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_16219_16347 : coveredRange 16219 16347 :=
  coverBlock 16219 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_16347_16399 : coveredRange 16347 16399 :=
  coverBlock 16347 52 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_16399_16400 : coveredRange 16399 16400 :=
  coverBlock 16399 1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_16400_16528 : coveredRange 16400 16528 :=
  coverBlock 16400 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_16528_16656 : coveredRange 16528 16656 :=
  coverBlock 16528 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_16656_16784 : coveredRange 16656 16784 :=
  coverBlock 16656 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_16784_16912 : coveredRange 16784 16912 :=
  coverBlock 16784 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_16912_17011 : coveredRange 16912 17011 :=
  coverBlock 16912 99 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_17011_17139 : coveredRange 17011 17139 :=
  coverBlock 17011 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_17139_17267 : coveredRange 17139 17267 :=
  coverBlock 17139 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_17267_17395 : coveredRange 17267 17395 :=
  coverBlock 17267 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_17395_17523 : coveredRange 17395 17523 :=
  coverBlock 17395 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_17523_17651 : coveredRange 17523 17651 :=
  coverBlock 17523 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_17651_17779 : coveredRange 17651 17779 :=
  coverBlock 17651 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_17779_17907 : coveredRange 17779 17907 :=
  coverBlock 17779 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_17907_18035 : coveredRange 17907 18035 :=
  coverBlock 17907 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_18035_18163 : coveredRange 18035 18163 :=
  coverBlock 18035 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_18163_18259 : coveredRange 18163 18259 :=
  coverBlock 18163 96 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_18259_18387 : coveredRange 18259 18387 :=
  coverBlock 18259 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_18387_18515 : coveredRange 18387 18515 :=
  coverBlock 18387 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_18515_18643 : coveredRange 18515 18643 :=
  coverBlock 18515 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_18643_18771 : coveredRange 18643 18771 :=
  coverBlock 18643 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_18771_18791 : coveredRange 18771 18791 :=
  coverBlock 18771 20 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_18791_18792 : coveredRange 18791 18792 :=
  coverBlock 18791 1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_18792_18920 : coveredRange 18792 18920 :=
  coverBlock 18792 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_18920_19048 : coveredRange 18920 19048 :=
  coverBlock 18920 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_19048_19176 : coveredRange 19048 19176 :=
  coverBlock 19048 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_19176_19304 : coveredRange 19176 19304 :=
  coverBlock 19176 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_19304_19432 : coveredRange 19304 19432 :=
  coverBlock 19304 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_19432_19560 : coveredRange 19432 19560 :=
  coverBlock 19432 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_19560_19688 : coveredRange 19560 19688 :=
  coverBlock 19560 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_19688_19816 : coveredRange 19688 19816 :=
  coverBlock 19688 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_19816_19933 : coveredRange 19816 19933 :=
  coverBlock 19816 117 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_19933_20061 : coveredRange 19933 20061 :=
  coverBlock 19933 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_20061_20189 : coveredRange 20061 20189 :=
  coverBlock 20061 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_20189_20317 : coveredRange 20189 20317 :=
  coverBlock 20189 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_20317_20429 : coveredRange 20317 20429 :=
  coverBlock 20317 112 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_20429_20539 : coveredRange 20429 20539 :=
  coverBlock 20429 110 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_20539_20540 : coveredRange 20539 20540 :=
  coverBlock 20539 1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_20540_20668 : coveredRange 20540 20668 :=
  coverBlock 20540 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_20668_20796 : coveredRange 20668 20796 :=
  coverBlock 20668 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_20796_20924 : coveredRange 20796 20924 :=
  coverBlock 20796 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_20924_21011 : coveredRange 20924 21011 :=
  coverBlock 20924 87 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_21011_21139 : coveredRange 21011 21139 :=
  coverBlock 21011 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_21139_21267 : coveredRange 21139 21267 :=
  coverBlock 21139 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_21267_21395 : coveredRange 21267 21395 :=
  coverBlock 21267 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_21395_21523 : coveredRange 21395 21523 :=
  coverBlock 21395 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_21523_21651 : coveredRange 21523 21651 :=
  coverBlock 21523 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_21651_21779 : coveredRange 21651 21779 :=
  coverBlock 21651 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_21779_21869 : coveredRange 21779 21869 :=
  coverBlock 21779 90 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_21869_21997 : coveredRange 21869 21997 :=
  coverBlock 21869 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_21997_22103 : coveredRange 21997 22103 :=
  coverBlock 21997 106 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_22103_22104 : coveredRange 22103 22104 :=
  coverBlock 22103 1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_22104_22232 : coveredRange 22104 22232 :=
  coverBlock 22104 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_22232_22289 : coveredRange 22232 22289 :=
  coverBlock 22232 57 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_22289_22361 : coveredRange 22289 22361 :=
  coverBlock 22289 72 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_22361_22489 : coveredRange 22361 22489 :=
  coverBlock 22361 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_22489_22571 : coveredRange 22489 22571 :=
  coverBlock 22489 82 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_22571_22691 : coveredRange 22571 22691 :=
  coverBlock 22571 120 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_22691_22747 : coveredRange 22691 22747 :=
  coverBlock 22691 56 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_22747_22751 : coveredRange 22747 22751 :=
  coverBlock 22747 4 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_22751_22879 : coveredRange 22751 22879 :=
  coverBlock 22751 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_22879_23007 : coveredRange 22879 23007 :=
  coverBlock 22879 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_23007_23135 : coveredRange 23007 23135 :=
  coverBlock 23007 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_23135_23263 : coveredRange 23135 23263 :=
  coverBlock 23135 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_23263_23391 : coveredRange 23263 23391 :=
  coverBlock 23263 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_23391_23459 : coveredRange 23391 23459 :=
  coverBlock 23391 68 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_23459_23587 : coveredRange 23459 23587 :=
  coverBlock 23459 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_23587_23715 : coveredRange 23587 23715 :=
  coverBlock 23587 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_23715_23843 : coveredRange 23715 23843 :=
  coverBlock 23715 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_23843_23971 : coveredRange 23843 23971 :=
  coverBlock 23843 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_23971_24099 : coveredRange 23971 24099 :=
  coverBlock 23971 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_24099_24187 : coveredRange 24099 24187 :=
  coverBlock 24099 88 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_24187_24301 : coveredRange 24187 24301 :=
  coverBlock 24187 114 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_24301_24408 : coveredRange 24301 24408 :=
  coverBlock 24301 107 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_24408_24529 : coveredRange 24408 24529 :=
  coverBlock 24408 121 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_24529_24618 : coveredRange 24529 24618 :=
  coverBlock 24529 89 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_24618_24746 : coveredRange 24618 24746 :=
  coverBlock 24618 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_24746_24863 : coveredRange 24746 24863 :=
  coverBlock 24746 117 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_24863_24881 : coveredRange 24863 24881 :=
  coverBlock 24863 18 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_24881_25001 : coveredRange 24881 25001 :=
  coverBlock 24881 120 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_25001_25093 : coveredRange 25001 25093 :=
  coverBlock 25001 92 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_25093_25141 : coveredRange 25093 25141 :=
  coverBlock 25093 48 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_25141_25241 : coveredRange 25141 25241 :=
  coverBlock 25141 100 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_25241_25327 : coveredRange 25241 25327 :=
  coverBlock 25241 86 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_25327_25328 : coveredRange 25327 25328 :=
  coverBlock 25327 1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_25328_25423 : coveredRange 25328 25423 :=
  coverBlock 25328 95 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_25423_25523 : coveredRange 25423 25523 :=
  coverBlock 25423 100 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_25523_25637 : coveredRange 25523 25637 :=
  coverBlock 25523 114 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_25637_25757 : coveredRange 25637 25757 :=
  coverBlock 25637 120 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_25757_25783 : coveredRange 25757 25783 :=
  coverBlock 25757 26 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_25783_25784 : coveredRange 25783 25784 :=
  coverBlock 25783 1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_25784_25901 : coveredRange 25784 25901 :=
  coverBlock 25784 117 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_25901_26009 : coveredRange 25901 26009 :=
  coverBlock 25901 108 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_26009_26137 : coveredRange 26009 26137 :=
  coverBlock 26009 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_26137_26265 : coveredRange 26137 26265 :=
  coverBlock 26137 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_26265_26393 : coveredRange 26265 26393 :=
  coverBlock 26265 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_26393_26473 : coveredRange 26393 26473 :=
  coverBlock 26393 80 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_26473_26581 : coveredRange 26473 26581 :=
  coverBlock 26473 108 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_26581_26688 : coveredRange 26581 26688 :=
  coverBlock 26581 107 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_26688_26753 : coveredRange 26688 26753 :=
  coverBlock 26688 65 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_26753_26881 : coveredRange 26753 26881 :=
  coverBlock 26753 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_26881_26987 : coveredRange 26881 26987 :=
  coverBlock 26881 106 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_26987_27113 : coveredRange 26987 27113 :=
  coverBlock 26987 126 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_27113_27239 : coveredRange 27113 27239 :=
  coverBlock 27113 126 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_27239_27317 : coveredRange 27239 27317 :=
  coverBlock 27239 78 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_27317_27427 : coveredRange 27317 27427 :=
  coverBlock 27317 110 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_27427_27539 : coveredRange 27427 27539 :=
  coverBlock 27427 112 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_27539_27649 : coveredRange 27539 27649 :=
  coverBlock 27539 110 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_27649_27683 : coveredRange 27649 27683 :=
  coverBlock 27649 34 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_27683_27684 : coveredRange 27683 27684 :=
  coverBlock 27683 1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_27684_27812 : coveredRange 27684 27812 :=
  coverBlock 27684 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_27812_27940 : coveredRange 27812 27940 :=
  coverBlock 27812 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_27940_28068 : coveredRange 27940 28068 :=
  coverBlock 27940 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_28068_28129 : coveredRange 28068 28129 :=
  coverBlock 28068 61 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_28129_28177 : coveredRange 28129 28177 :=
  coverBlock 28129 48 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_28177_28253 : coveredRange 28177 28253 :=
  coverBlock 28177 76 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_28253_28313 : coveredRange 28253 28313 :=
  coverBlock 28253 60 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_28313_28361 : coveredRange 28313 28361 :=
  coverBlock 28313 48 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_28361_28489 : coveredRange 28361 28489 :=
  coverBlock 28361 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_28489_28559 : coveredRange 28489 28559 :=
  coverBlock 28489 70 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_28559_28687 : coveredRange 28559 28687 :=
  coverBlock 28559 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_28687_28807 : coveredRange 28687 28807 :=
  coverBlock 28687 120 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_28807_28935 : coveredRange 28807 28935 :=
  coverBlock 28807 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_28935_28969 : coveredRange 28935 28969 :=
  coverBlock 28935 34 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_28969_29097 : coveredRange 28969 29097 :=
  coverBlock 28969 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_29097_29225 : coveredRange 29097 29225 :=
  coverBlock 29097 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_29225_29279 : coveredRange 29225 29279 :=
  coverBlock 29225 54 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_29279_29280 : coveredRange 29279 29280 :=
  coverBlock 29279 1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_29280_29357 : coveredRange 29280 29357 :=
  coverBlock 29280 77 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_29357_29411 : coveredRange 29357 29411 :=
  coverBlock 29357 54 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_29411_29423 : coveredRange 29411 29423 :=
  coverBlock 29411 12 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_29423_29532 : coveredRange 29423 29532 :=
  coverBlock 29423 109 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_29532_29660 : coveredRange 29532 29660 :=
  coverBlock 29532 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_29660_29693 : coveredRange 29660 29693 :=
  coverBlock 29660 33 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_29693_29724 : coveredRange 29693 29724 :=
  coverBlock 29693 31 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_29724_29849 : coveredRange 29724 29849 :=
  coverBlock 29724 125 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_29849_29963 : coveredRange 29849 29963 :=
  coverBlock 29849 114 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_29963_29969 : coveredRange 29963 29969 :=
  coverBlock 29963 6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_29969_29977 : coveredRange 29969 29977 :=
  coverBlock 29969 8 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_29977_30049 : coveredRange 29977 30049 :=
  coverBlock 29977 72 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_30049_30077 : coveredRange 30049 30077 :=
  coverBlock 30049 28 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_30077_30187 : coveredRange 30077 30187 :=
  coverBlock 30077 110 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_30187_30315 : coveredRange 30187 30315 :=
  coverBlock 30187 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_30315_30403 : coveredRange 30315 30403 :=
  coverBlock 30315 88 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_30403_30521 : coveredRange 30403 30521 :=
  coverBlock 30403 118 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_30521_30602 : coveredRange 30521 30602 :=
  coverBlock 30521 81 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_30602_30659 : coveredRange 30602 30659 :=
  coverBlock 30602 57 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_30659_30660 : coveredRange 30659 30660 :=
  coverBlock 30659 1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_30660_30763 : coveredRange 30660 30763 :=
  coverBlock 30660 103 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_30763_30891 : coveredRange 30763 30891 :=
  coverBlock 30763 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_30891_30973 : coveredRange 30891 30973 :=
  coverBlock 30891 82 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_30973_31027 : coveredRange 30973 31027 :=
  coverBlock 30973 54 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_31027_31028 : coveredRange 31027 31028 :=
  coverBlock 31027 1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_31028_31156 : coveredRange 31028 31156 :=
  coverBlock 31028 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_31156_31211 : coveredRange 31156 31211 :=
  coverBlock 31156 55 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_31211_31212 : coveredRange 31211 31212 :=
  coverBlock 31211 1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_31212_31319 : coveredRange 31212 31319 :=
  coverBlock 31212 107 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_31319_31441 : coveredRange 31319 31441 :=
  coverBlock 31319 122 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_31441_31531 : coveredRange 31441 31531 :=
  coverBlock 31441 90 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_31531_31597 : coveredRange 31531 31597 :=
  coverBlock 31531 66 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_31597_31673 : coveredRange 31597 31673 :=
  coverBlock 31597 76 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_31673_31777 : coveredRange 31673 31777 :=
  coverBlock 31673 104 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_31777_31905 : coveredRange 31777 31905 :=
  coverBlock 31777 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_31905_32033 : coveredRange 31905 32033 :=
  coverBlock 31905 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_32033_32159 : coveredRange 32033 32159 :=
  coverBlock 32033 126 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_32159_32192 : coveredRange 32159 32192 :=
  coverBlock 32159 33 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_32192_32282 : coveredRange 32192 32282 :=
  coverBlock 32192 90 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_32282_32410 : coveredRange 32282 32410 :=
  coverBlock 32282 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_32410_32538 : coveredRange 32410 32538 :=
  coverBlock 32410 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_32538_32666 : coveredRange 32538 32666 :=
  coverBlock 32538 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_32666_32729 : coveredRange 32666 32729 :=
  coverBlock 32666 63 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_32729_32737 : coveredRange 32729 32737 :=
  coverBlock 32729 8 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_32737_32821 : coveredRange 32737 32821 :=
  coverBlock 32737 84 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_32821_32849 : coveredRange 32821 32849 :=
  coverBlock 32821 28 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_32849_32953 : coveredRange 32849 32953 :=
  coverBlock 32849 104 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_32953_33081 : coveredRange 32953 33081 :=
  coverBlock 32953 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_33081_33101 : coveredRange 33081 33101 :=
  coverBlock 33081 20 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_33101_33193 : coveredRange 33101 33193 :=
  coverBlock 33101 92 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_33193_33233 : coveredRange 33193 33233 :=
  coverBlock 33193 40 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_33233_33331 : coveredRange 33233 33331 :=
  coverBlock 33233 98 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_33331_33374 : coveredRange 33331 33374 :=
  coverBlock 33331 43 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_33374_33502 : coveredRange 33374 33502 :=
  coverBlock 33374 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_33502_33511 : coveredRange 33502 33511 :=
  coverBlock 33502 9 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_33511_33512 : coveredRange 33511 33512 :=
  coverBlock 33511 1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_33512_33619 : coveredRange 33512 33619 :=
  coverBlock 33512 107 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_33619_33701 : coveredRange 33619 33701 :=
  coverBlock 33619 82 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_33701_33821 : coveredRange 33701 33821 :=
  coverBlock 33701 120 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_33821_33833 : coveredRange 33821 33833 :=
  coverBlock 33821 12 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_33833_33871 : coveredRange 33833 33871 :=
  coverBlock 33833 38 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_33871_33967 : coveredRange 33871 33967 :=
  coverBlock 33871 96 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_33967_34095 : coveredRange 33967 34095 :=
  coverBlock 33967 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_34095_34169 : coveredRange 34095 34169 :=
  coverBlock 34095 74 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_34169_34201 : coveredRange 34169 34201 :=
  coverBlock 34169 32 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_34201_34267 : coveredRange 34201 34267 :=
  coverBlock 34201 66 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_34267_34395 : coveredRange 34267 34395 :=
  coverBlock 34267 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_34395_34477 : coveredRange 34395 34477 :=
  coverBlock 34395 82 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_34477_34523 : coveredRange 34477 34523 :=
  coverBlock 34477 46 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_34523_34524 : coveredRange 34523 34524 :=
  coverBlock 34523 1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_34524_34637 : coveredRange 34524 34637 :=
  coverBlock 34524 113 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_34637_34739 : coveredRange 34637 34739 :=
  coverBlock 34637 102 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_34739_34751 : coveredRange 34739 34751 :=
  coverBlock 34739 12 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_34751_34752 : coveredRange 34751 34752 :=
  coverBlock 34751 1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_34752_34777 : coveredRange 34752 34777 :=
  coverBlock 34752 25 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_34777_34819 : coveredRange 34777 34819 :=
  coverBlock 34777 42 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_34819_34921 : coveredRange 34819 34921 :=
  coverBlock 34819 102 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_34921_35029 : coveredRange 34921 35029 :=
  coverBlock 34921 108 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_35029_35059 : coveredRange 35029 35059 :=
  coverBlock 35029 30 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_35059_35131 : coveredRange 35059 35131 :=
  coverBlock 35059 72 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_35131_35159 : coveredRange 35131 35159 :=
  coverBlock 35131 28 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_35159_35251 : coveredRange 35159 35251 :=
  coverBlock 35159 92 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_35251_35379 : coveredRange 35251 35379 :=
  coverBlock 35251 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_35379_35443 : coveredRange 35379 35443 :=
  coverBlock 35379 64 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_35443_35444 : coveredRange 35443 35444 :=
  coverBlock 35443 1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_35444_35491 : coveredRange 35444 35491 :=
  coverBlock 35444 47 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_35491_35592 : coveredRange 35491 35592 :=
  coverBlock 35491 101 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_35592_35720 : coveredRange 35592 35720 :=
  coverBlock 35592 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_35720_35848 : coveredRange 35720 35848 :=
  coverBlock 35720 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_35848_35879 : coveredRange 35848 35879 :=
  coverBlock 35848 31 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_35879_36007 : coveredRange 35879 36007 :=
  coverBlock 35879 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_36007_36053 : coveredRange 36007 36053 :=
  coverBlock 36007 46 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_36053_36133 : coveredRange 36053 36133 :=
  coverBlock 36053 80 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_36133_36191 : coveredRange 36133 36191 :=
  coverBlock 36133 58 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_36191_36271 : coveredRange 36191 36271 :=
  coverBlock 36191 80 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_36271_36272 : coveredRange 36271 36272 :=
  coverBlock 36271 1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_36272_36317 : coveredRange 36272 36317 :=
  coverBlock 36272 45 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_36317_36409 : coveredRange 36317 36409 :=
  coverBlock 36317 92 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_36409_36467 : coveredRange 36409 36467 :=
  coverBlock 36409 58 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_36467_36577 : coveredRange 36467 36577 :=
  coverBlock 36467 110 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_36577_36689 : coveredRange 36577 36689 :=
  coverBlock 36577 112 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_36689_36797 : coveredRange 36689 36797 :=
  coverBlock 36689 108 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_36797_36925 : coveredRange 36797 36925 :=
  coverBlock 36797 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_36925_36961 : coveredRange 36925 36961 :=
  coverBlock 36925 36 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_36961_36989 : coveredRange 36961 36989 :=
  coverBlock 36961 28 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_36989_37073 : coveredRange 36989 37073 :=
  coverBlock 36989 84 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_37073_37183 : coveredRange 37073 37183 :=
  coverBlock 37073 110 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_37183_37237 : coveredRange 37183 37237 :=
  coverBlock 37183 54 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_37237_37363 : coveredRange 37237 37363 :=
  coverBlock 37237 126 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_37363_37423 : coveredRange 37363 37423 :=
  coverBlock 37363 60 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_37423_37551 : coveredRange 37423 37551 :=
  coverBlock 37423 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_37551_37559 : coveredRange 37551 37559 :=
  coverBlock 37551 8 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_37559_37560 : coveredRange 37559 37560 :=
  coverBlock 37559 1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_37560_37643 : coveredRange 37560 37643 :=
  coverBlock 37560 83 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_37643_37753 : coveredRange 37643 37753 :=
  coverBlock 37643 110 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_37753_37847 : coveredRange 37753 37847 :=
  coverBlock 37753 94 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_37847_37963 : coveredRange 37847 37963 :=
  coverBlock 37847 116 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_37963_38009 : coveredRange 37963 38009 :=
  coverBlock 37963 46 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_38009_38117 : coveredRange 38009 38117 :=
  coverBlock 38009 108 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_38117_38173 : coveredRange 38117 38173 :=
  coverBlock 38117 56 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_38173_38239 : coveredRange 38173 38239 :=
  coverBlock 38173 66 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_38239_38299 : coveredRange 38239 38299 :=
  coverBlock 38239 60 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_38299_38351 : coveredRange 38299 38351 :=
  coverBlock 38299 52 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_38351_38399 : coveredRange 38351 38399 :=
  coverBlock 38351 48 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_38399_38400 : coveredRange 38399 38400 :=
  coverBlock 38399 1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_38400_38528 : coveredRange 38400 38528 :=
  coverBlock 38400 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_38528_38651 : coveredRange 38528 38651 :=
  coverBlock 38528 123 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_38651_38747 : coveredRange 38651 38747 :=
  coverBlock 38651 96 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_38747_38869 : coveredRange 38747 38869 :=
  coverBlock 38747 122 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_38869_38997 : coveredRange 38869 38997 :=
  coverBlock 38869 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_38997_39077 : coveredRange 38997 39077 :=
  coverBlock 38997 80 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_39077_39107 : coveredRange 39077 39107 :=
  coverBlock 39077 30 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_39107_39197 : coveredRange 39107 39197 :=
  coverBlock 39107 90 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_39197_39325 : coveredRange 39197 39325 :=
  coverBlock 39197 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_39325_39433 : coveredRange 39325 39433 :=
  coverBlock 39325 108 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_39433_39463 : coveredRange 39433 39463 :=
  coverBlock 39433 30 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_39463_39464 : coveredRange 39463 39464 :=
  coverBlock 39463 1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_39464_39577 : coveredRange 39464 39577 :=
  coverBlock 39464 113 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_39577_39629 : coveredRange 39577 39629 :=
  coverBlock 39577 52 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_39629_39649 : coveredRange 39629 39649 :=
  coverBlock 39629 20 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_39649_39671 : coveredRange 39649 39671 :=
  coverBlock 39649 22 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_39671_39773 : coveredRange 39671 39773 :=
  coverBlock 39671 102 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_39773_39881 : coveredRange 39773 39881 :=
  coverBlock 39773 108 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_39881_39983 : coveredRange 39881 39983 :=
  coverBlock 39881 102 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_39983_40109 : coveredRange 39983 40109 :=
  coverBlock 39983 126 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_40109_40181 : coveredRange 40109 40181 :=
  coverBlock 40109 72 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_40181_40297 : coveredRange 40181 40297 :=
  coverBlock 40181 116 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_40297_40393 : coveredRange 40297 40393 :=
  coverBlock 40297 96 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_40393_40457 : coveredRange 40393 40457 :=
  coverBlock 40393 64 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_40457_40483 : coveredRange 40457 40483 :=
  coverBlock 40457 26 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_40483_40517 : coveredRange 40483 40517 :=
  coverBlock 40483 34 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_40517_40561 : coveredRange 40517 40561 :=
  coverBlock 40517 44 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_40561_40689 : coveredRange 40561 40689 :=
  coverBlock 40561 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_40689_40753 : coveredRange 40689 40753 :=
  coverBlock 40689 64 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_40753_40879 : coveredRange 40753 40879 :=
  coverBlock 40753 126 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_40879_40981 : coveredRange 40879 40981 :=
  coverBlock 40879 102 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_40981_41039 : coveredRange 40981 41039 :=
  coverBlock 40981 58 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_41039_41101 : coveredRange 41039 41101 :=
  coverBlock 41039 62 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_41101_41137 : coveredRange 41101 41137 :=
  coverBlock 41101 36 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_41137_41265 : coveredRange 41137 41265 :=
  coverBlock 41137 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_41265_41323 : coveredRange 41265 41323 :=
  coverBlock 41265 58 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_41323_41387 : coveredRange 41323 41387 :=
  coverBlock 41323 64 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_41387_41473 : coveredRange 41387 41473 :=
  coverBlock 41387 86 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_41473_41581 : coveredRange 41473 41581 :=
  coverBlock 41473 108 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_41581_41653 : coveredRange 41581 41653 :=
  coverBlock 41581 72 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_41653_41687 : coveredRange 41653 41687 :=
  coverBlock 41653 34 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_41687_41791 : coveredRange 41687 41791 :=
  coverBlock 41687 104 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_41791_41792 : coveredRange 41791 41792 :=
  coverBlock 41791 1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_41792_41819 : coveredRange 41792 41819 :=
  coverBlock 41792 27 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_41819_41820 : coveredRange 41819 41820 :=
  coverBlock 41819 1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_41820_41917 : coveredRange 41820 41917 :=
  coverBlock 41820 97 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_41917_41933 : coveredRange 41917 41933 :=
  coverBlock 41917 16 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_41933_41971 : coveredRange 41933 41971 :=
  coverBlock 41933 38 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_41971_41999 : coveredRange 41971 41999 :=
  coverBlock 41971 28 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_41999_42067 : coveredRange 41999 42067 :=
  coverBlock 41999 68 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_42067_42068 : coveredRange 42067 42068 :=
  coverBlock 42067 1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_42068_42131 : coveredRange 42068 42131 :=
  coverBlock 42068 63 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_42131_42259 : coveredRange 42131 42259 :=
  coverBlock 42131 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_42259_42377 : coveredRange 42259 42377 :=
  coverBlock 42259 118 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_42377_42451 : coveredRange 42377 42451 :=
  coverBlock 42377 74 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_42451_42488 : coveredRange 42451 42488 :=
  coverBlock 42451 37 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_42488_42527 : coveredRange 42488 42527 :=
  coverBlock 42488 39 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_42527_42528 : coveredRange 42527 42528 :=
  coverBlock 42527 1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_42528_42617 : coveredRange 42528 42617 :=
  coverBlock 42528 89 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_42617_42727 : coveredRange 42617 42727 :=
  coverBlock 42617 110 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_42727_42839 : coveredRange 42727 42839 :=
  coverBlock 42727 112 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_42839_42941 : coveredRange 42839 42941 :=
  coverBlock 42839 102 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_42941_43019 : coveredRange 42941 43019 :=
  coverBlock 42941 78 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_43019_43067 : coveredRange 43019 43067 :=
  coverBlock 43019 48 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_43067_43193 : coveredRange 43067 43193 :=
  coverBlock 43067 126 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_43193_43217 : coveredRange 43193 43217 :=
  coverBlock 43193 24 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_43217_43291 : coveredRange 43217 43291 :=
  coverBlock 43217 74 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_43291_43391 : coveredRange 43291 43391 :=
  coverBlock 43291 100 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_43391_43453 : coveredRange 43391 43453 :=
  coverBlock 43391 62 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_43453_43581 : coveredRange 43453 43581 :=
  coverBlock 43453 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_43581_43709 : coveredRange 43581 43709 :=
  coverBlock 43581 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_43709_43837 : coveredRange 43709 43837 :=
  coverBlock 43709 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_43837_43907 : coveredRange 43837 43907 :=
  coverBlock 43837 70 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_43907_43908 : coveredRange 43907 43908 :=
  coverBlock 43907 1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_43908_44036 : coveredRange 43908 44036 :=
  coverBlock 43908 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_44036_44153 : coveredRange 44036 44153 :=
  coverBlock 44036 117 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_44153_44237 : coveredRange 44153 44237 :=
  coverBlock 44153 84 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_44237_44365 : coveredRange 44237 44365 :=
  coverBlock 44237 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_44365_44413 : coveredRange 44365 44413 :=
  coverBlock 44365 48 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_44413_44441 : coveredRange 44413 44441 :=
  coverBlock 44413 28 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_44441_44521 : coveredRange 44441 44521 :=
  coverBlock 44441 80 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_44521_44609 : coveredRange 44521 44609 :=
  coverBlock 44521 88 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_44609_44677 : coveredRange 44609 44677 :=
  coverBlock 44609 68 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_44677_44805 : coveredRange 44677 44805 :=
  coverBlock 44677 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_44805_44873 : coveredRange 44805 44873 :=
  coverBlock 44805 68 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_44873_44959 : coveredRange 44873 44959 :=
  coverBlock 44873 86 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_44959_45011 : coveredRange 44959 45011 :=
  coverBlock 44959 52 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_45011_45012 : coveredRange 45011 45012 :=
  coverBlock 45011 1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_45012_45140 : coveredRange 45012 45140 :=
  coverBlock 45012 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_45140_45193 : coveredRange 45140 45193 :=
  coverBlock 45140 53 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_45193_45277 : coveredRange 45193 45277 :=
  coverBlock 45193 84 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_45277_45405 : coveredRange 45277 45405 :=
  coverBlock 45277 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_45405_45517 : coveredRange 45405 45517 :=
  coverBlock 45405 112 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_45517_45581 : coveredRange 45517 45581 :=
  coverBlock 45517 64 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_45581_45631 : coveredRange 45581 45631 :=
  coverBlock 45581 50 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_45631_45701 : coveredRange 45631 45701 :=
  coverBlock 45631 70 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_45701_45751 : coveredRange 45701 45751 :=
  coverBlock 45701 50 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_45751_45847 : coveredRange 45751 45847 :=
  coverBlock 45751 96 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_45847_45973 : coveredRange 45847 45973 :=
  coverBlock 45847 126 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_45973_45977 : coveredRange 45973 45977 :=
  coverBlock 45973 4 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_45977_46037 : coveredRange 45977 46037 :=
  coverBlock 45977 60 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_46037_46069 : coveredRange 46037 46069 :=
  coverBlock 46037 32 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_46069_46097 : coveredRange 46069 46097 :=
  coverBlock 46069 28 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_46097_46201 : coveredRange 46097 46201 :=
  coverBlock 46097 104 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_46201_46297 : coveredRange 46201 46297 :=
  coverBlock 46201 96 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_46297_46425 : coveredRange 46297 46425 :=
  coverBlock 46297 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_46425_46483 : coveredRange 46425 46483 :=
  coverBlock 46425 58 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_46483_46484 : coveredRange 46483 46484 :=
  coverBlock 46483 1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_46484_46531 : coveredRange 46484 46531 :=
  coverBlock 46484 47 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_46531_46532 : coveredRange 46531 46532 :=
  coverBlock 46531 1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_46532_46621 : coveredRange 46532 46621 :=
  coverBlock 46532 89 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_46621_46703 : coveredRange 46621 46703 :=
  coverBlock 46621 82 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_46703_46759 : coveredRange 46703 46759 :=
  coverBlock 46703 56 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_46759_46760 : coveredRange 46759 46760 :=
  coverBlock 46759 1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_46760_46873 : coveredRange 46760 46873 :=
  coverBlock 46760 113 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_46873_46913 : coveredRange 46873 46913 :=
  coverBlock 46873 40 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_46913_47041 : coveredRange 46913 47041 :=
  coverBlock 46913 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_47041_47169 : coveredRange 47041 47169 :=
  coverBlock 47041 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_47169_47291 : coveredRange 47169 47291 :=
  coverBlock 47169 122 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_47291_47407 : coveredRange 47291 47407 :=
  coverBlock 47291 116 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_47407_47449 : coveredRange 47407 47449 :=
  coverBlock 47407 42 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_47449_47461 : coveredRange 47449 47461 :=
  coverBlock 47449 12 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_47461_47589 : coveredRange 47461 47589 :=
  coverBlock 47461 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_47589_47717 : coveredRange 47589 47717 :=
  coverBlock 47589 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_47717_47771 : coveredRange 47717 47771 :=
  coverBlock 47717 54 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_47771_47772 : coveredRange 47771 47772 :=
  coverBlock 47771 1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_47772_47900 : coveredRange 47772 47900 :=
  coverBlock 47772 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_47900_47953 : coveredRange 47900 47953 :=
  coverBlock 47900 53 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_47953_48081 : coveredRange 47953 48081 :=
  coverBlock 47953 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_48081_48203 : coveredRange 48081 48203 :=
  coverBlock 48081 122 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_48203_48204 : coveredRange 48203 48204 :=
  coverBlock 48203 1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_48204_48277 : coveredRange 48204 48277 :=
  coverBlock 48204 73 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_48277_48317 : coveredRange 48277 48317 :=
  coverBlock 48277 40 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_48317_48445 : coveredRange 48317 48445 :=
  coverBlock 48317 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_48445_48553 : coveredRange 48445 48553 :=
  coverBlock 48445 108 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_48553_48577 : coveredRange 48553 48577 :=
  coverBlock 48553 24 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_48577_48701 : coveredRange 48577 48701 :=
  coverBlock 48577 124 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_48701_48823 : coveredRange 48701 48823 :=
  coverBlock 48701 122 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_48823_48887 : coveredRange 48823 48887 :=
  coverBlock 48823 64 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_48887_48888 : coveredRange 48887 48888 :=
  coverBlock 48887 1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_48888_49013 : coveredRange 48888 49013 :=
  coverBlock 48888 125 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_49013_49073 : coveredRange 49013 49073 :=
  coverBlock 49013 60 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_49073_49201 : coveredRange 49073 49201 :=
  coverBlock 49073 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_49201_49289 : coveredRange 49201 49289 :=
  coverBlock 49201 88 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_49289_49391 : coveredRange 49289 49391 :=
  coverBlock 49289 102 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_49391_49519 : coveredRange 49391 49519 :=
  coverBlock 49391 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_49519_49647 : coveredRange 49519 49647 :=
  coverBlock 49519 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_49647_49775 : coveredRange 49647 49775 :=
  coverBlock 49647 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_49775_49903 : coveredRange 49775 49903 :=
  coverBlock 49775 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_49903_50023 : coveredRange 49903 50023 :=
  coverBlock 49903 120 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_50023_50151 : coveredRange 50023 50151 :=
  coverBlock 50023 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_50151_50279 : coveredRange 50151 50279 :=
  coverBlock 50151 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_50279_50407 : coveredRange 50279 50407 :=
  coverBlock 50279 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_50407_50535 : coveredRange 50407 50535 :=
  coverBlock 50407 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_50535_50623 : coveredRange 50535 50623 :=
  coverBlock 50535 88 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_50623_50624 : coveredRange 50623 50624 :=
  coverBlock 50623 1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_50624_50693 : coveredRange 50624 50693 :=
  coverBlock 50624 69 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_50693_50797 : coveredRange 50693 50797 :=
  coverBlock 50693 104 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_50797_50808 : coveredRange 50797 50808 :=
  coverBlock 50797 11 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_50808_50936 : coveredRange 50808 50936 :=
  coverBlock 50808 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_50936_51059 : coveredRange 50936 51059 :=
  coverBlock 50936 123 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_51059_51187 : coveredRange 51059 51187 :=
  coverBlock 51059 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_51187_51315 : coveredRange 51187 51315 :=
  coverBlock 51187 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_51315_51443 : coveredRange 51315 51443 :=
  coverBlock 51315 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_51443_51563 : coveredRange 51443 51563 :=
  coverBlock 51443 120 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_51563_51677 : coveredRange 51563 51677 :=
  coverBlock 51563 114 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_51677_51803 : coveredRange 51677 51803 :=
  coverBlock 51677 126 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_51803_51931 : coveredRange 51803 51931 :=
  coverBlock 51803 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_51931_52059 : coveredRange 51931 52059 :=
  coverBlock 51931 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_52059_52187 : coveredRange 52059 52187 :=
  coverBlock 52059 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_52187_52315 : coveredRange 52187 52315 :=
  coverBlock 52187 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_52315_52443 : coveredRange 52315 52443 :=
  coverBlock 52315 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_52443_52571 : coveredRange 52443 52571 :=
  coverBlock 52443 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_52571_52669 : coveredRange 52571 52669 :=
  coverBlock 52571 98 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_52669_52753 : coveredRange 52669 52753 :=
  coverBlock 52669 84 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_52753_52881 : coveredRange 52753 52881 :=
  coverBlock 52753 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_52881_53009 : coveredRange 52881 53009 :=
  coverBlock 52881 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_53009_53137 : coveredRange 53009 53137 :=
  coverBlock 53009 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_53137_53265 : coveredRange 53137 53265 :=
  coverBlock 53137 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_53265_53393 : coveredRange 53265 53393 :=
  coverBlock 53265 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_53393_53521 : coveredRange 53393 53521 :=
  coverBlock 53393 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_53521_53649 : coveredRange 53521 53649 :=
  coverBlock 53521 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_53649_53777 : coveredRange 53649 53777 :=
  coverBlock 53649 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_53777_53905 : coveredRange 53777 53905 :=
  coverBlock 53777 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_53905_54033 : coveredRange 53905 54033 :=
  coverBlock 53905 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_54033_54161 : coveredRange 54033 54161 :=
  coverBlock 54033 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_54161_54289 : coveredRange 54161 54289 :=
  coverBlock 54161 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_54289_54417 : coveredRange 54289 54417 :=
  coverBlock 54289 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_54417_54545 : coveredRange 54417 54545 :=
  coverBlock 54417 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_54545_54673 : coveredRange 54545 54673 :=
  coverBlock 54545 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_54673_54801 : coveredRange 54673 54801 :=
  coverBlock 54673 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_54801_54929 : coveredRange 54801 54929 :=
  coverBlock 54801 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_54929_55057 : coveredRange 54929 55057 :=
  coverBlock 54929 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_55057_55185 : coveredRange 55057 55185 :=
  coverBlock 55057 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_55185_55313 : coveredRange 55185 55313 :=
  coverBlock 55185 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_55313_55441 : coveredRange 55313 55441 :=
  coverBlock 55313 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_55441_55569 : coveredRange 55441 55569 :=
  coverBlock 55441 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_55569_55697 : coveredRange 55569 55697 :=
  coverBlock 55569 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_55697_55825 : coveredRange 55697 55825 :=
  coverBlock 55697 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_55825_55953 : coveredRange 55825 55953 :=
  coverBlock 55825 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_55953_55960 : coveredRange 55953 55960 :=
  coverBlock 55953 7 (by decide +kernel)

theorem coveredFiniteRange :
    ∀ t, 1 ≤ t → t < 55960 → axisGateFast t = true → fullCheck t = true :=
  (coverJoin (coverJoin (coverJoin (coverJoin (coverJoin (coverJoin (coverJoin (coverJoin (coverJoin cover_1_129 cover_129_257) (coverJoin cover_257_385 cover_385_513)) (coverJoin (coverJoin cover_513_641 cover_641_769) (coverJoin cover_769_897 (coverJoin cover_897_1025 cover_1025_1153)))) (coverJoin (coverJoin (coverJoin cover_1153_1281 cover_1281_1409) (coverJoin cover_1409_1537 cover_1537_1665)) (coverJoin (coverJoin cover_1665_1793 cover_1793_1921) (coverJoin cover_1921_2049 (coverJoin cover_2049_2177 cover_2177_2305))))) (coverJoin (coverJoin (coverJoin (coverJoin cover_2305_2433 cover_2433_2561) (coverJoin cover_2561_2689 cover_2689_2817)) (coverJoin (coverJoin cover_2817_2945 cover_2945_3073) (coverJoin cover_3073_3201 (coverJoin cover_3201_3329 cover_3329_3457)))) (coverJoin (coverJoin (coverJoin cover_3457_3585 cover_3585_3713) (coverJoin cover_3713_3841 cover_3841_3969)) (coverJoin (coverJoin cover_3969_4097 cover_4097_4225) (coverJoin cover_4225_4353 (coverJoin cover_4353_4481 cover_4481_4609)))))) (coverJoin (coverJoin (coverJoin (coverJoin (coverJoin cover_4609_4737 cover_4737_4865) (coverJoin cover_4865_4993 cover_4993_5121)) (coverJoin (coverJoin cover_5121_5249 cover_5249_5377) (coverJoin cover_5377_5505 (coverJoin cover_5505_5633 cover_5633_5761)))) (coverJoin (coverJoin (coverJoin cover_5761_5889 cover_5889_6017) (coverJoin cover_6017_6145 cover_6145_6273)) (coverJoin (coverJoin cover_6273_6401 cover_6401_6529) (coverJoin cover_6529_6657 (coverJoin cover_6657_6785 cover_6785_6913))))) (coverJoin (coverJoin (coverJoin (coverJoin cover_6913_7041 cover_7041_7169) (coverJoin cover_7169_7297 cover_7297_7425)) (coverJoin (coverJoin cover_7425_7553 cover_7553_7681) (coverJoin cover_7681_7809 (coverJoin cover_7809_7937 cover_7937_8065)))) (coverJoin (coverJoin (coverJoin cover_8065_8193 cover_8193_8321) (coverJoin cover_8321_8449 cover_8449_8577)) (coverJoin (coverJoin cover_8577_8705 cover_8705_8833) (coverJoin cover_8833_8961 (coverJoin cover_8961_9089 cover_9089_9217))))))) (coverJoin (coverJoin (coverJoin (coverJoin (coverJoin (coverJoin cover_9217_9345 cover_9345_9473) (coverJoin cover_9473_9601 cover_9601_9729)) (coverJoin (coverJoin cover_9729_9857 cover_9857_9985) (coverJoin cover_9985_10113 (coverJoin cover_10113_10241 cover_10241_10369)))) (coverJoin (coverJoin (coverJoin cover_10369_10497 cover_10497_10625) (coverJoin cover_10625_10753 cover_10753_10881)) (coverJoin (coverJoin cover_10881_11009 cover_11009_11137) (coverJoin cover_11137_11265 (coverJoin cover_11265_11393 cover_11393_11521))))) (coverJoin (coverJoin (coverJoin (coverJoin cover_11521_11649 cover_11649_11777) (coverJoin cover_11777_11905 cover_11905_12033)) (coverJoin (coverJoin cover_12033_12161 cover_12161_12289) (coverJoin cover_12289_12417 (coverJoin cover_12417_12545 cover_12545_12673)))) (coverJoin (coverJoin (coverJoin cover_12673_12801 cover_12801_12929) (coverJoin cover_12929_13057 cover_13057_13185)) (coverJoin (coverJoin cover_13185_13313 cover_13313_13441) (coverJoin cover_13441_13547 (coverJoin cover_13547_13548 cover_13548_13676)))))) (coverJoin (coverJoin (coverJoin (coverJoin (coverJoin cover_13676_13804 cover_13804_13932) (coverJoin cover_13932_14060 cover_14060_14188)) (coverJoin (coverJoin cover_14188_14316 cover_14316_14444) (coverJoin cover_14444_14572 (coverJoin cover_14572_14700 cover_14700_14828)))) (coverJoin (coverJoin (coverJoin cover_14828_14939 cover_14939_15067) (coverJoin cover_15067_15195 cover_15195_15323)) (coverJoin (coverJoin cover_15323_15451 cover_15451_15579) (coverJoin cover_15579_15707 (coverJoin cover_15707_15835 cover_15835_15963))))) (coverJoin (coverJoin (coverJoin (coverJoin cover_15963_16091 cover_16091_16219) (coverJoin cover_16219_16347 cover_16347_16399)) (coverJoin (coverJoin cover_16399_16400 cover_16400_16528) (coverJoin cover_16528_16656 (coverJoin cover_16656_16784 cover_16784_16912)))) (coverJoin (coverJoin (coverJoin cover_16912_17011 cover_17011_17139) (coverJoin cover_17139_17267 (coverJoin cover_17267_17395 cover_17395_17523))) (coverJoin (coverJoin cover_17523_17651 cover_17651_17779) (coverJoin cover_17779_17907 (coverJoin cover_17907_18035 cover_18035_18163)))))))) (coverJoin (coverJoin (coverJoin (coverJoin (coverJoin (coverJoin (coverJoin cover_18163_18259 cover_18259_18387) (coverJoin cover_18387_18515 cover_18515_18643)) (coverJoin (coverJoin cover_18643_18771 cover_18771_18791) (coverJoin cover_18791_18792 (coverJoin cover_18792_18920 cover_18920_19048)))) (coverJoin (coverJoin (coverJoin cover_19048_19176 cover_19176_19304) (coverJoin cover_19304_19432 cover_19432_19560)) (coverJoin (coverJoin cover_19560_19688 cover_19688_19816) (coverJoin cover_19816_19933 (coverJoin cover_19933_20061 cover_20061_20189))))) (coverJoin (coverJoin (coverJoin (coverJoin cover_20189_20317 cover_20317_20429) (coverJoin cover_20429_20539 cover_20539_20540)) (coverJoin (coverJoin cover_20540_20668 cover_20668_20796) (coverJoin cover_20796_20924 (coverJoin cover_20924_21011 cover_21011_21139)))) (coverJoin (coverJoin (coverJoin cover_21139_21267 cover_21267_21395) (coverJoin cover_21395_21523 cover_21523_21651)) (coverJoin (coverJoin cover_21651_21779 cover_21779_21869) (coverJoin cover_21869_21997 (coverJoin cover_21997_22103 cover_22103_22104)))))) (coverJoin (coverJoin (coverJoin (coverJoin (coverJoin cover_22104_22232 cover_22232_22289) (coverJoin cover_22289_22361 cover_22361_22489)) (coverJoin (coverJoin cover_22489_22571 cover_22571_22691) (coverJoin cover_22691_22747 (coverJoin cover_22747_22751 cover_22751_22879)))) (coverJoin (coverJoin (coverJoin cover_22879_23007 cover_23007_23135) (coverJoin cover_23135_23263 cover_23263_23391)) (coverJoin (coverJoin cover_23391_23459 cover_23459_23587) (coverJoin cover_23587_23715 (coverJoin cover_23715_23843 cover_23843_23971))))) (coverJoin (coverJoin (coverJoin (coverJoin cover_23971_24099 cover_24099_24187) (coverJoin cover_24187_24301 cover_24301_24408)) (coverJoin (coverJoin cover_24408_24529 cover_24529_24618) (coverJoin cover_24618_24746 (coverJoin cover_24746_24863 cover_24863_24881)))) (coverJoin (coverJoin (coverJoin cover_24881_25001 cover_25001_25093) (coverJoin cover_25093_25141 (coverJoin cover_25141_25241 cover_25241_25327))) (coverJoin (coverJoin cover_25327_25328 cover_25328_25423) (coverJoin cover_25423_25523 (coverJoin cover_25523_25637 cover_25637_25757))))))) (coverJoin (coverJoin (coverJoin (coverJoin (coverJoin (coverJoin cover_25757_25783 cover_25783_25784) (coverJoin cover_25784_25901 cover_25901_26009)) (coverJoin (coverJoin cover_26009_26137 cover_26137_26265) (coverJoin cover_26265_26393 (coverJoin cover_26393_26473 cover_26473_26581)))) (coverJoin (coverJoin (coverJoin cover_26581_26688 cover_26688_26753) (coverJoin cover_26753_26881 cover_26881_26987)) (coverJoin (coverJoin cover_26987_27113 cover_27113_27239) (coverJoin cover_27239_27317 (coverJoin cover_27317_27427 cover_27427_27539))))) (coverJoin (coverJoin (coverJoin (coverJoin cover_27539_27649 cover_27649_27683) (coverJoin cover_27683_27684 cover_27684_27812)) (coverJoin (coverJoin cover_27812_27940 cover_27940_28068) (coverJoin cover_28068_28129 (coverJoin cover_28129_28177 cover_28177_28253)))) (coverJoin (coverJoin (coverJoin cover_28253_28313 cover_28313_28361) (coverJoin cover_28361_28489 cover_28489_28559)) (coverJoin (coverJoin cover_28559_28687 cover_28687_28807) (coverJoin cover_28807_28935 (coverJoin cover_28935_28969 cover_28969_29097)))))) (coverJoin (coverJoin (coverJoin (coverJoin (coverJoin cover_29097_29225 cover_29225_29279) (coverJoin cover_29279_29280 cover_29280_29357)) (coverJoin (coverJoin cover_29357_29411 cover_29411_29423) (coverJoin cover_29423_29532 (coverJoin cover_29532_29660 cover_29660_29693)))) (coverJoin (coverJoin (coverJoin cover_29693_29724 cover_29724_29849) (coverJoin cover_29849_29963 cover_29963_29969)) (coverJoin (coverJoin cover_29969_29977 cover_29977_30049) (coverJoin cover_30049_30077 (coverJoin cover_30077_30187 cover_30187_30315))))) (coverJoin (coverJoin (coverJoin (coverJoin cover_30315_30403 cover_30403_30521) (coverJoin cover_30521_30602 cover_30602_30659)) (coverJoin (coverJoin cover_30659_30660 cover_30660_30763) (coverJoin cover_30763_30891 (coverJoin cover_30891_30973 cover_30973_31027)))) (coverJoin (coverJoin (coverJoin cover_31027_31028 cover_31028_31156) (coverJoin cover_31156_31211 (coverJoin cover_31211_31212 cover_31212_31319))) (coverJoin (coverJoin cover_31319_31441 cover_31441_31531) (coverJoin cover_31531_31597 (coverJoin cover_31597_31673 cover_31673_31777))))))))) (coverJoin (coverJoin (coverJoin (coverJoin (coverJoin (coverJoin (coverJoin (coverJoin cover_31777_31905 cover_31905_32033) (coverJoin cover_32033_32159 cover_32159_32192)) (coverJoin (coverJoin cover_32192_32282 cover_32282_32410) (coverJoin cover_32410_32538 (coverJoin cover_32538_32666 cover_32666_32729)))) (coverJoin (coverJoin (coverJoin cover_32729_32737 cover_32737_32821) (coverJoin cover_32821_32849 cover_32849_32953)) (coverJoin (coverJoin cover_32953_33081 cover_33081_33101) (coverJoin cover_33101_33193 (coverJoin cover_33193_33233 cover_33233_33331))))) (coverJoin (coverJoin (coverJoin (coverJoin cover_33331_33374 cover_33374_33502) (coverJoin cover_33502_33511 cover_33511_33512)) (coverJoin (coverJoin cover_33512_33619 cover_33619_33701) (coverJoin cover_33701_33821 (coverJoin cover_33821_33833 cover_33833_33871)))) (coverJoin (coverJoin (coverJoin cover_33871_33967 cover_33967_34095) (coverJoin cover_34095_34169 cover_34169_34201)) (coverJoin (coverJoin cover_34201_34267 cover_34267_34395) (coverJoin cover_34395_34477 (coverJoin cover_34477_34523 cover_34523_34524)))))) (coverJoin (coverJoin (coverJoin (coverJoin (coverJoin cover_34524_34637 cover_34637_34739) (coverJoin cover_34739_34751 cover_34751_34752)) (coverJoin (coverJoin cover_34752_34777 cover_34777_34819) (coverJoin cover_34819_34921 (coverJoin cover_34921_35029 cover_35029_35059)))) (coverJoin (coverJoin (coverJoin cover_35059_35131 cover_35131_35159) (coverJoin cover_35159_35251 cover_35251_35379)) (coverJoin (coverJoin cover_35379_35443 cover_35443_35444) (coverJoin cover_35444_35491 (coverJoin cover_35491_35592 cover_35592_35720))))) (coverJoin (coverJoin (coverJoin (coverJoin cover_35720_35848 cover_35848_35879) (coverJoin cover_35879_36007 cover_36007_36053)) (coverJoin (coverJoin cover_36053_36133 cover_36133_36191) (coverJoin cover_36191_36271 (coverJoin cover_36271_36272 cover_36272_36317)))) (coverJoin (coverJoin (coverJoin cover_36317_36409 cover_36409_36467) (coverJoin cover_36467_36577 (coverJoin cover_36577_36689 cover_36689_36797))) (coverJoin (coverJoin cover_36797_36925 cover_36925_36961) (coverJoin cover_36961_36989 (coverJoin cover_36989_37073 cover_37073_37183))))))) (coverJoin (coverJoin (coverJoin (coverJoin (coverJoin (coverJoin cover_37183_37237 cover_37237_37363) (coverJoin cover_37363_37423 cover_37423_37551)) (coverJoin (coverJoin cover_37551_37559 cover_37559_37560) (coverJoin cover_37560_37643 (coverJoin cover_37643_37753 cover_37753_37847)))) (coverJoin (coverJoin (coverJoin cover_37847_37963 cover_37963_38009) (coverJoin cover_38009_38117 cover_38117_38173)) (coverJoin (coverJoin cover_38173_38239 cover_38239_38299) (coverJoin cover_38299_38351 (coverJoin cover_38351_38399 cover_38399_38400))))) (coverJoin (coverJoin (coverJoin (coverJoin cover_38400_38528 cover_38528_38651) (coverJoin cover_38651_38747 cover_38747_38869)) (coverJoin (coverJoin cover_38869_38997 cover_38997_39077) (coverJoin cover_39077_39107 (coverJoin cover_39107_39197 cover_39197_39325)))) (coverJoin (coverJoin (coverJoin cover_39325_39433 cover_39433_39463) (coverJoin cover_39463_39464 cover_39464_39577)) (coverJoin (coverJoin cover_39577_39629 cover_39629_39649) (coverJoin cover_39649_39671 (coverJoin cover_39671_39773 cover_39773_39881)))))) (coverJoin (coverJoin (coverJoin (coverJoin (coverJoin cover_39881_39983 cover_39983_40109) (coverJoin cover_40109_40181 cover_40181_40297)) (coverJoin (coverJoin cover_40297_40393 cover_40393_40457) (coverJoin cover_40457_40483 (coverJoin cover_40483_40517 cover_40517_40561)))) (coverJoin (coverJoin (coverJoin cover_40561_40689 cover_40689_40753) (coverJoin cover_40753_40879 cover_40879_40981)) (coverJoin (coverJoin cover_40981_41039 cover_41039_41101) (coverJoin cover_41101_41137 (coverJoin cover_41137_41265 cover_41265_41323))))) (coverJoin (coverJoin (coverJoin (coverJoin cover_41323_41387 cover_41387_41473) (coverJoin cover_41473_41581 cover_41581_41653)) (coverJoin (coverJoin cover_41653_41687 cover_41687_41791) (coverJoin cover_41791_41792 (coverJoin cover_41792_41819 cover_41819_41820)))) (coverJoin (coverJoin (coverJoin cover_41820_41917 cover_41917_41933) (coverJoin cover_41933_41971 (coverJoin cover_41971_41999 cover_41999_42067))) (coverJoin (coverJoin cover_42067_42068 cover_42068_42131) (coverJoin cover_42131_42259 (coverJoin cover_42259_42377 cover_42377_42451)))))))) (coverJoin (coverJoin (coverJoin (coverJoin (coverJoin (coverJoin (coverJoin cover_42451_42488 cover_42488_42527) (coverJoin cover_42527_42528 cover_42528_42617)) (coverJoin (coverJoin cover_42617_42727 cover_42727_42839) (coverJoin cover_42839_42941 (coverJoin cover_42941_43019 cover_43019_43067)))) (coverJoin (coverJoin (coverJoin cover_43067_43193 cover_43193_43217) (coverJoin cover_43217_43291 cover_43291_43391)) (coverJoin (coverJoin cover_43391_43453 cover_43453_43581) (coverJoin cover_43581_43709 (coverJoin cover_43709_43837 cover_43837_43907))))) (coverJoin (coverJoin (coverJoin (coverJoin cover_43907_43908 cover_43908_44036) (coverJoin cover_44036_44153 cover_44153_44237)) (coverJoin (coverJoin cover_44237_44365 cover_44365_44413) (coverJoin cover_44413_44441 (coverJoin cover_44441_44521 cover_44521_44609)))) (coverJoin (coverJoin (coverJoin cover_44609_44677 cover_44677_44805) (coverJoin cover_44805_44873 cover_44873_44959)) (coverJoin (coverJoin cover_44959_45011 cover_45011_45012) (coverJoin cover_45012_45140 (coverJoin cover_45140_45193 cover_45193_45277)))))) (coverJoin (coverJoin (coverJoin (coverJoin (coverJoin cover_45277_45405 cover_45405_45517) (coverJoin cover_45517_45581 cover_45581_45631)) (coverJoin (coverJoin cover_45631_45701 cover_45701_45751) (coverJoin cover_45751_45847 (coverJoin cover_45847_45973 cover_45973_45977)))) (coverJoin (coverJoin (coverJoin cover_45977_46037 cover_46037_46069) (coverJoin cover_46069_46097 cover_46097_46201)) (coverJoin (coverJoin cover_46201_46297 cover_46297_46425) (coverJoin cover_46425_46483 (coverJoin cover_46483_46484 cover_46484_46531))))) (coverJoin (coverJoin (coverJoin (coverJoin cover_46531_46532 cover_46532_46621) (coverJoin cover_46621_46703 cover_46703_46759)) (coverJoin (coverJoin cover_46759_46760 cover_46760_46873) (coverJoin cover_46873_46913 (coverJoin cover_46913_47041 cover_47041_47169)))) (coverJoin (coverJoin (coverJoin cover_47169_47291 cover_47291_47407) (coverJoin cover_47407_47449 (coverJoin cover_47449_47461 cover_47461_47589))) (coverJoin (coverJoin cover_47589_47717 cover_47717_47771) (coverJoin cover_47771_47772 (coverJoin cover_47772_47900 cover_47900_47953))))))) (coverJoin (coverJoin (coverJoin (coverJoin (coverJoin (coverJoin cover_47953_48081 cover_48081_48203) (coverJoin cover_48203_48204 cover_48204_48277)) (coverJoin (coverJoin cover_48277_48317 cover_48317_48445) (coverJoin cover_48445_48553 (coverJoin cover_48553_48577 cover_48577_48701)))) (coverJoin (coverJoin (coverJoin cover_48701_48823 cover_48823_48887) (coverJoin cover_48887_48888 cover_48888_49013)) (coverJoin (coverJoin cover_49013_49073 cover_49073_49201) (coverJoin cover_49201_49289 (coverJoin cover_49289_49391 cover_49391_49519))))) (coverJoin (coverJoin (coverJoin (coverJoin cover_49519_49647 cover_49647_49775) (coverJoin cover_49775_49903 cover_49903_50023)) (coverJoin (coverJoin cover_50023_50151 cover_50151_50279) (coverJoin cover_50279_50407 (coverJoin cover_50407_50535 cover_50535_50623)))) (coverJoin (coverJoin (coverJoin cover_50623_50624 cover_50624_50693) (coverJoin cover_50693_50797 cover_50797_50808)) (coverJoin (coverJoin cover_50808_50936 cover_50936_51059) (coverJoin cover_51059_51187 (coverJoin cover_51187_51315 cover_51315_51443)))))) (coverJoin (coverJoin (coverJoin (coverJoin (coverJoin cover_51443_51563 cover_51563_51677) (coverJoin cover_51677_51803 cover_51803_51931)) (coverJoin (coverJoin cover_51931_52059 cover_52059_52187) (coverJoin cover_52187_52315 (coverJoin cover_52315_52443 cover_52443_52571)))) (coverJoin (coverJoin (coverJoin cover_52571_52669 cover_52669_52753) (coverJoin cover_52753_52881 cover_52881_53009)) (coverJoin (coverJoin cover_53009_53137 cover_53137_53265) (coverJoin cover_53265_53393 (coverJoin cover_53393_53521 cover_53521_53649))))) (coverJoin (coverJoin (coverJoin (coverJoin cover_53649_53777 cover_53777_53905) (coverJoin cover_53905_54033 cover_54033_54161)) (coverJoin (coverJoin cover_54161_54289 cover_54289_54417) (coverJoin cover_54417_54545 (coverJoin cover_54545_54673 cover_54673_54801)))) (coverJoin (coverJoin (coverJoin cover_54801_54929 cover_54929_55057) (coverJoin cover_55057_55185 (coverJoin cover_55185_55313 cover_55313_55441))) (coverJoin (coverJoin cover_55441_55569 cover_55569_55697) (coverJoin cover_55697_55825 (coverJoin cover_55825_55953 cover_55953_55960))))))))))
end Axis398

theorem oeis_a398603_R1_H1_case2Proof : OMA.R_oeis_a398603_R1_H1_R2.H2 :=
  Axis398.finish_from_axis_checks Axis398.fullCheck
    (fun t ht hb ha => Axis398.coveredFiniteRange t ht hb
      (Axis398.axisGateFast_of_allowed ht hb ha)) Axis398.fullCheck_excludes

end OMACombCase2


theorem OMA.solution : OMA.R_oeis_a398603_R1.H1 :=
  OMA.R_oeis_a398603_R1_H1_R2.main OMACombCase1.oeis_a398603_R1_H1_case1Proof OMACombCase2.oeis_a398603_R1_H1_case2Proof
