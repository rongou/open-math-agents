import OMAReductions.R_Erdos52_erdos_52_R1_H2_R1

/-!
## Dense pairs with many representations

A positive proportion of pairs lying in small fibers already forces the desired
moment bound by counting their distinct labels. This works for sum fibers and
for product fibers restricted to either coprime or common-factor pairs.
Zero products account for only linearly many pairs. The two remaining cases
each ask about a dense family with large fibers for both operations.
-/

open Finset
open scoped Pointwise

namespace OMA.R_Erdos52_erdos_52_R1_H2_R1_H2_R1

private theorem dense_light_moment {α β : Type*} [DecidableEq β]
    (U : Finset α) (f : α → β) {m N M : ℕ} (hm : 1 ≤ m) (hn : 0 < N)
    (hlabels : (U.image f).card ≤ M)
    (hdense : N^2 ≤ 8 * (U.filter (fun p =>
      ((U.filter (fun q => f q = f p)).card)^m ≤ N)).card) :
    N^(2*m-1) ≤ (8*M)^m := by
  let F (z : β) := (U.filter (fun q => f q = z)).card
  let L := U.filter (fun p => F (f p)^m ≤ N)
  change N^2 ≤ 8*L.card at hdense
  have hl : L.Nonempty := card_pos.mp (by
    have hd : 0 < N^2 := pow_pos hn _
    omega)
  obtain ⟨p,hp,hmax⟩ := L.exists_max_image (fun q => F (f q)) hl
  let B := F (f p)
  have hb : B^m ≤ N := (mem_filter.mp hp).2
  have partition : L.card = ∑ z ∈ L.image f, (L.filter (fun q => f q = z)).card :=
    card_eq_sum_card_fiberwise (fun q hq => mem_image_of_mem _ hq)
  have fiber (z : β) (hz : z ∈ L.image f) : (L.filter (fun q => f q = z)).card ≤ B := by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hz
    have subset : L ⊆ U := filter_subset _ _
    exact (card_le_card (filter_subset_filter _ subset)).trans (hmax _ hq)
  have labels : (L.image f).card ≤ M :=
    (card_le_card (image_subset_image (filter_subset _ _))).trans hlabels
  have count : L.card ≤ M*B := by
    rw [partition]
    calc
      _ ≤ ∑ _ ∈ L.image f, B := sum_le_sum fiber
      _ = (L.image f).card*B := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ labels
  have bound : N^2 ≤ (8*M)*B :=
    hdense.trans (by simpa only [mul_assoc] using Nat.mul_le_mul_left 8 count)
  have raised : N^(2*m) ≤ (8*M)^m * N := by
    calc
      _ = (N^2)^m := by rw [pow_mul]
      _ ≤ ((8*M)*B)^m := Nat.pow_le_pow_left bound m
      _ = (8*M)^m * B^m := by rw [mul_pow]
      _ ≤ _ := Nat.mul_le_mul_left _ hb
  have exponent : 2*m = (2*m-1)+1 := by omega
  rw [exponent, pow_succ] at raised
  exact Nat.le_of_mul_le_mul_right raised hn

private theorem zero_pairs (S : Finset ℤ) :
    ((S ×ˢ S).filter (fun p => p.1*p.2 = 0)).card ≤ 2*S.card := by
  let row := ({0} : Finset ℤ) ×ˢ S
  let col := S ×ˢ ({0} : Finset ℤ)
  have sub : (S ×ˢ S).filter (fun p => p.1*p.2 = 0) ⊆ row ∪ col := by
    intro p hp
    obtain ⟨hp,hprod⟩ := mem_filter.mp hp
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    rcases mul_eq_zero.mp hprod with h | h
    · exact mem_union_left _ (mem_product.mpr ⟨mem_singleton.mpr h,hy⟩)
    · exact mem_union_right _ (mem_product.mpr ⟨hx,mem_singleton.mpr h⟩)
  calc
    _ ≤ (row ∪ col).card := card_le_card sub
    _ ≤ row.card + col.card := card_union_le _ _
    _ = _ := by simp [row,col,two_mul]

/-- A dense family of simultaneously popular pairs with coprime factors. -/
def H1 : Prop := ∀ m : ℕ, 1 ≤ m → ∃ A : ℕ, 0 < A ∧ ∀ (S : Finset ℤ) (M : ℕ),
  let U := S ×ˢ S
  let C := U.filter (fun p => p.1 * p.2 ≠ 0 ∧ Nat.Coprime p.1.natAbs p.2.natAbs)
  (S + S).card ≤ M → (S * S).card ≤ M →
  S.card ^ (2*m+1) < (min (addEnergy S S) (mulEnergy S S)) ^ m →
  (∀ x ∈ S, S.card ≤ 8 * (S.filter (fun y =>
    S.card ^ 2 ≤ 8*M*(U.filter (fun p => p.1 + p.2 = x + y)).card ∧
    S.card ^ 2 ≤ 8*M*(U.filter (fun p => p.1 * p.2 = x * y)).card)).card) →
  S.card ^ 2 ≤ 8 * (C.filter (fun p =>
    S.card < (U.filter (fun q => q.1 + q.2 = p.1 + p.2)).card ^ m ∧
    S.card < (C.filter (fun q => q.1 * q.2 = p.1 * p.2)).card ^ m)).card →
  S.card ^ (2*m-1) ≤ (A*M) ^ m

/-- A dense family of simultaneously popular pairs with a common prime factor. -/
def H2 : Prop := ∀ m : ℕ, 1 ≤ m → ∃ A : ℕ, 0 < A ∧ ∀ (S : Finset ℤ) (M : ℕ),
  let U := S ×ˢ S
  let D := U.filter (fun p => p.1 * p.2 ≠ 0 ∧ ¬ Nat.Coprime p.1.natAbs p.2.natAbs)
  (S + S).card ≤ M → (S * S).card ≤ M →
  S.card ^ (2*m+1) < (min (addEnergy S S) (mulEnergy S S)) ^ m →
  (∀ x ∈ S, S.card ≤ 8 * (S.filter (fun y =>
    S.card ^ 2 ≤ 8*M*(U.filter (fun p => p.1 + p.2 = x + y)).card ∧
    S.card ^ 2 ≤ 8*M*(U.filter (fun p => p.1 * p.2 = x * y)).card)).card) →
  S.card ^ 2 ≤ 8 * (D.filter (fun p =>
    S.card < (U.filter (fun q => q.1 + q.2 = p.1 + p.2)).card ^ m ∧
    S.card < (D.filter (fun q => q.1 * q.2 = p.1 * p.2)).card ^ m)).card →
  S.card ^ (2*m-1) ≤ (A*M) ^ m

theorem main : H1 → H2 → OMA.R_Erdos52_erdos_52_R1_H2_R1.H2 := by
  intro hC hD m hm
  obtain ⟨a,_,coprime⟩ := hC m hm
  obtain ⟨b,_,common⟩ := hD m hm
  let A := 16 + a + b
  refine ⟨A,by dsimp [A]; omega,?_⟩
  intro S M hsum hmul energy popular
  let N := S.card
  change N^(2*m-1) ≤ (A*M)^m
  have enlarge {K : ℕ} (hk : K ≤ A) (h : N^(2*m-1) ≤ (K*M)^m) :
      N^(2*m-1) ≤ (A*M)^m :=
    h.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right M hk) m)
  by_cases hN : N = 0
  · rw [hN, zero_pow (by omega : 2*m-1 ≠ 0)]
    exact Nat.zero_le _
  have hn : 0 < N := by omega
  by_cases hs : N ≤ 16
  · have hnM : N ≤ M := card_le_card_add_self.trans hsum
    have small : N*N ≤ (16:ℕ)*M := Nat.mul_le_mul hs hnM
    have hs' : N^2 ≤ 16*M := by simpa [sq] using small
    have hNm : N^(2*m-1) ≤ (N^2)^m := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by omega : 1 ≤ N) (by omega)
    exact enlarge (by dsimp [A]; omega) (hNm.trans (Nat.pow_le_pow_left hs' m))
  let U := S ×ˢ S
  let f (p : ℤ × ℤ) := p.1+p.2
  let g (p : ℤ × ℤ) := p.1*p.2
  let Z := U.filter (fun p => g p = 0)
  let C := U.filter (fun p => g p ≠ 0 ∧ Nat.Coprime p.1.natAbs p.2.natAbs)
  let D := U.filter (fun p => g p ≠ 0 ∧ ¬ Nat.Coprime p.1.natAbs p.2.natAbs)
  let fcard (p : ℤ × ℤ) := (U.filter (fun q => f q = f p)).card
  let ccard (p : ℤ × ℤ) := (C.filter (fun q => g q = g p)).card
  let dcard (p : ℤ × ℤ) := (D.filter (fun q => g q = g p)).card
  let Ls := U.filter (fun p => fcard p ^ m ≤ N)
  let Lc := C.filter (fun p => ccard p ^ m ≤ N)
  let Ld := D.filter (fun p => dcard p ^ m ≤ N)
  let Hc := C.filter (fun p => N < fcard p ^ m ∧ N < ccard p ^ m)
  let Hd := D.filter (fun p => N < fcard p ^ m ∧ N < dcard p ^ m)

  have sum_labels : (U.image f).card ≤ M :=
    (card_le_card (image_subset_iff.mpr (fun p hp =>
      (mem_product.mp hp).elim add_mem_add))).trans hsum
  have product_labels {V : Finset (ℤ × ℤ)} (hV : V ⊆ U) : (V.image g).card ≤ M :=
    (card_le_card (image_subset_iff.mpr (fun p hp =>
      (mem_product.mp (hV hp)).elim mul_mem_mul))).trans hmul

  by_cases hLs : N^2 ≤ 8*Ls.card
  · exact enlarge (by dsimp [A]; omega) (dense_light_moment U f hm hn sum_labels hLs)
  by_cases hLc : N^2 ≤ 8*Lc.card
  · exact enlarge (by dsimp [A]; omega)
      (dense_light_moment C g hm hn (product_labels (filter_subset _ _)) hLc)
  by_cases hLd : N^2 ≤ 8*Ld.card
  · exact enlarge (by dsimp [A]; omega)
      (dense_light_moment D g hm hn (product_labels (filter_subset _ _)) hLd)
  by_cases hHc : N^2 ≤ 8*Hc.card
  · exact enlarge (by dsimp [A]; omega) (coprime S M hsum hmul energy popular hHc)
  by_cases hHd : N^2 ≤ 8*Hd.card
  · exact enlarge (by dsimp [A]; omega) (common S M hsum hmul energy popular hHd)

  have cover : U ⊆ Z ∪ Ls ∪ Lc ∪ Ld ∪ Hc ∪ Hd := by
    intro p hp
    by_cases hz : g p = 0
    · have h : p ∈ Z := mem_filter.mpr ⟨hp,hz⟩
      simp [h]
    by_cases hl : fcard p ^ m ≤ N
    · have h : p ∈ Ls := mem_filter.mpr ⟨hp,hl⟩
      simp [h]
    by_cases hc : Nat.Coprime p.1.natAbs p.2.natAbs
    · have hpc : p ∈ C := mem_filter.mpr ⟨hp,hz,hc⟩
      by_cases h : ccard p ^ m ≤ N
      · have hlc : p ∈ Lc := mem_filter.mpr ⟨hpc,h⟩
        simp [hlc]
      · have hhc : p ∈ Hc := mem_filter.mpr ⟨hpc,by omega,by omega⟩
        simp [hhc]
    · have hpd : p ∈ D := mem_filter.mpr ⟨hp,hz,hc⟩
      by_cases h : dcard p ^ m ≤ N
      · have hld : p ∈ Ld := mem_filter.mpr ⟨hpd,h⟩
        simp [hld]
      · exact mem_union_right _ (mem_filter.mpr ⟨hpd,by omega,by omega⟩)
  have hz : Z.card ≤ 2*N := zero_pairs S
  have count : N^2 ≤ Z.card + Ls.card + Lc.card + Ld.card + Hc.card + Hd.card := by
    have hsub := card_le_card cover
    have hU : U.card = N^2 := by simp [U,N,sq]
    rw [hU] at hsub
    have h₁ := card_union_le Z Ls
    have h₂ := card_union_le (Z ∪ Ls) Lc
    have h₃ := card_union_le (Z ∪ Ls ∪ Lc) Ld
    have h₄ := card_union_le (Z ∪ Ls ∪ Lc ∪ Ld) Hc
    have h₅ := card_union_le (Z ∪ Ls ∪ Lc ∪ Ld ∪ Hc) Hd
    omega
  have hz' : 8*Z.card ≤ N^2 := (Nat.mul_le_mul_left 8 hz).trans (by
    rw [sq]
    simpa only [mul_assoc] using Nat.mul_le_mul_right N (show 8*2 ≤ N by omega))
  omega

end OMA.R_Erdos52_erdos_52_R1_H2_R1_H2_R1
