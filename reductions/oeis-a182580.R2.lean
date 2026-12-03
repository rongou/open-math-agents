import OMAStatements.S_oeis_a182580
import Mathlib

open Nat

namespace ZeckendorfSquares

local instance : IsTrans ℕ (fun a b => b+2 ≤ a) where
  trans _ _ _ h₁ h₂ := by omega

private lemma erased_rep {l : List ℕ} (h : l.IsZeckendorfRep) (j : ℕ) :
    (l.erase j).IsZeckendorfRep :=
  List.isChain_iff_pairwise.mpr <| (List.isChain_iff_pairwise.mp h).sublist
    (List.Sublist.append List.erase_sublist (List.Sublist.refl [0]))

private lemma prepend_rep {l : List ℕ} {a : ℕ} (h : l.IsZeckendorfRep)
    (ha : 2 ≤ a) (hl : ∀ b ∈ l, b+2 ≤ a) : (a::l).IsZeckendorfRep := by
  simp only [List.IsZeckendorfRep, List.cons_append, List.isChain_iff_pairwise,
    List.pairwise_cons]
  refine ⟨?_, List.isChain_iff_pairwise.mp h⟩
  intro b hb
  rcases List.mem_append.mp hb with hb | hb
  · exact hl b hb
  · simpa only [List.mem_singleton.mp hb, zero_add] using ha

private lemma fib_near_tripled (n : ℕ) :
    fib (n+6) + fib n = 2 * (fib (n+4) + fib (n+2)) := by
  have h0 := @fib_add_two n
  have h1 := @fib_add_two (n+1)
  have h2 := @fib_add_two (n+2)
  have h3 := @fib_add_two (n+3)
  have h4 := @fib_add_two (n+4)
  simp only [show n+1+1 = n+2 by omega, show n+1+2 = n+3 by omega,
    show n+2+1 = n+3 by omega, show n+2+2 = n+4 by omega,
    show n+3+1 = n+4 by omega, show n+3+2 = n+5 by omega,
    show n+4+1 = n+5 by omega, show n+4+2 = n+6 by omega] at h1 h2 h3 h4
  omega

private lemma lucas_square (k : ℕ) :
    (fib (2*k+2) + fib (2*k))^2 + 2 = fib (4*k+3) + fib (4*k+1) := by
  have h := Int.fib_succ_mul_fib_pred_sub_fib_sq ((2*k+1 : ℕ) : ℤ)
  rw [Int.natAbs_natCast] at h
  have hp : (-1 : ℤ)^(2*k+1) = -1 := by rw [pow_succ,pow_mul]; norm_num
  rw [hp, show ((2*k+1 : ℕ) : ℤ) + 1 = ((2*k+2 : ℕ) : ℤ) by push_cast; ring,
    show ((2*k+1 : ℕ) : ℤ) - 1 = ((2*k : ℕ) : ℤ) by push_cast; ring] at h
  simp only [Int.fib_natCast] at h
  rw [show 4*k+3=2*(2*k+1)+1 by omega, fib_two_mul_add_one (2*k+1),
    show 4*k+1=2*(2*k)+1 by omega, fib_two_mul_add_one (2*k),
    show 2*k+1+1=2*k+2 by omega]
  push_cast at *
  have H : ((fib (2*k+2)+fib (2*k))^2+2 : ℕ) =
       fib (2*k+2)^2 + fib (2*k+1)^2 + (fib (2*k+1)^2 + fib (2*k)^2) := by
    apply Int.ofNat_inj.mp
    push_cast
    nlinarith only [h]
  exact H

lemma witnesses (k : ℕ) (hk : 2 ≤ k) :
    (zeckendorf ((fib (2*k+2)+fib (2*k))^2)).length = 2*k ∧
    (zeckendorf ((fib (2*k+2)+fib (2*k)-1)^2)).length = 2*k-1 := by
  let evenIndices : ℕ → List ℕ := fun n =>
    (List.range n).reverse.map (fun i => 2*(i+1))
  have indices_succ (n : ℕ) : evenIndices (n+1) = 2*(n+1) :: evenIndices n := by
    simp [evenIndices, List.range_succ]
  have length_indices (n : ℕ) : (evenIndices n).length = n := by
    induction n with
    | zero => rfl
    | succ n ih => simp [indices_succ, ih]

  have mem_indices {j n : ℕ} : j ∈ evenIndices n ↔ ∃ t, 1 ≤ t ∧ t ≤ n ∧ j = 2*t := by
    induction n with
    | zero => simp [evenIndices]
    | succ n ih =>
      simp only [indices_succ, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨t, ht, ht', rfl⟩)
        · exact ⟨n+1, by omega, le_rfl, rfl⟩
        · exact ⟨t, ht, by omega, rfl⟩
      · rintro ⟨t, ht, ht', rfl⟩
        by_cases e : t = n+1
        · exact Or.inl (by rw [e])
        · exact Or.inr ⟨t, ht, by omega, rfl⟩

  have chain_indices (n : ℕ) : (evenIndices n).IsZeckendorfRep := by
    induction n with
    | zero => simp [evenIndices]
    | succ n ih =>
      simp only [indices_succ, List.IsZeckendorfRep, List.cons_append, List.isChain_iff_pairwise,
        List.pairwise_cons]
      refine ⟨?_, List.isChain_iff_pairwise.mp ih⟩
      intro j hj
      rcases List.mem_append.mp hj with hj | hj
      · obtain ⟨t, _, ht, rfl⟩ := mem_indices.mp hj
        omega
      · have : j = 0 := List.mem_singleton.mp hj
        omega

  have indices_sum (n : ℕ) : ((evenIndices n).map fib).sum + 1 = fib (2*n+1) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [indices_succ, List.map_cons, List.sum_cons]
      rw [show 2*(n+1)+1 = (2*n+1)+2 by omega, fib_add_two,
        show 2*n+1+1 = 2*(n+1) by omega, ← ih]
      omega

  constructor
  · have hm : 2 ∈ evenIndices (2*k) := by
      exact mem_indices.mpr ⟨1,le_rfl,by omega,by decide⟩
    let l := (evenIndices (2*k)).erase 2
    have hl : l.IsZeckendorfRep := erased_rep (chain_indices _) _
    have hr : ((4*k+3) :: l).IsZeckendorfRep := by
      refine prepend_rep hl (by omega) ?_
      intro b hb
      obtain ⟨t, _, ht, rfl⟩ := mem_indices.mp (List.mem_of_mem_erase hb)
      omega
    have hl' := List.sum_map_erase fib hm
    have hs := indices_sum (2*k)
    rw [show 2*(2*k)+1=4*k+1 by omega] at hs
    have h : (((4*k+3) :: l).map fib).sum = (fib (2*k+2)+fib (2*k))^2 := by
      have hx := lucas_square k
      simp only [List.map_cons,List.sum_cons,l]
      norm_num at hl'
      omega
    rw [← h, zeckendorf_sum_fib hr, List.length_cons]
    have hl'' := List.length_erase_add_one hm
    rw [length_indices] at hl''
    exact hl''
  · let a := 2*k+4
    let b := 2*k-2
    have ha : a ∈ evenIndices (2*k) := mem_indices.mpr ⟨k+2,by omega,by omega,by dsimp [a]; omega⟩
    have hb : b ∈ evenIndices (2*k) := mem_indices.mpr ⟨k-1,by omega,by omega,by dsimp [b]; omega⟩
    have hb' : b ∈ (evenIndices (2*k)).erase a :=
      List.mem_erase_of_ne (by dsimp [a,b]; omega) |>.mpr hb
    let l := ((evenIndices (2*k)).erase a).erase b
    have hl : l.IsZeckendorfRep := erased_rep (erased_rep (chain_indices _) _) _
    have hr : ((4*k+3) :: l).IsZeckendorfRep := by
      refine prepend_rep hl (by omega) ?_
      intro j hj
      obtain ⟨t, _, ht, rfl⟩ := mem_indices.mp (List.mem_of_mem_erase (List.mem_of_mem_erase hj))
      omega
    have h1 := List.sum_map_erase fib ha
    have h2 := List.sum_map_erase fib hb'
    have hs := indices_sum (2*k)
    rw [show 2*(2*k)+1=4*k+1 by omega] at hs
    have hnear := fib_near_tripled (2*k-2)
    have hnear' : fib a + fib b = 2*(fib (2*k+2)+fib (2*k)) := by
      simpa only [a,b,show 2*k-2+6=2*k+4 by omega, show 2*k-2+4=2*k+2 by omega,
        show 2*k-2+2=2*k by omega] using hnear
    have hlpos : 0 < fib (2*k+2) + fib (2*k) := by
      exact Nat.add_pos_left (fib_pos.mpr (by omega)) _
    have halg : (fib (2*k+2)+fib (2*k)-1)^2 + 2*(fib (2*k+2)+fib (2*k)) =
        (fib (2*k+2)+fib (2*k))^2 + 1 := by
      have hsub := Nat.sub_add_cancel (by omega : 1 ≤ fib (2*k+2)+fib (2*k))
      nlinarith only [hsub, congrArg (fun n : ℕ => n^2) hsub]
    have h : (((4*k+3) :: l).map fib).sum = (fib (2*k+2)+fib (2*k)-1)^2 := by
      have hx := lucas_square k
      simp only [List.map_cons,List.sum_cons,l]
      omega
    rw [← h, zeckendorf_sum_fib hr, List.length_cons]
    have hl₁ := List.length_erase_add_one ha
    have hl₂ := List.length_erase_add_one hb'
    rw [length_indices] at hl₁
    dsimp [l]
    omega

end ZeckendorfSquares


namespace ZeckendorfSquares

open Nat

local instance : IsTrans ℕ (fun a b => b+2 ≤ a) where
  trans _ _ _ h₁ h₂ := by omega

private lemma head_chain {a : ℕ} {l : List ℕ} (h : (a :: l).IsZeckendorfRep) :
    l.IsZeckendorfRep ∧ 2 ≤ a ∧ (∀ b ∈ l, b+2 ≤ a) := by
  have hp := List.isChain_iff_pairwise.mp h
  simp only [List.cons_append, List.pairwise_cons] at hp
  exact ⟨List.isChain_iff_pairwise.mpr hp.2,
    by simpa using hp.1 0 (by simp),
    fun b hb => hp.1 b (List.mem_append_left _ hb)⟩

private lemma head_length (a : ℕ) (l : List ℕ) (h : (a :: l).IsZeckendorfRep) :
    2 * (a :: l).length ≤ a := by
  induction l generalizing a with
  | nil => simpa using (head_chain h).2.1
  | cons b l ih =>
    obtain ⟨hr, _, hle⟩ := head_chain h
    have H := ih b hr
    have H' := hle b (by simp)
    simp only [List.length_cons] at *
    omega

private lemma le_fib_sum_of_mem {l : List ℕ} {j : ℕ} (hj : j ∈ l) :
    fib j ≤ (l.map fib).sum := by
  induction l with
  | nil => simp at hj
  | cons a l ih =>
    simp only [List.mem_cons] at hj
    rcases hj with rfl | hj
    · simp
    · exact le_trans (ih hj) (by simp)


end ZeckendorfSquares

namespace ZeckendorfSquares
open Nat

private lemma sum_fibs_initial (d : ℕ) : (∑ j : Fin d, fib (j : ℕ)) + 1 = fib (d+1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [show d+1+1 = d+2 by omega, fib_add_two]
    omega

/-- The missing positions in a nearly full nonconsecutive expansion give a
short Fibonacci sum. The cutpoints are ordered and each is at most the weight. -/
lemma sparse_complement (l : List ℕ) (d : ℕ) (hl : l.IsZeckendorfRep)
    (hcap : ∀ j ∈ l, j ≤ 2*l.length+d) :
    ∃ c : Fin d → Fin (l.length+1), Monotone c ∧
      (l.map fib).sum + 1 + (∑ j : Fin d, fib (2*(c j : ℕ)+(j : ℕ))) =
        fib (2*l.length+d+1) := by
  induction l generalizing d with
  | nil =>
    refine ⟨fun _ => 0, monotone_const, ?_⟩
    simpa [add_comm] using sum_fibs_initial d
  | cons a l IH =>
    have hR := head_chain hl
    have hlen := head_length a l hl
    have hbound := hcap a (by simp)
    simp only [List.length_cons] at hlen hbound ⊢
    suffices H : ∀ d, a ≤ 2*(l.length+1)+d →
        ∃ c : Fin d → Fin (l.length+1+1), Monotone c ∧
          fib a + (l.map fib).sum + 1 +
              (∑ j : Fin d, fib (2*(c j : ℕ)+(j : ℕ))) = fib (2*(l.length+1)+d+1) by
      simpa only [List.length_cons, List.map_cons, List.sum_cons] using H d hbound
    intro d
    induction d with
    | zero =>
      intro ha
      have hEq : a = 2*(l.length+1) := by omega
      obtain ⟨c, hc, hs⟩ := IH 0 hR.1 (fun j hj => by have := hR.2.2 j hj; omega)
      refine ⟨fun j => (c j).castSucc, (fun _ _ hij => Fin.castSucc_le_castSucc_iff.mpr (hc hij)), ?_⟩
      simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hs ⊢
      rw [show 2*(l.length+1)+1=(2*l.length+1)+2 by omega, fib_add_two,
        show 2*l.length+1+1=2*(l.length+1) by omega, ← hEq, ← hs]
      omega
    | succ d hd =>
      intro ha
      by_cases htop : a = 2*(l.length+1)+(d+1)
      · obtain ⟨c, hc, hs⟩ := IH (d+1) hR.1 (fun j hj => by have := hR.2.2 j hj; omega)
        refine ⟨fun j => (c j).castSucc, (fun _ _ hij => Fin.castSucc_le_castSucc_iff.mpr (hc hij)), ?_⟩
        simp only [Fin.val_castSucc]
        rw [show 2*(l.length+1)+(d+1)+1=(2*l.length+(d+1)+1)+2 by omega,
          fib_add_two, show 2*l.length+(d+1)+1+1=a by omega, ← hs]
        omega
      · obtain ⟨c, hc, hs⟩ := hd (by omega)
        let last : Fin (l.length+1+1) := Fin.last (l.length+1)
        refine ⟨Fin.snoc c last, ?_, ?_⟩
        · intro i j hij
          induction i using Fin.lastCases with
          | last =>
            have hE := le_antisymm hij j.le_last
            rw [← hE]
          | cast i =>
            induction j using Fin.lastCases with
            | last => simpa only [Fin.snoc_last, Fin.snoc_castSucc, last] using (c i).le_last
            | cast j => simpa only [Fin.snoc_castSucc] using hc (Fin.castSucc_le_castSucc_iff.mp hij)
        · rw [Fin.sum_univ_castSucc]
          simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last, last]
          rw [show 2*(l.length+1)+(d+1)+1=(2*(l.length+1)+d)+2 by omega, fib_add_two, ← hs]
          omega

lemma square_as_sparse_complement (k r d t : ℕ) (hd : 4*k+3 = 2*r+d)
    (ht : t ≤ fib (2*k+2) + fib (2*k)) (hlen : (zeckendorf (t^2)).length = r) :
    ∃ c : Fin d → Fin (r+1), Monotone c ∧
      t^2 + 1 + (∑ j : Fin d, fib (2*(c j : ℕ)+(j : ℕ))) = fib (4*k+4) := by
  have htop : t^2 < fib (4*k+4) := by
    have h := lucas_square k
    have hj := @fib_add_two (4*k+2)
    rw [show 4*k+2+1=4*k+3 by omega, show 4*k+2+2=4*k+4 by omega] at hj
    have hm := fib_mono (show 4*k+1 ≤ 4*k+2 by omega)
    have ht' : t^2 ≤ (fib (2*k+2)+fib (2*k))^2 := Nat.pow_le_pow_left ht 2
    omega
  have hc : ∀ j ∈ zeckendorf (t^2), j ≤ 2*(zeckendorf (t^2)).length+d := by
    intro j hj
    have h := le_fib_sum_of_mem hj
    rw [sum_zeckendorf_fib] at h
    have hn : j < 4*k+4 := (le_greatestFib.mpr h).trans_lt (greatestFib_lt.mpr htop)
    rw [hlen]
    omega
  have hs := sparse_complement _ d (isZeckendorfRep_zeckendorf _) hc
  rw [sum_zeckendorf_fib] at hs
  let u := zeckendorf (t^2)
  change u.length = r at hlen
  have H : ∃ c : Fin d → Fin (u.length+1), Monotone c ∧
      t^2 + 1 + (∑ j : Fin d, fib (2*(c j : ℕ)+(j : ℕ))) = fib (2*u.length+d+1) := hs
  have H' : ∃ c : Fin d → Fin (r+1), Monotone c ∧
      t^2 + 1 + (∑ j : Fin d, fib (2*(c j : ℕ)+(j : ℕ))) = fib (2*r+d+1) := hlen ▸ H
  rwa [show 2*r+d+1=4*k+4 by omega] at H'

end ZeckendorfSquares


namespace ZeckendorfSquares
open Nat

/-- Each weakly ordered cutpoint tuple gives one admissible Zeckendorf list,
and the compressed Fibonacci identity recovers its value. -/
lemma cutpoints_realized (r d : ℕ) (c : Fin d → Fin (r+1)) (hc : Monotone c) :
    ∃ l : List ℕ, l.IsZeckendorfRep ∧ l.length = r ∧ (∀ j ∈ l, j ≤ 2*r+d) ∧
      (l.map fib).sum + 1 + (∑ j : Fin d, fib (2*(c j : ℕ)+(j : ℕ))) = fib (2*r+d+1) := by
  induction r generalizing d with
  | zero =>
    have hz (j : Fin d) : (c j : ℕ) = 0 := by have := (c j).isLt; omega
    refine ⟨[], by simp, rfl, by simp, ?_⟩
    simpa [hz, add_comm] using sum_fibs_initial d
  | succ r hr =>
    induction d with
    | zero =>
      let v : Fin 0 → Fin (r+1) := Fin.elim0
      obtain ⟨l, hl, hlen, hcap, hsum⟩ := hr 0 v (by intro i; exact Fin.elim0 i)
      let a := 2*(r+1)
      refine ⟨a::l, prepend_rep hl (by dsimp [a]; omega)
        (fun j hj => by have := hcap j hj; dsimp [a]; omega), by simp [hlen], ?_, ?_⟩
      · intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · simp [a]
        · have := hcap j hj
          dsimp [a]
          omega
      · simp only [List.map_cons, List.sum_cons, Finset.univ_eq_empty, Finset.sum_empty,
          add_zero] at hsum ⊢
        rw [show 2*(r+1)+1=(2*r+1)+2 by omega, fib_add_two,
          show 2*r+1+1=a by dsimp [a]; omega, ← hsum]
        omega
    | succ d hd =>
      by_cases hlast : c (Fin.last d) = Fin.last (r+1)
      · let v : Fin d → Fin (r+1+1) := fun j => c j.castSucc
        have hv : Monotone v := fun _ _ h => hc (Fin.castSucc_le_castSucc_iff.mpr h)
        obtain ⟨l, hl, hlen, hcap, hsum⟩ := hd v hv
        refine ⟨l, hl, hlen, fun j hj => (hcap j hj).trans (by omega), ?_⟩
        rw [Fin.sum_univ_castSucc]
        simp only [hlast, Fin.val_last, Fin.val_castSucc]
        change (l.map fib).sum + 1 + ((∑ j : Fin d, fib (2*(v j : ℕ)+(j : ℕ))) +
          fib (2*(r+1)+d)) = fib (2*(r+1)+(d+1)+1)
        rw [show 2*(r+1)+(d+1)+1=(2*(r+1)+d)+2 by omega, fib_add_two, ← hsum]
        omega
      · have hclt (j : Fin (d+1)) : (c j : ℕ) < r+1 := by
          have hj := hc (Fin.le_last j)
          have hs := (c (Fin.last d)).le_last
          have hv : (c (Fin.last d) : ℕ) ≠ r+1 := by
            intro he
            exact hlast (Fin.ext he)
          simp only [Fin.le_iff_val_le_val, Fin.val_last] at hj hs
          omega
        let v : Fin (d+1) → Fin (r+1) := fun j => ⟨c j, hclt j⟩
        have hv : Monotone v := fun _ _ h => hc h
        obtain ⟨l, hl, hlen, hcap, hsum⟩ := hr (d+1) v hv
        let a := 2*(r+1)+(d+1)
        refine ⟨a::l, prepend_rep hl (by dsimp [a]; omega)
          (fun j hj => by have := hcap j hj; dsimp [a]; omega), by simp [hlen], ?_, ?_⟩
        · intro j hj
          rcases List.mem_cons.mp hj with rfl | hj
          · simp [a]
          · have := hcap j hj
            omega
        · simp only [List.map_cons, List.sum_cons]
          change fib a + (l.map fib).sum + 1 +
            (∑ j : Fin (d+1), fib (2*(v j : ℕ)+(j : ℕ))) = fib (2*(r+1)+(d+1)+1)
          rw [show 2*(r+1)+(d+1)+1=(2*r+(d+1)+1)+2 by omega, fib_add_two,
            show 2*r+(d+1)+1+1=a by dsimp [a]; omega, ← hsum]
          omega

end ZeckendorfSquares


namespace OMA.R_oeis_a182580_R2

open Nat OMA.S_oeis_a182580 ZeckendorfSquares

private lemma first_of_sparse_exclusion (k r d T : ℕ)
    (hd : 4*k+3 = 2*r+d) (hT : T ≤ fib (2*k+2) + fib (2*k))
    (hweight : A182576 T = r)
    (hx : ∀ c : Fin d → Fin (r+1), Monotone c → ∀ t < T,
      t^2 + 1 + (∑ j : Fin d, fib (2*(c j : ℕ)+(j : ℕ))) ≠ fib (4*k+4)) :
    a r = T := by
  have hmem : T ∈ {m | A182576 m = r} := hweight
  have hle := Nat.sInf_le hmem
  apply le_antisymm hle
  by_contra! hsmall
  have hatt : A182576 (a r) = r := Nat.sInf_mem ⟨T, hmem⟩
  obtain ⟨c, hc, hEq⟩ :=
    square_as_sparse_complement k r d (a r) hd (hle.trans hT) hatt
  exact hx c hc (a r) hsmall hEq

/-- Exclude an earlier square of weight `2*k` by bounding its three cutpoints. -/
def H1 : Prop := ∀ k : ℕ, 12 < k → ∀ c : Fin 3 → Fin (2*k+1), Monotone c →
  ∀ t < fib (2*k+2) + fib (2*k),
    t^2 + 1 + (∑ j : Fin 3, fib (2*(c j : ℕ)+(j : ℕ))) ≠ fib (4*k+4)

/-- Exclude an earlier square of weight `2*k-1` using five cutpoints. -/
def H2 : Prop := ∀ k : ℕ, 12 < k → ∀ c : Fin 5 → Fin ((2*k-1)+1), Monotone c →
  ∀ t < fib (2*k+2) + fib (2*k) - 1,
    t^2 + 1 + (∑ j : Fin 5, fib (2*(c j : ℕ)+(j : ℕ))) ≠ fib (4*k+4)

/-- Combine the exact Lucas witnesses with the two sparse-complement exclusions. -/
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a182580.main := by
  intro hEven hOdd k hk
  obtain ⟨we, wo⟩ := witnesses k (by omega)
  have he : a (2*k) = fib (2*k+2) + fib (2*k) :=
    first_of_sparse_exclusion k (2*k) 3 _ (by omega) le_rfl we
      (hEven k hk)
  have ho : a (2*k-1) = fib (2*k+2) + fib (2*k) - 1 :=
    first_of_sparse_exclusion k (2*k-1) 5 _ (by omega) (Nat.sub_le _ _)
      wo (hOdd k hk)
  have hp : 0 < fib (2*k+2) := fib_pos.mpr (by omega)
  omega

end OMA.R_oeis_a182580_R2
