import OMAReductions.R_oeis_a320574_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1


-- Credit: @mathceo
noncomputable section
namespace H2SmallSwap

def colors {n : ℕ} (f : Fin n → Fin n) : Finset ℤ :=
  (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).image
    (fun p => ((p.1 : ℤ)-p.2)^2 + ((f p.1 : ℤ)-f p.2)^2)

abbrev gain {n : ℕ} (f : Fin n → Fin n) (x y : Fin n) : Prop :=
  4 ≤ (colors (fun i => f (Equiv.swap x y i)) \ colors f).card

def AtSize (n : ℕ) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), Fin.revPerm * σ * Fin.revPerm = σ →
    ∃ x y : Fin n, x ≠ y ∧
      (∀ i : Fin n, (i=x ∨ i=y) → ¬(i.rev=x ∨ i.rev=y)) ∧ gain σ x y

theorem central {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (h : Fin.revPerm * σ * Fin.revPerm = σ) (i : Fin n) :
    σ i.rev = (σ i).rev := by
  have e := DFunLike.congr_fun h i.rev
  change (σ i.rev.rev).rev = σ i.rev at e
  rw [Fin.rev_rev] at e
  exact e.symm

theorem central_mid {m : ℕ} (σ : Equiv.Perm (Fin (2*m+1)))
    (h : Fin.revPerm*σ*Fin.revPerm=σ) (i : Fin (2*m+1)) (hi : i.val=m) :
    σ i=i := by
  have self : i.rev=i := by apply Fin.ext; rw [Fin.val_rev,hi]; omega
  have eq := central h i
  rw [self] at eq
  have ev := congrArg Fin.val eq
  rw [Fin.val_rev] at ev
  apply Fin.ext
  rw [hi]
  omega

end H2SmallSwap
end

noncomputable section
namespace H2SmallSwap


set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
set_option synthInstance.maxSize 4096 in
private theorem H2Small7_checked_table : ∀ a b c : Fin 7,
    a ≠ b →
    a ≠ b.rev →
    a ≠ c →
    a ≠ c.rev →
    b ≠ c →
    b ≠ c.rev →
    a ≠ 3 →
    b ≠ 3 →
    c ≠ 3 →
    gain ![a, b, c, 3, c.rev, b.rev, a.rev] 0 1 ∨
    gain ![a, b, c, 3, c.rev, b.rev, a.rev] 0 4 := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
set_option synthInstance.maxSize 4096 in
theorem size_7 : AtSize 7 := by
  intro σ turn
  have mid : σ 3=3 := central_mid (m:=3) σ turn 3 rfl
  have shape : ⇑σ=![σ 0, σ 1, σ 2, 3, (σ 2).rev, (σ 1).rev, (σ 0).rev] := by
    funext i
    fin_cases i
    · rfl
    · rfl
    · rfl
    · exact mid
    · exact central turn 2
    · exact central turn 1
    · exact central turn 0
  have data := H2Small7_checked_table (σ 0) (σ 1) (σ 2)
    (σ.injective.ne (by decide : (0:Fin 7) ≠ 1))
    (by rw [← central turn (1:Fin 7)]; exact σ.injective.ne (by decide : (0:Fin 7) ≠ Fin.rev 1))
    (σ.injective.ne (by decide : (0:Fin 7) ≠ 2))
    (by rw [← central turn (2:Fin 7)]; exact σ.injective.ne (by decide : (0:Fin 7) ≠ Fin.rev 2))
    (σ.injective.ne (by decide : (1:Fin 7) ≠ 2))
    (by rw [← central turn (2:Fin 7)]; exact σ.injective.ne (by decide : (1:Fin 7) ≠ Fin.rev 2))
    (by rw [←mid]; exact σ.injective.ne (by decide : (0:Fin 7)≠3))
    (by rw [←mid]; exact σ.injective.ne (by decide : (1:Fin 7)≠3))
    (by rw [←mid]; exact σ.injective.ne (by decide : (2:Fin 7)≠3))
  rcases data with h | h
  · refine ⟨0, 1, by decide, by decide, ?_⟩
    rw [shape]
    exact h
  · refine ⟨0, 4, by decide, by decide, ?_⟩
    rw [shape]
    exact h


end H2SmallSwap
end

noncomputable section
namespace H2SmallSwap


set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
set_option synthInstance.maxSize 4096 in
private theorem H2Small9_checked_table : ∀ a b c d : Fin 9,
    a ≠ b →
    a ≠ b.rev →
    a ≠ c →
    a ≠ c.rev →
    a ≠ d →
    a ≠ d.rev →
    b ≠ c →
    b ≠ c.rev →
    b ≠ d →
    b ≠ d.rev →
    c ≠ d →
    c ≠ d.rev →
    a ≠ 4 →
    b ≠ 4 →
    c ≠ 4 →
    d ≠ 4 →
    gain ![a, b, c, d, 4, d.rev, c.rev, b.rev, a.rev] 0 1 ∨
    gain ![a, b, c, d, 4, d.rev, c.rev, b.rev, a.rev] 0 2 := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
set_option synthInstance.maxSize 4096 in
theorem size_9 : AtSize 9 := by
  intro σ turn
  have mid : σ 4=4 := central_mid (m:=4) σ turn 4 rfl
  have shape : ⇑σ=![σ 0, σ 1, σ 2, σ 3, 4, (σ 3).rev, (σ 2).rev, (σ 1).rev, (σ 0).rev] := by
    funext i
    fin_cases i
    · rfl
    · rfl
    · rfl
    · rfl
    · exact mid
    · exact central turn 3
    · exact central turn 2
    · exact central turn 1
    · exact central turn 0
  have data := H2Small9_checked_table (σ 0) (σ 1) (σ 2) (σ 3)
    (σ.injective.ne (by decide : (0:Fin 9) ≠ 1))
    (by rw [← central turn (1:Fin 9)]; exact σ.injective.ne (by decide : (0:Fin 9) ≠ Fin.rev 1))
    (σ.injective.ne (by decide : (0:Fin 9) ≠ 2))
    (by rw [← central turn (2:Fin 9)]; exact σ.injective.ne (by decide : (0:Fin 9) ≠ Fin.rev 2))
    (σ.injective.ne (by decide : (0:Fin 9) ≠ 3))
    (by rw [← central turn (3:Fin 9)]; exact σ.injective.ne (by decide : (0:Fin 9) ≠ Fin.rev 3))
    (σ.injective.ne (by decide : (1:Fin 9) ≠ 2))
    (by rw [← central turn (2:Fin 9)]; exact σ.injective.ne (by decide : (1:Fin 9) ≠ Fin.rev 2))
    (σ.injective.ne (by decide : (1:Fin 9) ≠ 3))
    (by rw [← central turn (3:Fin 9)]; exact σ.injective.ne (by decide : (1:Fin 9) ≠ Fin.rev 3))
    (σ.injective.ne (by decide : (2:Fin 9) ≠ 3))
    (by rw [← central turn (3:Fin 9)]; exact σ.injective.ne (by decide : (2:Fin 9) ≠ Fin.rev 3))
    (by rw [←mid]; exact σ.injective.ne (by decide : (0:Fin 9)≠4))
    (by rw [←mid]; exact σ.injective.ne (by decide : (1:Fin 9)≠4))
    (by rw [←mid]; exact σ.injective.ne (by decide : (2:Fin 9)≠4))
    (by rw [←mid]; exact σ.injective.ne (by decide : (3:Fin 9)≠4))
  rcases data with h | h
  · refine ⟨0, 1, by decide, by decide, ?_⟩
    rw [shape]
    exact h
  · refine ⟨0, 2, by decide, by decide, ?_⟩
    rw [shape]
    exact h


end H2SmallSwap
end

noncomputable section
namespace H2SmallFast
open Finset H2SmallSwap

def ones (a : ℕ) : ℕ :=
  let b := a-((a >>> 1) &&& 85)
  let c := (b &&& 51)+((b >>> 2) &&& 51)
  (c+(c >>> 4)) &&& 15

def count : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | k+1, m, acc => count k (m >>> 8) (acc+ones (m%256))

def bitSum (m len : ℕ) := ∑ i ∈ range len, (m.testBit i).toNat

private theorem byte : ∀ i : Fin 256, ones i.val = bitSum i.val 8 := by decide +kernel

theorem count_spec (k m acc : ℕ) : count k m acc = acc + bitSum m (8*k) := by
  induction k generalizing m acc with
  | zero => simp [count,bitSum]
  | succ k ih =>
    have head : ones (m%256) = bitSum m 8 := by
      rw [byte ⟨m%256,Nat.mod_lt _ (by decide)⟩]
      apply sum_congr rfl
      intro i hi
      have bound := mem_range.mp hi
      change ((m % 256).testBit i).toNat = (m.testBit i).toNat
      rw [show 256 = 2^8 by decide,Nat.testBit_mod_two_pow]
      simp [bound]
    rw [count,ih,head]
    simp only [bitSum, Nat.mul_succ]
    rw [show 8*k+8=8+8*k by omega,sum_range_add]
    simp only [Nat.testBit_shiftRight,add_assoc]

def support (m len : ℕ) := (range len).filter (fun d => m.testBit d)

theorem support_card (m len : ℕ) : (support m len).card = bitSum m len := by
  unfold support bitSum
  rw [show ((range len).filter (fun d => m.testBit d)).card =
      ∑ _i ∈ (range len).filter (fun d => m.testBit d), (1:ℕ) by simp,sum_filter]
  apply sum_congr rfl
  intro d _
  cases h : m.testBit d <;> simp [h]

def collect {α : Type} (xs : List α) (f : α → ℕ) (seed : ℕ := 0) :=
  xs.foldl (fun m x => m ||| f x) seed

private theorem collect_bit {α : Type} (xs : List α) (f : α → ℕ) (seed d : ℕ) :
    (collect xs f seed).testBit d ↔ seed.testBit d ∨ ∃ x ∈ xs, (f x).testBit d := by
  induction xs generalizing seed with
  | nil => simp [collect]
  | cons x xs ih =>
    change (collect xs f (seed ||| f x)).testBit d ↔ _
    rw [ih,Nat.testBit_or]
    simp [or_assoc]

private theorem collect_zero {α : Type} (xs : List α) (f : α → ℕ) (d : ℕ) :
    (collect xs f).testBit d ↔ ∃ x ∈ xs, (f x).testBit d := by
  rw [collect_bit]
  simp

private theorem singleton_bit (x d : ℕ) : (1 <<< x).testBit d ↔ x=d := by
  simp [Nat.one_shiftLeft,Nat.testBit_two_pow]

def edge {n : ℕ} (f : Fin n → Fin n) (i j : Fin n) : ℤ :=
  ((i:ℤ)-j)^2+((f i:ℤ)-f j)^2

def mask {n : ℕ} (f : Fin n → Fin n) : ℕ :=
  collect (List.finRange n) fun i =>
    collect (List.finRange n) fun j =>
      if i< j then 1 <<< (edge f i j).toNat else 0

private theorem test_score {n : ℕ} (f : Fin n → Fin n) (d : ℕ) :
    (mask f).testBit d ↔ (d:ℤ)∈ colors f := by
  rw [mask,collect_zero]
  constructor
  · rintro ⟨i,_,hi⟩
    rw [collect_zero] at hi
    obtain ⟨j,_,hj⟩ := hi
    by_cases h : i< j
    · rw [if_pos h] at hj
      have eq := (singleton_bit _ _).mp hj
      apply mem_image.mpr
      refine ⟨(i,j), mem_filter.mpr ⟨mem_univ _,h⟩, ?_⟩
      change edge f i j = (d:ℤ)
      rw [← eq, Int.toNat_of_nonneg]
      unfold edge
      positivity
    · simp [h] at hj
  · intro h
    obtain ⟨⟨i,j⟩,hij,he⟩ := mem_image.mp h
    have lt : i< j := (mem_filter.mp hij).2
    refine ⟨i,List.mem_finRange _,(collect_zero _ _ _).mpr ⟨j,List.mem_finRange _,?_⟩⟩
    rw [if_pos lt]
    apply (singleton_bit _ _).mpr
    change edge f i j=(d:ℤ) at he
    simp [he]

def fresh {n : ℕ} (f : Fin n → Fin n) (x y : Fin n) :=
  let old := mask f
  let new := mask (fun i => f (Equiv.swap x y i))
  new ^^^ (new &&& old)

def score {n : ℕ} (f : Fin n → Fin n) (x y : Fin n) (bytes : ℕ) :=
  count bytes (fresh f x y) 0

theorem score_sound {n : ℕ} (f : Fin n → Fin n) (x y : Fin n) (bytes : ℕ) :
    score f x y bytes ≤ (colors (fun i => f (Equiv.swap x y i)) \ colors f).card := by
  rw [score,count_spec,zero_add,←support_card]
  apply card_le_card_of_injOn (fun d : ℕ => (d:ℤ))
  · intro d hd
    obtain ⟨_,hb⟩ := mem_filter.mp hd
    change (fresh f x y).testBit d=true at hb
    rw [fresh,Nat.testBit_xor,Nat.testBit_and] at hb
    apply mem_sdiff.mpr
    constructor
    · apply (test_score _ _).mp
      cases t : (mask (fun i => f (Equiv.swap x y i))).testBit d <;> simp_all
    · intro h
      have yes := (test_score _ _).mpr h
      simp [yes] at hb
  · intro i _ j _ e
    change (i:ℤ)=(j:ℤ) at e
    exact_mod_cast e

end H2SmallFast
end

noncomputable section
namespace H2SmallSwap
open H2SmallFast


set_option maxRecDepth 200000 in
set_option maxHeartbeats 30000000 in
set_option synthInstance.maxSize 4096 in
theorem table_11_0 :
    (0:Fin 11) ≠ 5 →
    ∀ b : Fin 11,
    b ≠ 5 →
    (0:Fin 11) ≠ b →
    (0:Fin 11) ≠ b.rev →
    ∀ c : Fin 11,
    c ≠ 5 →
    (0:Fin 11) ≠ c →
    (0:Fin 11) ≠ c.rev →
    b ≠ c →
    b ≠ c.rev →
    ∀ d : Fin 11,
    d ≠ 5 →
    (0:Fin 11) ≠ d →
    (0:Fin 11) ≠ d.rev →
    b ≠ d →
    b ≠ d.rev →
    c ≠ d →
    c ≠ d.rev →
    ∀ e : Fin 11,
    e ≠ 5 →
    (0:Fin 11) ≠ e →
    (0:Fin 11) ≠ e.rev →
    b ≠ e →
    b ≠ e.rev →
    c ≠ e →
    c ≠ e.rev →
    d ≠ e →
    d ≠ e.rev →
    4 ≤ score ![(0:Fin 11), b, c, d, e, 5, e.rev, d.rev, c.rev, b.rev, (0:Fin 11).rev] 0 1 26 ∨
    4 ≤ score ![(0:Fin 11), b, c, d, e, 5, e.rev, d.rev, c.rev, b.rev, (0:Fin 11).rev] 0 2 26 := by
  decide +kernel

end H2SmallSwap
end

noncomputable section
namespace H2SmallSwap
open H2SmallFast


set_option maxRecDepth 200000 in
set_option maxHeartbeats 30000000 in
set_option synthInstance.maxSize 4096 in
theorem table_11_1 :
    (1:Fin 11) ≠ 5 →
    ∀ b : Fin 11,
    b ≠ 5 →
    (1:Fin 11) ≠ b →
    (1:Fin 11) ≠ b.rev →
    ∀ c : Fin 11,
    c ≠ 5 →
    (1:Fin 11) ≠ c →
    (1:Fin 11) ≠ c.rev →
    b ≠ c →
    b ≠ c.rev →
    ∀ d : Fin 11,
    d ≠ 5 →
    (1:Fin 11) ≠ d →
    (1:Fin 11) ≠ d.rev →
    b ≠ d →
    b ≠ d.rev →
    c ≠ d →
    c ≠ d.rev →
    ∀ e : Fin 11,
    e ≠ 5 →
    (1:Fin 11) ≠ e →
    (1:Fin 11) ≠ e.rev →
    b ≠ e →
    b ≠ e.rev →
    c ≠ e →
    c ≠ e.rev →
    d ≠ e →
    d ≠ e.rev →
    4 ≤ score ![(1:Fin 11), b, c, d, e, 5, e.rev, d.rev, c.rev, b.rev, (1:Fin 11).rev] 0 1 26 ∨
    4 ≤ score ![(1:Fin 11), b, c, d, e, 5, e.rev, d.rev, c.rev, b.rev, (1:Fin 11).rev] 0 2 26 := by
  decide +kernel

end H2SmallSwap
end

noncomputable section
namespace H2SmallSwap
open H2SmallFast


set_option maxRecDepth 200000 in
set_option maxHeartbeats 30000000 in
set_option synthInstance.maxSize 4096 in
theorem table_11_2 :
    (2:Fin 11) ≠ 5 →
    ∀ b : Fin 11,
    b ≠ 5 →
    (2:Fin 11) ≠ b →
    (2:Fin 11) ≠ b.rev →
    ∀ c : Fin 11,
    c ≠ 5 →
    (2:Fin 11) ≠ c →
    (2:Fin 11) ≠ c.rev →
    b ≠ c →
    b ≠ c.rev →
    ∀ d : Fin 11,
    d ≠ 5 →
    (2:Fin 11) ≠ d →
    (2:Fin 11) ≠ d.rev →
    b ≠ d →
    b ≠ d.rev →
    c ≠ d →
    c ≠ d.rev →
    ∀ e : Fin 11,
    e ≠ 5 →
    (2:Fin 11) ≠ e →
    (2:Fin 11) ≠ e.rev →
    b ≠ e →
    b ≠ e.rev →
    c ≠ e →
    c ≠ e.rev →
    d ≠ e →
    d ≠ e.rev →
    4 ≤ score ![(2:Fin 11), b, c, d, e, 5, e.rev, d.rev, c.rev, b.rev, (2:Fin 11).rev] 0 1 26 ∨
    4 ≤ score ![(2:Fin 11), b, c, d, e, 5, e.rev, d.rev, c.rev, b.rev, (2:Fin 11).rev] 0 2 26 := by
  decide +kernel

end H2SmallSwap
end

noncomputable section
namespace H2SmallSwap
open H2SmallFast


set_option maxRecDepth 200000 in
set_option maxHeartbeats 30000000 in
set_option synthInstance.maxSize 4096 in
theorem table_11_3 :
    (3:Fin 11) ≠ 5 →
    ∀ b : Fin 11,
    b ≠ 5 →
    (3:Fin 11) ≠ b →
    (3:Fin 11) ≠ b.rev →
    ∀ c : Fin 11,
    c ≠ 5 →
    (3:Fin 11) ≠ c →
    (3:Fin 11) ≠ c.rev →
    b ≠ c →
    b ≠ c.rev →
    ∀ d : Fin 11,
    d ≠ 5 →
    (3:Fin 11) ≠ d →
    (3:Fin 11) ≠ d.rev →
    b ≠ d →
    b ≠ d.rev →
    c ≠ d →
    c ≠ d.rev →
    ∀ e : Fin 11,
    e ≠ 5 →
    (3:Fin 11) ≠ e →
    (3:Fin 11) ≠ e.rev →
    b ≠ e →
    b ≠ e.rev →
    c ≠ e →
    c ≠ e.rev →
    d ≠ e →
    d ≠ e.rev →
    4 ≤ score ![(3:Fin 11), b, c, d, e, 5, e.rev, d.rev, c.rev, b.rev, (3:Fin 11).rev] 0 1 26 ∨
    4 ≤ score ![(3:Fin 11), b, c, d, e, 5, e.rev, d.rev, c.rev, b.rev, (3:Fin 11).rev] 0 2 26 := by
  decide +kernel

end H2SmallSwap
end

noncomputable section
namespace H2SmallSwap
open H2SmallFast


set_option maxRecDepth 200000 in
set_option maxHeartbeats 30000000 in
set_option synthInstance.maxSize 4096 in
theorem table_11_4 :
    (4:Fin 11) ≠ 5 →
    ∀ b : Fin 11,
    b ≠ 5 →
    (4:Fin 11) ≠ b →
    (4:Fin 11) ≠ b.rev →
    ∀ c : Fin 11,
    c ≠ 5 →
    (4:Fin 11) ≠ c →
    (4:Fin 11) ≠ c.rev →
    b ≠ c →
    b ≠ c.rev →
    ∀ d : Fin 11,
    d ≠ 5 →
    (4:Fin 11) ≠ d →
    (4:Fin 11) ≠ d.rev →
    b ≠ d →
    b ≠ d.rev →
    c ≠ d →
    c ≠ d.rev →
    ∀ e : Fin 11,
    e ≠ 5 →
    (4:Fin 11) ≠ e →
    (4:Fin 11) ≠ e.rev →
    b ≠ e →
    b ≠ e.rev →
    c ≠ e →
    c ≠ e.rev →
    d ≠ e →
    d ≠ e.rev →
    4 ≤ score ![(4:Fin 11), b, c, d, e, 5, e.rev, d.rev, c.rev, b.rev, (4:Fin 11).rev] 0 1 26 ∨
    4 ≤ score ![(4:Fin 11), b, c, d, e, 5, e.rev, d.rev, c.rev, b.rev, (4:Fin 11).rev] 0 2 26 := by
  decide +kernel

end H2SmallSwap
end

noncomputable section
namespace H2SmallSwap
open H2SmallFast


set_option maxRecDepth 200000 in
set_option maxHeartbeats 30000000 in
set_option synthInstance.maxSize 4096 in
theorem table_11_5 :
    (5:Fin 11) ≠ 5 →
    ∀ b : Fin 11,
    b ≠ 5 →
    (5:Fin 11) ≠ b →
    (5:Fin 11) ≠ b.rev →
    ∀ c : Fin 11,
    c ≠ 5 →
    (5:Fin 11) ≠ c →
    (5:Fin 11) ≠ c.rev →
    b ≠ c →
    b ≠ c.rev →
    ∀ d : Fin 11,
    d ≠ 5 →
    (5:Fin 11) ≠ d →
    (5:Fin 11) ≠ d.rev →
    b ≠ d →
    b ≠ d.rev →
    c ≠ d →
    c ≠ d.rev →
    ∀ e : Fin 11,
    e ≠ 5 →
    (5:Fin 11) ≠ e →
    (5:Fin 11) ≠ e.rev →
    b ≠ e →
    b ≠ e.rev →
    c ≠ e →
    c ≠ e.rev →
    d ≠ e →
    d ≠ e.rev →
    4 ≤ score ![(5:Fin 11), b, c, d, e, 5, e.rev, d.rev, c.rev, b.rev, (5:Fin 11).rev] 0 1 26 ∨
    4 ≤ score ![(5:Fin 11), b, c, d, e, 5, e.rev, d.rev, c.rev, b.rev, (5:Fin 11).rev] 0 2 26 := by
  decide +kernel

end H2SmallSwap
end

noncomputable section
namespace H2SmallSwap
open H2SmallFast


set_option maxRecDepth 200000 in
set_option maxHeartbeats 30000000 in
set_option synthInstance.maxSize 4096 in
theorem table_11_6 :
    (6:Fin 11) ≠ 5 →
    ∀ b : Fin 11,
    b ≠ 5 →
    (6:Fin 11) ≠ b →
    (6:Fin 11) ≠ b.rev →
    ∀ c : Fin 11,
    c ≠ 5 →
    (6:Fin 11) ≠ c →
    (6:Fin 11) ≠ c.rev →
    b ≠ c →
    b ≠ c.rev →
    ∀ d : Fin 11,
    d ≠ 5 →
    (6:Fin 11) ≠ d →
    (6:Fin 11) ≠ d.rev →
    b ≠ d →
    b ≠ d.rev →
    c ≠ d →
    c ≠ d.rev →
    ∀ e : Fin 11,
    e ≠ 5 →
    (6:Fin 11) ≠ e →
    (6:Fin 11) ≠ e.rev →
    b ≠ e →
    b ≠ e.rev →
    c ≠ e →
    c ≠ e.rev →
    d ≠ e →
    d ≠ e.rev →
    4 ≤ score ![(6:Fin 11), b, c, d, e, 5, e.rev, d.rev, c.rev, b.rev, (6:Fin 11).rev] 0 1 26 ∨
    4 ≤ score ![(6:Fin 11), b, c, d, e, 5, e.rev, d.rev, c.rev, b.rev, (6:Fin 11).rev] 0 2 26 := by
  decide +kernel

end H2SmallSwap
end

noncomputable section
namespace H2SmallSwap
open H2SmallFast


set_option maxRecDepth 200000 in
set_option maxHeartbeats 30000000 in
set_option synthInstance.maxSize 4096 in
theorem table_11_7 :
    (7:Fin 11) ≠ 5 →
    ∀ b : Fin 11,
    b ≠ 5 →
    (7:Fin 11) ≠ b →
    (7:Fin 11) ≠ b.rev →
    ∀ c : Fin 11,
    c ≠ 5 →
    (7:Fin 11) ≠ c →
    (7:Fin 11) ≠ c.rev →
    b ≠ c →
    b ≠ c.rev →
    ∀ d : Fin 11,
    d ≠ 5 →
    (7:Fin 11) ≠ d →
    (7:Fin 11) ≠ d.rev →
    b ≠ d →
    b ≠ d.rev →
    c ≠ d →
    c ≠ d.rev →
    ∀ e : Fin 11,
    e ≠ 5 →
    (7:Fin 11) ≠ e →
    (7:Fin 11) ≠ e.rev →
    b ≠ e →
    b ≠ e.rev →
    c ≠ e →
    c ≠ e.rev →
    d ≠ e →
    d ≠ e.rev →
    4 ≤ score ![(7:Fin 11), b, c, d, e, 5, e.rev, d.rev, c.rev, b.rev, (7:Fin 11).rev] 0 1 26 ∨
    4 ≤ score ![(7:Fin 11), b, c, d, e, 5, e.rev, d.rev, c.rev, b.rev, (7:Fin 11).rev] 0 2 26 := by
  decide +kernel

end H2SmallSwap
end

noncomputable section
namespace H2SmallSwap
open H2SmallFast


set_option maxRecDepth 200000 in
set_option maxHeartbeats 30000000 in
set_option synthInstance.maxSize 4096 in
theorem table_11_8 :
    (8:Fin 11) ≠ 5 →
    ∀ b : Fin 11,
    b ≠ 5 →
    (8:Fin 11) ≠ b →
    (8:Fin 11) ≠ b.rev →
    ∀ c : Fin 11,
    c ≠ 5 →
    (8:Fin 11) ≠ c →
    (8:Fin 11) ≠ c.rev →
    b ≠ c →
    b ≠ c.rev →
    ∀ d : Fin 11,
    d ≠ 5 →
    (8:Fin 11) ≠ d →
    (8:Fin 11) ≠ d.rev →
    b ≠ d →
    b ≠ d.rev →
    c ≠ d →
    c ≠ d.rev →
    ∀ e : Fin 11,
    e ≠ 5 →
    (8:Fin 11) ≠ e →
    (8:Fin 11) ≠ e.rev →
    b ≠ e →
    b ≠ e.rev →
    c ≠ e →
    c ≠ e.rev →
    d ≠ e →
    d ≠ e.rev →
    4 ≤ score ![(8:Fin 11), b, c, d, e, 5, e.rev, d.rev, c.rev, b.rev, (8:Fin 11).rev] 0 1 26 ∨
    4 ≤ score ![(8:Fin 11), b, c, d, e, 5, e.rev, d.rev, c.rev, b.rev, (8:Fin 11).rev] 0 2 26 := by
  decide +kernel

end H2SmallSwap
end

noncomputable section
namespace H2SmallSwap
open H2SmallFast


set_option maxRecDepth 200000 in
set_option maxHeartbeats 30000000 in
set_option synthInstance.maxSize 4096 in
theorem table_11_9 :
    (9:Fin 11) ≠ 5 →
    ∀ b : Fin 11,
    b ≠ 5 →
    (9:Fin 11) ≠ b →
    (9:Fin 11) ≠ b.rev →
    ∀ c : Fin 11,
    c ≠ 5 →
    (9:Fin 11) ≠ c →
    (9:Fin 11) ≠ c.rev →
    b ≠ c →
    b ≠ c.rev →
    ∀ d : Fin 11,
    d ≠ 5 →
    (9:Fin 11) ≠ d →
    (9:Fin 11) ≠ d.rev →
    b ≠ d →
    b ≠ d.rev →
    c ≠ d →
    c ≠ d.rev →
    ∀ e : Fin 11,
    e ≠ 5 →
    (9:Fin 11) ≠ e →
    (9:Fin 11) ≠ e.rev →
    b ≠ e →
    b ≠ e.rev →
    c ≠ e →
    c ≠ e.rev →
    d ≠ e →
    d ≠ e.rev →
    4 ≤ score ![(9:Fin 11), b, c, d, e, 5, e.rev, d.rev, c.rev, b.rev, (9:Fin 11).rev] 0 1 26 ∨
    4 ≤ score ![(9:Fin 11), b, c, d, e, 5, e.rev, d.rev, c.rev, b.rev, (9:Fin 11).rev] 0 2 26 := by
  decide +kernel

end H2SmallSwap
end

noncomputable section
namespace H2SmallSwap
open H2SmallFast


set_option maxRecDepth 200000 in
set_option maxHeartbeats 30000000 in
set_option synthInstance.maxSize 4096 in
theorem table_11_10 :
    (10:Fin 11) ≠ 5 →
    ∀ b : Fin 11,
    b ≠ 5 →
    (10:Fin 11) ≠ b →
    (10:Fin 11) ≠ b.rev →
    ∀ c : Fin 11,
    c ≠ 5 →
    (10:Fin 11) ≠ c →
    (10:Fin 11) ≠ c.rev →
    b ≠ c →
    b ≠ c.rev →
    ∀ d : Fin 11,
    d ≠ 5 →
    (10:Fin 11) ≠ d →
    (10:Fin 11) ≠ d.rev →
    b ≠ d →
    b ≠ d.rev →
    c ≠ d →
    c ≠ d.rev →
    ∀ e : Fin 11,
    e ≠ 5 →
    (10:Fin 11) ≠ e →
    (10:Fin 11) ≠ e.rev →
    b ≠ e →
    b ≠ e.rev →
    c ≠ e →
    c ≠ e.rev →
    d ≠ e →
    d ≠ e.rev →
    4 ≤ score ![(10:Fin 11), b, c, d, e, 5, e.rev, d.rev, c.rev, b.rev, (10:Fin 11).rev] 0 1 26 ∨
    4 ≤ score ![(10:Fin 11), b, c, d, e, 5, e.rev, d.rev, c.rev, b.rev, (10:Fin 11).rev] 0 2 26 := by
  decide +kernel

end H2SmallSwap
end

noncomputable section
namespace H2SmallSwap
open H2SmallFast

private theorem every (a : Fin 11) :
    a ≠ 5 →
    ∀ b : Fin 11,
    b ≠ 5 →
    a ≠ b →
    a ≠ b.rev →
    ∀ c : Fin 11,
    c ≠ 5 →
    a ≠ c →
    a ≠ c.rev →
    b ≠ c →
    b ≠ c.rev →
    ∀ d : Fin 11,
    d ≠ 5 →
    a ≠ d →
    a ≠ d.rev →
    b ≠ d →
    b ≠ d.rev →
    c ≠ d →
    c ≠ d.rev →
    ∀ e : Fin 11,
    e ≠ 5 →
    a ≠ e →
    a ≠ e.rev →
    b ≠ e →
    b ≠ e.rev →
    c ≠ e →
    c ≠ e.rev →
    d ≠ e →
    d ≠ e.rev →
    4 ≤ score ![a, b, c, d, e, 5, e.rev, d.rev, c.rev, b.rev, a.rev] 0 1 26 ∨
    4 ≤ score ![a, b, c, d, e, 5, e.rev, d.rev, c.rev, b.rev, a.rev] 0 2 26 := by
  fin_cases a
  · exact table_11_0
  · exact table_11_1
  · exact table_11_2
  · exact table_11_3
  · exact table_11_4
  · exact table_11_5
  · exact table_11_6
  · exact table_11_7
  · exact table_11_8
  · exact table_11_9
  · exact table_11_10

theorem size_fast_11 : AtSize 11 := by
  intro σ turn
  have mid : σ 5=5 := central_mid (m:=5) σ turn 5 rfl
  have shape : ⇑σ=![σ 0, σ 1, σ 2, σ 3, σ 4, 5, (σ 4).rev, (σ 3).rev, (σ 2).rev, (σ 1).rev, (σ 0).rev] := by
    funext i
    fin_cases i
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact mid
    · exact central turn 4
    · exact central turn 3
    · exact central turn 2
    · exact central turn 1
    · exact central turn 0
  have data := every
    (σ 0)
    (by rw [←mid]; exact σ.injective.ne (by decide : (0:Fin 11)≠5))
    (σ 1)
    (by rw [←mid]; exact σ.injective.ne (by decide : (1:Fin 11)≠5))
    (σ.injective.ne (by decide : (0:Fin 11)≠1))
    (by rw [← central turn (1:Fin 11)]; exact σ.injective.ne (by decide : (0:Fin 11)≠Fin.rev 1))
    (σ 2)
    (by rw [←mid]; exact σ.injective.ne (by decide : (2:Fin 11)≠5))
    (σ.injective.ne (by decide : (0:Fin 11)≠2))
    (by rw [← central turn (2:Fin 11)]; exact σ.injective.ne (by decide : (0:Fin 11)≠Fin.rev 2))
    (σ.injective.ne (by decide : (1:Fin 11)≠2))
    (by rw [← central turn (2:Fin 11)]; exact σ.injective.ne (by decide : (1:Fin 11)≠Fin.rev 2))
    (σ 3)
    (by rw [←mid]; exact σ.injective.ne (by decide : (3:Fin 11)≠5))
    (σ.injective.ne (by decide : (0:Fin 11)≠3))
    (by rw [← central turn (3:Fin 11)]; exact σ.injective.ne (by decide : (0:Fin 11)≠Fin.rev 3))
    (σ.injective.ne (by decide : (1:Fin 11)≠3))
    (by rw [← central turn (3:Fin 11)]; exact σ.injective.ne (by decide : (1:Fin 11)≠Fin.rev 3))
    (σ.injective.ne (by decide : (2:Fin 11)≠3))
    (by rw [← central turn (3:Fin 11)]; exact σ.injective.ne (by decide : (2:Fin 11)≠Fin.rev 3))
    (σ 4)
    (by rw [←mid]; exact σ.injective.ne (by decide : (4:Fin 11)≠5))
    (σ.injective.ne (by decide : (0:Fin 11)≠4))
    (by rw [← central turn (4:Fin 11)]; exact σ.injective.ne (by decide : (0:Fin 11)≠Fin.rev 4))
    (σ.injective.ne (by decide : (1:Fin 11)≠4))
    (by rw [← central turn (4:Fin 11)]; exact σ.injective.ne (by decide : (1:Fin 11)≠Fin.rev 4))
    (σ.injective.ne (by decide : (2:Fin 11)≠4))
    (by rw [← central turn (4:Fin 11)]; exact σ.injective.ne (by decide : (2:Fin 11)≠Fin.rev 4))
    (σ.injective.ne (by decide : (3:Fin 11)≠4))
    (by rw [← central turn (4:Fin 11)]; exact σ.injective.ne (by decide : (3:Fin 11)≠Fin.rev 4))
  rcases data with h | h
  · refine ⟨0, 1, by decide, by decide, ?_⟩
    rw [shape]
    exact h.trans (score_sound _ 0 1 26)
  · refine ⟨0, 2, by decide, by decide, ?_⟩
    rw [shape]
    exact h.trans (score_sound _ 0 2 26)

end H2SmallSwap
end

theorem OMA.solution : OMA.R_oeis_a320574_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro n odd lo hi p turn
  obtain ⟨k, hk⟩ := odd
  interval_cases n
  · omega
  · exact H2SmallSwap.size_7 p turn
  · omega
  · exact H2SmallSwap.size_9 p turn
  · omega
  · exact H2SmallSwap.size_fast_11 p turn
