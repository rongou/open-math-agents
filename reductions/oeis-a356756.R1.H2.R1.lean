import OMAReductions.R_oeis_a356756_R1

/-!
# A finite initial range and the modulo-105 wheel

Credit: @pRizz

The composite branch above one million can be restricted to odd parameters
in forty residue classes modulo 105. This is a direct consequence of the
congruence tests already supplied as premises by the parent reduction.
-/

namespace OMA.R_oeis_a356756_R1_H2_R1

open Finset

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem wheel_table : ∀ a : Fin 105,
    105 ≤ 2*((range 105).filter fun x => (x^2+x+a.val).Coprime 105).card ↔
      a.val ∈ ({2,4,11,14,16,17,20,23,26,29,31,32,34,37,38,41,44,46,47,52,53,
        56,59,62,65,67,71,74,76,77,80,83,86,89,92,94,95,97,101,104} : Finset ℕ) := by
  decide +kernel

theorem parity_table : ∀ a : Fin 2,
    2 ≤ 2*((range 2).filter fun x => (x^2+x+a.val).Coprime 2).card → a.val = 1 := by
  decide

/- The wheel condition depends only on the product of the local survivor counts. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem wheel_factorization : ∀ a : Fin 105,
    ((range 105).filter fun x => (x^2+x+a.val).Coprime 105).card =
      ((range 3).filter fun x => (x^2+x+a.val%3).Coprime 3).card *
      ((range 5).filter fun x => (x^2+x+a.val%5).Coprime 5).card *
      ((range 7).filter fun x => (x^2+x+a.val%7).Coprime 7).card := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem wheel373 : 4537256214929832278320159810864229603125529382310666386381981807541745792186181037160896178046321340395764004807452678699031415026934730229082521540090 = primorial 373 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk0 : ∀ i : Fin 80,
    let m := i.val + 378
    2*((Icc 1 m).filter fun x => (x^2-x+m).Coprime 4537256214929832278320159810864229603125529382310666386381981807541745792186181037160896178046321340395764004807452678699031415026934730229082521540090).card ≤ m := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk1 : ∀ i : Fin 80,
    let m := i.val + 458
    2*((Icc 1 m).filter fun x => (x^2-x+m).Coprime 4537256214929832278320159810864229603125529382310666386381981807541745792186181037160896178046321340395764004807452678699031415026934730229082521540090).card ≤ m := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk2 : ∀ i : Fin 80,
    let m := i.val + 538
    2*((Icc 1 m).filter fun x => (x^2-x+m).Coprime 4537256214929832278320159810864229603125529382310666386381981807541745792186181037160896178046321340395764004807452678699031415026934730229082521540090).card ≤ m := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk3 : ∀ i : Fin 80,
    let m := i.val + 618
    2*((Icc 1 m).filter fun x => (x^2-x+m).Coprime 4537256214929832278320159810864229603125529382310666386381981807541745792186181037160896178046321340395764004807452678699031415026934730229082521540090).card ≤ m := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk4 : ∀ i : Fin 80,
    let m := i.val + 698
    2*((Icc 1 m).filter fun x => (x^2-x+m).Coprime 4537256214929832278320159810864229603125529382310666386381981807541745792186181037160896178046321340395764004807452678699031415026934730229082521540090).card ≤ m := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk5 : ∀ i : Fin 80,
    let m := i.val + 778
    2*((Icc 1 m).filter fun x => (x^2-x+m).Coprime 4537256214929832278320159810864229603125529382310666386381981807541745792186181037160896178046321340395764004807452678699031415026934730229082521540090).card ≤ m := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk6 : ∀ i : Fin 80,
    let m := i.val + 858
    2*((Icc 1 m).filter fun x => (x^2-x+m).Coprime 4537256214929832278320159810864229603125529382310666386381981807541745792186181037160896178046321340395764004807452678699031415026934730229082521540090).card ≤ m := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk7 : ∀ i : Fin 80,
    let m := i.val + 938
    2*((Icc 1 m).filter fun x => (x^2-x+m).Coprime 4537256214929832278320159810864229603125529382310666386381981807541745792186181037160896178046321340395764004807452678699031415026934730229082521540090).card ≤ m := by
  decide +kernel

private theorem all_chunks (b : Fin 8) (i : Fin 80) :
    let m := i.val + (378+80*b.val)
    2*((Icc 1 m).filter fun x => (x^2-x+m).Coprime 4537256214929832278320159810864229603125529382310666386381981807541745792186181037160896178046321340395764004807452678699031415026934730229082521540090).card ≤ m := by
  fin_cases b
  · exact chunk0 i
  · exact chunk1 i
  · exact chunk2 i
  · exact chunk3 i
  · exact chunk4 i
  · exact chunk5 i
  · exact chunk6 i
  · exact chunk7 i

theorem exclude_378_to_1000 (m : ℕ) (hlo : 378 ≤ m) (hhi : m ≤ 1000) :
    2*((Icc 1 m).filter fun x => (x^2-x+m).Prime).card ≤ m := by
  have hs : (Icc 1 m).filter (fun x => (x^2-x+m).Prime) ⊆
      (Icc 1 m).filter (fun x => (x^2-x+m).Coprime 4537256214929832278320159810864229603125529382310666386381981807541745792186181037160896178046321340395764004807452678699031415026934730229082521540090) := by
    intro x hx
    obtain ⟨hx,hp⟩ := mem_filter.mp hx
    rw [wheel373]
    exact mem_filter.mpr ⟨hx,hp.coprime_iff_not_dvd.mpr (fun h =>
      (not_le_of_gt (by omega : 373 < x^2-x+m)) (hp.dvd_primorial_iff.mp h))⟩
  let b : Fin 8 := ⟨(m-378)/80, by omega⟩
  let i : Fin 80 := ⟨(m-378)%80, Nat.mod_lt _ (by decide)⟩
  have h := all_chunks b i
  dsimp only [b, i] at h
  rw [show (m-378)%80+(378+80*((m-378)/80)) = m by omega] at h
  exact (Nat.mul_le_mul_left 2 (card_le_card hs)).trans h

/-- The finite range checked by an exact sieve-assisted census. -/
def H1 : Prop :=
  ∀ m : ℕ, 1000 < m → m ≤ 1000000 →
    2*((Icc 1 m).filter fun x => (x^2-x+m).Prime).card ≤ m

/-- The remaining odd composite parameters in the admitted wheel classes. -/
def H2 : Prop :=
  ∀ p k : ℕ, p.Prime → 5 ≤ p → p ≤ k → 1000000 < p*k →
    (p*k)%2 = 1 →
    (p*k)%105 ∈ ({2,4,11,14,16,17,20,23,26,29,31,32,34,37,38,41,44,46,47,52,53,
      56,59,62,65,67,71,74,76,77,80,83,86,89,92,94,95,97,101,104} : Finset ℕ) →
    (∀ W ∈ Icc 1 (p*k), 2*W^2 ≤ (p*k) →
      W ≤ 2*((range W).filter fun x => (x^2+x+(p*k)%W).Coprime W).card) →
    2*((Icc 1 (p*k)).filter fun x => (x^2-x+p*k).Prime).card ≤ p*k

theorem main : H1 → H2 → OMA.R_oeis_a356756_R1.H2 := by
  intro hFinite hLarge p k hp hp5 hpk hm hSieve
  by_cases hSmall : p*k ≤ 1000
  · exact exclude_378_to_1000 (p*k) (by omega) hSmall
  by_cases h : p*k ≤ 1000000
  · exact hFinite (p*k) (by omega) h
  have hgt : 1000000 < p*k := lt_of_not_ge h
  have hParity := parity_table ⟨(p*k)%2, Nat.mod_lt _ (by decide)⟩
    (hSieve 2 (mem_Icc.mpr ⟨by decide,by omega⟩) (by norm_num; omega))
  have hWheel := (wheel_table ⟨(p*k)%105,Nat.mod_lt _ (by decide)⟩).mp
    (hSieve 105 (mem_Icc.mpr ⟨by decide,by omega⟩) (by norm_num; omega))
  exact hLarge p k hp hp5 hpk hgt hParity hWheel hSieve

end OMA.R_oeis_a356756_R1_H2_R1
