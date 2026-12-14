import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1
import Mathlib

/-! Representatives 40 to 59 of the parent second-star quotient share the five prefix blocks,
including the 1088 first-star block. They differ only in the two second-star blocks through
41988 and 53256 and in the anchor block through 10305 and 17026. Group them by the two
second-star blocks: eight anchors, four anchors and eight anchors. Each hypothesis is
self-contained, so every child can be proved without the parent's private definitions.

Attribution: proof-lab (baelfur), Weight 16 order 10 work. The explicit catalogs are the values
of catalog (repCode r) for r = 40..59 in the parent reduction; main checks each one with
decide +kernel against the parent's own catalog and repCode. -/
namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H3_R1


/- Move an exclusion along an equality of catalogs. The conclusion is definitionally the parent's
Excluded k, so it unifies with the parent goal without naming the parent's private definitions. -/
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem transfer {k k' : Finset (Finset Nat)} (e : k = k')
    (h : let stars : Finset (Finset (Fin 16)) := {{0,1,2,3}, {4,5,6,7}, {4,8,9,10}, {5,8,11,12}, {0,6,11,13}, {1,7,9,14}, {2,10,13,15}, {3,12,14,15}}
      let V := stars ∪ (Finset.univ.powersetCard 2).filter fun r : Finset (Fin 16) => ∀ s ∈ stars, (r ∩ s).card ≤ 1
      ¬ ∃ (P : Finset (Fin 111)) (K : Fin 111 → Finset ↥V),
        (P.card = 95 ∧
        (Finset.univ.filter fun p => p ∈ P ∧ ((K p).filter fun v => v.val ∈ stars).card = 3).card = 2 ∧
        (∀ p ∈ P, (K p).card + ((K p).filter fun v => v.val ∈ stars).card = 8) ∧
        ∀ x y : ↥V, x ≠ y → (Disjoint x.val y.val ↔ ∃! p, p ∈ P ∧ x ∈ K p ∧ y ∈ K p) ∧
          (∀ p ∈ P, x ∈ K p → y ∈ K p → Disjoint x.val y.val)) ∧
        ∀ b ∈ k', ∃ p ∈ P, (K p).image (fun v : ↥V => ∑ i ∈ v.val, (2 : Nat)^i.val) = b) :
    let stars : Finset (Finset (Fin 16)) := {{0,1,2,3}, {4,5,6,7}, {4,8,9,10}, {5,8,11,12}, {0,6,11,13}, {1,7,9,14}, {2,10,13,15}, {3,12,14,15}}
    let V := stars ∪ (Finset.univ.powersetCard 2).filter fun r : Finset (Fin 16) => ∀ s ∈ stars, (r ∩ s).card ≤ 1
    ¬ ∃ (P : Finset (Fin 111)) (K : Fin 111 → Finset ↥V),
      (P.card = 95 ∧
      (Finset.univ.filter fun p => p ∈ P ∧ ((K p).filter fun v => v.val ∈ stars).card = 3).card = 2 ∧
      (∀ p ∈ P, (K p).card + ((K p).filter fun v => v.val ∈ stars).card = 8) ∧
      ∀ x y : ↥V, x ≠ y → (Disjoint x.val y.val ↔ ∃! p, p ∈ P ∧ x ∈ K p ∧ y ∈ K p) ∧
        (∀ p ∈ P, x ∈ K p → y ∈ K p → Disjoint x.val y.val)) ∧
      ∀ b ∈ k, ∃ p ∈ P, (K p).image (fun v : ↥V => ∑ i ∈ v.val, (2 : Nat)^i.val) = b := by
  subst e
  exact h

/-- Second-star blocks 520/2050 and 260/1025/2560: representatives 40 to 47. -/
def H1 : Prop :=
  let stars : Finset (Finset (Fin 16)) := {{0,1,2,3}, {4,5,6,7}, {4,8,9,10}, {5,8,11,12}, {0,6,11,13}, {1,7,9,14}, {2,10,13,15}, {3,12,14,15}}
  let V := stars ∪ (Finset.univ.powersetCard 2).filter fun r : Finset (Fin 16) => ∀ s ∈ stars, (r ∩ s).card ≤ 1
  let seed : Finset (Finset Nat) := {{34,132,1808,10305,53256}, {17,72,6432,17026,41988}, {15,240,5120,8704,18432,33024},
    {15,1808,4224,8224,16448,34816}, {15,1088,6432,8320,16400,33280}, {240,520,2050,4097,16640,41988}, {240,260,1025,2560,8194,53256}}
  ∀ last ∈ ({{20,264,5120,10305,17026,32800}, {36,264,5120,10305,17026,32784}, {36,1032,4112,10305,17026,33024},
      {24,260,5120,10305,17026,32800}, {40,260,5120,10305,17026,32784}, {260,1032,4112,10305,17026,32800},
      {24,1056,4100,10305,17026,33024}, {264,1056,4100,10305,17026,32784}} : Finset (Finset Nat)),
  ¬ ∃ (P : Finset (Fin 111)) (K : Fin 111 → Finset ↥V),
    (P.card = 95 ∧
    (Finset.univ.filter fun p => p ∈ P ∧ ((K p).filter fun v => v.val ∈ stars).card = 3).card = 2 ∧
    (∀ p ∈ P, (K p).card + ((K p).filter fun v => v.val ∈ stars).card = 8) ∧
    ∀ x y : ↥V, x ≠ y → (Disjoint x.val y.val ↔ ∃! p, p ∈ P ∧ x ∈ K p ∧ y ∈ K p) ∧
      (∀ p ∈ P, x ∈ K p → y ∈ K p → Disjoint x.val y.val)) ∧
    ∀ b ∈ insert last seed, ∃ p ∈ P, (K p).image (fun v : ↥V => ∑ i ∈ v.val, (2 : Nat)^i.val) = b

/-- Second-star blocks 258/2056/4608 and 257/516/3072: representatives 48 to 51. -/
def H2 : Prop :=
  let stars : Finset (Finset (Fin 16)) := {{0,1,2,3}, {4,5,6,7}, {4,8,9,10}, {5,8,11,12}, {0,6,11,13}, {1,7,9,14}, {2,10,13,15}, {3,12,14,15}}
  let V := stars ∪ (Finset.univ.powersetCard 2).filter fun r : Finset (Fin 16) => ∀ s ∈ stars, (r ∩ s).card ≤ 1
  let seed : Finset (Finset Nat) := {{34,132,1808,10305,53256}, {17,72,6432,17026,41988}, {15,240,5120,8704,18432,33024},
    {15,1808,4224,8224,16448,34816}, {15,1088,6432,8320,16400,33280}, {240,258,2056,4608,16385,41988}, {240,257,516,3072,8194,53256}}
  ∀ last ∈ ({{20,264,5120,10305,17026,32800}, {36,264,5120,10305,17026,32784}, {36,1032,4112,10305,17026,33024},
      {260,1032,4112,10305,17026,32800}} : Finset (Finset Nat)),
  ¬ ∃ (P : Finset (Fin 111)) (K : Fin 111 → Finset ↥V),
    (P.card = 95 ∧
    (Finset.univ.filter fun p => p ∈ P ∧ ((K p).filter fun v => v.val ∈ stars).card = 3).card = 2 ∧
    (∀ p ∈ P, (K p).card + ((K p).filter fun v => v.val ∈ stars).card = 8) ∧
    ∀ x y : ↥V, x ≠ y → (Disjoint x.val y.val ↔ ∃! p, p ∈ P ∧ x ∈ K p ∧ y ∈ K p) ∧
      (∀ p ∈ P, x ∈ K p → y ∈ K p → Disjoint x.val y.val)) ∧
    ∀ b ∈ insert last seed, ∃ p ∈ P, (K p).image (fun v : ↥V => ∑ i ∈ v.val, (2 : Nat)^i.val) = b

/-- Second-star blocks 258/2056/4608 and 260/513/3072: representatives 52 to 59. -/
def H3 : Prop :=
  let stars : Finset (Finset (Fin 16)) := {{0,1,2,3}, {4,5,6,7}, {4,8,9,10}, {5,8,11,12}, {0,6,11,13}, {1,7,9,14}, {2,10,13,15}, {3,12,14,15}}
  let V := stars ∪ (Finset.univ.powersetCard 2).filter fun r : Finset (Fin 16) => ∀ s ∈ stars, (r ∩ s).card ≤ 1
  let seed : Finset (Finset Nat) := {{34,132,1808,10305,53256}, {17,72,6432,17026,41988}, {15,240,5120,8704,18432,33024},
    {15,1808,4224,8224,16448,34816}, {15,1088,6432,8320,16400,33280}, {240,258,2056,4608,16385,41988}, {240,260,513,3072,8194,53256}}
  ∀ last ∈ ({{20,264,5120,10305,17026,32800}, {36,264,5120,10305,17026,32784}, {36,1032,4112,10305,17026,33024},
      {24,260,5120,10305,17026,32800}, {40,260,5120,10305,17026,32784}, {260,1032,4112,10305,17026,32800},
      {24,1056,4100,10305,17026,33024}, {264,1056,4100,10305,17026,32784}} : Finset (Finset Nat)),
  ¬ ∃ (P : Finset (Fin 111)) (K : Fin 111 → Finset ↥V),
    (P.card = 95 ∧
    (Finset.univ.filter fun p => p ∈ P ∧ ((K p).filter fun v => v.val ∈ stars).card = 3).card = 2 ∧
    (∀ p ∈ P, (K p).card + ((K p).filter fun v => v.val ∈ stars).card = 8) ∧
    ∀ x y : ↥V, x ≠ y → (Disjoint x.val y.val ↔ ∃! p, p ∈ P ∧ x ∈ K p ∧ y ∈ K p) ∧
      (∀ p ∈ P, x ∈ K p → y ∈ K p → Disjoint x.val y.val)) ∧
    ∀ b ∈ insert last seed, ∃ p ∈ P, (K p).image (fun v : ↥V => ∑ i ∈ v.val, (2 : Nat)^i.val) = b

section
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1.H3 := by
  intro h1 h2 h3 r hr
  fin_cases r
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exact transfer (by decide +kernel) (h1 {20,264,5120,10305,17026,32800} (by decide +kernel))
  · exact transfer (by decide +kernel) (h1 {36,264,5120,10305,17026,32784} (by decide +kernel))
  · exact transfer (by decide +kernel) (h1 {36,1032,4112,10305,17026,33024} (by decide +kernel))
  · exact transfer (by decide +kernel) (h1 {24,260,5120,10305,17026,32800} (by decide +kernel))
  · exact transfer (by decide +kernel) (h1 {40,260,5120,10305,17026,32784} (by decide +kernel))
  · exact transfer (by decide +kernel) (h1 {260,1032,4112,10305,17026,32800} (by decide +kernel))
  · exact transfer (by decide +kernel) (h1 {24,1056,4100,10305,17026,33024} (by decide +kernel))
  · exact transfer (by decide +kernel) (h1 {264,1056,4100,10305,17026,32784} (by decide +kernel))
  · exact transfer (by decide +kernel) (h2 {20,264,5120,10305,17026,32800} (by decide +kernel))
  · exact transfer (by decide +kernel) (h2 {36,264,5120,10305,17026,32784} (by decide +kernel))
  · exact transfer (by decide +kernel) (h2 {36,1032,4112,10305,17026,33024} (by decide +kernel))
  · exact transfer (by decide +kernel) (h2 {260,1032,4112,10305,17026,32800} (by decide +kernel))
  · exact transfer (by decide +kernel) (h3 {20,264,5120,10305,17026,32800} (by decide +kernel))
  · exact transfer (by decide +kernel) (h3 {36,264,5120,10305,17026,32784} (by decide +kernel))
  · exact transfer (by decide +kernel) (h3 {36,1032,4112,10305,17026,33024} (by decide +kernel))
  · exact transfer (by decide +kernel) (h3 {24,260,5120,10305,17026,32800} (by decide +kernel))
  · exact transfer (by decide +kernel) (h3 {40,260,5120,10305,17026,32784} (by decide +kernel))
  · exact transfer (by decide +kernel) (h3 {260,1032,4112,10305,17026,32800} (by decide +kernel))
  · exact transfer (by decide +kernel) (h3 {24,1056,4100,10305,17026,33024} (by decide +kernel))
  · exact transfer (by decide +kernel) (h3 {264,1056,4100,10305,17026,32784} (by decide +kernel))
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel

end
end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H3_R1
