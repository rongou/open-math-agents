import OMAReductions.R_Erdos396_erdos_396_R4_H2_R3_H2_R3_H1_R1

-- SPDX-License-Identifier: Apache-2.0
-- Credit: @Zamirk, assisted by OpenAI Codex (GPT-6).
-- Statement from @bennybuoy's reduction, PR #98962.
-- The proof encodes each q^2 * k as N / q + k and decodes by integer division.

namespace SquareSlots
open Finset

/-- Recover both the square base and its positive cofactor from one slot. -/
def decode (N u : ℕ) : ℕ :=
  (N / u + 1)^2 * (u - N / (N / u + 1))

/-- The slot u lies strictly above sqrt N and determines q by N / u + 1.
The intervals belonging to different bases are therefore disjoint. -/
lemma pack {N K q k : ℕ} (hK : 0 < K) (hq : K < q) (hk : 0 < k)
    (hN : q^2 * k ≤ N) :
    ∃ u ∈ Ioc N.sqrt ((N-1)/K), decode N u = q^2 * k := by
  let u := N / q + k
  have pos : 0 < q := by omega
  have hdiv : q*k ≤ N/q := by
    apply (Nat.le_div_iff_mul_le pos).mpr
    rwa [show q*k*q = q^2*k by ring]
  have low : q < u := by
    have := Nat.le_mul_of_pos_right q hk
    unfold u
    omega
  have hi : N < q*u :=
    (Nat.lt_mul_div_succ N pos).trans_le (Nat.mul_le_mul_left q (by unfold u; omega))
  have hn : 0 < N := lt_of_lt_of_le (by positivity) hN
  have small : (q-1)*u < N := by
    have eq : q*u = q*(N/q) + q*k := by rw [show u = N/q+k from rfl, mul_add]
    have := Nat.mul_div_le N q
    rw [Nat.sub_mul, one_mul]
    unfold u at *
    omega
  have upper : u ≤ (N-1)/K := by
    apply (Nat.le_div_iff_mul_le hK).mpr
    rw [mul_comm]
    exact (Nat.mul_le_mul_right u (show K ≤ q-1 by omega)).trans (by omega)
  have get : N / u + 1 = q := by
    have eq := Nat.div_eq_of_lt_le small.le (by rwa [Nat.sub_add_cancel pos])
    omega
  refine ⟨u,mem_Ioc.mpr ⟨Nat.sqrt_lt.mpr (hi.trans_le (Nat.mul_le_mul_right u low.le)),upper⟩,?_⟩
  rw [decode, get, show u = N/q + k from rfl, Nat.add_sub_cancel_left]

/-- At most one shift per slot and offset, with all integer bases allowed. -/
lemma cover (N L K : ℕ) (hK : 0 < K) :
    ∃ E : Finset ℕ, E.card ≤ ((N-1)/K - N.sqrt)*L ∧
      ∀ a j q : ℕ, a+j+1 ≤ N → j < L → K < q → q^2 ∣ a+j+1 → a ∈ E := by
  let f := fun z : ℕ × ℕ => decode N z.1 - (z.2+1)
  let slots := Ioc N.sqrt ((N-1)/K) ×ˢ range L
  refine ⟨slots.image f, card_image_le.trans ?_, ?_⟩
  · simp [slots, card_product]
  intro a j q ha hj hq hd
  obtain ⟨k,he⟩ := hd
  have hk : 0 < k := by by_contra! h; simp [show k=0 by omega] at he
  obtain ⟨u,hu,hu'⟩ := pack hK hq hk (he ▸ ha : q^2*k ≤ N)
  refine mem_image.mpr ⟨(u,j), mem_product.mpr ⟨hu,mem_range.mpr hj⟩,?_⟩
  change decode N u - (j+1) = a
  omega

end SquareSlots

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R3_H2_R3_H1_R1.H2 := by
  intro L D
  let K := max 1 (L*D)
  have hK : 0 < K := by unfold K; omega
  refine ⟨K, ?_⟩
  intro N
  obtain ⟨E,hE,hit⟩ := SquareSlots.cover N L K hK
  refine ⟨E,?_,fun a j q ha hj => hit a j q (by omega) hj⟩
  calc
    D * E.card ≤ D * (((N-1)/K - N.sqrt)*L) := Nat.mul_le_mul_left D hE
    _ = ((N-1)/K - N.sqrt)*(L*D) := by ring
    _ ≤ ((N-1)/K)*K := Nat.mul_le_mul (Nat.sub_le _ _) (le_max_right _ _)
    _ ≤ N := (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
