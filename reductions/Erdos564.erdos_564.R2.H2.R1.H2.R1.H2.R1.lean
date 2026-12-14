import OMAReductions.R_Erdos564_erdos_564_R2_H2_R1_H2_R1

-- Credit: @gearashi
namespace OMA.R_Erdos564_erdos_564_R2_H2_R1_H2_R1_H2_R1

/-- A three-colouring at each double-exponential size, with every monochromatic set small. -/
def H1 : Prop :=
  ∃ a i : ℕ, 1 ≤ a ∧ ∀ s : ℕ, i ≤ s →
    ∃ f : Finset (Fin (2 ^ (2 ^ s))) → Fin 3,
      ∀ S : Finset (Fin (2 ^ (2 ^ s))), ∀ c : Fin 3,
        (∀ e : Finset (Fin (2 ^ (2 ^ s))), e ⊆ S → e.card = 3 → f e = c) →
          S.card ≤ a * s

/-- A double-exponential upper bound for the four-colour triple Ramsey number. -/
def H2 : Prop :=
  ∃ b j : ℕ, 1 ≤ b ∧ ∀ l : ℕ, j ≤ l →
    ∀ f : Finset (Fin (2 ^ (2 ^ (b * l)))) → Fin 4,
      ∃ S : Finset (Fin (2 ^ (2 ^ (b * l)))), l ≤ S.card ∧
        ∃ c : Fin 4, ∀ e : Finset (Fin (2 ^ (2 ^ (b * l)))),
          e ⊆ S → e.card = 3 → f e = c

private theorem lift_clique {u v q : ℕ} (huv : u ≤ v) (size : ℕ → Prop)
    (h : ∀ f : Finset (Fin u) → Fin q,
      ∃ S : Finset (Fin u), size S.card ∧ ∃ c : Fin q,
        ∀ e : Finset (Fin u), e ⊆ S → e.card = 3 → f e = c) :
    ∀ f : Finset (Fin v) → Fin q,
      ∃ S : Finset (Fin v), size S.card ∧ ∃ c : Fin q,
        ∀ e : Finset (Fin v), e ⊆ S → e.card = 3 → f e = c := by
  intro f
  let emb := Fin.castLEEmb huv
  obtain ⟨S, hs, c, hc⟩ := h (fun e => f (e.map emb))
  refine ⟨S.map emb, by simpa using hs, c, ?_⟩
  intro e he hcard
  obtain ⟨t, ht, rfl⟩ := Finset.subset_map_iff.mp he
  exact hc t ht (by simpa using hcard)

theorem main : H1 → H2 → OMA.R_Erdos564_erdos_564_R2_H2_R1_H2_R1.H2 := by
  rintro ⟨a, i, ha, lower⟩ ⟨b, j, hb, upper⟩
  let d := a * b + 1
  have hd : 0 < d := Nat.zero_lt_succ _
  refine ⟨2 * d, d * (i + j + 1), by omega, ?_⟩
  intro k hk m hthree
  let l := k / d
  have large : i + j + 1 ≤ l := (Nat.le_div_iff_mul_le hd).mpr (by
    simpa only [Nat.mul_comm] using hk)
  have hl : 1 ≤ l := by omega
  have hbl : l ≤ b * l := by simpa using Nat.mul_le_mul_right l hb
  have tiny : a * (b * l) < k := calc
    a * (b * l) < d * l := by
      dsimp only [d]
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      omega
    _ ≤ k := by simpa [l, Nat.mul_comm] using Nat.div_mul_le_self k d
  have mulBound : k < (l + 1) * d :=
    (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self l)
  have linear : k ≤ 2 * d * l := calc
    k ≤ (l + 1) * d := mulBound.le
    _ ≤ (l + l) * d := Nat.mul_le_mul_right d (by omega)
    _ = 2 * d * l := by ring
  let N := 2 ^ (2 ^ (b * l))
  have many : N ≤ m := by
    by_contra! h
    obtain ⟨f, hf⟩ := lower (b * l) (by omega)
    obtain ⟨S, hs, c, hc⟩ := lift_clique h.le (fun z => z = k) hthree f
    have bound := hf S c hc
    omega
  exact ⟨l, linear, lift_clique many (fun z => l ≤ z) (upper l (by omega))⟩

end OMA.R_Erdos564_erdos_564_R2_H2_R1_H2_R1_H2_R1

