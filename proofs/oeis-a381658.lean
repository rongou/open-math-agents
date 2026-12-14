import OMAStatements.S_oeis_a381658

namespace OMA.S_oeis_a381658

-- The two triples in the initial block have the same common difference.
private def k1 (n : ℕ) : ℕ := if n ≤ 4 then 1 else n

private theorem k2 : Good k1 := by
  have step (n k : ℕ) (hk : 0 < k)
      (h₁ : k1 n = k1 (n + k))
      (h₂ : k1 (n + k) = k1 (n + 2 * k)) (hn : 1 ≤ n) : k = 1 := by
    have h := h₁.trans h₂
    unfold k1 at h
    by_cases ht : n + 2 * k ≤ 4
    · omega
    · rw [if_neg ht] at h
      split at h <;> omega
  refine ⟨fun n hn => ?_, ?_⟩
  · unfold k1
    split <;> omega
  · intro n m k l hn hm hk hl h₁ h₂ h₃ h₄ _
    rw [step n k hk h₁ h₂ hn, step m l hl h₃ h₄ hm]

private def k3 (b : ℕ → ℕ) (n t : ℕ) : Prop :=
  ∃ c : ℕ → ℕ, Good c ∧ (∀ i, i < n → c i = b i) ∧ c n = t

private theorem k4 (b : {b : ℕ → ℕ // Good b}) (n : ℕ) :
    ∃ t, k3 b.val n t :=
  ⟨b.val n, b.val, b.property, fun _ _ => rfl, rfl⟩

open scoped Classical in
private noncomputable def k5 (b : {b : ℕ → ℕ // Good b}) (n : ℕ) :
    {b : ℕ → ℕ // Good b} :=
  let h := Nat.find_spec (k4 b n)
  ⟨Classical.choose h, (Classical.choose_spec h).1⟩

open scoped Classical in
private theorem k6 (b : {b : ℕ → ℕ // Good b}) (n : ℕ) :
    (∀ i, i < n → (k5 b n).val i = b.val i) ∧
      ∀ t, k3 b.val n t → (k5 b n).val n ≤ t := by
  have h := Classical.choose_spec (Nat.find_spec (k4 b n))
  exact ⟨h.2.1, fun t ht => h.2.2.trans_le (Nat.find_min' (k4 b n) ht)⟩

-- Each stage minimizes one more coordinate among globally valid extensions.
private noncomputable def k7 : ℕ → {b : ℕ → ℕ // Good b}
  | 0 => ⟨k1, k2⟩
  | n + 1 => k5 (k7 n) (n + 1)

private noncomputable def k8 (n : ℕ) : ℕ := (k7 n).val n

private theorem k9 (i n : ℕ) (h : i ≤ n) : (k7 n).val i = k8 i := by
  induction n with
  | zero =>
    obtain rfl : i = 0 := by omega
    rfl
  | succ n ih =>
    rcases eq_or_lt_of_le h with rfl | hi
    · rfl
    · exact ((k6 (k7 n) (n + 1)).1 i hi).trans (ih (by omega))

-- Every potential violation would already occur in a sufficiently long prefix.
private theorem k10 : Good k8 := by
  refine ⟨fun n hn => (k7 n).property.1 n hn, ?_⟩
  intro n m k l hn hm hk hl h₁ h₂ h₃ h₄ he
  let N := n + 2 * k + (m + 2 * l)
  have hs (i : ℕ) (hi : i ≤ N) := k9 i N hi
  exact (k7 N).property.2 n m k l hn hm hk hl
    (by rw [hs n (by dsimp [N]; omega), hs (n + k) (by dsimp [N]; omega)]; exact h₁)
    (by rw [hs (n + k) (by dsimp [N]; omega), hs (n + 2*k) (by dsimp [N]; omega)]; exact h₂)
    (by rw [hs m (by dsimp [N]; omega), hs (m + l) (by dsimp [N]; omega)]; exact h₃)
    (by rw [hs (m + l) (by dsimp [N]; omega), hs (m + 2*l) (by dsimp [N]; omega)]; exact h₄)
    (by rw [hs n (by dsimp [N]; omega), hs m (by dsimp [N]; omega)]; exact he)

private theorem k11 : LexEarliest k8 := by
  refine ⟨k10, ?_⟩
  intro b hb n hn hp
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  let c (i : ℕ) := if i = 0 then (k7 j).val 0 else b i
  have hc (i : ℕ) (hi : 1 ≤ i) : c i = b i := if_neg (by omega)
  have hgood : Good c := by
    refine ⟨fun i hi => (hc i hi).symm ▸ hb.1 i hi, ?_⟩
    intro x y k l hx hy hk hl h₁ h₂ h₃ h₄ he
    rw [hc x hx, hc (x+k) (by omega)] at h₁
    rw [hc (x+k) (by omega), hc (x+2*k) (by omega)] at h₂
    rw [hc y hy, hc (y+l) (by omega)] at h₃
    rw [hc (y+l) (by omega), hc (y+2*l) (by omega)] at h₄
    rw [hc x hx, hc y hy] at he
    exact hb.2 x y k l hx hy hk hl h₁ h₂ h₃ h₄ he
  exact (k6 (k7 j) (j + 1)).2 (b (j + 1))
    ⟨c, hgood, fun i hi => by
      by_cases h : i = 0
      · simp [c, h]
      · rw [hc i (by omega), hp i (by omega) hi, k9 i j (by omega)],
      hc _ (by omega)⟩

private theorem k12 (n : ℕ) (hn : 1 ≤ n) (h4 : n ≤ 4) :
    k8 n = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have h := k11.2 k1 k2 n hn (fun i hi hin => by
      have h := ih i hin hi (by omega)
      simpa [k1, show i ≤ 4 by omega] using h.symm)
    have hp := k10.1 n hn
    simp [k1, h4] at h
    omega

private def k13 (n : ℕ) (prev : ∀ i, i < n → Prop) : Prop :=
  1 ≤ n ∧ (n ≤ 3 ∨ ¬ ∃ (x y : ℕ) (hx : x < n) (hy : y < n),
    prev x hx ∧ prev y hy ∧ x < y ∧ x + n = 2 * y)

private def k14 : Set ℕ := Nat.lt_wfRel.wf.fix k13

private theorem k15 : IsA092482 k14 := by
  intro n
  change Nat.lt_wfRel.wf.fix k13 n ↔ _
  rw [WellFounded.fix_eq]
  change k13 n (fun i _ => i ∈ k14) ↔ _
  unfold k13
  constructor
  · rintro ⟨hn, hsmall | h⟩
    · exact ⟨hn, Or.inl hsmall⟩
    · exact ⟨hn, Or.inr (by
        rintro ⟨x, y, hx, hy, hxy, hyn, he⟩
        exact h ⟨x, y, hxy.trans hyn, hyn, hx, hy, hxy, he⟩)⟩
  · rintro ⟨hn, hsmall | h⟩
    · exact ⟨hn, Or.inl hsmall⟩
    · exact ⟨hn, Or.inr (by
        rintro ⟨x, y, _, hyn, hx, hy, hxy, he⟩
        exact h ⟨x, y, hx, hy, hxy, hyn, he⟩)⟩

end OMA.S_oeis_a381658

open OMA.S_oeis_a381658 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a381658.main) := by
  intro h
  have hm := (h k8 k14 k11 k15 4 (by decide)).mp
    (k12 4 (by decide) (by decide))
  have h₂ : 2 ∈ k14 := (k15 2).mpr ⟨by decide, Or.inl (by decide)⟩
  have h₃ : 3 ∈ k14 := (k15 3).mpr ⟨by decide, Or.inl (by decide)⟩
  rcases ((k15 4).mp hm).2 with hsmall | hno
  · omega
  · exact hno ⟨2, 3, h₂, h₃, by decide, by decide, by decide⟩
