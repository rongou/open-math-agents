import OMAStatements.S_oeis_a372032

/-!
# Dyadic translates in the greedy XOR sequence

The first step is the dyadic occurrence result from team note 664929 by
RoaringRagnar. The second is a finite bound on the exceptional partners of
a missing value. Together they force almost all dyadic translates of any
missing value to occur. The third step asks for the converse passage from
those distant blocks back to their fixed offset.
-/

namespace OMA.R_oeis_a372032_R1

open OMA.S_oeis_a372032

/-- Every power of two is a term. -/
def H1 : Prop := ∀ e : ℕ, ∃ n : ℕ, a (n + 1) = 2 ^ e

/-- For a missing positive offset, at most m-2 occurring values fail to
have an occurring XOR partner. -/
def H2 : Prop := ∀ m : ℕ, 0 < m → m ∉ Set.range (fun n : ℕ ↦ a (n + 1)) →
  ∃ exceptions : Finset ℕ, exceptions.card ≤ m - 2 ∧
    ∀ x ∈ Set.range (fun n : ℕ ↦ a (n + 1)), x ∉ exceptions →
      m ^^^ x ∈ Set.range (fun n : ℕ ↦ a (n + 1))

/-- If every sufficiently distant dyadic block contains the same offset m,
then m itself occurs. -/
def H3 : Prop := ∀ m : ℕ, 0 < m →
  (∃ b : ℕ, ∀ e ≥ b, 2 ^ e + m ∈ Set.range (fun n : ℕ ↦ a (n + 1))) →
  m ∈ Set.range (fun n : ℕ ↦ a (n + 1))

theorem greedy_fresh (L : List ℕ) (n : ℕ) (ht : 0 < L.getD (n - 1) 0) :
    let x := choose L n
    let y := op x (L.getD (n - 1) 0)
    0 < x ∧ x ∉ L ∧ 0 < y ∧ y ∉ L ∧ y ≠ x := by
  let t := L.getD (n - 1) 0
  let P := fun x : ℕ ↦ 0 < x ∧ x ∉ L ∧ 0 < x ^^^ t ∧ (x ^^^ t) ∉ L ∧ x ^^^ t ≠ x
  let used := insert 0 L.toFinset
  let forbidden := used ∪ used.image (fun x ↦ x ^^^ t)
  obtain ⟨m, hm⟩ := forbidden.finite_toSet.exists_notMem
  have h₁ : m ∉ used := fun h ↦ hm (Finset.mem_union_left _ h)
  have h₂ : m ^^^ t ∉ used := fun h ↦ hm (Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨m ^^^ t, h, by simp⟩))
  simp only [used, Finset.mem_insert, List.mem_toFinset, not_or] at h₁ h₂
  have hchange : m ^^^ t ≠ m := by
    intro he
    have hzero : t = 0 := calc
      t = m ^^^ (m ^^^ t) := by simp
      _ = m ^^^ m := by rw [he]
      _ = 0 := Nat.xor_self _
    exact ht.ne' hzero
  change P (sInf {x | P x})
  exact Nat.sInf_mem (s := {x | P x})
    ⟨m, Nat.pos_of_ne_zero h₁.1, h₁.2, Nat.pos_of_ne_zero h₂.1, h₂.2, hchange⟩

theorem prefix_facts (k : ℕ) :
    (terms k).length = 2 * k + 1 ∧ (terms k).Nodup ∧ ∀ x ∈ terms k, 0 < x := by
  induction k with
  | zero => simp [terms]
  | succ k ih =>
    let L := terms k
    let x := choose L (k + 1)
    let y := op x (L.getD k 0)
    have hi : k < L.length := by change k < (terms k).length; rw [ih.1]; omega
    have hp : L.getD k 0 ∈ L := by
      rw [List.getD_eq_getElem _ 0 hi]
      exact List.getElem_mem hi
    have hg := greedy_fresh L (k + 1) (by simpa using ih.2.2 _ hp)
    change 0 < x ∧ x ∉ L ∧ 0 < y ∧ y ∉ L ∧ y ≠ x at hg
    have step : terms (k + 1) = L ++ [x, y] := rfl
    rw [step]
    refine ⟨by simp [L, ih.1]; omega, ?_, ?_⟩
    · apply List.nodup_append.mpr
      refine ⟨ih.2.1, by simp [Ne.symm hg.2.2.2.2], ?_⟩
      intro z hz w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact fun h ↦ hg.2.1 (h ▸ hz)
      · obtain rfl := List.mem_singleton.mp hw
        exact fun h ↦ hg.2.2.2.1 (h ▸ hz)
    · intro z hz
      rw [List.mem_append, List.mem_cons, List.mem_singleton] at hz
      rcases hz with hz | rfl | rfl
      · exact ih.2.2 _ hz
      · exact hg.1
      · exact hg.2.2.1

theorem same_entry {k j i : ℕ} (h : k ≤ j) (hi : i < (terms k).length) :
    (terms j).getD i 0 = (terms k).getD i 0 := by
  induction j, h using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    change ((terms j) ++ _).getD i 0 = (terms k).getD i 0
    rw [List.getD_append, ih]
    rw [(prefix_facts k).1] at hi
    rw [(prefix_facts j).1]
    omega

theorem positive_injective :
    Set.MapsTo a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} ∧ Set.InjOn a {n : ℕ | 1 ≤ n} := by
  have index_valid {n : ℕ} (hn : 1 ≤ n) : n - 1 < (terms n).length := by
    rw [(prefix_facts n).1]
    omega
  constructor
  · intro n hn
    change 1 ≤ n at hn
    change 0 < (terms n).getD (n - 1) 0
    apply (prefix_facts n).2.2
    rw [List.getD_eq_getElem _ 0 (index_valid hn)]
    exact List.getElem_mem _
  · intro i hi j hj he
    change 1 ≤ i at hi
    change 1 ≤ j at hj
    let K := max i j
    have hiK : i ≤ K := le_max_left _ _
    have hjK : j ≤ K := le_max_right _ _
    have hi' : i - 1 < (terms K).length := by rw [(prefix_facts K).1]; omega
    have hj' : j - 1 < (terms K).length := by rw [(prefix_facts K).1]; omega
    change (terms i).getD (i - 1) 0 = (terms j).getD (j - 1) 0 at he
    rw [← same_entry hiK (index_valid hi), ← same_entry hjK (index_valid hj),
      List.getD_eq_getElem _ 0 hi', List.getD_eq_getElem _ 0 hj'] at he
    have he' := (List.Nodup.getElem_inj_iff (prefix_facts K).2.1).mp he
    omega

theorem xor_power_is_add {m e : ℕ} (h : m < 2 ^ e) : m ^^^ 2 ^ e = 2 ^ e + m := by
  have hp : 0 < 2 ^ e := by positivity
  have hq : (m ^^^ 2 ^ e) / 2 ^ e = 1 := by
    rw [Nat.xor_div_two_pow, Nat.div_eq_of_lt h, Nat.div_self hp, Nat.zero_xor]
  have hr : (m ^^^ 2 ^ e) % 2 ^ e = m := by
    rw [Nat.xor_mod_two_pow, Nat.mod_eq_of_lt h, Nat.mod_self, Nat.xor_zero]
  have hd := Nat.mod_add_div (m ^^^ 2 ^ e) (2 ^ e)
  rw [hq, hr, Nat.mul_one, Nat.add_comm] at hd
  exact hd.symm

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a372032.main := by
  intro powers partners descend
  refine ⟨positive_injective.1, positive_injective.2, ?_⟩
  intro m hm
  change 0 < m at hm
  suffices hr : m ∈ Set.range (fun n : ℕ ↦ a (n + 1)) by
    obtain ⟨n, hn⟩ := hr
    exact ⟨n + 1, by simp, hn⟩
  by_contra missing
  apply missing
  apply descend m hm
  obtain ⟨E, _, he⟩ := partners m hm missing
  refine ⟨max m (E.sup id), ?_⟩
  intro e hB
  have hp : e < 2 ^ e := Nat.lt_two_pow_self
  have hme : m < 2 ^ e := ((le_max_left _ _).trans hB).trans_lt hp
  have hEe : E.sup id < 2 ^ e := ((le_max_right _ _).trans hB).trans_lt hp
  have hn : 2 ^ e ∉ E := fun hv ↦ hEe.not_ge (Finset.le_sup (f := id) hv)
  exact xor_power_is_add hme ▸ he _ (powers e) hn

end OMA.R_oeis_a372032_R1
