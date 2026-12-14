import OMAStatements.S_mo_444961
import Mathlib
-- Credit: @pankajarm

namespace OMA.X190w1B

open OMA.S_mo_444961

def bset (L : List ℕ) (K : ℕ) : ℕ := L.foldr (fun a acc => acc ||| 2 ^ a) (2 ^ K)

theorem testBit_bset (L : List ℕ) (K j : ℕ) :
    Nat.testBit (bset L K) j = true ↔ j ∈ L ∨ j = K := by
  induction L with
  | nil => simp [bset, Nat.testBit_two_pow, eq_comm]
  | cons a L ih =>
    have : bset (a :: L) K = bset L K ||| 2 ^ a := rfl
    rw [this, Nat.testBit_lor, Bool.or_eq_true, ih, Nat.testBit_two_pow]
    simp only [decide_eq_true_eq, List.mem_cons]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
      · exact Or.inl (Or.inl h.symm)
    · rintro ((h | h) | h)
      · exact Or.inr h.symm
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)

theorem bset_gt (L : List ℕ) (K : ℕ) : K < bset L K := by
  have h : Nat.testBit (bset L K) K = true := (testBit_bset L K K).2 (Or.inr rfl)
  exact lt_of_lt_of_le Nat.lt_two_pow_self (Nat.ge_two_pow_of_testBit h)

theorem edge_iff_of_lt (u v : ℕ) (h : u < v) : radoEdge u v ↔ Nat.testBit v u = true := by
  unfold radoEdge
  constructor
  · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
    · exact h2
    · omega
  · intro h2; exact Or.inl ⟨h, h2⟩

theorem symm' (u v : ℕ) : radoEdge u v ↔ radoEdge v u := by
  unfold radoEdge; tauto

theorem ext' (A B : List Nat) (hAB : ∀ a ∈ A, a ∉ B) :
    ∃ x : Nat, (∀ a ∈ A, radoEdge x a) ∧ (∀ b ∈ B, ¬ radoEdge x b) := by
  let K := (A ++ B).sum + 1
  have hK : ∀ y ∈ A ++ B, y < K := fun y hy => Nat.lt_succ_of_le (List.le_sum_of_mem hy)
  refine ⟨bset A K, ?_, ?_⟩
  · intro a ha
    have hlt : a < bset A K := lt_trans (hK a (List.mem_append_left _ ha)) (bset_gt A K)
    rw [symm', edge_iff_of_lt _ _ hlt, testBit_bset]
    exact Or.inl ha
  · intro b hb
    have hlt : b < bset A K := lt_trans (hK b (List.mem_append_right _ hb)) (bset_gt A K)
    rw [symm', edge_iff_of_lt _ _ hlt, testBit_bset]
    rintro (h | h)
    · exact hAB b h hb
    · have := hK b (List.mem_append_right _ hb); omega

theorem ip (n : Nat) : ∃ a : Fin n → Nat, ∀ S : Fin n → Bool, ∃ b : Nat,
      ∀ i : Fin n, radoEdge (a i) b ↔ S i = true := by
  refine ⟨fun i => i.val, fun S => ?_⟩
  refine ⟨bset (((List.finRange n).filter (fun i => S i)).map Fin.val) n, fun i => ?_⟩
  have hlt : i.val < bset (((List.finRange n).filter (fun i => S i)).map Fin.val) n :=
    lt_trans i.2 (bset_gt _ _)
  rw [edge_iff_of_lt _ _ hlt, testBit_bset]
  constructor
  · rintro (h | h)
    · simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and] at h
      obtain ⟨j, hj, hji⟩ := h
      rw [Fin.ext hji] at hj; exact hj
    · exact absurd h (Nat.ne_of_lt i.2)
  · intro h
    left
    simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and]
    exact ⟨i, h, rfl⟩

theorem nondiv (seq : Nat → Nat × Nat) (hind : IsPairIndiscernible seq)
    (h0 : (seq 0).1 ≠ (seq 0).2) (I : List Nat) :
    ∃ x : Nat, ∀ i ∈ I, radoFormula x (seq i) := by
  have hd : ∀ i, (seq i).1 ≠ (seq i).2 := fun i h => h0 ((hind.2 0 i).2 h)
  have hne : ∀ i j, (seq i).1 ≠ (seq j).2 := by
    intro i j hij
    rcases lt_trichotomy i j with h | h | h
    · have e01 := ((hind.1 i j 0 1 h (by omega)).2.2.1).1 hij
      have e02 := ((hind.1 i j 0 2 h (by omega)).2.2.1).1 hij
      have e12 := ((hind.1 i j 1 2 h (by omega)).2.2.1).1 hij
      exact hd 1 (e12.trans (e02.symm.trans e01))
    · subst h; exact hd i hij
    · have hji := hij.symm
      have e01 := ((hind.1 j i 0 1 h (by omega)).2.2.2).1 hji
      have e02 := ((hind.1 j i 0 2 h (by omega)).2.2.2).1 hji
      have e12 := ((hind.1 j i 1 2 h (by omega)).2.2.2).1 hji
      exact hd 1 (e01.symm.trans (e02.trans e12.symm))
  obtain ⟨x, hx1, hx2⟩ := ext' (I.map (fun i => (seq i).1)) (I.map (fun i => (seq i).2)) (by
    intro a ha hb
    simp only [List.mem_map] at ha hb
    obtain ⟨i, _, rfl⟩ := ha
    obtain ⟨j, _, hj⟩ := hb
    exact hne i j hj.symm)
  exact ⟨x, fun i hi => ⟨hx1 _ (List.mem_map_of_mem hi), hx2 _ (List.mem_map_of_mem hi)⟩⟩

theorem pow_big (p : ℕ) (hp : 3 ≤ p) : p + 3 ≤ 2 ^ p := by
  induction p, hp using Nat.le_induction with
  | base => norm_num
  | succ p hp ih => rw [pow_succ]; omega

def Generic (M : List ℕ) (d : ℕ × ℕ) : Prop :=
  d.1 ≠ d.2 ∧ ¬ radoEdge d.1 d.2 ∧ d.1 ∉ M ∧ d.2 ∉ M ∧
    ∀ m ∈ M, ¬ radoEdge d.1 m ∧ ¬ radoEdge d.2 m

theorem generic_eval (M : List ℕ) (d e : ℕ × ℕ) (hd : Generic M d) (he : Generic M e) :
    ∀ θ : GraphFormula2, paramsIn M θ → (evalFormula2 θ d ↔ evalFormula2 θ e) := by
  intro θ
  induction θ with
  | varEq => intro _; simp only [evalFormula2]; exact iff_of_false hd.1 he.1
  | varEdge => intro _; simp only [evalFormula2]; exact iff_of_false hd.2.1 he.2.1
  | eqParam1 m =>
    intro hm; simp only [paramsIn] at hm; simp only [evalFormula2]
    exact iff_of_false (fun h => hd.2.2.1 (h ▸ hm)) (fun h => he.2.2.1 (h ▸ hm))
  | eqParam2 m =>
    intro hm; simp only [paramsIn] at hm; simp only [evalFormula2]
    exact iff_of_false (fun h => hd.2.2.2.1 (h ▸ hm)) (fun h => he.2.2.2.1 (h ▸ hm))
  | edgeParam1 m =>
    intro hm; simp only [paramsIn] at hm; simp only [evalFormula2]
    exact iff_of_false (hd.2.2.2.2 m hm).1 (he.2.2.2.2 m hm).1
  | edgeParam2 m =>
    intro hm; simp only [paramsIn] at hm; simp only [evalFormula2]
    exact iff_of_false (hd.2.2.2.2 m hm).2 (he.2.2.2.2 m hm).2
  | not φ ih => intro h; simp only [paramsIn] at h; simp only [evalFormula2]; rw [ih h]
  | and φ ψ ih1 ih2 =>
    intro h; simp only [paramsIn] at h; simp only [evalFormula2]; rw [ih1 h.1, ih2 h.2]
  | or φ ψ ih1 ih2 =>
    intro h; simp only [paramsIn] at h; simp only [evalFormula2]; rw [ih1 h.1, ih2 h.2]

theorem pow_edge_param (N p m : ℕ) (hp : N ≤ p) (hm : m < N) : ¬ radoEdge (2 ^ p) m := by
  have h1 : m < 2 ^ p := lt_of_lt_of_le hm (le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_right (by norm_num) hp))
  rw [symm', edge_iff_of_lt _ _ h1, Nat.testBit_two_pow]
  simp only [decide_eq_true_eq]; omega

theorem pow_edge_pow (N p q : ℕ) (hN : 3 ≤ N) (hp : N ≤ p) (hq : N ≤ q) (hqN : q ≤ N + 2) (hpN : p ≤ N + 2) :
    ¬ radoEdge (2 ^ p) (2 ^ q) := by
  have hbp := pow_big p (by omega)
  have hbq := pow_big q (by omega)
  have hNp := pow_big N hN
  have h2N : 2 ^ N ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp
  have h2N' : 2 ^ N ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) hq
  unfold radoEdge
  rintro (⟨_, h⟩ | ⟨_, h⟩)
  · rw [Nat.testBit_two_pow] at h; simp only [decide_eq_true_eq] at h; omega
  · rw [Nat.testBit_two_pow] at h; simp only [decide_eq_true_eq] at h; omega

theorem part4 (M : List Nat) : ∃ d : Nat × Nat, d.1 ≠ d.2 ∧
      ∀ θ : GraphFormula2, paramsIn M θ → evalFormula2 θ d →
        ∃ d₁ d₂ : Nat × Nat, evalFormula2 θ d₁ ∧ evalFormula2 θ d₂ ∧
          ∀ x : Nat, ¬ (radoFormula x d₁ ∧ radoFormula x d₂) := by
  let N := M.sum + 3
  have hM : ∀ m ∈ M, m < N := fun m hm => by
    have := List.le_sum_of_mem hm; omega
  have hN : 3 ≤ N := by omega
  have hNlt : ∀ p, N ≤ p → N < 2 ^ p := fun p hp =>
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) hp)
  have hnotin : ∀ p, N ≤ p → 2 ^ p ∉ M := fun p hp h => by
    have := hM _ h; have := hNlt p hp; omega
  have hne : ∀ p q, p ≠ q → 2 ^ p ≠ 2 ^ q := fun p q h e =>
    h (Nat.pow_right_injective (le_refl 2) e)
  have gen : ∀ p q, N ≤ p → N ≤ q → p ≤ N + 2 → q ≤ N + 2 → p ≠ q → Generic M (2 ^ p, 2 ^ q) :=
    fun p q hp hq hp' hq' hpq =>
      ⟨hne p q hpq, pow_edge_pow N p q hN hp hq hq' hp', hnotin p hp, hnotin q hq,
        fun m hm => ⟨pow_edge_param N p m hp (hM m hm), pow_edge_param N q m hq (hM m hm)⟩⟩
  have gab := gen N (N + 1) le_rfl (by omega) (by omega) (by omega) (by omega)
  have gca := gen (N + 2) N (by omega) le_rfl le_rfl (by omega) (by omega)
  refine ⟨(2 ^ N, 2 ^ (N + 1)), gab.1, fun θ hθ hev => ?_⟩
  refine ⟨(2 ^ N, 2 ^ (N + 1)), (2 ^ (N + 2), 2 ^ N), hev,
    (generic_eval M _ _ gab gca θ hθ).1 hev, ?_⟩
  rintro x ⟨⟨h1, _⟩, ⟨_, h2⟩⟩
  exact h2 h1

end OMA.X190w1B

theorem OMA.solution : type_of% @OMA.S_mo_444961.main :=
  ⟨OMA.X190w1B.symm', fun u h => by
      unfold OMA.S_mo_444961.radoEdge at h; omega,
    OMA.X190w1B.ext', OMA.X190w1B.ip, OMA.X190w1B.nondiv, OMA.X190w1B.part4⟩
