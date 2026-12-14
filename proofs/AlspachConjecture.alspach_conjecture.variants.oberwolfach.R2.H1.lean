import OMAReductions.R_AlspachConjecture_alspach_conjecture_variants_oberwolfach_R2

/-!
Step H1 of the reduction R2 of the Oberwolfach problem: Walecki's Hamiltonian decomposition
of `K_n` for odd `n = 2m+1`.

Credit: @bigdegenenergy

Vertices: `2m` is `∞`, and `0, …, 2m-1` form `Z_{2m}`. The `i`-th cycle (`i < m`) visits
`∞, i, i+1, i-1, i+2, i-2, …, i+m` and goes back to `∞`. An edge `{a, b}` of `Z_{2m}` lies
in cycle `i` exactly when `a + b ≡ 2i` or `2i+1 (mod 2m)`. An edge `{∞, b}` lies in cycle `i`
exactly when `b ∈ {i, i+m}`.
-/

namespace OMAWalecki

open SimpleGraph

/-- the zigzag offset of position `k` (`k < 2m`), not yet reduced mod `2m` -/
def zq (m k : ℕ) : ℕ := if k % 2 = 1 then (k + 1) / 2 else 2 * m - k / 2

/-- the vertex at position `k` of the `i`-th Walecki cycle -/
def tau (m i k : ℕ) : ℕ :=
  if k = 2 * m then 2 * m else
    if zq m k + i < 2 * m then zq m k + i else zq m k + i - 2 * m

/-- edge class: the edge `{a, b}` belongs to cycle `i` -/
def cls (m a b i : ℕ) : Prop :=
  (a = 2 * m ∧ (b = i ∨ b = i + m)) ∨ (b = 2 * m ∧ (a = i ∨ a = i + m)) ∨
    (a < 2 * m ∧ b < 2 * m ∧
      (a + b = 2 * i ∨ a + b = 2 * i + 1 ∨ a + b = 2 * i + 2 * m ∨ a + b = 2 * i + 2 * m + 1))

/-- adjacency of positions in the cycle of length `N` -/
def padj (N k l : ℕ) : Prop :=
  k + 1 = l ∨ l + 1 = k ∨ (k = 0 ∧ l + 1 = N) ∨ (l = 0 ∧ k + 1 = N)

lemma mod_cases (x N : ℕ) (h : x < 2 * N) :
    (x % N = x ∧ x < N) ∨ (x % N = x - N ∧ N ≤ x) := by
  by_cases hx : x < N
  · exact Or.inl ⟨Nat.mod_eq_of_lt hx, hx⟩
  · right
    refine ⟨?_, by omega⟩
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

lemma cadj {N : ℕ} (hN : 2 ≤ N) (u v : Fin N) :
    (cycleGraph N).Adj u v ↔ padj N u.val v.val := by
  rw [cycleGraph_adj']
  have e1 : (u - v).val = (N - v.val + u.val) % N := rfl
  have e2 : (v - u).val = (N - u.val + v.val) % N := rfl
  rw [e1, e2]
  have hu := u.isLt
  have hv := v.isLt
  unfold padj
  generalize hx : (N - v.val + u.val) % N = x
  generalize hy : (N - u.val + v.val) % N = y
  have c1 := mod_cases (N - v.val + u.val) N (by omega)
  have c2 := mod_cases (N - u.val + v.val) N (by omega)
  rw [hx] at c1
  rw [hy] at c2
  constructor
  · intro h
    omega
  · intro h
    omega

lemma tau_lt {m i k : ℕ} (hk : k ≤ 2 * m) (hi : i < m) : tau m i k < 2 * m + 1 := by
  unfold tau zq
  split_ifs <;> omega

lemma tau_inj {m i k l : ℕ} (hk : k ≤ 2 * m) (hl : l ≤ 2 * m) (hi : i < m)
    (h : tau m i k = tau m i l) : k = l := by
  unfold tau zq at h
  split_ifs at h <;> omega

set_option maxHeartbeats 2000000 in
lemma cls_of_padj {m i k l : ℕ} (hk : k ≤ 2 * m) (hl : l ≤ 2 * m) (hi : i < m)
    (h : padj (2 * m + 1) k l) : cls m (tau m i k) (tau m i l) i := by
  unfold cls tau zq
  rcases h with h | h | h | h
  · subst h
    split_ifs <;> omega
  · subst h
    split_ifs <;> omega
  · obtain ⟨h1, h2⟩ := h
    subst h1
    split_ifs <;> omega
  · obtain ⟨h1, h2⟩ := h
    subst h1
    split_ifs <;> omega

set_option maxHeartbeats 2000000 in
lemma padj_of_cls {m i k l : ℕ} (hk : k ≤ 2 * m) (hl : l ≤ 2 * m) (hi : i < m) (hkl : k ≠ l)
    (h : cls m (tau m i k) (tau m i l) i) : padj (2 * m + 1) k l := by
  unfold cls tau zq at h
  unfold padj
  split_ifs at h <;> omega

lemma cls_symm {m a b i : ℕ} (h : cls m a b i) : cls m b a i := by
  unfold cls at *
  omega

lemma cls_uniq {m a b i j : ℕ} (hi : i < m) (hj : j < m)
    (h1 : cls m a b i) (h2 : cls m a b j) : i = j := by
  unfold cls at *
  omega

lemma cls_exists {m a b : ℕ} (ha : a < 2 * m + 1) (hb : b < 2 * m + 1) (hab : a ≠ b) :
    ∃ i, i < m ∧ cls m a b i := by
  unfold cls
  by_cases hA : a = 2 * m
  · by_cases hB : b < m
    · exact ⟨b, by omega, by omega⟩
    · exact ⟨b - m, by omega, by omega⟩
  by_cases hB : b = 2 * m
  · by_cases hA' : a < m
    · exact ⟨a, by omega, by omega⟩
    · exact ⟨a - m, by omega, by omega⟩
  by_cases hs : a + b < 2 * m
  · exact ⟨(a + b) / 2, by omega, by omega⟩
  · exact ⟨(a + b - 2 * m) / 2, by omega, by omega⟩

/-- the `i`-th Walecki Hamiltonian cycle on `Fin (2m+1)` -/
def Dg (m i : ℕ) : SimpleGraph (Fin (2 * m + 1)) :=
  SimpleGraph.fromRel (fun u v => cls m u.val v.val i)

lemma Dg_adj (m i : ℕ) (u v : Fin (2 * m + 1)) :
    (Dg m i).Adj u v ↔ u ≠ v ∧ cls m u.val v.val i := by
  unfold Dg
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨h1, h2 | h2⟩
    · exact ⟨h1, h2⟩
    · exact ⟨h1, cls_symm h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, Or.inl h2⟩

/-- position ↦ vertex map of the `i`-th cycle -/
def T (m i : ℕ) (hi : i < m) : Fin (2 * m + 1) → Fin (2 * m + 1) :=
  fun k => ⟨tau m i k.val, tau_lt (by have := k.isLt; omega) hi⟩

lemma T_inj (m i : ℕ) (hi : i < m) : Function.Injective (T m i hi) := by
  intro k l h
  have h' := congrArg Fin.val h
  simp only [T] at h'
  exact Fin.ext (tau_inj (by have := k.isLt; omega) (by have := l.isLt; omega) hi h')

noncomputable def iso (m i : ℕ) (hi : i < m) : cycleGraph (2 * m + 1) ≃g Dg m i where
  toEquiv := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (T_inj m i hi))
  map_rel_iff' := by
    intro a b
    have ha := a.isLt
    have hb := b.isLt
    rw [cadj (by omega), Equiv.ofBijective_apply, Equiv.ofBijective_apply, Dg_adj]
    show (T m i hi a ≠ T m i hi b ∧ cls m (tau m i a.val) (tau m i b.val) i) ↔ _
    constructor
    · rintro ⟨hne, hc⟩
      have hab : a.val ≠ b.val := fun h => hne (congrArg (T m i hi) (Fin.ext h))
      exact padj_of_cls (by omega) (by omega) hi hab hc
    · intro hp
      refine ⟨?_, cls_of_padj (by omega) (by omega) hi hp⟩
      intro h
      have := T_inj m i hi h
      subst this
      unfold padj at hp
      omega

end OMAWalecki

open OMAWalecki in
theorem OMA.solution : OMA.R_AlspachConjecture_alspach_conjecture_variants_oberwolfach_R2.H1 := by
  intro n hn _ F hF
  obtain ⟨m, rfl⟩ := hn
  refine ⟨fun i => Dg m i.val, fun i => ?_, fun u v => ?_⟩
  · have hi : i.val < m := by have := i.isLt; omega
    exact ⟨(iso m i.val hi).symm.trans hF.some.symm⟩
  · simp only [SimpleGraph.completeGraph_eq_top, SimpleGraph.top_adj, Dg_adj]
    constructor
    · intro huv
      have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
      obtain ⟨i, hi, hc⟩ := cls_exists u.isLt v.isLt hne
      refine ⟨⟨i, by omega⟩, ⟨huv, hc⟩, fun j hj => Fin.ext ?_⟩
      have hj' : j.val < m := by have := j.isLt; omega
      exact cls_uniq hj' hi hj.2 hc
    · rintro ⟨i, hi, _⟩
      exact hi.1
