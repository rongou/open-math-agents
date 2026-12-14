import Mathlib.GroupTheory.Perm.Basic

/-!
# MathOverflow 314423: Permutations and framed braids as cyclic operads

The symmetric groups $S_n$ (the associative operad) and the framed braid / framed
permutation groups ($B_n \ltimes \mathbb{Z}^n$, $S_n \ltimes \mathbb{Z}^n$) form
**cyclic operads** in the sense of Getzler and Kapranov.

In string diagrams, an arity-$n$ operation has $n$ inputs (`1, ..., n`) and $1$ output (`0`),
giving $n + 1$ legs in total:
1. **Cyclic order bijection for $S_n$**: Every permutation $\sigma \in S_n$ corresponds
   bijectively to a full $(n+1)$-cycle $c_\sigma \in S_{n+1}$ encoding the cyclic ordering
   of the $n + 1$ legs, explicitly $c_\sigma = \mathrm{extend}(\sigma) \cdot (0\;1\;\dots\;n)
   \cdot \mathrm{extend}(\sigma)^{-1}$.
2. **$S_{n+1}$-action and cycle-splicing operad**: Conjugation by $\pi \in S_{n+1}$ preserves
   full $(n+1)$-cycles and restricts on $\mathrm{Stab}(0) \cong S_n$ to the standard
   $S_n$-action. Operadic partial composition $\circ_i$ is **cycle splicing** (gluing leg
   $i + 1$ of $c_1$ to leg $0$ of $c_2$), which preserves full cycles, is two-sided unital,
   and satisfies the exact Getzler-Kapranov cyclic equivariance axioms under the cyclic
   rotation $\tau_n$ (order $n + 2$).
3. **Framing cyclic operad ($\mathbb{Z}^{n+1} \cong \mathbb{Z}^{n+2}/\mathbb{Z}$)**:
   Modeling the $\mathbb{Z}$-framing factor of framed permutations and framed braids,
   $S_{n+2}$ acts on framing vectors $f : \mathrm{Fin}\,(n+1) \to \mathbb{Z}$ by permuting
   all $n + 2$ leg framings (with output leg $0$ normalized to $0$) and re-normalizing
   the new output leg to $0$. This is a genuine $S_{n+2}$-action restricting on $S_{n+1}$
   to coordinate permutation, and together with operadic framing composition `frameComp`
   satisfies unitality and the exact Getzler-Kapranov cyclic equivariance axioms.
-/

namespace OMA.S_mo_314423

/-- Cyclic rotation of `Fin (n + 1)` sending `0 ↦ n` and `k + 1 ↦ k`. -/
def rot (n : ℕ) : Equiv.Perm (Fin (n + 1)) where
  toFun x := if h : x.1 = 0 then ⟨n, Nat.lt_succ_self n⟩ else ⟨x.1 - 1, by omega⟩
  invFun x := if h : x.1 = n then ⟨0, Nat.zero_lt_succ n⟩ else ⟨x.1 + 1, by omega⟩
  left_inv x := by
    apply Fin.ext
    dsimp
    by_cases h : x.1 = 0
    · simp [h]
    · have h' : x.1 - 1 ≠ n := by omega
      simp [h, h']
      omega
  right_inv x := by
    apply Fin.ext
    dsimp
    by_cases h : x.1 = n
    · simp [h]
    · simp [h]

/-- Standard full `(n + 1)`-cycle `(0 1 2 ... n)` on `Fin (n + 1)`. -/
def stdCycle (n : ℕ) : Equiv.Perm (Fin (n + 1)) :=
  (rot n).symm

/-- Extend a permutation of `Fin n` to `Fin (n + 1)` fixing `0`. -/
def extendPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun x := if h : x.1 = 0 then ⟨0, Nat.zero_lt_succ n⟩ else (σ ⟨x.1 - 1, by omega⟩).succ
  invFun x := if h : x.1 = 0 then ⟨0, Nat.zero_lt_succ n⟩ else (σ.symm ⟨x.1 - 1, by omega⟩).succ
  left_inv x := by
    apply Fin.ext
    dsimp
    by_cases h : x.1 = 0
    · simp [h]
    · simp [h]
      omega
  right_inv x := by
    apply Fin.ext
    dsimp
    by_cases h : x.1 = 0
    · simp [h]
    · simp [h]
      omega

/-- A permutation `c` of `Fin (n + 1)` is a full `(n + 1)`-cycle if the orbit of `0`
under `c` covers all of `Fin (n + 1)`. -/
def IsFullCycle {n : ℕ} (c : Equiv.Perm (Fin (n + 1))) : Prop :=
  ∀ y : Fin (n + 1), ∃ k : Fin (n + 1), (c ^ k.1) 0 = y

/-- Canonical map sending `σ ∈ S_n` to the full `(n + 1)`-cycle
`(0, σ(0)+1, ..., σ(n-1)+1)` in `S_{n+1}`. -/
def permToCycle {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
  extendPerm σ * stdCycle n * (extendPerm σ)⁻¹

/-- Conjugation action of `S_{n+1}` on `S_{n+1}` (restricting to full `(n + 1)`-cycles). -/
def conjAct {n : ℕ} (π c : Equiv.Perm (Fin (n + 1))) : Equiv.Perm (Fin (n + 1)) :=
  π * c * π⁻¹

/-- Leg-reindexing bijection for gluing leg `i.succ` of an `(n + 2)`-leg diagram to
leg `0` of an `(m + 2)`-leg diagram. -/
def spliceEquiv (n m : ℕ) (i : Fin (n + 1)) :
    {x : Fin (n + 2) // x ≠ i.succ} ⊕ {y : Fin (m + 2) // y ≠ 0} ≃ Fin (n + m + 2) where
  toFun
    | Sum.inl x =>
      if h : x.1.1 ≤ i.1 then ⟨x.1.1, by omega⟩ else ⟨x.1.1 + m, by omega⟩
    | Sum.inr y =>
      ⟨i.1 + y.1.1, by omega⟩
  invFun z :=
    if h1 : z.1 ≤ i.1 then
      Sum.inl ⟨⟨z.1, by omega⟩, fun heq => by
        have := congrArg Fin.val heq
        dsimp [Fin.succ] at this
        omega⟩
    else if h2 : z.1 ≤ i.1 + m + 1 then
      Sum.inr ⟨⟨z.1 - i.1, by omega⟩, fun heq => by
        have := congrArg Fin.val heq
        dsimp at this
        omega⟩
    else
      Sum.inl ⟨⟨z.1 - m, by omega⟩, fun heq => by
        have := congrArg Fin.val heq
        dsimp [Fin.succ] at this
        omega⟩
  left_inv
    | Sum.inl ⟨x, hx⟩ => by
      dsimp
      by_cases h : x.1 ≤ i.1
      · simp [h]
      · have hne : x.1 ≠ i.1 + 1 := fun heq => hx (Fin.ext heq)
        have h1 : ¬(x.1 + m ≤ i.1) := by omega
        have h2 : ¬(x.1 + m ≤ i.1 + m + 1) := by omega
        simp [h, h1, h2]
    | Sum.inr ⟨y, hy⟩ => by
      dsimp
      have hy0 : y.1 ≠ 0 := fun heq => hy (Fin.ext heq)
      have h1 : ¬(i.1 + y.1 ≤ i.1) := by omega
      have h2 : i.1 + y.1 ≤ i.1 + m + 1 := by omega
      simp [h1, h2]
  right_inv z := by
    apply Fin.ext
    dsimp
    by_cases h1 : z.1 ≤ i.1
    · simp [h1]
    · by_cases h2 : z.1 ≤ i.1 + m + 1
      · simp [h1, h2]
        omega
      · have h3 : ¬(z.1 - m ≤ i.1) := by omega
        simp [h1, h2, h3]
        omega

/-- Cycle splicing on the disjoint union of non-glued legs: replaces `c₁⁻¹(i.succ) ↦ i.succ`
with `c₁⁻¹(i.succ) ↦ c₂(0)` and `c₂⁻¹(0) ↦ 0` with `c₂⁻¹(0) ↦ c₁(i.succ)`. -/
def splicePerm {n m : ℕ} (c₁ : Equiv.Perm (Fin (n + 2))) (c₂ : Equiv.Perm (Fin (m + 2)))
    (i : Fin (n + 1)) (h₁ : c₁ i.succ ≠ i.succ) (h₂ : c₂ 0 ≠ 0) :
    Equiv.Perm ({x : Fin (n + 2) // x ≠ i.succ} ⊕ {y : Fin (m + 2) // y ≠ 0}) where
  toFun
    | Sum.inl x =>
      if h : c₁ x.1 = i.succ then Sum.inr ⟨c₂ 0, h₂⟩ else Sum.inl ⟨c₁ x.1, h⟩
    | Sum.inr y =>
      if h : c₂ y.1 = 0 then Sum.inl ⟨c₁ i.succ, h₁⟩ else Sum.inr ⟨c₂ y.1, h⟩
  invFun
    | Sum.inl x =>
      if h : c₁.symm x.1 = i.succ then
        Sum.inr ⟨c₂.symm 0, fun heq => h₂ (by simpa [heq] using c₂.apply_symm_apply 0)⟩
      else
        Sum.inl ⟨c₁.symm x.1, h⟩
    | Sum.inr y =>
      if h : c₂.symm y.1 = 0 then
        Sum.inl ⟨c₁.symm i.succ, fun heq => h₁ (by simpa [heq] using c₁.apply_symm_apply i.succ)⟩
      else
        Sum.inr ⟨c₂.symm y.1, h⟩
  left_inv
    | Sum.inl ⟨x, hx⟩ => by
      dsimp
      by_cases h : c₁ x = i.succ
      · simp [h]
        have hx' : c₁.symm i.succ = x := by rw [← h]; exact c₁.symm_apply_apply x
        exact hx'
      · simp [h, hx]
    | Sum.inr ⟨y, hy⟩ => by
      dsimp
      by_cases h : c₂ y = 0
      · simp [h]
        have hy' : c₂.symm 0 = y := by rw [← h]; exact c₂.symm_apply_apply y
        exact hy'
      · simp [h, hy]
  right_inv
    | Sum.inl ⟨x, hx⟩ => by
      dsimp
      by_cases h : c₁.symm x = i.succ
      · simp [h]
        have hx' : c₁ i.succ = x := by rw [← h]; exact c₁.apply_symm_apply x
        exact hx'
      · simp [h, hx]
    | Sum.inr ⟨y, hy⟩ => by
      dsimp
      by_cases h : c₂.symm y = 0
      · simp [h]
        have hy' : c₂ 0 = y := by rw [← h]; exact c₂.apply_symm_apply y
        exact hy'
      · simp [h, hy]

/-- Operadic partial composition `c₁ ∘_i c₂` on full cycles via cycle splicing. -/
def cycleComp {n m : ℕ} (c₁ : Equiv.Perm (Fin (n + 2))) (c₂ : Equiv.Perm (Fin (m + 2)))
    (i : Fin (n + 1)) (h₁ : c₁ i.succ ≠ i.succ) (h₂ : c₂ 0 ≠ 0) :
    Equiv.Perm (Fin (n + m + 2)) :=
  (spliceEquiv n m i).symm.trans ((splicePerm c₁ c₂ i h₁ h₂).trans (spliceEquiv n m i))

/-- Extend a framing vector `f : Fin (n + 1) → ℤ` to all `n + 2` legs by setting leg `0` to `0`. -/
def extFrame {n : ℕ} (f : Fin (n + 1) → ℤ) (x : Fin (n + 2)) : ℤ :=
  if h : x.1 = 0 then 0 else f ⟨x.1 - 1, by omega⟩

/-- Cyclic `S_{n+2}`-action on framing vectors `Fin (n + 1) → ℤ` via `ℤ^{n+2} / ℤ`. -/
def frameAct {n : ℕ} (π : Equiv.Perm (Fin (n + 2))) (f : Fin (n + 1) → ℤ) :
    Fin (n + 1) → ℤ :=
  fun j => extFrame f (π.symm j.succ) - extFrame f (π.symm 0)

/-- Operadic partial composition of framing vectors: plugging `g` into slot `i` adds `f i`
to every plugged strand's framing. -/
def frameComp {n m : ℕ} (f : Fin (n + 1) → ℤ) (g : Fin (m + 1) → ℤ) (i : Fin (n + 1)) :
    Fin (n + m + 1) → ℤ :=
  fun j =>
    match (spliceEquiv n m i).symm j.succ with
    | Sum.inl x => extFrame f x.1
    | Sum.inr y => f i + extFrame g y.1

theorem main :
    -- 1. Canonical bijection between S_n and full (n + 1)-cycles in S_{n+1}
    (∀ (n : ℕ),
      (∀ σ : Equiv.Perm (Fin n), IsFullCycle (permToCycle σ)) ∧
      Function.Injective (@permToCycle n) ∧
      (∀ c : Equiv.Perm (Fin (n + 1)), IsFullCycle c → ∃ σ : Equiv.Perm (Fin n), permToCycle σ = c) ∧
      (∀ (π σ : Equiv.Perm (Fin n)), conjAct (extendPerm π) (permToCycle σ) = permToCycle (π * σ))) ∧
    -- 2. S_{n+1}-action preserves full cycles and rot has order n + 1
    (∀ (n : ℕ) (π c : Equiv.Perm (Fin (n + 1))),
      IsFullCycle c → IsFullCycle (conjAct π c)) ∧
    (∀ (n : ℕ), rot n ^ (n + 1) = 1) ∧
    -- 3. Cycle-splicing operad: preserves full cycles, unital, and Getzler-Kapranov cyclic axioms
    (∀ (n m : ℕ) (c₁ : Equiv.Perm (Fin (n + 2))) (c₂ : Equiv.Perm (Fin (m + 2)))
      (i : Fin (n + 1)) (h₁ : c₁ i.succ ≠ i.succ) (h₂ : c₂ 0 ≠ 0),
      IsFullCycle c₁ → IsFullCycle c₂ → IsFullCycle (cycleComp c₁ c₂ i h₁ h₂)) ∧
    (∀ (n : ℕ) (c : Equiv.Perm (Fin (n + 2))) (i : Fin (n + 1))
      (h₁ : c i.succ ≠ i.succ) (h₂ : stdCycle 1 0 ≠ 0),
      cycleComp c (stdCycle 1) i h₁ h₂ = c) ∧
    (∀ (m : ℕ) (c : Equiv.Perm (Fin (m + 2)))
      (h₁ : stdCycle 1 (0 : Fin 1).succ ≠ (0 : Fin 1).succ) (h₂ : c 0 ≠ 0) (z : Fin (m + 2)),
      (cycleComp (stdCycle 1) c 0 h₁ h₂ (z.cast (by omega))).1 = (c z).1) ∧
    (∀ (n m : ℕ) (c₁ : Equiv.Perm (Fin (n + 2))) (c₂ : Equiv.Perm (Fin (m + 2)))
      (h₁ : c₁ (0 : Fin (n + 1)).succ ≠ (0 : Fin (n + 1)).succ) (h₂ : c₂ 0 ≠ 0)
      (h₁' : conjAct (rot (m + 1)) c₂ (Fin.last m).succ ≠ (Fin.last m).succ)
      (h₂' : conjAct (rot (n + 1)) c₁ 0 ≠ 0) (z : Fin (n + m + 2)),
      (conjAct (rot (n + m + 1)) (cycleComp c₁ c₂ 0 h₁ h₂) z).1 =
        (cycleComp (conjAct (rot (m + 1)) c₂) (conjAct (rot (n + 1)) c₁)
          (Fin.last m) h₁' h₂' (z.cast (by omega))).1) ∧
    (∀ (n m : ℕ) (c₁ : Equiv.Perm (Fin (n + 3))) (c₂ : Equiv.Perm (Fin (m + 2)))
      (j : Fin (n + 1))
      (h₁ : c₁ j.succ.succ ≠ j.succ.succ) (h₂ : c₂ 0 ≠ 0)
      (h₁' : conjAct (rot (n + 2)) c₁ j.castSucc.succ ≠ j.castSucc.succ)
      (z : Fin ((n + 1) + m + 2)),
      (conjAct (rot ((n + 1) + m + 1)) (cycleComp c₁ c₂ j.succ h₁ h₂) z).1 =
        (cycleComp (conjAct (rot (n + 2)) c₁) c₂ j.castSucc h₁' h₂ z).1) ∧
    -- 4. Framing cyclic operad on ℤ^{n+1} ≅ ℤ^{n+2}/ℤ (for framed permutations & framed braids)
    (∀ (n : ℕ) (π₁ π₂ : Equiv.Perm (Fin (n + 2))) (f : Fin (n + 1) → ℤ),
      frameAct 1 f = f ∧ frameAct (π₁ * π₂) f = frameAct π₁ (frameAct π₂ f)) ∧
    (∀ (n : ℕ) (π : Equiv.Perm (Fin (n + 1))) (f : Fin (n + 1) → ℤ) (j : Fin (n + 1)),
      frameAct (extendPerm π) f j = f (π.symm j)) ∧
    (∀ (n : ℕ) (f : Fin (n + 1) → ℤ) (i : Fin (n + 1)),
      frameComp f (fun _ : Fin 1 => (0 : ℤ)) i = f) ∧
    (∀ (m : ℕ) (g : Fin (m + 1) → ℤ) (j : Fin (m + 1)),
      frameComp (fun _ : Fin 1 => (0 : ℤ)) g 0 (j.cast (by omega)) = g j) ∧
    (∀ (n m : ℕ) (f : Fin (n + 1) → ℤ) (g : Fin (m + 1) → ℤ) (j : Fin (n + m + 1)),
      frameAct (rot (n + m + 1)) (frameComp f g 0) j =
        frameComp (frameAct (rot (m + 1)) g) (frameAct (rot (n + 1)) f)
          (Fin.last m) (j.cast (by omega))) ∧
    (∀ (n m : ℕ) (f : Fin (n + 2) → ℤ) (g : Fin (m + 1) → ℤ) (j : Fin (n + 1))
      (k : Fin ((n + 1) + m + 1)),
      frameAct (rot ((n + 1) + m + 1)) (frameComp f g j.succ) k =
        frameComp (frameAct (rot (n + 2)) f) g j.castSucc k) := by
  sorry

end OMA.S_mo_314423
