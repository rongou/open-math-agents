import FormalConjectures.Paper.IrvingLeatherStableMatchings
import Mathlib.Analysis.Subadditive
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Agreement of two stable matchings on half a market

For a set of men s, count ordered pairs of stable matchings that agree on s.
A fiber of the restriction map injects into the stable matchings of a smaller
market, by compressing the ranks on the remaining participants. Conversely,
doubling an arbitrary market gives a market attaining every pair, in which
triples of old matchings give distinct pairs agreeing on one whole copy.

The first two ingredients have merged proofs by @tatashbar for R1.H1 and R1.H2.
The new question is a collision estimate on profiles attaining every pair.
Each comparison at fixed k and r uses only integer arithmetic. The factor
2^n in the r-th powers allows a loss of at most one bit per r rows of the
chosen half. The converse below proves the necessity of this condition.
-/

-- Credit: @Ethant35
open StableMarriage IrvingLeather Filter
open scoped Topology

namespace OMA.R_IrvingLeather_irving_leather_growth_rate_R2

/-- Independent blocks. -/
def H1 : Prop := ∀ m n : ℕ, maxStableMatchings m * maxStableMatchings n ≤ maxStableMatchings (m + n)

/-- The XOR construction. -/
def H2 : Prop := ∀ k : ℕ, irvingLeatherCount k ≤ maxStableMatchings (2 ^ k)

/-- At arbitrarily large dyadic sizes 2n, the largest count of ordered pairs
is within a factor a_k times subexponential slack of the largest count of pairs
agreeing on a fixed half. Both maximizations are over fully supported markets.
The witnessing profile and the set of men must work against every competitor. -/
def H3 : Prop :=
  ∀ r : ℕ, 0 < r → ∀ K : ℕ, ∃ k ≥ K,
    let n := 2 ^ k
    ∃ (q : Profile (2*n)) (s : Finset (Fin (2*n))), s.card = n ∧
      (∀ i j, ∃ a : Matching (2*n), IsStable q a ∧ a i = j) ∧
      ∀ p : Profile (2*n), (∀ i j, ∃ a : Matching (2*n), IsStable p a ∧ a i = j) →
      (numStableMatchings p ^ 2)^r ≤ 2^n * (irvingLeatherCount k *
        {z : Matching (2*n) × Matching (2*n) |
          IsStable q z.1 ∧ IsStable q z.2 ∧ ∀ i ∈ s, z.1 i = z.2 i}.ncard)^r

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/IrvingLeather.irving_leather_growth_rate.R1.H3.R1.lean#L21-L34 (via LTS Wiki)
theorem sorted_rank {N : ℕ} (f : Fin N → ℕ) (hf : Function.Injective f) :
    ∃ r : Equiv.Perm (Fin N), ∀ i j, r i < r j ↔ f i < f j := by
  classical
  let s := Finset.univ.image f
  have hs : s.card = N := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  let g : Fin N ≃ s := Equiv.ofBijective
    (fun i => ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩)
    ⟨fun _ _ h => hf (congrArg Subtype.val h), by
      intro y
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp y.property
      exact ⟨i, Subtype.ext hi⟩⟩
  let order := (s.orderIsoOfFin hs).symm
  exact ⟨g.trans order.toEquiv, fun _ _ => order.lt_iff_lt⟩

/-- Delete a prescribed set of couples. Their partners are taken out of both
preference lists in the induced market. No assumption of stability on b is needed. -/
theorem fiber_bound {n : ℕ} (p : Profile n) (b : Matching n) (s : Finset (Fin n)) :
    {a : Matching n | IsStable p a ∧ ∀ i ∈ s, a i = b i}.ncard ≤
      maxStableMatchings (n - s.card) := by
  classical
  let k := n - s.card
  let u := sᶜ
  let e : Fin k ≃ u := (u.orderIsoOfFin (by simp [u, k, Finset.card_compl])).toEquiv
  let x : Fin k → Fin n := fun i => (e i).val
  let y := fun i => b (x i)
  have hx : Function.Injective x := Subtype.val_injective.comp e.injective
  have hy : Function.Injective y := b.injective.comp hx
  choose mr hm using fun i => sorted_rank (fun j => (p.manRank (x i) (y j)).val)
    (Fin.val_injective.comp ((p.manRank (x i)).injective.comp hy))
  choose wr hw using fun j => sorted_rank (fun i => (p.womanRank (y j) (x i)).val)
    (Fin.val_injective.comp ((p.womanRank (y j)).injective.comp hx))
  let q : Profile k := ⟨mr, wr⟩
  let A := {a : Matching n | IsStable p a ∧ ∀ i ∈ s, a i = b i}
  have restrict (a : A) : ∃ v : Matching k, ∀ i, y (v i) = a.val (x i) := by
    let w : Equiv.Perm (Fin n) := a.val.trans b.symm
    have fixed (i) (hi : i ∈ s) : w i = i := by
      simp only [w, Equiv.trans_apply, a.property.2 i hi, Equiv.symm_apply_apply]
    have inv (i) : w i ∈ u ↔ i ∈ u := by
      simp only [u, Finset.mem_compl]
      apply not_congr
      constructor
      · intro h
        have hi := w.injective (fixed (w i) h)
        exact hi ▸ h
      · intro h
        rwa [fixed i h]
    let v := w.subtypePerm (p := fun i => i ∈ u) inv
    refine ⟨e.symm.permCongr v, fun i => ?_⟩
    simp only [y, x, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
      v, Equiv.Perm.subtypePerm_apply, w, Equiv.trans_apply, Equiv.apply_symm_apply]
  choose r hr using restrict
  have stable (a : A) : IsStable q (r a) := by
    intro i j h
    have hj : a.val.symm (y j) = x ((r a).symm j) := by
      rw [Equiv.symm_apply_eq, ← hr a, Equiv.apply_symm_apply]
    apply a.property.1 (x i) (y j)
    refine ⟨fun eq => h.1 (hy ((hr a i).trans eq)), ?_, ?_⟩
    · rw [← hr a]
      exact (hm i _ _).mp h.2.1
    · rw [hj]
      exact (hw j _ _).mp h.2.2
  have inj : Function.Injective r := by
    intro a a' eq
    apply Subtype.ext
    apply Equiv.ext
    intro i
    by_cases hi : i ∈ s
    · exact (a.property.2 i hi).trans (a'.property.2 i hi).symm
    · obtain ⟨j, hj⟩ := e.surjective ⟨i, Finset.mem_compl.mpr hi⟩
      have he : x j = i := congrArg Subtype.val hj
      rw [← he, ← hr a, ← hr a', eq]
  have hc : Fintype.card A ≤ numStableMatchings q := by
    unfold numStableMatchings
    exact Fintype.card_le_of_injective (fun a => ⟨r a, stable a⟩)
      (fun _ _ h => inj (congrArg Subtype.val h))
  rw [Set.fintypeCard_eq_ncard] at hc
  exact hc.trans (Finset.le_sup (f := fun a => numStableMatchings a) (Finset.mem_univ q))

/-- Count ordered pairs by fixing the second matching and bounding each fiber. -/
theorem agreement_bound {n : ℕ} (q : Profile n) (s : Finset (Fin n)) :
    {z : Matching n × Matching n |
      IsStable q z.1 ∧ IsStable q z.2 ∧ ∀ i ∈ s, z.1 i = z.2 i}.ncard ≤
    numStableMatchings q * maxStableMatchings (n - s.card) := by
  classical
  let B := {b : Matching n | IsStable q b}
  let F (b : Matching n) := {a : Matching n | IsStable q a ∧ ∀ i ∈ s, a i = b i}
  let C := {z : Matching n × Matching n |
      IsStable q z.1 ∧ IsStable q z.2 ∧ ∀ i ∈ s, z.1 i = z.2 i}
  let m := maxStableMatchings (n - s.card)
  have h (b : Matching n) : Nonempty (F b ↪ Fin m) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin, Set.fintypeCard_eq_ncard]
    exact fiber_bound q b s
  let g := fun b => Classical.choice (h b)
  let f : C → B × Fin m :=
    fun z => (⟨z.val.2, z.property.2.1⟩, g z.val.2 ⟨z.val.1, z.property.1, z.property.2.2⟩)
  have hi : Function.Injective f := by
    rintro ⟨⟨a,b⟩, ha, hb, hab⟩ ⟨⟨a',b'⟩, ha', hb', hab'⟩ eq
    have eb : b = b' := congrArg (fun t : B × Fin m => t.1.val) eq
    subst b'
    have ea : a = a' := congrArg Subtype.val ((g b).injective
      (show g b ⟨a,ha,hab⟩ = g b ⟨a',ha',hab'⟩ from congrArg Prod.snd eq))
    subst a'
    rfl
  have hc := Fintype.card_le_of_injective f hi
  rw [Fintype.card_prod, Fintype.card_fin, Set.fintypeCard_eq_ncard C] at hc
  exact hc

/-- Two independent copies also embed triples of stable matchings into pairs
that agree on the first block. -/
theorem triple_count {n : ℕ} (p : Profile n) (q : Profile (2*n))
    (e : (Fin 2 × Fin n) ≃ Fin (2*n))
    (h : ∀ u : Fin 2 → {a : Matching n // IsStable p a},
      IsStable q (e.permCongr (Equiv.prodCongrRight fun i => (u i).val))) :
    ∃ s : Finset (Fin (2*n)), s.card = n ∧
      numStableMatchings p ^ 3 ≤
        {z : Matching (2*n) × Matching (2*n) |
          IsStable q z.1 ∧ IsStable q z.2 ∧ ∀ i ∈ s, z.1 i = z.2 i}.ncard := by
  classical
  let A := {a : Matching n // IsStable p a}
  let join (a b : A) := e.permCongr (Equiv.prodCongrRight
    (fun i : Fin 2 => if i = 0 then a.val else b.val))
  have hlo (a b : A) (i : Fin n) : join a b (e (0,i)) = e (0,a.val i) := by
    simp [join, Equiv.permCongr_apply]
  have hhi (a b : A) (i : Fin n) : join a b (e (1,i)) = e (1,b.val i) := by
    simp [join, Equiv.permCongr_apply]
  have stable (a b : A) : IsStable q (join a b) := by
    convert h (fun i => if i = 0 then a else b) using 2
    congr 2
    funext i
    split <;> rfl
  have inj {a b c d : A} (eq : join a b = join c d) : a = c ∧ b = d := by
    constructor
    · apply Subtype.ext
      apply Equiv.ext
      intro i
      have hi := DFunLike.congr_fun eq (e (0,i))
      rw [hlo, hlo] at hi
      exact congrArg Prod.snd (e.injective hi)
    · apply Subtype.ext
      apply Equiv.ext
      intro i
      have hi := DFunLike.congr_fun eq (e (1,i))
      rw [hhi, hhi] at hi
      exact congrArg Prod.snd (e.injective hi)
  let s := Finset.univ.image (fun i : Fin n => e (0,i))
  have hs : s.card = n := by
    rw [Finset.card_image_of_injective _ (fun _ _ he => congrArg Prod.snd (e.injective he)),
      Finset.card_univ, Fintype.card_fin]
  let C := {z : Matching (2*n) × Matching (2*n) |
      IsStable q z.1 ∧ IsStable q z.2 ∧ ∀ i ∈ s, z.1 i = z.2 i}
  let f : A × A × A → C := fun t =>
    ⟨(join t.1 t.2.1, join t.1 t.2.2), stable _ _, stable _ _, by
      intro i hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
      exact (hlo _ _ j).trans (hlo _ _ j).symm⟩
  have hf : Function.Injective f := by
    rintro ⟨a,b,c⟩ ⟨a',b',c'⟩ he
    have e₁ : join a b = join a' b' := congrArg (fun t : C => t.val.1) he
    have e₂ : join a c = join a' c' := congrArg (fun t : C => t.val.2) he
    exact Prod.ext (inj e₁).1 (Prod.ext (inj e₁).2 (inj e₂).2)
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_prod, Fintype.card_prod, Set.fintypeCard_eq_ncard C] at hc
  refine ⟨s, hs, ?_⟩
  rw [pow_succ, sq, mul_assoc]
  exact hc

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/IrvingLeather.irving_leather_growth_rate.R1.H3.R1.lean#L36-L49 (via LTS Wiki)
private theorem ranked {N : ℕ} {A : Type*} (e : A ≃ Fin N)
    (f g : A → A → ℕ) (hf : ∀ x, Function.Injective (f x))
    (hg : ∀ y, Function.Injective (fun x => g x y)) :
    ∃ q : Profile N,
      (∀ x y z, q.manRank (e x) (e y) < q.manRank (e x) (e z) ↔ f x y < f x z) ∧
      (∀ y x z, q.womanRank (e y) (e x) < q.womanRank (e y) (e z) ↔ g z y < g x y) := by
  choose mr hm using fun x => sorted_rank (f x ∘ e.symm) ((hf x).comp e.symm.injective)
  choose wr hw using fun y => sorted_rank ((fun x => g x y) ∘ e.symm)
    ((hg y).comp e.symm.injective)
  refine ⟨⟨fun i => mr (e.symm i), fun j => (wr (e.symm j)).trans Fin.revPerm⟩, ?_, ?_⟩
  · intro x y z
    simpa using hm x (e y) (e z)
  · intro y x z
    simpa using (Fin.rev_lt_rev.trans (hw y (e z) (e x)))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/IrvingLeather.irving_leather_growth_rate.R1.H3.R1.lean#L51-L62 (via LTS Wiki)
private theorem stable_test {N : ℕ} {A : Type*} (e : A ≃ Fin N) (q : Profile N)
    (u : Equiv.Perm A)
    (h : ∀ x z, q.manRank (e x) (e (u z)) < q.manRank (e x) (e (u x)) →
      ¬ q.womanRank (e (u z)) (e x) < q.womanRank (e (u z)) (e z)) :
    IsStable q (e.permCongr u) := by
  intro m w hb
  obtain ⟨x, rfl⟩ := e.surjective m
  obtain ⟨z, rfl⟩ := (u.trans e).surjective w
  have hinv : (e.permCongr u).symm (e (u z)) = e z :=
    (e.permCongr u).symm_apply_eq.mpr (by simp [Equiv.permCongr_apply])
  exact h x z (by simpa [Equiv.permCongr_apply] using hb.2.1)
    (by simpa only [Equiv.trans_apply, hinv] using hb.2.2)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/IrvingLeather.irving_leather_growth_rate.R1.H3.R1.lean#L64-L79 (via LTS Wiki)
private theorem product_count {n k N : ℕ} (p : Profile n) (q : Profile N)
    (e : (Fin k × Fin n) ≃ Fin N)
    (h : ∀ u : Fin k → {a : Matching n // IsStable p a},
      IsStable q (e.permCongr (Equiv.prodCongrRight fun i => (u i).val))) :
    numStableMatchings p ^ k ≤ numStableMatchings q := by
  classical
  unfold numStableMatchings
  rw [← Fintype.card_fin k, ← Fintype.card_fun]
  refine Fintype.card_le_of_injective (fun u => ⟨_, h u⟩) ?_
  intro u v he
  have hperm := e.permCongr.injective (congrArg Subtype.val he)
  funext i
  apply Subtype.ext
  ext j
  have hval := congrArg (fun b : Equiv.Perm (Fin k × Fin n) => (b (i,j)).2) hperm
  exact congrArg Fin.val hval

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/IrvingLeather.irving_leather_growth_rate.R1.H3.R1.lean#L81-L218 (via LTS Wiki)
set_option maxHeartbeats 1000000 in
/-- Two copies suffice to attain every pair, preserving the square of the count. -/
theorem saturate_agreement {n : ℕ} [NeZero n] (p : Profile n) :
    ∃ q : Profile (2*n),
      (∀ m w, ∃ a : Matching (2*n), IsStable q a ∧ a m = w) ∧
      numStableMatchings p ^ 2 ≤ numStableMatchings q ∧
      ∃ s : Finset (Fin (2*n)), s.card = n ∧
        numStableMatchings p ^ 3 ≤
          {z : Matching (2*n) × Matching (2*n) |
            IsStable q z.1 ∧ IsStable q z.2 ∧ ∀ i ∈ s, z.1 i = z.2 i}.ncard := by
  classical
  let e : (Fin 2 × Fin n) ≃ Fin (2*n) := finProdFinEquiv
  let used (i j : Fin n) := ∃ a : Matching n, IsStable p a ∧ a i = j
  let early (x y : Fin 2 × Fin n) := x.1 = y.1 ∧ used x.2 y.2
  -- For each cyclic difference, cross-copy pairs occupy the even offset.
  -- Unused same-copy pairs occupy the immediately following odd offset.
  let time (x y : Fin 2 × Fin n) :=
    n + 2 * (y.2 - x.2).val + (if x.1 = y.1 then 1 else 0)
  let f (x y : Fin 2 × Fin n) := if early x y then (p.manRank x.2 y.2).val else time x y
  let g (x y : Fin 2 × Fin n) :=
    if early x y then (p.womanRank y.2 x.2).rev.val else time x y
  have ht (x y : Fin 2 × Fin n) : n ≤ time x y := by dsimp [time]; omega
  have hbit {a b c : Fin 2} (h : (a = b) ↔ (a = c)) : b = c := by
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
  have htime {x y z : Fin 2 × Fin n} (h : time x y = time x z) : y = z := by
    simp only [time] at h
    have hd : y.2 - x.2 = z.2 - x.2 := Fin.ext (by split_ifs at h <;> omega)
    have hb : (x.1 = y.1) ↔ (x.1 = z.1) := by split_ifs at h <;> omega
    exact Prod.ext (hbit hb) (sub_left_inj.mp hd)
  have htime' {x y z : Fin 2 × Fin n} (h : time x y = time z y) : x = z := by
    simp only [time] at h
    have hd : y.2 - x.2 = y.2 - z.2 := Fin.ext (by split_ifs at h <;> omega)
    have hb : (y.1 = x.1) ↔ (y.1 = z.1) := by
      rw [eq_comm (a := y.1) (b := x.1), eq_comm (a := y.1) (b := z.1)]
      split_ifs at h <;> omega
    exact Prod.ext (hbit hb) (sub_right_inj.mp hd)
  have hf (x) : Function.Injective (f x) := by
    intro y z h
    simp only [f] at h
    split_ifs at h with hy hz hz
    · exact Prod.ext (hy.1.symm.trans hz.1) ((p.manRank x.2).injective (Fin.ext h))
    · exact False.elim (by have := (p.manRank x.2 y.2).isLt; have := ht x z; omega)
    · exact False.elim (by have := (p.manRank x.2 z.2).isLt; have := ht x y; omega)
    · exact htime h
  have hg (y) : Function.Injective (fun x => g x y) := by
    intro x z h
    simp only [g] at h
    split_ifs at h with hx hz hz
    · exact Prod.ext (hx.1.trans hz.1.symm) ((p.womanRank y.2).injective
        (Fin.rev_injective (Fin.ext h)))
    · exact False.elim (by have := (p.womanRank y.2 x.2).rev.isLt; have := ht z y; omega)
    · exact False.elim (by have := (p.womanRank y.2 z.2).rev.isLt; have := ht x y; omega)
    · exact htime' h
  obtain ⟨q, hm, hw⟩ := ranked e f g hf hg
  have hold (u : Fin 2 → {a : Matching n // IsStable p a}) :
      IsStable q (e.permCongr (Equiv.prodCongrRight fun i => (u i).val)) := by
    let v := Equiv.prodCongrRight fun i => (u i).val
    have hev (x : Fin 2 × Fin n) : early x (v x) :=
      ⟨rfl, (u x.1).val, (u x.1).property, rfl⟩
    apply stable_test e q v
    intro x z hm' hw'
    have ha := (hm _ _ _).mp hm'
    have hb := (hw _ _ _).mp hw'
    simp only [f, g, if_pos (hev x), if_pos (hev z)] at ha hb
    by_cases h : early x (v z)
    · rw [if_pos h] at ha hb
      obtain ⟨i, a⟩ := x
      obtain ⟨j, b⟩ := z
      have hij : i = j := h.1
      subst j
      change (p.manRank a ((u i).val b)).val < (p.manRank a ((u i).val a)).val at ha
      change (p.womanRank ((u i).val b) b).rev < (p.womanRank ((u i).val b) a).rev at hb
      apply (u i).property a ((u i).val b)
      exact ⟨fun eq => (ne_of_lt ha) (by rw [eq]), ha, by simpa using Fin.rev_lt_rev.mp hb⟩
    · rw [if_neg h] at ha
      have := ht x (v z)
      have := (p.manRank x.2 (v x).2).isLt
      omega
  -- A matching using two consecutive late scores is stable. An early
  -- candidate loses on the woman's side. A late blocker would need an
  -- integer strictly between the two scores.
  have hband (v : Equiv.Perm (Fin 2 × Fin n)) (t : ℕ)
      (hv : ∀ x, ¬early x (v x) ∧ t ≤ time x (v x) ∧ time x (v x) ≤ t+1) :
      IsStable q (e.permCongr v) := by
    apply stable_test e q v
    intro x z ha hb
    have hm' := (hm _ _ _).mp ha
    have hw' := (hw _ _ _).mp hb
    simp only [f, g, if_neg (hv x).1, if_neg (hv z).1] at hm' hw'
    by_cases h : early x (v z)
    · rw [if_pos h] at hw'
      have := ht z (v z)
      have := (p.womanRank (v z).2 x.2).rev.isLt
      omega
    · rw [if_neg h] at hm' hw'
      have := (hv x).2.2
      have := (hv z).2.1
      omega
  refine ⟨q, ?_, product_count p q e hold, triple_count p q e hold⟩
  intro m w
  obtain ⟨⟨i,a⟩, rfl⟩ := e.surjective m
  obtain ⟨⟨j,b⟩, rfl⟩ := e.surjective w
  by_cases h : early (i,a) (j,b)
  · obtain ⟨hi, u, hu, huv⟩ := h
    change i = j at hi
    subst j
    refine ⟨_, hold (fun _ => ⟨u, hu⟩), ?_⟩
    simp [Equiv.permCongr_apply, huv]
  · -- Use the same within-block translation everywhere. To attain a
    -- missing same-copy pair, keep the copy index at unused cells and
    -- interchange the two copies at the other cells.
    let d := b-a
    let switch (a' : Fin n) : Equiv.Perm (Fin 2) :=
      if i = j ∧ ¬used a' (a'+d) then Equiv.refl _ else Fin.revPerm
    let v : Equiv.Perm (Fin 2 × Fin n) := (Equiv.prodCongrLeft switch).trans
      ((Equiv.refl (Fin 2)).prodCongr (Equiv.addRight d))
    have hv (x : Fin 2 × Fin n) : v x = (switch x.2 x.1, x.2+d) := rfl
    have hrev (s : Fin 2) : s ≠ s.rev := by fin_cases s <;> decide
    have hs (x : Fin 2 × Fin n) : ¬ early x (v x) := by
      rw [hv]
      dsimp [early, switch]
      split_ifs with hh
      · exact fun he => hh.2 he.2
      · exact fun he => hrev x.1 he.1
    have hstable : IsStable q (e.permCongr v) := by
      apply hband v (n + 2*d.val)
      intro x
      refine ⟨hs x, ?_⟩
      simp only [time, hv, add_sub_cancel_left]
      split_ifs <;> omega
    refine ⟨_, hstable, ?_⟩
    simp only [Equiv.permCongr_apply, e.symm_apply_apply, hv]
    apply congrArg e
    have hd : a+d = b := by simp [d]
    apply Prod.ext _ hd
    dsimp [switch]
    rw [hd]
    by_cases hij : i = j
    · have hu : ¬used a b := fun hu => h ⟨hij, hu⟩
      simp [hij, hu]
    · simp only [hij, false_and, if_false, Fin.revPerm_apply]
      fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim (hij rfl)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/IrvingLeather.irving_leather_growth_rate.R1.lean#L44-L46 (via LTS Wiki)
lemma il_succ_succ (k : ℕ) :
    irvingLeatherCount (k + 1 + 1) =
      3 * irvingLeatherCount (k + 1) ^ 2 - 2 * irvingLeatherCount k ^ 4 := rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/IrvingLeather.irving_leather_growth_rate.R1.lean#L48-L65 (via LTS Wiki)
/-- `2 a_k^2 ≤ a_{k+1} ≤ 3 a_k^2`; in particular the truncated subtraction never truncates. -/
lemma il_bounds (k : ℕ) :
    1 ≤ irvingLeatherCount k ∧ 2 * irvingLeatherCount k ^ 2 ≤ irvingLeatherCount (k + 1) ∧
      irvingLeatherCount (k + 1) ≤ 3 * irvingLeatherCount k ^ 2 := by
  induction k with
  | zero => simp [irvingLeatherCount]
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have hy4 : 2 * irvingLeatherCount k ^ 4 ≤ irvingLeatherCount (k + 1) ^ 2 := by
      have : 2 * irvingLeatherCount k ^ 2 * (2 * irvingLeatherCount k ^ 2) ≤
          irvingLeatherCount (k + 1) * irvingLeatherCount (k + 1) := Nat.mul_le_mul h2 h2
      nlinarith
    refine ⟨by nlinarith, ?_, ?_⟩
    · rw [il_succ_succ]
      apply Nat.le_sub_of_add_le
      linarith
    · rw [il_succ_succ]
      exact Nat.sub_le _ _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/IrvingLeather.irving_leather_growth_rate.R1.lean#L67-L74 (via LTS Wiki)
lemma il_le_pow (k : ℕ) : 3 * irvingLeatherCount k ≤ 3 ^ (2 ^ k) := by
  induction k with
  | zero => simp [irvingLeatherCount]
  | succ k ih =>
    have h := (il_bounds k).2.2
    calc 3 * irvingLeatherCount (k + 1) ≤ (3 * irvingLeatherCount k) ^ 2 := by nlinarith
      _ ≤ (3 ^ (2 ^ k)) ^ 2 := Nat.pow_le_pow_left ih 2
      _ = 3 ^ (2 ^ (k + 1)) := by rw [← pow_mul, pow_succ]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/IrvingLeather.irving_leather_growth_rate.R1.lean#L76-L91 (via LTS Wiki)
lemma il_rpow_mono (k : ℕ) :
    (irvingLeatherCount k : ℝ) ^ (1 / (2 : ℝ) ^ k) ≤
      (irvingLeatherCount (k + 1) : ℝ) ^ (1 / (2 : ℝ) ^ (k + 1)) := by
  have hb := il_bounds k
  have h0 : (0 : ℝ) ≤ irvingLeatherCount k := Nat.cast_nonneg _
  have hsqN : irvingLeatherCount k ^ 2 ≤ irvingLeatherCount (k + 1) := by linarith [hb.2.1]
  have hsq : (irvingLeatherCount k : ℝ) ^ (2 : ℕ) ≤ irvingLeatherCount (k + 1) := by
    exact_mod_cast hsqN
  calc (irvingLeatherCount k : ℝ) ^ (1 / (2 : ℝ) ^ k)
      = ((irvingLeatherCount k : ℝ) ^ (2 : ℕ)) ^ (1 / (2 : ℝ) ^ (k + 1)) := by
        rw [← Real.rpow_natCast (irvingLeatherCount k : ℝ) 2, ← Real.rpow_mul h0]
        congr 1
        rw [pow_succ]
        push_cast
        field_simp
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hsq (by positivity)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/IrvingLeather.irving_leather_growth_rate.R1.lean#L93-L103 (via LTS Wiki)
lemma il_rpow_le_three (k : ℕ) :
    (irvingLeatherCount k : ℝ) ^ (1 / (2 : ℝ) ^ k) ≤ 3 := by
  have hN : irvingLeatherCount k ≤ 3 ^ (2 ^ k) := le_trans (by omega) (il_le_pow k)
  have hR : (irvingLeatherCount k : ℝ) ≤ (3 : ℝ) ^ (2 ^ k : ℕ) := by exact_mod_cast hN
  calc (irvingLeatherCount k : ℝ) ^ (1 / (2 : ℝ) ^ k)
      ≤ ((3 : ℝ) ^ (2 ^ k : ℕ)) ^ (1 / (2 : ℝ) ^ k) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hR (by positivity)
    _ = 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        push_cast
        rw [mul_one_div_cancel (by positivity), Real.rpow_one]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/IrvingLeather.irving_leather_growth_rate.R1.H3.R2.lean#L16-L50 (via LTS Wiki)
/-- A superadditive nonnegative log-count is controlled at every size by upper
bounds, with arbitrary slack in the rate, on an unbounded set of sizes. -/
theorem sparse_rate_bound (f : ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hf : ∀ n, 0 ≤ f n) (add : ∀ m n, f m + f n ≤ f (m+n))
    (sparse : ∀ ε : ℝ, 0 < ε → ∀ B : ℕ, ∃ N ≥ B, f N ≤ (c+ε)*N)
    (n : ℕ) (hn : 0 < n) : f n ≤ c*n := by
  by_contra! bad
  let ε := (f n-c*n)/(2*n)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hε : 0 < ε := div_pos (sub_pos.mpr bad) (by positivity)
  have gap : 0 < f n-(c+ε)*n := by
    have eq : ε*(2*n) = f n-c*n := div_mul_cancel₀ _ (by positivity)
    nlinarith
  obtain ⟨Q,hQ⟩ := exists_nat_gt ((c+ε)*n/(f n-(c+ε)*n))
  have debt := (div_lt_iff₀ gap).mp hQ
  obtain ⟨N,hN,upper⟩ := sparse ε hε (Q*n)
  let q := N/n
  let r := N%n
  have hq : Q ≤ q := (Nat.le_div_iff_mul_le hn).mpr hN
  have hr : r ≤ n := (Nat.mod_lt _ hn).le
  have decomp : q*n+r=N := by simpa [q,r,Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div N n
  have block (j : ℕ) : (j:ℝ)*f n ≤ f (j*n) := by
    induction j with
    | zero => simpa using hf 0
    | succ j ih =>
      rw [Nat.succ_mul,Nat.cast_succ,add_mul,one_mul]
      exact (add_le_add ih (le_refl (f n))).trans (add (j*n) n)
  have lower : (q:ℝ)*f n ≤ f N := by
    rw [← decomp]
    linarith [block q,add (q*n) r,hf r]
  have dec : (q:ℝ)*n+r=N := by exact_mod_cast decomp
  have qlarge := mul_le_mul_of_nonneg_right (show (Q:ℝ) ≤ q by exact_mod_cast hq) gap.le
  have rem := mul_le_mul_of_nonneg_left (show (r:ℝ) ≤ n by exact_mod_cast hr) (add_nonneg hc hε.le)
  rw [← dec] at upper
  nlinarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/IrvingLeather.irving_leather_growth_rate.R1.H3.R2.lean#L54-L60 (via LTS Wiki)
private theorem market_pos (n : ℕ) : 1 ≤ maxStableMatchings n := by
  classical
  let p : Profile n := ⟨fun _ => Equiv.refl _,fun _ => Equiv.refl _⟩
  have stab : IsStable p (Equiv.refl _) := fun m w h => lt_asymm (show w < m from h.2.1) h.2.2
  have inst : Nonempty {μ : Matching n // IsStable p μ} := ⟨⟨_,stab⟩⟩
  have hp : 0 < numStableMatchings p := Fintype.card_pos
  exact hp.trans_le (Finset.le_sup (f := fun q => numStableMatchings q) (Finset.mem_univ p))

/-- All fixed-parameter tests in the collision hypothesis use only integers. -/
theorem slack_iff {r : ℕ} (hr : 0 < r) (n x a b : ℕ) :
    (x^2)^r ≤ 2^n * (a * b)^r ↔ (x:ℝ)^2 ≤
      Real.exp (Real.log 2 / r * n) * a * b := by
  have hr' : (r:ℝ) ≠ 0 := by positivity
  have he : Real.exp (Real.log 2 / r * n)^r = (2:ℝ)^n := by
    rw [← Real.exp_nat_mul, show (r:ℝ) * (Real.log 2 / r * n) = n * Real.log 2 by field_simp,
      Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ) < 2)]
  rw [mul_assoc (Real.exp _), ← pow_le_pow_iff_left₀ (by positivity : (0:ℝ) ≤ (x:ℝ)^2)
    (by positivity) hr.ne', mul_pow (Real.exp _) _ r, he]
  exact_mod_cast Iff.rfl

private theorem cancel_square {x y : ℝ} (hy : 0 ≤ y) (h : x^2 ≤ y*x) : x ≤ y := by
  by_contra! hxy
  have hpos := lt_of_le_of_lt hy hxy
  nlinarith [mul_lt_mul_of_pos_right hxy hpos]

/-- A finite comparison of competition sizes. If the square of every fully
supported count at size 2n is at most B times one witness's agreement count,
then the unrestricted maximum at size n is at most B. -/
theorem from_agreement {n : ℕ} [NeZero n] (B : ℝ) (hB : 0 ≤ B)
    (q : Profile (2*n)) (s : Finset (Fin (2*n))) (hs : s.card = n)
    (hq : ∀ i j, ∃ a : Matching (2*n), IsStable q a ∧ a i = j)
    (h : ∀ p : Profile (2*n), (∀ i j, ∃ a : Matching (2*n), IsStable p a ∧ a i = j) →
      (numStableMatchings p : ℝ)^2 ≤ B *
        ({z : Matching (2*n) × Matching (2*n) |
          IsStable q z.1 ∧ IsStable q z.2 ∧ ∀ i ∈ s, z.1 i = z.2 i}.ncard : ℝ)) :
    (maxStableMatchings n : ℝ) ≤ B := by
  have bound (p : Profile (2*n)) (hp : ∀ i j, ∃ a : Matching (2*n), IsStable p a ∧ a i = j) :
      (numStableMatchings p : ℝ)^2 ≤ B * maxStableMatchings n * numStableMatchings q := by
    have hc := agreement_bound q s
    rw [show 2*n - s.card = n by omega, Nat.mul_comm (numStableMatchings q) (maxStableMatchings n)] at hc
    rw [mul_assoc]
    exact (h p hp).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hc) hB)
  have hbm : 0 ≤ B * maxStableMatchings n := by positivity
  have hq' := cancel_square hbm (bound q hq)
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Profile n))
    Finset.univ_nonempty (fun p => numStableMatchings p)
  change maxStableMatchings n = numStableMatchings a at ha
  obtain ⟨p,hp,hm,_⟩ := saturate_agreement a
  have hm' : (maxStableMatchings n : ℝ)^2 ≤ numStableMatchings p := by
    rw [ha]
    exact_mod_cast hm
  apply cancel_square hB
  apply hm'.trans
  have hh := (bound p hp).trans (mul_le_mul_of_nonneg_left hq' hbm)
  by_contra! ht
  nlinarith [mul_pos (sub_pos.mpr ht) (add_pos_of_pos_of_nonneg (hbm.trans_lt ht) hbm)]

/-- The new finite estimate gives the sparse logarithmic bound used in R1.H3.R2. -/
theorem sparse_from_agreement (h : H3) (ε : ℝ) (he : 0 < ε) (B : ℕ) :
    ∃ k : ℕ, B ≤ 2^k ∧ Real.log (maxStableMatchings (2^k) : ℝ) ≤
      Real.log (irvingLeatherCount k : ℝ) + ε*(2:ℝ)^k := by
  obtain ⟨r,hr⟩ := exists_nat_gt (Real.log 2 / ε)
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hr' : (0:ℝ) < r := (div_pos hl he).trans hr
  have hnr : 0 < r := by exact_mod_cast hr'
  have hsmall : Real.log 2 / (r:ℝ) ≤ ε := by
    rw [div_le_iff₀ hr', mul_comm]
    exact ((div_lt_iff₀ he).mp hr).le
  obtain ⟨k,hk,q,s,hs,hq,ineq⟩ := h r hnr B
  have hk' : B ≤ 2^k := hk.trans (Nat.lt_two_pow_self).le
  have hp : (0:ℝ) < maxStableMatchings (2^k) := by exact_mod_cast market_pos (2^k)
  have ha : (0:ℝ) < irvingLeatherCount k := by exact_mod_cast (il_bounds k).1
  have le := from_agreement (n := 2^k)
    (Real.exp (Real.log 2 / r * ((2^k : ℕ) : ℝ)) * irvingLeatherCount k)
    (by positivity) q s hs hq (fun p hp => (slack_iff hnr _ _ _ _).mp (ineq p hp))
  have hd := Real.log_le_log hp le
  rw [Real.log_mul (Real.exp_pos _).ne' ha.ne', Real.log_exp, add_comm] at hd
  push_cast at hd
  exact ⟨k, hk', hd.trans (add_le_add_right (mul_le_mul_of_nonneg_right hsmall
    (by positivity)) _)⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/IrvingLeather.irving_leather_growth_rate.R1.H3.R2.lean#L63-L89 (via LTS Wiki)
theorem rate_bound (blocks : H1) (agreements : H3) (n : ℕ) :
    (maxStableMatchings (n+1) : ℝ) ^ (1 / ((n : ℝ) + 1)) ≤
      ⨆ k : ℕ, (irvingLeatherCount k : ℝ) ^ (1 / (2 : ℝ) ^ k) := by
  have near := sparse_from_agreement agreements
  let c := ⨆ k : ℕ, (irvingLeatherCount k : ℝ) ^ (1/(2:ℝ)^k)
  have bdd : BddAbove (Set.range (fun k : ℕ => (irvingLeatherCount k : ℝ) ^ (1/(2:ℝ)^k))) :=
    ⟨3, by rintro _ ⟨k,rfl⟩; exact il_rpow_le_three k⟩
  have at_k (k : ℕ) : (irvingLeatherCount k : ℝ) ^ (1/(2:ℝ)^k) ≤ c := le_ciSup bdd k
  have c1 : 1 ≤ c := by simpa [irvingLeatherCount] using at_k 0
  have pos (j : ℕ) : (0:ℝ) < maxStableMatchings j := by exact_mod_cast market_pos j
  let f := fun j : ℕ => Real.log (maxStableMatchings j : ℝ)
  have add (i j : ℕ) : f i + f j ≤ f (i+j) := by
    have h := Real.log_le_log (mul_pos (pos i) (pos j)) (show
      (maxStableMatchings i : ℝ)*maxStableMatchings j ≤ maxStableMatchings (i+j) by exact_mod_cast blocks i j)
    simpa [f,Real.log_mul (pos i).ne' (pos j).ne'] using h
  have sparse (ε : ℝ) (he : 0 < ε) (B : ℕ) : ∃ N ≥ B, f N ≤ (Real.log c+ε)*N := by
    obtain ⟨k,hk,upper⟩ := near ε he B
    have pk : (0:ℝ) < irvingLeatherCount k := by exact_mod_cast (il_bounds k).1
    have t := Real.log_le_log (Real.rpow_pos_of_pos pk _) (at_k k)
    rw [Real.log_rpow pk,one_div,← div_eq_inv_mul] at t
    have v := (div_le_iff₀ (by positivity)).mp t
    refine ⟨2^k,hk,?_⟩
    dsimp [f]; push_cast; linarith
  have rate := sparse_rate_bound f (Real.log c) (Real.log_nonneg c1)
    (fun j => Real.log_nonneg (by exact_mod_cast market_pos j)) add sparse (n+1) (by omega)
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos (pos (n+1)) _) (lt_of_lt_of_le zero_lt_one c1)).mp
  rw [Real.log_rpow (pos (n+1)),one_div,← div_eq_inv_mul]
  apply (div_le_iff₀ (by positivity)).mpr
  simpa [f] using rate

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/IrvingLeather.irving_leather_growth_rate.R1.lean#L105-L210 (via LTS Wiki)
theorem main : H1 → H2 → H3 → type_of% @IrvingLeather.irving_leather_growth_rate := by
  intro h1 h2 h
  have h3 := rate_bound h1 h
  -- The Irving–Leather sequence converges to its supremum `c`.
  have hmono : Monotone (fun k : ℕ => (irvingLeatherCount k : ℝ) ^ (1 / (2 : ℝ) ^ k)) :=
    monotone_nat_of_le_succ il_rpow_mono
  have hbdd : BddAbove (Set.range
      (fun k : ℕ => (irvingLeatherCount k : ℝ) ^ (1 / (2 : ℝ) ^ k))) :=
    ⟨3, by rintro _ ⟨k, rfl⟩; exact il_rpow_le_three k⟩
  set c : ℝ := ⨆ k : ℕ, (irvingLeatherCount k : ℝ) ^ (1 / (2 : ℝ) ^ k) with hc
  have hxc : Tendsto (fun k : ℕ => (irvingLeatherCount k : ℝ) ^ (1 / (2 : ℝ) ^ k))
      atTop (𝓝 c) := tendsto_atTop_ciSup hmono hbdd
  have hx_le : ∀ k : ℕ, (irvingLeatherCount k : ℝ) ^ (1 / (2 : ℝ) ^ k) ≤ c :=
    fun k => le_ciSup hbdd k
  have hc1 : 1 ≤ c := by simpa [irvingLeatherCount] using hx_le 0
  have hcpos : 0 < c := by linarith
  refine ⟨c, ?_, hxc⟩
  -- Basic facts on `M`.
  have hM1 : 1 ≤ maxStableMatchings 1 := by simpa [irvingLeatherCount] using h2 0
  have hMpos : ∀ n : ℕ, 1 ≤ maxStableMatchings (n + 1) := by
    intro n
    induction n with
    | zero => exact hM1
    | succ n ih =>
      have := h1 (n + 1) 1
      nlinarith
  have hM0 : maxStableMatchings 0 ≤ 1 := by
    have := h1 0 1
    simp only [zero_add] at this
    nlinarith
  have hlog0 : Real.log (maxStableMatchings 0 : ℝ) ≤ 0 :=
    Real.log_nonpos (Nat.cast_nonneg _) (by exact_mod_cast hM0)
  -- Fekete's lemma for `u n = - log M(n)`.
  have hsub : Subadditive (fun n : ℕ => -Real.log (maxStableMatchings n : ℝ)) := by
    intro m n
    show -Real.log (maxStableMatchings (m + n) : ℝ) ≤
      -Real.log (maxStableMatchings m : ℝ) + -Real.log (maxStableMatchings n : ℝ)
    rcases m with _ | m
    · simp only [zero_add]; linarith
    rcases n with _ | n
    · simp only [add_zero]; linarith
    have hp1 : (0 : ℝ) < maxStableMatchings (m + 1) := by exact_mod_cast hMpos m
    have hp2 : (0 : ℝ) < maxStableMatchings (n + 1) := by exact_mod_cast hMpos n
    have hle : ((maxStableMatchings (m + 1) : ℝ)) * maxStableMatchings (n + 1) ≤
        maxStableMatchings (m + 1 + (n + 1)) := by exact_mod_cast h1 (m + 1) (n + 1)
    have := Real.log_le_log (mul_pos hp1 hp2) hle
    rw [Real.log_mul hp1.ne' hp2.ne'] at this
    linarith
  -- From H3: log M(n) / n ≤ log c.
  have hlogM : ∀ n : ℕ, Real.log (maxStableMatchings n : ℝ) / n ≤ Real.log c := by
    intro n
    rcases n with _ | n
    · simp only [CharP.cast_eq_zero, div_zero]; exact Real.log_nonneg hc1
    have hp : (0 : ℝ) < maxStableMatchings (n + 1) := by exact_mod_cast hMpos n
    have := Real.log_le_log (Real.rpow_pos_of_pos hp _) (h3 n)
    rw [Real.log_rpow hp] at this
    push_cast
    rw [div_eq_mul_one_div, mul_comm]
    exact this
  have hbddF : BddBelow (Set.range
      (fun n : ℕ => (-Real.log (maxStableMatchings n : ℝ)) / n)) := by
    refine ⟨-Real.log c, ?_⟩
    rintro _ ⟨n, rfl⟩
    have := hlogM n
    simp only [neg_div]
    linarith
  have hF := hsub.tendsto_lim hbddF
  have hg : Tendsto (fun n : ℕ => Real.log (maxStableMatchings n : ℝ) / n) atTop
      (𝓝 (-hsub.lim)) := by
    have := hF.neg
    refine this.congr (fun n => ?_)
    simp only [neg_div, neg_neg]
  -- Identify the limit along `n = 2 ^ k`.
  have hg2 : Tendsto (fun k : ℕ => Real.log (maxStableMatchings (2 ^ k) : ℝ) / ((2 ^ k : ℕ) : ℝ))
      atTop (𝓝 (-hsub.lim)) :=
    hg.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have hlogx : Tendsto (fun k : ℕ => Real.log ((irvingLeatherCount k : ℝ) ^ (1 / (2 : ℝ) ^ k)))
      atTop (𝓝 (Real.log c)) :=
    (Real.continuousAt_log hcpos.ne').tendsto.comp hxc
  have hg2' : Tendsto (fun k : ℕ => Real.log (maxStableMatchings (2 ^ k) : ℝ) / ((2 ^ k : ℕ) : ℝ))
      atTop (𝓝 (Real.log c)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlogx tendsto_const_nhds (fun k => ?_)
      (fun k => hlogM (2 ^ k))
    have ha : (0 : ℝ) < irvingLeatherCount k := by exact_mod_cast (il_bounds k).1
    have hle : (irvingLeatherCount k : ℝ) ≤ maxStableMatchings (2 ^ k) := by exact_mod_cast h2 k
    show Real.log ((irvingLeatherCount k : ℝ) ^ (1 / (2 : ℝ) ^ k)) ≤
      Real.log (maxStableMatchings (2 ^ k) : ℝ) / ((2 ^ k : ℕ) : ℝ)
    rw [Real.log_rpow ha]
    push_cast
    have h2k : (0 : ℝ) < 2 ^ k := by positivity
    rw [le_div_iff₀ h2k]
    have hl := Real.log_le_log ha hle
    have he : 1 / (2 : ℝ) ^ k * Real.log (irvingLeatherCount k : ℝ) * 2 ^ k =
        Real.log (irvingLeatherCount k : ℝ) := by field_simp
    nlinarith [hl, he, h2k]
  have hL : -hsub.lim = Real.log c := tendsto_nhds_unique hg2 hg2'
  rw [hL] at hg
  -- Conclude for `M(n+1) ^ (1/(n+1))`.
  have hg' := (Real.continuous_exp.tendsto _).comp (hg.comp (tendsto_add_atTop_nat 1))
  rw [Real.exp_log hcpos] at hg'
  refine hg'.congr (fun n => ?_)
  have hp : (0 : ℝ) < maxStableMatchings (n + 1) := by exact_mod_cast hMpos n
  simp only [Function.comp_apply]
  rw [Real.rpow_eq_pow, Real.rpow_def_of_pos hp]
  congr 1
  push_cast
  ring

/-- Conversely, the growth conjecture supplies agreement witnesses. This shows
that restricting the search to these second moments loses no asymptotic sharpness. -/
theorem agreement_of_growth (h : type_of% @IrvingLeather.irving_leather_growth_rate) : H3 := by
  obtain ⟨c, hm, ha⟩ := h
  have hc : 1 ≤ c := by
    apply ge_of_tendsto ha
    filter_upwards with k
    exact Real.one_le_rpow (by exact_mod_cast (il_bounds k).1) (by positivity)
  let f (n : ℕ) := (maxStableMatchings n : ℝ) ^ (1 / (n : ℝ))
  have hF : Tendsto f atTop (𝓝 c) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    simpa [f, Real.rpow_eq_pow] using hm
  have hD : Tendsto (fun k : ℕ => f (2^k)) atTop (𝓝 c) :=
    hF.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have hE : Tendsto (fun k : ℕ => f (2*2^k)) atTop (𝓝 c) := by
    simpa [Function.comp_def, pow_succ'] using hD.comp (tendsto_add_atTop_nat 1)
  intro r hr K
  let ε := Real.log 2 / (r:ℝ)
  have he : 0 < ε := div_pos (Real.log_pos one_lt_two) (by positivity)
  have gap : c^4 < Real.exp ε * c * c^3 := by
    rw [mul_assoc, ← pow_succ']
    exact lt_mul_of_one_lt_left (by positivity) (Real.one_lt_exp_iff.mpr he)
  have ev := (hE.pow 4).eventually_lt ((ha.const_mul (Real.exp ε)).mul (hD.pow 3)) gap
  obtain ⟨k,hk,ineq⟩ := ((eventually_ge_atTop K).and ev).exists
  let n := 2 ^ k
  have hn : n ≠ 0 := by positivity
  have hf (j : ℕ) (hj : j ≠ 0) : f j ^ j = maxStableMatchings j := by
    unfold f
    rw [one_div]
    exact Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) hj
  have hA : ((irvingLeatherCount k : ℝ) ^ (1/(2:ℝ)^k)) ^ n = irvingLeatherCount k := by
    have en : (2:ℝ)^k = (n:ℝ) := by simp [n]
    rw [en, one_div, Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) hn]
  have upper : (maxStableMatchings (2*n) : ℝ)^2 ≤
      Real.exp (ε*n) * irvingLeatherCount k * (maxStableMatchings n : ℝ)^3 := by
    change f (2*n)^4 < Real.exp ε * ((irvingLeatherCount k : ℝ) ^ (1/(2:ℝ)^k)) * f n ^ 3 at ineq
    have step := pow_le_pow_left₀ (by positivity) ineq.le n
    rw [mul_pow, mul_pow, hA, ← Real.exp_nat_mul, mul_comm (n:ℝ) ε,
      ← pow_mul, show 4*n = 2*n*2 by omega, pow_mul, hf _ (by positivity),
      ← pow_mul, Nat.mul_comm 3 n, pow_mul, hf n hn] at step
    exact step
  obtain ⟨a, _, ha'⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Profile n))
    Finset.univ_nonempty (fun p => numStableMatchings p)
  change maxStableMatchings n = numStableMatchings a at ha'
  let _ : NeZero n := ⟨hn⟩
  obtain ⟨q,hq,_,s,hs,lower⟩ := saturate_agreement a
  refine ⟨k,hk,q,s,hs,hq,?_⟩
  intro p _
  apply (slack_iff hr n _ _ _).mpr
  have hp : numStableMatchings p ≤ maxStableMatchings (2*n) :=
    Finset.le_sup (f := fun u => numStableMatchings u) (Finset.mem_univ p)
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (show (numStableMatchings p : ℝ) ≤
    maxStableMatchings (2*n) by exact_mod_cast hp) 2).trans (upper.trans ?_)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [ha']
  exact_mod_cast lower

end OMA.R_IrvingLeather_irving_leather_growth_rate_R2
