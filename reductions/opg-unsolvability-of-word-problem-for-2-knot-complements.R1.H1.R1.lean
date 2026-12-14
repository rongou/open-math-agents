import OMAReductions.R_opg_unsolvability_of_word_problem_for_2_knot_complements_R1

-- Reduction opg-unsolvability-of-word-problem-for-2-knot-complements.R1.H1.R1 of step opg-unsolvability-of-word-problem-for-2-knot-complements.R1.H1
-- Credit: @Eloitor

namespace OMA.R_opg_unsolvability_of_word_problem_for_2_knot_complements_R1_H1_R1

/-!
## A closure criterion for star presentations

Take a star with root t and leaves xᵢ. Write aᵢ = xᵢ t⁻¹ and label edge i by
uᵢ(a). Its relation is exactly t uᵢ(a) t⁻¹ = uᵢ(a) aᵢ. Thus conjugation by t
identifies two substitutions U and V on the free group on the aᵢ.

The lemmas star_kernel and finite_stages below are unconditional. They
characterize vanishing of a word in the aᵢ by iterating a single operation
on normal subgroups, starting at the identity subgroup. The nontrivial
direction uses the HNN embedding theorem to separate a surviving word.

This suggests a sufficient approach to the construction. First encode
halting by finite string rewriting. Then implement rewriting in this
closure process, using a fixed commutator test on the input word. The
second step is an open simulation problem. The translation from such a
test to the required list of signed tree generators is primitive recursive.
-/

/- A finite string rewriting problem with a fixed target word. Each rule
can be used in either direction, in any left and right context. -/
def H1 : Prop :=
  ∃ (k : ℕ) (rules : Finset (List (Fin k) × List (Fin k))) (goal : List (Fin k))
    (input : Nat.Partrec.Code → List (Fin k)), Computable input ∧
    ∀ c, (Nat.Partrec.Code.eval c 0).Dom ↔
      Relation.EqvGen (fun x y ↦ ∃ l r a b, (a, b) ∈ rules ∧
        x = l ++ a ++ r ∧ y = l ++ b ++ r) (input c) goal

/- The algebraic simulation problem. The only closure rule beyond normality
identifies the inverse images under a pair of free group substitutions.
Each letter gets a fixed group word. Reading a string gives a conjugator
for a commutation test against a second fixed element. -/
def H2 : Prop :=
  ∀ (k : ℕ) (rules : Finset (List (Fin k) × List (Fin k))) (goal : List (Fin k)),
  ∃ (m : ℕ) (u : Fin m → FreeGroup (Fin m)) (g : Fin k → FreeGroup (Fin m))
    (a b : FreeGroup (Fin m)), ∀ w : List (Fin k),
      Relation.EqvGen (fun x y ↦ ∃ l r s t, (s, t) ∈ rules ∧
        x = l ++ s ++ r ∧ y = l ++ t ++ r) w goal ↔
      let U := FreeGroup.lift u
      let V := FreeGroup.lift (fun i ↦ u i * FreeGroup.of i)
      let step := fun N : Subgroup (FreeGroup (Fin m)) ↦ Subgroup.normalClosure
        {x | x ∈ N ∨ ∃ y, (U y ∈ N ∧ x = V y) ∨ (V y ∈ N ∧ x = U y)}
      let p := (w.map g).prod
      let q := p * a * p⁻¹
      ∃ n : ℕ, q * b * (b * q)⁻¹ ∈ step^[n] ⊥

lemma equal_kernels_equiv {F G : Type} [Group F] [Group G] (u v : F →* G)
    (h : u.ker = v.ker) :
    ∃ e : u.range ≃* v.range, ∀ g, e (u.rangeRestrict g) = v.rangeRestrict g := by
  let a := QuotientGroup.quotientKerEquivRange u
  let b := QuotientGroup.quotientKerEquivRange v
  let j := QuotientGroup.quotientMulEquivOfEq h
  refine ⟨a.symm.trans (j.trans b), fun g ↦ ?_⟩
  change b (j (a.symm (a (QuotientGroup.mk g)))) = _
  rw [a.symm_apply_apply]
  rfl

lemma conjugate_kernels {F G : Type} [Group F] [Group G] (u v : F →* G)
    (t : G) (h : ∀ g, t * u g = v g * t) : u.ker = v.ker := by
  ext g
  simp only [MonoidHom.mem_ker]
  constructor
  · intro hu
    apply mul_right_cancel (b := t)
    rw [← h g, hu, mul_one, one_mul]
  · intro hv
    apply mul_left_cancel (a := t)
    rw [h g, hv, one_mul, mul_one]

lemma substitute_words {m n : ℕ} (a : FreeGroup (Fin m) →* FreeGroup (Fin n)) :
    ∃ f : List (Fin m × Bool) → List (Fin n × Bool), Primrec f ∧
      ∀ w, FreeGroup.mk (f w) = a (FreeGroup.mk w) := by
  let s := fun x ↦ (a (FreeGroup.mk [x])).toWord
  refine ⟨fun w ↦ w.flatMap s,
    Primrec.list_flatMap Primrec.id ((Primrec.dom_finite s).comp₂ Primrec₂.right), ?_⟩
  intro w
  induction w with
  | nil => exact (map_one a).symm
  | cons x w ih =>
    change FreeGroup.mk (s x ++ w.flatMap s) = _
    have hx : FreeGroup.mk (s x) = a (FreeGroup.mk [x]) := FreeGroup.mk_toWord
    rw [← FreeGroup.mul_mk, hx, ih, ← map_mul, FreeGroup.mul_mk]
    rfl

lemma commutation_words {k m : ℕ} (g : Fin k → FreeGroup (Fin m))
    (a b : FreeGroup (Fin m)) :
    ∃ f : List (Fin k) → List (Fin m × Bool), Primrec f ∧
      ∀ w, let p := (w.map g).prod
           let q := p * a * p⁻¹
           FreeGroup.mk (f w) = q * b * (b * q)⁻¹ := by
  let letters := fun i ↦ (g i).toWord
  let P := fun w : List (Fin k) ↦ w.flatMap letters
  let Q := fun w ↦ P w ++ a.toWord ++ FreeGroup.invRev (P w)
  have hp : Primrec P :=
    Primrec.list_flatMap Primrec.id ((Primrec.dom_finite letters).comp₂ Primrec₂.right)
  have hi : Primrec (@FreeGroup.invRev (Fin m)) :=
    Primrec.list_reverse.comp (Primrec.list_map Primrec.id
      ((Primrec.dom_finite (fun x : Fin m × Bool ↦ (x.1, !x.2))).comp₂ Primrec₂.right))
  have hq : Primrec Q :=
    Primrec.list_append.comp (Primrec.list_append.comp hp (Primrec.const a.toWord)) (hi.comp hp)
  refine ⟨fun w ↦ Q w ++ b.toWord ++ FreeGroup.invRev (b.toWord ++ Q w),
    Primrec.list_append.comp (Primrec.list_append.comp hq (Primrec.const b.toWord))
      (hi.comp (Primrec.list_append.comp (Primrec.const b.toWord) hq)), ?_⟩
  have he (w : List (Fin k)) : FreeGroup.mk (P w) = (w.map g).prod := by
    induction w with
    | nil => rfl
    | cons i w ih =>
      change FreeGroup.mk (letters i ++ P w) = _
      rw [← FreeGroup.mul_mk, ih, List.map_cons, List.prod_cons]
      rw [show FreeGroup.mk (letters i) = g i from FreeGroup.mk_toWord]
  intro w
  simp only [Q, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk, he, FreeGroup.mk_toWord]

/-- For a pair of substitutions, close the identity subgroup under normal
consequences and under moving an equation across the pair in either direction.
Every consequence in the least compatible normal subgroup appears at a finite stage. -/
lemma finite_stages {F : Type} [Group F] (U V : F →* F) (z : F) :
    let step := fun N : Subgroup F ↦ Subgroup.normalClosure
      {x | x ∈ N ∨ ∃ y, (U y ∈ N ∧ x = V y) ∨ (V y ∈ N ∧ x = U y)}
    (∃ n : ℕ, z ∈ step^[n] ⊥) ↔
      ∀ N : Subgroup F, N.Normal → (∀ y, U y ∈ N ↔ V y ∈ N) → z ∈ N := by
  intro step
  let S := fun n : ℕ ↦ step^[n] (⊥ : Subgroup F)
  have succ (n : ℕ) : S (n+1) = step (S n) := Function.iterate_succ_apply' step n _
  constructor
  · rintro ⟨n, hn⟩ N hN h
    have le (i : ℕ) : S i ≤ N := by
      induction i with
      | zero => exact bot_le
      | succ i ih =>
        rw [succ]
        apply Subgroup.normalClosure_le_normal
        rintro x (hx | ⟨y, (⟨hy, rfl⟩ | ⟨hy, rfl⟩)⟩)
        · exact ih hx
        · exact (h y).mp (ih hy)
        · exact (h y).mpr (ih hy)
    exact le n hn
  · intro h
    have mon : Monotone S := by
      apply monotone_nat_of_le_succ
      intro i
      rw [succ]
      exact fun _ hx ↦ Subgroup.subset_normalClosure (Or.inl hx)
    have normal (i : ℕ) : (S i).Normal := by
      cases i with
      | zero => exact inferInstanceAs (⊥ : Subgroup F).Normal
      | succ i =>
        rw [succ]
        unfold step
        infer_instance
    have mem (x : F) : x ∈ iSup S ↔ ∃ n, x ∈ S n :=
      Subgroup.mem_iSup_of_directed mon.directed_le
    apply (mem z).mp
    apply h _ inferInstance
    intro y
    rw [mem, mem]
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨i+1, ?_⟩
      rw [succ]
      exact Subgroup.subset_normalClosure (Or.inr ⟨y, Or.inl ⟨hi, rfl⟩⟩)
    · rintro ⟨i, hi⟩
      refine ⟨i+1, ?_⟩
      rw [succ]
      exact Subgroup.subset_normalClosure (Or.inr ⟨y, Or.inr ⟨hi, rfl⟩⟩)

/-- The kernel on the differences of the leaves and root is the least normal
subgroup with equal inverse images under the two substitutions. -/
lemma star_kernel {m : ℕ} (u : Fin m → FreeGroup (Fin m)) (z : FreeGroup (Fin m)) :
    let U := FreeGroup.lift u
    let V := FreeGroup.lift (fun i ↦ u i * FreeGroup.of i)
    let D := FreeGroup.lift (fun i : Fin m ↦
      FreeGroup.of i.succ * (FreeGroup.of (0 : Fin (m+1)))⁻¹)
    let R := Set.range (fun i : Fin m ↦
      FreeGroup.of 0 * D (u i) * (D (u i) * FreeGroup.of i.succ)⁻¹)
    PresentedGroup.mk R (D z) = 1 ↔
      ∀ N : Subgroup (FreeGroup (Fin m)), N.Normal →
        (∀ y, U y ∈ N ↔ V y ∈ N) → z ∈ N := by
  intro U V D R
  let q := PresentedGroup.mk R
  let d := q.comp D
  let t := q (FreeGroup.of 0)
  constructor
  · intro hz N hN hn
    let p := QuotientGroup.mk' N
    have hk : (p.comp U).ker = (p.comp V).ker := by
      ext y
      simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, p, QuotientGroup.mk'_apply,
        QuotientGroup.eq_one_iff]
      exact hn y
    obtain ⟨e, he⟩ := equal_kernels_equiv _ _ hk
    let K := HNNExtension (FreeGroup (Fin m) ⧸ N) (p.comp U).range (p.comp V).range e
    let j : (FreeGroup (Fin m) ⧸ N) →* K := HNNExtension.of
    let s : K := HNNExtension.t
    have hs (y : FreeGroup (Fin m)) : s * j (p (U y)) = j (p (V y)) * s := by
      have hh := HNNExtension.t_mul_of (φ := e) ((p.comp U).rangeRestrict y)
      rw [he] at hh
      exact hh
    let b : Fin (m+1) → K := Fin.cases (motive := fun _ ↦ K) s (fun i ↦ j (p (FreeGroup.of i)) * s)
    have hd : (FreeGroup.lift b).comp D = j.comp p := by
      apply FreeGroup.ext_hom
      intro i
      simp [D, b]
    have hD (y : FreeGroup (Fin m)) : FreeGroup.lift b (D y) = j (p y) :=
      DFunLike.congr_fun hd y
    have hb : ∀ r ∈ R, FreeGroup.lift b r = 1 := by
      rintro _ ⟨i, rfl⟩
      have h := hs (FreeGroup.of i)
      simp only [U, V, FreeGroup.lift_apply_of, map_mul, mul_assoc] at h
      rw [map_mul, map_inv, map_mul, map_mul, hD, FreeGroup.lift_apply_of,
        FreeGroup.lift_apply_of, mul_inv_eq_one]
      exact h
    have hz' : j (p z) = 1 :=
      (hD z).symm.trans (PresentedGroup.to_group_eq_one_of_mem_closure hb _
        (PresentedGroup.mk_eq_one_iff.mp hz))
    have hj : Function.Injective j := HNNExtension.of_injective e
    exact (QuotientGroup.eq_one_iff (N := N) z).mp (hj (hz'.trans (map_one j).symm))
  · intro hall
    have ht : (MulAut.conj t).toMonoidHom.comp (d.comp U) = d.comp V := by
      apply FreeGroup.ext_hom
      intro i
      have h : t * d (u i) = d (u i) * q (FreeGroup.of i.succ) := by
        have hr : FreeGroup.of 0 * D (u i) * (D (u i) * FreeGroup.of i.succ)⁻¹ ∈ R :=
          ⟨i, rfl⟩
        have hq := PresentedGroup.mk_eq_mk_of_mul_inv_mem hr
        rw [map_mul, map_mul] at hq
        exact hq
      change t * d (U (FreeGroup.of i)) * t⁻¹ = d (V (FreeGroup.of i))
      simp only [U, V, FreeGroup.lift_apply_of, map_mul, h, mul_assoc]
      simp [d, D, t]
    have hc (y : FreeGroup (Fin m)) : t * d.comp U y = d.comp V y * t := by
      rw [← ht]
      change t * d.comp U y = t * d.comp U y * t⁻¹ * t
      group
    have hk := conjugate_kernels _ _ t hc
    exact hall d.ker inferInstance (fun y ↦ show y ∈ (d.comp U).ker ↔ y ∈ (d.comp V).ker by rw [hk])

theorem main : H1 → H2 → OMA.R_opg_unsolvability_of_word_problem_for_2_knot_complements_R1.H1 := by
  rintro ⟨k, rules, goal, input, hc, hinput⟩ hsim
  obtain ⟨m, u, g, a, b, hg⟩ := hsim k rules goal
  let D := FreeGroup.lift (fun i : Fin m ↦
    FreeGroup.of i.succ * (FreeGroup.of (0 : Fin (m+1)))⁻¹)
  obtain ⟨f, hf, he⟩ := commutation_words g a b
  obtain ⟨s, hs, hd⟩ := substitute_words D
  refine ⟨m, fun _ ↦ 0, fun i ↦ D (u i), fun _ ↦ Fin.zero_le _,
    s ∘ f ∘ input, hs.to_comp.comp (hf.to_comp.comp hc), ?_⟩
  intro c
  simp only [Function.comp_apply, hd, he]
  let U := FreeGroup.lift u
  let V := FreeGroup.lift (fun i ↦ u i * FreeGroup.of i)
  exact (hinput c).trans ((hg (input c)).trans
    ((finite_stages U V _).trans (star_kernel u _).symm))

end OMA.R_opg_unsolvability_of_word_problem_for_2_knot_complements_R1_H1_R1

