import OMAStatements.S_mo_404976
import Mathlib

/-!
Bjorner's theorem: the right weak order is containment of left inversion sets.
The forward direction is the subadditivity of the length.  For the converse we prove the strong
exchange property (every left inversion of `π ω`, `ω` reduced, occurs in the left inversion
sequence of `ω`) with the Bjorner-Brenti permutation representation of `W` on `W × ZMod 2`
(`s` acts by `(t, e) ↦ (s t s, e + [t = s])`), and then argue by induction on a reduced word of `u`.
-/

open CoxeterSystem in
theorem OMA.solution : type_of% @OMA.S_mo_404976.main := by
  intro B W _ M cs u w
  classical
  -- the involutions
  have hinv : ∀ i : B, Function.Involutive (fun x : W × ZMod 2 =>
      ((cs.simple i * x.1 * cs.simple i, x.2 + if x.1 = cs.simple i then 1 else 0) : W × ZMod 2)) := by
    intro i
    rintro ⟨a, e⟩
    have h1 : cs.simple i * (cs.simple i * a * cs.simple i) * cs.simple i = a := by
      simp only [mul_assoc, cs.simple_mul_simple_self, mul_one, cs.simple_mul_simple_cancel_left]
    have h2 : cs.simple i * a * cs.simple i = cs.simple i ↔ a = cs.simple i := by
      constructor
      · intro h
        rw [← h1, h, cs.simple_mul_simple_self, one_mul]
      · intro h
        rw [h, cs.simple_mul_simple_self, one_mul]
    dsimp only
    simp only [h1, h2]
    by_cases h : a = cs.simple i
    · rw [if_pos h, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    · rw [if_neg h, add_zero, add_zero]
  obtain ⟨f, hf⟩ : ∃ f : B → Equiv.Perm (W × ZMod 2), ∀ i a e, f i (a, e) =
      (cs.simple i * a * cs.simple i, e + if a = cs.simple i then 1 else 0) :=
    ⟨fun i => Function.Involutive.toPerm _ (hinv i), fun _ _ _ => rfl⟩
  -- the action of a word
  have F : ∀ (ω : List B) (t : W) (e : ZMod 2), (ω.map f).prod (t, e) =
      (cs.wordProd ω * t * (cs.wordProd ω)⁻¹, e + (((cs.rightInvSeq ω).count t : ℕ) : ZMod 2)) := by
    intro ω
    induction ω with
    | nil => intro t e; simp
    | cons i ω ih =>
      intro t e
      rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, ih, hf]
      have hiff : cs.wordProd ω * t * (cs.wordProd ω)⁻¹ = cs.simple i ↔
          (cs.wordProd ω)⁻¹ * cs.simple i * cs.wordProd ω = t := by
        constructor
        · intro h
          rw [← h]
          group
        · intro h
          rw [← h]
          group
      refine Prod.mk_inj.2 ⟨?_, ?_⟩
      · rw [cs.wordProd_cons, mul_inv_rev, cs.inv_simple]
        group
      · rw [CoxeterSystem.rightInvSeq, List.count_cons]
        by_cases hP : cs.wordProd ω * t * (cs.wordProd ω)⁻¹ = cs.simple i
        · have hQ : ((cs.wordProd ω)⁻¹ * cs.simple i * cs.wordProd ω == t) = true :=
            beq_iff_eq.2 (hiff.1 hP)
          rw [if_pos hP, if_pos hQ, Nat.cast_add, Nat.cast_one, add_assoc]
        · have hQ : ¬ ((cs.wordProd ω)⁻¹ * cs.simple i * cs.wordProd ω == t) = true :=
            fun h => hP (hiff.2 (beq_iff_eq.1 h))
          rw [if_neg hP, if_neg hQ, Nat.cast_add, Nat.cast_zero, add_zero, add_zero]
  -- the Coxeter relations hold
  have hL : M.IsLiftable f := by
    intro i i'
    have hw : ∀ m : ℕ, (((alternatingWord i' i (2 * m)).reverse).map f).prod = (f i * f i') ^ m := by
      intro m
      induction m with
      | zero => simp [alternatingWord]
      | succ m ih =>
        rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, alternatingWord_succ', alternatingWord_succ',
          if_neg (show ¬ Even (2 * m + 1) by rintro ⟨r, hr⟩; omega), if_pos (even_two_mul m),
          List.reverse_cons, List.reverse_cons, List.map_append, List.map_append, List.prod_append,
          List.prod_append, ih, List.map_singleton, List.map_singleton, List.prod_singleton,
          List.prod_singleton, pow_succ, mul_assoc]
    have hpow : ∀ k : ℕ, cs.wordProd (alternatingWord i i' (2 * k + 1)) =
        cs.simple i' * (cs.simple i * cs.simple i') ^ k := by
      intro k
      rw [cs.prod_alternatingWord_eq_mul_pow,
        if_neg (show ¬ Even (2 * k + 1) by rintro ⟨r, hr⟩; omega),
        show (2 * k + 1) / 2 = k by omega]
    have hp1 : cs.wordProd (alternatingWord i' i (2 * M i i')) = 1 := by
      rw [cs.prod_alternatingWord_eq_mul_pow, if_pos (even_two_mul _), one_mul,
        Nat.mul_div_cancel_left _ two_pos, cs.simple_mul_simple_pow']
    obtain ⟨L, hLe⟩ : ∃ L, L = cs.leftInvSeq (alternatingWord i' i (2 * M i i')) := ⟨_, rfl⟩
    have hlen : L.length = 2 * M i i' := by
      rw [hLe, cs.length_leftInvSeq, length_alternatingWord]
    have hent : ∀ (k : ℕ) (hk : k < L.length),
        L[k] = cs.simple i' * (cs.simple i * cs.simple i') ^ k := by
      intro k hk
      subst hLe
      rw [cs.getElem_leftInvSeq_alternatingWord i' i (M i i') k (by omega), hpow]
    have hdt : L.drop (M i i') = L.take (M i i') := by
      apply List.ext_getElem
      · rw [List.length_drop, List.length_take, hlen]
        omega
      · intro n h1 h2
        rw [List.getElem_drop, List.getElem_take, hent, hent, pow_add,
          cs.simple_mul_simple_pow, one_mul]
    have hcount : ∀ t : W, ((L.count t : ℕ) : ZMod 2) = 0 := by
      intro t
      rw [← List.take_append_drop (M i i') L, List.count_append, hdt, Nat.cast_add,
        CharTwo.add_self_eq_zero]
    rw [← hw (M i i')]
    apply Equiv.ext
    rintro ⟨t, e⟩
    rw [F, cs.wordProd_reverse, hp1, cs.rightInvSeq_reverse, List.count_reverse, ← hLe, hcount]
    simp
  obtain ⟨Φ, hΦs⟩ : ∃ Φ : W →* Equiv.Perm (W × ZMod 2), ∀ i, Φ (cs.simple i) = f i :=
    ⟨cs.lift ⟨f, hL⟩, fun i => cs.lift_apply_simple hL i⟩
  have hΦ : ∀ ω : List B, Φ (cs.wordProd ω) = (ω.map f).prod := by
    intro ω
    induction ω with
    | nil => simp
    | cons i ω ih => rw [cs.wordProd_cons, map_mul, ih, hΦs, List.map_cons, List.prod_cons]
  have G : ∀ (x t : W) (e : ZMod 2), Φ x (t, e) = (x * t * x⁻¹, e + (Φ x (t, 0)).2) := by
    intro x t e
    obtain ⟨ω, rfl⟩ := cs.wordProd_surjective x
    rw [hΦ, F, F]
    simp only [zero_add]
  have hz2 : ∀ a b : ZMod 2, 0 + a + b = 0 → 0 + a + 1 + b = 1 := by decide
  have hz1 : ∀ c : ZMod 2, (0 : ZMod 2) = 1 + c → c = 1 := by decide
  have key : ∀ t : W, cs.IsReflection t → (Φ t (t, 0)).2 = 1 := by
    rintro t ⟨v, j, rfl⟩
    have e2 : Φ v (Φ v⁻¹ (v * cs.simple j * v⁻¹, 0)) = (v * cs.simple j * v⁻¹, 0) := by
      rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply]
    have hfirst : v⁻¹ * (v * cs.simple j * v⁻¹) * v⁻¹⁻¹ = cs.simple j := by group
    rw [G v⁻¹ (v * cs.simple j * v⁻¹) 0, hfirst, G v (cs.simple j)] at e2
    have e3 := (Prod.mk_inj.1 e2).2
    rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      G v⁻¹ (v * cs.simple j * v⁻¹) 0, hfirst, hΦs, hf, if_pos rfl, cs.simple_mul_simple_self,
      one_mul, G v (cs.simple j)]
    exact hz2 _ _ e3
  -- strong exchange
  have EX : ∀ ω : List B, cs.IsReduced ω → ∀ t : W,
      cs.IsRightInversion (cs.wordProd ω) t → t ∈ cs.rightInvSeq ω := by
    intro ω hω t ht
    by_contra hnot
    obtain ⟨ω', hω', hw'⟩ := cs.exists_isReduced (cs.wordProd ω * t)
    have c0 : (Φ (cs.wordProd ω) (t, 0)).2 = 0 := by
      rw [hΦ, F, List.count_eq_zero_of_not_mem hnot, Nat.cast_zero, add_zero]
    have hw1 : cs.wordProd ω = cs.wordProd ω' * t := by
      rw [← hw', mul_assoc, ht.1.mul_self, mul_one]
    have c1 : (Φ (cs.wordProd ω) (t, 0)).2 = 1 + (Φ (cs.wordProd ω') (t, 0)).2 := by
      rw [hw1, map_mul, Equiv.Perm.mul_apply, G t t 0, key t ht.1, mul_inv_cancel_right,
        G (cs.wordProd ω') t (0 + 1)]
      simp only [zero_add]
    have c2 : (Φ (cs.wordProd ω') (t, 0)).2 = 1 := hz1 _ (c0.symm.trans c1)
    have hmem : t ∈ cs.rightInvSeq ω' := by
      by_contra hn
      rw [hΦ, F, List.count_eq_zero_of_not_mem hn] at c2
      simp at c2
    have h4 := (cs.isRightInversion_of_mem_rightInvSeq hω' hmem).2
    rw [← hw', mul_assoc, ht.1.mul_self, mul_one] at h4
    have h5 := ht.2
    omega
  have LEX : ∀ ω : List B, cs.IsReduced ω → ∀ t : W,
      cs.IsLeftInversion (cs.wordProd ω) t ↔ t ∈ cs.leftInvSeq ω := by
    intro ω hω t
    constructor
    · intro h
      have h2 : cs.IsRightInversion (cs.wordProd ω.reverse) t := by
        rw [cs.wordProd_reverse, cs.isRightInversion_inv_iff]
        exact h
      have h3 := EX ω.reverse hω.reverse t h2
      rw [cs.rightInvSeq_reverse, List.mem_reverse] at h3
      exact h3
    · exact cs.isLeftInversion_of_mem_leftInvSeq hω
  have claim : ∀ ω : List B, cs.IsReduced ω → ∀ w : W,
      (∀ t, cs.IsLeftInversion (cs.wordProd ω) t → cs.IsLeftInversion w t) →
      cs.length w = cs.length (cs.wordProd ω) + cs.length ((cs.wordProd ω)⁻¹ * w) := by
    intro ω
    induction ω with
    | nil => intro _ w _; simp
    | cons i ω ih =>
      intro hω w hsub
      have hω' : cs.IsReduced ω := hω.drop 1
      have hs : cs.IsLeftInversion w (cs.simple i) :=
        hsub _ ((LEX _ hω _).2 (by simp [CoxeterSystem.leftInvSeq]))
      have e2 : cs.length w = cs.length (cs.simple i * w) + 1 := by
        have := hs.2
        rcases cs.length_simple_mul w i with h | h <;> omega
      obtain ⟨ρ, hρ, hρw⟩ := cs.exists_isReduced (cs.simple i * w)
      have hprod : cs.wordProd (i :: ρ) = w := by
        rw [cs.wordProd_cons, ← hρw, cs.simple_mul_simple_cancel_left]
      have hred : cs.IsReduced (i :: ρ) := by
        show cs.length (cs.wordProd (i :: ρ)) = (i :: ρ).length
        have hρ' : cs.length (cs.wordProd ρ) = ρ.length := hρ
        rw [hprod, List.length_cons, ← hρ', ← hρw]
        exact e2
      have hnd : cs.simple i ∉ List.map (MulAut.conj (cs.simple i)) (cs.leftInvSeq ω) := by
        have := CoxeterSystem.IsReduced.nodup_leftInvSeq cs hω
        rw [CoxeterSystem.leftInvSeq, List.nodup_cons] at this
        exact this.1
      have hsub' : ∀ t, cs.IsLeftInversion (cs.wordProd ω) t →
          cs.IsLeftInversion (cs.simple i * w) t := by
        intro t ht
        have htm : t ∈ cs.leftInvSeq ω := (LEX ω hω' t).1 ht
        have hmem : MulAut.conj (cs.simple i) t ∈ cs.leftInvSeq (i :: ω) := by
          rw [CoxeterSystem.leftInvSeq]
          exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨t, htm, rfl⟩)
        have hne : MulAut.conj (cs.simple i) t ≠ cs.simple i := by
          intro h
          have hm : MulAut.conj (cs.simple i) t ∈
              List.map (MulAut.conj (cs.simple i)) (cs.leftInvSeq ω) := List.mem_map.2 ⟨t, htm, rfl⟩
          rw [h] at hm
          exact hnd hm
        have hwi := hsub _ ((LEX _ hω _).2 hmem)
        rw [← hprod] at hwi
        have hw_in := (LEX (i :: ρ) hred _).1 hwi
        rw [CoxeterSystem.leftInvSeq] at hw_in
        rcases List.mem_cons.1 hw_in with h | h
        · exact absurd h hne
        · obtain ⟨t', ht', he⟩ := List.mem_map.1 h
          have htt : t' = t := (MulAut.conj (cs.simple i)).injective he
          rw [htt] at ht'
          rw [hρw]
          exact (LEX ρ hρ t).2 ht'
      have := ih hω' (cs.simple i * w) hsub'
      have e1 : cs.length (cs.simple i * cs.wordProd ω) = cs.length (cs.wordProd ω) + 1 := by
        have h1 : cs.length (cs.wordProd (i :: ω)) = (i :: ω).length := hω
        have h2 : cs.length (cs.wordProd ω) = ω.length := hω'
        rw [cs.wordProd_cons, List.length_cons] at h1
        rw [h1, h2]
      rw [cs.wordProd_cons, mul_inv_rev, cs.inv_simple, mul_assoc]
      omega
  show cs.length w = cs.length u + cs.length (u⁻¹ * w) ↔ _
  constructor
  · intro h t ht
    have ht' : cs.IsLeftInversion u t := ht
    show cs.IsLeftInversion w t
    have h1 := cs.length_mul_le (t * u) (u⁻¹ * w)
    rw [show t * u * (u⁻¹ * w) = t * w by group] at h1
    have h2 := ht'.2
    exact ⟨ht'.1, by omega⟩
  · intro hsub
    obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced u
    exact claim ω hω w (fun t ht => hsub ht)
