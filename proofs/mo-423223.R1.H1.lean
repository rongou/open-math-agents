import OMAReductions.R_mo_423223_R1

/- Credit: @bigdegenenergy
   The two edge colours are the two alternating matchings of the even cycle. -/

open scoped BigOperators

namespace OMA.CycleLowerBound423223

open OMA.S_mo_423223 (pairVertex MonoEdgeOnly Monochromatic colourCounts)

private abbrev q0 (m : ℕ) := Fin (m * 2)
private abbrev q1 (m : ℕ) := Fin m × Fin 2

private def q2 (m : ℕ) : q1 m ≃ q0 m := finProdFinEquiv

-- A row lists the two ends of an edge of the given colour.
private def q3 (m : ℕ) (a : Fin 2) : q1 m ≃ q0 m :=
  if a = 0 then q2 m else
    (Equiv.prodCongrLeft fun b : Fin 2 =>
      if b = 0 then Equiv.refl (Fin m) else (finRotate m).symm).trans (q2 m)

private theorem q4 (m : ℕ) : q3 m 0 = q2 m := by
  simp [q3]

private theorem q5 (m : ℕ) (j : Fin m) :
    q3 m 1 (j, 0) = q2 m (j, 0) := by
  simp [q3, Equiv.prodCongrLeft]

private theorem q6 (m : ℕ) (j : Fin m) :
    q3 m 1 (finRotate m j, 1) = q2 m (j, 1) := by
  rw [q3, if_neg (by decide : (1 : Fin 2) ≠ 0)]
  change q2 m ((finRotate m).symm (finRotate m j), 1) = _
  rw [Equiv.symm_apply_apply]

private def q7 {m : ℕ} (v w : q0 m) (a b : Fin 2) : Prop :=
  a = b ∧ v ≠ w ∧ ((q3 m a).symm v).1 = ((q3 m a).symm w).1

private theorem q8 {m : ℕ} {v w : q0 m} {a b : Fin 2} :
    q7 v w a b → q7 w v b a := by
  rintro ⟨rfl, hn, hr⟩
  exact ⟨rfl, Ne.symm hn, hr.symm⟩

private noncomputable def q9 {m : ℕ} (v w : q0 m) (a b : Fin 2) : ℂ := by
  classical
  exact if q7 v w a b then 1 else 0

private theorem q10 (m : ℕ) : MonoEdgeOnly m 2 (@q9 m) := by
  classical
  constructor
  · intro v w a b
    have h : q7 w v b a ↔ q7 v w a b := ⟨q8, q8⟩
    simp [q9, h]
  · intro v w a b h
    simp [q9, q7, h]

private theorem q11 {m : ℕ} (p : Equiv.Perm (q1 m))
    (hp : ∀ i : Fin m, (p (i, 0)).1 = (p (i, 1)).1) (i : Fin m) (s : Fin 2) :
    (p (i, 0)).1 = (p (i, s)).1 := by
  fin_cases s
  · rfl
  · exact hp i

-- Each compatible permutation is specified by a row permutation and one flip per row.
private noncomputable def q12 {m : ℕ} (e : q1 m ≃ q0 m) :
    (Equiv.Perm (Fin m) × (Fin m → Equiv.Perm (Fin 2))) ≃
    {σ : Equiv.Perm (q0 m) // ∀ j : Fin m,
      (e.symm (σ (q2 m (j, 0)))).1 = (e.symm (σ (q2 m (j, 1)))).1} := by
  let make (r : Equiv.Perm (Fin m)) (t : Fin m → Equiv.Perm (Fin 2)) :
      Equiv.Perm (q1 m) :=
    (Equiv.prodCongrRight t).trans (Equiv.prodCongr r (Equiv.refl (Fin 2)))
  have make_apply (r : Equiv.Perm (Fin m)) (t : Fin m → Equiv.Perm (Fin 2))
      (i : Fin m) (s : Fin 2) : make r t (i, s) = (r i, t i s) := rfl
  let encode (rt : Equiv.Perm (Fin m) × (Fin m → Equiv.Perm (Fin 2))) :
      {σ : Equiv.Perm (q0 m) // ∀ j : Fin m,
        (e.symm (σ (q2 m (j, 0)))).1 = (e.symm (σ (q2 m (j, 1)))).1} :=
    ⟨((q2 m).symm.trans (make rt.1 rt.2)).trans e, by
      intro j
      simp [make_apply]⟩
  have encode_apply (rt : Equiv.Perm (Fin m) × (Fin m → Equiv.Perm (Fin 2)))
      (i : Fin m) (s : Fin 2) : (encode rt).val (q2 m (i, s)) = e (rt.1 i, rt.2 i s) := by
    simp [encode, make_apply]
  apply Equiv.ofBijective encode
  constructor
  · rintro ⟨r,t⟩ ⟨r',t'⟩ h
    have hval (i : Fin m) (s : Fin 2) : (r i, t i s) = (r' i, t' i s) := by
      apply e.injective
      simpa only [encode_apply] using
        congrArg (fun z => z.val (q2 m (i, s))) h
    congr
    · apply Equiv.ext
      intro i
      exact congrArg Prod.fst (hval i 0)
    · funext i
      apply Equiv.ext
      intro s
      exact congrArg Prod.snd (hval i s)
  · intro σ
    let p : Equiv.Perm (q1 m) := ((q2 m).trans σ.val).trans e.symm
    have hp (i : Fin m) : (p (i, 0)).1 = (p (i, 1)).1 := σ.prop i
    let r : Equiv.Perm (Fin m) := Equiv.ofBijective (fun i => (p (i, 0)).1) <|
      Finite.surjective_iff_bijective.mp (by
        intro i
        obtain ⟨⟨j,s⟩, h⟩ := p.surjective (i, 0)
        exact ⟨j, (q11 p hp j s).trans (congrArg Prod.fst h)⟩)
    let t (i : Fin m) : Equiv.Perm (Fin 2) :=
      Equiv.ofBijective (fun s => (p (i, s)).2) <|
        Finite.injective_iff_bijective.mp (by
          intro s u h
          have hh : p (i, s) = p (i, u) := Prod.ext
            ((q11 p hp i s).symm.trans (q11 p hp i u)) h
          exact congrArg Prod.snd (p.injective hh))
    refine ⟨(r, t), Subtype.ext (Equiv.ext fun v => ?_)⟩
    obtain ⟨⟨i,s⟩, rfl⟩ := (q2 m).surjective v
    rw [encode_apply]
    apply e.symm.injective
    rw [Equiv.symm_apply_apply]
    exact Prod.ext (q11 p hp i s) rfl

private theorem q13 {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    (∑ i : α, if P i then (1 : ℂ) else 0) = (Fintype.card {i // P i} : ℂ) := by
  rw [← Finset.sum_filter]
  simp [Fintype.card_subtype]

private theorem q14 {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P]
    [Decidable (∀ i, P i)] :
    (∏ i : α, if P i then (1 : ℂ) else 0) = if ∀ i, P i then 1 else 0 := by
  classical
  by_cases h : ∀ i, P i
  · simp [h]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

private theorem q15 (m : ℕ) (a : Fin 2) :
    (∑ σ : Equiv.Perm (q0 m), ∏ j : Fin m,
      q9 (σ (pairVertex m j 0)) (σ (pairVertex m j 1)) a a) =
      ((Nat.factorial m * 2 ^ m : ℕ) : ℂ) := by
  classical
  let e := q3 m a
  let P (σ : Equiv.Perm (q0 m)) (j : Fin m) : Prop :=
    (e.symm (σ (q2 m (j, 0)))).1 = (e.symm (σ (q2 m (j, 1)))).1
  have hσ (σ : Equiv.Perm (q0 m)) (j : Fin m) :
      σ (pairVertex m j 0) ≠ σ (pairVertex m j 1) := by
    intro h
    have hh := congrArg Prod.snd ((q2 m).injective (σ.injective h))
    exact (by decide : (0 : Fin 2) ≠ 1) hh
  calc
    _ = ∑ σ : Equiv.Perm (q0 m), if ∀ j, P σ j then (1 : ℂ) else 0 := by
      apply Finset.sum_congr rfl
      intro σ _
      refine Eq.trans (Finset.prod_congr rfl (fun j _ => ?_)) (q14 (P σ))
      have hiff : q7 (σ (pairVertex m j 0)) (σ (pairVertex m j 1)) a a ↔ P σ j :=
        ⟨fun h => h.2.2, fun h => ⟨rfl, hσ σ j, h⟩⟩
      simp only [q9, hiff]
    _ = (Fintype.card {σ // ∀ j, P σ j} : ℂ) := q13 _
    _ = _ := by
      rw [← Fintype.card_congr (q12 e)]
      simp [Fintype.card_perm]

private theorem q16 : ∀ a l r : Fin 2, (l = a ↔ r = a) → l = r := by
  decide

-- If every vertex can be paired along an edge of its own colour, the two
-- ends of each cycle edge agree, regardless of the edge's colour.
private theorem q17 {m : ℕ} (hm : 0 < m) (x : q0 m → Fin 2)
    (h : ∀ v, ∃ w, q7 v w (x v) (x w)) : ∀ v w, x v = x w := by
  have edge (a : Fin 2) (j : Fin m) (s t : Fin 2) (hst : s ≠ t)
      (hx : x (q3 m a (j,s)) = a) : x (q3 m a (j,t)) = a := by
    obtain ⟨w, hw⟩ := h (q3 m a (j,s))
    rw [hx] at hw
    obtain ⟨hc, hn, hr⟩ := hw
    have hr' : ((q3 m a).symm w).1 = j := by
      simpa using hr.symm
    have ht : ((q3 m a).symm w).2 = t := by
      have hns : ((q3 m a).symm w).2 ≠ s := by
        intro hs
        apply hn
        apply (q3 m a).symm.injective
        rw [Equiv.symm_apply_apply]
        exact (Prod.ext hr' hs).symm
      revert hns hst
      generalize ((q3 m a).symm w).2 = b
      fin_cases b <;> fin_cases s <;> fin_cases t <;> simp
    have hwt : w = q3 m a (j,t) := by
      apply (q3 m a).symm.injective
      rw [Equiv.symm_apply_apply]
      exact Prod.ext hr' ht
    exact hwt ▸ hc.symm
  have eq_edge (a : Fin 2) (j : Fin m) :
      x (q3 m a (j,0)) = x (q3 m a (j,1)) := by
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    exact q16 a _ _ ⟨edge a j 0 1 h01, edge a j 1 0 h01.symm⟩
  have eq_base (j : Fin m) : x (q2 m (j,0)) = x (q2 m (j,1)) := by
    simpa only [q4] using eq_edge 0 j
  have eq_next (j : Fin m) : x (q2 m (finRotate m j,0)) = x (q2 m (j,0)) := by
    rw [eq_base j]
    simpa only [q5, q6] using eq_edge 1 (finRotate m j)
  let z : Fin m := ⟨0, hm⟩
  have rows (k : ℕ) (hk : k < m) : x (q2 m (⟨k,hk⟩,0)) = x (q2 m (z,0)) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hr : finRotate m ⟨k, by omega⟩ = ⟨k + 1, hk⟩ := by
        cases m with
        | zero => omega
        | succ n => exact finRotate_of_lt (by omega)
      rw [← hr, eq_next]
      exact ih _
  have all (v : q0 m) : x v = x (q2 m (z,0)) := by
    obtain ⟨⟨⟨j,hj⟩,s⟩, rfl⟩ := (q2 m).surjective v
    fin_cases s
    · exact rows j hj
    · exact (eq_base ⟨j,hj⟩).symm.trans (rows j hj)
  exact fun v w => (all v).trans (all w).symm

private theorem q18 {m : ℕ} (hm : 0 < m) (x : q0 m → Fin 2)
    (hx : ¬ ∀ v w, x v = x w) :
    (∑ σ : Equiv.Perm (q0 m), ∏ j : Fin m,
      q9 (σ (pairVertex m j 0)) (σ (pairVertex m j 1))
        (x (σ (pairVertex m j 0))) (x (σ (pairVertex m j 1)))) = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro σ _
  let P (j : Fin m) := q7 (σ (q2 m (j,0))) (σ (q2 m (j,1)))
      (x (σ (q2 m (j,0)))) (x (σ (q2 m (j,1))))
  have bad : ¬ ∀ j, P j := by
    intro hp
    apply hx (q17 hm x ?_)
    intro v
    obtain ⟨u, rfl⟩ := σ.surjective v
    obtain ⟨⟨j,s⟩, rfl⟩ := (q2 m).surjective u
    fin_cases s
    · exact ⟨_, hp j⟩
    · exact ⟨_, q8 (hp j)⟩
  change (∏ j : Fin m, if P j then (1 : ℂ) else 0) = 0
  rw [q14, if_neg bad]

private theorem q19 (m : ℕ) (hm : 3 ≤ m) : 2 ∈ colourCounts m := by
  classical
  refine ⟨@q9 m, q10 m, ?_⟩
  intro x
  split_ifs with hx
  · let v : q0 m := ⟨0, by omega⟩
    have hh : x = fun _ => x v := funext fun w => hx w v
    rw [hh]
    exact q15 m (x v)
  · exact q18 (by omega) x hx

end OMA.CycleLowerBound423223

theorem OMA.solution : OMA.R_mo_423223_R1.H1 := by
  intro m hm
  exact OMA.CycleLowerBound423223.q19 m hm
