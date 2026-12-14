import OMAStatements.S_mo_114783

namespace OMA.S_mo_114783
open Equiv Equiv.Perm

variable {n : ℕ} {p q : Perm (TriangleSide n)}

abbrev repsD (p : Perm (TriangleSide n)) :=
  Finset.univ.filter fun d => 3*d.1.val+d.2.val < 3*(p d).1.val+(p d).2.val

lemma rep_opp (hp : Function.Involutive p) (hf : ∀ d, p d ≠ d) (d : TriangleSide n) :
    p d ∈ repsD p ↔ d ∉ repsD p := by
  have hn : 3*(p d).1.val+(p d).2.val ≠ 3*d.1.val+d.2.val := by
    intro he
    apply hf d
    have h₁ := (p d).2.isLt
    have h₂ := d.2.isLt
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  simp only [repsD, Finset.mem_filter, Finset.mem_univ, true_and, hp d]
  omega

lemma glue_invol (hp : Function.Involutive p) (s : Finset (TriangleSide n)) :
    Function.Involutive (glueAt p s) := by
  intro d
  by_cases h : d ∈ s ∨ p d ∈ s
  · have h' : p d ∈ s ∨ d ∈ s := h.symm
    simp only [glueAt, if_pos h, hp d, if_pos h']
  · simp only [glueAt, if_neg h]

def gluePerm (p : Perm (TriangleSide n)) (hp : Function.Involutive p)
    (s : Finset (TriangleSide n)) : Perm (TriangleSide n) :=
  ⟨glueAt p s, glueAt p s, glue_invol hp s, glue_invol hp s⟩

abbrev walkD (p : Perm (TriangleSide n)) (hp : Function.Involutive p)
    (s : Finset (TriangleSide n)) : Perm (TriangleSide n) := triangleTurn n * gluePerm p hp s

lemma q_opp (hp : Function.Involutive p) (hq : ∀ d, q d = d ∨ q d = p d)
    (d : TriangleSide n) : q (p d) = p d ↔ q d = d := by
  constructor
  · intro h
    rcases hq d with hd | hd
    · exact hd
    · have he := q.injective (hd.trans h.symm)
      rwa [← he] at hd
  · intro h
    rcases hq (p d) with hd | hd
    · exact hd
    · have he := q.injective ((hd.trans (hp d)).trans h.symm)
      rwa [he]

lemma q_repr (hp : Function.Involutive p) (hf : ∀ d, p d ≠ d)
    (hq : ∀ d, q d = d ∨ q d = p d) :
    q = gluePerm p hp ((repsD p).filter fun d => q d ≠ d) := by
  apply Equiv.ext
  intro d
  let s := (repsD p).filter fun d => q d ≠ d
  change q d = glueAt p s d
  have hm (x : TriangleSide n) : x ∈ s ↔ x ∈ repsD p ∧ q x ≠ x := Finset.mem_filter
  have ht : d ∈ s ∨ p d ∈ s ↔ q d ≠ d := by
    have hne : q (p d) ≠ p d ↔ q d ≠ d := not_congr (q_opp hp hq d)
    rw [hm, hm, rep_opp hp hf d, hne]
    tauto
  rw [glueAt, if_congr ht rfl rfl]
  rcases hq d with h | h
  · simp [h]
  · simp [h, hf d]

lemma glue_card (hp : Function.Involutive p) (hf : ∀ d, p d ≠ d)
    {s : Finset (TriangleSide n)} (hs : s ⊆ repsD p) :
    Fintype.card ↥(Function.fixedPoints ⇑(gluePerm p hp s)) + 2 * s.card = 3 * (2*n-2) := by
  let t : Finset (TriangleSide n) := s ∪ s.map p.toEmbedding
  have ht (d : TriangleSide n) : d ∈ t ↔ d ∈ s ∨ p d ∈ s := by
    simp only [t, Finset.mem_union, Finset.mem_map, Equiv.toEmbedding_apply]
    have h' : (∃ a ∈ s, p a = d) ↔ p d ∈ s := by
      constructor
      · rintro ⟨a,ha,rfl⟩
        rwa [hp a]
      · intro h
        exact ⟨p d,h,hp d⟩
    rw [h']
  have hd : Disjoint s (s.map p.toEmbedding) := by
    rw [Finset.disjoint_left]
    intro d hd hh
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hh
    exact (rep_opp hp hf a).mp (hs hd) (hs ha)
  have hfix : Fintype.card ↥(Function.fixedPoints ⇑(gluePerm p hp s)) = tᶜ.card := by
    rw [← Fintype.card_coe]
    apply Fintype.card_congr
    apply Equiv.subtypeEquivRight
    intro d
    change glueAt p s d = d ↔ d ∈ tᶜ
    rw [Finset.mem_compl, ht, glueAt]
    split_ifs with h <;> simp_all
  have hc := Finset.card_compl_add_card t
  rw [show t.card = 2 * s.card by simp [t, Finset.card_union_of_disjoint hd, two_mul]] at hc
  rw [hfix]
  simpa [Fintype.card_prod, Nat.mul_comm] using hc

lemma turn_fst (d : TriangleSide n) : (triangleTurn n d).1 = d.1 := rfl

lemma same_tri (d e : TriangleSide n) (h : d.1 = e.1) :
    (triangleTurn n).SameCycle d e := by
  have aux : ∀ i j : Fin 3, (finRotate 3).SameCycle i j := by decide
  obtain ⟨k, _, hk⟩ := (aux d.2 e.2).exists_pow_eq'
  have hel (k : ℕ) (x : TriangleSide n) : (triangleTurn n ^ k) x = (x.1, (finRotate 3 ^ k) x.2) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_apply, ih, pow_succ', mul_apply]; rfl
  exact ⟨(k : ℤ), by simp [hel, h, hk]⟩

lemma oma_follow {α : Type*} [Finite α] (f g : Perm α) (a b : α)
    (h : ¬f.SameCycle a b) (he : ∀ x, x ≠ a → x ≠ b → g x = f x)
    (x : α) (hx : f.SameCycle x a) : g.SameCycle x a := by
  have aux (k : ℕ) (x : α) (hk : (f ^ k) x = a) : g.SameCycle x a := by
    induction k generalizing x with
    | zero => exact (show x = a by simpa using hk).sameCycle g
    | succ k ih =>
      by_cases ha : x = a
      · exact ha.sameCycle g
      have hb : x ≠ b := by
        intro hh
        subst x
        exact h (show f.SameCycle b a from ⟨((k+1 : ℕ) : ℤ), by rwa [zpow_natCast]⟩).symm
      rw [pow_succ, mul_apply] at hk
      apply (sameCycle_apply_left (f := g)).mp
      rw [he x ha hb]
      exact ih _ hk
  obtain ⟨k, _, hk⟩ := hx.exists_pow_eq'
  exact aux k x hk

lemma oma_merge {α : Type*} [Finite α] (f g : Perm α) (a b : α)
    (h : ¬f.SameCycle a b) (ha : g a = f b)
    (he : ∀ x, x ≠ a → x ≠ b → g x = f x) :
    ∀ x, f.SameCycle x a ∨ f.SameCycle x b → g.SameCycle x a := by
  have hb (x) (hx : f.SameCycle x b) : g.SameCycle x b :=
    oma_follow f g b a (fun h' => h h'.symm) (fun x hx hy => he x hy hx) x hx
  have hab : g.SameCycle a b := by
    apply (sameCycle_apply_left (f := g)).mp
    rw [ha]
    exact hb _ (sameCycle_apply_left.mpr SameCycle.rfl)
  intro x hx
  rcases hx with hx | hx
  · exact oma_follow f g a b h he x hx
  · exact (hb x hx).trans hab.symm

lemma cycle_inv_pred {α : Type*} [Finite α] {f : Perm α} {P : α → Prop}
    (h : ∀ x, P (f x) ↔ P x) {x y : α} (hxy : f.SameCycle x y) : P x ↔ P y := by
  obtain ⟨k, hk, rfl⟩ := hxy.exists_pow_eq'
  clear hxy hk
  induction k with
  | zero => simp
  | succ k ih => simpa only [pow_succ', mul_apply, h] using ih

lemma oma_eqvgen {α : Type*} {r : α → α → Prop} {P : α → Prop}
    (h : ∀ x y, r x y → (P x ↔ P y)) {x y : α} (hxy : Relation.EqvGen r x y) : P x ↔ P y := by
  induction hxy with
  | rel _ _ hh => exact h _ _ hh
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂

lemma cyclic_connected (q : Perm (TriangleSide n))
    (h : ∀ d e, (triangleTurn n * q).SameCycle d e) :
    ∀ d e, Relation.EqvGen (fun x y => y = triangleTurn n x ∨ y = q x) d e := by
  let f := triangleTurn n * q
  have hf (x : TriangleSide n) : Relation.EqvGen (fun x y => y = triangleTurn n x ∨ y = q x) x (f x) :=
    .trans _ _ _ (.rel _ _ (Or.inr rfl)) (.rel _ _ (Or.inl rfl))
  intro d e
  obtain ⟨k, hk, he⟩ := (h d e).exists_pow_eq'
  change (f ^ k) d = e at he
  rw [← he]
  clear he hk
  induction k with
  | zero => simpa using (Relation.EqvGen.refl _ : Relation.EqvGen (fun x y => y = triangleTurn n x ∨ y = q x) d d)
  | succ k ih =>
    rw [pow_succ']
    exact Relation.EqvGen.trans _ _ _ ih (hf ((f ^ k) d))

lemma turn_same_out (hp : Function.Involutive p) {s : Finset (TriangleSide n)}
    {V : Finset (Fin (2*n-2))} (hV : ∀ d ∈ s, d.1 ∈ V ∧ (p d).1 ∈ V)
    (d : TriangleSide n) (hd : d.1 ∉ V) : walkD p hp s d = triangleTurn n d := by
  have h : ¬(d ∈ s ∨ p d ∈ s) := by
    rintro (h|h)
    · exact hd (hV d h).1
    · exact hd (by simpa only [hp d] using (hV (p d) h).2)
  change triangleTurn n (glueAt p s d) = _
  rw [glueAt, if_neg h]

lemma walk_same_tri_out (hp : Function.Involutive p) {s : Finset (TriangleSide n)}
    {V : Finset (Fin (2*n-2))} (hV : ∀ d ∈ s, d.1 ∈ V ∧ (p d).1 ∈ V)
    {d e : TriangleSide n} (hd : d.1 ∉ V) (he : d.1 = e.1) : (walkD p hp s).SameCycle d e := by
  have hh (k : ℕ) : (walkD p hp s ^ k) d = (triangleTurn n ^ k) d ∧ ((triangleTurn n ^ k) d).1 = d.1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [pow_succ']
      change walkD p hp s ((walkD p hp s ^ k) d) = triangleTurn n ((triangleTurn n ^ k) d) ∧
        (triangleTurn n ((triangleTurn n ^ k) d)).1 = d.1
      rw [ih.1, turn_same_out hp hV _ (by rwa [ih.2]), turn_fst]
      exact ⟨rfl, ih.2⟩
  obtain ⟨k, _, hk⟩ := (same_tri d e he).exists_pow_eq'
  exact ⟨(k : ℤ), by simpa only [zpow_natCast, (hh k).1] using hk⟩

lemma walk_cycle_of_connected (hn : 2 ≤ n) (hp : Function.Involutive p) (hf : ∀ d, p d ≠ d)
    {S : Finset (TriangleSide n)} (hS : S ⊆ repsD p) (hSc : S.card = 2*n-3)
    (hc : ∀ d e, Relation.EqvGen (fun x y => y = triangleTurn n x ∨ y = gluePerm p hp S x) d e) :
    ∀ d e, (walkD p hp S).SameCycle d e := by
  classical
  let v : Fin (2*n-2) := ⟨0, by omega⟩
  let Good (V : Finset (Fin (2*n-2))) (s : Finset (TriangleSide n)) : Prop :=
    v ∈ V ∧ s ⊆ S ∧ s.card + 1 = V.card ∧
    (∀ d ∈ s, d.1 ∈ V ∧ (p d).1 ∈ V) ∧
    ∀ d e : TriangleSide n, d.1 ∈ V → e.1 ∈ V → (walkD p hp s).SameCycle d e
  let VS := (Finset.univ : Finset (Finset (Fin (2*n-2)) × Finset (TriangleSide n))).filter
    (fun z => Good z.1 z.2)
  have hVS (V : Finset (Fin (2*n-2))) (s : Finset (TriangleSide n)) : (V,s) ∈ VS ↔ Good V s := by simp [VS]
  have hne : VS.Nonempty := by
    refine ⟨({v}, ∅), (hVS _ _).mpr ⟨by simp, by simp, by simp, by simp, ?_⟩⟩
    intro d e hd he
    simp only [Finset.mem_singleton] at hd he
    exact walk_same_tri_out hp (V := ∅) (by simp) (by simp) (hd.trans he.symm)
  obtain ⟨⟨V,s⟩, hg, hm⟩ := VS.exists_max_image (fun z => z.1.card) hne
  obtain ⟨hv, hs, hsc, hV, hcy⟩ := (hVS V s).mp hg
  have hall : V = Finset.univ := by
    by_contra hnot
    obtain ⟨u, hu⟩ : ∃ u, u ∉ V := by simpa [Finset.eq_univ_iff_forall] using hnot
    have hx : ∃ a ∈ S, ¬(a.1 ∈ V ↔ (p a).1 ∈ V) := by
      by_contra! h
      apply hu
      refine (oma_eqvgen (P := fun d : TriangleSide n => d.1 ∈ V) ?_ (hc (v,0) (u,0))).mp hv
      intro x y hxy
      rcases hxy with rfl | rfl
      · rw [turn_fst]
      · change x.1 ∈ V ↔ (glueAt p S x).1 ∈ V
        rw [glueAt]
        split_ifs with h'
        · rcases h' with h' | h'
          · exact h x h'
          · simpa only [hp x] using (h (p x) h').symm
        · rfl
    obtain ⟨a, haS, hcross⟩ := hx
    have ha : a ∉ s := fun h => hcross (iff_of_true (hV a h).1 (hV a h).2)
    have hb : p a ∉ s := fun h => (rep_opp hp hf a).mp (hS (hs h)) (hS haS)
    have hdiff : ∀ x, x ≠ a → x ≠ p a → walkD p hp (insert a s) x = walkD p hp s x := by
      intro x h₁ h₂
      have h₃ : p x ≠ a := fun h => h₂ (by rw [← h, hp x])
      change triangleTurn n (glueAt p (insert a s) x) = triangleTurn n (glueAt p s x)
      congr 1
      simp [glueAt, h₁, h₃]
    have hswap₁ : walkD p hp (insert a s) a = walkD p hp s (p a) := by
      change triangleTurn n (glueAt p (insert a s) a) = triangleTurn n (glueAt p s (p a))
      simp [glueAt, hp a, ha, hb]
    have hswap₂ : walkD p hp (insert a s) (p a) = walkD p hp s a := by
      change triangleTurn n (glueAt p (insert a s) (p a)) = triangleTurn n (glueAt p s a)
      simp [glueAt, hp a, ha, hb]
    have extend (i o : TriangleSide n) (hi : i.1 ∈ V) (ho : o.1 ∉ V)
        (hg₁ : walkD p hp (insert a s) i = walkD p hp s o)
        (hg₂ : ∀ x, x ≠ i → x ≠ o → walkD p hp (insert a s) x = walkD p hp s x)
        (haV : a.1 ∈ insert o.1 V ∧ (p a).1 ∈ insert o.1 V) : False := by
      have hpV (x : TriangleSide n) : (walkD p hp s x).1 ∈ V ↔ x.1 ∈ V := by
        change (triangleTurn n (glueAt p s x)).1 ∈ V ↔ x.1 ∈ V
        rw [turn_fst, glueAt]
        split_ifs with hx
        · rcases hx with hx | hx
          · exact iff_of_true (hV x hx).2 (hV x hx).1
          · exact iff_of_true (hV (p x) hx).1 (by simpa only [hp x] using (hV (p x) hx).2)
        · rfl
      have hsep : ¬(walkD p hp s).SameCycle i o := fun h =>
        ho ((cycle_inv_pred (P := fun d : TriangleSide n => d.1 ∈ V) hpV h).mp hi)
      have hnew (x : TriangleSide n) (hx : x.1 ∈ insert o.1 V) : (walkD p hp (insert a s)).SameCycle x i := by
        apply oma_merge _ _ i o hsep hg₁ hg₂
        rcases Finset.mem_insert.mp hx with hx | hx
        · exact Or.inr (walk_same_tri_out hp hV (by rwa [hx]) hx)
        · exact Or.inl (hcy x i hx hi)
      have hh : Good (insert o.1 V) (insert a s) := by
        refine ⟨Finset.mem_insert_of_mem hv, Finset.insert_subset haS hs, ?_, ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem ho]
          omega
        · intro d hd
          rcases Finset.mem_insert.mp hd with rfl | hd
          · exact haV
          · exact ⟨Finset.mem_insert_of_mem (hV d hd).1, Finset.mem_insert_of_mem (hV d hd).2⟩
        · intro d e hd he
          exact (hnew d hd).trans (hnew e he).symm
      have hh' := hm (insert o.1 V, insert a s) ((hVS _ _).mpr hh)
      simp [Finset.card_insert_of_notMem ho] at hh'
    by_cases h : a.1 ∈ V
    · have h' : (p a).1 ∉ V := fun h' => hcross (iff_of_true h h')
      exact extend a (p a) h h' hswap₁ hdiff ⟨Finset.mem_insert_of_mem h, Finset.mem_insert_self _ _⟩
    · have h' : (p a).1 ∈ V := by tauto
      exact extend (p a) a h' h hswap₂ (fun x hx hy => hdiff x hy hx)
        ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem h'⟩
  have he : s = S := by
    apply Finset.eq_of_subset_of_card_le hs
    rw [hall, Finset.card_univ, Fintype.card_fin] at hsc
    omega
  simpa [he, hall] using hcy

lemma oma_rotval {m : ℕ} (i : Fin m) : (finRotate m i).val = (i.val + 1) % m := by
  cases m with
  | zero => exact i.elim0
  | succ m => simp [finRotate_apply, Fin.val_add, Nat.add_mod_mod]

lemma oma_rotpow {m : ℕ} (i : Fin m) (k : ℕ) :
    ((finRotate m ^ k) i).val = (i.val + k) % m := by
  induction k with
  | zero => simpa using (Nat.mod_eq_of_lt i.isLt).symm
  | succ k ih =>
    rw [pow_succ', mul_apply, oma_rotval, ih, Nat.mod_add_mod]
    congr 1

lemma oma_cyclic {α : Type*} [Fintype α] (f : Perm α)
    (h : ∀ x y, f.SameCycle x y) : f.IsCycleOn (↑(Finset.univ : Finset α) : Set α) := by
  simpa [Equiv.Perm.IsCycleOn] using h

lemma oma_orbit_bij {α : Type*} [Fintype α] (f : Perm α)
    (h : ∀ x y, f.SameCycle x y) (x : α) :
    Function.Bijective (fun j : Fin (Fintype.card α) => (f ^ j.val) x) := by
  classical
  have hx : x ∈ (Finset.univ : Finset α) := Finset.mem_univ _
  have hw := oma_cyclic f h
  constructor
  · intro i j he
    apply Fin.ext
    have hm := (hw.pow_apply_eq_pow_apply hx).mp he
    change i.val % (Finset.univ : Finset α).card = j.val % (Finset.univ : Finset α).card at hm
    simpa [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using hm
  · intro y
    obtain ⟨k, hk, he⟩ := hw.exists_pow_eq hx (Finset.mem_univ y)
    exact ⟨⟨k, by simpa using hk⟩, he⟩

lemma oma_pow_card {α : Type*} [Fintype α] (f : Perm α)
    (h : ∀ x y, f.SameCycle x y) (x : α) : (f ^ Fintype.card α) x = x := by
  simpa using (oma_cyclic f h).pow_card_apply (Finset.mem_univ x)

lemma oma_takeWhile_iterate {α : Type*} [DecidableEq α] (f : Perm α)
    (x y : α) {K k : ℕ} (hk : k < K) (he : (f ^ k) x = y)
    (hn : ∀ j < k, (f ^ j) x ≠ y) :
    (List.iterate f x K).takeWhile (fun d => decide (d ≠ y)) = List.iterate f x k := by
  obtain ⟨r, hr⟩ : ∃ r, K = k + (1+r) := ⟨K-k-1, by omega⟩
  subst K
  rw [List.iterate_add, List.iterate_add _ _ 1 r]
  simp only [Equiv.Perm.iterate_eq_pow, he]
  have h1 : List.iterate f y 1 = [y] := rfl
  rw [h1]
  have hv : ∀ d ∈ List.iterate f x k, d ≠ y := by
    intro d hd
    obtain ⟨j, hj, rfl⟩ := List.mem_iterate.mp hd
    simpa only [Equiv.Perm.iterate_eq_pow] using hn j hj
  have aux (l t : List α) (h : ∀ d ∈ l, d ≠ y) :
      (l ++ y :: t).takeWhile (fun d => decide (d ≠ y)) = l := by
    induction l with
    | nil => simp
    | cons d l ih =>
      have hd := h d (by simp)
      simpa [hd] using ih (fun a ha => h a (by simp [ha]))
  exact aux _ _ hv

abbrev NextExp {α : Type*} (f : Perm α) (P : α → Prop) (d e : α) : Prop :=
  ∃ k : ℕ, 0 < k ∧ (f ^ k) d = e ∧ ∀ j : ℕ, 0 < j → j < k → ¬P ((f ^ j) d)

lemma next_unique {α : Type*} (f : Perm α) (P : α → Prop) {d e e' : α}
    (h : NextExp f P d e) (h' : NextExp f P d e') (he : P e) (he' : P e') : e = e' := by
  obtain ⟨k,hk,hr,hn⟩ := h
  obtain ⟨k',hk',hr',hn'⟩ := h'
  have hkk : k = k' := by
    rcases lt_trichotomy k k' with h | h | h
    · exact (hn' k hk h (hr ▸ he)).elim
    · exact h
    · exact (hn k' hk' h (hr' ▸ he')).elim
  rw [← hr, ← hr', hkk]

set_option maxHeartbeats 800000 in
lemma ordered_boundary {α : Type*} [Fintype α] [DecidableEq α]
    (f : Perm α) (P : α → Prop) [DecidablePred P] (hcy : ∀ x y, f.SameCycle x y)
    {m : ℕ} (hm : 0 < m) (hc : Fintype.card (Subtype P) = m) (x : Subtype P) :
    ∃ c : Fin m ≃ Subtype P,
      c ⟨0, hm⟩ = x ∧
      (∀ i, NextExp f P (c i).val (c (finRotate m i)).val) ∧
      ∀ j, ((List.iterate f x.val (Fintype.card α)).takeWhile
        (fun d => decide (d ≠ (c j).val))).countP (fun d => decide (P d)) = j.val := by
  let K := Fintype.card α
  let E : Fin K ≃ α := Equiv.ofBijective _ (oma_orbit_bij f hcy x.val)
  have hE (i : Fin K) : E i = (f ^ i.val) x.val := rfl
  let S : Finset (Fin K) := Finset.univ.filter fun i => P (E i)
  have hS (i : Fin K) : i ∈ S ↔ P (E i) := by simp [S]
  let F : (↥S) ≃ Subtype P := E.subtypeEquiv hS
  have hSc : S.card = m := by rw [← Fintype.card_coe, Fintype.card_congr F, hc]
  let O := S.orderIsoOfFin hSc
  let c := O.toEquiv.trans F
  let r : Fin m → Fin K := fun i => (O i).val
  have hr (i j : Fin m) : r i < r j ↔ i < j := O.lt_iff_lt
  have hcr (i : Fin m) : (c i).val = (f ^ (r i).val) x.val := hE _
  have hK : 0 < K := @Fintype.card_pos α _ ⟨x.val⟩
  have hzero : r ⟨0,hm⟩ = ⟨0,hK⟩ := by
    have hmem : (⟨0,hK⟩ : Fin K) ∈ S := (hS _).mpr (by simpa [hE] using x.property)
    obtain ⟨j,hj⟩ := O.surjective ⟨⟨0,hK⟩,hmem⟩
    have hj' : (r j).val = 0 := congrArg (fun i : ↥S => i.val.val) hj
    apply Fin.ext
    change (r ⟨0,hm⟩).val = 0
    by_contra! hh
    have hh' : r j < r ⟨0,hm⟩ := by change (r j).val < (r ⟨0,hm⟩).val; omega
    have := (hr _ _).mp hh'
    exact Nat.not_lt_zero _ this
  have hz : c ⟨0,hm⟩ = x := by
    apply Subtype.ext
    rw [hcr, hzero]
    simp
  have hbetween (i j : Fin m) (w : Fin K) (hw : w ∈ S) (hi : r i < w) (hj : w < r j) :
      ∃ l : Fin m, i < l ∧ l < j := by
    obtain ⟨l, hl⟩ := O.surjective ⟨w,hw⟩
    have hwl : r l = w := congrArg Subtype.val hl
    exact ⟨l, (hr _ _).mp (hwl ▸ hi), (hr _ _).mp (hwl ▸ hj)⟩
  refine ⟨c,hz,?_,?_⟩
  · intro i
    let j := finRotate m i
    change NextExp f P (c i).val (c j).val
    have hi := i.isLt
    have hir := (r i).isLt
    by_cases h : i.val + 1 < m
    · have hj : j.val = i.val + 1 := (oma_rotval i).trans (Nat.mod_eq_of_lt h)
      have hrij : (r i).val < (r j).val := (hr _ _).mpr (show i.val < j.val by omega)
      refine ⟨(r j).val - (r i).val, by omega, ?_, ?_⟩
      · rw [hcr, hcr, ← mul_apply, ← pow_add, Nat.sub_add_cancel hrij.le]
      · intro l hl hlt hp
        have hlt' : (r i).val + l < K := by have := (r j).isLt; omega
        let w : Fin K := ⟨(r i).val + l,hlt'⟩
        have hw : w ∈ S := by
          apply (hS _).mpr
          rw [hE, show w.val = l + (r i).val by dsimp [w]; omega, pow_add, mul_apply, ← hcr]
          exact hp
        obtain ⟨k,hik,hkj⟩ := hbetween i j w hw (show (r i).val < w.val by dsimp [w]; omega)
          (show w.val < (r j).val by dsimp [w]; omega)
        change i.val < k.val at hik
        change k.val < j.val at hkj
        omega
    · have hi' : i.val + 1 = m := by omega
      have hj : j = ⟨0,hm⟩ := Fin.ext ((oma_rotval i).trans (by rw [hi', Nat.mod_self]))
      refine ⟨K - (r i).val, by omega, ?_, ?_⟩
      · rw [hcr, ← mul_apply, ← pow_add, Nat.sub_add_cancel hir.le, oma_pow_card f hcy, hj, hz]
      · intro l hl hlt hp
        have hlt' : (r i).val + l < K := by omega
        let w : Fin K := ⟨(r i).val + l,hlt'⟩
        have hw : w ∈ S := by
          apply (hS _).mpr
          rw [hE, show w.val = l + (r i).val by dsimp [w]; omega, pow_add, mul_apply, ← hcr]
          exact hp
        obtain ⟨k,hk⟩ := O.surjective ⟨w,hw⟩
        have hkk : r k = w := congrArg Subtype.val hk
        have hik : i.val < k.val := (hr _ _).mp (by rw [hkk]; change (r i).val < w.val; dsimp [w]; omega)
        have := k.isLt
        omega
  · intro j
    rw [oma_takeWhile_iterate f x.val (c j).val (r j).isLt (hcr j).symm]
    · rw [← List.range_map_iterate, List.countP_map]
      simp only [Equiv.Perm.iterate_eq_pow]
      change List.countP (fun k => decide (P ((f ^ k) x.val))) (List.range (r j).val) = _
      rw [← List.Nodup.card_eq_countP (P := fun k => P ((f ^ k) x.val)) List.nodup_range]
      simp only [List.toFinset_range]
      let T := (Finset.range (r j).val).filter fun k => P ((f ^ k) x.val)
      change T.card = j.val
      rw [← Finset.card_range j.val]
      symm
      apply Finset.card_bij (fun i hi => (r ⟨i, (Finset.mem_range.mp hi).trans j.isLt⟩).val)
      · intro i hi
        have hij := Finset.mem_range.mp hi
        rw [show _ ∈ T ↔ _ from Finset.mem_filter]
        exact ⟨Finset.mem_range.mpr ((hr _ _).mpr hij), hcr ⟨i,hij.trans j.isLt⟩ ▸ (c ⟨i,hij.trans j.isLt⟩).property⟩
      · intro i hi k hk hh
        have he : r ⟨i, (Finset.mem_range.mp hi).trans j.isLt⟩ = r ⟨k, (Finset.mem_range.mp hk).trans j.isLt⟩ := Fin.ext hh
        exact congrArg Fin.val (O.injective (Subtype.ext he))
      · intro k hk
        have hh : k < (r j).val ∧ P ((f ^ k) x.val) := by simpa [T] using hk
        let w : Fin K := ⟨k, hh.1.trans (r j).isLt⟩
        obtain ⟨i,hi⟩ := O.surjective ⟨w,(hS _).mpr (by rw [hE]; exact hh.2)⟩
        have hri : r i = w := congrArg Subtype.val hi
        have hij : i < j := (hr _ _).mp (by rw [hri]; exact hh.1)
        exact ⟨i.val, Finset.mem_range.mpr hij, congrArg Fin.val hri⟩
    · intro l hl hh
      have hh' : E ⟨l,hl.trans (r j).isLt⟩ = E (r j) := by rw [hE, hE, ← hcr]; exact hh
      have := congrArg Fin.val (E.injective hh')
      exact (Nat.ne_of_lt hl) this

abbrev fwdD {m : ℕ} (i j : Fin m) : ℕ :=
  if i.val ≤ j.val then j.val - i.val else m - i.val + j.val

lemma fwd_lt {m : ℕ} (i j : Fin m) : fwdD i j < m := by
  have := i.isLt
  have := j.isLt
  unfold fwdD
  split <;> omega

lemma fwd_rot {m : ℕ} (i j : Fin m) : (finRotate m ^ fwdD i j) i = j := by
  apply Fin.ext
  rw [oma_rotpow]
  have hi := i.isLt
  have hj := j.isLt
  by_cases h : i.val ≤ j.val
  · rw [fwdD, if_pos h, show i.val + (j.val-i.val) = j.val by omega, Nat.mod_eq_of_lt hj]
  · rw [fwdD, if_neg h, show i.val + (m-i.val+j.val) = j.val + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]

lemma directed_count {α : Type*} [Fintype α] [DecidableEq α]
    (f : Perm α) (P : α → Prop) [DecidablePred P] (hcy : ∀ x y, f.SameCycle x y)
    {m : ℕ} (b : Fin m ≃ Subtype P)
    (hb : ∀ i, NextExp f P (b i).val (b (finRotate m i)).val) (i j : Fin m) :
    ((List.iterate f (b i).val (Fintype.card α)).takeWhile
      (fun d => decide (d ≠ (b j).val))).countP (fun d => decide (P d)) = fwdD i j := by
  have hm : 0 < m := Nat.zero_lt_of_lt i.isLt
  obtain ⟨c,hz,hc,hn⟩ := ordered_boundary f P hcy hm (by simpa using Fintype.card_congr b.symm) (b i)
  let z : Fin m := ⟨0,hm⟩
  have he (k : ℕ) : c ((finRotate m ^ k) z) = b ((finRotate m ^ k) i) := by
    induction k with
    | zero => exact hz
    | succ k ih =>
      rw [pow_succ', mul_apply, mul_apply]
      apply Subtype.ext
      apply next_unique f P (hc _) _ (c _).property (b _).property
      rw [ih]
      exact hb _
  let k := fwdD i j
  have he' := he k
  rw [fwd_rot] at he'
  have hk : ((finRotate m ^ k) z).val = k := by
    rw [oma_rotpow]
    change (0 + k) % m = k
    rw [Nat.zero_add, Nat.mod_eq_of_lt (fwd_lt i j)]
  simpa only [he', hk] using hn ((finRotate m ^ k) z)

lemma shorter_fwd {m : ℕ} (i j : Fin m) (h : i ≠ j) :
    shorterGap i j = min (fwdD i j - 1) (fwdD j i - 1) := by
  have hne : i.val ≠ j.val := fun he => h (Fin.ext he)
  have := i.isLt
  have := j.isLt
  change min (Nat.dist i.val j.val) (m - Nat.dist i.val j.val) - 1 = _
  unfold Nat.dist fwdD
  split <;> split <;> omega

lemma gap_bound (i j : Fin (2*n)) : shorterGap i j < n ∨ n = 0 := by
  change min (Nat.dist i.val j.val) (2*n - Nat.dist i.val j.val) - 1 < n ∨ n = 0
  omega

abbrev treesD (n : ℕ) (p : Perm (TriangleSide n)) :=
  ((repsD p).powersetCard (2*n-3)).filter fun s =>
    (Finset.univ.filter fun d => (dartOrbit p s d).toFinset.card ≠ (Finset.univ : Finset (TriangleSide n)).card).card = 0

abbrev passD (p : Perm (TriangleSide n)) (s : Finset (TriangleSide n)) (N : ℕ) :=
  (Finset.univ.filter fun d => glueAt p s d = d ∧ N < orbitGap p s d (p d) ∧
    N < orbitGap p s (p d) d).card = 0

lemma card_darts : Fintype.card (TriangleSide n) = 3*(2*n-2) := by
  simp [Fintype.card_prod, Nat.mul_comm]

lemma tree_mem (hp : Function.Involutive p) (s : Finset (TriangleSide n)) :
    s ∈ treesD n p ↔ s ⊆ repsD p ∧ s.card = 2*n-3 ∧ ∀ d e, (walkD p hp s).SameCycle d e := by
  have h (d : TriangleSide n) : (dartOrbit p s d).toFinset.card = (Finset.univ : Finset (TriangleSide n)).card ↔
      ∀ e, (walkD p hp s).SameCycle d e := by
    have hmem (e : TriangleSide n) : e ∈ (dartOrbit p s d).toFinset ↔
        ∃ k < Fintype.card (TriangleSide n), (walkD p hp s ^ k) d = e := by
      change e ∈ (List.iterate (⇑(walkD p hp s)) d (3*(2*n-2))).toFinset ↔ _
      simp only [← card_darts, List.mem_toFinset, List.mem_iterate, Equiv.Perm.iterate_eq_pow, eq_comm (a := e)]
    constructor
    · intro hc e
      have he : (dartOrbit p s d).toFinset = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) hc.ge
      obtain ⟨k, _, hk⟩ := (hmem e).mp (he ▸ Finset.mem_univ e)
      exact ⟨(k : ℤ), by rwa [zpow_natCast]⟩
    · intro hc
      have he : (dartOrbit p s d).toFinset = Finset.univ := by
        apply Finset.eq_univ_of_forall
        intro e
        have hw := oma_cyclic (walkD p hp s) (fun x y => (hc x).symm.trans (hc y))
        obtain ⟨k, hk, he⟩ := hw.exists_pow_eq (Finset.mem_univ d) (Finset.mem_univ e)
        exact (hmem e).mpr ⟨k, by simpa using hk, he⟩
      rw [he]
  simp only [treesD, Finset.mem_filter, Finset.mem_powersetCard, Finset.card_filter_eq_zero_iff,
    Finset.mem_univ, true_implies, not_not, h]
  tauto

lemma pass_iff (hp : Function.Involutive p) (hf : ∀ d, p d ≠ d)
    (s : Finset (TriangleSide n)) (hcy : ∀ d e, (walkD p hp s).SameCycle d e)
    (b : Fin (2*n) ≃ ↥(Function.fixedPoints ⇑(gluePerm p hp s)))
    (hb : IsAssembly n p (gluePerm p hp s) b) (N : ℕ) :
    passD p s N ↔ assemblyMaxGap n p (gluePerm p hp s) b ≤ N := by
  let r := gluePerm p hp s
  have hnext : ∀ i, NextExp (walkD p hp s) (fun d => glueAt p s d = d) (b i).val (b (finRotate (2*n) i)).val := hb.2.2
  have hgap (i j : Fin (2*n)) : orbitGap p s (b i).val (b j).val = fwdD i j - 1 := by
    have h := directed_count (walkD p hp s) (fun d => glueAt p s d = d) hcy b hnext i j
    rw [card_darts] at h
    exact congrArg (fun x : ℕ => x - 1) h
  have hpair (i j : Fin (2*n)) (hij : p (b i).val = (b j).val) :
      shorterGap i j = min (orbitGap p s (b i).val (p (b i).val)) (orbitGap p s (p (b i).val) (b i).val) := by
    rw [hij, hgap, hgap]
    apply shorter_fwd
    intro he
    exact hf (b i).val (by simpa [← he] using hij)
  simp only [passD, Finset.card_filter_eq_zero_iff, Finset.mem_univ, true_implies, assemblyMaxGap, Finset.sup_le_iff]
  constructor
  · intro h ij
    split_ifs with hij
    · rw [hpair _ _ hij]
      have hfix : glueAt p s (b ij.1).val = (b ij.1).val := (b ij.1).property
      by_contra! hbad
      exact h (b ij.1).val ⟨hfix, by omega, by omega⟩
    · exact Nat.zero_le _
  · intro h d hd
    have hd' : r d = d := hd.1
    have hdp : r (p d) = p d := (q_opp (q := r) hp (fun e => by
      change glueAt p s e = e ∨ glueAt p s e = p e
      unfold glueAt
      split <;> simp) d).mpr hd'
    obtain ⟨i,hi⟩ := b.surjective ⟨d,hd'⟩
    obtain ⟨j,hj⟩ := b.surjective ⟨p d,hdp⟩
    have hi' : (b i).val = d := congrArg Subtype.val hi
    have hj' : (b j).val = p d := congrArg Subtype.val hj
    have hpij : p (b i).val = (b j).val := by rw [hi',hj']
    have hh := h (i,j)
    change (if p (b i).val = (b j).val then shorterGap i j else 0) ≤ N at hh
    rw [if_pos hpij, hpair i j hpij, hi'] at hh
    omega

lemma existence_threshold (hn : 2 ≤ n) (hp : Function.Involutive p) (hf : ∀ d, p d ≠ d) (N : ℕ) :
    (∃ r c, IsAssembly n p r c ∧ assemblyMaxGap n p r c ≤ N) ↔
      ((treesD n p).filter fun s => passD p s N).Nonempty := by
  constructor
  · rintro ⟨r,c,hr,hval⟩
    let s := (repsD p).filter fun d => r d ≠ d
    have hs : s ⊆ repsD p := Finset.filter_subset _ _
    have he : r = gluePerm p hp s := q_repr hp hf hr.1
    have hcard := glue_card hp hf hs
    have hc : Fintype.card ↥(Function.fixedPoints ⇑r) = 2*n := by simpa using Fintype.card_congr c.symm
    rw [← he, hc] at hcard
    have hsc : s.card = 2*n-3 := by omega
    have hconn : ∀ d e, Relation.EqvGen (fun x y => y = triangleTurn n x ∨ y = gluePerm p hp s x) d e := by
      rw [← he]
      exact hr.2.1
    have hcy := walk_cycle_of_connected hn hp hf hs hsc hconn
    refine ⟨s, Finset.mem_filter.mpr ⟨(tree_mem hp s).mpr ⟨hs,hsc,hcy⟩, ?_⟩⟩
    have ht (u : Perm (TriangleSide n)) (b : Fin (2*n) ≃ ↥(Function.fixedPoints ⇑u)) :=
      fun (hb : IsAssembly n p u b) (hv : assemblyMaxGap n p u b ≤ N) (hh : u = gluePerm p hp s) =>
        show passD p s N from by
          cases hh
          exact (pass_iff hp hf s hcy b hb N).mpr hv
    exact ht r c hr hval he
  · rintro ⟨s,hs⟩
    obtain ⟨hs,hpass⟩ := Finset.mem_filter.mp hs
    obtain ⟨hsub,hsc,hcy⟩ := (tree_mem hp s).mp hs
    let r := gluePerm p hp s
    have hc := glue_card hp hf hsub
    have hcard : Fintype.card ↥(Function.fixedPoints ⇑r) = 2*n := by change Fintype.card ↥(Function.fixedPoints ⇑(gluePerm p hp s)) = _; omega
    have hm : 0 < 2*n := by omega
    have hpos : 0 < Fintype.card ↥(Function.fixedPoints ⇑r) := by rwa [hcard]
    let x := Classical.choice (Fintype.card_pos_iff.mp hpos)
    obtain ⟨c,_,hnext,_⟩ := ordered_boundary (walkD p hp s) (fun d => glueAt p s d = d) hcy hm hcard x
    have hr : IsAssembly n p r c := by
      refine ⟨?_,cyclic_connected r hcy,hnext⟩
      intro d
      change glueAt p s d = d ∨ glueAt p s d = p d
      unfold glueAt
      split <;> simp
    exact ⟨r,c,hr,(pass_iff hp hf s hcy c hr N).mp hpass⟩

end OMA.S_mo_114783

open OMA.S_mo_114783

theorem OMA.solution : type_of% @OMA.S_mo_114783.main := by
  intro n hn _ p q b hp hf _ hb _
  classical
  let P : ℕ → Prop := fun k => ∃ r c, IsAssembly n p r c ∧ assemblyMaxGap n p r c = k
  have he : ∃ k, P k := ⟨_,q,b,hb,rfl⟩
  let k := Nat.find he
  have hk : P k := Nat.find_spec he
  have hkl (m : ℕ) (hm : P m) : k ≤ m := Nat.find_min' he hm
  have hkb : k < n := by
    obtain ⟨r,c,_,hr⟩ := hk
    have hh : assemblyMaxGap n p r c ≤ n - 1 := by
      unfold assemblyMaxGap
      apply Finset.sup_le
      intro ij _
      split_ifs
      · have h := gap_bound ij.1 ij.2
        omega
      · exact Nat.zero_le _
    omega
  have hth (N : ℕ) : ((treesD n p).filter fun s => passD p s N).card = 0 ↔ N < k := by
    rw [Finset.card_eq_zero, ← Finset.not_nonempty_iff_eq_empty, ← existence_threshold hn hp hf]
    constructor
    · intro h
      by_contra! hh
      obtain ⟨r,c,hr,hval⟩ := hk
      exact h ⟨r,c,hr,hval ▸ hh⟩
    · intro h hh
      obtain ⟨r,c,hr,hval⟩ := hh
      exact (Nat.not_le_of_lt h) ((hkl _ ⟨r,c,hr,rfl⟩).trans hval)
  have hmin : minimaxGap n p = k := by
    change ((Finset.range n).filter fun N => ((treesD n p).filter fun s => passD p s N).card = 0).card = k
    have hh : ((Finset.range n).filter fun N => ((treesD n p).filter fun s => passD p s N).card = 0) = Finset.range k := by
      ext N
      simp only [Finset.mem_filter, Finset.mem_range, hth]
      omega
    rw [hh, Finset.card_range]
  rw [hmin]
  exact ⟨hk, fun _ hm => hkl _ hm⟩