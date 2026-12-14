import OMAStatements.S_mo_451749
import Mathlib.Data.Set.Finite.Lattice

open OMA.S_mo_451749

private lemma line_reach_zero (n : ℤ) : pendantLine.Reachable (some n) (some 0) := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, n.natAbs = k := ⟨n.natAbs, rfl⟩
  induction k generalizing n with
  | zero =>
    have hn : n = 0 := Int.natAbs_eq_zero.mp hk
    rw [hn]
  | succ k ih =>
    by_cases hpos : 0 < n
    · have hstep : pendantLine.Adj (some n) (some (n - 1)) :=
        Or.inl ⟨n, n - 1, rfl, rfl, Or.inr (by omega)⟩
      have hreach : pendantLine.Reachable (some (n - 1)) (some 0) := ih (n - 1) (by omega)
      exact hstep.reachable.trans hreach
    · have hstep : pendantLine.Adj (some n) (some (n + 1)) :=
        Or.inl ⟨n, n + 1, rfl, rfl, Or.inl (by omega)⟩
      have hreach : pendantLine.Reachable (some (n + 1)) (some 0) := ih (n + 1) (by omega)
      exact hstep.reachable.trans hreach

private lemma pendant_walk_bound_aux {u₀ u : Option ℤ} (p : pendantLine.Walk u₀ u) :
    ∀ {m : ℤ}, u₀ = some m → (p.length : ℤ) < m →
      ∃ k : ℤ, u = some k ∧ (k - m).natAbs ≤ p.length := by
  induction p with
  | nil =>
    intro m hm _
    exact ⟨m, hm, by simp⟩
  | @cons a b c hab p ih =>
    intro m hm hlt
    subst hm
    have hlen : (SimpleGraph.Walk.cons hab p).length = p.length + 1 := rfl
    rcases hab with ⟨x, y, hx, hy, hxy⟩ | ⟨hnone, _⟩ | ⟨h0, _⟩
    · have hxm : m = x := Option.some.inj hx
      subst hxm
      have hmb : (p.length : ℤ) < y := by
        rcases hxy with hxy | hxy <;> omega
      obtain ⟨k, hk, hdist⟩ := ih hy hmb
      refine ⟨k, hk, ?_⟩
      rw [hlen]
      rcases hxy with hxy | hxy <;> omega
    · cases hnone
    · have : m = 0 := Option.some.inj h0
      omega

private lemma line_walk_bound {a b : ℤ} (p : lineGraph.Walk a b) : (b - a).natAbs ≤ p.length := by
  induction p with
  | nil => simp
  | @cons x y z hxy p ih =>
    simp only [SimpleGraph.Walk.length_cons]
    rcases hxy with hxy | hxy <;> omega

private lemma exists_line_walk (a b : ℤ) :
    ∃ p : lineGraph.Walk a b, p.length = (b - a).natAbs := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (b - a).natAbs = k := ⟨(b - a).natAbs, rfl⟩
  induction k generalizing a with
  | zero =>
    have hab : a = b := by omega
    subst hab
    exact ⟨.nil, by simp⟩
  | succ k ih =>
    by_cases hlt : a < b
    · have hstep : lineGraph.Adj a (a + 1) := Or.inl rfl
      obtain ⟨p, hp⟩ := ih (a + 1) (by omega)
      refine ⟨.cons hstep p, ?_⟩
      simp only [SimpleGraph.Walk.length_cons, hp]
      omega
    · have hstep : lineGraph.Adj a (a - 1) := Or.inr (by omega)
      obtain ⟨p, hp⟩ := ih (a - 1) (by omega)
      refine ⟨.cons hstep p, ?_⟩
      simp only [SimpleGraph.Walk.length_cons, hp]
      omega

private lemma exists_pendant_walk (a b : ℤ) :
    ∃ p : pendantLine.Walk (some a) (some b), p.length = (b - a).natAbs := by
  obtain ⟨p, hp⟩ := exists_line_walk a b
  have hmap : ∀ {x y : ℤ}, lineGraph.Adj x y → pendantLine.Adj (some x) (some y) :=
    fun h => Or.inl ⟨_, _, rfl, rfl, h⟩
  exact ⟨p.map ⟨some, hmap⟩, by simpa using hp⟩

theorem OMA.solution : type_of% @OMA.S_mo_451749.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨fun u v => ?_⟩
    have h0 : ∀ x : Option ℤ, pendantLine.Reachable x (some 0) := by
      intro x
      cases x with
      | none =>
        have hadj : pendantLine.Adj none (some 0) := Or.inr (Or.inl ⟨rfl, rfl⟩)
        exact hadj.reachable
      | some n => exact line_reach_zero n
    exact (h0 u).trans (h0 v).symm
  · intro v
    cases v with
    | none =>
      refine (Set.finite_singleton (some (0 : ℤ))).subset fun w hw => ?_
      rcases hw with ⟨_, _, h, _, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩
      · cases h
      · exact Set.mem_singleton _
      · cases h
    | some n =>
      refine (((Set.finite_singleton (none : Option ℤ)).union
        (Set.finite_singleton (some (n + 1)))).union
        (Set.finite_singleton (some (n - 1)))).subset fun w hw => ?_
      rcases hw with ⟨a, b, ha, rfl, hab⟩ | ⟨h, _⟩ | ⟨_, rfl⟩
      · have han : n = a := Option.some.inj ha
        rcases hab with rfl | hba
        · exact Or.inl (Or.inr (by simp [han]))
        · have hbn : b = n - 1 := by omega
          exact Or.inr (by simp [hbn])
      · cases h
      · exact Or.inl (Or.inl rfl)
  · intro r
    let m : ℤ := (r : ℤ) + 1
    refine ⟨some m, ?_⟩
    have hmem_p : ∀ u : Option ℤ, u ∈ ball pendantLine (some m) r ↔
        ∃ k : ℤ, u = some k ∧ (k - m).natAbs ≤ r := by
      intro u
      constructor
      · rintro ⟨p, hp⟩
        obtain ⟨k, rfl, hk⟩ := pendant_walk_bound_aux p rfl (by omega)
        exact ⟨k, rfl, by omega⟩
      · rintro ⟨k, rfl, hk⟩
        obtain ⟨p, hp⟩ := exists_pendant_walk m k
        exact ⟨p, by omega⟩
    have hmem_l : ∀ z : ℤ, z ∈ ball lineGraph 0 r ↔ z.natAbs ≤ r := by
      intro z
      constructor
      · rintro ⟨p, hp⟩
        have := line_walk_bound p
        simp only [sub_zero] at this
        omega
      · intro hz
        obtain ⟨p, hp⟩ := exists_line_walk 0 z
        simp only [sub_zero] at hp
        exact ⟨p, by omega⟩
    let toF : ball pendantLine (some m) r → ball lineGraph 0 r := fun ⟨u, hu⟩ =>
      let h := (hmem_p u).mp hu
      ⟨h.choose - m, (hmem_l _).mpr h.choose_spec.2⟩
    let invF : ball lineGraph 0 r → ball pendantLine (some m) r := fun ⟨z, hz⟩ =>
      ⟨some (z + m), (hmem_p _).mpr ⟨z + m, rfl, by simpa using (hmem_l z).mp hz⟩⟩
    have htoF : ∀ (k : ℤ) (hk : some k ∈ ball pendantLine (some m) r),
        (toF ⟨some k, hk⟩).1 = k - m := by
      intro k hk
      dsimp only [toF]
      have hspec := ((hmem_p (some k)).mp hk).choose_spec.1
      have hkeq : ((hmem_p (some k)).mp hk).choose = k := Option.some.inj hspec.symm
      rw [hkeq]
    refine ⟨⟨toF, invF, ?_, ?_⟩, ?_, ?_⟩
    · rintro ⟨u, hu⟩
      obtain ⟨k, rfl, _⟩ := (hmem_p u).mp hu
      apply Subtype.ext
      change some ((toF ⟨some k, hu⟩).1 + m) = some k
      rw [htoF k hu]
      simp
    · rintro ⟨z, hz⟩
      apply Subtype.ext
      dsimp only [invF]
      rw [htoF (z + m) ((hmem_p _).mpr ⟨z + m, rfl, by simpa using (hmem_l z).mp hz⟩)]
      omega
    · dsimp only [Equiv.coe_fn_mk]
      rw [htoF m ⟨.nil, Nat.zero_le r⟩]
      omega
    · rintro ⟨u, hu⟩ ⟨v, hv⟩
      obtain ⟨a, rfl, ha⟩ := (hmem_p u).mp hu
      obtain ⟨b, rfl, hb⟩ := (hmem_p v).mp hv
      dsimp only [Equiv.coe_fn_mk]
      rw [htoF a hu, htoF b hv]
      constructor
      · intro hadj
        rcases hadj with ⟨x, y, hx, hy, hxy⟩ | ⟨h, _⟩ | ⟨_, h⟩
        · have hxa : a = x := Option.some.inj hx
          have hyb : b = y := Option.some.inj hy
          rcases hxy with hxy | hxy
          · exact Or.inl (by omega)
          · exact Or.inr (by omega)
        · cases h
        · cases h
      · intro hadj
        rcases hadj with hadj | hadj
        · exact Or.inl ⟨a, b, rfl, rfl, Or.inl (by omega)⟩
        · exact Or.inl ⟨a, b, rfl, rfl, Or.inr (by omega)⟩
  · intro v ⟨e, hroot, hadj⟩
    have hadj1 : pendantLine.Adj (some 0) none := Or.inr (Or.inr ⟨rfl, rfl⟩)
    have hadj2 : pendantLine.Adj (some 0) (some 1) := Or.inl ⟨0, 1, rfl, rfl, Or.inl rfl⟩
    have hadj3 : pendantLine.Adj (some 0) (some (-1)) := Or.inl ⟨0, -1, rfl, rfl, Or.inr (by omega)⟩
    have h0 : some (0 : ℤ) ∈ ball pendantLine (some 0) 1 := ⟨.nil, Nat.zero_le 1⟩
    have hnone : none ∈ ball pendantLine (some 0) 1 := ⟨.cons hadj1 .nil, by simp⟩
    have hpos : some (1 : ℤ) ∈ ball pendantLine (some 0) 1 := ⟨.cons hadj2 .nil, by simp⟩
    have hneg : some (-1 : ℤ) ∈ ball pendantLine (some 0) 1 := ⟨.cons hadj3 .nil, by simp⟩
    let p0 : ball pendantLine (some 0) 1 := ⟨some 0, h0⟩
    let p1 : ball pendantLine (some 0) 1 := ⟨none, hnone⟩
    let p2 : ball pendantLine (some 0) 1 := ⟨some 1, hpos⟩
    let p3 : ball pendantLine (some 0) 1 := ⟨some (-1), hneg⟩
    have ha1 : lineGraph.Adj v (e p1).1 := by
      have h := (hadj p0 p1).mp hadj1
      rwa [hroot] at h
    have ha2 : lineGraph.Adj v (e p2).1 := by
      have h := (hadj p0 p2).mp hadj2
      rwa [hroot] at h
    have ha3 : lineGraph.Adj v (e p3).1 := by
      have h := (hadj p0 p3).mp hadj3
      rwa [hroot] at h
    have hne12 : (e p1).1 ≠ (e p2).1 := fun h => by
      have : p1 = p2 := e.injective (Subtype.ext h)
      cases congrArg Subtype.val this
    have hne13 : (e p1).1 ≠ (e p3).1 := fun h => by
      have : p1 = p3 := e.injective (Subtype.ext h)
      cases congrArg Subtype.val this
    have hne23 : (e p2).1 ≠ (e p3).1 := fun h => by
      have : p2 = p3 := e.injective (Subtype.ext h)
      have := Option.some.inj (congrArg Subtype.val this)
      omega
    rcases ha1 with h1 | h1 <;> rcases ha2 with h2 | h2 <;> rcases ha3 with h3 | h3 <;> omega
