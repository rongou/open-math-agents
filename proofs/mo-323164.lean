import OMAStatements.S_mo_323164

namespace OMA.S_mo_323164

def s0 : State Bool := ⟨blockAnt, ∅⟩

def V : Finset Cell := {(-2, -1), (-2, 0), (-1, -1), (-1, 0), (-1, 1), (0, -1), (0, 0), (0, 1),
  (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (2, 2), (2, 3), (2, 4), (3, 3), (3, 4)}

theorem p44_black : (run 44 s0).black = ∅ := by decide +kernel
theorem p44_ants : ∀ b, (run 44 s0).ants b = blockAnt b := by decide +kernel

theorem p44 : run 44 s0 = s0 := by
  have h1 := p44_black
  have h2 := p44_ants
  generalize run 44 s0 = s at h1 h2
  obtain ⟨a, bl⟩ := s
  simp only at h1 h2
  subst h1
  have : a = blockAnt := funext h2
  subst this; rfl

theorem inV44 : ∀ t : Fin 44, (∀ b : Bool, ((run t.val s0).ants b).cell ∈ V) ∧
    (run t.val s0).black ⊆ V := by decide +kernel

theorem ne44 : ∀ t : Fin 44, t.val ≠ 0 → (run t.val s0).black ≠ ∅ ∨
    ∀ b, ((run t.val s0).ants b).heading ≠ 3 := by decide +kernel

theorem Vdiff : ∀ x ∈ V, ∀ y ∈ V, x.2 = y.2 → -4 < x.1 - y.1 ∧ x.1 - y.1 < 4 := by
  decide +kernel

theorem run_mod (t : ℕ) : run t s0 = run (t % 44) s0 := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases h : t < 44
    · rw [Nat.mod_eq_of_lt h]
    · obtain ⟨k, rfl⟩ : ∃ k, t = k + 44 := ⟨t - 44, by omega⟩
      have : run (k + 44) s0 = run k s0 := by
        unfold run
        rw [Function.iterate_add_apply]
        have := p44; unfold run at this; rw [this]
      rw [this, ih k (by omega)]
      congr 1
      omega

theorem inV (t : ℕ) : (∀ b : Bool, ((run t s0).ants b).cell ∈ V) ∧ (run t s0).black ⊆ V := by
  rw [run_mod]
  exact inV44 ⟨t % 44, Nat.mod_lt _ (by norm_num)⟩

theorem uniq {i j : ℕ} {x y : Cell} (hx : x ∈ V) (hy : y ∈ V)
    (h : translate i x = translate j y) : i = j ∧ x = y := by
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  simp only [translate, Prod.mk.injEq] at h
  have := Vdiff _ hx _ hy h.2
  simp only at this
  have hij : i = j := by omega
  subst hij
  refine ⟨rfl, ?_⟩
  simp only [Prod.mk.injEq]; omega

theorem run_succ {ι : Type} [Fintype ι] (t : ℕ) (s : State ι) :
    run (t + 1) s = step (run t s) := by
  unfold run; rw [Function.iterate_succ_apply']

theorem advance_translate (bl : Bool) (i : ℕ) (a : Ant) :
    advance bl (translateAnt i a) = translateAnt i (advance bl a) := by
  obtain ⟨⟨c1, c2⟩, h⟩ := a
  simp only [advance, translateAnt, translate, Ant.mk.injEq, and_true, Prod.mk.injEq]
  ring

theorem decomp (n t : ℕ) :
    (∀ p : Fin n × Bool, (run t (initial n)).ants p = translateAnt p.1 ((run t s0).ants p.2)) ∧
    ∀ c, c ∈ (run t (initial n)).black ↔
      ∃ i : Fin n, ∃ c0 ∈ (run t s0).black, c = translate i c0 := by
  induction t with
  | zero =>
    refine ⟨fun p => rfl, fun c => ?_⟩
    simp [run, initial, s0]
  | succ t ih =>
    obtain ⟨ihA, ihB⟩ := ih
    obtain ⟨hVa, hVb⟩ := inV t
    have key : ∀ (i : Fin n) (c0 : Cell), c0 ∈ V →
        (translate i c0 ∈ (run t (initial n)).black ↔ c0 ∈ (run t s0).black) := by
      intro i c0 hc0
      rw [ihB]
      constructor
      · rintro ⟨j, c1, hc1, he⟩
        obtain ⟨-, rfl⟩ := uniq hc0 (hVb hc1) he
        exact hc1
      · intro h; exact ⟨i, c0, h, rfl⟩
    refine ⟨fun p => ?_, fun c => ?_⟩
    · rw [run_succ, run_succ]
      simp only [step]
      rw [ihA p, ← advance_translate]
      congr 1
      exact decide_eq_decide.2 (key p.1 _ (hVa p.2))
    · rw [run_succ, run_succ]
      simp only [step, Finset.mem_symmDiff, occupied, Finset.mem_image, Finset.mem_univ,
        true_and, ihA, translateAnt]
      constructor
      · rintro (⟨hb, hno⟩ | ⟨⟨p, hp⟩, hnb⟩)
        · obtain ⟨i, c0, hc0, rfl⟩ := (ihB c).1 hb
          refine ⟨i, c0, Or.inl ⟨hc0, ?_⟩, rfl⟩
          rintro ⟨b, hb'⟩
          exact hno ⟨(i, b), by rw [hb']⟩
        · subst hp
          refine ⟨p.1, _, Or.inr ⟨⟨p.2, rfl⟩, ?_⟩, rfl⟩
          intro h
          exact hnb ((key p.1 _ (hVa p.2)).2 h)
      · rintro ⟨i, c0, (⟨hc0, hno⟩ | ⟨⟨b, hb⟩, hnb⟩), rfl⟩
        · refine Or.inl ⟨(key i c0 (hVb hc0)).2 hc0, ?_⟩
          rintro ⟨p, hp⟩
          obtain ⟨-, he⟩ := uniq (hVa p.2) (hVb hc0) hp
          exact hno ⟨p.2, he⟩
        · subst hb
          refine Or.inr ⟨⟨(i, b), rfl⟩, ?_⟩
          intro h
          exact hnb ((key i _ (hVa b)).1 h)

end OMA.S_mo_323164

open OMA.S_mo_323164 in
theorem OMA.solution : type_of% @OMA.S_mo_323164.main := by
  intro n hn
  refine ⟨⟨⟨by norm_num, ?_⟩, ?_⟩, ?_⟩
  · obtain ⟨hA, hB⟩ := decomp n 44
    rw [p44] at hA hB
    refine ⟨?_, ?_⟩
    · ext c
      rw [hB]
      simp [s0, initial]
    · congr 1
      funext p
      rw [hA]
      rfl
  · rintro t ⟨ht, hs⟩
    by_contra hlt
    rw [not_le] at hlt
    rcases ne44 ⟨t, hlt⟩ (by simp; omega) with hne | hne
    · obtain ⟨c0, hc0⟩ := Finset.nonempty_iff_ne_empty.2 hne
      have hB := (decomp n t).2 (translate 0 c0)
      have : translate 0 c0 ∈ (run t (initial n)).black :=
        hB.2 ⟨⟨0, hn⟩, c0, hc0, rfl⟩
      rw [hs.1] at this
      simp [initial] at this
    · have hmem : (initial n).ants (⟨0, hn⟩, false) ∈ Finset.univ.image (run t (initial n)).ants := by
        rw [hs.2]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      obtain ⟨p, -, hp⟩ := Finset.mem_image.1 hmem
      rw [(decomp n t).1] at hp
      have := congrArg Ant.heading hp
      exact hne p.2 this
  · intro i j hij a b t u h
    rw [(decomp n t).1, (decomp n u).1] at h
    simp only [translateAnt] at h
    exact hij (Fin.ext (uniq ((inV t).1 a) ((inV u).1 b) h).1)
