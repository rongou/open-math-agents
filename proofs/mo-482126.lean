import OMAStatements.S_mo_482126

open OMA.S_mo_482126
open Set Filter Function TopologicalSpace
open scoped Topology

namespace OMA.Counter482126

abbrev X := Option (ℕ × ℝ)

def L : Filter X := pure none ⊔ map some (cofinite ×ˢ cofinite)

noncomputable instance : TopologicalSpace X :=
  TopologicalSpace.mkOfNhds (update pure none L)

lemma nh (x : X) : nhds x = update pure none L x :=
  nhds_mkOfNhds_single le_sup_left x

def B (s : Set ℕ) (t : Set ℝ) : Set X :=
  {q | ∀ a, q = some a → a.1 ∈ s ∧ a.2 ∈ t}

lemma memB (s : Set ℕ) (t : Set ℝ) (hs : s ∈ cofinite) (ht : t ∈ cofinite) :
    B s t ∈ L := by
  rw [L, mem_sup, mem_pure, mem_map]
  refine ⟨by simp [B], ?_⟩
  apply mem_of_superset (prod_mem_prod hs ht)
  intro a ha
  change ∀ b, some a = some b → b.1 ∈ s ∧ b.2 ∈ t
  intro b hb
  cases Option.some.inj hb
  exact ha

lemma subB {u : Set X} (hu : u ∈ L) :
    ∃ s ∈ (cofinite : Filter ℕ), ∃ t ∈ (cofinite : Filter ℝ), B s t ⊆ u := by
  rw [L, mem_sup, mem_pure, mem_map, mem_prod_iff] at hu
  obtain ⟨hn, s, hs, t, ht, hst⟩ := hu
  refine ⟨s, hs, t, ht, ?_⟩
  intro q hq
  cases q with
  | none => exact hn
  | some a => exact hst (hq a rfl)

lemma avoid {A : Type*} (f : ℕ × ℝ → A) (p : ℕ → X)
    (h : ∀ i j a b, i < j → p i = some a → p j = some b → f a ≠ f b)
    (S : Set A) (hS : S.Finite) :
    ∀ᶠ n in atTop, ∀ a, p n = some a → f a ∉ S := by
  have hv (v : A) : ∀ᶠ n in atTop, ∀ a, p n = some a → f a ≠ v := by
    by_cases he : ∃ i a, p i = some a ∧ f a = v
    · obtain ⟨i, a, hi, hv⟩ := he
      filter_upwards [eventually_gt_atTop i] with j hj b hb
      exact hv ▸ h i j a b hj hi hb |>.symm
    · exact Eventually.of_forall fun n a ha hv => he ⟨n, a, ha, hv⟩
  filter_upwards [(eventually_all_finite hS).2 (fun v _ => hv v)] with n hn a ha hm
  exact hn (f a) hm a ha rfl

lemma w : IsWSpace X := by
  classical
  intro x
  cases x with
  | some a =>
    refine ⟨fun _ _ => {some a}, ?_, ?_⟩
    · intro n h
      rw [nh, update_of_ne (by simp), mem_pure]
      simp
    · intro p hp
      rw [nh, update_of_ne (by simp), tendsto_pure]
      exact Eventually.of_forall fun n => by simpa using hp n
  | none =>
    let σ (n : ℕ) (h : Fin n → X) :=
      B (range (fun i => ((h i).getD (0,0)).1))ᶜ
        (range (fun i => ((h i).getD (0,0)).2))ᶜ
    refine ⟨σ, ?_, ?_⟩
    · intro n h
      rw [nh, update_self]
      exact memB _ _ (finite_range _).compl_mem_cofinite (finite_range _).compl_mem_cofinite
    · intro p hp
      rw [nh, update_self]
      intro u hu
      obtain ⟨s, hs, t, ht, hsub⟩ := subB hu
      have hd : ∀ i j a b, i < j → p i = some a → p j = some b →
          a.1 ≠ b.1 ∧ a.2 ≠ b.2 := by
        intro i j a b hij hi hj
        have hh := hp j b hj
        constructor
        · intro he
          exact hh.1 ⟨⟨i, hij⟩, by simpa [hi] using he⟩
        · intro he
          exact hh.2 ⟨⟨i, hij⟩, by simpa [hi] using he⟩
      have e₁ := avoid Prod.fst p (fun i j a b hij hi hj => (hd i j a b hij hi hj).1) sᶜ (mem_cofinite.1 hs)
      have e₂ := avoid Prod.snd p (fun i j a b hij hi hj => (hd i j a b hij hi hj).2) tᶜ (mem_cofinite.1 ht)
      change ∀ᶠ n in atTop, p n ∈ u
      filter_upwards [e₁, e₂] with n h₁ h₂
      apply hsub
      intro a ha
      exact ⟨by simpa using h₁ a ha, by simpa using h₂ a ha⟩

lemma pseudo : HasCountablePseudocharacter X := by
  classical
  intro x
  cases x with
  | some a =>
    refine ⟨fun _ => {some a}, fun _ => ?_, by ext q; simp⟩
    intro q hq
    have h : q = some a := hq
    subst q
    rw [update_of_ne (by simp), mem_pure]
    simp
  | none =>
    refine ⟨fun n => B {n}ᶜ univ, ?_, ?_⟩
    · intro n q hq
      cases q with
      | none =>
        rw [update_self]
        exact memB _ _ (finite_singleton _).compl_mem_cofinite univ_mem
      | some a =>
        rw [update_of_ne (by simp), mem_pure]
        exact hq
    · ext q
      cases q with
      | none => simp [B]
      | some a =>
        simp only [mem_iInter, B, mem_setOf_eq, mem_singleton_iff, Option.some_ne_none, iff_false]
        intro hh
        exact (hh a.1 a rfl).1 rfl

lemma notFirst : ¬ FirstCountableTopology X := by
  classical
  intro h
  have hl : L.IsCountablyGenerated := by
    rw [← update_self (f := (pure : X → Filter X)) (a := none) (v := L), ← nh]
    infer_instance
  obtain ⟨u, hu⟩ := L.exists_antitone_basis
  choose s hs t ht hsub using fun n => subB (hu.mem n)
  have hc : (⋃ n, (t n)ᶜ).Countable :=
    countable_iUnion fun n => (mem_cofinite.1 (ht n)).countable
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r ∉ ⋃ n, (t n)ᶜ := by
    by_contra! hh
    exact not_countable_univ (hc.mono fun r _ => hh r)
  obtain ⟨n, hn⟩ := hu.mem_iff.1 (memB univ {r}ᶜ univ_mem (finite_singleton _).compl_mem_cofinite)
  obtain ⟨k, hk⟩ : (s n).Nonempty := Filter.nonempty_of_mem (hs n)
  have hrt : r ∈ t n := by
    by_contra hrt
    exact hr (mem_iUnion.2 ⟨n, hrt⟩)
  have hb : some (k,r) ∈ B (s n) (t n) := by simp [B, hk, hrt]
  exact (hn (hsub n hb) (k,r) rfl).2 rfl

end OMA.Counter482126

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_482126.main) := by
  intro h
  exact OMA.Counter482126.notFirst (h _ OMA.Counter482126.w OMA.Counter482126.pseudo)
