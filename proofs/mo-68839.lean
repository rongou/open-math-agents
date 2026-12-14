import OMAStatements.S_mo_68839
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_68839

theorem x191_part1 {G : Type*} [Group G] (C : ℕ → Type*) [∀ n, AddCommGroup (C n)]
    (d : ∀ n, C n →+ C (n + 1)) (act : ∀ n, G → C n →+ C n)
    (hC : IsEquivComplex C d act) (n : ℕ) :
    Equivalence (CohomRel d n) ∧
    ∃ Hact : G → Cohom d n → Cohom d n,
      (∀ g (x : Cocycles d n) (hx : d (n + 1) (act (n + 1) g x.1) = 0),
        Hact g (Quot.mk _ x) = Quot.mk _ ⟨act (n + 1) g x.1, hx⟩) ∧
      (∀ c, Hact 1 c = c) ∧
      (∀ g h c, Hact (g * h) c = Hact g (Hact h c)) := by
  obtain ⟨hdd, h1, hmul, hcomm⟩ := hC
  refine ⟨⟨fun x => ⟨0, by simp⟩, fun {x y} ⟨z, hz⟩ => ⟨-z, by simp [hz]⟩,
    fun {x y w} ⟨z, hz⟩ ⟨z', hz'⟩ => ⟨z + z', by simp [hz, hz']⟩⟩, ?_⟩
  have hcoc : ∀ g (x : Cocycles d n), d (n + 1) (act (n + 1) g x.1) = 0 := by
    intro g x; rw [hcomm, x.2, map_zero]
  refine ⟨fun g => Quot.lift (fun x => Quot.mk _ ⟨act (n + 1) g x.1, hcoc g x⟩) ?_, ?_, ?_, ?_⟩
  · intro x y ⟨z, hz⟩
    apply Quot.sound
    refine ⟨act n g z, ?_⟩
    simp only [hcomm, hz, map_sub]
  · intro g x hx; rfl
  · intro c
    induction c using Quot.ind with
    | mk x =>
      show Quot.mk _ _ = _
      congr 1
      exact Subtype.ext (h1 _ _)
  · intro g h c
    induction c using Quot.ind with
    | mk x =>
      show Quot.mk _ _ = Quot.mk _ _
      congr 1
      exact Subtype.ext (hmul _ _ _ _)

theorem x191_part2 {G : Type*} [Group G]
      (C D : ℕ → Type*) [∀ n, AddCommGroup (C n)] [∀ n, AddCommGroup (D n)]
      (dC : ∀ n, C n →+ C (n + 1)) (actC : ∀ n, G → C n →+ C n)
      (dD : ∀ n, D n →+ D (n + 1)) (actD : ∀ n, G → D n →+ D n)
      (hC : IsEquivComplex C dC actC) (hD : IsEquivComplex D dD actD)
      (f : ∀ n, C n →+ D n) (hf : IsEquivCochainMap dC actC dD actD f)
      (n : ℕ) (HactC : G → Cohom dC n → Cohom dC n) (HactD : G → Cohom dD n → Cohom dD n)
        (hHC : ∀ g (x : Cocycles dC n) (hx : dC (n + 1) (actC (n + 1) g x.1) = 0),
          HactC g (Quot.mk _ x) = Quot.mk _ ⟨actC (n + 1) g x.1, hx⟩)
        (hHD : ∀ g (y : Cocycles dD n) (hy : dD (n + 1) (actD (n + 1) g y.1) = 0),
          HactD g (Quot.mk _ y) = Quot.mk _ ⟨actD (n + 1) g y.1, hy⟩) :
        ∃ Hf : Cohom dC n → Cohom dD n,
          (∀ (x : Cocycles dC n) (hx : dD (n + 1) (f (n + 1) x.1) = 0),
            Hf (Quot.mk _ x) = Quot.mk _ ⟨f (n + 1) x.1, hx⟩) ∧
          (∀ g c, Hf (HactC g c) = HactD g (Hf c)) ∧
          (∀ (f' : ∀ n, C n →+ D n) (Hf' : Cohom dC n → Cohom dD n),
            (∀ (x : Cocycles dC n) (hx : dD (n + 1) (f' (n + 1) x.1) = 0),
              Hf' (Quot.mk _ x) = Quot.mk _ ⟨f' (n + 1) x.1, hx⟩) →
            (∀ (x : Cocycles dC n), dD (n + 1) (f' (n + 1) x.1) = 0) →
            (∃ (h : ∀ m, C (m + 1) →+ D m),
              ∀ x : C (n + 1), f (n + 1) x - f' (n + 1) x =
                dD n (h n x) + h (n + 1) (dC (n + 1) x)) →
            ∀ c, Hf c = Hf' c) ∧
          (∀ Hinv : Cohom dD n → Cohom dC n,
            (∀ c, Hinv (Hf c) = c) → (∀ c, Hf (Hinv c) = c) →
            ∀ g c, Hinv (HactD g c) = HactC g (Hinv c)) := by
  obtain ⟨hfd, hfa⟩ := hf
  obtain ⟨-, -, -, hCc⟩ := hC
  obtain ⟨-, -, -, hDc⟩ := hD
  have hcoc : ∀ (x : Cocycles dC n), dD (n + 1) (f (n + 1) x.1) = 0 := by
    intro x; rw [hfd, x.2, map_zero]
  have hcC : ∀ g (x : Cocycles dC n), dC (n + 1) (actC (n + 1) g x.1) = 0 := by
    intro g x; rw [hCc, x.2, map_zero]
  have hcD : ∀ g (x : Cocycles dD n), dD (n + 1) (actD (n + 1) g x.1) = 0 := by
    intro g x; rw [hDc, x.2, map_zero]
  let Hf : Cohom dC n → Cohom dD n :=
    Quot.lift (fun x => Quot.mk _ ⟨f (n + 1) x.1, hcoc x⟩) (by
      intro x y ⟨z, hz⟩
      apply Quot.sound
      refine ⟨f n z, ?_⟩
      simp only [hfd, hz, map_sub])
  have hequiv : ∀ g c, Hf (HactC g c) = HactD g (Hf c) := by
    intro g c
    induction c using Quot.ind with
    | mk x =>
      rw [hHC g x (hcC g x)]
      show Quot.mk _ _ = HactD g (Quot.mk _ _)
      rw [hHD g _ (hcD g ⟨f (n + 1) x.1, hcoc x⟩)]
      congr 1
      exact Subtype.ext (hfa _ _ _)
  refine ⟨Hf, fun x hx => rfl, hequiv, ?_, ?_⟩
  · intro f' Hf' hHf' hc' ⟨h, hh⟩ c
    induction c using Quot.ind with
    | mk x =>
      rw [hHf' x (hc' x)]
      apply Quot.sound
      refine ⟨h n x.1, ?_⟩
      show _ = f (n + 1) x.1 - f' (n + 1) x.1
      rw [hh x.1, x.2, map_zero, add_zero]
  · intro Hinv hl hr g c
    conv_lhs => rw [← hr c]
    rw [← hequiv, hl]

theorem x191_part3 {G : Type*} [Group G] (C : ℕ → Type*) [∀ n, AddCommGroup (C n)]
      (d : ∀ n, C n →+ C (n + 1)) (act : ∀ n, G → C n →+ C n)
      (hC : IsEquivComplex C d act) :
      (∀ n (x : C n), (∀ g, act n g x = x) → ∀ g, act (n + 1) g (d n x) = d n x) ∧
      (∀ n (Hact : G → Cohom d n → Cohom d n),
        (∀ g (x : Cocycles d n) (hx : d (n + 1) (act (n + 1) g x.1) = 0),
          Hact g (Quot.mk _ x) = Quot.mk _ ⟨act (n + 1) g x.1, hx⟩) →
        ∀ (x : Cocycles d n), (∀ g, act (n + 1) g x.1 = x.1) →
          ∀ g, Hact g (Quot.mk _ x) = Quot.mk _ x) := by
  obtain ⟨-, -, -, hcomm⟩ := hC
  refine ⟨fun n x hx g => by rw [← hcomm, hx], ?_⟩
  intro n Hact hH x hx g
  have h0 : d (n + 1) (act (n + 1) g x.1) = 0 := by rw [hx]; exact x.2
  rw [hH g x h0]
  congr 1
  exact Subtype.ext (hx g)

theorem x191_part4 {G : Type*} [Group G] (C : ℕ → ℕ → Type*) [∀ k n, AddCommGroup (C k n)]
      (d : ∀ k n, C k n →+ C k (n + 1))
      (act : ∀ k n, G → C k n →+ C k n)
      (π : ∀ k n, C (k + 1) n →+ C k n)
      (hC : ∀ k, IsEquivComplex (C k) (d k) (act k))
      (hπ : ∀ k, IsEquivCochainMap (d (k + 1)) (act (k + 1)) (d k) (act k) (π k)) :
      ∃ (dLim : ∀ n, InvLim C π n → InvLim C π (n + 1))
        (actLim : ∀ n, G → InvLim C π n → InvLim C π n),
        (∀ n s k, (dLim n s).1 k = d k n (s.1 k)) ∧
        (∀ n g s k, (actLim n g s).1 k = act k n g (s.1 k)) ∧
        (∀ n s k, (dLim (n + 1) (dLim n s)).1 k = 0) ∧
        (∀ n s, actLim n 1 s = s) ∧
        (∀ n g h s, actLim n (g * h) s = actLim n g (actLim n h s)) ∧
        (∀ n g s, dLim n (actLim n g s) = actLim (n + 1) g (dLim n s)) ∧
        (∀ m n (Hactm : G → Cohom (d m) n → Cohom (d m) n),
          (∀ g (x : Cocycles (d m) n) (hx : d m (n + 1) (act m (n + 1) g x.1) = 0),
            Hactm g (Quot.mk _ x) = Quot.mk _ ⟨act m (n + 1) g x.1, hx⟩) →
          ∀ (s : InvLim C π (n + 1)) (hs : ∀ k, d k (n + 1) (s.1 k) = 0) (g : G)
            (hgs : d m (n + 1) ((actLim (n + 1) g s).1 m) = 0),
            Hactm g (Quot.mk _ ⟨s.1 m, hs m⟩) =
              Quot.mk _ ⟨(actLim (n + 1) g s).1 m, hgs⟩) := by
  refine ⟨fun n s => ⟨fun k => d k n (s.1 k), fun k => by
      rw [← (hπ k).1, s.2 k]⟩,
    fun n g s => ⟨fun k => act k n g (s.1 k), fun k => by
      rw [(hπ k).2, s.2 k]⟩,
    fun n s k => rfl, fun n g s k => rfl, fun n s k => (hC k).1 n _, ?_, ?_, ?_, ?_⟩
  · intro n s
    exact Subtype.ext (funext fun k => (hC k).2.1 n _)
  · intro n g h s
    exact Subtype.ext (funext fun k => (hC k).2.2.1 n g h _)
  · intro n g s
    exact Subtype.ext (funext fun k => (hC k).2.2.2 n g _)
  · intro m n Hactm hH s hs g hgs
    exact hH g ⟨s.1 m, hs m⟩ hgs

end OMA.S_mo_68839

theorem OMA.solution : type_of% @OMA.S_mo_68839.main :=
  ⟨fun C _ d act hC n => OMA.S_mo_68839.x191_part1 C d act hC n,
   fun C D _ _ dC actC dD actD hC hD f hf n HC HD hHC hHD =>
     OMA.S_mo_68839.x191_part2 C D dC actC dD actD hC hD f hf n HC HD hHC hHD,
   fun C _ d act hC => OMA.S_mo_68839.x191_part3 C d act hC,
   fun C _ d act π hC hπ => OMA.S_mo_68839.x191_part4 C d act π hC hπ⟩
