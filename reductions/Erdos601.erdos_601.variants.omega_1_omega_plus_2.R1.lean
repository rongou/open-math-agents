import FormalConjectures.ErdosProblems.«601»

-- Reduction Erdos601.erdos_601.variants.omega_1_omega_plus_2.R1 of Erdős Problem 601 (ω₁^(ω+2))
-- Credit: @DiscoCharlie
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Universe-Monomorphic Ray-Free Obstructions Reduction of Erdős Problem 601 at `ω₁^(ω+2)`

Reduces `Erdos601.erdos_601.variants.omega_1_omega_plus_2` (universe-polymorphic `Ordinal.{u}`)
to `Ordinal.{0}` and extracts ray-free obstructions:
1. `H1`: **Ray-Free Obstructions (`No K_{ℵ₀}` and `No K_{ℵ₀, ℵ₀}`)** — any ray-free graph `G`
   on `(ω_ 1 ^ (ω + 2) : Ordinal.{0}).ToType` contains neither an infinite clique `K_{ℵ₀}` nor
   an infinite complete bipartite subgraph `K_{ℵ₀, ℵ₀}`.
2. `H2`: **Independent-Set Extraction Core at `ω₁^(ω+2)` in `Type 0`** — every ray-free,
   `K_{ℵ₀}`-free, `K_{ℵ₀, ℵ₀}`-free graph on `(ω_ 1 ^ (ω + 2) : Ordinal.{0}).ToType` has an
   independent set of order type `ω₁^(ω+2)`.

`main` proves `Ordinal.lift.{u, 0} (ω_ 1 ^ (ω + 2)) = (ω_ 1 ^ (ω + 2) : Ordinal.{u})` and
transports any graph on `(ω_ 1 ^ (ω + 2) : Ordinal.{u}).ToType` across the resulting order
isomorphism to `Type 0`.
-/

namespace OMA.R_Erdos601_erdos_601_variants_omega_1_omega_plus_2_R1

open Ordinal SimpleGraph

private lemma lift_iSup_nat.{u} (f : ℕ → Ordinal.{0}) :
    Ordinal.lift.{u, 0} (⨆ n : ℕ, f n) = ⨆ n : ℕ, Ordinal.lift.{u, 0} (f n) := by
  have hbdd₀ : BddAbove (Set.range f) := Ordinal.bddAbove_of_small
  have hbdd : BddAbove (Set.range fun n : ℕ => Ordinal.lift.{u, 0} (f n)) :=
    Ordinal.bddAbove_of_small
  refine le_antisymm ?_ (ciSup_le fun n => Ordinal.lift_le.mpr (le_ciSup hbdd₀ n))
  refine le_of_forall_lt fun x hx => ?_
  obtain ⟨y, rfl⟩ := Ordinal.mem_range_lift_of_le (le_of_lt hx)
  have hylt : y < ⨆ n : ℕ, f n := Ordinal.lift_lt.mp hx
  have hex : ∃ n : ℕ, y < f n := by
    by_contra h
    push Not at h
    exact not_le_of_gt hylt (ciSup_le h)
  obtain ⟨n, hn⟩ := hex
  exact lt_of_lt_of_le (Ordinal.lift_lt.mpr hn) (le_ciSup hbdd n)

private lemma lift_opow_nat.{u} (a : Ordinal.{0}) (n : ℕ) :
    Ordinal.lift.{u, 0} (a ^ (n : Ordinal.{0})) =
      (Ordinal.lift.{u, 0} a) ^ (n : Ordinal.{u}) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, Ordinal.opow_add_one, Ordinal.lift_mul, ih,
      Nat.cast_add, Nat.cast_one, Ordinal.opow_add_one]

private lemma opow_omega0_eq_iSup.{u} {a : Ordinal.{u}} (ha : 1 < a) :
    a ^ (ω : Ordinal.{u}) = ⨆ n : ℕ, a ^ (n : Ordinal.{u}) := by
  have hbdd : BddAbove (Set.range fun n : ℕ => a ^ (n : Ordinal.{u})) :=
    Ordinal.bddAbove_of_small
  refine le_antisymm ?_
    (ciSup_le fun n => Ordinal.opow_le_opow_right (by positivity)
      (le_of_lt (Ordinal.natCast_lt_omega0 n)))
  have hlim := (Ordinal.isNormal_opow ha).map_sSup (s := Set.range (fun n : ℕ => (n : Ordinal.{u})))
    (Set.range_nonempty _) Ordinal.bddAbove_of_small
  have hsup_om : sSup (Set.range fun n : ℕ => (n : Ordinal.{u})) = (ω : Ordinal.{u}) := by
    refine le_antisymm
      (csSup_le (Set.range_nonempty _)
        (by rintro _ ⟨n, rfl⟩; exact le_of_lt (Ordinal.natCast_lt_omega0 n))) ?_
    refine le_of_forall_lt fun x hx => ?_
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hx
    exact lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self n))
      (le_csSup Ordinal.bddAbove_of_small ⟨n + 1, rfl⟩)
  rw [← hsup_om, hlim]
  refine csSup_le (Set.Nonempty.image _ (Set.range_nonempty _)) ?_
  rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
  exact le_ciSup hbdd n

private lemma lift_target_eq.{u} :
    Ordinal.lift.{u, 0} (ω_ 1 ^ (ω + 2) : Ordinal.{0}) =
      (ω_ 1 ^ (ω + 2) : Ordinal.{u}) := by
  have h1_0 : (1 : Ordinal.{0}) < ω_ 1 :=
    lt_of_lt_of_le (by simpa using Ordinal.natCast_lt_omega0.{0} 1) (Ordinal.omega0_le_omega 1)
  have h1_u : (1 : Ordinal.{u}) < ω_ 1 :=
    lt_of_lt_of_le (by simpa using Ordinal.natCast_lt_omega0.{u} 1) (Ordinal.omega0_le_omega 1)
  have hom1 : Ordinal.lift.{u, 0} (ω_ 1 : Ordinal.{0}) = (ω_ 1 : Ordinal.{u}) := by
    simp [Ordinal.omega]
  rw [Ordinal.opow_add, Ordinal.opow_add, Ordinal.lift_mul,
    show (2 : Ordinal.{0}) = ((2 : ℕ) : Ordinal.{0}) by norm_num,
    show (2 : Ordinal.{u}) = ((2 : ℕ) : Ordinal.{u}) by norm_num,
    lift_opow_nat, hom1, opow_omega0_eq_iSup h1_0, opow_omega0_eq_iSup h1_u, lift_iSup_nat]
  congr 1
  congr 1
  funext n
  rw [lift_opow_nat, hom1]

/-- Every ray-free graph on `(ω_ 1 ^ (ω + 2) : Ordinal.{0}).ToType` is `K_{ℵ₀}`-free and
`K_{ℵ₀, ℵ₀}`-free. -/
def H1 : Prop :=
  ∀ G : SimpleGraph (ω_ 1 ^ (ω + 2) : Ordinal.{0}).ToType,
    (¬ ∃ f : ℕ → (ω_ 1 ^ (ω + 2) : Ordinal.{0}).ToType,
      Function.Injective f ∧ ∀ n, G.Adj (f n) (f (n + 1))) →
    (∀ f : ℕ → (ω_ 1 ^ (ω + 2) : Ordinal.{0}).ToType, Function.Injective f →
      ¬ ∀ i j, i ≠ j → G.Adj (f i) (f j)) ∧
    (∀ f g : ℕ → (ω_ 1 ^ (ω + 2) : Ordinal.{0}).ToType,
      Function.Injective f → Function.Injective g →
      (∀ i j, f i ≠ g j) → ¬ ∀ i j, G.Adj (f i) (g j))

/-- Independent-set extraction core for ray-free, `K_{ℵ₀}`-free, `K_{ℵ₀, ℵ₀}`-free graphs on
`(ω_ 1 ^ (ω + 2) : Ordinal.{0}).ToType`. -/
def H2 : Prop :=
  ∀ G : SimpleGraph (ω_ 1 ^ (ω + 2) : Ordinal.{0}).ToType,
    (¬ ∃ f : ℕ → (ω_ 1 ^ (ω + 2) : Ordinal.{0}).ToType,
      Function.Injective f ∧ ∀ n, G.Adj (f n) (f (n + 1))) →
    (∀ f : ℕ → (ω_ 1 ^ (ω + 2) : Ordinal.{0}).ToType, Function.Injective f →
      ¬ ∀ i j, i ≠ j → G.Adj (f i) (f j)) →
    (∀ f g : ℕ → (ω_ 1 ^ (ω + 2) : Ordinal.{0}).ToType,
      Function.Injective f → Function.Injective g →
      (∀ i j, f i ≠ g j) → ¬ ∀ i j, G.Adj (f i) (g j)) →
    ∃ s : Set (ω_ 1 ^ (ω + 2) : Ordinal.{0}).ToType,
      G.IsIndepSet s ∧ typeLT s = (ω_ 1 ^ (ω + 2) : Ordinal.{0})

theorem main : H1 → H2 → type_of% @Erdos601.erdos_601.variants.omega_1_omega_plus_2 := by
  intro h1 h2 G
  let αu : Ordinal := ω_ 1 ^ (ω + 2)
  let _ : SimpleGraph αu.ToType := G
  have htype :
      Ordinal.lift.{_, 0} (Ordinal.type ((· < ·) : (ω_ 1 ^ (ω + 2) : Ordinal.{0}).ToType → _ → Prop)) =
      Ordinal.lift.{0, _} (Ordinal.type ((· < ·) : αu.ToType → _ → Prop)) := by
    rw [Ordinal.type_toType, Ordinal.type_toType, Ordinal.lift_id', lift_target_eq]
  obtain ⟨e⟩ := Ordinal.lift_type_eq.{0, _, 0}.mp htype
  let G₀ : SimpleGraph (ω_ 1 ^ (ω + 2) : Ordinal.{0}).ToType := G.comap e
  by_cases hray₀ : ∃ f : ℕ → (ω_ 1 ^ (ω + 2) : Ordinal.{0}).ToType,
      Function.Injective f ∧ ∀ n, G₀.Adj (f n) (f (n + 1))
  · obtain ⟨f, hf, hadj⟩ := hray₀
    exact Or.inl ⟨e ∘ f, e.injective.comp hf, hadj⟩
  · obtain ⟨hnocl, hnobip⟩ := h1 G₀ hray₀
    obtain ⟨s₀, hs₀_ind, hs₀_type⟩ := h2 G₀ hray₀ hnocl hnobip
    refine Or.inr ⟨e '' s₀, ?_, ?_⟩
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
      exact hs₀_ind ha hb (fun h => hab (congrArg e h))
    · let iso : RelIso ((· < ·) : s₀ → s₀ → Prop) ((· < ·) : (e '' s₀ : Set αu.ToType) → _ → Prop) :=
        { toEquiv := Equiv.Set.image e s₀ e.injective
          map_rel_iff' := fun {a b} => e.map_rel_iff }
      have heq : Ordinal.lift.{_, 0} (typeLT s₀) = Ordinal.lift.{0, _} (typeLT (e '' s₀)) :=
        Ordinal.lift_type_eq.{0, _, 0}.mpr ⟨iso⟩
      rw [Ordinal.lift_id', hs₀_type, lift_target_eq] at heq
      exact heq.symm

end OMA.R_Erdos601_erdos_601_variants_omega_1_omega_plus_2_R1
