import OMAStatements.S_mo_455975

-- Problem: Arhangel'skii's problem revisited (countable extent, points G-delta, size > continuum)
-- Upstream: formal-conjectures statements/mo-455975.lean:0 (declaration OMA.S_mo_455975.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)
-- Example in ZFC. L is the well-order of type (continuum)^+ with its order topology and X is the
-- subspace of the points that are suprema of a countable set of smaller points. Points of X are
-- G-delta; an infinite closed discrete set would contain an increasing sequence, whose supremum
-- exists in L (countable sets are bounded), lies in X, and is a non-isolated point of the set;
-- the successor map embeds L into X.

namespace OMA.Mo455975

open Set Filter Topology

section
variable {L : Type} [LinearOrder L] [WellFoundedLT L] [SuccOrder L] [NoMaxOrder L]
  [TopologicalSpace L] [OrderTopology L]

def P (α : L) : Prop :=
  ∃ C : Set L, C.Countable ∧ (∀ c ∈ C, c < α) ∧ ∀ β < α, ∃ c ∈ C, β ≤ c

theorem P_succ (α : L) : P (Order.succ α) :=
  ⟨{α}, countable_singleton α,
    fun c hc => by rw [mem_singleton_iff.mp hc]; exact Order.lt_succ α,
    fun β hβ => ⟨α, rfl, Order.lt_succ_iff.mp hβ⟩⟩

theorem gdelta (x : {α : L // P α}) : IsGδ ({x} : Set {α : L // P α}) := by
  obtain ⟨C, hC, hlt, hcof⟩ := x.2
  have h : ({x} : Set {α : L // P α}) =
      (⋂ c ∈ C, {y : {α : L // P α} | c < y.1}) ∩ {y | y.1 < Order.succ x.1} := by
    ext y
    simp only [mem_singleton_iff, mem_inter_iff, mem_iInter, mem_setOf_eq]
    constructor
    · rintro rfl
      exact ⟨fun c hc => hlt c hc, Order.lt_succ _⟩
    · rintro ⟨h1, h2⟩
      have hle : y.1 ≤ x.1 := Order.lt_succ_iff.mp h2
      apply Subtype.ext
      by_contra hne
      obtain ⟨c, hc, hyc⟩ := hcof y.1 (lt_of_le_of_ne hle hne)
      exact absurd (h1 c hc) (not_lt.mpr hyc)
  rw [h]
  refine IsGδ.inter (IsGδ.biInter hC fun c _ => ?_) ?_
  · exact (isOpen_Ioi.preimage continuous_subtype_val).isGδ
  · exact (isOpen_Iio.preimage continuous_subtype_val).isGδ

theorem extent (hB : ∀ S : Set L, S.Countable → BddAbove S) (D : Set {α : L // P α})
    (hD : IsClosed D) (hdisc : DiscreteTopology D) : D.Countable := by
  by_contra hnc
  have hinf : D.Infinite := fun hfin => hnc hfin.countable
  let f : ℕ ↪ D := hinf.natEmbedding D
  let g : ℕ → L := fun n => (f n).1.1
  have hg : Function.Injective g := fun a b hab => f.injective (Subtype.ext (Subtype.ext hab))
  obtain ⟨φ, hφ⟩ := exists_increasing_or_nonincreasing_subseq (· < ·) g
  rcases hφ with hinc | hdec
  · have hmono : StrictMono (fun n => g (φ n)) := fun a b hab => hinc a b hab
    obtain ⟨b, hb⟩ := hB (range fun n => g (φ n)) (countable_range _)
    have hne : (upperBounds (range fun n => g (φ n))).Nonempty := ⟨b, hb⟩
    let s := WellFounded.min (wellFounded_lt (α := L)) (upperBounds (range fun n => g (φ n))) hne
    have hs1 : s ∈ upperBounds (range fun n => g (φ n)) :=
      WellFounded.min_mem (wellFounded_lt (α := L)) (upperBounds (range fun n => g (φ n))) hne
    have hlub : IsLUB (range fun n => g (φ n)) s :=
      ⟨hs1, fun b hb => not_lt.mp fun hlt => WellFounded.not_lt_min (wellFounded_lt (α := L))
        (upperBounds (range fun n => g (φ n))) hb hlt⟩
    have hlt : ∀ n, g (φ n) < s := fun n =>
      lt_of_lt_of_le (hmono (Nat.lt_succ_self n)) (hs1 (mem_range_self (n + 1)))
    have hPs : P s := by
      refine ⟨range fun n => g (φ n), countable_range _, ?_, fun β hβ => ?_⟩
      · rintro _ ⟨n, rfl⟩
        exact hlt n
      · by_contra hcon
        push_neg at hcon
        have hub : β ∈ upperBounds (range fun n => g (φ n)) := by
          rintro _ ⟨n, rfl⟩
          exact (hcon _ (mem_range_self n)).le
        exact absurd (hlub.2 hub) (not_le.mpr hβ)
    have htend : Tendsto (fun n => g (φ n)) atTop (𝓝 s) :=
      tendsto_atTop_isLUB hmono.monotone hlub
    have htend' : Tendsto (fun n => (f (φ n)).1) atTop (𝓝 (⟨s, hPs⟩ : {α : L // P α})) :=
      tendsto_subtype_rng.mpr htend
    have hsD : (⟨s, hPs⟩ : {α : L // P α}) ∈ D :=
      hD.mem_of_tendsto htend' (Eventually.of_forall fun n => (f (φ n)).2)
    have hopen : IsOpen ({⟨⟨s, hPs⟩, hsD⟩} : Set D) := isOpen_discrete _
    obtain ⟨U, hU, hUeq⟩ := isOpen_induced_iff.mp hopen
    have hsU : (⟨s, hPs⟩ : {α : L // P α}) ∈ U := by
      have hmem : (⟨⟨s, hPs⟩, hsD⟩ : D) ∈ Subtype.val ⁻¹' U := by
        rw [hUeq]
        rfl
      exact hmem
    obtain ⟨n, hn⟩ := (htend'.eventually (hU.mem_nhds hsU)).exists
    have hmem : f (φ n) ∈ Subtype.val ⁻¹' U := hn
    rw [hUeq] at hmem
    have h3 : g (φ n) = s := congrArg (fun d : D => d.1.1) (mem_singleton_iff.mp hmem)
    exact absurd h3 (hlt n).ne
  · have hanti : ∀ m n, m < n → g (φ n) < g (φ m) := fun m n hmn =>
      lt_of_le_of_ne (not_lt.mp (hdec m n hmn)) (fun h => by
        have := φ.injective (hg h)
        omega)
    have hne : (range fun n => g (φ n)).Nonempty := range_nonempty _
    obtain ⟨n0, hn0⟩ := WellFounded.min_mem (wellFounded_lt (α := L)) (range fun n => g (φ n)) hne
    have h4 : g (φ (n0 + 1)) <
        WellFounded.min (wellFounded_lt (α := L)) (range fun n => g (φ n)) hne := by
      rw [← hn0]
      exact hanti n0 (n0 + 1) (Nat.lt_succ_self _)
    exact WellFounded.not_lt_min (wellFounded_lt (α := L)) (range fun n => g (φ n))
      (mem_range_self (n0 + 1)) h4

theorem card_le : Cardinal.mk L ≤ Cardinal.mk {α : L // P α} :=
  Cardinal.mk_le_of_injective (f := fun α : L => (⟨Order.succ α, P_succ α⟩ : {α : L // P α}))
    (fun a b h => Order.succ_injective (Subtype.ext_iff.mp h))

end

open Cardinal Ordinal in
theorem bounded (S : Set (Order.succ Cardinal.continuum).ord.ToType) (hS : S.Countable) :
    BddAbove S := by
  have hreg := Cardinal.isRegular_succ Cardinal.aleph0_le_continuum
  have hcof : Cardinal.mk S < (Order.succ Cardinal.continuum).ord.cof := by
    rw [hreg.cof_ord]
    exact lt_of_le_of_lt (hS.le_aleph0.trans Cardinal.aleph0_le_continuum) (Order.lt_succ _)
  have hlt := Ordinal.iSup_lt_of_lt_cof (f := fun x : S => (ToType.mk.symm x.1 : Set.Iio _).1)
    hcof (fun x => (ToType.mk.symm x.1).2)
  refine ⟨ToType.mk ⟨_, hlt⟩, fun x hx => ?_⟩
  rw [← ToType.mk.symm.le_iff_le, OrderIso.symm_apply_apply]
  exact Ordinal.le_iSup (fun x : S => (ToType.mk.symm x.1 : Set.Iio _).1) ⟨x, hx⟩

end OMA.Mo455975

open OMA.Mo455975 in
theorem OMA.solution : type_of% @OMA.S_mo_455975.main := by
  letI : TopologicalSpace (Order.succ Cardinal.continuum).ord.ToType := Preorder.topology _
  haveI : OrderTopology (Order.succ Cardinal.continuum).ord.ToType := ⟨rfl⟩
  haveI : NoMaxOrder (Order.succ Cardinal.continuum).ord.ToType :=
    Ordinal.toType_noMax_of_succ_lt fun a ha =>
      (Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_continuum.trans (Order.le_succ _))).succ_lt ha
  refine ⟨{α : (Order.succ Cardinal.continuum).ord.ToType // P α}, inferInstance, inferInstance,
    fun D hD hdisc => extent bounded D hD hdisc, fun x => gdelta x, ?_⟩
  refine lt_of_lt_of_le ?_ card_le
  rw [Cardinal.mk_toType, Cardinal.card_ord]
  exact Order.lt_succ _
