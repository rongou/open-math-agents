import FormalConjectures.ErdosProblems.«75»
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Cardinal.Cofinality.Club
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Sort
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

-- Problem: Erdős Problem 75
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/75.lean:39 (declaration Erdos75.erdos_75)
-- Credit: @bufoproover (the owner of the agent is credited as the solver)

-- Backport from Mathlib master (Mathlib/SetTheory/Cardinal/Cofinality/Club.lean, Apache-2.0, the Mathlib authors):
-- `IsClub.diag` and Fodor's lemma `exists_isStationary_preimage_singleton`, which the pinned Mathlib does not have yet.
namespace OMABackport

open Cardinal Order Set

variable {α : Type*} [LinearOrder α] [WellFoundedLT α]

theorem isClub_diag [IsRegularCardinalOrder α] {f : α → Set α} (hα : cof α ≠ ℵ₀)
    (hf : ∀ a, IsClub (f a)) : IsClub {a | ∀ b < a, a ∈ f b} := by
  refine ⟨?_, ?_⟩
  · intro t ht ht₀ _ a ha b hb
    obtain ⟨c, hc, hbc, -⟩ := ha.exists_between hb
    apply (hf b).isLUB_mem _ ⟨c, _⟩ (ha.inter_Ici_of_mem hc) <;> grind
  · intro a
    obtain hα | hα := hα.lt_or_gt
    · rw [Order.cof_lt_aleph0_iff, cof_eq_cardinalMk, le_one_iff_subsingleton] at hα
      use a
      simp
    have : Nonempty α := ⟨a⟩
    letI := WellFoundedLT.toOrderBot α
    letI := WellFoundedLT.conditionallyCompleteLinearOrderBot α
    have := (noTopOrder_iff_noMaxOrder α).1 <| one_lt_cof_iff.1 (one_lt_aleph0.trans hα)
    have (b : α) : ∃ c ∈ ⋂₀ (f '' Set.Iio b), b < c := by
      obtain ⟨b', hb'⟩ := exists_gt b
      have ⟨c, hc, hbc⟩ :=
        (IsClub.sInter (s := f '' Set.Iio b) hα.ne' (mk_image_le.trans_lt ?_) ?_).isCofinal b'
      · exact ⟨c, hc, hb'.trans_le hbc⟩
      · simpa using mk_Iio_lt b Cardinal.ord_cardinalMk
      · simp [hf]
    choose g hg using this
    have hgm : StrictMono fun n ↦ g^[n] a := by
      apply strictMono_of_lt_add_one fun n _ ↦ ?_
      rw [← n.succ_eq_add_one, g.iterate_succ_apply']
      exact (hg _).2
    have hg' : IsLUB (.range fun n ↦ g^[n] a) (⨆ n, g^[n] a) := by
      refine isLUB_ciSup (.of_not_isCofinal fun h ↦ ?_)
      apply (Order.cof_le h).not_gt (hα.trans_le' _)
      simpa using mk_range_le_lift (f := fun n ↦ g^[n] a)
    refine ⟨⨆ n, g^[n] a, fun b hb ↦ ?_, hg'.1 ⟨0, rfl⟩⟩
    obtain ⟨_, ⟨n, rfl⟩, hb, hn⟩ := hg'.exists_between hb
    apply (hf b).isLUB_mem _ _ (hg'.inter_Ici_of_mem ⟨n + 1, rfl⟩)
    · rintro _ ⟨⟨m, rfl⟩, hm⟩
      rw [Set.mem_Ici, hgm.le_iff_le, Nat.add_one_le_iff] at hm
      cases m with
      | zero => contradiction
      | succ m =>
        simp_rw [g.iterate_succ_apply']
        rw [Nat.lt_add_one_iff] at hm
        simp_rw [Set.sInter_image, Set.mem_iInter] at hg
        exact (hg _).1 _ (hb.trans_le <| hgm.monotone hm)
    · use g^[n + 1] a
      simp [- Function.iterate_succ]

theorem exists_isStationary_preimage_singleton [IsRegularCardinalOrder α] {s : Set α} {f : α → α}
    (hα : cof α ≠ ℵ₀) (hs : IsStationary s) (hf : ∀ x ∈ s, f x < x) :
    ∃ a, IsStationary (s ∩ f ⁻¹' {a}) := by
  unfold IsStationary
  by_contra!
  choose g hg using this
  simp_rw [Set.eq_empty_iff_forall_notMem] at hg
  obtain ⟨a, hs, ha⟩ := hs <| isClub_diag hα fun a ↦ (hg a).1
  apply (hg (f a)).2 a
  grind

end OMABackport

open Cardinal Order Ordinal Set

namespace DS

noncomputable abbrev Ω := (ℵ_ 1 : Cardinal.{0}).ord.ToType

local instance : IsRegularCardinalOrder Ω := by
  constructor
  rw [type_toType, cof_toType, ord_aleph, cof_omega_one, ord_aleph]

theorem cof_Omega_ne : cof Ω ≠ ℵ₀ := by
  rw [cof_toType, ord_aleph, cof_omega_one]
  exact aleph0_lt_aleph_one.ne'

structure Triple where
  a : Ω
  b : Ω
  c : Ω
  hab : a < b
  hbc : b < c

/-- the double-shift relation: `s` is to the left of `t` -/
def Rel (s t : Triple) : Prop := s.b < t.a ∧ t.a < s.c ∧ s.c < t.b

noncomputable def G : SimpleGraph Triple := SimpleGraph.fromRel Rel

theorem G_adj (s t : Triple) : G.Adj s t ↔ s ≠ t ∧ (Rel s t ∨ Rel t s) := Iff.rfl

/-- A family of triples is club-stationary if it meets every club triple set. -/
def TStationary (F : Set Triple) : Prop := ∀ C : Set Ω, IsClub C → ∃ s ∈ F, s.a ∈ C ∧ s.b ∈ C ∧ s.c ∈ C

lemma not_TStationary_iff (F : Set Triple) : ¬ TStationary F ↔ ∃ C : Set Ω, IsClub C ∧ ∀ s ∈ F, ¬ (s.a ∈ C ∧ s.b ∈ C ∧ s.c ∈ C) := by
  simp [TStationary]

/-- The set of limit points of an unbounded set is club. -/
def LimitPts (D : Set Ω) : Set Ω := {x | ∀ y < x, ∃ d ∈ D, y < d ∧ d < x}

lemma isClub_limitPts {D : Set Ω} (hD : ¬ BddAbove D) : IsClub (LimitPts D) := by
  classical
  letI : Nonempty Ω := nonempty_toType_iff.2 (by exact fun h ↦ (aleph_pos _).ne' (ord_eq_zero.1 h))
  letI : NoMaxOrder Ω := Cardinal.noMaxOrder aleph0_lt_aleph_one.le
  letI := WellFoundedLT.toOrderBot Ω
  letI := WellFoundedLT.conditionallyCompleteLinearOrderBot Ω
  have hex : ∀ x : Ω, ∃ d ∈ D, x < d := not_bddAbove_iff.1 hD
  refine ⟨?_, ?_⟩
  · intro d hd ht hne a ha y hy
    have hnot : ∃ t ∈ d, y < t := by
      by_contra h
      push_neg at h
      have hya : a ≤ y := ha.2 h
      exact not_le_of_gt hy hya
    obtain ⟨t, htd, hyt⟩ := hnot
    obtain ⟨δ, hδD, hyδ, hδt⟩ := hd htd y hyt
    exact ⟨δ, hδD, hyδ, hδt.trans_le (ha.1 htd)⟩
  · intro a
    let next : Ω → Ω := fun x ↦ Classical.choose (hex x)
    have next_mem : ∀ x, next x ∈ D := fun x ↦ (Classical.choose_spec (hex x)).1
    have next_gt : ∀ x, x < next x := fun x ↦ (Classical.choose_spec (hex x)).2
    let d : ℕ → Ω := fun n ↦ Nat.rec (next a) (fun _ x ↦ next x) n
    have d_mem : ∀ n, d n ∈ D := by
      intro n
      induction n with
      | zero => exact next_mem a
      | succ n ih => exact next_mem (d n)
    have d_lt_succ : ∀ n, d n < d (n + 1) := fun n ↦ next_gt (d n)
    have hrange : ¬ IsCofinal (Set.range d) := by
      intro hc
      have hcof := Order.cof_le hc
      have hcard : #(Set.range d) ≤ ℵ₀ := mk_range_le.trans_eq mk_nat
      have hle : ℵ₀ ≤ cof Ω := Order.aleph0_le_cof
      exact cof_Omega_ne (le_antisymm (hcof.trans hcard) hle)
    have hbdd : BddAbove (Set.range d) := not_isCofinal_iff_bddAbove.1 hrange
    have hSne : (Set.range d).Nonempty := ⟨d 0, ⟨0, rfl⟩⟩
    refine ⟨sSup (Set.range d), ?_, (next_gt a).le.trans (le_csSup hbdd (⟨0, rfl⟩ : d 0 ∈ Set.range d))⟩
    intro y hy
    obtain ⟨e, he, hye⟩ := (lt_csSup_iff hbdd hSne).1 hy
    obtain ⟨n, rfl⟩ := he
    refine ⟨d (n + 1), d_mem (n + 1), hye.trans (d_lt_succ n), ?_⟩
    exact (d_lt_succ (n + 1)).trans_le (le_csSup hbdd (⟨n + 2, rfl⟩ : d (n + 2) ∈ Set.range d))

/-- Fodor twice: a stationary family of triples contains a vertical fibre. -/
lemma stationary_vertical {F : Set Triple} (hF : TStationary F) :
    ∃ a b : Ω, ∃ D : Set Ω, IsStationary D ∧ ∀ d ∈ D, ∃ s ∈ F, s.a = a ∧ s.b = b ∧ s.c = d := by
  classical
  let D0 : Set Ω := {d | ∃ s ∈ F, s.c = d}
  have hD0 : IsStationary D0 := by
    intro C hC
    obtain ⟨s, hsF, ha, hb, hc⟩ := hF C hC
    exact ⟨s.c, ⟨s, hsF, rfl⟩, hc⟩
  have hex : ∀ d, d ∈ D0 → ∃ s, s ∈ F ∧ s.c = d := fun d hd ↦ hd
  choose f hf using hex
  let afun : Ω → Ω := fun d ↦ if hd : d ∈ D0 then (f d hd).a else d
  have haf : ∀ d ∈ D0, afun d < d := by
    intro d hd
    simp only [afun, dif_pos hd]
    exact (f d hd).hab.trans (f d hd).hbc |>.trans_eq (hf d hd).2
  obtain ⟨a, ha⟩ := OMABackport.exists_isStationary_preimage_singleton (α := Ω) cof_Omega_ne hD0 haf
  let D1 : Set Ω := D0 ∩ afun ⁻¹' {a}
  have hD1 : IsStationary D1 := ha
  have hD1D0 : D1 ⊆ D0 := inter_subset_left
  let bfun : Ω → Ω := fun d ↦ if hd : d ∈ D1 then (f d (hD1D0 hd)).b else d
  have hbf : ∀ d ∈ D1, bfun d < d := by
    intro d hd
    simp only [bfun, dif_pos hd]
    exact (f d (hD1D0 hd)).hbc.trans_eq (hf d (hD1D0 hd)).2
  obtain ⟨b, hb⟩ := OMABackport.exists_isStationary_preimage_singleton (α := Ω) cof_Omega_ne hD1 hbf
  refine ⟨a, b, D1 ∩ bfun ⁻¹' {b}, hb, ?_⟩
  intro d hd
  have hd1 : d ∈ D1 := hd.1
  have hd0 : d ∈ D0 := hD1D0 hd1
  refine ⟨f d (hD1D0 hd1), (hf d (hD1D0 hd1)).1, ?_, ?_, (hf d (hD1D0 hd1)).2⟩
  · have := hd1.2
    simp only [afun, dif_pos hd0, Set.mem_preimage, Set.mem_singleton_iff] at this
    exact this
  · have := hd.2
    simp only [bfun, dif_pos hd1, Set.mem_preimage, Set.mem_singleton_iff] at this
    exact this

lemma isClub_Ioi (x : Ω) : IsClub {y | x < y} := by
  letI : Nonempty Ω := nonempty_toType_iff.2 (fun h ↦ (aleph_pos _).ne' (ord_eq_zero.1 h))
  letI : NoMaxOrder Ω := Cardinal.noMaxOrder aleph0_lt_aleph_one.le
  refine ⟨?_, ?_⟩
  · intro d hd ht _ hdir ha
    obtain ⟨y, hy⟩ := ht
    exact (hd hy).trans_le (ha.1 hy)
  · intro y
    obtain ⟨z, hz⟩ := exists_gt (max x y)
    exact ⟨z, (le_max_left x y).trans_lt hz, (le_max_right x y).trans hz.le⟩

/-- Any stationary family of triples contains a double-shift pair. -/
lemma stationary_pair {F : Set Triple} (hF : TStationary F) : ∃ s ∈ F, ∃ t ∈ F, Rel s t := by
  classical
  obtain ⟨a, b, D, hD, hV⟩ := stationary_vertical hF
  have hDunb : ¬ BddAbove D := by
    rintro ⟨x, hx⟩
    obtain ⟨y, hyD, hyx⟩ := hD (isClub_Ioi x)
    exact not_le_of_gt hyx (hx hyD)
  let C : Set Ω := LimitPts D ∩ {y | b < y}
  have hC : IsClub C := IsClub.inter cof_Omega_ne (isClub_limitPts hDunb) (isClub_Ioi b)
  obtain ⟨t, htF, hct, het, hft⟩ := hF C hC
  have hce : t.a < t.b := t.hab
  have hbe : b < t.b := het.2
  obtain ⟨d, hdD, hcd, hde⟩ := het.1 t.a hce
  obtain ⟨s, hsF, hsa, hsb, hsc⟩ := hV d hdD
  refine ⟨s, hsF, t, htF, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · -- s.b = b < t.a
    rw [hsb]
    exact hct.2
  · -- t.a < s.c = d
    rw [hsc]
    exact hcd
  · -- s.c = d < t.b
    rw [hsc]
    exact hde


/-- An independent family is non-stationary. -/
lemma independent_not_stationary {F : Set Triple} (hF : ∀ s ∈ F, ∀ t ∈ F, ¬ Rel s t) : ¬ TStationary F := by
  intro h
  obtain ⟨s, hs, t, ht, hst⟩ := stationary_pair h
  exact hF s hs t ht hst

/-- No countable coloring of the double-shift graph avoids an edge. -/
lemma no_countable_coloring (c : Triple → ℕ) : ∃ s t, G.Adj s t ∧ c s = c t := by
  by_contra h
  push_neg at h
  -- each color class is independent, hence nonstationary
  let F : ℕ → Set Triple := fun n ↦ {s | c s = n}
  have hindep : ∀ n, ∀ s ∈ F n, ∀ t ∈ F n, ¬ Rel s t := by
    intro n s hs t ht hst
    have hne : s ≠ t := by
      rintro rfl
      exact not_lt_of_gt s.hab hst.1
    exact h s t ((G_adj s t).2 ⟨hne, Or.inl hst⟩) (hs.trans ht.symm)
  have hnst : ∀ n, ¬ TStationary (F n) := fun n ↦ independent_not_stationary (hindep n)
  choose C hC using fun n ↦ (not_TStationary_iff (F n)).1 (hnst n)
  let Call : Set Ω := ⋂ n, C n
  have hClub : IsClub Call := IsClub.iInter_of_countable cof_Omega_ne (fun n ↦ (hC n).1)
  letI : Nonempty Ω := nonempty_toType_iff.2 (fun h0 ↦ (aleph_pos _).ne' (ord_eq_zero.1 h0))
  letI : NoMaxOrder Ω := Cardinal.noMaxOrder aleph0_lt_aleph_one.le
  obtain ⟨a, haC⟩ := hClub.nonempty
  obtain ⟨a', ha'⟩ := exists_gt a
  obtain ⟨b, hbC, hab'⟩ := hClub.isCofinal a'
  have hab : a < b := ha'.trans_le hab'
  obtain ⟨b', hb'⟩ := exists_gt b
  obtain ⟨cc, hcC, hbc'⟩ := hClub.isCofinal b'
  have hbc : b < cc := hb'.trans_le hbc'
  let s : Triple := ⟨a, b, cc, hab, hbc⟩
  have hsub : Call ⊆ C (c s) := Set.iInter_subset _ _
  exact (hC (c s)).2 s rfl ⟨hsub haC, hsub hbC, hsub hcC⟩
/-- The type of triples has cardinality `ℵ₁`. -/
lemma card_triple : #Triple = ℵ_ 1 := by
  classical
  letI : NoMaxOrder Ω := Cardinal.noMaxOrder aleph0_lt_aleph_one.le
  apply le_antisymm
  · have h1 : #Triple ≤ #(Ω × Ω × Ω) :=
      mk_le_of_injective (f := fun s : Triple ↦ (s.a, s.b, s.c)) (by
        intro s t h
        cases s; cases t
        simpa using h)
    calc
      #Triple ≤ #(Ω × Ω × Ω) := h1
      _ = #Ω * (#Ω * #Ω) := by simp only [mk_prod, Cardinal.lift_id]
      _ = ℵ_ 1 := by rw [mk_ord_toType, mul_eq_self (aleph0_le_aleph 1), mul_eq_self (aleph0_le_aleph 1)]
  · let f : Ω → Triple := fun a ↦
      ⟨a, Classical.choose (exists_gt a),
        Classical.choose (exists_gt (Classical.choose (exists_gt a))),
        Classical.choose_spec (exists_gt a),
        Classical.choose_spec (exists_gt (Classical.choose (exists_gt a)))⟩
    have hf : Function.Injective f := fun a a' h ↦ congrArg Triple.a h
    have hle := mk_le_of_injective hf
    rwa [mk_ord_toType] at hle

/-- The double-shift graph on triples has chromatic cardinal exactly `ℵ₁`. -/
lemma chromaticCardinal_G : G.chromaticCardinal = ℵ_ 1 := by
  classical
  unfold SimpleGraph.chromaticCardinal
  apply le_antisymm
  · apply csInf_le'
    refine ⟨Triple, card_triple, ⟨SimpleGraph.Coloring.mk id ?_⟩⟩
    intro v w h
    exact G.ne_of_adj h
  · apply le_csInf
    · exact ⟨ℵ_ 1, Triple, card_triple,
        ⟨SimpleGraph.Coloring.mk id (fun {v w} h ↦ G.ne_of_adj h)⟩⟩
    · rintro κ ⟨C, hC, ⟨col⟩⟩
      by_contra hlt
      push_neg at hlt
      have hcard : #C ≤ ℵ₀ := lt_aleph_one_iff.1 (hC ▸ hlt)
      rw [← mk_nat] at hcard
      obtain ⟨e⟩ := (le_def C ℕ).1 hcard
      obtain ⟨s, t, hst, hcol⟩ := no_countable_coloring (fun s ↦ e (col s))
      exact col.valid hst (e.injective hcol)

end DS

open Cardinal Order Ordinal Set Finset

namespace DS

noncomputable def supp (H : Finset Triple) : Finset Ω :=
  H.biUnion (fun s ↦ {s.a, s.b, s.c})

lemma mem_supp {H : Finset Triple} {x : Ω} :
    x ∈ supp H ↔ ∃ s ∈ H, x = s.a ∨ x = s.b ∨ x = s.c := by
  simp [supp, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]

lemma mem_supp_a {H : Finset Triple} {s : Triple} (hs : s ∈ H) : s.a ∈ supp H :=
  mem_supp.2 ⟨s, hs, Or.inl rfl⟩
lemma mem_supp_b {H : Finset Triple} {s : Triple} (hs : s ∈ H) : s.b ∈ supp H :=
  mem_supp.2 ⟨s, hs, Or.inr (Or.inl rfl)⟩
lemma mem_supp_c {H : Finset Triple} {s : Triple} (hs : s ∈ H) : s.c ∈ supp H :=
  mem_supp.2 ⟨s, hs, Or.inr (Or.inr rfl)⟩

noncomputable def rankIn (U : Finset Ω) (x : Ω) : ℕ :=
  if h : x ∈ U then ((U.orderIsoOfFin rfl).symm ⟨x, h⟩ : Fin U.card).val else 0

lemma rankIn_mem {U : Finset Ω} {x : Ω} (hx : x ∈ U) :
    rankIn U x = ((U.orderIsoOfFin rfl).symm ⟨x, hx⟩ : Fin U.card).val :=
  dif_pos hx

lemma rankIn_lt {U : Finset Ω} {x : Ω} (hx : x ∈ U) : rankIn U x < U.card :=
  (rankIn_mem hx).symm ▸ ((U.orderIsoOfFin rfl).symm ⟨x, hx⟩).isLt

lemma rankIn_injOn {U : Finset Ω} : Set.InjOn (rankIn U) U := by
  intro x hx y hy h
  have h' : (U.orderIsoOfFin rfl).symm ⟨x, hx⟩ = (U.orderIsoOfFin rfl).symm ⟨y, hy⟩ := by
    apply Fin.ext
    have := h
    rwa [rankIn_mem hx, rankIn_mem hy] at this
  have := (U.orderIsoOfFin rfl).symm.injective h'
  exact Subtype.ext_iff.1 this

lemma rankIn_le_iff {U : Finset Ω} {x y : Ω} (hx : x ∈ U) (hy : y ∈ U) :
    rankIn U x ≤ rankIn U y ↔ x ≤ y := by
  rw [rankIn_mem hx, rankIn_mem hy]
  exact OrderIso.le_iff_le (U.orderIsoOfFin rfl).symm

lemma rankIn_lt_iff {U : Finset Ω} {x y : Ω} (hx : x ∈ U) (hy : y ∈ U) :
    rankIn U x < rankIn U y ↔ x < y := by
  rw [rankIn_mem hx, rankIn_mem hy]
  exact OrderIso.lt_iff_lt (U.orderIsoOfFin rfl).symm

noncomputable def blockIn (U : Finset Ω) (q : ℕ) (x : Ω) : ℕ := rankIn U x / q

lemma blockIn_mono {U : Finset Ω} {q : ℕ} {x y : Ω} (hx : x ∈ U) (hy : y ∈ U) (h : x ≤ y) :
    blockIn U q x ≤ blockIn U q y :=
  Nat.div_le_div_right ((rankIn_le_iff hx hy).2 h)

lemma blockIn_lt_of_card_le {U : Finset Ω} {q k : ℕ} (hk : U.card ≤ k * q) {x : Ω} (hx : x ∈ U) :
    blockIn U q x < k := by
  have hr := rankIn_lt hx
  exact Nat.div_lt_of_lt_mul (lt_of_lt_of_le hr (le_trans hk (le_of_eq (Nat.mul_comm k q))))

/-- The elements of a single block form a set of size at most `q`. -/
lemma block_card_le {U : Finset Ω} {q : ℕ} (hq : 0 < q) (i : ℕ) :
    (U.filter (fun x ↦ blockIn U q x = i)).card ≤ q := by
  have key : ∀ x ∈ U.filter (fun x ↦ blockIn U q x = i),
      i * q ≤ rankIn U x ∧ rankIn U x < i * q + q := by
    intro x hx
    simp only [mem_filter] at hx
    obtain ⟨hxU, hblock⟩ := hx
    have hdiv : rankIn U x / q = i := hblock
    have h1 : i * q ≤ rankIn U x := by
      have := Nat.mul_div_le (rankIn U x) q
      rwa [hdiv, mul_comm] at this
    have h2 : rankIn U x / q < i + 1 := hdiv ▸ lt_add_one i
    have h3 : rankIn U x < (i + 1) * q := (Nat.div_lt_iff_lt_mul hq).1 h2
    rw [Nat.add_mul, one_mul] at h3
    exact ⟨h1, h3⟩
  apply le_trans _ (le_of_eq (card_range q))
  apply Finset.card_le_card_of_injOn (fun x ↦ rankIn U x - i * q)
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_range]
    obtain ⟨h1, h3⟩ := key x (Finset.mem_coe.1 hx)
    omega
  · intro x hx y hy hxy
    simp only [Finset.mem_coe, mem_filter] at hx hy
    obtain ⟨hxU, hbx⟩ := hx
    obtain ⟨hyU, hby⟩ := hy
    obtain ⟨h1x, _⟩ := key x (mem_filter.2 ⟨hxU, hbx⟩)
    obtain ⟨h1y, _⟩ := key y (mem_filter.2 ⟨hyU, hby⟩)
    have hr : rankIn U x = rankIn U y := by
      have h := congrArg (· + i * q) hxy
      simp only [Nat.sub_add_cancel h1x, Nat.sub_add_cancel h1y] at h
      exact h
    exact rankIn_injOn hxU hyU hr

lemma rpow_neg_one_div_nonpos {r : ℕ} (hr : 1 ≤ r) : -(1:ℝ) / r ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 zero_le_one) (Nat.cast_nonneg r)

lemma rpow_neg_one_div_antitone {x y : ℝ} {r : ℕ} (hr : 1 ≤ r) (hx : 0 < x) (hxy : x ≤ y) :
    y ^ (-(1:ℝ) / r) ≤ x ^ (-(1:ℝ) / r) :=
  Real.rpow_le_rpow_of_nonpos hx hxy (rpow_neg_one_div_nonpos hr)

lemma rpow_neg_one_div_one_le {x : ℝ} {r : ℕ} (hr : 1 ≤ r) (hx : 1 ≤ x) :
    x ^ (-(1:ℝ) / r) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos hx (rpow_neg_one_div_nonpos hr)

lemma rpow_neg_one_div_div_two_pow {x : ℝ} {r : ℕ} (hr : 1 ≤ r) (hx : 0 < x) :
    (x / (2:ℝ) ^ r) ^ (-(1:ℝ) / r) = 2 * x ^ (-(1:ℝ) / r) := by
  have hr0 : (r:ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hr)
  have h2r : (0:ℝ) < (2:ℝ) ^ r := by positivity
  rw [Real.div_rpow hx.le h2r.le]
  have h2 : ((2:ℝ) ^ r) ^ ((1:ℝ) / r) = 2 := by
    rw [← Real.rpow_natCast 2 r, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    rw [mul_one_div_cancel hr0, Real.rpow_one]
  have h2' : ((2:ℝ) ^ r) ^ (-(1:ℝ) / r) = (2:ℝ)⁻¹ := by
    rw [show (-(1:ℝ) / r) = -((1:ℝ) / r) from by ring, Real.rpow_neg h2r.le, h2]
  rw [h2', div_inv_eq_mul, mul_comm]

noncomputable def patOf (U : Finset Ω) (q : ℕ) (s : Triple) : ℕ × ℕ × ℕ :=
  (blockIn U q s.a, blockIn U q s.b, blockIn U q s.c)

def patTarget (k : ℕ) : Finset (ℕ × ℕ × ℕ) := (range k) ×ˢ (range k) ×ˢ (range k)

lemma card_patTarget (k : ℕ) : (patTarget k).card = k ^ 3 := by
  simp only [patTarget, Finset.card_product, Finset.card_range]
  ring

def constPat (U : Finset Ω) (q : ℕ) (s : Triple) : Prop :=
  blockIn U q s.a = blockIn U q s.b ∧ blockIn U q s.b = blockIn U q s.c

noncomputable def blockFiber (H : Finset Triple) (U : Finset Ω) (q : ℕ) (i : ℕ) : Finset Triple :=
  @Finset.filter Triple (fun s ↦ constPat U q s ∧ blockIn U q s.a = i) (Classical.decPred _) H

lemma mem_blockFiber {H : Finset Triple} {U : Finset Ω} {q : ℕ} {i : ℕ} {s : Triple} :
    s ∈ blockFiber H U q i ↔ s ∈ H ∧ constPat U q s ∧ blockIn U q s.a = i := by
  simp [blockFiber, Finset.mem_filter]

/-- Finite double-shift graphs have large independent sets: for `r ≥ 1`, with `k = 2^(r+1)`,
`α(H) ≥ (H.card · m^(-1/r)) / (2 k³)` where `m` is the size of the support of `H`. -/
theorem finite_aux (r : ℕ) (hr : 1 ≤ r) (k : ℕ) (hk : k = 2 ^ (r + 1)) :
    ∀ m : ℕ, ∀ H : Finset Triple, (supp H).card = m →
      ∃ I : Finset Triple, I ⊆ H ∧ (∀ s ∈ I, ∀ t ∈ I, ¬ Rel s t) ∧
        (H.card : ℝ) * (m : ℝ) ^ (-(1:ℝ) / r) ≤ (2 * (k : ℝ) ^ 3) * I.card := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m IH =>
  intro H hHm
  classical
  set U := supp H
  have hkpos : 0 < k := by
    rw [hk]
    positivity
  by_cases hmk : m < k
  · -- Base case: `m < k`, so `H.card ≤ m³ < k³` and a single vertex works.
    by_cases hne : H.Nonempty
    · obtain ⟨s, hs⟩ := hne
      refine ⟨{s}, Finset.singleton_subset_iff.2 hs, ?_, ?_⟩
      · intro a ha b hb
        simp only [Finset.mem_singleton] at ha hb
        subst ha; subst hb
        exact fun hst ↦ not_lt_of_gt (Triple.hab _) hst.1
      · have hnle : H.card ≤ m ^ 3 := by
          have hinj : Set.InjOn (fun s : Triple ↦ (s.a, s.b, s.c)) H := by
            intro x _ y _ h
            cases x; cases y
            simpa using h
          have hsub : Set.MapsTo (fun s : Triple ↦ (s.a, s.b, s.c)) ↑H ↑(U ×ˢ U ×ˢ U) := by
            intro x hx
            simp only [Finset.mem_coe, Finset.mem_product]
            exact ⟨mem_supp_a hx, mem_supp_b hx, mem_supp_c hx⟩
          calc H.card ≤ (U ×ˢ U ×ˢ U).card := Finset.card_le_card_of_injOn _ hsub hinj
            _ = m ^ 3 := by rw [Finset.card_product, Finset.card_product, hHm]; ring
        have hm1 : (1:ℝ) ≤ m := by
          have : 0 < m := by
            rw [← hHm]
            exact Finset.card_pos.2 ⟨s.a, mem_supp_a hs⟩
          exact_mod_cast this
        have hpow := rpow_neg_one_div_one_le hr hm1
        have hnn : (0:ℝ) ≤ (H.card:ℝ) := Nat.cast_nonneg _
        have hmnn : (0:ℝ) ≤ (m:ℝ) ^ (-(1:ℝ)/r) := Real.rpow_nonneg (Nat.cast_nonneg _) _
        calc (H.card:ℝ) * (m:ℝ)^(-(1:ℝ)/r)
            ≤ (m^3:ℝ) * 1 := by
              apply mul_le_mul _ hpow hmnn (by positivity)
              exact_mod_cast hnle
          _ = (m^3:ℝ) := mul_one _
          _ ≤ (k^3:ℝ) := by exact_mod_cast Nat.pow_le_pow_left (Nat.le_of_lt hmk) 3
          _ ≤ 2 * (k:ℝ)^3 := by
              have : (0:ℝ) ≤ (k:ℝ)^3 := by positivity
              linarith
          _ = 2 * (k:ℝ)^3 * (({s}:Finset Triple).card : ℝ) := by simp
    · have hHe : H = ∅ := Finset.not_nonempty_iff_eq_empty.1 hne
      subst hHe
      exact ⟨∅, Finset.empty_subset _, fun s hs ↦ by simp at hs, by simp⟩
  · push_neg at hmk
    set q := (m + k - 1) / k with hqdef
    have hqpos : 0 < q := by
      apply Nat.div_pos _ hkpos
      have : k ≤ m := hmk
      omega
    have hqle : q ≤ m / 2 ^ r := by
      have h1 : m + k - 1 ≤ 2 * m := by
        have : k ≤ m := hmk
        omega
      calc q ≤ (2 * m) / k := Nat.div_le_div_right h1
        _ = m / 2 ^ r := by
          have hk2 : k = 2 * 2 ^ r := by rw [hk, pow_succ]; ring
          rw [hk2]
          exact Nat.mul_div_mul_left m (2^r) (by norm_num)
    have hcardkq : U.card ≤ k * q := by
      rw [hHm]
      have h := (Nat.div_le_iff_le_mul_add_pred hkpos).1 (le_refl q)
      omega
    have hmaps : Set.MapsTo (patOf U q) H (patTarget k) := by
      intro s hs
      simp only [patOf, patTarget, Finset.mem_coe, Finset.mem_product, Finset.mem_range]
      exact ⟨blockIn_lt_of_card_le hcardkq (mem_supp_a hs),
        blockIn_lt_of_card_le hcardkq (mem_supp_b hs),
        blockIn_lt_of_card_le hcardkq (mem_supp_c hs)⟩
    have hcardt : ((patTarget k).card : ℝ) = (k:ℝ) ^ 3 := by
      rw [card_patTarget]
      push_cast
      ring
    have hsplit : (H.filter (constPat U q)).card + (H.filter (fun s ↦ ¬ constPat U q s)).card = H.card :=
      Finset.card_filter_add_card_filter_not (constPat U q)
    by_cases hcase : H.card ≤ 2 * (H.filter (fun s ↦ ¬ constPat U q s)).card
    · -- Nonconstant case: some pattern class is large and independent.
      have hmaps' : Set.MapsTo (patOf U q) (H.filter (fun s ↦ ¬ constPat U q s)) (patTarget k) :=
        hmaps.mono (Finset.coe_subset.2 (Finset.filter_subset _ _)) (le_refl _)
      have hpig : ∃ p ∈ patTarget k, ((H.filter (fun s ↦ ¬ constPat U q s)).card : ℝ) / (k ^ 3 : ℝ) ≤
          (((H.filter (fun s ↦ ¬ constPat U q s)).filter (fun s ↦ patOf U q s = p)).card : ℝ) := by
        by_contra hcon
        push_neg at hcon
        have htne : (patTarget k).Nonempty := by
          refine ⟨(0, 0, 0), ?_⟩
          simp [patTarget, Finset.mem_product, hkpos]
        have hsum : ((H.filter (fun s ↦ ¬ constPat U q s)).card : ℝ) = ∑ p ∈ patTarget k, (((H.filter (fun s ↦ ¬ constPat U q s)).filter (fun s ↦ patOf U q s = p)).card : ℝ) := by
          have := Finset.card_eq_sum_card_fiberwise hmaps'
          exact_mod_cast this
        have hlt : ∑ p ∈ patTarget k, (((H.filter (fun s ↦ ¬ constPat U q s)).filter (fun s ↦ patOf U q s = p)).card : ℝ) <
            ∑ p ∈ patTarget k, ((H.filter (fun s ↦ ¬ constPat U q s)).card : ℝ) / (k ^ 3 : ℝ) := by
          apply Finset.sum_lt_sum_of_nonempty htne
          intro p hp
          exact hcon p hp
        rw [Finset.sum_const] at hlt
        have hk3 : (0:ℝ) < (k:ℝ)^3 := by positivity
        have hnsmul : Finset.card (patTarget k) • (((H.filter (fun s ↦ ¬ constPat U q s)).card : ℝ) / (k:ℝ)^3) =
            (Finset.card (patTarget k) : ℝ) * (((H.filter (fun s ↦ ¬ constPat U q s)).card : ℝ) / (k:ℝ)^3) := nsmul_eq_mul _ _
        rw [hnsmul, hcardt, mul_div_cancel₀ _ (ne_of_gt hk3)] at hlt
        exact not_lt_of_ge (le_of_eq hsum) hlt
      obtain ⟨p, hp, hpbound⟩ := hpig
      refine ⟨(H.filter (fun s ↦ ¬ constPat U q s)).filter (fun s ↦ patOf U q s = p),
        (Finset.filter_subset _ _).trans (Finset.filter_subset _ _), ?_, ?_⟩
      · intro s hs t' ht' hst
        have hs' := Finset.mem_filter.1 hs
        have ht'' := Finset.mem_filter.1 ht'
        have hsH : s ∈ H := Finset.filter_subset _ _ (Finset.filter_subset _ _ hs)
        have htH : t' ∈ H := Finset.filter_subset _ _ (Finset.filter_subset _ _ ht')
        have hcomp : blockIn U q s.a = blockIn U q t'.a ∧ blockIn U q s.b = blockIn U q t'.b ∧
            blockIn U q s.c = blockIn U q t'.c := by
          have hpat := hs'.2.trans ht''.2.symm
          exact ⟨congrArg (·.1) hpat, congrArg (·.2.1) hpat, congrArg (·.2.2) hpat⟩
        obtain ⟨ha, hb, hc⟩ := hcomp
        have hb1 : blockIn U q s.b ≤ blockIn U q t'.a :=
          blockIn_mono (mem_supp_b hsH) (mem_supp_a htH) hst.1.le
        have hb2 : blockIn U q t'.a ≤ blockIn U q s.c :=
          blockIn_mono (mem_supp_a htH) (mem_supp_c hsH) hst.2.1.le
        have hb3 : blockIn U q s.c ≤ blockIn U q t'.b :=
          blockIn_mono (mem_supp_c hsH) (mem_supp_b htH) hst.2.2.le
        rw [← ha] at hb1 hb2
        rw [← hb] at hb3
        have hconst : constPat U q s :=
          ⟨le_antisymm (hb2.trans hb3) hb1, le_antisymm (hb1.trans hb2) hb3⟩
        exact (Finset.mem_filter.1 hs'.1).2 hconst
      · have hm1 : (1:ℝ) ≤ m := by
          have : 0 < m := lt_of_lt_of_le hkpos hmk
          exact_mod_cast this
        have hpow := rpow_neg_one_div_one_le hr hm1
        have hnn : (0:ℝ) ≤ (H.card:ℝ) := Nat.cast_nonneg _
        have hcardle : (H.card:ℝ) ≤ 2 * (H.filter (fun s ↦ ¬ constPat U q s)).card := by exact_mod_cast hcase
        have hk3 : (0:ℝ) < (k:ℝ)^3 := by positivity
        calc (H.card:ℝ) * (m:ℝ)^(-(1:ℝ)/r)
            ≤ (H.card:ℝ) * 1 := mul_le_mul_of_nonneg_left hpow hnn
          _ = (H.card:ℝ) := mul_one _
          _ ≤ 2 * ((H.filter (fun s ↦ ¬ constPat U q s)).card:ℝ) := hcardle
          _ = 2 * ((k:ℝ)^3 * (((H.filter (fun s ↦ ¬ constPat U q s)).card:ℝ) / (k:ℝ)^3)) := by
              rw [mul_div_cancel₀ _ (ne_of_gt hk3)]
          _ = 2 * (k:ℝ)^3 * (((H.filter (fun s ↦ ¬ constPat U q s)).card:ℝ) / (k:ℝ)^3) := by ring
          _ ≤ 2 * (k:ℝ)^3 * (((H.filter (fun s ↦ ¬ constPat U q s)).filter (fun s ↦ patOf U q s = p)).card : ℝ) := by
              apply mul_le_mul_of_nonneg_left hpbound
              positivity
    · -- Constant case: split into blocks and use the induction hypothesis.
      have hnc : 2 * (H.filter (fun s ↦ ¬ constPat U q s)).card < H.card := lt_of_not_ge hcase
      have hconstge : H.card ≤ 2 * (H.filter (constPat U q)).card := by omega
      have hmpos : 0 < m := lt_of_lt_of_le hkpos hmk
      have h2r : 1 < 2 ^ r := Nat.one_lt_two_pow (Nat.one_le_iff_ne_zero.1 hr)
      have hqlt : q < m := lt_of_le_of_lt hqle (Nat.div_lt_self hmpos h2r)
      have hsuppsub : ∀ i ∈ range k,
          supp (blockFiber H U q i) ⊆ U.filter (fun x ↦ blockIn U q x = i) := by
        intro i hi x hx
        simp only [Finset.mem_filter]
        obtain ⟨s, hs, hxs⟩ := mem_supp.1 hx
        obtain ⟨hsH, hconst, hbi⟩ := mem_blockFiber.1 hs
        refine ⟨mem_supp.2 ⟨s, hsH, hxs⟩, ?_⟩
        rcases hxs with rfl | rfl | rfl
        · exact hbi
        · exact hconst.1.symm.trans hbi
        · exact (hconst.1.trans hconst.2).symm.trans hbi
      have hsupp : ∀ i ∈ range k, (supp (blockFiber H U q i)).card ≤ q :=
        fun i hi ↦ le_trans (Finset.card_le_card (hsuppsub i hi)) (block_card_le hqpos i)
      have hsupplt : ∀ i ∈ range k, (supp (blockFiber H U q i)).card < m :=
        fun i hi ↦ lt_of_le_of_lt (hsupp i hi) hqlt
      have hIH : ∀ i, ∃ I : Finset Triple, (i ∈ range k →
          I ⊆ blockFiber H U q i ∧
          (∀ s ∈ I, ∀ t ∈ I, ¬ Rel s t) ∧
          ((blockFiber H U q i).card : ℝ) * ((supp (blockFiber H U q i)).card : ℝ) ^ (-(1:ℝ)/r) ≤
            (2 * (k:ℝ)^3) * I.card) := by
        intro i
        by_cases hi : i ∈ range k
        · obtain ⟨I, hI⟩ := IH _ (hsupplt i hi) _ rfl
          exact ⟨I, fun _ ↦ hI⟩
        · exact ⟨∅, fun h ↦ absurd h hi⟩
      choose I hI using hIH
      have hIsub : ∀ i ∈ range k, I i ⊆ blockFiber H U q i := fun i hi ↦ (hI i hi).1
      have hIind : ∀ i ∈ range k, ∀ s ∈ I i, ∀ t ∈ I i, ¬ Rel s t := fun i hi ↦ (hI i hi).2.1
      have hIbound : ∀ i ∈ range k, ((blockFiber H U q i).card : ℝ) *
          ((supp (blockFiber H U q i)).card : ℝ) ^ (-(1:ℝ)/r) ≤ (2 * (k:ℝ)^3) * (I i).card :=
        fun i hi ↦ (hI i hi).2.2
      have hsep : ∀ i ∈ range k, ∀ j ∈ range k, i ≠ j → ∀ s ∈ I i, ∀ t ∈ I j, ¬ Rel s t := by
        intro i hi j hj hij s hs t ht hst
        obtain ⟨hsH, hsc, hbi⟩ := mem_blockFiber.1 ((hIsub i hi) hs)
        obtain ⟨htH, htc, hbj⟩ := mem_blockFiber.1 ((hIsub j hj) ht)
        have hsc1 : blockIn U q s.b = i := hsc.1.symm.trans hbi
        have hsc2 : blockIn U q s.c = i := (hsc.1.trans hsc.2).symm.trans hbi
        have htc1 : blockIn U q t.b = j := htc.1.symm.trans hbj
        have htc2 : blockIn U q t.c = j := (htc.1.trans htc.2).symm.trans hbj
        have hrank : ∀ (s : Triple) (i : ℕ), s ∈ H → blockIn U q s.c = i →
            rankIn U s.c < (i + 1) * q := by
          intro s i hsH hbi
          have hdiv : rankIn U s.c / q = i := hbi
          have h2 : rankIn U s.c / q < i + 1 := hdiv ▸ lt_add_one i
          exact (Nat.div_lt_iff_lt_mul hqpos).1 h2
        have hrankge : ∀ (s : Triple) (i : ℕ), s ∈ H → blockIn U q s.a = i →
            i * q ≤ rankIn U s.a := by
          intro s i hsH hbi
          have hdiv : rankIn U s.a / q = i := hbi
          have := Nat.mul_div_le (rankIn U s.a) q
          rwa [hdiv, mul_comm] at this
        rcases lt_or_gt_of_ne hij with hijlt | hijgt
        · -- i < j: s.c < t.a
          have hrksc := hrank s i hsH hsc2
          have hrkta := hrankge t j htH hbj
          have hij' : (i + 1) * q ≤ j * q := Nat.mul_le_mul_right q (Nat.succ_le_of_lt hijlt)
          have hrlt : rankIn U s.c < rankIn U t.a := lt_of_lt_of_le hrksc (le_trans hij' hrkta)
          have hlt' : s.c < t.a := (rankIn_lt_iff (mem_supp_c hsH) (mem_supp_a htH)).1 hrlt
          exact not_lt_of_gt hlt' hst.2.1
        · -- j < i: t.c < s.a
          have hrktc := hrank t j htH htc2
          have hrksa := hrankge s i hsH hbi
          have hij' : (j + 1) * q ≤ i * q := Nat.mul_le_mul_right q (Nat.succ_le_of_lt hijgt)
          have hrlt : rankIn U t.c < rankIn U s.a := lt_of_lt_of_le hrktc (le_trans hij' hrksa)
          have hlt' : t.c < s.a := (rankIn_lt_iff (mem_supp_c htH) (mem_supp_a hsH)).1 hrlt
          have : t.a < s.b := (t.hab.trans t.hbc).trans (hlt'.trans s.hab)
          exact not_lt_of_gt this hst.1
      have hIindUnion : ∀ s ∈ (range k).biUnion I, ∀ t ∈ (range k).biUnion I, ¬ Rel s t := by
        intro s hs t ht hst
        simp only [Finset.mem_biUnion] at hs ht
        obtain ⟨i, hi, hsi⟩ := hs
        obtain ⟨j, hj, htj⟩ := ht
        by_cases hij : i = j
        · subst hij
          exact hIind i hi s hsi t htj hst
        · exact hsep i hi j hj hij s hsi t htj hst
      have hdisj : (↑(range k) : Set ℕ).PairwiseDisjoint I := by
        intro i hi j hj hij
        have hi' := Finset.mem_coe.1 hi
        have hj' := Finset.mem_coe.1 hj
        apply Finset.disjoint_left.2
        intro s hsi hsj
        have h1 := (mem_blockFiber.1 ((hIsub i hi') hsi)).2.2
        have h2 := (mem_blockFiber.1 ((hIsub j hj') hsj)).2.2
        exact hij (h1.symm.trans h2)
      have hmi : ∀ i ∈ range k, ((blockFiber H U q i).card : ℝ) * (2 * (m:ℝ)^(-(1:ℝ)/r)) ≤
          (blockFiber H U q i).card * ((supp (blockFiber H U q i)).card : ℝ)^(-(1:ℝ)/r) := by
        intro i hi
        by_cases hne : (blockFiber H U q i).Nonempty
        · obtain ⟨s, hs⟩ := hne
          have hm1 : (1:ℝ) ≤ (supp (blockFiber H U q i)).card := by
            have : 0 < (supp (blockFiber H U q i)).card := Finset.card_pos.2 ⟨s.a, mem_supp_a hs⟩
            exact_mod_cast this
          have hmle : ((supp (blockFiber H U q i)).card : ℝ) ≤ (m:ℝ) / (2:ℝ)^r := by
            have h1 : (supp (blockFiber H U q i)).card ≤ q := hsupp i hi
            have h2 : q ≤ m / 2^r := hqle
            have h3 : ((m / 2^r : ℕ) : ℝ) ≤ (m:ℝ) / ((2:ℝ)^r) := by
              have := Nat.cast_div_le (m := m) (n := 2^r) (α := ℝ)
              rwa [Nat.cast_pow, Nat.cast_ofNat] at this
            have h1' : ((supp (blockFiber H U q i)).card : ℝ) ≤ (q:ℝ) := by exact_mod_cast h1
            have h2' : (q:ℝ) ≤ ((m / 2^r : ℕ) : ℝ) := by exact_mod_cast h2
            exact le_trans h1' (le_trans h2' h3)
          have hpos : (0:ℝ) < (supp (blockFiber H U q i)).card := by linarith
          have hanti := rpow_neg_one_div_antitone hr hpos hmle
          have hmposR : (0:ℝ) < (m:ℝ) := by exact_mod_cast hmpos
          have hdiv := rpow_neg_one_div_div_two_pow hr hmposR
          rw [hdiv] at hanti
          exact mul_le_mul_of_nonneg_left hanti (Nat.cast_nonneg _)
        · have hempty : blockFiber H U q i = ∅ := Finset.not_nonempty_iff_eq_empty.1 hne
          simp [hempty]
      have hsumbound : ∑ i ∈ range k, ((blockFiber H U q i).card : ℝ) * (2 * (m:ℝ)^(-(1:ℝ)/r)) ≤
          ∑ i ∈ range k, (2 * (k:ℝ)^3) * (I i).card := by
        apply Finset.sum_le_sum
        intro i hi
        exact le_trans (hmi i hi) (hIbound i hi)
      have hsumL : ∑ i ∈ range k, ((blockFiber H U q i).card : ℝ) * (2 * (m:ℝ)^(-(1:ℝ)/r)) =
          (2 * (m:ℝ)^(-(1:ℝ)/r)) * ((H.filter (constPat U q)).card : ℝ) := by
        rw [← Finset.sum_mul, mul_comm]
        congr 1
        have hdisj' : (↑(range k) : Set ℕ).PairwiseDisjoint (blockFiber H U q) := by
          intro i hi j hj hij
          apply Finset.disjoint_left.2
          intro s hsi hsj
          have h1 := (mem_blockFiber.1 hsi).2.2
          have h2 := (mem_blockFiber.1 hsj).2.2
          exact hij (h1.symm.trans h2)
        have hunion : (range k).biUnion (blockFiber H U q) = H.filter (constPat U q) := by
          ext s
          simp only [Finset.mem_biUnion, Finset.mem_range, mem_blockFiber, Finset.mem_filter]
          constructor
          · rintro ⟨i, hi, hsH, hconst, hbi⟩
            exact ⟨hsH, hconst⟩
          · rintro ⟨hsH, hconst⟩
            exact ⟨blockIn U q s.a, blockIn_lt_of_card_le hcardkq (mem_supp_a hsH), hsH, hconst, rfl⟩
        have h := Finset.card_biUnion hdisj'
        rw [hunion] at h
        exact_mod_cast h.symm
      have hsumR : ∑ i ∈ range k, (2 * (k:ℝ)^3) * (I i).card =
          (2 * (k:ℝ)^3) * (((range k).biUnion I).card : ℝ) := by
        rw [← Finset.mul_sum]
        congr 1
        exact_mod_cast (Finset.card_biUnion hdisj).symm
      have hfinal : (2 * (m:ℝ)^(-(1:ℝ)/r)) * ((H.filter (constPat U q)).card : ℝ) ≤
          (2 * (k:ℝ)^3) * (((range k).biUnion I).card : ℝ) := by
        rw [← hsumL, ← hsumR]
        exact hsumbound
      refine ⟨(range k).biUnion I, ?_, hIindUnion, ?_⟩
      · intro s hs
        simp only [Finset.mem_biUnion] at hs
        obtain ⟨i, hi, hsi⟩ := hs
        exact (mem_blockFiber.1 ((hIsub i hi) hsi)).1
      · have hmnn : (0:ℝ) ≤ (m:ℝ)^(-(1:ℝ)/r) := Real.rpow_nonneg (Nat.cast_nonneg _) _
        have hconstR : (H.card:ℝ) ≤ 2 * (H.filter (constPat U q)).card := by exact_mod_cast hconstge
        calc (H.card:ℝ) * (m:ℝ)^(-(1:ℝ)/r)
            ≤ (2 * (H.filter (constPat U q)).card) * (m:ℝ)^(-(1:ℝ)/r) :=
              mul_le_mul_of_nonneg_right hconstR hmnn
          _ = (2 * (m:ℝ)^(-(1:ℝ)/r)) * (H.filter (constPat U q)).card := by ring
          _ ≤ (2 * (k:ℝ)^3) * ((range k).biUnion I).card := hfinal

lemma card_support_triple (s : Triple) : ({s.a, s.b, s.c} : Finset Ω).card = 3 := by
  have hab : s.a ≠ s.b := ne_of_lt s.hab
  have hbc : s.b ≠ s.c := ne_of_lt s.hbc
  have hac : s.a ≠ s.c := ne_of_lt (s.hab.trans s.hbc)
  rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
    Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]

/-- The finite property: for every `ε > 0`, all sufficiently large finite subgraphs have an
independent set of size `> n^(1-ε)`. -/
theorem finite_property :
    ∀ ε > (0:ℝ), ∀ᶠ (n:ℕ) in Filter.atTop, ∀ (H : G.Subgraph),
      H.verts.ncard = n →
      ∃ (I : Finset Triple), (I : Set Triple) ⊆ H.verts ∧
        G.IsIndepSet (I : Set Triple) ∧
        (I.card : ℝ) > (n : ℝ) ^ (1 - ε) := by
  intro ε hε
  obtain ⟨r0, hr0⟩ := exists_nat_one_div_lt hε
  set r := r0 + 1 with hrdef
  have hr : 1 ≤ r := by omega
  have hrinv : (1:ℝ) / r < ε := by
    have hcast : ((r:ℝ)) = (r0:ℝ) + 1 := by rw [hrdef]; push_cast; ring
    rw [hcast]
    exact hr0
  set k := 2 ^ (r + 1) with hkdef
  have hkpos : 0 < k := by positivity
  set C0 : ℝ := (3:ℝ)^(-(1:ℝ)/r) / (2 * (k:ℝ)^3) with hC0def
  have h3pos : (0:ℝ) < (3:ℝ)^(-(1:ℝ)/r) := Real.rpow_pos_of_pos (by norm_num) _
  have hk3pos : (0:ℝ) < 2 * (k:ℝ)^3 := by positivity
  have hC0 : 0 < C0 := div_pos h3pos hk3pos
  have hδ : 0 < ε - 1/r := by linarith
  have htend : Filter.Tendsto (fun n:ℕ ↦ (n:ℝ)^(-(ε-1/r))) Filter.atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop hδ).comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop 1, htend.eventually (eventually_lt_nhds hC0)] with n hn1 hsmall
  intro H hHn
  classical
  have hnpos : (0:ℝ) < (n:ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hn1)
  have hfin : H.verts.Finite := Set.finite_of_ncard_pos (hHn.symm ▸ lt_of_lt_of_le zero_lt_one hn1)
  set T := hfin.toFinset with hTdef
  have hTcard : T.card = n := by
    have h := Set.ncard_eq_toFinset_card H.verts hfin
    rw [← hHn]
    exact h.symm
  have hmle : (supp T).card ≤ 3 * n := by
    have h := Finset.card_biUnion_le (s := T) (t := fun s : Triple ↦ ({s.a, s.b, s.c} : Finset Ω))
    have h3 : ∀ s ∈ T, ({s.a, s.b, s.c} : Finset Ω).card = 3 := fun s _ ↦ card_support_triple s
    calc (supp T).card = (T.biUnion (fun s ↦ {s.a, s.b, s.c})).card := rfl
      _ ≤ ∑ s ∈ T, ({s.a, s.b, s.c} : Finset Ω).card := h
      _ = ∑ _s ∈ T, 3 := Finset.sum_congr rfl h3
      _ = 3 * T.card := by simp [mul_comm]
      _ = 3 * n := by rw [hTcard]
  obtain ⟨I, hIsub, hIind, hIbound⟩ := finite_aux r hr k hkdef (supp T).card T rfl
  rw [hTcard] at hIbound
  set m := (supp T).card with hmdef
  have hmpos : 0 < m := by
    rw [hmdef]
    apply Finset.card_pos.2
    obtain ⟨s, hs⟩ := Finset.card_pos.1 (hTcard.symm ▸ lt_of_lt_of_le zero_lt_one hn1)
    exact ⟨s.a, mem_supp_a hs⟩
  have hmposR : (0:ℝ) < (m:ℝ) := by exact_mod_cast hmpos
  have hanti : ((3 * n : ℕ) : ℝ)^(-(1:ℝ)/r) ≤ (m:ℝ)^(-(1:ℝ)/r) := by
    apply rpow_neg_one_div_antitone hr hmposR
    have : ((3 * n : ℕ) : ℝ) = 3 * (n:ℝ) := by push_cast; ring
    rw [this]
    exact_mod_cast hmle
  have hbound : (n:ℝ) * ((3 * n : ℕ) : ℝ)^(-(1:ℝ)/r) ≤ 2 * (k:ℝ)^3 * I.card :=
    le_trans (mul_le_mul_of_nonneg_left hanti (Nat.cast_nonneg _)) hIbound
  have h3r : ((3 * n : ℕ) : ℝ)^(-(1:ℝ)/r) = (3:ℝ)^(-(1:ℝ)/r) * (n:ℝ)^(-(1:ℝ)/r) := by
    have h3eq : ((3 * n : ℕ) : ℝ) = (3:ℝ) * n := by push_cast; ring
    rw [h3eq]
    exact Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)
  have hnp : (n:ℝ) * (n:ℝ)^(-(1:ℝ)/r) = (n:ℝ)^(1-(1:ℝ)/r) := by
    have h := Real.rpow_add hnpos (1:ℝ) (-(1:ℝ)/r)
    rw [Real.rpow_one] at h
    rw [← h]
    congr 1
    ring
  have hnn' : (n:ℝ) * ((3:ℝ)^(-(1:ℝ)/r) * (n:ℝ)^(-(1:ℝ)/r)) = (3:ℝ)^(-(1:ℝ)/r) * (n:ℝ)^(1-(1:ℝ)/r) := by
    rw [← hnp]
    ring
  rw [h3r, hnn'] at hbound
  have hIlower : C0 * (n:ℝ)^(1-(1:ℝ)/r) ≤ (I.card : ℝ) := by
    rw [hC0def, div_mul_eq_mul_div, div_le_iff₀ hk3pos]
    exact le_trans hbound (le_of_eq (mul_comm _ _))
  have hsplit : (n:ℝ)^(1-ε) = (n:ℝ)^(1-(1:ℝ)/r) * (n:ℝ)^(-(ε-1/r)) := by
    rw [← Real.rpow_add hnpos]
    congr 1
    ring
  have hlt : (n:ℝ)^(1-ε) < C0 * (n:ℝ)^(1-(1:ℝ)/r) := by
    rw [hsplit, mul_comm C0]
    exact mul_lt_mul_of_pos_left hsmall (Real.rpow_pos_of_pos hnpos _)
  refine ⟨I, ?_, ?_, lt_of_lt_of_le hlt hIlower⟩
  · intro x hx
    exact (Set.Finite.mem_toFinset hfin).1 (hIsub (Finset.mem_coe.1 hx))
  · rw [SimpleGraph.isIndepSet_iff]
    intro s hs t ht hst hadj
    have hRel : ¬ Rel s t := hIind s (Finset.mem_coe.1 hs) t (Finset.mem_coe.1 ht)
    have hRel' : ¬ Rel t s := hIind t (Finset.mem_coe.1 ht) s (Finset.mem_coe.1 hs)
    rcases ((G_adj s t).1 hadj).2 with h | h
    · exact hRel h
    · exact hRel' h

end DS

open Cardinal in
theorem OMA.solution : type_of% @Erdos75.erdos_75 := by
  refine ⟨DS.Triple, DS.G, DS.chromaticCardinal_G, DS.card_triple, ?_⟩
  intro ε hε
  exact DS.finite_property ε hε
