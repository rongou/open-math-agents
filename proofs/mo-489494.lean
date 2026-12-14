import OMAStatements.S_mo_489494
import Mathlib.Order.Zorn
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions
import Mathlib.Topology.Separation.Basic
import Mathlib.Data.Finset.Lattice.Fold

open Set OMA.S_mo_489494

namespace OMA.P_mo_489494

private theorem le_generateFrom_of_subset {α : Type*} {t : TopologicalSpace α} {g : Set (Set α)}
    (h : ∀ s ∈ g, t.IsOpen s) : t ≤ TopologicalSpace.generateFrom g := by
  intro U hU
  induction hU with
  | basic s hs => exact h s hs
  | univ => exact t.isOpen_univ
  | inter _ _ _ _ ih₁ ih₂ => exact t.isOpen_inter _ _ ih₁ ih₂
  | sUnion _ _ ih => exact t.isOpen_sUnion _ ih

section CoDcpoDcpo

variable {L : Type*} [DistribLattice L] [BoundedOrder L]

private def infPrimeFilter (D : Set (PrimeFilter L)) (hDne : D.Nonempty)
    (hDdir : DirectedOn (· ≥ ·) D) : PrimeFilter L where
  carrier := {a : L | ∀ Q ∈ D, a ∈ Q.carrier}
  top_mem := fun Q _ => Q.top_mem
  bot_not_mem := by
    obtain ⟨Q, hQ⟩ := hDne
    exact fun h => Q.bot_not_mem (h Q hQ)
  upper := fun _ _ ha hab Q hQ => Q.upper (ha Q hQ) hab
  inf_mem := fun _ _ ha hb Q hQ => Q.inf_mem (ha Q hQ) (hb Q hQ)
  prime := fun a b hab => by
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨ha, hb⟩
    change ¬ (∀ Q ∈ D, a ∈ Q.carrier) at ha
    change ¬ (∀ Q ∈ D, b ∈ Q.carrier) at hb
    push Not at ha hb
    obtain ⟨Q₁, hQ₁D, hQ₁a⟩ := ha
    obtain ⟨Q₂, hQ₂D, hQ₂b⟩ := hb
    obtain ⟨Q₃, hQ₃D, h13, h23⟩ := hDdir Q₁ hQ₁D Q₂ hQ₂D
    rcases Q₃.prime (hab Q₃ hQ₃D) with ha3 | hb3
    · exact hQ₁a (h13 ha3)
    · exact hQ₂b (h23 hb3)

private theorem isGLB_infPrimeFilter (D : Set (PrimeFilter L)) (hDne : D.Nonempty)
    (hDdir : DirectedOn (· ≥ ·) D) : IsGLB D (infPrimeFilter D hDne hDdir) := by
  constructor
  · intro Q hQ a ha
    exact ha Q hQ
  · intro R hR a ha Q hQ
    exact hR hQ ha

private def supPrimeFilter (D : Set (PrimeFilter L)) (hDne : D.Nonempty)
    (hDdir : DirectedOn (· ≤ ·) D) : PrimeFilter L where
  carrier := {a : L | ∃ Q ∈ D, a ∈ Q.carrier}
  top_mem := by
    obtain ⟨Q, hQ⟩ := hDne
    exact ⟨Q, hQ, Q.top_mem⟩
  bot_not_mem := by
    rintro ⟨Q, _, hbot⟩
    exact Q.bot_not_mem hbot
  upper := fun _ _ ⟨Q, hQ, ha⟩ hab => ⟨Q, hQ, Q.upper ha hab⟩
  inf_mem := fun _ _ ⟨Q₁, hQ₁, ha⟩ ⟨Q₂, hQ₂, hb⟩ => by
    obtain ⟨Q₃, hQ₃, h13, h23⟩ := hDdir Q₁ hQ₁ Q₂ hQ₂
    exact ⟨Q₃, hQ₃, Q₃.inf_mem (h13 ha) (h23 hb)⟩
  prime := fun _ _ ⟨Q, hQ, hab⟩ => by
    rcases Q.prime hab with ha | hb
    · exact Or.inl ⟨Q, hQ, ha⟩
    · exact Or.inr ⟨Q, hQ, hb⟩

private theorem isLUB_supPrimeFilter (D : Set (PrimeFilter L)) (hDne : D.Nonempty)
    (hDdir : DirectedOn (· ≤ ·) D) : IsLUB D (supPrimeFilter D hDne hDdir) := by
  constructor
  · intro Q hQ a ha
    exact ⟨Q, hQ, ha⟩
  · intro R hR a ⟨Q, hQ, ha⟩
    exact hR hQ ha

end CoDcpoDcpo

section StonePriestley

variable {L : Type*} [DistribLattice L] [BoundedOrder L]

private noncomputable def embed (P : PrimeFilter L) : L → Bool :=
  fun a => @decide (a ∈ P.carrier) (Classical.propDecidable _)

private theorem embed_injective : Function.Injective (embed (L := L)) := by
  intro P Q h
  have hc : P.carrier = Q.carrier := by
    ext a
    have ha := congrFun h a
    simp only [embed, decide_eq_decide] at ha
    exact ha
  cases P; cases Q; congr

private theorem patchTopology_eq_induced :
    patchTopology L = TopologicalSpace.induced (embed (L := L)) inferInstance := by
  apply le_antisymm
  · rw [← continuous_iff_le_induced]
    let _ : TopologicalSpace (PrimeFilter L) := patchTopology L
    rw [continuous_pi_iff]
    intro a
    rw [continuous_discrete_rng]
    intro b
    cases b
    · have hpre : (fun P : PrimeFilter L => embed P a) ⁻¹' {false} = (basicOpen a)ᶜ := by
        ext P
        simp [embed, basicOpen]
      rw [hpre]
      exact TopologicalSpace.isOpen_generateFrom_of_mem (Or.inr ⟨a, rfl⟩)
    · have hpre : (fun P : PrimeFilter L => embed P a) ⁻¹' {true} = basicOpen a := by
        ext P
        simp [embed, basicOpen]
      rw [hpre]
      exact TopologicalSpace.isOpen_generateFrom_of_mem (Or.inl ⟨a, rfl⟩)
  · apply le_generateFrom_of_subset
    intro s hs
    rcases hs with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · refine ⟨(fun f : L → Bool => f a) ⁻¹' {true}, ?_, ?_⟩
      · exact (isOpen_discrete ({true} : Set Bool)).preimage (continuous_apply a)
      · ext P
        simp [embed, basicOpen]
    · refine ⟨(fun f : L → Bool => f a) ⁻¹' {false}, ?_, ?_⟩
      · exact (isOpen_discrete ({false} : Set Bool)).preimage (continuous_apply a)
      · ext P
        simp [embed, basicOpen]

private theorem isClosed_range_embed : IsClosed (Set.range (embed (L := L))) := by
  have hrange :
      Set.range (embed (L := L)) =
        {f : L → Bool | f ⊤ = true} ∩
        {f : L → Bool | f ⊥ = false} ∩
        (⋂ a : L, ⋂ b : L, {f : L → Bool | f (a ⊓ b) = (f a && f b)}) ∩
        (⋂ a : L, ⋂ b : L, {f : L → Bool | f (a ⊔ b) = (f a || f b)}) := by
    ext f
    simp only [mem_range, mem_inter_iff, mem_ofPred_eq, mem_iInter]
    constructor
    · rintro ⟨P, rfl⟩
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · simp [embed, P.top_mem]
      · simp [embed, P.bot_not_mem]
      · intro a b
        by_cases ha : a ∈ P.carrier <;> by_cases hb : b ∈ P.carrier
        · simp [embed, ha, hb, P.inf_mem ha hb]
        · have hab : a ⊓ b ∉ P.carrier := fun h => hb (P.upper h inf_le_right)
          simp [embed, ha, hb, hab]
        · have hab : a ⊓ b ∉ P.carrier := fun h => ha (P.upper h inf_le_left)
          simp [embed, ha, hb, hab]
        · have hab : a ⊓ b ∉ P.carrier := fun h => ha (P.upper h inf_le_left)
          simp [embed, ha, hb, hab]
      · intro a b
        by_cases ha : a ∈ P.carrier <;> by_cases hb : b ∈ P.carrier
        · simp [embed, ha, hb, P.upper ha le_sup_left]
        · simp [embed, ha, hb, P.upper ha le_sup_left]
        · simp [embed, ha, hb, P.upper hb le_sup_right]
        · have hab : a ⊔ b ∉ P.carrier := fun h => by
            rcases P.prime h with h' | h'
            · exact ha h'
            · exact hb h'
          simp [embed, ha, hb, hab]
    · rintro ⟨⟨⟨htop, hbot⟩, hinf⟩, hsup⟩
      refine ⟨{
        carrier := {a : L | f a = true}
        top_mem := htop
        bot_not_mem := by simp [hbot]
        upper := fun a b ha hab => by
          have h1 := hinf a b
          change f a = true at ha
          change f b = true
          rw [inf_eq_left.mpr hab, ha] at h1
          simpa using h1.symm
        inf_mem := fun a b ha hb => by
          change f a = true at ha
          change f b = true at hb
          change f (a ⊓ b) = true
          rw [hinf a b, ha, hb]
          rfl
        prime := fun a b hab => by
          change f (a ⊔ b) = true at hab
          rw [hsup a b] at hab
          simpa [Bool.or_eq_true] using hab
      }, ?_⟩
      funext a
      simp [embed]
  rw [hrange]
  refine (((IsClosed.inter ?_ ?_).inter ?_).inter ?_)
  · exact isClosed_eq (continuous_apply ⊤) continuous_const
  · exact isClosed_eq (continuous_apply ⊥) continuous_const
  · exact isClosed_iInter fun a => isClosed_iInter fun b => by
      have hcont : Continuous (fun f : L → Bool => f a && f b) :=
        Continuous.comp (f := fun f : L → Bool => (f a, f b))
          (g := fun p : Bool × Bool => p.1 && p.2)
          continuous_of_discreteTopology ((continuous_apply a).prodMk (continuous_apply b))
      exact isClosed_eq (continuous_apply (a ⊓ b)) hcont
  · exact isClosed_iInter fun a => isClosed_iInter fun b => by
      have hcont : Continuous (fun f : L → Bool => f a || f b) :=
        Continuous.comp (f := fun f : L → Bool => (f a, f b))
          (g := fun p : Bool × Bool => p.1 || p.2)
          continuous_of_discreteTopology ((continuous_apply a).prodMk (continuous_apply b))
      exact isClosed_eq (continuous_apply (a ⊔ b)) hcont

private theorem compactSpace_patch : @CompactSpace (PrimeFilter L) (patchTopology L) := by
  let _ : TopologicalSpace (PrimeFilter L) := patchTopology L
  refine ⟨?_⟩
  have hind : Topology.IsInducing (embed (L := L)) := ⟨patchTopology_eq_induced⟩
  rw [hind.isCompact_iff, Set.image_univ]
  exact isClosed_range_embed.isCompact

private theorem t2Space_patch : @T2Space (PrimeFilter L) (patchTopology L) := by
  let _ : TopologicalSpace (PrimeFilter L) := patchTopology L
  refine ⟨fun P Q hne => ?_⟩
  have hne' : embed P ≠ embed Q := fun h => hne (embed_injective h)
  have hex : ∃ a : L, embed P a ≠ embed Q a := Function.ne_iff.mp hne'
  obtain ⟨a, ha⟩ := hex
  have hop : IsOpen (basicOpen a) :=
    TopologicalSpace.isOpen_generateFrom_of_mem (Or.inl ⟨a, rfl⟩)
  have hcp : IsOpen (basicOpen a)ᶜ :=
    TopologicalSpace.isOpen_generateFrom_of_mem (Or.inr ⟨a, rfl⟩)
  by_cases hPa : a ∈ P.carrier
  · have hQa : a ∉ Q.carrier := by
      intro hQa
      apply ha
      simp [embed, hPa, hQa]
    exact ⟨basicOpen a, (basicOpen a)ᶜ, hop, hcp, hPa, hQa, disjoint_compl_right⟩
  · have hQa : a ∈ Q.carrier := by
      by_contra hQa
      apply ha
      simp [embed, hPa, hQa]
    exact ⟨(basicOpen a)ᶜ, basicOpen a, hcp, hop, hPa, hQa, disjoint_compl_left⟩

private theorem primeFilter_separation {a b : L} (h : ¬ a ≤ b) :
    ∃ P : PrimeFilter L, a ∈ P.carrier ∧ b ∉ P.carrier := by
  let S : Set (Set L) := {F | ⊤ ∈ F ∧ b ∉ F ∧
    (∀ ⦃x y : L⦄, x ∈ F → x ≤ y → y ∈ F) ∧
    (∀ ⦃x y : L⦄, x ∈ F → y ∈ F → x ⊓ y ∈ F) ∧
    a ∈ F}
  have htop_mem : {x : L | a ≤ x} ∈ S :=
    ⟨le_top, h, fun _ _ hx hxy => le_trans hx hxy, fun _ _ hx hy => le_inf hx hy, le_rfl⟩
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hcS hc hne
    refine ⟨⋃₀ c, ⟨?_, ?_, ?_, ?_, ?_⟩, fun s hs => subset_sUnion_of_mem hs⟩
    · obtain ⟨s, hs⟩ := hne
      exact ⟨s, hs, (hcS hs).1⟩
    · rintro ⟨s, hs, hbs⟩
      exact (hcS hs).2.1 hbs
    · rintro x y ⟨s, hs, hxs⟩ hxy
      exact ⟨s, hs, (hcS hs).2.2.1 hxs hxy⟩
    · rintro x y ⟨s₁, hs₁, hx⟩ ⟨s₂, hs₂, hy⟩
      rcases hc.total hs₁ hs₂ with h12 | h21
      · exact ⟨s₂, hs₂, (hcS hs₂).2.2.2.1 (h12 hx) hy⟩
      · exact ⟨s₁, hs₁, (hcS hs₁).2.2.2.1 hx (h21 hy)⟩
    · obtain ⟨s, hs⟩ := hne
      exact ⟨s, hs, (hcS hs).2.2.2.2⟩
  obtain ⟨M, _, hMmax⟩ := zorn_subset_nonempty S hchain {x : L | a ≤ x} htop_mem
  have hMS : M ∈ S := hMmax.prop
  have hbot : ⊥ ∉ M := fun hbot => hMS.2.1 (hMS.2.2.1 hbot bot_le)
  have hprime : ∀ ⦃x y : L⦄, x ⊔ y ∈ M → x ∈ M ∨ y ∈ M := by
    intro x y hxy
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hxM, hyM⟩
    have hgen : ∀ u : L, u ∉ M → b ∈ {z : L | ∃ m ∈ M, m ⊓ u ≤ z} := by
      intro u huM
      let N : Set L := {z : L | ∃ m ∈ M, m ⊓ u ≤ z}
      have hMN : M ⊆ N := fun m hm => ⟨m, hm, inf_le_left⟩
      have huN : u ∈ N := ⟨⊤, hMS.1, inf_le_right⟩
      by_contra hbN
      have hNS : N ∈ S := by
        refine ⟨hMN hMS.1, hbN, ?_, ?_, hMN hMS.2.2.2.2⟩
        · rintro z₁ z₂ ⟨m, hm, hmz⟩ hz
          exact ⟨m, hm, le_trans hmz hz⟩
        · rintro z₁ z₂ ⟨m₁, hm₁, h1⟩ ⟨m₂, hm₂, h2⟩
          refine ⟨m₁ ⊓ m₂, hMS.2.2.2.1 hm₁ hm₂, ?_⟩
          exact le_inf (le_trans (inf_le_inf_right u inf_le_left) h1)
            (le_trans (inf_le_inf_right u inf_le_right) h2)
      have hNM : N ⊆ M := hMmax.le_of_ge hNS hMN
      exact huM (hNM huN)
    obtain ⟨m₁, hm₁, h1⟩ := hgen x hxM
    obtain ⟨m₂, hm₂, h2⟩ := hgen y hyM
    let m := m₁ ⊓ m₂
    have hmM : m ∈ M := hMS.2.2.2.1 hm₁ hm₂
    have hmx : m ⊓ x ≤ b := le_trans (inf_le_inf_right x inf_le_left) h1
    have hmy : m ⊓ y ≤ b := le_trans (inf_le_inf_right y inf_le_right) h2
    have hmb : m ⊓ (x ⊔ y) ≤ b := by
      rw [inf_sup_left]
      exact sup_le hmx hmy
    exact hMS.2.1 (hMS.2.2.1 (hMS.2.2.2.1 hmM hxy) hmb)
  exact ⟨⟨M, hMS.1, hbot, hMS.2.2.1, hMS.2.2.2.1, hprime⟩, hMS.2.2.2.2, hMS.2.1⟩

private theorem basicOpen_subset_iff {a b : L} :
    basicOpen a ⊆ basicOpen b ↔ a ≤ b := by
  constructor
  · intro h
    by_contra hnot
    obtain ⟨P, ha, hb⟩ := primeFilter_separation hnot
    exact hb (h ha)
  · intro hab P ha
    exact P.upper ha hab

private theorem isUpperSet_basicOpen (a : L) : IsUpperSet (basicOpen a) :=
  fun _ _ hle ha => hle ha

private theorem patchTopology_le_spectralTopology :
    patchTopology L ≤ spectralTopology L := by
  apply le_generateFrom_of_subset
  rintro _ ⟨a, rfl⟩
  exact TopologicalSpace.isOpen_generateFrom_of_mem (Or.inl ⟨a, rfl⟩)

private theorem alexandroffTopology_le_spectralTopology :
    alexandroffTopology L ≤ spectralTopology L := by
  apply le_generateFrom_of_subset
  rintro _ ⟨a, rfl⟩
  exact isUpperSet_basicOpen a

private theorem scottTopology_le_spectralTopology :
    scottTopology L ≤ spectralTopology L := by
  apply le_generateFrom_of_subset
  rintro _ ⟨a, rfl⟩
  refine ⟨isUpperSet_basicOpen a, fun D hDne hDdir P hPlub hPa => ?_⟩
  have hPeq : P = supPrimeFilter D hDne hDdir := hPlub.unique (isLUB_supPrimeFilter D hDne hDdir)
  rw [hPeq] at hPa
  obtain ⟨Q, hQD, hQa⟩ := hPa
  exact ⟨Q, hQD, hQa⟩

private theorem exists_basicOpen_subset_of_patchOpen_upper {U : Set (PrimeFilter L)}
    (hopen : (patchTopology L).IsOpen U) (hup : IsUpperSet U) {P : PrimeFilter L} (hPU : P ∈ U) :
    ∃ a : L, P ∈ basicOpen a ∧ basicOpen a ⊆ U := by
  let _ : TopologicalSpace (PrimeFilter L) := patchTopology L
  have _ : CompactSpace (PrimeFilter L) := compactSpace_patch
  have hopen' : IsOpen U := hopen
  have hcomp : IsCompact Uᶜ := hopen'.isClosed_compl.isCompact
  have hcov : Uᶜ ⊆ ⋃ a ∈ P.carrier, (basicOpen a)ᶜ := by
    intro Q hQU
    have hnotle : ¬ P ≤ Q := fun hle => hQU (hup hle hPU)
    change ¬ (P.carrier ⊆ Q.carrier) at hnotle
    rw [Set.not_subset] at hnotle
    obtain ⟨a, haP, haQ⟩ := hnotle
    exact Set.mem_biUnion haP haQ
  have hop : ∀ a ∈ P.carrier, IsOpen (basicOpen a)ᶜ := fun a _ =>
    TopologicalSpace.isOpen_generateFrom_of_mem (Or.inr ⟨a, rfl⟩)
  obtain ⟨s, hsP, hfin, hsub⟩ := hcomp.elim_finite_subcover_image hop hcov
  let fs : Finset L := hfin.toFinset
  have hinf_mem : ∀ (t : Finset L), (∀ x ∈ t, x ∈ P.carrier) → t.inf id ∈ P.carrier := by
    intro t
    induction t using Finset.cons_induction with
    | empty =>
      intro _
      exact P.top_mem
    | cons x t hx ih =>
      intro ht
      rw [Finset.inf_cons]
      exact P.inf_mem (ht x (Finset.mem_cons_self x t))
        (ih fun y hy => ht y (Finset.mem_cons_of_mem hy))
  refine ⟨fs.inf id, hinf_mem fs (fun a ha => hsP (hfin.mem_toFinset.mp ha)), ?_⟩
  intro Q hQ
  by_contra hQU
  have hQmem : Q ∈ ⋃ a ∈ s, (basicOpen a)ᶜ := hsub hQU
  rw [Set.mem_iUnion₂] at hQmem
  obtain ⟨a, has, haQ⟩ := hQmem
  have hle : fs.inf id ≤ a := Finset.inf_le (hfin.mem_toFinset.mpr has)
  exact haQ (Q.upper hQ hle)

private theorem spectralOpen_of_patchOpen_upper {U : Set (PrimeFilter L)}
    (hopen : (patchTopology L).IsOpen U) (hup : IsUpperSet U) :
    (spectralTopology L).IsOpen U := by
  have hEq : U = ⋃₀ {V : Set (PrimeFilter L) | ∃ a : L, V = basicOpen a ∧ V ⊆ U} := by
    ext P
    constructor
    · intro hPU
      obtain ⟨a, hPa, hsub⟩ := exists_basicOpen_subset_of_patchOpen_upper hopen hup hPU
      exact ⟨basicOpen a, ⟨a, rfl, hsub⟩, hPa⟩
    · rintro ⟨V, ⟨_, _, hsub⟩, hPV⟩
      exact hsub hPV
  rw [hEq]
  apply (spectralTopology L).isOpen_sUnion
  rintro V ⟨a, rfl, _⟩
  exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨a, rfl⟩

private theorem basicOpen_finset_sup (s : Finset L) :
    basicOpen (s.sup id) = ⋃ a ∈ s, basicOpen a := by
  induction s using Finset.cons_induction with
  | empty =>
    ext P
    simp [basicOpen, P.bot_not_mem]
  | cons x t hx ih =>
    ext P
    rw [Finset.sup_cons, Set.mem_iUnion₂]
    constructor
    · intro h
      rcases P.prime h with hxP | htP
      · exact ⟨x, Finset.mem_cons_self x t, hxP⟩
      · rw [show t.sup id ∈ P.carrier ↔ P ∈ basicOpen (t.sup id) from Iff.rfl, ih,
          Set.mem_iUnion₂] at htP
        obtain ⟨a, hat, haP⟩ := htP
        exact ⟨a, Finset.mem_cons_of_mem hat, haP⟩
    · rintro ⟨a, ha, haP⟩
      rcases Finset.mem_cons.mp ha with rfl | hat
      · exact P.upper haP le_sup_left
      · have hle : a ≤ t.sup id := Finset.le_sup (f := id) hat
        exact P.upper haP (le_trans hle le_sup_right)

private theorem isClopen_patch_basicOpen (a : L) :
    @IsClopen (PrimeFilter L) (patchTopology L) (basicOpen a) := by
  let _ : TopologicalSpace (PrimeFilter L) := patchTopology L
  refine ⟨?_, TopologicalSpace.isOpen_generateFrom_of_mem (Or.inl ⟨a, rfl⟩)⟩
  rw [← isOpen_compl_iff]
  exact TopologicalSpace.isOpen_generateFrom_of_mem (Or.inr ⟨a, rfl⟩)

private theorem isCompact_spectral_basicOpen (a : L) :
    @IsCompact (PrimeFilter L) (spectralTopology L) (basicOpen a) := by
  have hcomp_patch : @IsCompact (PrimeFilter L) (patchTopology L) (basicOpen a) := by
    let _ : TopologicalSpace (PrimeFilter L) := patchTopology L
    have _ : CompactSpace (PrimeFilter L) := compactSpace_patch
    exact (isClopen_patch_basicOpen a).1.isCompact
  have hcont : @Continuous (PrimeFilter L) (PrimeFilter L)
      (patchTopology L) (spectralTopology L) id :=
    continuous_id_iff_le.mpr patchTopology_le_spectralTopology
  simpa using @IsCompact.image (PrimeFilter L) (PrimeFilter L)
    (patchTopology L) (spectralTopology L) _ id hcomp_patch hcont

private theorem eq_basicOpen_of_compact_spectralOpen {U : Set (PrimeFilter L)}
    (hcomp : @IsCompact (PrimeFilter L) (spectralTopology L) U)
    (hopen : (spectralTopology L).IsOpen U) :
    ∃ a : L, basicOpen a = U := by
  let _ : TopologicalSpace (PrimeFilter L) := spectralTopology L
  have hpatch : (patchTopology L).IsOpen U := patchTopology_le_spectralTopology U hopen
  have hup : IsUpperSet U := alexandroffTopology_le_spectralTopology U hopen
  let A : Set L := {a : L | basicOpen a ⊆ U}
  have hcov : U ⊆ ⋃ a ∈ A, basicOpen a := by
    intro P hPU
    obtain ⟨a, hPa, hsub⟩ := exists_basicOpen_subset_of_patchOpen_upper hpatch hup hPU
    exact Set.mem_biUnion hsub hPa
  have hop : ∀ a ∈ A, IsOpen (basicOpen a) := fun a _ =>
    TopologicalSpace.isOpen_generateFrom_of_mem ⟨a, rfl⟩
  obtain ⟨s, hsA, hfin, hsub⟩ := hcomp.elim_finite_subcover_image hop hcov
  let fs : Finset L := hfin.toFinset
  refine ⟨fs.sup id, Set.Subset.antisymm ?_ ?_⟩
  · rw [basicOpen_finset_sup]
    exact Set.iUnion₂_subset fun a ha => hsA (hfin.mem_toFinset.mp ha)
  · rw [basicOpen_finset_sup]
    refine hsub.trans (Set.iUnion₂_subset fun a ha => ?_)
    exact Set.subset_biUnion_of_mem (hfin.mem_toFinset.mpr ha)

private theorem eq_basicOpen_of_clopen_patch_upper {U : Set (PrimeFilter L)}
    (hclopen : @IsClopen (PrimeFilter L) (patchTopology L) U)
    (hup : IsUpperSet U) :
    ∃ a : L, basicOpen a = U := by
  let _ : TopologicalSpace (PrimeFilter L) := patchTopology L
  have _ : CompactSpace (PrimeFilter L) := compactSpace_patch
  have hcomp : IsCompact U := hclopen.1.isCompact
  let A : Set L := {a : L | basicOpen a ⊆ U}
  have hcov : U ⊆ ⋃ a ∈ A, basicOpen a := by
    intro P hPU
    obtain ⟨a, hPa, hsub⟩ := exists_basicOpen_subset_of_patchOpen_upper hclopen.2 hup hPU
    exact Set.mem_biUnion hsub hPa
  have hop : ∀ a ∈ A, IsOpen (basicOpen a) := fun a _ =>
    TopologicalSpace.isOpen_generateFrom_of_mem (Or.inl ⟨a, rfl⟩)
  obtain ⟨s, hsA, hfin, hsub⟩ := hcomp.elim_finite_subcover_image hop hcov
  let fs : Finset L := hfin.toFinset
  refine ⟨fs.sup id, Set.Subset.antisymm ?_ ?_⟩
  · rw [basicOpen_finset_sup]
    exact Set.iUnion₂_subset fun a ha => hsA (hfin.mem_toFinset.mp ha)
  · rw [basicOpen_finset_sup]
    refine hsub.trans (Set.iUnion₂_subset fun a ha => ?_)
    exact Set.subset_biUnion_of_mem (hfin.mem_toFinset.mpr ha)

private noncomputable def stoneOrderIso :
    L ≃o {U : Set (PrimeFilter L) //
      @IsCompact (PrimeFilter L) (spectralTopology L) U ∧ (spectralTopology L).IsOpen U} :=
  OrderIso.ofRelIsoLT
    { toFun := fun a =>
        ⟨basicOpen a, isCompact_spectral_basicOpen a,
          TopologicalSpace.isOpen_generateFrom_of_mem ⟨a, rfl⟩⟩
      invFun := fun U => Classical.choose (eq_basicOpen_of_compact_spectralOpen U.2.1 U.2.2)
      left_inv := fun a => by
        have h := Classical.choose_spec
          (eq_basicOpen_of_compact_spectralOpen (isCompact_spectral_basicOpen a)
            (TopologicalSpace.isOpen_generateFrom_of_mem ⟨a, rfl⟩))
        exact le_antisymm (basicOpen_subset_iff.mp h.subset) (basicOpen_subset_iff.mp h.symm.subset)
      right_inv := fun U => Subtype.ext
        (Classical.choose_spec (eq_basicOpen_of_compact_spectralOpen U.2.1 U.2.2))
      map_rel_iff' := by
        intro a b
        change basicOpen a < basicOpen b ↔ a < b
        simp only [lt_iff_le_not_ge, basicOpen_subset_iff] }

private noncomputable def priestleyOrderIso :
    L ≃o {U : Set (PrimeFilter L) //
      @IsClopen (PrimeFilter L) (patchTopology L) U ∧ IsUpperSet U} :=
  OrderIso.ofRelIsoLT
    { toFun := fun a => ⟨basicOpen a, isClopen_patch_basicOpen a, isUpperSet_basicOpen a⟩
      invFun := fun U => Classical.choose (eq_basicOpen_of_clopen_patch_upper U.2.1 U.2.2)
      left_inv := fun a => by
        have h := Classical.choose_spec
          (eq_basicOpen_of_clopen_patch_upper (isClopen_patch_basicOpen a) (isUpperSet_basicOpen a))
        exact le_antisymm (basicOpen_subset_iff.mp h.subset) (basicOpen_subset_iff.mp h.symm.subset)
      right_inv := fun U => Subtype.ext
        (Classical.choose_spec (eq_basicOpen_of_clopen_patch_upper U.2.1 U.2.2))
      map_rel_iff' := by
        intro a b
        change basicOpen a < basicOpen b ↔ a < b
        simp only [lt_iff_le_not_ge, basicOpen_subset_iff] }

private theorem spectral_intersections (U : Set (PrimeFilter L)) :
    ((spectralTopology L).IsOpen U ↔
      (patchTopology L).IsOpen U ∧ (alexandroffTopology L).IsOpen U) ∧
    ((spectralTopology L).IsOpen U ↔
      (patchTopology L).IsOpen U ∧ (scottTopology L).IsOpen U) := by
  constructor
  · constructor
    · intro h
      exact ⟨patchTopology_le_spectralTopology U h, alexandroffTopology_le_spectralTopology U h⟩
    · rintro ⟨hp, ha⟩
      exact spectralOpen_of_patchOpen_upper hp ha
  · constructor
    · intro h
      exact ⟨patchTopology_le_spectralTopology U h, scottTopology_le_spectralTopology U h⟩
    · rintro ⟨hp, hs⟩
      exact spectralOpen_of_patchOpen_upper hp hs.1

end StonePriestley

section PatchCoScott

variable {L : Type*} [DistribLattice L] [BoundedOrder L]

private theorem basicOpen_mem_patchCoScottFamily (a : L) :
    basicOpen a ∈ patchCoScottFamily L := by
  refine ⟨TopologicalSpace.isOpen_generateFrom_of_mem (Or.inl ⟨a, rfl⟩),
    isUpperSet_basicOpen a, ?_⟩
  intro D hDne hDdir hDsub P hPglb
  have hPeq : P = infPrimeFilter D hDne hDdir := hPglb.unique (isGLB_infPrimeFilter D hDne hDdir)
  rw [hPeq]
  intro Q hQD
  exact hDsub hQD

private theorem patchCoScottFamily_inter {U V : Set (PrimeFilter L)}
    (hU : U ∈ patchCoScottFamily L) (hV : V ∈ patchCoScottFamily L) :
    U ∩ V ∈ patchCoScottFamily L := by
  refine ⟨(patchTopology L).isOpen_inter U V hU.1 hV.1, hU.2.1.inter hV.2.1, ?_⟩
  intro D hDne hDdir hDsub P hPglb
  exact ⟨hU.2.2 D hDne hDdir (hDsub.trans Set.inter_subset_left) P hPglb,
    hV.2.2 D hDne hDdir (hDsub.trans Set.inter_subset_right) P hPglb⟩

private theorem patchCoScottFamily_union {U V : Set (PrimeFilter L)}
    (hU : U ∈ patchCoScottFamily L) (hV : V ∈ patchCoScottFamily L) :
    U ∪ V ∈ patchCoScottFamily L := by
  let _ : TopologicalSpace (PrimeFilter L) := patchTopology L
  refine ⟨IsOpen.union hU.1 hV.1, hU.2.1.union hV.2.1, ?_⟩
  intro D hDne hDdir hDsub P hPglb
  by_cases hcof : ∀ Q ∈ D, ∃ R ∈ D, R ≤ Q ∧ R ∈ U
  · let D' : Set (PrimeFilter L) := D ∩ U
    have hD'ne : D'.Nonempty := by
      obtain ⟨Q, hQ⟩ := hDne
      obtain ⟨R, hRD, _, hRU⟩ := hcof Q hQ
      exact ⟨R, hRD, hRU⟩
    have hD'dir : DirectedOn (· ≥ ·) D' := by
      intro Q₁ hQ₁ Q₂ hQ₂
      obtain ⟨Q₃, hQ₃D, h13, h23⟩ := hDdir Q₁ hQ₁.1 Q₂ hQ₂.1
      obtain ⟨R, hRD, hRQ₃, hRU⟩ := hcof Q₃ hQ₃D
      exact ⟨R, ⟨hRD, hRU⟩, le_trans hRQ₃ h13, le_trans hRQ₃ h23⟩
    have hD'glb : IsGLB D' P := by
      constructor
      · intro R hR
        exact hPglb.1 hR.1
      · intro S hS
        apply hPglb.2
        intro Q hQD
        obtain ⟨R, hRD, hRQ, hRU⟩ := hcof Q hQD
        exact le_trans (hS ⟨hRD, hRU⟩) hRQ
    exact Or.inl (hU.2.2 D' hD'ne hD'dir Set.inter_subset_right P hD'glb)
  · push Not at hcof
    obtain ⟨Q₀, hQ₀D, hQ₀⟩ := hcof
    let D' : Set (PrimeFilter L) := {R ∈ D | R ≤ Q₀}
    have hD'ne : D'.Nonempty := ⟨Q₀, hQ₀D, le_rfl⟩
    have hD'dir : DirectedOn (· ≥ ·) D' := by
      intro R₁ hR₁ R₂ hR₂
      obtain ⟨R₃, hR₃D, h13, h23⟩ := hDdir R₁ hR₁.1 R₂ hR₂.1
      exact ⟨R₃, ⟨hR₃D, le_trans h13 hR₁.2⟩, h13, h23⟩
    have hD'sub : D' ⊆ V := by
      intro R hR
      rcases hDsub hR.1 with hRU | hRV
      · exact False.elim (hQ₀ R hR.1 hR.2 hRU)
      · exact hRV
    have hD'glb : IsGLB D' P := by
      constructor
      · intro R hR
        exact hPglb.1 hR.1
      · intro S hS
        apply hPglb.2
        intro Q hQD
        obtain ⟨R, hRD, hRQ, hRQ₀⟩ := hDdir Q hQD Q₀ hQ₀D
        exact le_trans (hS ⟨hRD, hRQ₀⟩) hRQ
    exact Or.inr (hV.2.2 D' hD'ne hD'dir hD'sub P hD'glb)

private theorem generateFrom_patchCoScottFamily :
    TopologicalSpace.generateFrom (patchCoScottFamily L) = spectralTopology L := by
  apply le_antisymm
  · apply le_generateFrom_of_subset
    rintro _ ⟨a, rfl⟩
    exact TopologicalSpace.isOpen_generateFrom_of_mem (basicOpen_mem_patchCoScottFamily a)
  · apply le_generateFrom_of_subset
    intro U hU
    exact spectralOpen_of_patchOpen_upper hU.1 hU.2.1

end PatchCoScott

section Counterexample

private def natPrimeFilter (n : ℕ) : PrimeFilter (WithTop ℕ) where
  carrier := {x : WithTop ℕ | WithTop.some (n + 1) ≤ x}
  top_mem := by simp
  bot_not_mem := by
    change ¬ WithTop.some (n + 1) ≤ WithTop.some 0
    rw [WithTop.coe_le_coe]
    omega
  upper := fun _ _ ha hab => le_trans ha hab
  inf_mem := fun _ _ ha hb => by
    change WithTop.some (n + 1) ≤ _
    exact le_inf ha hb
  prime := fun a b hab => by
    rcases le_total a b with h | h
    · rw [sup_eq_right.mpr h] at hab
      exact Or.inr hab
    · rw [sup_eq_left.mpr h] at hab
      exact Or.inl hab

private def topPrimeFilter : PrimeFilter (WithTop ℕ) where
  carrier := {⊤}
  top_mem := rfl
  bot_not_mem := by
    change WithTop.some 0 ≠ ⊤
    exact WithTop.coe_ne_top
  upper := fun _ b ha hab => by
    change _ = ⊤ at ha
    change b = ⊤
    subst ha
    exact top_unique hab
  inf_mem := fun a b ha hb => by
    change a = ⊤ at ha
    change b = ⊤ at hb
    change a ⊓ b = ⊤
    subst ha; subst hb
    simp
  prime := fun a b hab => by
    change a ⊔ b = ⊤ at hab
    cases a with
    | top => exact Or.inl rfl
    | coe m =>
      cases b with
      | top => exact Or.inr rfl
      | coe k =>
        exfalso
        exact WithTop.coe_ne_top (a := max m k) hab

private theorem counterexample_withTop_nat :
    ∃ (S : Set (Set (PrimeFilter (WithTop ℕ)))),
      (∀ U ∈ S, U ∈ patchCoScottFamily (WithTop ℕ)) ∧
      ⋃₀ S ∉ patchCoScottFamily (WithTop ℕ) := by
  let S : Set (Set (PrimeFilter (WithTop ℕ))) :=
    Set.range (fun n : ℕ => basicOpen (WithTop.some (n + 1)))
  refine ⟨S, ?_, ?_⟩
  · rintro U ⟨n, rfl⟩
    exact basicOpen_mem_patchCoScottFamily _
  · intro hS
    let D : Set (PrimeFilter (WithTop ℕ)) := Set.range natPrimeFilter
    have hDne : D.Nonempty := ⟨natPrimeFilter 0, 0, rfl⟩
    have hDdir : DirectedOn (· ≥ ·) D := by
      rintro _ ⟨m, rfl⟩ _ ⟨k, rfl⟩
      refine ⟨natPrimeFilter (max m k), ⟨max m k, rfl⟩, ?_, ?_⟩
      · intro x hx
        simp only [natPrimeFilter, mem_ofPred_eq] at hx ⊢
        exact le_trans (WithTop.coe_le_coe.mpr (by omega)) hx
      · intro x hx
        simp only [natPrimeFilter, mem_ofPred_eq] at hx ⊢
        exact le_trans (WithTop.coe_le_coe.mpr (by omega)) hx
    have hDsub : D ⊆ ⋃₀ S := by
      rintro _ ⟨n, rfl⟩
      refine ⟨basicOpen (WithTop.some (n + 1)), ⟨n, rfl⟩, ?_⟩
      simp [basicOpen, natPrimeFilter]
    have hglb : IsGLB D topPrimeFilter := by
      constructor
      · rintro _ ⟨n, rfl⟩ x hx
        change x = ⊤ at hx
        subst hx
        simp [natPrimeFilter]
      · intro Q hQ x hxQ
        change x = ⊤
        cases x with
        | top => rfl
        | coe k =>
          have hk : Q ≤ natPrimeFilter k := hQ ⟨k, rfl⟩
          have hle : WithTop.some (k + 1) ≤ WithTop.some k := by
            simpa [natPrimeFilter] using hk hxQ
          rw [WithTop.coe_le_coe] at hle
          omega
    have hmem : topPrimeFilter ∈ ⋃₀ S := hS.2.2 D hDne hDdir hDsub topPrimeFilter hglb
    rcases hmem with ⟨_, ⟨n, rfl⟩, hn⟩
    exact WithTop.coe_ne_top hn

end Counterexample

end OMA.P_mo_489494

theorem OMA.solution : type_of% @OMA.S_mo_489494.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro L _ _ D hDne hDdir
    exact ⟨OMA.P_mo_489494.infPrimeFilter D hDne hDdir,
      OMA.P_mo_489494.isGLB_infPrimeFilter D hDne hDdir⟩
  · intro L _ _ D hDne hDdir
    exact ⟨OMA.P_mo_489494.supPrimeFilter D hDne hDdir,
      OMA.P_mo_489494.isLUB_supPrimeFilter D hDne hDdir⟩
  · intro L _ _
    exact ⟨OMA.P_mo_489494.compactSpace_patch,
      OMA.P_mo_489494.t2Space_patch,
      ⟨OMA.P_mo_489494.stoneOrderIso, fun _ => rfl⟩,
      ⟨OMA.P_mo_489494.priestleyOrderIso, fun _ => rfl⟩⟩
  · intro L _ _ U
    exact OMA.P_mo_489494.spectral_intersections U
  · intro L _ _
    exact ⟨OMA.P_mo_489494.basicOpen_mem_patchCoScottFamily,
      fun _ _ hU hV =>
        ⟨OMA.P_mo_489494.patchCoScottFamily_inter hU hV,
         OMA.P_mo_489494.patchCoScottFamily_union hU hV⟩,
      OMA.P_mo_489494.generateFrom_patchCoScottFamily⟩
  · exact OMA.P_mo_489494.counterexample_withTop_nat
