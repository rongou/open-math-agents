import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Tactic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Logic.Equiv.Fintype

/-! The two marked affine configurations of Lam’s weight-19 case 2.

Delete the distinguished three-secant, putting its marked points 0, 9 and 18 at
infinity. The first four heavy lines and last two heavy lines become horizontal
and vertical. Sixteen marked cells remain. Eight fill a 4 by 2 rectangle.
The other eight have two in each of its four rows. The vertical medium lines
pair them without pairing two from the same row. On the four rows the pairing
is either two doubled edges or a four-cycle. Both are normalized below by row
and column permutations.

The two hypotheses are finite Latin-square searches. Each asks for the
exclusion of nine mutually orthogonal order-ten squares on a fixed grid, with
one square taking each symbol zero or two times on the sixteen cells, and the
other eight taking each symbol one or three times there. The entire incidence
matrix, as well as any coordinate relabelings, has been eliminated from both
searches.

The case numbers and starting data are those of Bright et al., A SAT-based
Resolution of Lam's Problem, https://doi.org/10.1609/aaai.v35i5.16483 .
-/

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

/- The medium lines through the interior point on the last two heavy lines of
Lam's case 2 induce a matching of the eight singleton interior points. -/
namespace Weight19Pencil
open Finset

private abbrev Rows := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
private abbrev Points := Fin 19 ⊕ Fin 92
private abbrev Model := Rows → Points → Bool
private abbrev inside (p : Fin 19) : Points := .inl p
private abbrev heavy (a : Fin 6) : Rows := .inl a
private abbrev med (b : Fin 37) : Rows := .inr (.inl b)
private abbrev light (c : Fin 68) : Rows := .inr (.inr c)

private def tail (t : Fin 8) : Fin 19 := ⟨10 + t.val, by omega⟩
private def D (p : Fin 19) : Finset (Fin 6) :=
  (([[0,1,2,3],[0,4],[0,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],[4,5],
    [0],[0],[1],[1],[2],[2],[3],[3],[]] : List (List (Fin 6)))[p.val]!).toFinset

private theorem tail_injective : Function.Injective tail := by
  intro t u h
  apply Fin.ext
  have := congrArg Fin.val h
  simp [tail] at this
  exact this

theorem mediumPencil (M : Model)
    (pointPair : ∀ p q : Points, p ≠ q → ∃! l, M l p = true ∧ M l q = true)
    (mediumThree : ∀ b, (univ.filter fun p : Fin 19 => M (med b) (inside p) = true).card = 3)
    (lightOne : ∀ c, (univ.filter fun p : Fin 19 => M (light c) (inside p) = true).card ≤ 1)
    (heavySpec : ∀ p, (univ.filter fun a : Fin 6 => M (heavy a) (inside p) = true) = D p)
    (marked : ∀ p : Fin 19, M (med 0) (inside p) = decide (p = 0 ∨ p = 9 ∨ p = 18)) :
    ∃ f : Fin 8 → Fin 8, (∀ t, f (f t) = t) ∧ (∀ t, (f t).val/2 ≠ t.val/2) ∧
      (∀ t, ∃ b : Fin 37, M (med b) (inside 9) = true ∧
        M (med b) (inside (tail t)) = true ∧ M (med b) (inside (tail (f t))) = true) := by
  classical
  have ne9 : ∀ t : Fin 8, (9 : Fin 19) ≠ tail t := by decide
  have offMarked : ∀ t : Fin 8, ¬ (tail t = 0 ∨ tail t = 9 ∨ tail t = 18) := by decide
  have separate : ∀ t : Fin 8, ∀ a : Fin 6, a ∈ D 9 → a ∉ D (tail t) := by decide
  have classify : ∀ p : Fin 19, p ≠ 9 → (p = 0 ∨ p = 18) ∨
      (∃ a : Fin 6, a ∈ D 9 ∧ a ∈ D p) ∨ ∃ u, tail u = p := by decide
  have sameGroup : ∀ t u : Fin 8, u.val/2 = t.val/2 →
      ∃ a : Fin 6, a ∈ D (tail t) ∧ a ∈ D (tail u) := by decide
  have inc (a : Fin 6) (p : Fin 19) : M (heavy a) (inside p) = true ↔ a ∈ D p := by
    rw [← heavySpec]
    simp
  have uniqueLine (p q : Fin 19) (hne : p ≠ q) (r s : Rows)
      (hr : M r (inside p) = true ∧ M r (inside q) = true)
      (hs : M s (inside p) = true ∧ M s (inside q) = true) : r = s :=
    (pointPair (inside p) (inside q) (fun h => hne (Sum.inl.inj h))).unique hr hs
  let Partner (t u : Fin 8) : Prop := t ≠ u ∧ ∃ b : Fin 37,
    M (med b) (inside 9) = true ∧ M (med b) (inside (tail t)) = true ∧
      M (med b) (inside (tail u)) = true
  have partners (t : Fin 8) : ∃! u, Partner t u := by
    obtain ⟨l, hl, _⟩ := pointPair (inside 9) (inside (tail t))
      (fun h => ne9 t (Sum.inl.inj h))
    rcases l with a | b
    · exact False.elim (separate t a ((inc a 9).mp hl.1) ((inc a _).mp hl.2))
    rcases b with b | c
    swap
    · exact False.elim (ne9 t ((card_le_one_iff.mp (lightOne c))
        (mem_filter.mpr ⟨mem_univ _, hl.1⟩) (mem_filter.mpr ⟨mem_univ _, hl.2⟩)))
    let S := univ.filter fun p : Fin 19 => M (med b) (inside p) = true
    have memS (x : Fin 19) : x ∈ S ↔ M (med b) (inside x) = true := by simp [S]
    have h9 : (9 : Fin 19) ∈ S := (memS _).mpr hl.1
    have ht : tail t ∈ S.erase 9 := mem_erase.mpr ⟨(ne9 t).symm, (memS _).mpr hl.2⟩
    have hcard : ((S.erase 9).erase (tail t)).card = 1 := by
      rw [card_erase_of_mem ht, card_erase_of_mem h9, show S.card = 3 from mediumThree b]
    obtain ⟨z,hz⟩ := card_eq_one.mp hcard
    have zmem : z ∈ (S.erase 9).erase (tail t) := by rw [hz]; exact mem_singleton_self z
    obtain ⟨zt,hz'⟩ := mem_erase.mp zmem
    obtain ⟨z9,hzs⟩ := mem_erase.mp hz'
    have bz := (memS z).mp hzs
    rcases classify z z9 with hmarked | ⟨a,ha9,haz⟩ | ⟨u,rfl⟩
    · have mz : M (med 0) (inside z) = true := by
        rw [marked]; exact decide_eq_true (by tauto)
      have eq := uniqueLine 9 z z9.symm (med b) (med 0) ⟨hl.1,bz⟩ ⟨by simp [marked],mz⟩
      have mt : M (med 0) (inside (tail t)) = true := eq ▸ hl.2
      rw [marked] at mt
      exact False.elim (offMarked t (of_decide_eq_true mt))
    · have eq := uniqueLine 9 z z9.symm (med b) (heavy a) ⟨hl.1,bz⟩
        ⟨(inc _ _).mpr ha9,(inc _ _).mpr haz⟩
      cases eq
    · refine ⟨u, ⟨fun h => zt ((congrArg tail h).symm), b,hl.1,hl.2,bz⟩, ?_⟩
      rintro v ⟨tv,c,c9,ct,cv⟩
      have lineEq := uniqueLine 9 (tail t) (ne9 t) (med c) (med b) ⟨c9,ct⟩ hl
      have bv : M (med b) (inside (tail v)) = true := lineEq ▸ cv
      have hv : tail v ∈ (S.erase 9).erase (tail t) :=
        mem_erase.mpr ⟨fun h => tv (tail_injective h.symm),
          mem_erase.mpr ⟨(ne9 v).symm, (memS _).mpr bv⟩⟩
      rw [hz] at hv
      exact tail_injective (mem_singleton.mp hv)
  choose f hf using fun t => (partners t).exists
  refine ⟨f, ?_, ?_, fun t => (hf t).2⟩
  · intro t
    obtain ⟨ne,b,h9,ht,hu⟩ := hf t
    exact (partners (f t)).unique (hf _) ⟨ne.symm,b,h9,hu,ht⟩
  · intro t hg
    obtain ⟨a,hat,hau⟩ := sameGroup t (f t) hg
    obtain ⟨ne,b,_,ht,hu⟩ := hf t
    have eq := uniqueLine (tail t) (tail (f t)) (fun h => ne (tail_injective h))
      (med b) (heavy a) ⟨ht,hu⟩ ⟨(inc _ _).mpr hat,(inc _ _).mpr hau⟩
    cases eq

end Weight19Pencil

/- Normalize fixed-point-free involutions that avoid the four prescribed pairs
of labels. Edges in a matching are unoriented. The exhaustive certificate has
60 entries; each entry is checked by ordinary kernel reduction. -/

namespace PencilOrbits

private abbrev Vertex := Fin 8

private def double (i : Vertex) : Vertex := ![2,3,0,1,6,7,4,5] i

private def cycle (i : Vertex) : Vertex := ![2,7,0,4,3,6,5,1] i

private abbrev Edge := Vertex × Vertex

/-- Branch on the partner of the first available vertex. -/
private def matchings : Nat → List Vertex → List (List Edge)
  | _, [] => [[]]
  | 0, _ :: _ => []
  | n+1, a :: tail => tail.flatMap fun b =>
    if a.val/2 ≠ b.val/2 then
      (matchings n (tail.erase b)).map ((a,b) :: ·)
    else []

private theorem complete (f : Vertex → Vertex) (inv : ∀ t, f (f t) = t)
    (apart : ∀ t, (f t).val/2 ≠ t.val/2) (n : Nat) (s : List Vertex)
    (size : s.length ≤ 2*n) (simple : s.Nodup) (closed : ∀ x ∈ s, f x ∈ s) :
    ∃ m ∈ matchings n s, ∀ e ∈ m, f e.1 = e.2 ∧ f e.2 = e.1 := by
  induction n generalizing s with
  | zero =>
    have : s = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst s
    simp [matchings]
  | succ n ih =>
    cases s with
    | nil => simp [matchings]
    | cons a s =>
      let b := f a
      have ba : b ≠ a := fun e => apart a (congrArg (fun t : Vertex => t.val/2) e)
      have bs : b ∈ s := (List.mem_cons.mp (closed a (by simp))).resolve_left ba
      have ns := List.nodup_cons.mp simple
      have closed' : ∀ x ∈ s.erase b, f x ∈ s.erase b := by
        intro x hx
        have xs := List.mem_of_mem_erase hx
        have xb : x ≠ b := (ns.2.mem_erase_iff.mp hx).1
        have xa : x ≠ a := fun e => ns.1 (e ▸ xs)
        have fa : f x ≠ a := fun e => xb ((inv x).symm.trans (congrArg f e))
        have fb : f x ≠ b := fun e => xa ((inv x).symm.trans ((congrArg f e).trans (inv a)))
        exact (List.mem_erase_of_ne fb).2 ((List.mem_cons.mp (closed x (by simp [xs]))).resolve_left fa)
      have len : (s.erase b).length ≤ 2*n := by
        rw [List.length_erase_of_mem bs]
        simp only [List.length_cons] at size
        omega
      obtain ⟨m,hm,works⟩ := ih _ len (ns.2.erase _) closed'
      refine ⟨(a,b)::m,List.mem_flatMap.mpr ⟨b,bs,?_⟩,?_⟩
      · change (a,b)::m ∈ (if a.val/2 ≠ b.val/2 then (matchings n (s.erase b)).map ((a,b) :: ·) else [])
        rw [if_pos (show a.val/2 ≠ b.val/2 from (apart a).symm)]
        exact List.mem_map.mpr ⟨m,hm,rfl⟩
      · intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact ⟨rfl,inv a⟩
        · exact works e he

/-- Eight three-bit digits encode a permutation, from low digit to high.
Bit 24 chooses the cycle representative. -/
private def image (w : Nat) (i : Vertex) : Vertex := Fin.ofNat 8 (w >>> (3*i.val))

private def representative (w : Nat) := if w.testBit 24 then cycle else double

private def maps : List Nat := [
  0x0fac688,0x0dec688,0x0fac4c8,0x0dec4c8,0x0f9ab08,0x0ddab08,0x0f9a948,0x0dda948,
  0x0b1af88,0x095af88,0x0b1adc8,0x095adc8,0x1fac688,0x1dec688,0x1fa5688,0x1de5688,
  0x1fac4c8,0x1dec4c8,0x1fa54c8,0x1de54c8,0x1fac681,0x1dec681,0x1fa5681,0x1de5681,
  0x1fac4c1,0x1dec4c1,0x1fa54c1,0x1de54c1,0x1b3e688,0x197e688,0x1b37688,0x1977688,
  0x1b3e4c8,0x197e4c8,0x1b374c8,0x19774c8,0x1b3e681,0x197e681,0x1b37681,0x1977681,
  0x1b3e4c1,0x197e4c1,0x1b374c1,0x19774c1,0x1f9ab08,0x1ddab08,0x1f93b08,0x1dd3b08,
  0x1f9a948,0x1dda948,0x1f93948,0x1dd3948,0x1f9ab01,0x1ddab01,0x1f93b01,0x1dd3b01,
  0x1f9a941,0x1dda941,0x1f93941,0x1dd3941]

private theorem certified_maps : ∀ w ∈ maps, Function.Injective (image w) ∧
    ∀ x y, (image w x).val / 2 = (image w y).val / 2 ↔ x.val / 2 = y.val / 2 := by decide

private def covers (m : List Edge) (w : Nat) : Prop :=
  ∀ i : Vertex, let x := image w i; let y := image w (representative w i)
    (x,y) ∈ m ∨ (y,x) ∈ m

private instance (m : List Edge) (w : Nat) : Decidable (covers m w) := by unfold covers; infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
private theorem catalogue : ∀ m ∈ matchings 4 (List.finRange 8), ∃ w ∈ maps, covers m w := by decide

/-- Pulling back along the group-preserving permutation gives either two
double edges between group pairs or a cycle of four groups. -/
theorem normalize (f : Fin 8 → Fin 8) (inv : ∀ t, f (f t) = t)
    (apart : ∀ t, (f t).val / 2 ≠ t.val / 2) :
    ∃ τ : Equiv.Perm (Fin 8),
      (∀ x y, (τ x).val / 2 = (τ y).val / 2 ↔ x.val / 2 = y.val / 2) ∧
      ((∀ t, f (τ t) = τ (double t)) ∨ (∀ t, f (τ t) = τ (cycle t))) := by
  obtain ⟨m,hm,real⟩ := complete f inv apart 4 (List.finRange 8) (by decide)
    (List.nodup_finRange 8) (fun _ _ => List.mem_finRange _)
  obtain ⟨w,hw,rep⟩ := catalogue m hm
  obtain ⟨inj,grp⟩ := certified_maps w hw
  let τ : Equiv.Perm (Fin 8) := Equiv.ofBijective (image w) ⟨inj,Finite.injective_iff_surjective.mp inj⟩
  refine ⟨τ,grp,?_⟩
  have eq (i : Vertex) : f (τ i) = τ (representative w i) := by
    rcases rep i with h | h
    · exact (real _ h).1
    · exact (real _ h).2
  by_cases h : w.testBit 24
  · exact Or.inr (by simpa only [representative,if_pos h] using eq)
  · exact Or.inl (by simpa only [representative,if_neg h] using eq)

end PencilOrbits

namespace Weight19Pencil

private def block (t : Fin 8) : Fin 4 := ⟨t.val/2, by omega⟩
private def firstInBlock (a : Fin 4) : Fin 8 := ⟨2*a.val, by omega⟩
private theorem block_first : ∀ a, block (firstInBlock a) = a := by decide

private abbrev HeavyCode := Fin 4 ⊕ Fin 2
private abbrev PointCode := Fin 3 ⊕ ((Fin 4 × Fin 2) ⊕ Fin 8)

private def heavyIndex : HeavyCode → Fin 6
  | .inl a => ⟨a.val, by omega⟩
  | .inr a => ⟨4+a.val, by omega⟩

private def pointIndex : PointCode → Fin 19
  | .inl p => ⟨9*p.val, by omega⟩
  | .inr (.inl (a,s)) => ⟨1+2*a.val+s.val, by omega⟩
  | .inr (.inr t) => tail t

private noncomputable def heavyEquiv : HeavyCode ≃ Fin 6 :=
  Equiv.ofBijective heavyIndex (by decide)
private noncomputable def pointEquiv : PointCode ≃ Fin 19 :=
  Equiv.ofBijective pointIndex (by decide)

private def meets : HeavyCode → PointCode → Bool
  | .inl _, .inl p => decide (p=0)
  | .inr _, .inl p => decide (p=1)
  | .inl a, .inr (.inl (k,_)) => decide (a=k)
  | .inr a, .inr (.inl (_,s)) => decide (a=s)
  | .inl a, .inr (.inr t) => decide (a=block t)
  | .inr _, .inr (.inr _) => false

private theorem encoded_incidence :
    ∀ (a : HeavyCode) (p : PointCode), heavyIndex a ∈ D (pointIndex p) ↔ meets a p = true := by
  decide

/-- Every symmetry of the four pairs of singleton points lifts to a symmetry of
the entire interior chart. The two heavy lines through 9 stay fixed individually. -/
theorem labelTransport (τ : Equiv.Perm (Fin 8))
    (hτ : ∀ x y, (τ x).val/2 = (τ y).val/2 ↔ x.val/2 = y.val/2) :
    ∃ (ρ : Equiv.Perm (Fin 6)) (θ : Equiv.Perm (Fin 19)),
      (∀ a p, a ∈ D p ↔ ρ a ∈ D (θ p)) ∧
      θ 0 = 0 ∧ θ 9 = 9 ∧ θ 18 = 18 ∧ (∀ t, θ (tail t) = tail (τ t)) ∧
      ρ 4 = 4 ∧ ρ 5 = 5 := by
  classical
  let groupMap (a : Fin 4) := block (τ (firstInBlock a))
  have permutesBlocks (x y : Fin 8) : block (τ x) = block (τ y) ↔ block x = block y := by
    simpa only [Fin.ext_iff, block] using hτ x y
  have groupInjective : Function.Injective groupMap := by
    intro a b eq
    have := (permutesBlocks (firstInBlock a) (firstInBlock b)).mp eq
    simpa only [block_first] using this
  let g := Equiv.ofBijective groupMap
    ⟨groupInjective, Finite.injective_iff_surjective.mp groupInjective⟩
  have gBlock (t : Fin 8) : g (block t) = block (τ t) := by
    exact (permutesBlocks (firstInBlock (block t)) t).mpr (block_first _)
  let hmap := Equiv.sumCongr g (Equiv.refl (Fin 2))
  let pmap := Equiv.sumCongr (Equiv.refl (Fin 3))
    (Equiv.sumCongr (Equiv.prodCongr g (Equiv.refl (Fin 2))) τ)
  let ρ := heavyEquiv.symm.trans (hmap.trans heavyEquiv)
  let θ := pointEquiv.symm.trans (pmap.trans pointEquiv)
  have hmap_at (a : HeavyCode) : ρ (heavyIndex a) = heavyIndex (hmap a) := by
    change heavyEquiv (hmap (heavyEquiv.symm (heavyEquiv a))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  have pmap_at (p : PointCode) : θ (pointIndex p) = pointIndex (pmap p) := by
    change pointEquiv (pmap (pointEquiv.symm (pointEquiv p))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  have preserve (a : HeavyCode) (p : PointCode) : meets a p = meets (hmap a) (pmap p) := by
    rcases a with a | a <;> rcases p with p | (⟨k,s⟩ | t) <;>
      simp [hmap,pmap,meets,←gBlock]
  refine ⟨ρ,θ,?_,pmap_at (.inl 0),pmap_at (.inl 1),pmap_at (.inl 2),
    fun t => pmap_at (.inr (.inr t)),hmap_at (.inr 0),hmap_at (.inr 1)⟩
  intro a p
  obtain ⟨i,rfl⟩ := heavyEquiv.surjective a
  obtain ⟨j,rfl⟩ := pointEquiv.surjective p
  change heavyIndex i ∈ D (pointIndex j) ↔ ρ (heavyIndex i) ∈ D (θ (pointIndex j))
  rw [hmap_at,pmap_at,encoded_incidence,encoded_incidence,preserve]

end Weight19Pencil

namespace Weight19Pencil
open Finset

/-- Incidence facts retained after relabeling the marked points. -/
private structure IncidenceChart (M : Model) : Prop where
  rowSize : ∀ l, (univ.filter fun p => M l p = true).card = 11
  colSize : ∀ p, (univ.filter fun l => M l p = true).card = 11
  meets : ∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true
  joins : ∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true
  heavyFive : ∀ a, (univ.filter fun p : Fin 19 => M (heavy a) (inside p) = true).card = 5
  mediumThree : ∀ b, (univ.filter fun p : Fin 19 => M (med b) (inside p) = true).card = 3
  lightOne : ∀ c, (univ.filter fun p : Fin 19 => M (light c) (inside p) = true).card = 1
  heavySpec : ∀ p, (univ.filter fun a => M (heavy a) (inside p) = true) = D p
  marked : ∀ p : Fin 19, M (med 0) (inside p) = decide (p = 0 ∨ p = 9 ∨ p = 18)
  horizon : ∀ q : Fin 92, M (med 0) (.inr q) = decide (36 ≤ q.val ∧ q.val < 44)

private def hasPartners (M : Model) (r : Fin 8 → Fin 8) : Prop :=
  ∀ t, ∃ b, M (med b) (inside 9) = true ∧ M (med b) (inside (tail t)) = true ∧
          M (med b) (inside (tail (r t))) = true

private theorem filterPerm {X : Type} [Fintype X] (e : Equiv.Perm X) (p : X → Bool) :
    (univ.filter fun t => p (e t) = true).card = (univ.filter fun t => p t = true).card := by
  classical
  rw [← Finset.card_map e.toEmbedding]
  congr 1
  ext x
  simp

private theorem uniquePerm {X : Type} (e : Equiv.Perm X) (p : X → Prop)
    (h : ∃! x, p x) : ∃! x, p (e x) := by
  obtain ⟨x,hx,only⟩ := h
  exact ⟨e.symm x,by simpa using hx,fun y hy => e.injective (by simpa using only (e y) hy)⟩

theorem canonicalChart {M : Model} (h : IncidenceChart M) :
    ∃ N : Model, IncidenceChart N ∧ (hasPartners N PencilOrbits.double ∨
        hasPartners N PencilOrbits.cycle) := by
  classical
  obtain ⟨f,inv,diff,partner⟩ := mediumPencil M h.joins h.mediumThree
    (fun c => (h.lightOne c).le) h.heavySpec h.marked
  obtain ⟨τ,grp,forms⟩ := PencilOrbits.normalize f inv diff
  obtain ⟨ρ,θ,hs,fix0,fix9,fix18,tails,_,_⟩ := labelTransport τ grp
  let row := ρ.sumCongr (Equiv.refl (Fin 37 ⊕ Fin 68))
  let pt := θ.sumCongr (Equiv.refl (Fin 92))
  let N : Model := fun l p => M (row l) (pt p)
  have prof (p : Fin 19) (a : Fin 6) : M (heavy a) (inside p) = true ↔ a ∈ D p := by
    rw [← h.heavySpec]; simp
  have norm : IncidenceChart N := by
    constructor
    · intro l
      exact (filterPerm pt (M (row l))).trans (h.rowSize _)
    · intro p
      exact (filterPerm row (fun l => M l (pt p))).trans (h.colSize _)
    · intro l m ne
      exact uniquePerm pt _ (h.meets _ _ (row.injective.ne ne))
    · intro p q ne
      exact uniquePerm row _ (h.joins _ _ (pt.injective.ne ne))
    · intro a
      exact (filterPerm θ (fun p => M (heavy (ρ a)) (inside p))).trans (h.heavyFive _)
    · intro b
      exact (filterPerm θ (fun p => M (med b) (inside p))).trans (h.mediumThree _)
    · intro c
      exact (filterPerm θ (fun p => M (light c) (inside p))).trans (h.lightOne _)
    · intro p
      ext a
      simp only [mem_filter,mem_univ,true_and]
      change M (heavy (ρ a)) (inside (θ p)) = true ↔ a ∈ D p
      exact (prof _ _).trans (hs a p).symm
    · intro p
      change M (med 0) (inside (θ p)) = _
      rw [h.marked]
      congr 1
      have fixed (a : Fin 19) (ha : θ a = a) : θ p = a ↔ p = a := by
        calc θ p = a ↔ θ p = θ a := by rw [ha]
             _ ↔ p = a := θ.injective.eq_iff
      simp only [fixed 0 fix0,fixed 9 fix9,fixed 18 fix18]
    · exact h.horizon
  have get (r : Fin 8 → Fin 8) (eq : ∀ t, f (τ t) = τ (r t)) : hasPartners N r := by
    intro t
    obtain ⟨b,hb,ht,hu⟩ := partner (τ t)
    refine ⟨b, ?_, ?_, ?_⟩
    · change M (med b) (inside (θ 9)) = true
      simpa only [fix9] using hb
    · change M (med b) (inside (θ (tail t))) = true
      simpa only [tails] using ht
    · change M (med b) (inside (θ (tail (r t)))) = true
      simpa only [tails, eq] using hu
  exact ⟨N,norm,forms.imp (get _) (get _)⟩

end Weight19Pencil

namespace Weight19Pencil
open Finset

private abbrev Cell := Fin 10 × Fin 10

/-- The three marked points on the distinguished line, followed by its other eight points. -/
private def horizonPoint (i : Fin 11) : Points :=
  if i.val = 0 then inside 0 else if i.val = 1 then inside 9 else if i.val = 2 then inside 18
  else .inr ⟨33 + i.val, by omega⟩

private abbrev Outside (M : Model) := {p : Points // M (med 0) p ≠ true}
private abbrev Axis (M : Model) (i : Fin 11) := {l : Rows // l ≠ med 0 ∧ M l (horizonPoint i) = true}

/-- Coordinates and labelled pencils after removing the distinguished line. -/
private structure ChartMap (M : Model) where
  place : Outside M ≃ Cell
  value : Fin 11 → Cell → Fin 10
  lineLabel : ∀ i, Axis M i ≃ Fin 10
  first : ∀ x, value 0 x = x.1
  second : ∀ x, value 1 x = x.2
  orth : ∀ i j, i ≠ j → Function.Injective (fun x => (value i x, value j x))
  incident : ∀ i (l : Axis M i) (p : Outside M),
    M l.val p.val = true ↔ value i (place p) = lineLabel i l

/-- The 16 interior points left after deleting the distinguished line. -/
private def mark (i : Fin 16) : Fin 19 := ⟨if i.val < 8 then 1+i.val else 2+i.val, by split <;> omega⟩

private def core (t : Fin 8) : Fin 16 := ⟨t.val,by omega⟩
private def extra (t : Fin 8) : Fin 16 := ⟨8+t.val,by omega⟩
private def group (t : Fin 8) : Fin 4 := ⟨t.val/2,by omega⟩
private def side (t : Fin 8) : Fin 2 := ⟨t.val%2,by omega⟩

theorem mark_off (i : Fin 16) : ¬(mark i = 0 ∨ mark i = 9 ∨ mark i = 18) := by
  revert i; decide

private def markOutside {M : Model} (marked : ∀ p, M (med 0) (inside p) = decide (p=0 ∨ p=9 ∨ p=18))
    (i : Fin 16) : Outside M :=
  ⟨inside (mark i), by rw [marked]; exact fun h => mark_off i (of_decide_eq_true h)⟩

private def markSet (v : Fin 16 → Cell) : Finset Cell := univ.image v

/-- Eight occupied intersections of the four marked rows and two marked columns,
then eight other points paired in the specified vertical pencil. -/
private structure MarkShape (r : Fin 8 → Fin 8) (v : Fin 16 → Cell) : Prop where
  injective : Function.Injective v
  labels : ∃ (row : Fin 4 ↪ Fin 10) (col : Fin 2 ↪ Fin 10),
    (∀ t, v (core t) = (row (group t), col (side t))) ∧
    (∀ t, (v (extra t)).1 = row (group t)) ∧
    (∀ t j, (v (extra t)).2 ≠ col j) ∧
    (∀ t u, (v (extra t)).2 = (v (extra u)).2 ↔ u=t ∨ u=r t)

end Weight19Pencil

/- Coordinates on the affine complement of an order-ten projective line. -/
namespace Weight19Affine

universe u v

private structure Data (R : Type u) (P : Type v) where
  inc : R → P → Prop
  rowCard : ∀ l : R, Nat.card {x : P // inc l x} = 11
  colCard : ∀ x : P, Nat.card {l : R // inc l x} = 11
  join : ∀ x y : P, x ≠ y → ∃! l : R, inc l x ∧ inc l y
  meet : ∀ u v : R, u ≠ v → ∃! x : P, inc u x ∧ inc v x

namespace Data

variable {R : Type u} {P : Type v} (A : Data R P)

private abbrev Horizon (l : R) := {z : P // A.inc l z}
private abbrev Outside (l : R) := {x : P // ¬A.inc l x}
private abbrev Pencil (l : R) (z : A.Horizon l) := {u : R // u ≠ l ∧ A.inc u z.val}

theorem card_horizon (l : R) : Nat.card (A.Horizon l) = 11 := A.rowCard l

theorem card_pencil [Finite R] (l : R) (z : A.Horizon l) : Nat.card (A.Pencil l z) = 10 := by
  classical
  let _ := Fintype.ofFinite R
  let Z := {u : R // A.inc u z.val}
  let ref : Z := ⟨l,z.property⟩
  let drop : A.Pencil l z ≃ {u : Z // u ≠ ref} :=
    { toFun := fun u => ⟨⟨u.val,u.property.2⟩, fun h => u.property.1 (congrArg Subtype.val h)⟩
      invFun := fun u => ⟨u.val.val, fun h => u.property (Subtype.ext h), u.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr drop, Nat.card_eq_fintype_card, Fintype.card_subtype_compl (fun u : Z => u = ref),
    Fintype.card_subtype_eq]
  have size : Fintype.card Z = 11 := by simpa only [Nat.card_eq_fintype_card,Z] using A.colCard z.val
  rw [size]

theorem join_exists (l : R) (z : A.Horizon l) (x : A.Outside l) :
    ∃! u : A.Pencil l z, A.inc u.val x.val := by
  have ne : z.val ≠ x.val := fun h => x.property (h ▸ z.property)
  obtain ⟨u, hu, uniq⟩ := A.join _ _ ne
  have not_l : u ≠ l := fun h => x.property (h ▸ hu.2)
  refine ⟨⟨u,not_l,hu.1⟩,hu.2,?_⟩
  intro w hw
  exact Subtype.ext (uniq w.val ⟨w.property.2,hw⟩)

private noncomputable def joinAt (l : R) (z : A.Horizon l) (x : A.Outside l) : A.Pencil l z :=
  (A.join_exists l z x).choose

theorem joinAt_inc (l : R) (z : A.Horizon l) (x : A.Outside l) :
    A.inc (A.joinAt l z x).val x.val := (A.join_exists l z x).choose_spec.1

theorem joinAt_eq_iff (l : R) (z : A.Horizon l) (x : A.Outside l) (u : A.Pencil l z) :
    A.joinAt l z x = u ↔ A.inc u.val x.val := by
  constructor
  · rintro rfl
    exact A.joinAt_inc l z x
  · intro h
    exact ((A.join_exists l z x).choose_spec.2 u h).symm

theorem meet_exists (l : R) (z w : A.Horizon l) (ne : z ≠ w)
    (u : A.Pencil l z) (v : A.Pencil l w) :
    ∃! x : A.Outside l, A.inc u.val x.val ∧ A.inc v.val x.val := by
  have nuv : u.val ≠ v.val := by
    intro e
    have unique := A.join z.val w.val (fun eq => ne (Subtype.ext eq))
    have hits : A.inc u.val w.val := e ▸ v.property.2
    exact u.property.1 (unique.unique ⟨u.property.2,hits⟩ ⟨z.property,w.property⟩)
  obtain ⟨x,hx,unique⟩ := A.meet u.val v.val nuv
  have exterior : ¬ A.inc l x := by
    intro inside
    have hz := (A.meet u.val l u.property.1).unique ⟨hx.1,inside⟩ ⟨u.property.2,z.property⟩
    have hw := (A.meet v.val l v.property.1).unique ⟨hx.2,inside⟩ ⟨v.property.2,w.property⟩
    exact ne (Subtype.ext (hz.symm.trans hw))
  exact ⟨⟨x,exterior⟩,hx,fun y hy => Subtype.ext (unique y.val hy)⟩

private noncomputable def chart (l : R) (z w : A.Horizon l) (ne : z ≠ w) :
    A.Outside l ≃ A.Pencil l z × A.Pencil l w where
  toFun x := (A.joinAt l z x, A.joinAt l w x)
  invFun uv := (A.meet_exists l z w ne uv.1 uv.2).choose
  left_inv x := ((A.meet_exists l z w ne _ _).choose_spec.2 x
    ⟨A.joinAt_inc l z x,A.joinAt_inc l w x⟩).symm
  right_inv uv := Prod.ext
    ((A.joinAt_eq_iff l z _ uv.1).mpr (A.meet_exists l z w ne uv.1 uv.2).choose_spec.1.1)
    ((A.joinAt_eq_iff l w _ uv.2).mpr (A.meet_exists l z w ne uv.1 uv.2).choose_spec.1.2)

@[simp] theorem chart_apply (l : R) (z w : A.Horizon l) (ne : z ≠ w) (x : A.Outside l) :
    A.chart l z w ne x = (A.joinAt l z x, A.joinAt l w x) := rfl

end Data
end Weight19Affine

namespace Weight19Pencil

private theorem countSubtype {X : Type} [Fintype X] (p : X → Bool) :
    Nat.card {x : X // p x = true} = (Finset.univ.filter fun x => p x = true).card := by
  classical
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_subtype _

private noncomputable def coordinates {M : Model} (h : IncidenceChart M) : ChartMap M := by
  classical
  let A : Weight19Affine.Data Rows Points := ⟨fun l p => M l p = true,
    fun l => (countSubtype _).trans (h.rowSize l),fun p => (countSubtype _).trans (h.colSize p),
    h.joins, h.meets⟩
  let l : Rows := med 0
  have hz (i : Fin 11) : M l (horizonPoint i) = true := by
    dsimp only [horizonPoint]
    split
    · rw [h.marked]; decide
    split
    · rw [h.marked]; decide
    split
    · rw [h.marked]; decide
    · rw [h.horizon]; simp only [decide_eq_true_eq]; omega
  let z (i : Fin 11) : A.Horizon l := ⟨horizonPoint i,hz i⟩
  have iz : Function.Injective z := by
    have v : ∀ i j : Fin 11, horizonPoint i = horizonPoint j → i=j := by decide
    exact fun i j e => v i j (congrArg Subtype.val e)
  let lab (i : Fin 11) : A.Pencil l (z i) ≃ Fin 10 := Fintype.equivFinOfCardEq
    ((Nat.card_eq_fintype_card.symm).trans (A.card_pencil l (z i)))
  let firstChart := A.chart l (z 0) (z 1) (iz.ne (by decide))
  let place : Outside M ≃ Cell := firstChart.trans ((lab 0).prodCongr (lab 1))
  let value (i : Fin 11) (x : Cell) : Fin 10 := lab i (A.joinAt l (z i) (place.symm x))
  have coord (x : Outside M) :
      place x = (lab 0 (A.joinAt l (z 0) x),lab 1 (A.joinAt l (z 1) x)) := by
    change ((lab 0).prodCongr (lab 1)) (firstChart x) = _
    rw [show firstChart x = _ from A.chart_apply ..]
    rfl
  refine ⟨place,value,lab,?_,?_,?_,?_⟩
  · intro x
    exact (congrArg Prod.fst ((coord (place.symm x)).symm.trans (place.apply_symm_apply x)))
  · intro x
    exact (congrArg Prod.snd ((coord (place.symm x)).symm.trans (place.apply_symm_apply x)))
  · intro i j ne x y eq
    apply place.symm.injective
    apply (A.chart l (z i) (z j) (iz.ne ne)).injective
    rw [A.chart_apply,A.chart_apply]
    exact Prod.ext ((lab i).injective (congrArg Prod.fst eq))
      ((lab j).injective (congrArg Prod.snd eq))
  · intro i u x
    change A.inc u.val x.val ↔ lab i (A.joinAt l (z i) (place.symm (place x))) = lab i u
    rw [place.symm_apply_apply, (lab i).injective.eq_iff]
    exact (A.joinAt_eq_iff l (z i) x u).symm

end Weight19Pencil

namespace Weight19Pencil
open Finset

private def offInside (M : Model) (l : Rows) : Finset (Fin 19) :=
  (univ.filter fun p : Fin 19 => M l (inside p) = true).filter
    fun p => p ≠ 0 ∧ p ≠ 9 ∧ p ≠ 18

/-- Lines through the last marked interior point have an even number of
unmarked interior points. Lines through one of the eight marked exterior
points have an odd number. -/
theorem chartParity (M : Model)
    (rowPair : ∀ l m : Rows, l ≠ m → ∃! p, M l p = true ∧ M m p = true)
    (mediumThree : ∀ b, (univ.filter fun p : Fin 19 => M (med b) (inside p) = true).card = 3)
    (lightOne : ∀ c, (univ.filter fun p : Fin 19 => M (light c) (inside p) = true).card = 1)
    (heavySpec : ∀ p, (univ.filter fun a : Fin 6 => M (heavy a) (inside p) = true) = D p)
    (marked : ∀ p : Fin 19, M (med 0) (inside p) = decide (p = 0 ∨ p = 9 ∨ p = 18))
    (markedOut : ∀ q : Fin 92, M (med 0) (.inr q) = decide (36 ≤ q.val ∧ q.val < 44)) :
    (∀ l, l ≠ med 0 → M l (inside 18) = true →
      (offInside M l).card = 0 ∨ (offInside M l).card = 2) ∧
    (∀ l (q : Fin 92), l ≠ med 0 → 36 ≤ q.val → q.val < 44 → M l (.inr q) = true →
      (offInside M l).card = 1 ∨ (offInside M l).card = 3) := by
  classical
  let S (l : Rows) := univ.filter fun p : Fin 19 => M l (inside p) = true
  have avoid (l : Rows) (ne : l ≠ med 0) (z : Points)
      (hz : M l z = true ∧ M (med 0) z = true)
      (p : Fin 19) (markedP : p = 0 ∨ p = 9 ∨ p = 18) (different : z ≠ inside p) :
      M l (inside p) ≠ true := by
    intro hlp
    exact different ((rowPair l (med 0) ne).unique hz
      ⟨hlp, (marked p).trans (decide_eq_true markedP)⟩)
  have meetsMarked : ∀ a : Fin 6, a ∈ D 0 ∨ a ∈ D 9 := by decide
  have sizes (l : Rows) (h0 : M l (inside 0) ≠ true) (h9 : M l (inside 9) ≠ true) :
      (S l).card = 1 ∨ (S l).card = 3 := by
    rcases l with a | (b | c)
    · rcases meetsMarked a with h | h
      · rw [← heavySpec] at h
        exact False.elim (h0 (mem_filter.mp h).2)
      · rw [← heavySpec] at h
        exact False.elim (h9 (mem_filter.mp h).2)
    · exact Or.inr (mediumThree b)
    · exact Or.inl (lightOne c)
  constructor
  · intro l ne h18
    have hz : M l (inside 18) = true ∧ M (med 0) (inside 18) = true :=
      ⟨h18, by simp [marked]⟩
    have h0 := avoid l ne _ hz 0 (by simp) (by decide)
    have h9 := avoid l ne _ hz 9 (by simp) (by decide)
    have eq : offInside M l = (S l).erase 18 := by
      ext p
      simp only [offInside, S, mem_filter, mem_univ, true_and, mem_erase]
      constructor
      · rintro ⟨hp,_,_,hn⟩
        exact ⟨hn,hp⟩
      · rintro ⟨hn,hp⟩
        exact ⟨hp,fun h => h0 (h ▸ hp),fun h => h9 (h ▸ hp),hn⟩
    have mem18 : (18 : Fin 19) ∈ S l := mem_filter.mpr ⟨mem_univ _,h18⟩
    rw [eq,card_erase_of_mem mem18]
    rcases sizes l h0 h9 with h | h <;> simp [h]
  · intro l q ne hlow hhigh hlq
    have hz : M l (.inr q) = true ∧ M (med 0) (.inr q) = true :=
      ⟨hlq, (markedOut q).trans (decide_eq_true ⟨hlow,hhigh⟩)⟩
    have h0 := avoid l ne _ hz 0 (by simp) (by simp)
    have h9 := avoid l ne _ hz 9 (by simp) (by simp)
    have h18 := avoid l ne _ hz 18 (by simp) (by simp)
    have eq : offInside M l = S l := by
      ext p
      simp only [offInside,S,mem_filter,mem_univ,true_and]
      exact ⟨And.left, fun hp => ⟨hp,fun h => h0 (h ▸ hp),
        fun h => h9 (h ▸ hp),fun h => h18 (h ▸ hp)⟩⟩
    rw [eq]
    exact sizes l h0 h9

end Weight19Pencil

namespace Weight19Pencil
open Finset

/-- The possible numbers of marked cells in each fiber of the nine
coordinate functions beyond the two grid coordinates. -/
private def FiberPattern (v : Fin 16 → Cell) (F : Fin 11 → Cell → Fin 10) : Prop :=
  ∀ i : Fin 11, 2 ≤ i.val → ∀ c : Fin 10,
    let k := ((markSet v).filter fun x => F i x = c).card
    if i.val = 2 then k = 0 ∨ k = 2 else k = 1 ∨ k = 3

private theorem injectiveMark : Function.Injective mark := by decide

private theorem coversMark : ∀ p : Fin 19, p ≠ 0 → p ≠ 9 → p ≠ 18 →
    ∃ j : Fin 16, mark j = p := by decide

theorem fiberOfChart {M : Model} (h : IncidenceChart M) (A : ChartMap M) :
    FiberPattern (fun j => A.place (markOutside h.marked j)) A.value := by
  classical
  let v (j : Fin 16) := A.place (markOutside h.marked j)
  have vinj : Function.Injective v := by
    intro j k eq
    exact injectiveMark (Sum.inl.inj (congrArg Subtype.val (A.place.injective eq)))
  obtain ⟨inner,outer⟩ := chartParity M h.meets h.mediumThree h.lightOne h.heavySpec
    h.marked h.horizon
  intro i hi c
  let l : Axis M i := (A.lineLabel i).symm c
  have lc : A.lineLabel i l = c := (A.lineLabel i).apply_symm_apply c
  have inc (j : Fin 16) : M l.val (inside (mark j)) = true ↔ A.value i (v j) = c := by
    simpa only [lc,v,markOutside] using A.incident i l (markOutside h.marked j)
  let T := univ.filter fun j : Fin 16 => M l.val (inside (mark j)) = true
  have off : offInside M l.val = T.image mark := by
    ext p
    simp only [offInside,T,mem_filter,mem_univ,true_and,mem_image]
    constructor
    · rintro ⟨hp,h0,h9,h18⟩
      obtain ⟨j,rfl⟩ := coversMark p h0 h9 h18
      exact ⟨j,hp,rfl⟩
    · rintro ⟨j,hj,rfl⟩
      have := mark_off j
      exact ⟨hj,by tauto⟩
  have cellFiber : (markSet v).filter (fun x => A.value i x = c) = T.image v := by
    ext x
    simp only [markSet,T,mem_filter,mem_univ,true_and,mem_image]
    constructor
    · rintro ⟨⟨j,rfl⟩,hj⟩
      exact ⟨j,(inc j).mpr hj,rfl⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨⟨j,rfl⟩,(inc j).mp hj⟩
  have cards : ((markSet v).filter fun x => A.value i x = c).card = (offInside M l.val).card := by
    rw [cellFiber,off,card_image_of_injective _ vinj,card_image_of_injective _ injectiveMark]
  change if i.val = 2 then ((markSet v).filter _).card = 0 ∨ ((markSet v).filter _).card = 2
    else ((markSet v).filter _).card = 1 ∨ ((markSet v).filter _).card = 3
  rw [cards]
  by_cases equal : i.val = 2
  · rw [if_pos equal]
    have hp : horizonPoint i = inside 18 := by simp [horizonPoint,equal]
    exact inner l.val l.property.1 (hp ▸ l.property.2)
  · rw [if_neg equal]
    let q : Fin 92 := ⟨33+i.val,by omega⟩
    have hp : horizonPoint i = .inr q := by
      simp [horizonPoint,show i.val ≠ 0 by omega,show i.val ≠ 1 by omega,equal,q]
    exact outer l.val q l.property.1 (by dsimp [q]; omega) (by dsimp [q]; omega)
      (hp ▸ l.property.2)

end Weight19Pencil

/- The sixteen marked affine cells inherit their row and column pattern from
the six heavy lines and the four medium lines through the pencil center. -/

namespace Weight19Pencil
open Finset

private def firstHeavy (i : Fin 4) : Fin 6 := ⟨i.val, by omega⟩
private def lastHeavy (i : Fin 2) : Fin 6 := ⟨4+i.val, by omega⟩

private theorem firstAtOrigin : ∀ i, firstHeavy i ∈ D 0 := by decide
private theorem lastAtCenter : ∀ i, lastHeavy i ∈ D 9 := by decide
private theorem coreFirst : ∀ t, firstHeavy (group t) ∈ D (mark (core t)) := by decide
private theorem coreLast : ∀ t, lastHeavy (side t) ∈ D (mark (core t)) := by decide
private theorem extraFirst : ∀ t, firstHeavy (group t) ∈ D (mark (extra t)) := by decide
private theorem extraLast : ∀ t j, lastHeavy j ∉ D (mark (extra t)) := by decide
private theorem extraMark : ∀ t, mark (extra t) = tail t := by decide
private theorem tailInj : Function.Injective tail := by decide
private theorem tailNeCenter : ∀ t, tail t ≠ 9 := by decide
private theorem markInj : Function.Injective mark := by decide
private theorem firstInj : Function.Injective firstHeavy := by decide
private theorem lastInj : Function.Injective lastHeavy := by decide

theorem shapeOfPencil {M : Model} (h : IncidenceChart M) (A : ChartMap M) (r : Fin 8 → Fin 8)
    (sep : ∀ t, r t ≠ t) (hp : hasPartners M r) :
    MarkShape r (fun i => A.place (markOutside h.marked i)) := by
  let v (i : Fin 16) := A.place (markOutside h.marked i)
  have inc (a : Fin 6) (p : Fin 19) : M (heavy a) (inside p) = true ↔ a ∈ D p := by
    rw [←h.heavySpec]
    simp
  let rl (i : Fin 4) : Axis M 0 :=
    ⟨heavy (firstHeavy i),by exact Sum.inl_ne_inr, (inc _ 0).mpr (firstAtOrigin i)⟩
  let cl (j : Fin 2) : Axis M 1 :=
    ⟨heavy (lastHeavy j),by exact Sum.inl_ne_inr, (inc _ 9).mpr (lastAtCenter j)⟩
  let row : Fin 4 ↪ Fin 10 := ⟨fun i => A.lineLabel 0 (rl i), by
    intro i j e
    exact firstInj (Sum.inl.inj (congrArg Subtype.val ((A.lineLabel 0).injective e)))⟩
  let col : Fin 2 ↪ Fin 10 := ⟨fun i => A.lineLabel 1 (cl i), by
    intro i j e
    exact lastInj (Sum.inl.inj (congrArg Subtype.val ((A.lineLabel 1).injective e)))⟩
  have atRow (i : Fin 16) (a : Fin 4) : (v i).1 = row a ↔ firstHeavy a ∈ D (mark i) := by
    rw [← A.first]
    exact (A.incident 0 (rl a) (markOutside h.marked i)).symm.trans (inc _ _)
  have atCol (i : Fin 16) (j : Fin 2) : (v i).2 = col j ↔ lastHeavy j ∈ D (mark i) := by
    rw [← A.second]
    exact (A.incident 1 (cl j) (markOutside h.marked i)).symm.trans (inc _ _)
  constructor
  · intro i j e
    exact markInj (Sum.inl.inj (congrArg Subtype.val (A.place.injective e)))
  · refine ⟨row,col,fun t => Prod.ext ((atRow _ _).mpr (coreFirst t)) ((atCol _ _).mpr (coreLast t)),
      fun t => (atRow _ _).mpr (extraFirst t),fun t j e => extraLast t j ((atCol _ _).mp e),?_⟩
    intro t u
    obtain ⟨b,b9,bt,br⟩ := hp t
    have bne : med b ≠ med 0 := by
      intro e
      apply (markOutside h.marked (extra t)).property
      change M (med 0) (inside (mark (extra t))) = true
      simpa only [←e,extraMark] using bt
    let pencil : Axis M 1 := ⟨med b,bne,b9⟩
    have hit (z : Fin 8) :
        M (med b) (inside (tail z)) = true ↔ (v (extra z)).2 = A.lineLabel 1 pencil := by
      have e := A.incident 1 pencil (markOutside h.marked (extra z))
      change M (med b) (inside (mark (extra z))) = true ↔ A.value 1 (v (extra z)) = _ at e
      simpa only [extraMark,A.second] using e
    let B := univ.filter fun p : Fin 19 => M (med b) (inside p) = true
    let tri : Finset (Fin 19) := {9, tail t, tail (r t)}
    have off : tail t ≠ tail (r t) := tailInj.ne (sep t).symm
    have card : tri.card = 3 := by
      simp [tri,off,(tailNeCenter t).symm,(tailNeCenter (r t)).symm]
    have eq : tri = B := by
      apply eq_of_subset_of_card_le _ ((h.mediumThree b).trans card.symm).le
      intro p ph
      simp only [tri,mem_insert,mem_singleton] at ph
      exact mem_filter.mpr ⟨mem_univ _,ph.elim (fun e => e ▸ b9)
        (fun e => e.elim (fun e => e ▸ bt) (fun e => e ▸ br))⟩
    constructor
    · intro e
      have hu : tail u ∈ B := mem_filter.mpr ⟨mem_univ _,(hit u).mpr (e.symm.trans ((hit t).mp bt))⟩
      rw [←eq] at hu
      simp only [tri,mem_insert,mem_singleton] at hu
      exact (hu.resolve_left (tailNeCenter u)).imp (fun e => tailInj e) (fun e => tailInj e)
    · rintro (rfl | rfl)
      · rfl
      · exact ((hit t).mp bt).trans ((hit (r t)).mp br).symm

end Weight19Pencil

/- Fix the row and column labels of all sixteen marked affine points, up to
one permutation of each coordinate. -/

namespace Weight19Pencil

private def edgeNumber (r : Fin 8 → Fin 8) (t : Fin 8) : Fin 4 :=
  if r 1 = 3 then ![0,1,0,1,2,3,2,3] t else ![0,3,0,1,1,2,2,3] t

private def edgeStart (r : Fin 8 → Fin 8) (k : Fin 4) : Fin 8 :=
  if r 1 = 3 then ![0,1,4,5] k else ![0,3,5,1] k

private def standardRow (i : Fin 4) : Fin 10 := ⟨i.val,by omega⟩

private def standardCol : Fin 2 ⊕ Fin 4 → Fin 10
  | .inl j => ⟨j.val,by omega⟩
  | .inr k => ⟨2+k.val,by omega⟩

/-- The first eight marked points occupy the 4-by-2 rectangle; the last eight
use columns 2 through 5 in edge order 02,13,46,57 for the double pencil or
02,34,56,17 for the cycle pencil. -/
private def standardMark (r : Fin 8 → Fin 8) (i : Fin 16) : Cell :=
  let t := Fin.ofNat 8 i.val
  (standardRow (group t), if i.val < 8 then standardCol (.inl (side t))
    else standardCol (.inr (edgeNumber r t)))

/-- The literal sixteen-cell set in a normalized chart. -/
private def standardSet (r : Fin 8 → Fin 8) : Finset Cell := markSet (standardMark r)

private theorem fullIndex : ∀ i : Fin 16, (∃ t, i = core t) ∨ (∃ t, i = extra t) := by decide

private theorem tables (r : Fin 8 → Fin 8) (hr : r = PencilOrbits.double ∨ r = PencilOrbits.cycle) :
    (∀ t, standardMark r (core t) = (standardRow (group t), standardCol (.inl (side t)))) ∧
    (∀ t, standardMark r (extra t) = (standardRow (group t), standardCol (.inr (edgeNumber r t)))) ∧
    (∀ t, t = edgeStart r (edgeNumber r t) ∨ t = r (edgeStart r (edgeNumber r t))) ∧
    (∀ i j, edgeStart r j = edgeStart r i ∨ edgeStart r j = r (edgeStart r i) → i = j) := by
  rcases hr with rfl | rfl <;> decide

theorem normalizeMarkCells (r : Fin 8 → Fin 8) (hr : r = PencilOrbits.double ∨ r = PencilOrbits.cycle)
    (v : Fin 16 → Cell) (h : MarkShape r v) :
    ∃ R C : Equiv.Perm (Fin 10), ∀ i, (R.prodCongr C) (standardMark r i) = v i := by
  obtain ⟨row,col,hcore,hrow,hside,hpair⟩ := h.labels
  obtain ⟨coreTable,extraTable,partner,distinct⟩ := tables r hr
  obtain ⟨R,hR⟩ := Equiv.Perm.exists_extending_pair standardRow row (by decide) row.injective
  let chartCol : Fin 2 ⊕ Fin 4 → Fin 10 :=
    Sum.elim col (fun k => (v (extra (edgeStart r k))).2)
  have inj : Function.Injective chartCol := by
    rintro (i | i) (j | j) e
    · exact congrArg Sum.inl (col.injective e)
    · exact False.elim (hside (edgeStart r j) i e.symm)
    · exact False.elim (hside (edgeStart r i) j e)
    · exact congrArg Sum.inr (distinct i j ((hpair _ _).mp e))
  obtain ⟨C,hC⟩ := Equiv.Perm.exists_extending_pair standardCol chartCol (by decide) inj
  refine ⟨R,C,?_⟩
  intro i
  rcases fullIndex i with ⟨t,rfl⟩ | ⟨t,rfl⟩
  · rw [coreTable, hcore]
    exact Prod.ext (hR _) (hC _)
  · rw [extraTable]
    apply Prod.ext
    · exact (hR _).trans (hrow t).symm
    · exact (hC _).trans ((hpair _ t).mpr (partner t))

theorem normalizeMarkSet (r : Fin 8 → Fin 8) (hr : r = PencilOrbits.double ∨ r = PencilOrbits.cycle)
    (v : Fin 16 → Cell) (h : MarkShape r v) :
    ∃ R C : Equiv.Perm (Fin 10), (standardSet r).map (R.prodCongr C).toEmbedding = markSet v := by
  obtain ⟨R,C,transport⟩ := normalizeMarkCells r hr v h
  refine ⟨R,C,?_⟩
  ext x
  simp only [standardSet,markSet,Finset.mem_map,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨i,(transport i).symm⟩
  · rintro ⟨i,rfl⟩
    exact ⟨standardMark r i,⟨i,rfl⟩,transport i⟩

end Weight19Pencil

namespace Weight19Pencil
open Finset

/-- Nine mutually orthogonal Latin squares of order ten, with the intersection
numbers of their symbol classes on sixteen specified cells. -/
private def latinSearch (w : Fin 16 → Cell) : Prop :=
  ∃ F : Fin 9 → Cell → Fin 10,
    (∀ i, Function.Injective fun x : Cell => (x.1,F i x)) ∧
    (∀ i, Function.Injective fun x : Cell => (x.2,F i x)) ∧
    (∀ i j, i ≠ j → Function.Injective fun x : Cell => (F i x,F j x)) ∧
    (∀ i c, let k := ((markSet w).filter fun x => F i x = c).card
            if i.val=0 then k=0 ∨ k=2 else k=1 ∨ k=3)

private theorem countTransport (v w : Fin 16 → Cell) (e : Equiv.Perm Cell)
    (hw : ∀ i, e (w i) = v i) (L : Cell → Fin 10) (c : Fin 10) :
    ((markSet w).filter fun x => L (e x) = c).card =
    ((markSet v).filter fun x => L x = c).card := by
  classical
  have mapped : (markSet w).map e.toEmbedding = markSet v := by
    simp only [markSet,map_eq_image,image_image]
    congr 1
    funext i
    exact hw i
  rw [← mapped, filter_map, card_map]
  rfl

theorem search_from_positions {M : Model} (h : IncidenceChart M) (A : ChartMap M)
    (w : Fin 16 → Cell) (r c : Equiv.Perm (Fin 10))
    (positions : ∀ i, (r.prodCongr c) (w i) = A.place (markOutside h.marked i)) :
    latinSearch w := by
  let e := r.prodCongr c
  let j (i : Fin 9) : Fin 11 := ⟨2+i.val,by omega⟩
  let F (i : Fin 9) (x : Cell) := A.value (j i) (e x)
  have sep (k : Fin 11) (hk : k.val < 2) (i : Fin 9) : k ≠ j i := by
    intro eq
    have v := congrArg Fin.val eq
    dsimp [j] at v
    omega
  refine ⟨F,?_,?_,?_,?_⟩
  · intro i x y eq
    apply e.injective
    apply A.orth 0 (j i) (sep 0 (by decide) i)
    apply Prod.ext
    · change A.value 0 (e x) = A.value 0 (e y)
      rw [A.first,A.first]
      have ex := congrArg (fun a : Fin 10 × Fin 10 => a.1) eq
      change x.1 = y.1 at ex
      exact congrArg r ex
    · change F i x = F i y
      exact congrArg (fun u : Fin 10 × Fin 10 => u.2) eq
  · intro i x y eq
    apply e.injective
    apply A.orth 1 (j i) (sep 1 (by decide) i)
    apply Prod.ext
    · change A.value 1 (e x) = A.value 1 (e y)
      rw [A.second,A.second]
      have ex := congrArg (fun a : Fin 10 × Fin 10 => a.1) eq
      change x.2 = y.2 at ex
      exact congrArg c ex
    · change F i x = F i y
      exact congrArg (fun u : Fin 10 × Fin 10 => u.2) eq
  · intro i k ne
    have nj : j i ≠ j k := by
      intro eq
      apply ne
      apply Fin.ext
      have v := congrArg Fin.val eq
      dsimp [j] at v
      omega
    exact (A.orth (j i) (j k) nj).comp e.injective
  · intro i sym
    have enough : 2 ≤ (j i).val := by dsimp [j]; omega
    have info := fiberOfChart h A (j i) enough sym
    have ct := countTransport _ w e positions (A.value (j i)) sym
    dsimp only [F]
    rw [ct]
    by_cases pos : i.val=0 <;> simpa [j,pos] using info

end Weight19Pencil

namespace Weight19Pencil

theorem normalized_search {M : Model} (chart : IncidenceChart M) :
    latinSearch (standardMark PencilOrbits.double) ∨ latinSearch (standardMark PencilOrbits.cycle) := by
  classical
  obtain ⟨N,h,forms⟩ := canonicalChart chart
  let A := coordinates h
  have search (r : Fin 8 → Fin 8) (rep : r=PencilOrbits.double ∨ r=PencilOrbits.cycle)
      (pairs : hasPartners N r) : latinSearch (standardMark r) := by
    have sep : ∀ t, r t ≠ t := by rcases rep with rfl | rfl <;> decide
    have shape := shapeOfPencil h A r sep pairs
    obtain ⟨row,col,hw⟩ := normalizeMarkCells r rep _ shape
    exact search_from_positions h A _ row col hw
  exact forms.imp (search _ (Or.inl rfl)) (search _ (Or.inr rfl))

end Weight19Pencil

open Weight19Pencil

/-- Exclude the sixteen cells with two doubled edges. -/
def H1 : Prop :=
  let marks := ({(0,0), (0,1), (1,0), (1,1), (2,0), (2,1), (3,0), (3,1), (0,2), (0,3), (1,2), (1,3), (2,4), (2,5), (3,4), (3,5)} : Finset (Fin 10 × Fin 10))
  ¬ ∃ F : Fin 9 → (Fin 10 × Fin 10) → Fin 10,
    (∀ i, Function.Injective fun x : Fin 10 × Fin 10 => (x.1,F i x)) ∧
    (∀ i, Function.Injective fun x : Fin 10 × Fin 10 => (x.2,F i x)) ∧
    (∀ i j, i ≠ j → Function.Injective fun x : Fin 10 × Fin 10 => (F i x,F j x)) ∧
    (∀ i c, let k := (marks.filter fun x => F i x = c).card
            if i.val=0 then k=0 ∨ k=2 else k=1 ∨ k=3)

/-- Exclude the sixteen cells with a four-cycle. -/
def H2 : Prop :=
  let marks := ({(0,0), (0,1), (1,0), (1,1), (2,0), (2,1), (3,0), (3,1), (0,2), (0,5), (1,2), (1,3), (2,3), (2,4), (3,4), (3,5)} : Finset (Fin 10 × Fin 10))
  ¬ ∃ F : Fin 9 → (Fin 10 × Fin 10) → Fin 10,
    (∀ i, Function.Injective fun x : Fin 10 × Fin 10 => (x.1,F i x)) ∧
    (∀ i, Function.Injective fun x : Fin 10 × Fin 10 => (x.2,F i x)) ∧
    (∀ i j, i ≠ j → Function.Injective fun x : Fin 10 × Fin 10 => (F i x,F j x)) ∧
    (∀ i c, let k := (marks.filter fun x => F i x = c).card
            if i.val=0 then k=0 ∨ k=2 else k=1 ∨ k=3)

theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hDouble hCycle
  rintro ⟨M,rows,cols,meets,joins,five,three,one,_,_,heavySpec,_,_,marked,horizon⟩
  have chart : IncidenceChart M :=
    ⟨rows,cols,meets,joins,five,three,one,heavySpec,marked,horizon⟩
  rcases normalized_search chart with hd | hc
  · have eq : markSet (standardMark PencilOrbits.double) = ({(0,0), (0,1), (1,0), (1,1), (2,0), (2,1), (3,0), (3,1), (0,2), (0,3), (1,2), (1,3), (2,4), (2,5), (3,4), (3,5)} : Finset (Fin 10 × Fin 10)) := by decide
    apply hDouble
    simpa only [latinSearch, eq] using hd
  · have eq : markSet (standardMark PencilOrbits.cycle) = ({(0,0), (0,1), (1,0), (1,1), (2,0), (2,1), (3,0), (3,1), (0,2), (0,5), (1,2), (1,3), (2,3), (2,4), (3,4), (3,5)} : Finset (Fin 10 × Fin 10)) := by decide
    apply hCycle
    simpa only [latinSearch, eq] using hc

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
