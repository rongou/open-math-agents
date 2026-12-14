import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib
import Mathlib.Data.List.Sort
import Mathlib.Tactic.IntervalCases

/-!
# Eleven-colorings of sparse or intersecting triple systems

Color uncovered pairs by the sum of their vertex labels modulo eleven.
The finite certificates below cover all packing orbits through six triples
and all pairwise-intersecting orbits. Each valid extension is transported
along an explicitly verified permutation of the eleven vertices.
-/


/- EnumCodes -/
section

/-! Public point and triangle codes for the eleven-point rank-three coloring certificate. -/
namespace E19Enum

abbrev Triple := Nat × Nat × Nat
abbrev State := List Nat

/-- Triple codes are zero based, in ascending lexicographic order of their three points. -/
def triples : List Triple := (List.range 11).flatMap fun a =>
  (List.range 11).flatMap fun b =>
    if a < b then ((List.range 11).filter fun c => b < c).map fun c => (a,b,c) else []

def decode (i : Nat) : Triple := triples[i]?.getD (0,0,0)

def tripleArray : Array Triple := triples.toArray

def fastDecode (i : Nat) : Triple := tripleArray[i]?.getD (0,0,0)

theorem fastDecode_eq (i : Nat) : fastDecode i = decode i := by
  simp [fastDecode, tripleArray, decode]

private def chooseTwo (n : Nat) : Nat := n*(n-1)/2
private def chooseThree (n : Nat) : Nat := n*(n-1)*(n-2)/6

def sortedId (a b c : Nat) : Nat :=
  165 - chooseThree (11-a) + (chooseTwo (10-a) - chooseTwo (11-b)) + (c-b-1)

def idOf (a b c : Nat) : Nat :=
  let lo := min a (min b c)
  let hi := max a (max b c)
  sortedId lo (a+b+c-lo-hi) hi

def label (p : List Nat) (i : Nat) : Nat := p[i]?.getD 11

def imageId (p : List Nat) (i : Nat) : Nat :=
  let (a,b,c) := fastDecode i
  idOf (label p a) (label p b) (label p c)

def permutationOK (p : List Nat) : Bool :=
  p.length == 11 && (List.range 11).all p.contains

def pairId (a b : Nat) : Nat :=
  let lo := min a b
  let hi := max a b
  55 - chooseTwo (11-lo) + (hi-lo-1)

def pairMask (i : Nat) : Nat :=
  let (a,b,c) := fastDecode i
  (1 <<< pairId a b) ||| (1 <<< pairId a c) ||| (1 <<< pairId b c)

def occupied (s : State) : Nat := s.foldl (fun m t => m ||| pairMask t) 0

def allowed (s : State) (i : Nat) : Bool := i < 165 && (occupied s &&& pairMask i == 0)

def orderedImage (p : List Nat) (s : State) : State :=
  (s.map (imageId p)).mergeSort

set_option maxRecDepth 100000 in
theorem all_codes_roundtrip : (List.range 165).all (fun i =>
    let (a,b,c) := fastDecode i
    a < b && b < c && c < 11 && idOf a b c == i) = true := by decide

set_option maxRecDepth 100000 in
theorem triple_count : triples.length = 165 := by decide

end E19Enum
end

/- CyclicPalette -/
section

namespace EFL11.Cyclic

abbrev Point := Fin 11
abbrev Block := Finset Point

/-- Two points with a given sum share a color in the cyclic coloring of the complete graph. -/
def pairColor (label : Point → Point) (e : Block) : Point := ∑ v ∈ e, label v

private theorem partner {P : Block} (hp : P.card = 2) {v : Point} (hv : v ∈ P) :
    ∃ w, v ≠ w ∧ P = {v,w} := by
  obtain ⟨a,b,hab,habP⟩ := Finset.card_eq_two.mp hp
  subst P
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl
  · exact ⟨b,hab,rfl⟩
  · exact ⟨a,hab.symm,Finset.pair_comm _ _⟩

theorem pairColor_at {P : Block} (lab : Point → Point) {v w : Point}
    (hvw : v ≠ w) (hp : P = {v,w}) :
    pairColor lab P = lab v + lab w := by
  simp [pairColor, hp, hvw]

theorem pairs_proper (lab : Point → Point) (hinj : Function.Injective lab)
    {P Q : Block} (hp : P.card = 2) (hq : Q.card = 2) (hne : P ≠ Q)
    (meet : (P ∩ Q).Nonempty) : pairColor lab P ≠ pairColor lab Q := by
  obtain ⟨v,hv⟩ := meet
  obtain ⟨a,hva,pa⟩ := partner hp (Finset.mem_inter.mp hv).1
  obtain ⟨b,hvb,qb⟩ := partner hq (Finset.mem_inter.mp hv).2
  rw [pairColor_at lab hva pa, pairColor_at lab hvb qb]
  intro heq
  have : a=b := hinj (add_left_cancel heq)
  exact hne (pa.trans (by simpa [this] using qb.symm))

/-- At every vertex of a large block, the partner of its proposed color is the
vertex itself or lies with it in another occupied large block. -/
def available (L : Finset Block) (lab : Point → Point) (e : Block) (c : Point) : Prop :=
  ∀ v ∈ e, ∀ w : Point, lab v + lab w = c →
    v = w ∨ ∃ K ∈ L, 3 ≤ K.card ∧ v ∈ K ∧ w ∈ K

theorem available_avoids_pairs (L : Finset Block)
    (linear : ∀ P ∈ L, ∀ Q ∈ L, P ≠ Q → (P ∩ Q).card ≤ 1)
    (lab : Point → Point) {T P : Block} {c : Point} (hpL : P ∈ L) (hp : P.card = 2)
    (hA : available L lab T c) (meet : (T ∩ P).Nonempty) :
    c ≠ pairColor lab P := by
  obtain ⟨v,hv⟩ := meet
  obtain ⟨w,hvw,he⟩ := partner hp (Finset.mem_inter.mp hv).2
  intro eqc
  have sumc := (pairColor_at lab hvw he).symm.trans eqc.symm
  rcases hA v (Finset.mem_inter.mp hv).1 w sumc with bad | ⟨K,hKL,hK,hvK,hwK⟩
  · exact hvw bad
  · have hne : P ≠ K := fun h => by subst K; omega
    have upper := linear P hpL K hKL hne
    have sub : P ⊆ K := by
      intro x hx
      rw [he] at hx
      rcases Finset.mem_insert.mp hx with h | h
      · simpa only [h] using hvK
      · simpa only [Finset.mem_singleton.mp h] using hwK
    rw [Finset.inter_eq_left.mpr sub] at upper
    omega

/-- List-color only the large blocks. Every remaining two-block keeps its
cyclic pair color. The matching constraints at shared vertices prove the
combined coloring directly. -/
theorem extend (L : Finset Block)
    (low : ∀ E ∈ L, 2 ≤ E.card)
    (linear : ∀ P ∈ L, ∀ Q ∈ L, P ≠ Q → (P ∩ Q).card ≤ 1)
    (lab : Point → Point) (hinj : Function.Injective lab)
    (f : Block → Point)
    (uses : ∀ E ∈ L, 3 ≤ E.card → available L lab E (f E))
    (proper : ∀ E ∈ L, ∀ F ∈ L, 3 ≤ E.card → 3 ≤ F.card → E ≠ F →
      (E ∩ F).Nonempty → f E ≠ f F) :
    ∃ c : L → Point, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  refine ⟨fun E => if 3 ≤ E.val.card then f E.val else pairColor lab E.val, ?_⟩
  intro A B hAB meet
  have ne : A.val ≠ B.val := fun h => hAB (Subtype.ext h)
  have ha := low A.val A.property
  have hb := low B.val B.property
  by_cases tA : 3 ≤ A.val.card <;> by_cases tB : 3 ≤ B.val.card
  · simpa [tA,tB] using proper _ A.property _ B.property tA tB ne meet
  · simpa [tA,tB] using available_avoids_pairs L linear lab B.property (by omega)
      (uses _ A.property tA) meet
  · have rev : (B.val ∩ A.val).Nonempty := by simpa [Finset.inter_comm] using meet
    simpa [tA,tB] using (available_avoids_pairs L linear lab A.property (by omega)
      (uses _ B.property tB) rev).symm
  · simpa [tA,tB] using pairs_proper lab hinj (by omega) (by omega) ne meet

end EFL11.Cyclic
end

/- PaletteTransport -/
section

namespace EFL11.Cyclic

def triples (L : Finset Block) : Finset Block := L.filter (fun E => 3 ≤ E.card)

def hasPalette (P : Finset Block) : Prop :=
  ∃ lab : Point → Point, Function.Injective lab ∧ ∃ g : Block → Point,
    (∀ E ∈ P, available P lab E (g E)) ∧
    ∀ E ∈ P, ∀ F ∈ P, E ≠ F → (E ∩ F).Nonempty → g E ≠ g F

def packing (P : Finset Block) : Prop :=
  (∀ E ∈ P, E.card = 3) ∧ ∀ E ∈ P, ∀ F ∈ P, E ≠ F → (E ∩ F).card ≤ 1

theorem extracted_packing (L : Finset Block)
    (linear : ∀ P ∈ L, ∀ Q ∈ L, P ≠ Q → (P ∩ Q).card ≤ 1)
    (rank : ∀ E ∈ L, E.card ≤ 3) : packing (triples L) := by
  constructor
  · intro E hE
    rcases Finset.mem_filter.mp hE with ⟨h,h'⟩
    exact le_antisymm (rank E h) h'
  · intro E hE F hF ne
    exact linear _ (Finset.mem_filter.mp hE).1 _ (Finset.mem_filter.mp hF).1 ne

theorem palette_completes (L : Finset Block)
    (low : ∀ E ∈ L, 2 ≤ E.card)
    (linear : ∀ P ∈ L, ∀ Q ∈ L, P ≠ Q → (P ∩ Q).card ≤ 1)
    (hp : hasPalette (triples L)) :
    ∃ c : L → Point, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  obtain ⟨lab,hinj,g,uses,proper⟩ := hp
  apply extend L low linear lab hinj g
  · intro E hE ht v hv w hw
    rcases uses E (Finset.mem_filter.mpr ⟨hE,ht⟩) v hv w hw with eq | ⟨K,hK,hc,hvK,hwK⟩
    · exact Or.inl eq
    · exact Or.inr ⟨K,(Finset.mem_filter.mp hK).1,hc,hvK,hwK⟩
  · intro E hE F hF htE htF ne meet
    exact proper E (Finset.mem_filter.mpr ⟨hE,htE⟩)
      F (Finset.mem_filter.mpr ⟨hF,htF⟩) ne meet

def rename (p : Point ≃ Point) (E : Block) : Block := E.map p.toEmbedding

def relabel (p : Point ≃ Point) (P : Finset Block) : Finset Block := P.image (rename p)

theorem mem_rename (p : Point ≃ Point) (E : Block) (v : Point) :
    p v ∈ rename p E ↔ v ∈ E := by simp [rename]

theorem rename_injective (p : Point ≃ Point) : Function.Injective (rename p) := by
  intro E F eqn
  ext v
  rw [← mem_rename p E v, eqn, mem_rename]

theorem card_rename (p : Point ≃ Point) (E : Block) : (rename p E).card = E.card := by
  simp [rename]

theorem mapped_mem (p : Point ≃ Point) {E : Block} {P : Finset Block} (h : E ∈ P) :
    rename p E ∈ relabel p P := Finset.mem_image.mpr ⟨E,h,rfl⟩

theorem palette_pullback (p : Point ≃ Point) (P : Finset Block)
    (h : hasPalette (relabel p P)) : hasPalette P := by
  obtain ⟨lab,hinj,g,uses,proper⟩ := h
  refine ⟨lab ∘ p,hinj.comp p.injective,g ∘ rename p,?_,?_⟩
  · intro E hE v hv w eqc
    have hU := uses _ (mapped_mem p hE)
    rcases hU (p v) ((mem_rename p E v).2 hv) (p w) eqc with hEq | ⟨K,hK,hc,hvK,hwK⟩
    · exact Or.inl (p.injective hEq)
    · obtain ⟨K0,h0,rfl⟩ := Finset.mem_image.mp hK
      exact Or.inr ⟨K0,h0,(card_rename p K0) ▸ hc,(mem_rename p K0 v).1 hvK,
        (mem_rename p K0 w).1 hwK⟩
  · intro E hE F hF ne meet
    apply proper _ (mapped_mem p hE) _ (mapped_mem p hF) (fun he => ne (rename_injective p he))
    obtain ⟨v,hv⟩ := meet
    exact ⟨p v,Finset.mem_inter.mpr
      ⟨(mem_rename p E v).2 (Finset.mem_inter.mp hv).1,
       (mem_rename p F v).2 (Finset.mem_inter.mp hv).2⟩⟩

end EFL11.Cyclic
end

/- PaletteReflect -/
section

namespace EFL11.PaletteCheck
open EFL11.Cyclic

abbrev Entry := Block × Point

def pointOf (n : Nat) : Point := ⟨n % 11, Nat.mod_lt _ (by decide)⟩

def lab (labels : List Nat) (v : Point) : Point := pointOf (labels[v.val]?.getD 0)

def unlab (labels : List Nat) (v : Point) : Point := pointOf (labels.idxOf v.val)

def entries (blockOf : Nat → Block) : List Nat → List Nat → List Entry
  | [], _ => []
  | i :: is, cs => (blockOf i, pointOf (cs.headD 0)) :: entries blockOf is cs.tail

def system (blockOf : Nat → Block) (state : List Nat) : Finset Block :=
  (state.map blockOf).toFinset

theorem entry_blocks (blockOf : Nat → Block) (state colors : List Nat) :
    (entries blockOf state colors).map Prod.fst = state.map blockOf := by
  induction state generalizing colors with
  | nil => rfl
  | cons i rest ih => simp [entries, ih]

def partners (rows : List Entry) (labels : List Nat) (p : Entry) : Bool :=
  decide (∀ v : Point, v ∈ p.1 →
    let w := unlab labels (p.2 - lab labels v)
    v = w ∨ (rows.any fun q => decide (v ∈ q.1 ∧ w ∈ q.1)) = true)

def compatible (p q : Entry) : Bool :=
  decide (p.2 ≠ q.2 ∨ p.1 = q.1 ∨ ¬ (p.1 ∩ q.1).Nonempty)

def checkEntries (rows : List Entry) (labels : List Nat) : Bool :=
  decide (∀ v : Point, unlab labels (lab labels v) = v) &&
    (rows.all fun p => decide (p.1.card = 3)) &&
    (rows.all fun p => partners rows labels p) &&
    (rows.all fun p => rows.all (compatible p))

def codePalette (blockOf : Nat → Block) (state labels colors : List Nat) : Bool :=
  decide (state.length = colors.length ∧ labels.length = 11) &&
    checkEntries (entries blockOf state colors) labels

theorem codePalette_sound (blockOf : Nat → Block) (state labels colors : List Nat)
    (hc : codePalette blockOf state labels colors = true) :
    hasPalette (system blockOf state) := by
  let rows := entries blockOf state colors
  simp only [codePalette, Bool.and_eq_true] at hc
  have check : checkEntries rows labels = true := hc.2
  simp only [checkEntries, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true] at check
  obtain ⟨⟨⟨hinv, hcard⟩, hpartners⟩, hcompatible⟩ := check
  have inSystem {p : Entry} (hp : p ∈ rows) : p.1 ∈ system blockOf state := by
    apply List.mem_toFinset.mpr
    rw [← entry_blocks blockOf state colors]
    exact List.mem_map.mpr ⟨p, hp, rfl⟩
  have represented (E : system blockOf state) : ∃ c : Point, (E.val, c) ∈ rows := by
    have h := List.mem_toFinset.mp E.property
    change E.val ∈ state.map blockOf at h
    rw [← entry_blocks blockOf state colors] at h
    obtain ⟨⟨K,c⟩, hk, e⟩ := List.mem_map.mp h
    change K = E.val at e
    exact ⟨c, by simpa only [e] using hk⟩
  classical
  let g : Block → Point := fun E => if h : E ∈ system blockOf state then
    Classical.choose (represented ⟨E,h⟩) else 0
  have selected (E : Block) (h : E ∈ system blockOf state) : (E,g E) ∈ rows := by
    simpa only [g, dif_pos h] using Classical.choose_spec (represented ⟨E,h⟩)
  refine ⟨lab labels, ?_, g, ?_, ?_⟩
  · intro v w eqn
    exact (hinv v).symm.trans ((congrArg (unlab labels) eqn).trans (hinv w))
  · intro E hE v hv w hw
    have h := hpartners (E,g E) (selected E hE)
    simp only [partners, decide_eq_true_eq, List.any_eq_true] at h
    have arg : g E - lab labels v = lab labels w := by rw [← hw]; abel
    have localH := h v hv
    change v = unlab labels (g E - lab labels v) ∨
      ∃ q ∈ rows, v ∈ q.1 ∧ unlab labels (g E - lab labels v) ∈ q.1 at localH
    rw [arg, hinv] at localH
    rcases localH with e | ⟨q,hq,hvw⟩
    · exact Or.inl e
    · exact Or.inr ⟨q.1, inSystem hq, (hcard q hq).ge, hvw.1, hvw.2⟩
  · intro E hE F hF ne meet
    have h := hcompatible (E,g E) (selected E hE) (F,g F) (selected F hF)
    change decide (g E ≠ g F ∨ E = F ∨ ¬ (E ∩ F).Nonempty) = true at h
    exact ((of_decide_eq_true h).resolve_right fun h' => h'.elim ne (fun hn => hn meet))

end EFL11.PaletteCheck
end

/- EnumPalette -/
section

namespace EFL11.PaletteCheck
open EFL11.Cyclic

/-- The three points associated with a stored lexicographic triangle code. -/
def decodeBlock (i : Nat) : Block :=
  let (a,b,c) := E19Enum.fastDecode i
  {pointOf a, pointOf b, pointOf c}

def decodeState (s : E19Enum.State) : Finset Block := system decodeBlock s

def paletteOK (s : E19Enum.State) (labels colors : List Nat) : Bool :=
  codePalette decodeBlock s labels colors

theorem paletteOK_sound (s : E19Enum.State) (labels colors : List Nat)
    (h : paletteOK s labels colors = true) : hasPalette (decodeState s) :=
  codePalette_sound decodeBlock s labels colors h

end EFL11.PaletteCheck
end

/- OrbitInduction -/
section

namespace EFL11.Cyclic

theorem rename_refl (E : Block) : rename (Equiv.refl _) E = E := by simp [rename]

theorem rename_trans (p q : Point ≃ Point) (E : Block) :
    rename (p.trans q) E = rename q (rename p E) := by
  ext v
  obtain ⟨u,rfl⟩ := (p.trans q).surjective v
  rw [mem_rename]
  change u ∈ E ↔ q (p u) ∈ rename q (rename p E)
  rw [mem_rename, mem_rename]

theorem relabel_trans (p q : Point ≃ Point) (P : Finset Block) :
    relabel (p.trans q) P = relabel q (relabel p P) := by
  classical
  simp only [relabel, Finset.image_image, Function.comp_def]
  exact congrArg (fun f : Block → Block => P.image f) (funext (rename_trans p q))

theorem relabel_insert (p : Point ≃ Point) (E : Block) (P : Finset Block) :
    relabel p (insert E P) = insert (rename p E) (relabel p P) := by
  classical
  simp [relabel]

theorem packing_mono {P Q : Finset Block} (sub : P ⊆ Q) (ok : packing Q) : packing P :=
  ⟨fun E hE => ok.1 E (sub hE),fun E hE F hF => ok.2 E (sub hE) F (sub hF)⟩

theorem packing_relabel (p : Point ≃ Point) {P : Finset Block} (h : packing P) :
    packing (relabel p P) := by
  constructor
  · intro E hE
    obtain ⟨E,hOldE,rfl⟩ := Finset.mem_image.mp hE
    simpa only [card_rename] using h.1 E hOldE
  · intro E hE F hF hEF
    obtain ⟨E,hOldE,rfl⟩ := Finset.mem_image.mp hE
    obtain ⟨F,hOldF,rfl⟩ := Finset.mem_image.mp hF
    have old := h.2 E hOldE F hOldF (fun eq => hEF (congrArg _ eq))
    have comm : rename p (E ∩ F) = rename p E ∩ rename p F := by
      ext v
      obtain ⟨u,rfl⟩ := p.surjective v
      simp only [mem_rename, Finset.mem_inter]
    simpa only [← comm, card_rename] using old

/-- The finite table has to cover only the possible additions to each listed
representative. A separate isomorphism maps each allowed addition to its listed
child. No assumption of uniqueness of representatives is required. -/
theorem orbit_cover (classes : Finset Block → Prop) (empty : classes ∅)
    (step : ∀ P, classes P → ∀ E, E ∉ P → packing (insert E P) →
      ∃ q : Point ≃ Point, classes (relabel q (insert E P))) :
    ∀ P, packing P → ∃ p : Point ≃ Point, classes (relabel p P) := by
  intro P
  induction P using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨Equiv.refl _,by simpa [relabel] using empty⟩
  | @insert E P hEP ih =>
    intro ok
    obtain ⟨p,hP⟩ := ih (packing_mono (Finset.subset_insert E P) ok)
    have absent : rename p E ∉ relabel p P := by
      intro h
      obtain ⟨F,hF,eq⟩ := Finset.mem_image.mp h
      exact hEP ((rename_injective p eq) ▸ hF)
    have valid : packing (insert (rename p E) (relabel p P)) := by
      simpa only [relabel_insert] using packing_relabel p ok
    obtain ⟨q,hq⟩ := step _ hP _ absent valid
    exact ⟨p.trans q,by simpa only [relabel_trans,relabel_insert,rename_trans] using hq⟩

theorem all_packed_palettes (classes : Finset Block → Prop) (empty : classes ∅)
    (step : ∀ P, classes P → ∀ E, E ∉ P → packing (insert E P) →
      ∃ q : Point ≃ Point, classes (relabel q (insert E P)))
    (colored : ∀ P, classes P → hasPalette P) (P : Finset Block) (ok : packing P) :
    hasPalette P := by
  obtain ⟨p,hp⟩ := orbit_cover classes empty step P ok
  exact palette_pullback p P (colored _ hp)

end EFL11.Cyclic
end

/- EncodedBlocks -/
section

namespace EFL11.CodeBridge
open EFL11.Cyclic EFL11.PaletteCheck E19Enum


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Finite verification of the closed-form index in all six orderings. -/
theorem index_three : ∀ a b c : Point, a ≠ b → a ≠ c → b ≠ c →
    idOf a.val b.val c.val < 165 ∧ decodeBlock (idOf a.val b.val c.val) = {a,b,c} := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem encode_block {E : Block} (h : E.card = 3) :
    ∃ i, i < 165 ∧ decodeBlock i = E := by
  obtain ⟨a,b,c,hab,hac,hbc,eqn⟩ := Finset.card_eq_three.mp h
  exact ⟨_,(index_three a b c hab hac hbc).1,
    (index_three a b c hab hac hbc).2.trans eqn.symm⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem decoded_components (i : Nat) (hi : i < 165) :
    let (a,b,c) := fastDecode i
    a < b ∧ b < c ∧ c < 11 := by
  have h := List.all_eq_true.mp all_codes_roundtrip i (List.mem_range.mpr hi)
  rcases eqn : fastDecode i with ⟨a,b,c⟩
  simp only [eqn, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h ⊢
  exact ⟨h.1.1.1,h.1.1.2,h.1.2⟩

end EFL11.CodeBridge
end

/- MaskBridge -/
section

namespace EFL11.CodeBridge
open EFL11.Cyclic EFL11.PaletteCheck E19Enum


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Exact 165 by 165 table: pair masks intersect exactly when two decoded
triples share at least two points. -/
theorem mask_table : ∀ i j : Fin 165, (pairMask i.val &&& pairMask j.val = 0) ↔
    (decodeBlock i.val ∩ decodeBlock j.val).card ≤ 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem occupied_disjoint (s : State) (v k : Nat)
    (hk : k &&& v = 0) (h : ∀ t ∈ s, pairMask t &&& v = 0) :
    (s.foldl (fun a t => a ||| pairMask t) k) &&& v = 0 := by
  induction s generalizing k with
  | nil => exact hk
  | cons a s ih =>
    simp only [List.foldl_cons]
    apply ih
    · rw [Nat.and_or_distrib_right,hk,h a (by simp)]
      decide
    · exact fun t ht => h t (List.mem_cons_of_mem a ht)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allowed_from_disjoint {s : State} {i : Nat} (hi : i < 165)
    (bounds : ∀ j ∈ s, j < 165)
    (valid : ∀ E ∈ decodeState s, (E ∩ decodeBlock i).card ≤ 1) :
    allowed s i = true := by
  have clean : occupied s &&& pairMask i = 0 := by
    apply occupied_disjoint s (pairMask i) 0 (by simp)
    intro j hj
    apply (mask_table ⟨j,bounds j hj⟩ ⟨i,hi⟩).2
    apply valid (decodeBlock j)
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨j,hj,rfl⟩)
  simp [allowed,hi,clean]

end EFL11.CodeBridge
end

/- ListedPerm -/
section

namespace EFL11.CodeBridge
open EFL11.Cyclic EFL11.PaletteCheck E19Enum

theorem permutation_data (p : List Nat) (good : permutationOK p = true) :
    p.length = 11 ∧ p.toFinset = Finset.range 11 := by
  simp only [permutationOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.contains_iff_mem] at good
  have sub : Finset.range 11 ⊆ p.toFinset := by
    intro v hv
    exact List.mem_toFinset.mpr (good.2 v (List.mem_range.mpr (Finset.mem_range.mp hv)))
  have lecard : p.toFinset.card ≤ (Finset.range 11).card := by
    simpa only [Finset.card_range,← good.1] using List.toFinset_card_le p
  exact ⟨good.1,(Finset.eq_of_subset_of_card_le sub lecard).symm⟩

theorem permutation_exists (p : List Nat) (good : permutationOK p = true) :
    ∃ e : Point ≃ Point, ∀ x : Point, (e x).val = E19Enum.label p x.val := by
  obtain ⟨len,full⟩ := permutation_data p good
  have mem (x : Point) : E19Enum.label p x.val ∈ p := by
    have hi : x.val < p.length := by simpa only [len] using x.isLt
    simp only [E19Enum.label,List.getElem?_eq_getElem hi,Option.getD_some]
    exact List.getElem_mem hi
  have bounded (x : Point) : E19Enum.label p x.val < 11 := by
    apply Finset.mem_range.mp
    rw [← full]
    exact List.mem_toFinset.mpr (mem x)
  let f : Point → Point := fun v => ⟨E19Enum.label p v.val, bounded v⟩
  have sur : Function.Surjective f := by
    intro y
    have hym : y.val ∈ p := by
      apply List.mem_toFinset.mp
      rw [full]
      exact Finset.mem_range.mpr y.isLt
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hym
    let x : Point := ⟨i, by simpa only [len] using hi⟩
    refine ⟨x, Fin.ext ?_⟩
    change E19Enum.label p i = y.val
    simpa only [E19Enum.label,List.getElem?_eq_getElem hi,Option.getD_some] using he
  exact ⟨Equiv.ofBijective f ((Finite.surjective_iff_bijective).mp sur), fun _ => rfl⟩

end EFL11.CodeBridge
end

/- CodeImages -/
section


namespace EFL11.CodeBridge
open EFL11.Cyclic EFL11.PaletteCheck E19Enum

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem rename_triangle (e : Point ≃ Point) (a b c : Point) :
    rename e {a,b,c} = {e a,e b,e c} := by simp [rename]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem image_code (p : List Nat) (e : Point ≃ Point)
    (he : ∀ x : Point, (e x).val = E19Enum.label p x.val) (i : Nat) (hi : i < 165) :
    imageId p i < 165 ∧ decodeBlock (imageId p i) = rename e (decodeBlock i) := by
  obtain ⟨a,b,c,eqn⟩ : ∃ a b c, fastDecode i = (a,b,c) := by
    rcases t : fastDecode i with ⟨a,b,c⟩
    exact ⟨a,b,c,rfl⟩
  have prop := decoded_components i hi
  rw [eqn] at prop
  obtain ⟨hab,hbc,hc⟩ := prop
  let A : Point := ⟨a,by omega⟩
  let B : Point := ⟨b,by omega⟩
  let C : Point := ⟨c,hc⟩
  have neqAB : A ≠ B := fun h => by have := congrArg Fin.val h; change a = b at this; omega
  have neqAC : A ≠ C := fun h => by have := congrArg Fin.val h; change a = c at this; omega
  have neqBC : B ≠ C := fun h => by have := congrArg Fin.val h; change b = c at this; omega
  have pa : pointOf a = A := Fin.ext (Nat.mod_eq_of_lt A.isLt)
  have pb : pointOf b = B := Fin.ext (Nat.mod_eq_of_lt B.isLt)
  have pc : pointOf c = C := Fin.ext (Nat.mod_eq_of_lt C.isLt)
  have src : decodeBlock i = {A,B,C} := by simp [decodeBlock,eqn,pa,pb,pc]
  have idx : imageId p i = idOf (e A).val (e B).val (e C).val := by
    simp only [imageId,eqn,he];rfl
  obtain ⟨bound,dec⟩ := index_three (e A) (e B) (e C)
    (e.injective.ne neqAB) (e.injective.ne neqAC) (e.injective.ne neqBC)
  rw [idx,src,rename_triangle];exact ⟨bound,dec⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem decode_list_image (p : List Nat) (e : Point ≃ Point)
    (he : ∀ x : Point, (e x).val = E19Enum.label p x.val) (s : State)
    (hs : ∀ i ∈ s, i < 165) :
    (∀ j ∈ orderedImage p s, j < 165) ∧
    decodeState (orderedImage p s) = relabel e (decodeState s) := by
  have eqmem (j : Nat) : j ∈ orderedImage p s ↔ ∃ i ∈ s, imageId p i = j := by
    simp [orderedImage]
  constructor
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := (eqmem j).1 hj
    exact (image_code p e he i (hs i hi)).1
  · ext E
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
      obtain ⟨i,hi,rfl⟩ := (eqmem j).1 hj
      rw [(image_code p e he i (hs i hi)).2]
      apply mapped_mem
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨i,hi,rfl⟩)
    · intro h
      obtain ⟨F,hF,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hF)
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨imageId p i,(eqmem _).2 ⟨i,hi,rfl⟩,
        (image_code p e he i (hs i hi)).2⟩)

end EFL11.CodeBridge
end

/- RegisteredColoring -/
section

namespace EFL11.Registered
open EFL11.Cyclic

/-- A verified palette for each partial Steiner triple system on eleven points
colors the original registered eleven-point block family. -/
theorem of_packing_palettes (cert : ∀ P, packing P → hasPalette P) :
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro L low lin _cover _core _size _triples rank
  exact palette_completes L low lin (cert _ (extracted_packing L lin rank))

end EFL11.Registered
end

/- TableCompletion -/
section

namespace EFL11.CodeBridge
open EFL11.Cyclic EFL11.PaletteCheck E19Enum

def listed (table : Nat → Array State) (P : Finset Block) : Prop :=
  ∃ (d j : Nat) (s : State), (table d)[j]? = some s ∧ (∀ i ∈ s, i < 165) ∧ decodeState s = P

theorem decode_cons (i : Nat) (s : State) :
    decodeState (i :: s) = insert (decodeBlock i) (decodeState s) := by
  simp [decodeState,system]

/-- The witnesses supplied for table rows are permutations of the points.
The two independent numerical obligations are closure under a permitted
one-triple extension and a verified palette for every stored row. -/
theorem complete_tables (table : Nat → Array State)
    (root : (table 0)[0]? = some [])
    (closure : ∀ (d j : Nat) (s : State), (table d)[j]? = some s →
      ∀ i, allowed s i = true → ∃ (p : List Nat) (t : Nat),
        permutationOK p = true ∧ (table (d+1))[t]? = some (orderedImage p (i::s)))
    (colors : ∀ (d j : Nat) (s : State), (table d)[j]? = some s → hasPalette (decodeState s))
    (P : Finset Block) (valid : packing P) : hasPalette P := by
  classical
  apply all_packed_palettes (listed table) _ _ _ P valid
  · exact ⟨0,0,[],root,by simp,by simp [decodeState,system]⟩
  · intro Q hQ E absent good
    obtain ⟨d,j,s,row,bounds,rfl⟩ := hQ
    have three : E.card = 3 := good.1 E (by simp)
    obtain ⟨i,hi,decode⟩ := encode_block three
    have compatible : ∀ F ∈ decodeState s, (F ∩ decodeBlock i).card ≤ 1 := by
      intro F hF
      rw [decode]
      exact good.2 F (Finset.mem_insert_of_mem hF) E (Finset.mem_insert_self E _)
        (fun eq => absent (eq ▸ hF))
    have ok := allowed_from_disjoint hi bounds compatible
    obtain ⟨p,t,per,hnext⟩ := closure d j s row i ok
    obtain ⟨e,he⟩ := permutation_exists p per
    have extended : ∀ l ∈ i::s, l < 165 := by
      intro l hl
      rcases List.mem_cons.mp hl with rfl | h
      · exact hi
      · exact bounds l h
    obtain ⟨bound',mapped⟩ := decode_list_image p e he (i::s) extended
    refine ⟨e,d+1,t,_,hnext,bound',?_⟩
    simpa only [decode_cons,decode] using mapped
  · rintro Q ⟨d,j,s,row,_,rfl⟩
    exact colors d j s row

theorem registered_from_tables (table : Nat → Array State)
    (root : (table 0)[0]? = some [])
    (closure : ∀ (d j : Nat) (s : State), (table d)[j]? = some s →
      ∀ i, allowed s i = true → ∃ (p : List Nat) (t : Nat),
        permutationOK p = true ∧ (table (d+1))[t]? = some (orderedImage p (i::s)))
    (colors : ∀ (d j : Nat) (s : State), (table d)[j]? = some s → hasPalette (decodeState s)) :
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 :=
  EFL11.Registered.of_packing_palettes (complete_tables table root closure colors)

end EFL11.CodeBridge
end

/- BoundedTables -/
section
namespace EFL11.CodeBridge
open EFL11.Cyclic EFL11.PaletteCheck E19Enum

theorem card_relabel (p : Point ≃ Point) (P : Finset Block) :
    (relabel p P).card = P.card := Finset.card_image_of_injective _ (rename_injective p)

def seenThrough (limit : Nat) (tab : Nat → Array State) (P : Finset Block) : Prop :=
  limit < P.card ∨ ∃ (j : Nat) (s : State), (tab P.card)[j]? = some s ∧
    (∀ i ∈ s, i < 165) ∧ decodeState s = P

/-- A finite initial segment of the same table gives unconditional proofs
for every family with at most that many triple blocks. -/
theorem bounded_tables (limit : Nat) (tab : Nat → Array State)
    (root : (tab 0)[0]? = some [])
    (closed : ∀ (d j : Nat) (s : State), d < limit → (tab d)[j]? = some s →
      ∀ i, allowed s i = true → ∃ (p : List Nat) (t : Nat),
        permutationOK p = true ∧ (tab (d+1))[t]? = some (orderedImage p (i::s)))
    (colors : ∀ (d j : Nat) (s : State), d ≤ limit → (tab d)[j]? = some s →
      hasPalette (decodeState s)) (P : Finset Block) (ok : packing P) (size : P.card ≤ limit) :
    hasPalette P := by
  classical
  have step : ∀ Q, seenThrough limit tab Q → ∀ E, E ∉ Q → packing (insert E Q) →
      ∃ p : Point ≃ Point, seenThrough limit tab (relabel p (insert E Q)) := by
    intro Q mark E absent good
    have inc : (insert E Q).card = Q.card + 1 := Finset.card_insert_of_notMem absent
    by_cases aboveLimit : limit < (insert E Q).card
    · exact ⟨Equiv.refl _,Or.inl (by rwa [card_relabel])⟩
    have below : Q.card < limit := by omega
    rcases mark with hn | ⟨j,s,row,bounds,eq⟩
    · omega
    subst Q
    obtain ⟨i,hi,decode⟩ := encode_block (good.1 E (by simp))
    have compatible : ∀ F ∈ decodeState s, (F ∩ decodeBlock i).card ≤ 1 := by
      intro F hF;rw [decode]
      exact good.2 F (Finset.mem_insert_of_mem hF) E (Finset.mem_insert_self E _)
        (fun eq => absent (eq ▸ hF))
    obtain ⟨ls,t,perm,eNext⟩ := closed _ j s below row i (allowed_from_disjoint hi bounds compatible)
    obtain ⟨p,hp⟩ := permutation_exists ls perm
    have goodBound : ∀ l ∈ i::s, l < 165 := by
      intro l hl;rcases List.mem_cons.mp hl with rfl | h
      · exact hi
      · exact bounds l h
    obtain ⟨ib,ie⟩ := decode_list_image ls p hp (i::s) goodBound
    refine ⟨p,Or.inr ⟨t,_,?_,ib,?_⟩⟩
    · simpa only [card_relabel,inc] using eNext
    · simpa only [decode_cons,decode] using ie
  have empty : seenThrough limit tab ∅ := Or.inr ⟨0,[],root,by simp,by simp [decodeState,system]⟩
  obtain ⟨p,hclass⟩ := orbit_cover _ empty step P ok
  apply palette_pullback p P
  have bounded : (relabel p P).card ≤ limit := by simpa [card_relabel] using size
  rcases hclass with bad | ⟨j,s,entry,_,eq⟩
  · omega
  · exact eq ▸ colors _ j s bounded entry

end EFL11.CodeBridge
end

/- EnumGuided -/
section

/-! The supplied sparse hints choose a vertex to individualize only when needed.
The resulting point order is a candidate witness. Its image is checked explicitly. -/
namespace E19Enum

private def linksAt (s : State) (v : Nat) : List (Nat × Nat) := s.filterMap fun t =>
  let (a,b,c) := fastDecode t
  if v == a then some (b,c) else if v == b then some (a,c)
  else if v == c then some (a,b) else none

private def allLinks (s : State) : Array (List (Nat × Nat)) :=
  ((List.range 11).map (linksAt s)).toArray

private def pointSig (links : Array (List (Nat × Nat))) (color : Array Nat) (v : Nat) : Nat :=
  let ns := links[v]?.getD []
  let adjacent := (ns.map fun (x,y) =>
    let a := color[x]?.getD 0
    let b := color[y]?.getD 0
    min a b * 11 + max a b).mergeSort
  let ss := adjacent.foldl (fun s k => s*128+k) 0
  ((color[v]?.getD 0)*6+ns.length) * (2^35) + ss * 2^(7*(5-ns.length))

private def groupsWith (value : Array Nat) (ids : List Nat) : List (List Nat) :=
  ids.foldr (fun i gs => match gs with
    | [] => [[i]]
    | g::rest =>
      if value[i]? == g.head?.bind (fun v => value[v]?) then (i::g)::rest
      else [i]::g::rest) []

private def splitOnce (links : Array (List (Nat × Nat))) (color : Array Nat) : List (List Nat) :=
  let sig := ((List.range 11).map (pointSig links color)).toArray
  let ids := (List.range 11).mergeSort (fun u v =>
    (sig[u]?.getD 0)*16+u ≤ (sig[v]?.getD 0)*16+v)
  groupsWith sig ids

private def colorOf (groups : List (List Nat)) : Array Nat :=
  (groups.zipIdx).foldl (fun cs (g,i) => g.foldl (fun a v => a.setIfInBounds v i) cs)
    (Array.replicate 11 0)

private def stable (links : Array (List (Nat × Nat))) : Nat → Array Nat → Nat → List (List Nat)
  | 0,c,_ => splitOnce links c
  | fuel+1,c,oldCount =>
    let gs := splitOnce links c
    if gs.length == oldCount then gs else stable links fuel (colorOf gs) gs.length

private def twins (s : State) (links : Array (List (Nat × Nat))) (u v : Nat) : Bool :=
  let lu := links[u]?.getD []
  lu.length == (links[v]?.getD []).length && lu.all fun (x,y) =>
    x == v || y == v || s.contains (idOf v x y)

private def ambiguous (s : State) (links : Array (List (Nat × Nat))) (g : List Nat) : Bool :=
  match g with
  | [] => false
  | u::us => us.any fun v => !(twins s links u v)

private def guideAux (s : State) (links : Array (List (Nat × Nat))) :
    Nat → Array Nat → Nat → Nat → List Nat
  | 0,_,_,_ => List.range 11
  | fuel+1,color,oldCount,hint =>
    let gs := stable links 11 color oldCount
    let g := gs.foldl (fun best block =>
      if ambiguous s links block && (best.isEmpty || block.length < best.length)
        then block else best) ([] : List Nat)
    if g.isEmpty then
      let order := gs.flatten
      (List.range 11).map fun i => order.idxOf i
    else
      let v := g[hint%11]?.getD 0
      guideAux s links fuel ((colorOf gs).setIfInBounds v gs.length) (gs.length+1) (hint/11)

/-- An actual vertex permutation is checked after this computation. -/
def guided (s : State) (hint : Nat) : List Nat :=
  guideAux s (allLinks s) 12 (Array.replicate 11 0) 1 hint

end E19Enum
end

/- EnumCoverage -/
section
namespace E19Enum
def packedKey (s : State) : Nat := s.foldl (fun z i => z*256+i) 0
private def seek (table : Array State) (k : Nat) : Nat → Nat → Nat → Nat
  | 0,_,_ => table.size
  | budget+1,lo,hi =>
    if lo < hi then
      let mid := (lo+hi)/2
      let z := packedKey (table[mid]?.getD [])
      if k == z then mid else if k < z then seek table k budget lo mid
      else seek table k budget (mid+1) hi
    else table.size
def findRow (table : Array State) (s : State) : Nat := seek table (packedKey s) 20 0 table.size
def imageMatches (table : Array State) (source p : List Nat) (row : Nat) : Bool :=
  permutationOK p && (table[row]? == some (orderedImage p source))
theorem imageMatches_sound {table : Array State} {s p : List Nat} {row : Nat}
    (h : imageMatches table s p row = true) :
    permutationOK p = true ∧ table[row]? = some (orderedImage p s) := by
  simpa only [imageMatches, Bool.and_eq_true, beq_iff_eq] using h
def coverStep (table : Array State) (s : State) (extra hint : Nat) : Bool :=
  let child := extra::s
  let p := guided child hint
  imageMatches table child p (findRow table (orderedImage p child))
theorem coverStep_sound {table : Array State} {s : State} {extra hint : Nat}
    (h : coverStep table s extra hint = true) :
    ∃ (p : List Nat) (row : Nat), permutationOK p = true ∧ table[row]? = some (orderedImage p (extra::s)) := by
  exact ⟨_, _, imageMatches_sound h⟩
def rowCheck (next : Array State) (s : State) (hint : Nat → Nat) : Bool :=
  let used := occupied s
  (List.range 165).all fun t => (used &&& pairMask t != 0) || coverStep next s t (hint t)
theorem rowCheck_sound {next : Array State} {s : State} {hint : Nat → Nat}
    (h : rowCheck next s hint = true) {t : Nat} (ht : t < 165) (valid : allowed s t = true) :
    ∃ (p : List Nat) (row : Nat), permutationOK p = true ∧ next[row]? = some (orderedImage p (t::s)) := by
  have hz : occupied s &&& pairMask t = 0 := by
    simpa only [allowed, ht, decide_true, Bool.true_and, beq_iff_eq] using valid
  have ha := List.all_eq_true.mp h t (List.mem_range.mpr ht)
  apply coverStep_sound (hint := hint t)
  simpa [hz] using ha
def chunkCheck (cur next : Array State) (start len : Nat) (hint : Nat → Nat → Nat) : Bool :=
  (List.range len).all fun offset =>
    let j := start+offset
    rowCheck next (cur[j]?.getD []) (hint j)
theorem chunkCheck_sound {cur next : Array State} {start len : Nat} {hint : Nat → Nat → Nat}
    (h : chunkCheck cur next start len hint = true) {offset : Nat} (ho : offset < len)
    {s : State} (hs : cur[start+offset]? = some s) {t : Nat} (ht : t < 165)
    (hv : allowed s t = true) :
    ∃ (p : List Nat) (row : Nat), permutationOK p = true ∧ next[row]? = some (orderedImage p (t::s)) := by
  have hh := List.all_eq_true.mp h offset (List.mem_range.mpr ho)
  have hr : rowCheck next s (hint (start+offset)) = true := by simpa [hs] using hh
  exact rowCheck_sound hr ht hv
end E19Enum
end

/- KernelStep -/
section

/-! The supplied sparse hints choose a vertex to individualize only when needed.
The resulting point order is a candidate witness. Its image is checked explicitly. -/
namespace E19Enum.KernelStep
open E19Enum

private def linksAt (s : State) (v : Nat) : List (Nat × Nat) := s.filterMap fun t =>
  let (a,b,c) := fastDecode t
  if v == a then some (b,c) else if v == b then some (a,c)
  else if v == c then some (a,b) else none

private def allLinks (s : State) : Array (List (Nat × Nat)) :=
  ((List.range 11).map (linksAt s)).toArray

private def pointSig (links : Array (List (Nat × Nat))) (color : Array Nat) (v : Nat) : Nat :=
  let ns := links[v]?.getD []
  let adjacent := (ns.map fun (x,y) =>
    let a := color[x]?.getD 0
    let b := color[y]?.getD 0
    min a b * 11 + max a b).insertionSort (fun a b : Nat => a ≤ b)
  let ss := adjacent.foldl (fun s k => s*128+k) 0
  ((color[v]?.getD 0)*6+ns.length) * (2^35) + ss * 2^(7*(5-ns.length))

private def groupsWith (value : Array Nat) (ids : List Nat) : List (List Nat) :=
  ids.foldr (fun i gs => match gs with
    | [] => [[i]]
    | g::rest =>
      if value[i]? == g.head?.bind (fun v => value[v]?) then (i::g)::rest
      else [i]::g::rest) []

private def splitOnce (links : Array (List (Nat × Nat))) (color : Array Nat) : List (List Nat) :=
  let sig := ((List.range 11).map (pointSig links color)).toArray
  let ids := (List.range 11).insertionSort (fun u v =>
    (sig[u]?.getD 0)*16+u ≤ (sig[v]?.getD 0)*16+v)
  groupsWith sig ids

private def colorOf (groups : List (List Nat)) : Array Nat :=
  (groups.zipIdx).foldl (fun cs (g,i) => g.foldl (fun a v => a.setIfInBounds v i) cs)
    (Array.replicate 11 0)

private def stable (links : Array (List (Nat × Nat))) : Nat → Array Nat → Nat → List (List Nat)
  | 0,c,_ => splitOnce links c
  | fuel+1,c,oldCount =>
    let gs := splitOnce links c
    if gs.length == oldCount then gs else stable links fuel (colorOf gs) gs.length

private def twins (s : State) (links : Array (List (Nat × Nat))) (u v : Nat) : Bool :=
  let lu := links[u]?.getD []
  lu.length == (links[v]?.getD []).length && lu.all fun (x,y) =>
    x == v || y == v || s.contains (idOf v x y)

private def ambiguous (s : State) (links : Array (List (Nat × Nat))) (g : List Nat) : Bool :=
  match g with
  | [] => false
  | u::us => us.any fun v => !(twins s links u v)

private def guideAux (s : State) (links : Array (List (Nat × Nat))) :
    Nat → Array Nat → Nat → Nat → List Nat
  | 0,_,_,_ => List.range 11
  | fuel+1,color,oldCount,hint =>
    let gs := stable links 11 color oldCount
    let g := gs.foldl (fun best block =>
      if ambiguous s links block && (best.isEmpty || block.length < best.length)
        then block else best) ([] : List Nat)
    if g.isEmpty then
      let order := gs.flatten
      (List.range 11).map fun i => order.idxOf i
    else
      let v := g[hint%11]?.getD 0
      guideAux s links fuel ((colorOf gs).setIfInBounds v gs.length) (gs.length+1) (hint/11)

/-- An actual vertex permutation is checked after this computation. -/
def guided (s : State) (hint : Nat) : List Nat :=
  guideAux s (allLinks s) 12 (Array.replicate 11 0) 1 hint

def sortedImage (p source : List Nat) : State :=
  (source.map (imageId p)).insertionSort (fun a b : Nat => a ≤ b)

theorem sortedImage_eq (p source : List Nat) : sortedImage p source = orderedImage p source := by
  exact (List.mergeSort_eq_insertionSort (fun a b : Nat => a ≤ b) _).symm

def explicitMatch (next : Array State) (source p : List Nat) (row : Nat) : Bool :=
  permutationOK p && (next[row]? == some (sortedImage p source))

theorem explicitMatch_sound {next : Array State} {source p : List Nat} {row : Nat}
    (h : explicitMatch next source p row = true) :
    permutationOK p = true ∧ next[row]? = some (orderedImage p source) := by
  simpa only [explicitMatch, Bool.and_eq_true, beq_iff_eq, sortedImage_eq] using h

def step (next : Array State) (s : State) (extra hint : Nat) : Bool :=
  let source := extra::s
  let p := guided source hint
  let target := sortedImage p source
  permutationOK p && (next[findRow next target]? == some target)

theorem step_sound {next : Array State} {s : State} {extra hint : Nat}
    (h : step next s extra hint = true) :
    ∃ (p : List Nat) (row : Nat), permutationOK p = true ∧
      next[row]? = some (orderedImage p (extra::s)) := by
  let p := guided (extra::s) hint
  let row := findRow next (sortedImage p (extra::s))
  exact ⟨p, row, explicitMatch_sound (show explicitMatch next (extra::s) p row = true from h)⟩

def rowCheck (next : Array State) (s : State) (hint : Nat → Nat) : Bool :=
  let used := occupied s
  (List.range 165).all fun t => (used &&& pairMask t != 0) || step next s t (hint t)

theorem rowCheck_sound {next : Array State} {s : State} {hint : Nat → Nat}
    (h : rowCheck next s hint = true) {t : Nat} (ht : t < 165) (valid : allowed s t = true) :
    ∃ (p : List Nat) (row : Nat), permutationOK p = true ∧ next[row]? = some (orderedImage p (t::s)) := by
  have hz : occupied s &&& pairMask t = 0 := by
    simpa only [allowed, ht, decide_true, Bool.true_and, beq_iff_eq] using valid
  have ha := List.all_eq_true.mp h t (List.mem_range.mpr ht)
  apply step_sound (hint := hint t)
  simpa [hz] using ha

end E19Enum.KernelStep

end

/- FiniteRowsSemantic -/
section
namespace E19Enum.KernelStep

theorem at_checked_row (A B : Array State) (hint : Nat → Nat → Nat)
    (h : ((List.range A.size).all fun j => rowCheck B (A[j]?.getD []) (hint j)) = true)
    (j : Nat) (s : State) (row : A[j]? = some s) (i : Nat) (valid : allowed s i = true) :
    ∃ (p : List Nat) (t : Nat), permutationOK p = true ∧ B[t]? = some (orderedImage p (i::s)) := by
  obtain ⟨lt,_⟩ := Array.getElem?_eq_some_iff.mp row
  have hb := List.all_eq_true.mp h j (List.mem_range.mpr lt)
  simp only [row,Option.getD_some] at hb
  have hv := valid
  simp only [allowed,Bool.and_eq_true,decide_eq_true_eq] at hv
  exact rowCheck_sound hb hv.1 valid

end E19Enum.KernelStep
end

/- E19TablesBase -/
section

namespace E19Data

/-- Decode precisely n low radix-b digits, retaining explicit leading zeroes. -/
def digits : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | n+1, b, w => w % b :: digits n b (w / b)

/-- A fused word contains d triple indices, d colors and the label-table index. -/
def stateWord (d w : Nat) : E19Enum.State := digits d 165 w

def witnessWord (d w : Nat) : Nat × List Nat :=
  let high := w / 165^d
  (high / 11^d, digits d 11 high)

def stateArray (d : Nat) (words : Array Nat) : Array E19Enum.State :=
  words.map (stateWord d)

def witnessArray (d : Nat) (words : Array Nat) : Array (Nat × List Nat) :=
  words.map (witnessWord d)

/-- Flatten the original row order of the table chunks. -/
def wordArray (blocks : List (Array Nat)) : Array Nat :=
  (blocks.flatMap (fun b => b.toList)).toArray

end E19Data
end

/- E19OrderTable -/
section

namespace E19Data

def orderChunk000 : Array Nat := #[0x41c3d77e31, 0x3c844949cf, 0x961c30149, 0x158d546c47, 0xaed9c1b2d, 0x1bb4966c91, 0x3581d0338b, 0x78a04d157, 0x294782f463, 0xff14c58f5, 0x32174c5b73, 0x298863ad3d, 0x3ebd51363b, 0x38423350cf, 0x1298c5da05, 0x3e7cd40c4b, 0x35d6786633, 0x12c96815f1, 0x128ce3bfdb, 0x3f04a8e37b, 0x2b94403737, 0x1c148dda17, 0xeb3235ce1, 0x37ae9e562f, 0x2bafb0b05f, 0x146a9de963, 0x205f27220f, 0x19d47a17b7, 0x19146c937d, 0x37204a1b11, 0x1bbea77a8b, 0x3393d69563]
def orderChunk001 : Array Nat := #[0x16a0bcb333, 0x3723fac0d5, 0xd06161dff, 0x29ae0590b, 0x2337cc7f6d, 0x381b5dd6d7, 0x1fb3416261, 0xc7766f9df, 0x9869d8c41, 0x1b54f42201, 0x3e65c9e147, 0x2b4a3786db, 0x2ffe0015c1, 0xf82e59cf, 0xbee6c59d1, 0x170cd4cfc9, 0x934a0563f, 0x26d4f6b8cd, 0x12cbdd9fd1, 0x28bde0c0d7, 0x3db15257d5, 0x19a5889005, 0xa02d90cc7, 0x3e46292e33, 0x24265defc7, 0xb209fb723, 0x18f8f3e5dd, 0x2fe83dac3f, 0x3e1b801d3b, 0x19020113df, 0x1dd27b4e23, 0x79f65b65b]
def orderChunk002 : Array Nat := #[0xa67d2dfef, 0x28547fc3c7, 0x2059b29c2d, 0xdbb45a91b, 0x4e36665f1, 0xd12d83447, 0x2c85d75841, 0x62b9ef175, 0x2bb677c08b, 0x4093af96bd, 0x2c9cda81df, 0x218811757f, 0x2ba8ee6393, 0x29fb419027, 0x2f80419033, 0x191bbeec2f, 0xb269a63d5, 0xd1c2ac915, 0x2d39dea231, 0x14f5cf06b1, 0x31fd2288cb, 0x8992caacd, 0x3c77663f01, 0x2b28dd69a1, 0x3d918a1e1f, 0x40dcca6963, 0x347a852065, 0x22770c7279, 0x145cbbf14b, 0x1fc623ea07, 0x360b1c2af5, 0x3c411d9d1d]
def orderChunk003 : Array Nat := #[0x2ef55d6343, 0xeca6d685b, 0x5d9c4df4f, 0xad3ea028f, 0x30d4af090b, 0x1dc73c8063, 0x324878e76b, 0x576f5c235, 0x39a099829b, 0x15fbbea5ad, 0x1088a53c2b, 0x31a7c6d233, 0xff6ca2cad, 0x323dcc473b, 0xf4cd6c6a7, 0x1b151e1f8d, 0xab1c84b5d, 0x3001059e0d, 0x1f62115db5, 0x3fe38a3707, 0x16ca74bef, 0x359104aa71, 0x3df1c31403, 0x19dcc5c925, 0x3a0a9b996d, 0xf479acd55, 0x681982fd3, 0x34a9fcca0f, 0x1ffa85cde7, 0x8f64ecb41, 0x24232745a1, 0x3acdb30fc1]
def orderChunk004 : Array Nat := #[0x4ac4344b3, 0x3b030d4bc3, 0x3fb15474a5, 0x385175037b, 0x1921c323d9, 0x1c1ce49c4b, 0x2f249ee555, 0x11ced3871f, 0x3cdb0b833b, 0x3a8361a5c7, 0x3af5836a9b, 0x347aa1d5d9, 0x138242a95b, 0x167b0c9883, 0x3f78997c7d, 0x223cb578d7, 0xf56c97dfd, 0xb58211e35, 0x1896a42b1d, 0x53fa3cd31, 0x3a280c098d, 0x3855ae96ff, 0x277aedcae1, 0x7d1d5f96b, 0xbe7dee0ed, 0xd067a62c9, 0x1f61f3c859, 0x1e1a59ba63, 0x1909dbc8c5, 0x3dd25b6c19, 0x9d97b398b, 0x8c3470867]
def orderChunk005 : Array Nat := #[0x37b244c51b, 0xd84a938f, 0x2c9df43b15, 0x563836f45, 0xd0c8793a3, 0x762d334cf, 0x3744058bcb, 0x4545354a5, 0x2abaa6faab, 0x3db1122dc7, 0x3b0ceefcc7, 0xc8b3c8e25, 0x39c4df454b, 0xbeb96a27f, 0x1f350a53fd, 0x3c6cdab21, 0xba6097e49, 0x33b7588b9, 0x2d94d7b8ad, 0x3e75fd4635, 0x2a2ad1964d, 0x2a1c7a549f, 0x11e4e309d1, 0x978bc86bd, 0x32c9b5f32d, 0x2b22ec45cb, 0x32387a664b, 0x40f5d94235, 0x8847f92a7, 0x38d32c03ab, 0x3203120739, 0x2bf0d918c9]
def orderChunk006 : Array Nat := #[0x3070d7e7bd, 0x19a66c821, 0x3c148d9361, 0x187f37cd09, 0x255fe2d563, 0x2783f55389, 0xf7803cae1, 0x8c74a4cc1, 0x220c6d1e7d, 0x18bfdb7d01, 0x1ec70c1427, 0x1fe3817abf, 0x359097f827, 0x138d30539f, 0x3e4e3ed659, 0x242a913955, 0x2c58955379, 0x39b8e77399, 0x14fbf809b1, 0x338f37e539, 0x1e9d9d64f1, 0x5783cb53b, 0xe8f87663d, 0x4027599775, 0x653aea7c3, 0x39414f227d, 0x2a2277a947, 0x1e60af9bdb, 0x1344fa4c25, 0x37a3505a2f, 0xa2476564b, 0x1b7c6f7213]
def orderChunk007 : Array Nat := #[0x37ce3a565, 0x4e9643f91, 0x65a1b2749, 0x311618c73d, 0x1e886eda83, 0xf5b1cf4cf, 0x23d602f559, 0x234c03b9fb, 0x31ee65575f, 0x176f774067, 0x123eb39129, 0xce5266415, 0x5a07877a1, 0x12ff550665, 0x18beed135f, 0x5aed1d059, 0x385ace0d7d, 0x16413c98c9, 0x35468dd2bf, 0x1695e89b39, 0x333d43f759, 0x5ac84323d, 0x2c540b9971, 0x319ccb8ad1, 0x36a9b3f8f, 0x311ca237c9, 0x1fd4c47a3b, 0x3db938c263, 0x2bcb73b8af, 0x4bfadf3c7, 0x16fd5c561b, 0x309beaefb3]
def orderChunk008 : Array Nat := #[0x26556d6acf, 0x3c78a326b3, 0x247bb3a79b, 0x38ac36a107, 0x1faa0826a3, 0x1b178ce21d, 0x1859d1c385, 0x277c9709a7, 0x25c9ca4f33, 0x2655a70cfd, 0x1c2d55fdf9, 0x302ee6280b, 0x2d54d9f71b, 0x2413bd4543, 0xea5d2df21, 0xed8200873, 0x34b220859b, 0x162af284b1, 0xa6644cb11, 0x1344a24683, 0x2abf0bc7a7, 0x40ff8f9bc1, 0x3d8f6135c9, 0x2ee05022a1, 0x2051dc3d0b, 0x36a2d83703, 0x1b69cb0f19, 0x220e4dc6bb, 0xdbbe869b7, 0x2e06a856a9, 0x1eead6737, 0x34a913cf71]
def orderChunk009 : Array Nat := #[0x1a26b33207, 0x2f6fdb4261, 0x1473891c5f, 0x15668933e5, 0x372950265b, 0x2efcb7473, 0x2b37ac087, 0x17f9b20037, 0x230c6cf07d, 0x309ee574db, 0xab934d591, 0xa11ae3f33, 0x3d662ac161, 0x30fe380fed, 0x15f7855f6d, 0x1dcd8127b7, 0xe8eea0c3, 0x15efcfdef1, 0xc9c7470e5, 0x2d23e49323, 0x2b1741bb7, 0x1f6356801f, 0x2715e1ec59, 0x91ad6f03d, 0x152f24be1f, 0x1b3cf71c03, 0x32df9d7819, 0xc6a21c165, 0x267a8725cb, 0x93f9f0167, 0x29d88785cd, 0x25c70a464f]
def orderChunk010 : Array Nat := #[0x2fd79b8735, 0x11120ab12b, 0xbf309f47b, 0x1339227003, 0x34a1d427fb, 0x65feb58a1, 0x1279b16201, 0x68cacba3d, 0x9e787d77d, 0x15f8c185af, 0x92ffa7cd7, 0xd135e7787, 0x3f49cae6bb, 0x40139e8759, 0x11776ae603, 0x2d54187dcf, 0x2cbb2cdf6b, 0x13ab261fab, 0x1817631ca1, 0x413bf143ad, 0x98229b3dd, 0x1f29a30983, 0x1635f75521, 0x1d168e8a45, 0x119582fd3d, 0x316d1390ef, 0x384532a357, 0x3a3b7bc427, 0xcfb1035df, 0x3c4fcccf5, 0xfa35ff309, 0x2f80416937]
def orderChunk011 : Array Nat := #[0x37fb44edef, 0x163f101765, 0x22867c40ef, 0x3860ceda6d, 0x3e2e56bdbb, 0xbf5214629, 0x2a641c9669, 0x2d816d0269, 0x414273ec99, 0x362b446063, 0xb1e6dc43b, 0x24fa2ff75f, 0xfaba0f59f, 0x94baea115, 0x1c50e3f9c9, 0x258463c177, 0x58faa029b, 0xdc77df17f, 0x261e430ee7, 0x5c1165681, 0x3788dca397, 0x12b02a1977, 0x303d9aa8d1, 0xbd2ae12f7, 0x331aa139a5, 0x120240fe39, 0x40b5052d7d, 0x5ac1ababf, 0x3a4a7779df, 0x5aa3ae1d9, 0x29992ee169, 0x1cb9b975af]
def orderChunk012 : Array Nat := #[0x191e4f1e6f, 0x2fc9019f75, 0x30ab2f1175, 0x2d305b078b, 0x1d36b59935, 0x1025911d3f, 0x3ea0585893, 0x805e16cdb, 0x38387d0873, 0xbca5a385b, 0x146a5ae0cd, 0x110ea0f6fd, 0x115ee3a633, 0x16e7933b1f, 0x39680a0329, 0x7d2733acd, 0x15a58f0b0f, 0x110063d14b, 0x3bf9f16c8f, 0x1ebd0c017b, 0x1389641823, 0x30cafa31b5, 0x2ad9b6d4e3, 0x1714d00c6b, 0x23b22f1a9f, 0xe5c0c457b, 0x18a1910b27, 0xfcb9911ed, 0x2fbc8c74f9, 0x20c1e99305, 0x52cc0ce17, 0x40d9f46b71]
def orderChunk013 : Array Nat := #[0x1718a56ac5, 0x3a6c1305f, 0x22f239aaf7, 0x3cb8f53fd5, 0x17d508f30d, 0x38879dd707, 0x1981b6b99f, 0x3a6beaf14b, 0x3576cccafd, 0x2b9108d15f, 0x16762403fb, 0x3d2d84b19b, 0x1c958ed215, 0x2974e8d021, 0x349bd3d99b, 0x3580184295, 0x3f2bc285cf, 0x12a66ab4f, 0x4159d324c7, 0x1b9930e2ab, 0xb847208c3, 0x1d0fc93813, 0x2b5cc89745, 0x3688d1014b, 0x2b026b5e81, 0xf35ca7c15, 0x3f27edb8b1, 0x175c9deeff, 0x12cdcb5e91, 0x3ee73b86a9, 0xfbc99f1b7, 0x28929d4e77]
def orderChunk014 : Array Nat := #[0x41afa78717, 0x16c819de1, 0x7d41c8127, 0x93e72d313, 0x37bc1fce69, 0x11376e8753, 0x3b447c8335, 0x31a2a3f85d, 0xe4e1d220f, 0x2c05d92615, 0x3d2d89e96d, 0x1c46ba1a37, 0x1c57052c15, 0x2d8df6cb55, 0x22f4aa84af, 0x354440776f, 0x23e0f1b6ad, 0x91e5ecf37, 0x2840d6c087, 0x3194c05ebb, 0x415a1a5bf3, 0x2227e7e07f, 0x32a4361c9f, 0x38192b2ef, 0x14742cc87d, 0x3b1ed85361, 0xaad648711, 0x21ee001c51, 0x272ca35261, 0xb2e461791, 0x39bbb4b889, 0x66af2a317]
def orderChunk015 : Array Nat := #[0x3dd81c7bc5, 0x32ddd98941, 0x423b80e67, 0x4067632331, 0x4a2935ce1, 0x13bf8915ed, 0xc9109a6b7, 0x1c8072d791, 0xae8cd067f, 0x19f1b7d8f5, 0x14583b8d6b, 0x9758a650f, 0x1377994a0f, 0x220d7a0bb9, 0x282607d1bf, 0x81cc43f91, 0x269763b5e7, 0x361aa1b463, 0x41183da78f, 0x37c5177aa3, 0xc456131f3, 0x3865832041, 0x3e23da8075, 0x357a03cb31, 0x3c25bd1e27, 0x1302a7417, 0x3d4d102699, 0x1ae8310053, 0x1ec1f815d5, 0x4167e0f481, 0x183c792d5f, 0xaf6dc7d8b]
def orderChunk016 : Array Nat := #[0x1da16d9575, 0x2eaf817283, 0x380286870d, 0x2ce110e335, 0xbc494d47b, 0x113fba94bf, 0x164192c415, 0x2ceb4c3b65, 0x368c6fc52b, 0x21abd630e5, 0x336c4d478f, 0x40458ebdb5, 0x1b8937a7a9, 0x37501c3dbf, 0x1775a971df, 0x9da8c7457, 0x31795f2e31, 0x24103cfc79, 0x178d28713, 0x29cff0920b, 0x3d54324b73, 0x1518f84751, 0x2531322cf, 0x985a4aaf9, 0x32fdca46d7, 0x1e1c98b167, 0x1fa828777f, 0x2fdd8dda3, 0x1cce58421b, 0x3d27ba7d63, 0x247b477fcb, 0x32ca5497d5]
def orderChunk017 : Array Nat := #[0x428efb7f9, 0x347b308ab3, 0xd1c10b3bd, 0xbf384f3a1, 0x1bbd75dc61, 0x93638a10f, 0x51a6052fb, 0x263be3eceb, 0x270bf39571, 0x1e6d1a98cb, 0xf599e5481, 0x41af1b76b9, 0x138eb1f601, 0x25ca49c9f7, 0x214ab62ef, 0x361faa997f, 0x1572d6e13d, 0x413e2d2dd5, 0x412369d773, 0x1858247041, 0x3d338310f1, 0xe046f5c59, 0x2ae60e3b5, 0x3c4646e7b3, 0xb5be8673f, 0x1753b2dd5f, 0x41ee3c485, 0x317c55aa7f, 0x345d60a65d, 0x1ca14030ef, 0xf967479df, 0x2d6f1675cd]
def orderChunk018 : Array Nat := #[0x2bb6389415, 0x106453263f, 0x24f50f6fe9, 0x23747dd9cf, 0x3ab22da4cd, 0x3181563571, 0xccc253275, 0x14b8e3df3d, 0x285664198b, 0x3c0bb798b3, 0x3715064009, 0x3801a8ec95, 0x4043ac2221, 0x16881ecd9d, 0x2bc6c8d871, 0x1fe126a15, 0x1df41e881, 0x3f5db0b665, 0x1eb923eb37, 0x67829a887, 0x245c3a28e5, 0x3708d3baa5, 0x24d4f98401, 0x2cbc717495, 0x2eaedaf363, 0x275d9c8e9b, 0x29425d0343, 0xaba25d6e9, 0x779658783, 0x627d4700b, 0x676af3f8f, 0x2ed6a01a9]
def orderChunk019 : Array Nat := #[0x19047bc83, 0x1e49f4b0e3, 0x40090e1e03, 0x230c53e23b, 0x12753ea3a5, 0xf45d64aa3, 0x2ba53356f, 0xe221aa06f, 0x1d87392ba1, 0x3f7334018b, 0x377f3b6ae9, 0x2068b2f713, 0x3c93d4c88d, 0x14d0793e77, 0xab328de13, 0x1e4f25161b, 0x37c3c935b, 0x2b1a2e92a9, 0x1b7c576097, 0x10a379da07, 0x95057a207, 0xdfaa6503d, 0x76b8374e5, 0x3d93ab505b, 0x2a5a4bb101, 0x2dcb432deb, 0x23e2c76009, 0x16bb4fae85, 0x205658812d, 0x1ea4955421, 0x21b2932d9d, 0x29b61f9cb9]
def orderChunk020 : Array Nat := #[0x1073271c1b, 0xdf88180c5, 0x1e02a03ed3, 0x1d5924eae3, 0x25f3d1afd3, 0x9005373e9, 0x37d47bb711, 0x79a77db83, 0xb222380f7, 0x3aed44ea35, 0x1699d43767, 0xf3a8a97f3, 0x1390b31331, 0x35668f7721, 0x2427600491, 0xfdb3a6f7, 0x31a40b7f31, 0x2b182016c7, 0xb58eec3cb, 0x168725ba69, 0x81021b877, 0x362e374443, 0x1cdd4b5bcd, 0x14602b1ca3, 0x2562c270d1, 0x23fe00f2f9, 0x27166f2c1d, 0x10d928fab1, 0x1948db5225, 0x131744be7d, 0xfd8054541, 0x39c73a1aa5]
def orderChunk021 : Array Nat := #[0x118b3315d9, 0x10626c3cb7, 0x229ee52f61, 0x32962dab63, 0x3adfdb9669, 0x356cde1a01, 0x1c55fd46d1, 0x12a85a2fcf, 0x367d53ed01, 0x3577a380c5, 0x404ae244f3, 0x2eddbbc545, 0x23eb4b17e3, 0x2eaf33cfa1, 0x11eb973d83, 0x1cdb3936a7, 0x41679d0db1, 0x1834ece1d, 0x2997a468af, 0x26539fe731, 0x14b0b0262d, 0x2fe15b2979, 0x1159b49541, 0x2d8df879ff, 0xf8f57195, 0x40807880f5, 0x15411302d, 0x1316f86325, 0x327dbbb723, 0x42e52fec7, 0x32e1a8f7d7, 0x2e6f06c4b]
def orderChunk022 : Array Nat := #[0x985ed891d, 0x3cace535ab, 0x1a230081e1, 0x366d531c3d, 0x1b5e04d575, 0x39c511a653, 0x2415c1bc7f, 0x355ca92c2f, 0x168814c4e7, 0x171584bbe3, 0x2968a4d2dd, 0x3d205522f3, 0x223f67f933, 0x1d6b94b307, 0x123cff7f73, 0x1f88316913, 0x1e0262e759, 0x33302a4bef, 0x15dab29bcb, 0x2237911bef, 0x176fe2dc23, 0x25b95b93eb, 0x2953e2221, 0x2ff9aa9965, 0x661bb43ad, 0x2daf3bb807, 0x1d33aab0e5, 0x134a9b36df, 0x40899885bd, 0x2664ac2f35, 0x22aa721399, 0x190a543de1]
def orderChunk023 : Array Nat := #[0x1c7ff3ea2b, 0x3fb7b4d9cf, 0x38d982a115, 0x28dc199a79, 0x1806eb0c35, 0x35d630cdeb, 0x3822eebb4b, 0x129f94dbe7, 0x10d7ae6fc7, 0x3733846731, 0x2af7b4b22b, 0x371706a6f, 0x20b5069f6b, 0x38ab925ed5, 0x16412f2eb9, 0x17ea8d4d5f, 0x7fce38a83, 0x395971fb5, 0x22872a54a5, 0x3cf16972f, 0x31766bbc71, 0x40700670d3, 0x3ab89e055f, 0x39ba9dfb63, 0x3315ddf2e1, 0x2a43b6617, 0x3416c53a79, 0x254cb68d59, 0xec0b91477, 0x2534559ecb, 0x2b924b9679, 0x22bfa4be15]
def orderChunk024 : Array Nat := #[0xe267b2b93, 0x36c95c3c49, 0x1f32452c5b, 0x4bbf72edd, 0x2b218b8e71, 0xc9c0d1689, 0x1bd77f224d, 0x1286779b13, 0x2dc8ded3bb, 0xea17316c1, 0x1a373d5c33, 0x120d17f0c9, 0x16ca8b9d23, 0x2eb62222d1, 0x1a438116a1, 0xc8e46a605, 0x14ca35c7f1, 0x92162afcd, 0x2a323b2fa7, 0x2b2046ed7b, 0x4125bb68bb, 0xb3a466d75, 0x10a5875a27, 0x33f82a0405, 0x293baa3bb, 0x120e150953, 0x28e0f72a57, 0x16768e62f, 0x10c534d953, 0x39a863c257, 0x2d75f99587, 0x41983dc69f]
def orderChunk025 : Array Nat := #[0x125ce46899, 0x3c0c454c3f, 0xf5ac5007b, 0x15f7da0e7d, 0x106c6b6ea9, 0x1e20a8edcb, 0x2b45b76c25, 0x3e4cb4e5df, 0x329b7b621d, 0x3553a9cb93, 0xed722e2fb, 0xf475cb961, 0x30e3b4735f, 0xf411c8063, 0x1bdbd376cd, 0x34a88268ab, 0x3a524b31a1, 0x36ac1e9a4b, 0xa33fbbe03, 0xb69b85e01, 0x12de7f7763, 0x1d3c451457, 0xb80188531, 0x1fd60bc561, 0x2c879d2ad9, 0x14fffbbd05, 0x235660aa8f, 0x2a9cfa1b0f, 0x38db6870c7, 0x2a91d71cb9, 0x3c05ff133d, 0x242aa6bdbb]
def orderChunk026 : Array Nat := #[0x2e1007924b, 0x1793fa16cb, 0x1de7289493, 0x668be8075, 0xfd17c830b, 0x368ea41c7, 0x187069397, 0x2fec79c315, 0x1fd02bf20b, 0x234b97eac3, 0x28d338f5c1, 0x30add23795, 0x5788377cd, 0x17f5215be9, 0x3bdfd5f901, 0x34ac4f42dd, 0x3ccd339839, 0x311f510469, 0x1ef0faefb, 0x14d9c3b683, 0x12b6bc3d8d, 0xf8ef835b1, 0x114eb4d507, 0x40d9545235, 0x2b5c1bc3c1, 0x3d3d819c5d, 0x3df096990b, 0x1c4df1a60d, 0x320b016a1b, 0x998b4e4fb, 0x9fc6357d5, 0x359bfe9081]
def orderChunk027 : Array Nat := #[0x2ec7f2ba1b, 0xc2762fb9b, 0x2a7f81fda9, 0x10ddd4e7d7, 0x3f9f111b13, 0x23863de4e3, 0x3a0a9ae6fd, 0x31ea80f88d, 0x36a436ffe9, 0x3116db50e1, 0x138e29e117, 0x3179f57b39, 0x45e5d6161, 0x394f2855d1, 0x376fe5f1c7, 0xa61d685d3, 0x16dc35dce1, 0x2fc65a6a59, 0x65629340f, 0x25e4b2f45d, 0x391009a463, 0x1934a63513, 0x40e68e5685, 0x3ec66e71d9, 0x40ddc39ca9, 0x28c6d6c64b, 0x40ffb04493, 0x35fab85981, 0x1fbbcb5b3, 0x2c766e16fb, 0x1cb896cdcb, 0x5bfcb5b91]
def orderChunk028 : Array Nat := #[0x2af3e206ad, 0x25995a41c3, 0x3e9c9b84eb, 0xdd0e6d777, 0x1f324498c7, 0x1e539b9b43, 0x245e075eef, 0x10200cace9, 0x829afa623, 0x3d21cf8db7, 0x22d577eaf, 0x1b82b87e7b, 0x164493d96f, 0x18d27285e5, 0x2467d125b9, 0x1033a2ab91, 0x1952053c99, 0x3af22bd9b9, 0x355b12dc3f, 0x35d479265b, 0x1711e2263d, 0x38f2ea6acf, 0x383b702fdd, 0x2194f8e57f, 0x1102e2482b, 0x35eae841a1, 0x1da0346cf1, 0x58f3645d1, 0x317ba4a03b, 0x29b0d81d49, 0x40e99e65d1, 0x222048902b]
def orderChunk029 : Array Nat := #[0x1eacaf2385, 0xc2d0a85d7, 0x30a81e6567, 0xbcf7e268f, 0xf683d36b5, 0xcaf241a1, 0x3439820169, 0x795bd09dd, 0x1982c2ff51, 0x3cf58e9ef, 0x275879ad9f, 0x2b65dd5055, 0x5eec71df9, 0x2aec7ed2fb, 0x37f8480663, 0x163cd81be1, 0x3c954803b5, 0x37da4a81f9, 0x4954c0f15, 0x99161198b, 0x2960e6d8cf, 0x4def17f15, 0x16fe86e9cf, 0x3d54fc848d, 0x3ca1bda3a7, 0x86950f7f5, 0x107122a75, 0x16c4a31305, 0x2d4287e195, 0x36f0d7ae89, 0x2a98a64745, 0x1b966913ef]
def orderChunk030 : Array Nat := #[0x3289dd22df, 0x24c09b6001, 0x15d0ab12c5, 0x2ff7088b31, 0x23585ec8f3, 0xddbd1969, 0xae85c2c7f, 0x2922c75b73, 0x49029f7c7, 0xc7f0d5eb3, 0xf36720741, 0x32757a8aa3, 0x3fba61eba9, 0x2596ea44dd, 0xedd4f2ced, 0x275490c565, 0x25da68e20f, 0x186a0544b1, 0x15c774c8db, 0x1da22a8955, 0x28fcae34d9, 0x1e5df726f7, 0x3bf9edb8c9, 0x3567633c37, 0x4088ee858b, 0xa0ff99d31, 0x2b203e7277, 0x28a1ba23d5, 0x4124655017, 0xe8faef8b, 0x2ad7aef5a9, 0x3cc482b927]
def orderChunk031 : Array Nat := #[0x2bedc93961, 0x30cdc57cb, 0x40c9e6f3b1, 0x24794f62b5, 0x24c5fcbae5, 0x3f27951c01, 0x1bbfb2a86f, 0xe3b147edd, 0x2db1a8a54b, 0x2f297371f9, 0x3fb4955977, 0x10048256db, 0x3dbb27e135, 0x234e030b17, 0x1c41d97887, 0x33bce60885, 0xa356ac301, 0x105cd736b7, 0x1e5f741e81, 0xbdc7c6a59, 0x14b8c0db2d, 0x11a66b257b, 0x416a01e8b5, 0x1529a4d443, 0x442977ef3, 0x30d7701a45, 0x334a86972d, 0x19c795d27f, 0x3742c9cdb7, 0x1a34188929, 0x1f726c2393, 0x2ed2c39d4d]
def orderChunk032 : Array Nat := #[0x22e470d751, 0x2d95c3673f, 0x2fc5007d29, 0x24a59877d5, 0x2bf1e7b4af, 0x418f1ca531, 0x35c71c045b, 0x40721aa41b, 0xc74958451, 0x328f450c33, 0x728d922d9, 0x2915b01af1, 0x235f286801, 0xee4d7500d, 0x17056030f3, 0x169609cd59, 0x2b255ed8af, 0x3f2fe6bf4f, 0x39a9ced889, 0x3e52e49905, 0x25f797fa87, 0x40ca3a2eff, 0x2f3891dbdf, 0x3a0dbd7643, 0x2ee4ef8c6b, 0x2d83c551f1, 0x441142af9, 0x102027aeef, 0x10753a422b, 0x370c3896cf, 0xe51364ed5, 0x2a6b5c815]
def orderChunk033 : Array Nat := #[0xc98046f29, 0x391b75cd31, 0x224f16f69, 0x22f46a9b79, 0x1b68a0042d, 0x5cdc58983, 0x1e571952fb, 0x503ee60cb, 0x509e495c7, 0x276e0c34d9, 0x1bb5944b59, 0x3867b0dff7, 0x11895ccb3d, 0x31b6794059, 0x5bb8f683d, 0x218a3fbcf3, 0x319e0ee20d, 0x1eca98e539, 0x5cc25a6f3, 0x79596f275, 0x10ed14cbf9, 0x37faa201e3, 0x102352a98f, 0xa1203e451, 0x14c400e14f, 0xff666491d, 0x11e855ecd7, 0xf94a1d21, 0x3ea61ffcbd, 0x445f5a471, 0x3fb246cf57, 0x24643aa885]
def orderChunk034 : Array Nat := #[0x3a77351b17, 0x192f57bd89, 0x45ce59669, 0x1e5b421e5d, 0x2f1fbf6a2d, 0x27214d1159, 0x3e0ed72453, 0x54e7bfe19, 0x12a8ad4615, 0x675749f7f, 0x2035b10625, 0x390efc3bad, 0x17bc092b39, 0x25b34299f5, 0x788d29fe9, 0x2b4d11942d, 0x381e6f409f, 0x25854e043, 0x3c94210211, 0x523209423, 0x1e57a3d75f, 0x23d249e463, 0xa20450c9d, 0xe38442a73, 0x41160a963, 0x298a4adf81, 0x1d24d028a7, 0x303488ad83, 0x343bcfa0d9, 0x80c69bfd1, 0xce96539b1, 0x2a6478e97d]
def orderChunk035 : Array Nat := #[0x1dd3ac0e8b, 0x118dfcab63, 0x1845ee577, 0x1d4b93300b, 0x1f30bc7ed9, 0x1f43ddfa1f, 0x3dc3f71079, 0x403dde5599, 0x2325a93f5b, 0x2c95584019, 0x1cb8af93f1, 0x2a2a34fe73, 0x11c8b8ef41, 0x3592c43651, 0x372dbb99d7, 0x2f82fbf42b, 0x368851a5ef, 0x11cb34495f, 0x2c6d091313, 0x1e88aa26dd, 0x79beab607, 0x2a7b1dabeb, 0x3974723f4b, 0x7ba879337, 0x2b6c2f64bb, 0x15c2f9939f, 0x230689593, 0xf860d4f4f, 0xb500d6811, 0x2be069668d, 0x12f7afc4a9, 0x15645dca81]
def orderChunk036 : Array Nat := #[0xb30f61d97, 0x311cb7c7c9, 0xa33a59bc7, 0x40ef0a4f2b, 0x2720965969, 0x3cbec455ef, 0x3566270a0b, 0x10ed4644c7, 0x462eb8235, 0x384e9c6dc9, 0x1c1fcf07a7, 0x7ea3ca54f, 0x577c67533, 0x33497d2f4f, 0x93b33580d, 0x37a10e9b73, 0x3c98c46bc3, 0x1b3bab66fb, 0x239195ae25, 0x218ebe5e65, 0x3329d2b8ef, 0x1196f4cd4f, 0x3effdffa2d, 0x1b95f24f8f, 0x21da5d2c6b, 0x379a779c8d, 0x4165fd75ef, 0x23bc7b2bd3, 0x5cb8e33bd, 0x3dd8502803, 0x2d3ef00c8d, 0x9caeee903]
def orderChunk037 : Array Nat := #[0xb54115d4b, 0x2fef43b493, 0x2c8221cf97, 0x1febd9dea5, 0xe01495b83, 0x164202f2ad, 0x3df05e3d09, 0xb429e78a5, 0x37320912e9, 0x3a0e144c43, 0x14cc8943b1, 0x15d094511b, 0x1c4b7d697f, 0xf5773654d, 0x2c5d4f5559, 0xa0f0161e3]

def orderWords : Array Nat := wordArray [orderChunk000, orderChunk001, orderChunk002, orderChunk003, orderChunk004, orderChunk005, orderChunk006, orderChunk007, orderChunk008, orderChunk009, orderChunk010, orderChunk011, orderChunk012, orderChunk013, orderChunk014, orderChunk015, orderChunk016, orderChunk017, orderChunk018, orderChunk019, orderChunk020, orderChunk021, orderChunk022, orderChunk023, orderChunk024, orderChunk025, orderChunk026, orderChunk027, orderChunk028, orderChunk029, orderChunk030, orderChunk031, orderChunk032, orderChunk033, orderChunk034, orderChunk035, orderChunk036, orderChunk037]
def orders : Array (List Nat) := orderWords.map (digits 11 11)
def orderAt (i : Nat) : List Nat := (orderWords[i]?.map (digits 11 11)).getD []

end E19Data
end

/- E19PaletteWord -/
section

namespace E19Data
open EFL11.Cyclic EFL11.PaletteCheck

def wordOK (d w : Nat) : Bool :=
  let witness := witnessWord d w
  paletteOK (stateWord d w) (orderAt witness.1) witness.2

theorem wordOK_sound (d w : Nat) (h : wordOK d w = true) :
    hasPalette (decodeState (stateWord d w)) :=
  paletteOK_sound _ _ _ h

theorem words_sound (d : Nat) (ws : Array Nat)
    (hc : ws.toList.all (wordOK d) = true) :
    ∀ s ∈ stateArray d ws, hasPalette (decodeState s) := by
  intro s hs
  change s ∈ ws.map (stateWord d) at hs
  obtain ⟨w, hw, rfl⟩ := Array.mem_map.mp hs
  apply wordOK_sound
  exact List.all_eq_true.mp hc w (by simpa using hw)

end E19Data
end

/- E19Layer00 -/
section

namespace E19Data

def words00_000 : Array Nat := #[0x0]

def blocks00 : List (Array Nat) := [words00_000]
def words00 : Array Nat := wordArray blocks00
def states00 : Array E19Enum.State := stateArray 0 words00
def witnesses00 : Array (Nat × List Nat) := witnessArray 0 words00

end E19Data
end

/- E19Palette00_000 -/
section

namespace E19Data

set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
theorem words00_000_ok : words00_000.toList.all (wordOK 0) = true := by decide +kernel

end E19Data
end

/- E19PaletteLayer00 -/
section

namespace E19Data

theorem words00_all_ok : words00.toList.all (wordOK 0) = true := by
  simp only [words00, wordArray, blocks00, List.toList_toArray,
    List.flatMap_cons, List.flatMap_nil, List.all_append, List.all_nil,
    words00_000_ok] <;> rfl

end E19Data
end

/- E19Layer01 -/
section

namespace E19Data

def words01_000 : Array Nat := #[0x527]

def blocks01 : List (Array Nat) := [words01_000]
def words01 : Array Nat := wordArray blocks01
def states01 : Array E19Enum.State := stateArray 1 words01
def witnesses01 : Array (Nat × List Nat) := witnessArray 1 words01

end E19Data
end

/- E19Palette01_000 -/
section

namespace E19Data

set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
theorem words01_000_ok : words01_000.toList.all (wordOK 1) = true := by decide +kernel

end E19Data
end

/- E19PaletteLayer01 -/
section

namespace E19Data

theorem words01_all_ok : words01.toList.all (wordOK 1) = true := by
  simp only [words01, wordArray, blocks01, List.toList_toArray,
    List.flatMap_cons, List.flatMap_nil, List.all_append, List.all_nil,
    words01_000_ok] <;> rfl

end E19Data
end

/- E19Layer02 -/
section

namespace E19Data

def words02_000 : Array Nat := #[0x20d163, 0x6b9802]

def blocks02 : List (Array Nat) := [words02_000]
def words02 : Array Nat := wordArray blocks02
def states02 : Array E19Enum.State := stateArray 2 words02
def witnesses02 : Array (Nat × List Nat) := witnessArray 2 words02

end E19Data
end

/- E19Palette02_000 -/
section

namespace E19Data

set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
theorem words02_000_ok : words02_000.toList.all (wordOK 2) = true := by decide +kernel

end E19Data
end

/- E19PaletteLayer02 -/
section

namespace E19Data

theorem words02_all_ok : words02.toList.all (wordOK 2) = true := by
  simp only [words02, wordArray, blocks02, List.toList_toArray,
    List.flatMap_cons, List.flatMap_nil, List.all_append, List.all_nil,
    words02_000_ok] <;> rfl

end E19Data
end

/- E19Layer03 -/
section

namespace E19Data

def words03_000 : Array Nat := #[0x341b601cfd, 0x41436d3c03, 0x212c008b6f, 0x2e0510c63, 0xb2790a30d]

def blocks03 : List (Array Nat) := [words03_000]
def words03 : Array Nat := wordArray blocks03
def states03 : Array E19Enum.State := stateArray 3 words03
def witnesses03 : Array (Nat × List Nat) := witnessArray 3 words03

end E19Data
end

/- E19Palette03_000 -/
section

namespace E19Data

set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
theorem words03_000_ok : words03_000.toList.all (wordOK 3) = true := by decide +kernel

end E19Data
end

/- E19PaletteLayer03 -/
section

namespace E19Data

theorem words03_all_ok : words03.toList.all (wordOK 3) = true := by
  simp only [words03, wordArray, blocks03, List.toList_toArray,
    List.flatMap_cons, List.flatMap_nil, List.all_append, List.all_nil,
    words03_000_ok] <;> rfl

end E19Data
end

/- E19Layer04 -/
section

namespace E19Data

def words04_000 : Array Nat := #[0xebc91bcddf81, 0x12c70dfe40304, 0xe2b98aafe066, 0x70010745fa2d, 0x140ab22f6af5f, 0xd6de22414d2a, 0x8f8ae8beaf1f, 0x4f64948d6277, 0x3ea815512984, 0x300be1962784, 0x677c62cecb72, 0x321a3b009ad8, 0x6c22f8ee1aa8, 0x30a228fe992, 0xe5de691cea2]

def blocks04 : List (Array Nat) := [words04_000]
def words04 : Array Nat := wordArray blocks04
def states04 : Array E19Enum.State := stateArray 4 words04
def witnesses04 : Array (Nat × List Nat) := witnessArray 4 words04

end E19Data
end

/- E19Palette04_000 -/
section

namespace E19Data

set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
theorem words04_000_ok : words04_000.toList.all (wordOK 4) = true := by decide +kernel

end E19Data
end

/- E19PaletteLayer04 -/
section

namespace E19Data

theorem words04_all_ok : words04.toList.all (wordOK 4) = true := by
  simp only [words04, wordArray, blocks04, List.toList_toArray,
    List.flatMap_cons, List.flatMap_nil, List.all_append, List.all_nil,
    words04_000_ok] <;> rfl

end E19Data
end

/- E19Layer05 -/
section

namespace E19Data

def words05_000 : Array Nat := #[0x3ff52aa94411a2e, 0x74fa7a98757b4b5, 0x7574fbefd3c0e0f, 0x3f770bc58c5ff43, 0xa4d73ba5139f981, 0xfc447d1b73a016, 0x24e10312980ddcd, 0x234833b3eadd4b8, 0x4990c51331af8f0, 0x89bdd7ee884991c, 0x499a05d99eac399, 0x1902773386f3d4e, 0x37c035660924378, 0x158c33ba66d093, 0x162dbc7fc5a467b, 0x937e31cc2e230af, 0x31fd2e438336a9e, 0x753ab333b9cbed8, 0x293dc185d4135d1, 0x2940ae966ad119, 0x64aa4fd6afc956, 0x3afff62535b5ca8, 0x2599e876774638, 0x79b87d56221703, 0x6f24c56ad918f59, 0x1f8c96787cb6c66, 0x1fa7d500ea10b0a, 0x1bc6da0ed356f99, 0x23339c488501cf0, 0x1571655077dbb6, 0x28a6bd88ea5f14, 0xcddc2fb2288a54]
def words05_001 : Array Nat := #[0x4feb291e76af6b7, 0x14a7822895a5f20, 0x4d0a73fcee8cac5, 0x230ae84e4e9be21, 0x1450d1a9fe6f65a, 0x158c892701b0d6, 0xebcac9fdc1d06f, 0x6826d1337b27d1, 0x83511ac0ff6533, 0x2f0395e3891fb9, 0x281eb4bfb50df9, 0x29393a9ba89491]

def blocks05 : List (Array Nat) := [words05_000, words05_001]
def words05 : Array Nat := wordArray blocks05
def states05 : Array E19Enum.State := stateArray 5 words05
def witnesses05 : Array (Nat × List Nat) := witnessArray 5 words05

end E19Data
end

/- E19Palette05_000 -/
section

namespace E19Data

set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
theorem words05_000_ok : words05_000.toList.all (wordOK 5) = true := by decide +kernel

end E19Data
end

/- E19Palette05_001 -/
section

namespace E19Data

set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
theorem words05_001_ok : words05_001.toList.all (wordOK 5) = true := by decide +kernel

end E19Data
end

/- E19PaletteLayer05 -/
section

namespace E19Data

theorem words05_all_ok : words05.toList.all (wordOK 5) = true := by
  simp only [words05, wordArray, blocks05, List.toList_toArray,
    List.flatMap_cons, List.flatMap_nil, List.all_append, List.all_nil,
    words05_000_ok, words05_001_ok] <;> rfl

end E19Data
end

/- E19Layer06 -/
section

namespace E19Data

def words06_000 : Array Nat := #[0x98c6cfd86080c1be, 0xd3bfdcbb481e27ffa, 0x1c48201e96312372b4, 0xd08e61507378bd36f, 0x14d51d8ed35089c47, 0x3c8f39b1d957389a0a, 0x324e7154403bf44910, 0x315c24732dfaeeb9dd, 0x7d8185048313e2825, 0x1a88e8043b498ceb39, 0x87b8aba922bc65ed0d, 0x18002d98f44b3fa80b, 0x4058e0c7c39a52ec5, 0x153a8c107d65066513, 0x53475d631624a959f, 0x10b6321b93f0cc1e24, 0xd205edaa1867e2aad, 0x190589c241a2d20357, 0x1892cd9400b20a2aa5, 0x6fed00d133d39b748f, 0x5e1fb2fefb74e76093, 0x1452f39187350de03f, 0x221f1e6846726522cd, 0x16a0c889029b1db2e6, 0x35ccdcce39bebca7bc, 0x1117e6686d26370642, 0x244b7c06e86a95b6bc, 0xb178f1b3b1987acda, 0x91060bdfc73c6f4eb, 0xfb1807f9f8a22ff51, 0x14d4f68ede1b84db0, 0x37291716b9cf56bd7]
def words06_001 : Array Nat := #[0x32cfdfc968abaa7de, 0x209a866d631e446bbb, 0x2012d2a0574322eee, 0x542460f53dd1d5868, 0x5944694c13e02bea3, 0x2b400f3ab7d744041, 0x543e695af46a9d1c0, 0xd343af4aa0d353ea6, 0x1179e1e422b1133e8, 0x32d3d131babc8c0cb, 0x388410a075f798e2a, 0x3aa20af85208be8fab, 0x2cb78e4d7fe34b8d0b, 0x324e712f8b91680984, 0xdca0f93d488a1b9f1, 0x332cc391bfb5470347, 0x9cb40ec26e6f623bf, 0x16a51ee228d078b2bc, 0x1b7921aa948d8a5a27, 0x21c11a7d798a0ee7dd, 0x2aa93d62a4be9d731, 0xaee123e9fc0958b78, 0x1c4e0b4e5c46c40c0d, 0x1a88ebd10b91f75428, 0xbfda2e48417eb2ae4, 0xceb11c8ee074b451a, 0xef145c37e9fc3701, 0xdd8f81cfd21e65db2, 0x2b8d4007e630439e18, 0x14a9185291563a172a, 0xc10d67388a8e9db33, 0x36924344d2d647bebe]
def words06_002 : Array Nat := #[0x18d4e0d23c3f7dfe09, 0x4d15f63522e5787698, 0xf00c7c240e9d8dec, 0x7d4463c27f45bc9ab, 0x98c6f48d0b0d017d, 0x11c7147a49a9cd488, 0x1244452a824344378, 0x1654fc2de55427e039, 0xb07ddc30716b9a099, 0x2d2241bcd5dfd77f1, 0x375fb5ad4a55160ba, 0x14d0700899ef8ae09, 0xb635a629a74536112, 0x16244d27559091018e, 0x20ef46dd501dd5477, 0x53190c44eb6006b08, 0xe5e1c99c2c39ed641, 0x33d665ba751fd2c49, 0x982601b40a5554be, 0x2c9b6ee0637aef16a, 0x2f6ae1e656a82a961, 0xa9f05c6f1580cfac5, 0x2c36d65c4c5d7eeed, 0xe2fb7552e948e2df, 0x111926dd2b34662a8d, 0x20e1b34a7b441ae00, 0xd3bfdcbb481e2802d, 0xd58baa43a117f01b1, 0x104e1aaeb9a92b7f76, 0x14997b6a9f66627d5, 0xe95b2e3e5ca0e2650, 0x20699ad2c45de80c52]
def words06_003 : Array Nat := #[0x6dfb9507cd6597d74, 0x11382f93f3b5f31002, 0x9d4c8c21ae3ba111, 0x921c61b8685e35e08, 0x5755b19691ca386ad7, 0x8fa6fa0f4077d1c5, 0x42c09a9bde58f4249, 0x42c68f0961dde872c, 0xca66d47174760f886, 0xd35ee30e65336d7ce, 0xc50b28d27efc0c08e, 0x4c64569dbd59dd97b, 0x257d889e6baf40dd2a, 0x2a7ed9b1d5360d7ebb, 0x671ac2ac68fa2fc9d, 0xf15a90803bf113edb, 0xb034f918dc468c446, 0xa950b931e4ebfb4a5, 0xbfa6f0431e5d9dd6, 0x90aff23e0d9a7b23, 0xcd641733b90ff570, 0xeec1c60f2a49670e, 0x47c176e871464b40f, 0x42e2e192677fb3e6a, 0x11bb5bca980afceb2, 0x98765f7c630a832c, 0xef4452b9f94e57ce, 0x546fb2f2f5e6e15ab, 0x4d801bd6b74816c60, 0x14d5222568a211bbc, 0x12444775ccec0832e, 0x20354e536f0b31d67]
def words06_004 : Array Nat := #[0x58b852a230c1c6725, 0x3fd961586ba972414, 0x8fd4ef06ca24f066, 0x3ae282a6cf8d3dbf, 0xbdc2f386ab2dc87c, 0x5b078a23b9e3ab092, 0xde28a7ee7b965898, 0x752f60a52e9bf3e48, 0x11c7159feefe2f479, 0x11c7a06cd8b638737, 0x3d98a5253f406c83a, 0x196d20c95b25a6f065, 0x5b1b985a9291b7d6e, 0x688346a4deea05fb2, 0x11c813216d96ff562, 0x1244cb60d6b2062fc, 0x987c2dd86d969bb0, 0x9863bc3060084fd9, 0x8fff3afe3393d5d9, 0x212e06355bd925e20, 0xeb7d11e5806f8a2b, 0x2171f01b0bee5638d, 0x146f185b4a4b100c15, 0x3fd7fee7dccf2c692, 0x3d59a901f8b6ab961, 0x3a3153de0efcf9831, 0x3969ca1ccf037f5e1, 0xf34d3e759b56f02c, 0x35af17506c1476b9d]

def blocks06 : List (Array Nat) := [words06_000, words06_001, words06_002, words06_003, words06_004]
def words06 : Array Nat := wordArray blocks06
def states06 : Array E19Enum.State := stateArray 6 words06
def witnesses06 : Array (Nat × List Nat) := witnessArray 6 words06

end E19Data
end

/- E19Palette06_000 -/
section

namespace E19Data

set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
theorem words06_000_ok : words06_000.toList.all (wordOK 6) = true := by decide +kernel

end E19Data
end

/- E19Palette06_001 -/
section

namespace E19Data

set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
theorem words06_001_ok : words06_001.toList.all (wordOK 6) = true := by decide +kernel

end E19Data
end

/- E19Palette06_002 -/
section

namespace E19Data

set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
theorem words06_002_ok : words06_002.toList.all (wordOK 6) = true := by decide +kernel

end E19Data
end

/- E19Palette06_003 -/
section

namespace E19Data

set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
theorem words06_003_ok : words06_003.toList.all (wordOK 6) = true := by decide +kernel

end E19Data
end

/- E19Palette06_004 -/
section

namespace E19Data

set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
theorem words06_004_ok : words06_004.toList.all (wordOK 6) = true := by decide +kernel

end E19Data
end

/- E19PaletteLayer06 -/
section

namespace E19Data

theorem words06_all_ok : words06.toList.all (wordOK 6) = true := by
  simp only [words06, wordArray, blocks06, List.toList_toArray,
    List.flatMap_cons, List.flatMap_nil, List.all_append, List.all_nil,
    words06_000_ok, words06_001_ok, words06_002_ok, words06_003_ok, words06_004_ok] <;> rfl

end E19Data
end

/- E19Hints -/
section

namespace E19Data

private def hint00 : Array Nat := #[]
private def hint01 : Array Nat := #[]
private def hint02 : Array Nat := #[]
private def hint03 : Array Nat := #[]
private def hint04 : Array Nat := #[]
private def hint05 : Array Nat := #[5664769]
private def hint06 : Array Nat := #[20790273, 20890625, 20923394, 24247297]
private def hint07 : Array Nat := #[66129921, 73570305, 77600769, 88110081, 89924609, 89947137, 89948161, 90116097, 90117121, 91835393, 96898049]
private def hint08 : Array Nat := #[25377793, 36042753, 38246401, 38415361, 54416396, 111735809, 112219137, 112779275, 132152321, 132341771, 195489793, 196781067, 250911758, 251420673, 259920907, 282691585, 282729473, 282779649, 282846219, 282860545, 282898433, 282918913, 282948609, 292385793, 293537793, 312247297, 312267777, 314965003, 318197762, 318218241, 323268609, 323612673, 323782657, 324789250, 325303298, 325472258, 327336962, 338535432, 340881409]
private def hint09 : Array Nat := #[3659787, 56287243, 65601547, 68347915, 69466114, 69487639, 69488641, 69494796, 69620737, 69656577, 69663745, 69671937, 79458315, 81013761, 81794049, 119481345, 140761089, 148731915, 148900865, 150590465, 153095169, 153434113, 156812289, 208346113, 231007244, 231186433, 239602689, 301513729, 306238475, 311623681, 313783297, 367908875, 394909697, 423590913, 424276993, 425525249, 524289025, 524307457, 524318721, 524355585, 524418049, 526833665, 529030145, 529199105, 529537025, 529690625, 529859585, 530366465, 532747265, 539843585, 540688385, 569587713, 571439105, 572443649, 581737473, 581906433, 598458369, 598627339, 598796289, 598965260, 599303169, 599810049, 605723649, 617726977, 627527681, 634784769, 638499841, 638668801, 638855169, 680453121, 731098115, 732111873, 732618754, 740897796, 758125569, 758294529, 812028929, 821828609, 823855115, 850055169, 850224129, 861903874, 863048705, 881473539, 881980418, 882478081, 882647043, 884690945, 884710412, 895905793, 896074754, 896243713, 896254977, 896285697, 897597448, 900139009, 909932545, 916858885, 923044865, 923089921, 934739969, 934908933, 935077890, 938457089, 938626052, 938795012, 938963970, 940858401, 943011842, 943180801, 943349762, 943518725, 943687684, 943856647, 948080641, 948249609, 948587524, 949094402, 949263369, 949939205, 950108167, 956565515, 961101825, 962959362, 968229899, 970337281, 970343435, 970351627, 970380332, 970388491, 970417196, 970445826, 971285516]
private def hint10 : Array Nat := #[23757825, 23842817, 23849985, 23868417, 23922689, 23923713, 23948289, 23967745, 72027137, 72052737, 85872651, 85884939, 85937164, 116333579, 226802689, 249097217, 272644108, 287796225, 367533061, 367702017, 395214849, 408900609, 416535553, 473982977, 576202753, 584453121, 624748555, 626957314, 631611404, 668325921, 677897217, 694027275, 721814529, 721983489, 813795339, 831390721, 920878081, 926155787, 926246913, 926415877, 926584839, 927090691, 927259653, 927428611, 927766529, 927935505, 927981569, 927982593, 928032769, 928041985, 928105478, 928274441, 928612358, 929119238, 929288210, 929457159, 929795073, 962742275, 963587076, 963756036, 963924996, 964600833, 964769800, 964938756, 972204034, 972710914, 974569473, 974738438, 976090115, 976259075, 976428040, 984920065, 985426945, 1011278849, 1014658049, 1021708290, 1027790861, 1027959820, 1034711047, 1034880002, 1035048967, 1035217923, 1035386885, 1035555847, 1035893769, 1036062721, 1036231690, 1036738562, 1036907530, 1037076484, 1037414401, 1037583370, 1037752330, 1037921290, 1038090245, 1038259203, 1038428161, 1038597121, 1038766085, 1038935041, 1039104003, 1039272965, 1039441923, 1039610889, 1039779850, 1039948803, 1040117764, 1040286730, 1040455681, 1040624650, 1040793610, 1040962570, 1041131523, 1041469450, 1041638407, 1041807370, 1041976330, 1042145287, 1042314248, 1042483205, 1042821125, 1043328003, 1043496970, 1043665925, 1043834881, 1044003843, 1044172802, 1044341768, 1044510723, 1044679683, 1044848641, 1045017603, 1045186580, 1045693447, 1045862404, 1046200330, 1046369288, 1046538248, 1046707203, 1047552007, 1048058883, 1048227846, 1048396802, 1048565761, 1048734725, 1048903681, 1049072641, 1049241603, 1049410570, 1050255366, 1050424326, 1050593290, 1051100162, 1051438088, 1051607041, 1051776001, 1051944964, 1058372609, 1159813121, 1164480513, 1164649477, 1164810250, 1164979203, 1165148168, 1165317130, 1165486085, 1165992961, 1166330889, 1166837767, 1167006730, 1167344649, 1167513602, 1167851522, 1168020484, 1168189445, 1168358406, 1170385923, 1170554881, 1170723850, 1170892803, 1171061762, 1171230723, 1171399681, 1171568643, 1171737604, 1171906562, 1172075526, 1172413443, 1174440964, 1174609921, 1174778881, 1174947846, 1175454727, 1175792645, 1175961607, 1181883393, 1182052359, 1182213132, 1182382088, 1182551041, 1182720003, 1183226885, 1183395844, 1183564804, 1183902730, 1185085446, 1185254406, 1185423364, 1185592329, 1185930243, 1186944008, 1189140481, 1189309443, 1189647363, 1189816326, 1189985286, 1195729921, 1195898884, 1196067844, 1196236803, 1199784963, 1203444737, 1204557825, 1223866369, 1234889729, 1238323201, 1251665921, 1252343809, 1274011649, 1284775937, 1284796417, 1284833281, 1329377288, 1329546247, 1334297601, 1335628801, 1335696395, 1335725057, 1336481793, 1337542657, 1365028865, 1410647041, 1410816006, 1410984964, 1412269057, 1412304897, 1415892993, 1424163848, 1424332807, 1434816513, 1474871297, 1534844929, 1561537537, 1685253121, 1692555275, 1706838017, 1729817611, 1734724609, 1735907329, 1768784897, 1778142219, 1783617547, 1785416705, 1841519627, 1898296321, 1902018561, 1902535681, 1908577281, 1908915201, 1908941825, 1908945921, 1918960641, 1918961665, 1930587137, 1932107778, 1945623553, 1953015809, 1953125377, 1961011201, 1961287724, 1961302027, 1963320321, 1963321355]
private def hint11 : Array Nat := #[741377, 25545729, 25883649, 38089729, 40285185, 64778241, 64779265, 112216065, 115609601, 115780610, 142970891, 152612865, 192142337, 204491777, 208545793, 210258945, 212286465, 287473665, 289839105, 295752705, 304501761, 352967691, 420249601, 482118657, 482283532, 482287617, 482396172, 482456577, 482578566, 482747404, 482916364, 483301377, 484775045, 484944005, 522285068, 522792542, 557919233, 597646338, 597815309, 597984258, 679624705, 800061441, 822715393, 964427777, 969328641, 979298305, 979635201, 1004134401, 1019002881, 1061071873, 1061104641, 1061123073, 1061141505, 1061180427, 1061749761, 1062831105, 1064899585, 1066756097, 1066867723, 1069691905, 1094528001, 1105002497, 1105509377, 1106693121, 1113452545, 1124941825, 1125110785, 1132207105, 1156536321, 1163126785, 1171911681, 1175459841, 1201482753, 1218038785, 1249664001, 1311192065, 1315713036, 1315734529, 1319413761, 1343575041, 1414618113, 1431939436, 1432158209, 1465395201, 1580859393, 1584509963, 1614416897, 1616964609, 1617458297, 1620005889, 1620174849, 1695851521, 1793035265, 1950812161, 1951150081, 1951158273, 1953346561, 1954360321, 1980213249, 1980278785, 1980300299, 1980343307, 1980395521, 1980408833, 1980564481, 1980577793, 1992038401, 2002379777, 2002886657, 2002906113, 2002934796, 2019929099, 2043933697, 2101198849, 2108963841, 2113757185, 2113806337, 2137512961, 2147819521, 2157619201, 2177052673, 2193947649, 2194116609, 2224476161, 2246327297, 2273806337, 2274040833, 2284005377, 2287323147, 2293067787, 2294250507, 2299121676, 2299459585, 2307000332, 2307169281, 2309794817, 2310470667, 2314885121, 2327764993, 2329300993, 2329454593, 2336719873, 2338750465, 2359191553, 2369688577, 2371193857, 2375940097, 2376109057, 2378812417, 2393687041, 2398065665, 2398234625, 2398910486, 2451120140, 2451627019, 2451795979, 2466157569, 2472240139, 2473253899, 2482546689, 2503835649, 2504004609, 2524102657, 2524440577, 2524609537, 2524947457, 2543870977, 2573627393, 2587014145, 2587734017, 2587857921, 2590886913, 2595956737, 2596639745, 2601356289, 2602382337, 2603735041, 2604242945]
private def hint12 : Array Nat := #[64060417, 85252097, 123774977, 151248897, 151302145, 151308289, 151474177, 152094721, 152146945, 152150027, 152197121, 152535041, 152656908, 154807297, 155019265, 155864066, 156708865, 163075073, 175416321, 186914817, 187411457, 187580417, 188245003, 194672641, 197713921, 200420353, 205486081, 231154689, 246192139, 250774529, 254809099, 255315979, 257026049, 267312129, 270033921, 276109313, 277806081, 280847361, 301536257, 301705217, 314314753, 315053057, 320231425, 322251777, 342108161, 342277122, 345296897, 348359681, 350635009, 350770177, 350803979, 350849025, 351452161, 351479809, 351648769, 351797249, 351817740, 377841665, 399268865, 407415809, 411059201, 413063169, 446077953, 454181889, 471916545, 471922689, 472016897, 475327489, 479179787, 517402756, 517689356, 517858316, 518055938, 518056961, 518062081, 518077442, 518084609, 518091777, 518196236, 518365548, 518534156, 518703105, 554882049, 557247489, 569248769, 614700044, 625351681, 702379010, 704406529, 737352705, 885207041, 919349382, 919518220, 919687180, 920020993, 920025100, 920058881, 920194181, 920363141, 949072897, 960393217, 974941196, 975110750, 1017000961, 1044214786, 1044383757, 1044552706, 1047394305, 1079854081, 1080340481, 1080353793, 1080685579, 1081022486, 1082213387, 1082382337, 1082551297, 1139990529, 1140336641, 1141849089, 1177657345, 1243717633, 1262514177, 1271431179, 1277508609, 1287815169, 1318403073, 1320762370, 1345261570, 1351344130, 1351345153, 1361989633, 1363848193, 1392062465, 1478577153, 1486851073, 1581974529, 1591268353, 1622019073, 1625398273, 1628777483, 1644659713, 1685378049, 1687573505, 1704306689, 1720357889, 1720368129, 1759214593, 1761753089, 1770871820, 1771040769, 1776957804, 1777295361, 1780168715, 1780672513, 1799430145, 1800950905, 1822104577, 1822273537, 1822571521, 1823085590, 1823254550, 1823923201, 1824261121, 1926147073, 1951234049, 1957908481, 1965385729, 1965554689, 1973682187, 1974218753, 1983426561, 2029094913, 2029914113, 2036354049, 2077223947, 2078225420, 2078563329, 2078901259, 2083137547, 2086572033, 2098496513, 2103608321, 2110679041, 2113707009, 2115403787, 2115904513, 2116417547, 2116586507, 2116748289, 2121824257, 2122162178, 2126035969, 2127899649, 2129596417, 2145846273, 2146979972, 2146981900, 2147014668, 2147017850, 2147051521, 2147054604, 2147139597, 2147739659, 2148409346, 2150238209]
private def hint13 : Array Nat := #[52461569, 65984513, 88111105, 88117249, 122549249, 122718209, 125590529, 126295062, 126324737, 128084993, 128631809, 129307649, 132855809, 133024769, 137241601, 157154305, 195194881, 195701761, 198236161, 198743042, 211246081, 212597762, 213104641, 213273601, 228648963, 229677057, 233849857, 233928705, 247572481, 263088129, 284715009, 285052929, 287756289, 288968705, 328982529, 344019990, 372397057, 372473857, 376313857, 384739329, 405349377, 446269441, 461814785, 464150529, 468911105, 548468738, 548469761, 548474881, 548490242, 548497409, 548504577, 614517761, 620103682, 620441601, 640411682, 720998411, 728901633, 729122817, 733794305, 760832002, 769618957, 769692683, 785041410, 797876257, 797998081, 799180801, 801562625, 802745345, 802951169, 812207105, 812243970, 812581890, 815070209, 822844417, 846329857, 850883585, 852066305, 894982145, 901233665, 917622785, 918974465, 923536395, 937774103, 938112012, 941789185, 1037939713, 1039131649, 1046881291, 1046882326, 1046883329]
private def hint14 : Array Nat := #[7479301, 7817217, 8662020, 8830980, 12715009, 13052930, 13221894, 14104577, 14611457, 15737857, 18122760, 18123784, 18291720, 18292739, 18461705, 18629634, 18630657, 18798596, 18799620, 22353921, 24037377, 56653825, 56991745, 57160705, 65946625, 76047362, 95677442, 97198081, 98211841, 99563521, 116811777, 119501825, 122037259, 152107016, 156506114, 171398146, 173867012, 173868035, 174035971, 174036994, 174204934, 174205953, 174373891, 174374913, 175050754, 175219713, 178091013, 178092039, 178259969, 178428932, 178429959, 178598917, 178767878, 178936841, 179105801, 179274760, 179443715, 179612681, 179781641, 179950598, 180119560, 180288515, 180457481, 180626435, 180795401, 180964355, 181133317, 184005639, 184174593, 185188354, 185357315, 185526277, 185695234, 185864200, 186033157, 186202118, 186371075, 186877954, 187046913, 205463557, 205632515, 205801474, 205970434, 206477313, 206550018, 206646274, 206815233, 207322113, 207997954, 209011713, 209180676, 209253378, 209518594, 209591298, 210363396, 210532359, 210870279, 211039235, 211208201, 212390919, 212559874, 213066753, 213235713, 213404673, 213573641, 213742593, 213911553, 214080518, 214322177, 214587393, 214756359, 215263235, 216277000, 216445956, 216614915, 216783879, 219318274, 219487234, 222351364, 222520324, 222689289, 222858244, 223365125, 223534086, 223703046, 223872002, 224040965, 224209928, 224378887, 224547849, 224716807, 224885765, 225054729, 225223686, 225392641, 225561605, 225730566, 225899525, 226068486, 226406408, 226575369, 226744326, 226913289, 227082249, 227251206, 227589122, 227758085, 227927044, 228096003, 228264965, 228602888, 228771845, 228940804, 229109767, 229278721, 229447682, 229616645, 229785605, 229954565, 230123528, 230292484, 230461445, 230799366, 230968323, 231137286, 231475202, 231644162, 231813124, 232151041, 232488966, 232657922, 232995842, 233164808, 233502724, 233671683, 233840641, 234009604, 234178565, 234347523, 234516483, 234685448, 238064641, 238740481, 238909449, 239078403, 239247362, 239416322, 239585281, 239923204, 240092164, 240261124, 240430087, 240599047, 240768004, 240936964, 241105927, 241274882, 241443842, 241612801, 242119681, 242288649, 242457605, 243133447, 243302402, 243640323, 243809282, 243978242, 244147205, 244316164, 244485121, 244992004, 245160962, 246005763, 246174725, 246343681, 246512644, 246850562, 247188485, 247357443, 247526403, 247695364, 247864329, 248033289, 248202246, 248371201, 248709129, 248878082, 249047046, 249216005, 249384967, 249891843, 250060805, 250229762, 250398727, 250905601, 251243526, 251412482, 251581442, 251750406, 252088325, 252426249, 252595206, 252764166, 253445122, 258174987, 258344961, 265779201, 275940353]
private def hint15 : Array Nat := #[1725451, 1727510, 1729548, 1730561, 1732619, 1848343, 1849355, 1851393, 1854487, 9667585, 14895105, 15064065, 28052481, 33462273, 33478668, 38033409, 39721996]
private def hint16 : Array Nat := #[197633, 366955, 861306, 1529978, 2708481, 2743418, 2744684]
private def hint17 : Array Nat := #[]

private def hints : Nat → Array Nat
  | 0 => hint00
  | 1 => hint01
  | 2 => hint02
  | 3 => hint03
  | 4 => hint04
  | 5 => hint05
  | 6 => hint06
  | 7 => hint07
  | 8 => hint08
  | 9 => hint09
  | 10 => hint10
  | 11 => hint11
  | 12 => hint12
  | 13 => hint13
  | 14 => hint14
  | 15 => hint15
  | 16 => hint16
  | 17 => hint17
  | _ => #[]

private def hintLookup (a : Array Nat) (k : Nat) : Nat → Nat → Nat → Nat
  | 0,_,_ => 0
  | f+1,lo,hi =>
    if lo < hi then
      let m := (lo+hi)/2
      let v := a[m]?.getD 0
      let j := v/1024
      if k == j then v%1024 else if k<j then hintLookup a k f lo m
      else hintLookup a k f (m+1) hi
    else 0

def hint (d row t : Nat) : Nat :=
  let a := hints d
  hintLookup a (row*165+t) 16 0 a.size

end E19Data
end

/- E19Closure00 -/
section
namespace E19Data
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem closure00 : ((List.range states00.size).all fun j =>
  E19Enum.KernelStep.rowCheck states01 (states00[j]?.getD []) (hint 0 j)) = true := by
  decide +kernel
end E19Data
end

/- E19Closure01 -/
section
namespace E19Data
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem closure01 : ((List.range states01.size).all fun j =>
  E19Enum.KernelStep.rowCheck states02 (states01[j]?.getD []) (hint 1 j)) = true := by
  decide +kernel
end E19Data
end

/- E19Closure02 -/
section
namespace E19Data
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem closure02 : ((List.range states02.size).all fun j =>
  E19Enum.KernelStep.rowCheck states03 (states02[j]?.getD []) (hint 2 j)) = true := by
  decide +kernel
end E19Data
end

/- DirectCells -/
section
namespace E19Enum.DirectCells

def pointOrder (code : Nat) : List Nat :=
  (List.range 11).map fun v => code / 11^v % 11

def verifyRow (next : Array State) (s : State) (witness : Array Nat) : Bool :=
  let used := occupied s
  (List.range 165).all fun i =>
    (used &&& pairMask i != 0) ||
      let token := witness[i]?.getD 0
      KernelStep.explicitMatch next (i::s) (pointOrder (token/16384)) (token%16384)

theorem verifyRow_sound {next : Array State} {s : State} {witness : Array Nat}
    (h : verifyRow next s witness = true) (i : Nat) (valid : allowed s i = true) :
    ∃ (p : List Nat) (row : Nat), permutationOK p = true ∧
      next[row]? = some (orderedImage p (i::s)) := by
  have hv := valid
  simp only [allowed,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hv
  have item := List.all_eq_true.mp h i (List.mem_range.mpr hv.1)
  let token := witness[i]?.getD 0
  have cert : KernelStep.explicitMatch next (i::s) (pointOrder (token/16384)) (token%16384) = true := by
    simpa [hv.2,token] using item
  exact ⟨_,_,KernelStep.explicitMatch_sound cert⟩
end E19Enum.DirectCells
end

/- DirectRows03_000 -/
section
namespace E19Data
open E19Enum.DirectCells
def W03_0 : Array Nat := #[1780727372431360,1780727431905280,1780727868047360,2630697155543040,2630776315330560,1101857792573440,1111436126863360,1181677244989440,3480635794145280,0,0,2248176736747522,2248308669726722,1485023611863042,1500987502346242,1641469738598402,3948027627356162,0,2248176816046082,2248308749025282,1485023691161602,1500987581644802,1641469817896962,3948027706654722,2248177470259202,2248309403238402,1485024345374722,1500988235857922,1641470472110082,3948028360867842,0,3184997454888962,3200961345372162,3341443581624322,0,3185103001272322,3201066891755522,3341549128007682,0,0,0,4119478746562562,0,4132249858949122,4237611536138242,0,0,2248176738058242,2248308671037442,1485023613173762,1500987503656962,1641469739909122,3948027628666882,0,2248176817356802,2248308750336002,1485023692472322,1500987582955522,1641469819207682,3948027707965442,2248177471569922,2248309404549122,1485024346685442,1500988237168642,1641470473420802,3948028362178562,0,3184997456199682,3200961346682882,3341443582935042,0,3185103002583042,3201066893066242,3341549129318402,0,0,0,4119478747873282,0,4132249860259842,4237611537448962,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2250414318141448,2269570986721288,2445173782036488,0,2250572637716488,2269729306296328,2445332101611528,0,0,0,3610168374968328,0,3629325043548168,3804927838863368,0,0,0,0,0,0,0,2250414377615368,2269571046195208,2445173841510408,0,2250572697190408,2269729365770248,2445332161085448,0,0,0,3610168434442248,0,3629325103022088,3804927898337288,0,2250414813757448,2269571482337288,2445174277652488,0,2250573133332488,2269729801912328,2445332597227528,0,0,0,3610168870584328,0,3629325539164168,3804928334479368,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem W03_0_ok : verifyRow states04 (states03[0]?.getD []) W03_0 = true := by decide +kernel
def W03_1 : Array Nat := #[2878875485061120,1125091279257603,1125092151541763,1125099347886083,2489388475596802,2489968980705282,3784205120061442,2450117305057281,4241468993617922,1125091290071043,1125092162355203,1125099358699523,2489388488212482,2489968993320962,3784205132677122,2450117317672961,4241469002629122,0,0,1554519934156805,1555390691819525,2852819609272325,2488750073364487,4117159735541765,0,1554520806440965,1555391564103685,2852820481556485,2488751381790727,4117160607825925,1554528002785285,1555398760448005,2852827677900805,2488763375697927,4117167804170245,0,2384610204631044,0,3227503622144004,2384029699522564,0,3226923117035524,0,0,0,1125091291709443,1125092163993603,1125099360337923,2489388489195522,2489968994304002,3784205133660162,2450117319147521,4241469003284482,0,0,1554519935795205,1555390693457925,2852819610910725,2488750074511367,4117159737180165,0,1554520808079365,1555391565742085,2852820483194885,2488751382937607,4117160609464325,1554528004423685,1555398762086405,2852827679539205,2488763376844807,4117167805808645,0,2384610206105604,0,3227503623618564,2384029700997124,0,3226923118510084,0,0,0,0,0,1554519952015365,1555390709678085,2852819627130885,2488750085324807,4117159753400325,0,1554520824299525,1555391581962245,2852820499415045,2488751393751047,4117160625684485,1554528020643845,1555398778306565,2852827695759365,2488763387658247,4117167822028805,0,2384610220523524,0,3227503638036484,2384029715415044,0,3226923132928004,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2426783990005769,0,3691124116275209,2426493737451529,0,3690833863720969,0,0,0,0,0,0,0,0,0,2426784644218889,0,3691124770488329,2426494391664649,0,3690834517934089,0,0,0,0,2426789441781769,0,3691129568051209,2426499189227529,0,3690839315496969,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem W03_1_ok : verifyRow states04 (states03[1]?.getD []) W03_1 = true := by decide +kernel
def W03_2 : Array Nat := #[2772600109711361,2772600169185281,2776111941795847,2776114340577287,3201010497044487,2429519207874567,1841261478297606,2467832545034247,3625940236451847,2772600172789761,2776111947202567,2776114345984007,3201010502451207,2429519213281287,1841261489111046,2467832550440967,3625940241858567,2776111986851847,2776114385633287,3201010542100487,2429519252930567,1841261588234246,2467832590090247,3625940281507847,0,2737080912527370,1965589623357450,0,2003902960517130,3162010651934730,2737076114964490,1965584825794570,0,2003898162954250,3162005854371850,2970455960043530,0,2893829285724170,0,0,0,3665610827448330,0,0,3703924164608010,2772600172953601,2776111947530247,2776114346311687,3201010502778887,2429519213608967,1841261490421766,2467832550768647,3625940242186247,2776111987179527,2776114385960967,3201010542428167,2429519253258247,1841261589544966,2467832590417927,3625940281835527,0,2737080913346570,1965589624176650,0,2003902961336330,3162010652753930,2737076115783690,1965584826613770,0,2003898163773450,3162005855191050,2970455960862730,0,2893829286543370,0,0,0,3665610828267530,0,0,3703924165427210,2776111988981767,2776114387763207,3201010544230407,2429519255060487,1841261602160646,2467832592220167,3625940283637767,0,2737080920555530,1965589631385610,0,2003902968545290,3162010659962890,2737076122992650,1965584833822730,0,2003898170982410,3162005862400010,2970455968071690,0,2893829293752330,0,0,0,3665610835476490,0,0,3703924172636170,0,2737080980029450,1965589690859530,0,2003903028019210,3162010719436810,2737076182466570,1965584893296650,0,2003898230456330,3162005921873930,2970456027545610,0,2893829353226250,0,0,0,3665610894950410,0,0,3703924232110090,0,0,0,0,0,2116343945379852,0,1963090596741132,0,0,0,2734291633356812,0,0,2772604970516492,2116339147816972,0,1963085799178252,0,0,0,2734286835793932,0,0,2772600172953612,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem W03_2_ok : verifyRow states04 (states03[2]?.getD []) W03_2 = true := by decide +kernel
def W03_3 : Array Nat := #[4240783885189122,4240783944663042,3344521435136005,3344516637573125,4119562920837125,4118982415728645,3818634830069768,3772978103173127,4159995101921287,4240783948267522,3344521444147205,3344516646584325,4119562929848325,4118982424739845,3818634842685448,3772978113986567,4159995112734727,3344521523445765,3344516725882885,4119563009146885,4118982504038405,3818634961633288,3772978213109767,4159995211857927,0,2368634320240651,2369505077903371,2891801116098569,0,4117508867276810,2368629522677771,2369500280340491,2891805913661449,0,4117516063621130,0,3664885196144649,3345317133926410,0,3665465701253129,3346187891589130,0,0,0,0,4240783948431362,3344521444802565,3344516647239685,4119562930503685,4118982425395205,3818634843668488,3772978115624967,4159995114373127,3344521524101125,3344516726538245,4119563009802245,4118982504693765,3818634962616328,3772978214748167,4159995213496327,0,2368634321715211,2369505079377931,2891801117736969,0,4117508868915210,2368629524152331,2369500281815051,2891805915299849,0,4117516065259530,0,3664885197783049,3345317135564810,0,3665465702891529,3346187893227530,0,0,0,0,3344521529507845,3344516731944965,4119563015208965,4118982510100485,3818634971627528,3772978230968327,4159995229716487,0,2368634336133131,2369505093795851,2891801133957129,0,4117508885135370,2368629538570251,2369500296232971,2891805931520009,0,4117516081479690,0,3664885214003209,3345317151784970,0,3665465719111689,3346187909447690,0,0,0,0,0,2368634474905611,2369505232568331,2891801292554249,0,4117509043732490,2368629677342731,2369500435005451,2891806090117129,0,4117516240076810,0,3664885372600329,3345317310382090,0,3665465877708809,3346188068044810,0,0,0,0,0,0,0,0,0,0,2386278820823053,0,0,2388020336148493,0,0,0,0,0,0,2386274023260173,0,0,2388015538585613,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem W03_3_ok : verifyRow states04 (states03[3]?.getD []) W03_3 = true := by decide +kernel
end E19Data
end

/- DirectRows03_001 -/
section
namespace E19Data
open E19Enum.DirectCells
def W03_4 : Array Nat := #[2534973704028164,2534973783326724,2534974437539844,2538826400972809,2770342392872970,2384306495733770,2970458335723530,2387789526384649,2773535170969609,2534973788733444,2534974442946564,2538826408181769,2770342400081930,2384306502942730,2970458342932490,2387789533593609,2773535178178569,2534974482595844,2538826467655689,2770342459555850,2384306562416650,2970458402406410,2387789593067529,2773535237652489,2538826903797769,2770342895697930,2384306998558730,2970458838548490,2387790029209609,2773535673794569,0,0,2116337684725772,1952054739025933,2725287543521293,0,0,1989998663843852,0,0,0,3149557618032652,0,0,3236501451325453,2534973789061124,2534974443274244,2538826408673289,2770342400573450,2384306503434250,2970458343424010,2387789534085129,2773535178670089,2534974482923524,2538826468147209,2770342460047370,2384306562908170,2970458402897930,2387789593559049,2773535238144009,2538826904289289,2770342896189450,2384306999050250,2970458839040010,2387790029701129,2773535674286089,0,0,2116337686200332,1952054740500493,2725287544995853,0,0,1989998665318412,0,0,0,3149557619507212,0,0,3236501452800013,2534974484725764,2538826471751689,2770342463651850,2384306566512650,2970458406502410,2387789597163529,2773535241748489,2538826907893769,2770342899793930,2384307002654730,2970458842644490,2387790033305609,2773535677890569,0,0,2116337700618252,1952054754918413,2725287559413773,0,0,1989998679736332,0,0,0,3149557633925132,0,0,3236501467217933,2538826927718409,2770342919618570,2384307022479370,2970458862469130,2387790053130249,2773535697715209,0,0,2116337839390732,1952054893690893,2725287698186253,0,0,1989998818508812,0,0,0,3149557772697612,0,0,3236501605990413,0,0,2116339147816972,1952056202117133,2725289006612493,0,0,1990000126935052,0,0,0,3149559081123852,0,0,3236502914416653,0,0,0,0,0,0,0,0,0,3651576060887054,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem W03_4_ok : verifyRow states04 (states03[4]?.getD []) W03_4 = true := by decide +kernel
end E19Data
end

/- DirectClosure03 -/
section
namespace E19Data
open E19Enum E19Enum.DirectCells
theorem direct_closure03 (j : Nat) (s : State) (r : states03[j]? = some s) (i : Nat) (valid : allowed s i = true) :
    ∃ (p : List Nat) (t : Nat), permutationOK p = true ∧ states04[t]? = some (orderedImage p (i::s)) := by
  obtain ⟨bound,_⟩ := Array.getElem?_eq_some_iff.mp r
  have number : states03.size = 5 := by decide +kernel
  have size : j < 5 := number ▸ bound
  interval_cases j
  · exact verifyRow_sound (next := states04) (s := s) (witness := W03_0) (by simpa only [r,Option.getD_some] using W03_0_ok) i valid
  · exact verifyRow_sound (next := states04) (s := s) (witness := W03_1) (by simpa only [r,Option.getD_some] using W03_1_ok) i valid
  · exact verifyRow_sound (next := states04) (s := s) (witness := W03_2) (by simpa only [r,Option.getD_some] using W03_2_ok) i valid
  · exact verifyRow_sound (next := states04) (s := s) (witness := W03_3) (by simpa only [r,Option.getD_some] using W03_3_ok) i valid
  · exact verifyRow_sound (next := states04) (s := s) (witness := W03_4) (by simpa only [r,Option.getD_some] using W03_4_ok) i valid
end E19Data
end

/- DirectRows04_000 -/
section
namespace E19Data
open E19Enum.DirectCells
def W04_0 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1338291864780807,1338371024568327,1534159565701127,647696095232009,1649099577180167,0,1338293173207047,1338372332994567,1534160874127367,647697621729289,1649100885606407,0,0,1070533466931200,0,1185473478410240,3463085797130247,1070507080335360,0,1185447091814400,3463164956917767,0,0,3658953498050567,0,3197448770437129,3773893509529607,0,0,0,0,0,0,0,0,0,1338291865763847,1338371025551367,1534159566684167,647696096378889,1649099578163207,0,1338293174190087,1338372333977607,1534160875110407,647697622876169,1649100886589447,0,0,1070533467422720,0,1185473478901760,3463085798113287,1070507080826880,0,1185447092305920,3463164957900807,0,0,3658953499033607,0,3197448771584009,3773893510512647,0,1338291874775047,1338371034562567,1534159575695367,647696107192329,1649099587174407,0,1338293183201287,1338372342988807,1534160884121607,647697633689609,1649100895600647,0,0,1070533471027200,0,1185473482506240,3463085807124487,1070507084431360,0,1185447095910400,3463164966912007,0,0,3658953508044807,0,3197448782397449,3773893519523847,0,0,0,0,0,0,0,1920451602432000,0,2035391613911040,0,1920425215836160,0,2035365227315200,0,0,0,0,0,0,0,0,1920452256645120,0,2035392268124160,0,1920425870049280,0,2035365881528320,0,0,0,0,0,0,0,0,0,0,0,0,0,2770369306214400,0,0,2885309317693440,0,0,2770342919618560,0,0,2885282931097600,0,0,0,0]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem W04_0_ok : verifyRow states05 (states04[0]?.getD []) W04_0 = true := by decide +kernel
def W04_1 : Array Nat := #[0,0,1848287989022730,1848292786585610,2698142670274570,1540905736519690,1844773534351368,1617532410839050,3548002149089290,0,1848288001638410,1848292799201290,2698142682890250,1540905749135370,1844773546967048,1617532423454730,3548002161704970,1848288120586250,1848292918149130,2698142801838090,1540905868083210,1844773665914888,1617532542402570,3548002280652810,0,2737080912527361,1965589623357441,0,2003902960517121,3162010651934721,2737076114964481,1965584825794561,0,2003898162954241,3162005854371841,2970455960043521,0,2893829285724161,0,0,0,3665610827448321,0,0,3703924164608001,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2312122148864016,1926957009387536,0,2003583683706896,3161981627678736,2312117351301136,1926952211824656,0,2003578886144016,3161976830115856,2545497196380176,0,2468870522060816,0,0,0,3626978213478416,0,0,3703604887797776,0,0,0,0,0,0,0,0,2312122157875216,1926957018398736,0,2003583692718096,3161981636689936,2312117360312336,1926952220835856,0,2003578895155216,3161976839127056,2545497205391376,0,2468870531072016,0,0,0,3626978222489616,0,0,3703604896808976,0,2312122237173776,1926957097697296,0,2003583772016656,3161981715988496,2312117439610896,1926952300134416,0,2003578974453776,3161976918425616,2545497284689936,0,2468870610370576,0,0,0,3626978301788176,0,0,3703604976107536,0,0,0,0,0,2116343945379852,0,1963090596741132,0,0,0,2734291633356812,0,0,2772604970516492,2116339147816972,0,1963085799178252,0,0,0,2734286835793932,0,0,2772600172953612,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem W04_1_ok : verifyRow states05 (states04[1]?.getD []) W04_1 = true := by decide +kernel
def W04_2 : Array Nat := #[0,0,2873196432179204,2873206027304964,3647374356561924,3648535366778884,3818634830069767,3343810724413446,4117844721909766,0,2873196441190404,2873206036316164,3647374365573124,3648535375790084,3818634842685447,3343810735226886,4117844732723206,2873196520488964,2873206115614724,3647374444871684,3648535455088644,3818634961633287,3343810834350086,4117844831846406,0,2368634320240642,2369505077903362,2891801116098560,0,4117508867276801,2368629522677762,2369500280340482,2891805913661440,0,4117516063621121,0,3664885196144640,3345317133926401,0,3665465701253120,3346187891589121,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2832254965760015,2833415975976975,2852472184094737,0,4581100487884819,2832252566978575,2833413577195535,2852479380439057,0,4581110083010579,0,3239949748879377,3808937539911699,0,3240820506542097,3810098550128659,0,0,0,0,0,0,0,0,0,0,0,0,2832254972968975,2833415983185935,2852472196710417,0,4581100498698259,2832252574187535,2833413584404495,2852479393054737,0,4581110093824019,0,3239949761495057,3808937550725139,0,3240820519157777,3810098560942099,0,0,0,0,0,2832255032442895,2833416042659855,2852472315658257,0,4581100597821459,2832252633661455,2833413643878415,2852479512002577,0,4581110192947219,0,3239949880442897,3808937649848339,0,3240820638105617,3810098660065299,0,0,0,0,0,0,0,0,0,0,2386278820823053,0,0,2388020336148493,0,0,0,0,0,0,2386274023260173,0,0,2388015538585613,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem W04_2_ok : verifyRow states05 (states04[2]?.getD []) W04_2 = true := by decide +kernel
def W04_3 : Array Nat := #[0,556509048422403,564176428482564,564186023608324,1839275089510404,0,1347423372165130,672406827909123,3538994047139844,556509044817923,564176426680324,564186021806084,1839275087708164,0,1347423377571850,672406824304643,3538994045337604,1455993584599044,1455991185817604,2109703531806724,0,1501953997127690,0,4005958224855044,0,1332545884241923,568329666969610,0,795972277616644,2607335102464003,1332541086679043,568336863313930,0,795981872742404,2607330304901123,2268384454000650,0,2071070938644484,0,606635351818251,0,3543173672222730,1617851776614410,0,3770789896273924,0,0,0,0,0,0,0,0,1023962751877134,1023972347002894,1449091590144014,0,1034180315463701,0,3148810547773454,0,1800029789634574,0,0,1178493124526094,3499748747264014,1800027390853134,0,0,1178502719651854,3499746348482574,0,0,1603621962792974,0,0,0,0,1111445501788181,0,3303340920422414,1023962750074894,1023972345200654,1449091588341774,0,1034180311859221,0,3148810545971214,0,1800029796843534,0,0,1178493122723854,3499748754472974,1800027398062094,0,0,1178502717849614,3499746355691534,0,0,1603621960990734,0,0,0,0,1111445498183701,0,3303340918620174,0,1838662532382734,0,0,0,3538381490012174,1838660133601294,0,0,0,3538379091230734,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1797414398771221,0,1993192905031694,0,0,0,2647273877585941,0,0,3692911862661134,1797409601208341,0,1993190506250254,0,0,0,2647269080023061,0,0,3692909463879694,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem W04_3_ok : verifyRow states05 (states04[3]?.getD []) W04_3 = true := by decide +kernel
end E19Data
end

/- DirectRows04_001 -/
section
namespace E19Data
open E19Enum.DirectCells
def W04_4 : Array Nat := #[1642560562053123,1642560641351683,1642561295564803,2538826400972800,2770342392872961,2384306495733761,2970458335723521,2387789526384640,2773535170969600,0,0,2110358228254734,2268118409461778,1495756362629138,2545494304931858,2001434360627214,3159542052044814,0,2110358307553294,2268118508584978,1495756461752338,2545494404055058,2001434439925774,3159542131343374,2110358961766414,2268119380869138,1495757334036498,2545495276339218,2001435094138894,3159542785556494,0,0,2116337684725772,1952054739025933,2725287543521293,0,0,1989998663843852,0,0,0,3149557618032652,0,0,3236501451325453,0,0,2110358228746254,2268118410117138,1495756363284498,2545494305587218,2001434361118734,3159542052536334,0,2110358308044814,2268118509240338,1495756462407698,2545494404710418,2001434440417294,3159542131834894,2110358962257934,2268119381524498,1495757334691858,2545495276994578,2001435094630414,3159542786048014,0,0,2116337686200332,1952054740500493,2725287544995853,0,0,1989998665318412,0,0,0,3149557619507212,0,0,3236501452800013,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2120200690319386,1994521334333467,3153790035968027,0,0,2032491645747226,0,0,0,3578376749629466,0,0,3703924172636187,0,0,0,0,0,0,0,0,2120200749793306,1994521393807387,3153790095441947,0,0,2032491705221146,0,0,0,3578376809103386,0,0,3703924232110107,0,0,2120201185935386,1994521829949467,3153790531584027,0,0,2032492141363226,0,0,0,3578377245245466,0,0,3703924668252187,0,0,0,0,0,0,0,0,0,3651576060887065,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem W04_4_ok : verifyRow states05 (states04[4]?.getD []) W04_4 = true := by decide +kernel
def W04_5 : Array Nat := #[2032989811589124,2032989752115204,2467523102228484,2467515905884164,2924877698088967,2461489495162890,2892810500259850,2924877698088966,3784907482480647,0,599262461378584,599274455285784,1565685944565774,0,2003880360427543,2070986598400018,4153287445790735,599262560501784,599274554408984,1565685984215054,0,2003880320778263,2070986697523218,4153287525089295,0,2031835571077135,1569394886819863,0,2499113398026258,4124849138483214,2031845166202895,1569390089256983,0,2499125391933458,4124853936046094,0,2428989820190736,0,3346907813396497,2426487938662420,0,3694194994626576,0,0,0,0,599262462853144,599274456760344,1565685946204174,0,2003880361246743,2070986600038418,4153287447429135,599262561976344,599274555883544,1565685985853454,0,2003880321597463,2070986699161618,4153287526727695,0,2031835572715535,1569394887639063,0,2499113399664658,4124849140121614,2031845167841295,1569390090076183,0,2499125393571858,4124853937684494,0,2428989821829136,0,3346907814215697,2426487939645460,0,3694194996264976,0,0,0,0,0,0,0,0,0,0,0,1059652907089953,0,0,1642169066700835,4043721575055393,1059643311964193,0,0,1642181060608035,4043733568962593,0,2471160693309472,0,3689844098744347,0,0,0,0,0,0,0,1059653006213153,0,0,1642169027051555,4043721495756833,1059643411087393,0,0,1642181020958755,4043733489664033,0,2471160752783392,0,3689844217692187,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4117971136266267,0,0,4158112344883232,0,0,0,0,0,0,4117985528954907,0,0,4158119541227552,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem W04_5_ok : verifyRow states05 (states04[5]?.getD []) W04_5 = true := by decide +kernel
def W04_6 : Array Nat := #[2292501414297608,2292501434122248,2717459681361928,1944800185630728,1839570441420808,1357597896294405,1843053472071688,1983430161940488,3142418206146568,0,2250327063838742,1477665169326102,1372435425116182,0,1375918455767062,1516295145635862,2675285588623382,2250327024189462,1477665129676822,1372435385466902,0,1375918416117782,1516295105986582,2675285548974102,2482114712780822,2236429118914582,0,2229463057612822,2404854760161302,0,1077462663741462,0,1070496602439702,0,3177499863203862,0,0,1140658560778262,3072270118993942,0,0,0,1144141591429142,3075753149644822,3216129839513622,0,2250327064494102,1477665169981462,1372435425771542,0,1375918456422422,1516295146291222,2675285589278742,2250327024844822,1477665130332182,1372435386122262,0,1375918416773142,1516295106641942,2675285549629462,2482114713436182,2236429119569942,0,2229463058268182,2404854760816662,0,1077462664396822,0,1070496603095062,0,3177499863859222,0,0,1140658561433622,3072270119649302,0,0,0,1144141592084502,3075753150300182,3216129840168982,0,0,0,0,0,0,0,2099326890721308,1853588523663388,0,1839656401059868,1944806985482268,0,1467269570314268,0,1453337447710748,0,2717447290961948,0,0,1523446632857628,2682405891686428,0,0,0,1526929663508508,2685888922337308,2756077267271708,2099326851072028,1853588484014108,0,1839656361410588,1944806945832988,0,1467269530664988,0,1453337408061468,0,2717447251312668,0,0,1523446593208348,2682405852037148,0,0,0,1526929623859228,2685888882688028,2756077227622428,2120544211681308,0,2113578150379548,0,0,0,0,2008137313402908,0,0,0,0,1994205190799388,0,0,0,0,0,3167106167357468,0,0,0,0,3153174044753948,0,0,0,0,0,0,3223283229900828,0,0,0,3226766260551708]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem W04_6_ok : verifyRow states05 (states04[6]?.getD []) W04_6 = true := by decide +kernel
def W04_7 : Array Nat := #[1652653069844490,1652653109493770,2499131845263366,2499127047700486,2928952747212806,2461446988840969,725406714019851,1610508298731528,3774168137973766,0,1223516781690903,1223523978035223,2498586657341463,1182325166489621,0,1181686614835222,3773375875563543,1223516841164823,1223524037509143,2498586716815383,1182325186314261,0,1181686674309142,3773375935037463,0,2495068332769298,2113723972403219,1192546610135060,0,3344927811584018,2495063535206418,2113728769966099,1192551407697940,0,3344923014021138,2963780151296019,2467587700408340,0,0,0,0,3813639630110739,0,3317447179223060,0,0,1223516783329303,1223523979673623,2498586658979863,1182325167964181,0,1181686616309782,3773375877201943,1223516842803223,1223524039147543,2498586718453783,1182325187788821,0,1181686675783702,3773375936675863,0,2495068333260818,2113723973222419,1192546611773460,0,3344927812075538,2495063535697938,2113728770785299,1192551409336340,0,3344923014512658,2963780152115219,2467587702046740,0,0,0,0,3813639630929939,0,3317447180861460,0,0,0,0,0,0,0,0,0,2066278244433954,1688733597450272,0,0,3341067462656034,2066273446871074,1688740793794592,0,0,3341062665093154,2538818561720352,0,0,0,0,0,3813607779942432,0,0,0,0,2066278323732514,1688733637099552,0,0,3341067541954594,2066273526169634,1688740833443872,0,0,3341062744391714,2538818601369632,0,0,0,0,0,3813607819591712,0,0,0,0,0,0,0,0,2067845382225946,2077423716515870,0,0,0,0,2917704861040666,0,2927283195330590,0,2067838185881626,2077416520171550,0,0,0,0,2917697664696346,0,2927275998986270,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem W04_7_ok : verifyRow states05 (states04[7]?.getD []) W04_7 = true := by decide +kernel
end E19Data
end

/- DirectRows04_002 -/
section
namespace E19Data
open E19Enum.DirectCells
def W04_8 : Array Nat := #[3819325800857607,3819325820682247,4169843872972807,4169846271754247,3784611567616007,3784901820170247,3351519975424009,3317095974912009,3702040426496009,0,3625121502085135,3625126299648015,2466920258191375,2467500763299855,0,3394015834685459,4552303434711059,3625121442611215,3625126240174095,2466920198717455,2467500703825935,0,3394015894159379,4552303494184979,0,4152729455411215,4153309960519695,4130860532285459,4236918768025619,0,4152722259066895,4153302764175375,4130867728629779,4236925964369939,0,0,3359359647989779,0,4623705483755539,3360230405652499,0,4624576241418259,0,0,0,0,3625121502576655,3625126300139535,2466920258682895,2467500763791375,0,3394015835668499,4552303435694099,3625121443102735,3625126240665615,2466920199208975,2467500704317455,0,3394015895142419,4552303495168019,0,4152729455902735,4153309961011215,4130860533268499,4236918769008659,0,4152722259558415,4153302764666895,4130867729612819,4236925965352979,0,0,3359359648972819,0,4623705484738579,3360230406635539,0,4624576242401299,0,0,0,0,0,0,0,0,0,0,0,1837759183011871,1840081203445791,0,2455956126187549,0,1837749587886111,1840071608320031,0,2455970518876189,0,0,0,0,3615481497436189,0,0,3617223012761629,0,0,0,0,1837759163187231,1840081183621151,0,2455956086538269,0,1837749568061471,1840071588495391,0,2455970479226909,0,0,0,0,3615481457786909,0,0,3617222973112349,0,0,0,0,0,0,0,0,0,2772604970516509,0,0,2774346485841949,0,0,0,0,0,0,2772600172953629,0,0,2774341688279069,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem W04_8_ok : verifyRow states05 (states04[8]?.getD []) W04_8 = true := by decide +kernel
def W04_9 : Array Nat := #[2467899758100480,2042650540851214,2042650976993294,2429585894195217,1958067981107221,2426393116098576,2510381650657299,2970458335723539,2928081985781777,2042650544455694,2042650980597774,2429585901404177,1958067986513941,2426393123307536,2510381657866259,2970458342932499,2928081989386257,0,1579628851773473,0,2001434439925794,1153793376010275,1648990620139555,2924738347909153,1579629287915553,0,2001435094138914,1153792503726115,1648989747855395,2924738784051233,2004099660595232,0,0,2077705069772826,2851323118469147,1959347994050590,0,0,3774165282734112,0,0,0,0,3317452888719386,0,2042650544619534,2042650980761614,2429585901895697,1958067988152341,2426393123799056,2510381658357779,2970458343424019,2928081989550097,0,1579628853411873,0,2001434440417314,1153793376665635,1648990620794915,2924738349547553,1579629289553953,0,2001435094630434,1153792504381475,1648989748510755,2924738785689633,2004099661414432,0,0,2077705071411226,2851323119124507,1959347994869790,0,0,3774165283553312,0,0,0,0,3317452890357786,0,0,1579628869632033,0,2001434444021794,1153793382072355,1648990626201635,2924738365767713,1579629305774113,0,2001435098234914,1153792509788195,1648989753917475,2924738801909793,2004099668623392,0,0,2077705087631386,2851323124531227,1959348002078750,0,0,3774165290762272,0,0,0,0,3317452906577946,0,0,0,0,0,0,0,0,0,0,2074195828981801,2780725936046117,0,0,0,0,0,0,0,0,3703779214868521,0,0,0,0,2074197355479081,2780727244472357,0,0,0,0,0,0,0,0,3703780741365801,0,0,0,0,3236488521728039,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem W04_9_ok : verifyRow states05 (states04[9]?.getD []) W04_9 = true := by decide +kernel
def W04_10 : Array Nat := #[2924889211453441,2499925231124498,2499925667266578,2499933081681936,2967266080604179,2461513675161620,2892828970762260,2457434307379222,3395388598108179,2499925234728978,2499925670871058,2499933085286416,2967266084208659,2461513682370580,2892828977971220,2457434312785942,3395388601712659,0,2074974122393634,1642603624775715,1144144822845476,2425319597260836,0,3773637878005795,2074974558535714,1642604060917795,1144146131271716,2425320905687076,0,3773638314147875,2542309694586912,0,0,2028681413345308,3395361951498272,0,2467593409904670,0,2879781062164509,0,0,3307874554429470,0,0,0,2499925234892818,2499925671034898,2499933085450256,2967266084372499,2461513682862100,2892828978462740,2457434314424342,3395388601876499,0,2074974122721314,1642603626414115,1144144823500836,2425319597916196,0,3773637879644195,2074974558863394,1642604062556195,1144146131927076,2425320906342436,0,3773638315786275,2542309695242272,0,0,2028681414819868,3395361952153632,0,2467593411543070,0,2879781063639069,0,0,3307874556067870,0,0,0,0,2074974124523554,1642603642634275,1144144828907556,2425319603322916,0,3773637895864355,2074974560665634,1642604078776355,1144146137333796,2425320911749156,0,3773638332006435,2542309700648992,0,0,2028681429237788,3395361957560352,0,2467593427763230,0,2879781078056989,0,0,3307874572288030,0,0,0,0,0,0,0,0,0,1639103542968358,0,0,0,3773330574295078,0,2077435056209960,0,3343399157514281,0,0,3342645940142120,0,0,0,1639102452613158,0,0,0,3773329483939878,0,2077434183925800,0,3343399593656361,0,0,3342645067857960,0,0,0,0,0,0,3770975407063079,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem W04_10_ok : verifyRow states05 (states04[10]?.getD []) W04_10 = true := by decide +kernel
def W04_11 : Array Nat := #[1835435735203842,1839298641838095,1453261654343695,1685057213317143,1842517806530583,1457061324144663,2313416703098903,1924163167764495,2309617033297935,1839298645442575,1453261657948175,1685057216921623,1842517810135063,1457061327749143,2313416706703383,1924163171368975,2309617036902415,1252378517422113,0,0,986442912317474,1849157460869154,1093832257617951,3071093607874593,0,1371899176632354,0,1463413124710434,1140913686036513,2640877935575071,0,0,1378926406778916,1182455630479394,3499831805460514,1260098188656676,0,2035671004528674,0,0,0,3581846579036194,0,0,3703488720322593,1839298645606415,1453261658112015,1685057217085463,1842517810298903,1457061327912983,2313416706867223,1924163171532815,2309617037066255,1252378517913633,0,0,986442913955874,1849157462507554,1093832258928671,3071093608366113,0,1371899178270754,0,1463413126348834,1140913686528033,2640877936885791,0,0,1378926407598116,1182455632117794,3499831807098914,1260098189475876,0,2035671006167074,0,0,0,3581846580674594,0,0,3703488720814113,1252378521518113,0,0,986442930176034,1849157478727714,1093832271544351,3071093611970593,0,1371899194490914,0,1463413142568994,1140913690132513,2640877949501471,0,0,1378926414807076,1182455648337954,3499831823319074,1260098196684836,0,2035671022387234,0,0,0,3581846596894754,0,0,3703488724418593,0,0,0,1694541344686118,1485562122485797,2257923733176357,0,0,0,0,0,0,0,0,0,0,0,3107720843673638,0,0,3629458641797157,0,0,0,0,0,0,0,1561545051095078,0,0,0,0,0,0,2471351604592677,0,0,0,0,0,0,0,0,0,3692617684828198,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem W04_11_ok : verifyRow states05 (states04[11]?.getD []) W04_11 = true := by decide +kernel
end E19Data
end

/- DirectRows04_003 -/
section
namespace E19Data
open E19Enum.DirectCells
def W04_12 : Array Nat := #[2116339084574732,2116339144048652,2120201138749466,2120201138749470,2313101547028510,1927355902443550,2116339100631068,1927355902443546,2313101547028506,2116339147653132,2120201144156186,2120201144156190,2313101552435230,1927355907850270,2116339106037788,1927355907850266,2313101552435226,2120201183805466,2120201183805470,2313101592084510,1927355947499550,2116339145687068,1927355947499546,2313101592084506,0,1845706922803240,1460541783326760,0,1927039286558761,2313075183697961,0,0,0,1537173255209000,2695571199180840,0,0,1962237326377000,0,0,0,2735470130872360,0,0,2545502712545321,2116339147816972,2120201144483866,2120201144483870,2313101552762910,1927355908177950,2116339106365468,1927355908177946,2313101552762906,2120201184133146,2120201184133150,2313101592412190,1927355947827230,2116339146014748,1927355947827226,2313101592412186,0,1845706924441640,1460541784965160,0,1927039287050281,2313075184189481,0,0,0,1537173256847400,2695571200819240,0,0,1962237328015400,0,0,0,2735470132510760,0,0,2545502713036841,2120201185935386,2120201185935390,2313101594214430,1927355949629470,2116339147816988,1927355949629466,2313101594214426,0,1845706940661800,1460541801185320,0,1927039290654761,2313075187793961,0,0,0,1537173273067560,2695571217039400,0,0,1962237344235560,0,0,0,2735470148730920,0,0,2545502716641321,0,1845707099258920,1460541959782440,0,1927039310479401,2313075207618601,0,0,0,1537173431664680,2695571375636520,0,0,1962237502832680,0,0,0,2735470307328040,0,0,2545502736465961,0,0,0,0,0,0,0,1961605751029803,0,0,0,2735419060633643,0,0,3236186275266602,0,0,0,0,0,0,0,0,0,3198201571164203,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem W04_12_ok : verifyRow states05 (states04[12]?.getD []) W04_12 = true := by decide +kernel
def W04_13 : Array Nat := #[2734286772551693,2734286832025613,3163078566133787,3587955532349472,2777388093521952,3202924724633632,2734286788608029,2777018681180187,4438158036910112,2734286835630093,3163078571540507,3587955537756192,2777388098928672,3202924730040352,2734286794014749,2777018686586907,4438158042316832,3163078611189787,3587955577405472,2777388138577952,3202924769689632,2734286833664029,2777018726236187,4438158081966112,0,2691795517194278,3543159031971878,3124126936514601,2734286811873317,0,0,2692960365363240,0,1919754907074598,0,0,0,0,3966957985710120,0,0,0,2390692314890281,0,4045116042199078,2734286835793933,3163078571868187,3587955538083872,2777388099256352,3202924730368032,2734286794342429,2777018686914587,4438158042644512,3163078611517467,3587955577733152,2777388138905632,3202924770017312,2734286833991709,2777018726563867,4438158082293792,0,2691795518832678,3543159033610278,3124126937169961,2734286812364837,0,0,2692960366018600,0,1919754908712998,0,0,0,0,3966957986365480,0,0,0,2390692315545641,0,4045116043837478,3163078613319707,3587955579535392,2777388140707872,3202924771819552,2734286835793949,2777018728366107,4438158084096032,0,2691795535052838,3543159049830438,3124126942576681,2734286815969317,0,0,2692960371425320,0,1919754924933158,0,0,0,0,3966957991772200,0,0,0,2390692320952361,0,4045116060057638,0,2691795693649958,3543159208427558,3124126982225961,2734286835793957,0,0,2692960411074600,0,1919755083530278,0,0,0,0,3966958031421480,0,0,0,2390692360601641,0,4045116218654758,0,0,0,0,0,0,0,0,0,0,0,0,2772600172953642,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem W04_13_ok : verifyRow states05 (states04[13]?.getD []) W04_13 = true := by decide +kernel
def W04_14 : Array Nat := #[2773561303613465,2773561382912025,2773562037125145,2773561557565479,2387209021276199,3652129652654119,3239971025633319,2924888684707879,4083735200808999,2773561388318745,2773562042531865,2773561564774439,2387209028485159,3652129659863079,3239971032842279,2924888691916839,4083735208017959,2773562082181145,2773561624248359,2387209087959079,3652129719336999,3239971092316199,2924888751390759,4083735267491879,2773562060390439,2387209524101159,3652130155479079,3239971528458279,2924889187532839,4083735703633959,0,0,0,2460669567057963,0,0,0,0,3619621629542443,3199045678448683,0,0,0,0,0,2773561388646425,2773562042859545,2773561565265959,2387209028976679,3652129660354599,3239971033333799,2924888692408359,4083735208509479,2773562082508825,2773561624739879,2387209088450599,3652129719828519,3239971092807719,2924888751882279,4083735267983399,2773562060881959,2387209524592679,3652130155970599,3239971528949799,2924889188024359,4083735704125479,0,0,0,2460669567713323,0,0,0,0,3619621630197803,3199045679104043,0,0,0,0,0,2773562084311065,2773561628344359,2387209092055079,3652129723432999,3239971096412199,2924888755486759,4083735271587879,2773562064486439,2387209528197159,3652130159575079,3239971532554279,2924889191628839,4083735707729959,0,0,0,2460669573120043,0,0,0,0,3619621635604523,3199045684510763,0,0,0,0,0,2773562084311079,2387209548021799,3652130179399719,3239971552378919,2924889211453479,4083735727554599,0,0,0,2460669612769323,0,0,0,0,3619621675253803,3199045724160043,0,0,0,0,0,0,0,0,2460669830840363,0,0,0,0,3619621893324843,3199045942231083,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem W04_14_ok : verifyRow states05 (states04[14]?.getD []) W04_14 = true := by decide +kernel
end E19Data
end

/- DirectClosure04 -/
section
namespace E19Data
open E19Enum E19Enum.DirectCells
theorem direct_closure04 (j : Nat) (s : State) (r : states04[j]? = some s) (i : Nat) (valid : allowed s i = true) :
    ∃ (p : List Nat) (t : Nat), permutationOK p = true ∧ states05[t]? = some (orderedImage p (i::s)) := by
  obtain ⟨bound,_⟩ := Array.getElem?_eq_some_iff.mp r
  have number : states04.size = 15 := by decide +kernel
  have size : j < 15 := number ▸ bound
  interval_cases j
  · exact verifyRow_sound (next := states05) (s := s) (witness := W04_0) (by simpa only [r,Option.getD_some] using W04_0_ok) i valid
  · exact verifyRow_sound (next := states05) (s := s) (witness := W04_1) (by simpa only [r,Option.getD_some] using W04_1_ok) i valid
  · exact verifyRow_sound (next := states05) (s := s) (witness := W04_2) (by simpa only [r,Option.getD_some] using W04_2_ok) i valid
  · exact verifyRow_sound (next := states05) (s := s) (witness := W04_3) (by simpa only [r,Option.getD_some] using W04_3_ok) i valid
  · exact verifyRow_sound (next := states05) (s := s) (witness := W04_4) (by simpa only [r,Option.getD_some] using W04_4_ok) i valid
  · exact verifyRow_sound (next := states05) (s := s) (witness := W04_5) (by simpa only [r,Option.getD_some] using W04_5_ok) i valid
  · exact verifyRow_sound (next := states05) (s := s) (witness := W04_6) (by simpa only [r,Option.getD_some] using W04_6_ok) i valid
  · exact verifyRow_sound (next := states05) (s := s) (witness := W04_7) (by simpa only [r,Option.getD_some] using W04_7_ok) i valid
  · exact verifyRow_sound (next := states05) (s := s) (witness := W04_8) (by simpa only [r,Option.getD_some] using W04_8_ok) i valid
  · exact verifyRow_sound (next := states05) (s := s) (witness := W04_9) (by simpa only [r,Option.getD_some] using W04_9_ok) i valid
  · exact verifyRow_sound (next := states05) (s := s) (witness := W04_10) (by simpa only [r,Option.getD_some] using W04_10_ok) i valid
  · exact verifyRow_sound (next := states05) (s := s) (witness := W04_11) (by simpa only [r,Option.getD_some] using W04_11_ok) i valid
  · exact verifyRow_sound (next := states05) (s := s) (witness := W04_12) (by simpa only [r,Option.getD_some] using W04_12_ok) i valid
  · exact verifyRow_sound (next := states05) (s := s) (witness := W04_13) (by simpa only [r,Option.getD_some] using W04_13_ok) i valid
  · exact verifyRow_sound (next := states05) (s := s) (witness := W04_14) (by simpa only [r,Option.getD_some] using W04_14_ok) i valid
end E19Data
end

/- DirectRows05_000 -/
section
namespace E19Data
open E19Enum.DirectCells
def W05_0 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1583177870622732,0,1576446671831053,1157654738124827,2112928667320347,4238276303831052,1583178524835852,0,1576447544115213,1157655828480027,2112929757675547,4238276958044172,2004099660595219,0,0,2074195133480980,2780725262336008,1959347994050576,0,0,3774165282734099,0,0,0,0,3703778519367700,0,0,0,0,0,0,0,0,0,0,1583177871278092,0,1576446672486413,1157654738944027,2112928668139547,4238276304486412,1583178525491212,0,1576447544770573,1157655829299227,2112929758494747,4238276958699532,2004099661414419,0,0,2074195134791700,2780725263482888,1959347994869776,0,0,3774165283553299,0,0,0,0,3703778520678420,0,0,1583177876684812,0,1576446677893133,1157654746152987,2112928675348507,4238276309893132,1583178530897932,0,1576447550177293,1157655836508187,2112929765703707,4238276964106252,2004099668623379,0,0,2074195147407380,2780725274296328,1959348002078736,0,0,3774165290762259,0,0,0,0,3703778533294100,0,0,0,0,0,0,0,0,0,0,2074195828981764,2780725936046080,0,0,0,0,0,0,0,0,3703779214868484,0,0,0,0,2074197355479044,2780727244472320,0,0,0,0,0,0,0,0,3703780741365764,0,0,0,0,3236488521728002,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem W05_0_ok : verifyRow states06 (states05[0]?.getD []) W05_0 = true := by decide +kernel
def W05_1 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1646189061488654,1684777364439064,1225542411796509,2509909964308509,0,4237548578979864,1646189715701774,1684778236723224,1225543284080669,2509910836592669,0,4237549451264024,2110358482042901,0,0,2071148000624657,3819655773962261,0,2510086383779868,0,3346913522892818,0,0,3775297267712028,0,0,0,0,0,0,0,0,0,0,0,0,1646189062144014,1684777365258264,1225542412779549,2509909965291549,0,4237548579799064,1646189716357134,1684778237542424,1225543285063709,2509910837575709,0,4237549452083224,2110358482862101,0,0,2071148001443857,3819655774781461,0,2510086384762908,0,3346913523712018,0,0,3775297268695068,0,0,0,0,1646189067550734,1684777372467224,1225542421790749,2509909974302749,0,4237548587008024,1646189721763854,1684778244751384,1225543294074909,2509910846586909,0,4237549459292184,2110358490071061,0,0,2071148008652817,3819655781990421,0,2510086393774108,0,3346913530920978,0,0,3775297277706268,0,0,0,0,0,0,0,0,0,1639103542968321,0,0,0,3773330574295041,0,2077435056209923,0,3343399157514244,0,0,3342645940142083,0,0,0,1639102452613121,0,0,0,3773329483939841,0,2077434183925763,0,3343399593656324,0,0,3342645067857923,0,0,0,0,0,0,3770975407063042,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem W05_1_ok : verifyRow states06 (states05[1]?.getD []) W05_1 = true := by decide +kernel
def W05_2 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1252378517422086,0,0,990305931673625,1853020480225305,1136298866688007,3071093607874566,0,1375762414059545,0,1467276362137625,1140913686036486,3069380659855367,0,0,1378926406778906,1224951242997785,3928653567672345,1260098188656666,0,2078166617047065,0,0,0,4010668341248025,0,0,3703488720322566,0,0,0,0,0,0,0,0,1252378517913606,0,0,990305932492825,1853020481044505,1136298867179527,3071093608366086,0,1375762414878745,0,1467276362956825,1140913686528006,3069380660346887,0,0,1378926407598106,1224951243816985,3928653568491545,1260098189475866,0,2078166617866265,0,0,0,4010668342067225,0,0,3703488720814086,1252378521518086,0,0,990305939701785,1853020488253465,1136298870784007,3071093611970566,0,1375762422087705,0,1467276370165785,1140913690132486,3069380663951367,0,0,1378926414807066,1224951251025945,3928653575700505,1260098196684826,0,2078166625075225,0,0,0,4010668349276185,0,0,3703488724418566,0,0,0,1694541344686081,1485562122485760,2257923733176320,0,0,0,0,0,0,0,0,0,0,0,3107720843673601,0,0,3629458641797120,0,0,0,0,0,0,0,1561545051095041,0,0,0,0,0,0,2471351604592640,0,0,0,0,0,0,0,0,0,3692617684828161,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem W05_2_ok : verifyRow states06 (states05[2]?.getD []) W05_2 = true := by decide +kernel
def W05_3 : Array Nat := #[0,0,0,0,0,0,0,0,0,457331923927097,0,82221583974461,47180184698941,115096447467581,450624494878777,696415635128377,0,0,0,0,579070812078089,567645416079370,708154038927370,2157166974648377,0,0,0,0,0,0,0,0,571096826429449,0,2631974160056381,0,0,746752394936329,2596932760780861,0,0,2664849023549501,761679139553290,2150459545600057,2396250685849657,457331923271737,0,82221583646781,47180184371261,115096447139901,450624494223417,696415634473017,0,0,0,0,579070812569609,567645416570890,708154039418890,2157166973993017,0,0,0,0,0,0,0,0,571096826920969,0,2631974159728701,0,0,746752395427849,2596932760453181,0,0,2664849023221821,761679140044810,2150459544944697,2396250685194297,0,0,0,1004029586391049,992604190392330,1133112813240330,0,0,0,0,0,0,0,0,0,996055600742409,0,0,0,0,1171711169249289,0,0,0,0,1186637913866250,0,0,0,0,575176826634273,563377002659881,668844226232361,0,0,0,0,0,0,0,0,0,0,0,0,2278905874432009,714425914736645,2267480478433290,2407989101281290,0,0,563374167736353,0,0,0,0,668815004712993,0,0,0,0,718197627863081,0,0,0,0,0,0,0,0,0,0,2270931888783369,0,0,0,0,0,0,2446587457290249,0,0,0,2461514201907210]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem W05_3_ok : verifyRow states06 (states05[3]?.getD []) W05_3 = true := by decide +kernel
end E19Data
end

/- DirectRows05_001 -/
section
namespace E19Data
open E19Enum.DirectCells
def W05_4 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,134943440486458,176843433656380,0,0,268724728381506,2109621592473666,4030681870254138,134943361187898,176843334533180,0,0,268724867153986,2109621731246146,4030681989201978,1069139548979210,0,1917473882521655,0,1691082167336983,4040352278855692,0,2033330468372534,0,0,3688756887470086,0,0,0,0,2047078124503089,0,0,0,4170592197918744,0,0,134943441469498,176843434475580,0,0,268724729528386,2109621593620546,4030681869598778,134943362170938,176843335352380,0,0,268724868300866,2109621732393026,4030681988546618,1069139550126090,0,1917473883340855,0,1691082168156183,4040352279674892,0,2033330469027894,0,0,3688756886814726,0,0,0,0,2047078125322289,0,0,0,4170592198737944,0,0,0,0,0,0,0,0,1069055079628806,0,0,0,1691372455280664,4501302179348492,1111721094922294,0,0,0,4114670908620810,0,0,1691489995571249,4076516366827575,0,0,0,0,4170882485862423,0,1069055000330246,0,0,0,1691372554403864,4501302278471692,1111721174220854,0,0,0,4114671047393290,0,0,1691490094694449,4076516465950775,0,0,0,0,4170882584985623,0,0,1959578780712981,0,0,2537265273815048,0,0,0,0,0,0,0,0,0,0,1916906810490915,0,0,3693082128957461,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem W05_4_ok : verifyRow states06 (states05[4]?.getD []) W05_4 = true := by decide +kernel
def W05_5 : Array Nat := #[0,0,0,0,0,0,0,0,0,1630118912409632,1384273908613152,1358743677747232,0,1357477121146912,1370226644500512,1475588539760672,0,997947639971872,972417409105952,0,971150852505632,983900375859232,0,2248240740024352,902177163264032,0,900910606663712,0,1054140403630112,2213118872535072,0,0,907284168949792,1047764442562592,2206742911467552,0,0,0,0,907600808099872,1048081081712672,2207059550617632,1057652219658272,2216630688563232,2286873333186592,1630118912081952,1384273908285472,1358743677419552,0,1357477120819232,1370226644172832,1475588539432992,0,997947639644192,972417408778272,0,971150852177952,983900375531552,0,2248240739696672,902177162936352,0,900910606336032,0,1054140403302432,2213118872207392,0,0,907284168622112,1047764442234912,2206742911139872,0,0,0,0,907600807772192,1048081081384992,2207059550289952,1057652219330592,2216630688235552,2286873332858912,1651190287319072,1628855233331232,0,1628221955031072,1644166655262752,0,0,1347891851182112,0,1347258572881952,0,1538804323860512,0,0,0,1337673042247712,1513274092994592,0,0,0,0,0,1336406485647392,1512007536394272,0,1524757059747872,0,0,575239631093792,0,574606352793632,0,0,2697782693642272,0,0,565020822159392,0,2672252462776352,0,0,0,0,563754265559072,0,2670985906176032,0,2683735429529632,0,0,0,0,670381627064352,2602012216934432,0,0,0,0,0,669115070464032,2600745660334112,0,0,2753975457300512,0,0,0,0,0,0,0,675488632750112,2607119222620192,2747599496232992,0,0,0,0,0,0,675805271900192,2607435861770272,2747916135383072,2757487273328672]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem W05_5_ok : verifyRow states06 (states05[5]?.getD []) W05_5 = true := by decide +kernel
def W05_6 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,788364811386943,788376805294143,2106539632476215,0,0,1642164574208048,4240766687395895,788364930334783,788376924241983,2106539711774775,0,0,1642164673331248,4240766766694455,0,1681271391109143,0,2544743714734131,0,4230530549760025,1681280986234903,0,2544753309859891,0,4230540144885785,0,2467584798801958,0,3806061136855059,0,0,0,0,0,0,0,788364810895423,788376804802623,2106539633131575,0,0,1642164573880368,4240766688051255,788364929843263,788376923750463,2106539712430135,0,0,1642164673003568,4240766767349815,0,1681271391764503,0,2544743715553331,0,4230530550579225,1681280986890263,0,2544753310679091,0,4230540145704985,0,2467584799784998,0,3806061137182739,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1684144926801945,1685305937018931,0,0,4237235417169943,1684154521927705,1685315532144691,0,0,4237245012295703,0,0,0,4237376509132819,0,0,3307865980682278,0,0,0,0,1684145025925145,1685306036142131,0,0,4237235496468503,1684154621050905,1685315631267891,0,0,4237245091594263,0,0,0,4237376548782099,0,0,3307866099630118,0,0,0,0,0,0,0,0,0,2544888648417308,0,3343402163322900,2499928240701470,0,3810099485163548,0,0,0,0,2544895844761628,0,3343406960885780,2499933038264350,0,3810106681507868,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem W05_6_ok : verifyRow states06 (states05[6]?.getD []) W05_6 = true := by decide +kernel
def W05_7 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,2262407112704056,2262421505392696,2067936042762252,0,0,2541250910535707,4043714231746605,2262407073054776,2262421465743416,2067936122060812,0,0,2541251029483547,4043714330869805,0,2489386795745292,0,3200827951104045,3805598411571227,0,2489396390871052,0,3200839945011245,3805612804259867,0,0,2471154905169939,0,4578394158448659,0,0,0,0,0,0,0,2262407111884856,2262421504573496,2067936043417612,0,0,2541250911354907,4043714231091245,2262407072235576,2262421464924216,2067936122716172,0,0,2541251030302747,4043714330214445,0,2489386796400652,0,3200827950448685,3805598412390427,0,2489396391526412,0,3200839944355885,3805612805079067,0,0,2471154905661459,0,4578394158940179,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1989021562880007,2029423782707246,0,2456299151933455,0,1989040753131527,2029433377833006,0,2456318342184975,0,0,0,0,4117966616248338,0,0,4582748025405483,0,0,0,0,1989021503406087,2029423723233326,0,2456299112284175,0,1989040693657607,2029433318359086,0,2456318302535695,0,0,0,0,4117966735196178,0,0,4582748084879403,0,0,0,0,0,0,0,0,0,2853631009996818,0,0,2896964996710443,0,0,0,0,0,0,2853645402685458,0,0,2896972193054763,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem W05_7_ok : verifyRow states06 (states05[7]?.getD []) W05_7 = true := by decide +kernel
end E19Data
end

/- DirectRows05_002 -/
section
namespace E19Data
open E19Enum.DirectCells
def W05_8 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,1771761555128367,612799897518127,922309016862773,0,0,728689826447407,3046637129482287,1771761515479087,612799857868847,922309076336693,0,0,728689786798127,3046637089833007,2119475987005487,1772225788887093,0,0,2042216034385967,0,613264131276853,0,0,0,3587513436815407,0,0,729154060206133,3047101363241013,0,0,0,0,0,3703403365744687,0,1771761555783727,612799898173487,922309017190453,0,0,728689827102767,3046637130137647,1771761516134447,612799858524207,922309076664373,0,0,728689787453487,3046637090488367,2119475987660847,1772225789214773,0,0,2042216035041327,0,613264131604533,0,0,0,3587513437470767,0,0,729154060533813,3047101363568693,0,0,0,0,0,3703403366400047,0,0,0,0,0,0,0,1690651294351371,1849176946524177,1850047704186917,0,1536131389112331,0,1462860391956497,1463731149619237,0,0,2695097844285451,0,0,1540120344576017,2699093996093457,0,1540991102238757,2699964753756197,0,0,2772357796904971,1690651254702091,1849176887050257,1850047644712997,0,1536131349463051,0,1462860332482577,1463731090145317,0,0,2695097804636171,0,0,1540120285102097,2699093936619537,0,1540991042764837,2699964694282277,0,0,2772357757255691,2119618282045457,2120489039708197,0,0,0,0,0,2003728353116177,0,0,2004599110778917,0,0,0,0,0,0,0,3162697207070737,0,0,3163567964733477,0,0,0,0,0,0,0,0,3239957159690257,0,0,3240827917352997,0]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem W05_8_ok : verifyRow states06 (states05[8]?.getD []) W05_8 = true := by decide +kernel
def W05_9 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,690607790735406,690619784642606,1540750325760046,0,605677765836834,0,3665399022796846,690607830384686,690619824291886,1540750365409326,0,605677884784674,0,3665399062446126,0,1463162428538893,0,0,845143544709163,3162881386168333,1463157630976013,0,0,845150741053483,3162876588605453,0,0,2545198331740203,0,0,0,0,0,0,3819987549962283,0,690607789916206,690619783823406,1540750324940846,0,605677765509154,0,3665399021977646,690607829565486,690619823472686,1540750364590126,0,605677884456994,0,3665399061626926,0,1463162429030413,0,0,845143545036843,3162881386659853,1463157631467533,0,0,845150741381163,3162876589096973,0,0,2545198332067883,0,0,0,0,0,0,3819987550289963,0,0,0,0,0,0,0,0,1539789134315533,730203562721323,0,0,3239508091944973,1539784336752653,730210759065643,0,0,3239503294382093,2430258349752363,0,0,0,0,0,3705047567974443,0,0,0,0,1539789193789453,730203602370603,0,0,3239508151418893,1539784396226573,730210798714923,0,0,3239503353856013,2430258389401643,0,0,0,0,0,3705047607623723,0,0,0,0,0,0,0,0,1927363098787856,0,2042303157452816,0,0,0,2777222577602576,0,0,2892162636267536,1927355902443536,0,2042295961108496,0,0,0,2777215381258256,0,0,2892155439923216,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem W05_9_ok : verifyRow states06 (states05[9]?.getD []) W05_9 = true := by decide +kernel
def W05_10 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,1641467183349822,795110163497004,837734941573174,0,809841671127090,0,3341301282488382,1641467143700542,795110104023084,837735020871734,0,809841750425650,0,3341301242839102,1649063432437804,2112613073305654,0,2084719802859570,0,0,756585565306921,0,0,798970354155573,3344864940113964,0,0,0,3812447172444214,0,0,0,0,3784553901998130,0,0,1641467184169022,795110163988524,837734942228534,0,809841671946290,0,3341301283307582,1641467144519742,795110104514604,837735021527094,0,809841751244850,0,3341301243658302,1649063432765484,2112613073961014,0,2084719803678770,0,0,756585566289961,0,0,798970354647093,3344864940605484,0,0,0,3812447173099574,0,0,0,0,3784553902817330,0,0,0,0,0,0,0,0,1641488050667534,1641646370242569,2067737119866919,1617265155686422,0,0,1691175556956181,0,0,0,2916363625021454,1642898772049956,0,0,2916521944596489,0,0,2917654169436199,0,2892140730040342,0,1641487991193614,1641646310768649,2067737060392999,1617265096212502,0,0,1691175596605461,0,0,0,2916363565547534,1642898692751396,0,0,2916521885122569,0,0,2917654109962279,0,2892140670566422,0,2116135251394581,0,0,0,0,2033072599285796,0,0,0,0,0,0,0,0,0,0,0,0,2966052300963861,0,0,0,0,0,0,0,0,2917776824483876,0,0,0,0,0,0,0]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem W05_10_ok : verifyRow states06 (states05[10]?.getD []) W05_10 = true := by decide +kernel
def W05_11 : Array Nat := #[0,0,0,0,0,0,0,0,0,571943260733480,571943914946600,996914869780520,568170082385953,0,571304811970602,0,2271783247790120,0,1347806119444520,572030808309795,0,0,687841099694120,2622674497454120,1347805465231400,572031026380835,0,0,687841753907240,2622673843241000,1846919466926115,0,0,1112812708741160,0,0,0,606802695372833,2271875592929315,0,0,0,648570037944362,0,2387681086750760,571943260241960,571943914455080,996914869289000,568170081730593,0,571304811479082,0,2271783247298600,0,1347806119936040,572030807654435,0,0,687841099202600,2622674497945640,1347805465722920,572031025725475,0,0,687841753415720,2622673843732520,1846919466270755,0,0,1112812708249640,0,0,0,606802694717473,2271875592273955,0,0,0,648570037452842,0,2387681086259240,0,1386438744064040,1463780473323555,0,0,0,2661307122073640,1386438089850920,1463779601039395,0,0,0,2661306467860520,2117347778314275,0,0,0,0,0,0,0,2738676110213155,0,0,0,0,0,0,0,0,0,0,0,0,1344027275509793,1340779107369002,0,1502336583024680,0,0,0,687928667750435,1768983401512993,0,0,2190691359375402,0,0,2777204961034280,1344026403225633,1340778453155882,0,1502335928811560,0,0,0,687928885821475,1768982529228833,0,0,2190690705162282,0,0,2777204306821160,0,0,1962817326366755,0,0,0,0,0,0,0,0,0,0,0,0,2387773452369955,0,0,0,0]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem W05_11_ok : verifyRow states06 (states05[11]?.getD []) W05_11 = true := by decide +kernel
end E19Data
end

/- DirectRows05_003 -/
section
namespace E19Data
open E19Enum.DirectCells
def W05_12 : Array Nat := #[0,0,1695242374266889,1691732717322262,1846027137105942,1460571745075222,1691380336148491,1502397137960969,2274468932239369,0,1695242381475849,1691732726333462,1846027146117142,1460571754086422,1691380343357451,1502397145169929,2274468939448329,1695242440949769,1691732805632022,1846027225415702,1460571833384982,1691380402831371,1502397204643849,2274468998922249,0,1845706922803203,1460541783326723,0,1927039286558724,2313075183697924,0,0,0,1537173255208963,2695571199180803,0,0,1962237326376963,0,0,0,2735470130872323,0,0,2545502712545284,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1849570161049678,1464405021573198,0,1540684112281675,2699082056253515,0,0,0,1579668868546638,3124392962211918,0,0,2004732939714638,0,0,0,3164291893903438,0,0,2970458599342155,0,0,0,0,0,0,0,0,1849570168258638,1464405028782158,0,1540684117688395,2699082061660235,0,0,0,1579668875755598,3124392969420878,0,0,2004732946923598,0,0,0,3164291901112398,0,0,2970458604748875,0,1849570227732558,1464405088256078,0,1540684157337675,2699082101309515,0,0,0,1579668935229518,3124393028894798,0,0,2004733006397518,0,0,0,3164291960586318,0,0,2970458644398155,0,0,0,0,0,0,0,1961605751029830,0,0,0,2735419060633670,0,0,3236186275266629,0,0,0,0,0,0,0,0,0,3198201571164230,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem W05_12_ok : verifyRow states06 (states05[12]?.getD []) W05_12 = true := by decide +kernel
def W05_13 : Array Nat := #[0,0,3124445951344650,3510690062909463,2738754999173143,3164291630284823,2657021558865935,2777018441482250,4360892567470103,0,3124445958553610,3510690071920663,2738755008184343,3164291639296023,2657021566074895,2777018448691210,4360892576481303,3124446018027530,3510690151219223,2738755087482903,3164291718594583,2657021625548815,2777018508165130,4360892655779863,0,2691795517194241,3543159031971841,3124126936514564,2734286811873280,0,0,2692960365363203,0,1919754907074561,0,0,0,0,3966957985710083,0,0,0,2390692314890244,0,4045116042199041,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2695658995138637,3971978635919437,3124126937169996,2734286812364868,0,0,2692960366018634,0,2425522622054477,0,0,0,0,3966957986365514,0,0,0,2390692315545676,0,4551174009733197,0,0,0,0,0,0,0,0,2695659000545357,3971978641326157,3124126942576716,2734286815969348,0,0,2692960371425354,0,2425522627461197,0,0,0,0,3966957991772234,0,0,0,2390692320952396,0,4551174015139917,0,2695659040194637,3971978680975437,3124126982225996,2734286835793988,0,0,2692960411074634,0,2425522667110477,0,0,0,0,3966958031421514,0,0,0,2390692360601676,0,4551174054789197,0,0,0,0,0,0,0,0,0,0,0,0,2772600172953669,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem W05_13_ok : verifyRow states06 (states05[13]?.getD []) W05_13 = true := by decide +kernel
def W05_14 : Array Nat := #[0,132254550343737,1153792306298938,0,1575590916341822,259034139607101,1235503198126146,2120540806758466,2923867523563578,132254562959417,1153792313507898,0,1575590925353022,259034146816061,1235503208939586,2120540817571906,2923867530772538,1622146554839052,0,1534084889395214,0,1158528134430744,1688848336404504,2967263247319052,1034630724239404,0,1155336446689303,0,1652449096089609,2850147955425290,1533137545216040,0,1158219324047410,1688539526021170,3299905584414764,1534377715220502,0,0,0,0,0,3775328713523223,0,3317162636165129,0,0,0,0,0,0,0,0,0,521999981690976,0,1066659603497060,0,694559451463793,1684958737285233,3177112807587936,0,0,1155304783790193,0,1223656595701861,2779233254195267,0,0,0,0,0,1534375077396584,0,0,0,0,0,3775297050624113,0,3703166626283621,0,521999972679776,0,1066659608903780,0,694559460474993,1684958746296433,3177112798576736,0,0,1155304792801393,0,1223656586690661,2779233245184067,0,0,0,0,0,1534375084605544,0,0,0,0,0,3775297059635313,0,3703166617272421,0,0,0,0,0,1649227709071435,2779555330703428,0,0,0,0,0,0,0,0,0,0,0,0,0,3703779214868555,0,0,0,0,1687873386496092,3204471985848409,0,0,0,0,0,0,3237635139256393,0,0,0,0,0,0,0,0,0,0,0,3707304333230172,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem W05_14_ok : verifyRow states06 (states05[14]?.getD []) W05_14 = true := by decide +kernel
def W05_15 : Array Nat := #[0,641671724154936,183747599646780,0,261449708421183,1608017663672383,770935256924226,1691383677173826,3299520014499900,641671727759416,183747614064700,0,261449699409983,1608017654661183,770935265935426,1691383686185026,3299520028917820,1076907655086092,1107746171207726,0,0,1115132739010573,1646033446092813,3768302050263052,1578711993794614,0,1074237004595214,0,1694944948469785,2424895340134407,1150672975708211,2036871594557491,0,0,3774035988398134,0,0,1691811900047389,3303520548044814,2047109811814429,0,0,0,3784907265884185,0,0,0,0,0,0,0,0,0,524815891578951,0,0,0,654768464937067,1681449320038507,4066127336325191,0,0,1113218403123312,0,1648594236129391,2301306036142168,0,0,0,0,0,0,0,1691809262387318,4157298437079152,2047107174154358,0,0,0,3703435994480751,0,524815882567751,0,0,0,654768473948267,1681449329049707,4066127327313991,0,0,1113218410332272,0,1648594250547311,2301306039746648,0,0,0,0,0,0,0,1691809271398518,4157298444288112,2047107183165558,0,0,0,3703436008898671,0,1497615781150817,0,0,0,1687570267750477,2314338275082308,0,0,0,0,4153309112156257,0,0,0,0,0,0,0,0,4132249991823437,0,0,1959578780713054,0,0,2537265321001041,0,0,0,0,0,0,0,0,0,0,0,0,0,3693082176143454,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem W05_15_ok : verifyRow states06 (states05[15]?.getD []) W05_15 = true := by decide +kernel
end E19Data
end

/- DirectRows05_004 -/
section
namespace E19Data
open E19Enum.DirectCells
def W05_16 : Array Nat := #[0,1649909572157502,1649910226370622,2117324022825014,0,2079034433781810,2510376115978290,2074867990118447,3395385178931254,1649909577564222,1649910231777342,2117324028231734,0,2079034440990770,2510376123187250,2074867995525167,3395385184337974,0,2117295605268504,2071095292805159,2079005797990429,2510347480186909,0,3395356761374744,2117296259481624,2071095728947239,2079006888345629,2510348570542109,0,3395357415587864,2028968508211236,0,2510355527024668,0,2924757014691858,0,0,2071095227432997,2885266316410916,0,0,3353882222837788,0,0,0,0,0,0,0,0,0,0,0,0,1217517005619299,0,1183050856120429,1617585316413549,0,3773639317831779,1217516133335139,0,1183050201907309,1617584662200429,0,3773638445547619,0,0,2042584254627925,0,2879701646131281,0,0,0,0,0,0,3307874298347605,0,0,0,0,1217517011026019,0,1183050863329389,1617585323622509,0,3773639323238499,1217516138741859,0,1183050209116269,1617584669409389,0,3773638450954339,0,0,2042584267243605,0,2879701656944721,0,0,0,0,0,0,3307874310963285,0,0,0,0,0,0,0,0,0,1638786903818322,0,2085051187281998,0,3346808044011595,0,0,0,3344996964024402,0,0,3775297357004878,0,0,0,1638785813463122,0,2085051841495118,0,3346808480153675,0,0,0,3344995873669202,0,0,3775298011217998,0,0,0,0,0,0,2878896855859283,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem W05_16_ok : verifyRow states06 (states05[16]?.getD []) W05_16 = true := by decide +kernel
def W05_17 : Array Nat := #[0,2499805726556218,2499806162698298,1576435749273606,0,2503990559784984,2510376115978265,2542301258301467,4627794885591095,2499805715742778,2499806151884858,1576435752878086,0,2503990566993944,2510376123187225,2542301265510427,4627794890997815,0,2429488330588166,2924883495895095,3353850406256665,3360235962449944,3395353882869787,0,2429488766730246,2924884150108215,3353851278540825,3360236834734104,3395354755153947,0,2461618965463061,0,0,2499932302622740,4592653737738261,0,2896441039667228,0,3694635563827238,0,0,4161652442644508,0,0,0,0,0,0,0,0,0,0,0,0,2001394573066311,0,2079029265449067,3360204299386987,1592417753907272,0,2001394791137351,0,2079030137733227,3360205171671147,1592416663552072,0,0,0,0,2071002618347596,4553677840138337,0,0,0,0,0,0,4161623160668251,0,0,0,0,2001394560450631,0,2079029272658027,3360204306595947,1592417750302792,0,2001394778521671,0,2079030144942187,3360205178880107,1592416659947592,0,0,0,0,2071002630963276,4553677843742817,0,0,0,0,0,0,4161623166074971,0,0,0,0,0,0,0,0,0,1994521393807457,0,0,2499125568389196,0,0,2471482883358811,0,0,0,0,0,0,0,0,1994521829949537,0,0,2499127094886476,0,0,2471483537571931,0,0,0,0,0,0,0,0,0,0,0,3691129049006164,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem W05_17_ok : verifyRow states06 (states05[17]?.getD []) W05_17 = true := by decide +kernel
def W05_18 : Array Nat := #[0,1649880566743102,1174825301524541,2113815124951106,0,1186592328171585,2042890136371265,707369719480379,3820025185157186,1649880573952062,1174825306931261,2113815133962306,0,1186592338985025,2042890147184705,707369715875899,3820025194168386,1649852480471053,2117295605268503,1646136768020520,0,0,1603556282286091,3395356761374743,2109639327334427,0,1688849644830749,2545147453030429,0,4237612735447067,1684793305415730,0,2077704851701782,0,2879701902376975,1183141594644511,2467588306944031,0,3812766713528370,0,0,3346187673518102,0,0,0,0,0,0,0,0,0,0,0,1217231572254820,1685286124994666,0,0,0,1646020253532265,3819645089300586,1677392805806193,0,1183050201907310,1617584662200430,0,3808558992015473,0,0,2085050880901237,0,3346807977328751,0,0,0,0,0,0,3775297050624117,0,0,0,1217231575859300,1685286132203626,0,0,0,1646020260741225,3819645096509546,1677392811212913,0,1183050209116270,1617584669409390,0,3808558997422193,0,0,2085050889912437,0,3346807984537711,0,0,0,0,0,0,3775297059635317,0,0,0,1681458608783437,0,0,0,0,4240773699092557,1681281098956895,0,0,0,3770814252564553,0,0,0,3812447285166175,0,0,0,0,0,0,0,0,2119853362626638,0,3343296664125516,0,0,0,0,0,0,3810099532349518,0,0,0,0,2544895844761686,0,2918450882068565,0,0,0,0,0,0,0,0,3385229762478166,0,0,0,0,0,0,0]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem W05_18_ok : verifyRow states06 (states05[18]?.getD []) W05_18 = true := by decide +kernel
def W05_19 : Array Nat := #[0,4624542026874946,4624542681088066,4627744753008694,4124932335288365,0,4171201231339571,4241415962869809,4115264302694448,4624542034083906,4624542688297026,4627744756613174,4124932338892845,0,4171201238548531,4241415970078769,4115264295485488,0,4627109441781785,4592065643724827,4544055516119089,4592329291612189,3306526351933466,0,4627110095994905,4592066079866907,4544056170332209,4592330163896349,3306527660359706,0,4592073232629779,3690664381235235,0,0,4156493863239697,4544205309132843,0,3770246873333776,0,3240825695354910,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4623570760089712,4507831518249067,0,4085893037670508,4237522193203318,0,4623571632373872,4507832608604267,0,4085892383457388,4237523065487478,0,4592072975564897,0,0,0,4117863630848093,0,0,4237698354954331,0,0,0,0,0,0,0,0,4623570765496432,4507831523655787,0,4085893044879468,4237522200412278,0,4623571637780592,4507832614010987,0,4085892390666348,4237523072696438,0,4592072977367137,0,0,0,4117863643463773,0,0,4237698358558811,0,0,0,0,0,0,0,0,0,0,0,0,0,4553150432624717,4579188987084894,0,0,0,4502058350592091,0,4152740819025994,0,4048249899499599,0,0,0,0,0,4553150868766797,4579189423226974,0,0,0,4502059004805211,0,4152739946741834,0,4048249027215439,0,0,0,0,0,3652129660354644,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem W05_19_ok : verifyRow states06 (states05[19]?.getD []) W05_19 = true := by decide +kernel
end E19Data
end

/- DirectRows05_005 -/
section
namespace E19Data
open E19Enum.DirectCells
def W05_20 : Array Nat := #[0,1192946283724865,1192947156009025,2085367218749490,2085419991941169,2001333825126431,0,1652732607447092,3360235596759091,1192946276515905,1192947148800065,2085367224156210,2085419997347889,2001333832335391,0,1652732602040372,3360235602165811,0,2120488383365171,2545497282560049,2461410877849631,1192658214830132,0,3395356761374770,2120489037578291,2545497936773169,2461411750133791,1192657560617012,0,3395357415587890,2510381394575403,0,0,2077705069772837,2892828714680358,2426392860016670,0,0,2970458598686763,0,0,0,0,3317452369674277,0,0,0,0,0,0,0,0,0,0,1660062896701562,767135458017394,1576343521280119,0,0,3819964345303162,1660063768985722,767136112230514,1576344393564279,0,0,3819965217587322,2084816000368732,0,0,2120171400314978,2935255984291935,2043914138337366,0,0,3359684378378334,0,0,0,0,0,0,0,1660062903910522,767135463424114,1576343514071159,0,0,3819964352512122,1660063776194682,767136117637234,1576344386355319,0,0,3819965224796282,2084816003973212,0,0,2120171405721698,2935255987896415,2043914143744086,0,0,3359684381982814,0,0,0,0,0,0,0,0,0,0,0,0,2119936883834974,0,0,0,3395332993761375,2503991169433686,0,0,3394805261844572,0,0,0,0,3784875691294818,0,2119937319977054,0,0,0,3395333429903455,2503991823646806,0,0,3394805697986652,0,0,0,0,3784876345507938,0,0,0,0,2467899239055444,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem W05_20_ok : verifyRow states06 (states05[20]?.getD []) W05_20 = true := by decide +kernel
def W05_21 : Array Nat := #[0,880143003074621,578812537159735,609730667069479,536374256025649,575877388779569,0,694999914987575,1730060488785981,880142994063421,578812538961975,609730672476199,536374263234609,575877395988529,0,694999916789815,1730060479774781,1853688933335095,1034689537884199,1811250717081649,1850753849835569,0,1969876311162935,0,0,0,568181134868513,574627859906613,609719873454121,2278647676190775,0,0,570744232755242,0,2309565766451239,0,0,644865379942433,3511085688504369,0,0,3550588821258289,729737865379893,0,2394835054018615,0,0,0,0,0,0,0,0,921677685801060,528602518569062,1343474158878824,1383267544186984,0,1154632946565220,0,0,0,1000863760793692,0,1077174513254489,2196553914368100,0,0,0,0,1378520004280422,0,0,1154812756050012,2618350387445864,0,0,2658143772754024,0,0,2429509175132260,921677678592100,528602509557862,1343474153472104,1383267538780264,0,1154632939356260,0,0,0,1000863764398172,0,1077174515056729,2196553907159140,0,0,0,0,1378519995269222,0,0,1154812759654492,2618350382039144,0,0,2658143767347304,0,0,2429509167923300,0,0,1850781394288732,0,1502133340815449,0,0,0,0,0,0,0,0,2004730389545052,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2700698880000092,1111622215024727,0,1927092083671129,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2854647875256412,0,0,0,0]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem W05_21_ok : verifyRow states06 (states05[21]?.getD []) W05_21 = true := by decide +kernel
def W05_22 : Array Nat := #[0,914232348098619,613592707153967,574286276771888,574626664038452,652467121766452,0,768016663429168,2189108576665659,914232340889659,613592710758447,574286280376368,574626669445172,652467127173172,0,768016667033648,2189108569456699,1463510340649007,1849162694574128,1849503103467572,1927343561195572,0,2042893081231408,0,613581911572533,0,0,566888431534112,691132116746293,2313427826360367,0,609982300241962,0,644261126881314,2699080180285488,0,0,686661747753002,3124379332034612,0,0,3202219789762612,0,0,2892810566942768,0,0,0,0,0,0,0,0,917748719698023,1385193765683305,1385589564620920,1463720274903160,0,1617263876096105,0,998926756495450,0,0,0,1192947395706970,2192624948265063,0,1081270674964578,0,1153862838599773,2660069994250345,0,0,1196289846231138,2660465793187960,0,0,2738596503470200,0,0,2892140104663145,917748714291303,1385193760276585,1385589559214200,1463720269496440,0,1617263870689385,0,998926747484250,0,0,0,1192947386695770,2192624942858343,0,1081270680371298,0,1153862842204253,2660069988843625,0,0,1196289851637858,2660465787781240,0,0,2738596498063480,0,0,2892140099256425,1694659539189850,0,0,0,1579640367923290,0,0,1931188330086498,0,2003780472094813,0,0,0,2046207501353058,0,0,0,0,0,0,0,0,0,0,1150240197427287,2273803230167130,0,0,0,0,0,0,0,0,0,2467823869378650,0,0,0,0,0,0,3206064558653538,0,0,2853697957806173,0,0,0,0,0,3321083729920098,0,0,0,0]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem W05_22_ok : verifyRow states06 (states05[22]?.getD []) W05_22 = true := by decide +kernel
def W05_23 : Array Nat := #[0,364473648332863,410107939799106,841466631536706,711266345533504,329672672624705,802822500433985,0,3351960758272063,364473653739583,410107945205826,841466636943426,711266340126784,329672681635905,802822507642945,0,3351960763678783,1256864238714935,1221373024419886,0,0,1617327446671400,1217589491875887,2071078501335084,1217223721205805,1603681433272359,0,1660114641961011,0,2502625214054446,2031844948131879,1225584761159731,0,0,3394438660505655,0,0,1221159641825332,0,1151499028807711,0,3304386508144680,0,0,3773729903984687,0,0,0,0,0,0,0,0,828040082636906,830901371125872,0,0,1234513139875962,0,2866945787904080,788404600586341,788557230489715,0,1269925477990517,0,3808788557742192,1606566821150835,835397995970677,0,0,3390580443627626,0,0,0,0,726511241871481,0,3768294510182522,0,0,0,828040088043626,830901378334832,0,0,1234513147084922,0,2866945778892880,788404607795301,788557235896435,0,1269925485199477,0,3808788564951152,1606566826557555,835398003179637,0,0,3390580449034346,0,0,0,0,726511249080441,0,3768294517391482,0,0,0,1681137172070497,0,0,1659763811369055,0,2489389786808409,0,0,0,0,2923474802688089,0,0,0,0,0,0,0,0,0,3338234144931930,1599860787036242,0,0,0,2962401355612257,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3346837265530975,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem W05_23_ok : verifyRow states06 (states05[23]?.getD []) W05_23 = true := by decide +kernel
end E19Data
end

/- DirectRows05_006 -/
section
namespace E19Data
open E19Enum.DirectCells
def W05_24 : Array Nat := #[827360845086778,436290998353976,0,0,1293992470364222,522793792880702,110606176174143,325416250982456,2986687791841338,58526097817656,904679807139902,0,866162356633663,0,149903270297662,290965991342138,3407783244513336,1336077059604542,412705967718463,0,568502984130622,0,767700427489338,3457094220922938,0,0,835396272373825,1343422958387265,757458437980223,0,869651147079745,0,107766964961345,332509276487742,3415514335068222,568563798097985,0,1185751556177982,0,0,0,3455413485977663,0,3510355475906622,3650193357291576,823495101890631,0,0,1329463745167466,0,578028669419626,711423137300547,3021456863969347,0,0,0,522761815572579,0,798957771898951,3449634812969027,0,0,0,0,0,0,0,0,0,0,0,1330387438223474,0,1181598459740259,0,0,0,3494339015721066,0,3938480875028586,3639578769080391,900526710702179,0,0,0,0,753593974538307,3878160756490311,0,0,0,574512225239154,1178908045230186,0,0,0,0,0,0,0,0,1221222830981226,0,0,0,0,0,3510323498598499,2875168680919111,0,0,1372443047444594,0,1610305297694826,0,0,0,0,799325010739306,3882330069319786,0,0,0,0,0,0,3540048206970986,0,0,2779203646996547,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,715119976693874,0,0,0,0,0,3042887903559794,3682372294656099,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem W05_24_ok : verifyRow states06 (states05[24]?.getD []) W05_24 = true := by decide +kernel
def W05_25 : Array Nat := #[2306138588200965,2306138647674885,2306139083816965,2773561557565442,2387209021276162,3652129652654082,3239971025633282,2924888684707842,4083735200808962,0,0,2773561564774473,2387209028485193,3652129659863113,3239971032842313,2924888691916873,4083735208017993,0,2773561624248393,2387209087959113,3652129719337033,3239971092316233,2924888751390793,4083735267491913,2773562060390473,2387209524101193,3652130155479113,3239971528458313,2924889187532873,4083735703633993,0,0,0,2460669567057990,0,0,0,0,3619621629542470,3199045678448710,0,0,0,0,0,0,0,2773561565265993,2387209028976713,3652129660354633,3239971033333833,2924888692408393,4083735208509513,0,2773561624739913,2387209088450633,3652129719828553,3239971092807753,2924888751882313,4083735267983433,2773562060881993,2387209524592713,3652130155970633,3239971528949833,2924889188024393,4083735704125513,0,0,0,2460669567713350,0,0,0,0,3619621630197830,3199045679104070,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2460669573120126,0,0,0,0,3619621635604606,3199045684510846,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2460669612769406,0,0,0,0,3619621675253886,3199045724160126,0,0,0,0,0,0,0,0,2460669830840446,0,0,0,0,3619621893324926,3199045942231166,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem W05_25_ok : verifyRow states06 (states05[25]?.getD []) W05_25 = true := by decide +kernel
def W05_26 : Array Nat := #[1652800763412489,1652800803061769,2074276468080660,1606452438548513,2116770881290268,2542309911183388,2077759498731536,2077759498731537,2503020317163540,0,1224355106242661,0,1691811886121077,2117350916014197,1617680182394984,1652800741458025,2499811185705061,1224355145891941,0,1691811965419637,2117350995312757,1617680241868904,1652800800931945,2499811225354341,1691123689635932,0,2113865980231758,1617357322403914,0,2496039839252556,1649382493798486,2500460553584726,0,0,2966579769098332,0,0,0,2963492777246798,0,0,0,0,2892813401866314,0,0,1224355107881061,0,1691811886448757,2117350916341877,1617680182722664,1652800741785705,2499811187343461,1224355147530341,0,1691811965747317,2117350995640437,1617680242196584,1652800801259625,2499811226992741,1691123690291292,0,2113865980723278,1617357324042314,0,2496039839744076,1649382494453846,2500460554240086,0,0,2966579769753692,0,0,0,2963492777738318,0,0,0,0,2892813403504714,0,0,0,0,0,0,0,0,0,0,1604586227875986,1659853180846221,0,2496039843348605,0,0,0,0,0,0,0,0,2878881297121426,0,0,0,0,3360267785093261,0,0,0,1604586386473106,1659853220495501,0,2496039863173245,0,0,0,0,0,0,0,0,2878881455718546,0,0,0,0,3360267824742541,0,0,2071321216532609,0,0,2916596624015497,0,0,0,0,0,0,0,0,2892234599710846,0,0,0,0,2895811182837889,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem W05_26_ok : verifyRow states06 (states05[26]?.getD []) W05_26 = true := by decide +kernel
def W05_27 : Array Nat := #[2924888953733130,2924888993382410,2879782478069768,1916588492144681,2924889164267541,2928952700026899,3360267995627539,2924889164267538,4627800899993621,0,2879778643558467,0,2924888931778666,2503996101673073,3360241136681073,2924888691916911,4627800667504746,2879778663383107,0,2924888991252586,2503996161146993,3360241196154993,2924888751390831,4627800726978666,2384043132600409,0,2925467293859917,3784905106964557,3346914002616395,0,2419163451801695,0,0,2496106765271125,4550197705031775,0,2896444197355598,0,0,0,0,4161655081287758,0,0,0,0,2879778645033027,0,2924888932106346,2503996102164593,3360241137172593,2924888692408431,4627800667832426,2879778664857667,0,2924888991580266,2503996161638513,3360241196646513,2924888751882351,4627800727306346,2384043133091929,0,2925467294351437,3784905107456077,3346914003107915,0,2419163452457055,0,0,2496106765926485,4550197705687135,0,2896444198010958,0,0,0,0,4161655081943118,0,0,0,0,0,0,0,0,0,0,0,0,1990938764165260,3703428834181260,3343399554007165,0,0,0,0,0,0,0,2896441566740621,0,0,0,0,4161652450672781,0,0,0,0,0,1990938922762380,3703428992778380,3343399593656445,0,0,0,0,0,0,0,2896441626214541,0,0,0,0,4161652510146701,0,0,0,0,0,0,2071148504268937,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem W05_27_ok : verifyRow states06 (states05[27]?.getD []) W05_27 = true := by decide +kernel
end E19Data
end

/- DirectRows05_007 -/
section
namespace E19Data
open E19Enum.DirectCells
def W05_28 : Array Nat := #[1691380365312011,1691380404961291,2120201185935377,2120201185935397,2313101594214437,1927355949629477,1648884483440672,1927355949629457,2313101594214417,0,1695242403266665,1695242165371000,1849510198558840,1463764553973880,0,1502397166960745,2274468961239145,1695242442915945,1695242224844920,1849510258032760,1463764613447800,0,1502397206610025,2274469000888425,0,2316963608412258,1931217963827298,0,1927039286558813,2313075183698013,0,0,0,1969533699768418,2741895746601058,0,0,2394544997744738,0,0,0,2781161399992418,0,0,2545502712545373,0,1695242403430505,1695242165534840,1849510198722680,1463764554137720,0,1502397167124585,2274468961402985,1695242443079785,1695242225008760,1849510258196600,1463764613611640,0,1502397206773865,2274469001052265,0,2316963608903778,1931217964318818,0,1927039287050333,2313075184189533,0,0,0,1969533700259938,2741895747092578,0,0,2394544998236258,0,0,0,2781161400483938,0,0,2545502713036893,0,0,0,0,0,0,0,0,1385277079634064,1000111940157584,0,1111521401323654,2656245494988934,0,0,0,1154008162222224,3085058405580944,0,0,1579072233390224,0,0,0,3124957337272464,0,0,3236498731417734,0,1385276980510864,1000111841034384,0,1111521302200454,2656245395865734,0,0,0,1154008063099024,3085058306457744,0,0,1579072134267024,0,0,0,3124957238149264,0,0,3236498632294534,0,0,0,0,0,0,0,2003718757990538,0,0,0,3163567964733578,0,0,3236186275266696,0,0,0,0,0,0,0,0,0,2777071501557898,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem W05_28_ok : verifyRow states06 (states05[28]?.getD []) W05_28 = true := by decide +kernel
def W05_29 : Array Nat := #[2657021609820175,2657021629644815,3163078613319698,3591464996782123,2780871171358763,3206117549916203,2266832171417634,2777018728366098,4016711375339563,0,3085813387182191,3475218618695798,2317276443197558,2742522821754998,0,2777018252410991,3900464997253238,3085813407006831,3475218697994358,2317276522496118,2742522901053558,0,2777018272235631,3900465076551798,0,3163078589399134,3589195725619294,3124126936514653,2734286811873361,0,0,2692960365363279,0,2777018704445534,0,0,0,0,3966957985710159,0,0,0,2390692314890333,0,4477133461012574,0,3085813387346031,3475218619023478,2317276443525238,2742522822082678,0,2777018252574831,3900464997580918,3085813407170671,3475218698322038,2317276522823798,2742522901381238,0,2777018272399471,3900465076879478,0,3163078589890654,3589195726110814,3124126937170013,2734286812364881,0,0,2692960366018639,0,2777018704937054,0,0,0,0,3966957986365519,0,0,0,2390692315545693,0,4477133461504094,0,0,0,0,0,0,0,0,2234877727948931,3086241242726531,0,2734286815969410,0,0,1807220554219647,0,1540101868011651,0,0,0,0,3081218174566527,0,0,0,0,0,3665463003136131,0,2234877609001091,3086241123778691,0,2734286835794050,0,0,1807220474921087,0,1540101749063811,0,0,0,0,3081218095267967,0,0,0,0,0,3665462884188291,0,0,0,0,0,0,0,0,0,0,0,0,2772600172953736,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem W05_29_ok : verifyRow states06 (states05[29]?.getD []) W05_29 = true := by decide +kernel
def W05_30 : Array Nat := #[1617677567672342,1617677627146262,2120251560345628,2077759545917456,2074276468080670,2503020317163550,1575184322478122,2077759498731557,2970458862469148,0,1695290140999797,1617680204185704,1150628082892921,2001415890124921,0,1652798104780920,2970455967907957,1695290200473717,1617680243834984,1150628162191481,2001415969423481,0,1652798184079480,2970456027381877,2120253935206491,0,2542305136885846,1659853174784098,0,2502715648000085,1610396058665039,2036515593666639,0,0,2545502712545371,0,0,0,2966683156562006,0,0,0,0,3360267779031138,0,0,1695290141163637,1617680204349544,1150628084531321,2001415891763321,0,1652798105108600,2970455968071797,1695290200637557,1617680243998824,1150628163829881,2001415971061881,0,1652798184407160,2970456027545717,2120253935698011,0,2542305137377366,1659853175439458,0,2502715648491605,1610396060303439,2036515595305039,0,0,2545502713036891,0,0,0,2966683157053526,0,0,0,0,3360267779686498,0,0,0,0,0,0,0,0,1694659499540623,0,2079030404464788,0,0,2502713015419022,1617771120148629,2043890655150229,0,0,2970405831557263,0,0,0,2928076696371348,0,0,0,0,0,0,1694659539189903,0,2079030463938708,0,0,2502713055068302,1617771179622549,2043890714624149,0,0,2970405871206543,0,0,0,2928076755845268,0,0,0,0,0,0,0,2036555677122689,0,0,2077759545917577,0,0,0,0,0,0,0,0,2892234599710858,0,0,0,0,2460643444244609,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem W05_30_ok : verifyRow states06 (states05[30]?.getD []) W05_30 = true := by decide +kernel
def W05_31 : Array Nat := #[3085368760320007,3513867668439086,2249190483640366,3099690873241646,2215422837309486,3065635373137966,2215075469967367,2249303682334727,3939411713966126,0,3481888081592432,3907146672128112,3447544727715952,3873666879570032,2175421477601368,2245115673559128,0,0,3057223893237868,0,3023110822379628,2615797020180592,2825138676449392,0,0,0,1815315386777708,1804518471516272,0,3906846328832108,2239698422087788,0,2229777062051952,0,0,0,0,1979516773908592,3872445404201068,0,2405638925762672,0,1002747691417688,4315924642938992,4525266299207792,0,3481888082083952,3907146672619632,3447544728207472,3873666880061552,2175421478912088,2245115674869848,0,0,3057223893729388,0,3023110822871148,2615797020672112,2825138676940912,0,0,0,1815315387269228,1804518472007792,0,3906846329323628,2239698422579308,0,2229777062543472,0,0,0,0,1979516774400112,3872445404692588,0,2405638926254192,0,1002747692728408,4315924643430512,4525266299699312,0,0,0,0,0,0,0,0,0,2240179193528451,1804742295797890,0,0,2663698667520131,0,3072867778478210,0,0,0,0,1978502826967170,0,0,3177567391989890,0,2410024675491964,0,0,0,0,0,0,0,0,0,0,1803767518249091,0,0,0,0,0,0,0,1979946021109891,0,1525825232814210,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3928258986066051,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4103286073835651,0,0,0,3652355664855170]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem W05_31_ok : verifyRow states06 (states05[31]?.getD []) W05_31 = true := by decide +kernel
end E19Data
end

/- DirectRows05_008 -/
section
namespace E19Data
open E19Enum.DirectCells
def W05_32 : Array Nat := #[4627797834711063,4627797874360343,4621122739650581,4627800947179539,3689848571576356,3690719329239075,3703927019847718,4241474750300203,4160346282803253,0,4621120082985066,4627774084628593,3689841622630515,3690712380293234,3703137374290030,4241123124101238,0,4621120122634346,4627774104453233,3689841682104435,3690712439767154,3703137453588590,4241123223224438,0,4627800923258977,0,0,4170941004103775,4234796566036572,4111842945515610,3657602495692882,4161628694691934,0,4241131507957851,0,0,0,0,4585421171834978,3708277952921686,0,0,0,0,0,0,4621120083148906,4627774084792433,3689841624268915,3690712381931634,3703137375928430,4241123124592758,0,4621120122798186,4627774104617073,3689841683742835,3690712441405554,3703137455226990,4241123223715958,0,4627800923750497,0,0,4170941004595295,4234796566528092,4111842947154010,3657602497331282,4161628695347294,0,4241131508613211,0,0,0,0,4585421172654178,3708277953740886,0,0,0,0,0,0,0,0,0,0,0,0,4627774540759179,0,0,4170938371522705,3760286833459333,0,4043582921523332,4544099552706703,0,4237273579602061,0,0,0,0,0,3708248719605909,0,0,0,0,0,4627774560583819,0,0,4170938411171985,3760286714511493,0,4043582802575492,4544099592355983,0,4237273639075981,0,0,0,0,0,3708248779079829,0,0,0,0,0,0,0,0,3770169416499337,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem W05_32_ok : verifyRow states06 (states05[32]?.getD []) W05_32 = true := by decide +kernel
def W05_33 : Array Nat := #[1263581465231372,1224911681044486,1599776671088684,1224951488921655,2078167338762295,1229094204293174,1660464909762614,1224911681044525,2116770928476172,761610103930951,0,0,1174265437306980,715930049495139,810175075532912,834762087710827,1478450829803616,641497112330320,761650183290986,1193126435143786,0,0,799921077862501,1617965958676551,0,0,758450603376762,1621192014315642,1213450259578989,0,1136247877714030,0,771574356459637,0,2870854936739940,1187033944637557,0,0,0,0,0,2925469714432112,0,2853626908262499,3812771750953067,761610105569351,0,0,1174265438945380,715930051133539,810175075860592,834762088202347,1478450831278176,641497113804880,761650183782506,1193126435635306,0,0,799921078190181,1617965960314951,0,0,758450604032122,1621192014971002,1213450260070509,0,1136247878205550,0,771574357114997,0,2870854938378340,1187033945292917,0,0,0,0,0,2925469714759792,0,2853626909900899,3812771751444587,0,0,1153852439675019,0,0,1221048552571005,2642778240368763,0,0,0,0,0,0,0,0,0,0,0,1180009604956303,0,0,0,0,0,3220374459596939,0,4092746978017419,3336295810580620,0,0,0,0,1217186732523653,0,1136247267246215,0,0,0,2840758058434699,0,0,0,0,0,0,0,0,0,2502801155768445,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3320688149053583,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem W05_33_ok : verifyRow states06 (states05[33]?.getD []) W05_33 = true := by decide +kernel
def W05_34 : Array Nat := #[1646124954664974,1649871890923533,2117351433584665,1646045834526760,2071083737169959,2117351433584691,2545502736465971,2074857020375087,2545502736465945,1217313788477540,1688909620265072,0,0,1650593386741882,2085130245816442,746051787898983,2545212226027632,1692303497543787,0,707448037621862,1183054453555308,1617591312629868,0,3395330374778987,1260040879554682,1179046936166515,0,2085392444538997,0,2924742883655791,0,716016893214839,1578705055170679,0,3391219059671162,0,0,1646124948603000,2885266591498355,0,0,3353882462699637,0,0,0,1217313788641380,1688909620428912,0,0,1650593387069562,2085130246144122,746051789373543,2545212226191472,1692303497871467,0,707448039260262,1183054455193708,1617591314268268,0,3395330375106667,1260040880046202,1179046936658035,0,2085392445030517,0,2924742883983471,0,716016893870199,1578705055826039,0,3391219060162682,0,0,1646124949258360,2885266591989875,0,0,3353882463191157,0,0,0,1248832210616459,0,0,1215013932155025,1659129125519505,0,3808161693614219,0,0,0,1617618807439502,0,2879692323143810,0,0,0,0,0,0,0,0,0,0,0,3307874572288142,0,0,0,0,1171384617779332,0,1652406966763666,0,3343257629409405,0,0,0,0,0,0,0,0,3302562797895812,0,0,3342662731612306,0,0,0,0,0,2084732803563668,0,2918338139340942,0,0,0,2411428597022848,0,0,0,0,0,0,0,0,0,0,0,0,3346837265531028,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem W05_34_ok : verifyRow states06 (states05[34]?.getD []) W05_34 = true := by decide +kernel
def W05_35 : Array Nat := #[1263897648414744,1263897906135067,1695295216271387,1263581029089330,2116770928476210,1263897668239409,2120253959127089,1224911462973488,2545212483911704,835052203458673,1263898104217707,0,1688619129815162,0,803118098432114,792899293593705,1649870106542179,742132535869512,0,1220206780498029,792899372892264,1269985115258998,0,2120253522821227,788784174121069,0,835396335452278,1652449096089704,0,2541405615636593,792353358561399,0,802830500413561,0,2541649837342842,1183141416222841,0,0,0,0,0,2886427601715314,0,0,3352283195228265,835052203786353,1263898104381547,0,1688619129979002,0,803118098759794,792899295232105,1649870106706019,742132537344072,0,1220206782136429,792899374530664,1269985115914358,0,2120253522985067,788784175759469,0,835396336107638,1652449097728104,0,2541405615964273,792353358889079,0,802830500905081,0,2541649837506682,1183141416878201,0,0,0,0,0,2886427602206834,0,0,3352283196866665,1210053965824140,0,1252168895774865,0,1227726006763655,0,2109899232460939,0,0,0,1660082988073103,0,2541402961264779,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2471308565299334,0,0,1256811251548301,1694594117877901,0,2066278323732620,0,0,0,0,0,1685394791055509,0,0,0,0,0,2925353246802063,0,0,0,0,0,1269935857090709,0,2955145041756305,0,0,0,0,0,0,2457926338560135,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem W05_35_ok : verifyRow states06 (states05[35]?.getD []) W05_35 = true := by decide +kernel
end E19Data
end

/- DirectRows05_009 -/
section
namespace E19Data
open E19Enum.DirectCells
def W05_36 : Array Nat := #[2005310597283869,1193997196902429,1622149173821469,1534085724160026,1537859007365151,1151505618616372,1966010627440692,1151503953346591,2858421118812189,1151500364922989,1151499274567788,2005313233797238,0,0,1502387316244600,761631197347959,1962812496527470,1151498937548910,1193999813591158,1070778992640119,0,1116032500121720,0,2387771140259948,1622151572439158,1927083164549239,687881831628920,0,0,2390964354498669,1499228791029881,0,0,726518801940601,2433464992645238,0,0,1140059222261876,0,0,0,3199029370798200,0,0,2892811003084919,1151500365086829,1151499274731628,2005313233961078,0,0,1502387317883000,761631198986359,1962812496691310,1151498937712750,1193999813754998,1070778994278519,0,1116032501760120,0,2387771140423788,1622151572602998,1927083166187639,687881833267320,0,0,2390964354662509,1499228791357561,0,0,726518802268281,2433464992809078,0,0,1140059222917236,0,0,0,3199029372436600,0,0,2892811004723319,1193905349345425,1035526022840453,0,0,1077369910313104,0,2739325049979025,1035525150556291,0,0,0,0,3167477244969105,0,0,0,1229064705228948,1846922567762055,0,0,0,0,0,0,0,0,0,2032298216734870,1151419777925255,1028304957194390,0,0,0,2471974633554065,1499608910807188,0,0,0,2696755560857731,0,0,0,0,0,0,0,0,0,0,1930954101964948,0,0,0,2699948993167493,0,0,0,0,0,0,3160366305198224,0,0,0,0,0,1527000933089427,0,0,0,0,0,0,2935285530214548,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem W05_36_ok : verifyRow states06 (states05[36]?.getD []) W05_36 = true := by decide +kernel
def W05_37 : Array Nat := #[2734286835793920,2734286832025668,3152224123535449,3587955575767137,2777388136939617,3202924768051297,2734286832025681,2496054252093529,4438158080327777,2734286835630148,3152224127139929,3587955579371617,2777388140544097,3202924771655777,2734286835630161,2496054255698009,4438158083932257,0,3587636539474059,2391061988884619,3241554745999499,2734286833664130,0,4438129296588939,0,2730777394626705,3582140909404305,2737798627901582,0,0,0,2731592980316306,0,2499247010037905,0,0,0,0,4005590600663186,0,0,0,2467609481625742,0,4624608145162385,2734286835793988,3152224127303769,3587955579535457,2777388140707937,3202924771819617,2734286835794001,2496054255861849,4438158084096097,0,3587636539801739,2391061989212299,3241554746327179,2734286833991810,0,4438129296916619,0,2730777395118225,3582140909895825,2737798628393102,0,0,0,2731592980807826,0,2499247010529425,0,0,0,0,4005590601154706,0,0,0,2467609482117262,0,4624608145653905,0,3587636541603979,2391061991014539,3241554748129419,2734286835794050,0,4438129298718859,0,2730777398722705,3582140913500305,2737798631997582,0,0,0,2731592984412306,0,2499247014133905,0,0,0,0,4005590604759186,0,0,0,2467609485721742,0,4624608149258385,0,0,0,0,0,0,0,2692960411074713,0,0,0,0,0,0,3966958031421593,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem W05_37_ok : verifyRow states06 (states05[37]?.getD []) W05_37 = true := by decide +kernel
def W05_38 : Array Nat := #[1649894570311681,1692361502801997,1688530648842335,2116691764920415,1646121283338322,1692390288179294,2120544207913054,1649894566543450,2120517821317197,1692361506406477,1688530652446815,2116691768524895,1646121286942802,1692390291783774,2120544211517534,1649894570147930,2120517824921677,0,1691733023703185,1179044345200772,1225574969753743,1192976467804291,0,1649839396208780,1093692234219670,0,0,1196523524014228,0,2113489393336465,0,1611913527705748,0,0,0,0,0,1221162520330384,2035354583449732,0,0,2036515593666691,0,2510039127736463,0,1692361506570317,1688530652610655,2116691768688735,1646121287106642,1692390291947614,2120544211681374,1649894570311770,2120517825085517,0,1691733024030865,1179044346839172,1225574970245263,1192976469442691,0,1649839396536460,1093692235694230,0,0,1196523524669588,0,2113489393664145,0,1611913528361108,0,0,0,0,0,1221162520821904,2035354585088132,0,0,2036515595305091,0,2510039128227983,0,0,1691733025833105,1179044363059332,1225574973849743,1192976485662851,0,1649839398338700,1093692250112150,0,0,1196523530076308,0,2113489395466385,0,1611913533767828,0,0,0,0,0,1221162524426384,2035354601308292,0,0,2036515611525251,0,2510039131832463,0,0,0,0,0,0,0,0,1604508098969755,0,0,0,0,0,0,2870903108649112,0,0,2914163387351193,0,3351881248686233,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2892162636267675,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem W05_38_ok : verifyRow states06 (states05[38]?.getD []) W05_38 = true := by decide +kernel
def W05_39 : Array Nat := #[2924889211453442,2924888989614153,2924889207685193,2460669304094803,2457450139402324,2879477353267284,3317178205061204,2457463332618327,4160361875128404,2924888993218633,2924889211289673,2460669311303763,2457450146611284,2879477360476244,3317178212270164,2457463338025047,4160361882337364,0,1993243997061248,2032478226432135,2875952149053575,3316845778944135,0,4160319701565575,1993244215132288,2032478444503175,2875952367124615,3316845997015175,0,4160319919636615,0,0,0,2496106765271178,0,0,0,0,3694638721515649,2851455051448449,0,0,0,0,0,2924888993382473,2924889211453513,2460669311795283,2457450147102804,2879477360967764,3317178212761684,2457463339499607,4160361882828884,0,1993243998535808,2032478228070535,2875952150691975,3316845780582535,0,4160319703203975,1993244216606848,2032478446141575,2875952368763015,3316845998653575,0,4160319921275015,0,0,0,2496106765926538,0,0,0,0,3694638722171009,2851455052103809,0,0,0,0,0,0,1993244012953728,2032478244290695,2875952166912135,3316845796802695,0,4160319719424135,1993244231024768,2032478462361735,2875952384983175,3316846014873735,0,4160319937495175,0,0,0,2496106771333258,0,0,0,0,3694638727577729,2851455057510529,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3694638767227031,2851455097159831,0,0,0,0,0,0,0,0,0,0,0,0,0,3694638985298071,2851455315230871,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem W05_39_ok : verifyRow states06 (states05[39]?.getD []) W05_39 = true := by decide +kernel
end E19Data
end

/- DirectRows05_010 -/
section
namespace E19Data
open E19Enum.DirectCells
def W05_40 : Array Nat := #[1617942801530883,1660438301327438,1617942797762634,1660121880248406,2120253955358806,1617942797762639,1660438519398498,2120544207913058,2545502732697678,1660438304931918,1617942801367114,1660121883852886,2120253958963286,1617942801367119,1660438523002978,2120544211517538,2545502736302158,1660438521036941,0,1660174437007508,1622124965806229,0,1227758580613264,2042901324185746,1235134331863189,2120251536425109,1108950882959487,0,0,2120544209551501,1490613801533587,0,0,0,2545159708590228,0,0,0,0,0,0,2542309956239509,0,2467593409904784,0,1660438305095758,1617942801530954,1660121884016726,2120253959127126,1617942801530959,1660438523166818,2120544211681378,2545502736465998,1660438521364621,0,1660174437335188,1622124966133909,0,1227758582251664,2042901324513426,1235134332354709,2120251536916629,1108950884434047,0,0,2120544209879181,1490613803008147,0,0,0,2545159708917908,0,0,0,0,0,0,2542309956567189,0,2467593411543184,0,1660438523166861,0,1660174439137428,1622124967936149,0,1227758598471824,2042901326315666,1235134335959189,2120251540521109,1108950898851967,0,0,2120544211681421,1490613817426067,0,0,0,2545159710720148,0,0,0,0,0,0,2542309958369429,0,2467593427763344,0,0,1578753909145755,1576408991252631,0,0,1617942801531033,0,0,0,0,0,0,0,0,0,0,0,2001395211059355,0,0,0,1494209293435034,0,0,0,2077850699612315,0,0,0,0,0,0,2461499809218711,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem W05_40_ok : verifyRow states06 (states05[40]?.getD []) W05_40 = true := by decide +kernel
def W05_41 : Array Nat := #[2499827539066884,2924757056634955,2499827535298636,2963387032944732,2496054252093525,2542309954601051,2970458858700891,2499827535298653,4241448189050972,2924757060239435,2499827538903116,2963387036549212,2496054255698005,2542309958205531,2970458862305371,2499827538903133,4241448192655452,2499827536937085,0,2496054035660942,2967213090979983,3395361995079823,2879672680857734,0,1642561318994053,0,2113865980231821,2545207662428301,0,3773727505203333,2534710594846868,0,2934968409211029,0,0,0,0,0,3812771750953108,0,0,3775302326927509,0,0,0,2924757060403275,2499827539066956,2963387036713052,2496054255861845,2542309958369371,2970458862469211,2499827539066973,4241448192819292,2499827537264765,0,2496054035988622,2967213091307663,3395361995407503,2879672682332294,0,1642561320632453,0,2113865980723341,2545207662919821,0,3773727506841733,2534710595338388,0,2934968409866389,0,0,0,0,0,3812771751444628,0,0,3775302327582869,0,0,0,2499827539067005,0,2496054037790862,2967213093109903,3395361997209743,2879672696750214,0,1642561336852613,0,2113865984327821,2545207666524301,0,3773727523061893,2534710598942868,0,2934968415273109,0,0,0,0,0,3812771755049108,0,0,3775302332989589,0,0,0,0,0,1604586386473113,2042313624862873,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2077706772725911,0,0,0,0,0,0,0,0,3346189594542231,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem W05_41_ok : verifyRow states06 (states05[41]?.getD []) W05_41 = true := by decide +kernel
def W05_42 : Array Nat := #[3160694161326149,3160694220800069,3164205993410697,2776114340577417,2004047343861897,2390968391352457,3160694177382536,2042638939668617,3587713255424137,3160694224404549,3164205998817417,2776114345984137,2004047349268617,2390968396759177,3160694182789256,2042638945075337,3587713260830857,3164206038466697,2776114385633417,2004047388917897,2390968436408457,3160694222438536,2042638984724617,3587713300480137,0,0,2738299973222555,0,2043886329282715,0,1966683947417755,2776898765373595,0,0,0,0,0,0,3587636517683355,0,0,0,0,0,3703437691699355,3160694224568389,3164205999145097,2776114346311817,2004047349596297,2390968397086857,3160694183116936,2042638945403017,3587713261158537,3164206038794377,2776114385961097,2004047389245577,2390968436736137,3160694222766216,2042638985052297,3587713300807817,0,0,2738299973714075,0,2043886329774235,0,1966683947909275,2776898765865115,0,0,0,0,0,0,3587636518174875,0,0,0,0,0,3703437692190875,3164206040596617,2776114387763337,2004047391047817,2390968438538377,3160694224568456,2042638986854537,3587713302610057,0,0,2738299977318555,0,2043886333378715,0,1966683951513755,2776898769469595,0,0,0,0,0,0,3587636521779355,0,0,0,0,0,3703437695795355,0,0,2738299997143195,0,2043886353203355,0,1966683971338395,2776898789294235,0,0,0,0,0,0,3587636541603995,0,0,0,0,0,3703437715619995,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem W05_42_ok : verifyRow states06 (states05[42]?.getD []) W05_42 = true := by decide +kernel
def W05_43 : Array Nat := #[2467899694858310,2467899754332230,2467899710914686,2502809177211009,2927369504276609,2892829450322049,2467899710914698,2502730017423498,3317600870154369,2467899757936710,2467899716321406,2502809182617729,2927369509683329,2892829455728769,2467899716321418,2502730022830218,3317600875561089,2467899755970686,2502809222267009,2927369549332609,2892829495378049,2467899755970698,2502730062479498,3317600915210369,2502809200476311,2927369527541911,2892829473587351,0,0,3317600893419671,0,0,0,0,3204549922406554,1930552302059674,0,0,0,0,0,0,0,0,0,2467899758100550,2467899716649086,2502809182945409,2927369510011009,2892829456056449,2467899716649098,2502730023157898,3317600875888769,2467899756298366,2502809222594689,2927369549660289,2892829495705729,2467899756298378,2502730062807178,3317600915538049,2502809200967831,2927369528033431,2892829474078871,0,0,3317600893911191,0,0,0,0,3204549923717274,1930552303370394,0,0,0,0,0,0,0,0,0,2467899758100606,2502809224396929,2927369551462529,2892829497507969,2467899758100618,2502730064609418,3317600917340289,2502809204572311,2927369531637911,2892829477683351,0,0,3317600897515671,0,0,0,0,3204549936332954,1930552315986074,0,0,0,0,0,0,0,0,0,2502809224396951,2927369551462551,2892829497507991,0,0,3317600917340311,0,0,0,0,3204550055280794,1930552434933914,0,0,0,0,0,0,0,0,0,0,0,0,0,2839307886018716,1990055298908316,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem W05_43_ok : verifyRow states06 (states05[43]?.getD []) W05_43 = true := by decide +kernel
end E19Data
end

/- DirectClosure05 -/
section
namespace E19Data
open E19Enum E19Enum.DirectCells
theorem direct_closure05 (j : Nat) (s : State) (r : states05[j]? = some s) (i : Nat) (valid : allowed s i = true) :
    ∃ (p : List Nat) (t : Nat), permutationOK p = true ∧ states06[t]? = some (orderedImage p (i::s)) := by
  obtain ⟨bound,_⟩ := Array.getElem?_eq_some_iff.mp r
  have number : states05.size = 44 := by decide +kernel
  have size : j < 44 := number ▸ bound
  interval_cases j
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_0) (by simpa only [r,Option.getD_some] using W05_0_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_1) (by simpa only [r,Option.getD_some] using W05_1_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_2) (by simpa only [r,Option.getD_some] using W05_2_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_3) (by simpa only [r,Option.getD_some] using W05_3_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_4) (by simpa only [r,Option.getD_some] using W05_4_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_5) (by simpa only [r,Option.getD_some] using W05_5_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_6) (by simpa only [r,Option.getD_some] using W05_6_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_7) (by simpa only [r,Option.getD_some] using W05_7_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_8) (by simpa only [r,Option.getD_some] using W05_8_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_9) (by simpa only [r,Option.getD_some] using W05_9_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_10) (by simpa only [r,Option.getD_some] using W05_10_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_11) (by simpa only [r,Option.getD_some] using W05_11_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_12) (by simpa only [r,Option.getD_some] using W05_12_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_13) (by simpa only [r,Option.getD_some] using W05_13_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_14) (by simpa only [r,Option.getD_some] using W05_14_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_15) (by simpa only [r,Option.getD_some] using W05_15_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_16) (by simpa only [r,Option.getD_some] using W05_16_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_17) (by simpa only [r,Option.getD_some] using W05_17_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_18) (by simpa only [r,Option.getD_some] using W05_18_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_19) (by simpa only [r,Option.getD_some] using W05_19_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_20) (by simpa only [r,Option.getD_some] using W05_20_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_21) (by simpa only [r,Option.getD_some] using W05_21_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_22) (by simpa only [r,Option.getD_some] using W05_22_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_23) (by simpa only [r,Option.getD_some] using W05_23_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_24) (by simpa only [r,Option.getD_some] using W05_24_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_25) (by simpa only [r,Option.getD_some] using W05_25_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_26) (by simpa only [r,Option.getD_some] using W05_26_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_27) (by simpa only [r,Option.getD_some] using W05_27_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_28) (by simpa only [r,Option.getD_some] using W05_28_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_29) (by simpa only [r,Option.getD_some] using W05_29_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_30) (by simpa only [r,Option.getD_some] using W05_30_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_31) (by simpa only [r,Option.getD_some] using W05_31_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_32) (by simpa only [r,Option.getD_some] using W05_32_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_33) (by simpa only [r,Option.getD_some] using W05_33_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_34) (by simpa only [r,Option.getD_some] using W05_34_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_35) (by simpa only [r,Option.getD_some] using W05_35_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_36) (by simpa only [r,Option.getD_some] using W05_36_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_37) (by simpa only [r,Option.getD_some] using W05_37_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_38) (by simpa only [r,Option.getD_some] using W05_38_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_39) (by simpa only [r,Option.getD_some] using W05_39_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_40) (by simpa only [r,Option.getD_some] using W05_40_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_41) (by simpa only [r,Option.getD_some] using W05_41_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_42) (by simpa only [r,Option.getD_some] using W05_42_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_43) (by simpa only [r,Option.getD_some] using W05_43_ok) i valid
end E19Data
end

/- UpTo6Certified -/
section
namespace EFL11.Checked6
open EFL11.Cyclic EFL11.PaletteCheck EFL11.CodeBridge E19Data E19Enum
def table : Nat → Array State
  | 0 => states00
  | 1 => states01
  | 2 => states02
  | 3 => states03
  | 4 => states04
  | 5 => states05
  | 6 => states06
  | _ => #[]

theorem all_palettes (P : Finset Block) (hP : packing P) (bound : P.card ≤ 6) : hasPalette P := by
  apply bounded_tables 6 table _ _ _ P hP bound
  · decide +kernel
  · intro d j s hd row i valid
    interval_cases d
    · exact KernelStep.at_checked_row _ _ _ closure00 j s row i valid
    · exact KernelStep.at_checked_row _ _ _ closure01 j s row i valid
    · exact KernelStep.at_checked_row _ _ _ closure02 j s row i valid
    · exact direct_closure03 j s row i valid
    · exact direct_closure04 j s row i valid
    · exact direct_closure05 j s row i valid
  · intro d j s hd row
    interval_cases d
    · exact words_sound 0 words00 words00_all_ok s (Array.mem_of_getElem? row)
    · exact words_sound 1 words01 words01_all_ok s (Array.mem_of_getElem? row)
    · exact words_sound 2 words02 words02_all_ok s (Array.mem_of_getElem? row)
    · exact words_sound 3 words03 words03_all_ok s (Array.mem_of_getElem? row)
    · exact words_sound 4 words04 words04_all_ok s (Array.mem_of_getElem? row)
    · exact words_sound 5 words05 words05_all_ok s (Array.mem_of_getElem? row)
    · exact words_sound 6 words06 words06_all_ok s (Array.mem_of_getElem? row)

theorem color_all_families (L : Finset Block) (low : ∀ E ∈ L, 2 ≤ E.card)
    (lin : ∀ E ∈ L, ∀ G ∈ L, E ≠ G → (E ∩ G).card ≤ 1)
    (rank : ∀ E ∈ L, E.card ≤ 3) (bound : (triples L).card ≤ 6) :
    ∃ c : L → Point, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B :=
  palette_completes L low lin (all_palettes _ (extracted_packing L lin rank) bound)
end EFL11.Checked6
end

/- IntersectData -/
section

namespace EFL11.IntersectData
open E19Enum EFL11.PaletteCheck EFL11.Cyclic

def states : Array (List Nat) := #[
  [ ],
  [164 ],
  [156,164 ],
  [132,159,161 ],
  [145,159,161 ],
  [84,141,150,155 ],
  [132,145,159,161 ],
  [145,153,158,163 ],
  [4,102,122,136,145 ],
  [142,146,150,160,162 ],
  [130,141,149,154,156,159 ],
  [130,141,142,149,154,156,159 ]]
def labels : Array (List Nat) := #[
  [0,1,2,3,4,5,6,7,8,9,10 ],
  [0,1,2,3,4,5,6,7,8,9,10 ],
  [5,4,1,9,6,2,0,3,10,7,8 ],
  [8,0,3,1,7,4,5,6,2,10,9 ],
  [8,0,3,1,7,4,5,6,2,10,9 ],
  [6,7,9,8,0,10,4,2,1,5,3 ],
  [8,0,3,1,7,4,5,6,2,10,9 ],
  [5,8,4,1,3,10,2,7,0,9,6 ],
  [10,8,6,5,9,1,2,3,0,4,7 ],
  [0,1,2,3,4,5,6,7,8,9,10 ],
  [3,7,9,10,2,8,6,1,4,5,0 ],
  [3,7,9,10,2,8,6,1,4,5,0 ]]
def colors : Array (List Nat) := #[
  [ ],
  [7 ],
  [3,7 ],
  [0,7,1 ],
  [10,0,1 ],
  [6,3,4,5 ],
  [0,10,7,1 ],
  [9,6,0,5 ],
  [7,2,9,0,4 ],
  [2,1,3,5,6 ],
  [3,2,1,5,6,8 ],
  [3,2,6,1,5,7,8 ]]
def tokens : Array (List Nat) := #[
  [0x76543210a98100,0x7654321a098101,0x765432a1098102,0x76543a21098103,0x7654a321098104,0x765a4321098105,0x76a54321098106,0x7a654321098107,0xa7654321098108,0x7654321a908109,0x765432a190810a,0x76543a2190810b,0x7654a32190810c,0x765a432190810d,0x76a5432190810e,0x7a65432190810f,0xa7654321908110,0x765432a9108111,0x76543a29108112,0x7654a329108113,0x765a4329108114,0x76a54329108115,0x7a654329108116,0xa7654329108117,0x76543a92108118,0x7654a392108119,0x765a439210811a,0x76a5439210811b,0x7a65439210811c,0xa765439210811d,0x7654a93210811e,0x765a493210811f,0x76a54932108120,0x7a654932108121,0xa7654932108122,0x765a9432108123,0x76a59432108124,0x7a659432108125,0xa7659432108126,0x76a95432108127,0x7a695432108128,0xa7695432108129,0x7a96543210812a,0xa796543210812b,0xa976543210812c,0x7654321a98012d,0x765432a198012e,0x76543a2198012f,0x7654a321980130,0x765a4321980131,0x76a54321980132,0x7a654321980133,0xa7654321980134,0x765432a9180135,0x76543a29180136,0x7654a329180137,0x765a4329180138,0x76a54329180139,0x7a65432918013a,0xa765432918013b,0x76543a9218013c,0x7654a39218013d,0x765a439218013e,0x76a5439218013f,0x7a654392180140,0xa7654392180141,0x7654a932180142,0x765a4932180143,0x76a54932180144,0x7a654932180145,0xa7654932180146,0x765a9432180147,0x76a59432180148,0x7a659432180149,0xa765943218014a,0x76a9543218014b,0x7a69543218014c,0xa769543218014d,0x7a96543218014e,0xa796543218014f,0xa9765432180150,0x765432a9810151,0x76543a29810152,0x7654a329810153,0x765a4329810154,0x76a54329810155,0x7a654329810156,0xa7654329810157,0x76543a92810158,0x7654a392810159,0x765a439281015a,0x76a5439281015b,0x7a65439281015c,0xa765439281015d,0x7654a93281015e,0x765a493281015f,0x76a54932810160,0x7a654932810161,0xa7654932810162,0x765a9432810163,0x76a59432810164,0x7a659432810165,0xa7659432810166,0x76a95432810167,0x7a695432810168,0xa7695432810169,0x7a96543281016a,0xa796543281016b,0xa976543281016c,0x76543a9821016d,0x7654a39821016e,0x765a439821016f,0x76a54398210170,0x7a654398210171,0xa7654398210172,0x7654a938210173,0x765a4938210174,0x76a54938210175,0x7a654938210176,0xa7654938210177,0x765a9438210178,0x76a59438210179,0x7a65943821017a,0xa765943821017b,0x76a9543821017c,0x7a69543821017d,0xa769543821017e,0x7a96543821017f,0xa7965438210180,0xa9765438210181,0x7654a983210182,0x765a4983210183,0x76a54983210184,0x7a654983210185,0xa7654983210186,0x765a9483210187,0x76a59483210188,0x7a659483210189,0xa765948321018a,0x76a9548321018b,0x7a69548321018c,0xa769548321018d,0x7a96548321018e,0xa796548321018f,0xa9765483210190,0x765a9843210191,0x76a59843210192,0x7a659843210193,0xa7659843210194,0x76a95843210195,0x7a695843210196,0xa7695843210197,0x7a965843210198,0xa7965843210199,0xa976584321019a,0x76a9854321019b,0x7a69854321019c,0xa769854321019d,0x7a96854321019e,0xa796854321019f,0xa97685432101a0,0x7a9865432101a1,0xa79865432101a2,0xa97865432101a3,0xa98765432101a4 ],
  [0x7695432108a206,0x7965432108a207,0x9765432108a208,0x7695432180a20e,0x7965432180a20f,0x9765432180a210,0x7695432810a215,0x7965432810a216,0x9765432810a217,0x7695438210a21b,0x7965438210a21c,0x9765438210a21d,0x7695483210a220,0x7965483210a221,0x9765483210a222,0x7695843210a224,0x7965843210a225,0x9765843210a226,0x7698543210a227,0x7968543210a228,0x9768543210a229,0x769543218a0232,0x796543218a0233,0x976543218a0234,0x769543281a0239,0x796543281a023a,0x976543281a023b,0x769543821a023f,0x796543821a0240,0x976543821a0241,0x769548321a0244,0x796548321a0245,0x976548321a0246,0x769584321a0248,0x796584321a0249,0x976584321a024a,0x769854321a024b,0x796854321a024c,0x976854321a024d,0x76954328a10255,0x79654328a10256,0x97654328a10257,0x76954382a1025b,0x79654382a1025c,0x97654382a1025d,0x76954832a10260,0x79654832a10261,0x97654832a10262,0x76958432a10264,0x79658432a10265,0x97658432a10266,0x76985432a10267,0x79685432a10268,0x97685432a10269,0x7695438a210270,0x7965438a210271,0x9765438a210272,0x7695483a210275,0x7965483a210276,0x9765483a210277,0x7695843a210279,0x7965843a21027a,0x9765843a21027b,0x7698543a21027c,0x7968543a21027d,0x9768543a21027e,0x769548a3210284,0x796548a3210285,0x976548a3210286,0x769584a3210288,0x796584a3210289,0x976584a321028a,0x769854a321028b,0x796854a321028c,0x976854a321028d,0x76958a43210292,0x79658a43210293,0x97658a43210294,0x76985a43210295,0x79685a43210296,0x97685a43210297,0x7698a54321029b,0x7968a54321029c,0x9768a54321029d ],
  [0x5846a321079307,0x5846a32170930f,0x5846a327109316,0x5846a37210931c,0x5846a732109321,0x567a8432109424,0x765a8432109426,0x5678a432109427,0x7658a432109429,0x5846a321790333,0x5846a32719033a,0x5846a372190340,0x5846a732190345,0x567a8432190448,0x765a843219044a,0x5678a43219044b,0x7658a43219044d,0x5846a327910356,0x5846a37291035c,0x5846a732910361,0x567a8432910464,0x765a8432910466,0x5678a432910467,0x7658a432910469,0x5846a379210371,0x5846a739210376,0x567a8439210479,0x765a843921047b,0x5678a43921047c,0x7658a43921047e,0x5846a793210385,0x567a8493210488,0x765a849321048a,0x5678a49321048b,0x7658a49321048d,0x567a8943210492,0x765a8943210494,0x5678a943210495,0x7658a943210497 ],
  [0x4372a591068506,0x4372a59160850e,0x4372a596108515,0x4372a591680532,0x4372a596180539,0x4372a596810555,0x4a865973210687,0x468a5973210689,0x6485a97321068d,0x6584a973210690,0x4a865793210691,0x468a5793210693,0x6485a793210697,0x6584a79321069a ],
  [0x4a865732109620,0x47568a32109625,0x74586a32109629,0x4a865732190644,0x47568a32190649,0x74586a3219064d,0x4a865732910660,0x47568a32910665,0x74586a32910669,0x4a865739210675,0x47568a3921067a,0x74586a3921067e,0x4a865793210684,0x47568a93210689,0x74586a9321068d,0x8657a94321079a ],
  [0x32160a94857805 ],
  [0x468597a3210989,0x648957a321098d,0x7586a94321099a ],
  [0x5876a932104921,0x85769a32104926,0x75896a32104927,0x5876a932140945,0x85769a3214094a,0x75896a3214094b,0x5876a932410961,0x85769a32410966,0x75896a32410967,0x5876a934210976,0x85769a3421097b,0x75896a3421097c,0x5876a943210985,0x85769a4321098a,0x75896a4321098b ],
  [ ],
  [0x67549a83210a86,0x4756a983210a87 ],
  [0x675a4983210b8e ],
  [ ]]

def state (j : Nat) : State := states[j]?.getD []

def witness (w : Nat) : List Nat :=
  (List.range 11).map fun v => (w >>> (12+4*v))%16

def target (w : Nat) : Nat := (w/256%16)%12

def touches (s : State) (t : Nat) := s.all fun b =>
  decide ((decodeBlock t ∩ decodeBlock b).Nonempty)

def row (j : Nat) : Bool :=
  let s := state j
  let ws := tokens[j]?.getD []
  let used := occupied s
  (List.range 165).all fun t =>
    if used &&& pairMask t == 0 && touches s t then
      let w := (ws.find? fun z => z%256 == t).getD 0
      E19Enum.KernelStep.explicitMatch states (t::s) (witness w) (target w)
    else true


set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem row0 : row 0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem row1 : row 1 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem row2 : row 2 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem row3 : row 3 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem row4 : row 4 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem row5 : row 5 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem row6 : row 6 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem row7 : row 7 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem row8 : row 8 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem row9 : row 9 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem row10 : row 10 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem row11 : row 11 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem row_ok (j : Nat) (hj : j < 12) : row j = true := by
  interval_cases j <;> first | exact row0 | exact row1 | exact row2 | exact row3 | exact row4 | exact row5 | exact row6 | exact row7 | exact row8 | exact row9 | exact row10 | exact row11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem state_empty : state 0 = [] := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem bounds_all : (List.range 12).all (fun j => (state j).all (fun i => i < 165)) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem state_bounds (j : Nat) (hj : j < 12) : ∀ i ∈ state j, i < 165 := by
  have h := List.all_eq_true.mp bounds_all j (List.mem_range.mpr hj)
  intro i hi
  exact of_decide_eq_true (List.all_eq_true.mp h i hi)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem colors_all : (List.range 12).all (fun j =>
    paletteOK (state j) (labels[j]?.getD []) (colors[j]?.getD [])) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem state_palette (j : Nat) (hj : j < 12) : hasPalette (decodeState (state j)) :=
  paletteOK_sound _ _ _ (List.all_eq_true.mp colors_all j (List.mem_range.mpr hj))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem next_state (j : Nat) (hj : j < 12) (t : Nat) (ht : t < 165)
    (valid : allowed (state j) t = true)
    (meet : ∀ b ∈ state j, (decodeBlock t ∩ decodeBlock b).Nonempty) :
    ∃ (p : List Nat) (k : Nat), k < 12 ∧ permutationOK p = true ∧
      state k = orderedImage p (t :: state j) := by
  have hz : occupied (state j) &&& pairMask t = 0 := by
    simpa only [allowed, ht, decide_true, Bool.true_and, beq_iff_eq] using valid
  have touch : touches (state j) t = true := by
    apply List.all_eq_true.mpr
    intro b hb
    exact decide_eq_true (meet b hb)
  let w := ((tokens[j]?.getD []).find? fun z => z % 256 == t).getD 0
  have raw := List.all_eq_true.mp (row_ok j hj) t (List.mem_range.mpr ht)
  have chk : E19Enum.KernelStep.explicitMatch states (t::state j) (witness w) (target w) = true := by
    simpa [row, hz, touch, w] using raw
  obtain ⟨hperm, htarget⟩ := E19Enum.KernelStep.explicitMatch_sound chk
  refine ⟨witness w, target w, Nat.mod_lt _ (by decide), hperm, ?_⟩
  simp only [state, htarget, Option.getD_some]


end EFL11.IntersectData
end

/- IntersectCompletion -/
section

namespace EFL11.Intersecting
open E19Enum EFL11.Cyclic EFL11.CodeBridge EFL11.PaletteCheck EFL11.IntersectData

/-- Every two different triple blocks have a common point. -/
def meeting (P : Finset Block) : Prop :=
  ∀ E ∈ P, ∀ B ∈ P, E ≠ B → (E ∩ B).Nonempty

theorem meeting_subset {P Q : Finset Block} (sub : P ⊆ Q) (good : meeting Q) : meeting P :=
  fun E e B b different => good E (sub e) B (sub b) different

theorem meeting_relabel (p : Point ≃ Point) {P : Finset Block} (good : meeting P) :
    meeting (relabel p P) := by
  intro A hA B hB different
  obtain ⟨A0,hOldA,rfl⟩ := Finset.mem_image.mp hA
  obtain ⟨B0,hOldB,rfl⟩ := Finset.mem_image.mp hB
  obtain ⟨v,hv⟩ := good A0 hOldA B0 hOldB (fun eq => different (congrArg _ eq))
  exact ⟨p v,Finset.mem_inter.mpr
    ⟨(mem_rename p A0 v).2 (Finset.mem_inter.mp hv).1,
     (mem_rename p B0 v).2 (Finset.mem_inter.mp hv).2⟩⟩

private theorem relabel_identity (P : Finset Block) : relabel (Equiv.refl _) P = P := by
  ext B
  constructor
  · intro h
    obtain ⟨C, hC, eqn⟩ := Finset.mem_image.mp h
    rw [rename_refl] at eqn
    exact eqn ▸ hC
  · intro h
    exact Finset.mem_image.mpr ⟨B, h, rename_refl B⟩

/-- Enlarging the listed class by all objects outside a hereditary invariant
allows ordinary one-block orbit induction to require only internal extensions.
The invariant is needed again when extracting a genuine listed row. -/
theorem hereditary_cover (keep : Finset Block → Prop)
    (down : ∀ {P Q}, P ⊆ Q → keep Q → keep P)
    (invariant : ∀ (p : Point ≃ Point) (P), keep P → keep (relabel p P))
    (classes : Finset Block → Prop) (empty : classes ∅)
    (step : ∀ P, classes P → ∀ E, E ∉ P → packing (insert E P) → keep (insert E P) →
      ∃ q : Point ≃ Point, classes (relabel q (insert E P)))
    (P : Finset Block) (packed : packing P) (good : keep P) :
    ∃ p : Point ≃ Point, classes (relabel p P) := by
  classical
  let enlarged := fun S : Finset Block => ¬keep S ∨ classes S
  have e0 : enlarged ∅ := Or.inr empty
  have extend : ∀ S, enlarged S → ∀ E, E ∉ S → packing (insert E S) →
      ∃ q : Point ≃ Point, enlarged (relabel q (insert E S)) := by
    intro S hs E absent valid
    by_cases keepChild : keep (insert E S)
    · have keepParent := down (Finset.subset_insert E S) keepChild
      have listedS : classes S := hs.resolve_left (fun h => h keepParent)
      obtain ⟨q,hq⟩ := step S listedS E absent valid keepChild
      exact ⟨q,Or.inr hq⟩
    · refine ⟨Equiv.refl _,Or.inl ?_⟩
      simpa only [relabel_identity] using keepChild
  obtain ⟨p,hp⟩ := orbit_cover enlarged e0 extend P packed
  exact ⟨p,hp.resolve_left (fun h => h (invariant p P good))⟩

def inTable (P : Finset Block) : Prop := ∃ j : Nat, j < 12 ∧ decodeState (state j) = P

theorem add_to_table (Q : Finset Block) (listedQ : inTable Q) (E : Block) (absent : E ∉ Q)
    (good : packing (insert E Q)) (inter : meeting (insert E Q)) :
    ∃ e : Point ≃ Point, inTable (relabel e (insert E Q)) := by
  classical
  obtain ⟨j,hj,rfl⟩ := listedQ
  obtain ⟨i,hi,decode⟩ := encode_block (good.1 E (by simp))
  have compatible : ∀ F ∈ decodeState (state j), (F ∩ decodeBlock i).card ≤ 1 := by
    intro F hF
    rw [decode]
    exact good.2 F (Finset.mem_insert_of_mem hF) E (Finset.mem_insert_self E _)
      (fun eq => absent (eq ▸ hF))
  have ok := allowed_from_disjoint hi (state_bounds j hj) compatible
  have touch : ∀ b ∈ state j, (decodeBlock i ∩ decodeBlock b).Nonempty := by
    intro b hb
    have hm : decodeBlock b ∈ decodeState (state j) :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨b,hb,rfl⟩)
    rw [decode]
    apply inter E (Finset.mem_insert_self E _) (decodeBlock b) (Finset.mem_insert_of_mem hm)
    intro eq
    apply absent
    simpa only [eq] using hm
  obtain ⟨p,k,hk,per,hnext⟩ := next_state j hj i hi ok touch
  obtain ⟨e,he⟩ := permutation_exists p per
  have extended : ∀ l ∈ i :: state j, l < 165 := by
    intro l hl
    rcases List.mem_cons.mp hl with eq | h
    · simpa only [eq] using hi
    · exact state_bounds j hj l h
  obtain ⟨_,mapped⟩ := decode_list_image p e he (i::state j) extended
  refine ⟨e,k,hk,?_⟩
  rw [hnext]
  simpa only [decode_cons,decode] using mapped

theorem every_intersecting_packing_hasPalette (P : Finset Block) (packed : packing P)
    (good : meeting P) : hasPalette P := by
  have empty : inTable ∅ := ⟨0,by decide,by rw [state_empty]; rfl⟩
  obtain ⟨p,j,hj,eq⟩ := hereditary_cover meeting (fun h h' => meeting_subset h h')
    (fun p _ h => meeting_relabel p h) inTable empty add_to_table P packed good
  apply palette_pullback p P
  rw [← eq]
  exact state_palette j hj


end EFL11.Intersecting
end

/- MatchingChildH1Adapter -/
section

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro L low linear rank geometry
  rcases geometry with small | meet
  · exact EFL11.Checked6.color_all_families L low linear rank small
  · exact EFL11.Cyclic.palette_completes L low linear
      (EFL11.Intersecting.every_intersecting_packing_hasPalette (EFL11.Cyclic.triples L)
        (EFL11.Cyclic.extracted_packing L linear rank) meet)
end
