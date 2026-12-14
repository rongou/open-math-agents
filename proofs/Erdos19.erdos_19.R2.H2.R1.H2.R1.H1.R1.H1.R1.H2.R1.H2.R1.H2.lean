import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib
import Mathlib.Data.List.Sort

/-!
# Eleven-coloring linear families whose triples have matching number at most two

An orbit induction uses the 1,624 representatives of partial Steiner triple systems
on eleven vertices with no three mutually disjoint blocks. A triangle may be
adjoined exactly when it respects linearity and creates no disjoint triple of blocks.
The finite witnesses give an explicit vertex permutation for each of the 19,501
admissible extensions. Each representative admits a cyclic coloring of the uncovered
pairs and compatible colors for its triple blocks.
-/

/- EnumCodes -/
section
/- Public point and triangle codes for the eleven-point rank-three coloring certificate. -/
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

/- TableCompletion -/
section
namespace EFL11.CodeBridge
open EFL11.Cyclic EFL11.PaletteCheck E19Enum

def listed (table : Nat → Array State) (P : Finset Block) : Prop :=
  ∃ (d j : Nat) (s : State), (table d)[j]? = some s ∧ (∀ i ∈ s, i < 165) ∧ decodeState s = P

theorem decode_cons (i : Nat) (s : State) :
    decodeState (i :: s) = insert (decodeBlock i) (decodeState s) := by
  simp [decodeState,system]


end EFL11.CodeBridge
end

/- IntersectCompletion -/
section
namespace EFL11.Intersecting
open E19Enum EFL11.Cyclic EFL11.CodeBridge EFL11.PaletteCheck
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


end EFL11.Intersecting
end

/- M2Coordinates -/
section
namespace E19MatchTwo
open E19Enum

/-- Literal triples avoid enumerating the 165-element universe at every lookup. -/
def coordinates : Array Triple := #[
  (0,1,2), (0,1,3), (0,1,4), (0,1,5), (0,1,6), (0,1,7), (0,1,8), (0,1,9),
  (0,1,10), (0,2,3), (0,2,4), (0,2,5), (0,2,6), (0,2,7), (0,2,8), (0,2,9),
  (0,2,10), (0,3,4), (0,3,5), (0,3,6), (0,3,7), (0,3,8), (0,3,9), (0,3,10),
  (0,4,5), (0,4,6), (0,4,7), (0,4,8), (0,4,9), (0,4,10), (0,5,6), (0,5,7),
  (0,5,8), (0,5,9), (0,5,10), (0,6,7), (0,6,8), (0,6,9), (0,6,10), (0,7,8),
  (0,7,9), (0,7,10), (0,8,9), (0,8,10), (0,9,10), (1,2,3), (1,2,4), (1,2,5),
  (1,2,6), (1,2,7), (1,2,8), (1,2,9), (1,2,10), (1,3,4), (1,3,5), (1,3,6),
  (1,3,7), (1,3,8), (1,3,9), (1,3,10), (1,4,5), (1,4,6), (1,4,7), (1,4,8),
  (1,4,9), (1,4,10), (1,5,6), (1,5,7), (1,5,8), (1,5,9), (1,5,10), (1,6,7),
  (1,6,8), (1,6,9), (1,6,10), (1,7,8), (1,7,9), (1,7,10), (1,8,9), (1,8,10),
  (1,9,10), (2,3,4), (2,3,5), (2,3,6), (2,3,7), (2,3,8), (2,3,9), (2,3,10),
  (2,4,5), (2,4,6), (2,4,7), (2,4,8), (2,4,9), (2,4,10), (2,5,6), (2,5,7),
  (2,5,8), (2,5,9), (2,5,10), (2,6,7), (2,6,8), (2,6,9), (2,6,10), (2,7,8),
  (2,7,9), (2,7,10), (2,8,9), (2,8,10), (2,9,10), (3,4,5), (3,4,6), (3,4,7),
  (3,4,8), (3,4,9), (3,4,10), (3,5,6), (3,5,7), (3,5,8), (3,5,9), (3,5,10),
  (3,6,7), (3,6,8), (3,6,9), (3,6,10), (3,7,8), (3,7,9), (3,7,10), (3,8,9),
  (3,8,10), (3,9,10), (4,5,6), (4,5,7), (4,5,8), (4,5,9), (4,5,10), (4,6,7),
  (4,6,8), (4,6,9), (4,6,10), (4,7,8), (4,7,9), (4,7,10), (4,8,9), (4,8,10),
  (4,9,10), (5,6,7), (5,6,8), (5,6,9), (5,6,10), (5,7,8), (5,7,9), (5,7,10),
  (5,8,9), (5,8,10), (5,9,10), (6,7,8), (6,7,9), (6,7,10), (6,8,9), (6,8,10),
  (6,9,10), (7,8,9), (7,8,10), (7,9,10), (8,9,10)]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem coordinates_agree : coordinates = tripleArray := by decide +kernel

def rawDecode (i : Nat) := coordinates[i]?.getD (0,0,0)
theorem rawDecode_eq (i : Nat) : rawDecode i = fastDecode i := by
  simp only [rawDecode, coordinates_agree, fastDecode]

def rawImage (p : List Nat) (i : Nat) : Nat :=
  let (a,b,c) := rawDecode i
  idOf (label p a) (label p b) (label p c)

theorem rawImage_eq (p : List Nat) (i : Nat) : rawImage p i = imageId p i := by
  simp only [rawImage, rawDecode_eq, imageId]

end E19MatchTwo
end

/- MaskTable -/
section
namespace E19Enum.MaskTable

def masks : Array Nat := #[
  1027, 2053, 4105, 8209, 16417, 32833, 65665, 131329,
  262657, 524294, 1048586, 2097170, 4194338, 8388674, 16777346, 33554690,
  67109378, 134217740, 268435476, 536870948, 1073741892, 2147483780, 4294967556, 8589935108,
  17179869208, 34359738408, 68719476808, 137438953608, 274877907208, 549755814408, 1099511627824, 2199023255632,
  4398046511248, 8796093022480, 17592186044944, 35184372088928, 70368744177824, 140737488355616, 281474976711200, 562949953421504,
  1125899906842944, 2251799813685824, 4503599627370880, 9007199254741632, 18014398509482752, 527360, 1053696, 2106368,
  4211712, 8422400, 16843776, 33686528, 67372032, 134223872, 268445696, 536889344,
  1073776640, 2147551232, 4295100416, 8590198784, 17179881472, 34359758848, 68719513600, 137439023104,
  274878042112, 549756080128, 1099511652352, 2199023296512, 4398046584832, 8796093161472, 17592186314752, 35184372137984,
  70368744259584, 140737488502784, 281474976989184, 562949953519616, 1125899907006464, 2251799813980160, 4503599627567104, 9007199255068672,
  18014398509875200, 135790592, 271056896, 541589504, 1082654720, 2164785152, 4329046016, 8657567744,
  17183014912, 34364981248, 68728913920, 137456779264, 274912509952, 549823971328, 1099517919232, 2199033741312,
  4398065385472, 8796128673792, 17592255250432, 35184384671744, 70368765149184, 140737526104064, 281475048013824, 562949978587136,
  1125899948785664, 2251799889182720, 4503599677702144, 9007199338627072, 18014398610145280, 17582522368, 35030827008, 69927436288,
  139720654848, 279307091968, 558479966208, 1100316934144, 2200365432832, 4400462430208, 8800656424960, 17601044414464,
  35185982701568, 70371428532224, 140742320193536, 281484103516160, 562953174646784, 1125905275551744, 2251809477361664, 4503606069821440,
  9007209992159232, 18014411394383872, 1151051235328, 2284922601472, 4552665333760, 9088150798336, 18159121727488, 35287451303936,
  70540542869504, 141046726000640, 282059092262912, 563156111851520, 1126243504226304, 2252418288975872, 4504011944230912, 9007886449508352,
  18015223143202816, 38482906972160, 75866302316544, 150633093005312, 300166674382848, 569547023187968, 1136895023120384, 2271591022985216,
  4516793766903808, 9029189487296512, 18040786788548608, 668503069687808, 1301821767286784, 2568459162484736, 4714705859903488, 9359042975629312,
  18436610974547968, 6192449487634432, 11821949021847552, 21392098230009856, 31525197391593472]

def get (t : Nat) : Nat := masks[t]?.getD 0

def window (k : Nat) : Bool := (List.range 8).all fun j =>
  let t := 8*k+j
  if t < 165 then get t == pairMask t else true

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem win0 : window 0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem win1 : window 1 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem win2 : window 2 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem win3 : window 3 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem win4 : window 4 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem win5 : window 5 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem win6 : window 6 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem win7 : window 7 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem win8 : window 8 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem win9 : window 9 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem win10 : window 10 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem win11 : window 11 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem win12 : window 12 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem win13 : window 13 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem win14 : window 14 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem win15 : window 15 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem win16 : window 16 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem win17 : window 17 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem win18 : window 18 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem win19 : window 19 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem win20 : window 20 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem windows (k : Nat) (hk : k < 21) : window k = true := by
  match k with
  | 0 => exact win0
  | 1 => exact win1
  | 2 => exact win2
  | 3 => exact win3
  | 4 => exact win4
  | 5 => exact win5
  | 6 => exact win6
  | 7 => exact win7
  | 8 => exact win8
  | 9 => exact win9
  | 10 => exact win10
  | 11 => exact win11
  | 12 => exact win12
  | 13 => exact win13
  | 14 => exact win14
  | 15 => exact win15
  | 16 => exact win16
  | 17 => exact win17
  | 18 => exact win18
  | 19 => exact win19
  | 20 => exact win20
  | _ + 21 => omega

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem get_eq (t : Nat) (ht : t < 165) : get t = pairMask t := by
  have k : t/8 < 21 := by omega
  have i : t%8 < 8 := Nat.mod_lt _ (by decide)
  have matchIndex : 8*(t/8)+t%8=t := by omega
  have h := List.all_eq_true.mp (windows (t/8) k) (t%8) (List.mem_range.mpr i)
  simpa [matchIndex,ht] using h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- The argument captures the selected full or preferred orbit check. -/
def row (verify : Nat → Bool) (s : State) : Bool :=
  let used := occupied s
  (List.range 165).all fun t => (used &&& get t != 0) || verify t

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem row_sound {verify : Nat → Bool} {s : State} (h : row verify s = true)
    {t : Nat} (ht : t < 165) (valid : allowed s t = true) : verify t = true := by
  have hz : occupied s &&& pairMask t = 0 := by
    simpa only [allowed, ht, decide_true, Bool.true_and, beq_iff_eq] using valid
  have ha := List.all_eq_true.mp h t (List.mem_range.mpr ht)
  simpa [get_eq t ht, hz] using ha

end E19Enum.MaskTable
end

/- MatchWalk -/
section
namespace E19MatchTwo

/-- Walk the sorted triangle codes. Only geometrically legal candidates consume
a certificate token. Reject leftover and missing records. -/
def walk (need : Nat → Bool) (accept : Nat → Nat → Bool) : List Nat → List Nat → Bool
  | [], ws => ws.isEmpty
  | t :: ts, ws =>
    if need t then
      match ws with
      | [] => false
      | w :: rest => accept t w && walk need accept ts rest
    else walk need accept ts ws

theorem walk_hit (need : Nat → Bool) (accept : Nat → Nat → Bool) (ts ws : List Nat)
    (h : walk need accept ts ws = true) (t : Nat) (hm : t ∈ ts) (hn : need t = true) :
    ∃ w, accept t w = true := by
  induction ts generalizing ws t with
  | nil => simp at hm
  | cons a xs ih =>
    cases ha : need a with
    | false =>
      have htail : walk need accept xs ws = true := by simpa [walk,ha] using h
      rcases List.mem_cons.mp hm with eq | member
      · subst t
        simp only [ha, Bool.false_eq_true] at hn
      · exact ih ws htail t member hn
    | true =>
      cases ws with
      | nil => simp [walk,ha] at h
      | cons w rest =>
        have both : accept a w = true ∧ walk need accept xs rest = true := by
          simpa [walk,ha] using h
        rcases List.mem_cons.mp hm with eq | member
        · subst t
          exact ⟨w,both.1⟩
        · exact ih rest both.2 t member hn

end E19MatchTwo
end

/- M2Core -/
section
namespace E19MatchTwo
open E19Enum

def vertexMasks : Array Nat := #[7,11,19,35,67,131,259,515,1027,13,21,37,69,133,261,517,1029,25,41,73,137,265,521,1033,49,81,145,273,529,1041,97,161,289,545,1057,193,321,577,1089,385,641,1153,769,1281,1537,14,22,38,70,134,262,518,1030,26,42,74,138,266,522,1034,50,82,146,274,530,1042,98,162,290,546,1058,194,322,578,1090,386,642,1154,770,1282,1538,28,44,76,140,268,524,1036,52,84,148,276,532,1044,100,164,292,548,1060,196,324,580,1092,388,644,1156,772,1284,1540,56,88,152,280,536,1048,104,168,296,552,1064,200,328,584,1096,392,648,1160,776,1288,1544,112,176,304,560,1072,208,336,592,1104,400,656,1168,784,1296,1552,224,352,608,1120,416,672,1184,800,1312,1568,448,704,1216,832,1344,1600,896,1408,1664,1792]

def vmask (i : Nat) := vertexMasks[i]?.getD 0

def pointPerm (w : Nat) := (List.range 11).map (fun v => (w >>> (10+4*v))%16)
def targetRow (w : Nat) := w/2%512

def insertNat (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b::xs => if a ≤ b then a::b::xs else b::insertNat a xs

def sorted (xs : List Nat) := xs.foldr insertNat []

def literal (next : Array State) (s : State) (t w : Nat) : Bool :=
  let p := pointPerm w
  permutationOK p && (next[targetRow w]? == some (sorted ((t::s).map (rawImage p))))

def apart (a b : Nat) : Bool := vmask a &&& vmask b == 0

def obstruction (s : State) (t i j : Nat) : Bool :=
  match s[i]?, s[j]? with
  | some a, some b => apart t a && apart t b && apart a b
  | _, _ => false

def accept (next : Array State) (s : State) (t w : Nat) : Bool :=
  if w%2 == 1 then obstruction s t (w/2%16) (w/32%16)
  else literal next s t w

def checkCell (next : Array State) (s tokens : State) : Bool :=
  let occupiedPairs := occupied s
  walk (fun t => occupiedPairs &&& MaskTable.get t == 0) (accept next s) (List.range 165) tokens

def checkChunk (cur next : Array State) (start : Nat) (records : Array (List Nat)) : Bool :=
  (List.range records.size).all fun k =>
    checkCell next (cur[start+k]?.getD []) (records[k]?.getD [])

theorem cellAccept {next : Array State} {s tokens : State} (h : checkCell next s tokens = true)
    {t : Nat} (ht : t < 165) (allowedT : allowed s t = true) : ∃ w, accept next s t w = true := by
  have paired : occupied s &&& MaskTable.get t == 0 := by
    simpa only [MaskTable.get_eq t ht, allowed, ht, decide_true, Bool.true_and] using allowedT
  exact walk_hit _ _ _ _ h t (List.mem_range.mpr ht) paired

theorem atChunk {cur next : Array State} {start : Nat} {records : Array (List Nat)}
    (h : checkChunk cur next start records = true) (j : Nat) (lo : start ≤ j)
    (hi : j < start+records.size) (s : State) (hr : cur[j]? = some s)
    (t : Nat) (ht : t < 165) (ok : allowed s t = true) : ∃ w, accept next s t w = true := by
  have offset : j-start < records.size := by omega
  have index : start+(j-start) = j := by omega
  have item := List.all_eq_true.mp h (j-start) (List.mem_range.mpr offset)
  have cell : checkCell next s (records[j-start]?.getD []) = true := by
    simpa only [index, hr, Option.getD_some] using item
  exact cellAccept cell ht ok

end E19MatchTwo
end

/- M2Vertex -/
section
namespace E19MatchTwo

def marked (i : Nat) : Bool :=
  let (a,b,c) := rawDecode i
  (vmask i).testBit (a%11) && (vmask i).testBit (b%11) && (vmask i).testBit (c%11)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem all_marked : (List.range 165).all marked = true := by decide +kernel

theorem marked_at (i : Nat) (hi : i < 165) : marked i = true :=
  List.all_eq_true.mp all_marked i (List.mem_range.mpr hi)

end E19MatchTwo
end

/- M2Semantics -/
section
namespace E19MatchTwo
open E19Enum EFL11.Cyclic EFL11.PaletteCheck EFL11.CodeBridge

/-- The hereditary family contains no three pairwise disjoint triples. -/
def noThree (P : Finset Block) : Prop :=
  ¬ ∃ A ∈ P, ∃ B ∈ P, ∃ C ∈ P, A ∩ B = ∅ ∧ A ∩ C = ∅ ∧ B ∩ C = ∅

theorem noThree_mono {P Q : Finset Block} (sub : P ⊆ Q) (h : noThree Q) : noThree P := by
  rintro ⟨A,a,B,b,C,c,ab,ac,bc⟩
  exact h ⟨A,sub a,B,sub b,C,sub c,ab,ac,bc⟩

private theorem empty_back (p : Point ≃ Point) {A B : Block}
    (empty : rename p A ∩ rename p B = ∅) : A ∩ B = ∅ := by
  apply Finset.not_nonempty_iff_eq_empty.mp
  rintro ⟨v,hv⟩
  have h : p v ∈ rename p A ∩ rename p B := Finset.mem_inter.mpr
    ⟨(mem_rename p A v).mpr (Finset.mem_inter.mp hv).1,
     (mem_rename p B v).mpr (Finset.mem_inter.mp hv).2⟩
  simpa only [empty, Finset.notMem_empty] using h

theorem noThree_relabel (p : Point ≃ Point) (P : Finset Block) (h : noThree P) :
    noThree (relabel p P) := by
  rintro ⟨A,hA,B,hB,C,hC,ab,ac,bc⟩
  obtain ⟨A0,a,rfl⟩ := Finset.mem_image.mp hA
  obtain ⟨B0,b,rfl⟩ := Finset.mem_image.mp hB
  obtain ⟨C0,c,rfl⟩ := Finset.mem_image.mp hC
  exact h ⟨A0,a,B0,b,C0,c,empty_back p ab,empty_back p ac,empty_back p bc⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 3000000 in
private theorem member_bit {i : Nat} (hi : i < 165) {v : Point} (h : v ∈ decodeBlock i) :
    (vmask i).testBit v.val = true := by
  rcases e : rawDecode i with ⟨a,b,c⟩
  have decoded : fastDecode i = (a,b,c) := (rawDecode_eq i).symm.trans e
  have marks := marked_at i hi
  simp only [marked, e, Bool.and_eq_true] at marks
  simp only [decodeBlock, decoded, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl
  · exact marks.1.1
  · exact marks.1.2
  · exact marks.2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 3000000 in
theorem disjoint_of_apart {a b : Nat} (ha : a < 165) (hb : b < 165)
    (ap : apart a b = true) : decodeBlock a ∩ decodeBlock b = ∅ := by
  apply Finset.not_nonempty_iff_eq_empty.mp
  rintro ⟨v,hv⟩
  have zero : vmask a &&& vmask b = 0 := beq_iff_eq.mp ap
  have conflict := congrArg (fun n : Nat => n.testBit v.val) zero
  have impossible : true = false := by
    simpa only [Nat.testBit_and, member_bit ha (Finset.mem_inter.mp hv).1,
    member_bit hb (Finset.mem_inter.mp hv).2, Bool.true_and, Nat.zero_testBit] using conflict
  exact Bool.noConfusion impossible

private theorem oldMember {s : State} {i b : Nat} (h : s[i]? = some b) :
    decodeBlock b ∈ decodeState s :=
  List.mem_toFinset.mpr (List.mem_map.mpr ⟨b,List.mem_of_getElem? h,rfl⟩)

theorem no_obstruction {s : State} {t i j : Nat} (bounds : ∀ a ∈ s, a < 165) (ht : t < 165)
    (good : noThree (insert (decodeBlock t) (decodeState s))) :
    obstruction s t i j ≠ true := by
  intro bad
  cases sa : s[i]? with
  | none => simp [obstruction,sa] at bad
  | some a =>
    cases sb : s[j]? with
    | none => simp [obstruction,sa,sb] at bad
    | some b =>
      have facts : (apart t a = true ∧ apart t b = true) ∧ apart a b = true := by
        simpa only [obstruction,sa,sb,Bool.and_eq_true] using bad
      have ha := bounds a (List.mem_of_getElem? sa)
      have hb := bounds b (List.mem_of_getElem? sb)
      exact good ⟨decodeBlock t,Finset.mem_insert_self _ _,decodeBlock a,
        Finset.mem_insert_of_mem (oldMember sa),decodeBlock b,
        Finset.mem_insert_of_mem (oldMember sb),disjoint_of_apart ht ha facts.1.1,
        disjoint_of_apart ht hb facts.1.2,disjoint_of_apart ha hb facts.2⟩

private theorem insert_agrees (a : Nat) (xs : List Nat) :
    insertNat a xs = List.orderedInsert (fun x y : Nat => x ≤ y) a xs := by
  induction xs with
  | nil => rfl
  | cons b bs ih => simp only [insertNat,List.orderedInsert_cons,ih]

private theorem sort_agrees (xs : List Nat) : sorted xs = xs.mergeSort := by
  rw [List.mergeSort_eq_insertionSort (fun x y : Nat => x ≤ y)]
  have same : insertNat = List.orderedInsert (fun x y : Nat => x ≤ y) :=
    funext (fun a => funext (insert_agrees a))
  change xs.foldr insertNat [] = xs.foldr _ []
  rw [same]

theorem semanticImage {next : Array State} {s : State} {t w : Nat}
    (bounds : ∀ a ∈ s, a < 165) (ht : t < 165)
    (good : noThree (insert (decodeBlock t) (decodeState s)))
    (ok : accept next s t w = true) :
    ∃ (p : List Nat) (j : Nat), permutationOK p = true ∧
      next[j]? = some (orderedImage p (t::s)) := by
  by_cases odd : w%2 == 1
  · have bad : obstruction s t (w/2%16) (w/32%16) = true := by
      simpa only [accept, if_pos odd] using ok
    exact False.elim (no_obstruction bounds ht good bad)
  · have raw : literal next s t w = true := by simpa only [accept, if_neg odd] using ok
    have terms : permutationOK (pointPerm w) = true ∧ next[targetRow w]? =
        some (sorted ((t::s).map (rawImage (pointPerm w)))) := by
      simpa only [literal, Bool.and_eq_true, beq_iff_eq] using raw
    have fe : rawImage (pointPerm w) = imageId (pointPerm w) := funext (rawImage_eq _)
    refine ⟨pointPerm w,targetRow w,terms.1,?_⟩
    simpa only [sort_agrees, fe, orderedImage] using terms.2

end E19MatchTwo
end

/- GeoNumerical -/
section
namespace E19MatchTwo.Geo
open E19Enum
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def fullWord : Nat := 2^165-1
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def read (w stride i : Nat) := (w >>> (stride*i)) % 2^stride
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def blocked (i : Nat) := read 0x1fc701c00380001c000001c00000001c0000000000f9a609801300009800000980000000980000000007aaa82a00540002a000002a00000002a0000000003cb2c0b00160000b000000b00000000b00000000019f41906020c001060000106000000106000000000af50a4280850004280000428000000428000000004f64310c02180010c000010c00000010c000000001b7124490092000490000049000000049000000000b784a12802500012800001280000001280000000037c1304c00980004c000004c00000004c00000000641f6401880300401800040180000040180000000290f6900a20140100a000100a00000100a000000012476c403080600403000040300000040300000000613791024204801024000102400000102400000002857a840a08140040a000040a00000040a00000000c17cc1030206001030000103000000103000000001a69e0444088800444000044400000044400000000aaaf011202240011200001120000001120000000032cf8045008a00045000004500000004500000000071fc01180230001180000118000000118000000190401f66200061000300100030000100030000000a4100f6a8800284001400400140000400140000004904076cc2000c100060010006000010006000000184103799080090400480040048000040048000000a10417aa820028100140010014000010014000000304107ccc0800c0400600040060000040060000000680469f10201101008800100880000100880000002a012af48080480402400040240000040240000000c804cf94020140100a000100a00000100a00000001c011fc600806004030000403000000403000000001a4691f00210801084000108400000108400000000a92a4f80084400422000042200000042200000000324c97c00212001090000109000000109000000000711c7e000850004280000428000000428000000000781ff0002180010c000010c00000010c000003208020007d98c2000018200001800200001800001482008003daa5080000a080000a00080000a00000920802001db318200003020000300020000300000308200800de6520800024080002400080002400001420802005eaa5020000a020000a00020000a00000608200801f33180800030080003000080003000000d0080201a7c62020004402000440002000440000054020080abd2900800120080012000080012000001900802033e5280200050020005000020005000000380200807f18c008001800800180000800180000003480021a47e1002004200200420000200420000001520008a93e8800801100080110000080110000000648002325f24002004800200480000200480000000e2000871f8a0008014000801400000801400000000f000207fc3000200600020060000020060000000006910d221f800082080008208000008208000000002a445488fc00020840002084000002084000000000c9119227e000082200008220000008220000000001c44388bf0000209000020900000020900000000001e103c3f80000828000082800000082800000000000f801ffc000020c000020c00000020c000190401000200001f6630c100000018100000018000a4100400080000f6a94504000000a04000000a0004904010002000076cc61810000003010000003000184100400080003799492040000024040000024000a10401000200017aa94501000000a01000000a000304100400080007ccc618040000030040000030000680401000200069f18a20100000440100000440002a010040008002af4a490040000120040000120000c804010002000cf94a280100000500100000500001c010040008001fc630c00400001800400001800001a4001000200691f86100100004200100004200000a90004000802a4fa2880040001100040001100000324001000200c97c92400100004800100004800000710004000801c7e28a000400014000400014000000780010002001ff0c3000100006000100006000000034880000834887f0400040020800040020800000015220000215223f4200010008400010008400000006488000086489f9100004002200004002200000000e22000020e22fc4800010009000010009000000000f08000080f0fe140000400280000400280000000007c00002007ff0600001000c00001000c00000000001a4420d22107f00000408100000408100000000000a9108548843f8000010208000010208000000000032442192211fc000004084000004084000000000007110838884fe000001022000001022000000000000784203c217f00000040900000040900000000000003e0801f07f800000102800000102800000000000000fc0007ffc00000040c00000040c01904010002000010000001f6630c18100000000180a41004000800004000000f6a9450a0400000000a049040100020000100000076cc6183010000000030184100400080000400000379949224040000000240a104010002000010000017aa9450a0100000000a03041004000800004000007ccc618300400000003006804010002000010000069f18a2440100000004402a0100400080000400002af4a49120040000001200c8040100020000100000cf94a28500100000005001c0100400080000400001fc630c1800400000018001a40010002000010000691f8614200100000042000a900040008000040002a4fa2891000400000110003240010002000010000c97c92448001000000480007100040008000040001c7e28a140004000001400007800100020000100001ff0c3060001000000600000348800008000040034887f0608000400002080000152200002000010015223f4284000100000840000064880000800004006489f912200004000022000000e220000200001000e22fc489000010000090000000f080000800004000f0fe14280000400002800000007c000020000100007ff060c0000100000c000000001a44200000040d22107f8100000400081000000000a91080000010548843fa080000100020800000000324420000004192211fc840000040008400000000071108000001038884fe220000010002200000000007842000000403c217f0900000040009000000000003e08000001001f07f82800000100028000000000000fc00000040007ffc0c0000004000c00000000000001a442081a442081fe0000001010100000000000000a910820a910820ff0000000404080000000000000324420832442087f8000000101040000000000000071108207110823fc000000040420000000000000007842080784209fe0000000101100000000000000003e082003e082ff00000000404800000000000000000fc08000fc0ff8000000010140000000000000000001fc00001fffc00000000407904010002000010000001000000001f6630c18180a41004000800004000000400000000f6a9450a0a049040100020000100000010000000076cc6183030184100400080000400000040000000379949224240a104010002000010000001000000017aa9450a0a03041004000800004000000400000007ccc618303006804010002000010000001000000069f18a2444402a0100400080000400000040000002af4a49121200c8040100020000100000010000000cf94a28505001c0100400080000400000040000001fc630c1818001a40010002000010000001000000691f8614242000a900040008000040000004000002a4fa2891110003240010002000010000001000000c97c92448480007100040008000040000004000001c7e28a141400007800100020000100000010000001ff0c3060600000348800008000040000004000034887f060a080000152200002000010000001000015223f4284840000064880000800004000000400006489f912222000000e220000200001000000100000e22fc489090000000f080000800004000000400000f0fe14282800000007c000020000100000010000007ff060c0c000000001a44200000040000004000d22107f8181000000000a91080000010000001000548843fa0a0800000000324420000004000000400192211fc848400000000071108000001000000100038884fe222200000000007842000000400000040003c217f0909000000000003e08000001000000100001f07f82828000000000000fc00000040000004000007ffc0c0c00000000000001a442080000000101a442081ff0100000000000000a910820000000040a910820ff4080000000000000324420800000001032442087f9040000000000000071108200000000407110823fc420000000000000007842080000000100784209fe1100000000000000003e082000000004003e082ff04800000000000000000fc08000000010000fc0ff8140000000000000000001fc00000000400001fffc06000000000000000000001a44208101a44208101ff000000000000000000000a91082040a91082040ff8000000000000000000003244208103244208107fc000000000000000000000711082040711082043fe000000000000000000000078420810078420811ff000000000000000000000003e08204003e08204ff8000000000000000000000000fc0810000fc0817fc00000000000000000000000001fc0400001fc07fe0000000000000000000000000001fe0000001ffff 165 i
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def away (i : Nat) := read 0x2008c0118e008c71e008c71e3e008c71e3e3f00002008a0114b008a597008a5972f008a5972f2f8000200890112980894d380894d3a780894d3a7a7c0002008881118c088c71c088c71e3c088c71e3e3e0002008181031a0818d360818d366e0818d366e6f000200814102950814aab0814aab570814aab57578002008121025288129658812965cb8812965cbcbc00200806100c6480632cc80632cd9c80632cd9d9e00200805100a5280529a680529a74e80529a74f4f0020080310063180318e380318e3c780318e3c7c780200026004c07026038e826038e9d826038e9d9dc0200025004a0582502cb42502cb56c2502cb56d6e0200024804904c248269a248269b36248269b37370200021804301a2180d352180d356b2180d356b6b820002140428152140aaaa140aaad5a140aaad5d5c200020c04180ca0c065960c065972e0c065972f2e200005800b00385801c725801c72e65801c72e6e7200005400a802c54016595401659b35401659b3b3a00004c009801a4c00d34cc00d34e9cc00d34e9e9e000038007000e380071c780071c78f80071c78f8e00826000013380099c03c099c03c7a099c03c7a7b00825000012ac0095602e095602e5d095602e5d5d80824800012660093302709330274e89330274ecec0821800010cd0086680d886680d9b486680d9b5b60821400010aa8085540ac85540ad5a85540ad5b5b0820c00010664083320668332066cd8332066cdcd8805800002c1c0160e01d160e01d3a960e01d3abac805400002a160150b016950b016ad550b016ad6d6804c0000260d0130680d530680d5ab30680d5abab803800001c0700e038072e038072e5e038072e5e58960000002dc0016e001e16e001e3c96e001e3cbcc950000002b60015b001715b00172e55b00172e6e69300000026d00136800d936800d9b336800d9b3b38e0000001c7000e380074e380074e9e380074e9e9f80000000fc0007e0003c7e0003c78fe0003c78f8c0104c1338000001339e001339e00f81339e00f8fa0104a12ac0000012ad70012ad700bc12ad700bcbd01049126600000126738012673809e12673809e9e8104310cd0000010cd6c010cd6c03710cd6c037374104290aa8000010aad6010aad602b90aad602baba10419066400001066730106673019d06673019d9d100b02c1c000002c1ce802c1ce80762c1ce807676900a82a16000002a16b402a16b405b2a16b405b5b50098260d00000260d6a0260d6a035a60d6a035b5b00701c07000001c073901c073901cdc073901cdcd12c002dc0000002dc0f002dc0f007a2dc0f007a7a92a002b60000002b60b802b60b805d2b60b805d5d5260026d00000026d06c026d06c036a6d06c036b6b1c001c70000001c703a01c703a01d5c703a01d5d5f0000fc0000000fc01e00fc01e00f2fc01e00f2f28965b80000000016ef00016ef0003e16ef0003e3e49556c0000000015bb80015bb8002f15bb8002f2f2934da00000000136ec00136ec001b936ec001b9b98e38e000000000e3ba000e3ba000ece3ba000ececf81f80000000007e1e0007e1e0007a7e1e0007a7a7ff000000000003ff00003ff00003e3ff00003e3e200826099c1339e0000000099cf3e00099cf3e007e00825095612ad700000000956baf000956baf005f00824893312673800000009339e78009339e7804f80821886690cd6c0000000866b6dc00866b6dc01bc0821485550aad600000008556bae008556bae015e0820c833306673000000083339e70083339e700cf08058160e2c1ce8000000160e75d80160e75d803b88054150b2a16b4000000150b5b6c0150b5b6c02dc804c1306a60d6a0000001306b5d601306b5d601ae80380e039c07390000000e039cf300e039cf300e70960016e02dc0f000000016e079e8016e079e803d8950015b02b60b800000015b05d74015b05d7402ec9300136826d06c000000136836da0136836da01b68e000e381c703a0000000e381d7500e381d7500eb780007e00fc01e00000007e00f3c807e00f3c807984b2dc00016ef000000000b7780f800b7780f801f44aab600015bb800000000addc0bc00addc0bc017a49a6d000136ec000000009b7606e009b7606e00dd471c70000e3ba0000000071dd03b0071dd03b0076bc0fc00007e1e000000003f0f01e803f0f01e803d5ff8000003ff0000000001ff800f801ff800f801f212cb72dde0000000000002ddef80002ddef80007e12aadab770000000000002b77bc0002b77bc0005f1269b66dd80000000000026ddee00026ddee0003791c71dc774000000000001c777b0001c777b0001dcf03f0fc3c000000000000fc3de8000fc3de8000f67fe007fe00000000000007fe0f80007fe0f80007d3ffffc0000000000000003fff800003fff800003f000826099c1339e099cf3e000000000099cf3e7e0000825095612ad70956baf0000000000956baf5f000082489331267389339e780000000009339e7cf8000821886690cd6c866b6dc000000000866b6ddbc000821485550aad68556bae0000000008556baf5e000820c83330667383339e700000000083339e7cf0008058160e2c1ce960e75d800000000160e75dbb8008054150b2a16b550b5b6c00000000150b5b6edc00804c1306a60d6b306b5d6000000001306b5d7ae0080380e039c0739e039cf3000000000e039cf3e7000960016e02dc0f16e079e80000000016e079ebd800950015b02b60b95b05d740000000015b05d76ec009300136826d06d36836da00000000136836dbb6008e000e381c703ae381d75000000000e381d75eb00780007e00fc01e7e00f3c8000000007e00f3cf98004b2dc00016ef00b7780f8000000000b7780f9f4004aab600015bb80addc0bc000000000addc0bd7a0049a6d000136ec09b7606e0000000009b7606edd00471c70000e3ba071dd03b00000000071dd03b76803c0fc00007e1e03f0f01e8000000003f0f01ebd401ff8000003ff001ff800f8000000001ff800f9f20012cb72dde000002ddef800000000002ddef807e0012aadab77000002b77bc00000000002b77bc05f001269b66dd8000026ddee000000000026ddee0378011c71dc77400001c777b00000000001c777b01dc00f03f0fc3c00000fc3de80000000000fc3de80f6007fe007fe0000007fe0f800000000007fe0f807d003ffffc000000003fff8000000000003fff8003f0002596e5bbcb77be00000000000000005bbdf7e00002555b56eeaddef000000000000000056ef7df000024d36cdbb9b77b80000000000000004dbbdf78000238e3b8eef1ddec00000000000000038eef7dc0001e07e1f87bf0f7a0000000000000001f87bdf60000ffc00ffc1ff83e0000000000000000ffc1f7d00007ffff8000fffe000000000000000007fff03f00003ffffffff8000000000000000000003ffffe00000000826099c1339e099cf3e099cf3e7e0000000000000825095612ad70956baf0956baf5f000000000000082489331267389339e789339e7cf8000000000000821886690cd6c866b6dc866b6ddbc000000000000821485550aad68556bae8556baf5e000000000000820c83330667383339e783339e7cf0000000000008058160e2c1ce960e75d960e75dbb8000000000008054150b2a16b550b5b6d50b5b6edc00000000000804c1306a60d6b306b5d7306b5d7ae0000000000080380e039c0739e039cf3e039cf3e7000000000000960016e02dc0f16e079e96e079ebd800000000000950015b02b60b95b05d755b05d76ec000000000009300136826d06d36836db36836dbb6000000000008e000e381c703ae381d75e381d75eb00000000000780007e00fc01e7e00f3cfe00f3cf98000000000004b2dc00016ef00b7780f8b7780f9f4000000000004aab600015bb80addc0bcaddc0bd7a0000000000049a6d000136ec09b7606e9b7606edd00000000000471c70000e3ba071dd03b71dd03b76800000000003c0fc00007e1e03f0f01ebf0f01ebd400000000001ff8000003ff001ff800f9ff800f9f20000000000012cb72dde000002ddef802ddef807e0000000000012aadab77000002b77bc02b77bc05f000000000001269b66dd8000026ddee026ddee0378000000000011c71dc77400001c777b01c777b01dc00000000000f03f0fc3c00000fc3de80fc3de80f6000000000007fe007fe0000007fe0f807fe0f807d000000000003ffffc000000003fff8003fff8003f0000000000002596e5bbcb77be00000005bbdf7e00000000000002555b56eeaddef000000056ef7df000000000000024d36cdbb9b77b80000004dbbdf78000000000000238e3b8eef1ddec00000038eef7dc0000000000001e07e1f87bf0f7a0000001f87bdf60000000000000ffc00ffc1ff83e0000000ffc1f7d00000000000007ffff8000fffe000000007fff03f00000000000003ffffffff8000000000003ffffe0000000000000002596e5bbcb77be5bbdf7e000000000000000000002555b56eeaddef56ef7df0000000000000000000024d36cdbb9b77bcdbbdf780000000000000000000238e3b8eef1ddef8eef7dc00000000000000000001e07e1f87bf0f7bf87bdf600000000000000000000ffc00ffc1ff83effc1f7d000000000000000000007ffff8000fffe07fff03f000000000000000000003ffffffff800003ffffe0000000000000000000001fffffffffffffe000000000000000000000000000 165 i
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def vertex (i : Nat) := read 0x700d01601c0640a80d02602c038188290320940a80d04604c058070610a20c4248290321141281501a10c1181301601c30450861122144188890920a40c88508a0940a80d10610c1181301601c604a08c124228430911122144189091121241481920a2142282502a0348188308608c0980b00e602a04c0a41282305109211421850891112214418a09212224248290328148288508a0940a80d40640c4184304604c05807601a02c0640a81303105209411830851092114218608a1122224428831812824848890920a40cc0540a4144284504a05406c0340640c4184304604c05807 11 i
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def pairs (i : Nat) := read 0x7000000000000098000000000000a8000000000000b000000000000418000000000004280000000000043000000000000490000000000004a0000000000004c000000000010060000000000100a0000000000100c00000000001024000000000010280000000000103000000000001110000000000011200000000000114000000000001180000000004000c0000000004001400000000040018000000000400480000000004005000000000040060000000000402200000000004024000000000040280000000000403000000000004210000000000042200000000000424000000000004280000000000043000000002000018000000020000280000000200003000000002000090000000020000a0000000020000c000000002000440000000020004800000000200050000000002000600000000020042000000000200440000000002004800000000020050000000000200600000000002082000000000020840000000000208800000000002090000000000020a0000000000020c000000400000060000004000000a0000004000000c000000400000240000004000002800000040000030000000400001100000004000012000000040000140000000400001800000004000108000000040001100000000400012000000004000140000000040001800000000400208000000004002100000000040022000000000400240000000004002800000000040030000000000408100000000004082000000000040840000000000408800000000004090000000000040a0000000000040c000040000000060000400000000a0000400000000c000040000000240000400000002800004000000030000040000001100000400000012000004000000140000040000001800000400000108000004000001100000040000012000000400000140000004000001800000040000208000000400002100000004000022000000040000240000000400002800000004000030000000040008100000000400082000000004000840000000040008800000000400090000000004000a0000000004000c000000000404040000000004040800000000040410000000000404200000000004044000000000040480000000000405000000000004060040000000000300400000000005004000000000060040000000001200400000000014004000000000180040000000008800400000000090004000000000a0004000000000c000400000000840004000000008800040000000090000400000000a0000400000000c00004000000104000040000001080000400000011000004000000120000040000001400000400000018000004000004080000040000041000000400000420000004000004400000040000048000000400000500000004000006000000040002020000000400020400000004000208000000040002100000000400022000000004000240000000040002800000000400030000000004020100000000040202000000000402040000000004020800000000040210000000000402200000000004024000000000040280000000000403 55 i
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def join {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x ||| join f xs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def forbiddenPair (a b : Nat) : Nat :=
  if vertex a &&& vertex b == 0 then away a &&& away b else 0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def refusals : State → Nat
  | [] => 0
  | a :: s => join (forbiddenPair a) s ||| refusals s
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def movable (s : State) : Nat := fullWord ^^^ (join blocked s ||| refusals s)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def pairBits (a t : Nat) : Bool :=
  ((blocked a).testBit t == (pairs a &&& pairs t != 0)) &&
  ((away a).testBit t == (vertex a &&& vertex t == 0))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def allBits (a : Nat) := (List.range 165).all (pairBits a)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def original (a : Nat) : Bool := pairs a == MaskTable.get a && vertex a == E19MatchTwo.vmask a
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def win (a j : Nat) : Bool :=
  (List.range' (15*j) 15).all (pairBits a)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem fromEleven (p : Nat → Bool)
    (h0 : p 0 = true)
    (h1 : p 1 = true)
    (h2 : p 2 = true)
    (h3 : p 3 = true)
    (h4 : p 4 = true)
    (h5 : p 5 = true)
    (h6 : p 6 = true)
    (h7 : p 7 = true)
    (h8 : p 8 = true)
    (h9 : p 9 = true)
    (h10 : p 10 = true)
    (j : Nat) (hj : j < 11) : p j = true := by
  match j with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
  | 4 => exact h4
  | 5 => exact h5
  | 6 => exact h6
  | 7 => exact h7
  | 8 => exact h8
  | 9 => exact h9
  | 10 => exact h10
  | _+11 => omega
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem soundRow {a : Nat} (h : ∀ j, j < 11 → win a j = true) : allBits a = true := by
  apply List.all_eq_true.mpr
  intro t member
  have ht := List.mem_range.mp member
  have small : t/15 < 11 := by omega
  exact List.all_eq_true.mp (h (t/15) small) t (List.mem_range'_1.mpr ⟨by omega,by omega⟩)


set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
structure Checked where
  original_ok : ∀ a, a < 165 → original a = true
  verified : ∀ a, a < 165 → allBits a = true

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem join_bit {α : Type} (f : α → Nat) (s : List α) (t : Nat) :
    (join f s).testBit t = true ↔ ∃ a ∈ s, (f a).testBit t = true := by
  induction s with
  | nil => simp [join]
  | cons a xs ih => simp [join,Nat.testBit_or,ih]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem real (v : Checked) (a : Nat) (ha : a < 165) : pairs a = pairMask a ∧ vertex a = vmask a := by
  have h := v.original_ok a ha
  simpa only [original,Bool.and_eq_true,beq_iff_eq,MaskTable.get_eq a ha] using h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem compatible_of_blocked (v : Checked) {a t : Nat} (ha : a < 165) (ht : t < 165)
    (bit : (blocked a).testBit t = true) : pairMask a &&& pairMask t ≠ 0 := by
  have h := List.all_eq_true.mp (v.verified a ha) t (List.mem_range.mpr ht)
  simp only [pairBits,Bool.and_eq_true,beq_iff_eq] at h
  have eq := h.1
  rw [bit,(real v a ha).1,(real v t ht).1] at eq
  exact bne_iff_ne.mp eq.symm

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem genuine_away (v : Checked) {a t : Nat} (ha : a < 165) (ht : t < 165)
    (bit : (away a).testBit t = true) : apart t a = true := by
  have h := List.all_eq_true.mp (v.verified a ha) t (List.mem_range.mpr ht)
  simp only [pairBits,Bool.and_eq_true,beq_iff_eq] at h
  have eq := h.2
  rw [bit,(real v a ha).2,(real v t ht).2] at eq
  simpa only [apart,Nat.and_comm] using eq.symm

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem member_clean (s : State) (init v a : Nat)
    (zero : s.foldl (fun m i => m ||| pairMask i) init &&& v = 0) (ha : a ∈ s) :
    pairMask a &&& v = 0 := by
  have aux (l : State) (m : Nat) :
      l.foldl (fun u i => u ||| pairMask i) m &&& v = 0 →
      m &&& v = 0 ∧ ∀ x ∈ l, pairMask x &&& v = 0 := by
    induction l generalizing m with
    | nil => simp
    | cons b xs ih =>
      intro h
      have facts := ih (m ||| pairMask b) h
      have both : m &&& v = 0 ∧ pairMask b &&& v = 0 := by
        rw [Nat.and_or_distrib_right] at facts
        exact Nat.or_eq_zero_iff.mp facts.1
      exact ⟨both.1,fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ both.2) (facts.2 x)⟩
  exact (aux s init zero).2 a ha

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem refused_means_matching (v : Checked) (s : State) (bounds : ∀ i ∈ s, i < 165) (t : Nat) (ht : t < 165)
    (bad : (refusals s).testBit t = true) :
    ∃ a ∈ s, ∃ b ∈ s, apart a b = true ∧ apart t a = true ∧ apart t b = true := by
  induction s with
  | nil => simp [refusals] at bad
  | cons a xs ih =>
    have ha := bounds a List.mem_cons_self
    have tail : ∀ i ∈ xs, i < 165 := fun i hi => bounds i (List.mem_cons_of_mem a hi)
    simp only [refusals,Nat.testBit_or,Bool.or_eq_true] at bad
    rcases bad with hit | later
    · obtain ⟨b,hb,h⟩ := (join_bit _ _ _).mp hit
      have hb' := tail b hb
      unfold forbiddenPair at h
      split at h
      next apartAB =>
        have AB : apart a b = true := by
          simpa only [apart,← (real v a ha).2,← (real v b hb').2] using apartAB
        have need : (away a).testBit t = true ∧ (away b).testBit t = true := by
          simpa only [Nat.testBit_and,Bool.and_eq_true] using h
        exact ⟨a,List.mem_cons_self,b,List.mem_cons_of_mem a hb,AB,genuine_away v ha ht need.1,
          genuine_away v hb' ht need.2⟩
      next => simp at h
    · obtain ⟨x,hx,y,hy,rest⟩ := ih tail later
      exact ⟨x,List.mem_cons_of_mem a hx,y,List.mem_cons_of_mem a hy,rest⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem eligible_checked (v : Checked) (s : State) (bounds : ∀ a ∈ s, a < 165) (t : Nat) (ht : t < 165)
    (ok : allowed s t = true) (good : ∀ a ∈ s, ∀ b ∈ s,
      apart a b = true → apart t a = true → apart t b = true → False) :
    (movable s).testBit t = true := by
  have zero : occupied s &&& pairMask t = 0 := by
    simpa only [allowed,ht,decide_true,Bool.true_and,beq_iff_eq] using ok
  have clean : (join blocked s).testBit t = false := by
    cases arg : (join blocked s).testBit t with
    | false => rfl
    | true =>
      obtain ⟨a,ha,h⟩ := (join_bit _ _ _).mp arg
      exact False.elim (compatible_of_blocked v (bounds _ ha) ht h (member_clean s 0 (pairMask t) a zero ha))
  have survives : (refusals s).testBit t = false := by
    cases arg : (refusals s).testBit t with
    | false => rfl
    | true =>
      obtain ⟨a,ha,b,hb,p,q,r⟩ := refused_means_matching v s bounds t ht arg
      exact False.elim (good a ha b hb p q r)
  simp only [movable,fullWord,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,ht,decide_true,
    Nat.testBit_or,clean,survives]
  rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b0 : allBits 0 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b1 : allBits 1 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b2 : allBits 2 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b3 : allBits 3 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b4 : allBits 4 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b5 : allBits 5 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b6 : allBits 6 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b7 : allBits 7 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b8 : allBits 8 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b9 : allBits 9 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b10 : allBits 10 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b11 : allBits 11 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b12 : allBits 12 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b13 : allBits 13 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b14 : allBits 14 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b15 : allBits 15 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b16 : allBits 16 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b17 : allBits 17 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b18 : allBits 18 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b19 : allBits 19 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b20 : allBits 20 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b21 : allBits 21 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b22 : allBits 22 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b23 : allBits 23 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b24 : allBits 24 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b25 : allBits 25 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b26 : allBits 26 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b27 : allBits 27 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b28 : allBits 28 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b29 : allBits 29 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b30 : allBits 30 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b31 : allBits 31 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b32 : allBits 32 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b33 : allBits 33 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b34 : allBits 34 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b35 : allBits 35 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b36 : allBits 36 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b37 : allBits 37 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b38 : allBits 38 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b39 : allBits 39 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b40 : allBits 40 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b41 : allBits 41 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b42 : allBits 42 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b43 : allBits 43 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b44 : allBits 44 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b45 : allBits 45 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b46 : allBits 46 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b47 : allBits 47 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b48 : allBits 48 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b49 : allBits 49 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b50 : allBits 50 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b51 : allBits 51 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b52 : allBits 52 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b53 : allBits 53 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b54 : allBits 54 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b55 : allBits 55 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b56 : allBits 56 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b57 : allBits 57 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b58 : allBits 58 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b59 : allBits 59 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b60 : allBits 60 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b61 : allBits 61 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b62 : allBits 62 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b63 : allBits 63 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b64 : allBits 64 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b65 : allBits 65 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b66 : allBits 66 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b67 : allBits 67 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b68 : allBits 68 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b69 : allBits 69 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b70 : allBits 70 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b71 : allBits 71 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b72 : allBits 72 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b73 : allBits 73 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b74 : allBits 74 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b75 : allBits 75 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b76 : allBits 76 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b77 : allBits 77 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b78 : allBits 78 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b79 : allBits 79 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b80 : allBits 80 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b81 : allBits 81 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b82 : allBits 82 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b83 : allBits 83 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b84 : allBits 84 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b85 : allBits 85 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b86 : allBits 86 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b87 : allBits 87 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b88 : allBits 88 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b89 : allBits 89 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b90 : allBits 90 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b91 : allBits 91 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b92 : allBits 92 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b93 : allBits 93 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b94 : allBits 94 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b95 : allBits 95 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b96 : allBits 96 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b97 : allBits 97 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b98 : allBits 98 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b99 : allBits 99 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b100 : allBits 100 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b101 : allBits 101 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b102 : allBits 102 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b103 : allBits 103 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b104 : allBits 104 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b105 : allBits 105 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b106 : allBits 106 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b107 : allBits 107 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b108 : allBits 108 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b109 : allBits 109 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b110 : allBits 110 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b111 : allBits 111 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b112 : allBits 112 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b113 : allBits 113 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b114 : allBits 114 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b115 : allBits 115 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b116 : allBits 116 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b117 : allBits 117 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b118 : allBits 118 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b119 : allBits 119 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b120 : allBits 120 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b121 : allBits 121 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b122 : allBits 122 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b123 : allBits 123 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b124 : allBits 124 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b125 : allBits 125 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b126 : allBits 126 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b127 : allBits 127 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b128 : allBits 128 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b129 : allBits 129 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b130 : allBits 130 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b131 : allBits 131 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b132 : allBits 132 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b133 : allBits 133 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b134 : allBits 134 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b135 : allBits 135 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b136 : allBits 136 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b137 : allBits 137 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b138 : allBits 138 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b139 : allBits 139 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b140 : allBits 140 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b141 : allBits 141 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b142 : allBits 142 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b143 : allBits 143 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b144 : allBits 144 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b145 : allBits 145 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b146 : allBits 146 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b147 : allBits 147 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b148 : allBits 148 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b149 : allBits 149 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b150 : allBits 150 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b151 : allBits 151 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b152 : allBits 152 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b153 : allBits 153 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b154 : allBits 154 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b155 : allBits 155 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b156 : allBits 156 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b157 : allBits 157 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b158 : allBits 158 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b159 : allBits 159 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b160 : allBits 160 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b161 : allBits 161 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b162 : allBits 162 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b163 : allBits 163 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem b164 : allBits 164 = true := by
  apply soundRow
  apply fromEleven
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem verified (a : Nat) (h : a < 165) : allBits a = true := by
  match a with
  | 0 => exact b0
  | 1 => exact b1
  | 2 => exact b2
  | 3 => exact b3
  | 4 => exact b4
  | 5 => exact b5
  | 6 => exact b6
  | 7 => exact b7
  | 8 => exact b8
  | 9 => exact b9
  | 10 => exact b10
  | 11 => exact b11
  | 12 => exact b12
  | 13 => exact b13
  | 14 => exact b14
  | 15 => exact b15
  | 16 => exact b16
  | 17 => exact b17
  | 18 => exact b18
  | 19 => exact b19
  | 20 => exact b20
  | 21 => exact b21
  | 22 => exact b22
  | 23 => exact b23
  | 24 => exact b24
  | 25 => exact b25
  | 26 => exact b26
  | 27 => exact b27
  | 28 => exact b28
  | 29 => exact b29
  | 30 => exact b30
  | 31 => exact b31
  | 32 => exact b32
  | 33 => exact b33
  | 34 => exact b34
  | 35 => exact b35
  | 36 => exact b36
  | 37 => exact b37
  | 38 => exact b38
  | 39 => exact b39
  | 40 => exact b40
  | 41 => exact b41
  | 42 => exact b42
  | 43 => exact b43
  | 44 => exact b44
  | 45 => exact b45
  | 46 => exact b46
  | 47 => exact b47
  | 48 => exact b48
  | 49 => exact b49
  | 50 => exact b50
  | 51 => exact b51
  | 52 => exact b52
  | 53 => exact b53
  | 54 => exact b54
  | 55 => exact b55
  | 56 => exact b56
  | 57 => exact b57
  | 58 => exact b58
  | 59 => exact b59
  | 60 => exact b60
  | 61 => exact b61
  | 62 => exact b62
  | 63 => exact b63
  | 64 => exact b64
  | 65 => exact b65
  | 66 => exact b66
  | 67 => exact b67
  | 68 => exact b68
  | 69 => exact b69
  | 70 => exact b70
  | 71 => exact b71
  | 72 => exact b72
  | 73 => exact b73
  | 74 => exact b74
  | 75 => exact b75
  | 76 => exact b76
  | 77 => exact b77
  | 78 => exact b78
  | 79 => exact b79
  | 80 => exact b80
  | 81 => exact b81
  | 82 => exact b82
  | 83 => exact b83
  | 84 => exact b84
  | 85 => exact b85
  | 86 => exact b86
  | 87 => exact b87
  | 88 => exact b88
  | 89 => exact b89
  | 90 => exact b90
  | 91 => exact b91
  | 92 => exact b92
  | 93 => exact b93
  | 94 => exact b94
  | 95 => exact b95
  | 96 => exact b96
  | 97 => exact b97
  | 98 => exact b98
  | 99 => exact b99
  | 100 => exact b100
  | 101 => exact b101
  | 102 => exact b102
  | 103 => exact b103
  | 104 => exact b104
  | 105 => exact b105
  | 106 => exact b106
  | 107 => exact b107
  | 108 => exact b108
  | 109 => exact b109
  | 110 => exact b110
  | 111 => exact b111
  | 112 => exact b112
  | 113 => exact b113
  | 114 => exact b114
  | 115 => exact b115
  | 116 => exact b116
  | 117 => exact b117
  | 118 => exact b118
  | 119 => exact b119
  | 120 => exact b120
  | 121 => exact b121
  | 122 => exact b122
  | 123 => exact b123
  | 124 => exact b124
  | 125 => exact b125
  | 126 => exact b126
  | 127 => exact b127
  | 128 => exact b128
  | 129 => exact b129
  | 130 => exact b130
  | 131 => exact b131
  | 132 => exact b132
  | 133 => exact b133
  | 134 => exact b134
  | 135 => exact b135
  | 136 => exact b136
  | 137 => exact b137
  | 138 => exact b138
  | 139 => exact b139
  | 140 => exact b140
  | 141 => exact b141
  | 142 => exact b142
  | 143 => exact b143
  | 144 => exact b144
  | 145 => exact b145
  | 146 => exact b146
  | 147 => exact b147
  | 148 => exact b148
  | 149 => exact b149
  | 150 => exact b150
  | 151 => exact b151
  | 152 => exact b152
  | 153 => exact b153
  | 154 => exact b154
  | 155 => exact b155
  | 156 => exact b156
  | 157 => exact b157
  | 158 => exact b158
  | 159 => exact b159
  | 160 => exact b160
  | 161 => exact b161
  | 162 => exact b162
  | 163 => exact b163
  | 164 => exact b164
  | _+165 => omega
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r0 : (List.range' 0 6).all original = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r6 : (List.range' 6 6).all original = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r12 : (List.range' 12 6).all original = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r18 : (List.range' 18 6).all original = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r24 : (List.range' 24 6).all original = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r30 : (List.range' 30 6).all original = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r36 : (List.range' 36 6).all original = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r42 : (List.range' 42 6).all original = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r48 : (List.range' 48 6).all original = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r54 : (List.range' 54 6).all original = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r60 : (List.range' 60 6).all original = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r66 : (List.range' 66 6).all original = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r72 : (List.range' 72 6).all original = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r78 : (List.range' 78 6).all original = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r84 : (List.range' 84 6).all original = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r90 : (List.range' 90 6).all original = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r96 : (List.range' 96 6).all original = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r102 : (List.range' 102 6).all original = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r108 : (List.range' 108 6).all original = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r114 : (List.range' 114 6).all original = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r120 : (List.range' 120 6).all original = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r126 : (List.range' 126 6).all original = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r132 : (List.range' 132 6).all original = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r138 : (List.range' 138 6).all original = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r144 : (List.range' 144 6).all original = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r150 : (List.range' 150 6).all original = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r156 : (List.range' 156 6).all original = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r162 : (List.range' 162 3).all original = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem original_ok (a : Nat) (h : a < 165) : original a = true := by
  by_cases h6 : a < 6
  · exact List.all_eq_true.mp r0 _ (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h12 : a < 12
  · exact List.all_eq_true.mp r6 _ (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h18 : a < 18
  · exact List.all_eq_true.mp r12 _ (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h24 : a < 24
  · exact List.all_eq_true.mp r18 _ (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h30 : a < 30
  · exact List.all_eq_true.mp r24 _ (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h36 : a < 36
  · exact List.all_eq_true.mp r30 _ (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h42 : a < 42
  · exact List.all_eq_true.mp r36 _ (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h48 : a < 48
  · exact List.all_eq_true.mp r42 _ (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h54 : a < 54
  · exact List.all_eq_true.mp r48 _ (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h60 : a < 60
  · exact List.all_eq_true.mp r54 _ (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h66 : a < 66
  · exact List.all_eq_true.mp r60 _ (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h72 : a < 72
  · exact List.all_eq_true.mp r66 _ (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h78 : a < 78
  · exact List.all_eq_true.mp r72 _ (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h84 : a < 84
  · exact List.all_eq_true.mp r78 _ (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h90 : a < 90
  · exact List.all_eq_true.mp r84 _ (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h96 : a < 96
  · exact List.all_eq_true.mp r90 _ (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h102 : a < 102
  · exact List.all_eq_true.mp r96 _ (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h108 : a < 108
  · exact List.all_eq_true.mp r102 _ (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h114 : a < 114
  · exact List.all_eq_true.mp r108 _ (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h120 : a < 120
  · exact List.all_eq_true.mp r114 _ (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h126 : a < 126
  · exact List.all_eq_true.mp r120 _ (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h132 : a < 132
  · exact List.all_eq_true.mp r126 _ (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h138 : a < 138
  · exact List.all_eq_true.mp r132 _ (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h144 : a < 144
  · exact List.all_eq_true.mp r138 _ (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h150 : a < 150
  · exact List.all_eq_true.mp r144 _ (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h156 : a < 156
  · exact List.all_eq_true.mp r150 _ (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h162 : a < 162
  · exact List.all_eq_true.mp r156 _ (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  exact List.all_eq_true.mp r162 _ (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem eligible_of_state (s : State) (bounds : ∀ a ∈ s, a < 165) (t : Nat) (ht : t < 165)
    (ok : allowed s t = true) (good : ∀ a ∈ s, ∀ b ∈ s,
      apart a b = true → apart t a = true → apart t b = true → False) :
    (movable s).testBit t = true :=
  eligible_checked ⟨original_ok,verified⟩ s bounds t ht ok good
end E19MatchTwo.Geo
end

/- MaskCore -/
section
namespace EFL11.MaskCore

def unionWith {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | a :: as => f a ||| unionWith f as

theorem unionWith_bit {α : Type} (f : α → Nat) (xs : List α) (i : Nat) :
    (unionWith f xs).testBit i = true ↔ ∃ a ∈ xs, (f a).testBit i = true := by
  induction xs with
  | nil => simp [unionWith]
  | cons a xs ih =>
    simp only [unionWith, Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨b,hb,h⟩)
      · exact ⟨a, Or.inl rfl, h⟩
      · exact ⟨b, Or.inr hb, h⟩
    · rintro ⟨b, rfl | hb, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨b,hb,h⟩

def bits (indices : List Nat) : Nat := unionWith (fun i => 2 ^ i) indices

theorem bits_spec (xs : List Nat) (i : Nat) :
    (bits xs).testBit i = true ↔ i ∈ xs := by
  simp [bits, unionWith_bit, Nat.testBit_two_pow]

theorem subset_bit {a b i : Nat} (sub : a &&& b = a) (ha : a.testBit i = true) :
    b.testBit i = true := by
  have h := congrArg (fun v : Nat => v.testBit i) sub
  simpa only [Nat.testBit_and, ha, Bool.true_and] using h

theorem separate_bit {a b i : Nat} (dis : a &&& b = 0) (ha : a.testBit i = true) :
    b.testBit i ≠ true := by
  intro hb
  have h := congrArg (fun v : Nat => v.testBit i) dis
  simpa [ha,hb] using h

/-- Compute the union and test that distinct entries have no common bit in one pass. -/
def scan {α : Type} (f : α → Nat) : List α → Nat × Bool
  | [] => (0,true)
  | a::as =>
    let rest := scan f as
    (f a ||| rest.1, rest.2 && decide (f a &&& rest.1 = 0))

theorem scan_union {α : Type} (f : α → Nat) (xs : List α) :
    (scan f xs).1 = unionWith f xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [scan, unionWith, ih]

theorem scan_disjoint {α : Type} (f : α → Nat) (xs : List α) (ok : (scan f xs).2 = true) :
    ∀ a ∈ xs, ∀ b ∈ xs, a ≠ b → ∀ i, (f a).testBit i = true → (f b).testBit i ≠ true := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    change ((scan f xs).2 && decide (f x &&& (scan f xs).1 = 0)) = true at ok
    simp only [Bool.and_eq_true, decide_eq_true_eq, scan_union] at ok
    have separate {a : α} (ha : a ∈ xs) {i : Nat} (hx : (f x).testBit i = true)
        (h : (f a).testBit i = true) : False :=
      separate_bit ok.2 hx ((unionWith_bit f xs i).2 ⟨a,ha,h⟩)
    intro a ha b hb ne i hi hj
    rcases List.mem_cons.mp ha with ax | aTail
    · rcases List.mem_cons.mp hb with bx | bTail
      · exact ne (ax.trans bx.symm)
      · exact separate bTail (by simpa only [ax] using hi) hj
    · rcases List.mem_cons.mp hb with bx | bTail
      · exact separate aTail (by simpa only [bx] using hj) hi
      · exact ih ok.1 a aTail b bTail ne i hi hj

end EFL11.MaskCore
end

/- MaskGeometry -/
section
namespace EFL11.MaskPalette
open EFL11.Cyclic EFL11.PaletteCheck EFL11.MaskCore

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
abbrev R := Nat × Point

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def verts (i : Nat) : List Point :=
  let (a,b,c) := E19Enum.fastDecode i
  [pointOf a, pointOf b, pointOf c]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def links (i : Nat) : List (Point × Point) :=
  let (a,b,c) := E19Enum.fastDecode i
  let x := pointOf a
  let y := pointOf b
  let z := pointOf c
  [(x,y),(y,x),(x,z),(z,x),(y,z),(z,y)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem mem_verts (i : Nat) (v : Point) : v ∈ verts i ↔ v ∈ decodeBlock i := by
  rcases eqn : E19Enum.fastDecode i with ⟨a,b,c⟩
  simp [verts, decodeBlock, eqn]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem endpoints (i : Nat) (u v : Point) (h : (u,v) ∈ links i) :
    u ∈ decodeBlock i ∧ v ∈ decodeBlock i := by
  rcases eqn : E19Enum.fastDecode i with ⟨a,b,c⟩
  simp [links, eqn] at h
  simp [decodeBlock, eqn]
  grind

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private theorem legalCardTable : (List.range 165).all
    (fun i => decide ((decodeBlock i).card = 3)) = true := by
  set_option maxRecDepth 200000 in decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem legalCard (i : Nat) (hi : i < 165) : (decodeBlock i).card = 3 :=
  of_decide_eq_true (List.all_eq_true.mp legalCardTable i (List.mem_range.mpr hi))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def key (v c : Point) : Nat := 11 * c.val + v.val

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem key_inj {u v a b : Point} (h : key u a = key v b) : u = v ∧ a = b := by
  unfold key at h
  have hu := u.isLt
  have hv := v.isLt
  constructor <;> apply Fin.ext <;> omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def useMask (p : R) : Nat := bits ((verts p.1).map fun v => key v p.2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem useBit (p : R) {v : Point} (h : v ∈ decodeBlock p.1) :
    (useMask p).testBit (key v p.2) = true :=
  (bits_spec _ _).mpr (List.mem_map.mpr ⟨v,(mem_verts _ _).mpr h,rfl⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def edgeMask (labels : List Nat) (p : R) : Nat :=
  bits ((links p.1).map fun z => key z.1 (lab labels z.1 + lab labels z.2))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def selfMask (labels : List Nat) : Nat := bits ((List.range 11).map fun i =>
  let v := pointOf i
  key v (lab labels v + lab labels v))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def allowedMask (labels : List Nat) (rows : List R) : Nat :=
  selfMask labels ||| unionWith (edgeMask labels) rows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem allowedBit (labels : List Nat) (rows : List R) (v c : Point)
    (h : (allowedMask labels rows).testBit (key v c) = true) :
    c = lab labels v + lab labels v ∨
      ∃ p ∈ rows, ∃ w ∈ decodeBlock p.1, v ∈ decodeBlock p.1 ∧
        c = lab labels v + lab labels w := by
  simp only [allowedMask, Nat.testBit_or, Bool.or_eq_true, unionWith_bit] at h
  rcases h with hs | ⟨p,hp,he⟩
  · obtain ⟨i,_,e⟩ := List.mem_map.mp ((bits_spec _ _).mp hs)
    obtain ⟨hv,hc⟩ := key_inj e
    exact Or.inl (by simpa only [hv] using hc.symm)
  · obtain ⟨⟨a,b⟩,hab,e⟩ := List.mem_map.mp ((bits_spec _ _).mp he)
    obtain ⟨hv,hc⟩ := key_inj e
    obtain ⟨ha,hb⟩ := endpoints _ _ _ hab
    change a = v at hv
    change lab labels a + lab labels b = c at hc
    subst v
    exact Or.inr ⟨p,hp,b,hb,ha,hc.symm⟩

end EFL11.MaskPalette
end

/- MaskReflection -/
section
namespace EFL11.MaskPalette
open EFL11.Cyclic EFL11.PaletteCheck EFL11.MaskCore

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def rawRows : List Nat → List Nat → List R
  | [], _ => []
  | t::ts, cs => (t, pointOf (cs.headD 0)) :: rawRows ts cs.tail

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem raw_blocks (s cs : List Nat) :
    (rawRows s cs).map (fun p => decodeBlock p.1) = s.map decodeBlock := by
  induction s generalizing cs with
  | nil => rfl
  | cons t ts ih => simp [rawRows, ih]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def orderOK (labels : List Nat) : Bool :=
  decide (∀ v : Point, unlab labels (lab labels v) = v)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def fastOK (s labels colors : List Nat) : Bool :=
  let rows := rawRows s colors
  let seen := scan useMask rows
  (((orderOK labels && (rows.all fun p => decide (p.1 < 165))) && seen.2) &&
    decide (seen.1 &&& allowedMask labels rows = seen.1))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem fastOK_sound (s labels colors : List Nat) (h : fastOK s labels colors = true) :
    hasPalette (decodeState s) := by
  let rows := rawRows s colors
  change (((orderOK labels && (rows.all fun p => decide (p.1 < 165))) &&
    (scan useMask rows).2) && decide ((scan useMask rows).1 &&& allowedMask labels rows =
      (scan useMask rows).1)) = true at h
  simp only [orderOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc] at h
  obtain ⟨inverse,valid,separate,subset⟩ := h
  have inj : Function.Injective (lab labels) := fun _ _ eqn =>
    (inverse _).symm.trans ((congrArg (unlab labels) eqn).trans (inverse _))
  have inSystem {p : R} (hp : p ∈ rows) : decodeBlock p.1 ∈ decodeState s := by
    apply List.mem_toFinset.mpr
    rw [← raw_blocks s colors]
    exact List.mem_map.mpr ⟨p,hp,rfl⟩
  have represented (E : decodeState s) : ∃ p ∈ rows, decodeBlock p.1 = E.val := by
    have h := List.mem_toFinset.mp E.property
    change E.val ∈ s.map decodeBlock at h
    rw [← raw_blocks s colors] at h
    exact List.mem_map.mp h
  classical
  let pick : Block → R := fun E => if hE : E ∈ decodeState s then
    Classical.choose (represented ⟨E,hE⟩) else (0,0)
  have selected (E : Block) (he : E ∈ decodeState s) :
      pick E ∈ rows ∧ decodeBlock (pick E).1 = E := by
    simpa only [pick, dif_pos he] using Classical.choose_spec (represented ⟨E,he⟩)
  refine ⟨lab labels, inj, fun E => (pick E).2, ?_, ?_⟩
  · intro E he v hv w eqn
    obtain ⟨hp,hpE⟩ := selected E he
    have vmem : v ∈ decodeBlock (pick E).1 := hpE.symm ▸ hv
    have pbit := useBit (pick E) vmem
    have bit : (scan useMask rows).1.testBit (key v (pick E).2) = true := by
      rw [scan_union]
      exact (unionWith_bit _ _ _).mpr ⟨pick E,hp,pbit⟩
    rcases allowedBit labels rows v (pick E).2 (subset_bit subset bit) with self | ⟨q,hq,z,hz,hv',ec⟩
    · exact Or.inl (inj (add_left_cancel (eqn.trans self))).symm
    · have same : w = z := inj (add_left_cancel (eqn.trans ec))
      exact Or.inr ⟨decodeBlock q.1,inSystem hq,(legalCard q.1 (valid q hq)).ge,
        hv',same.symm ▸ hz⟩
  · intro E he F hf ne meet equal
    change (pick E).2 = (pick F).2 at equal
    obtain ⟨pe,eqE⟩ := selected E he
    obtain ⟨pf,eqF⟩ := selected F hf
    have hd : pick E ≠ pick F := by
      intro eqn
      exact ne (eqE.symm.trans ((congrArg (fun p : R => decodeBlock p.1) eqn).trans eqF))
    obtain ⟨v,hv⟩ := meet
    obtain ⟨hve,hvf⟩ := Finset.mem_inter.mp hv
    have be := useBit (pick E) (eqE.symm ▸ hve)
    have bf := useBit (pick F) (eqF.symm ▸ hvf)
    have forbid := scan_disjoint useMask rows separate (pick E) pe (pick F) pf hd _ be
    exact forbid (by simpa only [equal] using bf)

end EFL11.MaskPalette
end

/- CachedMask -/
section
namespace EFL11.MaskPalette
open EFL11.Cyclic EFL11.PaletteCheck EFL11.MaskCore

theorem pointOf_val (c : Point) : pointOf c.val = c :=
  Fin.ext (Nat.mod_eq_of_lt c.isLt)

def useTableOK (base : Array Nat) : Bool :=
  (List.range 165).all fun i => (List.range 11).all fun c =>
    decide ((base[i]?.getD 0) <<< (11*c) = useMask (i,pointOf c))

def edgeTableOK (labels : List Nat) (table : Array Nat) : Bool :=
  (List.range 165).all fun i => decide (table[i]?.getD 0 = edgeMask labels (i,0))

def lookupUse (base : Array Nat) (p : R) : Nat :=
  if p.1 < 165 then (base[p.1]?.getD 0) <<< (11*p.2.val) else useMask p

def lookupEdge (table : Array Nat) (labels : List Nat) (p : R) : Nat :=
  if p.1 < 165 then table[p.1]?.getD 0 else edgeMask labels p

theorem lookupUse_eq (base : Array Nat) (h : useTableOK base = true) :
    lookupUse base = useMask := by
  funext p
  obtain ⟨i,c⟩ := p
  by_cases hi : i < 165
  · have row := List.all_eq_true.mp h i (List.mem_range.mpr hi)
    have hc := of_decide_eq_true (List.all_eq_true.mp row c.val (List.mem_range.mpr c.isLt))
    simpa only [lookupUse, if_pos hi, pointOf_val] using hc
  · simp [lookupUse, hi]

theorem lookupEdge_eq (table : Array Nat) (labels : List Nat) (h : edgeTableOK labels table = true) :
    lookupEdge table labels = edgeMask labels := by
  funext p
  obtain ⟨i,c⟩ := p
  by_cases hi : i < 165
  · have row := of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range.mpr hi))
    simpa only [lookupEdge, if_pos hi, edgeMask] using row
  · simp [lookupEdge, hi]

/-- The cached checker consumes only packed masks after validating the tables once. -/
def cachedOK (base table : Array Nat) (diag : Nat) (s cs : List Nat) : Bool :=
  let rows := rawRows s cs
  let used (p : R) := (base[p.1]?.getD 0) <<< (11*p.2.val)
  let seen := scan used rows
  let allowed := diag ||| unionWith (fun p : R => table[p.1]?.getD 0) rows
  (((rows.all fun p => decide (p.1 < 165)) && seen.2) && decide (seen.1 &&& allowed = seen.1))

theorem scan_congr {α : Type} {f g : α → Nat} (xs : List α) (h : ∀ x ∈ xs, f x = g x) :
    scan f xs = scan g xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [scan, h a (by simp), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem union_congr {α : Type} {f g : α → Nat} (xs : List α) (h : ∀ x ∈ xs, f x = g x) :
    unionWith f xs = unionWith g xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [unionWith, h a (by simp), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem cachedOK_sound (base table : Array Nat) (diag : Nat) (s labels cs : List Nat)
    (hu : useTableOK base = true) (he : edgeTableOK labels table = true)
    (hd : diag = selfMask labels) (ho : orderOK labels = true)
    (hc : cachedOK base table diag s cs = true) : hasPalette (decodeState s) := by
  let rows := rawRows s cs
  let f := fun p : R => (base[p.1]?.getD 0) <<< (11*p.2.val)
  let e := fun p : R => table[p.1]?.getD 0
  change (((rows.all fun p => decide (p.1 < 165)) && (scan f rows).2) &&
    decide ((scan f rows).1 &&& (diag ||| unionWith e rows) = (scan f rows).1)) = true at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc] at hc
  obtain ⟨valid,dis,sub⟩ := hc
  have hf : scan f rows = scan useMask rows := scan_congr _ fun p hp => by
    have h := congrFun (lookupUse_eq base hu) p
    simpa only [lookupUse, if_pos (valid p hp), f] using h
  have hE : unionWith e rows = unionWith (edgeMask labels) rows := union_congr _ fun p hp => by
    have h := congrFun (lookupEdge_eq table labels he) p
    simpa only [lookupEdge, if_pos (valid p hp), e] using h
  apply fastOK_sound s labels cs
  change (((orderOK labels && (rows.all fun p => decide (p.1 < 165))) &&
    (scan useMask rows).2) && decide ((scan useMask rows).1 &&& allowedMask labels rows =
      (scan useMask rows).1)) = true
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc]
  exact ⟨ho,valid,by simpa only [hf] using dis,by simpa only [hf,hd,hE,allowedMask] using sub⟩

end EFL11.MaskPalette
end

/- MaskStream -/
section
namespace EFL11.MaskPalette
open EFL11.Cyclic EFL11.PaletteCheck EFL11.MaskCore

/-- Update the occupied and available bits during one forward traversal. -/
def maskLoop (uMask aMask : R → Nat) : List R → Nat → Nat → Bool
  | [], seen, allowed => decide (seen &&& allowed = seen)
  | p::ps, seen, allowed =>
    decide (p.1 < 165 ∧ seen &&& uMask p = 0) &&
      maskLoop uMask aMask ps (seen ||| uMask p) (allowed ||| aMask p)

theorem maskLoop_sound (uMask aMask : R → Nat) (xs : List R) (seen allowed : Nat)
    (h : maskLoop uMask aMask xs seen allowed = true) :
    (∀ p ∈ xs, p.1 < 165) ∧ (scan uMask xs).2 = true ∧
    seen &&& unionWith uMask xs = 0 ∧
    (seen ||| unionWith uMask xs) &&& (allowed ||| unionWith aMask xs) = seen ||| unionWith uMask xs := by
  induction xs generalizing seen allowed with
  | nil => simpa [maskLoop, scan, unionWith] using h
  | cons p ps ih =>
    simp only [maskLoop, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hi,sep⟩,tail⟩ := h
    obtain ⟨valid,apart,hExt,cover⟩ := ih _ _ tail
    rw [Nat.and_or_distrib_right] at hExt
    obtain ⟨noSeen,noHead⟩ := Nat.or_eq_zero_iff.mp hExt
    refine ⟨?_,?_,?_,?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with eq | mem
      · simpa only [eq] using hi
      · exact valid q mem
    · change ((scan uMask ps).2 && decide (uMask p &&& (scan uMask ps).1 = 0)) = true
      rw [apart, scan_union]
      simp [noHead]
    · change seen &&& (uMask p ||| unionWith uMask ps) = 0
      rw [Nat.and_or_distrib_left,sep,noSeen,Nat.zero_or]
    · simpa only [unionWith,Nat.or_assoc] using cover

def streamOK (base table : Array Nat) (diag : Nat) (s cs : List Nat) : Bool :=
  maskLoop (fun p => (base[p.1]?.getD 0) <<< (11*p.2.val))
    (fun p => table[p.1]?.getD 0) (rawRows s cs) 0 diag

theorem streamOK_implies (base table : Array Nat) (diag : Nat) (s cs : List Nat)
    (h : streamOK base table diag s cs = true) : cachedOK base table diag s cs = true := by
  let f := fun p : R => (base[p.1]?.getD 0) <<< (11*p.2.val)
  let e := fun p : R => table[p.1]?.getD 0
  obtain ⟨valid,apart,_,cover⟩ := maskLoop_sound f e (rawRows s cs) 0 diag h
  simp only [cachedOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,and_assoc]
  exact ⟨valid,apart,by simpa only [scan_union,Nat.zero_or,f,e] using cover⟩

theorem streamOK_sound (base table : Array Nat) (diag : Nat) (s labels cs : List Nat)
    (hu : useTableOK base = true) (he : edgeTableOK labels table = true)
    (hd : diag = selfMask labels) (ho : orderOK labels = true)
    (hc : streamOK base table diag s cs = true) : hasPalette (decodeState s) :=
  cachedOK_sound _ _ _ _ _ _ hu he hd ho (streamOK_implies _ _ _ _ _ hc)

end EFL11.MaskPalette
end

/- E19Limb -/
section
namespace E19Limb

/-- Check one palette row in low-radix order, carrying occupied and available vertex-color bits. -/
def loop (base edges : Nat) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, used, allowed => decide (used &&& allowed = used)
  | d+1, sw, cw, used, allowed =>
    let i := sw % 165
    let color := cw % 11
    let footprint := ((base >>> (11*i)) &&& 2047) <<< (11*color)
    decide (used &&& footprint = 0) &&
      loop base edges d (sw/165) (cw/11) (used ||| footprint) (allowed ||| ((edges >>> (121*i)) &&& 0x1ffffffffffffffffffffffffffffff))

def word (base : Nat) (edges : Nat → Nat) (diag : Nat → Nat)
    (validIds d w : Nat) : Bool :=
  let high := w / 165^d
  let p := high / 11^d
  validIds.testBit p && loop base (edges p) d w high 0 (diag p)

end E19Limb
end

/- E19Expand -/
section
namespace E19Limb
def expand (width x : Nat) : Array Nat :=
  Array.ofFn fun i : Fin 165 => (x >>> (width*i.val)) &&& (2^width-1)
theorem expand_get (width x i : Nat) (hi : i < 165) :
    ((expand width x)[i]?).getD 0 = (x >>> (width*i)) &&& (2^width-1) := by
  simp [expand,hi]
end E19Limb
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

/- E19LimbBridge -/
section
namespace EFL11.MaskPalette
open EFL11.Cyclic EFL11.PaletteCheck EFL11.MaskCore

theorem limb_loop_eq (base edge d sw cw used allowed : Nat) :
    E19Limb.loop base edge d sw cw used allowed =
    maskLoop (fun p => (((E19Limb.expand 11 base)[p.1]?).getD 0) <<< (11*p.2.val))
      (fun p => ((E19Limb.expand 121 edge)[p.1]?).getD 0)
      (rawRows (E19Data.digits d 165 sw) (E19Data.digits d 11 cw)) used allowed := by
  induction d generalizing sw cw used allowed with
  | zero => rfl
  | succ d ih =>
    have hi : sw % 165 < 165 := Nat.mod_lt _ (by decide)
    simp only [E19Limb.loop, E19Data.digits, rawRows, List.headD_cons, List.tail_cons,
      maskLoop,pointOf,Nat.mod_mod,hi,true_and,E19Limb.expand_get _ _ _ hi,ih] <;> rfl

def limbUseOK (base : Nat) : Bool :=
  (List.range 165).all fun i => (List.range 11).all fun c =>
    decide ((((base >>> (11*i)) &&& 2047) <<< (11*c)) = useMask (i,pointOf c))

def limbEdgeOK (labels : List Nat) (edge : Nat) : Bool :=
  (List.range 165).all fun i =>
    decide (((edge >>> (121*i)) &&& 0x1ffffffffffffffffffffffffffffff) = edgeMask labels (i,0))

theorem limbUse_sound (base : Nat) (h : limbUseOK base = true) :
    useTableOK (E19Limb.expand 11 base) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have eqn := E19Limb.expand_get 11 base i (List.mem_range.mp hi)
  have maskEq : (2:Nat)^11 - 1 = 2047 := by decide +kernel
  simpa only [eqn,maskEq] using (List.all_eq_true.mp h i hi)

theorem limbEdge_sound (labels : List Nat) (edge : Nat) (h : limbEdgeOK labels edge = true) :
    edgeTableOK labels (E19Limb.expand 121 edge) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have eqn := E19Limb.expand_get 121 edge i (List.mem_range.mp hi)
  have maskEq : (2:Nat)^121 - 1 = 2658455991569831745807614120560689151 := by decide +kernel
  simpa only [eqn,maskEq] using (List.all_eq_true.mp h i hi)

theorem limb_palette (base edge diag d sw cw : Nat) (labels : List Nat)
    (hu : limbUseOK base = true) (he : limbEdgeOK labels edge = true)
    (hd : diag = selfMask labels) (ho : orderOK labels = true)
    (h : E19Limb.loop base edge d sw cw 0 diag = true) :
    hasPalette (decodeState (E19Data.digits d 165 sw)) := by
  apply streamOK_sound (E19Limb.expand 11 base) (E19Limb.expand 121 edge) diag _ labels
    (E19Data.digits d 11 cw) (limbUse_sound _ hu) (limbEdge_sound _ _ he) hd ho
  exact (limb_loop_eq base edge d sw cw 0 diag).symm.trans h

end EFL11.MaskPalette
end

/- M2PaletteCompact -/
section
-- M2Layer00.lean
namespace E19MatchTwo
def states00 : Array E19Enum.State := #[
  []]
theorem states00_size : states00.size = 1 := by decide +kernel
end E19MatchTwo

-- M2Layer01.lean
namespace E19MatchTwo
def states01 : Array E19Enum.State := #[
  [164]]
theorem states01_size : states01.size = 1 := by decide +kernel
end E19MatchTwo

-- M2Layer02.lean
namespace E19MatchTwo
def states02 : Array E19Enum.State := #[
  [145,164],
  [156,164]]
theorem states02_size : states02.size = 2 := by decide +kernel
end E19MatchTwo

-- M2Layer03.lean
namespace E19MatchTwo
def states03 : Array E19Enum.State := #[
  [109,156,164],
  [132,159,161],
  [133,157,164],
  [145,159,161]]
theorem states03_size : states03.size = 4 := by decide +kernel
end E19MatchTwo

-- M2Layer04.lean
namespace E19MatchTwo
def states04 : Array E19Enum.State := #[
  [45,132,159,161],
  [49,125,132,159],
  [81,145,159,161],
  [84,132,156,164],
  [84,141,150,155],
  [85,133,160,161],
  [110,149,158,163],
  [113,149,156,164],
  [115,131,159,161],
  [132,145,159,161],
  [134,146,156,162],
  [145,153,158,163]]
theorem states04_size : states04.size = 12 := by decide +kernel
end E19MatchTwo

-- M2Layer05.lean
namespace E19MatchTwo
def states05 : Array E19Enum.State := #[
  [2,93,115,150,155],
  [4,102,122,136,145],
  [5,85,143,152,155],
  [5,86,144,149,158],
  [5,104,112,153,155],
  [45,132,145,159,161],
  [47,116,136,160,161],
  [48,113,150,155,164],
  [48,124,137,150,164],
  [50,113,149,158,163],
  [50,128,130,150,155],
  [50,128,135,146,161],
  [51,120,140,152,159],
  [60,95,121,138,161],
  [81,145,153,158,163],
  [82,137,152,155,163],
  [82,138,149,156,164],
  [85,132,145,159,161],
  [85,137,152,155,163],
  [87,135,153,158,163],
  [88,124,138,150,158],
  [94,118,140,155,164],
  [95,118,137,159,161],
  [99,125,142,149,159],
  [113,134,146,156,162],
  [113,135,146,154,161],
  [113,145,153,158,163],
  [117,142,150,155,160],
  [119,137,150,155,164],
  [134,136,152,156,162],
  [142,146,150,160,162]]
theorem states05_size : states05.size = 31 := by decide +kernel
end E19MatchTwo

-- M2Layer06.lean
namespace E19MatchTwo
def states06 : Array E19Enum.State := #[
  [1,85,130,141,150,160],
  [2,88,122,152,155,163],
  [2,91,117,145,159,161],
  [3,97,121,142,156,162],
  [5,100,124,140,152,160],
  [5,105,111,130,150,155],
  [5,105,112,130,152,155],
  [6,86,132,150,155,160],
  [6,86,137,152,155,163],
  [6,96,118,137,155,163],
  [6,96,122,142,145,163],
  [6,107,113,130,150,155],
  [6,107,116,139,146,156],
  [7,88,122,136,149,163],
  [7,94,118,140,155,164],
  [7,99,123,142,154,162],
  [7,100,122,140,152,162],
  [7,108,115,140,149,158],
  [9,68,92,111,145,159],
  [17,56,95,140,146,157],
  [19,60,91,125,153,155],
  [24,61,97,125,155,164],
  [26,63,96,121,151,156],
  [30,68,103,125,142,160],
  [45,92,119,135,146,162],
  [45,142,146,150,160,162],
  [46,113,145,153,158,163],
  [46,118,138,149,156,164],
  [47,122,144,151,159,161],
  [50,94,116,128,135,142],
  [50,113,136,149,154,156],
  [50,113,146,150,160,162],
  [50,119,142,147,155,163],
  [50,122,143,154,157,161],
  [50,127,130,141,149,159],
  [51,113,134,145,159,161],
  [51,113,135,146,154,161],
  [51,119,137,149,157,164],
  [51,119,144,145,158,162],
  [52,94,113,121,139,151],
  [52,122,141,154,159,161],
  [53,97,116,136,160,161],
  [53,97,124,142,145,160],
  [53,101,119,140,152,155],
  [56,96,112,140,145,159],
  [57,96,111,143,145,158],
  [60,92,121,152,156,162],
  [60,92,122,152,155,163],
  [60,93,123,149,156,164],
  [60,100,127,137,150,162],
  [60,100,127,139,150,160],
  [61,95,114,152,159,163],
  [63,96,122,144,145,161],
  [63,96,122,144,150,155],
  [66,96,121,139,151,156],
  [66,97,126,144,159,161],
  [67,103,125,142,147,159],
  [68,97,122,142,155,163],
  [68,99,124,140,154,158],
  [69,102,125,144,146,162],
  [81,98,122,132,155,163],
  [81,119,137,150,155,164],
  [81,142,146,150,160,162],
  [84,127,131,136,153,157],
  [84,142,146,154,156,162],
  [85,118,136,144,149,156],
  [85,118,137,143,145,161],
  [85,119,135,142,146,162],
  [85,129,130,139,150,158],
  [85,134,137,152,155,163],
  [86,142,146,150,160,162],
  [87,110,131,152,159,163],
  [87,118,131,136,160,161],
  [88,122,141,154,159,161],
  [91,127,134,147,155,163],
  [92,119,135,152,159,163],
  [92,127,136,149,154,156],
  [92,129,134,145,158,162],
  [93,127,132,150,155,160],
  [94,116,132,135,159,161],
  [96,127,144,148,156,162],
  [97,121,143,151,160,161],
  [99,110,116,132,159,161],
  [111,142,146,154,156,162],
  [112,118,140,146,160,162],
  [114,117,142,150,155,160],
  [119,130,141,150,155,160],
  [124,131,144,152,156,159],
  [130,141,149,154,156,159]]
theorem states06_size : states06.size = 89 := by decide +kernel
end E19MatchTwo

-- M2Layer07.lean
namespace E19MatchTwo
def states07 : Array E19Enum.State := #[
  [0,58,85,130,141,149,159],
  [1,81,142,146,150,160,162],
  [2,90,127,146,154,156,162],
  [2,92,127,146,150,160,162],
  [4,99,111,117,143,151,158],
  [4,101,111,117,143,151,155],
  [5,63,96,105,121,125,130],
  [5,96,125,143,154,157,158],
  [5,103,109,121,137,152,163],
  [5,103,127,133,141,146,160],
  [5,104,127,143,146,151,160],
  [6,45,106,114,130,151,155],
  [6,85,113,134,147,155,163],
  [6,86,142,146,150,160,162],
  [6,91,129,133,148,156,162],
  [6,92,117,138,154,156,162],
  [6,92,127,134,147,155,163],
  [6,92,127,136,149,154,156],
  [6,92,128,134,147,155,163],
  [6,98,128,144,147,157,161],
  [6,106,124,131,136,153,157],
  [6,107,113,116,139,146,156],
  [6,107,120,130,140,149,158],
  [7,86,117,136,144,145,161],
  [7,91,113,146,150,160,162],
  [7,92,127,134,146,156,162],
  [7,92,127,136,149,154,156],
  [7,99,125,142,147,149,159],
  [7,103,125,131,136,147,164],
  [8,92,119,138,150,158,162],
  [8,93,129,133,145,158,162],
  [8,96,123,144,150,158,162],
  [8,96,128,144,147,157,161],
  [8,98,127,143,147,155,163],
  [9,49,127,131,136,153,157],
  [9,50,127,130,141,149,159],
  [9,63,99,122,133,153,161],
  [9,64,99,122,132,154,161],
  [9,78,93,117,137,150,155],
  [12,63,84,122,131,153,155],
  [13,62,83,125,132,151,155],
  [13,63,85,125,130,153,155],
  [13,75,106,109,123,141,146],
  [14,64,82,128,135,147,161],
  [14,78,88,110,129,149,156],
  [15,57,94,113,143,149,156],
  [15,64,82,129,135,146,161],
  [16,58,88,124,138,150,158],
  [17,57,106,134,147,155,163],
  [17,58,98,142,145,159,163],
  [17,67,103,121,137,152,163],
  [17,69,106,124,140,146,160],
  [17,69,108,120,138,153,161],
  [20,64,103,128,130,150,158],
  [20,68,103,112,140,145,159],
  [20,68,106,113,141,147,155],
  [20,75,106,109,136,147,163],
  [20,75,106,118,137,141,146],
  [20,76,106,128,131,136,147],
  [21,58,92,136,149,154,156],
  [21,64,97,111,146,160,161],
  [21,64,101,125,132,154,155],
  [21,64,106,125,130,154,155],
  [21,68,103,111,143,145,158],
  [21,69,106,122,140,143,145],
  [22,64,106,120,136,149,154],
  [22,64,108,115,141,149,159],
  [22,65,97,110,151,159,161],
  [24,63,106,129,148,156,162],
  [24,64,100,128,154,157,161],
  [24,65,102,129,150,158,162],
  [24,68,100,124,138,140,145],
  [24,73,93,129,151,159,161],
  [25,72,103,125,131,152,160],
  [25,72,104,127,141,147,149],
  [26,69,103,125,142,146,160],
  [27,64,96,129,148,156,162],
  [27,68,101,127,144,150,155],
  [27,68,101,129,138,150,162],
  [27,69,100,128,140,151,160],
  [27,69,106,128,138,151,156],
  [28,65,96,127,148,155,163],
  [28,65,98,129,145,158,162],
  [28,68,106,128,135,148,163],
  [28,68,107,129,136,151,156],
  [28,70,102,129,131,158,162],
  [28,75,104,127,135,146,154],
  [31,72,104,126,142,153,160],
  [31,75,106,128,144,147,157],
  [32,70,102,127,144,156,162],
  [32,73,98,128,144,157,161],
  [32,74,105,128,144,147,161],
  [32,74,106,128,144,151,156],
  [33,71,101,125,142,149,159],
  [45,65,95,118,137,159,161],
  [45,88,122,141,154,159,161],
  [45,116,136,144,152,156,162],
  [45,130,141,149,154,156,159],
  [46,123,139,145,153,158,163],
  [48,104,112,123,131,153,155],
  [48,111,142,146,150,160,162],
  [48,120,132,144,150,158,162],
  [49,86,128,131,136,152,156],
  [49,91,118,126,137,146,161],
  [49,92,118,128,135,146,161],
  [49,107,109,122,140,152,155],
  [49,107,113,116,136,152,156],
  [49,127,132,141,154,156,159],
  [50,82,114,137,152,155,163],
  [50,84,127,131,136,153,157],
  [50,87,113,136,149,154,156],
  [50,113,119,136,150,160,162],
  [51,81,119,142,145,159,163],
  [51,84,114,130,152,159,163],
  [51,84,127,131,136,153,157],
  [51,85,129,130,139,150,158],
  [51,91,117,129,137,150,155],
  [51,93,116,121,133,160,161],
  [51,102,109,125,141,153,158],
  [51,107,109,120,138,152,163],
  [51,112,118,140,146,160,162],
  [51,113,139,145,153,158,163],
  [51,120,142,146,150,160,162],
  [52,58,96,121,139,144,145],
  [52,100,109,122,140,152,162],
  [52,100,109,124,140,152,160],
  [52,128,133,136,151,160,161],
  [53,84,142,146,154,156,162],
  [53,86,142,146,150,160,162],
  [53,96,122,144,151,159,161],
  [53,99,125,142,147,149,159],
  [53,106,119,136,150,160,162],
  [53,106,119,143,147,155,163],
  [54,103,122,131,136,153,157],
  [55,103,127,131,136,147,163],
  [55,106,126,132,137,150,155],
  [56,103,127,131,136,153,157],
  [56,103,127,133,141,146,160],
  [57,91,118,144,148,156,162],
  [57,92,115,141,153,160,161],
  [57,92,119,136,150,160,162],
  [57,92,119,138,149,158,163],
  [57,106,109,138,154,156,162],
  [57,106,113,134,147,155,163],
  [57,106,114,130,150,160,162],
  [57,106,114,133,148,155,163],
  [57,106,114,133,148,156,162],
  [57,106,118,136,144,149,156],
  [57,106,125,130,141,153,160],
  [57,106,129,130,140,151,159],
  [57,108,109,137,153,157,161],
  [57,108,113,132,148,156,162],
  [57,108,114,133,146,156,162],
  [57,108,125,132,137,148,162],
  [58,93,126,130,153,160,161],
  [58,103,116,136,144,152,156],
  [58,104,124,131,136,147,164],
  [59,93,115,140,152,160,162],
  [59,106,113,136,149,154,156],
  [59,108,109,137,151,159,161],
  [59,108,125,130,142,151,159],
  [62,96,125,143,154,157,158],
  [62,103,127,134,147,159,163],
  [62,103,127,144,147,151,159],
  [62,104,128,132,154,157,158],
  [62,104,128,142,146,151,160],
  [62,106,128,133,151,155,160],
  [63,93,129,147,151,159,161],
  [63,95,125,138,154,158,162],
  [63,98,128,144,147,157,161],
  [63,98,129,141,147,159,161],
  [63,107,129,134,147,157,161],
  [65,98,128,137,152,155,163],
  [65,106,128,133,148,155,163],
  [65,107,129,132,147,157,161],
  [66,81,96,121,139,151,156],
  [66,81,99,121,139,151,152],
  [66,83,90,112,151,152,155],
  [67,96,122,133,136,157,161],
  [70,103,126,144,152,156,159],
  [71,100,112,118,137,149,163],
  [71,100,112,123,131,153,161],
  [71,101,111,117,142,150,159],
  [71,101,127,133,136,149,163],
  [75,81,96,118,135,158,163],
  [75,81,96,122,142,145,163],
  [75,81,98,120,140,152,159],
  [75,84,91,118,137,146,163],
  [75,87,88,120,140,152,159],
  [75,105,127,131,137,154,159],
  [78,81,98,128,137,150,155],
  [81,96,122,144,151,159,161],
  [81,96,127,144,148,156,162],
  [82,135,143,146,151,160,161],
  [83,105,112,137,150,153,155],
  [83,105,128,132,137,150,155],
  [83,111,142,146,150,160,162],
  [84,107,129,131,136,152,156],
  [84,112,144,147,151,159,161],
  [84,127,132,141,154,156,159],
  [84,128,133,136,151,160,161],
  [85,92,119,136,150,160,162],
  [85,119,130,141,150,155,160],
  [85,130,139,151,152,156,159],
  [87,92,127,136,149,154,156],
  [87,117,137,141,154,159,161],
  [88,116,121,137,139,153,157],
  [89,126,142,149,154,156,159],
  [92,122,139,145,152,159,163],
  [94,112,122,140,151,152,155],
  [95,117,122,133,135,159,161],
  [99,108,110,116,132,159,161],
  [99,112,129,137,146,150,162],
  [99,114,121,142,147,149,163],
  [101,113,121,139,145,152,163],
  [103,111,118,144,153,157,158],
  [103,111,127,144,147,151,159],
  [103,113,116,138,153,158,163],
  [106,112,118,140,146,160,162],
  [107,113,119,141,146,160,161],
  [115,127,131,137,153,155,163],
  [118,123,135,143,146,151,161],
  [118,135,143,146,151,160,161],
  [130,141,142,149,154,156,159]]
theorem states07_size : states07.size = 224 := by decide +kernel
end E19MatchTwo

-- M2Layer08.lean
namespace E19MatchTwo
def states08 : Array E19Enum.State := #[
  [0,22,56,104,131,136,153,157],
  [0,22,76,85,131,136,153,157],
  [0,53,84,142,146,154,156,162],
  [0,53,86,142,146,150,160,162],
  [0,57,98,120,130,141,150,160],
  [1,82,135,143,146,151,160,161],
  [1,85,130,139,151,152,156,159],
  [3,48,97,111,128,136,149,157],
  [3,82,123,135,143,149,158,163],
  [3,94,116,127,136,140,160,162],
  [3,95,123,136,144,152,156,162],
  [3,97,122,135,142,149,159,163],
  [4,50,101,111,117,143,151,155],
  [4,51,99,111,117,143,151,158],
  [4,57,92,105,122,139,146,150],
  [4,77,86,91,121,140,145,152],
  [4,99,112,125,144,148,152,162],
  [5,45,106,124,131,136,153,157],
  [5,50,99,113,126,132,154,158],
  [5,53,98,100,124,140,152,160],
  [5,57,84,106,131,136,153,157],
  [5,58,92,107,116,136,152,156],
  [5,78,84,91,121,131,153,157],
  [5,104,109,123,135,143,146,151],
  [5,105,109,120,137,139,146,150],
  [5,105,112,119,144,152,156,159],
  [6,45,92,121,134,150,160,162],
  [6,45,106,120,130,141,149,159],
  [6,45,106,124,131,136,153,157],
  [6,48,106,111,123,132,151,155],
  [6,58,91,108,117,137,150,155],
  [6,70,81,101,125,144,146,162],
  [6,91,110,116,141,148,152,155],
  [6,92,127,135,146,150,160,162],
  [7,45,91,113,146,150,160,162],
  [7,49,108,109,121,139,152,156],
  [7,49,108,112,116,137,152,155],
  [7,53,98,100,122,140,152,162],
  [7,86,110,139,145,152,159,163],
  [7,92,122,139,145,152,159,163],
  [7,94,118,135,142,149,159,163],
  [7,97,111,117,136,145,160,161],
  [7,101,113,121,139,145,152,163],
  [7,105,129,134,139,152,156,159],
  [7,106,112,118,140,146,160,162],
  [7,108,112,119,138,150,158,162],
  [8,87,124,131,142,154,156,159],
  [8,99,128,136,144,147,151,161],
  [8,105,112,119,140,152,155,160],
  [8,105,112,125,144,148,149,158],
  [9,48,111,142,146,150,160,162],
  [9,48,122,131,143,152,155,163],
  [9,51,122,131,143,152,155,163],
  [9,79,92,114,146,151,160,161],
  [10,60,103,116,121,137,153,157],
  [11,66,106,112,122,140,151,155],
  [11,71,100,119,125,137,139,152],
  [11,75,102,116,127,136,140,147],
  [12,71,103,111,117,143,151,158],
  [13,56,91,129,133,153,157,158],
  [13,57,92,119,135,152,159,163],
  [13,75,81,118,144,153,157,158],
  [13,75,85,113,134,147,157,164],
  [13,75,86,114,132,154,156,159],
  [13,75,86,114,142,145,153,160],
  [13,75,91,119,122,144,150,159],
  [13,75,92,117,122,141,154,159],
  [13,75,106,114,116,137,154,159],
  [13,75,107,109,122,142,154,157],
  [13,76,101,112,118,144,153,155],
  [13,78,81,117,141,154,156,159],
  [13,78,81,126,143,146,150,160],
  [13,78,85,111,144,147,151,159],
  [13,78,87,111,132,147,159,163],
  [13,78,87,111,143,146,150,160],
  [13,78,91,116,122,141,154,159],
  [13,78,93,118,121,139,151,160],
  [13,78,100,113,126,132,154,156],
  [14,59,93,118,136,151,160,161],
  [14,59,101,109,141,154,159,161],
  [14,66,84,127,131,136,153,157],
  [14,75,84,127,131,136,153,157],
  [14,76,86,128,131,137,152,155],
  [14,78,84,129,132,137,150,155],
  [14,78,87,113,136,149,154,156],
  [14,78,108,111,117,137,150,155],
  [14,79,86,114,133,148,155,163],
  [14,79,93,118,124,137,148,163],
  [14,79,105,109,122,138,154,161],
  [14,80,81,119,143,147,157,161],
  [14,80,87,112,134,147,157,161],
  [14,80,93,112,118,148,156,162],
  [15,66,84,127,131,136,153,157],
  [15,71,81,125,142,147,149,159],
  [15,71,85,129,130,139,150,158],
  [15,73,81,121,139,145,152,163],
  [15,73,85,120,133,136,149,163],
  [15,73,99,109,121,139,152,163],
  [15,75,84,127,131,136,153,157],
  [15,76,85,129,131,137,152,155],
  [15,76,99,112,126,133,153,158],
  [15,78,87,113,136,149,154,156],
  [15,78,91,117,129,137,150,155],
  [15,80,102,109,125,141,153,158],
  [16,59,92,117,136,151,160,161],
  [16,71,85,129,130,139,150,158],
  [16,78,81,123,143,147,149,163],
  [16,78,86,114,132,148,155,163],
  [16,79,81,118,141,146,160,161],
  [16,79,81,118,144,146,157,161],
  [16,79,85,113,134,147,157,161],
  [16,79,92,117,122,138,151,161],
  [16,79,92,117,122,141,148,161],
  [16,79,97,113,121,139,148,163],
  [16,79,100,109,125,142,154,157],
  [16,79,103,109,122,138,152,163],
  [17,58,99,142,146,150,160,162],
  [17,58,101,139,145,152,159,163],
  [18,55,95,136,140,152,160,162],
  [19,58,92,139,145,152,159,163],
  [19,58,101,131,143,152,155,163],
  [19,71,103,113,143,151,152,160],
  [19,71,103,129,137,143,151,152],
  [19,71,106,126,136,144,150,153],
  [19,71,106,128,138,140,149,154],
  [19,72,104,128,131,142,154,157],
  [19,73,103,111,143,148,152,163],
  [19,73,103,127,131,138,153,163],
  [19,75,104,112,138,147,151,164],
  [19,75,104,114,136,151,152,160],
  [20,59,107,132,140,154,157,158],
  [20,59,107,134,140,152,155,160],
  [20,61,100,118,143,151,160,161],
  [20,65,105,127,132,154,156,159],
  [20,65,107,118,136,151,160,161],
  [20,65,107,119,142,150,155,160],
  [20,66,103,127,131,136,153,157],
  [20,75,105,129,133,138,153,158],
  [20,75,108,114,133,153,157,158],
  [20,75,108,128,133,138,151,158],
  [20,77,107,112,144,148,150,158],
  [20,77,107,113,134,152,155,160],
  [20,77,107,123,132,140,154,158],
  [20,77,107,127,132,138,154,156],
  [20,77,107,129,132,138,150,158],
  [20,78,105,114,132,154,156,159],
  [20,78,107,123,132,141,154,156],
  [20,79,108,112,141,148,150,158],
  [20,79,108,114,139,148,150,158],
  [21,62,105,119,144,152,156,159],
  [21,64,108,123,134,150,158,162],
  [21,72,104,129,135,142,147,149],
  [21,73,106,120,133,136,149,163],
  [21,75,106,125,133,141,146,160],
  [21,78,108,114,133,148,156,162],
  [22,64,108,119,143,146,157,161],
  [22,65,108,117,137,151,159,161],
  [22,73,104,121,139,144,145,152],
  [22,73,106,120,133,136,149,163],
  [22,78,107,123,132,141,154,156],
  [22,78,108,114,132,148,156,162],
  [22,79,108,112,134,147,157,161],
  [22,79,108,123,132,137,151,161],
  [22,79,108,126,132,137,148,161],
  [23,64,106,117,138,154,156,162],
  [23,65,103,116,142,154,156,159],
  [23,65,105,117,140,147,155,164],
  [23,65,105,117,142,150,155,160],
  [23,65,105,124,142,146,150,160],
  [23,65,107,118,136,151,160,161],
  [23,75,105,109,142,154,156,159],
  [23,75,105,112,144,148,150,158],
  [23,75,105,113,134,152,156,159],
  [23,75,105,118,135,142,153,160],
  [23,75,105,125,132,138,154,158],
  [23,75,108,111,134,152,156,159],
  [23,75,108,111,143,148,150,158],
  [23,75,108,118,135,142,151,159],
  [23,75,108,127,131,138,153,156],
  [23,77,107,111,133,146,160,161],
  [23,77,107,111,142,146,150,160],
  [23,77,107,113,131,152,155,160],
  [23,77,107,125,131,136,152,160],
  [23,77,107,125,133,138,149,158],
  [23,77,107,127,133,135,149,160],
  [23,79,108,112,134,147,157,161],
  [24,45,68,100,124,138,140,145],
  [24,64,103,116,121,138,152,156],
  [25,74,105,128,140,149,154,158],
  [25,75,102,126,144,150,153,158],
  [26,44,45,63,96,121,151,156],
  [27,68,100,109,120,137,150,162],
  [28,75,105,129,134,152,156,159],
  [28,76,105,128,134,152,155,160],
  [28,76,105,129,143,148,149,158],
  [28,76,107,129,134,149,157,158],
  [28,76,107,129,141,148,149,158],
  [29,69,104,129,139,153,157,158],
  [29,71,102,128,140,149,154,158],
  [29,71,102,128,142,147,149,163],
  [29,71,107,129,136,147,151,161],
  [30,47,74,84,128,131,136,161],
  [30,67,83,104,127,137,139,153],
  [30,67,84,91,118,137,159,161],
  [30,67,86,91,117,137,157,161],
  [30,68,99,125,134,142,160,162],
  [30,69,104,113,120,136,149,164],
  [30,69,106,112,122,140,151,155],
  [30,69,106,113,121,139,151,156],
  [30,69,106,121,125,137,139,151],
  [30,73,104,113,121,139,151,152],
  [30,75,97,116,127,136,140,160],
  [30,78,82,100,125,137,139,151],
  [31,69,101,117,125,135,142,159],
  [31,73,83,104,127,130,139,153],
  [32,72,104,127,137,139,145,154],
  [33,73,104,109,120,136,149,164],
  [35,45,64,104,127,130,149,159],
  [35,49,57,86,130,140,152,159],
  [35,72,101,111,119,143,152,163],
  [35,72,104,110,128,144,151,152],
  [35,72,104,112,123,144,151,152],
  [35,72,104,112,126,144,147,153],
  [35,72,105,129,138,142,150,153],
  [35,72,106,112,118,137,149,163],
  [35,72,106,112,118,140,149,160],
  [35,73,85,92,118,136,149,163],
  [35,74,105,128,132,137,154,161],
  [35,74,107,129,136,140,151,152],
  [36,48,56,91,118,137,149,163],
  [36,48,62,85,123,132,151,161],
  [36,48,62,91,117,123,151,161],
  [36,73,105,111,127,143,148,150],
  [37,75,84,102,128,130,140,152],
  [37,75,84,107,110,140,148,152],
  [39,49,79,86,116,136,144,147],
  [39,52,58,106,116,135,144,146],
  [39,76,81,96,119,144,157,158],
  [39,76,85,93,116,137,154,159],
  [39,76,85,93,123,131,154,158],
  [39,76,86,105,117,136,144,147],
  [39,76,107,114,117,137,154,157],
  [39,77,107,113,116,138,154,158],
  [39,77,108,112,118,134,156,159],
  [39,77,108,112,119,138,150,158],
  [39,77,108,113,116,138,153,158],
  [39,77,108,114,116,137,152,159],
  [39,78,84,91,118,137,146,163],
  [40,77,106,129,134,137,149,159],
  [40,78,85,105,118,137,143,145],
  [41,79,108,111,117,138,150,158],
  [42,45,60,93,121,154,156,162],
  [42,45,63,93,119,147,155,163],
  [42,79,81,97,119,138,155,163],
  [43,80,81,96,122,134,157,161],
  [44,45,60,101,114,151,159,161],
  [45,62,96,125,143,154,157,158],
  [45,62,96,128,137,154,157,161],
  [45,62,104,127,143,146,151,160],
  [45,62,105,128,133,146,160,161],
  [45,63,93,129,147,151,159,161],
  [45,65,99,121,140,147,149,164],
  [45,70,105,128,133,136,160,161],
  [45,72,93,128,133,151,160,161],
  [45,89,126,142,149,154,156,159],
  [45,92,122,139,145,152,159,163],
  [45,118,135,143,146,151,160,161],
  [45,130,141,142,149,154,156,159],
  [46,70,101,109,120,136,149,163],
  [46,97,120,128,136,141,148,149],
  [46,102,118,124,135,143,146,151],
  [46,118,135,143,146,151,160,161],
  [47,74,99,116,127,136,140,153],
  [47,83,116,136,140,152,160,162],
  [47,116,123,136,144,152,156,162],
  [48,77,85,122,139,144,146,150],
  [48,84,122,132,141,154,159,161],
  [48,84,127,136,144,150,153,157],
  [48,84,127,138,139,147,153,163],
  [48,85,111,144,147,151,159,161],
  [48,85,126,131,137,154,159,161],
  [48,103,120,129,137,143,151,152],
  [48,104,110,124,143,151,152,160],
  [48,106,111,123,143,147,149,163],
  [48,107,111,127,144,146,150,157],
  [48,108,111,117,137,151,159,161],
  [49,55,100,127,135,144,150,153],
  [49,57,86,131,138,153,158,163],
  [49,57,92,116,138,153,158,163],
  [49,57,92,123,131,153,158,163],
  [49,57,107,126,131,136,152,156],
  [49,74,107,110,125,142,147,149],
  [49,79,83,125,138,142,147,149],
  [49,79,86,116,136,144,147,161],
  [49,79,86,116,136,144,152,156],
  [49,87,112,144,150,153,157,158],
  [49,98,112,123,144,150,158,162],
  [49,106,115,124,131,136,153,157],
  [49,108,112,119,141,152,156,159],
  [50,56,90,127,144,147,151,159],
  [50,58,97,112,140,146,160,162],
  [50,59,98,113,141,146,160,161],
  [50,77,89,115,129,139,150,158],
  [50,98,120,127,130,141,149,159],
  [51,54,103,122,131,136,153,157],
  [51,56,103,127,131,136,153,157],
  [51,81,120,142,146,150,160,162],
  [51,83,113,139,145,152,159,163],
  [51,89,111,117,143,147,151,155],
  [51,98,112,123,144,150,158,162],
  [51,115,127,131,137,153,155,163],
  [51,118,135,143,146,151,160,161],
  [52,55,106,126,132,137,150,155],
  [52,72,106,110,116,140,147,162],
  [52,84,123,132,140,154,158,162],
  [52,84,128,134,140,152,155,160],
  [52,90,117,125,143,154,157,158],
  [52,90,118,121,143,151,160,161],
  [52,95,112,123,140,154,158,162],
  [52,99,109,125,142,147,149,159],
  [52,106,111,119,143,150,155,160],
  [53,102,118,124,135,143,146,151],
  [54,86,135,142,147,149,159,163],
  [54,94,126,139,144,152,156,159],
  [54,97,122,135,142,149,159,163],
  [54,99,121,133,141,153,160,161],
  [54,99,127,136,141,150,153,160],
  [55,105,128,138,140,149,154,158],
  [56,68,90,101,127,144,151,159],
  [57,106,113,135,146,150,160,162],
  [58,97,115,135,142,149,159,163],
  [58,105,114,142,149,154,156,159],
  [58,108,126,134,139,152,156,159],
  [59,71,88,103,122,140,152,159],
  [59,99,112,144,147,151,159,161],
  [59,102,111,142,146,154,156,162],
  [59,102,121,131,142,154,156,162],
  [59,102,124,135,144,150,153,158],
  [59,102,124,136,140,147,151,164],
  [60,84,96,122,138,142,150,155],
  [60,92,103,116,121,138,152,156],
  [60,95,106,121,125,138,139,147],
  [62,103,116,121,130,142,153,157],
  [64,101,111,117,136,145,154,161],
  [65,90,107,116,121,132,147,157],
  [66,76,85,102,111,143,149,158],
  [66,84,107,118,131,136,160,161],
  [66,84,107,129,131,136,152,156],
  [66,95,112,122,144,153,157,161],
  [66,95,117,129,137,143,157,161],
  [66,95,121,125,138,142,154,162],
  [66,96,105,121,125,137,139,154],
  [66,98,103,111,121,137,152,163],
  [66,98,126,139,144,152,156,159],
  [66,103,116,127,134,137,159,163],
  [66,103,118,120,134,142,159,163],
  [68,80,82,89,111,145,159,161],
  [68,106,118,124,136,140,145,160],
  [69,83,95,125,138,142,153,155],
  [69,86,95,121,132,135,160,161],
  [69,94,103,116,127,136,140,160],
  [69,95,100,117,125,135,142,160],
  [69,95,102,110,125,142,153,155],
  [71,81,101,127,143,148,149,163],
  [71,83,91,125,144,151,152,159],
  [71,83,91,127,144,148,150,162],
  [71,83,91,128,140,151,152,160],
  [71,83,103,129,137,143,151,152],
  [71,83,104,127,132,138,154,162],
  [71,83,104,127,132,141,154,159],
  [71,83,105,127,132,140,154,159],
  [71,83,106,128,137,141,149,154],
  [71,85,89,118,141,153,160,161],
  [71,85,92,122,143,148,149,163],
  [71,85,92,123,143,147,151,161],
  [71,85,101,129,136,141,150,153],
  [71,85,101,129,138,139,151,152],
  [71,86,91,121,141,148,150,164],
  [71,102,112,126,144,147,153,161],
  [71,102,114,124,142,147,153,163],
  [71,102,121,129,140,143,151,152],
  [71,106,112,129,137,146,150,162],
  [71,107,112,123,144,147,151,161],
  [71,107,114,122,142,148,149,163],
  [71,107,121,129,138,140,151,152],
  [72,85,92,122,139,145,152,163],
  [72,85,92,125,139,145,152,160],
  [73,84,107,113,135,146,154,161],
  [73,84,107,127,133,135,146,163],
  [73,84,107,129,130,140,152,155],
  [73,84,107,129,133,135,146,161],
  [73,84,107,129,135,142,146,150],
  [73,87,103,125,133,135,146,164],
  [74,105,110,124,144,150,153,158],
  [74,105,110,127,143,149,154,156],
  [74,105,112,122,144,145,153,161],
  [74,105,114,121,142,149,154,156],
  [75,81,98,126,144,152,156,159],
  [75,86,93,123,131,153,158,163],
  [75,86,102,126,131,143,154,158],
  [75,87,90,118,144,153,157,158],
  [76,108,114,118,139,153,157,158],
  [76,108,114,124,142,147,151,159],
  [77,81,98,127,143,150,155,160],
  [77,84,91,128,144,148,150,158],
  [77,85,90,119,144,152,156,159],
  [77,85,93,119,140,152,155,160],
  [77,85,93,129,139,148,150,158],
  [77,85,93,129,142,148,149,156],
  [77,85,97,114,135,153,160,161],
  [77,85,102,125,131,143,154,158],
  [77,87,90,117,142,154,156,159],
  [77,90,102,117,125,143,154,158],
  [77,91,102,116,127,144,153,156],
  [78,85,93,129,133,148,156,162],
  [78,85,105,129,132,137,150,155],
  [80,85,92,123,134,150,158,162],
  [81,97,123,135,143,146,151,161],
  [81,98,115,125,132,141,155,160],
  [81,118,135,143,146,151,160,161],
  [82,99,121,133,141,153,160,161],
  [82,99,127,136,141,150,153,160],
  [83,93,128,140,149,154,157,158],
  [83,105,128,138,140,149,154,158],
  [85,108,122,135,142,146,150,162],
  [85,115,126,131,138,142,153,155],
  [85,130,141,142,149,154,156,159],
  [86,94,116,136,144,152,156,162],
  [86,119,135,142,146,150,160,162],
  [88,110,126,142,149,154,156,159],
  [93,94,121,125,137,139,151,152],
  [93,117,120,131,137,154,159,161],
  [94,104,116,127,133,136,160,162],
  [95,100,115,127,134,140,160,162],
  [95,108,117,122,133,136,157,161],
  [98,104,113,120,136,147,149,164],
  [98,116,123,136,144,152,156,162],
  [106,117,125,133,136,145,160,162],
  [110,116,128,132,140,154,157,158]]
theorem states08_size : states08.size = 439 := by decide +kernel
end E19MatchTwo

-- M2Layer09.lean
namespace E19MatchTwo
def states09 : Array E19Enum.State := #[
  [0,18,55,99,132,140,154,158,162],
  [0,19,58,92,139,145,152,159,163],
  [0,25,64,101,116,128,152,155,163],
  [0,26,76,105,117,123,143,154,158],
  [0,54,86,135,142,147,149,159,163],
  [0,58,63,94,105,116,123,134,135],
  [1,10,51,120,142,146,150,160,162],
  [1,64,94,105,112,119,135,149,159],
  [1,81,118,135,143,146,151,160,161],
  [1,85,130,141,142,149,154,156,159],
  [2,47,89,120,127,133,149,159,163],
  [2,92,119,122,139,145,152,159,163],
  [3,38,49,97,122,128,131,136,161],
  [3,45,95,123,136,144,152,156,162],
  [3,45,97,122,135,142,149,159,163],
  [3,48,96,111,127,144,148,156,162],
  [3,48,98,116,127,136,140,160,162],
  [3,51,82,120,136,140,152,160,162],
  [3,51,82,122,135,142,149,159,163],
  [3,51,94,118,124,135,142,159,163],
  [4,13,76,101,111,117,143,151,155],
  [4,40,50,101,111,117,143,151,155],
  [4,49,102,121,129,140,143,151,152],
  [4,57,90,98,123,144,150,158,162],
  [4,65,84,106,128,137,148,149,163],
  [5,12,55,103,129,137,143,151,152],
  [5,12,73,106,112,126,144,145,153],
  [5,50,104,109,121,138,139,145,153],
  [5,64,85,98,129,141,152,156,159],
  [5,78,90,100,112,116,130,153,157],
  [5,103,109,123,125,135,144,147,151],
  [6,13,64,87,116,143,154,157,158],
  [6,26,52,86,119,143,150,155,160],
  [6,45,92,127,135,146,150,160,162],
  [6,46,106,115,124,132,135,151,159],
  [6,46,106,115,126,131,138,153,155],
  [6,49,106,115,124,131,136,153,157],
  [6,51,85,113,135,146,150,160,162],
  [6,51,91,110,116,141,148,152,155],
  [6,85,113,130,141,149,154,156,159],
  [6,85,115,126,131,138,142,153,155],
  [6,92,127,130,141,149,154,156,159],
  [7,10,60,103,116,121,137,153,157],
  [7,12,71,103,111,117,143,151,158],
  [7,45,92,122,139,145,152,159,163],
  [7,45,94,122,131,142,153,155,163],
  [7,46,97,120,128,136,141,148,149],
  [7,47,86,115,135,142,149,159,163],
  [7,49,106,115,124,131,136,153,157],
  [7,52,92,119,124,143,150,157,158],
  [7,52,104,109,120,136,147,149,164],
  [7,62,85,98,126,144,152,156,159],
  [7,65,84,106,128,133,151,155,160],
  [7,92,119,122,131,143,146,157,161],
  [7,106,117,125,133,136,145,160,162],
  [7,108,115,126,134,142,149,156,159],
  [8,11,68,99,110,124,140,154,158],
  [8,48,87,124,135,142,150,153,160],
  [8,48,107,120,127,138,140,149,154],
  [8,56,89,106,129,143,146,151,156],
  [9,46,102,118,124,135,143,146,151],
  [9,46,118,135,143,146,151,160,161],
  [9,51,127,130,141,149,154,156,159],
  [10,60,83,126,142,149,154,156,159],
  [10,60,94,124,129,141,152,156,159],
  [10,60,97,120,127,137,149,159,163],
  [10,60,99,117,122,141,154,159,161],
  [10,64,106,115,125,132,151,155,160],
  [11,38,57,62,101,116,136,154,161],
  [11,68,106,118,120,136,140,160,162],
  [11,69,86,123,135,143,149,158,163],
  [11,70,99,118,128,136,141,160,161],
  [11,70,105,118,121,135,143,160,161],
  [11,70,108,110,124,141,152,156,159],
  [11,71,87,117,137,141,154,159,161],
  [11,74,87,116,136,144,152,156,162],
  [11,78,85,118,136,140,145,160,162],
  [12,71,103,111,117,130,143,151,158],
  [12,73,105,124,129,138,142,150,153],
  [12,76,87,122,139,144,151,152,159],
  [13,75,106,109,123,135,143,146,151],
  [14,57,98,115,126,131,138,142,155],
  [14,69,82,127,136,140,145,160,162],
  [14,69,86,117,136,140,145,160,162],
  [14,78,86,117,130,140,151,155,160],
  [14,78,87,113,141,149,154,156,159],
  [14,78,105,114,118,140,153,155,160],
  [14,80,97,114,124,140,153,157,158],
  [15,69,82,122,135,142,149,159,163],
  [15,73,102,120,128,139,144,151,152],
  [15,73,107,123,124,135,144,151,152],
  [15,74,84,129,136,141,147,153,161],
  [15,74,87,125,135,142,146,154,162],
  [15,74,87,125,137,143,151,152,155],
  [15,78,85,113,135,146,150,160,162],
  [15,80,83,126,138,142,150,153,155],
  [15,80,87,120,136,140,148,152,162],
  [15,80,98,110,124,141,152,156,159],
  [15,80,99,113,123,143,146,151,161],
  [15,80,99,114,121,142,148,150,162],
  [15,80,99,121,126,138,142,150,153],
  [15,80,105,110,127,143,148,150,155],
  [15,80,105,113,121,138,145,153,161],
  [15,80,105,121,125,135,143,148,152],
  [16,66,84,129,132,138,150,158,162],
  [16,70,83,124,131,144,152,156,159],
  [16,70,83,129,131,136,152,156,162],
  [16,70,94,120,128,139,144,150,158],
  [16,70,95,120,127,136,144,147,162],
  [16,70,96,110,125,141,147,155,164],
  [16,70,97,115,124,135,143,158,163],
  [16,70,100,116,129,135,143,147,161],
  [16,70,103,118,120,130,143,158,163],
  [16,74,84,128,137,141,146,154,161],
  [16,77,86,114,142,149,154,156,159],
  [16,80,86,126,134,139,152,156,159],
  [16,80,103,113,119,141,152,156,159],
  [17,56,95,100,127,130,139,153,157],
  [17,57,94,105,119,135,142,149,159],
  [17,58,60,95,100,124,137,153,157],
  [17,58,97,135,143,146,151,160,161],
  [17,58,99,106,119,136,140,147,149],
  [17,60,71,101,103,119,127,136,150],
  [21,63,96,111,118,137,145,159,161],
  [21,78,108,123,137,141,150,153,155],
  [22,60,92,123,139,145,153,158,163],
  [22,63,106,110,116,140,147,153,155],
  [22,64,99,106,110,116,139,146,154],
  [22,69,106,117,136,140,145,160,162],
  [22,69,108,123,135,143,146,151,161],
  [22,70,108,115,140,143,149,157,158],
  [22,70,108,126,130,142,149,156,159],
  [23,70,102,116,136,144,152,156,162],
  [23,74,108,125,137,143,151,152,155],
  [24,46,70,99,122,124,140,152,159],
  [24,52,71,101,111,117,142,150,159],
  [24,61,84,96,127,144,148,156,162],
  [24,61,91,95,122,126,154,159,161],
  [24,61,92,103,116,128,148,158,163],
  [24,62,68,89,104,122,124,148,164],
  [24,63,99,106,121,125,144,147,149],
  [24,64,89,97,120,127,149,159,163],
  [24,65,67,83,104,127,137,153,155],
  [24,65,102,116,128,137,152,155,163],
  [24,65,102,120,128,140,149,154,158],
  [24,65,102,120,128,142,147,149,163],
  [24,71,89,104,112,119,152,160,162],
  [24,72,99,106,112,118,140,149,160],
  [24,73,90,96,113,120,154,159,161],
  [24,73,99,108,111,117,142,150,159],
  [25,40,47,57,107,119,139,145,158],
  [25,66,75,95,100,117,120,141,142],
  [26,37,49,57,107,126,136,145,152],
  [26,46,66,103,116,121,142,153,157],
  [26,66,91,104,117,123,137,154,162],
  [26,75,106,117,122,133,136,145,163],
  [27,50,61,94,116,128,141,152,155],
  [27,61,79,85,94,116,141,152,155],
  [27,78,90,94,117,122,144,150,155],
  [28,62,68,89,104,115,127,154,155],
  [29,60,74,94,103,116,121,140,164],
  [29,70,102,111,117,137,150,155,164],
  [29,70,102,112,125,131,147,155,164],
  [30,47,56,103,127,134,137,159,163],
  [30,47,71,103,118,128,141,142,160],
  [30,47,72,104,118,126,138,139,164],
  [30,47,74,104,111,121,142,154,162],
  [30,47,75,104,117,123,137,141,164],
  [30,49,54,91,122,141,154,159,161],
  [30,49,57,97,125,134,136,160,162],
  [30,49,57,97,126,134,137,159,161],
  [30,49,68,106,119,122,138,139,163],
  [30,49,69,106,119,121,138,139,163],
  [30,49,78,107,118,124,134,137,157],
  [30,49,79,106,116,122,133,136,163],
  [30,51,56,103,127,131,136,153,157],
  [30,67,98,103,122,128,138,142,163],
  [30,69,71,84,91,128,141,149,158],
  [30,69,108,123,125,141,142,153,155],
  [30,70,84,100,128,133,141,160,161],
  [30,70,84,106,129,132,138,156,162],
  [30,70,87,97,124,135,143,158,163],
  [30,70,87,99,124,133,143,158,163],
  [30,70,95,107,122,126,136,144,161],
  [30,70,96,105,120,129,140,143,158],
  [30,70,96,105,123,125,139,144,158],
  [30,70,100,104,118,126,138,139,164],
  [30,75,96,105,119,122,138,140,164],
  [30,76,108,119,122,141,142,149,159],
  [30,77,82,102,128,139,144,152,156],
  [30,77,84,98,128,133,136,160,161],
  [30,77,84,107,129,132,138,150,158],
  [30,77,87,96,124,133,138,156,164],
  [30,77,87,103,125,132,138,154,158],
  [30,77,95,108,117,123,140,143,158],
  [30,77,96,102,118,128,135,144,161],
  [30,77,96,102,119,125,139,144,158],
  [30,77,96,108,119,120,140,143,158],
  [31,72,82,102,126,137,143,154,161],
  [31,73,97,103,120,127,136,140,153],
  [31,75,96,101,118,121,135,142,163],
  [31,78,96,101,118,124,136,140,157],
  [32,47,72,104,120,127,137,139,154],
  [32,50,58,104,121,137,139,145,154],
  [32,50,58,104,124,133,136,145,160],
  [32,51,67,99,112,118,137,159,161],
  [32,57,67,92,99,118,136,160,161],
  [32,78,86,94,121,139,144,151,156],
  [32,78,94,108,112,122,140,151,155],
  [32,78,94,108,113,121,139,151,156],
  [32,78,94,108,121,125,137,139,151],
  [32,78,98,101,113,121,139,145,163],
  [32,78,100,108,115,125,131,137,162],
  [33,47,55,86,135,142,149,159,163],
  [33,47,58,103,115,135,142,159,163],
  [33,47,71,104,119,127,137,139,159],
  [33,48,56,105,123,130,140,149,158],
  [33,51,66,100,124,129,135,142,151],
  [33,52,71,101,109,125,142,149,159],
  [33,52,71,101,113,116,132,159,161],
  [33,52,71,101,116,127,132,140,159],
  [33,66,80,86,100,124,135,142,151],
  [33,70,71,82,104,127,137,139,159],
  [33,70,101,116,128,138,142,155,163],
  [33,70,101,117,126,135,144,159,161],
  [33,70,108,120,127,138,140,146,162],
  [33,73,95,108,120,127,136,140,153],
  [33,73,98,104,113,120,136,149,164],
  [33,73,108,116,123,141,142,153,155],
  [33,73,108,116,128,141,142,148,155],
  [33,73,108,119,124,141,142,145,159],
  [33,74,108,116,127,137,141,153,155],
  [34,73,104,115,129,141,142,149,159],
  [34,73,108,115,125,141,142,149,159],
  [34,73,108,116,127,138,140,146,162],
  [34,74,82,103,128,135,144,150,158],
  [34,74,82,103,129,135,143,150,158],
  [34,74,84,96,127,130,144,156,162],
  [34,74,84,96,128,135,144,147,161],
  [34,74,84,106,128,130,144,149,156],
  [34,74,87,95,121,133,139,156,164],
  [34,74,87,95,124,136,140,147,164],
  [34,74,87,95,124,136,144,152,156],
  [34,74,94,103,116,129,140,143,158],
  [34,74,95,100,120,129,133,143,161],
  [34,74,96,104,115,126,139,144,158],
  [34,74,96,104,116,128,135,144,158],
  [34,74,97,103,117,126,135,144,158],
  [34,74,105,115,128,139,144,150,158],
  [35,48,57,107,129,138,140,151,152],
  [35,48,59,107,127,138,140,149,154],
  [35,48,77,107,114,125,142,146,154],
  [35,50,59,93,121,140,147,151,164],
  [35,50,59,102,127,137,141,150,153],
  [35,50,59,108,121,137,141,150,153],
  [35,50,74,84,128,130,140,149,158],
  [35,50,76,108,110,126,143,148,152],
  [35,52,57,91,122,141,148,150,164],
  [35,57,70,89,104,129,141,152,159],
  [35,72,94,104,117,122,131,142,162],
  [35,73,85,93,129,142,148,150,162],
  [35,73,86,102,128,139,144,151,152],
  [35,78,85,102,129,137,141,150,153],
  [35,78,85,105,129,136,140,147,149],
  [35,78,86,105,128,136,144,148,150],
  [35,78,91,97,121,126,140,149,160],
  [35,80,86,93,123,142,146,150,162],
  [35,80,86,100,128,138,140,151,152],
  [35,80,86,105,128,136,140,148,152],
  [36,73,107,123,125,139,144,151,152],
  [36,76,107,122,126,139,144,148,152],
  [36,78,107,113,123,141,149,154,156],
  [36,78,108,113,126,143,148,149,156],
  [36,78,108,114,124,140,147,153,157],
  [36,78,108,122,126,138,139,150,153],
  [37,50,58,92,121,139,145,152,163],
  [37,74,84,92,128,141,146,154,161],
  [37,74,86,103,128,135,144,151,152],
  [37,76,83,93,129,139,151,152,159],
  [37,76,83,105,128,139,144,148,152],
  [37,76,83,107,129,138,139,151,152],
  [37,76,85,93,123,142,145,154,162],
  [37,76,86,102,128,136,141,149,154],
  [37,77,83,106,128,139,144,148,150],
  [37,77,83,106,129,138,139,150,153],
  [37,77,86,100,123,139,144,150,153],
  [37,80,83,93,126,142,150,153,155],
  [37,80,83,103,126,138,142,150,153],
  [37,80,84,92,128,141,148,152,155],
  [37,80,84,93,121,140,148,152,162],
  [37,80,84,93,128,140,148,152,155],
  [37,80,84,100,128,133,138,151,161],
  [37,80,84,106,128,133,138,151,155],
  [37,80,86,99,128,138,139,151,152],
  [37,80,86,103,123,135,143,151,152],
  [37,80,86,103,126,135,143,148,152],
  [37,80,86,105,128,135,142,148,149],
  [37,80,87,92,120,143,146,151,161],
  [37,80,87,92,124,141,145,152,159],
  [37,80,87,99,124,138,142,150,153],
  [37,80,87,103,127,135,143,148,150],
  [37,80,92,99,119,124,141,152,159],
  [38,48,59,103,127,135,144,150,153],
  [38,48,59,107,125,135,142,149,154],
  [38,48,70,103,111,127,143,147,163],
  [38,48,75,107,114,125,142,145,154],
  [38,49,55,91,129,141,147,153,161],
  [38,49,55,106,126,136,144,150,153],
  [38,49,57,87,135,144,147,153,161],
  [38,49,57,101,126,130,143,154,161],
  [38,49,57,106,126,135,144,147,153],
  [38,49,57,106,129,134,135,147,162],
  [38,49,57,107,129,134,135,147,161],
  [38,49,59,93,121,140,147,149,164],
  [38,49,59,106,124,134,136,147,163],
  [38,49,59,106,124,136,144,147,151],
  [38,49,59,107,125,137,139,146,154],
  [38,49,63,87,115,140,154,158,162],
  [38,49,72,107,114,122,140,149,154],
  [38,49,78,107,114,120,137,149,154],
  [38,49,78,108,110,126,143,146,150],
  [38,50,56,93,128,137,145,154,161],
  [38,52,56,90,121,144,147,153,161],
  [38,55,70,90,106,129,143,149,156],
  [38,56,70,89,103,129,143,150,158],
  [38,61,70,84,101,127,143,149,163],
  [38,76,83,107,129,133,139,151,158],
  [38,76,86,100,128,135,144,151,152],
  [38,76,86,105,128,135,142,146,154],
  [38,76,87,92,122,143,151,152,155],
  [38,77,83,93,128,140,149,154,158],
  [38,77,87,100,127,135,144,150,153],
  [38,77,108,114,122,142,150,153,155],
  [39,49,57,107,126,131,136,152,156],
  [39,49,79,86,116,136,144,152,156],
  [39,51,56,94,127,131,136,153,157],
  [39,78,84,96,122,133,136,145,163],
  [39,78,87,92,117,141,154,156,159],
  [39,78,87,97,125,136,141,153,160],
  [40,45,64,93,128,149,154,157,158],
  [40,49,59,107,113,134,152,155,160],
  [40,49,65,108,118,123,139,153,158],
  [40,49,73,106,112,118,144,153,155],
  [40,50,59,97,111,144,153,157,158],
  [40,51,59,93,118,139,153,157,158],
  [40,52,64,97,123,124,141,153,158],
  [40,56,69,91,102,128,144,151,158],
  [40,57,74,90,97,126,144,153,158],
  [41,50,59,98,111,144,152,156,159],
  [41,56,70,91,102,128,144,150,158],
  [41,80,86,93,119,139,152,156,159],
  [41,80,86,98,128,138,139,150,158],
  [41,80,86,98,128,138,139,152,156],
  [42,48,77,85,122,139,144,146,150],
  [42,48,77,103,112,118,140,146,160],
  [42,50,58,97,112,140,146,160,162],
  [42,52,71,100,112,118,140,149,160],
  [42,79,86,91,119,141,150,155,160],
  [42,79,86,93,124,140,146,151,160],
  [42,79,86,100,126,134,139,150,160],
  [44,49,57,92,126,134,147,159,161],
  [44,49,58,87,133,139,153,157,158],
  [44,49,59,92,118,139,153,157,158],
  [44,49,64,97,123,124,141,153,158],
  [44,49,64,107,118,123,139,151,158],
  [44,49,69,106,114,122,139,151,159],
  [44,49,78,107,114,118,137,149,157],
  [44,50,59,105,113,134,147,159,161],
  [45,65,94,112,122,140,151,152,155],
  [45,65,95,118,120,132,137,159,161],
  [45,65,97,105,111,117,136,145,160],
  [45,65,97,105,112,116,135,146,160],
  [45,67,98,123,136,144,152,156,162],
  [45,88,110,126,142,149,154,156,159],
  [46,66,95,112,122,141,154,159,161],
  [46,66,95,112,129,137,153,157,161],
  [46,66,95,121,129,133,143,157,161],
  [46,66,95,121,129,137,141,153,161],
  [46,66,103,119,122,131,142,159,163],
  [46,67,100,119,122,133,139,157,164],
  [46,70,101,120,127,133,136,149,163],
  [46,70,108,120,127,136,140,147,149],
  [46,86,119,135,142,146,150,160,162],
  [46,105,115,128,134,140,152,155,160],
  [47,57,106,118,136,140,145,160,162],
  [47,59,99,117,137,141,154,159,161],
  [47,59,102,116,136,144,152,156,162],
  [47,59,105,120,132,137,154,159,161],
  [47,59,107,120,136,140,151,152,160],
  [47,59,108,120,136,141,147,153,161],
  [47,71,107,117,129,137,141,148,161],
  [47,72,107,114,120,140,151,152,160],
  [47,72,107,120,129,138,140,151,152],
  [47,73,102,116,128,136,141,154,161],
  [47,73,102,119,124,135,143,152,163],
  [47,73,107,114,120,139,148,152,163],
  [47,74,105,115,128,139,144,150,158],
  [47,74,105,116,121,137,143,154,161],
  [47,74,107,122,124,134,135,152,163],
  [47,75,105,110,128,144,148,150,158],
  [47,77,107,116,122,136,144,148,161],
  [47,77,108,119,121,135,143,147,161],
  [48,53,105,106,119,120,133,136,149],
  [48,58,105,123,139,144,150,153,158],
  [48,58,108,126,138,139,150,153,158],
  [48,76,108,123,124,137,143,151,152],
  [48,79,108,113,124,141,148,150,158],
  [49,64,106,116,121,130,139,153,157],
  [49,78,91,116,121,130,140,153,157],
  [49,106,109,123,124,135,143,146,151],
  [50,66,101,124,129,136,140,151,152],
  [50,70,108,120,127,136,140,147,149],
  [50,80,97,117,125,137,139,145,159],
  [50,80,101,115,125,131,136,152,162],
  [50,81,98,120,127,130,141,149,159],
  [51,53,102,118,124,135,143,146,151],
  [51,57,94,105,116,123,134,135,142],
  [51,59,102,125,135,142,146,154,162],
  [51,60,95,121,129,138,139,152,156],
  [51,62,103,116,121,130,142,153,157],
  [51,71,105,121,129,138,142,150,153],
  [51,77,107,120,127,136,144,148,150],
  [51,81,118,135,143,146,151,160,161],
  [51,85,115,126,131,138,142,153,155],
  [51,87,125,130,143,149,154,157,158],
  [51,88,99,110,117,129,139,150,158],
  [52,54,89,124,144,150,153,157,158],
  [52,58,92,120,143,146,151,160,161],
  [52,64,106,110,116,139,146,154,156],
  [52,66,97,119,124,135,143,158,163],
  [52,66,99,117,125,134,142,160,162],
  [52,66,99,117,126,133,143,160,161],
  [52,66,100,116,129,140,143,152,157],
  [52,94,111,128,132,137,154,157,161],
  [53,82,99,121,133,143,151,160,161],
  [53,82,99,127,136,144,148,150,162],
  [53,86,94,121,139,144,151,152,156],
  [53,86,119,135,142,146,150,160,162],
  [53,94,108,121,125,137,139,151,152],
  [53,96,99,115,129,133,141,159,161],
  [55,62,82,100,124,134,137,152,163],
  [56,63,99,108,127,140,147,149,159],
  [56,93,103,115,127,131,136,153,157],
  [57,91,97,120,129,130,140,149,158],
  [57,106,113,130,141,149,154,156,159],
  [58,81,97,123,135,143,146,151,161],
  [58,88,104,116,121,138,139,147,164],
  [58,88,108,116,121,138,139,152,156],
  [58,93,97,116,121,132,135,160,161],
  [59,60,90,106,117,122,138,150,155],
  [59,60,95,100,113,124,138,152,156],
  [60,72,89,95,125,128,141,152,160],
  [60,80,95,100,113,124,138,152,156],
  [60,83,93,126,142,149,154,156,159],
  [60,89,98,124,129,141,152,156,159],
  [60,90,102,119,121,144,152,156,162],
  [60,90,102,121,129,143,151,152,156],
  [61,67,88,104,112,123,154,158,162],
  [61,69,90,106,117,125,144,148,155],
  [61,76,90,97,113,117,148,155,164],
  [62,68,88,101,113,120,154,159,161],
  [62,72,88,104,115,128,142,151,160],
  [64,86,88,123,139,145,153,158,163],
  [64,108,119,122,131,143,146,157,161],
  [65,88,99,112,129,147,151,159,161],
  [65,88,105,115,128,140,152,155,160],
  [65,89,98,116,128,142,147,155,163],
  [65,89,107,116,129,132,147,157,161],
  [65,89,108,116,128,132,147,157,161],
  [65,90,98,115,128,137,152,155,163],
  [65,94,103,109,129,140,153,157,158],
  [65,94,103,113,119,135,152,159,163],
  [66,75,96,105,119,122,138,140,164],
  [66,80,95,102,117,126,137,143,161],
  [66,82,89,105,111,123,134,150,155],
  [67,80,88,104,110,127,139,147,159],
  [69,83,105,129,134,142,149,156,159],
  [69,86,98,123,135,143,149,158,163],
  [69,87,99,122,132,144,151,159,161],
  [69,87,99,122,134,142,149,159,163],
  [69,94,105,119,127,140,143,155,160],
  [69,94,108,123,125,141,142,153,155],
  [69,96,102,120,129,134,140,158,162],
  [69,98,99,117,129,137,141,159,161],
  [69,99,107,117,129,137,141,148,161],
  [69,99,108,119,127,138,140,146,162],
  [70,72,85,92,125,139,145,152,160],
  [70,72,99,106,117,125,133,139,160],
  [70,99,106,117,129,136,140,147,162],
  [72,101,105,123,127,139,144,150,153],
  [74,76,94,103,116,121,132,135,164],
  [75,91,97,120,127,131,137,146,163],
  [75,93,94,111,128,132,150,157,158],
  [75,95,101,117,125,135,142,154,159],
  [75,95,108,120,127,136,140,147,153],
  [78,85,102,129,137,141,150,153,155],
  [78,92,107,110,116,139,146,154,156],
  [80,86,94,119,140,143,149,157,158],
  [80,86,98,126,130,142,149,156,159],
  [80,94,104,119,122,141,142,149,159],
  [80,94,106,119,125,137,141,149,159],
  [81,94,104,116,121,138,142,154,162],
  [81,98,115,126,139,144,152,156,159],
  [84,107,112,123,130,140,151,152,155],
  [86,107,115,124,131,136,144,152,156],
  [93,106,118,121,132,140,145,160,162]]
theorem states09_size : states09.size = 506 := by decide +kernel
end E19MatchTwo

-- M2Layer10.lean
namespace E19MatchTwo
def states10 : Array E19Enum.State := #[
  [0,17,58,97,135,143,146,151,160,161],
  [0,22,53,97,102,124,135,143,146,151],
  [0,42,58,63,94,105,116,123,134,135],
  [1,24,61,95,106,114,121,154,156,162],
  [1,28,63,94,105,119,127,135,149,159],
  [1,31,69,93,101,117,125,135,142,159],
  [1,32,69,89,104,109,127,141,155,160],
  [1,46,86,119,135,142,146,150,160,162],
  [1,51,81,118,135,143,146,151,160,161],
  [2,11,71,93,121,126,133,153,160,161],
  [2,11,74,93,120,128,133,149,158,163],
  [2,14,69,88,121,125,142,145,160,162],
  [2,14,76,92,117,122,139,145,154,159],
  [2,14,78,92,115,125,132,151,155,160],
  [2,15,73,89,116,127,133,153,155,163],
  [2,16,74,88,116,121,144,152,156,162],
  [2,30,73,95,107,119,124,138,142,163],
  [2,31,77,93,100,115,128,140,152,160],
  [2,51,93,115,126,142,149,154,156,159],
  [3,10,63,106,121,125,133,145,160,162],
  [3,12,77,97,124,129,140,143,148,158],
  [3,15,78,96,118,120,136,140,160,162],
  [3,36,78,99,108,118,126,138,140,153],
  [3,37,74,94,104,124,129,141,142,153],
  [3,38,71,95,106,121,125,130,139,153],
  [3,73,75,82,89,105,111,123,134,145],
  [4,13,77,102,118,120,130,140,149,158],
  [4,14,78,102,122,126,139,144,150,153],
  [4,16,77,101,124,129,138,142,150,153],
  [4,77,78,81,94,103,116,121,132,135],
  [5,14,78,104,109,123,135,143,146,151],
  [5,14,79,105,109,121,137,139,145,152],
  [5,32,69,101,107,116,127,136,140,157],
  [5,43,78,94,103,116,122,133,136,163],
  [6,15,73,107,120,129,138,139,151,152],
  [6,24,64,91,97,121,125,145,160,162],
  [6,44,76,89,96,109,122,142,145,162],
  [6,45,92,127,130,141,149,154,156,159],
  [6,49,106,109,123,124,135,143,146,151],
  [6,51,85,113,130,141,149,154,156,159],
  [6,51,85,115,126,131,138,142,153,155],
  [7,13,75,106,109,123,135,143,146,151],
  [7,17,56,95,100,127,130,139,153,157],
  [7,31,70,100,105,118,123,137,143,161],
  [7,35,77,94,107,117,129,134,140,158],
  [7,45,92,119,122,131,143,146,157,161],
  [7,46,108,115,126,134,142,149,156,159],
  [7,49,106,109,123,124,135,143,146,151],
  [8,17,58,99,106,119,136,140,147,149],
  [8,26,63,94,106,117,122,144,150,155],
  [9,26,67,72,92,94,112,125,153,157],
  [9,29,68,71,92,94,116,129,136,162],
  [9,57,106,113,130,141,149,154,156,159],
  [10,18,50,61,101,125,128,132,151,155],
  [12,71,87,103,111,117,130,143,151,158],
  [13,45,75,106,109,123,135,143,146,151],
  [13,50,56,93,115,127,131,136,153,157],
  [13,75,85,92,109,122,136,145,152,163],
  [13,78,85,125,131,136,144,147,153,157],
  [14,45,78,92,115,126,131,138,153,155],
  [14,51,57,98,115,126,131,138,142,155],
  [14,57,64,94,108,111,122,132,150,155],
  [14,57,86,114,130,140,151,152,155,160],
  [14,72,99,110,116,128,132,141,148,161],
  [14,78,86,114,117,130,140,151,155,160],
  [15,45,69,93,111,117,136,145,160,161],
  [15,78,85,113,130,141,149,154,156,159],
  [16,45,65,94,112,122,140,151,152,155],
  [17,30,56,63,95,100,128,141,152,156],
  [17,37,58,60,99,106,119,136,149,163],
  [17,54,63,100,104,127,133,145,160,162],
  [17,54,65,99,107,121,133,151,160,161],
  [17,54,65,99,107,123,133,149,158,163],
  [17,54,71,87,91,144,147,151,159,161],
  [17,54,77,87,89,142,149,154,156,159],
  [17,58,87,97,135,143,146,151,160,161],
  [17,66,75,82,93,129,140,153,157,158],
  [17,70,72,85,92,125,139,145,152,160],
  [18,25,45,67,93,103,125,142,147,159],
  [18,25,53,72,84,97,143,151,160,161],
  [18,28,48,75,105,129,134,152,156,159],
  [19,56,73,90,96,127,130,143,151,155],
  [19,58,71,90,96,124,130,143,151,158],
  [19,62,68,84,100,128,130,142,150,157],
  [20,60,73,86,103,128,135,142,146,150],
  [21,78,86,91,119,130,141,150,155,160],
  [22,26,53,66,95,100,124,142,153,157],
  [22,26,53,75,95,100,115,142,153,157],
  [22,45,60,92,123,139,145,153,158,163],
  [22,53,80,99,106,119,136,140,147,149],
  [22,55,64,88,106,126,136,149,154,156],
  [22,57,69,91,101,116,135,144,146,161],
  [22,64,82,108,123,135,143,146,151,161],
  [22,76,92,103,116,121,132,135,147,164],
  [22,78,91,101,110,116,133,153,155,163],
  [22,78,91,108,110,116,140,147,153,155],
  [22,78,92,107,110,116,139,146,154,156],
  [22,80,92,98,110,124,141,145,152,159],
  [22,80,93,97,111,121,130,153,157,161],
  [22,80,93,97,120,128,130,139,151,158],
  [23,53,77,94,107,125,131,136,152,160],
  [23,54,61,84,107,133,139,148,158,163],
  [23,54,77,89,107,125,133,139,148,158],
  [23,55,65,88,105,127,139,146,150,160],
  [23,56,79,90,96,121,130,142,150,157],
  [23,60,71,81,107,127,138,147,149,163],
  [23,61,67,85,93,125,132,147,157,164],
  [24,40,61,69,95,106,113,121,160,162],
  [24,61,68,90,100,115,124,143,151,156],
  [24,63,69,99,108,122,126,138,153,161],
  [24,64,71,100,105,114,118,153,160,161],
  [24,71,78,92,98,114,122,149,159,163],
  [25,32,62,70,97,107,114,120,158,163],
  [25,32,63,73,97,103,121,125,144,151],
  [25,44,66,75,95,100,117,120,141,142],
  [26,63,77,94,106,117,122,144,150,155],
  [26,70,72,91,104,113,124,145,152,160],
  [27,78,86,98,128,130,141,150,155,160],
  [27,78,88,108,122,128,141,148,150,155],
  [27,78,93,97,121,129,131,148,156,162],
  [27,78,93,97,122,128,131,148,155,163],
  [27,78,94,105,113,128,134,150,155,160],
  [27,78,98,101,124,129,130,141,150,159],
  [27,80,96,101,113,128,141,148,150,155],
  [28,35,60,79,89,98,117,126,160,161],
  [28,35,66,79,90,98,114,117,158,163],
  [28,46,70,108,115,125,143,149,157,158],
  [28,46,70,108,122,126,132,145,159,161],
  [28,46,76,106,117,122,139,145,154,159],
  [28,46,76,108,115,128,134,149,157,158],
  [28,47,73,102,114,125,139,146,151,164],
  [28,47,76,105,110,129,143,148,149,158],
  [28,51,60,91,121,125,145,152,160,162],
  [28,51,60,93,120,128,146,151,160,161],
  [28,52,66,97,111,129,136,153,157,161],
  [28,52,66,97,114,125,139,153,157,158],
  [28,60,77,89,108,125,128,148,149,158],
  [28,60,77,93,101,123,127,150,153,155],
  [28,60,78,91,97,121,125,145,160,162],
  [28,62,70,94,106,114,122,149,159,163],
  [28,62,78,94,108,119,122,143,149,157],
  [28,65,66,95,101,112,129,153,157,161],
  [28,65,76,97,102,119,127,135,146,162],
  [28,66,76,96,102,111,129,143,151,158],
  [28,66,77,93,104,118,123,139,153,158],
  [28,66,77,93,106,118,123,139,153,156],
  [28,67,72,88,108,114,122,153,157,161],
  [28,67,73,94,108,114,127,139,153,157],
  [28,67,74,94,108,114,127,139,153,156],
  [28,67,79,89,108,119,122,139,152,157],
  [29,46,70,105,115,128,140,152,155,160],
  [29,70,89,108,118,126,142,149,156,159],
  [29,80,92,102,118,126,136,145,153,161],
  [30,43,67,73,100,108,119,125,141,142],
  [30,69,72,96,104,120,127,137,139,151],
  [32,66,78,98,101,124,129,140,143,157],
  [32,66,80,101,103,119,127,140,143,157],
  [32,69,75,102,104,121,129,137,143,151],
  [32,70,73,100,104,118,128,139,144,157],
  [32,71,78,98,101,123,124,133,143,163],
  [33,67,80,99,106,121,125,137,139,153],
  [33,71,80,95,106,117,125,137,139,159],
  [34,52,68,97,120,129,137,141,159,161],
  [34,67,74,100,108,118,126,137,143,161],
  [34,71,79,96,108,118,123,137,141,161],
  [34,79,97,105,121,129,138,142,149,156],
  [34,79,101,105,117,129,138,142,150,155],
  [35,49,63,85,89,115,126,131,153,158],
  [35,50,80,101,115,125,131,136,152,162],
  [35,68,74,95,106,121,125,137,139,154],
  [35,72,81,94,104,117,122,131,142,162],
  [35,72,84,106,112,118,130,140,149,160],
  [35,74,75,95,106,117,122,133,136,163],
  [39,49,58,106,109,123,135,143,146,151],
  [39,49,73,108,121,126,138,142,150,153],
  [39,49,78,91,116,121,130,140,153,157],
  [39,49,78,108,121,126,138,140,147,153],
  [39,53,67,99,106,117,122,133,136,163],
  [39,62,69,95,106,121,125,130,143,160],
  [39,62,69,99,106,121,125,130,144,153],
  [39,76,86,107,116,121,132,135,144,147],
  [39,76,96,105,118,128,135,144,148,158],
  [39,76,96,105,119,127,135,144,147,159],
  [39,76,98,99,117,129,141,142,147,159],
  [40,49,58,106,124,132,137,145,154,159],
  [42,47,72,102,124,129,140,143,147,151],
  [42,50,70,102,118,126,136,144,149,156],
  [42,50,70,108,115,125,137,143,149,157],
  [42,50,70,108,117,122,138,140,145,162],
  [42,50,76,108,115,128,133,138,151,155],
  [42,50,76,108,117,123,134,137,145,162],
  [42,50,80,97,117,125,137,139,145,159],
  [42,52,57,96,129,137,141,148,150,155],
  [42,52,66,100,118,124,140,143,151,160],
  [42,52,68,97,123,124,136,144,151,156],
  [42,53,68,86,100,115,131,144,156,162],
  [42,53,72,91,97,119,120,137,149,163],
  [42,59,63,96,101,111,115,144,150,155],
  [42,66,75,98,101,117,129,140,143,157],
  [42,66,79,96,104,119,122,139,144,157],
  [42,66,79,97,100,119,125,139,144,157],
  [42,69,74,98,103,121,126,132,144,156],
  [42,73,79,81,97,115,124,131,136,163],
  [42,79,88,101,124,129,136,141,148,150],
  [42,79,92,98,121,129,130,139,150,157],
  [42,79,92,100,119,124,130,141,150,160],
  [43,51,59,102,127,136,141,149,154,156],
  [43,52,72,101,123,125,139,144,151,152],
  [43,52,73,104,121,126,139,144,148,152],
  [43,80,87,96,127,137,141,148,150,155],
  [43,80,98,100,118,126,138,142,149,156],
  [44,51,59,98,125,130,143,149,157,158],
  [44,51,60,93,123,125,136,145,152,162],
  [44,51,60,98,110,126,139,152,156,159],
  [44,51,65,105,109,122,136,145,153,161],
  [44,51,65,107,109,120,137,146,151,161],
  [44,51,74,105,109,127,136,140,145,153],
  [44,51,74,105,115,128,134,140,149,158],
  [44,52,66,97,123,125,141,142,153,155],
  [44,60,77,89,97,125,128,139,148,158],
  [44,60,78,92,102,122,126,139,145,153],
  [44,62,66,92,107,119,127,136,150,157],
  [44,66,77,97,102,119,127,140,143,155],
  [45,64,108,119,122,131,143,146,157,161],
  [45,65,78,97,105,111,117,136,145,160],
  [45,65,78,97,105,112,116,135,146,160],
  [45,65,88,99,112,129,147,151,159,161],
  [45,65,88,102,120,128,142,147,149,163],
  [45,65,88,105,115,128,140,152,155,160],
  [45,65,89,105,116,128,133,146,160,161],
  [45,65,92,94,116,129,136,152,156,162],
  [45,65,98,104,113,120,136,147,149,164],
  [45,68,93,106,118,124,136,140,145,160],
  [47,53,76,83,90,117,144,148,158,162],
  [48,76,87,103,110,116,133,141,148,158],
  [48,76,103,110,116,128,132,141,148,158],
  [49,79,98,100,110,116,127,132,140,157],
  [51,53,87,122,131,143,146,154,157,161],
  [51,56,93,103,115,127,131,136,153,157],
  [51,59,93,115,127,131,137,153,155,163],
  [51,63,85,89,116,129,140,147,153,155],
  [52,57,96,101,111,129,130,142,150,155],
  [53,69,98,101,124,129,141,142,145,159],
  [53,69,101,105,117,123,134,140,155,164],
  [53,69,101,105,117,129,140,143,148,155],
  [53,69,101,105,119,120,132,144,159,161],
  [53,76,94,108,119,124,137,141,152,159],
  [53,77,86,94,119,139,144,152,156,159],
  [53,80,86,98,123,135,142,146,150,162],
  [53,80,98,101,118,124,141,142,145,159],
  [54,77,86,89,123,139,144,150,153,158],
  [57,64,84,96,118,136,141,145,160,161],
  [57,77,91,97,120,129,130,140,149,158],
  [57,77,91,97,120,129,131,137,146,161],
  [57,86,107,114,130,140,149,154,157,158],
  [58,60,83,108,114,139,150,153,157,158],
  [59,64,86,98,110,139,145,152,159,163],
  [59,76,90,96,122,124,133,136,145,164],
  [60,71,95,106,121,125,138,139,147,153],
  [60,75,90,94,110,117,143,150,157,158],
  [60,75,100,108,122,128,138,140,151,152],
  [60,80,92,100,123,124,143,151,152,156],
  [62,68,84,106,122,128,133,136,145,163],
  [63,69,100,105,113,128,134,145,160,161],
  [66,78,82,89,105,111,123,134,150,155],
  [68,77,81,106,121,125,137,139,145,154],
  [69,72,82,89,105,111,123,134,145,161],
  [74,76,81,94,103,116,121,132,135,164],
  [78,85,108,113,119,130,141,149,156,159]]
theorem states10_size : states10.size = 269 := by decide +kernel
end E19MatchTwo

-- M2Layer11.lean
namespace E19MatchTwo
def states11 : Array E19Enum.State := #[
  [0,17,54,71,87,91,144,147,151,159,161],
  [0,17,58,87,101,131,143,146,154,157,161],
  [0,18,26,53,76,83,96,144,148,158,162],
  [1,13,78,85,125,131,136,144,147,153,157],
  [1,15,78,85,113,130,141,149,154,156,159],
  [3,42,73,75,82,89,105,111,123,134,145],
  [4,40,51,75,81,98,115,126,131,138,158],
  [4,40,75,81,98,99,117,123,131,143,158],
  [4,44,77,78,81,94,103,116,121,132,135],
  [5,14,78,104,109,123,124,135,143,146,151],
  [7,13,45,75,106,109,123,135,143,146,151],
  [8,15,45,69,93,111,117,136,145,160,161],
  [9,37,63,69,99,106,121,125,131,144,153],
  [10,30,56,78,85,98,129,133,138,156,162],
  [12,20,62,68,85,104,122,130,143,151,155],
  [13,21,62,68,83,107,126,130,142,150,155],
  [13,37,48,75,106,110,116,128,132,141,148],
  [14,48,75,104,110,116,128,132,141,148,158],
  [14,48,78,104,110,116,128,132,141,148,155],
  [14,51,57,87,113,130,141,149,154,156,159],
  [14,51,72,99,110,116,128,132,141,148,161],
  [15,48,76,103,110,116,128,132,141,148,158],
  [15,49,80,107,109,120,127,136,140,147,149],
  [16,31,53,73,97,103,120,127,136,140,153],
  [16,32,55,62,94,103,112,125,137,151,159],
  [17,36,68,80,97,107,120,127,138,140,151],
  [17,42,57,64,95,101,125,139,146,154,157],
  [17,44,57,64,96,102,125,143,147,151,155],
  [19,39,62,68,84,100,128,130,142,150,157],
  [23,39,56,79,90,96,121,130,142,150,157],
  [30,41,53,80,86,93,119,142,149,156,159],
  [30,69,71,84,91,98,110,128,141,149,158],
  [33,66,76,83,90,98,113,126,138,149,158],
  [35,74,75,81,95,106,117,122,133,136,163],
  [39,49,78,100,110,116,128,132,141,148,156],
  [42,63,69,85,104,120,129,131,137,146,162],
  [48,77,104,107,110,116,127,133,139,146,160],
  [52,56,63,95,106,113,121,135,147,153,163]]
theorem states11_size : states11.size = 38 := by decide +kernel
end E19MatchTwo

-- M2Layer12.lean
namespace E19MatchTwo
def states12 : Array E19Enum.State := #[
  [3,35,73,75,82,89,105,111,123,134,146,150],
  [4,13,43,50,77,102,110,116,127,132,140,147],
  [4,40,69,75,82,89,105,111,123,134,145,158],
  [5,43,74,78,81,94,103,116,121,132,135,163],
  [7,14,48,75,104,110,116,128,132,141,148,158],
  [15,39,49,78,100,110,116,128,132,141,148,156]]
theorem states12_size : states12.size = 6 := by decide +kernel
end E19MatchTwo

-- M2Layer13.lean
namespace E19MatchTwo
def states13 : Array E19Enum.State := #[
  [3,35,42,73,75,82,89,105,111,123,134,146,150],
  [4,13,43,50,77,102,110,116,127,132,140,147,155]]
theorem states13_size : states13.size = 2 := by decide +kernel
end E19MatchTwo

-- M2Tables.lean
namespace E19MatchTwo
def table : Nat → Array E19Enum.State
  | 0 => states00
  | 1 => states01
  | 2 => states02
  | 3 => states03
  | 4 => states04
  | 5 => states05
  | 6 => states06
  | 7 => states07
  | 8 => states08
  | 9 => states09
  | 10 => states10
  | 11 => states11
  | 12 => states12
  | 13 => states13
  | _ => #[]
end E19MatchTwo

-- M2PaletteTables.lean
namespace E19MatchTwo.Palette
/-- Each triangle indexes three of the 55 unordered pairs of distinct vertices. -/
def trianglePairs : Nat := 0x36d74db3cb5cf1d32c76c2fd70bb4beecf0b72bedc6eb76b2bd6cab4aeaceca72ae9c6aa70b28beba2eaa8b69a369e6d679749a5ce79329a4c659309e3be68ee963b648ec9e2ae68aa962a648a88e2da183585fd207f385eca07b17dec2176f81db9f76d79db2172b81ca9f72979ca1d72785b9a06e57db91e6e375b89c6f6699d5a634658cda5f2657c585f0696bd95ae616b575ac695ad956a615a575685959da5266549585245d48d652255485a4e06537d84de5d37564dc5536d44f6491d52434450cd23f244fc503f048ebd13ae40eb4f3ac48dad136a40da4f36838d9d232644c9503243cc8ce32234c8522e044b7d02de3cb74e2dc34b6cc2da48a65129840a5cf29638a54d29430a4cb2b6248d491f4207cc91b2206c471b0245bc816e1c5b4616c244ac812a1c4a461281449c90e62039470e41838c50e21038490a02027c709e18274509c1026c309a2416480581c15c60561415440540c14c20522404480101c03c600e14034400c0c02c200a040
def pairVertices : Nat := 0x180280300900a00c04404805006042044048050060820840880900a00c204208210220240280310110210410811012014019009011021041081101201401a00a012022042082102202402803

def eventMask (labelWord pairId : Nat) : Nat :=
  ((pairVertices >>> (11*pairId)) &&& 2047) <<< (11*((labelWord >>> (4*pairId)) &&& 15))

def buildEdge (labelWord : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, triples =>
    let a := eventMask labelWord (triples &&& 63)
    let b := eventMask labelWord ((triples >>> 6) &&& 63)
    let c := eventMask labelWord ((triples >>> 12) &&& 63)
    (a ||| b ||| c) ||| (buildEdge labelWord n (triples >>> 18) <<< 121)

def base : Nat := 0x700d01601c0640a80d02602c038188290320940a80d04604c058070610a20c4248290321141281501a10c1181301601c30450861122144188890920a40c88508a0940a80d10610c1181301601c604a08c124228430911122144189091121241481920a2142282502a0348188308608c0980b00e602a04c0a41282305109211421850891112214418a09212224248290328148288508a0940a80d40640c4184304604c05807601a02c0640a81303105209411830851092114218608a1122224428831812824848890920a40cc0540a4144284504a05406c0340640c4184304604c05807
def edge0 : Nat := buildEdge 0x8766545432432103210a9210a98710a987650a9876543a987654321 165 trianglePairs
def diag0 : Nat := 0x82000104000208000410000820001
def label0 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
def edge1 : Nat := buildEdge 0xa1245789035680478a26334692a1679152400136a795823581907a4 165 trianglePairs
def diag1 : Nat := 0x202000080800040810000800810200
def label1 : List Nat := [3, 1, 7, 4, 8, 6, 9, 5, 2, 0, 10]
def edge2 : Nat := buildEdge 0x71605a93875a4316054293821a674932078582764019aa498623015 165 trianglePairs
def diag2 : Nat := 0x40400200020102000800500100100
def label2 : List Nat := [9, 7, 3, 2, 5, 4, 8, 10, 0, 6, 1]
def edge3 : Nat := buildEdge 0x958140362903a68807352a295741473a19682518a74607a62419053 165 trianglePairs
def diag3 : Nat := 0x40010011010001010001001100040
def label3 : List Nat := [4, 10, 1, 7, 5, 8, 0, 9, 2, 6, 3]
def edge4 : Nat := buildEdge 0x9a607873453a018401295189a6235123a674845629a706234078591 165 trianglePairs
def diag4 : Nat := 0x4400042000410002000500020008
def label4 : List Nat := [5, 7, 4, 0, 3, 2, 6, 10, 9, 8, 1]
def edge5 : Nat := buildEdge 0xa90576687335401798452021896a1329a704243a0815646512a3789 165 trianglePairs
def diag5 : Nat := 0x400104000040400204001020100001
def label5 : List Nat := [0, 9, 8, 7, 3, 10, 2, 1, 5, 6, 4]
def edge6 : Nat := buildEdge 0x623895784a1294334065a01832799a610574a072168534517602a89 165 trianglePairs
def diag6 : Nat := 0x400200204000220000200201008080
def label6 : List Nat := [7, 2, 1, 3, 6, 4, 10, 0, 5, 9, 8]
def edge7 : Nat := buildEdge 0x39a1287836a06945614a2017a5838947250645039172a6725039418 165 trianglePairs
def diag7 : Nat := 0x4040100400088020000900020080
def label7 : List Nat := [5, 3, 7, 10, 4, 9, 6, 0, 8, 2, 1]
def edge8 : Nat := buildEdge 0x480692581a03754259761a264390915328a736a8724107a31068549 165 trianglePairs
def diag8 : Nat := 0x80200084000100110002000600080
def label8 : List Nat := [1, 8, 3, 4, 7, 5, 10, 0, 2, 9, 6]
def edge9 : Nat := buildEdge 0x927604a481381595a370405926a1826a379416a3702857159268304 165 trianglePairs
def diag9 : Nat := 0x4010800100402040040008002100
def label9 : List Nat := [5, 10, 6, 9, 3, 1, 8, 4, 0, 7, 2]
def edge10 : Nat := buildEdge 0xa54a983272871517604961059327216a438398260a459438165a07 165 trianglePairs
def diag10 : Nat := 0x80020100108020010010000401040
def label10 : List Nat := [1, 6, 10, 9, 4, 5, 0, 7, 2, 3, 8]
def edge11 : Nat := buildEdge 0x4257a83649586078093a191a4025a205136769718a2340316247895 165 trianglePairs
def diag11 : Nat := 0x4100044000202001020020200002
def label11 : List Nat := [5, 0, 4, 3, 2, 10, 8, 1, 7, 9, 6]
def edge12 : Nat := buildEdge 0x327a437108498525a963060a7412054196781652a789382196345a0 165 trianglePairs
def diag12 : Nat := 0x82002000024002000201001008080
def label12 : List Nat := [9, 2, 1, 7, 6, 5, 8, 0, 3, 4, 10]
def edge13 : Nat := buildEdge 0x1380572796a4635824130935241a5a1908674908a7562602a197843 165 trianglePairs
def diag13 : Nat := 0x400080408008000088000808001008
def label13 : List Nat := [8, 6, 7, 0, 10, 1, 4, 2, 5, 3, 9]
def edge14 : Nat := buildEdge 0x319964a7522a8568530145208917742a039641a7806350863472a19 165 trianglePairs
def diag14 : Nat := 0x40100042010000080808000840200
def label14 : List Nat := [8, 1, 4, 2, 5, 10, 7, 6, 9, 0, 3]
def edge15 : Nat := buildEdge 0x281a3915027068a594683372461a04a139756a57942084835720961 165 trianglePairs
def diag15 : Nat := 0x6000082008001004000401008080
def label15 : List Nat := [5, 7, 1, 4, 6, 8, 2, 0, 9, 3, 10]
def edge16 : Nat := buildEdge 0x78a46768959018a356247023a149134025a7245136089a129038567 165 trianglePairs
def diag16 : Nat := 0x9000040800220000110008008100
def label16 : List Nat := [2, 5, 4, 3, 6, 1, 9, 7, 0, 10, 8]
def edge17 : Nat := buildEdge 0x453756978a8679009a13220135473124658a1a0243689a890214675 165 trianglePairs
def diag17 : Nat := 0x80040800050000810000280020004
def label17 : List Nat := [7, 9, 0, 10, 8, 5, 6, 4, 2, 1, 3]
def edge18 : Nat := buildEdge 0x308a7485217410996320a41986571965324a52a9768302a76435081 165 trianglePairs
def diag18 : Nat := 0x100008200090008000210002008200
def label18 : List Nat := [10, 2, 9, 1, 6, 4, 5, 7, 8, 0, 3]
def edge21 : Nat := buildEdge 0x58a2725a4149369160327a491083605874247169853a69380a7512 165 trianglePairs
def diag21 : Nat := 0x40024000800201000140040040002
def label21 : List Nat := [2, 0, 10, 3, 5, 8, 9, 6, 1, 7, 4]
def edge23 : Nat := buildEdge 0x26590157a379186a1402813624748a290359247358a6a358469071 165 trianglePairs
def diag23 : Nat := 0x80041008001000820010000402002
def label23 : List Nat := [1, 0, 6, 10, 8, 5, 3, 7, 4, 2, 9]
def edge25 : Nat := buildEdge 0x75634201a89a863231a7512096484531970aa097426588975204361 165 trianglePairs
def diag25 : Nat := 0x4082000110002010000401010080
def label25 : List Nat := [5, 7, 1, 9, 10, 6, 8, 0, 2, 4, 3]
def edge26 : Nat := buildEdge 0x8420951a623184564078a207346953a679187518903a2973a025146 165 trianglePairs
def diag26 : Nat := 0x1000800010408000400208004040004
def label26 : List Nat := [4, 2, 0, 8, 1, 9, 7, 6, 10, 3, 5]
def edge27 : Nat := buildEdge 0x74398532a454160a96057108279321938a460a71682456527138a09 165 trianglePairs
def diag27 : Nat := 0x200204000088000400100408008100
def label27 : List Nat := [2, 7, 9, 8, 6, 1, 10, 5, 0, 3, 4]
def edge30 : Nat := buildEdge 0xa902433548798124659a3576a0416870152302156a78913267089a4 165 trianglePairs
def diag30 : Nat := 0x400204001000800080400402100010
def label30 : List Nat := [8, 7, 2, 1, 0, 3, 10, 9, 5, 6, 4]
def edge31 : Nat := buildEdge 0x27419341600827a305a2985a473663825149a7169582096058471a3 165 trianglePairs
def diag31 : Nat := 0x800800800080820000208000408008
def label31 : List Nat := [1, 2, 9, 0, 6, 3, 7, 4, 10, 5, 8]
def edge32 : Nat := buildEdge 0x5a716493527130938a75a490862827964011602a845338241a6759 165 trianglePairs
def diag32 : Nat := 0x10100800050010010001010008001
def label32 : List Nat := [0, 9, 5, 7, 6, 10, 1, 4, 2, 8, 3]
def edge39 : Nat := buildEdge 0x297a848623751201a675453a0982095643816401a937231897604a5 165 trianglePairs
def diag39 : Nat := 0x80080020080204040020000420200
def label39 : List Nat := [1, 4, 9, 3, 10, 5, 6, 8, 7, 0, 2]
def edge45 : Nat := buildEdge 0x18945178403407a9a625123a6950a0736281673a294855629183740 165 trianglePairs
def diag45 : Nat := 0x4020800200808000808080001400
def label45 : List Nat := [5, 6, 10, 2, 9, 3, 7, 4, 8, 1, 0]
def edge46 : Nat := buildEdge 0x971a886474203a53140731a295664251897753629a80a869512034 165 trianglePairs
def diag46 : Nat := 0x11000100020808000808100001080
def label46 : List Nat := [9, 6, 5, 2, 4, 3, 7, 0, 8, 10, 1]
def edgeAt : Nat → Nat
  | 0 => edge0
  | 1 => edge1
  | 2 => edge2
  | 3 => edge3
  | 4 => edge4
  | 5 => edge5
  | 6 => edge6
  | 7 => edge7
  | 8 => edge8
  | 9 => edge9
  | 10 => edge10
  | 11 => edge11
  | 12 => edge12
  | 13 => edge13
  | 14 => edge14
  | 15 => edge15
  | 16 => edge16
  | 17 => edge17
  | 18 => edge18
  | 21 => edge21
  | 23 => edge23
  | 25 => edge25
  | 26 => edge26
  | 27 => edge27
  | 30 => edge30
  | 31 => edge31
  | 32 => edge32
  | 39 => edge39
  | 45 => edge45
  | 46 => edge46
  | _ => 0
def diagAt : Nat → Nat
  | 0 => diag0
  | 1 => diag1
  | 2 => diag2
  | 3 => diag3
  | 4 => diag4
  | 5 => diag5
  | 6 => diag6
  | 7 => diag7
  | 8 => diag8
  | 9 => diag9
  | 10 => diag10
  | 11 => diag11
  | 12 => diag12
  | 13 => diag13
  | 14 => diag14
  | 15 => diag15
  | 16 => diag16
  | 17 => diag17
  | 18 => diag18
  | 21 => diag21
  | 23 => diag23
  | 25 => diag25
  | 26 => diag26
  | 27 => diag27
  | 30 => diag30
  | 31 => diag31
  | 32 => diag32
  | 39 => diag39
  | 45 => diag45
  | 46 => diag46
  | _ => 0
def labelAt : Nat → List Nat
  | 0 => label0
  | 1 => label1
  | 2 => label2
  | 3 => label3
  | 4 => label4
  | 5 => label5
  | 6 => label6
  | 7 => label7
  | 8 => label8
  | 9 => label9
  | 10 => label10
  | 11 => label11
  | 12 => label12
  | 13 => label13
  | 14 => label14
  | 15 => label15
  | 16 => label16
  | 17 => label17
  | 18 => label18
  | 21 => label21
  | 23 => label23
  | 25 => label25
  | 26 => label26
  | 27 => label27
  | 30 => label30
  | 31 => label31
  | 32 => label32
  | 39 => label39
  | 45 => label45
  | 46 => label46
  | _ => []
def validBits : Nat := 0x6081cea7ffff
def labelIds : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 23, 25, 26, 27, 30, 31, 32, 39, 45, 46]
def check (d w : Nat) : Bool := E19Limb.word base edgeAt diagAt validBits d w
end E19MatchTwo.Palette

-- M2Palette00.lean
namespace E19MatchTwo.Palette
def words00 : List Nat := [0x0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem accept00 : words00.all (check 0) = true := by decide +kernel
end E19MatchTwo.Palette

-- M2Palette01.lean
namespace E19MatchTwo.Palette
def words01 : List Nat := [0x527]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem accept01 : words01.all (check 1) = true := by decide +kernel
end E19MatchTwo.Palette

-- M2Palette02.lean
namespace E19MatchTwo.Palette
def words02 : List Nat := [0x20d163,0x6b9802]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem accept02 : words02.all (check 2) = true := by decide +kernel
end E19MatchTwo.Palette

-- M2Palette03.lean
namespace E19MatchTwo.Palette
def words03 : List Nat := [0x41436d3c03,0x212c008b6f,0x2e0510c63,0xb2790a30d]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem accept03 : words03.all (check 3) = true := by decide +kernel
end E19MatchTwo.Palette

-- M2Palette04.lean
namespace E19MatchTwo.Palette
def words04 : List Nat := [0x12c70dfe40304,0x70010745fa2d,0x140ab22f6af5f,0xd6de22414d2a,0x8f8ae8beaf1f,0x4f64948d6277,0x300be1962784,0x677c62cecb72,0x321a3b009ad8,0x6c22f8ee1aa8,0x30a228fe992,0xe5de691cea2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem accept04 : words04.all (check 4) = true := by decide +kernel
end E19MatchTwo.Palette

-- M2Palette05.lean
namespace E19MatchTwo.Palette
def words05 : List Nat := [0x3f770bc58c5ff43,0xfc447d1b73a016,0x4990c51331af8f0,0x499a05d99eac399,0x1902773386f3d4e,0x37c035660924378,0x162dbc7fc5a467b,0x31fd2e438336a9e,0x293dc185d4135d1,0x64aa4fd6afc956,0x3afff62535b5ca8,0x2599e876774638,0x79b87d56221703,0x6f24c56ad918f59,0x1f8c96787cb6c66,0x1fa7d500ea10b0a,0x1bc6da0ed356f99,0x23339c488501cf0,0x28a6bd88ea5f14,0x4feb291e76af6b7,0x14a7822895a5f20,0x4d0a73fcee8cac5,0x230ae84e4e9be21,0x1450d1a9fe6f65a,0x158c892701b0d6,0xebcac9fdc1d06f,0x6826d1337b27d1,0x83511ac0ff6533,0x2f0395e3891fb9,0x281eb4bfb50df9,0x29393a9ba89491]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem accept05 : words05.all (check 5) = true := by decide +kernel
end E19MatchTwo.Palette

-- M2Palette06.lean
namespace E19MatchTwo.Palette
def words06 : List Nat := [0x3c8f39b1d957389a0a,0x1a88e8043b498ceb39,0x18002d98f44b3fa80b,0x221f1e6846726522cd,0x37291716b9cf56bd7,0x32cfdfc968abaa7de,0x209a866d631e446bbb,0x5944694c13e02bea3,0x2b400f3ab7d744041,0xd343af4aa0d353ea6,0x1179e1e422b1133e8,0x32d3d131babc8c0cb,0x388410a075f798e2a,0x2cb78e4d7fe34b8d0b,0x332cc391bfb5470347,0x1b7921aa948d8a5a27,0x2aa93d62a4be9d731,0xaee123e9fc0958b78,0xceb11c8ee074b451a,0xdd8f81cfd21e65db2,0x14a9185291563a172a,0xc10d67388a8e9db33,0x18d4e0d23c3f7dfe09,0x4d15f63522e5787698,0x7d4463c27f45bc9ab,0x1244452a824344378,0x2d2241bcd5dfd77f1,0x14d0700899ef8ae09,0x20ef46dd501dd5477,0xe5e1c99c2c39ed641,0x982601b40a5554be,0x2c9b6ee0637aef16a,0xa9f05c6f1580cfac5,0x2c36d65c4c5d7eeed,0xe2fb7552e948e2df,0x20e1b34a7b441ae00,0xd3bfdcbb481e2802d,0x104e1aaeb9a92b7f76,0x20699ad2c45de80c52,0x6dfb9507cd6597d74,0x9d4c8c21ae3ba111,0x921c61b8685e35e08,0x5755b19691ca386ad7,0x8fa6fa0f4077d1c5,0x42c09a9bde58f4249,0x42c68f0961dde872c,0xca66d47174760f886,0xd35ee30e65336d7ce,0xc50b28d27efc0c08e,0x2a7ed9b1d5360d7ebb,0x671ac2ac68fa2fc9d,0xa950b931e4ebfb4a5,0xbfa6f0431e5d9dd6,0x90aff23e0d9a7b23,0xcd641733b90ff570,0xeec1c60f2a49670e,0x42e2e192677fb3e6a,0x11bb5bca980afceb2,0x98765f7c630a832c,0xef4452b9f94e57ce,0x546fb2f2f5e6e15ab,0x14d5222568a211bbc,0x12444775ccec0832e,0x58b852a230c1c6725,0x3fd961586ba972414,0xbdc2f386ab2dc87c,0x5b078a23b9e3ab092,0xde28a7ee7b965898,0x752f60a52e9bf3e48,0x11c7a06cd8b638737,0x3d98a5253f406c83a,0x196d20c95b25a6f065,0x5b1b985a9291b7d6e,0x688346a4deea05fb2,0x11c813216d96ff562,0x1244cb60d6b2062fc,0x987c2dd86d969bb0,0x9863bc3060084fd9,0x8fff3afe3393d5d9,0x212e06355bd925e20,0xeb7d11e5806f8a2b,0x2171f01b0bee5638d,0x146f185b4a4b100c15,0x3fd7fee7dccf2c692,0x3d59a901f8b6ab961,0x3a3153de0efcf9831,0x3969ca1ccf037f5e1,0xf34d3e759b56f02c,0x35af17506c1476b9d]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem accept06 : words06.all (check 6) = true := by decide +kernel
end E19MatchTwo.Palette

-- M2Palette07.lean
namespace E19MatchTwo.Palette
def words07 : List Nat := [0x649383ef8ca48cde2b9,0x5985ef1a56fe1a2622c9,0x378fdc46c7f8fb03af8a,0x430261331f266d417e4c,0x5c958647dc2007e65f45,0x4a1d297dda64129c8168,0x2c0566725930b2946876,0xeb5ba84f4820a3ed0cb,0x6364c2082ba74cde100a,0x31b4e16bc614ed91962c,0x3fb78fb2d8c62a5ea8eb,0x16f9172a4dfb5bd37f44,0x1a9e1cce2886db8dd934,0x1b2e30f2e7ca3a7603f6,0x1479bed3ce1fd5f840e8,0x404f34789ccc7af820f9,0x1a9e152e5fd02d0967b4,0x1bc74f7947cb90ad9e1,0x378fe18b5b9340c56f7c,0x288c5d2461c23cc77073,0x27502f07ccba809040bb,0x190b01d03aac690b2a99,0x104b0727cc8dd09f1191,0x68ed25cb2f68db250ae,0x1b42883f672de5551566,0x43b0407ea7b4e6b6483,0x43918045ae49cdac1f8,0x66480f18f200e11e9bc,0x9186558ad086114d5f9,0x458cc27f5736c1d66b17,0x436f40cbebeec5f85c8,0x6bbb1e304264b461099,0x59672e27a6ff07e0e46,0x7fb83ab63bc3112df38,0x2d90948a6a2c69c0e945,0x64943fb894e8ef6e41a,0x6156fc57b524a8232208,0x7c0b00d4ac8e41107307,0x35256d043f53565a75fc,0x436a55b76c800670381,0x436a55b768f3a5022e2,0x44f699b11cf9d697be7,0x139d6c196f5b74fd9d0b,0x100a3c70e51ac811e4574,0x22d438d6cfb55eab91d7,0x52ee6332309b8dc0bd6,0x8483c68c129c54f8f567,0x3d2bb5f3aae74d33f315,0x7e2820ee1374058caec,0x7593e629637fd74fdec3,0x1ca5f44537329f164a24,0x6a2fbde979a9b7da9d4,0x57447c7c66f28239664c,0x29cff5d9ffa72ba72164,0x6442d44b3bb09c2de6b,0x9ce6c2654554d8fbcf1b,0x2b66f510e4b54ad91d46,0x341f799d4938c1b18502,0xab386e8574573931712b,0x1fe66dbcd8366681fffc,0x5908ae621e826d41053,0x57981ba51b2efea5f76,0x347c743bb3b34c108034,0x51275a3a441f314144c,0x1ff817e0392968eac967,0x5433efda7886917b080a,0x1d30c3f43519d3f228f0,0x9a10169934b811684c09,0x1b0f88df8f79bb83b050,0x4dd5c15b66d8cb2713ec,0x6a8824b0b0077027bfe6,0x1820c6c1a1acc62b5d5,0x563d89c7a3fe0f35826,0x819bd3f3ab2e29e861b9,0x281ccc5b13ec0023ad36,0x69b24aeea23536062ae,0x538b44196efd105fa8f0,0x3e45e726b75d65062bb,0x1a4e8aa1526f871382b6,0x29ef31f99541953ac09c,0x6a20843d9b12f13853d,0x14d33c375af37c0db9d4,0x1ba0d4d26e3a91895752,0x62d4c5d2c5686dafa231,0x2091ba6b3d49072cd7d,0x9a183a4dc4e2b5fb5407,0x1481cd3a8d8b0adbe58a,0x1fcbc9c4e869ce4efbb2,0x1f57a04715d9039c18bf,0x54fcb913e715fd936a9,0x5a6195b1352355e9b11,0x598fd7ab637810af93c,0x68f89045b6f5bf5ba9e,0x69b9feac58b4aabe072,0x58177a2b22c996d3f760,0x6a20c25d90c34a9a1c0,0x7f8e2630b5a26ebfa47,0x17c9c5d0a90e71e6592e,0x7c2232cd339b9f2eaaed,0x67d43400fd53b3e2596,0x2f9dcc191c35620a6866,0x9a4a1ccfdc66fa62fbd1,0x2030c7779b98ca662067,0x55a63220854fcc7ba43,0x6967ff648478eb948b2,0x1771f319d33b61efabe9,0x2f31995d195c9e3754d,0x404d9d33a490fdbd7710,0x7f8e6683cf3abe86f90,0x27502cd0020c571a1754,0x43920c008f2601ae225,0x6b6235b9a4818cbcdbc,0x4302e35d78308c908e76,0xfb274685573803f674a0,0x4c024ba073a0c54cd61a,0x43216435a2614e8383f9,0x3fe065b7ac6bfacc5f2,0x430affad2dec9b8acc58,0xd03f09682a2cbfc7bb18,0x1d701663e314591b806c,0x1b4c7c6cf1c080b920d5,0x14731fe88aef9677e10c,0x1c502a1438529bd772db,0x38b0ae3b41c9ff179036,0x2e8e9ba38e9a77ac30f6,0x6ae1e00ab39da3bf9099,0x2e9ead8a7f5c9eb3e2d2,0x7e0fac6e2cadf220b76,0x818202c5495e00e97c1,0xe9806bdb84fc9b09e7c,0x3fe61fe7b722adc23d8f,0x29f255d6bdeb16784efc,0x4324c3381e768ecd59d2,0x1e08981f53db46fac243,0x7d6099dab5527e22771,0xcda625ff3c5c2cabfff,0x49888a2214dfa966e9da,0x3d50d994e3255582367,0x5d7c30b68f6309f0d72c,0x81b32a9918548b32f52,0x2a83b004f0fbb2b6a643,0x393bd650b301689a37ae,0x1c54089289888fadfe76,0x7e136330b2c43f99762,0x81a63901698b694db5c,0x1ab88d7c32a3c468ea9b,0x68446065b4096a2d72e,0x5415e60cb41a340cb77,0x1779de1efdcebc001793e,0x1d140e67e21440c7ce01,0x8285a467db216183796,0x68424fca028f75c04f3,0x4dcd58cdc79c1da776df,0x428d22ca597baa4bc726,0x663a85361f27ad4addd,0xcbfef9dae3a3da05c90,0x8dd92c273718e8c5c2a,0x20a6e9d13c9044e35dcf,0x3fc9258522e5957c7de,0x6ee0e53bcf681dc21228,0x6610b9233e4d83bddd1,0x1dc8b0c87df9aec7087,0xa9adb2030d5638c1eb6,0x16f1f76031110c0900e0,0xce5c117aab0f58f9ad09,0x3abf4f97b19344ad52e2,0x5c1e5e4f0b7fe465fef6,0x2b61e8b39e0ef1c45a94,0x80615f7adb6c0e2337f,0x24cd15433400090c759f,0x524e5bb7227bcaf8a5c,0x7c4050c043d9cdf01c1,0x7f8d9a76f8a3d8002c9,0x696dbea20c88b38f7ed,0x228a1ea546b4b9194b5d,0x5b032502293a5b43ed9,0x436685cf9cbfa60d5a6,0x1a1afe9b980f18448b2,0x240eb2047f82bf76cbbf,0x689a75cccace1051c90,0x12cbaf0d510e3a2f400d,0x795aaf6ba825d439a3e7,0x6b7cf5a85d71a1a997c3,0x7d8e5f36610371e1cf0,0x12ceb587177d571a3402,0x1ac4e87e54c5c2d50ef8,0x949b3058feec7fe12778,0xfba1779a51a958bbcb2a,0x949b356e2f66498e8872,0x4d44b3f8d88985542191,0x1265cbe4524243db7d8bf,0x6a24bc65f6ff67dc2bd,0x7c512fd125df394debb,0xed16324c0272d4ba92c,0x172b515fd40a13e4bb46,0x55bd1e054b1f82dd53e,0x1b41b82d713b53545a80,0x2031f4465c1d8241e202,0x81b62c38d099bc26aba,0x6a2cedd15a6c094fbf1,0x1bea4d0fa1e2ae81ca09,0x1c88de263976022e22e5,0x64a537ec7c84cd56b8d,0x17cc4e01ca60f093f3d8,0x5415bb2b6e91866311c,0x111ed928fa5371985dac,0x1924e93666d997b8a09c,0x6a0dde8409797b6e60c,0x81536cee592c4a38c63,0xe77a313997bd525cbfa,0xead410e10dd8db4e868,0x45caa7c21eb9ab0dec98,0x29d39a1dd43dfad6ca0,0x7a1a3acd5a742ba8849,0x7d8e484b38162d12047,0xe8da113f3faed16f82b,0x69a76875db79280dffc,0x81b3bdbae48609f2bce,0x8101518b13d8d7d8884,0x10c78971a14797d3c94d,0x12bf9a9a0e4098b3379a,0x6b9199d52426f282455,0x81b0590785a513f2661,0x17c9aba9731e1e476b35]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem accept07 : words07.all (check 7) = true := by decide +kernel
end E19MatchTwo.Palette

-- M2Palette08.lean
namespace E19MatchTwo.Palette
def words08 : List Nat := [0x2ef440f0432958500e74947,0x2092e59de5c32ee3f9fe65a,0x37dc11bc06028b2dd7c6fa,0x39630a8ec66fbe65934ef7,0x3d64d667fd728d6a06e69fd,0x14e8ac5379af6ab6a3562bd,0x15591b725a08d7f3730ccb4,0x143f24805ae0b958f3fc81,0x2faa6410d68d53c5959011,0x1daff2d3313f7338597d7c0,0x1ed51c22aad66df55cb592b,0x131a1c142dec1e68f8c5703,0x1582b892b7723551114a33,0x19136d4d06d8add2d8ade65,0x1aaba2094baccfc363be21,0x1c4a5c1b815f87b082c38a,0xa4a75f1e2d9815b9adb0a1,0xa986ee85aaec5859dfac3f,0x136bf3c6b17060f24609acf,0xad4b0c1f0b0fdc0470a296,0x3381006b8a570bd5157d17f,0x5b2c1b081fd2d82be37c4f,0xa948f57c8fdef1447e5e6a,0x510a35653a481982d82223,0x65425850ab58410f984cb7,0x2951fddb6a8c3f9e7c2c5d3,0xa5e03f23bfa97351d03da4,0xa8ca964909428eb938c4d6,0x116b97cb4f5ee30b616c54d,0x643f8772d308e06fcdb6d5,0x2609e02597f9e1a886648d,0xc4261ead56863b5e78cd56,0x168aceac8a06b72b7e1c153,0x22302b7f8486a4aa51e7f75,0xc144b51c2bd3c5768761dd,0x1061452d7a562808f6d5e38,0x19202d7e4a6a0ba68d9b245,0x85d22e61f89ddf91e2dcb1,0x19dc8178c8479f948f4991e,0x394e8424e875404708e19d,0x10260bee2afd2d07d2f946d,0x1211b1002ac8bcd459b9bbc,0x37902387ed3f1da9db766c,0xd330f95551e87505d2e5a,0x392a054e6213b9ec534244,0xc533abb9b2d38c0c846ea5,0x10deb8774d477aaa230467a,0x11ddf5a0f8c20fd376448c6,0x2f00308488f39771cdab61,0x2fa0efb909d14ea81dea69,0x15197c1e0d7952b00e2d972,0x1017131910ab6b58e3ccab7,0x12d4b4a42a14693496b9add,0x14e8a07af7959506ce5b8fe,0x15964e4466f1b1b3baee59b,0x1df0c3c07617c4c3f2cc48,0x14d522169a8d2425a5a6067,0x21a3ab28b4f32c3a5ac9747,0xe29e58d87b4ec645b9b6a9,0xe375d9ed2263e9f63e22ac,0x42402190b114a19424e81b,0x1533f130deb116d7ff5718,0xb70d86acd12640ce55f040,0x147199d16d6a6b869aec70,0xb28e1a9504c10edf9c8c3f,0x396dcc7c1e96c4edcdf8373,0x12740dc26d91ef25bfed8b0,0x1556280a01d8aee1944e676,0x2a633a27be39d5cec1ec1e,0xa0c3a31386cd6412318b88,0x176ba681372ddea152ef97d,0xb1bae909db9df9b158747f,0xb4631e728b58cf67b8fe64,0x28385c47e979fdf1dcc0ea0,0xb17921643bf08ce814ef89,0x1c6633a18fe39ef6a2d2f55,0x2ca773809d812352a7bdb6d,0xb5bea0f9b249805403175e,0x89b7d293cd955d20ab45fd,0x396244dd9418ba550fd338,0x8619f74f11aabe91436932,0x116ba82efa86171f0d32fe1,0xe4019988fc82320cccd938,0x25f8ef66cfc97cf8ab3e19,0x2543674f3b3e6601700b65,0x1b3647127cedae31211f2d6,0xc898f0b5817f6176a51f95,0x1312579173835f919a65bee,0x1cc63d02f108726d2356a9d,0x1484974fafe2e01df9ba2ec,0x215d8dd2c4955a65fe524ec,0x1d0cb5c69b956008af1fc12,0x8619f719b32dbfcb7b790c,0x2ec887351d3e20630d22e3,0x8500c55d51bed26cb1eb4c,0x37b3d73a08f2a11d866710,0xc573c27e40b245595a08eb,0xbf034e7019dc787efab24d,0x116b9e55c3f09c88cec4397,0x2695a20505ad5328f48cce,0x1ce16035d20e7f13804d2b,0x24754fd973493964173e9c,0x1436c64ab17970b8957536,0x683f08e56906336aae6657,0x2f94b58038d52cebe1bf3f,0x25d8687411f50742c8ddf2,0xe58fbaa114692190c3000f,0x148423eaf2212e25a004828,0x8caf78fa17d664eeea9e86,0x8b1d806d79a7b820f0f052,0x3979f8bdb2e31d46aa6e66,0x9feeb7276c9d64c2ff262d,0x26de85d0dd47896f11d9ab,0x87356735e1ca9350ba2eb5,0x9347b4abb8b57a1c37e22e,0x2bbf982731b653090b8da60,0x1cc4806293ff85004d8f49e,0x1db54f089571877e49cd10d,0x222b2b30d8a551076fc1511,0xbd437d10d1b5b7407f970c,0x867e5e19299903ba0025c3,0x254cb9ffaf660fe8a13305,0x1e0c10c899c4ec36bc965bd,0x1dee430a8f68e77f85d1e40,0x92b814a3d36904c1ade7b3,0x19fe24146630d1707ca9c5d,0x34ab96992321fd3a1f8aa0,0x8bd278b42491efeb1a9096,0x16b56dd506a850de5d19a1e,0x1c4788c04119dac3afe1b85,0x644901731edf5342117f73,0x67a61594feb73f868ef786,0x323a2d47742e0d5fc23694,0xd32a3dcc241a6fc9101ce,0x2f0dad30482ca10bd1fa48,0x2d66af794b6b3f67e7f4c2,0x42d3d296ee5e693253cf2e,0x10d9da8d193fe5aff53d979,0x67fb33e5ab379c27945831,0x3ba6366a52d92e724536dff,0x2ebdefdddeb627b9deceea,0xabfed22c7d7e43f7c03c9,0x1e6439ebf5646ad81a73f5,0xb5b18e7a1d58feb1b12dda,0x2d5f87343a0ed62e542dc0,0xafe4a7573e68bf9b47550f,0x78579329505e11356d6c8b,0x2ed0b43f27db8416d44401,0x1ddf0f295d7df140fcf944,0x14bf60fccc0421eb861bdc,0x3970d2c155a5e2d19c5148,0x1bf57e98c41499d3a948a5,0x3d45e9426a901084d1e1c8,0x2eeaba54894767597c8d60,0x8ab9591ac8640ba9c912cc,0xf4d0657701c6c3e3d137a0,0x30247b4a9602aba75a7cca5,0x9172f8027ffda7cffda65,0x37b3f7bf9ce5d1546ca531,0x2fc77e69f96aaf2c35d456,0xbdcba2b02166d29e47414e,0x3978fc30da3fc7a20393ee,0x14834ed76fbffc87c2a16d0,0x14bc04e26e79340824da842,0x38f9624132508f9428e8b6,0x2e351722e208b95e448b89,0x356373128b3112d371e595,0x1df7fe5e25d5db524e908d,0x2252e79f6ff599d8dcfa101,0x1ddf5987067054d43226aa,0x194e9e82ca7219adf3a6d01,0xf76ac9c56a7e3875fd1dfa,0x2f0c2a9ea36c582f18823b,0xe16f11a62a0147fd1b219d,0x11269b6effd2d56aca7f2c1,0x1af188b45815265c7a5d0e7,0xcff602a7fad1dcab3cf6ff,0x1555e0f2315cd2c2f562ee5,0x204596e7daebcc685ad3414,0x1e42abd8059f46b7f8923b5,0x1cbcd60d7a48b45f7831499,0x232c3bde090073b9d0baf73,0x2f6f8805a434eb444afec5,0x10c4c70da690383caa37a6c,0x22e3bcafba7569bbd2aa626,0x2de9b0d3dc05aa50edfd85,0xab040ebbbcb66b063d08b,0x2efc37cb462874c981b6b9,0xac4cbed963f6cd93f7f4a2,0x1c7a6a6eac30c4d646c2271,0xe1d4e2f8a66e6d4a1a3520,0x8555b0a2773c5d9d6cd51a,0x2f5dc4bfa71f0ad4ecde4e,0x2fbc4af5221c3e1ab44edd,0x2f97e99a7998b8d31afae0,0x2d4a830d209f200263fbff,0xa895f5ec9bf4f7a646fd96,0xd0d0c4cef8a4a7a7483eb,0x2f0a6bcd5f88ef2d0cdc62,0x1001556ace0d2cd148d004a,0x25ef44c4af97c69994f5bd,0x149acd84e861f1e54fcc58e,0x311a5796dbd86ed68a5ac90,0x1eb595b02128ec77d50125,0x15d1f29dfc1163e830a189,0x32db0dcf874c81c8fe2023,0xd41b8b9daf3a40bf16796d,0x1df0c36c9877eb4401c29f,0x14f153e3743c2850cdc92f,0x2b8cdf57d7f75cc26e72d7,0x64cf724a52815d52e7a4fe,0xacc0925351997af04bc11c,0x96239ae7769b8c50e723c9,0x2df66271f6c06bcbff8021,0x24ec0de57ff450c0cde866,0xb14d5e49cba60a05f67c57,0x3fbce5fe3f65191ef0bb8a,0xa88217a11aeeded913c5fe,0x6da79fd962a28b1021a15e,0xd042a7a1cd0bb57618f766,0x1e1486f891b5c5445b7a572,0x1eb9ff64061360652251ffd,0xefeb4db8e88c25b0f1e3c5,0x1c446dd40f546234da7e5a,0xcb4bb5002ca82c91d5fb5b,0x2ee4c7da09b65b1ae79d1c,0x1305613c6a5439254fa9165,0xbe7d8120c573b9b3e0dbf0,0x1c446dd403924a48816706,0x1872f093f17b6c2ff2598c6,0x387878ea3297acc7d29cda,0x2ff47cff0d9a873338ff43,0x1e037556ac2703e908d976,0x80a4e68c5f8d3f6cd4f088,0xa9727fc8b9fea0a41da410,0x1d3e1396d59e3384c3fc5f3,0x1719002eba9cb0a09deb636,0x2f4b869864df1bc318e512,0xa0dccfcfe855a22a208a81,0xb65d4cb1b0f7a237b6b5e9,0x8af75af3f1373188bcc37a,0x2f716f12f5034935d928e5,0x13acff55f5071965373cf8c,0x261c79ffc542e587cc7559,0xf752e3167bfbd01d94183a,0x62ba6820acf037be6a53f3,0x2e2cfd8b5e583ca5d3f35b,0xc96be0f88328e4f8d0d0ce,0x13ed7d08080e9bb23d07242,0xddcc79d70474b7cd942b50,0x29f07e80672736fd41cef10,0x37dee2a25a6bf266ef721c,0x38a0b458ac7309cd3bd9ec,0x396fc70436c26f1bfb2bec,0x3005312a4d7ecfcf840767,0x676c753a0b34c08206f593,0xb999eeb550d3ddeaa53bd,0x39778827e40e427a14c58e,0xa0469c1fc38202ec640d89,0x1e9b7823015c5515daeb3a,0x38955eff44257b45f1a3b9,0x4095bc399c3287f5d1e09e,0x1c6bf2367f80fce593b9b50,0x3873604a67b2f9c041ed2d,0x2efe851e387910de22909f,0x394e676798dca057cbb39e,0x39779446ec5f6d1cd3e134,0xa8a6d00174d3afa2ac696a,0x177ae195ca02d1c7764e56d,0x2648e7d6c13e578b9c336c,0x1c9c0fd19fcdaf3b1d9d90,0x38970ebea968e77752f136,0x6c5995320662d23f5a49bf,0x8b4f71e65c2354a2524fd4,0x2faa6473e7c6029ae9c1c2,0x1b28f5a5de16369ac92ce0,0x3983856a33893c849f17e5,0xbb3263bb4a1b7ae2b7cc90,0x1a1025ab6e48cd4e7e5b754,0x3b0538325178e75dca5682,0x208e04fdc7839429df7e27,0x11e29c9dd1aed22cf54cef5,0xb65b60b2b830ed2900826a,0x11ab0e9ce0592b86c0e031a,0x176fe219d9ffdddf3839ce3,0xcda8f71691a38f6fbe8bff,0x3853b5dc38e2622b1ba5793,0x283dcae48d7b39e1970f3d5,0x266cfaedbb0adb0b422c0a9,0x395e31f6f641d48dd3e50e,0x1baa631c96788c24d2fe32a,0x194fcb58bf81dba69376eaa,0x1e8945826fe8d24173b7e2b,0x23a656d289ab52f2e36b1a,0xbdff2d402162297faecb5,0x2d52112cb75ef4a7fe168e,0x2f015e53d44281728e5ce0,0x530d1a2044b35226d03016,0xd27ac53890a4a8999907a,0xb1f95c0f7653f74de46ada,0xc18bac2a11d6a5b112d67c,0x7377d85d6e31c782ba80a0,0x25f3b337e9965763926af5,0x2e2be5a78bbf3671e10805,0x53a9141115a16a04bd9499,0x116b970e22baae40a7344b0,0xd332e51b07909a171d2b4f,0xc06fe6e8bf0a1311bdf0c3,0xcd3fb951a68896aea8bc5,0x1ee776a93b009670bab42e,0x134bcbc15974b37f57b0c7d,0x3977943f4c96b66e499a59,0x5b204f2e3e3ba23896a163,0x379ec1ae60efebe4b80104,0x23cd1c3ba8fd348aa6c9679,0x2e33cc966ac21d7390965d,0x6918bbc8260c55a2662d43,0x1ee2d513249172c551096b,0x1481b72abec3a3ea30214b0,0x69d075b587d5182caa843a,0x103a1dbf05ff186c78632e1,0x84f603bb7e8cc620409173,0x396489a458448caf185d3a,0x2ff58cb9c3dffc23c6afae,0x3964990a089d7a4d8f33f1,0x7a7b15f3889ff01a2e696c,0xb1f48e4ed7d339118c6336,0xac4cf59e36cf1d6a0232ab,0x22c2999aba9b8f79a6aa212,0x393f010f78ec58addee148,0x8b57e1343dbfc73954c20e,0x15f7960fb5229df300c756,0x160e13e0bc74f735af820a,0x17e6cf82d7472a56e8225e0,0xbd44605c49d35caead84a9,0x2fab50aeb6c283ec59b4d2,0x88edb8d0605c205bcf6d5c,0x2f005e61a4912a94a1e593,0xf197a29341c37af43ecb2a,0x14837915e435b6d726c068,0x146b145d93a0f2faa37fc9,0x692fa8e422e70c2c9c9ad8,0x8b7221a0f9531f0c109227,0x1df0d72410b1482e1d8c45,0x852fda693b4cd67f1aacfd,0xdeaa36e7301970f293f13b,0x1cb05f187c389ae233d02a7,0xf5e586b60c661f3cc0f9a0,0x163bb782c09674b2d4a077,0xbcf3ccba967cbd3555f432,0xa43706af795db6ad4014f3,0x9636791368378e8a69e937,0x94a176264209db0b7543cf,0xc91f7f49d5b2196bc7eda,0xbdd03d2fab96c71f4dbc6e,0x4286b70ed9fd7a1e1696a6e,0x1075bddac369fb77cdc1a82,0x2c7dfb977add889c0c43df,0x17723828ff27a279704472,0xc17380630c885d153ded18,0x3455f631ea16bd2902f7ed,0xaa4c2a2ef279a1d6f59cd8,0x1582f19afa055a879f5d51,0x3647539a4ce3c19939a382,0x3fdf9ac158cfd1db7272f2,0x1dc86b06b47d0e777591a54,0xb66189968d68a8750d0552,0xb796dbdbe5a62396333c4,0x12716d5f6196323d29f4701,0xca77bae0234943f8d7b2ea,0xbf383419b59f1b97dc12ec,0xe0adec57da437540bfefd2,0x397a2c975b1d3958afc0cd,0x2c0f272bceb96ea6c48a3ab,0x14c7de5699770e5fb036c2e,0x6ab3f9bc6da9e7ecb89b32,0xb53f3a241ce4e2e2f91d7,0x3e3fec4ba1e3912cd90380,0x2e3483080b7498bf027bd6,0x1dfbe0dfbd8ac162aa16a9,0x1b934a44e8616ac1c44f16,0x3634d61a75feaac8c2949d,0x2f015e4c2824c40c4be0d7,0x918cfea24e8ff8f3d21a48,0x65a20d495f1e5f1abada7a,0x378e6fda248fd9a652e6e8,0xad1b55c6a71d7b77d5d311,0x11f82b301e8db3dd7b7daa3,0x88508d12c4095ad8b780e2,0xa2cb3c016d728846b97664,0xd27b5d101a74e75bc5778d,0xb32edb9811effcbad113a,0x406bdc018567d39e3d4c7c,0x2fc6868a36767c81f2a7d0,0xe43e6f1885294ba489fd10,0x2fb3d124042c2d1487d296,0x10592f0bcbdbc3dd158f3f1,0x1e50ebb61fb2c800ec9d42,0x8a94ea8723d42b991bf933,0x13b6309a7e5c17caaa2102e,0x254e9ca4ac3637fcbeead5,0x64773106f4770045097761,0x2d1b68328087c7866c0cb8,0x1de750019c4411eefb069b,0x2efff76ceeeef7a688e6a1,0x13d7cfd3d60436fa6d82c5c,0x2fbba273a806b18536db36,0x24788da9694b34f6b7e7ae,0x243ea47d41f7a7ea363f1e,0x14c82a7c235476e169b6160,0xc4e3280a28c59a69e7b06,0x233e90760c07363e738d6bf,0x29939545b73a6025126bd95,0xb2b5a8bddfd0289813273c,0xa2e0f41a01a36025a4cb30,0x25f9996d1edb6f5a62a3d6,0x37dd7c00432f093d5738c1,0x2dfb589514b0ec5ce1f4eb,0xb72f1227a1c3eaad0ff795,0x397794562bf0da79e86f1a,0x3be37cf18b0db0e0aa6b2a,0x2926ef9e95ac8d74761d24,0x2476ecc678d75e14b3acff,0x2e34ceea41c4c1af926c39,0x384b7ea6e5c6c8dca3954e,0x5bf19fa0c807e1b86850fe,0xa8a6cfc4768dfa2e5a328a,0x38856b28dd9e3fb9fac916,0x2f84ea67ab14fe62c4002e,0x2efe8588f5730e69b27ea1,0x149611170bb929b292bbaa,0x6777ffa59b4bb99a3f5ad6,0x394924d8f1a0393edeb0db,0xa60644b728d9c3c0d70058,0xc4df429a40fcf6a9c52254,0x250b943789107074852ace,0x2fbb84ab97b7e4b00e2ca0,0x396302a2bfe15cee16180e,0x1ee62aa6f32a90cd00355f]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem accept08 : words08.all (check 8) = true := by decide +kernel
end E19MatchTwo.Palette

-- M2Palette09.lean
namespace E19MatchTwo.Palette
def words09 : List Nat := [0x13339f7fbc37f8520427007b96,0x1964ac7887acc232ecc2f8c07,0x72205bf1920dae84646a56f73,0xd423dc40d854cc0d435efb91,0x196e7caa6e74b0dcbf68b7f97,0x347889fe87fefbb36344b00f,0x1965a7732b9b69185625a062a,0x98aeef1c84355037cd583a624,0x19762bdbb0ee3123ffb61c4f9,0xf9e0edd432d56aaa64a349400,0x728927cad96564886f8824b48,0x152529f050e57b73f668afff1,0xf57fa657d6995e8c19af4926b,0x151f1074467935bb14ab97e07,0x876e1d1e739626a07e915dce1,0x11e0238c91d612fa2b13e1c76d,0x152519e9e3bd71e636db2061a1,0x5b4b095be6c11c6662f8ff797,0xd27dc09664af8729acc5cb526,0x72ac9b5c25d1009d4c6292b65,0xd519c308d5b915c3209a7a4c5,0x9881cbb300092f4fa8471664,0xd4677eed99acf401e5ba634bc,0x25348717eb211e8f278c5fdc7,0x1b41a14ad0baa4f3ad3bd9caa,0x4b29028b477ca1b1c312cbea5,0x87bf177a06c2425f610475b9,0x10a554b8f61a4a872bac2c538,0x51623f415329322e13a0441cd,0x4c2d7d485dab9c0ee7658f116,0x1fd93c515487fc41a1b83f16f,0xc48fab3f1afac5d1fcc184d6,0x1527d6ae4e3a1441d518c71be,0xafea8e57f463c7a195c5d67c6,0xeca6532c5664e92535f1de6b3,0x2bc34bb54582d27a252843f7f,0x25128df81a35d1e4b32745cbb,0x87abc94a7a91a09fc68e2ac6e,0x1475b822076754245b4757a629,0x4ab43069be95ddbb71602f2e5,0x18040358e508160d3493ec6e,0x46e734e6a4f73c2ffd88d3276,0x24e78d7ae2c5bd7a6da12200e,0xf888b74d2624b155c2887fd93,0x1964bab57ea560e7c351bdd54,0x4044ca0044af38a7babaa2a58,0xe94f2f0840b20ca0a585b0b88,0x53db5a1ca8846e5b0b9031bb0,0x8d5d161522394b619968c53e1,0x83ca25aa067de257b594b0fe4,0x1c8309891773a03357913d659,0x4dd0f0657ca155659c37bdeb0,0x90e9a37e92dbe5f22e5a2e8a,0x9c558668a2735101cde804b7,0x196f072376558f5520f1c6205,0xbf2151ac1cf8bfa08486c07ee,0xd444e0bab5e3ce18549970bf,0x1028aeb9080818c0e1fdb329d,0x4c2a1d2e85d4ede630e243fc,0x202609f8fac43b70e5d4d3737,0x10895cca34e85a1f6b573b257,0x1976ecc57646619e998afd312,0x141d1185d914e0fb5029fac50,0x10d5f7d5c663cea3cf5ebae1d,0x1527b253c9e2d3991cc68e03c,0x1967a2453c6bfaa70709c66e3,0xc9a8dbb42b27ac7215779b9be,0x14778e78a1c784103c62fbd68,0xd1165ee4000be473a64fc51fb,0x3e421b36a3240fee8f2473718,0x1924891f5975626b9fe295115,0x3331ad63ad642f40dfe1a46d4,0x3b316837afb4ed40895a39e5f,0x1527589cf2ba5afbae0b12136,0x35d1af8bf71f62b0489969797,0x192495ca979b9deb8e1d76502,0x3db8fd0e13fff5e328148b4aa,0x1adba558c14ab036b813e41eb,0x430cf28e6ad6ef2f864609bae,0x595d55597a0295f635067b9a1,0x3ae98dbfbd2020e93f68cde3f,0x2c1ad6642397c89f311e1708a,0x56d058198a4451cb64aa97e4d,0x3e16b9f3c2e3a30b7538fae2d,0x14d38eaf81a0c33f6730b0377,0x141dcbb80604ace00455b24ec,0x5d0899cbe8228a16f6631564,0x962050cbee073e40be32b9a3,0x3dbeba67ce6ae8ea43fcafb7f,0x84dc8b5db393ef28e22df055,0x10280d169ebd36838ac06d26a,0x10842e5996b1c4c9b626c0eca,0x1082bb4f100d2ae9994d629de,0x14790b60f336e8a6a0bc023f9,0x195e9cef2c6836256493129cb,0x5afb9fb217ba08a560aa2c19,0x10cbdb58d9d1a64a25c0f42c1,0x4d1a39d03144c70c3eceadb70,0x1516d3e26d3a7b160dec914fa,0x52e9cb0eeb68c21575228b6fd,0x4b21587b97ddc8fed5bff570e,0x1418c035a4c3fece3b63824eb,0x151f068809f36d77cc176f0cb,0x30d8e66b7c250fdecd9389e3a,0x5827889c15979d6abd5548a8d,0x489e4d2e89be2fa2dc4375337,0x5797c07cfbd8bf5f5565d68b0,0x2d4b476c72e2d787fe1a560fb,0x2b81e919b973b68567df1e0be,0x1c4a3d1b3114eea13a58a3f27,0x10d47dadb190de4f792716a74,0x10ddb0076775c5976fad3718f,0x18addf18c609e49aae824bda6,0x92436bec73b149366254cd784,0x15264300bc43ea9c77af50d3a,0x5d949808a2e1c190c0c32773,0x14c1fd0bbbb226444000e1b1c,0x5c210b9d2dfd0950aff6eaeb7,0x13daf292aa358d82cc6079b65,0x79b7d4774cd654849bd237a7e,0x196def9b3b90fce315ee89196,0x668df455ce45e1fd3b7792396,0x2b4e2f817b7a0dc29e5f047cc,0x117be678ec7b17252ddf2e8d7,0x35e23114e94bb65e4ce490795,0x180844c52d1031ca597c25e9a,0x2bab3f67fe59d32076d594aca,0x202b9daf4ca8a25ecf81cdb30,0x1954e68d6209acb19a6cb8884,0x1516b1453e5326fd3b4c6e075,0x151efcf57abc947d35ad44e8f,0x4ad099761feef784e86f3efab,0x152b3b8551515733f6e4fe95f,0x1477a3f4516072e18fddb1ae1,0x10d4eb92af00ac04b75a4b330,0x4cc4b982ce38de994fcaa9f00,0x11bb799fc72aeab46a7ff81ad,0xd612758dc86c646a6f966094,0x5790daf81f8546f05c2d92307,0x155728745af6bdfbe3c0b5bf8,0xc969e857377095ee977933d9,0x1964b8a7b22a2eb7737ac55dc,0x434cdfa89e20e068d65b7b383,0x196ff04de85ff781ea3a2575c,0x1094b09a33897182b82c94efe,0x2ce1ed8511fb4eac27bc72fec,0x1a362d9cd1eb004290cb7be90,0x4e35ac0d083ee71e0b7b90c98,0x914c2bd240cf7c7ac26d7c8bc,0x4dd9d4634d8fc352bcfede03a,0x510f58522998c41f4d9fb55ed,0x93eca91fb31ddbcc4b66374f,0xc78a5b69467ac4253f38e00f,0x1cf646908011b8c2d7a029216,0x3117b077885beb7703b538f71,0x18c031f716f2146abb0a8c21e,0x56b9c84602e4bf3eb5ea3c9e5,0x517f50c0ed6b933937757974,0x37465aed7f0e1646f03134600,0xed2c37967ebc8f40e554fc3d,0xfdb05a23c7c33d18d8c5be1fc,0x84ce79bdff1aacae36ce852db,0xdb1da1d0f70e97a64ba03b64,0x514102907d75ea5d5296b3c6f,0x1bf1471b0ff0c6bfd41f57b4a,0x3beda59ea1f4c8abe88f60b85,0x1214dd14cbeb13e1c8dc5281d,0x5b2c038dab364432c0f90ec51,0x1529a37c449585cf4914af173,0xd7283b1c7d30830c5fe5df307,0xf59e07ffa2dddfbadf072aab5,0x3fbb9f49f2c7b69eac0d2975e,0x13bcdde2d077efb0ba2b5d90d,0x3d3102b52a7ef55b2c9c7aa74,0x586de1c03cb8fc22356095049,0x194c86238a42f84403b0c8baa,0x428f3c09b86c7c6cfa464a8fb,0xc3be7d5f77b07668b5df9244,0x152740c037356ddfd333005cf,0x1ab354521991a37d77728dae3,0x5cf661f4a124b1c2a56571c0c,0x11e1235ec9a471b3231268eb5,0x88a77b293bd43df9aff5fa7f0,0x1475422a9c238226773da5740,0x2ecf46075469412472d166adc,0x1696f877d0f7aaac9d9e014ae,0x14f84a0a3d44202984018229c,0x3cd8f40f2090025472c79bece,0x1020df068267cc30fe36c2a3d,0x10823a92f4c225f410718d56f,0x15b25177789a35aa7334aba763,0x141b0417a70209f6ba0997128,0x190bba922a299e9992d3fd062,0x57aae9f6f35ab84c14d2559c,0x144144a8037418ad0516b1ea5,0x14f35a8bdace079763ca6d1c3,0x1696fd3b6951cccb710d305e5,0x87bf3168ff9bf3bcc50cd693,0x123c8772d15c6a1b740e8b4a7,0x1350f1fa02a117865aaa11c20,0x179a93140900cc6af5b1cd646,0x17387538ebcd09d20e57dd319,0x10766c6879b9a8fce8f914496,0x4ed31a00f71eb7e2ba80b7d7e,0x17418168fb182d1116d3fe97b,0x5cad28e81c5aecb64bb0806e,0xd97ae1688d03d25b090831e9,0x59ce5a55fdf348edc4a17157,0x2cee1d75a42a756fd98533aa9,0x17cebe7f76bee1c0e873e686,0x1012c6267881c330a9255df7e,0x1851260f61d32d108dd0a1249,0x1a6d98b5fa451076f337b38e7,0x3db93d4b1c987259d86f53cb5,0x56db5b167b876ac79daafafc8,0x9538144356e12da0bd2c00a89,0x110f9237487ba26c3cfdaac82,0x134db8de07158c3d095b0824d,0x510768d060d341d64830e65c,0x10244eea2599f207740fc569c,0x13ac342f98d78716bd55bc7cd,0x1022c6ce2b9e8a02ad23d9166,0xcb656d34217f3e577468ecbf7,0x85375cd7071918fd619d03f7,0x9c23d826fb71a5753cac70e9,0x107c2ebc2c525c051e80f2542,0x1c3789837b00a9ea52728002f,0x107949c470d6e61e2577fad11,0x2bcdd421f84ed2345ed35d879,0x12c1c0a7195347f6de72135d,0x14ca8096330fa71e12e6b6b4a,0x2bc603df19d63d84aac98a488,0x1516d2ae11a9086c5c680d461,0xd44c3fdc99c944f10b59a325,0x194df82157a5cab0a7bd1fd1f,0x14f4be6c4fba9498caf6ad77c,0x14cb06e048ab720da020f2ab1,0x28ef4bc5eab1018067ed9e947,0x95f602dce4f5dad1993cf581,0x13878f594da2485e4ad249065,0x465b3265246decd27a284db15,0x55b2e3252468d2ea2a6462675,0x1525eba02b701117c3f8ac05b,0x14bb50fecaa066c7d3321723b,0x2dd93b87769fab8d6c225e8aa,0x5471ecd7c9c9d4338d2d2b589,0x169274d1400c645c7d4a63631,0xc1d61479acd61a170fd6f8e0,0x10d53e0a7c0975d8713ce109f,0x4493aa547f3e5e225f3e1ae39,0xfcd023b646298efd1cbbc7bc5,0xcbb2142a11d3a0f2b68c6077,0x1bee2205a0f7623ccc3c28aac,0x2f45229fe2c13fcdbc0986d2d,0xc7f3ef32e1d10a2a2a3151a1,0x13005a714447493c49218c735,0x30d9754ebd3b6b5f54fc5e744,0x14bde67555fdf5c48bd00857d,0x14ce4659420b568f18f59e5bb,0x184b1d6d88509baa3ab7044d0,0x1bf926c744bdc6679ec21af1a,0x4bc779cec192d3c1e1c9fadc,0x84f49bbeedacc0dfd3c6539e,0xf5fb3458ddcf7b5abed02fbc,0x40752a6f03ac885bda2249414,0x13fc50a7bb3ba9ff91a94b34b,0x14602d730ae63a475f13f5b46,0x7786422a4a3b0ae1b6876d73a,0xc8e23fc4617533f1c84198f2,0x28bdec8426051537d675dbfff,0x10d7834b855899f7a6503d4b6,0x1028a835f271a7fd40c3b0a9f,0x141dcb9e3824975005874595a,0x14b3115eb1cf47328184cf3be,0x4abdd51b92c849eb5ab33c50f,0x1b2dfb36510227dc3de7e20b4,0x108473f9ebb5c24a3f2cb292f,0x92f64d6f1b26523b7463425f,0x15266e0eda6a4e1f2c8b24ed0,0x95fccd7ad0b71b63d013b0bd,0x285e5096f65cfac03cbb26c60,0x10d133d3785c7b255a92689c2,0x3f21a19b9814ec9165af580fd,0xd44b68b824374a9a88b49d23,0x8fa15849678fbd20b8261c64,0x92eb5d3cb36b23a0058e08f7,0x472d3e9455a79fc722e843265,0x111dbbb19b422848946b750c5,0x90ef3bed4957b14b3f8f3dfe,0x57f2d7e4a1777b18904487bcd,0x5dff0a4c9be3c69123a6188af,0xd52b68b4e976b266563e8456,0xd463a6cdbd323d5359a41d73,0x4325996e0ad936a4b698ca5f4,0xd91a6bf54a45b446d0c33af76,0x3e0fa130f02c6f4b1f25db95f,0x4b42f2a38909e8f19310a667,0x543421f296e06b64802dd59c3,0x14bb87a80af554a3c51a94ed7,0x6d860fffea70755f3c6dbad80,0x3f5bb77bab10f17b21a8e3ef9,0x14c9dcad2faa2bbcdc3da5a40,0x4aa35dc45503aa8664260322a,0x6b645f775d63a404c0c3823c0,0x54443405c10a4dffdd83523c0,0x7f5be7c413f28e692738bc89a,0x9179874b2c562ac66fcfa7642,0x63e69623bd89c889d5241d67a,0x151f038839ab3848d374720af,0x1503be8dd737dea2e8b7963c9,0x3dccda3177d04047d68d26d12,0x24c10b6ab69b7ab0203c11d3c,0x150e810f672b67dcc6780a052,0x13be0e4f485bd2e13c1aaa38b,0x14c028cb73d6946da348bf0a1,0x10d5ff0ef655c46ee1cb30c05,0x447c9a82b170efd08bcb5e38e,0x5884c86c8fda5d25c52ec51e4,0x6bb6179ed21845780a663cba2,0xc943f06a875868f0b58899ac,0x2cf16a280c41cf7a67dd412be,0x72eb46de9a1cdf00f3a3d6e17,0x14d8774b99fc3f8b98eb2d7a7,0x52d7d9ec90f4778e9a16728c9,0x2d8f261bc485966b5982e398b,0x4f1411bff531d60c08373e853,0x3191d497ade71878ff44eb820,0x9400925eea8379aa3278505e,0x2858138d926779b86a1d2b35f,0x10285feb2e2b971fa1d49cc28,0x4c8acf07c1a6436889ae307e5,0x27b38af4a26bdef7bc7aced79,0x1516d29bf0f17acd5870aa48f,0x11186bcbdc6fa93de3ea63ecb,0x1082aaced92379fc2cf550f71,0x3b6317c72d4a154e637b8344a,0x53f291288bd5cd9ab3fec93ce,0x1195d753179d3512e5319409e,0x45e8c341f791fb3cbfaa7cef1,0x14163c7449a2898e5a38ec3d5,0x5c88eea3beb0719c4559c6af,0x10832218070285d07d746757e,0x1d0440fdfbd064574d5ac6a6d,0x9dea1ea8aef87a2701172ffc,0x57791e482028bce3a80620ed,0x1086f9494fb55177bc365c40f,0xc366e2fa2da9be71f9f61fbd,0xe5a5e08f732e6db9e779c032,0x149259ce07d67e20951df0427,0x14c1f36b0cb246550b8fd40c0,0x1529b1ca6d8b396e75fd1d5bf,0x10279b76c7de4428f6592d766,0x1232704bf909a728cb17d7dac,0x64fcf1c684bdda657d39edca0,0x2ecfa56bcc74fd3ef29bfea9c,0x19541d60706d9e5f847ab6d73,0x50b6970885a23a335a9e78469,0xd3be0b57c01e71e40813a0e9,0x141bbb0c97cbca1ee0ee49a2d,0x487def51a42f6bed5764905fe,0xd9106a67df833d61f036cb30,0x7918a10bc6c924c91049e08f0,0x56f456acac4982ffd4a6e3d8,0xcbf66359953727c2b2fcfeec,0xd3ca7cc06b22905ff3f42d62,0xd3c8d3b59711d8c3c2783a0f,0x47356f86c0f1df8dd4834f727,0x1977fac2331f2644c1de5a1d9,0xda38ebe7892b61ef100ecca,0x2de374ceca1e62d71447afdac,0xbfa4f1968e68436b236cc59,0xc68e3637b854a2742fd0e65,0x15404591ed70947c4ebb61a85,0x14d2e84a209374a5250310508,0x154042d3d64000502c353045c,0x19938b588d08692104919b916,0xf2603247f1a44d76ef432db5,0x2bb61d422f35a4f0e29ff1c54,0x4212d8d997e31254815436f93,0x10775976a37ea05673dc9631f,0x3d9180a344abca8254602a3ee,0x10ef40a83f12bf550f3e44089,0x19778b043b1b71be3cba9ccba,0x152717251d5d2c317a64d1f78,0x195595a6a5ee44c3797975fd9,0x14e2c105eca9a273bf0f277e5,0x1548aae0d53183b5963bee8f1,0x52967060e8bea1d938c651ec6,0x11e024d8e42911b88ab73f2a8,0x15dbc356c7be22fa105f30df1,0x35b2daef19c5f0a7f25b8cce1,0x1073a6a251bc72d500031422f,0xa179f33ced1494288a140ee1,0x12a6fba96dc1fe0aece618b38,0xd42d9c481298969d1796debe,0x3f4afa7ed3afdf43158c24c2c,0xdfaa69a01dfdb192e74e442a,0x2d31a92a5547e000f2276bd74,0xe437507e76254755d4c6b5e7,0x33288cf09371190cd64cc48ff,0x2b5928ad3c6d2f74b571ce046,0x1516b7e444cabe4d1405d5fa8,0x2eefe7fcf563402410043c8ad,0x1087ec5279dcfbe732882a10c,0x146fb693d3be60d40cc2742cd,0x3136a4528a0ca2ae97780899b,0xd3df80a616c3439fc4288265,0x24c767902b028543a4d537b04,0x172932d579494d0ee201e5b05,0x1026e9a766221a6e7d146178b,0x2d08986d513294ca81a4683cd,0x10dc624bd747d481f1444984f,0x150564813b96ff2dc06b7866a,0x1b250aeeeb6b4fcf09dc28f65,0x1475939ee357667d272a0ec37,0xca5eb2b70615c2d8a7684d7c,0x6e1029d9d60c61860df667f12,0x146f2a0decb10c3e17990c564,0x6cf606ee95c942e674effbd3f,0x24bfcf16f068f6ec2ed646608,0x2f4e2552e27ef94b3dc97feb7,0x2782bbee6bcfd5beee314f46e,0x1976ecc8d723e21190f0c6f02,0x56cbed09db9f2cb1d97274a5,0x1477b32ef94f2490848ffc269,0x1013c3ad75e5543947b2d073e,0x102894ee2349cd67b0b78ab60,0x1976ee59f23b45eed92a04835,0x2d1b855fc2de724ea238f2883,0x123c206fcd8032611150677a4,0x162cd6b5a32c9a19a842fe1ab,0x146075283c4cd5a25108b7e11,0x14c2929475675442d6c021fbe,0x54034fbece71ea882da80a383,0x1a89f40b4c59a77306d84543f,0x102be056181de447f648075d9,0xca3975636631b24549769e01,0x1073d0ce16e712eaa93ce98a8,0x2cef355650c5b302219054fd9,0x917573c73af8df004cbe9afd,0x10ada676f9fc3f29a056053fd,0x140e86794f6edbd062cf283c6,0xd3926efcb4f8e573d132745f,0xc8b9209a11e1d047d07d34c8,0x141d11a21a7ffc02ab1fce4e1,0x487c69b87fc3d8262d1d10c41,0x1404c526da27ced986f5c37da,0x4e91a200bf8924e5be461a414,0x1678ae738a23360559732b30,0x14ca9ccd2b0e22afe30e93c91,0x5197630d8e24d8b2ab16ca26,0x1ca4760ab7cf6c07347e3737c,0x51f7ff278b3d35401761b8f2,0x524a1b030e87334714d58d54,0x961aa24ee72bf6c055619f3d,0x152b3b9286279323c32c0a237,0x14c5964ae582c7c7a1f0415a1,0x14f223845b9278577ad881407,0x93519db135993874293acc5d,0x31dd8c72978acb9e2f4ace735,0x360e89e99719e57987ce70082,0x12bb8a2e8efdf97786eb17b8e,0x1933e6e0540650d13e0e603ff,0x14c228a9484621fc66bcba5cb,0x13b8e614ef9da434f861d0b29,0x1526ab77fdfd0a82dcda226c5,0x18c266a53307a1757bbc639eb,0x10ac3560c09ab9a143d71c718,0x100e59397e59be7d3d55172ee,0xd6ec01dba21e385d5ab1c14f,0x9296a155209abbda25e5ff01,0x196e997f93c27dc1d83653fa8,0x508820790fceea05fa00dc462,0x1054b474f6db371f5d557a45a,0x14fdb70ed45b8c86dd48d4da6,0x140700111557ad0960f4a8fe6,0x91de7dfe0ecce7c4f7b9a231,0x151f1090d6ff8a3e26ea384ec,0x14899e962ef318f0102fa14cb,0x184d388bb8ec7452a074eaebf,0x13b95b56256b85620239af702,0xd3d38301a5f7a62e2671ebaa,0x196e7ff17f0d7372f8a31d25a,0x14c783c96b9bf176ea0e9bbd0,0x35b1349be1b3071968cd44a90,0x10dae177da0b9412fda41ae40,0x11f0351228605c82080ee62e1,0x4b761ce178868e98e99ae1b3a,0x18af465e177b4a9308a41ee54,0x1026a20007559aa4735237865,0x16e49c818e1c04d9c120580f5,0x18aec7b8657bbc3455f5a27c4,0x119b0dbbf61edeca8d142d7d7,0x1242e4298c618852d31b3b401,0x1c7122d17fc8a140087d6fd70,0x10ce47f7e64c8972639b355a9,0x994ca0f772b369c1fdd0f09f1,0x9c54cff4e87f9000577ea8e6,0x1516a0124a1ac8ea5e2937a91,0x10208787d9db2abdc83487e3b,0x152b2468d8f544203b532ac7c,0x126601b9a4d46d8350d182cf3,0x57837fb434a00e51b88333bc,0x134c67102a17538872049ac7,0x1081e9b43e8f65ecade445cb8,0x196d0b67ad0b112b15b33e5bd]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem accept09 : words09.all (check 9) = true := by decide +kernel
end E19MatchTwo.Palette

-- M2Palette10.lean
namespace E19MatchTwo.Palette
def words10 : List Nat := [0xb44a6da7b89355069f743efbe15,0x757f8e6d33a328ac7af0b4ded0c,0x1740298c89d9f222ba9da0c5a84,0xb2bb9289848f5d4940f070f7a36,0x955a5bdd45a257d2dd5d62dae6c,0x932a3a313e2b3c3579d3682f91e,0x59fd9a1c1bc2b4d50c27a5d1ab7,0x95413e9b079fbcbea916a941d58,0xb44be7aab4d7b546ff407855695,0x1ed8b3c14b9305d2e8bd6d4dc260,0xb24187b3c1ee0901bbf279231f8,0xb46e73ed19c2781558b6d4c69d8,0x95c40eb648f68dd6269ebbf1126,0x93caa3d4cad2d571cf45bc98dce,0xad17cf5e14e656bcbab4836cf47,0x1a2de5de167c585cbae0c54c4f2a,0xa57537963e05bc20925aa8d175d,0x149655bd679be4ccd92f31c76be5,0x5f71f85d656d2a5a2c9276c2fe5,0xb4641f702e80c503f17c8182eda,0x295434ab2d29e959d742f8e5d42,0xb412c815a06b9fccc19fdf5c7aa,0x21ef05444fe936102231543f589e,0x90ddd9bc1c9a766a11ade99dfa7,0xdc1264c0e75adbf996e64554989,0x1759f1d46bf7eba6ac326fcbcfa,0x7757edb8745bd3ca12c085ca75f,0x14f0d72e3883b7a527be06ee03b6,0x778d6be7c3742f90a43d6c5bb1d,0xe27c98358c89ae4f96fe94a1123,0xfe98a9205e899184009f4aab457,0x57a93583bc93c4ea75c22237bae,0x8bb4c4adf922c6f70914024b490,0xc006fd578d107e97aec6edd15dc,0x79342ff2ad456a88e9627196326,0x27b483468243dae3123769cd4435,0xaca2d6f70bd34cbe4e356454bb6,0x1f6b1370f57691f5ec5dd1eefbfc,0x86c4fbda7373d27f052546a7191,0x1f5c5c0c41643e0b25ed88923179,0x120d9c3b041b6d46228e3bab637d,0x87b97d897c32daf9075073fa543,0x3b39295fa09fbe4295f19234a7f0,0x2c7ed22ed44744c4f6ff4cbde18f,0x4e125b81aed3be9040d478631ab,0x404714243ae709833056f48bf19,0x5460845c0632c97ed4c6a56852c7,0x43f069430803715879a2cd8066ad,0x56f699a22a0dee5ce48ba697926,0x596197c5595dd703e5a65908ba1,0x1d251ea0606503c1830d1027004c,0x187e5d8fc4a35f7fa97e99fb922a,0x8e8f7b1ed07185caa9786f5cc10,0x2017f26ba2d34896f727b3f2771e,0x13d9b41377c4e6dfabd0a684acff,0x1a94675a51a849ade8be5e46f05f,0x6c8c5216bbac682d36e3aa73624,0xe4877b863c1eabae306765cc827,0xa2da3abea49279630a8412e4c0f,0x5fb44c9a27ce9b865863d6a1d05,0x35cee1d91f46a4b4a256330db2d,0x6d11a0abb3a46b1337fc29179fd,0x7c7461322b89cfbca5db7c76b6e,0x90e2d2275970e87e32a358b997e,0x402b3e829e7484f104c643f1ffd,0x7c3bfd8369ac655c57bf0481fbb,0x73e3971960c1c9cea15b05e69c3,0x20401697a1169fc6cf9efee73ce8,0x1cc9b7e31cf0e3daf89c8f9e3d86,0x1b319c44e307fcec279787e60de3,0xb44a1ea368aee15b9768b12890a,0xa17a366d0101f279b47e7fac9d4,0x340efb1e1a3e73062fbb859bec8f,0x9584d44f581ffae5b3b5953d03e,0x40a4cd1b0b62b1eb23e99e58a1b,0x932e6c96c31455310d624e2ba28,0x7886a079cc06f9bbcde50b66464,0x9b3a4651d65bd7706e711899385,0x9b3d8a3e2e6c37f3bef068a3328,0x20cb68c84ac32e63429b4ee08d60,0xd82cd7998e95dee56a2428747ad,0x4f1e4597d4c2b2ee37e97d89571,0xb1c1d473e8e3a1ceadccd2f316e,0x3fb8cc743f051d825505bb4f92d,0x11dd2ea499f8fc7f5eafefaf84e3,0x7bff0c2e091f1a64823fd4bf404,0x36b5f5bf631384544f650024a36c,0x36b7f7cea1a0f3cb095f36f157e0,0xaa629f84b26766d849070d75e50,0x4d0df44a24758421cfeb0f08aba,0x12db05a15eb3d1dd2ca492991fb2,0x936d5aad3be11390b445b2075c0,0xb1864d0d4f62328122aba1dfe66,0xcc7318199f81eeaf722612f5cec,0xafa01070e906c1be88810afffde,0x5e0f1eaacf6db91ae143e405461,0xade1738767feb043cc5ef957e1,0x9077c883a9ed838b0cdc8f298e9,0xb48e8461e6f38f4ba1dc9246dc3,0x239bcc325eee2d1e924635e7b91,0x34666c1a0846a7a043349fe7cefa,0x93d6503021d74e6ee5ab0e727e4,0x8d8958deea2aa3327835bc1a7e8,0x5611570a1646921679733c0e693,0x9328ec5977d51b113f12267db7d,0xe40489034d5909591baa8121cba,0xdc7cfac900c8278b068e6978e08,0xb55f124e875625fb3ef72aae148,0x86c0fc0a8f875be0df8acc5cb23,0x87f2949e7e11242d10af96db4ad,0xaa516466556c8e1d34726f704d1,0x780be860f3091e08def256d9c0b,0x1bddd95a4122234a44a681008880,0x6a08eb29b3d7904f1a337ff0617,0x418c2e3c55c586e88649010d429,0x596198573d5b14e88f2aaf32683,0x775016f834bf60a693fac5f8064,0x1e1272454ae8c263a91430afdbc9,0x1f594f37c9b898e70ad16c4b5e36,0x1bdeb30e6c96802aaad19263bee9,0x1cf94cdf2ad465243c5b90a4194c,0x1ae12e5a6a4bbe6a21f1d5b47775,0x1fc263a09bd3af06225168e691f7,0x21a82a67045d9de469204955c2f,0xcffcdf8b04729de04bfcd81b98b,0x1099d8dc4433091f2cd177a1c75c,0x4043faa028e4268909b5b966958,0x9581739dcd0f1d56eab476cad2e,0x21358f94ce1c8d015f9366498311,0x8eb9b5c8b86c4e0b733b56892fa,0x259ff2b194789e04ffafb3b3c5cb,0x16a9f331e000ce54d94635e574bf,0xa4332544f6ec3810a6bb1af4a8d,0xa21c1eef1254bcdda418fe4cbc2,0xb483ee225ba83c788bc79215556,0x2762565086bcf3858099d26e7db,0x957ef5f2f1e801028359360e368,0x78416ac87a7a95ed66acfb0ee40,0xa29433b7c89cbead591c9df225c,0xe79218fd6864b046b7c512acadb,0xe20b221a1616ab3865d256a5fda,0x22439ba2b5a97cd6e795ed905a6,0x78c0df5d1d8265b357a4af10973,0x9b03c72b869899b8afada56c937,0x26d1fc6588aba4e5bca0f3b9f07,0x7a0dce34328fa1b1b5dc1180dff,0x93ab06fd2bed62637c8a592041b,0xe90b74ce3d25d06f17e5e186bc1,0x79fd4f0a6963d0cddf02f2bb667,0x79b0368cf426528c5668bab1f0a,0x90fd8ea4670ca7007977d886fd1,0x5ddf2cfc1bec81c182145103233,0x9509bdc6069794b8910843bacd4,0xe87bf9f9f2a893144333bae90a3,0xac70e5adf9d60c64a3f54daf9f5,0x9f5d6b39c7f71e837650140aeed,0x9fd2d4ddb097882a204ce0eb70b,0x59400fd3467abe5fdfffcbf029e,0x932b0985e5b6ed940910e2cbd57,0x5698a4c95f303cb2c6ae916ce59,0x6fef9dabb381442e5d04c6b8ca7,0x8b815c25cf2d33d86c5e7df0c44,0x97962217e60c0062d29d237da86,0x8e7e5b3c8569e5199ec42fd1706,0x1af839e3d9c967e693887b14407d,0x91110f2775d05df6dcf715c4c3f,0x7767fb62a705aa068cafd58df42,0xac5c5a67e0665ce194c554be998,0xde247f2ca8c42ff7561aaf3ed29,0x1d852d1d4bcbdb6fdee5ef876b95,0xd22ca3155e1c5682d4561f7c83a,0x93609320c4a765d80ac38c8d688,0xa4e5314d2363eec28459d16bf7b,0x185c685da324b17245826b737dcd,0x1505071d317f11bf5bf7ccb83298,0x969fc923ae97fb48b263814292d,0x3a046523c4bacafa31f3412fec2,0xac4f59c17567dc583150a728511,0x605228a63c1d861c0f5cc557684,0x7961b831f1b8e53afbde007a70e,0x11e125084ad523a5ba28ec03aeba,0x90ddd362eeabfe6835c57f720cf,0xa519571fbce1de313c9cab19fe1,0x92ff58391133f6aa13ec84558a4,0xa2d00dc51215e50332a94956e84,0xb1c1fd0e8e4b96c17d677fdf142,0x427b32f95f4e2794e1d64363923,0x23b8873fd8cabe1b81a3f632be0c,0x95af7536dacbbabdf6c7da46625,0x56a186e7a7a8147a9e8e33c32af,0x8fe0020abf8505509a5998b5f2b,0x95093b8fe7d80e40bc773f1eb7e,0x92ed6e8451dffbb711ad620e2af,0x954be5ae66d2329bd69d4dbf7d9,0x8e5b6b014facd5cfe869698976d,0x5a223febb9e96f7dcba75cc7bf4,0x3c017fe6ae2c04b9d967c263455,0x23949d7aa84c4f4fc411448e186,0x8e3952d50c8181a4952db6397ae,0x8b973d9378feef058f2a50b06db,0x8bda8c5e02eb23064ae93199f4a,0x25e2766d9dab0303c605e7b5a369,0xabc4b356c80cf680958094f18af,0x1406b5237366da015e17ea91057b,0x3bc02c1cde8b1defcd42e17548a,0x9622425b90894804b6ef9c2afa5,0x932dff8d280b685b4e3660b965f,0x5e128981155f40d427b4583a7b0,0x41d5467ca3f2a683e59daeb8339,0x3b19055d1ac2343fd8407ce1c19,0x76b75e1981261d735a7b1b18b75,0x7c747996c27d0100b07f3c39e27,0x900223329e931e64447d88cf6ab,0x276d6669897616766a2374d467c,0x7256e4b95cbbaa5f333d8995310,0x8e9ddda5f29c9c005827feabafd,0x729534a1fb1f54f7c056e8afa0,0x977669d6adbd53ddd3e58537886,0x5ddd095d598120fda36de2d3231,0x2736ccb2310bb5ea45fff3e46a8,0x6f8f31abc8e6011ec986c473eae,0x187edd7ebb39785ef79b7b85dfe9,0x9490a2f0fa33b4675a21bd90947,0x74a2e70d666d717a700399cc6cc,0x54ebe8bc1db056a591c75db08e,0x57f7a740b1ecd44a2e9ba2b96c,0x8c0ec2a4d70bfecba3d2d17f5ec,0x568ec4b520db8beb7a7f7767c1b,0x5e276ac4a5171f69c33258ff111,0x839780c9efaf16f8080e792dff2,0x5e128506f429b308eadfdfed0af,0x775ee23f4c47320573c16ff5b5b,0x6ccccaa49c854a333c459f580f2,0xb4a39d753b06503a9320b06df08,0x8fedf06ce608c9cd0d4a700af66,0x95efd077edf9aadc44f97a8a631,0x8e3d067a15b72ba50c855065c5d,0x306caaae0c8b645b2fc078a5a8e3,0x584b1a07fb7fdaed9c521b67a18,0x239f47ae8f1d43156945376ac0a,0x5db0496240543eb63481ac33636,0x745e0c34a8f9b625f9a458637c8,0x537f87f1df35823c858a5f9c54f,0x903e176c309df0608afe045a1f8,0x4071ac77d9eb026c612b50450cc,0x3b66e37d1bbef24f9d4af0558a3,0x59e1adcfee9574cd839b1d1df5c,0x95d5b1cb16385865b3ab602b8e3,0xac51fbb66481f7dbe7d7562d6db,0x8bd33a52abe62d8be47088aea94,0x275dab9b77fb97f23bb0f95fea0,0xb418689a387066a0b9d3597ecc0,0x5a8d9ad25f53a4b732fdc48aaa5,0x92f86293feae090a421e81dc74f,0x92edb5e01ee607bf15ab88f2fec,0x176905a27574614d86af1114b8dd,0x29292da7866af961a6709f22382,0x3cb962c8f04147fcdcf7b818d0f,0x15012c16bfd77bd34e1ac4de66b7,0x7cb23ab3681be76e44e58c9fcf1,0x560f2b30b7dc25e2ca2bed4e403,0x6dbfd71864f2a31311966c22053,0xa90aa84a607656978b335d99cc5,0x7ca72167f5de831a5c222476cdc,0x9421bb0d4dd2f24364dea5f80e5,0x775ab370442c96c6ae53b7c83eb,0x5434df3cf4c7cbc063955b306cc,0xa23ec4edb4632c9f90063b0f5ec,0x56f448ff40dcd3b4e10282003ba]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem accept10 : words10.all (check 10) = true := by decide +kernel
end E19MatchTwo.Palette

-- M2Palette11.lean
namespace E19MatchTwo.Palette
def words11 : List Nat := [0x3f67e031b4be5c732d3f59ddbe4b74,0x3709d02d6d68d7b330d9d7e694a260,0x2a0c2a9aecd5d409e856ae28d59d80,0x482995af87bb714a99e9a2ae278b1e,0x3f2bb431b1e1417981164665e944f0,0x7035102054cf627aef7e2b582a31c,0x358a95bf80ad01c6bfbfdfa182d8f6,0x41d779e0e3d9dce001144373833437,0x70b004e7d64a6a2147f07ec2456a03,0x320eda54165c62c4eea2e216126d79,0x344c917d8327a09f20faf9ae7a1368,0x37222d1bee346e9d3436c1a47d48eb,0x2e22d7a392717f95b4cdbfb0d1153b,0x497cbb7da8fd89d879807fec1b6890,0x8264dc85349a69e2ad44b24fbdb090,0x6631d7bd9abd65153c26e88d9d3b97,0x34cd16bc8441d4de505220ffcbd9dd,0x426f1ea32d2b35fc0bfb328bc364b9,0xee17e3bf9bc312822c5bd5157cf72,0x424136c5914923c6c5384a4fa4ed81,0x40314f4c9bb03ebb485be22856e629,0x427073f010da850c199bb0d91a6efe,0x1cf0b0dd1180cc58d5a408ee529e1e,0x371383c53396c0cd93bc2c7489d042,0x42daa70d0df35861ac97d8fd474329,0x4c8b3fe6185729e396ccaffe233478,0x425760710ed2890987f725f7cb0a74,0x1d7de0e1dab0af1b55d77fceee36bc,0x1c3a0a0ed2ef1aa3b5fd6b245e229c,0x40802afd571b1f1194e8915fd4d40a,0x2762df4217698857dfcfe0fee94a99,0x30857daa358c52589da3c641784bd5,0x35072869ebf7e0a077a95ff3277b9a,0x6e14ee8babd5c5e0265ffbd73ff0a1,0x3448066c19bf0ecb902d9dfb8ca592,0x4d844d20b34729740a1b62cd7b6bac,0x3eaea95178aa7970330facc0893a9a,0x4a4590ddaf7e06aabb26c58eaf8b22]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem accept11 : words11.all (check 11) = true := by decide +kernel
end E19MatchTwo.Palette

-- M2Palette12.lean
namespace E19MatchTwo.Palette
def words12 : List Nat := [0x1d72561f828a82151b5d2a12417ca5794,0x9540161d7aaae4df7ac00e75060e23b1,0x1088e8199dee38759bf7c11ae4add1cf4,0x1b61df6158fa947bf19ad51cfa0b14195,0x1d780f2c1d94bab56086ff2cb9d8737b7,0x1ca11dd29a0b6565e36b044b328c04dcd]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem accept12 : words12.all (check 12) = true := by decide +kernel
end E19MatchTwo.Palette

-- M2Palette13.lean
namespace E19MatchTwo.Palette
def words13 : List Nat := [0x11e39e189e182ffd4eebe0f785e92fc54c91,0xa28788faf9d149629fcc42830e34e0f688a]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem accept13 : words13.all (check 13) = true := by decide +kernel
end E19MatchTwo.Palette

-- M2PaletteBind00.lean
namespace E19MatchTwo.Palette
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem states00_decode : E19MatchTwo.states00.toList = words00.map (E19Data.stateWord 0) := by decide +kernel
end E19MatchTwo.Palette

-- M2PaletteBind01.lean
namespace E19MatchTwo.Palette
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem states01_decode : E19MatchTwo.states01.toList = words01.map (E19Data.stateWord 1) := by decide +kernel
end E19MatchTwo.Palette

-- M2PaletteBind02.lean
namespace E19MatchTwo.Palette
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem states02_decode : E19MatchTwo.states02.toList = words02.map (E19Data.stateWord 2) := by decide +kernel
end E19MatchTwo.Palette

-- M2PaletteBind03.lean
namespace E19MatchTwo.Palette
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem states03_decode : E19MatchTwo.states03.toList = words03.map (E19Data.stateWord 3) := by decide +kernel
end E19MatchTwo.Palette

-- M2PaletteBind04.lean
namespace E19MatchTwo.Palette
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem states04_decode : E19MatchTwo.states04.toList = words04.map (E19Data.stateWord 4) := by decide +kernel
end E19MatchTwo.Palette

-- M2PaletteBind05.lean
namespace E19MatchTwo.Palette
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem states05_decode : E19MatchTwo.states05.toList = words05.map (E19Data.stateWord 5) := by decide +kernel
end E19MatchTwo.Palette

-- M2PaletteBind06.lean
namespace E19MatchTwo.Palette
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem states06_decode : E19MatchTwo.states06.toList = words06.map (E19Data.stateWord 6) := by decide +kernel
end E19MatchTwo.Palette

-- M2PaletteBind07.lean
namespace E19MatchTwo.Palette
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem states07_decode : E19MatchTwo.states07.toList = words07.map (E19Data.stateWord 7) := by decide +kernel
end E19MatchTwo.Palette

-- M2PaletteBind08.lean
namespace E19MatchTwo.Palette
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem states08_decode : E19MatchTwo.states08.toList = words08.map (E19Data.stateWord 8) := by decide +kernel
end E19MatchTwo.Palette

-- M2PaletteBind09.lean
namespace E19MatchTwo.Palette
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem states09_decode : E19MatchTwo.states09.toList = words09.map (E19Data.stateWord 9) := by decide +kernel
end E19MatchTwo.Palette

-- M2PaletteBind10.lean
namespace E19MatchTwo.Palette
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem states10_decode : E19MatchTwo.states10.toList = words10.map (E19Data.stateWord 10) := by decide +kernel
end E19MatchTwo.Palette

-- M2PaletteBind11.lean
namespace E19MatchTwo.Palette
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem states11_decode : E19MatchTwo.states11.toList = words11.map (E19Data.stateWord 11) := by decide +kernel
end E19MatchTwo.Palette

-- M2PaletteBind12.lean
namespace E19MatchTwo.Palette
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem states12_decode : E19MatchTwo.states12.toList = words12.map (E19Data.stateWord 12) := by decide +kernel
end E19MatchTwo.Palette

-- M2PaletteBind13.lean
namespace E19MatchTwo.Palette
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem states13_decode : E19MatchTwo.states13.toList = words13.map (E19Data.stateWord 13) := by decide +kernel
end E19MatchTwo.Palette

-- M2Label0.lean
namespace E19MatchTwo.Palette
open EFL11.MaskPalette
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem label0_valid : limbEdgeOK label0 edge0 = true ∧
    diag0 = selfMask label0 ∧ orderOK label0 = true := by decide +kernel
end E19MatchTwo.Palette

-- M2Label1.lean
namespace E19MatchTwo.Palette
open EFL11.MaskPalette
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem label1_valid : limbEdgeOK label1 edge1 = true ∧
    diag1 = selfMask label1 ∧ orderOK label1 = true := by decide +kernel
end E19MatchTwo.Palette

-- M2Label2.lean
namespace E19MatchTwo.Palette
open EFL11.MaskPalette
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem label2_valid : limbEdgeOK label2 edge2 = true ∧
    diag2 = selfMask label2 ∧ orderOK label2 = true := by decide +kernel
end E19MatchTwo.Palette

-- M2Label3.lean
namespace E19MatchTwo.Palette
open EFL11.MaskPalette
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem label3_valid : limbEdgeOK label3 edge3 = true ∧
    diag3 = selfMask label3 ∧ orderOK label3 = true := by decide +kernel
end E19MatchTwo.Palette

-- M2Label4.lean
namespace E19MatchTwo.Palette
open EFL11.MaskPalette
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem label4_valid : limbEdgeOK label4 edge4 = true ∧
    diag4 = selfMask label4 ∧ orderOK label4 = true := by decide +kernel
end E19MatchTwo.Palette

-- M2Label5.lean
namespace E19MatchTwo.Palette
open EFL11.MaskPalette
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem label5_valid : limbEdgeOK label5 edge5 = true ∧
    diag5 = selfMask label5 ∧ orderOK label5 = true := by decide +kernel
end E19MatchTwo.Palette

-- M2Label6.lean
namespace E19MatchTwo.Palette
open EFL11.MaskPalette
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem label6_valid : limbEdgeOK label6 edge6 = true ∧
    diag6 = selfMask label6 ∧ orderOK label6 = true := by decide +kernel
end E19MatchTwo.Palette

-- M2Label7.lean
namespace E19MatchTwo.Palette
open EFL11.MaskPalette
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem label7_valid : limbEdgeOK label7 edge7 = true ∧
    diag7 = selfMask label7 ∧ orderOK label7 = true := by decide +kernel
end E19MatchTwo.Palette

-- M2Label8.lean
namespace E19MatchTwo.Palette
open EFL11.MaskPalette
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem label8_valid : limbEdgeOK label8 edge8 = true ∧
    diag8 = selfMask label8 ∧ orderOK label8 = true := by decide +kernel
end E19MatchTwo.Palette

-- M2Label9.lean
namespace E19MatchTwo.Palette
open EFL11.MaskPalette
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem label9_valid : limbEdgeOK label9 edge9 = true ∧
    diag9 = selfMask label9 ∧ orderOK label9 = true := by decide +kernel
end E19MatchTwo.Palette

-- M2Label10.lean
namespace E19MatchTwo.Palette
open EFL11.MaskPalette
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem label10_valid : limbEdgeOK label10 edge10 = true ∧
    diag10 = selfMask label10 ∧ orderOK label10 = true := by decide +kernel
end E19MatchTwo.Palette

-- M2Label11.lean
namespace E19MatchTwo.Palette
open EFL11.MaskPalette
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem label11_valid : limbEdgeOK label11 edge11 = true ∧
    diag11 = selfMask label11 ∧ orderOK label11 = true := by decide +kernel
end E19MatchTwo.Palette

-- M2Label12.lean
namespace E19MatchTwo.Palette
open EFL11.MaskPalette
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem label12_valid : limbEdgeOK label12 edge12 = true ∧
    diag12 = selfMask label12 ∧ orderOK label12 = true := by decide +kernel
end E19MatchTwo.Palette

-- M2Label13.lean
namespace E19MatchTwo.Palette
open EFL11.MaskPalette
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem label13_valid : limbEdgeOK label13 edge13 = true ∧
    diag13 = selfMask label13 ∧ orderOK label13 = true := by decide +kernel
end E19MatchTwo.Palette

-- M2Label14.lean
namespace E19MatchTwo.Palette
open EFL11.MaskPalette
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem label14_valid : limbEdgeOK label14 edge14 = true ∧
    diag14 = selfMask label14 ∧ orderOK label14 = true := by decide +kernel
end E19MatchTwo.Palette

-- M2Label15.lean
namespace E19MatchTwo.Palette
open EFL11.MaskPalette
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem label15_valid : limbEdgeOK label15 edge15 = true ∧
    diag15 = selfMask label15 ∧ orderOK label15 = true := by decide +kernel
end E19MatchTwo.Palette

-- M2Label16.lean
namespace E19MatchTwo.Palette
open EFL11.MaskPalette
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem label16_valid : limbEdgeOK label16 edge16 = true ∧
    diag16 = selfMask label16 ∧ orderOK label16 = true := by decide +kernel
end E19MatchTwo.Palette

-- M2Label17.lean
namespace E19MatchTwo.Palette
open EFL11.MaskPalette
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem label17_valid : limbEdgeOK label17 edge17 = true ∧
    diag17 = selfMask label17 ∧ orderOK label17 = true := by decide +kernel
end E19MatchTwo.Palette

-- M2Label18.lean
namespace E19MatchTwo.Palette
open EFL11.MaskPalette
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem label18_valid : limbEdgeOK label18 edge18 = true ∧
    diag18 = selfMask label18 ∧ orderOK label18 = true := by decide +kernel
end E19MatchTwo.Palette

-- M2Label21.lean
namespace E19MatchTwo.Palette
open EFL11.MaskPalette
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem label21_valid : limbEdgeOK label21 edge21 = true ∧
    diag21 = selfMask label21 ∧ orderOK label21 = true := by decide +kernel
end E19MatchTwo.Palette

-- M2Label23.lean
namespace E19MatchTwo.Palette
open EFL11.MaskPalette
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem label23_valid : limbEdgeOK label23 edge23 = true ∧
    diag23 = selfMask label23 ∧ orderOK label23 = true := by decide +kernel
end E19MatchTwo.Palette

-- M2Label25.lean
namespace E19MatchTwo.Palette
open EFL11.MaskPalette
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem label25_valid : limbEdgeOK label25 edge25 = true ∧
    diag25 = selfMask label25 ∧ orderOK label25 = true := by decide +kernel
end E19MatchTwo.Palette

-- M2Label26.lean
namespace E19MatchTwo.Palette
open EFL11.MaskPalette
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem label26_valid : limbEdgeOK label26 edge26 = true ∧
    diag26 = selfMask label26 ∧ orderOK label26 = true := by decide +kernel
end E19MatchTwo.Palette

-- M2Label27.lean
namespace E19MatchTwo.Palette
open EFL11.MaskPalette
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem label27_valid : limbEdgeOK label27 edge27 = true ∧
    diag27 = selfMask label27 ∧ orderOK label27 = true := by decide +kernel
end E19MatchTwo.Palette

-- M2Label30.lean
namespace E19MatchTwo.Palette
open EFL11.MaskPalette
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem label30_valid : limbEdgeOK label30 edge30 = true ∧
    diag30 = selfMask label30 ∧ orderOK label30 = true := by decide +kernel
end E19MatchTwo.Palette

-- M2Label31.lean
namespace E19MatchTwo.Palette
open EFL11.MaskPalette
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem label31_valid : limbEdgeOK label31 edge31 = true ∧
    diag31 = selfMask label31 ∧ orderOK label31 = true := by decide +kernel
end E19MatchTwo.Palette

-- M2Label32.lean
namespace E19MatchTwo.Palette
open EFL11.MaskPalette
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem label32_valid : limbEdgeOK label32 edge32 = true ∧
    diag32 = selfMask label32 ∧ orderOK label32 = true := by decide +kernel
end E19MatchTwo.Palette

-- M2Label39.lean
namespace E19MatchTwo.Palette
open EFL11.MaskPalette
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem label39_valid : limbEdgeOK label39 edge39 = true ∧
    diag39 = selfMask label39 ∧ orderOK label39 = true := by decide +kernel
end E19MatchTwo.Palette

-- M2Label45.lean
namespace E19MatchTwo.Palette
open EFL11.MaskPalette
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem label45_valid : limbEdgeOK label45 edge45 = true ∧
    diag45 = selfMask label45 ∧ orderOK label45 = true := by decide +kernel
end E19MatchTwo.Palette

-- M2Label46.lean
namespace E19MatchTwo.Palette
open EFL11.MaskPalette
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem label46_valid : limbEdgeOK label46 edge46 = true ∧
    diag46 = selfMask label46 ∧ orderOK label46 = true := by decide +kernel
end E19MatchTwo.Palette

-- M2PaletteSemantics.lean
namespace E19MatchTwo.Palette
open EFL11.Cyclic EFL11.PaletteCheck EFL11.MaskPalette
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem base_valid : limbUseOK base = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem flags_valid : validBits = EFL11.MaskCore.bits labelIds := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem cache_valid (i : Nat) (h : i ∈ labelIds) : limbEdgeOK (labelAt i) (edgeAt i) = true ∧
    diagAt i = selfMask (labelAt i) ∧ orderOK (labelAt i) = true := by
  simp only [labelIds,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact label0_valid
  · exact label1_valid
  · exact label2_valid
  · exact label3_valid
  · exact label4_valid
  · exact label5_valid
  · exact label6_valid
  · exact label7_valid
  · exact label8_valid
  · exact label9_valid
  · exact label10_valid
  · exact label11_valid
  · exact label12_valid
  · exact label13_valid
  · exact label14_valid
  · exact label15_valid
  · exact label16_valid
  · exact label17_valid
  · exact label18_valid
  · exact label21_valid
  · exact label23_valid
  · exact label25_valid
  · exact label26_valid
  · exact label27_valid
  · exact label30_valid
  · exact label31_valid
  · exact label32_valid
  · exact label39_valid
  · exact label45_valid
  · exact label46_valid
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem word_valid (d w : Nat) (h : check d w = true) : hasPalette (decodeState (E19Data.stateWord d w)) := by
  let high := w / 165^d
  let p := high / 11^d
  change (validBits.testBit p && E19Limb.loop base (edgeAt p) d w high 0 (diagAt p)) = true at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨flag,accept⟩ := h
  rw [flags_valid] at flag
  obtain ⟨he,hd,ho⟩ := cache_valid p ((EFL11.MaskCore.bits_spec _ _).mp flag)
  exact limb_palette base (edgeAt p) (diagAt p) d w high (labelAt p) base_valid he hd ho accept
end E19MatchTwo.Palette

-- M2Colors.lean
namespace E19MatchTwo
open EFL11.Cyclic EFL11.PaletteCheck Palette
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem colorLayer (d : Nat) (a : Array E19Enum.State) (ws : List Nat)
    (decoded : a.toList = ws.map (E19Data.stateWord d)) (ok : ws.all (check d) = true) :
    ∀ s ∈ a, hasPalette (decodeState s) := by
  intro s hs
  have hm := Array.mem_toList_iff.mpr hs
  rw [decoded] at hm
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hm
  exact word_valid d w (List.all_eq_true.mp ok w hw)
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem allPalettes : (d : Nat) → ∀ s ∈ table d, hasPalette (decodeState s)
  | 0 => colorLayer 0 states00 words00 states00_decode accept00
  | 1 => colorLayer 1 states01 words01 states01_decode accept01
  | 2 => colorLayer 2 states02 words02 states02_decode accept02
  | 3 => colorLayer 3 states03 words03 states03_decode accept03
  | 4 => colorLayer 4 states04 words04 states04_decode accept04
  | 5 => colorLayer 5 states05 words05 states05_decode accept05
  | 6 => colorLayer 6 states06 words06 states06_decode accept06
  | 7 => colorLayer 7 states07 words07 states07_decode accept07
  | 8 => colorLayer 8 states08 words08 states08_decode accept08
  | 9 => colorLayer 9 states09 words09 states09_decode accept09
  | 10 => colorLayer 10 states10 words10 states10_decode accept10
  | 11 => colorLayer 11 states11 words11 states11_decode accept11
  | 12 => colorLayer 12 states12 words12 states12_decode accept12
  | 13 => colorLayer 13 states13 words13 states13_decode accept13
  | _ + 14 => by simp [table]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem colors (d j : Nat) (s : E19Enum.State) (h : (table d)[j]? = some s) :
    EFL11.Cyclic.hasPalette (EFL11.PaletteCheck.decodeState s) :=
  allPalettes d s (Array.mem_iff_getElem?.mpr ⟨j,h⟩)
end E19MatchTwo
end

/- GeoConditional -/
section
namespace E19MatchTwo
open E19Enum EFL11.Cyclic EFL11.PaletteCheck EFL11.CodeBridge

private theorem noThree_candidate {s : State} {t : Nat} (bounds : ∀ a ∈ s, a < 165)
    (ht : t < 165) (good : noThree (insert (decodeBlock t) (decodeState s))) :
    (∀ a ∈ s, ∀ b ∈ s, apart a b = true → apart t a = true → apart t b = true → False) := by
  intro a ha b hb ab ta tb
  have member : ∀ x ∈ s, decodeBlock x ∈ decodeState s := by
    intro x hx
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)
  exact good ⟨_,Finset.mem_insert_self _ _,_,Finset.mem_insert_of_mem (member _ ha),_,
    Finset.mem_insert_of_mem (member _ hb),disjoint_of_apart ht (bounds _ ha) ta,
    disjoint_of_apart ht (bounds _ hb) tb,disjoint_of_apart (bounds _ ha) (bounds _ hb) ab⟩

abbrev GeoCheckedDirect : Prop := ∀ (d j t : Nat) (s : State), (table d)[j]? = some s →
  t < 165 → (Geo.movable s).testBit t = true → ∃ w, accept (table (d+1)) s t w = true

theorem represent_noThree_geo (direct : GeoCheckedDirect) (P : Finset Block) (packed : packing P) (good : noThree P) :
    ∃ p : Point ≃ Point, listed table (relabel p P) := by
  classical
  apply EFL11.Intersecting.hereditary_cover noThree (fun h h' => noThree_mono h h')
    noThree_relabel (listed table) _ _ P packed good
  · exact ⟨0,0,[],by decide +kernel,by simp,by simp [decodeState,system]⟩
  · intro Q listedQ E absent packedChild goodChild
    obtain ⟨d,j,s,row,bounds,rfl⟩ := listedQ
    obtain ⟨i,hi,decoded⟩ := encode_block (packedChild.1 E (by simp))
    have compatible : ∀ F ∈ decodeState s, (F ∩ decodeBlock i).card ≤ 1 := by
      intro F hF
      rw [decoded]
      exact packedChild.2 F (Finset.mem_insert_of_mem hF) E (Finset.mem_insert_self E _)
        (fun eq => absent (eq ▸ hF))
    have legal := allowed_from_disjoint hi bounds compatible
    have child : noThree (insert (decodeBlock i) (decodeState s)) := by
      simpa only [decoded] using goodChild
    have allowedMove := Geo.eligible_of_state s bounds i hi legal (noThree_candidate bounds hi child)
    obtain ⟨w,hw⟩ := direct d j i s row hi allowedMove
    obtain ⟨p,q,per,next⟩ := semanticImage bounds hi child hw
    obtain ⟨e,action⟩ := permutation_exists p per
    have extended : ∀ l ∈ i :: s, l < 165 := by
      intro l hl
      rcases List.mem_cons.mp hl with rfl | h
      · exact hi
      · exact bounds l h
    obtain ⟨newBounds,mapped⟩ := decode_list_image p e action (i::s) extended
    refine ⟨e,d+1,q,_,next,newBounds,?_⟩
    simpa only [decode_cons,decoded] using mapped

theorem all_no_three_have_palette_geo (direct : GeoCheckedDirect) (P : Finset Block) (packed : packing P) (good : noThree P) :
    hasPalette P := by
  obtain ⟨p,d,j,s,row,_,mapped⟩ := represent_noThree_geo direct P packed good
  apply palette_pullback p P
  rw [← mapped]
  exact colors d j s row

theorem color_all_families_geo (direct : GeoCheckedDirect) (L : Finset Block) (low : ∀ E ∈ L, 2 ≤ E.card)
    (linear : ∀ E ∈ L, ∀ B ∈ L, E ≠ B → (E ∩ B).card ≤ 1)
    (rank : ∀ E ∈ L, E.card ≤ 3) (good : noThree (triples L)) :
    ∃ c : L → Point, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B :=
  palette_completes L low linear (all_no_three_have_palette_geo direct _ (extracted_packing L linear rank) good)

end E19MatchTwo
end

/- RankedNumerical -/
section
namespace E19MatchTwo.Direct
open E19Enum


set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def coordinateWord : Nat := 0xa98a97a87987a96a86986a76976876a95a85985a75975875a65965865765a94a84984a74974874a64964864764a54954854754654a93a83983a73973873a63963863763a53953853753653a43943843743643543a92a82982a72972872a62962862762a52952852752652a42942842742642542a32932832732632532432a91a81981a71971871a61961861761a51951851751651a41941841741641541a31931831731631531431a21921821721621521421321a90a80980a70970870a60960860760a50950850750650a40940840740640540a30930830730630530430a20920820720620520420320a10910810710610510410310210

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def packedCoordinate (i : Nat) : Triple :=
  let n := coordinateWord >>> (12*i)
  (n%16, (n>>>4)%16, (n>>>8)%16)

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem coordinate_checked : (List.range 165).all
    (fun i => decide (packedCoordinate i = rawDecode i)) = true := by
  set_option maxRecDepth 200000 in set_option maxHeartbeats 0 in decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def coordinate (i : Nat) : Triple := if i < 165 then packedCoordinate i else rawDecode i

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem coordinate_eq (i : Nat) : coordinate i = rawDecode i := by
  by_cases h : i < 165
  · exact (if_pos h).trans (of_decide_eq_true (List.all_eq_true.mp coordinate_checked i (List.mem_range.mpr h)))
  · exact if_neg h

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def nibble (w i : Nat) : Nat := if i < 11 then (w >>> (10+4*i))%16 else 11

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem nibble_eq (w i : Nat) : nibble w i = label (pointPerm w) i := by
  by_cases hi : i < 11 <;> simp [nibble, label, pointPerm, hi]

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def packedImage (w i : Nat) : Nat :=
  let (a,b,c) := coordinate i
  idOf (nibble w a) (nibble w b) (nibble w c)

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem packedImage_eq (w i : Nat) : packedImage w i = rawImage (pointPerm w) i := by
  simp only [packedImage,rawImage,coordinate_eq,nibble_eq]

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def covered : List Nat → Nat
  | [] => 0
  | v::xs => 2^v ||| covered xs

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem covered_bit (xs : List Nat) (i : Nat) :
    (covered xs).testBit i = true ↔ i ∈ xs := by
  induction xs with
  | nil => simp [covered]
  | cons a xs ih =>
    simp only [covered,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons]
    exact or_congr eq_comm Iff.rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def packedPerm (w : Nat) : Bool := decide ((covered (pointPerm w) &&& 2047) = 2047)

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem packedPerm_sound (w : Nat) (h : packedPerm w = true) : permutationOK (pointPerm w) = true := by
  have full := of_decide_eq_true h
  simp only [permutationOK,Bool.and_eq_true]
  constructor
  · simp [pointPerm]
  · apply List.all_eq_true.mpr
    intro i hi
    have small : (2047 : Nat).testBit i = true := by
      have all : (List.range 11).all (fun j => (2047 : Nat).testBit j) = true := by decide
      exact List.all_eq_true.mp all i hi
    have containsBit := congrArg (fun n : Nat => n.testBit i) full
    change (covered (pointPerm w) &&& 2047).testBit i = (2047 : Nat).testBit i at containsBit
    simp only [Nat.testBit_and,small,Bool.and_true] at containsBit
    exact List.contains_iff_mem.mpr ((covered_bit _ _).mp containsBit)

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def bytes : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, w => (w%256) :: bytes k (w>>>8)

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def packedRow (table width index : Nat) : State :=
  bytes width (table >>> (8*width*index))

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def fastLiteral (table width count : Nat) (s : State) (t w : Nat) : Bool :=
  let j := targetRow w
  (packedPerm w && decide (j < count)) &&
    decide (packedRow table width j = sorted ((t::s).map (packedImage w)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem fastLiteral_sound (table width count : Nat) (next : Array State)
    (allRows : next.toList = (List.range count).map (packedRow table width))
    (s : State) (t w : Nat) (h : fastLiteral table width count s t w = true) :
    literal next s t w = true := by
  simp only [fastLiteral,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨perm,lt⟩,images⟩ := h
  have observed := congrArg (fun ls : List State => ls[targetRow w]?) allRows
  have row : next[targetRow w]? = some (packedRow table width (targetRow w)) := by
    simpa [List.getElem?_eq_getElem,lt] using observed
  have eqn : packedImage w = rawImage (pointPerm w) := funext (packedImage_eq w)
  rw [eqn] at images
  simp only [literal,Bool.and_eq_true,beq_iff_eq]
  exact ⟨packedPerm_sound w perm, row.trans (congrArg some images)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def st00 : Nat := 0x0
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem st00_ok : states00.toList = (List.range 1).map (packedRow st00 0) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def st01 : Nat := 0xa4
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem st01_ok : states01.toList = (List.range 1).map (packedRow st01 1) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def st02 : Nat := 0xa49ca491
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem st02_ok : states02.toList = (List.range 2).map (packedRow st02 2) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def st03 : Nat := 0xa19f91a49d85a19f84a49c6d
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem st03_ok : states03.toList = (List.range 4).map (packedRow st03 3) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def st04 : Nat := 0xa39e9991a29c9286a19f9184a19f8373a49c9571a39e956ea1a085559b968d54a49c8454a19f91519f847d31a19f842d
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem st04_ok : states04.toList = (List.range 12).map (packedRow st04 4) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def st05 : Nat := 0xa2a096928ea29c988886a49b968977a09b968e75a39e999171a19a928771a29c9286719f958e7d63a19f89765fa49b8c765e9e968a7c58a39e998757a39b988955a19f918455a49c958a52a39b988952a39e999151a18a795f3c9f988c7833a1928780329b96828032a39e957132a496897c30a49b967130a1a088742fa19f91842d9b997068059e959056059b988f550591887a66049b96735d02
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem st05_ok : states05.toList = (List.range 31).map (packedRow st05 5) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def st06 : Nat := 0x9f9c9a958d829f9c9890837ca09b968d8277a09b968e7572a2a0928c7670a29c9a928e6fa19f84746e63a1a0978f7961a29c94907f60a19f8784745ea09b96847f5da29e9186815c9c9a95887f5ca39f9887775ca39b93867f5ba19f9a8d7a58a1a088837657a39f98836e57a2a096928e56a39b988986559e968b828155a2928e877755a1918f8976559c9590887655a29c9a928e549d9988837f54a2a096928e51a49b96897751a39b847a6251a292907d66459e9a8c7c6344a39b8e7a61449f938e7d6743a19f907e61429c978b7960429b96907a603fa191907a603fa39f98725f3da0968b7f643ca296897f643ca49c957b5d3ca39b987a5c3ca29c98795c3c9e918f6f60399f918c7060389b988c776535a0918e7c6135a1a088746135a19f9a8d7a34978b79715e34a29e91907733a49d95897733a19a92877133a19f918671339f958d827f32a19d9a8f7a32a39b938e7732a2a0969271329c9a958871328e8780745e32a19f97907a2fa49c958a762ea39e9991712ea2a096928e2da29287775c2da08e7d67441e9c9779603f1aa49b7d613d189b997d5b3c139d928c5f38119f916f5c44099e958c736c07a2988c7a6407a29a8e7b6307a49b8c765e07a395887a58079c928b746b069b9682716b06a3918e7a6006a39b89766006a39b98895606a09b968456069b98827069059b96826f6905a0988c7c6405a29c8e796103a19f91755b02a39b987a5802a0968d825501
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem st06_ok : states06.toList = (List.range 89).map (packedRow st06 6) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def st07 : Nat := 0x9f9c9a958e8d82a1a097928f8776a197928f877b76a39b9989837f73a1a0928d77716ba2a0928c76706aa39e998a7471679f9793907f6f679e9d9990766f67a398918b797165a395938e797263a2969289817063a19f84746e6c63a19f87857a755f9b98978c7a705ea39f98918b7a5c9f9c9a958e7e599d998b89797458a19f9a8d8975579c9a95887f5c579f9c98978b8255a09b968d827755a2a09688775c55a1a097888580549f9c9a8d847f54a19f97939070549c988883816b54a2a096928e6f539b9689848069539b999689706953a1a097928f8752a29c94907f6051a19f97907a60519b96898062514e9f9a89837f694b9f988c7858574ba39289765b544b9f988c7862514ba3918e7a60514ba39e877660514ba39588857f65479f968e756f6547a199837b706447a39589767064479f9c98907e6746a19d88857a60439b9897705a534298978b796351429c978b79605142a19d9384816b41a39b9485806a41a39b9889806241a19d9386816b3fa19f938d81623fa19d939080623fa29e9a8a7d5f3fa19f9793815d3fa09b9785806a3ea097928e80683e9e9d9a8480683e9f9793907f673ea39f93867f673e9e9d9a8f7d603e9f978e827d6c3ba19f97896d6c3b9c9a9588716a3ba2a0988c735d3ba49388837c683a9c98908874673aa1a099827e5d3aa29489847d6c39a29c9285726c39a29c9484716c39a19d99896d6c399f978c82816a39a0998d827d6a399c959088766a39a29c9485726a39a39b9485726a39a2a09682726a39a39b9386716a39a29c9a8a6d6a39a39e958a775c39a2a09688775c39a1a0998d735c39a29c9490765b39a0928d857f67389d9988837f67389b9689847e6a37a39388837f67379d9988837a6736a39b938f776a35a2a09688776a359f95938e7d6335a19f97907a6035a2a096928e5635a29c9a928e5435a1a09788858034a0988c7c6d6434a2988c7a6d643491908b79603a34a2a096928e7833a39e99918b7133a2a0928c767033a3988a786d6b339e998d7d6d6633a1a08579745d339b968981755b339e968b828155339d9988837f5433a39f9882725433a39f918e775133a2a096887771329c9a95887157329d9988837f5432a39b98897252329f9c9a8d847f319c988874716b319b988c7a6d6b31a1928780765c31a192897e765b319c988883805631a29e9690847830a2a096928e6f309b99837b706830a39e99918b7b2e9f9c9a958d822da29c989088742da19f9a8d7a582da19f89765f412d9f958e7d6547219c9790806a4a20a1939080694a20a19d9080624920a29c907f6646209d9390806a4b1fa0998e7e68481f9a92877f684b1ca29e838166461c9c9788816b441ca39487806a441ca29e918162411ca39b947f60411c9c978a806a451ba0978c8064451ba2968a8165441b9b96907f65441ba29c948160401ba0928e7d67451a95938d7f684819a098837d674819a19f97815d4918918c8a7c644418a29e9681664118a19d9a80644018a29c94816a3f18a19f976e6141169f958d736c40169a9588786a4016918f8c7a6a45159e918f6f6744159b9a827d6a40159b9a847d654015a1a0926f6140159c9a95885c3a15938883806a4c14928d89766a4b14a393886d6a4b149b938d716a44149f918c706744149e968280674014a1998a786c4511a0928c7c6a4511a3988979674311a39f918e623a11a39b93866a39119e968a7c583a10a192878152400f9c958f715e390f9c95816e584e0ea193878052400e928d7b6d6a4b0d9b99827d553f0d9b97847d533e0d9b99837a543f0c9b9689755d4e09a19a847a634009a199857a633f099f958d827f32099d9988837f3109a39b938f7f6208a19d9390806008a29e96907b6008a29e9185815d08a29e968a775c08a49388837d67079f95938e7d63079c9a95887f5c07a29c92867f5c07a2a09692715b07a19190887556079e958c82786b069c928b74716b069d9988837c6a06a19d9390806206a39b9386805c069c9a95887f5c06a39b93867f5c06a29c9a8a755c06a29c9485815b06a2a096928e5606a39b93867155069b9782726a2d06a097928f7f6805a0928d857f6705a39889796d67059e9d9a8f7d6005827d7969603f059b978f756f65049e978f756f6304a2a096927f5c02a29c9a927f5a02a2a096928e51019f958d82553a00
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem st07_ok : states07.toList = (List.range 224).map (packedRow st07 7) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def st08 : Nat := 0x9e9d9a8c8480746ea2a09188857d756aa29c9890887b7462a495938878716862a19d88857a756c5fa2a08c867f73645fa2a088857f74685ea19f9a898378755d98978b897d795e5d9f9c9a958e7e6e58a2a096928e877756a29c989088745e569f9c9a958e8d82559b998e8a837e7355a296928e877a6c559e9a958c8a8069539e9d9a958c805d53a099968d887f6352a1a0998d85796352a1a097928f877651a09b8d847d736251a197928f877b6151a29e96867b5c55509b9689848169554ea29c9485815d554e9c99907f74665b4d9e9a8f7d75665a4d9f9c9a8e755a574d9e9a8f837d66554da1a099877261554d9c95948e815d554d9e96948b815d554da09b988c775d554d9f9c9890775a554d9e969490805b544da09b968f7f62514d9f97938e7c726c4c9e9d998b76726c4c9e9d9990765a574b9e9a8f837e66564ba39e99837b5d564b9f9c98907e62514b9c9a958e7972694aa19991907a70694a9c9a958f7f6e694a9e9996907c6e694aa49287857d67574996928e87816b5449a1928785816b54499b988c82816b5449a39287857f6b5449a19a9287716b5449a098918b7d5c5548a398918b7a5c554898978c8a81796b47a395948e7a726b47a19793907b706b47a296928981706a4798978f8c81796647a399938e7c726647a19993907e706647a496948d795b564798978b8a8165554799968d8881655547a197938f7b5c5547a395948f7a5c5547a1a0998d765955479a958d89806a53479f9a8c847f6953479f9a8d847f685347a29a8a847f68534798978f8981675347a098978c805b5347a29694907f5b53479f9897907d5b5347a395948f7f6551479b998e7d6e665f45a08e877d75645f45a08c887f74675e45a1a08784795f56459b998e8a7d5f5345a0918c887c766a44a19f916f59525044a39f8e8678766742a39f89867f7467429f9c98908b7e6242a39889796f6762429a8b897d79696042a29a8e8a7d795f42a19d8f8981755f42a19d99907a705f429c988883816b5442a1a08883766b54429e958f6f66554c429d938479746b5a41a19a9188756f65409d998e827974673e938b8a7d796a5f3c9c988a7974675c3c9b968e8a7a60543ca497938c887c663b9e999690877c663ba29c9a8e8379663ba29c9a928e6f663ba19f97939070633b9f988c7a6758473b9f9c988b867e6c3a9f9c9a958e72693aa39f958e8773613aa2a0969287716a399f97907f655a44389e9a958c8a806937a099968d887f6336a1a0998d85796336a39f958e877a61369f9c98908b7e5e36a39f95938e87563697928f877c766635a09b968f776f6a349f95938e7d6d6334a29e9a8c7b705f34a1a0978f79765a349e9d9a8f7d755a34a09b988c86805434a29e9a8c847b5434a2938c746e6a48349b9689847e6a3734a1a097928f877633a39b9989837f7333a29e96907b7062339b97938f756f5933a39f98918b715333a2a096928e7851339d9988837f6738339d9988837a6736339f958d827f7862329e968b8173594d32a1a0928d71623b32a2a0928c70613a329f9793907f5a38329f9c988d77706c319d9988837c736a31a29e96907b7062319e9d9996907057319c98908874564f31a193908874564f3195938e8a7d534f3195938e7d6e6b4a319c9888837e6b3931a39e99837b5c3931a39e998a745c3931a39e998a83563931999690877f643731a19f9789756f6c309d9692907f6f6b30a395938f7b6f6a30a098978f7c6e683098978f8981786730a19f9a89837e5530a19f9793906f5530a399938b8a7f54309d999690887f5430a19f9a8d847a54309692908b7a554d30a29c9890887b742fa2a0988c8874532f998c887f74634a2fa1a097928f87762e97928f877c76662e95948d888078612ea39588786d65462e9f9c9a958e8d822da1a097928f87762da39f98918b7a5c2d9f9c9a958e7e592da1a09785805d482da1a088858069462da495938c7963412da19f9793815d3f2da1a0928580693e2da097928f7f683e2da19d9a8980603e2d9e9d9a8f7d603e2da19f9772653c2d2ca19d867a6051502ba39b8a7761514f2aa39b93775d3f2d2aa29c9a795d3c2d2a9e968a756f6c4f29918f897669554e289f958986816a4d28a39289765b544e279f988974726c4d279e998a74716c4d279e968a77706c4d279f9c8676706c4d279e9a8a74716b4d279d9a8975726b4c279390887569564c279e9a837b5d554c279f9a89745d554c279e9d907760514c27929087746a3a342793908874564f312798948c6e6b544b25988c828066544b2596948f7f6f694924a1977b755b3e3024a197847b553e3024a39589765b38302498978c88816b4a23a19a898480694a23a39588765c554923a0958c76706a4823a3958976706a482399968e8a816948239993907e706848239897907b70684823989790806e684823a3988f776f6548239f988c82563931239f95827f68402d23a49588786d6849219a918b897f684820998b827f6853491f9f8e877d7565451f978b897d64524e1ea08c887f74614b1e98978b797168491e978b897d796a451e9c978b79716a451e9b978c7a706a451ea49588787168451ea2a08e867d63441ea19d89755b56431ea19f89765b54431e998b897f6853431ea1888380544a2f1ea1979388816b471da395938e8066471d9e9a958c8066471d9e9d998b8168451d9e95948d816b4c1c9e9d9586816b4c1c9e95948f81694c1ca09b988680694c1c9f9c988681694b1ca29689786d64441b9c9779603f2d2c1a9e9996907e664b199e9a958c80694a199c988a7974674018918c8a7c64442d18a19d9386706c4f17a09587857f6b4d179e958a857d6b4d17a09888837d6b4d17a09b9883716b4d17a096928e6f6b4d17a1a092856f6b4d179c998a837f6c4b179f978e87766c4b179e96948f6f6c4b179f9c98866f6c4b179e9a8a847d694b17a0998e8776694b179f9c988671694b179e96949070694b179f9c9a8e6d694b17a1a09788766b4117a096928e7c694117a09b968e75694117a49b938c756941179f9c9a8e74674117a29c9a8a756a4017a19489847e6c4f16a19789847b6c4f16a19d9386706c4f16a29c9484726c4e169c9a8d847b6b4e16a3958885786a49169891908b79684916a19f9789756c4116a19d928f776c4016a29c9485726c4e15a0928d857d6a4b15a3958885786a491595938e8781684815a29e96867b6c40159f9c989077693e159e96948b726c4f149e96948d706c4f149c9a8d847b6b4e149f9c9a8472694e149e968a84816b4d149c9a8a847f6b4d149e9a8c847b6b4d14a09b9886716b4d149e969490706b4d149e978a85806c4b149e9d9985726c4b149e998a8581694b149d9988837f674214a09b968e776b4114a1a09788766b41149f9c9a847f694114a1a0978f76643d14a09b988c866b3b149e9d9a8c846b3b14a098978872684b13a497938a70684b13a3998a837f674913a398948f6f6749139d9a8e83806848139a958c8a806a4713999690887e6a471398978f8981674713a098978f71674713a39b988f83653a13a39f98918b5c3a13a2a0988c885f3712a39f98918b653a11a2a096928e633a11a3988a7a6d674f109d9a8e7d6d644f10a3948b7971614f10a1948d7a755c4f10a1978a7a755c4f10a19d938671554f10a19d929076514f10a1a0928d76514f10a39b948472564e10a395938f7b514e109e968b8281554710a1a09788755c3b109e998d7d6d66500f9b968981755b4e0f9c9a958871574e0f9e99857e70634c0f9b98898381554c0f9d9988837f544b0fa3988b796d63490fa39588857855490fa398918b7951490f9e968b828155470f9f95938e7d51470f9d9988837f54420fa29c9476705d500ea19d93867057500ea19d938f7751500ea19a8a7a6d694f0ea394897c765d4f0ea39b948572564f0e9b9689756f6c4e0e9c9a958871574e0e9b96898481544e0e9b98898380564c0e9d9988837f544b0e9d9988837f54420ea19f9a8d6d653b0ea1a09788765d3b0e9c9a847e71644e0da0978b79765d4e0d9f9a8d7a745b4e0da096928f6f574e0da39f93846f574e0d9f9793906f554e0da096928f7e514e0d9f9c9a8d75514e0d9b99907670654c0d9d9a8e7a6d6b4b0d9f9a8974726a4b0d9f9a8d7a755c4b0d9f96907a775b4b0da099918e72564b0d9f9c9a8472564b0da49d938671554b0d9e9d999076514b0da39f9887775c390d9e9d9985815b380d9e978f756f67470c938c887f74664b0b988b897d7764470b9b978c7a706a420b9d99897974673c0aa1a09792725c4f09a39b988f837a3309a39b988f837a3009a2a096928e6f30099e9594907d706908a09b988c77706908a1979390888063089f9c9a8e837c5708a29e968a77706c07a2a0928c76706a079f9c988b86816907a398918b79716507a1a09188756f6107a39f958e87765e07a39f98918b7a5c07a39f98918b6e5607a2988c7a646235079b988974706c31079c988b796d6c3107a2a09692715b2d07a2a09692877f5c069b98948d746e5b06a292907d655146069b9689756c5b3a069b97847b6f6a30069d9988837c6a2d069f958d82786a2d06a2a09686795c2d069f9c98907770690596928b89786d690597928f877b6d68059d9983795b544e059c9888746b5c3a059d9988836a543905a0988c7c646235059e9a847e716332059d9988837c6a2d05a29894907d70630498918c795b564d0496928b7a695c39049e978f756f6333049b978f756f653204a39f958e877a6103a29c9890887b5f03a2a08c887f745e03a39e958f877b52039d9588806f6130039f9c98978b825501a1a097928f875201a0968d8278623900a2a096928e563500a29c9a928e5435009d998883554c16009d99888368381600
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem st08_ok : states08.toList = (List.range 439).map (packedRow st08 8) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def st09 : Nat := 0xa2a0918c8479766a5d9c989088837c736b569b98978c827b706b549f9c98908b7e736251a29a8e8a7974685e519f958d897d776a5e509f958e8d7a77685e509f9c958e827e6256509e9d958f8c775e56509c9a928b746e6b5c4e9b99968d898166554e99938c887f786c5f4b9f9a8e877d75655f4b9e9d9684806f5e5d4ba39289837f78615b4ba487847974675e4c4a9996908b7f7b696548a2938c8881756a6346a08b857d756a634846a098918b7d5c554846a2928c8a7f776c6345a1948d8981756b6345a19f8d898175636245a29e8c8681786660459b998e8d7d7b6c5e45a09b8f8c7f77695e45a39f958e867a635745a19f9790847a635745a39e958f877b6256459f9c958e86816953459f938b7f6e685850439b96867b6f69595242a18f897e75665f5042a48c8a7a7769604b42a39f98877771675e419e9d998c816d675e41a39b98898073625a41a19d938480746c5941a19d938481746b5941a39b938e8074625941a09b988c8073695841a19f97938170635841a19d928f837a776c40a39e99918b7b585640a0978e80736858483ea19f9a78716558443ea49b947571615a4c3d9b94907d756a5a453da29e9a7b706858433d9c98978f8179665a3ca29c98907977665a3c9f9c988d817c62593c9f9c9a958e7e5d533c9c988a7c71645f503ca0988d807d5f59483c9c988a7c71645f3c3b9b968a7a756a5a3c3ba1a087847974615d3a9c988b8a79746c583aa4938b8a797468583aa197928f877b61513a9f9c9a958d82716a399e958c828178615b399d9988837f73675d389f95938c7f6c633f38a39889867c64523e37a19f8d85817363603598978b897d796c5e35a2a096928e877756359c9897908b795e5635a2969490887f635235a1a0978f8579635235a19d9a8984806f5e349d988f8c8174644234a1a08f857e75634234a2a08e867d75634234a39e8f877c776142349c9a928b746e6a4034a1a097928f785c3a349e9d9996907c5936349e968b81756e6358339e9d9a958f827d57339b998e8a837e735533a1a097928f87765133969490887f786b4d3399968e8a81796947339d998e827974673e339c988b8a81795f3c33a29a928e877d663b338e87867b74695e393397928f877c766635339f958d827f78625132a29888837d736550329f918b897d7561503295938c887f786c463298978c88817c65423297928f877c7b6d6a319d998c8279745b4e319d998b8279746a40319e96948d7c716c4f3098978f897c7b6c4c309e99968b8a7e6c3a309e9996908b7b693a3095888578776a693530a1938f8779776c4d2fa19490887a746b4d2f9e969490806e694b2fa39887867c7a6b4a2fa19a8f897974694a2f9e96908b8073694a2fa398948b78726b492fa3988f877c7766492fa19a8d88807466492f98978c8a81786b482fa098978c78726b482fa1948d8981756b472fa199938d88786c3b2fa098978c88786b3b2fa19f9a898478693b2fa29c98908874663b2fa19f9a8d8975633b2fa2a0918c88766a392fa09b988c868073692ea2a096928e8777562e95938c887f786c462ea39588857f7865462ea49d8b857a7764432ea39f8e837a7767422ea1998d8981795f422ea19d8f8581795f422ea19d998981705f422ea19f9a8d7a705f422e9f9c9a958e7e6e582da29c9890887b62432da0928774706961412da09188756f6961412da19f898478765f412d9b98978c7a705e412da19f938671693b322c9d958976726b4e312c9f978b7a726a45312c9e978b7b766b40312c9e998d7c7b6140312c9e9d998b765c3b312c9e9d998b85573a312ca19f93867e5c39312ca0968b867e64564f2aa097928c7c5d564f2aa09b968d775b564f2aa0958c76706447342aa2a0928c70613a322aa0928c7670674d302a9692908b7a554d302a9c988b8a80625650299e968b8a80625650299f9c988b775d5650299e969080665b4638299f9c98906f623b32299e99907e615a4a39289e979080665b4538289e998d7c7b614034289e9d998b765d3b33289e9d99906f613b32289b999076706a4931289e998b7b766c413128a09b9886716b3b31289e9d9a95805d402d28a0998d887d61574e279f9c9a8d755c574e27a39188857a60544e279d9988837f5e3833279c98908874564f31279c9888837e6b3931279b99968e7a726c4d26999690877f64574d269e9a958c805d534d269b98978f7a5c574c269a928e878069564c26989790878064564c269e978b85816b534c26a3958f7f6554463d269e968f8167594638269c958f816a5a463726a1999390795a383426a19a9189805d38322696928f7e6e6c4e31269a958978726b4e31269a958c7a726b483126a29e9a8c73573f31269a928b897d6b3b3126979390887c6a3b3126a39388867c6a3b3126a495938c795d3b3126a1938786816b393126a2938786816a393126999390877e6a393126a19a8f827e65393126a19993908757393126999690887e6a373126a199938d815b3731269a918e7d726b4b3026a3938f7f6f674630269a958e877d6b3b3026999690877f673b30269f988d7c77635c502596948f877f6757502599968e8a7c635750259f98918d7c5c575025a197928f785c57502595948e87806956502598948f877e6756502598978f877b6756502598978b8a80635650259b978a85806a545025a1978a8580645450259b98948c805d545025a298948c795d5450259b98948d805c54502599968e8a7e675350259b99968e7e5d5350259996908b7b64564d2599968b8a816a534d259694908b806a534d259a958d888066564c25a29a918e7b5d554c2598978b8a816b534c259894908b8069534c259f98978b815d534c25989790878067564a25a19a928d805c544a25a398918b795c3a322599968b8a7e7a6c4e249d99938c7c726c4e249c95948f7e716c4e249c9a958d7b716b4e249894908b7e7a6b4c249897908b7d7b6b492498948c88806956502398978c8a8064565023a296928e7b5d565023a0958c7e79615b4e23969490888069564e2395938c888169554e2399968d898166554e239897908b8066564923a296948e815d554923a28e837a75685e48239f988d816859463923a496948d7a5b39342398948f7e6e6c4c32239e958c8280544a322399968d89796c3b322399968d897f663b3223a497938c795d3b32239a928e7d726b4d30239a958c8a7f6b3b302398978c8a816b3930239e96908b8073694a229e90877e7567614a229e9087807468604a229e908b7e7368604a22a18f858178645f4a229e8f8c8174675e4a229c9890887c5f574a22a4938c887c5f574a22a49c8b85795f574a229c959082806a544a22a19390878060544a22a29c90827f60544a229e968f878167524a229e9690878067524a22a2928c8a7f746c49229f958e8d7d736c49229f958e8d81736849229b998d897f746c4a219f918e8d7c776c49219b948e8d80746c49219b998e8d7b746c4921a49588787168624921998c887f786c5f4921a2928c8a7f786c4621a19f90877e75654621a39b8e8a80746546219f8b897f6852474621978e877c64565042219f8c847f7465473421a19f847471654734219f958e7d6d65473421978e87817c644233219e958c827b693830219f8b897f7768472f21a39f8e8773673a2f21a39f958e8756372f21a289837d736c644e20a3918b797165624e20978b897d796c5e4e209c978b79716c5e4e209b978c7a706c5e4e209c97908b795e564e20a1a08876635c433920a19f89767063433320a09188857c683a32209a918b8979683a32209a8b897f7868482f209d8c887c7665604e1fa38e87797665604b1f998c887f786761491fa19a8f897e6652481f9e8f8c78776c604d1e9e908b7d7766604d1ea19087807666604d1e9e8f8c7b756c5f4d1e9e9a8a847d67574d1ea49c8a857c60574d1e9e968a84816b544d1ea1a088858062544d1e9c98908b8066524d1e9f958e8d7a776c4c1ea48c8a7a7769604b1ea48b8a7e766864461e9e908b7d7b6960461e9e8f8c81786960461ea190887e7a6b5f461ea39e8f857c6357461ea39e8f877c6157461ea29c8a84816a54461ea1a08d85806454461e9b998e8d7d7b6c451e9e958d805b5447451ea38e8a807a6762431e9d9988837f6738331ea388857a746a4f311e9d89867c766b4e311ea38b8a79776a45311ea38b8a7a776a44311ea19f89867e6139311ea2a088867d6139311ea19f9a8d7a5b36311ea48d897b75684b2f1ea29a8e796f684a2f1ea48b8a7e7668482f1ea08e8d807667472f1ea39f89867f67382f1ea49b93837d7066461da49b9689756f66461da48c7974675e4a3c1d9b9a7f736859443e1c9b96907a755e5a4e1b9b988d745e554f3d1b9b988d80745e3d321ba39188857a756a4b1aa29a897b75685b421a9d998e797467422e1a9891887e6b3931251a8e8d7875645f4b42199e918b776b392f28199f968e756f6c634918a19f9a7871605a4918a0958c76706a634818a2a098777068594718a395938e80786641189e9a958c8078664118a39b988980746641189b99897f6853434118a39f957f78615940189593907d796a633f18a4947c7a6859443e18a39e948074675c3d18a19f9a7e7a5f5b3d18a29c94907f60543d189f968e756f654734189f988c7c7a63462e189b98978f897d6c4a17a29c989088746646179f9c958e827e6c46169e9d958f8c736c4616a197928f877b6c4516a2a0918c88756a45169a928b746e6a6340169b99938c746e6a3f16a39e99918b7b5c3c169b99968d897b6c4e15a19f9189766f603f1596887f776765473c1195938c88776a633a11a1a097928f87613a119d99897c645f3c3a119f958e8777695e39119d998b827f645f38119f9c988d77716750109f9c988b867e5650109f9c9a958e72564d10a19a928d8980544a10a39e8f827876674610a1938f878174644610a39e8f877c73614610a49b938d7d6e604610a29390887f785f46109e96908b80785e4610a29c988883815346109f9c9890837c534610a29e968a848154421098948f877d7969500fa199918a797169500f9b96948f7f6e69500f99968e8a7e7963500fa296948e797263500fa197928f7b7163500f9f9c988d7c6e62500fa298948c887857500f9b99968e8a7e53500fa2a096928771554e0f9b98978f897d574a0fa29a928e877d574a0fa199938d8881544a0f989790877c7b6b490f9897908b807866490fa39f958e877a52450f9e9d998c7c7261500ea09b998c7672694e0e9f9c9a958d71574e0ea09b978c8275564e0ea2a0918c887556450ea2a0918c887f52450e9b8e8a837e7362390e97928f877b6d6a4b0d9f9897908b7a574c0c99968e8a817c69490c9e978f82756f67470ca2a0918c8876554e0ba29c98908874574a0ba19f9a8d897557470b9f9c988d7c6e6c460ba1a08f87797669460ba1a08d88807663460ba39e958f877b56450ba2a08c8878766a440ba19a8874653e39260ba09b97847d736a400aa19f9a8d7a75633c0aa39f95897f78613c0a9f9c988d817c5e3c0a9f9c9a958e7e533c0a9f9c9a958d827f3309a1a097928f87762e0997928f877c76662e099c97928f816a5938089a958c8a7f786b3008a099968e877c5730089e9a8c7c6e63440b089f9c958e867e736c07a2a09188857d756a07a19d928f837a775c07a09b9785806a5441079f9c98907e62553e07a4959388786d6834079e9d968f7c775c34079d9988837c736a3107a39f958e8773562f0795948d888078612e07a39b998e837a5e2d07a39f98918b7a5c2d079e978f756f67470c079d99897974673c0a079f9c9a958d827f5c069b998e8a837e7355069f9c9a958d827155069b98948d746e5b3306a2a0969287715533069d9988837c736a31069b998a837e736a2e069f9787847c736a2e06a2a09692877f5c2d06a09b968f7756341a069e9d9a8f7457400d06979390877d7b6d67059d99827470645a4e059f9c988d816255400599918b8a796d6832059991907e706a490c0598978f898167370c05a3959489806a544104a29e96907b625a390498978f8c81796631049b978f756f653228049b978f756f654c0d04a39f8e877c765e3303a39f958e877a523303a2a0988c8878523303a2a08c887f74623003a29c94907f6f603003a39f958e877a612d03a29c9890887b5f2d03a18883807a61312603a39f98918b7a775c02a39f95857f78592f029f9c9a958e8d825501a1a097928f877651019f95877770695e4001a2a096928e78330a0187867b74695e3f3a00a39f95938e875636009e9a8f7b75694c1a00a39b98807465401900a39f98918b5c3a1300a29e9a8c8463371200
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem st09_ok : states09.toList = (List.range 506).map (packedRow st09 9) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def st10 : Nat := 0x9f9c958d8277716c554ea487847974675e514c4aa191867b6f69595248459a918b897d796a514d449b96867b6f6959524e42a1a0918680716964453fa3918885807a6a54443e9c98978f7c7b645c503c98978c8a807a6c644b3c9e9d968f756e5e5a4b3c99938b8a7d796a5f473ca49188857c7a605a4c3ba39f98918b6e6256403b9e9d99968b726c533c3a9e9d9a958c82726b5639a19289838178615b4d399e958c828178615b4d39a1a0918d8876605440399e9996908b7b59564d369f918e8d7c7665625035a296928e877b625650359f9c98908b775e564d359f988d897c776c5e4c35a19f90847877696545359b948f8c817569654535a49b8c867b75696545359f918e8d817c656245359b968e82816f656039349b99938c817459553f33a39b9989837f735d3b339d9988837f73675d3833a19d9a928f837a5735339d8c847f746e64624f319e948d8480746e674c309e948d85746e67574c30a29e9490755a534c352fa0918c887c766a5d442da495938878716862412da29c988881745e5c412da1a0928580746959412da09b988c80736958412da395938e80786658412da19f979381706358412da09287747069614e412da09188756f69614e412da19d928f837a776c402d9b8f8c7f7766614d422c9d96887f776b5c423e2c99918b7e7a665c4e3c2c9e948b807d61594d3c2c9b998e8d7d7b6142342c9e958c868073694a332c99918c887f6d694a332ca1979289786d6b41332ca19991887a6d6941332c9f9c988b7e6e623c332ca29891887d7b5d3c332c9e9d958f827d623b332c9c958e8a7e766462502b9b96948d897f6057502b9894908b7e796849342b9897908b7d7b6548342b9c9a958d887f663b332ba0968d827c77645c4f2a9d968b828179625c4f2a96948d88817c65584f2aa388837c7361514f492a9c90847e7967624a452a9d908b7d7764614f422a9d908b7a7768604f422a9d8f8c817565624b422a9b9690736f65603f3b2aa395897877615b48352aa29c908373645644352a9c9790887c7b6144342aa0978f8c7c766442342a9b96948d89816039342a9f918b897d756150322aa29189867b756c4c322a9b978a8580736c4c322aa2918c8a7a756c46322a9d958f897d736c46322a9c9590887e766646322a97938f8c817c66482f2a9f9a9189847c6a3a31289f938e8d817563624c279f9390877f7769604c279e949087807669604c279390878479746b564c279990827d796a63453e27a08f827d796a5f453e27a388857a756a6343352799938c8a7e796c4e31279d998c8279745b4e312799968e8a7e796c49312797928f877b6d6a3a3127a388857a756a5f4b4a23a0958c8276706a544823a28e837a75685e5148239a8b897d796a5f4a4423a29888837d73655032239e99837e7359553f31239b968e8a817569654f229c958e8a817969614f22a18d897b766c604f4722a18f897e766c644a4322a19f8d898178614434229f8b897d756a5f504721998b897d796a63504321a38f857c7b65624e47209d908b80766864494620978f89817968664b45209d8f8c7f7767655042209d8f8c817c65624e4220978b897f78686048451e8e8d7d776c6449432b1ea19991887e76665c501d9f9c958e7e766c59461da09b988c807369462e1d9d988b7a776c594f431c9c998b7f726c5e4a431c9d998b7f726c5e49431ca19d997a726c5848431c9c998b7b766a5d4d421c9e998b7b76685d4d421c9e978f816f66604c421ca292877f7766614c411ca19d998170655f42411c9d958f7a776c5e4e3e1ca39f957a726a5e463e1ca2a0917d79615b4e3c1c9b99967f7b655d4d3c1c9e9594807d6c594d3c1c9e9d998b7d726142341ca19d9988816f6142341ca1a0979280785d3c331ca2a098917d795b3c331c9e95948f816e694c2f1ca497928b7d7266492f1c9e9d958680736c4c2e1c9f9a918b7a756a4c2e1ca19f91847e7a6c462e1c9e9d958f7d736c462e1ca39e7572625a4f42231ca1a07e7562594f3c231c9b96948d80716560501b9f968d82817c65624e1ba09b96868071695e4e1ba39b9483807a615d4e1ba29c94838179615d4e1b9b96948d807a6c584e1ba09b968d828062564e1ba098917c71685b48461a9b96907a756a5e4d3f1a8e8d7875645f4b422c1997907d796761493f2019a39e78726b61463e2019a39f957a72625c4e4718a1a09976726964474018a1998a7e7a6c63453f189c978f7c73645a443d18a2a079716a5f453d2818a49d93847d5d55433d17a395938a7f6b51473c179d968e8279605a4f3817a096928b7f69584137179e948b857d6b594d3617a39e948b856b543d3617a09888837d6b5e4d35179e978b828078615d5016a19d9982796f615d50169f98918d7c6e625c50169c9a928b746e6b5c4e169b99938c746e6c5b4e16a39b9985746e655b4e16a49387847974675c4c16a197928f877b6c524016a192908774655b4539169c9a95887e6a5840371695938c88776a63503516a39e99918b7b5c3c2d169d998e73645f4b351a169d998e7c645f42351a16a09b968d82775b564e1596928e87806756493c149d968e82806454443e139e978f827c605a473a139b978f827f605a4938139f9c988681694b301c12a1a0978f6154483519129f938e7d675d432d1912a098918b7d5c554846119e9d998c815d524b4211a1a097928f8761573a119f9c9a958e59574d3611a19f9793905b57473611a39e95857b6b63413611a1a09785796b63413611a2a091857f68643f3611a39588776a633c3a25119c988d80645f3f381e119b98978c7a705e412d109f9c9a958d8271554e0fa1a09188756f5d452d0fa09b978c827572564e0ea1948d8480746e63480ea09b98978c827256390e9b96847a6f6c5e40390e9b8e8a837e736239330e9b998a837e735c4e2d0e9d99939088837d554e0da39891887a6d5c554b0d9d9988837f735d38320d97928f877b6d6a4b2d0d9e978f82756f6757470c9b9784807d653d32120a9f9c9a958d82716a3909a28881745e5c47441d099d997d705e5c48431a099b96907a756a5e3f1a0895938c88776a633a110897928f877c7b6d6a31079f9c958e867e736c2e07a19d928f837a775c2d079e8c8681756b5e4d2307a18f897b766964461f079d998b827f645f38110797928f877b6d6a4b0d079b998e8a837e735533069f9c9a958d827155330697928f877c7b6d6a31069f9c9a958d827f5c2d06a2918e7a6d60594c2c06a2a0917d79615b40180698978b8a81786b490f06a388857a74675e4e2b059d8c887f746b6545200598918b89796d694f0e0597928f877b6d684e0e0587847974675e514e4d0499968e8a817c654d10049996908b7e7a664e0e049e958c827876664d0d0491867b6f6959524b4903998b827d796a5f472603998e8d817c685e4a2503998c8a7e766c634e2403a2a08c887876604e0f039e948f8c817c614d0c03a2a091857d796a3f0a039f9c9a958e7e735d3302a0988c8073645d4d1f02a38e8a7c776b5f491e02a29c98907974584a1002a39b99857f7459490f02a09b97847d735c4e0e029f9a918b7a755c4c0e02a2a0918e7d7958450e02a39e958580785d4a0b02a1a099857e795d470b02a1a097928f8776513301a2a096928e8777562e01a09b8d7f6d68594520019f8e877d75655d451f019f95877f77695e3f1c01a29c9a79726a5f3d180187867b74695e3f3a2a0097928f877c6661351600a1a097928f87613a1100
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem st10_ok : states10.toList = (List.range 269).map (packedRow st10 10) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def st11 : Nat := 0xa399938779716a5f3f3834a0928b857f746e6b684d30a292898381786855453f2a9c948d8480746e644e3127a388857a756a5f514b4a239e958a7e71625a534c42219e958d806e625b5447451e9f9c958e775d565035291e9d968e8279605a4f3827179d968e82806454443e27139b97938f7d666040392c119d9a928b7d655f40392a11978c8a7f786b61504424119f97897d70675e3e372010998c887f78676149351f1095938c887f786d6b50310f9e948d8480746e674c300fa1948d8480746e6348330e9f9c9a958d82715739330e9b948d8480746e684e300e9e948d8480746e684b300e948d8480746e6a4b30250d9b968e827e6b53443e150d9b978f827a6855443e140ca29c8a858162554e381e0a9990837d796a63453f2509a1a09188756f5d452d0f0897928f877b6d6a4b2d0d0797928f877c7b6d684e0e0587847974675e514e4d2c049e8f837b756362514b28049e8a837e7362514b33280491867b6f6959524b492a039f9c9a958d8271554e0f019d99939088837d554e0d01a29e949060534c351a1200a19d9a928f8365573a1100a19f9793905b5747361100
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem st11_ok : states11.toList = (List.range 38).map (packedRow st11 11) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def st12 : Nat := 0x9c948d8480746e644e31270f9e948d8480746e684b300e07a387847974675e514e4a2b059e91867b6f6959524b452804938c847f746e664d322b0d049692867b6f6959524b492303
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem st12_ok : states12.toList = (List.range 6).map (packedRow st12 12) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def st13 : Nat := 0x9b938c847f746e664d322b0d049692867b6f6959524b492a2303
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem st13_ok : states13.toList = (List.range 2).map (packedRow st13 13) := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def decodePerm : Nat → Nat → Nat → List Nat → Nat
  | 0, _, _, _ => 0
  | n+1, r, fact, deck =>
    let q := r/fact
    deck[q]?.getD 0 + (decodePerm n (r%fact) (fact/n) (deck.eraseIdx q) <<< 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def restore (bits z : Nat) : Nat :=
  2*(z % (2^bits)) + (decodePerm 11 (z >>> bits) 3628800 (List.range 11) <<< 10)

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def verifyCodes (target width count bits : Nat) (s : State) : List Nat → Nat → Bool
  | [], _ => true
  | t::ts, raw =>
    let stride := 26+bits
    let w := restore bits (raw % (2^stride))
    ((decide (w%2=0) && fastLiteral target width count s t w) &&
      verifyCodes target width count bits s ts (raw >>> stride))

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem verifyCodes_sound (target width count bits : Nat) (next : Array State)
    (tab : next.toList = (List.range count).map (packedRow target width))
    (s : State) (ts : List Nat) (raw t : Nat) (h : verifyCodes target width count bits s ts raw = true)
    (hm : t ∈ ts) : ∃ w, accept next s t w = true := by
  induction ts generalizing raw with
  | nil => simp at hm
  | cons a as ih =>
    simp only [verifyCodes,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases List.mem_cons.mp hm with hta | hta
    · subst t
      refine ⟨restore bits (raw % (2^(26+bits))),?_⟩
      have lit := fastLiteral_sound _ _ _ _ tab _ _ _ h.1.2
      simp [accept,h.1.1,lit]
    · exact ih _ h.2 hta

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def checks (f : Nat → Bool) : Nat → Prop
  | 0 => True
  | n+1 => f n = true ∧ checks f n

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem atCheck (f : Nat → Bool) (n : Nat) (h : checks f n) (k : Nat) (hk : k<n) : f k = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : k=n
    · simpa only [e] using h.1
    · exact ih h.2 (by omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def moveList (s : State) := (List.range 165).filter (Geo.movable s).testBit

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def codeRow (source target depth count bits j raw : Nat) : Prop :=
  let s := packedRow source depth j
  let ts := moveList s
  ts.length ≤ 8*(raw%32) ∧ checks (fun k => verifyCodes target (depth+1) count bits s
    ((ts.drop (8*k)).take 8) (raw >>> (5+(26+bits)*8*k))) (raw%32)

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem codeRow_sound (source target depth count bits j raw : Nat) (next : Array State)
    (tab : next.toList = (List.range count).map (packedRow target (depth+1)))
    (h : codeRow source target depth count bits j raw)
    (t : Nat) (ht : t<165) (hm : (Geo.movable (packedRow source depth j)).testBit t = true) :
    ∃ w, accept next (packedRow source depth j) t w = true := by
  let ts := moveList (packedRow source depth j)
  have mem : t ∈ ts := List.mem_filter.mpr ⟨List.mem_range.mpr ht,hm⟩
  obtain ⟨i,hi,hit⟩ := List.mem_iff_getElem.mp mem
  have len : ts.length ≤ 8*(raw%32) := h.1
  have part := atCheck _ _ h.2 (i/8) (by omega)
  apply verifyCodes_sound _ _ _ _ _ tab _ _ _ _ part
  apply List.mem_iff_getElem.mpr
  have bound : i%8 < ((ts.drop (8*(i/8))).take 8).length := by
    simp only [List.length_take,List.length_drop]
    omega
  refine ⟨i%8,bound,?_⟩
  simp only [List.getElem_take,List.getElem_drop]
  have idx : 8*(i/8)+i%8=i := by omega
  simpa only [idx] using hit

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def span (f : Nat → Nat → Prop) (base : Nat) : List Nat → Prop
  | [] => True
  | x::xs => f base x ∧ span f (base+1) xs

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem inSpan (f : Nat → Nat → Prop) (j base : Nat) (xs : List Nat)
    (h : span f base xs) (lo : base ≤ j) (hi : j < base+xs.length) : ∃ raw, f j raw := by
  induction xs generalizing base with
  | nil => simp at hi; omega
  | cons a xs ih =>
    by_cases eq : j=base
    · subst j; exact ⟨a,h.1⟩
    · simp only [List.length_cons] at hi
      exact ih (base+1) h.2 (by omega) (by omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
structure Group (f : Nat → Nat → Prop) where
  start : Nat
  words : List Nat
  valid : span f start words

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def gr {f : Nat → Nat → Prop} (base : Nat) (words : List Nat)
    (h : span f base words := by
      simp only [span,codeRow,checks,Nat.reduceMod]
      repeat' apply And.intro
      all_goals first | exact True.intro | decide +kernel) : Group f := ⟨base,words,h⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def Group.ids {f : Nat → Nat → Prop} (g : Group f) : List Nat := List.range' g.start g.words.length

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem packedLookup (w width count : Nat) (arr : Array State)
    (h : arr.toList = (List.range count).map (packedRow w width))
    (j : Nat) (hj : j < count) : arr[j]? = some (packedRow w width j) := by
  have observed := congrArg (fun ls : List State => ls[j]?) h
  simpa [List.getElem?_eq_getElem,hj] using observed

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem rankedDirect (source target depth srcCount dstCount bits : Nat)
    (cur next : Array State) (groups : List (Group (codeRow source target depth dstCount bits)))
    (sourceRows : cur.toList = (List.range srcCount).map (packedRow source depth))
    (targetRows : next.toList = (List.range dstCount).map (packedRow target (depth+1)))
    (indices : groups.flatMap Group.ids = List.range srcCount) (j t : Nat) (s : State)
    (hr : cur[j]? = some s) (ht : t<165) (hm : (Geo.movable s).testBit t = true) :
    ∃ w, accept next s t w = true := by
  have size : cur.size = srcCount := by simpa using congrArg List.length sourceRows
  have jl : j < srcCount := size ▸ (Array.getElem?_eq_some_iff.mp hr).choose
  have hj : j ∈ groups.flatMap Group.ids := by rw [indices]; exact List.mem_range.mpr jl
  obtain ⟨g,_,hg⟩ := List.mem_flatMap.mp hj
  obtain ⟨i,hi,eq⟩ := List.mem_range'.mp hg
  simp only [Nat.one_mul] at eq
  obtain ⟨raw,valid⟩ := inSpan _ j _ _ g.valid (by omega) (by omega)
  have heq := Option.some.inj ((packedLookup _ _ _ _ sourceRows j jl).symm.trans hr)
  rw [←heq] at hm ⊢
  exact codeRow_sound _ _ _ _ _ _ raw next targetRows valid t ht hm

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
abbrev G00 := Group (codeRow st00 st01 0 1 0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r00_0 : G00 := gr 0 [0x300000100000048000060000019000006600001e000007a00002000002d00000b500002d60000ba00002ea0000bc00003600000d880003680000e100016800005a100016860005a6000169a0005a800017100005c480017180005cd0001a400006908001a480006990001b00003138000c4e4003139800c4f800313e800c50000315c000c57200315e000c594003228000c8a200322a000c8c4003258000e100003840800e108003849000e1c000396c007620001d881007620601d886007621a01d888007629001d8a4807629801d8ad00765c001d97080765c801d979007668001df880077e2201df8a0077e4401dfb800782d00213900084e420213920084e640213c000852f0021c0004d850013614104d850613614604d851a13614804d859013616484d859813616d04d88c013623084d88c813623904d898013684804da12213684a04da14413687804da5d0139c5004e7142139c5204e7164139c8004e75f013a4c00562200158880856220815888905622c01589ac05643c015cd68375f000dd7c01375f006dd7c06375f01add7c08375f090dd7c24b75f098dd7c2d375f3c0dd7cf0b75f3c8dd7cf9375f480dd83083760c22dd830a3760c44dd833837610d0ddb710376dc42ddb712376dc64ddb740376e0f0ddbf8037e8d00dfa340b7e8d08dfa34937e8dc0dfa46c37eaec0dfe8283ce8800f3a200bce8808f3a2093ce88c0f3a32c3cea9c0f3e6e83d860015]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def rs00 : List G00 := [r00_0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem rs00i : rs00.flatMap Group.ids = List.range 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
abbrev G01 := Group (codeRow st01 st02 1 2 1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r01_0 : G01 := gr 0 [0x36400006d80000e10000992000132c00026880005410000a8600015240002b200021d900043b60008784001128800225300044b200089d00012c080025830004b12000969000132000113b900227760044f04008a18801143300228720045150008bb080117630022ed20045e10008c100012fc10025f86004bf240097f2001308000268e0027606404ec0d809d821013b122027624c04ec4c809d8b4013b7820276f0c04ede4809dbe4013b900027d08404fa11809f429013e888027d38004fc6800ac441015888602b112405623200ac50001591e002b980031d58c863ab1b0c7564218eae4431d5c9863ab990c7576818ebb0431d761863aec90c75dc818ebe0031e390863c7230c78e5218f1d1031e3f0063cbd00c92e821925d0c324ba486497640c930001926fc0325c8006c48010d890061b1202436241206c48c00d899601b1a70036add04536c198a6d83714db08629b648c536c938a6d93314db2d229b7e0c536fc38a6df9314dbf9229b84045388218a7104714e20a629c42245388e08a719a115161062a2c21c5458498a8b0c915164022a2e784547a008b81203170240e2e0484c5c09248b8138117036c22e156045d1ca095808032b0100e560204cac042495809812b022c25612e04ad17a096bb8012]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def rs01 : List G01 := [r01_0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem rs01i : rs01.flatMap Group.ids = List.range 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
abbrev G02 := Group (codeRow st02 st03 2 4 2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r02_0 : G02 := gr 0 [0x6394000639c00063b400064e400064ec00065040006ea40006eac0006ec40031d140031d1c0031d340031e640031e6c0031e840032824003282c0032844004bf00004bf08004bf20004cd10004cdd0004d49001d919401d919c01d91b401d92e401d92ec01d930401d9ca401d9cac01d9cc4027d080027d088027d0a0027de90027df50027e61002b110002b110802b112002b1f1002b1fd002b26901361d941361d9c1361db41361ee41361eec1361f0413628a413628ac13628c418f1c8018f1c8818f1ca018f2a9018f2b5018f32101925d001925d081925d201926b101926bd019272901b120001b120081b120201b12e101b12ed01b13590dd7c994dd7c99cdd7c9b4dd7cae4dd7caecdd7cb04dd7d4a4dd7d4acdd7d4c514e208114e208914e20a114e2e9114e2f5114e36111516101151610915161211516f111516fd11517691170240117024091702421170321117032d117039912b010012b010092b010212b01e112b01ed12b02590e]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r02_1 : G02 := gr 1 [0x129600012be00011d600011fe0007416000743e0007356000737e000000c0007f2a00034ac000369c00037ec003b496003b4be003b3d6003b3fe0009d8c003bfaa001e02c001e21c001e36c000b40c0040e6a0021c2c0021e1c0021f6c0000368022779602277be02276d602276fe009d80c02282aa013b7ac013b99c013baec009ee8c022d16a013f3ac013f59c013f6ec004ef6800b130c0258aea016262c016281c016296c0058ce8005a368162639616263be16262d616262fe084e40c1626eaa0dd83ac0dd859c0dd86ec084fa8c162bd6a0ddbfac0ddc19c0ddc2ec0589b680861f0c16576ea0dff22c0dff41c0dff56c05938e80594f68093a80c17feb6a0f6182c0f61a1c0f61b6c062736806289e8063ae68f92bb96f92bbbef92bad6f92bafe6ebe00cf92c6aaa61d7aca61d99ca61daec6ebf68cf93156aa6213aca62159ca6216ec530eb686ed1b0cf95ceeaa64462ca64481ca64496c53188e85319f686faa40cfb0436aa7a6c2ca7a6e1ca7a6f6c53ac36853ad9e853bfe6879d100d0c8cf6ab6b982cb6b9a1cb6b9b6c5b5cf685b5e5e85b70a685c49368f]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def rs02 : List G02 := [r02_0,r02_1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem rs02i : rs02.flatMap Group.ids = List.range 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
abbrev G03 := Group (codeRow st03 st04 3 12 4)
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r03_0 : G03 := gr 0 [0x1d4c000077b00001a4c00006bb0000c24c00030bb0000bf4c0002ffb0007704c001dc3b00076d4c001db7b0089de4402277b90089db4402276f900a35c06018aaaa80a35ca6028d91980a369a602913018063e5aa029132980a45466029166980ad160601bb2ea80ad16a602b479980ad23a6162639105898ee416262d105898be4190230184275aaa190232986409466190266986417c0610a256a86417ca61906119864189a6192918184337baa19291a9864a4e6619294e985ffada01a9766886a67ea21ab4b28be4aee44f92bbb93e4aeb44f92baf9453c9c06c1cd6aac53c9ca714f2919c53ca9a714f6301b07495ab14f6329c53d946714f6669c5465606c1fdeeac54656a71519799c54663a6fb0436845a1e9a3168a3a8c5a93ca30c8cf68496699a3259cfa8c96deca2b]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r03_1 : G03 := gr 1 [0x7ee48001fc520007d3c8001f33200055a48001575200053fc80014e320013e238004f94e0013c7b8004f02e001d2a38007456e001d18b80074d8e001a9638006a06e001a84b8006a88e00ec723803b1d4e00ec57b803b142e00f5ba3803d696e00f5a8b803d718e00f3263803cc46e00f314b803ccc8e000902280023b6a0207ce200023c2a00090e28001478a000686282c4cc8e0b1335382c4c5ee0b1310b82c71e8e0b1c65b82c71a2e0b1c86382c6798e0b19d1b82c6752e0b19f2380b3708a02cdada84e4238802cdb0a80b3738a02c9de280b2d18a031c82280c71b6a14f2ee200c71c2a031c8e280c6278a031a0628001fb808a6db23a29b6d4e8a6d97ba29b642e8a76fa3a29db96e8a76e8ba29dc18e8a74663a29d146e8a7454ba29d1c8e37680228dd9fb6addab4e20dd9fc2a37680e28dd9078a37658628dedb08a37b6adab7c36b8837b6b0a8dedb38a37b2de28ded118a1bb76e00f3c608a3cf16dabb881b883cf170a8f3c638a3ced9e28f3bc18a1e7c2e007b2bb80d]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r03_2 : G03 := gr 2 [0x7c7d0001fbb4000533d000156b40044eeb80113b4c00450cb8011408c0048a8380121bac0044c1c001137f0004c6838012c0ac004359c0010ddf0027606b809d814c027624b809d868c0279c03809e61ac0230f1c008c43f0027d803809f06ac022f89c008be9f0029d60280a82a2a00b1661802c544600ba909802dff2618eac6b863ab14c18eae4b863ab68c18ee803863b91ac162fb1c058bf3f018f2403863c36ac162e49c058b99f0191220286455a2a086226182188446086b509821a2f261a74802869df22a093ab61824ea8460943e098250532714db06bc536c14d14db24bc536c68d14dec03c537a1acf93531c3e4d53f114e2803c53846acf933c9c3e4cf9f11502602c5416a2a6ed1e619bb474466edb1099bb61f271664c02c59a022a6faa7619bea98466fb3a099bec43272577802c95eb22a79d13619e74484679da6099e75f326b]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r03_3 : G03 := gr 3 [0x499600073a50002159200086bc8001fa940007f6d0001f332003b425000f1792003c73c800efc94003bfed000ef5320001643000053ec000010b800056ee0001673800016ec0227725008a23920228a3c808a089402282ed008a01320050243001403ec004ed0b801406ee00502738013c6ec0059fc3001679ec0058a8b80167cee0059ff380163cec00010f905898c9416274e48589d8f21626e250589bbb41626c4c8162b90c058acfb0162642e058adbb8162b9ce0589dbb01652f0c0594a7b0164da2e0594b3b81652fce0593b3b00b173e40628643018a13ec062710b818a16ee06286738189d6ec03148f900c799e4f92bb253e4b3392f92ce3cbe4b1894f92c6ed3e4b1132530fe4314c3f3ec530e90b94c3f6ee530fe7394c3b6ec5319bc314c669ec531868b94c66cee5319bf394c62cec37600f914eb590c53ad4fb14eb042e53ad5bb94eb59ce53ac5bb0debb3e437b8a7916d7890c5b5e0fb16d7342e5b5e1bb96d789ce5b5d1bb0f3a63e43cf36790f61c3e4d]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def rs03 : List G03 := [r03_0,r03_1,r03_2,r03_3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem rs03i : rs03.flatMap Group.ids = List.range 4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
abbrev G04 := Group (codeRow st04 st05 4 31 5)
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r04_0 : G04 := gr 0 [0x3f70a0007f114000fa728001f3250002ad0a00055d14000a7f280014e25000edd0e001dbd1c003b3f3800766270013810e0026ed9c004de138009c3870012370e0024599c0048b9380091e87009d990e013b351c02762f3804ec42700a23d0e0144659c0288d138051218700a0f30e0141d19c0283a9380507c8706ebf90e0dd7f51c1bafaf38375f42706f09d0e0de1259c1bc25138378518706ef530e0dde919c1bbd2938377ac87454ef1068a9dcd8d4c989c122a77423454ef7068a99fe0d1536cc1a3001083460016c6a7aeae091800611a300138345fe2f068bfdc60d3626041a6c4bb635b60b7049b12f08d36261c1a6c3c7834d8843069]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r04_1 : G04 := gr 1 [0x4ce0c1991b6280013a13066473ca00041a0c198f22280010d130663ceca0018860c00313418005f483000bf3060dbf25cc1824f5a836fce7301c73b060dc107cc071d14180e3708306e173e6038dd60c1ba5af18307151506e978e60dd4d7cc1bae9b98317317304ba8d6a0c5cd9cc1143ac18317a9f30450f50608a1220c18c10f982284d8306383bc6097ef45418e1239831c9df3063a76e65321bac6c056860d816ff723015a7c37b86f600c05ba38dee1c2803dc32100602f1bc6f70cac014cae511bd7bede05aeb3c06f60d4381e655ef02ec44e0379a441c08]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r04_2 : G04 := gr 2 [0x1263800033480000ad8f000165de00024a400004ad800008b2f0009f1200014fe3c002a27780052490000a4f60001474bc01d8e48003b638f0076d1de00ed224001da5d8003b412f0b13a70a162763942c4d8928163124602c615cc085120a010a4d7402149dc802c5bfcc059e91180b3ce73021af628043691d0086d2f200b3b8f3019dc846033b81cc098950a013153740262a9c8033b2bccf92cce15f259c72be4b11252988a48c53112b98dd81c141bb08ae837611b9053107f98a64722314c8dce6376dcc506edce3a0ddb9de414c8b1e629fe108c53fc0398dff22141bfe96e837fd339053fb579a34cdef0469e4fe08da8e7c08]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r04_3 : G04 := gr 3 [0x814c0002a080001105300044a2000e29b40018a13980a7ee54015909ec008956d005494aa00ae0af60042cb680289e340033b33980609054010f35ec01ebb6d0030e5aa008920f600f3fb68199bf91c1d12574863aba670c76508c18ebb4a01638ed6063bcd460c78e6500b19e2b03386c740371056c0cff4d4c170123b42e0c1f686c970e8069836d81a92429830c7076861a1bed8ac61c8ea6ce6ba629b6533c53738468a6dfa508a76f6b229beea345388328453a315915b3a3a11a3d2b6457bb6a67d0351dafa0b8fb62e2c0742322bb6c8b41414cfb6903b5f6dbdf6c7fb8163904fa3468]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r04_4 : G04 := gr 4 [0x41ea200084944000efc88001d6110001496200026cc400039f880006d310130b4a20260fe4404b375880984291012ce3620261a54404b257880964431012ef2e2025ceb4404b9a0880975ab100e6e0a201cd5644038c2588073589100e30f6201cdfd44038b07880715a3100e51ee201c943440392508807270b1057070960ae0762c15b265582b8208b056c9f560ae11d2c15b147582b6222b056eaed60adc632c15b890582b738ab055612960aafe5ac155e96582abd5cb055810d60aad8d2c1430fa582870f6b050dd1960a1baf2c1438f358286794b38a850967150362ce291e559c54108b38a47f567150dd2ce290c759c52122b38a68ed6714c232ce2981059c5328ab388df296711fa5ace23e1659c47c5cb388ff0d6711d4d2ce1107a59c22ff6b3845b196708b6f2ce1187359c22694b01251a84024df588049ab61346b17410126b384024e318804973a1005aa74200dcae84c]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r04_5 : G04 := gr 5 [0x925c80012557800250320004a1de000565c8000ad57800160320002c1de00bb0ecc01764f98009bd35005f49e600270dd40048c1a803049f300123cea014eb6cc029d9f980511b3500a91de6014485d40283b1a805533f300a0f8ea199bf2a433381b48164bb280ccfbcd2059305a00b20b140668836902c838d019afacb02e98c9585ce2dea0cd7e2d819b4ccb0336ec1606a20f2c0c127a56178777a83510ab606a3572c0d47f859158c32a62b189b494c5fb288ac7dcd2531805a0a62ab1445649369298ab8d1159fecb1f4a3c95be8f8dea8ad002d915a50cb22b4f416459e1f2c7d953a56fa8cf7aa2cf12b6459f672c8b401859070c2c8a478aeb20047232300d81a469]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r04_6 : G04 := gr 6 [0x2bcd00021c9c0003e230000970f00089d4e000ef3180022f478027602bc01d8e19803b66f2004f5be00276c4bc01da539809ddbf40073646c00e705d800a2d7a809dfd340144dbe800c3a0d80187bbb0018ecf501451e6818eac2bc162661982c516f20427bbe018eb84bc1627d39863b0bf4044bc46c0897c5d80b1857a863b2d340c7f3be8087460d810e93bb01679cf50c7f7e680628439c33134350000ac66000a7ccd14db02bd14db619a29bb6f2375f9be114dbc4bd14dcd39c5371bf43783a46c6f0785d8a62257ac5373d348a775be86ee420d8ddc8bbb14c8dcf58a779e6853ad439e2af3c3506ec8c660de23ccc5b5e039e3a55435079dbc660f449ccc9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r04_7 : G04 := gr 7 [0xcfa00249376000cc9f0009279d80120c3900242df20025feec003e23e0009853b000e4c72001cc3e404ec139009d8772004ee06602282bc4013b9f980a37a360057c8ee00afa2dc051c27b000076f50150186c00db29dc01b675b80a816f6000a11ea18eac9c831d5bb90213a0330b1375e2084e8fcc320551b021814770430316e1902d3d8058d37a86453c360445f4ee088bfadc322a37b00b638f50cc43bd6062831a40c5085480001ce700066fd0001f27a229b61394536c772375f2066f92c6bc4dd7c9f9c53cba36376808ee6ed022de29e627b0dd836f58a82986c6efba9dcddf775bc54156f61bb991eb1578b7aca75a63494eb50a90dd7f9ce1bbc5fa0379d4f4474a5deb2daef8d25b5e02a43ce967387a047e80f49b3d0a]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r04_8 : G04 := gr 8 [0x1188190001e2f0004c9fe4003d24c000e9099001b2f3000240ae0005b89c8024ed94013b292a028048d401f11fb80a31b1501413fea0109885c0136f5a009f77350148f1aa008950500563e0a80ad3ff5003e67e805ce765031d624a863d4235058fa7ee19012c5431ee7fa82cc121702eb1d6818f29cd4320d46a817104140c93582a1929bfd40b6f1fa0011630c002465d8001d483000189f614d4dd948a6da92b14e548d514f39fbc53c5b158a73bfea8a8ac85ca6b675a4538b7358a7b71aa534910522a2de0ac5467ff5299e47e81bf50c3037f097606f3320c0ddde7d81eb9cc303d7a17607a4620c0f4047d88]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r04_9 : G04 := gr 9 [0x495e0003bb3a00093b780012b3f0000133c0022a3b600455cec008f4ad8011e43b0004c638000980f00093efd8012831b0027867802765f6c04ece9d809e2f5b013c547600584c7000b081e009ec3fb013d92360009503c00128978001f3310004a26400095048000459900008b2f02c4e67818eb1f6c31d669d863b5f5b0c76b47605930c700b2601e063bf3fb0c77f23602ce103c059c09780b323310167026402ce1048058dd9900b1bb2f018e681e031cc4bc063699880c73132018e68240315acc8062b5978001f3252987667914db5f6e29b6e9dc5376f5b8a6ed47653180c70a63001e453803fb8a7012363768503c6ed08978dd9b3311bb42264376850486ec25990dd84b2f1bdb881e37b704bc6f6b1988dedc1321bdb882437afecc86f5fd9786edd3251e78e81e3cf1c4bc79e09988f3c71321e78e8243ceaacc879d5597879f03250f65664ab]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r04_10 : G04 := gr 10 [0x3f73a0044fb64001661e0004ba1b0023267200138b6c000fe2c0003645c002423320048dd6404ec26c8027b63c00534836027764e4014e66d8015ac5800509cb802795e6404f3eac80008b130000ac2000005f4c00016098000ac53000128a018ead364109f31e0215d41b0c7612720857f36c0b22e2c02147e5c0c770f3218eeb564058dd8980b1861001628fa602c5704c058ee2980b1c450018ad6260314d8400627be980c50c13018b18a60315d14229b626c9bafd63c3763883714dc64e4dd8f66d94c59c583760dcb914de5e6629bdeac8dd84b131bb02c20375f5f4c6ebf6098dd86c531bb0a8a037afec4c6f5e3080deb87d31bd7382637b0714c6f602280f3aab131e74ec203ce8df4c79d26098f3acc531e7568a0a]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r04_11 : G04 := gr 11 [0xa1bc00016078000249f0002c6de00059c3c000afcf8000266d00000dfa0000a93400014d680002c9d00004a1a004f61bc009ee078013d49f0013fcda00277bf40050126800a01ad0014093a0027f4340059cb6800b19fd00167a9a002cf2b40059fce800b380d00004a0e0427c1bc084fa078109ec9f0162acda02c4dbf4058ad2680b159ad0162b93a02c5543405948b680b271fd01652a9a02ca52b40594bce80b2900d00b17a0e031419b4062737e80c50a4d018a135a0314327406282868062950700c7a00e375fa1bc6ebf6078dd7e49f14c3ecda29875bf4530fd268a61f9ad14c3f93a2987d43453198b68a6311fd14c66a9a298cd2b45319bce8a63300d0dd80a0e29d699b453ac37e8a75aa4d14eb535a29d6b27453ad28686f5dd070dee300e2daef9b45b5cf7e8b6bc24d16d7835a2daf12745b5de86879d35070f3ce00e1ec3941cb]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def rs04 : List G04 := [r04_0,r04_1,r04_2,r04_3,r04_4,r04_5,r04_6,r04_7,r04_8,r04_9,r04_10,r04_11]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem rs04i : rs04.flatMap Group.ids = List.range 12 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
abbrev G05 := Group (codeRow st05 st06 5 89 7)
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r05_0 : G05 := gr 0 [0x239d408011ea00634ed39171ab15b868d58e44338d0d3200006670031a9dab8b8d4f0c45c6a4862180269c7020135508100907040c98516e4a4c27e2250c8e7814866ab18a10aea8e0619ab9c2842bb108192ff8a8910a9a82064e9f4d25274f3c128739404a43abe2e521d5f8d29273a60125fd24dc92fe90c449afe87028d83b2314481fd1c0b60ee385120802102bf8f55124815d040b037f9a4981bef824d9d840946d0aa5ca368561a51819540246]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r05_1 : G05 := gr 1 [0x11cd3a8058e688b82c725280163550e10b1cd153058e4a6e02c6aa2b21639aa200b1c8ff3058d51e1c2c723cd81635460d0b1cb1e9058e555502c6a0272163953da0b1a7fdf858e56d302c69f0721634f7310b1b9471858dc69942c6d64b0163718eb0b1b586f058dc81742c6d52b01636a8500b1b7575858db7b142c6dbb7a1636e5330af065e80578448882bc35f4615e10aac0af0d41685784bd002bc2164815e1a8a50af097dc0578453c82bc364e615e1283e0af0939b057837e002bc2fa0a15e16e8b0af0b6c185785dd342bbe5cc215df42140aef99cd0577cca482bbe78b815df06e90abbcba8055df76882af0f6461577d62c0abc39d6855dfeb002aefad48157874250abbfd9c055df81c82af0fbe61577f3be0abbf95b055deac002af0910a15783a0b0abc1c81855e10b342aebf3c215760d940abaff8d055d7f8482aec0fb81575d2690aa]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r05_2 : G05 := gr 2 [0x8780800047e040001042200006b1100261260201550e0400a9e222004c3420402a80c88012ef0c100ab3e02004bad10401cd7e0200e8c6040073be220039bf20401cf7c8800e51cc100751a02003938104453f6e0e30571488982ae56448a7fd21c60ac1091229e14c7182c3f0448a77611c47ec190e23f42cc717cf6f0448fd1a91c47eeec0e23ac388711d52c638bfa2c82247552c8e23ada2072aebcb8392a90d2229545d59155d7d4872551942455757d31c954b3c1155d5b8472b96f64395cb0331c93d7fc11572c4a472b97ab0395b90621cadc4718e4a35d208ab713b2395b96081c7,0x88e871e759b4380aa28a0c05541d1202a8c481014eddc380ab3a60c0559bf1202ad008100e8094180745fa2403a069020180438700ea2cc1807513e2403a8e10247fcea8f213db04698dc3c244d77da1164801318f1fd87c468b0ec825492328b1e451a388d161fae4a8ae9de25493e3ab1e4441a88d15d5da4ab1d5daa3d2000c11ab0f5f09182020845b1d6ec63ce896711aab95a0956439e2c7a4a7ce2355733b92aab01f89564a62ac7a471aa235560c692a6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r05_3 : G05 := gr 4 [0x4a900a8d57ad8646ab7f0180096a1151aafdf0c8d571c03000bf602a352946191a8ad40600184c4546a549c323516200c0137180a009bce050047180280239c81529288b8a857e0646420dd6e1a52521f1442bcd80a94a03fc510af57028854440152952c78a215152054a8535c2a1733311908861b86950acbc54a8b8ce2a5491d714dba38b8a5ebb86462871e6e19b7481f149041d80a6dddbfc5241097029204e4014dbcdc78a4813d2053723f5c297c293118a2165b866e484bc5372a4ce29b987d7146,0x928c80024ec640012b3320009e89b000a078e000509270002cda380016589c0009b08d8004d326c00317f380018d41c004ec84d803b27c7001d9693800eefd1c0077744e0029c246c014de93600f14f9c0078b20e02139426c1626be380b13749c058ade8e02c56a27010af92360857b49b058c07ce02c6090706ee4500237721c811bb852410ddefde0c6ef81806377518831bb582408e0174004700b890238044c821c2a43c18e152700c709b510637feac811fdb48008feda12047f6a1904427b4783213dae01909d1a20c7f5ed9027]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r05_4 : G05 := gr 6 [0x2b28940010f6340006aa2300083c5280113a86c009879361a25ce2b00a270d9803d46eb82e300c301a2d20ab00a565d985d37089c09143766048b84b3006bcfd505d542e9c1b121c560de1a1b3058dedd7029ed18601b20c1560de78bb3055881138449b6ecc2250896608885faa055c25d3c536c3a04dd8db70714e6138d454119c7a2a0e723cdd8f2b1514e0f8818a75e246c63b65e5070a8432b1a01af92918a2bca109eb86565714df246,0x18a18a7c0005b3380047dc9e000112cd8000e567000912f3c001d919c000e224f00051b66c003c9b38001cff9e03ffc4d002001168001cd41520136d9b1009b8d588039e8ea40186f152011c21b1008e315880311eea433109340198905a0044bb05482d7666c416bbb562089863a9043a1c5482d0b86c41686456208753ba98d8118c3a29bb5e2236055f0e3761bf891bba03c496615fe38b3a6231e59d3528f005013ca802c9be54bd807f1c6183d18f30c20947821439e5410c65f2a6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r05_5 : G05 := gr 8 [0x7a8400013340000094a100021f4e00013f270003e294c0014df9a000fe7d30051386dc028b3b6e03b820b3009b6cd9004dc6ac8077247660113a1b0008f5bd7804519ec000f9ff540de1a1b706f12edb82da382cc16bb33640b5ddab205b4f1d982ce986c0168aef5e0b3b27b002dbdfd5453937a0cdd7f191e6f046d843782574245396720cdd808f1ef95df7821bbab7c54b370fe4e2cf1032f1678c2977ce7fbca071af1e564f42ff27258b419792c5c14bc0602de5048390f2a6,0xb4aa00003034a0002e6a10000d453000762aa00027934a001d9ea10009f85301b134e840cec7b4c06c544a8033b2ad2803bc46ec34f2777006d271b40201aadd8042726ec3538c77006e4b9b4020f06dd839d64e841761fb4c0e7604a805d88ad282c5746ec20a4f7700e8331b407150add82cc226ec20eb47700e9579b4072266ddc6c080a2229b789103761d48f37846ac84537dfa106ef9191e6eee1d908a81534222605424237dd87083e24098f0d3c82cb86a70b65d03a121212615838422ea64c784149165c20eadb2e7]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r05_6 : G05 := gr 10 [0x5085280024528c2d98ab44000e6f25000efe528004bb28c0044b64a1a7e60aa0d6ba19706b6324b81316394a171c082c0d422e95018c0528c131c274a1a9c30aa0d7a899706bda40b82e5f71581aa2242a082bd05504c9a0cb82650125c0ec5dca5053fa4160417674a811e9a9460ec8d3a5083ab85504d114cb8268ba05c0a92f8ac083db2152211fe246256b390c531848094427e6461b27f522d1099092312b893862995fc448d79fc050b31c111235fbdc1414a5980a17b23222452be38286,0x27faa000154050004925a400251c9205b18c688004f8b50002834a80006f45200034f29035ade55e1ad704390d6baa9c8276736a035affa5e09da3ca80be04096868a91690345629481af489af0d7a4c5c86bd470e435eb285e17de182d0993195784c9910e4264d2a72118a8da809939e978462bf2a0201f825a0d8d85a406c72a5204d0f26bc2687b17213445c3909a26a17840b560b629dd882114ef1510895ac6c644ad7f2306ec6501c6c99ec917b859c429b268d2462a18b121150cdc101bbb6c473e150e44e4390892121c88c901eec74473e1c7404de146f2272979049094bca64810c4ea239e18220268]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r05_7 : G05 := gr 12 [0x5ed30012dce78007387480045e5a30010fb51800b536980e3d2b760447cbba0362bed801c7d1edc07eda16a07192cb70369f3da81132ceac2e98073a0744d1bb0379a1d80451556ec1cdd17740e763db008a303db82e9e42d4227fd96e0e84a7b50739b9d582abd0e7422d723760ea403b08a6d8647453995629156b17088ab59f908a72e044c53d21e246ef6971b15193b8e8a8648c50f9ebf25cb4d3ad2e6ada97962450de4b992425a5cc653af2c6,0x193ef32904076c9a066538ed02cc80c30003e3e300307821800d1d72c00611316019250f3400e8e89480790cec00f73ef60049b44b40c22adcc06d5b9ca426e29a6016c9f63008730854844dadcd02621183016179ba90b12258c06d69fe602b2f4160185de3308bd7148ac53a06254e2829f2f1dd78f158d87f3caa2291725cf3263e2e87bbe8173a75b3cbc55a0ee563551d82b19d47c958fad258acafcfce5656c3902a5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r05_8 : G05 := gr 14 [0x50cf80002c07c000124be00058d9f0002ce0f80015f97c009ec33e004f701f0027a92f8109f0632084fa0190427b24c8162acc680b136f34058ad21a02c5668d0162b92680b15503405948b1a02c9c7cd01652a8680b294a340594bc9a02ca400d018a0cc680c4e6f340628521a0314268d018a192680c5050346ebf4319375fb00c9bafc9264a61f6634530eb79a2987e90d14c3f3468a61fc934530fa81a298cc58d14c623e68a63354345319a51a298cde4d14c660068a75a663453ac379a29d6a90d14eb53468a75ac93453ad281a7183540038c420001c74850007,0x13d8000088abe00028e6280024df000013bb9200451ece00044dde80039a7240092fd9c009d85c9013b1b670015d6ef401442392027a96ce02c4d5ce0213cd294109e1542085090a102c655ce02148729431e9575602d760af016bb0d700b62fedc05b4796e18f7ccab0cc429d580dac22bc06d6135c03b14fb701d9665b8662dd2aca61d57386ebef4a5375f65509bb014284a62357386ec1dca58a7275d58ddc682bc6ee3435c3772ffb71bba3e5bc53a032ae2af12756380548af1c02a4d70e12e3edc709a196f157bb4ab8d36fe430004a8204014c91027]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r05_9 : G05 := gr 16 [0x94f14002772920013d9c9000664de80124892000929d9000ec4949007634e480281c6f404f47490027a66c80427248e02139a670109e624c084f2ba00427b5530162c266c0b15574602ce983002c9ccd98164eaacc059d9f601627899801b120180189d06cc0c4ea566036277b00b3b24cc1baf82470dd7c53386ebef126375f75d01bafcaa98a6201336530faba31bb46c1814c6266cca631556637690fb07c9684cc0dff200c0a758836653ac52b31bfe5bd83e5ef266234cb57166,0x762300023f1180012238c023b22430149ec2600a4fb730052bfa980295f1cc0120eca180907370c0533f998029a084c006c6121804c5e13002631b9801339d4c0099c8e60037de50c01bedb8601379ccc009bd4260162860a00b144950058c042802c5fc540163492a00b1a60500013282f00098e5780073d2e4003a00720015dcb9000602578029b40bc014d895e00f584b9007ac81c803b9b2e4013f595e530f18282987925414c4410a0a621f150531224a82989181406f0aa0bc3785395e1bcc74b90de6401c86f1572e43777095e1c56502f0e2b22578729412e4394a20721c9decb90e279657c69b13214001289100009500800011644000469208014a99048]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r05_10 : G05 := gr 18 [0x160c0000445630002323140005558000154cd000052a6580050ff44002b8ba2001264ca000b4b6800034f32c01dbb9a0009dfccb007667e8803b95744014c199400ef26d0005072658213916a00b16214205920ca0042968d4016318e840027816e02e138b90c842fdd0642e26e80025435c0016d8b70076285b80ee722e4344baf741a2901ba005324d7003bda2dcdd7c0b50531010a1298b86501bb0a46a0a622c7421bc340b71bbdbc5cc53e27eea29f793741bc221ae0de32c5b8726f42dc70a81173161617ba8b0ca0dd0715726b8393dd16e3cf148888d36a4c600071e60c01ea13067,0x12498a006c505100367e648018ca92c05149a82028df7c20005a72680000f11c0289c0a201458cc9007b69258038c150401cd5f84009ef64d00277e2382c4c20841626485018eb2d1e0c76d1120162bde940b15ec4c1960ee320c7ff69a064002cd400b1a866000b4f300d3f331906761f4d033b1366a00a79433004f7b98229b6208514db485114db6d1e8a6ef11214c3fde94a61fec4d15512e328a78169a453c12cd43810a8661bbacf308b37531945722f4d22b91b66a1c5714330e273b9846992004479e2460e7]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r05_11 : G05 := gr 20 [0x7f658009e52f40064db8e02a02bc4015765e100769d7200319cc8e022b154700cad3658070cfcf00566077a016e11c70c76275482167aadc327b475408a941b704028dd90201e8ec410ab437608fd6abb02b209d5816a386c00bf0e56018c2879d0b8d32d386a08baa434f3415514dc8ea93764d55bc54b78ea8de32036e558a1bb22ac651d89bb1586ecdeda557639fe53ab2996f0d814df5cac1f7900f3afa1fe5a78b393754c59a782a804ff171a6,0x2f740045fcd7e0004f5ca00027ee80007aeb38053b998200236dbd00117e6700a8ebf0404ec1394027bedca00940863806ef2734037a6d9a012f67c702c4c55b81ffec6d410ae2f72059449bb056792dc02b424ae00b1c0b6e08042bb502cc49dd865a8eeb02f85cf5a040019bb0200c35d801888ea8a61d156e5584b1b537636bdc94c6526ece27dcb70714052b8298982db95624aed4a63b2777155a7bac7d6433d68e26966ec71378d761c11a3aa00045fc7000235e24002697146]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r05_12 : G05 := gr 22 [0x4f755880006b4cd002eca6880200fb2c005247a2002479c80016ac64802197f2402eca38600a1e0c700a076e5804525f1c019bb188016e7fcd0069ede4063ab36bc0fff15680ac606ba002ccc5d817ad32e80aa1e77002c920b30c785c57065281ec433774f5c191e00b1007179d486b647ebc0787a16800ee0fbb01ed65d9c536c36bcab0915687135c6ba0e048c5d94dc132e873d66770376360b38a707c57454e91ec62b57cf5d150e40b10e4939d4c5b257ebc70bc21681c9d8fbb1c3a85d980007323c0167371e7,0x3ee8009b24b3c04f49e980279984200291a68002eebf400043919a02478bd2014b73e2004bf1f48026386880150a6d0009ef8268069dad3402d64198011303c2008c15e6863b0b6e033245e72092f77b602a833dd00e9f0ee804ef116219494bb90c9ef25c06476c2e433fd97700296abb20098a5d906a4f0ae03587397200b9f3b18a6e36dc45609bce4df3e6f6c39eaa7ba1c2101dd0789c22c62a731773152e24b88a86f85cc57bc2ee03c8c57641ce0cbb28b42015c45acf72e438d2e762028b6b84013b2e48001856e4001c58f087]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r05_13 : G05 := gr 24 [0x12e8550009c5aa8013b0d3400a013940057d04e00280a6680161cd3800aa92940056564d002b76a68000e511c0000468e0000b0c700020ca3816260d340b1593940592904e02c56a668164ccd380b2012940591164d02c8d6a680b21511c0589c68e02c570c701646ca3800055e8c00105846530e834d2987e4e514c5e4138a61fa99a5318334e298a84a514c585934a62d5a9a376294471baf91a38dd7ec31c6ec6328e1bb0d7a30ddbd611879d65e8c3cf8d8466,0x159b5c004ce3aa002b62d5002599ea0009b0b5c009f0b960276acc1004b6fe60027fbb40000eaf9a00aeadd0013af7e900126af2000d0c596028e5bc10006206681629172c31d6d98205d19fcc0428576800b305f3410bedba01674afd2018735e40168c8b2c3206378202d100cd002403d2001207e780004d14c00112fa62987a2e5c536eb304a6ad3f986ec06ed01bb32be69bb3cb741f2f45fa437a8abc829941165c53cd6f046ed6819a1bf787a40dfbcfcf06ec7a29837815f4c1ebc47a40f5e2fcf079daa2983d0adf4c7]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r05_14 : G05 := gr 26 [0x1de980000b54c001427a6000a0553004edde000276b500013cd78c02763c44013b2562009d9771004ece788022864bf01400a2200a008b1005006b8802804bc401191e5f82139ef00109cda80084f2bc60c757e22063ac2b1031d63b8818eb33c40b13925f863d3511031e9c58818f4f5c40c7a85e2058c3f2fc2d876f440628249f00001bcd000283e68dd7c77806ebe2d40375f75e34536cf11229b6958914db5dc48a6db9e23e4b292fe29ca288914e522c48a729ae2453952f11f26cf97ef9c937a229d6924f86ebede6837731f350179f7a22daef24f879d1de683cfc9f347]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r05_15 : G05 := gr 27 [0x110da6000214d7001c94eb00115df5c008db3aa001cafd30024c2eb809d8773000009fa20000c4d00136c4e780006d32400a3d1a2005c2dd10022b8e700a56d330002b49a2001571d00005e4e4863ab7730058a1fa202c584d00b3624e780b19d3240b1951a20596edd1018518e706429d33005b4c9a202da31d0016844e480001327000036950000bc9a80000e050800301684002b433914db1dcc1bafa7e88dd7f1341f2e3939e3760b4c92988d46894c6fb7446f48e39d14fab4cc1bba52688ddd1c7406ed593921bafcc9c0dd89a5406eed26a0376281421bbb85a10de290ce079d232703cebe9501e8009a80f3b005087a0116843d13c3388]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r05_16 : G05 := gr 28 [0x43b6980024d34c00927baa00497ed50053cee88013b9340015023a2004f9fd0013bba6100146b32400a3d792027877c2011dd6e180028632c0014af96000b2fca00009fde8216177440b1349a00858d1d102c52fe8063b0d3080b18d992058cabc90c769be1058e9b70c059db19602cf17cb0167f7e500b17fef40014294a000157a0000567d28002c2e6cdd903ba2530ea4d0376448e894c3d7f4229b8e98453116cc92988d5e4c5375df09f27fdb86376918cb1bb4abe58dda8bf286ec07f7a1bb994a50dd86bd006ee93e94377517361e7e54a50f3acbd0079fc3e943cfe97367]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r05_17 : G05 := gr 29 [0x8ea5700020cab80025a15c000407ae00048bd70003702b8015ea95c00a5b2ae00582857002861eb8014d2f5c00ab40ae0004e545000464e280022431400057b8a00051e45000317a281649a95c0b1b32ae0592e85702c5c1eb816382f5c0b20c0ae02c9a5450166c4e280b354314058efb8a02c9de45016577a280c6195140638938a031c10c5018b1ee280c62791406335e8a53176a5729894cab94c5fa15ca62107ae53130bd7298ab02b8dd8f95146ecf938a376790c51bb0dee28dd9079146eca5e8a37b2a5451bdb44e28ded943146f60fb8a37b2de451bd9f7a28f3b5951479e2938a3cf110c51e759ee28f3b6791479dd5e8a8]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r05_18 : G05 := gr 30 [0x6c7d800037e6c000c923580063acac000032d3000098e980005174c000159a601d990d600ec8f2b0013bcb4c009fe3a6005005d30027b66980000cb000002918c00013dc6000098e00000517000001598000013dbe09b1286b04d8779580b1365a6058ab1d302c562e981628b34c0589e58002c608c60162fee300b17c700058c0b8002c56cc00162fedf00c4ecb000629918c0314bdc6018a58e000c531700062859800314bdbe00009eccb75f44359baf93cac530eb2d32987d8e994c3f174ca61e59a6375f32c01bb024630dd80f7186ec06380376045c01bafd6600dd80f6f86f5be58037af08c61bd77ee30debbc7006f5e0b8037ae6cc01bd77edf06ec2f66479d165803ce9c8c61e74dee30f3a6c70079d38b803ce92cc01e74dedf079d5f6643d887b329]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def rs05 : List G05 := [r05_0,r05_1,r05_2,r05_3,r05_4,r05_5,r05_6,r05_7,r05_8,r05_9,r05_10,r05_11,r05_12,r05_13,r05_14,r05_15,r05_16,r05_17,r05_18]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem rs05i : rs05.flatMap Group.ids = List.range 31 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
abbrev G06 := Group (codeRow st06 st07 6 224 8)
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r06_0 : G06 := gr 0 [0x2484020009ba00800214a02fee58102bfb98680afee4b282802c1e40200b11200802beaa0301829600405f1fa01018335004060c5c003fc039008ff034803018389800fefdaa0301822100408a7b8010223d680408aa3401022a6f00408ab8601022979001a4f5580069373e801a4f7d400693dd7001d169e402745b12009a4f926007459aa809a4f3840069e4ae001a77a5a0069e54d001a794bc0069e5a1801a790e4005,0x9e81001527a1e0005d387001140a0200471781000b4ce18007c5587800b57a1d1fee36930213cc2620b156ea282c7d928b2017269302207b26219d7439781c2e824a070ba1920262cda6809952c9a06801a25e87a8f6931bafbc2628a6feea2a29e7928a87d1e6931bbc6b26315c7839795242824a5490a1921bfebda687004ec9a457c2a25e4,0xec018015248200054b009801531626005f45098017ce6260046dc018011bc606007d0908001f3f620007c9489801f280260b14c42302c53428c0b1f592302c7d128c0b3e04a302cf8408c0446b1128111a724a075bcc9981d6f6066071f4499810a5324a8a6f4423229bd428c8a79d923229e7128c8a9884a322a62408c38e0f1128e383724a54e0cc9995383606654a444998e30e324a5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r06_1 : G06 := gr 3 [0xa84850002296040053ad89001487a0e005c14838011406060045b98480050fa14001c7381001c542240b61c4a402c7436880893459802e2b82900b30dba201b1212680a1ea99981b34fe6409d000990112a824806eda09a22af112908a778da21bc0c16608ae560a422a2d6e885449849a1c239a66654523f991c0ff026438e4e092151ca82684,0x20a40028b6b8d80010f62600508085002c6261401815b8e0038ad6100150a7900059052260b1cddae024c4069208527fa98a7b8e2b40b64b8ac0a6c6feb40c1d2dac09a7eae6a06bab99c032a132b809b258a9a29dd76b86fa0c1a49bb08fea6a948b8ad22afce2b0a90c3fad22ddeb6b07424ab9a950fee6708c02ccae1c08862a64]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r06_2 : G06 := gr 5 [0x9e0363402787b0d00a1ea63402873f0d3fb174a2802ad7e0d3fbfb1a2802ade90d3fbfcce2800e61a8d003995e3400adc08d002b54e3400bfd78d00300523501c42d944070e4c510a60861fc8b003a350a60f11fc8b01ee350a26881fc8b393a3522ce138d48d0a005122ea7b8d48baada350261ae94409844e510b9d2b1fc2e75967f0b6ba81fc90bc2050697eed941a5f94c50bcdb861fa8d963a34bcdbf11fa8d97ee34bca1881fa8dcf3a34a373938d28fa00050a38ffb8d28e40da346a1c6e941a86f4e50be182b1faf861967ebde6a81fa935220507,0x7a087469d1be2d1a94a38abfbfa520a0017900746ab43e2c00aef887002d4421d1d2b4095c070de0532349a313c7fc8706f2000e01b8fefae21d1d4b98158ff13421d1dd29895c0983e25324378713c83a0d26f20f6f89bc77a462566bfb40959a5f8e052a3ef2313a1eb3706e87bba01b9d163e21c6c1b98159d17c421c6ca298959a86ee252a4dd0713a228bd26e88b1b89b9b2e462565]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r06_3 : G06 := gr 7 [0x9f58e80027ba1e000b148900053520e009d9d8e802765a1e009ebc89003b5920e4274c9838fec3523a3fb09f878febc6624059374a1822ebe29c454d15a70902cb68606271ca18264e229c4625a5a70927b56868ff9c9839d12c523a744adf879d1256624531874a19bcaae29cabbcd5a71c640b68653ac1ca19c00d229cac9565a71c88f56864,0xf3c42a1a029389888005502260012648800a66022200169389804c4a62200edd08980298322001372088803bc8e2642739090109ca2e3e4274088f909d38e400861f4aa82cc26eb60b33bcad816726278086680aa824ea12aa0c4e13ad83144d2b60630409e024fc42aa8ff8909023fde2e3e8ff9088fa3fe78e406ed1b4aaa2a2c6eb68a8e3cad94c8662786ed640aa9bea912aa8ba893ada2eaed2b653b5409e1bebb42aa5,0x4861400574a8c0000ed6120003d685001d97a3a0013e487000499218007c558e8005b4a1c427234a609c7116a82a7e5fab8a9ff96ae427522a609c8262a80726589e8a1324e9e284e19a78109a265a8ff734a62363016a8a9d8dfabaa76996ae8ffa22a62364162a854ab589ea3af14e9e8ebdd9a78e303265a4]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r06_4 : G06 := gr 10 [0x269080011761c0027928c800a46242026d6d82000883e1c0280098480a76ca131ff8099c823b3c2a008e45ca589d6ea66f2015b29c8242fe2a0075a609f0a1333ea0286205a809610665687b2c99c9bd72c2a06f541ca5a372da66e87d0729c9bdeee2a054df609f23af23ea08ed1c5a81cc2466564,0x13cc21e005663078004e82191a81bc8a803b8621e00f3e387801898219203d4896c8c086c4923039812178b4c21f20461016978cbee1efec7ec858f3f0821920dc3096c8fbf0e4923f140924838e425aff16ac85a1fe0225aa3a79b1228ea4604892c77087a2003405a92cd3b879365fb21658aba0862225bc25aa49543922925b0248889e50969379ab2165,0x11090c69df622c0045bc8cbfbf06228001f9410c6ab4322b1a81448b003e2424200e4a48c80434f2432301a09f412169c6d25c81025c974a1096427e5090c8d325053232b101f0ffd192324292fc90c8fbe127d05734f9b49c12d2972718d025c90e470532418c41f28e9c827c852b271b2fd614096bf62c425a400d4242a3f21414a8f42407c748ea48ca405ff242a495049f218633e6cc094f4a5b02a44096a4de9c14a92f9107c5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r06_5 : G06 := gr 13 [0x12389000bb1a240277a68600754622e01346e8400ab0161826c41b9a09c2aba6442c35aa19164d329e458d16a7885cb0e5e26f57e9a10bc4c287034ed9830962c6a842597a4a1234cf6e688d7a6e99241216a86ac030ca7aaff35a9e560d0397a3594fa68907630a19ac26660c73101aa11cc7292844,0x2ea400008978c00013f240001dac8e8008e3e3a0276068c809efb232016d088f005b9ce3c4536c6a348acb9276454188aa9201872b6480787ad914f2b28d22b8c79d9151ceeaa4566f79ec922e6283248d03a0895a6ae5caba686a328d619276abb148aab1d8272b6c76207adaaeb1b28ca35e479daaedbeeaaabd6b79ea94c46282a53283a09cbbaae5c5,0x28b40e0027638f80078181e00168609009ee802001bb138f0030de8100b28322b914dce88a271bb7270a633809042c3992882144a0a842754898821d6989f21d0672009ffba8a71e19b89601a4d8c848a82b22baae9be88a8d8b77272a39d8090904899289bb03a0a88ffa48989bb95989e898b2720239baa8a66ce9b896150618c844]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r06_6 : G06 := gr 16 [0x59299080a2dfe360049488e00ab4c62201ceb58d00602a62e013cf090803c1f23c0162798f0030f1e39231555ab036a6feba4538b3ac917a7e2b242763ca90a4f9b69a29ee4cae116d6a29a29b1bfae0a5bec280075835a0c90fe7eac43d620a928eeb56ac8d043faeaaea1ceb2ac59b8aca3fecf2a48fae2da6aa52332b8ac2568a6aa430feb88fdf70a015374d682a4e51fab2456c82a45,0x13b7e3e0053ef8e80a77c62e0013ff8f46abd522a013cc38f803c5ee3a006b748b802cb9e3d25c64799c9854967860f1db8fc8c09d27b23088f92978c24e3b1d4768974805d722e3fc2a78f49c0bde672701a49e48fc0a27b23f51792c7799425cbf568799afe959678ae76db8fa8e9fd27aa3ae0f92a4b2b4e3a6c17689721f48722e745ce78f3024cde66c091e49e29256a27aa49a97929b2d9425c5,0x65207e480278bb1780c96b8621c4196978d74646563895129887c0318623b5a6e98c5cb9c84930736f93c6775bc57127b2a00057943e5e1155a71889e8b1e5e2d284f18c3b2980172a9b77924aa140c56d9c75185cbd091a00db899f122ade01c5ec2a38e17b70b2f256c3383f98b17f5ae62bc1f9b17b4326be5e4]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r06_7 : G06 := gr 19 [0xc7f149000113e2900df284b421c759a40185458a40577c69f09231b6b4065c192d0936e66b418b1ee11812d1969001f44ba9011ca24b4230445a401e83cca40749912d0456da4902f8e812404cb83e7c2cca09ad0b46416b412a179240c48a7690a3bc76172adedda5cf9146f942b05e96a4bfd1e91f2b19b46a4a5a0eb173045fe47c8a566d91af0d71e5cba04b9292ea89d6a45,0x3772e5188d2c1f66a0007461a00c8e108a1ed319228d410a66b1827911b8e561326201e6299a0119cf08a2016c822c6585d06e15e5d9928a565325722f00916c3204d05306c4c90049337f25b1771bd91a98f10c62bc593d952fca4ac6ac4f1751a2f2b3a654bfca6b9aaa086ce62c682c41a47f276216d7bdf012ada5bce564,0x1bb03da20013f82a202ca69a6059b21a441bd79d9806f6436880078afa880bc83699166502930e3c102861d3f69a7075251a9d1697e8930e4871e8618ec319849723825810edb5a9843de4aa6191f1598497ee4e58a8e358a1b084cde78a9163ba1a9fb7ee5ad5c94f972e60b4684b98caea1295f18e164]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r06_8 : G06 := gr 22 [0x9d910763ca10f1c9b0089c926c51b3a49aeca9c8f14fb339d0846982751dee0424c585f7c741ffd241d47a0442921d13979d87e0fd2720b6ddca4ca1cece772641a81cca86cdc772719cc9cc2cbb920cbebc170336d8d7076db14609dafc2bec72bf5a579ca339edc929ad3d89d264b4b0744,0x1646ab000043fa2453a00e943ced79a8c6c3dc29400313aa3000a486b21e92c5a806f469298071432aa01c7d12b2228311a6457bc12751c0e319d03b65aeb00e83dca21162936a20dff84aa04a03228c2dd7c9a831e942aa48ced629c22a53b684c51329aab0ec232aa60496a95354bfe2a499299f9c27ecd16844,0x702f800044cbe00321e36000ed54e2003c31b885ab204c61ad8f83386b666cce1089c12f02b2ddabc0b77782f82b2efabc108a092f02de06cbe10fc6f3882dca40d810fd84388d3fae04c34ff5b130defa4060f9691c058ea98246032677f150f18370843991df210e648c0843c6161213fc581c164]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r06_9 : G06 := gr 25 [0x1b1ec20006fcb08002ba2c4000a7631000066ac0000299b00000ab6c0000214b00027a42c4009e1e31001416ac0005159b000145b6c00050d4b00213d42c4084ede310162c6ac0058c19b001630b6c0058b94b00dda42a04376a20818dda85606376a09810dda87604376984810dd80f60237fcb2810dff7220637fdbd818dff6c60437fdc5810dff4b20437aefd808feb5ca043fae88818feb9f6063fae71810feba16043fadec810f3a6f6026,0x30bb28000bf4ca0013ebb00004f74c0009dbbbf80276b4fe009e6bc000a7670fa029daabe80a76f6fa029dd3be808c8f2e4084e7bbf82139b4fe084f2bc00644970fa19126abe86449f6fa191293be858c3f2e4530ebb8114c3ab404530f6b81c5383701114e0ea8445383f61114e113843e4c37208f9c93791be7289244f9358f80405e7de47017ae4913efe93e005,0x113bac0004504b0000b61ade002d99b7802762502009da9c080278d108009e6bc200a9e32f8006d00af801b43ebe02a79bbe021392502084e69c08213bd108084f2bc20647132f805a7c0af8169f3ebe191c5bbe14c51062053142e8914c510624376423848dd9306181bfe589886ff99e621bff2b98084e4626221392798884e7ae604]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r06_10 : G06 := gr 28 [0x1cf8c40008ea320000db0d6000a5235800495ac0000d5f378038a55040051964080281a1060293a04f00189fb06006279c20002d32be089355410163159020851284186421813c059d3ec181674e70802d00caf94c3cde26530ef9038dd7e701453109f078dda63c1c37fc802407134028c1c4d0622871346089153d7c930feb5009023fdc0a308ff7188a23fdd822469e0f24c5,0x164f37001d23522008e79c8807e8497c05155748813e98f221b874d5c06eaac770188614d88467be8f611e589b7047de54dc11fb195f049094322120e2ddf0499431220efc8cdc0dee53282519c20a094698d0825152109c945d3307237e64c9c0f01f3e7252dcc09c14c2250704,0x71eb58012c3af000008eb78006162de00163cb58013d3b1803b38dd08015e233003c233d080275830c004810b70019c6318005b3ccc016283b180b644dd08164923300b72f3d081760830c030cd0b70168763180595fccc14c3c263a5356908894c9b063a1c46509d8027fa6a200aeb9a88860442760850a9a88217de6a24]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r06_11 : G06 := gr 31 [0x59ac8000120320002cfac8000af832018a16ec80627e5320662134cc1988c3b306622bacc19897db30664894cc19929bb30664a1acc199355b3023b46ec808eca53201ffe34cc080003b301fffbacc0800bdb30202594cc0809dbb3020271acc080a95b31d398f61a530fbd8c14c6656305936c88c05b12f64416ce959116fee223007b1fd9101eef56445,0x894b200024dec8009db0d0802792b42036511c600ed53b0203b5a8c080d9783180059e0c780162bb20005908c80000ac2d8084e70d08213c2b42089fd1c602d983b020b6668c08228283180594a0c78164dbb200593c8c800b1dc2d8530e82901baf8c20e530f51901bafb2a0e376a20880dda88632009d81a60027942980059e098021390698084f10a60165282605,0x4e8f40000183580050aafc000b0db28029dc34800a1b8d5002816950009f0c5300141911600b13055802c4e744005898c700168012c085830d202149e35408511a540213f314c058b244582187c1560861f9d10164d631c0594c04b1bc11d836530ebe0f8dda3c20e3772b0098ddd06a42384b402d0726f02b315d130a50027ba48a00b130a2109c800b426c280acc7fdfc294084fa92282187c2885]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r06_12 : G06 := gr 34 [0xb00f20002513c8003260f2000c293c86627d4e6198a34398662a14e60629c03c818a544f2198ac43985b29e0da1993cd398665030e619945d398665270e616d4503682004d4e6080174398200714e608ee803c823b844f20802043981edee0da080b0d398202d30e6080b9d398202f70e607c190369b266002c6c99110b0dd97e03069d8f80a0ddbf403016c640118f633e03016d0181181ece00464051b80c01ef560465,0x1ef9378007fc6de0362494500d8d07140055caca8015a4b2a005505c48008eb0ec003419bb800d16aee002466bb022742514089e01c5016422b2a059152ca8163f171202e86c3b00be366ee02f91abb80ba49aec530e808f14c3a241c530fd78c94c3e0e3c530f818714c531612f98205953faf316544,0x1776fc004983bc000abdefc0362f5ce8662466e803b32fd6001582b4003c0c4d60026ecf3800499fba80e3e3f3a19abcfba001e7c340089db5ce8200166e80b63efd6016432b400b7184d601759cf38030e5fba823293f3a08230fba016d2c3403760cc8e94d5a7e345310af9094c79124237abf38e0ddb03e3a0096df9d8027fa2a400aeafa9017467e760850a8a90217dbea45]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r06_13 : G06 := gr 37 [0x4527bc8011404ca0000063780ec4995000a833528014c4134198b1eb400140f51a004fb04b8669908ce0062b245001d91d280000183802d8799500858f35281637413408025eb40162bf51a058a704b8207608ce059d7245016c41d2802c4d8381baf81a3e6ec88c9094c64cc1514ef288b8dda4681f1578a71a8715f2098004ed818c74a59c6a240888260162660625,0xe18d6001d8ebf0005fb8de009da454802a12946036686c580d95031a0053eb4c8016285220058c84900010e0e2084e645482164294608a146c582280031a058eab4c8164d85220593884900b23e0e26ebe06901baf8902714dc088e1bb2238143768e48f0dda378241c4d002907134c2a315834b1d08ff700a423fdf0a8c74d02c744,0x16c13800079bcee028bcbbe80a30d2f8199867340094de6e0023662bb86d3d6cd007e779bd8579746bc1207f9af03119fcfa126b073d8311ba0f81237d03b847a688e01176cb3b8499060e01e683c978ec980c68354967160e05fa06837ec3b1a0f15d7c683757b81608d649c5e4]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r06_14 : G06 := gr 40 [0x528f40014e93c800285cfc000b413f003b7196603b1425506785d13619db3b4980ecf4552009f0c5680d8f9d3400bb1556002c4cd5c0062c44e80168013e0b14865982d8809540aceb44d82b21ed260b6491548213f315a089ea74d021af55580861f35701676113a0594c04fc5371e83714ddd388c53e280343772bc0f8ddcacc4115d124a680ec40cb400f6302c80d8ea09000b13c2347fdf929a0b61c32d02c73c0b2089e682402187f08c6,0x2a3b0618fbaab30001b933000313ac60062736be01e2d6af806557b0600f324b7006671b1801bbdfb706990a6cc01bd4bcc063d83ad80deeaac80642507740e47d9c802b6aef721ae462b603534d374376624a194c7eb2aa58bce2a70ea343ea8539a43aa9649a469c3a5838aa0e221fe871d4198964768dbe584,0x3fb0802d5a9c68001aa32c00327fcb80aeec6e40195a1c20064262d80469c6c680668532c01bd4bcb837e63ae00b2821bb041c02ee60deea5ca02c72df7c0e3e01ca03f7816e00d0c66bb032bfcf7c39e0cb9986ec26e683cbede9b8e848027c534b6baa14e6bdea81ca7df9a09a85225c26a149958159b9a5a4]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r06_15 : G06 := gr 43 [0x61dc5800175f2c1949d7c38062866be028207bf8077e9ee0054a84bf86a198ed201bcb9c50120b9b14136fd1ba82167f6ee0de652bb863b7df7c0b6f32c582db7a32c170b93bd827941abe0a330cb80dee7728914e293958ea097e8850aa639a9435abe805341a9a7964720a9e351d6f9cc4d031e0c19033397c7616a2564,0x5312e0060e05280c3d4f2e05d1afd280d44e14a06213bd2862c78cda0146f0cb8052ee11201566852810ce811203fc17cb810f9414a1b96bcb68387f8f120b78244b839bcff120e07e34b837f9af4a0e4dc7d2831bc212e0f4367cb8e794127a506a771e94bddbe6c34ff281b884adfe6e51ffef9e8d7d8f06e47e19c1e8a59efe6e4,0x63ddc0e8000266cf8017d175c0304164f81724b55c0618895700d1cb75c1a8cf43a062c692da01e5c94f8068fc35c048ff54f8120da35c1b8ce436841b402e8110b3dcf84e40073e10cb8c570446ae15c0f80f8ba04a80433e1573104f815a2507a195a709e940cab07e195af49f0d2fdd0ac350ea02b015f6b07c211eecab07bb232ac19a96c9e866a5e27c08372c1e820e2507c5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r06_16 : G06 := gr 46 [0x18eba6c380011b34a004501c005911bac6190a7bc38012a971200183ad2803b1a3081a2819b4004f4bf5001471cd40042dff081a50fcb402d8d9734084e69cb0173b06d80b965ccd021b6032c062a4cbb8339ac6e609db5bca82795232a063e14bb8dd7c768a0319a8a794ea0869637b247ab8def0d2ae377e3da280c8e329f19252893c8d2dc2522444e19e00d75c2485,0xd8d38015187520005c7d580113d70000298fd3800b4cf1e007c18d4800b56f5600f4d7cf0062ac334018befd5006577354011c6bcf006f5b3340b133dce82139af3e0b4634ce821b62f3e076821ba82887c2e60a2b83d0028d5c340078fe8ba86ebeae905310afac94c6a72b31530dba00dfe2829637b3afae0def672b81bcecba4455137280fa105c94c8d2fa25005d0a09e02140ceaa085a20aa80d75c24a5,0x117944190938b5000b4631c002d0e48000b48524013c8e41810086318018aa74c805b6e2be016d413b037600d3a0b13264706421a4dc0fb4f23882766b8ec0d3d3d5e06acfb0bc530e862314c3a9888530f712915750c298504ae61d1589f78a65362e928453834c701bc0782146239645b1d297d1708ff818864]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r06_17 : G06 := gr 49 [0x9daa70c0028e1c200a5aff0419147cb300cd2d34202e873d080648f73c00ecf8cc00502e73000e6efc3002e6f6f8016414c206817f2cc18ec65c782004677207f8ebd802cf6ef200b8df8c800d9423741ad1e4c780fde7f721bb044a714c6a16b671df04ab94db446b67192c3ab872ae429c2948c8a00203f2682085b73a9822aec2a64,0x2e7540296abc100bb9f318001f84d3001c3674c009e44cc803c7c732014ac4d5002e6f6fa03dff1c602c584740084feeca01fe35f5e082ba7b482bbb277003b9a5de032a7c34009e69fca45371b66600022ca71c77ca6b41bbb54ac1c650a2b41c0ca9ac07918c66516704c99802b5169c427f30a910b3d66a426825f9a8203206704,0x2c8fd5400077250202ef084080bb6cd1602e489468689792d200f21cca00504692a00cd8cbe0047674ee0e2688458376895340878423e82d2208e205b3453b069d218ea0675fcb80189d28e21902cd2f14d76048a530f702414d7864a317a5aa190e8a598a63765902845f00f448384b7c9880158108522b5b51281764f4864]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r06_18 : G06 := gr 52 [0x18ec42cd80bdd8b3a19138fb380052c32402e83ad100a3c936800eca4cc01b2abf441a359dda05e9f7ec61aa209dc8213f43320e2a45cc82ea443360b2c54b8822cc67300ec9e1b8849e1633a09d01fb38251897251ab6519e0dd7ca29c71dd25ac9bd9f02b23a339cac0f63286b037c39ca887a3772a63b1b99a8888ada6a7257c049e11782069c4,0x49348199919d906475eae8001d9ec500052c32202e83ad180091937a06caafd181b51a77a19eca7b50666107760b149ccc838a467320bbd21d20168612ec093f71bb0274152e80c59cfc502518972317f0659e9b28a269a6ca361a51578ca2b0593c5dac46037267602d484a8458881276062d29a848afed27a4,0x276d45b862747d5e18ed175b864f10f6e081e6cdb862ee836019a9f05b81aef416e1759dc58068f4b36e00b2e7db85b64b35e0abbcf5802fdfb16e0d9ef8db81f37335e086b07db819af615e0944035b80c93d36019e3502e8653cf2ba0acf432e8238d3eba0551f0ae80ead10ba190a57ae81911e0ba1a283b2e81a4b32ba0bc62cae836287cba4]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r06_19 : G06 := gr 55 [0x162e8e42801482b42000351d200076834e00142a518007088fe1902cc3500089dd2200f62dd3003c1fb0600f090c6802c5212e0b3a63cf821af291c0fb08850032742b2a06bab1dc01b2402ee05584b5f14d7562b45053b92514d77d0b8535dbaabc5395669237b144a78ddf22e8c3772c826453bd9c7315c7589b89b0a30ab2301c89f0189d22684,0x5303d70016f1b6618ee90db016a02f7a033335d98005b934605f99bd18062713561a2700da003bc872800ef69d281a55eb4a0889c3da82145d37a0e9e94d702053cf6c066c77dc83ddc8f56066c52da02567fb281baf90ae45609beac536fe6ae8000222b0885281ae8ea047ab61bb2a8ab8df5b56b6246c37ab8a7ae8eb923aaccab02ddc9eb04,0x280b1db8000be34e03186dd680c5b6f660320c8d9859ac0b100245adda80a513f6e0016cfd380cd8435a1a74bec9803d9035600e284c786a9ed726010a17d582c74035c0ddc44d603798a3580b30d7d702627e340094378ce02740c338098470b9826a403405049c5a686ee602b4031444ae45fbc2ebb180438ae80d6a82965072e1a686f355eb4032968ae465c2866d0a5de09f82c52d2b60b1e98ad819b882665]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r06_20 : G06 := gr 58 [0x2c939d480146ef44193b88d900c98e764195a43c38642f770c0144e9d6803bc8f2003bf60d3802a52f7a011557d380ddf937a19a8ebb483873bf380aba9dd882146332a0b3105ca8380443520bcfd8d1019b0d7700c598cd682567032117a9d9a586ebe5ab6505f67ae96c16268e02d088ab8167c86ae38a58fac8edd0a2b219eca1a48224ec665258348a58a7adaeb65,0x51ae5200b22274c02ed135680b9dcf2e0189cdd606787456c013f4545004fcf91c040500490042729221a3ab45d82eea157a0ddc3dcb038ad51300e09374f82cc31b24106bf0dd82cd3fee01a74ca449c60bf6b66c4860ab14e89249274973c2e1d14946b0377c8b2a87a229ea9161618a08726f349e1f618828023b080a84,0x12e43610034aa98602b658e100729478400a00d5e00070f37c0293bb5f009e751740156765f004bee7740267335e003320f7802b299df005cbe97c02190fdd0092d457c1c4f8d5e06f2ef37c1e433b5f078a551741d05f65f0737ce7741e16b35e071f00f781e6219df07489e97c1dc88fdd077eb457c4]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r06_21 : G06 := gr 61 [0x10fb8c0004fce30029e757e004ee4e0002a1377e004f9fe000b3b6b0602cf50c180b2c832802ca7cc700b2aef1c02cb5fca00bdad71e02f671c880bdacb2202ed77c48002a32e00002bfb60002b2ee037691ac18dda64306376560ca0dd92f31c3764fbc70dd967f283790f5c78de42c7223790f2c88de1edf121bba0cb806ec8fed81bba4bb8000c7d6185,0xa3f820002c4e0800c923940031d66500766439401d91e650162a92c4058addb1016320aca058d81b28163656ca058cfcb280b13cafe02c608c000b17f70002c5f1bf80b1816fe02c56cbf80c4ecafe0314c8c000c52f7000314b1bf80c5316fe03142cbf94c3e92c4530fddb114c460aca531281b294c4a56ca5311fcb28dd7ccafe376048c00dd80f700376031bf8dd8116fe375facbf8deb7cafe37af08c00debbf70037aef1bf8debc16fe37ae6cbfbfae9d60a00013d808013ff6026]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r06_22 : G06 := gr 63 [0x27518800084462009122d9c0241cf67009dfcd8a027aaf62809e84d8a00b0f362002b8dd88027f0b62858bc2cda04fee344013fdcd0a04fcb742815904d6c0566cf5b01598cd6c056b2b5b008e88ce416d69c36be4d22cda399923440e666cd0a3996f7428e7f94d6c3a010f5b0e801cd6c3a056b5b077a68ce4f9dc1c368004c70300061a30c0095eac085,0x1ceb8200077fe580027f99e00003de300001678c0000ace200276999e004efde30013c678c004f6ce20213cbef40589bbbc81628b2c818f4d5c380b3a734e02cea9d3863d3c70e163084c280000d6fe19887dc380d89134e036251d386622670e16c42cc28013bd6fe6ebeefbd14c3aeef2530f2cb245394570e3768dcd38dda3a74f14e531c3be4d8130a1bafb5bfc55e2f70e37fc84d38dff2474f1578d9c3be726b30a1bfe75bfc6992ee2c000a0d8100276d6046,0x4938e0031baeb800d0e7b002b86be90014cb3920114dde48040ae78e00fc0beb8057d97b018ede9ba01541872602c7f4c6816652b4c003364c90182dbf4c02ada9da0669fd2e8038231c68017a472514de29ba0e7aa8726376234c694c792b4c1be2e4c914e41bf4c1e5d29da45660d2e8381c71c6870384724000b8c8e80191863a4]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r06_23 : G06 := gr 66 [0x31baec800cd03b002ad63e8806ad179800d906e10000cd39200bd70e4803f02bb2005f44ec00b1fd318059519d6017b87758059947d1016681346003760ca0182daf44060b80d18637ba35e02ad60be00e08c318007c0cca0dd88d318531a19d614dcc7758531e47d114c7c13461be6e0ca14e41af44539080d1bef91a35e1e5ce0be0e071c3181c2b8cca00a2e862e5,0x266680003239a0032e4ed800ccfbb601ba0a66004d5d398019f6d66804d7179801ba8ee60067f719a01a35d6d80690b1b6000e6c4d01541b536000eb44d01543713602d4855680b55515a0033894780d1ab15a0346fd568097c056a00784d4d001e25534005f904786ef7b13439eaad4d86ef8d13439eb1c4d8ddbb155a376f945686f8c251e37e0ec568df84f55a1e0e815a8709f35341c28154d0703c411e0010d0080020924205,0x1d2e300004079a0296c3e8803f95fa601302ee1802aa4f8c004714e280a1ce78a00fd6ce6863b776e60547d3c3863b4d2cc05e481d38166ab34e18c827d8063211762191494db065a1076c02a07dbe8664f32e6199979b34537876e639e213c3c5375d2cc536981d394c7eb34efbcda7d83ef3717631504d4db45562076c1e4ffdbec561032e71589b9b300aa956105]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r06_24 : G06 := gr 69 [0x6338e0000bee40000ee3900005b3e380141338e004f7ee400149e390005473e381626fafc058b0cb58163ed6fc058f33b5863b282d418ead3b4863b7d2d21629b5b1863ca56d4193b60b5064e64ed2193cb4b4859e1d6c6194155b514c3afafc53100cb594c52d6fc531433b5c537382d514db13b4c5378d2d2f92f35b1c538b56d5152ba0b5454a74ed3152cf4b4be5f7d6c7153195b5469b5262a5,0x85fe58001fb396000b2fe80002af3a0000169e680006a39a0001f9e680008e39a009ed7e80027993a0005029e680141a39a0050b9e680143e39a058ac8bd01628a6f40009d9d3858c45710000a18d380029a74e000aa8d3800052300009d81d385b12f710009dc0d380278474e009e50d3801402300530fc8bd14c3ca6f41bb959d3be4da57101bb998d386ee7a74e1bba28d386ec323001c4d01d3be728f7101c4d40d387136474e1c4dd0d386ffe2300feb6488a0f3a6f61a000b20818027b22066]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r06_25 : G06 := gr 71 [0x9da1b20145195f8069d817e01b58f60006a65592015633e48041b598a02c5044b00b16c13e02c5e14c00b2f994002cc43cb80b316932191f1e5c06487d572191e8f5d800d0b4ee0024bb3b0dd7d112c375ff04f8dd808530376626500dd9a0f2e37669a4cc543d79711512355cc543b3d761be3ad3b86f50ecec4,0xb5e4000a48f9000a0bae0002aca7800271c3e98026cef9802c635c800b1faf0802c5bfca80b48b30802cbe0c900c44ef3c02f98fc800be0032a02fe03c900115ceea00018db8800accee2004c7bb70dd81d72037622bc20dd7fff2a376c6cc20dd98832437ab7bcf0de4f3f20379240ca8de610f241bf4f3ba86ec436e21bdab3b886fefeedc4,0x1c99e001436e300050c790000e1263809de25aa0293a0660004ef37e0013b3e0063b0e90405da265400b154144058f23d481636e54202c9105180b61f30218f558b3800168d140363e74d001419f3a005067458013b611c0000002fc5371e904535f26540dd7e4144531423d494c4ae542376350518ddcaf30314e598b386ed48d1437fe274d06fff9f3a1bffe74586ff9611c1baf802f801527c1e5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r06_26 : G06 := gr 74 [0x450ce200116bf880021d6eb80088c3ae009db06b8027a1bae00bb09e48044edb7e011410df802ef639202c4c2d701626c34802c591d7016292b48162c49da80b243b7a02c968de800160312004ec1cb8013e432e375f02d714c3ac348375fd1d714c3d2b48f931c9da8dd8d3b7a3763a8de86ed403121bfe41cb86ffc432e0001498c8001602124,0x1dc96300076839a00186e6c004f1c390013d22ec809db63a8010a4e60004c0fb840000186481767335402c5985301777bd5a193f2ec300013b37a02cf10ce80b3c75160000184600016bd22198b22b4001410f1a004f74c814d7b3354375fd85314d8bbd5b152f6ec306ed1b37a376950ce8dda575161baf984606ed4bd23157b62b406fff0f1a1bfef4c800151be245,0x9eecfac001e13e68011bc3a0002341ed80260bfa00299f8eb009f09bb40050b3ed8028873b60095b0eb00a0c039800bfa4e68042fd3b618eb49c980007c35402d094d980017e3560321dcd980a19236e000c04d48017a4352027928cf06795a72600abe8d5002a6135714db89c986ec5c354376ad4d986ed5e35637bc1cd9878d7236e1bbb84d48703843521e28a8cf45756a7261c5b68d50716413560283008d00a0c0222000c04898017a42266]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r06_27 : G06 := gr 77 [0x1e3e638006455aa0023a66b8006511a8013df46d80279c9b00166a5e000454b39200be9562816261b5c0589a455863af2338058a36528163e797a18f1085a00018612a005334500013b63300053ac4c94c3a1b5c530ea455c53702338530f365294c52797b14e1485a06ed6612a1c02b45006ff963301c032c4c80000323c4,0x44f2e200079e78e004301e500126bf88002225e38029d47aa006cacdf801bac77e02c4ced580b131f4802c5b1d280b2c935602c984d200b25774a02cea5c500b53f714004f0ccf80142c73e004f18cb00143b72c375f0ed58dd7c1f48375ff1d28dd9593563763c4d20dd8e774a3768e5c50ddbcf7141bfe8ccf87000c73e1bfe98cb07001b72c00000d8700019961c5,0x27a286b009f6b1a200488fea80a35bfac0291cbe8809e6f1aa00e61b6b003aa61a200e69f6a80a376faa005ac4eb0017d1fa2027974410000dad66005240d9802ae3166005cb7d980a364f04001754d9802d4ad6600e66041003bfc1660103dfd98016c3f041e28f44106ecbad661c01c0d98716c31661c0c37d9878f44f041bc6d4d987192ad661c95e0410727dc1661cb35fd98702a3f040279740d80a364e3600e6600d8016c3e365]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r06_28 : G06 := gr 80 [0x88a68008c1a99c02805b690005a1b8c000b58e380001e1b000504c6b8031385b600bb13ec8024f6ba80000006002160f96618eb80db82000096402c62a5600b1901420000785180029454a009d815680276035c009d8d530016269086ec7fe59c536f036e558502590dd81a9583760805086ebfe1461bb9d15287134055a1c4d00d707134354c1c081a420000002400009da1080001e4145,0x6899e0277f86900038779a000cac6400001e5ae00e289e88027ca9900050346c80189c1b600a79aec80000057e05d8ba5986623436402c635540013ce14202d87155063f9f736000a505200000050203b13c5480276fb58009dbfd4002763344005898c194d76e967157910d90dd81d5501bfeb8508ddcac55514eebdcd86ee741481baf81408e12df1521c4d3ed607134ff501c4d0cd10702063060000020f8013ce00e5,0x443b0028c43eb0001cd1b00291236b0091a2fa601026bec0041db1b00179576c005df8fb0011f2ceb00a835d3802a24bce00a5bcf0c0821035b80a61c10c0824b7db816f1b36e005a4cce001b82f0c1e50574e079472f381e4673c3156980d6e1e47f043156a6df6e53416cdb8702733381c1d8bc30002e323802a0d78e00a892c384]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r06_29 : G06 := gr 83 [0x73aef000ecd9ba004ef2e78013cdfa002790de8809e4a7a2022954e700000138c00016ce680005e79a000011e300001c7880589b2e781627dfa018edcde8863b7a7a2162814e700b13138c02c62ce680b18e79a02c4d1e300b14c78800003bbc80001c6c8000305b28000676c0530eb2e794c3bdfa114de0de8c5378a7a2f92d94e70dd7c138c37606ce68dd81e79a375f11e30dd7dc7881bafbbbc86ebfc6c81bb285b286ec476c01e747bbc879d2c6c81e7745b2879d776c06,0x12de9b800302cee0012797b4000881ea00116aba8004a89ea0005cb3a8002b61ea000c187a8030ea5ed00b3507a8030a6aea00c3d27a802dbecea00bc087a802f521ea0012d62f00049e5bc0dea397b4376781ea0de92aba837a989ea0ddd8b3a8378a61ea0de3d87a81bfad8bc06fe596f01ebf98bc07af896f04,0x3ec9ee8005a3bb6000004eb80002d7b0004721ea8001153b20018adec800d897b6002951eb800a487b002db4eed80b1313ae02c575ec00c2f87aa02c914ec80b75b7b202fae5ed80bb847ae02ede1ec00032d6de003629b78ddd63bb6375f04eb8dd7ed7b037a621ea8dd8d53b23777adec8de5497b6378851eb8de2087b01bbc35b786f96a6de1e80f5b787aa9a6de5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r06_30 : G06 := gr 86 [0x26ebbc003d9e6e8004bcfbc003eca6e8002449a00002cd678002725a00004296780031999e00392a650004d65a00013326800036499e02cdd26800b1e359e02ce896800b23a59e02d1266780bf7a99402d8196800b5fc9a002d252678004d88f4000861310002544f40009213d0004e48f40011ca310dda049a03761cd678dda325a0376329678ddad999e37982a650ddc965a0377232680ddb2499e1bc2e23d06edf84c41bb8d13d06ee284f41bc3123d06f0528c41e87a23d079f284c41e7d913d079f584f41e87d23d07a1828c47,0x1178fb800120bee801361bb8027771eb009dbc7a4027c1deb009ea7fa4000004e38000137900001f6e4000130f8e18ec31eb063aec7a418f0ddeb063bd7fa402c4c4e380b14379002c6b6e400b260f8e000004b58000136fc0001f6bf000130ed714dc71eb4536fc7a514e11deb4537e7fa4375f04e38dd7d37903760f6e40dd8f0f8e1baf84b586ebf36fc1bb176bf06ed10ed61e7444b5879d236fc1e7636bf079e40ed65]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r06_31 : G06 := gr 88 [0x1a67be0001556f0002155bc0008536f0014055bc0057156f0015c4dbc0007d965800215582000853608001e8196000770658002025960002b1608162b55bc0591d56f016474dbc02cc996580b34558202cd136080b31819602cc306580b33259602c7716080c6d6596031bd56080c6f4d82031b206580c6bc196031b896580c58c5820006e93094c3f55bc5316d56f14c5b4dbc3766d9658dd9d5582376753608dd9a8196376670658dd9c25963761b1608ded6659637b615608ded84d8237b560658ded4c19637b5c9658dec1c5821bb669308f3c165963cf0d5608f3c34d823cf020658f3bfc1963cf089658f3acc5821e7b293087b27a4c28]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def rs06 : List G06 := [r06_0,r06_1,r06_2,r06_3,r06_4,r06_5,r06_6,r06_7,r06_8,r06_9,r06_10,r06_11,r06_12,r06_13,r06_14,r06_15,r06_16,r06_17,r06_18,r06_19,r06_20,r06_21,r06_22,r06_23,r06_24,r06_25,r06_26,r06_27,r06_28,r06_29,r06_30,r06_31]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem rs06i : rs06.flatMap Group.ids = List.range 89 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
abbrev G07 := Group (codeRow st07 st08 7 439 9)
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r07_0 : G07 := gr 0 [0x16780400028c008000df00180ccf20330199ac866019c1804c0339160980673b8130fddec0661fbb690cc033ac109805f4200d83d6b380f07ad2401e14eca0064b2cda600391673804722ca4008aa7c28009c8c4400339282e02672509f04ce4a1f2099c945a0137e375a01a4,0x28f81400058902800530208000a27010e5cb50811cb95bc0201632043302c6c3c66058dad8cc0b1ae91980c4eca02018a644060314bd80c0629630100c531602018a164046670d0810cce0bc0214c460433298943c665312ad8cca624e9198deb7ca021bd78440637aefd80c6f5de3010debc16021bd7364044,0x19102800768502800ee1e06000b5e0200016f1840000429048213cbe7402d3a1c680594048c8331104348189c1e3503138a46a1988b79a42d89552e001633602375f77ce8532c438d0a6320919455e3086929d603c6a53ac148d62af1ef34be728aa5c0e0426c043,0x2bf82c00049905800f19e06001dfa40c0021c08640044070c800897619001166432084f979d4109e493a80d8902350b625ecc40362838d406c5bb1a80d8d3235002cf04066ebf579d4dd7dc93a8dff202357ce51ecc437fcc38d46ffa3b1a8dff632350e04b04063]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r07_1 : G07 := gr 4 [0x13a90090139798400043cc02404af06100026ffc0900445b812030b6f9140a68a61d014e4fc360292fb86c026f930340892f0228de96be451ce74987439d37f0d873806e1b0787c4c0d1c71dc08a3,0x11150087f7cb602e004da8021fe05920b8024c5008004e34010fec79b01dfdfd70063fbf54c0c7f7e1380efeffe401c7a59a8040f4d8a0087f72b400eff165b01dfe9af0063fd304c0c7fa57380eff4ea401dfe6850039365e6c0726e75c0184dcd530309b984e039373f90072c6e2a01058e5a80209b6ad003937996c07270ebc0184e1c130309c35ce039387a900727021400e5,0x219d008004c67c900085a191b8518f30ec17c51248030a86810258f7306cca441023796aa325b32a2d4c0de1c98795d1891c1cbe592b1c1d8991d00901665e0976268ead0404b9e965b23,0x7a42f00280e01400502886400a0641801762e07e02ce9992a059d32a1c0b3aaf420165032800313809140630d8a440627021e80c75624629aedc0fc532233254a644654394c895e84298c8650053ac01228a76bb1488deb7043d1bdbcc48c3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r07_2 : G07 := gr 8 [0x6e420028bfb8a4000b4b0c80408d61000b6f643202ce9d9600aa1fb1b80b31424202f4b6d1205c644a2401c56b0981168325801cfa0c843768dd96073d67b1b8dd9a424229b736d12534b44a2439246b098e3d132581c1cc0c843,0x1db68c0008bb104800857a30002576412058aea2400b15583d01644169002c87c4f40363a813006d6592614c3fa8902987d60f4531605a40a62bf13d0dff7a04c1c02b64982,0xaea41400024920b002c62c5e0016c60c4000032080229f22bd02c62851c058a711e40d8900490189c0894031416102031d5891cde2f115e94c45428e2987b88f2544980248a758044a14eb4b0811bdbcc48e3,0x4ef406800ac4f0d000d4aa127f9a5603a04a8f00f8095d761f05f68b4fc0a7f81df62f6b300f82a01137d85f7f9afc17b87d87caec5b00695d96f60d49bc7ea015615ea824d4c6383f1a8c2167db518a20fb6a65449f83,0x279084000505508084e4c03b109d0347602fa6c90c05eeed2200bdf4244017d9cc860109de87c0214710f8008f46122ae9b807655d4468ec6f2959218de46da441bc90848837957990c3972bd0f872e6e21f0de9a8c243]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r07_3 : G07 := gr 13 [0xb20884001503108027b2221004f14c423fae7d8847f5b5d10c74cc9a538e99caca71d336e94e3a67bb29bfad8f6118ee3674a71dc73d94e3b8e2d29c771e16537f827ec227448bd884e88fdd109b00c9a533601caca66c036e94cd807bb2993618f611364b674a66c973d94cd92e2d299b25e165326ea7ec224,0x4502098003c7c17000f108080024c6412058f9822c0b1e533e81638927b016a5848203624016c0627012d00c4e2449018a5c09453149822ca628533e94c4c927b1bb77848237fc8016c6f5b812d0deb724491bd77c0943,0xafd405003b7382e0027ae02023fe7d2123afb521c0177b707f8d3c5482a02ced4938059db41e00b29b04801b1e00760314340f80000780d1c60df4843626d48705363dc1fca0bbd20a8dda4524e1bb48d0783764ac1206ffc001d8deb9d03e0dd7de0343,0x4f1a62d007632432013d388b401da0f0c81626928502c523d0a05ddf3a3c0bbc894780b896e4f01715649e02e8919340627012b00c52325629875250a530f47a14a6c5e74794d8d128f1bbe4dc9e377cec93c6f05a3268deb702561bd7664ac3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r07_4 : G07 := gr 17 [0x242456027c268b000a0e91680282a22d0054aa456058a08a7010b42b628163de2a10455aed8a080fc8a600b3ebb52017c7a6a4029ef44a8068428a700c66095094c3c229c3764ead8a531478a84de363b6295653229829922ed485376e9a9073b0512a15024a29c29dc025424,0x13b480c80279fa31004f3cc2023fde42540bbc993e08532e83c8d3c3081c02d4b012c06ca982b80c4e923f018a3e4807182e4254a6c6993e1579be83c282ed081c376ef012c6fff182b8deb7923f1bd75e4803,0x2224210001a48560057ae02c01ec6215803c1e42d00276c032089d7e2f00bb200460169c229602ce9b10c05941824c0c4e014d0189c908d018eac0b26f0d3e2f0a6bc004614cb0229629911b10c53191824ca758014d14eb0908d1bdbcc0b23,0x26302700036e84f1aa91c062354cda0c002c3902700571a84f1d2af518e03060828c74b1e0638e973e0c63fc0a409c7f7bea13c74c470637f640e0391dd24d18e0454b828c774f40638eeaea0c71dd87418dfe2db80e1afebd463349ee20a26bfc7818cd7fcf8319d16b90273a2c1a84e6c011c18c9b30380e1b289346334f28e0a26ca3d018cd94ba8319b2a1d06326f36e0385]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r07_5 : G07 := gr 21 [0xc088b8005591170016b222e003cc445d1a717889234e38111c69ef52231e7a4445cff005c876353589120f44d222e8d601c4491ac08088e35952911bfd3c721d8d74c24485056b8890a0ae01119418452232c520445c4dd05c874a10009121630b222e2852bc44850a5c088ca15fa9119387c721d2867624484,0x3fbcb421700070044d1aa3b886000b98113474abd65e8e9583ca51d2b5894a3a57892f40602e2507f60cc4363cf68089a3ba49b2f477497e528ee9584a51dd31c97a045021283fc41621b35fd7acbc6bfb07948d7f6b1291afef125e349dbc4a04d919886cb14c01131b289365e36512fca46ca2b0948d946392f1a78b425026f02c4364,0x57631880a888229008762462213d549a048183f530166152a8017deace42475d3a980c02c154015c8826100652444a224ecc9a0085a19391575e526838c88fd4c531d54aa06f2c2b391c7eb4ea629c3305503a0c6098438f3911295ba432681c63a64e43,0x2bf8a0000499140027b5e26004f3244c3fae979dc7f5c493b81636e2ae02c6fdd5c058e55ab80b1d89573fb0082140000a44447448d79dce890c93b94c4ae2ae29897dd5c531355ab8a62789571364082140dd8644443]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r07_6 : G07 := gr 25 [0x450d898008ae713003b19230007683c6023fde4a9c47fd0f538163c069902c6e5d6c058e1cad805cf913200d94426f01b30e4de7182e4a9ce3070f5394c500699298965d6c53131cad86f0411320dffd426f1c002e4de3,0x9eece2a00237844e00982f89c0533f115009ea062c004ad84551d29f89980b141754c7fc1129d02c7bc573209b47a74101f914f09075d2a9123800552053de89963ce8213301a10d2a90319825726bf9f8998a61e1754a1eac129d298a3c572885607a74ab29914f1c689d2a938fa8055239d828994da88213315024d2a929dc025724,0x1ba8ac01c59f150038d1e29005972c5608a736b0c0b168155022a24ac0044f6c5820863a5b0011ffc760815409e5d01d3c7cbe093c41b0c0c78e7551bc5bdac32988205546f1852b00de1d31609bb4d96c037b7d1d8239ea6797470839f2f9beb006c329e0b9d543,0x45158007ed62b002a564620138bb8a800bd87188162cbaa302c4f255a08a89eb08113e5b61016cff6a302cfcdd5a035ffb980a6205d5194c3b92ad378c2f5846f0eedb08a671fb5194c926ead1bfd1dcc03]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r07_7 : G07 := gr 29 [0x4f90bc013e241700277e4300027ae06223fe7521c48a45a52816407cb28d3c5583c214d2e1380597c03580d94d068018a1b8dc71837521ce3ae5a5294c547cb2282ef583c55e76e1386ecc40358dffdd0681bd73b8dc3,0x1e010b800442818006324e2d009f4286223fdc3a6c47fcea540177888b802c70c16e02f2381cc080bc93380ecf587101b3b58e07182c3a6ce306ea5414d8c88b829898c16e378c781cc714049338e13858711c00d58e03,0x2a05e00e27b0a400c4f9168213a50c812005410c05da202944822f94b0906d58a402c9e815e21444c13c0cebf94d819d800a6031386966031d651b0dd7ca8641c616a08629af9014a71967ca58e340ac5214c6340af2aef4609e53fafca6ca7f6005314eb034b31bdbd28d84,0x21f8210004770500013f20bc0176111689b31c8c504275f18c24009127047fe80428162900ab02c9e8160062700a800c4e485a80c75646d469e1918a6ebe7e318e30b224e1c61100852987a01565318d02c0a758015014eb090b51bdbcc8da3,0x1140027013651840000b4d0b800b160180213ae8c404763d18e05da982c40b3a90538164f40b403676853e06c4822880c4e485600c4ef06a375f3d1886f5c3a31ca6bf305894c8920a7298c681685453d0a7ca893045114eb090ac1bd6fe0d43]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r07_8 : G07 := gr 34 [0x9d40c800108819001b1107600355a0ec018a0c108031990210063cb04201e2398ec03c1b71d803260921023fccc32047e3b86408c65310811921e2102321cc420466b588453178b088d3c9c60880d5e6c012e06ae0443,0x1588d00001cc1a001bc207800374c8f001d88216003b1892c007647a5802062c0f0040be91e003b31b2c00642a6450740ec0680e81690d0223c5a2c04479b058088f5e8b0111efc1601ca9b0229a77a601b34ef148363765f8088d3c5a00e3e19fa600202dc80443,0x13df34d21c2f828f000f09f42000bc764701a067d09170c1c8540322fb25063c3660306cb394d22a591a8f0171cb12386b1fd61292786642a0cabd09286f6f810fa9194f62337b8ba4885314d5bece473e922117ac921f30a1ea5f63,0x178a350018a549e00784fa180072012c80d033e8600ec5ec9c01e03c96831dee301843e2be35088fd1c9e1123249642506b92704a15e25a8aa3d5c4a88b5bc88d1641bf399bdc5de721bb37cdfe8de95f9cce473ef394a416fe2522cafc5fe3,0x31fc964004fdf23000a4e6478c0d53c7318f1398e1e80d83020651f8a320704dec343512578ca4672530783db4c23b1593aac76531034bfcdda4737f8dd8362fb376a2adf671e151964e3bfc523158c5324730a2684343]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r07_9 : G07 := gr 39 [0x63b126309a5e2f00d316c7d0ed7c7c92369374978734c9f3e88178ec7d1e37fdcfb12c22f0320f66f80e82dbcfe4991db378bc0920db1f44c01b724897b74c7d51952043b2f7043830e460a624a2f6e2c495264a44bc6fe93f9f4e5637f3e9eb525c494b78cbc923,0x192eaa90026568cb184d2218c065a7554871ffcca901a6451721db0a19947299d6548da4dae631cd80d572205e6a2e478f38d5cc4b097c1c089b674cb267b2318c5adc9754845c7acb91465974ca49f65baa45c7dc65ccbde86a1c62f1d19528fb9ea1959155ee54b0e28b865603c65cc6c3953fae58cbb7f5ca76698c6568b427cca4,0x8bc0b7184d081480698204587820006a1b4eac4bc1db1d8ac440bbe045881ee12b18960680180b795096e4cf6282903aa9608b15f16c4d42b775022e5f91810e4bde8321d8b1ae24c856823816e31fc8932230d0206a448cea4bc702e182c4eb76b15897c95405b4d07704d44,0xbe730001520820003d79cc000f7020800d4fe648b609599916c63f332461e5607c8c50fc0f1593e79da0f770c3b41ef568768acb7aced62767a8e671df2b10589e350399c790fc4154b57e0c83]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r07_10 : G07 := gr 43 [0xdd12546131465e0efa60cd41da5cf9243bc20d2645b38eae5896060c3726210588e257f8f0383966424104ff38dd82b6b709062c55a5069c8c4024a61a25e4d4a78b2f9254def4b26221d976e5594dca5d83,0x9eccd8000afc8fc00223d388001c7a4200f630ddd173f47b2c2160b10d03965ca4615b5c7c8d06a02db2554520136238ac863f5392995d6c58eac9c51bc25f212a80776ee4e28a0c343,0x37fe6927000f89e47001f874941dd71292071f3e53f8771c66e91df5254fe19203188816b48b090a8eb624e0725cfc8e0e4c4d9284c74d5240a30362e9522cfec48a7192890d1697637e2a80442434cb01a5f83,0x1c12aa9a0001ef33600041a27001a0665661dafd99b43b4b5937878159efe1006e256726226f8902244ff3704beb5eff171a2fcdd168d10889863abf3431635126c62c6fc4e0c389a49b586750937b0e638efe797c31dfe3,0x1fd1e000f0fe49015015cd20195a68f0038d5124842edfa1a0c8505c0410aa6f87c32b2690104a7fea1a0946e843e8ce91b84d19d747129bc51761f37b1af43e8aa8c4bed172eef7d8e8642eec30e356d7c3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r07_11 : G07 := gr 48 [0x76e079000f474f20276248c804ed8f1900589823f00b13b47a0162d08f402c6d91f83775024d0429474960852e892c080a81091baf8086d375f1807a6ebf0d9b4dd7e0d1e8feb500fc1fd7445f83,0x1e9338a10003c1c3e809d81433013b0c46915cd1003c02c4dc220058bb43e0089e38820ddd6013c4da3fd1e47ff6720e042997c980c53a087d1a7b49279bafade6a375f6108e704a548946ff94e0d496167a1311ff41df83,0x1696950164425000131a59a402dbd94a80f43c680058e8cc6a058e3792c1156bb49021dd529206544446a069f1492ca633d122234110e6135e05ed74546a3d910f943117e9f3e886fd1344a4db23,0x2d152c02ca01a4c05da534a004ef363500b21050e04294ca1c3260d531063c3a24d087da0d2c0b21b0a4c1678d14a03167523545414d4ce5319c79c8ab369f309575126fe440763cc26da54b88d3c7cc333990432e723079105fc3,0xb222481015db48b916258d03802806823037600835058ba0c9810ce7816c1675b52403625ea02453c630b08a78e79c914f1cc221c63644ed35fd301b254a3a707d361b207f978ae76fc8ff7541d83]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r07_12 : G07 := gr 53 [0x37730f4300012eeb18b1fa9cba1cc4fca0470ea9740c62b92ed6084e634e408500c8f869e93d3c065161678040f6a5992066c7b3242a4a76ca9a0772868a74cddd28d8f60ac62c7bdf09adc4f36722ddbe1c7c3,0xe90a20191321881be67ba886fc71f6207bb270c41d545dd8918f0ac1486c194f29449eb8c5105b7805441949cc264179200620d471d099124211d44278ac83124293e0294b929f2518aaadbd3271f14428a3035c74ca2ba67ca2459761d888df3bfb1112232f291ea3dc0a24b25ebd444,0x1be225ac46f375f3e8d3819ed67f3df34a003c0109ec39b6372607e29227b0589a64b52316e794a2faa8d72c8634ae248202a4c0f14fa039151567c93229a1576b1454455cfa6c0cc7b58a83f3f261e8d4925a1e58fbdca3,0x7ad1a0032a5bcc37c1d96f068cb4e5f00a3a356a0410f3ad434034365038deb28d059c81dd20e596cbcc4e8b736f2a3b422fe2987d9dde8d8d41bc9159ad9792db3b9efe30a3cc5de3,0x31b5bd437c5216e4609786d00205b554e1fc55ea9c3156991b3fa6512368b04f059522f828b9640fec16b298cd2ef0506c565cc8d90c5bd4a6dbe96e469e89eec211a36dca2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r07_13 : G07 := gr 58 [0xb1feeab0003aa5191ad85bb48031cf7380028306400fdd755060116e1b700238bb6e838cb06832176195b842f11eb76482e276d283639ee738ef965566c023fb68e94f57461fede82702ddcb54803,0x16ce830f4e0fd561e940cb18005d037a07b99dec6014dce59cfba7a685801f0b94180aa982f00fc63e556011608bd23ff11d0f48645a61e453cb054e8aca9fa9cab29913017904d2702f49e04e03,0x594dd520001a76930debf4d60fbac1a84401e621268117af6a400a58c5261cc528ac01628132c89bdfd26b14d8ea5642a0130ac818b3c12c89f92e26b531e1e54c8a78259b54d1671531578af27146a5405708d99acae1177c593695ca0627192a585c3a3,0x2cc29a5037c1c1578709f92c80f567cd601ef064b222d7ae50f003d0265a8913194280de580a504e8b59578a6f6c2b092510cc3c0f21dc9691519f75422b47b2b72afb8ecde9067cfaa11b32815b9b4189e242f22024de3,0x2eed4402ca67a4037c1c15600bf4f6f500c8a0cb6347fec94031d8a122843e2b2a206f1e3d202745acab01c19917a83dc2425b29912c4dea3c7bc98d15b7775a4b783c6e646d187d6887847f86cdaa9e11218556f26f8fe51a5cc3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r07_14 : G07 := gr 63 [0x4539ec0660162e85720549e0a786f3f705c8e852909e286bb213d1ae6e4a7a31e15931c58e7009d8c7f5e13a360ca418c6c00114e87dffe29d92ef5a0cd127aa49441bc7485c82b73329e2180fe17323362ca7a4293e131cb90290515fbae04cc905be8ae54c97715c9c564a09e51e65013c89119418d6e4f7133262d3f2b95a395e1724,0xdf281d5a02f701bda35d6496781040e28a0eb812cd41fe2eca2a2cb0e12e82c5f0e57087b845362cb06ca6c1c6cb9448a823be8960f684cca5330539c4ddd38138c53c3a2f937982655a905638bda2c99e912a3092326a2f4cd44ae3,0x63c28e600df0995401eacc9be83220b96c0051b52a702070e54e1a360897c3a28195a87f7262b5084fdf4a80ad1889801c04bb7c8b347c6a014de245f48a81af9b94c65e95bab03b7eb74c5b124dc3,0x7aa60179951b6013b1e0ec0281421e87470083f00b9ad9da0ddabd1002143562b043752cfd137fa11dd22f2893681f30e67e229de444360ebaa0ae8d4e273bd4f82f67dae636ecff43e8b25d63,0xb27a87e0df0d55001d75071ac3a37752587470e64806eca64d00b14890ec16276c1e8213c604014dcf70840e0b533bc32517075a29e12a4646a1970968d7f5f3a8df69330d1c1169eeb9164b80243]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r07_15 : G07 := gr 68 [0x8a043a8007808820dfa748ec000ccc1e8027e7045003bc6e7e0050404f8010e00900109d71498213a188002c9e809006277a1291578cc551bb95886c29912a07a5e21813f4f3a2017f17886c4ed1275015f63,0x227a4e914ef4d0e40019823d803c1e48b00502ccfe00e26f0cc00cd542182c4dea860589c0d08084e94a0410d8801e0189de249389a124ba71abc493ca644922314feb04592a24c0cd47c9764160f92ecd39909c862ed0f61805f63,0x28d71780044fa1d4008ac23b80078608301734310a0021d8234013bf2418063de29a007842918013f3e23c02d0302b02c4de487042768128086c7f1380c4f6e2d1c4d0785f8b0b0c4a87f5c2799cc1cfd439909ce00fe1275ba1fe3,0x27adc33879445e68453acaed21081bbda5157ec73483eb8886907b3d02d00e07bdd9d20a2ec3424016df67483c65ed090720a19d01d484ae8d768ae5d22155b0ce44035059c87b0e73410fff6768177aeeed22e22441a43,0xbb8bd0184e30e81bd1822540043c848804eedc9600767a92a013b9c24a2be1f60a8213ae48204293c91c0b173e2401126521a016da30570313db8b67182de2a8a933ce339512ca8581c25b21fb22b2d8194bc43023617886186d0f61801fe3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r07_16 : G07 := gr 73 [0x23574cb6a80076668c016d7fd8c1bbf47b762ffc9168819e142c68ac423da21a452798033da3f1b8665a8eca11d9d4dad1ff560b5418b319460879922dd3a4b34dea6ebe22bd04761b36c9f25e32f53e9f6fde83,0x2d8e1abe35919f4b803b2428d01d8bb558036f35b7c06dd7f6687c9d228301903a5b8245980b7c48b22b66822c9ae8310ca60db91dd3c1b50de1a3779a3fdda2f338f37555e37fe46bb4b6bd39769e8ad928d3d3d15d583,0xb15eec48d358a5a002d970a2c076389480728142c7111a0a58e35a8c897836c27b1d03763ce9906f1add891ff404b4010c77945824f10290378716d3e589a68bd51047432922504626337db9a56c727c30ad8da0f9711a0014c69f2daf465ea3,0x6f63146686fd208770022d10ec1e8c311e43d18b03d0005df0de0e777a9e315cb8332c3802826e8019aa0ee05899314a26eb4a1a010c4281d9bafb02b03786bf0fc53ac01158dff203379b123f4e91d39411f83,0x94b0e3581736bc6b24a6970e102c5823d0b05b062d6a0533004ec429b0076825401caa1cb08077fa97c0719aa29f21404cd84271fa9be07f8eab4fc839826558eeb60dee6ec0eca8d1a6b9351a414746c329ff8a4ce79d5f199cfe2f89332627f269b3d15acd403]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r07_17 : G07 := gr 78 [0x379d1452c53c0d838000a200f800ecf422800aaa074002c7923f0e0bce08426c85cac884efcc3f883c554ea469a4c9227448d13a0a65df825c585da04d35d68b592b3f7cd15cf3a54b371e74abc3e2c4d751de3,0x46ae172bb016ca40fc1bc8f52043d06803e0728b24928c22065a81c21751305311d95402b11863713642e112271704b6c189c902b00c6482ee4546fe8928ba9f516d1756b9358dee9d41f2daf36c863,0x9e31c059ef83d06f4ad2ac1bbc2b8f43a3f7537006c6c13d872fbd44a0713625680e26a6ada3a60a265019d8164145377a13e7448a0371152ca937a9eac145a8ff73c1e02,0xf4f0d4cd8a77b7c723a3bb1a00378e71740726f9682018bf49bd153d9683c38c9d57789b1032850589da55a089dbe1e4189c01388189cc43f4536c09488d5b08138a7580035a611aa87011d7fe1b43,0x3186d38c003c7a4107a5804aa0f4b121580022b33ce2c2c072a8101688f20d15e01c40168783f45311574e04274d0a307139a91c0fb0b819c1313042baa38d30a93786ba9686edba01a0a7584837183a4d0709296419ce3,0x6f3a2285000f1e55402d92b1e43d1d1a6e873c080911d8a945d0010a8911c1c4d495689b2624f106ffcc4da05a7691081ec3f22c868a7e6ea53374c566a61e8e2e0e306fa6da2ead5a3e1fd6b81de3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r07_18 : G07 := gr 84 [0x7640871bbc2ccf6013bb4abc0764443e4624a78d400acbc8900b61e523c1c58d27b1000c4edd129feb1dc8abdb0ab914de18471d12286de5324534dc6edcf690ca65df9209f27aa0f93a2540ddc3,0x1bc06094a1bd1642be2c2ed7298062a30a10200409181cf02d2ac21397e4e02d87788d14c68e95c0e2c803d05369ee35832781054049d430ac0eca4b3c1157b8c5aa3fe474b6455e6e1f48a8c881b0e3587e38c623420f9915a350c83,0x1d14b2df00332feb0c6ef2a1720062806a11c508ddec1fbd9db0ca805977202c4d92b791aea7d3b2e6b0fafc1702115402ccad2b4140541d5043bcc7ad10f52037bafd6b0af72ac3dbdc4a98172be152b8d5509bb77c2f63d3dc7d6e3,0xa07b644699474bb0e0953d7a2143b133406c7693f8e042b87d901ebad9e085111224113fb75b81627e8db0435e451f1a792432cde550f481bb6f24ae38018d1166ff93eac8a77fe42216d9a70f12dd5c0dec3,0x638bc0028515c8001d8eb0405b6925587271d0df0dff7a5bc03ce932c04886c66982dfd2694062bec926404b42ba1262908719bb0348fa29880d9b6532233bd0f93f3e791825e1ee21ff92b1983]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r07_19 : G07 := gr 89 [0x229bbbc4b80c5610df0f441918e000a2c3900016b04107a0580ad0d133a1c11b517a348062b38788018ba0f605d84c982298bb5290113d1845024ea009a07b0c093e8a94e12a515161e531bb46f4b537d52054298457ca8cbd7e4a7996dc2b4731ec3009fa3,0x3efe2f888013c021a61bcd803003824de5ec54f804d50de2a692400f63130039406a4b0027c00910427411c71ff23a15410ad6c3c0162d80f202ced41ea0993192891ab3414e1bfe4f0a329daf89e653bfed160f3a2005c9e74418b31ec3001fc3,0x163cf18a0314f72f03800466307048c8c80d17d893115cbb614c06c7804782b12f8ce11fff415c2411f42c8189c014d0315f64a10476401e873f8d2360e895485b29913629b456d0416671a0912e11751795014eb030fa92bbe45323,0xdd94818a02c7a930e34cd806886f36f2c010a1d81be06279c39006c78047071ac00b106f0ce1840ac4f4b841bb80a500213eb88906ff96134241c383c5152a395129ec444b937d54117056bf983e8a78052391825e32f72dae631e43,0x163d35845310acb8c6a73a96b8ea169ed70cad25d3050ae9bb3c0813756202e9b4e9e0449bbdb00b323db08b782bf71825fe4e610627e0d88718ceabe0d8a9f5709bd7ad2f82accf25c2750457be0a7e539701b526dae03cee46df03]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r07_20 : G07 := gr 94 [0x284602039dd1c80018dbf80821f3070304bdfbe06021da7c9408ab4b90043b92b1f08d3c2e3e0e96b5cb8058f517f8163ce6fb037bf3df6021da7bac0a2b977f84dead2fc0a90b9df83,0xe484000792b17000f22e300021c245402792a8d06400470502ed32a0202c56840c0b1f378381636e50001648e2041bd6ec8f437af591f06f732c410ec6778ac1d88b495c3a791620074e65043002a6d8343,0x2458500055051200282d6100277e3cfc04f0199f801472f0901155e668058b1ac2031d9479f863b3333f02c645e1216297ccd06ef99d080de1b7e191bc376432377cdb8406eeb6b0486ebfde340dd7fbc661bb2858c83ce96f1a079d2de330f3ba2c643,0xd338580005550a00042aa1400085342800a02a850015c550a002b89a14058ad54280b23aa85016474d0a1bb36c80c3767550146ecea6028dd9a80061bb33800c3767090186ec362028ded664061bdb0a80a37b6130146f6ac0030ded4c0061bdae480c37b07101479e0b2030f3c354051e786980a3cf02001879dfe0030f3c224061e759880a4]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r07_21 : G07 := gr 98 [0x2c1878002c670a0000d1e2400021844800140c840002cb509000593212000a36420059d8c8400b3fb5090167f321202cef64206ec34e058dd828e0a1bb0e60163761180286ec3200406ffdfc750dffc60e81bff831d037ff483ab761ba804109d1f8ea213a4c1d04274863a084e990757025d50084,0x4a13e000896a2a002504cf8006a308a867c2a5550d0a4a2aa05f79547c16ee549f00035f11f02f8f4a2a0019e847c0c19608f82e859d3e030aea22af951ec0746a05521c8d49a50390fe74a9b61cf7fc36c3a08d06d87f8ec0db7fa6bd83a3,0x836c3c2d88848700146474500292ae8a000001c5c00002193800013727000062e2e07b1824380b18a3a2816345745016260e2e02c4d0c9c058a1b9380b1617172987edc425311488a06ec0c11306ffe0e770028b2cec00013d8c84274873b8163096760162fec643,0x2bd9b80004c7120027f76860052d3d1000000f8a0004f0f28000a0065000008cc5000081b888162abb4302c6c9e8802c4c7c5005b1079400b6303280162a662802c8cdc4629b9331494c3ec60a8a6e8ac5253129382df25f611006ffe0e780e0126cec0001438cc4274873c084f43676016301c664]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r07_22 : G07 := gr 102 [0x5198b8001d532700376a68a014d7cd80047571b5010318f45009c3e6be066d27d6411f0c78b862885b0c047e95e4e092fb3da81225efb00657f1f5f1aa1c7ca637d716ab8033e49210eee436ae01c5c9c843,0x3b531a0b6969e5e01f06ce380319ebb60065807710d4f90eaa19129fc940cf39b928005773200342c2e4006373dc681864d3c701805b36c01a11a6e237b98ea98759f47530d51ff6381beb704f201981d8f87775033c86a8286cc019e6847c3,0x1ccca00015bf9d00041e31c009f206ec01a83cdc82fefbfac03b818f250ccaa3e5c08f8cfca0003f6b9081b512b210608386740638e3c700bef47bb025a4df720de2aec781c2760a044016074086a828ecb111a854783,0x39acf4002b898c000d07b3c0081206b803cac3d7011c157b20016a231f0190efe3e08ad01cf40be1378c0658fff230467f6e7914e7fa88c6fc15b410ea9b6a8289b8ffd740146c8b6c081c3f6d86940feca8d5f66c463,0x19a2cec0034a18b067b5ef5300841a6bc03ef53d7805a3998f816a5cf1f0c82e2646056debc8c0c19a39d81832bf168a785344834fea7954751845418df8946831c53865b63b7eb3b6e2c62096546464aeca8d5f66c483]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r07_23 : G07 := gr 107 [0x2386e6c000b34c4800a939a380152114600000c6300000784580008ea8a8163d734702c7a228c02c4d8c60058a708b00b24d5152987f8056530f3d0bc6ec0e21706ff902820dff21107152e350e442720141084e408838d347a8723,0xd8c5c0009ff8b804f2636c00a05b6d8084fd8c0017ed299703b123f0107630ae020853f6c0017f8a1970595a8359059d3b6900b3da0d203762192306ed4ce460df218c9a1be0219900327ab770066732ee0018504243,0x98c4cc000dba99801aff14a0034a6a9401a74d6600351b9cc006ac439801e23229403c1b5528035db9cc05f582f22047f9226608fc754cc1e77aacc03cf56198079fae3300f41fc661f27cc60a0ca18705119430e0a03282501400374c822bfd958c1402183208a3,0x388e2c0029ecc58027b91b7005366b6e009d706c00ac48549016c89b800230d014805b979e000b03f8c9011b54ba406ebfea6e0dfbc84a81be6b19b83b02a1780753792ef0eaef4dde3,0x1141912000016a3a001ac44a8000b538e0006273190013d123400346846c0589da8e80b7e112a016534e3802dd5cc6405d8c48d00be4a11b1bb03ac5a3769520c06f127c18c53d1720f8bdc8e41e3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r07_24 : G07 := gr 112 [0x9d91140013bc674013c705d0028b34b902d87230107744820c0e7ae6c8415940989836bfa31e048b952720be2454800b76ae9586ebe626c0df2964e41be1571222d0d1a6c87564bcee0087b443e3,0x8788c000a3833e00cf3031c014ac25c41e611981837689107076749640085e024081844fa8f816fc5d48055cf9e201bb13c9b43763c82c86efd04470df1e3ce61be51412c3b64667e8067890ef8b499b9b43,0x4ea62200083844404b0769a00955fd34007fd9a2200fcf744409fdc698813fdcd30027e5ba600577c34e40af4fe9c815e78d3902bf6da721bd5cb9143bd34631077a68c5c0ef2558b81d69e411400263811001868c22012bd581a3,0x3f9d000519b350036ffea0014fe3e2002a003c30102d3f5000a7caf0801b6c1e603534f59883a036f3a0567806b211e385cd4183edfc40307e1386060f8c7080c7b4ce606a86992f0d50f16521aa3c24c61c2b8cab80416d92c0803712ae0240b64b03,0x15e19d801c8df5100c71072c01b4e1e5c0817b9a8805914f8c023d3e7181aef22cb00b63c1968277c932d060837e7608c653e5818fa71cbc53c2861e1aa2604cc1c2790ab04018d15606beba2e28daf94c3c3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r07_25 : G07 := gr 117 [0x5ae7a000493cf40316a5cc8063bb399009f52f0a11da5cc1c21fe978304771ef0408808e60c11df42c1c23bdd182046f3832d08e0fb65a1bc38b9a8378ab93506f83426b0df4d9cca1be8c39ac03ba317e8077c7efd00e1f9de03,0x52a360189c85ac0341fab80063ea96d00e28d2ea0f2811c081168f295824ccc12307a947a5a0e583ed201e88519586ebe00670de1f24e01bc6ba1283791a73786fbd0c5a0e9ca69da3,0x21e23a01322156c031878bb006652974062216e700f16444101db0d58f82b14331e0629592040c18a548417d46e93031dd0b2b0dd9958981bc91e12437dade2d86f84ce7100c6a21da3,0x267666c0039c7cd8000057a00002a6340000d5c680002434d00006b67a0000f9f740016275e8002cf58d0005bef1a000ba3d340017d39e8003033dd006f54b1163e5d596167e1d12c2c3,0x33d9b85b0e872f0028c8ea00051afd4000a137a50000b533a000bf6e6a0017fecd40005c79d00001cf3303d870e5e058c51d400b18dfa80162d6f4a0163ca67402dcadcd405b97d9a80b1e8f3a016299e66530ef389c6ec1b7140013cce770028e3cf00003078d00b13e73b816321e780163e3c684]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r07_26 : G07 := gr 122 [0x58fe6e004ec1d38009dada58013cc34b0027c869c0058b6d3c00b3aba480164ef4f0000a4664058981d380b132da581627c34b02c52869c059376d3c0b292ba48164fef4f016304664376a2f89c6ed42b10be728f6888ac13d52f1582cba5c00a0113a00167be7580bd7ed111d333aa5e3a67174b8162b227402ca57cea4,0x1815ba420976d948432e2e99c013bd4f210549dae421ad3984e00ddb299c02812e9640860c264211dfc84841df2847603f441aec08d19f1d82,0xa4b63a028b7fcfc001c838e00521cf1d00b2c16380c1b9bd340b419581817e6030302ccc0e0c05fc08c080c16eb83016fdef020ddcb94881bbf358fc3a899b22075b7723f007160c4a3,0xbfec500516d79f800168b2800ae11e2801bcacca0104057a6815707f380c5ebeec805f381c1031f5b19c8171fa3040cb660e721bb9669603c8cc33486ed576420e0c0cc6a1be4108d43b27312c075b1a642007160c263,0x47bf4d8009e74a60013d415200299baa20009d84f4002a4a9f00029413c0002222760589fa5300b1420a901637dd5101674c27a02d9e54f8059e209e00b24113b1bafbd05714e0e80a86ec41817c54acd85500279c10400530420e34cbec2a81627e08202c6e21063]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r07_27 : G07 := gr 127 [0x162902c340003bfa10004f5943004ed32100051ccc5000a3eb8a001435311042797e6419887dce006c4898200d8947040cc44ce7016c42ccc06ebeef3a8dd882e781bb08a4ed14f8c58dc6f0cc9448de19c6898a7c70c6ef93fdc8d9f2fa8b03bfad4ee1b00001ac043,0x2bfd08000499a1000541f44000a4a688009ed7c24013cc984803c1e32800785de5000f115ca001e309940162b233202c514e64009d81c102d897b98802770304004f08e08009e50c106ec0913a0dd7ea6740deb70d12f9541d8e837ae414486f5dc6890debd8512f97fc0831fd6c910e3fad8f6110000a44064,0xb1964e1c00020451801c52a9f80282491800503a63a00c4ec4a800d8a38d81627e38d0162902d603624141c01d89b8300276f501004ec6e063a3080a103765903c8e93250951bc33750a1bcd801e8004ed91d88511324f01629c07a3,0xc8f4700013ae8a00e2dfcfc00a3d38d002ed9b1a005e6068e00b3aad14058a31c680b3baf93014027e0a03c673e34077921c9c5378a6381bdd5d57a1bbc98af06efc7b5e870768ebc8acbe74700550279740b2a1b55017b6aaaa02a825cbe3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r07_28 : G07 := gr 131 [0x9e8a8a00ec7ac20027e8a93803bc6316002904e3200bb4d4580213da8d82163399302ca182d603b11ac04014fa1800dd8d14910dd9e251a1bb2c81ec37ae394606f5bb88e0de6a50fc1bcd2d1fc38050d1d80b13386c01678808c3,0x22651804ec308480aed9b3400778c22e00a06ac5401df888e002ecb71904273231a18ebbe62010b1aab58113af10601d88ce00009df8c083766083e86f5d628f0deb8f1201bcd141f00589f83500b13086d01629c08e3,0x2d098ca08029cf1330b6b9625216d650434329e46aa06559d1540c76a1ab618eeac61c31da8ec3863d2515b0b43ee2600639fb4cdf26aa8281379db0881a7f51976350a2c3446a118e688d417d0bb1c07bd8ee3ad4d41dc2d23681b058e6b05c80edf98a03,0x40747017b886c60050b3c700144118e003f5b347014b52ec0039ae5d8c05a03bce80c2fb35a0454acef4085f84de8082a61ce81530235a1cf109d301e462bb380b3df956817bc96ad02a3e9cc03,0x525a7004f9033a004fb8e2e0546e8d08050b95a100192775d019694eba18edf7e1431dbf1c300c2fcb5b0c7e0beb608ae4ad38328d019c01b404b3a031ab4e2f14de469786a1361678d426c6d08a9fb3d771806d9aec32b4611b863df7a698ec1d54bc3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r07_29 : G07 := gr 136 [0x1288a480015e1490b48bdaac168c835582dacc69485b45ad290d278bb041a51b760834a176c10694d6d820c7b47b3e18f92f67c31f066cf822bf8d49045575a9218fad367c2d0f4698be4d22c51191b9191032322b22032c5ae7086595dce10cb23d9c219671b3842d4a561d058e38c6280edce0a24,0x2ed10d7405e449ae8013fb119002b1c6320115095d802280bb680458276d008e46eec0b281a6680b1558b782cb8d79a02c87c6de1a462247834952f8f0dd8c0e991baf9156e375ff09ec6ec5355b8dd94127b0175a0cc83,0x804a180087275c0011166ba00d20063c004ed3b90009ed36f042c6aa340852815d00593e8b80676ce52601d9e865a0363ae484000180958dd7c069b1baf8714e375f7a2a07496e93d45421e2cc0014820823,0x2ea53801d89d9e8027bf514003b1031e00bde15c01bc52b9e82c75691d02c63aaea058d055e4127aac81800003120016788a423a2dee2186ec6ec5506ecf40801d2a9a9243a4b2cab40043806e0009ea04001678e8783,0x5d87ea280be9d9630076eaa30009e36500013cc88d80314896e0070b62cc0b228564031de06ad00b2205770cc5a0a5c18ff604906ebe034e0e8b938871d25ae5563a4b6320005e0ca6f06ffed86801648287e3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r07_30 : G07 := gr 141 [0x5c4eca30008db562004ec0a6a00ede1c50018a4abc8031f8171058ee4e78085939470059102bc0013b312d01b29a64018ff2644c745b324b0dd8d18ac1d25b19020021cc37437ff6827000000a688d3c7301c3,0x4929e009e10c5802c538c800427476d005d966e6058a585b40b1e59ca0163ca56e04c4a3602067638c8000a5f095c5372085f0dd7fd166375f901f86ec9594606ecee8b41bc83a1e21bd71cbc8379a406e0009e704301647c0903,0x4f09bd000a09f7a009d9264e013bc7c9c02e159c80058f6f8d00b21671a017179e40109cc9cd8213c1f9b02d171f3a05a334e74134db1830269c8306012588eb21baf81a80375f494886ec142a00dd823d221bb500a6437b6a97886f7086f10173e449a3,0x1913a654c01d8ab8b803b3d127008506ad600c39c568017779bb8213cc19005913c73a18f0a558019776283831af23030cebbce480066a85206ebfe04506ebfe8b51bb25051e1bb3ba2da2a0aa86586f36f0dd0169680963,0x9e137b0c8a22aa800ecfdc58021673bc802ece1780064746e6084e64e54059580b981b122b210ceb98e2600fc30d206ebe02500dd7c628d8a6de10c01bb3f62dc6f2959790de1a10de1bc5161b83]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r07_31 : G07 := gr 146 [0xb8ca900bb3755e004f3ce2a00a38cc64021672ba80323a17702c4c033c058f8c5cc13d762968264c8f200b6fb3220375f002686ebe345a8dd9378b81bb2800f91510acb886f14586e80b13046b0162604dc3,0xfe6980027e8e44005241c906596876500505466a00fa9cd2c010449cf00f69474b0d2eb4f0202d1c0e800b526bd0022cba74c0455aef2205e715e480c8d6b9a80c8d479e8a6f14ccc000d00a5838193960000cd929a0f7628d80197129b823b2f6933017dfd69602f408d344,0x1154001db6e8d805b0e18d0089e26f2010ac4dd8019501bc0162c197006f636732058ba25c410a7c1ce01a478f39035e4b25d14dca91846ec17c598dd81dc7f1bb25051c3765262d037a5506f0009d82440171244e43,0x5d87cae003b1491c00a0502540116afdac0178b0ad8046503750597a270a05899e5c810c549cd02cb6e18f066210a0809581647c070803a40dd7c487d1bafda520375fc22d86ecc104586ecf18b80176c44e63,0x4ec1c99003b37115009fbb678027a41c44017929b782c4ed799058ecbae8084f265d831e0c2c20214faf7504a268a42036678cac376a58498dd991ab10deb8e1ea1bd71cbda29f4116a00b14e84901647d4943]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r07_32 : G07 := gr 151 [0x5da36b1009d86933013b5d22200f0a8464022a23b60044f416f008bd42f0058a7de60109e76b682c91659c0596ffee40590f65e033fae58f0dd8746a21baf9315e1bb040a5229f8aa6b00b45a66f0169870983,0x1768dac600ecfdc54028504a0003c2051a0079206320116795b8017b20af82c73f59b042900b3a084f3bdb00b21edbb8106ad1481baf80d423766822c837b3617a06f4324e8016da08e23,0x17342fe013cca4ec01d8bc8d004548373008d546ee058d4de5c165226b80215735940596ffee209a6d147c6ec3a3518dd8328b01bb0b252837665024c37adc0798008ca6e80168b4ce03,0x2ec39538005a7abf004ec6528009dda26a00ecfa4a8023b6ac6805b71d8e00b69431e0858254f810c4049d01676b93c02c6fab3405a16e67012b01c83009e01125013c3824c3a2e4c290376a404f86ed574928be3ae8ba002d0f3c62a58600a80b892c4f0165780ac3,0xc8e3a70202f65fdfc0141519f05ca10f2f0055766a400c6d3e6c070317a9065968f6804289073c0b3107e7805a399c7016a5cf8e0406f1702085eb8dfc0c8d6f9f00dc2739b0dd94e54837bc22b0405dc27488ea6f46c10c8b71da6005d1ca140679a742891afeea402cbee5224]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r07_33 : G07 := gr 156 [0x45a600bb0f38a0178e2718014705d300215f7c280f6a3f8a01ef45f18086aa6e7c05c541ce839173b9206fbbaf2409af85e7c0703efce8dee57ac41bb582d8839e66ba7805309767016ca52a30300c9d463,0x5baa780087058a004fb327601c09be7802c4dace8045f799406f0d8a7c0b1d56500162e72c982d711d8304299632e09489641c13a50e9280b64c12d1d172c152375f7b2943767705506ed1b0ab1d2a7c53e1e9bac2b4005a1e79000caec570167ac09c3,0xb4fa38007f3347007641e4e027808c240284a39500a117f09008c1e64e016630ca80b1789c9816651f930188de710013d2cc1c0295a18386ebfe69a0dd7e05141bb569a2c37cd614d06f6dc28a0ded3a516030cd09940619a12a00b1bb259016a484b23,0x769989013b0f264027a454cc027e769d8058a899500b2aa3360de24f680163b1aca83762619a059142b2c0853e6660139e369303176412d0dd81bd421bb5382e43767885786eceecb08a86d65ee00279f3d40054907b00b3d3c5b01653c0b43,0x2ecd562c0277829e004fddd4000b1e4326010aaf61c02d000cb042ee23a006fad13280b2fd7e7c1bb102ce037eca997063ad12081bb100a8837633f5186ec010b11bb3281721bb3f72c800502e79800b400f40171438ce3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r07_34 : G07 := gr 161 [0xb3c70a82000a80d1405a606a30000d216300297c6f4198ca954c0005a0b60167a6d2a02cf4d680059eb3c740589ffb700c4e05900189c0736000000400aba960628dd7d14c61bd88499a1c4d00a14009d945380146447902c57514a3,0x4f774f000a18ea40002e857801de21bf80141316300589ee300002d15c0109decc500b3d316e036243b1c1a25c6e0c062874ba8000009031bafbd178535dfd31ca09f396906ec948e30dd88019a1bb961a9800a32e3f8162608b302c4df9003,0x38658400140aa8863e3d1540164f42bc031a1658800b14c8d8000b457104279931204000363c06c4ffcb80c51d979000000a04530ec2b08a6bac26314c3cd8bc1bb19d1c6589d2b33400008a5401626feab02c4c11683,0x146e54400166aa180060977c00066cabc00a050600013e31b10000b456f0167a6ada0675c36540ceb8bcb019d7ab7401b19b6ea530e8830c6f5cfb640dd8dd4df8a971ada61bb96229c0005a23d00146427b02c4c115e3,0x450a528008b39a200033395d0c7ce12aa00f0785f80140ebb105b22b7580001686e4089df6df805c761ce00b3d356c01ffe1b34036245e6006c66dbb14c3b10c429aeb6d901bb99e2a000a3273e81766bab102c4c11603]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r07_35 : G07 := gr 166 [0x13b6d2c01e168c00027c676300589da7600b14a4500005a0b98213ce18b0427b4ab802ce9be58059ea6bc80c50eb7629aea3580504e3a3543764a47206ee562870ddcb114a0051909f00bb08d560162620b502c4e29023,0xc32c20044fa5082cd6c4948005b097a000b702f60003905f0013c6aa58044e8535002cac24e084e5f53c331099cf814ec0d85029d90b0c053bbd61c0000008214129d8978a6fa25c314de0f33e29bc48684537a40d100021c11315788114a3a528231c74a532530189c086a4,0x2855a700028bf460000f1ac4005193df800d89694001b1373e000169ada0b14965400b13c2ae01653311d01676a6e80362416380c4e79cc817670574000001e0255d778af4744d32638000690cd0ddccbd081c4d3fa1800a3223f0162bc8a602c57a9083,0x520e5840014aca380b6d194e000c542fe00ec5953000a620bd80162c12a005ab431c05d8bb6240b50e19a816a7713d01629c328036240e78062730ca8000b41071d129a98a1baff930837fd765ec54b540d2002760936004ed8254480120548162ba2a402c4fc1183]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r07_36 : G07 := gr 170 [0x1e0d52c002856a38000e4180013dd02fa0051b45fc00b1d8940003841900427e3aa00589c362c0b400e9e80b3c719501b1263400314ec6640a7642c186ec014c11d13fc58000035437c3773b84a87134309600297c114058ae92a40b15d04e0162ba48602c50291a3,0x1140549000f00a98004566510001ce0be003c6937d00778b2fc00a218600016b48c781628e98a0167ac32806c480e8007620ecc814eef5840dff269861bfeb931229c2317006ec9a0df0ddcac93600533422c0b13005c8162600a102c4fc1263,0x327996ab8004fc14f000510aa202db46548002df0c5803c3c9920cc63f2ce000e886700b13a8c60165331400436d4b320c5148e781275f4d00176701960000f020c504b40274375f90630e89fe8c20f3b8818e00034838c389a7c4e0014dc08e02c57a10e3,0x3b41a580b78d580004eff2a419db7759c327c30b4802c4d13a003144a780067206740fff31c10213c059204277d2f60e03d06780b3aaac800b22318f018b82334535d58b0629b7844c00011d4f88d348c1aa00537023c0b19904f8162604a002c6641243]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r07_37 : G07 := gr 174 [0x113d9490022b32941902cc5a001d97ea8804fdd39101da9fb1219db515a40208cacd02d87699104277d3180b3d316800b3a90cd80b160197018a1ab3037adda30e29b7804f06ebef0c80dd9fa5f00002dc39000a66a480176c44a202c4fc1283,0x1cfd8b30017ba18b005722716039638e2c096688c582fdb3d4d0327286cc0be523e2c0dc318b30340b5d8b0cfc220c21a4770984ad15817195b6870e329f051dc659b9a038ca9fcae7196a4712e3018f87cc23,0x50116c4009ee1d6a01b935af40323a8de80103f7bd00791617a031e3e69a0ba8b46201b29cfc402bb9b36a0619f7af409d0f75a81a18f9bd0ea0972cf002d805b051748733c33f1796c14a47f2cf0d23bf9b03,0x50116c3009f1dd6001b935af60323a8dec0103f7bd80791617b0b6cd86c80ba8b46181b29cfc302bdf33600619f7af60a1f3f5801a18f9bd8ea0972d00e05f45b05174873406b64296c14a47f2d01b22df9b03,0x5ccef6000c94e30001fb9ae00b57fb61031769ec219940fd9c333113a98162d0f7f044f986fe02d05bdac0c5261b5818cc137b031994f18063779d70062c51641b28d86d701682f58e032008b180c526763802a5b6c6042cf9d903]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r07_38 : G07 := gr 179 [0x18eca65940b1420b080b15d17e0cc450aae004efc624016267a6002c50d50002c6c314053c2a6080b15dcc881739af7d02a73ab0202c4c06340c4e01c880c7571938a99ef1ae1bb0ee3140589f85ec5744709d004ec058a009dbd2f0109c80600213904c1042c0f1863,0xb179f8a0c78cfeaa191d97da007847fc50666e87550d04ffed00b147ce5c1b2c03c082163bb71062cd272e095444dc473c4037000b476eb82b08055c8566051b90063e3f5c016546eb202f2a85643,0x3839100038caf80019b8e44006761be00541a1910082f4af80170cc6440253a8be01634939c02aa34ad0059990e700af0a8b401a54559c0355183383774683e0004cc04c8dee780f80f1f949a637d18c3e06f29987c0798c50d3004c3c1323,0x121dd7432970fab800f3137c009e3f7301a32bbe083296c7aa02c6e0f8402f5e56ba191db3d7c0c2cdfbe0651a3f39062cc6f305056bbb862a7ff96c46026aed8285531d7650d6afb462fb3b95f8016936ae01903d55c3,0xc9d35eca001f18e48001809bd05aeef3560b37b96ac19dcfed940216ffc90017a437a02c59af24058bafe2c0a7befc4018d00792031b6e7160051f4b10a1e6d16b9413ecad70005c7d84005bccb08013e6f6202032029e0406405303]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r07_39 : G07 := gr 184 [0x13e8cf0e000697de0010073ca800cb2f6e06c497e700ac88fc8c11d279c382f03f37807e2f072a0cf890db86f9189798ec84b6f31aa386dac3afe41bd400efb57d0e66f82f5022d09df43,0xa7930007d1ed80082cde6c0550efaf8078a3f77058e7d6040e75ffc081d0301c98303ef36c05f2306ee0fc8b0e6c0eb409af8ec0356f60e194d5f4382684ba0733d617b08167defa1de184dd03,0x1346f5a001cd5eb401478eda81c4d7d8002d6b9b0507189c2000e49d7c000ffb4f8601fab6d0c072e216000c979fc9018e8de923e85e3ec97d066799201849fba8039e687c806b30ef900b0b79d43,0x36e6de199a27d9c01b1a3cb000c58f6f00758dee608ff09dbc1877fd958407e7f2b08108672c0cf890dbc1b5531b98d512d6f71c0e3b5f43b79cbbe86a968b6a0ed3406f41cd4265e83,0x116c98300172070601478ed9816b3178282d62b52405a0a1e480c97abc8c18e866918707518fe0dfa969d41c0befbf8380ba97f070e5c0fe0deee1dd40184abba5f692e873bec9c0ee700b0999d23,0xb681b8c00055e6ba000f785f0076372c4802796d5e0cef06ad205df8a600166112ca0218dcb70016530eee093ca35c80632c4bc14d760af88bf80a99c53648737c7452c5720000116b700276116c3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r07_40 : G07 := gr 190 [0x388af2004cfde18006789bc837868f000db0ce6600daf0644c36f4bf9802ebaf323070112e000dbb66c4c00153b7f4567a18e5000cb6dfc1c4b3cba62b55cd728774042f97d99ef5cc3,0x1f00f4200020469401ec76d200032d374002904ad80028d46540051adcd80078016f00c4feb28018b35e7002767cb6804ec3b700dde1a6e81c01895b037b0a8ca86f615b9b0de6c02de1d397d6503a756bce073aaf96d0e75476e03,0x16f34c0278226b800c65fd280027999300001ead600bf7ee640005b9b70000d2571000f012e40196e16740354abcd004ec35730ddcb33261bafbd5ac38ddfdcc86ec9736e0dd964ae21bcd825c83a8cc2ce87567579a0e7546ae63,0x82c6a8000e7ad180157f5a302c55526e0590bd43c0b181e9b80b3651420b131da1a02cd80508059b1ea100b368d420b14a021a031c545082ce9f68680c710142018e27a84031c635082cf0008694c3ea937298adea1e53110f4dc6ecfa8a13e4aeed0d1bb3e02843767cf5086ecfc6a13e4bb010d1bdb4a284f97a7b4346f6d00a10deda3d421bdb51a84f97d80435fd7a580b8001de005002b1c00a5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r07_41 : G07 := gr 194 [0x10388b4401d1a1eac058527d1002768d790024107060049c4d680187c0ad0032093790121cdecc01616060c028ae6bc80573e3790e2691af21bf7a0e0c37f289ad071cd815a0e3bd26f21df31bd983a21c0c1873d3cd790e863c6f23,0x14511b5602b5776ac043df9d5801208386005cec30c02774f5a80503e7c3009ea8f86005e2bb0c008df85a8048737b50058581860dfbd070c1c69586183c4d9eb5078c5cf860f1511f0c1c6bd7618387af0b5077cc6f6a0e887030c3,0x106dd18002b29ad011401342005191e9000a4abd200b186f490163c469402d874d7405c4b1be00b8a577c016c7ceba000143ccc00054b888dd816f491bb0e46943772b4d746ef931be0ddf3577c1bb99ceba1bb0c3ccc37644b88800058226000a76c123,0x487a4001029f480133f7eb803ac77d9004283b98004acff3e0046dbd6c009357c38044e979800acddf080135efd7c39731dcc071147f9f0dfb2deb61bf92be1c39864bcc07424ef840e72b7ebe3,0x442b58004f766980005b9d2009e613ae016264a9e02c7d6540058f39a280b94657a01728cef618fe7ed500027d8ae8000b493a00001fa2e0002d14506ebe12a78dd8859501bb0ee68a377f595e86efeb3bdc53bafb540de1b62ba1bb2524e8375f7e8b86ec9451400102d0204]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r07_42 : G07 := gr 199 [0xa86f5a0047ea6bc00a939d38015211a501631829802c50554405b0f9ae00b63a75e0c8172aaa0009d8cf00000049d8000b41151bb038298375f455446ee579ae0ddcca75e8a7992aaa1bb958cf0375f049d86ec941150000b885c3,0x45846bc04f0b4d98000213a500021c34e02c544d180591f0a380b1f5b520c7ff32a60013ec570002d04af00027613d0009d927c00003f4600005a38b0dd7e13461bb19c28e376216d4a29e04ca986f0db15c0de3012bc1bb9584f43786649f06ebefd180dd928e2c3,0x9dfda4004727b62013ca2e94031819d88027bd7a000052932c00c51ce5c00d90aba802fd397800a3db6ec014f285dc389cebd006ee749960e3a4e72e1c1c055d438dd9cbc073dcdb760e7f542ee3,0x9bae8c0025e7d180b374d44016312a8602ce8a5100591d4a180b6bf9430170f8a8802e1ca51005b854a18004d89320004a8a640009214c8002724990dda04d441bb032a863768ca5106ec654a18ddd4f9431bbe18a88377c0a5106eecd4a186f0b89320ddc68a641bb8a14c837862499000218808000dd10104]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r07_43 : G07 := gr 203 [0x2109aa00002675800098c6b00012a1d60013c33ac002c26358005810eb0001300a10002453420b1345e52162f20ca42c5f789480007f342002c202840057d4d082cea9794859f783290b3f3e2520050bcd08377200a106ee253427c9605e52f934a0ca5f26a789486ec5f3420e03e02841c0754d09f2f59794be60d83297cc1fe2521c003cd0a34d8390c0001e7206002b2e40c5,0x2a33f4e001fcce9800e46fd300a6e73b3009ea274e000079e78001431c80002f538d005b8cf1e005d1ce34018b31c700465678e00f42873c01a200e400352d1c786ebfe79e0ddccc7201bbb54e3438cd33c787032738d0e3a8c71c1cc8d9e383b2fa1cf0754603900eac7471e4,0x529ac000a9bb68009efa69801608ed980a30b5ab013dd0b50027af86c8058c50a700b23e94b0c8952704001dc55e8003ba2bd80087017c000a14a6a0014294a0000870938dd81a14e1bb19d2971502e4e08379a8abd06f35457b0de8a02f81bc3a94d43787529406ecee1270013ec8324,0x46a36b404ea48d480a0dfdae01481236402864f6c8012b38d680a3551ae00248229405351c5580a9b2eab814cb714102b5b22ae02729c4d0012e56a506fe2114a1ce7ae2ac39e7d755c739a38a08e81691570f110e2681c46ab5280090d6140025f1028013ab60403]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r07_44 : G07 := gr 207 [0xab86b000008dd68002763a60004f074c003b51684058c50b080b18cf610b13236821630044bc2c60328700005cf4300276629e004ed9d38009dbba70013b5f4f000005e103760685846ec0e7b0be4af1b417c9ac225ef935994383761e7a186ff9314f0dff2ce9c1bfe5dd3837fcafa786ebe2f080000bfc144,0x453b5d480029c7ac0000b67680001f3ed0000039d30011417a80022a375000005be980002f1b0858a323560000dbec20002a7d10009da1a58013c3f4b00280be9200013fc243761f1b0be4b923560dd89bec21bb227d1037fca1a586ffa3f4b0dffcbe921bb0bfc2400027f13800055e21000153c164,0x68c76800e30becc0501e9d58002e33a4003218748006e02ed0002b17a80002e334502f3606c218f8a5d5c0b6535b086566e7570145dde7e005a5ed4000c861a286f142f500ddd8668a536bc0d8629d1cbab94cde6b618aa4fceae1e3b3bcfc3813bda80704ec3450146304524,0xed8fb4001aae75e005ad3e94015dd9da00056b3a500347df5e000b92d48002cc1a88151d8f65000ad668c006461d4800b55fa88016b4f460ddd896a41bc5e0d4473c347b286f14b3460e09f0ea41c0a2fd443814a7a30002ec22f00328bc5e3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r07_45 : G07 := gr 211 [0x145e5f66028e536cc0216f9d9804c55d85009965f0a028bb3d80052e16c400a397160014c33f10001f3ce20028738c28042e2f600e706bb0a1ce24be143c7667b00791a2d880f1eee2c01e47e7e20379d79c4073cc71850e5d85ec03,0x36035e00a649ea00129ead70086535a2004d57f5c02cd89df42c6885ac06448df690c8ab06d200005bd000003a1a00dd9f277d7c9ce16b1150277da62a0b41b486ebf6f400dd8a86803,0x9d94e9c013d25d2002f353a70059e074802c4c2df8001419c50000c8b8900068cf1202f7b8df8003bb7c5000004f1a000faae34375f02df8377319c506eca8b890dde4cf123791f8df8379ab7c506ebe4f1a0de76ae343,0x12be3b50001cbf68028b7fecc0019e9d3801b823a701504776a00bd4ced0002af9a600033d3470ca8ec6ca191542d9400b49fa6001b823470de27e6981bbc74d1e2a8431b2c54160b650e04e7e981c1d88d1c0516e1150002e3e2b00321e4563,0x840d680278a9a40050f634a0003846c405406ed8002c595b1016317722000045630059358b100bd8d1800c892f6d0001d884646ec0ddc886ebf158c1bb1f62c43790746022a053db406f3421190000b88603]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r07_46 : G07 := gr 216 [0x13b9b4002aa9b62012a2469c018a0dd88095b77a2016dc172402c4d5630059e24c500b72a98b0164d7ac600205d4706eeb85c90dd7c558c1bb4a93143776ea62c6ec7deb186f3f751c000b628623,0x807274c009dd969400a0d0d8801d3e9b2000a9276202c8fa62431f1b3b3800069163017bcfafe001dc6e2c002a31b100028711d000ee5e3637633a62629d233b386ec491631bc8efafe1bcd46e2c378931b106ee6711d0de6a5e363,0x1275bb5001322f6a00a601ea001c655d4003a027a8005a5675000c8e1ea0019bc3d400022077d0022d56fa004a89df4002e59be800ad877d001830efa1bb801df437ea55be86fe8277d0de3566fa1bdae1df437bfc3be8012d622c0024f2c583,0x7c09b400762834c0131e8ea001d978d380a19d5b00063db34e00c3d86c831fe61c08003845910007443000027a96480040b0bf00077417f00052ea5514ef70e04377b22c886ef821800deb94b241bcfd85f8379aa0bf86ee7752a00000685a3,0x89a1db0011e63b500046df5e00458cebc008d89d780c3163b50166cdf5e030a4cebc061709d78011533360023d466c37a698ed46ecfb7d78de9233af1bd2e275e1bf4cccd837ee519b07ae633360f5df466c3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r07_47 : G07 := gr 221 [0x886d0000166da000077dad000ad6b680015be6d0001754d680b1521b40162b9b6802c69f6b405b4dada00b69f9b401683535a0000b3448002b7c890dd7e21b41bafd9b683760df6b46ee95ada0ddd2f9b41bb55535a1bb033448378a7c89079d3cd120f44ff2243,0x1146e7520229cf6a4000290d600004f5ac0000adb580001666b0000254d18589e73a90b1447b5202c6086b0058bfad600b186dac01631335802c5ea68c00006f9b80004a93700009521e00012a429f25a39d4be4b83da91bb02435837603d6b06ec0b6d60dd8199ac1bb0153461bafb7cdc3761549b86ec2a90f0dd8552141e7477cdc3cead49b879d5a90f0f3ab52145,0x2105aa0004237540008456a8001095d50001cdfaa000401754000699ea8059a02d500b341baa016682b5402cd0aea80597efd500b330baa0165acf54031bc16a806378dd500c6f15aa018de5754031ab7ea8063705d500c6867aa00034ce163767416a86ece8dd50dd9d15aa1bb3a5754376637ea86ece05d50dd9667aa1bdb00b5437b606ea86f6c0ad50ded82baa1bda7bf5437b5c2ea86f68b3d506ed8670b1e7860b543cf0c6ea879e18ad50f3c32baa1e77dbf543cf082ea879de33d5079eb670b0f64cce166]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def rs07 : List G07 := [r07_0,r07_1,r07_2,r07_3,r07_4,r07_5,r07_6,r07_7,r07_8,r07_9,r07_10,r07_11,r07_12,r07_13,r07_14,r07_15,r07_16,r07_17,r07_18,r07_19,r07_20,r07_21,r07_22,r07_23,r07_24,r07_25,r07_26,r07_27,r07_28,r07_29,r07_30,r07_31,r07_32,r07_33,r07_34,r07_35,r07_36,r07_37,r07_38,r07_39,r07_40,r07_41,r07_42,r07_43,r07_44,r07_45,r07_46,r07_47]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem rs07i : rs07.flatMap Group.ids = List.range 224 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
abbrev G08 := Group (codeRow st08 st09 8 506 9)
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r08_0 : G08 := gr 0 [0x994c04000f5100805d7320100b9f340204c949004098ec6008dcbb0a01060e1ee96373018c046e5f65808dcc663011a43c560209750552c6911b5808d221730103b5ca8020769af004691359809efa3c70a291860496522eda92c3,0xf3eed4001e7b1200037adb80006f55300012ce2f88825a3d7910465da12208a1eb00011430e000232d74910545cb6000a8ae7c0017f0558882fe8239105ae639220b5c7024456eb6582a3,0x2c520517000077e0400763481a00ef4f03c01df090780280320a0589f7c226f0daf8186ed7c7010e89cf2008a7c650703787cf80c6f0fb901c53e3fe387c9fee4542,0x15fc0800024c81001db2f07003b4920e00a53c42e014abb85c02962b0b8052e1217058a2bc240b13e4848a61f910314c3ca6060dec24406f9541d8ac37b1170186f6396030decaa4063,0x327128f401f14606803fe640e007fb901c1f24b38f401f67406bf3c9fe077e7c1100e380fe20183822d20307044e4061c080900c3a8f420387511fb068ea3fe40e1d45e081a2,0x82c024000e7a040162a9a3e02c85e87a0590470f80638a802059d3ec2e018e20008031c4f0100638c602059e0002e2987d347c5315bd0f4a62a8e1f0deda50047cbd3d85c37b6800106f6d1e020deda8c047cbec005c3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r08_1 : G08 := gr 6 [0x84202400160c0580040940b000860c1600584001000afa902059d52e300b3ef0460167e7c0c000a179020701f00040e03aa408f97acb8c1f306c1183e60ff0300e001e4082,0x7f8ba58460026ab049fe42160d80f08c84006ca5291c10ebe440821dd6f8109c89c84006cc8f91c0a9c131de3b02464b16435ac128c781891c75dd24408ebbd1e81463d87c8e7e86740ee3,0x26562700092ec1002d89e10005c28a2080b84f841016dcf0800008bf04800119808800230c110004720243772de1006ef70a208ddedf8411bbaef0801bb83f0483770980886ee10c110ddc320243,0x1a54350021c141002cd9b91405fdb121800230e13000e39c143767db9146f32312186ee10e130de5f9c142,0x30b82c0007e31a80b13ee460163e0c7e03138012c0627092500c4e464a0189dac960000358346ebe77230dd88063f1bd6e009637adc49286f5ba3250deb7d64b0dd7dac1a2,0x58268a40015911b800220e0b00083dc6e0313cd93c062a752780c715e4c00045fc1c37ae0d93c6f5ef5278deda5e4c0ddc1fc1c2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r08_2 : G08 := gr 12 [0x12d70117fa794036003020045fe67ea0d80ff8004101f57a882118a754082091705884676010208d6b8204275e401044e966a208472283029091364284dcd53054b26438089645b801120a146a04fdc2532c4829a50811056fb10220bb702043,0x133d20a01397984c0039ad02804af0613004df6c0a008e310140d82932c40ffbfe3b81faadc777d2f3d52c39ce930ac73a6fe150e700dc2a7d7eb052c2,0x2e321c002b83c1e0ded24bf416e5db56070276e201e7f0044058fc31870ef319b078eda966fd0fcea85582,0x5052330008aa476fc701981c03efc31d023f77688126c805111e14719e8e3ba21199597b5a3b1e049d4742,0x49681602cf9112405a5b22400b202442004ec303000003f03c003df5080dda744491bb68c890376249108389a0c0c06ebefc0f0de73d4202,0x4a20420005780840788382900f014052084e682aa109f705542142e8aa89c908c52138f958a410a2f4d54e95246109d290ac211065f582a73184f554e635deaa9cc67cd55398e49aaa3,0x5d08400053610803b3824a9076328d460dea442901da7d35183c0856a9070b6854855e5c4064ac24a10c9e657dc1a3ce453c342]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r08_3 : G08 := gr 19 [0x1c57719000168a1700291841e00bba983c0379590b837adcb020498aad1c0fbd34c08decab5018e107f63838c9b54891d9b7880a3abdff011c25b32033979844882,0x2c0204a0054380940788382980f0140531392118a6271f2b14e4e552e6649cb4dccc93961d999272edb330eedbc6129dda3ac258437559302,0x17a1e34002f9c430045a9c9281bec91808b2c3ce4a087e36600128be4b186215376300dc8121f123fd5c3e3d6a688d07ad48f0c15c6d3f01101d81e002,0xfe9393075fae7260ec8c5dbccb91d6cf99723833332e4836b665c91a1dccb9251f99961,0x220d04ee3499a0780125b413bfc007c1b7f642d046fefda606dfdfef40dbfc0cb81b7f68fb0463d2c9a09dfe9dbe0dbfc5c68237fa633036ff4e3a06dfea3dc0dbfc82d82326e80f8364d985a08c9b9b4c0d9373de81b26e9970364da1f608cb1b834139387b7c1b26f38d0464e1c6606c9c3c740d93887b81b26f85b0464,0x71a4c743cff01d2889fdfe7f113fb0902247f8053c48ff020e891fd9b79113fd424a227fa6ffc44ff1100891fe9ecf123fd433a247f8e3e4444dd1d28889b9e7f1113649022426e853c484dd20e8909b3b7911138824a22270effc444de1008909c3ecf12138833a2426f63e4444]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r08_4 : G08 := gr 25 [0x34e0dc0012180580b47804701762e49c009d80070009db00b800a414161bb61008e37869c938389a000e06ff960170dec4282c2,0x574e034027ab41c804f62210058e829500d904d21816d268531c6d0141f3777a24406c20ab03037a8b00d45885c0441c76224322,0x1fe345a118005f602f7f8dcc0440dd7d14c0214cf6ad0429c235a06ec6e6600b172835a35a4404b163fa602f473c66a608ed1775691da390ad239e671302b66c01ac2,0x4c60580006dd0b1fe41f8113fc79342201e2320b003c1b5160214cd2ae84295f3560853f62ba10ab88d744e49482c09c87d4580857146ba74a9a40b0e94dea1648f8c32144768b2abaaa7e9c5591da5d0aea3b53b15d476bc62ba3,0x7e4072002b040e40784783600f49a06c078e60a740ec678cdc4e44f83603b54f33707a37a6742732a81b24776b10a963da20392c88e20727b217d4e92d92709ba5b5b41373da0ec2743,0x3c312310205ca4ba111358d6053d7d32e84926075907bce0e922e00b4d24bd3323189d77ea75831531aeb22,0xb9e3078009e101805672290e0e40152a01cf698550393930ad4985708067751e60e12691380f8e0bd121a2e73dc8342]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r08_5 : G08 := gr 32 [0x237a06a026f540a00130781a80c4ac054029d5209a05341414404e1f01300d7240541bd6780a839d4e4134739ca82887881e0261bfb680a82,0x9cc52058af8a080b16814100b1dc2520189cb4aa0313f09540002911094c3fe2822988205043761b09486f5bad2a8deb8c2550dd8644422,0x213c5a0003b48b401db2f17803b4922f058a2bdaa0b13e4b541c7fa1a2039004f44072036e880e40dcd10e891af009d12192015060305302,0x632f46803be0f9b417eb276d83c4cff37078b7fe70271e4f9b41dd6e79fc8e9dea2b4afce1468783f37b6cf62f979b9ec697f382e606be7e2,0x2f946203db949ac1d8b219c03b3b3f3a073e2c67e0db250b744e77a935c76f5da983a530546296c88cce12da3379d1e161b33f8c87a85ba2,0xe2cf8c80008bb1d805905e3b07183ee860da9bfb681bca479e83b94d33d07b19be8692ccdd8815dbb1901aba83fe034a41fa4402,0x41dc4e02d8709b805c4b32c80b8a6a59016cb9cdc00016089400054f178ddcac26e1bbe4ccb2377cda9646ee7673706ec382250dd913c5e2,0x114ed450058aeca100b187f400162dce840163b3cb00313909c806279f3900c535e5e00009fc58530feca10a6227f4014c41ce841bb0d3cb037add09c86f5c1f390debc5e5e0dd85fc583]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r08_6 : G08 := gr 40 [0x1347148162ab68302c8fbcfa058ef7a0c059b412980023ee2d2987d6d065316f79f4a627ef418dd9f82530ddc3dc5a2,0x2bc8dc0167011b80b3fb2610168e7cd405e624a040b51c14080a30c23201de944c20333739a86ed459308ddb03e6a29b592502532de0a043c7761190e15da2611be6d9cd42,0x125223601547dc6c02da3c9cc05a63938817c2328502d9ffd0a031f0f9cc067941388ddd1f2731bb6ae4e253758ca14a671ff428dee53e731beb704e22,0x9e9de3600281406e05d8851f005b3bc2b80b14e05b018b280be535d851f06ee83c2b8dd7de05b1bd8480be2,0x12d26360017f046c02c4dc9d0059e3b3a00b7846740173a84e802f0989d005f2b33a0dd7c72741bb4aece83778519d06f03213a0de2b62741bc9ccce82,0x277e1b80b3c48560164040c802e28418c05ca48310029f40331bb4a90ac3762481906ef988318ddfd90620e2ba80662,0x93686a02d8891b405b1d23600b6d046b00594d0680009e20c40000781c8ddcb246d1bb9948d83775811ac38c4341a06ee588310dd7de0722,0x9e741b80b13245c01632c0ba02c8f91a00629d43000c4f2c691baf848b83760981746ec672340debca8601bd7058d22,0x48006a02d21c1bc05ec692d00bb64467000ec5874376c5c1bc6f20e92d0de1f44670de6858742]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r08_7 : G08 := gr 49 [0x17886e02cead19405b9da3300b24407000279f0763768ed1946eee5a330dd8d40700dff5f0762,0x8368f4013ce41f80286e04200517ac8402d87004005c4b10b00b8a5616016cd6c20530fdb884a6256116884e90e01109e86c002,0x1638f9f27fdb038027adc400050c7c8202d87183c0b4e4b0b8169d9a17016c9bc1e02d2a782a29b9301914c3ede0d8a6ec7c6453128f839f25f691308ffbfe0202c615c002,0x55a3e00763249200ee6591801da3f2480280fe430435e44300875b187010ebe50e021b32e18016e39c265312838b06ec34f168213dfe0202c6c1c022,0x1e3c93c01d8bc25863ab4c040db09c4600e01f00700b4f920b14d77d3538a6fa32c914df7a36a29bf306dc5380d0dc04293c0062,0x5a8ed851009aa211a175b5c1d5ea47b80285c30307701fcb591a1bf8843589c39b84c85af5302a10e8159ac2,0xfee91c028a975a003ea76898c74a04f3163f1a9e40c169523867b1fe8e04ca6f56803da21a2437739d980653c3a38138e756602,0xc5c058c014693af40be3bf21068c59686111a8ec8518fa099e8381489808e02247010e050768438086dd08ac962b630ea4782bd1a841fd0c2,0x2c4b2d80048de6802cfebc72ff3df381c06e6d94507d3b0e8a1bb56ae6853246ecd0ac5bcd2d9597d82681ea1784722]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r08_8 : G08 := gr 58 [0x12d70450b5e8989a0030201142d227e2685d70dc750b9c458ea0622371140bfd162285ea54cb10dfb17eac326e372646495164c85af44c2b150fdc2ac2,0x150c0fc3939c42100427e48800862e1140726f14000313837d804ecc4a6009e8f14a532c2c2a037a2f9520f3f0c01f00023a4322,0x1da092801765e4d01651b40f01d94655406d8e4a98de1c9f0b94d8b8c183789314766f345fc046ee5ae5486f234cab8abe5f4182,0xe346900021007e0989413e41312837d024eac8a3033b3b14e3763ec28c6f20e87c94cd87b330171240322,0x88a11800503a364586f407a0630d8a020cbbb1bf01289145501b7838ac458a7f27a6ed78e51629bebe430de21f2a40cb1d94882,0x142cce0001e6c10812891354804e1b48b37adc0eae3764dcbe86f2344988de22e0a72f646f4402,0x7c5847009d935661cfceca240cebe356019dbbaab037050d4e530ea64c8ab853c6b86f6180a78e951a8182,0x17366d000210080002ead9b813b61a7f0276b46fd0367f35560946ee2b4de1c53ad94c4369431bc81d25e2,0x14e235000144042007b9c1121d74502c00b28da08017133416049e8a95c18e0eaa806ebe03aa9bc4a79441250558882]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r08_9 : G08 := gr 67 [0x78424073c4428a04c56754609940aaa813891c56a2d922b3529d4995bc3764282946f23b97d9be33d9400013ce8342,0x158490e7a7a11006bacd21c131e3c549be87d8da37d62f26a376974298df19708014f532b403110a20062,0x12d0e540025b2486003012950005fe921804e4928d00931251a05d66484c0b86c9098574212d81bd3826ac37abe4b586f31c96b41d2776980bad2fd2c2,0x10b2e90682cea74160435e8c74068088a94de21f79914c5095413788971505313ae2a62a187c5714cd78f3610ab44c322,0x8b234003dc2cc60c7a5cc5a18eb740381642aa1d82144a4100632402000676b1a90a66bc79a8de40f538299b891542,0x9dc25873cae89204c4b894a09a5612b0de1b6aa114ca4f544298a8b146379d234006f268f9f0de4a58ab01728c8342,0x15c494a8063e409a0c759c0220b13be8e431de3b0501a41e4ad29949fa045315cacdcdf1c47981bd0335430df0d715a2,0x556e2be007dee9241caf382681bdc8c1a063ab8a2f0c75ba02409a5602ac6f39c7a00de4c353f1bc8b515a2,0x770d48bb042c5a020087f78058193f227c8265298a70d2690d166f6bef298a693a47c8de40f53c1bcbc11582,0x7c391821d446e24831ebd3050646fe01305a72bc746f0f94568a646509c14eaf288e1bcd291fc2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r08_10 : G08 := gr 77 [0x14244b1402e0116282c90721605a3fe42c0c9eecbe81959097d0dda4576d29b88be8a37788fccc6f2901b694e402f451bce37e662,0x1d9a12c39d80c340058a88bd00b2c81800b1d510c413c9987e01c9f80fb29b1764683802260eca6588ea106f4ad13e0051960402,0xe4e1f0d001150e2fc1629cc0b82c62801c058c5086606c5403f00d94407f1bd90083229b0bc4665335ecd6c6eff349a8df2db14501649a03e2,0x3a75ea60804f4611d009f8e23a1d411c30410ae9612c08a9702481152c84603c46435a2a64286c14e1954c12b20d023a5643a4474a718f860970348c250f701e1ac2,0x4a20bc0005781780660e84000cb2a08000d89a2c001b2a8580036c29b007dce70800fb7e810001b788d820454b8124089a4024023f922acfadb8bd34e466b82f1c8be405e39736c2c072e84c580e5d440b01cbae51600feff22ac3,0x18037c243aadc9a345a0c36ce00a56263b12bf5886e25843b12017e9325903993e6b422825c9662c5381ab1561ca2ff8c334b6126fd360d186aaee9670ea57d31d11272a6b42,0x2454aa03292ca080265b968004cc62d10fb648d040135acb4808c7c9aa8dfd54eff39176fcab180f31b46301f3b6846047d6d20f9d88eaa2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r08_11 : G08 := gr 84 [0x8792f8007e125f009e7e63c01495cc78026f316983d8eb35407b8a86a86f0d00da8dd87d3b61bce2c36a37747a6d82,0xe5d9cc001a613000ef9b2e10fbfe4dc20c5998c505026bb8a0265e731512b108e2a1c0c9cda46fae23b49592d42732b209ecc02,0x55e231000a60847009ddd16c0154922d40298805c03186d8fc04ce8a1fc09fd083e86ebe31aa45418b0de11fef283e2,0x9f23300013c84800b7001720cb34640413b6607c82717d0fd8ac0241ae6f96cc5706f0d689706f720131043aee0402,0x248c200004e1240277385a0063d83040589c80300ddd6c87034d551578264030ae1bafc826053142cd68a67f88ae8e08f8d44369a238042,0x277916c01eda45e863ab64210c7a8b01c0e022d0cc10ec000b0316260fb29895c6d06ec23f4f46ecb3a9bc540b63621bc84ca6c2,0x35ac1850055158bf00a56c18418ead90941bb3ba18863acf8120660c61fc376ef0db06f2611b70e0c23d430df242a7e2,0x2de1c60805b260c40c7aa902219128004c19b9007e86f23416e29ddbfa601bcb35500de9902ae8de40fd3a1bc82ea762,0x592d384c0f87461801f0f9c2e0344920263999232bc73fca6438e7ff8cdc1cff8b9b83a056b21c7f8148009003cac010284a58542]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r08_12 : G08 := gr 93 [0x48a96c028a558e0224dde3204630acb61a3b27b7813299b8e06efd130138f0a3e086f1c9cc64de7f59821c8121f1910dd57e022,0x3a9a0da3459bb02ce0e98ca52a1d4904b06257f130dc4b0e4e2202f7864dc041efccc0446469374576666b145c16d68c6c6760b3a2aa7294a8df6c32c10fbfde6602,0x6872f804ec471700a2a5e3e08bc4e97c0d761f6f0318dc71704ca6f63e376387d08e3c001901bcd76b202012966842,0xeb97c02a09f93803b50ef401de945c800fc0ab9016e32d2f831b53b2704a5e25e81,0x19b932873bb2eee05c1354ca097f93b684ac3d97714fc47f6445b2c76468e3444c8d1c6db19222e110b242f90336c82,0x4a249800056c13001fe4626003e8ac4c03e1d186007beab0c0733246a78e650ad4f0f276bac81e51775903ca0f6b20794c6d64028e358562,0x2f64e4032974a10033aefb0073f3c2e37d3cde53a1f6c9ca10026e297144afe8e228961c244807327cd762bb601ab1c8c0127254fb8bec06f81dcb8e5c6bb14ec604e62e211272a6ba3,0x2e2cdc001fcc9b839e3897a8747e22f5042faec740879648e813263d9d826f56f3b7d2fe2dfea6bb47db0a63f3b97a9b507f6c299cd265e2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r08_13 : G08 := gr 101 [0xb4d38800a69271009ea2694014ac7d2802727971863b3222c0c7c8fc580f7624d701f0c53ae3086ee76f455e416b8a686c0d7584a4e1b7a2bc8535c534faa6ba2,0x14809cc066b194280638535e00db06ebe1fbb14a14085221a6080a7c34c05c5884e4285aa89ca4985d189c5b7d8b630e13e66de38f890dbce4fd89399c7eb435e3975c86be2,0x9632804eded24009fa224001626c4881bb0761a0327331534585bdadc6faad05a54f155eb79be0bb36d2a387c6d62,0x279e348005a186f0e4ea30d4010a0a3b83a15f87882765d9590363b427206d9204f8de5514a0c566ed0d91ea5f00402,0x80c9400fd6c9281650530c016288e100ca2ca40818fa9381018da790c01a10e2101cffc1db439ffa1b6e2a09a943c5562068702adb2c702,0x13b195183a866c5f064bedc260c75ba0580851890e40b4f001d031b9c14004c4dc25e8a7d1c4094c9f58ada9a7f255a29a05a1fa2,0x8a12e0755160c304277d872058f810e818c36c9c826b9213c45b6c42a8a6de20554a629027d29bc0b55937cd2e1f62,0x3b3435003b2f8ec0627b7a6409939d4b91583c1ab9c4e685612989b62766ee56e5ad152c9ca21bcd201392f619c83e2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r08_14 : G08 := gr 109 [0x69c34804ec631600765f1d618eacc88431d6061683de0035704c560a660c4e794c4a626d89d22a54796d299b022782,0x114860000f210d61cf0803cc1f00e1ac03186dd420638b2a788b0b1a5a94da81cb694c52012e2adcc21b22,0xb4186f00a3e12541cec063b039d9807b00476e8f20c7f7444a1912630bc18b5989da2c7d935829c5bc1ba2,0x11486300a29725a1cec063ac3a296c79037887231062889a688ac66e5ad158db1aca2da5d96937b1562622,0x7908700e78401ee1d14f23c01642521d02cf4dc39062c1ca6c8b52f5d39163e09aaa9b14656b29ea2e2622,0x8230873d358ed0e775f1de097f6f37018a502a09bd8fd56453ad152d08a77d35154e6414b71be0c113e2fae4c8062,0x4b1b401d9a077874fb8319058a5e0760ddd6c8cc1ed6b1a982626e53404c6bca6c8a6f7850d1583d9ad9bd8399624599312d82,0x13d731f00189ce480031d6c8a0063889200b15d325016318e4f02c65a49e058bb8928062c61088dff75e2c1bfedec43017afdabc47fba7a988ff8935300280440c2,0x97cf000628891c01764b27002ed9a4e0031c5c8e058aec92c0b1891260162dce4b018b13c243fad51d4c7f5b25a9c05ec834f01b1cbc0c2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r08_15 : G08 := gr 118 [0xddc8f4f01635860f00013b34486f0ee2b00de290d60000fc5a240b15723501647f63f02c8e84d453175b9486f6d41178f3c50ed50ddc3cc002,0x29a9e03cfdab3e80032a28f0006d5d1e0013b0ad4003b3382800776b05000a59d6a058c3f94c0629af12879db9ed500009fc022,0x3e4b38e500b1d36cec00b131ad00213b382004286b040058fbd68000de7a34162649308162ace460589efcc2058c3f950a6251f2c084f43ed500058bc042,0xb38507d004f508d200a3501c000a5022107a7480bb02ce9918a0013b0290a61d0d8b14c50a4eb109c8c5f82,0x1ac1241f29fc11e0027c305a0027f0cde1ea2c0a48a61d0d8c14c5644ec109d405fc1,0x13e1a2c8027a8a6b002c2ec8005a70bb0805c49a62016798892017997934530e88470abb4d25f86ff9272f109d3ca762,0x13b184e0036299721c1cba22442be144d1575319060dff201f41bfe4acb842750c7e884e4513c109f609542,0x2767a10c013cd437009ee8c410052608d8086bc8afc10d7a46088549789a2987f828c3a248e2fc394e04a189b31c502109c8b2742,0x14371238028d506f005e3b96000bb0bae80b3a665d80b8ec8c302ca065240013b62943804f8518feb557391fd7065502]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r08_16 : G08 := gr 127 [0x9e34920009f56358018bb48a12178218c086bd1b0005a8a04d0004ec6a62aec7dd7c5314252f4395ee1a289b319b44109f5d9522,0x3b19a5c004f39496086d312ec3210934a0004ec0a7298a1c5665314413b8a62a684406ff939390f3c489522,0x4ec089e006272b100c4eff079574d6504298ad05685314413bc6ff9367e0dff26b410f3c489542,0x1c6848002c550b30031b017400198c2e416260a2b81627f85c049d4306853145f1c4a625a634884e405690f3c3da682,0x331c590003e70917dd1b503a00b1552d80028505b8006630b802c5b30ba0363af0c4a625ec2f8f3a20969109f6fa682,0x50e2c9400a05a1a000196a4907a472cc6016c3f57c03b27505c002779519bb214849376441cda37611f22037ff52540f3a7a93d1d1709d502,0x3789003e80b6d90910e30640d00070bd31416260a2b0213be86301716016c3a27f8c5c70aa3719870044133109c812a82,0xf07893c01de2e2d8005fa4c202d3a321402d88830006c76a0b9bb2148612988a9e3237611f3b4380222990febaa5680f3f49a7a2,0x140ae2e80281a44b005fa098602ec5cc2005d844860007620fa3764470ca5318f71b46ec23e77084e9a96a0f3a7ba822]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r08_17 : G08 := gr 136 [0x4554c5c938c07c598f180ebf31e2aaeb6498215d2c5e80ed8d8a11ac8e727a359a564f3f16eec998a7421a0f14e71741df31a4657bfb1f8d4f2ddf4e0bc2,0x4b10314f9601e4321904460028c844e0089d0a081bdcbc2c00b13aa2400dff25022827b11941ca5995684d98b2ae88ff7f3550004ec8062,0xf07913801e3cc2d001ba80b0043ad02180862152f805c3a24a0dd92851b0e020e1f24272045707f5a80b508ff7713d0f3c3e26c2,0x2769c10404f74222803c88859059d30214086d492f80b4d224a8dd7ed9461bb250a38385ef156c8a94e8ae88ff7016c0f3a5e26e2,0x2c7ae208013b3c2f803c2e86300503408e011670c140179125b82ccd630802cef21840020583eca61df48f08ffca56b1fd6fba642,0x291047804ec0e5500765f8be00f07f19000dd405b821af290b04310a18002d92430ca625ec8fc7fb81561109f6fa6c2,0x58a1c41803b148650077310c0009dc812010eb4183021d6850b016f26188064488400a628b8a50dd8d40eb109ebba822,0x288048803c7824e0051930c800bce82d400e17a5c0218820bf8a6e411a6531420c5c532237ad89b0af56d109c8da6a2,0x510090013b2a086027a3891401e3cc338218a90c18a6eac1c6375f903b06ec9418c11529cf5a0f3a5da702]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r08_18 : G08 := gr 145 [0xbb0841802274284071aac8c6003750176084ebe180109f202301636f86701723217455d8e0c6c709686ab878b32cae0f3c5aa662,0x6410429300790e09e0113a041838f7565d82141885c018ab0030376084490abb23f8a0dd9328b40f3a27a6a2,0x4f75057013b0f0a40276b51301666b1860167554c32ae9fca4453145fc8ca62a2c768e132a56b109f5226e2,0xb8bf8bc013b0f0a602767a130022ce4858005190c505898f8ba55d3f9480a628bf920dd9658ef109f522702,0x140ee25000654cbb017125e0c03b103870003b167c94c644865298c740923762842cc427200ae084e403571d17082642,0x18272f00143ee2780303c10802c4fc4ae02e2fc42c062b390e14c619c612988c7a423761e848c427218b7879d131681a4e2e6c22,0x13e6b3900282d255019a2461a03295cb800657696f886a1af0d10ced4dc021a001b7e35a51365453788b072b0cfae0e1c09ccd4c79e833a996edc62722ddc3c4aa2,0x58da93e0005686ea042e514f8190b70b4c0be103750ddb037663a5116e1e6ecc63c3c70ada1a90ec7437521ea1686cc2,0xde6dedca1bd198b94013c6b2c80288425902c51c4ce058ca899c1663e99502cd4f32a46a7ef6cc375fb5c991aa64db30dd8e4326388365dfe2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r08_19 : G08 := gr 154 [0x2dc1f0003c0659003b13055009fba0ac00534c1380190e08282cc7cd0a0437ac21837638c47c8ff700b7884e40f681a500e6c42,0x1a7204002d1873071aa505a00871e232087a1654805c4a89280e32b15b298c4b8cc376c204b4f3cf00b7c7fc8eb4e0f3ffc2d62,0x1bc33fa0c002d0775072e61e5c005fa668e084eb89d00b13a8318169d11290c859819e6ec246d446ec4919594ec113571d17082d42,0x1f3fd32351ff13d80dbd3e85005577d08032a4cbe0109fef3a016a3234a1235e5d0a401bcca104350e17c1417cc3131bb547ebc55e8bcd78b1e799a615a18f2741d3fba6942,0x58b3f4286f5bc34c1bc393df00546dca00050b8f4002c8b4e850c85bfdc6273bc8d308052c97c0e8ea9f603a512e6986ecdc7d306f864faf8ea25935f1e7ef9ec02,0x1d894406efa066f8050462720029880b41c74634600182408d090948f1c018c18068531024598e32d71b38dd8d411510ab506b62,0x3b2a8786f360ce4009d868aa01653154438e8f08b8731ac11a04273f8c0086f104a0e3059cb28dd8d41270f46322da2,0x142bba4021ab1a4037776274058ae98c4058c681901663e6948219000d4453bb2eca6ebe79d98a62619959c0f7a74e0f41462d82]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r08_20 : G08 := gr 162 [0x1bd143b9c38f4198e863b2825e0427440ce18edcf15010d88093021c0312c454152ece375f90cb0a62840b014c4bdf2a1c0dc46b42,0xb895911009d870ae01127641c38ebc18d83767a27305899e0cc086c4049caba96db394c50b15f299335e5a2,0xb72ace8005029cb61c6ac4170017f70a402139365701713028e0315008cc004fb1aa1bb1f945629897aaa47186fb458a09d7066c5ecfa54e0f3ae02ae2,0x9ef41a83837912d070485070000b401e6216a38c203d3744a400076212e2988ab29255d82c300b6bc52aa079d119580f3a7a1f82,0x2d30a2004f7d0d21c60b41c001680e76816271462900c3659a086ea248c05b0fa78002f7714537640f0cc3760e03c4a80edc9e9e776c5681d1708a722,0xb14560a200168939405a318508019500f501712463405a711498003b16978dd8380f2109d352b02,0x2fa4087a2b90a20c7c0e0fe1c126e1bc38dabc77801bc79433763fc8c46ed4c5490abac5078079fe09593b966eadc2,0x377c9a2106f12e47c004fd107200778a0e21c6aca1c4017e9aa582c4ed474059d4eabe24256252a0340304e22a07947343dc2222637628452ca7608aae16d78a56f1d1c122b82,0x3999f7830042cc91b04293c8e20851281a810d7918c0669738d738c19d2286ebe7e484dd847c910dff4dd01109e9c2842]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r08_21 : G08 := gr 171 [0x5ca4106f34a4e9004f1b0ba2427f0c683d23c07a000825d31375f0f23c504a7632cde11946794c4b40b60e2734ab22,0x51b4e71bbeb01201c27f83101626003945efe849f033ae046255d91e454a6284c9606ed570fd1fd6a06b02,0xe90588e00076e10b61cc35d46c3c9a0e4a02c68247102c6648e002dce43d006ca281da29bbaf52453c0925a2,0xba418ddf4608f8af750998058a101b80b1e412c80dff2d443768331a66ed102344a61e205a94c5083058a70711a82,0xecc117438eaa06101637d2640435e464a0862183c005b2507b14129f8cc298a2e61653145e51ca7f58cac06ed570fe0f3c5c2762,0x379b7c74009d85453013b3d0a41cc5f251c38ed766282c5ce2620599ac65002d9673dcdd7c42a48e133a9590f3c3e2742,0x3986ba8e0730d891d0e3d1e18818ec3495031e0c82c01633306c016f0a1ea6ec6afc24dd7f00850704a91022f1ab62dc2,0x730ca5490e3af017a0b13b49980b14b8360214f8267120eb41e2531420c30a628bca41506125552dbd246da2,0xec8618000c5d27982c574863137659e2c0b31f54840b3b567b03078dd3538c1a0a546ec23a4b4a625a078a2f1ddd6810a8772882,0x9d84200148206b0428c58de26ecb3c601666b4964751d189f04860da80a61d4459ce305c29494c4db0f23807c32dc2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r08_22 : G08 := gr 181 [0x37879850803b11a55005d892561c1c413d010a22a32016779cf7469e0f6a25312ba49cdf7be1aa14feb1d6a0f3c3da782,0xddf460a1004ee40dc00f078964162e772d0906f0cec120fc31eca8ff8f598e32a526814c50831a2a0c452d82,0x453e4907f0de9551cc009e111ac16314a3202cc23520120eb51e4241f863dca62844929576495282a33892d82,0x6efa3051004ec1a560084e92441c6b013ac109d343602c584467547abb6a43763764a0a8ce89aa95174dd6d2f1b2f2c42,0x379b847c009d8645e009dbc8e602767e160398dd8a583770d0740700f82bc26ecb4528483b2a71234f0c55e46997aac0a6368c57ca62900a5a2f23656f1fe852aba2,0x29f7b9b6033e63acc43667f598116f3cb311686616688054736d10a8276da003e4eb3402f341662,0x454d99e8c8c15c1cf3156e149fc4290cf60c69cfce93018f9856a1ecf7fad62f5dd74ac69ceae871e7bbc5822,0x27a43e00b3cd4820028c91640050a323c00b17a310162ba8bc018a7597a3768e24787f5ab18c8feb539211ffe0aa442,0x331624498014658bc00281a18c089dd820c0b26fa330164e50491bfe4c60837fc8d4506ff924900feb5054a1fd6a062c2,0x87b16a0e110024d1c46083de0c1fd108419210b5c0e2330516060fc3b500c90cf344700e8b348e15128ce1c35f16e20c6b322a0182]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r08_23 : G08 := gr 191 [0xc7c66190191dec9fe30733b3dc578feec88aafcacff20011fb223522333f865435ed41a7e325a914f500b522f61096a2201bd2c82863dccfe2,0x34b265b1c377b268700147350e0ddaae20c093a839cc0c4e003080c59411f29877de22532233d446ebf69820feb5015e1e747c6422,0x50d0f80002d644a2a5c6c648000c3117109e9d61c06270215c062d1e8d9d25afb111bb46daca375f78450844686898feb507511e749a6322,0x3275e24d8004f087c000b61222376bb4380013c69428014280e403139f8ca6c48155406ef916b3909c8015f1e74f56a42,0x114f2e932405b69287003b2e285004ee4102198b193200005a08c0227f49120163c9a3837ae38480bc4306af179c10b651e747de442,0x31381226809d9e2800028501ca0b64924400b16c67380b1e4f462c4c0ae203a3a0dc246f61a4b3909c80d601ffe016cc2,0x18eb141f80003487407139ac830028321d20675c31d00c4e052b00c59431e29aec2a1e53239e1586ebe788b0f3a209512c4cb72ca2,0x22a5a703f0002af4820dde2c1d43762482444277a472084ec7ca103138d0c60315033ac694842658dda3f5291bd6e4a922,0x7460e46f86ef130e71bb1241201bb3b82f8113c044201627eca10313a70da6ebe1a4406ed1f8950deb7050a1e74412522]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r08_24 : G08 := gr 200 [0x38a2715e0e00308e80e013c97e089dc52040b15ef730162948a2018a7c1d83768da428745b7ea48d4dfd0cc1e9ba8a542,0xcd432e004157e5c02a6a7a1830c45e500424dfe8b1f7f271409e79c84b93d918e9718dbfbc8635ef439162,0x284962a00d072adc386f91508817baea10cc9f9dba08a8a5c5409654b5b94d7bef3f2ddb8867e2,0x152cab50ddb345d801da34ac0033d597b8247ba6b5123fe7dd80777a3ac00e3de77b94d8832a62e11edd4c2,0x2b63190ddbe8dde16a51f9d8033d5b7a82db597191244d25de071ef0bd4ded967769c9751aed1a9054cf42,0x13fc7006ed54c910f61fe5d00000022d800025e790163d988f1e9ec492002c4f03c06f5bb7600f3a408f11e76bc9102,0x24556402ca34ba401c6d7680031a56b201c623dd2536d16b94a682f372978b6472d2f431765a2,0x377c077046134a28c01b95c5cc19b157a303e8ad97309b33ef4638e425dc714f071b44a70ccd70469e8eeda3cee6be8c2,0x377ed76fbf9d3027501b95c5ca18ceef9d43e8ad972c80097ece34bd05d3b14f071b40a7207d6fc69e8eedb11dd4dd9c2,0x8d4e39cfd12c94ba5c06e5717207d15b2e48c12d84f2059effc7635917f6380c7c3f050f6c3e60b14f07fb8a29cd3369469e8eedc1ea16de3a2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r08_25 : G08 := gr 210 [0xf41785d200b2fccb400bab15987b45d2b20056fc5be060157ac8805f596fc83c192cd26cc0c538505fa9b34a70d27749001e3f2d1eb04e5662,0x15398706ed8eebc007bede1c1c807caf005b5b793017a2eee102de425c20526339d8063e49930e8bd63471d442fe8e2,0x19785861c3a3eb123ba4ef65091fe42b8051929d701c27eaab471e9df5695edd92c3387d9dd882,0x1e84b8ba800b4b78ac561042c700327264e005d34ad04d12cd6380ca4b30810c9e9e10539047ba87a9a398a8f50c8f271eb085d682,0x70013f1d0e1821d84356abea3411b5997a86b62c68d1318cbdea558713b74de31498e95627ee8e3856305842,0x13e6ba60027d330f8abefa5361c0a80c407a628b4d8f3d337108ee968ea0535f36c44e8932b8896edc634c2ddb8861e2,0x79d5930f0002455c800e2dbb4c39264f6887ddaff0f00634adc808ab6eb9410eec3729bc6e6ae63773c6dcc2,0xca06ddb803938fcc805e3bb5607bc14ab4022f22d6871349b8e0d8b2616e247bb03323af08b5582,0x62bdd9a0198e3b310176b4d4e1eeccead808bf5b5b05b5d02fb947367d9a74a76dcd12a047b989d78f9aa750f793df62,0xb2e04a20076d86281c5795ad8004ec45c00b26b48a049df96745335e6ae874991a5c9bea90b383ce880e6e2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r08_26 : G08 := gr 220 [0x2201be1c9be7468389c47790014beab702c7951ec088ac5ade3ac8cc4f8e8d2e8c20f4e909562,0x3cf332488027605050e2bfd9d61c0f533d038074f448171812b8121c731ec718cb1420a758247dc55e216d90f4e969582,0x6ed2c48f0e2693a2e00a350bd03910867b8902278ee02cd351e6059059228e3059ba39bbea1ec32dae7267c2,0x27688686efbf8b28ae461d923ac21f3a00003188d017779ce701626324a37adc342c79d402a58f3a7d32b1e76689da2,0x94c4000549989004f7b35200634a61a038cc9c3416e03b8802318571204ca66ea46ebf79d7c6ee941919f3c0635f1ea7c0e462,0xca412d361bd897c340203d98780f25070f0ca4ded19132d03a5c34004364063b7770910d92061a6ebf79d80a14e334f0d29cd7643e78066c02,0x1b991070ae4ae100f2a8656019e70ae44014517082f011f22048f57e560655c0ae4a61d23aca900b031330c860eb22,0x229cab24f00b3cd0e10dde189c200ec5a4443e24be75002c551241228669ce0861f648cabb1d87c4571d14cf1e76681dc2,0x3772c086803b703120f894e1d2004ee54a04899288700b13350c0f3a29290744ea63e0a6275c510f4dd752c1e766b1de2,0x17b9c5ac05c4c7cbc2e27799fca39b06ce08229b4ef1c4a0cb5929e00f97a8406533f9330b24ee2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r08_27 : G08 := gr 230 [0x1651c1ad19e21127c2627f86ec3655e49d073f425ad26a2bc27e39562a6b2018d14dd9379181ac2,0xc6a1b482550e3690ccd185ae35a0bc33c35f2966784c4ff0d986cabc938a963b85a5664200b4a283fb0d74031a29b22,0x5731d721c52d73ce2a60ae3d02c73834812045157a718ca4c6ce310f3628de6df0c53b8632a622,0x3e8c000f4d85800aeebfb78124b476ea2dbbb53e378708549158496b5629c1f36aa32a2373e38284bd482,0x6fa50e9405b0e0e660610ba280172c2f99827451ed705218ddb20a319ca9014831f5214d6e2e8629a42d9162,0x162c5539001e5414a07638c29c1028be5381e07c73900fa3bd4a775c81064f3419d0ca79cd42194fa2a9c322,0x663b6cc00602d755865f086db037e45d1c1199b1cc02170ef55c5d814e2a9723c5c541,0x13d4ed00028e1100b130154c176c459a0214cbeab059d316760ceb833f8a626da56a311810fd4623b4e6c2,0x700da8b50ec9b71e0018a9822416ecc4a0823cb292e0450f7d4a8b46503e8de901b9d9528ec8a53bed9fc342,0xe102ba0ecea31e20194b82281d11e2aa02c4edb4205dbe36786f1404cd8de8fa399c5717708b2a7e251482,0x333e5200315cadc01a0f794803292ed000cd1c56e0ed0a9d601fb291ac1bb39e32f379fe265e2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r08_28 : G08 := gr 241 [0x2c9b23803960568b003eef9170056f4160011f1c414399a768c02c4c652a042edca5002c9eb2e8e36b3ea406f8981001e74fd28a2,0x229bd0c4f005145f5100762f24000f1e649c163b1a908214f851f0429979740b3a9d4b0e37eeea58de1f80f30f4ea3a7c2,0x3b3d51500765f23e0113a64ac1126518389b0ce147058c51a166ec3a0cb11ac9c8a59c6aec0f13ce881ad22,0xbb104ea00762923d15db6a32c019b246900319b0b8136b742926ec3a0c98dddee9938de1fb4f530782bed62,0x3ee96e8990078f324c1cc35e454053dd84689bcfe51d453be8652560d283886f0fda7b16d9c51300f4df027e2,0x22b96f465003eef9250051361720b45dc4304de7f28e2351b914a375f489e03763ed3dca67d196a0ff05b1430f4df1a802,0x1184bd9d40019df3af0009ee3250065426500e3c20d945503bbb2c775bf6ca0e62886dc390acddb955b899af1cc660725476ddae502,0x17ea4343d185c890d61a27500027841c31894b5c0c397297b309b127f4c02c5081cc053efa320a6c2f5891e87f09671e7531a482,0xc572f40f2e735a2019a38bd01c5867b5030ce172f077ae1ed40b06e0b78196c2997a2af74b2e460ae5e5c2,0xa28e2ca1c9d494780132946902cea7325043b969e68a7323c7d1a837a959bb0bc8f5454a8fe4c2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r08_29 : G08 := gr 251 [0x2d00cdc010b44548062f793d022851150018a982a826d67880c539390068acb09c008a991a069126c80062dd63801f3e7c2b4322,0x684c1a28195118a600176a158018abe4e80329225184d8590fc8a6d8c00314dbba80127c4420d2f51d90204d8518c322,0x9f29180013c8b30013bc2280dd7d854c1633388003960c15705a2e29f28a72a85014fffa0ae230055d393823ec2782,0x6ecf492100140d1dc1b6aa653c1b1e34b082c5d71330726f12d219138e3541676409f22a56553f53d37e6d42,0x502eb400bb8f53200141c26a018a754d003328aa08063d9938089d0f28515789e019522d760fc59e1f40153e5000402,0x59e3859f01454a6e01902e15c4001d88bd803cd238901b354aec0144d8ccc02761297803bc44a406ec9525c2,0xc65cd500a2ab1710005dc6f400ef10618162928c18213a9b770031569500145154c801de2952837aed145058a38d462,0x2766e80013d1e1431f204e080b4ff97901b46baf40b62b3e3400debba183b6a0f4006ed492622,0xdff79aa000a19b08000ccede401de30c58027c3f7b05899e3200694ba4f401de325303cc6dd350589a054e2,0xc3ae80293a65f4321184cd80060ad8f000cd830e001a4c62002776ac982c4c7d8200003caa6038401408032cd2ad042a4a55d084ef42aa2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r08_30 : G08 := gr 261 [0xa4eaf7c014564ee0013454df001c9ddb800a4ec686009a3150c0d8ab7b781b3a2b6b82fdcead705e19fdbc2,0x32739cd600e053daa0322a131e02dab1610002d0ec2804eed59601d8ec31c0b64966440e50b2ab81b62a10006ee201f42,0x51a25d00b3a86d500a65a97c000cd8316013d1d65001da30c502d98e98c0231ccab6013ce03e4229b7aae04272315406ee021f62,0x55c2fc000046dd4058c68ba00b18ff740b132373e1bc35c1183772c01f86eeb2e400e4df38901c9be591c3937d3238726fbc480000bfc1a2,0x8a76ba7000538efc000e10dfc001e27bf80005b3740b14647460001f3dd03777ff20873afe24e0e761bc9c1c9d1791400027f16000055e21000153c1c2,0x451b9d3808a73da70b13ce74e16288f69c6ed378058dda60a0b1bb4d041637697982c6ec0540406ec1ae3e0dd85347c1bb0aa0f43cea571f079d59a3e0f3ab507a2,0x1bb3a08123767468246ece8a048dd9d2a091bb31bc123767028246ecb33048ded804091bdb0341237b6050246f6c15048ded3de091bdae141237b45982479e182048f3c31a091e78628123cf0ca82479df6f048f3c20a091e778cc123,0x64cdf170015a246e018e90c5cc290a82b9069ca4370053462ee41ba3b8dcc1b9868b8062beb8a00dbf055402]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r08_31 : G08 := gr 269 [0x3656d305a1b29990c7be02fa18f7b55f431efa6be863df797d0acfb9b4005ee80699f279ac118c8d928501be2000f03a8dab1e06a89803c8d512d4791aa2698f23544de1e5e823100285a07782e7f88158463,0x548cb8a00a92a71406de9ed50016941aa002d2fb54036f586a80640eee280c8271c51bdf8a0fa00a92a0fc759b3c3e85b42183c01904e07e2,0xa42fc00013d5f80002b6bf00005997e0163042fc02c5fd5f8058c36bf00b18997e298a2a4525315470a46ecb8e1386ff9de780dffb50f000012a0f442726f3c084e8a8780162f507a3,0x282a7e74060e4abc81da22d7903f1a62f2048797de4188cc8ce80a355f620005f8678006527cf00d7ae8b103b68d13c078f71a782,0x4cf74c0010e25d40459dcde80b366f80016c3bef002f647e2005ef61c400b73e3780ddc2dc981bb91495038ab874680023822f00094dc142,0x4ee5bf8009e017f0005b32ea02ec32dfc05d880bf80b4099751bb4e706e376a038dc6ec04b1abe4fd40077e020800e2,0x2b961dc41b3ce3cd04152bbc205ce667840dd675ee00516e3b0837660f3e07456067c1,0x16b5000a1b8f18058a0cc100bb08d8f017afd70e18fee9f08002d00bc06f1316610dd7e30961bafb09a8395ee75a0713f50890009d9c1e2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r08_32 : G08 := gr 277 [0x5355b1000ea6eea02c4c86500597a2c280b63a377016e552f21bc4cd1b03937875c0726f14b90000048722,0x14917e38015ae5b30c77faae202d8e9dd8002d04bb86ebe985f0dd88a8c01bc3609ac394b3d5d0726f08b70e27eb9142,0x8ea5f800a48fd902277fbaa01647d30618ee53dc005c768c480b8ec78a0c7f75f821bc3629b83937965a8027ba0890009d90202,0x3c60d88028c81c80c7837af802ca62e100027e4bb0005a0d790dd7d9cd21bc4c91b4395ee259872bdecb6004f74d142,0x9ba17500522736400d9c66cc012480db80b3a7b950165e932202f1c05e837897e3206ec446670004f10742,0x89d339000b22aec80591f1c68000b698c017afe30c002764e40375f4c3106ee614668acb094f42,0x3b4c1c5005084f6600b227edc05ebf7c700bb6358c000a18af61bafa619437730a3186ec46c6f0e269ed102,0x1e785fc018c23db80b3a819604765eb1e000e1264405eec0c800b8c0f7b002c530761,0x4ca576c0050676dc0c595ec780b50f78b0000d7af4001d8c634003de3c706f132a70004f75d102,0xbff67ad017a1a6f00456cade80f4e04e482116137a03d2296f011a3a4eb421e985e480140fb3b0771ac6762,0x66c4a7a2016caaaee013f3a6c0229d49c582c4fa1790716c5f5c02c7924d012b09d9d0269b2b380770c4e6e2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r08_33 : G08 := gr 288 [0xa330d581d1889ae0231e47860e89e4e101bc5dabd022624db804587a2d000519250800a3329c81a4e3aac05bada1542,0x5c5f9c08033ebdcd073bce70e0de2445e01ce294e202dc003cd05d9cb5561,0x11825b30022b47e602c8577cc058f70f980b8dc27301717b8e60349cafcc06956cd980d52863301aa1586601b3bcecc03694dd980835303300a889ce6020cb00cc02a1343980bc891a9a199a6cb603337916c056e370d80c39e21b03,0x87575e00084ddd81cc95bd782e7e0f76031877e7e000ba5da40bdb85b4868ed2edd07622867e2,0xab7cf70010f75f9815273a5cc1bbd3bbb03aa48b76055bb7f24000ba5da800c885b5004c4ee8b06cf45db22,0x2c5837560032c4e180e2981c801f158f9003997a75601a413e18163611d802fb57fb00491e5fb6058af8c040dc7f780839e5f2fc079d4fdf82,0x58b31c081c7a938d03bc05f1a0464b3e0415b4e7d10377953ad077b83f5a109063f2c051747a7039e622fe0775efdfc2,0x4a42fc009e5871401f7b8e3803a3e1b402c50835419125cf9c003e2ac48007f818a0dd7c20aa1bcd4a16439d502828727fe0b0000ec402c2,0x198cd40000d817f007deeb8c02a7387a031d944f300002418f0168bab0200038461c05db11c980078f1880dde1a8941bd84813c39d578820042cc4b000277f82e2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r08_34 : G08 := gr 297 [0xb43adb3216d16b6e833632edd866d76dbb0ca2cbb3618b3277a8316456f50651b0d9b0b48bdb2ef93e6309033c62e4644dc92c9789b8bf92e19e4432302dc0763a85a1e8c307f8b6e0483,0x480bf803daa1c500741636c00fca8720000b41cb0000bd18b000690b0c00279c6543761d82b06f39d85a004ec00662,0x29d73040022efddc0ea248c701bd77bc903854f79a0b69fa724001705b582430816e04ad7015a2,0x13cab738191501e7034e9b1ce026d2879c050430f380f09aae7020e1d3ce0467fb39c0d555aec62,0x5c784c101c4d7d85037c473180795006bc233a61d084625ed910a0d3a3b20627015bc05a5a2ac021dc255907672e9fa2,0xb2823c180b28db7b007b91f861a9f03f6c1d9361c1839fa137b0a11dc78602cef3aa405c535a0826318f410601365522,0xf80f77401f0d2ee802a6a5ce0b67d4b3c036e446ac00b4bed58016ac1ab01b764b560328e47740653e0ee80c8061ce0e056c0fa00f8691183e3bd23e85ca104760194f808c2,0x2d098ccf85c97b1970a2164b40199de3708334a68e100026f2d60b443629e00ff3b3540789286a85b81d07705ba5d9ac2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r08_35 : G08 := gr 305 [0x4a270000056c6002d22f6d185a320da30b9291b2e17202b65c349e2ef306946dde60d285dbcc1a535b79816e946c002dbead80001325eac1687a32bc2d05565785e45acb1088df22ac3,0x163fd30162ba78102c633726058cc0e4c0b1771c0816753b8202cf36f00059dd3e0837890f2c06f11b6527d0c7ed33161ffab2a2c4097650000ac211000a83c242,0xa6ba6004f1ef9c00a1b8f44014577e8858a2ff98016c3875a02ef01e9005de85d200b65cfad0dd86bcbc1bb24894c01404f46800055e25000a77c262,0x48475d404ded8d380261b17502a3edb58053aa468c0a6b58cf815eae1ac0dfec44861c961f10c04e22013001241c2d004e5805a2,0x2d6da8007627bb800f0b777c020880ee804272de50c9db0f720627906580b4018d58662f139a000f003481bd9bc9c80276788200594f105004efc0382,0x171f620013ccec400417fd880b1e8fb1016c4676202e57fec46f4a011b3e5cc621d7e1bec43a2,0x4fe6ef00000f0d4000021ba800004cf500000afea000006fd30162a9bbc01629c35002c546ea0058ab3d400b15bfa801627bf4cf92d1c8a06ec04d14be5ed9a5000277bcf00000eb8f9fd6c4d2801626de780162d5c7c3,0x957021a31acdf401d0b5be802ce677801bea8ef00b730ae04002aa598067defe8e0722ed6602]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r08_36 : G08 := gr 313 [0x6eede0329393d60009dcf880d196f7cc199a3bf081160dfbc02e3153880c7bef6c819468fa1c32b47f6e010004b4404c6406882,0x28b5000a7f5758013e00e9817aaa5e6044f92b560589c960c122647cb020c2e59a0c7f74b880016c26b401ffe65a003bd48b5005d870302,0x1e43cf08028d1dd20c765333808270568805c582d780ba091b00dd8770e61bafc517439fc648a803bc4cb90005a38622,0x1998d8802ecbdd502e7ec3720593d668411e03ec380b2025ae000b41b601bbac815c0278d28a804272cb8004f770682,0xee25778013c14eb8164f71840315a4316062bb661c05c51ad08005a05af0de6840e21bcd4d170027ba88a003b7a8b30084e416e2,0x61b100546c3a80109cbf9011ec56c581658d1850cc51334405b248e50323d9cce8004fb1ae0ddd600d01bce7096c39d57f8a003bd48b60084e79742,0x377bf802cba37f02f2d96e818f851eb00b526bba065657bac0ddce1c921bb1b9908394ed1248718bba420145c7c642,0x288b6200944470001300adf8026341be0c7ce03b600279ce9405eec4d286ebe18748b0bb89962,0x300a39c1686c86e8320666df8643af1b60c8759b6c1903586fc2d03b8cf80c7fadce2844c98fc5089b81f800b6563e80c93507d0b598a0a22]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r08_37 : G08 := gr 322 [0x58be8f9900044df6a004fb1ea000aeb7bf0014fefa8013b0e6fa1939d9e6c32768dcd859f68397013c95efb14e4f49e629de1346453c1da8c7c9f1c4eb14e8039e5f307670dbfaf6fe2200045fc083,0x3e91b50009d9f8c0013b8718007bcade8013b318200276cf02004edde04009dafc10dd7fc0811baffdd02f92de2945f27eb83b3e4e0b43c0004f1c802,0x12cdde00038c7b50004f478c009401fa0012addf400033dfc6002786726005077e4c00af2fc006ec202817c9a6c49a1bb1eba0400252f2080b35fe580166cbca42,0x628971c051393da00005a1b202c71978a18ef64700009d9cc1809ddad701baffc904376021a0c3772c6478002798420162974d42,0xa8d9bf8015649b10000bab660589c4770009d81c20013b3b85013bc7ae21bb961a403773134880b151a680162828d22,0xa0cebf8002945c700070839002c906770009d82ca009e34d7c0dd8830f81bc3372c80589983880b13345b0162630be2,0xc67e1760305472ee1966a7f040c3716bd8071e8d8a03854fb86158b5676000ca8db68167b716c009e3426c2,0x4e7bc003138fc6006c5efa400d971f48018d03e301631c7e202c680fc4000561c006ec896800de68de1a1bcd6cc340029f12280b18225e0163b84982]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r08_38 : G08 := gr 330 [0x268fbc0b1ac0f3c000a90f4c00c66bf2801928be50006b7fa6058aadfc80b23efe70163bdff20118107303767d7a000026972180b365e53016719ca82,0x2760da8000ee2bd20015307880027d8f0063b74bee0163ce7bc02c808f7c0005a0c9c53e314c7000ec5a1a001ef01380589803900b130e550163c849e2,0x169ee7802c52dde0031923c8001683784058a0af7802bf39b900001e3281bb250a14002d065900b130073016c398ae2,0x1b149f1e0328eae3c00cb1bc7804ec438f06013071e0c5af7e3c06b4456d0676882da0d195bdb42,0x278d9a80009de7c60009d87400b18acef01631d1df0c772836c004ec16ac009d9ed500005a1818be3965260013b73800027a86f8004ec4470163140942,0x1627ff10018a29e0002cb8ba0058b197c431d942df80d8979ab01b150b540001686083761d04206ec464820de199dc01bc33237e29ddce4f0004f08480163140962,0x2c523dc0058a93be0058bc75800169ae881626f9dd0c75993e002c6587c806e944f3000003d831bb0e99081bb11820c001682478004f5449016c4a8c22,0x157ae7863e161a9000528baa000ccd750009d9cd0809ddf59c0000c630a375f06214378992708002764900162630ba2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r08_39 : G08 := gr 338 [0xc7b3f352004f536c400b316eb80032b1d202c4d6bde02761d67400000cd0800006d841baf968f80013d53840016884880b13185c0162720c02,0x6dfdf1c00ca29e901639338b045104f16005a4cdd806dc13bb0102e23c701de58fa43a92aca4400c2a9508e296c69101ba88d422,0x1963ff44350247dd866502fc40ca2a7f8219940bf0808b461e88d3d68e9e1c06d6dc83ad2aeb903298a73f8e296c28f1db59fd1e2,0x14003f2002321bd40bfed3f3c005bc1ec006df65d8017918be4027bf6fa800aa0e9b06fa811510edc65ea2018fb6cd82,0x15d4cf76833308ef585aeeadba0cdaedbd61901f37b831f16ef705af44da30024299001949cf26c32a6d64d85aff8c4d0310661002,0xac479e005ffbfc83337bff5863df3ff00c819878005ef33f3c328d1fd600c7f33f2282ea3d3717ca7e9ec328d373f0016c328301925dd062,0x61df7a00079a0e9801124dd30ccb72bb6199a3276c06e326f401ef765d303e0bdba61,0x4765f706085d15e0c0102c5c48031d5589046346f0609e2e5e0c034643c4807a45189074fa8b940fc1107281264017f802cfc0ae00a48015c2,0x4e2efb402efdb6f605d68bdf02b748bb9817f87b7b022299f9816c2efe483a5fe74a003b2c6f400814d5e82]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r08_40 : G08 := gr 347 [0x4e2efb602c52b75a061f67e6c0bad17be8167cb7ad033735f8803adf3f04375f8d6086f6256c10e98add2a2,0x14f08ef000066dd501712a390059d5df5c0c4f14c38662301a20004ec2ee3a26c024037642a508002c14a20005070da2,0x49296d4009dd8f1800c5afd302c85afa005c49a75805cd19d90000021ad0004ecaf03769c93946ed393734537bfa7f00001ccdc2,0x3234c1d48000093e101734736600003c6b8000079d78002767791d11f25643769063846ec5f85086f1172a20000188d62,0x21c376402b955f00031151d900d6479ca02a34afce057eedf040eb269e5078ec0ed20f1dcfda82,0x168bc700de5678e08f61ee2830accfb9817a0478902de3c7120a2790e282feac0b9878ec0ed30e4977da02,0xc76e03760003c173c000048ee8000b45c50189e47bc0313ca77c06270cf88000031748a6ddf13717f24d1f80001e04081626308402c4c31042,0x2b2fe5004509b8c008029f500b1ed4e88163dc5d5016f5036e0009d85e87449975e0dda728e70005850de2,0x2c5ffc40054917480b8a5ee4064989bbe0173a676e0009e75ec74497c748e8ba74ea0005078e02,0x1b8da30e0322dfe1c00f077c3806569d8706154c30e0cbe2be1c063f9f6d867e20cdb0d239bdb62]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r08_41 : G08 := gr 357 [0x63e293eb00324e7de005bb4f700aa07bf580c7c67ef01997cfb8000b8da14002bb93e017b7828502f1eccf82,0xa8b9fbe00bff7f7c18c7e7e482f4e56c906ebe42ee0f1d85d9e1c9313b3c3804b977071af5eee0e7ff3ddc2,0x100adf00031783f4000b6c7aa00b2f0e38078dbfc7028f277e003945ffe806832ff546a88c7a807cc6c2ea0e7fffdd42,0x501cbf68001aeff30078687a8174c73e7815a04df682341f3f3034fa7fa837b96ac4800c9cf338ea226712018fb04ce2,0xdc7d200f0dff4c343347d480191b3a5018fc9f4a08b2a7fa40d3f11e98d3fa9ec98c511b6062,0x9ea2db400b59676808f6576242b17f4b9022ae7f89043bca71209d8c8e2428f935b9078ec2ed10e4989da22,0x709e2823da6b740427d471c058a475d80cebb6c5019fe77910313f0aee1bb3b8af800a0b0758018a82ec0ea18d57e2,0xb02ae70006453b2043ad930c083aaaf6c0b501bbd00b45a3c3022800bb019d70cf28380282780751236c5007b111ea2,0x17f1f400031b1d981679c57a000bf4f920675c7760080253ec8189f25c90ddcbe6401bb97e4a80003307906f4506920e9d54d842,0x9ec73bf000bd6366058d46dd8001686e1826745dd80d12f3f981baf88c783772fc948000662f1007624de62]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r08_42 : G08 := gr 367 [0xb9c5d5000ca277a02f334f240e3a38ec86c9ca3cb0362da39204558af343762189286fff3b260e0de89ea2,0x201ebd00047bdbae02dca970c147504c6828e9e3af01b1dd39a1c60d4c903775cc9686ebfb4f20e3548dda2,0x8b9ee8007827d402c7907180a8aaa6400f8915d806767c5b80e306a6461bfe853ac3767715e86eca04f10e35fcdde2,0x7827d300119438c05df4e6180cc456c40008cabc3051d3ff220a3a8d6b40d8ee2e686ffa14ec0059509de2,0x763be002c8deaee00d89df643248eedc01daa2fcd0dff2363e1bb10c49c37fccd94071d1b6c30de6891e62,0x3b3f5d60450a570208f00961405a024e48262aed88049e0375c00a794f240027c178003b6c8ed0053ac5242,0x8cc5d700122ab6e0b1304e84109e85c10169fa979000715b9a1baf81c283772fc9100038709a007b241ec2,0xae89d60016feb6e084e4f64c119cc7d80169fd97800421ab9a03c34c72c383d344d0751204c4007b24dee2,0x3ba07a4002df16c8113a33d2822909b8c02c8eaaf2076aabf0c375f1b8606ebe212b0e36105ee2,0x36b47a2002e2d6cc0b1308d20164cf578051d4bbb207245a70c375f028586fff3b2c0e36105ec2,0x1173df02ee3df5e0540077080b3d1ebd80a3da9b80ddcbe6421c0278b0000033277073aa24f48b14f113e2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r08_43 : G08 := gr 378 [0x162ef16e8015024ee002ae59e2013cc836802e24bf880c4e1ecb000003d8f0009db3121baf9943c6ed75c700000630e40009ea1ca2,0x18ece56ec015024ef80178fde000292838e02ed88f803310b1cd0000061870009dbb14375f1a43c6ed75e6f86ec9d0e40009ea1cc2,0x51173c0096f0da8013b11e90040b33ca02c80874000277ad20004f25881baf82a1b14f030b203773727286ef134e60000b70b22,0x390be8006278fd200c808fa40b9e41f800c10ebec02e904fe1150271b262a0b116480b143274016340ce82,0x140acf18028771e50062887d000bb0e790109deaf900bd84fe4016c63bac0013b06183772e288079dcdce80162608c42,0x1437ef000173d1e1002922b900858dbf7405db12f980b631dd7000003b161baf994447463ee7406f6124bc0162608c62,0x405c3e9005418bc20080b971805a88afa00b2c8dd60178edbae1baf844486ed4b18700054f45a016c3e8c82,0x334fbc00a431ee802fe33e4007f707da08bc40fbc12168bee80e38c7e40d40bc7da006430958028fe9870107c270e018f86cac2,0x2fe33e30cad18fd6195a61eec034125f486400afb90ca772fcc038e25f8c348ccbf3811bcafe9002de061e0332c9c3c3351cb498d912aec70d1d98d902]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r08_44 : G08 := gr 387 [0xd70fd800ea73ef80ba9cfbe00b83cfcc033b4875e068f6bebc009dd19080070ce940037bfe42fa82b3a700268bf67803b232c0008187d802,0xfd87f800079e3d6001c237ac0b2f33ee431eda7c0063c2e3800308f5f881bcbb7c2400d5e74a8741acee2008445da82,0xbef780046ebef02f167f96042768f140ad056e6c159473cd82f5fc39604382df141c621fd1838e8e1a30741acee3009a2fda02,0xbef7c0046ebef82b65b79a042786f121b6c9ae5c36caa3cb82bd6579a0438e1f13153ee2b3a2aa263673ea0ace9d009a2fda22,0x3a9cfbf058a4374805340bfa80ba9cfbe82cf083a40000bde3a1c464bc1c003e798e804d11ee2009a2fda42,0xbef700046ebee02c51fb9602c50a7121b6c9ae8c36caa3d182cc8f79602d0e1f1200017ed18003e7ba3004d11ee3009a2fda62,0xd891f08018ac1d10429433c6058c567cc10d7a9f280b18d18d0009d8b1914e4fa5403764ac748004ec4f80009d85d02,0x3b175ef004f113e2085284f902c5498f601674e5f30000bbb203a23e6440379a107c0004ee4e90000138cc2,0x24f45ee00503bbe8059d457d031fe18df0189d698f1d16df22202c64c39c6f0f907c0004ee4ea0000138ca2,0x1641c39e00a8427c4015786fa001428dd2043b907c20875c17cc05b12ec88dd7c054c0f408c1ce2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r08_45 : G08 := gr 397 [0x1a73b800522c7140fffa8d601768818d0435e5f2808620e60c0b3b52c801b12039500016b22c0050a03183b107883004ecf51700a26f2302,0xb405e400a81b3ba0145747201626f1d58213a61840402ae73a006f1b7600db090c6819df8dae0028e6a321c746145800de365dc59c6a8cd0e7f2418c2,0x297d77800ed78e300629d5e3042a0e34205dc946380c8958c801807f9ae02b4b5b881bc4d75483762c28c8753965180eab672342,0x1194bc40021e471c10b0f2c1823c0818400169e3b0076d406940d8c20c7004c865cc0dffd5aa21bd6e145c003b1c8d06f72f0bb0ec9a02102,0x1bc73c001a40f28044f75e90035733da084fab7c8058cc8f9864212bed000ec432a0002d0d300003485e06f5b850e000f79a242,0x63b0f5eb00713d3dc01046a7bc00a338f10213aebef016c57be800003fe58000006888005afd100decd86982,0x28a4070011d834ba01769898602ceb7b18097fa7f9c131288ca80076214a000ec723c0013ec2f40276788d804ec051c009d8323e2,0x5dcf88005a91d004365db0c0924016b818c901d281a013dd9000ec62ce0009de4800019d4968753f054b00a8c06902,0x1ede0e88227fdd81016f09bb0098aabe90127824d780eed41d90000022ca001d8e4940278d0a5804f1a347007b2a1842]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r08_46 : G08 := gr 406 [0x4f495f4007b783aa0ac87d670113fdcc1021cb59d9035e803961baf8157800a324a4804f1b92b00763e1882,0x7675f1003df23a8013b217cc0b9e3cce02287c98c048d353601bb0e957c00000c9106ee7454900a8e12582,0x6058be400720074400fc30e98062f73e50c97dcb3018eb3be000ca800d6834080fa4035dcfb941bb12558229c9cc66002d000c10ea7e063a2,0x6b5f7c0002910eb82c5ced9305908a32805a883620121382c7003bc59d9000f7ba4600b16d2f83a9a5aa50051469290077881862,0x366c3aa00656474c028141f182c637f93032250322086dab6b40b4354d8028e9c39504efa43b00003105980162605f87533c31c00a75b2502,0x2b8738002d48e9023baad850c865eb940c9e2be54193c52d28262b498d036c903b01baf8559400d89c930019500c50e9d54a902,0x58e67c800aa72e80005a91d404780fb100817aa76c19d9d6ca828a0a5a40d27fb3961bbc6959c013ddc9200055692a0e9d54a8e2,0xe130e900629d3e20593b3f2808a7326400c56a0c5021af5d9103acc87ce1a76dc7303789b2b307512031b009e3724e2,0xb71ef00110a3c0013b7b784109d77ca01638339505e705f560904d4674135060d081b6de1a500313e2a200bf7c5480005b88345b7d531300a8fc2102]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r08_47 : G08 := gr 415 [0x129f880a613fee007c28fe2080b91e6c0ff4d9f5036c3bfb902b406fce00bb49d800509338380a77a70900d8986c02,0x18277cc020017f9003b343f40450bbf26090f3069418da11d081b1a73a40062766bc00bf4c430034098af80567f30a009e706162,0x1df1ce001f1f37a000c5e738015abee80027ec1d0004fdfba000ad68740376df8e706fb6f9bd0dddef39c1c5cdf740389e60e80713cfdd00e2e743a02,0x4b7e8fb80a3c0dbe012ecd3d802c4766f83c7d06df0783469ec0f39fb37c1,0xb2a53bc0165c3b7802c6086d4058bfada80b186db501631336a000037e98000254d30dd9353bc1bb2e3b783760486d46ec07ada8dd816db51bb03336a1bafb7e98376154d30001b1c270000950103,0xa5f4fb0013ee5f1000090fe40009ef744014f02eb0013b0db20dff9cbe21bb0a1fc83772dee88715c05d60dff21b642,0x14965fb0002967d5000522fa400a857f5c013badea0013b79b30ddcecfaa1bb9c5f4838afafeb871355bd40dff2f3662,0x9e01df80000d53ec00018f774000006e28002d0dc60076e1bc400f63178c01d88cf006ec43ddd0dd7c1b8a1bbac3718393a86f107296c5e30e4de33c02,0x9ee91f90051393ec0050467bc00276ef0803d8c5e4004f7bb901bffc67bc37866ef087296c5e40e273bb902]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r08_48 : G08 := gr 424 [0x9e623f8003678ff2024932fdc051aa3fc0024f17e8009e5a7d2014699fa438868bf4073b0d3e90e7b0cfd22,0x516e2fc00a2f81f80145dcbf0028c287e00067d8de0572f55da011ed234e005f906f037c6d8de37f9a55da0ef69234e1c0f106f0047b48140004340290041560522,0x2c5e4acc8589d23990b1749f32162ee4e642c5f54cc858b915990b3ef2b32167608e642cfaa7cc859f693990b3f35332167d05665f2694accbe4b323997c9a09f32f93464e65f26a54ccbe4cf15997cc1b2b32f97b88e65f305a7ccbe60c93997cc1f5332f98285665c61b8a0f000211409002b828124,0x8ed57f700982bfee004f24f7c00036fef80a29dfb40059bbfbe0100c3f7c01c959da06ffa93df0dd89bfbe1e39f7ed038c5efef872c10fdf0e4a167682,0x13bb5bf00278bcfe02c608ddd063d497bb0c7abff76000148ed40000f1d400003f7a80000a46fcf935c6eea29cacbddc5396ffbb0dd86476a1baff8ea03760fbd406ec3237e00055e4163,0x2767fb0004ee1f60165ea39e02cbdff3c2c619acf000002f751bb30a39e37661ff3df26c9acf06ebe2f7500038fc6a2,0x537b3fc0000ee7d3014414fe0028289f00051143df802abcbd30dd99cfa61e37a9fc03c6413e0078e087bf0e2d397a62]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r08_49 : G08 := gr 431 [0x4e9ff218f4e16a431fbbdd4800067fb100020076314e5216a629dc3dd486ec47fb10dd9c07622,0x21c0fd8032251fb005da3bf6012f99fec00e2fffb4050499f687249ffed0f18e67da1,0x16cd57d80572c9fa80003fff3005432be80058be6dc3760fff98715f95f40e041f36e1,0x712bfb00ab59bf80097947ec00599bf94051861f700a2fa3b6007707fca1c091bf943c7761f7078eda3b60e4ec7fca2,0xa9ff9014f8aff200a81ff780003f9e3801696fdc000ab87b800ed04f7801665fe38715e7fde0dd8be78e1c09dbf703789e1ee0727213de0e3157f8e2,0x1b2ddf901229cbee00000c7d831eb06f580003c1cf00052b2ff14e5c37ac3760e0e786ee7597f00056706e2,0x4827f2004571fe4008e29fc80116b23600236cc6c1,0x0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def rs08 : List G08 := [r08_0,r08_1,r08_2,r08_3,r08_4,r08_5,r08_6,r08_7,r08_8,r08_9,r08_10,r08_11,r08_12,r08_13,r08_14,r08_15,r08_16,r08_17,r08_18,r08_19,r08_20,r08_21,r08_22,r08_23,r08_24,r08_25,r08_26,r08_27,r08_28,r08_29,r08_30,r08_31,r08_32,r08_33,r08_34,r08_35,r08_36,r08_37,r08_38,r08_39,r08_40,r08_41,r08_42,r08_43,r08_44,r08_45,r08_46,r08_47,r08_48,r08_49]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem rs08i : rs08.flatMap Group.ids = List.range 439 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
abbrev G09 := Group (codeRow st09 st10 9 269 9)
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r09_0 : G09 := gr 0 [0x45140000589b00c0176df08002f362100030ac4060857b782cdd7c6007954f418013762bcc1e2,0xa6a00006270422011ef1858023e650b003178e110429e7c181,0x1f26d7714c6d5472050fd9ca4a01fb3d394236abaf028016d5e0605d9064a00a801581017658f280218d1e0d376977c1c2,0x229bd521806437a2310fda71ca00430f8050390b000802db0a00a46b1bc42e1,0xb17d1c5e009e7084800aeb703802908e128a727a46114ef818c629e1dd18be4f8e22a8a7401c602,0x4a9c00ee01f08a1bc046dac377123c0032e13980009ff7aa21dbff81dc3b0f78ac06e1,0x5949f80006ebff05002c9b61301bb85c14089e6882416c94d0a02d940214044fba4121,0x22f1c2e00461085c00db1c0b4750758170ea12e02e1d69c385a1,0x2ca948d005970e1a00000de080000950103764d48d06ecb8e1a06ebede080dd8550101,0x167de50bc2cec1117859f54e2f0b3ed245e167e6a0bc2cfa0a17be60d942f7cbdc445ef982d38bdf3064917be60fa82f7cc14285e2,0x1187c08001c2485a05d0379186f4b6f0986fdbe20d0e7189c0c1,0x4212000027c24000a7181c375f210906ebf3e120ddcf8c0e1,0x376d4304c3c335e35082b5f89c2a366782515634301a48c66a0329564dc9c1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r09_1 : G09 := gr 13 [0xf9801c0007e316be4d64e047c9740c0237fc860286ff90f048dff252091bfe5dc141,0xb04d128002b222e000718c0e00107b8b87097190a0e133de140e2aebc261,0x31c0901631484829daff0a01bb25202837650c079474f84050058994061,0x1248007045216892061353130321bf321874e524110e35458061,0x931c100861ff92010d55b23021a57e480deaefc1c1bcbed82df440fb2b004ed3e17009e6642e2,0x96689c10c3f92382d12466d05a2ff4da08695391c39d59b0b873b0ea177d10504ae1,0xe13410191af79a03770af0a86f7f020c00931bc0c1,0x4b8e83a35fa860f800bf640e8d6cd103e1d361b0383a354407116096c0e22b37101d2d29ca03a1730df0fcb4f43e0e969ca7c1d2d6523839eea8fb072f5d78e1f7bb3c341cf7629a8395881b6072b095880e7bc2ff41c3,0x1bf96b82c37ab0605804de700b008e300165ec77b090be0967121187b722421860e01642f0e002c8c08c11224103dc0b480ea5816acea070915a4e7f1225105a2244a13764482,0x25bc00e08a4fb128375f080d8764764160e92c88201,0x520904800a45e170176f1c4704c4a04da1c018b02474965928074e50e140084e48201,0x1b3f21204001a49a0b94609b810ed2e26469a6d005007d280221]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r09_2 : G09 := gr 25 [0x5933a00108046e0f812cf049f487f9ee27c88775a4e38de4049e1,0xbb4420a24eab14064a33b993d5e13af08b2a97ee70548f0909e1,0x3fd2b9c2601ae0607c08aa4021415a3183982b6f407303fec20a221d04c0f81168a842c6ab4301f0f8f8010b189ac01ce314a6839bf36ec0510f948a10a2,0x31800240b3b149bc3cf127280750d521c00a06e02c1,0x235a8c61ec6fe77c3d8de68d87a1,0xfeffe5099fd9023133fbf0c4267f7f9ec4cff01b9099fddefa133fd3a94267f8b68c4cff4af1099fe9bfb133fd41e4267f9f1e84c4dcfe50989b30231313730c42626e79ec4c4dd1b90989b7efa131387a942626f368c4c4e1af10989c3bfb1313881e42627071e84c3,0x750fd80907de398e0935f0503d4d39f01622cf18011532ac00fa1,0xa2d981461396003c22397415845c9047c52a36588a1,0x4e6250427d4cfe0850789fc6ed711058e2685a1b1c4d384361,0xff50150981019802c82c8c40a205967a144089714210102d482cc5fb1501f8c24aa0b23b20102887653e8510ec2850848c2f3c0b22,0x48d4277f8a4804c0859cc21410b41e4282169a485042d6c10a04f8980edfd8e6a0f163e3d4271d666610a3acd0f214759ad2428eb3760857e2ab20762]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r09_3 : G09 := gr 36 [0xff169409816daa0510365360a006cb3e1400b720c2881173e84245ec7b01a0fb60814518f07c28231e4a05007dc330a20f975a1082,0x4e627046230d200b3a76a741675a14e82314c2900050184461,0x8de816809bd5028004c1e05a07ff641480a68281e0deb3c20d1c22c801a1,0x2cdf40f8059b1e1f00b37803e01673c87c00014889c00108a138dda0d03e1bb3e787c3768200f86ed1721f06ec322270ddbe284e2,0x2f8ac1080a48481f808f690280192280843792ec108737cc81f877b490281bdf480841,0x2cb9c8e8000291128dd97723a0dd86444a1,0x1117640c175b5c0a9ea47b80101eaf4c0634e62e0ac1,0x4b5084c005fb00985d70dc2a0b9c458540babb704c171016099a734dc5734d4c58ae1,0x229da8a01142714b0214f3e8004511dd2c376ce78387136f10e0e26ede1c1c264bc2a1,0x453c4a084e709f80b24672c021514e7e1bb94e4181,0x36560405a1b282f02f74001032364a0a46f8800000ea36ac001aa2600603544b50c06a89a6180d51378307a08c40042,0x268e2702d8704c808803da3011035546016e0de640e2af04461,0x5a1d6c2f0cf16786313724b1ca26e2fe390679c4c310b701d8541,0x4780810e08a35724410e0004714780aa2000765d8561]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r09_4 : G09 := gr 50 [0x1ba8b80165cb17022a27a810431d8d026f65aa9406ec1f9079beaa36501c0917c1e1,0x318005c086d4b21810ecae4a9a5eb6a180e7a2f0441,0x427681040877bc24c13b4384a469a3dc20009fba0581,0x2cd0490000027f168dd9d12400dd85fc5a1,0x0,0x2e0dd7c005c1,0x2ca71826392ca302873c21e038c7496461163f238c0168bd904c885812051153844061,0x4ce42d0305348d205b7f519a2a18c01207533f82c0e52d68561,0x49d70b40b83b6338dda96e228a72790421,0x52508b8114f1941822b1ee8f02c75d8d41,0x232d91700465d42e00d46bc5c01a8ea0b81,0x2c60801c058bfa0380b186c0701631300e531454894a62a8e12884e4de00109d150001,0x1401a3401674c02402cede848059e830900b3f821201630b410f92e328a06ec08d12bfad91a2902c56b4002,0xc4ef44a018a1c49203143692406278d250dda734580b180c8021,0x197c0f8013b4824002769247004ed648e009daf9206ec010408dd804e817ca0154781,0x1177a3400168ac7c00ee6c9b401f08f3680390de460dd838d02f972b894837b2974080c2e6e0e0185bbc162,0x1b1290980289c990c6ebff43f0dd80807f01626481e1,0x11416340016d5c8002bd8c9a06f4cb94000c2da20d01860e4181]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r09_5 : G09 := gr 68 [0x28e2dc0854a26283ca9cf1b078eec92e031e39b44060adabb89189cf5708315ab72108d2cec4662,0x92ac68006b3891837bf3b4000b362215000e3c4261,0x4a72000db0626f031382cdc0627169b806d8873786eeb86580b1ce8c081,0x5197c9603bae79bc06ca762500189cc47016c380121,0x19d70c6e01b3ff89200627c1206f0cd84b06f0d147f016c3e0141,0x1d39509a0314eb1303786684b06f0cc27e0475e00a01,0xb1b74090029d646e0028140931502e493437ae464186f35a4820004ec8121,0x18c3846f00281a09437869fa0c6ef99241453bb9cc50004ef0141,0x9318e86ef9b55c8ddf982b9016bb04261,0xb5e9587e16bd130d82e17a62906fdf4cb810e8bc1701,0x5dc189600a3201b40589800e00b3a6e1b0163c80281,0x58b2484a2a07ac3a06f342cb90009d84281,0x9898851b0ef7152361b6e2a46c457c548d8a898a8fc52130ddf31aa656958d470427e29098522,0x8c841542d70481b05a2c903c0192dc0aa1,0x25e63a01d8a953603b2d8a6c6ebfa3600dd84b6c00009504161,0x4dc47400a8859edf398051c002b3627b00098c4181,0x22364200046448000574c954333789298dda1f2b800095041a1,0x4f7a0ee009f601e001de204dc53e334a9000ec40361]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r09_6 : G09 := gr 86 [0x9ee81d4013e483d06f39d8ae7fad7d8301,0x1de214e0ddf7c6ce0de1b71821,0x9669080cec9151819decea301b58bd14530f71b4ca62f9f5c14c4eeed3000969c1c1,0x121b03e0076dd13a00c4f823229b9045606ee7d0bd0ddedb97c1,0x38d6002e06f0d24b00004ec0441,0x58b300b8013de844453721aa81bbe505821,0x3c62127c014fa04586f0d2ec20de301d0c1,0xf621278013de8448ddd0fec20de1b7d0e1,0x1399080140a34c002848298005018514f92e30abc6ef937678ddf3b2cf000a7c42a1,0x143823b019d7249c01b2881101,0x9445e27c0cebc84f0189ed08d0ddd619a81,0x27ba8790335f50e80363b72486ee8366986ee560d50313800a01,0xc64a1e800b1c63080e04fc951bb5ec1741,0x9dfa1d400b23e310189e1c860dd88c1741,0x6cff18800f7b0308dda380ae0162630441,0xc4e7e4186f3420d90de19c9761,0xc5676478de1f20d90de19c9781,0x1ce010000e106318dda920b00c761d0421]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r09_7 : G09 := gr 104 [0x2c70045c00a75ba3400a052328ddcb50861bb9d010e1,0x6274a22c06c50a4480c61e0651bb5029a81,0x146425c03188bd24193b67104a61f48600ddcf7cd500050b81e1,0x313e6526009e0d23800c618330dd9190d61bc3d39b01,0x12960400313dbd2803632b2446ecbb06b86f390cd80c7ab68481,0x318a85040627a921c06286a3486ec2b4d70ddd421ac1,0x124823e01b1759200059101906ed3945e8dda774be8a70f39941,0x38a5592e00156c4630028d48ce1,0x63248350dd7ff8bb1bb4ee9781,0x519092e067f9c290331bde2d14c4018ce1bb96a9b41,0x1e0f652872a7a0978aeb020b600fa5028e2a0ada5086f342ccf000f780381,0x7b4b14c06880e284077718524537dd0bf0de3019b41,0x49fe0c000969317c012e582f06f3514d01bc3e71a01,0x3d8ab8c190b9e2586c18b5eb1443c793642062cc6c2a1080ca1081,0xccbc790019c48f200d1091540bd0083c817a4407901b9880aa1,0x6345b0510be09707818e2dc0ee34c309190d18d9057941d11c641,0x12c00001d2580000864b00001bc96058ede8e80632a913bfad89aad00001bc001,0x11315d487406497142c6b14b25401dea1c961f71c492e2a6d812cc5fee02300f67a050a1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r09_8 : G09 := gr 122 [0x11b0a3c0b35df4a958c4468f1ea28652a1,0x18fca49762acd412ec6a8b165d0ca3484c03528d198229f5e93045f127660285a1ccba1,0x16983b084e404ce1a4d395501,0xf9362d8e000006f2c14c508075298a2bcea1,0xc7be04be1928edad0a0baa1558df0f62751d46c84ea1,0xd1ca8472197c98b28a19319588e18652611d963c4c21,0x162f798fc05b1f75280b69e2a500098c500375fc4b446ec2716886ee302b818ef1ed5e1,0x63b55039002cc40f200016b1700014a040884e5e0d30f3a399801,0x167530ee02cead1e00013e03fc5e8952b40dff7bd801,0x59971ec0013b63f45377a0601bb038cea1,0x429a564bc69e2b05b01677f13002cf16258a61eb068c5e8e045f0dd8399a61,0xc7a9b8ba0063f329800142e4b8d26ed2bf0f3a2319c1,0x35d8e437dd23f4671fb0e78d4b6d3e33816ee87a7011de0dc8a1,0xd195dc9a50585f8c4a1b737180e027e6111d68a94221,0x58a7ca0c0bb2a2430002c40671bfeb38d41,0x6f37e84b018a391240027621283226b720874e5ca640dff408061,0x2c54bd1a02c5c12200315fd330de4474651c9bd8cd21,0x1c38390c6ec55b4c8e0327a9926a425c8a1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r09_9 : G09 := gr 140 [0x44ded461d0d2986c721945919cc3814a3510651646310f67825441,0x3e5c66e37001684caa1980af94c37ec6f450011ade23004bbdc0c1,0x9dde47019c3750a014c39a141950a123c6ad59c0692bd8c40c1,0x2a370ec0054751e00021c03081629907b0f3ae61aa1,0x3570318dd7d08970f3af690e1,0x8a77f107a001ab91886ebe4c3b079d798860f3a339a81,0x2cbd524c06352b46012753c471bc41a8ce1,0x34656b268d4549e541a84d8d621,0x1c9d689a87302572d0738f7ec30e63f1cd41,0xc9d7d48c1ac50091873c73f398e8606e591cfae5d941,0x6996e087835ea030306bd5300d0d7b6001a1afc6001826392d0304c9af00d09941c81a1323f501910b3490fbd40e4232755f860642,0x8a8a4a8006f21955c8dcac2ab92032d95704f17c87603a849394777790a08f1653d401,0x1af48c88c353c38060d80a7c0c09931c0461063a003052a44606294599c234d6df58461,0x5ada9915020f230ddf9ac262b408434c572184a61141,0x17b6249002febd1986f619b368dd87d8941c9df5cc81,0x194eeb974329303558ddab26d11ea1665a21,0x2f3fc36813bfd16d0691cd25a1b55d20bc131ecd178ac5f586d113e5205a3258221b41,0x46b50005b02b2e850801838ca124e1fd02dc7754d484944d881081]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r09_10 : G09 := gr 158 [0x51b26980455c056e245bcdade35c11b58c561126c51db5265301,0x1bc6e1474a39b3e5b22f0add1c1,0xda78c082021c8f90c36adb620834c19c43173dc1c661,0x1c05561dc380fee660001c8cd61bb5380c41,0x10a05e4f405917032c05992a6c0e8c0bc630dd84b9ae1,0x89d08920109fa99401761b2790b2a747c1e768c09e1,0x187bc0b00455c119409b10135003345843256051ce01,0x2189cc9401764399c3a37f5278bee1867d213c9289e1,0x250db89200ef419987d83800819c3712118ffc3a89c1,0x193bea2c01e69b2508c6e667c92d98689c1,0x2c62824c0428a00d255fb300243810d927978afae1002ecd489e1,0xd8af89801b1539a8a629610506a4a4a4e218cb3cfa1,0x6ebe00dc530f1085070a11f0189b0a40702dfd2e4fa1,0xd21410101fe4640716c648e1,0x84e5e8de3769210586f436a0198eaf0c7c94720ac8a1,0x11269012021af8f3494c3c40172aee9bc581,0x627929200f1a5d240142089300427a5260e7aa8e211ce081c081,0x1a4f1713434a1163a0693d7c740d29ad89a53178b854d32bb6148ca3eec562f41ae02a1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r09_11 : G09 := gr 176 [0xb4184b0deebe0b800001926c03c5044606f453049004ee18201,0x2ad28918317cb629062fa5c5100e75808c1758ef1482eb2b628836da6c46064a5188d03fb5f87c68f2362b0cd5c8c5684c77843e2,0x52441dc00eda83d079d100da0f3a3f1821,0x58ddc2080bebda45c587fc45a0e4de65161,0x8a776b0a8053ada1d00b4e12378169cc8928d334280a1,0x17e892c00348e308113a9090004efc0221,0x8a74a087a013bb61e80bb9384380cc4cc890ea18e9101,0x76d91dc006f96310164de49e00c4f411c1,0x1161bd40f4094e7a4886ff9209c004f028581,0x76bfd2506f5bb25206f5b88890027668561,0xa0c88c608f5b0a7c0bb0be4e016eb70930e27ea0ca1,0x594c27c03b178378df7df48b0df3758981,0x58db83d8de1aa8791bbe651961,0x2ed9b8fe05f5ec2547134a947873ab28941c25a31b61,0x2fb5c11806ce591b4a628d04b14c4558d60e27580d21,0x16788090038e8c4da0676b1244a6bb025e94c51a281298a131b01,0x2d885110032821238a6259a6a8750c88db0e280c0d41,0xb44cf0d01a7e5b918a6bb125114c52c2850debb31201]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r09_12 : G09 := gr 194 [0x4763a53a05ded12380807f62386ebe14c70df05f9b81,0x84e5ba6c11d7ba4e45ace58c40e89328d21,0x5cd06240dff354a30e13131221,0xfa6f5d0e00b1e8e4486ff914c80e17e712a1,0x1636f87e00c9cf11e00ef281306f0db7370ddf3148d0de6b59261,0xdbdc2b70f989dd6f180f279522bb9c750c54fcaea98b15d3ce81,0x45634629a0d4ecdcba19edcd8e4333bc35646d9b069a1acdf2d621,0x23c56d14d0704e9ed01bdcc65a01,0x62dd6a300a83e53603bc8c85c4e39b30b9901562a322cd745361,0x195238ad06b2aab5a44efed6a78c52d4c7a1,0x1a53f29001e8304f61fcf6d9ec1d12854e88a4de690231c53d3a1,0x2d394b041328315e003e5028b0fb7c84f40b8aec9e8ac9641609877892bc21703a5161,0x62822a5100c944d08013c00afa39f3ff28c977072843e7cfed7c1,0x7ddbf054e01314597810a3a9610242e02c20e49205861,0x3049dc0217053b94ed832be2a24e957c1,0x3049e00217053c1bd9726be37d549d7c1,0x1e5260ad229b6e3598e782dea98aee55d661,0x3049d80217053b1bd9636bd37fca9d7a1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r09_13 : G09 := gr 212 [0x10e24c202ad31980023061308e7aa3eac1cf538d941,0xb3f31d5a0014a0b54001f032c000694ed51c02abc461,0x7a8bd08171ab68ec70a84111c67df4e32838b384881,0x1312a796815941720cc080ae35149c55c8a1,0x1738ea94c2e625f3405e1f6a530bc20ccd00a7e6594c15017e340350e445306a4d48d06ca8fa868d32bff0f05e46064406a67e8882,0x1797fda8071a34b5035eb816186a876241253945c8a1,0x2c7a6a0c16647b419b15a7a312ad1fc4621,0x2c90ea0816782b414b88d6a2a8bc2324541,0xd1d95ce85010a69c8a1a0b7181501a52162b6a97c2c1,0x802ba382514ed47475e39e2392bc2b4461,0x1d9ea2018b31b4414cd7e670313dcdce01,0x52916a1c033bb3635183f2d80b625c770f44179041,0x52c96c00038433442c1394b80b6250780f44341061,0x8bde8c5540053ac32c3838f9660162692a60f3a381841,0x79756e5f056cd3d400571ff9662b05ad451c5268ea18b5a225141,0x10fe9700b20a52e1947dfa003227a9401bd975ea237fcc45441,0x18ed0c2ac0150605b80146d0760e01000f01,0x166de80d848112c5a8000330be1bb49c19a1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r09_14 : G09 := gr 230 [0x18f9000e448112c5b000033cbd2af3cc19a1,0xb130d5294cd870981d1bd05981,0x1bb3401ec059eb15d14c3a78b61bbe650f41,0x191c0717805b0e53d14c3a84b50dd7cc1781,0x1121bb3a9caba6da5b8dda3f0cc0dd7cc1761,0xdd9a10ea084f022ec0b1b8c3f8163b0cd42996269221,0x1e0f12e14cb134902a026a5181,0x84f0cae4113bac6080b3e54dc1bfeaf9ba1,0x89e053080a8078628156604c48ae4121861,0x1bcdf89e40bb2915c81674c29502cf421ba1,0x50f58c205f5ea2240beda06e0e5062cdd1bff318ce1,0xde44a0c605dc543500c14e86e9bc34a4ba2a4c8c1b61,0x1ea83343793f83100cc8dcdc2a02a711c1,0x858e4b1811ed44641baf8b4c929a04e1b61,0x1bd7d21e00bb26463016eb48880c8e7b9861,0x27a6815411ed416381516a8b32a51601b81,0x1629118810b0584f14d9d709d1c34be8c81,0x16c6c1840bb0a54d8151678b21c0d5e8cc1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r09_15 : G09 := gr 248 [0x715e34a60e004d930240859294059f466c9baf968d28a7ca10bc1,0x10ab81264cde54358a61d009904520b8f81,0x113a72240228aa2504f0ef8990456fd8fa1,0xb26c87f038ee990c040f3e2200809ea2512d77082c0727a70f81,0xb6d64de011ee72541bcbe84894c484c0f01f1228e01,0x431e9120a61fee0e0e3a90e2b8ff701ce21,0x13bd821c0901522383789c09029aea0c441,0x6d850af8129da85f0676e80b3060e7457c0e936c2f815ccb959902ba202122f9900421,0x1c510606cf121f808bbfc4680641744906ff930fa1,0x58998940878700dc0e2c4423cb158860781912807081fb6786a1,0x2d3e110205b1b921407b228240364bc2730851100db157cc78362d69f4071523f48242402ac02e2,0x1152c2ba6a3144ff5547774b29a367dd9d341,0x8a7e630a80021d81e400438037073afa2a30f3a45ca01,0x148807500366c0ec0070981e0002e6825806270c9d007b1802c1,0x5b260a7c05c5f937076260ea40e50099241,0xaeec3a840ab4135494d7af2cf2a259bd9e1,0xe268c9c0171e413c00708c1bca61e0a5d8753960c60e7a8d9241,0x1ae94ce609d14ba8007f22356453c0b2b88a7c4dd701]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r09_16 : G09 := gr 266 [0x335401b40db3604e9bafad0d3298c2c5ae1,0x1e181ec118bc04f07533f0de0e28a21ba1,0x64e6326ca628406c94c4750d70e54345ba1,0x454acbc9a0e26a496a1c4fdd2d805db1552879d100cf0f43f85721,0xf9bf4d1b005db155300b6d02790dd87495c1,0x114db6c2ac0003005a80b1902b61bb95c96e1,0x178e4528704850b538c1a2da21,0x140a4530014100b71bb9585a41,0x8aee3b13501c03f9b00013c8581575de6d21bb5209961,0x328b3808547953037d682d0076e1a54829ee40a98e96af96715c6cd2d012b1a45481,0xcc032c002d00469512ba0a41c4d00d3e1,0x9e133300a758d5080076389e8d32fd0401,0xdd8c20ea058b002f00b16483f15126389f1c25a31901,0xa170ec05898e2b80802524e0ddf7ccc81bb99a11a1,0x140a0a5c01df882e0176138b00e50021261,0xbf70f205ce822a00762366394c8908c10de30611e1,0x1c6c1a2d43838c83b80e2cb0c71c7e3e93c1,0x84fb52c0e08f98520e26dbac61c260051e1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r09_17 : G09 := gr 284 [0x4007b158058b27204e140c851951261ac70e50025281,0x14eb06a002c66590a02ed89275f28f5d29c59e2208a8b0bb75661,0x277c82d0113fd05d0e12d0ac629fd64d8e1,0xac5b62a4162624570e26800de1bffa81b61,0x114f1b02c405b6804994feb60de29fd675901,0x675d8318a658286d14c6282d50ddd665b61,0x1bc63032c05b6804a229b648ce375f46d801,0xa26196058a102e41215a85d9befd90d98abdb45881,0x114e5802c4389b50658213b70b92988b29841,0x8c47831ce154966f459e1cab20e27419b81,0x1cf503330014d482a81b5bbcb329c25a9921,0x1da22dc0fff345482311849c043ae398c1,0xa76516c0b131a2b813d7624d827b4ccc829874c1b01,0x2940397c0016f83102511ccc9298c2d9ac1,0x336619a000b7c18c0654004602652189d1c265e9921,0x144c3301050d8591bc3348d0298960d741,0xfbb8a600144de319bc3348cf0e0de8d921,0x1c0c8033411e038609c1250cda37fd3b5781]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r09_18 : G09 := gr 302 [0x19ff51104c81ae24c913a62471213c978e01,0x277a2f805d9fc6b0590b5c3c2542a10e21,0x7d2850a1a4e8c1640163503246d46300691a3404ac1,0x28e22f0003c7c3f803ef08893b14f70561,0xb18a3a48abe328049f27e9e161fd80b0f81,0xed1935001eb402c002c880652f117b1321,0xa3690e013b2630401e3c44314c8e782b3823e08581,0x13b7a218163141469bb0ee21429fd8b8221,0xb1fd9ba010ab81a40221a63522af6de1b45377c0441,0x1a7540d7008a2a0d20b18a3a522a552405c5382ec133d411e4581,0x1e0921c16314749c54a9280c8a6fa9c261,0x71afd1160d989c3101143d83395bc8e47c2f3fdc0fa1,0x1a9ca0d801cc8e0cc0b1d8e24629b694064537d420b30cc6e8561,0x8f889b803e32b19007bed23382c763890331b1a8e21,0x21c000cc10a659a7cdd7c1b0d9fef42299415e6e1321,0x18a7d0d7004fce0d40b3a60a3cddcaf00a0e156ac101230248f81,0x18ee743140d9e7a6a8103d70db00a0c80ca1,0xbb164358b61c0d10453aa582396f7504ae1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r09_19 : G09 := gr 320 [0xe763025816ca8a33822c6806637785c82e1,0x163c8a48022a586e94c478c0a1c12a48fa1,0xb1305260e2aba23416c9806dc616b8445124fbc0e01,0x290450203189735c331230651fef422173e4fdb0561,0x169e087e02d3d21aa03807c1901ed6b1460f41af01131da6c42c1,0xc77d0d80169c40ca0f6182254b139f2081fd6a341613ff818fa1,0x6d83fa520c76c8100058b00af8a7068c399c16df2a237defb17a1,0xde1e60f6058a13b080678c1649baf810ae8ae45d1641,0x3624dd9200fa53a5514db0a581bc3528bc29ea671901,0x8587bb000200296494c8908ba0e0f521221,0x78a3b0600450ae1b2058b27258dff4e8521c00bc4a31c25a31bc1,0x7099e098058a4199e089dde3680cb38a6f229b610d03824a39bc1,0x45373205d0e058014a2407fb34405a300690ddf7f4a62af3811a41,0x2304b2bc04568f578590aeeaf0b1ee1d5e171b84abc2e2f7157869395eaf0d2ad995e1aa50c2bc3542b057836779caf06d29b95e106a602bc151139578419600af05426855e6ca8ec868d954910d1a31d701a35c1220343,0x33b9c57806d8afaf015e0c759184e5322230fd37c441,0x16d61b2b4333bce6286688acc51947dd8ae1,0x1dd5b48002caf5b1cb2622d22b659a56c1,0xe4e0116e06c5ebab8028aa04f94e1282d00de30018c1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r09_20 : G09 := gr 338 [0xe538316c0894932a00dc48f581bb08e2ce2992809761,0x5b08b9000c001060017342086eeb000b9f2570c1c30733ec361,0xa159740115bc2201bb86c4e1f62f68221368661321,0x1638cc00000d80fe0dff2226ca66c3d0d964e052243d388b4421,0x499cae00093694000098e2b8001308d00013780a1002389b4202d79028a05a186d145359c0854a67d1b0ac0ab8421f7a6b224342,0xbb0fb2ec1762203f02d9ab08b0084e5d321,0x4275e2780dd7cc6482dbc708e8de87a4e21,0x4f51800e31d22e81d01fc61039d8308920770fc561,0x195608500b6d05440114542323a8eff06c962dbc153e5422c421,0x2cee01020de2132f5188f4e0e1c12592221c3537c581,0x6ecd0a4073afd1b20bb158258175a702d2356c2c1c8e3d738d61,0xa06e34c062dc04b06573345900de3014412750028e3a8f7c071c25fa01c94281782a1,0x3da4cd204f1a19a004142428ce270775f9bc38acd30de3001bc1,0x6f12a8d10e75491a40b147733813d7de6794d6422bf2988139b21,0xbb8334400cb704c0051394a503228014406d70528229b8ea5c454908eaf2a56ca99e1,0x10a6796a8245566d5041b58d881,0xa5b3ea8036792dae06853db5d0bb1bf0c1bba1f21b379af0c361,0x27956afc322a035f869d362bf04da50d7e0a0861afc1e13555f841c3a6bf08cff657e1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r09_21 : G09 := gr 356 [0x1761b57203db83ae4101c33628e78e663135ea81ce41,0x16803211753d0681bfe9caae0e52ea58e1,0x5be19800ec492d413400a5814f3162bd37e046d581,0x15563440013b066a302bc0cf45e307d601,0x765d58200bbbf37410a5216d94c4b42141c4df1c2c1,0x14313081631b86d02144a2d44436d30401,0x1629eb1811dd506b0225ab0c31c65ba1321,0x9e13000d91ed5d8032a00dc2cc50e4581,0x3413a1ac03aaacb281764c55e838022ac74dfc890441,0xf8f43500c55086c0380228c8454b248361,0xed82834c1761916c02c8082dc299bb002e1,0xb90d4ce00b2f81bc0c092734c17914e6c8379890da2aff180381,0xe30bb9c05151b7300a2dc24302a8904821,0xaa277740168762650301d7cca1,0x28ab6b9822ae857004af516e609a9fd9cc1,0xe386b9c32dc51708560db4e6077e0d9ce1,0xc77869e20003cd37c0015964082275f8960427350fe1,0x2cbd437c0597bf6f86f86e44000038fc5a1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r09_22 : G09 := gr 374 [0x1928ac39c05c4a37180b2fe4d400041d9ac1,0x9e303dc004f267280b3480d8018a368d21,0x1ac23b4013b557a81712fce20027b98c81,0x2f4603bc009dd47a00020f4d700286dccc1,0x4fb7bc80b760472016ee04e50029638ce1,0x6ca477d0020068e3018ca18d41,0x296bfb9c101f912d021673e880455065101,0x93d2ed0c57c8616006eb3bb4000ec142802a702850406404b21,0x2c608d77063d2b6f10c7ac1de21bb6778f837fc812586ffd324b0000a440e1,0x31d78a8080027acdf00000305c1,0x230b9bac0162637a8044fcb04008abc60800b728bd400126b5c001858246042b845141,0xa3253b400c4f97a8002d00e2002c4e08e1,0x313bef60058a09e6005e5d3880001e6698013e60c0002c4f0901,0x67f9bce80089d21f4000b673900b18b27c00c75a84c04536f1241,0x169339de000b6a38c109c8a82823b2048d042c511161,0xf7bb7c000d587780032bce50427329121,0x113e33fc019dba790214fc0f804539212a1,0x18ed0f3f00143be798169c8ef30000139041]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r09_23 : G09 := gr 392 [0xb404df0016ff9da00ec5841005cd2471000006cb90053fc1181,0xb37905dc19dcb8ba008626e7d00ae28ce600006c17c1,0xc86f45e200f1f8be807c5607b80350bce700006c17a1,0x404703dc0143c07a01674f4f904762290c1,0xb448cbfc10ff2e7c80b3e8cd90167ac9741,0xc4e3bc810ff217a0168064e40162cc1781,0xe2cb3bdc16cfb87b0168618e50162cd9761,0x18eb764240140a27b01674c2f60000009061,0xec5f414080ace7f821d694f90313bf91e1,0x21ccb7c1c55777f83960c2f602d5a81c61,0x133db538403c9816186ce2a2c30dade99861,0x13ec676803192504003b6a1ec0068103cc0162903682c7390a3058981d361,0x5dd9be00c597bdc00d0207a02daec0a4058e6dd381,0x5cd0df003de01e4086c433e00b6d007c80005d0ae0000079601,0x18eca1404074f4484803e9490501b3a3df41,0x2ba99e85066611cfd0b71d99dc19b5db3f40090a74205c3a8c510472c61081,0x4ea667585b1e1cec009aebe0c00e7e0c182e7e317602021fd060c3ba41d4082febc1804df265780b048e68042551ca62,0xc596921618b18342c3169f685862de0d0b0ae15ba14f93e9309a250b4e0ec4a119c1d89440783b128bc3075e869260c85a1f4c2f7f8b6e04c2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r09_24 : G09 := gr 410 [0x1903e4bf407f65b7e86a72c6fb0d50ecdd01,0x3169eb85868d287090cd8ecdf819a1ddbc40001a3510678c467305b6e25441,0x331bf5780695ec2f00145d0d7e1,0x1708bbc08a8457a010c416f40037d6dde1708c0c080516e35402d89269f0609c253e1,0x8cc3d0c0119b4a1803504443006a2a08600798444001a4700801,0x1686c83b800b6562c00c9350580b598a0781,0x2a46428505d45d83b0b837d95a186ee30ec30d28a5681209a4ad0192280761,0x1b2165de0427d43cc07a5877c8013b62ce05d84c13c1,0xcccd5de00b18babd01c59bb7a00b57e287031767d0e1,0x2ba99e840666c5d010b5dd59dc19b8ab4040096474005c3a8c5204742e1001,0xcea1da00e30741810f6b0800002d62cf007bcd93a1,0x228c3bc07a5998002e002ef800000c5a01,0x58ad7aeb01627e1da02c50abb4058a3b7680b14ceed0ddaaa4841bb6438e9f2f6cd1b80017522700001bc102,0x572f55080df1b60681c0f100d0047b481400043402500415604a1,0x4f053f832110c84863d41cfc0c7ae99fa00000c3b62b05342a0013c204b0004ed8241,0xb79f7780dbfa2ef8d03cfd541,0x2c4ddfe05d9aa3dc0bb6aa7d00c766c4a02ec2c0921,0x1654d83801638d000741ab20a0ac89cbec16ca107900ddd9e6f0476940dc1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r09_25 : G09 := gr 428 [0xab2dbe199a2cc040bde336f802a7027e01b9bc4fc1,0x8702ed0b98189d80e2cb0bc81cb0d97a821f2ece401b16e1201,0xcc01de044f4f41c10d2e27280b1600c103140d9261,0x886f938c058b606d0002a48c2004f4591c1,0xd15989e00e26d041c1cb10c7c80db4b4910476289281,0x5a066778000a54ef8a997f87a1,0x2c882bfc0002417c0027650e40df54d8c21,0x9dc2b94013b407186fab5a620df57f0c61,0xb6df40280f3b980352137d06effe2780e18f64f01,0x5a33f8000de97f00000f2ed000084ddaf9534e8da2a198b1cc54347e3900037bc7c1,0x147979015413b09007be7de41,0xb9850f600007cdf21,0x28c07bec0ab71f6200063badb003d0adb61,0x2e685c1c0ab74f7e00f73ab0706cf33d421,0x6569cd090caca3a121687a33b832c5ae558659c6cab0b529586c1,0x6519d6fc0ca340dfa194819bc62aa7a155c607aa6ab0cb6eac721,0x5fc000043bf800013b7f0000432fe01170e5d6f9325a8fc0002911a00b1822420165204742,0x2b57ce2004fd81c4009fbf388015ad07106edaf2550df19f0aa1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r09_26 : G09 := gr 446 [0x78dbae5e7dee21d4e1,0x2dadbc000651f980078dbae5f0f2fd9d681,0x2dad8be00651ff7c078dbae60015765d681,0x19643b9033c74f7881168dae40cbf335941,0x196d83bf4328c47628023442d501a94fdaa1,0x2ed40c002f6f487204b244ee302ef805ba1,0x5f6477a8658eaefc0869de5ea1,0x18b281f40315253dc009d8c7f8701010750003840b81,0x7980fe00c4ec1ec00ec593cc01db8c7a86ffc60790ddd240b81,0xc89345d0018b37bdc0513a87386ec160760e02038ee1,0x1082803b110f40e02058f41,0xc9d4a3882004a17286d5b66e9018d85db81,0x53a7feea084f195f013b321be01c032172055047ee40403d1d661,0x215acb8835f5ef7804c198ee20ccd11d641,0x9301dce0cef4cb8c1a4927718014412c6002f4fd8c1,0x4ed51af309c510dc41,0x273a4b750013bf10001da26de403b45ebc8009e67803e4d976380002ebcaa1,0xbbe860000000df8a6df9cba1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r09_27 : G09 := gr 464 [0xb9850f2004ee620000000038a29c24958800187ccd0e026419a1,0xc9d1ea0c0452bbbd40000007206ec1c0980dffa28f61,0x4530cbd00767bc7c80000f0e30e02939981,0x9eb1fc03167641005b1627c00b637d000b62fd1d81,0x11d061804029d3e434507e780700fe2cb0003c80c61,0x452f7bcc33168c7800001e0e5002aa99981,0x58d1cc100bb2148380b9a18f5002aed8c21,0x2e6863cc05ce3e7a0001aa0cb002af38c41,0x2d2e5ce407d83e6000d3ef438c1a27d87280b13a8c801b17d98e1,0xf19e33882561ae7280c793cde0453c79921,0x15ed38420317b021f862cf983f02add807e1,0x2ed9bbe005f0eb800328062f8067797e001,0x29ee920202ceda41431d94174002760e97004f1b8ec1,0x3c10c03676920a19d77bbec014ee0838013dd075002ca60f21,0x29eeadf80331174140000f17b872969e97004f1b8ee1,0x29eeadfa0289c5bec0003d97d457449e5b004f1b8f01,0xc89461f602db403dc00b1607986ee774b70e26c516c1,0x89e0c8380162ccf40e041854c1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r09_28 : G09 := gr 482 [0x2ee7860a02d1773e8009e707b00001ecb70e2bba16a1,0x286e4fe007b0ca0e009ef73fc00b1307a800294cb500053416c1,0xf14743010153d8100b8b630700540c0f41,0x9f9d1fc0140374300527d0830013b3cf20dff2c54a1,0x220cbd432b493808656a76fd009da9608060425bd4133d57820653b964d0cf632ce81,0x16be5fe1a02e5bc411a8c37f8653c86a90ca2aad581,0xf079bf801e2937f0009dc3040013dce081,0x13e497f002c4f1048a94e19341,0x16d8f3c2c333bfe50067b32ea005b6a65401,0x6519ef010ccb6fcba1,0x25b205e004d098bc1,0xa063c30021489860629b1f037ce0204d81,0xaa05784800299aa5007c04d4a1,0x6ae6481000276705007b1254c1,0x31939c100803d98200a0c0260014180cbe1,0x5937c41c058f267f80002ded1004eea1301,0x140c50c0ca22ba0c06ce5e410009e107c06ffcf2d1002ca78f61,0x18a558600164a0f900054c5a41]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r09_29 : G09 := gr 500 [0xb6d0cf60e04845a41,0x0,0x1a450c0ddb08a181,0x0,0x32f8bf800bd097f06f89e2fe0e07025fc1,0x0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def rs09 : List G09 := [r09_0,r09_1,r09_2,r09_3,r09_4,r09_5,r09_6,r09_7,r09_8,r09_9,r09_10,r09_11,r09_12,r09_13,r09_14,r09_15,r09_16,r09_17,r09_18,r09_19,r09_20,r09_21,r09_22,r09_23,r09_24,r09_25,r09_26,r09_27,r09_28,r09_29]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem rs09i : rs09.flatMap Group.ids = List.range 506 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
abbrev G10 := Group (codeRow st10 st11 10 38 6)
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r10_0 : G10 := gr 0 [0x3c0200004a8200005d8200007382058ede861,0x629440002d4940002d48b00062953001,0x100f84515011b6b14e247800a1ef158141,0xec67025600651a70fb4e01166536961,0x16ac810e0b31051a0851241a0851f09a0b319e1a1,0x1158410ae268966ae0f8c449a2dee7b9a1,0xfba305941b7109b039e6b0981,0x1bfe7c821bff49821,0x162b5eaa1bb554881bb64386f97b66941,0x880e38203b2a79a006271001,0xec6dc9a08cfcb001,0x45f186098b36b209952cb2530f71b6533854b61,0x4576861,0x4505881649598e1a6d11b05355a0b41,0x4512880f6610bc0f6febbc070beb9871d1a4bc6f052fb4720487bc1,0x2e26009a194d40166ebee4361,0x1bb3402058a41321d125f001,0x162a8821]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r10_1 : G10 := gr 18 [0x116163d2e0058a7021,0x30a69861,0x86667021,0x125588042fe899150b28ba1,0x10f77021,0xa7f6133c7051a5b21,0x0,0x5487824e2c4780b014ddd25014c82241,0xfc51bf930582a2b9057ae7bb084792b90843d1bb05aa019e853ba5b88582e73aa0eb9138a136913a8563051e2,0x6ebe0321,0xca2783c1,0x3bca4acfce824911b67e42d1b71bfac1,0xfc521313026ebf310533a4310269fb3105327830f403dc0c698bc330853b683069873bb0853a78b10f649c0c2,0xfc86279323ef78992704b435270ef8350265309d24229c18a3a71498bfa71034bfb184346982701ca3da68182,0x0,0x169b438e1,0x0,0xf971b0a01]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r10_2 : G10 := gr 36 [0x17591f8e42c250b645391db68d5b96b291827bb21,0x3765dc861,0x546502c0547c42c0549982c054b0c2c051ca424fec813131803e52d1805682d18076c2d180a0c2cfc7940242,0x2c4c02602c506a602c569a602c608a6f98278a01,0x52424283792ec0837be90081,0x1313091bac772f1bab372f1baedf2f1bb2932efc52131456351c081,0xf62ae30a1,0x4299e1361,0x4589d3b61,0xf95b188e1,0x0,0x11285a7111284671112880f11128bc310f434930a1,0x11315d4911ad8dcae040c03821fc084821,0x1137a97901,0x130695b9cf886360d2bcb588c1,0xc2d11696de93b196df28df96c382f8961,0x22e1caaf9325aa802c6088802ca40861,0x6f472116814da5961]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r10_3 : G10 := gr 54 [0x17a9533e1,0x16aef722fc6f9b20fc6fa422fc5213141,0x0,0x1a8b4dc21,0x8f8861,0x16ace424dfe0f80c32679520f401900c1,0x17a4643e1,0x0,0x3ca600079ca7150c7ec315111cc2f95569be1,0x16bd1c281e1f1c44326dbf441,0x165ba18e1,0x194f20961,0x167b9ca2f93100c4000148881,0x55120961,0xbee69b1e4d7d1c8c5292980c1,0xb6ef98961,0x2bbf1aa028241b41059d0981,0x16c44a61]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r10_4 : G10 := gr 72 [0x1e75303c000afb361,0x1,0x8f653001,0x54632600003c021,0x1d977b1a1,0x3644abae1,0xdd820080ee9aef801,0x9b0e99012d76bc041,0x34b265ae1bb5d41a5e21803c1,0x18a95b2416f3af3f1a35279d2555089c1,0x18a95b2818c6cb3e1e32cfb4268c4c341,0x1b6e1ba20a6a9cc018b31b3818c6e3301,0x1180f27ae1,0x13a299c01,0x1322939903fb5314663b24181,0xfe9933201,0x0,0x1a37acad17bb759922d6e8981]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r10_5 : G10 := gr 90 [0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xf390a61,0x0,0x1e8a51321,0x0,0x2be6baa026f933a0d82ab301,0x3778ca321,0x0,0x0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r10_6 : G10 := gr 108 [0x0,0x1195b26109fc83c0dd7d8b21,0x2d03f9a1,0x10ca41a1,0x7ccde3161,0x0,0x104f17c901,0x1a4f17ac195d31c31a68f9b522b744b41,0x359ebbae1,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xf4e94001,0x12b539001]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r10_7 : G10 := gr 126 [0x0,0x1c4df0361,0x166b67a81c451bb434e0ddba1,0x18f915423ffc033c2139b7361,0x0,0x0,0x166bf1a518d6689d04d7259e1,0x18f588ac00599426fc900c31204044181,0x0,0x0,0x0,0x0,0x166bf1a31570e0b8035d70981,0x0,0x162ae261,0x0,0x0,0x0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r10_8 : G10 := gr 144 [0x875ea261,0x389cd9361,0x1c2b581a1,0x0,0x3a3a43b61,0x0,0x3d37463c1,0x0,0x11529d8461,0x0,0x0,0x62748321,0x0,0xb40c261,0x0,0x0,0x19edcfacfe66c2b9048559b81,0x0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r10_9 : G10 := gr 162 [0x1902a92d1beeb83504dc6cba1,0xb31033c1,0x0,0x1ce0e6461,0x0,0x0,0x0,0x0,0x0,0x0,0x194ee5c21,0x3254db201,0x0,0x2721b440135bfc600e768c60805af46082d1bc602c123ba084aa3b81,0x0,0x0,0x0,0x764b6c01]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r10_10 : G10 := gr 180 [0x0,0x0,0x0,0x0,0x2303ec4006193b51d3bd5b81,0x0,0x0,0x0,0x0,0x190149421,0x166c593e1,0x0,0x591db61,0x0,0x0,0x0,0x0,0x0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r10_11 : G10 := gr 198 [0x0,0x0,0x0,0x0,0x194f0ec21,0x0,0x0,0x0,0x0,0xc386461,0x0,0x11582dcc61,0x0,0x1eccdb3c1,0x0,0x0,0x0,0x1f6698321]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r10_12 : G10 := gr 216 [0x42c0d2321,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x193d0d4a1,0x0,0x0,0x0,0x0,0x0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r10_13 : G10 := gr 234 [0x6eadf4a08975eca05d77eca09cd2a4a15aee1c01,0x283014802960c480291204802b48448026e0744026f9c2a05345c221,0x28dabc80da993ca0f0b84ca066eb4481,0x27aa4480005df261,0x17916b3e1,0x0,0x0,0x1aa76dc21,0xe27a4a1,0x0,0x0,0xcd51481,0x0,0x0,0x1a30374a1,0x0,0x0,0x0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r10_14 : G10 := gr 252 [0x0,0x0,0x27bac481,0x0,0x6d88d4a1,0x0,0x0,0x0,0x67e0c81,0x0,0xfebfc80296a7ca0282fbc61,0x0,0x18bd812818b3e628055bb0281,0x0,0x18bd812418b3e624055bb0241,0x19f7ff2c1a46cbac031f0cac1,0x0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def rs10 : List G10 := [r10_0,r10_1,r10_2,r10_3,r10_4,r10_5,r10_6,r10_7,r10_8,r10_9,r10_10,r10_11,r10_12,r10_13,r10_14]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem rs10i : rs10.flatMap Group.ids = List.range 269 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
abbrev G11 := Group (codeRow st11 st12 11 6 3)
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r11_0 : G11 := gr 0 [0x0,0x0,0x0,0x0,0x59ee731f26201a1,0x0,0x3d5dca4a07319521,0x0,0x0,0x449c240e24e40871273d83893aa61bd08590a5ba2a072dd2c4396ea4c1cb75830e1f044842,0x5abbdd1f8df4881,0x0,0x6d94ef10b3bd961,0x0,0x3e3a29ca58c4a941,0x3e3a712a58137841,0x0,0x3d0e47002d7a3881]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r11_1 : G11 := gr 18 [0x37fa9009e874f041,0x0,0x787c71464db7ea1,0x9b81d40a68b881,0x3ef030ae24e11961,0x0,0x6e0ba309cd2ee61,0x0,0xaedc74c0c0ff61,0x0,0x3e3a86e09c91a861,0xaf2bf4896b7861,0x0,0x0,0x0,0x0,0x9c2fd5c55d8e01,0x0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r11_2 : G11 := gr 36 [0x0,0x0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def rs11 : List G11 := [r11_0,r11_1,r11_2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem rs11i : rs11.flatMap Group.ids = List.range 38 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
abbrev G12 := Group (codeRow st12 st13 12 2 1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r12_0 : G12 := gr 0 [0x71623c01,0x82b89fa1,0x81fd6161,0x8fcad181,0x7a1c8e01,0x71576381]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def rs12 : List G12 := [r12_0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem rs12i : rs12.flatMap Group.ids = List.range 6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
abbrev G13 := Group (codeRow st13 0 13 0 0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def r13_0 : G13 := gr 0 [0x0,0x0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
noncomputable def rs13 : List G13 := [r13_0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem rs13i : rs13.flatMap Group.ids = List.range 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private abbrev Broad (d : Nat) : Prop := ∀ (j t : Nat) (s : State),
  (table d)[j]? = some s → t<165 → (Geo.movable s).testBit t = true → ∃ w, accept (table (d+1)) s t w = true
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem dispatchRank (h0 : Broad 0) (h1 : Broad 1) (h2 : Broad 2) (h3 : Broad 3) (h4 : Broad 4) (h5 : Broad 5) (h6 : Broad 6) (h7 : Broad 7) (h8 : Broad 8) (h9 : Broad 9) (h10 : Broad 10) (h11 : Broad 11) (h12 : Broad 12) (h13 : Broad 13) : (d : Nat) → Broad d
  | 0 => h0
  | 1 => h1
  | 2 => h2
  | 3 => h3
  | 4 => h4
  | 5 => h5
  | 6 => h6
  | 7 => h7
  | 8 => h8
  | 9 => h9
  | 10 => h10
  | 11 => h11
  | 12 => h12
  | 13 => h13
  | _+14 => by intro j t s hs; simp [table] at hs
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem directAt (d j t : Nat) (s : State) (hs : (table d)[j]?=some s) (ht : t<165)
    (hm : (Geo.movable s).testBit t = true) : ∃ w, accept (table (d+1)) s t w = true :=
  dispatchRank
    (rankedDirect st00 st01 0 1 1 0 states00 states01 rs00 st00_ok st01_ok rs00i)
    (rankedDirect st01 st02 1 1 2 1 states01 states02 rs01 st01_ok st02_ok rs01i)
    (rankedDirect st02 st03 2 2 4 2 states02 states03 rs02 st02_ok st03_ok rs02i)
    (rankedDirect st03 st04 3 4 12 4 states03 states04 rs03 st03_ok st04_ok rs03i)
    (rankedDirect st04 st05 4 12 31 5 states04 states05 rs04 st04_ok st05_ok rs04i)
    (rankedDirect st05 st06 5 31 89 7 states05 states06 rs05 st05_ok st06_ok rs05i)
    (rankedDirect st06 st07 6 89 224 8 states06 states07 rs06 st06_ok st07_ok rs06i)
    (rankedDirect st07 st08 7 224 439 9 states07 states08 rs07 st07_ok st08_ok rs07i)
    (rankedDirect st08 st09 8 439 506 9 states08 states09 rs08 st08_ok st09_ok rs08i)
    (rankedDirect st09 st10 9 506 269 9 states09 states10 rs09 st09_ok st10_ok rs09i)
    (rankedDirect st10 st11 10 269 38 6 states10 states11 rs10 st10_ok st11_ok rs10i)
    (rankedDirect st11 st12 11 38 6 3 states11 states12 rs11 st11_ok st12_ok rs11i)
    (rankedDirect st12 st13 12 6 2 1 states12 states13 rs12 st12_ok st13_ok rs12i)
    (rankedDirect st13 0 13 2 0 0 states13 #[] rs13 st13_ok (by rfl) rs13i)
    d j t s hs ht hm
end E19MatchTwo.Direct
end

/- Solution -/
section
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro L low linear _cover _core _largeL _largeP rank _pair good
  exact E19MatchTwo.color_all_families_geo E19MatchTwo.Direct.directAt
    L low linear rank good
end
