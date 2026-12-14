import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib
import Mathlib.Data.List.Sort

/-!
# Eleven-coloring on eleven points

Deleting a point of minimum triple degree leaves one of the smaller classified
packings and a matching in its uncovered pairs. The final extension is evaluated
with 3,473 cyclic palette charts over 1,681 ten-point parents.
-/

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

/- VertexInduction -/
section
/- Induction by deleting a vertex of minimum degree. Every point outside the
active vertex interval stays fixed under the relabeling used in the induction. -/
namespace EFL11.Cyclic.Vertex
abbrev Family := Finset Block

def on (n : Nat) (P : Family) : Prop := ∀ e ∈ P, ∀ x ∈ e, x.val < n
def fixes (n : Nat) (p : Point ≃ Point) : Prop := ∀ x : Point, n ≤ x.val → p x = x
def avoid (v : Point) (P : Family) := P.filter fun e => v ∉ e
def degree (P : Family) (v : Point) := (P.filter fun e => v ∈ e).card

def least (n : Nat) (P : Family) (v : Point) : Prop :=
  ∀ x : Point, x.val < n → degree P v ≤ degree P x

theorem stays {n : Nat} {p : Point ≃ Point} (h : fixes n p) (x : Point) :
    (p x).val < n ↔ x.val < n := by
  constructor
  · intro hx
    by_contra! out
    rw [h x out] at hx
    omega
  · intro hx
    by_contra! out
    have eq : p x = x := p.injective (h (p x) out)
    rw [eq] at out
    omega

theorem on_relabel {n : Nat} {P : Family} (hp : on n P) (p : Point ≃ Point)
    (fix : fixes n p) : on n (relabel p P) := by
  intro e he x hx
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨y,rfl⟩ := p.surjective x
  exact (stays fix y).2 (hp b hb y ((mem_rename p b y).mp hx))

theorem relabel_avoid (p : Point ≃ Point) (v : Point) (P : Family) :
    avoid (p v) (relabel p P) = relabel p (avoid v P) := by
  ext e
  constructor
  · intro h
    obtain ⟨e,rfl_h,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h).1
    exact mapped_mem p (Finset.mem_filter.mpr ⟨rfl_h,fun hv =>
      (Finset.mem_filter.mp h).2 ((mem_rename p _ v).mpr hv)⟩)
  · intro h
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨inside,absent⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨mapped_mem p inside,fun hv => absent ((mem_rename p _ v).mp hv)⟩

theorem degree_relabel (p : Point ≃ Point) (v : Point) (P : Family) :
    degree (relabel p P) (p v) = degree P v := by
  have eq : (relabel p P).filter (fun b => p v ∈ b) =
      relabel p (P.filter fun b => v ∈ b) := by
    ext b
    constructor
    · intro h
      obtain ⟨b,inside,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h).1
      exact mapped_mem p (Finset.mem_filter.mpr ⟨inside,(mem_rename p _ v).mp (Finset.mem_filter.mp h).2⟩)
    · intro h
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨inside,contains⟩ := Finset.mem_filter.mp hb
      exact Finset.mem_filter.mpr ⟨mapped_mem p inside,(mem_rename p _ v).mpr contains⟩
  change ((relabel p P).filter _).card = _
  rw [eq]
  exact Finset.card_image_of_injective _ (rename_injective p)

theorem least_relabel {n : Nat} {P : Family} {v : Point} (good : least n P v)
    (p : Point ≃ Point) (fix : fixes n p) : least n (relabel p P) (p v) := by
  intro x hx
  obtain ⟨x,rfl⟩ := p.surjective x
  simpa only [degree_relabel] using good x ((stays fix x).1 hx)

def classified (catalog : Nat → Family → Prop) (n : Nat) (P : Family) : Prop :=
  ∃ p : Point ≃ Point, fixes n p ∧ catalog n (relabel p P)

theorem prepare_vertex (n : Nat) (hn : n < 11) (P : Family) (hp : on (n+1) P) :
    let last : Point := ⟨n,hn⟩
    ∃ p : Point ≃ Point, fixes (n+1) p ∧ on n (avoid last (relabel p P)) ∧
      least (n+1) (relabel p P) last := by
  classical
  let last : Point := ⟨n,hn⟩
  let active := (Finset.univ : Finset Point).filter fun x => x.val < n+1
  have lastIn : last ∈ active := by simp [last,active]
  obtain ⟨x,hx,minimal⟩ := active.exists_min_image (degree P) ⟨last,lastIn⟩
  have hx' : x.val < n+1 := (Finset.mem_filter.mp hx).2
  let p := Equiv.swap x last
  have fix : fixes (n+1) p := by
    intro y hy
    have yx : y ≠ x := fun h => by subst y; omega
    have yl : y ≠ last := fun h => by subst y; change n+1 ≤ n at hy; omega
    exact Equiv.swap_apply_of_ne_of_ne yx yl
  have renamed := on_relabel hp p fix
  have isLeast : least (n+1) P x := fun y hy =>
    minimal y (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩)
  have eq : p x = last := Equiv.swap_apply_left x last
  have min2 := least_relabel isLeast p fix
  rw [eq] at min2
  refine ⟨p,fix,?_,min2⟩
  intro b hb y hy
  obtain ⟨inside,missing⟩ := Finset.mem_filter.mp hb
  have hi := renamed b inside y hy
  have ne : y.val ≠ n := by
    intro h
    have e : y = (⟨n,hn⟩ : Point) := Fin.ext h
    rw [e] at hy
    exact missing hy
  omega

theorem classify_vertex (catalog : Nat → Family → Prop) (base : catalog 0 ∅)
    (step : ∀ n (hn : n < 10) (P : Family), on (n+1) P → packing P →
      least (n+1) P ⟨n,by omega⟩ → catalog n (avoid ⟨n,by omega⟩ P) →
      classified catalog (n+1) P) :
    ∀ n ≤ 10, ∀ P : Family, on n P → packing P → classified catalog n P := by
  intro n
  induction n with
  | zero =>
    intro _ P hP ok
    have en : P=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0<e.card by rw [ok.1 e he];decide)
      exact Nat.not_lt_zero _ (hP e he x hx)
    subst P
    exact ⟨Equiv.refl _,fun _ _ => rfl,by simpa [relabel] using base⟩
  | succ n ih =>
    intro bound P hP ok
    have hn : n < 11 := by omega
    let last : Point := ⟨n,hn⟩
    obtain ⟨p,hfix,small,hmin⟩ := prepare_vertex n hn P hP
    let V := relabel p P
    have packV := packing_relabel p ok
    obtain ⟨q,qfix,qcat⟩ := ih (by omega) (avoid last V) small
      (packing_mono (Finset.filter_subset _ _) packV)
    have qfix' : fixes (n+1) q := fun x h => qfix x (by omega)
    have eql : q last = last := qfix last (by rfl)
    have qmin : least (n+1) (relabel q V) last := eql ▸ least_relabel hmin q qfix'
    have qbase : catalog n (avoid last (relabel q V)) := by
      rw [← eql,relabel_avoid]
      exact qcat
    obtain ⟨r,rfix,rcat⟩ := step n (by omega) (relabel q V)
      (on_relabel (on_relabel hP p hfix) q qfix') (packing_relabel q packV) qmin qbase
    refine ⟨(p.trans q).trans r,?_,?_⟩
    · intro x hx
      simp only [Equiv.trans_apply,hfix x hx,qfix' x hx,rfix x hx]
    · simpa only [relabel_trans] using rcat

end EFL11.Cyclic.Vertex
end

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

/- StarBase -/
section
namespace E19Star

open E19Enum

def edgeTable : List (Nat × Nat) :=
  (List.range 10).flatMap fun x =>
    ((List.range 10).filter (fun y => x < y)).map (fun y => (x, y))

def edge (i : Nat) : Nat × Nat := edgeTable[i]?.getD (0, 0)

def pairsOf (q : Nat) : List Nat :=
  (List.range 45).filter (fun i => q.testBit i)

def extend (n : Nat) (B : State) (q : Nat) : State :=
  B ++ (pairsOf q).map (fun i =>
    let (x, y) := edge i
    sortedId x y n)

def atMostOne (w : Nat) : Bool := w &&& (w - 1) == 0

def covers (safe spare q : Nat) : Bool :=
  (q &&& (safe ||| spare) == q) && atMostOne (q &&& spare)

def oldDegree (B : State) (x : Nat) : Nat :=
  (B.filter fun t =>
    let (a,b,c) := fastDecode t
    x == a || x == b || x == c).length

def matchedAt (q x : Nat) : Bool :=
  (pairsOf q).any fun i => (edge i).1 == x || (edge i).2 == x

def fitsEdge (n : Nat) (B : State) (i : Nat) : Bool :=
  let (x,y) := edge i
  y < n && !(occupied B).testBit (pairId x y)

def admissible (n : Nat) (B : State) (q : Nat) : Bool :=
  let k := (pairsOf q).length
  (pairsOf q).all (fitsEdge n B) &&
    (List.range n).all (fun x =>
      decide (k ≤ oldDegree B x + (if matchedAt q x then 1 else 0)))

end E19Star
end

/- StarLinks -/
section
namespace E19Star

/-- The selected edge indices are in the 45-bit range and have no shared endpoint. -/
def IsMatching (q : Nat) : Prop :=
  q < 2^45 ∧ ∀ i ∈ pairsOf q, ∀ j ∈ pairsOf q, i ≠ j →
    (edge i).1 ≠ (edge j).1 ∧ (edge i).1 ≠ (edge j).2 ∧
    (edge i).2 ≠ (edge j).1 ∧ (edge i).2 ≠ (edge j).2

def choices (x : Nat) (blocked : List Nat) : List Nat :=
  (List.range 45).filter (fun i =>
    decide ((edge i).1 = x ∧ (edge i).1 ∉ blocked ∧ (edge i).2 ∉ blocked))

/-- Process the smallest remaining vertex. Its unmatched branch comes first,
then its possible partners in increasing order of edge index. -/
def enumerate : Nat → Nat → List Nat → List Nat
  | 0, _, _ => [0]
  | fuel+1, x, blocked =>
    enumerate fuel (x+1) blocked ++ (choices x blocked).flatMap (fun j =>
      (enumerate fuel (x+1) ((edge j).2 :: blocked)).map (fun q => q ||| 2^j))

def matchings : List Nat := enumerate 10 0 []

private theorem matching_edge_bounds : ∀ i ∈ List.range 45, (edge i).1 < (edge i).2 ∧ (edge i).2 < 10 := by
  decide +kernel

private theorem pair_range {q i : Nat} (hi : i ∈ pairsOf q) : i ∈ List.range 45 :=
  (List.mem_filter.mp hi).1

/-- Restriction of the original matching to edges having both endpoints still available. -/
private def active (q x : Nat) (blocked : List Nat) (i : Nat) : Prop :=
  i ∈ pairsOf q ∧ x ≤ (edge i).1 ∧ (edge i).1 ∉ blocked ∧ (edge i).2 ∉ blocked

private theorem include_step {q x j : Nat} {blocked : List Nat} (hm : IsMatching q)
    (aj : active q x blocked j) (first : (edge j).1 = x) (i : Nat) :
    active q x blocked i ↔ active q (x+1) ((edge j).2 :: blocked) i ∨ j = i := by
  constructor
  · intro ai
    by_cases eq : i = j
    · exact Or.inr eq.symm
    · have dis := hm.2 i ai.1 j aj.1 eq
      have diff : (edge i).1 ≠ x := first ▸ dis.1
      have low := ai.2.1
      refine Or.inl ⟨ai.1, by omega, ?_, ?_⟩
      · intro hit
        exact (List.mem_cons.mp hit).elim dis.2.1 ai.2.2.1
      · intro hit
        exact (List.mem_cons.mp hit).elim dis.2.2.2 ai.2.2.2
  · rintro (ai | rfl)
    · exact ⟨ai.1, Nat.le_trans (Nat.le_succ _) ai.2.1,
        fun h => ai.2.2.1 (List.mem_cons_of_mem _ h),
        fun h => ai.2.2.2 (List.mem_cons_of_mem _ h)⟩
    · exact aj

private theorem build {q : Nat} (hm : IsMatching q) (fuel x : Nat) (blocked : List Nat)
    (size : x + fuel = 10) :
    ∃ m ∈ enumerate fuel x blocked, ∀ i, m.testBit i = true ↔ active q x blocked i := by
  induction fuel generalizing x blocked with
  | zero =>
    refine ⟨0, by simp [enumerate], ?_⟩
    intro i
    constructor
    · simp
    · intro ai
      have bound := matching_edge_bounds i (pair_range ai.1)
      have lower := ai.2.1
      omega
  | succ fuel ih =>
    have rest : x+1+fuel = 10 := by omega
    by_cases take : ∃ j, active q x blocked j ∧ (edge j).1 = x
    · obtain ⟨j,aj,first⟩ := take
      have choice : j ∈ choices x blocked := List.mem_filter.mpr ⟨pair_range aj.1,
        decide_eq_true ⟨first, aj.2.2.1, aj.2.2.2⟩⟩
      obtain ⟨m,mem,bits⟩ := ih (x+1) ((edge j).2 :: blocked) rest
      refine ⟨m ||| 2^j, List.mem_append_right _ (List.mem_flatMap.mpr ⟨j,choice,
        List.mem_map.mpr ⟨m,mem,rfl⟩⟩), ?_⟩
      intro i
      rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, bits, decide_eq_true_eq]
      exact (include_step hm aj first i).symm
    · obtain ⟨m,mem,bits⟩ := ih (x+1) blocked rest
      refine ⟨m,List.mem_append_left _ mem,?_⟩
      intro i
      rw [bits]
      constructor
      · intro ai
        exact ⟨ai.1,Nat.le_trans (Nat.le_succ _) ai.2.1, ai.2.2⟩
      · intro ai
        have ne : (edge i).1 ≠ x := fun eq => take ⟨i,ai,eq⟩
        have lower := ai.2.1
        exact ⟨ai.1,by omega,ai.2.2⟩

theorem matching_mem {q : Nat} (h : IsMatching q) : q ∈ matchings := by
  obtain ⟨m,mem,bits⟩ := build h 10 0 [] (by decide)
  have eq : m = q := by
    apply Nat.eq_of_testBit_eq
    intro i
    apply Bool.eq_iff_iff.mpr
    rw [bits]
    constructor
    · intro hi
      exact (List.mem_filter.mp hi.1).2
    · intro hi
      have lt : i < 45 := by
        apply Classical.byContradiction
        intro no
        have small := Nat.lt_of_lt_of_le h.1 (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt no))
        simp [Nat.testBit_lt_two_pow small] at hi
      exact ⟨List.mem_filter.mpr ⟨List.mem_range.mpr lt,hi⟩, Nat.zero_le _, by simp, by simp⟩
  exact eq ▸ mem

end E19Star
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

/- VertexGeometry -/
section
/- Ground geometry of the 45 possible edges of a vertex link. -/
namespace EFL11.Cyclic.Vertex
open E19Star E19Enum EFL11.PaletteCheck

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def starBlock (n i : Nat) : Block :=
  {pointOf (edge i).1,pointOf (edge i).2,pointOf n}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem edge_order : ∀ i : Fin 45, (edge i.val).1 < (edge i.val).2 ∧ (edge i.val).2 < 10 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem edge_covers : ∀ x y : Fin 10, x < y → ∃ i : Fin 45, edge i.val = (x.val,y.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem star_decode : ∀ n : Fin 11, ∀ i : Fin 45, (edge i.val).2 < n.val →
    sortedId (edge i.val).1 (edge i.val).2 n.val < 165 ∧
    decodeBlock (sortedId (edge i.val).1 (edge i.val).2 n.val) = starBlock n.val i.val := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem edge_injective : ∀ i j : Fin 45, edge i.val = edge j.val → i = j := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem two_points (x y : Point) (h : x ≠ y) (b c : Block)
    (xb : x ∈ b) (yb : y ∈ b) (xc : x ∈ c) (yc : y ∈ c) : 2 ≤ (b∩c).card := by
  have sub : ({x,y} : Block) ⊆ b ∩ c := by
    intro z hz
    rcases Finset.mem_insert.mp hz with eq | hz
    · simpa [eq] using Finset.mem_inter.mpr ⟨xb,xc⟩
    · obtain rfl := Finset.mem_singleton.mp hz
      exact Finset.mem_inter.mpr ⟨yb,yc⟩
  simpa [h] using Finset.card_le_card sub

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem point_value (x : Nat) (h : x < 11) : (pointOf x).val = x := Nat.mod_eq_of_lt h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem star_injective {n i j : Nat} (nlt : n<11) (il : i<45) (jl : j<45)
    (ih : (edge i).2 < n) (jh : (edge j).2 < n)
    (eqn : starBlock n i = starBlock n j) : i=j := by
  have A := edge_order ⟨i,il⟩
  have B := edge_order ⟨j,jl⟩
  change (edge i).1 < (edge i).2 ∧ (edge i).2 < 10 at A
  change (edge j).1 < (edge j).2 ∧ (edge j).2 < 10 at B
  have f (x : Nat) (hx : x<n) (m : pointOf x ∈ starBlock n j) :
      x = (edge j).1 ∨ x = (edge j).2 := by
    simp only [starBlock,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with h|h|h
    all_goals have hv := congrArg Fin.val h
    all_goals simp only [point_value _ (show x<11 by omega),point_value _ (show (edge j).1<11 by omega), point_value _ (show (edge j).2<11 by omega),point_value _ nlt] at hv
    all_goals omega
  have a : pointOf (edge i).1 ∈ starBlock n j := eqn ▸ (by simp [starBlock] : pointOf (edge i).1 ∈ starBlock n i)
  have b : pointOf (edge i).2 ∈ starBlock n j := eqn ▸ (by simp [starBlock] : pointOf (edge i).2 ∈ starBlock n i)
  have aa := f _ (by omega) a
  have bb := f _ ih b
  have ee : edge i = edge j := Prod.ext (by omega) (by omega)
  exact congrArg Fin.val (edge_injective ⟨i,il⟩ ⟨j,jl⟩ ee)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def includesVertex (t x : Nat) : Bool :=
  let (a,b,c) := fastDecode t
  x == a || x == b || x == c

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem includes_correct : ∀ t : Fin 165, ∀ x : Point,
    includesVertex t.val x.val = true ↔ x ∈ decodeBlock t.val := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pair_bit_correct : ∀ t : Fin 165, ∀ i : Fin 45,
    (pairMask t.val).testBit (pairId (edge i.val).1 (edge i.val).2) = true ↔
    pointOf (edge i.val).1 ∈ decodeBlock t.val ∧ pointOf (edge i.val).2 ∈ decodeBlock t.val := by
  decide +kernel
end EFL11.Cyclic.Vertex
end

/- VertexLinkForm -/
section
/- Recover a coded disjoint matching from an actual last vertex of a packing. -/
namespace EFL11.Cyclic.Vertex
open E19Star E19Enum EFL11.PaletteCheck

set_option maxRecDepth 10000 in
def assembleBits : List Nat → Nat
  | [] => 0
  | i :: rest => 2^i ||| assembleBits rest

set_option maxRecDepth 10000 in
theorem assembled (xs : List Nat) (i : Nat) :
    (assembleBits xs).testBit i = true ↔ i ∈ xs := by
  induction xs with
  | nil => simp [assembleBits]
  | cons a xs ih =>
    simp only [assembleBits,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,
      beq_iff_eq,decide_eq_true_eq,ih,List.mem_cons]
    aesop

set_option maxRecDepth 10000 in
theorem bits_bounded (xs : List Nat) (bound : ∀ i ∈ xs, i < 45) :
    assembleBits xs < 2^45 := by
  induction xs with
  | nil => decide
  | cons a xs ih =>
    apply Nat.or_lt_two_pow
    · exact Nat.pow_lt_pow_right (by decide) (bound a (by simp))
    · exact ih (fun i hi => bound i (List.mem_cons_of_mem a hi))

set_option maxRecDepth 10000 in
def linkIndices (n : Nat) (P : Family) := (List.range 45).filter fun i =>
  decide ((edge i).2<n ∧ starBlock n i ∈ P)

set_option maxRecDepth 10000 in
def linkMask (n : Nat) (P : Family) := assembleBits (linkIndices n P)

set_option maxRecDepth 10000 in
theorem link_spec (n : Nat) (P : Family) (i : Nat) :
    i ∈ pairsOf (linkMask n P) ↔ i<45 ∧ (edge i).2<n ∧ starBlock n i ∈ P := by
  simp [pairsOf,linkMask,assembled,linkIndices,and_assoc]

set_option maxRecDepth 10000 in
theorem link_matching (n : Nat) (nt : n<11) (P : Family) (ok : packing P) :
    IsMatching (linkMask n P) := by
  refine ⟨bits_bounded _ (fun _ hi => List.mem_range.mp (List.mem_filter.mp hi).1),?_⟩
  intro i hi j hj ij
  obtain ⟨il,ib,im⟩ := (link_spec _ _ _).mp hi
  obtain ⟨jl,jb,jm⟩ := (link_spec _ _ _).mp hj
  have A := edge_order ⟨i,il⟩
  have B := edge_order ⟨j,jl⟩
  change (edge i).1 < (edge i).2 ∧ (edge i).2 < 10 at A
  change (edge j).1 < (edge j).2 ∧ (edge j).2 < 10 at B
  have diff : starBlock n i ≠ starBlock n j := fun eqn => ij (star_injective nt il jl ib jb eqn)
  have linear := ok.2 _ im _ jm diff
  have dis (a b : Nat) (al : a<n) (ai : pointOf a ∈ starBlock n i)
      (bj : pointOf b ∈ starBlock n j) : a ≠ b := by
    rintro rfl
    have ne : pointOf a ≠ pointOf n := by
      intro eqn
      have same := congrArg Fin.val eqn
      simp only [point_value a (by omega),point_value n nt] at same
      omega
    have two := two_points _ _ ne _ _ ai (by simp [starBlock]) bj (by simp [starBlock])
    omega
  exact ⟨dis _ _ (by omega) (by simp [starBlock]) (by simp [starBlock]),
    dis _ _ (by omega) (by simp [starBlock]) (by simp [starBlock]),
    dis _ _ ib (by simp [starBlock]) (by simp [starBlock]),
    dis _ _ ib (by simp [starBlock]) (by simp [starBlock])⟩

set_option maxRecDepth 10000 in
theorem star_representation (n : Nat) (nt : n < 11) (P : Family) (active : on (n+1) P)
    (pack : packing P) (e : Block) (he : e ∈ P) (inc : pointOf n ∈ e) :
    ∃ i ∈ pairsOf (linkMask n P), starBlock n i = e := by
  classical
  have card : (e.erase (pointOf n)).card = 2 := by rw [Finset.card_erase_of_mem inc,pack.1 e he]
  obtain ⟨a,b,ne,eqn⟩ := Finset.card_eq_two.mp card
  have ab : a ∈ e.erase (pointOf n) := by simp [eqn]
  have bb : b ∈ e.erase (pointOf n) := by simp [eqn]
  have low (x : Point) (hx : x ∈ e.erase (pointOf n)) : x.val<n := by
    obtain ⟨hn,inside⟩ := Finset.mem_erase.mp hx
    have sm := active e he x inside
    have diff : x.val ≠ n := fun eq => hn (Fin.ext (eq.trans (point_value n nt).symm))
    omega
  have al := low a ab
  have bl := low b bb
  have restore : insert (pointOf n) ({a,b} : Block) = e := by
    rw [←eqn,Finset.insert_erase inc]
  have find (u v : Point) (ul : u.val<n) (vl : v.val<n) (lt : u.val<v.val)
      (equality : insert (pointOf n) ({u,v} : Block) = e) :
      ∃ i ∈ pairsOf (linkMask n P), starBlock n i = e := by
    obtain ⟨i,code⟩ := edge_covers ⟨u.val,by omega⟩ ⟨v.val,by omega⟩ lt
    have pu : pointOf u.val = u := Fin.ext (Nat.mod_eq_of_lt u.isLt)
    have pv : pointOf v.val = v := Fin.ext (Nat.mod_eq_of_lt v.isLt)
    have eq : starBlock n i.val = e := by
      apply Eq.trans _ equality
      ext z
      simp [starBlock,code,pu,pv,or_assoc,or_left_comm,or_comm]
    refine ⟨i.val,(link_spec _ _ _).mpr ⟨i.isLt,?_,by simpa only [eq] using he⟩,eq⟩
    simpa [code] using vl
  by_cases lt : a.val < b.val
  · exact find a b al bl lt restore
  · have diff : a.val ≠ b.val := fun eq => ne (Fin.ext eq)
    apply find b a bl al (by omega)
    simpa only [Finset.pair_comm b a] using restore

set_option maxRecDepth 10000 in
theorem decode_extension (n : Nat) (hn : n<11) (P : Family) (active : on (n+1) P)
    (pack : packing P) (B : State) (par : decodeState B = avoid (pointOf n) P) :
    decodeState (E19Star.extend n B (linkMask n P)) = P := by
  classical
  ext e
  have formula : e ∈ decodeState (E19Star.extend n B (linkMask n P)) ↔
      e ∈ decodeState B ∨ ∃ i ∈ pairsOf (linkMask n P), starBlock n i = e := by
    simp only [decodeState,system,List.mem_toFinset,List.mem_map,E19Star.extend,List.map_append,
      List.mem_append,List.map_map,Function.comp_apply]
    constructor
    · rintro (old | ⟨i,hi,he⟩)
      · exact Or.inl old
      · have ⟨il,ib,_⟩ := (link_spec _ _ _).mp hi
        have tr := (star_decode ⟨n,hn⟩ ⟨i,il⟩ ib).2
        exact Or.inr ⟨i,hi,tr.symm.trans he⟩
    · rintro (old | ⟨i,hi,he⟩)
      · exact Or.inl old
      · have ⟨il,ib,_⟩ := (link_spec _ _ _).mp hi
        exact Or.inr ⟨i,hi,((star_decode ⟨n,hn⟩ ⟨i,il⟩ ib).2).trans he⟩
  rw [formula,par]
  constructor
  · rintro (h | ⟨i,hi,rfl⟩)
    · exact (Finset.mem_filter.mp h).1
    · exact ((link_spec _ _ _).mp hi).2.2
  · intro h
    by_cases inc : pointOf n ∈ e
    · exact Or.inr (star_representation n hn P active pack e h inc)
    · exact Or.inl (Finset.mem_filter.mpr ⟨h,inc⟩)
end EFL11.Cyclic.Vertex
end

/- VertexDegrees -/
section
/- Count incidences at the deleted vertex and among its former neighbors. -/
namespace EFL11.Cyclic.Vertex
open E19Star E19Enum EFL11.PaletteCheck

set_option maxRecDepth 100000 in
theorem old_degree_le (B : State) (valid : ∀ t ∈ B, t < 165) (x : Point) :
    degree (decodeState B) x ≤ oldDegree B x.val := by
  classical
  have equal : (decodeState B).filter (fun e => x ∈ e) =
      ((B.filter (fun t => includesVertex t x.val)).map decodeBlock).toFinset := by
    ext e
    simp only [decodeState,system,Finset.mem_filter,List.mem_toFinset,List.mem_map]
    constructor
    · rintro ⟨⟨t,ht,rfl⟩,member⟩
      exact ⟨t,List.mem_filter.mpr ⟨ht,(includes_correct ⟨t,valid t ht⟩ x).2 member⟩,rfl⟩
    · rintro ⟨t,h,rfl⟩
      obtain ⟨ht,member⟩ := List.mem_filter.mp h
      exact ⟨⟨t,ht,rfl⟩,(includes_correct ⟨t,valid t ht⟩ x).1 member⟩
  change ((decodeState B).filter _).card ≤ _
  rw [equal]
  calc
    _ ≤ ((B.filter (fun t => includesVertex t x.val)).map decodeBlock).length := List.toFinset_card_le _
    _ = _ := by simp [oldDegree,includesVertex]

set_option maxRecDepth 100000 in
theorem degree_split (P : Family) (v x : Point) :
    degree P x = degree (avoid v P) x +
      ((P.filter (fun e => v ∈ e)).filter fun e => x ∈ e).card := by
  classical
  have eq1 : (avoid v P).filter (fun e => x ∈ e) =
      (P.filter (fun e => x ∈ e)).filter (fun e => v ∉ e) := by ext e; simp [avoid,and_comm,and_left_comm,and_assoc]
  have eq2 : (P.filter (fun e => v ∈ e)).filter (fun e => x ∈ e) =
      (P.filter (fun e => x ∈ e)).filter (fun e => v ∈ e) := by ext e; simp [and_comm,and_left_comm,and_assoc]
  unfold degree
  rw [eq1,eq2,Nat.add_comm,Finset.card_filter_add_card_filter_not]

set_option maxRecDepth 100000 in
theorem link_card_degree (n : Nat) (hn : n<11) (P : Family) (pack : packing P) :
    (pairsOf (linkMask n P)).length ≤ degree P (pointOf n) := by
  classical
  let ids := pairsOf (linkMask n P)
  have nd : ids.Nodup := List.Nodup.filter _ List.nodup_range
  have inj : Set.InjOn (starBlock n) (ids.toFinset : Set Nat) := by
    intro i hi j hj equal
    have I := (link_spec n P i).mp (List.mem_toFinset.mp hi)
    have J := (link_spec n P j).mp (List.mem_toFinset.mp hj)
    exact star_injective hn I.1 J.1 I.2.1 J.2.1 equal
  have sub : ids.toFinset.image (starBlock n) ⊆ P.filter (fun e => pointOf n ∈ e) := by
    intro e he
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_filter.mpr ⟨((link_spec n P i).mp (List.mem_toFinset.mp hi)).2.2,by simp [starBlock]⟩
  have le := Finset.card_le_card sub
  rw [Finset.card_image_of_injOn inj,List.toFinset_card_of_nodup nd] at le
  exact le

set_option maxRecDepth 100000 in
theorem overlap_le_one (P : Family) (pack : packing P) (u v : Point) (ne : u ≠ v) :
    ((P.filter fun e => v ∈ e).filter fun e => u ∈ e).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro e he f hf
  by_contra diff
  obtain ⟨atE,eu⟩ := Finset.mem_filter.mp he
  obtain ⟨atF,fu⟩ := Finset.mem_filter.mp hf
  obtain ⟨eh,ev⟩ := Finset.mem_filter.mp atE
  obtain ⟨fh,fv⟩ := Finset.mem_filter.mp atF
  have linear := pack.2 e eh f fh diff
  have both := two_points _ _ ne _ _ eu ev fu fv
  omega

set_option maxRecDepth 100000 in
theorem new_degree_le (n : Nat) (hn:n<11) (P : Family) (active : on (n+1) P) (pack : packing P)
    (x : Point) (hx : x.val<n) :
    ((P.filter fun e => pointOf n ∈ e).filter fun e => x ∈ e).card ≤
      (if matchedAt (linkMask n P) x.val then 1 else 0) := by
  classical
  have different : x ≠ pointOf n := fun eqn => by
    have e := congrArg Fin.val eqn
    simp only [point_value n hn] at e
    omega
  by_cases hit : matchedAt (linkMask n P) x.val = true
  · simpa [hit] using overlap_le_one P pack x (pointOf n) different
  · rw [if_neg hit, Nat.le_zero]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨atE,ex⟩ := Finset.mem_filter.mp he
    obtain ⟨eP,ev⟩ := Finset.mem_filter.mp atE
    obtain ⟨i,hi,rfl⟩ := star_representation n hn P active pack e eP ev
    have I := (link_spec n P i).mp hi
    have O := edge_order ⟨i,I.1⟩
    change (edge i).1 < (edge i).2 ∧ (edge i).2 < 10 at O
    apply hit
    apply List.any_eq_true.mpr
    refine ⟨i,hi,?_⟩
    simp only [starBlock,Finset.mem_insert,Finset.mem_singleton] at ex
    simp only [Bool.or_eq_true,beq_iff_eq]
    rcases ex with a|a|a
    · exact Or.inl ((point_value _ (by omega)).symm.trans (congrArg Fin.val a).symm)
    · exact Or.inr ((point_value _ (by omega)).symm.trans (congrArg Fin.val a).symm)
    · exact False.elim (different a)
end EFL11.Cyclic.Vertex
end

/- VertexUnoccupied -/
section
namespace EFL11.Cyclic.Vertex
open E19Star E19Enum EFL11.PaletteCheck

set_option maxRecDepth 100000 in
private theorem fold_pair_absent (B : State) (k seed : Nat) (hz : seed.testBit k = false)
    (clean : ∀ t ∈ B, (pairMask t).testBit k = false) :
    (B.foldl (fun m t => m ||| pairMask t) seed).testBit k = false := by
  induction B generalizing seed with
  | nil => exact hz
  | cons t ts ih =>
    apply ih
    · simp only [Nat.testBit_or,hz,clean t (by simp),Bool.false_or]
    · exact fun a ha => clean a (List.mem_cons_of_mem _ ha)

set_option maxRecDepth 100000 in
/-- The pair bit is clear whenever no decoded base block contains both endpoints. -/
theorem pair_not_occupied {B : State} (valid : ∀ t ∈ B, t < 165) {i : Nat} (range : i < 45)
    (separate : ∀ b ∈ decodeState B, pointOf (edge i).1 ∈ b → pointOf (edge i).2 ∉ b) :
    (occupied B).testBit (pairId (edge i).1 (edge i).2) = false := by
  apply fold_pair_absent B _ 0 (by simp)
  intro t ht
  cases bit : (pairMask t).testBit (pairId (edge i).1 (edge i).2) with
  | false => rfl
  | true =>
    have both := (pair_bit_correct ⟨t,valid t ht⟩ ⟨i,range⟩).mp bit
    have member : decodeBlock t ∈ decodeState B := by
      change decodeBlock t ∈ (B.map decodeBlock).toFinset
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,ht,rfl⟩)
    exact (separate _ member both.1 both.2).elim

end EFL11.Cyclic.Vertex
end

/- VertexAdmissible -/
section
/- A last vertex of minimum degree supplies a link allowed by the executable
catalog checker. Both the forbidden pairs and degree tests are necessary
consequences of the packing. -/
namespace EFL11.Cyclic.Vertex
open E19Star E19Enum EFL11.PaletteCheck

set_option maxRecDepth 100000 in
theorem admissible_link (n : Nat) (hn : n < 11) (P : Family) (active : on (n+1) P)
    (pack : packing P) (minimal : least (n+1) P (pointOf n)) (B : State)
    (valid : ∀ t ∈ B, t < 165) (par : decodeState B = avoid (pointOf n) P) :
    admissible n B (linkMask n P) = true := by
  classical
  simp only [admissible,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro i hi
    obtain ⟨il,ib,im⟩ := (link_spec _ _ _).mp hi
    have noPair : (occupied B).testBit (pairId (edge i).1 (edge i).2) = false := by
      apply pair_not_occupied valid il
      intro b hb x y
      rw [par] at hb
      obtain ⟨inside,without⟩ := Finset.mem_filter.mp hb
      have ne : b ≠ starBlock n i := by
        intro eq
        apply without
        simp [eq,starBlock]
      have linear := pack.2 b inside _ im ne
      have ord := edge_order ⟨i,il⟩
      change (edge i).1 < (edge i).2 ∧ (edge i).2 < 10 at ord
      have endpoints : pointOf (edge i).1 ≠ pointOf (edge i).2 := by
        intro eq
        have same := congrArg Fin.val eq
        simp only [point_value _ (show (edge i).1 < 11 by omega), point_value _ (show (edge i).2 < 11 by omega)] at same
        omega
      have two := two_points _ _ endpoints b (starBlock n i) x y (by simp [starBlock]) (by simp [starBlock])
      omega
    simp [fitsEdge,ib,noPair]
  · intro x inRange
    have lt := List.mem_range.mp inRange
    let v : Point := ⟨x,by omega⟩
    have vd : v.val=x := rfl
    have small := link_card_degree n hn P pack
    have min := minimal v (by dsimp [v]; omega)
    have add := degree_split P (pointOf n) v
    have old := old_degree_le B valid v
    rw [par] at old
    have star := new_degree_le n hn P active pack v (by simpa only [vd] using lt)
    simp only [vd] at old star
    omega

set_option maxRecDepth 100000 in
theorem matching_and_extension (n : Nat) (hn : n < 11) (P : Family) (active : on (n+1) P)
    (pack : packing P) (minimal : least (n+1) P (pointOf n)) (B : State)
    (valid : ∀ t ∈ B, t < 165) (par : decodeState B = avoid (pointOf n) P) :
    ∃ q : Nat, IsMatching q ∧ admissible n B q = true ∧ decodeState (E19Star.extend n B q) = P :=
  ⟨linkMask n P,link_matching n hn P pack,admissible_link n hn P active pack minimal B valid par,
    decode_extension n hn P active pack B par⟩
end EFL11.Cyclic.Vertex
end

/- VertexTop -/
section
/- Lift the computed last-vertex colors from the ten-point catalog to every
eleven-point partial Steiner triple system. -/
namespace EFL11.Cyclic.Vertex
theorem palette_of_vertex_tables (catalog : Nat → Family → Prop)
    (base : catalog 0 ∅)
    (step : ∀ n (hn : n < 10) (P : Family), on (n+1) P → packing P →
      least (n+1) P ⟨n,by omega⟩ → catalog n (avoid ⟨n,by omega⟩ P) →
      classified catalog (n+1) P)
    (top : ∀ P : Family, packing P → least 11 P 10 → catalog 10 (avoid 10 P) → hasPalette P)
    (P : Family) (pack : packing P) : hasPalette P := by
  have all : on 11 P := fun _ _ x _ => x.isLt
  obtain ⟨p,_,small,leastP⟩ := prepare_vertex 10 (by decide) P all
  let V := relabel p P
  have ok := packing_relabel p pack
  obtain ⟨q,qfix,qbase⟩ := classify_vertex catalog base step 10 (by decide)
    (avoid 10 V) small (packing_mono (Finset.filter_subset _ _) ok)
  have pivot : q 10 = 10 := qfix 10 (by decide)
  have leastQ : least 11 (relabel q V) 10 := by
    have eq := least_relabel leastP q (show fixes 11 q from fun x h => qfix x (by omega))
    simpa only [show (⟨10,by decide⟩ : Point) = 10 from rfl,pivot] using eq
  have parent : catalog 10 (avoid 10 (relabel q V)) := by
    rw [← pivot,relabel_avoid]
    exact qbase
  exact palette_pullback p P (palette_pullback q V (top _ (packing_relabel q ok) leastQ parent))
end EFL11.Cyclic.Vertex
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

/- VertexAtlas -/
section
/- Assemble the semantic vertex induction with a catalog of checked vertex
links. Decoding an explicit relabeling preserves both the packing and point colors. -/
namespace EFL11.Cyclic.Vertex
open E19Star E19Enum EFL11.PaletteCheck EFL11.CodeBridge

theorem extend_valid (n : Nat) (hn : n<11) (B : State) (old : ∀ t ∈ B,t<165)
    (q : Nat) (ok : admissible n B q = true) :
    ∀ t ∈ E19Star.extend n B q, t < 165 := by
  have fits : ∀ i ∈ pairsOf q, fitsEdge n B i = true := by
    simp only [admissible,Bool.and_eq_true,List.all_eq_true] at ok
    exact ok.1
  intro t ht
  rcases List.mem_append.mp ht with prior|fresh
  · exact old t prior
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp fresh
    have il := List.mem_range.mp (List.mem_filter.mp hi).1
    have ib := fits i hi
    simp only [fitsEdge,Bool.and_eq_true,decide_eq_true_eq] at ib
    exact (star_decode ⟨n,hn⟩ ⟨i,il⟩ ib.1).1

theorem finite_vertex_atlas (row : Nat → Nat → State → Prop)
    (empty : row 0 0 [])
    (stepTable : ∀ n, n<10 → ∀ a B, row n a B → ∀ q,
      IsMatching q → admissible n B q = true → ∃ labels k, permutationOK labels = true ∧
      (∀ x : Point, n+1≤x.val → label labels x.val = x.val) ∧
      row (n+1) k (orderedImage labels (E19Star.extend n B q)))
    (lastTable : ∀ a B, row 10 a B → ∀ q, IsMatching q → admissible 10 B q = true →
      hasPalette (decodeState (E19Star.extend 10 B q)))
    (P : Family) (packed : packing P) : hasPalette P := by
  let catalog (n : Nat) (S : Family) : Prop :=
    ∃ a B, row n a B ∧ (∀ t ∈ B, t < 165) ∧ decodeState B = S
  apply palette_of_vertex_tables catalog _ _ _ P packed
  · exact ⟨0,[],empty,by simp,rfl⟩
  · intro n small S onS ok leastS prev
    obtain ⟨a,B,listed,valid,decoded⟩ := prev
    have nlt : n<11 := by omega
    have point : pointOf n = (⟨n,nlt⟩ : Point) := Fin.ext (Nat.mod_eq_of_lt nlt)
    obtain ⟨q,matchQ,qualify,recon⟩ := matching_and_extension n nlt S onS ok
      (by simpa only [point] using leastS) B valid (by simpa only [point] using decoded)
    obtain ⟨labels,k,perm,tail,rowNext⟩ := stepTable n small a B listed q matchQ qualify
    obtain ⟨p,values⟩ := permutation_exists labels perm
    have tr := decode_list_image labels p values _ (extend_valid n nlt B valid q qualify)
    refine ⟨p,fun x hx => Fin.ext ((values x).trans (tail x hx)),k,_,rowNext,tr.1,?_⟩
    simpa only [recon] using tr.2
  · intro S ok leastS prev
    obtain ⟨a,B,listed,valid,decoded⟩ := prev
    have onS : on 11 S := fun _ _ x _ => x.isLt
    have point : pointOf 10 = (10 : Point) := rfl
    obtain ⟨q,matchQ,qualify,recon⟩ := matching_and_extension 10 (by decide) S onS ok
      (by simpa only [point] using leastS) B valid (by simpa only [point] using decoded)
    simpa only [recon] using lastTable a B listed q matchQ qualify

end EFL11.Cyclic.Vertex
end

/- StarGate -/
section
namespace E19Star

def foldOr (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | i::is => f i ||| foldOr f is

theorem foldOr_bit {f : Nat → Nat} {is : List Nat} {j : Nat} :
    (foldOr f is).testBit j = true ↔ ∃ i ∈ is, (f i).testBit j = true := by
  induction is with
  | nil => simp [foldOr]
  | cons i is ih => simp [foldOr, Nat.testBit_or, ih]

def allRows : Nat := (1 <<< 9496)-1

private theorem fullBit (n j : Nat) (h : j < n) : ((1 <<< n)-1 : Nat).testBit j = true := by
  rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one]
  exact decide_eq_true h

structure GateAt (col : Nat → Nat) (j q : Nat) : Prop where
  bound : q < 2^45
  live : j < 9496
  edgeBit : ∀ i < 45, (col i).testBit j = q.testBit i
  vertexBit : ∀ x < 10, (col (45 + x)).testBit j = matchedAt q x
  sizeBit : ∀ k < 6, (col (55 + k)).testBit j = decide ((pairsOf q).length = k)

variable {col : Nat → Nat} {j q n safe spare : Nat} {B : E19Enum.State}

def barred (col : Nat → Nat) (keep : Nat → Bool) : Nat :=
  foldOr (fun i => if keep i then 0 else col i) (List.range 45)

def badDegree (col : Nat → Nat) (d x : Nat) : Nat :=
  foldOr (fun k => if k ≤ d then 0 else if k = d + 1 then
    col (55 + k) &&& (allRows ^^^ col (45 + x)) else col (55 + k)) (List.range 6)

def eligibleWord (col : Nat → Nat) (n : Nat) (B : E19Enum.State) : Nat :=
  allRows ^^^ (barred col (fitsEdge n B) |||
    foldOr (fun x => badDegree col (oldDegree B x) x) (List.range n))

private theorem unbarred (a : GateAt col j q) (keep : Nat → Bool) :
    (barred col keep).testBit j = false ↔ ∀ i ∈ pairsOf q, keep i = true := by
  constructor
  · intro h i hi
    obtain ⟨ri, bi⟩ := List.mem_filter.mp hi
    cases hk : keep i with
    | true => rfl
    | false =>
      have here : (barred col keep).testBit j = true := foldOr_bit.mpr ⟨i,ri,by
        simp only [hk,Bool.false_eq_true,if_false]
        exact (a.edgeBit i (List.mem_range.mp ri)).trans bi⟩
      simp [h] at here
  · intro h
    cases e : (barred col keep).testBit j with
    | false => rfl
    | true =>
      obtain ⟨i,hi,e⟩ := foldOr_bit.mp e
      cases hk : keep i with
      | true => simp [hk] at e
      | false =>
        have qi : q.testBit i = true := by simpa [hk,a.edgeBit i (List.mem_range.mp hi)] using e
        have := h i (List.mem_filter.mpr ⟨hi,qi⟩)
        simp [hk] at this

theorem eligibleWord_at (a : GateAt col j q) (hn : n ≤ 10)
    (h : admissible n B q = true) : (eligibleWord col n B).testBit j = true := by
  obtain ⟨he,hd⟩ := Bool.and_eq_true_iff.mp h
  have hb := (unbarred a (fitsEdge n B)).mpr (List.all_eq_true.mp he)
  have live : allRows.testBit j = true := fullBit 9496 j a.live
  have deg : (foldOr (fun x => badDegree col (oldDegree B x) x) (List.range n)).testBit j = false := by
    cases e : (foldOr (fun x => badDegree col (oldDegree B x) x) (List.range n)).testBit j with
    | false => rfl
    | true =>
      obtain ⟨x,hx,hit⟩ := foldOr_bit.mp e
      have good := of_decide_eq_true (List.all_eq_true.mp hd x hx)
      obtain ⟨k,hk,b⟩ := foldOr_bit.mp hit
      have klt := List.mem_range.mp hk
      have xlt : x < 10 := Nat.lt_of_lt_of_le (List.mem_range.mp hx) hn
      have sz := a.sizeBit k klt
      by_cases low : k ≤ oldDegree B x
      · simp [low] at b
      · by_cases eq : k = oldDegree B x + 1
        · rw [if_neg low,if_pos eq,Nat.testBit_and,Nat.testBit_xor,live,a.vertexBit x xlt,sz] at b
          cases m : matchedAt q x <;> simp [m] at b good <;> omega
        · simp only [low,if_false,eq] at b
          have same : (pairsOf q).length = k := of_decide_eq_true (sz.symm.trans b)
          cases m : matchedAt q x <;> simp [m] at good <;> omega
  simp [eligibleWord,Nat.testBit_xor,Nat.testBit_or,live,hb,deg]

def collisions (col : Nat → Nat) (spare : Nat) : Nat :=
  let is := pairsOf spare
  foldOr (fun i => foldOr (fun k => if i < k then col i &&& col k else 0) is) is

def goodWord (col : Nat → Nat) (safe spare : Nat) : Nat :=
  allRows ^^^ (barred col (fun i => (safe ||| spare).testBit i) ||| collisions col spare)

private theorem cubeBit_lt (a : GateAt col j q) {i : Nat} (h : q.testBit i = true) : i < 45 := by
  apply Nat.lt_of_not_ge
  intro bad
  have le : 2^45 ≤ 2^i := Nat.pow_le_pow_right (by decide) bad
  simp [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a.bound le)] at h

private theorem atMostOne_of_unique {w : Nat}
    (h : ∀ i j, w.testBit i = true → w.testBit j = true → i = j) : atMostOne w = true := by
  by_cases wz : w = 0
  · simp [wz,atMostOne]
  obtain ⟨i,hi⟩ := Nat.exists_testBit_of_ne_zero wz
  have one : w = 2^i := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_two_pow]
    by_cases ik : i = k
    · simpa [ik] using hi
    · cases hk : w.testBit k with
      | false => simp [ik]
      | true => exact (ik (h i k hi hk)).elim
  unfold atMostOne
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [one,Nat.testBit_and,Nat.testBit_two_pow,Nat.testBit_two_pow_sub_one,Nat.zero_testBit]
  by_cases e : i = k <;> simp [e]

theorem goodWord_at (a : GateAt col j q) (h : (goodWord col safe spare).testBit j = true) :
    covers safe spare q = true := by
  have live : allRows.testBit j = true := fullBit 9496 j a.live
  simp only [goodWord,Nat.testBit_xor,Nat.testBit_or,live] at h
  have clear : (barred col (fun i => (safe ||| spare).testBit i)).testBit j = false ∧
      (collisions col spare).testBit j = false := by
    cases x : (barred col (fun i => (safe ||| spare).testBit i)).testBit j <;>
      cases y : (collisions col spare).testBit j <;> simp_all
  have allowed := (unbarred a _).mp clear.1
  have subset : q &&& (safe ||| spare) = q := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases qi : q.testBit i with
    | false => rfl
    | true =>
      exact allowed i (List.mem_filter.mpr ⟨List.mem_range.mpr (cubeBit_lt a qi),qi⟩)
  have exclude (i k : Nat) (h : i < k) (ai : (q &&& spare).testBit i = true)
      (ak : (q &&& spare).testBit k = true) : False := by
    rw [Nat.testBit_and,Bool.and_eq_true] at ai ak
    have ri := List.mem_range.mpr (cubeBit_lt a ai.1)
    have rk := List.mem_range.mpr (cubeBit_lt a ak.1)
    have x : (collisions col spare).testBit j = true := by
      apply foldOr_bit.mpr
      refine ⟨i,List.mem_filter.mpr ⟨ri,ai.2⟩,foldOr_bit.mpr ⟨k,List.mem_filter.mpr ⟨rk,ak.2⟩,?_⟩⟩
      simp [h,Nat.testBit_and,a.edgeBit i (List.mem_range.mp ri),a.edgeBit k (List.mem_range.mp rk),ai.1,ak.1]
    simp [clear.2] at x
  simp only [covers,subset,beq_self_eq_true]
  apply atMostOne_of_unique
  intro i k ai ak
  by_cases ik : i < k
  · exact (exclude i k ik ai ak).elim
  by_cases ki : k < i
  · exact (exclude k i ki ak ai).elim
  omega

end E19Star
end

/- StarStates -/
section
namespace E19Star.Data
open E19Enum
def t0 : Array Nat := #[1]
def t1 : Array Nat := #[1]
def t2 : Array Nat := #[1]
def t3 : Array Nat := #[0x20001]
def t4 : Array Nat := #[0x20001]
def t5 : Array Nat := #[0x5440402000001]
def t6 : Array Nat := #[0x2b06a2400015136000000a88080005b4000000020000000001]
def t7 : Array Nat := #[0x2b2a4846a302600015952423513000000b72f1b170c00005b948f02810000002b06a24000000016e522e04000000b6ac968100000000544d8000000000304a606000000016d59020000000000a88080000000005b4000000000000020000000000000001]
def t8 : Array Nat := #[0xc131a91a8200000060db948c41000000002b06a2400000000016e522e0400000000b6ac968100000000609d0b8240000000322dcb00800000001877358010000000000a89b0000000000006094c0c0000000002dab2040000000001916e00000000000000a8808000000000005b40000000000000002000000000000000001,0xb9b7b19e978f8500805654908d4604c000304f0b4a4866a1801825a524335140c00c3b6af9b970f0480005654908d44c000002e8dcbc8e5c300001786d593e2d0d0000bc36aca10582800060de148f4300c000306dcc6a484040000016e5e362e18000000b7291e0502000000645b564dc34000002f0dab2841600000187735f5104]
def t9 : Array Nat := #[0xc8b72c02000000000000000061dcd600400000000000000033706aa080000000000000001918b54040000000000000000c13a3001800000000000000066e0d4c0c00000000000000032310da00000000000000000001513600000000000000000000c129818000000000000000005b5640800000000000000000322dc0000000000000000000191700000000000000000000000a880800000000000000000005b400000000000000000000000200000000000000000000000001,0xc439b1a18c000000000000006462168e048000000000000033704be70220000000000000187745b420900000000000000cac3bcac0300000000000000609d550b818000000000000032b04f0b4080000000000000192836e550400000000000000c8c436a9820000000000000066e0dcd6c04000000000000032b04f0b402000000000000019587796d000000000000000000ac1a890000000000000000005b948b8100000000000000002dab25a04000000000000000182742e09,0xc8b6b3ac9c0200000000000064a0db954c4100000000000032506f8dcc606000000000001847959524703000000000000bc36b02ca10100000000000064a2dd1b98c000000000000033704e8b47200000000000001956e5e3e1500000000000000cac1299f0a80000000000000005b978d8b86000000000000002dca478140800000000000001916d59370d00000000000000bc36aca1058000000000000061dcd7d44100000000000000304c6a46a0800000000000001836e523104,0xc8c42c299b0880000000000062e09d14d1c38000000000003250edaaa961a000000000001837c7359470d000000000000cac43c2c1c8680000000000065609bd551c300000000000032310f8c07c12000000000001918b59523806000000000000cac43c29170300000000000064a2dd1b98c140000000000032b04f0b4aa08000000000001928378595504000000000000c3ba2f28a582000000000000649b98d60e41000000000000322dac8b47008000000000001837367593804,0xbc36b02ca113810000000000609d1694d208008000000000304f2debe60400400000000018279745a3020020000000000c8c5bab7322c00800000000064a0dc19d1c4c0000000000032310eace7c2600000000000001595242351300000000000000ba372f23970c0000000000005e1b564f8b434000000000002f0dab284160a0000000000018378523d0c03000000000000c1b731a92101000000000000646214cd8b8600000000000032316eac87a28000000000001928370674713,0xc441be39b1a2050000000000611e57968f4d824000000000306eadcbc905c12000000000191887c605a37060000000000c1be39aca3868300000000006220de19d4908140000000002f8dac8b47e5a0a0000000001888378755e51040000000000c5c13a30289c82000000000064a2dd164e4341000000000032316eab2a89006000000000188837c605347030000000000c8c43ab7b39801800000000061dd19160dc9c0c000000000306f0b2a49648060000000001928b746e632f02,0xc12d29219a8a06000000000061db57cdcb8782400000000032316dcc07262480000000001928b6e5f3830230000000000cac3bcad9b188f0000000000621d5bd9d1cbc7800000000030f08f2ce705e3c000000000195786d5e3d311a0000000000c23cba319e978d0000000000655cdbd8cf4c860000000000324e8dcb49660300000000001877c735f3f30180000000000c8c4299b17138c0000000000646216150f8dc48000000000304f0eabe7c602200000000019588786d5e3e0d,0xbe36b22d1f968f028000000064a0de19d64d84414000000031106f8e6c6c0a208000000018279635b5244350400000000c93a3731ac1f138200000000611cdbd917d1c640c000000030ef8e6beb69040040000000187847c735f480e0200000000c5bcba302ca38c00800000006462de58150f46004000000032316eadcc8b07000000000018b7360594335150000000000c5c13029a19a8a8000000000645d5b99160fc50000000000002b2a4846a302600000000000182785a5243350c,0xc945b6acaa219b918000000064a0de19d64fcd8540000000336e6deb278623e2a00000001918459543e37271200000000c8c42c2a1f1b93890000000064a2d7d551cd46448000000032516b2a88e6c3e220000000191887c5a523c370e00000000c441bc2f1a988907000000005e1d579690cf44438000000032310f8b0a67c6c1a00000001888373605147390c00000000c1bab72f23969205000000006220df1cd8d10b824000000030ef2e8b68462301200000001928b746e63583905,0xc8c23cb39f1b180c8a05800064611e59d48f4e068300c00031106f0c0a26c604e3c0400000184796f675e433d2d23000000c945b6afa99e9c118700000064621f1614cf8d8341800000306f0ceb2a4846a480a0000018779745e514b3c0d04000000c13c3aafa89f981201800000609d1c18d80dcb8900c0000031106f0c0a26c603c04000001887c5f53423e200a01000000c441bc33af221a8a80000000621f179690cdc80440000000324f8c6b67a6c3e220000000001736f633d2f1f0a01,0x60dcdc191512cf4bc8c8028040306e6e0c8a8967a5e401402000195796f6358423f2d1912]
def t10 : Array Nat := #[0xc8c5aa02000000000000000000609d1800c0000000000000000033706a60600000000000000000191886d00000000000000000000cb37b2020000000000000000006864dc000000000000000000003372cde000000000000000000000151360000000000000000000000c12981800000000000000000005b564080000000000000000000322dc00000000000000000000019170000000000000000000000000a88080000000000000000000005b4000000000000000000000000020000000000000000000000000001,0xcf4ac3aa82800000000000000067a5a2d581000000000000000034310eac6060000000000000001a1928756030000000000000000d0c8c42a81800000000000000067a2dd1780800000000000000033730e8b20400000000000000019c928371000000000000000000cdcb413780000000000000000000560d44800000000000000000002dca45c080000000000000000016d592d02000000000000000000c13a1704800000000000000000645b960100000000000000000030ee6b0020000000000000000019b835504,0xc439b1a18c00000000000000006462168e04800000000000000033704be7022000000000000000187745b42090000000000000000cac3bcac030000000000000000609d550b81800000000000000032b04f0b408000000000000000192836e55040000000000000000c8c436a982000000000000000066e0dcd6c0400000000000000032b04f0b40200000000000000019587796d000000000000000000cdbb2f9e88800000000000000065a2de5781800000000000000033706e6d00a000000000000000191886d6805,0xd0c943bb2d80800000000000006624621f16804000000000000033d2b1904aa02000000000000019287745c310100000000000000cac43c2e17808000000000000067262220df00000000000000003392516e8e200000000000000019c928371550000000000000000ce41b9ae1c8000000000000000005b978d8b8600000000000000002dca47814080000000000000001916d59370d0000000000000000bc36aca105800000000000000061dcd7d4410000000000000000304c6a46a080000000000000001836e523104,0xcdcc463d2c030000000000000066e3a0dcd541800000000000003372d04e2aa0c0000000000000192896852350600000000000000cb43bd36b3828000000000000066e4e39f58014000000000000033d2308f8b80a000000000000019e958785550500000000000000ce4c4441aa828000000000000064a3a1dd1541400000000000003392506e2aa0a000000000000017c7368593c0500000000000000cc48c43e2d020000000000000066e5a25fd800800000000000003432506f4b80200000000000001a19188755c01,0xcf42be342108800000000000006864a1d84e844000000000000033d2316c07222000000000000019c928b5f391100000000000000cac13ea99f068000000000000065a09e550f830000000000000032316f2b888120000000000000198827c633f0900000000000000cdcc3a2c9f848000000000000066e5a39e9801c000000000000033d2b18e6a20e0000000000000189785f553c0700000000000000ce4ac13fae03000000000000006864a1dd9701800000000000003432310eab80c00000000000001a19387755c06,0xcac1299f0a80000000000000006720dfd91146c000000000000032b1cf2c68434000000000000019e917c603f1a00000000000000cb423e32238c8000000000000066231f195206000000000000003372cfeca7e30000000000000019289785f3e1800000000000000c8c43fb01f0a0000000000000066e09fd80f850000000000000033d2d16ac7a24000000000000019b8e7465451100000000000000d0c943aaa2888000000000000066221e19d0c44000000000000033910eace8622000000000000019e8775674311,0xcac43c2917030000000000000064a2dd1b98c14000000000000032b04f0b4aa080000000000000192837859550400000000000000c3ba2f28a58200000000000000649b98d60e4100000000000000322dac8b470080000000000000183736759380400000000000000c8b6b3ac9c020000000000000064a0db954c410000000000000032506f8dcc6060000000000000184795952470300000000000000bc36b02ca1010000000000000064a2dd1b98c00000000000000033704e8b4720000000000000001956e5e3e1500,0xba372f23970c000000000000005e1b564f8b43400000000000002f0dab284160a000000000000018378523d0c0300000000000000c1b731a9210100000000000000646214cd8b860000000000000032316eac87a280000000000000192837067471300000000000000c8c42c299b088000000000000062e09d14d1c3800000000000003250edaaa961a00000000000001837c7359470d00000000000000cac43c2c1c868000000000000065609bd551c30000000000000032310f8c07c1200000000000001918b59523806,0xc8c63730aa240180000000000066e260df5cd84080000000000033d2b1904f0c2020000000000019287745c312a01000000000000cb494743bd368000000000000065a4a2dfdb98c00000000000003392516fee8b200000000000001968b7a6d6a4800000000000000cc48c437b39d0000000000000066e6231b594e4000000000000033d2308e2ce70000000000000019b968e7a603500000000000000cdcb38301e8b0000000000000066e59d56cf45800000000000003392506a8802a0000000000000001595242351300,0xce49473b37b3820000000000006624621f1695810000000000003372d1308fea808000000000001969287706a5404000000000000cdc741bab2aa0200000000000064a2dd1655530100000000000032316f2c0a2980800000000000184746e68644b04000000000000cdc13a342d9c8200000000000066e0dcda16ce4100000000000033706eacab67008000000000001928b746e683204000000000000cdc23a3734190200000000000065621e1b5a0c810000000000003392b10fedebc060000000000019c9888837c5303,0xd0c8c4baa8998300000000000065621e1b5a8c4180000000000033906f8e6b8620c000000000001938c746e673006000000000000cf4b45b6ab180300000000000067a5609f570b4180000000000033d2d04f8b85a0c000000000001a19188755c2d06000000000000cdcc463d2c16830000000000006726221d171541400000000000337271cfac0a20a0000000000019e91755a563f05000000000000c94743ba2a998280000000000064e31d1b99cc0140000000000033d2316eaac5c0a00000000000196928e7a6f6704,0xce45bcb028a18380000000000067a2de181450c1c000000000003250efee8b6620e000000000001827f785f3e0e07000000000000cb4945bfb7318300000000000067262220df178180000000000033d2b1904f0aa0c0000000000019c9883795b5406000000000000cf45bb2f28a60300000000000065631e9914514180000000000033730e0beb2740c0000000000019e968b58533a06000000000000cf4ac62f289d0300000000000067a5a2d7944e8180000000000032310ead4b4700c0000000000019b968975513306,0xcf423a3733a38580000000000064e31d1b9811c280000000000033d2308fab896120000000000019c9888745c4b09000000000000ce4942bfad258480000000000065a1e11f1910824000000000003392b10fec280120000000000019c92857f673e09000000000000cdcb44bfb01f0480000000000066e4e39f580f82400000000000339311106f864120000000000019c928e837c3009000000000000cdcc44ba38340380000000000066e5a2611fd501c000000000003372d1cf4c0a20e000000000001988b7963514307,0xcf48c23eae1c8680000000000067a5609f570e4340000000000033d2b0eecb8721a0000000000019c9888745c390d000000000000cf48c2bead9c8680000000000066e6225f560e434000000000003373118f4b0721a0000000000019b98898356390d000000000000ce4942bfad9c0680000000000067a462dd5c4c834000000000003312310deac961800000000000198837a7067470c000000000000c9c63a3733a3860000000000006463221f180d8300000000000032310eadeca961600000000000188837a75634b0b,0xcb45bd36b227068000000000006724a0dc1593834000000000003392506e2aa9c1a0000000000019c92856f554e0d000000000000cdcb44b6aaa70680000000000066e4e31d54538340000000000032d12f2dad4961a000000000001988c796d654b0d000000000000cc463d36b2258680000000000064a1dfdd16d2c3400000000000339250ae0ac961a0000000000019e918570564b0d000000000000ce4c4436ab258680000000000067a4611c5552c3400000000000339251ceca2961a0000000000019e95877161390d,0xcb44be36b2270780000000000066e5a25d545383c000000000003251d0ee8aa961e000000000001a184746e64470f000000000000cdcb39b7ac9e0780000000000067a5a09f16ce83c000000000003393116f2b0741e0000000000019891887c5a370f000000000000cf48c238aa258700000000000068611d1b98d20380000000000032516fee8b28e1c0000000000019b988c6d653a0e000000000000cf4b413e2e1d0700000000000066e4e0dfd70e038000000000003432512ecb4701c0000000000019c85756f644e0d,0xce4945bb35200a00000000000066e4e11fda10050000000000003392b10fec280280000000000019c958e76643d14000000000000cdcb44c2351d0a00000000000064e1e11fda12c4c000000000003312312e0d096260000000000019e918570684b13000000000000cc44c1be3424098000000000006564e39bda1204c0000000000032d1308fece8e260000000000019e968471674713000000000000cdcb44bab51f098000000000006564e39f590f84c000000000003392b1cecc87c260000000000019e87847c5f4211,0xcf4ab9ad9f169180000000000067a1dd1c19d10780000000000032d10f8b4a6883c0000000000019b8c6e6154431e000000000000cf43baadaa218f00000000000067a2de181450c780000000000032d2516feca8e380000000000019b937470603e19000000000000c8c5c4aa1b978c00000000000062e25e17d08b4600000000000032512f0be7c5a300000000000019b93846f6a4c16000000000000cf48c2b834258b00000000000067a462dd5a10058000000000003372708e2d498280000000000019b96847a6a4014,0xbc36b02ca11381000000000000609d1694d20800800000000000304f2debe6040040000000000018279745a302002000000000000c8c5bab7322c0080000000000064a0dc19d1c4c000000000000032310eace7c2600000000000001938e795f514c27000000000000cf48b8ad9c179380000000000064621d5a100b49c0000000000032d1ceadcce9246000000000001968b795e353323000000000000cf41baad9c181180000000000065a21f17900b48c0000000000032d16f2bc805a460000000000019e827c603e2d23,0xc441be39b1a205000000000000611e57968f4d82400000000000306eadcbc905c1200000000000191887c605a3706000000000000c1be39aca386830000000000006220de19d490814000000000002f8dac8b47e5a0a000000000001888378755e5104000000000000c5c13a30289c8200000000000064a2dd164e434100000000000032316eab2a8900600000000000188837c60534703000000000000c8c43ab7b3980180000000000061dd19160dc9c0c00000000000306f0b2a4964806000000000001928b746e632f02,0xc12d29219a8a0600000000000061db57cdcb878240000000000032316dcc0726248000000000001928b6e5f383023000000000000cac3bcad9b188f000000000000621d5bd9d1cbc780000000000030f08f2ce705e3c00000000000195786d5e3d311a000000000000c23cba319e978d000000000000655cdbd8cf4c86000000000000324e8dcb4966030000000000001877c735f3f3018000000000000c8c4299b17138c000000000000646216150f8dc4800000000000304f0eabe7c60220000000000019588786d5e3e0d,0xcdcb4238b5248a00000000000066e5a11e9a90050000000000003372d1308d474280000000000019b93846f6a4c13000000000000c9c441beb5258980000000000065a4a25bda92c4c000000000003373106e0d092260000000000019889837c684813000000000000cac9c737b42409800000000000662260df59d204c000000000003372d12ead47c260000000000019b938e75683e13000000000000cdcb473ab29f098000000000006564e39f590f84c00000000000002b2a4846a30260000000000000182785a5243350c,0xc943ba2e299e1880800000000066225f59d61208c0400000000033d06f0bca288380200000000019e87745e51441c010000000000cb494743be3d3680000000000066e62260df5cd6c0000000000033d2d1704f0c07200000000000196928e877c6536000000000000cc463a3733a49200000000000066e6225c1a0e87c0000000000033726eaded498380000000000019b98747068491c000000000000cdcb473ab29d0d00000000000067a4615c1a12c58000000000003430f08f2be842c0000000000019b9384716a4c1400,0xc441bfbc30189281800000000062e09fde180c4940c00000000032318dcc2a896480600000000019c928b7f746159020000000000cc4441bc32a92581000000000067a2de1d57d7108080000000003391cf2e8c0b4840400000000019e87847c5f5642020000000000cdc4c1beb9b099010000000000672622de5d164bc08000000000318f2e8ceb284420400000000019b9889837d735b010000000000cdc4c1beb9b0ad8080000000006622e25e5d18d600400000000031306fae6c6b68a02000000000187857a74685e3f01,0xc5c4bebab52f2381800000000064e3211fd9d4d1c0c00000000033d170afac0a68e0600000000019b968e756e6531030000000000cdcb44c23fa99881800000000066e5a25d5bda8c00c00000000033d1908f0ecce60060000000001938c887f746730030000000000cc46443d3a339801800000000065a4a39e9bd9cc00c0000000003372d1cf4dec06006000000000195938c887f5430030000000000cdcb44c23faa180180000000006561de5856ce0940c00000000030f08fee8c8624a0600000000018b827f7464312503,0xcf4ac63b37190682000000000063221fdcd9d0c2c100000000003372d12eab4a69c0600000000019387847f67534c030000000000c9c441bfb3a9a601800000000064e3a1df1814d300c0000000003271106fed0a6960600000000019e87847d61534b030000000000cf43c2beb029a581800000000064e3221fd7d4d2c0c0000000003311306facea690060000000001988b897d5f5348030000000000ce4ac2bfad29a40180000000006564e39f5694d200c0000000003392b1cecb4a690060000000001988b897d63524803,0xcdc23fb9ad191402000000000064a2dfdd164c8a01000000000033708fee8b2645008000000000187847976672f28040000000000c3c23e3b32179402000000000061e11f19149308410000000000306e6e0d0c896420800000000019e958c6e54450e040000000000c945ba3732a60682000000000067a5631b95514341000000000032b2718fea67e1a0800000000019588857d65390d040000000000cc45c13eb29c8682000000000067a5631b984e4341000000000033d2b18ecb2721a0800000000019e968b8256390d04,0xcb44c23fb39b8602800000000065a4a2de9715138100000000003392b10ecb8a89c0800000000019b9889745b564c040000000000cac442bfb2aa260200000000006564e21fd7151301000000000032718e8dcc6b096080000000001969287706a544b040000000000cb4945bfb2aa200200000000006724a2dfd855100100000000003392b10fec2a88008000000000195938c887f5433040000000000ce4ac442bfaa1982000000000066e5a2611fd50cc1000000000032516e8b2aa9c5008000000000195887f735a322804,0xc9c63a3730238503000000000065a4a1de9b59d701400000000031106f8e6d4c6880a000000000196877a6d675e40050000000000cac3bcb52c1b1282800000000065621e1a960d8941400000000032b10f0dad460420a00000000019e968771553320050000000000cdcc41b8aaa48782800000000066e620de955003c140000000003393106f2a87e1c0a00000000019e958c73563d0e050000000000cf4b45b9ab1e8702800000000065a2e09e9a8e430140000000003311704f4d072180a0000000001988c827a67390c05,0xce4c4441be39ae03000000000066e62260df5cd6c180000000003372d1ceadcbcb40c00000000019e918c756e6758060000000000cdc9c23fae2a260300000000006860dcdc191851c180000000003392b10feb8a88a0c00000000019c95887f615440060000000000cdcb39b7acab1e0300000000006462611f5694cd8180000000003372d1308fea8660c00000000019e968b8278552f060000000000ce4c4441be2f168300000000006462dd5b9a8c4941800000000033718dcc2a8863c0c0000000001938c746e67470c06,0xcc48c5bcb8b41803800000000065a4a39e9bd9cc01c0000000003392b1cf2dec2600e000000000195938c887f5430070000000000ce4ac442bfaa1803800000000066e5a2611fd50c01c00000000034322e0b4a690400e00000000019c847959524b1f070000000000cf423c2ca9258f83800000000064a2dfdd1651c381c0000000003372ce6deb07a1c0e000000000192877f745b4b0d070000000000c8c6443e301b0603800000000064621d5bd952c2c1c00000000031106f4eac696160e00000000019e84746e67470b07,0xcc48c43eae29a5838000000000672622dd16559201c0000000003392b1cecb2a8900e00000000019889837d675348070000000000cac9c73ead29a40380000000006725639d9694d201c00000000032b110afed0a68e0e000000000196928b7f5c5347070000000000cac9c73eb228a383800000000067a2e09e17d55101c00000000032d0f08f8c8a2840e00000000019b967370605a3d070000000000ce4ac73cb0aa1e83800000000066e6225f57d6cdc1c00000000032b271cfac8b46e0e00000000019c928e7c615a3707,0xcac743bcbb342485800000000065a4a3a1df159242c00000000032b271d0ef2d0741600000000019c928e837c53450a0000000000ce4442bfba33a10500000000006623221e9d19d08280000000003393110e8e2ce84140000000001988b897d795f420a0000000000cdcc44beb82fa105000000000066e6231e9c17d082800000000033d2d0ef8e6c07e14000000000196928b7f78653c0a0000000000cf4b43c23e39990500000000006260df5cd8d6d142400000000032708fadcbe7c6012000000000195938c887f635207,0xcf45c2bebab1a107800000000066e5a39e9bd81083c0000000003393116f2e2be841e00000000019b9689847f54420f0000000000cb45bcb0239a8f07800000000065a4a2de1c59538380000000003312316f2e2d0921c000000000196928e877c56490e0000000000cf4b43be39ac1f87000000000065a4a2dfdb98cf038000000000339311106e6aa961a00000000019891887a6d5c390d0000000000cb44bfb39f1b9006000000000065a25fd9d10dc683000000000032d2516f0e2d492160000000001928e877c7668490b,0xcdc7413a2d29a20a800000000067a5a2e09e181005400000000032718f8dabeb28e2600000000019891887c5a563c130000000000cb4943bfadaa1e09800000000062611e1917d2cd4480000000003251306f0b67262240000000001847876645f4b3d110000000000c945bb2faca39c88800000000064621f1d980f8c044000000000339251ce8dcce8a1e0000000001a18984797463450f0000000000cac6443fb9b1a28780000000006724a39f1b97d143c000000000339251d06f8a68a1e00000000019e87857d7567420f,0xcb4945bfbc32a00c000000000067a2dd57d4d1d006000000000031cf0eac8be927c300000000001987974635b493e180000000000ce473e3b322f9e8c000000000066e4df5d5a968f4600000000003372718fec0a87a3000000000019891887c5a3733180000000000cac43eb9ad27180c000000000064a2dd1b9a930c06000000000033730e6deb698603000000000019b98746e5b4c30180000000000cdc9beb8301f180c000000000066e4df5d56cf8c06000000000032b0efaa68a624830000000000193846f5f594c3716,0xcdcb44bfb01f168f000000000064631f1914914f46c000000000330f8e6c8b4867a3600000000019879746759473c1b0000000000cdcc39b7af9e990d800000000064631e5d99cf4bc6c00000000032318f8ecc87a5e36000000000198827974635b4b1a0000000000cdcb3d38352c210d000000000066e5a094cd8b8a8680000000003372718fec0a28632000000000198918b79716849180000000000cf4b3e38af2da38c000000000067a59d5c59d651c6000000000033d2cf8e2c0b28e3000000000019e958c7659554718,0xcb44bcb7b525978f000000000067221d9bda92cbc7800000000031d0ef4ead0965e3c0000000001968e796f67492f1e0000000000cb473d37b3a4178f000000000067239d9bd9d20bc7800000000031712faead48e5e3c0000000001968b89796a382f1e0000000000ce45c2bcb51c178f00000000006622e25e5a0e0bc78000000000339110afece705e3c0000000001968b897f64382f1e0000000000ce45c2bfb21c178f000000000066e6231e96ce0bc7800000000033d0f0aface885a3c00000000019e8b857d63442d1e,0xcdcc44bead1b190f000000000062e25e1d9a910c47800000000031910f0ecd488623c00000000018c887a746a44311e0000000000c6443fba32a2188f000000000063221fde18510c47800000000033d18f0e0c288623c00000000019c8e796f6144311e0000000000cdc4c23eb09c988f000000000067a1e11f584e4c4780000000003371d06f4c272623c00000000019e8c84786139311e0000000000cf43c2beb01c988f00000000006726221d170e4c4780000000003373112fab66c623c00000000019b988c7a5b36311e,0xcdc741bd30aaa60f000000000066e620de9715530780000000003371308fec2a8983c00000000019c8883756a544b1e0000000000c5c4bebcb52fa28f000000000067a3211f18d59147800000000032b1910fecaa88a3c00000000019b8c847f6554451e0000000000ce4ac43fae2a228f000000000067239e5855110f8780000000003371cf4c2b486723c00000000019c8e79615a44381e0000000000cf43ba3833a2198f000000000066e39e9bd850cc8780000000003371d06f4c270643c0000000001a188857a5f38321e,0xd0c8c43aae2a2490800000000064a3a1df59d49248400000000032b1910fec6a492420000000001938c887c5f5347200000000000d0c1b9b83223999000000000006220df1cda930c08000000000033706e6e0d49860400000000001918b796d6a4c30200000000000cf41b9b833a61810000000000066e3a09d15530c0800000000003371d06e6aa9860400000000001988b82786439311f0000000000cf45c13c301c988f800000000062e25e5d9a97d307800000000033d0f0af8c0ac983c00000000019e8b857860564c1e,0xcb4945bfae1c181280000000006562215fda11cb4940000000003312310face805a4a000000000196928b7f63402d250000000000cb44c23e31ab271200000000006564e31e16d59389000000000032b2718feb66e66460000000001958e7d6e654532230000000000cf4ac637309d1911800000000065631e9c1a914c08c00000000033d2b18e0c2746046000000000196928b7f65402d230000000000c94743be2fab249080000000006463221fd815124840000000003371904fec0a8924200000000019b8c847f5e544921,0xc9463fb3aca29c12800000000065639f5916914dc940000000003312318f2b670664a000000000196928e7c5a3733250000000000cac73eb732229892800000000066e6231cd58fcc4940000000003372d1ceaac7a624a00000000019287857c6a3a31250000000000cac3c2bcb51d189280000000006562215e1a8e8c494000000000343250ee0c274624a000000000198918b795c3a31250000000000cc48c43eae1c9892800000000065a4a2dfd70dcc4940000000003372d1ceaac7c604a00000000019588857f68383025,0xc13cb1ada9221a820000000000649d1b98d60f89c10000000000308e6dec8be8e32060000000001877c735f5b4820020000000000c3c23e39afa40701000000000062de5d181651c600400000000032316f2c0a87a30020000000001918b756e645838000000000000c5b9b02ca19a8a80000000000062e09814d0cd45400000000000322eadcc8b07e280000000000019c9588716139312a0000000000c8c43ab7b5249893800000000064a1dfdd16d24c49c000000000339250ae0d474624e0000000001928c7f635b453825,0xc8c22caa1f1b93890000000000646216150f8dc9c4800000000032516beaa8e6a32240000000001928b595447361f110000000000c8c43e2d291e1b8700000000006220de178d4c448380000000002f0eabcb4867a221c000000000191887c58533e360d0000000000c441b9b028a39c86000000000060dd5b9791cb4902800000000031106f8e6c6885c1200000000018779745b423118090000000000c945ba3731ac1c8280000000005f1b59168fcb4781400000000032506f0ceb26c220a000000000188837c7363605104,0xcc39b7afaca49f8b00000000006620db9795124fc5800000000033106e6b2a8927e2c000000000198826f5f53493f160000000000cc413a2d29a49f8b000000000066e59d5bd796cf4580000000003372ce6e0c0b47a2c00000000018b897875645f3c160000000000ce4945ba2caa9e0b00000000006462e25d59150f0580000000003231712f2c0a8782c00000000019c98888373674015000000000000b9b7b19e978f8500800000000064a2db565510cdc8c00000000032506f0ceb27e6c2a00000000019b736f593c311f15,0xc9c5bebcb52f9e8c008000000066e31e9d5a97cf46004000000033726fae0d4be7a3002000000019c8e7c76645f3d180100000000cdc9bebab52d1e8c008000000066e4e31d5a950f4600400000003372718fec0a87a3002000000019b968e7a60543d180100000000c8c23cae2a249f05808000000064621d5715124f82c04000000032d251d0ef8a4921402000000019b968e756e5e5a3a0000000000cb494743be32a91a80000000006724a2dd1c5a914640000000003392516fee8c28032000000000198746e5e5a493f1600,0xce423cba352d210e008000000066e59e9c18171086804000000033d2cf8dcc0b8843402000000019c957f6e615b421a0100000000cdcb3d38352c210d008000000066e5a39e98145086804000000034326f0e0c0b8863202000000019b988c7a585543190100000000cdc9c63fb028a18c808000000067a59f1b981711c6004000000032d1cf8f4c0b28e3002000000019e8c7c76605947180100000000cf4b3e38b02ca38c008000000065a4a2de971551c6004000000033d2d16e6b8aa8e30020000000195938c796a51471801,0xcdcb473d3aad210781000000006726209e5d16d2c3408000000032d2516f0e2ca9c16040000000196928b78716a490b0200000000cb4945bfbc2e248581000000006564e3221e1a8e82c0800000003391d04f2e8c0b49602000000019891887c716858490100000000cc48c5bcb8b42c24808000000067a5a2e09e171551004000000032d2516fef0cab08002000000019c9888837c735c320100000000c943ba2e299e1895008000000061e11e5d19d79387004000000033d06f0e0cebc883802000000019e877470675e441c01,0xcdc6423fb9afa487810000000066e6231cdc17d243c0800000003371908fee8bc921e04000000019b968e756f5e490f0200000000d0c441bd3ab1a28781000000006725621fdbd79143c0800000003392516fee8b28a1e04000000019e8b857d7363440f0200000000cc45c4beb9b221878100000000672622dcdc5910c3c0800000003311712faf2bc861e04000000019c988b79715e430f0200000000cdcc463d382f218781000000006622e25f5e57d083c0800000003393116f2e2be841e04000000019b988c7a705f420f02,0xcdcc3a38b2ada60f010000000066e15e9d5a96930780800000003371cf4eac2b4983c0400000001988b89795f564c1e0200000000ce473cba302d258f0100000000672220dd5a9512c7808000000033730e8e2d0b6923c04000000019b857d756a5a491e0200000000cdc73ebab0ad248f010000000066e5a39d56959247808000000031712faf2d4be8a3c04000000019e8b7d75635c451e0200000000cdc73ebab2ad228f010000000066e3211e9d179383c0800000003392b10ecdebc9c1e0400000001988b8979745e4c0f02,0xcdc73ebaafaca490810000000064a2dfde1a161248408000000032b10fef0d0b0924204000000019e8b78765e5c4c200200000000cf45c2bc2f2b2610010000000066e39f5cd8569248008000000033d16fae6c6b88a4004000000019b8e7a74685945200200000000c5c4bcbb342f270f810000000062e25e5d9a979307c0800000003311712f2bcac983e04000000019b988c735b56491f0200000000c5c4bebcb52f228f810000000062e25e5d9a97d307808000000033d16f0ecc0b8983c04000000019b857f74655b4c1e02,0xcb4945bd2e292711810000000064a2e15fda149248c08000000032b110afed0a49246040000000196928b7f5c5249230200000000c5c4bebab52f2291810000000067a2df5cd8171148c08000000033d16faeabcb88a460400000001928b7a7468594e210200000000cdc23d3a342ca71081000000006724a2dd16559388408000000031712fee6c6c0984204000000019e8b737163604c210200000000c5c4bfb9b22fa610810000000066e11f5cda96924840800000003371cfae6c0b4924204000000019b8e7d755e5a492102,0xcac9c6443c2b270701800000006562215fde19530380c000000032b110afef0d0921c060000000198918b797168490e0300000000cac6443fbc30a4870180000000662463221f15924380c000000032d251d0ef8ac921c06000000018378705e5c4b49090300000000c3ba382f2e25a484818000000066e11f5cd7d7138940800000003371908e8bcac9c4a04000000019b847f745e5c4c250200000000cdc2bfba2f2da612810000000066e61d1c5796d30940800000003370afee8c0b2984a04000000019588857d65524e2302,0xcac442bd31aaa71401800000006562215f58d5538940c000000032b1910ecc6aa9c4a06000000018b897d7563614e240300000000cac9c63c2dab271201800000006462e15f5955538900c000000032b0f0afacaaa9c480600000001918b897d61554e240300000000cac743bd30aaa61201800000006563a1df5855524900c000000032b110afacaaa9c460600000001958c887a61554e230300000000cb4945bfb2a8a011818000000065a4a2de98d7138540c00000003231910f8ecca9c1c0600000001958c887876654e0e03,0xce45ba37322c2215028000000065a09e1d59168fca814000000031712f0eac8be78540a0000000187847974675e4e1c0500000000c5c13cba3531a20e02800000006220df1cda98d107014000000031904f2e8d4c688360a000000018b8978756a5f48180500000000c5c4bcba3531a20c0280000000662462df59171245414000000032d0ef4dacebc802a0a0000000196928e877c653a0e0500000000ce4c413cb7afada582000000006260df5cd8d85452c10000000032718f2dabeb2704e0800000001938c786d5f594b1504,0xcdc741beb0aaa48f030000000062e25f5e5a97d14781800000003391d06f8c8ac8a3c0c000000019b8e837d6555451e0600000000c9c63e36afaca389830000000065621e1d9a969084418000000032516f0ecd4be7a220c000000019c8e837c7364450f0600000000ce4442bfba33a10783000000006623221e9d19d083c180000000339170afee8c8841e0c000000019b988c7a705f420f0600000000be39b8b0aca49e0683000000006260df5cd8d6d1424180000000339311106f8e6b8640a0000000196877a6d675e402d05,0xcac9c3bebcb52c200300000000662462df5e59561001800000003372d1ceadcbcb4740c000000019e958c82786155350600000000cac43c352d29211a83000000006564e3a1df5b590cc18000000032b271d0efaf2b0660c00000001918c7c766e6558310600000000ce4c4441be39ae16830000000066e62260df5cd6cb41800000003110afee8cebc984a0c000000018c887f74675e49210600000000c5c4bcbb352fa60f0300000000662260df1915930781800000003371d06f4c2aa983c0c000000018c887c766a5f491e06,0xcdcc3eb832ad210c038000000067261f1c5916908601c000000033d2afae6c6b87e300e000000019b987a7468593f180700000000cdcc3d3a342d9e8c038000000064a3a0de165492c541c00000003373112fabeb6842a0e000000019b988c7a5f5b42150700000000cdcc44c1beaf1c8703800000006564e3221fd8cd8281c000000032b271cf2ded0b2a40c0000000198918b797165584c0600000000cb4943be38b52c248300000000662462de5c5a1612418000000032d251d0ef8b0ac920c000000019c928b7f7461594006,0xcb494743be32a91a83800000006564e3221fd8d48d41c000000033d2ae6e2d0b08e360e000000019e9578716858421b0700000000cdcc3d37b42c210d838000000066209e5d18d6d2c681c000000033730f4e0d0b086320e000000019b987d70655843190700000000cdcc3d3a342c1f8c838000000067a55cdc5a16d1c601c000000033d2cf8e2bcb68e300e00000001938b7d756a5947180700000000cf4b3ab8b3aca38c038000000067a59f1c581651c601c000000032716faf2d4b286300e000000019e957871685b421807,0xcc43bcba33ae249e048000000067262220df1cd70c82400000003251712fee8c678641200000001928b897f785f3c320900000000ce4945bfba2c9e19048000000067a3211e1d99d08b8240000000339110afee8ce845c12000000019c9888747167422e0900000000cc45c4bebcafa117048000000066e6225f5c17d08b82400000003373118f4e0be845c1200000001928e877c61372e1f0900000000cf45bab8b1a1970f048000000067a2de1c5810cb878240000000337271ceaded0a6780e00000001988b897974685e3507,0xcac3bcb6b52f1f9c068000000064e31d1b99d611ce830000000032d1d0ef2ce847040180000000196878479674e42140c00000000cac3c2bcb51a9889060000000067a2de1c5810cb84830000000033d16eae2c6865c2616000000018b787165604843120a00000000cb4945bfbc32ac20048000000066e59e9c1a96108f82400000003372ce6e0c0b49c7a1200000001968e7c73645a443d0900000000ce4c3cb8b3ac219e848000000066231f1e991610cf424000000033930f8e2c8b0867a12000000018b897875645f4e3c09,0xc4c1bcb3af1f9c09078000000062611e1917d2cd4483c000000032516ecc6aa867a221e00000001918876605a4b37110f00000000ce4c4441be39ae1d070000000066e61cdbd7d64fce838000000032b2710ded0a678741c00000001928b78765f594e350e00000000d0c23c3b2f2d241a870000000068611e1d97d6520d43800000003251712e8d0a68a6a1c000000019b89837d73613f2d0e00000000cb494743bd36aaa5868000000066dfdd1b9796d10f834000000033704fee8b6a6887c1a0000000192877f745b534b3c0d,0xce4441be39b0271888800000006563a1de5d9a124bc44000000032d251d0ef8ca745e2200000001847876645f4b3d2a1100000000c945bb31aaa19e95088000000064a2de1d97cf4c8a84400000003373118bca878724a22000000019b988c5e553c38251100000000cdcb472caa249b1008800000006622de9a190f4d87c4400000003372d1ccaaa78703c22000000019b988c65553c381e1100000000cc443eb2ad259b0f088000000066e5a39cdbd8164e43c000000032d250efeb6a8786e1e0000000189837963603f38120f,0xcb4743bcb02a25a108800000006723a0de581512d08440000000339170af2d4bc867422000000019e8c84786761423a1100000000ce45c2bcb52fa11d08800000006623221f1957d08e84400000003391704fec8be88702200000001928b897d6a5f45371100000000cdc4c23eb52fa29b88800000006724a2dfd7d7114dc44000000032b1910f4c6c29c6c220000000196928b7a635c4e361100000000cac9c64431ab271b08800000006563221fd8d8524d844000000032d2516f4d4c6806c220000000195938c887f63363311,0xcdcb472f2aa21a8c8a000000006726209d1c191692c4c000000033110facab0966a3e260000000198897c685848351f1300000000cdcb472f2aa21a8d098000000068646156554fce090480000000343230ab4aa7e6e48240000000198897c68584835231200000000cc45bd342c241a91890000000064615fd91692cdc6c48000000033118f2caa89678322400000001988c79655f4b35191200000000ce4ac730aa241a8c890000000066e5a39955110d46448000000031910f8eccabe9c8422000000019c88837f60544b4211,0xcdcb44c2352a211a8b0000000067a5a2dd5b98cf0cc5800000003432310eadeca8a5c2c00000001988b89797468422e1600000000cdcc44ba383421170b000000006725639e5bd8508b858000000032d251d0ef8ca6c5c2c0000000198736f645f4b3d1b1600000000cc3c36b22fa59e8d8b0000000066e61cdbd7cf4c86c5800000003372706fadcc0b89c2a0000000196928b787165584e1500000000cf4b45c13c302b200a8000000067a563209e184d4c854000000033d2d1704f0c0805a2a000000019c988883735c554b14,0xcac9c63cb528a39e0b0000000067a462dd5a16100dc580000000339251cf8c2b4786e2c000000019b93846f68594e361600000000cdc9c237b52ca61b0b0000000067a4611f1a16500d858000000033d2d08f0ceb87a6c2c000000019c92857c6a5a3d361600000000ce4ac2bcb52d1e9b0b000000006724a39f18568f4d85800000003392b1cf2c2b47a6c2c0000000198918b7965584c351600000000cc48c5bcb42c249a8b000000006726221d19d7108d45800000003372d12ead4b4846a2c000000019c958e79615a423516,0xcdbebab52d229e928c00000000685e5d9817124f88c600000000342f2e2cac08a7c4630000000019c9882796f5f5b4b1600000000ce423e39afae271e8b0000000067249f1b57d7138f458000000034324f0e0beb88a7a2c000000019e8c7875615b433d1600000000cf463e39b0ada19e8b000000006724a39f185450cf458000000033726eaded0b29c782c000000019b93756f6a594c3c1600000000cf45bc3ab0aca61e0b0000000067a55e1c1856530f058000000033d18f8e6c2b68e782c000000019e968b735c55473c16,0xcdc4c1bfb9b422990d8000000067a561dcdc5a114c86c000000033d2b0efae6c2806436000000019587857d796a492f1b00000000cb4943be38b524978d800000006564e1df5e5a900bc6c0000000342f4e8c8b88a7a40340000000196847864524b352a1900000000cb423c33a9241a950c8000000066dfdbd81713108846400000003312316f2e2d09264300000000198918b7d796540321800000000cb4945bfbc32a0190c0000000064621c5854d24d8b8600000000336faeacab48a7a5430000000019b7d756a59453e2518,0xcdcb3d3ab52d21200d8000000067255e5c5a97914f86c000000033718f4ead4be8a7a3600000001918c7c7a64614e3c1b00000000c9463e3b3531a49e0d8000000066245f5e59d7124f06c00000003312318f4dace906636000000019e87857d736744331b00000000cf4b43b9b8b3a2198d8000000067a1e15f5d59d08cc6c000000033d2d0eeae2ce846636000000019e96877c716042331b00000000cdcb44bfb7b021198d8000000066e4e31fdd180f4cc6c00000003312318f8f4c8786636000000019b9889837d5e39331b,0xc9c6423a372b25981180000000685cdbd7d651cf09084000000031910fef0cec292883e00000001928e877c766849321f00000000c945c4bfbc3422990f8000000067211e5d1a9692d08700000000330f0e0c8b496843e38000000019e7870605a4b421f1c00000000cc45c13c321c988f8e0000000067a2e09e180e4c47c70000000031306faf2cec29c8436000000019c837976675c4e421b00000000ce41be3b322e27210d8000000067a1df1d9817131086c00000003370af4ead4b4988436000000019e877c76686042401b,0xcb4943be36b2a01915000000006724a2dd1c584f4c8a8000000032d250ef8e2ca786454000000019593877d795c3c322a00000000c8c6443e3b32a217150000000063a09e1d5917cf8e89c00000003251d06f0b2a498724e000000019692877f5b543c372700000000c4c23fbc322f9f1b13800000006463221e9d5a914c49c000000031908f2e8cebc9c7a460000000196847c73645a4e3d2300000000cb473e39b22d221e91800000006564e21bda14cf0e88c000000033d06eadccebc7e704600000001928b89746853453523,0xc23cb7b3af219e96918000000064a2db57d4cf4e08c38000000032310f8b0a67c6c1a0c0000000183786759524235240500000000c3bcba2f28a59e068200000000609e1d57d44fcc0900c0000000304e8e0c6c06e5c480600000001888378605136301e0200000000c43e2fa9a11f100500800000006220de19d7910d454000000000310f8bcb4866e40220000000001927c635b3d361f110000000000ce4abcb8af2da29f150000000065a1de9d591712cf0a8000000032d0ef4eaceb89078540000000196877c7a605c483c2a,0xce4c45bcafae211a8b0000000066e5a25d5a96908d45800000003392b1cf2c2b4846a2c000000019b9689846a5442351600000000cc41b9acaa249f938b0000000066209d1694d24fc9c58000000033916eac8a284803e2c000000019b937068603e37181600000000cdcb3832b01f1b8c0b0000000066e4dd5a16cf8dc605800000003372ceacab67c6e302c0000000195938868553e37181600000000cdc9c1beb7302e270a8000000065a4a2de1c5956138540000000339311106e6b8aa962800000001918b7968603d3a1c1200,0xcf4b45b9ae2aa39e0b000000006724a2db5a97cf4e45800000003392516e8d4b07a722c000000019c928b746a593c391600000000cdc9c237b42ca71b0b0000000066e4e11bda96530d85800000003373106e0d0b2926c2c0000000198918b7965584c351600000000cc48c5bcb42c249a8b0000000067a1e11f1a17914d458000000033d1908f0cec2846a2c000000019c88857c6a5f42351600000000ce45c2bcb52fa11a8b000000006623221f1957d08d45800000003393110e8ceb8846a2c000000019c98887c5f5c42351600,0xcdcb3ab7af2da71e8b0000000066e4dd1c1816938f45800000003372ce6e0c0b49c7a2c000000019c98796d5f5b4b3d1600000000cf463c3ab0ada19e8b0000000067a31f1cd856d0cf45800000003372718ead4a2867a2c000000019b93756f68594e3c1600000000cdc9bab7b52ca61e0b0000000067a2de1d5856530f058000000033d2af0e0c2b298782c000000019688756f6a63493c1600000000cb45bab73531a49e0b0000000068621d5bd8d8524f058000000033930e8e0ceb290782c000000019e8c7c73615b473c1600,0xcac2bd382ca9239992018000006563a1de5d9a124bc24080000032b271d0ef2d0745e12040000019c95857f5a372f240902000000c8c442be3d3430270d008000006563a1de5d9a124bc2804000003393104f2debeb69674000000018e827875645f4b3a1a00000000cc413c38322fa59d0d0000000066209e5d18d6d2ce86800000003393104f2debeb6962c00000001a18784735f5548401600000000d0c3c23a2f2aa4200b0000000066e623209d19554fc5800000003392b1cf2c2a2847c2c000000019b93756f5f5b4e3d1600,0xc8c5c4bcbb343027088280000066df5cdc17d6538f038140000032310faeab4a69c781c0a00000195938e87796d683a0e05000000ce4c4441be39ae1d070280000067262220df1cd70c82414000003393104f2debeb6ac960800000193796f67595243402804000000cdc23fb9b7afac991402000000625e5d9bd9d790cb8a010000003250f0afee8cab6984e080000019188857c7a68604e1a04000000ce4c413cb7afada58b02000000645f1d9b9916930f02c1000000322f2ecdeceb29878160800000195857a6f685952472403,0xc8c5c4bebcb0a8a7100280000067a462dd9b9a155107014000003372718e8dcc0ac9c360a0000019b938c756e5f564e1b05000000cdcc44c1b9b42a9f8b0280000065a4a1de9b59d71385414000003392516ecdcbeb89c2a0a0000019287857a74685b4e1505000000cdcb44c239ad2b270a8280000067a462dd9b9a181005414000003392516ecdcd4be802a0a000001a1938883786056401505000000cf4b45c13c302b200a8280000066e62260dcda16ce854140000032b1910f0d4a478602a0a000001958c88786a5836301505,0xce4c45bcb6afac9d078300000067a4631d5b99d60e83c1800000339311106f8bca2741e0c000001938c746e6758473a0c06000000ce4441be3b352f200483000000662220df1e9a179002418000003373106f4e0d0bc80120c0000019593877d796a58400906000000cc48c5bebcb2ac20048300000065a4a2dfde1956100241800000337271d06fadcc066120c00000195938e877d7958330906000000c9c63a3733ac1d18120280000066e4e31d1b96d59388014000003231712f2ecd0a29c400a000001918c887c7665514e2005,0xd0c23c3b2faca41a870380000062dfde1b58165210c341c0000031704fef0c0a290861a0e00000191887c6d6a53443e0d07000000c943bfba2da9a59e06838000006564e21bd8d615930dc18000003251712e8c6c2a2986e0c0000019c928b7f5f5c53453506000000cac9c6443fb1a91a998300000064a2e25fdd1a14d14b818000003371308fee8d0a68a5c0c000001958c887f786552452e06000000cb4945bfbc32ac20168300000064611e5a96550f8d8a018000003231910ead4a67862280c000001918c84796a5936311406,0xcf48c63b3733a2198d8480000067a3209f1d98d10cc6c240000033d2d04f8e2c6886636120000019e96877c715e44331b09000000cdcb44bfb7af22198d8480000067a4631f1d96510cc6c24000003372718fee8b2886636120000019b9889837d5e39331b09000000cf4ac13c38b422990d8480000067a561dcdc5a114c86c240000032b1904fef0ca8a6436120000019e95877d735c45321b09000000cdcc41beb9b2a0190d8480000065a4a2dfde17124c860240000032d250efeceb0a67e700e000001a18478765e5a48350e07,0xd0c3bcbb2fae24a20d8480000066e59fdbd797125106c24000003230afaf2d4b492883612000001a1917971615a49441b09000000cdc2bfba342ca4a20d8480000066e31fdd1856525106c240000032d04f8f4d4c68880361200000196877c7a6a5e44401b09000000cf43be3b342f22200d8480000067a45f1d9a16511006c240000033726fee8d0b2888036120000019e8c8278766744331b09000000cf43c2beb9b3a2198d8480000067a5a09e1c59d10cc6c240000033d2d0ee6e2ce886636120000019e91857d6e6744331b09,0xcac63b383531a49e120480000067a59cdc181692cf48c240000032d04f8f4d4b4908040120000019c827c766a5a48402009000000ce41be3b352ca420100480000065a1df1e9a96121008024000003372d04fedeca80644012000001918b857d79654e2e2009000000c8c6443e3b32a71710048000006462e25f5e58538b880240000032716faf2beb28e8838120000019c847f6f675e48431c09000000d0c1bcb8b1b0a4a20d8480000061e15f5e5a97d25106c24000003370afeded0bc92883612000001a1837976635c49441b09,0xc8c63e3d302ca29f95048000006561df5e5956114fca824000003391106f8e6c2806454120000019c92837c6e6140322a09000000ce4945ba3730a0191504800000672220df1d97900c8a824000003392b10ecdebc806454120000019593877d795840322a09000000ce423cba2f2e271f138480000065a21e1d5956138f89c24000003271cf0eac8b4867a4e1200000196928b7f785c3c322509000000c9c5bebab1ae271e120480000065a2de9d58d7138f090240000032b26fae0c6b89c784812000001958976706a634c3c2409,0xcf4b4239ad2aa59e8a0600000064a2e15fde1a0d8c894280000032b110afef0d06c644a14000001958c887f78613632250a000000ce4441bab52a25a10b050000006564e3a1df590d8cc542800000325170afef0d0926424140000019588857f78684932120a000000cac6443fbc30a499090500000065a4a3a1df194e8c848280000032d04f8f4c6b6888054120000019b967a6f5e5b44402a09000000cdcb3d382f2d2220150480000064a0df1e9a16514fca8240000033706f4ead0b28a7e5412000001918c7a756759453f2a09,0xcac3c2bcb2a91f9c150680000066dfdd1b9796d10f894340000033704fee8b6a6887c4a1a0000019b83756e6a5e3f38250d000000cac3bcb6b52f1f9c128680000064621d5bda9612cdc9434000003391d06eabca2966e481a0000019b98827a745b3e30150d000000ce4c413cb7afada59d0600000066e4e31d5b97d6d38e030000003372d04f4e0c0b49c70180000019692877a7067584e380c000000cdcb413ab7b51b988d8600000065a4a1df1b5a8dcc46c300000033704f4e0d4be887c28180000019e967370605a4b3d140c,0xcf4ac63c2f28a29f8b0700000066e6209e9c17cf8c050380000032b1910f0ecca9c5e221c00000195938c8878564e2f110e000000d0c944c1bc30aa9f9d06800000662462de9b5917130e4340000033d2b04f0e2c2b698721a00000195938878716a584c390d000000cac9c743b6b22b261c8680000067a561df5cd856d00e434000003392b04f2e2c2b69c701a00000195938e87796d564c320d000000cb494743be36b29d19068000006864e1e11e5d170e8c83400000339311704f2e8b874641a0000019588857865523e392a0d,0xc6423c3b322fa59e8f088000006726209d1c191692cdc3c000003311306f2c6a47e704e1e000001a182747063603e37240f000000cf413a38302d259b918780000067a5a2de1b57900c8543c0000033d2d1704f0a480642a1e000001938c887c5f534744110f000000ce4441be39b02718888780000064e3211d1b9592cc08c38000003432312eab4a67e74421c0000019e958c785e513f3a210e000000cf4b45bc2f28a21d0e0700000065a4a2de1c59538b460380000033d2d16f0bca288802c1c000001a19189755a53453f160e,0xc5c4bcbb34302721918880000064a2e25f5a97d14e48c440000032b2710fab4a4786e46220000019e8c7c735f59473c2111000000c5c4bebcb52fa3a2900880000063221f1d9a98d250c8044000003271910f8d4be8e744022000001938c887c6a63433a2011000000c743bcbb33b2a6220f8880000062e25e5d9a98d31107c440000031910f8ecd4c692883e22000001928e877667654c391f11000000c945c2bd3531a61c8f8880000064a2e25d9a98d30e47c44000003251d0ef4cec298723e22000001928b897d6a6345391f11,0xc8c4c23e3b3432271f0980000067a09d1c1a1812cc0684c000003391d06f2cebc88703224000001928b897d636143392a11000000c5c4bcbb352fa3a2140880000064a2e15e9a98d0ce4a044000003251712ecd4c6867250220000018e877976686049432711000000c94743bb342aa4a1938880000064e3a1dd5a1910ce89c44000003271d0ef2d0c086744e220000019188857a68604e382711000000c8c4c23fb432229c138880000064e3211f18d5938bc90440000032d1308f8c6ac9c5e4822000001968b897563564e2f2411,0xc7413c3ab22fa596928d00000066209e5d18d6d2cb494680000032b0afaf2d4c6927e3c34000001918871615349362e2718000000cdcc44b9b42aa19f8d0b0000006724a15b9a9692ce87c54000003373112e6d0b67c743e2a0000019c92856e6a5f4b3a1a15000000cdcc44b9b42da19d0d0a80000066e6209c5a1550cfc9450000003373104e2d0b686724a2800000196887a6d6a634b402014000000cdcc4138b42aa4a18d8a0000006864625d5915914f86c5000000339250adcd4be967436280000019287857a6a5f4c391b14,0xcb473cb7b1b0249b171380000064a260dfde1856d30b49c0000032d1cf0eac8b492785a4e000001958e82766f6864493923000000c944c1be3b342da71b9180000067a5a11cdbd9d64e4cc8c0000034304e8e0c6c07c6e4842000001a1736f5f59473c2d2421000000cb443d36b3ae271c119000000067a0de1c19d65493110780000032d1712f2dac6c09c703c0000019c8b7f746e645844311e000000cc48bd36acaaa420178d80000065615f5e5a97924f88c6c00000339250adcceac9c703e360000019b8271615349362e1f1b,0xc945c2beb531a49c8f8880000064a3a1df59d8524e47c44000003251d0efaceca8a723e22000001928b897d6a6345391f1100000000cabcb7b1ac211f968c8900000064611e59cf8d8c064502c0000032308f2cea47a7034180600000188837860513630271e02000000cdcb3d382f2e221f16950000006624631e9c19160e0cc9c0000032d251d0ef4b0aa70664e00000189847f78645f3e363327000000cb4943bd36ae2aa718938000006463221e9d5854538c49c000003393104e8e0c8b874624e00000196928978706a583a3127,0xcac7413b37b432249c9180000064a260df1d9a16d38dc8c0000032d1712f2dac6c09c703c0000018c847c73645f4e3d2316000000c6423cba33af271e918b00000065a11e5bd9d7938f48c580000032d08f8e6c8b49c7a462c000001968e796f675e443d2316000000cb473e39b22d221e918b0000006864625d5915914f86c50000003250f0af4d4be987236280000019189847c7668644e3e13000000c8c6443fb2b0229c138880000063a1df1d9a19125107c440000031910f8ecd4c692883e220000018c887f78676149441f1100,0xc8c5bebcb6b02ca718928180006462df5d5b9916138c4940c00032d16fef0dac0b290624a06000198918b7d6d5955483125030000cc48c5beb72c2aa4189281800065a1e11f1cda94520c4940c00032d1704fef0c0a290624a060001968e82796f6765524744020000cf413a38302d29a5a2918100006463221fd958114e09c240800032d1cf8c8b0ac8e884a3402000198918c7c5856493f240d010000cac63fbc32ac229f9206808000662462df5e56124c870340400032d2516fef0b09264381a020001958c7f78655848451b0d01,0xce494741b730aa9d189382000064a1e15fdd1956d30b49c100003251306fef0c2b6985a4e08000191898479766a5a4c2d27040000c9c3c23ebcb52fa0169382000066e5a25d5bda978fce83410000337311904e8caaa7e741a0800019e968b8278605640390d040000c8c6443e3b32b0271a8682000067a5a1e11f1cd5900c834100003372d1d04eadeca74641a08000196928e877c6d653a320d040000cf4b43c23e39ae1d1906820000645f1d9b9916930f0a82c10000322f2ecdeceb298785416080001988378706759524c482503,0xc9c743bebab228a1999382000064e3221fde181450ccc9c100003393110e6e2beaa7c664e0800019c928e766e5f553e3327040000ce4c443a38af2a9f19938200006726221cdbd7d5900c89c10000339251ce8dcc2b474644e0800019c928e836e61543a3227040000ce4941bb372e2aa7189382000064e220df5d5714d38c49c100003392506ece0b8a69c624e0800019188857d7565514e3127040000c8c6443d3ab0a8a718938200006463221e9d5a94514c49c1000032d1d04f2decac074624e080001938c8479746a593a312704,0xcb4743bcb3a8a11c100603800066e5a09d5bda8dcc46c301c00033704f4e0d4be887c28180e00019e967370605a4b3d140c070000cf464239afaaa59e8a0603800067a5a11cd69552cf450301c00032d1cf8e6c8b4887a46120e00019e918b766e685544400c050000cf48c5bb373430201c8602800067a5a1e11cd9d5900e430140003251306f8ecd0b69c6e180a00019b93837571685b4e370c050000cf48c5c2bab7341d190602800063221e1d9958145390c9c100003251d06f4c2b2a898724e080001938c84795f59564e382704,0xc943c2bfba32ada59b9405800064a1e15fdd1956d30dc9c2c0003250f0af4e8e0d498604e160001928e83766e68554b49230b0000cc45c13a38b2aaa624118580006563a09e9bda15521148c2c00032b1904f4e0d4a8908a461600018b857f746e68644944230b0000cac442bd37b42aa721118580006723a09d5bd917d2cdc842800032d1712f2dad4a88e883c14000198917a6f64583d36331c090000cc43bd3a322c211a998e0480006722dfdd1b9916110c4781c0003373104f4e0be7c60281c0e00019b98827a745b3e30150d07,0xc8c2bd3ab52d259e969412000064a15f1e9a16d0cf4b4a88c0003110afee8ceca7c6e5e464000019587857d79655b4e36311e0000ce4741bcb02a1e9b19938f000067a09d5bd8d6d2cdcbc7c700003312312f8dac8b4986e5e3600019e8c7c7363584535321f190000c9c73cb7b1b0259b170f8c800066e59fdcdbd816524fcc46000033d18f8e6beb28a6a6446300001988b89735f5548382e23180000cc44ba38322d25a116918c000067a3211f1cd8d85450cf458000323110af8f4d4b4986c401800019188857c7a6a5a4c44120c,0xc943c2be3d342da71b0f86010064a1e15fdd1956d2cdca02c0803250f0afee8cab6986e4e16040198837c7371655b4c48230b0200cac2bfb9b7b2ada6241185810065a21fdcdbd9d95611d107004034306e6e0c0b2a88e8a48380201a18373706059544845231c0100ce443fba33ac29a21f0f0e008067239e5d179695910f49c600403391cf8e6c0b4ac867a483002019c8e82756f67534843210a0100c4bebab52f2d219f9b908880000060dcdc191512cf4bc8028040003250afef0d0b6867a5a4e4a0001958e827a5a554538302824,0xcdc4bebab52f2d219f9b9088800060dcdc191512cf4bc8c802804033d2d08f0b4a4846a644e322c0198897c5f5b53483e3623181600cac9c43eb1ae2aa71f1b0c09806723a09e5d181692ce8c0844403372d1cdab2a87c6e5e3c2a1e019188857c7a5a524c4430110f00cac442bfbc32ad2926211a870066e5a09e9d5a968fce0c0442c032310f8f4dac2b498886038120198877a746458423533271c0900cc43bd3a382f2e241e1687038064a2e25d1a1614d14d48c5818032716f2e8e2d0c09c7a4614060195857a70645a524e47281e02,0x19c8e82756f6753484333210a01]
def packets : Nat → Array Nat
  | 0 => t0
  | 1 => t1
  | 2 => t2
  | 3 => t3
  | 4 => t4
  | 5 => t5
  | 6 => t6
  | 7 => t7
  | 8 => t8
  | 9 => t9
  | 10 => t10
  | _ => #[]
def stateWidth (n : Nat) : Nat := #[1,1,1,9,9,17,33,57,65,97,105][n]?.getD 1
def stateCount (n : Nat) : Nat := #[1,1,1,2,2,3,6,14,32,163,1681][n]?.getD 0
def stateAt (n j : Nat) : State :=
  let width := stateWidth n
  let page := (packets n)[j / 16]?.getD 0
  let w := (page >>> ((j % 16)*width)) % 2^width
  (List.range (w.log2 / 8)).map (fun i => (w >>> (8*i))%256)

def table (n : Nat) : Array State :=
  ((List.range (stateCount n)).map (stateAt n)).toArray

end E19Star.Data
end

/- StarArcWords -/
section
namespace E19Star.Data
def a0 : Array Nat := #[0x4000]
def a1 : Array Nat := #[0x8000]
def a2 : Array Nat := #[0x1128f00000]
def a3 : Array Nat := #[0x100000,0x104000]
def a4 : Array Nat := #[0x800000,0x1bd2069da0f9384074004000]
def a5 : Array Nat := #[0x8000000,0x6b240260004000,0x321550614f89984914e6c5061a7113c133219817e424c000]
def a6 : Array Nat := #[0x80000000,0x80004000,0x6402ab16481153309092a068829516d1058a26620e943e4378a83006f4504d0e04a0743f008000,0x65a4ab1636a945b403b28300fee40198daca00d30d8c000,0x60374bd64c66162c7735272d29f84cc1e8148270da5d034823b8998fd170601e83000d31a18000,0x16996a99522fc52c25f389be42a6d3306e9e0c01377b16d248b607435724000]
def a7 : Array Nat := #[0x800000000,0x800004000,0x312b0464a27420834e4d1c101cc005e2010000ec4009001c08005362408000,0x666e880052a3c0c000,0xba65a592873964ac58e75c940d1d50d269c4cada469c982648b69307c90f92674d217e00b3a41800131481d0053a902000a152005366614000,0xaa3aa59285fb142660b9fea40d1775d469c17f2a469c952140999031ea0f92099d417e0083a4180015f40268005e901980a5d0026168118000,0x2911c864a275e1234e4d57241cc3196481012fbc80092740100052ab71c000,0x1201fbb5e928ff766a268764c94104cdd7f89405baca1334f258b0c3fee81f187fc50343179b9a8462f3134e08266234e100fc45b4947f88301280b102006a06400535bc2c000,0x19c13baec128bb75ab20ff5cb162d75dd4b059b3ba67491d724cc26c5ac8da455f5d04e4c39ba07c3442f40d0d3a2e75c47935cd529769b1a843c52f34e273b5e2da4e09c43e4945d88398263f2006a427de005367230000,0x312a1064a2741a034e4bd4401cc99408010074fd0009246a200052d9034000,0x61e1bebc24094ed7609418e2e28e9c3b5ab1571f2b1644497d1264b41da238befbc42d21d17681f3a4ee50349be3d88c90933c0fba62d721f24d33ec30631afc85f89b3b907324b972005346e4c000,0x2f71fc65d0641eac9443d3f1200254faa0691033c3c109886a69c3f2cf0b241eb9a9478eba381a71cc670074075750000,0x188d1eac59117fd4cc09ad7a00d2ef268000,0xad2578000]
def a8 : Array Nat := #[0x20000000000,0x20000004000,0x660d9020008d5c0008000,0x2a77600c000,0x16272a14e123b38c0c64a189c7852c58c58f02933062b881481a04ed50a1e10327e060d3813b3c285b40a2f814266051040a0f90044285043003730301cc010fe140c000b2c0a04d0055a0501d00053c2409a0028212033002270900b8010c8480340084814000,0x184b6018e12388300c1e12a51806043150ad83009a82130160175423e0c003aa3b0060008d680018000,0x18762c14e12562660a1e1006ec05043004c002809a2c57c1a01753b060c00380908060008589981c000,0x660a9048008a8e4020000,0xcc194277430e4688e3848c07c0799286098c3cb161eac71d4cc1cd22139ea072e9c70d38a2ec2383c253ce01e1a729fdb0f0b680e69c744cca346e3817e011cf160860031c8a8398037786c0e8004f63604d0133619013008cf8a801c03ab838000,0x27f6c479c248e6ae3eb16474701f4cc0ff688f20687d20474d381acc23c3c2124c71f16d092f00f899835e04783e419a623a17e006591b086002748b839801ba46c0e8021823004d0121719019808e48c805c008603c000,0x18c30a4ef1e448a51c70921b411436815c7bc6992863b2a3ab163adb41d4cc17cd9939480e170070a3c89632343c256ec01c1a702c300e8b6957d28743e4a264a3a10c139901d0730eac90f83002895c74080182003e026003a11d00ba77f68e00090dd9040000,0x148a4c2ae1224526191e12af680c8431570186409a9764c2e01755c0615003aaf680a8008d47d844000,0x149b502ce1226f681b1e10ce780d8430610606c09a98750300171d53016003922900d8008d69e048000,0x674890a0008b2d404c000,0x1487fa92ef8305b94a76913653ab3ab0619f545cbe185ba92e4513b2f5670a0727f9bb8483c76d497ac1ee04a4bb01d6c8525ab2739927ad2537e0d3d65a389b2a4b181217d2e58b0dbc9ab29606c449454643f164ac9d80a315494d78ecb724a674ac7552933416bba6e9981be6a5646d0c5c228a2d0af9a9290b415624928401ddd64940f8f716ab20702f15cdd034499d49275c273965639b18985251c403051524dd228facac6a117ee35134f0758e9b9a701c134e85b40ffde7a266086cd3d0f9013589e839827054f8134128be7c04d0263f3a00280b989e80081b39080000,0x91a764a77c25e70b1ba180db4129c8aa5dd0b6e29544793870911ca829308946abd4965a918bc9ab1d0c8492f58b1cf16252a908bae15935ea5ec29899f241f03b4cc1cffd2b2498323c54906203b9eac8210c9513040d1234aa89ea02c30d58dd29f4c6a46b31e9ef4a3518b8d09e9a7046a24f4784234ec802da4bce1420bf01b6820026946c84c009aa5dd07804051a492f00b810139d801d1e58084000,0x460d6b1bbe121e6d39da4a0816a2eac4f7d9517430955d99b84857cb58d844a0672a2bd6489464e5d827c2fa8ae284ace4cd62c385b69caa4503c95152c060bf31a8c93e44d45418257b6669985049b514930e24327236857bf98d1689f3e2a288e12c593340d04ad4a89ea0258bd44eb812dc6a2736097c151388090c8961a7140c6ccc784a0732662da5043b331332825c9987c91c084b02fc01be26c0e6005192d026802cf9680340086088000,0xc686f4f76902168a4bab06155925d0ca12ae7ce12154e95b6d00aa749e32508261d255484133e829982072f4a49310397a020682f68528c541700292535506875b2928b6039c947832ec4e47848d0de5626604259410f90c1432085f82f685002189d01c7e0740b8194100ba83439e001d1a1b88c000,0x15721ab6da0550005b6bd2a97d2db550afb116da1024aa264c945765d4c61101fa0252f5856aa5597142aa1276b161551b5655201e23252961614e9314182afe27699803d13564930283724a36814da12516809110ac88e161c93a40d05627a49778084a528b24031069456b0a4014929a861ac94947940c6cc478407f12722da0427139133287849885f82a5fd041800425280074018834002685201a0805c03b0090000,0x1815f06ae1238830351e11391f1a8431483d8d409a950f0680175342e350039ba7c1a8008cfd2094000,0x139e3c54e1219c662d1e10e8af16843073138b409a39e3c6c0171d1d6360038ba53168008197b898000,0x46e4bbb3ab14c0e619d0c03fb2f0e450b4b953709074d5c6b68158f81f9a5caaf3318d08093297b663801f1bc32ac321a571928ac4fafcc220ebae8d5d82ac0bc62e2824e9ded692009bef0b2d0c8e75c58b06e0cbb24994c2de1911c040aef08400b5375340d020a8bb1ea01097dd8e200f6eee46e90b96f5034e2954cb08f094ac5d843e48fc3ebc17e01c1f6004d00c83af8134008190c000,0x620044a3ae47511dd1d58a87a324e934c169817430d874ba391471a3e05c3e8cedef4e1447e07677091c39cc32a914cc2a49492872cd02a32437fe8650617a6939a794d7ed9ed33a6c05eca99855b4a924999a53539a49908f421911c75b8f0c86744e48814201d39c3da07ce9d4595034ad053023f55502f861e7aa74cbd8f115478594784a47af0223f3f42f7410c0e1c83d07dc984a59c3e495368e61a421e807b0c190f4cb285f93e5c6182329f08ef610e50c0f650860eb373d027c9d19d9c1341160ef602b12b57650132a39bb6001524a7910000,0x28b2a22daa85d59318d2e4bf1078684241fdbcb384a65a1e59748812712c9b34c497b64b205d0b6b251531b245492435bf14a322d676775061926bc527947fbb9d937c73beb1299f34487694cc2bc2949232c5e5fe05168ad16d228a52e82e8a4470d79fb9a19c76d0e29062678baf28213422f6a40d2a1f4c08acd474da1c518ac58f1626d54467641330350cc508fc145addc4123167af01f90f0b96b0f907244c50654695fe3030a4676ed617e0bd116a0860059cbb022c029fde40f6a409ecc0740b4b96900b90bbfb6801d1a1b914000,0x6434cb935e8361a5e19a81a3b2f0c96173195f64a1ca56bfaff10d4255d62c30cd2f0a58536f17b4e5a9038bda67c5b285e133a3a962c0998181297846d2920cbda1354d3e5ed0422e662f081f1d2b96040d075a0bc177839805e0a4a92ef2e4523183f95f28f1ca56ac8d383aee57c5b4274f2c00c0131f16000386c40af8014e01c118000,0x10d19ef2ef806761777562837cc3b8e02d2e551c24afd00f4d7a52ba18b69728facc5b385388220d974255eef4c9b131095a64a0798bbca3682de25dd0cea06db1a8310b8075540d2ac17c69d703cca5dce2016f72f26b30ceb15534e01b11bb98a947fa61cb2407d86f25350f5f95428f2a233b40b694ae85883e4a3eb2c410c4e2095d03a281b4b4005c1f1c11c000,0x14ded096e124cee8581e124cf82c04312ab416009a9cb90960174e6284b003a5f042c0008b7ae120000,0x18e2a33af0f51e0f9a77c2891ccdb97d4297e21c24240133aabb1ccc79a552279fb4fa97d41a5e594b0240132a9d857dc7964d78e663c2a6613a20674c36a472336604508079a2b5a8ddbc414784dc866c81e25e8f103c2471519518d2717fcb0bc54783e145b49d1032a0fd525e98f07328403c281351c799b8000,0x140e5b26bfc512839e5ce0e0caceae303016661714b066b2eb28280ef9b58c104fec72c5881f3e4d4fc246e93aa1e4fbdb9e5070607dcc283078ade6d354b05cf2e99a20a9f8e4cc05ccec995782dffe4ca402d49f0451e0cd4d821a729386cc06f9495be6030090c7f0817e0bc6d8e02005d67c70008f24d9bc000,0x1a063732f1e5123799743061dbc0384940e66657f8a238b32b8a0c3458058b2821dcca9f944b9665418188cb00998504b999480289abcca2383135e010341840eea51e467b17c1a723983be05f8035b9c0000,0x185ebcfae124ccf67d1e12435f3e843138dd9f409a9c530fa0174e2e67d003a71043e8008b18b9c4000,0x18703144daf52dffa16d6a8820d0b688e138681b40add1342cbf25e89a065d21c9bd03265393067192888e47423ed4aa57a01f426b6fd00f1d6095e707849c5fb4008153a879c03a2aaf6ce00350c35240000]
def a9 : Array Nat := #[0x800000000000,0x800000004000,0xbb8620008000,0xaec7a000c000,0x1d55524053e41aa5c900a709354b9c014c946a97b002962cd558e0052661aaedc00a40d2107c901443641fc2402878483f870050d3907f2c00a16d2108b80142664220700283e47d5aa40504c8fa67900a0861f4cfc0140e63e9a700281807d5e60050268faf8c00a03a0011d401404d0023c40280800048c00500cc003fe00a00b80080a0140120010b002801a0001840500240000980a001800005014001548fd0010000,0xd845a402df20da61480590d9ab88100b0990012d201405a001b540280380001d8050024007f70090018006d601400100186c014000,0x7091f20120013baf60018000,0x5f085a014001189c3001c000,0xaf1750020000,0xac72fa065f2058e11c0cb848dd85881d64a1bc2b603ab1637865607533058c0c40ca0680f5fe81921b01eac70323c204ee6207469c0a24d80e8b68144d581d13301e2b10321f20075ba06426400e69c0c843001e2081d073004e4603a0c0009d7607413400c6440c81d00098c81802d00129f03004d0006d205c08000411c0b805c007e8817004800f410300010018d0030000,0xb9da26069f2089dac00eb8495d76302264a209dd003299857539008d034ae14e0119a706c5c981a21b0e293003a3c26c488c08869cd3ad400c8999899a40230f9310eb804617e00983a064264013b840e843003a1c022060003c9903409a0124da0640b40022440e813404c64022019800729034026189fa607003800045c0d80486286181b0048c50ce03e00518a030034000,0xcbcf02085f209873d010b8493099502164a2613a20429984c3f8808503497ecc4109a7182e8082121b3092740423c261115408469cc2248810899984aa20210f93070b104217e66e10a084218cd882c1083999b08182104d336acd042074674be60840b4cc6ef810810198d5b021013339c2504201c66467008402ece6eb410800d9916002100133a323042001483f90038000,0xc13842089f20785f8010b848d821802058b209d2904499841c420089034841a80111a71a74d082221b13a2600423c25ea3600805b4d3aaa4110999a97c80220f935542004417e00e8c6074264017f800f83980359c01e06000755903a09a0131e60740b40255400f81000235401e0198099e903a02600022207c0240007040f00340006581e00480028103e00300f7c003c000,0xd2cb1e079f20a4e2440f3849312df81a58b2626970349984cd6ca0690349a3fd40d1a70d020781e21b19d71103c3c26b0e7e0685b4d6205c0d0999ae67281a0f935f17503417e00d03607821832d8940f03980302881a06000612903409a00655607809a3202d40f010004ae081a0198096990340260002e2078038313dfc0f00480001c81e0048c4e4703c005313810040000,0xafefdc065f203609b80c90d804a4b01c09933ad0e04005a012a1c06c0380115780f0024018cb01e0018c880603800100cbdc044000,0xbb84fc075f204d33f80e90d864e1701b0990c800e03c05a0129ec07c0380245380f80259a57f0210018c7cc603c00100189c048000,0xb75ef0069f20d398b80d10d897c4f0220991b9b5004405a699f5c088038cdbe80110024837bf01a001b386200340014ab29004c000,0x70595202e0013b3e20050000,0x7094c20300013bb500054000,0xb19200058000,0x50ae2f07af902144020f5c2442bdb41eb2508579883d58b10b01707a998215a8a0f50340532bc1e90d80a04083d1e1014ded07a34e029b620f45b4053a5c1e89980a5e283d0f900255f07a1320032620f4218009a741e83980133083d06000274707a09a0048ea0f40e80042a41d0134009bb83a00e001245074005001ab8090000,0x1c54a0466401080cc08597c8112d990bae12225b3e17192859026434ac58b2a908694cc3166a91987ce205b52164d38ccac042c90d80e60c85d1e101cc1f0b834e03e6321a45b4081e8434899999f948590bf008ed90801320056820f81cc0109c42103000256405003a000ec90a005a00194212806600d4e025009800c5c84200e008dd107c00300f400094000,0x1580204494010859cc85e7c80b8af3122e8621440218dc2482a7b84934208516f86564a20aa7e124b8a21470219562c58044449283085ad885e4cc3426011247ce022ae6244f50d3ddb8491e09a7bff0923ae34269112473613e2620dcd380548642f10d80a0408631e101415f0ca34e0284021945b40550c42f0999681588370bf002c0307e10c0055ae1041cc00b0242083000124784d03a000eaf0a605a001be212409a0043642980980027b8420090003b1084009000430098000,0x51d14d0baf9023a1ae175c245d695c362c58bad6686c4cc16f7510d881a22dba2174d381d6f342e90d83adab85d1e107f8d70d82da0ff29a1b04cc1e57443607c837c2885d0bf009a1d0a213201334e14421801205c2b03000244685604d0037ad0ac05a006e6e15809a00797c2b005c00ef2856004801a810a200100d6f009c000,0x18a9f4c353e40668fe89174311fe4d0c6e1244f6ca1a962c89fab43526611558d86a40d125b7d1227a824197a18cd3839694c3510d863a668631e10e2de50d42da1c625a1a84cc39766c3507c86419e8630bf0083fd08a10c0091d61441cc00c4d429030001a9e85204d0026cd0a404d01382610c0660251742180700098f851001001a7f0a400100d9c80a0000,0x56db310d2f902d6e321b1c246cb27c36ac58da09386d4cc11cb1f0b881a2e0bb21a4d381de6c43490d8134cc86c1e134661f0da2da68f54e1b44cc1d567c2e07c83d22c8690bf008e4909213200ac1c1581cc00fca42503000175484f03a001a8109e05a01217210c0660060242180980162884a00e00038f0ac00300f4000a4000,0x5a9d42126f1e687d0c24dcbec7e8d849b8a4c01e6893709b056cd098e1235aa2824db40cfb96049b26d8edc409364b1890db126c95611c26131928aec8b849ac61297a786458b23ec1212699a4bc2ae191330afea2049a0712af8086440d242bc412669e4c4312190d382c4734320f0855c7d8641a73706cf0c02da6e6d021803e4d833643004c8136c58640730245230c00c0031286190080060e2c300099aefef86000e025f550c8017035a9a19000e20b8f432000d603f684c0010871230c8001498d080a8000,0x18767ac35384904f7786264a159fc90ccb162b420219d3305dafbc4922388f8b486540d0cf66f12471022cab2178d382281ac350f09a76378621a733c5490cc2da678d0219c4cc319fa43287c8377ec85e0bf0025b909c1320056b614021800ad3429839800b8c85503a00090b09e04d000d02148066023c642300980010085600e0000d50940050000000ac000,0x6ff2901990c26b87dc24a0a06832d04940a8ef8710cc8023720890a8f9036638024de889e5ae02fb8489e0db0936e31d1e560c8c9439a2442718906d18002bac59b8ab7091565166b810b09984c45b0244af0d8a85049949d7f4f909c29084eda912651f0dbd020eca3ccf70c41d90d9a8d0c0591e102a59e0bc2661072401783e4b597c42205f992df4061086007d6e0dc0e61866801b8180c8dcec2c016832ed30690203237d00c40260199a01a401a02d764320024282178570018018830be0015a07000b0000,0x845f2224e0084553e4323e40d85e405b7091bca7f0dcc9437bcb21b962c07c604499f388b46086434e012cd112265019d032160a3c0a40242f90d8183508601a7028d310c02da69c6801684cc0b39e42f85f8095788630990055970d20e664592019c1340664603701d00a4d886e02d3282be0d6040652d301ac066c76b44338070048d406c00b8017690d200900f3400b4000,0xdc82a22720085697a42bbe4105ddc05d70917f4700ccc942de5721b9330cd0664499f38905b485f34e33df1912465032e070194a3c1df3e42f90d81e5fc06a1a73509380b82da051c121844ccb905441e05f807898865099003ef10b80e60d2bf01a8180cdba603081d06387886e02d075ac00da04067cb501ac04cc7c2a03680358ec9c866004808e310ba0015b42000b8000,0x5b2a5f0c4f902ef09e1adc246ecdfc363250bbe1786a40d15ca970c069c260bae184a3ccf197c3010d81835f06c1a70d7ccf0d62661a33ce1a83e4d2365c3105f994f7b8610990acb460d80c0156fee1ac1341bcb3c3501d08aa8b86a02d33df360da04d2b259e1b404c3fb80034005d93bd686c004b28acf0d60011ecd0c0bc000,0x9fad500e1f203fa9002690d86c1340550990caff00aa05a192e301540383f5aa02280246740f04d0018d58200aa00106b4f00c0000,0xa7eb7c105f2054c2f82990d86b5eb0530993496de08c05a26b07c14803834c318290025a489f04e0018d4476082001502a1c0c4000,0xa423fc0f5f203221f81e90d804463047099009cee09005a012f5c120038024e982400256e0bf04b0018090a009000100189c0c8000,0xb0af1c109f20d01c381f10d8970df04a0990d339609405a680e1c10c0384b38382b0024698630560018c93460840014f15bc0cc000,0xa4d25c0fdf203389f82010d892abf0500990ce81e09205a19277c13c03831fe582780246713f0510019219660a000100cc9c0d0000,0x6fc1d20720013a0f200d4000,0x55e54a0740010656100d8000,0x712dcb2e2f4456bc106ede3c96c070b13be1b910a162756342cab2c4e6c5bf628641ca4752330be391530e9d97c7122ebe5c320e1f462baa589c369d47e4ddb84d5b92193170930dd95374dc64a6e7863daf4a74708efb4b93eae99df6772eb7c636ace151212459d9a8a4bd88b1331d69ac31b5655a7acc22c4ca651d1f459d94287280cc7b2757992693664a30b1c12d4c484a6e786397f8da1000daaec19c7af9675b82dfb14322b6345fb8c6416929af448beacb50eafe191591a313492ceb1f42ccaa5a9632875da0daac616e9e893758b3164292d4aca4cfd685a94fc9677a8b3a961b91c216751934422136a9f23a91985f53ca8bf718c8a72d75f2e1914d7a1d5fc3209a54394066393368ced80daa66984a489374cc1b7ded2d44902983226388ec55d1c4dd91a4d0ef196a22913ab213764482b09b263888627134cdd10dd87a2093421b0ea32b3743a821197c5a873626d2f0b50e39b5c261711c0b70bbe31c3656a66d86ec6c05257d0b50d6db1d0d9ba1ab94306f26834e29832263c66828eec8b38c9c7e3581621868ed07c36a2f107a5606d45ce380354ef8b8da74b69ba16eaf89a83be2dc6ca0064d85b4d56f64ef8930d87d616711f9a730c36a22536232c588430561364c788386e0799ba0fab70bbe31e1f43fa70a4d83e461c74cb38538b9b8f9620a2174c7f36a13f647b3e63c26678291c9b04c99249a19008f34485a322119193d7a6d422ac8f67cc70435b0ec99370863249343220d7637cc85f419a014404da8324878d996a061818aae2ce0c22fd3ba4dc180d12168c802c58df3217c053b2534b37609d031e2c5881386bf87c9882683187a96702b0b211f2d404e67f5464dc09a2eeae4b100f1906fe97101b00095e2c4035657ada4c406616648cb500a40543b167014189be526e02659d79677c03ad192449b00708b90693400187f04926c0023329ec1bc000,0x6afb133eaf445694b06f1e3c948c10f8bbe185d261f17562e78833e2e6c34715c5f5c8aba5dd0de38e130d3597d71223a2753e2e1b3c2ca86f1c2e9d3ca4de384d5af4993270930c9fd378dc63d31645f5af4bea808f8b4b96b3e19f1677238a26378ce13c0aa07c598e982908fab2e95e0331bc655a66ef23e2ca64d83765f593a8379a8de32652198a93264a2aa0513e2c483224085f57f8c119e8de2ec15cc249f55b822e7b43e2b63510d9c6f16929f9bd0f8acf135bc597d596abb301378b1f4ccc3a7c5632836740de2c614917393258b2b29493e2aca4082087c54fc971330de29612b6a51f55192e043b3789f23f7e8c5f53caa1c130f8a6f91d5de1f14d7a75ff43789a54c49365f5336786778de26692f1c79324cc154b353e24902ac1826f08d2a6540cbe9170a230d9f122913a85137844861158a5f487610eb6cde10dd8704893221b14372b3783a814c03c7c4736c1ea70fa8e0474aa41f11ba361e162fa3656a66d86f06c0d8b02cde0d5dae34e1f11a999c2bf26434e2733c27c4668c44d10fa8c9c4e2231f11868f48243783006c60086f05e2d84634be8b8da923e9bc16eb5c2783e22dc2992724c85b4a8c7ccbe89307f1f31bc11f8f33fe3e2218289a127c441c112e98de07fc9d7199bc0fab0974e2fa1f460b7ba4c83e4578a6cde0538afb3f9f10a20563e93781376362b25f4266ba8f349904c992ba21bc08f33fe453781156824547c4222dce02cbe8434ab293932086340d4a3780b16e8a385f414ec94d2cde0275a0ae31f104e1aea6f26409a2bd52e6f0120c6f9a8be8204afe399f103b85714e3780765e6a3a4c80e8b64e4cfa8159940361f10290a86e13e204e68df764c809a2a16e4f880f16382a9f501b31e1363e2035657ada4c8066c9e0ccf88074d9c8493200e31d99b3e201008eb507d401e2ae1bc990034bafb293200187f40f26400247e7e81c0000,0x2a98aa9748610ec9af36509c6b1e7663e0ecdc104cd741405bb3b9b17ee80668339efd01a958a7e1f6c18e034b23e9c008159687ce86e40b172f9012806075de3c250cf0ebbbe09ff051e27691e07852eae6c2200105b9cbe440c08b73948f069e17571c0b1e682e6e290b2db45bdc3e162d94b7b86c58b0e97370a864cd9170e12076d62761b400c7364d9b5e84637c2236aa05eceb3a6cee21dee05a99a801c6c4e832e98f0441f1650858c012cac9d63abea7cd92e18fac45bb2501de461d86110319df366bfc1193c088d7ac0197cce82dc08763b16a5ab05fbba3a6b3c63c32c7cd650165280b2ac8d8ec159f158f86419916eb160722189055480ca3791129f8195ec22252c108a3d3b49f221da9c5913b043c168b2272c84c7d1da4df000cef2c49aa0008565893421985e458a660a9a1e97449335977731e9001daa886c91b4dc3f90d722d06a2859f843a006f5939e85a1705046c509a0027ecb420d83194896441186e6f317281a07a1a63c87840f37047a0d381e85d8f416d033a491c82660218863dc2640411a4788398083a88f1060010f2b1ee07402b55237008002faa46d809805b018db00e01551b1b8009001d801c4000,0x8006e25b6184000fbcb6c2718ec789f283b31d96f3e505058a84e77e0542cb01c6a3e402c67896d7a22c5e893c0f1e0b1fb25b5df0164e04b6bb482cb3496d7560b39391aae120b1ade5b5b8cb1785cf036802c95796d6bd0590b72dad540b2bee5b5a5c2ce31c6ab2518edec9f26240006592dac2200125e5b57f8b1785cefaf598ef579f25d80b384f1a8b1663b96e7c9594002804b6aa900039b96d53f2c5e893bea5863bf027c94642ce4846a266162b789df4a6000ce92da9260018ee5b5200c787dcf923698f1349f245a0b31b91a881a016d0e35086c030ee46a8f08061a38d51a700c2cf1a82da0187423504cc02f0e46a07c8020338a1099004caf1420c0009b022841340118645081d00138889d02d00245913a00d001d5c1c8000,0x27365b96386107bb0f2c6fea1cd96c5cdf3208c63cb9be4daa17e9087c80e807d2c6f440f4e8a58dc5c3a01ecb9b86c10ee2973709b52f37210e1226b07c5cd92a65fcf88eb2509b60197358b99930323ab1626b07e58d0364d62dc88a0689b60296334e936c7d22269c1d000a44486c39b0fc888f09ae7c31100f935f42b22017e0f75ee44421805fec48801d03d3ae91102d0de02b23a01c1b770c47402e06017c8e801c0c9fa91d00186f2b12100015166101cc000,0x38c2a697d7f50b49b5360fac0b998a6c1f3240c0b4f13e4c904568e87c83655153f0f446cf6567e1da4d9c54cfc3ab1b5c0d9f87432dfb953bee6c5c435677dc3eb86c6cf0385170d8e8bc7093258a33c4ce1646736789956c861acf1326d7a7c61b764b3203b33c4c950d74e22c99282e462cd827958e64997d4d79055b33c499f0b713a6c133248b8cc742660312f99b0433b16be52fa8312093067890422d80d4d8206c911018e840d0611cb3606e91750166c0d6641fdacf11a8d8d16d97d34e9257eb1d069c6a342a4b486cd500ac968999a9b2992d0f9357d1b25a17e5bf72a37826404829474043007dce8e8026ae21ab1bc02601c0da3a002eb86c7459001d70d8d8e300280cbb51d00014fba081d0000,0xa02c727ca0084058e470be40859dc96d74310b3b9236e1221686e5b5a1042d0dc8db25080b5b9f25061016b71c29981efade77d11c3df5bc6f2069993dc9f23e70152392da7a802a56e5b4f04cca0dcf91cd96d1779df3880bc99f1a869c664f7238486c0548e48d8f080a95b91b1a73328371c22665b45de3783e419007c6a05f800cf88ad09900194f1920c00035fe2b4134007ae45001d0007078ca019807b7713c01c00040c1d4000,0xb3afd66c20ec7d956ce94140cc34596b815186cd32defdd0be4ba6d9fa0c8bad4c8bf0c2cdbb9d27d610c1dd2cafa22b112e701f221be154613e40da7f79d07a21b3a482d0ef8367d605a1da46d7bd8e83ab09be7f1e272f810060446e5202102088dc8a2c89dcdab89058c279b570d87883f168e1234096a6c189064fc10b5af58fc1891d25d8160512380b560bc6f6749692c793d8c8acb48510a96558f97ffce2deb180b13d26d962e1b7e54612c58fbdb19d2565193b5c2d6a583422946c1464582468e027602f0199d24e5859a1036c9af21542459534a600dd8b7a6698ebff9914cc86e2dd1849983300da5ad2987db428e92368cf26e1b045a18701b2de85a646c1664509a17fd48db21008602296541b1594de38081c0b305e7490361bee74612068dc84e9683e71b74e43a075c36f928740e6c6e6628b41c40092c02233748b740336a6cf16d89a6d4d704dccf8f11a7808b3ca2334e87d24d16869c08185e4e086c0f257c9c0b681e68393813304124d2701f2021b9a41c1cc0475d47e8300090be8fd04d00c3b91fa04d02732a39406604c77c728070061df90700100b4991fa00100d9c81d8000,0x12a9ad8b641d87c85316b8281ba4c82fd0040397a05b1fa0070184b5bed8469d316f7d38191802def996be52e339f20972100b83d10cadc01d87170ca4093aee1b2fdbc06fdc2a770140fa384ca3f4010a7091a08063a8c480dc2a276d66431f31cea2c7cad8131bf58c86de6f14eb161de55e745594cf7dfcc826d199fa39db4d08c01673b099b1a345e3bd330829c00e9a5319f12798e41b0795e93a882311a1ae75d03a36f35c782068a07d89f73e70733613a26f6173cce74cd70040fc4ea1a94c3a9797034f8e8fc71f069c134d223e086c25aed88c0b687799311a13335f29725417e0348e046018006b2c48d01d037c288ef02d0798a623e0400e0db23c003805a8808f805d99f588a70048106c72140035b41dc1dc000,0x12824d8b541d8503cf16b82837583e3ef0040370405a9fa0070cc0b5bed99f46f1f17ceb3df063e8f9167be0e335f20964c00eb3d10c55281d77170056813ace1b00623275dc2ad46398eab84c36f348c17090e1c8e31cc48266b40751664010dfce9ac7c947cf1d758c92a61e1e0b161caa5e6d1594cf7dfcc8a6d0021839d44d08b50373ae99b1a354e409330803e78d8a5319f12798f41b1338703a682327a5ec75903a4d249876a069a50a39853e7071fb13686f60c04426c4d701506a4c71a945c51f9d634f8cb7bf1ea69c12dca23d486c25aed88c8b684b50f11a13335f5df25617e0348e046418006be008d01d037d9090202d33e8de1c002601c0a23b4038032f2478002599f5b8c1001b3df061ec0025b41dc1e0000,0x25534c16983b0a09f02cd0502ad25c8ae008072ee0b4bf400e06c1667db08e4862e8fa7045d1c5d1f2ed7ca4467be412edf81757a20d81c0380e2e1920b0761c3635fbc0dfb854a3f401037091a08003a6c48252a706d966400bb04dc2c7c296f09bf58b8d1c99202b161de552741594cf8b04de26d0017609b64d0852e593809991a34523ad330538f00ed25319f2c89bb41b1295383708230553a27610364d2480762068a07db9f83e70733613a06f664c1c2768d70040fc4e99a94975d497534e8e8fc11ee69c134d223dc86c25ae608a0b684b6381151332fb47924a17e0348b045018006b4a08a81d037c288eb02d0795d624404001c0a23b003805a6b8910048379649010048106c12060015b41d01e4000,0x3004aa9748611ece552eafac67befa6f9f32cf7c14debe4c72d2a9047c80ef51b2e4ef81df1865c9da4c1b534f0ba180d22297273601adbd2e4e3867c9767d9c48cf7decfb386d72cde8bd7091f919d3b0c2267c3da70165a59e738baac759ef8e9bf58b8d1a45206b163f2a8a761548cf8b14dfa6bcb3b431754cfb3dff53809991a3b1a40d330803274ba24999f2ca9bd418b3e4bd37c8213da33a5d50363976748220697ea3fa413d40699a73b06e92d425c5d0d665a7798ba1a8c3467e9d834e8cc38d1e469c12df7a3c87843bd46c918b6877c61923133306d4d25817e03488a48c26406b6f49181d037dce903026b3e4bb20a03367bef64140381c77b482005c38d5290400386f8552060015037481e8000,0x3aa08f22b83b30c5c74ad0506cafa27e20542632bcfc40100dbf816d7f506fb262dafa766a70c7c9f2ad4ab9c683e4033c949e27363280d8482e2e6646a0635c36cc86e0f0b855a6ab31e0709863e1917ce12245a5c6c16e0190404ecacc8647f39b058f9b9c2e3c2b190ca39e28962c469df8d827c990f341d94da06f2b13609a1373b8c63533619491c51a661b833397d43a0048e9360836019d326c1046cd115cf12074640eb8e840d31a57e2f86f620d26c764d70cd98bcec9a94af6c724134f86792f14869c5dd99e4985b4bbb51c938999a8e6892d0f90851af25a17e0e5b823a026406dfc08d84319a2288a402d06fb26236040667e5228c038cd4e1870803599f588a2004b3526717c0035a289c1ec000,0xe546ea706184b4b334c6c1d9964869c18281842733f302a25c4c67e6008302934733e419467b9c17a21810963f2ef826078c7e5da4b600fcc6bab196fc79c17430c419f1cce125aeeda6358904a1c58fcb088980871f95eb3292c7382bb065b40a70571430fb9c732c59959829c1565188d463f2aa431151c7e54b0caeddce0a8c96a5a398d5060beae71cc9982571e67e5298b4c95cc6a499954a29c146d32d1df3828b425ca367e511c303414732068c35f19f93e732f5f73827a865e01a704eb8b54db4c69cd8c374d9f93880c1cc51cc69c0d019a39886c1ae07c730f0835ab38e616d0661671cc2660d070a3983e41a4d147305f802ae38cb08600749d1960c001316a32c06600c6bc658098026ce8cb00e0092e519600100d1b81f0000,0x8a0be270618402d344d7c1d9945889ba8280049bb35f02a6481f66ea0082a3dc4553e418f7b89c17a21773103f2ef824cc807e5da4b38ae4c6bab1921049c17430ba4191cce121654a26bd89033f640fcb0883a6d02565eb0bcdd135ebb01596226e97142a400454ac58546c89ba5650cdcc03f2aa42386409594b02f87e4d7a8c85b4c09af5060aa4291529980ba6766bd2981394e4c6a498322289af46d06587935e8b40bf6326bd11c29bae44fa06992a919ba3e70558893827a86591226e8eb803d004d79cd8038cc9af3880ae20915469c6519e22a886c04ba64730f09946c08a916d32a1a91522665b007227c3e4cb7e245505f8036478d30730066891600c00040722bc06600d304578098016198b000e0019f71a600300f4001f4000,0xa2a2425b60084544848dbe407c3dc9e06840f87b91c6c9422a8125b57144550248dac588abd896d5061157b123699822b5325b511c456a648da06836dd096d3e72dad393c07820dbd125b4eb81b88c4b69cd83728c96d3880bd6b91aa69c0db74246c86cb6b4e4718d3836f4491b16d06e2312362660dca3246c3e41934e46a85f800b908d2099001a091a40c0003b623481340082646901d000f508ca02d00263919400d001e401f8000,0xa647da7c1e3c4fa46cecbbe09d53e9b97561875333b0e6c0bc1be745cbe451524b9b8b98f28199070f9000b33b6e17213f2e58dc281b79a461b848f61c096b6d020127d3a2d7a403be66d1a5c32c734e0b3b82f06c9d067096cecf2dccb00b2d666e1942600944b6326c8ecda9d464c86dc17188c943ec1666c1844804994d9aff0d5f3c9b45d81e9fa92e4b7020ceea6496c617d2f4da2d58ad3dc9f659931e8a9372b2323b2466d963a1904645fac59062619685521511fb3e4a7e41b17e5994b083911ce7a8c8ccf0396d4f934b04b35c9e525bef66bd3b056569cdf26d089d9a9b24ce897a6718e99833c48a74924c6a51ccd9a400d5dd49d146d1883e93ae8740bf46a6d50ce17e8b4d9a1698efb19bc418801e693a48272177ca59d03e19256460206907f7d9d03d40fc29b374782371e22598eb86eb93ce79c40b9a249d637b074b274446c20f664688cd664b7f3cbb9aa42ef2a9cf350887aa718c69c12a4224e0784d717bc978d39aece493016d35a8d92661f202305243c26404730c7e043008ed290007300bfd921c05a01837e3f804c02d80c7d805c078ac8ff00680b7a51f40050000001fc000,0x3000ac17078f1a7d3c2ecef834f2685b5da455b250eb3a1891d729d673618a7d52dae2e0c8d205d1c52143f68fcb87c2d0dd17470b9e2bcd2e0e152ffe065d9c262a4ba462b848a35081b86bd1466692eed54074de06d1a10c93294c733b803d4c1736708281db446cb00091d05ad9421728b8b1b2642cf099d464b866959174c9412d61c7517f8114e0d11af59b046118e5c5008d6b368b70023f605cd6c64cdef4bbacc8339e316359400eba82d6b2323d7ae6e16321c30645d2c5870a271f753f03bb2b444a58622058615418467b2cd8a7c803d7c1764f2931f4335e9b401a39c59935447b14ce9a684c13ae9694cd8653391769982b4f3074d2006aa950b4a368acad29af45a15723a36288e5bc6e66150e80489e8bb219c018d41664138ce3753ee82303c41288903a239da45da06820e8b1d13c136929237675c147f46888e6c217f2d111bd834c1f16236e054e503e06c20be220588d520149cce89a95912a29bb34f8af55916669c07bf523e069c0fe264798b681f1788f91330436791ea17e022ff63d426415af64868430060358f902d0182811ba0400a475243004c037fc46e803405d358f800480c8c91e600308d100200000,0x104ee7cba427009dd897583b0b456137b02a16d3e26fa0084328c4823e41a75399f47a20763192ecf1e03b2965c9df0d3e1f4debab0b48c99d67430bde33212e1203b2325bdb8c0764c4b635e9947dc9926970c02a936ad0817bc323a99280764c4b831200ec8f9695fe0be101362bb021e3526c97142f78c474ac5818a8496e5650277192c8a7e03b3565a94b00789ecd8a8c833d0c9cf5060bc8891e299800d7265d8c540148bcb11810078889662dc001cc52c655e0b7a02590aa202f064b4951027755971295863e1912851e03e02236486c07c04c6b8d380f7d98d816d32928914a1f20d19e239c2fc0197cc8f04300291791207300f09922a09a00397e44408016e8648e00cc05d949140130503a91b400d000000204000,0x3a263499283b01f10936b05002bba6742054199d84d740105e3d08fc7c834e929380f442627905bddf04c5dc0b7bb49a7ae81c07561e86383c4e8617ad7241dc2433b144db312098bc416c5eb0130f1378bb0309cee88d7142f20c47dac58095d89bc5651314402d8a5819ec206d946461523911a8305e5bc8fb4cc015a8b3a094c03ebd26d51b4d15a20c922d0335f09ae4470bd1191f881a095f92784c5403c1dcbb977807a3f9772dc00d1cf2ea55e0040a259caa20063ecb394e80642b975290864d3912a51e02a4363ac86c054b24750b680ab388ea133015e691d61f20d10923902fc12bf249604300783893506000f47926a09a017c3e4900800081448b00cc00c7d91600e00b4a7248003001e40208000,0x1510914fa430898dbb97084e34f1a337f0760d92a27620a0867da4ebc0105eda490a7c8131b012e4da01794d26d9af42f2b9cdc3550601559b36840bdb4b1dcc9426097a6f58441903a4d92ff0550b49da5eb1c134b364b8a1541b629962c194aeceb2a900aab39b153f0652e93a6a5816c21663d4182f714c76a6609e8e59764931321172d290019edf26e11b404d064dda2d0bddcda224470bd00b1e681a0bdfd25c8ca0c8ed84f81810342359772c900c2d92d85510182825a8a8816d6ccb714d400baa9652918643b912c51e02af764247840560dc748d380aa8090116d063f091d82660d1ad23d02fc17bfa49184c991db08df07306819b26a074017a7246006602f9c48c80982dad992000b80175522600500000020c000,0x23c98097383b0d41892e70501066a25da05437cae4bb401195aac90d7c80bdbc13e8dc617b7823d9928482204b7b12090cb091f58b122d892dcaca245b12481330482d44b82530905a892140d0690b92e06500cfa125bca74196004b7149d950989f42908c90591b251e0de56236486c1bcac48e8b686482c91d13306f85123c1f2196f724782fc1a42e49084c8651c8129060337fd925c07402d8f24a404c1956a48f807032c00920004b2a1311ec0035a2980210000,0x2cba4c97284e13da693b10762676a275e0a0373ecce0c0a92642196d8020c057921ef9068984a76daf436287cea3550321dc9d26971904932eed081805523fd9280a3494db2ff00961c9915eb015d893a4bb01c0ae288d7142f1ec47eac58146cf9b853f012b61320a586526f26e54644e3ecd1128305e4458fe4cc0157bf36690002b5727451b4056484da22d0c98899af4470c0b1920081a3af4e65f8c0801fd64bb9778579659f72dc0547133f256b003f2a5a0abc006204b814e80157d97529286792913051e02a43e3b869c054924778b680a9849021333292891501f20d24f23e42fc14f8bc950398035d493506005426125609a0a180641809a007e548b810000c4092100e00174b248007000000214000,0x1d3a7ecdf3d104033417377c0804702dced26a16f07d9d5821b740eb3a185e58090e7090800873acdc61039dc5cdaf4d3b7d8fb3550410ff16e697356b0637cd0817c30e43992804fa24dab12013ee01655eb0298f62cabb00326cc6d5714310fdc72ac583b2049b2565027ce82c6a5803f23c59d46406443ce7a8305e5bc8fa4cc015a9139e94c0526dc58d1b4078a60b3a2d03dfc71b24470be4571f481a0218c25c0c5403d7fcb3977807a039682dc00bfe12d057809ca7c7d4a8802d344b3949c05a8f97029086ba7712e51e02a53239c86c0739dc840b680f9bc8d6133020c571ac1f20353ce39c2fc04318490843007aff91606000f40722e09a017fc245c0b41394fc85809805a6891600480b51f24200300f8bc218000,0x735c552e30c22ba8aa369f20c61afcfabd11b87e390b709170c0d252c943093ee4a562c575cf4881a719fe5e97128f8c85311b451e630d7a42c86ccfe3fc6d0f083d50b9291a712c0ed25226667f88e4402fccaf0148804c855ed791008612262525205a19379e4a409a2fdadc94805c3362e929004b2b8bd1b400156914821c000,0x28a88f97280211511f246f902db5365d5d0c45446c9238488a88d96c5c511511f230b1622a3225a941845465c8ca6601954c96f3e701efb32ca75c6650227c4e6c1b84fcb41c405e3cc8db34e00f2852e86040190c658cbbc0324e4b116e0321df9662c90c65251ba51e03df3247c86c07becc898b69994088e013306e13f22e1f20c7c323602fc0321549103980643091106000c93922409a0c87724540e81422ec9701358ef6b92801980a25d252012000000220000,0x2859cc976802163fe923cf902db63e5d1a10454fdc9132508a9f49645c5115403238b1622a33e5a541845464c8a26600f7cf96e3e733279b3ec7a80db73e594eb81b84e4b39c405e5348d634e05dbab2e662a651a027ccbbc032514b216e05e69c9622c90c651b1b851e03df3e48086ccc9e6c828f0836dcf91316d06e13922c1f20c7c3e35c2fc172b2c8e8431946808e206000c8c723809a179a724480e81699149481005482c928013008de722000d000000224000,0x27362b96b86107bb6f2d6fea6921be7c1f58d23bfcfcbe65aa17e90c7c80e807d2d6f44694aca7c1cd81e9d14b5b8b9a3d6a9f970ab52ed7218e123a31627e592a31f0c48332509abef96b40d93585723481a26d8ca5acd3a4db1f48d1a706dbe09f028f8db7c11be51e1d00ca46886c39af7c8d0f081ef9812e1a734a5651be1320f75ee468218d331909703003d3de91a02d3490df1be04d692ed44b804cd50bfc83005da976a90600486f2b1218001516550228000,0x9a4b3c265f20370c785090d864de70a00990c7fae15a05a19121c32403831feb869002463e630d20018c7cc615a0010017dc22c000,0xc820cc2b1f207d51385610d90853f0ac099336be615805a6a2f8c2b0038d556f8640025afafb0c8001902d6615800151b31c230000,0xd47fdc2d9f20d77e385590d8970df0b50990d339616a05a680e1c2b80384b3838688024698630d100193439e16c0014f15bc234000,0xaac0e0275f20bcddc04f10d8b0fd80ca09910613819405a20e4303280383fefe04e8025756d009e001960ed01940013e1480238000,0xa0b0dc269f2039ffb85810d86f1370af0990c7f9615e05a1a8acc34c038324d7869802482c370cb0018c7cc616000107b87c23c000,0x6c1ee213600132c940240000,0xc8e8dae9613878af5e3041d91e70bc6181521a1256e8fdd3802ced09fa05f1565df3f0d0caefb3e7db1bbae16e2fac2c659ecd1f3a589add9cbe550f837ab07c81f88db740f444a23d2df1e3c65380634bbe119744c2975622d6ff6fae5f2cc866f0dca474ecc5a3391560cb8c6771c162cb96c8e1f2d8a22d89c2e8807255f3848c4fb4c616241e2b7f8bcbfc6a93cd3b177a764ed611aec0e0beab475ab116541846b4937f7cac1967858d1a5952cb4855eeaf95919c66f54cab16340092efd5947e275da7a9f8fa79c4b6532927961810a58653b9f2c147e8c64be1628c8eb10fb554ec1164c98449cb219adb01937c58c965a726bce324fa6a4cc084ec772e4830589f2d048ec23b6a58f91a41bfb8c5e22e01e09b67645203c042d048860768858e90ec46420ab221b0213bf78c38e1ced7ecc8702d28f3e130dd1a2ba7c881b28769af6b435b03b54ec906a623213d5e0d38113f3bc818d0215ab60a30d02d1630146000786ed9f8bc40a048b0217388169b4ce2da0f73ab17c46405f1e611089411771c2310c0140196001ff1038729a43e417345db683f42dbceb5907980280564c0eb18056aac41cc16e68d90035c2d1cfb080668665794c40c0005d16cf41621c0dcd38026800ba7b0a0408bf49f4c8074000706bc80a42f34ed560134320b3a60013063e194be00d0000004e4000,0x58c38779b0763db52f19a0a0a822bdb340a91bcd2b707ee97d77178afd021d9330adf86b7915db0bed8ddda0b7a7d61631f7692fa236323b225f2e8ae07d5fbe40fcf35b957a21eeaa1698ef84b8813175da4aa98c5debab11bb6bb6b72f9d399968ee523ac427179c8aba3dc5e0b8e0b64ecb667121c4e976f8e1947e0a2aedc246848dde5b120ce0054b45f19278a1812bd62737e52d977a4e431d7b2ec0f009bb5b5ab10c50980eb4922d4df0916785b3de5ac2cb4b640bb3958d9d01a74dcb1632c98318159444d0665b2994994e8c0752c2f93f4960a3f3ee5bb0b146478083e30a760828adbd44e58b5aaf7d29be2c6c26d4935e42b37d7d2694e324ba6d4cc1418256de4831312f2c9c8ec105385ad11a47e79fb5322e027e796ea45203bd7ed3089009dbfdb710f446dbcab921b0e893765031a0564a6c1061a21032e028c000ef6cb4a17881d9cf6462df1054a29fc5b4218c3de48a9810a69b0314cb3efc17d028c03c5e6d004fa0500658089cc40b89a6813314317568c2320f469701044a1c1aee0308603b7a6b3e102081c454d81f200872edf81fa00b4b5aa03e09b3c3aba073002db366e0d700503ecc418a1c0bed388300018adb33058801b095f00a70ccbe699813400ba55a682183358fa6b03a327cef7940540c8776ab809a2ee1757880e032077a6101986dc1d55a0120000004e8000,0x71f0776250c263e0eee32138b374bdc041d99024fb8c82832049f62500417491e84df20141bdd893d1028342b1278f0507a5624ef80a102ec49da4acb45dc9ba184fa0b98070931f005718dc663e00ac49b40c80f35c635e966ed6b806aa3203cd624d0817477a84d928b3733dc031218f892b1261132045d718bfc63e24ae317acc81175892e285d226a1358b32052f718aca63e32ec49548b37835c029f98f8cbb8c52c32052f624a0c174a3e84d330146c7d891f395a057b933d4051a4d6247820a35bac48eb8146ebd891cd8503d798034e012f0f4264365a0b2e60078404b8f5098d3809766a1316d012f9f4262665a325e6002fc01ee34c2043001c0f9ee03a0024873dc04d00ce7c4ec000,0x75bcd5976f513c239ad9de88944ec1a8bbe17595e4b57641e1a397a6eac4ccb52f4dcd8754841a8b94850230b6771c1bbd886a2e1f43b282d45c36bacfbd2cb849580e5b106e325274e77eda0551784da9af4c2eccda134b973bddb4267728ff3272ccd441e9d70ad974a02be9cb3285463a9b6a64ea1da9d77ec953d6e5aa55928bb2ed584a5319a9b6cb64a11e1a397d2926614f34d6d1b471f8b60421d0b35afc69426a1e19d65e8362c651eefd03882aba5fea06ce843ea8040d319d0b6127ce349a00ff4f5097b111979d71a9722cb6388a06b928107102f75cd1a4d84b76155ad9ae0c32f33bf34f2665a97d269d3cf38ea00d384ddb2de691d97d1562ed22e1282f379a44304cebf0ac86e4e90b52210d81c61fc0820e0e044065e4021127c0c247d0208421ad8f3c9ed0ac691e593f3675003c2293c36f30668264e39e68c0049a6e3881738eb5e571a2e31190fce585b84c5cb6348b6cf8b73ab516d2fa2ac5de24c10d87cf3044a49f4ede60838155273420fa0149fd8101f36a352a90c3e416fb55e604fc032ffb42099b3f0ed4861320ab8f8e3419a4190d5c403240296f36a06105ecd96b60c125976ead418016e475e682402adaf31003b05c291612075159dde9100e802ef19b500a0591e9b2f0139158ef56a0260b171ee5803a741a755a807055c37a9500111525d500001522b284f0000,0x57f33f96af5153880cda1e88944ec1a53be1759224b776412f2905e0eac409ec4bc1cd8754a21a5391455be836871c1bbd10694e2443b282d29c36bacddd2d3849580a9b116e325139e796da048e5a4e2daf4aa52a9a534b94282db4a6771dd8e071acc741e9d70bd97498c80dc6b29918161b8b64ea1d7cd796c953d6d6aa59928a73195ffa53082936cb54a112f2905dc9265523e4f2d1b46caf99b421d0db5f342f4202632d56228362c66ccf2d0386c9445ffa06d05d2aa4540d2b5e3b7fe7ce2ae990ffcf507f12c1889d709d3bbcb5388948cea6d07102196830bcd9ea0f895e59ae0be3c73cb34f204f625dc69d307c42914d383ca48de591a57c77e2ee22e0cf55379644804cdcf0bc86e4e8ed52290d9a613736820e3602206223f5699860ffc7d007dbc1e58f51a288ec2f1e5b52c7f48a3c21e4fa6d286682187b1c58c34484de3cb180143eed71a2e36b8b8ce345b8d44ad6178b6c9a910a9616d2f8efc5e024c121ac8d2843036502da5083814a2334a0fa3282fc6d01f31f21429683e41744cda50510027cbb4a099b43c7d4b41320ab8fce3414ecde179c58270028c4bcb04db4a2af52c09a0b7d76f2c120156d798881d9905e0bff03a8aceef48a07420146ae2c078c78899c580d58f274b1101a32917552c03363b5aae3403a6cb8154b007055c37a96001328bd548a0015d3f4c4f4000,0x1a9d741a43be0d8282cb77641d7cb97a4eac45cba92e9d44ca5bdd75ba19328fcbd27361c0360690e521e99babadc5c71afa1a4387d409f8b4870daeb3ef4bce125512deef1b407a7e75c035e985d99b3569725517a690d085cef76cd59dc9a3009c3b351148b5b486581c6b4070eca1418466e0193aa27135de3254f5b96a9964a12aff79709423af972fa924cac786d9aa3697b2edcb74478ddf817a488e2b733afa90e870d8199aa13518cf2bbc41b16571e77881c29acbabb103682e5f521206986bcdcb73e232aaa75d87a84a7626ef0eb86134fe5c1c446efc0bea38815b99d7a46f639809ccd4d84a3b1559a9ae0b8d033bc34f2651f97d469d2f5f7e908d38d7b9d5f510703e6303bc20133cb857a43de106f10cd479e518f659a8f2c6933ba421e1148cc37783341c60a6d205ec225d71c38b9da6c0ab80171b587e670e2dc29d9a2cd45b64ce3b54c8b69445e4aec12602480e7782252797d6ef041c0aa9399a87d19e5c2bea0f9b51a954841f2525292bac3b021bf91a4069078aadb480cd02dd666901806bdceaf482fe3ebeb52f05f802e5abbc09f8065ff66a13367e1da90826417938da4037050edc38006690508570e0c9595a0ce00184180d659a8305964dba99060000c1769005b6532da9780b4b604b9c000a02d59cbbc013b3431f532026664d6ae1c03a4c11554c807055c37a9900115a1554840015a1aec4f8000,0x196cfade4b7192d01333d6d01a0bdc638d2e35bd94c85a1075533a2eb384bd4c633f65d1dba0b8becb047b7c6e8d93a98f6999db26ce82cb3a364b24923f55ec944b67facf5890968159e4b088d54ba3215d81a4162638b8a3bbd6d17d6c65f38c99facf0e8fb9c5d59926517d676b1f47909ce8d63a74a8edd1ac6525302aaf58b282cda960968341337011298d92cb987a498aa27d30744712200e8088673067d717506c743b799ea0c4bc2133c94109792938be81d3cd76e98d034dacd95879f39420504b03e21a2e168087a82a6268c1ce204912ce021bd8eb31ab3d35c1869468ba6b32f6e7d17cd465f6cede49a7cf3fbea6334e02dd1d80849004b1d6c1c8b80cb2de2f90fc1ee87c5d21c8e69854c64360446ccc1c7d00a5ade020f781a03ec5f1e583c9458ba3c31cab7e98c784212b798388fc4acb5b3f10708bea663820911813cc843f20a5acd9f87d5a979ba480f908806360e1d8120a16c70334263b199f865416e8f33f0c28917b36421816a85fa9202fc0213a58784a003c73bc908a8076f567a10d0e354e98c2180486ad90824007e8332104580f95e63807b0219e6c700ee1bcac52401d000857bc9031800eff67a05d0dec5a98c0b400a6d5d1807c6977eaaf00e00050f7460181a366eabc02e022a959d8020379afaaf0038706f555e0035166104fc000,0x428db166b0c2051c5ed0e13807d75d7dc0a8078d7b2d7e18530b75ccfb6016ca2dbdf2a18fac4ca3e400f7cdbbc7a202908773cf1e03f7d2f1dd5800fa059039b002b40b95722804781642e380b2522c69c5c163845c2385c31f589fc70901f01d78edc6051b62e79b4007edddde34b801f43b216770053b772acc7008f0ec8197416559d8d32c02c873b8464c8641873f8c9403dfc2ef58900d4aa5d030881aabfba05fe01fba777abb0007d92ca96e0122625c0ad2402273b2a59e2c581570ab320c99ee79162c07bee57da5301487cb4349302908766a9000a5532b990e803d1e596a10005c93b6f41386418732881a040702bf4f9c0fc0a5a31ea01f97fb463c102099f5fa71001856ebd4dec03605d8f1aa43303b98634e01efb9494436051b62a2c7840a421d458d380faeba4a0f900dc1942e13201b0b289c1340388dd0b81d006167a1c02d00c46744a00d001d5c500000,0x19132858f3c79589903357692b1c98670eac61d8d317dd0cb97ece2fb9b14047db3571715ac78816e1f4ffd26ce1c3698a08d8f3855050f83ec70a1e4ae152ee1255feed0dd4fcc9a78a5c29389f23cc275191f5817972a2846f3110954186ff65df527c8b48183bb4f291546f85a9b44fd7430313428593d9bb2674e3d9ba824cc2b0ba68189004112d12e51a05207e616a2d19d51b4b84551d33987d488e43592f0950e85cd521dda19c8aa73c2741b27f57986e82344141cdd903e746ec5412069569bf4263c12f35e696a75233431100ce6cbf4d9a5b9cb06e90c3d238816997d8066f62bf79cff0d842d353de91ae115657c26352a104f69126a136d52e934d383c4bb62f8ea01bcbc3a01cd8e2f1f77836a0413fcef46b6389e7dab8d5da2e6ab811a89950bf57034e07e2030b45800b75e19a0acd8e45caef1410ec55b77826f10571ce744d620b7253c89981aeb8c2712602e75066623f639712bc041c3b336dab87ec4198739c0fb8830994f01f202e2470b43b01f55217d86900b39cc270cd0fb3798be18710d1ece78306215fe53d05f82ffabafb09f85f26773c1340cf2929e826401c2a59a04a02b93431208c80647966611500cb26e8021ec6425a470438566fca9a08605a8cf73a05c0c87b29e40b4008325de80bc554ff38c0158aa69948c0260b3deee7003c18fac53c0070c5b1cab800490303758600508d100504000,0x385896b4e6e324efe06e2da0562afcf11aa8c3b1ba3334210cdd8b9e6709b5b67854cba44feded619605e0679e632850a6e7bc764ea298ed712c974797beadd928b859725cab5da26d9c285652b1590680aa41f9e192e1450a6336213a830e0a143374f29030a97d69be2b01c2bdd3686f140dac2684e816f3a14ce9c7b4950c9986c6a06bfd2989659818da4990085c30c45a1f2f3696c8aa4ba8b101511c70294234a19d317312f641b28065b78e8233c635ce5503e790ba53b206880e34cb43edaae7097d07ce4bbf01180f5056f9de5c9d48d16d842539b1bf5f18506f6241403024d847050257f9ae111cacb4e3529c13567486a1393fb29f4d38093d0630124017393c2522e0788398124431d93fee908704f28253e90d84c22c3c81f40ed23966e3de1dcff0c8879e227a46348f2cced11b9e1e28e40b87083c432add2acc78408ffe1e40acda4bb7400146345ac17d628219b4430a84de22e0b9b689ac6dbb0a8113302c21d84e1d869347cff834806ce960286686a72fc660c3b5f2c69101836a832e9302fc1820cda004a0037e832208c8601a363611516eb86dc421e014939c20438601a0ab30860607c76180900c10f2f100fa03e339b681e43849ba8103a000b9f74205c18d5b2a180b4002925e600bd998a738a015b3df1948e0260b654ee5403c2f6f853b00708b28cab7004b3df375840055b4200508000,0x42b47b73b0c20ef23eeee0a01df065de40a8659d7b7b7e8003ef1648fc3008832c95f6cc7857dc53e9c58bc4b697ca863e193f4f900568f2e71e8807c065ddbb483bf75bc77560054cb770e52007de6c8dc8a011bad9138e18f0b0b8b7148b178b6d4e170c7c367edc2439873dbfb719ae0dfb876d033d8d5816d540ef84aef5a5c1c925643b35002957b2c6638057d565acba0b1c5aedd932199614feb25015067b3356502a0d1668aa40ef7d2bed46403710595272c2980cae84df0022df6349aa0c7c3264d3300a8f3da42530151e5b4949333c5197f88b401e582cb109a14abcd72a1002c8b5bb641386410133681a06a42ed74f9c0fbe05a29ea19ec6abfd39b078f9f5fa710019beac6cdb8032245949aa4332bf99534e02b47f510436056902a28784cf14951b89983bdf4a4a0f900df174640c001b8e68581340386650c01d005d22a1e02000b4e146200d00000050c000,0x4d8aa16cb050054cd2f02054cfb1e6064010032edb6d7f500539164efc3003f72e5df44007885933e740140eb867c9063e193fcf901d8962df9e8838a26da2bb4814960bbe756083e13782e86007ed6cbdc8a0073adcc389000d6db2e70f81c5a77d8e140db736805c240caa7dcfb719a7587b996aa0292c777ed2e05bd6af05a10015405b8b38402992b2b66385063d71cca60034decc594218f894ffb25019558b5e56501f5415f8a320f40f2bfd41814f8ad88a79405d40b2f4d28166056e499d0c7c326593300cb5a59ba5300f809af945a022d7f5fe88e00fe56c710ce14adbd74a10005bd2b7140f8640e932e81a06a3f2ce0f9c080f0d7d1cd81047aafe38800d3d16646cf0a0cc2b9cd840370d5b81a84332bc99834e028d1951243603e0269244cc07d5052587c99f63ca380bf00f27b44010c01b8e286c13402dec51980cc05bf0a1901300c885454005000000510000,0x4ec7096e50c227625ed2e0a04ee305a2c0a841effbbf80200df11730fd000122adc9f4e0074c5983e748002fb3a7ca86db99404f90678a37029da44c6cadb2bab042068bc07430054f96dce6c00d1b6e59ca400cd1db638a40103db2870f8004a3772e170dbcd6801c243b10a5dc368071deeb4b6aa07f22d732d2e107c0aef9a100148bdb833b829f3eb8f66a001a6d664ca10d652b2199321de49501b2501954db36552077be95f2a320f410abf1418014a9d8ea7c806e24b2b4e580ba456389aa0c7c3e6693300cb60dae24983bc8faf845a07a3495fc88e0a81f2c410e80419cd98213405aadb2e41386410133881a06a9a2ce4f50080f357c1cd83c7ccafa38800d39763a6dc0a0db6ba8d84032805989aa4332c099934e028feb50e3c2678a3e8d84cc1defa52487c83d042a4b0bf00efa943e13201be328d018002e91510810005d59a1a01300b4e746a00d000000514000,0x3277d4b788612b1421687076618c4ed8e0a0c4011db240115f514c687e822cad9854fb646399ee79f4e4503e617be74b1df0bc27caa1eabf70cf9148ef8eb01f207d3fce1c3089ac57bcb95f19465a7850bd63596b92d172ed57dfe122e28b4e68bc45b8217ceb85ab3c30143af0165042986604ac8d0b050b7758c1c641b50ab16618d36f05548d91886582994a32d3c2c52c35618d5faa0c3ac51ecb53e47365a586a72d0db94c044df1754e58529aa44261edad33474a5fd3ba6612d4a5b4d493200c795fc8da6a9bb72d51823b2bfde9a2d06a7c0cb644db1d2c780c88e434f831990e84420ae01a13485b94c07413a819c974a81c3b49729f10343a3105d2107010cc1c6620109975b8c03e869e8a2e387b222a6cddd8f3c0ecd5bc01e393c9eb56c3c206a36f1746680d1a26110c00406f6b2917608a9ff5f82e710052ee605b8368bbd398b686f6afb5016032991f6d029906850f0a051822a6f5a909e06d8efb9f134082ac75082660956cb18437c08349e120690378a3c080c59375f774018026ca5a9f82fc016a1dd1852403664b5909f85ee2164a13716c582e102664632855e84c8019babc6069002f4b61c0cd16c4f2db81842fbbed3a8300017a5b0b04085f5797460760cd6329ec0e8029cf5958114370a2ab402000073172e0280c82c29d004c2ca165b4803c31f0ca72006916549588002000000518000,0x1083c4d8fc30815535b6b83b02bef36d7050049656c7e00803e82d723fa802cb3b297ee809c6f63cfa7003612ca5f221d7a44f1be4010675b1b77c021093636ed20307e6bd5d0c0138e57ab97c013a8b1b714801dd9636e1314203261dc240831cd94b088136bdb1e5eb02371b652b8a00c3cab916c601bffd8fad5801d47b6b594001ddf6d6b19003736c7d6301af964f1ac581083db29552026fd363ca58046a46ca5418013ab5722794036d3b1f4ec0027576d69aa00640edad336007b8d8fa66835e009e34cc02125b63e9260581d6dad1b40ab84db5a2d0126c1b1f44700e92b5c886700c3deca50b402685d8f2074013a9b2940e0760e93c681a02e626bd4f50088dad8d9d70110b9b1b39b004e3f6366dc008b6ec6cd3e00ec057a9a785107c98734e0210994283c204e4628545b409c0e50a8998110bca140bf04350944810c01d77e8501cc04e9fd0a8100098fba1500180c4d14280020700e051c000,0x7293b56250c265276ae320ecb60335c041419551ab8c81532aa3562500418944a84df20ca439d893d1194873b8c77c32a50f718ed25b073ee01d58ca943d893a186227fa137090a9635718c481526cee31844c5579e472f598ac5ac8e5d80a0631700b8a13e50272562c29bd35c02b28553c7b8c552316a0f91ca5863011f2394642af83dc62830537a79c94cc0aacb571894c14e43ee0124cc5bcd64723698c1aec8e45a0ac0dd71888e14e43a725034caf975891f3995dc7b123d42d17b170075c65771ee30e6ccaf975c61c405f0fca1334e06c0a54264360d76fe84c784b41004e48b696c0679c91332d839d3921f20cb0f284c2fc026874f784c804ba79ef086001a813de00100d240520000,0x1509365723e48a5754a3e7c80ff8ab5c8d7a161952b919a82bef2572325c7aefdae464b2a723b448c941f8556b917f82b5e65722ca05743cae458d8f38db5c8b1854be3689162c5129cd722674a7291a3e4cc13afc35c881f2899968f90344e6c25721a84a1c45a3e34e0fd65947c34e1ff7e68f85b42c3fc51f030057568a3e0200af95947c01215a8d28f8012388bed1f001c537aca240028dfddb47c0023bf374524000,0x122d4a5ae4140466c4b3981508f2316710040206fedb9fba037605943f0c05c3cb267ce87793938ef90289c42df9b8c6762bdb93550cfa283b869708f56173ed0801b922e5d98e02de25cb32c00aac3bb965081526970cc97102e627a592822d145cfb120ceef43b85eb1a1e386e4bb0297260df9714064d9dc32d5807994b965a480ce2172eb3202d862ee5646211124f4ac5845a10b5e56508ce1966ca3211e552cdd41803c11db6a76005bb8b274da00b4e96d89a10ef36271933022dc259ba53045bc0b3645a0909296bc88e01ebcedb10b4041b6593a100065b4b6d41187a6c938c81a11b732ce0f9c2370a59c9cd84724cb5c38800d3c16506f601a2d2c98d84037c4db71a943dd3c9c734e0816b9512436102e62a1c4cc2111254387c842bfca890bf00f5e74520e601b9528c013403382518016809884a2601300b4e945200900f8e0528000,0x64776e744d7a4939ace59aa891109dc7b4b9257fb3b7684299e49730cee3966ecdc19a872ef39bcb2e8e3f3f37c650a8d789748c9d516922e9592ea19ce560b250c6e003c25eb1ed1696a6bb04ac2a0f0d714a4524634adc0b842436359e16f4986c4b232ea4b30bd63e763725d22c6515280aa658b18dc0078aa583416931794647cec419828311c4c5b544f9173e906589cb2e8860d4537c5d496615a684ee370ba54cda367895529983da2d2d551b46870a62ea2d15c974bbe44722cd938168742e1090d8509a76ab4e34a0d8ecb31b544119e41b173081d47c4b2aa1034263e662e8cd010e9835018001f5e865c2e704f432f085c620159dcb0b7446700aa516d14280b6aa2c00f6b60cb85321eeb61a80a3013d0cbc513782777f7442691cf912a944cc54c56ddf093010e9834f1128949a378620e1c69c6cc03f636515ddb87d49e7d4aa70f907bad869e1a4285016d4c3342681e62f061c960bfb8f0c099a05154e17e00b272d8427e4b78a55404c995a703ba0668053b16c40c900a49edf0186328e4552030002c9cb630480049f16a207d00b42ede40eecdff654181d0007acb2c017800cd76e00290debf2a9004c1999c553007036f44aa90048643c15820035a298052c000,0x12065a5ce3be040cf0b9d7690851a973ce8600a55ee11cbe150f25c6b8e005bb4b94712002e8b728e1f167806dbdc2e194724f2b849a790abec6d013b5df6fed7a11200ee1daa823d33dd03420070cfb9565d0cf7056f6ca602b07aee194200ab3ddbb2643bf5f9e864a08b6e96ecc22102e2ecd17ac2146a59aae28077dab695ab00f549644b3c016fc2c85646194724e12c58196f1b7655208169f666a5810cba2d0d41803c0b5b52760084b8b254df00b7696409a50ca48270d330d416e643a49845b83b5d46d0954e768a8b413249ed1911c03d555b5a16805a4cb1f413877ebf38a81a6a7653224f502103fda41d7042118b4939b00cb316466cf019812c90d8400ad65db1aa433c949c434e3505b95283c21032dea205b420679d450998428d4a8b0bf00efb54500e601c3328bc0e802ddbd1700cc05bf0a2d01300c84945800d000000530000,0x7382c55cf0c20ec1eacc5fd41c9795973eb03864ab267c88cc045432f90059f0abc9df03848ed793ab0674fdaf2736016d9d5e4e1b63aafa79dc2435bc759336809878ebb9670924c95772cab19592ac9992a4215b51332506a282b3161110966690cb636490acce965a19b175dcac6064b16b2e58b8cc05d46ab161ab22acb9548cbe7f99d2794afde74864d787bbe777299a19289acc533235c9951aa6603fca6b2e31507eb3d66256b0f9e3ac98a40d0d1b573947c6b8f6a1928f07bb6d4323c206d91a9505b43a702d2a07c867389a5409907f70d46a10c0e258a8d409a05aad52a007056776a260010709c54320015700a8534000,0xe6b15aba21841c97f596beb038656b257c98709c5644f91192c5a861f20c5a46dc93d11b5d69bba74333a405774e6c630d46e6dc3ec69dd4f33848699cab226d00d4a1572acab67ec2ae3592c324d1592b2546a3a2a2f64a0d30dd64ac2219595ae5565acd62b5c6ac6064b16b2258b8ca9dd45eb161a8afacb5548c60fb5c0a6bc3ddc2b954cf871ded72a99a194fcacb533241153513a6603e1b2b2d2b587a75d6445250f542ac94a40cfd85574147c699caa1828f31691b4244360f4eba860784d5ff4d1f85f99d211a3f0990ac33544e04d630d468f404c1eec3517801c38ebaa2f0010709c54300015683f8538000,0x413e836d30c2027d1adaa138054ec5dbc1400aa8fbb68150bdbc16530041790228c5f2004fa3db7bc7831fc4bb7769063e2176ceac17b882c7dd0c2f224516384809f38b6f6d0063fa776ed540c7c7eed9a5c2f717d8fb4205e457a2c64a013e9b6d4c22027d4ada57f8054f3ddbaf580aa98bb65d80bdc17652b8a1790ce8c562c0548858d24980a91fb1a4802d025770a8b4178fdebd511c2f219d0e206806460af132800c9175e25de5a01dee48b2400851d72151031f3797828f01521b43a3c202a4ae87469cb4095cee0999680779810f906521f42817e01909293c26403227d27830168077a1203a001ba747c0260000ac53c000,0xe51562e2a138ca2b25c5c1d832144b1a8150bdbe1637004179062879f202f20c5b4b718320ccb846bd0bcb016d4d2e17df22dada102f20c51432505e424b6a624063eb1708bfc179632da57602fc9e5b5ae285e58ca2858b0bc9216deaca02a65ee114fc0558a5c229605e604b6f5190beaf963ca0c17ae9289533018fe858d2531946c0b8b480328d997148da17bd92c6d11c2f2c650f2068328f4af13282d23f97365b80cb032bc4b240311257215e03266c97928f063f2943a43665156277469cca3664ee8b6832108a1d0f906608942a17e0ca4c293c264b48fe51e826832aa4a4f03a00c35947c05a001d80540000,0x8548c0bc60ec1ba105dd40a8383e42f17e1b34a21774fb667c012815f203468a5903d1063e18b2373616d1716f6e1b1a3452e51c26346a8517384868d17b216e30c7c37648cee254edeee193a1bcac5ca325468d17a2d64a0d19e1654c4818fe62cb16e040342643ac7c32c1bbb858c90a9996f6b1718f9b28c962cccfca5731f3837a0cb2a35c06f2b764269f0de562c80d3a31f2a50b9a719ee54ae532807946965853a0f215ec90a421e42a591947c68d14a1628f07903142e4360683c093c5b41b9d451f87c837958a16099071b7849e09a6693e28fc0e81e46c51900703795ba2d00186f2c945c0015b3d20544000,0x4a09305e50765a3402c4e00806dfd9793f759a5b83ca7ceb3df19408f901a3ea2ca1e8831fe4593b9b06911cb977170c826172ce151a3ed28c1c243473fd98371863f83b2b6770d2227730cb06689cee3d92e1e4de5cb325468e43a3464a0d1b1f664aca18fb62cbd3e4cd2285c726d0379e8b984d086f3a172e9991901028cd330cd0665751f3837f10b3237b06f8f96606a50de682ca0d3a3209850d1a719ef8cae9328079b7165e5780f20c2caca4e1e592593947c6911ca1b28f07937943443612dd009505b4b46804bf85f8379d0a1b09901a4be4a80e60f37d28cc0b4cd2dc12c009837970a3400486f3294600015b4200548000,0x1a539b5e3b71949d23bc76d0271363692cee5939ced0d9c2750291bfb35162adeb4365826cc3e692cab3a3914dfd94282c739c6326d04e71b8c64b9cdbdd530c94297b112e52d07bcb3612a531b913c4b54a1108d5f5dc926343e28d5d20048ba5601a1d0bc957c2543398848c67084d38aad2f1d06287813da1a08cf356fa6f40d37591e96a7ea204b92bb8f9c66a6825c9f10f8303c253d41a441a6ae7822f702b094dec4824be019ba4c38d93383612227d96866b33914bef1cd4a79fd95379a715cfeecbb33615af495da65005f7292d4c8c7c66de0198a8cd35a3482ef1ef59d8065782c2dbebb4ad6660a69a415112317c34929aa44ecd692527319582938a3c1c6136129240483b1b5723b077fe780645212e576ce08864ca36da190fc734fea6f21b07b5cd80641c13712cce08041b899e128f78469373571e79314516863c51cabae9bc784106d2da40ea02663f3381cdaf237c73638e090b66ce06d40f9599a40d957ace139b1ad8340666fe3550657b6dfc6a220b6c54d8d395cfeeaed0a707213369013f17dc2ed24276d014552704c95cfefaee0940197b66ae119218a8af1c21e1c6c7d3784300d545b5706e07340e6900d7159ce0e6c19a1c6379bf831da5283a9b06010a1ef78e0630dec2a9bc0b42edc35a481419efd7a4e02686e2f36fe02f69239aa6c04c30f44dc60068d9f7fa9800b9b2ad553000951655054c000,0x10f7545a6430841603b5783b07829f61b02a0345e2d89f860388c5853ed85e0a0b737ce863fb934ef9026a380e85df01e4c05e43ab033308bc2736123f70728e4516af90d11c7042a7e1b6387c85091b7570ab1d909710e130caa92829c24d4a059c436809f7df3756bd079037784d2e0cf38ef219dc48fbf9b6331c6047f34465d10aa76728ca121416ee8592e1c19fd05325015218b59493082de76a08da0ccc22c0d0e81c1ffdab210058cfdb6041180b4a767881d0caa926850340fcb859e1ea078bb73603ae0790376067100cad92d58d84194a45a81a9406473b5934f87067f34269c0e56d2c34ca0359159b996e00c9b3b0a2c901fa276c45440ef5a2d5ca4e07c435a61484421379a728f03f0895203c210832ea805b41e40dd2887c833308a51099022f7f53e09a0a88ce8f00e802f0e54f809831f70aa000481529f52000308f29c550000,0x10f2385aac1d9a324cc3882807822761d02a0cf4d2d8dfa01956bd813ed805a98b747c8863f59354f90116ab2e95df00f82c5d2bb483c2fcbcd75632b2238cee6c21e570e71ca42b52220538e054269c3671710a1fb6f4e1b0c842283dc240f30bdd2b5e847033ba56aa07993779ad2e65b4fb19d9dc43caf9bd335056a4743665d0a84dd814cb021440ae7193a1958fd07b25040d57b5546d082f316aa8b40d6a9ec3d0e84426d9af213485270b5e41b012e9f67481c0d727e62d034d2365e1c1d701fa27b5539b07964961c7100c8302c08dec194f95b19ae006fefb7434f066a6735469c031e2ec3cca009569dac17780cb57b022c9015a9160457803e2f2d60a7409a67d9d94803f98f98928f3466314ba2da68f63e9744cc1d6cfd1d87c96bbe7a400990669175440c06548fe8e40e8ca41451c81683200caa200e012e9f51800200f40c554000,0x10f24a59f430845aafb6183b077cff60102a01e0e2d3dfa0199de5a6bf0c32d68b0a7db063ec9340f902633f0de1df04a4b21ab3ab086f48374729117d486eee4521a640d11c7042a4259b38b889fc0b7670d8b17076fae130caa6281dc24368fe1beb68098cff3766bd12961666cd2e21bd2cddd9a845f539ba331c8b88f34465d10a6276accb0227f0ede193a1bccbd03b25010394b73493127cf66b88da2195c0d7d09a45a679afa1008a134b5c41b00b8076e681d15485e6210340fcd659e9ea0420cbb4e3ae07937f60e7100c88a2c1cdec194f25a71ae00642bb3d34f8ab7df31469c0f482ed34bbc08bdfda796e037c67b0a2c906df016005780ef656d84a7407be9d9f1484417539a028f03dfa951a3c210346ea785b41e4dfd2a87c833488a9d0600707cf53a09a15539e8f00e81911452a816836ecca9e00e00b4a751a00308cc2c558000,0x120afa5ac43099e5f3c0081501a2df6c6fc301c49ec39f6c2f0445af3e740a9a3b757c906dd9f358f90067faaf35b8c3c0e21ce3681a360fc6869732b2ed8d0cee1aa11ce7198e0658dde6b2e85df2fb7a6508b16e96f4c95151c4e7a99280f273de6b120781d037a61135b8a18d0bb066ef271a16e03542e1bd2d2408648bcd59e0bbe89738b23162e26e7162e1bfa64f52c5814722b0e4a603dfa96c6926653c0f0010e81c1f85ac210005c0fb7540f8b1a2b6bc81b0c83f26b10340cfe35871f387daa435e3d43517678007100cad32d60d84086a5dba9a8406479b6334e87a47135869c66c7df000ca0380741af16e00c9cbb0e2c901fa396c6544056b7edd4a461dea85ac147c420149ac28f03046547643606aaf2a88784bad55d0887c98bbdfa11099022cdf54409a0a88fe8ec0e805675d510098133f7a9c00280b4b95440010366ac55c000,0xe8f392f2a0ec3475c57940a83295cbca7e186f5995e4fb667b952819f20372d65b6b718696b0b6e6770d1a296d8cb0254752e1993a3468a514b2506dba4b716240c8ff96e0b70240b92dc9664406a25f62c7c32a98b8658c8c7c49454b161a3542c7129831f1258ea1d03beb8b7241b06f2b16d881d1a3542885034cfc165889f3837964b1c37b0707516e26b80f47c2db4d3e324165101a71a46ecb1032807912163a578105d42dc0a74210765b714846dbd4a1f28f082db144043668f3929605b43468a52a07c838330a1f0990652b94b009a0de5629500e81bcb251081683c890a2a00e06f2b14520035b3d20560000,0x1205a95d242703bd40bcb8280b762d6eafdd16c7becf1f8603e065e1bed8852dfb9d7d10b1aa766cf9d164ef2e19f2618f87d05be401e574ba37a2032d77748f1e0ef506f31da42d899dd0b97d90949b9a72280e46b792e38151f66e25c482c68adab387c31f0da08709028d196b6aca102d7ad4d4fc43b1d5b0276032a4cb054df06440d6ca9a50190f6ded33e18f87cd126601e574b424a603caf76a69000ef412c2d16803ca15a8216806e74b0842000b79b6f08210c81de691034123fe5a39f39a4502c373c1078dd16187360caf6ed90d9e02e165839b080bce1b7d35186659734c69c04a42ad5cc080638c58096e00caccb062c901fb276cc55102b152c00a880a83edbe149440b4c99f28f03cae952443668c54a97069c1de8252b8998077daaa007300f0994a009a01f0329480e81904c55180cc05c2ca5501300c87b554007000000564000,0x10a365de641403bdf4bc48150d4e356f2fdd01e132f09f8603e0c5e2bed85de32b767d38b178f73af95653b02fb5f2618f87d063e401f7bcba17a2028d99796ed2066616f11d5835387dcfb97c06e75bc87228195b378ce381778cede1c52c7682dc4b85c31f0da09709033e4f694aca679572ff94640634d5a8a76007c0cb044df0bbfad6b89aa016996de933e18f87cd2a6601ef4cb404a6028d936168b403200ad490b403c26581a10005b27b6541380b79b6f28210c81d267903412345db01f3819f61b0c39b3516b17fe710019bead38db803261db21aa410d09b7e35187a09735269c1bfefad74c080636858696e00d348b092c901f82d6c255e0ef3cad98a560ade65bf949441f0e9ab28f03ef7951e436051b2695c4cccf2ae51d07c81155aaa107300f0994a209a01f06294c0e8055f154f010005aacaa30068219fb556007000000568000,0x14c6195cfc2703c6a0bc98280b62656e8fdd21d81ee89fa0195265e2bed85dc89bb97d610a3c7678f9d2c4e8edb1f2a18f87d06be401ef4cba27a213b5e76f2f1e0f1996f0dda42d899dbbb97c609e0ba272906f21b78ce38151936e69c3e589d85ca385c31f10a0e709028d196b4aca102d4ed454fc2d8b75afa761958e0c364e58668496089be02af76d1135e19473cd1a6601ef64b4b4a614564f6ba9000ef236c1916819a155a7a1683830bb54426913e356e68270dbd4a6b50340fc985a09f384206bb523c1033f3b60a73602dc76cfcdd218fa45841b08064fcb5635486657933a69c04556ed34c080905cdaa177837a80b092c901fb116be56b0dbcd2c04a881de785b114ac40cd09a828f03deb15224361032eea8469c1e332d290998077daa9d07332b1c14b60c00ca93294c0e807e02d47013431f0ca50013063e6153e00d00000056c000,0x12379a5ba41d8465cbb74828067a276eafc30e1502cedf6c190f65babe8835a6bb3a7ca86b447390f9011b702dd589024b8659daf5856db0b3a5b8072b6f6eab490fa1cedd16781b8505ba2cc8563e49c858b08b76f6eaaca11aceeced4b01c5cbdba27c83ded4b744df0a958f6749b40dc942dd534a2a4cdce426604b5b7b754a6097ebf6e88da1261a2ce91682b84059da1d03dd60b754200641f96e8827112c42721034263e05ba9f38474d7b3a3ae0993416e87361579dececdec1e98fdba9b3c3330bb74354885fdf39069c10cac2dd0ca021b025ba96e03d40cb3a2c9081f8f6e8578108e0edd4aa21fbf5d9d94ac4718c9c828f0a078753843611d35ea305b424c34546099856db0a8c09907eaa953809a0f5032a300e82a563d4601683fef3a9c01986b4d751800d09253c570000,0x539ce97daf1e27d692df5df022dd85d13b48b8970b8672f867401710e450e3892e8dc701903a5d0b890b2708bb970b87a0793d6e1211b6fede57f8205c45a0af5838b57b7b5ab071721678b490e3892d096781b84e5bbacb4328e49cc58b08b76d6fca7e105492cf54b019e6b5bea76033733b474df332db190c9af0c87aed8134a18fa5ce6a6604abdeb7f480082d1967c8da1035aed2d16819fb3dbe2168334dbb4c420063f276be8270dc36e73903423bcbdbd1e08477a0b733ae097cb96b473666a933220dd2195325a51b3c328f0b4435487b42939469c10a35ede0c081f2325ac96e03e824b5b2c90296036ee56b0ef7d2d00aa21de4659f94ac46dbc9cb28f08b76755634e107bf2a345b420678548899838b57aaa0730665f152009a0e3892a480e8ccb6c549813432074a8f019863e1951c00d000000574000,0xabfb5c609f20d04158c110d9a241b1ec09933fc463da05a2095dc7b4038cdbe98f680259adb31ec001b37db63040014f980c578000,0xb0bc00631f20b9c140c190d9755b01de09912c32842005a1a693084003834c5410800246583418c00192bfe042000143e84057c000,0x99af605e9f20335ec0c210d866bd81ee0990ceb603de05a19d1507bc038338860f780246443f1ee0018ce4d03de00100b700580000,0x6b5eca2f6001314910584000,0x2e69b2e008679241c79790c26aee67942170059d4f00c27c6ef82d3c84e0eb18fc0709202cefb80a0f2377c769dc1d86fc3fe4b8230148cfc2703331f5db52605430c15ed4bfa8e74f2dbb7db0b2effad0f9924838f0fdf2070852f0036b48b6f6cbc6d00100dac26d91000b37805af80010570135ec696c9d686bd110ccec96d4563d1fd941a6a2f05d701b4bc64c66da969716a8afa92ce1386f976ed9742cc57e9e326c597eed3b64a916ded87ec943843b780185e45b9f65e30880809d613609800583c04bfe0007fb8057fa34b7ceb42ff05b7e464b5e38bc3aac06bb763cd639417623265bed4aec0b5427d495b19c385bb76b3c1662ef4ed63a2cc01e9e2c5c8b73ec3f58b1cd3c5c00ab124844f2f15483acb4b01aa540b36de0253f8ddffba76a7e6aefcf9414de059c1700a9646f012d3c52c136ec7c96a4902907f84d46663edf6a4a8c8618e2da94f29cea45b769be165cdf5a133249089e1fa66052f03da61f40a1a877e83c204acfb4cc73607540e858dd00beead761aa80cbafaec34f0e0eab0e469c09567e998c9c0ea5ad0b18000cd4daec2e102fb0f5d85b61c1c1e1c8b695c1e7cef11f80c207a662090181cf4cc3e61bf0fe1907c8352bac3208600761da1608b00e8ff42c0ea29781e4781d032b66c3900b86552f87200107b8dcb14000,0x387045da87a2041860c16f306d0a0582de4add6ebe97bc79983a2e0b7233580b9b5ae450a459b82dc4ad79fc6d6b891a0683d2f709b059a97f2e122ad9e7809bc457996f01373ca5517d676e30eadecc2ace81ff6333519c233ac3f0ab3386743adc16638f39819a8cab1d375770594c4e16bdefb2512d9b0e02624a67de1b6cc482ae5cd8318263e5bb325300cdcc05d705fe157261c44b643383a76416c62408d30aad2ca2282de75a4b1e10fc94b2e6a613b3d965a5f3fd6d02c64aa200cd458c156e378b6b164c7b538095969734a6db2b29b9e7764a54a93ac41c44a85370a676814fc2d9997252799a5c42cf64f2913647c189b032727764135e1b481f0aa69c9b05ede74d297bd1dae099b2927533513345032be2da66057c01db624836a789b9a469146cd76d88a4dc8006e69120535fcd6721bb059a99244360afb8f5c07361117cee48e0429387da01b289992bb923606eb75efd869c0e1746f3847808c17da00868a6c118b610c05f9b379c162c7051ede029c3a2d2dc904e8394ddb8209c68914f25c1340305deb8013847590c5b02681749db9203602e57f70406ad3047e4b80cda0683bf60018931897be00256d858b18000,0x387a1dd557a214e97abfaf2b0809c97f5e40dd6ebe983c788e146dfd71c939959acce380010cb7f5c303aee06b3385da0683d30709b06d597eae122c05e77f5bc45435aefeb73ca5eefd666e302db32bface36d71d34c19c2ba5e6eaab2e805582dfd656b536a9a60cab20ddff599932bd237dfab25132c30dfd624a680b1b64c482abe6d82d82669bd3b05b00caadbddad5fe155eb1c42b64335c4763d6c6935192feacf926aa7db259e1599c1c16b2e33a5676b565a6db576c7ac64740e6d3058c0e81cd7eeb164be3137f559697dd66d92b2879e3460b54a8f47aec42a852ab60763d4fc6e352705a798c88eddad4f2a31127bfa9c04898af6c937c44cddf05a6c0c9b35d8f4d79b8245b5a99b1ab10b4c1334356215fba6605796ddb22480d481bb7845c141d276c88a4c245aede10ec53638d6621bb06d5992043609afaf6b4736275bced90dd0275c3d8f1b2840a83b643536eb75efdc69c0b8336d904442bd68d8f086b6b8e97ee10c63829b6f01021d3496d901dc5893fd6603b2f48df920074041acb6c80a4144926d68139a9b54bf7026816ac5b640100a5ddf55401e2b39d6480035a0683bf70018ace757ea002457308b1c000,0x2061a2cfa84e00b5d7a290760172ff4520a00197ce7e3fa803ab7cfc7db064d3774ef90016ed3455e8802dfbe8abc7805c51d1577c00b981a2aed20983273c1c701900c5d33848061dbcfa6e300b8ada28d7a016d6b451aa8019b467e338403a4ecfc65d064cc574ec94016a8f45189002e0768a2ff00626bcfa5eb0066839f8b6300ea5b3f1678193795d3ac5805c77d1456500b625a28a7e0188cb3e94b0019d867e279403affcfc4df064e5774e99801819f45529802fff68aa400060cbd1546d00c201a2a8b4097d933c10ce192e1dd32068061dbbde21b00c3457bc34e0188caf785b403135def0998082acbf30860110af7e6074001adcb20000,0x809da37f61bcc84c7728c350632c9da1861329b45c9308d17b44f80611078a83eb741d8dfb0de0280b21e6f7c2101122a2932fa0082d45fe9cbf745a988d417e19bcf51b6cfa221547f759f3a45452620be4002767dfc7b00b502bc0cf5618cb2367de88c893e726bc3c5f6ea5ff785180329b48ef837ec3b805d3082afe303ba4c8a899cc17430b5181a74e5f16a6274fdc8a6f3d4edbb890e2d60dc870f915133884e1267886781dbb064f7f6adb71836d5b6106d9194387ab8da02516f5801b18914456a735e90a3c2e1368d231f2ec00d1523e01b365a102cfed6b6331c85456dd36531c5ac7b7eca123e04b13d9282d666f091f8045823e113ed86dc1797a7ce16b33b844f74d3e5e3049ed436e0ccbf3d4345c5fc967690db8cb31ceb82d740ece1b3c5ea69d6d3610bc7b17ac69c01df6b4c890603759ea191a40ad5fdd1224076fbfbb24430db82f10086c03cbfebb903c06eb4d441fa815d91bb03d4101a8371479e1b7ba6228f0806e1ad3418d00ca71ad630d6642bf7385ce1b7196218b68324d0d680d8864b3bad81a40c7c32f542fc16f4368103e001a57d0a079863e258740e60b7cd742014e18ffe61e82685e990c9c019864b4193e026000000b24000,0x8b904785212474d1e70b420cf1900d7183b37129dc4506c16b05792a0ba47d6e6d04140dde78dfe80885b23fbfd00622a4733120082d48269ebfa8b386cd487db1bc039b72f9d2168bf6cdf24455426243e407258ae167a8994573ab4f44312d89939e0a91640ea63be0f698960576fa459e1a9aed243d303809d261634ff0b3a208fd35ccf7430bd36bb54e3843d3f36e9c3e4280e6e3b8508fd35c50709022d61bfede20f06b7935ba63698ded23718027c8e056c898e864c0ad870eaf2f481af41c061b0935accb70a6056b098a67faead543649ad821a2a45539e65b42059f24d6a6708a9bbd9fccba38bb2f72d94245539e26325005578e143ed80281dbfe7d00db733308f9c5b9e07099da436f95cc93ae002925c0673b0dbb03318e6c2cdda6d11b0859f4ad573508bc8b97b269c01e4f75e49200888e6a391700a6f0ddb22181523db624380dc27313486c0370ae9a8c9c06b50daa1800c61a3bc22e70dc3071385b40375a69b8acd94d04cfd146015347b8826b0dc0a31284cc192ce6b4869006442d580c1863e917b417e0042d743823200fa7e75843831f0dc3c086004725a0a0790c98530f80e81652f67a00ac5ea68c9e013063e55936005000000b28000,0x2016e4e11782928ca9bb0ef86427f782dd8672794f01bae4bbc48d4575620a321c9ee93453fa3589d0c436be6e4b97ce4eb1dcc7228b5191af8e38203593609c3e5bbd463f38486814de116d6932a17bb2da01a05cf849b0e4c5a16ebb5e919e9fe1369da28c0fabed2e39eb1b801a2a60a8fea73420901dbdd36638bc79fb38cba39e93b6ed9425de43e3fb250016d8e12617928ca9ba2c2264288f8317842d35c7282ef4bbc63d465d8101affc9cb972f19d3531714436d1ee32d585a6b8d885a48b40c9ac8b3c2035ff60d6465b6b263d2c580bcc3dfd49eb49cd1c929331a06234e524c05e6d6fe23b19ecf4e4d4738d0347a748da0c7c333b511c2fbbfeab21685ee64d3442011511f82681a02f2f76e081ed4e526b28fd436dccd7a1f40142a3a063cf0ef3231c878405e6d6d80c699ecf4d8118680b7b1af43000285df4105ce1de53e388b69958bfce8119065331a662180db73f0403e41b741e9c0690377b0c110bf00182da0e0f30ca39f1a81cc194d2636826831f18c0d03a06dd078e0026000000b2c000,0x2864dde147829d9f31ba8ef86427f7829d865de246a5bab110285e15749a29fd1ac6e8621b5f3729cbe2d4646beb8e085bacdd570f90c26bb9ae172ddcc31edc24340a670836b4c4ff3dd66d01e2bf5c26d8748a10b74daf48a303eb034b8e78c2e0868a982a3faa2d08178f3f67597473d1fee5b2856bb02daf64c97790f902c94031a6f7f927a340c46a524980be36e164760da04fab48da22cbd385913618f8667722385f77fd5842d115239b8682722a23f0550340d0a0f0a1ed47291cd613d406dd37c0a7691a2ed3534eb84597a7019c7431f0ccea3880bc919a6a6c222ccf3730d524595660c1a700c695db920780dbf9afc3e803e6b376c79e1e3746f10f1c3c6a0c7d1e101799db8631a0ca9936886001b74dee80b9c3bca7c7c16d32b17f9ce2320db97f7103fe1b6e7e0907c832128d590d20c7a61b8e18b0ddf8305c2fc00ba568483cc2da8acf50758651cf8d80e60b6b0344410218f8660701d031fc3c6f0130bdc6992c00d000000b30000,0x2c5a2fdff82e9951dfb7d05022f34f7fe06e62dcbebcc0a8d9f7fda8802118d57b7cfc317e04f5e5f6c6cf83e0fbe40e8c73dfe7a89e3d67b66f44311f917a5da48f2662883ab0f33cbdff75123f117b7ce8636a82f735c8a7462dedcb8e0e829bdb17171db667918e1222f8ef7f92b27902bebc2530ca0f751045a06efffbfe88f3ca7cf5e511c45f41edca1008a8e7db140d9819af8ca81a2b6aff554f9c3690beff1d48c6f47db339b06dc4fbfc7113194cf5e0e202f71debc1bd88b2bfdb334e9b514783c69c0e084f6cc8d21998bebc1171a3bc7c1e21b0db7dfb6228c1b491f6e4504d18f7ee6899c996d7c8c1330706f7b622180db8c36e43e64a8d9e3287c83293fd790ec06ef87b7c17f69158f07c2fc17771e8802d990ac3de904d8bf2f791809a0055d34400ea19553e3281d05e5cbc6502d063ecf9180011ecd0cb34000,0xb8f6638018aa8ca4c6dfb120e4608e025e61db637b6cbb038cf0380574c77279edbae28e4614dba5b81c7b4fb76b3c38cf036d56645b6cc6eeac7ce3d98c8d58b1d192fc00ad7478e5f6fd594632abeeea960edb57e015271db6afb6aa323b94bf809450772b5edd2830e4644db74f91d19a1b769be38cff36d93687464be46a66080cffd7b4a6083e97bfa8f626816f6c91b41bc166fea2a86dbd7d774470bc831aee87422a4536c906c568dfe102068ada2fd543e7081a07bf877826a8cf6d0eb81b72a6fe1cb068d17d323880bcb01a646f622cbb36d0d70572b7e0c9a7055217da722e10172f914436107d536e06680ae05a878c0040d03db017b314fb1b782e3105b6f22c5b41bccbebb093036e54db01070790af8c61f20caa635d83b01bc35edc06683d22fc640bf0666118c813200599343c1202a90be0781d0320c0c6302d063f2991601c08cc2cb38000,0x277956cfc86133e24d9eefac1a345b3edf321bd6767dbe4c68d16bfb7c82a36d1bb8e865cbd0aea1c243bdfb67e308868fb6cfb596b3df959eeb1d0de56b3ed62e347db5fdac5877afacfc55206fc2d9f69af67ba7b3dd33e3475d67da66468ebabfb4cc0efb359f89260df28b3ed062348ad67da0859f252cf740d8d22b57f681a5faa1b3c0f501cdcf67e1ba439a2acfc3598730ad9f86a30e5b8b3f0d3a330e35f99a704ba42bf31e12a36d18c417e0df85afec09a1be515fd805c37acebfb00386f2b57f60015040d8b3c000,0x38b2d2de886131796dbd10765749db7820a0c64a96f440a98d336de88020a6dcd704f9062a3ef7a1e88c53cfef43be18aae7de8769315887bd0eac56e46f781d0c27f89dc138498bb5ade8624316307bd0c226316af7a17acae9f56f02ec18cf82de85c50a6665704b1657452b781594c5a7def42a918c74fde852c318077bd0a32634a3f7a141829b1fdc126618caf6de84a6316f07bd092657545b7811b4c60cbef422d18d50ade84470a717570481a63752b7a0f9cae15bef01ea18dac2de83ae31b8cdbd0736637bbb7a0e202933f5c11a716bfa6b8221b2d0fa77043c25aefcae085b4b5f7fdc109996c17ab820f92d5e7d70417e00e238b40000,0x85978f806166cf9fbf28c2a494928d4184e33e099ca10621d0c018060ba4a58a69e414199a3ccce8020bdec9a78fd017d023505f6c56b005edbe405b463e116ee8f8181c42dd33037a3509b8c769afa86b550ad723e516921bc887c02d11305ff3505a10432adeecb3507c0c0cf165d15ae47b3ccb037910f6d593a60bfe63bb2511a46461162aa3cf51af8c482638ad4357f84c2822c62f59141b5e015d315a6f1ca0b933065c34f17145e6c02ecacf1141b5db559915a6f1b10b1f303e631d162ccd1506661f3971008e213cf00b687c2278b254cf3508f044f0307089d48cb75cd7c39b0bd461a846f617c0035f0d7056f505ee1a7033f8cd7c23b065db9a8445c679c72f7086c0b2f1eda8e399f3f7d9e1ba2e20119e236a02abff7646ae4a49463b8d399f04cd8814c8e8600b6a28c19fd337645044aa7663a099832504d410ec064271a7819a67cb52f6c2fc008aa68683719013cd8c0648655498e80c00baa734341202fa0463b81d032504c7702d0bcbf18e801c5b4f20b44000,0x257a81e008598fcd53c0109d6d264369e138dc2e4727c1f5b3e95e4e83c0f2d03c010772ba0d74e20ec070f87003f5c12e1ce007e9090605c00fd15fa8d7699fa0d5120f273ea074c38d387d3b48d9dc9ef981beb934e1f2e524a769c3e4daf968da77c894aea9862f906e850593d520d9a76f272a0477c8a60054015f5c3a70a7e1582298014ba3ea913002969b4046da752c01d821c009d06ab21b93939a3ab4f69c272c11ba4e004d688d19cc009ac5ff387699354d1e9f727a6886e8edd384d0b5cf5db4e99f294d374e133453948e18a661b5672e4e48936fac9c9e9031e23d980120457a64e9c24005581a60046f8f9bbcc008dc6ce40b69d1b409cb47002149a5ec264f4278e128da7084d032df380105e23a0730020b97af89da641635365dc9c8241ce9074e1046d7a0d6d3a084a5fb9d3840e144ccb86281a160bc7800f0a3fc797001e11b5bd9da73c136c035c9c76e6ea69593cec23d5cd7001d78b0fd2d383ae024db1c006df69a14993cdbc3894869c1b700d584e00358b57d3dc9c6b01d76434e0d5c247217001a997a54dda635294d3c5a706a36c3a0769cd3c50e22e189a70272c8d381c704d4b1a703510754c76986a03f5966188d3825858d3817604c191a702df088a276985b83fefce188b680e0bcda7069025c29b4e0c504de374e01842c3fc618830011050da7021823a3ba7004215d5a30c4080060146d38054110b1d3800a0af9598620120489d34e00142b51a61880247117dc310038dfddb8620023bf374b48000,0xe8d08377e138ccb5aec5c1d999751d8c8280640eba2b0040186473f1f6c190eedd53e4036f50d026bd06e2a9a04d540c9a733e9a1002d2667db3b8061dccfb65d064d39722c946655136297f805672e812f5831f64d145c5002b719f6b700a23b33dd67818fb25d4ac5999718d8a53f015623a04a580c84e34514181410267ba7c801d78cfb4df06427175299868d71377d200ccc0eec62369998b9d8b45a064a51a2a88e017a133f10e8192765d520696d2d0d1c3c13327cba5875c6663234b0e6c1934e58a1a716d2d0bee1a7332d6b7de2da6662e6fbc4cc1934e5ef05f805a4cbfb09900c3b97f6074001e40b4c000,0x27457161183394178ac070620e0fc335a0a00e105b01c104cd53161181e0c9b219ad02a18950f5c9fba474586b93f410c237d7b7ceb2adf1802f9006182d855ec08ded2afe3d6d0cc405fc7a4921cc19b4f44273df5829daa928c62a5bb489d3f1651757a496e8aa0eac2e8d1179dcbe890c82da39490cc405b070f95ba11a02e1524398315dc246e3c9b2637750a6495fe6e5920b6f9aedc619da857f5aaed1831b28b554c659f5a16aa1e3134bfad3168e07d829a5e634afaba34b8dc79358066a2173f6b66ca163ec6b59992e2a586680b254905b7c5464a056897c98607034cd37f0c0a33371eb7981070d216152ef9ea5e8ac65de215aab7f8a9a175faefe1514907d0d732a20655df9ae5270cddf3368a3e31f125f0947812d7fd632418741a1ade4760cc3b35cc8861bd605f090d8179f35d81530869e0b88299051daf5d04de0a88e6a8099c383f0c5313302e7b6b88232110a2176044a0a62bed087ec15fe0d4b0f98c9b218a61f20bd77f7741e615a25ec003a4035fcdb407386aa0f9420e621f83177419a02012ef3830492bf4ca106005ae07b6602f0bafd76c004ecab7c64c009832aefc54004866ef98ae0015a0700b50000,0x83df6745a18407bef68bc2700b02fd1d815011757a10fd001837341df3a18f865e7be400f7dfd1878f064c49a3aeac0234a3435cd80475c689394807490d0f70f863e2179ce1203df43461b401930de8eb4b808e93d12677011aa7a1acd401d27f43d94218f8fde732500f7e5d1761101efd5a2cbfc02c0e3475760045ce6842dc006107d07591863e6f79eb160409674655480813be8ca9f9686c8d13519011871a149f202318f42939618ff5dd6266008bc0cb33280117d79665de017d8f2c4a8818f9bd7994780f7d9be71e101efd57ce34e5a1852e403e4045e061a84c808bebc3506000bec78600260000acb54000,0x39700fccd7a2338fdcc44f140cac7b851df63511de9ebbe0a0ff6e147770e9147afaed223759b4f5cd85c1b96beb86c8360fbdd709107936c44c6417ce7f8518a25ef3169eb1211667be145eb985867bb6bd6374b476356e041e4da792d8c8c117ddb5969c41bb9e6b1f44105b5f562e5c71d63aac591c21fe144b422e89dafa94c1d048b8511b64b5996eda36863fad62245a8c7f5a9e48b439a7973cd0e85fec7eeda19d07505d8d41b170e65a7a81b2fa77b1d50341d27970a19b0bfd46d7d32811b7e7c286331affcf5f4c54c78b731115d06605fd3d2b592476da7a53a68633b334a3e32ea25ee94783a53bd3d24807af3fafa45267058af7486cce3f72790cd1a6e2b58d1938312169e62f10e13bb76c5c62345febe8b6c3dee3c7516d0d82cdbb62c011123d3cc566d4d2fac689f43d3dfd3d1338d5b6f8ea2660d382b76c29c4975d63a84c860f0bddb08a8ccecf8ea10c63c5b93c80ac1c3d9e3a81348bfdec7500e32b8457ba00156fb08b58000,0x237aced0383b06f675a0905011042b43e0081a8fd683bfa833076d0b7d6071fb5762f900de5cb389df01be756713b4839a66cb174306752d62ce120dee0b42d7ac1d117683ae28350dbd0f5b1865e35a08b2d0caa6b40d62e19f495d8ac58379aed0b52c074805a0ea0c0d49ff43d3ca197ab681a6bc32ad6d044cc86806d7629980df0db4111b41be51681a2d0442aed0f44706ad6da0e8670cb59f42d0361c8bf5d8a06834e46cb13150661659c456b0cafff388a3e1c35b58b147837acec3316d06f9458662660e699b0c02fc1a723618043032f56c33026865535866001079e48b5c000,0x39a264d2e84e07472996500401ab133adf3a19f4258c3e4032c3cd1a6e3074171a12d080d43034419dc0356267a3285950a4d8e64b8690b9768c940df1c3469890cd0606c72ff044114d105c506a6d9a12b7002ebe33d16461ccde5da2c5832b10d1b56507a45fa1ca7e0fbff34314181a87e688a7c8064b8d0e4d0867d817669980df67346d2980af6068724004427cd1144706abe9a188740cdc734390461c8a65d9a06835234cb23280175f19d65446549234b8a4e1c7f258c14785534cc0221b3341817e434e0e8e530d02fc1a91a61a04c829378c2e01332a1497e400908d100b60000,0x30eab86017a8877e00bf8f462411f3315e8836638b04bad5a711c6227568dc090a80eac1bb325941d1ed5cfa3063a1cc8cb454674321d570b6ae382bc943401c36481cc2da385d9712cd90709921ca9892e1243abad7fdba61df81afeb720904bbcc36e3132314c22d375eb6ed885a5e37025aa134b8f506e603688b573eec16d093232dd515a1071315adf32e8e0f9ed7264e920736b64c9965c4bf63d92a48749e23b2510e032e0062a921f31994c4869f85d92d772d1734b04aecc406fd6115d88d2526adabb025dab592d726d2b98b282e346b26a6035c58d7c50b52b8a386fc36fd678dc775e7c2c7c5682bd0058c96947bae4b17243e6312d62c5abd970016b8312eee012ca8624e3bfe59319ad5f5acb2419bfbe6514e80f9d75fc29701f3a8bfa52c1a3691558a5619601e62948432c0ccc328f8c7caf7ae51e0e99635ac8b8081f5eab10ec37958bd721b021359ada20e67c6d16ac3fe0ab2fea007d41565cd420f9b34a6f7f41f204d51f6a4334d0637ac5062c177d7d460c082efa9a8a17f67433efe02fc2e7216df824196ab75e90408625ddb6a0770c49f76f80eace64be4c81d0337f7c4b00e00cc5fb680100198b36c801ccd013e4d0034335dbc49001866bc988e0015a022cb64000,0x216d786107ab1df94abfef512416d3301e880cd01b033c9c05a5c61578f8dba00a7cf1e1c8d657f9e0239b8c2bc3be092abc5da7229cbec8b62e382df47368dc5c863926aeb85490f8cc4670906b2c7c26dd843a36d849ba645ac7e70b718808a26086c1864120c2ad7b1a396d565af4441b3af0b31cb9c0f5d765d215c0daa2cb042bdbb55192e59927eaeb2548b6f7c5664a124d98c0aad724143f3215941dcab3012a1d93f1d608540831ab0bfca7f1a3aed5a54fc33fc9b01298445d7960652c8dbdf0a6ca58249b3174137cc7e836b3a6d0de592d514d08bcbf1b4699924143f11133004427f02975030acfe122e0819f61bfe5b9199e835a8b70760b2b09966c6fe8d6102c98e1148b3a5920cc20f320af02f7b9e70949c32ad4cc028f8c81e97b051e05e8b36748d21d34a6b5117037994bd821b02e0ae9fe38110e80d4186e80ab65e9b0da810367d591a88355dfaf034f0de65f0ec69c0b8362830c3443a184ff180020fc9ad22f60548934f85b63208061d8b680884fdd005b00680fbae0a300ce936c41361d0b664e82682fdb3de103e8122e1bb407519ac932740e819841e2201685efafc5600486695988c0015a0700b68000,0x8c82c347de881af7468fba1808fc3d1072f813ae19e6e1f01b973441c2a1aea25d6b8480ac1bd1f6e301f649a34da0660cef489a100312be7fb28405bdbd0964b86479f7a0c946514934898900833868d30880e78cd1f5c5011a8fa12b5601ab733fd6461962a5e82c580a9c0d1e56501f3f1a36aa40d727347941804625e86276006e98d114d08653e17a29980c92bf479298083ce68da4980eb7cd1e447012257a2285a01a20343104619cea5e8a0680900bcb2302013ae19ca544016ab32c8a4e1aea257a147994818bab21b01ce898043c2660e02eac2fc04805e1a039809d70c5c01300b55986800900f8e0b6c000,0x39f004e4c831129359aa5050668f3392603656998724c02599a3ccdc8020bdf41aa4fd02043e3579f4e406a86b2be54ad330be47c813646fc2addd3a0a03575b8c8d3bff0ab5c123f38de76aa1021f1c98d242f2a93549a10880966e133b8e5148de766a1021f1b00cb0376fd37899325b79e642b2519a3cce073f2901ce1c107d3203e73344f9c666df70a9d489fc38dc239b115df3aba6f6241d33720db85bd806e59aa490620c2134e33e519c106672b4cc381ccaacf96a6689940f37bee152fd0c9599aba5de304307708af04ab9c6e59578c0e30dc829598220184251e0f74037088ec1e0886e4113463494dcb21d877f698424361062e3574580cf8026c00a647252dde714108396ebc42781a40832144cc1b9dc6a907619f3bbd650df33e009abc18b668f32f902fc196d3ee585245e604dc809b8bcb798421320cdc3779c1b806155af1034837accc850601144bbbc405f23f6032140b4c51f46de81159a3ccc9302015a66192600d5b4f20b70000,0x28c5fee068469bf1dbc990883a048f6960ec19ce6f0a408105591e0c80da1432fbfb00922aa1f36e008862d1ea9bf750c933d527e19648e9ba8fac43c6db719f4e850efedc3e548aa87c587c8079d99bfcf601b927b819eac4c598ed1bd10e92eb5fc7878cda02c98f0a3c53335bddf06c869f253a74d8a5860a7459151399b0e862cc9335cdcbe43232ed2b914d90d3d7f714a1dba1b94e1722a273155c240d1b37009fa8454e9e163f28631a7c2a7d30dbdc3340f9c0a5e57249dcccb9496143b706e1839a675c17ac775b8dd2457f16b89b70de6f7dc23548bcd697c469c009383814c365dd9db0818245e3d2cd53020d4a4cc245cf24e3c793cb94190b266916e0638e4d752b59e35b5ac455e39e03f700a56319a35f314781b313d4a2418369e1a9e469063fd36dc8a422a756e191340eeffdd521d86dee18a2436042e6f67c634ca7de6908c3413895d5e17888ac5dba82ec18cad31685b4088b2eb0872c373aed700df063fc9ae818b0c7c32f8c2fc012706e803f42db02dda0758bc7a58a40e6009677744162c83f96c482b032008c5904d0593c3bc40520c93d728009a2eee96ee81148fd76ca202011f04f94600d000000b74000,0x34a26fd606e318cd30c0cd96319a61749af48c7eff0b349104f93e4d685983251a8ed082dbc0354d9dc89ff9ee3b2c0c1c345e2650a09f27b02c97303d432099280b195f082b84e82f8d5c565248ef0c2aa7427bdb37554b0408b872528a0dec95e1650a979309a90a0c4405d37053e4486946ed276081170d7f4da1bc7d3b8e9a12de57320d330cd20a7049f6d9a0cccdf3e7199468c207781cdd535f8eb8457246ae1bd890794dc53611bf18bac06a52417c3068d38cf96a70519759ef8ccdd3280181f1c2a62001b92f818c0e3207469f1810c1070dc12bc12af79b9454423e9d354ca4e4aae860e94783dd6fd7e241878311b8a4430eff9306886c1e43069f0cd1aa0cb58e18d082289bb42f61074213d05ce347da63b0b68373f4d480ec334b70bbc1a40c842351c30ecf7c65f285f832e1cdca09f86563983a1320d046f754204060fba7a03cc06e4bdd207486f3298ec0e618e1e320c0b402f146f100bd9a414c940130bcb919040095b4200b78000,0x14649fb033774c0de8d4f6e30d7f08ca2d961afe11679af49026fb09b4912055755f68416f1b1aa0cee2324fd7499a87433e6f0b2c0bcd775dd650983251900c942ce79381d5b8741826adab29228d0e1053a13cb29baca582045f392d4500aca9f09a83cbc978d495062202e9b809f2380b7372139656b1cee726d0b6e10de14cd96f2b9908998669023830fb6cd0606701f386ca19e073bc031a6fc0c75f1a3ed350ceb8457246ad9bd890788dc63610bcb01a9e69f2416a3070d38cf96470599759ef80cde32810e683c205fa0a5bf3944bc23207a6a21778c1085dc02bc12af61b9254418d6a3540a424aae860d9478379a0d4323b078311b8c4430ef9f307086c1e4306a20cd071951dc817b0826d89ea2e70634df7485ba347da63c0b68373f4d490ec33e8d8bbe1a405708f57c302cf8925f005f832e1cdc909f8656218361321817c37581b803a5a27a8334296fcd9e06186f3418f00c018e2132100b40566feee80a59f2c8c950130641f99000035b41d0b7c000,0xa4332180dbba865c1f01374cbc090d3b6e3228347c24d4a3042e375da5c87da9eb233b890cb05cc66a219437b74cba214e2f44993a56477ec5b25cb71d0c7364a122e30bfeadc2f2bb38195ae5dfd669fab29a3d8c60954d134218b8aa7e188e6388949c311cc67928c8b70e0d404f9121a80b7c9cb2f2bb374937c5b3906892684bbe44c794cc333ec99c87ce065def7fcf160a421f019e146dbd4d573c106e591c0c72c1b2fe7808e32348ac69b1c408ac20d3f35c115a39a766a5240c53050d38cf7126719940064e4e092f38652599cc5de62b7c3888b5c42fc8f09166c64298d372c911f5d9a8053a23eea7590a4e4a9a460b147838378d5723b06fb99a6c45c0efa2305086cd1e8a6730ea19f7fc5ac1c70182fea183740522ef6f86ae0a4266e60d443c854c6b1a7079919a6e24c1067f143044a1b9646e908386ca91dba0fd8d22b18dc1f20cb0f3058264038386e2832463e60c6b060315be19e409017a71375c0fa1bee663701d08aab8c7900e11f7b98e60095b3c60b80000,0x236dcfd0678f063e91a2ce8601912340dca419742686b8e0372c4cf570f863e19760e120db733415b4018fa5e8bb4200644bd0466a0670bfa24cba02b90f3d594218fa5dd73251a3428dde6113327b7b1abfc0db883465714192626852cf199ba0de959186e169764b1603e14741554807c2b68329f831fc0d1850600c969a169cb0c958342137c18fe05d7a661993d8d2b3d4332817a5a7826527e36acd8418fa458a9a7006478ce22ef064959966592666e836b0a881b85a58b9479993d8bf01e13327b77e234e0c7d22f9c2fc032246198300324acc3503a3331a1922026000000b84000,0x8ef9ff3ae0a02aa54672c01032a98ceb7e80a9007632f901525af3cd8901df3fe7a2f583c983cff5c50641819feb700dc9433d16642a4b5dc1ac5836fbfcff56506f5f99fea0c0d75d33cd3e41954c67a272c323cfcf44da06bae97069980f04433fd2981e4de67a22d0554a8cf3447065b4f9fe8740deb0f3d109a2aa545c1a0685496bce53e70793799d67360c8f3f3acdec2aa7258c9a7035d74ce532806f5879d65de0dc9433acaf01d6b1d8c94785496bc5c21b07586985c2661552a31702fc1aeba62e04c855343c2e0600a95a185c05a08d0dcb88000,0xe350f0ed5f20dcc619da90d9b5a983b509934868876a05a6bc630ed4038d5ba41da8024838a33b5001b3833876a0014a5890b8c000,0x2f46eee7c86cb55ce5d030cf488de3a32196bfc2ef464311ae6c1e708611b801fd18fd743392ba05fa69f7d6737bf416242ee797dfadd4a1cf8fbb6731539c5f6c58b4473e3ea8e2fdae817d4a1fbc7ce0fa74f6bd79c5f328f33c737be559abfcdf77c81a4df3d02ddd2ada97a31ba676bbf7463725328fde7c6e42b7abdce0dc63581cd9e5b6edccc633e36b58a82f6816d1317cb7ce2da04fd7ed9f19ac931cdf38b35144914681660ad53c8d18cbf5ebdaf9c1974b9ed8737b26daa107e6f64cb115afbeec940838479f08fad5cfcf4611e47f783e6f23b09238bcf84651f81efa048c257f7bf3791700fb0be81228345c3dcf244f11c9ef9c489a3c1ac73810fcd537fe7121d8a314fbee43611c1e1a0481252d9e73890087d62768c1f69f3883cde3e81b30ed9f07b6682967378f6505cbce701e3a66c99bee3c2640853a301a81ccc7f38034892951e7006392f1afbee0c03d7a179c411663ee4738020553995df703a0647ffcde04718e9cb9c408a31cd36fb8100b96c9df700b9ef867bee00d61cb65290000,0x6a1ec5ceef51626beb9e1e96bbb7373dbd19b2c21e6e7a2349f0dcf6eee3f78999e1dbeac34533bbb5d87175e6e7692d5525cf6e7340cbfba09cdcb0adaf35b9b1979a267b71eafd1bbcdce386a8e279b9c48c6386f35b85d8cb09ded709354673cf6dd33e95d7a09b9ac0532f3db7215837ae6b6e328fcabceed703d24759e1ac2d912cb3db5658350ee6e6aa2dce0bcf6cf5638ea79e19e0ce42f73733b9617a567765faeaad5cdccba5eb0bb9ad94cd288773732657a9d6ded64a267cd1ce6461083e739ec8ba52b32736917013426e78224b61f47cd044804c6139dc8783ad3c73690ec46f2be6e21b9580dfbe843657e0c59cc58a0de8ff3d8b049c427e6d160038830d0428e1e614f9a05180a5a633d89d4ac400e6d13988df17cd62681fa30f7d04cc14b3df3b8514836cbe6d0a20527dbcf01386e79739a026e1ed0c73704ccb0b6cdf409900e2aecf60832c40bf9b41021eea473581d875680df403a06e15fcdc03533a48f7d006618fac737003cdbcc4df400688411fbda00256aff5294000,0x86f68b9f1e6008907f3b3cac14116e8179289519fc62f1e0064339f1c941a396717b91434c0ce3771c06e4b1c5ce240c7c3348dc240decef3db6c8488b0e806d6826ba3ceeda712a4238c1b4000c87f3db33035107e3866388709fc84cba0c8d7f8b194c19527e9232504e386e7d61a05715bd00c2f12f3138f184426cdaf3f3039b044ae7660489798fc7abfc10cde38f96921d25ff20acf0377bcd2758b3622b9d1aab103d5179f9552256107192a91b914ae7554581e59dcfea8313e5ef8e94fc1cdc1f2026f837294e2d4d2877d69a4a9980831a79707ead78827320fa0149b1e5a1ea0952a1be03c206f6bb96c702d7847f318dd0149b6e591b009522fbe234e01c69f96014e1cafc6fa826834c0fdf303a06e529bdc033000001298000,0x16474d744bd2d43dc1e897a4a12435d08f46485aa7995e8850471b423a6097097689749a5481ed12e8b34970f995d0cae109744b9cd2c06ee847389aaed5d12e6e4bf8e7995cd8afd2af32b89144a31e6570fa65efbccae1762d3177bdc245f93ef44b735352b5e846e5aa5fb3d12dc853825b995b8c90652344b468a47bc68968a936f18d08d0d334853995a107fd5cf4233d55a3e6e896799ad5e3d12cf04bd0ab9959dc8c23d732b2995f016e65650a6732dccac9962fb7b7bd928a472f74211246b6dae652243099a5d1244469d15f994886babea74490f1abbf4e6521db0222fcca4376dbfa37bc86cc3e8034486cdb5414e650d8aa42a6d081a61d264f994348bd2edb448635b07ebe650c5b085a9cca1806eb1cf7bc2fcc5efbf448515b9973e650a231bbc3d121406e419399427ead87f74204e07daa6e6509bad5139cca13366193f7bc264c5b9673280d5a5fdbdef019b183a7cca028695b337bc04cb857df32803daed68def0068aa9cfbde0024b4a8929c000,0x27361fe0486107baf7c08fea6a85fb6b9f203a0017023d103d3aee04717352f37b5ce1269236b9d12d04fd8d7302531a48dbe564930d30c7cc086726b16f8110364d62dee7a069a52bee563e734a57fce87c42813ff980f50351237301bd89b63ee0434e936c7db9e69c10b20b9809203a0016e790d84229fe601ef0e6c3fb9e3c20e0cc39582501eebdee784303d3aedcf02d06f2b1b5c0015166112a0000,0x712defd04f511d6e7b835e882b943706b8e17f986d2970914df0dcacaca06251f9fd5623c7437242a90092e6e7f4df906e8dcaa9be18f89b9213323868d6c32660a8e0ae7f4aa947e95cc294c6a3afb86d24c1e59f72420c59f102e1940d8d1f85b3481a2bbc1b9fcfae57784f309f39aa96ae193d4086955c906b3682ebb86cd3a3a4156cd1a717d1ef65422e092dbdcaa43f1d6e7b79486c0c3eff308fa04d39ed9a1e10575cfcac08b02243b9840ea2b9436f281d056746d8600b86f59db34001522a392a4000,0x1a4aca7423b21add72e527563403c5ca4e6c5fe64b4a9c2435535f3f2b0078346e47552103635cfca33206c6b97d46435535f2fa7c86dba6e474cc8e1a4db0a998680d2b9dd284d475970ea4983aa92e7e43e8ca67dcb48740e192b91d062cf87b70e206c68ff2d9940d3552edc387a813109b9f8e4ed787373b9c4478feee5a38807cebdc8e6b3682eeb874d3a37cbb6cc9a704347ae5a20e09938db323c252565394c4982621372f882446876e5a0f9b5bae5bc81f20eaa4b97c276d00f16f204c856746d8500b86f2cdb32001522a692a8000,0x91a1af83e0543a3f0707c011a0333d317c80e6e07cf6bcc07af6f9f57723bdf5f2e2ec0a654467e5c994ca88cbeb8a1947238a56e0323f9f142c7c696b0d9658b0e6e7fcf8a4e07a81f9f9476396b3f2da8c8a6f8867d50a94df10cbca0c196f7f9193e41bcac71426846482cd9b4cc090989cf88aa1212239ed12e3a55872c22399b5dbe1a43a06f8c9c8c8360deb0f8a504632a4decba06847c1be5812603d7b7cbc20e07a81f97c3f623435ef607c84835ce5b0cd09a3c1cb81871d1f837b02fc1ccd86cb84c837997d9b00e079037b2c0095a289d2ac000,0x272a58e2562436a3d8cf2ba66d41e39e17263f79c72eae2863f80e2659933dc37c3eb1f1a336364562c3954a7122b281caf8e78514306351d12a151341a385d4183473e711a6d19ee57e1e4d08e5529b269981df09390d298dd12273ca2a9ba37067844b908460cba88e0f26f389906c1bd60711a08c68fe4d9240d355241c407ce0e66c390cdec1c6a27129ae038d08e243528cb741b2869c12d25365086c112a272e87604dbf4e5d0cd360371c2e1876be0737982fc1be146c9016837994d9100e071a11b260095b3d212b0000,0x211d5ce8168ab49ddbd18d0b1374838d9a10020f873eb3cc351e9e33677050db1ce8ca40cb7838ad94218f8cf1cb25c33608d2664a35ef31d18c1803aafd9d18022824071caff0130dc67d5cb89bda1c66b8a01f9f7a056ea1a828f1b2dc037e14e2b59187aa11a4cb16258f17a0153429db1f3faa044a954e3b53f0fa0b5d00a151376938d54181a85ef1a27c840ba1e3f4d0870481a509981cd51ba012382782bf3fa40c4ad08e3f480155975d00897137ff38d111c1aa5cf1aa1d03bf75e3b41187abf1a5081a6a829399c7500a72df300d6c14db2e551a8895aa1bec34e05b0a395c348d7708f33861c4ded0df20bf00fccbcae13f0d47a77c82640572cf3000bc55694dea01306dc43bec00908d1012b4000,0x130ae5f3eb1685f78ce2a6240be3bbcfaba6180b3f8a971430ae5f2f2d245f1dde5e5990bfd29b08b160c7e2f911594191aa73fa984320c3e2752c065ab9d02a280cfa1f9154182f36ff2ca6d05ee2fd984cc067fc7d029590c8d2391529819a57f3fa39c32c00e2746d068231c8888e183a139650802fde26cc206827128e822ea067d0fc1c5b80c8d23838af01ae9de74947833d13e57234863e27b2a4360cd3af98461a1925e7308bd835d3bd8716d066df1cae1d80d26236542fcad783f2a02d833e87deb04d064691bd605a00f8bd2b8000,0x72c69fcd4fc3651fe39a9f441ad11e7cbe41a89eae6a624336431cd4b491541cf3e562cd4024f352b29996f7e6a4d28a8da99f29986cd1339a9298d0b89f352100422c3cf940d367bd7cd47ce67efb39a8d9e215e667c9a71a65dce6a2dc3495d7cd455111c6333e4a3cad0206f190d948c10de304d28d30fbc603309253d2bc000,0x7491b5d209683deb3ba2d298d1f81f452498904c7e8b4339e5807cd881a69455ba28f9cd295ff481f10f8d0be8b3d4122e35d166f63cf95b9b0d381ed5b74592409f982e6c21b077fe7d163de27be7f9b078419a3874504a033e93e6c0860658adcd805a5166117e0000,0x748a19d1f0112f5b83a1a00855e41f42bf0cad018e867cea0c687cccf9066836fa3d2b235fa5f43253098384e8544720f129d0c8403b6f3f999034cf659f4311a572538e85221b50051ccc4366a343fa183484d57273305f8ae3e3e6604d33c8b1ccc0265b85b17e4000,0x1dc5107443f0db82ebe887db36dc31d10f9d5aedbf9a5f204c43e74416e0c4844e882c91886cfd105445eaae39a4a3cc5dd1f4411a58c800e8822e315557d1044314d0b39a486cce7947348269a207fe6903a33d3f7cd202658f36d7e8000,0x12a5cff3d430854b9ee187c806bdd5cf4e6c0d7baf861c242abfff3d1ea0561d7e1834e0761e5cf46500ffecb860a3caeae5f419070587cfe621e10a7295cc41320868f97ec000,0x1c6962743b8498c8b3e8764a0abfd5d0e0024bb8f99c8000,0xcac135a38000]
def arcWords : Nat → Array Nat
  | 0 => a0
  | 1 => a1
  | 2 => a2
  | 3 => a3
  | 4 => a4
  | 5 => a5
  | 6 => a6
  | 7 => a7
  | 8 => a8
  | 9 => a9
  | _ => #[]
end E19Star.Data
end

/- StarRaw -/
section
namespace E19Star.Raw

def triplesWord : Nat := 0xa98a97a87987a96a86986a76976876a95a85985a75975875a65965865765a94a84984a74974874a64964864764a54954854754654a93a83983a73973873a63963863763a53953853753653a43943843743643543a92a82982a72972872a62962862762a52952852752652a42942842742642542a32932832732632532432a91a81981a71971871a61961861761a51951851751651a41941841741641541a31931831731631531431a21921821721621521421321a90a80980a70970870a60960860760a50950850750650a40940840740640540a30930830730630530430a20920820720620520420320a10910810710610510410310210
def armsWord : Nat := 0xa498a397a287a0969f869d769a9599859775946590948f848d748a648654819380837e737b63775372436c926b826972666262525d42573250914f814d714a61465141413b3134212c902b802970266022501d40173010200810

def xyz (i : Nat) : Nat × Nat × Nat :=
  let v := triplesWord >>> (12*i)
  (v &&& 15, (v >>> 4) &&& 15, (v >>> 8) &&& 15)

def arm (i : Nat) : Nat × Nat × Nat :=
  let v := armsWord >>> (16*i)
  (v &&& 15, (v >>> 4) &&& 15, (v >>> 8) &&& 255)

def ell (labels : List Nat) (v : Nat) : Nat := (labels[v]?.getD 0) % 11
def bit (v color : Nat) : Nat := 1 <<< (11*color+v)

def use (i color : Nat) : Nat :=
  let (a,b,c) := xyz i
  bit a color ||| (bit b color ||| bit c color)

def edges (labels : List Nat) (i : Nat) : Nat :=
  let (a,b,c) := xyz i
  let x := ell labels a
  let y := ell labels b
  let z := ell labels c
  let ab := (x+y)%11
  let ac := (x+z)%11
  let bc := (y+z)%11
  bit a ab ||| (bit b ab ||| (bit a ac ||| (bit c ac ||| (bit b bc ||| bit c bc))))

def self (labels : List Nat) : Nat :=
  (List.range 11).foldr (fun v m => bit v ((ell labels v + ell labels v)%11) ||| m) 0

def labelOK (labels : List Nat) : Bool :=
  (List.range 11).all fun v => labels.idxOf (ell labels v) % 11 == v

structure BaseSummary where
  used : Nat
  links : Nat
  good : Bool

def summarize (labels : List Nat) : List Nat → List Nat → BaseSummary
  | [], _ => ⟨0,0,true⟩
  | i::is, cs =>
    let base := summarize labels is cs.tail
    let u := use i ((cs.headD 0)%11)
    ⟨u ||| base.used,edges labels i ||| base.links,
      decide (i<165) && base.good && (u &&& base.used == 0)⟩

def rawArmOK (labels : List Nat) (left right i seen available : Nat) : Bool :=
  let (a,b,t) := arm i
  let partner := if left.testBit i then a else if right.testBit i then b else 10
  let c := (ell labels 10 + ell labels partner) % 11
  let u := use t c
  (u &&& seen == 0) && (u &&& (available ||| edges labels t) == u)

def chartBody (B labels colors : List Nat) (left right spare : Nat) : Bool :=
  let base := summarize labels B colors
  let allowed := self labels ||| base.links
  base.good && (base.used &&& allowed == base.used) &&
    (List.range 45).all (fun i => if ((left ||| right) ||| spare).testBit i then
      rawArmOK labels left right i base.used allowed else true)

def chartCore (B labels colors : List Nat) (left right spare : Nat) : Bool :=
  labelOK labels && chartBody B labels colors left right spare

end E19Star.Raw
end

/- StarBatch -/
section
namespace E19Star.Data
open E19Enum

def fields (n width w : Nat) : List Nat :=
  (List.range n).map fun i => (w >>> (width*i)) % 2^width

def stored (width w : Nat) : List Nat := fields (w.log2 / width) width w

structure PackedChart where
  labels : List Nat
  colors : List Nat
  left : Nat
  right : Nat
  spare : Nat

def checkColor (B : State) (c : PackedChart) : Bool :=
  Raw.chartCore B c.labels c.colors c.left c.right c.spare

def qFromColumns (col : Nat → Nat) (j : Nat) : Nat :=
  foldOr (fun i => if (col i).testBit j then 2^i else 0) (List.range 45)

def targetWidth (n : Nat) : Nat :=
  [0,0,1,1,2,3,4,5,8,11][n]?.getD 0

def permWidth (n : Nat) : Nat :=
  [0,1,3,5,7,10,13,16,19,22][n]?.getD 0

def factorial : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*factorial n

def unrank : Nat → List Nat → Nat → List Nat
  | 0,_,_ => []
  | k+1,xs,r =>
      let f := factorial k
      let i := r/f
      (xs[i]?.getD 11)::unrank k (xs.eraseIdx i) (r%f)

def arcPerm (n w : Nat) : List Nat :=
  unrank (n+1) (List.range (n+1)) (w >>> (14 + targetWidth n)) ++ (List.range 11).drop (n+1)

def arcTarget (n w : Nat) : Nat := (w >>> 14) % 2^(targetWidth n)

def fixesTail (n : Nat) (p : List Nat) : Bool :=
  (List.range 11).all fun x => decide (x ≤ n) || (label p x == x)

def insertId (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b::bs => if a ≤ b then a::b::bs else b::insertId a bs

def smallImage (p : List Nat) (s : State) : State :=
  (s.map (imageId p)).foldr insertId []

def checkArc (col : Nat → Nat) (n : Nat) (B : State) (w : Nat) : Bool :=
  let target := arcTarget n w
  let C := stateAt (n+1) target
  let p := arcPerm n w
  let q := qFromColumns col (w%16384)
  (target < stateCount (n+1)) && permutationOK p && fixesTail n p &&
    (smallImage p (extend n B q) == C)

def arcsFor (n a : Nat) : List Nat :=
  stored (14+targetWidth n+permWidth n) ((arcWords n)[a]?.getD 1)

def lowerChecker (col : Nat → Nat) (n a : Nat) : Bool :=
  let B := stateAt n a
  let arcs := arcsFor n a
  let eligible := eligibleWord col n B
  (arcs.all (checkArc col n B)) &&
    (eligible &&& foldOr (fun w => 1 <<< (w%16384)) arcs == eligible)

end E19Star.Data
end

/- VertexRegistration -/
section
namespace EFL11.Cyclic.Vertex
open E19Enum
abbrev transition_obligation := ∀ {n a q : Nat} {B : State}, n<10 →
  (E19Star.Data.table n)[a]? = some B → E19Star.IsMatching q → E19Star.admissible n B q = true →
  ∃ (p : List Nat) (k : Nat), permutationOK p = true ∧ E19Star.Data.fixesTail n p = true ∧
    (E19Star.Data.table (n+1))[k]? = some (orderedImage p (E19Star.extend n B q))
abbrev final_obligation := ∀ {a q : Nat} {B : State}, (E19Star.Data.table 10)[a]? = some B →
  E19Star.IsMatching q → E19Star.admissible 10 B q = true →
  hasPalette (EFL11.PaletteCheck.decodeState (E19Star.extend 10 B q))

theorem coloring_from_atlas (step : transition_obligation) (top : final_obligation)
    (P : Family) (packed : packing P) : hasPalette P := by
  let row (n a : Nat) (B : State) := (E19Star.Data.table n)[a]? = some B
  apply finite_vertex_atlas row _ _ _ P packed
  · decide +kernel
  · intro n hn a B present q matching fit
    obtain ⟨labels,k,perm,fix,next⟩ := step hn present matching fit
    refine ⟨labels,k,perm,?_,next⟩
    intro x above
    have h := List.all_eq_true.mp fix x.val (List.mem_range.mpr x.isLt)
    simpa [show ¬x.val≤n by omega] using h
  · intro a B present q matching fit
    exact top present matching fit

theorem registered_coloring_from_atlas (step : transition_obligation) (top : final_obligation) :
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro L low linear _cover _critical _large _triples rank _matching
  apply palette_completes L low linear
  exact coloring_from_atlas step top _ (extracted_packing L linear rank)

end EFL11.Cyclic.Vertex
end

/- StarBits -/
section
namespace E19Star

private theorem half_disjoint (w z : Nat) (zero : w &&& z = 0) : w/2 &&& (z/2) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.zero_testBit,← Nat.testBit_succ w i,← Nat.testBit_succ z i,
    ← Nat.testBit_and,zero,Nat.zero_testBit]

private theorem one_of_odd {w : Nat} (h : w &&& (w-1) = 0) (odd : w%2=1) : w = 1 := by
  have q := half_disjoint _ _ h
  have eq : (w-1)/2 = w/2 := by omega
  rw [eq,Nat.and_self] at q
  omega

theorem atMostOne_unique {w i j : Nat} (h : atMostOne w = true)
    (a : w.testBit i = true) (b : w.testBit j = true) : i = j := by
  have zero : w &&& (w-1) = 0 := eq_of_beq h
  clear h
  induction i generalizing w j with
  | zero =>
    have eq := one_of_odd zero (Nat.mod_two_eq_one_iff_testBit_zero.mpr a)
    subst w
    cases j with
    | zero => rfl
    | succ j => simp [Nat.testBit_succ] at b
  | succ i ih =>
    rw [Nat.testBit_succ] at a
    have even : w % 2 = 0 := by
      by_cases odd : w % 2 = 1
      · have eq := one_of_odd zero odd
        simp [eq] at a
      · omega
    cases j with
    | zero =>
      have odd := Nat.mod_two_eq_one_iff_testBit_zero.mpr b
      omega
    | succ j =>
      rw [Nat.testBit_succ] at b
      have half := half_disjoint _ _ zero
      have eq : (w-1)/2 = w/2 - 1 := by omega
      rw [eq] at half
      exact congrArg Nat.succ (ih a b half)

def starId (i : Nat) : Nat := E19Enum.sortedId (edge i).1 (edge i).2 10

private theorem verifiedEdges : (List.range 45).all (fun i =>
    decide ((edge i).1 < 10 ∧ (edge i).2 < 10 ∧ starId i < 165)) = true := by
  set_option maxRecDepth 100000 in
  set_option maxHeartbeats 0 in
  decide +kernel

theorem edge_bounds {i : Nat} (h : i < 45) :
    (edge i).1 < 10 ∧ (edge i).2 < 10 ∧ starId i < 165 :=
  of_decide_eq_true (List.all_eq_true.mp verifiedEdges i (List.mem_range.mpr h))

end E19Star
end

/- StarRawTables -/
section
namespace E19Star.Raw


set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tripleList : (List.range 165).map xyz = E19Enum.triples := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem pointBounds : (List.range 165).all (fun i =>
    let t := xyz i
    decide (t.1 < 11 ∧ t.2.1 < 11 ∧ t.2.2 < 11)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem xyz_link {i : Nat} (hi : i < 165) : xyz i = E19Enum.fastDecode i ∧
    (xyz i).1 < 11 ∧ (xyz i).2.1 < 11 ∧ (xyz i).2.2 < 11 := by
  refine ⟨?_, of_decide_eq_true (List.all_eq_true.mp pointBounds i (List.mem_range.mpr hi))⟩
  rw [E19Enum.fastDecode_eq,E19Enum.decode,← tripleList]
  simp [hi]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem armsCheck : (List.range 45).all (fun i =>
    decide (arm i = ((edge i).1,(edge i).2,starId i))) = true := by
  set_option maxRecDepth 200000 in
  set_option maxHeartbeats 0 in decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem arm_link {i : Nat} (hi : i < 45) :
    arm i = ((edge i).1,(edge i).2,starId i) :=
  of_decide_eq_true (List.all_eq_true.mp armsCheck i (List.mem_range.mpr hi))

end E19Star.Raw
end

/- StarFastData -/
section
namespace E19Star.Fast
open E19Enum


set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def pword : Nat := 0x7000000000000098000000000000a8000000000000b000000000000418000000000004280000000000043000000000000490000000000004a0000000000004c000000000010060000000000100a0000000000100c00000000001024000000000010280000000000103000000000001110000000000011200000000000114000000000001180000000004000c0000000004001400000000040018000000000400480000000004005000000000040060000000000402200000000004024000000000040280000000000403000000000004210000000000042200000000000424000000000004280000000000043000000002000018000000020000280000000200003000000002000090000000020000a0000000020000c000000002000440000000020004800000000200050000000002000600000000020042000000000200440000000002004800000000020050000000000200600000000002082000000000020840000000000208800000000002090000000000020a0000000000020c000000400000060000004000000a0000004000000c000000400000240000004000002800000040000030000000400001100000004000012000000040000140000000400001800000004000108000000040001100000000400012000000004000140000000040001800000000400208000000004002100000000040022000000000400240000000004002800000000040030000000000408100000000004082000000000040840000000000408800000000004090000000000040a0000000000040c000040000000060000400000000a0000400000000c000040000000240000400000002800004000000030000040000001100000400000012000004000000140000040000001800000400000108000004000001100000040000012000000400000140000004000001800000040000208000000400002100000004000022000000040000240000000400002800000004000030000000040008100000000400082000000004000840000000040008800000000400090000000004000a0000000004000c000000000404040000000004040800000000040410000000000404200000000004044000000000040480000000000405000000000004060040000000000300400000000005004000000000060040000000001200400000000014004000000000180040000000008800400000000090004000000000a0004000000000c000400000000840004000000008800040000000090000400000000a0000400000000c00004000000104000040000001080000400000011000004000000120000040000001400000400000018000004000004080000040000041000000400000420000004000004400000040000048000000400000500000004000006000000040002020000000400020400000004000208000000040002100000000400022000000004000240000000040002800000000400030000000004020100000000040202000000000402040000000004020800000000040210000000000402200000000004024000000000040280000000000403
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def vword : Nat := 0x700d01601c0640a80d02602c038188290320940a80d04604c058070610a20c4248290321141281501a10c1181301601c30450861122144188890920a40c88508a0940a80d10610c1181301601c604a08c124228430911122144189091121241481920a2142282502a0348188308608c0980b00e602a04c0a41282305109211421850891112214418a09212224248290328148288508a0940a80d40640c4184304604c05807601a02c0640a81303105209411830851092114218608a1122224428831812824848890920a40cc0540a4144284504a05406c0340640c4184304604c05807
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def eword : Nat := 0x34cb1beeb6baa9a269648e281f79d71b6585d65544d140f38d30b2881c61440c2040
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def pbits (i : Nat) : Nat := (pword >>> (55*i)) &&& 0x7fffffffffffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def vbits (i : Nat) : Nat := (vword >>> (11*i)) &&& 2047
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def epair (i : Nat) : Nat := (eword >>> (6*i)) &&& 63
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def occupiedPart (i : Nat) : Nat := if i<165 then pbits i else pairMask i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private theorem table : (List.range 165).all (fun i =>
    let (a,b,c) := Raw.xyz i
    decide (pbits i = ((1 <<< pairId a b) ||| (1 <<< pairId a c) ||| (1 <<< pairId b c)) ∧
      vbits i = (2^a ||| 2^b ||| 2^c))) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem row {i : Nat} (h : i<165) :
    let (a,b,c) := Raw.xyz i
    pbits i = ((1 <<< pairId a b) ||| (1 <<< pairId a c) ||| (1 <<< pairId b c)) ∧
      vbits i = (2^a ||| 2^b ||| 2^c) := by
  have got := List.all_eq_true.mp table i (List.mem_range.mpr h)
  cases eq : Raw.xyz i with | mk a t =>
    cases t with | mk b c =>
      simp only [eq,decide_eq_true_eq] at got
      exact got

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem parts (i : Nat) : occupiedPart i = pairMask i := by
  by_cases h : i<165
  · obtain ⟨data,_⟩ := Raw.xyz_link h
    have eq := row h
    rcases e : Raw.xyz i with ⟨a,b,c⟩
    have decoded := data.symm.trans e
    rw [e] at eq
    simpa only [occupiedPart,if_pos h,pairMask,decoded] using eq.1
  · simp [occupiedPart,h]

end E19Star.Fast
end

/- StarFastGate -/
section
namespace E19Star.Fast
open E19Enum


set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def occupiedFast (B : State) : Nat := B.foldl (fun m i => m ||| occupiedPart i) 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem occupied_eq (B : State) : occupiedFast B = occupied B := by
  simp only [occupiedFast,occupied,parts]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def hits (i x : Nat) : Bool :=
  if i<165 then (vbits i).testBit x else
    let (a,b,c) := fastDecode i
    x == a || x == b || x == c

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem hits_eq (i x : Nat) : hits i x =
    (let (a,b,c) := fastDecode i; x == a || x == b || x == c) := by
  by_cases h : i<165
  · obtain ⟨data,_⟩ := Raw.xyz_link h
    have eq := row h
    rcases e : Raw.xyz i with ⟨a,b,c⟩
    have decoded := data.symm.trans e
    rw [e] at eq
    simp only [hits,if_pos h,eq.2,decoded,Nat.testBit_or,Nat.testBit_two_pow]
    simp only [Bool.beq_eq_decide_eq, eq_comm]
  · simp [hits,h]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def degree (B : State) (x : Nat) : Nat := B.countP (fun i => hits i x)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem degree_eq (B : State) (x : Nat) : degree B x = oldDegree B x := by
  simp only [degree,hits_eq,List.countP_eq_length_filter,oldDegree]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private theorem edgeIds : (List.range 45).all (fun i =>
    let (a,b,_) := Raw.arm i
    decide (epair i = pairId a b)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def fit (n occ i : Nat) : Bool :=
  if i<45 then (Raw.arm i).2.1 < n && !occ.testBit (epair i)
  else (edge i).2 < n && !occ.testBit (pairId (edge i).1 (edge i).2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem fit_eq (n : Nat) (B : State) (i : Nat) :
    fit n (occupiedFast B) i = fitsEdge n B i := by
  rw [occupied_eq]
  by_cases hi : i<45
  · have eq := List.all_eq_true.mp edgeIds i (List.mem_range.mpr hi)
    simp only [Raw.arm_link hi,decide_eq_true_eq] at eq
    simp only [fit,if_pos hi,Raw.arm_link hi,eq,fitsEdge]
  · simp only [fit,if_neg hi,fitsEdge]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def holes (B : State) : List Nat :=
  let m := occupiedFast B
  (List.range 45).filter (fit 10 m)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem holes_eq (B : State) : holes B = (List.range 45).filter (fitsEdge 10 B) := by
  exact congrArg (fun f => (List.range 45).filter f) (funext (fit_eq 10 B))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def fastEligibleWord (col : Nat → Nat) (n : Nat) (B : State) : Nat :=
  let occ := occupiedFast B
  allRows ^^^ (barred col (fit n occ) |||
    foldOr (fun x => badDegree col (degree B x) x) (List.range n))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem fastEligibleWord_eq (col : Nat → Nat) (n : Nat) (B : State) :
    fastEligibleWord col n B = eligibleWord col n B := by
  have fitFun : fit n (occupiedFast B) = fitsEdge n B := funext (fit_eq n B)
  simp only [fastEligibleWord,eligibleWord,fitFun,degree_eq]

end E19Star.Fast
end

/- StarFastCharts -/
section
namespace E19Star.Fast
open E19Enum

/-- Track columns with at least one or at least two hits in a single pass. -/
def twice (col : Nat → Nat) : List Nat → Nat × Nat
  | [] => (0,0)
  | x::xs =>
    let (one,two) := twice col xs
    (col x ||| one,(col x &&& one) ||| two)

private theorem once_eq (col : Nat → Nat) (xs : List Nat) :
    (twice col xs).1 = foldOr col xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [twice,foldOr,ih]

private theorem two_of_mem (col : Nat → Nat) {xs : List Nat} {x y j : Nat}
    (hx : x∈xs) (hy : y∈xs) (ne : x≠y)
    (a : (col x).testBit j=true) (b : (col y).testBit j=true) : (twice col xs).2.testBit j=true := by
  induction xs with
  | nil => simp at hx
  | cons i is ih =>
    change ((col i &&& (twice col is).1) ||| (twice col is).2).testBit j=true
    rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_and,Bool.and_eq_true,once_eq]
    rcases List.mem_cons.mp hx with e | mx <;> rcases List.mem_cons.mp hy with f | my
    · exact (ne (e.trans f.symm)).elim
    · exact Or.inl ⟨e ▸ a,foldOr_bit.mpr ⟨y,my,b⟩⟩
    · exact Or.inl ⟨f ▸ b,foldOr_bit.mpr ⟨x,mx,a⟩⟩
    · exact Or.inr (ih mx my)

private theorem two_of_collision (col : Nat → Nat) (spare j : Nat)
    (h : (collisions col spare).testBit j=true) : (twice col (pairsOf spare)).2.testBit j=true := by
  obtain ⟨i,hi,row⟩ := foldOr_bit.mp h
  obtain ⟨k,hk,cell⟩ := foldOr_bit.mp row
  by_cases lt : i<k
  · simp only [if_pos lt,Nat.testBit_and,Bool.and_eq_true] at cell
    exact two_of_mem col hi hk (by omega) cell.1 cell.2
  · simp [lt] at cell

def barredHere (col : Nat → Nat) (keep : Nat) (holes : List Nat) : Nat :=
  foldOr (fun i => if keep.testBit i then 0 else col i) holes

def holeGood (col : Nat → Nat) (hs : List Nat) (safe spare : Nat) : Nat :=
  allRows ^^^ (barredHere col (safe ||| spare) hs ||| (twice col (pairsOf spare)).2)

theorem holeGood_at {col : Nat → Nat} {j q safe spare : Nat} {B : State}
    (g : GateAt col j q) (fit : admissible 10 B q=true)
    (h : (holeGood col (holes B) safe spare).testBit j=true) : covers safe spare q=true := by
  have full (n i : Nat) (lt : i<n) : ((1 <<< n)-1 : Nat).testBit i = true := by
    rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true lt
  have live : allRows.testBit j=true := full 9496 j g.live
  let bars := barredHere col (safe ||| spare) (holes B)
  let hits := (twice col (pairsOf spare)).2
  change (allRows ^^^ (bars ||| hits)).testBit j=true at h
  have clear : bars.testBit j=false ∧ hits.testBit j=false := by
    rw [Nat.testBit_xor,Nat.testBit_or,live] at h
    cases a : bars.testBit j <;> cases b : hits.testBit j <;> simp_all
  have proper : (barred col (fun i => (safe ||| spare).testBit i)).testBit j=false := by
    cases e : (barred col (fun i => (safe ||| spare).testBit i)).testBit j with
    | false => rfl
    | true =>
      obtain ⟨i,range,b⟩ := foldOr_bit.mp e
      cases select : (safe ||| spare).testBit i with
      | true => simp [select] at b
      | false =>
        simp only [select,Bool.false_eq_true,if_false] at b
        have act := List.mem_filter.mpr ⟨range,(g.edgeBit i (List.mem_range.mp range)).symm.trans b⟩
        have good := List.all_eq_true.mp (Bool.and_eq_true_iff.mp fit).1 i act
        have ih : i ∈ holes B := by rw [holes_eq]; exact List.mem_filter.mpr ⟨range,good⟩
        have clash : bars.testBit j=true :=
          foldOr_bit.mpr ⟨i,ih,by simpa only [select,Bool.false_eq_true,if_false] using b⟩
        simp [clear.1] at clash
  have once : (collisions col spare).testBit j=false := by
    cases e : (collisions col spare).testBit j with
    | false => rfl
    | true =>
      have clash : hits.testBit j=true := two_of_collision col spare j e
      simp [clear.2] at clash
  apply goodWord_at g
  unfold goodWord
  rw [Nat.testBit_xor,Nat.testBit_or,proper,once,live]
  rfl

end E19Star.Fast
end

/- StarTopFast -/
section
namespace E19Star.Data
open E19Enum

def unionHere (col : Nat → Nat) (hs : List Nat) : List PackedChart → Nat
  | [] => 0
  | c::cs => Fast.holeGood col hs (c.left ||| c.right) c.spare ||| unionHere col hs cs

def topFastCore (col : Nat → Nat) (B : State) (cs : List PackedChart) : Bool :=
  let e := Fast.fastEligibleWord col 10 B
  cs.all (checkColor B) && (e &&& unionHere col (Fast.holes B) cs == e)

private theorem here_some (col : Nat → Nat) (B : State) (cs : List PackedChart)
    {j q : Nat} (g : GateAt col j q) (fit : admissible 10 B q = true)
    (h : (unionHere col (Fast.holes B) cs).testBit j=true) :
    ∃ c ∈ cs, covers (c.left ||| c.right) c.spare q=true := by
  induction cs with
  | nil => simp [unionHere] at h
  | cons c cs ih =>
    simp only [unionHere,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with own | tail
    · exact ⟨c,List.mem_cons_self,Fast.holeGood_at g fit own⟩
    · obtain ⟨v,hv,ok⟩ := ih tail
      exact ⟨v,List.mem_cons_of_mem _ hv,ok⟩

theorem topFast_at {B : State} {gcol : Nat → Nat} {j q : Nat} {cs : List PackedChart}
    (g : GateAt gcol j q) (fit : admissible 10 B q=true) (good : topFastCore gcol B cs=true) :
    ∃ c : PackedChart, Raw.chartCore B c.labels c.colors c.left c.right c.spare=true ∧
      covers (c.left ||| c.right) c.spare q=true := by
  simp only [topFastCore,Fast.fastEligibleWord_eq,Bool.and_eq_true,beq_iff_eq] at good
  have elem := eligibleWord_at g (by decide) fit
  have both := congrArg (fun (z : Nat) => z.testBit j) good.2
  simp only [Nat.testBit_and,elem,Bool.true_and] at both
  obtain ⟨c,m,ok⟩ := here_some gcol B cs g fit both
  exact ⟨c,List.all_eq_true.mp good.1 c m,ok⟩

end E19Star.Data
end

/- StarBatchSound -/
section
namespace E19Star.Data
open E19Enum

variable {col : Nat → Nat} {j q n a : Nat} {B : State}

theorem qFromColumns_eq (a : GateAt col j q) : qFromColumns col j = q := by
  apply Nat.eq_of_testBit_eq
  intro i
  have eqBits : (qFromColumns col j).testBit i = true ↔ q.testBit i = true := by
    constructor
    · intro h
      obtain ⟨k,hr,hk⟩ := foldOr_bit.mp h
      have lt := List.mem_range.mp hr
      cases b : (col k).testBit j with
      | false => simp [b] at hk
      | true =>
        have ki : k = i := by simpa only [b,if_true,Nat.testBit_two_pow,decide_eq_true_eq] using hk
        subst i
        exact (a.edgeBit k lt).symm.trans b
    · intro h
      have lt : i < 45 := by
        apply Nat.lt_of_not_ge
        intro hi
        have low := Nat.lt_of_lt_of_le a.bound (Nat.pow_le_pow_right (by decide : 0 < 2) hi)
        simp [Nat.testBit_lt_two_pow low] at h
      apply foldOr_bit.mpr
      refine ⟨i,List.mem_range.mpr lt,?_⟩
      simp [(a.edgeBit i lt).trans h,Nat.testBit_two_pow_self]
  cases x : (qFromColumns col j).testBit i <;> cases y : q.testBit i <;> simp_all

private theorem subWord {a b j : Nat} (h : a &&& b = a) (pos : a.testBit j = true) : b.testBit j = true := by
  have he := congrArg (fun w : Nat => w.testBit j) h
  simpa only [Nat.testBit_and,pos,Bool.true_and] using he

theorem table_get {n i : Nat} (hi : i < stateCount n) :
    (table n)[i]? = some (stateAt n i) := by
  rw [table,List.getElem?_toArray,List.getElem?_map,List.getElem?_eq_getElem (by simpa using hi)]
  simp

theorem stateAt_of_mem {n a : Nat} {B : State} (h : (table n)[a]? = some B) : stateAt n a = B := by
  have lt : a < stateCount n := by
    obtain ⟨bound,_⟩ := Array.getElem?_eq_some_iff.mp h
    simpa [table] using bound
  rw [table_get lt] at h
  exact Option.some.inj h

theorem lower_raw_at (g : GateAt col j q) (hn : n < 10) (hrow : (table n)[a]? = some B)
    (h : lowerChecker col n a = true) (fit : admissible n B q = true) :
    ∃ (p : List Nat) (k : Nat), permutationOK p = true ∧ fixesTail n p = true ∧
      (table (n+1))[k]? = some (smallImage p (extend n B q)) := by
  simp only [lowerChecker,stateAt_of_mem hrow,Bool.and_eq_true,beq_iff_eq] at h
  have ok := subWord h.2 (eligibleWord_at g (Nat.le_of_lt hn) fit)
  obtain ⟨w,mem,bit⟩ := foldOr_bit.mp ok
  have idx : w%16384=j := by simpa [Nat.shiftLeft_eq,Nat.testBit_two_pow] using bit
  have checked := List.all_eq_true.mp h.1 w mem
  simp only [checkArc,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,idx,qFromColumns_eq g] at checked
  have present := table_get checked.1.1.1
  refine ⟨arcPerm n w,arcTarget n w,checked.1.1.2,checked.1.2,?_⟩
  rw [checked.2]
  exact present

end E19Star.Data
end

/- StarSynth -/
section
/- Construct optional short witnesses. Every output is separately checked by Raw.chartCore. -/
namespace E19Star.Synth

def labelAt (labels v : Nat) : Nat := (labels >>> (4*v)) &&& 15

def col (v c : Nat) : Nat := 1 <<< (11*v+c)

def self (labels : Nat) : Nat := (List.range 11).foldr (fun v tail =>
  col v ((2 * labelAt labels v)%11) ||| tail) 0

def addTriangle (labels i tail : Nat) : Nat :=
  let (a,b,c) := Raw.xyz i
  let x := labelAt labels a
  let y := labelAt labels b
  let z := labelAt labels c
  let ab := (x+y)%11
  let ac := (x+z)%11
  let bc := (y+z)%11
  col a ab ||| (col b ab ||| (col a ac ||| (col c ac ||| (col b bc ||| (col c bc ||| tail)))))

def baseMask (B : List Nat) (labels : Nat) : Nat :=
  B.foldr (addTriangle labels) (self labels)

def assign : List Nat → Nat → List Nat × Nat
  | [],free => ([],free)
  | i::is,free =>
    let (a,b,c) := Raw.xyz i
    let x := 11*a
    let y := 11*b
    let z := 11*c
    let possible := ((free >>> x) &&& (free >>> y)) &&& ((free >>> z) &&& 2047)
    let first := possible ^^^ (possible &&& (possible-1))
    let occupied := (first <<< x) ||| ((first <<< y) ||| (first <<< z))
    let (rest,remaining) := assign is (free ^^^ occupied)
    (first.log2 :: rest,remaining)

def synthColors (B : List Nat) (labels : Nat) : List Nat :=
  (assign B (baseMask B labels)).1

/-- The endpoint color of a new arm is already available at the opposite endpoint.
The color twice the pivot label can also become available through the new endpoint pair. -/
def orient (labels base free : Nat) (holes : List Nat) : Nat × Nat × Nat :=
  let used := base ^^^ free
  let p := labelAt labels 10
  let twice := (p+p)%11
  let pivot := 1 <<< twice
  holes.foldr (fun i (l,r,s) =>
    let (a,b,_) := Raw.arm i
    let x := labelAt labels a
    let y := labelAt labels b
    let left := 1 <<< ((p+x)%11)
    let right := 1 <<< ((p+y)%11)
    let ua := used >>> (11*a)
    let ub := used >>> (11*b)
    let fa := free >>> (11*a)
    let fb := free >>> (11*b)
    let flag := 1 <<< i
    if ua &&& left == 0 && fb &&& left != 0 then (l ||| flag,r,s)
    else if ub &&& right == 0 && fa &&& right != 0 then (l,r ||| flag,s)
    else if ((fa &&& fb) &&& pivot != 0) ||
      ((x+y)%11 == twice && (ua ||| ub) &&& pivot == 0) then (l,r,s ||| flag)
    else (l,r,s)) (0,0,0)

def synthChart (B : List Nat) (labels : Nat) (holes : List Nat) :
    List Nat × Nat × Nat × Nat :=
  let base := baseMask B labels
  let (colors,free) := assign B base
  (colors,orient labels base free holes)

end E19Star.Synth
end

/- StarSynthIds -/
section
namespace E19Star.Synth
def orders : Array Nat := #[0xa9876543210,0x362908571a4,0x2184a903756,0x3804a921756,0x3124658a097,0xa0259684713,0x69718a23405,0x8950a463127,0x4038529a617,0x531694827a,0x57860a21394,0x41675320a89,0x853179402a6,0x5a397206481,0x915260a4738,0x5328091a467,0xa2409156378,0x49a65780132,0x935241a0768,0x64805a12973,0x14a63570892,0x78596a42013,0xa3902864175,0x7210368a945,0x267340819a5,0x189a6230475,0x83270549a61,0x9148a637052,0x3087546192a,0x8697432150a,0x3429017568a,0x4153a206879,0x9460713a582,0xa1486325790,0xa8167403952,0x268a3945107,0x75418a02936,0x76891a2534,0x37a05621948,0x7a465138209,0x58326470a91,0x407625a8931,0xa4182076539,0x39a42517860,0x6920a574381,0xa3046185792,0x1a792508643,0x85943072a16,0x53a67918024,0xa8304217596,0x4723081a569,0x218a9657340,0x71620835a94,0x1635728a049,0x1940265a387,0xa4872165093,0x4279563a801,0x48360a91275,0x1026a537894,0x6752403918a,0x4659a301278,0x8569a72143,0xa2410568739,0x9615a804327,0x35a68924710,0x28750a14693,0x160a8452379,0x604a5871932,0x53a20196874,0x351a6907428,0x38241a67590,0x85a47360921,0x467935a2018,0x47169853a02,0x46589a71203,0x5a801379624,0x3268a970415,0x961842a0357,0xa2915864730,0x17a02586943,0x7168409325a,0x89645a70321,0x4821579a63,0xa6945083127,0x2697a081354,0x51842693a07,0x1435960a728,0xa7698051324,0x8076a193542,0x1586307924a,0x52817a03694,0x4a936802517,0x450132789a6,0x5674821a390,0x83654207a19,0xa8436719520,0x4987013652a,0xa8137650429,0x9425716a803,0x8260759a341,0x8a061259473,0x84273a91560,0x52a97430861,0x7598462a103,0x9173602a584,0x3a456701982,0x891523a7460,0x240957316a8,0x8526943170a,0x158a6247930,0x5a934706128,0x692350a8741,0x638a2047951,0x9762341085a,0x4586a291730,0x2a458179036,0x6139870a452,0x175a4629308,0x915a0764832,0x571842639a0,0x8490236a517,0xa2675403819,0xa5307942861,0x16285a90734,0x10a25683749,0x5036198274a,0x270481396a5,0x2a706958431,0x1a243875069,0x1280694a735,0x7041869235a,0x146523a7980,0x5026a781349,0x4583a162709,0x390845a2671,0x91243875a60,0x13760a48952,0x30a85917264,0xa375849612,0x94056a12387,0x416079a8523,0x71940a26358,0x9a416038752,0x7a894631205,0x28917460a35,0x59170368a42,0x92a48157603,0x98a61203475,0x342086a9175,0x72634a05189,0x7023a845691,0x24859061a37,0x314082a6759,0x7958230a461,0x912764853a0,0x4a358926701,0x69852a74310,0x19765842a30,0x17a54238069,0x3524a187609,0x1258a647390,0x54197a82603,0x16a48327905,0x587214a0369,0x742a6385910,0xa3724650198,0x51907423a68,0x9321a450687,0x8a739215460,0x68920741a35,0x46512a37890,0x32598170a64,0x1076523498a,0x72690841a35,0x98407512a63,0x2458190367a,0x9a278510463,0x12573a68049,0x8069a215743,0x173824590a6,0x59420876a13,0x3128409a567,0xa0385716942,0x9247358a601,0xa6410983257,0x72419065a83,0x497a235618,0x9402a831765,0x5892670a431,0x3a490176825,0x6237850941a,0x73045a82961,0x51a28439076,0x18594a27036,0x5463709182a,0x28763a19405,0xa947536128,0x431207896a5,0x23014759a68,0x187a4952036,0x2310a457968,0x628a1730594,0x9843612a507,0x13274a96085,0x16395470a28,0x207865a3941,0x234a1650789,0x3647a258910,0xa9712345068,0xa8072154396,0x30967a52418,0xa532641798,0x8a260473519,0x80a43269175,0xa0158632947,0x51073a48962,0x7a490812563,0x251468309a7,0x91740a58632,0x19653a7824,0x45a19608372,0xa0936278415,0x82136497a50,0xa9172806354,0xa1728039456,0x462a7538019,0x637082a4951,0x510a4629378,0x892a5360471,0x5218904a736,0xa1358624790,0x476391a2805,0x9238651a074,0x129a4873056,0x5a476218039,0x4835216a790,0x218a4697503,0x530a2948167,0x6a980471352,0xa6027391845,0xa356129847,0x316048a5279,0x4a72391658,0x5023148a796,0x19a84736502,0x7a049286513,0x5096731248a,0x971a3285604,0x15849a62730,0x5810293a746,0x89a4153276,0x5609378a142,0x98a56017234,0x92367108a54,0x8215043679a,0x8a079163452,0x3290a415678,0xa6047215938,0x16389a02457,0x249657813a0,0x532a1608794,0xa7610538924,0x80a67359412,0x5102a948637,0x1093a754682,0xa8362745190,0x217a4890356,0x4250739a816,0xa3895471206,0x620938415a7,0x5219a083764,0xa0479685321,0x7a962518340,0x9354a618270,0x25a37946081,0x8245679031a,0x52a86310497,0x340a9186257,0x1725a34896,0x3428510976a,0x537401a9826,0x39a6724851,0x148973250a6,0x27095146a83,0x93716204a58,0x83106a27594,0x6513974082a,0x16530829a47,0x2a875049613,0xa8629417530,0xa4308567129,0xa9530642781,0x795132864a,0x412385907a6,0x50972a36814,0x9a54632817,0x50197328a64,0x279485061a3,0x92a73486051,0x38a29051674,0x396528074a1,0xa8142567390,0x420679a1358,0x5296a837014,0x3582a791064,0x5874261a903,0x37a48059621,0x41a03592768,0x1a672489035,0x570231a9486,0x1a807342569,0x7089521a463,0x47a03962185,0x6390a275814,0x73054a96182,0x3476125a098,0x192a5364708,0x387042156a9,0x69734a51028,0x7a298065341,0x756243089a1,0x5798413206a,0x375a6980214,0x375028a1694,0x406938a2571,0x27410963a85,0x492108a6537,0x52309a18764,0x1302a479658,0x4765380129a,0x5947a086231,0x5037261489a,0x3a769184025,0x65a82197043,0x802637a1495,0xa147589326,0x6578201934a,0x4861a259703,0x3071a685492,0x926473a1805,0x5932087641a,0x3490817562a,0x79450a82136,0xa2479365810,0x3268170a954,0x312678a9450,0x4736250a819,0x203958a1746,0x92178a64350,0x4305a168972,0x586129a3407,0xa3854016297,0x14572a80639,0x4301598a627,0x71842506a93,0x9302617584a,0x32694a01875,0x476912530a8,0x436a7908125,0x416798230a5,0x61a39207845,0x2a891546073,0x38a92715640,0xa1528067439,0x780453a1629,0x418097623a5,0x1385a672094,0x21895a6473,0xa5680147329,0x2406935817a,0x47519806a23,0xa2495708613,0x73056492a18,0x465a9180732,0xa3482076591,0x4016725983a,0x4138072965a,0x24753a61098,0x6590374128a,0x1473086a925,0x4039a167825,0x2381a597046,0x749018a2653,0x50684a79231,0x61a42578093,0x87a13952460,0x19346a50287,0x8a491725603,0x7269310a548,0x175243086a9,0x682350a1947,0x914586a2370,0x417286359a,0xa3297508614,0x748653129a,0x28601a59437,0x2891564703a,0x3670289a541,0x268530a9471,0x5723a469018,0x17264a39085,0x7a428095163,0x24035619a87,0xa4089153267,0x89564a01372,0x917402a5863,0x63908125a74,0x50687192a43,0xa1629350478,0x7205984163a,0x37018629a45,0x916037a4258,0x596431207a8,0x902853746a1,0x589276310a4,0x8521436790a,0x94a27603581,0x8061a945372,0x3705148926a,0x82a49156370,0x967a3542081,0xa7085164239,0x83915276a4,0x1967a245038,0x805a4713269,0x6082a597413,0x531649870a2,0x14a98573602,0x2895a130476,0xa725361849,0x94a36572801,0x320186974a5,0x3980547621a,0x1a847023596,0xa5079486123,0x8203549671a,0x82750436a91,0x385719a0426,0xa0169328754,0x153628704a9,0x29a57014836,0x2596170a483,0x7563048921a,0x7a846231095,0x7045623981a,0x74823a05961,0x2a975168430,0x9a68315247,0x35290748a16,0x4a315782906,0xa0827165394,0x7456182a39,0x2591708a634,0x5a794260813,0x81462a09573,0x215780a9346,0x894320715a6,0x184a3062795,0x17a40539286,0xa8267941350,0x76853241a9,0x7896352014a,0xa4386907251,0x43675891a20,0xa6102395748,0x5a936807124,0xa7069321548,0xa281765439,0x40873169a25,0x93246507a18,0x89a56742130,0x823471a5069,0x287a4190653,0x6a897201453,0x4863792a015,0x634827509a1,0x624a871593,0x3069154287a,0x93681740a25,0x264358a0179,0x3794820156a,0x824a0396157,0x8152603a749,0x712a0586943,0x6317a529408,0x6235879401a,0x9a65738142,0x18542736a90,0x5274861a903,0x725869a3401,0x812706539a4,0x6397a25814,0x2653718a094,0x91a83604257,0x73859421a06,0x4617a235890,0x3482067a519,0x7154a603829,0x5798a614320,0xa7429015386,0xa8925704163,0x492376a1508,0x9648013725a,0xa8735164029,0x56194a08372,0x32649750a18,0x87a91623054,0x5a764091382,0xa4961375208,0x539a4706128,0x74108a95263,0x310a5784296,0x2a13697854,0xa1734628509,0x84567129a30,0x573a9482610,0x2590137486a,0x687259301a4,0x4768251039a,0xa0712498635,0x854760392a1,0xa8014539762,0x86730491a52,0x3a621457098,0x4a516723890,0x8714329a560,0x5327a840619,0x302478a9516,0x905786a1243,0x5814620937a,0x67184539a2,0x250a6348791,0x1a487063952,0x5a438697012,0x590246178a3,0x257834109a6,0x39761824a50,0x758961430a2,0x967a3510824,0x345679218a,0xa2905734618,0x4607a185239,0x37580a61492,0x527318a9064,0x2154097a638,0x7459803a216,0xa4056813927,0xa7605219348,0x903a5467218,0xa1475089263,0x9a830542176,0x4a730569821,0x6a517829340,0x5034987a621,0x8790a421563,0x127a6594308,0xa2167584930,0xa3541698702,0x49a6372851,0x156a3820749,0x830946715a2,0x9382560a417,0x9087a425613,0x360829a1475,0x41756392a80,0x5934176a028,0x8a649372051,0xa3581704296,0x264053978a1,0x265a8371904,0x5a037162849,0x69a37058412,0x5a907231684,0xa8715204936,0x2134609a587,0x2359461807a,0x15809a42736,0xa8497052163,0x463250a1798,0x4209815a376,0x50a64279138,0x830657a1492,0xa4639507128,0x6501789324a,0x39a46578102,0x108563a7492,0x976432850a1,0x4a271385690,0x27a83596104,0x42a9358617,0x849753602a1,0xa6704192853,0x9736825014a,0x9812307a654,0x25a74908631,0x93a2718645,0x45623a18079,0x5473812a096,0xa9154632870,0x613540a8972,0x142976053a8,0x4902163758a,0x194a2863075,0x376192048a5,0x934761520a8,0x9a150482367,0x8a360492175,0x9376804521a,0x8a45971236,0x4189523a076,0x970843a1256,0x368147295a,0x2970541a836,0x352841a9706,0x519306874a2,0x41086352a97,0x4950381267a,0x9837504a261,0x34980a62715,0xa1796082534,0x834795621a,0x89630457a21,0x90157862a43,0x519073a8642,0xa6073852914,0xa1395468027,0x31670245a89,0x2a659417830,0x28a93075146,0x25a71630948,0x430a6972815,0x1987462a350,0x493a7261580,0x124a0576389,0x9826a037541,0x784653a0219,0x390512648a7,0x354798a0612,0x48a17263059,0x271a3068594,0x74296a15308,0x20681957a34,0x159340a2867,0xa0672483195,0x29480531a76,0x438027615a9,0x71a85406923,0xa8519620734,0x16a3295478,0x2301a784659,0x28a71496350,0x96254a31780,0x8765401392a,0x15a28340796,0x279314a0568,0x74086951a23,0x920a5846371,0x9603a847215,0x2658a91473,0x924a5107368,0x108457a3962,0x75a19023684,0x9287015364a,0x325061a9748,0xa1436509782,0x678594a1032,0x6754a83912,0xa9462138750,0x89627431a05,0x1973a650284,0x459381207a6,0x3a854102976,0x962734105a8,0x58074316a92,0x28359a61704,0x12980357a64,0x31854096a72,0xa2716853940,0x8934a065172,0xa3145068279,0x30a95187264,0x374185069a2,0x4790536a281,0x310495287a6,0x593248617a0,0x9208751a643,0x8352679a041,0x1062a794385,0x4a13578926,0x79821a3645,0x6048915723a,0x897153a4206,0x3564a890271,0xa2185769340,0x17264358a9,0x387a1904652,0x3927a810645,0x7643a198205,0x2740a965183,0x9625308714a,0x784a3910562,0xa1923856704,0x685074123a9,0x97461052a38,0x96823401a57,0x24a39675108,0xa3529064871,0x129503a4768,0x640a7512893,0x831750962a4,0x28671493a5,0x57421a80639,0x96a27318504,0x597862310a4,0x8a234761509,0x73a15084629,0x37561a48029,0x580a7294136,0x5029187a643,0x9a615248730,0x19a47523086,0x7a164592083,0x2a048395761,0x1967354028a,0x19732a85640,0x3752891460a,0x94623105a87,0x497026a5831,0x97a61458230,0x95320147a86,0xa3207186594,0x1327a895046,0x7106254a983,0x71382a94065,0x105a6397284,0x194260573a8,0x25091473a68,0x65a04728391,0x124a9756038,0x4186073592a,0x164783a5290,0x6a892375014,0xa9235041768,0x189647352a0,0x97548a62310,0x857369a1420,0x3815a709246,0x62839a57104,0x321075896a4,0x75413268a90,0x1847392a65,0x94251087a36,0xa7542083619,0x5a971240836,0xa7019364528,0x47560a18293,0xa9138760452,0x8476a152093,0x8071624953a,0x304a1956782,0x780425369a1,0x764821a3590,0xa143278659,0x4271a069385,0xa521376948,0x9734502a861,0x5a608714392,0x134650897a2,0x3560279a184,0xa7410362859,0x8942513067a,0x823a9706145,0x2a489503761,0x604152897a3,0xa8906534127,0x841a9350627,0x6a107589423,0x15a2386749,0x6291a470853,0x6a783409512,0xa1246873095,0x348219a7650,0x8219a350476,0x2a436719508,0x98a7453216,0x8471a923605,0x76392a5148,0x4807a526913,0x7389a164502,0x4a971235860,0x74528093a16,0x95024763a81,0x38765a4192,0x652147a0983,0x460792a8153,0x4965237a018,0xa0395621478,0x62108a79543,0x2a983567401,0x39057a12486,0xa8437950621,0x2910367a458,0x6750812943a,0x508a7624913,0x1856934a27,0x53927a4816,0x3251096a874,0x69a82053714,0x627413805a9,0x692a5831407,0x3210a869745,0x47891650a32,0x2a490518637,0x95a70618342,0x5a024398617,0x5a617430829,0x8904a237561,0x91563a40278,0x6a492580317,0x87a21530964,0x72401596a83,0x20987351a46,0x815034726a9,0x6072a483915,0x30a16482957,0x52a46837190,0x82406397a15,0xa7954801623,0x6973a12485,0x9a875406132,0x1896054372a,0x7a46392851,0x2789364501a,0x82a15306974,0x24685a1397,0x71653a90482,0x275693a1084,0x3270198a645,0x67a30582419,0x840675132a9,0x23a15079468,0x5a302718946,0x5736480a291,0x9276a134805,0x539a1476280,0xa1603782495,0x48a69057123,0x12937a06485,0x8312764a059,0x79582316a04,0xa8316597420,0x8945261a730,0x4627983a051,0x94562108a37,0x987615a2043,0x5a102963748,0x49716a50283,0x7156802a943,0x4069135a872,0x18530694a27,0x34960a28157,0x538621a7490,0x70952a38416,0x3406a592718,0x82156a40937,0x853714a9206,0x21973a48056,0x30a91548762,0x45a29683710,0xa1486539702,0x291480735a6,0x14a38079265,0x48a32016759,0x8914502763a,0x9257a483016,0x20a37461958,0x20a71685934,0x94758a1632,0x3a589627410,0x30261a48795,0x583461a7209,0x8047629a513,0x7381a450692,0x10695a24783,0x71965a34820,0x58740219a63,0x2096318547a,0x1692345a087,0x490361a5278,0x8902a456731,0xa395641278,0x25914860a73,0x3702614a985,0xa0761925843,0xa8962157430,0x57039a64128,0x6031754928a,0x7a348629150,0x4109852763a,0x5a280437691,0x1720984563a,0xa2561084793,0x7091536a284,0x1a850629734,0x8921a630547,0x60258793a41,0x906528147a3,0x2076193a584,0x80764915a23,0x9260574138a,0x756a9423108,0x67358a21094,0x847356129a0,0x581637429a0,0xa631782945,0x47a08623915,0x10a85324976,0x6714805293a,0xa2149085763,0x52a96741803,0x4a917506283,0x906485137a2,0xa459318762,0x4108a725639,0x3954286a017,0x3850479a162,0x9150826a743,0xa896312754,0x415a9026873,0x789213604a5,0xa3716952048,0x623584a917,0x3804a512697,0x683a9250417,0x68301a47295,0x3960a274158,0x841630a7259,0x21974a05386,0x876593214a0,0x7524986a031,0x3281549a076,0x6a184593702,0x432910857a6,0xa8723540916,0x16a39207548,0x108693a5724,0x9058a673241,0x7693045218a,0xa2903641587,0x83a01459267,0x209374165a8,0xa6019423758,0x48a90153267,0x54a3891726,0x3801574a269,0x97260415a38,0x621809457a3,0x84571a90263,0x1625879a403,0x87652a49301,0x1704a269358,0xa2614850739,0x814a0963257,0x50a98274631,0x3896a157042,0x453908276a1,0x95623a07418,0xa4830915762,0x367412809a5,0x9854236a017,0x475a2036918,0x2417930a568,0xa9046125738,0x85a07631492,0xa5104723698,0xa5046173289,0x5a970468321,0x8096a352147,0x518a3947260,0x3596a417820,0x8357210a496,0x35a87426109,0xa4532806719,0x759a4860321,0x294673105a8,0x5703214698a,0x9364572810a,0x1204a695783,0x536971a2840,0x9a371680245,0x42a59071683,0xa1382469507,0x4382a507691,0x695704a1382,0x7016589324a,0x57920136a84,0x93620784a15,0xa0415637982,0x7538124906a,0xa5469321780,0x2908431a756,0x3897a201465,0x7562139a84,0x1764509a832,0x91725386a40,0x5032617894a,0x183407a5629,0x62915784a03,0x60a47158932,0x734519862a0,0x7501846932a,0x36a59480721,0x561023a9847,0x9682017534a,0x7a014369825,0x3706854a192,0xa5042967183,0x384506a1972,0x52187a46039,0x761a8594032,0xa8962347150,0x36805a29174,0x502a4986731,0x5612a93478,0x206a4173598,0x49136527a8,0x370154892a6,0x598736a0214,0x7842563910a,0x850a3496127,0x15923a86470,0x3759a061284,0x5748293601a,0x1a864905732,0x3a741905682,0x8106254739a,0x128a6490537,0x381925a6704,0x5984317a26,0x671a3894250,0x63a29541087,0x610a8257493,0xa6097128453,0x7160a824953,0x92a68453071,0x42136759a08,0x1853794a26,0x2834a15976,0xa9241835076,0x236a5018974,0x258143a6970,0x5641a297038,0x60348521a79,0x2743896510a,0x1a570428936,0x73a96048125,0x561078a2943,0x4567189a302,0x35824197a6,0x6108a974532,0x9328506a714,0x31a05764928,0x172a6853094,0x293a5784106,0x8a769142035,0x97a06483152,0x3081a657249,0x680237a1549,0x59a36127840,0x319048a6257,0x7645a908321,0x9602837451a,0x5046a182397,0x79126a53408,0x91370a45628,0x78403169a52,0x56140a23789,0x1982057346a,0x4891503672a,0xa0579216834,0x9a278365140,0x321590a7864,0xa9486037251,0x80359472a16,0xa9708145623,0x192865a0347,0xa2714950638,0x239a0465781,0x426359a871,0x81960452a73,0x53962a47801,0x57436a29018,0xa0382914765,0x9230a765418,0x490a3167852,0x5a943208617,0x49067a83521,0x90673582a41,0x2813047695a,0x29a40683517]
def ids0 : Array Nat := #[0x800,0x800,0x800,0x801,0x401802,0x804,0x805,0x806,0x807,0x202804808,0x20340600b,0x20400780e,0x409011,0x40a013,0x40b015,0x403817,0x40c818,0x81a,0x81b,0x81c,0x801,0x800,0x805,0x207c0f01d,0x410820,0x209011822,0x209c13025,0x414828,0x41582a,0x201816007,0x200016818,0x20c01782e,0x20b019031,0x20001a033,0x20dc1b035,0x20e81c838,0x41e03b,0x83d,0x41383e,0x41603f,0x840,0x83d,0x421041,0x421043,0x422844,0x423846,0x424848,0x41604a,0x800,0x842,0x804,0x81a,0x800,0x800,0x800,0x109c1342604b,0x10001402504f,0x429051,0x412053,0x204c2a854,0x20482b856,0x21682c858,0x42e05b,0x42f05d]
def ids1 : Array Nat := #[0x43005f,0x431061,0x432063,0x43285b,0x21a033866,0x43484a,0x43586a,0x43686c,0x43786e,0x437070,0x21c812071,0x20003985a,0x21d83a874,0x21e43c077,0x43d87a,0x21f83e87c,0x22044007f,0x441882,0x401884,0x443085,0x111422444087,0x22344608b,0x44088e,0x22444808f,0x225049892,0x20c04a848,0x225c29096,0x44c898,0x20c04d89a,0x44e085,0x22784309d,0x22505009f,0x2204510a1,0x2294520a3,0x229c3e0a6,0x11562a8548a8,0x4568ac,0x4578ae,0x45805e,0x20005887e,0x4598b2,0x45a8b4,0x45b8b6,0x22e45c006,0x4528ba,0x4598bb,0x45e8bc,0x4210be,0x40c8bf,0x8c0,0x8c1,0x84a,0x8c2,0x8c3,0x840,0x8c4,0x4000c5,0x46301b,0x4210c7,0x8c8,0x8c9,0x83d,0x4028c1,0x4210ca]
def ids2 : Array Nat := #[0x4660cb,0x41b8cd,0x8ce,0x8cf,0x4210d0,0x887,0x8d1,0x469005,0x8d3,0x8d4,0x46b0d5,0x842,0x804,0x8aa,0x8aa,0x800,0x801,0x11ac360048d7,0x116e3686c849,0x23706d81e,0x201c6f0dd,0x1128234000df,0x100e088708e0,0x229c7104e,0x2394720e3,0x4408e6,0x20585b8e7,0x4690e8,0x10a43a874874,0x4760eb,0x4468ed,0x200077044,0x4780ef,0x41c0f1,0x23d0798f2,0x21d87b0f5,0x23e0210f7,0x23ec7d0f9,0x20e0280fc,0x23fc7f0fd,0x20108003e,0x240c81101,0x200082904,0x436018,0x20c014906,0x484107,0x242869909,0x48610b,0x201c2f90d,0x24408790e,0x22a821911,0x245089912,0x22508b115,0x21b864117,0x20008c918,0x246c8d0df,0x24788e91c,0x201c9011f,0x113c48890907,0x124411c92123,0x23306f125,0x249c930e6,0x24a894928,0x20589612b]
def ids3 : Array Nat := #[0x24bc9712d,0x242824130,0x24cc99131,0x126c4d49a121,0x24e49c137,0x127839c9d93a,0x127e4f88813d,0x250498940,0x478142,0x4a1936,0x485144,0x4a3145,0x112a524a4147,0x252c8614a,0x111a5340114c,0x2540a794e,0x114a54848951,0x400153,0x4aa954,0x4ab0bc,0x2564ac157,0x42995a,0x4ad884,0x2574ae0b7,0x2580af95e,0x2574b1161,0x4a3094,0x232c11163,0x23188f964,0x4b3165,0x4b38cc,0x4b405a,0x25a8b4909,0x46c16b,0x40396c,0x20b04696d,0x24d8b70ca,0x25c03a16f,0x2118b9171,0x2018ba173,0x25d8ba90d,0x4bc177,0x25ecbd179,0x22dcbe130,0x2070be945,0x22786517e,0x2604c017f,0x260cc1048,0x4c2175,0x22dcc284a,0x22dc06965,0x261864977,0x25c4c4187,0x22dcc4975,0x4c598a,0x2618c6072,0x20581e8f0,0x2278c695b,0x2640c798e,0x4bf991,0x25bc73192,0x403192,0x264c9d191,0x209cca994]
def ids4 : Array Nat := #[0x201424196,0x226ccc197,0x201c52987,0x455199,0x20401099a,0x4b6871,0x2014ce19b,0x23fccf19d,0x22dc0a99f,0x4cf9a0,0x4d08b4,0x2348d19a2,0x4d29a4,0x2698d1009,0x22dcd41a7,0x26acd51a9,0x4d69ac,0x2068d79ae,0x4d80bd,0x22dc1b9b1,0x4d99b2,0x4da136,0x2018a9178,0x4b80d6,0x201cdb1b5,0x4db874,0x2348dc9b8,0x22dcdd9ba,0x4489bc,0x2000581bd,0x4df9be,0x2064001c0,0x4e11c1,0x2018e197e,0x4e21b0,0x4e31c5,0x4e3867,0x211ce414c,0x2068e51c9,0x2574e4900,0x22e403909,0x416171,0x2014a81cb,0x4e69cc,0x4e70f2,0x4e81cf,0x4dc9d1,0x26ece99d2,0x2014ea9d4,0x24fceb9d6,0x2140ec9d8,0x204c59199,0x2010ed1d6,0x463829,0x26dced872,0x2778ee9dc,0x24bc0617a,0x9df,0x9e0,0x9e1,0x9ad,0x9e2,0x9e3,0x8c5]
def ids5 : Array Nat := #[0x842,0x9e4,0x9e5,0x999,0x9e6,0x9d3,0x8dc,0x9ca,0x9e7,0x9e8,0x9e9,0x9ea,0x83d,0x996,0x9e6,0x9eb,0x81b,0x9b7,0x914,0x909,0x8b9,0x9ec,0x9d8,0x40094f,0x81b,0x9e9,0x4001ed,0x9ee,0x999,0x9ef,0x8aa,0x800,0x800,0x801,0x20c0f89f0,0x2108f906e,0x20484d1f3,0x27784d1f4,0x46304b,0x2018fa87a,0x26acfb9f6,0x27e8fc9f8,0x201cfd855,0x26dcfe9fc,0x27f82e873,0x2800ff97f,0x21b848201,0x23fce686c,0x211d01a02,0x201807a04,0x20dd03205,0x21c904207,0x2348fb209,0x5050e0,0x20190620b,0x220466068,0x4fda0d,0x201084a0e,0x50820f,0x469211,0x5090f9,0x21110a213,0x2048f39a6,0x4ff215]
def ids6 : Array Nat := #[0x50ba16,0x50ca18,0x50d12d,0x50e21b,0x400a1d,0x28810fa1e,0x2058c2a21,0x4d2a22,0x2348f4894,0x512223,0x42b225,0x289866012,0x514227,0x4578df,0x201c0d229,0x28b115a2a,0x22a893854,0x21b916932,0x5170f9,0x5178c1,0x212518109,0x45ca31,0x4aea20,0x519a32,0x49b230,0x28d0790c6,0x51b235,0x51b8c1,0x20040d1a6,0x22042d222,0x482126,0x23fca40e6,0x28a083a38,0x23b01f239,0x42f98a,0x20649623a,0x21091e23b,0x51ea3b,0x20151f1fd,0x20691f86e,0x21f920109,0x521241,0x20148aa43,0x4039fd,0x4a4899,0x42e244,0x291496845,0x2779231f7,0x211c230b8,0x21e924247,0x292924249,0x24292624b,0x261cd324b,0x211d2724d,0x22e42724f,0x29452824c,0x29486900a,0x211d2a253,0x21b92b255,0x20f12ba4f,0x2148f1a58,0x23e84e0f5,0x20187b259,0x20192da5a]
def ids7 : Array Nat := #[0x21092e0e5,0x204d2f25d,0x2124aa25f,0x20013025f,0x2118d1a45,0x2988fe261,0x206cc3a63,0x20013206e,0x231533265,0x210934267,0x217d35269,0x2070b126b,0x200136015,0x2065140f9,0x29b45b819,0x29c137a6e,0x29cd39271,0x2294faa74,0x23e13a84b,0x21687b077,0x24513ba76,0x425a78,0x21146b0da,0x29ed3d279,0x25b53ea7c,0x22049ca7e,0x2a00eba7f,0x22940f1b6,0x541281,0x5419d8,0x48da84,0x2614f7043,0x2a18f4a85,0x200004a87,0x2a25440f6,0x22e08012a,0x2014141f7,0x20e13f954,0x225d45216,0x2064e2201,0x287513a8b,0x206d46138,0x212458a8d,0x42780c,0x402a8e,0x201c6528f,0x402877,0x463a90,0x28a1489d2,0x20591e288,0x2a4d4908c,0x253ca7069,0x23494aa94,0x26254ba96,0x209d4ca98,0x23254d21a,0x20714da19,0x23354ea9c,0x21c94f080,0x20907229f,0x21246890e,0x20684b2a0,0x550a20,0x4a0124]
def ids8 : Array Nat := #[0x22a9440b9,0x2004f4aa2,0x20145c921,0x2a8c03a08,0x22dd52aa4,0x2a9c5aaa6,0x205954aa8,0x51e2aa,0x20b12e852,0x28d0b19fe,0x4e087c,0x2004f8aab,0x2004392ac,0x4e0aad,0x55726c,0x5582af,0x440102,0x416084,0x4528ac,0x206c71807,0x558957,0x46c2b2,0x43400b,0x55a2b3,0x424ab5,0x55bab6,0x440ab6,0x55cab8,0x20687daba,0x22e4ababb,0x2108449ae,0x22e485167,0x21186cabc,0x541266,0x25f95e8a6,0x23494b2be,0x437abf,0x205922ac0,0x56085a,0x4d09d9,0x21f8b1187,0x2064b6a01,0x22e0c8ac2,0x51e246,0x56184c,0x469197,0x56208b,0x55dac5,0x4e7a8b,0x2109631a1,0x20c1642c7,0x206521a02,0x2005652c9,0x2064e5acb,0x5661f7,0x5672cd,0x5132cf,0x40e0c5,0x22a968ad0,0x2204f52d2,0x20f88aad3,0x56a229,0x49f9c0,0x4d12a4]
def ids9 : Array Nat := #[0x424ad5,0x20c11d2d6,0x22556b8c9,0x20b155a42,0x56c09c,0x20543ca00,0x2b644baa0,0x56d0e3,0x56e2db,0x56eab4,0x4642de,0x41c16b,0x56f9b3,0x22942fae0,0x23b002194,0x50c289,0x5709e9,0x403036,0x571ae2,0x2348032e4,0x41bae5,0x453ae6,0x261973801,0x574203,0x5748d0,0x20b175aea,0x22dc2100b,0x5760e8,0x2005042e0,0x5240b3,0x23fccf2ed,0x2bb8968b1,0x205960aef,0x205027184,0x4bea63,0x21083c8f3,0x21480faf0,0x21097886a,0x201913af2,0x201d7a2f3,0x28b17b2f5,0x2108c3948,0x20597baa1,0x23fc33af8,0x4182f9,0x21097dafa,0x57e28f,0x2204ab938,0x57ea1d,0x2204e222c,0x2049250fb,0x21c97f28f,0x4ffaa9,0x2005802ff,0x581301,0x212582303,0x485229,0x583305,0x2118c4a36,0x21f960307,0x44e308,0x585309,0x2000ee30b,0x23fc2297d]
def ids10 : Array Nat := #[0x209c56b0c,0x20918699f,0x4c430e,0x21098830f,0x204d88997,0x200809b12,0x22e446b13,0x403ad7,0x4c81cc,0x210823175,0x2048bdb14,0x446315,0x20658b1bd,0x210964958,0x22041d0fb,0x21098c317,0x20498d319,0x20f11d8a3,0x458aa6,0x58e31b,0x52b128,0x4f4b1d,0x20b0328b9,0x2640f9079,0x22048206c,0x21e58f06c,0x25b538842,0x21f8adb0f,0x2108b231f,0x233484b20,0x553321,0x201c669b0,0x431261,0x5912b4,0x2108660d3,0x201ccb862,0x4fda24,0x25753e9c4,0x2169919fb,0x220566aac,0x59205f,0x225121ac9,0x22e4569b1,0x20199287d,0x447b26,0x248829b27,0x25f194b28,0x20b195037,0x20692b2a5,0x20b00d223,0x248890b2b,0x20106f1c4,0x40d32c,0x22dcf9080,0x2068299cf,0x2cb533997,0x20011003f,0x2000b003e,0x2cc197b2e,0x2109918bb,0x23fc5ca6d,0x47807d,0x2ccd99331,0x2294dab34]
def ids11 : Array Nat := #[0x22a95a217,0x22e522b35,0x25b59b099,0x20019b921,0x59cb38,0x8c7,0x807,0x8e5,0x800,0xb3a,0x9e1,0x8b9,0x868,0x8dd,0x8dd,0x9e1,0x9e1,0x83c,0x8c6,0xb3b,0x83d,0x984,0x8dd,0xb3c,0x94f,0xb3d,0x8c5,0x9e6,0x8d8,0x8aa,0x93c,0xad4,0x8dd,0x809,0x83c,0x800,0x59fb3e,0x47db40,0x41f837,0x261cfa23c,0x461b41,0x2014bca46,0x2010db342,0x206492b43,0x2014a7344,0x40aae8,0x2005a29e3,0x2c894b205,0x4f197d,0x201957b46,0x47d1fb,0x407b1d,0x41c9c1,0x20c13302d,0x44a271,0x22a836b47,0x20142fb48,0x425989,0x48c349,0x261cc4aec,0x22342fab9,0x20b13f345,0x2015a5b4a,0x50e34c]
def ids12 : Array Nat := #[0x5a6a0a,0x21b9a7b4e,0x2d45a834e,0x43d814,0x45704e,0x562352,0x201c2c87b,0x5a9ae9,0x22dc6380d,0x200549b48,0x440a71,0x211cd91af,0x25ed6b354,0x20dd9d992,0x22059313a,0x20b02f830,0x40b131,0x2005aa95e,0x536b56,0x453b57,0x5a4923,0xb58,0x4bfb59,0x5ad21c,0x46bb5b,0x20153935c,0x22e1ae971,0x4c3b5e,0xa66,0x538b5f,0x201cc0b60,0x4dcb61,0x2049a6b62,0x51e363,0x4cca3c,0x22a8dd364,0x5b2909,0x516039,0x421146,0x2488162a7,0x2004dd366,0x40d8e0,0x201db38e6,0x5b4b68,0x403b6a,0x4ae997,0x51a138,0x50136b,0x207096b6c,0x55a03e,0x20b18b1fb,0x418201,0x20b1b690f,0x201c5f8e5,0x41f19a,0x2349b7b6e,0x22a9b8179,0x59e1b8,0x5b9371,0x206d3ab73,0x5ba31c,0x5ba8fb,0x44092f,0x59e00e]
def ids13 : Array Nat := #[0x5bb156,0x428231,0x2015bc377,0x20005ba2c,0x2015af2b1,0x5bc8df,0x55724b,0x20153fa37,0x50f0f9,0x20648404e,0x20688b0f3,0x27a409b75,0x5bd288,0x22450737b,0x40b266,0x457a6d,0x5be23e,0x20706ab7d,0x20b1bf1f5,0x2c897cb7f,0x42baa6,0x466a33,0x22a9a60ad,0x2335470f9,0x21187bb80,0x22a924980,0x24fdc1381,0x21085bb83,0x418384,0x2245c3385,0x23e036387,0x2109c3247,0x5c4b88,0x22a8fdb4f,0x20b1c5332,0x56b34f,0x201c79b8b,0x46338c,0x5c738d,0x206893175,0x21083720d,0xa7e,0x51c888,0x24889338f,0x206476390,0x20690f2be,0x20685e24a,0x522231,0x532b91,0x2000c4230,0x2349c92cb,0x2004bb8e6,0x20199506e,0x545b93,0x43bb94,0x49b04c,0x5caac1,0x4b3077,0x200413b71,0x4bb396,0x20ddcbb67,0x2349cc10e,0x5a9b99,0x51f154]
def ids14 : Array Nat := #[0x41bafe,0x22e483068,0x423843,0x4acb49,0x4b5201,0x4059b3,0x22a85fb9a,0x504830,0x5cd9da,0x20689539c,0x5ce9ac,0x20008ab9e,0x52c9ac,0x2205cf8d8,0x2000f094d,0x2064f73a0,0x45500d,0x42126d,0xba1,0x463ba2,0x22a9c824b,0x2488230a2,0x201dd180f,0x22a89aba4,0x209dd2ac7,0x475125,0x20b0e98ed,0x403222,0x5c5949,0x201550371,0x2205a613d,0x4039cd,0x4e4ac7,0x23492a9f2,0x465136,0x2109d3ba6,0x200023152,0x546b93,0x48532a,0x4039a9,0x455800,0x45c921,0x560a8e,0x4910b3,0x5d4ba8,0x463967,0x525230,0x403121,0x4ff201,0x52508b,0x45cbaa,0x452b8f,0x21085c121,0x40cbab,0x571080,0x40e3ac,0x498a00,0x23300a9f0,0x2069d6b26,0x20dc80bae,0x20016aa28,0x44e887,0x58ab91,0x2014091b0]
def ids15 : Array Nat := #[0x44aa0e,0x4cca69,0x5d83af,0x4c3344,0x448bb1,0x2349d90fa,0x5d99bb,0x4e0bb4,0x5da8f9,0x594bb6,0x2edca889e,0x4f5bb8,0x440bb9,0x2a4dd9951,0x5c821f,0x4373ba,0x4a6833,0x47d04e,0x4280a1,0x206d8dafa,0x2488c11c1,0x5d4957,0x44bbbb,0x4c1246,0x453a6f,0x4003bc,0x51612a,0x2001de989,0x43099a,0x5dfbbe,0x47fbc0,0x40509e,0x5e0a6d,0x4230d6,0x4e215e,0x4033c2,0x40b3b0,0x5e23c3,0xaa5,0x421202,0x201489116,0x5e33c5,0x2059e43c7,0x5e4904,0x5e5009,0x21099daf7,0x4853cb,0x4213cc,0x40018b,0x4ae90b,0x4a585a,0x40c9c5,0x4161aa,0x402aa6,0x42d0a5,0x4489f3,0x5e684e,0x4163ce,0x51e34a,0x4e6032,0x51d9a2,0x465a1d,0x4b4b98,0x402bcf]
def ids16 : Array Nat := #[0x2019411a2,0x5d81ee,0x5d807a,0x47d1b8,0x41f0d0,0x4221a2,0x2291e135d,0x406bd0,0x2251e93d1,0x206de9b25,0x5ea038,0x204919891,0x20dc6c323,0xb52,0x5ea8ec,0x46c044,0x4400e5,0x53335d,0x44f3d6,0x5d4abb,0x46c3d7,0x48dbd8,0x45c8b4,0x45512a,0x452a66,0x55880e,0x579a66,0x497a4b,0x5760d7,0x4e9836,0x5ec8a5,0x4cf0bc,0x5ed2ce,0x49b1fe,0x462bdb,0x201471006,0x26bce33dc,0x21f81f2bd,0x5eea64,0x25ed763de,0x45bbb0,0x234970131,0x41820b,0x2068bcbdf,0x2659adb5a,0x5f0052,0x46c3e1,0x5f1350,0x5e03e3,0x4033e3,0x4acafe,0x49fb1c,0x41628e,0x40014d,0x5f23d1,0x206864a76,0x201dbcbe5,0x440be6,0x5f3a8b,0x40332d,0x4550db,0x429091,0x5f43cb,0x4d6a8e]
def ids17 : Array Nat := #[0x44ab63,0x44f0a7,0x400a55,0x462966,0x46abe9,0x40b00a,0x40036f,0x43705f,0x40b3ea,0x46322c,0x4248d7,0x40fbeb,0x4402a6,0x5b7bec,0x4052ec,0x44094a,0x45f1d4,0x42f3ed,0x40dbee,0x5f7804,0x40a9a4,0x5d817e,0x40386a,0x47fadc,0x44a0a8,0x462bf0,0x44abe0,0x4163f1,0x5793f2,0x2064fc104,0x5f426b,0x22e48abf3,0x20143cbb1,0x209c4b9ff,0x4039d2,0x421000,0x200160957,0x4271aa,0x4ea3f4,0x201de2bf5,0x5393f6,0x52fbf7,0x40004e,0x568162,0x448b5d,0x45504e,0x40d364,0x5303f8,0x58486b,0x464bf9,0x44d20b,0x463bfa,0x58e224,0x5f4387,0x400ace,0x4b8323,0x4b6a57,0x4bdbfb,0x431197,0x40d23b,0x4f3b61,0x40512c,0x560bfc,0x4bda19]
def ids18 : Array Nat := #[0x40585a,0x577115,0x49b015,0x557188,0x49b3c0,0x400a99,0x58dbd0,0x2049ff3fd,0x466320,0x47c38a,0x453867,0x402ac9,0x453bff,0x402c00,0x20060094b,0x44a402,0x40221c,0x4028fe,0x54721d,0x44f3b0,0x45c8c6,0x5d80f5,0x42ab2a,0x50033f,0x41d293,0x4211d1,0x49e403,0x585909,0x4c82d5,0x602c04,0x47283a,0x46604a,0x60304e,0x51404e,0x44bbc0,0x4093ae,0x805,0x801,0xba9,0x801,0xb5b,0x813,0x822,0x83c,0x93c,0x9a3,0x805,0x83c,0xc07,0x47f8b7,0x5a883a,0xa84,0x42d3f4,0x45c408,0x4292c2,0x604bfa,0xc0a,0x914,0x40c976,0x49e40b,0xb06,0x40a3c5,0x45b85f,0x51a40c]
def ids19 : Array Nat := #[0x448a55,0x403ab6,0x4538c7,0x5bd40d,0x607256,0x40240f,0xc10,0xa05,0x40cbbd,0xc11,0x4aea4a,0x536c12,0x4090df,0x402c13,0x9b7,0x47fa71,0x84d,0xc14,0x821,0x41bc15,0x49e2a5,0xc16,0x9bf,0x4550df,0x40397f,0xc17,0x4212e3,0xac4,0xb68,0x5ea26f,0xc18,0xc19,0x802,0x906,0xc1a,0xabd,0x41ba04,0x491269,0x9e9,0xb34,0x497b72,0x402b91,0x40092b,0x4002e0,0x956,0xc15,0xa7c,0x49c23e,0x45bc1b,0xc1c,0x60e8a3,0x8d3,0x400051,0x421197,0x4aec1e,0x400956,0x400108,0x90b,0x5913a9,0xaee,0xc0c,0x40004b,0x465bfa,0x41d3a9]
def ids20 : Array Nat := #[0x8d8,0x8d9,0x424be3,0xc1f,0x40cb1a,0x44637a,0x4550d7,0x40037e,0x82c,0x87c,0x403c20,0x44084a,0x40040c,0x9fb,0x80c,0x485109,0x40d2dc,0x429259,0x525c21,0xbcf,0xc22,0xbbf,0x47da2d,0xa16,0x400991,0xa8b,0x491423,0x47fba1,0x9e5,0xbf9,0x40c997,0x403c24,0x9a9,0x440c25,0x400c1e,0x804,0x400259,0x40038d,0x400426,0xc27,0x9a4,0x9b7,0xb1a,0x40e2dd,0x40d428,0x97a,0xa43,0xc29,0x843,0xbcf,0x46c1f3,0xc2a,0x8a4,0x40221b,0xab5,0xc2b,0xaa7,0x448991,0x44a19d,0xbe8,0x5258b7,0x413c0e,0x45c85d,0x45b9f7]
def ids21 : Array Nat := #[0xafd,0xc2c,0xc2b,0xb38,0x8ca,0x400c2d,0x40d0b8,0xc2e,0xa5f,0x45cbd0,0x40515c,0xb5d,0xb74,0x40d855,0x96a,0x40015f,0x403be4,0x45bbbf,0xc2f,0x51a430,0x51e1e9,0x4c12bf,0x44f1c2,0xc2b,0x99a,0x9aa,0x5ed1cb,0x990,0x99d,0x41c431,0xa1d,0x945,0x4c8403,0x45b9c4,0x42915f,0xc05,0x47fa98,0x4c3bc3,0xaee,0x46935c,0xa0e,0x809,0x45b8ae,0x409c32,0x402c33,0x200021434,0x40e2e0,0xbac,0x51a435,0x44a436,0x403013,0xa37,0xb1a,0xa74,0x4163ca,0x402126,0xc37,0x48507a,0x8b0,0xa28,0x400abd,0x452c20,0x54d84b,0x4c817a]
def ids22 : Array Nat := #[0x446045,0x906,0x402c0b,0x97e,0xb7e,0x421438,0x455313,0x921,0x9c9,0x5560f0,0x4d1047,0xba9,0x402c39,0x448c3a,0x44a2e2,0x4c122c,0xa99,0xbac,0xc3b,0x40243c,0x409118,0x800,0x469402,0xa8b,0xc3d,0x45cbbb,0x40017f,0x40324a,0x416024,0x40ac00,0x44043e,0x45ca37,0x41637b,0xc3f,0xb95,0xc40,0x400a7b,0xc41,0x4c842c,0x402bd8,0x894,0x96b,0x403be4,0x815,0x904,0x44a05a,0x906,0x4b5438,0xab6,0x423ad7,0x5cc17f,0x4e6a14,0x4cb04a,0x45528e,0xc42,0x46929b,0x402bd2,0x403411,0x469128,0x4091b8,0xb8a,0x55797b,0x5a8936,0xbda]
def ids23 : Array Nat := #[0x43f3e5,0x82c,0x44a0b7,0x87b,0xc09,0x8a3,0x4210a3,0x90c,0xbab,0x413c43,0xbc2,0x45babb,0x440c09,0x402c44,0x40d861,0x400445,0x5ef101,0x4912c5,0x400b58,0xc46,0x4212a1,0x40e197,0x418393,0x46905f,0x44ab58,0x46790c,0xa83,0xaf5,0x40c8e6,0x5e4c47,0x40383d,0x5bd34c,0xc48,0x423bef,0xbd0,0xa7d,0xb23,0x9d1,0x402233,0x48d8c5,0x42f282,0x409308,0x4028b9,0x800,0xc49,0x8f5,0x866,0xc2e,0xa99,0xab6,0x42137e,0xc03,0x9fe,0x815,0x42112a,0xa56,0xc4a,0x8f8,0x984,0x819,0x8c9,0xaf6,0xbab,0x847]
def ids24 : Array Nat := #[0x8e8,0x8d2,0x8d2,0x8ec,0x812,0x8e5,0x849,0x936,0x812,0x976,0x976,0xc42,0x9e9,0xb86,0xa4a,0x847,0x80b,0x894,0x80e,0x9ad,0xc29,0x805,0x9fe,0x8c7,0xa2c,0x905,0xa28,0x8d8,0x80e,0x8d8,0x8c6,0x853,0x9ee,0x83c,0x80f,0xa4a,0xb5a,0x8f8,0x846,0xaa7,0x815,0xa4a,0x8d8,0x939,0x835,0xa2c,0x82c,0x93c,0xa00,0x982,0xa1d,0xb8f,0xb30,0x83e,0x852,0x83e,0x9e8,0xc4b,0xb98,0x881,0x830,0xb7e,0x87c,0x850]
def ids25 : Array Nat := #[0xa02,0xa02,0x8c6,0x86e,0x81a,0x800,0xa4b,0x812,0x84e,0xa4b,0xaa9,0xb72,0xa45,0x847,0x9e9,0x9d9,0x85a,0x8bf,0xc42,0xb30,0x9a5,0x849,0xbcb,0xb5e,0x847,0x99e,0x830,0xa2c,0xac8,0xaaf,0xba9,0x9b1,0x852,0x821,0x80a,0x89e,0xb64,0x81f,0x830,0x9a4,0x89e,0xa66,0x83e,0x8b7,0x800,0x842,0xa93,0xba9,0xae1,0xbe1,0x801,0x8d2,0x8ff,0x801,0x807,0x881,0x800,0x891,0x81a,0x81a,0x837,0x81a,0x837,0x8ff]
def ids26 : Array Nat := #[0x8b9,0x842,0x82c,0x990,0x81a,0x8a5,0x82c,0x81a,0x842,0x8aa,0x847,0x800,0x819,0x922,0x801,0x842,0x8aa]
def idsPages : Array (Array Nat) := #[ids0,ids1,ids2,ids3,ids4,ids5,ids6,ids7,ids8,ids9,ids10,ids11,ids12,ids13,ids14,ids15,ids16,ids17,ids18,ids19,ids20,ids21,ids22,ids23,ids24,ids25,ids26]
def orderIds (a : Nat) : List Nat :=
  let w := (idsPages[a/64]?.getD #[])[a%64]?.getD 1
  (List.range (w.log2/11)).map (fun i => (w >>> (11*i)) &&& 2047)
end E19Star.Synth
end

/- V2Charts -/
section
namespace E19Star.Data.V2
open E19Enum

def charts (a : Nat) (B : State) : List PackedChart :=
  let hs := Fast.holes B
  (Synth.orderIds a).map fun i =>
    let w := Synth.orders[i]?.getD 0
    let (colors,left,right,spare) := Synth.synthChart B w hs
    ⟨fields 11 4 w,colors,left,right,spare⟩

def topCheck (col : Nat → Nat) (a : Nat) : Bool :=
  let B := stateAt 10 a
  topFastCore col B (charts a B)

theorem topCheck_at {col : Nat → Nat} {j q a : Nat} {B : State}
    (g : GateAt col j q) (row : (table 10)[a]?=some B) (ok : topCheck col a=true)
    (fit : admissible 10 B q=true) :
    ∃ c : PackedChart, Raw.chartCore B c.labels c.colors c.left c.right c.spare=true ∧
        covers (c.left ||| c.right) c.spare q=true := by
  unfold topCheck at ok
  rw [stateAt_of_mem row] at ok
  exact topFast_at g fit ok

end E19Star.Data.V2
end

/- StarBitPacking -/
section
namespace E19Star

def pack48 (word : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => pack48 word n ||| (word n <<< (48*n))

theorem pack48_bit (word : Nat → Nat) (bounded : ∀ n, word n < 2^48) (n j : Nat) :
    (pack48 word n).testBit j =
      if j < 48*n then (word (j/48)).testBit (j%48) else false := by
  induction n with
  | zero => simp [pack48]
  | succ n ih =>
    rw [pack48,Nat.testBit_or,ih,Nat.testBit_shiftLeft]
    by_cases old : j < 48*n
    · have left : ¬ j ≥ 48*n := by omega
      have within : j < 48*(n+1) := by omega
      simp [old,left,within]
    · have left : j ≥ 48*n := by omega
      by_cases within : j < 48*(n+1)
      · have quo : j/48 = n := by omega
        have rem : j%48 = j-48*n := by omega
        simp [old,left,within,quo,rem]
      · have large : 48 ≤ j-48*n := by omega
        have small : word n < 2^(j-48*n) := Nat.lt_of_lt_of_le (bounded n)
            (Nat.pow_le_pow_right (by decide : 0 < 2) large)
        simp [old,left,within,Nat.testBit_lt_two_pow small]

end E19Star
end

/- StarColumnsData -/
section
namespace E19Star
private def ones (n : Nat) : Nat := (1 <<< n) - 1
private def addOnes (n x : Nat) : Nat := (x <<< n) ||| ones n
private def join (n lo hi : Nat) : Nat := (hi <<< n) ||| lo
private def w0 : Nat := ((ones 764) <<< 2620)
private def w1 : Nat := ((ones 764) <<< 3384)
private def w2 : Nat := ((ones 764) <<< 4148)
private def w3 : Nat := ((ones 764) <<< 4912)
private def w4 : Nat := ((ones 764) <<< 5676)
private def w5 : Nat := ((ones 764) <<< 6440)
private def w6 : Nat := ((ones 764) <<< 7204)
private def w7 : Nat := ((ones 764) <<< 7968)
private def w8 : Nat := ((ones 764) <<< 8732)
private def w9 : Nat := ((addOnes 232 ((addOnes 76 ((addOnes 76 ((addOnes 76 ((addOnes 76 ((addOnes 76 ((addOnes 76 ((ones 76) <<< 688)) <<< 688)) <<< 688)) <<< 688)) <<< 688)) <<< 688)) <<< 3384)) <<< 764)
private def w10 : Nat := ((addOnes 232 ((addOnes 76 ((addOnes 76 ((addOnes 76 ((addOnes 76 ((addOnes 76 ((addOnes 76 ((ones 76) <<< 688)) <<< 688)) <<< 688)) <<< 688)) <<< 688)) <<< 1528)) <<< 2388)) <<< 996)
private def w11 : Nat := ((addOnes 232 ((addOnes 76 ((addOnes 76 ((addOnes 76 ((addOnes 76 ((addOnes 76 ((addOnes 76 ((ones 76) <<< 688)) <<< 688)) <<< 688)) <<< 688)) <<< 1528)) <<< 688)) <<< 2232)) <<< 1228)
private def w12 : Nat := ((addOnes 232 ((addOnes 76 ((addOnes 76 ((addOnes 76 ((addOnes 76 ((addOnes 76 ((addOnes 76 ((ones 76) <<< 688)) <<< 688)) <<< 688)) <<< 1528)) <<< 688)) <<< 688)) <<< 2076)) <<< 1460)
private def w13 : Nat := ((addOnes 232 ((addOnes 76 ((addOnes 76 ((addOnes 76 ((addOnes 76 ((addOnes 76 ((addOnes 76 ((ones 76) <<< 688)) <<< 688)) <<< 1528)) <<< 688)) <<< 688)) <<< 688)) <<< 1920)) <<< 1692)
private def w14 : Nat := ((addOnes 232 ((addOnes 76 ((addOnes 76 ((addOnes 76 ((addOnes 76 ((addOnes 76 ((addOnes 76 ((ones 76) <<< 688)) <<< 1528)) <<< 688)) <<< 688)) <<< 688)) <<< 688)) <<< 1764)) <<< 1924)
private def w15 : Nat := ((addOnes 232 ((addOnes 76 ((addOnes 76 ((addOnes 76 ((addOnes 76 ((addOnes 76 ((addOnes 76 ((ones 76) <<< 1528)) <<< 688)) <<< 688)) <<< 688)) <<< 688)) <<< 688)) <<< 1608)) <<< 2156)
private def w16 : Nat := ((addOnes 232 ((addOnes 76 ((addOnes 76 ((addOnes 76 ((addOnes 76 ((addOnes 76 ((addOnes 76 ((ones 76) <<< 688)) <<< 688)) <<< 688)) <<< 688)) <<< 688)) <<< 688)) <<< 1452)) <<< 2388)
private def w17 : Nat := ((join 76 0xfffffffffffffffffff ((join 28 0x3ffffff ((join 28 0x3ffffff ((join 28 0x3ffffff ((join 28 0x3ffffff ((join 28 0x3ffffff ((join 28 0x3ffffff ((join 76 0xfffffffffffffffffff ((join 28 0x3ffffff ((join 316 0xffc0000000000000000ffc0000000000000000ffc0000000000000000ffc0000000000000000ffc ((join 28 0x3ffffff ((join 316 0xffc0000000000000000ffc0000000000000000ffc0000000000000000ffc0000000000000000ffc ((join 28 0x3ffffff ((join 316 0xffc0000000000000000ffc0000000000000000ffc0000000000000000ffc0000000000000000ffc ((join 28 0x3ffffff ((join 316 0xffc0000000000000000ffc0000000000000000ffc0000000000000000ffc0000000000000000ffc ((join 28 0x3ffffff ((join 316 0xffc0000000000000000ffc0000000000000000ffc0000000000000000ffc0000000000000000ffc ((join 28 0x3ffffff (0xffc0000000000000000ffc0000000000000000ffc0000000000000000ffc0000000000000000ffc <<< 304)) <<< 116)) <<< 304)) <<< 116)) <<< 304)) <<< 116)) <<< 304)) <<< 116)) <<< 304)) <<< 116)) <<< 304)) <<< 2060)) <<< 360)) <<< 204)) <<< 204)) <<< 204)) <<< 204)) <<< 204)) <<< 996)) <<< 232)
private def w18 : Nat := ((join 76 0xfffffffffffffffffff ((join 28 0x3ffffff ((join 28 0xffffffc ((join 28 0xffffffc ((join 28 0xffffffc ((join 28 0xffffffc ((join 28 0xffffffc ((join 76 0xfffffffffffffffffff ((join 28 0x3ffffff ((join 316 0xffc0000000000000000ffc0000000000000000ffc0000000000000000ffc0000000000000000ffc ((join 28 0xffffffc ((join 12 0xffc ((join 240 0x3ff00000000000000003ff00000000000000003ff00000000000000003ff ((join 28 0xffffffc ((join 12 0xffc ((join 240 0x3ff00000000000000003ff00000000000000003ff00000000000000003ff ((join 28 0xffffffc ((join 12 0xffc ((join 240 0x3ff00000000000000003ff00000000000000003ff00000000000000003ff ((join 28 0xffffffc ((join 12 0xffc ((join 240 0x3ff00000000000000003ff00000000000000003ff00000000000000003ff ((join 28 0xffffffc ((join 12 0xffc (0x3ff00000000000000003ff00000000000000003ff00000000000000003ff <<< 152)) <<< 204)) <<< 128)) <<< 152)) <<< 204)) <<< 128)) <<< 152)) <<< 204)) <<< 128)) <<< 152)) <<< 204)) <<< 128)) <<< 152)) <<< 204)) <<< 904)) <<< 304)) <<< 1220)) <<< 412)) <<< 204)) <<< 204)) <<< 204)) <<< 204)) <<< 460)) <<< 688)) <<< 308)
private def w19 : Nat := ((join 76 0xfffffffffffffffffff ((join 28 0xffffffc ((join 28 0xffffffc ((join 28 0x3ffffff ((join 28 0x3ffffff ((join 28 0x3ffffff ((join 28 0x3ffffff ((join 76 0xfffffffffffffffffff ((join 28 0xffffffc ((join 12 0xffc ((join 240 0x3ff00000000000000003ff00000000000000003ff00000000000000003ff ((join 28 0xffffffc ((join 12 0xffc ((join 240 0x3ff00000000000000003ff00000000000000003ff00000000000000003ff ((join 28 0x3ffffff ((join 88 0x3ff00000000000000003ff ((join 164 0xffc0000000000000000ffc0000000000000000ffc ((join 28 0x3ffffff ((join 88 0x3ff00000000000000003ff ((join 164 0xffc0000000000000000ffc0000000000000000ffc ((join 28 0x3ffffff ((join 88 0x3ff00000000000000003ff ((join 164 0xffc0000000000000000ffc0000000000000000ffc ((join 28 0x3ffffff ((join 88 0x3ff00000000000000003ff (0xffc0000000000000000ffc0000000000000000ffc <<< 148)) <<< 188)) <<< 148)) <<< 148)) <<< 188)) <<< 148)) <<< 148)) <<< 188)) <<< 148)) <<< 148)) <<< 188)) <<< 920)) <<< 152)) <<< 204)) <<< 128)) <<< 152)) <<< 204)) <<< 1168)) <<< 460)) <<< 204)) <<< 204)) <<< 204)) <<< 464)) <<< 204)) <<< 636)) <<< 384)
private def w20 : Nat := ((join 76 0xfffffffffffffffffff ((join 28 0x3ffffff ((join 28 0x3ffffff ((join 28 0x3ffffff ((join 28 0xffffffc ((join 28 0xffffffc ((join 28 0xffffffc ((join 76 0xfffffffffffffffffff ((join 28 0x3ffffff ((join 88 0x3ff00000000000000003ff ((join 164 0xffc0000000000000000ffc0000000000000000ffc ((join 28 0x3ffffff ((join 88 0x3ff00000000000000003ff ((join 164 0xffc0000000000000000ffc0000000000000000ffc ((join 28 0x3ffffff ((join 88 0x3ff00000000000000003ff ((join 164 0xffc0000000000000000ffc0000000000000000ffc ((join 28 0xffffffc ((join 164 0xffc0000000000000000ffc0000000000000000ffc ((join 88 0x3ff00000000000000003ff ((join 28 0xffffffc ((join 164 0xffc0000000000000000ffc0000000000000000ffc ((join 88 0x3ff00000000000000003ff ((join 28 0xffffffc ((join 164 0xffc0000000000000000ffc0000000000000000ffc (0x3ff00000000000000003ff <<< 152)) <<< 172)) <<< 160)) <<< 152)) <<< 172)) <<< 160)) <<< 152)) <<< 172)) <<< 936)) <<< 148)) <<< 188)) <<< 148)) <<< 148)) <<< 188)) <<< 148)) <<< 148)) <<< 188)) <<< 1120)) <<< 512)) <<< 204)) <<< 204)) <<< 460)) <<< 204)) <<< 204)) <<< 588)) <<< 460)
private def w21 : Nat := ((join 76 0xfffffffffffffffffff ((join 28 0xffffffc ((join 28 0xffffffc ((join 28 0xffffffc ((join 28 0xffffffc ((join 28 0x3ffffff ((join 28 0x3ffffff ((join 76 0xfffffffffffffffffff ((join 28 0xffffffc ((join 164 0xffc0000000000000000ffc0000000000000000ffc ((join 88 0x3ff00000000000000003ff ((join 28 0xffffffc ((join 164 0xffc0000000000000000ffc0000000000000000ffc ((join 88 0x3ff00000000000000003ff ((join 28 0xffffffc ((join 164 0xffc0000000000000000ffc0000000000000000ffc ((join 88 0x3ff00000000000000003ff ((join 28 0xffffffc ((join 164 0xffc0000000000000000ffc0000000000000000ffc ((join 88 0x3ff00000000000000003ff ((join 28 0x3ffffff ((join 240 0x3ff00000000000000003ff00000000000000003ff00000000000000003ff ((join 12 0xffc ((join 28 0x3ffffff ((join 240 0x3ff00000000000000003ff00000000000000003ff00000000000000003ff (0xffc <<< 148)) <<< 156)) <<< 180)) <<< 148)) <<< 156)) <<< 952)) <<< 152)) <<< 172)) <<< 160)) <<< 152)) <<< 172)) <<< 160)) <<< 152)) <<< 172)) <<< 160)) <<< 152)) <<< 172)) <<< 1068)) <<< 560)) <<< 204)) <<< 464)) <<< 204)) <<< 204)) <<< 204)) <<< 536)) <<< 536)
private def w22 : Nat := ((join 76 0xfffffffffffffffffff ((join 28 0x3ffffff ((join 28 0x3ffffff ((join 28 0x3ffffff ((join 28 0x3ffffff ((join 28 0x3ffffff ((join 28 0xffffffc ((join 76 0xfffffffffffffffffff ((join 28 0x3ffffff ((join 240 0x3ff00000000000000003ff00000000000000003ff00000000000000003ff ((join 12 0xffc ((join 28 0x3ffffff ((join 240 0x3ff00000000000000003ff00000000000000003ff00000000000000003ff ((join 12 0xffc ((join 28 0x3ffffff ((join 240 0x3ff00000000000000003ff00000000000000003ff00000000000000003ff ((join 12 0xffc ((join 28 0x3ffffff ((join 240 0x3ff00000000000000003ff00000000000000003ff00000000000000003ff ((join 12 0xffc ((join 28 0x3ffffff ((join 240 0x3ff00000000000000003ff00000000000000003ff00000000000000003ff ((join 12 0xffc ((join 28 0xffffffc (0xffc0000000000000000ffc0000000000000000ffc0000000000000000ffc0000000000000000ffc <<< 140)) <<< 968)) <<< 148)) <<< 156)) <<< 180)) <<< 148)) <<< 156)) <<< 180)) <<< 148)) <<< 156)) <<< 180)) <<< 148)) <<< 156)) <<< 180)) <<< 148)) <<< 156)) <<< 1020)) <<< 612)) <<< 460)) <<< 204)) <<< 204)) <<< 204)) <<< 204)) <<< 488)) <<< 612)
private def w23 : Nat := ((join 76 0xfffffffffffffffffff ((join 28 0xffffffc ((join 28 0xffffffc ((join 28 0xffffffc ((join 28 0xffffffc ((join 28 0xffffffc ((join 28 0xffffffc ((join 76 0xfffffffffffffffffff ((join 28 0xffffffc ((join 316 0xffc0000000000000000ffc0000000000000000ffc0000000000000000ffc0000000000000000ffc ((join 28 0xffffffc ((join 316 0xffc0000000000000000ffc0000000000000000ffc0000000000000000ffc0000000000000000ffc ((join 28 0xffffffc ((join 316 0xffc0000000000000000ffc0000000000000000ffc0000000000000000ffc0000000000000000ffc ((join 28 0xffffffc ((join 316 0xffc0000000000000000ffc0000000000000000ffc0000000000000000ffc0000000000000000ffc ((join 28 0xffffffc ((join 316 0xffc0000000000000000ffc0000000000000000ffc0000000000000000ffc0000000000000000ffc ((join 28 0xffffffc (0xffc0000000000000000ffc0000000000000000ffc0000000000000000ffc0000000000000000ffc <<< 140)) <<< 280)) <<< 140)) <<< 280)) <<< 140)) <<< 280)) <<< 140)) <<< 280)) <<< 140)) <<< 280)) <<< 140)) <<< 968)) <<< 920)) <<< 204)) <<< 204)) <<< 204)) <<< 204)) <<< 204)) <<< 436)) <<< 688)
private def w24 : Nat := (join 104 0x3ffffff0000000000000000000 ((join 316 0xffc0000000000000000ffc0000000000000000ffc0000000000000000ffc0000000000000000ffc ((join 28 0x3ffffff ((join 12 0xffc ((join 132 0xffc000000000f000003c00000f000003c ((join 132 0xffc000000000f000003c00000f000003c ((join 132 0xffc000000000f000003c00000f000003c ((join 132 0xffc000000000f000003c00000f000003c ((join 84 0xf000003c00000f000003c ((join 28 0x3ffffff ((join 316 0xffc0000000000000000ffc0000000000000000ffc0000000000000000ffc0000000000000000ffc ((join 28 0x3ffffff ((join 316 0xffc0000000000000000ffc0000000000000000ffc0000000000000000ffc0000000000000000ffc ((join 12 0xffc ((join 132 0xffc000000000f000003c00000f000003c ((join 332 0xffc0000000c0300c000000003c000c0300c000000003c000c0300c000000003c000c0300c000000003c ((join 132 0xffc000000000f000003c00000f000003c ((join 332 0xffc0000000c0300c000000003c000c0300c000000003c000c0300c000000003c000c0300c000000003c ((join 132 0xffc000000000f000003c00000f000003c ((join 332 0xffc0000000c0300c000000003c000c0300c000000003c000c0300c000000003c000c0300c000000003c ((join 132 0xffc000000000f000003c00000f000003c ((join 332 0xffc0000000c0300c000000003c000c0300c000000003c000c0300c000000003c000c0300c000000003c ((join 132 0xffc000000000f000003c00000f000003c (0xc0300c000000003c000c0300c000000003c000c0300c000000003c000c0300c000000003c <<< 200)) <<< 100)) <<< 200)) <<< 100)) <<< 200)) <<< 100)) <<< 200)) <<< 100)) <<< 200)) <<< 100)) <<< 1592)) <<< 304)) <<< 116)) <<< 304)) <<< 88)) <<< 100)) <<< 100)) <<< 100)) <<< 100)) <<< 100)) <<< 616)) <<< 116)) <<< 304))
private def w25 : Nat := ((join 28 0xffffffc ((join 12 0xffc ((join 240 0x3ff00000000000000003ff00000000000000003ff00000000000000003ff ((join 28 0xffffffc ((join 12 0xffc ((join 84 0xf000003c00000f000003c ((join 884 0xf000003c00000f0000000000000f00000000000000003ff00000000000f000003c00000f0000000000000f00000000000000003ff00000000000f000003c00000f0000000000000f00000000000000003ff00000000000f000003c00000f0000000000000f00000000000000003ff ((join 28 0xffffffc ((join 12 0xffc ((join 240 0x3ff00000000000000003ff00000000000000003ff00000000000000003ff ((join 28 0xffffffc ((join 12 0xffc ((join 240 0x3ff00000000000000003ff00000000000000003ff00000000000000003ff ((join 12 0xffc ((join 132 0xffc000000000f000003c00000f000003c ((join 292 0xc0300c000000003c000c0300c000000003c000c0300c000000003c000c0300c000000003c ((join 244 0x3ff00000000000f000003c00000f0000000000000f00000000000000003ff ((join 64 0xc0300c000000003c ((join 496 0x3ff00000000000f000003c00000f0000000000000f00000000000000003ff000000000300c00003000003c000300c00003000003c000300c00003000003c ((join 64 0xc0300c000000003c ((join 496 0x3ff00000000000f000003c00000f0000000000000f00000000000000003ff000000000300c00003000003c000300c00003000003c000300c00003000003c ((join 64 0xc0300c000000003c ((join 496 0x3ff00000000000f000003c00000f0000000000000f00000000000000003ff000000000300c00003000003c000300c00003000003c000300c00003000003c ((join 64 0xc0300c000000003c (0x300c00003000003c000300c00003000003c000300c00003000003c <<< 92)) <<< 112)) <<< 92)) <<< 112)) <<< 92)) <<< 112)) <<< 92)) <<< 112)) <<< 804)) <<< 200)) <<< 100)) <<< 816)) <<< 152)) <<< 204)) <<< 128)) <<< 152)) <<< 204)) <<< 108)) <<< 280)) <<< 100)) <<< 360)) <<< 128)) <<< 152)) <<< 204)) <<< 100)
private def w26 : Nat := ((join 28 0x3ffffff ((join 88 0x3ff00000000000000003ff ((join 164 0xffc0000000000000000ffc0000000000000000ffc ((join 28 0x3ffffff ((join 420 0xf000003c00000f0000000000000f00000000000000003ff00000000000f000003c00000f0000000000000f00000000000000003ff ((join 648 0xf000003c0000000000003c00000f000000000000000ffc000000000000f000003c0000000000003c00000f000000000000000ffc000000000000f000003c0000000000003c00000f000000000000000ffc ((join 28 0x3ffffff ((join 88 0x3ff00000000000000003ff ((join 164 0xffc0000000000000000ffc0000000000000000ffc ((join 28 0x3ffffff ((join 88 0x3ff00000000000000003ff ((join 164 0xffc0000000000000000ffc0000000000000000ffc ((join 244 0x3ff00000000000f000003c00000f0000000000000f00000000000000003ff ((join 64 0xc0300c000000003c ((join 496 0x3ff00000000000f000003c00000f0000000000000f00000000000000003ff000000000300c00003000003c000300c00003000003c000300c00003000003c ((join 64 0xc0300c000000003c ((join 216 0x300c00003000003c000300c00003000003c000300c00003000003c ((join 244 0xffc000000000000f000003c0000000000003c00000f000000000000000ffc ((join 140 0x300c00003000003c000300c00003000003c ((join 424 0xffc000000000000f000003c0000000000003c00000f000000000000000ffc00000000000c0000300c00003c0000c0000300c00003c ((join 140 0x300c00003000003c000300c00003000003c ((join 424 0xffc000000000000f000003c0000000000003c00000f000000000000000ffc00000000000c0000300c00003c0000c0000300c00003c ((join 140 0x300c00003000003c000300c00003000003c (0xc0000300c00003c0000c0000300c00003c <<< 92)) <<< 108)) <<< 92)) <<< 108)) <<< 92)) <<< 108)) <<< 808)) <<< 92)) <<< 112)) <<< 92)) <<< 112)) <<< 820)) <<< 148)) <<< 188)) <<< 148)) <<< 148)) <<< 188)) <<< 132)) <<< 284)) <<< 344)) <<< 148)) <<< 148)) <<< 188)) <<< 128)
private def w27 : Nat := ((join 28 0xffffffc ((join 164 0xffc0000000000000000ffc0000000000000000ffc ((join 88 0x3ff00000000000000003ff ((join 28 0xffffffc ((join 648 0xf000003c0000000000003c00000f000000000000000ffc000000000000f000003c0000000000003c00000f000000000000000ffc000000000000f000003c0000000000003c00000f000000000000000ffc ((join 408 0xf0000000000000f000003c00000f00000000000003ff00000000000000f0000000000000f000003c00000f00000000000003ff ((join 28 0xffffffc ((join 164 0xffc0000000000000000ffc0000000000000000ffc ((join 88 0x3ff00000000000000003ff ((join 28 0xffffffc ((join 164 0xffc0000000000000000ffc0000000000000000ffc ((join 88 0x3ff00000000000000003ff ((join 244 0xffc000000000000f000003c0000000000003c00000f000000000000000ffc ((join 140 0x300c00003000003c000300c00003000003c ((join 424 0xffc000000000000f000003c0000000000003c00000f000000000000000ffc00000000000c0000300c00003c0000c0000300c00003c ((join 140 0x300c00003000003c000300c00003000003c ((join 424 0xffc000000000000f000003c0000000000003c00000f000000000000000ffc00000000000c0000300c00003c0000c0000300c00003c ((join 140 0x300c00003000003c000300c00003000003c ((join 136 0xc0000300c00003c0000c0000300c00003c ((join 244 0x3ff00000000000000f0000000000000f000003c00000f00000000000003ff ((join 212 0xc0000300c00003c0000c0000300c00003c0000c0000300c00003c ((join 356 0x3ff00000000000000f0000000000000f000003c00000f00000000000003ff0000000000000000300c0300003c ((join 212 0xc0000300c00003c0000c0000300c00003c0000c0000300c00003c (0x300c0300003c <<< 96)) <<< 100)) <<< 96)) <<< 100)) <<< 820)) <<< 92)) <<< 108)) <<< 92)) <<< 108)) <<< 92)) <<< 108)) <<< 816)) <<< 152)) <<< 172)) <<< 160)) <<< 152)) <<< 172)) <<< 152)) <<< 292)) <<< 328)) <<< 160)) <<< 152)) <<< 172)) <<< 152)
private def w28 : Nat := ((join 28 0x3ffffff ((join 240 0x3ff00000000000000003ff00000000000000003ff00000000000000003ff ((join 12 0xffc ((join 28 0x3ffffff ((join 872 0xf0000000000000f000003c00000f00000000000003ff00000000000000f0000000000000f000003c00000f00000000000003ff00000000000000f0000000000000f000003c00000f00000000000003ff00000000000000f0000000000000f000003c00000f00000000000003ff ((join 144 0x3c00000f000003c00000f000000000000ffc ((join 28 0x3ffffff ((join 240 0x3ff00000000000000003ff00000000000000003ff00000000000000003ff ((join 12 0xffc ((join 28 0x3ffffff ((join 240 0x3ff00000000000000003ff00000000000000003ff00000000000000003ff ((join 12 0xffc ((join 244 0x3ff00000000000000f0000000000000f000003c00000f00000000000003ff ((join 212 0xc0000300c00003c0000c0000300c00003c0000c0000300c00003c ((join 356 0x3ff00000000000000f0000000000000f000003c00000f00000000000003ff0000000000000000300c0300003c ((join 212 0xc0000300c00003c0000c0000300c00003c0000c0000300c00003c ((join 356 0x3ff00000000000000f0000000000000f000003c00000f00000000000003ff0000000000000000300c0300003c ((join 212 0xc0000300c00003c0000c0000300c00003c0000c0000300c00003c ((join 356 0x3ff00000000000000f0000000000000f000003c00000f00000000000003ff0000000000000000300c0300003c ((join 212 0xc0000300c00003c0000c0000300c00003c0000c0000300c00003c ((join 48 0x300c0300003c ((join 144 0x3c00000f000003c00000f000000000000ffc ((join 12 0xffc (0x300c0300003c0000000300c0300003c0000000300c0300003c0000000300c0300003c <<< 96)) <<< 88)) <<< 836)) <<< 96)) <<< 100)) <<< 96)) <<< 100)) <<< 96)) <<< 100)) <<< 96)) <<< 100)) <<< 820)) <<< 148)) <<< 156)) <<< 180)) <<< 148)) <<< 156)) <<< 204)) <<< 296)) <<< 312)) <<< 180)) <<< 148)) <<< 156)) <<< 180)
private def w29 : Nat := ((join 28 0xffffffc ((join 316 0xffc0000000000000000ffc0000000000000000ffc0000000000000000ffc0000000000000000ffc ((join 28 0xffffffc ((join 1072 0x3c00000f000003c00000f000000000000ffc00000000000000000000003c00000f000003c00000f000000000000ffc00000000000000000000003c00000f000003c00000f000000000000ffc00000000000000000000003c00000f000003c00000f000000000000ffc00000000000000000000003c00000f000003c00000f000000000000ffc ((join 28 0xffffffc ((join 316 0xffc0000000000000000ffc0000000000000000ffc0000000000000000ffc0000000000000000ffc ((join 28 0xffffffc ((join 316 0xffc0000000000000000ffc0000000000000000ffc0000000000000000ffc0000000000000000ffc ((join 244 0xffc00000000000000000000003c00000f000003c00000f000000000000ffc ((join 276 0x300c0300003c0000000300c0300003c0000000300c0300003c0000000300c0300003c ((join 244 0xffc00000000000000000000003c00000f000003c00000f000000000000ffc ((join 276 0x300c0300003c0000000300c0300003c0000000300c0300003c0000000300c0300003c ((join 244 0xffc00000000000000000000003c00000f000003c00000f000000000000ffc ((join 276 0x300c0300003c0000000300c0300003c0000000300c0300003c0000000300c0300003c ((join 244 0xffc00000000000000000000003c00000f000003c00000f000000000000ffc ((join 276 0x300c0300003c0000000300c0300003c0000000300c0300003c0000000300c0300003c ((join 244 0xffc00000000000000000000003c00000f000003c00000f000000000000ffc (0x300c0300003c0000000300c0300003c0000000300c0300003c0000000300c0300003c <<< 96)) <<< 148)) <<< 96)) <<< 148)) <<< 96)) <<< 148)) <<< 96)) <<< 148)) <<< 96)) <<< 904)) <<< 140)) <<< 280)) <<< 140)) <<< 460)) <<< 296)) <<< 280)) <<< 140)) <<< 204)
private def w30 : Nat := (join 36 0xffc000000 ((join 132 0xffc000000000f000003c00000f000003c ((join 332 0xffc0000000c0300c000000003c000c0300c000000003c000c0300c000000003c000c0300c000000003c ((join 132 0xffc000000000f000003c00000f000003c ((join 84 0xf000003c00000f000003c ((join 956 0xffc00000044000c110003044000c00000000000000003c000c0300c000000003c0044000c110003044000c00000000000000003c000c0300c000000003c0044000c110003044000c00000000000000003c000c0300c000000003c0044000c110003044000c00000000000000003c000c0300c000000003c ((join 132 0xffc000000000f000003c00000f000003c ((join 332 0xffc0000000c0300c000000003c000c0300c000000003c000c0300c000000003c000c0300c000000003c ((join 132 0xffc000000000f000003c00000f000003c ((join 332 0xffc0000000c0300c000000003c000c0300c000000003c000c0300c000000003c000c0300c000000003c ((join 132 0xffc000000000f000003c00000f000003c ((join 292 0xc0300c000000003c000c0300c000000003c000c0300c000000003c000c0300c000000003c ((join 372 0xc0300c000000003c000c0300c000000003c0044000c110003044000c00000000000000003c000c0300c000000003c ((join 604 0xc0300c000000003c000c0300c000000003c0044000c110003044000c00000000000000003c000c0300c000000003c0081204000000c110003081204000000c110003081204000000c110003 ((join 604 0xc0300c000000003c000c0300c000000003c0044000c110003044000c00000000000000003c000c0300c000000003c0081204000000c110003081204000000c110003081204000000c110003 ((join 604 0xc0300c000000003c000c0300c000000003c0044000c110003044000c00000000000000003c000c0300c000000003c0081204000000c110003081204000000c110003081204000000c110003 (0x81204000000c110003081204000000c110003081204000000c110003 <<< 160)) <<< 160)) <<< 160)) <<< 160)) <<< 1540)) <<< 200)) <<< 100)) <<< 200)) <<< 100)) <<< 200)) <<< 100)) <<< 484)) <<< 100)) <<< 100)) <<< 200)) <<< 100))
private def w31 : Nat := (join 280 0x3ff00000000000f000003c00000f0000000000000f00000000000000003ff000000000 ((join 828 0xf000003c00000f0000000000000f00000000000000003ff00000000000f000003c00000f0000000000000f00000000000000003ff000000000300c00003000003c000300c00003000003c000300c00003000003c00000000000000000000000c0300c000000003c ((join 224 0x44000c110003044000c00000000000000003c000c0300c000000003c ((join 964 0x3ff00000000000f000003c00000f0000000000000f00000000000000003ff00000000080403020100c00000001100030000000003c000300c00003000003c00080403020100c00000001100030000000003c000300c00003000003c00080403020100c00000001100030000000003c000300c00003000003c ((join 652 0x3ff00000000000f000003c00000f0000000000000f00000000000000003ff000000000300c00003000003c000300c00003000003c000300c00003000003c00000000000000000000000c0300c000000003c ((join 652 0x3ff00000000000f000003c00000f0000000000000f00000000000000003ff000000000300c00003000003c000300c00003000003c000300c00003000003c00000000000000000000000c0300c000000003c ((join 372 0x300c00003000003c000300c00003000003c000300c00003000003c00000000000000000000000c0300c000000003c ((join 372 0xc0300c000000003c000c0300c000000003c0044000c110003044000c00000000000000003c000c0300c000000003c ((join 224 0x81204000000c110003081204000000c110003081204000000c110003 (0x22000810003020100c022000810003020100c0000000000000000000081204000000c11000300000000000000000000300c00003000003c000300c00003000003c00080403020100c00000001100030000000003c000300c00003000003c00022000810003020100c022000810003020100c0000000000000000000081204000000c11000300000000000000000000300c00003000003c000300c00003000003c00080403020100c00000001100030000000003c000300c00003000003c00022000810003020100c022000810003020100c0000000000000000000081204000000c11000300000000000000000000300c00003000003c000300c00003000003c00080403020100c00000001100030000000003c000300c00003000003c <<< 776)) <<< 160)) <<< 772)) <<< 112)) <<< 112)) <<< 112)) <<< 244)) <<< 248)) <<< 112))
private def w32 : Nat := (join 288 0xffc000000000000f000003c0000000000003c00000f000000000000000ffc00000000000 ((join 828 0xf000003c0000000000003c00000f000000000000000ffc000000000000f000003c0000000000003c00000f000000000000000ffc00000000000c0000300c00003c0000c0000300c00003c00000000000000000000000300c00003000003c000300c00003000003c ((join 452 0x80403020100c00000001100030000000003c000300c00003000003c00080403020100c00000001100030000000003c000300c00003000003c ((join 736 0xffc000000000000f000003c0000000000003c00000f000000000000000ffc000000000000880c0000000080403020100c000000003c0000c0000300c00003c00000880c0000000080403020100c000000003c0000c0000300c00003c ((join 656 0xffc000000000000f000003c0000000000003c00000f000000000000000ffc00000000000c0000300c00003c0000c0000300c00003c00000000000000000000000300c00003000003c000300c00003000003c ((join 656 0xffc000000000000f000003c0000000000003c00000f000000000000000ffc00000000000c0000300c00003c0000c0000300c00003c00000000000000000000000300c00003000003c000300c00003000003c ((join 368 0xc0000300c00003c0000c0000300c00003c00000000000000000000000300c00003000003c000300c00003000003c ((join 1516 0x22000810003020100c022000810003020100c0000000000000000000081204000000c11000300000000000000000000300c00003000003c000300c00003000003c00080403020100c00000001100030000000003c000300c00003000003c00022000810003020100c022000810003020100c0000000000000000000081204000000c11000300000000000000000000300c00003000003c000300c00003000003c00080403020100c00000001100030000000003c000300c00003000003c (0x8822000c00220300000000000000000000022000810003020100c022000810003020100c00000000000000000000c0000300c00003c0000c0000300c00003c00000880c0000000080403020100c000000003c0000c0000300c00003c00000008822000c00220300000000000000000000022000810003020100c022000810003020100c00000000000000000000c0000300c00003c0000c0000300c00003c00000880c0000000080403020100c000000003c0000c0000300c00003c <<< 780)) <<< 776)) <<< 108)) <<< 108)) <<< 108)) <<< 248)) <<< 248)) <<< 108))
private def w33 : Nat := (join 300 0x3ff00000000000000f0000000000000f000003c00000f00000000000003ff00000000000000 ((join 212 0xc0000300c00003c0000c0000300c00003c0000c0000300c00003c ((join 520 0xf0000000000000f000003c00000f00000000000003ff00000000000000f0000000000000f000003c00000f00000000000003ff0000000000000000300c0300003c ((join 676 0x880c0000000080403020100c000000003c0000c0000300c00003c00000880c0000000080403020100c000000003c0000c0000300c00003c00000880c0000000080403020100c000000003c0000c0000300c00003c ((join 512 0x3ff00000000000000f0000000000000f000003c00000f00000000000003ff0000000000000000000002203000880c002203000000003c0000000300c0300003c ((join 212 0xc0000300c00003c0000c0000300c00003c0000c0000300c00003c ((join 356 0x3ff00000000000000f0000000000000f000003c00000f00000000000003ff0000000000000000300c0300003c ((join 212 0xc0000300c00003c0000c0000300c00003c0000c0000300c00003c ((join 356 0x3ff00000000000000f0000000000000f000003c00000f00000000000003ff0000000000000000300c0300003c ((join 212 0xc0000300c00003c0000c0000300c00003c0000c0000300c00003c ((join 48 0x300c0300003c ((join 2264 0x8822000c00220300000000000000000000022000810003020100c022000810003020100c00000000000000000000c0000300c00003c0000c0000300c00003c00000880c0000000080403020100c000000003c0000c0000300c00003c00000008822000c00220300000000000000000000022000810003020100c022000810003020100c00000000000000000000c0000300c00003c0000c0000300c00003c00000880c0000000080403020100c000000003c0000c0000300c00003c00000008822000c00220300000000000000000000022000810003020100c022000810003020100c00000000000000000000c0000300c00003c0000c0000300c00003c00000880c0000000080403020100c000000003c0000c0000300c00003c (0x8822000c002203000008822000c002203000008822000c00220300000000000000000000000300c0300003c0000000300c0300003c0000000000002203000880c002203000000003c0000000300c0300003c <<< 796)) <<< 788)) <<< 96)) <<< 100)) <<< 96)) <<< 100)) <<< 96)) <<< 100)) <<< 256)) <<< 248)) <<< 96)) <<< 100))
private def w34 : Nat := ((join 144 0x3c00000f000003c00000f000000000000ffc ((join 12 0xffc ((join 276 0x300c0300003c0000000300c0300003c0000000300c0300003c0000000300c0300003c ((join 144 0x3c00000f000003c00000f000000000000ffc ((join 144 0x3c00000f000003c00000f000000000000ffc ((join 880 0x2203000880c002203000000003c0000000300c0300003c0000000000002203000880c002203000000003c0000000300c0300003c0000000000002203000880c002203000000003c0000000300c0300003c0000000000002203000880c002203000000003c0000000300c0300003c ((join 144 0x3c00000f000003c00000f000000000000ffc ((join 12 0xffc ((join 276 0x300c0300003c0000000300c0300003c0000000300c0300003c0000000300c0300003c ((join 144 0x3c00000f000003c00000f000000000000ffc ((join 12 0xffc ((join 276 0x300c0300003c0000000300c0300003c0000000300c0300003c0000000300c0300003c ((join 144 0x3c00000f000003c00000f000000000000ffc ((join 12 0xffc ((join 276 0x300c0300003c0000000300c0300003c0000000300c0300003c0000000300c0300003c ((join 356 0x300c0300003c0000000300c0300003c0000000000002203000880c002203000000003c0000000300c0300003c ((join 208 0x8822000c002203000008822000c002203000008822000c002203 ((join 356 0x300c0300003c0000000300c0300003c0000000000002203000880c002203000000003c0000000300c0300003c ((join 208 0x8822000c002203000008822000c002203000008822000c002203 ((join 356 0x300c0300003c0000000300c0300003c0000000000002203000880c002203000000003c0000000300c0300003c ((join 208 0x8822000c002203000008822000c002203000008822000c002203 ((join 356 0x300c0300003c0000000300c0300003c0000000000002203000880c002203000000003c0000000300c0300003c (0x8822000c002203000008822000c002203000008822000c002203 <<< 92)) <<< 108)) <<< 92)) <<< 108)) <<< 92)) <<< 108)) <<< 92)) <<< 868)) <<< 96)) <<< 88)) <<< 148)) <<< 96)) <<< 88)) <<< 148)) <<< 96)) <<< 88)) <<< 324)) <<< 276)) <<< 88)) <<< 148)) <<< 96)) <<< 88)) <<< 64)
private def w35 : Nat := (join 380 0xc0300c000000003c000c0300c000000003c0044000c110003044000c00000000000000003c000c0300c000000003c00 ((join 920 0x44000c110003044000c00000000000000003c000c0300c000000003c0044000c110003044000c00000000000000003c000c0300c000000003c0044000c110003044000c00000000000000003c000c0300c000000003c0081204000000c110003081204000000c110003081204000000c110003 ((join 1072 0xc0300c000000003c000c0300c000000003c0044000c110003044000c00000000000000003c000c0300c000000003c002004810801204000000000000044000c110003081204000000c11000302004810801204000000000000044000c110003081204000000c11000302004810801204000000000000044000c110003081204000000c110003 ((join 604 0xc0300c000000003c000c0300c000000003c0044000c110003044000c00000000000000003c000c0300c000000003c0081204000000c110003081204000000c110003081204000000c110003 ((join 604 0xc0300c000000003c000c0300c000000003c0044000c110003044000c00000000000000003c000c0300c000000003c0081204000000c110003081204000000c110003081204000000c110003 ((join 604 0xc0300c000000003c000c0300c000000003c0044000c110003044000c00000000000000003c000c0300c000000003c0081204000000c110003081204000000c110003081204000000c110003 ((join 224 0x81204000000c110003081204000000c110003081204000000c110003 ((join 456 0x81204000000c110003081204000000c110003081204000000c11000302004810801204000000000000044000c110003081204000000c110003 ((join 612 0x81204000000c110003081204000000c110003081204000000c11000302004810801204000000000000044000c110003081204000000c110003008800002048108012040880000204810801204 ((join 612 0x81204000000c110003081204000000c110003081204000000c11000302004810801204000000000000044000c110003081204000000c110003008800002048108012040880000204810801204 (0x8800002048108012040880000204810801204 <<< 152)) <<< 152)) <<< 152)) <<< 1532)) <<< 160)) <<< 160)) <<< 160)) <<< 160)) <<< 468)) <<< 160))
private def w36 : Nat := (join 1460 0x80403020100c00000001100030000000003c000300c00003000003c00080403020100c00000001100030000000003c000300c00003000003c00080403020100c00000001100030000000003c000300c00003000003c00022000810003020100c022000810003020100c0000000000000000000081204000000c11000300000000000000000000300c00003000003c000300c00003000003c00080403020100c00000001100030000000003c000300c00003000003c000 ((join 228 0x2004810801204000000000000044000c110003081204000000c110003 ((join 3516 0x22000810003020100c022000810003020100c0000000000000000000081204000000c11000300000000000000000000300c00003000003c000300c00003000003c00080403020100c00000001100030000000003c000300c00003000003c00022000810003020100c022000810003020100c0000000000000000000081204000000c11000300000000000000000000300c00003000003c000300c00003000003c00080403020100c00000001100030000000003c000300c00003000003c00022000810003020100c022000810003020100c0000000000000000000081204000000c11000300000000000000000000300c00003000003c000300c00003000003c00080403020100c00000001100030000000003c000300c00003000003c00022000810003020100c022000810003020100c0000000000000000000081204000000c11000300000000000000000000300c00003000003c000300c00003000003c00080403020100c00000001100030000000003c000300c00003000003c0000208220000000200481000000080403020100c022000810003020100c00208220000000200481000000080403020100c022000810003020100c ((join 456 0x81204000000c110003081204000000c110003081204000000c11000302004810801204000000000000044000c110003081204000000c110003 ((join 148 0x8800002048108012040880000204810801204 (0x220008822008208800000000000000000000880000204810801204000000000000000000022000810003020100c022000810003020100c022000810003020100c00208220000000200481000000080403020100c022000810003020100c0000220008822008208800000000000000000000880000204810801204000000000000000000022000810003020100c022000810003020100c022000810003020100c00208220000000200481000000080403020100c022000810003020100c <<< 772)) <<< 152)) <<< 768)) <<< 236)) <<< 236))
private def w37 : Nat := (join 1456 0x880c0000000080403020100c000000003c0000c0000300c00003c00000880c0000000080403020100c000000003c0000c0000300c00003c00000880c0000000080403020100c000000003c0000c0000300c00003c00000008822000c00220300000000000000000000022000810003020100c022000810003020100c00000000000000000000c0000300c00003c0000c0000300c00003c00000880c0000000080403020100c000000003c0000c0000300c00003c0000 ((join 456 0x208220000000200481000000080403020100c022000810003020100c00208220000000200481000000080403020100c022000810003020100c ((join 3268 0x8822000c00220300000000000000000000022000810003020100c022000810003020100c00000000000000000000c0000300c00003c0000c0000300c00003c00000880c0000000080403020100c000000003c0000c0000300c00003c00000008822000c00220300000000000000000000022000810003020100c022000810003020100c00000000000000000000c0000300c00003c0000c0000300c00003c00000880c0000000080403020100c000000003c0000c0000300c00003c00000008822000c00220300000000000000000000022000810003020100c022000810003020100c00000000000000000000c0000300c00003c0000c0000300c00003c00000880c0000000080403020100c000000003c0000c0000300c00003c00000008822000c00220300000000000000000000022000810003020100c022000810003020100c00000000000000000000c0000300c00003c0000c0000300c00003c00000880c0000000080403020100c000000003c0000c0000300c00003c0000000000008208802082200000000880c002203000008822000c002203 ((join 1512 0x220008822008208800000000000000000000880000204810801204000000000000000000022000810003020100c022000810003020100c022000810003020100c00208220000000200481000000080403020100c022000810003020100c0000220008822008208800000000000000000000880000204810801204000000000000000000022000810003020100c022000810003020100c022000810003020100c00208220000000200481000000080403020100c022000810003020100c (0x2200088220082088000220008822008208800000000000000000000008822000c002203000008822000c002203000008822000c00220300000000008208802082200000000880c002203000008822000c002203 <<< 784)) <<< 780)) <<< 244)) <<< 240))
private def w38 : Nat := (join 676 0x8822000c002203000008822000c002203000008822000c00220300000000000000000000000300c0300003c0000000300c0300003c0000000000002203000880c002203000000003c0000000300c0300003c00000 ((join 648 0x2203000880c002203000000003c0000000300c0300003c0000000000002203000880c002203000000003c0000000300c0300003c0000000000002203000880c002203000000003c0000000300c0300003c ((join 656 0x8208802082200000000880c002203000008822000c00220300000000008208802082200000000880c002203000008822000c00220300000000008208802082200000000880c002203000008822000c002203 ((join 656 0x8822000c002203000008822000c002203000008822000c00220300000000000000000000000300c0300003c0000000300c0300003c0000000000002203000880c002203000000003c0000000300c0300003c ((join 656 0x8822000c002203000008822000c002203000008822000c00220300000000000000000000000300c0300003c0000000300c0300003c0000000000002203000880c002203000000003c0000000300c0300003c ((join 656 0x8822000c002203000008822000c002203000008822000c00220300000000000000000000000300c0300003c0000000300c0300003c0000000000002203000880c002203000000003c0000000300c0300003c ((join 656 0x8822000c002203000008822000c002203000008822000c00220300000000000000000000000300c0300003c0000000300c0300003c0000000000002203000880c002203000000003c0000000300c0300003c ((join 668 0x2200088220082088000220008822008208800000000000000000000008822000c002203000008822000c002203000008822000c00220300000000008208802082200000000880c002203000008822000c002203 ((join 668 0x2200088220082088000220008822008208800000000000000000000008822000c002203000008822000c002203000008822000c00220300000000008208802082200000000880c002203000008822000c002203 (0x2200088220082088000220008822008208800000000000000000000008822000c002203000008822000c002203000008822000c00220300000000008208802082200000000880c002203000008822000c002203 <<< 96)) <<< 96)) <<< 860)) <<< 108)) <<< 108)) <<< 108)) <<< 284)) <<< 268)) <<< 108))
private def w39 : Nat := (join 460 0x81204000000c110003081204000000c110003081204000000c11000302004810801204000000000000044000c110003081204000000c1100030 ((join 1080 0x2004810801204000000000000044000c110003081204000000c11000302004810801204000000000000044000c110003081204000000c11000302004810801204000000000000044000c110003081204000000c11000302004810801204000000000000044000c110003081204000000c110003008800002048108012040880000204810801204 ((join 924 0x81204000000c110003081204000000c110003081204000000c11000302004810801204000000000000044000c110003081204000000c110003000220880000000000000801204200481080120408800002048108012040022088000000000000080120420048108012040880000204810801204 ((join 612 0x81204000000c110003081204000000c110003081204000000c11000302004810801204000000000000044000c110003081204000000c110003008800002048108012040880000204810801204 ((join 612 0x81204000000c110003081204000000c110003081204000000c11000302004810801204000000000000044000c110003081204000000c110003008800002048108012040880000204810801204 ((join 612 0x81204000000c110003081204000000c110003081204000000c11000302004810801204000000000000044000c110003081204000000c110003008800002048108012040880000204810801204 ((join 612 0x81204000000c110003081204000000c110003081204000000c11000302004810801204000000000000044000c110003081204000000c110003008800002048108012040880000204810801204 ((join 148 0x8800002048108012040880000204810801204 ((join 532 0x8800002048108012040880000204810801204088000020481080120408800002048108012040022088000000000000080120420048108012040880000204810801204 ((join 608 0x88000020481080120408800002048108012040880000204810801204088000020481080120400220880000000000000801204200481080120408800002048108012040000008822088008822 (0x8822088008822 <<< 156)) <<< 156)) <<< 1532)) <<< 152)) <<< 152)) <<< 152)) <<< 152)) <<< 152)) <<< 464)) <<< 152))
private def w40 : Nat := (join 1688 0x208220000000200481000000080403020100c022000810003020100c00208220000000200481000000080403020100c022000810003020100c00208220000000200481000000080403020100c022000810003020100c00208220000000200481000000080403020100c022000810003020100c0000220008822008208800000000000000000000880000204810801204000000000000000000022000810003020100c022000810003020100c022000810003020100c00208220000000200481000000080403020100c022000810003020100c0 ((join 224 0x22088000000000000080120420048108012040880000204810801204 ((join 4040 0x220008822008208800000000000000000000880000204810801204000000000000000000022000810003020100c022000810003020100c022000810003020100c00208220000000200481000000080403020100c022000810003020100c0000220008822008208800000000000000000000880000204810801204000000000000000000022000810003020100c022000810003020100c022000810003020100c00208220000000200481000000080403020100c022000810003020100c0000220008822008208800000000000000000000880000204810801204000000000000000000022000810003020100c022000810003020100c022000810003020100c00208220000000200481000000080403020100c022000810003020100c0000220008822008208800000000000000000000880000204810801204000000000000000000022000810003020100c022000810003020100c022000810003020100c00208220000000200481000000080403020100c022000810003020100c0000220008822008208800000000000000000000880000204810801204000000000000000000022000810003020100c022000810003020100c022000810003020100c00208220000000200481000000080403020100c022000810003020100c00000000008822000000008208802082200820880002200088220082088 ((join 532 0x8800002048108012040880000204810801204088000020481080120408800002048108012040022088000000000000080120420048108012040880000204810801204 ((join 52 0x8822088008822 (0x8822088008822000000000000000000000022000882200820880002200088220082088000220008822008208800022000882200820880000000008822000000008208802082200820880002200088220082088 <<< 788)) <<< 156)) <<< 776)) <<< 240)) <<< 236))
private def w41 : Nat := (join 676 0x2200088220082088000220008822008208800000000000000000000008822000c002203000008822000c002203000008822000c00220300000000008208802082200000000880c002203000008822000c00220300 ((join 888 0x8208802082200000000880c002203000008822000c00220300000000008208802082200000000880c002203000008822000c00220300000000008208802082200000000880c002203000008822000c00220300000000008208802082200000000880c002203000008822000c002203 ((join 428 0x88220000000082088020822008208800022000882200820880000000008822000000008208802082200820880002200088220082088 ((join 668 0x2200088220082088000220008822008208800000000000000000000008822000c002203000008822000c002203000008822000c00220300000000008208802082200000000880c002203000008822000c002203 ((join 668 0x2200088220082088000220008822008208800000000000000000000008822000c002203000008822000c002203000008822000c00220300000000008208802082200000000880c002203000008822000c002203 ((join 668 0x2200088220082088000220008822008208800000000000000000000008822000c002203000008822000c002203000008822000c00220300000000008208802082200000000880c002203000008822000c002203 ((join 668 0x2200088220082088000220008822008208800000000000000000000008822000c002203000008822000c002203000008822000c00220300000000008208802082200000000880c002203000008822000c002203 ((join 668 0x2200088220082088000220008822008208800000000000000000000008822000c002203000008822000c002203000008822000c00220300000000008208802082200000000880c002203000008822000c002203 ((join 664 0x8822088008822000000000000000000000022000882200820880002200088220082088000220008822008208800022000882200820880000000008822000000008208802082200820880002200088220082088 (0x8822088008822000000000000000000000022000882200820880002200088220082088000220008822008208800022000882200820880000000008822000000008208802082200820880002200088220082088 <<< 100)) <<< 852)) <<< 96)) <<< 96)) <<< 96)) <<< 96)) <<< 276)) <<< 264)) <<< 96))
private def w42 : Nat := (join 532 0x8800002048108012040880000204810801204088000020481080120408800002048108012040022088000000000000080120420048108012040880000204810801204 ((join 1228 0x2208800000000000008012042004810801204088000020481080120400220880000000000000801204200481080120408800002048108012040022088000000000000080120420048108012040880000204810801204002208800000000000008012042004810801204088000020481080120400220880000000000000801204200481080120408800002048108012040000008822088008822 ((join 764 0x88000020481080120408800002048108012040880000204810801204088000020481080120400220880000000000000801204200481080120408800002048108012040000000000000002208800882200220880088220000008822088008822 ((join 608 0x88000020481080120408800002048108012040880000204810801204088000020481080120400220880000000000000801204200481080120408800002048108012040000008822088008822 ((join 608 0x88000020481080120408800002048108012040880000204810801204088000020481080120400220880000000000000801204200481080120408800002048108012040000008822088008822 ((join 608 0x88000020481080120408800002048108012040880000204810801204088000020481080120400220880000000000000801204200481080120408800002048108012040000008822088008822 ((join 608 0x88000020481080120408800002048108012040880000204810801204088000020481080120400220880000000000000801204200481080120408800002048108012040000008822088008822 ((join 608 0x88000020481080120408800002048108012040880000204810801204088000020481080120400220880000000000000801204200481080120408800002048108012040000008822088008822 ((join 52 0x8822088008822 (0x882208800882200000088220880088220000008822088008822000000882208800882200000088220880088220000000000000002208800882200220880088220000008822088008822 <<< 1552)) <<< 156)) <<< 156)) <<< 156)) <<< 156)) <<< 156)) <<< 156)) <<< 472)) <<< 156))
private def w43 : Nat := (join 524 0x22000882200820880002200088220082088000220008822008208800022000882200820880000000008822000000008208802082200820880002200088220082088 ((join 52 0x8822088008822 ((join 1124 0x88220000000082088020822008208800022000882200820880000000008822000000008208802082200820880002200088220082088000000000882200000000820880208220082088000220008822008208800000000088220000000082088020822008208800022000882200820880000000008822000000008208802082200820880002200088220082088 ((join 172 0x2208800882200220880088220000008822088008822 ((join 524 0x22000882200820880002200088220082088000220008822008208800022000882200820880000000008822000000008208802082200820880002200088220082088 ((join 52 0x8822088008822 ((join 524 0x22000882200820880002200088220082088000220008822008208800022000882200820880000000008822000000008208802082200820880002200088220082088 ((join 52 0x8822088008822 ((join 524 0x22000882200820880002200088220082088000220008822008208800022000882200820880000000008822000000008208802082200820880002200088220082088 ((join 52 0x8822088008822 ((join 524 0x22000882200820880002200088220082088000220008822008208800022000882200820880000000008822000000008208802082200820880002200088220082088 ((join 52 0x8822088008822 ((join 524 0x22000882200820880002200088220082088000220008822008208800022000882200820880000000008822000000008208802082200820880002200088220082088 ((join 52 0x8822088008822 ((join 524 0x22000882200820880002200088220082088000220008822008208800022000882200820880000000008822000000008208802082200820880002200088220082088 ((join 52 0x8822088008822 (0x882208800882200000088220880088220000008822088008822000000882208800882200000088220880088220000000000000002208800882200220880088220000008822088008822 <<< 864)) <<< 88)) <<< 100)) <<< 88)) <<< 100)) <<< 88)) <<< 100)) <<< 88)) <<< 100)) <<< 88)) <<< 100)) <<< 88)) <<< 292)) <<< 268)) <<< 100)) <<< 88))
private def w44 : Nat := (join 588 0x882208800882200000088220880088220000008822088008822000000882208800882200000088220880088220000000000000002208800882200220880088220000008822088008822 ((join 1332 0x220880088220022088008822000000882208800882200000000000000022088008822002208800882200000088220880088220000000000000002208800882200220880088220000008822088008822000000000000000220880088220022088008822000000882208800882200000000000000022088008822002208800882200000088220880088220000000000000002208800882200220880088220000008822088008822 ((join 588 0x882208800882200000088220880088220000008822088008822000000882208800882200000088220880088220000000000000002208800882200220880088220000008822088008822 ((join 588 0x882208800882200000088220880088220000008822088008822000000882208800882200000088220880088220000000000000002208800882200220880088220000008822088008822 ((join 588 0x882208800882200000088220880088220000008822088008822000000882208800882200000088220880088220000000000000002208800882200220880088220000008822088008822 ((join 588 0x882208800882200000088220880088220000008822088008822000000882208800882200000088220880088220000000000000002208800882200220880088220000008822088008822 ((join 588 0x882208800882200000088220880088220000008822088008822000000882208800882200000088220880088220000000000000002208800882200220880088220000008822088008822 ((join 588 0x882208800882200000088220880088220000008822088008822000000882208800882200000088220880088220000000000000002208800882200220880088220000008822088008822 (0x882208800882200000088220880088220000008822088008822000000882208800882200000088220880088220000000000000002208800882200220880088220000008822088008822 <<< 176)) <<< 176)) <<< 176)) <<< 176)) <<< 176)) <<< 176)) <<< 524)) <<< 176))
private def w45 : Nat := ((ones 6876) <<< 2620)
private def w46 : Nat := ((addOnes 2620 ((addOnes 532 ((addOnes 532 ((addOnes 532 ((addOnes 532 ((addOnes 532 ((addOnes 532 ((addOnes 532 ((ones 532) <<< 232)) <<< 232)) <<< 232)) <<< 232)) <<< 232)) <<< 232)) <<< 232)) <<< 232)) <<< 764)
private def w47 : Nat := ((addOnes 764 (join 76 0 (addOnes 156 (join 76 0 (addOnes 156 (join 76 0 (addOnes 156 (join 76 0 (addOnes 156 (join 76 0 (addOnes 156 (join 76 0 (addOnes 156 (join 76 0 (addOnes 156 ((addOnes 1296 (join 76 0 (addOnes 232 (join 532 0xffffffffffffc000000ffffffffffffc000000ffffffffffffc000000ffffffffffffc000000ffffffffffffc000000ffffffffffffc000000 (addOnes 232 (join 532 0xffffffffffffc000000ffffffffffffc000000ffffffffffffc000000ffffffffffffc000000ffffffffffffc000000ffffffffffffc000000 (addOnes 232 (join 532 0xffffffffffffc000000ffffffffffffc000000ffffffffffffc000000ffffffffffffc000000ffffffffffffc000000ffffffffffffc000000 (addOnes 232 (join 532 0xffffffffffffc000000ffffffffffffc000000ffffffffffffc000000ffffffffffffc000000ffffffffffffc000000ffffffffffffc000000 (addOnes 232 (join 532 0xffffffffffffc000000ffffffffffffc000000ffffffffffffc000000ffffffffffffc000000ffffffffffffc000000ffffffffffffc000000 (addOnes 232 (join 532 0xffffffffffffc000000ffffffffffffc000000ffffffffffffc000000ffffffffffffc000000ffffffffffffc000000ffffffffffffc000000 (addOnes 232 0xffffffffffffc000000ffffffffffffc000000ffffffffffffc000000ffffffffffffc000000ffffffffffffc000000ffffffffffffc000000))))))))))))))) <<< 232)))))))))))))))) <<< 232)
private def w48 : Nat := (join 76 0 (addOnes 232 (join 532 0xffffffffffffc000000ffffffffffffc000000ffffffffffffc000000ffffffffffffc000000ffffffffffffc000000ffffffffffffc000000 (addOnes 388 (join 1468 0xffff003fffc00ffff003fffc00ffff003ffffffffffffffffffc000000ffff003fffc00ffff003fffc00ffff003ffffffffffffffffffc000000ffff003fffc00ffff003fffc00ffff003ffffffffffffffffffc000000ffff003fffc00ffff003fffc00ffff003ffffffffffffffffffc000000ffff003fffc00ffff003fffc00ffff003ffffffffffffffffffc000000ffff003fffc00ffff003fffc00ffff003ffffffffffffffffffc000000 (addOnes 232 (join 532 0xffffffffffffc000000ffffffffffffc000000ffffffffffffc000000ffffffffffffc000000ffffffffffffc000000ffffffffffffc000000 (addOnes 232 (join 408 0xc000000ffffffffffffc000000ffffffffffffc000000ffffffffffffc000000ffffffffffffc000000ffffffffffffc000000 (addOnes 812 (join 260 0xc000000ffff003fffc00ffff003fffc00ffff003ffffffffffffffffffc000000 (addOnes 124 (join 640 0xc000000ffff003fffc00ffff003fffc00ffff003ffffffffffffffffffc000000fc3f0fc3f0ffffffc00fc3f0fc3f0ffffffc00fc3f0fc3f0ffffffc00fc3f0fc3f0ffffffc00fc3f0fc3f0ffffffc00 (addOnes 124 (join 640 0xc000000ffff003fffc00ffff003fffc00ffff003ffffffffffffffffffc000000fc3f0fc3f0ffffffc00fc3f0fc3f0ffffffc00fc3f0fc3f0ffffffc00fc3f0fc3f0ffffffc00fc3f0fc3f0ffffffc00 (addOnes 124 (join 640 0xc000000ffff003fffc00ffff003fffc00ffff003ffffffffffffffffffc000000fc3f0fc3f0ffffffc00fc3f0fc3f0ffffffc00fc3f0fc3f0ffffffc00fc3f0fc3f0ffffffc00fc3f0fc3f0ffffffc00 (addOnes 124 (join 640 0xc000000ffff003fffc00ffff003fffc00ffff003ffffffffffffffffffc000000fc3f0fc3f0ffffffc00fc3f0fc3f0ffffffc00fc3f0fc3f0ffffffc00fc3f0fc3f0ffffffc00fc3f0fc3f0ffffffc00 (addOnes 124 (join 640 0xc000000ffff003fffc00ffff003fffc00ffff003ffffffffffffffffffc000000fc3f0fc3f0ffffffc00fc3f0fc3f0ffffffc00fc3f0fc3f0ffffffc00fc3f0fc3f0ffffffc00fc3f0fc3f0ffffffc00 (addOnes 124 0xfc3f0fc3f0ffffffc00fc3f0fc3f0ffffffc00fc3f0fc3f0ffffffc00fc3f0fc3f0ffffffc00fc3f0fc3f0ffffffc00))))))))))))))))))))))
private def w49 : Nat := (join 260 0xc000000ffff003fffc00ffff003fffc00ffff003ffffffffffffffffffc000000 (addOnes 124 (join 828 0x3fffc00ffff003fffc00ffff003ffffffffffffffffffc000000ffff003fffc00ffff003fffc00ffff003ffffffffffffffffffc000000fc3f0fc3f0ffffffc00fc3f0fc3f0ffffffc00fc3f0fc3f0ffffffc00fc3f0fc3f0ffffffc00fc3f0fc3f0ffffffc00 (addOnes 248 (join 1420 0xc000000ffff003fffc00ffff003fffc00ffff003ffffffffffffffffffc000000cccffc3333ff0cccffc3333ff0ffffffffffc00fc3f0fc3f0ffffffc00cccffc3333ff0cccffc3333ff0ffffffffffc00fc3f0fc3f0ffffffc00cccffc3333ff0cccffc3333ff0ffffffffffc00fc3f0fc3f0ffffffc00cccffc3333ff0cccffc3333ff0ffffffffffc00fc3f0fc3f0ffffffc00cccffc3333ff0cccffc3333ff0ffffffffffc00fc3f0fc3f0ffffffc00 (addOnes 124 (join 640 0xc000000ffff003fffc00ffff003fffc00ffff003ffffffffffffffffffc000000fc3f0fc3f0ffffffc00fc3f0fc3f0ffffffc00fc3f0fc3f0ffffffc00fc3f0fc3f0ffffffc00fc3f0fc3f0ffffffc00 (addOnes 124 (join 640 0xc000000ffff003fffc00ffff003fffc00ffff003ffffffffffffffffffc000000fc3f0fc3f0ffffffc00fc3f0fc3f0ffffffc00fc3f0fc3f0ffffffc00fc3f0fc3f0ffffffc00fc3f0fc3f0ffffffc00 (addOnes 124 (join 376 0xc3f0fc3f0ffffffc00fc3f0fc3f0ffffffc00fc3f0fc3f0ffffffc00fc3f0fc3f0ffffffc00fc3f0fc3f0ffffffc00 (addOnes 768 0xaf2bcaf3fffc3333ff0af2bcaf3fffc3333ff0af2bcaf3fffc3333ff0af2bcaf3fffc3333ff0ffffffffffffffffffffc3f0fc3f0ffffffc00fc3f0fc3f0ffffffc00cccffc3333ff0cccffc3333ff0ffffffffffc00fc3f0fc3f0ffffffc00af2bcaf3fffc3333ff0af2bcaf3fffc3333ff0af2bcaf3fffc3333ff0af2bcaf3fffc3333ff0ffffffffffffffffffffc3f0fc3f0ffffffc00fc3f0fc3f0ffffffc00cccffc3333ff0cccffc3333ff0ffffffffffc00fc3f0fc3f0ffffffc00af2bcaf3fffc3333ff0af2bcaf3fffc3333ff0af2bcaf3fffc3333ff0af2bcaf3fffc3333ff0ffffffffffffffffffffc3f0fc3f0ffffffc00fc3f0fc3f0ffffffc00cccffc3333ff0cccffc3333ff0ffffffffffc00fc3f0fc3f0ffffffc00af2bcaf3fffc3333ff0af2bcaf3fffc3333ff0af2bcaf3fffc3333ff0af2bcaf3fffc3333ff0ffffffffffffffffffffc3f0fc3f0ffffffc00fc3f0fc3f0ffffffc00cccffc3333ff0cccffc3333ff0ffffffffffc00fc3f0fc3f0ffffffc00af2bcaf3fffc3333ff0af2bcaf3fffc3333ff0af2bcaf3fffc3333ff0af2bcaf3fffc3333ff0ffffffffffffffffffffc3f0fc3f0ffffffc00fc3f0fc3f0ffffffc00cccffc3333ff0cccffc3333ff0ffffffffffc00fc3f0fc3f0ffffffc00))))))))))))
private def w50 : Nat := (join 1460 0xcccffc3333ff0cccffc3333ff0ffffffffffc00fc3f0fc3f0ffffffc00cccffc3333ff0cccffc3333ff0ffffffffffc00fc3f0fc3f0ffffffc00cccffc3333ff0cccffc3333ff0ffffffffffc00fc3f0fc3f0ffffffc00af2bcaf3fffc3333ff0af2bcaf3fffc3333ff0af2bcaf3fffc3333ff0af2bcaf3fffc3333ff0ffffffffffffffffffffc3f0fc3f0ffffffc00fc3f0fc3f0ffffffc00cccffc3333ff0cccffc3333ff0ffffffffffc00fc3f0fc3f0ffffffc00 (addOnes 232 (join 3984 0xaf2bcaf3fffc3333ff0af2bcaf3fffc3333ff0af2bcaf3fffc3333ff0af2bcaf3fffc3333ff0ffffffffffffffffffffc3f0fc3f0ffffffc00fc3f0fc3f0ffffffc00cccffc3333ff0cccffc3333ff0ffffffffffc00fc3f0fc3f0ffffffc00af2bcaf3fffc3333ff0af2bcaf3fffc3333ff0af2bcaf3fffc3333ff0af2bcaf3fffc3333ff0ffffffffffffffffffffc3f0fc3f0ffffffc00fc3f0fc3f0ffffffc00cccffc3333ff0cccffc3333ff0ffffffffffc00fc3f0fc3f0ffffffc00af2bcaf3fffc3333ff0af2bcaf3fffc3333ff0af2bcaf3fffc3333ff0af2bcaf3fffc3333ff0ffffffffffffffffffffc3f0fc3f0ffffffc00fc3f0fc3f0ffffffc00cccffc3333ff0cccffc3333ff0ffffffffffc00fc3f0fc3f0ffffffc00af2bcaf3fffc3333ff0af2bcaf3fffc3333ff0af2bcaf3fffc3333ff0af2bcaf3fffc3333ff0ffffffffffffffffffffc3f0fc3f0ffffffc00fc3f0fc3f0ffffffc00cccffc3333ff0cccffc3333ff0ffffffffffc00fc3f0fc3f0ffffffc0066fcaf19bf2bc66fcaf3ffffffcccffc3333ff0af2bcaf3fffc3333ff066fcaf19bf2bc66fcaf3ffffffcccffc3333ff0af2bcaf3fffc3333ff066fcaf19bf2bc66fcaf3ffffffcccffc3333ff0af2bcaf3fffc3333ff066fcaf19bf2bc66fcaf3ffffffcccffc3333ff0af2bcaf3fffc3333ff0 (addOnes 764 0xb9ae6ffebcaf19bf2bcb9ae6ffebcaf19bf2bcb9ae6ffebcaf19bf2bcfffffffffffffffffffaf2bcaf3fffc3333ff0af2bcaf3fffc3333ff0af2bcaf3fffc3333ff066fcaf19bf2bc66fcaf3ffffffcccffc3333ff0af2bcaf3fffc3333ff0b9ae6ffebcaf19bf2bcb9ae6ffebcaf19bf2bcb9ae6ffebcaf19bf2bcfffffffffffffffffffaf2bcaf3fffc3333ff0af2bcaf3fffc3333ff0af2bcaf3fffc3333ff066fcaf19bf2bc66fcaf3ffffffcccffc3333ff0af2bcaf3fffc3333ff0b9ae6ffebcaf19bf2bcb9ae6ffebcaf19bf2bcb9ae6ffebcaf19bf2bcfffffffffffffffffffaf2bcaf3fffc3333ff0af2bcaf3fffc3333ff0af2bcaf3fffc3333ff066fcaf19bf2bc66fcaf3ffffffcccffc3333ff0af2bcaf3fffc3333ff0b9ae6ffebcaf19bf2bcb9ae6ffebcaf19bf2bcb9ae6ffebcaf19bf2bcfffffffffffffffffffaf2bcaf3fffc3333ff0af2bcaf3fffc3333ff0af2bcaf3fffc3333ff066fcaf19bf2bc66fcaf3ffffffcccffc3333ff0af2bcaf3fffc3333ff0))))
private def w51 : Nat := (join 1692 0x66fcaf19bf2bc66fcaf3ffffffcccffc3333ff0af2bcaf3fffc3333ff066fcaf19bf2bc66fcaf3ffffffcccffc3333ff0af2bcaf3fffc3333ff066fcaf19bf2bc66fcaf3ffffffcccffc3333ff0af2bcaf3fffc3333ff066fcaf19bf2bc66fcaf3ffffffcccffc3333ff0af2bcaf3fffc3333ff0b9ae6ffebcaf19bf2bcb9ae6ffebcaf19bf2bcb9ae6ffebcaf19bf2bcfffffffffffffffffffaf2bcaf3fffc3333ff0af2bcaf3fffc3333ff0af2bcaf3fffc3333ff066fcaf19bf2bc66fcaf3ffffffcccffc3333ff0af2bcaf3fffc3333ff0 (addOnes 232 (join 4516 0xb9ae6ffebcaf19bf2bcb9ae6ffebcaf19bf2bcb9ae6ffebcaf19bf2bcfffffffffffffffffffaf2bcaf3fffc3333ff0af2bcaf3fffc3333ff0af2bcaf3fffc3333ff066fcaf19bf2bc66fcaf3ffffffcccffc3333ff0af2bcaf3fffc3333ff0b9ae6ffebcaf19bf2bcb9ae6ffebcaf19bf2bcb9ae6ffebcaf19bf2bcfffffffffffffffffffaf2bcaf3fffc3333ff0af2bcaf3fffc3333ff0af2bcaf3fffc3333ff066fcaf19bf2bc66fcaf3ffffffcccffc3333ff0af2bcaf3fffc3333ff0b9ae6ffebcaf19bf2bcb9ae6ffebcaf19bf2bcb9ae6ffebcaf19bf2bcfffffffffffffffffffaf2bcaf3fffc3333ff0af2bcaf3fffc3333ff0af2bcaf3fffc3333ff066fcaf19bf2bc66fcaf3ffffffcccffc3333ff0af2bcaf3fffc3333ff0b9ae6ffebcaf19bf2bcb9ae6ffebcaf19bf2bcb9ae6ffebcaf19bf2bcfffffffffffffffffffaf2bcaf3fffc3333ff0af2bcaf3fffc3333ff0af2bcaf3fffc3333ff066fcaf19bf2bc66fcaf3ffffffcccffc3333ff0af2bcaf3fffc3333ff0b9ae6ffebcaf19bf2bcb9ae6ffebcaf19bf2bcb9ae6ffebcaf19bf2bcfffffffffffffffffffaf2bcaf3fffc3333ff0af2bcaf3fffc3333ff0af2bcaf3fffc3333ff066fcaf19bf2bc66fcaf3ffffffcccffc3333ff0af2bcaf3fffc3333ff0af66b9abd9ae6ffffffd9bf2bc66fcaf19bf2bcb9ae6ffebcaf19bf2bcaf66b9abd9ae6ffffffd9bf2bc66fcaf19bf2bcb9ae6ffebcaf19bf2bcaf66b9abd9ae6ffffffd9bf2bc66fcaf19bf2bcb9ae6ffebcaf19bf2bc (addOnes 764 0xeabffb9ae6b9abd9ae6eabffb9ae6b9abd9ae6fffffffffffffffffffb9ae6ffebcaf19bf2bcb9ae6ffebcaf19bf2bcb9ae6ffebcaf19bf2bcb9ae6ffebcaf19bf2bcaf66b9abd9ae6ffffffd9bf2bc66fcaf19bf2bcb9ae6ffebcaf19bf2bceabffb9ae6b9abd9ae6eabffb9ae6b9abd9ae6fffffffffffffffffffb9ae6ffebcaf19bf2bcb9ae6ffebcaf19bf2bcb9ae6ffebcaf19bf2bcb9ae6ffebcaf19bf2bcaf66b9abd9ae6ffffffd9bf2bc66fcaf19bf2bcb9ae6ffebcaf19bf2bceabffb9ae6b9abd9ae6eabffb9ae6b9abd9ae6fffffffffffffffffffb9ae6ffebcaf19bf2bcb9ae6ffebcaf19bf2bcb9ae6ffebcaf19bf2bcb9ae6ffebcaf19bf2bcaf66b9abd9ae6ffffffd9bf2bc66fcaf19bf2bcb9ae6ffebcaf19bf2bc))))
private def w52 : Nat := (join 1924 0xaf66b9abd9ae6ffffffd9bf2bc66fcaf19bf2bcb9ae6ffebcaf19bf2bcaf66b9abd9ae6ffffffd9bf2bc66fcaf19bf2bcb9ae6ffebcaf19bf2bcaf66b9abd9ae6ffffffd9bf2bc66fcaf19bf2bcb9ae6ffebcaf19bf2bcaf66b9abd9ae6ffffffd9bf2bc66fcaf19bf2bcb9ae6ffebcaf19bf2bcaf66b9abd9ae6ffffffd9bf2bc66fcaf19bf2bcb9ae6ffebcaf19bf2bceabffb9ae6b9abd9ae6eabffb9ae6b9abd9ae6fffffffffffffffffffb9ae6ffebcaf19bf2bcb9ae6ffebcaf19bf2bcb9ae6ffebcaf19bf2bcb9ae6ffebcaf19bf2bcaf66b9abd9ae6ffffffd9bf2bc66fcaf19bf2bcb9ae6ffebcaf19bf2bc (addOnes 232 (join 5048 0xeabffb9ae6b9abd9ae6eabffb9ae6b9abd9ae6fffffffffffffffffffb9ae6ffebcaf19bf2bcb9ae6ffebcaf19bf2bcb9ae6ffebcaf19bf2bcb9ae6ffebcaf19bf2bcaf66b9abd9ae6ffffffd9bf2bc66fcaf19bf2bcb9ae6ffebcaf19bf2bceabffb9ae6b9abd9ae6eabffb9ae6b9abd9ae6fffffffffffffffffffb9ae6ffebcaf19bf2bcb9ae6ffebcaf19bf2bcb9ae6ffebcaf19bf2bcb9ae6ffebcaf19bf2bcaf66b9abd9ae6ffffffd9bf2bc66fcaf19bf2bcb9ae6ffebcaf19bf2bceabffb9ae6b9abd9ae6eabffb9ae6b9abd9ae6fffffffffffffffffffb9ae6ffebcaf19bf2bcb9ae6ffebcaf19bf2bcb9ae6ffebcaf19bf2bcb9ae6ffebcaf19bf2bcaf66b9abd9ae6ffffffd9bf2bc66fcaf19bf2bcb9ae6ffebcaf19bf2bceabffb9ae6b9abd9ae6eabffb9ae6b9abd9ae6fffffffffffffffffffb9ae6ffebcaf19bf2bcb9ae6ffebcaf19bf2bcb9ae6ffebcaf19bf2bcb9ae6ffebcaf19bf2bcaf66b9abd9ae6ffffffd9bf2bc66fcaf19bf2bcb9ae6ffebcaf19bf2bceabffb9ae6b9abd9ae6eabffb9ae6b9abd9ae6fffffffffffffffffffb9ae6ffebcaf19bf2bcb9ae6ffebcaf19bf2bcb9ae6ffebcaf19bf2bcb9ae6ffebcaf19bf2bcaf66b9abd9ae6ffffffd9bf2bc66fcaf19bf2bcb9ae6ffebcaf19bf2bceabffb9ae6b9abd9ae6eabffb9ae6b9abd9ae6fffffffffffffffffffb9ae6ffebcaf19bf2bcb9ae6ffebcaf19bf2bcb9ae6ffebcaf19bf2bcb9ae6ffebcaf19bf2bcaf66b9abd9ae6ffffffd9bf2bc66fcaf19bf2bcb9ae6ffebcaf19bf2bcfaaaeabffffffaf66b9abd9ae6af66b9abd9ae6eabffb9ae6b9abd9ae6faaaeabffffffaf66b9abd9ae6af66b9abd9ae6eabffb9ae6b9abd9ae6 (addOnes 764 0xfffaaeabaaeabeaabaafffffffffffffffffffeabffb9ae6b9abd9ae6eabffb9ae6b9abd9ae6eabffb9ae6b9abd9ae6eabffb9ae6b9abd9ae6eabffb9ae6b9abd9ae6faaaeabffffffaf66b9abd9ae6af66b9abd9ae6eabffb9ae6b9abd9ae6fffaaeabaaeabeaabaafffffffffffffffffffeabffb9ae6b9abd9ae6eabffb9ae6b9abd9ae6eabffb9ae6b9abd9ae6eabffb9ae6b9abd9ae6eabffb9ae6b9abd9ae6faaaeabffffffaf66b9abd9ae6af66b9abd9ae6eabffb9ae6b9abd9ae6))))
private def w53 : Nat := (join 2152 0xaaaeabffffffaf66b9abd9ae6af66b9abd9ae6eabffb9ae6b9abd9ae6faaaeabffffffaf66b9abd9ae6af66b9abd9ae6eabffb9ae6b9abd9ae6faaaeabffffffaf66b9abd9ae6af66b9abd9ae6eabffb9ae6b9abd9ae6faaaeabffffffaf66b9abd9ae6af66b9abd9ae6eabffb9ae6b9abd9ae6faaaeabffffffaf66b9abd9ae6af66b9abd9ae6eabffb9ae6b9abd9ae6faaaeabffffffaf66b9abd9ae6af66b9abd9ae6eabffb9ae6b9abd9ae6fffaaeabaaeabeaabaafffffffffffffffffffeabffb9ae6b9abd9ae6eabffb9ae6b9abd9ae6eabffb9ae6b9abd9ae6eabffb9ae6b9abd9ae6eabffb9ae6b9abd9ae6faaaeabffffffaf66b9abd9ae6af66b9abd9ae6eabffb9ae6b9abd9ae6 (addOnes 236 (join 5568 0xaaeabaaeabeaabaafffffffffffffffffffeabffb9ae6b9abd9ae6eabffb9ae6b9abd9ae6eabffb9ae6b9abd9ae6eabffb9ae6b9abd9ae6eabffb9ae6b9abd9ae6faaaeabffffffaf66b9abd9ae6af66b9abd9ae6eabffb9ae6b9abd9ae6fffaaeabaaeabeaabaafffffffffffffffffffeabffb9ae6b9abd9ae6eabffb9ae6b9abd9ae6eabffb9ae6b9abd9ae6eabffb9ae6b9abd9ae6eabffb9ae6b9abd9ae6faaaeabffffffaf66b9abd9ae6af66b9abd9ae6eabffb9ae6b9abd9ae6fffaaeabaaeabeaabaafffffffffffffffffffeabffb9ae6b9abd9ae6eabffb9ae6b9abd9ae6eabffb9ae6b9abd9ae6eabffb9ae6b9abd9ae6eabffb9ae6b9abd9ae6faaaeabffffffaf66b9abd9ae6af66b9abd9ae6eabffb9ae6b9abd9ae6fffaaeabaaeabeaabaafffffffffffffffffffeabffb9ae6b9abd9ae6eabffb9ae6b9abd9ae6eabffb9ae6b9abd9ae6eabffb9ae6b9abd9ae6eabffb9ae6b9abd9ae6faaaeabffffffaf66b9abd9ae6af66b9abd9ae6eabffb9ae6b9abd9ae6fffaaeabaaeabeaabaafffffffffffffffffffeabffb9ae6b9abd9ae6eabffb9ae6b9abd9ae6eabffb9ae6b9abd9ae6eabffb9ae6b9abd9ae6eabffb9ae6b9abd9ae6faaaeabffffffaf66b9abd9ae6af66b9abd9ae6eabffb9ae6b9abd9ae6fffaaeabaaeabeaabaafffffffffffffffffffeabffb9ae6b9abd9ae6eabffb9ae6b9abd9ae6eabffb9ae6b9abd9ae6eabffb9ae6b9abd9ae6eabffb9ae6b9abd9ae6faaaeabffffffaf66b9abd9ae6af66b9abd9ae6eabffb9ae6b9abd9ae6fffaaeabaaeabeaabaafffffffffffffffffffeabffb9ae6b9abd9ae6eabffb9ae6b9abd9ae6eabffb9ae6b9abd9ae6eabffb9ae6b9abd9ae6eabffb9ae6b9abd9ae6faaaeabffffffaf66b9abd9ae6af66b9abd9ae6eabffb9ae6b9abd9ae6fffffffeaabaafaaaeabeaabaafaaaeabeaabaafffaaeabaaeabeaabaa (addOnes 776 (join 676 0xaaeabaaeabeaabaafffaaeabaaeabeaabaafffaaeabaaeabeaabaafffaaeabaaeabeaabaafffaaeabaaeabeaabaafffaaeabaaeabeaabaafffffffeaabaafaaaeabeaabaafaaaeabeaabaafffaaeabaaeabeaabaa (ones 88))))))
private def w54 : Nat := (join 2360 0xeaabaafaaaeabeaabaafaaaeabeaabaafffaaeabaaeabeaabaafffffffeaabaafaaaeabeaabaafaaaeabeaabaafffaaeabaaeabeaabaafffffffeaabaafaaaeabeaabaafaaaeabeaabaafffaaeabaaeabeaabaafffffffeaabaafaaaeabeaabaafaaaeabeaabaafffaaeabaaeabeaabaafffffffeaabaafaaaeabeaabaafaaaeabeaabaafffaaeabaaeabeaabaafffffffeaabaafaaaeabeaabaafaaaeabeaabaafffaaeabaaeabeaabaafffffffeaabaafaaaeabeaabaafaaaeabeaabaafffaaeabaaeabeaabaaffffffffffffffffffffffaaeabaaeabeaabaafffaaeabaaeabeaabaafffaaeabaaeabeaabaafffaaeabaaeabeaabaafffaaeabaaeabeaabaafffaaeabaaeabeaabaafffffffeaabaafaaaeabeaabaafaaaeabeaabaafffaaeabaaeabeaabaa (addOnes 260 (join 6024 0xaaeabaaeabeaabaafffaaeabaaeabeaabaafffaaeabaaeabeaabaafffaaeabaaeabeaabaafffaaeabaaeabeaabaafffaaeabaaeabeaabaafffffffeaabaafaaaeabeaabaafaaaeabeaabaafffaaeabaaeabeaabaaffffffffffffffffffffffaaeabaaeabeaabaafffaaeabaaeabeaabaafffaaeabaaeabeaabaafffaaeabaaeabeaabaafffaaeabaaeabeaabaafffaaeabaaeabeaabaafffffffeaabaafaaaeabeaabaafaaaeabeaabaafffaaeabaaeabeaabaaffffffffffffffffffffffaaeabaaeabeaabaafffaaeabaaeabeaabaafffaaeabaaeabeaabaafffaaeabaaeabeaabaafffaaeabaaeabeaabaafffaaeabaaeabeaabaafffffffeaabaafaaaeabeaabaafaaaeabeaabaafffaaeabaaeabeaabaaffffffffffffffffffffffaaeabaaeabeaabaafffaaeabaaeabeaabaafffaaeabaaeabeaabaafffaaeabaaeabeaabaafffaaeabaaeabeaabaafffaaeabaaeabeaabaafffffffeaabaafaaaeabeaabaafaaaeabeaabaafffaaeabaaeabeaabaaffffffffffffffffffffffaaeabaaeabeaabaafffaaeabaaeabeaabaafffaaeabaaeabeaabaafffaaeabaaeabeaabaafffaaeabaaeabeaabaafffaaeabaaeabeaabaafffffffeaabaafaaaeabeaabaafaaaeabeaabaafffaaeabaaeabeaabaaffffffffffffffffffffffaaeabaaeabeaabaafffaaeabaaeabeaabaafffaaeabaaeabeaabaafffaaeabaaeabeaabaafffaaeabaaeabeaabaafffaaeabaaeabeaabaafffffffeaabaafaaaeabeaabaafaaaeabeaabaafffaaeabaaeabeaabaaffffffffffffffffffffffaaeabaaeabeaabaafffaaeabaaeabeaabaafffaaeabaaeabeaabaafffaaeabaaeabeaabaafffaaeabaaeabeaabaafffaaeabaaeabeaabaafffffffeaabaafaaaeabeaabaafaaaeabeaabaafffaaeabaaeabeaabaaffffffffffffffffffffffaaeabaaeabeaabaafffaaeabaaeabeaabaafffaaeabaaeabeaabaafffaaeabaaeabeaabaafffaaeabaaeabeaabaafffaaeabaaeabeaabaafffffffeaabaafaaaeabeaabaafaaaeabeaabaafffaaeabaaeabeaabaa (ones 852))))
private def w55 : Nat := 1
private def w56 : Nat := (join 768 0x10000000000000000001000000000000000000100000000000000000010000000000000000001000000000000000000100000000000000000010000000000000000001000000400000100000040000010000004000001004010040100444455e ((join 4 1 ((join 4 1 ((join 4 1 ((join 4 1 ((join 4 1 ((join 4 1 ((join 4 1 ((join 4 1 ((join 4 1 ((join 4 1 ((join 4 1 ((join 4 1 ((join 4 1 ((join 4 1 ((join 4 1 (1 <<< 760)) <<< 760)) <<< 760)) <<< 760)) <<< 760)) <<< 760)) <<< 760)) <<< 760)) <<< 228)) <<< 228)) <<< 228)) <<< 228)) <<< 228)) <<< 228)) <<< 228)) <<< 228))
private def w57 : Nat := 0x1000000000000000000100000000000000000010000000000000000001000000000000000000100000000000000000010000000000000000001000000400000100000040000010000004000001004010040100444455e0000000000000000001000000000000000000100000000000000000010000000000000000001000000000000000000100000000000000000010000000000000000001000000400000100000040000010000004000001004010040100444455e0000000000000000001000000000000000000100000000000000000010000000000000000001000000000000000000100000000000000000010000000000000000001000000400000100000040000010000004000001004010040100444455e0000000000000000001000000000000000000100000000000000000010000000000000000001000000000000000000100000000000000000010000000000000000001000000400000100000040000010000004000001004010040100444455e0000000000000000001000000000000000000100000000000000000010000000000000000001000000000000000000100000000000000000010000000000000000001000000400000100000040000010000004000001004010040100444455e0000000000000000001000000000000000000100000000000000000010000000000000000001000000000000000000100000000000000000010000000000000000001000000400000100000040000010000004000001004010040100444455e0000000000000000001000000000000000000100000000000000000010000000000000000001000000000000000000100000000000000000010000000000000000001000000400000100000040000010000004000001004010040100444455e0000000000000000001000000000000000000100000000000000000010000000000000000001000000000000000000100000000000000000010000000000000000001000000400000100000040000010000004000001004010040100444455e0000000000000000001000000000000000000100000000000000000010000000000000000001000000000000000000100000000000000000010000000000000000001000000400000100000040000010000004000001004010040100444455e000000400000100000040000010000004000001004010040100444455e000000400000100000040000010000004000001004010040100444455e000000400000100000040000010000004000001004010040100444455e000000400000100000040000010000004000001004010040100444455e000000400000100000040000010000004000001004010040100444455e000000400000100000040000010000004000001004010040100444455e000000400000100000040000010000004000001004010040100444455e000000400000100000040000010000004000001004010040100444455e004010040100444455e004010040100444455e004010040100444455e004010040100444455e004010040100444455e004010040100444455e004010040100444455e111157844455e111157844455e111157844455e5795e5795e57bbbbaa0
private def w58 : Nat := 0x4010040100444455e004010040100444455e004010040100444455e004010040100444455e004010040100444455e004010040100444455e004010040100444455e111157844455e111157844455e111157844455e5795e5795e57bbbbaa0004010040100444455e004010040100444455e004010040100444455e004010040100444455e004010040100444455e004010040100444455e004010040100444455e111157844455e111157844455e111157844455e5795e5795e57bbbbaa0004010040100444455e004010040100444455e004010040100444455e004010040100444455e004010040100444455e004010040100444455e004010040100444455e111157844455e111157844455e111157844455e5795e5795e57bbbbaa0004010040100444455e004010040100444455e004010040100444455e004010040100444455e004010040100444455e004010040100444455e004010040100444455e111157844455e111157844455e111157844455e5795e5795e57bbbbaa0004010040100444455e004010040100444455e004010040100444455e004010040100444455e004010040100444455e004010040100444455e004010040100444455e111157844455e111157844455e111157844455e5795e5795e57bbbbaa0004010040100444455e004010040100444455e004010040100444455e004010040100444455e004010040100444455e004010040100444455e004010040100444455e111157844455e111157844455e111157844455e5795e5795e57bbbbaa0004010040100444455e004010040100444455e004010040100444455e004010040100444455e004010040100444455e004010040100444455e004010040100444455e111157844455e111157844455e111157844455e5795e5795e57bbbbaa0004010040100444455e004010040100444455e004010040100444455e004010040100444455e004010040100444455e004010040100444455e004010040100444455e111157844455e111157844455e111157844455e5795e5795e57bbbbaa0004010040100444455e004010040100444455e004010040100444455e004010040100444455e004010040100444455e004010040100444455e004010040100444455e111157844455e111157844455e111157844455e5795e5795e57bbbbaa0111157844455e111157844455e111157844455e5795e5795e57bbbbaa0111157844455e111157844455e111157844455e5795e5795e57bbbbaa0111157844455e111157844455e111157844455e5795e5795e57bbbbaa0111157844455e111157844455e111157844455e5795e5795e57bbbbaa0111157844455e111157844455e111157844455e5795e5795e57bbbbaa0111157844455e111157844455e111157844455e5795e5795e57bbbbaa0111157844455e111157844455e111157844455e5795e5795e57bbbbaa0111157844455e111157844455e111157844455e5795e5795e57bbbbaa05795e5795e57bbbbaa05795e5795e57bbbbaa05795e5795e57bbbbaa05795e5795e57bbbbaa05795e5795e57bbbbaa05795e5795e57bbbbaa05795e5795e57bbbbaa0eeeea83bbbaa0eeeea83bbbaa0eeeea83bbbaa0a82a0a82a0a80000000
private def w59 : Nat := (0x5795e5795e57bbbbaa05795e5795e57bbbbaa05795e5795e57bbbbaa05795e5795e57bbbbaa05795e5795e57bbbbaa05795e5795e57bbbbaa05795e5795e57bbbbaa0eeeea83bbbaa0eeeea83bbbaa0eeeea83bbbaa0a82a0a82a0a800000005795e5795e57bbbbaa05795e5795e57bbbbaa05795e5795e57bbbbaa05795e5795e57bbbbaa05795e5795e57bbbbaa05795e5795e57bbbbaa05795e5795e57bbbbaa0eeeea83bbbaa0eeeea83bbbaa0eeeea83bbbaa0a82a0a82a0a800000005795e5795e57bbbbaa05795e5795e57bbbbaa05795e5795e57bbbbaa05795e5795e57bbbbaa05795e5795e57bbbbaa05795e5795e57bbbbaa05795e5795e57bbbbaa0eeeea83bbbaa0eeeea83bbbaa0eeeea83bbbaa0a82a0a82a0a800000005795e5795e57bbbbaa05795e5795e57bbbbaa05795e5795e57bbbbaa05795e5795e57bbbbaa05795e5795e57bbbbaa05795e5795e57bbbbaa05795e5795e57bbbbaa0eeeea83bbbaa0eeeea83bbbaa0eeeea83bbbaa0a82a0a82a0a800000005795e5795e57bbbbaa05795e5795e57bbbbaa05795e5795e57bbbbaa05795e5795e57bbbbaa05795e5795e57bbbbaa05795e5795e57bbbbaa05795e5795e57bbbbaa0eeeea83bbbaa0eeeea83bbbaa0eeeea83bbbaa0a82a0a82a0a800000005795e5795e57bbbbaa05795e5795e57bbbbaa05795e5795e57bbbbaa05795e5795e57bbbbaa05795e5795e57bbbbaa05795e5795e57bbbbaa05795e5795e57bbbbaa0eeeea83bbbaa0eeeea83bbbaa0eeeea83bbbaa0a82a0a82a0a800000005795e5795e57bbbbaa05795e5795e57bbbbaa05795e5795e57bbbbaa05795e5795e57bbbbaa05795e5795e57bbbbaa05795e5795e57bbbbaa05795e5795e57bbbbaa0eeeea83bbbaa0eeeea83bbbaa0eeeea83bbbaa0a82a0a82a0a800000005795e5795e57bbbbaa05795e5795e57bbbbaa05795e5795e57bbbbaa05795e5795e57bbbbaa05795e5795e57bbbbaa05795e5795e57bbbbaa05795e5795e57bbbbaa0eeeea83bbbaa0eeeea83bbbaa0eeeea83bbbaa0a82a0a82a0a800000005795e5795e57bbbbaa05795e5795e57bbbbaa05795e5795e57bbbbaa05795e5795e57bbbbaa05795e5795e57bbbbaa05795e5795e57bbbbaa05795e5795e57bbbbaa0eeeea83bbbaa0eeeea83bbbaa0eeeea83bbbaa0a82a0a82a0a80000000eeeea83bbbaa0eeeea83bbbaa0eeeea83bbbaa0a82a0a82a0a80000000eeeea83bbbaa0eeeea83bbbaa0eeeea83bbbaa0a82a0a82a0a80000000eeeea83bbbaa0eeeea83bbbaa0eeeea83bbbaa0a82a0a82a0a80000000eeeea83bbbaa0eeeea83bbbaa0eeeea83bbbaa0a82a0a82a0a80000000eeeea83bbbaa0eeeea83bbbaa0eeeea83bbbaa0a82a0a82a0a80000000eeeea83bbbaa0eeeea83bbbaa0eeeea83bbbaa0a82a0a82a0a80000000eeeea83bbbaa0eeeea83bbbaa0eeeea83bbbaa0a82a0a82a0a80000000eeeea83bbbaa0eeeea83bbbaa0eeeea83bbbaa0a82a0a82a0a80000000a82a0a82a0a80000000a82a0a82a0a80000000a82a0a82a0a80000000a82a0a82a0a80000000a82a0a82a0a80000000a82a0a82a0a80000000a82a0a82a0a8 <<< 260)
private def w60 : Nat := ((join 504 0xa82a0a82a0a80000000a82a0a82a0a80000000a82a0a82a0a80000000a82a0a82a0a80000000a82a0a82a0a80000000a82a0a82a0a80000000a82a0a82a0a8 ((join 504 0xa82a0a82a0a80000000a82a0a82a0a80000000a82a0a82a0a80000000a82a0a82a0a80000000a82a0a82a0a80000000a82a0a82a0a80000000a82a0a82a0a8 ((join 504 0xa82a0a82a0a80000000a82a0a82a0a80000000a82a0a82a0a80000000a82a0a82a0a80000000a82a0a82a0a80000000a82a0a82a0a80000000a82a0a82a0a8 ((join 504 0xa82a0a82a0a80000000a82a0a82a0a80000000a82a0a82a0a80000000a82a0a82a0a80000000a82a0a82a0a80000000a82a0a82a0a80000000a82a0a82a0a8 ((join 504 0xa82a0a82a0a80000000a82a0a82a0a80000000a82a0a82a0a80000000a82a0a82a0a80000000a82a0a82a0a80000000a82a0a82a0a80000000a82a0a82a0a8 ((join 504 0xa82a0a82a0a80000000a82a0a82a0a80000000a82a0a82a0a80000000a82a0a82a0a80000000a82a0a82a0a80000000a82a0a82a0a80000000a82a0a82a0a8 ((join 504 0xa82a0a82a0a80000000a82a0a82a0a80000000a82a0a82a0a80000000a82a0a82a0a80000000a82a0a82a0a80000000a82a0a82a0a80000000a82a0a82a0a8 ((join 504 0xa82a0a82a0a80000000a82a0a82a0a80000000a82a0a82a0a80000000a82a0a82a0a80000000a82a0a82a0a80000000a82a0a82a0a80000000a82a0a82a0a8 (0xa82a0a82a0a80000000a82a0a82a0a80000000a82a0a82a0a80000000a82a0a82a0a80000000a82a0a82a0a80000000a82a0a82a0a80000000a82a0a82a0a8 <<< 260)) <<< 260)) <<< 260)) <<< 260)) <<< 260)) <<< 260)) <<< 260)) <<< 260)) <<< 2880)
def column (i : Nat) : Nat := if i < 61 then (if i < 30 then (if i < 15 then (if i < 7 then (if i < 3 then (if i < 1 then w0 else (if i < 2 then w1 else w2)) else (if i < 5 then (if i < 4 then w3 else w4) else (if i < 6 then w5 else w6))) else (if i < 11 then (if i < 9 then (if i < 8 then w7 else w8) else (if i < 10 then w9 else w10)) else (if i < 13 then (if i < 12 then w11 else w12) else (if i < 14 then w13 else w14)))) else (if i < 22 then (if i < 18 then (if i < 16 then w15 else (if i < 17 then w16 else w17)) else (if i < 20 then (if i < 19 then w18 else w19) else (if i < 21 then w20 else w21))) else (if i < 26 then (if i < 24 then (if i < 23 then w22 else w23) else (if i < 25 then w24 else w25)) else (if i < 28 then (if i < 27 then w26 else w27) else (if i < 29 then w28 else w29))))) else (if i < 45 then (if i < 37 then (if i < 33 then (if i < 31 then w30 else (if i < 32 then w31 else w32)) else (if i < 35 then (if i < 34 then w33 else w34) else (if i < 36 then w35 else w36))) else (if i < 41 then (if i < 39 then (if i < 38 then w37 else w38) else (if i < 40 then w39 else w40)) else (if i < 43 then (if i < 42 then w41 else w42) else (if i < 44 then w43 else w44)))) else (if i < 53 then (if i < 49 then (if i < 47 then (if i < 46 then w45 else w46) else (if i < 48 then w47 else w48)) else (if i < 51 then (if i < 50 then w49 else w50) else (if i < 52 then w51 else w52))) else (if i < 57 then (if i < 55 then (if i < 54 then w53 else w54) else (if i < 56 then w55 else w56)) else (if i < 59 then (if i < 58 then w57 else w58) else (if i < 60 then w59 else w60)))))) else 0

def wordAt (i h : Nat) : Nat := (column i >>> (48*h)) % (2^48)
def columnBit (i j : Nat) : Bool :=
  if i < 61 ∧ j < 9504 then (wordAt i (j/48)).testBit (j%48) else (column i).testBit j

theorem column_bit (i j : Nat) : (column i).testBit j = columnBit i j := by
  unfold columnBit
  split
  · have lt : j%48 < 48 := Nat.mod_lt _ (by decide)
    have splitIndex : 48*(j/48)+j%48 = j := by omega
    simp only [wordAt,Nat.testBit_mod_two_pow,decide_eq_true lt,Bool.true_and,
      Nat.testBit_shiftRight,splitIndex]
  · rfl
end E19Star
end

/- StarFastLower -/
section
namespace E19Star.Data
open E19Enum

def rankMask (r : Nat) : Nat :=
  foldOr (fun i => if columnBit i r then 2^i else 0) (List.range 45)

theorem rankMask_eq (r : Nat) : rankMask r = qFromColumns column r := by
  simp only [rankMask,qFromColumns,column_bit]

def quickImage (p : List Nat) (i : Nat) : Nat :=
  let (a,b,c) := if i<165 then Raw.xyz i else fastDecode i
  idOf (label p a) (label p b) (label p c)

theorem quickImage_eq (p : List Nat) (i : Nat) : quickImage p i = imageId p i := by
  by_cases h : i<165
  · simp only [quickImage,if_pos h,(Raw.xyz_link h).1,imageId]
  · simp only [quickImage,if_neg h,imageId]

def quickExtend (n : Nat) (B : State) (q : Nat) : State :=
  B ++ (pairsOf q).map (fun i =>
    let (a,b,_) := Raw.arm i
    sortedId a b n)

theorem quickExtend_eq (n : Nat) (B : State) (q : Nat) :
    quickExtend n B q = extend n B q := by
  apply congrArg (B ++ ·)
  apply List.map_congr_left
  intro i h
  have hi := List.mem_range.mp (List.mem_filter.mp h).1
  rw [Raw.arm_link hi]


def quickArc (n : Nat) (B : State) (w : Nat) : Bool :=
  let target := arcTarget n w
  let p := arcPerm n w
  let q := rankMask (w % 16384)
  let im := ((quickExtend n B q).map (quickImage p)).foldr insertId []
  (target < stateCount (n+1)) && permutationOK p && fixesTail n p &&
    (im == stateAt (n+1) target)

theorem quickArc_eq (n : Nat) (B : State) (w : Nat) :
    quickArc n B w = checkArc column n B w := by
  have same (p : List Nat) : quickImage p = imageId p := funext (quickImage_eq p)
  simp only [quickArc,checkArc,smallImage,quickExtend_eq,rankMask_eq,same]

def fastLower (n a : Nat) : Bool :=
  let B := stateAt n a
  let arcs := arcsFor n a
  let elig := Fast.fastEligibleWord column n B
  arcs.all (quickArc n B) && (elig &&& foldOr (fun w => 1 <<< (w%16384)) arcs == elig)

theorem fastLower_eq (n a : Nat) : fastLower n a = lowerChecker column n a := by
  have same (B : State) : quickArc n B = checkArc column n B := funext (quickArc_eq n B)
  simp only [fastLower,lowerChecker,Fast.fastEligibleWord_eq,same]

end E19Star.Data
end

/- StarWindows -/
section
namespace E19Star.Data

def window (f : Nat → Bool) (base size : Nat) : Bool :=
  (List.range size).all fun i => f (base+i)

def windows (f : Nat → Bool) (width : Nat) : Nat → Nat → Prop
  | 0,_ => True
  | k+1,base => window f base width = true ∧ windows f width k (base+width)

theorem windows_at {f : Nat → Bool} {width k base i : Nat}
    (h : windows f width k base) (lo : base ≤ i) (hi : i < base+k*width) : f i = true := by
  induction k generalizing base with
  | zero => simp at hi; omega
  | succ k ih =>
    obtain ⟨head,tail⟩ := h
    by_cases first : i < base+width
    · have a := List.all_eq_true.mp head (i-base) (List.mem_range.mpr (show i-base<width by omega))
      simpa only [Nat.add_sub_of_le lo] using a
    · apply ih tail (by omega)
      rw [Nat.succ_mul] at hi
      omega

end E19Star.Data
end

/- V2Windows -/
section
namespace E19Star.Data.V2

def lowerGuard (n i : Nat) : Bool := decide (stateCount n ≤ i) || fastLower n i
def topGuard (i : Nat) : Bool := decide (1681 ≤ i) || topCheck column i

end E19Star.Data.V2
end

/- V2Twelve -/
section
namespace E19Star.Data

theorem window12_of_twelve (f : Nat → Bool) (b : Nat)
    (h0 : f (b+0)=true)
    (h1 : f (b+1)=true)
    (h2 : f (b+2)=true)
    (h3 : f (b+3)=true)
    (h4 : f (b+4)=true)
    (h5 : f (b+5)=true)
    (h6 : f (b+6)=true)
    (h7 : f (b+7)=true)
    (h8 : f (b+8)=true)
    (h9 : f (b+9)=true)
    (h10 : f (b+10)=true)
    (h11 : f (b+11)=true)
    : window f b 12=true := by
  change (f (b+0) && (f (b+1) && (f (b+2) && (f (b+3) && (f (b+4) && (f (b+5) && (f (b+6) && (f (b+7) && (f (b+8) && (f (b+9) && (f (b+10) && (f (b+11) && true)))))))))))) = true
  simp only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,Bool.true_and]

end E19Star.Data

end

/- V2AllChecks -/
section
namespace E19Star.Data.V2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem low0all : windows (lowerGuard 0) 12 1 0 := by
  have low0w0 : window (lowerGuard 0) 0 12 = true := by apply window12_of_twelve <;> decide +kernel
  exact ⟨low0w0, trivial⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem low0_verified (i : Nat) (h : i < stateCount 0) : lowerChecker column 0 i = true := by
  have cardinal : stateCount 0=1 := by decide +kernel
  have short : i < 1 := cardinal ▸ h
  have k := windows_at low0all (Nat.zero_le i) (show i < 0+1*12 by omega)
  have checked : fastLower 0 i = true := by
    simpa only [lowerGuard,decide_eq_false (Nat.not_le_of_gt h),Bool.false_or] using k
  exact (fastLower_eq 0 i) ▸ checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem low1all : windows (lowerGuard 1) 12 1 0 := by
  have low1w0 : window (lowerGuard 1) 0 12 = true := by apply window12_of_twelve <;> decide +kernel
  exact ⟨low1w0, trivial⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem low1_verified (i : Nat) (h : i < stateCount 1) : lowerChecker column 1 i = true := by
  have cardinal : stateCount 1=1 := by decide +kernel
  have short : i < 1 := cardinal ▸ h
  have k := windows_at low1all (Nat.zero_le i) (show i < 0+1*12 by omega)
  have checked : fastLower 1 i = true := by
    simpa only [lowerGuard,decide_eq_false (Nat.not_le_of_gt h),Bool.false_or] using k
  exact (fastLower_eq 1 i) ▸ checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem low2all : windows (lowerGuard 2) 12 1 0 := by
  have low2w0 : window (lowerGuard 2) 0 12 = true := by apply window12_of_twelve <;> decide +kernel
  exact ⟨low2w0, trivial⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem low2_verified (i : Nat) (h : i < stateCount 2) : lowerChecker column 2 i = true := by
  have cardinal : stateCount 2=1 := by decide +kernel
  have short : i < 1 := cardinal ▸ h
  have k := windows_at low2all (Nat.zero_le i) (show i < 0+1*12 by omega)
  have checked : fastLower 2 i = true := by
    simpa only [lowerGuard,decide_eq_false (Nat.not_le_of_gt h),Bool.false_or] using k
  exact (fastLower_eq 2 i) ▸ checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem low3all : windows (lowerGuard 3) 12 1 0 := by
  have low3w0 : window (lowerGuard 3) 0 12 = true := by apply window12_of_twelve <;> decide +kernel
  exact ⟨low3w0, trivial⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem low3_verified (i : Nat) (h : i < stateCount 3) : lowerChecker column 3 i = true := by
  have cardinal : stateCount 3=2 := by decide +kernel
  have short : i < 2 := cardinal ▸ h
  have k := windows_at low3all (Nat.zero_le i) (show i < 0+1*12 by omega)
  have checked : fastLower 3 i = true := by
    simpa only [lowerGuard,decide_eq_false (Nat.not_le_of_gt h),Bool.false_or] using k
  exact (fastLower_eq 3 i) ▸ checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem low4all : windows (lowerGuard 4) 12 1 0 := by
  have low4w0 : window (lowerGuard 4) 0 12 = true := by apply window12_of_twelve <;> decide +kernel
  exact ⟨low4w0, trivial⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem low4_verified (i : Nat) (h : i < stateCount 4) : lowerChecker column 4 i = true := by
  have cardinal : stateCount 4=2 := by decide +kernel
  have short : i < 2 := cardinal ▸ h
  have k := windows_at low4all (Nat.zero_le i) (show i < 0+1*12 by omega)
  have checked : fastLower 4 i = true := by
    simpa only [lowerGuard,decide_eq_false (Nat.not_le_of_gt h),Bool.false_or] using k
  exact (fastLower_eq 4 i) ▸ checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem low5all : windows (lowerGuard 5) 12 1 0 := by
  have low5w0 : window (lowerGuard 5) 0 12 = true := by apply window12_of_twelve <;> decide +kernel
  exact ⟨low5w0, trivial⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem low5_verified (i : Nat) (h : i < stateCount 5) : lowerChecker column 5 i = true := by
  have cardinal : stateCount 5=3 := by decide +kernel
  have short : i < 3 := cardinal ▸ h
  have k := windows_at low5all (Nat.zero_le i) (show i < 0+1*12 by omega)
  have checked : fastLower 5 i = true := by
    simpa only [lowerGuard,decide_eq_false (Nat.not_le_of_gt h),Bool.false_or] using k
  exact (fastLower_eq 5 i) ▸ checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem low6all : windows (lowerGuard 6) 12 1 0 := by
  have low6w0 : window (lowerGuard 6) 0 12 = true := by apply window12_of_twelve <;> decide +kernel
  exact ⟨low6w0, trivial⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem low6_verified (i : Nat) (h : i < stateCount 6) : lowerChecker column 6 i = true := by
  have cardinal : stateCount 6=6 := by decide +kernel
  have short : i < 6 := cardinal ▸ h
  have k := windows_at low6all (Nat.zero_le i) (show i < 0+1*12 by omega)
  have checked : fastLower 6 i = true := by
    simpa only [lowerGuard,decide_eq_false (Nat.not_le_of_gt h),Bool.false_or] using k
  exact (fastLower_eq 6 i) ▸ checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem low7all : windows (lowerGuard 7) 12 2 0 := by
  have low7w0 : window (lowerGuard 7) 0 12 = true := by apply window12_of_twelve <;> decide +kernel
  have low7w1 : window (lowerGuard 7) 12 12 = true := by apply window12_of_twelve <;> decide +kernel
  exact ⟨low7w0, low7w1, trivial⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem low7_verified (i : Nat) (h : i < stateCount 7) : lowerChecker column 7 i = true := by
  have cardinal : stateCount 7=14 := by decide +kernel
  have short : i < 14 := cardinal ▸ h
  have k := windows_at low7all (Nat.zero_le i) (show i < 0+2*12 by omega)
  have checked : fastLower 7 i = true := by
    simpa only [lowerGuard,decide_eq_false (Nat.not_le_of_gt h),Bool.false_or] using k
  exact (fastLower_eq 7 i) ▸ checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem low8all : windows (lowerGuard 8) 12 3 0 := by
  have low8w0 : window (lowerGuard 8) 0 12 = true := by apply window12_of_twelve <;> decide +kernel
  have low8w1 : window (lowerGuard 8) 12 12 = true := by apply window12_of_twelve <;> decide +kernel
  have low8w2 : window (lowerGuard 8) 24 12 = true := by apply window12_of_twelve <;> decide +kernel
  exact ⟨low8w0, low8w1, low8w2, trivial⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem low8_verified (i : Nat) (h : i < stateCount 8) : lowerChecker column 8 i = true := by
  have cardinal : stateCount 8=32 := by decide +kernel
  have short : i < 32 := cardinal ▸ h
  have k := windows_at low8all (Nat.zero_le i) (show i < 0+3*12 by omega)
  have checked : fastLower 8 i = true := by
    simpa only [lowerGuard,decide_eq_false (Nat.not_le_of_gt h),Bool.false_or] using k
  exact (fastLower_eq 8 i) ▸ checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem low9all : windows (lowerGuard 9) 12 14 0 := by
  have low9w0 : window (lowerGuard 9) 0 12 = true := by apply window12_of_twelve <;> decide +kernel
  have low9w1 : window (lowerGuard 9) 12 12 = true := by apply window12_of_twelve <;> decide +kernel
  have low9w2 : window (lowerGuard 9) 24 12 = true := by apply window12_of_twelve <;> decide +kernel
  have low9w3 : window (lowerGuard 9) 36 12 = true := by apply window12_of_twelve <;> decide +kernel
  have low9w4 : window (lowerGuard 9) 48 12 = true := by apply window12_of_twelve <;> decide +kernel
  have low9w5 : window (lowerGuard 9) 60 12 = true := by apply window12_of_twelve <;> decide +kernel
  have low9w6 : window (lowerGuard 9) 72 12 = true := by apply window12_of_twelve <;> decide +kernel
  have low9w7 : window (lowerGuard 9) 84 12 = true := by apply window12_of_twelve <;> decide +kernel
  have low9w8 : window (lowerGuard 9) 96 12 = true := by apply window12_of_twelve <;> decide +kernel
  have low9w9 : window (lowerGuard 9) 108 12 = true := by apply window12_of_twelve <;> decide +kernel
  have low9w10 : window (lowerGuard 9) 120 12 = true := by apply window12_of_twelve <;> decide +kernel
  have low9w11 : window (lowerGuard 9) 132 12 = true := by apply window12_of_twelve <;> decide +kernel
  have low9w12 : window (lowerGuard 9) 144 12 = true := by apply window12_of_twelve <;> decide +kernel
  have low9w13 : window (lowerGuard 9) 156 12 = true := by apply window12_of_twelve <;> decide +kernel
  exact ⟨low9w0, low9w1, low9w2, low9w3, low9w4, low9w5, low9w6, low9w7, low9w8, low9w9, low9w10, low9w11, low9w12, low9w13, trivial⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem low9_verified (i : Nat) (h : i < stateCount 9) : lowerChecker column 9 i = true := by
  have cardinal : stateCount 9=163 := by decide +kernel
  have short : i < 163 := cardinal ▸ h
  have k := windows_at low9all (Nat.zero_le i) (show i < 0+14*12 by omega)
  have checked : fastLower 9 i = true := by
    simpa only [lowerGuard,decide_eq_false (Nat.not_le_of_gt h),Bool.false_or] using k
  exact (fastLower_eq 9 i) ▸ checked
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem topall : windows (topGuard) 12 141 0 := by
  have topw0 : window (topGuard) 0 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw1 : window (topGuard) 12 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw2 : window (topGuard) 24 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw3 : window (topGuard) 36 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw4 : window (topGuard) 48 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw5 : window (topGuard) 60 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw6 : window (topGuard) 72 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw7 : window (topGuard) 84 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw8 : window (topGuard) 96 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw9 : window (topGuard) 108 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw10 : window (topGuard) 120 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw11 : window (topGuard) 132 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw12 : window (topGuard) 144 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw13 : window (topGuard) 156 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw14 : window (topGuard) 168 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw15 : window (topGuard) 180 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw16 : window (topGuard) 192 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw17 : window (topGuard) 204 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw18 : window (topGuard) 216 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw19 : window (topGuard) 228 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw20 : window (topGuard) 240 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw21 : window (topGuard) 252 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw22 : window (topGuard) 264 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw23 : window (topGuard) 276 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw24 : window (topGuard) 288 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw25 : window (topGuard) 300 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw26 : window (topGuard) 312 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw27 : window (topGuard) 324 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw28 : window (topGuard) 336 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw29 : window (topGuard) 348 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw30 : window (topGuard) 360 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw31 : window (topGuard) 372 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw32 : window (topGuard) 384 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw33 : window (topGuard) 396 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw34 : window (topGuard) 408 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw35 : window (topGuard) 420 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw36 : window (topGuard) 432 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw37 : window (topGuard) 444 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw38 : window (topGuard) 456 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw39 : window (topGuard) 468 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw40 : window (topGuard) 480 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw41 : window (topGuard) 492 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw42 : window (topGuard) 504 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw43 : window (topGuard) 516 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw44 : window (topGuard) 528 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw45 : window (topGuard) 540 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw46 : window (topGuard) 552 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw47 : window (topGuard) 564 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw48 : window (topGuard) 576 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw49 : window (topGuard) 588 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw50 : window (topGuard) 600 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw51 : window (topGuard) 612 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw52 : window (topGuard) 624 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw53 : window (topGuard) 636 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw54 : window (topGuard) 648 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw55 : window (topGuard) 660 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw56 : window (topGuard) 672 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw57 : window (topGuard) 684 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw58 : window (topGuard) 696 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw59 : window (topGuard) 708 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw60 : window (topGuard) 720 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw61 : window (topGuard) 732 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw62 : window (topGuard) 744 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw63 : window (topGuard) 756 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw64 : window (topGuard) 768 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw65 : window (topGuard) 780 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw66 : window (topGuard) 792 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw67 : window (topGuard) 804 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw68 : window (topGuard) 816 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw69 : window (topGuard) 828 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw70 : window (topGuard) 840 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw71 : window (topGuard) 852 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw72 : window (topGuard) 864 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw73 : window (topGuard) 876 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw74 : window (topGuard) 888 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw75 : window (topGuard) 900 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw76 : window (topGuard) 912 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw77 : window (topGuard) 924 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw78 : window (topGuard) 936 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw79 : window (topGuard) 948 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw80 : window (topGuard) 960 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw81 : window (topGuard) 972 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw82 : window (topGuard) 984 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw83 : window (topGuard) 996 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw84 : window (topGuard) 1008 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw85 : window (topGuard) 1020 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw86 : window (topGuard) 1032 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw87 : window (topGuard) 1044 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw88 : window (topGuard) 1056 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw89 : window (topGuard) 1068 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw90 : window (topGuard) 1080 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw91 : window (topGuard) 1092 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw92 : window (topGuard) 1104 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw93 : window (topGuard) 1116 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw94 : window (topGuard) 1128 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw95 : window (topGuard) 1140 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw96 : window (topGuard) 1152 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw97 : window (topGuard) 1164 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw98 : window (topGuard) 1176 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw99 : window (topGuard) 1188 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw100 : window (topGuard) 1200 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw101 : window (topGuard) 1212 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw102 : window (topGuard) 1224 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw103 : window (topGuard) 1236 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw104 : window (topGuard) 1248 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw105 : window (topGuard) 1260 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw106 : window (topGuard) 1272 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw107 : window (topGuard) 1284 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw108 : window (topGuard) 1296 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw109 : window (topGuard) 1308 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw110 : window (topGuard) 1320 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw111 : window (topGuard) 1332 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw112 : window (topGuard) 1344 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw113 : window (topGuard) 1356 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw114 : window (topGuard) 1368 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw115 : window (topGuard) 1380 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw116 : window (topGuard) 1392 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw117 : window (topGuard) 1404 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw118 : window (topGuard) 1416 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw119 : window (topGuard) 1428 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw120 : window (topGuard) 1440 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw121 : window (topGuard) 1452 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw122 : window (topGuard) 1464 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw123 : window (topGuard) 1476 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw124 : window (topGuard) 1488 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw125 : window (topGuard) 1500 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw126 : window (topGuard) 1512 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw127 : window (topGuard) 1524 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw128 : window (topGuard) 1536 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw129 : window (topGuard) 1548 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw130 : window (topGuard) 1560 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw131 : window (topGuard) 1572 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw132 : window (topGuard) 1584 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw133 : window (topGuard) 1596 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw134 : window (topGuard) 1608 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw135 : window (topGuard) 1620 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw136 : window (topGuard) 1632 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw137 : window (topGuard) 1644 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw138 : window (topGuard) 1656 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw139 : window (topGuard) 1668 12 = true := by apply window12_of_twelve <;> decide +kernel
  have topw140 : window (topGuard) 1680 12 = true := by apply window12_of_twelve <;> decide +kernel
  exact ⟨topw0, topw1, topw2, topw3, topw4, topw5, topw6, topw7, topw8, topw9, topw10, topw11, topw12, topw13, topw14, topw15, topw16, topw17, topw18, topw19, topw20, topw21, topw22, topw23, topw24, topw25, topw26, topw27, topw28, topw29, topw30, topw31, topw32, topw33, topw34, topw35, topw36, topw37, topw38, topw39, topw40, topw41, topw42, topw43, topw44, topw45, topw46, topw47, topw48, topw49, topw50, topw51, topw52, topw53, topw54, topw55, topw56, topw57, topw58, topw59, topw60, topw61, topw62, topw63, topw64, topw65, topw66, topw67, topw68, topw69, topw70, topw71, topw72, topw73, topw74, topw75, topw76, topw77, topw78, topw79, topw80, topw81, topw82, topw83, topw84, topw85, topw86, topw87, topw88, topw89, topw90, topw91, topw92, topw93, topw94, topw95, topw96, topw97, topw98, topw99, topw100, topw101, topw102, topw103, topw104, topw105, topw106, topw107, topw108, topw109, topw110, topw111, topw112, topw113, topw114, topw115, topw116, topw117, topw118, topw119, topw120, topw121, topw122, topw123, topw124, topw125, topw126, topw127, topw128, topw129, topw130, topw131, topw132, topw133, topw134, topw135, topw136, topw137, topw138, topw139, topw140, trivial⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem top_verified (i : Nat) (h : i < 1681) : topCheck column i = true := by
  have k := windows_at topall (Nat.zero_le i) (show i < 0+141*12 by omega)
  simpa only [topGuard,decide_eq_false (Nat.not_le_of_gt h),Bool.false_or] using k
end E19Star.Data.V2
end

/- V2Closed -/
section
namespace E19Star.Data.V2
open E19Enum

theorem lower_checked {n a : Nat} (hn : n<10) (ha : a<stateCount n) :
    lowerChecker column n a=true := by
  match n with
  | 0 => exact low0_verified a ha
  | 1 => exact low1_verified a ha
  | 2 => exact low2_verified a ha
  | 3 => exact low3_verified a ha
  | 4 => exact low4_verified a ha
  | 5 => exact low5_verified a ha
  | 6 => exact low6_verified a ha
  | 7 => exact low7_verified a ha
  | 8 => exact low8_verified a ha
  | 9 => exact low9_verified a ha
  | n+10 => omega

theorem lower_at {j n a q : Nat} {B : State} (g : GateAt column j q)
    (hn : n<10) (row : (table n)[a]? = some B) (fit : admissible n B q=true) :
    ∃ (p : List Nat) (k : Nat), permutationOK p=true ∧ fixesTail n p=true ∧
      (table (n+1))[k]?=some (smallImage p (extend n B q)) := by
  obtain ⟨bound,_⟩ := Array.getElem?_eq_some_iff.mp row
  have ha : a<stateCount n := by
    simpa only [table,List.size_toArray,List.length_map,List.length_range] using bound
  exact lower_raw_at g hn row (lower_checked hn ha) fit

theorem top_at {a j q : Nat} {B : State} (g : GateAt column j q)
    (row : (table 10)[a]? = some B) (fit : admissible 10 B q=true) :
    ∃ c : PackedChart, Raw.chartCore B c.labels c.colors c.left c.right c.spare=true ∧
      covers (c.left ||| c.right) c.spare q=true := by
  obtain ⟨bound,_⟩ := Array.getElem?_eq_some_iff.mp row
  have ten : stateCount 10 = 1681 := by decide +kernel
  have ha : a<1681 := by
    simpa only [table,List.size_toArray,List.length_map,List.length_range,ten] using bound
  exact topCheck_at g row (top_verified a ha) fit

end E19Star.Data.V2
end

/- StarEdgeBands -/
section
namespace E19Star.EdgeBands
open E19Star

structure Band where
  width : Nat
  word : Nat

def empty : Band := ⟨0,0⟩
def unit : Band := ⟨1,0⟩
def cat (a b : Band) : Band := ⟨a.width+b.width, a.word ||| (b.word <<< a.width)⟩
def tag (i j : Nat) (b : Band) : Band :=
  ⟨b.width, if i = j then 2^b.width-1 else b.word⟩

def rowbit (qs : List Nat) (i k : Nat) : Bool :=
  (qs[k]?.map fun q => q.testBit i).getD false

def Valid (i : Nat) (b : Band) (qs : List Nat) : Prop :=
  b.width = qs.length ∧ ∀ k, b.word.testBit k = rowbit qs i k

theorem empty_ok (i : Nat) : Valid i empty [] := by simp [Valid,empty,rowbit]
theorem unit_ok (i : Nat) : Valid i unit [0] := by
  constructor
  · rfl
  · intro k
    cases k <;> simp [unit,rowbit]

theorem cat_ok {i : Nat} {a b : Band} {xs ys : List Nat}
    (av : Valid i a xs) (bv : Valid i b ys) : Valid i (cat a b) (xs++ys) := by
  constructor
  · simp only [cat,List.length_append,av.1,bv.1]
  · intro k
    simp only [cat,Nat.testBit_or,Nat.testBit_shiftLeft,av.2,bv.2,av.1,rowbit]
    by_cases low : k < xs.length
    · simp [List.getElem?_append_left low, Nat.not_le_of_lt low]
    · have le : xs.length ≤ k := by omega
      simp [List.getElem?_append_right le,List.getElem?_eq_none le,le]

theorem tag_ok {i j : Nat} {a : Band} {xs : List Nat} (av : Valid i a xs) :
    Valid i (tag i j a) (xs.map fun q => q ||| 2^j) := by
  constructor
  · simpa only [tag,List.length_map] using av.1
  · intro k
    simp only [tag,rowbit,List.getElem?_map]
    by_cases same : i = j
    · subst j
      simp only [av.1]
      cases h : xs[k]? with
      | none => simp [List.getElem?_eq_none_iff.mp h]
      | some q =>
        have low := (List.getElem?_eq_some_iff.mp h).1
        simp [low,Nat.testBit_or,Nat.testBit_two_pow_self]
    · rw [if_neg same,av.2]
      unfold rowbit
      cases xs[k]? with
      | none => rfl
      | some q => simp [Nat.testBit_or,Nat.testBit_two_pow_of_ne (Ne.symm same)]

def Same (x : Nat) (a b : List Nat) : Prop :=
  ∀ v ∈ List.range 10, x ≤ v → (v ∈ a ↔ v ∈ b)
instance (x : Nat) (a b : List Nat) : Decidable (Same x a b) := by
  unfold Same
  infer_instance

private theorem ordered : ∀ i ∈ List.range 45, (edge i).1 < (edge i).2 ∧ (edge i).2 < 10 := by
  decide +kernel

private theorem choices_same {x : Nat} {a b : List Nat} (h : Same x a b) :
    choices x a = choices x b := by
  apply List.filter_congr
  intro i hi
  have bounds := ordered i hi
  by_cases atx : (edge i).1 = x
  · have e0 := h (edge i).1 (List.mem_range.mpr (by omega)) (by omega)
    have e1 := h (edge i).2 (List.mem_range.mpr bounds.2) (by omega)
    simp only [e0,e1]
  · simp [atx]

theorem same_enum (f x : Nat) {a b : List Nat} (h : Same x a b) :
    enumerate f x a = enumerate f x b := by
  induction f generalizing x a b with
  | zero => rfl
  | succ f ih =>
    have further : Same (x+1) a b :=
      fun v hv lo => h v hv (Nat.le_trans (Nat.le_succ _) lo)
    have funs : (fun j : Nat => (enumerate f (x+1) ((edge j).2 :: a)).map
          (fun q => q ||| 2^j)) = (fun j : Nat => (enumerate f (x+1) ((edge j).2 :: b)).map
          (fun q => q ||| 2^j)) := by
      funext j
      have more : Same (x+1) ((edge j).2::a) ((edge j).2::b) := by
        intro v hv lo
        simp only [List.mem_cons,further v hv lo]
      rw [ih _ more]
    rw [enumerate,enumerate,choices_same h,ih _ further,funs]

theorem state_cast {i f x : Nat} {a b : List Nat} {v : Band}
    (same : Same x a b) (old : Valid i v (enumerate f x a)) : Valid i v (enumerate f x b) := by
  rw [← same_enum f x same]
  exact old

def branchRows (f x : Nat) (b js : List Nat) : List Nat :=
  js.flatMap fun j => (enumerate f (x+1) ((edge j).2::b)).map fun q => q ||| 2^j

theorem done_ {i f x : Nat} {b : List Nat} : Valid i empty (branchRows f x b []) := empty_ok i

theorem take_ {i f x j : Nat} {bs next js : List Nat} {a b : Band}
    (same : Same (x+1) next ((edge j).2 :: bs))
    (av : Valid i a (enumerate f (x+1) next)) (bv : Valid i b (branchRows f x bs js)) :
    Valid i (cat (tag i j a) b) (branchRows f x bs (j::js)) :=
  cat_ok (tag_ok (state_cast same av)) bv

theorem step_ {i f x : Nat} {bs next js : List Nat} {a b : Band}
    (choices_ok : choices x bs = js) (same : Same (x+1) next bs)
    (av : Valid i a (enumerate f (x+1) next)) (bv : Valid i b (branchRows f x bs js)) :
    Valid i (cat a b) (enumerate (f+1) x bs) := by
  rw [enumerate,choices_ok]
  exact cat_ok (state_cast same av) bv

structure Proof (xs : List Nat) where
  size : Nat
  stream : Nat → Nat
  valid : ∀ i, Valid i ⟨size,stream i⟩ xs

def stop {x : Nat} {bs : List Nat} : Proof (enumerate 0 x bs) :=
  ⟨1,fun _ => 0,unit_ok⟩

def nil_ {f x : Nat} {bs : List Nat} : Proof (branchRows f x bs []) :=
  ⟨0,fun _ => 0,fun _ => done_⟩

def next_ {f x j : Nat} {bs next js : List Nat}
    (child : Proof (enumerate f (x+1) next)) (tail : Proof (branchRows f x bs js))
    (same : Same (x+1) next ((edge j).2 :: bs)) : Proof (branchRows f x bs (j::js)) :=
  ⟨child.size + tail.size, fun i =>
    (if i = j then 2^child.size-1 else child.stream i) ||| (tail.stream i <<< child.size),
   fun i => take_ same (child.valid i) (tail.valid i)⟩

def node {f x : Nat} {bs next js : List Nat} (k : Nat)
    (skip : Proof (enumerate f (x+1) next)) (tail : Proof (branchRows f x bs js))
    (choices_ok : choices x bs = js) (same : Same (x+1) next bs)
    (freeze : skip.size + tail.size = k) : Proof (enumerate (f+1) x bs) :=
  ⟨k,fun i => skip.stream i ||| (tail.stream i <<< skip.size),fun i => by
    rw [← freeze]
    exact step_ choices_ok same (skip.valid i) (tail.valid i)⟩

end E19Star.EdgeBands
end

/- StarEdgeDAG -/
section
namespace E19Star.EdgeDAG
open E19Star E19Star.EdgeBands
private def d0 : Proof (enumerate 0 10 []) :=
  stop

private def d1 : Proof (enumerate 1 9 []) :=
  node (js := []) 1 d0 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d2 : Proof (enumerate 1 9 [9]) :=
  node (js := []) 1 d0 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d3 : Proof (enumerate 2 8 []) :=
  node (js := [44]) 2 d1 (next_ (j := 44) d2 nil_ (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d4 : Proof (enumerate 2 8 [8]) :=
  node (js := []) 1 d1 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d5 : Proof (enumerate 2 8 [9]) :=
  node (js := []) 1 d2 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d6 : Proof (enumerate 3 7 []) :=
  node (js := [42,43]) 4 d3 (next_ (j := 42) d4 (next_ (j := 43) d5 nil_ (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d7 : Proof (enumerate 3 7 [7]) :=
  node (js := []) 2 d3 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d8 : Proof (enumerate 2 8 [8,9]) :=
  node (js := []) 1 d2 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d9 : Proof (enumerate 3 7 [8]) :=
  node (js := [43]) 2 d4 (next_ (j := 43) d8 nil_ (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d10 : Proof (enumerate 3 7 [9]) :=
  node (js := [42]) 2 d5 (next_ (j := 42) d8 nil_ (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d11 : Proof (enumerate 4 6 []) :=
  node (js := [39,40,41]) 10 d6 (next_ (j := 39) d7 (next_ (j := 40) d9 (next_ (j := 41) d10 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d12 : Proof (enumerate 4 6 [6]) :=
  node (js := []) 4 d6 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d13 : Proof (enumerate 3 7 [7,8]) :=
  node (js := []) 1 d4 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d14 : Proof (enumerate 3 7 [7,9]) :=
  node (js := []) 1 d5 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d15 : Proof (enumerate 4 6 [7]) :=
  node (js := [40,41]) 4 d7 (next_ (j := 40) d13 (next_ (j := 41) d14 nil_ (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d16 : Proof (enumerate 3 7 [8,9]) :=
  node (js := []) 1 d8 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d17 : Proof (enumerate 4 6 [8]) :=
  node (js := [39,41]) 4 d9 (next_ (j := 39) d13 (next_ (j := 41) d16 nil_ (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d18 : Proof (enumerate 4 6 [9]) :=
  node (js := [39,40]) 4 d10 (next_ (j := 39) d14 (next_ (j := 40) d16 nil_ (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d19 : Proof (enumerate 5 5 []) :=
  node (js := [35,36,37,38]) 26 d11 (next_ (j := 35) d12 (next_ (j := 36) d15 (next_ (j := 37) d17 (next_ (j := 38) d18 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d20 : Proof (enumerate 5 5 [5]) :=
  node (js := []) 10 d11 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d21 : Proof (enumerate 4 6 [6,7]) :=
  node (js := []) 2 d7 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d22 : Proof (enumerate 4 6 [6,8]) :=
  node (js := []) 2 d9 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d23 : Proof (enumerate 4 6 [6,9]) :=
  node (js := []) 2 d10 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d24 : Proof (enumerate 5 5 [6]) :=
  node (js := [36,37,38]) 10 d12 (next_ (j := 36) d21 (next_ (j := 37) d22 (next_ (j := 38) d23 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d25 : Proof (enumerate 3 7 [7,8,9]) :=
  node (js := []) 1 d8 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d26 : Proof (enumerate 4 6 [7,8]) :=
  node (js := [41]) 2 d13 (next_ (j := 41) d25 nil_ (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d27 : Proof (enumerate 4 6 [7,9]) :=
  node (js := [40]) 2 d14 (next_ (j := 40) d25 nil_ (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d28 : Proof (enumerate 5 5 [7]) :=
  node (js := [35,37,38]) 10 d15 (next_ (j := 35) d21 (next_ (j := 37) d26 (next_ (j := 38) d27 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d29 : Proof (enumerate 4 6 [8,9]) :=
  node (js := [39]) 2 d16 (next_ (j := 39) d25 nil_ (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d30 : Proof (enumerate 5 5 [8]) :=
  node (js := [35,36,38]) 10 d17 (next_ (j := 35) d22 (next_ (j := 36) d26 (next_ (j := 38) d29 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d31 : Proof (enumerate 5 5 [9]) :=
  node (js := [35,36,37]) 10 d18 (next_ (j := 35) d23 (next_ (j := 36) d27 (next_ (j := 37) d29 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d32 : Proof (enumerate 6 4 []) :=
  node (js := [30,31,32,33,34]) 76 d19 (next_ (j := 30) d20 (next_ (j := 31) d24 (next_ (j := 32) d28 (next_ (j := 33) d30 (next_ (j := 34) d31 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d33 : Proof (enumerate 6 4 [4]) :=
  node (js := []) 26 d19 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d34 : Proof (enumerate 5 5 [5,6]) :=
  node (js := []) 4 d12 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d35 : Proof (enumerate 5 5 [5,7]) :=
  node (js := []) 4 d15 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d36 : Proof (enumerate 5 5 [5,8]) :=
  node (js := []) 4 d17 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d37 : Proof (enumerate 5 5 [5,9]) :=
  node (js := []) 4 d18 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d38 : Proof (enumerate 6 4 [5]) :=
  node (js := [31,32,33,34]) 26 d20 (next_ (j := 31) d34 (next_ (j := 32) d35 (next_ (j := 33) d36 (next_ (j := 34) d37 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d39 : Proof (enumerate 4 6 [6,7,8]) :=
  node (js := []) 1 d13 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d40 : Proof (enumerate 4 6 [6,7,9]) :=
  node (js := []) 1 d14 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d41 : Proof (enumerate 5 5 [6,7]) :=
  node (js := [37,38]) 4 d21 (next_ (j := 37) d39 (next_ (j := 38) d40 nil_ (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d42 : Proof (enumerate 4 6 [6,8,9]) :=
  node (js := []) 1 d16 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d43 : Proof (enumerate 5 5 [6,8]) :=
  node (js := [36,38]) 4 d22 (next_ (j := 36) d39 (next_ (j := 38) d42 nil_ (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d44 : Proof (enumerate 5 5 [6,9]) :=
  node (js := [36,37]) 4 d23 (next_ (j := 36) d40 (next_ (j := 37) d42 nil_ (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d45 : Proof (enumerate 6 4 [6]) :=
  node (js := [30,32,33,34]) 26 d24 (next_ (j := 30) d34 (next_ (j := 32) d41 (next_ (j := 33) d43 (next_ (j := 34) d44 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d46 : Proof (enumerate 4 6 [7,8,9]) :=
  node (js := []) 1 d25 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d47 : Proof (enumerate 5 5 [7,8]) :=
  node (js := [35,38]) 4 d26 (next_ (j := 35) d39 (next_ (j := 38) d46 nil_ (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d48 : Proof (enumerate 5 5 [7,9]) :=
  node (js := [35,37]) 4 d27 (next_ (j := 35) d40 (next_ (j := 37) d46 nil_ (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d49 : Proof (enumerate 6 4 [7]) :=
  node (js := [30,31,33,34]) 26 d28 (next_ (j := 30) d35 (next_ (j := 31) d41 (next_ (j := 33) d47 (next_ (j := 34) d48 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d50 : Proof (enumerate 5 5 [8,9]) :=
  node (js := [35,36]) 4 d29 (next_ (j := 35) d42 (next_ (j := 36) d46 nil_ (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d51 : Proof (enumerate 6 4 [8]) :=
  node (js := [30,31,32,34]) 26 d30 (next_ (j := 30) d36 (next_ (j := 31) d43 (next_ (j := 32) d47 (next_ (j := 34) d50 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d52 : Proof (enumerate 6 4 [9]) :=
  node (js := [30,31,32,33]) 26 d31 (next_ (j := 30) d37 (next_ (j := 31) d44 (next_ (j := 32) d48 (next_ (j := 33) d50 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d53 : Proof (enumerate 7 3 []) :=
  node (js := [24,25,26,27,28,29]) 232 d32 (next_ (j := 24) d33 (next_ (j := 25) d38 (next_ (j := 26) d45 (next_ (j := 27) d49 (next_ (j := 28) d51 (next_ (j := 29) d52 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d54 : Proof (enumerate 7 3 [3]) :=
  node (js := []) 76 d32 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d55 : Proof (enumerate 6 4 [4,5]) :=
  node (js := []) 10 d20 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d56 : Proof (enumerate 6 4 [4,6]) :=
  node (js := []) 10 d24 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d57 : Proof (enumerate 6 4 [4,7]) :=
  node (js := []) 10 d28 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d58 : Proof (enumerate 6 4 [4,8]) :=
  node (js := []) 10 d30 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d59 : Proof (enumerate 6 4 [4,9]) :=
  node (js := []) 10 d31 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d60 : Proof (enumerate 7 3 [4]) :=
  node (js := [25,26,27,28,29]) 76 d33 (next_ (j := 25) d55 (next_ (j := 26) d56 (next_ (j := 27) d57 (next_ (j := 28) d58 (next_ (j := 29) d59 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d61 : Proof (enumerate 5 5 [5,6,7]) :=
  node (js := []) 2 d21 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d62 : Proof (enumerate 5 5 [5,6,8]) :=
  node (js := []) 2 d22 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d63 : Proof (enumerate 5 5 [5,6,9]) :=
  node (js := []) 2 d23 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d64 : Proof (enumerate 6 4 [5,6]) :=
  node (js := [32,33,34]) 10 d34 (next_ (j := 32) d61 (next_ (j := 33) d62 (next_ (j := 34) d63 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d65 : Proof (enumerate 5 5 [5,7,8]) :=
  node (js := []) 2 d26 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d66 : Proof (enumerate 5 5 [5,7,9]) :=
  node (js := []) 2 d27 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d67 : Proof (enumerate 6 4 [5,7]) :=
  node (js := [31,33,34]) 10 d35 (next_ (j := 31) d61 (next_ (j := 33) d65 (next_ (j := 34) d66 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d68 : Proof (enumerate 5 5 [5,8,9]) :=
  node (js := []) 2 d29 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d69 : Proof (enumerate 6 4 [5,8]) :=
  node (js := [31,32,34]) 10 d36 (next_ (j := 31) d62 (next_ (j := 32) d65 (next_ (j := 34) d68 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d70 : Proof (enumerate 6 4 [5,9]) :=
  node (js := [31,32,33]) 10 d37 (next_ (j := 31) d63 (next_ (j := 32) d66 (next_ (j := 33) d68 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d71 : Proof (enumerate 7 3 [5]) :=
  node (js := [24,26,27,28,29]) 76 d38 (next_ (j := 24) d55 (next_ (j := 26) d64 (next_ (j := 27) d67 (next_ (j := 28) d69 (next_ (j := 29) d70 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d72 : Proof (enumerate 4 6 [6,7,8,9]) :=
  node (js := []) 1 d25 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d73 : Proof (enumerate 5 5 [6,7,8]) :=
  node (js := [38]) 2 d39 (next_ (j := 38) d72 nil_ (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d74 : Proof (enumerate 5 5 [6,7,9]) :=
  node (js := [37]) 2 d40 (next_ (j := 37) d72 nil_ (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d75 : Proof (enumerate 6 4 [6,7]) :=
  node (js := [30,33,34]) 10 d41 (next_ (j := 30) d61 (next_ (j := 33) d73 (next_ (j := 34) d74 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d76 : Proof (enumerate 5 5 [6,8,9]) :=
  node (js := [36]) 2 d42 (next_ (j := 36) d72 nil_ (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d77 : Proof (enumerate 6 4 [6,8]) :=
  node (js := [30,32,34]) 10 d43 (next_ (j := 30) d62 (next_ (j := 32) d73 (next_ (j := 34) d76 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d78 : Proof (enumerate 6 4 [6,9]) :=
  node (js := [30,32,33]) 10 d44 (next_ (j := 30) d63 (next_ (j := 32) d74 (next_ (j := 33) d76 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d79 : Proof (enumerate 7 3 [6]) :=
  node (js := [24,25,27,28,29]) 76 d45 (next_ (j := 24) d56 (next_ (j := 25) d64 (next_ (j := 27) d75 (next_ (j := 28) d77 (next_ (j := 29) d78 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d80 : Proof (enumerate 5 5 [7,8,9]) :=
  node (js := [35]) 2 d46 (next_ (j := 35) d72 nil_ (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d81 : Proof (enumerate 6 4 [7,8]) :=
  node (js := [30,31,34]) 10 d47 (next_ (j := 30) d65 (next_ (j := 31) d73 (next_ (j := 34) d80 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d82 : Proof (enumerate 6 4 [7,9]) :=
  node (js := [30,31,33]) 10 d48 (next_ (j := 30) d66 (next_ (j := 31) d74 (next_ (j := 33) d80 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d83 : Proof (enumerate 7 3 [7]) :=
  node (js := [24,25,26,28,29]) 76 d49 (next_ (j := 24) d57 (next_ (j := 25) d67 (next_ (j := 26) d75 (next_ (j := 28) d81 (next_ (j := 29) d82 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d84 : Proof (enumerate 6 4 [8,9]) :=
  node (js := [30,31,32]) 10 d50 (next_ (j := 30) d68 (next_ (j := 31) d76 (next_ (j := 32) d80 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d85 : Proof (enumerate 7 3 [8]) :=
  node (js := [24,25,26,27,29]) 76 d51 (next_ (j := 24) d58 (next_ (j := 25) d69 (next_ (j := 26) d77 (next_ (j := 27) d81 (next_ (j := 29) d84 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d86 : Proof (enumerate 7 3 [9]) :=
  node (js := [24,25,26,27,28]) 76 d52 (next_ (j := 24) d59 (next_ (j := 25) d70 (next_ (j := 26) d78 (next_ (j := 27) d82 (next_ (j := 28) d84 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d87 : Proof (enumerate 8 2 []) :=
  node (js := [17,18,19,20,21,22,23]) 764 d53 (next_ (j := 17) d54 (next_ (j := 18) d60 (next_ (j := 19) d71 (next_ (j := 20) d79 (next_ (j := 21) d83 (next_ (j := 22) d85 (next_ (j := 23) d86 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d88 : Proof (enumerate 8 2 [2]) :=
  node (js := []) 232 d53 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d89 : Proof (enumerate 7 3 [3,4]) :=
  node (js := []) 26 d33 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d90 : Proof (enumerate 7 3 [3,5]) :=
  node (js := []) 26 d38 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d91 : Proof (enumerate 7 3 [3,6]) :=
  node (js := []) 26 d45 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d92 : Proof (enumerate 7 3 [3,7]) :=
  node (js := []) 26 d49 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d93 : Proof (enumerate 7 3 [3,8]) :=
  node (js := []) 26 d51 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d94 : Proof (enumerate 7 3 [3,9]) :=
  node (js := []) 26 d52 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d95 : Proof (enumerate 8 2 [3]) :=
  node (js := [18,19,20,21,22,23]) 232 d54 (next_ (j := 18) d89 (next_ (j := 19) d90 (next_ (j := 20) d91 (next_ (j := 21) d92 (next_ (j := 22) d93 (next_ (j := 23) d94 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d96 : Proof (enumerate 6 4 [4,5,6]) :=
  node (js := []) 4 d34 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d97 : Proof (enumerate 6 4 [4,5,7]) :=
  node (js := []) 4 d35 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d98 : Proof (enumerate 6 4 [4,5,8]) :=
  node (js := []) 4 d36 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d99 : Proof (enumerate 6 4 [4,5,9]) :=
  node (js := []) 4 d37 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d100 : Proof (enumerate 7 3 [4,5]) :=
  node (js := [26,27,28,29]) 26 d55 (next_ (j := 26) d96 (next_ (j := 27) d97 (next_ (j := 28) d98 (next_ (j := 29) d99 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d101 : Proof (enumerate 6 4 [4,6,7]) :=
  node (js := []) 4 d41 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d102 : Proof (enumerate 6 4 [4,6,8]) :=
  node (js := []) 4 d43 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d103 : Proof (enumerate 6 4 [4,6,9]) :=
  node (js := []) 4 d44 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d104 : Proof (enumerate 7 3 [4,6]) :=
  node (js := [25,27,28,29]) 26 d56 (next_ (j := 25) d96 (next_ (j := 27) d101 (next_ (j := 28) d102 (next_ (j := 29) d103 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d105 : Proof (enumerate 6 4 [4,7,8]) :=
  node (js := []) 4 d47 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d106 : Proof (enumerate 6 4 [4,7,9]) :=
  node (js := []) 4 d48 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d107 : Proof (enumerate 7 3 [4,7]) :=
  node (js := [25,26,28,29]) 26 d57 (next_ (j := 25) d97 (next_ (j := 26) d101 (next_ (j := 28) d105 (next_ (j := 29) d106 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d108 : Proof (enumerate 6 4 [4,8,9]) :=
  node (js := []) 4 d50 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d109 : Proof (enumerate 7 3 [4,8]) :=
  node (js := [25,26,27,29]) 26 d58 (next_ (j := 25) d98 (next_ (j := 26) d102 (next_ (j := 27) d105 (next_ (j := 29) d108 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d110 : Proof (enumerate 7 3 [4,9]) :=
  node (js := [25,26,27,28]) 26 d59 (next_ (j := 25) d99 (next_ (j := 26) d103 (next_ (j := 27) d106 (next_ (j := 28) d108 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d111 : Proof (enumerate 8 2 [4]) :=
  node (js := [17,19,20,21,22,23]) 232 d60 (next_ (j := 17) d89 (next_ (j := 19) d100 (next_ (j := 20) d104 (next_ (j := 21) d107 (next_ (j := 22) d109 (next_ (j := 23) d110 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d112 : Proof (enumerate 5 5 [5,6,7,8]) :=
  node (js := []) 1 d39 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d113 : Proof (enumerate 5 5 [5,6,7,9]) :=
  node (js := []) 1 d40 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d114 : Proof (enumerate 6 4 [5,6,7]) :=
  node (js := [33,34]) 4 d61 (next_ (j := 33) d112 (next_ (j := 34) d113 nil_ (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d115 : Proof (enumerate 5 5 [5,6,8,9]) :=
  node (js := []) 1 d42 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d116 : Proof (enumerate 6 4 [5,6,8]) :=
  node (js := [32,34]) 4 d62 (next_ (j := 32) d112 (next_ (j := 34) d115 nil_ (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d117 : Proof (enumerate 6 4 [5,6,9]) :=
  node (js := [32,33]) 4 d63 (next_ (j := 32) d113 (next_ (j := 33) d115 nil_ (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d118 : Proof (enumerate 7 3 [5,6]) :=
  node (js := [24,27,28,29]) 26 d64 (next_ (j := 24) d96 (next_ (j := 27) d114 (next_ (j := 28) d116 (next_ (j := 29) d117 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d119 : Proof (enumerate 5 5 [5,7,8,9]) :=
  node (js := []) 1 d46 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d120 : Proof (enumerate 6 4 [5,7,8]) :=
  node (js := [31,34]) 4 d65 (next_ (j := 31) d112 (next_ (j := 34) d119 nil_ (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d121 : Proof (enumerate 6 4 [5,7,9]) :=
  node (js := [31,33]) 4 d66 (next_ (j := 31) d113 (next_ (j := 33) d119 nil_ (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d122 : Proof (enumerate 7 3 [5,7]) :=
  node (js := [24,26,28,29]) 26 d67 (next_ (j := 24) d97 (next_ (j := 26) d114 (next_ (j := 28) d120 (next_ (j := 29) d121 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d123 : Proof (enumerate 6 4 [5,8,9]) :=
  node (js := [31,32]) 4 d68 (next_ (j := 31) d115 (next_ (j := 32) d119 nil_ (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d124 : Proof (enumerate 7 3 [5,8]) :=
  node (js := [24,26,27,29]) 26 d69 (next_ (j := 24) d98 (next_ (j := 26) d116 (next_ (j := 27) d120 (next_ (j := 29) d123 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d125 : Proof (enumerate 7 3 [5,9]) :=
  node (js := [24,26,27,28]) 26 d70 (next_ (j := 24) d99 (next_ (j := 26) d117 (next_ (j := 27) d121 (next_ (j := 28) d123 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d126 : Proof (enumerate 8 2 [5]) :=
  node (js := [17,18,20,21,22,23]) 232 d71 (next_ (j := 17) d90 (next_ (j := 18) d100 (next_ (j := 20) d118 (next_ (j := 21) d122 (next_ (j := 22) d124 (next_ (j := 23) d125 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d127 : Proof (enumerate 5 5 [6,7,8,9]) :=
  node (js := []) 1 d72 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d128 : Proof (enumerate 6 4 [6,7,8]) :=
  node (js := [30,34]) 4 d73 (next_ (j := 30) d112 (next_ (j := 34) d127 nil_ (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d129 : Proof (enumerate 6 4 [6,7,9]) :=
  node (js := [30,33]) 4 d74 (next_ (j := 30) d113 (next_ (j := 33) d127 nil_ (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d130 : Proof (enumerate 7 3 [6,7]) :=
  node (js := [24,25,28,29]) 26 d75 (next_ (j := 24) d101 (next_ (j := 25) d114 (next_ (j := 28) d128 (next_ (j := 29) d129 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d131 : Proof (enumerate 6 4 [6,8,9]) :=
  node (js := [30,32]) 4 d76 (next_ (j := 30) d115 (next_ (j := 32) d127 nil_ (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d132 : Proof (enumerate 7 3 [6,8]) :=
  node (js := [24,25,27,29]) 26 d77 (next_ (j := 24) d102 (next_ (j := 25) d116 (next_ (j := 27) d128 (next_ (j := 29) d131 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d133 : Proof (enumerate 7 3 [6,9]) :=
  node (js := [24,25,27,28]) 26 d78 (next_ (j := 24) d103 (next_ (j := 25) d117 (next_ (j := 27) d129 (next_ (j := 28) d131 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d134 : Proof (enumerate 8 2 [6]) :=
  node (js := [17,18,19,21,22,23]) 232 d79 (next_ (j := 17) d91 (next_ (j := 18) d104 (next_ (j := 19) d118 (next_ (j := 21) d130 (next_ (j := 22) d132 (next_ (j := 23) d133 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d135 : Proof (enumerate 6 4 [7,8,9]) :=
  node (js := [30,31]) 4 d80 (next_ (j := 30) d119 (next_ (j := 31) d127 nil_ (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d136 : Proof (enumerate 7 3 [7,8]) :=
  node (js := [24,25,26,29]) 26 d81 (next_ (j := 24) d105 (next_ (j := 25) d120 (next_ (j := 26) d128 (next_ (j := 29) d135 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d137 : Proof (enumerate 7 3 [7,9]) :=
  node (js := [24,25,26,28]) 26 d82 (next_ (j := 24) d106 (next_ (j := 25) d121 (next_ (j := 26) d129 (next_ (j := 28) d135 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d138 : Proof (enumerate 8 2 [7]) :=
  node (js := [17,18,19,20,22,23]) 232 d83 (next_ (j := 17) d92 (next_ (j := 18) d107 (next_ (j := 19) d122 (next_ (j := 20) d130 (next_ (j := 22) d136 (next_ (j := 23) d137 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d139 : Proof (enumerate 7 3 [8,9]) :=
  node (js := [24,25,26,27]) 26 d84 (next_ (j := 24) d108 (next_ (j := 25) d123 (next_ (j := 26) d131 (next_ (j := 27) d135 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d140 : Proof (enumerate 8 2 [8]) :=
  node (js := [17,18,19,20,21,23]) 232 d85 (next_ (j := 17) d93 (next_ (j := 18) d109 (next_ (j := 19) d124 (next_ (j := 20) d132 (next_ (j := 21) d136 (next_ (j := 23) d139 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d141 : Proof (enumerate 8 2 [9]) :=
  node (js := [17,18,19,20,21,22]) 232 d86 (next_ (j := 17) d94 (next_ (j := 18) d110 (next_ (j := 19) d125 (next_ (j := 20) d133 (next_ (j := 21) d137 (next_ (j := 22) d139 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d142 : Proof (enumerate 9 1 []) :=
  node (js := [9,10,11,12,13,14,15,16]) 2620 d87 (next_ (j := 9) d88 (next_ (j := 10) d95 (next_ (j := 11) d111 (next_ (j := 12) d126 (next_ (j := 13) d134 (next_ (j := 14) d138 (next_ (j := 15) d140 (next_ (j := 16) d141 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d143 : Proof (enumerate 9 1 [1]) :=
  node (js := []) 764 d87 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d144 : Proof (enumerate 8 2 [2,3]) :=
  node (js := []) 76 d54 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d145 : Proof (enumerate 8 2 [2,4]) :=
  node (js := []) 76 d60 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d146 : Proof (enumerate 8 2 [2,5]) :=
  node (js := []) 76 d71 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d147 : Proof (enumerate 8 2 [2,6]) :=
  node (js := []) 76 d79 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d148 : Proof (enumerate 8 2 [2,7]) :=
  node (js := []) 76 d83 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d149 : Proof (enumerate 8 2 [2,8]) :=
  node (js := []) 76 d85 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d150 : Proof (enumerate 8 2 [2,9]) :=
  node (js := []) 76 d86 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d151 : Proof (enumerate 9 1 [2]) :=
  node (js := [10,11,12,13,14,15,16]) 764 d88 (next_ (j := 10) d144 (next_ (j := 11) d145 (next_ (j := 12) d146 (next_ (j := 13) d147 (next_ (j := 14) d148 (next_ (j := 15) d149 (next_ (j := 16) d150 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d152 : Proof (enumerate 7 3 [3,4,5]) :=
  node (js := []) 10 d55 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d153 : Proof (enumerate 7 3 [3,4,6]) :=
  node (js := []) 10 d56 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d154 : Proof (enumerate 7 3 [3,4,7]) :=
  node (js := []) 10 d57 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d155 : Proof (enumerate 7 3 [3,4,8]) :=
  node (js := []) 10 d58 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d156 : Proof (enumerate 7 3 [3,4,9]) :=
  node (js := []) 10 d59 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d157 : Proof (enumerate 8 2 [3,4]) :=
  node (js := [19,20,21,22,23]) 76 d89 (next_ (j := 19) d152 (next_ (j := 20) d153 (next_ (j := 21) d154 (next_ (j := 22) d155 (next_ (j := 23) d156 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d158 : Proof (enumerate 7 3 [3,5,6]) :=
  node (js := []) 10 d64 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d159 : Proof (enumerate 7 3 [3,5,7]) :=
  node (js := []) 10 d67 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d160 : Proof (enumerate 7 3 [3,5,8]) :=
  node (js := []) 10 d69 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d161 : Proof (enumerate 7 3 [3,5,9]) :=
  node (js := []) 10 d70 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d162 : Proof (enumerate 8 2 [3,5]) :=
  node (js := [18,20,21,22,23]) 76 d90 (next_ (j := 18) d152 (next_ (j := 20) d158 (next_ (j := 21) d159 (next_ (j := 22) d160 (next_ (j := 23) d161 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d163 : Proof (enumerate 7 3 [3,6,7]) :=
  node (js := []) 10 d75 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d164 : Proof (enumerate 7 3 [3,6,8]) :=
  node (js := []) 10 d77 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d165 : Proof (enumerate 7 3 [3,6,9]) :=
  node (js := []) 10 d78 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d166 : Proof (enumerate 8 2 [3,6]) :=
  node (js := [18,19,21,22,23]) 76 d91 (next_ (j := 18) d153 (next_ (j := 19) d158 (next_ (j := 21) d163 (next_ (j := 22) d164 (next_ (j := 23) d165 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d167 : Proof (enumerate 7 3 [3,7,8]) :=
  node (js := []) 10 d81 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d168 : Proof (enumerate 7 3 [3,7,9]) :=
  node (js := []) 10 d82 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d169 : Proof (enumerate 8 2 [3,7]) :=
  node (js := [18,19,20,22,23]) 76 d92 (next_ (j := 18) d154 (next_ (j := 19) d159 (next_ (j := 20) d163 (next_ (j := 22) d167 (next_ (j := 23) d168 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d170 : Proof (enumerate 7 3 [3,8,9]) :=
  node (js := []) 10 d84 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d171 : Proof (enumerate 8 2 [3,8]) :=
  node (js := [18,19,20,21,23]) 76 d93 (next_ (j := 18) d155 (next_ (j := 19) d160 (next_ (j := 20) d164 (next_ (j := 21) d167 (next_ (j := 23) d170 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d172 : Proof (enumerate 8 2 [3,9]) :=
  node (js := [18,19,20,21,22]) 76 d94 (next_ (j := 18) d156 (next_ (j := 19) d161 (next_ (j := 20) d165 (next_ (j := 21) d168 (next_ (j := 22) d170 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d173 : Proof (enumerate 9 1 [3]) :=
  node (js := [9,11,12,13,14,15,16]) 764 d95 (next_ (j := 9) d144 (next_ (j := 11) d157 (next_ (j := 12) d162 (next_ (j := 13) d166 (next_ (j := 14) d169 (next_ (j := 15) d171 (next_ (j := 16) d172 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d174 : Proof (enumerate 6 4 [4,5,6,7]) :=
  node (js := []) 2 d61 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d175 : Proof (enumerate 6 4 [4,5,6,8]) :=
  node (js := []) 2 d62 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d176 : Proof (enumerate 6 4 [4,5,6,9]) :=
  node (js := []) 2 d63 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d177 : Proof (enumerate 7 3 [4,5,6]) :=
  node (js := [27,28,29]) 10 d96 (next_ (j := 27) d174 (next_ (j := 28) d175 (next_ (j := 29) d176 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d178 : Proof (enumerate 6 4 [4,5,7,8]) :=
  node (js := []) 2 d65 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d179 : Proof (enumerate 6 4 [4,5,7,9]) :=
  node (js := []) 2 d66 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d180 : Proof (enumerate 7 3 [4,5,7]) :=
  node (js := [26,28,29]) 10 d97 (next_ (j := 26) d174 (next_ (j := 28) d178 (next_ (j := 29) d179 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d181 : Proof (enumerate 6 4 [4,5,8,9]) :=
  node (js := []) 2 d68 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d182 : Proof (enumerate 7 3 [4,5,8]) :=
  node (js := [26,27,29]) 10 d98 (next_ (j := 26) d175 (next_ (j := 27) d178 (next_ (j := 29) d181 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d183 : Proof (enumerate 7 3 [4,5,9]) :=
  node (js := [26,27,28]) 10 d99 (next_ (j := 26) d176 (next_ (j := 27) d179 (next_ (j := 28) d181 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d184 : Proof (enumerate 8 2 [4,5]) :=
  node (js := [17,20,21,22,23]) 76 d100 (next_ (j := 17) d152 (next_ (j := 20) d177 (next_ (j := 21) d180 (next_ (j := 22) d182 (next_ (j := 23) d183 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d185 : Proof (enumerate 6 4 [4,6,7,8]) :=
  node (js := []) 2 d73 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d186 : Proof (enumerate 6 4 [4,6,7,9]) :=
  node (js := []) 2 d74 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d187 : Proof (enumerate 7 3 [4,6,7]) :=
  node (js := [25,28,29]) 10 d101 (next_ (j := 25) d174 (next_ (j := 28) d185 (next_ (j := 29) d186 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d188 : Proof (enumerate 6 4 [4,6,8,9]) :=
  node (js := []) 2 d76 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d189 : Proof (enumerate 7 3 [4,6,8]) :=
  node (js := [25,27,29]) 10 d102 (next_ (j := 25) d175 (next_ (j := 27) d185 (next_ (j := 29) d188 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d190 : Proof (enumerate 7 3 [4,6,9]) :=
  node (js := [25,27,28]) 10 d103 (next_ (j := 25) d176 (next_ (j := 27) d186 (next_ (j := 28) d188 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d191 : Proof (enumerate 8 2 [4,6]) :=
  node (js := [17,19,21,22,23]) 76 d104 (next_ (j := 17) d153 (next_ (j := 19) d177 (next_ (j := 21) d187 (next_ (j := 22) d189 (next_ (j := 23) d190 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d192 : Proof (enumerate 6 4 [4,7,8,9]) :=
  node (js := []) 2 d80 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d193 : Proof (enumerate 7 3 [4,7,8]) :=
  node (js := [25,26,29]) 10 d105 (next_ (j := 25) d178 (next_ (j := 26) d185 (next_ (j := 29) d192 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d194 : Proof (enumerate 7 3 [4,7,9]) :=
  node (js := [25,26,28]) 10 d106 (next_ (j := 25) d179 (next_ (j := 26) d186 (next_ (j := 28) d192 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d195 : Proof (enumerate 8 2 [4,7]) :=
  node (js := [17,19,20,22,23]) 76 d107 (next_ (j := 17) d154 (next_ (j := 19) d180 (next_ (j := 20) d187 (next_ (j := 22) d193 (next_ (j := 23) d194 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d196 : Proof (enumerate 7 3 [4,8,9]) :=
  node (js := [25,26,27]) 10 d108 (next_ (j := 25) d181 (next_ (j := 26) d188 (next_ (j := 27) d192 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d197 : Proof (enumerate 8 2 [4,8]) :=
  node (js := [17,19,20,21,23]) 76 d109 (next_ (j := 17) d155 (next_ (j := 19) d182 (next_ (j := 20) d189 (next_ (j := 21) d193 (next_ (j := 23) d196 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d198 : Proof (enumerate 8 2 [4,9]) :=
  node (js := [17,19,20,21,22]) 76 d110 (next_ (j := 17) d156 (next_ (j := 19) d183 (next_ (j := 20) d190 (next_ (j := 21) d194 (next_ (j := 22) d196 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d199 : Proof (enumerate 9 1 [4]) :=
  node (js := [9,10,12,13,14,15,16]) 764 d111 (next_ (j := 9) d145 (next_ (j := 10) d157 (next_ (j := 12) d184 (next_ (j := 13) d191 (next_ (j := 14) d195 (next_ (j := 15) d197 (next_ (j := 16) d198 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d200 : Proof (enumerate 5 5 [5,6,7,8,9]) :=
  node (js := []) 1 d72 nil_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d201 : Proof (enumerate 6 4 [5,6,7,8]) :=
  node (js := [34]) 2 d112 (next_ (j := 34) d200 nil_ (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d202 : Proof (enumerate 6 4 [5,6,7,9]) :=
  node (js := [33]) 2 d113 (next_ (j := 33) d200 nil_ (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d203 : Proof (enumerate 7 3 [5,6,7]) :=
  node (js := [24,28,29]) 10 d114 (next_ (j := 24) d174 (next_ (j := 28) d201 (next_ (j := 29) d202 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d204 : Proof (enumerate 6 4 [5,6,8,9]) :=
  node (js := [32]) 2 d115 (next_ (j := 32) d200 nil_ (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d205 : Proof (enumerate 7 3 [5,6,8]) :=
  node (js := [24,27,29]) 10 d116 (next_ (j := 24) d175 (next_ (j := 27) d201 (next_ (j := 29) d204 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d206 : Proof (enumerate 7 3 [5,6,9]) :=
  node (js := [24,27,28]) 10 d117 (next_ (j := 24) d176 (next_ (j := 27) d202 (next_ (j := 28) d204 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d207 : Proof (enumerate 8 2 [5,6]) :=
  node (js := [17,18,21,22,23]) 76 d118 (next_ (j := 17) d158 (next_ (j := 18) d177 (next_ (j := 21) d203 (next_ (j := 22) d205 (next_ (j := 23) d206 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d208 : Proof (enumerate 6 4 [5,7,8,9]) :=
  node (js := [31]) 2 d119 (next_ (j := 31) d200 nil_ (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d209 : Proof (enumerate 7 3 [5,7,8]) :=
  node (js := [24,26,29]) 10 d120 (next_ (j := 24) d178 (next_ (j := 26) d201 (next_ (j := 29) d208 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d210 : Proof (enumerate 7 3 [5,7,9]) :=
  node (js := [24,26,28]) 10 d121 (next_ (j := 24) d179 (next_ (j := 26) d202 (next_ (j := 28) d208 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d211 : Proof (enumerate 8 2 [5,7]) :=
  node (js := [17,18,20,22,23]) 76 d122 (next_ (j := 17) d159 (next_ (j := 18) d180 (next_ (j := 20) d203 (next_ (j := 22) d209 (next_ (j := 23) d210 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d212 : Proof (enumerate 7 3 [5,8,9]) :=
  node (js := [24,26,27]) 10 d123 (next_ (j := 24) d181 (next_ (j := 26) d204 (next_ (j := 27) d208 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d213 : Proof (enumerate 8 2 [5,8]) :=
  node (js := [17,18,20,21,23]) 76 d124 (next_ (j := 17) d160 (next_ (j := 18) d182 (next_ (j := 20) d205 (next_ (j := 21) d209 (next_ (j := 23) d212 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d214 : Proof (enumerate 8 2 [5,9]) :=
  node (js := [17,18,20,21,22]) 76 d125 (next_ (j := 17) d161 (next_ (j := 18) d183 (next_ (j := 20) d206 (next_ (j := 21) d210 (next_ (j := 22) d212 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d215 : Proof (enumerate 9 1 [5]) :=
  node (js := [9,10,11,13,14,15,16]) 764 d126 (next_ (j := 9) d146 (next_ (j := 10) d162 (next_ (j := 11) d184 (next_ (j := 13) d207 (next_ (j := 14) d211 (next_ (j := 15) d213 (next_ (j := 16) d214 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d216 : Proof (enumerate 6 4 [6,7,8,9]) :=
  node (js := [30]) 2 d127 (next_ (j := 30) d200 nil_ (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d217 : Proof (enumerate 7 3 [6,7,8]) :=
  node (js := [24,25,29]) 10 d128 (next_ (j := 24) d185 (next_ (j := 25) d201 (next_ (j := 29) d216 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d218 : Proof (enumerate 7 3 [6,7,9]) :=
  node (js := [24,25,28]) 10 d129 (next_ (j := 24) d186 (next_ (j := 25) d202 (next_ (j := 28) d216 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d219 : Proof (enumerate 8 2 [6,7]) :=
  node (js := [17,18,19,22,23]) 76 d130 (next_ (j := 17) d163 (next_ (j := 18) d187 (next_ (j := 19) d203 (next_ (j := 22) d217 (next_ (j := 23) d218 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d220 : Proof (enumerate 7 3 [6,8,9]) :=
  node (js := [24,25,27]) 10 d131 (next_ (j := 24) d188 (next_ (j := 25) d204 (next_ (j := 27) d216 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d221 : Proof (enumerate 8 2 [6,8]) :=
  node (js := [17,18,19,21,23]) 76 d132 (next_ (j := 17) d164 (next_ (j := 18) d189 (next_ (j := 19) d205 (next_ (j := 21) d217 (next_ (j := 23) d220 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d222 : Proof (enumerate 8 2 [6,9]) :=
  node (js := [17,18,19,21,22]) 76 d133 (next_ (j := 17) d165 (next_ (j := 18) d190 (next_ (j := 19) d206 (next_ (j := 21) d218 (next_ (j := 22) d220 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d223 : Proof (enumerate 9 1 [6]) :=
  node (js := [9,10,11,12,14,15,16]) 764 d134 (next_ (j := 9) d147 (next_ (j := 10) d166 (next_ (j := 11) d191 (next_ (j := 12) d207 (next_ (j := 14) d219 (next_ (j := 15) d221 (next_ (j := 16) d222 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d224 : Proof (enumerate 7 3 [7,8,9]) :=
  node (js := [24,25,26]) 10 d135 (next_ (j := 24) d192 (next_ (j := 25) d208 (next_ (j := 26) d216 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d225 : Proof (enumerate 8 2 [7,8]) :=
  node (js := [17,18,19,20,23]) 76 d136 (next_ (j := 17) d167 (next_ (j := 18) d193 (next_ (j := 19) d209 (next_ (j := 20) d217 (next_ (j := 23) d224 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d226 : Proof (enumerate 8 2 [7,9]) :=
  node (js := [17,18,19,20,22]) 76 d137 (next_ (j := 17) d168 (next_ (j := 18) d194 (next_ (j := 19) d210 (next_ (j := 20) d218 (next_ (j := 22) d224 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d227 : Proof (enumerate 9 1 [7]) :=
  node (js := [9,10,11,12,13,15,16]) 764 d138 (next_ (j := 9) d148 (next_ (j := 10) d169 (next_ (j := 11) d195 (next_ (j := 12) d211 (next_ (j := 13) d219 (next_ (j := 15) d225 (next_ (j := 16) d226 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d228 : Proof (enumerate 8 2 [8,9]) :=
  node (js := [17,18,19,20,21]) 76 d139 (next_ (j := 17) d170 (next_ (j := 18) d196 (next_ (j := 19) d212 (next_ (j := 20) d220 (next_ (j := 21) d224 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d229 : Proof (enumerate 9 1 [8]) :=
  node (js := [9,10,11,12,13,14,16]) 764 d140 (next_ (j := 9) d149 (next_ (j := 10) d171 (next_ (j := 11) d197 (next_ (j := 12) d213 (next_ (j := 13) d221 (next_ (j := 14) d225 (next_ (j := 16) d228 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d230 : Proof (enumerate 9 1 [9]) :=
  node (js := [9,10,11,12,13,14,15]) 764 d141 (next_ (j := 9) d150 (next_ (j := 10) d172 (next_ (j := 11) d198 (next_ (j := 12) d214 (next_ (j := 13) d222 (next_ (j := 14) d226 (next_ (j := 15) d228 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def d231 : Proof (enumerate 10 0 []) :=
  node (js := [0,1,2,3,4,5,6,7,8]) 9496 d142 (next_ (j := 0) d143 (next_ (j := 1) d151 (next_ (j := 2) d173 (next_ (j := 3) d199 (next_ (j := 4) d215 (next_ (j := 5) d223 (next_ (j := 6) d227 (next_ (j := 7) d229 (next_ (j := 8) d230 nil_ (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def table : Proof matchings := d231

end E19Star.EdgeDAG
end

/- StarEdgeProof -/
section
namespace E19Star


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem allEdge (i : Nat) (small : i < 45) : EdgeDAG.table.stream i = column i := by
  match i with
  | 0 => decide +kernel
  | 1 => decide +kernel
  | 2 => decide +kernel
  | 3 => decide +kernel
  | 4 => decide +kernel
  | 5 => decide +kernel
  | 6 => decide +kernel
  | 7 => decide +kernel
  | 8 => decide +kernel
  | 9 => decide +kernel
  | 10 => decide +kernel
  | 11 => decide +kernel
  | 12 => decide +kernel
  | 13 => decide +kernel
  | 14 => decide +kernel
  | 15 => decide +kernel
  | 16 => decide +kernel
  | 17 => decide +kernel
  | 18 => decide +kernel
  | 19 => decide +kernel
  | 20 => decide +kernel
  | 21 => decide +kernel
  | 22 => decide +kernel
  | 23 => decide +kernel
  | 24 => decide +kernel
  | 25 => decide +kernel
  | 26 => decide +kernel
  | 27 => decide +kernel
  | 28 => decide +kernel
  | 29 => decide +kernel
  | 30 => decide +kernel
  | 31 => decide +kernel
  | 32 => decide +kernel
  | 33 => decide +kernel
  | 34 => decide +kernel
  | 35 => decide +kernel
  | 36 => decide +kernel
  | 37 => decide +kernel
  | 38 => decide +kernel
  | 39 => decide +kernel
  | 40 => decide +kernel
  | 41 => decide +kernel
  | 42 => decide +kernel
  | 43 => decide +kernel
  | 44 => decide +kernel
  | n+45 => omega

theorem structural_count : matchings.length = 9496 := (EdgeDAG.table.valid 0).1.symm

theorem slotEdge_at {j q i : Nat} (h : matchings[j]? = some q) (hi : i < 45) :
    (column i).testBit j = q.testBit i := by
  rw [← allEdge i hi]
  have bit := (EdgeDAG.table.valid i).2 j
  simpa [EdgeBands.rowbit,h] using bit

end E19Star
end

/- StarColumnScan -/
section
namespace E19Star

def slot (q i : Nat) : Bool :=
  if i < 45 then q.testBit i
  else if i < 55 then matchedAt q (i-45)
  else decide ((pairsOf q).length = i-55)

private def endpoints : List Nat → Nat
  | [] => 0
  | i::is => 2^(edge i).1 ||| (2^(edge i).2 ||| endpoints is)

private theorem endpoints_bit (is : List Nat) (v : Nat) :
    (endpoints is).testBit v = is.any (fun i => (edge i).1 == v || (edge i).2 == v) := by
  induction is with
  | nil => simp [endpoints]
  | cons a as ih =>
    simp [endpoints,Nat.testBit_or,Nat.testBit_two_pow,ih,Bool.or_assoc,Bool.beq_eq_decide_eq]

private def quick (q ends len i : Nat) : Bool :=
  if i < 45 then q.testBit i
  else if i < 55 then ends.testBit (i-45)
  else decide (len = i-55)

def rowAgrees (j q : Nat) : Bool :=
  let ps := pairsOf q
  let ends := endpoints ps
  let len := ps.length
  (List.range 61).all (fun i => columnBit i j == quick q ends len i)

def scanRows (chosen : Nat) : Nat → List Nat → Option Nat
  | start, [] => some start
  | start, q :: qs => if rowAgrees start (q ||| chosen) then scanRows chosen (start+1) qs else none

theorem scanned_at {chosen start finish j q : Nat} {qs : List Nat}
    (ok : scanRows chosen start qs = some finish) (h : qs[j]? = some q) :
    rowAgrees (start+j) (q ||| chosen) = true := by
  induction qs generalizing j start with
  | nil => simp at h
  | cons a as ih =>
    simp only [scanRows] at ok
    split at ok
    next yes =>
      cases j with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at h; simpa [h] using yes
      | succ j => simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih ok h
    next => contradiction

theorem scan_size {chosen start finish : Nat} {xs : List Nat}
    (ok : scanRows chosen start xs = some finish) : finish = start + xs.length := by
  induction xs generalizing start with
  | nil => simpa only [scanRows,Option.some.injEq,List.length_nil,Nat.add_zero,eq_comm] using ok
  | cons a xs ih =>
    simp only [scanRows] at ok
    split at ok
    next _ =>
      have h := ih ok
      simp only [List.length_cons]
      omega
    next => contradiction

private theorem scan_append (p s : Nat) (a b : List Nat) :
    scanRows p s (a ++ b) = (scanRows p s a).bind (fun n => scanRows p n b) := by
  induction a generalizing s with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.cons_append,scanRows]
    split
    · exact ih _
    · rfl

private theorem scan_inject (p s j : Nat) (qs : List Nat) :
    scanRows p s (qs.map fun q => q ||| 2^j) = scanRows (2^j ||| p) s qs := by
  induction qs generalizing s with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.map_cons,scanRows,Nat.or_assoc]
    split
    · exact ih _
    · rfl

def scanBranches (fuel x : Nat) (blocked : List Nat) (p : Nat) : List Nat → Nat → Option Nat
  | [], start => some start
  | j::js, start =>
    (scanRows (2^j ||| p) start (enumerate fuel (x+1) ((edge j).2 :: blocked))).bind
      (fun k => scanBranches fuel x blocked p js k)

private theorem scan_flat (fuel x : Nat) (bs : List Nat) (p : Nat) (js : List Nat) (s : Nat) :
    scanRows p s (js.flatMap (fun j => (enumerate fuel (x+1) ((edge j).2 :: bs)).map
      (fun q => q ||| 2^j))) = scanBranches fuel x bs p js s := by
  induction js generalizing s with
  | nil => rfl
  | cons j js ih =>
    simp only [List.flatMap_cons, scan_append,scan_inject,scanBranches]
    cases scanRows (2^j ||| p) s (enumerate fuel (x+1) ((edge j).2 :: bs)) with
    | none => rfl
    | some k => exact ih k

theorem scan_step (fuel x : Nat) (bs : List Nat) (p start : Nat) :
    scanRows p start (enumerate (fuel+1) x bs) =
      (scanRows p start (enumerate fuel (x+1) bs)).bind
        (fun done_ => scanBranches fuel x bs p (choices x bs) done_) := by
  rw [enumerate,scan_append]
  cases scanRows p start (enumerate fuel (x+1) bs) with
  | none => rfl
  | some k => exact scan_flat fuel x bs p (choices x bs) k

def BranchProof (fuel x : Nat) (bs : List Nat) (p : Nat) : List Nat → Nat → Nat → Prop
  | [], start, finish => start = finish
  | j::js, start, finish =>
    ∃ mid, scanRows (2^j ||| p) start (enumerate fuel (x+1) ((edge j).2 :: bs)) = some mid ∧
      BranchProof fuel x bs p js mid finish

theorem branch_nil {f x p a : Nat} {bs : List Nat} : BranchProof f x bs p [] a a := rfl

theorem branch_cons {f x j p a b z y word : Nat} {bs js : List Nat}
    (ey : (edge j).2 = y) (ew : 2^j ||| p = word)
    (first : scanRows word a (enumerate f (x+1) (y::bs)) = some b)
    (tail : BranchProof f x bs p js b z) : BranchProof f x bs p (j::js) a z :=
  ⟨b, by rw [ey,ew]; exact first,tail⟩

private theorem branches_done (f x p : Nat) (bs js : List Nat) {a z : Nat}
    (ok : BranchProof f x bs p js a z) : scanBranches f x bs p js a = some z := by
  induction js generalizing a with
  | nil => exact congrArg some ok
  | cons j js ih =>
    obtain ⟨b,first,tail⟩ := ok
    change (scanRows _ _ _).bind _ = _
    rw [first]
    exact ih tail

theorem scan_node {f x p a b z : Nat} {bs js : List Nat}
    (choices_ok : choices x bs = js) (skip : scanRows p a (enumerate f (x+1) bs) = some b)
    (sub : BranchProof f x bs p js b z) : scanRows p a (enumerate (f+1) x bs) = some z := by
  rw [scan_step,skip,choices_ok]
  exact branches_done _ _ _ _ _ sub

theorem column_at_of_scan (ok : scanRows 0 0 matchings = some 9496)
    {j q i : Nat} (h : matchings[j]? = some q) (hi : i < 61) :
    (column i).testBit j = slot q i := by
  have r := scanned_at ok h
  simp only [Nat.zero_add,Nat.or_zero] at r
  have bit := eq_of_beq (List.all_eq_true.mp r i (List.mem_range.mpr hi))
  rw [column_bit]
  simpa only [quick,slot,endpoints_bit,matchedAt] using bit

end E19Star
end

/- StarDerivedMain -/
section
namespace E19Star.Derived

def vertices (col : Nat → Nat) (x : Nat) : Nat :=
  foldOr (fun i => if (edge i).1 == x || (edge i).2 == x then col i else 0) (List.range 45)

private theorem vertices_at {col : Nat → Nat} {q j x : Nat}
    (good : ∀ i < 45, (col i).testBit j = q.testBit i) :
    (vertices col x).testBit j = matchedAt q x := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro bit
    obtain ⟨i,r,h⟩ := foldOr_bit.mp bit
    have hi := List.mem_range.mp r
    cases e : ((edge i).1 == x || (edge i).2 == x) with
    | false => simp [e] at h
    | true =>
      have qi : q.testBit i = true := by simpa only [e,if_true,good i hi] using h
      exact List.any_eq_true.mpr ⟨i,List.mem_filter.mpr ⟨r,qi⟩,e⟩
  · intro hit
    obtain ⟨i,ms,ends⟩ := List.any_eq_true.mp hit
    obtain ⟨ri,qi⟩ := List.mem_filter.mp ms
    exact foldOr_bit.mpr ⟨i,ri,by simp [ends,good i (List.mem_range.mp ri),qi]⟩

def readCount (v : Array Nat) (k : Nat) : Nat := v[k]?.getD 0

def advance (full e : Nat) (old : Array Nat) : Array Nat :=
  Array.ofFn fun k : Fin 6 =>
    (readCount old k.val &&& (full ^^^ e)) |||
      (if k.val=0 then 0 else readCount old (k.val-1) &&& e)

def countPlane (full : Nat) (col : Nat → Nat) : List Nat → Array Nat
  | [] => #[full,0,0,0,0,0]
  | i::is => advance full (col i) (countPlane full col is)

private theorem read_advance {full e k : Nat} (old : Array Nat) (hk : k < 6) :
    readCount (advance full e old) k =
      (readCount old k &&& (full ^^^ e)) |||
        (if k=0 then 0 else readCount old (k-1) &&& e) := by
  simp [readCount,advance,hk]

private theorem count_at {full j q : Nat} {col : Nat → Nat} (live : full.testBit j = true)
    (is : List Nat) (bits : ∀ i ∈ is, (col i).testBit j = q.testBit i) (k : Nat) (hk : k < 6) :
    (readCount (countPlane full col is) k).testBit j =
      decide ((is.filter (fun i => q.testBit i)).length = k) := by
  induction is generalizing k with
  | nil =>
    match k with
    | 0 => exact live
    | 1 | 2 | 3 | 4 | 5 => exact Nat.zero_testBit j
    | k+6 => omega
  | cons i is ih =>
    have head := bits i (by simp)
    have tail := ih (fun u h => bits u (List.mem_cons_of_mem i h))
    rw [countPlane,read_advance _ hk,Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,live,head,tail k hk]
    cases picked : q.testBit i with
    | false =>
      by_cases zero : k = 0
      · simp [zero,picked]
      · simp [zero,Nat.testBit_and,head,picked]
    | true =>
      by_cases zero : k = 0
      · simp [zero,picked]
      · have small : k-1 < 6 := by omega
        simp only [if_neg zero,Nat.testBit_and,head,picked,tail (k-1) small]
        simp [picked]
        omega

def expected (full : Nat) (col : Nat → Nat) (i : Nat) : Nat :=
  if i < 55 then vertices col (i-45)
  else readCount (countPlane full col (List.range 45)) (i-55)

theorem semantic {full q j i : Nat} {col : Nat → Nat}
    (live : full.testBit j = true) (good : ∀ e < 45, (col e).testBit j = q.testBit e)
    (lo : 45 ≤ i) (hi : i < 61) :
    (expected full col i).testBit j = slot q i := by
  by_cases v : i < 55
  · simpa only [expected,if_pos v,slot,if_neg (Nat.not_lt_of_ge lo)] using
      (vertices_at (x := i-45) good)
  · have le : i-55 < 6 := by omega
    rw [expected,if_neg v,slot,if_neg (Nat.not_lt_of_ge lo),if_neg v]
    have h := count_at (q := q) live (List.range 45) (fun e m => good e (List.mem_range.mp m)) (i-55) le
    rw [h]
    apply Bool.eq_iff_iff.mpr
    constructor <;> intro eqn <;> exact decide_eq_true (of_decide_eq_true eqn)


end E19Star.Derived
end

/- StarDerivedBlocks -/
section
namespace E19Star.Derived

def blockFull (b : Nat) : Nat := (1 <<< (min 48 (9496-48*b))) - 1

def localColumns (b : Nat) : Nat → Nat := fun i => wordAt i b

def localOK (b : Nat) : Bool :=
  let col := localColumns b
  let v := countPlane (blockFull b) col (List.range 45)
  (List.range 10).all (fun x => vertices col x == col (45+x)) &&
    (List.range 6).all (fun k => readCount v k == col (55+k))

theorem localOK_at {b i : Nat} (hb : localOK b = true) (lo : 45 ≤ i) (hi : i < 61) :
    expected (blockFull b) (localColumns b) i = wordAt i b := by
  obtain ⟨v,c⟩ := Bool.and_eq_true_iff.mp hb
  by_cases vi : i < 55
  · have h := eq_of_beq (List.all_eq_true.mp v (i-45) (List.mem_range.mpr (show i-45<10 by omega)))
    have nu : 45+(i-45)=i := by omega
    exact (if_pos vi).trans (by simpa only [nu,localColumns] using h)
  · have h := eq_of_beq (List.all_eq_true.mp c (i-55) (List.mem_range.mpr (show i-55<6 by omega)))
    have nu : 55+(i-55)=i := by omega
    exact (if_neg vi).trans (by simpa only [nu,localColumns] using h)

theorem full_bit (n i : Nat) (h : i < n) : ((1 <<< n) - 1 : Nat).testBit i = true := by
  rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one]
  exact decide_eq_true h

theorem block_full {j : Nat} (h : j < 9496) : (blockFull (j/48)).testBit (j%48) = true := by
  apply full_bit
  omega

theorem column_after_local {j q i : Nat} (jb : j < 9496)
    (ok : localOK (j/48) = true) (edges : ∀ e < 45, (column e).testBit j = q.testBit e)
    (hi : i < 61) : (column i).testBit j = slot q i := by
  by_cases lo : i < 45
  · exact (edges i lo).trans (by simp only [slot,if_pos lo])
  have limb (k : Nat) (hk : k < 61) : (wordAt k (j/48)).testBit (j%48) = (column k).testBit j := by
    rw [column_bit]
    simp only [columnBit,if_pos (show k < 61 ∧ j < 9504 from ⟨hk,by omega⟩)]
  rw [← limb i hi,← localOK_at ok (Nat.le_of_not_lt lo) hi]
  apply semantic (block_full jb) _ (Nat.le_of_not_lt lo) hi
  intro e he
  exact (limb e (show e<61 by omega)).trans (edges e he)

end E19Star.Derived
end

/- StarDerivedColumns -/
section
namespace E19Star.Derived
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def chunk (i : Nat) : Bool := (List.range 6).all (fun k => localOK (6*i+k))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def segments : Nat → Nat → Prop
  | 0, _ => True
  | n+1, i => chunk i = true ∧ segments n (i+1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem segment_at {n base i : Nat} (h : segments n base) (low : base ≤ i)
    (hi : i < base+n) : chunk i = true := by
  induction n generalizing base with
  | zero => omega
  | succ n ih =>
    by_cases e : i=base
    · exact e ▸ h.1
    · exact ih h.2 (by omega) (by omega)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem allSegments : segments 33 0 := by
  have c0 : chunk 0 = true := by decide +kernel
  have c1 : chunk 1 = true := by decide +kernel
  have c2 : chunk 2 = true := by decide +kernel
  have c3 : chunk 3 = true := by decide +kernel
  have c4 : chunk 4 = true := by decide +kernel
  have c5 : chunk 5 = true := by decide +kernel
  have c6 : chunk 6 = true := by decide +kernel
  have c7 : chunk 7 = true := by decide +kernel
  have c8 : chunk 8 = true := by decide +kernel
  have c9 : chunk 9 = true := by decide +kernel
  have c10 : chunk 10 = true := by decide +kernel
  have c11 : chunk 11 = true := by decide +kernel
  have c12 : chunk 12 = true := by decide +kernel
  have c13 : chunk 13 = true := by decide +kernel
  have c14 : chunk 14 = true := by decide +kernel
  have c15 : chunk 15 = true := by decide +kernel
  have c16 : chunk 16 = true := by decide +kernel
  have c17 : chunk 17 = true := by decide +kernel
  have c18 : chunk 18 = true := by decide +kernel
  have c19 : chunk 19 = true := by decide +kernel
  have c20 : chunk 20 = true := by decide +kernel
  have c21 : chunk 21 = true := by decide +kernel
  have c22 : chunk 22 = true := by decide +kernel
  have c23 : chunk 23 = true := by decide +kernel
  have c24 : chunk 24 = true := by decide +kernel
  have c25 : chunk 25 = true := by decide +kernel
  have c26 : chunk 26 = true := by decide +kernel
  have c27 : chunk 27 = true := by decide +kernel
  have c28 : chunk 28 = true := by decide +kernel
  have c29 : chunk 29 = true := by decide +kernel
  have c30 : chunk 30 = true := by decide +kernel
  have c31 : chunk 31 = true := by decide +kernel
  have c32 : chunk 32 = true := by decide +kernel
  exact ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, c32, trivial⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allLocal (b : Nat) (hb : b < 198) : localOK b = true := by
  have h := segment_at allSegments (Nat.zero_le (b/6)) (show b/6 < 0+33 by omega)
  have h' := List.all_eq_true.mp h (b%6) (List.mem_range.mpr (by omega))
  have eq : 6*(b/6)+b%6 = b := by omega
  simpa only [eq] using h'
end E19Star.Derived

namespace E19Star
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem column_after_edges {j q i : Nat} (jl : j < 9496)
    (edgeCorrect : ∀ e < 45, (column e).testBit j = q.testBit e) (hi : i < 61) :
    (column i).testBit j = slot q i :=
  Derived.column_after_local jl (Derived.allLocal (j/48) (by omega)) edgeCorrect hi
end E19Star
end

/- StarStructuralColumns -/
section
namespace E19Star

theorem matching_count : matchings.length = 9496 := structural_count

theorem column_at {j q i : Nat} (row : matchings[j]? = some q) (hi : i < 61) :
    (column i).testBit j = slot q i := by
  have inRange : j < matchings.length := (List.getElem?_eq_some_iff.mp row).1
  apply column_after_edges (by simpa only [structural_count] using inRange) _ hi
  intro e he
  exact slotEdge_at row he
end E19Star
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

/- StarChartCheck -/
section
namespace E19Star
open E19Enum EFL11.Cyclic EFL11.PaletteCheck EFL11.MaskCore EFL11.MaskPalette

def chosenEnd (left right i : Nat) : Nat :=
  if left.testBit i then (edge i).1
  else if right.testBit i then (edge i).2 else 10

def tailPoint (left right i : Nat) : Point := pointOf (chosenEnd left right i)

def chartRow (labels : List Nat) (left right i : Nat) : R :=
  (starId i, lab labels (pointOf 10) + lab labels (tailPoint left right i))

def rowOK (labels : List Nat) (seen allowed : Nat) (p : R) : Bool :=
  decide (useMask p &&& seen = 0 ∧
    useMask p &&& (allowed ||| edgeMask labels p) = useMask p)

/-- Each listed arm is checked once against the same fixed base palette. -/
def chartOK (B labels colors : List Nat) (left right spare : Nat) : Bool :=
  let old := rawRows B colors
  let seen := unionWith useMask old
  let allowed := allowedMask labels old
  fastOK B labels colors &&
    (List.range 45).all (fun i => if ((left ||| right) ||| spare).testBit i then
      rowOK labels seen allowed (chartRow labels left right i) else true)

theorem rowOK_of_chart {B labels colors : List Nat} {left right spare q i : Nat}
    (ok : chartOK B labels colors left right spare = true)
    (cover : covers (left ||| right) spare q = true) (hi : i ∈ pairsOf q) :
    rowOK labels (unionWith useMask (rawRows B colors)) (allowedMask labels (rawRows B colors))
      (chartRow labels left right i) = true := by
  obtain ⟨range,bit⟩ := List.mem_filter.mp hi
  simp only [covers,Bool.and_eq_true,beq_iff_eq] at cover
  have avail := subset_bit cover.1 bit
  simp only [chartOK,Bool.and_eq_true] at ok
  have h := List.all_eq_true.mp ok.2 i range
  simpa only [avail,if_true] using h

end E19Star
end

/- StarRawMasks -/
section
namespace E19Star.Raw
open E19Enum EFL11.Cyclic EFL11.PaletteCheck EFL11.MaskCore EFL11.MaskPalette

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private theorem point_value {v : Nat} (h : v < 11) : (pointOf v).val = v :=
  Nat.mod_eq_of_lt h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private theorem lab_value (labels : List Nat) {v : Nat} (h : v < 11) :
    (lab labels (pointOf v)).val = ell labels v := by
  change (labels[(pointOf v).val]?.getD 0)%11 = _
  rw [point_value h]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private theorem bit_key {v : Nat} (hv : v < 11) (c : Point) :
    bit v c.val = 2 ^ key (pointOf v) c := by
  simp [bit, key, point_value hv, Nat.shiftLeft_eq]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private theorem bit_pair (labels : List Nat) {a b : Nat} (ha : a<11) (hb : b<11) :
    bit a ((ell labels a + ell labels b)%11) =
      2 ^ key (pointOf a) (lab labels (pointOf a) + lab labels (pointOf b)) := by
  have eq : ((lab labels (pointOf a) + lab labels (pointOf b)) : Point).val =
      (ell labels a + ell labels b)%11 := by
    change ((lab labels (pointOf a)).val + (lab labels (pointOf b)).val)%11 = _
    rw [lab_value labels ha, lab_value labels hb]
  rw [← eq]
  exact bit_key ha _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem use_correct {i : Nat} (hi : i < 165) (c : Point) :
    use i c.val = useMask (i,c) := by
  obtain ⟨data,ha,hb,hc⟩ := xyz_link hi
  rcases hx : xyz i with ⟨a,b,d⟩
  have hd := data.symm.trans hx
  simp only [hx] at ha hb hc
  simp [use,hx,useMask,verts,hd,bits,unionWith,bit_key ha,bit_key hb,bit_key hc]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem edges_correct (labels : List Nat) {i : Nat} (hi : i < 165) (c : Point) :
    edges labels i = edgeMask labels (i,c) := by
  obtain ⟨data,ha,hb,hc⟩ := xyz_link hi
  rcases hx : xyz i with ⟨a,b,d⟩
  have hd := data.symm.trans hx
  simp only [hx] at ha hb hc
  have ba := bit_pair labels hb ha
  have da := bit_pair labels hc ha
  have db := bit_pair labels hc hb
  rw [Nat.add_comm (ell labels b) (ell labels a)] at ba
  rw [Nat.add_comm (ell labels d) (ell labels a)] at da
  rw [Nat.add_comm (ell labels d) (ell labels b)] at db
  simp [edges,hx,edgeMask,links,hd,bits,unionWith,
    bit_pair labels ha hb,ba,bit_pair labels ha hc,da,bit_pair labels hb hc,db]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem self_correct (labels : List Nat) : self labels = selfMask labels := by
  have aux (xs : List Nat) (bound : ∀ v∈xs, v<11) :
      xs.foldr (fun v m => bit v ((ell labels v+ell labels v)%11) ||| m) 0 =
        bits (xs.map (fun v => key (pointOf v) (lab labels (pointOf v)+lab labels (pointOf v)))) := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      have ha := bound a List.mem_cons_self
      have ht := ih (fun v hv => bound v (List.mem_cons_of_mem _ hv))
      change (bit a ((ell labels a + ell labels a)%11) ||| _) = (2 ^ _ ||| _)
      rw [bit_pair labels ha ha,ht]
      rfl
  exact aux _ (fun _ hx => List.mem_range.mp hx)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem label_sound (labels : List Nat) (h : labelOK labels = true) : orderOK labels = true := by
  apply decide_eq_true
  intro v
  apply Fin.ext
  have inv := eq_of_beq (List.all_eq_true.mp h v.val (List.mem_range.mpr v.isLt))
  change labels.idxOf ((labels[v.val]?.getD 0)%11)%11 = v.val
  exact inv

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem arm_sound (labels : List Nat) (left right i seen available : Nat) (hi : i<45)
    (h : rawArmOK labels left right i seen available = true) :
    rowOK labels seen available (chartRow labels left right i) = true := by
  obtain ⟨ha,hb,hid⟩ := edge_bounds hi
  have hp : chosenEnd left right i < 11 := by
    unfold chosenEnd
    split
    · omega
    · split <;> omega
  let c : Point := (chartRow labels left right i).2
  have hc : c.val = (ell labels 10 + ell labels (chosenEnd left right i))%11 := by
    change ((lab labels (pointOf 10)).val + (lab labels (pointOf (chosenEnd left right i))).val)%11 = _
    rw [lab_value labels (by decide : 10<11),lab_value labels hp]
  change decide (useMask (starId i,c) &&& seen = 0 ∧
    useMask (starId i,c) &&& (available ||| edgeMask labels (starId i,c)) =
      useMask (starId i,c)) = true
  rw [← use_correct hid c,← edges_correct labels hid c,hc]
  simp only [rawArmOK,arm_link hi,Bool.and_eq_true,beq_iff_eq] at h
  exact decide_eq_true h

end E19Star.Raw
end

/- StarRawSound -/
section
namespace E19Star.Raw
open E19Enum EFL11.Cyclic EFL11.PaletteCheck EFL11.MaskCore EFL11.MaskPalette

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private theorem summarize_sound (labels B colors : List Nat)
    (h : (summarize labels B colors).good = true) :
    let b := summarize labels B colors
    let rs := rawRows B colors
    (rs.all fun p => decide (p.1 < 165)) = true ∧ (scan useMask rs).2 = true ∧
      b.used = unionWith useMask rs ∧ b.links = unionWith (edgeMask labels) rs := by
  induction B generalizing colors with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons i is ih =>
    let c := pointOf (colors.headD 0)
    let tailRows := rawRows is colors.tail
    let tailBase := summarize labels is colors.tail
    change ((decide (i<165) && tailBase.good) && (use i c.val &&& tailBase.used == 0)) = true at h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨hi,ht⟩,dis⟩ := h
    obtain ⟨valid,sep,used,linked⟩ := ih colors.tail ht
    change tailBase.used = unionWith useMask tailRows at used
    change tailBase.links = unionWith (edgeMask labels) tailRows at linked
    have useEq := use_correct hi c
    have edgeEq := edges_correct labels hi c
    change ((decide (i<165) && tailRows.all (fun p => decide (p.1<165))) = true) ∧
      ((scan useMask tailRows).2 && decide (useMask (i,c) &&& (scan useMask tailRows).1 = 0)) = true ∧
      (use i c.val ||| tailBase.used) = (useMask (i,c) ||| unionWith useMask tailRows) ∧
      (edges labels i ||| tailBase.links) = (edgeMask labels (i,c) ||| unionWith (edgeMask labels) tailRows)
    rw [useEq,used] at dis
    refine ⟨?_,?_,?_,?_⟩
    · exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true hi,valid⟩
    · rw [scan_union]
      exact Bool.and_eq_true_iff.mpr ⟨sep,decide_eq_true dis⟩
    · rw [useEq,used]
    · rw [edgeEq,linked]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem chartCore_sound (B labels colors : List Nat) (left right spare : Nat)
    (h : chartCore B labels colors left right spare = true) :
    chartOK B labels colors left right spare = true := by
  simp only [chartCore,chartBody,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨ord,⟨ok,sub⟩,arms⟩ := h
  obtain ⟨bounds,sep,used,linked⟩ := summarize_sound labels B colors ok
  have allowed : self labels ||| (summarize labels B colors).links =
      allowedMask labels (rawRows B colors) := by rw [self_correct,linked]; rfl
  rw [used,allowed] at sub
  rw [used,allowed] at arms
  simp only [chartOK,fastOK,Bool.and_eq_true,decide_eq_true_eq,scan_union]
  refine ⟨⟨⟨⟨label_sound labels ord,bounds⟩,sep⟩,sub⟩,?_⟩
  apply List.all_eq_true.mpr
  intro i hi
  have h := List.all_eq_true.mp arms i hi
  cases flag : ((left ||| right) ||| spare).testBit i with
  | false => rfl
  | true =>
    simp only [flag,if_true] at h ⊢
    exact arm_sound labels left right i _ _ (List.mem_range.mp hi) h

end E19Star.Raw
end

/- StarDistinct -/
section
namespace E19Star
open EFL11.Cyclic EFL11.PaletteCheck

private theorem arm_cases {left right spare q i : Nat} (cov : covers (left ||| right) spare q = true)
    (hi : i ∈ pairsOf q) :
    chosenEnd left right i = (edge i).1 ∨ chosenEnd left right i = (edge i).2 ∨
       chosenEnd left right i = 10 ∧ (q &&& spare).testBit i = true := by
  obtain ⟨_,bit⟩ := List.mem_filter.mp hi
  simp only [covers,Bool.and_eq_true,beq_iff_eq] at cov
  have allBits := EFL11.MaskCore.subset_bit cov.1 bit
  by_cases l : left.testBit i = true
  · exact Or.inl (by simp [chosenEnd,l])
  by_cases r : right.testBit i = true
  · exact Or.inr (Or.inl (by simp [chosenEnd,l,r]))
  · have sp : spare.testBit i = true := by simpa [Nat.testBit_or,l,r] using allBits
    exact Or.inr (Or.inr ⟨by simp [chosenEnd,l,r],by simp [Nat.testBit_and,bit,sp]⟩)

theorem arm_colors_distinct {labels : List Nat} {left right spare q i j : Nat}
    (injective : Function.Injective (lab labels)) (cov : covers (left ||| right) spare q = true)
    (hi : i ∈ pairsOf q) (hj : j ∈ pairsOf q) (ne : i ≠ j)
    (distinct : (edge i).1 ≠ (edge j).1 ∧ (edge i).1 ≠ (edge j).2 ∧
      (edge i).2 ≠ (edge j).1 ∧ (edge i).2 ≠ (edge j).2) :
    (chartRow labels left right i).2 ≠ (chartRow labels left right j).2 := by
  have bi := edge_bounds (List.mem_range.mp (List.mem_filter.mp hi).1)
  have bj := edge_bounds (List.mem_range.mp (List.mem_filter.mp hj).1)
  have ci := arm_cases cov hi
  have cj := arm_cases cov hj
  have inRange {k : Nat} (hk : k ∈ pairsOf q) : chosenEnd left right k < 11 := by
    have b := edge_bounds (List.mem_range.mp (List.mem_filter.mp hk).1)
    rcases arm_cases cov hk with h | h | ⟨h,_⟩ <;> omega
  intro equal
  have pc := injective (add_left_cancel
    (show lab labels (pointOf 10) + lab labels (tailPoint left right i) =
      lab labels (pointOf 10) + lab labels (tailPoint left right j) from equal))
  have clash : chosenEnd left right i = chosenEnd left right j := by
    have val := congrArg Fin.val pc
    simpa only [tailPoint,pointOf,Nat.mod_eq_of_lt (inRange hi),Nat.mod_eq_of_lt (inRange hj)] using val
  simp only [covers,Bool.and_eq_true] at cov
  obtain ⟨ll,lr,rl,rr⟩ := distinct
  rcases ci with li | ri | ⟨pi,si⟩ <;> rcases cj with lj | rj | ⟨pj,sj⟩ <;>
    first | exact ne (atMostOne_unique cov.2 si sj) | omega

end E19Star
end

/- StarChart -/
section
namespace E19Star
open E19Enum EFL11.Cyclic EFL11.PaletteCheck EFL11.MaskCore EFL11.MaskPalette

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
/-- Pointwise availability of a row can be witnessed by any subset of the final rows. -/
private theorem available_from_rows (S : Finset Block) (labels : List Nat)
    (injective : Function.Injective (lab labels)) (rows : List R) (p : R)
    (inside : ∀ r ∈ rows, decodeBlock r.1 ∈ S) (valid : ∀ r ∈ rows, r.1 < 165)
    (bits : ∀ v ∈ decodeBlock p.1, (allowedMask labels rows).testBit (key v p.2) = true) :
    available S (lab labels) (decodeBlock p.1) p.2 := by
  intro v hv w eqn
  rcases allowedBit labels rows v p.2 (bits v hv) with self | ⟨r,hr,u,hu,hv',color⟩
  · exact Or.inl (injective (add_left_cancel (eqn.trans self))).symm
  · have same : w = u := injective (add_left_cancel (eqn.trans color))
    exact Or.inr ⟨decodeBlock r.1,inside r hr,(legalCard r.1 (valid r hr)).ge,
      hv',same.symm ▸ hu⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
/-- A list representation can be used even if two rows happen to have the same decoded block. -/
private theorem palette_from_rows (s : State) (labels : List Nat) (rows : List R)
    (mapEq : rows.map (fun p => decodeBlock p.1) = s.map decodeBlock)
    (injective : Function.Injective (lab labels))
    (suitable : ∀ r ∈ rows, available (decodeState s) (lab labels) (decodeBlock r.1) r.2)
    (proper : ∀ r ∈ rows, ∀ u ∈ rows, decodeBlock r.1 ≠ decodeBlock u.1 →
      (decodeBlock r.1 ∩ decodeBlock u.1).Nonempty → r.2 ≠ u.2) : hasPalette (decodeState s) := by
  classical
  have existsRow (E : Block) (he : E ∈ decodeState s) : ∃ r ∈ rows, decodeBlock r.1 = E := by
    have h := List.mem_toFinset.mp he
    change E ∈ s.map decodeBlock at h
    rw [← mapEq] at h
    exact List.mem_map.mp h
  let pick (E : Block) : R := if h : E ∈ decodeState s then (existsRow E h).choose else (0,0)
  have chosen (E : Block) (he : E ∈ decodeState s) : pick E ∈ rows ∧ decodeBlock (pick E).1 = E := by
    simpa only [pick,dif_pos he] using (existsRow E he).choose_spec
  refine ⟨lab labels,injective,fun E => (pick E).2,?_,?_⟩
  · intro E he
    obtain ⟨h,eq⟩ := chosen E he
    simpa only [eq] using suitable (pick E) h
  · intro E he F hf ne meet
    obtain ⟨er,eqE⟩ := chosen E he
    obtain ⟨fr,eqF⟩ := chosen F hf
    exact proper (pick E) er (pick F) fr (by simpa only [eqE,eqF] using ne)
      (by simpa only [eqE,eqF] using meet)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
/-- Every covered matching extends the base palette. -/
theorem chart_sound (B labels colors : List Nat) (left right spare q : Nat)
    (chart : chartOK B labels colors left right spare = true)
    (matching : IsMatching q) (cover : covers (left ||| right) spare q = true) :
    hasPalette (decodeState (extend 10 B q)) := by
  let old := rawRows B colors
  let arm := chartRow labels left right
  let newRows := (pairsOf q).map arm
  let S := decodeState (extend 10 B q)
  have ids : (old ++ newRows).map (fun p : R => decodeBlock p.1) =
       (extend 10 B q).map decodeBlock := by
    simp only [old,newRows,arm,extend,List.map_append,List.map_map,raw_blocks] <;> rfl
  have belongs {p : R} (h : p ∈ old ++ newRows) : decodeBlock p.1 ∈ S := by
    apply List.mem_toFinset.mpr
    change decodeBlock p.1 ∈ (extend 10 B q).map decodeBlock
    rw [← ids]
    exact List.mem_map.mpr ⟨p,h,rfl⟩
  have base : fastOK B labels colors = true := by
    simp only [chartOK,Bool.and_eq_true] at chart
    exact chart.1
  change (((orderOK labels && (old.all fun p => decide (p.1 < 165))) &&
    (scan useMask old).2) && decide ((scan useMask old).1 &&& allowedMask labels old =
      (scan useMask old).1)) = true at base
  simp only [orderOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,and_assoc] at base
  obtain ⟨inverse,valid,sep,sub⟩ := base
  have injective : Function.Injective (lab labels) := fun x y eq =>
    (inverse x).symm.trans ((congrArg (unlab labels) eq).trans (inverse y))
  rw [scan_union] at sub
  have inside (p : R) (hp : p ∈ old) : decodeBlock p.1 ∈ S := belongs (List.mem_append_left _ hp)
  have oldBit {p : R} (hp : p ∈ old) {v : Point} (vm : v ∈ decodeBlock p.1) :
      (unionWith useMask old).testBit (key v p.2) = true :=
    (unionWith_bit _ _ _).mpr ⟨p,hp,useBit p vm⟩
  have fresh (i : Nat) (hi : i ∈ pairsOf q) :
      useMask (arm i) &&& unionWith useMask old = 0 ∧
      useMask (arm i) &&& (allowedMask labels old ||| edgeMask labels (arm i)) = useMask (arm i) :=
    of_decide_eq_true (rowOK_of_chart chart cover hi)
  have freshMember (i : Nat) (hi : i ∈ pairsOf q) : arm i ∈ newRows :=
    List.mem_map.mpr ⟨i,hi,rfl⟩
  have cross {p : R} (hp : p ∈ old) {i : Nat} (hi : i ∈ pairsOf q)
      {v : Point} (vp : v ∈ decodeBlock p.1) (vi : v ∈ decodeBlock (arm i).1) :
      (arm i).2 ≠ p.2 := by
    intro eq
    exact separate_bit (fresh i hi).1 (useBit (arm i) vi) (by simpa only [eq] using oldBit hp vp)
  apply palette_from_rows (extend 10 B q) labels (old ++ newRows) ids injective
  · intro p hp
    rcases List.mem_append.mp hp with op | mk
    · exact available_from_rows S labels injective old p inside valid
        (fun _ vm => subset_bit sub (oldBit op vm))
    · obtain ⟨i,mi,rfl⟩ := List.mem_map.mp mk
      apply available_from_rows S labels injective (arm i :: old) (arm i)
      · intro r hr
        rcases List.mem_cons.mp hr with eq | h
        · exact eq.symm ▸ belongs (List.mem_append_right _ (freshMember i mi))
        · exact inside r h
      · intro r hr
        rcases List.mem_cons.mp hr with eq | h
        · rw [eq]
          exact (edge_bounds (List.mem_range.mp (List.mem_filter.mp mi).1)).2.2
        · exact valid r h
      · intro v hv
        have bit := subset_bit (fresh i mi).2 (useBit (arm i) hv)
        simpa only [allowedMask,unionWith,Nat.or_assoc,Nat.or_left_comm,Nat.or_comm] using bit
  · intro p hp r hr ne meet
    obtain ⟨v,vm⟩ := meet
    obtain ⟨vp,vr⟩ := Finset.mem_inter.mp vm
    rcases List.mem_append.mp hp with pold | pm <;> rcases List.mem_append.mp hr with rold | rm
    · have diff : p ≠ r := fun eq => ne (congrArg (fun t : R => decodeBlock t.1) eq)
      have forbid := scan_disjoint useMask old sep p pold r rold diff _ (useBit p vp)
      intro eq
      exact forbid (by simpa only [eq] using useBit r vr)
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp rm
      exact (cross pold hj vp vr).symm
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp pm
      exact cross rold hi vr vp
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp pm
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp rm
      have diff : i ≠ j := fun eq => ne (congrArg (fun k => decodeBlock (arm k).1) eq)
      exact arm_colors_distinct injective cover hi hj diff (matching.2 i hi j hj diff)

end E19Star
end

/- V2Final -/
section
namespace E19Star.Data
open E19Enum

private theorem insertId_agrees (a : Nat) (xs : List Nat) :
    insertId a xs = List.orderedInsert (fun x y : Nat => x ≤ y) a xs := by
  induction xs with
  | nil => rfl
  | cons b bs ih => simp only [insertId,List.orderedInsert_cons,ih]

theorem smallImage_agrees (p : List Nat) (s : State) : smallImage p s = orderedImage p s := by
  unfold smallImage orderedImage
  rw [List.mergeSort_eq_insertionSort (fun x y : Nat => x ≤ y)]
  have same : insertId = List.orderedInsert (fun x y : Nat => x ≤ y) :=
    funext (fun a => funext (insertId_agrees a))
  change (s.map (imageId p)).foldr insertId [] = (s.map (imageId p)).foldr _ []
  rw [same]

theorem matching_gate {q : Nat} (hm : IsMatching q) : ∃ j, GateAt column j q := by
  obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp (matching_mem hm)
  have look : matchings[j]? = some q := by rw [List.getElem?_eq_getElem hj,eq]
  refine ⟨j, hm.1, matching_count ▸ hj, ?_, ?_, ?_⟩
  · intro i hi
    simpa only [slot,if_pos hi] using (column_at look (show i<61 by omega))
  · intro x hx
    have a : ¬45+x < 45 := by omega
    have b : 45+x < 55 := by omega
    simpa only [slot,if_neg a,if_pos b,Nat.add_sub_cancel_left] using
      (column_at look (show 45+x<61 by omega))
  · intro k hk
    have a : ¬55+k < 45 := by omega
    have b : ¬55+k < 55 := by omega
    simpa only [slot,if_neg a,if_neg b,Nat.add_sub_cancel_left] using
      (column_at look (show 55+k<61 by omega))

theorem step {n a q : Nat} {B : State} (hn : n < 10) (hr : (table n)[a]? = some B)
    (hm : IsMatching q) (fit : admissible n B q = true) :
    ∃ (p : List Nat) (k : Nat), permutationOK p = true ∧ fixesTail n p = true ∧
      (table (n+1))[k]? = some (orderedImage p (extend n B q)) := by
  obtain ⟨j,g⟩ := matching_gate hm
  simpa only [smallImage_agrees] using V2.lower_at g hn hr fit


theorem top {a q : Nat} {B : State} (hr : (table 10)[a]? = some B)
    (hm : IsMatching q) (fit : admissible 10 B q = true) :
    EFL11.Cyclic.hasPalette (EFL11.PaletteCheck.decodeState (extend 10 B q)) := by
  obtain ⟨j,g⟩ := matching_gate hm
  obtain ⟨c,raw,cover⟩ := V2.top_at g hr fit
  exact chart_sound B c.labels c.colors c.left c.right c.spare q
    (Raw.chartCore_sound _ _ _ _ _ _ raw) hm cover

end E19Star.Data
end

/- VertexSolution -/
section
/- Complete the two checked finite obligations for the vertex atlas. -/
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 :=
  EFL11.Cyclic.Vertex.registered_coloring_from_atlas
    (fun hn row matching permitted => E19Star.Data.step hn row matching permitted)
    (fun row matching permitted => E19Star.Data.top row matching permitted)
end
