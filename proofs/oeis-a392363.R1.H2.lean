import OMAReductions.R_oeis_a392363_R1
namespace A392363Cube

private abbrev Pt := ℤ × ℤ
private abbrev Triple := ℤ × ℤ × ℤ
private def grid : SimpleGraph Pt := SimpleGraph.fromRel fun p q =>
  (p.1 = q.1 ∧ q.2 = p.2 + 1) ∨ (p.2 = q.2 ∧ Even (p.1 + p.2) ∧ q.1 = p.1 + 1)

private def height (p : Triple) : ℤ := p.1 + p.2.1 + p.2.2
private abbrev Plane := {x : Triple // height x = 0 ∨ height x = 1}
private def encode (p : Pt) : Plane :=
  ⟨(((p.1+p.2)%2-p.1+p.2)/2, ((p.1+p.2)%2-p.1-p.2)/2, p.1), by
    have h := Int.emod_nonneg (p.1+p.2) (by decide : (2 : ℤ) ≠ 0)
    have h' := Int.emod_lt_of_pos (p.1+p.2) (by decide : (0 : ℤ) < 2)
    unfold height
    dsimp
    omega⟩

private def decode (p : Plane) : Pt := (p.val.2.2, p.val.1 - p.val.2.1)

private def coord : Pt ≃ Plane where
  toFun := encode
  invFun := decode
  left_inv p := by
    rcases p with ⟨r,c⟩
    simp only [decode, encode, Prod.mk.injEq, true_and]
    omega
  right_inv p := by
    rcases p with ⟨⟨a,b,c⟩,hp⟩
    simp only [height] at hp
    apply Subtype.ext
    simp only [decode, encode, Prod.mk.injEq, and_true]
    omega

private def delta (p q : Triple) : Prop :=
  (q.1 = p.1 + 1 ∧ q.2 = p.2) ∨
  (q.1 = p.1 ∧ q.2.1 = p.2.1 + 1 ∧ q.2.2 = p.2.2) ∨
  (q.1 = p.1 ∧ q.2.1 = p.2.1 ∧ q.2.2 = p.2.2 + 1)

private def lattice : SimpleGraph Plane := SimpleGraph.fromRel fun p q => delta p q

private def gridRel (p q : Pt) : Prop :=
  (p.1 = q.1 ∧ q.2 = p.2+1) ∨ (p.2 = q.2 ∧ Even (p.1+p.2) ∧ q.1 = p.1+1)

private theorem sameLayer (a b c d e f : ℤ) (hh : a+b+c = d+e+f) :
    ¬ gridRel (c,a-b) (f,d-e) ∧ ¬ delta (a,b,c) (d,e,f) := by
  simp only [gridRel, delta, Int.even_iff]
  change (¬ ((c = f ∧ d-e = a-b+1) ∨ (a-b = d-e ∧ (c+(a-b))%2=0 ∧ f = c+1))) ∧
    (¬ ((d=a+1 ∧ (e,f)=(b,c)) ∨ (d=a ∧ e=b+1 ∧ f=c) ∨ (d=a ∧ e=b ∧ f=c+1)))
  simp only [Prod.mk.injEq]
  constructor
  · rintro (⟨h₁,h₂⟩ | ⟨h₁,_,h₂⟩) <;> omega
  · rintro (⟨h₁,h₂,h₃⟩ | ⟨h₁,h₂,h₃⟩ | ⟨h₁,h₂,h₃⟩) <;> omega

private theorem upLayer (a b c d e f : ℤ) (h0 : a+b+c=0) (h1 : d+e+f=1) :
    (gridRel (c,a-b) (f,d-e) ∨ gridRel (f,d-e) (c,a-b)) ↔
    (delta (a,b,c) (d,e,f) ∨ delta (d,e,f) (a,b,c)) := by
  simp only [gridRel, delta, Int.even_iff]
  change (((c = f ∧ d-e = a-b+1) ∨ (a-b = d-e ∧ (c+(a-b))%2=0 ∧ f = c+1)) ∨
    ((f = c ∧ a-b = d-e+1) ∨ (d-e = a-b ∧ (f+(d-e))%2=0 ∧ c = f+1))) ↔
    (((d = a+1 ∧ (e,f) = (b,c)) ∨ (d = a ∧ e = b+1 ∧ f = c) ∨
      (d = a ∧ e = b ∧ f = c+1)) ∨
      ((a = d+1 ∧ (b,c) = (e,f)) ∨ (a = d ∧ b = e+1 ∧ c = f) ∨
        (a = d ∧ b = e ∧ c = f+1)))
  simp only [Prod.mk.injEq]
  constructor
  · rintro ((⟨hc,he⟩ | ⟨he,hp,hc⟩) | (⟨hc,he⟩ | ⟨he,hp,hc⟩))
    · exact Or.inl (Or.inl ⟨by omega,by omega,by omega⟩)
    · exact Or.inl (Or.inr (Or.inr ⟨by omega,by omega,by omega⟩))
    · exact Or.inl (Or.inr (Or.inl ⟨by omega,by omega,by omega⟩))
    · omega
  · rintro ((⟨x,y,z⟩ | ⟨x,y,z⟩ | ⟨x,y,z⟩) | (⟨x,y,z⟩ | ⟨x,y,z⟩ | ⟨x,y,z⟩))
    · exact Or.inl (Or.inl ⟨by omega,by omega⟩)
    · exact Or.inr (Or.inl ⟨by omega,by omega⟩)
    · exact Or.inl (Or.inr ⟨by omega,by omega,by omega⟩)
    all_goals omega

private theorem transportRel (p q : Plane) :
    (gridRel (decode p) (decode q) ∨ gridRel (decode q) (decode p)) ↔
    (delta p q ∨ delta q p) := by
  rcases p with ⟨⟨a,b,c⟩,hp⟩
  rcases q with ⟨⟨d,e,f⟩,hq⟩
  change a+b+c = 0 ∨ a+b+c = 1 at hp
  change d+e+f = 0 ∨ d+e+f = 1 at hq
  change (gridRel (c,a-b) (f,d-e) ∨ gridRel (f,d-e) (c,a-b)) ↔
    (delta (a,b,c) (d,e,f) ∨ delta (d,e,f) (a,b,c))
  rcases hp with hp | hp <;> rcases hq with hq | hq
  · have h := sameLayer a b c d e f (hp.trans hq.symm)
    have h' := sameLayer d e f a b c (hq.trans hp.symm)
    simp [h.1,h.2,h'.1,h'.2]
  · exact upLayer a b c d e f hp hq
  · rw [or_comm, @or_comm (delta (a,b,c) (d,e,f))]
    exact upLayer d e f a b c hq hp
  · have h := sameLayer a b c d e f (hp.trans hq.symm)
    have h' := sameLayer d e f a b c (hq.trans hp.symm)
    simp [h.1,h.2,h'.1,h'.2]

private theorem transport (p q : Plane) : grid.Adj (decode p) (decode q) ↔ lattice.Adj p q := by
  change (decode p ≠ decode q ∧ (gridRel (decode p) (decode q) ∨ gridRel (decode q) (decode p))) ↔
    (p ≠ q ∧ (delta p q ∨ delta q p))
  exact and_congr (not_congr coord.symm.injective.eq_iff) (transportRel p q)

private def cubeIso : lattice ≃g grid :=
  { coord.symm with map_rel_iff' := transport _ _ }

private def shiftF (a b : ℤ) (p : Plane) : Plane :=
  ⟨(p.val.1+a,p.val.2.1+b,p.val.2.2-a-b), by
    change (p.val.1+a)+(p.val.2.1+b)+(p.val.2.2-a-b)=0 ∨
      (p.val.1+a)+(p.val.2.1+b)+(p.val.2.2-a-b)=1
    rcases p.property with h | h <;> unfold height at h
    · left; omega
    · right; omega⟩

private def flipF (p : Plane) : Plane :=
  ⟨(1-p.val.1,-p.val.2.1,-p.val.2.2), by
    change 1-p.val.1 + -p.val.2.1 + -p.val.2.2 = 0 ∨
      1-p.val.1 + -p.val.2.1 + -p.val.2.2 = 1
    rcases p.property with h | h <;> unfold height at h
    · right; omega
    · left; omega⟩

private def swapF (p : Plane) : Plane :=
  ⟨(p.val.2.1,p.val.1,p.val.2.2), by
    change p.val.2.1+p.val.1+p.val.2.2=0 ∨ p.val.2.1+p.val.1+p.val.2.2=1
    simpa only [height, add_comm p.val.2.1 p.val.1] using p.property⟩

private def rotF (p : Plane) : Plane :=
  ⟨(p.val.2.1,p.val.2.2,p.val.1), by
    change p.val.2.1+p.val.2.2+p.val.1=0 ∨ p.val.2.1+p.val.2.2+p.val.1=1
    simpa only [height, add_comm (p.val.2.1+p.val.2.2), ← add_assoc] using p.property⟩

private def liftLattice (e : Plane ≃ Plane)
    (hr : ∀ p q : Plane, (delta (e p) (e q) ∨ delta (e q) (e p)) ↔ (delta p q ∨ delta q p)) :
    lattice ≃g lattice :=
  { e with map_rel_iff' := fun {p q} => and_congr (not_congr e.injective.eq_iff) (hr p q) }

private theorem shiftD (a b : ℤ) (p q : Plane) : delta (shiftF a b p) (shiftF a b q) ↔ delta p q := by
  simp only [delta,shiftF,Prod.ext_iff]
  constructor <;> rintro (⟨hx,hy,hz⟩ | ⟨hx,hy,hz⟩ | ⟨hx,hy,hz⟩)
  all_goals first
    | exact Or.inl ⟨by omega,by omega,by omega⟩
    | exact Or.inr (Or.inl ⟨by omega,by omega,by omega⟩)
    | exact Or.inr (Or.inr ⟨by omega,by omega,by omega⟩)

private theorem flipD (p q : Plane) : delta (flipF p) (flipF q) ↔ delta q p := by
  simp only [delta,flipF,Prod.ext_iff]
  constructor <;> rintro (⟨hx,hy,hz⟩ | ⟨hx,hy,hz⟩ | ⟨hx,hy,hz⟩)
  all_goals first
    | exact Or.inl ⟨by omega,by omega,by omega⟩
    | exact Or.inr (Or.inl ⟨by omega,by omega,by omega⟩)
    | exact Or.inr (Or.inr ⟨by omega,by omega,by omega⟩)

private theorem swapD (p q : Plane) : delta (swapF p) (swapF q) ↔ delta p q := by
  simp only [delta,swapF,Prod.ext_iff]
  tauto

private theorem rotD (p q : Plane) : delta (rotF p) (rotF q) ↔ delta p q := by
  simp only [delta,rotF,Prod.ext_iff]
  tauto

private def shift (a b : ℤ) : lattice ≃g lattice := liftLattice {
    toFun := shiftF a b, invFun := shiftF (-a) (-b)
    left_inv := fun p => Subtype.ext (by simp only [shiftF, Prod.ext_iff]; exact ⟨by omega,by omega,by omega⟩)
    right_inv := fun p => Subtype.ext (by simp only [shiftF, Prod.ext_iff]; exact ⟨by omega,by omega,by omega⟩)
  } (fun p q => or_congr (shiftD a b p q) (shiftD a b q p))

private def flip : lattice ≃g lattice := liftLattice {
    toFun := flipF, invFun := flipF
    left_inv := fun p => Subtype.ext (by simp only [flipF, Prod.ext_iff]; exact ⟨by omega,by omega,by omega⟩)
    right_inv := fun p => Subtype.ext (by simp only [flipF, Prod.ext_iff]; exact ⟨by omega,by omega,by omega⟩)
  } (fun p q => (or_congr (flipD p q) (flipD q p)).trans or_comm)

private def swap : lattice ≃g lattice := liftLattice {
    toFun := swapF, invFun := swapF, left_inv := fun _ => rfl, right_inv := fun _ => rfl
  } (fun p q => or_congr (swapD p q) (swapD q p))

private def rotate : lattice ≃g lattice := liftLattice {
    toFun := rotF, invFun := fun p => rotF (rotF p), left_inv := fun _ => rfl, right_inv := fun _ => rfl
  } (fun p q => or_congr (rotD p q) (rotD q p))



private theorem crossingWalk {V : Type} {G : SimpleGraph V} {T : Finset V}
    [DecidableEq V] (S : Finset V) {u v : (T : Set V)}
    (w : (G.induce (T : Set V)).Walk u v) (hu : u.val ∈ S) (hv : v.val ∉ S) :
    ∃ x ∈ S, ∃ y ∈ T, y ∉ S ∧ G.Adj x y := by
  induction w with
  | nil => exact False.elim (hv hu)
  | @cons a b c e w ih =>
    by_cases h : b.val ∈ S
    · exact ih h hv
    · exact ⟨a.val, hu, b.val, b.property, h, e⟩

private theorem saturated {V : Type} [DecidableEq V] (G : SimpleGraph V)
    {T : Finset V} (hT : (G.induce (T : Set V)).Connected)
    (P : Finset V → Prop) (hOne : ∀ x ∈ T, P {x})
    (hAdd : ∀ S ⊆ T, P S → ∀ x ∈ S, ∀ y ∈ T, y ∉ S → G.Adj x y → P (insert y S)) :
    P T := by
  have loop (d : ℕ) : ∀ S ⊆ T, S.Nonempty → T.card - S.card = d → P S → P T := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro S hST hS hd hPS
      by_cases he : S = T
      · simpa [he] using hPS
      · have hlt : S.card < T.card := Finset.card_lt_card (ssubset_of_subset_of_ne hST he)
        obtain ⟨x, hx⟩ := hS
        obtain ⟨y, hyT, hyS⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        obtain ⟨w⟩ := hT.preconnected ⟨x, hST hx⟩ ⟨y, hyT⟩
        obtain ⟨u, huS, v, hvT, hvS, huv⟩ := crossingWalk S w hx hyS
        apply ih (T.card - (insert v S).card) (by rw [Finset.card_insert_of_notMem hvS]; omega)
          (insert v S) (Finset.insert_subset hvT hST) ⟨v, Finset.mem_insert_self _ _⟩ rfl
        exact hAdd S hST hPS u huS v hvT hvS huv
  obtain ⟨⟨x, hx⟩⟩ := hT.nonempty
  exact loop _ {x} (Finset.singleton_subset_iff.mpr hx) ⟨x, Finset.mem_singleton_self x⟩ rfl (hOne x hx)


private def Img {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (S : Finset V) : Finset W := S.map f.toEquiv.toEmbedding

private theorem liftGraph {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (S : Finset V) :
    (G.induce (S : Set V)).Connected ↔ (H.induce (Img f S : Set W)).Connected := by
  have h : (Img f S : Set W) = f '' (S : Set V) := by
    ext x; exact Finset.mem_map
  have hb : Set.BijOn f (S : Set V) (Img f S : Set W) :=
    h.symm ▸ f.toEquiv.injective.bijOn_image (s := (S : Set V))
  exact (f.induce hb).connected_iff

private theorem classify {V : Type} [DecidableEq V] (G : SimpleGraph V) (N : ℕ)
    (Rows : ℕ → Set (Finset V))
    (hOne : ∀ x : V, ∃ f : G ≃g G, Img f {x} ∈ Rows 1)
    (hAdd : ∀ R : Finset V, R ∈ Rows R.card → R.card < N →
      ∀ x ∈ R, ∀ y ∉ R, G.Adj x y → ∃ f : G ≃g G, Img f (insert y R) ∈ Rows (R.card+1))
    {T : Finset V} (hT : (G.induce (T : Set V)).Connected) (hN : T.card ≤ N) :
    ∃ f : G ≃g G, Img f T ∈ Rows T.card := by
  apply saturated G hT (fun S => ∃ f : G ≃g G, Img f S ∈ Rows S.card)
  · intro x _
    simpa only [Finset.card_singleton] using hOne x
  · intro S hST hS x hx y hy hyS hxy
    obtain ⟨f, hf⟩ := hS
    have hcard : (Img f S).card = S.card := Finset.card_map _
    have hlt : S.card < N := by
      have := Finset.card_le_card (Finset.insert_subset hy hST)
      rw [Finset.card_insert_of_notMem hyS] at this
      omega
    have hx' : f x ∈ Img f S := Finset.mem_map.mpr ⟨x,hx,rfl⟩
    have hy' : f y ∉ Img f S := by
      intro h
      obtain ⟨z,hz,hzy⟩ := Finset.mem_map.mp h
      have he := f.injective hzy
      subst z; exact hyS hz
    have hxy' : G.Adj (f x) (f y) := f.map_adj_iff.mpr hxy
    obtain ⟨g, hg⟩ := hAdd (Img f S) (hcard ▸ hf) (hcard.symm ▸ hlt) (f x) hx' (f y) hy' hxy'
    refine ⟨g.comp f, ?_⟩
    rw [hcard] at hg
    rw [Finset.card_insert_of_notMem hyS]
    unfold Img at hg ⊢
    rw [Finset.map_insert, Finset.map_map] at hg
    rw [Finset.map_insert]
    exact hg

private theorem coverTransport {V W : Type} [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (n : ℕ) (S : Finset W) (hS : (H.induce (S : Set W)).Connected)
    (hCover : ∀ P : Finset W, P.card = n → (H.induce (P : Set W)).Connected →
      ∃ g : H ≃g H, ∀ x ∈ P, g x ∈ S) :
    ∃ T : Finset V, T.card = S.card ∧ (G.induce (T : Set V)).Connected ∧
      ∀ P : Finset V, P.card = n → (G.induce (P : Set V)).Connected →
        ∃ f : G ≃g G, ∀ x ∈ P, f x ∈ T := by
  refine ⟨Img e.symm S, Finset.card_map _, (liftGraph e.symm S).mp hS, ?_⟩
  intro P hp hP
  obtain ⟨g,hg⟩ := hCover (Img e P) ((Finset.card_map _).trans hp) ((liftGraph e P).mp hP)
  refine ⟨e.symm.comp (g.comp e), fun x hx => Finset.mem_map.mpr ⟨g (e x), ?_, rfl⟩⟩
  exact hg (e x) (Finset.mem_map.mpr ⟨x,hx,rfl⟩)



private def rawNear (p : Triple) : List Triple :=
  let s : ℤ := if height p = 0 then 1 else -1
  [(p.1+s,p.2),(p.1,p.2.1+s,p.2.2),(p.1,p.2.1,p.2.2+s)]

private theorem deltaStep {p q : Triple} (h : delta p q) : height q = height p + 1 := by
  rcases p with ⟨a,b,c⟩; rcases q with ⟨d,e,f⟩
  simp only [delta,Prod.mk.injEq,height] at *
  rcases h with h|h|h <;> omega

private theorem nearComplete {p q : Plane} (h : lattice.Adj p q) : q.val ∈ rawNear p.val := by
  change p ≠ q ∧ (delta p q ∨ delta q p) at h
  have pH := p.property; have qH := q.property
  rcases h.2 with hpq | hqp
  · have hh := deltaStep hpq
    have hp0 : height p.val = 0 := by omega
    change delta p.val q.val at hpq
    simp only [rawNear, hp0, if_true, List.mem_cons, List.mem_nil_iff, or_false,
      Prod.ext_iff]
    simpa only [delta,Prod.ext_iff] using hpq
  · have hh := deltaStep hqp
    have hp0 : height p.val ≠ 0 := by omega
    change delta q.val p.val at hqp
    simp only [rawNear, hp0, if_false, List.mem_cons, List.mem_nil_iff, or_false, Prod.ext_iff]
    simp only [delta, Prod.ext_iff] at hqp
    rcases hqp with hqp|hqp|hqp
    · exact Or.inl ⟨by omega,hqp.2.1.symm,hqp.2.2.symm⟩
    · exact Or.inr (Or.inl ⟨hqp.1.symm,by omega,hqp.2.2.symm⟩)
    · exact Or.inr (Or.inr ⟨hqp.1.symm,hqp.2.1.symm,by omega⟩)

private def zeroPt : Plane := ⟨(0,0,0), Or.inl rfl⟩

private theorem zeroHeightShift (q : Plane) (hq : height q.val = 0) :
    shift (-q.val.1) (-q.val.2.1) q = zeroPt := by
  apply Subtype.ext
  change (q.val.1+-q.val.1,q.val.2.1+-q.val.2.1,q.val.2.2- -q.val.1- -q.val.2.1) = (0,0,0)
  unfold height at hq
  simp only [Prod.mk.injEq]
  exact ⟨by omega,by omega,by omega⟩

private theorem transitivePts (p : Plane) : ∃ f : lattice ≃g lattice, f p = zeroPt := by
  rcases p.property with h | h
  · exact ⟨shift (-p.val.1) (-p.val.2.1), zeroHeightShift p h⟩
  · let q := flip p
    have hq : height q.val = 0 := by
      change p.val.1 + p.val.2.1 + p.val.2.2 = 1 at h
      change 1-p.val.1 + -p.val.2.1 + -p.val.2.2 = 0
      omega
    exact ⟨(shift (-q.val.1) (-q.val.2.1)).comp flip, zeroHeightShift q hq⟩

private def rule (i : ℕ) (a b : ℤ) : lattice ≃g lattice :=
  let r : lattice ≃g lattice := match i % 6 with
    | 0 => SimpleGraph.Iso.refl
    | 1 => swap.comp (rotate.comp rotate)
    | 2 => swap
    | 3 => rotate
    | 4 => rotate.comp rotate
    | _ => swap.comp rotate
  (shift a b).comp (if i < 6 then r else flip.comp r)

private def fromMask (V : Array Plane) (m : ℕ) : Finset Plane :=
  ((Finset.univ : Finset (Fin V.size)).filter fun i => m.testBit i.val).image fun i => V[i]

private theorem memMask {V : Array Plane} {m : ℕ} {x : Plane} :
    x ∈ fromMask V m ↔ ∃ i : ℕ, m.testBit i = true ∧ V[i]? = some x := by
  simp only [fromMask, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨i.val,hi,getElem?_pos V _ i.isLt⟩
  · rintro ⟨i,hi,hx⟩
    have hb : i < V.size := by
      by_contra hn
      rw [getElem?_neg V i hn] at hx
      contradiction
    rw [getElem?_pos V i hb] at hx
    exact ⟨⟨i,hb⟩,hi,Option.some.inj hx⟩

private def mkMask : List ℕ → ℕ
  | [] => 0
  | i :: is => (1 <<< i) ||| mkMask is

private theorem bitMask {l : List ℕ} {i : ℕ} : (mkMask l).testBit i = true ↔ i ∈ l := by
  induction l with
  | nil => simp [mkMask]
  | cons j js ih =>
    rw [mkMask,Nat.testBit_or,Bool.or_eq_true,ih,List.mem_cons]
    simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
      Nat.testBit_one_eq_true_iff_self_eq_zero, Nat.sub_eq_zero_iff_le]
    rw [← le_antisymm_iff]
    rw [eq_comm (a := j)]

private abbrev IndexPairs := List (ℕ × ℕ)
private def inputMask (T : IndexPairs) : ℕ := mkMask (T.map Prod.fst)
private def imageMask (T : IndexPairs) (m : ℕ) : ℕ :=
  mkMask ((T.filter fun ij => m.testBit ij.1).map Prod.snd)

private theorem subsetBit {m d i : ℕ} (h : m &&& d = m) (hm : m.testBit i = true) :
    d.testBit i = true := by
  have t := congrArg (fun z => Nat.testBit z i) h
  simp only [Nat.testBit_and,hm,Bool.true_and] at t
  exact t

private theorem imageMask_eq {V W : Array Plane} (f : lattice ≃g lattice) (T : IndexPairs)
    (ok : ∀ (ij : ℕ × ℕ), ij ∈ T → ∃ x : Plane, V[ij.1]? = some x ∧ W[ij.2]? = some (f x))
    (m : ℕ) (fits : m &&& inputMask T = m) :
    Img f (fromMask V m) = fromMask W (imageMask T m) := by
  ext y
  change (y ∈ (fromMask V m).map _) ↔ _
  rw [Finset.mem_map,memMask]
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨i,hi,hV⟩ := memMask.mp hx
    obtain ⟨ij,hij,he⟩ := List.mem_map.mp (bitMask.mp (subsetBit fits hi))
    obtain ⟨p,hp,hW⟩ := ok ij hij
    rw [he,hV] at hp
    have e : x = p := Option.some.inj hp
    subst p
    refine ⟨ij.2,bitMask.mpr (List.mem_map.mpr ⟨ij,?_,rfl⟩),hW⟩
    exact List.mem_filter.mpr ⟨hij, he.symm ▸ hi⟩
  · rintro ⟨j,hj,hW⟩
    obtain ⟨ij,hij,he⟩ := List.mem_map.mp (bitMask.mp hj)
    obtain ⟨hij,hi⟩ := List.mem_filter.mp hij
    obtain ⟨x,hV,hWx⟩ := ok ij hij
    rw [he,hW] at hWx
    exact ⟨x,memMask.mpr ⟨ij.1,hi,hV⟩, (Option.some.inj hWx).symm⟩

private theorem fromMask_or (V : Array Plane) (m k : ℕ) :
    fromMask V (m ||| k) = fromMask V m ∪ fromMask V k := by
  ext x
  simp only [memMask,Nat.testBit_or,Bool.or_eq_true,Finset.mem_union]
  constructor
  · rintro ⟨i, hi|hi, hp⟩
    · exact Or.inl ⟨i,hi,hp⟩
    · exact Or.inr ⟨i,hi,hp⟩
  · rintro (⟨i,hi,hp⟩|⟨i,hi,hp⟩)
    · exact ⟨i,Or.inl hi,hp⟩
    · exact ⟨i,Or.inr hi,hp⟩

private theorem fromMask_single {V : Array Plane} {i : ℕ} {x : Plane} (h : V[i]? = some x) :
    fromMask V (1 <<< i) = {x} := by
  ext y
  rw [memMask, Finset.mem_singleton]
  have t : mkMask [i] = 1 <<< i := by simp [mkMask]
  rw [← t]
  simp only [bitMask,List.mem_singleton]
  constructor
  · rintro ⟨j,rfl,hj⟩
    rw [h] at hj
    exact (Option.some.inj hj).symm
  · rintro rfl
    exact ⟨i,rfl,h⟩


private theorem bits_subset {V : Array Plane} {m d : ℕ} (h : m &&& d = m) :
    fromMask V m ⊆ fromMask V d := by
  intro x hx
  obtain ⟨i,hi,hx⟩ := memMask.mp hx
  exact memMask.mpr ⟨i,subsetBit h hi,hx⟩

private theorem fits_add {m d i : ℕ} (h : m &&& d = m) (hi : d.testBit i = true) :
    (m ||| (1 <<< i)) &&& d = m ||| (1 <<< i) := by
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [Nat.testBit_and, Nat.testBit_or]
  have t := congrArg (fun x => Nat.testBit x k) h
  simp only [Nat.testBit_and] at t
  have s : (1 <<< i).testBit k = true → d.testBit k = true := by
    have hm : mkMask [i] = 1 <<< i := by simp [mkMask]
    rw [← hm]
    rw [bitMask,List.mem_singleton]
    rintro rfl
    exact hi
  cases b : (1 <<< i).testBit k <;> simp_all

private theorem orListBit {l : List ℕ} {k : ℕ} :
    (l.foldr (· ||| ·) 0).testBit k = true ↔ ∃ m ∈ l, m.testBit k = true := by
  induction l with
  | nil => simp
  | cons m l ih => simp only [List.foldr_cons,Nat.testBit_or,Bool.or_eq_true,ih,List.mem_cons]
                   aesop

private abbrev Neighbors := List (ℕ × ℕ)
private def fringe (N : Neighbors) (m : ℕ) : ℕ :=
  ((N.filter fun ij => m.testBit ij.1).map Prod.snd).foldr (· ||| ·) 0

private def NeighborOK (V : Array Plane) (N : Neighbors) (core : ℕ) : Prop :=
  ∀ i p, core.testBit i = true → V[i]? = some p → ∃ nm, (i,nm) ∈ N ∧
    ∀ q : Plane, q.val ∈ rawNear p.val → ∃ j, V[j]? = some q ∧ nm.testBit j = true

private theorem adjacentFringe {V : Array Plane} {N : Neighbors} {core : ℕ} (hn : NeighborOK V N core)
    {m : ℕ} (hm0 : m &&& core = m) {x y : Plane} (hx : x ∈ fromMask V m) (hy : y ∉ fromMask V m)
    (ha : lattice.Adj x y) :
    ∃ j, V[j]? = some y ∧ m.testBit j = false ∧ (fringe N m).testBit j = true := by
  obtain ⟨i,hi,hx⟩ := memMask.mp hx
  obtain ⟨nm,hm,hq⟩ := hn i x (subsetBit hm0 hi) hx
  obtain ⟨j,hj,hbit⟩ := hq y (nearComplete ha)
  refine ⟨j,hj,?_,orListBit.mpr ⟨nm,?_,hbit⟩⟩
  · cases e : m.testBit j
    · rfl
    · exact False.elim (hy (memMask.mpr ⟨j,e,hj⟩))
  · exact List.mem_map.mpr ⟨(i,nm),List.mem_filter.mpr ⟨hm,hi⟩,rfl⟩

private structure Move where
  orientation : ℕ
  dx : ℤ
  dy : ℤ
  pairs : IndexPairs

private def Move.map (r : Move) : lattice ≃g lattice := rule r.orientation r.dx r.dy
private def Move.domain (r : Move) : ℕ := inputMask r.pairs
private def Move.Valid (V W : Array Plane) (r : Move) : Prop :=
  ∀ ij ∈ r.pairs, ∃ x : Plane, V[ij.1]? = some x ∧ W[ij.2]? = some (r.map x)
private def Move.fits (m : ℕ) (r : Move) : Bool := m &&& r.domain == m
private def moveCover (m : ℕ) (rs : List Move) : ℕ :=
  m ||| (rs.map Move.domain).foldr (· ||| ·) 0

private theorem movePick {V : Array Plane} {N : Neighbors} {m core : ℕ} {rs : List Move}
    (hn : NeighborOK V N core) (hm0 : m &&& core = m) (hs : ∀ r ∈ rs, Move.fits m r = true)
    (hc : fringe N m &&& moveCover m rs = fringe N m)
    {x y : Plane} (hx : x ∈ fromMask V m) (hy : y ∉ fromMask V m)
    (ha : lattice.Adj x y) :
    ∃ j, V[j]? = some y ∧ ∃ r ∈ rs, (m ||| (1 <<< j)) &&& r.domain = m ||| (1 <<< j) := by
  obtain ⟨j, hj, hz, hb⟩ := adjacentFringe hn hm0 hx hy ha
  have hp := subsetBit hc hb
  simp only [moveCover,Nat.testBit_or,hz,Bool.false_or,orListBit] at hp
  obtain ⟨d,hd,hbit⟩ := hp
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hd
  exact ⟨j,hj,r,hr,fits_add (beq_iff_eq.mp (hs r hr)) hbit⟩

private theorem insertMask {V : Array Plane} {m i : ℕ} {y : Plane} (h : V[i]? = some y) :
    fromMask V (m ||| (1 <<< i)) = insert y (fromMask V m) := by
  rw [fromMask_or, fromMask_single h, Finset.union_comm, Finset.singleton_union]

private theorem exactMove {V W : Array Plane} {N : Neighbors} {m core : ℕ} {rs : List Move}
    (hn : NeighborOK V N core) (hm0 : m &&& core = m) (hs : ∀ r ∈ rs, Move.fits m r = true)
    (hc : fringe N m &&& moveCover m rs = fringe N m)
    (hv : ∀ r ∈ rs, Move.Valid V W r)
    {x y : Plane} (hx : x ∈ fromMask V m) (hy : y ∉ fromMask V m)
    (ha : lattice.Adj x y) :
    ∃ j, V[j]? = some y ∧ ∃ r ∈ rs,
       Img r.map (insert y (fromMask V m)) = fromMask W (imageMask r.pairs (m ||| (1 <<< j))) := by
  obtain ⟨j,hj,r,hr,hf⟩ := movePick hn hm0 hs hc hx hy ha
  refine ⟨j,hj,r,hr,?_⟩
  rw [← insertMask hj]
  exact imageMask_eq r.map r.pairs (hv r hr) _ hf


private def checkPair (V W : Array Plane) (r : Move) (ij : ℕ × ℕ) : Bool :=
  match V[ij.1]?, W[ij.2]? with
  | some p, some q => decide (q = r.map p)
  | _, _ => false

private theorem checkMove_sound {V W : Array Plane} {r : Move}
    (h : r.pairs.all (checkPair V W r) = true) : Move.Valid V W r := by
  intro ij hij
  have t := List.all_eq_true.mp h ij hij
  unfold checkPair at t
  cases hs : V[ij.1]? with
  | none => simp [hs] at t
  | some p =>
    cases ht : W[ij.2]? with
    | none => simp [hs,ht] at t
    | some q =>
      simp only [hs,ht,decide_eq_true_eq] at t
      exact ⟨p,rfl,congrArg some t⟩

private def fullMask (k : ℕ) : ℕ := (1 <<< k) - 1

private theorem fullBit {i k : ℕ} : (fullMask k).testBit i = true ↔ i < k := by
  rw [fullMask,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]

private def checkNearEntry (V : Array Plane) (i : ℕ) (nm : ℕ) : Bool :=
  match V[i]? with
  | none => false
  | some p => (rawNear p.val).all fun q => (List.range V.size).any fun j =>
      nm.testBit j && (V[j]?.map Subtype.val == some q)

private def checkNear (V : Array Plane) (k : ℕ) (N : Neighbors) : Bool :=
  (List.range k).all fun i => N.any fun ij => (i == ij.1) && checkNearEntry V i ij.2

private theorem checkNear_sound {V : Array Plane} {k : ℕ} {N : Neighbors}
    (h : checkNear V k N = true) : NeighborOK V N (fullMask k) := by
  intro i p hi hp
  have t := List.all_eq_true.mp h i (List.mem_range.mpr (fullBit.mp hi))
  obtain ⟨⟨j,nm⟩,hj,hq⟩ := List.any_eq_true.mp t
  simp only [Bool.and_eq_true,beq_iff_eq] at hq
  obtain ⟨rfl,hq⟩ := hq
  refine ⟨nm,hj,?_⟩
  intro q hq'
  unfold checkNearEntry at hq
  rw [hp] at hq
  obtain ⟨l,_,hl⟩ := List.any_eq_true.mp (List.all_eq_true.mp hq q.val hq')
  simp only [Bool.and_eq_true,beq_iff_eq] at hl
  refine ⟨l,?_,hl.1⟩
  cases hl' : V[l]? with
  | none => simp [hl'] at hl
  | some r =>
    have he : r.val = q.val := by simpa [hl'] using hl.2
    exact congrArg some (Subtype.ext he)


private def checkChild (accept : ℕ → Bool) (bound m : ℕ) (r : Move) (j : ℕ) : Bool :=
  let occ := m ||| (1 <<< j)
  let image := imageMask r.pairs occ
  (occ &&& r.domain == occ) && (image &&& bound == image) && accept image

private def checkRow (accept : ℕ → Bool) (N : Neighbors) (bound size m : ℕ)
    (rs : List Move) : Bool :=
  (List.range size).all fun j =>
    if (fringe N m).testBit j && !(m.testBit j) then rs.any (fun r => checkChild accept bound m r j)
    else true

private theorem checkedStep {V W : Array Plane} {N : Neighbors} {m core bound : ℕ}
    {rs : List Move} {accept : ℕ → Bool}
    (hn : NeighborOK V N core) (hm0 : m &&& core = m)
    (hc : checkRow accept N bound V.size m rs = true)
    (hv : ∀ r ∈ rs, Move.Valid V W r)
    {x y : Plane} (hx : x ∈ fromMask V m) (hy : y ∉ fromMask V m)
    (ha : lattice.Adj x y) :
    ∃ r : Move, ∃ t : ℕ, t &&& bound = t ∧ accept t = true ∧
      Img r.map (insert y (fromMask V m)) = fromMask W t := by
  obtain ⟨j,hj,hz,hb⟩ := adjacentFringe hn hm0 hx hy ha
  have jlt : j < V.size := by
    by_contra hn
    rw [getElem?_neg V j hn] at hj
    contradiction
  have h := List.all_eq_true.mp hc j (List.mem_range.mpr jlt)
  simp only [hb,hz,Bool.not_false,Bool.and_self,if_true] at h
  obtain ⟨r, hr, h⟩ := List.any_eq_true.mp h
  simp only [checkChild,Bool.and_eq_true,beq_iff_eq] at h
  refine ⟨r, _, h.1.2, h.2, ?_⟩
  rw [← insertMask hj]
  exact imageMask_eq r.map r.pairs (hv r hr) _ h.1.1

private def findMask (A : Array ℕ) (v : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel+1, lo, hi =>
    if lo < hi then
      let mid := (lo + hi) / 2
      match A[mid]? with
      | none => false
      | some x => if x == v then true else
        if v < x then findMask A v fuel lo mid else findMask A v fuel (mid+1) hi
    else false

private theorem findMask_sound {A : Array ℕ} {v fuel lo hi : ℕ}
    (h : findMask A v fuel lo hi = true) : ∃ i : ℕ, A[i]? = some v := by
  induction fuel generalizing lo hi with
  | zero => simp [findMask] at h
  | succ k ih =>
    unfold findMask at h
    split at h <;> try contradiction
    dsimp only at h
    cases hx : A[(lo + hi) / 2]? with
    | none => simp [hx] at h
    | some x =>
      simp only [hx] at h
      by_cases hv : x = v
      · exact ⟨_,hv ▸ hx⟩
      · simp only [beq_iff_eq, hv, if_false] at h
        split at h <;> exact ih h

private theorem connOne (x : Plane) : (lattice.induce ({x} : Set Plane)).Connected := by
  rw [SimpleGraph.induce_singleton_eq_top]
  exact SimpleGraph.connected_top

private theorem connInsert {S : Finset Plane} {x y : Plane}
    (hc : (lattice.induce (S : Set Plane)).Connected) (hx : x ∈ S) (ha : lattice.Adj x y) :
    (lattice.induce ((insert y S : Finset Plane) : Set Plane)).Connected := by
  rw [Finset.coe_insert,Set.insert_eq,Set.union_comm]
  exact SimpleGraph.connected_induce_union hc.preconnected (connOne y).preconnected hx rfl ha

private def stepAdj (p q : Plane) : Bool :=
  rawNear p.val |>.contains q.val

private theorem stepAdj_sound {p q : Plane} (h : stepAdj p q = true) : lattice.Adj p q := by
  have hm : q.val ∈ rawNear p.val := by simpa [stepAdj] using h
  have hp := p.property
  change height p.val = 0 ∨ height p.val = 1 at hp
  rw [lattice,SimpleGraph.fromRel_adj]
  constructor
  · intro he; subst q
    by_cases hz : height p.val = 0 <;>
      simp only [rawNear,hz,if_pos,if_neg,List.mem_cons,List.mem_nil_iff,or_false,Prod.ext_iff] at hm <;>
      rcases hm with hm|hm|hm <;> omega
  · by_cases hz : height p.val = 0
    · left
      simpa only [rawNear,hz,if_true,List.mem_cons,List.mem_nil_iff,or_false,delta,Prod.ext_iff] using hm
    · right
      simp only [rawNear,hz,if_false,List.mem_cons,List.mem_nil_iff,or_false,delta,Prod.ext_iff] at hm ⊢
      rcases hm with hm|hm|hm
      · exact Or.inl ⟨by omega,hm.2.1.symm,hm.2.2.symm⟩
      · exact Or.inr (Or.inl ⟨hm.1.symm,by omega,hm.2.2.symm⟩)
      · exact Or.inr (Or.inr ⟨hm.1.symm,hm.2.1.symm,by omega⟩)

private def checkConn (W : Array Plane) : ℕ → List (ℕ × ℕ) → ℕ → Bool
  | m, [], goal => m == goal
  | m, (i,j) :: rs, goal =>
    match W[i]?, W[j]? with
    | some x, some y => m.testBit i && stepAdj x y && checkConn W (m ||| (1 <<< j)) rs goal
    | _,_ => false

private theorem checkConn_sound {W : Array Plane} {m goal : ℕ} {es : List (ℕ × ℕ)}
    (h : checkConn W m es goal = true) (hc : (lattice.induce (fromMask W m : Set Plane)).Connected) :
    (lattice.induce (fromMask W goal : Set Plane)).Connected := by
  induction es generalizing m with
  | nil =>
    have he : m = goal := by simpa [checkConn] using h
    exact he ▸ hc
  | cons ij es ih =>
    rcases ij with ⟨i,j⟩
    unfold checkConn at h
    split at h
    · rename_i _ _ x y hx hy
      simp only [Bool.and_eq_true] at h
      apply ih h.2
      rw [insertMask hy]
      exact connInsert hc (memMask.mpr ⟨i,h.1.1,hx⟩) (stepAdj_sound h.1.2)
    · contradiction

private theorem connFromZero {W : Array Plane} {x : Plane} (h : W[0]? = some x) :
    (lattice.induce (fromMask W 1 : Set Plane)).Connected := by
  have ht := fromMask_single h
  change fromMask W 1 = {x} at ht
  rw [ht,Finset.coe_singleton]
  exact connOne x

private theorem cardMask_bound (W : Array Plane) (m : ℕ) : (fromMask W m).card ≤ W.size := by
  unfold fromMask
  apply le_trans Finset.card_image_le
  exact le_trans (Finset.card_filter_le _ _) (by simp)

private structure Layer where
  vertices : Array Plane
  cells : ℕ
  masks : ℕ → Prop

private def Layer.core (L : Layer) : ℕ := fullMask L.cells
private def Layer.container (L : Layer) : Finset Plane := fromMask L.vertices L.core
private def Layer.rows (L : Layer) : Set (Finset Plane) :=
  {S | ∃ m : ℕ, L.masks m ∧ m &&& L.core = m ∧ S = fromMask L.vertices m}

private theorem Layer.rowsSub {L : Layer} {S : Finset Plane} (h : S ∈ L.rows) :
    S ⊆ L.container := by
  obtain ⟨m,_,hs,rfl⟩ := h
  exact bits_subset hs

private def CanGrow (A B : Layer) : Prop :=
  ∀ R ∈ A.rows, ∀ x ∈ R, ∀ y ∉ R, lattice.Adj x y →
    ∃ f : lattice ≃g lattice, Img f (insert y R) ∈ B.rows

private theorem canGrowRows {A B : Layer} {N : Neighbors} {ok : ℕ → Bool}
    (hn : NeighborOK A.vertices N A.core)
    (hOk : ∀ t, ok t = true → B.masks t)
    (h : ∀ m, A.masks m → ∃ rs : List Move,
      checkRow ok N B.core A.vertices.size m rs = true ∧
      ∀ r ∈ rs, Move.Valid A.vertices B.vertices r) : CanGrow A B := by
  intro R hr x hx y hy ha
  obtain ⟨m,hm,hm0,rfl⟩ := hr
  obtain ⟨rs,hck,hv⟩ := h m hm
  obtain ⟨r,t,ht,hb,he⟩ := checkedStep hn hm0 hck hv hx hy ha
  exact ⟨r.map,t,hOk t hb,ht,he⟩

private theorem imageBelow {d m : ℕ} {ts : IndexPairs}
    (h : ∀ ij ∈ ts, d.testBit ij.2 = true) : imageMask ts m &&& d = imageMask ts m := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and]
  cases hb : (imageMask ts m).testBit i
  · rfl
  · obtain ⟨ij,hij,rfl⟩ := List.mem_map.mp (bitMask.mp hb)
    rw [h ij (List.mem_filter.mp hij).1]
    rfl

private theorem canGrowFinal {A B : Layer} {N : Neighbors}
    (hn : NeighborOK A.vertices N A.core)
    (hOk : ∀ t, B.masks t)
    (h : ∀ m, A.masks m → ∃ rs : List Move,
      (∀ r ∈ rs, Move.fits m r = true) ∧
      fringe N m &&& moveCover m rs = fringe N m ∧
      ∀ r ∈ rs, Move.Valid A.vertices B.vertices r ∧
        ∀ ij ∈ r.pairs, B.core.testBit ij.2 = true) : CanGrow A B := by
  intro R hr x hx y hy ha
  obtain ⟨m,hm,hm0,rfl⟩ := hr
  obtain ⟨rs,hs,hc,hv⟩ := h m hm
  obtain ⟨j,hj,r,hr,he⟩ := exactMove hn hm0 hs hc (fun r hr => (hv r hr).1) hx hy ha
  exact ⟨r.map,_,hOk _,imageBelow (hv r hr).2,he⟩

set_option maxHeartbeats 450000 in
private theorem layerCover (L : ℕ → Layer) (cap : ℕ)
    (hZero : (L 1).vertices[0]? = some zeroPt)
    (hOne : (L 1).masks 1) (hOneCore : 1 &&& (L 1).core = 1)
    (h : ∀ k, 1 ≤ k → k < cap → CanGrow (L k) (L (k+1)))
    (n : ℕ) (hn : n ≤ cap) (P : Finset Plane) (hp : P.card = n)
    (hc : (lattice.induce (P : Set Plane)).Connected) :
    ∃ g : lattice ≃g lattice, ∀ x ∈ P, g x ∈ (L n).container := by
  have one (x : Plane) : ∃ f : lattice ≃g lattice, Img f {x} ∈ (L 1).rows := by
    obtain ⟨f,hf⟩ := transitivePts x
    refine ⟨f,1,hOne,hOneCore,?_⟩
    change Img f {x} = fromMask (L 1).vertices (1 <<< 0)
    rw [fromMask_single hZero]
    simp [Img,hf]
  have grow (R : Finset Plane) (hR : R ∈ (L R.card).rows) (hLt : R.card < cap) :
      ∀ x ∈ R, ∀ y ∉ R, lattice.Adj x y →
        ∃ f : lattice ≃g lattice, Img f (insert y R) ∈ (L (R.card+1)).rows := by
    intro x hx y hy ha
    exact h R.card (Finset.card_pos.mpr ⟨x,hx⟩) hLt R hR x hx y hy ha
  obtain ⟨f,himg⟩ := classify lattice cap (fun k => (L k).rows) one grow hc (hp.symm ▸ hn)
  rw [hp] at himg
  exact ⟨f,fun x hx => Layer.rowsSub himg (Finset.mem_map.mpr ⟨x,hx,rfl⟩)⟩

private def regionLayer (V : Array Plane) (k : ℕ) (D : Set ℕ) : Layer :=
  ⟨V,k,fun m => ∃ g ∈ D, m &&& g = m⟩

private theorem maskTrans {m g d : ℕ} (hm : m &&& g = m) (hg : g &&& d = g) :
    m &&& d = m := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and]
  cases hi : m.testBit i
  · rfl
  · rw [subsetBit hg (subsetBit hm hi)]
    rfl

private theorem fringeMono {N : Neighbors} {m g i : ℕ} (hm : m &&& g = m)
    (hi : (fringe N m).testBit i = true) : (fringe N g).testBit i = true := by
  obtain ⟨t,ht,hi⟩ := orListBit.mp hi
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
  obtain ⟨hp,hb⟩ := List.mem_filter.mp hp
  exact orListBit.mpr ⟨_,List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨hp,subsetBit hm hb⟩,rfl⟩,hi⟩

private def coverDomains (rs : List Move) : ℕ := (rs.map Move.domain).foldr (· ||| ·) 0

private theorem growRegions {V W : Array Plane} {k l : ℕ} {S T : Set ℕ} {N : Neighbors}
    (hn : NeighborOK V N (fullMask k))
    (h : ∀ g ∈ S, ∃ rs : List Move,
      (∀ r ∈ rs, Move.fits g r = true) ∧
      fringe N g &&& coverDomains rs = fringe N g ∧
      ∀ r ∈ rs, ∃ t ∈ T, t &&& fullMask l = t ∧ Move.Valid V W r ∧
        ∀ ij ∈ r.pairs, t.testBit ij.2 = true) :
    CanGrow (regionLayer V k S) (regionLayer W l T) := by
  intro R hR x hx y hy ha
  obtain ⟨m,⟨g,hg,hm⟩,hm0,rfl⟩ := hR
  obtain ⟨rs,hs,hc,hv⟩ := h g hg
  obtain ⟨j,hj,_,hb⟩ := adjacentFringe hn hm0 hx hy ha
  have ht := subsetBit hc (fringeMono hm hb)
  obtain ⟨d,hd,hd'⟩ := orListBit.mp ht
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hd
  obtain ⟨t,ht,ht0,hvalid,himg⟩ := hv r hr
  have hfit : m &&& r.domain = m := maskTrans hm (beq_iff_eq.mp (hs r hr))
  have he := imageMask_eq r.map r.pairs hvalid _ (fits_add hfit hd')
  rw [insertMask hj] at he
  have hb' := imageBelow (m := m ||| (1 <<< j)) himg
  exact ⟨r.map,_,⟨t,ht,hb'⟩,maskTrans hb' ht0,he⟩

private def trimMove (r : Move) (g : ℕ) : Move :=
  { r with pairs := r.pairs.filter fun ij => g.testBit ij.2 }

private theorem trimMove_valid {V W : Array Plane} {r : Move} {g : ℕ}
    (h : Move.Valid V W r) : Move.Valid V W (trimMove r g) := by
  intro ij hij
  exact h ij (List.mem_filter.mp hij).1

private theorem trimMove_bit {r : Move} {g : ℕ} {ij : ℕ × ℕ}
    (h : ij ∈ (trimMove r g).pairs) : g.testBit ij.2 = true :=
  (List.mem_filter.mp h).2

private abbrev Route := ℕ × ℕ
private abbrev RegionRow := ℕ × List Route
private structure Registry where
  count : ℕ
  word : ℕ

private def guardAt (A : Registry) (j : ℕ) : ℕ := (A.word >>> (45*j)) &&& fullMask 45
private def registered (A : Registry) : Set ℕ := {g | ∃ j < A.count, guardAt A j = g}

private def chooseMove (M : Array Move) (B : Registry) (l : ℕ) (rt : Route) : Option (Move × ℕ) :=
  match M[rt.1]? with
  | none => none
  | some r =>
    let t := guardAt B rt.2
    if rt.2 < B.count && t &&& fullMask l == t then some (trimMove r t,t) else none

private theorem chooseMove_sound {V W : Array Plane} {M : Array Move} {B : Registry}
    {l : ℕ} {rt : Route} {r : Move} {t : ℕ}
    (hv : ∀ q ∈ M, Move.Valid V W q)
    (h : chooseMove M B l rt = some (r,t)) :
    t ∈ registered B ∧ t &&& fullMask l = t ∧ Move.Valid V W r ∧
      ∀ ij ∈ r.pairs, t.testBit ij.2 = true := by
  unfold chooseMove at h
  cases hm : M[rt.1]? with
  | none => simp [hm] at h
  | some a =>
    simp only [hm] at h
    split at h
    · rename_i htest
      obtain ⟨eq₁,eq₂⟩ := Prod.mk.inj (Option.some.inj h)
      subst r; subst t
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at htest
      exact ⟨⟨rt.2,htest.1,rfl⟩,htest.2,trimMove_valid (hv a (Array.mem_of_getElem? hm)),
        fun _ hi => trimMove_bit hi⟩
    · contradiction

private def gatherMoves (M : Array Move) (B : Registry) (l : ℕ) : List Route → Option (List (Move × ℕ))
  | [] => some []
  | q :: qs => do
    let r ← chooseMove M B l q
    let rs ← gatherMoves M B l qs
    return r :: rs

private theorem gatherMoves_sound {V W : Array Plane} {M : Array Move} {B : Registry}
    {l : ℕ} {qs : List Route} {out : List (Move × ℕ)}
    (hv : ∀ r ∈ M, Move.Valid V W r)
    (h : gatherMoves M B l qs = some out) :
    ∀ rt ∈ out, rt.2 ∈ registered B ∧ rt.2 &&& fullMask l = rt.2 ∧
      Move.Valid V W rt.1 ∧ ∀ ij ∈ rt.1.pairs, rt.2.testBit ij.2 = true := by
  induction qs generalizing out with
  | nil => simp_all [gatherMoves]
  | cons q qs ih =>
    cases hq : chooseMove M B l q with
    | none => simp [gatherMoves,hq] at h
    | some rt =>
      cases hs : gatherMoves M B l qs with
      | none => simp [gatherMoves,hq,hs] at h
      | some rs =>
        simp only [gatherMoves,hq,hs] at h
        change some (rt :: rs) = some out at h
        obtain rfl := Option.some.inj h
        intro z hz
        rcases List.mem_cons.mp hz with rfl|hz
        · exact chooseMove_sound hv hq
        · exact ih hs _ hz

private def checkRegion (M : Array Move) (B : Registry) (l : ℕ) (N : Neighbors) (row : RegionRow) : Bool :=
  match gatherMoves M B l row.2 with
  | none => false
  | some rs =>
    let ds := rs.map (fun x => x.1.domain)
    let f := fringe N row.1
    ds.all (fun d => row.1 &&& d == row.1) && (f &&& ds.foldr (· ||| ·) 0 == f)

private theorem regionRow_sound {V W : Array Plane} {M : Array Move} {B : Registry}
    {N : Neighbors} {l : ℕ} {row : RegionRow}
    (hM : ∀ r ∈ M, Move.Valid V W r) (h : checkRegion M B l N row = true) :
    ∃ rs : List Move, (∀ r ∈ rs, Move.fits row.1 r = true) ∧
      fringe N row.1 &&& coverDomains rs = fringe N row.1 ∧
      ∀ r ∈ rs, ∃ t ∈ registered B, t &&& fullMask l = t ∧ Move.Valid V W r ∧
        ∀ ij ∈ r.pairs, t.testBit ij.2 = true := by
  unfold checkRegion at h
  cases hr : gatherMoves M B l row.2 with
  | none => simp [hr] at h
  | some rs =>
    simp only [hr,Bool.and_eq_true,beq_iff_eq,List.all_map] at h
    refine ⟨rs.map Prod.fst,?_,?_,?_⟩
    · intro r hr
      obtain ⟨rt,ht,rfl⟩ := List.mem_map.mp hr
      exact List.all_eq_true.mp h.1 _ ht
    · simpa only [coverDomains,List.map_map,Function.comp_def] using h.2
    · intro r hr'
      obtain ⟨rt,ht,rfl⟩ := List.mem_map.mp hr'
      exact ⟨rt.2,gatherMoves_sound hM hr rt ht⟩

private def checkShard (M : Array Move) (A B : Registry) (l : ℕ) (N : Neighbors)
    (o : ℕ) (rows : List (List Route)) : Bool :=
  (List.range 16).all fun j =>
    if 16*o+j < A.count then
      match rows[j]? with
      | some rs => checkRegion M B l N (guardAt A (16*o+j),rs)
      | none => false
    else true

set_option maxHeartbeats 450000 in
private theorem checkRegions_sound {V W : Array Plane} {N : Neighbors} {k l : ℕ}
    {M : Array Move} {A B : Registry} {parts : ℕ → List (List Route)}
    (hn : checkNear V k N = true)
    (hM : M.all (fun r => r.pairs.all (checkPair V W r)) = true)
    (hparts : ∀ o, 16*o < A.count → checkShard M A B l N o (parts o) = true) :
    CanGrow (regionLayer V k (registered A)) (regionLayer W l (registered B)) := by
  apply growRegions (checkNear_sound hn)
  rintro g ⟨i,hi,rfl⟩
  have he : 16*(i/16)+i%16 = i := by omega
  have ho : 16*(i/16)<A.count := by omega
  have h := List.all_eq_true.mp (hparts (i/16) ho) (i%16) (List.mem_range.mpr (by omega))
  rw [he, if_pos hi] at h
  cases hr : (parts (i/16))[i%16]? with
  | none => simp [hr] at h
  | some rs =>
    simp only [hr] at h
    exact regionRow_sound (fun r hr => checkMove_sound (Array.all_eq_true_iff_forall_mem.mp hM _ hr)) h

private theorem cardCore (V : Array Plane) (k : ℕ) :
    (fromMask V (fullMask k)).card ≤ k := by
  unfold fromMask
  refine le_trans Finset.card_image_le (le_trans ?_ (Finset.card_range k).le)
  apply Finset.card_le_card_of_injOn (fun i : Fin V.size => i.val)
  · intro i hi
    exact Finset.mem_range.mpr (fullBit.mp (Finset.mem_filter.mp hi).2)
  · intro i _ j _ he
    exact Fin.ext he

private theorem containerEvidence (V : Array Plane) (k : ℕ) (D : Set ℕ) (bs : List (ℕ × ℕ))
    {x : Plane} (hx : V[0]? = some x) (ht : checkConn V 1 bs (fullMask k) = true) :
    (regionLayer V k D).container.card ≤ k ∧
      (lattice.induce ((regionLayer V k D).container : Set Plane)).Connected :=
  ⟨cardCore V k,checkConn_sound ht (connFromZero hx)⟩

private theorem coverFromLayers (L : ℕ → Layer) (cap : ℕ)
    (hZero : (L 1).vertices[0]? = some zeroPt) (hOne : (L 1).masks 1)
    (hOneCore : 1 &&& (L 1).core = 1)
    (hg : ∀ k, 1 ≤ k → k < cap → CanGrow (L k) (L (k + 1)))
    (ht : ∀ n : ℕ, 2 ≤ n → n ≤ cap →
      (L n).container.card ≤ (n ^ 2 + 2 * n + 4) / 5 ∧
        (lattice.induce ((L n).container : Set Plane)).Connected) :
    ∀ n : ℕ, 2 ≤ n → n ≤ cap →
      ∃ S : Finset Plane, S.card ≤ (n ^ 2 + 2 * n + 4) / 5 ∧
      (lattice.induce (S : Set Plane)).Connected ∧
      ∀ P : Finset Plane, P.card = n → (lattice.induce (P : Set Plane)).Connected →
        ∃ g : lattice ≃g lattice, ∀ x ∈ P, g x ∈ S := by
  intro n hn hcap
  exact ⟨(L n).container,(ht n hn hcap).1,(ht n hn hcap).2,
    layerCover L cap hZero hOne hOneCore hg n hcap⟩
private def v1 : Array Plane := #[⟨(0,0,0),by decide⟩, ⟨(0,0,1),by decide⟩, ⟨(0,1,0),by decide⟩, ⟨(1,0,0),by decide⟩]

private def b1 : Registry := ⟨1, 0x1⟩

private def m1 : Array Move := #[⟨0,0,0,[(0,0), (3,1)]⟩, ⟨2,0,0,[(0,0), (2,1)]⟩, ⟨4,0,0,[(0,0), (1,1)]⟩]

private def n1 : Neighbors := [(0,14)]

private def x1_0 : List (List Route) := [[(0,0), (1,0), (2,0)]]

private def parts1 : ℕ → List (List Route)
  | 0 => x1_0
  | _ => []

private def L1 : Layer := regionLayer v1 1 (registered b1)

private def v2 : Array Plane := #[⟨(0,0,0),by decide⟩, ⟨(1,0,0),by decide⟩, ⟨(0,0,1),by decide⟩, ⟨(0,1,0),by decide⟩, ⟨(1,(-1),0),by decide⟩, ⟨(1,0,(-1)),by decide⟩]

private def b2 : Registry := ⟨1, 0x3⟩

private def m2 : Array Move := #[⟨0,0,0,[(0,0), (1,2), (3,1)]⟩, ⟨1,0,0,[(0,0), (1,2), (2,1)]⟩, ⟨6,0,0,[(0,2), (1,0), (4,1)]⟩, ⟨7,0,0,[(0,2), (1,0), (5,1)]⟩]

private def n2 : Neighbors := [(0,14), (1,49)]

private def x2_0 : List (List Route) := [[(0,0), (1,0), (2,0), (3,0)]]

private def parts2 : ℕ → List (List Route)
  | 0 => x2_0
  | _ => []

private def tree2 : List (ℕ × ℕ) := [(0,1)]

private def L2 : Layer := regionLayer v2 2 (registered b2)

private def v3 : Array Plane := #[⟨(0,0,0),by decide⟩, ⟨(0,1,0),by decide⟩, ⟨(1,0,0),by decide⟩, ⟨((-1),1,0),by decide⟩, ⟨(0,0,1),by decide⟩, ⟨(0,1,(-1)),by decide⟩, ⟨(1,(-1),0),by decide⟩, ⟨(1,0,(-1)),by decide⟩]

private def b3 : Registry := ⟨1, 0x7⟩

private def m3 : Array Move := #[⟨0,1,0,[(0,1), (1,3), (2,4), (3,0), (4,2)]⟩, ⟨5,1,0,[(0,1), (1,3), (2,2), (4,4), (5,0)]⟩, ⟨8,0,1,[(0,3), (1,0), (2,1), (6,4), (7,2)]⟩]

private def n3 : Neighbors := [(0,22), (1,41), (2,193)]

private def x3_0 : List (List Route) := [[(0,1), (0,2), (2,1), (2,0), (1,0)]]

private def parts3 : ℕ → List (List Route)
  | 0 => x3_0
  | _ => []

private def tree3 : List (ℕ × ℕ) := [(0,2), (0,1)]

private def L3 : Layer := regionLayer v3 3 (registered b3)

private def v4 : Array Plane := #[⟨(0,1,(-1)),by decide⟩, ⟨(1,0,(-1)),by decide⟩, ⟨(1,0,0),by decide⟩, ⟨(1,1,(-1)),by decide⟩, ⟨(2,0,(-1)),by decide⟩, ⟨(0,0,0),by decide⟩, ⟨(0,1,0),by decide⟩, ⟨(0,2,(-1)),by decide⟩, ⟨(1,(-1),0),by decide⟩, ⟨(1,1,(-2)),by decide⟩, ⟨(2,(-1),(-1)),by decide⟩, ⟨(2,0,(-2)),by decide⟩]

private def b4 : Registry := ⟨3, 0x78000000000360000000000f⟩

private def m4 : Array Move := #[⟨0,-1,1,[(1,0), (2,1), (3,2), (4,5), (10,3)]⟩, ⟨0,0,0,[(0,0), (1,3), (2,4), (3,5), (4,6), (6,1), (7,2)]⟩, ⟨1,-1,2,[(1,0), (2,2), (3,1), (4,5), (11,3)]⟩, ⟨1,0,1,[(1,3), (2,5), (3,4), (4,6), (5,0), (6,1)]⟩, ⟨3,0,2,[(1,0), (2,2), (3,5), (4,1), (9,3)]⟩, ⟨3,1,1,[(1,3), (2,5), (3,6), (4,4), (8,0)]⟩, ⟨6,1,1,[(0,6), (1,5), (3,3), (4,0), (9,4), (10,2), (11,1)]⟩, ⟨9,0,0,[(0,1), (1,5), (2,3), (3,0), (5,4), (8,6), (9,2)]⟩]

private def n4 : Neighbors := [(0,200), (1,28), (2,290), (3,515), (4,3074)]

private def x4_0 : List (List Route) := [[(1,5), (1,1), (1,2), (7,1), (7,3), (7,0)], [(1,5), (1,3), (1,4), (6,5), (6,4), (6,3)], [(1,5), (0,0), (2,0), (3,5), (4,0), (5,5)]]

private def parts4 : ℕ → List (List Route)
  | 0 => x4_0
  | _ => []

private def tree4 : List (ℕ × ℕ) := [(0,3), (3,1), (1,4), (1,2)]

private def L4 : Layer := regionLayer v4 5 (registered b4)

private def v5 : Array Plane := #[⟨(0,1,(-1)),by decide⟩, ⟨(0,1,0),by decide⟩, ⟨(0,2,(-1)),by decide⟩, ⟨(1,0,(-1)),by decide⟩, ⟨(1,0,0),by decide⟩, ⟨(1,1,(-1)),by decide⟩, ⟨(2,0,(-1)),by decide⟩, ⟨((-1),1,0),by decide⟩, ⟨((-1),2,(-1)),by decide⟩, ⟨(0,0,0),by decide⟩, ⟨(0,2,(-2)),by decide⟩, ⟨(1,(-1),0),by decide⟩, ⟨(1,1,(-2)),by decide⟩, ⟨(2,(-1),(-1)),by decide⟩, ⟨(2,0,(-2)),by decide⟩]

private def b5 : Registry := ⟨6, 0xf20000000006d000000000358000000000f4000000000760000000002f⟩

private def m5 : Array Move := #[⟨0,1,0,[(0,3), (1,4), (2,5), (3,6), (4,7), (5,8), (6,9), (7,0), (8,1), (9,2)]⟩, ⟨1,0,2,[(0,0), (3,3), (4,5), (5,4), (6,8), (9,1), (12,2), (14,6)]⟩, ⟨2,1,0,[(0,6), (1,7), (2,9), (3,3), (4,4), (5,8), (6,5), (9,2), (11,0), (13,1)]⟩, ⟨3,0,2,[(0,3), (1,5), (2,8), (3,0), (5,4), (9,1), (10,6), (12,2)]⟩, ⟨4,2,0,[(0,2), (1,7), (3,3), (4,8), (5,4), (6,5), (9,6), (12,0), (14,1)]⟩, ⟨5,2,0,[(0,3), (1,8), (2,5), (3,2), (4,7), (5,4), (9,6), (10,1), (12,0)]⟩, ⟨6,1,2,[(0,8), (2,6), (3,5), (5,3), (6,1), (8,9), (10,7), (12,4)]⟩, ⟨8,1,2,[(0,5), (2,1), (3,8), (5,3), (6,6), (12,4), (13,9), (14,7)]⟩, ⟨9,1,0,[(0,4), (1,2), (2,0), (3,8), (4,6), (5,3), (9,7), (11,9), (12,5)]⟩]

private def n5 : Neighbors := [(0,38), (1,641), (2,1281), (3,112), (4,2568), (5,4105), (6,24584)]

private def x5_0 : List (List Route) := [[(0,9), (0,13), (0,3), (0,4), (0,5), (3,3), (3,2)], [(0,9), (0,14), (0,6), (0,7), (8,11), (8,5)], [(2,14), (2,13), (2,11), (2,10), (5,1), (5,0), (0,8)], [(0,13), (0,14), (0,10), (0,11), (4,0), (4,1), (2,8)], [(2,15), (6,12), (6,8), (6,4), (2,13), (2,12), (7,8)], [(2,9), (2,13), (2,5), (2,3), (2,4), (1,2), (1,3)]]

private def parts5 : ℕ → List (List Route)
  | 0 => x5_0
  | _ => []

private def tree5 : List (ℕ × ℕ) := [(0,5), (0,2), (0,1), (5,3), (3,6), (3,4)]

private def L5 : Layer := regionLayer v5 7 (registered b5)

private def v6 : Array Plane := #[⟨(0,1,(-1)),by decide⟩, ⟨(0,2,(-2)),by decide⟩, ⟨(1,0,(-1)),by decide⟩, ⟨(1,1,(-2)),by decide⟩, ⟨(1,1,(-1)),by decide⟩, ⟨(1,2,(-2)),by decide⟩, ⟨(2,0,(-2)),by decide⟩, ⟨(2,0,(-1)),by decide⟩, ⟨(2,1,(-2)),by decide⟩, ⟨(3,0,(-2)),by decide⟩, ⟨(0,1,0),by decide⟩, ⟨(0,2,(-1)),by decide⟩, ⟨(0,3,(-2)),by decide⟩, ⟨(1,0,0),by decide⟩, ⟨(1,2,(-3)),by decide⟩, ⟨(2,(-1),(-1)),by decide⟩, ⟨(2,1,(-3)),by decide⟩, ⟨(3,(-1),(-2)),by decide⟩, ⟨(3,0,(-3)),by decide⟩]

private def b6 : Registry := ⟨16, 0x1f4000000000f60000000006f00000000036a000000001ae000000000d64000000003f0000000001ea000000000ee000000000764000000002f80000000017a000000000bc8000000004f40000000017c000000000bd⟩

private def m6 : Array Move := #[⟨0,-1,0,[(3,0), (4,1), (5,3), (6,5), (8,7), (9,10), (14,2), (16,6), (18,9)]⟩, ⟨0,-1,1,[(2,0), (3,2), (4,3), (5,4), (6,6), (7,7), (8,8), (9,11), (13,1), (15,5), (17,9)]⟩, ⟨0,0,0,[(0,0), (1,2), (2,5), (3,6), (4,7), (5,8), (6,9), (7,10), (8,11), (9,12), (10,1), (11,3), (12,4)]⟩, ⟨2,0,-1,[(3,5), (5,10), (6,0), (7,1), (8,7), (9,3), (14,9), (16,6), (18,2)]⟩, ⟨2,0,0,[(0,5), (1,9), (2,0), (3,6), (4,7), (5,11), (6,2), (7,3), (8,8), (9,4), (11,10), (12,12), (13,1)]⟩, ⟨2,1,-1,[(2,5), (3,9), (4,10), (5,12), (6,6), (7,7), (8,11), (9,8), (15,0), (17,2)]⟩, ⟨3,0,2,[(0,6), (1,9), (2,0), (3,5), (4,7), (5,10), (7,1), (10,8), (11,11), (12,12), (13,3)]⟩, ⟨3,0,3,[(2,2), (3,6), (4,8), (5,11), (6,0), (7,3), (8,7), (9,1), (13,4), (14,9), (16,5)]⟩, ⟨5,2,0,[(0,6), (1,2), (2,5), (3,0), (4,7), (5,3), (8,1), (10,11), (11,8), (12,4), (13,10)]⟩, ⟨6,1,2,[(0,11), (1,10), (2,8), (3,7), (4,6), (5,5), (6,3), (7,2), (8,0), (11,9), (15,4), (16,1)]⟩, ⟨6,2,2,[(1,12), (3,11), (5,9), (6,8), (8,6), (9,2), (14,10), (16,7), (17,4), (18,3)]⟩, ⟨7,1,-1,[(0,10), (1,11), (3,7), (4,5), (5,6), (6,1), (8,0), (11,9), (14,8), (16,3)]⟩, ⟨7,2,-1,[(0,12), (2,10), (3,11), (4,9), (6,7), (7,5), (8,6), (9,0), (16,8), (17,1), (18,3)]⟩, ⟨8,1,2,[(0,8), (1,3), (2,11), (3,7), (4,6), (5,0), (6,10), (7,9), (8,5), (11,2), (14,1), (15,12)]⟩, ⟨9,1,-1,[(1,1), (2,10), (3,7), (4,5), (5,0), (6,11), (7,9), (8,6), (14,3), (15,12), (16,8)]⟩, ⟨10,-2,2,[(0,3), (1,8), (2,1), (3,7), (4,0), (5,6), (8,5), (11,2), (14,11), (16,10)]⟩, ⟨10,-2,3,[(0,4), (2,3), (3,8), (4,2), (6,7), (7,0), (8,6), (9,5), (15,1), (16,11), (18,10)]⟩]

private def n6 : Neighbors := [(0,3088), (1,6176), (2,8336), (3,304), (4,13), (5,16394), (6,896), (7,32836), (8,65608), (9,393280)]

private def x6_0 : List (List Route) := [[(13,21), (13,32), (13,24), (13,20), (13,19), (13,39), (6,6), (6,5)], [(4,18), (4,16), (4,21), (4,28), (4,35), (4,15), (13,15), (13,35)], [(2,13), (2,24), (2,26), (2,12), (2,14), (15,8), (15,5), (8,5)], [(2,20), (2,24), (2,32), (2,39), (2,19), (2,21), (11,6), (11,5)], [(2,20), (2,25), (2,33), (2,40), (2,22), (2,23), (11,12), (11,8)], [(4,13), (4,20), (4,10), (4,11), (4,9), (7,20), (7,13)], [(2,29), (2,32), (2,42), (2,27), (2,28), (16,1), (16,11)], [(1,2), (1,10), (1,0), (1,3), (9,10), (9,0)], [(14,27), (14,17), (14,15), (14,34), (14,19), (2,43), (2,30), (2,31)], [(14,17), (14,29), (14,18), (14,36), (14,24), (2,32), (2,44)], [(2,36), (2,39), (2,42), (2,34), (2,35), (12,39), (12,34), (12,35)], [(12,42), (12,29), (12,32), (12,27), (12,28), (4,11), (4,1)], [(2,40), (2,43), (2,37), (2,38), (10,43), (10,40), (10,38), (10,37)], [(2,39), (2,40), (2,41), (2,44), (0,4), (0,5), (0,7), (5,43)], [(12,36), (12,29), (12,24), (12,17), (12,18), (5,44), (5,32)], [(5,41), (5,44), (5,39), (5,40), (3,7), (3,5), (3,4), (2,43)]]

private def parts6 : ℕ → List (List Route)
  | 0 => x6_0
  | _ => []

private def tree6 : List (ℕ × ℕ) := [(0,4), (4,2), (4,3), (2,7), (3,8), (3,5), (7,6), (5,1), (6,9)]

private def L6 : Layer := regionLayer v6 10 (registered b6)

private def v7 : Array Plane := #[⟨(0,1,(-1)),by decide⟩, ⟨(0,1,0),by decide⟩, ⟨(0,2,(-2)),by decide⟩, ⟨(0,2,(-1)),by decide⟩, ⟨(0,3,(-2)),by decide⟩, ⟨(1,0,(-1)),by decide⟩, ⟨(1,1,(-2)),by decide⟩, ⟨(1,1,(-1)),by decide⟩, ⟨(1,2,(-2)),by decide⟩, ⟨(2,0,(-2)),by decide⟩, ⟨(2,0,(-1)),by decide⟩, ⟨(2,1,(-2)),by decide⟩, ⟨(3,0,(-2)),by decide⟩, ⟨((-1),1,0),by decide⟩, ⟨((-1),2,(-1)),by decide⟩, ⟨((-1),3,(-2)),by decide⟩, ⟨(0,0,0),by decide⟩, ⟨(0,3,(-3)),by decide⟩, ⟨(1,0,0),by decide⟩, ⟨(1,2,(-3)),by decide⟩, ⟨(2,(-1),(-1)),by decide⟩, ⟨(2,1,(-3)),by decide⟩, ⟨(3,(-1),(-2)),by decide⟩, ⟨(3,0,(-3)),by decide⟩]

private def b7 : Registry := ⟨45, 0x1fc000000000fa2000000007b04000000037c000000001bc400000000de0800000006d500000000369800000001ae100000000d64800000006b0c00000001f8800000000fc1000000007aa000000003d3000000001dc200000000ec900000000761800000003784000000017c800000000be1000000005ea000000002f300000000179200000000bc5000000005e1800000002ba4000000015c600000000acd000000005658000000027a4000000013ca000000009e3000000004ea8000000027340000000138e000000008eb0000000035580000000178c000000009d6000000004af000000000f6800000000774000000003ae000000001cf⟩

private def m7 : Array Move := #[⟨0,1,0,[(2,1), (4,3), (6,4), (7,5), (8,7), (9,9), (10,10), (11,12), (12,14), (15,0), (17,2), (19,6), (21,11)]⟩, ⟨0,1,1,[(0,1), (2,2), (3,3), (5,4), (6,6), (7,7), (8,8), (9,11), (10,12), (11,13), (12,15), (14,0), (18,5), (20,9)]⟩, ⟨0,2,0,[(0,4), (1,5), (2,6), (3,7), (4,8), (5,9), (6,11), (7,12), (8,13), (10,14), (11,15), (14,1), (15,2), (18,10)]⟩, ⟨1,1,3,[(0,1), (1,3), (5,6), (6,4), (7,7), (8,5), (9,11), (10,13), (11,12), (12,15), (13,0), (16,2), (18,8), (21,9)]⟩, ⟨1,2,2,[(0,4), (1,7), (3,5), (5,11), (6,9), (7,12), (8,10), (10,15), (11,14), (13,1), (16,6), (18,13)]⟩, ⟨2,1,0,[(2,9), (3,10), (4,14), (6,4), (7,5), (8,12), (9,1), (11,7), (12,3), (19,11), (21,6), (22,0), (23,2)]⟩, ⟨2,1,1,[(0,4), (1,5), (2,11), (3,12), (4,15), (5,1), (6,6), (7,7), (8,13), (9,2), (10,3), (11,8), (14,9), (20,0)]⟩, ⟨2,2,0,[(0,9), (1,10), (3,14), (5,4), (6,11), (7,12), (8,15), (9,6), (10,7), (11,13), (12,8), (18,5), (20,1), (22,2)]⟩, ⟨3,1,3,[(0,6), (1,8), (2,11), (3,13), (4,15), (5,1), (6,4), (7,7), (8,12), (11,5), (16,2), (18,3), (19,9)]⟩, ⟨4,3,1,[(0,4), (1,12), (3,5), (5,6), (6,1), (7,7), (9,2), (10,8), (11,3), (13,9), (16,11), (18,13), (21,0)]⟩, ⟨4,4,0,[(0,9), (1,14), (3,10), (5,11), (6,4), (7,12), (8,5), (9,6), (10,13), (11,7), (12,8), (18,15), (21,1), (23,2)]⟩, ⟨4,4,1,[(0,11), (1,15), (2,4), (3,12), (4,5), (6,6), (7,13), (8,7), (11,8), (14,9), (19,1), (21,2)]⟩, ⟨5,3,1,[(0,6), (1,13), (2,2), (3,8), (5,4), (6,1), (7,7), (8,3), (10,5), (16,11), (18,12), (19,0)]⟩, ⟨5,4,0,[(0,11), (1,15), (2,6), (3,13), (4,8), (5,9), (6,4), (7,12), (8,7), (10,10), (11,5), (17,2), (18,14), (19,1)]⟩, ⟨5,4,1,[(5,11), (6,6), (7,13), (8,8), (9,4), (10,12), (11,7), (12,5), (18,15), (19,2), (20,9), (21,1)]⟩, ⟨6,1,3,[(0,7), (1,6), (2,5), (3,4), (5,3), (7,1), (10,0), (13,13), (14,12), (15,10), (16,8), (18,2)]⟩, ⟨6,2,3,[(0,13), (2,12), (3,11), (4,9), (5,8), (6,7), (7,6), (8,4), (9,3), (10,2), (11,1), (12,0), (14,15), (15,14), (17,10), (19,5)]⟩, ⟨6,3,2,[(0,15), (2,14), (5,13), (6,12), (7,11), (8,9), (9,7), (10,6), (11,4), (12,1), (19,10), (20,8), (21,5), (22,3)]⟩, ⟨7,2,0,[(0,12), (1,9), (2,13), (3,11), (5,5), (6,7), (7,4), (8,6), (11,1), (13,14), (14,15), (16,10), (19,8), (21,3)]⟩, ⟨8,1,4,[(5,8), (6,3), (7,2), (8,0), (9,7), (10,6), (11,1), (12,4), (20,13), (22,12), (23,5)]⟩, ⟨8,2,2,[(0,7), (1,6), (3,1), (5,12), (6,5), (7,4), (9,10), (10,9), (13,8), (14,3), (16,13), (18,11), (20,14)]⟩, ⟨8,2,3,[(0,8), (2,3), (3,2), (4,0), (5,13), (6,7), (7,6), (8,1), (9,12), (10,11), (11,4), (12,9), (20,15), (21,5), (22,14), (23,10)]⟩, ⟨8,3,2,[(0,13), (2,7), (3,6), (4,1), (5,15), (6,12), (7,11), (8,4), (9,14), (11,9), (14,8), (15,3), (19,5), (21,10)]⟩, ⟨9,3,0,[(0,12), (1,9), (2,7), (3,4), (4,1), (5,15), (6,13), (7,11), (8,6), (13,10), (14,5), (16,14), (17,3), (19,8)]⟩, ⟨10,-1,3,[(0,3), (1,0), (2,8), (3,2), (6,7), (7,1), (8,6), (9,5), (11,4), (19,13), (21,12), (23,10)]⟩, ⟨10,0,2,[(0,7), (1,1), (2,13), (3,6), (5,5), (6,12), (7,4), (8,11), (9,10), (11,9), (13,3), (14,8), (19,15), (21,14)]⟩, ⟨11,-1,3,[(2,5), (5,3), (6,7), (7,1), (8,4), (9,8), (10,2), (11,6), (17,10), (18,0), (19,12), (21,13)]⟩, ⟨11,0,2,[(0,5), (2,10), (5,7), (6,12), (7,4), (8,9), (9,13), (10,6), (11,11), (18,1), (19,14), (20,8), (21,15)]⟩]

private def n7 : Neighbors := [(0,138), (1,73729), (2,280), (3,16389), (4,163844), (5,263296), (6,2432), (7,97), (8,524356), (9,7168), (10,1049120), (11,2097728), (12,12583424)]

private def x7_0 : List (List Route) := [[(18,68), (18,67), (18,90), (18,110), (18,72), (18,70), (2,64)], [(23,67), (23,109), (23,71), (23,89), (23,66), (23,69), (2,107), (2,62)], [(16,70), (16,67), (16,110), (16,90), (16,72), (16,68), (2,64)], [(2,68), (2,70), (2,90), (2,110), (2,67), (2,72), (8,67)], [(6,94), (6,28), (6,60), (6,25), (6,32), (6,24), (15,42), (15,2), (15,0)], [(6,28), (6,50), (6,4), (6,6), (6,11), (6,3), (4,97), (4,99), (4,108)], [(3,46), (3,50), (3,42), (3,43), (3,44), (6,46), (6,50), (6,42), (12,42)], [(20,20), (20,21), (20,19), (20,57), (20,39), (20,81), (6,25), (6,5), (7,82)], [(9,4), (9,6), (9,11), (9,28), (9,50), (9,3), (2,99), (2,108), (2,97)], [(18,67), (18,54), (18,88), (18,57), (18,55), (18,53), (6,104), (6,47)], [(22,67), (22,110), (22,90), (22,70), (22,68), (22,72), (6,64)], [(16,67), (16,55), (16,53), (16,88), (16,57), (16,54), (11,104), (11,47)], [(3,28), (3,50), (3,3), (3,4), (3,6), (3,11), (13,99), (13,108), (13,97)], [(13,99), (13,68), (13,37), (13,40), (13,85), (13,34), (21,51), (21,44)], [(25,34), (25,68), (25,40), (25,37), (25,99), (25,85), (1,51), (1,44)], [(25,57), (25,20), (25,39), (25,19), (25,21), (25,81), (9,5), (9,25), (10,82)]]

private def x7_1 : List (List Route) := [[(16,59), (16,66), (16,63), (16,61), (16,106), (24,1), (24,5)], [(3,59), (3,29), (3,28), (3,95), (3,26), (3,33), (9,4)], [(10,87), (10,40), (10,72), (10,41), (10,101), (10,39), (16,63), (16,103)], [(3,28), (3,60), (3,94), (3,24), (3,25), (3,32), (24,2), (24,0), (24,42)], [(16,59), (16,53), (16,51), (16,48), (16,50), (24,2), (24,6)], [(25,39), (25,72), (25,40), (25,41), (25,101), (25,87), (1,63), (1,103)], [(16,59), (16,29), (16,33), (16,26), (16,95), (16,28), (5,20)], [(16,53), (16,33), (16,14), (16,10), (16,9), (16,77), (16,19), (16,11), (0,32)], [(10,85), (10,40), (10,68), (10,37), (10,99), (10,34), (16,51), (16,44)], [(21,59), (21,51), (21,48), (21,53), (21,50), (26,2), (26,6)], [(27,40), (27,68), (27,34), (27,85), (27,37), (27,99), (6,44), (6,51)], [(3,59), (3,60), (3,105), (3,58), (3,65), (7,91), (7,71)], [(1,59), (1,63), (1,106), (1,61), (1,66), (9,5), (9,1)], [(7,72), (7,90), (7,110), (7,70), (7,68), (7,67), (3,67)], [(16,59), (16,29), (16,31), (16,23), (16,93), (16,25), (21,93), (21,25)], [(16,31), (16,12), (16,10), (16,7), (16,75), (16,18), (16,8), (21,92), (21,24)]]

private def x7_2 : List (List Route) := [[(17,111), (17,110), (17,98), (17,101), (17,100), (17,99), (6,45), (6,52)], [(21,29), (21,59), (21,26), (21,33), (21,95), (21,28), (0,20)], [(3,95), (3,94), (3,105), (3,92), (3,93), (3,96), (10,82), (10,79), (7,73)], [(21,15), (21,56), (21,13), (21,36), (21,17), (21,79), (21,22), (10,82), (1,102)], [(10,86), (10,41), (10,37), (10,70), (10,100), (10,35), (10,36), (17,105)], [(21,12), (21,7), (21,10), (21,31), (21,8), (21,75), (21,18), (16,92), (16,24)], [(0,76), (0,80), (0,74), (0,75), (0,77), (0,83), (5,80), (5,74), (5,75)], [(21,14), (21,13), (21,55), (21,35), (21,16), (21,78), (21,21), (3,94), (16,42)], [(21,14), (21,10), (21,9), (21,53), (21,33), (21,11), (21,77), (21,19), (5,32)], [(21,55), (21,53), (21,67), (21,54), (21,88), (21,57), (14,104), (14,47)], [(21,36), (21,70), (21,35), (21,100), (21,37), (21,86), (21,41), (3,105)], [(21,31), (21,30), (21,65), (21,33), (21,96), (21,32), (21,83), (21,38), (0,81)], [(17,98), (17,84), (17,67), (17,39), (17,35), (17,34), (17,33), (19,0)]]

private def parts7 : ℕ → List (List Route)
  | 0 => x7_0
  | 1 => x7_1
  | 2 => x7_2
  | _ => []

private def tree7 : List (ℕ × ℕ) := [(0,7), (0,3), (0,1), (7,5), (7,6), (3,2), (5,10), (6,11), (6,8), (2,4), (10,9), (9,12)]

private def L7 : Layer := regionLayer v7 13 (registered b7)

private def v8 : Array Plane := #[⟨(0,3,(-3)),by decide⟩, ⟨(1,2,(-3)),by decide⟩, ⟨(1,3,(-4)),by decide⟩, ⟨(1,3,(-3)),by decide⟩, ⟨(2,1,(-3)),by decide⟩, ⟨(2,1,(-2)),by decide⟩, ⟨(2,2,(-4)),by decide⟩, ⟨(2,2,(-3)),by decide⟩, ⟨(2,3,(-4)),by decide⟩, ⟨(3,0,(-3)),by decide⟩, ⟨(3,0,(-2)),by decide⟩, ⟨(3,1,(-4)),by decide⟩, ⟨(3,1,(-3)),by decide⟩, ⟨(3,2,(-4)),by decide⟩, ⟨(4,0,(-3)),by decide⟩, ⟨(4,1,(-4)),by decide⟩, ⟨(0,3,(-2)),by decide⟩, ⟨(0,4,(-3)),by decide⟩, ⟨(1,1,(-2)),by decide⟩, ⟨(1,2,(-2)),by decide⟩, ⟨(1,4,(-4)),by decide⟩, ⟨(2,0,(-2)),by decide⟩, ⟨(2,3,(-5)),by decide⟩, ⟨(3,(-1),(-2)),by decide⟩, ⟨(3,2,(-5)),by decide⟩, ⟨(4,(-1),(-3)),by decide⟩, ⟨(4,0,(-4)),by decide⟩, ⟨(4,1,(-5)),by decide⟩]

private def b8 : Registry := ⟨112, 0x6d6800000002eb40000000175840000000bab000000005cb800000002e328000000171340000000a9f0000000054e500000002a32c00000013da000000009bd000000004d78000000026b480000001356400000009a9a00000004c6d0000000262e80000001313c0000000989b00000003f6000000001eb400000000f584000000072d200000002f68000000016f400000000b5e000000005ad200000002d4d000000015f400000000ada40000000569a000000029ea000000014f480000000a5b4000000052ba0000000294f000000014a6c00000007e8800000003ed000000001f6100000000ef400000000778400000003af000000001d6900000000eb2800000007534000000039f000000001ce500000000e5d000000007196000000038ba00000001c6f00000000e26c00000006da4000000033d4000000019e900000000cbc8000000065b4000000031dc000000018ed00000000c3e8000000061bc000000030db000000014fa00000000a3e8000000043f8000000021fa0000000107f0000000083ec00000003fa000000001ef000000000f69000000007a68000000037e000000001bd400000000de9000000006bc8000000035b400000001aba00000000d4f000000006a6c000000033bc000000018fa00000000c6f00000000636c0000000317c000000018bb00000000c4f800000005f5000000002fa4000000016f200000000b6d000000005a78000000027e8000000013f2000000009ee000000004f68000000027ac0000000139e0000000097d000000004b78000000025b6000000012be0000000094f8000000047e80000000237c000000010fe0000000087d8000000007ec0000000037e000000000ff⟩

private def m8 : Array Move := #[⟨0,-2,1,[(4,0), (5,1), (6,2), (7,3), (8,4), (9,6), (10,7), (11,8), (12,9), (13,10), (14,14), (15,15), (23,5), (25,11), (26,13)]⟩, ⟨0,-1,0,[(1,0), (2,2), (3,3), (4,6), (5,7), (6,8), (7,9), (8,10), (9,11), (10,12), (11,13), (12,14), (13,15), (14,17), (15,18), (19,1), (20,4), (21,5), (26,16)]⟩, ⟨0,-1,1,[(1,2), (3,4), (4,8), (5,9), (7,10), (9,13), (10,14), (12,15), (14,18), (18,0), (19,3), (21,6), (23,11), (25,16)]⟩, ⟨0,0,-1,[(0,0), (1,6), (2,8), (3,9), (4,11), (5,12), (6,13), (7,14), (8,15), (11,16), (12,17), (13,18), (15,19), (16,1), (17,3), (18,5), (19,7), (20,10)]⟩, ⟨0,0,0,[(0,2), (1,8), (3,10), (4,13), (5,14), (7,15), (9,16), (10,17), (12,18), (14,19), (16,3), (17,4), (18,6), (19,9), (21,11)]⟩, ⟨1,-1,4,[(4,6), (5,9), (6,5), (7,7), (9,13), (10,15), (11,11), (12,14), (13,12), (14,18), (15,17), (18,0), (19,1), (21,8), (26,16)]⟩, ⟨1,-1,5,[(1,0), (3,1), (4,8), (5,10), (6,6), (7,9), (8,7), (11,13), (12,15), (13,14), (15,18), (18,2), (19,3), (22,5), (24,11), (27,16)]⟩, ⟨1,0,4,[(1,6), (2,5), (3,7), (4,13), (5,15), (6,11), (7,14), (8,12), (11,16), (12,18), (13,17), (15,19), (16,1), (18,8), (19,9)]⟩, ⟨2,-1,0,[(0,11), (1,6), (2,13), (3,14), (4,0), (5,1), (6,8), (7,9), (8,15), (11,2), (12,3), (13,10), (15,4), (16,12), (17,17), (19,7), (20,18)]⟩, ⟨2,0,-1,[(1,11), (2,16), (3,17), (4,6), (5,7), (6,13), (7,14), (8,18), (9,0), (10,1), (11,8), (12,9), (13,15), (14,3), (15,10), (18,5), (19,12), (20,19), (26,2)]⟩, ⟨3,-1,5,[(1,8), (2,13), (3,15), (4,0), (5,3), (6,6), (7,9), (8,14), (12,1), (13,7), (18,2), (19,10), (20,18), (22,11), (24,5)]⟩, ⟨3,0,4,[(1,13), (2,16), (3,18), (4,6), (5,9), (6,11), (7,14), (8,17), (10,1), (11,5), (12,7), (13,12), (18,8), (19,15), (20,19), (21,0)]⟩, ⟨3,0,5,[(4,8), (5,10), (6,13), (7,15), (8,18), (9,0), (10,3), (11,6), (12,9), (13,14), (14,1), (15,7), (21,2), (22,16), (24,11), (27,5)]⟩, ⟨4,5,-1,[(1,11), (2,5), (3,12), (4,13), (5,18), (6,6), (7,14), (8,7), (11,8), (12,15), (13,9), (15,10), (18,16), (19,17), (24,0), (27,2)]⟩, ⟨5,4,1,[(4,8), (5,15), (6,2), (7,10), (8,4), (9,6), (10,14), (11,0), (12,9), (13,3), (14,7), (15,1), (21,13), (23,11), (25,5)]⟩, ⟨5,5,-1,[(1,13), (2,8), (3,15), (4,11), (5,17), (6,6), (7,14), (8,9), (11,5), (12,12), (13,7), (18,16), (19,18), (20,10), (22,0)]⟩, ⟨5,5,0,[(4,13), (5,18), (6,8), (7,15), (8,10), (9,11), (10,17), (11,6), (12,14), (13,9), (14,12), (15,7), (21,16), (22,2), (24,0), (26,5)]⟩, ⟨6,1,4,[(0,14), (1,9), (2,7), (3,6), (4,3), (5,2), (6,1), (7,0), (16,13), (17,11), (18,10), (19,8), (20,5), (21,4)]⟩, ⟨6,2,3,[(0,17), (1,14), (2,12), (3,11), (4,9), (5,8), (6,7), (7,6), (8,5), (9,3), (10,2), (11,1), (12,0), (16,16), (18,15), (19,13), (21,10), (23,4)]⟩, ⟨6,2,4,[(0,18), (1,15), (2,14), (3,13), (4,10), (6,9), (7,8), (8,6), (9,4), (11,3), (12,2), (13,0), (17,16), (20,11), (22,7), (24,1)]⟩, ⟨6,3,2,[(1,17), (4,14), (5,13), (6,12), (7,11), (9,9), (10,8), (11,7), (12,6), (13,5), (14,0), (18,18), (19,16), (21,15), (23,10), (25,3), (26,1)]⟩, ⟨6,3,3,[(0,19), (1,18), (2,17), (3,16), (4,15), (6,14), (7,13), (8,11), (9,10), (11,9), (12,8), (13,6), (14,2), (15,0), (22,12), (24,7), (25,4), (26,3), (27,1)]⟩, ⟨7,2,-2,[(0,18), (1,14), (2,15), (3,13), (4,7), (5,5), (6,9), (7,6), (8,8), (11,1), (13,0), (16,16), (18,12), (19,11), (22,10), (24,3)]⟩, ⟨7,2,-1,[(1,15), (4,9), (5,6), (6,10), (7,8), (9,1), (11,3), (12,0), (13,2), (18,14), (19,13), (21,7), (24,4)]⟩, ⟨7,3,-2,[(1,18), (4,14), (5,11), (6,15), (7,13), (9,7), (10,5), (11,9), (12,6), (13,8), (15,0), (18,17), (19,16), (21,12), (24,10), (26,1), (27,3)]⟩, ⟨8,1,4,[(1,3), (4,9), (5,8), (6,1), (7,0), (9,14), (10,13), (11,7), (12,6), (14,11), (15,5), (18,10), (19,2), (21,15), (23,18), (25,17), (26,12)]⟩, ⟨8,1,5,[(1,4), (4,10), (6,3), (7,2), (9,15), (11,9), (12,8), (13,0), (14,13), (15,6), (24,1), (25,18), (26,14), (27,7)]⟩, ⟨8,2,3,[(0,3), (1,9), (2,1), (3,0), (4,14), (5,13), (6,7), (7,6), (9,17), (10,16), (11,12), (12,11), (13,5), (16,2), (18,15), (19,8), (21,18), (23,19)]⟩, ⟨8,2,4,[(0,4), (1,10), (2,3), (3,2), (4,15), (6,9), (7,8), (8,0), (9,18), (11,14), (12,13), (13,6), (14,16), (15,11), (22,1), (24,7), (25,19), (26,17), (27,12)]⟩, ⟨8,3,3,[(0,10), (1,15), (2,9), (3,8), (4,18), (6,14), (7,13), (8,6), (9,19), (11,17), (12,16), (13,11), (17,2), (20,0), (22,7), (24,12)]⟩, ⟨9,1,-1,[(1,1), (4,9), (5,6), (6,3), (7,0), (9,15), (10,13), (11,10), (12,8), (13,2), (18,7), (21,14), (23,18), (24,4)]⟩, ⟨9,2,-2,[(1,7), (2,1), (4,14), (5,11), (6,9), (7,6), (8,0), (9,18), (10,16), (11,15), (12,13), (13,8), (18,12), (19,5), (21,17), (22,3), (23,19), (24,10)]⟩, ⟨9,2,-1,[(0,1), (1,9), (2,3), (3,0), (4,15), (5,13), (6,10), (7,8), (8,2), (18,14), (19,6), (21,18), (22,4)]⟩, ⟨10,-3,3,[(0,10), (1,9), (2,15), (3,8), (4,7), (6,14), (7,6), (8,13), (11,12), (12,5), (13,11), (16,2), (18,1), (19,0), (22,18), (24,17)]⟩, ⟨10,-3,4,[(1,10), (4,9), (5,0), (6,15), (7,8), (9,7), (11,14), (12,6), (13,13), (14,5), (15,11), (18,3), (19,2), (21,1), (24,18), (26,12), (27,17)]⟩, ⟨11,-4,4,[(1,1), (2,7), (4,3), (6,9), (7,0), (8,6), (9,4), (11,10), (12,2), (13,8), (20,5), (22,14), (24,15)]⟩, ⟨11,-3,2,[(4,7), (6,12), (7,5), (9,9), (10,0), (11,14), (12,6), (13,11), (14,8), (15,13), (21,1), (23,3), (24,17), (25,10), (26,15), (27,18)]⟩, ⟨11,-3,3,[(1,7), (2,12), (3,5), (4,9), (5,0), (6,14), (7,6), (8,11), (9,10), (10,2), (11,15), (12,8), (13,13), (18,1), (21,3), (22,17), (23,4), (24,18)]⟩]

private def n8 : Neighbors := [(0,196616), (1,524424), (2,1048840), (3,7), (4,4256), (5,2359312), (6,8576), (7,82), (8,4194372), (9,21504), (10,10486272), (11,45056), (12,2576), (13,16779328), (14,100663808), (15,201328640)]

private def x8_0 : List (List Route) := [[(3,146), (3,193), (3,244), (3,76), (3,77), (3,78), (3,79), (17,0)], [(3,146), (3,200), (3,115), (3,116), (3,117), (3,118), (32,248), (32,86)], [(3,146), (3,207), (3,272), (3,143), (3,144), (3,145), (32,250), (32,88)], [(3,193), (3,207), (3,219), (3,290), (3,189), (3,190), (3,191), (3,192), (18,161), (18,169)], [(18,31), (18,178), (18,33), (18,117), (18,78), (18,42), (1,97), (1,2)], [(18,31), (18,177), (18,32), (18,116), (18,77), (18,40), (10,259), (10,131)], [(18,31), (18,162), (18,10), (18,106), (18,62), (18,24), (15,208), (15,207)], [(18,176), (18,174), (18,173), (18,172), (18,171), (18,216), (18,190), (19,289), (19,269), (21,302)], [(18,176), (18,33), (18,32), (18,30), (18,29), (18,115), (18,76), (18,37), (1,156), (1,4)], [(18,174), (18,161), (18,157), (18,156), (18,155), (18,212), (18,184), (19,252), (19,286), (21,301)], [(1,57), (1,8), (1,16), (1,30), (1,103), (1,159), (1,5), (18,174)], [(1,8), (1,21), (1,33), (1,61), (1,105), (1,161), (1,7), (1,10), (18,161), (18,105)], [(1,63), (19,127), (1,13), (1,34), (1,163), (1,11), (1,12), (19,263)], [(1,63), (1,20), (1,36), (1,108), (1,165), (1,14), (1,17), (35,0)], [(1,63), (1,21), (1,37), (1,109), (1,166), (1,15), (28,252), (28,250)], [(1,63), (1,22), (1,38), (1,110), (1,167), (1,18), (28,249), (28,248)]]

private def x8_1 : List (List Route) := [[(1,20), (1,21), (1,42), (1,66), (1,112), (1,169), (1,19), (1,24), (37,19), (37,169)], [(37,42), (37,40), (37,36), (37,118), (37,79), (37,35), (37,37), (37,179), (1,170), (1,23)], [(1,28), (1,30), (1,34), (1,71), (1,172), (1,25), (1,26), (1,27), (18,172), (18,26)], [(1,30), (1,33), (1,37), (1,76), (1,115), (1,176), (1,29), (1,32), (18,156), (18,4)], [(1,31), (1,33), (1,42), (1,78), (1,117), (1,178), (18,97), (18,2)], [(1,36), (1,37), (1,42), (1,79), (1,118), (1,179), (1,35), (1,40), (37,170), (37,23)], [(1,36), (1,38), (1,43), (1,80), (1,119), (1,180), (1,39), (1,41), (31,277), (31,296)], [(8,57), (8,130), (8,63), (8,56), (8,71), (8,183), (8,58), (8,232), (18,171)], [(27,70), (27,74), (27,190), (27,73), (27,71), (27,143), (27,76), (27,241), (3,295), (3,216)], [(1,54), (1,120), (1,224), (1,58), (1,44), (1,45), (1,46), (27,70), (27,142)], [(8,57), (8,5), (8,103), (8,16), (8,30), (8,159), (8,8), (18,155)], [(1,120), (1,52), (1,57), (8,57)], [(18,31), (1,120), (1,224), (18,160), (18,7), (18,104), (18,60), (18,19)], [(1,54), (1,52), (1,63), (1,128), (1,228), (1,53), (19,262), (19,126)], [(27,171), (27,190), (27,174), (27,216), (27,173), (27,172), (27,176), (28,289), (28,269), (29,302)], [(1,63), (1,57), (1,130), (1,58), (1,71), (1,183), (1,232), (1,56), (18,171)]]

private def x8_2 : List (List Route) := [[(27,190), (27,189), (27,192), (27,219), (27,191), (27,207), (27,193), (27,290), (9,161), (9,169)], [(1,63), (1,130), (1,61), (1,76), (1,185), (1,234), (1,59), (18,155)], [(1,61), (1,66), (1,78), (1,133), (1,186), (1,235), (1,60), (1,62), (9,62)], [(1,63), (1,66), (1,79), (1,141), (1,187), (1,236), (1,64), (19,85)], [(1,63), (1,135), (1,67), (1,80), (1,188), (1,237), (1,65), (28,259)], [(9,224), (37,112), (37,118), (37,108), (37,141), (37,107), (37,109), (37,198), (9,229)], [(1,71), (1,74), (1,76), (1,143), (1,190), (1,241), (1,70), (1,73), (27,216), (27,295)], [(1,146), (1,76), (1,78), (1,79), (1,193), (1,244), (1,77), (18,0)], [(14,128), (14,100), (14,101), (14,98), (14,108), (9,60), (9,50)], [(37,135), (37,113), (37,119), (37,108), (37,199), (37,111), (0,2), (0,82)], [(3,244), (3,272), (3,282), (3,290), (3,240), (3,241), (3,242), (3,243), (22,225), (27,225)], [(3,244), (3,274), (3,283), (3,292), (3,245), (3,246), (3,247), (37,68), (37,239)], [(22,227), (22,125), (22,50), (22,69), (22,62), (22,55), (22,51), (11,291), (11,290)], [(37,72), (37,144), (37,77), (37,73), (37,191), (37,242), (3,273), (3,276)], [(13,245), (13,246), (13,274), (13,247), (13,283), (13,292), (13,244), (27,68), (27,239)], [(37,146), (37,145), (37,144), (37,143), (37,207), (37,272), (8,88), (8,250)]]

private def x8_3 : List (List Route) := [[(8,63), (8,15), (8,109), (8,37), (8,166), (8,21), (19,252), (19,250)], [(1,120), (1,99), (1,103), (1,95), (1,96), (28,92), (28,94)], [(37,69), (37,62), (37,55), (37,125), (37,50), (37,51), (37,227), (3,290), (3,291)], [(19,128), (19,253), (19,91), (19,93), (19,89), (7,293), (7,291)], [(19,228), (19,128), (19,53), (19,52), (19,63), (19,54), (37,77)], [(1,130), (1,105), (1,109), (1,115), (1,196), (1,102), (19,252), (19,88)], [(1,105), (1,112), (1,117), (1,133), (1,197), (1,104), (1,106), (23,98), (23,84)], [(1,108), (1,109), (1,112), (1,118), (1,141), (1,198), (1,107), (31,224), (31,229)], [(1,135), (1,108), (1,113), (1,119), (1,199), (1,111), (35,2), (35,82)], [(1,146), (1,115), (1,117), (1,118), (1,200), (1,116), (30,248), (30,86)], [(8,63), (28,127), (8,11), (8,12), (8,34), (8,163), (8,13), (28,263)], [(8,63), (8,52), (8,128), (8,53), (8,54), (8,228), (28,262), (28,126)], [(27,72), (27,73), (27,191), (27,144), (27,77), (27,242), (13,276), (13,273)], [(8,63), (8,110), (8,18), (8,38), (8,167), (8,22), (19,249), (19,248)], [(37,148), (37,146), (1,127), (37,152), (37,147), (37,209), (37,273), (1,264)], [(28,53), (28,52), (28,128), (28,228), (28,63), (28,54), (33,77)]]

private def x8_4 : List (List Route) := [[(31,146), (31,133), (31,268), (31,203), (31,130), (31,141), (0,83)], [(9,220), (9,197), (9,195), (9,196), (9,198), (9,200), (28,263), (28,264)], [(1,130), (1,140), (1,147), (1,202), (1,267), (1,131), (19,249), (19,86)], [(1,146), (1,130), (1,133), (1,141), (1,203), (1,268), (19,83)], [(12,128), (9,120), (9,133), (9,261), (9,129), (9,125), (12,141)], [(1,139), (1,140), (1,141), (1,152), (1,206), (1,271), (1,138), (19,82), (19,81)], [(9,257), (9,268), (9,288), (9,261), (9,260), (9,265), (16,135), (16,141)], [(1,146), (1,148), (37,127), (1,147), (1,152), (1,209), (1,273), (37,264)], [(12,128), (12,257), (12,120), (12,130), (12,123), (30,87), (30,251)], [(1,149), (1,151), (1,210), (1,275), (1,150), (31,284), (31,297), (31,285)], [(4,301), (4,302), (4,298), (4,299), (4,300), (21,302), (21,301), (21,300), (21,299), (21,298)], [(1,156), (1,159), (1,163), (1,172), (1,183), (1,153), (1,154), (1,211), (21,302), (21,294)], [(1,156), (1,161), (1,174), (1,184), (1,155), (1,157), (1,212), (2,252), (2,286), (4,301)], [(1,159), (1,161), (1,166), (1,176), (1,185), (1,196), (1,158), (1,213), (21,301), (21,289)], [(1,165), (1,166), (1,169), (1,179), (1,187), (1,198), (1,164), (1,214), (21,275), (21,269)], [(1,165), (1,167), (1,170), (1,180), (1,188), (1,199), (1,168), (1,215), (21,210), (21,204)]]

private def x8_5 : List (List Route) := [[(1,172), (1,174), (1,176), (1,190), (1,171), (1,173), (1,216), (2,269), (2,289), (4,302)], [(1,176), (1,178), (1,179), (1,193), (1,200), (1,175), (1,177), (1,217), (20,179), (20,176)], [(1,179), (1,180), (1,182), (1,194), (1,201), (1,181), (1,218), (0,1), (0,4), (12,284)], [(9,213), (9,161), (9,185), (9,158), (9,196), (9,166), (9,176), (9,159), (21,300), (21,286)], [(9,130), (9,63), (9,185), (9,61), (9,234), (9,59), (9,76), (20,174)], [(25,31), (9,224), (9,120), (25,7), (25,60), (25,19), (25,104), (25,160)], [(9,224), (9,257), (9,228), (21,149), (21,134), (9,234), (9,280), (9,226)], [(20,31), (20,178), (20,78), (20,117), (20,42), (20,33), (0,2), (0,97)], [(1,220), (1,196), (1,197), (1,198), (1,200), (1,195), (21,264), (21,263)], [(9,130), (9,202), (9,267), (9,131), (9,140), (9,147), (26,86), (26,249)], [(9,130), (9,120), (9,257), (9,128), (9,123), (26,87), (26,251)], [(36,31), (36,77), (36,32), (36,177), (36,40), (36,116), (9,131), (9,259)], [(8,57), (8,3), (8,12), (8,26), (8,154), (8,4), (28,269), (28,204), (28,150)], [(1,224), (1,222), (1,228), (1,257), (28,134), (28,149), (1,232), (1,221), (1,278)], [(1,224), (1,233), (1,258), (1,223), (1,225), (1,279), (6,250), (6,285), (3,295)], [(1,224), (1,228), (1,257), (28,134), (28,149), (1,234), (1,226), (1,280)]]

private def x8_6 : List (List Route) := [[(9,214), (9,169), (9,187), (9,164), (9,198), (9,166), (9,179), (9,165), (28,269), (28,275)], [(9,169), (9,66), (9,19), (9,112), (9,21), (9,24), (9,42), (9,20), (24,243), (24,233)], [(9,63), (9,187), (9,66), (9,236), (9,64), (9,141), (9,79), (24,258)], [(34,112), (34,133), (34,106), (34,105), (34,104), (34,117), (34,197), (14,84), (14,98)], [(21,271), (21,206), (21,141), (21,139), (21,152), (21,140), (21,138), (0,81), (0,82)], [(1,244), (1,246), (1,247), (1,274), (1,292), (1,245), (1,283), (36,68), (36,239)], [(8,65), (8,17), (8,111), (8,18), (8,39), (8,168), (8,23), (28,23), (28,168), (28,39)], [(28,63), (28,17), (28,108), (28,14), (28,20), (28,165), (28,36), (6,223)], [(6,229), (6,266), (6,230), (6,231), (6,238), (6,281), (1,254), (1,255), (1,287)], [(28,135), (28,136), (28,270), (28,137), (28,205), (28,151), (1,258), (1,256)], [(28,63), (28,135), (28,65), (28,237), (28,67), (28,188), (28,80), (1,259)], [(12,266), (12,229), (12,230), (12,281), (12,238), (12,231), (9,287), (9,255), (9,254)], [(24,235), (24,133), (24,62), (24,186), (24,78), (24,66), (24,60), (24,61), (5,291)], [(9,206), (9,141), (9,271), (9,138), (9,140), (9,152), (9,139), (26,81), (26,82)], [(9,128), (12,120), (12,129), (12,261), (12,133), (12,125), (9,141)], [(0,120), (0,95), (0,96), (0,99), (0,103), (26,92), (26,94)]]

private def parts8 : ℕ → List (List Route)
  | 0 => x8_0
  | 1 => x8_1
  | 2 => x8_2
  | 3 => x8_3
  | 4 => x8_4
  | 5 => x8_5
  | 6 => x8_6
  | _ => []

private def tree8 : List (ℕ × ℕ) := [(0,3), (3,1), (3,2), (1,7), (2,8), (7,4), (7,6), (4,12), (4,5), (6,13), (12,9), (12,11), (9,14), (9,10), (11,15)]

private def L8 : Layer := regionLayer v8 16 (registered b8)

private def v9 : Array Plane := #[⟨(0,2,(-2)),by decide⟩, ⟨(0,2,(-1)),by decide⟩, ⟨(0,3,(-3)),by decide⟩, ⟨(0,3,(-2)),by decide⟩, ⟨(0,4,(-3)),by decide⟩, ⟨(1,0,(-1)),by decide⟩, ⟨(1,1,(-2)),by decide⟩, ⟨(1,1,(-1)),by decide⟩, ⟨(1,2,(-3)),by decide⟩, ⟨(1,2,(-2)),by decide⟩, ⟨(1,3,(-3)),by decide⟩, ⟨(2,0,(-2)),by decide⟩, ⟨(2,0,(-1)),by decide⟩, ⟨(2,1,(-3)),by decide⟩, ⟨(2,1,(-2)),by decide⟩, ⟨(2,2,(-3)),by decide⟩, ⟨(3,0,(-3)),by decide⟩, ⟨(3,0,(-2)),by decide⟩, ⟨(3,1,(-3)),by decide⟩, ⟨(4,0,(-3)),by decide⟩, ⟨((-1),2,(-1)),by decide⟩, ⟨((-1),3,(-2)),by decide⟩, ⟨((-1),4,(-3)),by decide⟩, ⟨(0,1,(-1)),by decide⟩, ⟨(0,4,(-4)),by decide⟩, ⟨(1,0,0),by decide⟩, ⟨(1,3,(-4)),by decide⟩, ⟨(2,(-1),(-1)),by decide⟩, ⟨(2,2,(-4)),by decide⟩, ⟨(3,(-1),(-2)),by decide⟩, ⟨(3,1,(-4)),by decide⟩, ⟨(4,(-1),(-3)),by decide⟩, ⟨(4,0,(-4)),by decide⟩]

private def b9 : Registry := ⟨303, 0x3e9410000001bca08000000da7040000006d28a000000369430000001b4606000000d62430000005ad208000001e9450000000df18000000067b4000000033d6000000019e904000000bca280000005e3410000002d3e0000000169c50000000b4e060000005a30b0000002bda000000015e904000000acf80000000563490000002b164800000158934000000ac4960000004ff0000000027e8200000013ed000000009f6020000004fa410000002778080000013b5100000009da280000004eb4100000027584800000139f000000009ce820000004e5c4000000272aa000000139d300000009c7820000004e34300000027185800000138b240000009c69a0000004e24b000000253f0000000129f1000000094e8a0000004a71500000025386800000129c1c0000009463a0000004a30f00000023fa000000011ef000000008f6c000000047b4100000023d6080000011e9840000008f49200000047a430000002397080000011bf000000008de8800000046f41000000235e080000011ad240000008d59200000046a4d000000233f0000000119f100000008cf820000004674d000000231f0800000118d2c0000008c5d2000000463cd00000023165800000118d740000008c49e0000003eb410000001bd208000000d7d000000006b68200000035a490000001a7a20000000d3d040000006969200000034ac90000001a5268000000bf4100000005f6020000002fac000000017d208000000bbc040000005da880000002ed14000000175a08000000bac240000005be800000002db41000000167a20000000b3d04000000597820000002cb49000000165a180000009fd000000004f68200000027ac100000013d3080000009e9240000004f48600000026f44000000137a080000009af040000004d69200000026ac900000013526800000097f000000004bec000000025f4400000012fa0800000096f040000004b6c200000025b4900000012da1800000096b240000004b4d200000025a4d00000012d25800000093f1000000049f8200000024f54000000127a6000000093d2400000049e8a00000024f4300000012726800000092f840000004979200000024bc3000000125a6800000092d2c000000495d200000024acd000000125658000000929740000004949e0000000ff0100000007eb200000003f4500000001fe180000000fb6100000007d8480000003ed0c0000001f5820000000fa6100000007d2480000003e90c0000001de820000000ef090000000778280000003bc0c0000001db880000000ed54000000077a600000003bc700000001d7820000000eb430000000758580000003ad340000001cf820000000e74d000000073ea000000039f300000001c7c20000000e3c3000000071a5800000038c740000001c61e0000000e3cd00000006fa2000000037d040000001b7820000000db6100000006da4800000036d0c00000019f880000000cfc1000000067aa000000033d3000000019e920000000cf45000000067a1800000032f84000000197920000000cbc3000000065a6800000032d2c00000018f8a0000000c755000000063a6800000031d1c0000001879a0000000c35d000000061a7800000029f3000000014f8a0000000a75c000000053aa800000029d3400000014e8e0000000a71700000005387800000028c7c00000010fb8000000087570000000438f800000020f74000000106be00000007f4400000003fa080000001ef040000000f6c200000007b4900000003da180000001eb240000000f4d200000007ae300000003d2680000001e92c0000000e7c2000000072e9000000037e200000001bf040000000dea800000006f43000000037a680000001af840000000d79200000006bc3000000035a580000001ab340000000d6ba00000006a4f000000033f0800000019f340000000ceba0000000674f000000031f4800000018f8c0000000c79a0000000635d000000031a7800000018bb40000000c5ba000000062cf00000002fe2000000017f040000000bec800000005f6100000002faa000000017d300000000be9200000005f4500000002fa18000000179340000000b79200000005b6900000002df1800000016d340000000b69600000005acd00000002d368000000169740000000b49e00000004fe1000000027ea000000013f3000000009f9200000004fc5000000027e1800000013d7000000009eaa00000004f4d000000027a5800000013d1c00000009d9a00000004e5d00000002727800000012fa4000000097c600000004bcd000000025e5800000012d740000000969e00000004add0000000252f800000010f74000000085fa000000042df⟩

private def m9 : Array Move := #[⟨0,0,1,[(2,1), (6,2), (7,3), (8,4), (9,5), (10,6), (11,7), (13,8), (14,9), (15,11), (16,13), (17,14), (18,16), (19,20), (23,0), (28,10), (29,12), (30,15), (31,17), (32,19)]⟩, ⟨0,1,0,[(0,2), (1,3), (2,4), (3,5), (4,6), (6,7), (8,8), (9,9), (10,11), (11,12), (13,13), (14,14), (15,16), (16,17), (17,18), (18,20), (19,22), (20,0), (22,1), (26,10), (28,15), (30,19), (32,21)]⟩, ⟨0,1,1,[(0,4), (1,5), (3,6), (5,7), (6,8), (7,9), (8,10), (9,11), (11,13), (12,14), (13,15), (14,16), (16,19), (17,20), (19,23), (21,1), (23,2), (27,12), (29,17), (31,21)]⟩, ⟨0,2,-1,[(0,7), (2,8), (3,9), (4,11), (6,12), (8,13), (9,14), (10,16), (13,17), (14,18), (15,20), (18,22), (21,2), (22,4), (24,10), (26,15), (28,19), (30,21)]⟩, ⟨0,2,0,[(0,8), (1,9), (2,10), (3,11), (5,12), (6,13), (7,14), (8,15), (9,16), (11,17), (12,18), (13,19), (14,20), (16,21), (17,22), (18,23), (20,2), (21,4), (23,7)]⟩, ⟨0,3,-1,[(0,13), (1,14), (2,15), (3,16), (6,17), (7,18), (8,19), (9,20), (13,21), (14,22), (15,23), (20,7), (21,8), (22,10), (23,12)]⟩, ⟨1,0,4,[(0,0), (5,4), (6,2), (7,5), (9,3), (11,8), (12,11), (13,7), (14,9), (16,13), (17,16), (18,14), (19,20), (25,6), (27,10), (29,15), (30,12), (31,19), (32,17)]⟩, ⟨1,0,5,[(2,0), (6,4), (7,6), (8,2), (9,5), (10,3), (11,10), (13,8), (14,11), (15,9), (16,15), (18,16), (23,1), (28,7), (30,13), (32,19)]⟩, ⟨1,1,4,[(0,2), (1,5), (3,3), (5,10), (6,8), (7,11), (8,7), (9,9), (11,15), (13,13), (14,16), (15,14), (16,19), (18,20), (19,23), (21,0), (23,4), (28,12), (30,17), (32,21)]⟩, ⟨1,2,4,[(0,8), (1,11), (2,7), (3,9), (6,15), (8,13), (9,16), (10,14), (13,19), (15,20), (18,23), (20,4), (21,2), (23,10), (26,12), (28,17), (30,21)]⟩, ⟨1,3,3,[(0,13), (1,16), (2,12), (3,14), (6,19), (8,17), (9,20), (10,18), (13,21), (14,23), (15,22), (20,8), (21,7), (23,15)]⟩, ⟨2,-1,2,[(0,2), (1,3), (2,8), (3,9), (4,16), (8,4), (9,5), (10,11), (13,1), (15,6), (21,7), (22,13), (23,0), (24,15), (26,10)]⟩, ⟨2,0,1,[(0,7), (2,13), (3,14), (4,20), (5,0), (6,2), (7,3), (8,8), (9,9), (10,16), (13,4), (14,5), (15,11), (16,1), (18,6), (21,12), (22,17), (24,19), (26,15), (28,10)]⟩, ⟨2,1,0,[(0,12), (2,17), (3,18), (4,22), (6,7), (8,13), (9,14), (10,20), (11,2), (12,3), (13,8), (14,9), (15,16), (16,4), (17,5), (18,11), (19,6), (24,21), (26,19), (27,0), (28,15), (30,10), (31,1)]⟩, ⟨2,1,1,[(0,13), (1,14), (2,19), (3,20), (4,23), (5,2), (6,8), (7,9), (8,15), (9,16), (11,4), (12,5), (13,10), (14,11), (17,6), (20,12), (21,17), (22,21), (23,7), (25,3), (29,1)]⟩, ⟨2,2,0,[(0,17), (1,18), (2,21), (3,22), (5,7), (6,13), (7,14), (8,19), (9,20), (10,23), (11,8), (12,9), (13,15), (14,16), (16,10), (17,11), (23,12), (27,2), (29,4)]⟩, ⟨3,-1,5,[(0,4), (1,6), (2,8), (3,11), (4,16), (8,2), (9,5), (10,9), (13,0), (15,3), (21,10), (22,15), (23,1), (24,13), (26,7)]⟩, ⟨3,0,4,[(0,8), (1,11), (2,13), (3,16), (4,20), (6,2), (7,5), (8,7), (9,9), (10,14), (11,0), (14,3), (20,10), (21,15), (22,19), (23,4), (24,17), (26,12)]⟩, ⟨3,0,5,[(0,10), (2,15), (5,1), (6,4), (7,6), (8,8), (9,11), (10,16), (13,2), (14,5), (15,9), (16,0), (18,3), (24,19), (26,13), (28,7)]⟩, ⟨3,1,4,[(0,15), (2,19), (4,23), (5,4), (6,8), (7,11), (8,13), (9,16), (10,20), (11,2), (12,5), (13,7), (14,9), (15,14), (17,3), (23,10), (24,21), (25,6), (26,17), (28,12), (29,0)]⟩, ⟨3,2,3,[(0,19), (2,21), (3,23), (5,8), (6,13), (7,16), (8,17), (9,20), (10,22), (11,7), (12,9), (13,12), (14,14), (15,18), (23,15), (25,11), (27,2)]⟩, ⟨3,3,3,[(5,15), (6,19), (8,21), (9,23), (11,13), (12,16), (13,17), (14,20), (15,22), (16,12), (17,14), (18,18), (27,8), (29,7)]⟩, ⟨4,4,1,[(0,7), (1,14), (5,15), (6,8), (7,16), (8,2), (9,9), (10,3), (11,10), (13,4), (14,11), (15,5), (18,6), (20,12), (23,13), (26,0), (30,1)]⟩, ⟨4,6,0,[(0,17), (1,22), (2,12), (3,18), (6,19), (7,23), (8,13), (9,20), (10,14), (13,15), (15,16), (23,21), (26,7), (28,8), (30,10)]⟩, ⟨5,4,0,[(0,8), (1,16), (2,4), (3,11), (4,6), (5,12), (6,7), (7,14), (8,2), (9,9), (10,5), (15,3), (20,15), (21,10), (23,13), (24,1), (25,18), (28,0)]⟩, ⟨5,4,1,[(0,10), (5,13), (6,8), (7,16), (8,4), (9,11), (10,6), (11,7), (12,14), (13,2), (14,9), (15,5), (18,3), (23,15), (25,20), (26,1), (27,12), (30,0)]⟩, ⟨5,5,0,[(0,15), (2,10), (5,17), (6,13), (7,20), (8,8), (9,16), (10,11), (11,12), (12,18), (13,7), (14,14), (15,9), (23,19), (25,22), (26,4), (28,2)]⟩, ⟨5,6,-1,[(0,19), (1,23), (2,15), (6,17), (7,22), (8,13), (9,20), (10,16), (13,12), (14,18), (15,14), (23,21), (24,10), (26,8), (28,7)]⟩, ⟨6,2,3,[(0,14), (1,13), (3,12), (5,11), (6,9), (7,8), (9,7), (11,5), (12,4), (13,3), (14,2), (18,0), (20,20), (21,18), (23,16), (25,10), (27,6)]⟩, ⟨6,2,4,[(0,16), (1,15), (2,14), (3,13), (4,12), (6,11), (7,10), (8,9), (9,8), (10,7), (11,6), (13,5), (14,4), (15,2), (17,1), (21,20), (22,18), (28,3)]⟩, ⟨6,3,3,[(0,20), (1,19), (2,18), (3,17), (6,16), (7,15), (8,14), (9,13), (10,12), (11,11), (12,10), (13,9), (14,8), (15,7), (16,5), (17,4), (18,2), (20,23), (21,22), (29,6), (30,3)]⟩, ⟨6,3,4,[(2,20), (3,19), (4,17), (8,16), (9,15), (10,13), (13,11), (14,10), (15,8), (16,6), (18,4), (19,1), (21,23), (22,22), (24,18), (26,14), (28,9), (30,5)]⟩, ⟨6,4,2,[(0,22), (1,21), (6,20), (7,19), (8,18), (9,17), (11,16), (12,15), (13,14), (14,13), (15,12), (16,9), (17,8), (18,7), (19,2), (23,23), (29,11), (31,5), (32,3)]⟩, ⟨7,2,0,[(0,16), (1,13), (3,15), (6,9), (7,7), (8,11), (9,8), (10,10), (11,3), (13,5), (14,2), (15,4), (17,0), (20,20), (23,14), (28,6)]⟩, ⟨7,3,-1,[(0,20), (1,17), (3,19), (6,14), (7,12), (8,16), (9,13), (10,15), (13,9), (14,7), (15,8), (16,3), (18,2), (19,0), (20,22), (21,23), (23,18), (28,11), (30,5)]⟩, ⟨7,4,-1,[(0,23), (1,21), (5,18), (6,20), (7,17), (9,19), (11,14), (12,12), (13,16), (14,13), (15,15), (16,9), (17,7), (18,8), (19,2), (23,22), (30,11), (31,3), (32,5)]⟩, ⟨8,2,3,[(0,5), (1,4), (5,16), (6,9), (7,8), (8,3), (9,2), (10,0), (11,14), (12,13), (14,7), (17,12), (20,6), (23,11), (25,15), (27,20), (29,18)]⟩, ⟨8,2,4,[(0,6), (3,1), (6,11), (7,10), (8,5), (9,4), (11,16), (12,15), (13,9), (14,8), (15,2), (16,14), (17,13), (18,7), (19,12), (28,3), (29,20), (31,18)]⟩, ⟨8,3,3,[(0,11), (1,10), (2,5), (3,4), (6,16), (7,15), (8,9), (9,8), (10,2), (11,20), (12,19), (13,14), (14,13), (15,7), (16,18), (17,17), (18,12), (21,6), (26,3), (27,23), (29,22)]⟩, ⟨8,3,4,[(2,6), (4,1), (8,11), (9,10), (10,4), (13,16), (14,15), (15,8), (16,20), (17,19), (18,13), (19,17), (26,5), (28,9), (29,23), (30,14), (31,22), (32,18)]⟩, ⟨8,4,2,[(0,16), (1,15), (2,9), (3,8), (4,2), (5,23), (6,20), (7,19), (8,14), (9,13), (10,7), (11,22), (12,21), (13,18), (14,17), (15,12), (21,11), (22,5), (24,3)]⟩, ⟨8,4,3,[(2,11), (3,10), (4,4), (8,16), (9,15), (10,8), (11,23), (13,20), (14,19), (15,13), (16,22), (17,21), (18,17), (22,6), (24,5), (26,9), (28,14), (30,18)]⟩, ⟨9,2,0,[(0,3), (3,0), (5,14), (6,9), (7,7), (8,5), (9,2), (11,16), (12,13), (13,11), (14,8), (15,4), (17,15), (18,10), (25,12), (27,20), (28,6)]⟩, ⟨9,3,-1,[(2,3), (4,0), (5,18), (6,14), (7,12), (8,9), (9,7), (10,2), (11,20), (12,17), (13,16), (14,13), (15,8), (17,19), (18,15), (26,5), (27,22), (28,11), (29,23)]⟩, ⟨9,4,-1,[(0,14), (1,12), (2,9), (3,7), (4,2), (5,22), (6,20), (7,17), (8,16), (9,13), (10,8), (11,23), (12,21), (14,19), (15,15), (22,3), (23,18), (24,5), (26,11)]⟩, ⟨10,-2,4,[(0,6), (1,1), (6,5), (8,11), (9,4), (10,10), (11,3), (12,0), (13,9), (14,2), (15,8), (18,7), (28,16), (30,14)]⟩, ⟨10,-1,3,[(0,11), (1,4), (3,10), (5,3), (6,9), (7,2), (8,16), (9,8), (10,15), (13,14), (14,7), (15,13), (18,12), (20,6), (23,5), (25,0), (28,20), (30,18)]⟩, ⟨10,-1,4,[(5,5), (6,11), (7,4), (9,10), (11,9), (12,2), (13,16), (14,8), (15,15), (16,14), (17,7), (18,13), (19,12), (23,6), (27,3), (30,20), (32,18)]⟩, ⟨11,-2,4,[(0,3), (1,0), (6,5), (8,9), (9,2), (10,7), (11,6), (12,1), (13,11), (14,4), (15,8), (18,10), (26,14), (28,16)]⟩, ⟨11,-1,3,[(5,5), (6,9), (7,2), (8,14), (9,7), (10,12), (11,11), (12,4), (13,16), (14,8), (15,13), (17,10), (18,15), (23,3), (26,18), (27,6), (28,20)]⟩, ⟨11,-1,4,[(0,9), (1,2), (2,14), (3,7), (4,12), (5,6), (6,11), (7,4), (8,16), (9,8), (10,13), (14,10), (15,15), (20,3), (23,5), (24,18), (25,1), (26,20)]⟩, ⟨11,0,3,[(0,14), (1,7), (2,18), (3,12), (5,11), (6,16), (7,8), (8,20), (9,13), (10,17), (12,10), (14,15), (15,19), (23,9), (25,4), (26,22), (28,23)]⟩]

private def n9 : Neighbors := [(0,522), (1,9437185), (2,1048), (3,2097157), (4,20971524), (5,33558656), (6,17024), (7,8388704), (8,34304), (9,321), (10,67109124), (11,151552), (12,134219808), (13,311296), (14,10304), (15,268443904), (16,917504), (17,536938496), (18,1073815552), (19,6442516480)]

private def x9_0 : List (List Route) := [[(14,466), (14,464), (14,465), (14,497), (17,136), (17,190), (14,491), (14,528)], [(14,481), (14,464), (14,476), (14,477), (14,502), (14,524), (14,475), (12,132), (12,269)], [(14,466), (40,325), (40,362), (40,504), (40,438), (40,344), (40,340)], [(14,487), (14,465), (14,485), (14,486), (14,489), (14,505), (14,527), (17,140), (17,193)], [(14,482), (14,465), (14,476), (14,478), (14,479), (14,503), (14,525), (17,135), (17,185)], [(14,487), (14,319), (14,317), (14,318), (14,323), (14,353), (1,3), (1,39)], [(40,392), (40,393), (40,418), (40,416), (40,438), (40,457), (40,408), (40,407), (1,99)], [(14,164), (14,319), (14,173), (14,171), (14,168), (14,234), (29,76), (29,74)], [(14,482), (14,319), (14,310), (14,295), (14,349), (20,559), (20,537)], [(14,164), (14,85), (14,90), (14,86), (14,94), (14,87), (22,79), (22,80)], [(14,164), (14,310), (14,154), (14,155), (20,514), (14,160), (14,222), (14,156), (20,539)], [(15,554), (17,46), (17,62), (17,140), (17,55), (17,88), (15,552), (15,553)], [(40,420), (40,392), (40,393), (1,100), (1,5), (40,411), (40,433), (40,452), (40,399)], [(38,310), (38,154), (38,164), (38,155), (44,514), (38,159), (38,219), (44,496), (44,538)], [(15,534), (1,3), (1,4), (1,13), (1,40), (1,101), (1,2), (1,7), (15,536)], [(38,115), (38,128), (38,160), (38,292), (38,203), (38,130), (17,35), (17,32)]]

private def x9_1 : List (List Route) := [[(38,115), (38,154), (38,284), (38,190), (40,392), (38,124)], [(1,14), (44,464), (1,100), (44,488), (44,504), (44,526), (44,495), (44,483), (44,484)], [(40,388), (40,392), (1,100), (1,5), (40,428), (40,449), (40,385), (40,384)], [(15,514), (15,534), (15,544), (15,520), (15,518), (22,37), (22,41), (22,35)], [(44,497), (44,514), (44,507), (44,504), (44,540), (44,531), (44,510), (15,533), (15,532)], [(38,310), (38,154), (38,164), (38,155), (44,514), (38,160), (38,156), (38,222), (44,539)], [(40,461), (40,429), (40,442), (15,557), (17,57), (40,428), (40,538), (40,430), (15,556)], [(19,464), (19,481), (19,476), (19,477), (19,475), (19,524), (19,502), (17,132), (17,269)], [(19,310), (19,154), (19,164), (19,155), (15,514), (19,156), (19,160), (19,222), (15,539)], [(14,299), (14,274), (14,306), (14,341), (15,459), (14,485), (14,317), (14,302), (14,301), (15,552)], [(40,459), (40,458), (40,549), (40,462), (40,452), (40,455), (40,451), (40,450), (13,379), (13,378)], [(14,299), (14,284), (14,310), (14,332), (14,472), (14,290), (14,285), (15,550), (15,452)], [(14,310), (14,274), (14,332), (14,478), (14,294), (14,289), (15,551), (15,457)], [(38,277), (38,295), (38,482), (14,164), (14,173), (14,166), (38,294), (38,292), (38,338)], [(38,310), (38,274), (38,332), (38,294), (38,289), (38,478), (40,457), (40,551)], [(44,548), (14,164), (14,85), (14,90), (14,86), (14,94), (44,557), (2,63)]]

private def x9_2 : List (List Route) := [[(14,164), (14,310), (14,154), (14,155), (20,514), (14,159), (14,219), (20,538), (20,496)], [(38,310), (38,295), (38,319), (38,482), (38,349), (44,559), (44,537)], [(38,310), (38,284), (38,299), (38,332), (38,290), (38,285), (38,472), (40,452), (40,550)], [(15,514), (30,280), (15,517), (15,515), (30,492), (15,536), (15,543), (15,516), (38,291)], [(38,310), (38,273), (38,284), (38,332), (44,555), (38,293), (38,477), (44,526)], [(38,310), (38,272), (38,284), (38,332), (38,292), (38,288), (38,476), (20,538)], [(40,546), (38,284), (38,310), (38,330), (38,282), (38,469), (40,449)], [(19,494), (19,469), (19,477), (19,471), (19,484), (19,468), (19,522), (19,499), (40,449), (40,448), (13,382)], [(20,461), (20,429), (20,442), (44,557), (36,57), (20,538), (20,430), (20,428), (44,556)], [(20,546), (19,310), (19,284), (19,469), (19,282), (19,330), (20,449)], [(15,514), (15,497), (15,531), (15,540), (15,510), (15,507), (15,504), (44,533), (44,532)], [(19,310), (19,273), (19,284), (19,332), (15,555), (19,477), (19,293), (15,526)], [(4,466), (29,97), (29,91), (29,90), (4,280), (4,327), (4,276), (4,277)], [(14,466), (40,515), (40,362), (40,364), (40,443), (40,370), (40,366), (12,112), (40,363)], [(40,515), (4,280), (40,514), (40,517), (4,492), (40,543), (40,536), (40,516), (14,291)], [(14,466), (30,370), (30,514), (30,366), (30,442)]]

private def x9_3 : List (List Route) := [[(40,257), (1,111), (40,262), (40,362), (40,418), (40,250)], [(4,466), (40,514), (40,370), (40,442), (40,366)], [(14,90), (46,49), (46,36), (46,77), (46,40), (46,34), (46,32)], [(40,514), (40,534), (40,520), (40,544), (40,518), (46,41), (46,37), (46,35)], [(30,377), (30,370), (30,372), (30,371), (30,517), (30,445), (1,8), (1,11), (10,535)], [(40,257), (40,264), (40,364), (40,420), (40,252), (40,246), (1,113), (1,12)], [(20,548), (38,90), (38,85), (38,164), (38,94), (38,86), (20,557), (29,63)], [(19,166), (19,313), (19,156), (19,162), (19,158), (19,227), (46,77), (46,79), (46,81)], [(30,366), (14,277), (30,372), (30,368), (14,487), (30,369), (30,367), (30,516), (30,444)], [(40,427), (40,443), (40,418), (40,420), (40,459), (40,426), (40,423), (40,419), (1,104), (1,116)], [(14,482), (14,277), (14,295), (38,164), (38,166), (38,173), (14,292), (14,294), (14,338)], [(30,366), (30,328), (30,327), (30,326), (30,497), (30,429), (30,355), (4,350)], [(4,374), (4,355), (4,356), (4,441), (4,510), (4,352), (22,36), (22,38)], [(38,164), (38,319), (38,173), (38,171), (38,234), (38,168), (2,76), (2,74)], [(14,90), (14,160), (14,74), (14,75), (14,72), (22,67), (22,68), (22,69)], [(38,115), (38,164), (38,299), (38,209), (38,147), (38,138), (38,136), (40,420)]]

private def x9_4 : List (List Route) := [[(30,328), (30,280), (30,278), (22,11), (30,306), (30,359), (30,324), (30,491), (22,1)], [(13,388), (13,392), (29,5), (29,100), (13,384), (13,385), (13,449), (13,428)], [(38,164), (38,170), (38,320), (38,169), (38,233), (38,174), (38,167), (19,156), (19,161)], [(19,464), (38,164), (19,272), (19,273), (19,271), (19,276), (19,325), (38,172)], [(40,534), (28,13), (28,3), (28,2), (28,101), (28,40), (28,7), (28,4), (40,536)], [(20,328), (20,370), (20,507), (20,440), (20,356), (4,360), (4,513)], [(4,372), (38,277), (4,366), (4,368), (38,487), (4,369), (4,444), (4,516), (4,367)], [(38,274), (38,299), (38,341), (38,306), (40,459), (38,302), (38,317), (38,301), (38,485), (40,552)], [(4,372), (4,370), (4,377), (4,445), (4,517), (4,371), (28,11), (28,8), (35,535)], [(42,46), (42,62), (40,554), (42,88), (42,55), (42,140), (40,552), (40,553)], [(38,319), (38,487), (38,317), (38,353), (38,323), (38,318), (28,3), (28,39)], [(30,466), (30,327), (30,280), (30,276), (30,277), (2,91), (2,90), (2,97)], [(38,277), (38,306), (38,319), (38,272), (38,326), (38,275), (38,465), (14,159)], [(42,60), (42,46), (42,85), (42,52), (42,136), (15,375), (15,509)], [(15,374), (15,441), (15,352), (15,510), (15,355), (15,356), (25,38), (25,36)], [(38,276), (38,273), (38,272), (38,271), (38,325), (38,278), (38,464), (38,320), (15,509)]]

private def x9_5 : List (List Route) := [[(38,273), (38,298), (38,316), (38,340), (38,305), (38,297), (38,484), (19,471), (19,283)], [(29,94), (29,107), (50,107), (29,98), (29,174), (29,95), (50,81), (50,82)], [(40,278), (40,304), (24,8), (24,0), (40,322), (40,488), (40,357), (40,344), (40,305)], [(1,24), (1,66), (1,20), (11,18), (11,66), (1,19), (11,19)], [(50,94), (50,107), (29,107), (50,98), (50,95), (50,174), (29,82), (29,81)], [(12,136), (12,151), (12,271), (24,8), (12,140), (12,212), (12,167), (12,143)], [(1,24), (1,70), (11,66), (1,23), (1,44), (1,120), (1,22), (11,17), (11,16)], [(9,314), (9,464), (1,24), (9,278), (9,325), (1,46)], [(1,48), (1,24), (1,125), (1,25), (1,70), (1,27), (1,30), (16,16), (16,21)], [(1,49), (1,26), (23,463), (1,27), (1,126), (1,31), (1,71), (23,542)], [(12,115), (12,60), (12,50), (12,87), (1,26)], [(12,115), (12,272), (12,126), (12,127), (12,196), (12,156), (1,27)], [(12,115), (12,136), (12,138), (12,147), (12,209), (12,164), (12,272)], [(12,49), (12,26), (27,463), (12,126), (12,27), (12,71), (12,31), (27,542)], [(12,60), (12,136), (12,46), (12,48), (12,85), (12,52), (23,535)], [(29,94), (29,90), (29,87), (29,86), (29,85), (29,164), (50,79), (50,80)]]

private def x9_6 : List (List Route) := [[(29,60), (29,94), (29,61), (29,147), (3,237), (29,65), (29,106)], [(40,370), (40,328), (40,356), (40,507), (40,440), (51,360), (51,513)], [(1,49), (1,34), (1,40), (1,32), (1,36), (1,77), (44,356), (44,360)], [(29,60), (29,115), (29,87), (29,50), (1,38)], [(1,50), (44,315), (44,322), (44,351), (44,495), (44,316), (44,320), (1,78)], [(19,466), (19,319), (19,320), (19,355), (19,324), (44,356), (44,352)], [(30,368), (30,328), (30,327), (30,326), (30,497), (30,429), (33,85), (33,70), (30,354)], [(29,86), (29,61), (29,53), (29,50), (29,47), (29,138), (29,48), (38,274)], [(33,26), (33,49), (40,463), (33,71), (33,31), (33,126), (33,27), (40,542)], [(38,166), (38,162), (38,156), (38,313), (38,227), (38,158), (8,79), (8,77), (8,81)], [(19,164), (19,85), (19,87), (19,90), (19,86), (19,94), (8,80), (8,79)], [(38,115), (33,29), (33,128), (33,52), (38,276), (33,31), (33,30), (38,131)], [(19,315), (29,50), (19,495), (19,320), (19,316), (19,351), (19,322), (29,78)], [(38,115), (38,272), (38,156), (38,196), (38,127), (38,126), (1,82)], [(29,50), (29,14), (29,12), (29,8), (29,10), (29,113), (38,283), (38,121)], [(19,464), (29,14), (29,100), (19,495), (19,484), (19,483), (19,526), (19,504), (19,488)]]

private def x9_7 : List (List Route) := [[(19,164), (19,320), (19,169), (19,167), (19,170), (19,233), (19,174), (33,31), (33,67)], [(19,464), (19,272), (19,273), (19,271), (19,276), (19,325), (19,278), (29,12), (19,320)], [(30,466), (44,548), (38,466), (30,327), (30,280), (30,277), (48,16)], [(38,277), (42,42), (38,274), (38,272), (38,326), (38,275), (38,465), (42,21)], [(44,548), (42,46), (42,58), (42,133), (44,558), (42,83), (42,44)], [(38,466), (19,85), (19,90), (19,94), (38,313), (38,312)], [(38,276), (19,164), (38,273), (38,272), (38,271), (38,325), (38,464), (19,172)], [(19,273), (19,316), (19,484), (19,298), (19,297), (19,340), (19,305), (38,283), (38,471)], [(40,377), (40,370), (40,517), (40,371), (40,445), (40,372), (12,8), (12,11), (20,535)], [(5,548), (1,46), (1,58), (1,133), (5,558), (1,44), (1,83)], [(1,134), (1,47), (3,241), (1,44), (1,59), (1,84), (3,239)], [(30,364), (30,328), (30,497), (30,429), (33,85), (33,70), (30,352)], [(46,60), (46,115), (46,87), (46,50), (22,38)], [(46,60), (42,8), (46,56), (46,89), (46,51), (42,33)], [(12,60), (20,548), (12,136), (12,46), (12,48), (12,85), (12,52), (20,547)], [(19,466), (12,136), (12,123), (12,125), (12,190), (12,284), (12,154), (12,128), (19,464)]]

private def x9_8 : List (List Route) := [[(29,60), (29,115), (38,60), (29,87), (29,50)], [(38,87), (26,314), (38,93), (38,169), (38,96), (38,89), (26,235), (26,169)], [(29,86), (29,61), (29,53), (29,47), (29,50), (29,138), (29,48), (30,241), (30,252)], [(30,325), (30,328), (30,327), (30,326), (30,497), (30,429), (33,85), (33,70), (30,361)], [(30,325), (30,314), (33,46), (30,278), (30,464), (33,24)], [(19,87), (8,87), (8,89), (8,169), (8,96), (19,169), (19,89)], [(13,426), (13,420), (13,418), (13,419), (13,423), (13,459), (13,443), (13,427), (29,116), (29,104)], [(13,257), (13,420), (13,246), (13,252), (13,364), (13,264), (29,12), (29,113)], [(13,420), (13,392), (13,393), (29,5), (29,100), (13,399), (13,452), (13,433), (13,411)], [(19,464), (19,272), (19,271), (19,273), (19,276), (19,325), (19,278), (30,110), (30,107)], [(1,60), (1,151), (1,62), (1,64), (22,11), (38,276), (1,105), (1,95)], [(1,60), (1,61), (1,147), (1,94), (30,237), (1,106), (1,65)], [(38,115), (38,113), (1,94), (38,272), (38,177), (38,117), (38,114)], [(38,115), (38,271), (38,197), (38,151), (38,169), (1,96)], [(38,466), (35,548), (30,466), (38,277), (38,327), (38,280), (45,16)], [(38,277), (38,274), (38,319), (38,326), (38,308), (38,275), (38,465), (42,46), (42,24)]]

private def x9_9 : List (List Route) := [[(42,60), (42,46), (42,85), (42,52), (42,136), (42,48), (35,535)], [(42,26), (42,49), (32,463), (42,71), (42,31), (42,126), (42,27), (32,542)], [(40,548), (30,466), (32,548), (38,466), (30,327), (30,276), (30,280), (30,277), (45,18)], [(38,277), (38,274), (38,272), (38,326), (38,275), (38,465), (42,46), (42,24), (38,279)], [(40,548), (42,60), (42,46), (42,85), (42,52), (42,136), (42,48), (40,547)], [(13,257), (40,546), (13,418), (13,242), (13,243), (13,250), (13,362), (13,262), (40,447)], [(13,418), (40,545), (13,390), (13,397), (13,450), (13,431), (13,389), (13,409), (40,446)], [(43,257), (20,546), (43,242), (43,362), (43,262), (43,243), (43,418), (43,250), (20,447)], [(38,276), (38,273), (38,272), (38,271), (38,325), (38,278), (38,464), (26,110), (26,107)], [(14,275), (14,486), (14,318), (14,301), (14,303), (14,307), (14,342), (14,300), (15,553), (15,460)], [(14,480), (13,417), (14,486), (14,479), (14,474), (14,501), (14,523), (14,473), (13,380), (13,446)], [(14,138), (14,275), (14,137), (14,149), (14,199), (14,168), (14,144), (2,289)], [(14,295), (14,275), (14,479), (14,288), (14,289), (14,335), (14,287), (38,219), (38,265)], [(14,138), (14,155), (14,124), (14,192), (14,125), (2,275), (14,288), (14,130), (14,127)], [(30,326), (30,341), (30,373), (30,353), (30,345), (30,343), (30,505), (30,439), (30,342), (33,88)], [(38,332), (38,209), (38,247), (38,192), (38,394), (38,205), (38,224), (38,198), (1,99)]]

private def x9_10 : List (List Route) := [[(30,319), (30,487), (30,353), (30,323), (30,317), (30,318), (36,39), (36,3)], [(38,267), (14,155), (38,228), (38,224), (38,222), (38,227), (38,225), (38,415), (14,158)], [(15,368), (15,429), (15,497), (15,327), (15,328), (15,326), (19,85), (19,70), (15,354)], [(38,332), (38,190), (38,209), (38,247), (38,192), (38,394), (1,100), (38,200), (38,219)], [(30,306), (30,308), (30,358), (30,345), (30,323), (30,309), (30,489), (30,307), (33,55), (1,103)], [(38,332), (38,197), (38,190), (38,247), (38,394), (1,100), (38,204), (38,223)], [(38,332), (38,190), (38,209), (38,247), (38,192), (38,394), (38,203), (38,222), (38,196)], [(38,189), (38,190), (1,100), (38,218), (38,330), (38,244), (38,187), (38,391)], [(1,100), (1,109), (19,475), (19,468), (19,483), (19,521), (19,498), (19,467), (1,102)], [(15,497), (15,506), (15,518), (15,532), (15,541), (15,508), (15,505), (19,167), (19,221)], [(19,284), (19,271), (15,529), (19,311), (19,475), (19,291), (19,334), (19,286), (15,556)], [(2,139), (2,137), (2,138), (2,149), (2,211), (4,423), (2,142), (2,165), (2,301), (4,425)], [(38,332), (38,341), (38,336), (38,347), (38,365), (38,333), (38,500), (38,434), (14,474), (14,285)], [(14,138), (14,124), (14,155), (14,192), (14,125), (2,275), (14,285), (14,129), (2,150)], [(2,139), (2,137), (2,138), (2,149), (2,275), (2,199), (2,144), (2,168), (14,289)], [(15,368), (30,277), (15,366), (15,372), (30,487), (15,444), (15,516), (15,369), (15,367)]]

private def x9_11 : List (List Route) := [[(38,332), (38,326), (14,155), (38,338), (38,367), (38,335), (38,503), (38,437)], [(15,368), (15,429), (15,325), (15,497), (15,327), (15,326), (19,70), (15,350), (19,83)], [(15,429), (15,366), (15,497), (15,327), (15,328), (15,326), (19,85), (15,355)], [(38,332), (38,325), (15,497), (38,366), (38,337), (38,334), (38,502), (38,436)], [(38,332), (38,346), (38,340), (38,331), (38,363), (38,329), (38,499), (38,432), (19,468), (19,281)], [(15,466), (19,154), (19,123), (15,464), (19,133), (19,281), (19,120), (19,186)], [(15,466), (15,497), (15,464), (15,465), (19,136), (19,190), (15,528), (15,491)], [(30,267), (30,247), (30,253), (30,261), (30,256), (30,424), (1,104), (30,367), (30,251)], [(30,267), (2,155), (30,228), (30,227), (30,224), (30,222), (30,415), (30,225), (2,158)], [(30,326), (30,209), (30,253), (30,182), (30,400), (30,199), (30,234), (30,216)], [(30,319), (30,173), (30,164), (30,234), (30,171), (30,168), (2,162), (2,160)], [(38,207), (38,209), (38,250), (38,325), (38,233), (38,215), (38,407)], [(38,197), (38,243), (38,189), (38,393), (38,230), (38,340), (38,214), (13,384)], [(30,277), (30,295), (30,482), (2,166), (2,164), (2,173), (30,338), (30,294), (30,292)], [(38,341), (38,326), (38,343), (38,353), (38,373), (38,345), (38,342), (38,505), (38,439), (14,129)], [(42,85), (2,166), (2,319), (42,88), (42,92), (42,95), (42,167), (2,232)]]

private def x9_12 : List (List Route) := [[(2,166), (2,164), (2,173), (2,319), (2,168), (2,171), (2,234), (30,162), (30,160)], [(38,327), (38,366), (38,326), (38,328), (38,497), (38,429), (38,355), (15,350)], [(15,466), (38,325), (38,362), (38,340), (38,344), (38,504), (38,438)], [(30,326), (30,319), (30,308), (30,277), (30,274), (30,465), (30,275), (33,46), (33,24)], [(38,182), (38,326), (38,253), (38,199), (38,400), (29,25), (38,198), (38,227), (38,196)], [(19,85), (30,319), (30,166), (19,167), (19,92), (19,95), (19,88), (30,232)], [(38,207), (38,197), (38,325), (38,252), (1,107), (38,196), (38,226), (38,195), (38,399)], [(19,315), (19,271), (19,304), (19,296), (38,189), (38,246), (19,483), (19,297), (19,339)], [(38,327), (38,326), (38,325), (38,368), (38,497), (38,429), (42,70), (38,350), (42,83)], [(19,133), (19,136), (19,188), (19,145), (13,133), (19,163), (19,297), (19,135), (13,132)], [(30,326), (30,182), (30,240), (30,184), (30,179), (30,177), (30,386), (30,180), (29,22)], [(30,115), (30,272), (30,182), (30,166), (30,139), (30,152), (29,18)], [(13,419), (13,394), (13,393), (13,390), (13,451), (13,432), (13,410), (41,523), (43,467)], [(43,296), (43,304), (43,271), (43,315), (13,246), (13,189), (43,339), (43,297), (43,483)], [(38,197), (38,325), (1,107), (38,181), (38,177), (38,239), (38,183), (38,176), (38,385)], [(38,327), (38,326), (38,368), (38,328), (38,497), (38,429), (42,85), (42,70), (38,354)]]

private def x9_13 : List (List Route) := [[(37,90), (37,74), (37,75), (37,72), (37,160), (47,68), (47,69), (47,67)], [(38,327), (38,326), (38,325), (38,328), (38,497), (38,429), (42,85), (42,70), (38,361)], [(13,243), (13,190), (43,362), (13,390), (13,329), (13,185), (13,217), (43,498)], [(30,259), (30,247), (30,365), (30,265), (30,254), (30,421), (30,249), (1,108), (1,380)], [(2,275), (2,295), (2,289), (2,479), (2,287), (2,288), (2,335), (30,265), (30,219)], [(38,256), (38,247), (38,267), (38,253), (38,261), (38,424), (2,480), (38,367), (38,251)], [(38,255), (38,247), (38,266), (38,366), (38,250), (38,252), (38,260), (38,423), (13,116)], [(38,247), (38,263), (38,243), (38,246), (38,258), (38,419), (1,109), (1,381), (38,363)], [(2,275), (2,301), (2,303), (2,318), (2,486), (2,300), (2,307), (2,342), (4,460), (4,553)], [(38,366), (2,277), (38,368), (38,372), (2,487), (38,369), (38,367), (38,516), (38,444)], [(15,466), (38,366), (38,362), (38,364), (38,370), (38,515), (38,443), (13,112), (38,363)], [(2,319), (2,487), (2,317), (2,318), (2,323), (2,353), (13,39), (13,3)], [(37,47), (37,53), (37,86), (37,50), (37,61), (37,48), (37,138), (38,241), (38,252)], [(4,466), (30,362), (30,370), (30,366), (30,364), (30,515), (30,443), (1,112), (30,363)], [(1,112), (1,111), (1,113), (1,116), (1,134), (1,175), (1,270), (12,112), (12,116), (12,270)], [(4,466), (4,497), (4,464), (4,465), (8,136), (8,190), (4,491), (4,528)]]

private def x9_14 : List (List Route) := [[(4,466), (30,262), (30,268), (30,266), (30,264), (30,263), (30,427), (4,492), (12,112)], [(4,492), (4,491), (4,508), (4,512), (4,530), (4,489), (4,490), (46,15), (46,6), (46,103)], [(4,466), (30,325), (30,362), (30,344), (30,340), (30,504), (30,438)], [(8,115), (8,276), (8,207), (25,52), (25,128), (8,131), (8,161), (25,30)], [(30,257), (1,115), (30,370), (30,268), (30,260), (30,258), (30,426), (1,113)], [(38,94), (38,107), (46,107), (38,98), (38,174), (38,95), (46,81), (46,82)], [(12,24), (12,70), (0,66), (12,23), (12,44), (12,120), (12,22), (0,17), (0,16)], [(25,48), (25,24), (25,70), (25,125), (25,25), (25,30), (25,27), (12,21), (12,16)], [(30,366), (30,247), (30,266), (30,250), (30,260), (30,255), (30,252), (30,423), (1,116)], [(4,506), (4,497), (4,508), (4,518), (4,532), (4,541), (4,505), (8,167), (8,221)], [(30,325), (30,250), (30,209), (30,207), (30,233), (30,215), (30,407)], [(30,164), (30,320), (30,233), (30,174), (30,170), (30,169), (30,167), (8,161), (8,156)], [(30,278), (30,147), (30,151), (13,278), (30,238), (30,215), (30,174), (30,153)], [(13,197), (13,325), (13,183), (13,239), (13,385), (13,176), (13,177), (13,181), (0,17)], [(30,107), (30,94), (49,107), (30,174), (30,98), (30,95), (49,82), (49,81)], [(25,52), (25,64), (4,534), (25,92), (25,143), (25,55), (4,511), (4,512)]]

private def x9_15 : List (List Route) := [[(4,517), (30,276), (4,514), (4,515), (38,492), (4,516), (4,536), (4,543), (30,291)], [(38,306), (38,308), (38,309), (38,323), (38,358), (38,345), (38,307), (38,489), (13,103), (42,55)], [(42,52), (42,64), (35,534), (42,55), (42,92), (42,143), (35,511), (35,512)], [(4,517), (4,514), (4,534), (4,518), (4,520), (4,544), (25,37), (25,41), (25,35)], [(30,115), (30,276), (30,207), (25,11), (30,170), (30,153), (30,143), (25,7)], [(25,11), (21,535), (25,49), (25,8), (25,114), (25,13), (25,9)], [(25,49), (30,90), (25,36), (25,34), (25,77), (25,40), (25,32)], [(38,278), (38,304), (25,8), (25,0), (38,305), (38,322), (38,357), (38,344), (38,488)], [(9,466), (1,123), (1,154), (9,464), (1,133), (1,120), (1,186), (1,281)], [(1,134), (1,124), (1,155), (3,387), (1,120), (1,187), (1,282), (3,385)], [(9,466), (1,123), (1,125), (1,136), (1,190), (1,128), (1,154), (1,284)], [(1,115), (1,190), (1,124), (1,154), (1,284), (3,392)], [(1,125), (1,124), (1,138), (1,192), (1,155), (12,275), (1,127), (1,130), (1,288)], [(1,115), (1,272), (1,126), (1,127), (1,196), (1,156), (12,27)], [(12,48), (12,125), (12,24), (12,25), (12,70), (12,27), (12,30), (7,16), (7,21)], [(25,48), (25,24), (25,70), (25,125), (25,25), (12,24), (12,18), (12,20), (25,28)]]

private def x9_16 : List (List Route) := [[(1,133), (8,136), (8,145), (8,188), (8,163), (8,297), (8,135), (1,132)], [(30,257), (30,364), (30,264), (30,252), (30,246), (30,420), (12,113), (12,12)], [(8,271), (8,136), (8,151), (12,8), (8,143), (8,167), (8,140), (8,212)], [(1,133), (1,136), (1,145), (1,188), (8,133), (1,135), (1,163), (1,297), (8,132)], [(34,213), (34,325), (30,271), (34,392), (34,245), (34,231)], [(8,115), (8,271), (8,151), (8,197), (8,169), (12,19)], [(12,50), (12,138), (12,48), (12,47), (12,61), (12,86), (12,53), (13,252), (13,241)], [(12,138), (12,125), (12,124), (12,192), (12,155), (1,275), (12,285), (12,129), (1,150)], [(12,48), (12,125), (12,24), (12,25), (12,70), (7,20), (7,18), (7,24), (12,28)], [(1,115), (1,151), (1,197), (1,271), (1,169), (12,19)], [(12,18), (0,18), (0,20), (0,66), (12,66), (0,19), (12,19)], [(30,325), (30,197), (30,239), (30,183), (30,181), (30,177), (30,385), (30,176), (1,172)], [(30,115), (30,271), (30,197), (30,151), (30,169), (13,96)], [(13,423), (13,394), (13,399), (13,397), (13,455), (13,436), (13,414), (13,403), (41,501)], [(13,252), (13,197), (13,325), (13,207), (7,20), (13,399), (13,195), (13,196), (13,226)], [(1,151), (1,147), (1,278), (13,151), (1,215), (1,238), (1,153), (1,174)]]

private def x9_17 : List (List Route) := [[(30,115), (30,276), (30,207), (42,52), (42,128), (30,161), (30,131), (42,30)], [(13,60), (13,151), (13,62), (13,64), (25,11), (30,276), (13,105), (13,95)], [(13,60), (25,8), (13,51), (13,89), (13,56), (25,33)], [(13,250), (13,190), (43,262), (13,397), (13,334), (13,193), (13,221), (13,202)], [(13,151), (13,136), (13,271), (25,8), (13,212), (13,140), (13,167), (13,143)], [(30,332), (30,363), (30,346), (30,340), (30,331), (30,499), (30,432), (30,329), (8,468), (8,281)], [(30,263), (30,247), (30,243), (30,258), (30,246), (30,419), (13,381), (13,109), (30,363)], [(8,271), (8,284), (4,529), (8,291), (8,311), (8,475), (8,286), (8,334), (4,556)], [(30,197), (30,243), (30,189), (30,393), (30,340), (30,230), (30,214), (1,384)], [(0,24), (0,70), (12,66), (0,22), (0,23), (0,44), (0,120), (12,17), (12,16)], [(4,534), (13,101), (13,13), (13,40), (13,3), (13,4), (13,2), (13,7), (4,536)], [(13,49), (4,535), (13,8), (13,11), (13,13), (13,114), (13,9)], [(1,188), (1,190), (1,243), (34,362), (1,390), (1,185), (1,217), (1,329), (34,498)], [(1,190), (1,250), (34,262), (1,397), (1,193), (1,202), (1,221), (1,334)], [(1,192), (1,199), (1,251), (1,398), (1,194), (1,206), (1,225), (1,335), (12,287)], [(0,25), (0,24), (0,48), (0,125), (0,70), (18,20), (18,18), (18,24), (0,28)]]

private def x9_18 : List (List Route) := [[(1,188), (1,325), (1,213), (1,245), (1,392), (8,271), (1,231)], [(13,424), (13,394), (13,400), (13,398), (13,456), (13,437), (13,415), (13,404), (1,210)], [(30,115), (30,128), (30,292), (30,203), (30,160), (30,130), (6,32), (6,35)], [(30,90), (30,160), (30,75), (30,74), (30,72), (49,68), (49,67), (49,69)], [(30,115), (30,90), (30,52), (30,53), (21,535), (21,534), (30,65)], [(49,90), (49,75), (49,72), (49,74), (49,160), (30,68), (30,69), (30,67)], [(13,394), (13,421), (13,405), (13,396), (13,453), (13,434), (13,412), (13,401), (39,473), (1,248)], [(2,465), (2,487), (2,485), (2,486), (2,489), (2,505), (2,527), (6,140), (6,193)], [(8,468), (8,477), (8,471), (8,494), (8,484), (8,469), (8,499), (8,522), (32,449), (32,448), (1,382)], [(1,392), (1,418), (32,545), (1,390), (1,397), (1,389), (1,409), (1,431), (1,450), (32,446)], [(1,394), (1,396), (1,405), (1,421), (1,401), (1,412), (1,434), (1,453), (13,248), (31,473)], [(1,396), (1,398), (1,406), (1,422), (1,395), (1,402), (1,413), (1,435), (1,454), (13,454), (13,395)], [(1,394), (1,400), (1,424), (1,398), (1,404), (1,415), (1,437), (1,456), (13,210)], [(13,199), (13,192), (13,251), (13,398), (13,335), (13,225), (13,206), (13,194), (0,287)], [(13,211), (13,192), (13,249), (13,396), (13,333), (13,220), (13,201), (13,191), (0,148), (0,300)]]

private def parts9 : ℕ → List (List Route)
  | 0 => x9_0
  | 1 => x9_1
  | 2 => x9_2
  | 3 => x9_3
  | 4 => x9_4
  | 5 => x9_5
  | 6 => x9_6
  | 7 => x9_7
  | 8 => x9_8
  | 9 => x9_9
  | 10 => x9_10
  | 11 => x9_11
  | 12 => x9_12
  | 13 => x9_13
  | 14 => x9_14
  | 15 => x9_15
  | 16 => x9_16
  | 17 => x9_17
  | 18 => x9_18
  | _ => []

private def tree9 : List (ℕ × ℕ) := [(0,9), (0,3), (0,1), (9,6), (9,8), (3,2), (6,14), (6,7), (8,15), (8,10), (2,4), (14,11), (14,13), (7,5), (11,17), (11,12), (13,18), (17,16), (16,19)]

private def L9 : Layer := regionLayer v9 20 (registered b9)

private def v10 : Array Plane := #[⟨(0,2,(-2)),by decide⟩, ⟨(0,4,(-4)),by decide⟩, ⟨(1,2,(-3)),by decide⟩, ⟨(1,2,(-2)),by decide⟩, ⟨(1,3,(-4)),by decide⟩, ⟨(1,3,(-3)),by decide⟩, ⟨(1,4,(-4)),by decide⟩, ⟨(2,1,(-3)),by decide⟩, ⟨(2,2,(-4)),by decide⟩, ⟨(2,2,(-3)),by decide⟩, ⟨(2,3,(-5)),by decide⟩, ⟨(2,3,(-4)),by decide⟩, ⟨(3,0,(-3)),by decide⟩, ⟨(3,1,(-4)),by decide⟩, ⟨(3,1,(-3)),by decide⟩, ⟨(3,2,(-5)),by decide⟩, ⟨(3,2,(-4)),by decide⟩, ⟨(4,0,(-4)),by decide⟩, ⟨(4,0,(-3)),by decide⟩, ⟨(4,1,(-5)),by decide⟩, ⟨(4,1,(-4)),by decide⟩, ⟨(5,0,(-5)),by decide⟩, ⟨(5,0,(-4)),by decide⟩, ⟨(5,1,(-5)),by decide⟩, ⟨(0,2,(-1)),by decide⟩, ⟨(0,3,(-3)),by decide⟩, ⟨(0,3,(-2)),by decide⟩, ⟨(0,4,(-3)),by decide⟩, ⟨(0,5,(-4)),by decide⟩, ⟨(1,1,(-2)),by decide⟩, ⟨(1,4,(-5)),by decide⟩, ⟨(2,1,(-2)),by decide⟩, ⟨(2,4,(-5)),by decide⟩, ⟨(3,0,(-2)),by decide⟩, ⟨(3,3,(-5)),by decide⟩, ⟨(4,(-1),(-3)),by decide⟩, ⟨(4,2,(-5)),by decide⟩, ⟨(5,(-1),(-4)),by decide⟩, ⟨(5,1,(-6)),by decide⟩, ⟨(6,0,(-5)),by decide⟩]

private def b10 : Registry := ⟨560, 0x7db040000003ef840000001f6e20000000f96900000007db180000003fe840000001ee520000000f723000000079b180000003cc8e0000001e6460800000fff000000007bb840000003d9ce0000001eca50800000df6100000006f91800000036fc00000001b6d20000000db6300000006db0c0000003698e00000017ec10000000bf2300000005ff800000002fdc4000000177c20000000bb6900000005db180000002e5e4000000173da0000000b96b00000005cb488000002e58c100000172562000000b92b04000005c94a8000002e48c9000001724618000009fe100000004fd1800000027da400000013ee600000009f2b00000004fb1820000027d8e00000013be200000009d7900000004eb9800000026f8c0000001374700000009b7900000004db9800000026fb4000000136d220000009b6304000004d95880000026cac10000013652a0000009b2930000004d91920000026c8c300000136d700000009a6384000004cf182000002668c90000013346180000099fd00000004cbd8000000265e6000000132f22000000997304000004cf68800000265a5400000132d26000000996324000004cb18600000266bc4000001335e080000099ad50000004c95a800000264acc00000132564800000992b14000004c958600000264a5c0000013252a400000992934000004c91d2000002648e30000013246680000099232c000004c918680000267be000000132d72000000996b84000003ff800000001ec8c1000000f6c70000000772d00000003bb182000001ce8c1000000e6c60800000732b1000000399582000001cca54000000e652600000073238400000399192000001cc8c3000000e4c708000007262a400000333dc0000001994a9000000bee600000005f2b00000002fb1820000017d8e0000000b7c600000005b7300000002db4880000016d8c1000000b65620000005b2b04000002d94a80000016ca4c000000b64708000005b2324000002d918600000169ce0000000b6d700000005a6384000002bf1820000015dcc1000000ae5e0000000576b10000002bb5820000015ca54000000ae526000000576384000002bb1920000015d8c3000000ace5480000053e3040000029d5880000014eac1000000a752a00000053a9300000029d1c20000014e8c9000000a74618000005373040000029b5820000014da54000000a6d26000000532f10000002997820000014cb54000000a65a6000000536b90000002995c20000014cad4000000a6561800000532970000002994a90000014cacd000000a6c7480000053638c0000029919a0000014c8cb000000a6461a000005673840000029b7c000000149ae4000000a4d708000005263a4000002931c6000001498a34000008cf720000004652b400000232956000001194a34000003fe600000001fab00000000ff1c00000007f8c10000003ed220000001f7b00000000fb9c00000007dcc10000003e5e00000001f6b80000000f95880000007dac10000003e5260000001f6384000000f91920000007d8c30000003cd700000001df300000000ebd8000000075e440000003ae608000001bf300000000df5800000006fa6000000037d220000001be380000000df1820000006eae0000000375620000001bab04000000dd4980000006e8c900000036f220000001b7304000000db6880000006da5400000036d660000001b6324000000db1860000006cbc4000000365e08000001b2d30000000d95a80000006cac30000003652e0000001b2b34000000d91d20000006c8cd000000364658000001b7b80000000db7c00000006dae400000036d7080000019fb00000000cfc8800000067cc100000033da200000019eb04000000cf5c800000067a5400000033d2600000019e324000000cf1c600000067be00000003357200000019ab84000000cd58600000066acd00000032fa2000000197b90000000cbca800000065ecc00000032e6480000019738c000000cb6a800000065b4c00000032d2e000000196952000000cb59a000000658cd00000032c6580000019638d000000cd7a800000064bcc000000325e4800000192f14000000c978600000064b4d0000003256e000000192b54000000c95a900000064ac34000003252e800000192b3c000000c91da000000648dd00000032467800000197f80000000c3dc800000065ee100000032df2000000196f84000000cb5e800000065aec00000032d74800000196b94000000cb5c6000000618fd00000030c55a0000017f304000000bf5880000005fac10000002f52600000017e384000000bf1920000005f8c30000002ef62000000177b04000000bbc980000005dcc90000002ee71800000176f10000000bb7820000005cb4c0000002ed72000000176b84000000b95a80000005dac30000002e52e000000172952000000b959a0000005d8e90000002ec71800000172334000000bb1960000005d8c34000002edf0000000166b90000000b35c200000055ec10000002aff000000013f3040000009f5c00000004fac400000027d6080000013e9900000009f1c20000004f8c900000027c6180000013af100000009d5c80000004eae10000002756a00000013ab300000009d5920000004eac50000002756180000013a9700000009d49a0000004e8cd00000027465800000137b100000009bd820000004dcc900000026e71800000136b0c0000009b5b80000004da5480000026d6680000013638d0000009b7c20000004cbd4000000265e6000000132f240000009978a0000004cbc3000000265ae000000132d340000009b5e80000004caec00000026d74800000132b94000000995c60000004cad480000026561a00000132b74000000994b90000004cacf00000026c768000001363ac000000991ba0000004c8cf00000026465a00000127b9000000093dc20000004dbe400000024df0800000126bd0000000935d800000049ae900000024d72800000126b8c000000931fa00000047ec100000023f6600000011f3240000008f78800000047bc100000023d7080000011eb500000008f58600000047aec00000023d2e00000011eb340000008f19600000046be4000000235f080000011af140000008d69a00000046af40000002357600000011ab940000008d5ba00000046acf00000022fe0800000117b900000008bdc600000045e7400000022f6e0000001179520000008bd9a00000045ccd00000022e75800000116f500000008b78600000045b5c00000022d71800000116b0d0000008b5f800000045add00000022d6e400000116b3c0000008b196800000458fd00000022c778000001162ad000000897c600000044bd5000000225ae800000112f3c000000895ea00000044ae70000002256f800000112b760000008959e800000448fd0000002247780000011237c000000891bb000000448cf40000020f728000001073f40000008b7da00000041ae700000020d7e8000001063fc000000831fb0000001fee00000000cf7a0000000652f40000002fdc200000015ec50000000af618000000473f400000022fc6000000116f480000008b73800000045bf4000000229fa00000007fc100000003fe600000001fb840000000fd8600000007ecd00000003df080000001ef0c0000000f7d800000007bcd00000003d7180000001eb0d0000000f5da00000007add00000003d6780000001e3740000000f19e000000076e900000003b7180000001cfa40000000e7c6000000072f50000000397380000001afd00000000d7ca00000006bd5000000035e680000001af1c0000000d5ce00000006adf000000031fa800000018fb40000000c7ce000000062df80000002fe2800000017f8c0000000bfd800000005ee340000002f6e800000017bbc0000000b9ba00000005cef00000002e75a00000016f8c0000000b78680000005bed00000002dee800000016f3c0000000b5c680000005afd00000002d77800000016b7c0000000b5bb00000005acf40000002c7e80000001637c0000000b1bb000000058ef40000002bf1800000015b9c0000000a9de000000053ed000000029f5800000014f9c0000000a7c6800000052f700000002977800000014b9d000000097ce00000004bd7000000025e7a00000012d7c000000095ee00000004aef4000000256fc00000012b7d000000091fe000000048df8000000246fa00000010f7d000000085fe000000042dfc000000207fc0000001037f00000003fc600000001efd00000000f73800000006ff4000000037de00000001afd80000000d73a00000006bfc00000002fce000000017e340000000bfe800000005bdc00000002dde000000016e7400000009f3a00000004bfd⟩

private def m10 : Array Move := #[⟨0,-2,1,[(7,0), (8,2), (9,3), (10,4), (11,5), (12,7), (13,8), (14,9), (15,10), (16,11), (17,15), (18,16), (19,17), (20,18), (21,22), (22,23), (23,24), (31,1), (32,6), (34,12), (35,13), (36,19), (37,20), (39,27)]⟩, ⟨0,-1,-1,[(4,0), (5,1), (6,3), (8,7), (10,8), (11,9), (13,13), (14,14), (15,15), (16,16), (19,20), (20,21), (23,26), (30,2), (32,11), (34,18), (36,23), (38,25)]⟩, ⟨0,-1,0,[(2,0), (3,1), (4,2), (5,3), (6,5), (7,7), (8,8), (9,9), (10,10), (11,11), (12,13), (13,15), (14,16), (15,17), (16,18), (17,20), (18,21), (19,22), (20,23), (21,25), (22,26), (23,27), (30,4), (32,12), (33,14), (34,19), (36,24), (39,28)]⟩, ⟨0,-1,1,[(2,2), (3,3), (4,4), (5,5), (6,6), (7,8), (8,10), (9,11), (11,12), (12,15), (13,17), (14,18), (16,19), (17,22), (18,23), (20,24), (22,27), (29,0), (31,9), (33,16), (35,20), (37,25)]⟩, ⟨0,0,-1,[(1,2), (2,7), (4,8), (5,9), (6,11), (7,13), (8,15), (9,16), (10,17), (11,18), (13,20), (14,21), (15,22), (16,23), (19,25), (20,26), (23,28), (25,0), (26,1), (27,3), (28,5), (30,10), (31,14), (32,19), (34,24), (36,27)]⟩, ⟨0,0,0,[(0,0), (1,4), (2,8), (3,9), (4,10), (5,11), (6,12), (7,15), (8,17), (9,18), (11,19), (12,20), (13,22), (14,23), (16,24), (17,25), (18,26), (20,27), (22,28), (24,1), (25,2), (26,3), (27,5), (28,6), (29,7), (31,16), (33,21)]⟩, ⟨1,-2,6,[(7,2), (8,0), (9,3), (11,1), (12,10), (13,8), (14,11), (15,7), (16,9), (17,17), (18,19), (19,15), (20,18), (21,22), (22,24), (23,23), (31,5), (33,12), (36,16), (38,20), (39,27)]⟩, ⟨1,-1,5,[(2,0), (3,3), (5,1), (7,8), (8,7), (9,9), (12,17), (13,15), (14,18), (15,13), (16,16), (17,22), (18,24), (19,20), (20,23), (21,25), (22,27), (23,26), (29,2), (31,11), (33,19), (34,14), (36,21), (39,28)]⟩, ⟨1,-1,6,[(2,2), (3,5), (4,0), (5,3), (6,1), (7,10), (8,8), (9,11), (10,7), (11,9), (13,17), (14,19), (15,15), (16,18), (19,22), (20,24), (23,27), (29,4), (31,12), (34,16), (36,23), (38,25)]⟩, ⟨1,0,5,[(0,2), (2,8), (3,11), (4,7), (5,9), (7,17), (8,15), (9,18), (10,13), (11,16), (13,22), (14,24), (15,20), (16,23), (19,25), (20,27), (23,28), (24,5), (25,0), (26,3), (27,1), (29,10), (31,19), (32,14), (34,21), (36,26)]⟩, ⟨1,0,6,[(0,4), (1,0), (2,10), (3,12), (4,8), (5,11), (6,9), (8,17), (9,19), (10,15), (11,18), (15,22), (16,24), (24,6), (25,2), (26,5), (27,3), (28,1), (30,7), (32,16), (34,23), (36,27)]⟩, ⟨2,-1,0,[(1,20), (2,7), (4,15), (5,16), (6,23), (7,0), (8,8), (9,9), (10,17), (11,18), (13,2), (14,3), (15,10), (16,11), (19,4), (20,5), (23,6), (25,13), (26,14), (27,21), (28,26), (30,22), (31,1), (32,24), (34,19), (36,12)]⟩, ⟨2,0,-1,[(2,13), (3,14), (4,20), (5,21), (6,26), (7,7), (8,15), (9,16), (10,22), (11,23), (12,0), (13,8), (14,9), (15,17), (16,18), (17,2), (18,3), (19,10), (20,11), (21,4), (22,5), (23,12), (30,25), (32,27), (33,1), (34,24), (36,19), (39,6)]⟩, ⟨2,0,0,[(0,13), (1,25), (2,15), (3,16), (4,22), (5,23), (6,27), (7,8), (8,17), (9,18), (11,24), (12,2), (13,10), (14,11), (16,19), (17,4), (18,5), (20,12), (22,6), (24,14), (25,20), (26,21), (27,26), (28,28), (29,7), (31,9), (33,3)]⟩, ⟨2,1,-2,[(7,13), (8,20), (9,21), (10,25), (11,26), (12,7), (13,15), (14,16), (15,22), (16,23), (17,8), (18,9), (19,17), (20,18), (21,10), (22,11), (23,19), (31,14), (32,28), (34,27), (35,0), (36,24), (37,2), (39,12)]⟩, ⟨2,1,-1,[(2,20), (3,21), (4,25), (5,26), (6,28), (7,15), (8,22), (9,23), (11,27), (12,8), (13,17), (14,18), (16,24), (17,10), (18,11), (20,19), (22,12), (29,13), (31,16), (33,9), (35,2), (37,4)]⟩, ⟨3,-1,5,[(0,10), (1,22), (2,8), (3,11), (4,15), (5,18), (6,23), (7,0), (8,7), (9,9), (10,13), (11,16), (14,1), (24,12), (25,17), (26,19), (27,24), (28,27), (29,2), (30,20), (31,3), (32,21), (34,14)]⟩, ⟨3,0,5,[(2,17), (3,19), (4,22), (5,24), (6,27), (7,8), (8,15), (9,18), (10,20), (11,23), (12,0), (13,7), (14,9), (15,13), (16,16), (18,1), (29,10), (30,25), (31,11), (32,26), (33,3), (34,21), (36,14)]⟩, ⟨3,0,6,[(7,10), (8,17), (9,19), (10,22), (11,24), (12,2), (13,8), (14,11), (15,15), (16,18), (17,0), (18,3), (19,7), (20,9), (22,1), (31,12), (32,27), (33,5), (34,23), (36,16)]⟩, ⟨3,1,5,[(7,17), (8,22), (9,24), (10,25), (11,27), (12,8), (13,15), (14,18), (15,20), (16,23), (17,7), (18,9), (19,13), (20,16), (23,14), (31,19), (32,28), (33,11), (34,26), (35,0), (36,21)]⟩, ⟨4,4,0,[(0,13), (2,7), (3,16), (7,8), (8,0), (9,9), (11,1), (12,10), (13,2), (14,11), (16,3), (17,4), (18,12), (20,5), (22,6), (24,21), (26,14), (29,15), (31,18), (33,19)]⟩, ⟨4,5,-1,[(2,13), (3,21), (5,14), (7,15), (8,7), (9,16), (12,17), (13,8), (14,18), (15,0), (16,9), (17,10), (18,19), (19,2), (20,11), (21,4), (22,12), (23,5), (29,20), (31,23), (33,24), (34,1), (36,3), (39,6)]⟩, ⟨4,5,0,[(0,20), (2,15), (3,23), (4,7), (5,16), (7,17), (8,8), (9,18), (10,0), (11,9), (13,10), (14,19), (15,2), (16,11), (19,4), (20,12), (23,6), (24,26), (25,13), (26,21), (27,14), (29,22), (31,24), (32,1), (34,3), (36,5)]⟩, ⟨4,6,-2,[(7,20), (8,13), (9,21), (11,14), (12,22), (13,15), (14,23), (15,7), (16,16), (17,17), (18,24), (19,8), (20,18), (21,10), (22,19), (23,11), (31,26), (33,27), (36,9), (38,2), (39,12)]⟩, ⟨4,6,-1,[(2,20), (3,26), (4,13), (5,21), (6,14), (7,22), (8,15), (9,23), (10,7), (11,16), (13,17), (14,24), (15,8), (16,18), (19,10), (20,19), (23,12), (29,25), (31,27), (34,9), (36,11), (38,4)]⟩, ⟨5,5,0,[(2,17), (3,24), (4,10), (5,19), (6,12), (7,15), (8,8), (9,18), (10,2), (11,11), (12,13), (13,7), (14,16), (15,0), (16,9), (18,14), (29,22), (30,4), (31,23), (32,5), (33,21), (34,3), (36,1)]⟩, ⟨5,5,1,[(7,17), (8,10), (9,19), (10,4), (11,12), (12,15), (13,8), (14,18), (15,2), (16,11), (17,7), (18,16), (19,0), (20,9), (23,1), (31,24), (32,6), (33,23), (34,5), (35,13), (36,3)]⟩, ⟨6,2,4,[(0,24), (1,21), (2,18), (3,17), (4,16), (5,15), (6,13), (7,11), (8,9), (9,8), (11,7), (12,5), (13,3), (14,2), (15,1), (16,0), (25,23), (26,22), (27,20), (29,19), (30,14), (31,10), (33,4)]⟩, ⟨6,2,5,[(1,23), (2,19), (4,18), (5,17), (6,15), (7,12), (8,11), (9,10), (10,9), (11,8), (12,6), (13,5), (14,4), (15,3), (16,2), (25,24), (27,22), (28,20), (30,16), (32,7), (34,0)]⟩, ⟨6,3,3,[(0,27), (2,23), (3,22), (4,21), (5,20), (7,18), (8,16), (9,15), (10,14), (11,13), (12,11), (13,9), (14,8), (16,7), (17,3), (18,2), (19,1), (20,0), (25,26), (26,25), (29,24), (31,17), (33,10), (35,5)]⟩, ⟨6,3,4,[(1,26), (2,24), (4,23), (5,22), (6,20), (7,19), (8,18), (9,17), (10,16), (11,15), (12,12), (13,11), (14,10), (15,9), (16,8), (17,5), (18,4), (19,3), (20,2), (25,27), (27,25), (30,21), (32,13), (34,7), (35,6), (36,0)]⟩, ⟨6,4,2,[(0,28), (2,26), (3,25), (7,23), (8,21), (9,20), (12,18), (13,16), (14,15), (15,14), (16,13), (17,9), (18,8), (20,7), (21,1), (22,0), (29,27), (31,22), (33,17), (35,11), (37,3)]⟩, ⟨6,4,3,[(2,27), (4,26), (5,25), (7,24), (8,23), (9,22), (10,21), (11,20), (12,19), (13,18), (14,17), (15,16), (16,15), (17,11), (18,10), (19,9), (20,8), (21,3), (22,2), (23,0), (25,28), (34,13), (35,12), (36,7), (37,5), (38,1)]⟩, ⟨6,4,4,[(1,28), (4,27), (6,25), (8,24), (10,23), (11,22), (13,19), (15,18), (16,17), (17,12), (19,11), (20,10), (21,5), (22,4), (23,2), (30,26), (32,20), (34,15), (36,8), (37,6), (38,3)]⟩, ⟨7,2,-2,[(0,21), (1,24), (2,16), (3,13), (4,18), (5,15), (6,17), (8,9), (9,7), (10,11), (11,8), (13,1), (15,3), (16,0), (25,23), (26,20), (27,22), (29,14), (30,19), (32,10), (34,2)]⟩, ⟨7,2,-1,[(0,23), (2,18), (3,15), (4,19), (5,17), (7,9), (8,11), (9,8), (10,12), (11,10), (12,1), (13,3), (14,0), (15,5), (16,2), (24,20), (25,24), (26,22), (29,16), (31,7), (34,4)]⟩, ⟨7,3,-2,[(0,26), (2,23), (3,20), (4,24), (5,22), (7,16), (8,18), (9,15), (10,19), (11,17), (13,9), (14,7), (15,11), (16,8), (17,1), (19,3), (20,0), (25,27), (26,25), (29,21), (31,13), (34,10), (36,2)]⟩, ⟨7,3,-1,[(0,27), (2,24), (3,22), (7,18), (8,19), (9,17), (12,9), (13,11), (14,8), (15,12), (16,10), (17,3), (18,0), (19,5), (20,2), (24,25), (29,23), (31,15), (33,7), (35,1), (36,4)]⟩, ⟨7,4,-2,[(0,28), (2,27), (3,25), (7,23), (8,24), (9,22), (12,16), (13,18), (14,15), (15,19), (16,17), (17,9), (18,7), (19,11), (20,8), (21,3), (22,0), (23,2), (29,26), (31,20), (33,13), (36,10), (37,1), (38,5)]⟩, ⟨7,5,-3,[(2,28), (7,26), (8,27), (9,25), (12,21), (13,23), (14,20), (15,24), (16,22), (17,16), (18,13), (19,18), (20,15), (21,9), (22,7), (23,8), (35,14), (36,17), (38,11), (39,0)]⟩, ⟨8,1,5,[(0,6), (2,5), (3,4), (7,11), (8,3), (9,2), (12,18), (13,9), (14,8), (15,1), (16,0), (17,16), (18,15), (20,7), (21,14), (22,13), (29,12), (31,10), (33,17), (35,23), (37,21)]⟩, ⟨8,2,4,[(0,12), (2,11), (3,10), (4,3), (5,2), (7,18), (8,9), (9,8), (10,1), (11,0), (12,23), (13,16), (14,15), (16,7), (17,21), (18,20), (19,14), (20,13), (25,5), (26,4), (29,19), (31,17), (33,22), (35,26)]⟩, ⟨8,2,5,[(2,12), (4,5), (5,4), (7,19), (8,11), (9,10), (10,3), (11,2), (12,24), (13,18), (14,17), (15,9), (16,8), (17,23), (18,22), (19,16), (20,15), (21,21), (22,20), (23,13), (25,6), (34,0), (35,27), (36,7), (37,26), (38,14)]⟩, ⟨8,3,3,[(0,19), (1,3), (2,18), (3,17), (4,9), (5,8), (6,0), (7,23), (8,16), (9,15), (11,7), (12,26), (13,21), (14,20), (15,14), (16,13), (25,11), (26,10), (27,2), (29,24), (30,1), (31,22), (33,25)]⟩, ⟨8,3,4,[(1,5), (2,19), (4,11), (5,10), (6,2), (7,24), (8,18), (9,17), (10,9), (11,8), (12,27), (13,23), (14,22), (15,16), (16,15), (17,26), (18,25), (19,21), (20,20), (25,12), (27,4), (30,3), (32,0), (34,7), (35,28), (36,13)]⟩, ⟨8,3,5,[(1,6), (4,12), (6,4), (8,19), (10,11), (11,10), (13,24), (15,18), (16,17), (17,27), (19,23), (20,22), (21,26), (22,25), (23,20), (30,5), (32,2), (34,8), (36,15), (37,28), (38,21)]⟩, ⟨9,2,-2,[(4,1), (7,16), (8,9), (9,7), (10,3), (11,0), (12,23), (13,18), (14,15), (15,11), (16,8), (17,24), (18,22), (19,19), (20,17), (29,14), (31,13), (33,20), (34,2), (35,27), (36,10)]⟩, ⟨9,3,-2,[(0,14), (1,1), (2,16), (3,13), (4,9), (5,7), (6,0), (7,23), (8,18), (9,15), (10,11), (11,8), (12,27), (13,24), (14,22), (15,19), (16,17), (29,21), (30,3), (31,20), (32,2), (33,25), (34,10)]⟩, ⟨10,-4,5,[(2,5), (4,12), (5,4), (7,3), (8,11), (9,2), (10,19), (11,10), (12,1), (13,9), (14,0), (15,18), (16,8), (19,16), (20,7), (21,14), (23,13), (25,6), (34,17), (36,15), (38,21)]⟩, ⟨10,-4,6,[(2,6), (7,5), (8,12), (9,4), (12,3), (13,11), (14,2), (15,19), (16,10), (17,9), (18,0), (19,18), (20,8), (21,16), (22,7), (23,15), (35,1), (36,17), (38,23), (39,13)]⟩, ⟨10,-3,4,[(0,5), (2,11), (3,2), (4,19), (5,10), (7,9), (8,18), (9,8), (10,24), (11,17), (13,16), (14,7), (15,23), (16,15), (17,14), (19,21), (20,13), (25,12), (26,4), (29,3), (31,0), (34,22), (36,20)]⟩, ⟨10,-3,5,[(0,6), (2,12), (3,4), (7,11), (8,19), (9,10), (12,9), (13,18), (14,8), (15,24), (16,17), (17,16), (18,7), (19,23), (20,15), (21,21), (22,13), (23,20), (29,5), (31,2), (33,0), (36,22), (37,14), (38,26)]⟩, ⟨11,-3,4,[(0,1), (1,14), (2,9), (3,0), (4,16), (5,7), (6,13), (7,11), (8,18), (9,8), (10,23), (11,15), (12,12), (13,19), (14,10), (15,24), (16,17), (29,3), (30,21), (31,2), (32,20), (33,4), (34,22)]⟩]

private def n10 : Neighbors := [(0,83886088), (1,402653248), (2,552), (3,536870917), (4,2144), (5,33554452), (6,1073741842), (7,2147500544), (8,68096), (9,388), (10,21474838528), (11,1296), (12,8590213120), (13,1130496), (14,12416), (15,85899411456), (16,41216), (17,5505024), (18,34359873536), (19,68728913920), (20,663552), (21,549768396800), (22,137441181696), (23,274880528384)]

private def x10_0 : List (List Route) := [[(5,177), (5,260), (5,176), (5,148), (5,379), (5,519), (5,169), (5,184), (16,105), (16,189)], [(35,260), (35,175), (35,169), (35,171), (35,379), (35,172), (16,105), (16,58)], [(5,322), (5,260), (5,419), (5,543), (5,659), (5,269), (5,270), (35,169), (5,268)], [(5,538), (5,249), (5,260), (5,314), (5,654), (2,0)], [(47,793), (47,818), (47,871), (47,788), (47,785), (47,787), (47,786), (2,55)], [(17,814), (17,815), (28,179), (17,874), (17,854), (28,464), (17,852), (17,913)], [(35,348), (35,118), (35,117), (35,209), (29,790), (35,169), (35,126), (29,789), (47,789)], [(52,333), (52,194), (52,126), (52,108), (52,175), (2,56), (52,127), (52,128)], [(5,381), (5,777), (5,384), (5,379), (5,424), (5,380), (2,3), (2,1)], [(5,563), (5,372), (5,377), (5,419), (5,794), (5,375), (22,270)], [(4,84), (4,609), (4,80), (5,381), (5,423), (4,88)], [(9,492), (9,827), (9,493), (9,506), (9,491), (9,503), (9,494), (2,3), (2,4)], [(4,615), (4,96), (4,87), (4,486), (4,88), (4,91), (2,3), (2,5)], [(5,538), (5,816), (47,827), (5,419), (5,695), (5,421), (5,425), (5,454)], [(5,423), (5,536), (5,447), (5,424), (5,696), (5,817), (5,426), (47,839), (47,838)], [(52,260), (52,175), (52,169), (52,171), (52,172), (52,379), (2,58), (2,105)]]

private def x10_1 : List (List Route) := [[(5,457), (5,459), (5,488), (10,488), (5,460), (10,460), (5,463)], [(27,66), (27,481), (5,464), (27,74), (27,67), (27,70), (27,68)], [(5,457), (5,459), (5,473), (5,488), (10,473), (10,488), (5,460), (10,460)], [(27,469), (27,87), (27,42), (27,39), (27,43), (2,6)], [(34,66), (10,464), (34,481), (34,74), (34,67), (34,70), (34,68), (47,161)], [(43,74), (5,487), (5,825), (43,284), (43,73), (43,97), (43,76), (43,484)], [(27,66), (27,480), (5,489), (27,74), (5,776), (27,65), (27,69)], [(43,86), (43,85), (43,87), (43,480), (43,284), (43,283), (43,436), (2,112)], [(34,482), (5,487), (5,563), (5,825), (34,65), (34,67), (34,71), (34,73)], [(5,832), (43,74), (5,500), (43,480), (34,470), (43,65), (43,69)], [(22,249), (22,408), (22,288), (22,236), (22,651), (22,535), (5,502)], [(47,470), (47,483), (47,496), (47,480), (47,485), (47,522), (2,112)], [(34,470), (34,39), (34,67), (34,44), (34,54), (34,41), (2,9), (2,114)], [(22,194), (22,285), (22,189), (22,236), (22,248), (22,622), (22,391), (22,191), (34,67)], [(47,470), (47,469), (47,481), (47,472), (47,491), (47,478), (47,471), (2,114)], [(22,329), (22,148), (47,470), (22,236), (22,511), (22,140), (22,141)]]

private def x10_2 : List (List Route) := [[(35,166), (35,162), (35,164), (35,253), (35,376), (5,519), (35,170)], [(52,42), (52,40), (52,465), (52,154), (5,518)], [(52,42), (52,40), (52,41), (52,46), (52,159), (52,471), (52,68)], [(35,348), (35,194), (35,120), (35,118), (35,170), (9,516)], [(52,329), (52,181), (52,159), (52,153), (52,236), (52,155), (52,515)], [(52,329), (52,148), (9,470), (52,511), (52,236), (52,141), (52,140)], [(52,493), (52,167), (52,236), (4,85), (52,125)], [(5,538), (5,535), (5,533), (5,705), (5,534), (5,550), (2,24)], [(52,42), (52,37), (52,34), (52,468), (41,191), (52,155), (52,36)], [(52,333), (52,146), (41,189), (52,239), (52,144), (52,513), (52,147)], [(5,563), (5,769), (5,561), (5,553), (9,530), (5,533)], [(27,66), (27,79), (27,59), (4,642), (27,60), (27,281), (27,63), (4,290)], [(43,86), (2,111), (43,614), (43,87), (43,485), (43,97), (43,90)], [(27,59), (27,14), (27,103), (27,38), (27,17), (12,608)], [(5,563), (5,588), (5,843), (5,573), (47,504), (5,570), (5,571), (5,572), (47,494)], [(43,613), (4,84), (4,642), (4,286), (43,86), (4,311), (4,443), (4,296)]]

private def x10_3 : List (List Route) := [[(43,86), (2,111), (43,614), (43,87), (43,485), (43,97), (43,90), (2,9)], [(5,563), (5,795), (5,569), (5,538), (47,492), (47,504)], [(5,381), (4,613), (4,84), (4,87), (4,434), (4,285), (5,536)], [(22,249), (22,538), (22,260), (22,314), (22,654), (20,0)], [(47,827), (47,492), (47,506), (47,493), (47,494), (47,491), (47,503), (41,4), (41,3)], [(44,795), (44,373), (44,377), (44,564), (44,378), (44,420), (2,9)], [(36,590), (44,564), (44,795), (44,538), (44,563), (36,504)], [(22,260), (22,248), (22,319), (22,419), (52,169), (22,653), (22,252), (22,254)], [(22,372), (22,253), (22,510), (22,148), (22,181), (41,99)], [(5,815), (5,527), (5,525), (5,594), (27,461), (5,533), (5,703), (5,529)], [(5,538), (5,816), (5,578), (5,533), (5,705), (5,534), (5,550), (12,90)], [(2,103), (27,103), (2,12), (2,38), (2,59), (27,59)], [(5,588), (5,590), (5,538), (5,717), (5,816), (5,589), (5,605), (47,827), (47,833)], [(2,103), (43,613), (2,12), (2,15), (2,38), (2,59), (2,17)], [(5,588), (5,428), (5,718), (5,607), (5,427), (5,852), (5,591), (35,117), (35,114)], [(30,358), (30,384), (29,82), (30,426), (30,797), (30,385), (29,91)]]

private def x10_4 : List (List Route) := [[(52,169), (52,176), (52,260), (52,177), (52,184), (52,148), (52,519), (52,379), (41,189), (41,105)], [(2,14), (2,15), (2,40), (2,62), (2,16), (2,19), (2,47), (2,106)], [(27,482), (10,487), (10,563), (10,825), (27,67), (27,65), (27,73), (27,71)], [(52,470), (52,514), (52,527), (2,456), (52,521), (52,515)], [(11,40), (11,465), (11,42), (11,154), (50,518)], [(11,329), (11,511), (52,470), (11,236), (11,148), (11,140), (11,141)], [(43,483), (8,136), (8,461), (43,76), (43,69), (43,90), (43,70), (43,71), (8,25)], [(22,167), (22,330), (22,237), (22,149), (22,512), (22,143), (47,522)], [(22,330), (22,190), (22,99), (22,162), (22,102), (22,100), (22,101), (47,478)], [(30,569), (30,492), (30,527), (30,827), (22,99)], [(11,330), (11,167), (11,237), (11,143), (11,512), (11,149), (47,478)], [(2,20), (2,21), (2,22), (2,32), (2,140), (2,23), (2,49), (2,462), (25,140)], [(11,226), (11,330), (11,164), (11,509), (11,145)], [(35,166), (25,465), (25,468), (25,471), (25,466), (25,495), (25,515), (25,467)], [(25,42), (25,37), (25,468), (25,34), (11,191), (25,155), (25,36)], [(2,465), (52,509), (52,510), (52,511), (52,533), (52,515), (52,513)]]

private def x10_5 : List (List Route) := [[(9,486), (9,709), (9,485), (17,485), (9,546), (9,542)], [(25,469), (25,470), (25,481), (25,471), (25,478), (25,472), (25,491), (35,114)], [(17,496), (17,485), (17,470), (17,480), (17,483), (17,522), (27,112)], [(9,530), (9,578), (9,596), (9,714), (9,529), (12,616), (12,90), (9,846)], [(30,538), (30,816), (30,578), (30,705), (30,533), (30,534), (30,550), (12,616)], [(36,590), (36,714), (36,530), (36,596), (2,39), (36,529), (36,849), (2,25)], [(30,538), (30,578), (30,816), (30,705), (30,533), (30,534), (30,550), (2,25)], [(30,538), (30,569), (30,795), (36,530), (36,492)], [(22,249), (22,260), (22,314), (22,654), (22,420), (22,255), (22,256), (35,114)], [(22,249), (22,176), (22,373), (22,166), (2,39), (22,518)], [(30,578), (30,569), (30,493), (30,555), (30,554), (30,834), (30,553), (22,162)], [(44,569), (44,554), (44,493), (44,834), (44,578), (44,555), (44,553), (25,162)], [(22,166), (22,162), (22,253), (22,164), (22,376), (2,41), (22,170)], [(2,40), (2,465), (50,470), (2,42)], [(2,39), (2,38), (2,40), (2,66), (2,157), (2,43), (2,53), (2,469), (44,797)], [(2,39), (2,470), (2,41), (2,67), (2,44), (2,54), (35,114), (35,9)]]

private def x10_6 : List (List Route) := [[(2,39), (17,87), (2,87), (2,43), (2,469)], [(30,555), (30,363), (2,45), (30,333), (30,355), (30,334), (30,784)], [(2,40), (2,42), (2,41), (2,68), (2,159), (2,46), (2,471)], [(30,272), (5,636), (5,644), (5,706), (30,551)], [(30,272), (5,632), (30,545), (30,551), (5,655), (5,657), (5,678)], [(41,297), (41,226), (41,210), (41,203), (41,399), (41,630), (2,55), (41,254)], [(30,661), (5,632), (5,660), (5,661), (30,660), (5,752), (5,679), (30,679)], [(41,298), (41,209), (41,203), (2,72), (41,252), (41,235), (41,401), (41,631), (2,57)], [(30,272), (5,706), (5,912), (30,551), (5,634), (5,691), (5,690), (5,693), (5,701)], [(41,194), (41,285), (41,191), (41,189), (41,248), (41,391), (41,622), (2,67)], [(2,61), (2,78), (2,59), (2,66), (2,64), (3,258), (2,279)], [(2,66), (30,464), (2,74), (2,481), (2,67), (2,68), (2,70), (17,158)], [(5,941), (30,606), (30,272), (5,739), (5,740), (5,738), (5,742), (5,757)], [(5,941), (5,759), (30,300), (5,753), (30,272), (30,277), (5,752)], [(2,87), (2,96), (2,615), (2,486), (2,88), (2,91), (0,3), (0,5)], [(5,774), (4,723), (5,776), (4,609), (5,810), (5,866), (5,783)]]

private def x10_7 : List (List Route) := [[(5,776), (5,775), (5,777), (2,326), (2,98), (5,811), (5,867), (5,784)], [(44,850), (44,536), (44,589), (44,604), (5,777), (44,587), (44,716), (5,797)], [(29,818), (29,507), (29,432), (29,434), (29,435), (2,98), (29,433)], [(44,590), (44,589), (44,538), (44,816), (44,717), (44,605), (44,588), (9,827), (9,833)], [(2,103), (5,881), (5,912), (2,335), (5,810), (5,811), (5,809), (5,812), (5,821)], [(2,103), (29,87), (2,104), (2,106), (2,195), (2,279), (2,336), (2,109)], [(5,825), (5,769), (5,893), (5,822), (5,823), (36,703), (36,711)], [(11,187), (5,896), (11,193), (11,390), (11,621), (5,776), (11,290)], [(5,826), (5,825), (2,136), (2,111), (5,776), (2,326), (5,897)], [(36,814), (36,592), (36,527), (36,707), (2,112), (36,582)], [(11,187), (11,103), (11,98), (12,612), (12,609), (11,328), (11,101)], [(36,718), (36,715), (5,825), (36,719), (36,711), (36,761), (5,830)], [(11,187), (5,896), (11,625), (5,832), (11,234), (11,193), (11,296), (11,390)], [(5,826), (2,136), (5,825), (2,111), (2,199), (5,832), (2,339)], [(36,527), (36,485), (36,523), (36,707), (36,544), (2,112)], [(2,187), (2,138), (2,328), (4,642), (2,112), (2,101), (4,645)]]

private def x10_8 : List (List Route) := [[(36,718), (36,428), (36,588), (36,607), (36,427), (36,591), (36,852), (2,114), (2,117)], [(44,314), (44,260), (44,249), (44,256), (44,420), (44,654), (44,255), (2,114)], [(2,136), (2,101), (2,342), (2,166), (2,204), (2,120), (4,649), (2,115)], [(22,333), (22,239), (2,189), (22,146), (22,147), (22,513), (22,144)], [(5,769), (5,815), (9,887), (5,839), (5,875), (9,848)], [(13,358), (13,384), (12,82), (13,385), (13,797), (13,426), (12,91)], [(30,850), (30,536), (30,589), (30,604), (13,777), (30,716), (30,587), (13,797)], [(5,843), (5,815), (9,887), (5,769), (5,875), (5,837), (9,845)], [(36,584), (36,814), (36,598), (36,715), (2,111), (2,130), (36,591), (36,529)], [(30,627), (30,638), (30,733), (30,652), (30,704), (30,690), (30,688), (30,910), (30,699), (4,667)], [(30,536), (30,805), (2,111), (30,704), (30,539), (30,534), (30,532)], [(44,536), (44,805), (11,111), (44,532), (44,534), (44,539), (44,704)], [(22,262), (22,260), (22,261), (5,875), (22,655), (22,424), (5,852), (22,320)], [(29,432), (29,496), (22,176), (29,335), (29,337), (29,785)], [(44,807), (44,406), (44,446), (44,402), (44,420), (44,534), (44,688), (44,392), (44,399)], [(22,260), (22,175), (22,172), (22,379), (22,169), (22,171), (41,105), (41,58)]]

private def x10_9 : List (List Route) := [[(30,638), (30,249), (30,314), (30,539), (30,244), (30,243), (30,246)], [(29,434), (29,387), (29,680), (29,799), (29,389), (29,388), (29,577), (29,391), (12,70)], [(2,103), (2,335), (5,805), (2,129), (2,156), (2,219), (2,281), (2,133)], [(2,103), (5,850), (2,130), (2,131), (2,157), (2,220), (2,282), (2,360), (2,134)], [(30,632), (5,851), (30,640), (5,857), (30,633), (30,738), (30,672)], [(30,536), (30,410), (30,404), (30,447), (2,135), (30,690), (30,403), (30,809)], [(30,632), (3,464), (30,264), (30,300), (3,358), (30,257)], [(41,108), (41,337), (41,107), (41,106), (41,105), (41,280), (41,197), (41,110), (41,163), (2,158)], [(12,613), (12,387), (29,66), (12,189)], [(12,434), (12,337), (12,360), (12,366), (12,787), (12,361), (12,566)], [(36,527), (36,815), (36,594), (36,525), (2,136), (36,703), (36,529), (36,533)], [(30,589), (30,525), (30,528), (30,848), (30,600), (30,530), (2,136), (30,713)], [(36,527), (36,514), (2,138), (36,470), (36,521), (36,515)], [(44,540), (44,541), (44,535), (44,539), (44,708), (36,491)], [(11,136), (11,101), (11,342), (11,166), (11,204), (11,120), (12,649), (11,115)], [(30,528), (30,492), (30,514), (30,554), (30,840), (22,102)]]

private def x10_10 : List (List Route) := [[(2,136), (2,330), (2,226), (2,509), (2,164), (2,145)], [(2,329), (2,148), (2,236), (2,511), (50,470), (2,140), (2,141)], [(2,330), (2,167), (2,143), (2,237), (2,149), (2,512), (36,478)], [(36,680), (36,387), (36,434), (36,389), (36,799), (36,391), (36,388), (12,70), (36,529)], [(30,564), (30,561), (30,770), (30,554), (30,534), (30,562), (9,846)], [(30,406), (30,807), (30,446), (30,688), (30,534), (30,420), (30,402), (30,392), (30,399)], [(30,564), (30,373), (30,377), (30,795), (30,420), (30,378), (11,9)], [(36,646), (36,529), (36,87), (36,267), (36,236), (36,232), (2,158)], [(30,249), (30,226), (30,636), (30,534), (30,314)], [(2,329), (2,470), (2,138), (2,87), (2,183), (11,6)], [(2,329), (2,153), (2,159), (2,236), (2,181), (2,155), (2,515)], [(2,142), (2,330), (2,167), (2,143), (2,237), (2,149), (2,512)], [(12,87), (12,66), (30,825), (12,481), (12,70), (12,68), (12,67)], [(30,564), (30,406), (30,334), (30,349), (30,775), (2,160), (30,352), (30,351)], [(2,157), (2,87), (2,337), (2,470), (2,161), (2,186)], [(13,774), (12,723), (13,776), (12,609), (13,866), (13,783), (13,810)]]

private def x10_11 : List (List Route) := [[(29,360), (29,497), (29,433), (29,786), (29,365), (29,359), (2,619)], [(2,187), (29,86), (2,188), (2,190), (2,195), (2,289), (2,388), (2,620)], [(41,62), (41,59), (41,61), (41,64), (41,66), (42,258), (41,78), (41,279)], [(41,79), (41,59), (41,66), (12,642), (41,60), (41,281), (41,63), (12,290)], [(2,187), (13,896), (2,193), (2,390), (2,621), (13,776), (2,290)], [(2,285), (2,194), (2,189), (2,191), (2,391), (2,622), (2,248), (41,67)], [(2,286), (2,194), (2,249), (2,192), (2,193), (2,392), (2,623), (29,69)], [(12,103), (29,157), (12,109), (12,195), (12,279), (12,336), (12,106), (12,104)], [(12,187), (29,66), (12,195), (12,289), (12,620), (12,388), (12,190), (12,188)], [(5,926), (5,886), (5,887), (5,888), (36,684), (5,893), (5,952), (5,891), (36,681)], [(5,929), (5,905), (5,895), (36,579), (5,897), (5,955), (36,527), (5,894)], [(5,956), (30,702), (30,528), (30,599), (30,526), (30,580), (5,897)], [(5,926), (5,899), (2,394), (5,954), (5,887), (2,227)], [(12,84), (12,609), (12,80), (13,423), (13,381), (12,88)], [(36,584), (36,814), (36,598), (2,293), (36,715), (2,199), (2,626), (36,527), (36,427)], [(44,638), (44,632), (44,627), (44,733), (5,960), (5,901), (44,669), (44,629)]]

private def x10_12 : List (List Route) := [[(2,625), (44,632), (44,656), (44,652), (2,199), (44,747), (44,677)], [(5,926), (36,646), (5,902), (5,905), (5,903), (5,963), (5,904), (36,658)], [(30,627), (5,960), (30,648), (30,632), (30,702), (5,901), (30,669)], [(36,646), (13,358), (36,85), (36,273), (13,474)], [(2,187), (36,470), (2,202), (2,190), (2,289), (2,388), (2,620)], [(2,293), (2,613), (2,227), (41,59), (41,66), (2,191), (2,389)], [(12,84), (12,642), (12,286), (41,59), (41,66), (12,443), (12,311), (12,296)], [(12,723), (12,625), (13,896), (13,832), (12,686), (12,649), (12,623)], [(2,297), (2,226), (2,203), (2,399), (2,630), (44,655), (2,250), (2,207)], [(44,735), (2,627), (44,635), (44,654), (44,623)], [(2,298), (2,203), (2,209), (41,72), (2,235), (2,401), (2,631), (2,252), (41,57)], [(2,297), (2,226), (2,203), (2,399), (2,630), (2,194), (2,253)], [(2,297), (2,226), (2,203), (2,399), (2,630), (2,210), (41,55), (2,254)], [(44,735), (44,674), (2,630), (44,705), (44,687), (44,651)], [(30,638), (2,226), (2,629), (2,193), (2,402), (2,206), (2,256)], [(2,194), (2,285), (2,189), (2,191), (2,236), (2,391), (2,622), (2,248), (41,67)]]

private def x10_13 : List (List Route) := [[(5,924), (5,875), (5,950), (5,874), (38,954), (5,873), (38,964)], [(2,293), (2,625), (2,396), (2,220), (2,215), (2,241), (44,696)], [(30,627), (30,632), (30,638), (30,733), (13,960), (13,901), (30,669), (30,629)], [(44,638), (44,652), (44,733), (44,704), (44,688), (44,910), (44,699), (44,690), (12,667)], [(2,293), (2,387), (5,875), (5,906), (2,189), (2,222), (2,619)], [(12,64), (5,899), (12,17), (12,43), (12,19), (12,18), (5,874), (12,109)], [(12,64), (12,78), (12,59), (12,66), (12,61), (13,258), (12,279)], [(12,103), (12,157), (12,109), (12,195), (12,279), (12,336), (12,106), (12,104)], [(12,187), (12,199), (12,195), (12,289), (12,620), (12,388), (12,232), (12,190)], [(2,646), (36,396), (36,442), (2,307), (36,684), (36,527), (36,803), (36,401)], [(2,308), (2,523), (36,769), (2,226), (2,228), (2,647), (2,225)], [(2,226), (2,308), (2,525), (36,769), (2,229), (2,647)], [(2,627), (44,638), (44,656), (44,623), (44,643), (44,640), (44,741)], [(2,646), (36,646), (2,309), (36,309), (2,527), (2,229), (2,235), (2,271)], [(2,226), (2,308), (2,525), (2,229), (2,647), (2,232), (2,253)], [(2,646), (2,428), (2,226), (2,308), (44,657)]]

private def x10_14 : List (List Route) := [[(44,656), (44,644), (44,708), (44,651), (44,742), (42,201)], [(2,226), (2,528), (2,234), (2,310), (2,648), (2,231), (2,256), (30,648)], [(2,646), (2,529), (2,87), (2,232), (2,236), (2,267), (36,158)], [(2,249), (2,530), (36,470), (2,233), (2,234), (2,311), (2,649)], [(2,226), (2,314), (2,636), (2,534), (2,249)], [(2,646), (51,358), (2,85), (2,273), (51,474)], [(2,646), (2,523), (2,86), (42,125), (2,274)], [(7,496), (7,432), (7,359), (7,785), (7,364), (2,87), (7,337)], [(12,530), (12,249), (46,470), (12,311), (12,649), (12,233), (12,234)], [(2,646), (2,87), (2,527), (2,232), (2,236), (2,276)], [(2,308), (2,249), (2,528), (2,245), (2,648)], [(42,176), (42,373), (42,166), (42,249), (18,468), (42,518)], [(12,43), (12,66), (12,38), (12,157), (12,40), (12,39), (12,469), (12,53)], [(44,899), (29,17), (29,18), (29,43), (29,19), (44,874), (29,109)], [(2,87), (29,103), (29,336), (29,279), (29,195), (29,109), (29,104), (29,106)], [(29,335), (29,103), (32,805), (29,281), (29,219), (29,133), (29,129), (29,156)]]

private def x10_15 : List (List Route) := [[(29,79), (29,59), (29,66), (2,642), (29,281), (29,63), (29,60), (2,290)], [(32,597), (0,7), (0,8), (32,603), (32,856), (32,721), (32,549), (32,550)], [(5,926), (5,924), (5,932), (5,967), (5,925), (37,831), (37,829), (37,828)], [(41,81), (41,79), (41,286), (41,80), (41,93), (41,609), (2,307), (41,83), (2,662)], [(42,774), (2,439), (2,291), (2,308), (2,663), (2,292)], [(41,81), (41,285), (41,82), (41,92), (41,608), (38,906), (38,872), (41,89)], [(41,79), (41,84), (41,80), (41,609), (42,381), (42,423), (41,88)], [(32,941), (2,293), (2,297), (2,308), (2,440), (2,663), (2,292)], [(30,627), (30,638), (30,733), (30,628), (5,931), (30,632), (5,969), (30,629), (30,665)], [(44,735), (44,755), (44,917), (44,939), (44,747), (44,738), (44,736), (2,664), (44,741)], [(41,81), (41,79), (41,77), (41,285), (41,82), (41,92), (41,608), (12,160), (12,135)], [(30,627), (30,300), (30,242), (30,205), (30,231), (2,667), (30,526)], [(2,293), (2,613), (2,285), (2,87), (2,434), (41,87), (41,608)], [(41,613), (2,84), (2,286), (2,642), (41,86), (2,296), (2,311), (2,443)], [(44,735), (44,724), (32,755), (44,748), (44,918), (44,740), (44,737), (44,940)], [(2,297), (2,298), (2,285), (2,302), (2,313), (2,445), (2,670), (2,319), (32,821)]]

private def x10_16 : List (List Route) := [[(2,297), (2,314), (2,299), (2,286), (2,446), (2,302), (2,671), (32,701)], [(41,617), (41,288), (41,287), (41,286), (41,285), (41,437), (12,43), (12,17)], [(42,774), (12,79), (12,64), (12,59), (12,66), (12,61)], [(44,941), (12,293), (12,297), (12,663), (12,440), (12,308), (12,292)], [(12,103), (12,134), (12,220), (12,282), (12,360), (12,157), (12,131), (12,130), (15,850)], [(12,625), (12,293), (12,396), (12,220), (12,241), (12,215), (32,696)], [(2,307), (2,85), (2,309), (2,452), (2,547), (37,831), (37,574), (37,499), (2,676), (2,321)], [(42,354), (42,381), (42,355), (42,407), (42,776), (2,307), (42,350)], [(42,381), (42,384), (42,777), (42,380), (42,379), (42,424), (40,1), (40,3)], [(32,753), (32,724), (32,920), (32,942), (32,741), (44,741)], [(42,564), (42,349), (42,334), (42,406), (42,775), (2,309), (42,352), (42,351)], [(42,342), (42,332), (42,352), (42,343), (42,378), (42,562), (42,402), (42,772), (2,310)], [(12,43), (12,66), (12,38), (12,157), (12,40), (12,39), (12,469), (12,53), (32,797)], [(9,889), (9,907), (9,892), (9,887), (9,890), (9,927), (29,800), (9,953), (29,803)], [(11,187), (12,617), (12,724), (11,103), (12,612), (12,608), (12,609), (12,610), (11,98)], [(22,179), (29,432), (29,496), (29,785), (29,364), (29,361), (29,359)]]

private def x10_17 : List (List Route) := [[(2,327), (2,328), (29,85), (2,330), (2,336), (2,388), (2,763), (2,552)], [(32,899), (41,19), (41,17), (41,18), (41,43), (32,874), (41,109)], [(11,8), (44,597), (11,7), (44,603), (44,549), (44,550), (44,856), (44,721)], [(44,599), (44,604), (8,487), (44,600), (44,855), (44,720), (44,593), (44,602), (8,830)], [(2,331), (2,329), (2,337), (2,764), (2,333), (2,372), (2,553), (22,473), (2,391)], [(2,331), (2,332), (2,765), (2,334), (2,373), (2,554), (2,338), (2,392), (22,460)], [(12,337), (12,110), (12,197), (12,280), (12,105), (12,106), (12,107), (12,108), (12,163), (29,158)], [(12,285), (12,194), (12,622), (12,391), (12,189), (12,191), (12,248), (29,67)], [(12,331), (12,337), (12,329), (12,333), (12,764), (12,553), (12,372), (26,473), (12,391)], [(36,579), (36,815), (36,523), (36,592), (2,326), (2,766), (36,711)], [(30,586), (30,712), (30,525), (2,767), (30,580), (30,593), (2,326)], [(36,523), (11,98), (36,514), (36,565), (36,838), (11,2)], [(36,584), (36,428), (36,815), (36,592), (36,523), (2,766), (36,711), (2,339)], [(30,581), (30,712), (30,525), (2,767), (30,531), (30,580), (30,593), (2,339)], [(36,646), (22,303), (22,212), (22,636), (22,407), (22,211), (22,206), (22,213)], [(11,187), (11,231), (30,627), (11,201), (11,294), (11,629), (11,206), (11,398)]]

private def x10_18 : List (List Route) := [[(4,723), (2,342), (2,767), (2,339), (2,395), (2,557), (2,340)], [(44,314), (44,300), (44,549), (2,767), (44,444), (44,669), (44,316)], [(2,342), (2,331), (2,341), (2,399), (2,768), (2,344), (2,374), (2,559), (44,320)], [(22,118), (22,122), (22,350), (22,211), (22,172), (22,119), (22,128), (2,401)], [(2,331), (2,770), (2,348), (2,342), (2,399), (2,376)], [(2,331), (2,771), (2,349), (2,377), (2,561), (9,871), (2,341), (2,399)], [(2,331), (2,342), (2,771), (2,349), (2,377), (2,561), (2,399), (4,746)], [(2,342), (2,332), (2,402), (2,772), (2,343), (2,352), (2,378), (2,562), (11,231)], [(22,632), (38,957), (22,300), (22,261), (38,954), (22,265), (22,259)], [(36,414), (36,439), (36,800), (36,683), (36,389), (2,359), (2,778), (36,524)], [(2,326), (2,514), (2,335), (2,394), (4,728), (2,779)], [(2,396), (2,514), (2,328), (2,331), (2,360), (4,743), (2,780)], [(11,627), (30,627), (30,652), (30,633), (30,630), (30,736), (11,200)], [(30,627), (30,409), (30,805), (30,418), (30,403), (30,444), (30,399), (1,611)], [(12,437), (12,700), (12,446), (12,445), (4,758), (12,449), (12,820), (12,550), (12,454)], [(12,735), (12,700), (12,689), (12,687), (12,691), (12,911), (12,705), (12,695), (11,230)]]

private def x10_19 : List (List Route) := [[(2,432), (51,179), (2,496), (2,359), (2,361), (2,785), (2,364)], [(2,360), (2,497), (2,433), (2,359), (2,786), (2,365), (29,619)], [(12,297), (12,285), (12,298), (12,302), (12,670), (12,445), (12,313), (12,319), (44,821)], [(12,670), (12,687), (12,630), (12,622), (12,635), (12,737), (30,633), (12,631), (12,653)], [(12,194), (12,285), (12,622), (12,189), (12,391), (12,236), (12,191), (12,248), (29,67)], [(12,406), (12,445), (12,687), (12,391), (12,399), (12,806), (12,533), (12,419), (12,401)], [(2,368), (2,767), (36,815), (2,377), (2,514), (2,415)], [(36,646), (36,428), (36,308), (36,226), (24,657)], [(36,227), (36,514), (36,181), (36,157), (24,426)], [(12,288), (12,408), (12,249), (36,469), (12,651), (12,535)], [(22,457), (2,330), (2,408), (2,764), (2,493)], [(36,293), (36,227), (36,613), (21,66), (21,59), (36,389), (36,191)], [(2,368), (2,414), (2,497), (2,792), (9,874), (2,386)], [(30,561), (30,331), (30,377), (30,342), (30,349), (30,771), (30,399), (32,746)], [(12,735), (12,674), (30,630), (12,651), (12,687), (12,705)], [(12,408), (12,249), (12,288), (12,651), (12,236), (12,535), (8,502)]]

private def x10_20 : List (List Route) := [[(2,329), (2,514), (2,337), (2,387), (2,764), (2,372)], [(12,446), (12,408), (12,687), (12,806), (12,533), (12,419)], [(12,40), (12,42), (12,46), (12,68), (12,159), (12,41), (12,471)], [(12,406), (12,313), (12,226), (12,236), (12,533), (12,253), (12,650), (12,235)], [(12,329), (12,153), (12,159), (12,236), (12,181), (12,155), (12,515)], [(2,434), (2,387), (2,680), (2,388), (2,389), (2,391), (2,799), (2,577), (41,70)], [(12,286), (12,194), (12,249), (12,623), (12,392), (12,192), (12,193), (29,65)], [(12,331), (12,332), (12,334), (12,765), (12,554), (12,373), (12,338), (12,392), (26,460)], [(29,39), (12,330), (12,106), (12,190), (12,99), (12,101), (12,102), (12,162)], [(2,396), (2,414), (2,800), (2,579), (36,800), (2,438), (36,438), (2,681), (36,681)], [(2,439), (2,682), (2,523), (2,394), (2,801), (2,395), (42,124)], [(2,439), (2,414), (2,800), (2,389), (2,683), (36,778), (36,359), (2,524)], [(2,396), (2,525), (2,440), (2,682), (2,802), (2,395), (2,399), (44,678)], [(12,755), (12,643), (12,671), (12,677), (44,669), (12,668), (12,672), (44,672)], [(2,396), (36,646), (2,442), (36,307), (2,684), (2,527), (2,401), (2,803)], [(30,627), (12,638), (12,656), (12,643), (12,623), (12,640), (12,741)]]

private def x10_21 : List (List Route) := [[(2,627), (2,409), (2,805), (2,444), (2,403), (2,418), (2,399), (29,611)], [(2,406), (2,391), (2,399), (2,445), (2,687), (2,806), (2,419), (2,533), (2,401)], [(2,446), (2,406), (2,807), (2,402), (2,688), (2,420), (2,534), (2,399), (2,392)], [(38,926), (38,899), (38,894), (38,954), (2,394), (2,387)], [(2,394), (2,682), (2,523), (2,433), (2,800), (29,618)], [(12,297), (12,446), (12,286), (12,314), (12,299), (12,302), (12,671), (44,701)], [(30,627), (12,735), (12,635), (12,623), (12,654)], [(12,446), (12,406), (12,807), (12,688), (12,402), (12,534), (12,420), (12,392), (12,399)], [(12,19), (12,62), (12,14), (12,40), (12,15), (12,16), (12,47), (12,106)], [(12,297), (12,226), (12,630), (12,399), (12,203), (12,194), (12,253)], [(2,414), (2,815), (2,453), (2,428), (36,766), (2,415), (2,694)], [(12,300), (12,314), (12,444), (30,767), (12,316), (12,669), (12,549)], [(2,387), (2,428), (2,406), (2,453), (2,680), (2,806)], [(12,638), (12,314), (12,249), (12,243), (12,244), (12,539), (12,246)], [(32,594), (32,714), (32,845), (32,578), (36,39), (32,583)], [(2,814), (2,680), (2,414), (2,452), (2,417), (2,430)]]

private def x10_22 : List (List Route) := [[(32,569), (32,827), (32,527), (32,492), (21,99)], [(12,226), (12,314), (12,636), (12,534), (12,249)], [(12,330), (12,167), (12,237), (12,143), (12,149), (12,512), (46,478)], [(12,142), (12,330), (12,167), (12,237), (12,143), (12,149), (12,512)], [(12,40), (12,153), (12,30), (12,51), (12,35), (12,27), (12,466)], [(2,432), (2,507), (2,434), (2,818), (2,435), (2,433), (29,98)], [(12,297), (12,226), (12,630), (12,399), (12,203), (12,210), (29,55), (12,254)], [(32,816), (32,538), (19,827), (32,695), (32,454), (32,425), (32,419), (32,421)], [(12,40), (12,153), (12,52), (19,582), (12,36), (12,28), (12,467)], [(32,816), (32,538), (32,578), (32,705), (32,550), (32,533), (32,534), (14,616)], [(38,899), (38,954), (38,892), (38,908), (38,928), (38,895), (41,82), (41,612), (38,891), (41,83)], [(42,358), (42,355), (42,357), (42,411), (42,362), (42,783), (2,438), (42,356)], [(42,358), (42,384), (38,892), (42,383), (42,426), (42,797), (38,849)], [(32,735), (32,724), (32,918), (32,748), (32,737), (32,940), (32,740), (12,668)], [(32,816), (32,807), (32,808), (2,442), (32,911), (32,880), (32,820), (32,806), (32,811)], [(32,735), (32,700), (32,911), (32,705), (32,695), (32,687), (32,691), (32,689), (12,639)]]

private def x10_23 : List (List Route) := [[(32,816), (32,578), (32,538), (32,705), (32,550), (32,533), (32,534), (0,25)], [(2,446), (2,437), (2,700), (2,445), (14,758), (2,820), (2,449), (2,454), (2,550)], [(12,19), (32,777), (12,62), (12,14), (12,131), (12,40), (12,15), (12,16)], [(32,795), (32,538), (32,569), (38,530), (38,492)], [(32,816), (32,538), (32,695), (32,454), (32,419), (32,425), (32,420), (32,421), (29,4)], [(32,735), (32,674), (12,630), (32,705), (32,687), (32,651)], [(42,363), (42,355), (2,452), (42,334), (42,555), (42,333), (42,784)], [(32,834), (32,578), (32,569), (32,493), (32,554), (32,553), (32,555), (21,162)], [(42,334), (42,331), (42,332), (42,373), (42,554), (42,765), (42,392), (42,338)], [(42,555), (42,569), (42,554), (42,493), (42,578), (42,553), (42,834), (26,162)], [(5,937), (5,934), (5,943), (5,935), (5,965), (5,936), (5,944), (31,934), (31,937), (31,935)], [(2,722), (15,644), (15,674), (15,757), (15,701), (5,937), (5,938), (15,672), (15,673)], [(15,941), (42,606), (42,272), (15,739), (15,757), (15,738), (15,742), (15,740)], [(3,774), (2,723), (3,776), (2,609), (3,783), (3,810), (3,866)], [(38,945), (5,945), (5,947), (5,946), (5,965), (38,947), (38,946), (5,948)], [(38,924), (38,874), (38,875), (38,873), (2,619), (38,945), (2,618)]]

private def x10_24 : List (List Route) := [[(42,300), (42,272), (13,125), (42,632), (42,265)], [(32,889), (32,850), (32,702), (3,825), (32,855), (3,824)], [(12,187), (3,896), (12,390), (12,193), (12,621), (3,776), (12,290)], [(32,604), (32,599), (18,487), (32,600), (32,855), (32,720), (32,593), (32,602), (18,830)], [(15,447), (15,536), (15,423), (15,696), (15,817), (15,426), (15,424), (38,839), (38,838)], [(38,950), (5,950), (5,963), (38,963), (5,951), (38,951)], [(3,900), (2,646), (5,954), (5,952), (5,968), (5,953), (2,729), (2,681)], [(2,625), (32,923), (2,663), (2,682), (2,730), (2,624), (32,966), (2,647)], [(38,950), (38,875), (5,954), (38,874), (38,873), (5,964)], [(42,300), (5,957), (42,632), (42,261), (5,954), (42,265), (42,259)], [(2,625), (2,732), (42,632), (2,626), (2,663), (2,682), (42,205), (2,630), (2,647)], [(33,960), (5,960), (5,969), (33,969), (5,961), (33,961)], [(12,755), (5,960), (15,969), (5,962), (12,675), (12,665)], [(3,900), (2,684), (2,666), (3,831), (2,734), (5,963), (2,631)], [(2,625), (2,735), (3,901), (5,960), (2,629)], [(42,300), (13,464), (42,264), (42,632), (13,358), (42,257)]]

private def x10_25 : List (List Route) := [[(12,625), (3,896), (12,187), (3,832), (12,296), (12,390), (12,234), (12,193)], [(42,627), (2,627), (2,652), (2,630), (2,736), (2,633), (42,200)], [(2,627), (2,632), (2,638), (2,733), (45,960), (45,901), (2,669), (2,629)], [(2,630), (2,622), (2,687), (2,670), (2,737), (2,635), (42,633), (2,631), (2,653)], [(2,735), (2,630), (2,623), (2,636), (2,671), (2,654), (32,697)], [(42,300), (42,627), (42,205), (42,242), (42,231), (12,667), (42,526)], [(12,625), (12,735), (5,960), (3,901), (12,629)], [(42,300), (42,536), (42,244), (42,632), (42,257), (2,619)], [(12,103), (12,17), (12,59), (12,12), (12,38), (12,15), (40,59)], [(2,646), (38,926), (38,902), (38,903), (38,905), (38,963), (38,904), (2,658)], [(2,646), (42,303), (42,212), (42,407), (42,636), (42,206), (42,211), (42,213)], [(42,261), (42,262), (42,260), (38,875), (42,424), (42,655), (38,852), (42,320)], [(42,187), (42,206), (2,627), (42,201), (42,231), (42,294), (42,629), (42,398)], [(33,960), (2,627), (2,648), (2,632), (2,702), (33,901), (2,669)], [(2,646), (42,194), (42,406), (42,302), (42,206), (42,210), (42,635)], [(42,299), (42,226), (42,206), (42,256), (42,402), (42,193), (42,629), (2,648)]]

private def x10_26 : List (List Route) := [[(2,646), (42,538), (42,240), (42,260), (42,636), (42,315)], [(42,272), (15,632), (42,545), (42,551), (15,678), (15,657), (15,655)], [(38,950), (3,850), (38,924), (38,885), (3,844), (38,904), (38,891), (3,842)], [(42,537), (42,405), (42,407), (42,634), (42,411), (42,448), (42,810), (2,662)], [(38,814), (42,423), (42,447), (38,872), (42,424), (42,426), (42,817)], [(32,755), (32,735), (32,917), (32,939), (32,747), (32,736), (32,738), (2,664), (32,741)], [(2,755), (15,962), (5,969), (15,960), (2,675), (2,665)], [(42,404), (42,536), (42,410), (42,447), (2,666), (42,403), (42,809), (42,690)], [(32,652), (32,733), (32,638), (32,910), (32,704), (32,699), (32,688), (32,690), (2,667)], [(42,627), (42,409), (42,805), (2,674), (42,403), (42,418), (42,444), (42,399)], [(12,103), (31,613), (12,17), (12,59), (12,12), (12,38), (12,15)], [(42,407), (42,538), (42,408), (42,406), (42,449), (42,811), (42,691), (2,676)], [(32,887), (38,769), (38,815), (38,839), (38,875), (32,848)], [(32,589), (32,525), (32,848), (32,600), (32,530), (32,528), (0,136), (32,713)], [(38,514), (38,527), (38,553), (12,101), (38,839), (38,566)], [(38,926), (38,888), (38,887), (38,886), (2,684), (38,952), (38,893), (38,891), (2,681)]]

private def x10_27 : List (List Route) := [[(42,303), (42,265), (42,217), (42,218), (42,213), (42,411), (42,223), (42,641), (2,681)], [(38,875), (38,769), (38,815), (38,770), (2,680), (38,837), (2,683)], [(42,305), (42,638), (42,187), (42,217), (42,214), (12,669)], [(12,638), (12,632), (12,627), (12,733), (33,960), (33,901), (12,669), (12,629)], [(2,684), (2,682), (2,698), (2,727), (2,687), (2,909), (2,703), (42,640)], [(12,638), (12,299), (12,221), (12,193), (12,217), (12,263), (32,685)], [(42,540), (42,262), (42,317), (42,223), (38,875), (42,641)], [(12,299), (12,226), (12,629), (12,193), (12,402), (12,206), (12,256), (32,648)], [(42,540), (42,541), (42,535), (42,539), (42,708), (38,491)], [(42,363), (42,249), (42,288), (42,535), (42,236), (42,651)], [(32,770), (32,564), (32,561), (32,554), (32,534), (32,562), (7,846)], [(32,770), (32,807), (32,795), (32,765), (32,771), (32,775), (32,864), (32,772), (38,891)], [(32,807), (32,406), (32,446), (32,688), (32,534), (32,420), (32,402), (32,392), (32,399)], [(32,795), (32,373), (32,377), (32,564), (32,420), (32,378), (12,9)], [(7,924), (32,900), (7,950), (32,930), (32,958), (7,883), (7,886), (7,902)], [(14,724), (14,617), (12,103), (12,187), (14,608), (14,612), (14,609), (14,610), (12,98)]]

private def x10_28 : List (List Route) := [[(42,300), (42,551), (42,325), (7,945), (42,324), (42,323), (7,858), (42,679), (7,861)], [(2,727), (2,728), (2,914), (38,815), (2,933), (2,725), (2,726), (38,835)], [(38,903), (38,885), (38,925), (38,883), (38,951), (2,734), (38,884), (2,729), (2,934)], [(42,300), (42,303), (42,448), (42,306), (42,301), (2,729), (2,935), (42,673)], [(2,731), (2,727), (2,914), (38,815), (2,730), (2,743), (2,936), (38,841), (2,744)], [(12,305), (12,300), (12,441), (12,294), (12,295), (42,295), (12,665), (42,665)], [(12,638), (12,627), (12,733), (12,628), (45,931), (12,632), (45,969), (12,629), (12,665)], [(2,732), (2,916), (2,734), (2,756), (2,737), (2,937), (42,672)], [(12,305), (12,638), (12,187), (12,214), (12,217), (42,669)], [(2,727), (2,743), (42,644), (2,729), (2,934), (2,746)], [(2,744), (2,745), (2,758), (2,916), (2,751), (2,761), (2,943), (31,611)], [(42,447), (42,597), (42,451), (2,754), (42,448), (42,449), (42,450), (42,821), (42,701), (2,944)], [(14,724), (2,755), (14,735), (14,748), (14,918), (14,940), (14,737), (14,740)], [(0,368), (0,767), (0,514), (0,377), (2,727), (0,367), (0,415)], [(2,731), (2,745), (2,882), (32,767), (2,761), (2,935)], [(21,457), (0,330), (0,493), (0,408), (0,764)]]

private def x10_29 : List (List Route) := [[(22,179), (32,815), (32,814), (32,874), (32,854), (22,464), (32,913), (32,852)], [(32,718), (32,715), (8,825), (32,719), (32,761), (32,711), (8,830)], [(32,598), (22,459), (32,854), (32,719), (32,607), (32,592), (32,594), (32,601), (22,48)], [(22,405), (22,212), (22,634), (51,660), (22,218), (22,259), (22,301), (51,278), (51,323)], [(22,125), (22,358), (2,800), (22,218), (22,132), (2,858), (22,123), (22,124), (24,679)], [(2,766), (2,767), (2,801), (32,921), (32,965), (2,859)], [(51,272), (51,300), (22,125), (51,632), (51,265)], [(32,924), (32,874), (32,875), (32,873), (7,619), (32,945), (7,618)], [(2,767), (2,802), (2,766), (2,836), (2,860), (32,965), (2,768), (32,915)], [(11,628), (33,958), (33,962), (33,959), (11,214), (11,201), (11,200), (11,295)], [(12,644), (1,722), (12,674), (12,701), (12,757), (4,938), (4,937), (12,672), (12,673)], [(22,354), (2,766), (22,212), (2,769), (8,890), (2,781), (2,803), (2,861)], [(2,766), (2,770), (2,802), (2,767), (8,887), (2,860)], [(32,882), (32,874), (32,878), (32,877), (2,766), (32,879), (32,949)], [(32,882), (32,744), (32,745), (2,767), (32,761), (32,935)], [(12,644), (8,886), (12,637), (12,693), (12,641), (12,640), (12,742), (11,201)]]

private def x10_30 : List (List Route) := [[(45,272), (12,634), (12,912), (12,706), (45,551), (12,701), (12,693), (12,691), (12,690)], [(2,771), (2,769), (2,764), (2,775), (8,892), (2,806), (2,863), (2,794)], [(2,771), (2,765), (2,795), (2,807), (2,775), (2,772), (2,864), (8,891)], [(51,537), (51,300), (51,632), (51,261), (51,259), (51,265), (2,778), (2,781)], [(32,916), (32,872), (32,946), (32,874), (32,875), (2,778)], [(32,916), (32,744), (32,758), (32,751), (32,745), (32,761), (32,943), (1,611)], [(12,674), (12,636), (8,902), (12,691), (12,740), (11,200), (12,637), (12,635)], [(12,408), (12,406), (12,538), (12,407), (12,449), (12,691), (12,811), (8,904)], [(2,818), (2,793), (2,871), (2,785), (2,786), (2,787), (2,788), (48,55)], [(12,302), (12,406), (12,194), (12,260), (12,635), (12,210), (12,211), (12,209), (32,658)], [(12,194), (12,333), (6,136), (6,341), (6,117), (6,203), (6,99), (6,164)], [(12,194), (12,333), (12,108), (12,126), (12,175), (6,203), (12,127), (12,128)], [(12,406), (12,333), (12,563), (12,348), (12,349), (12,775), (12,350), (32,321)], [(51,545), (51,272), (51,551), (24,678), (24,657), (24,655), (24,632)], [(32,874), (32,871), (32,882), (32,870), (32,869), (32,868), (32,948), (22,123)], [(2,814), (2,792), (2,793), (2,798), (24,537), (2,874)]]

private def x10_31 : List (List Route) := [[(32,875), (32,815), (32,769), (32,770), (7,680), (32,837), (7,683)], [(32,815), (6,136), (32,594), (32,525), (32,527), (32,703), (32,533), (32,529)], [(38,889), (38,907), (38,887), (38,892), (38,927), (38,890), (2,800), (38,953), (2,803)], [(32,916), (2,800), (32,870), (32,860), (32,863), (32,947), (32,861)], [(32,732), (32,916), (32,756), (32,734), (32,737), (32,937), (12,672)], [(33,900), (33,962), (12,640), (12,633), (12,738), (12,672)], [(2,802), (2,815), (2,799), (2,806), (2,819), (2,879), (2,909), (2,803), (32,803)], [(32,698), (32,727), (32,682), (32,684), (32,909), (32,703), (32,687), (12,640)], [(38,887), (32,764), (32,769), (32,767), (32,863), (32,806), (32,794)], [(32,646), (12,302), (12,194), (12,406), (12,635), (12,210), (12,206)], [(12,406), (12,334), (12,564), (12,349), (12,775), (32,309), (12,351), (12,352)], [(6,136), (6,342), (6,509), (6,226), (6,165), (6,146), (6,153), (2,813), (6,141)], [(12,194), (12,348), (12,120), (12,118), (12,170), (6,235)], [(32,514), (32,527), (32,553), (21,101), (32,839), (32,566)], [(32,514), (32,764), (32,387), (32,372), (32,337)], [(32,563), (32,372), (32,377), (32,794), (32,419), (32,375), (6,171)]]

private def x10_32 : List (List Route) := [[(32,322), (32,260), (32,659), (32,543), (32,419), (32,269), (32,270), (6,169), (32,268)], [(32,372), (32,181), (32,184), (6,148), (32,180), (32,520), (32,275), (32,185)], [(32,561), (32,769), (32,563), (32,553), (7,714), (32,533)], [(32,771), (32,769), (32,764), (32,775), (38,892), (32,863), (32,806), (32,794)], [(32,406), (32,445), (32,806), (32,687), (32,533), (32,419), (32,391), (32,399), (32,401)], [(32,377), (32,563), (32,372), (6,176), (32,794), (32,419), (32,375)], [(32,406), (32,313), (32,226), (32,533), (32,253), (32,236), (32,650), (32,235)], [(32,764), (32,331), (32,553), (32,372), (32,329), (32,337), (32,333), (32,391)], [(32,329), (32,181), (32,236), (32,153), (32,159), (32,515), (32,155)], [(51,325), (51,551), (51,300), (2,945), (51,323), (51,324), (2,858), (51,679), (2,861)], [(2,878), (2,860), (2,873), (2,858), (2,946), (32,946), (32,858), (2,922)], [(33,900), (12,634), (12,636), (12,739), (33,959), (12,641), (12,673)], [(2,916), (32,800), (2,860), (2,870), (2,863), (2,947), (2,861)], [(12,303), (12,223), (12,641), (12,213), (12,411), (12,218), (12,217), (12,265), (32,681)], [(2,871), (2,874), (2,882), (2,868), (2,869), (2,870), (2,948), (49,123)], [(32,646), (12,303), (12,636), (12,407), (12,212), (12,211), (12,206), (12,213)]]

private def x10_33 : List (List Route) := [[(32,815), (32,414), (32,428), (32,453), (6,766), (32,694), (32,415)], [(12,354), (12,355), (12,776), (32,307), (12,407), (12,350)], [(12,118), (12,122), (12,350), (12,211), (12,119), (12,172), (12,128), (6,401)], [(6,377), (6,368), (6,428), (6,767), (2,871), (6,367)], [(32,646), (32,428), (32,308), (32,226), (6,769)], [(32,514), (32,227), (6,764), (32,157), (32,181)], [(6,377), (6,372), (6,563), (0,492), (6,375), (6,419), (6,794)], [(6,373), (6,777), (0,493), (6,372), (0,490), (6,421)], [(32,771), (32,331), (32,561), (32,377), (32,349), (39,871), (32,399), (32,341)], [(23,541), (23,540), (23,535), (23,539), (23,708), (0,491)], [(38,514), (38,770), (38,525), (32,525), (38,552), (38,556), (38,557)], [(0,509), (0,508), (0,514), (0,517), (0,525), (6,525)], [(32,514), (32,767), (32,406), (32,330), (32,348), (32,376)], [(32,525), (32,308), (32,226), (32,647), (32,229), (32,253), (32,232)], [(42,486), (42,709), (42,485), (38,53), (42,546), (42,542)], [(32,770), (32,331), (32,348), (32,342), (32,399), (32,376)]]

private def x10_34 : List (List Route) := [[(32,509), (32,330), (32,164), (32,226), (32,145)], [(7,924), (7,926), (7,925), (7,932), (7,967), (32,831), (32,829), (32,828)], [(14,617), (51,617), (14,92), (14,95), (14,93), (14,94), (51,94), (51,92)], [(51,96), (51,486), (51,87), (51,615), (51,88), (51,91), (49,3), (49,5)], [(6,590), (0,553), (0,554), (0,493), (0,555), (0,578), (0,834), (6,575)], [(32,836), (32,802), (32,767), (32,766), (32,860), (2,965), (32,768), (2,915)], [(0,514), (0,525), (0,836), (32,836), (0,557), (0,556), (0,559), (32,556)], [(32,514), (32,767), (6,815), (32,374), (32,415)], [(32,342), (32,331), (32,399), (32,341), (32,768), (32,559), (32,374), (32,344), (14,320)], [(32,297), (32,226), (32,630), (32,399), (32,203), (14,655), (32,250), (32,207)], [(14,816), (14,538), (14,454), (14,695), (14,421), (14,425), (14,419), (14,420), (6,591)], [(32,514), (32,767), (6,815), (32,377), (32,368), (32,415)], [(32,523), (6,769), (32,308), (32,226), (32,647), (32,228), (32,225)], [(6,561), (6,553), (6,563), (6,769), (0,530), (6,533)], [(0,561), (0,564), (0,554), (0,770), (0,562), (0,534), (6,529)], [(0,514), (0,769), (0,428), (6,525), (0,529)]]

private def parts10 : ℕ → List (List Route)
  | 0 => x10_0
  | 1 => x10_1
  | 2 => x10_2
  | 3 => x10_3
  | 4 => x10_4
  | 5 => x10_5
  | 6 => x10_6
  | 7 => x10_7
  | 8 => x10_8
  | 9 => x10_9
  | 10 => x10_10
  | 11 => x10_11
  | 12 => x10_12
  | 13 => x10_13
  | 14 => x10_14
  | 15 => x10_15
  | 16 => x10_16
  | 17 => x10_17
  | 18 => x10_18
  | 19 => x10_19
  | 20 => x10_20
  | 21 => x10_21
  | 22 => x10_22
  | 23 => x10_23
  | 24 => x10_24
  | 25 => x10_25
  | 26 => x10_26
  | 27 => x10_27
  | 28 => x10_28
  | 29 => x10_29
  | 30 => x10_30
  | 31 => x10_31
  | 32 => x10_32
  | 33 => x10_33
  | 34 => x10_34
  | _ => []

private def tree10 : List (ℕ × ℕ) := [(0,3), (3,2), (2,9), (2,5), (9,7), (9,8), (5,4), (7,14), (8,16), (8,11), (4,6), (14,12), (14,13), (16,15), (11,10), (6,1), (12,18), (13,20), (18,17), (20,19), (17,22), (19,23), (22,21)]

private def L10 : Layer := regionLayer v10 24 (registered b10)

private def v11 : Array Plane := #[⟨(0,2,(-2)),by decide⟩, ⟨(0,2,(-1)),by decide⟩, ⟨(0,3,(-3)),by decide⟩, ⟨(0,3,(-2)),by decide⟩, ⟨(0,4,(-4)),by decide⟩, ⟨(0,4,(-3)),by decide⟩, ⟨(0,5,(-4)),by decide⟩, ⟨(1,1,(-2)),by decide⟩, ⟨(1,2,(-3)),by decide⟩, ⟨(1,2,(-2)),by decide⟩, ⟨(1,3,(-4)),by decide⟩, ⟨(1,3,(-3)),by decide⟩, ⟨(1,4,(-4)),by decide⟩, ⟨(2,0,(-2)),by decide⟩, ⟨(2,0,(-1)),by decide⟩, ⟨(2,1,(-3)),by decide⟩, ⟨(2,1,(-2)),by decide⟩, ⟨(2,2,(-4)),by decide⟩, ⟨(2,2,(-3)),by decide⟩, ⟨(2,3,(-4)),by decide⟩, ⟨(3,0,(-3)),by decide⟩, ⟨(3,0,(-2)),by decide⟩, ⟨(3,1,(-4)),by decide⟩, ⟨(3,1,(-3)),by decide⟩, ⟨(3,2,(-4)),by decide⟩, ⟨(4,0,(-4)),by decide⟩, ⟨(4,0,(-3)),by decide⟩, ⟨(4,1,(-4)),by decide⟩, ⟨(5,0,(-4)),by decide⟩, ⟨((-1),2,(-1)),by decide⟩, ⟨((-1),3,(-2)),by decide⟩, ⟨((-1),4,(-3)),by decide⟩, ⟨((-1),5,(-4)),by decide⟩, ⟨(0,1,(-1)),by decide⟩, ⟨(0,5,(-5)),by decide⟩, ⟨(1,0,(-1)),by decide⟩, ⟨(1,1,(-1)),by decide⟩, ⟨(1,4,(-5)),by decide⟩, ⟨(2,(-1),(-1)),by decide⟩, ⟨(2,3,(-5)),by decide⟩, ⟨(3,(-1),(-2)),by decide⟩, ⟨(3,2,(-5)),by decide⟩, ⟨(4,(-1),(-3)),by decide⟩, ⟨(4,1,(-5)),by decide⟩, ⟨(5,(-1),(-4)),by decide⟩, ⟨(5,0,(-5)),by decide⟩]

private def b11 : Registry := ⟨970, 0x3e9c38200001fc60b000000fe3418080007b1a24100003da906020001bce83000000da7058080006f387010000369428a00001bce1c300000de7061200006f3834300003faf12000001bce9d000000de3078000006f1a2e00000378c16080001bc60b010000de3018480006f1a0e0c00035a906020001ac583010000d63458080006b1a0c240003789070600016b583010000b6b418080005b5634000003dbd3a0000016d48f000000b6b468200005b522c100002da91602000169583810000b6a418480005a560c0c0002d6307020000fd6830100007e70e2800003f3834300001f9d1e000000fc68b8000007e3458200003f3a2c040001f8d06120000fc6838300007eb449200003b120c240001d8907060000ed78d00000076f4e8000003b5a3c000001dad1a080000ed68b01000074ac18180003b560e040001bad06020000cde9d00000066b47800000335a341000019ad16020000bce8b8000005e7078200002f3a1e00000179c1e020000b4e838100005e7058480002f3a0c0c000179c38a00000b4e1d3c00005ebc5c000002f1e0e04000178c3e000000b4e1d1400005e347c000002d1a3c10000178c1e020000bc68b8400005a345c080002f1a2c9000017ad16180000bc68b0900005e3458280002f1a2c0c000178d07120000b46830d00005e3418580003bd60c0400015bd3a000000ad68f00000056b458080002b560e2400015ab07060000bde8d0000005e7458080002f5e0c04000178d06120000bc68383000056ad1c080002b162e04000158b07120000ac5838300005634f8000002b1a7440000158f1f000000ac68f040000563478080002b122e04000158916060000ac48b0d0000562418680002b120e2c0001bfd282000009f68d0000004fb4482000027de0c0400013eb060200009de830100004ef0e280000277a343000013ad170000009d78b0400004eb4e80000027562e0000013ab160800009ce1d0c00004e747808000273830b0000138d061600009c78b0400004e2c5c0800027160e24000138d170200009c68b0d00004e241858000271e3e00000139f470000009ce1f1000004a70e86800025383c0c000129c1a5a000094e0d0f00004e3d5c00000273a7e00000129c3e0a000094e1d0c00004a347c0800025183c3400011ed3a0000008f68f00000047ac580800023d68e0400011bd3a0000009de8f0000004eb45848000275e0e0c00011ab470200008d79d00000046b4f800000235a744000011ad3a0800008d78f80000046bc7820000235a3c0400013ad1a1800008d58b84000046a4581800023562c3400011ab061a00008d5838b000046ac5c08000273e0e04000119f3a0000008ce9d1400004e747820000233a3c04000138f470200008c78b8900004e3c1c18000235fb40000011abd20800008c5e3810000462d5c0800023168e24000118b470600008c79f000000463ce88000023162c90000118b160600008c58b0d0000462c186800023160e2c000119d3f0000009c69f1000004634f828000271a75d0000118d3a2800008c68f24000046347868000271a3c14000138d1e0600008c68d0d00004634596800023122e3c000118f1f0800008c78f810000462c5c280001f7a34000000fad060200006f5838100007ff4a0000001ade0c040000d6d3a0000006b58b81000037b469200001ad60e0c0000dbf3a0000006de9410000036f458080001a7e34000000d3d3a0000006de8f00000034f468200001a5e0c040000dad161200006d68383000035ad1c080001a5e74000000d2b1a0800006969f00000036b4e8800001a5a74100000d2d1e0200006968d0c000036b479200001b562c0c0000dad1a6800006958b8d000036ac1c180001a560e340000d2b061600006b1a381000036ac5c080001a460e240000d23070600006b5af80000035ad5c200001ac68a2c0000bed1a0000005f6890400002fbc1808000177a2c040000bbd1e0000005de0d0400002eb41c18000175e2e000000bad16080000dd6890c00002eb41848000377a50400000bef460000005d78d0000002ebc1808000177a74000000bad1e0000005d68d0400002eb45808000375a249000009ed3a0000004f78f00000027b4682000013de2c0400009e9124800004de9d00000026f47800000135a2c2400009af3a0000004d78f00000026b4f800000135a741000009ad1f0000004d68f04000026b4780800013562e1000009ab164800004d68b83000026ac1c4800013562c3400009a9061600004d78b81000025f4a08000012fa7400000097d1a0800004b78303000025ad492000012de7c0000009693a2000004b49d04000025ac782000012d63c04000096d1a4800004b48d0c000025ac592000012d62e0c0000969126800004b5892c000025ac586800012d60c2c000093f3a2000004de9c50000024f47808000127a2c0c000093f3a00000049f8f04000024f4f800000127a3c1000009391e0200004de8d0c000024bc7c00000125a3c04000092f170800004978b24000024b45868000125e2e2c000096bd30000004b7bd00000025ad682000012d6ae10000092f3a2000004959f04000024ac6860000135e34d0000092b3f0000004969f14000024a4f828000135a7540000092d3a18000049e9d34000024a4781800012523c3400009291e6800004d68d74000026b469e000012562c3c000092b175a0000495830f000024ac7c2000012563e040000923175a00004958b85000024ac5c1800012460e2c000097b5f000000437e380000025bd5c0000012de8e04000096b57120000435ef800000218f145800010d6fe00000086b5f080000435af8100000ffc180800007fa70c000003fd1e0000001fe8d0400000fbd680000007daa41000003ef460200001f78b0400000fb4692000007de0e0c00003fd3a0000001f78b8000000fac582000007de2c0400003ed121800001f7830900000ef41c08000077e3e0000003bd1e0800001de8f0100000ef06920000077a343000003af470000001d7838b00000ead580000007568e0400003af161800001d6892c00000eac1c58000075e3e0000003ab170200001cf838100000e74fc0000007387434000039d1f0200001ce0f0900000e70782800007383c0c000039f1f0000001c7eb0000000e2f1c080000716ae04000038b071600001ce9f0400000e74f808000071a3c90000038d1e1a00001c68f0300000e34686800007120e340000389165a00001c48b0f00000e3cfc00000071e3e10000038f1f0200001c58b8500000ff4e08000007da3c0000003ed1a0800001b78b0100000dbc1c18000067e8e0000003bf3a20000019f838100000cf47808000065f8e00000037f5a0000001df9d0000000ebc6820000077a7c0000003bd3a2800001de9d0400000cbc7c00000075a3c1000003ad1e0200001d68d2400000eb46860000075e2e1000003ad170200001d78b2400000ebc5818000075a24d000003ad161a00001d6838900000ebc1868000063e8e04000031f1602000018f870100000c74f808000063a3c10000039d161a0000187e90400000c3c7808000071e2c34000030d3e0200001878f8400000c747c08000063a3c0c000030d1e5a00001868b8f00000f3d1c08000079eae00000029f470200001cfe38000000a7d5c00000053a7c04000029c3f02000014e1f7000000a70e878000051f8e04000038f471200001c7a38300000a3c7808000051fae00000038f5f0000001c7ab8400000a3d5c08000053e7e00000028c3ee0000014e1f1500000a70f85800006deae00000036f4702000012fa38100000d3f1c08000069e8e0c000034f570200001a7a3890000087f1c08000043eae04000021f4f02000010fa3890000087d1c18000043e74c0000021d3e2a0000107eb810000083d7c08000061eae0c000020f571a000010f9f010000083c7848000041e3c14000021f1f06000010e9f7000000834f8a8000041a3e14000020d175e000010e1f9100000870fba800004187cd4000021c3e3e000010e0f8f000007f4e08000003fa3c0000001ef161200000f78383000007fce80000003daf40000001ed3e0000000f69d10000007f4e82000003de3c1000001eb1e0200000f68d0c000007ac5c2000003d62e0c00001ed126800000f58b0d000007ad1c6800003d60c2c00001eb5f0000000e7a3810000072f1c0800003d6ae0400001eb461200000f5a383000006fca880000037e0c0400001bd070200001de8b0900000ef41818000037e740000001bf1e0000000de9f00000006f4e8a0000037a741000001bd1f0000000de8f04000006f47808000037a343000001af470200000d78b84000006b45868000035e0e2c00001ab471200000d5a383000006bce880000035e7c1000001af1e1800000d79f80000006b4f8a0000035a7c1400001ad3ae800000d69d34000006b4e860000035a3c9000001a91e0600000d68d2c000006a4786800003522cd000001ad1ae800000d58b8f000006a4596800003560e3c00001ab570200000d58f84000006ac7c0800003562e9000001ab171200000d58b85000006bc5c18000033e2c24000019f7a0000000cf9f800000067ce820000033a7e00000039d3e2000000ce9f0400000674f808000033a3c90000019d1e1a00000ce8f05000006747818000033a3434000019f1f0800000cf8f810000063d1c48000031e8e0c000018f071600000c78b8d0000063458780000317ae04000018bc71200000c5e383000006bdf800000031ef440000018b570600000c5ab8d0000062d1c58000073e7540000019f3a6000000c59f140000063cfc80000031a7dd0000018d3e6800000c69f2400000634f8a0000031a7c44000018d3e1a00000c69f0700000624eba0000033a74d0000019d3a3800000c69d0d0000063479a0000031a3cb400001891e1e00000c48b350000062459780000316be10000018f5f0200000c5ab850000062d1d68000031e7e10000018f3f0200000c78fa40000062c7c68000031e3e14000018f1f0600000c58bad0000062c5c7800003160ebc000017f3a2800000bebc10000005f4e28000002fe3c04000017f060600000bd9f00000005ec780800002f6be00000017f3a0800000b7ad04000005b4f80000002fe3c10000016f1e0200000b68d0c000005bc5c2000002de2c90000016f170600000b78b0d000005bc1c5800002d6f440000016b576800000b5ab8d000005acf8a000002d67c14000016d3aa000000be9d34000005ac796000002d63e0c000016b1f1a00000b58ba4000005a46ba000002d22cf0000016b171e00000b48b2d000005ac1c7800002c6ae90000016b170a00000b7ef80000005adfc0000002d6be10000016b5f0200000afa3810000053f1c080000296ae34000014b471a00000a5af810000052d5c28000027e7140000013f3a60000009f8b01000004fc3808000027e0c24000013f070600001de9c70000004f45818000027a3e04000013d1e12000009e8703000004f45c48000027a2c34000013f3a20000009d9f04000004fc6920000027e7e00000013d3e28000009e9f05000004f4ea80000027a74d0000013d3a18000009e8f24000004f4786000002723c24000013d1e0a000009c8f03000004f469a0000027a3434000013f1f08000009d8f81000004bd7c00000025eb410000012f570800000979f04000004bc7860000035e34d0000012f161a00000979f80000004b4f828000025a7430000012f1f0800000978f81000004b47818000025e2e90000012f171800000978b85000004b479a0000025a24f0000012d161e0000097838d000004bc5c58000025a3cb4000012d061e0000095bf00000004bde8800000256ae0c000012b5a680000095ab8d000004ad1c68000025e7540000012b3a6800000958f2c000004ac7868000025635d0000012b3f2000000969f54000004a4f8a800002527c3400001293e0e00000949d3c000004a4e86800002527cd0000012d3ae800000948f2d000004a4787800002562e3c00001291ee800000948d7c000004ac59780000256be10000012b5f020000095aba4000004ad5c2800002567e14000012b1f4800000958f8c000004ac7c4800002563e14000012b1f0600000918b8f000004ac5de8000023eae04000011f4e02000008f9f010000047c5c08000023e3c14000011f1e12000008f878300000474fba0000023a7cc0000011d3e2a000008e9f0d0000046cfc08000023e7540000011b3f08000008c9f1500000464f86800002327c14000011d3e06000008f8fa40000047c7c60000023a3cb4000011d1e1a000008e8f070000046d7c0800002363e14000010fd7020000087eb8c0000043d7c08000021eae0c000010f571a0000087a38d0000043cf808000021e3e04000010f1e1a00000878f030000043c5c18000021e2c3c000010f3f08000008e9f8100000434f888000021a7c34000010d3e0a00000869f030000043c7d20000021ebe30000010d1f1200000868f85000004347c18000021e2eb4000010d1e6a00000868f2f0000042f5d600000217ae34000010bc71a0000087bd500000042d7c680000216ae3c000010b471e00000859f110000042cf86800002167e0c000010f3fa000000859d700000042ceaa000002127dd400001093e6a00000849f2d00000424f8e800002127e5c00001093e1e00000849b350000042479a800002123cbc000010916ea00000848baf0000042c59f80000217be04000010bd70a0000085bf810000042d7c480000216be14000010b5f060000085ab870000042d5de800002167e14000010b1f4a00000858f8d0000042c7c3800002062efc000007f4702000003faf80000001ef7c0000000f6fe00000007b5f08000003daf81000001bf5c0000000df8e04000006f5f000000037ab84000005bd5c0800002de8e24000016f470600000b5eb8c0000018f7c2000000d7be04000006b7f0a0000035afa4000001ad7c6800000d6be14000006b5f06000002fe3810000017d7c0800000beae24000005f4706000002d2f830000013f1c18000009fae04000004fc7120000027af810000013d5c18000009eae34000004f47160000025eb8d0000012f1c680000096be34000004b571e0000025a38f0000012d5d680000096be0c00000427f0600000212f8f000001095d78000003eae0c000001f571a000000f8f0d0000007c7c28000003e3e0c000001d1f0a000000e1f570000006d7c68000001fbe04000000fdf180000007eb830000003f5c68000003efe04000000f5f060000007af8d0000003d5c78000001eaeb4000000f3e2a00000079f090000003cf828000001e7e0c000000f1f1a00000078f850000003c7c18000001e3cb4000000f1e1a00000078f0b0000003c7838000001e2cf4000000f165e0000007a38f00000034fc28000001a3e94000000d1f1a00000068f870000002f7c680000017ae3c000000bd75a0000005bf8d0000002d7d680000016be3c000000b577a0000005abaf0000002cd9e800000163cf4000000b1e5e00000058bfd0000002c5df800000103ebc00000035f5a0000001af8f0000000c7d7800000062ff40000003177e00000012f8f⟩

private def m11 : Array Move := #[⟨0,-1,1,[(7,0), (8,1), (9,2), (10,3), (11,4), (12,6), (15,7), (16,8), (17,9), (18,10), (19,12), (20,14), (22,15), (23,16), (24,18), (25,21), (26,22), (27,24), (28,28), (37,5), (39,11), (41,17), (42,20), (43,23), (44,26), (45,27)]⟩, ⟨0,-1,2,[(7,1), (8,3), (9,4), (10,5), (11,6), (13,7), (14,8), (15,9), (16,10), (17,11), (18,12), (19,13), (20,15), (21,16), (22,17), (23,18), (24,19), (25,23), (26,24), (27,25), (28,29), (35,0), (36,2), (40,14), (42,21), (44,27)]⟩, ⟨0,0,0,[(0,0), (2,1), (3,2), (4,3), (5,4), (6,6), (8,7), (9,8), (10,9), (11,10), (12,12), (15,14), (17,15), (18,16), (19,18), (20,20), (22,21), (23,22), (24,24), (25,26), (27,28), (28,31), (34,5), (37,11), (39,17), (41,23), (43,27), (45,30)]⟩, ⟨0,0,1,[(0,1), (1,2), (2,3), (3,4), (4,5), (5,6), (7,7), (8,9), (9,10), (10,11), (11,12), (12,13), (13,14), (15,15), (16,16), (17,17), (18,18), (19,19), (20,21), (21,22), (22,23), (23,24), (24,25), (25,27), (26,28), (27,29), (28,32), (33,0), (36,8), (40,20), (42,26), (44,30)]⟩, ⟨0,1,-1,[(2,7), (3,8), (4,9), (5,10), (6,12), (8,14), (10,15), (11,16), (12,18), (15,20), (17,21), (18,22), (19,24), (22,26), (24,28), (27,31), (30,0), (31,1), (32,3), (34,11), (37,17), (39,23), (41,27), (43,30)]⟩, ⟨0,1,0,[(0,7), (1,8), (2,9), (3,10), (4,11), (5,12), (6,13), (7,14), (8,15), (9,16), (10,17), (11,18), (12,19), (13,20), (15,21), (16,22), (17,23), (18,24), (19,25), (20,26), (22,27), (23,28), (24,29), (25,30), (26,31), (27,32), (28,33), (29,0), (30,1), (31,3), (32,5)]⟩, ⟨0,1,1,[(0,9), (1,10), (2,11), (3,12), (5,13), (7,15), (8,17), (9,18), (11,19), (13,21), (14,22), (15,23), (16,24), (18,25), (20,27), (21,28), (23,29), (26,32), (29,1), (30,3), (31,5), (33,7), (35,14), (36,16), (38,20), (40,26), (42,30)]⟩, ⟨1,-1,6,[(7,3), (8,1), (9,4), (10,0), (11,2), (13,11), (14,13), (15,9), (16,12), (17,7), (18,10), (19,8), (20,17), (21,19), (22,15), (23,18), (24,16), (25,23), (26,25), (27,24), (28,29), (35,5), (36,6), (41,14), (43,21), (45,27)]⟩, ⟨1,0,5,[(0,1), (1,4), (2,0), (3,2), (7,9), (8,7), (9,10), (11,8), (13,17), (14,19), (15,15), (16,18), (17,14), (18,16), (20,23), (21,25), (22,21), (23,24), (24,22), (25,27), (26,29), (27,28), (28,32), (33,3), (35,11), (36,12), (41,20), (43,26), (45,30)]⟩, ⟨1,0,6,[(0,3), (1,6), (2,1), (3,4), (4,0), (5,2), (7,11), (8,9), (9,12), (10,7), (11,10), (12,8), (15,17), (16,19), (17,15), (18,18), (19,16), (22,23), (23,25), (24,24), (27,29), (33,5), (36,13), (39,14), (41,21), (43,27)]⟩, ⟨1,1,4,[(0,7), (1,10), (3,8), (7,15), (8,14), (9,16), (13,23), (14,25), (15,21), (16,24), (17,20), (18,22), (20,27), (21,29), (22,26), (23,28), (25,30), (26,32), (27,31), (28,33), (29,1), (30,0), (33,9), (35,17), (36,18)]⟩, ⟨1,1,5,[(0,9), (1,12), (2,7), (3,10), (5,8), (7,17), (8,15), (9,18), (10,14), (11,16), (15,23), (16,25), (17,21), (18,24), (19,22), (22,27), (23,29), (24,28), (27,32), (29,3), (30,1), (31,0), (33,11), (36,19), (39,20), (41,26), (43,30)]⟩, ⟨1,1,6,[(0,11), (1,13), (2,9), (3,12), (4,7), (5,10), (6,8), (8,17), (9,19), (10,15), (11,18), (12,16), (17,23), (18,25), (19,24), (24,29), (29,5), (30,3), (31,1), (32,0), (37,14), (39,21), (41,27)]⟩, ⟨2,-2,2,[(0,0), (2,7), (3,8), (4,15), (5,16), (6,24), (8,1), (9,2), (10,9), (11,10), (12,18), (17,3), (18,4), (19,12), (24,6), (31,14), (32,21), (34,23), (37,17), (39,11), (41,5)]⟩, ⟨2,-1,1,[(2,14), (4,21), (5,22), (6,28), (7,0), (8,7), (9,8), (10,15), (11,16), (12,24), (15,1), (16,2), (17,9), (18,10), (19,18), (22,3), (23,4), (24,12), (27,6), (31,20), (32,26), (34,27), (37,23), (39,17), (41,11), (43,5)]⟩, ⟨2,-1,2,[(0,7), (1,8), (2,15), (3,16), (4,23), (5,24), (6,29), (7,1), (8,9), (9,10), (10,17), (11,18), (12,25), (15,3), (16,4), (17,11), (18,12), (19,19), (22,5), (23,6), (24,13), (30,14), (31,21), (32,27), (33,0), (36,2)]⟩, ⟨2,0,0,[(2,20), (4,26), (6,31), (8,14), (10,21), (11,22), (12,28), (13,0), (15,7), (16,8), (17,15), (18,16), (19,24), (20,1), (21,2), (22,9), (23,10), (24,18), (25,3), (26,4), (27,12), (28,6), (34,30), (37,27), (39,23), (41,17), (43,11), (45,5)]⟩, ⟨2,0,1,[(0,14), (2,21), (3,22), (4,27), (5,28), (6,32), (7,7), (8,15), (9,16), (10,23), (11,24), (12,29), (13,1), (14,2), (15,9), (16,10), (17,17), (18,18), (19,25), (20,3), (21,4), (22,11), (23,12), (24,19), (25,5), (26,6), (27,13), (30,20), (31,26), (32,30), (35,0), (36,8)]⟩, ⟨2,1,0,[(0,20), (2,26), (4,30), (5,31), (6,33), (7,14), (8,21), (9,22), (10,27), (11,28), (12,32), (13,7), (14,8), (15,15), (16,16), (17,23), (18,24), (19,29), (20,9), (21,10), (22,17), (23,18), (24,25), (25,11), (26,12), (27,19), (28,13), (38,0), (40,1), (42,3), (44,5)]⟩, ⟨3,-1,5,[(0,9), (1,12), (2,15), (3,18), (4,21), (5,24), (6,28), (7,1), (8,7), (9,10), (10,14), (11,16), (12,22), (15,0), (16,2), (18,8), (29,11), (30,17), (31,23), (32,27), (33,3), (34,26), (36,4), (37,20)]⟩, ⟨3,-1,6,[(0,11), (1,13), (2,17), (3,19), (4,23), (5,25), (6,29), (7,3), (8,9), (9,12), (10,15), (11,18), (12,24), (15,1), (16,4), (17,7), (18,10), (19,16), (22,0), (23,2), (24,8), (33,5), (34,27), (36,6), (37,21), (39,14)]⟩, ⟨3,0,5,[(0,17), (1,19), (2,23), (3,25), (4,27), (5,29), (6,32), (7,9), (8,15), (9,18), (10,21), (11,24), (12,28), (13,1), (14,4), (15,7), (16,10), (17,14), (18,16), (19,22), (20,0), (21,2), (23,8), (33,11), (34,30), (35,3), (36,12), (37,26), (39,20)]⟩, ⟨3,0,6,[(7,11), (8,17), (9,19), (10,23), (11,25), (12,29), (13,3), (14,6), (15,9), (16,12), (17,15), (18,18), (19,24), (20,1), (21,4), (22,7), (23,10), (24,16), (25,0), (26,2), (27,8), (35,5), (36,13), (37,27), (39,21), (41,14)]⟩, ⟨3,1,4,[(0,23), (1,25), (2,27), (3,29), (4,30), (5,32), (6,33), (7,15), (8,21), (9,24), (10,26), (11,28), (12,31), (13,7), (14,10), (15,14), (16,16), (17,20), (18,22), (21,8), (33,17), (35,9), (36,18), (38,1), (40,0)]⟩, ⟨3,1,5,[(7,17), (8,23), (9,25), (10,27), (11,29), (12,32), (13,9), (14,12), (15,15), (16,18), (17,21), (18,24), (19,28), (20,7), (21,10), (22,14), (23,16), (24,22), (26,8), (35,11), (36,19), (37,30), (38,3), (39,26), (40,1), (41,20), (42,0)]⟩, ⟨4,4,1,[(0,14), (1,22), (7,15), (8,7), (9,16), (10,0), (11,8), (13,17), (14,25), (15,9), (16,18), (17,1), (18,10), (19,2), (20,11), (21,19), (22,3), (23,12), (24,4), (25,5), (26,13), (27,6), (29,20), (33,21), (35,23), (36,24)]⟩, ⟨4,4,2,[(0,15), (1,24), (2,7), (3,16), (4,0), (5,8), (7,17), (8,9), (9,18), (10,1), (11,10), (12,2), (15,11), (16,19), (17,3), (18,12), (19,4), (22,5), (23,13), (24,6), (29,21), (30,14), (33,23), (36,25)]⟩, ⟨4,5,0,[(0,20), (7,21), (8,14), (9,22), (13,23), (14,29), (15,15), (16,24), (17,7), (18,16), (19,8), (20,17), (21,25), (22,9), (23,18), (24,10), (25,11), (26,19), (27,12), (28,13), (33,26), (35,27), (36,28), (39,0), (41,1), (43,3), (45,5)]⟩, ⟨4,5,1,[(0,21), (1,28), (2,14), (3,22), (7,23), (8,15), (9,24), (10,7), (11,16), (12,8), (15,17), (16,25), (17,9), (18,18), (19,10), (22,11), (23,19), (24,12), (27,13), (29,26), (30,20), (33,27), (36,29), (37,0), (39,1), (41,3), (43,5)]⟩, ⟨5,4,1,[(0,17), (1,25), (2,11), (3,19), (4,5), (5,13), (7,15), (8,9), (9,18), (10,3), (11,12), (12,6), (13,14), (14,22), (15,7), (16,16), (17,1), (18,10), (19,4), (22,0), (23,8), (24,2), (33,23), (35,21), (36,24), (38,20)]⟩, ⟨5,5,1,[(7,23), (8,17), (9,25), (10,11), (11,19), (12,13), (13,21), (14,28), (15,15), (16,24), (17,9), (18,18), (19,12), (20,14), (21,22), (22,7), (23,16), (24,10), (27,8), (35,27), (36,29), (37,5), (38,26), (39,3), (40,20), (41,1), (43,0)]⟩, ⟨6,2,4,[(0,24), (1,23), (2,22), (3,21), (5,20), (7,18), (8,16), (9,15), (11,14), (13,12), (14,11), (15,10), (16,9), (17,8), (18,7), (20,4), (21,3), (22,2), (23,1), (24,0), (29,29), (30,28), (33,25), (35,19), (36,17), (38,13), (40,6)]⟩, ⟨6,2,5,[(0,25), (2,24), (3,23), (4,22), (5,21), (6,20), (7,19), (8,18), (9,17), (10,16), (11,15), (12,14), (13,13), (15,12), (16,11), (17,10), (18,9), (19,7), (20,6), (21,5), (22,4), (23,3), (24,1), (30,29), (31,28), (39,8), (41,2)]⟩, ⟨6,3,3,[(0,28), (1,27), (3,26), (7,24), (8,22), (9,21), (11,20), (13,18), (14,17), (15,16), (16,15), (18,14), (20,10), (21,9), (22,8), (23,7), (25,2), (26,1), (27,0), (29,32), (30,31), (33,29), (35,25), (36,23), (38,19), (40,12), (42,4)]⟩, ⟨6,3,4,[(0,29), (2,28), (3,27), (5,26), (7,25), (8,24), (9,23), (10,22), (11,21), (12,20), (13,19), (15,18), (16,17), (17,16), (18,15), (19,14), (20,12), (21,11), (22,10), (23,9), (24,7), (25,4), (26,3), (27,1), (30,32), (31,31), (40,13), (41,8), (42,6), (43,2)]⟩, ⟨6,3,5,[(2,29), (4,28), (5,27), (6,26), (8,25), (10,24), (11,23), (12,21), (15,19), (17,18), (18,17), (19,15), (20,13), (22,12), (23,11), (24,9), (25,6), (26,5), (27,3), (31,32), (32,31), (37,22), (39,16), (41,10), (43,4)]⟩, ⟨6,4,3,[(0,32), (2,31), (3,30), (7,29), (8,28), (9,27), (11,26), (13,25), (15,24), (16,23), (17,22), (18,21), (19,20), (20,18), (21,17), (22,16), (23,15), (24,14), (25,10), (26,9), (27,7), (28,1), (30,33), (40,19), (42,12), (43,8), (44,4), (45,2)]⟩, ⟨6,4,4,[(2,32), (4,31), (5,30), (8,29), (10,28), (11,27), (12,26), (15,25), (17,24), (18,23), (19,21), (20,19), (22,18), (23,17), (24,15), (25,12), (26,11), (27,9), (28,3), (31,33), (39,22), (41,16), (42,13), (43,10), (44,6), (45,4)]⟩, ⟨7,2,-1,[(0,22), (1,20), (2,24), (3,21), (4,25), (5,23), (8,16), (9,14), (10,18), (11,15), (12,17), (15,8), (17,10), (18,7), (19,9), (22,2), (23,0), (24,1), (30,28), (31,29), (37,19), (39,12), (41,4)]⟩, ⟨7,2,0,[(0,24), (1,21), (2,25), (3,23), (7,16), (8,18), (9,15), (10,19), (11,17), (13,8), (15,10), (16,7), (17,12), (18,9), (19,11), (20,2), (21,0), (22,4), (23,1), (24,3), (29,28), (30,29), (33,22), (36,14), (39,13), (41,6)]⟩, ⟨7,3,-1,[(0,28), (1,26), (2,29), (3,27), (7,22), (8,24), (9,21), (10,25), (11,23), (15,16), (16,14), (17,18), (18,15), (19,17), (20,8), (22,10), (23,7), (24,9), (25,2), (26,0), (27,1), (29,31), (30,32), (36,20), (39,19), (41,12), (43,4)]⟩, ⟨7,3,0,[(0,29), (1,27), (7,24), (8,25), (9,23), (13,16), (14,14), (15,18), (16,15), (17,19), (18,17), (20,10), (21,7), (22,12), (23,9), (24,11), (25,4), (26,1), (27,3), (29,32), (33,28), (35,22), (36,21), (40,8), (41,13), (42,2), (43,6)]⟩, ⟨7,4,-2,[(0,31), (2,32), (3,30), (8,28), (9,26), (10,29), (11,27), (15,22), (16,20), (17,24), (18,21), (19,23), (22,16), (23,14), (24,15), (25,8), (27,7), (28,0), (30,33), (39,25), (41,18), (43,10), (45,2)]⟩, ⟨7,4,-1,[(0,32), (1,30), (7,28), (8,29), (9,27), (13,22), (14,20), (15,24), (16,21), (17,25), (18,23), (20,16), (21,14), (22,18), (23,15), (24,17), (25,10), (26,7), (27,9), (28,1), (29,33), (33,31), (36,26), (41,19), (42,8), (43,12), (44,2), (45,4)]⟩, ⟨8,1,5,[(0,6), (1,5), (7,12), (8,4), (9,3), (13,18), (14,17), (15,10), (16,9), (17,2), (18,1), (20,16), (21,15), (22,8), (23,7), (24,0), (26,14), (33,13), (35,19), (36,11), (38,25), (40,24), (42,22)]⟩, ⟨8,2,4,[(0,12), (1,11), (2,4), (3,3), (7,18), (8,10), (9,9), (10,2), (11,1), (13,24), (14,23), (15,16), (16,15), (17,8), (18,7), (19,0), (20,22), (21,21), (23,14), (26,20), (29,13), (30,6), (33,19), (35,25), (36,17), (38,29), (40,28)]⟩, ⟨8,2,5,[(0,13), (2,6), (3,5), (7,19), (8,12), (9,11), (10,4), (11,3), (13,25), (15,18), (16,17), (17,10), (18,9), (19,1), (20,24), (21,23), (22,16), (23,15), (24,7), (25,22), (26,21), (27,14), (28,20), (39,2), (40,29), (41,8), (42,28)]⟩, ⟨8,3,3,[(0,18), (1,17), (2,10), (3,9), (4,2), (5,1), (7,24), (8,16), (9,15), (10,8), (11,7), (12,0), (13,28), (14,27), (15,22), (16,21), (18,14), (21,26), (23,20), (29,19), (30,12), (31,4), (33,25), (35,29), (36,23), (38,32), (40,31)]⟩, ⟨8,3,4,[(0,19), (2,12), (3,11), (4,4), (5,3), (7,25), (8,18), (9,17), (10,10), (11,9), (12,1), (13,29), (15,24), (16,23), (17,16), (18,15), (19,7), (20,28), (21,27), (22,22), (23,21), (24,14), (26,26), (27,20), (30,13), (31,6), (37,2), (39,8), (40,32), (42,31)]⟩, ⟨8,3,5,[(2,13), (4,6), (5,5), (8,19), (10,12), (11,11), (12,3), (15,25), (17,18), (18,17), (19,9), (20,29), (22,24), (23,23), (24,15), (25,28), (26,27), (27,21), (28,26), (37,4), (39,10), (41,16), (42,32), (43,22), (44,31)]⟩, ⟨8,4,3,[(0,25), (2,18), (3,17), (4,10), (5,9), (6,1), (7,29), (8,24), (9,23), (10,16), (11,15), (12,7), (13,32), (15,28), (16,27), (17,22), (18,21), (19,14), (20,31), (21,30), (23,26), (24,20), (30,19), (31,12), (32,4), (34,2), (37,8), (40,33)]⟩, ⟨8,4,4,[(2,19), (4,12), (5,11), (6,3), (8,25), (10,18), (11,17), (12,9), (15,29), (17,24), (18,23), (19,15), (20,32), (22,28), (23,27), (24,21), (25,31), (26,30), (27,26), (31,13), (32,6), (34,4), (37,10), (39,16), (41,22), (42,33)]⟩, ⟨9,2,0,[(0,8), (2,2), (3,0), (7,16), (8,10), (9,7), (10,4), (11,1), (13,24), (14,21), (15,18), (16,15), (17,12), (18,9), (19,3), (20,25), (21,23), (22,19), (23,17), (24,11), (35,22), (36,14), (38,28), (39,6), (40,29), (41,13)]⟩, ⟨9,3,-1,[(2,8), (4,2), (5,0), (7,22), (8,16), (9,14), (10,10), (11,7), (12,1), (13,28), (14,26), (15,24), (16,21), (17,18), (18,15), (19,9), (20,29), (21,27), (22,25), (23,23), (24,17), (36,20), (37,4), (38,31), (39,12), (40,32), (41,19)]⟩, ⟨9,4,-1,[(0,22), (1,20), (2,16), (3,14), (4,10), (5,7), (6,1), (7,28), (8,24), (9,21), (10,18), (11,15), (12,9), (13,32), (14,30), (15,29), (16,27), (17,25), (18,23), (19,17), (31,8), (32,2), (34,4), (35,31), (36,26), (37,12), (38,33), (39,19)]⟩, ⟨10,-3,4,[(0,4), (2,12), (3,3), (4,19), (5,11), (7,2), (8,10), (9,1), (10,18), (11,9), (12,17), (15,8), (16,0), (17,16), (18,7), (19,15), (24,14), (30,6), (31,13), (37,25), (39,24), (41,22)]⟩, ⟨10,-3,5,[(0,6), (2,13), (3,5), (7,4), (8,12), (9,3), (10,19), (11,11), (13,2), (15,10), (16,1), (17,18), (18,9), (19,17), (20,8), (21,0), (22,16), (23,7), (24,15), (27,14), (39,25), (41,24), (43,22)]⟩, ⟨10,-2,4,[(0,12), (1,3), (2,19), (3,11), (7,10), (8,18), (9,9), (10,25), (11,17), (13,8), (14,0), (15,16), (16,7), (17,24), (18,15), (19,23), (22,22), (23,14), (24,21), (27,20), (29,6), (30,13), (33,4), (35,2), (36,1), (39,29), (41,28)]⟩, ⟨10,-2,5,[(0,13), (1,5), (7,12), (8,19), (9,11), (13,10), (14,1), (15,18), (16,9), (17,25), (18,17), (20,16), (21,7), (22,24), (23,15), (24,23), (25,22), (26,14), (27,21), (28,20), (33,6), (35,4), (36,3), (38,2), (40,8), (41,29), (43,28)]⟩, ⟨11,-3,5,[(0,2), (2,8), (3,0), (7,4), (8,10), (9,1), (10,16), (11,7), (12,14), (13,6), (15,12), (16,3), (17,18), (18,9), (19,15), (20,13), (21,5), (22,19), (23,11), (24,17), (37,22), (39,24), (41,25)]⟩, ⟨11,-2,4,[(0,8), (1,0), (7,10), (8,16), (9,7), (10,22), (11,14), (12,20), (13,12), (14,3), (15,18), (16,9), (17,24), (18,15), (19,21), (20,19), (21,11), (22,25), (23,17), (24,23), (33,2), (35,4), (36,1), (38,6), (39,28), (40,13), (41,29)]⟩]

private def n11 : Neighbors := [(0,522), (1,9126805505), (2,2088), (3,1073741829), (4,4192), (5,2147483668), (6,21474836496), (7,68719542784), (8,264704), (9,385), (10,530432), (11,1284), (12,137438954512), (13,2179072), (14,309237653504), (15,8716288), (16,41088), (17,17563648), (18,164096), (19,549755945984), (20,77594624), (21,1099512684544), (22,159383552), (23,5275648), (24,2199027580928), (25,469762048), (26,4398081114112), (27,8796130770944), (28,52776591687680)]

private def x11_0 : List (List Route) := [[(47,262), (47,250), (3,19)], [(5,35), (47,163), (47,240), (47,112)], [(54,399), (54,357), (54,466), (5,237)], [(47,240), (47,200), (47,112), (47,35), (3,20)], [(47,259), (47,250), (47,287), (47,246), (3,19)], [(47,240), (47,259), (47,247), (3,22)], [(15,64), (15,35), (15,67), (5,67)], [(5,35), (5,103), (5,155), (5,46), (5,45), (3,1)], [(5,35), (5,238), (19,309), (5,103), (5,156)], [(5,35), (5,103), (5,239), (5,64), (5,93), (3,3), (5,207)], [(5,35), (5,193), (5,238), (5,44)], [(5,35), (5,156), (5,242), (5,58), (19,105)], [(47,240), (47,152), (47,286), (47,242), (3,16)], [(17,340), (5,103), (17,303), (17,276), (17,286)], [(47,250), (47,287), (47,240), (47,246), (3,19), (47,241), (3,18)], [(17,273), (17,152), (17,282), (17,276), (17,286), (5,103)]]

private def x11_1 : List (List Route) := [[(21,262), (21,286), (21,289), (5,115), (21,323)], [(47,340), (17,240), (47,276), (47,303), (47,479), (47,286)], [(47,286), (47,484), (47,277), (47,287), (47,339), (8,24), (47,345)], [(17,64), (47,482), (17,400), (17,228), (47,287)], [(26,35), (26,69), (26,32), (26,199)], [(15,31), (15,184), (15,15), (15,7)], [(15,35), (15,69), (15,32), (15,199)], [(20,35), (20,69), (20,32), (20,199)], [(31,64), (31,399), (31,222), (31,154), (3,23), (31,167)], [(5,222), (5,399), (5,154), (3,8), (5,167)], [(5,385), (5,155), (5,156), (5,168)], [(5,246), (5,175), (5,405), (5,64), (3,9)], [(5,175), (5,246), (5,405), (3,10)], [(5,297), (5,152), (5,64), (5,150)], [(5,297), (5,64), (5,156), (5,176)], [(3,183), (3,31), (5,98), (3,14)]]

private def x11_2 : List (List Route) := [[(3,31), (3,15), (3,184), (3,7)], [(5,385), (5,152), (5,64), (5,150), (3,13)], [(20,48), (5,165), (5,166), (5,178)], [(5,156), (20,31), (5,165), (5,179), (5,407)], [(5,165), (20,49), (5,150), (5,180), (5,408)], [(5,156), (20,91), (5,165), (5,179), (5,409), (5,280)], [(17,240), (17,152), (17,286), (17,242), (3,16)], [(31,155), (31,399), (3,23), (31,154), (31,227), (31,167)], [(17,64), (17,152), (17,398), (17,150), (3,18)], [(39,262), (39,35), (21,242), (21,51)], [(21,240), (21,286), (21,152), (21,242), (3,187)], [(31,35), (17,64), (17,240), (31,155), (17,102), (17,112), (17,209)], [(45,129), (45,213), (8,38), (45,380), (45,124), (45,121)], [(17,64), (17,404), (17,175), (17,163), (23,357)], [(17,64), (29,31), (29,32), (29,182), (29,43)], [(21,297), (21,200), (21,226), (5,210)]]

private def x11_3 : List (List Route) := [[(20,381), (20,385), (5,219), (5,220), (20,382)], [(9,31), (9,15), (9,184), (9,7)], [(28,262), (28,286), (39,35), (28,323)], [(21,385), (21,152), (21,64), (21,150), (20,13)], [(5,297), (9,22), (5,180)], [(17,192), (17,210), (17,286), (17,197), (21,197), (21,226)], [(39,35), (39,81), (39,204), (39,239), (45,74)], [(3,39), (47,315), (47,317), (47,323), (47,316)], [(47,316), (47,318), (47,451), (21,163), (21,89), (47,373), (47,324)], [(21,262), (21,317), (47,452), (47,319), (21,271)], [(21,262), (45,74), (45,48), (45,110), (45,49)], [(47,283), (47,340), (17,240), (17,46), (47,441)], [(31,64), (31,141), (31,192), (31,260), (31,151), (31,396), (31,149)], [(31,64), (47,250), (31,192), (31,141), (31,151), (31,396), (31,149)], [(17,64), (17,282), (17,192), (47,250), (47,441)], [(31,46), (31,35), (31,32), (31,44), (31,149)]]

private def x11_4 : List (List Route) := [[(17,64), (31,35), (31,46), (31,32), (31,44), (31,149)], [(45,47), (45,35), (3,182), (45,140), (45,45)], [(31,47), (31,64), (3,37), (31,108), (31,45)], [(45,48), (25,38), (45,35), (45,46), (45,74)], [(3,35), (3,31), (3,44), (3,189), (25,147)], [(45,64), (45,383), (45,260), (45,72), (45,140), (45,138), (8,190)], [(45,262), (45,64), (45,74), (52,74)], [(45,155), (45,222), (45,274), (45,133), (45,392), (8,191)], [(45,255), (21,115), (21,163), (21,271), (45,77)], [(60,236), (45,78), (45,236), (60,74)], [(45,72), (45,235), (45,73), (32,196), (45,61), (32,195)], [(60,35), (60,46), (45,72), (60,155), (60,45), (60,103)], [(52,72), (52,260), (52,383), (52,140), (52,138), (25,190)], [(21,262), (45,110), (45,48), (45,159), (45,49), (45,95)], [(3,35), (17,64), (3,31), (3,32), (3,44), (3,46)], [(3,48), (45,110), (45,75), (45,64)]]

private def x11_5 : List (List Route) := [[(17,273), (17,315), (17,301), (17,282), (3,52)], [(3,48), (21,314), (3,54), (3,237), (21,258)], [(45,64), (45,255), (45,163), (45,402), (21,258), (45,173)], [(17,64), (17,142), (18,368), (17,201), (17,72), (17,389)], [(45,64), (45,282), (17,110), (45,192)], [(45,35), (45,46), (45,155), (45,45), (45,103), (44,1)], [(45,47), (45,64), (3,192), (45,108), (45,45)], [(45,64), (45,46), (45,107), (52,213)], [(45,64), (3,32), (3,35), (3,192), (3,43), (3,237)], [(3,35), (45,64), (3,44), (3,193), (3,237)], [(45,64), (45,399), (45,222), (45,154), (44,8), (45,167)], [(45,64), (45,399), (45,200), (45,171), (1,21)], [(3,35), (3,49), (3,242), (21,112), (21,96), (3,57)], [(3,35), (3,50), (52,201), (52,212), (3,243), (3,57)], [(3,35), (53,399), (53,357), (3,245), (53,518)], [(60,35), (60,57), (17,201), (17,212), (60,50), (60,243)]]

private def x11_6 : List (List Route) := [[(3,35), (60,35), (3,242), (60,242), (3,194)], [(45,94), (60,133), (45,154), (45,93), (45,107), (45,45), (60,244)], [(5,236), (5,250), (47,175), (5,337), (5,239), (47,210)], [(3,48), (3,69), (5,241)], [(5,277), (17,64), (5,286), (5,239), (5,242)], [(21,262), (5,277), (5,238), (5,288)], [(21,262), (21,316), (3,122)], [(17,340), (17,399), (17,479), (17,276), (17,335), (5,248)], [(31,64), (3,31), (31,192), (31,151), (31,148), (31,395)], [(21,262), (21,90), (21,35), (5,344), (5,251)], [(21,262), (21,64), (3,130)], [(17,64), (17,192), (21,89), (17,395), (17,148), (17,151)], [(21,262), (21,316), (3,132), (21,240)], [(31,31), (31,35), (31,44), (21,64), (31,148)], [(21,200), (21,64), (21,240), (21,90), (18,344), (18,343)], [(5,236), (5,250), (5,337), (5,239), (29,196), (5,244), (5,274)]]

private def x11_7 : List (List Route) := [[(15,48), (31,282), (15,60), (15,65)], [(5,238), (5,275), (5,249), (5,239), (5,338), (2,25)], [(5,262), (5,250), (5,260), (26,124)], [(5,277), (5,238), (5,293), (5,239)], [(5,339), (5,245), (5,308), (5,243), (5,244), (2,26)], [(5,262), (5,318), (20,70), (20,88), (5,265)], [(20,143), (5,270), (5,320), (5,353), (5,267)], [(5,339), (2,26), (5,242), (5,245), (5,308), (5,265)], [(5,262), (5,308), (5,243), (2,26)], [(5,339), (2,26), (5,245), (5,308), (5,243), (5,268)], [(5,270), (2,27), (5,354), (5,269), (5,321)], [(50,466), (50,315), (50,371), (5,351)], [(5,330), (50,315), (50,357), (50,370)], [(50,433), (50,466), (15,414), (50,432), (15,413)], [(21,262), (21,318), (26,70), (26,88), (21,265)], [(5,299), (5,252), (5,308), (5,246), (21,324)]]

private def x11_8 : List (List Route) := [[(5,270), (21,373), (5,339), (5,252), (5,308)], [(31,64), (31,297), (31,255), (31,151)], [(31,64), (5,250), (31,192), (31,395), (31,260), (31,148)], [(17,64), (5,250), (17,192), (17,151), (17,395), (17,148)], [(17,490), (50,466), (50,485), (50,486), (17,516)], [(31,46), (31,35), (31,31), (31,44), (31,148)], [(17,64), (31,35), (31,46), (31,31), (31,44), (31,148)], [(17,110), (17,255), (17,304), (17,276), (31,54)], [(5,262), (5,318), (5,274), (5,260), (3,62)], [(5,277), (5,354), (5,274), (5,142), (5,293)], [(17,277), (17,260), (5,260), (17,288), (17,242)], [(28,262), (3,31), (28,285), (28,267)], [(3,35), (3,31), (3,199), (3,32)], [(3,31), (28,156), (28,246), (28,179), (28,407)], [(17,297), (17,64), (17,176), (17,163)], [(17,262), (17,277), (17,142)]]

private def x11_9 : List (List Route) := [[(28,318), (28,262), (3,77), (28,265), (3,66)], [(5,262), (5,285), (20,31), (5,267)], [(5,262), (5,317), (5,246), (2,29)], [(5,354), (5,317), (5,267), (5,280), (2,30)], [(20,48), (20,69), (21,241)], [(17,262), (17,384), (17,297), (14,127)], [(5,399), (5,316), (5,287), (3,62), (5,284)], [(39,64), (39,91), (39,142)], [(5,287), (5,251), (3,62), (5,246), (5,430)], [(5,297), (5,152), (5,246)], [(3,35), (3,91), (3,31)], [(5,285), (5,299), (5,425), (5,280), (21,250), (5,246)], [(31,64), (17,31), (17,35), (17,192), (17,43), (17,237)], [(17,64), (31,64), (17,192), (17,35), (17,43), (17,240)], [(39,72), (39,35), (31,129), (39,240), (39,202)], [(3,35), (3,31), (3,129), (3,189), (29,33)]]

private def x11_10 : List (List Route) := [[(17,64), (31,35), (17,113), (17,163), (17,240)], [(52,72), (52,35), (52,240), (31,129), (52,202)], [(21,175), (3,69), (21,405), (21,64), (21,246)], [(21,200), (21,240), (21,112), (21,35), (59,20)], [(26,48), (21,165), (21,166), (21,178)], [(5,262), (5,286), (28,35), (5,323)], [(5,262), (5,288), (48,35), (5,326), (5,293), (5,292)], [(17,193), (17,297), (17,222), (17,230), (20,23)], [(17,262), (17,288), (17,326), (17,293), (20,182), (17,292)], [(28,262), (28,318), (3,70), (3,88), (28,265)], [(21,287), (21,251), (20,62), (21,246), (21,430)], [(5,262), (48,91), (48,35), (48,242), (48,86)], [(21,356), (21,501), (21,344), (2,42)], [(21,399), (21,316), (21,287), (20,62), (21,284)], [(50,466), (14,142), (50,340), (50,357)], [(21,259), (3,122), (21,250), (21,287)]]

private def x11_11 : List (List Route) := [[(48,35), (48,91), (48,242), (48,88), (28,246)], [(20,379), (20,129), (20,122), (2,42)], [(14,64), (32,32), (32,35), (32,192), (32,43), (32,237)], [(14,253), (14,273), (14,247), (14,240), (2,40), (2,4)], [(28,262), (39,91), (39,35), (39,242), (39,49)], [(48,376), (39,91), (48,133), (48,91)], [(5,297), (5,285), (5,287), (9,187)], [(39,35), (39,91), (39,31)], [(48,262), (48,91), (28,262), (48,150)], [(60,35), (60,64), (60,103), (60,239), (60,93), (48,376), (60,207)], [(52,64), (52,35), (52,198), (39,34), (52,63), (52,65)], [(17,273), (17,340), (17,479), (17,435), (5,250), (17,336)], [(3,48), (3,110), (3,64), (3,71), (5,307)], [(3,48), (3,74), (3,110), (3,49), (5,251)], [(3,35), (3,132), (3,31), (3,46)], [(17,64), (17,192), (3,31), (17,141), (17,151), (17,396), (17,149)]]

private def x11_12 : List (List Route) := [[(17,64), (17,192), (17,260), (17,141), (17,151), (17,396), (17,149)], [(17,273), (17,315), (17,384), (17,292)], [(3,48), (21,316), (3,132), (3,254)], [(3,64), (3,32), (17,31), (3,46)], [(17,273), (17,142), (17,247)], [(3,35), (3,31), (3,46), (21,72), (3,129)], [(17,142), (17,383), (17,64)], [(5,309), (3,39), (5,318), (5,441), (3,75), (5,372)], [(17,528), (17,479), (2,39), (17,498), (17,505)], [(17,528), (17,479), (17,491), (2,40)], [(3,48), (3,72), (3,110), (5,309)], [(5,318), (5,316), (3,31), (5,451), (3,76), (5,373), (5,324)], [(5,315), (5,446), (5,250), (5,308), (3,32), (5,326)], [(17,529), (17,490), (2,36)], [(17,384), (17,467), (17,436), (2,41)], [(48,177), (48,261), (5,318), (48,325), (48,257)]]

private def x11_13 : List (List Route) := [[(48,315), (48,177), (50,449), (48,256)], [(3,143), (3,256), (3,88), (21,319), (5,319), (3,77)], [(3,48), (48,177), (48,257), (48,264), (48,242)], [(48,352), (5,321), (5,455), (5,320), (48,263)], [(5,456), (50,466), (50,458), (5,376), (50,459)], [(17,418), (17,384), (21,371), (17,514), (17,383)], [(17,529), (17,490), (21,533), (17,479)], [(3,31), (5,277), (5,328), (5,446), (5,308)], [(17,273), (17,177), (17,291)], [(17,490), (21,433), (17,325), (17,401)], [(5,457), (50,466), (5,330), (50,461), (50,462)], [(17,39), (31,64), (17,46)], [(17,64), (5,247), (17,32)], [(17,273), (17,325), (17,479), (17,279)], [(45,35), (45,31), (45,44), (8,64), (45,148)], [(17,490), (17,393), (16,366)]]

private def x11_14 : List (List Route) := [[(21,309), (17,383), (17,290), (17,378)], [(5,433), (31,64), (5,318), (5,451), (31,200), (5,324)], [(5,277), (5,315), (5,326), (5,318), (5,446), (3,32)], [(39,262), (39,64), (3,142), (39,142)], [(17,35), (17,32), (5,316), (17,192), (17,237)], [(5,433), (5,318), (3,31), (3,72), (5,451), (5,324)], [(17,359), (17,467), (17,364), (17,351)], [(17,384), (17,310), (17,467), (17,350), (17,301)], [(3,142), (3,35), (3,192)], [(17,64), (17,32), (17,192), (17,35), (17,43), (17,238)], [(17,315), (17,260), (17,142), (17,301), (17,243)], [(3,142), (39,262), (3,77), (3,145)], [(3,142), (3,35), (3,91)], [(17,142), (17,64), (17,144), (17,384)], [(48,177), (48,110), (48,313)], [(48,262), (3,132), (3,254), (3,77), (3,205), (3,82)]]

private def x11_15 : List (List Route) := [[(3,35), (3,132), (3,238), (21,309), (3,206)], [(3,31), (5,432), (5,446), (5,328)], [(17,490), (17,346), (17,325)], [(34,359), (34,297), (34,298), (34,467)], [(48,177), (48,262), (48,260)], [(17,142), (17,192), (17,35)], [(17,142), (17,290), (17,64), (17,87)], [(17,64), (17,377), (17,69), (17,65)], [(3,35), (3,49), (3,242), (3,91), (60,246)], [(17,192), (53,399), (17,221), (17,144), (17,203), (17,292)], [(48,339), (48,243), (48,242), (48,308), (48,245), (48,244), (5,324)], [(32,47), (17,364), (17,474)], [(3,88), (3,261), (3,49), (39,88), (3,145), (39,264), (3,85)], [(48,262), (3,87), (3,162), (3,86)], [(48,339), (3,49), (48,275), (48,242), (48,308), (48,265)], [(48,277), (48,242), (48,238), (48,239), (48,293)]]

private def x11_16 : List (List Route) := [[(48,315), (48,260), (48,142), (48,301), (48,243)], [(48,315), (48,46), (48,254), (48,242)], [(48,273), (48,142), (48,247), (50,441)], [(50,466), (50,444), (16,444), (16,452), (50,452)], [(48,317), (48,262), (3,88), (48,242)], [(48,315), (48,240), (48,289), (50,452), (48,263)], [(48,262), (48,289), (48,286), (21,235), (48,323)], [(48,315), (48,273), (48,384), (48,292)], [(48,315), (48,262), (48,259)], [(48,315), (48,273), (48,289), (50,461)], [(48,339), (48,243), (48,308), (48,245), (48,268), (48,293), (5,324)], [(40,287), (40,501), (40,344), (45,42), (40,356)], [(39,261), (39,88), (39,49), (3,88), (39,145), (3,264), (39,85)], [(48,339), (39,145), (48,242), (48,308), (48,245), (48,265)], [(48,262), (3,91), (3,35), (3,242), (3,86)], [(3,262), (39,145), (39,77), (39,142)]]

private def x11_17 : List (List Route) := [[(51,490), (51,529), (32,39), (32,52)], [(3,262), (39,74), (39,48), (39,110), (39,49)], [(48,354), (48,317), (48,280), (48,267), (39,74)], [(48,262), (48,317), (48,246), (39,49)], [(48,262), (48,285), (3,88), (48,267)], [(48,273), (48,315), (48,301), (48,282), (32,52)], [(16,445), (5,330), (16,452), (16,470), (16,462), (5,331)], [(31,64), (31,39), (31,31), (3,31)], [(3,35), (3,31), (3,44), (21,64), (3,148)], [(31,64), (31,39), (31,46)], [(31,64), (17,64), (31,39), (31,46)], [(52,262), (52,64), (52,81), (21,24)], [(60,35), (60,81), (60,204), (60,239), (17,182)], [(3,35), (45,64), (3,31), (3,44), (3,46), (3,148)], [(3,35), (17,64), (3,32), (3,44), (3,46), (3,149)], [(3,48), (21,309), (3,238), (3,156), (3,103)]]

private def x11_18 : List (List Route) := [[(45,64), (18,482), (45,400), (45,228), (18,287)], [(3,64), (3,39), (3,46)], [(3,47), (6,330), (3,141)], [(31,273), (31,282), (31,64), (31,192), (45,52)], [(48,490), (48,351), (48,325), (31,169)], [(3,110), (3,64), (6,325), (3,75)], [(17,273), (17,310), (17,479), (17,401), (17,340), (3,39)], [(17,528), (17,489), (17,479), (50,472), (50,543)], [(3,47), (48,364), (48,474)], [(3,48), (3,99), (3,46), (3,109), (17,174), (3,158)], [(39,262), (3,110), (3,48), (3,49), (3,159), (3,95)], [(48,490), (48,346), (48,325)], [(48,315), (48,273), (48,393), (48,479), (17,489)], [(17,489), (50,466), (50,470), (50,468), (50,542)], [(3,48), (48,262), (3,254), (3,111), (3,160)], [(48,490), (48,315), (48,297), (50,466)]]

private def x11_19 : List (List Route) := [[(31,64), (31,39), (31,46), (3,46)], [(17,315), (17,273), (17,393), (17,479), (48,489)], [(18,509), (18,540), (18,525), (18,546), (18,526), (16,366)], [(45,47), (3,200), (45,35), (45,45), (45,53)], [(3,177), (3,64), (3,192), (3,32), (45,40)], [(3,64), (45,35), (3,113), (3,163), (3,240)], [(48,384), (48,310), (48,467), (48,350), (48,301)], [(3,35), (3,192), (3,32), (3,43), (3,238)], [(48,339), (48,313), (48,363), (48,483)], [(3,35), (3,31), (3,208), (3,44), (3,162)], [(48,262), (48,277), (48,301), (48,494)], [(48,262), (48,286), (48,289), (48,492), (48,313)], [(18,449), (18,326), (17,64), (18,506)], [(48,315), (48,479), (48,262)], [(3,35), (60,35), (3,242), (60,242), (60,194)], [(48,262), (3,49), (3,162), (3,114)]]

private def x11_20 : List (List Route) := [[(48,262), (48,315), (48,259), (48,492)], [(3,115), (39,255), (3,163), (3,271), (39,77)], [(48,375), (48,262), (48,339), (48,495), (3,101)], [(16,445), (50,468), (16,470), (16,461), (50,542), (16,458)], [(17,490), (48,302), (17,393), (48,518)], [(48,273), (48,289), (48,315), (48,479), (16,443)], [(5,334), (5,482), (5,337), (31,175), (31,231), (5,341), (5,369)], [(3,64), (3,201), (3,116), (39,289), (3,377)], [(3,212), (3,117), (3,378), (5,273), (3,128)], [(3,201), (3,129), (3,122), (3,379), (25,42)], [(3,132), (3,379), (3,69), (3,120)], [(5,385), (5,277), (5,339), (5,287), (5,286), (5,484), (3,121), (5,345)], [(17,376), (17,274), (17,142), (17,277), (17,293)], [(3,381), (3,132), (3,214), (3,122), (20,76), (3,124)], [(17,385), (17,384), (20,72), (17,392)], [(17,110), (17,46), (17,306), (17,335), (17,242), (17,237), (5,341)]]

private def x11_21 : List (List Route) := [[(17,35), (3,64), (17,129), (17,46)], [(3,132), (3,129), (3,208), (3,136), (3,384), (17,129)], [(17,142), (17,132), (17,91), (17,384), (17,129), (17,148)], [(5,262), (5,482), (5,273), (3,116), (5,337), (5,372)], [(5,277), (5,354), (5,315), (5,337), (5,483)], [(5,262), (26,123), (5,493), (5,373)], [(5,262), (5,277), (5,494), (5,301)], [(5,456), (5,277), (5,310), (5,363)], [(5,262), (48,49), (48,162), (48,114)], [(2,39), (48,48), (48,31), (48,49), (48,109), (48,158)], [(48,64), (48,32), (51,325), (48,46)], [(2,47), (2,39), (5,348), (5,351)], [(3,143), (28,270), (28,320), (28,353), (28,267)], [(5,262), (5,339), (5,375), (5,495), (20,85)], [(5,353), (5,354), (5,339), (5,496), (5,327), (2,45)], [(48,177), (48,64), (2,40), (48,164)]]

private def x11_22 : List (List Route) := [[(48,192), (48,162), (48,64), (48,32), (48,43)], [(48,177), (48,64), (48,192), (48,32), (2,40)], [(14,273), (14,253), (5,376), (14,247)], [(17,385), (17,515), (17,384), (17,419), (48,200)], [(48,177), (48,64), (48,297), (5,351)], [(5,330), (48,64), (48,192), (48,282), (48,141)], [(17,490), (14,315), (14,253)], [(31,64), (31,262), (31,74), (8,142)], [(17,35), (17,31), (17,44), (17,46), (5,358), (17,148)], [(39,72), (39,200), (39,240), (39,90), (33,344), (33,343)], [(17,490), (17,384), (16,368), (17,421)], [(17,381), (17,384), (17,379), (48,404)], [(31,129), (31,379), (31,122), (8,263)], [(31,48), (31,74), (8,262), (31,110), (31,49)], [(52,262), (52,90), (52,35), (33,344), (33,251)], [(5,262), (5,482), (11,376), (5,371)]]

private def x11_23 : List (List Route) := [[(17,35), (5,273), (17,193)], [(39,64), (39,289), (39,142), (8,110)], [(3,64), (25,31), (25,32), (25,182), (25,43)], [(17,35), (3,64), (17,31), (17,44), (17,189)], [(3,381), (3,91), (3,136), (3,69), (3,124), (60,287)], [(17,385), (17,222), (17,193), (53,227)], [(5,262), (48,35), (48,242), (48,156), (48,58)], [(28,339), (3,145), (28,242), (28,245), (28,308), (28,265)], [(5,262), (48,163), (48,35), (48,242), (48,58)], [(5,262), (28,35), (5,286), (5,326)], [(48,192), (48,35), (48,32), (48,43), (48,238)], [(48,115), (48,163), (48,90), (48,242), (28,265)], [(48,64), (48,35), (48,43), (48,240), (48,163)], [(48,64), (48,192), (14,46), (48,92), (48,240), (48,51)], [(48,192), (48,210), (20,59), (48,286)], [(48,64), (48,297), (48,255), (48,151)]]

private def x11_24 : List (List Route) := [[(48,297), (48,200), (48,226), (20,59)], [(48,297), (48,400), (30,245), (48,282)], [(39,91), (48,156), (48,165), (48,179), (48,409), (48,280)], [(3,262), (3,64), (3,142), (39,142)], [(3,142), (3,383), (3,64)], [(17,35), (3,64), (17,32), (17,44), (17,149)], [(17,47), (17,315), (17,238), (17,243)], [(3,142), (3,132), (3,91), (3,384), (3,129), (3,148)], [(3,142), (3,132), (3,144), (3,384), (3,140), (3,149)], [(8,262), (8,64), (3,129)], [(5,371), (5,507), (3,64), (3,72), (5,358), (5,369)], [(5,449), (3,141), (5,506), (5,326)], [(5,509), (5,371), (3,64), (3,72), (5,465), (5,372), (5,373)], [(17,490), (17,467), (2,39), (17,474)], [(17,315), (17,467), (17,310), (17,384), (17,350), (17,313)], [(5,375), (5,513), (5,373), (3,158)]]

private def x11_25 : List (List Route) := [[(48,177), (48,47), (48,336), (48,238)], [(3,142), (3,264), (3,143), (3,81), (39,263), (3,159)], [(48,177), (48,336), (48,291)], [(48,177), (48,110), (48,254), (48,335)], [(48,177), (48,110), (2,39), (48,273)], [(17,490), (17,529), (2,39), (2,52)], [(3,143), (3,394), (48,271), (3,160)], [(48,177), (48,297), (5,376), (48,240)], [(48,297), (48,300), (3,133), (48,328), (48,296), (48,298)], [(34,359), (34,297), (34,500), (34,298)], [(48,177), (48,297), (48,260), (48,255)], [(48,297), (48,177), (5,330), (48,279)], [(8,64), (8,289), (8,91), (5,343)], [(8,262), (8,64), (5,340)], [(40,371), (39,289), (39,64), (39,142), (39,72)], [(5,449), (3,64), (5,326), (5,506)]]

private def x11_26 : List (List Route) := [[(17,35), (17,142), (17,144)], [(8,64), (8,147), (8,384), (17,186)], [(48,277), (48,110), (48,46), (48,249), (48,242)], [(3,91), (3,162), (3,264), (3,146), (48,246)], [(48,249), (48,259), (48,242), (48,238), (48,288)], [(48,299), (48,300), (48,328), (48,287), (1,6)], [(48,247), (48,255), (48,259)], [(48,273), (48,247), (48,240), (2,39)], [(48,240), (48,286), (48,152), (48,242)], [(48,297), (48,152), (48,246)], [(48,273), (48,152), (48,282), (48,286), (48,255)], [(40,316), (40,318), (40,451), (3,163), (3,89), (40,373), (40,324)], [(48,339), (48,270), (39,142), (48,308), (48,252)], [(40,259), (40,250), (40,287), (40,246), (3,150)], [(48,285), (48,299), (48,425), (48,280), (3,89), (48,246)], [(48,273), (48,297), (16,441), (48,322), (48,278)]]

private def x11_27 : List (List Route) := [[(31,64), (31,201), (31,116), (8,289), (31,377)], [(31,48), (31,64), (31,110), (31,71), (33,307)], [(3,64), (3,192), (18,250), (3,151), (3,148), (3,395)], [(31,48), (31,69), (8,262)], [(3,64), (18,175), (3,398), (3,150)], [(3,385), (3,155), (3,156), (3,168), (18,287)], [(31,64), (31,142), (33,368), (31,72), (31,201), (31,389)], [(3,64), (3,282), (31,110), (3,192)], [(3,177), (17,110), (3,64), (3,192), (3,401)], [(17,489), (48,310), (48,479), (48,401)], [(3,64), (3,255), (3,163), (39,258), (3,402), (3,173)], [(3,64), (3,141), (3,192), (3,260), (3,151), (3,149), (3,396)], [(34,385), (34,277), (34,339), (34,342), (34,483), (34,336), (34,335)], [(3,159), (3,162), (3,208), (3,403), (3,172), (3,160)], [(48,359), (48,297), (48,500), (48,298)], [(48,340), (48,297), (48,479), (48,276), (48,335)]]

private def x11_28 : List (List Route) := [[(17,489), (48,479), (48,297), (48,279)], [(48,297), (48,499), (48,355), (48,298), (48,360)], [(18,530), (18,513), (16,332), (18,493), (18,492)], [(48,297), (48,362), (48,479), (48,276)], [(3,64), (3,404), (3,175), (3,163), (10,357)], [(31,253), (3,177), (3,64), (3,297)], [(48,297), (48,277), (48,299), (48,259), (48,484), (48,345)], [(48,340), (16,443), (48,478)], [(11,277), (11,260), (11,288), (9,47), (11,242)], [(20,126), (12,417), (20,124), (20,382), (20,133), (12,429)], [(20,213), (20,380), (20,222), (20,216), (20,215), (13,4), (13,1)], [(20,380), (20,419), (20,382), (20,386), (12,416), (12,428)], [(20,386), (20,125), (20,120), (20,140), (20,134), (9,45)], [(11,262), (11,260), (11,274), (11,318), (5,392)], [(9,35), (9,69), (9,32), (9,199)], [(20,213), (20,121), (20,380), (9,72), (20,124), (20,81)]]

private def x11_29 : List (List Route) := [[(20,380), (14,259), (14,247), (14,46), (14,240)], [(28,262), (28,288), (28,326), (29,182), (28,293), (28,292)], [(5,385), (9,35), (5,405), (5,411)], [(57,193), (57,204), (57,293), (57,206), (5,408)], [(5,412), (59,31), (59,182), (5,406), (5,425), (5,408)], [(57,35), (17,102), (17,197), (17,242), (57,268)], [(39,72), (39,35), (39,260), (39,80), (8,38), (39,203)], [(34,412), (29,31), (29,182), (34,406), (34,425), (34,408)], [(52,48), (8,38), (52,35), (52,46), (52,74)], [(20,213), (55,38), (20,380), (20,129), (20,124), (20,121)], [(32,35), (14,64), (32,31), (32,44), (32,46)], [(39,35), (39,47), (25,182), (39,140), (39,45)], [(39,386), (39,125), (39,140), (39,120), (39,134), (52,45)], [(60,222), (60,399), (60,154), (29,23), (60,167)], [(52,48), (52,120), (52,35), (39,34)], [(52,35), (52,47), (52,140), (25,182), (52,45)]]

private def x11_30 : List (List Route) := [[(52,213), (52,129), (52,380), (31,235), (52,124), (52,120), (31,72)], [(52,213), (25,38), (52,129), (52,380), (52,124), (52,121)], [(39,72), (39,235), (39,73), (58,196), (39,61), (58,195)], [(52,222), (52,274), (52,140), (52,133), (52,392), (8,191)], [(52,386), (52,125), (52,120), (52,140), (52,134), (39,45)], [(3,192), (60,124), (60,133), (60,125), (60,382), (3,286)], [(52,201), (52,213), (52,379), (52,208), (52,214), (1,68)], [(28,239), (28,274), (28,250), (28,337), (15,196), (28,236), (28,244)], [(2,73), (2,72), (2,235), (15,196), (2,61), (15,195)], [(14,273), (14,47), (14,247), (14,235), (2,73)], [(9,213), (9,125), (9,382), (9,133), (53,286), (53,192)], [(57,35), (52,124), (57,103), (57,64), (57,93), (57,207)], [(17,35), (17,91), (17,242), (17,88), (57,246)], [(17,381), (17,91), (17,136), (17,69), (17,124), (57,287)], [(52,35), (52,91), (52,242), (8,246), (52,49)], [(28,193), (28,293), (28,204), (28,206), (34,408)]]

private def x11_31 : List (List Route) := [[(57,47), (57,64), (8,192), (57,45), (57,108)], [(57,35), (57,46), (31,72), (57,155), (57,45), (57,103)], [(52,35), (52,78), (52,133), (8,242), (52,244), (8,51)], [(28,236), (28,250), (38,175), (28,337), (28,239), (38,210)], [(14,273), (14,47), (14,247), (14,260), (14,235), (2,73)], [(28,222), (28,274), (28,155), (28,133), (28,392), (3,195)], [(28,35), (20,74), (28,204), (28,239), (28,81)], [(57,175), (52,69), (57,405), (57,64), (57,246)], [(60,192), (27,399), (60,144), (60,221), (60,203), (60,292)], [(57,222), (57,399), (57,154), (25,23), (57,167)], [(52,381), (52,91), (52,136), (52,124), (52,69), (8,287)], [(52,213), (52,125), (8,192), (52,133), (52,382), (8,286)], [(3,201), (11,384), (11,262), (11,297), (11,326)], [(5,384), (9,201), (5,262), (5,297), (5,326)], [(28,262), (28,308), (28,243), (3,145)], [(40,297), (20,48), (40,287)]]

private def x11_32 : List (List Route) := [[(29,48), (34,297), (34,287)], [(32,192), (20,48), (32,182), (32,185)], [(34,262), (5,399), (34,297), (34,384)], [(34,385), (5,430), (34,405), (34,411)], [(17,262), (52,145), (52,77), (52,142)], [(40,262), (5,262), (40,297), (40,384)], [(32,64), (32,32), (32,35), (32,181)], [(28,262), (28,35), (48,242), (48,51)], [(60,175), (60,166), (28,163), (60,64), (60,405)], [(39,35), (39,31), (39,199), (39,32)], [(39,48), (39,120), (39,35), (52,34)], [(34,384), (5,433), (34,262), (34,326)], [(40,482), (40,358), (40,259), (3,192)], [(34,384), (34,482), (5,433), (34,326)], [(17,490), (17,351), (17,325), (32,39)], [(39,142), (39,201), (39,64), (39,72), (40,316), (39,86)]]

private def x11_33 : List (List Route) := [[(34,277), (34,326), (34,315), (34,446), (34,318), (17,350)], [(40,316), (40,399), (40,287), (3,163), (40,284)], [(34,262), (34,288), (34,326), (34,293), (3,203), (34,292)], [(34,277), (34,273), (34,479), (34,297), (34,340)], [(17,325), (34,277), (34,247)], [(34,399), (3,208), (3,264), (3,205)], [(34,277), (34,297), (34,260), (34,281)], [(34,230), (34,297), (34,222), (34,192), (3,204)], [(48,273), (48,110), (48,247), (48,240), (2,151)], [(48,273), (48,240), (48,247), (2,39), (2,151)], [(48,286), (48,240), (48,242), (48,152), (32,16)], [(34,249), (34,259), (34,242), (34,238), (34,288)], [(48,273), (16,240), (48,286), (48,276), (48,282)], [(53,262), (18,262), (53,297), (53,384)], [(24,193), (24,297), (24,222), (24,230), (8,150)], [(46,48), (60,165), (60,166), (60,178)]]

private def x11_34 : List (List Route) := [[(39,48), (39,69), (40,241)], [(32,36), (16,371), (16,309), (16,316), (32,32)], [(24,297), (24,285), (24,287), (17,187)], [(39,253), (3,163), (3,200), (39,75), (3,296), (3,210)], [(3,192), (3,163), (3,297), (3,208), (39,62), (3,211)], [(34,277), (34,249), (34,46), (34,242)], [(34,385), (34,155), (34,156), (34,168)], [(16,445), (48,478), (48,273), (16,283)], [(56,48), (3,212), (3,198)], [(3,201), (3,214), (3,379), (3,213), (3,208), (56,68)], [(17,376), (9,91), (17,133), (17,91), (17,144)], [(17,388), (17,381), (17,382), (0,1), (0,8)], [(11,262), (11,384), (11,376), (11,482), (5,358)], [(5,482), (5,384), (5,376), (2,153)], [(40,482), (40,357), (5,384)], [(5,262), (5,484), (5,326), (34,358)]]

private def x11_35 : List (List Route) := [[(28,339), (3,145), (28,245), (28,308), (28,243), (28,268)], [(5,262), (5,484), (5,326), (2,98)], [(34,432), (34,446), (5,354), (34,316), (34,328)], [(28,35), (48,197), (48,102), (48,242), (28,268)], [(48,192), (2,64), (48,240), (48,35), (48,43)], [(57,35), (8,64), (57,32), (57,44), (57,46)], [(8,200), (8,240), (8,112), (8,35), (3,208)], [(8,115), (8,90), (8,163), (8,242), (52,265)], [(52,91), (52,35), (52,242), (8,246), (52,86)], [(3,214), (3,382), (0,8), (3,91), (3,217), (0,2)], [(28,339), (28,242), (28,245), (28,308), (28,243), (28,244), (3,145)], [(46,48), (9,212), (9,198)], [(28,35), (28,156), (28,242), (28,58), (2,105)], [(28,133), (3,91), (28,376), (28,91), (28,144)], [(48,35), (28,35), (48,49), (48,242), (28,244)], [(48,192), (28,124), (28,133), (28,382), (28,125), (48,286)]]

private def x11_36 : List (List Route) := [[(40,286), (40,277), (39,46), (40,242), (40,239)], [(8,399), (8,200), (8,171), (3,91)], [(3,385), (3,222), (3,193), (40,227)], [(40,371), (40,507), (39,64), (39,72), (40,358), (40,369)], [(34,449), (17,351), (34,506), (34,372)], [(34,262), (34,277), (34,301), (34,494)], [(8,297), (8,64), (8,152), (8,150)], [(8,175), (8,405), (8,246), (7,10)], [(40,371), (40,509), (39,64), (39,72), (40,465), (40,372), (40,373)], [(8,385), (8,152), (8,64), (8,150), (7,13)], [(48,249), (48,46), (2,171), (48,277)], [(48,273), (48,247), (48,237), (2,169)], [(34,385), (34,399), (34,410), (34,396), (39,86), (39,70)], [(34,385), (34,273), (34,281), (2,112)], [(34,385), (34,192), (22,214), (34,230), (22,91), (34,227)], [(40,259), (40,250), (40,287), (40,246), (25,19)]]

private def x11_37 : List (List Route) := [[(34,515), (34,384), (34,385), (34,419), (31,72)], [(34,376), (34,337), (34,315), (34,483)], [(3,297), (3,192), (3,163), (3,208), (3,232), (34,392)], [(34,376), (34,274), (34,142), (34,293)], [(3,297), (3,193), (3,222), (3,230), (30,197)], [(48,340), (48,479), (48,303), (48,276), (16,240), (48,286)], [(39,253), (3,404), (3,163), (3,200), (3,233), (39,75)], [(17,348), (34,277), (34,249), (34,446), (34,250), (34,308)], [(34,376), (34,274), (34,142), (34,277), (34,293)], [(34,388), (34,381), (34,382), (44,1), (44,8)], [(34,339), (34,308), (34,242), (34,243), (34,245), (34,244), (17,86)], [(34,35), (24,385), (34,242), (34,58)], [(34,110), (34,277), (16,171), (34,249), (34,46)], [(34,385), (34,155), (34,156), (48,287), (34,168)], [(48,340), (48,273), (32,39), (48,435), (48,479), (48,333)], [(46,381), (46,132), (46,214), (46,122), (3,163), (46,124)]]

private def x11_38 : List (List Route) := [[(3,110), (3,46), (3,306), (3,335), (3,242), (3,237), (18,341)], [(3,47), (3,306), (3,237), (3,243), (3,336), (17,137)], [(3,238), (3,249), (22,415), (22,426), (3,338), (3,239), (3,237)], [(6,525), (6,479), (6,506), (8,426), (6,483), (6,500)], [(18,334), (18,482), (18,337), (45,175), (45,231), (18,341), (18,369)], [(3,247), (3,273), (45,110), (45,39), (45,151), (45,108)], [(3,240), (3,152), (3,286), (3,242), (18,167)], [(18,385), (18,273), (18,281), (3,239)], [(18,399), (24,222), (18,155), (18,154), (18,167)], [(3,339), (22,218), (3,242), (3,243), (3,245), (3,252), (3,308), (22,224), (3,244)], [(33,357), (33,466), (33,367), (3,110)], [(3,253), (3,142), (3,304), (5,442), (3,262)], [(3,273), (3,142), (3,247)], [(3,47), (3,273), (3,305), (5,441)], [(3,315), (3,46), (3,254), (3,242)], [(3,47), (3,315), (3,238), (3,243)]]

private def x11_39 : List (List Route) := [[(3,142), (3,253), (5,443), (3,304), (3,279)], [(3,142), (3,273), (5,441), (3,305)], [(3,142), (5,445), (3,253), (3,304), (3,279)], [(17,359), (3,310), (17,437), (17,498)], [(17,490), (17,474), (17,491), (51,552), (17,498), (51,537)], [(17,310), (17,273), (17,491), (3,311)], [(34,467), (34,435), (34,439), (34,437), (3,110)], [(3,315), (3,255), (5,452), (3,261), (3,256)], [(17,489), (48,445), (17,436), (17,437)], [(48,449), (48,177), (34,340), (48,312), (48,313)], [(17,490), (17,491), (51,552), (51,537), (51,538), (17,536)], [(48,317), (3,256), (3,313), (3,254), (3,257)], [(18,457), (48,315), (18,525), (18,528)], [(3,254), (3,275), (3,238), (3,249), (3,338), (3,239), (0,25)], [(17,490), (17,359), (3,310), (17,346)], [(34,359), (34,467), (34,364), (34,351)]]

private def x11_40 : List (List Route) := [[(48,315), (48,449), (48,325), (3,313)], [(18,549), (18,525), (16,367), (18,528)], [(3,273), (3,238), (3,247), (17,39)], [(18,449), (17,141), (18,506), (18,326)], [(18,525), (16,332), (18,482), (18,479), (18,483)], [(1,48), (1,65), (18,247), (18,235), (1,60)], [(3,315), (5,452), (3,289), (3,240), (3,263), (3,258)], [(3,142), (3,177), (3,301), (5,449)], [(3,142), (3,346), (3,311), (5,448), (3,291), (3,266)], [(3,315), (3,260), (3,142), (3,301), (3,243)], [(3,177), (3,142), (3,313), (3,264)], [(3,277), (3,238), (3,242), (3,239), (3,293)], [(3,348), (48,277), (48,249), (48,250), (48,446), (48,308)], [(3,177), (3,261), (48,318), (3,325), (3,257)], [(48,315), (3,325), (48,250), (48,326)], [(48,317), (48,449), (48,316), (48,323), (34,174)]]

private def x11_41 : List (List Route) := [[(48,315), (48,446), (48,326), (48,318), (3,350)], [(48,315), (48,449), (48,316), (48,323), (34,92), (48,431)], [(3,262), (3,317), (40,452), (40,319), (3,271)], [(46,48), (3,177), (3,257), (3,264), (3,242)], [(16,445), (51,529), (51,544), (51,536), (51,535)], [(16,445), (48,315), (48,329), (48,459), (48,322)], [(3,304), (45,54), (3,279), (3,253), (3,240)], [(3,273), (3,177), (3,110), (34,467)], [(34,467), (17,273), (34,310), (34,313)], [(17,310), (17,489), (48,448), (48,510), (17,273)], [(3,110), (3,255), (3,304), (3,276), (45,54)], [(3,273), (48,467), (48,310), (48,325)], [(34,359), (34,467), (34,351)], [(48,359), (48,315), (3,310), (48,512)], [(3,177), (3,110), (3,254), (3,335)], [(3,177), (3,47), (3,238), (3,336)]]

private def x11_42 : List (List Route) := [[(48,315), (48,449), (3,351), (48,511)], [(18,529), (18,548), (18,525), (16,367), (18,527)], [(18,525), (18,479), (18,506), (22,426), (18,483), (18,500)], [(18,449), (34,453), (18,476)], [(3,355), (3,283), (3,296), (10,520), (3,271)], [(48,449), (3,351), (48,506), (48,372)], [(48,315), (48,449), (34,110), (48,357), (48,371), (48,508)], [(48,315), (48,486), (16,444), (48,432), (48,367)], [(3,315), (3,262), (3,260)], [(3,315), (3,289), (3,258), (5,442), (3,279), (5,462)], [(3,142), (3,177), (3,290), (5,449), (3,273)], [(3,315), (3,289), (3,273), (5,461)], [(3,315), (3,262), (3,255), (40,442)], [(3,142), (3,291), (5,448), (3,273), (3,311)], [(3,273), (3,315), (3,384), (3,292)], [(3,315), (3,264), (3,177), (3,257)]]

private def x11_43 : List (List Route) := [[(34,177), (34,273), (34,291)], [(3,376), (3,274), (3,142), (3,293)], [(3,348), (48,177), (48,340), (48,304), (48,441)], [(18,457), (48,449), (48,283), (48,328)], [(18,359), (18,297), (18,298), (18,467)], [(18,456), (48,449), (48,432), (48,283), (48,328)], [(34,393), (34,384), (3,142), (34,512), (34,418)], [(48,277), (48,250), (48,328), (48,446), (48,308), (18,365)], [(48,340), (48,283), (49,325), (48,441)], [(48,467), (48,340), (48,310), (3,273)], [(3,297), (3,177), (3,255), (3,260)], [(34,177), (34,47), (34,336), (34,238)], [(18,359), (18,297), (18,298), (18,500)], [(18,529), (18,490), (16,332)], [(17,348), (34,315), (34,305), (34,441)], [(3,262), (34,384), (34,391), (34,383), (34,396)]]

private def x11_44 : List (List Route) := [[(34,273), (34,247), (34,238)], [(34,192), (34,260), (34,141), (34,151), (34,396), (34,149)], [(48,340), (48,283), (16,46), (16,240), (48,441)], [(3,262), (46,132), (46,35), (46,238), (46,206)], [(34,192), (34,35), (34,32), (34,43), (34,238)], [(18,230), (18,297), (18,222), (18,192), (22,23)], [(16,445), (16,315), (48,444)], [(34,393), (3,289), (34,418), (34,384), (34,514), (34,383)], [(34,315), (34,273), (34,479), (34,384)], [(34,315), (34,273), (34,384), (34,292)], [(3,262), (3,326), (34,203), (3,293), (3,288), (3,292)], [(3,262), (40,445), (3,289), (3,296), (3,323)], [(34,273), (34,247), (34,110), (16,169)], [(34,192), (34,260), (34,141), (48,250), (34,151), (34,396), (34,149)], [(46,48), (3,262), (46,254), (46,132)], [(46,132), (46,376), (46,223), (46,133), (3,296)]]

private def x11_45 : List (List Route) := [[(34,47), (34,315), (34,243), (34,238)], [(34,35), (34,32), (34,44), (34,46), (34,149)], [(33,315), (33,371), (33,357), (3,333), (33,464), (3,478), (33,508)], [(3,273), (3,340), (3,435), (3,479), (18,250), (3,336)], [(3,385), (3,337), (18,337), (3,277), (3,339), (3,336), (3,483)], [(3,262), (3,478), (3,315), (5,469)], [(3,273), (3,315), (33,443), (3,478)], [(3,273), (3,315), (3,479), (3,262)], [(43,466), (33,283), (33,253)], [(3,315), (3,332), (3,289), (5,471), (5,470), (3,488)], [(3,393), (3,273), (3,315), (3,479), (5,468)], [(3,262), (3,315), (3,276), (3,487), (5,469)], [(3,315), (3,273), (3,393), (3,479), (34,489)], [(3,489), (3,310), (17,310), (17,489)], [(3,315), (3,262), (3,276), (5,471), (3,488)], [(3,490), (3,359), (17,310), (3,346)]]

private def x11_46 : List (List Route) := [[(3,489), (34,310), (34,479), (34,401)], [(3,490), (3,315), (3,335)], [(3,348), (3,313), (3,489), (16,340), (3,351)], [(18,457), (18,529), (16,340)], [(3,490), (3,338), (0,39)], [(3,315), (3,467), (3,310), (3,384), (3,350), (3,313)], [(18,456), (18,483), (16,273), (18,467)], [(3,479), (3,340), (3,276), (3,303), (3,286), (18,103)], [(3,262), (3,355), (3,315), (5,477), (3,492)], [(3,490), (3,315), (3,297), (5,466)], [(3,262), (3,286), (3,289), (3,492), (3,313)], [(3,490), (3,351), (3,325), (46,39)], [(46,48), (46,99), (46,46), (46,109), (46,158), (3,349)], [(16,273), (3,349), (3,374), (3,351)], [(46,177), (3,351), (46,64)], [(46,48), (3,262), (46,254), (46,111), (46,160)]]

private def x11_47 : List (List Route) := [[(18,457), (18,529), (16,315)], [(16,273), (16,253), (3,376), (16,247)], [(3,355), (3,357), (3,497), (10,466)], [(3,359), (17,310), (3,437), (3,498)], [(3,479), (3,340), (3,297), (3,276), (3,335)], [(18,529), (18,490), (16,333), (18,483)], [(3,297), (3,499), (3,355), (3,298), (3,360)], [(18,490), (16,315), (16,253)], [(3,297), (3,362), (3,479), (3,276)], [(3,262), (46,48), (46,238), (46,156), (46,103)], [(46,32), (46,64), (3,348), (46,39), (46,46)], [(8,309), (3,383), (3,379), (3,378)], [(3,381), (3,384), (3,380), (9,427)], [(17,132), (17,376), (17,223), (17,133), (34,296)], [(40,433), (40,466), (9,414), (40,432), (9,413)], [(5,525), (5,479), (5,482), (5,483), (9,393)]]

private def x11_48 : List (List Route) := [[(5,530), (5,513), (2,332), (5,493), (5,492)], [(28,270), (28,354), (28,269), (28,295), (28,321), (3,264), (3,421)], [(34,297), (34,282), (34,432), (34,400), (5,493)], [(5,531), (5,484), (40,289), (5,493), (5,492)], [(5,456), (34,449), (34,432), (34,283), (34,328)], [(2,247), (2,47), (48,172), (2,273)], [(5,457), (2,47), (5,490), (2,273)], [(3,381), (3,394), (3,387), (2,236), (2,334)], [(2,247), (2,47), (17,376), (2,273), (2,235)], [(3,381), (3,376), (3,382), (0,59), (0,116)], [(40,466), (8,142), (40,357), (40,340)], [(5,509), (5,479), (40,303), (5,486)], [(5,509), (34,262), (5,479), (5,484)], [(8,253), (8,273), (8,247), (8,240), (5,497), (5,501)], [(5,525), (5,467), (5,505), (14,25)], [(17,490), (17,385), (16,250), (16,369)]]

private def x11_49 : List (List Route) := [[(34,411), (48,176), (34,177), (34,175), (48,175), (34,226)], [(8,315), (8,240), (8,289), (10,452), (8,263)], [(8,262), (8,240), (8,283), (33,442)], [(8,262), (8,316), (3,384), (8,240)], [(8,262), (8,317), (8,242), (58,88)], [(17,143), (17,256), (17,88), (8,319), (18,319), (17,77)], [(17,143), (30,270), (30,320), (30,353), (30,267)], [(8,273), (8,240), (8,247), (40,152), (40,441)], [(40,303), (40,276), (8,240), (40,286), (40,466)], [(8,240), (8,286), (8,152), (8,242), (17,187)], [(40,262), (3,381), (40,289), (40,323)], [(2,240), (34,273), (34,286), (34,276), (34,282)], [(2,247), (2,47), (2,273), (17,385), (2,237)], [(48,282), (16,46), (48,226), (48,171), (48,151)], [(40,286), (40,240), (40,152), (40,242), (17,187)], [(8,262), (8,316), (3,384), (8,273)]]

private def x11_50 : List (List Route) := [[(40,433), (8,289), (40,367), (40,485), (8,142), (40,462)], [(34,490), (34,262), (34,325), (5,507)], [(34,490), (34,262), (34,325), (34,297), (5,509)], [(3,393), (3,262), (40,452), (40,322), (3,402), (3,264)], [(34,297), (34,325), (34,262), (3,383)], [(34,340), (34,297), (34,479), (34,276), (34,335)], [(3,394), (34,402), (3,264), (3,384), (3,403)], [(34,177), (34,297), (34,260), (34,255)], [(34,297), (34,192), (34,232), (34,163), (34,208), (3,392)], [(34,177), (2,110), (34,110)], [(16,247), (2,247), (16,304), (16,340), (16,306), (16,441)], [(34,411), (2,247), (34,177), (34,232), (34,173), (2,248)], [(34,177), (16,247), (16,273), (34,115), (34,211)], [(8,262), (8,152), (8,142)], [(40,371), (25,36), (40,309), (40,316), (25,32)], [(40,371), (40,262), (3,297), (40,487), (40,273)]]

private def x11_51 : List (List Route) := [[(34,192), (2,250), (34,64), (34,395), (34,260), (34,148)], [(16,247), (16,273), (16,110), (34,151)], [(8,262), (8,286), (8,289), (18,115), (8,323)], [(3,297), (34,264), (3,411), (3,402), (3,403)], [(34,162), (34,208), (34,172), (34,403), (34,159), (34,160)], [(16,304), (16,276), (34,110), (34,114), (34,111), (34,172)], [(2,309), (28,238), (28,156), (28,103)], [(40,297), (40,300), (9,386), (40,296), (40,328)], [(2,253), (2,142), (2,304), (4,442), (2,262)], [(2,309), (2,259), (2,236), (9,386), (9,378)], [(9,386), (9,419), (9,382), (9,380), (22,416), (22,428)], [(8,250), (8,287), (8,240), (8,246), (56,19), (8,241), (56,18)], [(3,415), (28,238), (28,249), (3,426), (28,239), (28,338), (28,237)], [(2,309), (2,258), (2,332), (11,482), (11,478), (11,481)], [(28,238), (28,275), (28,249), (28,254), (28,239), (28,338), (40,323)], [(2,309), (2,255), (2,262), (28,239), (28,56)]]

private def x11_52 : List (List Route) := [[(2,273), (2,47), (2,247), (9,380), (2,260), (2,235)], [(27,399), (27,155), (56,23), (27,154), (27,227), (27,167)], [(34,297), (34,163), (34,226), (34,200), (7,59)], [(40,357), (40,315), (40,486), (8,110), (40,370)], [(5,482), (40,262), (40,297), (40,514)], [(40,273), (40,152), (40,282), (40,286), (40,255)], [(5,466), (8,283), (8,253)], [(34,262), (34,297), (8,46)], [(34,262), (34,152), (34,142)], [(40,315), (11,490), (40,371), (40,357)], [(2,304), (48,54), (2,279), (2,253), (2,240)], [(40,262), (40,289), (40,286), (2,235), (40,323)], [(2,304), (2,255), (2,276), (48,54)], [(34,315), (34,262), (34,259)], [(34,262), (34,192), (34,91), (8,259)], [(16,247), (16,110), (16,273), (34,151), (16,237)]]

private def x11_53 : List (List Route) := [[(34,315), (34,262), (34,260)], [(40,399), (40,200), (40,171), (25,21)], [(34,340), (34,399), (34,479), (34,276), (34,335), (2,272)], [(16,449), (51,474), (16,445), (16,475)], [(40,262), (40,316), (34,384), (40,240)], [(8,297), (34,384), (34,380), (34,381)], [(34,384), (34,381), (34,380), (3,404)], [(34,315), (34,46), (34,254), (34,242)], [(34,35), (34,31), (34,44), (34,46), (34,148)], [(16,315), (16,445), (48,340), (48,486)], [(40,357), (8,315), (8,478), (40,370), (40,461), (40,485)], [(5,509), (5,524), (5,525), (8,370), (5,546)], [(5,509), (5,540), (5,525), (5,546), (5,526), (2,366)], [(8,332), (8,273), (25,40), (8,478), (8,367), (25,25), (8,302)], [(8,262), (8,478), (8,370), (3,384)], [(3,490), (3,384), (2,368), (3,421)]]

private def x11_54 : List (List Route) := [[(3,490), (34,297), (34,279)], [(3,515), (3,384), (3,385), (3,419), (0,72)], [(2,247), (16,247), (2,340), (2,306), (2,305), (2,441)], [(3,490), (3,385), (2,250), (2,369)], [(8,273), (8,315), (40,443), (8,479)], [(5,466), (8,315), (8,487)], [(3,384), (8,371), (8,487), (8,273)], [(8,262), (8,315), (8,286), (8,492)], [(40,445), (8,478), (8,273), (40,283)], [(36,466), (40,315), (40,487)], [(8,303), (8,276), (40,240), (8,286), (8,466)], [(40,262), (40,283), (2,442)], [(16,46), (16,39), (0,31)], [(8,273), (8,289), (8,315), (8,479), (40,443)], [(5,466), (8,262), (8,315), (8,487)], [(3,490), (3,262), (3,297), (8,371)]]

private def x11_55 : List (List Route) := [[(34,177), (34,297), (34,64), (0,110)], [(16,247), (16,47), (16,273), (16,110), (3,349)], [(36,531), (36,484), (8,289), (36,493), (36,492)], [(40,315), (40,371), (8,478), (40,508), (40,357), (8,333), (40,464)], [(40,262), (5,525), (40,289), (5,546), (40,357), (40,521)], [(40,355), (40,357), (40,497), (36,466)], [(40,315), (40,314), (40,323), (8,273), (40,458), (8,478), (40,431)], [(40,262), (2,309), (40,289), (2,443), (40,400), (40,431)], [(40,262), (40,315), (40,276), (40,487), (42,469)], [(34,273), (34,289), (34,315), (34,479), (2,443)], [(2,445), (34,315), (34,329), (34,459), (34,322)], [(40,283), (40,279), (40,296), (40,400), (8,478)], [(34,297), (34,302), (34,303), (34,329), (34,301), (8,334), (8,481)], [(40,262), (2,309), (40,289), (2,443), (40,296), (40,323)], [(34,273), (34,297), (2,441), (34,322), (34,278)], [(0,253), (40,404), (40,200), (0,75), (40,163), (40,231)]]

private def x11_56 : List (List Route) := [[(49,348), (2,305), (2,315), (2,441)], [(2,309), (0,39), (0,75), (2,441), (2,318), (2,369)], [(8,340), (8,276), (8,479), (8,303), (40,240), (8,286)], [(8,482), (40,64), (40,400), (40,228), (8,287)], [(2,445), (2,315), (5,538), (5,541)], [(2,359), (2,445), (35,447), (2,311)], [(3,262), (40,315), (40,317), (3,517), (40,323), (40,450)], [(40,262), (40,355), (40,315), (40,492), (42,477)], [(40,355), (40,283), (40,296), (40,271), (27,56)], [(40,262), (2,445), (40,289), (40,296), (40,323)], [(0,253), (40,163), (40,200), (0,75), (40,296), (40,210)], [(2,371), (2,309), (34,303), (34,273), (2,441), (2,316)], [(0,253), (40,64), (40,404), (40,175), (40,163)], [(8,433), (3,325), (3,262), (3,297)], [(34,177), (34,273), (34,110)], [(34,192), (34,141), (34,401), (34,162), (34,151)]]

private def x11_57 : List (List Route) := [[(16,247), (34,110), (16,273), (34,39), (34,151)], [(3,262), (34,383), (34,379), (34,378)], [(43,482), (3,262), (3,289), (3,514)], [(3,262), (43,525), (3,289), (43,546), (3,357), (3,521)], [(3,490), (3,262), (3,325), (3,297), (36,509)], [(34,177), (34,273), (34,110), (3,467)], [(3,490), (34,177), (34,141), (34,192)], [(18,457), (18,490), (16,273), (16,46)], [(34,177), (3,467), (34,31), (34,192)], [(41,490), (8,302), (41,393), (8,518)], [(36,509), (36,524), (36,525), (8,289), (36,546)], [(18,456), (34,445), (34,315)], [(3,262), (40,445), (40,371), (3,522), (3,440)], [(40,262), (40,371), (40,487), (46,238), (40,332), (46,55)], [(46,48), (40,314), (46,54), (46,237), (40,258)], [(34,273), (34,315), (18,330), (34,301)]]

private def x11_58 : List (List Route) := [[(46,35), (46,50), (7,212), (7,201), (46,57), (46,243)], [(34,273), (34,282), (34,64), (0,110), (34,192)], [(34,340), (34,273), (46,39), (34,435), (34,479), (34,333)], [(51,473), (51,544), (16,445), (51,474), (16,448)], [(46,48), (40,309), (46,238), (46,156), (46,103)], [(3,479), (3,524), (3,478), (43,518)], [(3,497), (3,526), (3,488), (43,532), (43,551), (3,492)], [(36,499), (36,526), (36,527), (3,488), (36,547)], [(3,479), (3,526), (3,514), (3,487), (36,521)], [(3,490), (3,479), (3,527), (3,488), (36,508)], [(3,529), (3,490), (8,533), (3,479)], [(3,490), (3,467), (16,39), (3,474)], [(3,529), (3,490), (0,333), (3,483)], [(3,490), (3,457), (0,47), (0,273)], [(0,273), (3,483), (3,456), (3,467)], [(36,499), (36,479), (36,497), (36,503), (3,492)]]

private def x11_59 : List (List Route) := [[(3,499), (3,479), (3,497), (3,503), (36,492)], [(43,534), (8,524), (8,478), (8,479), (43,547)], [(36,466), (36,524), (36,523), (36,545), (8,478)], [(3,490), (36,466), (36,485), (36,486), (3,516)], [(8,466), (8,487), (8,479), (36,479), (8,492)], [(36,466), (36,487), (8,479), (36,479), (36,492)], [(8,524), (3,534), (8,478), (8,479), (5,550), (3,517)], [(36,524), (36,523), (8,478), (36,545), (8,485)], [(3,490), (8,523), (8,478), (3,538)], [(2,445), (18,330), (2,452), (2,470), (2,462), (18,331)], [(0,309), (0,258), (0,332), (8,482), (8,478), (8,481)], [(0,142), (0,253), (2,443), (0,304), (0,279)], [(0,142), (2,441), (0,273), (0,305)], [(0,253), (0,273), (0,247), (0,240), (16,40), (16,4)], [(3,490), (2,450), (2,472), (3,537), (42,550), (2,464), (2,458)], [(37,529), (37,544), (2,445), (37,474), (37,528)]]

private def x11_60 : List (List Route) := [[(37,473), (37,544), (2,445), (37,474), (2,448)], [(5,457), (2,447), (2,474), (5,553), (18,553)], [(2,449), (37,474), (2,445), (2,475)], [(2,452), (36,523), (36,486), (3,517)], [(0,253), (0,142), (18,330), (0,262)], [(36,479), (36,526), (36,514), (36,487), (3,521)], [(3,489), (36,449), (36,444), (36,441)], [(36,524), (36,479), (36,478), (8,518), (8,520)], [(0,304), (46,54), (0,279), (0,253), (0,240)], [(49,310), (16,445), (49,474), (16,310)]]

private def parts11 : ℕ → List (List Route)
  | 0 => x11_0
  | 1 => x11_1
  | 2 => x11_2
  | 3 => x11_3
  | 4 => x11_4
  | 5 => x11_5
  | 6 => x11_6
  | 7 => x11_7
  | 8 => x11_8
  | 9 => x11_9
  | 10 => x11_10
  | 11 => x11_11
  | 12 => x11_12
  | 13 => x11_13
  | 14 => x11_14
  | 15 => x11_15
  | 16 => x11_16
  | 17 => x11_17
  | 18 => x11_18
  | 19 => x11_19
  | 20 => x11_20
  | 21 => x11_21
  | 22 => x11_22
  | 23 => x11_23
  | 24 => x11_24
  | 25 => x11_25
  | 26 => x11_26
  | 27 => x11_27
  | 28 => x11_28
  | 29 => x11_29
  | 30 => x11_30
  | 31 => x11_31
  | 32 => x11_32
  | 33 => x11_33
  | 34 => x11_34
  | 35 => x11_35
  | 36 => x11_36
  | 37 => x11_37
  | 38 => x11_38
  | 39 => x11_39
  | 40 => x11_40
  | 41 => x11_41
  | 42 => x11_42
  | 43 => x11_43
  | 44 => x11_44
  | 45 => x11_45
  | 46 => x11_46
  | 47 => x11_47
  | 48 => x11_48
  | 49 => x11_49
  | 50 => x11_50
  | 51 => x11_51
  | 52 => x11_52
  | 53 => x11_53
  | 54 => x11_54
  | 55 => x11_55
  | 56 => x11_56
  | 57 => x11_57
  | 58 => x11_58
  | 59 => x11_59
  | 60 => x11_60
  | _ => []

private def tree11 : List (ℕ × ℕ) := [(0,9), (0,3), (0,1), (9,7), (9,8), (3,2), (7,16), (8,18), (8,11), (2,5), (16,13), (16,15), (18,17), (11,10), (5,4), (13,21), (13,14), (15,23), (17,24), (17,19), (10,12), (4,6), (21,20), (23,22), (20,26), (22,27), (26,25), (25,28)]

private def L11 : Layer := regionLayer v11 29 (registered b11)

private def v12 : Array Plane := #[⟨(0,2,(-2)),by decide⟩, ⟨(0,3,(-3)),by decide⟩, ⟨(0,3,(-2)),by decide⟩, ⟨(0,4,(-4)),by decide⟩, ⟨(0,4,(-3)),by decide⟩, ⟨(0,5,(-5)),by decide⟩, ⟨(0,5,(-4)),by decide⟩, ⟨(1,2,(-3)),by decide⟩, ⟨(1,2,(-2)),by decide⟩, ⟨(1,3,(-4)),by decide⟩, ⟨(1,3,(-3)),by decide⟩, ⟨(1,4,(-5)),by decide⟩, ⟨(1,4,(-4)),by decide⟩, ⟨(1,5,(-5)),by decide⟩, ⟨(2,1,(-3)),by decide⟩, ⟨(2,2,(-4)),by decide⟩, ⟨(2,2,(-3)),by decide⟩, ⟨(2,3,(-5)),by decide⟩, ⟨(2,3,(-4)),by decide⟩, ⟨(2,4,(-5)),by decide⟩, ⟨(3,0,(-3)),by decide⟩, ⟨(3,1,(-4)),by decide⟩, ⟨(3,1,(-3)),by decide⟩, ⟨(3,2,(-5)),by decide⟩, ⟨(3,2,(-4)),by decide⟩, ⟨(3,3,(-5)),by decide⟩, ⟨(4,0,(-4)),by decide⟩, ⟨(4,1,(-5)),by decide⟩, ⟨(4,1,(-4)),by decide⟩, ⟨(4,2,(-5)),by decide⟩, ⟨(5,0,(-5)),by decide⟩, ⟨(5,0,(-4)),by decide⟩, ⟨(5,1,(-5)),by decide⟩, ⟨(6,0,(-5)),by decide⟩, ⟨((-1),3,(-2)),by decide⟩, ⟨((-1),4,(-3)),by decide⟩, ⟨((-1),5,(-4)),by decide⟩, ⟨(0,2,(-1)),by decide⟩, ⟨(0,6,(-5)),by decide⟩, ⟨(1,1,(-2)),by decide⟩, ⟨(1,5,(-6)),by decide⟩, ⟨(2,1,(-2)),by decide⟩, ⟨(2,4,(-6)),by decide⟩, ⟨(3,0,(-2)),by decide⟩, ⟨(3,3,(-6)),by decide⟩, ⟨(4,0,(-3)),by decide⟩, ⟨(4,2,(-6)),by decide⟩, ⟨(5,(-1),(-4)),by decide⟩, ⟨(5,1,(-6)),by decide⟩, ⟨(6,(-1),(-5)),by decide⟩, ⟨(6,0,(-6)),by decide⟩]

private def b12 : Registry := ⟨554, 0x6d5145040003ff8e9a08001bed2c241000df7870604007ff5f7d00003fdae9e00001bed3c301000de6961a00006bacb8904003fdae9a080016e93c301000b75971208003ff5d3c00001fda78680000eef2c3010005ee3a7828002f71d34300017b869a48000bcc74d0c0005ee9e1a18002f3c38b0200169a58692000bfd7df400005eebafa00003fbcf3c100015de79a18000aed2cb09000576961a18002fbcbad00001dd71c692000aeb8e2c30004ee9e1a18002774b0c0c0013d71c4820009cb0e2c18004e5871a48002571d2d0c0012b8696860009dd7cf400004e69e5a280037bcf0d000013da79e080008ed2cb010004779e6860002fbcb8f000011da58686000ceb8e3c0000477d75a000023beb34100011d75c680000cebae301000467be7a0000273cf0f000011be79610000bef3e30100046fbae92000233cb8f0e0013baf8a800009dd7c3400004ee9e5a00002734f0f0200119a786860009dd3dd340004eebaf9e8002774d74f000119a5961e0008cd2e3c3800675c71a480023ae38b0c00139e7c6800008cf2ef400004e7975e0000232c38f020011961c5830008cf2eb4d000465871e58001bb4b8b02000dd65d7800006af3cb0100077e9a6920001bbcf2c30000d575c6860006eb2e2c0800355871e18003bac38302000d571c692000def3cd040007f79712080013bcb8f000009d65c6860004eb0e3c10002758716080013ae38d0c0009fa786820004ef2cb49000257961e18007fffd7400001dfafba000004fd7c54000027ebae8000013f5f3c1000095e7c7830004af3e3c0000255df1a180013bcf3d140009de59e180004ed34d340002579f7a000012aebafbe0009571d69e0004ab8e3c38002779716040012acbaf140003fa786860001efbc9040000ef9f060000077dd74d00003ba796580001cf2eb4d0000fe9e1a080007bcb8f0e0003de596920001ed2c3430000cfdf0600000575f75000002baf8f800001dc74f440000ae3a787800077df05000003fe69a080001dd7cd040000aebaf9e8000571d3c0c0002ba6965a00015d3efc00000ae9f5b60000471f7d50000238f8f8700011c74f2f00008e3af9e8000470d3dbc00023ffca8000018fbcb4d0000c7d75a0000047df950000023ef848000011f7c14000008fbf060000047cf8f000003be786860001cf3cf010000e7965a5800073cb2c3400039e5c7860001cf2ebc900008f9f1a0800073cf890400021e7d68800010f2eb490000ee9ef8a8000774f2d3c00023a7df8000010d3eb6d000086975e68000434b0d3c0002bafde8000011c75f1f00008e1e7e6800077cffd0000039a7de8a00015d2ebc500008e3efe00000431f7df400023879f8700011c3cf4f0000861e5f68000470f2d3c0003dafbe800000ff7cb490000febae9200003acf8f000001d75d7800000ef2e3c3800075c71e1c0003ac3af000001c71c7870000eb8e2cb000071c7161c0007fcf34000001fe796180001dd7cf00000077d71a080003bff85000001d77c6020000efbef2c0000f5d71e000007aeb8d0c0001befc3800000cf3cb4f8000e6beea00000375f9f000003bae96920000cb7fd04000066be7860000735d7c500003baeba780000c935d340000679f7ba000032ef8d000001df7c1800000ebae0c0800067d77a0000032e3af000001d75d69a0000cf7ef400000659ffa0000032cfbf040001967de880000cb3ef41800065975e2c00032cbad3c0001965c7970000bf774000000fffae0800003f4f2d2400017e786820000fd7c5400000fe9e5a000007f5d3c1400017a787800000bd3c343000057971e480002adf7d0000015efcb800000ad7e3c0800057bf5e000002b5f3d3c00015e7c7830000ed3cf4f0000579f1a1c0003a4f7c1400015659e9e0000af3cf340000779e69e00002aebafbe000156fde800000a3aebc5800055d77a280002acbafb40001575d69e0001df2e3490000ee961e58000374f2d3400013f7c6820000df7cb4100006fbe580800077cf2d2400013e7868700009b7fd4000004ebf3e00000275f3d0000013a7968800019f3cb2c0000ce9e7868000774f2d2c00013e7d6800000df3e3c000006f9f1a080002fff850000011f5c7800000afbe3430000c7d71a680002bebad0000013ef8a800000cf2cb0f000067961258000bbcfbd0000019e5d78600008d7df400000479e7e0c00033cbafb40001177c68600008b7cb43000045bffe0000022df7d50000112fdf8000008d7e5c0800045bef960000225f9f0000033ae9e0600008d7cb4b0000eebe5e1c000225b3d3c00011e7d78a0000cf3cbc18000469e5a5c000235d7c540001165be5e00008f3cf438000459ffa2800022cbaf3e000117fde800000afbe0c0800055df7e000002aeffd000001175df800000abaebcd000047bf1e0000022dffd00000116ddf8000008b7ef44000045bf7a0800022cf8f020001167d79600008b3ffc00000459ffaa000020cffd140001165df8b00008b2ebc580000ffae08000007ef8f0c00003f7d68200001fae3c300000fdf7a0000007cf8d0c00003e5c78700001f3ebc000000fdf1a0800007ef8b0200003ae9e1e00001f3df4000000fbe7e18000074f2db4000038fbfa800001c7dfc180000e3a7b78000079fbd0000003879f9a00001c7dfc000000e3efaa8000071f3f0e00003879ede00001bfeb4100000ddf1e1800006cf8d0c00003e7de8200001b7cbc000000d9efa00000074f7c14000032fdf8400001d3cbc500000ebe5e18000074f3d3c00003e7879700001c34f4500000e1f5e6800007df8d04000028fbfa800001475f5100000dbf7a0000007cfbd1000003e7d69a00001a7eb4900000d3f1a18000069fbf04000020fbe580000107ff450000081f7a28000060facb4000020f9fab0000107efc380000d1f5a78000060f2dbc00003ffc68000001ffe54000000fff06000002bff3c3400001f79e9a00000fbe3c3800007d75a6800003eb2d1c00001f59e9a00000fae3c3800007c71e1c00003eb8d3400001f5dea800000faebc000000fbf0e0400003df9f0000003ef961200001f7cb43000047be782800067df349000001e7be0a00000f2cf4f000007967a6800003cb2d0e00001effe8000000f2efc5000007975e2c00003c38f2e00015f7c68300000faeb45000007bf5a0c00003cbbd5000001e5de8300001d7e3c1800006baf8a8000075f3c0c00003af9e9800000d3df7f0000469e7bf800003cbadbc00001a79f8a00004d2cf4d000026975f60000034b0dbc000018fde9200000c75f5f000006177f68000035fff0000001a7feea00000c2ef4d0000061f7a28000034fbf0e00001a5d6da00000c3e3cb8000063efea8000031f7f14000018fbf8300000c7df5d0000063efa38000030f3f3400001879f8b00000c3cf7d0000061e7a78000034f2df4000018796df00000bfef43000005f77a2800002efbd0c0000177c78700000badf6d000045d77a7800002eb3db40000175d78a00000baebc1800005c75e7c00002eb8f0a0000171c78300000bbffc0000005bf1a5800002df3c0c000016f878700000b7cf4d0000079f1e1c00002cf2d0e0000167879700000b2ef43800005975e7c00002cfaf060000177d69a00001d7cf49000005be5e58000075f0f0e000012fbe8e00001d74f3d000004ba7a78000025d3d0e000012fffa30000093df150000049af868000034f3f0e0000167d7ca0000093cf6f000004b7fe2c000024d7d1e00001279e9f00000b2eb6f800006967e1c000024bafb600001a7979f00000b8eb6f8000043afaf8000031f3d1e000010f9eda0000183ebc18000041af8f8000030f2f9400001e7d79e0000083cbcd8000041e7b7c000024b3f16000010597db0000082cf7f800005ff7a0000000fbbd340000075ff80000003aff54000001d7fb6800000ebbf140000075deda00000b7eb49000001b7fbe000002dbbd2c0000165fffe00008b2effd000045977e6800002cbbf120000177de8a00000bbeb45000001d75e2c00000abbf340000075d7fa00000baeb7f0000053f5e58000029fbd34000005dfefa00000b7ffc50000059f7e2800002cfaf140000167deda00000b3ef4f000001177e24000008bbf0e0000141d6fe0000022afff800001157e7c0000082affe000000fd7970000007ef4f0000003ffbe8000001b7ff4000000d9edf0000006efcf0000001f7a78000000fbd1e0000007d6fe0000007dfd58000001efa18000000f3f3400000079f8b0000003cfc30000001e7a7c000000f3d1e000000797df0000003cf7f0000001af9f8000004bbd340000045d7df0000002cf6f800000167e7c000000b2ffe00000015fbf⟩

private def m12 : Array Move := #[⟨0,-1,0,[(7,0), (8,1), (9,2), (10,3), (11,4), (12,5), (13,7), (15,9), (16,10), (17,11), (18,12), (19,14), (21,16), (22,17), (23,18), (24,19), (25,21), (26,23), (27,25), (28,26), (29,28), (30,30), (31,31), (32,33), (33,36), (40,6), (42,13), (44,20), (45,24), (46,27), (48,32), (50,35)]⟩, ⟨0,-1,1,[(7,2), (8,3), (9,4), (10,5), (11,6), (12,7), (13,8), (14,9), (15,11), (16,12), (17,13), (18,14), (19,15), (20,16), (21,18), (22,19), (23,20), (24,21), (25,22), (26,25), (27,27), (28,28), (29,29), (30,32), (31,33), (32,34), (33,37), (39,0), (41,10), (43,17), (45,26), (47,30), (49,35)]⟩, ⟨0,0,-1,[(1,0), (2,1), (3,2), (4,3), (5,4), (6,5), (9,9), (10,10), (11,11), (12,12), (13,14), (15,16), (16,17), (17,18), (18,19), (19,21), (21,23), (22,24), (23,25), (24,26), (25,28), (27,30), (28,31), (29,33), (32,36), (38,7), (40,13), (42,20), (44,27), (46,32), (48,35)]⟩, ⟨0,0,0,[(0,0), (1,2), (2,3), (3,4), (4,5), (5,6), (6,7), (7,9), (8,10), (9,11), (10,12), (11,13), (12,14), (13,15), (14,16), (15,18), (16,19), (17,20), (18,21), (19,22), (20,23), (21,25), (22,26), (23,27), (24,28), (25,29), (26,30), (27,32), (28,33), (29,34), (30,35), (31,36), (32,37), (33,38), (37,1), (38,8), (41,17), (43,24), (45,31)]⟩, ⟨0,0,1,[(0,2), (1,4), (2,5), (3,6), (4,7), (6,8), (7,11), (8,12), (9,13), (10,14), (12,15), (14,18), (15,20), (16,21), (18,22), (20,25), (21,27), (22,28), (24,29), (26,32), (28,34), (31,37), (37,3), (39,9), (41,19), (43,26), (45,33), (47,35)]⟩, ⟨0,1,-1,[(1,9), (2,10), (3,11), (4,12), (5,13), (6,14), (7,16), (8,17), (9,18), (10,19), (11,20), (12,21), (13,22), (14,23), (15,25), (16,26), (17,27), (18,28), (19,29), (21,30), (22,31), (23,32), (24,33), (25,34), (27,35), (28,36), (29,37), (32,38), (34,0), (35,2), (36,4), (38,15), (41,24)]⟩, ⟨0,1,0,[(0,9), (1,11), (2,12), (3,13), (4,14), (6,15), (7,18), (8,19), (9,20), (10,21), (12,22), (14,25), (15,27), (16,28), (18,29), (20,30), (21,32), (22,33), (24,34), (26,35), (28,37), (31,38), (34,2), (35,4), (36,6), (37,10), (39,16), (41,26), (43,31), (45,36)]⟩, ⟨1,-1,6,[(7,2), (8,5), (9,0), (10,3), (12,1), (14,11), (15,9), (16,12), (18,10), (20,20), (21,18), (22,21), (23,16), (24,19), (25,17), (26,27), (27,25), (28,28), (29,26), (30,32), (31,34), (32,33), (33,37), (39,4), (41,14), (43,22), (45,29), (46,23), (48,30), (50,35)]⟩, ⟨1,-1,7,[(7,4), (8,7), (9,2), (10,5), (11,0), (12,3), (13,1), (14,13), (15,11), (16,14), (17,9), (18,12), (19,10), (21,20), (22,22), (23,18), (24,21), (25,19), (27,27), (28,29), (29,28), (32,34), (39,6), (41,15), (44,16), (46,25), (48,32)]⟩, ⟨1,0,5,[(0,2), (1,0), (2,3), (4,1), (7,9), (8,12), (10,10), (14,18), (15,16), (16,19), (18,17), (20,27), (21,25), (22,28), (23,23), (24,26), (25,24), (26,32), (27,30), (28,33), (29,31), (30,35), (31,37), (32,36), (33,38), (37,5), (39,11), (41,21), (43,29), (45,34)]⟩, ⟨1,0,6,[(0,4), (1,2), (2,5), (3,0), (4,3), (6,1), (7,11), (8,14), (9,9), (10,12), (12,10), (14,20), (15,18), (16,21), (17,16), (18,19), (19,17), (21,27), (22,29), (23,25), (24,28), (25,26), (27,32), (28,34), (29,33), (32,37), (37,7), (39,13), (41,22), (44,23), (46,30), (48,35)]⟩, ⟨1,0,7,[(0,6), (1,4), (2,7), (3,2), (4,5), (5,0), (6,3), (7,13), (8,15), (9,11), (10,14), (11,9), (12,12), (13,10), (15,20), (16,22), (17,18), (18,21), (19,19), (23,27), (24,29), (25,28), (29,34), (37,8), (38,1), (42,16), (44,25), (46,32)]⟩, ⟨1,1,5,[(0,11), (1,9), (2,12), (4,10), (7,18), (8,21), (9,16), (10,19), (12,17), (14,27), (15,25), (16,28), (17,23), (18,26), (19,24), (21,32), (22,34), (23,30), (24,33), (25,31), (27,35), (28,37), (29,36), (32,38), (34,2), (35,0), (37,14), (39,20), (41,29)]⟩, ⟨1,1,6,[(0,13), (1,11), (2,14), (3,9), (4,12), (6,10), (7,20), (8,22), (9,18), (10,21), (11,16), (12,19), (13,17), (15,27), (16,29), (17,25), (18,28), (19,26), (23,32), (24,34), (25,33), (29,37), (34,4), (35,2), (36,0), (37,15), (42,23), (44,30), (46,35)]⟩, ⟨2,-2,1,[(3,16), (4,17), (5,25), (6,26), (7,0), (8,1), (9,9), (10,10), (11,18), (12,19), (13,28), (15,2), (16,3), (17,11), (18,12), (19,21), (23,4), (24,5), (25,14), (29,7), (36,23), (38,33), (40,27), (42,20), (44,13), (46,6)]⟩, ⟨2,-2,2,[(0,0), (1,9), (2,10), (3,18), (4,19), (5,27), (6,28), (7,2), (8,3), (9,11), (10,12), (11,20), (12,21), (13,29), (15,4), (16,5), (17,13), (18,14), (19,22), (23,6), (24,7), (25,15), (29,8), (35,16), (36,25), (37,1), (38,34)]⟩, ⟨2,-1,0,[(3,23), (4,24), (5,30), (6,31), (9,16), (10,17), (11,25), (12,26), (13,33), (14,0), (15,9), (16,10), (17,18), (18,19), (19,28), (21,2), (22,3), (23,11), (24,12), (25,21), (27,4), (28,5), (29,14), (32,7), (38,36), (40,32), (41,1), (42,27), (44,20), (46,13), (48,6)]⟩, ⟨2,-1,1,[(1,16), (2,17), (3,25), (4,26), (5,32), (6,33), (7,9), (8,10), (9,18), (10,19), (11,27), (12,28), (13,34), (14,2), (15,11), (16,12), (17,20), (18,21), (19,29), (21,4), (22,5), (23,13), (24,14), (25,22), (27,6), (28,7), (29,15), (32,8), (35,23), (36,30), (38,37), (39,0), (41,3)]⟩, ⟨2,0,-1,[(9,23), (10,24), (11,30), (12,31), (13,36), (15,16), (16,17), (17,25), (18,26), (19,33), (20,0), (21,9), (22,10), (23,18), (24,19), (25,28), (26,2), (27,11), (28,12), (29,21), (30,4), (31,5), (32,14), (33,7), (40,35), (42,32), (43,1), (44,27), (45,3), (46,20), (48,13), (50,6)]⟩, ⟨2,0,0,[(1,23), (2,24), (3,30), (4,31), (5,35), (6,36), (7,16), (8,17), (9,25), (10,26), (11,32), (12,33), (13,37), (14,9), (15,18), (16,19), (17,27), (18,28), (19,34), (20,2), (21,11), (22,12), (23,20), (24,21), (25,29), (26,4), (27,13), (28,14), (29,22), (30,6), (31,7), (32,15), (33,8), (38,38), (41,10), (43,3), (45,5)]⟩, ⟨2,0,1,[(0,16), (1,25), (2,26), (3,32), (4,33), (6,37), (7,18), (8,19), (9,27), (10,28), (12,34), (14,11), (15,20), (16,21), (18,29), (20,4), (21,13), (22,14), (24,22), (26,6), (28,15), (31,8), (34,23), (35,30), (36,35), (37,17), (39,9), (41,12), (43,5), (45,7)]⟩, ⟨2,1,0,[(0,23), (1,30), (2,31), (3,35), (4,36), (6,38), (7,25), (8,26), (9,32), (10,33), (12,37), (14,18), (15,27), (16,28), (18,34), (20,11), (21,20), (22,21), (24,29), (26,13), (28,22), (31,15), (37,24), (39,16), (41,19), (43,12), (45,14), (47,6)]⟩, ⟨3,-2,7,[(0,6), (1,13), (2,15), (3,20), (4,22), (5,27), (6,29), (7,4), (8,7), (9,11), (10,14), (11,18), (12,21), (13,28), (15,2), (16,5), (17,9), (18,12), (19,19), (23,0), (24,3), (25,10), (29,1), (37,8), (38,34), (40,25), (42,16)]⟩, ⟨3,-1,5,[(0,11), (1,18), (2,21), (3,25), (4,28), (5,30), (6,33), (7,9), (8,12), (9,16), (10,19), (11,23), (12,26), (13,31), (14,0), (16,10), (18,17), (19,24), (22,1), (34,20), (35,27), (36,32), (37,14), (38,36), (39,2), (41,3)]⟩, ⟨3,-1,6,[(0,13), (1,20), (2,22), (3,27), (4,29), (5,32), (6,34), (7,11), (8,14), (9,18), (10,21), (11,25), (12,28), (13,33), (14,2), (15,9), (16,12), (17,16), (18,19), (19,26), (21,0), (22,3), (24,10), (25,17), (28,1), (37,15), (38,37), (39,4), (40,30), (41,5), (42,23)]⟩, ⟨3,-1,7,[(7,13), (8,15), (9,20), (10,22), (11,27), (12,29), (13,34), (14,4), (15,11), (16,14), (17,18), (18,21), (19,28), (21,2), (22,5), (23,9), (24,12), (25,19), (27,0), (28,3), (29,10), (32,1), (39,6), (40,32), (41,7), (42,25), (44,16)]⟩, ⟨3,0,6,[(7,20), (8,22), (9,27), (10,29), (11,32), (12,34), (13,37), (14,11), (15,18), (16,21), (17,25), (18,28), (19,33), (20,2), (21,9), (22,12), (23,16), (24,19), (25,26), (26,0), (28,10), (29,17), (31,1), (39,13), (40,35), (41,14), (42,30), (43,5), (44,23), (45,3)]⟩, ⟨4,4,1,[(0,16), (2,17), (7,9), (8,19), (9,0), (10,10), (12,1), (14,11), (15,2), (16,12), (18,3), (20,13), (21,4), (22,14), (24,5), (26,6), (28,7), (31,8), (37,26), (39,18), (41,21), (43,22), (45,15)]⟩, ⟨4,5,0,[(0,23), (2,24), (7,16), (8,26), (10,17), (14,18), (15,9), (16,19), (17,0), (18,10), (19,1), (20,20), (21,11), (22,21), (23,2), (24,12), (25,3), (26,13), (27,4), (28,14), (29,5), (30,6), (31,15), (32,7), (33,8), (37,31), (39,25), (41,28), (43,29), (45,22)]⟩, ⟨4,5,1,[(0,25), (1,16), (2,26), (4,17), (7,18), (8,28), (9,9), (10,19), (11,0), (12,10), (13,1), (14,20), (15,11), (16,21), (17,2), (18,12), (19,3), (21,13), (22,22), (23,4), (24,14), (25,5), (27,6), (28,15), (29,7), (32,8), (34,23), (37,33), (39,27), (41,29)]⟩, ⟨4,5,2,[(0,27), (1,18), (2,28), (3,9), (4,19), (5,0), (6,10), (7,20), (8,29), (9,11), (10,21), (11,2), (12,12), (13,3), (15,13), (16,22), (17,4), (18,14), (19,5), (23,6), (24,15), (25,7), (29,8), (34,25), (35,16), (37,34), (38,1)]⟩, ⟨4,6,0,[(0,30), (1,23), (2,31), (4,24), (7,25), (8,33), (9,16), (10,26), (12,17), (14,27), (15,18), (16,28), (17,9), (18,19), (19,10), (21,20), (22,29), (23,11), (24,21), (25,12), (27,13), (28,22), (29,14), (32,15), (37,36), (39,32), (41,34), (42,0), (44,2), (46,4), (48,6)]⟩, ⟨4,6,1,[(0,32), (1,25), (2,33), (3,16), (4,26), (6,17), (7,27), (8,34), (9,18), (10,28), (11,9), (12,19), (13,10), (15,20), (16,29), (17,11), (18,21), (19,12), (23,13), (24,22), (25,14), (29,15), (34,30), (35,23), (37,37), (40,0), (42,2), (44,4), (46,6)]⟩, ⟨5,5,0,[(0,27), (1,20), (2,29), (3,13), (4,22), (5,6), (6,15), (7,18), (8,28), (9,11), (10,21), (11,4), (12,14), (13,7), (14,16), (15,9), (16,19), (17,2), (18,12), (19,5), (22,17), (23,0), (24,10), (25,3), (29,1), (37,34), (38,8), (39,25), (41,26), (43,24)]⟩, ⟨5,5,1,[(7,20), (8,29), (9,13), (10,22), (11,6), (12,15), (13,8), (14,18), (15,11), (16,21), (17,4), (18,14), (19,7), (20,16), (21,9), (22,19), (23,2), (24,12), (25,5), (27,0), (28,10), (29,3), (32,1), (39,27), (41,28), (43,26), (45,17)]⟩, ⟨5,6,-1,[(0,32), (1,27), (2,34), (3,20), (4,29), (5,13), (6,22), (7,25), (8,33), (9,18), (10,28), (11,11), (12,21), (13,14), (14,23), (15,16), (16,26), (17,9), (18,19), (19,12), (22,24), (24,17), (25,10), (37,37), (38,15), (39,30), (40,4), (41,31), (42,2), (44,0)]⟩, ⟨5,6,0,[(7,27), (8,34), (9,20), (10,29), (11,13), (12,22), (13,15), (14,25), (15,18), (16,28), (17,11), (18,21), (19,14), (20,23), (21,16), (22,26), (23,9), (24,19), (25,12), (28,17), (29,10), (39,32), (40,6), (41,33), (42,4), (43,31), (44,2), (45,24), (46,0)]⟩, ⟨6,1,6,[(0,22), (1,21), (2,20), (3,19), (4,18), (5,17), (6,16), (7,14), (8,13), (9,12), (10,11), (11,10), (12,9), (14,7), (15,5), (16,4), (17,3), (18,2), (19,0), (34,29), (35,28), (36,26), (39,15), (41,6), (42,1)]⟩, ⟨6,2,4,[(0,28), (1,26), (2,25), (3,24), (4,23), (7,19), (8,18), (9,17), (10,16), (14,12), (15,10), (16,9), (20,5), (21,3), (22,2), (23,1), (24,0), (34,33), (35,31), (37,27), (39,21), (41,11), (43,4)]⟩, ⟨6,2,5,[(0,29), (1,28), (2,27), (3,26), (4,25), (5,24), (6,23), (7,21), (8,20), (9,19), (10,18), (11,17), (12,16), (14,14), (15,12), (16,11), (17,10), (18,9), (20,7), (21,5), (22,4), (23,3), (24,2), (25,0), (34,34), (35,33), (36,31), (39,22), (41,13), (43,6), (44,1)]⟩, ⟨6,2,6,[(1,29), (3,28), (4,27), (5,26), (6,25), (7,22), (9,21), (10,20), (11,19), (12,18), (13,16), (14,15), (15,14), (16,13), (17,12), (18,11), (19,9), (20,8), (21,7), (22,6), (23,5), (24,4), (25,2), (35,34), (36,33), (38,23), (40,17), (42,10), (44,3)]⟩, ⟨6,3,3,[(0,33), (1,31), (2,30), (7,26), (8,25), (9,24), (10,23), (14,19), (15,17), (16,16), (20,12), (21,10), (22,9), (26,3), (27,1), (28,0), (34,36), (37,32), (39,28), (41,18), (43,11), (45,2)]⟩, ⟨6,3,4,[(0,34), (1,33), (2,32), (3,31), (4,30), (7,28), (8,27), (9,26), (10,25), (11,24), (12,23), (14,21), (15,19), (16,18), (17,17), (18,16), (20,14), (21,12), (22,11), (23,10), (24,9), (26,5), (27,3), (28,2), (29,0), (34,37), (35,36), (39,29), (41,20), (43,13), (45,4), (46,1)]⟩, ⟨6,3,5,[(1,34), (3,33), (4,32), (5,31), (6,30), (7,29), (9,28), (10,27), (11,26), (12,25), (13,23), (14,22), (15,21), (16,20), (17,19), (18,18), (19,16), (20,15), (21,14), (22,13), (23,12), (24,11), (25,9), (26,7), (27,5), (28,4), (29,2), (35,37), (36,36), (40,24), (42,17), (44,10), (45,6), (46,3)]⟩, ⟨6,4,3,[(0,37), (1,36), (2,35), (7,33), (8,32), (9,31), (10,30), (14,28), (15,26), (16,25), (17,24), (18,23), (20,21), (21,19), (22,18), (23,17), (24,16), (26,12), (27,10), (28,9), (30,3), (31,2), (32,0), (34,38), (39,34), (41,27), (43,20), (45,11), (47,5), (48,1)]⟩, ⟨6,4,4,[(1,37), (3,36), (4,35), (7,34), (9,33), (10,32), (11,31), (12,30), (14,29), (15,28), (16,27), (17,26), (18,25), (19,23), (20,22), (21,21), (22,20), (23,19), (24,18), (25,16), (26,14), (27,12), (28,11), (29,9), (30,5), (31,4), (32,2), (35,38), (42,24), (44,17), (45,13), (46,10), (47,7), (48,3)]⟩, ⟨6,4,5,[(3,37), (5,36), (6,35), (9,34), (11,33), (12,32), (13,30), (15,29), (17,28), (18,27), (19,25), (21,22), (23,21), (24,20), (25,18), (26,15), (27,14), (28,13), (29,11), (30,7), (31,6), (32,4), (36,38), (40,31), (42,26), (44,19), (46,12), (47,8), (48,5)]⟩, ⟨6,5,3,[(1,38), (7,37), (9,36), (10,35), (14,34), (15,33), (16,32), (17,31), (18,30), (20,29), (21,28), (22,27), (23,26), (24,25), (25,23), (26,21), (27,19), (28,18), (29,16), (30,12), (31,11), (32,9), (33,2), (44,24), (45,20), (46,17), (47,14), (48,10), (49,5), (50,3)]⟩, ⟨6,5,4,[(3,38), (9,37), (11,36), (12,35), (15,34), (17,33), (18,32), (19,30), (21,29), (23,28), (24,27), (25,25), (26,22), (27,21), (28,20), (29,18), (30,14), (31,13), (32,11), (33,4), (42,31), (44,26), (46,19), (47,15), (48,12), (49,7), (50,5)]⟩, ⟨6,5,5,[(5,38), (11,37), (13,35), (17,34), (19,32), (23,29), (25,27), (27,22), (29,20), (30,15), (32,13), (33,6), (40,36), (42,33), (44,28), (46,21), (48,14), (49,8), (50,7)]⟩, ⟨7,1,0,[(0,19), (1,21), (2,18), (3,22), (4,20), (7,12), (8,9), (9,14), (10,11), (11,15), (12,13), (14,3), (15,5), (16,2), (17,7), (18,4), (19,6), (34,28), (35,29), (37,16), (39,10), (41,0), (42,8)]⟩, ⟨7,2,-2,[(0,24), (1,26), (2,23), (3,28), (4,25), (5,29), (6,27), (7,17), (9,19), (10,16), (11,21), (12,18), (13,20), (15,10), (17,12), (18,9), (19,11), (21,1), (23,3), (24,0), (25,2), (34,31), (35,33), (36,34), (40,22), (42,14), (44,5)]⟩, ⟨7,2,-1,[(0,26), (1,28), (2,25), (3,29), (4,27), (7,19), (8,16), (9,21), (10,18), (11,22), (12,20), (14,10), (15,12), (16,9), (17,14), (18,11), (19,13), (20,1), (21,3), (22,0), (23,5), (24,2), (25,4), (34,33), (35,34), (37,23), (39,17), (42,15), (44,7)]⟩, ⟨7,3,-2,[(0,31), (1,33), (2,30), (3,34), (4,32), (7,26), (8,23), (9,28), (10,25), (11,29), (12,27), (14,17), (15,19), (16,16), (17,21), (18,18), (19,20), (21,10), (23,12), (24,9), (25,11), (26,1), (27,3), (28,0), (29,2), (34,36), (35,37), (39,24), (42,22), (44,14), (46,5)]⟩, ⟨7,3,-1,[(0,33), (1,34), (2,32), (7,28), (8,25), (9,29), (10,27), (14,19), (15,21), (16,18), (17,22), (18,20), (20,10), (21,12), (22,9), (23,14), (24,11), (25,13), (26,3), (27,5), (28,2), (29,4), (34,37), (37,30), (39,26), (41,16), (44,15), (45,0), (46,7)]⟩, ⟨7,4,-3,[(1,36), (3,37), (4,35), (7,31), (9,33), (10,30), (11,34), (12,32), (14,24), (15,26), (16,23), (17,28), (18,25), (19,27), (21,17), (23,19), (24,16), (25,18), (27,10), (29,9), (30,1), (32,0), (35,38), (42,29), (44,21), (46,12), (48,3)]⟩, ⟨7,4,-2,[(0,36), (1,37), (2,35), (7,33), (8,30), (9,34), (10,32), (14,26), (15,28), (16,25), (17,29), (18,27), (20,17), (21,19), (22,16), (23,21), (24,18), (25,20), (26,10), (27,12), (28,9), (29,11), (30,3), (31,0), (32,2), (34,38), (39,31), (41,23), (44,22), (46,14), (47,1), (48,5)]⟩, ⟨7,5,-3,[(1,38), (7,36), (9,37), (10,35), (14,31), (15,33), (16,30), (17,34), (18,32), (20,24), (21,26), (22,23), (23,28), (24,25), (25,27), (26,17), (27,19), (28,16), (29,18), (30,10), (32,9), (33,0), (44,29), (46,21), (48,12), (49,1), (50,3)]⟩, ⟨7,5,-2,[(0,38), (7,37), (8,35), (14,33), (15,34), (16,32), (20,26), (21,28), (22,25), (23,29), (24,27), (26,19), (27,21), (28,18), (29,20), (30,12), (31,9), (32,11), (33,2), (39,36), (41,30), (43,23), (45,16), (46,22), (47,10), (48,14), (49,3), (50,5)]⟩, ⟨8,2,5,[(0,15), (1,7), (2,6), (7,14), (8,13), (9,5), (10,4), (14,21), (15,12), (16,11), (17,3), (18,2), (20,28), (21,19), (22,18), (23,10), (24,9), (25,0), (26,26), (27,17), (28,16), (30,24), (31,23), (34,8), (39,22), (41,20), (43,27), (44,1), (45,25), (47,31)]⟩, ⟨8,2,6,[(1,8), (7,15), (9,7), (10,6), (14,22), (15,14), (16,13), (17,5), (18,4), (20,29), (21,21), (22,20), (23,12), (24,11), (25,2), (26,28), (27,19), (28,18), (29,9), (30,26), (31,25), (32,16), (33,23), (44,3), (45,27), (46,10), (47,33), (48,17), (49,31), (50,24)]⟩, ⟨8,3,4,[(0,22), (1,14), (2,13), (3,5), (4,4), (7,21), (8,20), (9,12), (10,11), (11,3), (12,2), (14,28), (15,19), (16,18), (17,10), (18,9), (19,0), (20,33), (21,26), (22,25), (23,17), (24,16), (26,31), (27,24), (28,23), (34,15), (35,7), (39,29), (41,27), (42,1), (43,32), (45,30)]⟩, ⟨8,3,5,[(1,15), (3,7), (4,6), (7,22), (9,14), (10,13), (11,5), (12,4), (14,29), (15,21), (16,20), (17,12), (18,11), (19,2), (20,34), (21,28), (22,27), (23,19), (24,18), (25,9), (26,33), (27,26), (28,25), (29,16), (30,31), (31,30), (32,23), (35,8), (42,3), (44,10), (45,32), (46,17), (47,36), (48,24)]⟩, ⟨8,3,6,[(3,8), (9,15), (11,7), (12,6), (15,22), (17,14), (18,13), (19,4), (21,29), (23,21), (24,20), (25,11), (26,34), (27,28), (28,27), (29,18), (30,33), (31,32), (32,25), (33,30), (42,5), (44,12), (46,19), (47,37), (48,26), (49,36), (50,31)]⟩, ⟨8,4,3,[(0,29), (1,21), (2,20), (3,12), (4,11), (5,3), (6,2), (7,28), (8,27), (9,19), (10,18), (11,10), (12,9), (13,0), (14,33), (15,26), (16,25), (17,17), (18,16), (20,36), (21,31), (22,30), (23,24), (24,23), (34,22), (35,14), (36,5), (39,34), (40,1), (41,32), (43,35)]⟩, ⟨8,4,4,[(1,22), (3,14), (4,13), (5,5), (6,4), (7,29), (9,21), (10,20), (11,12), (12,11), (13,2), (14,34), (15,28), (16,27), (17,19), (18,18), (19,9), (20,37), (21,33), (22,32), (23,26), (24,25), (25,16), (26,36), (27,31), (28,30), (29,23), (35,15), (36,7), (40,3), (42,10), (44,17), (45,35), (46,24)]⟩, ⟨8,4,5,[(3,15), (5,7), (6,6), (9,22), (11,14), (12,13), (13,4), (15,29), (17,21), (18,20), (19,11), (21,34), (23,28), (24,27), (25,18), (26,37), (27,33), (28,32), (29,25), (30,36), (31,35), (32,30), (36,8), (40,5), (42,12), (44,19), (46,26), (47,38), (48,31)]⟩, ⟨9,2,-1,[(1,1), (7,10), (9,3), (10,0), (14,19), (15,12), (16,9), (17,5), (18,2), (20,28), (21,21), (22,18), (23,14), (24,11), (25,4), (26,29), (27,22), (28,20), (29,13), (39,17), (41,16), (43,25), (44,7), (45,27), (46,15)]⟩, ⟨9,3,-1,[(0,17), (1,10), (3,3), (4,0), (7,19), (8,16), (9,12), (10,9), (11,5), (12,2), (14,28), (15,21), (16,18), (17,14), (18,11), (19,4), (20,34), (21,29), (22,27), (23,22), (24,20), (25,13), (35,1), (39,26), (41,25), (42,7), (43,32), (44,15)]⟩, ⟨9,4,-2,[(0,24), (1,17), (3,10), (5,3), (6,0), (7,26), (8,23), (9,19), (10,16), (11,12), (12,9), (13,2), (14,33), (15,28), (16,25), (17,21), (18,18), (19,11), (20,37), (21,34), (22,32), (23,29), (24,27), (25,20), (36,1), (39,31), (40,5), (41,30), (42,14), (43,35), (44,22)]⟩, ⟨9,4,-1,[(0,26), (1,19), (2,16), (3,12), (4,9), (5,5), (6,2), (7,28), (8,25), (9,21), (10,18), (11,14), (12,11), (13,4), (14,34), (15,29), (16,27), (17,22), (18,20), (19,13), (34,17), (35,10), (36,3), (37,23), (39,33), (40,7), (41,32), (42,15)]⟩, ⟨9,5,-2,[(0,31), (1,26), (2,23), (3,19), (4,16), (5,12), (6,9), (7,33), (8,30), (9,28), (10,25), (11,21), (12,18), (13,11), (14,37), (15,34), (16,32), (17,29), (18,27), (19,20), (34,24), (35,17), (36,10), (38,2), (39,36), (40,14), (41,35), (42,22)]⟩, ⟨10,-3,4,[(0,5), (1,14), (2,4), (3,22), (4,13), (7,12), (8,2), (9,21), (10,11), (11,29), (12,20), (14,10), (15,19), (16,9), (17,28), (18,18), (19,27), (21,17), (23,26), (24,16), (25,25), (27,24), (29,23), (34,7), (35,15), (39,3), (41,0), (42,34), (44,33), (46,31)]⟩, ⟨10,-3,5,[(0,7), (1,15), (2,6), (7,14), (8,4), (9,22), (10,13), (14,12), (15,21), (16,11), (17,29), (18,20), (20,10), (21,19), (22,9), (23,28), (24,18), (25,27), (26,17), (27,26), (28,16), (29,25), (30,24), (32,23), (34,8), (39,5), (41,2), (43,0), (44,34), (46,33), (48,31)]⟩, ⟨11,-4,5,[(1,1), (7,3), (9,10), (10,0), (11,17), (14,5), (15,12), (16,2), (17,19), (18,9), (19,16), (20,7), (21,14), (22,4), (23,21), (24,11), (25,18), (26,15), (27,22), (28,13), (29,20), (40,24), (42,26), (44,28), (45,6), (46,29)]⟩, ⟨11,-4,6,[(1,3), (3,10), (4,0), (5,17), (7,5), (9,12), (10,2), (11,19), (12,9), (13,16), (14,7), (15,14), (16,4), (17,21), (18,11), (19,18), (20,8), (21,15), (22,6), (23,22), (24,13), (25,20), (35,1), (40,26), (42,28), (44,29)]⟩, ⟨11,-3,4,[(0,1), (7,10), (8,0), (9,17), (11,24), (14,12), (15,19), (16,9), (17,26), (18,16), (19,23), (20,14), (21,21), (22,11), (23,28), (24,18), (25,25), (26,22), (27,29), (28,20), (29,27), (39,3), (41,2), (42,31), (43,4), (44,33), (45,13), (46,34)]⟩, ⟨11,-3,5,[(0,3), (1,10), (2,0), (3,17), (5,24), (7,12), (8,2), (9,19), (10,9), (11,26), (12,16), (13,23), (14,14), (15,21), (16,11), (17,28), (18,18), (19,25), (20,15), (21,22), (22,13), (23,29), (24,20), (25,27), (34,1), (39,5), (40,31), (41,4), (42,33), (43,6), (44,34)]⟩, ⟨11,-3,6,[(0,5), (1,12), (2,2), (3,19), (4,9), (5,26), (6,16), (7,14), (8,4), (9,21), (10,11), (11,28), (12,18), (13,25), (14,15), (15,22), (16,13), (17,29), (18,20), (19,27), (34,3), (35,10), (36,17), (38,23), (39,7), (40,33), (41,6), (42,34)]⟩]

private def n12 : Neighbors := [(0,137438953732), (1,1044), (2,17179869187), (3,4176), (4,34359738378), (5,274877915200), (6,68719476776), (7,66816), (8,549755814017), (9,267264), (10,642), (11,536576), (12,2568), (13,1099511629856), (14,2199027515392), (15,17104896), (16,49280), (17,34340864), (18,164352), (19,4398046644224), (20,43980469305344), (21,289406976), (22,3162112), (23,587202560), (24,10518528), (25,17592194564096), (26,35186788007936), (27,5100273664), (28,203423744), (29,70368886784000), (30,15032385536), (31,140738629206016), (32,281476184670208), (33,1688850934005760)]

private def x12_0 : List (List Route) := [[(23,6), (23,26), (3,3)], [(64,43), (64,26), (3,1), (64,44)], [(70,42), (70,30), (3,5)], [(70,8), (70,54), (3,5)], [(39,67), (39,30), (39,54), (3,3)], [(5,26), (5,14)], [(71,45), (2,6), (71,67), (71,83)], [(78,55), (3,50)], [(39,26), (3,10), (39,45), (3,11), (39,30)], [(3,10), (3,8), (3,7), (13,8)], [(13,42), (3,8), (13,35)], [(24,10), (5,8), (24,12)], [(24,42), (24,10)], [(24,35), (24,8), (5,8)], [(24,42), (24,27), (5,10)], [(35,42), (35,9)]]

private def x12_1 : List (List Route) := [[(5,9), (5,79), (39,30)], [(3,10), (3,8), (3,7), (37,40)], [(5,45), (5,30), (3,8)], [(70,42), (3,10), (70,70)], [(70,55), (3,10)], [(3,10), (70,57), (70,35)], [(5,65), (5,30), (24,45), (5,52)], [(5,45), (24,54), (5,30)], [(24,55), (50,50)], [(64,88), (64,57), (3,3), (3,4)], [(3,10), (23,6), (3,5), (23,31)], [(3,10), (23,45), (23,6), (3,5)], [(64,9), (64,26), (64,27), (3,2)], [(77,10), (3,3), (77,7)], [(3,10), (3,5), (3,3), (24,5)], [(3,9), (3,8), (3,10), (5,9)]]

private def x12_2 : List (List Route) := [[(3,9), (3,12), (5,9), (3,54)], [(3,9), (10,8), (3,8)], [(3,10), (3,8), (3,9), (17,8)], [(3,55), (3,10), (24,9)], [(3,13), (40,42), (40,30)], [(5,45), (40,30), (5,26)], [(61,10), (61,7), (61,8), (3,44)], [(64,46), (3,9), (64,9), (3,15)], [(64,88), (64,9), (3,9), (3,15)], [(3,13), (39,18), (39,12)], [(4,10), (3,9)], [(3,27), (3,54)], [(3,27), (3,18), (3,54)], [(3,10), (3,5), (3,7), (24,5)], [(3,10), (17,5), (3,9)], [(3,10), (17,9), (3,9)]]

private def x12_3 : List (List Route) := [[(3,10), (64,45), (64,46)], [(61,10), (3,10), (61,7)], [(3,10), (3,13), (40,42), (40,10)], [(61,6), (19,45), (61,5)], [(3,13), (3,9), (39,6)], [(3,13), (3,9), (39,12)], [(3,13), (3,18), (40,42)], [(3,13), (3,22), (3,67), (40,12)], [(3,13), (26,57), (3,18)], [(3,13), (61,6)], [(3,27), (3,30), (26,45)], [(3,10), (64,56), (3,34)], [(39,26), (3,6), (39,54)], [(3,10), (24,7), (3,7)], [(39,26), (3,10), (39,45), (3,34)], [(52,8), (52,54), (15,5)]]

private def x12_4 : List (List Route) := [[(52,35), (52,8), (17,18)], [(17,18), (17,35), (15,5)], [(30,10), (2,6), (2,3)], [(52,8), (68,8), (52,9)], [(5,65), (5,42), (24,45), (5,43)], [(3,10), (13,67)], [(22,10), (5,72), (22,57)], [(3,6), (3,5), (6,47)], [(10,43), (10,5), (72,12), (72,53)], [(3,6), (39,56), (39,65)], [(29,10), (29,5), (29,7), (3,5)], [(64,26), (64,65), (3,6)], [(3,10), (39,71), (3,35)], [(3,10), (3,36), (51,62), (51,31)], [(3,10), (24,9), (24,10)], [(5,9), (5,72), (3,9)]]

private def x12_5 : List (List Route) := [[(17,9), (17,35), (3,9)], [(3,10), (29,5), (3,7)], [(5,46), (5,57), (75,3)], [(3,10), (2,5)], [(3,10), (24,18)], [(3,10), (51,25), (3,35)], [(3,10), (51,6)], [(5,67), (2,9), (5,72)], [(5,90), (77,46), (5,72)], [(52,10), (52,5), (53,9)], [(3,10), (52,10), (52,70), (52,8)], [(52,10), (17,42), (17,30)], [(3,27), (39,6)], [(61,10), (52,9), (61,14), (61,44)], [(3,6), (61,10), (61,12), (61,54)], [(3,10), (3,5), (52,10), (3,7)]]

private def x12_6 : List (List Route) := [[(52,43), (52,5), (3,9)], [(3,9), (52,7), (3,7)], [(29,10), (3,9), (29,54)], [(3,10), (43,42)], [(52,10), (3,10), (52,5), (52,7)], [(52,10), (2,25), (52,35)], [(61,10), (61,5), (61,7), (52,5)], [(3,19), (3,30), (3,18), (26,57)], [(3,6), (3,26), (4,8)], [(61,27), (61,42), (27,5)], [(3,6), (42,67), (3,5)], [(3,9), (4,55)], [(3,9), (4,30)], [(3,9), (3,22), (3,15), (39,6)], [(61,18), (3,18)], [(3,47), (3,18), (40,42), (3,28)]]

private def x12_7 : List (List Route) := [[(3,9), (52,6), (3,26), (3,22)], [(61,18), (3,55)], [(3,46), (40,30), (3,27)], [(61,18), (3,55), (61,7)], [(39,26), (39,58), (10,6), (39,45)], [(17,42), (17,18)], [(3,10), (72,30)], [(5,42), (5,9)], [(33,10), (33,51), (33,7), (61,14)], [(72,55), (15,50)], [(3,10), (32,72), (3,57)], [(17,42), (17,70), (17,67), (22,10)], [(33,51), (69,85), (69,58), (33,40)], [(33,10), (33,34), (77,26), (77,55)], [(33,10), (33,34), (77,26), (77,56)], [(10,10), (10,8), (12,9)]]

private def x12_8 : List (List Route) := [[(17,18), (17,10)], [(3,10), (29,9), (3,8)], [(17,10), (17,70), (17,8)], [(17,10), (17,5), (17,70)], [(17,72), (17,80), (17,78), (69,71)], [(77,55), (77,56), (3,79), (77,65)], [(17,70), (17,10), (17,9), (3,5)], [(5,72), (22,10), (5,70), (22,75)], [(17,55), (75,10)], [(5,9), (3,5), (5,72), (5,93)], [(17,10), (17,9), (10,7)], [(17,10), (17,42), (17,5)], [(3,72), (3,10), (39,14)], [(5,9), (5,96), (3,5)], [(3,57), (3,10), (5,9)], [(3,57), (3,10), (64,63), (64,62)]]

private def x12_9 : List (List Route) := [[(17,42), (40,10), (17,30)], [(29,10), (2,6), (29,5), (2,31)], [(3,10), (2,9)], [(29,10), (29,8), (31,9)], [(3,10), (3,5), (3,70)], [(3,10), (3,42), (3,5)], [(3,46), (3,70), (31,26)], [(3,81), (3,15), (3,54)], [(3,46), (3,45), (3,26)], [(12,88), (3,5), (12,72)], [(3,43), (3,5), (42,45)], [(3,10), (42,26), (3,8), (3,5)], [(3,42), (3,10), (3,30), (25,57)], [(3,43), (29,13), (3,5)], [(3,47), (17,5), (3,8)], [(3,10), (3,69), (61,13), (3,5)]]

private def x12_10 : List (List Route) := [[(3,47), (3,55), (2,13)], [(43,9), (43,65), (43,18)], [(3,46), (2,26), (3,47)], [(29,13), (52,10), (52,35)], [(62,10), (62,47), (29,13), (62,49)], [(29,10), (36,67)], [(29,10), (76,6)], [(42,9), (1,10), (42,79)], [(3,67), (3,30), (3,5)], [(19,14), (19,26), (61,6)], [(3,9), (3,45), (38,6)], [(3,9), (39,50), (3,45)], [(3,9), (3,47), (61,6), (3,54), (3,15)], [(3,9), (3,81), (3,55), (3,15), (39,77)], [(19,9), (61,6), (19,27), (19,26)], [(3,46), (39,51), (3,45)]]

private def x12_11 : List (List Route) := [[(3,46), (39,6), (3,29), (3,47)], [(3,48), (62,57), (3,47)], [(26,70), (26,27), (3,31)], [(36,30), (36,67), (36,29)], [(19,45), (26,26)], [(39,45), (39,26), (3,40), (39,9)], [(39,8), (39,43), (39,5), (24,44)], [(52,10), (24,27), (52,30)], [(33,10), (11,10)], [(5,67), (5,82), (35,31)], [(35,45), (35,30), (33,7)], [(65,70), (35,9), (35,79)], [(40,10), (40,8), (40,70)], [(3,55), (35,26)], [(52,10), (52,7), (24,14)], [(68,10), (68,51), (68,7), (29,14)]]

private def x12_12 : List (List Route) := [[(62,30), (39,5), (39,8), (62,49)], [(3,42), (3,30), (77,42), (3,8)], [(77,42), (77,30), (77,10), (62,35)], [(11,51), (11,10), (11,7), (22,5)], [(69,26), (22,51), (22,9), (22,40), (69,55)], [(31,26), (3,54), (31,45), (31,30)], [(72,10), (17,10)], [(17,42), (17,10), (11,8)], [(52,8), (10,43), (52,43), (52,5)], [(53,88), (3,57), (53,72), (3,8)], [(52,10), (52,8), (53,9)], [(17,10), (10,5)], [(77,46), (77,70), (53,26)], [(43,67), (43,82), (3,55)], [(43,67), (43,30), (69,45)], [(52,10), (52,8), (52,7), (8,40)]]

private def x12_13 : List (List Route) := [[(3,55), (3,65), (43,70)], [(52,7), (19,30), (52,5)], [(59,10), (3,56), (59,34)], [(3,65), (3,56), (52,34)], [(39,45), (30,10), (39,5)], [(29,5), (11,30), (29,8), (11,49)], [(17,42), (17,70), (43,83)], [(77,26), (77,54), (8,6)], [(33,10), (53,45), (53,67)], [(3,42), (77,42), (77,8)], [(51,45), (15,10), (51,5)], [(77,26), (77,55), (29,6), (77,45), (77,58)], [(69,45), (69,58), (14,6), (69,55)], [(17,10), (43,72), (17,42), (17,27)], [(29,10), (52,10), (52,35), (29,16)], [(43,65), (43,30), (29,16)]]

private def x12_14 : List (List Route) := [[(2,6), (51,6), (2,39), (51,39)], [(28,26), (28,16), (39,40)], [(19,45), (19,54), (19,26), (74,6)], [(3,43), (10,30), (3,30)], [(29,12), (52,6), (29,52)], [(3,43), (3,26), (59,1), (3,44)], [(3,67), (3,52), (3,30), (3,54), (26,45)], [(3,45), (3,58), (52,6)], [(3,65), (3,58), (3,84), (52,34)], [(3,45), (3,58), (52,6), (3,55)], [(43,13), (3,30)], [(3,6), (3,7), (24,7)], [(3,18), (24,7), (3,7)], [(3,18), (24,45)], [(3,10), (3,67), (3,42), (24,45)], [(3,18), (24,6), (3,10)]]

private def x12_15 : List (List Route) := [[(61,18), (17,12), (61,9), (61,19)], [(3,18), (24,3), (3,26)], [(3,27), (3,10), (3,70), (24,33)], [(3,27), (24,45), (3,42)], [(61,9), (3,10), (61,26), (61,33)], [(3,10), (3,68), (24,6), (3,42)], [(61,26), (61,19), (10,42), (61,31)], [(42,9), (3,6), (42,29), (42,65)], [(3,18), (3,27), (42,58)], [(3,18), (3,68), (3,67), (26,88)], [(1,10), (61,27), (61,9)], [(3,45), (3,26), (3,46), (28,9)], [(3,27), (3,73), (61,6)], [(3,9), (6,57), (6,70)], [(3,10), (3,18), (24,45)], [(3,9), (3,10), (3,7), (29,13)]]

private def x12_16 : List (List Route) := [[(3,10), (3,18), (5,46), (2,60)], [(3,47), (3,10), (2,9)], [(61,13), (29,18)], [(29,10), (3,9)], [(3,9), (10,70), (3,10)], [(61,13), (3,10), (61,16)], [(53,45), (29,10), (53,46)], [(61,13), (61,16), (53,9)], [(29,13), (53,72), (29,3)], [(53,26), (24,6), (53,31)], [(65,9), (65,57)], [(29,10), (29,36), (76,31), (76,62)], [(53,45), (24,6)], [(3,42), (24,45), (3,10), (3,47)], [(1,10), (24,6), (24,7)], [(61,13), (61,9), (10,71), (61,32)]]

private def x12_17 : List (List Route) := [[(61,18), (61,27), (3,26)], [(3,9), (17,10), (17,9)], [(29,10), (3,9), (3,10)], [(3,47), (0,3), (3,10)], [(29,12), (29,30), (19,27)], [(19,42), (19,9)], [(42,9), (42,74), (9,37)], [(42,74), (42,18), (2,37)], [(26,70), (43,8)], [(19,18), (19,10), (19,43)], [(19,65), (19,14), (42,6)], [(3,9), (61,18), (3,45)], [(42,43), (3,26), (42,5)], [(1,10), (1,55), (26,9)], [(19,67), (19,30), (19,52), (19,54), (10,45)], [(1,10), (10,43), (10,67)]]

private def x12_18 : List (List Route) := [[(3,42), (26,45), (3,43)], [(53,88), (53,9), (17,12)], [(5,88), (43,47), (43,43)], [(43,9), (43,57)], [(3,57), (43,35), (3,35)], [(43,42), (43,30), (3,35), (43,8)], [(3,72), (25,10), (25,57)], [(43,52), (43,30), (43,65), (24,6)], [(3,69), (54,57), (3,26)], [(62,10), (62,42), (3,43)], [(62,10), (3,69), (62,47), (62,55)], [(62,10), (3,70), (62,47)], [(19,65), (19,58), (19,84), (67,34)], [(17,10), (62,10), (17,12)], [(53,45), (53,74), (10,43), (53,18)], [(17,13), (62,42), (62,30)]]

private def x12_19 : List (List Route) := [[(61,27), (3,6), (61,18)], [(3,9), (6,20)], [(3,18), (3,9), (3,27)], [(3,9), (3,6), (4,47)], [(3,46), (3,72), (61,6), (3,68)], [(3,9), (20,42), (20,20)], [(43,67), (3,9), (3,20)], [(3,47), (3,9), (43,9)], [(3,9), (3,18), (3,27), (42,74)], [(3,47), (3,78), (3,18), (65,46)], [(3,9), (3,45), (3,46), (73,42)], [(61,13), (3,9), (3,57)], [(3,9), (3,45), (3,46), (42,71)], [(3,46), (61,13), (3,57), (61,60)], [(26,72), (3,72)], [(3,72), (3,46), (53,62), (53,61)]]

private def x12_20 : List (List Route) := [[(1,10), (76,63), (76,31)], [(0,13), (3,68), (3,47)], [(3,9), (3,72), (42,9), (42,72)], [(3,88), (3,57), (59,4), (59,3)], [(3,72), (3,88), (53,6), (53,31)], [(62,10), (62,18), (3,57)], [(3,72), (62,27), (62,42)], [(1,10), (0,9)], [(62,47), (3,26), (62,10)], [(62,42), (53,45), (62,10), (62,47)], [(43,13), (3,20), (3,64)], [(43,13), (1,10)], [(3,18), (3,43), (12,88)], [(3,18), (3,43), (5,9)], [(3,18), (3,43), (10,72)], [(3,18), (3,70)]]

private def x12_21 : List (List Route) := [[(3,18), (3,42)], [(3,18), (3,70), (42,26)], [(3,18), (3,42), (25,69)], [(3,72), (3,42), (61,39)], [(19,27), (61,29), (19,18), (19,9)], [(42,81), (42,55), (42,15), (1,77)], [(19,18), (19,70)], [(28,27), (3,9), (28,30)], [(1,10), (1,70), (3,9), (1,8)], [(19,10), (19,70), (19,5)], [(5,64), (3,9)], [(5,64), (43,27), (43,6), (5,46)], [(65,9), (65,18), (16,29), (65,27)], [(3,47), (2,9)], [(65,9), (65,47), (65,65), (62,9)], [(16,6), (43,27), (43,20)]]

private def x12_22 : List (List Route) := [[(62,10), (53,9), (62,19)], [(3,72), (25,10), (3,70), (25,75)], [(0,6), (3,42), (0,5)], [(3,43), (61,13), (3,9)], [(1,57), (31,72), (1,10)], [(42,18), (42,43), (19,28)], [(42,43), (42,5), (19,12)], [(19,78), (65,67), (19,9)], [(19,47), (19,15), (19,54)], [(1,10), (1,78), (74,10), (1,55)], [(19,27), (19,18), (19,54)], [(62,9), (43,9), (62,10), (62,8)], [(19,67), (62,9), (62,42)], [(43,10), (19,42)], [(3,74), (3,45), (41,6)], [(3,74), (42,9), (42,57)]]

private def x12_23 : List (List Route) := [[(3,45), (3,9), (3,74), (41,37)], [(3,9), (3,93), (3,72), (1,5)], [(3,9), (3,45), (42,43), (3,74)], [(3,88), (3,9), (73,12)], [(3,9), (3,96), (1,5)], [(3,88), (3,72), (1,5)], [(43,9), (66,20), (43,6)], [(62,47), (3,72), (62,10)], [(19,20), (0,5), (19,42)], [(72,27), (5,43)], [(17,10), (17,18), (10,6)], [(72,52), (72,65), (3,57), (72,30)], [(29,9), (72,65), (29,6)], [(17,42), (17,78), (17,79), (43,86), (43,45)], [(3,76), (3,79), (36,76), (36,79)], [(17,10), (10,9)]]

private def x12_24 : List (List Route) := [[(3,72), (3,78), (3,80), (53,71)], [(3,42), (3,78), (3,79), (65,45), (65,86)], [(17,10), (72,65), (17,79)], [(30,10), (2,6), (2,7)], [(3,42), (3,70), (65,83)], [(5,74), (72,13), (5,88), (5,93)], [(17,10), (17,18), (10,9)], [(17,10), (17,18), (10,45)], [(29,10), (29,34), (72,26), (72,55)], [(53,88), (3,57), (53,72), (3,43)], [(43,82), (43,47), (2,6), (43,84)], [(42,9), (10,26), (42,26)], [(19,46), (19,72), (10,26)], [(3,45), (31,30)], [(3,43), (3,45), (10,26)], [(42,45), (3,43), (42,9), (42,26)]]

private def x12_25 : List (List Route) := [[(42,43), (42,9), (29,10)], [(43,57), (43,47), (3,43)], [(3,43), (42,74), (42,45), (42,18)], [(3,47), (3,70), (2,74)], [(29,13), (73,30), (73,42)], [(3,45), (31,42), (31,43)], [(76,45), (76,31), (76,9), (31,43)], [(43,55), (31,35)], [(74,10), (74,8), (31,43), (74,7)], [(43,55), (43,54), (26,42)], [(42,9), (42,6), (42,38), (1,54)], [(3,82), (3,47), (42,6), (3,84)], [(36,79), (36,9), (36,30), (34,9)], [(13,70), (5,70), (13,96), (5,96)], [(2,9), (5,57), (5,70)], [(13,80), (13,96), (2,6), (13,70)]]

private def x12_26 : List (List Route) := [[(53,26), (53,65), (29,6)], [(43,26), (43,65), (33,34), (33,1)], [(17,10), (17,47), (10,45)], [(29,10), (29,34), (72,26), (72,56)], [(17,42), (17,20), (10,45)], [(2,6), (29,5), (2,45)], [(17,42), (2,9), (17,20)], [(62,9), (43,9), (62,54)], [(43,9), (43,10), (45,9)], [(62,46), (62,70), (31,35)], [(2,6), (53,57), (53,88)], [(65,65), (65,66), (3,72), (3,42)], [(53,26), (53,56), (0,6)], [(43,56), (0,6), (43,65)], [(73,30), (73,8), (73,35), (76,9)], [(3,88), (42,43), (3,57)]]

private def x12_27 : List (List Route) := [[(62,42), (3,72), (62,20)], [(3,88), (3,72), (54,57), (54,43)], [(54,57), (54,50), (62,10), (62,68)], [(42,9), (17,10), (42,6)], [(43,9), (2,6), (43,57)], [(43,9), (43,18), (2,29), (43,27)], [(73,30), (1,55), (73,42)], [(19,47), (19,46), (45,46)], [(3,57), (53,6), (3,88)], [(19,29), (21,20)], [(59,13), (59,18), (9,74)], [(3,9), (44,102), (3,6)], [(3,9), (6,95), (4,20)], [(3,9), (21,64), (20,20)], [(3,9), (3,46), (3,67), (1,9)], [(3,9), (3,87), (66,105), (66,20)]]

private def x12_28 : List (List Route) := [[(19,67), (62,9), (62,20)], [(3,9), (45,67), (3,78)], [(3,9), (59,9), (3,46), (59,15)], [(3,9), (1,9), (3,46), (3,88)], [(3,88), (44,74), (3,46)], [(19,67), (62,9)], [(0,13), (46,20), (46,64)], [(1,47), (0,9), (1,10)], [(1,47), (0,9), (3,64)], [(3,64), (18,9), (1,20)], [(3,88), (59,13), (3,9), (59,15)], [(19,29), (62,20), (19,67), (62,64)], [(59,13), (62,68), (62,47)], [(3,9), (3,74), (44,100), (44,9)], [(59,13), (3,74)], [(59,13), (3,74), (3,9)]]

private def x12_29 : List (List Route) := [[(3,9), (3,88), (44,100), (44,9)], [(3,88), (1,9)], [(19,59), (56,43), (19,23)], [(45,9), (3,67)], [(19,13), (45,106), (19,59), (45,20)], [(28,13), (44,43), (28,17)], [(3,9), (59,13), (3,100), (3,74), (59,15)], [(44,74), (3,88), (3,100)], [(3,9), (44,100), (3,100), (44,9)], [(19,47), (45,95), (19,9), (45,9)], [(19,67), (19,87), (46,20), (46,105)], [(3,9), (3,95), (45,20)], [(3,9), (3,96), (1,9)], [(28,13), (28,17), (44,74)], [(3,74), (5,100), (10,57)], [(19,18), (45,106), (45,88), (19,67), (19,68)]]

private def x12_30 : List (List Route) := [[(73,13), (9,6)], [(73,13), (29,10)], [(3,80), (3,96), (7,6), (3,43)], [(19,42), (19,18), (8,69)], [(19,42), (19,10), (19,30), (73,65)], [(3,74), (44,88), (44,100)], [(19,13), (45,106), (45,57)], [(3,88), (3,43), (44,99)], [(3,57), (5,100), (3,43), (2,91)], [(5,95), (3,20), (2,9)], [(19,64), (17,20), (2,9)], [(17,47), (19,64), (16,9)], [(3,57), (3,43), (44,101), (44,92)], [(3,88), (3,70), (10,78)], [(62,27), (3,43)], [(62,46), (3,70), (62,27)]]

private def x12_31 : List (List Route) := [[(0,6), (0,7), (25,7)], [(3,94), (3,43), (44,99)], [(19,78), (16,9), (19,67), (17,20)], [(19,47), (19,30), (45,43)], [(62,47), (62,30)], [(73,52), (73,30), (0,6), (73,65)], [(62,48), (0,6), (62,47), (62,54)], [(45,57), (19,47), (19,18), (19,28)], [(19,10), (19,18), (7,9)], [(19,47), (19,78), (45,46), (19,18)], [(19,18), (19,10), (7,45)], [(56,74), (56,45), (3,93)], [(3,88), (3,57), (44,100), (44,91)], [(3,88), (7,9), (3,96)], [(45,78), (45,95), (45,9), (3,20)], [(3,78), (3,57), (45,57)]]

private def x12_32 : List (List Route) := [[(45,78), (3,57), (45,9)], [(3,88), (45,47), (45,43)], [(10,88), (3,57), (10,43)], [(3,57), (0,9), (3,70)], [(3,57), (10,74), (29,15)], [(31,13), (3,57), (29,15)], [(19,13), (45,88), (45,104)], [(73,13), (3,43), (73,18)], [(73,13), (45,57), (73,18)], [(56,88), (56,102), (2,6)], [(31,19), (56,88), (56,104), (31,68)], [(3,74), (56,74), (3,103), (56,103)], [(19,13), (45,106), (19,59), (45,57)], [(3,78), (3,96), (7,45)], [(3,88), (3,57), (3,104), (44,100), (44,91)], [(3,78), (3,57), (45,95), (3,95), (45,57)]]

private def x12_33 : List (List Route) := [[(3,95), (45,95), (45,9), (3,20)], [(3,78), (3,95), (45,9)], [(0,6), (0,9), (3,57)], [(19,42), (0,9), (19,20)], [(3,78), (3,94), (55,91), (3,102), (55,99)], [(56,88), (56,9), (9,100), (9,9)], [(3,57), (3,88), (56,57), (3,104), (56,104)], [(62,59), (3,95), (3,20), (62,13)], [(3,57), (46,57), (3,105), (46,105)], [(62,13), (3,106), (62,59), (3,20)], [(62,13), (3,106), (3,57)], [(45,57), (3,95), (3,88)], [(0,6), (47,96)], [(62,18), (62,27), (62,9), (0,6)], [(19,59), (47,95), (19,17), (47,104)], [(3,95), (47,95), (3,100), (47,100)]]

private def x12_34 : List (List Route) := [[(19,47), (48,105), (48,106), (19,87)], [(19,59), (19,17), (57,100), (57,99)], [(3,96), (60,13), (60,17)], [(3,102), (47,100), (47,102), (3,104)], [(3,95), (0,9), (1,20)], [(1,57), (0,9), (19,20)], [(28,17), (58,106), (28,59), (58,104)], [(60,59), (60,17), (9,100), (9,99)], [(63,47), (3,106), (63,87), (3,105)], [(3,107), (49,107)]]

private def parts12 : ℕ → List (List Route)
  | 0 => x12_0
  | 1 => x12_1
  | 2 => x12_2
  | 3 => x12_3
  | 4 => x12_4
  | 5 => x12_5
  | 6 => x12_6
  | 7 => x12_7
  | 8 => x12_8
  | 9 => x12_9
  | 10 => x12_10
  | 11 => x12_11
  | 12 => x12_12
  | 13 => x12_13
  | 14 => x12_14
  | 15 => x12_15
  | 16 => x12_16
  | 17 => x12_17
  | 18 => x12_18
  | 19 => x12_19
  | 20 => x12_20
  | 21 => x12_21
  | 22 => x12_22
  | 23 => x12_23
  | 24 => x12_24
  | 25 => x12_25
  | 26 => x12_26
  | 27 => x12_27
  | 28 => x12_28
  | 29 => x12_29
  | 30 => x12_30
  | 31 => x12_31
  | 32 => x12_32
  | 33 => x12_33
  | 34 => x12_34
  | _ => []

private def tree12 : List (ℕ × ℕ) := [(0,8), (0,2), (8,7), (2,1), (7,16), (7,10), (1,4), (16,14), (16,15), (10,9), (4,3), (14,22), (15,24), (15,18), (9,12), (3,6), (22,20), (22,21), (24,23), (18,17), (12,11), (6,5), (21,28), (23,29), (23,25), (17,19), (11,13), (28,26), (28,27), (26,31), (27,32), (31,30), (30,33)]

private def L12 : Layer := regionLayer v12 34 (registered b12)

private def v13 : Array Plane := #[⟨(0,2,(-2)),by decide⟩, ⟨(0,2,(-1)),by decide⟩, ⟨(0,3,(-3)),by decide⟩, ⟨(0,3,(-2)),by decide⟩, ⟨(0,4,(-4)),by decide⟩, ⟨(0,4,(-3)),by decide⟩, ⟨(0,5,(-5)),by decide⟩, ⟨(0,5,(-4)),by decide⟩, ⟨(0,6,(-5)),by decide⟩, ⟨(1,2,(-3)),by decide⟩, ⟨(1,2,(-2)),by decide⟩, ⟨(1,3,(-4)),by decide⟩, ⟨(1,3,(-3)),by decide⟩, ⟨(1,4,(-5)),by decide⟩, ⟨(1,4,(-4)),by decide⟩, ⟨(1,5,(-5)),by decide⟩, ⟨(2,1,(-3)),by decide⟩, ⟨(2,1,(-2)),by decide⟩, ⟨(2,2,(-4)),by decide⟩, ⟨(2,2,(-3)),by decide⟩, ⟨(2,3,(-5)),by decide⟩, ⟨(2,3,(-4)),by decide⟩, ⟨(2,4,(-5)),by decide⟩, ⟨(3,0,(-3)),by decide⟩, ⟨(3,0,(-2)),by decide⟩, ⟨(3,1,(-4)),by decide⟩, ⟨(3,1,(-3)),by decide⟩, ⟨(3,2,(-5)),by decide⟩, ⟨(3,2,(-4)),by decide⟩, ⟨(3,3,(-5)),by decide⟩, ⟨(4,0,(-4)),by decide⟩, ⟨(4,0,(-3)),by decide⟩, ⟨(4,1,(-5)),by decide⟩, ⟨(4,1,(-4)),by decide⟩, ⟨(4,2,(-5)),by decide⟩, ⟨(5,0,(-5)),by decide⟩, ⟨(5,0,(-4)),by decide⟩, ⟨(5,1,(-5)),by decide⟩, ⟨(6,0,(-5)),by decide⟩, ⟨((-1),2,(-1)),by decide⟩, ⟨((-1),3,(-2)),by decide⟩, ⟨((-1),4,(-3)),by decide⟩, ⟨((-1),5,(-4)),by decide⟩, ⟨((-1),6,(-5)),by decide⟩, ⟨(0,1,(-1)),by decide⟩, ⟨(0,6,(-6)),by decide⟩, ⟨(1,1,(-2)),by decide⟩, ⟨(1,5,(-6)),by decide⟩, ⟨(2,0,(-2)),by decide⟩, ⟨(2,4,(-6)),by decide⟩, ⟨(3,(-1),(-2)),by decide⟩, ⟨(3,3,(-6)),by decide⟩, ⟨(4,(-1),(-3)),by decide⟩, ⟨(4,2,(-6)),by decide⟩, ⟨(5,(-1),(-4)),by decide⟩, ⟨(5,1,(-6)),by decide⟩, ⟨(6,(-1),(-5)),by decide⟩, ⟨(6,0,(-6)),by decide⟩]

private def b13 : Registry := ⟨108, 0x3ffd3e7dfe01ffe9f1e0d00fef0e9d1a006f7e3d1e0c03debd78b0681ff79f5e8d00b78f160c1205bd6bf1e0d03fef47830180ffe9f3e3d007fbd1e0c0607fdebf5e0003fef7ebc1a00bd7ab478b4067af1ebc5801bc78b060300def478b07804ffbfff800067fcf9f16003ffe3d1e0f01fbd3a74e8009ffefc681000f7f5e3c18006bebd5af40035fdf8f00001f7ef57bf000fbd7ebd7a0273e3f7eb40039f7fff0000fff8f7ead000d3f5e3d78004387cfefd0021c3e7f1e80ff5e3c78b4006fdfff4000077e7d7e3f0039f178f1e809cf9f5f83c00efcf8f47a002d7fffe0001bff5efd780003dffdf800005fdfaf46807ffffde8500004bffbf1e80025efc783c0012dfe3c0600085af7e3f0004bfefdfe0000fefd78f005ef4f9f7f800037ff5e2c0001f7fff0e8000fbf5ead000068fefc780003ffffaf00021c3e3f7e8010e1f1ebf400070f9f5e801adfff7a3c003ef7e7dfa006b7bfdf8f400ffd7e3c1e0003e7f5e2c0139f1eaf1f809cf9ffef4000034fffcaa000387c7ebf0016bd78f0780435ebd78f4025af1e3c5e0001a7dfe1f0011d3ebf1f800041f3fbfc0012d7e3c1e00016fffe470001fff8f018000fff7ff40037bf7ef5e800017fffeb40016bffbf1e000bfefc78340010f5ebd7e000c78f1e3f0000b7ffffa00005bf7fff4006bd7ef5e002f7efde9f00004b7fff2a800f5afffaf40002b5ffffa00014ff7e3f0000fd6bffe00435ffd78b00010fdffdfa000167ffff5000001e3f7f800879f7fff4037bd7afdfa0003e3f7e3d0018f1ebf0f804b5abd7afc0003d5efdfa000042dfffd0000216ff7f8000543d7ff00000059fffe000000bffff⟩

private def m13 : Array Move := #[⟨0,0,0,[(2,0), (3,1), (4,2), (5,3), (6,4), (7,5), (8,7), (9,8), (11,9), (12,10), (13,11), (14,12), (15,14), (18,16), (19,17), (20,18), (21,19), (22,21), (25,23), (27,24), (28,25), (29,27), (30,29), (31,30), (32,31), (33,32), (34,34), (35,36), (36,37), (37,39), (38,42), (45,6), (47,13), (49,20), (51,26), (53,33), (55,38), (57,41)]⟩, ⟨0,0,1,[(0,0), (1,1), (2,2), (3,3), (4,4), (5,5), (6,6), (7,7), (9,9), (10,10), (11,11), (12,12), (13,13), (14,14), (15,15), (16,16), (17,17), (18,18), (19,19), (20,20), (21,21), (22,22), (23,23), (25,24), (26,25), (27,26), (28,27), (29,28), (30,31), (31,32), (32,33), (33,34), (34,35), (35,38), (36,39), (37,40), (38,43), (46,8), (52,29), (54,36), (56,41)]⟩, ⟨0,1,0,[(0,8), (2,9), (3,10), (4,11), (5,12), (6,13), (7,14), (8,15), (9,16), (10,17), (11,18), (12,19), (13,20), (14,21), (15,22), (16,23), (18,24), (19,25), (20,26), (21,27), (22,28), (23,29), (24,30), (25,31), (26,32), (27,33), (28,34), (29,35), (30,36), (31,37), (32,38), (33,39), (34,40), (35,41), (36,42), (37,43), (38,44), (40,0), (41,2), (42,4), (43,6)]⟩, ⟨0,1,1,[(0,9), (1,10), (2,11), (3,12), (4,13), (5,14), (7,15), (9,18), (10,19), (11,20), (12,21), (14,22), (16,24), (17,25), (18,26), (19,27), (21,28), (23,31), (24,32), (25,33), (26,34), (28,35), (30,38), (31,39), (33,40), (36,43), (39,0), (40,2), (41,4), (42,6), (44,8), (46,16), (48,23), (50,29), (52,36), (54,41)]⟩, ⟨1,-1,7,[(9,2), (10,5), (11,0), (12,3), (14,1), (16,11), (17,14), (18,9), (19,12), (20,8), (21,10), (23,20), (24,22), (25,18), (26,21), (27,16), (28,19), (29,17), (30,26), (31,28), (32,24), (33,27), (34,25), (35,33), (36,35), (37,34), (38,40), (46,4), (48,13), (53,23), (55,31), (57,38)]⟩, ⟨1,0,5,[(0,0), (1,3), (3,1), (9,8), (10,10), (16,16), (17,19), (19,17), (23,24), (24,27), (25,23), (26,25), (30,31), (31,34), (32,29), (33,32), (34,30), (35,36), (36,39), (37,37), (38,42), (44,2), (46,9), (48,18), (50,26), (52,33), (54,38), (56,41)]⟩, ⟨1,0,6,[(0,2), (1,5), (2,0), (3,3), (5,1), (9,9), (10,12), (11,8), (12,10), (16,18), (17,21), (18,16), (19,19), (21,17), (23,26), (24,28), (25,24), (26,27), (27,23), (28,25), (30,33), (31,35), (32,31), (33,34), (34,32), (35,38), (36,40), (37,39), (38,43), (44,4), (46,11), (48,20), (53,29), (55,36), (57,41)]⟩, ⟨1,0,7,[(0,4), (1,7), (2,2), (3,5), (4,0), (5,3), (7,1), (9,11), (10,14), (11,9), (12,12), (13,8), (14,10), (16,20), (17,22), (18,18), (19,21), (20,16), (21,19), (22,17), (25,26), (26,28), (27,24), (28,27), (29,25), (32,33), (33,35), (34,34), (37,40), (44,6), (46,13), (51,23), (53,31), (55,38)]⟩, ⟨1,1,5,[(0,9), (1,12), (2,8), (3,10), (9,16), (10,19), (12,17), (16,24), (17,27), (18,23), (19,25), (23,33), (24,35), (25,31), (26,34), (27,29), (28,32), (29,30), (30,38), (31,40), (32,36), (33,39), (34,37), (35,41), (36,43), (37,42), (38,44), (39,2), (40,0), (44,11), (46,18), (48,26)]⟩, ⟨1,1,6,[(0,11), (1,14), (2,9), (3,12), (4,8), (5,10), (9,18), (10,21), (11,16), (12,19), (14,17), (16,26), (17,28), (18,24), (19,27), (20,23), (21,25), (25,33), (26,35), (27,31), (28,34), (29,32), (32,38), (33,40), (34,39), (37,43), (39,4), (40,2), (41,0), (44,13), (46,20), (51,29), (53,36), (55,41)]⟩, ⟨1,1,7,[(0,13), (1,15), (2,11), (3,14), (4,9), (5,12), (6,8), (7,10), (9,20), (10,22), (11,18), (12,21), (13,16), (14,19), (15,17), (18,26), (19,28), (20,24), (21,27), (22,25), (27,33), (28,35), (29,34), (34,40), (39,6), (40,4), (41,2), (42,0), (49,23), (51,31), (53,38)]⟩, ⟨2,-2,3,[(0,0), (1,1), (2,9), (3,10), (4,18), (5,19), (6,26), (7,27), (8,35), (9,2), (10,3), (11,11), (12,12), (13,20), (14,21), (15,28), (18,4), (19,5), (20,13), (21,14), (22,22), (27,6), (28,7), (29,15), (40,8), (41,16), (42,24), (43,33)]⟩, ⟨2,-1,1,[(4,23), (6,31), (7,32), (8,39), (9,8), (11,16), (12,17), (13,24), (14,25), (15,34), (16,0), (17,1), (18,9), (19,10), (20,18), (21,19), (22,27), (25,2), (26,3), (27,11), (28,12), (29,21), (32,4), (33,5), (34,14), (37,7), (42,29), (43,36), (45,38), (47,33), (49,26), (51,20), (53,13), (55,6)]⟩, ⟨2,-1,2,[(0,8), (2,16), (3,17), (4,24), (5,25), (6,33), (7,34), (8,40), (9,9), (10,10), (11,18), (12,19), (13,26), (14,27), (15,35), (16,2), (17,3), (18,11), (19,12), (20,20), (21,21), (22,28), (25,4), (26,5), (27,13), (28,14), (29,22), (32,6), (33,7), (34,15), (41,23), (42,31), (43,38), (46,0)]⟩, ⟨2,0,0,[(4,29), (5,30), (6,36), (7,37), (8,42), (11,23), (13,31), (14,32), (15,39), (16,8), (18,16), (19,17), (20,24), (21,25), (22,34), (23,0), (24,1), (25,9), (26,10), (27,18), (28,19), (29,27), (30,2), (31,3), (32,11), (33,12), (34,21), (35,4), (36,5), (37,14), (38,7), (45,41), (47,38), (49,33), (51,26), (53,20), (55,13), (57,6)]⟩, ⟨2,0,1,[(2,23), (4,31), (5,32), (6,38), (7,39), (8,43), (9,16), (10,17), (11,24), (12,25), (13,33), (14,34), (15,40), (16,9), (17,10), (18,18), (19,19), (20,26), (21,27), (22,35), (23,2), (24,3), (25,11), (26,12), (27,20), (28,21), (29,28), (30,4), (31,5), (32,13), (33,14), (34,22), (35,6), (36,7), (37,15), (41,29), (42,36), (43,41), (46,8), (48,0)]⟩, ⟨2,1,0,[(2,29), (3,30), (4,36), (5,37), (6,41), (7,42), (8,44), (9,23), (11,31), (12,32), (13,38), (14,39), (15,43), (16,16), (17,17), (18,24), (19,25), (20,33), (21,34), (22,40), (23,9), (24,10), (25,18), (26,19), (27,26), (28,27), (29,35), (30,11), (31,12), (32,20), (33,21), (34,28), (35,13), (36,14), (37,22), (38,15), (48,8), (50,0), (52,2), (54,4), (56,6)]⟩, ⟨3,-1,6,[(0,11), (1,14), (2,18), (3,21), (4,24), (5,27), (6,31), (7,34), (8,39), (9,9), (10,12), (11,16), (12,19), (13,23), (14,25), (15,32), (16,0), (17,3), (18,8), (19,10), (21,17), (26,1), (39,13), (40,20), (41,26), (42,33), (43,38), (44,4), (45,36), (46,2), (47,29)]⟩, ⟨3,-1,7,[(0,13), (1,15), (2,20), (3,22), (4,26), (5,28), (6,33), (7,35), (8,40), (9,11), (10,14), (11,18), (12,21), (13,24), (14,27), (15,34), (16,2), (17,5), (18,9), (19,12), (20,16), (21,19), (22,25), (25,0), (26,3), (27,8), (28,10), (29,17), (33,1), (44,6), (45,38), (46,4), (47,31), (49,23)]⟩, ⟨3,0,5,[(0,18), (1,21), (2,24), (3,27), (4,31), (5,34), (6,36), (7,39), (8,42), (9,16), (10,19), (11,23), (12,25), (13,29), (14,32), (15,37), (16,8), (17,10), (19,17), (22,30), (24,1), (39,20), (40,26), (41,33), (42,38), (43,41), (44,11), (46,9), (48,0)]⟩, ⟨3,0,6,[(0,20), (1,22), (2,26), (3,28), (4,33), (5,35), (6,38), (7,40), (8,43), (9,18), (10,21), (11,24), (12,27), (13,31), (14,34), (15,39), (16,9), (17,12), (18,16), (19,19), (20,23), (21,25), (22,32), (23,0), (24,3), (25,8), (26,10), (28,17), (31,1), (44,13), (45,41), (46,11), (47,36), (48,2), (49,29)]⟩, ⟨3,0,7,[(9,20), (10,22), (11,26), (12,28), (13,33), (14,35), (15,40), (16,11), (17,14), (18,18), (19,21), (20,24), (21,27), (22,34), (23,2), (24,5), (25,9), (26,12), (27,16), (28,19), (29,25), (30,0), (31,3), (32,8), (33,10), (34,17), (36,1), (46,13), (47,38), (48,4), (49,31), (51,23)]⟩, ⟨3,1,6,[(9,26), (10,28), (11,33), (12,35), (13,38), (14,40), (15,43), (16,18), (17,21), (18,24), (19,27), (20,31), (21,34), (22,39), (23,9), (24,12), (25,16), (26,19), (27,23), (28,25), (29,32), (30,8), (31,10), (33,17), (46,20), (47,41), (48,11), (49,36), (50,2), (51,29), (52,0)]⟩, ⟨4,5,1,[(0,23), (1,32), (9,16), (10,25), (11,8), (12,17), (16,18), (17,27), (18,9), (19,19), (20,0), (21,10), (22,1), (23,20), (24,28), (25,11), (26,21), (27,2), (28,12), (29,3), (30,13), (31,22), (32,4), (33,14), (34,5), (35,6), (36,15), (37,7), (39,29), (44,31), (46,24), (48,26)]⟩, ⟨4,5,2,[(0,24), (1,34), (2,16), (3,25), (4,8), (5,17), (9,18), (10,27), (11,9), (12,19), (13,0), (14,10), (15,1), (16,20), (17,28), (18,11), (19,21), (20,2), (21,12), (22,3), (25,13), (26,22), (27,4), (28,14), (29,5), (32,6), (33,15), (34,7), (39,31), (40,23), (44,33), (46,26)]⟩, ⟨4,5,3,[(0,26), (1,35), (2,18), (3,27), (4,9), (5,19), (6,0), (7,10), (8,1), (9,20), (10,28), (11,11), (12,21), (13,2), (14,12), (15,3), (18,13), (19,22), (20,4), (21,14), (22,5), (27,6), (28,15), (29,7), (39,33), (40,24), (41,16), (42,8)]⟩, ⟨4,6,1,[(0,31), (1,39), (2,23), (3,32), (9,24), (10,34), (11,16), (12,25), (13,8), (14,17), (16,26), (17,35), (18,18), (19,27), (20,9), (21,19), (22,10), (25,20), (26,28), (27,11), (28,21), (29,12), (32,13), (33,22), (34,14), (37,15), (39,36), (40,29), (44,38), (46,33), (49,0), (51,2), (53,4), (55,6)]⟩, ⟨4,6,2,[(0,33), (1,40), (2,24), (3,34), (4,16), (5,25), (6,8), (7,17), (9,26), (10,35), (11,18), (12,27), (13,9), (14,19), (15,10), (18,20), (19,28), (20,11), (21,21), (22,12), (27,13), (28,22), (29,14), (34,15), (39,38), (40,31), (41,23), (47,0), (49,2), (51,4), (53,6)]⟩, ⟨5,5,0,[(0,24), (1,34), (2,18), (3,27), (4,11), (5,21), (6,4), (7,14), (8,7), (9,16), (10,25), (11,9), (12,19), (13,2), (14,12), (15,5), (18,8), (19,17), (20,0), (21,10), (22,3), (29,1), (39,33), (40,26), (41,20), (42,13), (43,6), (44,31), (46,23)]⟩, ⟨5,5,1,[(0,26), (1,35), (2,20), (3,28), (4,13), (5,22), (6,6), (7,15), (9,18), (10,27), (11,11), (12,21), (13,4), (14,14), (15,7), (16,16), (17,25), (18,9), (19,19), (20,2), (21,12), (22,5), (25,8), (26,17), (27,0), (28,10), (29,3), (34,1), (44,33), (46,24), (48,23)]⟩, ⟨5,6,1,[(9,26), (10,35), (11,20), (12,28), (13,13), (14,22), (15,15), (16,24), (17,34), (18,18), (19,27), (20,11), (21,21), (22,14), (23,23), (24,32), (25,16), (26,25), (27,9), (28,19), (29,12), (32,8), (33,17), (34,10), (46,33), (47,6), (48,31), (49,4), (50,29), (51,2), (53,0)]⟩, ⟨6,2,6,[(0,28), (2,27), (3,26), (4,25), (5,24), (7,23), (9,21), (10,20), (11,19), (12,18), (13,17), (14,16), (16,14), (17,13), (18,12), (19,11), (20,10), (21,9), (22,8), (23,7), (24,6), (25,5), (26,4), (27,3), (28,2), (29,0), (40,35), (41,34), (42,32), (43,30), (46,22), (48,15), (51,1)]⟩, ⟨6,3,5,[(0,35), (2,34), (3,33), (4,32), (5,31), (6,30), (7,29), (9,27), (10,26), (11,25), (12,24), (14,23), (16,21), (17,20), (18,19), (19,18), (20,17), (21,16), (23,14), (24,13), (25,12), (26,11), (27,10), (28,9), (29,8), (30,5), (31,4), (32,3), (33,2), (34,0), (40,40), (41,39), (42,37), (46,28), (48,22), (50,15), (52,7), (53,1)]⟩, ⟨6,3,6,[(2,35), (4,34), (5,33), (6,32), (7,31), (8,29), (9,28), (11,27), (12,26), (13,25), (14,24), (15,23), (16,22), (18,21), (19,20), (20,19), (21,18), (22,16), (23,15), (25,14), (26,13), (27,12), (28,11), (29,9), (30,7), (31,6), (32,5), (33,4), (34,2), (41,40), (42,39), (43,37), (45,30), (49,17), (51,10), (53,3)]⟩, ⟨6,4,4,[(0,40), (2,39), (3,38), (4,37), (5,36), (9,34), (10,33), (11,32), (12,31), (13,30), (14,29), (16,27), (17,26), (18,25), (19,24), (21,23), (23,21), (24,20), (25,19), (26,18), (27,17), (28,16), (30,12), (31,11), (32,10), (33,9), (34,8), (35,3), (36,2), (37,0), (40,43), (41,42), (46,35), (48,28), (50,22), (52,14), (54,5), (55,1)]⟩, ⟨6,4,5,[(2,40), (4,39), (5,38), (6,37), (7,36), (9,35), (11,34), (12,33), (13,32), (14,31), (15,29), (16,28), (18,27), (19,26), (20,25), (21,24), (22,23), (23,22), (25,21), (26,20), (27,19), (28,18), (29,16), (30,14), (31,13), (32,12), (33,11), (34,9), (35,5), (36,4), (37,2), (41,43), (42,42), (47,30), (51,17), (52,15), (53,10), (54,7), (55,3)]⟩, ⟨6,5,3,[(0,43), (2,42), (3,41), (9,39), (10,38), (11,37), (12,36), (16,34), (17,33), (18,32), (19,31), (20,30), (21,29), (23,27), (24,26), (25,25), (26,24), (28,23), (30,19), (31,18), (32,17), (33,16), (35,10), (36,9), (37,8), (38,0), (40,44), (46,40), (48,35), (50,28), (52,21), (54,12), (56,3), (57,1)]⟩, ⟨6,5,4,[(2,43), (4,42), (5,41), (9,40), (11,39), (12,38), (13,37), (14,36), (16,35), (18,34), (19,33), (20,32), (21,31), (22,29), (23,28), (25,27), (26,26), (27,25), (28,24), (29,23), (30,21), (31,20), (32,19), (33,18), (34,16), (35,12), (36,11), (37,9), (38,2), (41,44), (49,30), (52,22), (53,17), (54,14), (55,10), (56,5), (57,3)]⟩, ⟨6,5,5,[(4,43), (6,42), (7,41), (11,40), (13,39), (14,38), (15,36), (18,35), (20,34), (21,33), (22,31), (25,28), (27,27), (28,26), (29,24), (30,22), (32,21), (33,20), (34,18), (35,14), (36,13), (37,11), (38,4), (42,44), (47,37), (49,32), (51,25), (53,19), (54,15), (55,12), (56,7), (57,5)]⟩, ⟨7,2,0,[(0,25), (1,23), (2,27), (3,24), (4,28), (5,26), (9,19), (10,16), (11,21), (12,18), (13,22), (14,20), (16,10), (17,8), (18,12), (19,9), (20,14), (21,11), (22,13), (23,1), (25,3), (26,0), (27,5), (28,2), (29,4), (39,32), (40,34), (41,35), (46,17), (49,15), (51,7)]⟩, ⟨7,3,-1,[(0,32), (1,29), (2,34), (3,31), (4,35), (5,33), (9,25), (10,23), (11,27), (12,24), (13,28), (14,26), (16,17), (18,19), (19,16), (20,21), (21,18), (22,20), (25,10), (26,8), (27,12), (28,9), (29,11), (30,1), (32,3), (33,0), (34,2), (39,37), (40,39), (41,40), (44,30), (49,22), (51,14), (53,5)]⟩, ⟨7,3,0,[(0,34), (1,31), (2,35), (3,33), (9,27), (10,24), (11,28), (12,26), (16,19), (17,16), (18,21), (19,18), (20,22), (21,20), (23,10), (24,8), (25,12), (26,9), (27,14), (28,11), (29,13), (30,3), (31,0), (32,5), (33,2), (34,4), (39,39), (40,40), (44,32), (46,25), (48,17), (51,15), (52,1), (53,7)]⟩, ⟨7,4,-1,[(0,39), (1,36), (2,40), (3,38), (9,34), (10,31), (11,35), (12,33), (16,25), (17,23), (18,27), (19,24), (20,28), (21,26), (23,17), (25,19), (26,16), (27,21), (28,18), (29,20), (30,10), (31,8), (32,12), (33,9), (34,11), (35,3), (36,0), (37,2), (39,42), (40,43), (44,37), (46,32), (51,22), (53,14), (54,1), (55,5)]⟩, ⟨7,5,-2,[(0,42), (2,43), (3,41), (9,39), (10,36), (11,40), (12,38), (16,32), (17,29), (18,34), (19,31), (20,35), (21,33), (25,25), (26,23), (27,27), (28,24), (29,26), (30,17), (32,19), (33,16), (34,18), (35,10), (36,8), (37,9), (38,0), (40,44), (46,37), (48,30), (51,28), (53,21), (55,12), (56,1), (57,3)]⟩, ⟨7,5,-1,[(0,43), (1,41), (9,40), (10,38), (16,34), (17,31), (18,35), (19,33), (23,25), (24,23), (25,27), (26,24), (27,28), (28,26), (30,19), (31,16), (32,21), (33,18), (34,20), (35,12), (36,9), (37,11), (38,2), (39,44), (44,42), (46,39), (48,32), (52,17), (53,22), (54,10), (55,14), (56,3), (57,5)]⟩, ⟨8,2,5,[(0,14), (1,13), (2,5), (3,4), (9,12), (10,11), (11,3), (12,2), (16,19), (17,18), (18,10), (19,9), (20,1), (21,0), (23,25), (24,24), (25,17), (26,16), (28,8), (31,23), (39,15), (40,7), (44,22), (46,21), (48,27), (50,34), (52,32), (54,30)]⟩, ⟨8,3,4,[(0,21), (1,20), (2,12), (3,11), (4,3), (5,2), (9,19), (10,18), (11,10), (12,9), (13,1), (14,0), (16,25), (17,24), (18,17), (19,16), (21,8), (23,32), (24,31), (26,23), (30,30), (31,29), (39,22), (40,14), (41,5), (44,28), (46,27), (48,34), (50,39), (52,37)]⟩, ⟨8,3,5,[(0,22), (2,14), (3,13), (4,5), (5,4), (9,21), (10,20), (11,12), (12,11), (13,3), (14,2), (16,27), (17,26), (18,19), (19,18), (20,10), (21,9), (22,0), (23,34), (24,33), (25,25), (26,24), (27,17), (28,16), (29,8), (30,32), (31,31), (33,23), (35,30), (36,29), (40,15), (41,7), (46,28), (48,35), (49,1), (50,40), (52,39), (54,37)]⟩, ⟨8,4,4,[(0,28), (2,21), (3,20), (4,12), (5,11), (6,3), (7,2), (9,27), (10,26), (11,19), (12,18), (13,10), (14,9), (15,0), (16,34), (17,33), (18,25), (19,24), (20,17), (21,16), (22,8), (23,39), (24,38), (25,32), (26,31), (28,23), (30,37), (31,36), (32,30), (33,29), (40,22), (41,14), (42,5), (46,35), (47,1), (48,40), (50,43), (52,42)]⟩, ⟨8,4,5,[(2,22), (4,14), (5,13), (6,5), (7,4), (9,28), (11,21), (12,20), (13,12), (14,11), (15,2), (16,35), (18,27), (19,26), (20,19), (21,18), (22,9), (23,40), (25,34), (26,33), (27,25), (28,24), (29,16), (30,39), (31,38), (32,32), (33,31), (34,23), (35,37), (36,36), (37,29), (41,15), (42,7), (47,3), (49,10), (51,17), (52,43), (54,42), (55,30)]⟩, ⟨8,5,3,[(0,35), (2,27), (3,26), (4,19), (5,18), (6,10), (7,9), (8,0), (9,34), (10,33), (11,25), (12,24), (13,17), (14,16), (15,8), (16,39), (17,38), (18,32), (19,31), (21,23), (23,42), (24,41), (25,37), (26,36), (27,30), (28,29), (40,28), (41,21), (42,12), (43,3), (45,1), (46,40), (48,43), (50,44)]⟩, ⟨8,5,4,[(2,28), (4,21), (5,20), (6,12), (7,11), (8,2), (9,35), (11,27), (12,26), (13,19), (14,18), (15,9), (16,40), (18,34), (19,33), (20,25), (21,24), (22,16), (23,43), (25,39), (26,38), (27,32), (28,31), (29,23), (30,42), (31,41), (32,37), (33,36), (34,29), (41,22), (42,14), (43,5), (45,3), (47,10), (49,17), (52,44), (53,30)]⟩, ⟨8,5,5,[(4,22), (6,14), (7,13), (8,4), (11,28), (13,21), (14,20), (15,11), (18,35), (20,27), (21,26), (22,18), (25,40), (27,34), (28,33), (29,24), (30,43), (32,39), (33,38), (34,31), (35,42), (36,41), (37,36), (42,15), (43,7), (45,5), (47,12), (49,19), (51,25), (53,32), (54,44), (55,37)]⟩, ⟨8,6,3,[(2,35), (4,27), (5,26), (6,19), (7,18), (8,9), (9,40), (11,34), (12,33), (13,25), (14,24), (15,16), (16,43), (18,39), (19,38), (20,32), (21,31), (22,23), (23,44), (25,42), (26,41), (27,37), (28,36), (29,29), (41,28), (42,21), (43,12), (45,10), (47,17), (51,30)]⟩, ⟨9,3,0,[(0,17), (2,10), (3,8), (4,3), (5,0), (9,19), (10,16), (11,12), (12,9), (13,5), (14,2), (16,27), (17,24), (18,21), (19,18), (20,14), (21,11), (22,4), (23,35), (24,33), (25,28), (26,26), (27,22), (28,20), (29,13), (41,1), (46,25), (48,34), (49,7), (50,40), (51,15)]⟩, ⟨9,4,-1,[(2,17), (4,10), (5,8), (6,3), (7,0), (9,25), (10,23), (11,19), (12,16), (13,12), (14,9), (15,2), (16,34), (17,31), (18,27), (19,24), (20,21), (21,18), (22,11), (23,40), (24,38), (25,35), (26,33), (27,28), (28,26), (29,20), (42,1), (44,30), (46,32), (47,5), (48,39), (49,14), (50,43), (51,22)]⟩, ⟨9,5,-2,[(0,30), (4,17), (6,10), (7,8), (8,0), (9,32), (10,29), (11,25), (12,23), (13,19), (14,16), (15,9), (16,39), (17,36), (18,34), (19,31), (20,27), (21,24), (22,18), (23,43), (24,41), (25,40), (26,38), (27,35), (28,33), (29,26), (43,1), (45,3), (46,37), (47,12), (48,42), (49,21), (50,44), (51,28)]⟩, ⟨10,-3,5,[(0,5), (2,14), (3,4), (4,22), (5,13), (9,12), (10,2), (11,21), (12,11), (13,28), (14,20), (16,10), (17,0), (18,19), (19,9), (20,27), (21,18), (22,26), (25,17), (26,8), (27,25), (28,16), (29,24), (34,23), (40,7), (41,15), (46,3), (48,1), (49,35), (51,34), (53,32), (55,30)]⟩, ⟨10,-3,6,[(0,7), (2,15), (3,6), (9,14), (10,4), (11,22), (12,13), (16,12), (17,2), (18,21), (19,11), (20,28), (21,20), (23,10), (24,0), (25,19), (26,9), (27,27), (28,18), (29,26), (30,17), (31,8), (32,25), (33,16), (34,24), (37,23), (46,5), (48,3), (50,1), (51,35), (53,34), (55,32), (57,30)]⟩, ⟨11,-3,5,[(0,1), (9,10), (10,0), (11,17), (12,8), (16,12), (17,2), (18,19), (19,9), (20,25), (21,16), (22,23), (23,14), (24,4), (25,21), (26,11), (27,27), (28,18), (29,24), (30,22), (31,13), (32,28), (33,20), (34,26), (46,3), (47,30), (48,5), (49,32), (50,7), (51,34), (52,15), (53,35)]⟩, ⟨11,-3,6,[(0,3), (2,10), (3,0), (4,17), (5,8), (9,12), (10,2), (11,19), (12,9), (13,25), (14,16), (15,23), (16,14), (17,4), (18,21), (19,11), (20,27), (21,18), (22,24), (23,15), (24,6), (25,22), (26,13), (27,28), (28,20), (29,26), (40,1), (45,30), (46,5), (47,32), (48,7), (49,34), (51,35)]⟩, ⟨11,-2,5,[(0,10), (1,0), (2,17), (3,8), (6,30), (9,19), (10,9), (11,25), (12,16), (13,32), (14,23), (15,29), (16,21), (17,11), (18,27), (19,18), (20,34), (21,24), (22,31), (23,22), (24,13), (25,28), (26,20), (27,35), (28,26), (29,33), (39,1), (44,3), (46,12), (47,37), (48,14), (49,39), (50,15), (51,40)]⟩]

private def n13 : Neighbors := [(0,1034), (1,18141941858305), (2,4136), (3,1099511627781), (4,16544), (5,2199023255572), (6,33152), (7,4398046511184), (8,43980465111104), (9,529408), (10,70368744178177), (11,2117632), (12,2564), (13,4243456), (14,10256), (15,140737488363584), (16,67764224), (17,351843720953856), (18,271056896), (19,328192), (20,543162368), (21,1312768), (22,562949954478080), (23,2231369728), (24,1407374891941888), (25,8925478912), (26,42008576), (27,17985175552), (28,168034304), (29,2251799948951552), (30,79456894976), (31,4503600709500928), (32,163208757248), (33,5402263552), (34,9007203683926016), (35,481036337152), (36,18014433942962176), (37,36028835673669632), (38,216172816473522176)]

private def x13_0 : List (List Route) := [[(17,0), (19,0)], [(17,0), (11,0)], [(50,0)], [(17,0), (1,0)], [(17,0), (2,0)], [(50,0), (1,0)], [(3,0), (1,0)], [(24,0), (1,0)], [(31,0), (24,0)], [(1,0), (2,0)], [(18,0), (2,0)], [(28,0), (1,0)], [(13,0), (20,0)], [(48,0), (20,0)], [(47,0)], [(50,0), (2,0)]]

private def x13_1 : List (List Route) := [[(20,0), (39,0)], [(50,0), (20,0)], [(48,0), (1,0)], [(20,0), (1,0)], [(15,0), (14,0)], [(15,0)], [(20,0), (2,0)], [(15,0), (20,0)], [(3,0)], [(20,0), (3,0)], [(47,0), (41,0)], [(47,0), (48,0)], [(48,0), (55,0)], [(16,0), (15,0)], [(56,0), (2,0)], [(61,0), (23,0)]]

private def x13_2 : List (List Route) := [[(20,0), (1,0), (61,0)], [(41,0), (20,0)], [(25,0), (18,0)], [(40,0), (18,0)], [(18,0), (24,0)], [(3,0), (6,0)], [(47,0), (3,0)], [(3,0), (41,0)], [(10,0), (29,0)], [(29,0), (18,0)], [(15,0), (12,0)], [(9,0), (1,0)], [(47,0), (57,0)], [(41,0), (1,0)], [(47,0), (1,0)], [(2,0), (51,0)]]

private def x13_3 : List (List Route) := [[(16,0), (47,0)], [(10,0), (53,0)], [(2,0), (10,0)], [(13,0), (10,0)], [(15,0), (55,0)], [(31,0), (60,0)], [(31,0), (49,0)], [(60,0), (1,0)], [(47,0), (54,0)], [(2,0), (0,0)], [(32,0), (54,0)], [(2,0), (16,0), (20,0)], [(20,0), (46,0)], [(1,0), (20,0), (23,0)], [(41,0), (20,0), (45,0)], [(47,0), (20,0)]]

private def x13_4 : List (List Route) := [[(16,0), (14,0)], [(47,0), (33,0)], [(47,0), (22,0)], [(15,0), (35,0)], [(48,0), (21,0)], [(40,0), (2,0)], [(1,0), (26,0)], [(32,0), (9,0)], [(1,0), (40,0)], [(15,0), (21,0)], [(34,0), (6,0)], [(1,0), (27,0)], [(13,0), (27,0)], [(32,0)], [(1,0), (35,0)], [(1,0), (30,0)]]

private def x13_5 : List (List Route) := [[(15,0), (7,0)], [(32,0), (1,0)], [(32,0), (2,0)], [(32,0), (59,0)], [(32,0), (33,0)], [(32,0), (58,0)], [(16,0), (58,0)], [(2,0), (52,0)], [(42,0), (1,0)], [(49,0)], [(1,0), (21,0)], [(8,0), (1,0)], [(5,0), (23,0)], [(34,0)], [(2,0), (6,0)], [(16,0), (37,0)]]

private def x13_6 : List (List Route) := [[(1,0), (4,0)], [(44,0), (42,0)], [(49,0), (0,0)], [(44,0), (1,0)], [(36,0), (1,0)], [(36,0), (5,0)], [(1,0), (37,0)], [(6,0), (36,0)], [(43,0), (2,0)], [(0,0), (38,0)], [(0,0), (37,0)], [(0,0), (2,0), (16,0)]]

private def parts13 : ℕ → List (List Route)
  | 0 => x13_0
  | 1 => x13_1
  | 2 => x13_2
  | 3 => x13_3
  | 4 => x13_4
  | 5 => x13_5
  | 6 => x13_6
  | _ => []

private def tree13 : List (ℕ × ℕ) := [(0,10), (0,3), (0,1), (10,9), (3,2), (9,19), (9,12), (2,5), (19,16), (19,18), (12,11), (5,4), (16,26), (16,17), (18,28), (18,21), (11,14), (4,7), (26,23), (26,25), (28,27), (21,20), (14,13), (7,6), (23,31), (23,24), (25,33), (27,34), (27,29), (20,22), (13,15), (6,8), (31,30), (33,32), (30,36), (32,37), (36,35), (35,38)]

private def L13 : Layer := regionLayer v13 39 (registered b13)

private def v14 : Array Plane := #[⟨(0,3,(-3)),by decide⟩, ⟨(0,3,(-2)),by decide⟩, ⟨(0,4,(-4)),by decide⟩, ⟨(0,4,(-3)),by decide⟩, ⟨(0,5,(-5)),by decide⟩, ⟨(0,5,(-4)),by decide⟩, ⟨(0,6,(-6)),by decide⟩, ⟨(0,6,(-5)),by decide⟩, ⟨(1,2,(-3)),by decide⟩, ⟨(1,3,(-4)),by decide⟩, ⟨(1,3,(-3)),by decide⟩, ⟨(1,4,(-5)),by decide⟩, ⟨(1,4,(-4)),by decide⟩, ⟨(1,5,(-6)),by decide⟩, ⟨(1,5,(-5)),by decide⟩, ⟨(1,6,(-6)),by decide⟩, ⟨(2,2,(-4)),by decide⟩, ⟨(2,2,(-3)),by decide⟩, ⟨(2,3,(-5)),by decide⟩, ⟨(2,3,(-4)),by decide⟩, ⟨(2,4,(-6)),by decide⟩, ⟨(2,4,(-5)),by decide⟩, ⟨(2,5,(-6)),by decide⟩, ⟨(3,1,(-4)),by decide⟩, ⟨(3,2,(-5)),by decide⟩, ⟨(3,2,(-4)),by decide⟩, ⟨(3,3,(-6)),by decide⟩, ⟨(3,3,(-5)),by decide⟩, ⟨(3,4,(-6)),by decide⟩, ⟨(4,0,(-4)),by decide⟩, ⟨(4,0,(-3)),by decide⟩, ⟨(4,1,(-5)),by decide⟩, ⟨(4,1,(-4)),by decide⟩, ⟨(4,2,(-6)),by decide⟩, ⟨(4,2,(-5)),by decide⟩, ⟨(4,3,(-6)),by decide⟩, ⟨(5,0,(-5)),by decide⟩, ⟨(5,0,(-4)),by decide⟩, ⟨(5,1,(-6)),by decide⟩, ⟨(5,1,(-5)),by decide⟩, ⟨(5,2,(-6)),by decide⟩, ⟨(6,0,(-6)),by decide⟩, ⟨(6,0,(-5)),by decide⟩, ⟨(6,1,(-6)),by decide⟩, ⟨(7,0,(-6)),by decide⟩]

private def b14 : Registry := ⟨1, 0x1fffffffffff⟩

private def tree14 : List (ℕ × ℕ) := [(0,10), (0,3), (0,1), (10,8), (10,9), (3,2), (8,17), (9,19), (9,12), (2,5), (17,16), (19,18), (12,11), (5,4), (16,25), (18,27), (18,21), (11,14), (4,7), (25,23), (25,24), (27,26), (21,20), (14,13), (7,6), (23,32), (24,34), (26,35), (26,28), (20,22), (13,15), (32,29), (32,31), (34,33), (29,37), (29,30), (31,39), (33,40), (37,36), (39,38), (36,42), (38,43), (42,41), (41,44)]

private def L14 : Layer := regionLayer v14 45 (registered b14)



private theorem near1 : checkNear v1 1 n1 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem mv1 : m1.all (fun r => r.pairs.all (checkPair v1 v2 r)) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck1_0 : checkShard m1 b1 b2 2 n1 0 x1_0 = true := by
  decide +kernel


set_option maxHeartbeats 6000000 in

private theorem ck1 (o : ℕ) (ho : 16*o < b1.count) : checkShard m1 b1 b2 2 n1 o (parts1 o) = true := by

  change 16*o < 1 at ho

  have h : o < 1 := by omega

  interval_cases o

  · exact ck1_0

private theorem grow1 : CanGrow L1 L2 := by
  exact checkRegions_sound (V := v1) (W := v2) (A := b1) (B := b2) near1 mv1 ck1


private theorem ec2 : L2.container.card ≤ (2 ^ 2 + 2 * 2 + 4) / 5 ∧ (lattice.induce (L2.container : Set Plane)).Connected := by
  have h := containerEvidence v2 2 (registered b2) tree2 (x := ⟨(0,0,0),by decide⟩) rfl (by decide +kernel)
  exact ⟨le_trans h.1 (by decide),h.2⟩


private theorem near2 : checkNear v2 2 n2 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem mv2 : m2.all (fun r => r.pairs.all (checkPair v2 v3 r)) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck2_0 : checkShard m2 b2 b3 3 n2 0 x2_0 = true := by
  decide +kernel


set_option maxHeartbeats 6000000 in

private theorem ck2 (o : ℕ) (ho : 16*o < b2.count) : checkShard m2 b2 b3 3 n2 o (parts2 o) = true := by

  change 16*o < 1 at ho

  have h : o < 1 := by omega

  interval_cases o

  · exact ck2_0

private theorem grow2 : CanGrow L2 L3 := by
  exact checkRegions_sound (V := v2) (W := v3) (A := b2) (B := b3) near2 mv2 ck2


private theorem ec3 : L3.container.card ≤ (3 ^ 2 + 2 * 3 + 4) / 5 ∧ (lattice.induce (L3.container : Set Plane)).Connected := by
  have h := containerEvidence v3 3 (registered b3) tree3 (x := ⟨(0,0,0),by decide⟩) rfl (by decide +kernel)
  exact ⟨le_trans h.1 (by decide),h.2⟩


private theorem near3 : checkNear v3 3 n3 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem mv3 : m3.all (fun r => r.pairs.all (checkPair v3 v4 r)) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck3_0 : checkShard m3 b3 b4 5 n3 0 x3_0 = true := by
  decide +kernel


set_option maxHeartbeats 6000000 in

private theorem ck3 (o : ℕ) (ho : 16*o < b3.count) : checkShard m3 b3 b4 5 n3 o (parts3 o) = true := by

  change 16*o < 1 at ho

  have h : o < 1 := by omega

  interval_cases o

  · exact ck3_0

private theorem grow3 : CanGrow L3 L4 := by
  exact checkRegions_sound (V := v3) (W := v4) (A := b3) (B := b4) near3 mv3 ck3


private theorem ec4 : L4.container.card ≤ (4 ^ 2 + 2 * 4 + 4) / 5 ∧ (lattice.induce (L4.container : Set Plane)).Connected := by
  have h := containerEvidence v4 5 (registered b4) tree4 (x := ⟨(0,1,(-1)),by decide⟩) rfl (by decide +kernel)
  exact ⟨le_trans h.1 (by decide),h.2⟩


private theorem near4 : checkNear v4 5 n4 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem mv4 : m4.all (fun r => r.pairs.all (checkPair v4 v5 r)) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck4_0 : checkShard m4 b4 b5 7 n4 0 x4_0 = true := by
  decide +kernel


set_option maxHeartbeats 6000000 in

private theorem ck4 (o : ℕ) (ho : 16*o < b4.count) : checkShard m4 b4 b5 7 n4 o (parts4 o) = true := by

  change 16*o < 3 at ho

  have h : o < 1 := by omega

  interval_cases o

  · exact ck4_0

private theorem grow4 : CanGrow L4 L5 := by
  exact checkRegions_sound (V := v4) (W := v5) (A := b4) (B := b5) near4 mv4 ck4


private theorem ec5 : L5.container.card ≤ (5 ^ 2 + 2 * 5 + 4) / 5 ∧ (lattice.induce (L5.container : Set Plane)).Connected := by
  have h := containerEvidence v5 7 (registered b5) tree5 (x := ⟨(0,1,(-1)),by decide⟩) rfl (by decide +kernel)
  exact ⟨le_trans h.1 (by decide),h.2⟩


private theorem near5 : checkNear v5 7 n5 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem mv5 : m5.all (fun r => r.pairs.all (checkPair v5 v6 r)) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck5_0 : checkShard m5 b5 b6 10 n5 0 x5_0 = true := by
  decide +kernel


set_option maxHeartbeats 6000000 in

private theorem ck5 (o : ℕ) (ho : 16*o < b5.count) : checkShard m5 b5 b6 10 n5 o (parts5 o) = true := by

  change 16*o < 6 at ho

  have h : o < 1 := by omega

  interval_cases o

  · exact ck5_0

private theorem grow5 : CanGrow L5 L6 := by
  exact checkRegions_sound (V := v5) (W := v6) (A := b5) (B := b6) near5 mv5 ck5


private theorem ec6 : L6.container.card ≤ (6 ^ 2 + 2 * 6 + 4) / 5 ∧ (lattice.induce (L6.container : Set Plane)).Connected := by
  have h := containerEvidence v6 10 (registered b6) tree6 (x := ⟨(0,1,(-1)),by decide⟩) rfl (by decide +kernel)
  exact ⟨le_trans h.1 (by decide),h.2⟩


private theorem near6 : checkNear v6 10 n6 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem mv6 : m6.all (fun r => r.pairs.all (checkPair v6 v7 r)) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck6_0 : checkShard m6 b6 b7 13 n6 0 x6_0 = true := by
  decide +kernel


set_option maxHeartbeats 6000000 in

private theorem ck6 (o : ℕ) (ho : 16*o < b6.count) : checkShard m6 b6 b7 13 n6 o (parts6 o) = true := by

  change 16*o < 16 at ho

  have h : o < 1 := by omega

  interval_cases o

  · exact ck6_0

private theorem grow6 : CanGrow L6 L7 := by
  exact checkRegions_sound (V := v6) (W := v7) (A := b6) (B := b7) near6 mv6 ck6


private theorem ec7 : L7.container.card ≤ (7 ^ 2 + 2 * 7 + 4) / 5 ∧ (lattice.induce (L7.container : Set Plane)).Connected := by
  have h := containerEvidence v7 13 (registered b7) tree7 (x := ⟨(0,1,(-1)),by decide⟩) rfl (by decide +kernel)
  exact ⟨le_trans h.1 (by decide),h.2⟩


private theorem near7 : checkNear v7 13 n7 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem mv7 : m7.all (fun r => r.pairs.all (checkPair v7 v8 r)) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck7_0 : checkShard m7 b7 b8 16 n7 0 x7_0 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck7_1 : checkShard m7 b7 b8 16 n7 1 x7_1 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck7_2 : checkShard m7 b7 b8 16 n7 2 x7_2 = true := by
  decide +kernel


set_option maxHeartbeats 6000000 in

private theorem ck7 (o : ℕ) (ho : 16*o < b7.count) : checkShard m7 b7 b8 16 n7 o (parts7 o) = true := by

  change 16*o < 45 at ho

  have h : o < 3 := by omega

  interval_cases o

  · exact ck7_0

  · exact ck7_1

  · exact ck7_2

private theorem grow7 : CanGrow L7 L8 := by
  exact checkRegions_sound (V := v7) (W := v8) (A := b7) (B := b8) near7 mv7 ck7


private theorem ec8 : L8.container.card ≤ (8 ^ 2 + 2 * 8 + 4) / 5 ∧ (lattice.induce (L8.container : Set Plane)).Connected := by
  have h := containerEvidence v8 16 (registered b8) tree8 (x := ⟨(0,3,(-3)),by decide⟩) rfl (by decide +kernel)
  exact ⟨le_trans h.1 (by decide),h.2⟩


private theorem near8 : checkNear v8 16 n8 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem mv8 : m8.all (fun r => r.pairs.all (checkPair v8 v9 r)) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck8_0 : checkShard m8 b8 b9 20 n8 0 x8_0 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck8_1 : checkShard m8 b8 b9 20 n8 1 x8_1 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck8_2 : checkShard m8 b8 b9 20 n8 2 x8_2 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck8_3 : checkShard m8 b8 b9 20 n8 3 x8_3 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck8_4 : checkShard m8 b8 b9 20 n8 4 x8_4 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck8_5 : checkShard m8 b8 b9 20 n8 5 x8_5 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck8_6 : checkShard m8 b8 b9 20 n8 6 x8_6 = true := by
  decide +kernel


set_option maxHeartbeats 6000000 in

private theorem ck8 (o : ℕ) (ho : 16*o < b8.count) : checkShard m8 b8 b9 20 n8 o (parts8 o) = true := by

  change 16*o < 112 at ho

  have h : o < 7 := by omega

  interval_cases o

  · exact ck8_0

  · exact ck8_1

  · exact ck8_2

  · exact ck8_3

  · exact ck8_4

  · exact ck8_5

  · exact ck8_6

private theorem grow8 : CanGrow L8 L9 := by
  exact checkRegions_sound (V := v8) (W := v9) (A := b8) (B := b9) near8 mv8 ck8


private theorem ec9 : L9.container.card ≤ (9 ^ 2 + 2 * 9 + 4) / 5 ∧ (lattice.induce (L9.container : Set Plane)).Connected := by
  have h := containerEvidence v9 20 (registered b9) tree9 (x := ⟨(0,2,(-2)),by decide⟩) rfl (by decide +kernel)
  exact ⟨le_trans h.1 (by decide),h.2⟩


private theorem near9 : checkNear v9 20 n9 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem mv9 : m9.all (fun r => r.pairs.all (checkPair v9 v10 r)) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck9_0 : checkShard m9 b9 b10 24 n9 0 x9_0 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck9_1 : checkShard m9 b9 b10 24 n9 1 x9_1 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck9_2 : checkShard m9 b9 b10 24 n9 2 x9_2 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck9_3 : checkShard m9 b9 b10 24 n9 3 x9_3 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck9_4 : checkShard m9 b9 b10 24 n9 4 x9_4 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck9_5 : checkShard m9 b9 b10 24 n9 5 x9_5 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck9_6 : checkShard m9 b9 b10 24 n9 6 x9_6 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck9_7 : checkShard m9 b9 b10 24 n9 7 x9_7 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck9_8 : checkShard m9 b9 b10 24 n9 8 x9_8 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck9_9 : checkShard m9 b9 b10 24 n9 9 x9_9 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck9_10 : checkShard m9 b9 b10 24 n9 10 x9_10 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck9_11 : checkShard m9 b9 b10 24 n9 11 x9_11 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck9_12 : checkShard m9 b9 b10 24 n9 12 x9_12 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck9_13 : checkShard m9 b9 b10 24 n9 13 x9_13 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck9_14 : checkShard m9 b9 b10 24 n9 14 x9_14 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck9_15 : checkShard m9 b9 b10 24 n9 15 x9_15 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck9_16 : checkShard m9 b9 b10 24 n9 16 x9_16 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck9_17 : checkShard m9 b9 b10 24 n9 17 x9_17 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck9_18 : checkShard m9 b9 b10 24 n9 18 x9_18 = true := by
  decide +kernel


set_option maxHeartbeats 6000000 in

private theorem ck9 (o : ℕ) (ho : 16*o < b9.count) : checkShard m9 b9 b10 24 n9 o (parts9 o) = true := by

  change 16*o < 303 at ho

  have h : o < 19 := by omega

  interval_cases o

  · exact ck9_0

  · exact ck9_1

  · exact ck9_2

  · exact ck9_3

  · exact ck9_4

  · exact ck9_5

  · exact ck9_6

  · exact ck9_7

  · exact ck9_8

  · exact ck9_9

  · exact ck9_10

  · exact ck9_11

  · exact ck9_12

  · exact ck9_13

  · exact ck9_14

  · exact ck9_15

  · exact ck9_16

  · exact ck9_17

  · exact ck9_18

private theorem grow9 : CanGrow L9 L10 := by
  exact checkRegions_sound (V := v9) (W := v10) (A := b9) (B := b10) near9 mv9 ck9


private theorem ec10 : L10.container.card ≤ (10 ^ 2 + 2 * 10 + 4) / 5 ∧ (lattice.induce (L10.container : Set Plane)).Connected := by
  have h := containerEvidence v10 24 (registered b10) tree10 (x := ⟨(0,2,(-2)),by decide⟩) rfl (by decide +kernel)
  exact ⟨le_trans h.1 (by decide),h.2⟩


private theorem near10 : checkNear v10 24 n10 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem mv10 : m10.all (fun r => r.pairs.all (checkPair v10 v11 r)) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck10_0 : checkShard m10 b10 b11 29 n10 0 x10_0 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck10_1 : checkShard m10 b10 b11 29 n10 1 x10_1 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck10_2 : checkShard m10 b10 b11 29 n10 2 x10_2 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck10_3 : checkShard m10 b10 b11 29 n10 3 x10_3 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck10_4 : checkShard m10 b10 b11 29 n10 4 x10_4 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck10_5 : checkShard m10 b10 b11 29 n10 5 x10_5 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck10_6 : checkShard m10 b10 b11 29 n10 6 x10_6 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck10_7 : checkShard m10 b10 b11 29 n10 7 x10_7 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck10_8 : checkShard m10 b10 b11 29 n10 8 x10_8 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck10_9 : checkShard m10 b10 b11 29 n10 9 x10_9 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck10_10 : checkShard m10 b10 b11 29 n10 10 x10_10 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck10_11 : checkShard m10 b10 b11 29 n10 11 x10_11 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck10_12 : checkShard m10 b10 b11 29 n10 12 x10_12 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck10_13 : checkShard m10 b10 b11 29 n10 13 x10_13 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck10_14 : checkShard m10 b10 b11 29 n10 14 x10_14 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck10_15 : checkShard m10 b10 b11 29 n10 15 x10_15 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck10_16 : checkShard m10 b10 b11 29 n10 16 x10_16 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck10_17 : checkShard m10 b10 b11 29 n10 17 x10_17 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck10_18 : checkShard m10 b10 b11 29 n10 18 x10_18 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck10_19 : checkShard m10 b10 b11 29 n10 19 x10_19 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck10_20 : checkShard m10 b10 b11 29 n10 20 x10_20 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck10_21 : checkShard m10 b10 b11 29 n10 21 x10_21 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck10_22 : checkShard m10 b10 b11 29 n10 22 x10_22 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck10_23 : checkShard m10 b10 b11 29 n10 23 x10_23 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck10_24 : checkShard m10 b10 b11 29 n10 24 x10_24 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck10_25 : checkShard m10 b10 b11 29 n10 25 x10_25 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck10_26 : checkShard m10 b10 b11 29 n10 26 x10_26 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck10_27 : checkShard m10 b10 b11 29 n10 27 x10_27 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck10_28 : checkShard m10 b10 b11 29 n10 28 x10_28 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck10_29 : checkShard m10 b10 b11 29 n10 29 x10_29 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck10_30 : checkShard m10 b10 b11 29 n10 30 x10_30 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck10_31 : checkShard m10 b10 b11 29 n10 31 x10_31 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck10_32 : checkShard m10 b10 b11 29 n10 32 x10_32 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck10_33 : checkShard m10 b10 b11 29 n10 33 x10_33 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck10_34 : checkShard m10 b10 b11 29 n10 34 x10_34 = true := by
  decide +kernel


set_option maxHeartbeats 6000000 in

private theorem ck10 (o : ℕ) (ho : 16*o < b10.count) : checkShard m10 b10 b11 29 n10 o (parts10 o) = true := by

  change 16*o < 560 at ho

  have h : o < 35 := by omega

  interval_cases o

  · exact ck10_0

  · exact ck10_1

  · exact ck10_2

  · exact ck10_3

  · exact ck10_4

  · exact ck10_5

  · exact ck10_6

  · exact ck10_7

  · exact ck10_8

  · exact ck10_9

  · exact ck10_10

  · exact ck10_11

  · exact ck10_12

  · exact ck10_13

  · exact ck10_14

  · exact ck10_15

  · exact ck10_16

  · exact ck10_17

  · exact ck10_18

  · exact ck10_19

  · exact ck10_20

  · exact ck10_21

  · exact ck10_22

  · exact ck10_23

  · exact ck10_24

  · exact ck10_25

  · exact ck10_26

  · exact ck10_27

  · exact ck10_28

  · exact ck10_29

  · exact ck10_30

  · exact ck10_31

  · exact ck10_32

  · exact ck10_33

  · exact ck10_34

private theorem grow10 : CanGrow L10 L11 := by
  exact checkRegions_sound (V := v10) (W := v11) (A := b10) (B := b11) near10 mv10 ck10


private theorem ec11 : L11.container.card ≤ (11 ^ 2 + 2 * 11 + 4) / 5 ∧ (lattice.induce (L11.container : Set Plane)).Connected := by
  have h := containerEvidence v11 29 (registered b11) tree11 (x := ⟨(0,2,(-2)),by decide⟩) rfl (by decide +kernel)
  exact ⟨le_trans h.1 (by decide),h.2⟩


private theorem near11 : checkNear v11 29 n11 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem mv11 : m11.all (fun r => r.pairs.all (checkPair v11 v12 r)) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck11_0 : checkShard m11 b11 b12 34 n11 0 x11_0 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck11_1 : checkShard m11 b11 b12 34 n11 1 x11_1 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck11_2 : checkShard m11 b11 b12 34 n11 2 x11_2 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck11_3 : checkShard m11 b11 b12 34 n11 3 x11_3 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck11_4 : checkShard m11 b11 b12 34 n11 4 x11_4 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck11_5 : checkShard m11 b11 b12 34 n11 5 x11_5 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck11_6 : checkShard m11 b11 b12 34 n11 6 x11_6 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck11_7 : checkShard m11 b11 b12 34 n11 7 x11_7 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck11_8 : checkShard m11 b11 b12 34 n11 8 x11_8 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck11_9 : checkShard m11 b11 b12 34 n11 9 x11_9 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck11_10 : checkShard m11 b11 b12 34 n11 10 x11_10 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck11_11 : checkShard m11 b11 b12 34 n11 11 x11_11 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck11_12 : checkShard m11 b11 b12 34 n11 12 x11_12 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck11_13 : checkShard m11 b11 b12 34 n11 13 x11_13 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck11_14 : checkShard m11 b11 b12 34 n11 14 x11_14 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck11_15 : checkShard m11 b11 b12 34 n11 15 x11_15 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck11_16 : checkShard m11 b11 b12 34 n11 16 x11_16 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck11_17 : checkShard m11 b11 b12 34 n11 17 x11_17 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck11_18 : checkShard m11 b11 b12 34 n11 18 x11_18 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck11_19 : checkShard m11 b11 b12 34 n11 19 x11_19 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck11_20 : checkShard m11 b11 b12 34 n11 20 x11_20 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck11_21 : checkShard m11 b11 b12 34 n11 21 x11_21 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck11_22 : checkShard m11 b11 b12 34 n11 22 x11_22 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck11_23 : checkShard m11 b11 b12 34 n11 23 x11_23 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck11_24 : checkShard m11 b11 b12 34 n11 24 x11_24 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck11_25 : checkShard m11 b11 b12 34 n11 25 x11_25 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck11_26 : checkShard m11 b11 b12 34 n11 26 x11_26 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck11_27 : checkShard m11 b11 b12 34 n11 27 x11_27 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck11_28 : checkShard m11 b11 b12 34 n11 28 x11_28 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck11_29 : checkShard m11 b11 b12 34 n11 29 x11_29 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck11_30 : checkShard m11 b11 b12 34 n11 30 x11_30 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck11_31 : checkShard m11 b11 b12 34 n11 31 x11_31 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck11_32 : checkShard m11 b11 b12 34 n11 32 x11_32 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck11_33 : checkShard m11 b11 b12 34 n11 33 x11_33 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck11_34 : checkShard m11 b11 b12 34 n11 34 x11_34 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck11_35 : checkShard m11 b11 b12 34 n11 35 x11_35 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck11_36 : checkShard m11 b11 b12 34 n11 36 x11_36 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck11_37 : checkShard m11 b11 b12 34 n11 37 x11_37 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck11_38 : checkShard m11 b11 b12 34 n11 38 x11_38 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck11_39 : checkShard m11 b11 b12 34 n11 39 x11_39 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck11_40 : checkShard m11 b11 b12 34 n11 40 x11_40 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck11_41 : checkShard m11 b11 b12 34 n11 41 x11_41 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck11_42 : checkShard m11 b11 b12 34 n11 42 x11_42 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck11_43 : checkShard m11 b11 b12 34 n11 43 x11_43 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck11_44 : checkShard m11 b11 b12 34 n11 44 x11_44 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck11_45 : checkShard m11 b11 b12 34 n11 45 x11_45 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck11_46 : checkShard m11 b11 b12 34 n11 46 x11_46 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck11_47 : checkShard m11 b11 b12 34 n11 47 x11_47 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck11_48 : checkShard m11 b11 b12 34 n11 48 x11_48 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck11_49 : checkShard m11 b11 b12 34 n11 49 x11_49 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck11_50 : checkShard m11 b11 b12 34 n11 50 x11_50 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck11_51 : checkShard m11 b11 b12 34 n11 51 x11_51 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck11_52 : checkShard m11 b11 b12 34 n11 52 x11_52 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck11_53 : checkShard m11 b11 b12 34 n11 53 x11_53 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck11_54 : checkShard m11 b11 b12 34 n11 54 x11_54 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck11_55 : checkShard m11 b11 b12 34 n11 55 x11_55 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck11_56 : checkShard m11 b11 b12 34 n11 56 x11_56 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck11_57 : checkShard m11 b11 b12 34 n11 57 x11_57 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck11_58 : checkShard m11 b11 b12 34 n11 58 x11_58 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck11_59 : checkShard m11 b11 b12 34 n11 59 x11_59 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck11_60 : checkShard m11 b11 b12 34 n11 60 x11_60 = true := by
  decide +kernel


set_option maxHeartbeats 6000000 in

private theorem ck11 (o : ℕ) (ho : 16*o < b11.count) : checkShard m11 b11 b12 34 n11 o (parts11 o) = true := by

  change 16*o < 970 at ho

  have h : o < 61 := by omega

  interval_cases o

  · exact ck11_0

  · exact ck11_1

  · exact ck11_2

  · exact ck11_3

  · exact ck11_4

  · exact ck11_5

  · exact ck11_6

  · exact ck11_7

  · exact ck11_8

  · exact ck11_9

  · exact ck11_10

  · exact ck11_11

  · exact ck11_12

  · exact ck11_13

  · exact ck11_14

  · exact ck11_15

  · exact ck11_16

  · exact ck11_17

  · exact ck11_18

  · exact ck11_19

  · exact ck11_20

  · exact ck11_21

  · exact ck11_22

  · exact ck11_23

  · exact ck11_24

  · exact ck11_25

  · exact ck11_26

  · exact ck11_27

  · exact ck11_28

  · exact ck11_29

  · exact ck11_30

  · exact ck11_31

  · exact ck11_32

  · exact ck11_33

  · exact ck11_34

  · exact ck11_35

  · exact ck11_36

  · exact ck11_37

  · exact ck11_38

  · exact ck11_39

  · exact ck11_40

  · exact ck11_41

  · exact ck11_42

  · exact ck11_43

  · exact ck11_44

  · exact ck11_45

  · exact ck11_46

  · exact ck11_47

  · exact ck11_48

  · exact ck11_49

  · exact ck11_50

  · exact ck11_51

  · exact ck11_52

  · exact ck11_53

  · exact ck11_54

  · exact ck11_55

  · exact ck11_56

  · exact ck11_57

  · exact ck11_58

  · exact ck11_59

  · exact ck11_60

private theorem grow11 : CanGrow L11 L12 := by
  exact checkRegions_sound (V := v11) (W := v12) (A := b11) (B := b12) near11 mv11 ck11


private theorem ec12 : L12.container.card ≤ (12 ^ 2 + 2 * 12 + 4) / 5 ∧ (lattice.induce (L12.container : Set Plane)).Connected := by
  have h := containerEvidence v12 34 (registered b12) tree12 (x := ⟨(0,2,(-2)),by decide⟩) rfl (by decide +kernel)
  exact ⟨le_trans h.1 (by decide),h.2⟩


private theorem near12 : checkNear v12 34 n12 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem mv12 : m12.all (fun r => r.pairs.all (checkPair v12 v13 r)) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck12_0 : checkShard m12 b12 b13 39 n12 0 x12_0 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck12_1 : checkShard m12 b12 b13 39 n12 1 x12_1 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck12_2 : checkShard m12 b12 b13 39 n12 2 x12_2 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck12_3 : checkShard m12 b12 b13 39 n12 3 x12_3 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck12_4 : checkShard m12 b12 b13 39 n12 4 x12_4 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck12_5 : checkShard m12 b12 b13 39 n12 5 x12_5 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck12_6 : checkShard m12 b12 b13 39 n12 6 x12_6 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck12_7 : checkShard m12 b12 b13 39 n12 7 x12_7 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck12_8 : checkShard m12 b12 b13 39 n12 8 x12_8 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck12_9 : checkShard m12 b12 b13 39 n12 9 x12_9 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck12_10 : checkShard m12 b12 b13 39 n12 10 x12_10 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck12_11 : checkShard m12 b12 b13 39 n12 11 x12_11 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck12_12 : checkShard m12 b12 b13 39 n12 12 x12_12 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck12_13 : checkShard m12 b12 b13 39 n12 13 x12_13 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck12_14 : checkShard m12 b12 b13 39 n12 14 x12_14 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck12_15 : checkShard m12 b12 b13 39 n12 15 x12_15 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck12_16 : checkShard m12 b12 b13 39 n12 16 x12_16 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck12_17 : checkShard m12 b12 b13 39 n12 17 x12_17 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck12_18 : checkShard m12 b12 b13 39 n12 18 x12_18 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck12_19 : checkShard m12 b12 b13 39 n12 19 x12_19 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck12_20 : checkShard m12 b12 b13 39 n12 20 x12_20 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck12_21 : checkShard m12 b12 b13 39 n12 21 x12_21 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck12_22 : checkShard m12 b12 b13 39 n12 22 x12_22 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck12_23 : checkShard m12 b12 b13 39 n12 23 x12_23 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck12_24 : checkShard m12 b12 b13 39 n12 24 x12_24 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck12_25 : checkShard m12 b12 b13 39 n12 25 x12_25 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck12_26 : checkShard m12 b12 b13 39 n12 26 x12_26 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck12_27 : checkShard m12 b12 b13 39 n12 27 x12_27 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck12_28 : checkShard m12 b12 b13 39 n12 28 x12_28 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck12_29 : checkShard m12 b12 b13 39 n12 29 x12_29 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck12_30 : checkShard m12 b12 b13 39 n12 30 x12_30 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck12_31 : checkShard m12 b12 b13 39 n12 31 x12_31 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck12_32 : checkShard m12 b12 b13 39 n12 32 x12_32 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck12_33 : checkShard m12 b12 b13 39 n12 33 x12_33 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck12_34 : checkShard m12 b12 b13 39 n12 34 x12_34 = true := by
  decide +kernel


set_option maxHeartbeats 6000000 in

private theorem ck12 (o : ℕ) (ho : 16*o < b12.count) : checkShard m12 b12 b13 39 n12 o (parts12 o) = true := by

  change 16*o < 554 at ho

  have h : o < 35 := by omega

  interval_cases o

  · exact ck12_0

  · exact ck12_1

  · exact ck12_2

  · exact ck12_3

  · exact ck12_4

  · exact ck12_5

  · exact ck12_6

  · exact ck12_7

  · exact ck12_8

  · exact ck12_9

  · exact ck12_10

  · exact ck12_11

  · exact ck12_12

  · exact ck12_13

  · exact ck12_14

  · exact ck12_15

  · exact ck12_16

  · exact ck12_17

  · exact ck12_18

  · exact ck12_19

  · exact ck12_20

  · exact ck12_21

  · exact ck12_22

  · exact ck12_23

  · exact ck12_24

  · exact ck12_25

  · exact ck12_26

  · exact ck12_27

  · exact ck12_28

  · exact ck12_29

  · exact ck12_30

  · exact ck12_31

  · exact ck12_32

  · exact ck12_33

  · exact ck12_34

private theorem grow12 : CanGrow L12 L13 := by
  exact checkRegions_sound (V := v12) (W := v13) (A := b12) (B := b13) near12 mv12 ck12


private theorem ec13 : L13.container.card ≤ (13 ^ 2 + 2 * 13 + 4) / 5 ∧ (lattice.induce (L13.container : Set Plane)).Connected := by
  have h := containerEvidence v13 39 (registered b13) tree13 (x := ⟨(0,2,(-2)),by decide⟩) rfl (by decide +kernel)
  exact ⟨le_trans h.1 (by decide),h.2⟩


private theorem near13 : checkNear v13 39 n13 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem mv13 : m13.all (fun r => r.pairs.all (checkPair v13 v14 r)) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck13_0 : checkShard m13 b13 b14 45 n13 0 x13_0 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck13_1 : checkShard m13 b13 b14 45 n13 1 x13_1 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck13_2 : checkShard m13 b13 b14 45 n13 2 x13_2 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck13_3 : checkShard m13 b13 b14 45 n13 3 x13_3 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck13_4 : checkShard m13 b13 b14 45 n13 4 x13_4 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck13_5 : checkShard m13 b13 b14 45 n13 5 x13_5 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck13_6 : checkShard m13 b13 b14 45 n13 6 x13_6 = true := by
  decide +kernel


set_option maxHeartbeats 6000000 in

private theorem ck13 (o : ℕ) (ho : 16*o < b13.count) : checkShard m13 b13 b14 45 n13 o (parts13 o) = true := by

  change 16*o < 108 at ho

  have h : o < 7 := by omega

  interval_cases o

  · exact ck13_0

  · exact ck13_1

  · exact ck13_2

  · exact ck13_3

  · exact ck13_4

  · exact ck13_5

  · exact ck13_6

private theorem grow13 : CanGrow L13 L14 := by
  exact checkRegions_sound (V := v13) (W := v14) (A := b13) (B := b14) near13 mv13 ck13


private theorem ec14 : L14.container.card ≤ (14 ^ 2 + 2 * 14 + 4) / 5 ∧ (lattice.induce (L14.container : Set Plane)).Connected := by
  have h := containerEvidence v14 45 (registered b14) tree14 (x := ⟨(0,3,(-3)),by decide⟩) rfl (by decide +kernel)
  exact ⟨le_trans h.1 (by decide),h.2⟩

private def layers : ℕ → Layer
  | 1 => L1
  | 2 => L2
  | 3 => L3
  | 4 => L4
  | 5 => L5
  | 6 => L6
  | 7 => L7
  | 8 => L8
  | 9 => L9
  | 10 => L10
  | 11 => L11
  | 12 => L12
  | 13 => L13
  | 14 => L14
  | _ => regionLayer #[] 0 ∅

private theorem allGrow : ∀ k, 1 ≤ k → k < 14 → CanGrow (layers k) (layers (k+1)) := by
  intro k hk ht
  have he : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 := by omega
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact grow1
  · exact grow2
  · exact grow3
  · exact grow4
  · exact grow5
  · exact grow6
  · exact grow7
  · exact grow8
  · exact grow9
  · exact grow10
  · exact grow11
  · exact grow12
  · exact grow13

private theorem allContainers (n : ℕ) (hn : 2 ≤ n) (ht : n ≤ 14) :
    (layers n).container.card ≤ (n ^ 2 + 2 * n + 4) / 5 ∧
      (lattice.induce ((layers n).container : Set Plane)).Connected := by

  have he : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 := by omega

  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl

  · exact ec2

  · exact ec3

  · exact ec4

  · exact ec5

  · exact ec6

  · exact ec7

  · exact ec8

  · exact ec9

  · exact ec10

  · exact ec11

  · exact ec12

  · exact ec13

  · exact ec14

private theorem initialRegion : (layers 1).masks 1 := by
  change ∃ g ∈ registered b1, 1 &&& g = 1
  exact ⟨1,⟨0,by decide,by decide +kernel⟩,by decide⟩

private theorem finalCoverage : ∀ n : ℕ, 2 ≤ n → n ≤ 14 →
    ∃ S : Finset Plane, S.card ≤ (n ^ 2 + 2 * n + 4) / 5 ∧
      (lattice.induce (S : Set Plane)).Connected ∧
      ∀ P : Finset Plane, P.card = n → (lattice.induce (P : Set Plane)).Connected →
        ∃ g : lattice ≃g lattice, ∀ x ∈ P, g x ∈ S :=
  coverFromLayers layers 14 rfl initialRegion rfl allGrow allContainers

private theorem bound {n k : ℕ} (S : Finset Plane) (hs : S.card ≤ k)
    (hc : (lattice.induce (S : Set Plane)).Connected)
    (hu : ∀ P : Finset Plane, P.card = n → (lattice.induce (P : Set Plane)).Connected →
       ∃ g : lattice ≃g lattice, ∀ x ∈ P, g x ∈ S) :
    OMA.S_oeis_a392363.a n ≤ k := by
  have e : OMA.S_oeis_a392363.G ≃g lattice := cubeIso.symm
  exact le_trans (Nat.sInf_le (coverTransport e n S hc hu)) hs

private theorem singletonBound : OMA.S_oeis_a392363.a 1 ≤ 1 := by
  apply bound {zeroPt} (by simp)
  · rw [Finset.coe_singleton]
    rw [SimpleGraph.induce_singleton_eq_top]
    exact SimpleGraph.connected_top
  · intro P hp _
    obtain ⟨x,hx⟩ := Finset.card_eq_one.mp hp
    obtain ⟨f,hf⟩ := transitivePts x
    exact ⟨f, by simp [hx,hf]⟩

private theorem assemble (h : ∀ n : ℕ, 2 ≤ n → n ≤ 14 →
    ∃ S : Finset Plane, S.card ≤ (n ^ 2 + 2 * n + 4) / 5 ∧
      (lattice.induce (S : Set Plane)).Connected ∧
      ∀ P : Finset Plane, P.card = n → (lattice.induce (P : Set Plane)).Connected →
        ∃ g : lattice ≃g lattice, ∀ x ∈ P, g x ∈ S) : OMA.R_oeis_a392363_R1.H2 := by
  intro n hn ht
  by_cases he : n = 1
  · subst n; simpa using singletonBound
  obtain ⟨S,hs,hc,hu⟩ := h n (by omega) ht
  exact bound S hs hc hu

theorem checked : OMA.R_oeis_a392363_R1.H2 := assemble finalCoverage
end A392363Cube
theorem OMA.solution : OMA.R_oeis_a392363_R1.H2 := A392363Cube.checked
