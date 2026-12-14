import OMAReductions.R_oeis_a214294_R2

-- Credit: @Deldor14
-- The separation into finite boards and large-board rim calculations follows
-- @lania980's notes #1036865 and #1033476. The mod-six multiset below keeps
-- joint row/column residue counts, including the signed-stripe tests.

namespace OMA.R_oeis_a214294_R2_H2_R1
open OMA.S_oeis_a214294

/-- Finite packing instances. A placement is encoded by a legal anchor and
two orientation bits. It is enough to rule out exactly one extra tile. -/
def H1 : Prop :=
  ∀ n : ℕ, 17 ≤ n → n < 68 →
    let k := (n^2-12)/5+1
    ∀ A : Fin k → Fin (n-2) × Fin (n-2) × Fin 2 × Fin 2,
      let tile (i : Fin k) := vCells (A i).1 (A i).2.1 (A i).2.2.1 (A i).2.2.2
      ∃ i j, i ≠ j ∧ ¬ Disjoint (tile i) (tile j)

/-- In the large-board test G contains only whole tiles touching the selected
rim. Interior tiles are summarized by 144 types. A contradiction may use any
width from 25 through the half-width, so a certificate can use a fixed narrow
rim whenever its edge arguments suffice. -/
def H2 : Prop :=
  ∀ n : ℕ, 68 ≤ n → ∃ w : ℕ, 25 ≤ w ∧ w ≤ (n+1)/2 ∧
    let B := (Finset.range n) ×ˢ (Finset.range n)
    let rim := B.filter fun p => p.1 < w ∨ p.2 < w ∨ n ≤ p.1+w ∨ n ≤ p.2+w
    ∀ (H : Finset (ℕ × ℕ)) (G : Finset (Finset (ℕ × ℕ))),
      let count (s t : Bool) := (Finset.univ.filter (fun p : Fin 81 =>
        (if s then n-1-p.val/9 else p.val/9, if t then n-1-p.val%9 else p.val%9) ∈ H)).card
      H ⊆ B → (H.card = 9 ∨ H.card = 10 ∨ H.card = 11) → H.card % 5 = n^2 % 5 →
      (∀ s t, 2 ≤ count s t) → (∃ s t, count s t = 2) →
      IsPacking n G → (∀ t ∈ G, (t ∩ rim).Nonempty) →
      Disjoint (G.biUnion id) H → rim ⊆ H ∪ G.biUnion id →
      ∀ M : Multiset (Fin 6 × Fin 6 × Fin 2 × Fin 2),
        ∃ r : Fin 6 × Fin 6,
          let same (p : ℕ × ℕ) := p.1%6 = r.1.val ∧ p.2%6 = r.2.val
          ((B \ (H ∪ G.biUnion id)).filter same).card ≠
            (M.map (fun k => ((vCells k.1 k.2.1 k.2.2.1 k.2.2.2).filter same).card)).sum

lemma shift_tile (i j a b s t : ℕ) :
    (vCells i j a b).image (fun p => (s+p.1,t+p.2)) = vCells (s+i) (t+j) a b := by
  simp only [vCells,Finset.image_union,Finset.image_image,Function.comp_def,Nat.add_assoc]

/-- Translating the anchor by multiples of six leaves every joint residue
count unchanged, including cells that cross the boundary of the residue box. -/
lemma tile_residues (i j a b : ℕ) (r : Fin 6 × Fin 6) :
    let same (p : ℕ × ℕ) := p.1%6 = r.1.val ∧ p.2%6 = r.2.val
    ((vCells i j a b).filter same).card =
      ((vCells (i%6) (j%6) a b).filter same).card := by
  intro same
  let f (p : ℕ × ℕ) := (6*(i/6)+p.1,6*(j/6)+p.2)
  have move : (vCells (i%6) (j%6) a b).image f = vCells i j a b := by
    have := shift_tile (i%6) (j%6) a b (6*(i/6)) (6*(j/6))
    simpa [f,Nat.div_add_mod] using this
  have stable (p : ℕ × ℕ) : same (f p) ↔ same p := by simp [same,f,Nat.add_mod]
  have inj : Function.Injective f := by
    rintro ⟨x,y⟩ ⟨z,u⟩ e
    simpa [f] using e
  rw [← move, Finset.filter_image,Finset.card_image_of_injective _ inj]
  simp only [stable]

lemma subpacking {n : ℕ} {F G : Finset (Finset (ℕ × ℕ))} (h : IsPacking n F) (sub : G ⊆ F) :
    IsPacking n G :=
  ⟨fun t ht => h.1 t (sub ht),fun _ ht _ hu ne => h.2 (sub ht) (sub hu) ne⟩

lemma packed_inside {n : ℕ} {F : Finset (Finset (ℕ × ℕ))} (h : IsPacking n F) :
    F.biUnion id ⊆ (Finset.range n) ×ˢ (Finset.range n) := by
  intro p hp
  obtain ⟨t,ht,hu⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨i,j,a,b,hi,hj,ha,hb,rfl⟩ := h.1 t ht
  change p ∈ vCells i j a b at hu
  rcases p with ⟨r,c⟩
  simp only [vCells,Finset.mem_union,Finset.mem_image,Finset.mem_range,Prod.mk.injEq] at hu
  simp only [Finset.mem_product,Finset.mem_range]
  rcases hu with ⟨k,hk,hr,hc⟩|⟨k,hk,hr,hc⟩ <;> omega

-- The area argument is also used in the parent reduction (PR #149898).
lemma packing_area {n : ℕ} {F : Finset (Finset (ℕ × ℕ))} (h : IsPacking n F) :
    (((Finset.range n) ×ˢ (Finset.range n)) \ F.biUnion id).card + 5*F.card = n^2 := by
  have five (i j a b : ℕ) (ha : a ≤ 1) (hb : b ≤ 1) : (vCells i j a b).card = 5 := by
    have move := shift_tile 0 0 a b i j
    simp only [Nat.add_zero] at move
    rw [← move, Finset.card_image_of_injective]
    · interval_cases a <;> interval_cases b <;> decide
    · rintro ⟨x,y⟩ ⟨z,u⟩ e
      simpa using e
  have covered : (F.biUnion id).card = 5*F.card := by
    rw [Finset.card_biUnion h.2]
    calc _ = ∑ _t ∈ F, 5 := by
           apply Finset.sum_congr rfl
           intro t ht
           obtain ⟨i,j,a,b,_,_,ha,hb,rfl⟩ := h.1 t ht
           exact five i j a b ha hb
         _ = _ := by simp [Nat.mul_comm]
  simpa [covered,pow_two] using Finset.card_sdiff_add_card_eq_card (packed_inside h)

lemma residue_profile {n : ℕ} (F : Finset (Finset (ℕ × ℕ))) (h : IsPacking n F) :
    ∃ M : Multiset (Fin 6 × Fin 6 × Fin 2 × Fin 2), ∀ r : Fin 6 × Fin 6,
      let same (p : ℕ × ℕ) := p.1%6 = r.1.val ∧ p.2%6 = r.2.val
      ((F.biUnion id).filter same).card =
        (M.map (fun k => ((vCells k.1 k.2.1 k.2.2.1 k.2.2.2).filter same).card)).sum := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨0,fun _ => by simp⟩
  | @insert t F ht ih =>
    obtain ⟨M,hm⟩ := ih (subpacking h (Finset.subset_insert t F))
    obtain ⟨i,j,a,b,_,_,ha,hb,shape⟩ := h.1 t (Finset.mem_insert_self _ _)
    let K : Fin 6 × Fin 6 × Fin 2 × Fin 2 :=
      (⟨i%6,Nat.mod_lt _ (by decide)⟩,⟨j%6,Nat.mod_lt _ (by decide)⟩,⟨a,by omega⟩,⟨b,by omega⟩)
    refine ⟨K ::ₘ M, fun r => ?_⟩
    intro same
    have dt : Disjoint t (F.biUnion id) := by
      apply Finset.disjoint_left.mpr
      intro p hp hF
      obtain ⟨u,hu,hpu⟩ := Finset.mem_biUnion.mp hF
      have ne : t ≠ u := fun eq => ht (eq ▸ hu)
      exact Finset.disjoint_left.mp (h.2 (Finset.mem_insert_self t F) (Finset.mem_insert_of_mem hu) ne) hp hpu
    rw [Finset.biUnion_insert, id_eq, Finset.filter_union,Finset.card_union_of_disjoint
      (dt.mono (Finset.filter_subset same t) (Finset.filter_subset same _)),Multiset.map_cons,Multiset.sum_cons]
    have cell := tile_residues i j a b r
    change (t.filter same).card + _ = _ + _
    rw [shape]
    exact congrArg₂ (· + ·) cell (hm r)

lemma finite_obstruction (small : H1) {n : ℕ} (hn : 17 ≤ n) (limit : n < 68)
    {F : Finset (Finset (ℕ × ℕ))} (pack : IsPacking n F)
    (size : F.card = (n^2-12)/5+1) : False := by
  classical
  let k := (n^2-12)/5+1
  let e : Fin k ≃ F := Fintype.equivOfCardEq (by simpa [k] using size.symm)
  have legal (i : Fin k) := pack.1 (e i).val (e i).property
  choose x y a b hx hy ha hb he using legal
  let A (i : Fin k) : Fin (n-2) × Fin (n-2) × Fin 2 × Fin 2 :=
    (⟨x i,by have := hx i; omega⟩,⟨y i,by have := hy i; omega⟩,
      ⟨a i,by have := ha i; omega⟩,⟨b i,by have := hb i; omega⟩)
  obtain ⟨i,j,ne,bad⟩ := small n hn limit A
  apply bad
  change Disjoint (vCells (x i) (y i) (a i) (b i)) (vCells (x j) (y j) (a j) (b j))
  rw [← he i,← he j]
  exact pack.2 (e i).property (e j).property (fun h => ne (e.injective (Subtype.ext h)))

lemma rim_complement {n : ℕ} (F R : Finset (Finset (ℕ × ℕ))) (pack : IsPacking n F)
    (sub : R ⊆ F) :
    (Finset.range n) ×ˢ (Finset.range n) \
        ((((Finset.range n) ×ˢ (Finset.range n)) \ F.biUnion id) ∪ R.biUnion id) =
      (F \ R).biUnion id := by
  ext p
  simp only [Finset.mem_sdiff,Finset.mem_union,Finset.mem_biUnion,id_eq]
  constructor
  · rintro ⟨hb,h⟩
    push Not at h
    obtain ⟨u,hu,hp⟩ := h.1 hb
    exact ⟨u,⟨hu,fun hr => h.2 u hr hp⟩,hp⟩
  · rintro ⟨u,⟨hu,nu⟩,hp⟩
    refine ⟨packed_inside pack (Finset.mem_biUnion.mpr ⟨u,hu,hp⟩),?_⟩
    rintro (⟨_,bad⟩|⟨v,hv,hpv⟩)
    · exact bad ⟨u,hu,hp⟩
    · exact Finset.disjoint_left.mp (pack.2 hu (sub hv) (fun eq => nu (eq ▸ hv))) hp hpv

theorem main : H1 → H2 → OMA.R_oeis_a214294_R2.H2 := by
  classical
  intro small large n hn F pack H count sizes corners tight
  have area := packing_area pack
  change H.card + 5*F.card = n^2 at area
  have nr : 12 ≤ n^2 := by nlinarith
  by_cases limit : n < 68
  · apply finite_obstruction small hn limit pack
    rcases sizes with e|e|e <;> omega
  obtain ⟨w,_,_,ex⟩ := large n (by omega)
  let B := (Finset.range n) ×ˢ (Finset.range n)
  let rim := B.filter fun p => p.1<w ∨ p.2<w ∨ n≤p.1+w ∨ n≤p.2+w
  let G := F.filter fun t => (t ∩ rim).Nonempty
  have sub : G ⊆ F := Finset.filter_subset _ _
  have gr : ∀ t ∈ G, (t ∩ rim).Nonempty := fun _ h => (Finset.mem_filter.mp h).2
  have sep : Disjoint (G.biUnion id) H := by
    apply Finset.disjoint_left.mpr
    intro p hp hole
    obtain ⟨t,ht,hp⟩ := Finset.mem_biUnion.mp hp
    exact (Finset.mem_sdiff.mp hole).2 (Finset.mem_biUnion.mpr ⟨t,sub ht,hp⟩)
  have cov : rim ⊆ H ∪ G.biUnion id := by
    intro p hp
    apply Finset.mem_union.mpr
    by_cases h : p ∈ F.biUnion id
    · right
      obtain ⟨t,ht,inside⟩ := Finset.mem_biUnion.mp h
      exact Finset.mem_biUnion.mpr ⟨t,Finset.mem_filter.mpr ⟨ht,⟨p,Finset.mem_inter.mpr ⟨inside,hp⟩⟩⟩,inside⟩
    · exact Or.inl (Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hp).1,h⟩)
  obtain ⟨M,hm⟩ := residue_profile (F \ G) (subpacking pack Finset.sdiff_subset)
  have mod5 : H.card%5 = n^2%5 := by omega
  obtain ⟨r,bad⟩ := ex H G Finset.sdiff_subset sizes mod5 corners (tight (by omega))
    (subpacking pack sub) gr sep cov M
  apply bad
  change ((B \ (H ∪ G.biUnion id)).filter _).card = _
  rw [show B \ (H ∪ G.biUnion id) = (F \ G).biUnion id from rim_complement F G pack sub]
  exact hm r

end OMA.R_oeis_a214294_R2_H2_R1
