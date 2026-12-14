import OMAStatements.S_mo_510284

/-! A finite search window for the entire containment-minimal rectangle frontier of a
polyomino with a known tiled seed. Cutting at two equal frontier profiles and splicing
the two parts preserves a genuine disjoint tiling. The width of a minimal rectangle
is bounded by the longer side of the seed. Compare the strip computations by
@Ho2ru and @sunidhiashtekar on the problem board. The original problem is due to
@liquidk, https://mathoverflow.net/questions/510284 . -/

namespace RectangleFrontier
open OMA.S_mo_510284
open scoped Classical

theorem mem_rect {w h : ℕ} {z : Cell} :
    z ∈ rectangle (w,h) ↔ 0 ≤ z.1 ∧ z.1 < w ∧ 0 ≤ z.2 ∧ z.2 < h := by
  constructor
  · intro hz
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    simp only [Finset.mem_range] at ha hb
    dsimp
    omega
  · rintro ⟨hx,hw,hy,hh⟩
    apply Finset.mem_image.mpr
    refine ⟨(z.1.toNat,z.2.toNat), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
      Finset.mem_range.mpr (by omega)⟩,Prod.ext (by dsimp;omega) (by dsimp;omega)⟩

set_option maxHeartbeats 4000000 in
theorem strip_height {tile : Finset Cell} {width height radius : ℕ}
    (extent : ∀ z ∈ tile, |z.1| ≤ (radius:ℤ) ∧ |z.2| ≤ (radius:ℤ))
    (minimal : Irreducible tile (width,height)) :
    height < width + 2^(width*(2*radius)) := by
  classical
  let piece (p a : Finset Cell) : Prop :=
    ∃ (s x y : Bool) (o : Cell), a = p.image (place s x y o)

  let shift (v : ℤ) (z : Cell) : Cell := (z.1,z.2+v)

  have shift_piece {p a : Finset Cell} (pa : piece p a) (v : ℤ) :
      piece p (a.image (shift v)) := by
    obtain ⟨s,x,y,⟨i,j⟩,rfl⟩ := pa
    refine ⟨s,x,y,(i,j+v),?_⟩
    rw [Finset.image_image]
    apply Finset.image_congr
    intro z _
    rcases z with ⟨u,t⟩
    cases s <;> cases x <;> cases y <;> simp [shift,place] <;> omega

  have subtiles {p : Finset Cell} {family : Finset (Finset Cell)}
      (sep : ∀ a ∈ family, ∀ b ∈ family, a ≠ b → Disjoint a b)
      (shapes : ∀ a ∈ family, piece p a) {f : Finset (Finset Cell)} (sub : f ⊆ family) :
      Tiles p (f.biUnion id) :=
    ⟨f,rfl,fun _ ha _ hb => sep _ (sub ha) _ (sub hb),fun _ ha => shapes _ (sub ha)⟩

  have shift_mem {v : ℤ} {s : Finset Cell} {z : Cell} :
      z ∈ s.image (shift v) ↔ shift (-v) z ∈ s := by
    constructor
    · intro h
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp h
      simpa [shift] using hw
    · intro h
      exact Finset.mem_image.mpr ⟨_,h,by cases z;simp [shift]⟩

  have shift_tiles {p a : Finset Cell} (h : Tiles p a) (v : ℤ) :
      Tiles p (a.image (shift v)) := by
    classical
    obtain ⟨f,rfl,sep,form⟩ := h
    refine ⟨f.image (fun s => s.image (shift v)),?_,?_,?_⟩
    · ext z
      constructor
      · intro hz
        obtain ⟨a,ha,za⟩ := Finset.mem_biUnion.mp hz
        obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
        apply shift_mem.mpr
        exact Finset.mem_biUnion.mpr ⟨u,hu,shift_mem.mp za⟩
      · intro hz
        obtain ⟨u,hu,zu⟩ := Finset.mem_biUnion.mp (shift_mem.mp hz)
        exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_image_of_mem _ hu,shift_mem.mpr zu⟩
    · intro a ha b hb ne
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hb
      apply Finset.disjoint_left.mpr
      intro z za zb
      exact Finset.disjoint_left.mp (sep _ hu _ hs (fun eq => ne (eq ▸ rfl)))
        (shift_mem.mp za) (shift_mem.mp zb)
    · intro a ha
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
      exact shift_piece (form _ hu) v

  have join_tiles {p a b : Finset Cell} (ha : Tiles p a) (hb : Tiles p b)
      (dis : Disjoint a b) : Tiles p (a ∪ b) := by
    classical
    obtain ⟨f,rfl,sf,pf⟩ := ha
    obtain ⟨g,rfl,sg,pg⟩ := hb
    refine ⟨f ∪ g,?_,?_,?_⟩
    · ext z
      simp only [Finset.mem_biUnion,Finset.mem_union, id_eq]
      constructor
      · rintro ⟨u,hu,hz⟩
        rcases hu with h|h
        · exact Or.inl ⟨u,h,hz⟩
        · exact Or.inr ⟨u,h,hz⟩
      · rintro (⟨u,h,hz⟩|⟨u,h,hz⟩)
        · exact ⟨u,Or.inl h,hz⟩
        · exact ⟨u,Or.inr h,hz⟩
    · have cross (u) (hu : u ∈ f) (s) (hs : s ∈ g) : Disjoint u s := by
        exact Finset.disjoint_left.mpr (fun z hz h => Finset.disjoint_left.mp dis
          (Finset.mem_biUnion.mpr ⟨u,hu,hz⟩) (Finset.mem_biUnion.mpr ⟨s,hs,h⟩))
      intro u hu s hs ne
      rcases Finset.mem_union.mp hu with hu|hu <;> rcases Finset.mem_union.mp hs with hs|hs
      · exact sf _ hu _ hs ne
      · exact cross _ hu _ hs
      · exact (cross _ hs _ hu).symm
      · exact sg _ hu _ hs ne
    · intro u hu
      exact (Finset.mem_union.mp hu).elim (pf u) (pg u)

  let lower (f : Finset (Finset Cell)) (i : ℕ) :=
    f.filter (fun a => ∃ c ∈ a, c.2 < (i:ℤ))

  let profile (f : Finset (Finset Cell)) (i w d : ℕ) :
      Finset (Fin w × Fin d) :=
    Finset.univ.filter (fun z => ((z.1.val:ℤ),(i:ℤ)+z.2.val) ∈ (lower f i).biUnion id)

  let bounded (p : Finset Cell) (d : ℕ) : Prop :=
    ∀ a, piece p a → ∀ u ∈ a, ∀ v ∈ a, u.2-v.2 ≤ (d:ℤ)

  have bounded_of_radius {p : Finset Cell} {r : ℕ}
      (h : ∀ z ∈ p, |z.1| ≤ (r:ℤ) ∧ |z.2| ≤ (r:ℤ)) : bounded p (2*r) := by
    intro a pa u hu v hv
    obtain ⟨s,x,y,o,rfl⟩ := pa
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨ax,ay⟩ := h a ha
    obtain ⟨bx,by'⟩ := h b hb
    rw [abs_le] at ax ay bx by'
    cases s <;> cases y <;> simp [place] <;> omega

  have splice {p : Finset Cell} {w h d i j : ℕ} (size : bounded p d)
      {f : Finset (Finset Cell)} (cover : f.biUnion id = rectangle (w,h))
      (sep : ∀ a ∈ f, ∀ b ∈ f, a ≠ b → Disjoint a b)
      (form : ∀ a ∈ f, piece p a)
      (ij : i < j) (jh : j ≤ h) (same : profile f i w d = profile f j w d) :
      Tiles p (rectangle (w,h-(j-i))) := by
    classical
    let L (a : ℕ) := (lower f a).biUnion id
    let U := (f \ lower f j).biUnion id
    have inside {a : Finset Cell} (ha : a ∈ f) {z : Cell} (hz : z ∈ a) :
        z ∈ rectangle (w,h) := cover ▸ Finset.mem_biUnion.mpr ⟨a,ha,hz⟩
    have low {a : ℕ} {z : Cell} (hz : z ∈ L a) :
        z ∈ rectangle (w,h) ∧ z.2 < (a:ℤ)+d := by
      obtain ⟨s,hs,hz⟩ := Finset.mem_biUnion.mp hz
      obtain ⟨hs,c,hc,cy⟩ := Finset.mem_filter.mp hs
      have := size s (form _ hs) _ hz _ hc
      exact ⟨inside hs hz,by omega⟩
    have below {a : ℕ} {z : Cell} (board : z ∈ rectangle (w,h)) (y : z.2 < a) :
        z ∈ L a := by
      obtain ⟨s,hs,hz⟩ := Finset.mem_biUnion.mp (cover.symm ▸ board)
      exact Finset.mem_biUnion.mpr ⟨s,Finset.mem_filter.mpr ⟨hs,z,hz,y⟩,hz⟩
    have upper {z : Cell} : z ∈ U ↔ z ∈ rectangle (w,h) ∧ z ∉ L j := by
      constructor
      · intro hz
        obtain ⟨s,hs,sz⟩ := Finset.mem_biUnion.mp hz
        obtain ⟨sf,sl⟩ := Finset.mem_sdiff.mp hs
        refine ⟨inside sf sz,?_⟩
        intro clash
        obtain ⟨a,al,az⟩ := Finset.mem_biUnion.mp clash
        exact Finset.disjoint_left.mp (sep _ sf _ (Finset.mem_filter.mp al).1
          (fun eq => sl (eq ▸ al))) sz az
      · rintro ⟨bz,nl⟩
        obtain ⟨s,fs,sz⟩ := Finset.mem_biUnion.mp (cover.symm ▸ bz)
        exact Finset.mem_biUnion.mpr ⟨s,Finset.mem_sdiff.mpr ⟨fs,
          fun m => nl (Finset.mem_biUnion.mpr ⟨s,m,sz⟩)⟩,sz⟩
    have move {a b : ℕ} (eq : profile f a w d = profile f b w d) {z : Cell}
        (above : (a:ℤ) ≤ z.2) (hz : z ∈ L a) : shift ((b:ℤ)-a) z ∈ L b := by
      obtain ⟨board,top⟩ := low hz
      obtain ⟨x0,xw,_,_⟩ := mem_rect.mp board
      let x : Fin w := ⟨z.1.toNat,by omega⟩
      let y : Fin d := ⟨(z.2-a).toNat,by omega⟩
      have xeq : (x.val:ℤ) = z.1 := by dsimp [x];omega
      have yeq : (y.val:ℤ) = z.2-a := by dsimp [y];omega
      have src : (x,y) ∈ profile f a w d := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _,?_⟩
        change ((x.val:ℤ),(a:ℤ)+y.val) ∈ L a
        simpa [xeq,yeq] using hz
      have dst := (Finset.mem_filter.mp (eq ▸ src)).2
      change ((x.val:ℤ),(b:ℤ)+y.val) ∈ L b at dst
      convert dst using 2 <;> simp [shift,xeq,yeq] <;> omega
    let v : ℤ := (i:ℤ)-j
    have equiv {z : Cell} (above : (i:ℤ) ≤ z.2) :
        z ∈ L i ↔ shift (-v) z ∈ L j := by
      constructor
      · intro hz
        simpa [v,neg_sub] using move same above hz
      · intro hz
        have hy : (j:ℤ) ≤ (shift (-v) z).2 := by dsimp [shift,v];omega
        have back := move same.symm hy hz
        have cancel : shift ((i:ℤ)-j) (shift (-v) z) = z := by
          apply Prod.ext
          · rfl
          · dsimp [shift,v];omega
        exact cancel ▸ back
    have dis : Disjoint (L i) (U.image (shift v)) := by
      apply Finset.disjoint_left.mpr
      intro z zl zu
      obtain ⟨board,nl⟩ := upper.mp (shift_mem.mp zu)
      have above : (i:ℤ) ≤ z.2 := by
        by_contra! h'
        apply nl (below board ?_)
        dsimp [shift,v];omega
      exact nl ((equiv above).mp zl)
    have region : L i ∪ U.image (shift v) = rectangle (w,h-(j-i)) := by
      ext z
      rw [Finset.mem_union,shift_mem,upper]
      have height : ((h-(j-i):ℕ):ℤ) = (h:ℤ)-(j-i:ℤ) := by omega
      constructor
      · rintro (zl|⟨board,nl⟩)
        · obtain ⟨bd,_⟩ := low zl
          obtain ⟨x0,xw,y0,yh⟩ := mem_rect.mp bd
          apply mem_rect.mpr
          refine ⟨x0,xw,y0,?_⟩
          by_cases above : (i:ℤ) ≤ z.2
          · have shifted := (low ((equiv above).mp zl)).1
            have sh := (mem_rect.mp shifted).2.2.2
            dsimp [shift,v] at sh;omega
          · omega
        · obtain ⟨x0,xw,_,yh⟩ := mem_rect.mp board
          have hi : (j:ℤ) ≤ (shift (-v) z).2 := by
            by_contra! e
            exact nl (below board e)
          apply mem_rect.mpr
          dsimp [shift,v] at x0 xw yh hi
          exact ⟨x0,xw,by omega,by omega⟩
      · intro hz
        obtain ⟨x0,xw,y0,yh⟩ := mem_rect.mp hz
        by_cases zl : z ∈ L i
        · exact Or.inl zl
        · have board : z ∈ rectangle (w,h) := mem_rect.mpr ⟨x0,xw,y0,by omega⟩
          have above : (i:ℤ) ≤ z.2 := by by_contra! hn;exact zl (below board hn)
          refine Or.inr ⟨mem_rect.mpr ?_,fun near => zl ((equiv above).mpr near)⟩
          dsimp [shift,v]
          exact ⟨x0,xw,by omega,by omega⟩
    rw [←region]
    exact join_tiles (subtiles sep form (Finset.filter_subset ..))
      (shift_tiles (subtiles sep form (Finset.sdiff_subset)) v) dis

  have height_bound {p : Finset Cell} {w h d : ℕ} (size : bounded p d)
      (irr : Irreducible p (w,h)) : h < w + 2^(w*d) := by
    classical
    obtain ⟨wp,wh,⟨f,cover,sep,form⟩,minimal⟩ := irr
    let states (k : Fin (h-w+1)) := profile f (w+k.val) w d
    have clash {a b : Fin (h-w+1)} (lt : a.val < b.val) (eq : states a = states b) : False := by
      have ib : w+a.val < w+b.val := by omega
      have bh : w+b.val ≤ h := by have := b.isLt; omega
      have shorter := splice size cover sep form ib bh eq
      exact minimal (w,h-(w+b.val-(w+a.val))) wp (by dsimp;omega) (by rfl)
        (by dsimp;omega) (by intro eq; have := congrArg Prod.snd eq; dsimp at this;omega) shorter
    have inj : Function.Injective states := by
      intro a b eq
      apply Fin.ext
      rcases lt_trichotomy a.val b.val with lt|same|gt
      · exact (clash lt eq).elim
      · exact same
      · exact (clash gt eq.symm).elim
    have bound := Fintype.card_le_of_injective _ inj
    simp only [Fintype.card_fin,Fintype.card_finset,Fintype.card_prod] at bound
    omega

  exact height_bound (bounded_of_radius extent) minimal

theorem seed_width {p : Finset Cell} {a b w h : ℕ} (a0 : 0<a) (ab : a≤b)
    (seed : Tiles p (rectangle (a,b))) (irr : Irreducible p (w,h)) : w ≤ b := by
  by_contra! lt
  exact irr.2.2.2 (a,b) a0 ab (by dsimp;omega) (by have := irr.2.1; dsimp at *;omega)
    (by intro eq; have := congrArg Prod.fst eq;dsimp at this;omega) seed

theorem minimal_below {p : Finset Cell} {w h : ℕ} (w0 : 0<w) (wh : w≤h)
    (tiled : Tiles p (rectangle (w,h))) :
    ∃ r : ℕ × ℕ, Irreducible p r ∧ r.1 ≤ w ∧ r.2 ≤ h := by
  classical
  let P (k : ℕ) := ∃ a b : ℕ, 0<a ∧ a≤b ∧ a≤w ∧ b≤h ∧ a+b=k ∧ Tiles p (rectangle (a,b))
  have ok : ∃ k, P k := ⟨_,w,h,w0,wh,le_rfl,le_rfl,rfl,tiled⟩
  obtain ⟨a,b,ap,ab,aw,bh,eq,fill⟩ := Nat.find_spec ok
  refine ⟨(a,b),⟨ap,ab,fill,?_⟩,aw,bh⟩
  rintro ⟨x,y⟩ xp xy xa yb ne s
  apply Nat.find_min ok (m := x+y) _ ⟨x,y,xp,xy,xa.trans aw,yb.trans bh,rfl,s⟩
  dsimp at xa yb
  by_contra! bad
  exact ne (Prod.ext (by dsimp;omega) (by dsimp;omega))

theorem rect_fits {a b w h : ℕ} (ap : 0<a) (ab : a≤b) (wp : 0<w) (wh : w≤h)
    (tiled : Tiles (rectangle (a,b)) (rectangle (w,h))) : a≤w ∧ b≤h := by
  classical
  obtain ⟨f,cover,_,shape⟩ := tiled
  have origin : ((0:ℤ), (0:ℤ)) ∈ rectangle (w,h) := mem_rect.mpr (by dsimp;omega)
  obtain ⟨s,sf,_⟩ := Finset.mem_biUnion.mp (cover.symm ▸ origin)
  obtain ⟨sw,fx,fy,o,form⟩ := shape _ sf
  have hit {c : Cell} (mem : c ∈ rectangle (a,b)) :
      place sw fx fy o c ∈ rectangle (w,h) := by
    rw [←cover]
    exact Finset.mem_biUnion.mpr ⟨s,sf,form ▸ Finset.mem_image_of_mem _ mem⟩
  have z := mem_rect.mp (hit (c := (0,0)) (mem_rect.mpr (by dsimp;omega)))
  have endpt := mem_rect.mp (hit (c := ((a:ℤ)-1,(b:ℤ)-1)) (mem_rect.mpr (by dsimp;omega)))
  cases sw <;> cases fx <;> cases fy <;> simp [place] at z endpt <;> omega

end RectangleFrontier

namespace OMA.R_mo_510284_R1
open OMA.S_mo_510284 RectangleFrontier
open scoped Classical

/-- Recognize a tiled rectangle by row transitions between bounded occupation masks.
The new pieces fill the current row and leave the next mask one row higher. -/
def H1 : Prop :=
  ∀ (p : Finset Cell) (r : ℕ), (∀ z ∈ p, |z.1| ≤ (r:ℤ) ∧ |z.2| ≤ (r:ℤ)) →
    let accept (w h : ℕ) := ∃ mask : ℕ → Finset Cell, mask 0 = ∅ ∧ mask h = ∅ ∧
      ∀ j < h, mask j ⊆ rectangle (w,2*r) ∧ mask (j+1) ⊆ rectangle (w,2*r) ∧
        ∃ add ⊆ rectangle (w,2*r+1), Tiles p add ∧ Disjoint (mask j) add ∧
          mask j ∪ add = rectangle (w,1) ∪
            (mask (j+1)).image (fun c : Cell => (c.1,c.2+1))
    ∀ w h : ℕ, 0<w → w≤h → (accept w h ↔ Tiles p (rectangle (w,h)))

/-- Construct connected tiles whose finite row-transition tables have arbitrarily
many coordinate-minimal accepted entries in the specified window. -/
def H2 : Prop :=
  ∀ n : ℕ, 0<n → ∃ (p : Finset Cell) (r B : ℕ),
    IsPolyomino p ∧ (∀ z ∈ p, |z.1| ≤ (r:ℤ) ∧ |z.2| ≤ (r:ℤ)) ∧
    let accept (w h : ℕ) := ∃ mask : ℕ → Finset Cell, mask 0 = ∅ ∧ mask h = ∅ ∧
      ∀ j < h, mask j ⊆ rectangle (w,2*r) ∧ mask (j+1) ⊆ rectangle (w,2*r) ∧
        ∃ add ⊆ rectangle (w,2*r+1), Tiles p add ∧ Disjoint (mask j) add ∧
          mask j ∪ add = rectangle (w,1) ∪
            (mask (j+1)).image (fun c : Cell => (c.1,c.2+1))
    let grid : Finset (ℕ × ℕ) := (Finset.range (B+1)).product (Finset.range (B+2^(B*(2*r))+1))
    let pos : Finset (ℕ × ℕ) := grid.filter (fun (z : ℕ × ℕ) => 0<z.1 ∧ z.1≤z.2 ∧ z.2<z.1+2^(z.1*(2*r)) ∧ accept z.1 z.2)
    let front : Finset (ℕ × ℕ) := pos.filter (fun (z : ℕ × ℕ) => ∀ t ∈ pos, t.1≤z.1 → t.2≤z.2 → t=z)
    n ≤ front.card

theorem main : H1 → H2 → type_of% @OMA.S_mo_510284.main := by
  classical
  intro valid many n hn
  obtain ⟨p,r,B,poly,extent,count⟩ := many n hn
  let accept (w h : ℕ) := ∃ mask : ℕ → Finset Cell, mask 0 = ∅ ∧ mask h = ∅ ∧
      ∀ j < h, mask j ⊆ rectangle (w,2*r) ∧ mask (j+1) ⊆ rectangle (w,2*r) ∧
        ∃ add ⊆ rectangle (w,2*r+1), Tiles p add ∧ Disjoint (mask j) add ∧
          mask j ∪ add = rectangle (w,1) ∪
            (mask (j+1)).image (fun c : Cell => (c.1,c.2+1))
  let grid : Finset (ℕ × ℕ) := (Finset.range (B+1)).product (Finset.range (B+2^(B*(2*r))+1))
  let pos : Finset (ℕ × ℕ) := grid.filter (fun (z : ℕ × ℕ) => 0<z.1 ∧ z.1≤z.2 ∧ z.2<z.1+2^(z.1*(2*r)) ∧ accept z.1 z.2)
  let front : Finset (ℕ × ℕ) := pos.filter (fun (z : ℕ × ℕ) => ∀ t ∈ pos, t.1≤z.1 → t.2≤z.2 → t=z)
  change n ≤ front.card at count
  have check (w h : ℕ) (wp : 0<w) (wh : w≤h) : accept w h ↔ Tiles p (rectangle (w,h)) :=
    valid p r extent w h wp wh
  obtain ⟨S,sub,card⟩ := Finset.exists_subset_card_eq count
  have least (z : ℕ × ℕ) (hz : z ∈ S) : Irreducible p z := by
    obtain ⟨zp,minimum⟩ := Finset.mem_filter.mp (sub hz)
    obtain ⟨zg,z0,zh,_,za⟩ := Finset.mem_filter.mp zp
    obtain ⟨zw,zt⟩ := Finset.mem_product.mp zg
    have zwB := Finset.mem_range.mp zw
    have zhB := Finset.mem_range.mp zt
    refine ⟨z0,zh,(check _ _ z0 zh).mp za,?_⟩
    rintro ⟨x,y⟩ xp xy xz yz ne tile
    obtain ⟨⟨a,b⟩,irr,ax,by'⟩ := minimal_below xp xy tile
    have a0 := irr.1
    have ab := irr.2.1
    have height := strip_height extent irr
    have hit : (a,b) ∈ pos := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_,Finset.mem_range.mpr ?_⟩,
        a0,ab,height,(check _ _ a0 ab).mpr irr.2.2.1⟩ <;> dsimp at * <;> omega
    have same := minimum (a,b) hit (ax.trans xz) (by'.trans yz)
    apply ne
    have xeq := congrArg Prod.fst same
    have yeq := congrArg Prod.snd same
    apply Prod.ext <;> dsimp at * <;> omega
  refine ⟨p,S,poly,card,least,?_⟩
  intro a ha b hb ne fit
  have ia := least a ha
  have ib := least b hb
  obtain ⟨aw,bh⟩ := rect_fits ia.1 ia.2.1 ib.1 ib.2.1 fit
  exact ib.2.2.2 a ia.1 ia.2.1 aw bh ne ia.2.2.1
end OMA.R_mo_510284_R1
