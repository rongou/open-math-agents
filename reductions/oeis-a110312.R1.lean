import OMAStatements.S_oeis_a110312

/-
Related work. Kish (2026) reports the impossibility of a two-piece
polygonal dissection into an arbitrary rectangle for n ≥ 5
(https://hexagonmath.org/2611.01467v1), and a restricted three-piece
hexagon-to-square result for at most eight reflex corners
(https://hexagonmath.org/2612.00207v1). The argument below was developed
separately. It treats the square, using disk covers, area and vertex
counts. For two subsets and equal area, it needs no polygonal boundary.
Neither reference is used as a hypothesis.
-/

namespace OMA.R_oeis_a110312_R1
open OMA.S_oeis_a110312 Set Filter Topology
open scoped Classical

/-- Finite Hall obstruction for prescribed rigid motions. Distinct compositions
are counted as maps; crossings of the unknown piece boundaries do not have
to be supplied by the certificate. -/
theorem finite_matching {k : ℕ} (C : Fin k → Set P) (g : Fin k → P ≃ᵢ P)
    (A B : Set P) (closed : ∀ i, IsClosed (C i)) (hB : IsClosed B)
    (cover : (⋃ i,C i)=A) (target : ∀ i, g i '' C i⊆B)
    (separate : Pairwise fun i j => Disjoint (interior (g i '' C i)) (interior (g j '' C j)))
    (x : P) (F D : Finset (P ≃ᵢ P)) (inA : ∀ u∈F, u x∈interior A)
    (inD : ∀ u∈F, ∀ i, g i (u x)∈B → u.trans (g i)∈D) : F.card≤D.card := by
  classical
  have src : ∀ᶠ y in 𝓝 x, ∀ u : F, u.val y∈A := by
    apply Filter.eventually_all.mpr; intro u
    exact (u.val.continuous.tendsto x).eventually (mem_interior_iff_mem_nhds.mp (inA u u.property))
  have dst : ∀ᶠ y in 𝓝 x, ∀ u : F, ∀ i, g i (u.val y)∈B → g i (u.val x)∈B := by
    apply Filter.eventually_all.mpr; intro u
    apply Filter.eventually_all.mpr; intro i
    by_cases h : g i (u.val x)∈B
    · exact Filter.Eventually.of_forall (fun _ _ => h)
    · have h' := (hB.preimage ((g i).continuous.comp u.val.continuous)).isOpen_compl.mem_nhds h
      filter_upwards [h'] with z hz
      exact fun hf => (hz hf).elim
  let G (ij : F×Fin k) := (frontier (ij.1.val ⁻¹' C ij.2))ᶜ
  have dense : Dense (⋂ t,G t) := by
    apply dense_iInter_of_isOpen (fun _ => isClosed_frontier.isOpen_compl)
    intro t p
    rw [closure_compl,interior_frontier ((closed t.2).preimage t.1.val.continuous)]
    simp
  obtain ⟨y,hy,sy,dy⟩ := ((mem_closure_iff_frequently.mp (dense x)).and_eventually (src.and dst)).exists
  have choosePiece (u : F) : ∃ i, u.val y∈interior (C i) := by
    have hu := sy u
    rw [← cover,mem_iUnion] at hu
    obtain ⟨i,hi⟩ := hu
    refine ⟨i,?_⟩
    have away := mem_iInter.mp hy (u,i)
    have inside : y∈interior (u.val ⁻¹' C i) := by
      by_contra h; exact away ⟨subset_closure hi,h⟩
    change y∈u.val.toHomeomorph ⁻¹' interior (C i)
    rw [u.val.toHomeomorph.preimage_interior]; exact inside
  choose i hi using choosePiece
  let T (u : F) := u.val.trans (g (i u))
  have owned (u : F) : T u y∈interior (g (i u) '' C (i u)) := by
    change T u y∈interior ((g (i u)).toHomeomorph '' C (i u))
    rw [← (g (i u)).toHomeomorph.image_interior]
    exact ⟨u.val y,hi u,rfl⟩
  have memD (u : F) : T u∈D := inD u u.property (i u) (dy u _ (target _ ⟨u.val y,interior_subset (hi u),rfl⟩))
  let put (u : F) : D := ⟨T u,memD u⟩
  have inj : Function.Injective put := by
    intro u v eq
    have maps : T u=T v := congrArg Subtype.val eq
    have same : i u=i v := by
      by_contra ne
      exact Set.disjoint_left.mp (separate ne) (owned u) (maps ▸ owned v)
    apply Subtype.ext; apply IsometryEquiv.ext
    intro z; apply (g (i u)).injective
    have ev := congrArg (fun h : P ≃ᵢ P => h z) maps
    simpa [T,same] using ev
  simpa using Fintype.card_le_of_injective put inj

theorem piece_closed {S : Set P} (h : IsPolygonalPiece S) : IsClosed S :=
  h.2.1 ▸ isClosed_closure

theorem target_closed (s : ℝ) : IsClosed (square s) := by
  have h (i : Fin 2) : Continuous (fun p:P => p i) := by fun_prop
  exact (isClosed_le continuous_const (h 0)).inter ((isClosed_le (h 0) continuous_const).inter
    ((isClosed_le continuous_const (h 1)).inter (isClosed_le (h 1) continuous_const)))

theorem poly_closed (n : ℕ) : IsClosed (regularPolygon n) :=
  ((Set.finite_range _).isCompact_convexHull ℝ).isClosed

/-- Forward and reverse orbit tests for one and the same tuple of isometries. -/
theorem motions_pass {n k : ℕ} {s : ℝ} (h : DissectsInto (regularPolygon n) (square s) k) :
    let A := regularPolygon n
    let B := square s
    ∃ g : Fin k → P ≃ᵢ P, (∃ C : Fin k → Set P, (∀ j, IsPolygonalPiece (C j)) ∧
      (⋃ j,C j)=A ∧ (Pairwise fun j l => Disjoint (interior (C j)) (interior (C l))) ∧
      (⋃ j,g j '' C j)=B ∧ (Pairwise fun j l => Disjoint (interior (g j '' C j)) (interior (g l '' C l)))) ∧
      ∀ (b : Bool) (x : P) (F D : Finset (P ≃ᵢ P)),
      (∀ u∈F, u x∈interior (if b then B else A)) →
      (∀ u∈F, ∀ i, (if b then (g i).symm else g i) (u x)∈(if b then A else B) →
        u.trans (if b then (g i).symm else g i)∈D) → F.card≤D.card := by
  intro A B
  obtain ⟨C,g,poly,old,pold,new,pnew⟩ := h
  have back (i : Fin k) : (g i).symm '' (g i '' C i)=C i := by
    ext p; simp
  refine ⟨g,⟨C,poly,old,pold,new,pnew⟩,fun b x F D => ?_⟩
  cases b
  · exact finite_matching C g A B (fun i => piece_closed (poly i)) (target_closed s) old
      (fun i => by change _ ⊆ square s; rw [←new]; exact subset_iUnion (fun j => g j '' C j) i) pnew x F D
  · apply finite_matching (fun i => g i '' C i) (fun i => (g i).symm) B A
      (fun i => (g i).toHomeomorph.isClosedMap _ (piece_closed (poly i))) (poly_closed n) new
    · intro i; rw [back]; change C i ⊆ regularPolygon n; rw [←old]; exact subset_iUnion C i
    · simpa only [back] using pold

/-- For two moves, a segment of the relative isometry has only one more
possible target position than source positions. The inequality is independent
of piece boundaries and permits reflections and glide reflections. -/
theorem walk_two {n : ℕ} {s : ℝ} (h : DissectsInto (regularPolygon n) (square s) 2) :
    ∃ g : Fin 2 → P ≃ᵢ P, (∃ C : Fin 2 → Set P, (∀ j, IsPolygonalPiece (C j)) ∧
      (⋃ j,C j)=regularPolygon n ∧ (Pairwise fun j l => Disjoint (interior (C j)) (interior (C l))) ∧
      (⋃ j,g j '' C j)=square s ∧ (Pairwise fun j l => Disjoint (interior (g j '' C j)) (interior (g l '' C l)))) ∧
      ∀ (m : ℕ) (u : Fin (m+1) → P ≃ᵢ P) (x : P),
      Function.Injective u →
      (∀ j : Fin m, (u j.castSucc).trans (g 1)=(u j.succ).trans (g 0)) →
      (Finset.univ.filter (fun j : Fin m => u j.castSucc x∈interior (regularPolygon n))).card ≤
        (Finset.univ.filter (fun j : Fin (m+1) => g 0 (u j x)∈square s)).card := by
  classical
  obtain ⟨g,shape,pass⟩ := motions_pass h
  refine ⟨g,shape,fun m u x inj step => ?_⟩
  let I := Finset.univ.filter (fun j : Fin m => u j.castSucc x∈interior (regularPolygon n))
  let J := Finset.univ.filter (fun j : Fin (m+1) => g 0 (u j x)∈square s)
  let F := I.image (fun j => u j.castSucc)
  let D := J.image (fun j => (u j).trans (g 0))
  have small : F.card≤D.card := by
    apply pass false x F D
    · intro v hv; obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hv; exact (Finset.mem_filter.mp hj).2
    · intro v hv i hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hv
      fin_cases i
      · exact Finset.mem_image.mpr ⟨j.castSucc,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,rfl⟩
      · have eq := step j
        have atx := congrArg (fun t : P ≃ᵢ P => t x) eq
        change g 1 (u j.castSucc x) ∈ square s at hi
        change g 1 (u j.castSucc x)=g 0 (u j.succ x) at atx
        exact Finset.mem_image.mpr ⟨j.succ,Finset.mem_filter.mpr ⟨Finset.mem_univ _,atx ▸ hi⟩,eq.symm⟩
  have count : F.card=I.card := Finset.card_image_of_injective I (inj.comp (Fin.castSucc_injective _))
  change I.card≤J.card
  rw [← count]; exact small.trans Finset.card_image_le

theorem positive_pieces {n k : ℕ} {s : ℝ} (hn : 0<n)
    (h : DissectsInto (regularPolygon n) (square s) k) : 0<k := by
  by_contra! h0
  have hk : k=0 := by omega
  subst k
  obtain ⟨C,g,_,eq,_⟩ := h
  have hem : regularPolygon n=∅ := by simpa using eq.symm
  have hv : vertex n 0∈regularPolygon n := subset_convexHull ℝ _ ⟨⟨0,hn⟩,rfl⟩
  simp [hem] at hv

theorem dist_sq (p q : P) : dist p q ^ 2=(p 0-q 0)^2+(p 1-q 1)^2 := by
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_two]; simp [Real.dist_eq,sq_abs]

theorem vertex_dist (n j : ℕ) : dist (vertex n j) 0=1 := by
  have hh := dist_sq (vertex n j) 0
  change dist (vertex n j) 0 ^ 2=(Real.cos _-0)^2+(Real.sin _-0)^2 at hh
  rw [sub_zero,sub_zero,Real.cos_sq_add_sin_sq] at hh
  nlinarith [dist_nonneg (x:=vertex n j) (y:=0)]

theorem distinct_vertices (n : ℕ) : Function.Injective (fun i : Fin n => vertex n i.val) := by
  intro i j h
  let ang (r : Fin n) : ℝ := 2*Real.pi*r.val/n
  have hn : (0:ℝ)<n := by exact_mod_cast i.pos
  have bound (r : Fin n) : ang r∈Set.Ico 0 (0+2*Real.pi) := by
    refine ⟨by dsimp [ang]; positivity,?_⟩
    rw [zero_add]; apply (div_lt_iff₀ hn).mpr
    exact mul_lt_mul_of_pos_left (by exact_mod_cast r.isLt) (by positivity)
  have hc : Real.cos (ang i)=Real.cos (ang j) := congrArg (fun p:P => p 0) h
  have hs : Real.sin (ang i)=Real.sin (ang j) := congrArg (fun p:P => p 1) h
  let : Fact (0<2*Real.pi) := ⟨by positivity⟩
  have ha := (AddCircle.coe_eq_coe_iff_of_mem_Ico (bound i) (bound j)).mp (Real.Angle.cos_sin_inj hc hs)
  have mult := (div_left_inj' hn.ne').mp ha
  have ev : (i.val:ℝ)=j.val := (mul_right_inj' (show (2*Real.pi)≠0 by positivity)).mp mult
  exact Fin.ext (by exact_mod_cast ev)

theorem endpoint_contact {x s a b R : ℝ} (hx : 0≤x) (hs : x ≤ s)
    (low : (0-a)^2+b≤R) (high : (s-a)^2+b≤R) (hit : (x-a)^2+b=R) : x=0 ∨ x=s := by
  by_contra! h
  have h1 : 0<x := lt_of_le_of_ne hx (Ne.symm h.1)
  have h2 : x<s := lt_of_le_of_ne hs h.2
  have same : (s-x)*(R-((0-a)^2+b))+x*(R-((s-a)^2+b)) = -s*x*(s-x) := by rw [← hit]; ring
  have pos := mul_pos (mul_pos (h1.trans h2) h1) (sub_pos.mpr h2)
  nlinarith only [same,pos,mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr low),mul_nonneg hx (sub_nonneg.mpr high)]

/-- A square contained in a closed disk can touch its circle only at corners.
An isometric regular n-gon therefore cannot fill a square in one piece for n>4. -/
theorem one_piece_bound {n : ℕ} {s : ℝ} (hs : 0<s)
    (h : DissectsInto (regularPolygon n) (square s) 1) : n≤4 := by
  obtain ⟨C,g,_,hA,_,hB,_⟩ := h
  have union_one (f : Fin 1 → Set P) : (⋃ j,f j)=f 0 := by
    ext x; simp only [mem_iUnion]; constructor
    · rintro ⟨j,hj⟩; simpa only [Subsingleton.elim j 0] using hj
    · exact fun hx => ⟨0,hx⟩
  have im : g 0 '' regularPolygon n=square s := by rw [← hA,union_one,←hB,union_one]
  have disk : regularPolygon n⊆Metric.closedBall (0:P) 1 := by
    apply convexHull_min _ (convex_closedBall _ _)
    rintro _ ⟨j,rfl⟩; exact (vertex_dist n j).le
  let O := g 0 0
  have inside (p : P) (hp : p∈square s) : (p 0-O 0)^2+(p 1-O 1)^2≤1 := by
    rw [← im] at hp; obtain ⟨z,hz,rfl⟩ := hp
    rw [← dist_sq]; change dist (g 0 z) (g 0 0)^2≤1
    rw [(g 0).dist_eq]
    have := disk hz
    change dist z 0≤1 at this
    nlinarith [sq_nonneg (1-dist z 0),mul_nonneg (sub_nonneg.mpr this) (show 0≤1+dist z 0 by positivity)]
  let V (i : Fin n) := g 0 (vertex n i.val)
  have sqmem (i : Fin n) : V i∈square s := im ▸ ⟨vertex n i.val,subset_convexHull ℝ _ ⟨i,rfl⟩,rfl⟩
  have xy (i : Fin n) : ((V i) 0=0 ∨ (V i) 0=s) ∧ ((V i) 1=0 ∨ (V i) 1=s) := by
    obtain ⟨x0,xs,y0,ys⟩ := sqmem i
    have hit : ((V i 0)-O 0)^2+((V i 1)-O 1)^2=1 := by
      rw [← dist_sq]; change dist (g 0 _) (g 0 0)^2=1
      rw [(g 0).dist_eq,vertex_dist]; norm_num
    constructor
    · exact endpoint_contact x0 xs (inside !₂[0,V i 1] ⟨le_rfl,hs.le,y0,ys⟩)
        (inside !₂[s,V i 1] ⟨hs.le,le_rfl,y0,ys⟩) hit
    · apply endpoint_contact y0 ys (a:=O 1) (b:=(V i 0-O 0)^2) (R:=1)
      · rw [add_comm]; exact inside !₂[V i 0,0] ⟨x0,xs,le_rfl,hs.le⟩
      · rw [add_comm]; exact inside !₂[V i 0,s] ⟨x0,xs,hs.le,le_rfl⟩
      · linarith
  let code (i : Fin n) := (decide (V i 0=0),decide (V i 1=0))
  have inj : Function.Injective code := by
    intro i j e
    apply distinct_vertices n; apply (g 0).injective
    change V i=V j
    have same {a b : ℝ} (ha : a=0 ∨ a=s) (hb : b=0 ∨ b=s)
        (he : decide (a=0)=decide (b=0)) : a=b := by
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> simp_all
    ext t
    fin_cases t
    · exact same (xy i).1 (xy j).1 (congrArg Prod.fst e)
    · exact same (xy i).2 (xy j).2 (congrArg Prod.snd e)
  simpa using Fintype.card_le_of_injective code inj

theorem one_piece_size {n : ℕ} {s : ℝ} (hs : 0<s)
    (h : DissectsInto (regularPolygon n) (square s) 1) : n=4 := by
  apply Nat.le_antisymm (one_piece_bound hs h)
  obtain ⟨C,g,_,hA,_,hB,_⟩ := h
  have union_one (f : Fin 1 → Set P) : (⋃ j,f j)=f 0 := by
    ext x; simp only [mem_iUnion]; constructor
    · rintro ⟨j,hj⟩; simpa only [Subsingleton.elim j 0] using hj
    · exact fun hx => ⟨0,hx⟩
  have im : g 0 '' regularPolygon n=square s := by rw [← hA,union_one,←hB,union_one]
  let V (i : Fin n) := g 0 (vertex n i.val)
  have hull : convexHull ℝ (range V)=square s := by
    let f := (g 0).toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap
    have eq := f.image_convexHull (range fun i : Fin n => vertex n i.val)
    rw [← range_comp] at eq
    exact eq.symm.trans im
  let code (b : Bool) : ℝ := if b then s else 0
  let corner (j : Bool×Bool) : P := !₂[code j.1,code j.2]
  let O : P := !₂[s/2,s/2]
  let r := dist (corner (false,false)) O
  have corner_d (j : Bool×Bool) : dist (corner j) O^2=s^2/2 := by
    rw [dist_sq]; rcases j with ⟨a,b⟩
    cases a <;> cases b <;> dsimp [corner,code,O] <;> ring
  have hr : r≠0 := by
    intro eq; have sq := corner_d (false,false)
    change r^2=s^2/2 at sq; rw [eq] at sq; nlinarith [sq_pos_of_pos hs]
  have sub : square s ⊆ Metric.closedBall O r := by
    intro x hx; obtain ⟨x0,xs,y0,ys⟩ := hx
    have rr := corner_d (false,false)
    change r^2=s^2/2 at rr
    have xx := dist_sq x O
    change dist x O^2=(x 0-s/2)^2+(x 1-s/2)^2 at xx
    change dist x O≤r
    have pos : 0≤r := dist_nonneg
    nlinarith [mul_nonneg x0 (sub_nonneg.mpr xs),mul_nonneg y0 (sub_nonneg.mpr ys)]
  have corners (j : Bool×Bool) : corner j ∈ range V := by
    apply extremePoints_convexHull_subset (𝕜:=ℝ)
    rw [hull]
    apply inter_extremePoints_subset_extremePoints_of_subset sub
    constructor
    · rcases j with ⟨a,b⟩; cases a <;> cases b <;> change _ ∧ _ ∧ _ ∧ _ <;>
        simp [corner,code,hs.le]
    · apply StrictConvexSpace.sphere_subset_extremePoints_closedBall O hr
      change dist (corner j) O=r
      have hh := corner_d j
      have rr := corner_d (false,false)
      change r^2=s^2/2 at rr
      have pos : 0≤r := dist_nonneg
      nlinarith [dist_nonneg (x:=corner j) (y:=O)]
  choose idx hit using corners
  have digit : Function.Injective code := by
    intro a b hab; cases a <;> cases b <;> simp_all [code,hs.ne']
  have inj : Function.Injective idx := by
    intro a b eq
    have e : corner a=corner b := (hit a).symm.trans ((congrArg V eq).trans (hit b))
    exact Prod.ext (digit (congrArg (fun p:P => p 0) e)) (digit (congrArg (fun p:P => p 1) e))
  simpa using Fintype.card_le_of_injective idx inj

/- Two pieces do not suffice for any n ≥ 5. We first
sandwich the side length using a five-point obstruction and area. In
particular, the polygon contains a disk of radius 0.805 by dual separation
and the neighboring vertex inequalities at a maximizing vertex.

Each transformed circumdisk must then contain two adjacent square corners.
Discard corner preimages whose transformed centre is inside the square.
The remaining sets still cover the vertices, because a unique motion cannot
fit an obtuse vertex into a quadrant, and two forced corner occupations
would make the interiors of the pieces overlap. Counting the remaining
vertices on short circular arcs forces equality in the even case.
A supporting line argument then forces a shared vertex, contradicting equality. -/
open Real

/-- Covering the square by two images of subsets of the unit disk forces
5 s² ≤ 16. Five square points otherwise form an odd cycle of distances > 2. -/
theorem two_cover_side {n : ℕ} {s : ℝ} (hs : 0 < s)
    (g : Fin 2 → P ≃ᵢ P) (C : Fin 2 → Set P)
    (hA : (⋃ i,C i) = regularPolygon n) (hB : (⋃ i,g i '' C i) = square s) :
    5*s^2 ≤ 16 := by
  have disk : regularPolygon n ⊆ Metric.closedBall (0:P) 1 := by
    apply convexHull_min _ (convex_closedBall _ _)
    rintro _ ⟨j,rfl⟩; exact (vertex_dist n j).le
  have cov (p : P) (hp : p ∈ square s) : ∃ i : Fin 2, dist p (g i 0) ≤ 1 := by
    rw [← hB] at hp
    obtain ⟨i,z,hz,rfl⟩ := mem_iUnion.mp hp
    refine ⟨i, ?_⟩
    rw [(g i).dist_eq]
    exact disk (by rw [← hA]; exact mem_iUnion.mpr ⟨i,hz⟩)
  have diff {p q : P} {i j : Fin 2} (hp : dist p (g i 0) ≤ 1)
      (hq : dist q (g j 0) ≤ 1) (far : dist p q ^ 2 > 4) : i ≠ j := by
    rintro rfl
    have hu := dist_triangle_right p q (g i 0)
    have h' : dist p q ≤ 2 := by linarith
    nlinarith [dist_nonneg (x := p) (y := q)]
  by_contra! big
  obtain ⟨a,ha⟩ := cov !₂[0,0] ⟨le_rfl,hs.le,le_rfl,hs.le⟩
  obtain ⟨b,hb⟩ := cov !₂[s,s] ⟨hs.le,le_rfl,hs.le,le_rfl⟩
  obtain ⟨c,hc⟩ := cov !₂[0,s/2] ⟨le_rfl,hs.le,show 0 ≤ s/2 by linarith,show s/2 ≤ s by linarith⟩
  obtain ⟨d,hd⟩ := cov !₂[s,0] ⟨hs.le,le_rfl,le_rfl,hs.le⟩
  obtain ⟨e,he⟩ := cov !₂[s/2,s] ⟨show 0 ≤ s/2 by linarith,show s/2 ≤ s by linarith,hs.le,le_rfl⟩
  have ab := diff ha hb (by rw [dist_sq]; change (0-s)^2+(0-s)^2>4; nlinarith)
  have bc := diff hb hc (by rw [dist_sq]; change (s-0)^2+(s-s/2)^2>4; nlinarith)
  have cd := diff hc hd (by rw [dist_sq]; change (0-s)^2+(s/2-0)^2>4; nlinarith)
  have de := diff hd he (by rw [dist_sq]; change (s-s/2)^2+(0-s)^2>4; nlinarith)
  have ea := diff he ha (by rw [dist_sq]; change (s/2-0)^2+(s-0)^2>4; nlinarith)
  omega

/-- Two points in the upper semicircle with x coordinates in a strip of
width s, and symmetric coordinate bounds [-r/2,r/2]. -/
theorem arcWidth {x y z t r s : ℝ} (h : x^2+y^2=1) (k : z^2+t^2=1)
    (hy : 0 ≤ y) (ht : 0 ≤ t) (ord : z ≤ x)
    (left : -r ≤ 2*z) (right : 2*x ≤ r) (width : x-z ≤ s) (hr : 0 ≤ r) :
    (x-z)^2+(y-t)^2 ≤ r*s := by
  apply le_trans _ (mul_le_mul_of_nonneg_left width hr)
  rcases le_total y t with le|le
  · nlinarith only [h,k,mul_nonneg hy (sub_nonneg.mpr le),
      mul_nonneg (sub_nonneg.mpr ord) (sub_nonneg.mpr right)]
  · nlinarith only [h,k,mul_nonneg ht (sub_nonneg.mpr le),
      mul_nonneg (sub_nonneg.mpr ord) (sub_nonneg.mpr left)]

/-- If the disk covers both ends of a horizontal side, its circle below
the centre can meet the square only at those ends. -/
theorem lowerContact {s a b x y : ℝ} (x0 : 0 ≤ x) (xs : x ≤ s) (y0 : 0 ≤ y)
    (left : (0-a)^2+b^2 ≤ 1) (right : (s-a)^2+b^2 ≤ 1)
    (hit : (x-a)^2+(y-b)^2=1) (lower : y < b) : (x=0 ∨ x=s) ∧ y=0 := by
  have bound : (x-a)^2+b^2 ≤ 1 := by
    rcases le_total x (2*a) with le|le
    · nlinarith only [left,mul_nonneg x0 (sub_nonneg.mpr le)]
    · nlinarith only [right,mul_nonneg (sub_nonneg.mpr xs)
        (show 0 ≤ s+x-2*a by linarith)]
  have yz : y=0 := by
    by_contra h
    have pos := mul_pos (lt_of_le_of_ne y0 (Ne.symm h)) (show 0 < 2*b-y by linarith)
    nlinarith only [bound,hit,pos]
  refine ⟨endpoint_contact x0 xs left right ?_,yz⟩
  rw [yz] at hit
  linarith

noncomputable section
variable {n : ℕ} [NeZero n]

/-- Every m+1 marked vertices on a cyclic n-set contain a pair with both
circular spacings at least m, provided 2m ≤ n. -/
theorem cyclicGap (A : Finset (ZMod n)) (k : ℕ) (hk : 2*k ≤ n)
    (many : k < A.card) :
    ∃ i ∈ A, ∃ d : ℕ, k ≤ d ∧ d+k ≤ n ∧ i+(d:ZMod n) ∈ A := by
  by_contra! h
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
  let T (b : ℕ) := Finset.univ.filter (fun y : ZMod n =>
    ∃ i ∈ A, ∃ d : ℕ, k ≤ d ∧ d ≤ k+b ∧ i+(d:ZMod n)=y)
  have miss (b : ℕ) (hb : b+2*k ≤ n) : Disjoint A (T b) := by
    apply Finset.disjoint_left.mpr
    intro x hx ht
    obtain ⟨i,hi,d,lo,up,rfl⟩ := (Finset.mem_filter.mp ht).2
    exact h i hi d lo (by omega) hx
  have grow (b : ℕ) (hb : b+2*k ≤ n) : A.card+b ≤ (T b).card := by
    induction b with
    | zero =>
      have sub : A.image (fun i => i+(k:ZMod n)) ⊆ T 0 := by
        intro x hx
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,hi,k,le_rfl,le_rfl,rfl⟩
      have count := Finset.card_le_card sub
      rw [Finset.card_image_of_injective _ (fun x y e => add_right_cancel e)] at count
      exact count
    | succ b ih =>
      have old := ih (by omega)
      have sub : T b ⊆ T (b+1) := by
        intro x hx
        obtain ⟨i,hi,d,lo,up,rfl⟩ := (Finset.mem_filter.mp hx).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,hi,d,lo,by omega,rfl⟩
      have strict : T b ⊂ T (b+1) := by
        refine ⟨sub,?_⟩
        intro rev
        have shift (x : ZMod n) (hx : x ∈ T b) : x+1 ∈ T b := by
          apply rev
          obtain ⟨i,hi,d,lo,up,rfl⟩ := (Finset.mem_filter.mp hx).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,hi,d+1,by omega,by omega,by simp [add_assoc]⟩
        have start : a+(k:ZMod n) ∈ T b :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,ha,k,le_rfl,by omega,rfl⟩
        have full (m : ℕ) : a+(k:ZMod n)+m ∈ T b := by
          induction m with
          | zero => simpa
          | succ m ih => simpa [add_assoc] using shift _ ih
        have bad := full (-(k:ZMod n)).val
        simp at bad
        exact Finset.disjoint_left.mp (miss b (by omega)) ha bad
      have step := Finset.card_lt_card strict
      omega
  have upper := Finset.card_le_univ (A ∪ T (n-2*k))
  rw [Finset.card_union_of_disjoint (miss _ (by omega)),ZMod.card] at upper
  have lower := grow (n-2*k) (by omega)
  omega

theorem cyclicChord (i : ZMod n) (d : ℕ) (hd : d ≤ n) :
    dist (vertex n (i+(d:ZMod n)).val) (vertex n i.val)^2 = 2-2*Real.cos (2*π*d/n) := by
  have pn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have eq : ((i+d:ZMod n).val : ℝ) = (i.val:ℝ)+d ∨
      ((i+d:ZMod n).val : ℝ) = (i.val:ℝ)+d-n := by
    have hh : (i+d:ZMod n).val = (i.val+d)%n := by
      rw [ZMod.val_add,ZMod.val_natCast,Nat.add_mod_mod]
    rcases lt_or_ge (i.val+d) n with lt|le
    · left; rw [hh,Nat.mod_eq_of_lt lt]; push_cast; rfl
    · right
      rw [hh,Nat.mod_eq_sub_mod le,Nat.mod_eq_of_lt (by have := ZMod.val_lt i; omega)]
      rw [Nat.cast_sub le,Nat.cast_add]
  have cosEq : Real.cos (2*π*(i+d:ZMod n).val/n - 2*π*i.val/n)=Real.cos (2*π*d/n) := by
    rcases eq with e|e
    · rw [e]; congr 1; ring
    · rw [e,show 2*π*((i.val:ℝ)+d-n)/n-2*π*i.val/n=2*π*d/n-2*π by field_simp; ring,
        Real.cos_sub_two_pi]
  rw [dist_sq,←cosEq,Real.cos_sub]
  dsimp [vertex]
  linarith only [Real.cos_sq_add_sin_sq (2*π*(i+d:ZMod n).val/n),Real.cos_sq_add_sin_sq (2*π*i.val/n)]

omit [NeZero n] in
theorem regRadius (g : P ≃ᵢ P) (i : ZMod n) :
    (g (vertex n i.val) 0-g 0 0)^2+(g (vertex n i.val) 1-g 0 1)^2=1 := by
  rw [←dist_sq,g.dist_eq]; rw [vertex_dist]; norm_num

omit [NeZero n] in
/-- At a vertex not reached by the second motion, every direction into
the polygon must initially enter the square under the first motion. -/
theorem cornerDirection {s : ℝ} (g h : P ≃ᵢ P)
    (cover : ∀ z ∈ regularPolygon n, g z ∈ square s ∨ h z ∈ square s)
    (v : P) (hv : v ∈ regularPolygon n) (miss : h v ∉ square s)
    (z : P) (hz : z ∈ regularPolygon n) (a : Fin 2) :
    (g v a = 0 → 0 ≤ g z a) ∧ (g v a = s → g z a ≤ s) := by
  let p (t : ℝ) := (1-t) • v + t • z
  have cont : Continuous (fun t => h (p t)) := h.continuous.comp (by unfold p; fun_prop)
  have m : h (p 0) ∈ (square s)ᶜ := by simpa [p] using miss
  have ev : ∀ᶠ t in 𝓝[>] (0:ℝ), h (p t) ∈ (square s)ᶜ :=
    (cont.continuousWithinAt).eventually ((target_closed s).isOpen_compl.mem_nhds m)
  have lo : ∀ᶠ t in 𝓝[>] (0:ℝ), 0<t := self_mem_nhdsWithin
  have up : ∀ᶠ t in 𝓝[>] (0:ℝ), t<1 := (eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,mt,lt,ut⟩ := (ev.and (lo.and up)).exists
  have mem : p t ∈ regularPolygon n :=
    convex_convexHull ℝ _ hv hz (sub_nonneg.mpr ut.le) lt.le (by ring)
  have sq := (cover _ mem).resolve_right mt
  have coord : 0 ≤ g (p t) a ∧ g (p t) a ≤ s := by
    obtain ⟨l,r,u,w⟩ := sq
    fin_cases a
    · exact ⟨l,r⟩
    · exact ⟨u,w⟩
  have eq : g (p t) = (1-t) • g v + t • g z := by
    let f := g.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap
    have ee := f.apply_lineMap v z t
    rw [AffineMap.lineMap_apply_module,AffineMap.lineMap_apply_module] at ee
    exact ee
  rw [eq] at coord
  change 0 ≤ (1-t) * g v a + t * g z a ∧ (1-t) * g v a + t * g z a ≤ s at coord
  constructor
  · intro e; rw [e] at coord; by_contra! bad
    nlinarith only [coord.1,mul_neg_of_pos_of_neg lt bad]
  · intro e; rw [e] at coord; by_contra! bad
    nlinarith only [coord.2,mul_pos lt (sub_pos.mpr bad)]

theorem regMem (i : ZMod n) : vertex n i.val ∈ regularPolygon n :=
  subset_convexHull ℝ _ ⟨⟨i.val,ZMod.val_lt i⟩,rfl⟩
end

noncomputable section
variable {n : ℕ} [NeZero n]

open MeasureTheory
open scoped ENNReal
theorem vertexRotation (i : ZMod n) :
    let x := vertex n i.val
    let y := vertex n (i+1).val
    let t := 2*π/n
    y 0 = Real.cos t*x 0-Real.sin t*x 1 ∧ y 1 = Real.sin t*x 0+Real.cos t*x 1 := by
  let a := 2*π*i.val/n
  let b := 2*π*(i+1).val/n
  let t := 2*π/n
  have pn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have inc : b = a+t ∨ b=a+t-2*π := by
    have hh : (i+1).val = (i.val+1)%n := by
      simpa only [Nat.cast_one] using (show (i+(↑(1:ℕ):ZMod n)).val = (i.val+1)%n by
        rw [ZMod.val_add,ZMod.val_natCast,Nat.add_mod_mod])
    rcases lt_or_ge (i.val+1) n with lt|le
    · left; unfold b a t; rw [hh,Nat.mod_eq_of_lt lt,Nat.cast_add,Nat.cast_one]; ring
    · right; unfold b a t
      rw [hh,Nat.mod_eq_sub_mod le,Nat.mod_eq_of_lt (by have := ZMod.val_lt i; omega)]
      rw [Nat.cast_sub le,Nat.cast_add,Nat.cast_one]
      field_simp
  change Real.cos b = Real.cos t*Real.cos a-Real.sin t*Real.sin a ∧
    Real.sin b = Real.sin t*Real.cos a+Real.cos t*Real.sin a
  rcases inc with e|e
  · rw [e,Real.cos_add,Real.sin_add]; constructor <;> ring
  · rw [e,Real.cos_sub_two_pi,Real.sin_sub_two_pi,Real.cos_add,Real.sin_add]; constructor <;> ring

theorem dualLocal (c s A B : ℝ) (trig : c^2+s^2=1) (lo : 0.30 ≤ c) (hi : c<1)
    (l : c*A+s*B ≤ A) (r : c*A-s*B ≤ A) : 0 ≤ A ∧ 13*B^2 ≤ 7*A^2 := by
  constructor
  · by_contra! h
    nlinarith only [l,r,mul_neg_of_pos_of_neg (sub_pos.mpr hi) h]
  · have zz := mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr r)
    have hsq : (1-c)*((1+c)*B^2-(1-c)*A^2) ≤ 0 := by
      linarith only [zz,congrArg (fun z : ℝ => z*B^2) trig]
    have w : (1+c)*B^2-(1-c)*A^2 ≤ 0 :=
      nonpos_of_mul_nonpos_right hsq (sub_pos.mpr hi)
    linarith only [w,mul_nonneg (sub_nonneg.mpr lo) (sq_nonneg A),
      mul_nonneg (sub_nonneg.mpr lo) (sq_nonneg B)]

theorem inDiskSupport (hn : 5 ≤ n) (f : StrongDual ℝ P) (x : P)
    (hx : dist x 0 ≤ 0.805) : ∃ i : ZMod n, f x ≤ f (vertex n i.val) := by
  let a := f !₂[1,0]
  let b := f !₂[0,1]
  have eval (p : P) : f p = a*p 0+b*p 1 := by
    have decomp : p = p 0 • (!₂[1,0]:P) + p 1 • (!₂[0,1]:P) := by
      ext k; fin_cases k <;> simp
    calc f p = f (p 0 • (!₂[1,0]:P) + p 1 • (!₂[0,1]:P)) := congrArg f decomp
         _ = _ := by rw [map_add,map_smul,map_smul]; change p 0*a+p 1*b=_; ring
  let t := 2*π/n
  let c := Real.cos t
  let s := Real.sin t
  have trig : c^2+s^2=1 := Real.cos_sq_add_sin_sq _
  have bound : t ≤ 2*π/5 := by
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by exact_mod_cast hn)
  have lo : 0.30 ≤ c := by
    have bnd : 0.30 ≤ Real.cos (2*π/5) := by
      rw [show 2*π/5=2*(π/5) by ring,Real.cos_two_mul,Real.cos_pi_div_five]
      nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5),Real.sqrt_nonneg (5:ℝ),
        show 2.23 ≤ Real.sqrt 5 by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5),Real.sqrt_nonneg (5:ℝ)]]
    exact bnd.trans (Real.cos_le_cos_of_nonneg_of_le_pi (by unfold t; positivity)
      (by linarith [Real.pi_pos]) bound)
  have hi : c<1 := by
    have tp : 0 < t := by unfold t; positivity
    have hh := Real.cos_le_one_sub_mul_cos_sq (show |t| ≤ π by rw [abs_of_pos tp]; linarith [Real.pi_pos])
    have prod : 0 < 2/π^2*t^2 := by positivity
    unfold c; linarith
  obtain ⟨i,_,best⟩ := Finset.exists_max_image (Finset.univ : Finset (ZMod n)) (fun i => f (vertex n i.val))
    Finset.univ_nonempty
  refine ⟨i,?_⟩
  let v := vertex n i.val
  let A := a*v 0+b*v 1
  let B := b*v 0-a*v 1
  have l : c*A+s*B ≤ A := by
    have w := best (i+1) (Finset.mem_univ _)
    change f (vertex n (i+1).val) ≤ f (vertex n i.val) at w
    rw [eval,eval,(vertexRotation i).1,(vertexRotation i).2] at w
    dsimp [c,s,t,A,B,v]
    linarith only [w]
  have r : c*A-s*B ≤ A := by
    have w := best (i-1) (Finset.mem_univ _)
    change f (vertex n (i-1).val) ≤ f (vertex n i.val) at w
    rw [eval,eval] at w
    let u := vertex n (i-1).val
    have h := vertexRotation (i-1)
    rw [sub_add_cancel] at h
    change v 0=c*u 0-s*u 1 ∧ v 1=s*u 0+c*u 1 at h
    have x0 : u 0=c*v 0+s*v 1 := by
      rw [h.1,h.2]; linear_combination -(u 0)*trig
    have x1 : u 1=c*v 1-s*v 0 := by
      rw [h.1,h.2]; linear_combination -(u 1)*trig
    change a*u 0+b*u 1 ≤ A at w
    rw [x0,x1] at w
    dsimp [A,B] at w ⊢
    linarith only [w]
  obtain ⟨nonneg,co⟩ := dualLocal c s A B trig lo hi l r
  have unit : (v 0)^2+(v 1)^2=1 := by
    have u := dist_sq v 0
    have d : dist v 0=1 := vertex_dist _ _
    simp [d] at u; linarith
  have mag : a^2+b^2=A^2+B^2 := by
    dsimp [A,B]; linear_combination -(a^2+b^2)*unit
  have d2 : x 0 ^2 + x 1 ^2 ≤ 0.805^2 := by
    have u := pow_le_pow_left₀ dist_nonneg hx 2
    rw [dist_sq] at u; simpa using u
  have cross := mul_le_mul_of_nonneg_left d2 (add_nonneg (sq_nonneg a) (sq_nonneg b))
  have pos : (a*x 0+b*x 1)^2 ≤ A^2 := by
    nlinarith only [cross,mag,co,sq_nonneg (a*x 1-b*x 0),sq_nonneg A]
  rw [eval,eval]
  change a*x 0+b*x 1 ≤ A
  nlinarith only [pos,nonneg]

theorem innerDisk (hn : 5 ≤ n) :
    Metric.closedBall (0:P) 0.805 ⊆ regularPolygon n := by
  intro x hx
  by_contra h
  obtain ⟨f,t,below,above⟩ := geometric_hahn_banach_closed_point
    (show Convex ℝ (regularPolygon n) from convex_convexHull _ _) (poly_closed n) h
  obtain ⟨i,hi⟩ := inDiskSupport (n:=n) hn f x hx
  exact not_lt_of_ge hi ((below _ (regMem i)).trans above)

theorem volumeSquare (s : ℝ) : volume (square s) = (ENNReal.ofReal s)^2 := by
  let I := Icc (0 : Fin 2 → ℝ) (fun _ => s)
  have pre : square s = WithLp.ofLp ⁻¹' I := by
    ext x; change (_ ∧ _ ∧ _ ∧ _) ↔ (∀ i, 0 ≤ x i) ∧ (∀ i, x i ≤ s)
    constructor
    · rintro ⟨l,r,u,v⟩; constructor <;> intro i <;> fin_cases i
      · exact l
      · exact u
      · exact r
      · exact v
    · rintro ⟨l,r⟩; exact ⟨l 0,r 0,l 1,r 1⟩
  rw [pre,(PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage measurableSet_Icc.nullMeasurableSet]
  simp [Real.volume_Icc_pi,sq]

theorem volumePiece (S : Set P) (poly : IsPolygonalPiece S) :
    volume S ≤ volume (interior S) := by
  obtain ⟨T,eq⟩ := poly.1
  let tri (u : Fin 3 → P) := convexHull ℝ (Set.range u)
  have ev : ∀ᵐ x ∂(volume : Measure P), ∀ u : T, x ∉ frontier (tri u.val) := by
    apply ae_all_iff.mpr
    intro u
    exact ae_iff.mpr (by simpa only [not_not,ofPred_mem_eq] using
      (convex_convexHull ℝ (Set.range u.val)).addHaar_frontier (volume : Measure P))
  apply measure_mono_ae
  filter_upwards [ev] with x hx h
  rw [eq] at h
  obtain ⟨u,hu,mem⟩ := mem_iUnion₂.mp h
  have hh : x ∈ interior (tri u) := by
    by_contra bad
    exact hx ⟨u,hu⟩ ⟨subset_closure mem,bad⟩
  apply interior_mono _ hh
  intro y hy; rw [eq]; exact mem_iUnion₂.mpr ⟨u,hu,hy⟩

theorem volumeRigid (g : P ≃ᵢ P) (S : Set P) : volume (g '' S) = volume S := by
  rw [←EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
  exact g.isometry.euclideanHausdorffMeasure_image S

/-- Piece boundaries have area zero, so disjoint interiors suffice for
exact additivity with any finite number of polygonal pieces. -/
theorem sumPieces {k : ℕ} (C : Fin k → Set P)
    (thin : ∀ i, volume (C i) ≤ volume (interior (C i)))
    (separate : Pairwise fun i j => Disjoint (interior (C i)) (interior (C j))) :
    volume (⋃ i,C i) = ∑ i, volume (C i) := by
  apply le_antisymm (measure_iUnion_fintype_le _ C)
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => thin i)).trans
  have eq := measure_iUnion (μ:=volume) (f:=fun i => interior (C i))
    separate (fun _ => isOpen_interior.measurableSet)
  rw [tsum_fintype] at eq
  rw [←eq]; exact measure_mono (iUnion_mono (fun _ => interior_subset))

theorem dissectionVolume {A B : Set P} {k : ℕ} (h : DissectsInto A B k) :
    volume A = volume B := by
  obtain ⟨C,g,poly,hA,pre,hB,post⟩ := h
  have moved (i : Fin k) : volume (g i '' C i) ≤ volume (interior (g i '' C i)) := by
    rw [volumeRigid]
    apply (volumePiece (C i) (poly i)).trans
    rw [←volumeRigid (g i) (interior (C i))]
    exact measure_mono ((g i).toHomeomorph.image_interior (C i)).le
  rw [←hA,←hB,sumPieces C (fun i => volumePiece _ (poly i)) pre,
    sumPieces (fun i => g i '' C i) moved post]
  exact Finset.sum_congr rfl fun i _ => (volumeRigid (g i) (C i)).symm

theorem determinedArea {A : Set P} {s : ℝ} {k : ℕ} (hs : 0 < s)
    (h : DissectsInto A (square s) k) : s^2 = (volume A).toReal := by
  rw [dissectionVolume h,volumeSquare,ENNReal.toReal_pow,ENNReal.toReal_ofReal hs.le]

theorem areaLower (hn : 5 ≤ n) {s : ℝ} (hs : 0 < s)
    (h : volume (regularPolygon n) = volume (square s)) : 2 < s^2 := by
  have bound : volume (Metric.closedBall (0:P) 0.805) ≤ volume (square s) := by
    rw [←h]
    exact measure_mono (innerDisk hn)
  rw [EuclideanSpace.volume_closedBall_fin_two,volumeSquare,←ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 0.805),
    ←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_pow hs.le] at bound
  have real := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp bound
  linarith [Real.pi_gt_d2]
end

noncomputable section
variable {n : ℕ} [NeZero n]

open MeasureTheory
open scoped ENNReal
theorem volumeRect (a b c d : ℝ) :
    volume {p : P | a ≤ p 0 ∧ p 0 ≤ b ∧ c ≤ p 1 ∧ p 1 ≤ d} =
      ENNReal.ofReal (b-a)*ENNReal.ofReal (d-c) := by
  let I := Icc (![a,c] : Fin 2 → ℝ) ![b,d]
  have pre : {p : P | a ≤ p 0 ∧ p 0 ≤ b ∧ c ≤ p 1 ∧ p 1 ≤ d} = WithLp.ofLp ⁻¹' I := by
    ext x; change (_ ∧ _ ∧ _ ∧ _) ↔ (∀ i, ![a,c] i ≤ x i) ∧ (∀ i, x i ≤ ![b,d] i)
    constructor
    · rintro ⟨l,r,u,v⟩; constructor <;> intro i <;> fin_cases i
      · exact l
      · exact u
      · exact r
      · exact v
    · rintro ⟨l,r⟩; exact ⟨l 0,r 0,l 1,r 1⟩
  rw [pre,(PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage measurableSet_Icc.nullMeasurableSet]
  simp [Real.volume_Icc_pi]

theorem hexBoundary : regularPolygon 6 ⊆ {p : P | |p 1| ≤ 0.87 ∧ |p 0|+0.57*|p 1| ≤ 1} := by
  have shape : Convex ℝ {p : P | |p 1| ≤ 0.87 ∧ |p 0|+0.57*|p 1| ≤ 1} := by
    intro x hx y hy a b ha hb eq
    obtain ⟨x1,x2⟩ := hx
    obtain ⟨y1,y2⟩ := hy
    have le (i : Fin 2) : |(a • x + b • y) i| ≤ a*|x i|+b*|y i| := by
      change |a*x i+b*y i| ≤ _
      simpa only [abs_mul,abs_of_nonneg ha,abs_of_nonneg hb] using abs_add_le (a*x i) (b*y i)
    constructor
    · linarith only [le 1,eq,mul_le_mul_of_nonneg_left x1 ha,mul_le_mul_of_nonneg_left y1 hb]
    · linarith only [le 0,le 1,eq,mul_le_mul_of_nonneg_left x2 ha,mul_le_mul_of_nonneg_left y2 hb]
  apply convexHull_min _ shape
  rintro _ ⟨i,rfl⟩
  change |Real.sin (2*π*i.val/↑(6:ℕ))| ≤ 0.87 ∧
    |Real.cos (2*π*i.val/↑(6:ℕ))|+0.57*|Real.sin (2*π*i.val/↑(6:ℕ))| ≤ 1
  have rt : Real.sqrt 3 ≤ 1.74 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have bound : |Real.sin (π/3)| ≤ 0.87 ∧ |Real.cos (π/3)|+0.57*|Real.sin (π/3)| ≤ 1 := by
    rw [Real.sin_pi_div_three,Real.cos_pi_div_three,abs_of_nonneg (by positivity : 0 ≤ Real.sqrt 3 / 2),
      abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    constructor <;> linarith
  have eq : 2*π*i.val/↑(6:ℕ) = π*i.val/3 := by push_cast; ring
  rw [eq]
  fin_cases i
  · norm_num
  · simpa using bound
  · rw [show π*↑((⟨2,by decide⟩:Fin 6).val)/3 = π-π/3 by norm_num; ring,
      Real.sin_pi_sub,Real.cos_pi_sub,abs_neg]
    exact bound
  · rw [show π*↑((⟨3,by decide⟩:Fin 6).val)/3 = π by norm_num]
    norm_num
  · rw [show π*↑((⟨4,by decide⟩:Fin 6).val)/3 = π/3+π by norm_num; ring,
      Real.sin_add_pi,Real.cos_add_pi,abs_neg,abs_neg]
    exact bound
  · rw [show π*↑((⟨5,by decide⟩:Fin 6).val)/3 = -(π/3)+2*π by norm_num; ring,
      Real.sin_add_two_pi,Real.cos_add_two_pi,Real.sin_neg,Real.cos_neg,abs_neg]
    exact bound

theorem hexArea : volume (regularPolygon 6) < ENNReal.ofReal 3 := by
  let R (r a b : ℝ) := {p : P | -r ≤ p 0 ∧ p 0 ≤ r ∧ a ≤ p 1 ∧ p 1 ≤ b}
  let S := R 1 (-0.29) 0.29
  let U := R 0.835 0.29 0.58
  let V := R 0.835 (-0.58) (-0.29)
  let W := R 0.67 0.58 0.87
  let T := R 0.67 (-0.87) (-0.58)
  have sub : regularPolygon 6 ⊆ S ∪ U ∪ V ∪ W ∪ T := by
    intro p hp
    obtain ⟨y,b⟩ := hexBoundary hp
    have hx := le_abs_self (p 0)
    have hx' := neg_le_abs (p 0)
    have hy := le_abs_self (p 1)
    have hy' := neg_le_abs (p 1)
    simp only [mem_union]
    by_cases w : 0.58 ≤ p 1
    · left; right; unfold W R; exact ⟨by linarith,by linarith,w,by linarith⟩
    by_cases t : p 1 ≤ -0.58
    · right; unfold T R; exact ⟨by linarith,by linarith,by linarith,t⟩
    left; left
    by_cases u : 0.29 ≤ p 1
    · left; right; unfold U R; exact ⟨by linarith,by linarith,u,by linarith⟩
    by_cases v : p 1 ≤ -0.29
    · right; unfold V R; exact ⟨by linarith,by linarith,by linarith,v⟩
    left; left; unfold S R
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  have add : volume (S ∪ U ∪ V ∪ W ∪ T) ≤ volume S + volume U + volume V + volume W + volume T := by
    apply (measure_union_le _ _).trans; apply add_le_add_left
    apply (measure_union_le _ _).trans; apply add_le_add_left
    apply (measure_union_le _ _).trans; apply add_le_add_left
    exact measure_union_le _ _
  apply lt_of_le_of_lt ((measure_mono sub).trans add)
  unfold S U V W T R
  simp only [volumeRect]
  apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_mul]
  norm_num [ENNReal.toReal_ofReal]

theorem squareAreaHex {s : ℝ} (hs : 0 < s)
    (h : volume (regularPolygon 6) = volume (square s)) : s^2 < 3 := by
  have bound : volume (square s) ≤ volume (regularPolygon 6) := h.symm.le
  have eq' := bound.trans_lt hexArea
  rw [volumeSquare,←ENNReal.ofReal_pow hs.le] at eq'
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mp eq'
end

noncomputable section
variable {n : ℕ} [NeZero n]

omit [NeZero n] in
/-- A point in a moved regular polygon achieving a uniquely maximizing
vertex coordinate is that vertex. -/
theorem regExtreme (g : P ≃ᵢ P) (i : ZMod n) (p : P)
    (hp : p ∈ g '' regularPolygon n) (a : Fin 2) (u : ℝ)
    (maxi : ∀ j : ZMod n, j ≠ i → u * g (vertex n j.val) a < u * g (vertex n i.val) a)
    (lower : u * g (vertex n i.val) a ≤ u * p a) :
    g (vertex n i.val) = p := by
  let v := g (vertex n i.val)
  let T := {z : P | u * z a < u * v a ∨ z=v}
  have conv : Convex ℝ T := by
    intro x hx y hy r t hr ht rt
    by_cases zero : r=0
    · have eq : t=1 := by linarith
      simpa only [zero,eq,zero_smul,one_smul,zero_add] using hy
    by_cases z : t=0
    · have eq : r=1 := by linarith
      simpa only [z,eq,zero_smul,one_smul,add_zero] using hx
    have pos := lt_of_le_of_ne hr (Ne.symm zero)
    have pos' := lt_of_le_of_ne ht (Ne.symm z)
    change u*(r*x a+t*y a) < u*v a ∨ r • x+t • y = v
    rcases hx with hx|hx <;> rcases hy with hy|hy
    · left; linarith only [mul_lt_mul_of_pos_left hx pos,mul_lt_mul_of_pos_left hy pos',
        congrArg (fun w : ℝ => w*(u*v a)) rt]
    · left; rw [hy]; linarith only [mul_lt_mul_of_pos_left hx pos,
        congrArg (fun w : ℝ => w*(u*v a)) rt]
    · left; rw [hx]; linarith only [mul_lt_mul_of_pos_left hy pos',
        congrArg (fun w : ℝ => w*(u*v a)) rt]
    · right; rw [hx,hy,←add_smul,rt,one_smul]
  have sub : g '' regularPolygon n ⊆ T := by
    let f := g.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap
    change f '' convexHull ℝ (range fun j : Fin n => vertex n j.val) ⊆ T
    rw [f.image_convexHull]
    apply convexHull_min _ conv
    rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
    let k := (j.val:ZMod n)
    have eq : vertex n j.val = vertex n k.val := by
      unfold k; rw [ZMod.val_natCast,Nat.mod_eq_of_lt j.isLt]
    change f (vertex n j.val) ∈ T
    rw [eq]
    by_cases h : k=i
    · right; rw [h]; rfl
    · exact .inl (maxi k h)
  have out := sub hp
  exact ((show u*p a < u*v a ∨ p=v from out).resolve_left (not_lt_of_ge lower)).symm

theorem minChord (hn : 6 ≤ n) (i j : ZMod n) (ne : j ≠ i) :
    2-2*Real.cos (2*π/n) ≤ dist (vertex n i.val) (vertex n j.val)^2 := by
  let d := (i-j).val
  have hd : d < n := ZMod.val_lt _
  have nz : 1 ≤ d := by
    by_contra! h
    have eq : ((i-j):ZMod n) = 0 := by
      apply ZMod.val_injective n
      change d=(0:ZMod n).val; rw [ZMod.val_zero]; omega
    exact ne (sub_eq_zero.mp eq).symm
  have shift : j+(d:ZMod n)=i := by simp [d]
  have e := cyclicChord j d hd.le
  rw [shift] at e
  have pn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  let t := 2*π*d/n
  have l : 2*π/n ≤ t := by
    unfold t; apply div_le_div_of_nonneg_right _ pn.le
    exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast nz)
  have r : t ≤ 2*π-2*π/n := by
    have h : (d:ℝ)+1 ≤ n := by exact_mod_cast hd
    unfold t; field_simp
    linarith only [h]
  have bound : Real.cos t ≤ Real.cos (2*π/n) := by
    rcases le_or_gt t π with h|h
    · exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) h l
    · rw [←Real.cos_sub_two_pi t,←Real.cos_neg (t-2*π)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)
  rw [e]; unfold t at bound; linarith only [bound]

theorem almostOpp {n m : ℕ} [NeZero n] (hn : n=2*m) (i : ZMod n)
    (d : ℕ) (lo : m-1 ≤ d) (up : d+(m-1) ≤ n) :
    2+2*Real.cos (2*π/n) ≤ dist (vertex n (i+(d:ZMod n)).val) (vertex n i.val)^2 := by
  have pn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  rw [cyclicChord i d (by omega)]
  have l : (n:ℝ) ≤ 2*d+2 := by exact_mod_cast (show n ≤ 2*d+2 by omega)
  have r : 2*(d:ℝ) ≤ n+2 := by exact_mod_cast (show 2*d ≤ n+2 by omega)
  let t := 2*π*d/n
  have b : |t-π| ≤ 2*π/n := by
    rw [abs_le]
    constructor <;> unfold t <;> field_simp <;>
      linarith only [l,r]
  have u : 2*π/n ≤ π := by
    have q : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by have := NeZero.pos n; omega)
    apply (div_le_iff₀ pn).mpr; linarith only [mul_le_mul_of_nonneg_left q Real.pi_pos.le]
  have hh := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) u b
  rw [Real.cos_abs,Real.cos_sub_pi] at hh
  unfold t at hh; linarith only [hh]

theorem sideCap (hn : 6 ≤ n) (A : Finset (ZMod n)) (X Y : ZMod n → ℝ)
    (s a b : ℝ)
    (_inside : ∀ i ∈ A, 0 ≤ X i ∧ X i ≤ s)
    (radius : ∀ i, (X i-a)^2+(Y i-b)^2=1)
    (metric : ∀ i j, dist (vertex n i.val) (vertex n j.val)^2=(X i-X j)^2+(Y i-Y j)^2)
    (noExtreme : ∀ i ∈ A, (∀ j, j ≠ i → X j < X i) ∨ (∀ j, j ≠ i → X i < X j) → False)
    (r : ℝ) (hr : 0<r) (eq : r^2=2+2*Real.cos (2*π/n))
    (i : ZMod n) (hi : i ∈ A) : -r ≤ 2*(X i-a) ∧ 2*(X i-a) ≤ r := by
  have close (j : ZMod n) (ne : j ≠ i) : (X i-a+(X j-a))^2 ≤ r^2 := by
    have d := minChord hn i j ne
    rw [metric] at d
    linarith only [radius i,radius j,eq,d,sq_nonneg (Y i-b+(Y j-b))]
  constructor
  · by_contra! h
    apply noExtreme i hi; right
    intro j ne
    by_contra! bad
    nlinarith only [close j ne,h,bad,hr]
  · by_contra! h
    apply noExtreme i hi; left
    intro j ne
    by_contra! bad
    nlinarith only [close j ne,h,bad,hr]
end

noncomputable section
variable {n : ℕ} [NeZero n]

/-- At each vertex the two adjacent chords meet at an obtuse angle. -/
theorem regObtuse (hn : 5 ≤ n) (i : ZMod n) :
    ∃ j k : ZMod n, dist (vertex n j.val) (vertex n i.val)^2 + dist (vertex n k.val) (vertex n i.val)^2 <
      dist (vertex n j.val) (vertex n k.val)^2 := by
  refine ⟨i+1,i-1,?_⟩
  have a := cyclicChord i 1 (by omega)
  have b := cyclicChord (i-1) 1 (by omega)
  have c := cyclicChord (i-1) 2 (by omega)
  rw [Nat.cast_one] at a b
  rw [sub_add_cancel,dist_comm] at b
  rw [show i-1+(↑(2:ℕ):ZMod n)=i+1 by push_cast; ring] at c
  rw [a,b,c,show 2*π*↑(2:ℕ)/n=2*(2*π*↑(1:ℕ)/n) by norm_num; ring,Real.cos_two_mul]
  let t := 2*π*↑(1:ℕ)/n
  have l : 0 < t := by unfold t; positivity
  have bnd : (5:ℝ) ≤ n := by exact_mod_cast hn
  have r : t ≤ 1.3 := by
    unfold t; apply (div_le_iff₀ (by positivity : 0 < (n:ℝ))).mpr
    norm_num; linarith [Real.pi_lt_d2]
  have low : 0 < Real.cos t := by nlinarith only [Real.one_sub_sq_div_two_le_cos (x:= t),l,r]
  have high : Real.cos t < 1 := by
    have hh := Real.cos_le_one_sub_mul_cos_sq (show |t| ≤ π by rw [abs_of_pos l]; linarith [Real.pi_gt_three])
    have prod : 0 < 2/π^2*t^2 := by positivity
    linarith
  change 2-2*Real.cos t+(2-2*Real.cos t)<2-2*(2*Real.cos t^2-1)
  nlinarith only [mul_pos low (sub_pos.mpr high)]

theorem doubleCorner (hn : 5 ≤ n) {s : ℝ} (g h : P ≃ᵢ P)
    (cover : ∀ z ∈ regularPolygon n, g z ∈ square s ∨ h z ∈ square s)
    (i : ZMod n) (corner : ∀ a : Fin 2, g (vertex n i.val) a = 0 ∨ g (vertex n i.val) a = s) :
    h (vertex n i.val) ∈ square s := by
  by_contra miss
  obtain ⟨j,k,distances⟩ := regObtuse hn i
  have dir (r : ZMod n) (a : Fin 2) := cornerDirection g h cover _ (regMem i) miss _ (regMem r) a
  have pos (a : Fin 2) : 0 ≤ (g (vertex n j.val) a-g (vertex n i.val) a)*(g (vertex n k.val) a-g (vertex n i.val) a) := by
    rcases corner a with l|r
    · rw [l,sub_zero,sub_zero]
      exact mul_nonneg ((dir j a).1 l) ((dir k a).1 l)
    · rw [r]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ((dir j a).2 r)) (sub_nonpos.mpr ((dir k a).2 r))
  rw [←g.dist_eq (vertex n j.val) (vertex n i.val),←g.dist_eq (vertex n k.val) (vertex n i.val),
    ←g.dist_eq (vertex n j.val) (vertex n k.val),dist_sq,dist_sq,dist_sq] at distances
  linarith only [pos 0,pos 1,distances]

theorem cornerFar {s : ℝ} (hs : 0<s) (big : 2<s^2) (p x y : P)
    (cov : ∀ q ∈ square s, dist q x ≤ 1 ∨ dist q y ≤ 1)
    (corner : ∀ a : Fin 2, p a=0 ∨ p a=s) (near : dist p x=1) :
    1 < dist p y := by
  let q : P := !₂[s-p 0,s-p 1]
  have comp (a : Fin 2) : 0 ≤ s-p a ∧ s-p a ≤ s := by
    rcases corner a with l|l <;> rw [l] <;> constructor <;> linarith
  have inq : q ∈ square s := ⟨(comp 0).1,(comp 0).2,comp 1⟩
  have far : 4 < dist p q ^ 2 := by
    rw [dist_sq]
    change 4 < (p 0-(s-p 0))^2 + (p 1-(s-p 1))^2
    rcases corner 0 with l|l <;> rcases corner 1 with r|r <;> rw [l,r] <;> nlinarith
  by_contra! h
  have small : dist p q ≤ 2 := by
    rcases cov _ inq with left|right
    · linarith only [near,left,dist_triangle_right p q x]
    · linarith only [h,right,dist_triangle_right p q y]
  nlinarith only [small,far,dist_nonneg (x:=p) (y:=q)]

/-- A point on a radius just inside a corner stays strictly inside the
square when the image of the centre is in its interior. -/
theorem radialOpen {s t : ℝ} (g : P ≃ᵢ P) (v : P)
    (inside : g v ∈ square s) (inward : ∀ a : Fin 2, 0 < g 0 a ∧ g 0 a < s)
    (lt : 0<t) (ut : t<1) : g ((1-t) • v + t • (0:P)) ∈ interior (square s) := by
  let p := g ((1-t) • v + t • (0:P))
  have eq : p = (1-t) • g v + t • g 0 := by
    let f := g.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap
    have ee := f.apply_lineMap v 0 t
    rw [AffineMap.lineMap_apply_module,AffineMap.lineMap_apply_module] at ee
    exact ee
  have strict (a : Fin 2) : 0 < p a ∧ p a < s := by
    have w : 0 ≤ g v a ∧ g v a ≤ s := by
      obtain ⟨a0,a1,b0,b1⟩ := inside
      fin_cases a
      · exact ⟨a0,a1⟩
      · exact ⟨b0,b1⟩
    rw [eq]
    change 0 < (1-t)*g v a + t*g 0 a ∧ (1-t)*g v a + t*g 0 a < s
    exact ⟨add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ut.le) w.1) (mul_pos lt (inward a).1),
      by nlinarith only [mul_pos lt (sub_pos.mpr (inward a).2),
        mul_nonneg (sub_nonneg.mpr ut.le) (sub_nonneg.mpr w.2)]⟩
  have c (a : Fin 2) : Continuous (fun z : P => z a) := by fun_prop
  apply mem_interior_iff_mem_nhds.mpr
  have evo (a : Fin 2) : ∀ᶠ z : P in 𝓝 p, 0 < z a ∧ z a < s :=
    ((c a).tendsto p).eventually (Ioo_mem_nhds (strict a).1 (strict a).2)
  exact ((evo 0).and (evo 1)).mono fun _ hz => ⟨hz.1.1.le,hz.1.2.le,hz.2.1.le,hz.2.2.le⟩

omit [NeZero n] in
/-- Two distinct pieces cannot both be forced to occupy the same open set. -/
theorem radialNotBoth {s : ℝ} (g : Fin 2 → P ≃ᵢ P) (C : Fin 2 → Set P)
    (hA : (⋃ i,C i) = regularPolygon n) (hB : (⋃ i,g i '' C i) = square s)
    (disj : Pairwise fun i j => Disjoint (interior (C i)) (interior (C j)))
    (v : P) (inside : ∀ j, g j v ∈ square s)
    (inward : ∀ j, ∀ a : Fin 2, 0 < g j 0 a ∧ g j 0 a < s)
    (far : ∀ j k, j ≠ k → 1 < dist (g j v) (g k 0)) : False := by
  let z (t : ℝ) := (1-t) • v + t • (0:P)
  have disk : regularPolygon n ⊆ Metric.closedBall (0:P) 1 := by
    apply convexHull_min _ (convex_closedBall _ _)
    rintro _ ⟨j,rfl⟩; exact (vertex_dist n j).le
  have ev (j k : Fin 2) (ne : j ≠ k) : ∀ᶠ t in 𝓝[>] (0:ℝ), 1 < dist (g j (z t)) (g k 0) := by
    have cont : Continuous (fun t => dist (g j (z t)) (g k 0)) := by
      unfold z; fun_prop
    have w : 1 < dist (g j (z 0)) (g k 0) := by simpa [z] using far j k ne
    exact (cont.continuousWithinAt).eventually (lt_mem_nhds w)
  have lo : ∀ᶠ t in 𝓝[>] (0:ℝ), 0<t := self_mem_nhdsWithin
  have up : ∀ᶠ t in 𝓝[>] (0:ℝ), t<1 := (eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,l,u,f,r⟩ := (lo.and (up.and ((ev 0 1 (by decide)).and (ev 1 0 (by decide))))).exists
  have piece (j k : Fin 2) (ne : j ≠ k) (away : 1 < dist (g j (z t)) (g k 0)) :
      z t ∈ interior (C j) := by
    have op : g j (z t) ∈ interior (square s) := radialOpen _ _ (inside j) (inward j) l u
    have good : ∀ᶠ y in 𝓝 (z t), g j y ∈ square s :=
      ((g j).continuous.tendsto _).eventually (mem_interior_iff_mem_nhds.mp op)
    have cont : Continuous (fun y => dist (g j y) (g k 0)) := (g j).continuous.dist continuous_const
    have miss : ∀ᶠ y in 𝓝 (z t), 1 < dist (g j y) (g k 0) :=
      (cont.tendsto _).eventually (lt_mem_nhds away)
    apply mem_interior_iff_mem_nhds.mpr
    apply (good.and miss).mono
    rintro y ⟨mem,gt⟩
    rw [←hB] at mem
    obtain ⟨b,w,hw,e⟩ := mem_iUnion.mp mem
    rcases (show b=j ∨ b=k by omega) with rfl|rfl
    · exact (g b).injective e ▸ hw
    · rw [←e,(g b).dist_eq] at gt
      have le : dist w (0:P) ≤ 1 := disk (by rw [←hA]; exact mem_iUnion.mpr ⟨b,hw⟩)
      exact False.elim (not_lt_of_ge le gt)
  exact Set.disjoint_left.mp (disj (by decide : (0:Fin 2)≠1))
    (piece 0 1 (by decide) f) (piece 1 0 (by decide) r)
end

noncomputable section
variable {n : ℕ} [NeZero n]

theorem nearOpposite (hn : 5 ≤ n) (i : ZMod n) (d : ℕ)
    (lo : n/2 ≤ d) (up : d+n/2 ≤ n) :
    3.6 < dist (vertex n (i+(d:ZMod n)).val) (vertex n i.val)^2 := by
  rw [cyclicChord i d (by omega)]
  have pn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have n5 : (5:ℝ) ≤ n := by exact_mod_cast hn
  let t := 2*π*d/n
  have d1 : (n:ℝ) ≤ 2*(d:ℝ)+1 := by exact_mod_cast (show n ≤ 2*d+1 by omega)
  have d2 : 2*(d:ℝ) ≤ n+1 := by exact_mod_cast (show 2*d ≤ n+1 by omega)
  have aux : π ≤ 0.63*(n:ℝ) := by linarith [Real.pi_lt_d2]
  have rad : (t-π)^2 ≤ (0.63:ℝ)^2 := by
    apply sq_le_sq'
    · unfold t; field_simp; linarith only [aux,mul_le_mul_of_nonneg_left d1 Real.pi_pos.le]
    · unfold t; field_simp; linarith only [aux,mul_le_mul_of_nonneg_left d2 Real.pi_pos.le]
  have w := Real.one_sub_sq_div_two_le_cos (x:=t-π)
  rw [Real.cos_sub_pi] at w
  change 3.6 < 2-2*Real.cos t
  linarith only [rad,w]

omit [NeZero n] in
theorem spacingWidth {m : ℕ} (hn : 5 ≤ n) (even : n=2*m) {s : ℝ} (cap : 5*s^2≤16)
    (hex : n=6 → s^2 < 3) : s^2 < 2+2*Real.cos (2*π/n) := by
  by_cases six : n=6
  · have eq : 2*π/(n:ℝ)=π/3 := by rw [six]; norm_num; ring
    rw [eq,Real.cos_pi_div_three]; linarith only [hex six]
  have lim : (8:ℝ) ≤ n := by exact_mod_cast (show 8 ≤ n by omega)
  have th : 2*π/n ≤ π/4 := by
    apply (div_le_iff₀ (by positivity : 0 < (n:ℝ))).mpr
    linarith only [mul_le_mul_of_nonneg_left lim Real.pi_pos.le]
  have bound := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) th
  rw [Real.cos_pi_div_four] at bound
  have sq : 1.4 < Real.sqrt 2 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg (2:ℝ)]
  linarith only [cap,bound,sq]

/-- At most half the vertices survive the corner test. Equality forces
a unique extremum in the direction parallel to the covered side. -/
theorem coreSide (hn : 5 ≤ n) (A : Finset (ZMod n))
    (X Y : ZMod n → ℝ) (s a b : ℝ)
    (hs : 0 < s) (cap : 5*s^2 ≤ 16) (big : 2 < s^2) (hex : n=6 → s^2 < 3)
    (inside : ∀ i ∈ A, 0 ≤ X i ∧ X i ≤ s ∧ 0 ≤ Y i ∧ Y i ≤ s)
    (radius : ∀ i, (X i-a)^2+(Y i-b)^2=1)
    (metric : ∀ i j, dist (vertex n i.val) (vertex n j.val)^2=(X i-X j)^2+(Y i-Y j)^2)
    (left : (0-a)^2+b^2 ≤ 1) (right : (s-a)^2+b^2 ≤ 1)
    (exclude : ∀ i ∈ A, (X i=0 ∨ X i=s) → Y i=0 → 0<a → a<s → 0<b → b<s → False) :
    2*A.card ≤ n ∧ (2*A.card=n → ∃ i ∈ A,
      (∀ j, j ≠ i → X j < X i) ∨ (∀ j, j ≠ i → X i < X j)) := by
  have upper (i : ZMod n) (hi : i ∈ A) : b ≤ Y i := by
    by_contra! lower
    obtain ⟨l,r,y,_⟩ := inside i hi
    have cp := lowerContact l r y left right (radius i) lower
    have one : 1 < s := by nlinarith only [big,hs]
    apply exclude i hi cp.1 cp.2
    · nlinarith only [one,right,sq_nonneg b]
    · nlinarith only [one,left,sq_nonneg b]
    · exact lt_of_le_of_lt y lower
    · nlinarith only [one,left,sq_nonneg (0-a)]
  have ord (u : ZMod n) (hu : u ∈ A) (v : ZMod n) (hv : v ∈ A) (le : X v ≤ X u) :
      dist (vertex n u.val) (vertex n v.val)^2 ≤ 2*s := by
    have w : X u-a-(X v-a) ≤ s := by linarith only [(inside u hu).2.1,(inside v hv).1]
    have bd := arcWidth (radius u) (radius v)
      (sub_nonneg.mpr (upper u hu)) (sub_nonneg.mpr (upper v hv))
      (sub_le_sub_right le a)
      (show -(2:ℝ) ≤ 2*(X v-a) by nlinarith only [radius v,sq_nonneg (Y v-b)])
      (show 2*(X u-a) ≤ (2:ℝ) by nlinarith only [radius u,sq_nonneg (Y u-b)]) w (by norm_num)
    rw [metric]; linarith only [bd]
  constructor
  · by_contra! many
    obtain ⟨i,hi,d,lo,up,hj⟩ := cyclicGap A (n/2) (by omega) (by omega)
    have far := nearOpposite hn i d lo up
    let j := i+(d:ZMod n)
    have close : dist (vertex n j.val) (vertex n i.val)^2 ≤ 2*s := by
      rcases le_total (X j) (X i) with l|l
      · rw [dist_comm]; exact ord i hi j hj l
      · exact ord j hj i hi l
    have slim : 2*s ≤ 3.6 := by nlinarith only [cap]
    exact (not_lt_of_ge (close.trans slim)) far
  · intro eq
    by_contra neg
    have noExtreme (i : ZMod n) (hi : i ∈ A)
        (e : (∀ j, j ≠ i → X j < X i) ∨ (∀ j, j ≠ i → X i < X j)) : False :=
      neg ⟨i,hi,e⟩
    let r := Real.sqrt (2+2*Real.cos (2*π/n))
    have r2 := spacingWidth hn eq.symm cap hex
    have pos : 0 < 2+2*Real.cos (2*π/n) := lt_of_le_of_lt (sq_nonneg _) r2
    have hr : 0 < r := Real.sqrt_pos.mpr pos
    have sq : r^2=2+2*Real.cos (2*π/n) := Real.sq_sqrt pos.le
    have slim : s < r := by nlinarith only [hs,hr,sq,r2]
    have width := sideCap (show 6≤n by omega) A X Y s a b
      (fun i hi => ⟨(inside i hi).1,(inside i hi).2.1⟩) radius metric noExtreme r hr sq
    have order (u : ZMod n) (hu : u ∈ A) (v : ZMod n) (hv : v ∈ A) (le : X v ≤ X u) :
        dist (vertex n u.val) (vertex n v.val)^2 ≤ r*s := by
      have w : X u-a-(X v-a) ≤ s := by linarith only [(inside u hu).2.1,(inside v hv).1]
      have bd := arcWidth (radius u) (radius v)
        (sub_nonneg.mpr (upper u hu)) (sub_nonneg.mpr (upper v hv))
        (sub_le_sub_right le a) (width v hv).1 (width u hu).2 w hr.le
      rw [metric]; linarith only [bd]
    obtain ⟨i,hi,d,lo,up,hj⟩ := cyclicGap A (A.card-1) (by omega) (by omega)
    have far := almostOpp eq.symm i d lo up
    let j := i+(d:ZMod n)
    have close : dist (vertex n j.val) (vertex n i.val)^2 ≤ r*s := by
      rcases le_total (X j) (X i) with l|l
      · rw [dist_comm]; exact order i hi j hj l
      · exact order j hj i hi l
    nlinarith only [close,far,sq,mul_pos hr (sub_pos.mpr slim)]

theorem coreCount (hn : 5 ≤ n) {s : ℝ} (hs : 0 < s) (cap : 5*s^2 ≤ 16) (big : 2 < s^2) (hex : n=6 → s^2 < 3)
    (g : Fin 2 → P ≃ᵢ P) (cov : ∀ p ∈ square s, ∃ i : Fin 2, dist p (g i 0) ≤ 1 ∧ p ∈ g i '' regularPolygon n)
    (j : Fin 2) (A : Finset (ZMod n)) (inside : ∀ i ∈ A, g j (vertex n i.val) ∈ square s)
    (excluded : ∀ i ∈ A, (g j (vertex n i.val) 0=0 ∨ g j (vertex n i.val) 0=s) →
      (g j (vertex n i.val) 1=0 ∨ g j (vertex n i.val) 1=s) →
      (0 < g j 0 0 ∧ g j 0 0 < s) → (0 < g j 0 1 ∧ g j 0 1 < s) → False) :
    2*A.card ≤ n ∧ (2*A.card=n → ∃ i ∈ A, ∀ t : Fin 2, g j (vertex n i.val) t=0 ∨ g j (vertex n i.val) t=s) := by
  obtain ⟨a,ha,pa⟩ := cov !₂[0,0] ⟨le_rfl,hs.le,le_rfl,hs.le⟩
  obtain ⟨b,hb,pb⟩ := cov !₂[s,0] ⟨hs.le,le_rfl,le_rfl,hs.le⟩
  obtain ⟨c,hc,pc⟩ := cov !₂[0,s] ⟨le_rfl,hs.le,hs.le,le_rfl⟩
  obtain ⟨d,hd,pd⟩ := cov !₂[s,s] ⟨hs.le,le_rfl,hs.le,le_rfl⟩
  have diff {p q : P} {i j : Fin 2} (hp : dist p (g i 0) ≤ 1)
      (hq : dist q (g j 0) ≤ 1) (far : dist p q ^ 2 > 4) : i ≠ j := by
    rintro rfl
    have hu := dist_triangle_right p q (g i 0)
    have h' : dist p q ≤ 2 := by linarith
    nlinarith [dist_nonneg (x := p) (y := q)]
  have ad := diff ha hd (by rw [dist_sq]; change (0-s)^2+(0-s)^2>4; nlinarith)
  have bc := diff hb hc (by rw [dist_sq]; change (s-0)^2+(0-s)^2>4; nlinarith)
  have side : (a=j ∧ b=j) ∨ (c=j ∧ d=j) ∨ (a=j ∧ c=j) ∨ (b=j ∧ d=j) := by omega
  have corn {x y : ℝ} (h : dist (!₂[x,y]:P) (g j 0) ≤ 1) :
      (x-g j 0 0)^2 + (y-g j 0 1)^2 ≤ 1 := by
    have hsq := pow_le_pow_left₀ dist_nonneg h 2
    rw [dist_sq,one_pow] at hsq
    exact hsq
  let X (i : ZMod n) := g j (vertex n i.val) 0
  let Y (i : ZMod n) := g j (vertex n i.val) 1
  have rad (i : ZMod n) : (X i-g j 0 0)^2+(Y i-g j 0 1)^2=1 := regRadius (g j) i
  have mt (i k : ZMod n) : dist (vertex n i.val) (vertex n k.val)^2=(X i-X k)^2+(Y i-Y k)^2 := by
    rw [←(g j).dist_eq (vertex n i.val) (vertex n k.val),dist_sq]
  have liftSide (q : Fin 2) (l r : P) (hl : l ∈ g j '' regularPolygon n)
      (hr : r ∈ g j '' regularPolygon n) (lq : l q = 0) (rq : r q = s)
      (cl : ∀ t : Fin 2, l t=0 ∨ l t=s) (cr : ∀ t : Fin 2, r t=0 ∨ r t=s)
      (bounds : 2*A.card ≤ n ∧ (2*A.card=n → ∃ i ∈ A,
        (∀ k, k ≠ i → g j (vertex n k.val) q < g j (vertex n i.val) q) ∨
        (∀ k, k ≠ i → g j (vertex n i.val) q < g j (vertex n k.val) q))) :
      2*A.card ≤ n ∧ (2*A.card=n → ∃ i ∈ A, ∀ t : Fin 2, g j (vertex n i.val) t=0 ∨ g j (vertex n i.val) t=s) := by
    refine ⟨bounds.1,fun e => ?_⟩
    obtain ⟨i,hi,ex⟩ := bounds.2 e
    have range : 0 ≤ g j (vertex n i.val) q ∧ g j (vertex n i.val) q ≤ s := by
      obtain ⟨x0,xs,y0,ys⟩ := inside i hi
      fin_cases q
      · exact ⟨x0,xs⟩
      · exact ⟨y0,ys⟩
    refine ⟨i,hi,?_⟩
    rcases ex with h|h
    · have eq := regExtreme (g j) i r hr q 1 (fun k hk => by linarith only [h k hk])
        (by linarith only [range.2,rq])
      rw [eq]; exact cr
    · have eq := regExtreme (g j) i l hl q (-1) (fun k hk => by linarith only [h k hk])
        (by linarith only [range.1,lq])
      rw [eq]; exact cl
  have corners (x y : ℝ) (lx : x=0 ∨ x=s) (ly : y=0 ∨ y=s) :
      ∀ t : Fin 2, (!₂[x,y]:P) t=0 ∨ (!₂[x,y]:P) t=s := by
    intro t; fin_cases t
    · exact lx
    · exact ly
  have c0 : (0:ℝ)=0 ∨ (0:ℝ)=s := .inl rfl
  have cs : s=0 ∨ s=s := .inr rfl
  rcases side with ⟨ea,eb⟩|⟨ec,ed⟩|⟨ea,ec⟩|⟨eb,ed⟩
  · rw [ea] at ha pa; rw [eb] at hb pb
    apply liftSide 0 _ _ pa pb rfl rfl (corners _ _ c0 c0) (corners _ _ cs c0)
    refine coreSide hn A X Y s (g j 0 0) (g j 0 1) hs cap big hex inside rad mt
      (by linarith only [corn ha]) (by linarith only [corn hb]) ?_
    intro i hi hx hy l r u v
    exact excluded i hi hx (.inl hy) ⟨l,r⟩ ⟨u,v⟩
  · rw [ec] at hc pc; rw [ed] at hd pd
    apply liftSide 0 _ _ pc pd rfl rfl (corners _ _ c0 cs) (corners _ _ cs cs)
    refine coreSide hn A X (fun i => s-Y i) s (g j 0 0) (s-g j 0 1) hs cap big hex ?_ ?_ ?_
      (by linarith only [corn hc]) (by linarith only [corn hd]) ?_
    · intro i hi; obtain ⟨x0,xs,y0,ys⟩ := inside i hi
      exact ⟨x0,xs,sub_nonneg.mpr ys,sub_le_self _ y0⟩
    · intro i; linarith only [rad i]
    · intro i k; linarith only [mt i k]
    · intro i hi hx hy l r u v
      exact excluded i hi hx (.inr (by linarith only [hy])) ⟨l,r⟩ ⟨by linarith only [v],by linarith only [u]⟩
  · rw [ea] at ha pa; rw [ec] at hc pc
    apply liftSide 1 _ _ pa pc rfl rfl (corners _ _ c0 c0) (corners _ _ c0 cs)
    refine coreSide hn A Y X s (g j 0 1) (g j 0 0) hs cap big hex ?_ ?_ ?_
      (by linarith only [corn ha]) (by linarith only [corn hc]) ?_
    · intro i hi; obtain ⟨x0,xs,y0,ys⟩ := inside i hi; exact ⟨y0,ys,x0,xs⟩
    · intro i; linarith only [rad i]
    · intro i k; linarith only [mt i k]
    · intro i hi hy hx l r u v
      exact excluded i hi (.inl hx) hy ⟨u,v⟩ ⟨l,r⟩
  · rw [eb] at hb pb; rw [ed] at hd pd
    apply liftSide 1 _ _ pb pd rfl rfl (corners _ _ cs c0) (corners _ _ cs cs)
    refine coreSide hn A Y (fun i => s-X i) s (g j 0 1) (s-g j 0 0) hs cap big hex ?_ ?_ ?_
      (by linarith only [corn hb]) (by linarith only [corn hd]) ?_
    · intro i hi; obtain ⟨x0,xs,y0,ys⟩ := inside i hi
      exact ⟨y0,ys,sub_nonneg.mpr xs,sub_le_self _ x0⟩
    · intro i; linarith only [rad i]
    · intro i k; linarith only [mt i k]
    · intro i hi hy hx l r u v
      exact excluded i hi (.inr (by linarith only [hx])) hy ⟨by linarith only [v],by linarith only [u]⟩ ⟨l,r⟩

theorem noPairCover (hn : 5 ≤ n) {s : ℝ} (hs : 0<s) (big : 2<s^2)
    (hex : n=6 → s^2<3) (g : Fin 2 → P ≃ᵢ P) (C : Fin 2 → Set P)
    (hA : (⋃ i,C i) = regularPolygon n) (hB : (⋃ i,g i '' C i) = square s)
    (disj : Pairwise fun i j => Disjoint (interior (C i)) (interior (C j))) : False := by
  have cap := two_cover_side hs g C hA hB
  have disk : regularPolygon n ⊆ Metric.closedBall (0:P) 1 := by
    apply convexHull_min _ (convex_closedBall _ _)
    rintro _ ⟨j,rfl⟩; exact (vertex_dist n j).le
  have cov (p : P) (hp : p ∈ square s) : ∃ i : Fin 2, dist p (g i 0) ≤ 1 ∧ p ∈ g i '' regularPolygon n := by
    rw [← hB] at hp
    obtain ⟨i,z,hz,rfl⟩ := mem_iUnion.mp hp
    refine ⟨i, ?_,z,by rw [← hA]; exact mem_iUnion.mpr ⟨i,hz⟩,rfl⟩
    rw [(g i).dist_eq]
    exact disk (by rw [← hA]; exact mem_iUnion.mpr ⟨i,hz⟩)
  have cover (z : P) (hz : z ∈ regularPolygon n) : g 0 z ∈ square s ∨ g 1 z ∈ square s := by
    rw [←hA] at hz
    obtain ⟨j,hj⟩ := mem_iUnion.mp hz
    have mem : g j z ∈ square s := by rw [←hB]; exact mem_iUnion.mpr ⟨j,z,hj,rfl⟩
    fin_cases j
    · exact .inl mem
    · exact .inr mem
  let bad (j : Fin 2) (i : ZMod n) :=
    (∀ a : Fin 2, g j (vertex n i.val) a=0 ∨ g j (vertex n i.val) a=s) ∧
    (∀ a : Fin 2, 0 < g j 0 a ∧ g j 0 a < s)
  let A (j : Fin 2) := Finset.univ.filter (fun i : ZMod n => g j (vertex n i.val) ∈ square s ∧ ¬ bad j i)
  have count (j : Fin 2) : 2*(A j).card ≤ n ∧ (2*(A j).card=n →
      ∃ i ∈ A j, ∀ t : Fin 2, g j (vertex n i.val) t=0 ∨ g j (vertex n i.val) t=s) := by
    apply coreCount hn hs cap big hex g cov j (A j) (fun _ h => (Finset.mem_filter.mp h).2.1)
    intro i hi x y l r
    apply (Finset.mem_filter.mp hi).2.2
    constructor
    · intro a; fin_cases a
      · exact x
      · exact y
    · intro a; fin_cases a
      · exact l
      · exact r
  have both : (Finset.univ : Finset (ZMod n)) ⊆ A 0 ∪ A 1 := by
    intro i _
    by_contra h'
    have h0 : g 0 (vertex n i.val) ∈ square s → bad 0 i := by
      intro hi; by_contra e
      exact h' (Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,e⟩)))
    have h1 : g 1 (vertex n i.val) ∈ square s → bad 1 i := by
      intro hi; by_contra e
      exact h' (Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,e⟩)))
    have mem : ∀ j, g j (vertex n i.val) ∈ square s := by
      have pair : g 0 (vertex n i.val) ∈ square s ∧ g 1 (vertex n i.val) ∈ square s := by
        rcases cover _ (regMem i) with l|r
        · exact ⟨l,doubleCorner (by omega) _ _ cover i (h0 l).1⟩
        · exact ⟨doubleCorner (by omega) _ _ (fun z hz => (cover z hz).symm) i (h1 r).1,r⟩
      intro j; fin_cases j
      · exact pair.1
      · exact pair.2
    have flagged (j : Fin 2) : bad j i := by
      fin_cases j
      · exact h0 (mem 0)
      · exact h1 (mem 1)
    apply radialNotBoth g C hA hB disj (vertex n i.val) mem (fun j => (flagged j).2)
    intro j k ne
    apply cornerFar hs big _ _ _ _ (flagged j).1
    · rw [(g j).dist_eq]; exact vertex_dist _ _
    · intro q hq; obtain ⟨l,hl,_⟩ := cov q hq
      rcases (show l=j ∨ l=k by omega) with rfl|rfl
      · exact .inl hl
      · exact .inr hl
  have low := Finset.card_le_card both
  rw [Finset.card_univ,ZMod.card] at low
  have card := Finset.card_union_add_card_inter (A 0) (A 1)
  have a := (count 0).1
  have b := (count 1).1
  obtain ⟨i,hi,ci⟩ := (count 0).2 (by omega)
  obtain ⟨k,hk,ck⟩ := (count 1).2 (by omega)
  have hother := doubleCorner hn _ _ cover i ci
  have present : i ∈ A 1 := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,hother,?_⟩
    intro hbad
    exact (Finset.mem_filter.mp hk).2.2 ⟨ck,hbad.2⟩
  have pos := Finset.card_pos.mpr (show (A 0 ∩ A 1).Nonempty from ⟨i,Finset.mem_inter.mpr ⟨hi,present⟩⟩)
  omega
end

noncomputable section
open MeasureTheory
open scoped ENNReal

theorem triBoundary : regularPolygon 3 ⊆
    {p : P | -(0.5:ℝ) ≤ p 0 ∧ p 0 ≤ 1 ∧ |p 1| ≤ 0.58*(1-p 0)} := by
  have shape : Convex ℝ {p : P | -(0.5:ℝ) ≤ p 0 ∧ p 0 ≤ 1 ∧ |p 1| ≤ 0.58*(1-p 0)} := by
    intro x hx y hy a b ha hb eq
    obtain ⟨x1,x2,x3⟩ := hx
    obtain ⟨y1,y2,y3⟩ := hy
    have le : |a*x 1+b*y 1| ≤ a*|x 1|+b*|y 1| := by
      simpa only [abs_mul,abs_of_nonneg ha,abs_of_nonneg hb] using abs_add_le (a*x 1) (b*y 1)
    change -0.5 ≤ a*x 0+b*y 0 ∧ a*x 0+b*y 0 ≤ 1 ∧ |a*x 1+b*y 1| ≤ 0.58*(1-(a*x 0+b*y 0))
    refine ⟨?_,?_,?_⟩
    · linarith only [eq,mul_le_mul_of_nonneg_left x1 ha,mul_le_mul_of_nonneg_left y1 hb]
    · linarith only [eq,mul_le_mul_of_nonneg_left x2 ha,mul_le_mul_of_nonneg_left y2 hb]
    · linarith only [le,eq,mul_le_mul_of_nonneg_left x3 ha,mul_le_mul_of_nonneg_left y3 hb]
  apply convexHull_min _ shape
  rintro _ ⟨i,rfl⟩
  let t := 2*π*i.val/↑(3:ℕ)
  change -0.5 ≤ Real.cos t ∧ Real.cos t ≤ 1 ∧ |Real.sin t| ≤ 0.58*(1-Real.cos t)
  have rt : Real.sqrt 3 ≤ 1.74 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have bound : -0.5 ≤ -Real.cos (π/3) ∧ -Real.cos (π/3) ≤ 1 ∧
      |Real.sin (π/3)| ≤ 0.58*(1- -Real.cos (π/3)) := by
    rw [Real.sin_pi_div_three,Real.cos_pi_div_three,abs_of_nonneg (by positivity : 0 ≤ Real.sqrt 3 / 2)]
    exact ⟨by linarith,by linarith,by linarith⟩
  unfold t
  fin_cases i
  · norm_num
  · rw [show 2*π*↑((⟨1,by decide⟩:Fin 3).val)/↑(3:ℕ) = π-π/3 by norm_num; ring,
      Real.sin_pi_sub,Real.cos_pi_sub]
    exact bound
  · rw [show 2*π*↑((⟨2,by decide⟩:Fin 3).val)/↑(3:ℕ) = π/3+π by norm_num; ring,
      Real.sin_add_pi,Real.cos_add_pi,abs_neg]
    exact bound

/-- Eight vertical rectangles suffice to obtain the strict area bound.
Their total area is 1.468125, below half the squared side of the triangle. -/
theorem triangleArea : volume (regularPolygon 3) < ENNReal.ofReal 1.5 := by
  let l (i : Fin 8) := (-0.5:ℝ)+3*i.val/16
  let r (i : Fin 8) := l i + 3/16
  let h (i : Fin 8) := 0.58*(1-l i)
  let R (i : Fin 8) := {p : P | l i ≤ p 0 ∧ p 0 ≤ r i ∧ -(h i) ≤ p 1 ∧ p 1 ≤ h i}
  have sub : regularPolygon 3 ⊆ ⋃ i, R i := by
    intro p hp
    obtain ⟨x0,xs,y⟩ := triBoundary hp
    have pick : ∃ i : Fin 8, l i ≤ p 0 ∧ p 0 ≤ r i := by
      by_cases a : p 0 ≤ -0.3125
      · exact ⟨0,by norm_num [l]; linarith,by norm_num [r,l]; linarith⟩
      by_cases b : p 0 ≤ -0.125
      · exact ⟨1,by norm_num [l]; linarith,by norm_num [r,l]; linarith⟩
      by_cases c : p 0 ≤ 0.0625
      · exact ⟨2,by norm_num [l]; linarith,by norm_num [r,l]; linarith⟩
      by_cases d : p 0 ≤ 0.25
      · exact ⟨3,by norm_num [l]; linarith,by norm_num [r,l]; linarith⟩
      by_cases e : p 0 ≤ 0.4375
      · exact ⟨4,by norm_num [l]; linarith,by norm_num [r,l]; linarith⟩
      by_cases f : p 0 ≤ 0.625
      · exact ⟨5,by norm_num [l]; linarith,by norm_num [r,l]; linarith⟩
      by_cases g : p 0 ≤ 0.8125
      · exact ⟨6,by norm_num [l]; linarith,by norm_num [r,l]; linarith⟩
      exact ⟨7,by norm_num [l]; linarith,by norm_num [r,l]; linarith⟩
    obtain ⟨i,lo,up⟩ := pick
    have w : |p 1| ≤ h i := by unfold h; linarith
    exact mem_iUnion.mpr ⟨i,lo,up,abs_le.mp w⟩
  apply lt_of_le_of_lt ((measure_mono sub).trans (measure_iUnion_fintype_le _ R))
  have area (i : Fin 8) :
      volume (R i) = ENNReal.ofReal ((3/16)*(2*h i)) := by
    unfold R
    rw [volumeRect,show r i-l i=3/16 by unfold r; ring,show h i- -h i=2*h i by ring,
      ←ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3/16)]
  simp_rw [area]
  rw [←ENNReal.ofReal_sum_of_nonneg (by
    intro i _
    have hi : (i.val:ℝ) ≤ 7 := by exact_mod_cast (show i.val ≤ 7 by omega)
    unfold h l; linarith)]
  apply (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ)<1.5)).mpr
  norm_num [Fin.sum_univ_succ,l,h]

theorem triangleSeparated (i j : Fin 3) (ne : i ≠ j) :
    dist (vertex 3 i.val) (vertex 3 j.val)^2 = 3 := by
  rw [dist_sq]
  dsimp [vertex]
  let a := 2*π*i.val/3
  let b := 2*π*j.val/3
  have dot : Real.cos (a-b) = -1/2 := by
    have eq : a-b=2*π*((i.val:ℝ)-j.val)/3 := by dsimp [a,b]; ring
    rw [eq]
    have diff : (i.val:ℝ)-j.val=1 ∨ (i.val:ℝ)-j.val=2 ∨
        (i.val:ℝ)-j.val= -1 ∨ (i.val:ℝ)-j.val= -2 := by
      have d : i.val ≠ j.val := fun e => ne (Fin.ext e)
      have choices : i.val=j.val+1 ∨ i.val=j.val+2 ∨ j.val=i.val+1 ∨ j.val=i.val+2 := by omega
      rcases choices with h|h|h|h <;> rw [h] <;> push_cast <;> grind
    rcases diff with d|d|d|d <;> rw [d]
    · rw [show 2*π*1/3=π-π/3 by ring,Real.cos_pi_sub,Real.cos_pi_div_three]; ring
    · rw [show 2*π*2/3=π/3+π by ring,Real.cos_add_pi,Real.cos_pi_div_three]; ring
    · rw [show 2*π*(-1)/3= -(π-π/3) by ring,Real.cos_neg,Real.cos_pi_sub,Real.cos_pi_div_three]; ring
    · rw [show 2*π*(-2)/3= -(π/3+π) by ring,Real.cos_neg,Real.cos_add_pi,Real.cos_pi_div_three]; ring
  rw [Real.cos_sub] at dot
  change (Real.cos a-Real.cos b)^2+(Real.sin a-Real.sin b)^2=3
  linarith only [dot,Real.cos_sq_add_sin_sq a,Real.cos_sq_add_sin_sq b]

/-- Every pair of triangle vertices is farther apart than the diagonal
of the positive square of the same area, even when flips are allowed. -/
theorem noPairTriangle {s : ℝ} (hs : 0<s)
    (eq : volume (regularPolygon 3) = volume (square s))
    (g : Fin 2 → P ≃ᵢ P) (C : Fin 2 → Set P)
    (hA : (⋃ i,C i) = regularPolygon 3) (hB : (⋃ i,g i '' C i) = square s) : False := by
  rw [volumeSquare,←ENNReal.ofReal_pow hs.le] at eq
  have bound : s^2 < 1.5 := by
    apply (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ)<1.5)).mp
    rw [←eq]; exact triangleArea
  have hit (i : Fin 3) : ∃ j, g j (vertex 3 i.val) ∈ square s := by
    have hi : vertex 3 i.val ∈ regularPolygon 3 := subset_convexHull ℝ _ ⟨i,rfl⟩
    rw [←hA] at hi
    obtain ⟨j,hj⟩ := mem_iUnion.mp hi
    exact ⟨j,by rw [←hB]; exact mem_iUnion.mpr ⟨j,_,hj,rfl⟩⟩
  choose f hf using hit
  have inj : Function.Injective f := by
    intro i j e
    by_contra ne
    have tri := triangleSeparated i j ne
    have p := hf i
    rw [e] at p
    have q := hf j
    rw [←(g (f j)).dist_eq,dist_sq] at tri
    obtain ⟨x0,xs,y0,ys⟩ := p
    obtain ⟨z0,zs,w0,ws⟩ := q
    have coord {u v : ℝ} (l : 0 ≤ u) (r : u ≤ s) (a : 0 ≤ v) (b : v ≤ s) :
        (u-v)^2 ≤ s^2 := by apply sq_le_sq' <;> linarith
    linarith only [tri,bound,coord x0 xs z0 zs,coord y0 ys w0 ws]
  have low := Fintype.card_le_of_injective f inj
  norm_num at low

end

/-- For an equal-area square, even two arbitrary subsets cannot work.
Only disjoint interiors in the source are required. No measurability,
connectedness, straight edges or boundary regularity is assumed. -/
theorem arbitraryPair {n : ℕ} (hn : n=3 ∨ 5 ≤ n) {s : ℝ} (hs : 0<s)
    (area : MeasureTheory.volume (regularPolygon n) = MeasureTheory.volume (square s))
    (g : Fin 2 → P ≃ᵢ P) (C : Fin 2 → Set P)
    (hA : (⋃ i,C i) = regularPolygon n) (hB : (⋃ i,g i '' C i) = square s)
    (disj : Pairwise fun i j => Disjoint (interior (C i)) (interior (C j))) : False := by
  let : NeZero n := ⟨by omega⟩
  rcases hn with rfl|ge
  · exact noPairTriangle hs area g C hA hB
  have hex : n=6 → s^2<3 := by
    intro e; subst n; exact squareAreaHex hs area
  exact noPairCover ge hs (areaLower ge hs area) hex g C hA hB disj

/-- Coalescing all pieces with the same motion preserves disjointness
of interiors. No connectedness assumption is needed on the two unions. -/
theorem mergeByMotion {k : ℕ} (C : Fin k → Set P) (σ : Fin k → Fin 2)
    (closed : ∀ i, IsClosed (C i))
    (pre : Pairwise fun i j => Disjoint (interior (C i)) (interior (C j))) :
    let D (j : Fin 2) := {x : P | ∃ i, σ i=j ∧ x ∈ C i}
    Pairwise fun i j => Disjoint (interior (D i)) (interior (D j)) := by
  intro D i j ne
  apply Set.disjoint_left.mpr
  intro x hi hj
  let G (a : Fin k) := (frontier (C a))ᶜ
  have dense : Dense (⋂ t,G t) := by
    apply dense_iInter_of_isOpen (fun _ => isClosed_frontier.isOpen_compl)
    intro a p
    rw [closure_compl,interior_frontier (closed a)]
    simp
  have v : ∀ᶠ y in 𝓝 x, y ∈ D i ∧ y ∈ D j :=
    by
      filter_upwards [mem_interior_iff_mem_nhds.mp hi,mem_interior_iff_mem_nhds.mp hj] with y p q
      exact ⟨p,q⟩
  obtain ⟨y,hy,⟨a,ha,ya⟩,⟨b,hb,yb⟩⟩ := ((mem_closure_iff_frequently.mp (dense x)).and_eventually v).exists
  have here (l : Fin k) (p : y ∈ C l) : y ∈ interior (C l) := by
    by_contra h
    exact (mem_iInter.mp hy l) ⟨subset_closure p,h⟩
  have diff : a ≠ b := by intro e; exact ne (ha.symm.trans ((congrArg σ e).trans hb))
  exact Set.disjoint_left.mp (pre diff) (here a ya) (here b yb)

/-- At least three distinct motions are required for n ≥ 3 with n ≠ 4, regardless
of how many pieces are cut or how many share a motion. -/
theorem distinctMotions {n k : ℕ} {s : ℝ} (hn : n=3 ∨ 5 ≤ n) (hs : 0 < s)
    (C : Fin k → Set P) (g : Fin k → P ≃ᵢ P)
    (poly : ∀ i, IsPolygonalPiece (C i)) (hA : (⋃ i,C i)=regularPolygon n)
    (pre : Pairwise fun i j => Disjoint (interior (C i)) (interior (C j)))
    (hB : (⋃ i,g i '' C i)=square s)
    (post : Pairwise fun i j => Disjoint (interior (g i '' C i)) (interior (g j '' C j))) :
    3 ≤ (Finset.univ.image g).card := by
  let : NeZero n := ⟨by omega⟩
  have dis : DissectsInto (regularPolygon n) (square s) k := ⟨C,g,poly,hA,pre,hB,post⟩
  have hk := positive_pieces (show 0<n by omega) dis
  have forbid (u : Fin 2 → P ≃ᵢ P) (eq : ∀ i, ∃ j, g i = u j) : False := by
    choose σ hit using eq
    let D (j : Fin 2) := {x : P | ∃ i, σ i=j ∧ x ∈ C i}
    have old : (⋃ j,D j) = regularPolygon n := by
      rw [←hA]; ext x
      simp only [mem_iUnion]
      constructor
      · rintro ⟨j,i,_,hi⟩; exact ⟨i,hi⟩
      · rintro ⟨i,hi⟩; exact ⟨σ i,i,rfl,hi⟩
    have target : (⋃ j,u j '' D j)=square s := by
      rw [←hB]; ext x
      simp only [mem_iUnion]
      constructor
      · rintro ⟨j,z,⟨i,hi,hz⟩,rfl⟩
        exact ⟨i,z,hz,by rw [hit,hi]⟩
      · rintro ⟨i,z,hz,rfl⟩
        exact ⟨σ i,z,⟨i,rfl,hz⟩,by rw [hit]⟩
    exact arbitraryPair hn hs (dissectionVolume dis) u D old target (mergeByMotion C σ (fun i => piece_closed (poly i)) pre)
  let a : Fin k := ⟨0,hk⟩
  by_cases same : ∀ i, g i = g a
  · exact (forbid (fun _ => g a) (fun i => ⟨0,same i⟩)).elim
  push Not at same
  obtain ⟨b,hb⟩ := same
  by_cases two : ∀ i, g i = g a ∨ g i = g b
  · refine (forbid ![g a,g b] ?_).elim
    intro i
    rcases two i with l|r
    · exact ⟨0,l⟩
    · exact ⟨1,r⟩
  push Not at two
  obtain ⟨c,hca,hcb⟩ := two
  have sub : ({g c,g b,g a} : Finset (P ≃ᵢ P)) ⊆ Finset.univ.image g := by
    intro x h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl <;> exact Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩
  have le := Finset.card_le_card sub
  simpa [hca,hcb,hb] using le

theorem noTwo {n : ℕ} (hn : n=3 ∨ 5 ≤ n) {s : ℝ} (hs : 0 < s) :
    ¬ DissectsInto (regularPolygon n) (square s) 2 := by
  rintro ⟨C,g,poly,hA,pre,hB,post⟩
  have count := distinctMotions hn hs C g poly hA pre hB post
  have upper := Finset.card_image_le (s:=Finset.univ) (f:=g)
  simp only [Finset.card_univ,Fintype.card_fin] at upper
  omega

/-- This lower bound does not presume a prior formal construction. -/
theorem atLeastThree {n k : ℕ} {s : ℝ} (hn : n=3 ∨ 5 ≤ n) (hs : 0<s)
    (h : DissectsInto (regularPolygon n) (square s) k) : 3 ≤ k := by
  obtain ⟨C,g,poly,hA,pre,hB,post⟩ := h
  have count := distinctMotions hn hs C g poly hA pre hB post
  have upper := Finset.card_image_le (s:=Finset.univ) (f:=g)
  simp only [Finset.card_univ,Fintype.card_fin] at upper
  omega

/-- A direct triangulation of the four-sided polygon. -/
theorem four_shape :
    regularPolygon 4 = {p : P | -1 ≤ p 0+p 1 ∧ p 0+p 1 ≤ 1 ∧ -1 ≤ p 0-p 1 ∧ p 0-p 1 ≤ 1} ∧
    ∃ T : Finset (Fin 3 → P), regularPolygon 4 = ⋃ t ∈ T, convexHull ℝ (range t) := by
  let a : P := !₂[1,0]
  let b : P := !₂[0,1]
  let c : P := !₂[-1,0]
  let d : P := !₂[0,-1]
  let R := {p : P | -1 ≤ p 0+p 1 ∧ p 0+p 1 ≤ 1 ∧ -1 ≤ p 0-p 1 ∧ p 0-p 1 ≤ 1}
  have vertices : (fun i : Fin 4 => vertex 4 i.val) = ![a,b,c,d] := by
    funext i
    fin_cases i
    · simp [vertex,a]
    · norm_num [vertex,b,show 2*π/4 = π/2 by ring]
    · norm_num [vertex,c,show 2*π*2/4 = π by ring]
    · norm_num [vertex,d,show 2*π*3/4 = π/2+π by ring,cos_add_pi,sin_add_pi]
  have f : IsLinearMap ℝ (fun p : P => p 0+p 1) := by
    constructor <;> intros <;> simp [PiLp.smul_apply] <;> ring
  have g : IsLinearMap ℝ (fun p : P => p 0-p 1) := by
    constructor <;> intros <;> simp [PiLp.smul_apply] <;> ring
  have upper : regularPolygon 4 ⊆ R := by
    unfold regularPolygon
    rw [vertices]
    apply convexHull_min _ ((convex_halfSpace_ge f (-1)).inter ((convex_halfSpace_le f 1).inter
      ((convex_halfSpace_ge g (-1)).inter (convex_halfSpace_le g 1))))
    rintro _ ⟨i,rfl⟩
    fin_cases i <;> norm_num [R,a,b,c,d]
  let T : Finset (Fin 3 → P) := {![a,c,b],![a,c,d]}
  have inc : (⋃ t ∈ T, convexHull ℝ (range t)) ⊆ regularPolygon 4 := by
    unfold regularPolygon
    rw [vertices]
    apply iUnion₂_subset
    intro t ht
    apply convexHull_mono
    rintro _ ⟨i,rfl⟩
    simp only [T,Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl <;> fin_cases i
    · exact ⟨0,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨0,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
  have low : R ⊆ ⋃ t ∈ T, convexHull ℝ (range t) := by
    rintro p ⟨h₁,h₂,h₃,h₄⟩
    have combo (t : Fin 3 → P) (ht : t ∈ T) (w : Fin 3 → ℝ)
        (hw : ∀ i, 0 ≤ w i) (sum : ∑ i, w i = 1) (eq : ∑ i, w i • t i = p) :
        p ∈ ⋃ u ∈ T, convexHull ℝ (range u) := by
      refine mem_iUnion₂.mpr ⟨t,ht,?_⟩
      rw [← eq]
      exact (convex_convexHull ℝ _).sum_mem (fun i _ => hw i) sum
        (fun i _ => subset_convexHull ℝ _ ⟨i,rfl⟩)
    rcases le_total 0 (p 1) with hy|hy
    · apply combo ![a,c,b] (by simp [T]) ![(1+p 0-p 1)/2,(1-p 0-p 1)/2,p 1]
      · intro i; fin_cases i <;> simp <;> linarith
      · simp [Fin.sum_univ_succ]; ring
      · ext i; fin_cases i <;> simp [Fin.sum_univ_succ,PiLp.smul_apply,a,b,c]; ring
    · apply combo ![a,c,d] (by simp [T]) ![(1+p 0+p 1)/2,(1-p 0+p 1)/2,-p 1]
      · intro i; fin_cases i <;> simp <;> linarith
      · simp [Fin.sum_univ_succ]; ring
      · ext i; fin_cases i <;> simp [Fin.sum_univ_succ,PiLp.smul_apply,a,d,c]; ring
  exact ⟨upper.antisymm (low.trans inc),T,(upper.trans low).antisymm inc⟩

theorem four_piece : IsPolygonalPiece (regularPolygon 4) := by
  let f : P → ℝ := fun p => p 0+p 1
  let g : P → ℝ := fun p => p 0-p 1
  have lf : IsLinearMap ℝ f := by
    constructor <;> intros <;> simp [f,PiLp.smul_apply] <;> ring
  have lg : IsLinearMap ℝ g := by
    constructor <;> intros <;> simp [g,PiLp.smul_apply] <;> ring
  have cf : Continuous f := by unfold f; fun_prop
  have cg : Continuous g := by unfold g; fun_prop
  have hi : (interior (regularPolygon 4)).Nonempty := by
    rw [four_shape.1]
    refine ⟨0,mem_interior_iff_mem_nhds.mpr ?_⟩
    have low : {p : P | -1 < f p ∧ f p < 1 ∧ -1 < g p ∧ g p < 1} ∈ 𝓝 (0:P) :=
      ((isOpen_lt continuous_const cf).inter ((isOpen_lt cf continuous_const).inter
        ((isOpen_lt continuous_const cg).inter (isOpen_lt cg continuous_const)))).mem_nhds
        (by change -1 < f 0 ∧ f 0 < 1 ∧ -1 < g 0 ∧ g 0 < 1; norm_num [f,g])
    exact Filter.mem_of_superset low fun _ h => ⟨h.1.le,h.2.1.le,h.2.2.1.le,h.2.2.2.le⟩
  have cc : Convex ℝ (regularPolygon 4) := convex_convexHull ℝ _
  have closed : IsClosed (regularPolygon 4) :=
    ((finite_range _).isCompact_convexHull ℝ).isClosed
  refine ⟨four_shape.2,(cc.closure_interior_eq_closure_of_nonempty_interior hi).trans
    closed.closure_eq,cc.interior.isConnected hi,?_⟩
  have outside : (regularPolygon 4)ᶜ =
      (({p | f p < -1} ∪ {p | g p < -1}) ∪ {p | 1 < f p}) ∪ {p | 1 < g p} := by
    rw [four_shape.1]
    ext p
    simp only [mem_compl_iff,mem_ofPred_eq,mem_union,f,g,← not_le]
    tauto
  rw [outside]
  have low : f !₂[-2,0] < -1 ∧ g !₂[-2,0] < -1 := by norm_num [f,g]
  have mid : g !₂[0,2] < -1 ∧ 1 < f !₂[0,2] := by norm_num [f,g]
  have high : 1 < f !₂[2,0] ∧ 1 < g !₂[2,0] := by norm_num [f,g]
  exact IsConnected.union ⟨!₂[2,0],Or.inr high.1,high.2⟩
    (IsConnected.union ⟨!₂[0,2],Or.inr mid.1,mid.2⟩
      (IsConnected.union ⟨!₂[-2,0],low⟩
        ((convex_halfSpace_lt lf _).isConnected ⟨_,low.1⟩)
        ((convex_halfSpace_lt lg _).isConnected ⟨_,low.2⟩))
      ((convex_halfSpace_gt lf _).isConnected ⟨_,high.1⟩))
    ((convex_halfSpace_gt lg _).isConnected ⟨_,high.2⟩)

/-- The four-sided polygon already is a square. The explicit isometry
works on the whole plane, so it meets the exact motion convention. -/
theorem four_dissection : DissectsInto (regularPolygon 4) (square (√2)) 1 := by
  let r : ℝ := √2
  have pos : 0 < r := by unfold r; positivity
  have sq : r ^ 2 = 2 := sq_sqrt (by norm_num)
  let F : P → P := fun p => !₂[r*(1+p 0+p 1)/2,r*(1+p 0-p 1)/2]
  let G : P → P := fun p => !₂[r*(p 0+p 1)/2-1,r*(p 0-p 1)/2]
  have GF : Function.LeftInverse G F := by
    intro p
    ext i
    fin_cases i <;> simp [F,G]
    · linear_combination ((1+p 0)/2) * sq
    · linear_combination (p 1/2) * sq
  have FG : Function.RightInverse G F := by
    intro p
    ext i
    fin_cases i <;> simp [F,G]
    · linear_combination (p 0/2) * sq
    · linear_combination (p 1/2) * sq
  have iso : Isometry F := by
    apply Isometry.of_dist_eq
    intro p q
    have e : dist (F p) (F q) ^ 2 = dist p q ^ 2 := by
      rw [dist_sq,dist_sq]
      simp only [F]
      change (r*(1+p 0+p 1)/2-r*(1+q 0+q 1)/2)^2 +
        (r*(1+p 0-p 1)/2-r*(1+q 0-q 1)/2)^2 = _
      linear_combination (((p 0-q 0)^2+(p 1-q 1)^2)/2)*sq
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp e
  let J : P ≃ᵢ P := ⟨⟨F,G,GF,FG⟩,iso⟩
  have clip (x : ℝ) : 0 ≤ r*(1+x)/2 ∧ r*(1+x)/2 ≤ r ↔ -1 ≤ x ∧ x ≤ 1 := by
    have h1 := mul_le_mul_iff_right₀ pos (b := 0) (c := 1+x)
    have h2 := mul_le_mul_iff_right₀ pos (b := 1+x) (c := 2)
    constructor
    · rintro ⟨l,u⟩
      have hj := h1.mp (by linarith)
      have := h2.mp (by linarith)
      constructor <;> linarith
    · rintro ⟨l,u⟩
      have hj := h1.mpr (by linarith)
      have := h2.mpr (by linarith)
      constructor <;> linarith
  have image : J '' regularPolygon 4 = square (√2) := by
    rw [four_shape.1]
    ext x
    obtain ⟨p,rfl⟩ := J.surjective x
    rw [J.injective.mem_set_image]
    change (-1 ≤ p 0+p 1 ∧ p 0+p 1 ≤ 1 ∧ -1 ≤ p 0-p 1 ∧ p 0-p 1 ≤ 1) ↔
      0 ≤ r*(1+p 0+p 1)/2 ∧ r*(1+p 0+p 1)/2 ≤ r ∧
      0 ≤ r*(1+p 0-p 1)/2 ∧ r*(1+p 0-p 1)/2 ≤ r
    have pair (a b c d : Prop) : (a ∧ b ∧ c ∧ d) ↔ ((a ∧ b) ∧ (c ∧ d)) := and_assoc.symm
    rw [pair,pair _ _ (_ ≤ _) _,add_assoc 1,add_sub_assoc 1,clip,clip]
  refine ⟨fun _ => regularPolygon 4,fun _ => J,fun _ => four_piece,Set.iUnion_const _,?_,(Set.iUnion_const _).trans image,?_⟩
  all_goals intro i j h; exact (h (Subsingleton.elim _ _)).elim

theorem four_exact : a 4 = 1 := by
  let S := {k : ℕ | ∃ s : ℝ, 0<s ∧ DissectsInto (regularPolygon 4) (square s) k}
  have known : 1 ∈ S := ⟨√2,by positivity,four_dissection⟩
  change sInf S = 1
  obtain ⟨s,_,h⟩ := Nat.sInf_mem (show S.Nonempty from ⟨1,known⟩)
  exact Nat.le_antisymm (Nat.sInf_le known) (positive_pieces (by decide) h)

theorem three_vertices :
    vertex 3 0 = !₂[(1:ℝ),0] ∧
    vertex 3 1 = !₂[(-1/2:ℝ),Real.sqrt 3/2] ∧
    vertex 3 2 = !₂[(-1/2:ℝ),-(Real.sqrt 3/2)] := by
  have hc : Real.cos (2 * Real.pi / 3) = -1/2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]; ring
  have hs : Real.sin (2 * Real.pi / 3) = Real.sqrt 3/2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  norm_num [vertex, show 2 * Real.pi * 2 / 3 = 2 * Real.pi - 2 * Real.pi / 3 by ring,
    Real.sin_two_pi_sub, Real.cos_two_pi_sub, hc, hs]

theorem square_convex (s : ℝ) : Convex ℝ (square s) := by
  have H (i : Fin 2) : IsLinearMap ℝ (fun x : P => x i) :=
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  exact (convex_halfSpace_ge (H 0) 0).inter ((convex_halfSpace_le (H 0) s).inter
    ((convex_halfSpace_ge (H 1) 0).inter (convex_halfSpace_le (H 1) s)))

theorem square_triangles {s : ℝ} (hs : 0 < s) :
    let a : Fin 3 → P := ![!₂[0,0],!₂[s,0],!₂[0,s]]
    let b : Fin 3 → P := ![!₂[s,s],!₂[s,0],!₂[0,s]]
    square s = convexHull ℝ (range a) ∪ convexHull ℝ (range b) := by
  intro a b
  apply Subset.antisymm
  · intro p hp
    obtain ⟨hx,hxs,hy,hys⟩ := hp
    rcases le_total (p 0+p 1) s with h|h
    · left
      apply mem_convexHull_of_exists_fintype ![(s-p 0-p 1)/s,p 0/s,p 1/s] a
      · intro i; fin_cases i <;> norm_num only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> apply div_nonneg _ hs.le <;> linarith
      · simp [Fin.sum_univ_succ]; field_simp; ring
      · exact fun i => mem_range_self i
      · ext i; fin_cases i <;> simp [Fin.sum_univ_succ,a] <;> field_simp
    · right
      apply mem_convexHull_of_exists_fintype ![(p 0+p 1-s)/s,(s-p 1)/s,(s-p 0)/s] b
      · intro i; fin_cases i <;> norm_num only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> apply div_nonneg _ hs.le <;> linarith
      · simp [Fin.sum_univ_succ]; field_simp; ring
      · exact fun i => mem_range_self i
      · ext i; fin_cases i <;> simp [Fin.sum_univ_succ,b] <;> field_simp <;> ring
  · apply union_subset <;> apply convexHull_min _ (square_convex s) <;>
      rintro _ ⟨i,rfl⟩ <;> fin_cases i <;> simp [a,b,square,hs.le]

theorem image_piece {A : Set P} (g : P ≃ᵢ P) (h : IsPolygonalPiece A) :
    IsPolygonalPiece (g '' A) := by
  obtain ⟨⟨T,ht⟩,hr,hi,hc⟩ := h
  have int : interior (g '' A) = g '' interior A := (g.toHomeomorph.image_interior _).symm
  refine ⟨?_,?_,?_,?_⟩
  · let f := g.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap
    refine ⟨T.image (fun t => g ∘ t), ?_⟩
    rw [ht, image_iUnion]
    simp only [image_iUnion]
    have eq (t : Fin 3 → P) : g '' convexHull ℝ (range t) = convexHull ℝ (range (g ∘ t)) := by
      rw [range_comp]
      exact f.image_convexHull (range t)
    simp only [eq]
    ext x
    constructor
    · intro hx
      obtain ⟨t,ht',hx'⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion₂.mpr ⟨g ∘ t,Finset.mem_image.mpr ⟨t,ht',rfl⟩,hx'⟩
    · intro hx
      obtain ⟨u,hu,hx'⟩ := mem_iUnion₂.mp hx
      obtain ⟨t,ht',rfl⟩ := Finset.mem_image.mp hu
      exact mem_iUnion₂.mpr ⟨t,ht',hx'⟩
  · rw [int]
    exact (g.toHomeomorph.image_closure _).symm.trans (congrArg (fun S => g '' S) hr)
  · rw [int]; exact hi.image _ g.continuous.continuousOn
  · rw [← image_compl_eq g.bijective]
    exact hc.image _ g.continuous.continuousOn

theorem centers_apart {n k : ℕ} {s : ℝ} (hn : 5 ≤ n) (hs : 0 < s)
    (g : Fin k → P ≃ᵢ P)
    (shape : ∃ C : Fin k → Set P, (∀ j, IsPolygonalPiece (C j)) ∧
      (⋃ j,C j)=regularPolygon n ∧
      (Pairwise fun j l => Disjoint (interior (C j)) (interior (C l))) ∧
      (⋃ j,g j '' C j)=square s ∧
      (Pairwise fun j l => Disjoint (interior (g j '' C j)) (interior (g l '' C l)))) :
    ∃ i j, i ≠ j ∧ 0 < Real.sqrt 2*s-2 ∧ Real.sqrt 2*s-2 ≤ dist (g i 0) (g j 0) := by
  obtain ⟨C,hC,hA,hD,hB,hE⟩ := shape
  letI : NeZero n := ⟨by omega⟩
  have side : 2 < s^2 := areaLower hn hs (dissectionVolume (k:=k) ⟨C,g,hC,hA,hD,hB,hE⟩)
  have disk : regularPolygon n ⊆ Metric.closedBall (0:P) 1 := by
    apply convexHull_min _ (convex_closedBall _ _)
    rintro _ ⟨j,rfl⟩; exact (vertex_dist n j).le
  have cover (p : P) (hp : p ∈ square s) : ∃ j, dist p (g j 0) ≤ 1 := by
    rw [← hB] at hp
    obtain ⟨j,z,hz,rfl⟩ := mem_iUnion.mp hp
    refine ⟨j,?_⟩
    rw [(g j).dist_eq]
    exact disk (by rw [← hA]; exact mem_iUnion.mpr ⟨j,hz⟩)
  let a : P := !₂[0,0]
  let b : P := !₂[s,s]
  obtain ⟨i,hi'⟩ := cover a ⟨le_rfl,hs.le,le_rfl,hs.le⟩
  obtain ⟨j,hj'⟩ := cover b ⟨hs.le,le_rfl,hs.le,le_rfl⟩
  have eq : dist a b = Real.sqrt 2 * s := by
    apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
    rw [dist_sq,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
    change (0-s)^2+(0-s)^2=2*s^2
    ring
  have pos : 0 < Real.sqrt 2*s-2 := by
    have e : (Real.sqrt 2*s)^2 = 2*s^2 := by
      rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    nlinarith [show 0 ≤ Real.sqrt 2*s by positivity]
  have sep : Real.sqrt 2*s-2 ≤ dist (g i 0) (g j 0) := by
    linarith [dist_triangle a (g i 0) b, dist_triangle_right (g i 0) b (g j 0)]
  refine ⟨i,j,?_,pos,sep⟩
  rintro rfl
  rw [dist_self] at sep
  exact (not_lt_of_ge sep) pos


/- Exact four-piece upper bound for the equilateral triangle.
Coordinates adapted to the dissection in Dudeney, The Canterbury Puzzles,
problem 26. Finite half-plane tests certify both cut trees. -/
namespace Dudeney

/-- A compact convex planar set with a point has connected complement.
Two separating half-planes can be joined on a sufficiently large circle. -/
theorem exterior_connected {S : Set P} (cv : Convex ℝ S) (hc : IsCompact S)
    (ne : S.Nonempty) : IsConnected Sᶜ := by
  obtain ⟨o,ho⟩ := ne
  have rank : 1 < Module.rank ℝ P :=
    Module.one_lt_rank_of_one_lt_finrank (by simp [P])
  have circle (r : ℝ) (hr : 0 < r) (sub : S ⊆ Metric.ball o r) :
      IsConnected (Metric.sphere o r) ∧ Metric.sphere o r ⊆ Sᶜ := by
    refine ⟨isConnected_sphere rank o hr.le,?_⟩
    intro x hx hxs
    exact (Metric.mem_ball.mp (sub hxs)).ne (Metric.mem_sphere.mp hx)
  constructor
  · obtain ⟨r,hr,sub⟩ := hc.isBounded.subset_ball_lt 0 o
    obtain ⟨c,d⟩ := circle r hr sub
    exact c.nonempty.mono d
  apply isPreconnected_of_forall_pair
  intro x hx y hy
  obtain ⟨r,hr,sub⟩ := hc.isBounded.subset_ball_lt (max (dist x o) (dist y o)) o
  have xr := (le_max_left _ _).trans_lt hr
  have yr := (le_max_right _ _).trans_lt hr
  have rp : 0 < r := dist_nonneg.trans_lt xr
  obtain ⟨cs,ds⟩ := circle r rp sub
  have arm (z : P) (hz : z ∉ S) (zr : dist z o < r) :
      ∃ U : Set P, z ∈ U ∧ U ⊆ Sᶜ ∧ IsConnected U ∧ (U ∩ Metric.sphere o r).Nonempty := by
    obtain ⟨f,w,hs,hz'⟩ := geometric_hahn_banach_closed_point cv hc.isClosed hz
    let U := {p : P | w < f p}
    have inside : z ∈ U := hz'
    have lin : IsLinearMap ℝ f := ⟨fun x y => map_add f x y,fun t x => map_smul f t x⟩
    have hcv : Convex ℝ U := convex_halfSpace_gt lin w
    refine ⟨U,inside,fun p hp hps => (hs p hps).not_ge (le_of_lt (show w < f p from hp)),
      hcv.isConnected ⟨z,inside⟩,?_⟩
    have d : 0 < dist z o := dist_pos.mpr (by rintro rfl; exact hz ho)
    let t := r/dist z o
    have ht : 1 ≤ t := (one_le_div d).mpr zr.le
    refine ⟨o + t • (z-o),?_,?_⟩
    · change w < f (o + t • (z-o))
      rw [map_add,map_smul,map_sub,smul_eq_mul]
      linarith only [hz',mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr ((hs o ho).trans hz').le)]
    · rw [Metric.mem_sphere,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg (by linarith : 0 ≤ t), ← dist_eq_norm]
      exact div_mul_cancel₀ _ d.ne'
  obtain ⟨U,xu,su,cu,hu⟩ := arm x hx xr
  obtain ⟨W,yw,sw,cw,hw⟩ := arm y hy yr
  refine ⟨(U ∪ Metric.sphere o r) ∪ W,union_subset (union_subset su ds) sw,
    Or.inl (Or.inl xu),Or.inr yw,?_⟩
  apply IsConnected.isPreconnected
  apply IsConnected.union _ (IsConnected.union hu cu cs) cw
  obtain ⟨z,zw,zc⟩ := hw
  exact ⟨z,Or.inr zc,zw⟩

/-- All nondegenerate finite convex hulls meet the exact piece convention.
Enumerate triangles via the minimal affine-independent subsets. -/
theorem finite_hull_piece (V : Finset P)
    (hi : (interior (convexHull ℝ (V:Set P))).Nonempty) :
    IsPolygonalPiece (convexHull ℝ (V:Set P)) := by
  have cp := V.finite_toSet.isCompact_convexHull ℝ
  have cv := convex_convexHull ℝ (V:Set P)
  refine ⟨?_,(cv.closure_interior_eq_closure_of_nonempty_interior hi).trans cp.isClosed.closure_eq,
    cv.interior.isConnected hi,exterior_connected cv cp (hi.mono interior_subset)⟩
  let code (t : Fin 3 → V) : Fin 3 → P := fun i => (t i).val
  refine ⟨Finset.univ.image code,Subset.antisymm ?_ ?_⟩
  · intro x hx
    let A := Caratheodory.minCardFinsetOfMemConvexHull hx
    have sub : (A:Set P) ⊆ (V:Set P) := Caratheodory.minCardFinsetOfMemConvexHull_subseteq hx
    have small : Fintype.card A ≤ Fintype.card (Fin 3) := by
      have ind := Caratheodory.affineIndependent_minCardFinsetOfMemConvexHull hx
      refine ind.card_le_finrank_succ.trans ?_
      apply (Nat.add_le_add_right (Submodule.finrank_le _) 1).trans
      simp [P]
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le small
    obtain ⟨a,ha⟩ := Caratheodory.minCardFinsetOfMemConvexHull_nonempty hx
    let : Nonempty A := ⟨⟨a,ha⟩⟩
    let t (j : Fin 3) : V := ⟨(Function.invFun e j).val, sub (Function.invFun e j).property⟩
    refine mem_iUnion₂.mpr ⟨code t,Finset.mem_image.mpr ⟨t,Finset.mem_univ _,rfl⟩,?_⟩
    apply convexHull_mono _ (Caratheodory.mem_minCardFinsetOfMemConvexHull hx)
    intro z hz
    obtain ⟨j,hj⟩ := Function.invFun_surjective e.injective (⟨z,hz⟩ : A)
    exact ⟨j,congrArg Subtype.val hj⟩
  · intro x hx
    obtain ⟨u,hu,hx'⟩ := mem_iUnion₂.mp hx
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hu
    apply convexHull_mono _ hx'
    rintro _ ⟨i,rfl⟩
    exact (t i).property

theorem turn_cont :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    ∀ (a b : P),
    Continuous (turn a b) := by
  intro turn a b
  unfold turn
  fun_prop

theorem turn_combo :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    ∀ (a b p q : P) (r t : ℝ) (_e : r+t=1),
    turn a b (r • p + t • q) = r*turn a b p + t*turn a b q := by
  intro turn a b p q r t e
  simp only [turn,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  rw [show r=1-t by linarith]; ring

theorem turn_hull :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    ∀ {S : Set P} {a b : P} (_h : ∀ p ∈ S, 0 ≤ turn a b p),
    ∀ p ∈ convexHull ℝ S, 0 ≤ turn a b p := by
  intro turn S a b h
  have cv : Convex ℝ {p | 0 ≤ turn a b p} := by
    intro x hx y hy r t hr ht e
    change 0 ≤ turn a b (r • x+t • y)
    have co : turn a b (r • x+t • y) = r*turn a b x + t*turn a b y := turn_combo a b x y r t e
    rw [co]
    exact add_nonneg (mul_nonneg hr hx) (mul_nonneg ht hy)
  exact fun _ hp => convexHull_min (fun p hx => h p hx) cv hp

theorem turn_reverse :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    ∀ (a b p : P),
    turn b a p = -turn a b p := by
  intro turn a b p
  unfold turn; ring

/-- Two supporting lines bound the whole zero slice by their contacts. -/
theorem between_contacts :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    ∀ (a b c d u v z : P)
    (_u0 : turn a b u = 0) (_v0 : turn c d v = 0)
    (_uv : 0 < turn a b v) (_vu : 0 < turn c d u)
    (_zu : 0 ≤ turn a b z) (_zv : 0 ≤ turn c d z) (_col : turn u v z = 0),
    z ∈ segment ℝ u v := by
  intro turn a b c d u v z u0 v0 uv vu zu zv col
  let t := turn a b z / turn a b v
  have eq : (1-t) • u + t • v = z := by
    ext i
    simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    have id : (turn a b v-turn a b u)*(z i-u i) - (turn a b z-turn a b u)*(v i-u i) =
        -(b i-a i)*turn u v z := by fin_cases i <;> simp [turn] <;> ring
    rw [u0,col] at id
    unfold t
    field_simp
    linarith only [id]
  have low : 0 ≤ t := div_nonneg zu uv.le
  have high : 0 ≤ 1-t := by
    have co : turn c d ((1-t) • u + t • v) = (1-t)*turn c d u + t*turn c d v :=
      turn_combo c d u v (1-t) t (by ring)
    rw [← eq,co,v0,mul_zero,add_zero] at zv
    exact nonneg_of_mul_nonneg_left zv vu
  exact ⟨_,_,high,low,by ring,eq⟩

theorem polygon_cut :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    ∀ (X Y : Set P) (u v a b c d : P)
    (_ux : u ∈ X) (_uy : u ∈ Y) (_vx : v ∈ X) (_vy : v ∈ Y)
    (_xp : ∀ p ∈ X, 0 ≤ turn u v p) (_yn : ∀ p ∈ Y, 0 ≤ turn v u p)
    (_sx : ∀ p ∈ X ∪ Y, 0 ≤ turn a b p) (_sy : ∀ p ∈ X ∪ Y, 0 ≤ turn c d p)
    (_u0 : turn a b u = 0) (_v0 : turn c d v = 0)
    (_uv : 0 < turn a b v) (_vu : 0 < turn c d u),
    convexHull ℝ (X ∪ Y) = convexHull ℝ X ∪ convexHull ℝ Y := by
  intro turn X Y u v a b c d ux uy vx vy xp yn sx sy u0 v0 uv vu
  apply Subset.antisymm _ (union_subset (convexHull_mono subset_union_left)
    (convexHull_mono subset_union_right))
  intro p hp
  rw [convexHull_union ⟨u,ux⟩ ⟨u,uy⟩] at hp
  obtain ⟨x,hx,y,hy,hp⟩ := mem_convexJoin.mp hp
  have a1 := turn_hull xp x hx
  have a2 := turn_hull yn y hy
  rw [turn_reverse] at a2
  have con := (convex_segment (𝕜:=ℝ) x y).isPreconnected
  obtain ⟨z,hz,h0⟩ := con.intermediate_value (right_mem_segment ℝ x y)
    (left_mem_segment ℝ x y) (turn_cont u v).continuousOn
    (show (0:ℝ) ∈ Icc (turn u v y) (turn u v x) from ⟨by linarith,a1⟩)
  have both : z ∈ convexHull ℝ (X ∪ Y) := by
    rw [convexHull_union ⟨u,ux⟩ ⟨u,uy⟩]
    exact mem_convexJoin.mpr ⟨x,hx,y,hy,hz⟩
  have seg := between_contacts a b c d u v z u0 v0 uv vu (turn_hull sx _ both) (turn_hull sy _ both) h0
  have zx := segment_subset_convexHull (𝕜:=ℝ) ux vx seg
  have zy := segment_subset_convexHull (𝕜:=ℝ) uy vy seg
  have on : z ∈ range (AffineMap.lineMap x y : ℝ → P) := by
    rw [segment_eq_image_lineMap] at hz
    exact image_subset_range _ _ hz
  suffices segment ℝ x y ⊆ convexHull ℝ X ∪ convexHull ℝ Y from this hp
  rw [← insert_endpoints_openSegment,insert_subset_iff,insert_subset_iff]
  refine ⟨Or.inl hx,Or.inr hy,?_⟩
  refine (openSegment_subset_union x y on).trans (insert_subset (Or.inl zx) (union_subset_union ?_ ?_))
  · exact (openSegment_subset_segment _ _ _).trans ((convex_convexHull ℝ X).segment_subset hx zx)
  · exact (openSegment_subset_segment _ _ _).trans ((convex_convexHull ℝ Y).segment_subset zy hy)

theorem hull_separation :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    ∀ (X Y : Set P) (u v w : P) (_off : 0 < turn u v w)
    (_xp : ∀ p ∈ X, 0 ≤ turn u v p) (_yn : ∀ p ∈ Y, 0 ≤ turn v u p),
    Disjoint (interior (convexHull ℝ X)) (interior (convexHull ℝ Y)) := by
  intro turn X Y u v w off xp yn
  refine Set.disjoint_left.mpr ?_
  intro p hx hy
  let f (t : ℝ) := (1-t) • p + t • w
  have cf : Continuous f := by unfold f; fun_prop
  have lim : Tendsto f (𝓝[>] 0) (𝓝 p) := by
    simpa [f] using (cf.continuousWithinAt (s:=Ioi 0) (x:=0)).tendsto
  have hh : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo 0 1 := Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨t,⟨ht,_⟩,hp,hq⟩ := (hh.and ((lim.eventually (mem_interior_iff_mem_nhds.mp hx)).and
    (lim.eventually (mem_interior_iff_mem_nhds.mp hy)))).exists
  have h := turn_hull yn _ hq
  have eq : turn u v p = 0 := by
    have q := turn_hull yn _ (interior_subset hy)
    rw [turn_reverse] at q
    linarith only [q,turn_hull xp _ (interior_subset hx)]
  unfold f at h
  rw [turn_reverse,turn_combo _ _ _ _ _ _ (by ring)] at h
  change 0 ≤ -((1-t)*turn u v p + t*turn u v w) at h
  rw [eq] at h
  linarith only [h,mul_pos ht off]

theorem positive_hull :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    ∀ {X : Set P} {a b c : P} (_ha : a ∈ X) (_hb : b ∈ X) (_hc : c ∈ X)
    (_pos : 0 < turn a b c),
    (interior (convexHull ℝ X)).Nonempty := by
  intro turn X a b c ha hb hc pos
  let T := {p : P | 0 < turn a b p ∧ 0 < turn b c p ∧ 0 < turn c a p}
  have op : IsOpen T := (isOpen_lt continuous_const (turn_cont a b)).inter
    ((isOpen_lt continuous_const (turn_cont b c)).inter (isOpen_lt continuous_const (turn_cont c a)))
  let p := (1/3:ℝ) • a + (1/3:ℝ) • b + (1/3:ℝ) • c
  have pm : p ∈ T := by
    change 0 < turn a b p ∧ 0 < turn b c p ∧ 0 < turn c a p
    simp only [p,turn,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] at pos ⊢
    exact ⟨by linarith only [pos],by linarith only [pos],by linarith only [pos]⟩
  refine ⟨p,interior_maximal ?_ op pm⟩
  rintro z ⟨ab,bc,ca⟩
  let q := turn a b c
  have qp : 0 < q := pos
  apply mem_convexHull_of_exists_fintype ![turn b c z/q,turn c a z/q,turn a b z/q] ![a,b,c]
  · intro j; fin_cases j <;> simp <;> apply div_nonneg _ qp.le <;> linarith
  · simp [Fin.sum_univ_succ]; field_simp; unfold q turn; ring
  · intro j; fin_cases j <;> simp [ha,hb,hc]
  · ext j; fin_cases j <;> simp [Fin.sum_univ_succ] <;> field_simp <;> unfold q turn <;> ring

theorem finite_piece_set (X : Set P) (h : X.Finite) (hi : (interior (convexHull ℝ X)).Nonempty) :
    IsPolygonalPiece (convexHull ℝ X) := by
  have H := finite_hull_piece h.toFinset
  rw [h.coe_toFinset] at H
  exact H hi

theorem inside_triangle :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    ∀ {a b c z : P} (_pos : 0 < turn a b c)
    (_ab : 0 ≤ turn a b z) (_bc : 0 ≤ turn b c z) (_ca : 0 ≤ turn c a z),
    z ∈ convexHull ℝ ({a,b,c}:Set P) := by
  intro turn a b c z pos ab bc ca
  let q := turn a b c
  have qp : 0 < q := pos
  apply mem_convexHull_of_exists_fintype ![turn b c z/q,turn c a z/q,turn a b z/q] ![a,b,c]
  · intro j; fin_cases j <;> simp <;> apply div_nonneg _ qp.le <;> linarith
  · simp [Fin.sum_univ_succ]; field_simp; unfold q turn; ring
  · intro j; fin_cases j <;> simp
  · ext j; fin_cases j <;> simp [Fin.sum_univ_succ] <;> field_simp <;> unfold q turn <;> ring

theorem turn_scale :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    ∀ (s x y u v p q : ℝ),
    turn !₂[s*x,s*y] !₂[s*u,s*v] !₂[s*p,s*q] = s^2*((u-x)*(q-y)-(v-y)*(p-x)) := by
  intro turn s x y u v p q
  simp [turn]; ring

theorem hull_split_cover (Z X Y : Set P) (h : Z ⊆ X ∪ Y)
    (cut : convexHull ℝ (X ∪ Y) = convexHull ℝ X ∪ convexHull ℝ Y) :
    convexHull ℝ Z ⊆ convexHull ℝ X ∪ convexHull ℝ Y :=
  (convexHull_mono h).trans cut.subset

theorem corners_in :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let pL (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pI (s _w:ℝ):P:=!₂[s*(1),s*(0)]
    let pR (s _w:ℝ):P:=!₂[s*(1),s*(1)]
    let pT (s _w:ℝ):P:=!₂[s*(0),s*(1)]
    ∀ (s w : ℝ) (_hs : 0 < s) {z : P}
    (_a : 0 ≤ turn (pL s w) (pI s w) z) (_b : 0 ≤ turn (pI s w) (pR s w) z)
    (_c : 0 ≤ turn (pR s w) (pT s w) z) (_d : 0 ≤ turn (pT s w) (pL s w) z),
    z ∈ square s := by
  intro turn pL pI pR pT s w hs z a b c d
  simp [pL,pI,pR,pT,turn] at a b c d
  change 0 ≤ z 0 ∧ z 0 ≤ s ∧ 0 ≤ z 1 ∧ z 1 ≤ s
  exact ⟨by nlinarith,by nlinarith,by nlinarith,by nlinarith⟩

theorem detJEA :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pA (s w:ℝ):P:=!₂[s*(-(w/2 + (3*w^2+3/4)/4)),s*(1-(1/4 + (3*w^2+3/4)*w/2))]
    let pE (s w:ℝ):P:=!₂[s*(w),s*(0)]
    let pJ (s w:ℝ):P:=!₂[s*(w-1),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pJ s w) (pE s w) (pA s w) := by
  intro turn rootOK pA pE pJ s w hs hw
  unfold pJ pE pA
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detJEB :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pB (s w:ℝ):P:=!₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pE (s w:ℝ):P:=!₂[s*(w),s*(0)]
    let pJ (s w:ℝ):P:=!₂[s*(w-1),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pJ s w) (pE s w) (pB s w) := by
  intro turn rootOK pB pE pJ s w hs hw
  unfold pJ pE pB
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detEJC :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pC (s w:ℝ):P:=!₂[s*(2*w-(w/2 + (3*w^2+3/4)/4)),s*(-(1/4 + (3*w^2+3/4)*w/2))]
    let pE (s w:ℝ):P:=!₂[s*(w),s*(0)]
    let pJ (s w:ℝ):P:=!₂[s*(w-1),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pE s w) (pJ s w) (pC s w) := by
  intro turn rootOK pC pE pJ s w hs hw
  unfold pE pJ pC
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detACJ :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pA (s w:ℝ):P:=!₂[s*(-(w/2 + (3*w^2+3/4)/4)),s*(1-(1/4 + (3*w^2+3/4)*w/2))]
    let pC (s w:ℝ):P:=!₂[s*(2*w-(w/2 + (3*w^2+3/4)/4)),s*(-(1/4 + (3*w^2+3/4)*w/2))]
    let pJ (s w:ℝ):P:=!₂[s*(w-1),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    turn (pA s w) (pC s w) (pJ s w) = 0 := by
  intro turn rootOK pA pC pJ s w hs hw
  unfold pA pC pJ
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  rw [mul_eq_zero]; right
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detACE :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pA (s w:ℝ):P:=!₂[s*(-(w/2 + (3*w^2+3/4)/4)),s*(1-(1/4 + (3*w^2+3/4)*w/2))]
    let pC (s w:ℝ):P:=!₂[s*(2*w-(w/2 + (3*w^2+3/4)/4)),s*(-(1/4 + (3*w^2+3/4)*w/2))]
    let pE (s w:ℝ):P:=!₂[s*(w),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pA s w) (pC s w) (pE s w) := by
  intro turn rootOK pA pC pE s w hs hw
  unfold pA pC pE
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detACB :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pA (s w:ℝ):P:=!₂[s*(-(w/2 + (3*w^2+3/4)/4)),s*(1-(1/4 + (3*w^2+3/4)*w/2))]
    let pB (s w:ℝ):P:=!₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pC (s w:ℝ):P:=!₂[s*(2*w-(w/2 + (3*w^2+3/4)/4)),s*(-(1/4 + (3*w^2+3/4)*w/2))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pA s w) (pC s w) (pB s w) := by
  intro turn rootOK pA pB pC s w hs hw
  unfold pA pC pB
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detCBA :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pA (s w:ℝ):P:=!₂[s*(-(w/2 + (3*w^2+3/4)/4)),s*(1-(1/4 + (3*w^2+3/4)*w/2))]
    let pB (s w:ℝ):P:=!₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pC (s w:ℝ):P:=!₂[s*(2*w-(w/2 + (3*w^2+3/4)/4)),s*(-(1/4 + (3*w^2+3/4)*w/2))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pC s w) (pB s w) (pA s w) := by
  intro turn rootOK pA pB pC s w hs hw
  unfold pC pB pA
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detCBJ :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pB (s w:ℝ):P:=!₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pC (s w:ℝ):P:=!₂[s*(2*w-(w/2 + (3*w^2+3/4)/4)),s*(-(1/4 + (3*w^2+3/4)*w/2))]
    let pJ (s w:ℝ):P:=!₂[s*(w-1),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pC s w) (pB s w) (pJ s w) := by
  intro turn rootOK pB pC pJ s w hs hw
  unfold pC pB pJ
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detCBE :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pB (s w:ℝ):P:=!₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pC (s w:ℝ):P:=!₂[s*(2*w-(w/2 + (3*w^2+3/4)/4)),s*(-(1/4 + (3*w^2+3/4)*w/2))]
    let pE (s w:ℝ):P:=!₂[s*(w),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    turn (pC s w) (pB s w) (pE s w) = 0 := by
  intro turn rootOK pB pC pE s w hs hw
  unfold pC pB pE
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  rw [mul_eq_zero]; right
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detLDA :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pA (s w:ℝ):P:=!₂[s*(-(w/2 + (3*w^2+3/4)/4)),s*(1-(1/4 + (3*w^2+3/4)*w/2))]
    let pD (s _w:ℝ):P:=!₂[s*(0),s*(1/2)]
    let pL (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pL s w) (pD s w) (pA s w) := by
  intro turn rootOK pA pD pL s w hs hw
  unfold pL pD pA
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detLDJ :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pD (s _w:ℝ):P:=!₂[s*(0),s*(1/2)]
    let pJ (s w:ℝ):P:=!₂[s*(w-1),s*(0)]
    let pL (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pL s w) (pD s w) (pJ s w) := by
  intro turn rootOK pD pJ pL s w hs hw
  unfold pL pD pJ
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detDLE :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pD (s _w:ℝ):P:=!₂[s*(0),s*(1/2)]
    let pE (s w:ℝ):P:=!₂[s*(w),s*(0)]
    let pL (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pD s w) (pL s w) (pE s w) := by
  intro turn rootOK pD pE pL s w hs hw
  unfold pD pL pE
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detDLB :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pB (s w:ℝ):P:=!₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pD (s _w:ℝ):P:=!₂[s*(0),s*(1/2)]
    let pL (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pD s w) (pL s w) (pB s w) := by
  intro turn rootOK pB pD pL s w hs hw
  unfold pD pL pB
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detJEL :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pE (s w:ℝ):P:=!₂[s*(w),s*(0)]
    let pJ (s w:ℝ):P:=!₂[s*(w-1),s*(0)]
    let pL (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    turn (pJ s w) (pE s w) (pL s w) = 0 := by
  intro turn rootOK pE pJ pL s w hs hw
  unfold pJ pE pL
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  rw [mul_eq_zero]; right
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detJED :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pD (s _w:ℝ):P:=!₂[s*(0),s*(1/2)]
    let pE (s w:ℝ):P:=!₂[s*(w),s*(0)]
    let pJ (s w:ℝ):P:=!₂[s*(w-1),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pJ s w) (pE s w) (pD s w) := by
  intro turn rootOK pD pE pJ s w hs hw
  unfold pJ pE pD
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detBAJ :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pA (s w:ℝ):P:=!₂[s*(-(w/2 + (3*w^2+3/4)/4)),s*(1-(1/4 + (3*w^2+3/4)*w/2))]
    let pB (s w:ℝ):P:=!₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pJ (s w:ℝ):P:=!₂[s*(w-1),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pB s w) (pA s w) (pJ s w) := by
  intro turn rootOK pA pB pJ s w hs hw
  unfold pB pA pJ
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detBAL :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pA (s w:ℝ):P:=!₂[s*(-(w/2 + (3*w^2+3/4)/4)),s*(1-(1/4 + (3*w^2+3/4)*w/2))]
    let pB (s w:ℝ):P:=!₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pL (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pB s w) (pA s w) (pL s w) := by
  intro turn rootOK pA pB pL s w hs hw
  unfold pB pA pL
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detBAD :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pA (s w:ℝ):P:=!₂[s*(-(w/2 + (3*w^2+3/4)/4)),s*(1-(1/4 + (3*w^2+3/4)*w/2))]
    let pB (s w:ℝ):P:=!₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pD (s _w:ℝ):P:=!₂[s*(0),s*(1/2)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    turn (pB s w) (pA s w) (pD s w) = 0 := by
  intro turn rootOK pA pB pD s w hs hw
  unfold pB pA pD
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  rw [mul_eq_zero]; right
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detBAE :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pA (s w:ℝ):P:=!₂[s*(-(w/2 + (3*w^2+3/4)/4)),s*(1-(1/4 + (3*w^2+3/4)*w/2))]
    let pB (s w:ℝ):P:=!₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pE (s w:ℝ):P:=!₂[s*(w),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pB s w) (pA s w) (pE s w) := by
  intro turn rootOK pA pB pE s w hs hw
  unfold pB pA pE
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detKMJ :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pJ (s w:ℝ):P:=!₂[s*(w-1),s*(0)]
    let pK (s w:ℝ):P:=!₂[s*(2*w-1),s*(-1/2)]
    let pM (s w:ℝ):P:=!₂[s*(2*w-1),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pK s w) (pM s w) (pJ s w) := by
  intro turn rootOK pJ pK pM s w hs hw
  unfold pK pM pJ
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detMKC :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pC (s w:ℝ):P:=!₂[s*(2*w-(w/2 + (3*w^2+3/4)/4)),s*(-(1/4 + (3*w^2+3/4)*w/2))]
    let pK (s w:ℝ):P:=!₂[s*(2*w-1),s*(-1/2)]
    let pM (s w:ℝ):P:=!₂[s*(2*w-1),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pM s w) (pK s w) (pC s w) := by
  intro turn rootOK pC pK pM s w hs hw
  unfold pM pK pC
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detMKE :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pE (s w:ℝ):P:=!₂[s*(w),s*(0)]
    let pK (s w:ℝ):P:=!₂[s*(2*w-1),s*(-1/2)]
    let pM (s w:ℝ):P:=!₂[s*(2*w-1),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pM s w) (pK s w) (pE s w) := by
  intro turn rootOK pE pK pM s w hs hw
  unfold pM pK pE
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detJCK :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pC (s w:ℝ):P:=!₂[s*(2*w-(w/2 + (3*w^2+3/4)/4)),s*(-(1/4 + (3*w^2+3/4)*w/2))]
    let pJ (s w:ℝ):P:=!₂[s*(w-1),s*(0)]
    let pK (s w:ℝ):P:=!₂[s*(2*w-1),s*(-1/2)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    turn (pJ s w) (pC s w) (pK s w) = 0 := by
  intro turn rootOK pC pJ pK s w hs hw
  unfold pJ pC pK
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  rw [mul_eq_zero]; right
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detJCM :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pC (s w:ℝ):P:=!₂[s*(2*w-(w/2 + (3*w^2+3/4)/4)),s*(-(1/4 + (3*w^2+3/4)*w/2))]
    let pJ (s w:ℝ):P:=!₂[s*(w-1),s*(0)]
    let pM (s w:ℝ):P:=!₂[s*(2*w-1),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pJ s w) (pC s w) (pM s w) := by
  intro turn rootOK pC pJ pM s w hs hw
  unfold pJ pC pM
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detJCE :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pC (s w:ℝ):P:=!₂[s*(2*w-(w/2 + (3*w^2+3/4)/4)),s*(-(1/4 + (3*w^2+3/4)*w/2))]
    let pE (s w:ℝ):P:=!₂[s*(w),s*(0)]
    let pJ (s w:ℝ):P:=!₂[s*(w-1),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pJ s w) (pC s w) (pE s w) := by
  intro turn rootOK pC pE pJ s w hs hw
  unfold pJ pC pE
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detEJK :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pE (s w:ℝ):P:=!₂[s*(w),s*(0)]
    let pJ (s w:ℝ):P:=!₂[s*(w-1),s*(0)]
    let pK (s w:ℝ):P:=!₂[s*(2*w-1),s*(-1/2)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pE s w) (pJ s w) (pK s w) := by
  intro turn rootOK pE pJ pK s w hs hw
  unfold pE pJ pK
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detEJM :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pE (s w:ℝ):P:=!₂[s*(w),s*(0)]
    let pJ (s w:ℝ):P:=!₂[s*(w-1),s*(0)]
    let pM (s w:ℝ):P:=!₂[s*(2*w-1),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    turn (pE s w) (pJ s w) (pM s w) = 0 := by
  intro turn rootOK pE pJ pM s w hs hw
  unfold pE pJ pM
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  rw [mul_eq_zero]; right
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detGFL :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pL (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pF (s w:ℝ):P:=!₂[s*(1-w),s*(1)]
    let pG (s _w:ℝ):P:=!₂[s*(1),s*(1/2)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pG s w) (pF s w) (pL s w) := by
  intro turn rootOK pL pF pG s w hs hw
  unfold pG pF pL
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detGFI :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pI (s _w:ℝ):P:=!₂[s*(1),s*(0)]
    let pF (s w:ℝ):P:=!₂[s*(1-w),s*(1)]
    let pG (s _w:ℝ):P:=!₂[s*(1),s*(1/2)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pG s w) (pF s w) (pI s w) := by
  intro turn rootOK pI pF pG s w hs hw
  unfold pG pF pI
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detGFT :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pT (s _w:ℝ):P:=!₂[s*(0),s*(1)]
    let pF (s w:ℝ):P:=!₂[s*(1-w),s*(1)]
    let pG (s _w:ℝ):P:=!₂[s*(1),s*(1/2)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pG s w) (pF s w) (pT s w) := by
  intro turn rootOK pT pF pG s w hs hw
  unfold pG pF pT
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detFGR :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pR (s _w:ℝ):P:=!₂[s*(1),s*(1)]
    let pF (s w:ℝ):P:=!₂[s*(1-w),s*(1)]
    let pG (s _w:ℝ):P:=!₂[s*(1),s*(1/2)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pF s w) (pG s w) (pR s w) := by
  intro turn rootOK pR pF pG s w hs hw
  unfold pF pG pR
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detIRL :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pL (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pI (s _w:ℝ):P:=!₂[s*(1),s*(0)]
    let pR (s _w:ℝ):P:=!₂[s*(1),s*(1)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pI s w) (pR s w) (pL s w) := by
  intro turn rootOK pL pI pR s w hs hw
  unfold pI pR pL
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detIRG :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pI (s _w:ℝ):P:=!₂[s*(1),s*(0)]
    let pR (s _w:ℝ):P:=!₂[s*(1),s*(1)]
    let pG (s _w:ℝ):P:=!₂[s*(1),s*(1/2)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    turn (pI s w) (pR s w) (pG s w) = 0 := by
  intro turn rootOK pI pR pG s w hs hw
  unfold pI pR pG
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  rw [mul_eq_zero]; right
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detIRF :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pI (s _w:ℝ):P:=!₂[s*(1),s*(0)]
    let pR (s _w:ℝ):P:=!₂[s*(1),s*(1)]
    let pF (s w:ℝ):P:=!₂[s*(1-w),s*(1)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pI s w) (pR s w) (pF s w) := by
  intro turn rootOK pI pR pF s w hs hw
  unfold pI pR pF
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detIRT :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pI (s _w:ℝ):P:=!₂[s*(1),s*(0)]
    let pR (s _w:ℝ):P:=!₂[s*(1),s*(1)]
    let pT (s _w:ℝ):P:=!₂[s*(0),s*(1)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pI s w) (pR s w) (pT s w) := by
  intro turn rootOK pI pR pT s w hs hw
  unfold pI pR pT
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detRTL :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pL (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pR (s _w:ℝ):P:=!₂[s*(1),s*(1)]
    let pT (s _w:ℝ):P:=!₂[s*(0),s*(1)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pR s w) (pT s w) (pL s w) := by
  intro turn rootOK pL pR pT s w hs hw
  unfold pR pT pL
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detRTI :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pI (s _w:ℝ):P:=!₂[s*(1),s*(0)]
    let pR (s _w:ℝ):P:=!₂[s*(1),s*(1)]
    let pT (s _w:ℝ):P:=!₂[s*(0),s*(1)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pR s w) (pT s w) (pI s w) := by
  intro turn rootOK pI pR pT s w hs hw
  unfold pR pT pI
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detRTG :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pR (s _w:ℝ):P:=!₂[s*(1),s*(1)]
    let pT (s _w:ℝ):P:=!₂[s*(0),s*(1)]
    let pG (s _w:ℝ):P:=!₂[s*(1),s*(1/2)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pR s w) (pT s w) (pG s w) := by
  intro turn rootOK pR pT pG s w hs hw
  unfold pR pT pG
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detRTF :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pR (s _w:ℝ):P:=!₂[s*(1),s*(1)]
    let pT (s _w:ℝ):P:=!₂[s*(0),s*(1)]
    let pF (s w:ℝ):P:=!₂[s*(1-w),s*(1)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    turn (pR s w) (pT s w) (pF s w) = 0 := by
  intro turn rootOK pR pT pF s w hs hw
  unfold pR pT pF
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  rw [mul_eq_zero]; right
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detEBL :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pB (s w:ℝ):P:=!₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pE (s w:ℝ):P:=!₂[s*(w),s*(0)]
    let pL (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pE s w) (pB s w) (pL s w) := by
  intro turn rootOK pB pE pL s w hs hw
  unfold pE pB pL
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detEBF :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pB (s w:ℝ):P:=!₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pE (s w:ℝ):P:=!₂[s*(w),s*(0)]
    let pF (s w:ℝ):P:=!₂[s*(1-w),s*(1)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pE s w) (pB s w) (pF s w) := by
  intro turn rootOK pB pE pF s w hs hw
  unfold pE pB pF
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detEBT :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pB (s w:ℝ):P:=!₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pE (s w:ℝ):P:=!₂[s*(w),s*(0)]
    let pT (s _w:ℝ):P:=!₂[s*(0),s*(1)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pE s w) (pB s w) (pT s w) := by
  intro turn rootOK pB pE pT s w hs hw
  unfold pE pB pT
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detBEG :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pB (s w:ℝ):P:=!₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pE (s w:ℝ):P:=!₂[s*(w),s*(0)]
    let pG (s _w:ℝ):P:=!₂[s*(1),s*(1/2)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pB s w) (pE s w) (pG s w) := by
  intro turn rootOK pB pE pG s w hs hw
  unfold pB pE pG
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detBEI :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pB (s w:ℝ):P:=!₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pE (s w:ℝ):P:=!₂[s*(w),s*(0)]
    let pI (s _w:ℝ):P:=!₂[s*(1),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pB s w) (pE s w) (pI s w) := by
  intro turn rootOK pB pE pI s w hs hw
  unfold pB pE pI
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detLIE :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pE (s w:ℝ):P:=!₂[s*(w),s*(0)]
    let pL (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pI (s _w:ℝ):P:=!₂[s*(1),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    turn (pL s w) (pI s w) (pE s w) = 0 := by
  intro turn rootOK pE pL pI s w hs hw
  unfold pL pI pE
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  rw [mul_eq_zero]; right
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detLIB :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pB (s w:ℝ):P:=!₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pL (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pI (s _w:ℝ):P:=!₂[s*(1),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pL s w) (pI s w) (pB s w) := by
  intro turn rootOK pB pL pI s w hs hw
  unfold pL pI pB
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detLIF :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pL (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pI (s _w:ℝ):P:=!₂[s*(1),s*(0)]
    let pF (s w:ℝ):P:=!₂[s*(1-w),s*(1)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pL s w) (pI s w) (pF s w) := by
  intro turn rootOK pL pI pF s w hs hw
  unfold pL pI pF
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detLIT :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pL (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pI (s _w:ℝ):P:=!₂[s*(1),s*(0)]
    let pT (s _w:ℝ):P:=!₂[s*(0),s*(1)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pL s w) (pI s w) (pT s w) := by
  intro turn rootOK pL pI pT s w hs hw
  unfold pL pI pT
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detLIG :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pL (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pI (s _w:ℝ):P:=!₂[s*(1),s*(0)]
    let pG (s _w:ℝ):P:=!₂[s*(1),s*(1/2)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pL s w) (pI s w) (pG s w) := by
  intro turn rootOK pL pI pG s w hs hw
  unfold pL pI pG
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detGFE :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pE (s w:ℝ):P:=!₂[s*(w),s*(0)]
    let pF (s w:ℝ):P:=!₂[s*(1-w),s*(1)]
    let pG (s _w:ℝ):P:=!₂[s*(1),s*(1/2)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pG s w) (pF s w) (pE s w) := by
  intro turn rootOK pE pF pG s w hs hw
  unfold pG pF pE
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detGFB :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pB (s w:ℝ):P:=!₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pF (s w:ℝ):P:=!₂[s*(1-w),s*(1)]
    let pG (s _w:ℝ):P:=!₂[s*(1),s*(1/2)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    turn (pG s w) (pF s w) (pB s w) = 0 := by
  intro turn rootOK pB pF pG s w hs hw
  unfold pG pF pB
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  rw [mul_eq_zero]; right
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detDBF :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pB (s w:ℝ):P:=!₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pD (s _w:ℝ):P:=!₂[s*(0),s*(1/2)]
    let pF (s w:ℝ):P:=!₂[s*(1-w),s*(1)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pD s w) (pB s w) (pF s w) := by
  intro turn rootOK pB pD pF s w hs hw
  unfold pD pB pF
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detDBT :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pB (s w:ℝ):P:=!₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pD (s _w:ℝ):P:=!₂[s*(0),s*(1/2)]
    let pT (s _w:ℝ):P:=!₂[s*(0),s*(1)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pD s w) (pB s w) (pT s w) := by
  intro turn rootOK pB pD pT s w hs hw
  unfold pD pB pT
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detBDL :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pB (s w:ℝ):P:=!₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pD (s _w:ℝ):P:=!₂[s*(0),s*(1/2)]
    let pL (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pB s w) (pD s w) (pL s w) := by
  intro turn rootOK pB pD pL s w hs hw
  unfold pB pD pL
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detBDE :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pB (s w:ℝ):P:=!₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pD (s _w:ℝ):P:=!₂[s*(0),s*(1/2)]
    let pE (s w:ℝ):P:=!₂[s*(w),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pB s w) (pD s w) (pE s w) := by
  intro turn rootOK pB pD pE s w hs hw
  unfold pB pD pE
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detTLB :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pB (s w:ℝ):P:=!₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pL (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pT (s _w:ℝ):P:=!₂[s*(0),s*(1)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pT s w) (pL s w) (pB s w) := by
  intro turn rootOK pB pL pT s w hs hw
  unfold pT pL pB
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detTLF :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pL (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pT (s _w:ℝ):P:=!₂[s*(0),s*(1)]
    let pF (s w:ℝ):P:=!₂[s*(1-w),s*(1)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pT s w) (pL s w) (pF s w) := by
  intro turn rootOK pL pT pF s w hs hw
  unfold pT pL pF
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detTLD :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pD (s _w:ℝ):P:=!₂[s*(0),s*(1/2)]
    let pL (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pT (s _w:ℝ):P:=!₂[s*(0),s*(1)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    turn (pT s w) (pL s w) (pD s w) = 0 := by
  intro turn rootOK pD pL pT s w hs hw
  unfold pT pL pD
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  rw [mul_eq_zero]; right
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detTLE :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pE (s w:ℝ):P:=!₂[s*(w),s*(0)]
    let pL (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pT (s _w:ℝ):P:=!₂[s*(0),s*(1)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pT s w) (pL s w) (pE s w) := by
  intro turn rootOK pE pL pT s w hs hw
  unfold pT pL pE
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detEBD :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pB (s w:ℝ):P:=!₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pD (s _w:ℝ):P:=!₂[s*(0),s*(1/2)]
    let pE (s w:ℝ):P:=!₂[s*(w),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pE s w) (pB s w) (pD s w) := by
  intro turn rootOK pB pD pE s w hs hw
  unfold pE pB pD
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detJLA :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pA (s w:ℝ):P:=!₂[s*(-(w/2 + (3*w^2+3/4)/4)),s*(1-(1/4 + (3*w^2+3/4)*w/2))]
    let pJ (s w:ℝ):P:=!₂[s*(w-1),s*(0)]
    let pL (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pJ s w) (pL s w) (pA s w) := by
  intro turn rootOK pA pJ pL s w hs hw
  unfold pJ pL pA
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detJLD :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pD (s _w:ℝ):P:=!₂[s*(0),s*(1/2)]
    let pJ (s w:ℝ):P:=!₂[s*(w-1),s*(0)]
    let pL (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pJ s w) (pL s w) (pD s w) := by
  intro turn rootOK pD pJ pL s w hs hw
  unfold pJ pL pD
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detLJK :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pJ (s w:ℝ):P:=!₂[s*(w-1),s*(0)]
    let pK (s w:ℝ):P:=!₂[s*(2*w-1),s*(-1/2)]
    let pL (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pL s w) (pJ s w) (pK s w) := by
  intro turn rootOK pJ pK pL s w hs hw
  unfold pL pJ pK
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detLJM :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pJ (s w:ℝ):P:=!₂[s*(w-1),s*(0)]
    let pL (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pM (s w:ℝ):P:=!₂[s*(2*w-1),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    turn (pL s w) (pJ s w) (pM s w) = 0 := by
  intro turn rootOK pJ pL pM s w hs hw
  unfold pL pJ pM
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  rw [mul_eq_zero]; right
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detLJC :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pC (s w:ℝ):P:=!₂[s*(2*w-(w/2 + (3*w^2+3/4)/4)),s*(-(1/4 + (3*w^2+3/4)*w/2))]
    let pJ (s w:ℝ):P:=!₂[s*(w-1),s*(0)]
    let pL (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pL s w) (pJ s w) (pC s w) := by
  intro turn rootOK pC pJ pL s w hs hw
  unfold pL pJ pC
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detLJE :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pE (s w:ℝ):P:=!₂[s*(w),s*(0)]
    let pJ (s w:ℝ):P:=!₂[s*(w-1),s*(0)]
    let pL (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    turn (pL s w) (pJ s w) (pE s w) = 0 := by
  intro turn rootOK pE pJ pL s w hs hw
  unfold pL pJ pE
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  rw [mul_eq_zero]; right
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detLEB :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pB (s w:ℝ):P:=!₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pE (s w:ℝ):P:=!₂[s*(w),s*(0)]
    let pL (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pL s w) (pE s w) (pB s w) := by
  intro turn rootOK pB pE pL s w hs hw
  unfold pL pE pB
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detLED :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pD (s _w:ℝ):P:=!₂[s*(0),s*(1/2)]
    let pE (s w:ℝ):P:=!₂[s*(w),s*(0)]
    let pL (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pL s w) (pE s w) (pD s w) := by
  intro turn rootOK pD pE pL s w hs hw
  unfold pL pE pD
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detELJ :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pE (s w:ℝ):P:=!₂[s*(w),s*(0)]
    let pJ (s w:ℝ):P:=!₂[s*(w-1),s*(0)]
    let pL (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    turn (pE s w) (pL s w) (pJ s w) = 0 := by
  intro turn rootOK pE pJ pL s w hs hw
  unfold pE pL pJ
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  rw [mul_eq_zero]; right
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detELK :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pE (s w:ℝ):P:=!₂[s*(w),s*(0)]
    let pK (s w:ℝ):P:=!₂[s*(2*w-1),s*(-1/2)]
    let pL (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pE s w) (pL s w) (pK s w) := by
  intro turn rootOK pE pK pL s w hs hw
  unfold pE pL pK
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detELM :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pE (s w:ℝ):P:=!₂[s*(w),s*(0)]
    let pL (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pM (s w:ℝ):P:=!₂[s*(2*w-1),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    turn (pE s w) (pL s w) (pM s w) = 0 := by
  intro turn rootOK pE pL pM s w hs hw
  unfold pE pL pM
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  rw [mul_eq_zero]; right
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detELC :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pC (s w:ℝ):P:=!₂[s*(2*w-(w/2 + (3*w^2+3/4)/4)),s*(-(1/4 + (3*w^2+3/4)*w/2))]
    let pE (s w:ℝ):P:=!₂[s*(w),s*(0)]
    let pL (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pE s w) (pL s w) (pC s w) := by
  intro turn rootOK pC pE pL s w hs hw
  unfold pE pL pC
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detBFT :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pB (s w:ℝ):P:=!₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pT (s _w:ℝ):P:=!₂[s*(0),s*(1)]
    let pF (s w:ℝ):P:=!₂[s*(1-w),s*(1)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pB s w) (pF s w) (pT s w) := by
  intro turn rootOK pB pT pF s w hs hw
  unfold pB pF pT
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detBFD :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pB (s w:ℝ):P:=!₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pD (s _w:ℝ):P:=!₂[s*(0),s*(1/2)]
    let pF (s w:ℝ):P:=!₂[s*(1-w),s*(1)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pB s w) (pF s w) (pD s w) := by
  intro turn rootOK pB pD pF s w hs hw
  unfold pB pF pD
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detFBG :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pB (s w:ℝ):P:=!₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pF (s w:ℝ):P:=!₂[s*(1-w),s*(1)]
    let pG (s _w:ℝ):P:=!₂[s*(1),s*(1/2)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    turn (pF s w) (pB s w) (pG s w) = 0 := by
  intro turn rootOK pB pF pG s w hs hw
  unfold pF pB pG
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  rw [mul_eq_zero]; right
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detFBR :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pB (s w:ℝ):P:=!₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pR (s _w:ℝ):P:=!₂[s*(1),s*(1)]
    let pF (s w:ℝ):P:=!₂[s*(1-w),s*(1)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pF s w) (pB s w) (pR s w) := by
  intro turn rootOK pB pR pF s w hs hw
  unfold pF pB pR
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detBDG :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pB (s w:ℝ):P:=!₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pD (s _w:ℝ):P:=!₂[s*(0),s*(1/2)]
    let pG (s _w:ℝ):P:=!₂[s*(1),s*(1/2)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pB s w) (pD s w) (pG s w) := by
  intro turn rootOK pB pD pG s w hs hw
  unfold pB pD pG
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detBDI :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pB (s w:ℝ):P:=!₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pD (s _w:ℝ):P:=!₂[s*(0),s*(1/2)]
    let pI (s _w:ℝ):P:=!₂[s*(1),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pB s w) (pD s w) (pI s w) := by
  intro turn rootOK pB pD pI s w hs hw
  unfold pB pD pI
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detGFD :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pD (s _w:ℝ):P:=!₂[s*(0),s*(1/2)]
    let pF (s w:ℝ):P:=!₂[s*(1-w),s*(1)]
    let pG (s _w:ℝ):P:=!₂[s*(1),s*(1/2)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pG s w) (pF s w) (pD s w) := by
  intro turn rootOK pD pF pG s w hs hw
  unfold pG pF pD
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detAJL :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pA (s w:ℝ):P:=!₂[s*(-(w/2 + (3*w^2+3/4)/4)),s*(1-(1/4 + (3*w^2+3/4)*w/2))]
    let pJ (s w:ℝ):P:=!₂[s*(w-1),s*(0)]
    let pL (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pA s w) (pJ s w) (pL s w) := by
  intro turn rootOK pA pJ pL s w hs hw
  unfold pA pJ pL
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detACL :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pA (s w:ℝ):P:=!₂[s*(-(w/2 + (3*w^2+3/4)/4)),s*(1-(1/4 + (3*w^2+3/4)*w/2))]
    let pC (s w:ℝ):P:=!₂[s*(2*w-(w/2 + (3*w^2+3/4)/4)),s*(-(1/4 + (3*w^2+3/4)*w/2))]
    let pL (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pA s w) (pC s w) (pL s w) := by
  intro turn rootOK pA pC pL s w hs hw
  unfold pA pC pL
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detCBL :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pB (s w:ℝ):P:=!₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pC (s w:ℝ):P:=!₂[s*(2*w-(w/2 + (3*w^2+3/4)/4)),s*(-(1/4 + (3*w^2+3/4)*w/2))]
    let pL (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pC s w) (pB s w) (pL s w) := by
  intro turn rootOK pB pC pL s w hs hw
  unfold pC pB pL
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detACD :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pA (s w:ℝ):P:=!₂[s*(-(w/2 + (3*w^2+3/4)/4)),s*(1-(1/4 + (3*w^2+3/4)*w/2))]
    let pC (s w:ℝ):P:=!₂[s*(2*w-(w/2 + (3*w^2+3/4)/4)),s*(-(1/4 + (3*w^2+3/4)*w/2))]
    let pD (s _w:ℝ):P:=!₂[s*(0),s*(1/2)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pA s w) (pC s w) (pD s w) := by
  intro turn rootOK pA pC pD s w hs hw
  unfold pA pC pD
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detCBD :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pB (s w:ℝ):P:=!₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pC (s w:ℝ):P:=!₂[s*(2*w-(w/2 + (3*w^2+3/4)/4)),s*(-(1/4 + (3*w^2+3/4)*w/2))]
    let pD (s _w:ℝ):P:=!₂[s*(0),s*(1/2)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pC s w) (pB s w) (pD s w) := by
  intro turn rootOK pB pC pD s w hs hw
  unfold pC pB pD
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detIRB :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pB (s w:ℝ):P:=!₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pI (s _w:ℝ):P:=!₂[s*(1),s*(0)]
    let pR (s _w:ℝ):P:=!₂[s*(1),s*(1)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pI s w) (pR s w) (pB s w) := by
  intro turn rootOK pB pI pR s w hs hw
  unfold pI pR pB
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detRTB :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pB (s w:ℝ):P:=!₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pR (s _w:ℝ):P:=!₂[s*(1),s*(1)]
    let pT (s _w:ℝ):P:=!₂[s*(0),s*(1)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pR s w) (pT s w) (pB s w) := by
  intro turn rootOK pB pR pT s w hs hw
  unfold pR pT pB
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detLID :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pD (s _w:ℝ):P:=!₂[s*(0),s*(1/2)]
    let pL (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pI (s _w:ℝ):P:=!₂[s*(1),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pL s w) (pI s w) (pD s w) := by
  intro turn rootOK pD pL pI s w hs hw
  unfold pL pI pD
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detIRD :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pD (s _w:ℝ):P:=!₂[s*(0),s*(1/2)]
    let pI (s _w:ℝ):P:=!₂[s*(1),s*(0)]
    let pR (s _w:ℝ):P:=!₂[s*(1),s*(1)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pI s w) (pR s w) (pD s w) := by
  intro turn rootOK pD pI pR s w hs hw
  unfold pI pR pD
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detRTD :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pD (s _w:ℝ):P:=!₂[s*(0),s*(1/2)]
    let pR (s _w:ℝ):P:=!₂[s*(1),s*(1)]
    let pT (s _w:ℝ):P:=!₂[s*(0),s*(1)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pR s w) (pT s w) (pD s w) := by
  intro turn rootOK pD pR pT s w hs hw
  unfold pR pT pD
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detIRE :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pE (s w:ℝ):P:=!₂[s*(w),s*(0)]
    let pI (s _w:ℝ):P:=!₂[s*(1),s*(0)]
    let pR (s _w:ℝ):P:=!₂[s*(1),s*(1)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pI s w) (pR s w) (pE s w) := by
  intro turn rootOK pE pI pR s w hs hw
  unfold pI pR pE
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detRTE :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pE (s w:ℝ):P:=!₂[s*(w),s*(0)]
    let pR (s _w:ℝ):P:=!₂[s*(1),s*(1)]
    let pT (s _w:ℝ):P:=!₂[s*(0),s*(1)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pR s w) (pT s w) (pE s w) := by
  intro turn rootOK pE pR pT s w hs hw
  unfold pR pT pE
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detJKM :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pJ (s w:ℝ):P:=!₂[s*(w-1),s*(0)]
    let pK (s w:ℝ):P:=!₂[s*(2*w-1),s*(-1/2)]
    let pM (s w:ℝ):P:=!₂[s*(2*w-1),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pJ s w) (pK s w) (pM s w) := by
  intro turn rootOK pJ pK pM s w hs hw
  unfold pJ pK pM
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detACK :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pA (s w:ℝ):P:=!₂[s*(-(w/2 + (3*w^2+3/4)/4)),s*(1-(1/4 + (3*w^2+3/4)*w/2))]
    let pC (s w:ℝ):P:=!₂[s*(2*w-(w/2 + (3*w^2+3/4)/4)),s*(-(1/4 + (3*w^2+3/4)*w/2))]
    let pK (s w:ℝ):P:=!₂[s*(2*w-1),s*(-1/2)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    turn (pA s w) (pC s w) (pK s w) = 0 := by
  intro turn rootOK pA pC pK s w hs hw
  unfold pA pC pK
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  rw [mul_eq_zero]; right
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detCBK :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pB (s w:ℝ):P:=!₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pC (s w:ℝ):P:=!₂[s*(2*w-(w/2 + (3*w^2+3/4)/4)),s*(-(1/4 + (3*w^2+3/4)*w/2))]
    let pK (s w:ℝ):P:=!₂[s*(2*w-1),s*(-1/2)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pC s w) (pB s w) (pK s w) := by
  intro turn rootOK pB pC pK s w hs hw
  unfold pC pB pK
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detBAK :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pA (s w:ℝ):P:=!₂[s*(-(w/2 + (3*w^2+3/4)/4)),s*(1-(1/4 + (3*w^2+3/4)*w/2))]
    let pB (s w:ℝ):P:=!₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pK (s w:ℝ):P:=!₂[s*(2*w-1),s*(-1/2)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pB s w) (pA s w) (pK s w) := by
  intro turn rootOK pA pB pK s w hs hw
  unfold pB pA pK
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detACM :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pA (s w:ℝ):P:=!₂[s*(-(w/2 + (3*w^2+3/4)/4)),s*(1-(1/4 + (3*w^2+3/4)*w/2))]
    let pC (s w:ℝ):P:=!₂[s*(2*w-(w/2 + (3*w^2+3/4)/4)),s*(-(1/4 + (3*w^2+3/4)*w/2))]
    let pM (s w:ℝ):P:=!₂[s*(2*w-1),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pA s w) (pC s w) (pM s w) := by
  intro turn rootOK pA pC pM s w hs hw
  unfold pA pC pM
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detCBM :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pB (s w:ℝ):P:=!₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pC (s w:ℝ):P:=!₂[s*(2*w-(w/2 + (3*w^2+3/4)/4)),s*(-(1/4 + (3*w^2+3/4)*w/2))]
    let pM (s w:ℝ):P:=!₂[s*(2*w-1),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pC s w) (pB s w) (pM s w) := by
  intro turn rootOK pB pC pM s w hs hw
  unfold pC pB pM
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detBAM :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pA (s w:ℝ):P:=!₂[s*(-(w/2 + (3*w^2+3/4)/4)),s*(1-(1/4 + (3*w^2+3/4)*w/2))]
    let pB (s w:ℝ):P:=!₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pM (s w:ℝ):P:=!₂[s*(2*w-1),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pB s w) (pA s w) (pM s w) := by
  intro turn rootOK pA pB pM s w hs hw
  unfold pB pA pM
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detTLG :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pL (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pT (s _w:ℝ):P:=!₂[s*(0),s*(1)]
    let pG (s _w:ℝ):P:=!₂[s*(1),s*(1/2)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pT s w) (pL s w) (pG s w) := by
  intro turn rootOK pL pT pG s w hs hw
  unfold pT pL pG
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detLIR :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pL (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pI (s _w:ℝ):P:=!₂[s*(1),s*(0)]
    let pR (s _w:ℝ):P:=!₂[s*(1),s*(1)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pL s w) (pI s w) (pR s w) := by
  intro turn rootOK pL pI pR s w hs hw
  unfold pL pI pR
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detTLR :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pL (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pR (s _w:ℝ):P:=!₂[s*(1),s*(1)]
    let pT (s _w:ℝ):P:=!₂[s*(0),s*(1)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pT s w) (pL s w) (pR s w) := by
  intro turn rootOK pL pR pT s w hs hw
  unfold pT pL pR
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detKCE :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pC (s w:ℝ):P:=!₂[s*(2*w-(w/2 + (3*w^2+3/4)/4)),s*(-(1/4 + (3*w^2+3/4)*w/2))]
    let pE (s w:ℝ):P:=!₂[s*(w),s*(0)]
    let pK (s w:ℝ):P:=!₂[s*(2*w-1),s*(-1/2)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pK s w) (pC s w) (pE s w) := by
  intro turn rootOK pC pE pK s w hs hw
  unfold pK pC pE
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detBAC :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pA (s w:ℝ):P:=!₂[s*(-(w/2 + (3*w^2+3/4)/4)),s*(1-(1/4 + (3*w^2+3/4)*w/2))]
    let pB (s w:ℝ):P:=!₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pC (s w:ℝ):P:=!₂[s*(2*w-(w/2 + (3*w^2+3/4)/4)),s*(-(1/4 + (3*w^2+3/4)*w/2))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pB s w) (pA s w) (pC s w) := by
  intro turn rootOK pA pB pC s w hs hw
  unfold pB pA pC
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detTLI :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pL (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pI (s _w:ℝ):P:=!₂[s*(1),s*(0)]
    let pT (s _w:ℝ):P:=!₂[s*(0),s*(1)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pT s w) (pL s w) (pI s w) := by
  intro turn rootOK pL pI pT s w hs hw
  unfold pT pL pI
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem cut0 :
    let _turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pA (s w:ℝ):P:=!₂[s*(-(w/2 + (3*w^2+3/4)/4)),s*(1-(1/4 + (3*w^2+3/4)*w/2))]
    let pB (s w:ℝ):P:=!₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pC (s w:ℝ):P:=!₂[s*(2*w-(w/2 + (3*w^2+3/4)/4)),s*(-(1/4 + (3*w^2+3/4)*w/2))]
    let pE (s w:ℝ):P:=!₂[s*(w),s*(0)]
    let pJ (s w:ℝ):P:=!₂[s*(w-1),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    (convexHull ℝ ({(pA s w),(pC s w),(pB s w)} : Set P)) ⊆ (convexHull ℝ ({(pA s w),(pJ s w),(pE s w),(pB s w)} : Set P)) ∪ (convexHull ℝ ({(pJ s w),(pC s w),(pE s w)} : Set P)) := by
  intro turn rootOK pA pB pC pE pJ s w hs hw
  apply hull_split_cover
  · intro z hz
    rcases hz with rfl|rfl|rfl <;> simp
  exact polygon_cut ({(pA s w),(pJ s w),(pE s w),(pB s w)} : Set P) ({(pJ s w),(pC s w),(pE s w)} : Set P)
    (pJ s w) (pE s w) (pA s w) (pC s w) (pC s w) (pB s w)
    (by simp) (by simp) (by simp) (by simp)
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (detJEA s w hs hw).le
      · exact (by simp [turn,mul_comm])
      · exact (by simp [turn,mul_comm])
      · exact (detJEB s w hs hw).le)
    (by
      rintro z h; rcases h with rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (detEJC s w hs hw).le
      · exact (by simp [turn,mul_comm]))
    (fun z h => h.elim (fun h => (show ∀ z ∈ ({(pA s w),(pJ s w),(pE s w),(pB s w)} : Set P), 0 ≤ turn (pA s w) (pC s w) z from (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (detACJ s w hs hw).ge
      · exact (detACE s w hs hw).le
      · exact (detACB s w hs hw).le)) z h)
      (fun h => (show ∀ z ∈ ({(pJ s w),(pC s w),(pE s w)} : Set P), 0 ≤ turn (pA s w) (pC s w) z from (by
      rintro z h; rcases h with rfl|rfl|rfl
      · exact (detACJ s w hs hw).ge
      · exact (by simp [turn,mul_comm])
      · exact (detACE s w hs hw).le)) z h))
    (fun z h => h.elim (fun h => (show ∀ z ∈ ({(pA s w),(pJ s w),(pE s w),(pB s w)} : Set P), 0 ≤ turn (pC s w) (pB s w) z from (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (detCBA s w hs hw).le
      · exact (detCBJ s w hs hw).le
      · exact (detCBE s w hs hw).ge
      · exact (by simp [turn,mul_comm]))) z h)
      (fun h => (show ∀ z ∈ ({(pJ s w),(pC s w),(pE s w)} : Set P), 0 ≤ turn (pC s w) (pB s w) z from (by
      rintro z h; rcases h with rfl|rfl|rfl
      · exact (detCBJ s w hs hw).le
      · exact (by simp [turn,mul_comm])
      · exact (detCBE s w hs hw).ge)) z h))
    (detACJ s w hs hw) (detCBE s w hs hw) (detACE s w hs hw) (detCBJ s w hs hw)

theorem cut1 :
    let _turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pA (s w:ℝ):P:=!₂[s*(-(w/2 + (3*w^2+3/4)/4)),s*(1-(1/4 + (3*w^2+3/4)*w/2))]
    let pB (s w:ℝ):P:=!₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pD (s _w:ℝ):P:=!₂[s*(0),s*(1/2)]
    let pE (s w:ℝ):P:=!₂[s*(w),s*(0)]
    let pJ (s w:ℝ):P:=!₂[s*(w-1),s*(0)]
    let pL (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    (convexHull ℝ ({(pA s w),(pJ s w),(pE s w),(pB s w)} : Set P)) ⊆ (convexHull ℝ ({(pA s w),(pJ s w),(pL s w),(pD s w)} : Set P)) ∪ (convexHull ℝ ({(pL s w),(pE s w),(pB s w),(pD s w)} : Set P)) := by
  intro turn rootOK pA pB pD pE pJ pL s w hs hw
  apply hull_split_cover
  · intro z hz
    rcases hz with rfl|rfl|rfl|rfl <;> simp
  exact polygon_cut ({(pA s w),(pJ s w),(pL s w),(pD s w)} : Set P) ({(pL s w),(pE s w),(pB s w),(pD s w)} : Set P)
    (pL s w) (pD s w) (pJ s w) (pE s w) (pB s w) (pA s w)
    (by simp) (by simp) (by simp) (by simp)
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (detLDA s w hs hw).le
      · exact (detLDJ s w hs hw).le
      · exact (by simp [turn,mul_comm])
      · exact (by simp [turn,mul_comm]))
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (detDLE s w hs hw).le
      · exact (detDLB s w hs hw).le
      · exact (by simp [turn,mul_comm]))
    (fun z h => h.elim (fun h => (show ∀ z ∈ ({(pA s w),(pJ s w),(pL s w),(pD s w)} : Set P), 0 ≤ turn (pJ s w) (pE s w) z from (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (detJEA s w hs hw).le
      · exact (by simp [turn,mul_comm])
      · exact (detJEL s w hs hw).ge
      · exact (detJED s w hs hw).le)) z h)
      (fun h => (show ∀ z ∈ ({(pL s w),(pE s w),(pB s w),(pD s w)} : Set P), 0 ≤ turn (pJ s w) (pE s w) z from (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (detJEL s w hs hw).ge
      · exact (by simp [turn,mul_comm])
      · exact (detJEB s w hs hw).le
      · exact (detJED s w hs hw).le)) z h))
    (fun z h => h.elim (fun h => (show ∀ z ∈ ({(pA s w),(pJ s w),(pL s w),(pD s w)} : Set P), 0 ≤ turn (pB s w) (pA s w) z from (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (detBAJ s w hs hw).le
      · exact (detBAL s w hs hw).le
      · exact (detBAD s w hs hw).ge)) z h)
      (fun h => (show ∀ z ∈ ({(pL s w),(pE s w),(pB s w),(pD s w)} : Set P), 0 ≤ turn (pB s w) (pA s w) z from (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (detBAL s w hs hw).le
      · exact (detBAE s w hs hw).le
      · exact (by simp [turn,mul_comm])
      · exact (detBAD s w hs hw).ge)) z h))
    (detJEL s w hs hw) (detBAD s w hs hw) (detJED s w hs hw) (detBAL s w hs hw)

theorem cut2 :
    let _turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pC (s w:ℝ):P:=!₂[s*(2*w-(w/2 + (3*w^2+3/4)/4)),s*(-(1/4 + (3*w^2+3/4)*w/2))]
    let pE (s w:ℝ):P:=!₂[s*(w),s*(0)]
    let pJ (s w:ℝ):P:=!₂[s*(w-1),s*(0)]
    let pK (s w:ℝ):P:=!₂[s*(2*w-1),s*(-1/2)]
    let pM (s w:ℝ):P:=!₂[s*(2*w-1),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    (convexHull ℝ ({(pJ s w),(pC s w),(pE s w)} : Set P)) ⊆ (convexHull ℝ ({(pJ s w),(pK s w),(pM s w)} : Set P)) ∪ (convexHull ℝ ({(pK s w),(pC s w),(pE s w),(pM s w)} : Set P)) := by
  intro turn rootOK pC pE pJ pK pM s w hs hw
  apply hull_split_cover
  · intro z hz
    rcases hz with rfl|rfl|rfl <;> simp
  exact polygon_cut ({(pJ s w),(pK s w),(pM s w)} : Set P) ({(pK s w),(pC s w),(pE s w),(pM s w)} : Set P)
    (pK s w) (pM s w) (pJ s w) (pC s w) (pE s w) (pJ s w)
    (by simp) (by simp) (by simp) (by simp)
    (by
      rintro z h; rcases h with rfl|rfl|rfl
      · exact (detKMJ s w hs hw).le
      · exact (by simp [turn,mul_comm])
      · exact (by simp [turn,mul_comm]))
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (detMKC s w hs hw).le
      · exact (detMKE s w hs hw).le
      · exact (by simp [turn,mul_comm]))
    (fun z h => h.elim (fun h => (show ∀ z ∈ ({(pJ s w),(pK s w),(pM s w)} : Set P), 0 ≤ turn (pJ s w) (pC s w) z from (by
      rintro z h; rcases h with rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (detJCK s w hs hw).ge
      · exact (detJCM s w hs hw).le)) z h)
      (fun h => (show ∀ z ∈ ({(pK s w),(pC s w),(pE s w),(pM s w)} : Set P), 0 ≤ turn (pJ s w) (pC s w) z from (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (detJCK s w hs hw).ge
      · exact (by simp [turn,mul_comm])
      · exact (detJCE s w hs hw).le
      · exact (detJCM s w hs hw).le)) z h))
    (fun z h => h.elim (fun h => (show ∀ z ∈ ({(pJ s w),(pK s w),(pM s w)} : Set P), 0 ≤ turn (pE s w) (pJ s w) z from (by
      rintro z h; rcases h with rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (detEJK s w hs hw).le
      · exact (detEJM s w hs hw).ge)) z h)
      (fun h => (show ∀ z ∈ ({(pK s w),(pC s w),(pE s w),(pM s w)} : Set P), 0 ≤ turn (pE s w) (pJ s w) z from (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (detEJK s w hs hw).le
      · exact (detEJC s w hs hw).le
      · exact (by simp [turn,mul_comm])
      · exact (detEJM s w hs hw).ge)) z h))
    (detJCK s w hs hw) (detEJM s w hs hw) (detJCM s w hs hw) (detEJK s w hs hw)

theorem cut3 :
    let _turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pL (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pI (s _w:ℝ):P:=!₂[s*(1),s*(0)]
    let pR (s _w:ℝ):P:=!₂[s*(1),s*(1)]
    let pT (s _w:ℝ):P:=!₂[s*(0),s*(1)]
    let pF (s w:ℝ):P:=!₂[s*(1-w),s*(1)]
    let pG (s _w:ℝ):P:=!₂[s*(1),s*(1/2)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    (convexHull ℝ ({(pL s w),(pI s w),(pR s w),(pT s w)} : Set P)) ⊆ (convexHull ℝ ({(pL s w),(pI s w),(pG s w),(pF s w),(pT s w)} : Set P)) ∪ (convexHull ℝ ({(pF s w),(pG s w),(pR s w)} : Set P)) := by
  intro turn rootOK pL pI pR pT pF pG s w hs hw
  apply hull_split_cover
  · intro z hz
    rcases hz with rfl|rfl|rfl|rfl <;> simp
  exact polygon_cut ({(pL s w),(pI s w),(pG s w),(pF s w),(pT s w)} : Set P) ({(pF s w),(pG s w),(pR s w)} : Set P)
    (pG s w) (pF s w) (pI s w) (pR s w) (pR s w) (pT s w)
    (by simp) (by simp) (by simp) (by simp)
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl|rfl
      · exact (detGFL s w hs hw).le
      · exact (detGFI s w hs hw).le
      · exact (by simp [turn,mul_comm])
      · exact (by simp [turn,mul_comm])
      · exact (detGFT s w hs hw).le)
    (by
      rintro z h; rcases h with rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (by simp [turn,mul_comm])
      · exact (detFGR s w hs hw).le)
    (fun z h => h.elim (fun h => (show ∀ z ∈ ({(pL s w),(pI s w),(pG s w),(pF s w),(pT s w)} : Set P), 0 ≤ turn (pI s w) (pR s w) z from (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl|rfl
      · exact (detIRL s w hs hw).le
      · exact (by simp [turn,mul_comm])
      · exact (detIRG s w hs hw).ge
      · exact (detIRF s w hs hw).le
      · exact (detIRT s w hs hw).le)) z h)
      (fun h => (show ∀ z ∈ ({(pF s w),(pG s w),(pR s w)} : Set P), 0 ≤ turn (pI s w) (pR s w) z from (by
      rintro z h; rcases h with rfl|rfl|rfl
      · exact (detIRF s w hs hw).le
      · exact (detIRG s w hs hw).ge
      · exact (by simp [turn,mul_comm]))) z h))
    (fun z h => h.elim (fun h => (show ∀ z ∈ ({(pL s w),(pI s w),(pG s w),(pF s w),(pT s w)} : Set P), 0 ≤ turn (pR s w) (pT s w) z from (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl|rfl
      · exact (detRTL s w hs hw).le
      · exact (detRTI s w hs hw).le
      · exact (detRTG s w hs hw).le
      · exact (detRTF s w hs hw).ge
      · exact (by simp [turn,mul_comm]))) z h)
      (fun h => (show ∀ z ∈ ({(pF s w),(pG s w),(pR s w)} : Set P), 0 ≤ turn (pR s w) (pT s w) z from (by
      rintro z h; rcases h with rfl|rfl|rfl
      · exact (detRTF s w hs hw).ge
      · exact (detRTG s w hs hw).le
      · exact (by simp [turn,mul_comm]))) z h))
    (detIRG s w hs hw) (detRTF s w hs hw) (detIRF s w hs hw) (detRTG s w hs hw)

theorem cut4 :
    let _turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pB (s w:ℝ):P:=!₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pE (s w:ℝ):P:=!₂[s*(w),s*(0)]
    let pL (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pI (s _w:ℝ):P:=!₂[s*(1),s*(0)]
    let pT (s _w:ℝ):P:=!₂[s*(0),s*(1)]
    let pF (s w:ℝ):P:=!₂[s*(1-w),s*(1)]
    let pG (s _w:ℝ):P:=!₂[s*(1),s*(1/2)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    (convexHull ℝ ({(pL s w),(pI s w),(pG s w),(pF s w),(pT s w)} : Set P)) ⊆ (convexHull ℝ ({(pL s w),(pE s w),(pB s w),(pF s w),(pT s w)} : Set P)) ∪ (convexHull ℝ ({(pG s w),(pB s w),(pE s w),(pI s w)} : Set P)) := by
  intro turn rootOK pB pE pL pI pT pF pG s w hs hw
  apply hull_split_cover
  · intro z hz
    rcases hz with rfl|rfl|rfl|rfl|rfl <;> simp
  exact polygon_cut ({(pL s w),(pE s w),(pB s w),(pF s w),(pT s w)} : Set P) ({(pG s w),(pB s w),(pE s w),(pI s w)} : Set P)
    (pE s w) (pB s w) (pL s w) (pI s w) (pG s w) (pF s w)
    (by simp) (by simp) (by simp) (by simp)
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl|rfl
      · exact (detEBL s w hs hw).le
      · exact (by simp [turn,mul_comm])
      · exact (by simp [turn,mul_comm])
      · exact (detEBF s w hs hw).le
      · exact (detEBT s w hs hw).le)
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (detBEG s w hs hw).le
      · exact (by simp [turn,mul_comm])
      · exact (by simp [turn,mul_comm])
      · exact (detBEI s w hs hw).le)
    (fun z h => h.elim (fun h => (show ∀ z ∈ ({(pL s w),(pE s w),(pB s w),(pF s w),(pT s w)} : Set P), 0 ≤ turn (pL s w) (pI s w) z from (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (detLIE s w hs hw).ge
      · exact (detLIB s w hs hw).le
      · exact (detLIF s w hs hw).le
      · exact (detLIT s w hs hw).le)) z h)
      (fun h => (show ∀ z ∈ ({(pG s w),(pB s w),(pE s w),(pI s w)} : Set P), 0 ≤ turn (pL s w) (pI s w) z from (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (detLIG s w hs hw).le
      · exact (detLIB s w hs hw).le
      · exact (detLIE s w hs hw).ge
      · exact (by simp [turn,mul_comm]))) z h))
    (fun z h => h.elim (fun h => (show ∀ z ∈ ({(pL s w),(pE s w),(pB s w),(pF s w),(pT s w)} : Set P), 0 ≤ turn (pG s w) (pF s w) z from (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl|rfl
      · exact (detGFL s w hs hw).le
      · exact (detGFE s w hs hw).le
      · exact (detGFB s w hs hw).ge
      · exact (by simp [turn,mul_comm])
      · exact (detGFT s w hs hw).le)) z h)
      (fun h => (show ∀ z ∈ ({(pG s w),(pB s w),(pE s w),(pI s w)} : Set P), 0 ≤ turn (pG s w) (pF s w) z from (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (detGFB s w hs hw).ge
      · exact (detGFE s w hs hw).le
      · exact (detGFI s w hs hw).le)) z h))
    (detLIE s w hs hw) (detGFB s w hs hw) (detLIB s w hs hw) (detGFE s w hs hw)

theorem cut5 :
    let _turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pB (s w:ℝ):P:=!₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pD (s _w:ℝ):P:=!₂[s*(0),s*(1/2)]
    let pE (s w:ℝ):P:=!₂[s*(w),s*(0)]
    let pL (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pT (s _w:ℝ):P:=!₂[s*(0),s*(1)]
    let pF (s w:ℝ):P:=!₂[s*(1-w),s*(1)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    (convexHull ℝ ({(pL s w),(pE s w),(pB s w),(pF s w),(pT s w)} : Set P)) ⊆ (convexHull ℝ ({(pB s w),(pF s w),(pT s w),(pD s w)} : Set P)) ∪ (convexHull ℝ ({(pL s w),(pE s w),(pB s w),(pD s w)} : Set P)) := by
  intro turn rootOK pB pD pE pL pT pF s w hs hw
  apply hull_split_cover
  · intro z hz
    rcases hz with rfl|rfl|rfl|rfl|rfl <;> simp
  exact polygon_cut ({(pB s w),(pF s w),(pT s w),(pD s w)} : Set P) ({(pL s w),(pE s w),(pB s w),(pD s w)} : Set P)
    (pD s w) (pB s w) (pT s w) (pL s w) (pE s w) (pB s w)
    (by simp) (by simp) (by simp) (by simp)
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (detDBF s w hs hw).le
      · exact (detDBT s w hs hw).le
      · exact (by simp [turn,mul_comm]))
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (detBDL s w hs hw).le
      · exact (detBDE s w hs hw).le
      · exact (by simp [turn,mul_comm])
      · exact (by simp [turn,mul_comm]))
    (fun z h => h.elim (fun h => (show ∀ z ∈ ({(pB s w),(pF s w),(pT s w),(pD s w)} : Set P), 0 ≤ turn (pT s w) (pL s w) z from (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (detTLB s w hs hw).le
      · exact (detTLF s w hs hw).le
      · exact (by simp [turn,mul_comm])
      · exact (detTLD s w hs hw).ge)) z h)
      (fun h => (show ∀ z ∈ ({(pL s w),(pE s w),(pB s w),(pD s w)} : Set P), 0 ≤ turn (pT s w) (pL s w) z from (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (detTLE s w hs hw).le
      · exact (detTLB s w hs hw).le
      · exact (detTLD s w hs hw).ge)) z h))
    (fun z h => h.elim (fun h => (show ∀ z ∈ ({(pB s w),(pF s w),(pT s w),(pD s w)} : Set P), 0 ≤ turn (pE s w) (pB s w) z from (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (detEBF s w hs hw).le
      · exact (detEBT s w hs hw).le
      · exact (detEBD s w hs hw).le)) z h)
      (fun h => (show ∀ z ∈ ({(pL s w),(pE s w),(pB s w),(pD s w)} : Set P), 0 ≤ turn (pE s w) (pB s w) z from (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (detEBL s w hs hw).le
      · exact (by simp [turn,mul_comm])
      · exact (by simp [turn,mul_comm])
      · exact (detEBD s w hs hw).le)) z h))
    (detTLD s w hs hw) (by simp [turn,mul_comm]) (detTLB s w hs hw) (detEBD s w hs hw)

theorem src01 :
    let _turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pA (s w:ℝ):P:=!₂[s*(-(w/2 + (3*w^2+3/4)/4)),s*(1-(1/4 + (3*w^2+3/4)*w/2))]
    let pB (s w:ℝ):P:=!₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pD (s _w:ℝ):P:=!₂[s*(0),s*(1/2)]
    let pE (s w:ℝ):P:=!₂[s*(w),s*(0)]
    let pJ (s w:ℝ):P:=!₂[s*(w-1),s*(0)]
    let pL (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    Disjoint (interior (convexHull ℝ ({(pA s w),(pJ s w),(pL s w),(pD s w)} : Set P))) (interior (convexHull ℝ ({(pL s w),(pE s w),(pB s w),(pD s w)} : Set P))) := by
  intro turn rootOK pA pB pD pE pJ pL s w hs hw
  exact hull_separation _ _ (pL s w) (pD s w) (pA s w) (detLDA s w hs hw)
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (detLDA s w hs hw).le
      · exact (detLDJ s w hs hw).le
      · exact (by simp [turn,mul_comm])
      · exact (by simp [turn,mul_comm]))
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (detDLE s w hs hw).le
      · exact (detDLB s w hs hw).le
      · exact (by simp [turn,mul_comm]))

theorem src02 :
    let _turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pA (s w:ℝ):P:=!₂[s*(-(w/2 + (3*w^2+3/4)/4)),s*(1-(1/4 + (3*w^2+3/4)*w/2))]
    let pD (s _w:ℝ):P:=!₂[s*(0),s*(1/2)]
    let pJ (s w:ℝ):P:=!₂[s*(w-1),s*(0)]
    let pK (s w:ℝ):P:=!₂[s*(2*w-1),s*(-1/2)]
    let pL (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pM (s w:ℝ):P:=!₂[s*(2*w-1),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    Disjoint (interior (convexHull ℝ ({(pA s w),(pJ s w),(pL s w),(pD s w)} : Set P))) (interior (convexHull ℝ ({(pJ s w),(pK s w),(pM s w)} : Set P))) := by
  intro turn rootOK pA pD pJ pK pL pM s w hs hw
  exact hull_separation _ _ (pJ s w) (pL s w) (pA s w) (detJLA s w hs hw)
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (detJLA s w hs hw).le
      · exact (by simp [turn,mul_comm])
      · exact (by simp [turn,mul_comm])
      · exact (detJLD s w hs hw).le)
    (by
      rintro z h; rcases h with rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (detLJK s w hs hw).le
      · exact (detLJM s w hs hw).ge)

theorem src03 :
    let _turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pA (s w:ℝ):P:=!₂[s*(-(w/2 + (3*w^2+3/4)/4)),s*(1-(1/4 + (3*w^2+3/4)*w/2))]
    let pC (s w:ℝ):P:=!₂[s*(2*w-(w/2 + (3*w^2+3/4)/4)),s*(-(1/4 + (3*w^2+3/4)*w/2))]
    let pD (s _w:ℝ):P:=!₂[s*(0),s*(1/2)]
    let pE (s w:ℝ):P:=!₂[s*(w),s*(0)]
    let pJ (s w:ℝ):P:=!₂[s*(w-1),s*(0)]
    let pK (s w:ℝ):P:=!₂[s*(2*w-1),s*(-1/2)]
    let pL (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pM (s w:ℝ):P:=!₂[s*(2*w-1),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    Disjoint (interior (convexHull ℝ ({(pA s w),(pJ s w),(pL s w),(pD s w)} : Set P))) (interior (convexHull ℝ ({(pK s w),(pC s w),(pE s w),(pM s w)} : Set P))) := by
  intro turn rootOK pA pC pD pE pJ pK pL pM s w hs hw
  exact hull_separation _ _ (pJ s w) (pL s w) (pA s w) (detJLA s w hs hw)
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (detJLA s w hs hw).le
      · exact (by simp [turn,mul_comm])
      · exact (by simp [turn,mul_comm])
      · exact (detJLD s w hs hw).le)
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (detLJK s w hs hw).le
      · exact (detLJC s w hs hw).le
      · exact (detLJE s w hs hw).ge
      · exact (detLJM s w hs hw).ge)

theorem src12 :
    let _turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pB (s w:ℝ):P:=!₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pD (s _w:ℝ):P:=!₂[s*(0),s*(1/2)]
    let pE (s w:ℝ):P:=!₂[s*(w),s*(0)]
    let pJ (s w:ℝ):P:=!₂[s*(w-1),s*(0)]
    let pK (s w:ℝ):P:=!₂[s*(2*w-1),s*(-1/2)]
    let pL (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pM (s w:ℝ):P:=!₂[s*(2*w-1),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    Disjoint (interior (convexHull ℝ ({(pL s w),(pE s w),(pB s w),(pD s w)} : Set P))) (interior (convexHull ℝ ({(pJ s w),(pK s w),(pM s w)} : Set P))) := by
  intro turn rootOK pB pD pE pJ pK pL pM s w hs hw
  exact hull_separation _ _ (pL s w) (pE s w) (pB s w) (detLEB s w hs hw)
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (by simp [turn,mul_comm])
      · exact (detLEB s w hs hw).le
      · exact (detLED s w hs hw).le)
    (by
      rintro z h; rcases h with rfl|rfl|rfl
      · exact (detELJ s w hs hw).ge
      · exact (detELK s w hs hw).le
      · exact (detELM s w hs hw).ge)

theorem src13 :
    let _turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pB (s w:ℝ):P:=!₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pC (s w:ℝ):P:=!₂[s*(2*w-(w/2 + (3*w^2+3/4)/4)),s*(-(1/4 + (3*w^2+3/4)*w/2))]
    let pD (s _w:ℝ):P:=!₂[s*(0),s*(1/2)]
    let pE (s w:ℝ):P:=!₂[s*(w),s*(0)]
    let pK (s w:ℝ):P:=!₂[s*(2*w-1),s*(-1/2)]
    let pL (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pM (s w:ℝ):P:=!₂[s*(2*w-1),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    Disjoint (interior (convexHull ℝ ({(pL s w),(pE s w),(pB s w),(pD s w)} : Set P))) (interior (convexHull ℝ ({(pK s w),(pC s w),(pE s w),(pM s w)} : Set P))) := by
  intro turn rootOK pB pC pD pE pK pL pM s w hs hw
  exact hull_separation _ _ (pL s w) (pE s w) (pB s w) (detLEB s w hs hw)
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (by simp [turn,mul_comm])
      · exact (detLEB s w hs hw).le
      · exact (detLED s w hs hw).le)
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (detELK s w hs hw).le
      · exact (detELC s w hs hw).le
      · exact (by simp [turn,mul_comm])
      · exact (detELM s w hs hw).ge)

theorem src23 :
    let _turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pC (s w:ℝ):P:=!₂[s*(2*w-(w/2 + (3*w^2+3/4)/4)),s*(-(1/4 + (3*w^2+3/4)*w/2))]
    let pE (s w:ℝ):P:=!₂[s*(w),s*(0)]
    let pJ (s w:ℝ):P:=!₂[s*(w-1),s*(0)]
    let pK (s w:ℝ):P:=!₂[s*(2*w-1),s*(-1/2)]
    let pM (s w:ℝ):P:=!₂[s*(2*w-1),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    Disjoint (interior (convexHull ℝ ({(pJ s w),(pK s w),(pM s w)} : Set P))) (interior (convexHull ℝ ({(pK s w),(pC s w),(pE s w),(pM s w)} : Set P))) := by
  intro turn rootOK pC pE pJ pK pM s w hs hw
  exact hull_separation _ _ (pK s w) (pM s w) (pJ s w) (detKMJ s w hs hw)
    (by
      rintro z h; rcases h with rfl|rfl|rfl
      · exact (detKMJ s w hs hw).le
      · exact (by simp [turn,mul_comm])
      · exact (by simp [turn,mul_comm]))
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (detMKC s w hs hw).le
      · exact (detMKE s w hs hw).le
      · exact (by simp [turn,mul_comm]))

theorem dst01 :
    let _turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pB (s w:ℝ):P:=!₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pD (s _w:ℝ):P:=!₂[s*(0),s*(1/2)]
    let pE (s w:ℝ):P:=!₂[s*(w),s*(0)]
    let pL (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pT (s _w:ℝ):P:=!₂[s*(0),s*(1)]
    let pF (s w:ℝ):P:=!₂[s*(1-w),s*(1)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    Disjoint (interior (convexHull ℝ ({(pB s w),(pF s w),(pT s w),(pD s w)} : Set P))) (interior (convexHull ℝ ({(pL s w),(pE s w),(pB s w),(pD s w)} : Set P))) := by
  intro turn rootOK pB pD pE pL pT pF s w hs hw
  exact hull_separation _ _ (pD s w) (pB s w) (pF s w) (detDBF s w hs hw)
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (detDBF s w hs hw).le
      · exact (detDBT s w hs hw).le
      · exact (by simp [turn,mul_comm]))
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (detBDL s w hs hw).le
      · exact (detBDE s w hs hw).le
      · exact (by simp [turn,mul_comm])
      · exact (by simp [turn,mul_comm]))

theorem dst02 :
    let _turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pB (s w:ℝ):P:=!₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pD (s _w:ℝ):P:=!₂[s*(0),s*(1/2)]
    let pR (s _w:ℝ):P:=!₂[s*(1),s*(1)]
    let pT (s _w:ℝ):P:=!₂[s*(0),s*(1)]
    let pF (s w:ℝ):P:=!₂[s*(1-w),s*(1)]
    let pG (s _w:ℝ):P:=!₂[s*(1),s*(1/2)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    Disjoint (interior (convexHull ℝ ({(pB s w),(pF s w),(pT s w),(pD s w)} : Set P))) (interior (convexHull ℝ ({(pF s w),(pG s w),(pR s w)} : Set P))) := by
  intro turn rootOK pB pD pR pT pF pG s w hs hw
  exact hull_separation _ _ (pB s w) (pF s w) (pT s w) (detBFT s w hs hw)
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (by simp [turn,mul_comm])
      · exact (detBFT s w hs hw).le
      · exact (detBFD s w hs hw).le)
    (by
      rintro z h; rcases h with rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (detFBG s w hs hw).ge
      · exact (detFBR s w hs hw).le)

theorem dst03 :
    let _turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pB (s w:ℝ):P:=!₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pD (s _w:ℝ):P:=!₂[s*(0),s*(1/2)]
    let pE (s w:ℝ):P:=!₂[s*(w),s*(0)]
    let pI (s _w:ℝ):P:=!₂[s*(1),s*(0)]
    let pT (s _w:ℝ):P:=!₂[s*(0),s*(1)]
    let pF (s w:ℝ):P:=!₂[s*(1-w),s*(1)]
    let pG (s _w:ℝ):P:=!₂[s*(1),s*(1/2)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    Disjoint (interior (convexHull ℝ ({(pB s w),(pF s w),(pT s w),(pD s w)} : Set P))) (interior (convexHull ℝ ({(pG s w),(pB s w),(pE s w),(pI s w)} : Set P))) := by
  intro turn rootOK pB pD pE pI pT pF pG s w hs hw
  exact hull_separation _ _ (pD s w) (pB s w) (pF s w) (detDBF s w hs hw)
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (detDBF s w hs hw).le
      · exact (detDBT s w hs hw).le
      · exact (by simp [turn,mul_comm]))
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (detBDG s w hs hw).le
      · exact (by simp [turn,mul_comm])
      · exact (detBDE s w hs hw).le
      · exact (detBDI s w hs hw).le)

theorem dst12 :
    let _turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pB (s w:ℝ):P:=!₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pD (s _w:ℝ):P:=!₂[s*(0),s*(1/2)]
    let pE (s w:ℝ):P:=!₂[s*(w),s*(0)]
    let pL (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pR (s _w:ℝ):P:=!₂[s*(1),s*(1)]
    let pF (s w:ℝ):P:=!₂[s*(1-w),s*(1)]
    let pG (s _w:ℝ):P:=!₂[s*(1),s*(1/2)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    Disjoint (interior (convexHull ℝ ({(pL s w),(pE s w),(pB s w),(pD s w)} : Set P))) (interior (convexHull ℝ ({(pF s w),(pG s w),(pR s w)} : Set P))) := by
  intro turn rootOK pB pD pE pL pR pF pG s w hs hw
  exact hull_separation _ _ (pG s w) (pF s w) (pL s w) (detGFL s w hs hw)
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (detGFL s w hs hw).le
      · exact (detGFE s w hs hw).le
      · exact (detGFB s w hs hw).ge
      · exact (detGFD s w hs hw).le)
    (by
      rintro z h; rcases h with rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (by simp [turn,mul_comm])
      · exact (detFGR s w hs hw).le)

theorem dst13 :
    let _turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pB (s w:ℝ):P:=!₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pD (s _w:ℝ):P:=!₂[s*(0),s*(1/2)]
    let pE (s w:ℝ):P:=!₂[s*(w),s*(0)]
    let pL (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pI (s _w:ℝ):P:=!₂[s*(1),s*(0)]
    let pG (s _w:ℝ):P:=!₂[s*(1),s*(1/2)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    Disjoint (interior (convexHull ℝ ({(pL s w),(pE s w),(pB s w),(pD s w)} : Set P))) (interior (convexHull ℝ ({(pG s w),(pB s w),(pE s w),(pI s w)} : Set P))) := by
  intro turn rootOK pB pD pE pL pI pG s w hs hw
  exact hull_separation _ _ (pE s w) (pB s w) (pL s w) (detEBL s w hs hw)
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (detEBL s w hs hw).le
      · exact (by simp [turn,mul_comm])
      · exact (by simp [turn,mul_comm])
      · exact (detEBD s w hs hw).le)
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (detBEG s w hs hw).le
      · exact (by simp [turn,mul_comm])
      · exact (by simp [turn,mul_comm])
      · exact (detBEI s w hs hw).le)

theorem dst23 :
    let _turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pB (s w:ℝ):P:=!₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pE (s w:ℝ):P:=!₂[s*(w),s*(0)]
    let pI (s _w:ℝ):P:=!₂[s*(1),s*(0)]
    let pR (s _w:ℝ):P:=!₂[s*(1),s*(1)]
    let pF (s w:ℝ):P:=!₂[s*(1-w),s*(1)]
    let pG (s _w:ℝ):P:=!₂[s*(1),s*(1/2)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    Disjoint (interior (convexHull ℝ ({(pF s w),(pG s w),(pR s w)} : Set P))) (interior (convexHull ℝ ({(pG s w),(pB s w),(pE s w),(pI s w)} : Set P))) := by
  intro turn rootOK pB pE pI pR pF pG s w hs hw
  exact hull_separation _ _ (pF s w) (pG s w) (pR s w) (detFGR s w hs hw)
    (by
      rintro z h; rcases h with rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (by simp [turn,mul_comm])
      · exact (detFGR s w hs hw).le)
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (detGFB s w hs hw).ge
      · exact (detGFE s w hs hw).le
      · exact (detGFI s w hs hw).le)

theorem good0 :
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pA (s w:ℝ):P:=!₂[s*(-(w/2 + (3*w^2+3/4)/4)),s*(1-(1/4 + (3*w^2+3/4)*w/2))]
    let pD (s _w:ℝ):P:=!₂[s*(0),s*(1/2)]
    let pJ (s w:ℝ):P:=!₂[s*(w-1),s*(0)]
    let pL (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    IsPolygonalPiece (convexHull ℝ ({(pA s w),(pJ s w),(pL s w),(pD s w)} : Set P)) := by
  intro rootOK pA pD pJ pL s w hs hw
  apply finite_piece_set _ (by simp)
  exact positive_hull (a:=(pA s w)) (b:=(pJ s w)) (c:=(pL s w)) (by simp) (by simp) (by simp) (detAJL s w hs hw)

theorem inside0 :
    let _turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pA (s w:ℝ):P:=!₂[s*(-(w/2 + (3*w^2+3/4)/4)),s*(1-(1/4 + (3*w^2+3/4)*w/2))]
    let pB (s w:ℝ):P:=!₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pC (s w:ℝ):P:=!₂[s*(2*w-(w/2 + (3*w^2+3/4)/4)),s*(-(1/4 + (3*w^2+3/4)*w/2))]
    let pD (s _w:ℝ):P:=!₂[s*(0),s*(1/2)]
    let pJ (s w:ℝ):P:=!₂[s*(w-1),s*(0)]
    let pL (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    (convexHull ℝ ({(pA s w),(pJ s w),(pL s w),(pD s w)} : Set P)) ⊆ (convexHull ℝ ({(pA s w),(pC s w),(pB s w)} : Set P)) := by
  intro turn rootOK pA pB pC pD pJ pL s w hs hw
  exact convexHull_min (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact inside_triangle (detACB s w hs hw) (by simp [turn,mul_comm]) (detCBA s w hs hw).le (by simp [turn,mul_comm])
      · exact inside_triangle (detACB s w hs hw) (detACJ s w hs hw).ge (detCBJ s w hs hw).le (detBAJ s w hs hw).le
      · exact inside_triangle (detACB s w hs hw) (detACL s w hs hw).le (detCBL s w hs hw).le (detBAL s w hs hw).le
      · exact inside_triangle (detACB s w hs hw) (detACD s w hs hw).le (detCBD s w hs hw).le (detBAD s w hs hw).ge) (convex_convexHull ℝ _)

theorem fits0 :
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pB (s w:ℝ):P:=!₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pD (s _w:ℝ):P:=!₂[s*(0),s*(1/2)]
    let pT (s _w:ℝ):P:=!₂[s*(0),s*(1)]
    let pF (s w:ℝ):P:=!₂[s*(1-w),s*(1)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    (convexHull ℝ ({(pB s w),(pF s w),(pT s w),(pD s w)} : Set P)) ⊆ square s := by
  intro rootOK pB pD pT pF s w hs hw
  exact convexHull_min (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact corners_in s w hs (detLIB s w hs hw).le (detIRB s w hs hw).le (detRTB s w hs hw).le (detTLB s w hs hw).le
      · exact corners_in s w hs (detLIF s w hs hw).le (detIRF s w hs hw).le (detRTF s w hs hw).ge (detTLF s w hs hw).le
      · exact corners_in s w hs (detLIT s w hs hw).le (detIRT s w hs hw).le (by simp [pT,mul_comm]) (by simp [pT])
      · exact corners_in s w hs (detLID s w hs hw).le (detIRD s w hs hw).le (detRTD s w hs hw).le (detTLD s w hs hw).ge) (square_convex s)

theorem good1 :
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pB (s w:ℝ):P:=!₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pD (s _w:ℝ):P:=!₂[s*(0),s*(1/2)]
    let pE (s w:ℝ):P:=!₂[s*(w),s*(0)]
    let pL (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    IsPolygonalPiece (convexHull ℝ ({(pL s w),(pE s w),(pB s w),(pD s w)} : Set P)) := by
  intro rootOK pB pD pE pL s w hs hw
  apply finite_piece_set _ (by simp)
  exact positive_hull (a:=(pL s w)) (b:=(pE s w)) (c:=(pB s w)) (by simp) (by simp) (by simp) (detLEB s w hs hw)

theorem inside1 :
    let _turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pA (s w:ℝ):P:=!₂[s*(-(w/2 + (3*w^2+3/4)/4)),s*(1-(1/4 + (3*w^2+3/4)*w/2))]
    let pB (s w:ℝ):P:=!₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pC (s w:ℝ):P:=!₂[s*(2*w-(w/2 + (3*w^2+3/4)/4)),s*(-(1/4 + (3*w^2+3/4)*w/2))]
    let pD (s _w:ℝ):P:=!₂[s*(0),s*(1/2)]
    let pE (s w:ℝ):P:=!₂[s*(w),s*(0)]
    let pL (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    (convexHull ℝ ({(pL s w),(pE s w),(pB s w),(pD s w)} : Set P)) ⊆ (convexHull ℝ ({(pA s w),(pC s w),(pB s w)} : Set P)) := by
  intro turn rootOK pA pB pC pD pE pL s w hs hw
  exact convexHull_min (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact inside_triangle (detACB s w hs hw) (detACL s w hs hw).le (detCBL s w hs hw).le (detBAL s w hs hw).le
      · exact inside_triangle (detACB s w hs hw) (detACE s w hs hw).le (detCBE s w hs hw).ge (detBAE s w hs hw).le
      · exact inside_triangle (detACB s w hs hw) (detACB s w hs hw).le (by simp [turn,mul_comm]) (by simp [turn,mul_comm])
      · exact inside_triangle (detACB s w hs hw) (detACD s w hs hw).le (detCBD s w hs hw).le (detBAD s w hs hw).ge) (convex_convexHull ℝ _)

theorem fits1 :
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pB (s w:ℝ):P:=!₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pD (s _w:ℝ):P:=!₂[s*(0),s*(1/2)]
    let pE (s w:ℝ):P:=!₂[s*(w),s*(0)]
    let pL (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    (convexHull ℝ ({(pL s w),(pE s w),(pB s w),(pD s w)} : Set P)) ⊆ square s := by
  intro rootOK pB pD pE pL s w hs hw
  exact convexHull_min (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact corners_in s w hs (by simp [pL]) (detIRL s w hs hw).le (detRTL s w hs hw).le (by simp [pL,mul_comm])
      · exact corners_in s w hs (detLIE s w hs hw).ge (detIRE s w hs hw).le (detRTE s w hs hw).le (detTLE s w hs hw).le
      · exact corners_in s w hs (detLIB s w hs hw).le (detIRB s w hs hw).le (detRTB s w hs hw).le (detTLB s w hs hw).le
      · exact corners_in s w hs (detLID s w hs hw).le (detIRD s w hs hw).le (detRTD s w hs hw).le (detTLD s w hs hw).ge) (square_convex s)

theorem good2 :
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pJ (s w:ℝ):P:=!₂[s*(w-1),s*(0)]
    let pK (s w:ℝ):P:=!₂[s*(2*w-1),s*(-1/2)]
    let pM (s w:ℝ):P:=!₂[s*(2*w-1),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    IsPolygonalPiece (convexHull ℝ ({(pJ s w),(pK s w),(pM s w)} : Set P)) := by
  intro rootOK pJ pK pM s w hs hw
  apply finite_piece_set _ (by simp)
  exact positive_hull (a:=(pJ s w)) (b:=(pK s w)) (c:=(pM s w)) (by simp) (by simp) (by simp) (detJKM s w hs hw)

theorem inside2 :
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pA (s w:ℝ):P:=!₂[s*(-(w/2 + (3*w^2+3/4)/4)),s*(1-(1/4 + (3*w^2+3/4)*w/2))]
    let pB (s w:ℝ):P:=!₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pC (s w:ℝ):P:=!₂[s*(2*w-(w/2 + (3*w^2+3/4)/4)),s*(-(1/4 + (3*w^2+3/4)*w/2))]
    let pJ (s w:ℝ):P:=!₂[s*(w-1),s*(0)]
    let pK (s w:ℝ):P:=!₂[s*(2*w-1),s*(-1/2)]
    let pM (s w:ℝ):P:=!₂[s*(2*w-1),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    (convexHull ℝ ({(pJ s w),(pK s w),(pM s w)} : Set P)) ⊆ (convexHull ℝ ({(pA s w),(pC s w),(pB s w)} : Set P)) := by
  intro rootOK pA pB pC pJ pK pM s w hs hw
  exact convexHull_min (by
      rintro z h; rcases h with rfl|rfl|rfl
      · exact inside_triangle (detACB s w hs hw) (detACJ s w hs hw).ge (detCBJ s w hs hw).le (detBAJ s w hs hw).le
      · exact inside_triangle (detACB s w hs hw) (detACK s w hs hw).ge (detCBK s w hs hw).le (detBAK s w hs hw).le
      · exact inside_triangle (detACB s w hs hw) (detACM s w hs hw).le (detCBM s w hs hw).le (detBAM s w hs hw).le) (convex_convexHull ℝ _)

theorem fits2 :
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pR (s _w:ℝ):P:=!₂[s*(1),s*(1)]
    let pF (s w:ℝ):P:=!₂[s*(1-w),s*(1)]
    let pG (s _w:ℝ):P:=!₂[s*(1),s*(1/2)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    (convexHull ℝ ({(pF s w),(pG s w),(pR s w)} : Set P)) ⊆ square s := by
  intro rootOK pR pF pG s w hs hw
  exact convexHull_min (by
      rintro z h; rcases h with rfl|rfl|rfl
      · exact corners_in s w hs (detLIF s w hs hw).le (detIRF s w hs hw).le (detRTF s w hs hw).ge (detTLF s w hs hw).le
      · exact corners_in s w hs (detLIG s w hs hw).le (detIRG s w hs hw).ge (detRTG s w hs hw).le (detTLG s w hs hw).le
      · exact corners_in s w hs (detLIR s w hs hw).le (by simp [pR,mul_comm]) (by simp [pR]) (detTLR s w hs hw).le) (square_convex s)

theorem good3 :
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pC (s w:ℝ):P:=!₂[s*(2*w-(w/2 + (3*w^2+3/4)/4)),s*(-(1/4 + (3*w^2+3/4)*w/2))]
    let pE (s w:ℝ):P:=!₂[s*(w),s*(0)]
    let pK (s w:ℝ):P:=!₂[s*(2*w-1),s*(-1/2)]
    let pM (s w:ℝ):P:=!₂[s*(2*w-1),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    IsPolygonalPiece (convexHull ℝ ({(pK s w),(pC s w),(pE s w),(pM s w)} : Set P)) := by
  intro rootOK pC pE pK pM s w hs hw
  apply finite_piece_set _ (by simp)
  exact positive_hull (a:=(pK s w)) (b:=(pC s w)) (c:=(pE s w)) (by simp) (by simp) (by simp) (detKCE s w hs hw)

theorem inside3 :
    let _turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pA (s w:ℝ):P:=!₂[s*(-(w/2 + (3*w^2+3/4)/4)),s*(1-(1/4 + (3*w^2+3/4)*w/2))]
    let pB (s w:ℝ):P:=!₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pC (s w:ℝ):P:=!₂[s*(2*w-(w/2 + (3*w^2+3/4)/4)),s*(-(1/4 + (3*w^2+3/4)*w/2))]
    let pE (s w:ℝ):P:=!₂[s*(w),s*(0)]
    let pK (s w:ℝ):P:=!₂[s*(2*w-1),s*(-1/2)]
    let pM (s w:ℝ):P:=!₂[s*(2*w-1),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    (convexHull ℝ ({(pK s w),(pC s w),(pE s w),(pM s w)} : Set P)) ⊆ (convexHull ℝ ({(pA s w),(pC s w),(pB s w)} : Set P)) := by
  intro turn rootOK pA pB pC pE pK pM s w hs hw
  exact convexHull_min (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact inside_triangle (detACB s w hs hw) (detACK s w hs hw).ge (detCBK s w hs hw).le (detBAK s w hs hw).le
      · exact inside_triangle (detACB s w hs hw) (by simp [turn,mul_comm]) (by simp [turn,mul_comm]) (detBAC s w hs hw).le
      · exact inside_triangle (detACB s w hs hw) (detACE s w hs hw).le (detCBE s w hs hw).ge (detBAE s w hs hw).le
      · exact inside_triangle (detACB s w hs hw) (detACM s w hs hw).le (detCBM s w hs hw).le (detBAM s w hs hw).le) (convex_convexHull ℝ _)

theorem fits3 :
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    let pB (s w:ℝ):P:=!₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pE (s w:ℝ):P:=!₂[s*(w),s*(0)]
    let pI (s _w:ℝ):P:=!₂[s*(1),s*(0)]
    let pG (s _w:ℝ):P:=!₂[s*(1),s*(1/2)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    (convexHull ℝ ({(pG s w),(pB s w),(pE s w),(pI s w)} : Set P)) ⊆ square s := by
  intro rootOK pB pE pI pG s w hs hw
  exact convexHull_min (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact corners_in s w hs (detLIG s w hs hw).le (detIRG s w hs hw).ge (detRTG s w hs hw).le (detTLG s w hs hw).le
      · exact corners_in s w hs (detLIB s w hs hw).le (detIRB s w hs hw).le (detRTB s w hs hw).le (detTLB s w hs hw).le
      · exact corners_in s w hs (detLIE s w hs hw).ge (detIRE s w hs hw).le (detRTE s w hs hw).le (detTLE s w hs hw).le
      · exact corners_in s w hs (by simp [pI,mul_comm]) (by simp [pI]) (detRTI s w hs hw).le (detTLI s w hs hw).le) (square_convex s)

theorem input_parameters :
    let rootOK (w:ℝ):Prop:=48*w^4+24*w^2-13=0∧48*w^5+24*w^3-13*w=0∧0.572≤w∧w≤0.573∧0.572^2≤w^2∧w^2≤0.573^2∧0.572^3≤w^3∧w^3≤0.573^3
    ∃ s w : ℝ, 0 < s ∧ rootOK w ∧
    3*w^2+3/4 = Real.sqrt 3 ∧ s^2 = 3*Real.sqrt 3/4 := by
  intro rootOK
  let u := Real.sqrt 3
  have us : u^2=3 := Real.sq_sqrt (by norm_num)
  have ul : 1.732 ≤ u := by nlinarith [show 0 ≤ u from Real.sqrt_nonneg _]
  have uh : u ≤ 1.733 := by nlinarith
  let w := Real.sqrt (u/3-1/4)
  have ws : w^2=u/3-1/4 := Real.sq_sqrt (by linarith)
  have wl : 0.572 ≤ w := by nlinarith [show 0 ≤ w from Real.sqrt_nonneg _]
  have wh : w ≤ 0.573 := by nlinarith
  have fourth : 48*w^4+24*w^2-13=0 := by
    rw [show w^4=(w^2)^2 by ring,ws]; linarith only [us]
  have fifth : 48*w^5+24*w^3-13*w=0 := by linarith only [congrArg (fun x => x*w) fourth]
  exact ⟨Real.sqrt (3*u/4),w,Real.sqrt_pos.mpr (by linarith),
    ⟨fourth,fifth,wl,wh,pow_le_pow_left₀ (by norm_num) wl 2,pow_le_pow_left₀ (by linarith) wh 2,
      pow_le_pow_left₀ (by norm_num) wl 3,pow_le_pow_left₀ (by linarith) wh 3⟩,
    show 3*w^2+3/4=u by linarith, Real.sq_sqrt (by linarith)⟩

theorem affine_rotate (a b x y : ℝ) (norm : a^2+b^2=1) :
    ∃ g : P ≃ᵢ P, ∀ p : P, g p =
      !₂[x+a*(p 0-1)-b*p 1,y+b*(p 0-1)+a*p 1] := by
  let f (p : P) : P := !₂[x+a*(p 0-1)-b*p 1,y+b*(p 0-1)+a*p 1]
  let r (q : P) : P := !₂[1+a*(q 0-x)+b*(q 1-y),a*(q 1-y)-b*(q 0-x)]
  have lf : Function.LeftInverse r f := by
    intro p; ext i; fin_cases i <;> simp [r,f] <;> ring_nf <;>
      rw [show a^2=1-b^2 by linarith] <;> ring
  have rf : Function.RightInverse r f := by
    intro p; ext i; fin_cases i <;> simp [r,f] <;> ring_nf <;>
      rw [show a^2=1-b^2 by linarith] <;> ring
  have iso : Isometry f := by
    apply Isometry.of_dist_eq
    intro p q
    have H : dist (f p) (f q)^2 = dist p q ^ 2 := by
      rw [dist_sq,dist_sq]; simp [f]; ring_nf; rw [show a^2=1-b^2 by linarith]; ring
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp H
  exact ⟨⟨⟨f,r,lf,rf⟩,iso⟩,fun p => rfl⟩

theorem oriented_triangle :
    let pA (s w:ℝ):P:=!₂[s*(-(w/2 + (3*w^2+3/4)/4)),s*(1-(1/4 + (3*w^2+3/4)*w/2))]
    let pB (s w:ℝ):P:=!₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pC (s w:ℝ):P:=!₂[s*(2*w-(w/2 + (3*w^2+3/4)/4)),s*(-(1/4 + (3*w^2+3/4)*w/2))]
    ∀ (s w : ℝ) (_hw : 3*w^2+3/4=Real.sqrt 3)
    (_hs : s^2=3*Real.sqrt 3/4),
    ∃ g : P ≃ᵢ P, g '' regularPolygon 3 = convexHull ℝ ({pA s w,pC s w,pB s w}:Set P) := by
  intro pA pB pC s w hw hs
  let u := Real.sqrt 3
  have hu : u^2=3 := Real.sq_sqrt (by norm_num)
  have hw' : w^2=u/3-1/4 := by change 3*w^2+3/4=u at hw; linarith
  have hs' : s^2=3*u/4 := hs
  have norm : (s*u/3)^2+(2*s*u*w/3)^2=1 := by
    ring_nf
    rw [hw',hs',hu]
    ring_nf
    rw [hu]
    norm_num
  obtain ⟨g,hg⟩ := affine_rotate _ _ (pB s w 0) (pB s w 1) norm
  refine ⟨g,?_⟩
  let F := g.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap
  have eq := F.image_convexHull (range fun i : Fin 3 => vertex 3 i.val)
  rw [← range_comp] at eq
  refine eq.trans (congrArg (convexHull ℝ) ?_)
  obtain ⟨h0,h1,h2⟩ := three_vertices
  have vv : (fun i : Fin 3 => g (vertex 3 i.val)) = ![pB s w,pA s w,pC s w] := by
    funext i; fin_cases i <;> ext j <;> fin_cases j <;>
      simp [hg,h0,h1,h2,pA,pB,pC,hw,show Real.sqrt 3 = u from rfl] <;>
      ring_nf <;> try rw [hu] <;> ring
  change range (fun i : Fin 3 => g (vertex 3 i.val)) = _
  rw [vv]
  ext p
  simp
  <;> tauto

theorem pullback {A B S : Set P} {k : ℕ} (f : P ≃ᵢ P) (eq : f '' A = B)
    (h : DissectsInto B S k) : DissectsInto A S k := by
  obtain ⟨C,g,good,allC,sep,allG,sepG⟩ := h
  have back (j : Fin k) : (f.trans (g j)) '' (f.symm '' C j) = g j '' C j := by
    rw [image_image]
    simp
  refine ⟨fun j => f.symm '' C j,fun j => f.trans (g j),
    fun j => image_piece f.symm (good j),?_,?_,?_,?_⟩
  · rw [←image_iUnion,allC,←eq,image_image]; simp
  · intro j l ne
    have I (p : Fin k) : interior (f.symm '' C p) = f.symm '' interior (C p) :=
      (f.symm.toHomeomorph.image_interior _).symm
    rw [I,I]
    exact Set.disjoint_image_of_injective f.symm.injective (sep ne)
  · simpa only [back] using allG
  · intro j l ne; rw [back,back]; exact sepG ne

theorem four_partition {U V X Y Z : Set P}
    (c : Z ⊆ U ∪ V ∪ (X ∪ Y)) (a : U ⊆ Z) (b : V ⊆ Z) (d : X ⊆ Z) (e : Y ⊆ Z) :
    (⋃ i : Fin 4, ![U,V,X,Y] i) = Z := by
  ext p
  simp only [mem_iUnion,Fin.exists_fin_succ]
  constructor
  · intro hp
    rcases hp with h|h|h|h|h
    · exact a h
    · exact b h
    · exact d h
    · exact e h
    · obtain ⟨i,_⟩ := h; exact Fin.elim0 i
  · intro hp
    rcases c hp with (h|h)|(h|h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))

theorem four_separate {U V X Y : Set P}
    (a : Disjoint (interior U) (interior V)) (b : Disjoint (interior U) (interior X))
    (c : Disjoint (interior U) (interior Y)) (d : Disjoint (interior V) (interior X))
    (e : Disjoint (interior V) (interior Y)) (f : Disjoint (interior X) (interior Y)) :
    Pairwise fun i j : Fin 4 => Disjoint (interior (![U,V,X,Y] i)) (interior (![U,V,X,Y] j)) := by
  intro i j ne
  fin_cases i <;> fin_cases j
  · exact (ne rfl).elim
  · exact a
  · exact b
  · exact c
  · exact a.symm
  · exact (ne rfl).elim
  · exact d
  · exact e
  · exact b.symm
  · exact d.symm
  · exact (ne rfl).elim
  · exact f
  · exact c.symm
  · exact e.symm
  · exact f.symm
  · exact (ne rfl).elim

theorem square_four :
    let pL (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pI (s _w:ℝ):P:=!₂[s*(1),s*(0)]
    let pR (s _w:ℝ):P:=!₂[s*(1),s*(1)]
    let pT (s _w:ℝ):P:=!₂[s*(0),s*(1)]
    ∀ (s w : ℝ) (_hs : 0 < s),
    square s ⊆ convexHull ℝ ({pL s w,pI s w,pR s w,pT s w}:Set P) := by
  intro pL pI pR pT s w hs
  rw [square_triangles hs]
  apply union_subset <;> apply convexHull_mono <;> rintro _ ⟨i,rfl⟩ <;>
    fin_cases i <;> simp [pL,pI,pR,pT]

theorem image_hull (g : P ≃ᵢ P) (X : Set P) :
    g '' convexHull ℝ X = convexHull ℝ (g '' X) :=
  g.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap.image_convexHull X

theorem move0 :
    let pA (s w:ℝ):P:=!₂[s*(-(w/2 + (3*w^2+3/4)/4)),s*(1-(1/4 + (3*w^2+3/4)*w/2))]
    let pB (s w:ℝ):P:=!₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pD (s _w:ℝ):P:=!₂[s*(0),s*(1/2)]
    let pJ (s w:ℝ):P:=!₂[s*(w-1),s*(0)]
    let pL (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pT (s _w:ℝ):P:=!₂[s*(0),s*(1)]
    let pF (s w:ℝ):P:=!₂[s*(1-w),s*(1)]
    ∀ (s w : ℝ),
    (IsometryEquiv.constVSub (pT s w) : P ≃ᵢ P) '' (convexHull ℝ ({(pA s w),(pJ s w),(pL s w),(pD s w)} : Set P)) = (convexHull ℝ ({(pB s w),(pF s w),(pT s w),(pD s w)} : Set P)) := by
  intro pA pB pD pJ pL pT pF s w
  rw [image_hull]
  apply congrArg (convexHull ℝ)
  let g : P ≃ᵢ P := IsometryEquiv.constVSub (pT s w)
  have e0 : g (pA s w) = (pB s w) := by
    change pT s w - (pA s w) = _
    ext j; fin_cases j <;> simp [pA,pB,pT] <;> ring
  have e1 : g (pJ s w) = (pF s w) := by
    change pT s w - (pJ s w) = _
    ext j; fin_cases j <;> simp [pJ,pF,pT] <;> ring
  have e2 : g (pL s w) = (pT s w) := by
    change pT s w - (pL s w) = _
    ext j; fin_cases j <;> simp [pL,pT] <;> ring
  have e3 : g (pD s w) = (pD s w) := by
    change pT s w - (pD s w) = _
    ext j; fin_cases j <;> simp [pD,pD,pT] <;> ring
  change g '' ({(pA s w),(pJ s w),(pL s w),(pD s w)} : Set P) = _
  simp only [Set.image_insert_eq,Set.image_singleton,e0,e1,e2,e3]

theorem move2 :
    let pJ (s w:ℝ):P:=!₂[s*(w-1),s*(0)]
    let pK (s w:ℝ):P:=!₂[s*(2*w-1),s*(-1/2)]
    let pM (s w:ℝ):P:=!₂[s*(2*w-1),s*(0)]
    let pR (s _w:ℝ):P:=!₂[s*(1),s*(1)]
    let pF (s w:ℝ):P:=!₂[s*(1-w),s*(1)]
    let pG (s _w:ℝ):P:=!₂[s*(1),s*(1/2)]
    ∀ (s w : ℝ),
    (IsometryEquiv.vaddConst (!₂[s*(2-2*w),s]:P) : P ≃ᵢ P) '' (convexHull ℝ ({(pJ s w),(pK s w),(pM s w)} : Set P)) = (convexHull ℝ ({(pF s w),(pG s w),(pR s w)} : Set P)) := by
  intro pJ pK pM pR pF pG s w
  rw [image_hull]
  apply congrArg (convexHull ℝ)
  let g : P ≃ᵢ P := IsometryEquiv.vaddConst (!₂[s*(2-2*w),s]:P)
  have e0 : g (pJ s w) = (pF s w) := by
    change (pJ s w) + (!₂[s*(2-2*w),s]:P) = _
    ext j; fin_cases j <;> simp [pJ,pF] <;> ring
  have e1 : g (pK s w) = (pG s w) := by
    change (pK s w) + (!₂[s*(2-2*w),s]:P) = _
    ext j; fin_cases j <;> simp [pK,pG] <;> ring
  have e2 : g (pM s w) = (pR s w) := by
    change (pM s w) + (!₂[s*(2-2*w),s]:P) = _
    ext j; fin_cases j <;> simp [pM,pR] <;> ring
  change g '' ({(pJ s w),(pK s w),(pM s w)} : Set P) = _
  simp only [Set.image_insert_eq,Set.image_singleton,e0,e1,e2]

theorem move3 :
    let pB (s w:ℝ):P:=!₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pC (s w:ℝ):P:=!₂[s*(2*w-(w/2 + (3*w^2+3/4)/4)),s*(-(1/4 + (3*w^2+3/4)*w/2))]
    let pE (s w:ℝ):P:=!₂[s*(w),s*(0)]
    let pK (s w:ℝ):P:=!₂[s*(2*w-1),s*(-1/2)]
    let pM (s w:ℝ):P:=!₂[s*(2*w-1),s*(0)]
    let pI (s _w:ℝ):P:=!₂[s*(1),s*(0)]
    let pG (s _w:ℝ):P:=!₂[s*(1),s*(1/2)]
    ∀ (s w : ℝ),
    (IsometryEquiv.constVSub (!₂[2*s*w,0]:P) : P ≃ᵢ P) '' (convexHull ℝ ({(pK s w),(pC s w),(pE s w),(pM s w)} : Set P)) = (convexHull ℝ ({(pG s w),(pB s w),(pE s w),(pI s w)} : Set P)) := by
  intro pB pC pE pK pM pI pG s w
  rw [image_hull]
  apply congrArg (convexHull ℝ)
  let g : P ≃ᵢ P := IsometryEquiv.constVSub (!₂[2*s*w,0]:P)
  have e0 : g (pK s w) = (pG s w) := by
    change (!₂[2*s*w,0]:P) - (pK s w) = _
    ext j; fin_cases j <;> simp [pK,pG] <;> ring
  have e1 : g (pC s w) = (pB s w) := by
    change (!₂[2*s*w,0]:P) - (pC s w) = _
    ext j; fin_cases j <;> simp [pC,pB] <;> ring
  have e2 : g (pE s w) = (pE s w) := by
    change (!₂[2*s*w,0]:P) - (pE s w) = _
    ext j; fin_cases j <;> simp [pE,pE] <;> ring
  have e3 : g (pM s w) = (pI s w) := by
    change (!₂[2*s*w,0]:P) - (pM s w) = _
    ext j; fin_cases j <;> simp [pM,pI] <;> ring
  change g '' ({(pK s w),(pC s w),(pE s w),(pM s w)} : Set P) = _
  simp only [Set.image_insert_eq,Set.image_singleton,e0,e1,e2,e3]

theorem glue_four {A B U V X Y U' X' Y' : Set P} {f g h : P ≃ᵢ P}
    (uf : f '' U = U') (xg : g '' X = X') (yh : h '' Y = Y')
    (u : IsPolygonalPiece U) (v : IsPolygonalPiece V) (x : IsPolygonalPiece X) (y : IsPolygonalPiece Y)
    (src : (⋃ i : Fin 4, ![U,V,X,Y] i) = A)
    (sp : Pairwise fun i j : Fin 4 => Disjoint (interior (![U,V,X,Y] i)) (interior (![U,V,X,Y] j)))
    (dst : (⋃ i : Fin 4, ![U',V,X',Y'] i) = B)
    (dp : Pairwise fun i j : Fin 4 => Disjoint (interior (![U',V,X',Y'] i)) (interior (![U',V,X',Y'] j))) :
    DissectsInto A B 4 := by
  let C : Fin 4 → Set P := ![U,V,X,Y]
  let T : Fin 4 → Set P := ![U',V,X',Y']
  let G : Fin 4 → P ≃ᵢ P := ![f,IsometryEquiv.refl P,g,h]
  have eqG (i : Fin 4) : G i '' C i = T i := by
    fin_cases i
    · exact uf
    · exact Set.image_id V
    · exact xg
    · exact yh
  refine ⟨C,G,?_,src,sp,?_,?_⟩
  · intro j
    fin_cases j
    · exact u
    · exact v
    · exact x
    · exact y
  · simp only [eqG]; exact dst
  · intro i j ne
    rw [eqG,eqG]; exact dp ne

/- Dudeney's four-piece construction in the official circumradius-one model. -/
set_option maxHeartbeats 350000 in
theorem triangle_four : ∃ s : ℝ, 0 < s ∧ DissectsInto (regularPolygon 3) (square s) 4 := by
  obtain ⟨s,w,hs,hw,eq,side⟩ := input_parameters
  obtain ⟨f,orient⟩ := oriented_triangle s w eq side
  refine ⟨s,hs,pullback f orient ?_⟩
  refine glue_four (move0 s w) (move2 s w) (move3 s w)
    (good0 s w hs hw) (good1 s w hs hw) (good2 s w hs hw) (good3 s w hs hw) ?_ ?_ ?_ ?_
  · apply four_partition _ (inside0 s w hs hw) (inside1 s w hs hw) (inside2 s w hs hw) (inside3 s w hs hw)
    exact (cut0 s w hs hw).trans (union_subset_union (cut1 s w hs hw) (cut2 s w hs hw))
  · exact four_separate (src01 s w hs hw)
      (src02 s w hs hw)
      (src03 s w hs hw)
      (src12 s w hs hw)
      (src13 s w hs hw)
      (src23 s w hs hw)
  · apply four_partition _ (fits0 s w hs hw) (fits1 s w hs hw) (fits2 s w hs hw) (fits3 s w hs hw)
    intro z hz
    rcases cut3 s w hs hw (square_four s w hs hz) with u|v
    · rcases cut4 s w hs hw u with a|b
      · exact Or.inl (cut5 s w hs hw a)
      · exact Or.inr (Or.inr b)
    · exact Or.inr (Or.inl v)
  · exact four_separate (dst01 s w hs hw)
      (dst02 s w hs hw)
      (dst03 s w hs hw)
      (dst12 s w hs hw)
      (dst13 s w hs hw)
      (dst23 s w hs hw)

end Dudeney

theorem triangle_interval : 3 ≤ a 3 ∧ a 3 ≤ 4 := by
  let S := {k : ℕ | ∃ s : ℝ, 0 < s ∧ DissectsInto (regularPolygon 3) (square s) k}
  have known : 4 ∈ S := Dudeney.triangle_four
  change 3 ≤ sInf S ∧ sInf S ≤ 4
  refine ⟨?_,Nat.sInf_le known⟩
  obtain ⟨s,hs,h⟩ := show sInf S ∈ S from Nat.sInf_mem ⟨_,known⟩
  exact atLeastThree (Or.inl rfl) hs h

/- A five-piece regular hexagon dissection. In source coordinates take the
height of the rectangular strip to be 1. Its width is r = 1 + w^2.
The target is normalized by a scale factor c, with c^2*r = 1.
The triangle HNK and the quadrilaterals FJKN, IFNH meet at N. -/
namespace Hexagon
open Dudeney Real

theorem hex_corners :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let pI (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pJ (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    let pK (s w:ℝ):P:=!₂[s*((1+w^2)),s*((1+w^2))]
    let pT (s w:ℝ):P:=!₂[s*(0),s*((1+w^2))]
    ∀ (s w : ℝ) (_hs : 0 < s) {z : P}
    (_a : 0 ≤ turn (pI s w) (pJ s w) z) (_b : 0 ≤ turn (pJ s w) (pK s w) z)
    (_c : 0 ≤ turn (pK s w) (pT s w) z) (_d : 0 ≤ turn (pT s w) (pI s w) z),
    z ∈ square (s*(1+w^2)) := by
  intro turn pI pJ pK pT s w hs z a b c d
  simp [pI,pJ,pK,pT,turn] at a b c d
  change 0 ≤ z 0 ∧ z 0 ≤ s*(1+w^2) ∧ 0 ≤ z 1 ∧ z 1 ≤ s*(1+w^2)
  have ht : 0 < s*(1+w^2) := by positivity
  generalize s*(1+w^2) = t at *
  exact ⟨by nlinarith,by nlinarith,by nlinarith,by nlinarith⟩

theorem detACE :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pA (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pC (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    let pE (s w:ℝ):P:=!₂[s*((1+w^2)),s*(2/3)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pA s w) (pC s w) (pE s w) := by
  intro turn rootOK pA pC pE s w hs hw
  unfold pA pC pE
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detACB :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pA (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pC (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    let pB (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(1)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pA s w) (pC s w) (pB s w) := by
  intro turn rootOK pA pC pB s w hs hw
  unfold pA pC pB
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detACD :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pA (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pC (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    let pD (s _w:ℝ):P:=!₂[s*(0),s*(2/3)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pA s w) (pC s w) (pD s w) := by
  intro turn rootOK pA pC pD s w hs hw
  unfold pA pC pD
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detCAO :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pA (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pO (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(-1/3)]
    let pC (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pC s w) (pA s w) (pO s w) := by
  intro turn rootOK pA pO pC s w hs hw
  unfold pC pA pO
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detAOC :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pA (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pO (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(-1/3)]
    let pC (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pA s w) (pO s w) (pC s w) := by
  intro turn rootOK pA pO pC s w hs hw
  unfold pA pO pC
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detAOE :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pA (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pO (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(-1/3)]
    let pE (s w:ℝ):P:=!₂[s*((1+w^2)),s*(2/3)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pA s w) (pO s w) (pE s w) := by
  intro turn rootOK pA pO pE s w hs hw
  unfold pA pO pE
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detAOB :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pA (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pO (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(-1/3)]
    let pB (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(1)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pA s w) (pO s w) (pB s w) := by
  intro turn rootOK pA pO pB s w hs hw
  unfold pA pO pB
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detAOD :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pA (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pO (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(-1/3)]
    let pD (s _w:ℝ):P:=!₂[s*(0),s*(2/3)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pA s w) (pO s w) (pD s w) := by
  intro turn rootOK pA pO pD s w hs hw
  unfold pA pO pD
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detOCA :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pA (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pO (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(-1/3)]
    let pC (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pO s w) (pC s w) (pA s w) := by
  intro turn rootOK pA pO pC s w hs hw
  unfold pO pC pA
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detOCE :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pO (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(-1/3)]
    let pC (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    let pE (s w:ℝ):P:=!₂[s*((1+w^2)),s*(2/3)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pO s w) (pC s w) (pE s w) := by
  intro turn rootOK pO pC pE s w hs hw
  unfold pO pC pE
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detOCB :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pO (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(-1/3)]
    let pC (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    let pB (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(1)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pO s w) (pC s w) (pB s w) := by
  intro turn rootOK pO pC pB s w hs hw
  unfold pO pC pB
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detOCD :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pO (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(-1/3)]
    let pC (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    let pD (s _w:ℝ):P:=!₂[s*(0),s*(2/3)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pO s w) (pC s w) (pD s w) := by
  intro turn rootOK pO pC pD s w hs hw
  unfold pO pC pD
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detQBA :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pA (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pB (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(1)]
    let pQ (s w:ℝ):P:=!₂[s*(((1+w^2)/2-w)),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pQ s w) (pB s w) (pA s w) := by
  intro turn rootOK pA pB pQ s w hs hw
  unfold pQ pB pA
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detQBD :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pB (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(1)]
    let pD (s _w:ℝ):P:=!₂[s*(0),s*(2/3)]
    let pQ (s w:ℝ):P:=!₂[s*(((1+w^2)/2-w)),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pQ s w) (pB s w) (pD s w) := by
  intro turn rootOK pB pD pQ s w hs hw
  unfold pQ pB pD
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detBQC :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pC (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    let pB (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(1)]
    let pQ (s w:ℝ):P:=!₂[s*(((1+w^2)/2-w)),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pB s w) (pQ s w) (pC s w) := by
  intro turn rootOK pC pB pQ s w hs hw
  unfold pB pQ pC
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detBQE :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pE (s w:ℝ):P:=!₂[s*((1+w^2)),s*(2/3)]
    let pB (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(1)]
    let pQ (s w:ℝ):P:=!₂[s*(((1+w^2)/2-w)),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pB s w) (pQ s w) (pE s w) := by
  intro turn rootOK pE pB pQ s w hs hw
  unfold pB pQ pE
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detACQ :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pA (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pC (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    let pQ (s w:ℝ):P:=!₂[s*(((1+w^2)/2-w)),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    turn (pA s w) (pC s w) (pQ s w) = 0 := by
  intro turn rootOK pA pC pQ s w hs hw
  unfold pA pC pQ
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  rw [mul_eq_zero]; right
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detEBA :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pA (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pE (s w:ℝ):P:=!₂[s*((1+w^2)),s*(2/3)]
    let pB (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(1)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pE s w) (pB s w) (pA s w) := by
  intro turn rootOK pA pE pB s w hs hw
  unfold pE pB pA
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detEBQ :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pE (s w:ℝ):P:=!₂[s*((1+w^2)),s*(2/3)]
    let pB (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(1)]
    let pQ (s w:ℝ):P:=!₂[s*(((1+w^2)/2-w)),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pE s w) (pB s w) (pQ s w) := by
  intro turn rootOK pE pB pQ s w hs hw
  unfold pE pB pQ
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detEBD :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pE (s w:ℝ):P:=!₂[s*((1+w^2)),s*(2/3)]
    let pB (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(1)]
    let pD (s _w:ℝ):P:=!₂[s*(0),s*(2/3)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pE s w) (pB s w) (pD s w) := by
  intro turn rootOK pE pB pD s w hs hw
  unfold pE pB pD
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detEBC :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pC (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    let pE (s w:ℝ):P:=!₂[s*((1+w^2)),s*(2/3)]
    let pB (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(1)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pE s w) (pB s w) (pC s w) := by
  intro turn rootOK pC pE pB s w hs hw
  unfold pE pB pC
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detQYA :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pA (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pQ (s w:ℝ):P:=!₂[s*(((1+w^2)/2-w)),s*(0)]
    let pY (s w:ℝ):P:=!₂[s*(0),s*(w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pQ s w) (pY s w) (pA s w) := by
  intro turn rootOK pA pQ pY s w hs hw
  unfold pQ pY pA
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detYQB :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pB (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(1)]
    let pQ (s w:ℝ):P:=!₂[s*(((1+w^2)/2-w)),s*(0)]
    let pY (s w:ℝ):P:=!₂[s*(0),s*(w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pY s w) (pQ s w) (pB s w) := by
  intro turn rootOK pB pQ pY s w hs hw
  unfold pY pQ pB
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detYQD :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pD (s _w:ℝ):P:=!₂[s*(0),s*(2/3)]
    let pQ (s w:ℝ):P:=!₂[s*(((1+w^2)/2-w)),s*(0)]
    let pY (s w:ℝ):P:=!₂[s*(0),s*(w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pY s w) (pQ s w) (pD s w) := by
  intro turn rootOK pD pQ pY s w hs hw
  unfold pY pQ pD
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detAQY :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pA (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pQ (s w:ℝ):P:=!₂[s*(((1+w^2)/2-w)),s*(0)]
    let pY (s w:ℝ):P:=!₂[s*(0),s*(w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pA s w) (pQ s w) (pY s w) := by
  intro turn rootOK pA pQ pY s w hs hw
  unfold pA pQ pY
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detAQB :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pA (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pB (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(1)]
    let pQ (s w:ℝ):P:=!₂[s*(((1+w^2)/2-w)),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pA s w) (pQ s w) (pB s w) := by
  intro turn rootOK pA pB pQ s w hs hw
  unfold pA pQ pB
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detAQD :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pA (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pD (s _w:ℝ):P:=!₂[s*(0),s*(2/3)]
    let pQ (s w:ℝ):P:=!₂[s*(((1+w^2)/2-w)),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pA s w) (pQ s w) (pD s w) := by
  intro turn rootOK pA pD pQ s w hs hw
  unfold pA pQ pD
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detDAQ :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pA (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pD (s _w:ℝ):P:=!₂[s*(0),s*(2/3)]
    let pQ (s w:ℝ):P:=!₂[s*(((1+w^2)/2-w)),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pD s w) (pA s w) (pQ s w) := by
  intro turn rootOK pA pD pQ s w hs hw
  unfold pD pA pQ
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detDAY :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pA (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pD (s _w:ℝ):P:=!₂[s*(0),s*(2/3)]
    let pY (s w:ℝ):P:=!₂[s*(0),s*(w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    turn (pD s w) (pA s w) (pY s w) = 0 := by
  intro turn rootOK pA pD pY s w hs hw
  unfold pD pA pY
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  rw [mul_eq_zero]; right
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detDAB :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pA (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pB (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(1)]
    let pD (s _w:ℝ):P:=!₂[s*(0),s*(2/3)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pD s w) (pA s w) (pB s w) := by
  intro turn rootOK pA pB pD s w hs hw
  unfold pD pA pB
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detZSQ :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pQ (s w:ℝ):P:=!₂[s*(((1+w^2)/2-w)),s*(0)]
    let pS (s w:ℝ):P:=!₂[s*(((1+w^2)/2-w)+w^2),s*(w)]
    let pZ (s w:ℝ):P:=!₂[s*((1+w^2)),s*(w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pZ s w) (pS s w) (pQ s w) := by
  intro turn rootOK pQ pS pZ s w hs hw
  unfold pZ pS pQ
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detZSC :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pC (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    let pS (s w:ℝ):P:=!₂[s*(((1+w^2)/2-w)+w^2),s*(w)]
    let pZ (s w:ℝ):P:=!₂[s*((1+w^2)),s*(w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pZ s w) (pS s w) (pC s w) := by
  intro turn rootOK pC pS pZ s w hs hw
  unfold pZ pS pC
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detSZE :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pE (s w:ℝ):P:=!₂[s*((1+w^2)),s*(2/3)]
    let pS (s w:ℝ):P:=!₂[s*(((1+w^2)/2-w)+w^2),s*(w)]
    let pZ (s w:ℝ):P:=!₂[s*((1+w^2)),s*(w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pS s w) (pZ s w) (pE s w) := by
  intro turn rootOK pE pS pZ s w hs hw
  unfold pS pZ pE
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detSZB :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pB (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(1)]
    let pS (s w:ℝ):P:=!₂[s*(((1+w^2)/2-w)+w^2),s*(w)]
    let pZ (s w:ℝ):P:=!₂[s*((1+w^2)),s*(w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pS s w) (pZ s w) (pB s w) := by
  intro turn rootOK pB pS pZ s w hs hw
  unfold pS pZ pB
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detCEQ :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pC (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    let pE (s w:ℝ):P:=!₂[s*((1+w^2)),s*(2/3)]
    let pQ (s w:ℝ):P:=!₂[s*(((1+w^2)/2-w)),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pC s w) (pE s w) (pQ s w) := by
  intro turn rootOK pC pE pQ s w hs hw
  unfold pC pE pQ
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detCEZ :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pC (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    let pE (s w:ℝ):P:=!₂[s*((1+w^2)),s*(2/3)]
    let pZ (s w:ℝ):P:=!₂[s*((1+w^2)),s*(w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    turn (pC s w) (pE s w) (pZ s w) = 0 := by
  intro turn rootOK pC pE pZ s w hs hw
  unfold pC pE pZ
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  rw [mul_eq_zero]; right
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detCES :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pC (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    let pE (s w:ℝ):P:=!₂[s*((1+w^2)),s*(2/3)]
    let pS (s w:ℝ):P:=!₂[s*(((1+w^2)/2-w)+w^2),s*(w)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pC s w) (pE s w) (pS s w) := by
  intro turn rootOK pC pE pS s w hs hw
  unfold pC pE pS
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detCEB :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pC (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    let pE (s w:ℝ):P:=!₂[s*((1+w^2)),s*(2/3)]
    let pB (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(1)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pC s w) (pE s w) (pB s w) := by
  intro turn rootOK pC pE pB s w hs hw
  unfold pC pE pB
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detBQZ :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pB (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(1)]
    let pQ (s w:ℝ):P:=!₂[s*(((1+w^2)/2-w)),s*(0)]
    let pZ (s w:ℝ):P:=!₂[s*((1+w^2)),s*(w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pB s w) (pQ s w) (pZ s w) := by
  intro turn rootOK pB pQ pZ s w hs hw
  unfold pB pQ pZ
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detBQS :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pB (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(1)]
    let pQ (s w:ℝ):P:=!₂[s*(((1+w^2)/2-w)),s*(0)]
    let pS (s w:ℝ):P:=!₂[s*(((1+w^2)/2-w)+w^2),s*(w)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    turn (pB s w) (pQ s w) (pS s w) = 0 := by
  intro turn rootOK pB pQ pS s w hs hw
  unfold pB pQ pS
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  rw [mul_eq_zero]; right
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detKHI :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pI (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pK (s w:ℝ):P:=!₂[s*((1+w^2)),s*((1+w^2))]
    let pH (s w:ℝ):P:=!₂[s*(0),s*((1+w^2)*(1-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pK s w) (pH s w) (pI s w) := by
  intro turn rootOK pI pK pH s w hs hw
  unfold pK pH pI
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detKHJ :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pJ (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    let pK (s w:ℝ):P:=!₂[s*((1+w^2)),s*((1+w^2))]
    let pH (s w:ℝ):P:=!₂[s*(0),s*((1+w^2)*(1-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pK s w) (pH s w) (pJ s w) := by
  intro turn rootOK pJ pK pH s w hs hw
  unfold pK pH pJ
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detHKT :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pK (s w:ℝ):P:=!₂[s*((1+w^2)),s*((1+w^2))]
    let pT (s w:ℝ):P:=!₂[s*(0),s*((1+w^2))]
    let pH (s w:ℝ):P:=!₂[s*(0),s*((1+w^2)*(1-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pH s w) (pK s w) (pT s w) := by
  intro turn rootOK pK pT pH s w hs hw
  unfold pH pK pT
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detJKI :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pI (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pJ (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    let pK (s w:ℝ):P:=!₂[s*((1+w^2)),s*((1+w^2))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pJ s w) (pK s w) (pI s w) := by
  intro turn rootOK pI pJ pK s w hs hw
  unfold pJ pK pI
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detJKH :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pJ (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    let pK (s w:ℝ):P:=!₂[s*((1+w^2)),s*((1+w^2))]
    let pH (s w:ℝ):P:=!₂[s*(0),s*((1+w^2)*(1-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pJ s w) (pK s w) (pH s w) := by
  intro turn rootOK pJ pK pH s w hs hw
  unfold pJ pK pH
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detJKT :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pJ (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    let pK (s w:ℝ):P:=!₂[s*((1+w^2)),s*((1+w^2))]
    let pT (s w:ℝ):P:=!₂[s*(0),s*((1+w^2))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pJ s w) (pK s w) (pT s w) := by
  intro turn rootOK pJ pK pT s w hs hw
  unfold pJ pK pT
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detTIJ :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pI (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pJ (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    let pT (s w:ℝ):P:=!₂[s*(0),s*((1+w^2))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pT s w) (pI s w) (pJ s w) := by
  intro turn rootOK pI pJ pT s w hs hw
  unfold pT pI pJ
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detTIK :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pI (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pK (s w:ℝ):P:=!₂[s*((1+w^2)),s*((1+w^2))]
    let pT (s w:ℝ):P:=!₂[s*(0),s*((1+w^2))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pT s w) (pI s w) (pK s w) := by
  intro turn rootOK pI pK pT s w hs hw
  unfold pT pI pK
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detTIH :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pI (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pT (s w:ℝ):P:=!₂[s*(0),s*((1+w^2))]
    let pH (s w:ℝ):P:=!₂[s*(0),s*((1+w^2)*(1-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    turn (pT s w) (pI s w) (pH s w) = 0 := by
  intro turn rootOK pI pT pH s w hs hw
  unfold pT pI pH
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  rw [mul_eq_zero]; right
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detGPK :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pK (s w:ℝ):P:=!₂[s*((1+w^2)),s*((1+w^2))]
    let pG (s w:ℝ):P:=!₂[s*((1+w^2)*(1-((1+w^2)/2-w))),s*((1+w^2))]
    let pP (s w:ℝ):P:=!₂[s*((1+w^2)-((1+w^2)/2-w)),s*((1+w^2)-w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pG s w) (pP s w) (pK s w) := by
  intro turn rootOK pK pG pP s w hs hw
  unfold pG pP pK
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detPGH :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pG (s w:ℝ):P:=!₂[s*((1+w^2)*(1-((1+w^2)/2-w))),s*((1+w^2))]
    let pH (s w:ℝ):P:=!₂[s*(0),s*((1+w^2)*(1-w))]
    let pP (s w:ℝ):P:=!₂[s*((1+w^2)-((1+w^2)/2-w)),s*((1+w^2)-w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pP s w) (pG s w) (pH s w) := by
  intro turn rootOK pG pH pP s w hs hw
  unfold pP pG pH
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detPGT :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pG (s w:ℝ):P:=!₂[s*((1+w^2)*(1-((1+w^2)/2-w))),s*((1+w^2))]
    let pT (s w:ℝ):P:=!₂[s*(0),s*((1+w^2))]
    let pP (s w:ℝ):P:=!₂[s*((1+w^2)-((1+w^2)/2-w)),s*((1+w^2)-w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pP s w) (pG s w) (pT s w) := by
  intro turn rootOK pG pT pP s w hs hw
  unfold pP pG pT
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detKTP :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pK (s w:ℝ):P:=!₂[s*((1+w^2)),s*((1+w^2))]
    let pT (s w:ℝ):P:=!₂[s*(0),s*((1+w^2))]
    let pP (s w:ℝ):P:=!₂[s*((1+w^2)-((1+w^2)/2-w)),s*((1+w^2)-w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pK s w) (pT s w) (pP s w) := by
  intro turn rootOK pK pT pP s w hs hw
  unfold pK pT pP
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detKTG :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pK (s w:ℝ):P:=!₂[s*((1+w^2)),s*((1+w^2))]
    let pG (s w:ℝ):P:=!₂[s*((1+w^2)*(1-((1+w^2)/2-w))),s*((1+w^2))]
    let pT (s w:ℝ):P:=!₂[s*(0),s*((1+w^2))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    turn (pK s w) (pT s w) (pG s w) = 0 := by
  intro turn rootOK pK pG pT s w hs hw
  unfold pK pT pG
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  rw [mul_eq_zero]; right
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detKTH :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pK (s w:ℝ):P:=!₂[s*((1+w^2)),s*((1+w^2))]
    let pT (s w:ℝ):P:=!₂[s*(0),s*((1+w^2))]
    let pH (s w:ℝ):P:=!₂[s*(0),s*((1+w^2)*(1-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pK s w) (pT s w) (pH s w) := by
  intro turn rootOK pK pT pH s w hs hw
  unfold pK pT pH
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detHKP :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pK (s w:ℝ):P:=!₂[s*((1+w^2)),s*((1+w^2))]
    let pH (s w:ℝ):P:=!₂[s*(0),s*((1+w^2)*(1-w))]
    let pP (s w:ℝ):P:=!₂[s*((1+w^2)-((1+w^2)/2-w)),s*((1+w^2)-w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    turn (pH s w) (pK s w) (pP s w) = 0 := by
  intro turn rootOK pK pH pP s w hs hw
  unfold pH pK pP
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  rw [mul_eq_zero]; right
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detHKG :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pK (s w:ℝ):P:=!₂[s*((1+w^2)),s*((1+w^2))]
    let pG (s w:ℝ):P:=!₂[s*((1+w^2)*(1-((1+w^2)/2-w))),s*((1+w^2))]
    let pH (s w:ℝ):P:=!₂[s*(0),s*((1+w^2)*(1-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pH s w) (pK s w) (pG s w) := by
  intro turn rootOK pK pG pH s w hs hw
  unfold pH pK pG
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detACY :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pA (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pC (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    let pY (s w:ℝ):P:=!₂[s*(0),s*(w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pA s w) (pC s w) (pY s w) := by
  intro turn rootOK pA pC pY s w hs hw
  unfold pA pC pY
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detACZ :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pA (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pC (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    let pZ (s w:ℝ):P:=!₂[s*((1+w^2)),s*(w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pA s w) (pC s w) (pZ s w) := by
  intro turn rootOK pA pC pZ s w hs hw
  unfold pA pC pZ
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detACS :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pA (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pC (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    let pS (s w:ℝ):P:=!₂[s*(((1+w^2)/2-w)+w^2),s*(w)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pA s w) (pC s w) (pS s w) := by
  intro turn rootOK pA pC pS s w hs hw
  unfold pA pC pS
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detYQC :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pC (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    let pQ (s w:ℝ):P:=!₂[s*(((1+w^2)/2-w)),s*(0)]
    let pY (s w:ℝ):P:=!₂[s*(0),s*(w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pY s w) (pQ s w) (pC s w) := by
  intro turn rootOK pC pQ pY s w hs hw
  unfold pY pQ pC
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detYQZ :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pQ (s w:ℝ):P:=!₂[s*(((1+w^2)/2-w)),s*(0)]
    let pY (s w:ℝ):P:=!₂[s*(0),s*(w*((1+w^2)/2-w))]
    let pZ (s w:ℝ):P:=!₂[s*((1+w^2)),s*(w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pY s w) (pQ s w) (pZ s w) := by
  intro turn rootOK pQ pY pZ s w hs hw
  unfold pY pQ pZ
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detYQS :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pQ (s w:ℝ):P:=!₂[s*(((1+w^2)/2-w)),s*(0)]
    let pS (s w:ℝ):P:=!₂[s*(((1+w^2)/2-w)+w^2),s*(w)]
    let pY (s w:ℝ):P:=!₂[s*(0),s*(w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pY s w) (pQ s w) (pS s w) := by
  intro turn rootOK pQ pS pY s w hs hw
  unfold pY pQ pS
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detYQE :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pE (s w:ℝ):P:=!₂[s*((1+w^2)),s*(2/3)]
    let pQ (s w:ℝ):P:=!₂[s*(((1+w^2)/2-w)),s*(0)]
    let pY (s w:ℝ):P:=!₂[s*(0),s*(w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pY s w) (pQ s w) (pE s w) := by
  intro turn rootOK pE pQ pY s w hs hw
  unfold pY pQ pE
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detQBY :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pB (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(1)]
    let pQ (s w:ℝ):P:=!₂[s*(((1+w^2)/2-w)),s*(0)]
    let pY (s w:ℝ):P:=!₂[s*(0),s*(w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pQ s w) (pB s w) (pY s w) := by
  intro turn rootOK pB pQ pY s w hs hw
  unfold pQ pB pY
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detKHN :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pK (s w:ℝ):P:=!₂[s*((1+w^2)),s*((1+w^2))]
    let pH (s w:ℝ):P:=!₂[s*(0),s*((1+w^2)*(1-w))]
    let pN (s w:ℝ):P:=!₂[s*((1+w^2)-2/3*w-((1+w^2)/2-w)),s*(2/3-w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pK s w) (pH s w) (pN s w) := by
  intro turn rootOK pK pH pN s w hs hw
  unfold pK pH pN
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detNKH :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pK (s w:ℝ):P:=!₂[s*((1+w^2)),s*((1+w^2))]
    let pH (s w:ℝ):P:=!₂[s*(0),s*((1+w^2)*(1-w))]
    let pN (s w:ℝ):P:=!₂[s*((1+w^2)-2/3*w-((1+w^2)/2-w)),s*(2/3-w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pN s w) (pK s w) (pH s w) := by
  intro turn rootOK pK pH pN s w hs hw
  unfold pN pK pH
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detKNF :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pF (s w:ℝ):P:=!₂[s*((1+w^2)*(1-((1+w^2)/2-w))),s*(0)]
    let pK (s w:ℝ):P:=!₂[s*((1+w^2)),s*((1+w^2))]
    let pN (s w:ℝ):P:=!₂[s*((1+w^2)-2/3*w-((1+w^2)/2-w)),s*(2/3-w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pK s w) (pN s w) (pF s w) := by
  intro turn rootOK pF pK pN s w hs hw
  unfold pK pN pF
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detKNJ :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pJ (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    let pK (s w:ℝ):P:=!₂[s*((1+w^2)),s*((1+w^2))]
    let pN (s w:ℝ):P:=!₂[s*((1+w^2)-2/3*w-((1+w^2)/2-w)),s*(2/3-w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pK s w) (pN s w) (pJ s w) := by
  intro turn rootOK pJ pK pN s w hs hw
  unfold pK pN pJ
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detHNK :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pK (s w:ℝ):P:=!₂[s*((1+w^2)),s*((1+w^2))]
    let pH (s w:ℝ):P:=!₂[s*(0),s*((1+w^2)*(1-w))]
    let pN (s w:ℝ):P:=!₂[s*((1+w^2)-2/3*w-((1+w^2)/2-w)),s*(2/3-w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pH s w) (pN s w) (pK s w) := by
  intro turn rootOK pK pH pN s w hs hw
  unfold pH pN pK
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detNHI :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pI (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pH (s w:ℝ):P:=!₂[s*(0),s*((1+w^2)*(1-w))]
    let pN (s w:ℝ):P:=!₂[s*((1+w^2)-2/3*w-((1+w^2)/2-w)),s*(2/3-w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pN s w) (pH s w) (pI s w) := by
  intro turn rootOK pI pH pN s w hs hw
  unfold pN pH pI
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detNHF :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pF (s w:ℝ):P:=!₂[s*((1+w^2)*(1-((1+w^2)/2-w))),s*(0)]
    let pH (s w:ℝ):P:=!₂[s*(0),s*((1+w^2)*(1-w))]
    let pN (s w:ℝ):P:=!₂[s*((1+w^2)-2/3*w-((1+w^2)/2-w)),s*(2/3-w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pN s w) (pH s w) (pF s w) := by
  intro turn rootOK pF pH pN s w hs hw
  unfold pN pH pF
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detPKG :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pK (s w:ℝ):P:=!₂[s*((1+w^2)),s*((1+w^2))]
    let pG (s w:ℝ):P:=!₂[s*((1+w^2)*(1-((1+w^2)/2-w))),s*((1+w^2))]
    let pP (s w:ℝ):P:=!₂[s*((1+w^2)-((1+w^2)/2-w)),s*((1+w^2)-w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pP s w) (pK s w) (pG s w) := by
  intro turn rootOK pK pG pP s w hs hw
  unfold pP pK pG
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detKPF :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pF (s w:ℝ):P:=!₂[s*((1+w^2)*(1-((1+w^2)/2-w))),s*(0)]
    let pK (s w:ℝ):P:=!₂[s*((1+w^2)),s*((1+w^2))]
    let pP (s w:ℝ):P:=!₂[s*((1+w^2)-((1+w^2)/2-w)),s*((1+w^2)-w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pK s w) (pP s w) (pF s w) := by
  intro turn rootOK pF pK pP s w hs hw
  unfold pK pP pF
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detKPJ :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pJ (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    let pK (s w:ℝ):P:=!₂[s*((1+w^2)),s*((1+w^2))]
    let pP (s w:ℝ):P:=!₂[s*((1+w^2)-((1+w^2)/2-w)),s*((1+w^2)-w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pK s w) (pP s w) (pJ s w) := by
  intro turn rootOK pJ pK pP s w hs hw
  unfold pK pP pJ
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detKPN :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pK (s w:ℝ):P:=!₂[s*((1+w^2)),s*((1+w^2))]
    let pP (s w:ℝ):P:=!₂[s*((1+w^2)-((1+w^2)/2-w)),s*((1+w^2)-w*((1+w^2)/2-w))]
    let pN (s w:ℝ):P:=!₂[s*((1+w^2)-2/3*w-((1+w^2)/2-w)),s*(2/3-w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pK s w) (pP s w) (pN s w) := by
  intro turn rootOK pK pP pN s w hs hw
  unfold pK pP pN
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detKPI :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pI (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pK (s w:ℝ):P:=!₂[s*((1+w^2)),s*((1+w^2))]
    let pP (s w:ℝ):P:=!₂[s*((1+w^2)-((1+w^2)/2-w)),s*((1+w^2)-w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pK s w) (pP s w) (pI s w) := by
  intro turn rootOK pI pK pP s w hs hw
  unfold pK pP pI
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detKPH :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pK (s w:ℝ):P:=!₂[s*((1+w^2)),s*((1+w^2))]
    let pH (s w:ℝ):P:=!₂[s*(0),s*((1+w^2)*(1-w))]
    let pP (s w:ℝ):P:=!₂[s*((1+w^2)-((1+w^2)/2-w)),s*((1+w^2)-w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    turn (pK s w) (pP s w) (pH s w) = 0 := by
  intro turn rootOK pK pH pP s w hs hw
  unfold pK pP pH
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  rw [mul_eq_zero]; right
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detNKP :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pK (s w:ℝ):P:=!₂[s*((1+w^2)),s*((1+w^2))]
    let pP (s w:ℝ):P:=!₂[s*((1+w^2)-((1+w^2)/2-w)),s*((1+w^2)-w*((1+w^2)/2-w))]
    let pN (s w:ℝ):P:=!₂[s*((1+w^2)-2/3*w-((1+w^2)/2-w)),s*(2/3-w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pN s w) (pK s w) (pP s w) := by
  intro turn rootOK pK pP pN s w hs hw
  unfold pN pK pP
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detNKG :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pK (s w:ℝ):P:=!₂[s*((1+w^2)),s*((1+w^2))]
    let pG (s w:ℝ):P:=!₂[s*((1+w^2)*(1-((1+w^2)/2-w))),s*((1+w^2))]
    let pN (s w:ℝ):P:=!₂[s*((1+w^2)-2/3*w-((1+w^2)/2-w)),s*(2/3-w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pN s w) (pK s w) (pG s w) := by
  intro turn rootOK pK pG pN s w hs hw
  unfold pN pK pG
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detNKT :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pK (s w:ℝ):P:=!₂[s*((1+w^2)),s*((1+w^2))]
    let pT (s w:ℝ):P:=!₂[s*(0),s*((1+w^2))]
    let pN (s w:ℝ):P:=!₂[s*((1+w^2)-2/3*w-((1+w^2)/2-w)),s*(2/3-w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pN s w) (pK s w) (pT s w) := by
  intro turn rootOK pK pT pN s w hs hw
  unfold pN pK pT
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detNFJ :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pF (s w:ℝ):P:=!₂[s*((1+w^2)*(1-((1+w^2)/2-w))),s*(0)]
    let pJ (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    let pN (s w:ℝ):P:=!₂[s*((1+w^2)-2/3*w-((1+w^2)/2-w)),s*(2/3-w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pN s w) (pF s w) (pJ s w) := by
  intro turn rootOK pF pJ pN s w hs hw
  unfold pN pF pJ
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detNFK :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pF (s w:ℝ):P:=!₂[s*((1+w^2)*(1-((1+w^2)/2-w))),s*(0)]
    let pK (s w:ℝ):P:=!₂[s*((1+w^2)),s*((1+w^2))]
    let pN (s w:ℝ):P:=!₂[s*((1+w^2)-2/3*w-((1+w^2)/2-w)),s*(2/3-w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pN s w) (pF s w) (pK s w) := by
  intro turn rootOK pF pK pN s w hs hw
  unfold pN pF pK
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detFNI :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pI (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pF (s w:ℝ):P:=!₂[s*((1+w^2)*(1-((1+w^2)/2-w))),s*(0)]
    let pN (s w:ℝ):P:=!₂[s*((1+w^2)-2/3*w-((1+w^2)/2-w)),s*(2/3-w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pF s w) (pN s w) (pI s w) := by
  intro turn rootOK pI pF pN s w hs hw
  unfold pF pN pI
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detFNH :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pF (s w:ℝ):P:=!₂[s*((1+w^2)*(1-((1+w^2)/2-w))),s*(0)]
    let pH (s w:ℝ):P:=!₂[s*(0),s*((1+w^2)*(1-w))]
    let pN (s w:ℝ):P:=!₂[s*((1+w^2)-2/3*w-((1+w^2)/2-w)),s*(2/3-w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pF s w) (pN s w) (pH s w) := by
  intro turn rootOK pF pH pN s w hs hw
  unfold pF pN pH
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detHPG :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pG (s w:ℝ):P:=!₂[s*((1+w^2)*(1-((1+w^2)/2-w))),s*((1+w^2))]
    let pH (s w:ℝ):P:=!₂[s*(0),s*((1+w^2)*(1-w))]
    let pP (s w:ℝ):P:=!₂[s*((1+w^2)-((1+w^2)/2-w)),s*((1+w^2)-w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pH s w) (pP s w) (pG s w) := by
  intro turn rootOK pG pH pP s w hs hw
  unfold pH pP pG
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detHPT :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pT (s w:ℝ):P:=!₂[s*(0),s*((1+w^2))]
    let pH (s w:ℝ):P:=!₂[s*(0),s*((1+w^2)*(1-w))]
    let pP (s w:ℝ):P:=!₂[s*((1+w^2)-((1+w^2)/2-w)),s*((1+w^2)-w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pH s w) (pP s w) (pT s w) := by
  intro turn rootOK pT pH pP s w hs hw
  unfold pH pP pT
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detPHI :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pI (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pH (s w:ℝ):P:=!₂[s*(0),s*((1+w^2)*(1-w))]
    let pP (s w:ℝ):P:=!₂[s*((1+w^2)-((1+w^2)/2-w)),s*((1+w^2)-w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pP s w) (pH s w) (pI s w) := by
  intro turn rootOK pI pH pP s w hs hw
  unfold pP pH pI
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detPHF :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pF (s w:ℝ):P:=!₂[s*((1+w^2)*(1-((1+w^2)/2-w))),s*(0)]
    let pH (s w:ℝ):P:=!₂[s*(0),s*((1+w^2)*(1-w))]
    let pP (s w:ℝ):P:=!₂[s*((1+w^2)-((1+w^2)/2-w)),s*((1+w^2)-w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pP s w) (pH s w) (pF s w) := by
  intro turn rootOK pF pH pP s w hs hw
  unfold pP pH pF
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detPHN :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pH (s w:ℝ):P:=!₂[s*(0),s*((1+w^2)*(1-w))]
    let pP (s w:ℝ):P:=!₂[s*((1+w^2)-((1+w^2)/2-w)),s*((1+w^2)-w*((1+w^2)/2-w))]
    let pN (s w:ℝ):P:=!₂[s*((1+w^2)-2/3*w-((1+w^2)/2-w)),s*(2/3-w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pP s w) (pH s w) (pN s w) := by
  intro turn rootOK pH pP pN s w hs hw
  unfold pP pH pN
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detDAC :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pA (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pC (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    let pD (s _w:ℝ):P:=!₂[s*(0),s*(2/3)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pD s w) (pA s w) (pC s w) := by
  intro turn rootOK pA pC pD s w hs hw
  unfold pD pA pC
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detCEA :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pA (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pC (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    let pE (s w:ℝ):P:=!₂[s*((1+w^2)),s*(2/3)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pC s w) (pE s w) (pA s w) := by
  intro turn rootOK pA pC pE s w hs hw
  unfold pC pE pA
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detBDA :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pA (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pB (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(1)]
    let pD (s _w:ℝ):P:=!₂[s*(0),s*(2/3)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pB s w) (pD s w) (pA s w) := by
  intro turn rootOK pA pB pD s w hs hw
  unfold pB pD pA
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detBDY :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pB (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(1)]
    let pD (s _w:ℝ):P:=!₂[s*(0),s*(2/3)]
    let pY (s w:ℝ):P:=!₂[s*(0),s*(w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pB s w) (pD s w) (pY s w) := by
  intro turn rootOK pB pD pY s w hs hw
  unfold pB pD pY
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detEBZ :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pE (s w:ℝ):P:=!₂[s*((1+w^2)),s*(2/3)]
    let pB (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(1)]
    let pZ (s w:ℝ):P:=!₂[s*((1+w^2)),s*(w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pE s w) (pB s w) (pZ s w) := by
  intro turn rootOK pE pB pZ s w hs hw
  unfold pE pB pZ
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detEBS :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pE (s w:ℝ):P:=!₂[s*((1+w^2)),s*(2/3)]
    let pB (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(1)]
    let pS (s w:ℝ):P:=!₂[s*(((1+w^2)/2-w)+w^2),s*(w)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pE s w) (pB s w) (pS s w) := by
  intro turn rootOK pE pB pS s w hs hw
  unfold pE pB pS
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detQBS :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pB (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(1)]
    let pQ (s w:ℝ):P:=!₂[s*(((1+w^2)/2-w)),s*(0)]
    let pS (s w:ℝ):P:=!₂[s*(((1+w^2)/2-w)+w^2),s*(w)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    turn (pQ s w) (pB s w) (pS s w) = 0 := by
  intro turn rootOK pB pQ pS s w hs hw
  unfold pQ pB pS
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  rw [mul_eq_zero]; right
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detIJH :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pI (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pJ (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    let pH (s w:ℝ):P:=!₂[s*(0),s*((1+w^2)*(1-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pI s w) (pJ s w) (pH s w) := by
  intro turn rootOK pI pJ pH s w hs hw
  unfold pI pJ pH
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detIJN :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pI (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pJ (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    let pN (s w:ℝ):P:=!₂[s*((1+w^2)-2/3*w-((1+w^2)/2-w)),s*(2/3-w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pI s w) (pJ s w) (pN s w) := by
  intro turn rootOK pI pJ pN s w hs hw
  unfold pI pJ pN
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detJKN :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pJ (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    let pK (s w:ℝ):P:=!₂[s*((1+w^2)),s*((1+w^2))]
    let pN (s w:ℝ):P:=!₂[s*((1+w^2)-2/3*w-((1+w^2)/2-w)),s*(2/3-w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pJ s w) (pK s w) (pN s w) := by
  intro turn rootOK pJ pK pN s w hs hw
  unfold pJ pK pN
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detKTN :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pK (s w:ℝ):P:=!₂[s*((1+w^2)),s*((1+w^2))]
    let pT (s w:ℝ):P:=!₂[s*(0),s*((1+w^2))]
    let pN (s w:ℝ):P:=!₂[s*((1+w^2)-2/3*w-((1+w^2)/2-w)),s*(2/3-w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pK s w) (pT s w) (pN s w) := by
  intro turn rootOK pK pT pN s w hs hw
  unfold pK pT pN
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detTIN :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pI (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pT (s w:ℝ):P:=!₂[s*(0),s*((1+w^2))]
    let pN (s w:ℝ):P:=!₂[s*((1+w^2)-2/3*w-((1+w^2)/2-w)),s*(2/3-w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pT s w) (pI s w) (pN s w) := by
  intro turn rootOK pI pT pN s w hs hw
  unfold pT pI pN
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detIJK :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pI (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pJ (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    let pK (s w:ℝ):P:=!₂[s*((1+w^2)),s*((1+w^2))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pI s w) (pJ s w) (pK s w) := by
  intro turn rootOK pI pJ pK s w hs hw
  unfold pI pJ pK
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detIJP :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pI (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pJ (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    let pP (s w:ℝ):P:=!₂[s*((1+w^2)-((1+w^2)/2-w)),s*((1+w^2)-w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pI s w) (pJ s w) (pP s w) := by
  intro turn rootOK pI pJ pP s w hs hw
  unfold pI pJ pP
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detJKP :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pJ (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    let pK (s w:ℝ):P:=!₂[s*((1+w^2)),s*((1+w^2))]
    let pP (s w:ℝ):P:=!₂[s*((1+w^2)-((1+w^2)/2-w)),s*((1+w^2)-w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pJ s w) (pK s w) (pP s w) := by
  intro turn rootOK pJ pK pP s w hs hw
  unfold pJ pK pP
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detTIP :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pI (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pT (s w:ℝ):P:=!₂[s*(0),s*((1+w^2))]
    let pP (s w:ℝ):P:=!₂[s*((1+w^2)-((1+w^2)/2-w)),s*((1+w^2)-w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pT s w) (pI s w) (pP s w) := by
  intro turn rootOK pI pT pP s w hs hw
  unfold pT pI pP
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detIJG :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pI (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pJ (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    let pG (s w:ℝ):P:=!₂[s*((1+w^2)*(1-((1+w^2)/2-w))),s*((1+w^2))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pI s w) (pJ s w) (pG s w) := by
  intro turn rootOK pI pJ pG s w hs hw
  unfold pI pJ pG
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detJKG :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pJ (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    let pK (s w:ℝ):P:=!₂[s*((1+w^2)),s*((1+w^2))]
    let pG (s w:ℝ):P:=!₂[s*((1+w^2)*(1-((1+w^2)/2-w))),s*((1+w^2))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pJ s w) (pK s w) (pG s w) := by
  intro turn rootOK pJ pK pG s w hs hw
  unfold pJ pK pG
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detTIG :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pI (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pG (s w:ℝ):P:=!₂[s*((1+w^2)*(1-((1+w^2)/2-w))),s*((1+w^2))]
    let pT (s w:ℝ):P:=!₂[s*(0),s*((1+w^2))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pT s w) (pI s w) (pG s w) := by
  intro turn rootOK pI pG pT s w hs hw
  unfold pT pI pG
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detIJF :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pI (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pF (s w:ℝ):P:=!₂[s*((1+w^2)*(1-((1+w^2)/2-w))),s*(0)]
    let pJ (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    turn (pI s w) (pJ s w) (pF s w) = 0 := by
  intro turn rootOK pI pF pJ s w hs hw
  unfold pI pJ pF
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  rw [mul_eq_zero]; right
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detJKF :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pF (s w:ℝ):P:=!₂[s*((1+w^2)*(1-((1+w^2)/2-w))),s*(0)]
    let pJ (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    let pK (s w:ℝ):P:=!₂[s*((1+w^2)),s*((1+w^2))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pJ s w) (pK s w) (pF s w) := by
  intro turn rootOK pF pJ pK s w hs hw
  unfold pJ pK pF
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detKTF :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pF (s w:ℝ):P:=!₂[s*((1+w^2)*(1-((1+w^2)/2-w))),s*(0)]
    let pK (s w:ℝ):P:=!₂[s*((1+w^2)),s*((1+w^2))]
    let pT (s w:ℝ):P:=!₂[s*(0),s*((1+w^2))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pK s w) (pT s w) (pF s w) := by
  intro turn rootOK pF pK pT s w hs hw
  unfold pK pT pF
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detTIF :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pI (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pF (s w:ℝ):P:=!₂[s*((1+w^2)*(1-((1+w^2)/2-w))),s*(0)]
    let pT (s w:ℝ):P:=!₂[s*(0),s*((1+w^2))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pT s w) (pI s w) (pF s w) := by
  intro turn rootOK pI pF pT s w hs hw
  unfold pT pI pF
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detKTJ :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pJ (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    let pK (s w:ℝ):P:=!₂[s*((1+w^2)),s*((1+w^2))]
    let pT (s w:ℝ):P:=!₂[s*(0),s*((1+w^2))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pK s w) (pT s w) (pJ s w) := by
  intro turn rootOK pJ pK pT s w hs hw
  unfold pK pT pJ
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detQCZ :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pC (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    let pQ (s w:ℝ):P:=!₂[s*(((1+w^2)/2-w)),s*(0)]
    let pZ (s w:ℝ):P:=!₂[s*((1+w^2)),s*(w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pQ s w) (pC s w) (pZ s w) := by
  intro turn rootOK pC pQ pZ s w hs hw
  unfold pQ pC pZ
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detIJT :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pI (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pJ (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    let pT (s w:ℝ):P:=!₂[s*(0),s*((1+w^2))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pI s w) (pJ s w) (pT s w) := by
  intro turn rootOK pI pJ pT s w hs hw
  unfold pI pJ pT
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detKTI :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pI (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pK (s w:ℝ):P:=!₂[s*((1+w^2)),s*((1+w^2))]
    let pT (s w:ℝ):P:=!₂[s*(0),s*((1+w^2))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pK s w) (pT s w) (pI s w) := by
  intro turn rootOK pI pK pT s w hs hw
  unfold pK pT pI
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detIFJ :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pI (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pF (s w:ℝ):P:=!₂[s*((1+w^2)*(1-((1+w^2)/2-w))),s*(0)]
    let pJ (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    turn (pI s w) (pF s w) (pJ s w) = 0 := by
  intro turn rootOK pI pF pJ s w hs hw
  unfold pI pF pJ
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  rw [mul_eq_zero]; right
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detIFK :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pI (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pF (s w:ℝ):P:=!₂[s*((1+w^2)*(1-((1+w^2)/2-w))),s*(0)]
    let pK (s w:ℝ):P:=!₂[s*((1+w^2)),s*((1+w^2))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pI s w) (pF s w) (pK s w) := by
  intro turn rootOK pI pF pK s w hs hw
  unfold pI pF pK
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detIFH :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pI (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pF (s w:ℝ):P:=!₂[s*((1+w^2)*(1-((1+w^2)/2-w))),s*(0)]
    let pH (s w:ℝ):P:=!₂[s*(0),s*((1+w^2)*(1-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pI s w) (pF s w) (pH s w) := by
  intro turn rootOK pI pF pH s w hs hw
  unfold pI pF pH
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detFJI :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pI (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pF (s w:ℝ):P:=!₂[s*((1+w^2)*(1-((1+w^2)/2-w))),s*(0)]
    let pJ (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    turn (pF s w) (pJ s w) (pI s w) = 0 := by
  intro turn rootOK pI pF pJ s w hs hw
  unfold pF pJ pI
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  rw [mul_eq_zero]; right
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detFJK :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pF (s w:ℝ):P:=!₂[s*((1+w^2)*(1-((1+w^2)/2-w))),s*(0)]
    let pJ (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    let pK (s w:ℝ):P:=!₂[s*((1+w^2)),s*((1+w^2))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pF s w) (pJ s w) (pK s w) := by
  intro turn rootOK pF pJ pK s w hs hw
  unfold pF pJ pK
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detFJH :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pF (s w:ℝ):P:=!₂[s*((1+w^2)*(1-((1+w^2)/2-w))),s*(0)]
    let pJ (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    let pH (s w:ℝ):P:=!₂[s*(0),s*((1+w^2)*(1-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pF s w) (pJ s w) (pH s w) := by
  intro turn rootOK pF pJ pH s w hs hw
  unfold pF pJ pH
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detHIJ :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pI (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pJ (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    let pH (s w:ℝ):P:=!₂[s*(0),s*((1+w^2)*(1-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pH s w) (pI s w) (pJ s w) := by
  intro turn rootOK pI pJ pH s w hs hw
  unfold pH pI pJ
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detHIK :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pI (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pK (s w:ℝ):P:=!₂[s*((1+w^2)),s*((1+w^2))]
    let pH (s w:ℝ):P:=!₂[s*(0),s*((1+w^2)*(1-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pH s w) (pI s w) (pK s w) := by
  intro turn rootOK pI pK pH s w hs hw
  unfold pH pI pK
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detHFN :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pF (s w:ℝ):P:=!₂[s*((1+w^2)*(1-((1+w^2)/2-w))),s*(0)]
    let pH (s w:ℝ):P:=!₂[s*(0),s*((1+w^2)*(1-w))]
    let pN (s w:ℝ):P:=!₂[s*((1+w^2)-2/3*w-((1+w^2)/2-w)),s*(2/3-w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pH s w) (pF s w) (pN s w) := by
  intro turn rootOK pF pH pN s w hs hw
  unfold pH pF pN
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detFKN :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pF (s w:ℝ):P:=!₂[s*((1+w^2)*(1-((1+w^2)/2-w))),s*(0)]
    let pK (s w:ℝ):P:=!₂[s*((1+w^2)),s*((1+w^2))]
    let pN (s w:ℝ):P:=!₂[s*((1+w^2)-2/3*w-((1+w^2)/2-w)),s*(2/3-w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pF s w) (pK s w) (pN s w) := by
  intro turn rootOK pF pK pN s w hs hw
  unfold pF pK pN
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detIFN :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pI (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pF (s w:ℝ):P:=!₂[s*((1+w^2)*(1-((1+w^2)/2-w))),s*(0)]
    let pN (s w:ℝ):P:=!₂[s*((1+w^2)-2/3*w-((1+w^2)/2-w)),s*(2/3-w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pI s w) (pF s w) (pN s w) := by
  intro turn rootOK pI pF pN s w hs hw
  unfold pI pF pN
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem detINH :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pI (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pH (s w:ℝ):P:=!₂[s*(0),s*((1+w^2)*(1-w))]
    let pN (s w:ℝ):P:=!₂[s*((1+w^2)-2/3*w-((1+w^2)/2-w)),s*(2/3-w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pI s w) (pN s w) (pH s w) := by
  intro turn rootOK pI pH pN s w hs hw
  unfold pI pN pH
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁]

theorem in_quad :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    ∀ (a b c d z : P) (_abc : 0 < turn a b c) (_acd : 0 < turn a c d)
    (_ab : 0 ≤ turn a b z) (_bc : 0 ≤ turn b c z)
    (_cd : 0 ≤ turn c d z) (_da : 0 ≤ turn d a z),
    z ∈ convexHull ℝ ({a,b,c,d} : Set P) := by
  intro turn a b c d z abc acd ab bc cd da
  rcases le_total 0 (turn a c z) with h|h
  · have sub : ({a,c,d} : Set P) ⊆ {a,b,c,d} := by rintro x (rfl|rfl|rfl) <;> simp
    exact convexHull_mono sub (inside_triangle acd h cd da)
  · have sub : ({a,b,c} : Set P) ⊆ {a,b,c,d} := by rintro x (rfl|rfl|rfl) <;> simp
    have ca : 0 ≤ turn c a z := by unfold turn at h ⊢; linarith only [h]
    exact convexHull_mono sub (inside_triangle abc ab bc ca)

theorem cyclic_sign (a b c u v t : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (eq : a*u+b*v+c*t=0) :
    (0 ≤ u ∧ v ≤ 0) ∨ (0 ≤ v ∧ t ≤ 0) ∨ (0 ≤ t ∧ u ≤ 0) := by
  by_contra! h
  rcases le_total 0 u with h₁|h₁
  · have h₂ := h.1 h₁
    have h₃ := h.2.1 h₂.le
    linarith only [eq,mul_nonneg ha.le h₁,mul_pos hb h₂,mul_pos hc h₃]
  · have h₂ : t < 0 := lt_of_not_ge (fun e => (h.2.2 e).not_ge h₁)
    have h₃ : v < 0 := lt_of_not_ge (fun e => (h.2.1 e).not_ge h₂.le)
    linarith only [eq,mul_nonpos_of_nonneg_of_nonpos ha.le h₁,
      mul_neg_of_pos_of_neg hb h₃,mul_neg_of_pos_of_neg hc h₂]

theorem fan :
    let turn (a b p:P):ℝ:=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    ∀ (i f j k h n z : P)
    (_a : 0 < turn h f n) (_b : 0 < turn f k n) (_c : 0 < turn k h n)
    (_p : 0 < turn i f n) (_q : 0 < turn i n h) (_r : 0 < turn f j k)
    (_u : 0 < turn f k n) (_v : 0 < turn h n k)
    (_if' : 0 ≤ turn i f z) (_fj : 0 ≤ turn f j z) (_jk : 0 ≤ turn j k z)
    (_kh : 0 ≤ turn k h z) (_hi : 0 ≤ turn h i z),
    z ∈ convexHull ℝ ({i,f,n,h} : Set P) ∪ convexHull ℝ ({f,j,k,n} : Set P) ∪
      convexHull ℝ ({h,n,k} : Set P) := by
  intro turn i f j k h n z a b c p q r u v if' fj jk kh hi
  have eq : turn f k n * turn n h z + turn k h n * turn n f z +
      turn h f n * turn n k z = 0 := by unfold turn; ring
  rcases cyclic_sign _ _ _ _ _ _ b c a eq with ⟨x,y⟩|⟨x,y⟩|⟨x,y⟩
  · have fn : 0 ≤ turn f n z := by unfold turn at y ⊢; linarith only [y]
    exact Or.inl (Or.inl (in_quad i f n h z p q if' fn x hi))
  · have kn : 0 ≤ turn k n z := by unfold turn at y ⊢; linarith only [y]
    exact Or.inl (Or.inr (in_quad f j k n z r u fj jk kn x))
  · have hn : 0 ≤ turn h n z := by unfold turn at y ⊢; linarith only [y]
    exact Or.inr (inside_triangle v hn x kh)

theorem cut0 :
    let _turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pA (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pO (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(-1/3)]
    let pC (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    let pE (s w:ℝ):P:=!₂[s*((1+w^2)),s*(2/3)]
    let pB (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(1)]
    let pD (s _w:ℝ):P:=!₂[s*(0),s*(2/3)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    (convexHull ℝ ({(pA s w),(pO s w),(pC s w),(pE s w),(pB s w),(pD s w)} : Set P)) ⊆ (convexHull ℝ ({(pA s w),(pC s w),(pE s w),(pB s w),(pD s w)} : Set P)) ∪ (convexHull ℝ ({(pA s w),(pO s w),(pC s w)} : Set P)) := by
  intro turn rootOK pA pO pC pE pB pD s w hs hw
  apply hull_split_cover
  · intro z hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl <;> simp
  exact polygon_cut ({(pA s w),(pC s w),(pE s w),(pB s w),(pD s w)} : Set P) ({(pA s w),(pO s w),(pC s w)} : Set P)
    (pA s w) (pC s w) (pA s w) (pO s w) (pO s w) (pC s w)
    (by simp) (by simp) (by simp) (by simp)
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (by simp [turn,mul_comm])
      · exact (detACE s w hs hw).le
      · exact (detACB s w hs hw).le
      · exact (detACD s w hs hw).le)
    (by
      rintro z h; rcases h with rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (detCAO s w hs hw).le
      · exact (by simp [turn,mul_comm]))
    (fun z h => h.elim (fun h => (show ∀ z ∈ ({(pA s w),(pC s w),(pE s w),(pB s w),(pD s w)} : Set P), 0 ≤ turn (pA s w) (pO s w) z from (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (detAOC s w hs hw).le
      · exact (detAOE s w hs hw).le
      · exact (detAOB s w hs hw).le
      · exact (detAOD s w hs hw).le)) z h)
      (fun h => (show ∀ z ∈ ({(pA s w),(pO s w),(pC s w)} : Set P), 0 ≤ turn (pA s w) (pO s w) z from (by
      rintro z h; rcases h with rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (by simp [turn,mul_comm])
      · exact (detAOC s w hs hw).le)) z h))
    (fun z h => h.elim (fun h => (show ∀ z ∈ ({(pA s w),(pC s w),(pE s w),(pB s w),(pD s w)} : Set P), 0 ≤ turn (pO s w) (pC s w) z from (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl|rfl
      · exact (detOCA s w hs hw).le
      · exact (by simp [turn,mul_comm])
      · exact (detOCE s w hs hw).le
      · exact (detOCB s w hs hw).le
      · exact (detOCD s w hs hw).le)) z h)
      (fun h => (show ∀ z ∈ ({(pA s w),(pO s w),(pC s w)} : Set P), 0 ≤ turn (pO s w) (pC s w) z from (by
      rintro z h; rcases h with rfl|rfl|rfl
      · exact (detOCA s w hs hw).le
      · exact (by simp [turn,mul_comm])
      · exact (by simp [turn,mul_comm]))) z h))
    (by simp [turn,mul_comm]) (by simp [turn,mul_comm]) (detAOC s w hs hw) (detOCA s w hs hw)

theorem cut1 :
    let _turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pA (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pC (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    let pE (s w:ℝ):P:=!₂[s*((1+w^2)),s*(2/3)]
    let pB (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(1)]
    let pD (s _w:ℝ):P:=!₂[s*(0),s*(2/3)]
    let pQ (s w:ℝ):P:=!₂[s*(((1+w^2)/2-w)),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    (convexHull ℝ ({(pA s w),(pC s w),(pE s w),(pB s w),(pD s w)} : Set P)) ⊆ (convexHull ℝ ({(pA s w),(pQ s w),(pB s w),(pD s w)} : Set P)) ∪ (convexHull ℝ ({(pQ s w),(pC s w),(pE s w),(pB s w)} : Set P)) := by
  intro turn rootOK pA pC pE pB pD pQ s w hs hw
  apply hull_split_cover
  · intro z hz
    rcases hz with rfl|rfl|rfl|rfl|rfl <;> simp
  exact polygon_cut ({(pA s w),(pQ s w),(pB s w),(pD s w)} : Set P) ({(pQ s w),(pC s w),(pE s w),(pB s w)} : Set P)
    (pQ s w) (pB s w) (pA s w) (pC s w) (pE s w) (pB s w)
    (by simp) (by simp) (by simp) (by simp)
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (detQBA s w hs hw).le
      · exact (by simp [turn,mul_comm])
      · exact (by simp [turn,mul_comm])
      · exact (detQBD s w hs hw).le)
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (detBQC s w hs hw).le
      · exact (detBQE s w hs hw).le
      · exact (by simp [turn,mul_comm]))
    (fun z h => h.elim (fun h => (show ∀ z ∈ ({(pA s w),(pQ s w),(pB s w),(pD s w)} : Set P), 0 ≤ turn (pA s w) (pC s w) z from (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (detACQ s w hs hw).ge
      · exact (detACB s w hs hw).le
      · exact (detACD s w hs hw).le)) z h)
      (fun h => (show ∀ z ∈ ({(pQ s w),(pC s w),(pE s w),(pB s w)} : Set P), 0 ≤ turn (pA s w) (pC s w) z from (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (detACQ s w hs hw).ge
      · exact (by simp [turn,mul_comm])
      · exact (detACE s w hs hw).le
      · exact (detACB s w hs hw).le)) z h))
    (fun z h => h.elim (fun h => (show ∀ z ∈ ({(pA s w),(pQ s w),(pB s w),(pD s w)} : Set P), 0 ≤ turn (pE s w) (pB s w) z from (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (detEBA s w hs hw).le
      · exact (detEBQ s w hs hw).le
      · exact (by simp [turn,mul_comm])
      · exact (detEBD s w hs hw).le)) z h)
      (fun h => (show ∀ z ∈ ({(pQ s w),(pC s w),(pE s w),(pB s w)} : Set P), 0 ≤ turn (pE s w) (pB s w) z from (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (detEBQ s w hs hw).le
      · exact (detEBC s w hs hw).le
      · exact (by simp [turn,mul_comm])
      · exact (by simp [turn,mul_comm]))) z h))
    (detACQ s w hs hw) (by simp [turn,mul_comm]) (detACB s w hs hw) (detEBQ s w hs hw)

theorem cut2 :
    let _turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pA (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pB (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(1)]
    let pD (s _w:ℝ):P:=!₂[s*(0),s*(2/3)]
    let pQ (s w:ℝ):P:=!₂[s*(((1+w^2)/2-w)),s*(0)]
    let pY (s w:ℝ):P:=!₂[s*(0),s*(w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    (convexHull ℝ ({(pA s w),(pQ s w),(pB s w),(pD s w)} : Set P)) ⊆ (convexHull ℝ ({(pA s w),(pQ s w),(pY s w)} : Set P)) ∪ (convexHull ℝ ({(pY s w),(pQ s w),(pB s w),(pD s w)} : Set P)) := by
  intro turn rootOK pA pB pD pQ pY s w hs hw
  apply hull_split_cover
  · intro z hz
    rcases hz with rfl|rfl|rfl|rfl <;> simp
  exact polygon_cut ({(pA s w),(pQ s w),(pY s w)} : Set P) ({(pY s w),(pQ s w),(pB s w),(pD s w)} : Set P)
    (pQ s w) (pY s w) (pA s w) (pQ s w) (pD s w) (pA s w)
    (by simp) (by simp) (by simp) (by simp)
    (by
      rintro z h; rcases h with rfl|rfl|rfl
      · exact (detQYA s w hs hw).le
      · exact (by simp [turn,mul_comm])
      · exact (by simp [turn,mul_comm]))
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (by simp [turn,mul_comm])
      · exact (detYQB s w hs hw).le
      · exact (detYQD s w hs hw).le)
    (fun z h => h.elim (fun h => (show ∀ z ∈ ({(pA s w),(pQ s w),(pY s w)} : Set P), 0 ≤ turn (pA s w) (pQ s w) z from (by
      rintro z h; rcases h with rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (by simp [turn,mul_comm])
      · exact (detAQY s w hs hw).le)) z h)
      (fun h => (show ∀ z ∈ ({(pY s w),(pQ s w),(pB s w),(pD s w)} : Set P), 0 ≤ turn (pA s w) (pQ s w) z from (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (detAQY s w hs hw).le
      · exact (by simp [turn,mul_comm])
      · exact (detAQB s w hs hw).le
      · exact (detAQD s w hs hw).le)) z h))
    (fun z h => h.elim (fun h => (show ∀ z ∈ ({(pA s w),(pQ s w),(pY s w)} : Set P), 0 ≤ turn (pD s w) (pA s w) z from (by
      rintro z h; rcases h with rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (detDAQ s w hs hw).le
      · exact (detDAY s w hs hw).ge)) z h)
      (fun h => (show ∀ z ∈ ({(pY s w),(pQ s w),(pB s w),(pD s w)} : Set P), 0 ≤ turn (pD s w) (pA s w) z from (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (detDAY s w hs hw).ge
      · exact (detDAQ s w hs hw).le
      · exact (detDAB s w hs hw).le
      · exact (by simp [turn,mul_comm]))) z h))
    (by simp [turn,mul_comm]) (detDAY s w hs hw) (detAQY s w hs hw) (detDAQ s w hs hw)

theorem cut3 :
    let _turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pC (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    let pE (s w:ℝ):P:=!₂[s*((1+w^2)),s*(2/3)]
    let pB (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(1)]
    let pQ (s w:ℝ):P:=!₂[s*(((1+w^2)/2-w)),s*(0)]
    let pS (s w:ℝ):P:=!₂[s*(((1+w^2)/2-w)+w^2),s*(w)]
    let pZ (s w:ℝ):P:=!₂[s*((1+w^2)),s*(w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    (convexHull ℝ ({(pQ s w),(pC s w),(pE s w),(pB s w)} : Set P)) ⊆ (convexHull ℝ ({(pQ s w),(pC s w),(pZ s w),(pS s w)} : Set P)) ∪ (convexHull ℝ ({(pS s w),(pZ s w),(pE s w),(pB s w)} : Set P)) := by
  intro turn rootOK pC pE pB pQ pS pZ s w hs hw
  apply hull_split_cover
  · intro z hz
    rcases hz with rfl|rfl|rfl|rfl <;> simp
  exact polygon_cut ({(pQ s w),(pC s w),(pZ s w),(pS s w)} : Set P) ({(pS s w),(pZ s w),(pE s w),(pB s w)} : Set P)
    (pZ s w) (pS s w) (pC s w) (pE s w) (pB s w) (pQ s w)
    (by simp) (by simp) (by simp) (by simp)
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (detZSQ s w hs hw).le
      · exact (detZSC s w hs hw).le
      · exact (by simp [turn,mul_comm])
      · exact (by simp [turn,mul_comm]))
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (by simp [turn,mul_comm])
      · exact (detSZE s w hs hw).le
      · exact (detSZB s w hs hw).le)
    (fun z h => h.elim (fun h => (show ∀ z ∈ ({(pQ s w),(pC s w),(pZ s w),(pS s w)} : Set P), 0 ≤ turn (pC s w) (pE s w) z from (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (detCEQ s w hs hw).le
      · exact (by simp [turn,mul_comm])
      · exact (detCEZ s w hs hw).ge
      · exact (detCES s w hs hw).le)) z h)
      (fun h => (show ∀ z ∈ ({(pS s w),(pZ s w),(pE s w),(pB s w)} : Set P), 0 ≤ turn (pC s w) (pE s w) z from (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (detCES s w hs hw).le
      · exact (detCEZ s w hs hw).ge
      · exact (by simp [turn,mul_comm])
      · exact (detCEB s w hs hw).le)) z h))
    (fun z h => h.elim (fun h => (show ∀ z ∈ ({(pQ s w),(pC s w),(pZ s w),(pS s w)} : Set P), 0 ≤ turn (pB s w) (pQ s w) z from (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (detBQC s w hs hw).le
      · exact (detBQZ s w hs hw).le
      · exact (detBQS s w hs hw).ge)) z h)
      (fun h => (show ∀ z ∈ ({(pS s w),(pZ s w),(pE s w),(pB s w)} : Set P), 0 ≤ turn (pB s w) (pQ s w) z from (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (detBQS s w hs hw).ge
      · exact (detBQZ s w hs hw).le
      · exact (detBQE s w hs hw).le
      · exact (by simp [turn,mul_comm]))) z h))
    (detCEZ s w hs hw) (detBQS s w hs hw) (detCES s w hs hw) (detBQZ s w hs hw)

theorem cut4 :
    let _turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pI (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pJ (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    let pK (s w:ℝ):P:=!₂[s*((1+w^2)),s*((1+w^2))]
    let pT (s w:ℝ):P:=!₂[s*(0),s*((1+w^2))]
    let pH (s w:ℝ):P:=!₂[s*(0),s*((1+w^2)*(1-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    (convexHull ℝ ({(pI s w),(pJ s w),(pK s w),(pT s w)} : Set P)) ⊆ (convexHull ℝ ({(pI s w),(pJ s w),(pK s w),(pH s w)} : Set P)) ∪ (convexHull ℝ ({(pH s w),(pK s w),(pT s w)} : Set P)) := by
  intro turn rootOK pI pJ pK pT pH s w hs hw
  apply hull_split_cover
  · intro z hz
    rcases hz with rfl|rfl|rfl|rfl <;> simp
  exact polygon_cut ({(pI s w),(pJ s w),(pK s w),(pH s w)} : Set P) ({(pH s w),(pK s w),(pT s w)} : Set P)
    (pK s w) (pH s w) (pJ s w) (pK s w) (pT s w) (pI s w)
    (by simp) (by simp) (by simp) (by simp)
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (detKHI s w hs hw).le
      · exact (detKHJ s w hs hw).le
      · exact (by simp [turn,mul_comm])
      · exact (by simp [turn,mul_comm]))
    (by
      rintro z h; rcases h with rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (by simp [turn,mul_comm])
      · exact (detHKT s w hs hw).le)
    (fun z h => h.elim (fun h => (show ∀ z ∈ ({(pI s w),(pJ s w),(pK s w),(pH s w)} : Set P), 0 ≤ turn (pJ s w) (pK s w) z from (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (detJKI s w hs hw).le
      · exact (by simp [turn,mul_comm])
      · exact (by simp [turn,mul_comm])
      · exact (detJKH s w hs hw).le)) z h)
      (fun h => (show ∀ z ∈ ({(pH s w),(pK s w),(pT s w)} : Set P), 0 ≤ turn (pJ s w) (pK s w) z from (by
      rintro z h; rcases h with rfl|rfl|rfl
      · exact (detJKH s w hs hw).le
      · exact (by simp [turn,mul_comm])
      · exact (detJKT s w hs hw).le)) z h))
    (fun z h => h.elim (fun h => (show ∀ z ∈ ({(pI s w),(pJ s w),(pK s w),(pH s w)} : Set P), 0 ≤ turn (pT s w) (pI s w) z from (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (detTIJ s w hs hw).le
      · exact (detTIK s w hs hw).le
      · exact (detTIH s w hs hw).ge)) z h)
      (fun h => (show ∀ z ∈ ({(pH s w),(pK s w),(pT s w)} : Set P), 0 ≤ turn (pT s w) (pI s w) z from (by
      rintro z h; rcases h with rfl|rfl|rfl
      · exact (detTIH s w hs hw).ge
      · exact (detTIK s w hs hw).le
      · exact (by simp [turn,mul_comm]))) z h))
    (by simp [turn,mul_comm]) (detTIH s w hs hw) (detJKH s w hs hw) (detTIK s w hs hw)

theorem cut5 :
    let _turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pK (s w:ℝ):P:=!₂[s*((1+w^2)),s*((1+w^2))]
    let pG (s w:ℝ):P:=!₂[s*((1+w^2)*(1-((1+w^2)/2-w))),s*((1+w^2))]
    let pT (s w:ℝ):P:=!₂[s*(0),s*((1+w^2))]
    let pH (s w:ℝ):P:=!₂[s*(0),s*((1+w^2)*(1-w))]
    let pP (s w:ℝ):P:=!₂[s*((1+w^2)-((1+w^2)/2-w)),s*((1+w^2)-w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    (convexHull ℝ ({(pH s w),(pK s w),(pT s w)} : Set P)) ⊆ (convexHull ℝ ({(pP s w),(pK s w),(pG s w)} : Set P)) ∪ (convexHull ℝ ({(pH s w),(pP s w),(pG s w),(pT s w)} : Set P)) := by
  intro turn rootOK pK pG pT pH pP s w hs hw
  apply hull_split_cover
  · intro z hz
    rcases hz with rfl|rfl|rfl <;> simp
  exact polygon_cut ({(pP s w),(pK s w),(pG s w)} : Set P) ({(pH s w),(pP s w),(pG s w),(pT s w)} : Set P)
    (pG s w) (pP s w) (pK s w) (pT s w) (pH s w) (pK s w)
    (by simp) (by simp) (by simp) (by simp)
    (by
      rintro z h; rcases h with rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (detGPK s w hs hw).le
      · exact (by simp [turn,mul_comm]))
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (detPGH s w hs hw).le
      · exact (by simp [turn,mul_comm])
      · exact (by simp [turn,mul_comm])
      · exact (detPGT s w hs hw).le)
    (fun z h => h.elim (fun h => (show ∀ z ∈ ({(pP s w),(pK s w),(pG s w)} : Set P), 0 ≤ turn (pK s w) (pT s w) z from (by
      rintro z h; rcases h with rfl|rfl|rfl
      · exact (detKTP s w hs hw).le
      · exact (by simp [turn,mul_comm])
      · exact (detKTG s w hs hw).ge)) z h)
      (fun h => (show ∀ z ∈ ({(pH s w),(pP s w),(pG s w),(pT s w)} : Set P), 0 ≤ turn (pK s w) (pT s w) z from (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (detKTH s w hs hw).le
      · exact (detKTP s w hs hw).le
      · exact (detKTG s w hs hw).ge
      · exact (by simp [turn,mul_comm]))) z h))
    (fun z h => h.elim (fun h => (show ∀ z ∈ ({(pP s w),(pK s w),(pG s w)} : Set P), 0 ≤ turn (pH s w) (pK s w) z from (by
      rintro z h; rcases h with rfl|rfl|rfl
      · exact (detHKP s w hs hw).ge
      · exact (by simp [turn,mul_comm])
      · exact (detHKG s w hs hw).le)) z h)
      (fun h => (show ∀ z ∈ ({(pH s w),(pP s w),(pG s w),(pT s w)} : Set P), 0 ≤ turn (pH s w) (pK s w) z from (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (detHKP s w hs hw).ge
      · exact (detHKG s w hs hw).le
      · exact (detHKT s w hs hw).le)) z h))
    (detKTG s w hs hw) (detHKP s w hs hw) (detKTP s w hs hw) (detHKG s w hs hw)

theorem src01 :
    let _turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pA (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pO (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(-1/3)]
    let pC (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    let pQ (s w:ℝ):P:=!₂[s*(((1+w^2)/2-w)),s*(0)]
    let pY (s w:ℝ):P:=!₂[s*(0),s*(w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    Disjoint (interior (convexHull ℝ ({(pA s w),(pO s w),(pC s w)} : Set P))) (interior (convexHull ℝ ({(pA s w),(pQ s w),(pY s w)} : Set P))) := by
  intro turn rootOK pA pO pC pQ pY s w hs hw
  exact hull_separation _ _ (pC s w) (pA s w) (pO s w) (detCAO s w hs hw)
    (by
      rintro z h; rcases h with rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (detCAO s w hs hw).le
      · exact (by simp [turn,mul_comm]))
    (by
      rintro z h; rcases h with rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (detACQ s w hs hw).ge
      · exact (detACY s w hs hw).le)

theorem src02 :
    let _turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pA (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pO (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(-1/3)]
    let pC (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    let pB (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(1)]
    let pD (s _w:ℝ):P:=!₂[s*(0),s*(2/3)]
    let pQ (s w:ℝ):P:=!₂[s*(((1+w^2)/2-w)),s*(0)]
    let pY (s w:ℝ):P:=!₂[s*(0),s*(w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    Disjoint (interior (convexHull ℝ ({(pA s w),(pO s w),(pC s w)} : Set P))) (interior (convexHull ℝ ({(pY s w),(pQ s w),(pB s w),(pD s w)} : Set P))) := by
  intro turn rootOK pA pO pC pB pD pQ pY s w hs hw
  exact hull_separation _ _ (pC s w) (pA s w) (pO s w) (detCAO s w hs hw)
    (by
      rintro z h; rcases h with rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (detCAO s w hs hw).le
      · exact (by simp [turn,mul_comm]))
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (detACY s w hs hw).le
      · exact (detACQ s w hs hw).ge
      · exact (detACB s w hs hw).le
      · exact (detACD s w hs hw).le)

theorem src03 :
    let _turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pA (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pO (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(-1/3)]
    let pC (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    let pQ (s w:ℝ):P:=!₂[s*(((1+w^2)/2-w)),s*(0)]
    let pS (s w:ℝ):P:=!₂[s*(((1+w^2)/2-w)+w^2),s*(w)]
    let pZ (s w:ℝ):P:=!₂[s*((1+w^2)),s*(w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    Disjoint (interior (convexHull ℝ ({(pA s w),(pO s w),(pC s w)} : Set P))) (interior (convexHull ℝ ({(pQ s w),(pC s w),(pZ s w),(pS s w)} : Set P))) := by
  intro turn rootOK pA pO pC pQ pS pZ s w hs hw
  exact hull_separation _ _ (pC s w) (pA s w) (pO s w) (detCAO s w hs hw)
    (by
      rintro z h; rcases h with rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (detCAO s w hs hw).le
      · exact (by simp [turn,mul_comm]))
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (detACQ s w hs hw).ge
      · exact (by simp [turn,mul_comm])
      · exact (detACZ s w hs hw).le
      · exact (detACS s w hs hw).le)

theorem src04 :
    let _turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pA (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pO (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(-1/3)]
    let pC (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    let pE (s w:ℝ):P:=!₂[s*((1+w^2)),s*(2/3)]
    let pB (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(1)]
    let pS (s w:ℝ):P:=!₂[s*(((1+w^2)/2-w)+w^2),s*(w)]
    let pZ (s w:ℝ):P:=!₂[s*((1+w^2)),s*(w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    Disjoint (interior (convexHull ℝ ({(pA s w),(pO s w),(pC s w)} : Set P))) (interior (convexHull ℝ ({(pS s w),(pZ s w),(pE s w),(pB s w)} : Set P))) := by
  intro turn rootOK pA pO pC pE pB pS pZ s w hs hw
  exact hull_separation _ _ (pC s w) (pA s w) (pO s w) (detCAO s w hs hw)
    (by
      rintro z h; rcases h with rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (detCAO s w hs hw).le
      · exact (by simp [turn,mul_comm]))
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (detACS s w hs hw).le
      · exact (detACZ s w hs hw).le
      · exact (detACE s w hs hw).le
      · exact (detACB s w hs hw).le)

theorem src12 :
    let _turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pA (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pB (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(1)]
    let pD (s _w:ℝ):P:=!₂[s*(0),s*(2/3)]
    let pQ (s w:ℝ):P:=!₂[s*(((1+w^2)/2-w)),s*(0)]
    let pY (s w:ℝ):P:=!₂[s*(0),s*(w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    Disjoint (interior (convexHull ℝ ({(pA s w),(pQ s w),(pY s w)} : Set P))) (interior (convexHull ℝ ({(pY s w),(pQ s w),(pB s w),(pD s w)} : Set P))) := by
  intro turn rootOK pA pB pD pQ pY s w hs hw
  exact hull_separation _ _ (pQ s w) (pY s w) (pA s w) (detQYA s w hs hw)
    (by
      rintro z h; rcases h with rfl|rfl|rfl
      · exact (detQYA s w hs hw).le
      · exact (by simp [turn,mul_comm])
      · exact (by simp [turn,mul_comm]))
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (by simp [turn,mul_comm])
      · exact (detYQB s w hs hw).le
      · exact (detYQD s w hs hw).le)

theorem src13 :
    let _turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pA (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pC (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    let pQ (s w:ℝ):P:=!₂[s*(((1+w^2)/2-w)),s*(0)]
    let pS (s w:ℝ):P:=!₂[s*(((1+w^2)/2-w)+w^2),s*(w)]
    let pY (s w:ℝ):P:=!₂[s*(0),s*(w*((1+w^2)/2-w))]
    let pZ (s w:ℝ):P:=!₂[s*((1+w^2)),s*(w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    Disjoint (interior (convexHull ℝ ({(pA s w),(pQ s w),(pY s w)} : Set P))) (interior (convexHull ℝ ({(pQ s w),(pC s w),(pZ s w),(pS s w)} : Set P))) := by
  intro turn rootOK pA pC pQ pS pY pZ s w hs hw
  exact hull_separation _ _ (pQ s w) (pY s w) (pA s w) (detQYA s w hs hw)
    (by
      rintro z h; rcases h with rfl|rfl|rfl
      · exact (detQYA s w hs hw).le
      · exact (by simp [turn,mul_comm])
      · exact (by simp [turn,mul_comm]))
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (detYQC s w hs hw).le
      · exact (detYQZ s w hs hw).le
      · exact (detYQS s w hs hw).le)

theorem src14 :
    let _turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pA (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pE (s w:ℝ):P:=!₂[s*((1+w^2)),s*(2/3)]
    let pB (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(1)]
    let pQ (s w:ℝ):P:=!₂[s*(((1+w^2)/2-w)),s*(0)]
    let pS (s w:ℝ):P:=!₂[s*(((1+w^2)/2-w)+w^2),s*(w)]
    let pY (s w:ℝ):P:=!₂[s*(0),s*(w*((1+w^2)/2-w))]
    let pZ (s w:ℝ):P:=!₂[s*((1+w^2)),s*(w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    Disjoint (interior (convexHull ℝ ({(pA s w),(pQ s w),(pY s w)} : Set P))) (interior (convexHull ℝ ({(pS s w),(pZ s w),(pE s w),(pB s w)} : Set P))) := by
  intro turn rootOK pA pE pB pQ pS pY pZ s w hs hw
  exact hull_separation _ _ (pQ s w) (pY s w) (pA s w) (detQYA s w hs hw)
    (by
      rintro z h; rcases h with rfl|rfl|rfl
      · exact (detQYA s w hs hw).le
      · exact (by simp [turn,mul_comm])
      · exact (by simp [turn,mul_comm]))
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (detYQS s w hs hw).le
      · exact (detYQZ s w hs hw).le
      · exact (detYQE s w hs hw).le
      · exact (detYQB s w hs hw).le)

theorem src23 :
    let _turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pC (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    let pB (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(1)]
    let pD (s _w:ℝ):P:=!₂[s*(0),s*(2/3)]
    let pQ (s w:ℝ):P:=!₂[s*(((1+w^2)/2-w)),s*(0)]
    let pS (s w:ℝ):P:=!₂[s*(((1+w^2)/2-w)+w^2),s*(w)]
    let pY (s w:ℝ):P:=!₂[s*(0),s*(w*((1+w^2)/2-w))]
    let pZ (s w:ℝ):P:=!₂[s*((1+w^2)),s*(w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    Disjoint (interior (convexHull ℝ ({(pY s w),(pQ s w),(pB s w),(pD s w)} : Set P))) (interior (convexHull ℝ ({(pQ s w),(pC s w),(pZ s w),(pS s w)} : Set P))) := by
  intro turn rootOK pC pB pD pQ pS pY pZ s w hs hw
  exact hull_separation _ _ (pQ s w) (pB s w) (pY s w) (detQBY s w hs hw)
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (detQBY s w hs hw).le
      · exact (by simp [turn,mul_comm])
      · exact (by simp [turn,mul_comm])
      · exact (detQBD s w hs hw).le)
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (detBQC s w hs hw).le
      · exact (detBQZ s w hs hw).le
      · exact (detBQS s w hs hw).ge)

theorem src24 :
    let _turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pE (s w:ℝ):P:=!₂[s*((1+w^2)),s*(2/3)]
    let pB (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(1)]
    let pD (s _w:ℝ):P:=!₂[s*(0),s*(2/3)]
    let pQ (s w:ℝ):P:=!₂[s*(((1+w^2)/2-w)),s*(0)]
    let pS (s w:ℝ):P:=!₂[s*(((1+w^2)/2-w)+w^2),s*(w)]
    let pY (s w:ℝ):P:=!₂[s*(0),s*(w*((1+w^2)/2-w))]
    let pZ (s w:ℝ):P:=!₂[s*((1+w^2)),s*(w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    Disjoint (interior (convexHull ℝ ({(pY s w),(pQ s w),(pB s w),(pD s w)} : Set P))) (interior (convexHull ℝ ({(pS s w),(pZ s w),(pE s w),(pB s w)} : Set P))) := by
  intro turn rootOK pE pB pD pQ pS pY pZ s w hs hw
  exact hull_separation _ _ (pQ s w) (pB s w) (pY s w) (detQBY s w hs hw)
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (detQBY s w hs hw).le
      · exact (by simp [turn,mul_comm])
      · exact (by simp [turn,mul_comm])
      · exact (detQBD s w hs hw).le)
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (detBQS s w hs hw).ge
      · exact (detBQZ s w hs hw).le
      · exact (detBQE s w hs hw).le
      · exact (by simp [turn,mul_comm]))

theorem src34 :
    let _turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pC (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    let pE (s w:ℝ):P:=!₂[s*((1+w^2)),s*(2/3)]
    let pB (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(1)]
    let pQ (s w:ℝ):P:=!₂[s*(((1+w^2)/2-w)),s*(0)]
    let pS (s w:ℝ):P:=!₂[s*(((1+w^2)/2-w)+w^2),s*(w)]
    let pZ (s w:ℝ):P:=!₂[s*((1+w^2)),s*(w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    Disjoint (interior (convexHull ℝ ({(pQ s w),(pC s w),(pZ s w),(pS s w)} : Set P))) (interior (convexHull ℝ ({(pS s w),(pZ s w),(pE s w),(pB s w)} : Set P))) := by
  intro turn rootOK pC pE pB pQ pS pZ s w hs hw
  exact hull_separation _ _ (pZ s w) (pS s w) (pQ s w) (detZSQ s w hs hw)
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (detZSQ s w hs hw).le
      · exact (detZSC s w hs hw).le
      · exact (by simp [turn,mul_comm])
      · exact (by simp [turn,mul_comm]))
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (by simp [turn,mul_comm])
      · exact (detSZE s w hs hw).le
      · exact (detSZB s w hs hw).le)

theorem dst01 :
    let _turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pK (s w:ℝ):P:=!₂[s*((1+w^2)),s*((1+w^2))]
    let pG (s w:ℝ):P:=!₂[s*((1+w^2)*(1-((1+w^2)/2-w))),s*((1+w^2))]
    let pH (s w:ℝ):P:=!₂[s*(0),s*((1+w^2)*(1-w))]
    let pP (s w:ℝ):P:=!₂[s*((1+w^2)-((1+w^2)/2-w)),s*((1+w^2)-w*((1+w^2)/2-w))]
    let pN (s w:ℝ):P:=!₂[s*((1+w^2)-2/3*w-((1+w^2)/2-w)),s*(2/3-w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    Disjoint (interior (convexHull ℝ ({(pH s w),(pN s w),(pK s w)} : Set P))) (interior (convexHull ℝ ({(pP s w),(pK s w),(pG s w)} : Set P))) := by
  intro turn rootOK pK pG pH pP pN s w hs hw
  exact hull_separation _ _ (pK s w) (pH s w) (pN s w) (detKHN s w hs hw)
    (by
      rintro z h; rcases h with rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (detKHN s w hs hw).le
      · exact (by simp [turn,mul_comm]))
    (by
      rintro z h; rcases h with rfl|rfl|rfl
      · exact (detHKP s w hs hw).ge
      · exact (by simp [turn,mul_comm])
      · exact (detHKG s w hs hw).le)

theorem dst02 :
    let _turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pF (s w:ℝ):P:=!₂[s*((1+w^2)*(1-((1+w^2)/2-w))),s*(0)]
    let pJ (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    let pK (s w:ℝ):P:=!₂[s*((1+w^2)),s*((1+w^2))]
    let pH (s w:ℝ):P:=!₂[s*(0),s*((1+w^2)*(1-w))]
    let pN (s w:ℝ):P:=!₂[s*((1+w^2)-2/3*w-((1+w^2)/2-w)),s*(2/3-w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    Disjoint (interior (convexHull ℝ ({(pH s w),(pN s w),(pK s w)} : Set P))) (interior (convexHull ℝ ({(pF s w),(pJ s w),(pK s w),(pN s w)} : Set P))) := by
  intro turn rootOK pF pJ pK pH pN s w hs hw
  exact hull_separation _ _ (pN s w) (pK s w) (pH s w) (detNKH s w hs hw)
    (by
      rintro z h; rcases h with rfl|rfl|rfl
      · exact (detNKH s w hs hw).le
      · exact (by simp [turn,mul_comm])
      · exact (by simp [turn,mul_comm]))
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (detKNF s w hs hw).le
      · exact (detKNJ s w hs hw).le
      · exact (by simp [turn,mul_comm])
      · exact (by simp [turn,mul_comm]))

theorem dst03 :
    let _turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pK (s w:ℝ):P:=!₂[s*((1+w^2)),s*((1+w^2))]
    let pG (s w:ℝ):P:=!₂[s*((1+w^2)*(1-((1+w^2)/2-w))),s*((1+w^2))]
    let pT (s w:ℝ):P:=!₂[s*(0),s*((1+w^2))]
    let pH (s w:ℝ):P:=!₂[s*(0),s*((1+w^2)*(1-w))]
    let pP (s w:ℝ):P:=!₂[s*((1+w^2)-((1+w^2)/2-w)),s*((1+w^2)-w*((1+w^2)/2-w))]
    let pN (s w:ℝ):P:=!₂[s*((1+w^2)-2/3*w-((1+w^2)/2-w)),s*(2/3-w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    Disjoint (interior (convexHull ℝ ({(pH s w),(pN s w),(pK s w)} : Set P))) (interior (convexHull ℝ ({(pH s w),(pP s w),(pG s w),(pT s w)} : Set P))) := by
  intro turn rootOK pK pG pT pH pP pN s w hs hw
  exact hull_separation _ _ (pK s w) (pH s w) (pN s w) (detKHN s w hs hw)
    (by
      rintro z h; rcases h with rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (detKHN s w hs hw).le
      · exact (by simp [turn,mul_comm]))
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (detHKP s w hs hw).ge
      · exact (detHKG s w hs hw).le
      · exact (detHKT s w hs hw).le)

theorem dst04 :
    let _turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pI (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pF (s w:ℝ):P:=!₂[s*((1+w^2)*(1-((1+w^2)/2-w))),s*(0)]
    let pK (s w:ℝ):P:=!₂[s*((1+w^2)),s*((1+w^2))]
    let pH (s w:ℝ):P:=!₂[s*(0),s*((1+w^2)*(1-w))]
    let pN (s w:ℝ):P:=!₂[s*((1+w^2)-2/3*w-((1+w^2)/2-w)),s*(2/3-w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    Disjoint (interior (convexHull ℝ ({(pH s w),(pN s w),(pK s w)} : Set P))) (interior (convexHull ℝ ({(pI s w),(pF s w),(pN s w),(pH s w)} : Set P))) := by
  intro turn rootOK pI pF pK pH pN s w hs hw
  exact hull_separation _ _ (pH s w) (pN s w) (pK s w) (detHNK s w hs hw)
    (by
      rintro z h; rcases h with rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (by simp [turn,mul_comm])
      · exact (detHNK s w hs hw).le)
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (detNHI s w hs hw).le
      · exact (detNHF s w hs hw).le
      · exact (by simp [turn,mul_comm])
      · exact (by simp [turn,mul_comm]))

theorem dst12 :
    let _turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pF (s w:ℝ):P:=!₂[s*((1+w^2)*(1-((1+w^2)/2-w))),s*(0)]
    let pJ (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    let pK (s w:ℝ):P:=!₂[s*((1+w^2)),s*((1+w^2))]
    let pG (s w:ℝ):P:=!₂[s*((1+w^2)*(1-((1+w^2)/2-w))),s*((1+w^2))]
    let pP (s w:ℝ):P:=!₂[s*((1+w^2)-((1+w^2)/2-w)),s*((1+w^2)-w*((1+w^2)/2-w))]
    let pN (s w:ℝ):P:=!₂[s*((1+w^2)-2/3*w-((1+w^2)/2-w)),s*(2/3-w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    Disjoint (interior (convexHull ℝ ({(pP s w),(pK s w),(pG s w)} : Set P))) (interior (convexHull ℝ ({(pF s w),(pJ s w),(pK s w),(pN s w)} : Set P))) := by
  intro turn rootOK pF pJ pK pG pP pN s w hs hw
  exact hull_separation _ _ (pP s w) (pK s w) (pG s w) (detPKG s w hs hw)
    (by
      rintro z h; rcases h with rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (by simp [turn,mul_comm])
      · exact (detPKG s w hs hw).le)
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (detKPF s w hs hw).le
      · exact (detKPJ s w hs hw).le
      · exact (by simp [turn,mul_comm])
      · exact (detKPN s w hs hw).le)

theorem dst13 :
    let _turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pK (s w:ℝ):P:=!₂[s*((1+w^2)),s*((1+w^2))]
    let pG (s w:ℝ):P:=!₂[s*((1+w^2)*(1-((1+w^2)/2-w))),s*((1+w^2))]
    let pT (s w:ℝ):P:=!₂[s*(0),s*((1+w^2))]
    let pH (s w:ℝ):P:=!₂[s*(0),s*((1+w^2)*(1-w))]
    let pP (s w:ℝ):P:=!₂[s*((1+w^2)-((1+w^2)/2-w)),s*((1+w^2)-w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    Disjoint (interior (convexHull ℝ ({(pP s w),(pK s w),(pG s w)} : Set P))) (interior (convexHull ℝ ({(pH s w),(pP s w),(pG s w),(pT s w)} : Set P))) := by
  intro turn rootOK pK pG pT pH pP s w hs hw
  exact hull_separation _ _ (pG s w) (pP s w) (pK s w) (detGPK s w hs hw)
    (by
      rintro z h; rcases h with rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (detGPK s w hs hw).le
      · exact (by simp [turn,mul_comm]))
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (detPGH s w hs hw).le
      · exact (by simp [turn,mul_comm])
      · exact (by simp [turn,mul_comm])
      · exact (detPGT s w hs hw).le)

theorem dst14 :
    let _turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pI (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pF (s w:ℝ):P:=!₂[s*((1+w^2)*(1-((1+w^2)/2-w))),s*(0)]
    let pK (s w:ℝ):P:=!₂[s*((1+w^2)),s*((1+w^2))]
    let pG (s w:ℝ):P:=!₂[s*((1+w^2)*(1-((1+w^2)/2-w))),s*((1+w^2))]
    let pH (s w:ℝ):P:=!₂[s*(0),s*((1+w^2)*(1-w))]
    let pP (s w:ℝ):P:=!₂[s*((1+w^2)-((1+w^2)/2-w)),s*((1+w^2)-w*((1+w^2)/2-w))]
    let pN (s w:ℝ):P:=!₂[s*((1+w^2)-2/3*w-((1+w^2)/2-w)),s*(2/3-w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    Disjoint (interior (convexHull ℝ ({(pP s w),(pK s w),(pG s w)} : Set P))) (interior (convexHull ℝ ({(pI s w),(pF s w),(pN s w),(pH s w)} : Set P))) := by
  intro turn rootOK pI pF pK pG pH pP pN s w hs hw
  exact hull_separation _ _ (pP s w) (pK s w) (pG s w) (detPKG s w hs hw)
    (by
      rintro z h; rcases h with rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (by simp [turn,mul_comm])
      · exact (detPKG s w hs hw).le)
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (detKPI s w hs hw).le
      · exact (detKPF s w hs hw).le
      · exact (detKPN s w hs hw).le
      · exact (detKPH s w hs hw).ge)

theorem dst23 :
    let _turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pF (s w:ℝ):P:=!₂[s*((1+w^2)*(1-((1+w^2)/2-w))),s*(0)]
    let pJ (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    let pK (s w:ℝ):P:=!₂[s*((1+w^2)),s*((1+w^2))]
    let pG (s w:ℝ):P:=!₂[s*((1+w^2)*(1-((1+w^2)/2-w))),s*((1+w^2))]
    let pT (s w:ℝ):P:=!₂[s*(0),s*((1+w^2))]
    let pH (s w:ℝ):P:=!₂[s*(0),s*((1+w^2)*(1-w))]
    let pP (s w:ℝ):P:=!₂[s*((1+w^2)-((1+w^2)/2-w)),s*((1+w^2)-w*((1+w^2)/2-w))]
    let pN (s w:ℝ):P:=!₂[s*((1+w^2)-2/3*w-((1+w^2)/2-w)),s*(2/3-w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    Disjoint (interior (convexHull ℝ ({(pF s w),(pJ s w),(pK s w),(pN s w)} : Set P))) (interior (convexHull ℝ ({(pH s w),(pP s w),(pG s w),(pT s w)} : Set P))) := by
  intro turn rootOK pF pJ pK pG pT pH pP pN s w hs hw
  exact hull_separation _ _ (pK s w) (pN s w) (pF s w) (detKNF s w hs hw)
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (detKNF s w hs hw).le
      · exact (detKNJ s w hs hw).le
      · exact (by simp [turn,mul_comm])
      · exact (by simp [turn,mul_comm]))
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (detNKH s w hs hw).le
      · exact (detNKP s w hs hw).le
      · exact (detNKG s w hs hw).le
      · exact (detNKT s w hs hw).le)

theorem dst24 :
    let _turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pI (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pF (s w:ℝ):P:=!₂[s*((1+w^2)*(1-((1+w^2)/2-w))),s*(0)]
    let pJ (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    let pK (s w:ℝ):P:=!₂[s*((1+w^2)),s*((1+w^2))]
    let pH (s w:ℝ):P:=!₂[s*(0),s*((1+w^2)*(1-w))]
    let pN (s w:ℝ):P:=!₂[s*((1+w^2)-2/3*w-((1+w^2)/2-w)),s*(2/3-w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    Disjoint (interior (convexHull ℝ ({(pF s w),(pJ s w),(pK s w),(pN s w)} : Set P))) (interior (convexHull ℝ ({(pI s w),(pF s w),(pN s w),(pH s w)} : Set P))) := by
  intro turn rootOK pI pF pJ pK pH pN s w hs hw
  exact hull_separation _ _ (pN s w) (pF s w) (pJ s w) (detNFJ s w hs hw)
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (detNFJ s w hs hw).le
      · exact (detNFK s w hs hw).le
      · exact (by simp [turn,mul_comm]))
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (detFNI s w hs hw).le
      · exact (by simp [turn,mul_comm])
      · exact (by simp [turn,mul_comm])
      · exact (detFNH s w hs hw).le)

theorem dst34 :
    let _turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pI (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pF (s w:ℝ):P:=!₂[s*((1+w^2)*(1-((1+w^2)/2-w))),s*(0)]
    let pG (s w:ℝ):P:=!₂[s*((1+w^2)*(1-((1+w^2)/2-w))),s*((1+w^2))]
    let pT (s w:ℝ):P:=!₂[s*(0),s*((1+w^2))]
    let pH (s w:ℝ):P:=!₂[s*(0),s*((1+w^2)*(1-w))]
    let pP (s w:ℝ):P:=!₂[s*((1+w^2)-((1+w^2)/2-w)),s*((1+w^2)-w*((1+w^2)/2-w))]
    let pN (s w:ℝ):P:=!₂[s*((1+w^2)-2/3*w-((1+w^2)/2-w)),s*(2/3-w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    Disjoint (interior (convexHull ℝ ({(pH s w),(pP s w),(pG s w),(pT s w)} : Set P))) (interior (convexHull ℝ ({(pI s w),(pF s w),(pN s w),(pH s w)} : Set P))) := by
  intro turn rootOK pI pF pG pT pH pP pN s w hs hw
  exact hull_separation _ _ (pH s w) (pP s w) (pG s w) (detHPG s w hs hw)
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (by simp [turn,mul_comm])
      · exact (detHPG s w hs hw).le
      · exact (detHPT s w hs hw).le)
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (detPHI s w hs hw).le
      · exact (detPHF s w hs hw).le
      · exact (detPHN s w hs hw).le
      · exact (by simp [turn,mul_comm]))

theorem locA :
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pA (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pO (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(-1/3)]
    let pC (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    let pE (s w:ℝ):P:=!₂[s*((1+w^2)),s*(2/3)]
    let pB (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(1)]
    let pD (s _w:ℝ):P:=!₂[s*(0),s*(2/3)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    (pA s w) ∈ (convexHull ℝ ({(pA s w),(pO s w),(pC s w),(pE s w),(pB s w),(pD s w)} : Set P)) := by
  intro rootOK pA pO pC pE pB pD s w hs hw
  exact subset_convexHull ℝ _ (by simp)

theorem locO :
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pA (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pO (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(-1/3)]
    let pC (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    let pE (s w:ℝ):P:=!₂[s*((1+w^2)),s*(2/3)]
    let pB (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(1)]
    let pD (s _w:ℝ):P:=!₂[s*(0),s*(2/3)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    (pO s w) ∈ (convexHull ℝ ({(pA s w),(pO s w),(pC s w),(pE s w),(pB s w),(pD s w)} : Set P)) := by
  intro rootOK pA pO pC pE pB pD s w hs hw
  exact subset_convexHull ℝ _ (by simp)

theorem locC :
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pA (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pO (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(-1/3)]
    let pC (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    let pE (s w:ℝ):P:=!₂[s*((1+w^2)),s*(2/3)]
    let pB (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(1)]
    let pD (s _w:ℝ):P:=!₂[s*(0),s*(2/3)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    (pC s w) ∈ (convexHull ℝ ({(pA s w),(pO s w),(pC s w),(pE s w),(pB s w),(pD s w)} : Set P)) := by
  intro rootOK pA pO pC pE pB pD s w hs hw
  exact subset_convexHull ℝ _ (by simp)

theorem locE :
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pA (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pO (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(-1/3)]
    let pC (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    let pE (s w:ℝ):P:=!₂[s*((1+w^2)),s*(2/3)]
    let pB (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(1)]
    let pD (s _w:ℝ):P:=!₂[s*(0),s*(2/3)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    (pE s w) ∈ (convexHull ℝ ({(pA s w),(pO s w),(pC s w),(pE s w),(pB s w),(pD s w)} : Set P)) := by
  intro rootOK pA pO pC pE pB pD s w hs hw
  exact subset_convexHull ℝ _ (by simp)

theorem locB :
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pA (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pO (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(-1/3)]
    let pC (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    let pE (s w:ℝ):P:=!₂[s*((1+w^2)),s*(2/3)]
    let pB (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(1)]
    let pD (s _w:ℝ):P:=!₂[s*(0),s*(2/3)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    (pB s w) ∈ (convexHull ℝ ({(pA s w),(pO s w),(pC s w),(pE s w),(pB s w),(pD s w)} : Set P)) := by
  intro rootOK pA pO pC pE pB pD s w hs hw
  exact subset_convexHull ℝ _ (by simp)

theorem locD :
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pA (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pO (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(-1/3)]
    let pC (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    let pE (s w:ℝ):P:=!₂[s*((1+w^2)),s*(2/3)]
    let pB (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(1)]
    let pD (s _w:ℝ):P:=!₂[s*(0),s*(2/3)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    (pD s w) ∈ (convexHull ℝ ({(pA s w),(pO s w),(pC s w),(pE s w),(pB s w),(pD s w)} : Set P)) := by
  intro rootOK pA pO pC pE pB pD s w hs hw
  exact subset_convexHull ℝ _ (by simp)

theorem locQ :
    let _turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pA (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pO (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(-1/3)]
    let pC (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    let pE (s w:ℝ):P:=!₂[s*((1+w^2)),s*(2/3)]
    let pB (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(1)]
    let pD (s _w:ℝ):P:=!₂[s*(0),s*(2/3)]
    let pQ (s w:ℝ):P:=!₂[s*(((1+w^2)/2-w)),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    (pQ s w) ∈ (convexHull ℝ ({(pA s w),(pO s w),(pC s w),(pE s w),(pB s w),(pD s w)} : Set P)) := by
  intro turn rootOK pA pO pC pE pB pD pQ s w hs hw
  apply (convex_convexHull ℝ _).segment_subset (locA s w hs hw) (locC s w hs hw)
  exact between_contacts (pD s w) (pA s w) (pC s w) (pE s w) (pA s w) (pC s w) (pQ s w)
    (by simp [turn,mul_comm]) (by simp [turn,mul_comm]) (detDAC s w hs hw) (detCEA s w hs hw) (detDAQ s w hs hw).le (detCEQ s w hs hw).le (detACQ s w hs hw)

theorem locY :
    let _turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pA (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pO (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(-1/3)]
    let pC (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    let pE (s w:ℝ):P:=!₂[s*((1+w^2)),s*(2/3)]
    let pB (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(1)]
    let pD (s _w:ℝ):P:=!₂[s*(0),s*(2/3)]
    let pY (s w:ℝ):P:=!₂[s*(0),s*(w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    (pY s w) ∈ (convexHull ℝ ({(pA s w),(pO s w),(pC s w),(pE s w),(pB s w),(pD s w)} : Set P)) := by
  intro turn rootOK pA pO pC pE pB pD pY s w hs hw
  apply (convex_convexHull ℝ _).segment_subset (locD s w hs hw) (locA s w hs hw)
  exact between_contacts (pB s w) (pD s w) (pA s w) (pC s w) (pD s w) (pA s w) (pY s w)
    (by simp [turn,mul_comm]) (by simp [turn,mul_comm]) (detBDA s w hs hw) (detACD s w hs hw) (detBDY s w hs hw).le (detACY s w hs hw).le (detDAY s w hs hw)

theorem locZ :
    let _turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pA (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pO (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(-1/3)]
    let pC (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    let pE (s w:ℝ):P:=!₂[s*((1+w^2)),s*(2/3)]
    let pB (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(1)]
    let pD (s _w:ℝ):P:=!₂[s*(0),s*(2/3)]
    let pZ (s w:ℝ):P:=!₂[s*((1+w^2)),s*(w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    (pZ s w) ∈ (convexHull ℝ ({(pA s w),(pO s w),(pC s w),(pE s w),(pB s w),(pD s w)} : Set P)) := by
  intro turn rootOK pA pO pC pE pB pD pZ s w hs hw
  apply (convex_convexHull ℝ _).segment_subset (locC s w hs hw) (locE s w hs hw)
  exact between_contacts (pA s w) (pC s w) (pE s w) (pB s w) (pC s w) (pE s w) (pZ s w)
    (by simp [turn,mul_comm]) (by simp [turn,mul_comm]) (detACE s w hs hw) (detEBC s w hs hw) (detACZ s w hs hw).le (detEBZ s w hs hw).le (detCEZ s w hs hw)

theorem locS :
    let _turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pA (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pO (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(-1/3)]
    let pC (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    let pE (s w:ℝ):P:=!₂[s*((1+w^2)),s*(2/3)]
    let pB (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(1)]
    let pD (s _w:ℝ):P:=!₂[s*(0),s*(2/3)]
    let _pQ (s w : ℝ) : P := !₂[s*(((1+w^2)/2-w)),s*(0)]
    let pS (s w:ℝ):P:=!₂[s*(((1+w^2)/2-w)+w^2),s*(w)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    (pS s w) ∈ (convexHull ℝ ({(pA s w),(pO s w),(pC s w),(pE s w),(pB s w),(pD s w)} : Set P)) := by
  intro turn rootOK pA pO pC pE pB pD pQ pS s w hs hw
  apply (convex_convexHull ℝ _).segment_subset (locQ s w hs hw) (locB s w hs hw)
  exact between_contacts (pA s w) (pC s w) (pE s w) (pB s w) (pQ s w) (pB s w) (pS s w)
    (detACQ s w hs hw) (by simp [turn,mul_comm]) (detACB s w hs hw) (detEBQ s w hs hw) (detACS s w hs hw).le (detEBS s w hs hw).le (detQBS s w hs hw)

theorem good0 :
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pA (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pO (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(-1/3)]
    let pC (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    IsPolygonalPiece (convexHull ℝ ({(pA s w),(pO s w),(pC s w)} : Set P)) := by
  intro rootOK pA pO pC s w hs hw
  apply finite_piece_set _ (by simp)
  exact positive_hull (a:=(pA s w)) (b:=(pO s w)) (c:=(pC s w)) (by simp) (by simp) (by simp) (detAOC s w hs hw)

theorem inside0 :
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pA (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pO (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(-1/3)]
    let pC (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    let pE (s w:ℝ):P:=!₂[s*((1+w^2)),s*(2/3)]
    let pB (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(1)]
    let pD (s _w:ℝ):P:=!₂[s*(0),s*(2/3)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    (convexHull ℝ ({(pA s w),(pO s w),(pC s w)} : Set P)) ⊆ (convexHull ℝ ({(pA s w),(pO s w),(pC s w),(pE s w),(pB s w),(pD s w)} : Set P)) := by
  intro rootOK pA pO pC pE pB pD s w hs hw
  exact convexHull_min (by
      rintro z h; rcases h with rfl|rfl|rfl
      · exact locA s w hs hw
      · exact locO s w hs hw
      · exact locC s w hs hw) (convex_convexHull ℝ _)

theorem fits0 :
    let _turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pK (s w:ℝ):P:=!₂[s*((1+w^2)),s*((1+w^2))]
    let pH (s w:ℝ):P:=!₂[s*(0),s*((1+w^2)*(1-w))]
    let pN (s w:ℝ):P:=!₂[s*((1+w^2)-2/3*w-((1+w^2)/2-w)),s*(2/3-w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    (convexHull ℝ ({(pH s w),(pN s w),(pK s w)} : Set P)) ⊆ square (s*(1+w^2)) := by
  intro turn rootOK pK pH pN s w hs hw
  exact convexHull_min (by
      rintro z h; rcases h with rfl|rfl|rfl
      · exact hex_corners s w hs (detIJH s w hs hw).le (detJKH s w hs hw).le (detKTH s w hs hw).le (detTIH s w hs hw).ge
      · exact hex_corners s w hs (detIJN s w hs hw).le (detJKN s w hs hw).le (detKTN s w hs hw).le (detTIN s w hs hw).le
      · exact hex_corners s w hs (detIJK s w hs hw).le (by simp [turn,pK]) (by simp [turn,pK]) (detTIK s w hs hw).le) (square_convex _)

theorem good1 :
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pA (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pQ (s w:ℝ):P:=!₂[s*(((1+w^2)/2-w)),s*(0)]
    let pY (s w:ℝ):P:=!₂[s*(0),s*(w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    IsPolygonalPiece (convexHull ℝ ({(pA s w),(pQ s w),(pY s w)} : Set P)) := by
  intro rootOK pA pQ pY s w hs hw
  apply finite_piece_set _ (by simp)
  exact positive_hull (a:=(pA s w)) (b:=(pQ s w)) (c:=(pY s w)) (by simp) (by simp) (by simp) (detAQY s w hs hw)

theorem inside1 :
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pA (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pO (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(-1/3)]
    let pC (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    let pE (s w:ℝ):P:=!₂[s*((1+w^2)),s*(2/3)]
    let pB (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(1)]
    let pD (s _w:ℝ):P:=!₂[s*(0),s*(2/3)]
    let pQ (s w:ℝ):P:=!₂[s*(((1+w^2)/2-w)),s*(0)]
    let pY (s w:ℝ):P:=!₂[s*(0),s*(w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    (convexHull ℝ ({(pA s w),(pQ s w),(pY s w)} : Set P)) ⊆ (convexHull ℝ ({(pA s w),(pO s w),(pC s w),(pE s w),(pB s w),(pD s w)} : Set P)) := by
  intro rootOK pA pO pC pE pB pD pQ pY s w hs hw
  exact convexHull_min (by
      rintro z h; rcases h with rfl|rfl|rfl
      · exact locA s w hs hw
      · exact locQ s w hs hw
      · exact locY s w hs hw) (convex_convexHull ℝ _)

theorem fits1 :
    let _turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pK (s w:ℝ):P:=!₂[s*((1+w^2)),s*((1+w^2))]
    let pG (s w:ℝ):P:=!₂[s*((1+w^2)*(1-((1+w^2)/2-w))),s*((1+w^2))]
    let pP (s w:ℝ):P:=!₂[s*((1+w^2)-((1+w^2)/2-w)),s*((1+w^2)-w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    (convexHull ℝ ({(pP s w),(pK s w),(pG s w)} : Set P)) ⊆ square (s*(1+w^2)) := by
  intro turn rootOK pK pG pP s w hs hw
  exact convexHull_min (by
      rintro z h; rcases h with rfl|rfl|rfl
      · exact hex_corners s w hs (detIJP s w hs hw).le (detJKP s w hs hw).le (detKTP s w hs hw).le (detTIP s w hs hw).le
      · exact hex_corners s w hs (detIJK s w hs hw).le (by simp [turn,pK]) (by simp [turn,pK]) (detTIK s w hs hw).le
      · exact hex_corners s w hs (detIJG s w hs hw).le (detJKG s w hs hw).le (detKTG s w hs hw).ge (detTIG s w hs hw).le) (square_convex _)

theorem good2 :
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pB (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(1)]
    let pD (s _w:ℝ):P:=!₂[s*(0),s*(2/3)]
    let pQ (s w:ℝ):P:=!₂[s*(((1+w^2)/2-w)),s*(0)]
    let pY (s w:ℝ):P:=!₂[s*(0),s*(w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    IsPolygonalPiece (convexHull ℝ ({(pY s w),(pQ s w),(pB s w),(pD s w)} : Set P)) := by
  intro rootOK pB pD pQ pY s w hs hw
  apply finite_piece_set _ (by simp)
  exact positive_hull (a:=(pY s w)) (b:=(pQ s w)) (c:=(pB s w)) (by simp) (by simp) (by simp) (detYQB s w hs hw)

theorem inside2 :
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pA (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pO (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(-1/3)]
    let pC (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    let pE (s w:ℝ):P:=!₂[s*((1+w^2)),s*(2/3)]
    let pB (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(1)]
    let pD (s _w:ℝ):P:=!₂[s*(0),s*(2/3)]
    let pQ (s w:ℝ):P:=!₂[s*(((1+w^2)/2-w)),s*(0)]
    let pY (s w:ℝ):P:=!₂[s*(0),s*(w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    (convexHull ℝ ({(pY s w),(pQ s w),(pB s w),(pD s w)} : Set P)) ⊆ (convexHull ℝ ({(pA s w),(pO s w),(pC s w),(pE s w),(pB s w),(pD s w)} : Set P)) := by
  intro rootOK pA pO pC pE pB pD pQ pY s w hs hw
  exact convexHull_min (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact locY s w hs hw
      · exact locQ s w hs hw
      · exact locB s w hs hw
      · exact locD s w hs hw) (convex_convexHull ℝ _)

theorem fits2 :
    let _turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pF (s w:ℝ):P:=!₂[s*((1+w^2)*(1-((1+w^2)/2-w))),s*(0)]
    let pJ (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    let pK (s w:ℝ):P:=!₂[s*((1+w^2)),s*((1+w^2))]
    let pN (s w:ℝ):P:=!₂[s*((1+w^2)-2/3*w-((1+w^2)/2-w)),s*(2/3-w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    (convexHull ℝ ({(pF s w),(pJ s w),(pK s w),(pN s w)} : Set P)) ⊆ square (s*(1+w^2)) := by
  intro turn rootOK pF pJ pK pN s w hs hw
  exact convexHull_min (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact hex_corners s w hs (detIJF s w hs hw).ge (detJKF s w hs hw).le (detKTF s w hs hw).le (detTIF s w hs hw).le
      · exact hex_corners s w hs (by simp [turn,pJ]) (by simp [turn,pJ]) (detKTJ s w hs hw).le (detTIJ s w hs hw).le
      · exact hex_corners s w hs (detIJK s w hs hw).le (by simp [turn,pK]) (by simp [turn,pK]) (detTIK s w hs hw).le
      · exact hex_corners s w hs (detIJN s w hs hw).le (detJKN s w hs hw).le (detKTN s w hs hw).le (detTIN s w hs hw).le) (square_convex _)

theorem good3 :
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pC (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    let pQ (s w:ℝ):P:=!₂[s*(((1+w^2)/2-w)),s*(0)]
    let pS (s w:ℝ):P:=!₂[s*(((1+w^2)/2-w)+w^2),s*(w)]
    let pZ (s w:ℝ):P:=!₂[s*((1+w^2)),s*(w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    IsPolygonalPiece (convexHull ℝ ({(pQ s w),(pC s w),(pZ s w),(pS s w)} : Set P)) := by
  intro rootOK pC pQ pS pZ s w hs hw
  apply finite_piece_set _ (by simp)
  exact positive_hull (a:=(pQ s w)) (b:=(pC s w)) (c:=(pZ s w)) (by simp) (by simp) (by simp) (detQCZ s w hs hw)

theorem inside3 :
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pA (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pO (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(-1/3)]
    let pC (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    let pE (s w:ℝ):P:=!₂[s*((1+w^2)),s*(2/3)]
    let pB (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(1)]
    let pD (s _w:ℝ):P:=!₂[s*(0),s*(2/3)]
    let pQ (s w:ℝ):P:=!₂[s*(((1+w^2)/2-w)),s*(0)]
    let pS (s w:ℝ):P:=!₂[s*(((1+w^2)/2-w)+w^2),s*(w)]
    let pZ (s w:ℝ):P:=!₂[s*((1+w^2)),s*(w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    (convexHull ℝ ({(pQ s w),(pC s w),(pZ s w),(pS s w)} : Set P)) ⊆ (convexHull ℝ ({(pA s w),(pO s w),(pC s w),(pE s w),(pB s w),(pD s w)} : Set P)) := by
  intro rootOK pA pO pC pE pB pD pQ pS pZ s w hs hw
  exact convexHull_min (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact locQ s w hs hw
      · exact locC s w hs hw
      · exact locZ s w hs hw
      · exact locS s w hs hw) (convex_convexHull ℝ _)

theorem fits3 :
    let _turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pG (s w:ℝ):P:=!₂[s*((1+w^2)*(1-((1+w^2)/2-w))),s*((1+w^2))]
    let pT (s w:ℝ):P:=!₂[s*(0),s*((1+w^2))]
    let pH (s w:ℝ):P:=!₂[s*(0),s*((1+w^2)*(1-w))]
    let pP (s w:ℝ):P:=!₂[s*((1+w^2)-((1+w^2)/2-w)),s*((1+w^2)-w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    (convexHull ℝ ({(pH s w),(pP s w),(pG s w),(pT s w)} : Set P)) ⊆ square (s*(1+w^2)) := by
  intro turn rootOK pG pT pH pP s w hs hw
  exact convexHull_min (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact hex_corners s w hs (detIJH s w hs hw).le (detJKH s w hs hw).le (detKTH s w hs hw).le (detTIH s w hs hw).ge
      · exact hex_corners s w hs (detIJP s w hs hw).le (detJKP s w hs hw).le (detKTP s w hs hw).le (detTIP s w hs hw).le
      · exact hex_corners s w hs (detIJG s w hs hw).le (detJKG s w hs hw).le (detKTG s w hs hw).ge (detTIG s w hs hw).le
      · exact hex_corners s w hs (detIJT s w hs hw).le (detJKT s w hs hw).le (by simp [turn,pT]) (by simp [turn,pT])) (square_convex _)

theorem good4 :
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pE (s w:ℝ):P:=!₂[s*((1+w^2)),s*(2/3)]
    let pB (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(1)]
    let pS (s w:ℝ):P:=!₂[s*(((1+w^2)/2-w)+w^2),s*(w)]
    let pZ (s w:ℝ):P:=!₂[s*((1+w^2)),s*(w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    IsPolygonalPiece (convexHull ℝ ({(pS s w),(pZ s w),(pE s w),(pB s w)} : Set P)) := by
  intro rootOK pE pB pS pZ s w hs hw
  apply finite_piece_set _ (by simp)
  exact positive_hull (a:=(pS s w)) (b:=(pZ s w)) (c:=(pE s w)) (by simp) (by simp) (by simp) (detSZE s w hs hw)

theorem inside4 :
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pA (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pO (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(-1/3)]
    let pC (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    let pE (s w:ℝ):P:=!₂[s*((1+w^2)),s*(2/3)]
    let pB (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(1)]
    let pD (s _w:ℝ):P:=!₂[s*(0),s*(2/3)]
    let pS (s w:ℝ):P:=!₂[s*(((1+w^2)/2-w)+w^2),s*(w)]
    let pZ (s w:ℝ):P:=!₂[s*((1+w^2)),s*(w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    (convexHull ℝ ({(pS s w),(pZ s w),(pE s w),(pB s w)} : Set P)) ⊆ (convexHull ℝ ({(pA s w),(pO s w),(pC s w),(pE s w),(pB s w),(pD s w)} : Set P)) := by
  intro rootOK pA pO pC pE pB pD pS pZ s w hs hw
  exact convexHull_min (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact locS s w hs hw
      · exact locZ s w hs hw
      · exact locE s w hs hw
      · exact locB s w hs hw) (convex_convexHull ℝ _)

theorem fits4 :
    let _turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pI (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pF (s w:ℝ):P:=!₂[s*((1+w^2)*(1-((1+w^2)/2-w))),s*(0)]
    let pH (s w:ℝ):P:=!₂[s*(0),s*((1+w^2)*(1-w))]
    let pN (s w:ℝ):P:=!₂[s*((1+w^2)-2/3*w-((1+w^2)/2-w)),s*(2/3-w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    (convexHull ℝ ({(pI s w),(pF s w),(pN s w),(pH s w)} : Set P)) ⊆ square (s*(1+w^2)) := by
  intro turn rootOK pI pF pH pN s w hs hw
  exact convexHull_min (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact hex_corners s w hs (by simp [turn,pI]) (detJKI s w hs hw).le (detKTI s w hs hw).le (by simp [turn,pI])
      · exact hex_corners s w hs (detIJF s w hs hw).ge (detJKF s w hs hw).le (detKTF s w hs hw).le (detTIF s w hs hw).le
      · exact hex_corners s w hs (detIJN s w hs hw).le (detJKN s w hs hw).le (detKTN s w hs hw).le (detTIN s w hs hw).le
      · exact hex_corners s w hs (detIJH s w hs hw).le (detJKH s w hs hw).le (detKTH s w hs hw).le (detTIH s w hs hw).ge) (square_convex _)

theorem fan_cover :
    let _turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    let pI (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pF (s w:ℝ):P:=!₂[s*((1+w^2)*(1-((1+w^2)/2-w))),s*(0)]
    let pJ (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    let pK (s w:ℝ):P:=!₂[s*((1+w^2)),s*((1+w^2))]
    let pH (s w:ℝ):P:=!₂[s*(0),s*((1+w^2)*(1-w))]
    let pN (s w:ℝ):P:=!₂[s*((1+w^2)-2/3*w-((1+w^2)/2-w)),s*(2/3-w*((1+w^2)/2-w))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    (convexHull ℝ ({(pI s w),(pJ s w),(pK s w),(pH s w)} : Set P)) ⊆ (convexHull ℝ ({(pI s w),(pF s w),(pN s w),(pH s w)} : Set P)) ∪ (convexHull ℝ ({(pF s w),(pJ s w),(pK s w),(pN s w)} : Set P)) ∪ (convexHull ℝ ({(pH s w),(pN s w),(pK s w)} : Set P)) := by
  intro turn rootOK pI pF pJ pK pH pN s w hs hw
  intro z hz
  have hIF : 0 ≤ turn (pI s w) (pF s w) z := turn_hull (S := ({(pI s w),(pJ s w),(pK s w),(pH s w)} : Set P)) (a := (pI s w)) (b := (pF s w)) (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (detIFJ s w hs hw).ge
      · exact (detIFK s w hs hw).le
      · exact (detIFH s w hs hw).le) z hz
  have hFJ : 0 ≤ turn (pF s w) (pJ s w) z := turn_hull (S := ({(pI s w),(pJ s w),(pK s w),(pH s w)} : Set P)) (a := (pF s w)) (b := (pJ s w)) (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (detFJI s w hs hw).ge
      · exact (by simp [turn,mul_comm])
      · exact (detFJK s w hs hw).le
      · exact (detFJH s w hs hw).le) z hz
  have hJK : 0 ≤ turn (pJ s w) (pK s w) z := turn_hull (S := ({(pI s w),(pJ s w),(pK s w),(pH s w)} : Set P)) (a := (pJ s w)) (b := (pK s w)) (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (detJKI s w hs hw).le
      · exact (by simp [turn,mul_comm])
      · exact (by simp [turn,mul_comm])
      · exact (detJKH s w hs hw).le) z hz
  have hKH : 0 ≤ turn (pK s w) (pH s w) z := turn_hull (S := ({(pI s w),(pJ s w),(pK s w),(pH s w)} : Set P)) (a := (pK s w)) (b := (pH s w)) (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (detKHI s w hs hw).le
      · exact (detKHJ s w hs hw).le
      · exact (by simp [turn,mul_comm])
      · exact (by simp [turn,mul_comm])) z hz
  have hHI : 0 ≤ turn (pH s w) (pI s w) z := turn_hull (S := ({(pI s w),(pJ s w),(pK s w),(pH s w)} : Set P)) (a := (pH s w)) (b := (pI s w)) (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (detHIJ s w hs hw).le
      · exact (detHIK s w hs hw).le
      · exact (by simp [turn,mul_comm])) z hz
  exact fan (pI s w) (pF s w) (pJ s w) (pK s w) (pH s w) (pN s w) z
    (detHFN s w hs hw) (detFKN s w hs hw) (detKHN s w hs hw) (detIFN s w hs hw) (detINH s w hs hw) (detFJK s w hs hw) (detFKN s w hs hw) (detHNK s w hs hw)
    hIF hFJ hJK hKH hHI

theorem hex_parameters :
    let rootOK (w:ℝ):Prop:=3*w^4+6*w^2-1=0∧3*w^5+6*w^3-w=0∧3*w^6+6*w^4-w^2=0∧3*w^7+6*w^5-w^3=0∧3*w^8+6*w^6-w^4=0∧0.393≤w∧w≤0.394∧0.393^2≤w^2∧w^2≤0.394^2∧0.393^3≤w^3∧w^3≤0.394^3
    ∃ w c : ℝ, 0 < c ∧ rootOK w ∧
    1+w^2 = 2*Real.sqrt 3/3 ∧ c^2+(w*c)^2=1 := by
  intro rootOK
  let u := Real.sqrt 3
  have us : u^2=3 := Real.sq_sqrt (by norm_num)
  have ul : 1.7320 ≤ u := by nlinarith [show 0 ≤ u from Real.sqrt_nonneg _]
  have uh : u ≤ 1.7321 := by nlinarith
  let w := Real.sqrt (2*u/3-1)
  have ws : w^2=2*u/3-1 := Real.sq_sqrt (by linarith)
  have wl : 0.393 ≤ w := by nlinarith [show 0 ≤ w from Real.sqrt_nonneg _]
  have wh : w ≤ 0.394 := by nlinarith
  have fourth : 3*w^4+6*w^2-1=0 := by
    rw [show w^4=(w^2)^2 by ring,ws]; linarith only [us]
  have fifth : 3*w^5+6*w^3-w=0 := by linarith only [congrArg (fun x => x*w) fourth]
  have sixth : 3*w^6+6*w^4-w^2=0 := by linarith only [congrArg (fun x => x*w^2) fourth]
  have seventh : 3*w^7+6*w^5-w^3=0 := by linarith only [congrArg (fun x => x*w^3) fourth]
  have eighth : 3*w^8+6*w^6-w^4=0 := by linarith only [congrArg (fun x => x*w^4) fourth]
  let c := Real.sqrt (1/(1+w^2))
  have norm : c^2+(w*c)^2=1 := by
    rw [mul_pow,show c^2=1/(1+w^2) from Real.sq_sqrt (by positivity)]
    field_simp
    <;> ring
  exact ⟨w,c,Real.sqrt_pos.mpr (by positivity),
    ⟨fourth,fifth,sixth,seventh,eighth,wl,wh,
      pow_le_pow_left₀ (by norm_num) wl 2,pow_le_pow_left₀ (by linarith) wh 2,
      pow_le_pow_left₀ (by norm_num) wl 3,pow_le_pow_left₀ (by linarith) wh 3⟩,
    show 1+w^2=2*u/3 by linarith,norm⟩

set_option maxHeartbeats 800000 in
theorem oriented_hexagon :
    let pA (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pO (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(-1/3)]
    let pC (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    let pE (s w:ℝ):P:=!₂[s*((1+w^2)),s*(2/3)]
    let pB (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(1)]
    let pD (s _w:ℝ):P:=!₂[s*(0),s*(2/3)]
    ∀ (w : ℝ) (_hw : 1+w^2=2*Real.sqrt 3/3),
    ∃ g : P ≃ᵢ P, g '' regularPolygon 6 =
      convexHull ℝ ({pA (3/2) w,pO (3/2) w,pC (3/2) w,pE (3/2) w,pB (3/2) w,pD (3/2) w}:Set P) := by
  intro pA pO pC pE pB pD w hw
  obtain ⟨g,hg⟩ := affine_rotate 0 1 (Real.sqrt 3/2) (3/2) (by norm_num)
  refine ⟨g,?_⟩
  let F := g.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap
  have eq := F.image_convexHull (range fun i : Fin 6 => vertex 6 i.val)
  rw [← range_comp] at eq
  refine eq.trans (congrArg (convexHull ℝ) ?_)
  have a : 2*π*1/6 = π/3 := by ring
  have a' : 2*π/6 = π/3 := by ring
  have b : 2*π*2/6 = π-π/3 := by ring
  have c : 2*π*3/6 = π := by ring
  have d : 2*π*4/6 = π/3+π := by ring
  have e : 2*π*5/6 = 2*π-π/3 := by ring
  have vv : (fun i : Fin 6 => g (vertex 6 i.val)) =
      ![pB (3/2) w,pD (3/2) w,pA (3/2) w,pO (3/2) w,pC (3/2) w,pE (3/2) w] := by
    funext i; fin_cases i <;> ext j <;> fin_cases j <;>
      norm_num [hg,vertex,a,a',b,c,d,e,Real.cos_pi_sub,Real.sin_pi_sub,
        Real.cos_add_pi,Real.sin_add_pi,Real.sin_two_pi_sub,Real.cos_two_pi_sub,
        Real.cos_pi_div_three,Real.sin_pi_div_three,pA,pO,pC,pE,pB,pD,hw] <;> ring
  change range (fun i : Fin 6 => g (vertex 6 i.val)) = _
  rw [vv]
  ext p
  simp
  <;> tauto

theorem send0 :
    let pA (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pO (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(-1/3)]
    let pC (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    let pK (s w:ℝ):P:=!₂[s*((1+w^2)),s*((1+w^2))]
    let pH (s w:ℝ):P:=!₂[s*(0),s*((1+w^2)*(1-w))]
    let pN (s w:ℝ):P:=!₂[s*((1+w^2)-2/3*w-((1+w^2)/2-w)),s*(2/3-w*((1+w^2)/2-w))]
    ∀ (s w c : ℝ) (_hw : 3*w^4+6*w^2-1=0) (_norm : c^2+(w*c)^2=1),
    ∃ g : P ≃ᵢ P, g '' (convexHull ℝ ({(pA s w),(pO s w),(pC s w)} : Set P)) =
    (convexHull ℝ ({(pH (s*c) w),(pN (s*c) w),(pK (s*c) w)} : Set P)) := by
  intro pA pO pC pK pH pN s w c hw norm
  obtain ⟨g,hg⟩ := affine_rotate c (w*c)
    (c+s*c*((1+w^2)/2-w*1-((1+w^2)/2-w)))
    (w*c+s*c*(w*((1+w^2)/2)+1-w*((1+w^2)+((1+w^2)/2-w))+0)) norm
  refine ⟨g,?_⟩
  rw [image_hull]
  apply congrArg (convexHull ℝ)
  have rel := congrArg (fun t => s*c*t) hw
  have e0 : g (pA s w) = pH (s*c) w := by
    rw [hg]; unfold pA pH; ext i; fin_cases i <;> dsimp <;> ring
  have e1 : g (pO s w) = pN (s*c) w := by
    ext i; fin_cases i <;> simp [hg,pO,pN] <;> linarith only [rel]
  have e2 : g (pC s w) = pK (s*c) w := by
    ext i; fin_cases i <;> simp [hg,pC,pK] <;> linarith only [rel]
  simp only [Set.image_insert_eq,Set.image_singleton,e0,e1,e2]

theorem send1 :
    let pA (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pQ (s w:ℝ):P:=!₂[s*(((1+w^2)/2-w)),s*(0)]
    let pY (s w:ℝ):P:=!₂[s*(0),s*(w*((1+w^2)/2-w))]
    let pK (s w:ℝ):P:=!₂[s*((1+w^2)),s*((1+w^2))]
    let pG (s w:ℝ):P:=!₂[s*((1+w^2)*(1-((1+w^2)/2-w))),s*((1+w^2))]
    let pP (s w:ℝ):P:=!₂[s*((1+w^2)-((1+w^2)/2-w)),s*((1+w^2)-w*((1+w^2)/2-w))]
    ∀ (s w c : ℝ) (_hw : 3*w^4+6*w^2-1=0) (_norm : c^2+(w*c)^2=1),
    ∃ g : P ≃ᵢ P, g '' (convexHull ℝ ({(pA s w),(pQ s w),(pY s w)} : Set P)) =
    (convexHull ℝ ({(pP (s*c) w),(pK (s*c) w),(pG (s*c) w)} : Set P)) := by
  intro pA pQ pY pK pG pP s w c hw norm
  obtain ⟨g,hg⟩ := affine_rotate c (w*c)
    (c+s*c*((1+w^2)-w*0-((1+w^2)/2-w)))
    (w*c+s*c*(w*((1+w^2))+0-w*((1+w^2)+((1+w^2)/2-w))+(1+w^2))) norm
  refine ⟨g,?_⟩
  rw [image_hull]
  apply congrArg (convexHull ℝ)
  have rel := congrArg (fun t => s*c*t) hw
  have e0 : g (pA s w) = pP (s*c) w := by
    rw [hg]; unfold pA pP; ext i; fin_cases i <;> dsimp <;> ring
  have e1 : g (pQ s w) = pK (s*c) w := by
    ext i; fin_cases i <;> simp [hg,pQ,pK] <;> linarith only [rel]
  have e2 : g (pY s w) = pG (s*c) w := by
    ext i; fin_cases i <;> simp [hg,pY,pG] <;> linarith only [rel]
  simp only [Set.image_insert_eq,Set.image_singleton,e0,e1,e2]

theorem send2 :
    let pB (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(1)]
    let pD (s _w:ℝ):P:=!₂[s*(0),s*(2/3)]
    let pQ (s w:ℝ):P:=!₂[s*(((1+w^2)/2-w)),s*(0)]
    let pY (s w:ℝ):P:=!₂[s*(0),s*(w*((1+w^2)/2-w))]
    let pF (s w:ℝ):P:=!₂[s*((1+w^2)*(1-((1+w^2)/2-w))),s*(0)]
    let pJ (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    let pK (s w:ℝ):P:=!₂[s*((1+w^2)),s*((1+w^2))]
    let pN (s w:ℝ):P:=!₂[s*((1+w^2)-2/3*w-((1+w^2)/2-w)),s*(2/3-w*((1+w^2)/2-w))]
    ∀ (s w c : ℝ) (_hw : 3*w^4+6*w^2-1=0) (_norm : c^2+(w*c)^2=1),
    ∃ g : P ≃ᵢ P, g '' (convexHull ℝ ({(pY s w),(pQ s w),(pB s w),(pD s w)} : Set P)) =
    (convexHull ℝ ({(pF (s*c) w),(pJ (s*c) w),(pK (s*c) w),(pN (s*c) w)} : Set P)) := by
  intro pB pD pQ pY pF pJ pK pN s w c hw norm
  obtain ⟨g,hg⟩ := affine_rotate c (w*c)
    (c+s*c*((1+w^2)-w*0-((1+w^2)/2-w)))
    (w*c+s*c*(w*((1+w^2))+0-w*((1+w^2)+((1+w^2)/2-w))+0)) norm
  refine ⟨g,?_⟩
  rw [image_hull]
  apply congrArg (convexHull ℝ)
  have rel := congrArg (fun t => s*c*t) hw
  have e0 : g (pY s w) = pF (s*c) w := by
    ext i; fin_cases i <;> simp [hg,pY,pF] <;> linarith only [rel]
  have e1 : g (pQ s w) = pJ (s*c) w := by
    ext i; fin_cases i <;> simp [hg,pQ,pJ] <;> linarith only [rel]
  have e2 : g (pB s w) = pK (s*c) w := by
    ext i; fin_cases i <;> simp [hg,pB,pK] <;> linarith only [rel]
  have e3 : g (pD s w) = pN (s*c) w := by
    ext i; fin_cases i <;> simp [hg,pD,pN] <;> linarith only [rel]
  simp only [Set.image_insert_eq,Set.image_singleton,e0,e1,e2,e3]

theorem send3 :
    let pC (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    let pQ (s w:ℝ):P:=!₂[s*(((1+w^2)/2-w)),s*(0)]
    let pS (s w:ℝ):P:=!₂[s*(((1+w^2)/2-w)+w^2),s*(w)]
    let pZ (s w:ℝ):P:=!₂[s*((1+w^2)),s*(w*((1+w^2)/2-w))]
    let pG (s w:ℝ):P:=!₂[s*((1+w^2)*(1-((1+w^2)/2-w))),s*((1+w^2))]
    let pT (s w:ℝ):P:=!₂[s*(0),s*((1+w^2))]
    let pH (s w:ℝ):P:=!₂[s*(0),s*((1+w^2)*(1-w))]
    let pP (s w:ℝ):P:=!₂[s*((1+w^2)-((1+w^2)/2-w)),s*((1+w^2)-w*((1+w^2)/2-w))]
    ∀ (s w c : ℝ) (_hw : 3*w^4+6*w^2-1=0) (_norm : c^2+(w*c)^2=1),
    ∃ g : P ≃ᵢ P, g '' (convexHull ℝ ({(pQ s w),(pC s w),(pZ s w),(pS s w)} : Set P)) =
    (convexHull ℝ ({(pH (s*c) w),(pP (s*c) w),(pG (s*c) w),(pT (s*c) w)} : Set P)) := by
  intro pC pQ pS pZ pG pT pH pP s w c hw norm
  obtain ⟨g,hg⟩ := affine_rotate c (w*c)
    (c+s*c*(0-w*0-((1+w^2)/2-w)))
    (w*c+s*c*(w*(0)+0-w*((1+w^2)+((1+w^2)/2-w))+(1+w^2))) norm
  refine ⟨g,?_⟩
  rw [image_hull]
  apply congrArg (convexHull ℝ)
  have rel := congrArg (fun t => s*c*t) hw
  have e0 : g (pQ s w) = pH (s*c) w := by
    ext i; fin_cases i <;> simp [hg,pQ,pH] <;> linarith only [rel]
  have e1 : g (pC s w) = pP (s*c) w := by
    ext i; fin_cases i <;> simp [hg,pC,pP] <;> linarith only [rel]
  have e2 : g (pZ s w) = pG (s*c) w := by
    ext i; fin_cases i <;> simp [hg,pZ,pG] <;> linarith only [rel]
  have e3 : g (pS s w) = pT (s*c) w := by
    ext i; fin_cases i <;> simp [hg,pS,pT] <;> linarith only [rel]
  simp only [Set.image_insert_eq,Set.image_singleton,e0,e1,e2,e3]

theorem send4 :
    let pE (s w:ℝ):P:=!₂[s*((1+w^2)),s*(2/3)]
    let pB (s w:ℝ):P:=!₂[s*((1+w^2)/2),s*(1)]
    let pS (s w:ℝ):P:=!₂[s*(((1+w^2)/2-w)+w^2),s*(w)]
    let pZ (s w:ℝ):P:=!₂[s*((1+w^2)),s*(w*((1+w^2)/2-w))]
    let pI (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pF (s w:ℝ):P:=!₂[s*((1+w^2)*(1-((1+w^2)/2-w))),s*(0)]
    let pH (s w:ℝ):P:=!₂[s*(0),s*((1+w^2)*(1-w))]
    let pN (s w:ℝ):P:=!₂[s*((1+w^2)-2/3*w-((1+w^2)/2-w)),s*(2/3-w*((1+w^2)/2-w))]
    ∀ (s w c : ℝ) (_hw : 3*w^4+6*w^2-1=0) (_norm : c^2+(w*c)^2=1),
    ∃ g : P ≃ᵢ P, g '' (convexHull ℝ ({(pS s w),(pZ s w),(pE s w),(pB s w)} : Set P)) =
    (convexHull ℝ ({(pI (s*c) w),(pF (s*c) w),(pN (s*c) w),(pH (s*c) w)} : Set P)) := by
  intro pE pB pS pZ pI pF pH pN s w c hw norm
  obtain ⟨g,hg⟩ := affine_rotate c (w*c)
    (c+s*c*(0-w*0-((1+w^2)/2-w)))
    (w*c+s*c*(w*(0)+0-w*((1+w^2)+((1+w^2)/2-w))+0)) norm
  refine ⟨g,?_⟩
  rw [image_hull]
  apply congrArg (convexHull ℝ)
  have rel := congrArg (fun t => s*c*t) hw
  have e0 : g (pS s w) = pI (s*c) w := by
    ext i; fin_cases i <;> simp [hg,pS,pI] <;> linarith only [rel]
  have e1 : g (pZ s w) = pF (s*c) w := by
    ext i; fin_cases i <;> simp [hg,pZ,pF] <;> linarith only [rel]
  have e2 : g (pE s w) = pN (s*c) w := by
    ext i; fin_cases i <;> simp [hg,pE,pN] <;> linarith only [rel]
  have e3 : g (pB s w) = pH (s*c) w := by
    ext i; fin_cases i <;> simp [hg,pB,pH] <;> linarith only [rel]
  simp only [Set.image_insert_eq,Set.image_singleton,e0,e1,e2,e3]

theorem five_partition {U V X Y W Z : Set P}
    (c : Z ⊆ U ∪ ((V ∪ X) ∪ (Y ∪ W))) (a : U ⊆ Z) (b : V ⊆ Z)
    (d : X ⊆ Z) (e : Y ⊆ Z) (f : W ⊆ Z) :
    (⋃ i : Fin 5, ![U,V,X,Y,W] i) = Z := by
  ext p
  simp only [mem_iUnion,Fin.exists_fin_succ]
  constructor
  · intro hp
    rcases hp with h|h|h|h|h|h
    · exact a h
    · exact b h
    · exact d h
    · exact e h
    · exact f h
    · obtain ⟨i,_⟩ := h; exact Fin.elim0 i
  · intro hp
    rcases c hp with h|((h|h)|(h|h))
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))

theorem five_separate {U V X Y W : Set P}
    (hUV : Disjoint (interior U) (interior V))
    (hUX : Disjoint (interior U) (interior X))
    (hUY : Disjoint (interior U) (interior Y))
    (hUW : Disjoint (interior U) (interior W))
    (hVX : Disjoint (interior V) (interior X))
    (hVY : Disjoint (interior V) (interior Y))
    (hVW : Disjoint (interior V) (interior W))
    (hXY : Disjoint (interior X) (interior Y))
    (hXW : Disjoint (interior X) (interior W))
    (hYW : Disjoint (interior Y) (interior W)) :
    Pairwise fun i j : Fin 5 => Disjoint (interior (![U,V,X,Y,W] i)) (interior (![U,V,X,Y,W] j)) := by
  intro i j ne
  fin_cases i <;> fin_cases j
  · exact (ne rfl).elim
  · exact hUV
  · exact hUX
  · exact hUY
  · exact hUW
  · exact hUV.symm
  · exact (ne rfl).elim
  · exact hVX
  · exact hVY
  · exact hVW
  · exact hUX.symm
  · exact hVX.symm
  · exact (ne rfl).elim
  · exact hXY
  · exact hXW
  · exact hUY.symm
  · exact hVY.symm
  · exact hXY.symm
  · exact (ne rfl).elim
  · exact hYW
  · exact hUW.symm
  · exact hVW.symm
  · exact hXW.symm
  · exact hYW.symm
  · exact (ne rfl).elim

theorem hex_square :
    let pI (s _w:ℝ):P:=!₂[s*(0),s*(0)]
    let pJ (s w:ℝ):P:=!₂[s*((1+w^2)),s*(0)]
    let pK (s w:ℝ):P:=!₂[s*((1+w^2)),s*((1+w^2))]
    let pT (s w:ℝ):P:=!₂[s*(0),s*((1+w^2))]
    ∀ (s w : ℝ) (_hs : 0 < s),
    square (s*(1+w^2)) ⊆ convexHull ℝ ({pI s w,pJ s w,pK s w,pT s w}:Set P) := by
  intro pI pJ pK pT s w hs
  rw [square_triangles (by positivity : 0 < s*(1+w^2))]
  apply union_subset <;> apply convexHull_mono <;> rintro _ ⟨i,rfl⟩ <;>
    fin_cases i <;> simp [pI,pJ,pK,pT]

theorem glue_five {A B U V X Y W U' V' X' Y' W' : Set P} {f g h l m : P ≃ᵢ P}
    (uf : f '' U = U') (vg : g '' V = V') (xh : h '' X = X') (yl : l '' Y = Y') (wm : m '' W = W')
    (u : IsPolygonalPiece U) (v : IsPolygonalPiece V) (x : IsPolygonalPiece X)
    (y : IsPolygonalPiece Y) (w : IsPolygonalPiece W)
    (src : (⋃ i : Fin 5, ![U,V,X,Y,W] i) = A)
    (sp : Pairwise fun i j : Fin 5 => Disjoint (interior (![U,V,X,Y,W] i)) (interior (![U,V,X,Y,W] j)))
    (dst : (⋃ i : Fin 5, ![U',V',X',Y',W'] i) = B)
    (dp : Pairwise fun i j : Fin 5 => Disjoint (interior (![U',V',X',Y',W'] i)) (interior (![U',V',X',Y',W'] j))) :
    DissectsInto A B 5 := by
  let C : Fin 5 → Set P := ![U,V,X,Y,W]
  let T : Fin 5 → Set P := ![U',V',X',Y',W']
  let G : Fin 5 → P ≃ᵢ P := ![f,g,h,l,m]
  have eqG (i : Fin 5) : G i '' C i = T i := by
    fin_cases i
    · exact uf
    · exact vg
    · exact xh
    · exact yl
    · exact wm
  refine ⟨C,G,?_,src,sp,?_,?_⟩
  · intro j
    fin_cases j
    · exact u
    · exact v
    · exact x
    · exact y
    · exact w
  · simp only [eqG]; exact dst
  · intro i j ne
    rw [eqG,eqG]; exact dp ne

set_option maxHeartbeats 1000000 in
theorem hexagon_five : ∃ t : ℝ, 0 < t ∧ DissectsInto (regularPolygon 6) (square t) 5 := by
  obtain ⟨w,c,hc,hw,eq,norm⟩ := hex_parameters
  obtain ⟨f,orient⟩ := oriented_hexagon w eq
  let s : ℝ := 3/2
  have hs : 0 < s := by norm_num [s]
  let t := s*c
  have ht : 0 < t := mul_pos hs hc
  refine ⟨t*(1+w^2),by positivity,pullback f orient ?_⟩
  obtain ⟨g0,e0⟩ := send0 s w c hw.1 norm
  obtain ⟨g1,e1⟩ := send1 s w c hw.1 norm
  obtain ⟨g2,e2⟩ := send2 s w c hw.1 norm
  obtain ⟨g3,e3⟩ := send3 s w c hw.1 norm
  obtain ⟨g4,e4⟩ := send4 s w c hw.1 norm
  refine glue_five e0 e1 e2 e3 e4
    (good0 s w hs hw) (good1 s w hs hw) (good2 s w hs hw) (good3 s w hs hw) (good4 s w hs hw) ?_ ?_ ?_ ?_
  · apply five_partition _ (inside0 s w hs hw) (inside1 s w hs hw) (inside2 s w hs hw) (inside3 s w hs hw) (inside4 s w hs hw)
    intro z hz
    rcases cut0 s w hs hw hz with a|b
    · exact Or.inr ((union_subset_union (cut2 s w hs hw) (cut3 s w hs hw)) (cut1 s w hs hw a))
    · exact Or.inl b
  · exact five_separate (src01 s w hs hw)
      (src02 s w hs hw)
      (src03 s w hs hw)
      (src04 s w hs hw)
      (src12 s w hs hw)
      (src13 s w hs hw)
      (src14 s w hs hw)
      (src23 s w hs hw)
      (src24 s w hs hw)
      (src34 s w hs hw)
  · apply five_partition _ (fits0 t w ht hw) (fits1 t w ht hw) (fits2 t w ht hw) (fits3 t w ht hw) (fits4 t w ht hw)
    intro z hz
    rcases cut4 t w ht hw (hex_square t w ht hz) with a|b
    · rcases fan_cover t w ht hw a with (x|x)|x
      · exact Or.inr (Or.inr (Or.inr x))
      · exact Or.inr (Or.inl (Or.inr x))
      · exact Or.inl x
    · rcases cut5 t w ht hw b with x|x
      · exact Or.inr (Or.inl (Or.inl x))
      · exact Or.inr (Or.inr (Or.inl x))
  · exact five_separate (dst01 t w ht hw)
      (dst02 t w ht hw)
      (dst03 t w ht hw)
      (dst04 t w ht hw)
      (dst12 t w ht hw)
      (dst13 t w ht hw)
      (dst14 t w ht hw)
      (dst23 t w ht hw)
      (dst24 t w ht hw)
      (dst34 t w ht hw)

end Hexagon

theorem hex_interval : 3 ≤ a 6 ∧ a 6 ≤ 5 := by
  let S := {k : ℕ | ∃ s : ℝ, 0 < s ∧ DissectsInto (regularPolygon 6) (square s) k}
  have known : 5 ∈ S := Hexagon.hexagon_five
  change 3 ≤ sInf S ∧ sInf S ≤ 5
  refine ⟨?_,Nat.sInf_le known⟩
  obtain ⟨s,hs,h⟩ := show sInf S ∈ S from Nat.sInf_mem ⟨_,known⟩
  exact atLeastThree (Or.inr (by decide : 5 ≤ 6)) hs h

/- Four congruent outer pentagons and a central square.
Coordinates reconstructed from the historical dissection illustrated
by Gavin Theobald, SquareEven.html#Octagon. The source and target
use the same four-sector lemma with two different linear inequalities. -/
namespace Octagon
open Dudeney Hexagon Real

theorem sectors (x y h b : ℝ) (hh : 0 < h) (hb : b = 0 ∨ b = 1) :
    let gate (u v : ℝ) := h ≤ u ∧ (b-1)*h ≤ v+b*u ∧ b*v ≤ u
    (-h ≤ x ∧ x ≤ h ∧ -h ≤ y ∧ y ≤ h) ∨
    gate x y ∨ gate (-y) x ∨ gate (-x) (-y) ∨ gate y (-x) := by
  intro gate
  unfold gate
  rcases hb with rfl|rfl <;> simp only [zero_mul,one_mul] <;> grind

theorem strict_gate (J : P ≃ᵢ P) (h b : ℝ) (hb : b = 0 ∨ b = 1) (U : Set P)
    (gate : ∀ p ∈ U, h ≤ J p 0 ∧ (b-1)*h ≤ J p 1+b*J p 0 ∧ b*J p 1 ≤ J p 0)
    (p : P) (hp : p ∈ interior U) :
    h < J p 0 ∧ (b-1)*h < J p 1+b*J p 0 ∧ b*J p 1 < J p 0 := by
  let f (t : ℝ) := J.symm (J p + t • (!₂[-2,-1] : P))
  have cf : Continuous f := by unfold f; fun_prop
  have lim : Tendsto f (𝓝[>] 0) (𝓝 p) := by
    simpa [f] using (cf.continuousWithinAt (s:=Ioi 0) (x:=0)).tendsto
  have hh : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo 0 1 := Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨t,⟨ht,_⟩,hp'⟩ := (hh.and (lim.eventually (mem_interior_iff_mem_nhds.mp hp))).exists
  have H := gate _ hp'
  simp [f] at H
  rcases hb with rfl|rfl <;> constructor <;> [linarith; constructor <;> linarith; linarith; constructor <;> linarith]

theorem blades (Z C U : Set P) (r J : P ≃ᵢ P) (h b : ℝ) (hh : 0 < h)
    (hb : b = 0 ∨ b = 1)
    (rv : ∀ p : P, r p = !₂[p 1,-p 0])
    (jr : ∀ p : P, J (r p) = r (J p))
    (rz : r '' Z = Z)
    (cs : C ⊆ Z)
    (core : ∀ p : P, p ∈ C ↔ -h ≤ J p 0 ∧ J p 0 ≤ h ∧ -h ≤ J p 1 ∧ J p 1 ≤ h)
    (blade : ∀ p : P, p ∈ U ↔ p ∈ Z ∧ h ≤ J p 0 ∧ (b-1)*h ≤ J p 1+b*J p 0 ∧ b*J p 1 ≤ J p 0) :
    let V := r '' U
    let W := r '' V
    let X := r '' W
    (⋃ i : Fin 5, ![C,U,V,W,X] i) = Z ∧
    Pairwise fun i j : Fin 5 => Disjoint (interior (![C,U,V,W,X] i)) (interior (![C,U,V,W,X] j)) := by
  intro V W X
  have back (p : P) : J (r.symm p) = !₂[-J p 1,J p 0] := by
    have H := jr (r.symm p)
    rw [r.apply_symm_apply,rv] at H
    ext i
    fin_cases i <;> simp [H]
  have zback (p : P) : r.symm p ∈ Z ↔ p ∈ Z := by
    calc
      _ ↔ r (r.symm p) ∈ r '' Z := (r.injective.mem_set_image).symm
      _ ↔ p ∈ Z := by rw [rz,r.apply_symm_apply]
  have next (p : P) (Y : Set P) : p ∈ r '' Y ↔ r.symm p ∈ Y := by
    calc
      _ ↔ r (r.symm p) ∈ r '' Y := by rw [r.apply_symm_apply]
      _ ↔ r.symm p ∈ Y := r.injective.mem_set_image
  have roll (Y : Set P) (sub : Y ⊆ Z) : r '' Y ⊆ Z :=
    (image_mono sub).trans rz.subset
  have us : U ⊆ Z := fun p hp => ((blade p).mp hp).1
  constructor
  · apply five_partition _ cs us (roll U us) (roll V (roll U us)) (roll W (roll V (roll U us)))
    intro p hp
    rcases sectors (J p 0) (J p 1) h b hh hb with c|a|a|a|a
    · exact Or.inl ((core p).mpr c)
    · exact Or.inr (Or.inl (Or.inl ((blade p).mpr ⟨hp,a⟩)))
    · refine Or.inr (Or.inl (Or.inr ?_))
      change p ∈ r '' U
      rw [next,blade,zback,back]
      exact ⟨hp,a⟩
    · refine Or.inr (Or.inr (Or.inl ?_))
      change p ∈ r '' (r '' U)
      rw [next,next,blade,zback,zback,back,back]
      simpa using And.intro hp a
    · refine Or.inr (Or.inr (Or.inr ?_))
      change p ∈ r '' (r '' (r '' U))
      rw [next,next,next,blade,zback,zback,zback,back,back,back]
      simpa using And.intro hp a
  · have step (p : P) (Y : Set P) (hp : p ∈ interior (r '' Y)) : r.symm p ∈ interior Y := by
      rw [show interior (r '' Y) = r '' interior Y from (r.toHomeomorph.image_interior _).symm,next] at hp
      exact hp
    have uc := strict_gate J h b hb U (fun q hq => ((blade q).mp hq).2)
    have cc (p : P) (hp : p ∈ interior C) := (core p).mp (interior_subset hp)
    have vc (p : P) (hp : p ∈ interior V) :
        h < -J p 1 ∧ (b-1)*h < J p 0+b*(-J p 1) ∧ b*J p 0 < -J p 1 := by
      simpa [back] using uc _ (step p U hp)
    have wc (p : P) (hp : p ∈ interior W) :
        h < -J p 0 ∧ (b-1)*h < -J p 1+b*(-J p 0) ∧ b*(-J p 1) < -J p 0 := by
      simpa [back] using vc _ (step p V hp)
    have xc (p : P) (hp : p ∈ interior X) :
        h < J p 1 ∧ (b-1)*h < -J p 0+b*J p 1 ∧ b*(-J p 0) < J p 1 := by
      simpa [back] using wc _ (step p W hp)
    apply five_separate
    · refine Set.disjoint_left.mpr ?_
      intro p hp hq
      have m := cc p hp
      have n := uc p hq
      rcases hb with rfl|rfl <;> linarith only [m,n,hh]
    · refine Set.disjoint_left.mpr ?_
      intro p hp hq
      have m := cc p hp
      have n := vc p hq
      rcases hb with rfl|rfl <;> linarith only [m,n,hh]
    · refine Set.disjoint_left.mpr ?_
      intro p hp hq
      have m := cc p hp
      have n := wc p hq
      rcases hb with rfl|rfl <;> linarith only [m,n,hh]
    · refine Set.disjoint_left.mpr ?_
      intro p hp hq
      have m := cc p hp
      have n := xc p hq
      rcases hb with rfl|rfl <;> linarith only [m,n,hh]
    · refine Set.disjoint_left.mpr ?_
      intro p hp hq
      have m := uc p hp
      have n := vc p hq
      rcases hb with rfl|rfl <;> linarith only [m,n,hh]
    · refine Set.disjoint_left.mpr ?_
      intro p hp hq
      have m := uc p hp
      have n := wc p hq
      rcases hb with rfl|rfl <;> linarith only [m,n,hh]
    · refine Set.disjoint_left.mpr ?_
      intro p hp hq
      have m := uc p hp
      have n := xc p hq
      rcases hb with rfl|rfl <;> linarith only [m,n,hh]
    · refine Set.disjoint_left.mpr ?_
      intro p hp hq
      have m := vc p hp
      have n := wc p hq
      rcases hb with rfl|rfl <;> linarith only [m,n,hh]
    · refine Set.disjoint_left.mpr ?_
      intro p hp hq
      have m := vc p hp
      have n := xc p hq
      rcases hb with rfl|rfl <;> linarith only [m,n,hh]
    · refine Set.disjoint_left.mpr ?_
      intro p hp hq
      have m := wc p hp
      have n := xc p hq
      rcases hb with rfl|rfl <;> linarith only [m,n,hh]

theorem in_pent :
    let turn (a b p:P):=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    ∀ (e d c b a z : P), 0 < turn e d c → 0 < turn e c b → 0 < turn e b a →
      0 ≤ turn e d z → 0 ≤ turn d c z → 0 ≤ turn c b z → 0 ≤ turn b a z →
      0 ≤ turn a e z → z ∈ convexHull ℝ ({e,d,c,b,a}:Set P) := by
  intro turn e d c b a z edc ecb eba ed dc cb ba ae
  rcases le_total 0 (turn e c z) with h|h
  · have sub : ({e,c,b,a}:Set P) ⊆ {e,d,c,b,a} := by rintro x (rfl|rfl|rfl|rfl) <;> simp
    exact convexHull_mono sub (in_quad e c b a z ecb eba h cb ba ae)
  · have sub : ({e,d,c}:Set P) ⊆ {e,d,c,b,a} := by rintro x (rfl|rfl|rfl) <;> simp
    have ce : 0 ≤ turn c e z := by unfold turn at h ⊢; linarith only [h]
    exact convexHull_mono sub (inside_triangle edc ed dc ce)

theorem pent_gate :
    let turn (a b p:P):=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    ∀ (a h u v : ℝ) (Z : Set P),
    let A : P := !₂[h,a]
    let B : P := !₂[h+u,a-v]
    let C : P := !₂[a+v,u-h]
    let D : P := !₂[a,-h]
    let E : P := !₂[h,-h]
    let U := convexHull ℝ ({E,D,C,B,A}:Set P)
    0 < h → 2*h < a → 0 < u → u < h → 0 < v → v < h →
    0 < turn E C B → Convex ℝ Z → A ∈ Z → B ∈ Z → C ∈ Z → D ∈ Z → E ∈ Z →
    (∀ p ∈ Z, 0 ≤ turn D C p ∧ 0 ≤ turn C B p ∧ 0 ≤ turn B A p) →
    IsPolygonalPiece U ∧
    (∀ p, p ∈ U ↔ p ∈ Z ∧ h ≤ p 0 ∧ -h ≤ p 1) ∧
    (∀ p, p ∈ U ↔ (h ≤ p 0 ∧ p 0 ≤ 2*a+h ∧ -h ≤ p 1 ∧ p 1 ≤ 2*a-h) ∧
        0 ≤ turn D C p ∧ 0 ≤ turn C B p ∧ 0 ≤ turn B A p) := by
  intro turn a h u v Z A B C D E U hh ha hu hu' hv hv' ecb cv az bz cz dz ez zz
  have edc : 0 < turn E D C := by simp [E,D,C,turn]; exact mul_pos (by linarith) hu
  have eba : 0 < turn E B A := by simp [E,B,A,turn]; exact mul_pos hu (by linarith)
  have sub : U ⊆ Z := convexHull_min (by
    rintro z (rfl|rfl|rfl|rfl|rfl)
    · exact ez
    · exact dz
    · exact cz
    · exact bz
    · exact az) cv
  have bound : U ⊆ {p | h ≤ p 0 ∧ p 0 ≤ 2*a+h ∧ -h ≤ p 1 ∧ p 1 ≤ 2*a-h} := by
    have H (i : Fin 2) : IsLinearMap ℝ (fun x : P => x i) :=
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    apply convexHull_min _ ((convex_halfSpace_ge (H 0) h).inter ((convex_halfSpace_le (H 0) (2*a+h)).inter
      ((convex_halfSpace_ge (H 1) (-h)).inter (convex_halfSpace_le (H 1) (2*a-h)))))
    rintro z (rfl|rfl|rfl|rfl|rfl) <;> simp [A,B,C,D,E] <;> repeat' first | constructor | linarith
  have incl (p : P) (x : h ≤ p 0) (y : -h ≤ p 1)
      (t : 0 ≤ turn D C p ∧ 0 ≤ turn C B p ∧ 0 ≤ turn B A p) : p ∈ U := by
    refine in_pent E D C B A p edc ecb eba ?_ t.1 t.2.1 t.2.2 ?_
    · change 0 ≤ turn E D p
      have eq : turn E D p = (a-h)*(p 1+h) := by simp [E,D,turn]
      rw [eq]; exact mul_nonneg (by linarith) (by linarith)
    · change 0 ≤ turn A E p
      have eq : turn A E p = (a+h)*(p 0-h) := by simp [A,E,turn]; ring
      rw [eq]; exact mul_nonneg (by linarith) (by linarith)
  refine ⟨?_,fun p => ⟨fun hp => ⟨sub hp,(bound hp).1,(bound hp).2.2.1⟩,
    fun hp => incl p hp.2.1 hp.2.2 (zz p hp.1)⟩,
    fun p => ⟨fun hp => ⟨bound hp,zz p (sub hp)⟩,fun hp => incl p hp.1.1 hp.1.2.2.1 hp.2⟩⟩
  apply finite_piece_set _ (by simp)
  exact positive_hull (a:=E) (b:=D) (c:=C) (by simp) (by simp) (by simp) edc

theorem target_gate :
    let turn (a b p:P):=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    ∀ (a h u v : ℝ) (J : P ≃ᵢ P) (U : Set P),
    let A : P := !₂[h,a]
    let B : P := !₂[h+u,a-v]
    let C : P := !₂[a+v,u-h]
    let D : P := !₂[a,-h]
    let Y := {p : P | -a ≤ p 0 ∧ p 0 ≤ a ∧ -a ≤ p 1 ∧ p 1 ≤ a}
    let M : P ≃ᵢ P := IsometryEquiv.constVSub (!₂[a+h,a-h]:P)
    0 < h → 0 < h-v → 0 < v → v*a=u*h → (h-v)^2+(a-u)^2=2*h^2 →
    (∀ p, 2*h*J p 0 = (h-v+a-u)*p 0+(a-u-(h-v))*p 1) →
    (∀ p, 2*h*J p 1 = (h-v+a-u)*p 1-(a-u-(h-v))*p 0) →
    (∀ p, p ∈ U ↔ (h ≤ p 0 ∧ p 0 ≤ 2*a+h ∧ -h ≤ p 1 ∧ p 1 ≤ 2*a-h) ∧
        0 ≤ turn D C p ∧ 0 ≤ turn C B p ∧ 0 ≤ turn B A p) →
    (u*(h-v)=v*(a-u)) →
    (∀ p, p ∈ M '' U ↔ p ∈ Y ∧ h ≤ J p 0 ∧ (1-1)*h ≤ J p 1+1*J p 0 ∧ 1*J p 1 ≤ J p 0) := by
  intro turn a h u v J U A B C D Y M hh su hv av rad jx jy gate prop p
  let q := (!₂[a+h,a-h]:P)-p
  have im : p ∈ M '' U ↔ q ∈ U := by
    have mq : M q = p := by change (!₂[a+h,a-h]:P)-q = p; simp [q]
    exact (show p ∈ M '' U ↔ M q ∈ M '' U by rw [mq]).trans M.injective.mem_set_image
  have box : (h ≤ q 0 ∧ q 0 ≤ 2*a+h ∧ -h ≤ q 1 ∧ q 1 ≤ 2*a-h) ↔ p ∈ Y := by
    simp [q,Y]; constructor <;> rintro ⟨r,s,t,w⟩ <;> exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  have eq : turn C B q = 2*h*(J p 0-h) := by
    simp [turn,C,B,q]
    linarith only [rad,jx p]
  have qa : turn D C q = u*p 0-v*p 1 := by simp [turn,D,C,q]; linarith only [av]
  have qb : turn B A q = v*p 0+u*p 1 := by simp [turn,B,A,q]; linarith only [av]
  have da : (h-v)*turn D C q = v*h*(J p 0-J p 1) := by
    rw [qa]
    linarith only [congrArg (fun z => z*p 0) prop,congrArg (fun z => z*v) (jx p),congrArg (fun z => z*v) (jy p)]
  have db : (h-v)*turn B A q = v*h*(J p 1+J p 0) := by
    rw [qb]
    linarith only [congrArg (fun z => z*p 1) prop,congrArg (fun z => z*v) (jx p),congrArg (fun z => z*v) (jy p)]
  have i : 0 ≤ turn D C q ↔ J p 1 ≤ J p 0 := by
    rw [← mul_nonneg_iff_of_pos_left su,da,mul_nonneg_iff_of_pos_left (mul_pos hv hh),sub_nonneg]
  have j : 0 ≤ turn B A q ↔ 0 ≤ J p 1+J p 0 := by
    rw [← mul_nonneg_iff_of_pos_left su,db,mul_nonneg_iff_of_pos_left (mul_pos hv hh)]
  rw [im,gate,box,i,j,eq,mul_nonneg_iff_of_pos_left (by positivity : 0 < 2*h),sub_nonneg]
  simp only [sub_self,zero_mul,one_mul]
  tauto

theorem data_exists :
    ∃ a h u v : ℝ, 0 < h ∧ 2*h < a ∧ 0 < u ∧ u < h ∧ 0 < v ∧ v < h ∧
    v*a=u*h ∧ (h-v)^2+(a-u)^2=2*h^2 ∧
    (a+v)^2+(u-h)^2=1 ∧
    (a+v-(u-h))*(Real.sqrt 2/2)=h+u ∧ (a+v+(u-h))*(Real.sqrt 2/2)=a-v ∧
    (a+v-h)*(a-v+h)-u^2 > 0 ∧
    (a+v)^2+(u-h)^2=2*(a^2+2*h^2)/2 ∧
    (h+u)^2+(a-v)^2=1 ∧
    u^2+v^2=h^2 ∧ a*u=2*h^2 ∧ a^2=4*h^2+2*h*v ∧
    (a+v)*(a-v)-(u-h)*(h+u)=a^2 := by
  let d := Real.sqrt 2
  have ds : d^2=2 := Real.sq_sqrt (by norm_num)
  have dp : 0 < d := Real.sqrt_pos.mpr (by norm_num)
  let t := Real.sqrt ((1+d)/2)
  have ts : t^2=(1+d)/2 := Real.sq_sqrt (by positivity)
  have rel : 4*t^4-4*t^2-1=0 := by
    rw [show t^4=(t^2)^2 by ring,ts]
    linarith only [ds]
  have low : 1.098 ≤ t := by
    have dlow : 1.414 ≤ d := by nlinarith
    nlinarith [show 0 ≤ t from Real.sqrt_nonneg _]
  have high : t ≤ 1.099 := by
    have dhigh : d ≤ 1.415 := by nlinarith
    nlinarith
  have cube := pow_le_pow_left₀ (by linarith : 0 ≤ t) high 3
  have ul : 0 < 4*t*(t^2-1) := by
    have h : 0 < t^2-1 := by nlinarith
    have l : 0 < t := by linarith
    positivity
  have uu : 4*t*(t^2-1) < 1 := by linarith
  have vl : 0 < 2*(t^2-1) := by nlinarith
  have vu : 2*(t^2-1) < 1 := by nlinarith
  let h := Real.sqrt (1/(4*t^2+2))
  have hp : 0 < h := Real.sqrt_pos.mpr (by positivity)
  have hs : h^2*(4*t^2+2)=1 := by
    rw [show h^2=1/(4*t^2+2) from Real.sq_sqrt (by positivity)]
    field_simp
  let a := 2*t*h
  let u := 4*t*(t^2-1)*h
  let v := 2*(t^2-1)*h
  have ha : 2*h < a := by unfold a; nlinarith [mul_pos (by linarith : 0 < t-1) hp]
  have hu : 0 < u := mul_pos ul hp
  have hu' : u < h := by simpa [u] using mul_lt_mul_of_pos_right uu hp
  have hv : 0 < v := mul_pos vl hp
  have hv' : v < h := by simpa [v] using mul_lt_mul_of_pos_right vu hp
  have pos : (a+v-h)*(a-v+h)-u^2 > 0 := by
    have l : u < a+v-h := by linarith
    have m : u < a-v+h := by linarith
    nlinarith [mul_pos (sub_pos.mpr l) (sub_pos.mpr m),mul_pos hu (sub_pos.mpr l),mul_pos hu (sub_pos.mpr m)]
  have t4 := congrArg (fun z => z*h^2) rel
  have t5 := congrArg (fun z => z*t*h^2) rel
  have t6 := congrArg (fun z => z*t^2*h^2) rel
  have d0 : Real.sqrt 2 = 2*t^2-1 := by change d = _; linarith
  refine ⟨a,h,u,v,hp,ha,hu,hu',hv,hv',?_,?_,?_,?_,?_,pos,?_,?_,?_,?_,?_,?_⟩
  all_goals simp only [a,u,v,d0]
  all_goals linarith only [t4,t5,t6,hs,congrArg (fun z => z*h) rel,congrArg (fun z => z*t*h) rel]

set_option maxHeartbeats 1300000 in
theorem support :
    let turn (a b p:P):=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    ∀ (a h u v : ℝ),
    let A : P := !₂[h,a]
    let B : P := !₂[h+u,a-v]
    let C : P := !₂[a+v,u-h]
    let D : P := !₂[a,-h]
    let E : P := !₂[h,-h]
    let F : P := !₂[a-v,-(h+u)]
    let G : P := !₂[u-h,-(a+v)]
    let I : P := !₂[-(h+u),-(a-v)]
    let K : P := !₂[-(a+v),-(u-h)]
    let L : P := !₂[-(a-v),h+u]
    let N : P := !₂[-(u-h),a+v]
    let Z := convexHull ℝ ({B,C,F,G,I,K,L,N}:Set P)
    0 < h → 2*h < a → v*a=u*h → u^2+v^2=h^2 → a*u=2*h^2 → a^2=4*h^2+2*h*v →
    ∀ p ∈ Z, 0 ≤ turn D C p ∧ 0 ≤ turn C B p ∧ 0 ≤ turn B A p := by
  intro turn a h u v A B C D E F G I K L N Z hh ha av uv au av2 p hp
  have bound : 4*h^2 < a^2 := by nlinarith
  have hh2 : 0 < h^2 := by positivity
  have h0 : 0 ≤ turn D C p := by
    apply turn_hull (S := ({B,C,F,G,I,K,L,N}:Set P)) (a:=D) (b:=C) _ p hp
    rintro z (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;>
      simp [turn,A,B,C,D,F,G,I,K,L,N] <;> linarith only [bound,hh2,av,uv,au,av2]
  have h1 : 0 ≤ turn C B p := by
    apply turn_hull (S := ({B,C,F,G,I,K,L,N}:Set P)) (a:=C) (b:=B) _ p hp
    rintro z (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;>
      simp [turn,A,B,C,D,F,G,I,K,L,N] <;> linarith only [bound,hh2,av,uv,au,av2]
  have h2 : 0 ≤ turn B A p := by
    apply turn_hull (S := ({B,C,F,G,I,K,L,N}:Set P)) (a:=B) (b:=A) _ p hp
    rintro z (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;>
      simp [turn,A,B,C,D,F,G,I,K,L,N] <;> linarith only [bound,hh2,av,uv,au,av2]
  exact ⟨h0,h1,h2⟩

set_option maxHeartbeats 800000 in
theorem core_subset :
    let turn (a b p:P):=(b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)
    ∀ (a h u v : ℝ),
    let A : P := !₂[h,a]
    let B : P := !₂[h+u,a-v]
    let C : P := !₂[a+v,u-h]
    let D : P := !₂[a,-h]
    let E : P := !₂[h,-h]
    let F : P := !₂[a-v,-(h+u)]
    let G : P := !₂[u-h,-(a+v)]
    let I : P := !₂[-(h+u),-(a-v)]
    let K : P := !₂[-(a+v),-(u-h)]
    let L : P := !₂[-(a-v),h+u]
    let N : P := !₂[-(u-h),a+v]
    let Z := convexHull ℝ ({B,C,F,G,I,K,L,N}:Set P)
    0 < h → 2*h < a →
    A ∈ Z ∧ D ∈ Z ∧ E ∈ Z ∧ {p : P | -h ≤ p 0 ∧ p 0 ≤ h ∧ -h ≤ p 1 ∧ p 1 ≤ h} ⊆ Z := by
  intro turn a h u v A B C D E F G I K L N Z hh ha
  have cv : Convex ℝ Z := convex_convexHull ℝ _
  have mid (x y z : P) (hx : x ∈ Z) (hy : y ∈ Z)
      (hz : (1/2:ℝ) • x + (1/2:ℝ) • y = z) : z ∈ Z :=
    hz ▸ cv hx hy (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  let A' : P := !₂[-h,-a]
  let D' : P := !₂[-a,h]
  have mA : A ∈ Z := by
    apply mid B N A (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
    ext i; fin_cases i <;> simp [A,B,N] <;> ring
  have mD : D ∈ Z := by
    apply mid C F D (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
    ext i; fin_cases i <;> simp [D,C,F] <;> ring
  have mA' : A' ∈ Z := by
    apply mid I G A' (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
    ext i; fin_cases i <;> simp [A',I,G] <;> ring
  have mD' : D' ∈ Z := by
    apply mid K L D' (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
    ext i; fin_cases i <;> simp [D',K,L] <;> ring
  have qsub : convexHull ℝ ({D,A,D',A'}:Set P) ⊆ Z := convexHull_min (by
    rintro z (rfl|rfl|rfl|rfl)
    · exact mD
    · exact mA
    · exact mD'
    · exact mA') cv
  have sub : {p : P | -h ≤ p 0 ∧ p 0 ≤ h ∧ -h ≤ p 1 ∧ p 1 ≤ h} ⊆ Z := by
    rintro p ⟨xl,xr,yl,yr⟩
    apply qsub
    apply in_quad D A D' A' p
    all_goals simp [turn,D,A,D',A']
    all_goals nlinarith [mul_nonneg (by linarith : 0 ≤ a-h) (sub_nonneg.mpr xr),
      mul_nonneg (by linarith : 0 ≤ a-h) (sub_nonneg.mpr yr),
      mul_nonneg (by linarith : 0 ≤ a-h) (sub_nonneg.mpr xl),
      mul_nonneg (by linarith : 0 ≤ a-h) (sub_nonneg.mpr yl)]
  exact ⟨mA,mD,sub ⟨by change -h ≤ h; linarith,le_rfl,le_rfl,by change -h ≤ h; linarith⟩,sub⟩

theorem shift_square (h : ℝ) :
    ∃ J : P ≃ᵢ P, J '' {z : P | -h ≤ z 0 ∧ z 0 ≤ h ∧ -h ≤ z 1 ∧ z 1 ≤ h} = square (2*h) := by
  let J : P ≃ᵢ P := IsometryEquiv.vaddConst (!₂[h,h]:P)
  refine ⟨J,?_⟩
  ext p
  obtain ⟨q,rfl⟩ := J.surjective p
  rw [J.injective.mem_set_image]
  change (-h ≤ q 0 ∧ q 0 ≤ h ∧ -h ≤ q 1 ∧ q 1 ≤ h) ↔
    (0 ≤ q 0+h ∧ q 0+h ≤ 2*h ∧ 0 ≤ q 1+h ∧ q 1+h ≤ 2*h)
  constructor <;> rintro ⟨l,r,b,t⟩ <;> exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem core_piece (h : ℝ) (hh : 0 < h) :
    IsPolygonalPiece {z : P | -h ≤ z 0 ∧ z 0 ≤ h ∧ -h ≤ z 1 ∧ z 1 ≤ h} := by
  obtain ⟨J,eq⟩ := shift_square h
  have good (s : ℝ) (hs : 0 < s) : IsPolygonalPiece (square s) := by
    let a : P := !₂[0,0]
    let b : P := !₂[s,0]
    let c : P := !₂[s,s]
    let d : P := !₂[0,s]
    have sub : square s ⊆ convexHull ℝ ({a,b,c,d}:Set P) := by
      rw [square_triangles hs]
      apply union_subset <;> apply convexHull_mono <;> rintro _ ⟨i,rfl⟩ <;>
        fin_cases i <;> simp [a,b,c,d]
    have back : convexHull ℝ ({a,b,c,d}:Set P) ⊆ square s := by
      apply convexHull_min _ (square_convex s)
      rintro x (rfl|rfl|rfl|rfl) <;> simp [a,b,c,d,square,hs.le]
    rw [Set.Subset.antisymm sub back]
    apply finite_piece_set _ (by simp)
    apply positive_hull (a:=a) (b:=b) (c:=c) (by simp) (by simp) (by simp)
    simp [a,b,c]; positivity
  have g := image_piece J.symm (good (2*h) (by positivity))
  rw [←eq,image_image] at g
  simpa using g

theorem push {A B C : Set P} {k : ℕ} (f : P ≃ᵢ P) (eq : f '' B = C)
    (h : DissectsInto A B k) : DissectsInto A C k := by
  obtain ⟨U,g,good,cover,sep,out,outsep⟩ := h
  have img (i : Fin k) : (g i |>.trans f) '' U i = f '' (g i '' U i) := by rw [image_image]; rfl
  refine ⟨U,fun i => (g i).trans f,good,cover,sep,?_,?_⟩
  · simp only [img]; rw [←image_iUnion,out,eq]
  · intro j l ne
    have I (Y : Set P) : interior (f '' Y) = f '' interior Y := (f.toHomeomorph.image_interior _).symm
    rw [img,img,I,I]
    exact Set.disjoint_image_of_injective f.injective (outsep ne)

theorem spin {U V : Set P} {g : P ≃ᵢ P} (r : P ≃ᵢ P) (uv : g '' U = V) :
    (r.symm.trans (g.trans r)) '' (r '' U) = r '' V := by
  rw [←uv,image_image,image_image]
  simp

theorem turn_axes (a h u v : ℝ) (hh : 0 < h) (rad : (h-v)^2+(a-u)^2=2*h^2) :
    ∃ J : P ≃ᵢ P, (∀ p, 2*h*J p 0 = (h-v+a-u)*p 0+(a-u-(h-v))*p 1) ∧
      (∀ p, 2*h*J p 1 = (h-v+a-u)*p 1-(a-u-(h-v))*p 0) := by
  let c := (h-v+a-u)/(2*h)
  let d := -(a-u-(h-v))/(2*h)
  have n : c^2+d^2=1 := by unfold c d; field_simp; linarith only [rad]
  obtain ⟨J,e⟩ := affine_rotate c d c d n
  refine ⟨J,?_,?_⟩ <;> intro p <;> simp [e,c,d] <;> field_simp <;> ring

set_option maxHeartbeats 1300000 in
theorem orient_octagon (a h u v : ℝ) (norm : (a+v)^2+(u-h)^2=1)
    (ex : (a+v-(u-h))*(Real.sqrt 2/2)=h+u) (ey : (a+v+(u-h))*(Real.sqrt 2/2)=a-v) :
    let B : P := !₂[h+u,a-v]
    let C : P := !₂[a+v,u-h]
    let F : P := !₂[a-v,-(h+u)]
    let G : P := !₂[u-h,-(a+v)]
    let I : P := !₂[-(h+u),-(a-v)]
    let K : P := !₂[-(a+v),-(u-h)]
    let L : P := !₂[-(a-v),h+u]
    let N : P := !₂[-(u-h),a+v]
    ∃ g : P ≃ᵢ P, g '' regularPolygon 8 = convexHull ℝ ({B,C,F,G,I,K,L,N}:Set P) := by
  intro B C F G I K L N
  obtain ⟨g,hg⟩ := affine_rotate _ _ (a+v) (u-h) norm
  refine ⟨g,?_⟩
  let M := g.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap
  have eq := M.image_convexHull (range fun i : Fin 8 => vertex 8 i.val)
  rw [← range_comp] at eq
  refine eq.trans (congrArg (convexHull ℝ) ?_)
  have a1 : 2*π/8 = π/4 := by ring
  have a2 : 2*π*2/8 = π/2 := by ring
  have a3 : 2*π*3/8 = π-π/4 := by ring
  have a4 : 2*π*4/8 = π := by ring
  have a5 : 2*π*5/8 = π/4+π := by ring
  have a6 : 2*π*6/8 = π/2+π := by ring
  have a7 : 2*π*7/8 = 2*π-π/4 := by ring
  have vv : (fun i : Fin 8 => g (vertex 8 i.val)) = ![C,B,N,L,K,I,G,F] := by
    funext i; fin_cases i <;> ext j <;> fin_cases j <;>
      norm_num [hg,vertex,a1,a2,a3,a4,a5,a6,a7,Real.cos_pi_sub,Real.sin_pi_sub,
        Real.cos_add_pi,Real.sin_add_pi,Real.sin_two_pi_sub,Real.cos_two_pi_sub,
        Real.cos_pi_div_four,Real.sin_pi_div_four,B,C,F,G,I,K,L,N] <;>
      linarith only [ex,ey]
  change range (fun i : Fin 8 => g (vertex 8 i.val)) = _
  rw [vv]
  ext p
  simp
  <;> tauto

set_option maxHeartbeats 1500000 in
theorem octagon_five : ∃ t : ℝ, 0 < t ∧ DissectsInto (regularPolygon 8) (square t) 5 := by
  obtain ⟨a,h,u,v,hh,ha,hu,hu',hv,hv',av,rad,norm,ex,ey,pos,_,_,uv,au,av2,_⟩ := data_exists
  let A : P := !₂[h,a]
  let B : P := !₂[h+u,a-v]
  let C : P := !₂[a+v,u-h]
  let D : P := !₂[a,-h]
  let E : P := !₂[h,-h]
  let F : P := !₂[a-v,-(h+u)]
  let G : P := !₂[u-h,-(a+v)]
  let I : P := !₂[-(h+u),-(a-v)]
  let K : P := !₂[-(a+v),-(u-h)]
  let L : P := !₂[-(a-v),h+u]
  let N : P := !₂[-(u-h),a+v]
  let Z := convexHull ℝ ({B,C,F,G,I,K,L,N}:Set P)
  let Y := {p : P | -a ≤ p 0 ∧ p 0 ≤ a ∧ -a ≤ p 1 ∧ p 1 ≤ a}
  let T := {p : P | -h ≤ p 0 ∧ p 0 ≤ h ∧ -h ≤ p 1 ∧ p 1 ≤ h}
  let M : P ≃ᵢ P := IsometryEquiv.constVSub (!₂[a+h,a-h]:P)
  let U := convexHull ℝ ({E,D,C,B,A}:Set P)
  obtain ⟨r,rr⟩ := affine_rotate 0 (-1) 0 (-1) (by norm_num)
  have rv (p : P) : r p = !₂[p 1,-p 0] := by
    rw [rr]; ext i; fin_cases i <;> simp <;> ring
  have rz : r '' Z = Z := by
    unfold Z
    rw [image_hull]
    apply congrArg (convexHull ℝ)
    have rb : r B = F := by simp [rv,B,F]
    have rc : r C = G := by simp [rv,C,G]
    have rf : r F = I := by simp [rv,F,I]
    have rg : r G = K := by simp [rv,G,K]
    have ri : r I = L := by simp [rv,I,L]
    have rk : r K = N := by simp [rv,K,N]
    have rl : r L = B := by simp [rv,L,B]
    have rn : r N = C := by simp [rv,N,C]
    simp only [Set.image_insert_eq,Set.image_singleton,rb,rc,rf,rg,ri,rk,rl,rn]
    ext p; simp [or_comm,or_left_comm,or_assoc]
  have ry : r '' Y = Y := by
    ext z
    obtain ⟨p,rfl⟩ := r.surjective z
    rw [r.injective.mem_set_image,rv]
    simp [Y]; constructor <;> rintro ⟨l,m,n,o⟩ <;> exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  obtain ⟨f,orient⟩ := orient_octagon a h u v norm ex ey
  obtain ⟨shift,eq⟩ := shift_square a
  refine ⟨2*a,by linarith,pullback f orient (push shift eq ?_)⟩
  obtain ⟨az,dz,ez,cs⟩ := core_subset a h u v hh ha
  have bz : B ∈ Z := subset_convexHull ℝ _ (by simp)
  have cz : C ∈ Z := subset_convexHull ℝ _ (by simp)
  obtain ⟨good,srcp,tgtp⟩ := pent_gate a h u v Z hh ha hu hu' hv hv'
    (by simp; linarith only [pos]) (convex_convexHull ℝ _) az bz cz dz ez
    (support a h u v hh ha av uv au av2)
  have core : IsPolygonalPiece T := core_piece h hh
  have src := blades Z T U r (IsometryEquiv.refl P) h 0 hh (Or.inl rfl) rv (fun _ => rfl) rz cs
    (fun p => Iff.rfl) (by
      intro p
      change p ∈ U ↔ p ∈ Z ∧ h ≤ p 0 ∧ (0-1)*h ≤ p 1+0*p 0 ∧ 0*p 1 ≤ p 0
      simp only [zero_mul,zero_sub,neg_mul,one_mul,add_zero]
      constructor
      · intro t
        obtain ⟨z,x,y⟩ := (srcp p).mp t
        exact ⟨z,x,y,hh.le.trans x⟩
      · rintro ⟨z,x,y,_⟩
        exact (srcp p).mpr ⟨z,x,y⟩)
  obtain ⟨J,jx,jy⟩ := turn_axes a h u v hh rad
  have jr (p : P) : J (r p) = r (J p) := by
    have hp : 2*h ≠ 0 := by positivity
    rw [rv (J p)]
    ext i
    fin_cases i
    · change J (r p) 0 = J p 1
      apply mul_left_cancel₀ hp
      rw [jx,jy,rv]
      change (h-v+a-u)*p 1+(a-u-(h-v))*(-p 0) = _
      ring
    · change J (r p) 1 = -J p 0
      apply mul_left_cancel₀ hp
      rw [jy,mul_neg,jx,rv]
      change (h-v+a-u)*(-p 0)-(a-u-(h-v))*p 1 = _
      ring
  have sub : J.symm '' T ⊆ Y := by
    rintro z ⟨p,⟨xl,xr,yl,yr⟩,rfl⟩
    have bound : dist (J.symm p) 0 ^ 2 ≤ 2*h^2 := by
      have j0 : J 0 = 0 := by
        ext i; fin_cases i <;> apply mul_left_cancel₀ (by positivity : 2*h ≠ 0) <;>
          simp [jx,jy]
      rw [← J.dist_eq,J.apply_symm_apply,j0,dist_sq]
      simp
      nlinarith only [mul_nonneg (sub_nonneg.mpr xr) (sub_nonneg.mpr xl),
        mul_nonneg (sub_nonneg.mpr yr) (sub_nonneg.mpr yl)]
    rw [dist_sq] at bound
    simp at bound
    have ab : 2*h^2 < a^2 := by nlinarith only [hh,ha]
    change -a ≤ J.symm p 0 ∧ J.symm p 0 ≤ a ∧ -a ≤ J.symm p 1 ∧ J.symm p 1 ≤ a
    exact ⟨by nlinarith only [bound,ab,hh,ha,sq_nonneg (J.symm p 1)],by nlinarith only [bound,ab,hh,ha,sq_nonneg (J.symm p 1)],
      by nlinarith only [bound,ab,hh,ha,sq_nonneg (J.symm p 0)],by nlinarith only [bound,ab,hh,ha,sq_nonneg (J.symm p 0)]⟩
  have core' (p : P) : p ∈ J.symm '' T ↔ -h ≤ J p 0 ∧ J p 0 ≤ h ∧ -h ≤ J p 1 ∧ J p 1 ≤ h := by
    obtain ⟨q,rfl⟩ := J.symm.surjective p
    rw [J.symm.injective.mem_set_image,J.apply_symm_apply]
    rfl
  have dst := blades Y (J.symm '' T) (M '' U) r J h 1 hh (Or.inr rfl) rv jr ry sub core'
    (target_gate a h u v J U hh (by linarith only [hv']) hv av rad jx jy tgtp (by linarith only [av]))
  have im : M '' U = M '' U := rfl
  have im1 := spin r im
  have im2 := spin r im1
  have im3 := spin r im2
  exact glue_five (show J.symm '' T = J.symm '' T from rfl) im im1 im2 im3
    core good (image_piece r good) (image_piece r (image_piece r good))
    (image_piece r (image_piece r (image_piece r good))) src.1 src.2 dst.1 dst.2

end Octagon

theorem oct_interval : 3 ≤ a 8 ∧ a 8 ≤ 5 := by
  let S := {k : ℕ | ∃ s : ℝ, 0 < s ∧ DissectsInto (regularPolygon 8) (square s) k}
  have known : 5 ∈ S := Octagon.octagon_five
  change 3 ≤ sInf S ∧ sInf S ≤ 5
  refine ⟨?_,Nat.sInf_le known⟩
  obtain ⟨s,hs,h⟩ := show sInf S ∈ S from Nat.sInf_mem ⟨_,known⟩
  exact atLeastThree (Or.inr (by decide : 5 ≤ 8)) hs h

/-- Fourteen constructions remain, for n in [5,20] other than 6 and 8. -/
def H1 : Prop := ∀ i : Fin 18, i ≠ 0 → i ≠ 1 → i ≠ 3 → i ≠ 5 → ∃ s : ℝ, 0<s ∧
  DissectsInto (regularPolygon (i.val+3)) (square s) (conjectured i)

/-- Only tuples passing all finite matching tests, forward and backward,
remain for the polygonal obstruction at other subrecord counts. -/
def H2 : Prop := ∀ (i : Fin 18) (k : ℕ) (s : ℝ), 0<s → 3≤k → k<conjectured i →
  s^2 = (MeasureTheory.volume (regularPolygon (i.val+3))).toReal →
  ∀ g : Fin k → P ≃ᵢ P, 3 ≤ (Finset.univ.image g).card →
  (5 ≤ i.val+3 → ∃ j l, j ≠ l ∧ 0 < Real.sqrt 2*s-2 ∧
    Real.sqrt 2*s-2 ≤ dist (g j 0) (g l 0)) →
  (∀ (b : Bool) (x : P) (F D : Finset (P ≃ᵢ P)),
    (∀ u∈F, u x∈interior (if b then square s else regularPolygon (i.val+3))) →
    (∀ u∈F, ∀ j, (if b then (g j).symm else g j) (u x)∈(if b then regularPolygon (i.val+3) else square s) →
      u.trans (if b then (g j).symm else g j)∈D) → F.card≤D.card) →
  ¬ ∃ C : Fin k → Set P, (∀ j, IsPolygonalPiece (C j)) ∧ (⋃ j,C j)=regularPolygon (i.val+3) ∧
    (Pairwise fun j l => Disjoint (interior (C j)) (interior (C l))) ∧ (⋃ j,g j '' C j)=square s ∧
    (Pairwise fun j l => Disjoint (interior (g j '' C j)) (interior (g l '' C l)))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a110312.main := by
  intro upper obstruction i
  by_cases idx4 : i = 1
  · subst i
    change a 4 = 1
    exact four_exact
  let S := {k : ℕ | ∃ s : ℝ, 0<s ∧ DissectsInto (regularPolygon (i.val+3)) (square s) k}
  have known : conjectured i ∈ S := by
    by_cases tri : i = 0
    · subst i; exact Dudeney.triangle_four
    · by_cases hex : i = 3
      · subst i; exact Hexagon.hexagon_five
      · by_cases oct : i = 5
        · subst i; exact Octagon.octagon_five
        · exact upper i tri idx4 hex oct
  change sInf S=conjectured i
  apply Nat.le_antisymm (Nat.sInf_le known)
  by_contra! less
  have att : sInf S∈S := Nat.sInf_mem ⟨_,known⟩
  generalize he : sInf S=k at att less
  obtain ⟨s,hs,h⟩ := att
  have notFour : i.val+3 ≠ 4 := fun e => idx4 (Fin.ext (by omega))
  have three := atLeastThree (by omega) hs h
  obtain ⟨g,C,good⟩ := motions_pass h
  have wide : 3 ≤ (Finset.univ.image g).card := by
    obtain ⟨X,p,old,pre,out,post⟩ := C
    exact distinctMotions (by omega) hs X g p old pre out post
  exact obstruction i k s hs three less (determinedArea hs h) g wide
    (fun hn => centers_apart hn hs g C) good C

end OMA.R_oeis_a110312_R1
