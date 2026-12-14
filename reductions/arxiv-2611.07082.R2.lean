import OMAStatements.S_arxiv_2611_07082
import Mathlib

/-!
# Balanced halves of K₄-free graphs: three colours and regular triangle-free cores

Source: Buczek, Grzesik and Kuc, arXiv:2611.07082, Conjecture 2.3.
Credit: @changeMa37.

All three-colourable graphs admit a balanced cut with 4 e(A) ≤ |A|²
on each side. We also treat every spanning subgraph of a complete join
of an independent set and a regular triangle-free graph. This includes
the sharp 5-cycle construction in Theorem 2.2 of the source.

For a core of mass h and edge density q, the all-core and half-core cuts
have costs h/2 − (1−q)h² and h/4 − (1/4−s)h², where s is the cost
of a sparse half of the core. For larger h a third cut thins that half.
The matching sharp value at h=25/57 is 425/6498. Rounding loses at most
2n+1 edges. The proof below carries out the construction and the rounding.

H1 collects established estimates. In a nonbipartite regular triangle-free
graph the degree is at most 2m/5 by Andrásfai–Erdős–Sós. Razborov,
arXiv:2104.09406, Theorem 3.2, bounds the sparse-half density by 27/1024.
Bedenknecht–Mota–Reiher–Schacht, J. Graph Theory 90 (2019), 137–149,
doi:10.1002/jgt.22372, give 1/50 above minimum degree 10m/29. Applying
these results to the double blowup gives a fractional half of mass exactly
m/2 irrespective of parity. H2 is the residual K₄-free case.
-/

namespace OMA.R_arxiv_2611_07082_R2

open OMA.S_arxiv_2611_07082
open scoped BigOperators

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj]
    (d : ℕ), T.CliqueFree 3 → T.IsRegularOfDegree d → ¬ T.Colorable 2 →
    5*d ≤ 2*Fintype.card V ∧
      ∃ u : V → ℝ, (∀ i, 0 ≤ u i ∧ u i ≤ 1) ∧
        (∑ i,u i) = (Fintype.card V : ℝ)/2 ∧
        (∑ i,u i*(∑ j,T.adjMatrix ℝ i j * u j))/2 ≤
          (if 10*Fintype.card V < 29*d then (1/50:ℝ) else 27/1024)*(Fintype.card V : ℝ)^2

def H2 : Prop := by
  classical
  exact ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj], G.CliqueFree 4 → ¬ G.Colorable 3 →
    (¬ ∃ (D : Finset (Fin n)) (T : SimpleGraph D) (d : ℕ),
      D.Nonempty ∧ (∀ x ∉ D,∀ y ∉ D,¬G.Adj x y) ∧ G.induce (D:Set (Fin n)) ≤ T ∧
      T.CliqueFree 3 ∧ T.IsRegularOfDegree d) →
    ∃ A : Finset (Fin n), A.card ≤ Aᶜ.card+1 ∧ Aᶜ.card ≤ A.card+1 ∧
      (edgesIn G A : ℝ) ≤ (425/6498+ε)*n^2 ∧ (edgesIn G Aᶜ : ℝ) ≤ (425/6498+ε)*n^2

section

private theorem edges_between {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (X Y : Finset (Fin n)) (ix : ∀ v ∈ X, ∀ w ∈ X, ¬ G.Adj v w)
    (iy : ∀ v ∈ Y, ∀ w ∈ Y, ¬ G.Adj v w) :
    edgesIn G (X ∪ Y) ≤ X.card * Y.card := by
  classical
  let mapPair (p : Fin n × Fin n) : Sym2 (Fin n) := s(p.1,p.2)
  have sub : (G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ X ∪ Y) ⊆
      (X ×ˢ Y).image mapPair := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ a b =>
      obtain ⟨he,hab⟩ := Finset.mem_filter.mp he
      have edge : G.Adj a b := by simpa using he
      have ha := Finset.mem_union.mp (hab a (Sym2.mem_mk_left a b))
      have hb := Finset.mem_union.mp (hab b (Sym2.mem_mk_right a b))
      rcases ha with ax | ay <;> rcases hb with bx | by'
      · exact (ix a ax b bx edge).elim
      · exact Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ax,by'⟩,rfl⟩
      · exact Finset.mem_image.mpr ⟨(b,a),Finset.mem_product.mpr ⟨bx,ay⟩,Sym2.eq_swap⟩
      · exact (iy a ay b by' edge).elim
  exact (Finset.card_le_card sub).trans (by
    simpa only [Finset.card_product] using
      (Finset.card_image_le (s := X ×ˢ Y) (f := mapPair)))

private theorem product_quarter (a b : ℕ) : 4*a*b ≤ (a+b)^2 := by
  have h : (4:ℤ)*a*b ≤ (a+b)^2 := by nlinarith only [sq_nonneg ((a:ℤ) - b)]
  exact_mod_cast h

private theorem ordered_parts {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (X Y Z : Finset (Fin n)) (xy : Disjoint X Y) (xz : Disjoint X Z) (yz : Disjoint Y Z)
    (cover : X ∪ Y ∪ Z = Finset.univ) (ix : (∀ v ∈ X, ∀ w ∈ X, ¬ G.Adj v w)) (iy : (∀ v ∈ Y, ∀ w ∈ Y, ¬ G.Adj v w))
    (iz : (∀ v ∈ Z, ∀ w ∈ Z, ¬ G.Adj v w)) (hy : Y.card ≤ n/2) (hz : Z.card ≤ n/2) :
    ∃ A : Finset (Fin n), A.card = n/2 ∧
      4*edgesIn G A ≤ A.card^2 ∧ 4*edgesIn G Aᶜ ≤ Aᶜ.card^2 := by
  classical
  have sum : X.card+Y.card+Z.card = n := by
    rw [← Finset.card_union_of_disjoint xy,
      ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨xz,yz⟩),cover]
    simp
  obtain ⟨U, hx, hsize⟩ := Finset.exists_subset_card_eq (s := X)
    (n := n/2-Y.card) (by omega)
  have dis : Disjoint U Y := xy.mono_left hx
  have dis' : Disjoint (X \ U) Z := xz.mono_left Finset.sdiff_subset
  have hcomp : (U ∪ Y)ᶜ = (X \ U) ∪ Z := by
    ext v
    have hv : v ∈ X ∨ v ∈ Y ∨ v ∈ Z := by
      have inU : v ∈ X ∪ Y ∪ Z := by rw [cover]; simp
      simpa only [Finset.mem_union, or_assoc] using inU
    have excY : v ∈ Y → v ∉ X := fun vy vx => Finset.disjoint_left.mp xy vx vy
    have excZ : v ∈ Z → v ∉ X := fun vz vx => Finset.disjoint_left.mp xz vx vz
    have excYZ : v ∈ Z → v ∉ Y := fun vz vy => Finset.disjoint_left.mp yz vy vz
    have hux : v ∈ U → v ∈ X := fun vu => hx vu
    simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff]
    tauto
  refine ⟨U ∪ Y,?_,?_,?_⟩
  · rw [Finset.card_union_of_disjoint dis]
    omega
  · have e := edges_between G U Y (fun v hv w hw => ix v (hx hv) w (hx hw)) iy
    rw [Finset.card_union_of_disjoint dis]
    exact (Nat.mul_le_mul_left 4 e).trans (by simpa [Nat.mul_assoc] using product_quarter U.card Y.card)
  · rw [hcomp, Finset.card_union_of_disjoint dis']
    have e := edges_between G (X \ U) Z
      (fun v hv w hw => ix v (Finset.sdiff_subset hv) w (Finset.sdiff_subset hw)) iz
    exact (Nat.mul_le_mul_left 4 e).trans (by simpa [Nat.mul_assoc] using product_quarter (X\U).card Z.card)

private theorem exact_half {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (col : G.Colorable 3) :
    ∃ A : Finset (Fin n), A.card = n/2 ∧
      4*edgesIn G A ≤ A.card^2 ∧ 4*edgesIn G Aᶜ ≤ Aᶜ.card^2 := by
  classical
  obtain ⟨c⟩ := col
  let C (i : Fin 3) : Finset (Fin n) := Finset.univ.filter fun v => c v = i
  have mem (i : Fin 3) (v : Fin n) : v ∈ C i ↔ c v = i := by simp [C]
  have d {i j : Fin 3} (ij : i ≠ j) : Disjoint (C i) (C j) := by
    apply Finset.disjoint_left.mpr
    intro v vi vj
    exact ij (((mem i v).mp vi).symm.trans ((mem j v).mp vj))
  have indep (i : Fin 3) : (∀ v ∈ C i, ∀ w ∈ C i, ¬ G.Adj v w) := by
    intro v vi w wi adj
    exact c.valid adj (((mem i v).mp vi).trans ((mem i w).mp wi).symm)
  have cov : C 0 ∪ C 1 ∪ C 2 = Finset.univ := by
    ext v
    simp only [Finset.mem_union, mem, Finset.mem_univ, iff_true]
    have all : ∀ j : Fin 3, (j = 0 ∨ j = 1) ∨ j = 2 := by decide
    exact all _
  have d01 : Disjoint (C 0) (C 1) := d (by decide)
  have d02 : Disjoint (C 0) (C 2) := d (by decide)
  have d12 : Disjoint (C 1) (C 2) := d (by decide)
  have sum : (C 0).card+(C 1).card+(C 2).card=n := by
    rw [← Finset.card_union_of_disjoint d01,
      ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨d02,d12⟩),cov]
    simp
  by_cases big1 : n/2 < (C 1).card
  · apply ordered_parts G (C 1) (C 0) (C 2) d01.symm d12 d02
    · simpa only [Finset.union_comm (C 1) (C 0)] using cov
    · exact indep 1
    · exact indep 0
    · exact indep 2
    · omega
    · omega
  by_cases big2 : n/2 < (C 2).card
  · apply ordered_parts G (C 2) (C 0) (C 1) d02.symm d12.symm d01
    · simpa [Finset.union_comm,Finset.union_left_comm,Finset.union_assoc] using cov
    · exact indep 2
    · exact indep 0
    · exact indep 1
    · omega
    · omega
  exact ordered_parts G (C 0) (C 1) (C 2) d01 d02 d12 cov (indep 0) (indep 1) (indep 2)
    (by omega) (by omega)

private theorem compare_target {n m E : ℕ} (hn : 100 ≤ n) (hm : 2*m ≤ n+1)
    (he : 4*E ≤ m^2) : (E : ℝ) ≤ 425/6498*(n:ℝ)^2 := by
  have a : (100:ℝ) ≤ n := by exact_mod_cast hn
  have b : 2*(m:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast hm
  have c : 4*(E:ℝ) ≤ (m:ℝ)^2 := by exact_mod_cast he
  have mb : (m:ℝ) ≤ (101/200)*(n:ℝ) := by linarith
  have power := pow_le_pow_left₀ (Nat.cast_nonneg m) mb 2
  nlinarith only [power,c,sq_nonneg (n:ℝ)]

private theorem conjecture_for_three_colors {n : ℕ} (hn : 100 ≤ n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (col : G.Colorable 3) :
    ∃ A : Finset (Fin n), A.card ≤ Aᶜ.card+1 ∧ Aᶜ.card ≤ A.card+1 ∧
      (edgesIn G A : ℝ) ≤ (425/6498:ℝ)*n^2 ∧
      (edgesIn G Aᶜ : ℝ) ≤ (425/6498:ℝ)*n^2 := by
  obtain ⟨A,card,lhs,rhs⟩ := exact_half G col
  have comp : Aᶜ.card = n-A.card := by rw [Finset.card_compl, Fintype.card_fin]
  exact ⟨A,by omega,by omega,compare_target hn (by omega) lhs,compare_target hn (by omega) rhs⟩

/-- The lower envelope of the three normalized cut costs. -/
private theorem envelope_arithmetic {h q s : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1)
    (nonbip : q ≤ 1/5) (universalSparseHalf : s ≤ 27/1024)
    (denseSparseHalf : 5/29 < q → s ≤ 1/50) :
    (h ≤ 1/2 ∧ (h / 2 - (1-q)*h^2) ≤ (425/6498:ℝ)) ∨ (h/4-(1/4-s)*h^2) ≤ (425/6498:ℝ) ∨
      (1/2 ≤ h ∧ (q*h*(1-h)+4*s*(h-1/2)^2) ≤ (425/6498:ℝ) ∧ ((h-1/2)/2-(1-4*s)*(h-1/2)^2) ≤ (425/6498:ℝ)) := by
  let target : ℝ := 425 / 6498
  let allCore (h q : ℝ) := h / 2 - (1-q)*h^2
  let halfCore (h s : ℝ) := h / 4 - (1/4-s)*h^2
  let sampleA (h q s : ℝ) := q*h*(1-h)+4*s*(h-1/2)^2
  let sampleB (h s : ℝ) := (h-1/2)/2-(1-4*s)*(h-1/2)^2
  have quad_inc {A B x y : ℝ} (xy : x ≤ y) (sign : 0 ≤ A-B*(x+y)) :
      A*x-B*x^2 ≤ A*y-B*y^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr xy) sign]
  have quad_dec {A B x y : ℝ} (xy : x ≤ y) (sign : A-B*(x+y) ≤ 0) :
      A*y-B*y^2 ≤ A*x-B*x^2 := by
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr xy) sign]
  have allCore_mono (h : ℝ) {q q' : ℝ} (hq : q ≤ q') :
      allCore h q ≤ allCore h q' := by
    unfold allCore
    nlinarith only [mul_nonneg (sub_nonneg.mpr hq) (sq_nonneg h)]
  have halfCore_mono (h : ℝ) {s s' : ℝ} (hs : s ≤ s') :
      halfCore h s ≤ halfCore h s' := by
    unfold halfCore
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg h)]
  have small_dense {h q s : ℝ} (hq : q ≤ 1/5) (hs : s ≤ 1/50) :
      allCore h q ≤ target ∨ halfCore h s ≤ target := by
    by_cases cut : h ≤ 25/57
    · right
      apply (halfCore_mono h hs).trans
      have inc := quad_inc (A:=1/4) (B:=1/4-1/50) cut (by linarith)
      unfold halfCore target
      linarith only [inc]
    · left
      apply (allCore_mono h hq).trans
      have dec := quad_dec (A:=1/2) (B:=1-1/5) (le_of_not_ge cut) (by linarith)
      unfold allCore target
      linarith only [dec]
  have small_sparse {h q s : ℝ} (hq : q ≤ 5/29) (hs : s ≤ 27/1024) :
      allCore h q ≤ target ∨ halfCore h s ≤ target := by
    by_cases cut : h ≤ 5/12
    · right
      apply (halfCore_mono h hs).trans
      have inc := quad_inc (A:=1/4) (B:=1/4-27/1024) cut (by linarith)
      unfold halfCore target
      linarith only [inc]
    · left
      apply (allCore_mono h hq).trans
      have dec := quad_dec (A:=1/2) (B:=1-5/29) (le_of_not_ge cut) (by linarith)
      unfold allCore target
      linarith only [dec]
  have sampleA_bound {h q s : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1)
      (hq : q ≤ 1/4) (hs : s ≤ 27/1024) : sampleA h q s ≤ target := by
    have prod := mul_nonneg h0 (sub_nonneg.mpr h1)
    have A := mul_le_mul_of_nonneg_right hq prod
    have B := mul_le_mul_of_nonneg_right (show 4*s ≤ 1/4 by linarith) (sq_nonneg (h-1/2))
    unfold sampleA target
    nlinarith only [A,B]
  have sampleB_bound {h s : ℝ} (cut : h ≤ 12/17)
      (hs : s ≤ 27/1024) : sampleB h s ≤ target := by
    have v : h-1/2 ≤ 7/34 := by linarith
    have hs' := mul_le_mul_of_nonneg_right (show 4*s ≤ 4*(27/1024) by linarith)
      (sq_nonneg (h-1/2))
    have inc := quad_inc (A:=1/2) (B:=1-4*(27/1024)) v (by linarith)
    unfold sampleB target
    nlinarith only [hs',inc]
  have large_core {h s : ℝ} (cut : 12/17 ≤ h) (hs : s ≤ 27/1024) :
      halfCore h s ≤ target := by
    apply (halfCore_mono h hs).trans
    have dec := quad_dec (A:=1/4) (B:=1/4-27/1024) cut (by linarith)
    unfold halfCore target
    linarith only [dec]
  have regular_join_envelope {h q s : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1)
      (nonbip : q ≤ 1/5) (universalSparseHalf : s ≤ 27/1024)
      (denseSparseHalf : 5/29 < q → s ≤ 1/50) :
      (h ≤ 1/2 ∧ allCore h q ≤ target) ∨ halfCore h s ≤ target ∨
        (1/2 ≤ h ∧ sampleA h q s ≤ target ∧ sampleB h s ≤ target) := by
    by_cases small : h ≤ 1/2
    · have bound : allCore h q ≤ target ∨ halfCore h s ≤ target := by
        by_cases dense : 5/29 < q
        · exact small_dense nonbip (denseSparseHalf dense)
        · exact small_sparse (le_of_not_gt dense) universalSparseHalf
      rcases bound with a | b
      · exact Or.inl ⟨small,a⟩
      · exact Or.inr (Or.inl b)
    · by_cases cut : h ≤ 12/17
      · exact Or.inr (Or.inr ⟨le_of_not_ge small,
          sampleA_bound h0 h1 (by linarith) universalSparseHalf, sampleB_bound cut universalSparseHalf⟩)
      · exact Or.inr (Or.inl (large_core (le_of_not_ge cut) universalSparseHalf))
  exact regular_join_envelope h0 h1 nonbip universalSparseHalf denseSparseHalf

/-- A fractional subset has an integral subset of floor cardinality with no
larger induced edge mass. Move mass between two fractional vertices: the
quadratic term is nonpositive, so one endpoint move does not increase the
energy. Minimize the number of fractional coordinates. -/
private theorem sparse_rounding {V : Type} [Fintype V] [DecidableEq V]
    {B : V → V → ℝ} (sym : ∀ i j,B i j=B j i)
    (diag : ∀ i,B i i=0) (nonneg : ∀ i j,0 ≤ B i j)
    {x : V → ℝ} (box : ∀ k,0 ≤ x k ∧ x k ≤ 1) :
    ∃ A : Finset V, (A.card:ℝ) ≤ ∑ i,x i ∧ (∑ i,x i) < A.card+1 ∧
      (∑ i,(if i∈A then (1:ℝ) else 0)*(∑ j,B i j*(if j∈A then (1:ℝ) else 0)))/2 ≤
      (∑ i,x i*(∑ j,B i j*x j))/2 := by
  classical
  let form (B : V → V → ℝ) (x y : V → ℝ) : ℝ :=
    ∑ i, x i * ∑ j, B i j * y j
  let e (B : V → V → ℝ) (x : V → ℝ) : ℝ := form B x x / 2
  have form_symm {B : V → V → ℝ} (sym : ∀ i j, B i j = B j i)
      (x y : V → ℝ) : form B x y = form B y x := by
    unfold form
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [sym j i]
    ring
  have form_sub_left (B : V → V → ℝ) (x y z : V → ℝ) :
      form B (fun i => x i - y i) z = form B x z - form B y z := by
    simp [form, sub_mul, Finset.sum_sub_distrib]
  let singleAt (i : V) (t : ℝ) (k : V) : ℝ := if k=i then t else 0
  let move (x : V → ℝ) (i j : V) (t : ℝ) (k : V) :=
    x k + (singleAt i t k - singleAt j t k)
  let weightedDegree (B : V → V → ℝ) (x : V → ℝ) (i : V) : ℝ :=
    ∑ j, B i j*x j
  have form_add_left (B : V → V → ℝ) (x y z : V → ℝ) :
      form B (fun i => x i+y i) z = form B x z + form B y z := by
    simp [form,add_mul,Finset.sum_add_distrib]
  have form_single (B : V → V → ℝ) (i : V) (t : ℝ) (x : V → ℝ) :
      form B (singleAt i t) x = t*weightedDegree B x i := by
    classical
    simp [form,singleAt,ite_mul,weightedDegree]
  have degree_single (B : V → V → ℝ) (i j : V) (t : ℝ) :
      weightedDegree B (singleAt i t) j = B j i*t := by
    classical
    simp [weightedDegree,singleAt,mul_ite]
  have square_add {B : V → V → ℝ} (sym : ∀ i j, B i j=B j i)
      (x d : V → ℝ) : e B (fun i => x i+d i) = e B x+form B d x+e B d := by
    unfold e
    rw [form_add_left,form_symm sym x (fun i => x i+d i),form_add_left,
      form_symm sym d (fun i => x i+d i),form_add_left,form_symm sym x d]
    ring
  have energy_move {B : V → V → ℝ} (sym : ∀ i j,B i j=B j i)
      (diag : ∀ i,B i i=0) (x : V → ℝ) (i j : V) (t : ℝ) :
      e B (move x i j t) = e B x+t*(weightedDegree B x i-weightedDegree B x j)-B i j*t^2 := by
    let si := singleAt i t
    let sj := singleAt j t
    change e B (fun k => x k+(si k-sj k)) = _
    rw [square_add sym,form_sub_left]
    simp only [e]
    rw [form_sub_left]
    rw [form_symm sym si (fun k => si k-sj k),form_sub_left,
      form_symm sym sj (fun k => si k-sj k),form_sub_left]
    simp only [si,sj,form_single,degree_single,diag,zero_mul,mul_zero,sym j i]
    ring
  have mass_move (x : V → ℝ) (i j : V) (t : ℝ) :
      (∑ k, move x i j t k) = ∑ k,x k := by
    simp [move,singleAt,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  let partials (w x : V → ℝ) : Finset V := by
    classical
    exact Finset.univ.filter fun i => 0 < x i ∧ x i < w i
  have at_partial {w x : V → ℝ} {i : V} :
      i ∈ partials w x ↔ 0 < x i ∧ x i < w i := by classical simp [partials]
  have improve {B : V → V → ℝ} (sym : ∀ i j,B i j=B j i)
      (diag : ∀ i,B i i=0) (nonneg : ∀ i j,0 ≤ B i j)
      {w x : V → ℝ} (box : ∀ k,0 ≤ x k ∧ x k ≤ w k)
      {i j : V} (ij : i ≠ j) (pi : i ∈ partials w x) (pj : j ∈ partials w x)
      (dir : weightedDegree B x i ≤ weightedDegree B x j) :
      ∃ y : V → ℝ, (∀ k,0 ≤ y k ∧ y k ≤ w k) ∧ (∑ k,y k)=∑ k,x k ∧
        e B y ≤ e B x ∧ (partials w y).card < (partials w x).card := by
    classical
    obtain ⟨xi0,xiW⟩ := at_partial.mp pi
    obtain ⟨xj0,xjW⟩ := at_partial.mp pj
    let t := min (w i-x i) (x j)
    let y := move x i j t
    have tpos : 0 < t := lt_min (sub_pos.mpr xiW) xj0
    have tI : t ≤ w i-x i := min_le_left _ _
    have tJ : t ≤ x j := min_le_right _ _
    have yi : y i = x i+t := by simp [y,move,singleAt,ij]
    have yj : y j = x j-t := by simp [y,move,singleAt,ij.symm,sub_eq_add_neg]
    have yo (k) (ki : k ≠ i) (kj : k ≠ j) : y k=x k := by simp [y,move,singleAt,ki,kj]
    have subset : partials w y ⊆ partials w x := by
      intro k hk
      by_cases ki : k=i
      · simpa [ki] using pi
      by_cases kj : k=j
      · simpa [kj] using pj
      apply at_partial.mpr
      simpa only [yo k ki kj] using at_partial.mp hk
    refine ⟨y,?_,mass_move x i j t,?_,?_⟩
    · intro k
      by_cases ki : k=i
      · rw [ki,yi]
        constructor <;> linarith
      by_cases kj : k=j
      · rw [kj,yj]
        constructor <;> linarith
      rw [yo k ki kj]
      exact box k
    · rw [show y=move x i j t by rfl,energy_move sym diag]
      have hlin := mul_nonpos_of_nonneg_of_nonpos tpos.le (sub_nonpos.mpr dir)
      have quad := mul_nonneg (nonneg i j) (sq_nonneg t)
      linarith
    · apply Finset.card_lt_card
      refine ⟨subset,?_⟩
      intro reverse
      by_cases finish : w i-x i ≤ x j
      · have ti : t=w i-x i := min_eq_left finish
        have lt := (at_partial.mp (reverse pi)).2
        rw [yi,ti] at lt
        linarith
      · have tj : t=x j := min_eq_right (le_of_not_ge finish)
        have pos := (at_partial.mp (reverse pj)).1
        rw [yj,tj] at pos
        linarith
  have round_at_fixed_mass {B : V → V → ℝ} (sym : ∀ i j,B i j=B j i)
      (diag : ∀ i,B i i=0) (nonneg : ∀ i j,0 ≤ B i j)
      {w x : V → ℝ} (box : ∀ k,0 ≤ x k ∧ x k ≤ w k) :
      ∃ y : V → ℝ, (∀ k,0 ≤ y k ∧ y k ≤ w k) ∧ (∑ k,y k)=∑ k,x k ∧
        e B y ≤ e B x ∧ ((Finset.univ : Finset V).filter (fun i=>0<y i ∧ y i<w i)).card ≤ 1 := by
    classical
    let P (k : ℕ) := ∃ y : V → ℝ, (∀ i,0 ≤ y i ∧ y i ≤ w i) ∧
      (∑ i,y i)=∑ i,x i ∧ e B y ≤ e B x ∧ (partials w y).card=k
    have ex : ∃ k,P k := ⟨(partials w x).card,x,box,rfl,le_rfl,rfl⟩
    obtain ⟨y,ybox,mass,bound,card⟩ := Nat.find_spec ex
    refine ⟨y,ybox,mass,bound,?_⟩
    change (partials w y).card ≤ 1
    by_contra! h
    obtain ⟨i,pi,j,pj,ij⟩ := Finset.one_lt_card.mp h
    have imp : ∃ z : V → ℝ, (∀ k,0 ≤ z k ∧ z k ≤ w k) ∧ (∑ k,z k)=∑ k,y k ∧
        e B z ≤ e B y ∧ (partials w z).card < (partials w y).card := by
      rcases le_total (weightedDegree B y i) (weightedDegree B y j) with dir|dir
      · exact improve sym diag nonneg ybox ij pi pj dir
      · exact improve sym diag nonneg ybox ij.symm pj pi dir
    obtain ⟨z,zbox,same,smaller,fewer⟩ := imp
    have low := Nat.find_min' ex (show P (partials w z).card from
      ⟨z,zbox,same.trans mass,smaller.trans bound,rfl⟩)
    omega
  let indicator (A : Finset V) (i : V) : ℝ := if i ∈ A then 1 else 0
  have e_mono {B : V → V → ℝ} (nonneg : ∀ i j,0 ≤ B i j) {x y : V → ℝ}
      (x0 : ∀ i,0 ≤ x i) (xy : ∀ i,x i ≤ y i) : e B x ≤ e B y := by
    unfold e form
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul (xy i) (Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (xy j) (nonneg i j))
      (Finset.sum_nonneg fun j _ => mul_nonneg (nonneg i j) (x0 j)) ((x0 i).trans (xy i))
  have integral_subset {B : V → V → ℝ} (sym : ∀ i j,B i j=B j i)
      (diag : ∀ i,B i i=0) (nonneg : ∀ i j,0 ≤ B i j)
      {x : V → ℝ} (box : ∀ i,0 ≤ x i ∧ x i ≤ 1) :
      ∃ A : Finset V, (A.card : ℝ) ≤ ∑ i,x i ∧ (∑ i,x i) < A.card+1 ∧
        e B (indicator A) ≤ e B x := by
    classical
    obtain ⟨y,ybox,mass,bound,one⟩ := round_at_fixed_mass sym diag nonneg (w := fun _=>1) box
    let A := Finset.univ.filter fun i => y i=1
    let P := Finset.univ.filter fun i => 0<y i ∧ y i<1
    have pcard : P.card≤1 := one
    have apart (i : V) : y i = (if y i=1 then 1 else 0) +
        (if 0<y i ∧ y i<1 then y i else 0) := by
      by_cases full : y i=1
      · simp [full]
      by_cases empty : y i=0
      · simp [empty]
      have inp : 0<y i ∧ y i<1 :=
        ⟨lt_of_le_of_ne (ybox i).1 (Ne.symm empty),lt_of_le_of_ne (ybox i).2 full⟩
      simp [full,inp]
    have decomp : (∑ i,y i) = A.card + ∑ i ∈ P,y i := by
      calc
        (∑ i,y i) = ∑ i,((if y i=1 then 1 else 0) + (if 0<y i ∧ y i<1 then y i else 0)) :=
          Finset.sum_congr rfl (fun i _ => apart i)
        _ = _ := by
          rw [Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_filter]
          simp only [A,P,Finset.sum_const,nsmul_eq_mul,mul_one]
    have small : (∑ i ∈ P,y i) < 1 := by
      by_cases empty : P = ∅
      · simp [empty]
      have single : P.card = 1 := by have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty); omega
      obtain ⟨j,eq⟩ := Finset.card_eq_one.mp single
      have mem : j∈P := by simp [eq]
      have lt := (Finset.mem_filter.mp mem).2.2
      simpa only [eq,Finset.sum_singleton] using lt
    have nonnegative : 0 ≤ ∑ i ∈ P,y i := Finset.sum_nonneg fun i _ => (ybox i).1
    have iy (i : V) : indicator A i ≤ y i := by
      by_cases full : y i=1
      · simp [indicator,A,full]
      · simpa [indicator,A,full] using (ybox i).1
    refine ⟨A,?_,?_,(e_mono nonneg (x := indicator A) (fun i => by
      unfold indicator; split <;> norm_num) iy).trans bound⟩ <;> linarith only [decomp,mass,small,nonnegative]
  exact integral_subset sym diag nonneg box

section

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem filtered_edges (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    (G.edgeFinset.filter (fun a => ∀ y ∈ a, y ∈ X)).card = (G.induce (X:Set V)).edgeFinset.card := by
  rw [← SimpleGraph.card_filter_edgeFinset_toFinset_subset (G:=G) X]
  congr 1
  ext edge
  simp only [Finset.mem_filter]
  apply and_congr_right
  intro _
  constructor
  · intro a y hy
    exact a y (Sym2.mem_toFinset.mp hy)
  · intro a y hy
    exact a (Sym2.mem_toFinset.mpr hy)

end

private theorem mapped_plus_independent {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D : Finset (Fin n)) (T : SimpleGraph D) [DecidableRel T.Adj]
    (dom : G.induce (D:Set (Fin n)) ≤ T)
    (S : Finset D) (Y : Finset (Fin n)) (hy : ∀ v∈Y,∀ w∈Y,¬G.Adj v w) :
    (edgesIn G (S.map (Function.Embedding.subtype (fun v => v∈D)) ∪ Y) : ℝ) ≤
      ((T.induce (S:Set D)).edgeFinset.card : ℝ) + (S.card:ℝ)*Y.card := by
  classical
  let inc := Function.Embedding.subtype (fun v : Fin n => v∈D)
  let U := S.map inc
  let coreEdges := (T.edgeFinset.filter fun edge => ∀ x ∈ edge,x∈S).map inc.sym2Map
  let cross := (U ×ˢ Y).image (fun p => s(p.1,p.2))
  have sub : (G.edgeFinset.filter fun edge => ∀ x ∈ edge,x∈U ∪ Y) ⊆ coreEdges ∪ cross := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ a b =>
      obtain ⟨edge,inside⟩ := Finset.mem_filter.mp he
      have ab : G.Adj a b := by simpa using edge
      have aIn := Finset.mem_union.mp (inside a (Sym2.mem_mk_left a b))
      have bIn := Finset.mem_union.mp (inside b (Sym2.mem_mk_right a b))
      rcases aIn with au|ay <;> rcases bIn with bu|by'
      · obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp au
        obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp bu
        have adj : T.Adj i j := dom (by exact ab)
        apply Finset.mem_union_left
        apply Finset.mem_map.mpr
        refine ⟨s(i,j),Finset.mem_filter.mpr ⟨by simpa using adj,?_⟩,rfl⟩
        intro x hx
        rcases Sym2.mem_iff.mp hx with rfl|rfl <;> assumption
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨(a,b),Finset.mem_product.mpr ⟨au,by'⟩,rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨(b,a),Finset.mem_product.mpr ⟨bu,ay⟩,Sym2.eq_swap⟩)
      · exact (hy a ay b by' ab).elim
  have limited : cross.card ≤ S.card*Y.card := by
    calc
      cross.card ≤ (U ×ˢ Y).card := Finset.card_image_le
      _ = _ := by simp [U]
  have size : coreEdges.card = (T.induce (S:Set D)).edgeFinset.card := by
    simp only [coreEdges,Finset.card_map,filtered_edges]
  have natBound : edgesIn G (U ∪ Y) ≤ (T.induce (S:Set D)).edgeFinset.card+S.card*Y.card :=
    (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add size.le limited))
  exact_mod_cast natBound

private theorem cap_coloring {n : ℕ} (G : SimpleGraph (Fin n)) (D : Finset (Fin n))
    (T : SimpleGraph D) (dom : G.induce (D:Set (Fin n)) ≤ T)
    (outside : ∀ v∉D,∀ w∉D,¬G.Adj v w) (bip : T.Colorable 2) : G.Colorable 3 := by
  classical
  obtain ⟨color⟩ := bip
  let c (v : Fin n) : Fin 3 := if h : v∈D then (color ⟨v,h⟩).castSucc else 2
  refine ⟨SimpleGraph.Coloring.mk c ?_⟩
  intro a b ab
  by_cases ha : a∈D <;> by_cases hb : b∈D
  · simp only [c,dif_pos ha,dif_pos hb]
    exact Fin.castSucc_injective _ |>.ne (color.valid (dom (by exact ab)))
  · simp only [c,dif_pos ha,dif_neg hb]
    exact Fin.castSucc_ne_last _
  · simp only [c,dif_neg ha,dif_pos hb]
    exact (Fin.castSucc_ne_last _).symm
  · exact (outside a ha b hb ab).elim

/-- Construct the balanced core subset and the number of independent vertices to add. -/
private theorem core_card_bound (h1 : H1) {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] {m t n d : ℕ}
    (hm : Fintype.card V = m) (mpos : 0 < m) (order : n = m+t)
    (tri : T.CliqueFree 3) (regular : T.IsRegularOfDegree d) (nonbip : ¬T.Colorable 2) :
    ∃ (A : Finset V) (k : ℕ), k ≤ t ∧ A.card+k=n/2 ∧
      ((T.induce (A:Set V)).edgeFinset.card:ℝ) + (k:ℝ)*A.card ≤ (425/6498:ℝ)*n^2+2*n+1 ∧
      ((T.induce ((Aᶜ:Finset V):Set V)).edgeFinset.card:ℝ) +
        ((t:ℝ)-k)*((m:ℝ)-A.card) ≤ (425/6498:ℝ)*n^2+2*n+1 := by
  classical
  -- Normalize the three candidate cuts by the square of the total mass.
  let target : ℝ := 425 / 6498
  let allCore (h q : ℝ) := h / 2 - (1-q)*h^2
  let halfCore (h s : ℝ) := h / 4 - (1/4-s)*h^2
  let sampleA (h q s : ℝ) := q*h*(1-h)+4*s*(h-1/2)^2
  let sampleB (h s : ℝ) := (h-1/2)/2-(1-4*s)*(h-1/2)^2
  have regular_join_envelope {h q s : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1)
      (nonbip : q ≤ 1/5) (universalSparseHalf : s ≤ 27/1024)
      (denseSparseHalf : 5/29 < q → s ≤ 1/50) :
      (h ≤ 1/2 ∧ allCore h q ≤ target) ∨ halfCore h s ≤ target ∨
        (1/2 ≤ h ∧ sampleA h q s ≤ target ∧ sampleB h s ≤ target) := by
    exact envelope_arithmetic h0 h1 nonbip universalSparseHalf denseSparseHalf
  -- Regularity makes complementary internal edge masses differ by a linear degree sum.
  let form (B : V → V → ℝ) (x y : V → ℝ) : ℝ :=
    ∑ i, x i * ∑ j, B i j * y j
  let e (B : V → V → ℝ) (x : V → ℝ) : ℝ := form B x x / 2
  have form_symm {B : V → V → ℝ} (sym : ∀ i j, B i j = B j i)
      (x y : V → ℝ) : form B x y = form B y x := by
    unfold form
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [sym j i]
    ring
  have form_sub_left (B : V → V → ℝ) (x y z : V → ℝ) :
      form B (fun i => x i - y i) z = form B x z - form B y z := by
    simp [form, sub_mul, Finset.sum_sub_distrib]
  have regular_form {B : V → V → ℝ} {w : V → ℝ} {q h : ℝ}
      (reg : ∀ i, (∑ j, B i j*w j) = 2*q*h) (x : V → ℝ) :
      form B x w = 2*q*h*(∑ i, x i) := by
    simp only [form,reg,← Finset.sum_mul]
    ring
  have e_compl {B : V → V → ℝ} {w : V → ℝ} {q h : ℝ}
      (sym : ∀ i j, B i j = B j i) (reg : ∀ i, (∑ j, B i j*w j) = 2*q*h)
      (sumw : ∑ i, w i = h) (x : V → ℝ) :
      e B (fun i => w i-x i) = q*h^2 - 2*q*h*(∑ i,x i) + e B x := by
    unfold e
    rw [form_sub_left,form_symm sym w,form_sub_left,form_symm sym x (fun i => w i - x i),
      form_sub_left,form_symm sym w x]
    simp only [regular_form reg, sumw]
    ring
  have e_scale (B : V → V → ℝ) (a : ℝ) (x : V → ℝ) :
      e B (fun i => a*x i) = a^2 * e B x := by
    have inner (i : V) : (∑ j, B i j * (a*x j)) = a * ∑ j, B i j * x j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    unfold e form
    simp only [inner]
    rw [mul_div_assoc',Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  let HasBalancedCut (B : V → V → ℝ) (w : V → ℝ) (h : ℝ) : Prop :=
    ∃ (x : V → ℝ) (z : ℝ),
      (∀ i, 0 ≤ x i ∧ x i ≤ w i) ∧ 0 ≤ z ∧ z ≤ 1-h ∧
        (∑ i, x i) + z = 1/2 ∧
        e B x + z * ∑ i, x i ≤ target ∧
        e B (fun i => w i-x i) + (1-h-z)*(h-∑ i, x i) ≤ target
  have balanced_core {B : V → V → ℝ} {w u : V → ℝ} {h q s : ℝ}
      (sym : ∀ i j, B i j = B j i)
      (reg : ∀ i, (∑ j, B i j*w j) = 2*q*h) (sumw : ∑ i,w i=h)
      (h0 : 0 ≤ h) (h1 : h ≤ 1) (nonbip : q ≤ 1/5)
      (univ : s ≤ 27/1024) (dense : 5/29 < q → s ≤ 1/50)
      (bounds : ∀ i, 0 ≤ u i ∧ u i ≤ w i) (size : ∑ i,u i=h/2)
      (sparse : e B u ≤ s*h^2) : HasBalancedCut B w h := by
    have w0 (i : V) := (bounds i).1.trans (bounds i).2
    have total : e B w = q*h^2 := by
      simp only [e,regular_form reg w,sumw]
      ring
    rcases regular_join_envelope h0 h1 nonbip univ dense with ⟨small,c1⟩ | c2 | ⟨big,c3,c4⟩
    · refine ⟨w,1/2-h,fun i => ⟨w0 i,le_rfl⟩,by linarith,by linarith,by rw [sumw]; ring,?_,?_⟩
      · rw [sumw,total]
        unfold allCore at c1
        linarith only [c1]
      · rw [e_compl sym reg sumw w,sumw,total]
        unfold target
        ring_nf
        norm_num
    · refine ⟨u,(1-h)/2,bounds,by linarith,by linarith,by rw [size]; ring,?_,?_⟩
      · rw [size]
        unfold halfCore at c2
        nlinarith only [sparse,c2]
      · rw [e_compl sym reg sumw u,size]
        unfold halfCore at c2
        nlinarith only [sparse,c2]
    · have hp : 0 < h := by linarith
      let v := h-1/2
      let a := 2*v/h
      have ha0 : 0 ≤ a := by dsimp [a,v]; positivity
      have ha1 : a ≤ 1 := by
        dsimp [a,v]
        apply (div_le_iff₀ hp).mpr
        linarith
      have ah : a*h = 2*v := by dsimp [a]; field_simp
      have sa : (∑ i, a*u i) = v := by rw [← Finset.mul_sum,size]; linarith only [ah]
      have good : e B (fun i => a*u i) ≤ 4*s*v^2 := by
        rw [e_scale]
        calc
          a^2*e B u ≤ a^2*(s*h^2) := mul_le_mul_of_nonneg_left sparse (sq_nonneg a)
          _ = s*(a*h)^2 := by ring
          _ = _ := by rw [ah]; ring
      refine ⟨fun i => a*u i,1-h,?_,by linarith,le_rfl,by rw [sa]; dsimp [v]; ring,?_,?_⟩
      · intro i
        exact ⟨mul_nonneg ha0 (bounds i).1,
          (mul_le_of_le_one_left (bounds i).1 ha1).trans (bounds i).2⟩
      · rw [sa]
        unfold sampleB at c4
        dsimp [v] at good ⊢
        nlinarith only [c4,good]
      · rw [e_compl sym reg sumw (fun i => a*u i),sa]
        unfold sampleA at c3
        dsimp [v] at good ⊢
        nlinarith only [c3,good]
  let indicator (A : Finset V) (i : V) : ℝ := if i ∈ A then 1 else 0
  have integral_subset {B : V → V → ℝ} (sym : ∀ i j,B i j=B j i)
      (diag : ∀ i,B i i=0) (nonneg : ∀ i j,0 ≤ B i j)
      {x : V → ℝ} (box : ∀ i,0 ≤ x i ∧ x i ≤ 1) :
      ∃ A : Finset V, (A.card : ℝ) ≤ ∑ i,x i ∧ (∑ i,x i) < A.card+1 ∧
        e B (indicator A) ≤ e B x := by
    exact sparse_rounding sym diag nonneg box
  -- Unnormalize the core and round the independent side to balance the order exactly.
  have mass_indicator (A : Finset V) :
      (∑ i,indicator A i) = (A.card : ℝ) := by
    classical
    simp [indicator]
  have e_compl_degree {B : V → V → ℝ} {d : ℝ} (sym : ∀ i j,B i j=B j i)
      (reg : ∀ i, (∑ j,B i j)=d) (x : V → ℝ) :
      e B (fun i=>1-x i) = e B (fun _=>1)-d*(∑ i,x i)+e B x := by
    let w : V → ℝ := fun _=>1
    have deg (u : V → ℝ) : form B u w = d*(∑ i,u i) := by
      simp only [form,w,mul_one,reg,← Finset.sum_mul]
      ring
    change e B (fun i=>w i-x i) = e B w-d*(∑ i,x i)+e B x
    unfold e
    rw [form_sub_left,form_symm sym w (fun i=>w i-x i),form_sub_left,
      form_symm sym x (fun i=>w i-x i),form_sub_left,form_symm sym w x]
    simp only [deg]
    ring
  have indicator_compl (A : Finset V) :
      indicator Aᶜ = fun i => 1-indicator A i := by
    funext i
    by_cases h : i∈A <;> simp [indicator,h]
  have round_balanced_cut {B : V → V → ℝ} {m t n : ℕ} (hm : Fintype.card V=m)
      (order : n=m+t) {d C : ℝ}
      (sym : ∀ i j,B i j=B j i) (diag : ∀ i,B i i=0) (nonneg : ∀ i j,0 ≤ B i j)
      (reg : ∀ i,(∑ j,B i j)=d) (d0 : 0 ≤ d) (dn : d ≤ n)
      {x : V → ℝ} {z : ℝ} (box : ∀ i,0 ≤ x i ∧ x i ≤ 1)
      (z0 : 0 ≤ z) (zt : z ≤ t) (mass : (∑ i,x i)+z=(n:ℝ)/2)
      (ea : e B x+z*(∑ i,x i) ≤ C*(n:ℝ)^2)
      (eb : e B (fun i=>1-x i)+((t:ℝ)-z)*((m:ℝ)-∑ i,x i) ≤ C*(n:ℝ)^2) :
      ∃ (A : Finset V) (k : ℕ), k ≤ t ∧ A.card+k=n/2 ∧
        e B (indicator A) + (k:ℝ)*A.card ≤ C*(n:ℝ)^2 + 2*n+1 ∧
        e B (indicator Aᶜ) + ((t:ℝ)-k)*((m:ℝ)-A.card) ≤ C*(n:ℝ)^2 + 2*n+1 := by
    classical
    obtain ⟨A,lo,hi,energy⟩ := integral_subset sym diag nonneg box
    let U := ∑ i,x i
    change (A.card:ℝ) ≤ U at lo
    change U < (A.card:ℝ)+1 at hi
    change U+z=(n:ℝ)/2 at mass
    change e B x+z*U≤C*(n:ℝ)^2 at ea
    change e B (fun i=>1-x i)+((t:ℝ)-z)*((m:ℝ)-U)≤C*(n:ℝ)^2 at eb
    have U0 : 0 ≤ U := Finset.sum_nonneg fun i _ => (box i).1
    have Um : U ≤ m := by
      have bound := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (box i).2)
      simpa [U,hm] using bound
    have orderR : (n:ℝ)=(m:ℝ)+t := by exact_mod_cast order
    have floor1 : 2*((n/2:ℕ):ℝ) ≤ n := by exact_mod_cast (show 2*(n/2)≤n by omega)
    have floor2 : (n:ℝ) < 2*(((n/2:ℕ):ℝ)+1) := by exact_mod_cast (show n<2*(n/2+1) by omega)
    have amin : A.card ≤ n/2 := by
      by_contra! h
      have imp : ((n/2:ℕ):ℝ)+1 ≤ A.card := by exact_mod_cast (show n/2+1≤A.card by omega)
      linarith
    have amax : n/2 ≤ A.card+t := by
      by_contra! h
      have imp : (A.card:ℝ)+t+1 ≤ ((n/2:ℕ):ℝ) := by
        exact_mod_cast (show A.card+t+1≤n/2 by omega)
      linarith
    let k := n/2-A.card
    have kt : k≤t := by dsimp [k]; omega
    have ksum : A.card+k=n/2 := by dsimp [k]; omega
    have kR : (A.card:ℝ)+k=((n/2:ℕ):ℝ) := by exact_mod_cast ksum
    have klo : z-1 ≤ k := by linarith
    have khi : (k:ℝ) ≤ z+1 := by linarith
    have n0 : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
    refine ⟨A,k,kt,ksum,?_,?_⟩
    · have prod := mul_le_mul khi lo (Nat.cast_nonneg _) (show 0≤z+1 by linarith)
      nlinarith only [prod,energy,ea,Um,orderR,n0,(show 0 ≤ (t:ℝ) from Nat.cast_nonneg t)]
    · have eextra : e B (indicator Aᶜ) ≤ e B (fun i=>1-x i)+d := by
        rw [indicator_compl,e_compl_degree sym reg,e_compl_degree sym reg,mass_indicator]
        change _ ≤ e B (fun _=>1)-d*U+e B x+d
        have error := mul_le_mul_of_nonneg_left (le_of_lt hi) d0
        nlinarith only [error,energy]
      have small1 : (t:ℝ)-k ≤ (t:ℝ)-z+1 := by linarith
      have small2 : (m:ℝ)-A.card ≤ (m:ℝ)-U+1 := by linarith
      have ac : (A.card:ℝ) ≤ m := lo.trans Um
      have prod := mul_le_mul small1 small2 (sub_nonneg.mpr ac) (show 0≤(t:ℝ)-z+1 by linarith)
      nlinarith only [prod,eextra,eb,dn,z0,U0,orderR]
  have regular_independent_join {B : V → V → ℝ} {m t n : ℕ}
      (hm : Fintype.card V = m) (mpos : 0 < m) (order : n = m+t) {d q s : ℝ}
      (sym : ∀ i j,B i j=B j i) (diag : ∀ i,B i i=0) (nonneg : ∀ i j,0 ≤ B i j)
      (reg : ∀ i,(∑ j,B i j)=d) (deg : d=2*q*m) (d0 : 0≤d) (dn : d≤n)
      (density : q ≤ 1/5) (sparseGeneral : s ≤ 27/1024)
      (sparseDense : 5/29 < q → s ≤ 1/50)
      {u : V → ℝ} (uBox : ∀ i,0 ≤ u i ∧ u i ≤ 1)
      (uSize : (∑ i,u i)=(m:ℝ)/2) (uEdges : e B u ≤ s*(m:ℝ)^2) :
      ∃ (A : Finset V) (k : ℕ), k ≤ t ∧ A.card+k=n/2 ∧
        e B (indicator A)+(k:ℝ)*A.card ≤ target*(n:ℝ)^2+2*n+1 ∧
        e B (indicator Aᶜ)+((t:ℝ)-k)*((m:ℝ)-A.card) ≤ target*(n:ℝ)^2+2*n+1 := by
    have nr : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have orderR : (n:ℝ)=(m:ℝ)+t := by exact_mod_cast order
    let N : ℝ := n
    let h : ℝ := m/N
    let w : V → ℝ := fun _=>(N⁻¹)
    let v : V → ℝ := fun i=>N⁻¹*u i
    have N0 : 0 < N := nr
    have inv0 : 0 < N⁻¹ := inv_pos.mpr N0
    have Nh : N*h=m := by dsimp [h]; field_simp
    have Nt : N*(1-h)=t := by
      have ordN : N=(m:ℝ)+t := orderR
      nlinarith only [ordN,Nh]
    have wsum : (∑ i,w i)=h := by simp [w,h,hm,div_eq_mul_inv]
    have wreg (i) : (∑ j,B i j*w j)=2*q*h := by
      simp only [w,← Finset.sum_mul,reg,deg,h,div_eq_mul_inv]
      ring
    have vsum : (∑ i,v i)=h/2 := by
      simp only [v,← Finset.mul_sum,uSize,h,div_eq_mul_inv]
      ring
    have vb (i) : 0 ≤ v i ∧ v i ≤ w i := by
      exact ⟨mul_nonneg inv0.le (uBox i).1,
        by simpa [v,w] using mul_le_mul_of_nonneg_left (uBox i).2 inv0.le⟩
    have ve : e B v ≤ s*h^2 := by
      dsimp only [v,h]
      rw [e_scale]
      calc
        N⁻¹^2*e B u ≤ N⁻¹^2*(s*(m:ℝ)^2) := mul_le_mul_of_nonneg_left uEdges (sq_nonneg N⁻¹)
        _ = _ := by rw [div_eq_mul_inv]; ring
    have h0 : 0 ≤ h := div_nonneg (Nat.cast_nonneg _) N0.le
    have h1 : h ≤ 1 := by
      apply (div_le_iff₀ N0).mpr
      dsimp only [N]
      have t0 : 0≤(t:ℝ) := Nat.cast_nonneg _
      linarith
    obtain ⟨x,z,xbox,z0,zt,xmass,ea,eb⟩ :=
      balanced_core sym wreg wsum h0 h1 density sparseGeneral sparseDense vb vsum ve
    have sumX : (∑ i,N*x i)=N*(∑ i,x i) := (Finset.mul_sum ..).symm
    have one : N*N⁻¹=1 := mul_inv_cancel₀ N0.ne'
    have zcap : N*z ≤ t := by
      rw [← Nt]
      exact mul_le_mul_of_nonneg_left zt N0.le
    have comp : (fun i=>1-N*x i)=(fun i=>N*(w i-x i)) := by
      funext i
      simp only [w,mul_sub,one]
    refine round_balanced_cut (C := target) hm order sym diag nonneg reg d0 dn
      (x := fun i=>N*x i) (z:=N*z) ?_ ?_ ?_ ?_ ?_ ?_
    · intro i
      exact ⟨mul_nonneg N0.le (xbox i).1,by
        simpa only [w,one] using mul_le_mul_of_nonneg_left (xbox i).2 N0.le⟩
    · exact mul_nonneg N0.le z0
    · exact zcap
    · rw [sumX,← mul_add,xmass]
      ring
    · rw [e_scale,sumX]
      have inv := mul_le_mul_of_nonneg_left ea (sq_nonneg N)
      change _ ≤ target*N^2
      nlinarith only [inv]
    · rw [comp,e_scale,sumX,← Nt,← Nh]
      have inv := mul_le_mul_of_nonneg_left eb (sq_nonneg N)
      change _ ≤ target*N^2
      nlinarith only [inv]
  have energy_indicator (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
      e (G.adjMatrix ℝ) (indicator X) = ((G.induce (X : Set V)).edgeFinset.card : ℝ) := by
    classical
    let J : SimpleGraph X := G.induce (X : Set V)
    have pick (f : V → ℝ) : ∑ i,indicator X i*f i = ∑ i ∈ X,f i := by
      simp [indicator,ite_mul]
    have row (i : V) : (∑ j, G.adjMatrix ℝ i j*indicator X j) = ∑ j ∈ X,G.adjMatrix ℝ i j := by
      simpa only [mul_comm] using pick (fun j=>G.adjMatrix ℝ i j)
    have subtype_row (i : X) : (∑ j ∈ X,G.adjMatrix ℝ i j) = (J.degree i : ℝ) := by
      rw [← Finset.sum_coe_sort X]
      change (∑ j : X,J.adjMatrix ℝ i j) = _
      have mat := J.adjMatrix_mulVec_const_apply (a := (1:ℝ)) (v := i)
      simpa [Matrix.mulVec, dotProduct] using mat
    unfold e form
    simp only [row,pick]
    rw [← Finset.sum_coe_sort X]
    simp only [subtype_row]
    rw [← Nat.cast_sum]
    have hand : (∑ i : X,J.degree i) = 2*J.edgeFinset.card :=
      J.sum_degrees_eq_twice_card_edges
    rw [hand]
    push_cast
    ring
  -- Apply the published sparse-half input with the actual adjacency matrix.
  obtain ⟨degreeBound,u,uBox,uSize,uEdges⟩ := h1 V T d tri regular nonbip
  rw [hm] at degreeBound uSize uEdges
  let q := (d:ℝ)/(2*(m:ℝ))
  let s := if 10*m<29*d then (1/50:ℝ) else 27/1024
  have mp : (0:ℝ) < m := by exact_mod_cast mpos
  have den : 0 < 2*(m:ℝ) := by linarith
  have denNe := ne_of_gt den
  have deq : (d:ℝ)=2*q*m := by dsimp [q]; field_simp
  have qbound : q ≤ 1/5 := by
    apply (div_le_iff₀ den).mpr
    have fromNat : 5*(d:ℝ) ≤ 2*m := by exact_mod_cast degreeBound
    linarith
  have sparse : s ≤ 27/1024 := by dsimp [s]; split <;> norm_num
  have dense (h : 5/29 < q) : s ≤ 1/50 := by
    have fromReal := (lt_div_iff₀ den).mp h
    have cmp : (10:ℝ)*m < 29*d := by linarith
    have cmpN : 10*m < 29*d := by exact_mod_cast cmp
    simp [s,cmpN]
  have dr : (d:ℝ) ≤ n := by
    have dn : d ≤ n := by omega
    exact_mod_cast dn
  have row (i : V) : (∑ j,T.adjMatrix ℝ i j) = (d:ℝ) := by
    have r := T.adjMatrix_mulVec_const_apply (a:=(1:ℝ)) (v:=i)
    simpa [Matrix.mulVec,dotProduct,regular i] using r
  have sym (i j : V) : T.adjMatrix ℝ i j=T.adjMatrix ℝ j i := by
    simp only [SimpleGraph.adjMatrix_apply, T.adj_comm i j]
  have dg (i : V) : T.adjMatrix ℝ i i=0 := by simp
  have nn (i j : V) : 0 ≤ T.adjMatrix ℝ i j := by rw [SimpleGraph.adjMatrix_apply]; split <;> norm_num
  obtain ⟨A,k,kt,balance,ha,hb⟩ :=
    regular_independent_join hm mpos order sym dg nn row deq (Nat.cast_nonneg _) dr qbound sparse dense
      uBox uSize (show e (T.adjMatrix ℝ) u ≤ s*(m:ℝ)^2 from uEdges)
  rw [energy_indicator] at ha hb
  exact ⟨A,k,kt,balance,ha,hb⟩

private theorem map_subtype_mem {n : ℕ} {D : Finset (Fin n)} (S : Finset D) {v : Fin n} (hv : v∈D) :
    v ∈ S.map (Function.Embedding.subtype (fun x => x∈D)) ↔ (⟨v,hv⟩ : D)∈S := by
  constructor
  · intro mem
    obtain ⟨j,hj,eq⟩ := Finset.mem_map.mp mem
    have same : j=⟨v,hv⟩ := Subtype.ext eq
    rwa [same] at hj
  · intro mem
    exact Finset.mem_map.mpr ⟨⟨v,hv⟩,mem,rfl⟩

private theorem map_subtype_sub {n : ℕ} {D : Finset (Fin n)} (S : Finset D) :
    S.map (Function.Embedding.subtype (fun x => x∈D)) ⊆ D := by
  intro v h
  obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp h
  exact j.property

private theorem model_cut (h1 : H1) {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (nc : ¬G.Colorable 3) (D : Finset (Fin n)) (T : SimpleGraph D) [DecidableRel T.Adj] (d : ℕ)
    (has : D.Nonempty) (out : ∀ x ∉ D,∀ y ∉ D,¬G.Adj x y)
    (dom : G.induce (D:Set (Fin n)) ≤ T) (tri : T.CliqueFree 3) (reg : T.IsRegularOfDegree d) :
    ∃ A : Finset (Fin n), A.card=n/2 ∧
      (edgesIn G A:ℝ) ≤ (425/6498:ℝ)*n^2+2*n+1 ∧
      (edgesIn G Aᶜ:ℝ) ≤ (425/6498:ℝ)*n^2+2*n+1 := by
  classical
  let inc := Function.Embedding.subtype (fun v : Fin n=>v∈D)
  have Deq : Fintype.card D = D.card := Fintype.card_coe D
  have Dtot : n=D.card+Dᶜ.card := by
    rw [Finset.card_compl,Fintype.card_fin]
    have := Finset.card_le_univ D
    simp only [Fintype.card_fin] at this
    omega
  have nonbip : ¬T.Colorable 2 := fun b=>nc (cap_coloring G D T dom out b)
  obtain ⟨S,k,kt,balance,ha,hb⟩ := core_card_bound h1 T Deq (Finset.card_pos.mpr has) Dtot tri reg nonbip
  obtain ⟨Y,hY,cardY⟩ := Finset.exists_subset_card_eq kt
  have sub := map_subtype_sub S
  have sub' := map_subtype_sub Sᶜ
  have dXY : Disjoint (S.map inc) Y := by
    apply Finset.disjoint_left.mpr
    exact fun v hv hy => Finset.mem_compl.mp (hY hy) (sub hv)
  have aComp : (S.map inc ∪ Y)ᶜ = Sᶜ.map inc ∪ (Dᶜ \ Y) := by
    ext v
    by_cases hd : v∈D
    · have noy : v∉Y := fun hy=>Finset.mem_compl.mp (hY hy) hd
      simp only [inc,Finset.mem_compl,Finset.mem_union,Finset.mem_sdiff,map_subtype_mem _ hd,noy,hd]
      tauto
    · have noS : v∉S.map inc := fun h=>hd (sub h)
      have noSc : v∉Sᶜ.map inc := fun h=>hd (sub' h)
      simp [Finset.mem_compl,hd,noS,noSc]
  have cut1 := mapped_plus_independent G D T dom S Y
    (fun v hv w hw=>out v (Finset.mem_compl.mp (hY hv)) w (Finset.mem_compl.mp (hY hw)))
  have cut2 := mapped_plus_independent G D T dom Sᶜ (Dᶜ \ Y) (fun v hv w hw =>
    out v (Finset.mem_compl.mp (Finset.sdiff_subset hv)) w (Finset.mem_compl.mp (Finset.sdiff_subset hw)))
  have Scard : S.card ≤ D.card := by simpa only [Deq] using Finset.card_le_univ S
  rw [Finset.card_compl,Deq,Finset.card_sdiff_of_subset hY,cardY,Nat.cast_sub Scard,Nat.cast_sub kt] at cut2
  refine ⟨S.map inc ∪ Y,?_,?_,?_⟩
  · simpa only [Finset.card_union_of_disjoint dXY,Finset.card_map,cardY] using balance
  · rw [cardY,mul_comm (S.card:ℝ)] at cut1
    exact cut1.trans ha
  · rw [aComp]
    exact cut2.trans (by simpa only [mul_comm ((Dᶜ.card:ℝ)-k)] using hb)

end

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2611_07082.main := by
  classical
  intro h1 h2 ε pos
  obtain ⟨N₀,h₀⟩ := h2 ε pos
  obtain ⟨N₁,step⟩ := exists_nat_ge (3/ε)
  refine ⟨max 100 (max N₀ N₁),?_⟩
  intro n hn G _ K4
  have big : 100≤n := (le_max_left _ _).trans hn
  have N0 : N₀≤n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have N1 : N₁≤n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have nr : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  by_cases col : G.Colorable 3
  · obtain ⟨A,b1,b2,e1,e2⟩ := conjecture_for_three_colors big G col
    have add := mul_nonneg pos.le (sq_nonneg (n:ℝ))
    exact ⟨A,b1,b2,by nlinarith only [add,e1],by nlinarith only [add,e2]⟩
  by_cases model : ∃ (D : Finset (Fin n)) (T : SimpleGraph D) (d : ℕ),
      D.Nonempty ∧ (∀ x ∉ D,∀ y ∉ D,¬G.Adj x y) ∧ G.induce (D:Set (Fin n)) ≤ T ∧
      T.CliqueFree 3 ∧ T.IsRegularOfDegree d
  · obtain ⟨D,T,d,has,out,dom,tri,reg⟩ := model
    obtain ⟨A,sz,a,b⟩ := model_cut h1 G col D T d has out dom tri reg
    have cap : Aᶜ.card=n-A.card := by rw [Finset.card_compl,Fintype.card_fin]
    have c : 3 ≤ ε*(n:ℝ) := by
      have cmp := (div_le_iff₀ pos).mp (step.trans (show (N₁:ℝ)≤n by exact_mod_cast N1))
      linarith
    have err := mul_le_mul_of_nonneg_right c (Nat.cast_nonneg n : 0≤(n:ℝ))
    exact ⟨A,by omega,by omega,by nlinarith only [a,err,nr],by nlinarith only [b,err,nr]⟩
  · exact h₀ n N0 G K4 col model

end OMA.R_arxiv_2611_07082_R2
