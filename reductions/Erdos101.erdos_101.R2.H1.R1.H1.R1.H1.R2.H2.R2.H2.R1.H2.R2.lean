import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R2_H2_R1

/-!
Project each marked triple to its first and third points. Give its edge the
nonzero real weight a. For fixed endpoints (p,q), a three-edge walk through
an interior edge (x,z) has gain g(p,z)g(x,q)/g(x,z). Two walks between
the same endpoints have the same gain precisely when traversing the first
and then the reverse of the second gives a closed walk of gain one.

The theorem proved_three_walk_count proves H1, which counts endpoint-pinned
walks in a dense bipartite graph. The remaining geometric hypothesis H2
asks for a positive fraction of equal gains amongst pairs of walks between
common endpoints. Neither hypothesis specifies a potential. The finite estimate below
constructs one from a largest gain class and accounts for walks of every
multiplicity, including backtracking walks.
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R2_H2_R1_H2_R2

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical

/-- Dense bipartite graphs have many three-edge walks, with their two endpoints recorded. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (E : Finset (V × V)) (ρ : ℝ),
    0 ≤ ρ → ρ * (Fintype.card V : ℝ)^2 ≤ E.card →
      (ρ^3 / 32) * (Fintype.card V : ℝ)^4 ≤
        (∑ A : V × V, (E.filter (fun e => (A.1,e.2) ∈ E ∧ (e.1,A.2) ∈ E)).card : ℕ)

/-- In the geometric graph, a positive fraction of pairs of three-edge walks sharing
their endpoints have equal gains. The normalization is the actual number of such pairs. -/
def H2 : Prop :=
  ∀ ρ₀ : ℝ, 0 < ρ₀ → ρ₀ ≤ 1 / 12 → ∃ θ : ℝ, 0 < θ ∧ ∃ N : ℕ, ∀ S : Finset ℝ²,
    N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    (5 ≤ S.card → (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤
      (linesWithPointsFor 2 (S : Set ℝ²)).ncard) →
    ∀ (T₀ : Finset (S × S × S)) (a b : (S × S × S) → ℝˣ),
      (ExplicitDisjoint T₀ ∧
        (T₀ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) ∧
        (∀ e ∈ T₀, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
          line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) ∧
        (∃ c : ℝ² → Fin 3, ∀ e ∈ T₀, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) ∧
        (∀ e ∈ T₀, (a e : ℝ) < 0 ∧ (a e : ℝ) + (b e : ℝ) = 1 ∧
          (e.2.2 : ℝ²) = (a e : ℝ) • (e.1 : ℝ²) + (b e : ℝ) • (e.2.1 : ℝ²))) →
      ρ₀ * (S.card : ℝ) ^ 2 ≤ T₀.card →
      ∀ g : S × S → ℝˣ, (∀ e ∈ T₀, g (e.1,e.2.2) = a e) →
        let E := T₀.image (fun e => (e.1,e.2.2))
        let W (A : S × S) := E.filter (fun e => (A.1,e.2) ∈ E ∧ (e.1,A.2) ∈ E)
        let gain (A e : S × S) := g (A.1,e.2) * g (e.1,A.2) / g e
        θ * (∑ A, (W A).card ^ 2 : ℕ) ≤
          (∑ A, ∑ e ∈ W A, ((W A).filter (fun f => gain A f = gain A e)).card : ℕ)

open Finset

private lemma sparse_projection_count {V W : Type*} [Fintype V] [DecidableEq V]
    (E : Finset W) (f : W → V) (hn : 0 < Fintype.card V) :
    4 * (E.filter fun e => 4 * Fintype.card V * (E.filter fun x => f x = f e).card < E.card).card ≤ E.card := by
  classical
  let n := Fintype.card V
  let deg (v : V) := (E.filter fun x => f x = v).card
  let low := univ.filter (fun v : V => 4*n*deg v < E.card)
  have hf := Finset.sum_card_fiberwise_eq_card_filter E low f
  change (∑ v ∈ low, deg v) = _ at hf
  have hbound : 4*n*(∑ v ∈ low, deg v) ≤ n * E.card := calc
    _ = ∑ v ∈ low, 4*n*deg v := Finset.mul_sum ..
    _ ≤ ∑ _v ∈ low, E.card :=
      Finset.sum_le_sum (fun v hv => ((Finset.mem_filter.mp hv).2).le)
    _ = low.card * E.card := by simp
    _ ≤ n * E.card := Nat.mul_le_mul_right _ (Finset.card_le_univ _)
  rw [hf] at hbound
  have h : 4 * (E.filter fun x => f x ∈ low).card ≤ E.card := by
    apply Nat.le_of_mul_le_mul_left (c := n)
    · simpa only [mul_assoc, mul_left_comm, mul_comm] using hbound
    · exact hn
  simpa [low, deg, n] using h

private lemma three_walk_product_sum {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (V × V)) :
    (∑ A : V × V, (E.filter fun e => (A.1,e.2) ∈ E ∧ (e.1,A.2) ∈ E).card) =
      ∑ e ∈ E, (E.filter fun x => x.1 = e.1).card * (E.filter fun x => x.2 = e.2).card := by
  classical
  let R := fun (A e : V × V) => (A.1,e.2) ∈ E ∧ (e.1,A.2) ∈ E
  calc
    _ = ∑ e ∈ E, (univ.filter fun A : V × V => R A e).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R
    _ = _ := by
      apply Finset.sum_congr rfl
      intro e _
      have hl : (E.filter fun x => x.1 = e.1) = {e.1} ×ˢ (univ.filter fun y : V => (e.1,y) ∈ E) := by
        ext ⟨x,y⟩
        simp only [mem_filter, mem_product, mem_singleton, mem_univ, true_and]
        constructor
        · rintro ⟨h, rfl⟩; exact ⟨rfl,h⟩
        · rintro ⟨rfl, h⟩; exact ⟨h,rfl⟩
      have hr : (E.filter fun x => x.2 = e.2) = (univ.filter fun x : V => (x,e.2) ∈ E) ×ˢ {e.2} := by
        ext ⟨x,y⟩
        simp only [mem_filter, mem_product, mem_singleton, mem_univ, true_and]
        constructor
        · rintro ⟨h, rfl⟩; exact ⟨h,rfl⟩
        · rintro ⟨h, rfl⟩; exact ⟨h,rfl⟩
      rw [hl, hr]
      dsimp only [R]
      rw [← univ_product_univ, filter_product (fun x : V => (x,e.2) ∈ E) (fun y : V => (e.1,y) ∈ E)]
      simp [Nat.mul_comm]

theorem dense_three_walk_count {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (V × V)) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hd : ρ * (Fintype.card V : ℝ)^2 ≤ E.card) :
    (ρ^3 / 32) * (Fintype.card V : ℝ)^4 ≤
      ((∑ A : V × V, (E.filter fun e => (A.1,e.2) ∈ E ∧ (e.1,A.2) ∈ E).card : ℕ) : ℝ) := by
  classical
  let n := Fintype.card V
  by_cases hn : n = 0
  · change (ρ^3 / 32)*(n : ℝ)^4 ≤ _
    rw [hn]
    simp only [Nat.cast_zero, zero_pow (by decide : 4 ≠ 0), mul_zero]
    positivity
  have hnp : 0 < n := Nat.pos_of_ne_zero hn
  let m := E.card
  let dl (v : V) := (E.filter fun x => x.1 = v).card
  let dr (v : V) := (E.filter fun x => x.2 = v).card
  let L := E.filter fun e => 4*n*dl e.1 < m
  let R := E.filter fun e => 4*n*dr e.2 < m
  let G := E \ (L ∪ R)
  have hL : 4*L.card ≤ m := sparse_projection_count E Prod.fst hnp
  have hR : 4*R.card ≤ m := sparse_projection_count E Prod.snd hnp
  have hsub : E ⊆ G ∪ (L ∪ R) := by
    intro e he
    by_cases hx : e ∈ L ∪ R
    · exact mem_union_right _ hx
    · exact mem_union_left _ (mem_sdiff.mpr ⟨he,hx⟩)
  have hc := card_le_card hsub
  have hu := card_union_le G (L ∪ R)
  have hlr := card_union_le L R
  have hg : m ≤ 2*G.card := by change E.card ≤ _; dsimp only [m] at hL hR; omega
  have hb : ∀ e ∈ G, m^2 ≤ (4*n)^2 * (dl e.1 * dr e.2) := by
    intro e he
    obtain ⟨heE,hout⟩ := mem_sdiff.mp he
    have hle : m ≤ 4*n*dl e.1 := by
      by_contra! h; exact hout (mem_union_left _ (mem_filter.mpr ⟨heE,h⟩))
    have hre : m ≤ 4*n*dr e.2 := by
      by_contra! h; exact hout (mem_union_right _ (mem_filter.mpr ⟨heE,h⟩))
    calc m^2 = m*m := sq _
         _ ≤ _ := (Nat.mul_le_mul hle hre).trans_eq (by ring)
  let W := ∑ e ∈ E, dl e.1 * dr e.2
  have hsum : G.card*m^2 ≤ (4*n)^2 * W := calc
    _ = ∑ _e ∈ G, m^2 := by simp
    _ ≤ ∑ e ∈ G, (4*n)^2 * (dl e.1 * dr e.2) := sum_le_sum hb
    _ = (4*n)^2 * ∑ e ∈ G, dl e.1 * dr e.2 := (mul_sum ..).symm
    _ ≤ _ := Nat.mul_le_mul_left _ (sum_le_sum_of_subset_of_nonneg sdiff_subset (by intros; positivity))
  have hcub : m^3 ≤ 32*n^2*W := calc
    m^3 = m*m^2 := by ring
    _ ≤ (2*G.card)*m^2 := Nat.mul_le_mul_right _ hg
    _ = 2*(G.card*m^2) := by ring
    _ ≤ 2*((4*n)^2 * W) := Nat.mul_le_mul_left _ hsum
    _ = _ := by ring
  have hr : (m : ℝ)^3 ≤ 32*(n : ℝ)^2*(W : ℝ) := by exact_mod_cast hcub
  have hd' : ρ * (n : ℝ)^2 ≤ (m : ℝ) := hd
  have h1 := (pow_le_pow_left₀ (by positivity) hd' 3).trans hr
  have hp : 0 < (n : ℝ)^2 := by exact_mod_cast (pow_pos hnp 2)
  rw [three_walk_product_sum]
  change (ρ^3/32)*(n : ℝ)^4 ≤ (W : ℝ)
  apply (le_of_mul_le_mul_right ?_ hp)
  nlinarith only [h1]

theorem proved_three_walk_count : H1 := by
  classical
  intro V _ E ρ hρ hd
  exact dense_three_walk_count E ρ hρ hd

lemma concentrated_walk_fiber {P E : Type*} [Fintype P] [Nonempty P] [Nonempty E]
    [DecidableEq E] (W : P → Finset E) (g : P → E → ℝˣ) (θ : ℝ) (hθ : 0 ≤ θ)
    (hp : 0 < ∑ u, (W u).card)
    (henergy : θ * (∑ u, (W u).card ^ 2 : ℕ) ≤
      (∑ u, ∑ e ∈ W u, ((W u).filter (fun e' => g u e' = g u e)).card : ℕ)) :
    ∃ u k, θ * (∑ t, (W t).card : ℕ) ≤
      (Fintype.card P : ℝ) * (((W u).filter (fun e => g u e = k)).card : ℝ) := by
  classical
  let freq (u : P) (e : E) := ((W u).filter (fun e' => g u e' = g u e)).card
  let pairs := (Finset.univ : Finset P).sigma W
  have hne : pairs.Nonempty := by
    by_contra! he
    have hh : ∀ u, W u = ∅ := by
      intro u
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he'
      have hmem : (⟨u,e⟩ : Sigma (fun _ : P => E)) ∈ pairs := by simp [pairs, he']
      simp [he] at hmem
    simp [hh] at hp
  obtain ⟨⟨u,e⟩, _, hmax⟩ := pairs.exists_max_image (fun p => freq p.1 p.2) hne
  let M := freq u e
  have upper : (∑ t, ∑ f ∈ W t, freq t f) ≤ (∑ t, (W t).card) * M := by
    calc
      _ ≤ ∑ t, ∑ _f ∈ W t, M := by
        apply Finset.sum_le_sum
        intro t _
        apply Finset.sum_le_sum
        intro f hf
        exact hmax ⟨t,f⟩ (by simp [pairs, hf])
      _ = _ := by simp [Finset.sum_mul]
  have hcs : (∑ t, (W t).card) ^ 2 ≤ Fintype.card P * ∑ t, (W t).card ^ 2 := by
    simpa using (Finset.sum_mul_sq_le_sq_mul_sq (R := ℕ) (Finset.univ : Finset P)
      (fun _ => 1) (fun t => (W t).card))
  let Z : ℝ := (∑ t, (W t).card : ℕ)
  have hZ : 0 < Z := by dsimp [Z]; exact_mod_cast hp
  have cs : Z ^ 2 ≤ (Fintype.card P : ℝ) * (∑ t, (W t).card ^ 2 : ℕ) := by
    dsimp [Z]
    exact_mod_cast hcs
  have en : θ * (∑ t, (W t).card ^ 2 : ℕ) ≤ Z * (M : ℝ) :=
    henergy.trans (by dsimp [Z]; exact_mod_cast upper)
  refine ⟨u, g u e, ?_⟩
  change θ * Z ≤ (Fintype.card P : ℝ) * (M : ℝ)
  apply le_of_mul_le_mul_right (a := Z) _ hZ
  calc
    θ * Z * Z = θ * Z ^ 2 := by ring
    _ ≤ θ * ((Fintype.card P : ℝ) * (∑ t, (W t).card ^ 2 : ℕ)) :=
      mul_le_mul_of_nonneg_left cs hθ
    _ = (Fintype.card P : ℝ) * (θ * (∑ t, (W t).card ^ 2 : ℕ)) := by ring
    _ ≤ (Fintype.card P : ℝ) * (Z * (M : ℝ)) :=
      mul_le_mul_of_nonneg_left en (Nat.cast_nonneg _)
    _ = (Fintype.card P : ℝ) * (M : ℝ) * Z := by ring


set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R2_H2_R1.H2 := by
  classical
  intro hwalk hgeom ρ₀ hρ₀ hsmall
  obtain ⟨θ, hθ, N, hN⟩ := hgeom ρ₀ hρ₀ hsmall
  refine ⟨θ * (ρ₀ ^ 3 / 32), by positivity, max N 1, ?_⟩
  intro S hn hnc hmel T a b hcfg hlarge
  have hn1 : 1 ≤ S.card := (le_max_right N 1).trans hn
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hn1
  let : Nonempty ↥S := ⟨⟨p,hp⟩⟩
  let uv (e : S × S × S) : S × S := (e.1,e.2.2)
  have hxz : Set.InjOn uv (T : Set (S × S × S)) := by
    rintro ⟨x,y,z⟩ ht ⟨x',y',z'⟩ ht' h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    have hy := hcfg.1.inj₁ ht ht'
    cases hy
    rfl
  let E := T.image uv
  let g (v : S × S) : ℝˣ := if h : ∃ e ∈ T, uv e = v then a h.choose else 1
  have hagree (e) (he : e ∈ T) : g (uv e) = a e := by
    have hex : ∃ f ∈ T, uv f = uv e := ⟨e,he,rfl⟩
    simp only [g, dif_pos hex]
    exact congrArg a (hxz hex.choose_spec.1 he hex.choose_spec.2)
  have hE : E.card = T.card := Finset.card_image_of_injOn hxz
  let W (A : S × S) := E.filter (fun e => (A.1,e.2) ∈ E ∧ (e.1,A.2) ∈ E)
  let gain (A e : S × S) := g (A.1,e.2) * g (e.1,A.2) / g e
  have henergy : θ * (∑ A, (W A).card ^ 2 : ℕ) ≤
      (∑ A, ∑ e ∈ W A, ((W A).filter (fun f => gain A f = gain A e)).card : ℕ) :=
    hN S ((le_max_left N 1).trans hn) hnc hmel T a b hcfg hlarge g hagree
  have hw : (ρ₀ ^ 3 / 32) * (S.card : ℝ) ^ 4 ≤ (∑ A, (W A).card : ℕ) := by
    have hd : ρ₀ * (Fintype.card ↥S : ℝ) ^ 2 ≤ E.card := by
      simpa only [Fintype.card_coe, hE] using hlarge
    have bound := hwalk ↥S E ρ₀ hρ₀.le hd
    rw [Fintype.card_coe] at bound
    refine bound.trans (Nat.cast_le.mpr (Finset.sum_le_sum ?_))
    intro pin _
    apply Finset.card_le_card
    intro edge h
    simpa only [W, Finset.mem_filter] using h
  have hnreal : 0 < (S.card : ℝ) := Nat.cast_pos.mpr hn1
  have hwpos : 0 < ∑ A, (W A).card := by
    have wh : (0 : ℝ) < (∑ A, (W A).card : ℕ) := lt_of_lt_of_le (by positivity) hw
    exact_mod_cast wh
  obtain ⟨A,k,hmode⟩ := concentrated_walk_fiber W gain θ hθ.le hwpos henergy
  let B := (W A).filter (fun e => gain A e = k)
  have hbound : θ * (∑ t, (W t).card : ℕ) ≤ (S.card : ℝ)^2 * B.card := by
    simpa only [Fintype.card_prod, Fintype.card_coe, Nat.cast_mul, pow_two, B] using hmode
  have hB : (θ * (ρ₀ ^ 3 / 32)) * (S.card : ℝ)^2 ≤ B.card := by
    apply le_of_mul_le_mul_left (a := (S.card : ℝ)^2) _ (by positivity)
    calc
      _ = θ * ((ρ₀ ^ 3 / 32) * (S.card : ℝ)^4) := by ring
      _ ≤ θ * (∑ t, (W t).card : ℕ) := mul_le_mul_of_nonneg_left hw hθ.le
      _ ≤ _ := hbound
  let U := T.filter (fun e => uv e ∈ B)
  have htol : U ⊆ T := Finset.filter_subset _ _
  have hBE : B ⊆ E := fun v hv => (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1
  have him : U.image uv = B := by
    ext v
    constructor
    · rintro hv
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hv
      exact (Finset.mem_filter.mp he).2
    · intro hv
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp (hBE hv)
      exact Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨he,hv⟩,rfl⟩
  have hcard : B.card ≤ U.card := him ▸ Finset.card_image_le
  obtain ⟨c, hc⟩ := hcfg.2.2.2.1
  let φ (z : ℝ²) : ℝˣ := if hz : z ∈ S then
    if c z = 0 then g (⟨z,hz⟩,A.2) / k else (g (A.1,⟨z,hz⟩))⁻¹ else 1
  refine ⟨U,htol,hB.trans (by exact_mod_cast hcard),φ,?_⟩
  intro e he
  have hcol := hc e (htol he)
  have hzcol : c (e.2.2 : ℝ²) ≠ 0 := by rw [hcol.2.2]; decide
  have hgain := (Finset.mem_filter.mp (Finset.mem_filter.mp he).2).2
  change g (A.1,e.2.2) * g (e.1,A.2) / g (uv e) = k at hgain
  rw [hagree e (htol he)] at hgain
  simp only [φ, dif_pos e.1.property, dif_pos e.2.2.property, if_pos hcol.1, if_neg hzcol]
  change g (e.1,A.2) / k = (g (A.1,e.2.2))⁻¹ * a e
  apply div_eq_iff_eq_mul.mpr
  calc
    g (e.1,A.2) = (g (A.1,e.2.2))⁻¹ * (g (A.1,e.2.2) * g (e.1,A.2)) := by simp
    _ = (g (A.1,e.2.2))⁻¹ * (k * a e) := by rw [div_eq_iff_eq_mul.mp hgain]
    _ = _ := by ac_rfl

end OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R2_H2_R1_H2_R2
