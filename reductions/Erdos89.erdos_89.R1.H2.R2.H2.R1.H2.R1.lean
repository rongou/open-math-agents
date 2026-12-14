import OMAReductions.R_Erdos89_erdos_89_R1_H2_R2_H2_R1

-- Reduction Erdos89.erdos_89.R1.H2.R2.H2.R1.H2.R1 of step Erdos89.erdos_89.R1.H2.R2.H2.R1.H2
-- Credit: @Eloitor
/-
# Dense graphs of directed distances and kites

An ordered kite consists of two distinct pins p,q on the perpendicular
bisector of a pair x,y. All four legs must belong to a prescribed directed
graph. We count first the isosceles triples, then kites, keeping the diagonal
terms separate. Finally prune several families of fibers simultaneously.
-/

open Finset EuclideanGeometry
open scoped Classical

namespace OMA.R_Erdos89_erdos_89_R1_H2_R2_H2_R1_H2_R1

/-- Two incidence inequalities, valid even for an arbitrary coloring of the
directed edges. T counts monochromatic pairs in a row and K joins equal bases. -/
def H1 : Prop :=
  ∀ (X Y : Type) [DecidableEq X] [DecidableEq Y] (S : Finset X) (A : Finset (X × X)), A ⊆ S.offDiag →
    ∀ c : X × X → Y,
    let T := (S ×ˢ S.offDiag).filter fun t =>
      (t.1,t.2.1) ∈ A ∧ (t.1,t.2.2) ∈ A ∧ c (t.1,t.2.1) = c (t.1,t.2.2)
    let K := (S.offDiag ×ˢ S.offDiag).filter fun t => (t.1.1,t.2) ∈ T ∧ (t.1.2,t.2) ∈ T
    A.card^2 ≤ S.card * (A.image c).card * (A.card + T.card) ∧
    T.card^2 ≤ S.card^2 * (T.card + K.card)

/-- Remaining geometric problem. In every directed graph of density at least
one quarter, at least half the ordered kites survive a simultaneous restriction.
Each surviving kite can be varied in at least k ways fixing either isosceles
triple, in k² ways fixing any two vertices and in k⁴ ways fixing any two
edge lengths. For a fixed first leg there are at least k² distinct second pins.
Each variation stays in the same family. -/
def H2 : Prop :=
  let X := {x : ℝ² // ∀ i : Fin 2, IsIntegral ℤ (x i)}
  ∃ C : ℕ, ∀ (S : Finset X) (k : ℕ), 0 < k →
    (S.card : ℝ) ≤ Real.exp ((k : ℝ)^2) →
    distinctDistances S = minimalDistinctDistances X S.card →
    (∀ p ∈ S, ∀ q ∈ S, p ≠ q → ∀ P : MvPolynomial (Fin 2) ℝ,
      P ≠ 0 → P.totalDegree ≤ k →
      2 * (S.filter fun x => MvPolynomial.eval ![dist x p, dist x q] P = 0).card < S.card) →
    let z := fun x : X => Complex.mk (x.val 0) (x.val 1)
    let E := S.offDiag
    let Y := (X × X) × X × X
    let Q := (E ×ˢ E).filter fun t => dist t.1.1 t.1.2 = dist t.2.1 t.2.2
    let a := fun t : Y =>
      (z t.2.2 - z t.2.1) / (z t.1.2 - z t.1.1)
    let b := fun t : Y => z t.2.1 - a t * z t.1.1
    let m := fun t : Y =>
      ((S ×ˢ S).filter fun e => z e.2 = a t * z e.1 + b t).card
    let M := Q.filter fun t => a t ≠ 1 ∧ 2^k < m t ∧ 2^k * m t < S.card
    let j := fun t => Nat.log 2 (m t)
    let J := (M.image j).filter fun l =>
      S.card^3 < k * (M.filter fun t => j t = l).card
    k < J.card → k < (M.image a).card →
    (∀ A ⊆ E, S.card^2 ≤ 4*A.card →
      let T := (S ×ˢ E).filter fun t =>
        (t.1,t.2.1) ∈ A ∧ (t.1,t.2.2) ∈ A ∧ dist t.1 t.2.1 = dist t.1 t.2.2
      let K := (E ×ˢ E).filter fun t => (t.1.1,t.2) ∈ T ∧ (t.1.2,t.2) ∈ T
      let F : Finset (Y → X × X) := {Prod.fst,Prod.snd,fun t => (t.1.1,t.2.1),
        fun t => (t.1.1,t.2.2),fun t => (t.1.2,t.2.1),fun t => (t.1.2,t.2.2)}
      let G : Finset (Y → X × X × X) := {fun t => (t.1.1,t.2),fun t => (t.1.2,t.2)}
      let D : Finset (Y → ℝ) := F.image fun f t => dist (f t).1 (f t).2
      ∃ R ⊆ K, k^2*S.card^2 ≤ R.card ∧ K.card ≤ 2*R.card ∧ ∀ t ∈ R,
        (∀ f ∈ F, k^2 ≤ (R.filter fun u => f u = f t).card) ∧
        k^2 ≤ ((R.filter fun u => u.1.1 = t.1.1 ∧ u.2.1 = t.2.1).image fun u => u.1.2).card ∧
        (∀ g ∈ G, k ≤ (R.filter fun u => g u = g t).card) ∧
        ∀ d ∈ D, ∀ e ∈ D, k^4 ≤ (R.filter fun u => (d u,e u) = (d t,e t)).card) →
    S.card ≤ k * C * (distinctDistances S+1)

section Counting

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/Erdos89.erdos_89.R1.H2.R2.H2.R1.lean#L14-L46 (via LTS Wiki)
private theorem equal_fiber_energy {A B : Type} [DecidableEq B] (E : Finset A) (f : A → B) :
    E.card^2 ≤ (E.image f).card *
      ((E ×ˢ E).filter fun t => f t.1 = f t.2).card := by
  classical
  let D := E.image f
  let Q := (E ×ˢ E).filter fun t => f t.1 = f t.2
  let r := fun d : B => (E.filter fun e => f e = d).card
  have hsum : E.card = ∑ d ∈ D, r d := by
    exact Finset.card_eq_sum_card_image f E
  have hmap : (Q : Set (A × A)).MapsTo (fun t => f t.1) D := by
    intro t ht
    have ht' : t ∈ Q := ht
    exact Finset.mem_image_of_mem f (Finset.mem_product.mp (Finset.mem_filter.mp ht').1).1
  have hQsum := Finset.card_eq_sum_card_fiberwise hmap
  have hfiber (d : B) : (Q.filter fun t => f t.1 = d).card = r d ^ 2 := by
    have he : (Q.filter fun t => f t.1 = d) =
        (E.filter fun e => f e = d) ×ˢ (E.filter fun e => f e = d) := by
      ext t
      simp only [Q, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨⟨h1,h2⟩,heq⟩,hd⟩
        exact ⟨⟨h1,hd⟩,⟨h2,heq.symm.trans hd⟩⟩
      · rintro ⟨⟨h1,hd1⟩,⟨h2,hd2⟩⟩
        exact ⟨⟨⟨h1,h2⟩,hd1.trans hd2.symm⟩,hd1⟩
    rw [he, Finset.card_product, pow_two]
  have hsq : Q.card = ∑ d ∈ D, r d ^ 2 := by
    calc
      _ = ∑ d ∈ D, (Q.filter fun t => f t.1 = d).card := hQsum
      _ = _ := Finset.sum_congr rfl fun d _ => hfiber d
  have hc := Finset.sum_mul_sq_le_sq_mul_sq D (fun _ => (1 : ℕ)) r
  change E.card^2 ≤ D.card * Q.card
  rw [hsum, hsq]
  simpa using hc

/-- Separate the identical pairs before encoding the other collisions. -/
private theorem collisions {X Y Z : Type} [DecidableEq Y] (A : Finset X) (f : X → Y) (W : Finset Z)
    (g : X → X → Z) (h : Z → X × X)
    (encode : ∀ a ∈ A, ∀ b ∈ A, f a = f b → a ≠ b →
      g a b ∈ W ∧ h (g a b) = (a,b)) :
    A.card^2 ≤ (A.image f).card * (A.card + W.card) := by
  let Q := (A ×ˢ A).filter fun t => f t.1 = f t.2
  refine (equal_fiber_energy A f).trans (Nat.mul_le_mul_left _ ?_)
  change Q.card ≤ _
  rw [← card_filter_add_card_filter_not (s := Q) (fun t => t.1 = t.2)]
  apply Nat.add_le_add
  · apply card_le_card_of_injOn Prod.fst
    · intro t ht
      exact (mem_product.mp (mem_filter.mp (mem_filter.mp ht).1).1).1
    · rintro ⟨a,b⟩ hu ⟨c,d⟩ hv he
      exact Prod.ext he ((mem_filter.mp hu).2.symm.trans (he.trans (mem_filter.mp hv).2))
  · have aux (t : X × X) (ht : t ∈ Q.filter fun t => ¬ t.1 = t.2) :
        g t.1 t.2 ∈ W ∧ h (g t.1 t.2) = t := by
      obtain ⟨htQ, hne⟩ := mem_filter.mp ht
      obtain ⟨hp, he⟩ := mem_filter.mp htQ
      exact encode _ (mem_product.mp hp).1 _ (mem_product.mp hp).2 he hne
    refine card_le_card_of_injOn (fun t => g t.1 t.2) (fun t ht => (aux t ht).1) ?_
    intro u hu v hv e
    exact (aux u hu).2.symm.trans ((congrArg h e).trans (aux v hv).2)

/-- The first step is purely combinatorial. -/
theorem count_kites : H1 := by
  intro X Y instX instY S A hA c T K
  constructor
  · let f := fun a : X × X => (a.1,c a)
    have hsub : A.image f ⊆ S ×ˢ A.image c := by
      apply image_subset_iff.mpr
      intro a ha
      exact mem_product.mpr ⟨(mem_offDiag.mp (hA ha)).1, mem_image_of_mem c ha⟩
    have hc := card_le_card hsub
    rw [card_product] at hc
    refine le_trans ?_ (Nat.mul_le_mul_right _ hc)
    refine collisions A f T (fun a b => (a.1,a.2,b.2))
      (fun t => ((t.1,t.2.1),(t.1,t.2.2))) ?_
    rintro ⟨p,x⟩ hx ⟨q,y⟩ hy he hd
    have hp : p = q := congrArg Prod.fst he
    subst q
    have hx' := mem_offDiag.mp (hA hx)
    have hy' := mem_offDiag.mp (hA hy)
    exact ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hx'.1, mem_offDiag.mpr
      ⟨hx'.2.1,hy'.2.1,fun e => hd (Prod.ext rfl e)⟩⟩,hx,hy,congrArg Prod.snd he⟩,rfl⟩
  · have hsub : T.image Prod.snd ⊆ S.offDiag := by
      apply image_subset_iff.mpr
      exact fun _ ht => (mem_product.mp (mem_filter.mp ht).1).2
    have hc : (T.image Prod.snd).card ≤ S.card^2 := by
      apply (card_le_card hsub).trans
      rw [offDiag_card,pow_two]
      exact Nat.sub_le ..
    refine le_trans ?_ (Nat.mul_le_mul_right _ hc)
    refine collisions T Prod.snd K (fun a b => ((a.1,b.1),a.2))
      (fun t => ((t.1.1,t.2),(t.1.2,t.2))) ?_
    rintro ⟨p,e⟩ hp ⟨q,e'⟩ hq (h : e = e') hd
    subst e'
    have hp' := mem_product.mp (mem_filter.mp hp).1
    have hq' := mem_product.mp (mem_filter.mp hq).1
    exact ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_offDiag.mpr
      ⟨hp'.1,hq'.1,fun e => hd (Prod.ext e rfl)⟩,hp'.2⟩,hp,hq⟩,rfl⟩

end Counting

section Pruning

variable {α β γ δ : Type} [DecidableEq β] [DecidableEq γ] [DecidableEq δ]

/-- Maximize the number retained less the cost of the occupied fibers. -/
private theorem optimal_subset (K : Finset α) (cost : Finset α → ℕ) :
    ∃ R ⊆ K, K.card + cost R ≤ R.card + cost K ∧
      ∀ U ⊆ R, U.card + cost R ≤ R.card + cost U := by
  obtain ⟨R,hR,hm⟩ := exists_max_image K.powerset
    (fun U => (U.card : ℤ) - cost U) ⟨K,mem_powerset_self K⟩
  have hr := mem_powerset.mp hR
  refine ⟨R,hr,?_,?_⟩
  · have := hm K (mem_powerset_self K)
    omega
  · intro U hU
    have := hm U (mem_powerset.mpr (hU.trans hr))
    omega

private theorem cost_mono (F : Finset (α → β)) (w : ℕ) {U R : Finset α} (hu : U ⊆ R) :
    (∑ f ∈ F, w * (U.image f).card) ≤ ∑ f ∈ F, w * (R.image f).card :=
  sum_le_sum fun f _ => Nat.mul_le_mul_left _ (card_le_card (image_mono f hu))

/-- Deleting an occupied fiber saves at least its weight. -/
private theorem fiber_min (R : Finset α) (F : Finset (α → β)) (w : ℕ)
    (opt : ∀ U ⊆ R, U.card + (∑ f ∈ F, w * (R.image f).card) ≤
      R.card + (∑ f ∈ F, w * (U.image f).card)) :
    ∀ x ∈ R, ∀ f ∈ F, w ≤ (R.filter fun y => f y = f x).card := by
  intro x hx f hf
  let U := R.filter fun y => ¬ f y = f x
  have hu : U ⊆ R := filter_subset ..
  have hi : U.image f ⊂ R.image f := by
    refine ⟨image_mono f hu,fun h => ?_⟩
    obtain ⟨y,hy,he⟩ := mem_image.mp (h (mem_image_of_mem f hx))
    exact (mem_filter.mp hy).2 he
  have h := opt U hu
  rw [← sum_erase_add _ _ hf, ← sum_erase_add F (fun g => w * (U.image g).card) hf] at h
  have hsave := Nat.mul_le_mul_left w (show (U.image f).card + 1 ≤ (R.image f).card from
    card_lt_card hi)
  rw [Nat.mul_add,Nat.mul_one] at hsave
  have hrest := cost_mono (F.erase f) w hu
  have hc : (R.filter fun y => f y = f x).card + U.card = R.card :=
    card_filter_add_card_filter_not _
  omega

private theorem cost_cap (K : Finset α) (F : Finset (α → β)) (w m : ℕ)
    (h : ∀ f ∈ F, (K.image f).card ≤ m) :
    (∑ f ∈ F, w * (K.image f).card) ≤ F.card * (w*m) := by
  calc
    _ ≤ ∑ _f ∈ F, w*m := sum_le_sum fun f hf => Nat.mul_le_mul_left _ (h f hf)
    _ = _ := by simp

/-- Prune three families at different thresholds in a single optimization.
Successive pruning could undo the earlier minimum-degree bounds. -/
private theorem prune (K : Finset α) (F : Finset (α → β)) (G : Finset (α → γ))
    (H : Finset (α → δ)) (a b c m n l : ℕ)
    (hf : ∀ f ∈ F, (K.image f).card ≤ m)
    (hg : ∀ g ∈ G, (K.image g).card ≤ n)
    (hh : ∀ h ∈ H, (K.image h).card ≤ l) :
    ∃ R ⊆ K, K.card ≤ R.card + F.card*(a*m) + G.card*(b*n) + H.card*(c*l) ∧
      (∀ x ∈ R, ∀ f ∈ F, a ≤ (R.filter fun y => f y = f x).card) ∧
      (∀ x ∈ R, ∀ g ∈ G, b ≤ (R.filter fun y => g y = g x).card) ∧
      (∀ x ∈ R, ∀ h ∈ H, c ≤ (R.filter fun y => h y = h x).card) := by
  obtain ⟨R,hr,hcard,ho⟩ := optimal_subset K (fun U =>
    (∑ f ∈ F, a * (U.image f).card) + (∑ g ∈ G, b * (U.image g).card) +
    (∑ h ∈ H, c * (U.image h).card))
  refine ⟨R,hr,?_,fiber_min R F a ?_,fiber_min R G b ?_,fiber_min R H c ?_⟩
  · have := cost_cap K F a m hf
    have := cost_cap K G b n hg
    have := cost_cap K H c l hh
    omega
  all_goals
    intro U hu
    have := ho U hu
    have := cost_mono F a hu
    have := cost_mono G b hu
    have := cost_mono H c hu
    omega

end Pruning

/-- The two Cauchy bounds pay for all the pruning. The six edge lengths
give at most 36 ordered pairs of length functions. -/
private theorem budget (n k d a t b r : ℕ) (hk : 0 < k)
    (hn : k*1024*(d+1) < n) (ha : n^2 ≤ 4*a) (ha' : a ≤ n^2)
    (h₁ : a^2 ≤ n*d*(a+t)) (h₂ : t^2 ≤ n^2*(t+b))
    (hr : b ≤ r + 6*(k^2*n^2) + 2*(k*t) + 36*(k^4*(d+1)^2)) :
    k^2*n^2 ≤ r ∧ b ≤ 2*r := by
  have hn' : 0 < n := Nat.zero_lt_of_lt hn
  have hlarge : 64*k*n^2 < a+t := by
    by_contra! h
    have hu : n^4 < n^4 := by
      calc
        n^4 = (n^2)^2 := by ring
        _ ≤ (4*a)^2 := Nat.pow_le_pow_left ha 2
        _ = 16*a^2 := by ring
        _ ≤ 16*(n*d*(a+t)) := Nat.mul_le_mul_left _ h₁
        _ ≤ 16*(n*(d+1)*(64*k*n^2)) := Nat.mul_le_mul_left _
          (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_succ d)) h)
        _ = k*1024*(d+1)*n^3 := by ring
        _ < n*n^3 := Nat.mul_lt_mul_of_pos_right hn (by positivity)
        _ = n^4 := by ring
    exact (lt_irrefl _ hu)
  have ht : 63*k*n^2 ≤ t := by
    have ha'' : a ≤ k*n^2 := ha'.trans (Nat.le_mul_of_pos_left _ hk)
    rw [mul_assoc] at hlarge ⊢
    omega
  have hb : 63*(k*t) ≤ t+b := by
    apply le_of_mul_le_mul_left _ (show 0 < n^2 by positivity)
    calc
      _ = 63*k*n^2*t := by ring
      _ ≤ t*t := Nat.mul_le_mul_right _ ht
      _ = t^2 := (pow_two _).symm
      _ ≤ _ := h₂
  have hmass : 63*(k^2*n^2) ≤ k*t := by
    rw [show 63*(k^2*n^2) = k*(63*k*n^2) by ring]
    exact Nat.mul_le_mul_left _ ht
  have hd : k*(d+1) ≤ n := le_trans
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by decide : 0 < 1024))) hn.le
  have hcost : k^4*(d+1)^2 ≤ k^2*n^2 := by
    rw [show k^4*(d+1)^2 = k^2*(k*(d+1))^2 by ring]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd 2)
  have hkt : t ≤ k*t := Nat.le_mul_of_pos_left _ hk
  omega

private theorem add_projection {α : Type} [DecidableEq α] {a : α} {s : Finset α} {n : ℕ}
    (h : s.card ≤ n) : (insert a s).card ≤ n+1 :=
  (card_insert_le a s).trans (Nat.add_le_add h le_rfl)

/-- For distinct pins p,q, the reflection of x in their line is uniquely
determined as the other intersection of the two distance circles. -/
private theorem fourth_unique {X : Type} [MetricSpace X] (v : X → ℝ²)
    (hv : Isometry v) (p q x y z : X) (hpq : p ≠ q) (hxy : x ≠ y) (hxz : x ≠ z)
    (hpy : dist p x = dist p y) (hqy : dist q x = dist q y)
    (hpz : dist p x = dist p z) (hqz : dist q x = dist q z) : y = z := by
  have inv (a b c : X) (h : dist a b = dist a c) :
      dist (v c) (v a) = dist (v b) (v a) := by
    rw [hv.dist_eq,hv.dist_eq,dist_comm c,dist_comm b,h]
  have hdim : Module.finrank ℝ ℝ² = 2 := finrank_euclideanSpace_fin
  rcases eq_of_dist_eq_of_dist_eq_of_finrank_eq_two hdim (hv.injective.ne hpq)
      (hv.injective.ne hxy) rfl (inv p x y hpy) (inv p x z hpz)
      rfl (inv q x y hqy) (inv q x z hqz) with he|he
  · exact (hxz (hv.injective he.symm)).elim
  · exact hv.injective he.symm

set_option maxHeartbeats 1600000 in
/-- Every sufficiently dense directed subgraph has a large family of kites
which is simultaneously rich for vertices, triples and pairs of lengths. -/
theorem rich_kites (count : H1) {X : Type} [MetricSpace X] [DecidableEq X]
    (S : Finset X) (k : ℕ) (hk : 0 < k) (hn : k*1024*(distinctDistances S+1) < S.card)
    (v : X → ℝ²) (hv : Isometry v) :
    let E := S.offDiag
    ∀ A ⊆ E, S.card^2 ≤ 4*A.card →
      let Y := (X × X) × (X × X)
      let T := (S ×ˢ E).filter fun t =>
        (t.1,t.2.1) ∈ A ∧ (t.1,t.2.2) ∈ A ∧ dist t.1 t.2.1 = dist t.1 t.2.2
      let K := (E ×ˢ E).filter fun t => (t.1.1,t.2) ∈ T ∧ (t.1.2,t.2) ∈ T
      let F : Finset (Y → X × X) := {Prod.fst,Prod.snd,fun t => (t.1.1,t.2.1),
        fun t => (t.1.1,t.2.2),fun t => (t.1.2,t.2.1),fun t => (t.1.2,t.2.2)}
      let G : Finset (Y → X × X × X) := {fun t => (t.1.1,t.2),fun t => (t.1.2,t.2)}
      let D : Finset (Y → ℝ) := F.image fun f t => dist (f t).1 (f t).2
      ∃ R ⊆ K, k^2*S.card^2 ≤ R.card ∧ K.card ≤ 2*R.card ∧ ∀ t ∈ R,
        (∀ f ∈ F, k^2 ≤ (R.filter fun u => f u = f t).card) ∧
        k^2 ≤ ((R.filter fun u => u.1.1 = t.1.1 ∧ u.2.1 = t.2.1).image fun u => u.1.2).card ∧
        (∀ g ∈ G, k ≤ (R.filter fun u => g u = g t).card) ∧
        ∀ d ∈ D, ∀ e ∈ D, k^4 ≤ (R.filter fun u => (d u,e u) = (d t,e t)).card := by
  intro E A hA ha Y T K F G D
  let H : Finset (Y → ℝ × ℝ) :=
    (D ×ˢ D).image fun de t => (de.1 t,de.2 t)
  have he : E.card ≤ S.card^2 := by
    rw [show E = S.offDiag from rfl,offDiag_card,pow_two]
    exact Nat.sub_le ..
  have hF : F.card ≤ 6 := by
    unfold F
    iterate 5 apply add_projection
    simp
  have hG : G.card ≤ 2 := by
    unfold G
    exact (card_insert_le _ _).trans (by simp)
  have hH : H.card ≤ 36 := by
    have hD : D.card ≤ 6 := card_image_le.trans hF
    calc
      _ ≤ (D ×ˢ D).card := card_image_le
      _ = D.card*D.card := card_product ..
      _ ≤ 6*6 := Nat.mul_le_mul hD hD
  have edge (f : Y → X × X) (hf : f ∈ F) (t : Y) (ht : t ∈ K) : f t ∈ E := by
    obtain ⟨hp,hq⟩ := mem_filter.mp ht
    obtain ⟨hp₁,hp₂⟩ := mem_product.mp hp
    obtain ⟨h₁,h₂,_⟩ := (mem_filter.mp hq.1).2
    obtain ⟨h₃,h₄,_⟩ := (mem_filter.mp hq.2).2
    simp only [F,mem_insert,mem_singleton] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl
    · exact hp₁
    · exact hp₂
    · exact hA h₁
    · exact hA h₂
    · exact hA h₃
    · exact hA h₄
  have hf : ∀ f ∈ F, (K.image f).card ≤ S.card^2 :=
    fun f h => (card_le_card (image_subset_iff.mpr (edge f h))).trans he
  have hg : ∀ g ∈ G, (K.image g).card ≤ T.card := by
    intro g h
    apply card_le_card
    apply image_subset_iff.mpr
    intro t ht
    simp only [G,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · exact (mem_filter.mp ht).2.1
    · exact (mem_filter.mp ht).2.2
  have hd (d : Y → ℝ) (h : d ∈ D) (t : Y) (ht : t ∈ K) : d t ∈ distanceSet S := by
    obtain ⟨f,hf,rfl⟩ := mem_image.mp h
    exact mem_image_of_mem (fun e : X × X => dist e.1 e.2) (edge f hf t ht)
  have hh : ∀ h ∈ H, (K.image h).card ≤ (distinctDistances S+1)^2 := by
    intro h hmem
    obtain ⟨⟨d,e⟩,hp,rfl⟩ := mem_image.mp hmem
    obtain ⟨hd',he'⟩ := mem_product.mp hp
    refine le_trans (b := (distanceSet S ×ˢ distanceSet S).card) ?_ ?_
    · apply card_le_card
      exact image_subset_iff.mpr fun t ht => mem_product.mpr ⟨hd d hd' t ht,hd e he' t ht⟩
    · rw [card_product,← pow_two]
      exact Nat.pow_le_pow_left (Nat.le_succ (distinctDistances S)) 2
  obtain ⟨R,hr,hloss,hf',hg',hh'⟩ := prune K F G H (k^2) k (k^4) _ _ _ hf hg hh
  have hb : K.card ≤ R.card + 6*(k^2*S.card^2) + 2*(k*T.card) +
      36*(k^4*(distinctDistances S+1)^2) :=
    hloss.trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl
      (Nat.mul_le_mul_right _ hF)) (Nat.mul_le_mul_right _ hG)) (Nat.mul_le_mul_right _ hH))
  let c := fun e : X × X => dist e.1 e.2
  have hc : (A.image c).card ≤ distinctDistances S := card_le_card (image_mono c hA)
  obtain ⟨h₁,h₂⟩ := count X ℝ S A hA c
  have ht : A.card^2 ≤ S.card*distinctDistances S*(A.card+T.card) :=
    h₁.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hc))
  obtain ⟨hm,half⟩ := budget S.card k (distinctDistances S) A.card T.card K.card R.card
    hk hn ha ((card_le_card hA).trans he) ht h₂ hb
  refine ⟨R,hr,hm,half,fun t ht => ⟨hf' t ht,?_,hg' t ht,?_⟩⟩
  · let L := fun u : Y => (u.1.1,u.2.1)
    have hL : L ∈ F := by simp [L,F]
    refine le_trans (hf' t ht L hL) ?_
    apply card_le_card_of_injOn (fun u : Y => u.1.2)
    · intro u hu
      exact mem_image_of_mem _ (mem_filter.mpr ⟨(mem_filter.mp hu).1,
        Prod.mk.inj (mem_filter.mp hu).2⟩)
    · rintro ⟨⟨p,q⟩,x,y⟩ hu ⟨⟨p',q'⟩,x',z⟩ hvv (eq : q = q')
      obtain ⟨hu',eu⟩ := mem_filter.mp hu
      obtain ⟨hv',ev⟩ := mem_filter.mp hvv
      have ex : (p,x) = (p',x') := eu.trans ev.symm
      obtain ⟨ep,ex'⟩ := Prod.mk.inj ex
      subst p' q' x'
      obtain ⟨hxy,hp,hq⟩ := mem_filter.mp (hr hu')
      obtain ⟨hxz,hp',hq'⟩ := mem_filter.mp (hr hv')
      have hyz : y = z := fourth_unique v hv p q x y z
        (mem_offDiag.mp (mem_product.mp hxy).1).2.2
        (mem_offDiag.mp (mem_product.mp hxy).2).2.2
        (mem_offDiag.mp (mem_product.mp hxz).2).2.2
        (mem_filter.mp hp).2.2.2 (mem_filter.mp hq).2.2.2
        (mem_filter.mp hp').2.2.2 (mem_filter.mp hq').2.2.2
      subst z
      rfl
  intro d h₁ e h₂
  exact hh' t ht (fun u => (d u,e u))
    (mem_image.mpr ⟨(d,e),mem_product.mpr ⟨h₁,h₂⟩,rfl⟩)

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_Erdos89_erdos_89_R1_H2_R2_H2_R1.H2 := by
  rintro count ⟨C,hC⟩
  refine ⟨max C 1024,?_⟩
  intro S k hk hs hm hp z E Q a b m M j J hj ha
  by_cases hn : k*1024*(distinctDistances S+1) < S.card
  · refine le_trans (hC S k hk hs hm hp hj ha ?_)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (le_max_left ..)))
    -- Compare the individual filters after specializing the metric space.
    -- Their decidability instances need not agree by definition.
    intro A hA hsize T K F G D
    obtain ⟨R,hR,hmass,hhalf,hfib⟩ :=
      rich_kites count S k hk hn Subtype.val (by intro x y; rfl) A hA hsize
    refine ⟨R,?_,hmass,?_,?_⟩
    · simpa only [K,T,subset_iff,mem_filter,mem_product] using hR
    · unfold K T
      convert! hhalf using 1
      congr! 20
    · intro t ht
      obtain ⟨hf,hr,hg,hd⟩ := hfib t ht
      refine ⟨?_,?_,?_,?_⟩
      · intro f h
        convert! hf f h using 1
      · convert! hr using 1
      · intro g h
        convert! hg g h using 1
        congr! 20
      · intro d hd' e he'
        convert! hd d hd' e he' using 1
  · exact (le_of_not_gt hn).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (le_max_right ..)))

end OMA.R_Erdos89_erdos_89_R1_H2_R2_H2_R1_H2_R1
