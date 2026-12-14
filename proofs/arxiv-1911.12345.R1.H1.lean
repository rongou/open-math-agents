import OMAReductions.R_arxiv_1911_12345_R1

-- Credit: @longvvy
/-!
Necessity in Ohsugi, Shibata and Tsuchiya, arXiv:1911.12345,
Proposition 1.6 and Theorem 1.7. We use the six stable sets from their
stretcher argument. An evaluation at zeros and ones detects both obstructions
directly in the ambient graph.
-/

open SimpleGraph MvPolynomial OMA.S_arxiv_1911_12345
open scoped Classical

namespace Necessity

variable {V W I : Type} [Fintype W]
  {G : SimpleGraph V} {H : SimpleGraph W} {K : Type} [Field K]

private noncomputable def expo (a : StableSet G) : Option V →₀ ℕ :=
  Finsupp.single none 1 + ∑ v ∈ a.val, Finsupp.single (some v) 1

private lemma expo_at (a : StableSet G) (v : V) :
    expo a (some v) = if v ∈ a.val then 1 else 0 := by
  simp [expo, Finsupp.single_apply, eq_comm]

private lemma toric_X (a : StableSet G) :
    toricMap K G (X a) = monomial (expo a) 1 := by
  rw [toricMap, aeval_X, expo]
  change monomial (Finsupp.single none 1) (1 : K) *
    (∏ v ∈ a.val, monomial (Finsupp.single (some v) 1) (1 : K)) = _
  rw [← monomial_sum_one, monomial_mul, one_mul]

private def Independent (H : SimpleGraph W) (P : I → W → Prop) : Prop :=
  ∀ i x y, H.Adj x y → P i x → P i y → False

private noncomputable def liftSet (e : H ↪g G) {P : I → W → Prop}
    (h : Independent H P) (i : I) : StableSet G :=
  ⟨(Finset.univ.filter (P i)).image e, by
    intro u hu v hv huv hadj
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
    exact h i x y (e.map_rel_iff.mp hadj) (Finset.mem_filter.mp hx).2
      (Finset.mem_filter.mp hy).2⟩

private lemma lift_mem (e : H ↪g G) {P : I → W → Prop} (h : Independent H P)
    (i : I) (x : W) : e x ∈ (liftSet e h i).val ↔ P i x := by
  simp [liftSet, e.injective.eq_iff]

/-- A truth value constant along the edges across two sets is constant
on their symmetric difference. -/
private def Rigid (H : SimpleGraph W) (P : I → W → Prop) : Prop :=
  ∀ i j, i ≠ j → ∀ q : W → Prop,
    (∀ x y, H.Adj x y → P i x → P j y → (q x ↔ q y)) →
    ∃ b : Prop, ∀ x, (P i x ↔ ¬ P j x) → (q x ↔ b)

private lemma rigid_pair (e : H ↪g G) {P : I → W → Prop}
    (h : Independent H P) (hr : Rigid H P) (i j : I) (c d : StableSet G)
    (he : expo (liftSet e h i) + expo (liftSet e h j) = expo c + expo d) :
    (c = liftSet e h i ∧ d = liftSet e h j) ∨
    (c = liftSet e h j ∧ d = liftSet e h i) := by
  have count (v : V) := DFunLike.congr_fun he (some v)
  simp only [Finsupp.add_apply, expo_at] at count
  have atx (x : W) := count (e x)
  simp only [lift_mem] at atx
  let q := fun x => (e x ∈ c.val ↔ P i x)
  have align : ∃ b : Prop, ∀ x, (P i x ↔ ¬ P j x) → (q x ↔ b) := by
    by_cases hij : i = j
    · subst j
      exact ⟨True, fun x hx => by tauto⟩
    apply hr i j hij q
    intro x y hxy hx hy
    have nx : ¬ P j x := fun h' => h j x y hxy h' hy
    have ny : ¬ P i y := h i x y hxy hx
    have edge := e.map_rel_iff.mpr hxy
    have nc : e x ∈ c.val → e y ∈ c.val → False :=
      fun a b => c.property a b edge.ne edge
    have nd : e x ∈ d.val → e y ∈ d.val → False :=
      fun a b => d.property a b edge.ne edge
    have hs := atx x
    have ht := atx y
    simp only [hx, hy, nx, ny, if_true, if_false] at hs ht
    have cx : e x ∈ c.val ∨ e x ∈ d.val := by
      by_contra! hn
      simp [hn.1, hn.2] at hs
    have cy : e y ∈ c.val ∨ e y ∈ d.val := by
      by_contra! hn
      simp [hn.1, hn.2] at ht
    unfold q
    tauto
  obtain ⟨b, hb⟩ := align
  have swap (v : V) :
      (v ∈ c.val ↔ if b then v ∈ (liftSet e h i).val else v ∈ (liftSet e h j).val) ∧
      (v ∈ d.val ↔ if b then v ∈ (liftSet e h j).val else v ∈ (liftSet e h i).val) := by
    have hv := count v
    have ha : (v ∈ (liftSet e h i).val ↔ v ∈ (liftSet e h j).val) ∨
        ((v ∈ c.val ↔ v ∈ (liftSet e h i).val) ↔ b) := by
      by_cases hv' : ∃ x, e x = v
      · obtain ⟨x, rfl⟩ := hv'
        simp only [lift_mem]
        by_cases h' : P i x ↔ P j x
        · exact .inl h'
        · exact .inr (hb x (by tauto))
      · left
        simp [liftSet, show ∀ x, e x ≠ v from not_exists.mp hv']
    split_ifs at hv ⊢ <;> first | omega | tauto
  by_cases h' : b
  · left
    constructor <;> apply Subtype.ext <;> ext v
    · simpa [h'] using (swap v).1
    · simpa [h'] using (swap v).2
  · right
    constructor <;> apply Subtype.ext <;> ext v
    · simpa [h'] using (swap v).1
    · simpa [h'] using (swap v).2

private theorem obstruction [Fintype I] (e : H ↪g G)
    (hg : IsGeneratedByQuadraticBinomials (toricIdeal K G))
    {P T : I → W → Prop} (hp : Independent H P) (ht : Independent H T)
    (hr : Rigid H P)
    (counts : ∀ x, (∑ i, if P i x then 1 else 0 : ℕ) = ∑ i, if T i x then 1 else 0)
    (diff : ∃ j, ∀ i, ¬ ∀ x, T j x ↔ P i x) : False := by
  let a := liftSet e hp
  let b := liftSet e ht
  let f : StableSet G → K := fun c => if c ∈ Set.range a then 1 else 0
  have fa (i : I) : f (a i) = 1 := if_pos ⟨i, rfl⟩
  have pair (u v c d : StableSet G) (h : expo u + expo v = expo c + expo d)
      (hu : u ∈ Set.range a) (hv : v ∈ Set.range a) : f c * f d = 1 := by
    obtain ⟨i, rfl⟩ := hu
    obtain ⟨j, rfl⟩ := hv
    rcases rigid_pair e hp hr i j c d h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      change f (a _) * f (a _) = 1 <;> rw [fa, fa, one_mul]
  have kill : toricIdeal K G ≤ RingHom.ker (aeval f) := by
    rw [show toricIdeal K G = _ from hg]
    apply Ideal.span_le.mpr
    rintro _ ⟨hm, u, v, c, d, rfl⟩
    rw [toricIdeal, RingHom.mem_ker, map_sub, sub_eq_zero, map_mul, map_mul,
      toric_X, toric_X, toric_X, toric_X, monomial_mul, monomial_mul, one_mul,
      monomial_left_inj one_ne_zero] at hm
    apply RingHom.mem_ker.mpr
    rw [map_sub, sub_eq_zero, map_mul, map_mul]
    simp only [aeval_X]
    by_cases huv : u ∈ Set.range a ∧ v ∈ Set.range a
    · rw [pair u v c d hm huv.1 huv.2]
      simp only [f, if_pos huv.1, if_pos huv.2, one_mul]
    by_cases hcd : c ∈ Set.range a ∧ d ∈ Set.range a
    · rw [pair c d u v hm.symm hcd.1 hcd.2]
      simp only [f, if_pos hcd.1, if_pos hcd.2, one_mul]
    have van (x y : StableSet G) (hn : ¬(x ∈ Set.range a ∧ y ∈ Set.range a)) :
        f x * f y = 0 := by
      rcases not_and_or.mp hn with hx|hy
      · simp only [f, if_neg hx, zero_mul]
      · simp only [f, if_neg hy, mul_zero]
    rw [van u v huv, van c d hcd]
  have ex : ∑ i, expo (a i) = ∑ i, expo (b i) := by
    ext v
    cases v with
    | none => simp [expo]
    | some v =>
      simp only [Finsupp.finsetSum_apply, expo_at]
      by_cases hx : ∃ x, e x = v
      · obtain ⟨x, rfl⟩ := hx
        simp only [a, b, lift_mem]
        exact counts x
      · simp [a, b, liftSet, show ∀ x, e x ≠ v from not_exists.mp hx]
  have hk : (∏ i, X (a i)) - (∏ i, X (b i)) ∈ toricIdeal K G := by
    rw [toricIdeal, RingHom.mem_ker, map_sub, sub_eq_zero, map_prod, map_prod]
    simp only [toric_X, ← monomial_sum_one, ex]
  obtain ⟨j,hj⟩ := diff
  have zero : f (b j) = 0 := by
    apply if_neg
    rintro ⟨i,hi⟩
    apply hj i
    intro x
    rw [← lift_mem e ht, ← lift_mem e hp]
    change e x ∈ (b j).val ↔ e x ∈ (a i).val
    rw [hi]
  have bad := RingHom.mem_ker.mp (kill hk)
  rw [map_sub, sub_eq_zero, map_prod, map_prod] at bad
  simp only [aeval_X, fa, Finset.prod_const_one,
    Finset.prod_eq_zero (f := fun i => f (b i)) (Finset.mem_univ j) zero] at bad
  exact one_ne_zero bad

/-- On a perfect induced subgraph, a largest clique supplies enough
colors to partition all the vertices into independent sets. -/
private lemma perfect_bound [Fintype V] (h : IsPerfectGraph G) (e : H ↪g G) :
    Fintype.card W ≤ H.cliqueNum * H.indepNum := by
  let J := G.induce (Set.range e)
  let iso : H ≃g J := e.isoInduceRange
  have hc : H.chromaticNumber = (J.cliqueNum : ℕ∞) :=
    (chromaticNumber_congr iso).trans (h _)
  have hc' := colorable_of_chromaticNumber_ne_top
    (show H.chromaticNumber ≠ ⊤ by simp [hc])
  rw [hc, ENat.toNat_natCast] at hc'
  obtain ⟨c⟩ := hc'
  have hle : J.cliqueNum ≤ H.cliqueNum := by
    obtain ⟨s, hs⟩ := J.exists_isNClique_cliqueNum
    have hm : H.IsClique (s.image iso.symm : Finset W) := by
      intro x hx y hy hxy
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
      exact iso.symm.map_rel_iff.mpr (hs.isClique hu hv (fun he => hxy (congrArg _ he)))
    simpa [Finset.card_image_of_injective _ iso.symm.injective, hs.card_eq] using
      hm.card_le_cliqueNum
  calc
    Fintype.card W = ∑ b : Fin J.cliqueNum, (Finset.univ.filter (fun x => c x = b)).card :=
      (Finset.card_univ).symm.trans (Finset.card_eq_sum_card_fiberwise (f := c)
        (fun x _ => Finset.mem_univ _))
    _ ≤ ∑ _b : Fin J.cliqueNum, H.indepNum := by
      apply Finset.sum_le_sum
      intro b _
      apply IsIndepSet.card_le_indepNum
      intro x hx y hy _ hxy
      exact c.valid hxy ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
    _ ≤ H.cliqueNum * H.indepNum := by
      simpa using Nat.mul_le_mul_right H.indepNum hle

private lemma cyc {n : ℕ} (hn : 5 ≤ n) (x y : Fin n) :
    (cycleGraph n).Adj x y ↔ x.val + 1 = y.val ∨ y.val + 1 = x.val ∨
      (x.val = 0 ∧ y.val + 1 = n) ∨ (y.val = 0 ∧ x.val + 1 = n) := by
  have aux (a b : Fin n) : (a - b).val = 1 ↔
      b.val + 1 = a.val ∨ (a.val = 0 ∧ b.val + 1 = n) := by
    rw [Fin.val_sub]
    by_cases h : a.val < b.val
    · rw [Nat.mod_eq_of_lt (by omega : n - b.val + a.val < n)]
      omega
    · rw [Nat.mod_eq_sub_mod (by omega : n ≤ n - b.val + a.val),
        Nat.mod_eq_of_lt (by omega : n - b.val + a.val - n < n)]
      omega
  rw [cycleGraph_adj', aux, aux]
  tauto

private lemma cycle_bound {n : ℕ} (hn : 5 ≤ n) (ho : Odd n) :
    (cycleGraph n).cliqueNum * (cycleGraph n).indepNum < n := by
  obtain ⟨s,hs⟩ := (cycleGraph n).exists_isNClique_cliqueNum
  obtain ⟨t,ht⟩ := (cycleGraph n).exists_isNIndepSet_indepNum
  have hsmall : s.card ≤ 2 := by
    by_contra! h
    obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := Finset.two_lt_card.mp h
    have a := (cyc hn x y).mp (hs.isClique hx hy hxy)
    have b := (cyc hn x z).mp (hs.isClique hx hz hxz)
    have c := (cyc hn y z).mp (hs.isClique hy hz hyz)
    omega
  let : NeZero n := ⟨by omega⟩
  have dis : Disjoint t (t.image (fun x => x + 1)) := by
    rw [Finset.disjoint_left]
    intro x hx h
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
    have ha : (cycleGraph n).Adj (y+1) y := by
      rw [cycleGraph_adj', add_sub_cancel_left, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n)]
      exact .inl rfl
    exact ht.isIndepSet hx hy ha.ne ha
  have bd := Finset.card_le_univ (t ∪ t.image (fun x => x + 1))
  rw [Finset.card_union_of_disjoint dis, Finset.card_image_of_injective _
    (fun _ _ eq => add_right_cancel eq), Fintype.card_fin] at bd
  rw [← hs.card_eq, ← ht.card_eq]
  obtain ⟨k,hk⟩ := ho
  exact (Nat.mul_le_mul_right _ hsmall).trans_lt (by omega)

private lemma singleton_count [Fintype I] (P : I → Prop)
    (a : I) (h : ∀ i, P i ↔ i = a) : (∑ i, if P i then 1 else 0 : ℕ) = 1 := by
  rw [Finset.sum_eq_single a]
  · exact if_pos ((h a).2 rfl)
  · exact fun b _ hb => if_neg (mt (h b).1 hb)
  · simp

/-- The two alternating matchings of an even cycle give the same
monomial after applying the toric map of its complement. -/
private lemma no_even_anti (hg : IsGeneratedByQuadraticBinomials (toricIdeal K G))
    (m : ℕ) (hn : 5 ≤ 2*m) (e : (cycleGraph (2*m))ᶜ ↪g G) : False := by
  let L : Fin m → Fin (2*m) := fun i => ⟨2*i.val, by omega⟩
  let R : Fin m → Fin (2*m) := fun i => ⟨2*i.val+1, by omega⟩
  let f : Fin (2*m) → Fin m := fun x => ⟨x.val / 2, by omega⟩
  let g : Fin (2*m) → Fin m := fun x =>
    ⟨if x.val + 1 = 2*m then 0 else (x.val+1)/2, by split <;> omega⟩
  let P := fun i x => f x = i
  let T := fun i x => g x = i
  have hp : Independent (cycleGraph (2*m))ᶜ P := by
    intro i x y h hx hy
    obtain ⟨hne,hd⟩ := ((cycleGraph (2*m)).compl_adj _ _).mp h
    apply hd
    rw [cyc hn]
    have eq := congrArg Fin.val (Eq.trans hx (Eq.symm hy))
    dsimp [f] at eq
    omega
  have ht : Independent (cycleGraph (2*m))ᶜ T := by
    intro i x y h hx hy
    obtain ⟨hne,hd⟩ := ((cycleGraph (2*m)).compl_adj _ _).mp h
    apply hd
    rw [cyc hn]
    have eq := congrArg Fin.val (Eq.trans hx (Eq.symm hy))
    dsimp [g] at eq
    split_ifs at eq <;> omega
  apply obstruction e hg hp ht
  · intro i j hij q step
    have l (k) : P k (L k) := Fin.ext (by dsimp [f,L]; omega)
    have r (k) : P k (R k) := Fin.ext (by dsimp [f,R]; omega)
    have a : q (L i) ↔ q (L j) := by
      refine step _ _ ?_ (l i) (l j)
      rw [compl_adj, cyc hn]
      simp only [L, ne_eq, Fin.ext_iff]
      omega
    have b : q (R i) ↔ q (R j) := by
      refine step _ _ ?_ (r i) (r j)
      rw [compl_adj, cyc hn]
      simp only [R, ne_eq, Fin.ext_iff]
      omega
    have c : q (L i) ↔ q (R i) := by
      by_cases h : (cycleGraph (2*m))ᶜ.Adj (L i) (R j)
      · exact (step _ _ h (l i) (r j)).trans b.symm
      · refine a.trans (step (R i) (L j) ?_ (r i) (l j)).symm
        rw [compl_adj, cyc hn] at h ⊢
        simp only [L, R, ne_eq, Fin.ext_iff] at h ⊢
        omega
    refine ⟨q (L i), ?_⟩
    intro x hx
    have mbr : f x = i ∨ f x = j := by change P i x ∨ P j x; tauto
    have cases4 : x = L i ∨ x = R i ∨ x = L j ∨ x = R j := by
      simp only [f, L, R, Fin.ext_iff] at mbr ⊢
      omega
    rcases cases4 with rfl|rfl|rfl|rfl
    · rfl
    · exact c.symm
    · exact a.symm
    · exact (c.trans b).symm
  · intro x
    exact (singleton_count (fun i => P i x) (f x) (fun _ => eq_comm)).trans
      (singleton_count (fun i => T i x) (g x) (fun _ => eq_comm)).symm
  · refine ⟨⟨0, by omega⟩, ?_⟩
    intro i h
    have h₀ := h ⟨0, by omega⟩
    have h₁ := h ⟨2*m-1, by omega⟩
    simp only [T, P, f, g, Fin.ext_iff] at h₀ h₁
    split_ifs at h₀ h₁ <;> omega

section Stretcher

variable {s t u : ℕ}

private abbrev ArmVertex (s t u : ℕ) := (Σ p : Fin 3, Fin (stretcherLen s t u p))

/-- Use alternate vertices of the selected arm and the opposite parity
on the two other arms, keeping just one of their terminal vertices. -/
private def arm (σ : Fin 3 → Fin 3) (i : Fin 3) (x : ArmVertex s t u) : Prop :=
  if x.2.val + 1 = stretcherLen s t u x.1 then x.1 = σ i
  else if x.2.val % 2 = 0 then x.1 = i else x.1 ≠ i

private lemma arms_independent (hlen : ∀ p, 2 ≤ stretcherLen s t u p ∧ stretcherLen s t u p % 2 = 0)
    (σ : Fin 3 → Fin 3) (hne : ∀ i, σ i ≠ i) :
    Independent (oddStretcher s t u) (arm σ) := by
  intro i x y h hx hy
  have next (a b : ArmVertex s t u) (ha : arm σ i a) (hb : arm σ i b)
      (hp : a.1 = b.1) (hk : a.2.val + 1 = b.2.val) : False := by
    have hl := hlen b.1
    have ha' : a.2.val + 1 ≠ stretcherLen s t u a.1 := by
      have := congrArg (stretcherLen s t u) hp
      omega
    rw [arm, if_neg ha'] at ha
    rw [arm] at hb
    have hn := hne i
    split_ifs at ha hb <;> omega
  have first (a : ArmVertex s t u) (ha : arm σ i a) (h₀ : a.2.val = 0) : a.1 = i := by
    have len := hlen a.1
    rw [arm, if_neg (by omega), if_pos (by omega)] at ha
    exact ha
  have last (a : ArmVertex s t u) (ha : arm σ i a) (h₁ : a.2.val + 1 = stretcherLen s t u a.1) : a.1 = σ i := by
    rwa [arm, if_pos h₁] at ha
  rw [oddStretcher, fromRel_adj] at h
  rcases h.2 with (⟨hp,hk⟩|⟨hp,ha,hb⟩|⟨hp,ha,hb⟩) | (⟨hp,hk⟩|⟨hp,ha,hb⟩|⟨hp,ha,hb⟩)
  · exact next x y hx hy hp hk
  · exact hp ((first x hx ha).trans (first y hy hb).symm)
  · exact hp ((last x hx ha).trans (last y hy hb).symm)
  · exact next y x hy hx hp hk
  · exact hp ((first y hy ha).trans (first x hx hb).symm)
  · exact hp ((last y hy ha).trans (last x hx hb).symm)

private def rot (i : Fin 3) := i + 1
private def back (i : Fin 3) := i + 2

set_option maxHeartbeats 800000 in
private lemma arms_rigid (hlen : ∀ p, 2 ≤ stretcherLen s t u p ∧ stretcherLen s t u p % 2 = 0) :
    Rigid (oddStretcher s t u) (arm rot) := by
  intro i j hij q step
  let P : Fin 3 → ArmVertex s t u → Prop := arm rot
  let active (x : ArmVertex s t u) := P i x ∨ P j x
  have hi : Independent (oddStretcher s t u) P := arms_independent hlen rot (by decide)
  have across (x y : ArmVertex s t u) (h : (oddStretcher s t u).Adj x y) (hx : active x) (hy : active y) :
      q x ↔ q y := by
    rcases hx with hx|hx <;> rcases hy with hy|hy
    · exact (hi i x y h hx hy).elim
    · exact step x y h hx hy
    · exact (step y x h.symm hy hx).symm
    · exact (hi j x y h hx hy).elim
  let start (p : Fin 3) : ArmVertex s t u := ⟨p, ⟨0, by have := hlen p; omega⟩⟩
  let tip (p : Fin 3) : ArmVertex s t u := ⟨p, ⟨stretcherLen s t u p - 1, by have := hlen p; omega⟩⟩
  have hs (p) : P p (start p) := by
    have := hlen p
    simp [P, arm, start, show 1 ≠ stretcherLen s t u p by omega]
  have he (p) (k) : P k (tip p) ↔ p = rot k := by
    have := hlen p
    simp [P, arm, tip, show stretcherLen s t u p - 1 + 1 = stretcherLen s t u p by omega]
  have starts : q (start i) ↔ q (start j) := by
    refine step _ _ ?_ (hs i) (hs j)
    rw [oddStretcher, fromRel_adj]
    exact ⟨fun heq => hij (congrArg Sigma.fst heq), .inl (.inr (.inl ⟨hij,rfl,rfl⟩))⟩
  have path (p : Fin 3) (hp : p = i ∨ p = j) (k : ℕ) (hk : k < stretcherLen s t u p)
      (ha : active ⟨p, ⟨k,hk⟩⟩) : q ⟨p, ⟨k,hk⟩⟩ ↔ q (start i) := by
    induction k with
    | zero =>
      change q (start p) ↔ _
      rcases hp with rfl | rfl
      · rfl
      · exact starts.symm
    | succ k ih =>
      have hk' : k < stretcherLen s t u p := by omega
      have prev : active ⟨p, ⟨k,hk'⟩⟩ := by
        simp only [active, P, arm, if_neg (show k+1 ≠ stretcherLen s t u p by omega)]
        split <;> omega
      refine (across _ _ ?_ ha prev).trans (ih hk' prev)
      rw [oddStretcher, fromRel_adj]
      refine ⟨?_, .inr (.inl ⟨rfl,rfl⟩)⟩
      intro h
      have e := congrArg (fun x : ArmVertex s t u => x.2.val) h
      exact Nat.succ_ne_self k e
  have joint : ∃ p, (p = i ∨ p = j) ∧ (p = rot i ∨ p = rot j) := by
    have aux : ∀ a b : Fin 3, a ≠ b → ∃ p, (p = a ∨ p = b) ∧ (p = rot a ∨ p = rot b) :=
      by decide
    exact aux i j hij
  obtain ⟨p,hp,hp'⟩ := joint
  have tp : active (tip p) := by unfold active; rwa [he,he]
  have endq : q (tip p) ↔ q (start i) := path p hp _ _ tp
  refine ⟨q (start i), ?_⟩
  rintro ⟨a, k, hk⟩ hx
  have ha : active ⟨a,⟨k,hk⟩⟩ := by
    change P i _ ↔ ¬ P j _ at hx
    unfold active
    tauto
  by_cases hlast : k + 1 = stretcherLen s t u a
  · have head : (⟨a,⟨k,hk⟩⟩ : ArmVertex s t u) = tip a := by
      unfold tip
      exact congrArg (Sigma.mk a) (Fin.ext (by simp; omega))
    rw [head] at ha ⊢
    by_cases hap : a = p
    · rwa [hap]
    refine (across _ _ ?_ ha tp).trans endq
    rw [oddStretcher, fromRel_adj]
    have la := hlen a
    have lp := hlen p
    refine ⟨fun e => hap (congrArg Sigma.fst e), .inl (.inr (.inr ⟨hap,?_,?_⟩))⟩ <;>
      dsimp [tip] <;> omega
  · have ha' : a = i ∨ a = j := by
      simp only [arm, if_neg hlast] at hx
      split at hx <;> omega
    exact path a ha' k hk ha

private lemma no_stretcher (hg : IsGeneratedByQuadraticBinomials (toricIdeal K G))
    (hs : 1 ≤ s) (ht : 1 ≤ t) (hu : 1 ≤ u) (e : oddStretcher s t u ↪g G) : False := by
  have hlen : ∀ p, 2 ≤ stretcherLen s t u p ∧ stretcherLen s t u p % 2 = 0 := by
    intro p
    fin_cases p <;> simp [stretcherLen] <;> omega
  apply obstruction e hg (arms_independent hlen rot (by decide))
    (arms_independent hlen back (by decide)) (arms_rigid hlen)
  · intro x
    by_cases hf : x.2.val + 1 = stretcherLen s t u x.1
    · have h₁ : ∀ p i, p = rot i ↔ i = back p := by decide
      have h₂ : ∀ p i, p = back i ↔ i = rot p := by decide
      refine (singleton_count (fun i => arm rot i x) (back x.1) ?_).trans
        (singleton_count (fun i => arm back i x) (rot x.1) ?_).symm
      · intro i
        rw [arm, if_pos hf, h₁]
      · intro i
        rw [arm, if_pos hf, h₂]
    · apply Finset.sum_congr rfl
      intro i _
      simp only [arm, if_neg hf]
  · refine ⟨0, ?_⟩
    intro i eq
    have a := eq ⟨0, ⟨0, by have := hlen 0; omega⟩⟩
    have b := eq ⟨2, ⟨stretcherLen s t u 2 - 1, by have := hlen 2; omega⟩⟩
    have l₀ : 1 ≠ stretcherLen s t u 0 := by have := hlen 0; omega
    have l₂ : stretcherLen s t u 2 - 1 + 1 = stretcherLen s t u 2 := by have := hlen 2; omega
    simp [arm, l₀] at a
    have hi : (0 : Fin 3) = i := a
    subst i
    simp only [arm, if_pos l₂] at b
    exact absurd b (by decide)

end Stretcher

end Necessity

open Necessity

theorem OMA.solution : OMA.R_arxiv_1911_12345_R1.H1 := by
  intro K _ V _ G hp hg
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨n, hn, ho, ⟨e⟩⟩
    have h := perfect_bound hp e
    rw [Fintype.card_fin] at h
    exact (cycle_bound hn ho).not_ge h
  · rintro ⟨n, hn, ⟨e⟩⟩
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | ho
    · rw [← two_mul] at hm
      subst n
      exact no_even_anti hg m hn e
    · have h := perfect_bound hp e
      rw [Fintype.card_fin, cliqueNum_compl, indepNum_compl, mul_comm] at h
      exact (cycle_bound hn ho).not_ge h
  · rintro ⟨s,t,u,hs,ht,hu,⟨e⟩⟩
    exact no_stretcher hg hs ht hu e
