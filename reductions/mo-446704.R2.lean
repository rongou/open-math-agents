import OMAStatements.S_mo_446704

-- Credit: @Deldor14
-- The alternative stereographic reduction is by @para1lel (PR #248417).
namespace OMA.R_mo_446704_R2
open OMA.S_mo_446704

/-- At every apex, every large balanced bipartite graph of chords has two
incident edges of the same triangle area. -/
def H1 : Prop :=
  ∃ k : ℝ, 0 < k ∧ ∀ P : Finset (ℝ × ℝ), 3 ≤ P.card →
    (∀ x ∈ P, x.1^2+x.2^2=1) →
    (∀ p ∈ P, ∀ A ⊆ P, ∀ B ⊆ P, Disjoint A B → p ∉ A → p ∉ B →
      A.card=B.card → P.card ≤ 8*A.card →
      ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ A, ∃ d ∈ B,
        (a,b) ≠ (c,d) ∧ (a=c ∨ b=d) ∧ area p a b = area p c d) →
    k*(P.card:ℝ)^2 ≤ (areas P).ncard

/-- On this balanced graph, incident edges have distinct pinned areas.
Every subgraph retaining half of each part has two vertex-disjoint chords
whose signed-area functionals agree, up to orientation, at the apex. The
displayed equation defines a proper line. -/
def H2 : Prop :=
  ∃ k : ℝ, 0 < k ∧ ∀ (p : ℝ × ℝ) (A B : Finset (ℝ × ℝ)),
    let P := insert p (A ∪ B)
    let v (a b : ℝ × ℝ) := (a.2-b.2,b.1-a.1)
    let h (a b : ℝ × ℝ) := a.1*b.2-a.2*b.1
    (∀ x ∈ P, x.1^2+x.2^2=1) → Disjoint A B → p ∉ A → p ∉ B →
    0 < A.card → A.card = B.card →
    (∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ A, ∀ d ∈ B, a=c ∨ b=d →
      area p a b = area p c d → (a,b)=(c,d)) →
    (∀ S ⊆ A, ∀ T ⊆ B, A.card ≤ 2*S.card → B.card ≤ 2*T.card →
      ∃ a ∈ S, ∃ b ∈ T, ∃ c ∈ S, ∃ d ∈ T, a≠c ∧ b≠d ∧
        ∃ e : ℝ, (e=1 ∨ e= -1) ∧
          let X := (v a b).1 - e*(v c d).1
          let Y := (v a b).2 - e*(v c d).2
          (X≠0 ∨ Y≠0) ∧ X*p.1+Y*p.2 = e*h c d-h a b) →
    k*(A.card:ℝ)^2 ≤ (areas P).ncard

/-- A nonzero chord vector and its signed line offset determine both
ordered endpoints on the unit circle. -/
lemma chord_rigid {a b c d : ℝ × ℝ} (ab : a ≠ b)
    (ha : a.1^2+a.2^2=1) (hb : b.1^2+b.2^2=1)
    (hc : c.1^2+c.2^2=1) (hd : d.1^2+d.2^2=1)
    (hx : b.1-a.1=d.1-c.1) (hy : b.2-a.2=d.2-c.2)
    (hh : a.1*b.2-a.2*b.1=c.1*d.2-c.2*d.1) : a=c ∧ b=d := by
  let x := b.1-a.1
  let y := b.2-a.2
  have b1 : b.1 = a.1+x := by dsimp [x]; ring
  have b2 : b.2 = a.2+y := by dsimp [y]; ring
  have d1 : d.1 = c.1+x := by dsimp [x]; linarith
  have d2 : d.2 = c.2+y := by dsimp [y]; linarith
  have nz : 0 < x^2+y^2 := by
    by_contra! h
    have X : x=0 := by nlinarith [sq_nonneg y,sq_nonneg x]
    have Y : y=0 := by nlinarith [sq_nonneg y,sq_nonneg x]
    exact ab (Prod.ext (by linarith) (by linarith))
  rw [b1,b2] at hb hh
  rw [d1,d2] at hd hh
  have dot : (a.1-c.1)*x+(a.2-c.2)*y=0 := by
    linear_combination (hb-ha-hd+hc)/2
  have det : (a.1-c.1)*y-(a.2-c.2)*x=0 := by linear_combination hh
  have X : (a.1-c.1)*(x^2+y^2)=0 := by linear_combination x*dot+y*det
  have Y : (a.2-c.2)*(x^2+y^2)=0 := by linear_combination y*dot-x*det
  have h1 := (mul_eq_zero.mp X).resolve_right (ne_of_gt nz)
  have h2 := (mul_eq_zero.mp Y).resolve_right (ne_of_gt nz)
  exact ⟨Prod.ext (by linarith) (by linarith),Prod.ext (by linarith) (by linarith)⟩

lemma collision_line {p a b c d : ℝ × ℝ} (ab : a≠b)
    (distinct : (a,b) ≠ (c,d)) (reverse : (a,b) ≠ (d,c))
    (ha : a.1^2+a.2^2=1) (hb : b.1^2+b.2^2=1)
    (hc : c.1^2+c.2^2=1) (hd : d.1^2+d.2^2=1)
    (same : area p a b = area p c d) :
    ∃ e : ℝ, (e=1 ∨ e= -1) ∧
      let X := (a.2-b.2)-e*(c.2-d.2)
      let Y := (b.1-a.1)-e*(d.1-c.1)
      (X≠0 ∨ Y≠0) ∧ X*p.1+Y*p.2 =
        e*(c.1*d.2-c.2*d.1)-(a.1*b.2-a.2*b.1) := by
  unfold area at same
  have signed := abs_eq_abs.mp (by linarith only [same] :
    |(a.1-p.1)*(b.2-p.2)-(b.1-p.1)*(a.2-p.2)| =
    |(c.1-p.1)*(d.2-p.2)-(d.1-p.1)*(c.2-p.2)|)
  rcases signed with s|s
  · refine ⟨1,Or.inl rfl,?_,?_⟩
    · by_contra! h
      have off : a.1*b.2-a.2*b.1=c.1*d.2-c.2*d.1 := by
        linear_combination s-p.1*h.1-p.2*h.2
      obtain ⟨e,f⟩ := chord_rigid ab ha hb hc hd (by linarith [h.2]) (by linarith [h.1]) off
      exact distinct (Prod.ext e f)
    · linear_combination s
  · refine ⟨-1,Or.inr rfl,?_,?_⟩
    · by_contra! h
      have off : a.1*b.2-a.2*b.1=d.1*c.2-d.2*c.1 := by
        linear_combination s-p.1*h.1-p.2*h.2
      obtain ⟨e,f⟩ := chord_rigid ab ha hb hd hc (by linarith [h.2]) (by linarith [h.1]) off
      exact reverse (Prod.ext e f)
    · linear_combination s

lemma finite_areas (P : Finset (ℝ × ℝ)) : (areas P).Finite := by
  classical
  apply (((P.finite_toSet.prod P.finite_toSet).prod P.finite_toSet).image
    (fun t => area t.1.1 t.1.2 t.2)).subset
  rintro r ⟨p,hp,a,ha,b,hb,_,_,_,rfl⟩
  exact ⟨((p,a),b),⟨⟨hp,ha⟩,hb⟩,rfl⟩

lemma rectangle_bound {p : ℝ × ℝ} {S T P : Finset (ℝ × ℝ)}
    (hp : p ∈ P) (sP : S ⊆ P) (tP : T ⊆ P) (st : Disjoint S T)
    (ps : p ∉ S) (pt : p ∉ T)
    (unique : ∀ a ∈ S, ∀ b ∈ T, ∀ c ∈ S, ∀ d ∈ T,
      area p a b = area p c d → (a,b)=(c,d)) :
    S.card*T.card ≤ (areas P).ncard := by
  classical
  let f (t : (ℝ × ℝ) × (ℝ × ℝ)) := area p t.1 t.2
  have cnt := Set.ncard_le_ncard_of_injOn (s := (↑(S ×ˢ T))) (t := areas P) f (ht := finite_areas P)
  rw [Set.ncard_coe_finset,Finset.card_product] at cnt
  apply cnt
  · rintro ⟨a,b⟩ hab
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    exact ⟨p,hp,a,sP ha,b,tP hb,fun h => ps (h ▸ ha),fun h => pt (h ▸ hb),
      fun h => Finset.disjoint_left.mp st ha (h ▸ hb),rfl⟩
  · rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd eq
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    obtain ⟨hc,hd⟩ := Finset.mem_product.mp hcd
    exact unique a ha b hb c hc d hd eq

lemma areas_mono {Q P : Finset (ℝ × ℝ)} (sub : Q ⊆ P) :
    (areas Q).ncard ≤ (areas P).ncard := by
  apply Set.ncard_le_ncard _ (finite_areas P)
  rintro r ⟨p,hp,a,ha,b,hb,h⟩
  exact ⟨p,sub hp,a,sub ha,b,sub hb,h⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_446704.main := by
  classical
  rintro ⟨k₁,pos₁,h₁⟩ ⟨k₂,pos₂,h₂⟩
  let k := min k₁ (min (k₂/64) (1/256))
  have hk₁ : k ≤ k₁ := min_le_left _ _
  have hk₂ : k ≤ k₂/64 := (min_le_right _ _).trans (min_le_left _ _)
  have hk₃ : k ≤ 1/256 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨k,by dsimp [k]; positivity,?_⟩
  intro P size circle
  by_cases rich : ∀ p ∈ P, ∀ A ⊆ P, ∀ B ⊆ P, Disjoint A B → p ∉ A → p ∉ B →
      A.card=B.card → P.card ≤ 8*A.card →
      ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ A, ∃ d ∈ B,
        (a,b) ≠ (c,d) ∧ (a=c ∨ b=d) ∧ area p a b = area p c d
  · exact (mul_le_mul_of_nonneg_right hk₁ (sq_nonneg _)).trans (h₁ P size circle rich)
  push Not at rich
  obtain ⟨p,hp,A,aP,B,bP,dis,pa,pb,eqsize,large,no⟩ := rich
  have posA : 0 < A.card := by omega
  have proper : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ A, ∀ d ∈ B, a=c ∨ b=d →
      area p a b = area p c d → (a,b)=(c,d) := by
    intro a ha b hb c hc d hd share e
    by_contra ne
    exact no a ha b hb c hc d hd ne share e
  have sub : insert p (A ∪ B) ⊆ P :=
    Finset.insert_subset hp (Finset.union_subset aP bP)
  by_contra! low
  have local_bound := h₂ p A B (fun x hx => circle x (sub hx)) dis pa pb posA eqsize proper
  have many : k₂*(A.card:ℝ)^2 ≤ (areas (insert p (A ∪ B))).ncard := by
    apply local_bound
    intro S sA T tB wideS wideT
    have ns : P.card ≤ 16*S.card := by omega
    have nt : P.card ≤ 16*T.card := by omega
    have rect : (areas P).ncard < S.card*T.card := by
      have s : (P.card:ℝ) ≤ 16*(S.card:ℝ) := by exact_mod_cast ns
      have t : (P.card:ℝ) ≤ 16*(T.card:ℝ) := by exact_mod_cast nt
      have m := mul_le_mul s t (by positivity) (by positivity)
      have bound := mul_le_mul_of_nonneg_right hk₃ (sq_nonneg (P.card:ℝ))
      have ret : ((areas P).ncard:ℝ) < (S.card:ℝ)*T.card := by nlinarith
      exact_mod_cast ret
    have exists_pair : ∃ a ∈ S, ∃ b ∈ T, ∃ c ∈ S, ∃ d ∈ T,
        (a,b)≠(c,d) ∧ area p a b = area p c d := by
      by_contra! no_pair
      apply (not_lt_of_ge (rectangle_bound hp (sA.trans aP) (tB.trans bP) (dis.mono sA tB)
        (fun h => pa (sA h)) (fun h => pb (tB h)) ?_)) rect
      intro a ha b hb c hc d hd e
      by_contra ne
      exact no_pair a ha b hb c hc d hd ne e
    obtain ⟨a,ha,b,hb,c,hc,d,hd,ne,same⟩ := exists_pair
    have diff : ¬(a=c ∨ b=d) := fun share =>
      ne (proper a (sA ha) b (tB hb) c (sA hc) d (tB hd) share same)
    have sep : ∀ x ∈ S, ∀ y ∈ T, x≠y := by
      intro x hx y hy e
      exact Finset.disjoint_left.mp dis (sA hx) (e ▸ tB hy)
    exact ⟨a,ha,b,hb,c,hc,d,hd,fun h => diff (Or.inl h),fun h => diff (Or.inr h),
      collision_line (sep a ha b hb) ne (fun e => sep a ha d hd (congrArg Prod.fst e))
        (circle a (aP (sA ha))) (circle b (bP (tB hb)))
        (circle c (aP (sA hc))) (circle d (bP (tB hd))) same⟩
  have lm : (P.card:ℝ) ≤ 8*(A.card:ℝ) := by exact_mod_cast large
  have sq := mul_le_mul lm lm (by positivity) (by positivity)
  have hsq : (P.card:ℝ)^2 ≤ 64*(A.card:ℝ)^2 := by nlinarith
  have final₁ := mul_le_mul_of_nonneg_right hk₂ (sq_nonneg (P.card:ℝ))
  have final₂ := mul_le_mul_of_nonneg_left hsq (show 0 ≤ k₂/64 by positivity)
  have monot : ((areas (insert p (A ∪ B))).ncard:ℝ) ≤ (areas P).ncard := by
    exact_mod_cast areas_mono sub
  linarith

end OMA.R_mo_446704_R2
