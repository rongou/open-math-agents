import OMAReductions.R_Erdos101_erdos_101_R5_H2_R4_H2_R2

/-! Count ordered rectangles by common neighbors, then discard color collisions. -/

open EuclideanGeometry Finset
open scoped Classical BigOperators

-- The intersection energy argument is adapted from the IntercalateRectangle proof.
private theorem intersection_energy {ι α : Type*} [DecidableEq α] (Y : Finset ι) (U : Finset α)
    (R : ι → Finset α) (sub : ∀ i ∈ Y, R i ⊆ U) :
    (∑ i ∈ Y, (R i).card)^2 ≤ U.card *
      ∑ i ∈ Y, ∑ j ∈ Y, ((R i) ∩ (R j)).card := by
  classical
  let b : ι → α → ℕ := fun i x => if x ∈ R i then 1 else 0
  have row (i) (hi : i ∈ Y) : (R i).card = ∑ x ∈ U, b i x := by
    simp [b, inter_eq_right.mpr (sub i hi)]
  have prod (i j) (hi : i ∈ Y) : ((R i) ∩ (R j)).card =
      ∑ x ∈ U, b i x * b j x := by
    have e : U.filter (fun x => x ∈ R i ∩ R j) = R i ∩ R j := by
      ext x; simp only [mem_filter, mem_inter]; constructor
      · tauto
      · exact fun h => ⟨sub i hi h.1,h⟩
    rw [← e, card_eq_sum_ones, sum_filter]
    apply sum_congr rfl; intro x hx
    by_cases a : x ∈ R i <;> by_cases c : x ∈ R j <;> simp [b,a,c]
  have h₁ : ∑ i ∈ Y, (R i).card = ∑ x ∈ U, ∑ i ∈ Y, b i x :=
    (sum_congr rfl row).trans sum_comm
  rw [h₁]
  apply (sq_sum_le_card_mul_sum_sq (s := U) (f := fun x => ∑ i ∈ Y, b i x)).trans
  apply Nat.mul_le_mul_left
  apply le_of_eq
  calc
    _ = ∑ x ∈ U, ∑ i ∈ Y, ∑ j ∈ Y, b i x * b j x := by
      apply sum_congr rfl; intro x hx
      rw [sq, sum_mul]; apply sum_congr rfl; intro i hi; rw [mul_sum]
    _ = ∑ i ∈ Y, ∑ x ∈ U, ∑ j ∈ Y, b i x * b j x := sum_comm
    _ = _ := by
      apply sum_congr rfl; intro i hi
      rw [sum_comm]; apply sum_congr rfl; intro j hj
      exact (prod i j hi).symm

private lemma rainbow_four {α : Type*} (f : Fin 2 × Fin 2 → α)
    (h01 : f (0,0) ≠ f (0,1)) (h02 : f (0,0) ≠ f (1,0))
    (h03 : f (0,0) ≠ f (1,1)) (h12 : f (0,1) ≠ f (1,0))
    (h13 : f (0,1) ≠ f (1,1)) (h23 : f (1,0) ≠ f (1,1)) :
    Function.Injective f := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> first | rfl | contradiction | exact False.elim (by tauto)

set_option maxHeartbeats 2400000 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R4_H2_R2.H2 := by
  classical
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt (12 / ε^4)
  refine ⟨ε^4/2, by positivity, N, ?_⟩
  intro n hn A D hA hD E hE hd b c proper
  have hlarge : 12 ≤ ε^4 * n := by
    have h : 12 / ε^4 ≤ (n:ℝ) := hN.le.trans (by exact_mod_cast hn)
    linarith [(div_le_iff₀ (by positivity : 0 < ε^4)).mp h]
  have hnpos : 0 < (n:ℝ) := by
    by_contra! h
    have : (n:ℝ) = 0 := le_antisymm h (by positivity)
    rw [this,mul_zero] at hlarge
    norm_num at hlarge
  let R := fun a : ℝ² => D.filter fun d => (a,d) ∈ E
  let P := A ×ˢ A
  let W := fun p : ℝ² × ℝ² => R p.1 ∩ R p.2
  have edges : E.card = ∑ a ∈ A, (R a).card := by
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := A)
      (fun e he => (mem_product.mp (hE he)).1)]
    apply sum_congr rfl
    intro a ha
    refine card_bij' (fun e _ => e.2) (fun d _ => (a,d)) ?_ ?_ ?_ ?_
    · rintro ⟨u,d⟩ he
      obtain ⟨he₀,heq⟩ := mem_filter.mp he
      change u = a at heq
      subst u
      exact mem_filter.mpr ⟨(mem_product.mp (hE he₀)).2,he₀⟩
    · intro d hd'
      exact mem_filter.mpr ⟨(mem_filter.mp hd').2,rfl⟩
    · rintro ⟨u,d⟩ he
      exact Prod.ext (mem_filter.mp he).2.symm rfl
    · intros; rfl
  have energy := intersection_energy A D R (fun _ _ => filter_subset _ _)
  rw [← edges, ← sum_product'] at energy
  have en : E.card^2 ≤ n * ∑ p ∈ P, (W p).card :=
    energy.trans (Nat.mul_le_mul_right _ hD)
  have en' : (E.card:ℝ)^2 ≤ n * (∑ p ∈ P, ((W p).card:ℝ)) := by exact_mod_cast en
  have wed : ε^2*(n:ℝ)^3 ≤ ∑ p ∈ P, ((W p).card:ℝ) := by
    apply le_of_mul_le_mul_left (a := (n:ℝ)) _ hnpos
    calc
      _ = (ε*(n:ℝ)^2)^2 := by ring
      _ ≤ _ := (pow_le_pow_left₀ (by positivity) hd 2)
      _ ≤ _ := en'
  have pc : P.card ≤ n*n := by simpa [P] using Nat.mul_le_mul hA hA
  have allrect : ε^4*(n:ℝ)^4 ≤ ∑ p ∈ P, ((W p).card:ℝ)^2 := by
    apply le_of_mul_le_mul_left (a := (n:ℝ)^2) _ (by positivity)
    calc
      _ = (ε^2*(n:ℝ)^3)^2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) wed 2
      _ ≤ (P.card:ℝ) * ∑ p ∈ P, ((W p).card:ℝ)^2 := sq_sum_le_card_mul_sum_sq
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (by simpa [sq] using pc : P.card ≤ n^2)) (sum_nonneg fun _ _ => sq_nonneg _)
  let F := fun (p : ℝ² × ℝ²) (x : ℝ²) =>
    (W p).filter fun y => x ≠ y ∧ b (p.1,x) ≠ b (p.2,y) ∧ b (p.2,x) ≠ b (p.1,y) ∧
      c (p.1,x) ≠ c (p.2,y) ∧ c (p.2,x) ≠ c (p.1,y)
  let U := P.filter fun p => p.1 ≠ p.2
  let T := U.sigma fun p => (W p).sigma (F p)
  have wf (p : ℝ² × ℝ²) {x} (hx : x ∈ W p) :
      (p.1,x) ∈ E ∧ (p.2,x) ∈ E :=
    ⟨(mem_filter.mp (mem_inter.mp hx).1).2,(mem_filter.mp (mem_inter.mp hx).2).2⟩
  have loss (p : ℝ² × ℝ²) (x : ℝ²) : (W p).card ≤ (F p x).card + 5 := by
    let cut := fun (a : ℝ²) (k : ℝ² × ℝ² → ℝ²) (v : ℝ²) =>
      (W p).filter fun y => k (a,y) = v
    have small (a) (ha : a = p.1 ∨ a = p.2) (k) (hk : k = b ∨ k = c) (v) :
        (cut a k v).card ≤ 1 := by
      apply card_le_one_iff.mpr
      intro y z hy hz
      obtain ⟨hy,hy'⟩ := mem_filter.mp hy
      obtain ⟨hz,hz'⟩ := mem_filter.mp hz
      have edge {t} (ht : t ∈ W p) : (a,t) ∈ E := by
        rcases ha with rfl|rfl
        · exact (wf _ ht).1
        · exact (wf _ ht).2
      refine congrArg Prod.snd (proper _ (edge hy) _ (edge hz) (Or.inl rfl) ?_)
      rcases hk with rfl|rfl
      · exact Or.inl (hy'.trans hz'.symm)
      · exact Or.inr (hy'.trans hz'.symm)
    let B := cut p.2 b (b (p.1,x))
    let C := cut p.1 b (b (p.2,x))
    let J := cut p.2 c (c (p.1,x))
    let K := cut p.1 c (c (p.2,x))
    have sub : W p ⊆ ((((F p x ∪ {x}) ∪ B) ∪ C) ∪ J) ∪ K := by
      intro y hy
      simp only [mem_union,mem_singleton,F,B,C,J,K,cut,mem_filter,hy,true_and]
      grind
    have h := card_le_card sub
    have hb : B.card ≤ 1 := small _ (.inr rfl) _ (.inl rfl) _
    have hc : C.card ≤ 1 := small _ (.inl rfl) _ (.inl rfl) _
    have hj : J.card ≤ 1 := small _ (.inr rfl) _ (.inr rfl) _
    have hk : K.card ≤ 1 := small _ (.inl rfl) _ (.inr rfl) _
    have h₁ := card_union_le (F p x) {x}
    have h₂ := card_union_le (F p x ∪ {x}) B
    have h₃ := card_union_le ((F p x ∪ {x}) ∪ B) C
    have h₄ := card_union_le (((F p x ∪ {x}) ∪ B) ∪ C) J
    have h₅ := card_union_le ((((F p x ∪ {x}) ∪ B) ∪ C) ∪ J) K
    rw [card_singleton] at h₁
    omega
  have wle (p) : (W p).card ≤ n :=
    (card_le_card (inter_subset_left.trans (filter_subset _ _))).trans hD
  have diag : (P.filter fun p => p.1 = p.2).card ≤ n := by
    apply le_trans _ hA
    apply card_le_card_of_injOn Prod.fst
    · intro p hp
      exact (mem_product.mp (mem_filter.mp hp).1).1
    · intro p hp q hq he
      exact Prod.ext he ((mem_filter.mp hp).2.symm.trans (he.trans (mem_filter.mp hq).2))
  have count : ∑ p ∈ P, (W p).card^2 ≤ T.card + 6*n^3 := by
    have row (p) : (W p).card^2 ≤ ((W p).sigma (F p)).card + 5*n := by
      have h := sum_le_sum (s := W p) (fun x _ => loss p x)
      simp only [sum_const,nsmul_eq_mul,sum_add_distrib] at h
      rw [card_sigma]
      nlinarith [wle p]
    have bound := sum_le_sum (s := P) (fun p (_ : p ∈ P) =>
      show (W p).card^2 ≤ (if p.1 ≠ p.2 then ((W p).sigma (F p)).card else 0) +
        5*n + (if p.1 = p.2 then n^2 else 0) from by
          by_cases heq : p.1 = p.2
          · rw [if_neg (not_not_intro heq), if_pos heq, zero_add]
            exact (Nat.pow_le_pow_left (wle p) 2).trans (Nat.le_add_left _ _)
          · rw [if_pos heq, if_neg heq, add_zero]
            exact row p)
    simp only [sum_add_distrib, ← sum_filter, sum_const,nsmul_eq_mul] at bound
    have ht : T.card = ∑ p ∈ U, ((W p).sigma (F p)).card := card_sigma _ _
    rw [ht]
    change _ ≤ (∑ p ∈ U, _) + _ + _ at bound
    nlinarith [Nat.mul_le_mul_right (5*n) pc, Nat.mul_le_mul_right (n^2) diag]
  have count' : ∑ p ∈ P, ((W p).card:ℝ)^2 ≤ T.card + 6*(n:ℝ)^3 := by exact_mod_cast count
  let pack := fun t : (p : ℝ² × ℝ²) × (x : ℝ²) × ℝ² =>
    ((![(t.1).1,(t.1).2], ![t.2.1,t.2.2]) : (Fin 2 → ℝ²) × (Fin 2 → ℝ²))
  refine ⟨T.image pack, ?_, ?_⟩
  · rw [card_image_of_injective]
    · nlinarith [mul_le_mul_of_nonneg_right hlarge (by positivity : 0 ≤ (n:ℝ)^3)]
    · rintro ⟨⟨a,d⟩,x,y⟩ ⟨⟨a',d'⟩,x',y'⟩ h
      have eqv (i : Fin 2) := congrArg (fun t : (Fin 2 → ℝ²) × (Fin 2 → ℝ²) => (t.1 i,t.2 i)) h
      have h0 : (a,x) = (a',x') := eqv 0
      have h1 : (d,y) = (d',y') := eqv 1
      cases h0; cases h1; rfl
  · intro t ht
    obtain ⟨⟨⟨a,d⟩,x,y⟩,hT,rfl⟩ := mem_image.mp ht
    obtain ⟨hp,hinner⟩ := mem_sigma.mp hT
    obtain ⟨hx,hy⟩ := mem_sigma.mp hinner
    obtain ⟨hyW,hxy,hb₁,hb₂,hc₁,hc₂⟩ := mem_filter.mp hy
    have had : a ≠ d := (mem_filter.mp hp).2
    have ex := wf (a,d) hx
    have ey := wf (a,d) hyW
    have adj {e g : ℝ² × ℝ²} (he : e ∈ E) (hg : g ∈ E)
        (share : e.1 = g.1 ∨ e.2 = g.2) (ne : e ≠ g) :
        b e ≠ b g ∧ c e ≠ c g :=
      ⟨fun h => ne (proper _ he _ hg share (.inl h)),fun h => ne (proper _ he _ hg share (.inr h))⟩
    have s₁ := adj ex.1 ey.1 (.inl rfl) (fun h => hxy (congrArg Prod.snd h))
    have s₂ := adj ex.1 ex.2 (.inr rfl) (fun h => had (congrArg Prod.fst h))
    have s₃ := adj ey.1 ey.2 (.inr rfl) (fun h => had (congrArg Prod.fst h))
    have s₄ := adj ex.2 ey.2 (.inl rfl) (fun h => hxy (congrArg Prod.snd h))
    refine ⟨?_, ?_, ?_, rainbow_four _ s₁.1 s₂.1 hb₁ (Ne.symm hb₂) s₃.1 s₄.1,
      rainbow_four _ s₁.2 s₂.2 hc₁ (Ne.symm hc₂) s₃.2 s₄.2⟩
    · change Function.Injective ![a,d]
      intro i j; fin_cases i <;> fin_cases j <;> simp [had,Ne.symm had]
    · change Function.Injective ![x,y]
      intro i j; fin_cases i <;> fin_cases j <;> simp [hxy,Ne.symm hxy]
    · intro i j
      fin_cases i <;> fin_cases j <;> first | exact ex.1 | exact ex.2 | exact ey.1 | exact ey.2
