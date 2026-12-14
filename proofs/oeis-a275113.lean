import OMAStatements.S_oeis_a275113

-- Problem: A275113: enclosing a polyomino with a one-cell gap.
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a275113.main)
-- Credit: @tok715 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace A275113
open OMA.S_oeis_a275113 Finset Relation

abbrev Z := Finset Cell

def dot (a p : Cell) : ℤ := a.1 * p.1 + a.2 * p.2

def Adj (s : Z) (x y : Cell) : Prop :=
  x ∈ s ∧ y ∈ s ∧ (y.1 - x.1, y.2 - x.2) ∈ edgeSteps

theorem EE (a b : ℤ) :
    (a, b) ∈ edgeSteps ↔
      (a = 1 ∧ b = 0) ∨ (a = -1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = -1) := by
  simp [edgeSteps]

theorem EB (a b : ℤ) :
    (a, b) ∈ bufferSteps ↔ -1 ≤ a ∧ a ≤ 1 ∧ -1 ≤ b ∧ b ≤ 1 := by
  simp [bufferSteps]; omega

theorem EX {s steps : Z} {q : Cell} :
    q ∈ expand s steps ↔ ∃ p ∈ s, (q.1 - p.1, q.2 - p.2) ∈ steps := by
  simp only [expand, mem_biUnion, mem_image]
  constructor
  · rintro ⟨p, hp, d, hd, rfl⟩
    exact ⟨p, hp, by simpa using hd⟩
  · rintro ⟨p, hp, hd⟩
    exact ⟨p, hp, _, hd, by ext <;> simp⟩

theorem EC {a : Cell} (ha : a ∈ edgeSteps) :
    a = (1, 0) ∨ a = (-1, 0) ∨ a = (0, 1) ∨ a = (0, -1) := by
  simpa [edgeSteps] using ha

theorem DA (f p d : Cell) : dot f (p.1 + d.1, p.2 + d.2) = dot f p + dot f d := by
  simp only [dot]; ring

theorem DS (f p d : Cell) : dot f (p.1 - d.1, p.2 - d.2) = dot f p - dot f d := by
  simp only [dot]; ring

theorem DC (a b : Cell) : dot a b = dot b a := by
  simp only [dot]; ring

theorem D1 {a : Cell} (ha : a ∈ edgeSteps) : dot a a = 1 := by
  rcases EC ha with rfl | rfl | rfl | rfl <;> simp [dot]

theorem DU {f δ : Cell} (hf : f ∈ edgeSteps) (hδ : δ ∈ edgeSteps) :
    -1 ≤ dot f δ ∧ dot f δ ≤ 1 := by
  rcases EC hf with rfl | rfl | rfl | rfl <;>
    rcases EC hδ with rfl | rfl | rfl | rfl <;> simp [dot]

theorem DD {a b δ : Cell} (ha : a ∈ edgeSteps) (hb : b ∈ edgeSteps) (hab : dot a b = 0)
    (hδ : δ ∈ edgeSteps) :
    (dot a δ = 0 ∧ (dot b δ = 1 ∨ dot b δ = -1)) ∨
      (dot b δ = 0 ∧ (dot a δ = 1 ∨ dot a δ = -1)) := by
  rcases EC ha with rfl | rfl | rfl | rfl <;>
    rcases EC hb with rfl | rfl | rfl | rfl <;>
    rcases EC hδ with rfl | rfl | rfl | rfl <;> simp [dot] at hab ⊢

theorem DT {a b p q : Cell} (ha : a ∈ edgeSteps) (hb : b ∈ edgeSteps) (hab : dot a b = 0)
    (h1 : dot a p = dot a q) (h2 : dot b p = dot b q) : p = q := by
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  rcases EC ha with rfl | rfl | rfl | rfl <;>
    rcases EC hb with rfl | rfl | rfl | rfl <;>
    simp [dot] at hab h1 h2 ⊢ <;> omega

/-- discrete intermediate value property along a path -/
theorem IV {s : Z} {f : Cell} (hf : f ∈ edgeSteps)
    {p0 p1 : Cell} (hp0 : p0 ∈ s) (h : ReflTransGen (Adj s) p0 p1) :
    ∀ c, dot f p0 ≤ c → c ≤ dot f p1 → ∃ p ∈ s, dot f p = c := by
  induction h with
  | refl => intro c h1 h2; exact ⟨p0, hp0, by omega⟩
  | @tail b c' _ hbc ih =>
    intro c h1 h2
    by_cases hc : c ≤ dot f b
    · exact ih c h1 hc
    · obtain ⟨_, hc's, hd⟩ := hbc
      have h3 := DU hf hd
      have e : dot f c' = dot f b + dot f (c'.1 - b.1, c'.2 - b.2) := by simp only [dot]; ring
      exact ⟨c', hc's, by omega⟩

def F (s : Z) (a b : Cell) : Z :=
  (expand s edgeSteps \ s).filter fun q =>
    (q.1 - a.1, q.2 - a.2) ∈ s ∧ ∀ p ∈ s, dot b p = dot b q → dot a p < dot a q

theorem MF {s : Z} {a b q : Cell} :
    q ∈ F s a b ↔ (q ∈ expand s edgeSteps ∧ q ∉ s) ∧ (q.1 - a.1, q.2 - a.2) ∈ s ∧
      ∀ p ∈ s, dot b p = dot b q → dot a p < dot a q := by
  simp only [F, mem_filter, mem_sdiff]

theorem FN (s : Z) (a b : Cell) : F s a (-b.1, -b.2) = F s a b := by
  ext q
  simp only [MF]
  have e : ∀ p : Cell, dot (-b.1, -b.2) p = - dot b p := fun p => by simp only [dot]; ring
  simp only [e, neg_inj]

theorem FS (s : Z) (a b : Cell) : F s a b ⊆ expand s edgeSteps \ s :=
  filter_subset _ _

theorem FC {s : Z} {a b : Cell} (ha : a ∈ edgeSteps) (hab : dot a b = 0)
    (lo hi : ℤ) (hcov : ∀ c, lo ≤ c → c ≤ hi → ∃ p ∈ s, dot b p = c) :
    hi - lo + 1 ≤ ((F s a b).card : ℤ) := by
  have hba : dot b a = 0 := by rw [DC]; exact hab
  have haa := D1 ha
  have hsub : Icc lo hi ⊆ (F s a b).image (dot b) := by
    intro c hc
    rw [mem_Icc] at hc
    obtain ⟨p, hp, hpc⟩ := hcov c hc.1 hc.2
    have hne : (s.filter fun p => dot b p = c).Nonempty := ⟨p, mem_filter.2 ⟨hp, hpc⟩⟩
    obtain ⟨m, hm, hmax⟩ := exists_max_image _ (dot a) hne
    rw [mem_filter] at hm
    rw [mem_image]
    have eb : dot b (m.1 + a.1, m.2 + a.2) = c := by rw [DA]; omega
    have ea : dot a (m.1 + a.1, m.2 + a.2) = dot a m + 1 := by rw [DA]; omega
    refine ⟨(m.1 + a.1, m.2 + a.2), ?_, eb⟩
    rw [MF]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rw [EX]; exact ⟨m, hm.1, by simpa using ha⟩
    · intro hq
      have := hmax _ (mem_filter.2 ⟨hq, eb⟩)
      omega
    · simpa using hm.1
    · intro p hp hpb
      have := hmax p (mem_filter.2 ⟨hp, by omega⟩)
      omega
  have h1 := card_le_card hsub
  have h2 := card_image_le (s := F s a b) (f := dot b)
  rw [Int.card_Icc] at h1
  omega

theorem FD {s : Z} {a b q : Cell} (ha : a ∈ edgeSteps) (hab : dot a b = 0)
    (h1 : q ∈ F s a b) (h2 : q ∈ F s (-a.1, -a.2) b) : False := by
  rw [MF] at h1 h2
  have hba : dot b a = 0 := by rw [DC]; exact hab
  have haa := D1 ha
  have := h2.2.2 _ h1.2.1 (by rw [DS]; omega)
  have e1 : dot (-a.1, -a.2) (q.1 - a.1, q.2 - a.2) = - dot a q + 1 := by
    rw [DS]
    have : ∀ p : Cell, dot (-a.1, -a.2) p = - dot a p := fun p => by simp only [dot]; ring
    rw [this, this]; omega
  have e2 : dot (-a.1, -a.2) q = - dot a q := by simp only [dot]; ring
  omega

theorem QD {s : Z} (hs : Connected s) {a b : Cell} (ha : a ∈ edgeSteps)
    (hb : b ∈ edgeSteps) (hab : dot a b = 0) {q : Cell}
    (hqa : q ∈ F s a b) (hqb : q ∈ F s b a) (p : Cell) (hp : p ∈ s)
    (h1 : dot a q ≤ dot a p) (h2 : dot b q ≤ dot b p) : False := by
  rw [MF] at hqa hqb
  obtain ⟨_, hr, hla⟩ := hqa
  obtain ⟨_, _, hlb⟩ := hqb
  have haa := D1 ha
  have key : ∀ z, ReflTransGen (Adj s) p z → dot a q < dot a z ∧ dot b q < dot b z := by
    intro z hz
    induction hz with
    | refl =>
      constructor
      · by_contra hc
        have := hlb p hp (by omega)
        omega
      · by_contra hc
        have := hla p hp (by omega)
        omega
    | @tail z z' _ hzz' ih =>
      obtain ⟨_, hz', hd⟩ := hzz'
      have dec := DD ha hb hab hd
      have e1 : dot a z' = dot a z + dot a (z'.1 - z.1, z'.2 - z.2) := by simp only [dot]; ring
      have e2 : dot b z' = dot b z + dot b (z'.1 - z.1, z'.2 - z.2) := by simp only [dot]; ring
      constructor
      · by_contra hc
        have := hlb z' hz' (by omega)
        omega
      · by_contra hc
        have := hla z' hz' (by omega)
        omega
  have := key _ (hs.2 p hp _ hr)
  have e : dot a (q.1 - a.1, q.2 - a.2) = dot a q - 1 := by rw [DS]; omega
  omega

theorem FI {s : Z} {a b : Cell} (ha : a ∈ edgeSteps) (hb : b ∈ edgeSteps)
    (hab : dot a b = 0) {q q' : Cell} (hq : q ∈ F s b a) (hq' : q' ∈ F s b a)
    (he : dot a q = dot a q') : q = q' := by
  rw [MF] at hq hq'
  have hbb := D1 hb
  have h1 := hq.2.2 _ hq'.2.1 (by rw [DS]; omega)
  have h2 := hq'.2.2 _ hq.2.1 (by rw [DS]; omega)
  rw [DS] at h1 h2
  exact DT ha hb hab he (by omega)

theorem CI {S : Z} (f : Cell → ℤ) (lo hi : ℤ) (h1 : ∀ q ∈ S, lo ≤ f q ∧ f q ≤ hi)
    (h2 : ∀ q ∈ S, ∀ q' ∈ S, f q = f q' → q = q') : S.card ≤ (hi + 1 - lo).toNat := by
  rw [← Int.card_Icc]
  exact card_le_card_of_injOn f (fun q hq => mem_Icc.2 (h1 q hq)) fun q hq q' hq' => h2 q hq q' hq'

theorem CR {s : Z} (hs : Connected s) {a b : Cell} (ha : a ∈ edgeSteps)
    (hb : b ∈ edgeSteps) (hab : dot a b = 0) (pst : Cell) (hpst : pst ∈ s) (Ma Mb : ℤ)
    (hMa : ∀ p ∈ s, dot a p ≤ Ma) (hMb : ∀ p ∈ s, dot b p ≤ Mb) :
    ((F s a b ∩ F s b a).card : ℤ) ≤ Ma + Mb - (dot a pst + dot b pst) := by
  have := DC a b
  have := card_filter_add_card_filter_not (s := F s a b ∩ F s b a) (fun q => dot a pst < dot a q)
  have := CI (S := (F s a b ∩ F s b a).filter fun q => dot a pst < dot a q) (dot a) (dot a pst + 1) Ma (fun q hq => by
      obtain ⟨h, h'⟩ := mem_filter.1 hq
      have := hMa _ (MF.1 (mem_inter.1 h).2).2.1
      rw [DS] at this; omega)
    fun q hq q' hq' => FI ha hb hab (mem_inter.1 (mem_filter.1 hq).1).2 (mem_inter.1 (mem_filter.1 hq').1).2
  have := CI (S := (F s a b ∩ F s b a).filter fun q => ¬ dot a pst < dot a q) (dot b) (dot b pst + 1) Mb (fun q hq => by
      obtain ⟨h, h'⟩ := mem_filter.1 hq
      have h := mem_inter.1 h
      have := hMb _ (MF.1 h.1).2.1
      rw [DS] at this
      refine ⟨?_, by omega⟩
      by_contra hc
      exact QD hs ha hb hab h.1 h.2 pst hpst (by omega) (by omega))
    fun q hq q' hq' => FI hb ha (by omega) (mem_inter.1 (mem_filter.1 hq).1).1 (mem_inter.1 (mem_filter.1 hq').1).1
  have := hMa pst hpst
  have := hMb pst hpst
  omega

theorem AS (s : Z) (x y : Cell) (h : Adj s x y) : Adj s y x := by
  obtain ⟨hx, hy, hd⟩ := h
  refine ⟨hy, hx, ?_⟩
  rw [EE] at hd ⊢
  omega

theorem RS {s : Z} {x y : Cell} (h : ReflTransGen (Adj s) x y) :
    ReflTransGen (Adj s) y x := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hbc ih => exact ReflTransGen.head (AS s _ _ hbc) ih

/-- the main geometric LW bound: site perimeter ≥ (u-extent) + (v-extent) + 2 -/
theorem L2 {s : Z} (hs : Connected s) (p1 p2 p3 p4 : Cell) (h1 : p1 ∈ s)
    (h2 : p2 ∈ s) (h3 : p3 ∈ s) (h4 : p4 ∈ s) :
    (p1.1 + p1.2) - (p2.1 + p2.2) + (p3.1 - p3.2) - (p4.1 - p4.2) + 4 ≤
      (sitePerimeter s : ℤ) := by
  have e1 : ((1 : ℤ), (0 : ℤ)) ∈ edgeSteps := by decide
  have e1' : ((-1 : ℤ), (0 : ℤ)) ∈ edgeSteps := by decide
  have e2 : ((0 : ℤ), (1 : ℤ)) ∈ edgeSteps := by decide
  have e2' : ((0 : ℤ), (-1 : ℤ)) ∈ edgeSteps := by decide
  obtain ⟨mx, hmx, hmx'⟩ := exists_max_image s (dot (1, 0)) hs.1
  obtain ⟨nx, hnx, hnx'⟩ := exists_max_image s (dot (-1, 0)) hs.1
  obtain ⟨my, hmy, hmy'⟩ := exists_max_image s (dot (0, 1)) hs.1
  obtain ⟨ny, hny, hny'⟩ := exists_max_image s (dot (0, -1)) hs.1
  obtain ⟨mu, hmu, hmu'⟩ := exists_max_image s (dot (1, 1)) hs.1
  obtain ⟨nu, hnu, hnu'⟩ := exists_max_image s (dot (-1, -1)) hs.1
  obtain ⟨mv, hmv, hmv'⟩ := exists_max_image s (dot (1, -1)) hs.1
  obtain ⟨nv, hnv, hnv'⟩ := exists_max_image s (dot (-1, 1)) hs.1
  have yc := fun c h h' => IV (c := c) e2 hny (hs.2 _ hny _ hmy) h h'
  have xc := fun c h h' => IV (c := c) e1 hnx (hs.2 _ hnx _ hmx) h h'
  have := FC (s := s) e1 (by decide) _ _ yc
  have := FC (s := s) e1' (by decide) _ _ yc
  have := FC (s := s) e2 (by decide) _ _ xc
  have := FC (s := s) e2' (by decide) _ _ xc
  have := CR hs e1 e2 (by decide) mu hmu _ _ hmx' hmy'
  have := CR hs e1 e2' (by decide) mv hmv _ _ hmx' hny'
  have := CR hs e1' e2 (by decide) nv hnv _ _ hnx' hmy'
  have := CR hs e1' e2' (by decide) nu hnu _ _ hnx' hny'
  rw [show F s (1, 0) (0, -1) = F s (1, 0) (0, 1) by simpa using FN s (1, 0) (0, 1),
    show F s (0, -1) (-1, 0) = F s (0, -1) (1, 0) by simpa using FN s (0, -1) (1, 0)] at *
  rw [show F s (0, 1) (-1, 0) = F s (0, 1) (1, 0) by simpa using FN s (0, 1) (1, 0),
    show F s (-1, 0) (0, -1) = F s (-1, 0) (0, 1) by simpa using FN s (-1, 0) (0, 1)] at *
  set F1 := F s (1, 0) (0, 1)
  set F2 := F s (-1, 0) (0, 1)
  set F3 := F s (0, 1) (1, 0)
  set F4 := F s (0, -1) (1, 0)
  have := card_union_add_card_inter F1 F2
  have := card_union_add_card_inter F3 F4
  have := card_union_add_card_inter (F1 ∪ F2) (F3 ∪ F4)
  rw [eq_empty_of_forall_notMem (s := F1 ∩ F2) fun q h => FD e1 (by decide) (mem_inter.1 h).1
    (by simpa using (mem_inter.1 h).2), card_empty] at *
  rw [eq_empty_of_forall_notMem (s := F3 ∩ F4) fun q h => FD e2 (by decide) (mem_inter.1 h).1
    (by simpa using (mem_inter.1 h).2), card_empty] at *
  have := card_le_card (show (F1 ∪ F2) ∩ (F3 ∪ F4) ⊆ ((F1 ∩ F3) ∪ (F1 ∩ F4)) ∪ ((F2 ∩ F3) ∪ (F2 ∩ F4))
    by intro q; simp only [mem_inter, mem_union]; tauto)
  have := (card_union_le _ _).trans (add_le_add (card_union_le (F1 ∩ F3) (F1 ∩ F4))
    (card_union_le (F2 ∩ F3) (F2 ∩ F4)))
  have := card_le_card (s := F1 ∪ F2 ∪ (F3 ∪ F4)) (union_subset (union_subset (FS s _ _) (FS s _ _))
    (union_subset (FS s _ _) (FS s _ _)))
  have := hmu' p1 h1
  have := hnu' p2 h2
  have := hmv' p3 h3
  have := hnv' p4 h4
  unfold sitePerimeter
  simp only [dot] at *
  omega

theorem CE {s : Z} (hs : Connected s) : Connected (expand s bufferSteps) := by
  set T := expand s bufferSteps
  have sub : s ⊆ T := by
    intro p hp
    rw [EX]
    exact ⟨p, hp, by simp [EB]⟩
  have lift : ∀ x y, ReflTransGen (Adj s) x y → ReflTransGen (Adj T) x y :=
    fun x y h => by
      induction h with
      | refl => exact ReflTransGen.refl
      | tail _ hbc ih => exact ih.tail ⟨sub hbc.1, sub hbc.2.1, hbc.2.2⟩
  have toC : ∀ q ∈ T, ∃ p ∈ s, ReflTransGen (Adj T) q p := by
    intro q hq
    obtain ⟨p, hp, hd⟩ := EX.1 hq
    rw [EB] at hd
    refine ⟨p, hp, ?_⟩
    have hm : (p.1, q.2) ∈ T := by
      rw [EX]; exact ⟨p, hp, by rw [EB]; omega⟩
    have s1 : ReflTransGen (Adj T) q (p.1, q.2) := by
      by_cases h : q.1 = p.1
      · have : q = (p.1, q.2) := Prod.ext h rfl
        rw [← this]
      · exact ReflTransGen.single ⟨hq, hm, by rw [EE]; omega⟩
    have s2 : ReflTransGen (Adj T) (p.1, q.2) p := by
      by_cases h : q.2 = p.2
      · have : (p.1, q.2) = p := Prod.ext rfl h
        rw [this]
      · exact ReflTransGen.single ⟨hm, sub hp, by rw [EE]; omega⟩
    exact s1.trans s2
  refine ⟨?_, ?_⟩
  · obtain ⟨p, hp⟩ := hs.1; exact ⟨p, sub hp⟩
  · intro a ha b hb
    obtain ⟨pa, hpa, ha'⟩ := toC a ha
    obtain ⟨pb, hpb, hb'⟩ := toC b hb
    exact (ha'.trans (lift _ _ (hs.2 pa hpa pb hpb))).trans (RS hb')

theorem AR (d : ℕ) : ∀ (e : ℕ) (u0 v0 : ℤ) (s : Z),
    (∀ p ∈ s, u0 ≤ p.1 + p.2 ∧ p.1 + p.2 < u0 + d ∧ v0 ≤ p.1 - p.2 ∧ p.1 - p.2 < v0 + e) →
    2 * s.card ≤ d * e + 1 := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro e u0 v0 s hs
  rcases Nat.lt_or_ge d 2 with hd | hd
  · interval_cases d
    · have : s = ∅ := eq_empty_of_forall_notMem fun p hp => by have := hs p hp; omega
      simp [this]
    · have := CI (fun p : Cell => (p.1 - p.2 - v0) / 2) 0 ((e - 1) / 2) (fun p hp => by
          have := hs p hp; omega) fun p hp q hq he => by
        have := hs p hp; have := hs q hq; exact Prod.ext (by omega) (by omega)
      omega
  · obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
    have := card_filter_add_card_filter_not (s := s) (fun p : Cell => p.1 + p.2 < u0 + 2)
    have := CI (S := s.filter fun p : Cell => p.1 + p.2 < u0 + 2) (fun p : Cell => p.1 - p.2) v0 (v0 + e - 1) (fun p hp => by
        have := hs p (mem_filter.1 hp).1; omega) fun p hp q hq he => by
      have := hs p (mem_filter.1 hp).1; have := hs q (mem_filter.1 hq).1
      have := (mem_filter.1 hp).2; have := (mem_filter.1 hq).2
      exact Prod.ext (by omega) (by omega)
    have := ih k (by omega) e (u0 + 2) v0 (s.filter fun p : Cell => ¬ p.1 + p.2 < u0 + 2)
      fun p hp => by have := hs p (mem_filter.1 hp).1; have := (mem_filter.1 hp).2; omega
    have : (k + 2) * e = k * e + 2 * e := by ring
    omega

theorem LW {s : Z} (hs : Connected s) :
    a261491 s.card + 8 ≤ sitePerimeter (expand s bufferSteps) := by
  obtain ⟨mu, hmu, hmu'⟩ := exists_max_image s (dot (1, 1)) hs.1
  obtain ⟨nu, hnu, hnu'⟩ := exists_max_image s (dot (-1, -1)) hs.1
  obtain ⟨mv, hmv, hmv'⟩ := exists_max_image s (dot (1, -1)) hs.1
  obtain ⟨nv, hnv, hnv'⟩ := exists_max_image s (dot (-1, 1)) hs.1
  have m : ∀ p ∈ s, ∀ δ ∈ bufferSteps, (p.1 + δ.1, p.2 + δ.2) ∈ expand s bufferSteps :=
    fun p hp δ hδ => EX.2 ⟨p, hp, by simpa using hδ⟩
  have := L2 (CE hs) _ _ _ _ (m mu hmu (1, 1) (by decide)) (m nu hnu (-1, -1) (by decide))
    (m mv hmv (1, -1) (by decide)) (m nv hnv (-1, 1) (by decide))
  have := hmu' nu hnu
  have := hmv' nv hnv
  simp only [dot] at *
  obtain ⟨d, hd⟩ : ∃ d : ℕ, (d : ℤ) = mu.1 + mu.2 - nu.1 - nu.2 + 1 := ⟨_, (Int.toNat_of_nonneg (by omega))⟩
  obtain ⟨e, he⟩ : ∃ e : ℕ, (e : ℤ) = mv.1 - mv.2 - nv.1 + nv.2 + 1 := ⟨_, (Int.toNat_of_nonneg (by omega))⟩
  have := AR d e (nu.1 + nu.2) (nv.1 - nv.2) s fun p hp => by
    have := hmu' p hp; have := hnu' p hp; have := hmv' p hp; have := hnv' p hp
    omega
  have : 4 * (d * e) ≤ (d + e) * (d + e) := by nlinarith [sq_nonneg ((d : ℤ) - e)]
  have : 0 < (d + e) * (d + e) := by nlinarith
  have := Nat.sqrt_lt.2 (show 8 * s.card - 5 < (d + e) * (d + e) by omega)
  unfold a261491
  omega


theorem SA {s : Z} {a b a' b' : ℤ} (h1 : (a, b) ∈ s) (h2 : (a', b') ∈ s)
    (h : (a' - a = 1 ∧ b' - b = 0) ∨ (a' - a = -1 ∧ b' - b = 0) ∨
      (a' - a = 0 ∧ b' - b = 1) ∨ (a' - a = 0 ∧ b' - b = -1)) :
    ReflTransGen (Adj s) (a, b) (a', b') :=
  ReflTransGen.single ⟨h1, h2, (EE _ _).2 h⟩

def Rd (d e : ℕ) : Z :=
  ((range ((d + 1) / 2) ×ˢ range ((e + 1) / 2)).image
      fun ij : ℕ × ℕ => ((ij.1 : ℤ) + ij.2, (ij.1 : ℤ) - ij.2)) ∪
  ((range (d / 2) ×ˢ range (e / 2)).image
      fun ij : ℕ × ℕ => ((ij.1 : ℤ) + ij.2 + 1, (ij.1 : ℤ) - ij.2))

theorem MR' {d e : ℕ} (x y : ℤ) :
    (x, y) ∈ Rd d e ↔ 0 ≤ x + y ∧ x + y < d ∧ 0 ≤ x - y ∧ x - y < e := by
  constructor
  · intro h
    simp only [Rd, mem_union, mem_image, mem_product, mem_range] at h
    rcases h with ⟨⟨i, j⟩, ⟨hi, hj⟩, he⟩ | ⟨⟨i, j⟩, ⟨hi, hj⟩, he⟩ <;>
      simp only [Prod.mk.injEq] at he <;> omega
  · intro h
    rw [Rd, mem_union]
    rcases Int.emod_two_eq_zero_or_one (x + y) with hp | hp
    · left
      rw [mem_image]
      refine ⟨(((x + y) / 2).toNat, ((x - y) / 2).toNat), ?_, ?_⟩
      · rw [mem_product, mem_range, mem_range]; omega
      · simp only [Prod.mk.injEq]; omega
    · right
      rw [mem_image]
      refine ⟨(((x + y) / 2).toNat, ((x - y) / 2).toNat), ?_, ?_⟩
      · rw [mem_product, mem_range, mem_range]; omega
      · simp only [Prod.mk.injEq]; omega

theorem MR {d e : ℕ} {p : Cell} :
    p ∈ Rd d e ↔ 0 ≤ p.1 + p.2 ∧ p.1 + p.2 < d ∧ 0 ≤ p.1 - p.2 ∧ p.1 - p.2 < e := by
  obtain ⟨x, y⟩ := p; exact MR' x y

theorem CD (d e : ℕ) :
    (Rd d e).card = (d + 1) / 2 * ((e + 1) / 2) + d / 2 * (e / 2) := by
  have i1 : Function.Injective fun ij : ℕ × ℕ => ((ij.1 : ℤ) + ij.2, (ij.1 : ℤ) - ij.2) := by
    intro a b h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (by omega) (by omega)
  have i2 : Function.Injective
      fun ij : ℕ × ℕ => ((ij.1 : ℤ) + ij.2 + 1, (ij.1 : ℤ) - ij.2) := by
    intro a b h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (by omega) (by omega)
  have dj : Disjoint ((range ((d + 1) / 2) ×ˢ range ((e + 1) / 2)).image
      fun ij : ℕ × ℕ => ((ij.1 : ℤ) + ij.2, (ij.1 : ℤ) - ij.2))
      ((range (d / 2) ×ˢ range (e / 2)).image
      fun ij : ℕ × ℕ => ((ij.1 : ℤ) + ij.2 + 1, (ij.1 : ℤ) - ij.2)) := by
    rw [disjoint_left]
    intro p h1 h2
    rw [mem_image] at h1 h2
    obtain ⟨⟨i, j⟩, _, rfl⟩ := h1
    obtain ⟨⟨i', j'⟩, _, h⟩ := h2
    simp only [Prod.mk.injEq] at h
    omega
  rw [Rd, card_union_of_disjoint dj, card_image_of_injective _ i1, card_image_of_injective _ i2,
    card_product, card_product, card_range, card_range, card_range, card_range]

theorem PC {s : Z} (c : Cell) (hc : c ∈ s) (g : Cell → ℕ)
    (h : ∀ p ∈ s, p ≠ c → ∃ q ∈ s, (q.1 - p.1, q.2 - p.2) ∈ edgeSteps ∧ g q < g p) :
    Connected s := by
  have key : ∀ k, ∀ p ∈ s, g p = k → ReflTransGen (Adj s) p c := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    intro p hp hk
    by_cases e : p = c
    · rw [e]
    obtain ⟨q, hq, hd, hg⟩ := h p hp e
    exact (ReflTransGen.single ⟨hp, hq, hd⟩).trans (ih _ (by omega) q hq rfl)
  exact ⟨⟨c, hc⟩, fun a ha b hb => (key _ a ha rfl).trans (RS (key _ b hb rfl))⟩

theorem RC {d e : ℕ} (hde : (2 ≤ d ∧ 2 ≤ e) ∨ (d = 1 ∧ e = 1)) : Connected (Rd d e) := by
  refine PC (0, 0) (MR.2 (by omega)) (fun p => (6 * p.1 + 2 * max p.2 (-p.2)).toNat) ?_
  rintro ⟨x, y⟩ hp hne
  have := MR.1 hp
  have : ¬ (x = 0 ∧ y = 0) := fun h => hne (by rw [h.1, h.2])
  simp only at *
  by_cases h1 : 1 ≤ x + y ∧ 1 ≤ x - y
  · exact ⟨(x - 1, y), MR.2 (by omega), (EE _ _).2 (by omega), by omega⟩
  by_cases h2 : x + y = 0
  · exact ⟨(x, y + 1), MR.2 (by omega), (EE _ _).2 (by omega), by omega⟩
  · exact ⟨(x, y - 1), MR.2 (by omega), (EE _ _).2 (by omega), by omega⟩

abbrev deep (d e : ℕ) (p : Cell) : Prop :=
  2 ≤ p.1 + p.2 ∧ p.1 + p.2 + 2 < d ∧ 2 ≤ p.1 - p.2 ∧ p.1 - p.2 + 2 < e

abbrev far (p q : Cell) : Prop :=
  2 ≤ p.1 - q.1 ∨ 2 ≤ q.1 - p.1 ∨ 2 ≤ p.2 - q.2 ∨ 2 ≤ q.2 - p.2

abbrev OK (d e : ℕ) (X : Z) := ((2 ≤ d ∧ 2 ≤ e) ∨ (d = 1 ∧ e = 1)) ∧ (∀ p ∈ X, deep d e p) ∧ ∀ p ∈ X, ∀ q ∈ X, p ≠ q → far p q

theorem RG {d e : ℕ} {X : Z} (hO : OK d e X) {p : Cell} (hp : p ∈ X) (r : Cell)
    (h1 : -1 ≤ r.1 - p.1) (h2 : r.1 - p.1 ≤ 1) (h3 : -1 ≤ r.2 - p.2) (h4 : r.2 - p.2 ≤ 1)
    (h5 : ¬ (r.1 = p.1 ∧ r.2 = p.2)) : r ∈ Rd d e \ X := by
  have hd := hO.2.1 p hp
  unfold deep at hd
  refine mem_sdiff.2 ⟨MR.2 (by omega), fun hq => ?_⟩
  have := hO.2.2 p hp r hq fun e => h5 ⟨by rw [e], by rw [e]⟩
  unfold far at this
  omega

theorem RN {d e : ℕ} {X : Z} (hO : OK d e X) {p : Cell} (hp : p ∈ X) (k : ℕ) :
    ∀ r : Cell, -1 ≤ r.1 - p.1 → r.1 - p.1 ≤ 1 → -1 ≤ r.2 - p.2 → r.2 - p.2 ≤ 1 →
    ¬ (r.1 = p.1 ∧ r.2 = p.2) → 2 - (r.1 - p.1) - (r.2 - p.2) ≤ k →
    ReflTransGen (Adj (Rd d e \ X)) r (p.1 + 1, p.2 + 1) := by
  induction k with
  | zero =>
    intro r _ h2 _ h4 _ h
    rw [show r = (p.1 + 1, p.2 + 1) from Prod.ext (by omega) (by omega)]
  | succ k ih =>
    intro r h1 h2 h3 h4 h5 h
    by_cases c0 : r.1 = p.1 + 1 ∧ r.2 = p.2 + 1
    · rw [show r = (p.1 + 1, p.2 + 1) from Prod.ext c0.1 c0.2]
    have M := RG hO hp
    by_cases c : r.2 < p.2 + 1 ∧ ¬ (r.1 = p.1 ∧ r.2 + 1 = p.2)
    · exact (ReflTransGen.single (show Adj _ r (r.1, r.2 + 1) from ⟨M r h1 h2 h3 h4 h5,
        M (r.1, r.2 + 1) h1 h2 (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega),
        (EE _ _).2 (by dsimp only; omega)⟩)).trans (ih (r.1, r.2 + 1) h1 h2 (by dsimp only; omega)
        (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega))
    · exact (ReflTransGen.single (show Adj _ r (r.1 + 1, r.2) from ⟨M r h1 h2 h3 h4 h5,
        M (r.1 + 1, r.2) (by dsimp only; omega) (by dsimp only; omega) h3 h4 (by dsimp only; omega),
        (EE _ _).2 (by dsimp only; omega)⟩)).trans (ih (r.1 + 1, r.2) (by dsimp only; omega)
        (by dsimp only; omega) h3 h4 (by dsimp only; omega) (by dsimp only; omega))

theorem CM {d e : ℕ} {X : Z} (hO : OK d e X) :
    Connected (Rd d e \ X) := by
  refine ⟨⟨(0, 0), mem_sdiff.2 ⟨MR.2 (by omega), fun h => ?_⟩⟩, fun x hx y hy => ?_⟩
  · have := hO.2.1 _ h
    unfold deep at this
    simp only at this
    omega
  have hx' := mem_sdiff.1 hx
  have key : ∀ z, ReflTransGen (Adj (Rd d e)) x z →
      (z ∉ X → ReflTransGen (Adj (Rd d e \ X)) x z) ∧
      (z ∈ X → ReflTransGen (Adj (Rd d e \ X)) x (z.1 + 1, z.2 + 1)) := by
    intro z hz
    induction hz with
    | refl => exact ⟨fun _ => ReflTransGen.refl, fun h => absurd h hx'.2⟩
    | @tail z z' _ hzz' ih =>
      obtain ⟨hzR, hz'R, hd⟩ := hzz'
      have hd' := (EE _ _).1 hd
      constructor
      · intro hz'X
        by_cases hzX : z ∈ X
        · exact (ih.2 hzX).trans (RS (RN hO hzX 4 z' (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega)))
        · exact (ih.1 hzX).tail ⟨mem_sdiff.2 ⟨hzR, hzX⟩, mem_sdiff.2 ⟨hz'R, hz'X⟩, hd⟩
      · intro hz'X
        by_cases hzX : z ∈ X
        · have := hO.2.2 z hzX z' hz'X fun h => by rw [h] at hd'; omega
          unfold far at this
          omega
        · exact (ih.1 hzX).trans (RN hO hz'X 4 z (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega))
  exact (key y ((RC hO.1).2 x hx'.1 y (mem_sdiff.1 hy).1)).1 (mem_sdiff.1 hy).2

def oct (d e : ℕ) (q : Cell) : Prop :=
  -2 ≤ q.1 + q.2 ∧ q.1 + q.2 ≤ (d : ℤ) + 1 ∧ -2 ≤ q.1 - q.2 ∧ q.1 - q.2 ≤ (e : ℤ) + 1 ∧
  -1 ≤ q.1 ∧ 2 * q.1 ≤ (d : ℤ) + e ∧ -2 * q.2 ≤ (e : ℤ) + 1 ∧ 2 * q.2 ≤ (d : ℤ) + 1

instance (d e : ℕ) : DecidablePred (oct d e) := fun q => by unfold oct; infer_instance

theorem NR {d e : ℕ} (hde : (2 ≤ d ∧ 2 ≤ e) ∨ (d = 1 ∧ e = 1)) (x y : ℤ)
    (ho : oct d e (x, y)) :
    ∃ p ∈ Rd d e, -1 ≤ x - p.1 ∧ x - p.1 ≤ 1 ∧ -1 ≤ y - p.2 ∧ y - p.2 ≤ 1 := by
  simp only [oct] at ho
  obtain ⟨u, hu⟩ : ∃ u : ℤ, u = max 0 (min (x + y) ((d : ℤ) - 1)) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℤ, v = max 0 (min (x - y) ((e : ℤ) - 1)) := ⟨_, rfl⟩
  by_cases hA : (u + v) % 2 = 0
  · exact ⟨((u + v) / 2, (u - v) / 2), (MR' _ _).2 (by omega), by omega⟩
  by_cases hB : 1 ≤ v
  · exact ⟨((u + v - 1) / 2, (u - v + 1) / 2), (MR' _ _).2 (by omega), by omega⟩
  · exact ⟨((u + 1) / 2, (u - 1) / 2), (MR' _ _).2 (by omega), by omega⟩

theorem MT {d e : ℕ} {X : Z} (hO : OK d e X) (q : Cell) :
    q ∈ expand (Rd d e \ X) bufferSteps ↔ oct d e q := by
  constructor
  · intro h
    obtain ⟨p, hp, hd⟩ := EX.1 h
    have hp' := MR.1 (mem_sdiff.1 hp).1
    rw [EB] at hd
    simp only [oct]
    omega
  · intro ho
    obtain ⟨x, y⟩ := q
    obtain ⟨p, hp, hpq⟩ := NR hO.1 x y ho
    rw [EX]
    by_cases hpX : p ∈ X
    · by_cases hq : x = p.1 ∧ y = p.2
      · exact ⟨(p.1 + 1, p.2), RG hO hpX _ (by dsimp only; omega) (by dsimp only; omega)
          (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega), by rw [EB]; omega⟩
      · exact ⟨(x, y), RG hO hpX _ (by dsimp only; omega) (by dsimp only; omega)
          (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega), by rw [EB]; omega⟩
    · exact ⟨p, mem_sdiff.2 ⟨hp, hpX⟩, by rw [EB]; omega⟩

theorem BC {d e : ℕ} {T : Z} (hT : ∀ q, q ∈ T ↔ oct d e q) :
    sitePerimeter T ≤ d + e + 10 := by
  unfold sitePerimeter
  set B := expand T edgeSteps \ T
  have hB : ∀ q ∈ B, ¬ oct d e q ∧ (oct d e (q.1 + -1, q.2) ∨ oct d e (q.1 + 1, q.2) ∨
      oct d e (q.1, q.2 + -1) ∨ oct d e (q.1, q.2 + 1)) := by
    intro q hq
    obtain ⟨h, h'⟩ := mem_sdiff.1 hq
    obtain ⟨p, hp, hd⟩ := EX.1 h
    rw [hT] at hp h'
    refine ⟨h', ?_⟩
    rcases (EE _ _).1 hd with h | h | h | h
    · left; rwa [show (q.1 + -1, q.2) = p from Prod.ext (by omega) (by omega)]
    · right; left; rwa [show (q.1 + 1, q.2) = p from Prod.ext (by omega) (by omega)]
    · right; right; left; rwa [show (q.1, q.2 + -1) = p from Prod.ext (by omega) (by omega)]
    · right; right; right; rwa [show (q.1, q.2 + 1) = p from Prod.ext (by omega) (by omega)]
  have hv : ∀ c : ℤ, c = 1 ∨ c = -1 → (B.filter fun q => oct d e (q.1, q.2 + c)).card ≤
      ((d + e : ℤ) / 2 + 1 - -1).toNat := fun c hc =>
    CI Prod.fst _ _ (fun q hq => by have := (mem_filter.1 hq).2; unfold oct at this; omega)
      fun q hq q' hq' h => by
        have := (hB q (mem_filter.1 hq).1).1; have := (hB q' (mem_filter.1 hq').1).1
        have := (mem_filter.1 hq).2; have := (mem_filter.1 hq').2
        unfold oct at *; exact Prod.ext h (by omega)
  have hh : ∀ c : ℤ, c = 1 ∨ c = -1 → (B.filter fun q => ¬ oct d e (q.1, q.2 + -1) ∧
      ¬ oct d e (q.1, q.2 + 1) ∧ oct d e (q.1 + c, q.2)).card ≤
      ((if c = 1 then 1 else (d + 1 - (d + e : ℤ) / 2)) + 1 -
        (if c = 1 then -1 else (d + e : ℤ) / 2 - e - 1)).toNat := fun c hc =>
    CI Prod.snd _ _ (fun q hq => by
        have := (hB q (mem_filter.1 hq).1).1; have := (mem_filter.1 hq).2
        unfold oct at *; split_ifs <;> omega)
      fun q hq q' hq' h => by
        have := (hB q (mem_filter.1 hq).1).1; have := (hB q' (mem_filter.1 hq').1).1
        have := (mem_filter.1 hq).2.2.2; have := (mem_filter.1 hq').2.2.2
        unfold oct at *; exact Prod.ext (by omega) h
  have cover : B ⊆ ((B.filter fun q => oct d e (q.1, q.2 + -1)) ∪
      (B.filter fun q => oct d e (q.1, q.2 + 1))) ∪
      ((B.filter fun q => ¬ oct d e (q.1, q.2 + -1) ∧ ¬ oct d e (q.1, q.2 + 1) ∧
        oct d e (q.1 + -1, q.2)) ∪
      (B.filter fun q => ¬ oct d e (q.1, q.2 + -1) ∧ ¬ oct d e (q.1, q.2 + 1) ∧
        oct d e (q.1 + 1, q.2))) := by
    intro q hq
    obtain ⟨_, h⟩ := hB q hq
    simp only [mem_union, mem_filter, hq, true_and]
    tauto
  have := (card_le_card cover).trans ((card_union_le _ _).trans
    (add_le_add (card_union_le _ _) (card_union_le _ _)))
  have := hv 1 (by simp)
  have := hv (-1) (by simp)
  have := hh 1 (by simp)
  have := hh (-1) (by simp)
  simp only [if_true, show (-1 : ℤ) ≠ 1 by omega, if_false] at *
  omega

theorem BD {d e : ℕ} {X : Z} (hO : OK d e X) :
    Connected (Rd d e \ X) ∧
      (Rd d e \ X).card + X.card = (d + 1) / 2 * ((e + 1) / 2) + d / 2 * (e / 2) ∧
      sitePerimeter (expand (Rd d e \ X) bufferSteps) ≤ d + e + 10 := by
  refine ⟨CM hO, ?_, BC (MT hO)⟩
  have hsub : X ⊆ Rd d e := by
    intro p hp
    have := hO.2.1 p hp
    unfold deep at this
    rw [MR]; omega
  rw [card_sdiff_add_card_eq_card hsub, CD]



abbrev G (n : ℕ) := ∃ s : Z, Connected s ∧ s.card = n ∧ sitePerimeter (expand s bufferSteps) ≤ a261491 n + 8

theorem AG {n k : ℕ} (h : k * k ≤ 8 * n - 5) : 3 + k ≤ a261491 n := by
  unfold a261491; have := Nat.le_sqrt.2 h; omega

theorem AO {n : ℕ} (d e : ℕ) (X : Z)
    (h : OK d e X ∧ (d + 1) / 2 * ((e + 1) / 2) + d / 2 * (e / 2) = n + X.card ∧ (d + e - 1) * (d + e - 1) ≤ 8 * n - 5 := by decide) :
    G n := by
  obtain ⟨h1, h2, h3⟩ := BD h.1
  have := AG h.2.2
  exact ⟨_, h1, by omega, by omega⟩


def s7 : Z := {(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1)}

set_option maxRecDepth 100000 in
theorem A7 : G 7 := by
  have hA : 3 + 7 ≤ a261491 7 := AG (by norm_num)
  have hsp : sitePerimeter (expand s7 bufferSteps) = 18 := by unfold s7; decide
  exact ⟨s7, PC (0, 0) (by decide) (fun p => (p.1 + p.2).toNat) (by unfold s7; decide),
    by decide, by omega⟩

theorem AS' (n : ℕ) (hn : 0 < n) (h30 : n < 30) :
    G n := by
  interval_cases n
  exacts [AO 1 1 ∅, AO 2 2 ∅, AO 3 2 ∅, AO 4 2 ∅, AO 3 3 ∅, AO 4 3 ∅, A7, AO 4 4 ∅, AO 6 3 ∅, AO 5 4 ∅, AO 7 3 ∅, AO 5 5 {(2, 0)}, AO 5 5 ∅, AO 6 5 {(2, 0)}, AO 6 5 ∅, AO 8 4 ∅, AO 6 6 {(2, 0)}, AO 6 6 ∅, AO 8 5 {(2, 0)}, AO 7 6 {(2, 0)}, AO 7 6 ∅, AO 9 5 {(2, 0)}, AO 7 7 {(2, 0), (4, 0)}, AO 7 7 {(2, 0)}, AO 7 7 ∅, AO 8 7 {(2, 0), (4, 0)}, AO 8 7 {(2, 0)}, AO 8 7 ∅, AO 10 6 {(2, 0)}]

theorem AB (n : ℕ) (h30 : 30 ≤ n) :
    G n := by
  obtain ⟨r, hr⟩ : ∃ r, r = Nat.sqrt (8 * n - 5) := ⟨_, rfl⟩
  have hr1 : r * r ≤ 8 * n - 5 := hr ▸ Nat.sqrt_le _
  have : 8 * n - 5 < (r + 1) * (r + 1) := hr ▸ Nat.lt_succ_sqrt _
  have : 15 ≤ r := hr ▸ Nat.le_sqrt.2 (by omega)
  obtain ⟨j, t, hm, ht⟩ : ∃ j t, r + 1 = 4 * j + t ∧ t < 4 := ⟨_, _, (Nat.div_add_mod _ 4).symm, Nat.mod_lt _ (by omega)⟩
  obtain ⟨d, hd⟩ : ∃ d, d = (r + 2) / 2 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = (r + 1) / 2 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = (d + 1) / 2 * ((e + 1) / 2) + d / 2 * (e / 2) := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = min (c - n) ((e - 3) / 2) := ⟨_, rfl⟩
  have : j = 4 → j * j = 16 := by rintro rfl; rfl
  have : (r + 1) * (r + 1) = 16 * (j * j) + 8 * t * j + t * t := by rw [hm]; ring
  have : r * r + 2 * r + 1 = (r + 1) * (r + 1) := by ring
  have key : n ≤ c ∧ 3 ≤ e ∧ e ≤ d ∧ (c - n - k = 0 ∨ 2 * (c - n - k) + 6 < d) := by
    interval_cases t
    · rw [show (d + 1) / 2 = j by omega, show (e + 1) / 2 = j by omega, show d / 2 = j by omega,
        show e / 2 = j by omega] at hc
      omega
    · rw [show (d + 1) / 2 = j + 1 by omega, show (e + 1) / 2 = j by omega,
        show d / 2 = j by omega, show e / 2 = j by omega, add_mul] at hc
      omega
    · rw [show (d + 1) / 2 = j + 1 by omega, show (e + 1) / 2 = j + 1 by omega,
        show d / 2 = j by omega, show e / 2 = j by omega, add_mul, mul_add, mul_add] at hc
      omega
    · rw [show (d + 1) / 2 = j + 1 by omega, show (e + 1) / 2 = j + 1 by omega,
        show d / 2 = j + 1 by omega, show e / 2 = j by omega, add_mul, mul_add, mul_add, add_mul] at hc
      omega
  have dj : Disjoint ((range k).image fun i : ℕ => (2 + 2 * (i : ℤ), (0 : ℤ)))
      ((range (c - n - k)).image fun i : ℕ => (4 + 2 * (i : ℤ), (2 : ℤ))) :=
    disjoint_left.2 fun p h1 h2 => by
      obtain ⟨i, _, rfl⟩ := mem_image.1 h1
      obtain ⟨i', _, h⟩ := mem_image.1 h2
      simp only [Prod.mk.injEq] at h
      omega
  refine AO d e (((range k).image fun i : ℕ => (2 + 2 * (i : ℤ), (0 : ℤ))) ∪
    (range (c - n - k)).image fun i : ℕ => (4 + 2 * (i : ℤ), (2 : ℤ))) ⟨⟨Or.inl ⟨by omega, by omega⟩, fun p hp => ?_, fun p hp q hq hne => ?_⟩, ?_, ?_⟩
  · unfold deep
    rcases mem_union.1 hp with h | h <;> obtain ⟨i, hi, rfl⟩ := mem_image.1 h <;>
      rw [mem_range] at hi <;> dsimp only <;> omega
  · by_contra h
    unfold far at h
    rcases mem_union.1 hp with hp | hp <;> obtain ⟨i, hi, rfl⟩ := mem_image.1 hp <;>
      rcases mem_union.1 hq with hq | hq <;> obtain ⟨i', hi', rfl⟩ := mem_image.1 hq <;>
      exact hne (Prod.ext (by dsimp only at h ⊢ <;> omega) (by dsimp only at h ⊢ <;> omega))
  · rw [card_union_of_disjoint dj, card_image_of_injective _ fun a b h => by
        simp only [Prod.mk.injEq] at h; omega, card_image_of_injective _ fun a b h => by
        simp only [Prod.mk.injEq] at h; omega, card_range, card_range]
    omega
  · rw [show d + e - 1 = r by omega]
    exact hr1

theorem MP : ∀ n : ℕ, 0 < n → IsLeast (wallSizes true n) (a261491 n + 8) := by
  intro n hn
  refine ⟨?_, ?_⟩
  · obtain ⟨s, hc, hcard, hsp⟩ := if h : n < 30 then AS' n hn h else AB n (by omega)
    refine ⟨s, hc, hcard, ?_⟩
    have := LW hc
    rw [hcard] at this
    simp only [if_true]
    omega
  · rintro w ⟨s, hc, hcard, rfl⟩
    have := LW hc
    rw [hcard] at this
    simpa using this

end A275113

theorem OMA.solution : type_of% @OMA.S_oeis_a275113.main := fun _ => A275113.MP
