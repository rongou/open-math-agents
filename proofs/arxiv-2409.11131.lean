import OMAStatements.S_arxiv_2409_11131

open OMA.S_arxiv_2409_11131

namespace PayneWitness

 instance : Fact (Nat.Prime 7) := ⟨by decide⟩

 abbrev F := ZMod 7
 abbrev P := F × F × F
 abbrev D := Option (Option F)

 def shift (p q : P) : P :=
  (p.1 + q.1, p.2.1 + q.2.1, p.2.2 + q.2.2 + p.1*q.2.1 - p.2.1*q.1)

 def neg (p : P) : P := (-p.1, -p.2.1, -p.2.2)

 def ray : D → F → P
  | none, t => (0, 0, t)
  | some none, t => (0, t, 0)
  | some (some m), t => (t, m*t, 0)

 def line (p : P) (d : D) : Set P := Set.range fun t => shift p (ray d t)
 def blocks : Set (Set P) := {l | ∃ p d, l = line p d}

 lemma assoc (p q r : P) : shift (shift p q) r = shift p (shift q r) := by
  ext <;> simp [shift] <;> ring

 lemma cancel (p q : P) : shift (neg p) (shift p q) = q := by
  ext <;> simp [neg, shift] <;> ring

 lemma uncancel (p q : P) : shift p (shift (neg p) q) = q := by
  ext <;> simp [neg, shift] <;> ring

 lemma shift_inj (p : P) : Function.Injective (shift p) := by
  intro a b e
  simpa only [cancel] using congrArg (shift (neg p)) e

 lemma ray_add (d : D) (s t : F) : shift (ray d s) (ray d t) = ray d (s+t) := by
  rcases d with _ | (_ | m) <;> ext <;> simp [shift, ray] <;> ring

 lemma on_zero (p : P) (d : D) : shift p (ray d 0) = p := by
  rcases d with _ | (_ | m) <;> ext <;> simp [shift, ray]

 lemma ray_inj (d : D) : Function.Injective (ray d) := by
  rcases d with _ | (_ | m) <;> intro s t h <;> simp_all [ray]

 lemma rebase (p : P) (d : D) (t : F) : line (shift p (ray d t)) d = line p d := by
  ext x
  change (∃ s, shift (shift p (ray d t)) (ray d s) = x) ↔ ∃ s, shift p (ray d s) = x
  constructor
  · rintro ⟨s,rfl⟩
    exact ⟨t+s, by rw [assoc, ray_add]⟩
  · rintro ⟨s,rfl⟩
    exact ⟨s-t, by rw [assoc, ray_add]; simp⟩

 lemma thin (d e : D) (s t : F) (h : ray d s = ray e t) (hn : s ≠ 0) : d = e := by
  have hh : ∀ (i j : D) (x y : F), ray i x = ray j y → x ≠ 0 → i = j := by
    decide +kernel
  exact hh d e s t h hn

 def near (a b : P) : Prop :=
  (a.1 = b.1 ∧ a.2.1 = b.2.1) ∨
    b.2.2 - a.2.2 = a.1 * b.2.1 - a.2.1 * b.1

 instance (a b : P) : Decidable (near a b) := by unfold near; infer_instance

 lemma near_shift (p a b : P) : near (shift p a) (shift p b) ↔ near a b := by
  unfold near shift
  simp only [add_right_inj]
  constructor <;> rintro (h | h)
  · exact Or.inl h
  · right
    linear_combination h
  · exact Or.inl h
  · right
    linear_combination h

 lemma at_origin (x : P) : near (0,0,0) x ↔ ∃ d t, ray d t = x := by
  rcases x with ⟨x,y,z⟩
  change ((0 = x ∧ 0 = y) ∨ z - 0 = 0*y-0*x) ↔ _
  simp only [sub_zero, zero_mul, sub_self]
  constructor
  · rintro (⟨rfl,rfl⟩ | rfl)
    · exact ⟨none,z,rfl⟩
    · by_cases hx : x = 0
      · subst x
        exact ⟨some none,y,rfl⟩
      · exact ⟨some (some (y/x)), x, by simp [ray, hx]⟩
  · rintro ⟨(_ | (_ | m)),t,h⟩ <;> simp_all [ray] <;> grind

 lemma shift_zero (p : P) : shift p (0,0,0) = p := by
  ext <;> simp [shift]

 lemma col_iff (p q : P) : Col blocks p q ↔ near p q := by
  constructor
  · rintro (rfl | ⟨l,⟨a,d,rfl⟩,⟨s,hs⟩,hq⟩)
    · exact Or.inl ⟨rfl,rfl⟩
    · subst p
      rw [← rebase a d s] at hq
      obtain ⟨t,rfl⟩ := hq
      simpa only [shift_zero] using (near_shift (shift a (ray d s)) (0,0,0) (ray d t)).2 ((at_origin _).2 ⟨d,t,rfl⟩)
  · intro h
    have hz : near (0,0,0) (shift (neg p) q) := (near_shift p _ _).1 (by simpa only [shift_zero,uncancel] using h)
    obtain ⟨d,t,ht⟩ := (at_origin _).1 hz
    exact Or.inr ⟨line p d, ⟨p,d,rfl⟩, ⟨0,on_zero p d⟩,
      ⟨t,(congrArg (shift p) ht).trans (uncancel p q)⟩⟩

lemma one_at_origin : ∀ (d : D) (r : P),
    (∀ t, ray d t ≠ r) → ∃! t : F, near r (ray d t) := by
  unfold ExistsUnique
  decide +kernel

 lemma polar_witness : Polar blocks := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro l ⟨p,d,rfl⟩
    let f := fun t => shift p (ray d t)
    have hi : Function.Injective f := (shift_inj p).comp (ray_inj d)
    exact ⟨f 0,⟨0,rfl⟩,f 1,⟨1,rfl⟩,f 2,⟨2,rfl⟩,
      fun h => (by decide : (0:F) ≠ 1) (hi h),fun h => (by decide : (0:F) ≠ 2) (hi h),
      fun h => (by decide : (1:F) ≠ 2) (hi h)⟩
  · rintro l ⟨p,d,rfl⟩ m ⟨q,e,rfl⟩ a ⟨s,hs⟩ ⟨t,ht⟩ b hb hc hne
    have hd : line a d = line p d := hs ▸ rebase p d s
    have he : line a e = line q e := ht ▸ rebase q e t
    rw [← hd] at hb ⊢
    rw [← he] at hc ⊢
    obtain ⟨i,hi⟩ := hb
    obtain ⟨j,hj⟩ := hc
    have hij := (shift_inj a) (hi.trans hj.symm)
    have hi0 : i ≠ 0 := by
      intro h
      subst i
      exact hne ((on_zero _ _).symm.trans hi)
    rw [thin _ _ _ _ hij hi0]
  · intro a
    refine ⟨shift a (1,0,1), ?_⟩
    rw [col_iff]
    have h := near_shift a (0,0,0) (1,0,1)
    rw [shift_zero] at h
    exact fun hc => absurd (h.mp hc) (by decide)
  · rintro x l ⟨p,d,rfl⟩ hx
    left
    let r := shift (neg p) x
    have hr : shift p r = x := uncancel _ _
    have hn : ∀ t, ray d t ≠ r := fun t h => hx ⟨t,(congrArg (shift p) h).trans hr⟩
    obtain ⟨t,ht,hu⟩ := one_at_origin d r hn
    refine ⟨shift p (ray d t), ⟨⟨t,rfl⟩, (col_iff ..).2 ?_⟩, ?_⟩
    · rw [← hr]
      exact (near_shift ..).2 ht
    · rintro y ⟨⟨s,rfl⟩,hc⟩
      rw [col_iff, ← hr] at hc
      rw [hu s ((near_shift ..).1 hc)]

end PayneWitness

open PayneWitness in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2409_11131.main) := by
  intro hall
  obtain ⟨K,_,_,_,_,_,_,charts⟩ := hall P blocks polar_witness
  let p : P := (0,0,0)
  let s : Set P := line p none
  obtain ⟨_,_,_,_,chart,_,hc⟩ := (charts s).1 ⟨p,none,rfl⟩
  have h7 : Nat.card s = 7 := (Nat.card_congr (Equiv.ofInjective
    (fun t : F => shift p (ray none t)) ((shift_inj p).comp (ray_inj none)))).symm.trans
    (by simp [F, Nat.card_eq_fintype_card])
  rw [hc, ← Nat.card_congr (Equiv.ofInjective chart chart.injective)] at h7
  simp only [Nat.card_eq_fintype_card,Fintype.card_option] at h7
  have hs : Fintype.card K = 6 := by omega
  have hpp := FiniteField.isPrimePow_card K
  rw [hs] at hpp
  exact absurd hpp (by decide)
