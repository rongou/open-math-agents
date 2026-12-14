import OMAStatements.S_mo_495475
import Mathlib

-- Credit: @pankajarm

namespace OMA.X495

open OMA.S_mo_495475

theorem finSum_succ {R : Type*} [CommRing R] (n : ℕ) (f : ℕ → R) :
    finSum (n + 1) f = finSum n f + f n := rfl

theorem finSum_eq {R : Type*} [CommRing R] (n : ℕ) (f : ℕ → R) :
    finSum n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [finSum_succ, ih, Finset.sum_range_succ]

theorem finSum_zero' {R : Type*} [CommRing R] (n : ℕ) : finSum n (fun _ => (0 : R)) = 0 := by
  rw [finSum_eq]; simp

theorem finSum_ite {R : Type*} [CommRing R] (n d : ℕ) (f : ℕ → R) :
    finSum n (fun i => if d = i then f i else 0) = if d < n then f d else 0 := by
  rw [finSum_eq, Finset.sum_ite_eq]; simp [Finset.mem_range]

theorem finSum_mapR {R S : Type*} [CommRing R] [CommRing S] (ψ : R →+* S) (n : ℕ) (f : ℕ → R) :
    ψ (finSum n f) = finSum n (fun i => ψ (f i)) := by
  rw [finSum_eq, finSum_eq, map_sum]

theorem finSum_extend {R : Type*} [CommRing R] (N M : ℕ) (hNM : N ≤ M) (f : ℕ → R)
    (hf : ∀ i, N ≤ i → f i = 0) : finSum M f = finSum N f := by
  rw [finSum_eq, finSum_eq]
  symm
  apply Finset.sum_subset
  · intro i hi; simp only [Finset.mem_range] at hi ⊢; omega
  · intro i hi hni; simp only [Finset.mem_range, not_lt] at hi hni; exact hf i hni

theorem homog_comp {R : Type*} [CommRing R] (G : NatGradedRing R) {e : ℕ} {x : R}
    (hx : IsHomog G e x) (d : ℕ) : G.comp d x = if d = e then x else 0 := by
  have := G.comp_comp d e x
  rw [show G.comp e x = x from hx] at this
  exact this

theorem comp_homog {R : Type*} [CommRing R] (G : NatGradedRing R) (d : ℕ) (x : R) :
    IsHomog G d (G.comp d x) := by
  unfold IsHomog; rw [G.comp_comp]; simp

theorem comp_finSum {R : Type*} [CommRing R] (G : NatGradedRing R) (d n : ℕ) (f : ℕ → R) :
    G.comp d (finSum n f) = finSum n (fun i => G.comp d (f i)) := by
  induction n with
  | zero => exact G.comp_zero d
  | succ n ih => rw [finSum_succ, finSum_succ, G.comp_add, ih]

theorem eq_zero_of_comps {R : Type*} [CommRing R] (G : NatGradedRing R) {x : R}
    (h : ∀ d, G.comp d x = 0) : x = 0 := by
  obtain ⟨N, -, hN⟩ := G.exists_degBound x
  rw [← hN]; simp only [h]; exact finSum_zero' N

theorem comp0_mul {R : Type*} [CommRing R] (G : NatGradedRing R) (x y : R) :
    G.comp 0 (x * y) = G.comp 0 x * G.comp 0 y := by
  rw [G.comp_mul]; simp [finSum]

theorem comp_of_pos_homog {R : Type*} [CommRing R] (G : NatGradedRing R) {e : ℕ} {x : R}
    (hx : IsHomog G e x) (he : 1 ≤ e) : G.comp 0 x = 0 := by
  rw [homog_comp G hx, if_neg (by omega)]

def toRH {A R : Type*} [CommRing A] [CommRing R] {G₁ : NatGradedRing A} {G₂ : NatGradedRing R}
    (Φ : GradedRingHom G₁ G₂) : A →+* R where
  toFun := Φ.toFun
  map_one' := Φ.map_one
  map_mul' := Φ.map_mul
  map_zero' := Φ.map_zero
  map_add' := Φ.map_add

theorem toRH_apply {A R : Type*} [CommRing A] [CommRing R] {G₁ : NatGradedRing A}
    {G₂ : NatGradedRing R} (Φ : GradedRingHom G₁ G₂) (x : A) : toRH Φ x = Φ.toFun x := rfl

theorem Phi_sub {A R : Type*} [CommRing A] [CommRing R] {G₁ : NatGradedRing A}
    {G₂ : NatGradedRing R} (Φ : GradedRingHom G₁ G₂) (x y : A) :
    Φ.toFun (x - y) = Φ.toFun x - Φ.toFun y := map_sub (toRH Φ) x y

theorem Phi_neg {A R : Type*} [CommRing A] [CommRing R] {G₁ : NatGradedRing A}
    {G₂ : NatGradedRing R} (Φ : GradedRingHom G₁ G₂) (x : A) :
    Φ.toFun (-x) = -Φ.toFun x := map_neg (toRH Φ) x

theorem Phi_finSum {A R : Type*} [CommRing A] [CommRing R] {G₁ : NatGradedRing A}
    {G₂ : NatGradedRing R} (Φ : GradedRingHom G₁ G₂) (n : ℕ) (f : ℕ → A) :
    Φ.toFun (finSum n f) = finSum n (fun i => Φ.toFun (f i)) := finSum_mapR (toRH Φ) n f

theorem homog_map {A R : Type*} [CommRing A] [CommRing R] {G₁ : NatGradedRing A}
    {G₂ : NatGradedRing R} (Φ : GradedRingHom G₁ G₂) {d : ℕ} {x : A} (hx : IsHomog G₁ d x) :
    IsHomog G₂ d (Φ.toFun x) := by
  unfold IsHomog at *; rw [Φ.map_comp, hx]

theorem hp_finSum {R : Type*} [CommRing R] {G : NatGradedRing R} (q : HomogPrime G) (n : ℕ)
    (f : ℕ → R) (h : ∀ i, i < n → q.mem (f i)) : q.mem (finSum n f) := by
  induction n with
  | zero => exact q.zero_mem
  | succ n ih =>
    rw [finSum_succ]
    exact q.add_mem (ih (fun i hi => h i (by omega))) (h n (by omega))

theorem hp_mul_right {R : Type*} [CommRing R] {G : NatGradedRing R} (q : HomogPrime G) {x : R}
    (r : R) (hx : q.mem x) : q.mem (x * r) := by
  rw [mul_comm]; exact q.mul_mem_left r hx

theorem hp_pow {R : Type*} [CommRing R] {G : NatGradedRing R} (q : HomogPrime G) {x : R}
    (m : ℕ) (hm : 1 ≤ m) (h : q.mem (x ^ m)) : q.mem x := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; simpa using h
    · rw [pow_succ] at h
      rcases q.prime h with h1 | h1
      · exact ih h0 h1
      · exact h1

theorem hp_of_comps {R : Type*} [CommRing R] {G : NatGradedRing R} (q : HomogPrime G) {x : R}
    (h : ∀ d, q.mem (G.comp d x)) : q.mem x := by
  obtain ⟨N, -, hN⟩ := G.exists_degBound x
  rw [← hN]; exact hp_finSum q N _ (fun i _ => h i)

theorem hp_ext {R : Type*} [CommRing R] {G : NatGradedRing R} {q₁ q₂ : HomogPrime G}
    (h : q₁.mem = q₂.mem) : q₁ = q₂ := by
  cases q₁; cases q₂; simp only at h; subst h; rfl

theorem pp_ext {R : Type*} [CommRing R] {G : NatGradedRing R} {p₁ p₂ : ProjPoint G}
    (h : p₁.ideal = p₂.ideal) : p₁ = p₂ := by
  cases p₁; cases p₂; simp only at h; subst h; rfl

theorem subalg_mem {A R : Type*} [CommRing A] [CommRing R] {GA : NatGradedRing A}
    {GR : NatGradedRing R} (Φ : GradedRingHom GA GR) (q : HomogPrime GR)
    (h1 : ∀ s, IsHomog GA 1 s → q.mem (Φ.toFun s)) :
    ∀ x, InDegOneSubalg GA x → ∀ d, 1 ≤ d → q.mem (Φ.toFun (GA.comp d x)) := by
  intro x hx
  induction hx with
  | deg0 hx =>
    intro d hd
    rw [homog_comp GA hx, if_neg (by omega), Φ.map_zero]; exact q.zero_mem
  | deg1 hx =>
    intro d hd
    rw [homog_comp GA hx]
    split_ifs with h
    · exact h1 _ hx
    · rw [Φ.map_zero]; exact q.zero_mem
  | add _ _ ihx ihy =>
    intro d hd
    rw [GA.comp_add, Φ.map_add]; exact q.add_mem (ihx d hd) (ihy d hd)
  | mul _ _ ihx ihy =>
    intro d hd
    rw [GA.comp_mul, Phi_finSum]
    apply hp_finSum
    intro i hi
    rw [Φ.map_mul]
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0
      simp only [Nat.sub_zero]
      exact q.mul_mem_left _ (ihy d hd)
    · exact hp_mul_right q _ (ihx i h0)

theorem part1 : (∀ (X A R : Type) [CommRing A] [CommRing R]
        (GA : NatGradedRing A) (GR : NatGradedRing R)
        (Φ : GradedRingHom GA GR) (E : SectionRingEval X GR),
        GenInDegOne GA → SurjOnDeg Φ 1 →
        (∀ q : ProjPoint GR,
          InProjDom Φ q ↔ ∃ s : A, IsHomog GA 1 s ∧ ¬ q.ideal.mem (Φ.toFun s)) ∧
        (∀ x : X, InStableBaseLocus E x → InBaseLocus E x) ∧
        (∀ (x : X) (hx : ∃ s : R, IsHomog GR 1 s ∧ ¬ (E.vanish x).mem s),
          ∃ (hstable : ∃ d, 1 ≤ d ∧ ∃ s : R, IsHomog GR d s ∧ ¬ (E.vanish x).mem s)
            (hdom : InProjDom Φ ⟨E.vanish x, hstable⟩)
            (hphi : ∃ d, 1 ≤ d ∧ ∃ a : A, IsHomog GA d a ∧ ¬ (pullbackPrime Φ (E.vanish x)).mem a),
            projMap Φ ⟨E.vanish x, hstable⟩ hdom = ⟨pullbackPrime Φ (E.vanish x), hphi⟩) ∧
        (∀ x : X,
          (∃ s : R, IsHomog GR 1 s ∧ ¬ (E.vanish x).mem s) ↔
          ∃ hstable : (∃ d, 1 ≤ d ∧ ∃ s : R, IsHomog GR d s ∧ ¬ (E.vanish x).mem s),
            InProjDom Φ ⟨E.vanish x, hstable⟩)) := by
  intro X A R _ _ GA GR Φ E hgen hsurj
  have dom_iff : ∀ q : ProjPoint GR,
      InProjDom Φ q ↔ ∃ s : A, IsHomog GA 1 s ∧ ¬ q.ideal.mem (Φ.toFun s) := by
    intro q
    constructor
    · rintro ⟨d, hd, f, hf, hnf⟩
      by_contra hcon
      push Not at hcon
      apply hnf
      have := subalg_mem Φ q.ideal hcon f (hgen f) d hd
      rwa [show GA.comp d f = f from hf] at this
    · rintro ⟨s, hs, hns⟩
      exact ⟨1, le_rfl, s, hs, hns⟩
  have hdomx : ∀ x : X, (∃ s : R, IsHomog GR 1 s ∧ ¬ (E.vanish x).mem s) →
      ∃ hstable : (∃ d, 1 ≤ d ∧ ∃ s : R, IsHomog GR d s ∧ ¬ (E.vanish x).mem s),
        InProjDom Φ ⟨E.vanish x, hstable⟩ := by
    rintro x ⟨s, hs, hns⟩
    obtain ⟨a, ha, rfl⟩ := hsurj s hs
    exact ⟨⟨1, le_rfl, _, hs, hns⟩, ⟨1, le_rfl, a, ha, hns⟩⟩
  refine ⟨dom_iff, ?_, ?_, ?_⟩
  · intro x hx s hs; exact hx 1 le_rfl s hs
  · intro x hx
    obtain ⟨hst, hdom⟩ := hdomx x hx
    exact ⟨hst, hdom, hdom, rfl⟩
  · intro x
    constructor
    · exact hdomx x
    · rintro ⟨hst, hdom⟩
      obtain ⟨s, hs, hns⟩ := (dom_iff _).mp hdom
      exact ⟨Φ.toFun s, homog_map Φ hs, hns⟩

theorem rad_mem {R : Type*} [CommRing R] {G : NatGradedRing R} (hrad : RadGenInDegOne G)
    (q : HomogPrime G) (h1 : ∀ s, IsHomog G 1 s → q.mem s) :
    ∀ d, 1 ≤ d → ∀ g, IsHomog G d g → q.mem g := by
  intro d hd g hg
  obtain ⟨m, hm, k, s, c, hs, hsum⟩ := hrad d hd g hg
  apply hp_pow q m hm
  rw [← hsum]
  exact hp_finSum q k _ (fun i hi => hp_mul_right q _ (h1 _ (hs i hi)))

theorem dom_of_rad {A R : Type*} [CommRing A] [CommRing R] {GA : NatGradedRing A}
    {GR : NatGradedRing R} (Φ : GradedRingHom GA GR) (hsurj : SurjOnDeg Φ 1)
    (hrad : RadGenInDegOne GR) (q : ProjPoint GR) : InProjDom Φ q := by
  by_contra hcon
  obtain ⟨d, hd, f, hf, hnf⟩ := q.not_irrelevant
  apply hnf
  apply rad_mem hrad q.ideal _ d hd f hf
  intro s hs
  obtain ⟨a, ha, rfl⟩ := hsurj s hs
  by_contra hna
  exact hcon ⟨1, le_rfl, a, ha, hna⟩

theorem part2 : (∀ (X A R : Type) [CommRing A] [CommRing R]
        (GA : NatGradedRing A) (GR : NatGradedRing R)
        (Φ : GradedRingHom GA GR) (E : SectionRingEval X GR),
        SurjOnDeg Φ 1 → RadGenInDegOne GR →
        (∀ q : ProjPoint GR, InProjDom Φ q) ∧
        (∀ x : X, InStableBaseLocus E x ↔ InBaseLocus E x)) := by
  intro X A R _ _ GA GR Φ E hsurj hrad
  exact ⟨fun q => dom_of_rad Φ hsurj hrad q, fun x =>
    ⟨fun h s hs => h 1 le_rfl s hs, fun h d hd s hs => rad_mem hrad _ h d hd s hs⟩⟩

theorem mem_of_map_eq {A R : Type*} [CommRing A] [CommRing R] {GA : NatGradedRing A}
    {GR : NatGradedRing R} (Φ : GradedRingHom GA GR) (p : HomogPrime GA)
    (hk : ∀ a, Φ.toFun a = 0 → p.mem a) {a b : A} (hab : Φ.toFun b = Φ.toFun a)
    (ha : p.mem a) : p.mem b := by
  have h1 : p.mem (b - a) := hk _ (by rw [Phi_sub, hab, sub_self])
  have := p.add_mem h1 ha
  rwa [sub_add_cancel] at this

def pushPrime {A R : Type*} [CommRing A] [CommRing R] {GA : NatGradedRing A}
    {GR : NatGradedRing R} (Φ : GradedRingHom GA GR) (hs : ∀ y, ∃ x, Φ.toFun x = y)
    (p : HomogPrime GA) (hk : ∀ a, Φ.toFun a = 0 → p.mem a) : HomogPrime GR where
  mem y := ∃ a, Φ.toFun a = y ∧ p.mem a
  zero_mem := ⟨0, Φ.map_zero, p.zero_mem⟩
  add_mem {x y} hx hy := by
    obtain ⟨a, rfl, ha⟩ := hx
    obtain ⟨b, rfl, hb⟩ := hy
    exact ⟨a + b, Φ.map_add a b, p.add_mem ha hb⟩
  neg_mem {x} hx := by
    obtain ⟨a, rfl, ha⟩ := hx
    exact ⟨-a, Phi_neg Φ a, p.neg_mem ha⟩
  mul_mem_left r {x} hx := by
    obtain ⟨a, rfl, ha⟩ := hx
    obtain ⟨b, rfl⟩ := hs r
    exact ⟨b * a, Φ.map_mul b a, p.mul_mem_left b ha⟩
  one_not_mem h := by
    obtain ⟨a, ha, hpa⟩ := h
    exact p.one_not_mem (mem_of_map_eq Φ p hk (by rw [ha, Φ.map_one]) hpa)
  prime {x y} h := by
    obtain ⟨a, ha, hpa⟩ := h
    obtain ⟨b, rfl⟩ := hs x
    obtain ⟨c, rfl⟩ := hs y
    have hbc : p.mem (b * c) := mem_of_map_eq Φ p hk (by rw [ha, Φ.map_mul]) hpa
    rcases p.prime hbc with h | h
    · exact Or.inl ⟨b, rfl, h⟩
    · exact Or.inr ⟨c, rfl, h⟩
  homog {x} hx d := by
    obtain ⟨a, rfl, ha⟩ := hx
    exact ⟨GA.comp d a, (Φ.map_comp d a).symm, p.homog ha d⟩

theorem mem_push_iff {A R : Type*} [CommRing A] [CommRing R] {GA : NatGradedRing A}
    {GR : NatGradedRing R} (Φ : GradedRingHom GA GR) (hs : ∀ y, ∃ x, Φ.toFun x = y)
    (p : HomogPrime GA) (hk : ∀ a, Φ.toFun a = 0 → p.mem a) (a : A) :
    (pushPrime Φ hs p hk).mem (Φ.toFun a) ↔ p.mem a :=
  ⟨fun ⟨_, hb, hpb⟩ => mem_of_map_eq Φ p hk hb.symm hpb, fun h => ⟨a, rfl, h⟩⟩

theorem kerZero {A R : Type*} [CommRing A] [CommRing R] {GA : NatGradedRing A}
    {GR : NatGradedRing R} (Φ : GradedRingHom GA GR)
    (hpos : ∀ d, 1 ≤ d → ∀ a : A, IsHomog GA d a → Φ.toFun a = 0 → a = 0) (z : A)
    (hz : Φ.toFun z = 0) (h0 : GA.comp 0 z = 0) : z = 0 := by
  apply eq_zero_of_comps GA
  intro d
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact h0
  · apply hpos d hd _ (comp_homog GA d z)
    rw [← Φ.map_comp, hz, GR.comp_zero]

theorem ker_mem {A R : Type*} [CommRing A] [CommRing R] {GA : NatGradedRing A}
    {GR : NatGradedRing R} (Φ : GradedRingHom GA GR)
    (hpos : ∀ d, 1 ≤ d → ∀ a : A, IsHomog GA d a → Φ.toFun a = 0 → a = 0)
    (p : ProjPoint GA) (a : A) (ha : Φ.toFun a = 0) : p.ideal.mem a := by
  apply hp_of_comps p.ideal
  intro d
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain ⟨e, he, f, hf, hnf⟩ := p.not_irrelevant
    have hz : f * GA.comp 0 a = 0 := by
      apply kerZero Φ hpos
      · rw [Φ.map_mul, ← Φ.map_comp, ha, GR.comp_zero, mul_zero]
      · rw [comp0_mul, comp_of_pos_homog GA hf he, zero_mul]
    have : p.ideal.mem (f * GA.comp 0 a) := by rw [hz]; exact p.ideal.zero_mem
    rcases p.ideal.prime this with h | h
    · exact absurd h hnf
    · exact h
  · have : GA.comp d a = 0 :=
      hpos d hd _ (comp_homog GA d a) (by rw [← Φ.map_comp, ha, GR.comp_zero])
    rw [this]; exact p.ideal.zero_mem

theorem part3 : (∀ (A R : Type) [CommRing A] [CommRing R]
        (GA : NatGradedRing A) (GR : NatGradedRing R)
        (Φ : GradedRingHom GA GR),
        (∀ y : R, ∃ x : A, Φ.toFun x = y) →
        (∀ q : ProjPoint GR, InProjDom Φ q) ∧
        (∀ (q₁ q₂ : ProjPoint GR) (h₁ : InProjDom Φ q₁) (h₂ : InProjDom Φ q₂),
          projMap Φ q₁ h₁ = projMap Φ q₂ h₂ → q₁ = q₂) ∧
        (∀ p : ProjPoint GA,
          (∃ (q : ProjPoint GR) (hq : InProjDom Φ q), projMap Φ q hq = p) ↔
          (∀ a : A, Φ.toFun a = 0 → p.ideal.mem a)) ∧
        (∀ (d : Nat) (hd : 1 ≤ d) (f : A), IsHomog GA d f → IsLocSurj Φ d f) ∧
        ((∀ d, 1 ≤ d → ∀ a : A, IsHomog GA d a → Φ.toFun a = 0 → a = 0) →
          (∀ p : ProjPoint GA, ∃ (q : ProjPoint GR) (hq : InProjDom Φ q), projMap Φ q hq = p) ∧
          (∀ (d : Nat) (hd : 1 ≤ d) (f : A), IsHomog GA d f → IsLocSurj Φ d f ∧ IsLocInj Φ d f))) := by
  intro A R _ _ GA GR Φ hs
  have hdom : ∀ q : ProjPoint GR, InProjDom Φ q := by
    intro q
    obtain ⟨d, hd, f, hf, hnf⟩ := q.not_irrelevant
    obtain ⟨a, rfl⟩ := hs f
    refine ⟨d, hd, GA.comp d a, comp_homog GA d a, ?_⟩
    rw [← Φ.map_comp]
    rwa [show GR.comp d (Φ.toFun a) = Φ.toFun a from hf]
  have hinj : ∀ (q₁ q₂ : ProjPoint GR) (h₁ : InProjDom Φ q₁) (h₂ : InProjDom Φ q₂),
      projMap Φ q₁ h₁ = projMap Φ q₂ h₂ → q₁ = q₂ := by
    intro q₁ q₂ h₁ h₂ h
    have h' : ∀ a, q₁.ideal.mem (Φ.toFun a) = q₂.ideal.mem (Φ.toFun a) := fun a =>
      congrFun (congrArg (fun p : ProjPoint GA => p.ideal.mem) h) a
    apply pp_ext; apply hp_ext; funext y
    obtain ⟨a, rfl⟩ := hs y
    exact h' a
  have himg : ∀ p : ProjPoint GA,
      (∃ (q : ProjPoint GR) (hq : InProjDom Φ q), projMap Φ q hq = p) ↔
      (∀ a : A, Φ.toFun a = 0 → p.ideal.mem a) := by
    intro p
    constructor
    · rintro ⟨q, hq, rfl⟩ a ha
      show q.ideal.mem (Φ.toFun a)
      rw [ha]; exact q.ideal.zero_mem
    · intro hk
      obtain ⟨d, hd, f, hf, hnf⟩ := p.not_irrelevant
      have hnf' : ¬ (pushPrime Φ hs p.ideal hk).mem (Φ.toFun f) := by
        rwa [mem_push_iff]
      refine ⟨⟨pushPrime Φ hs p.ideal hk, d, hd, Φ.toFun f, homog_map Φ hf, hnf'⟩,
        ⟨d, hd, f, hf, hnf'⟩, ?_⟩
      apply pp_ext; apply hp_ext; funext a
      exact propext (mem_push_iff Φ hs p.ideal hk a)
  have hlocs : ∀ (d : Nat) (hd : 1 ≤ d) (f : A), IsHomog GA d f → IsLocSurj Φ d f := by
    intro d hd f hf k b hb
    obtain ⟨a, rfl⟩ := hs b
    refine ⟨k, 0, GA.comp (k * d) a, comp_homog GA _ a, ?_⟩
    rw [← Φ.map_comp, show GR.comp (k * d) (Φ.toFun a) = Φ.toFun a from hb]
    ring
  refine ⟨hdom, hinj, himg, hlocs, fun hpos => ⟨?_, fun d hd f hf => ⟨hlocs d hd f hf, ?_⟩⟩⟩
  · intro p
    exact (himg p).mpr (fun a ha => ker_mem Φ hpos p a ha)
  · intro j₁ j₂ a₁ a₂ _ _ hm
    obtain ⟨m, hm⟩ := hm
    refine ⟨m + 1, ?_⟩
    apply kerZero Φ hpos
    · have e : Φ.toFun (f ^ (m + 1) * (f ^ j₂ * a₁ - f ^ j₁ * a₂)) =
          Φ.toFun f * ((Φ.toFun f) ^ m * ((Φ.toFun f) ^ j₂ * Φ.toFun a₁ -
            (Φ.toFun f) ^ j₁ * Φ.toFun a₂)) := by
        show toRH Φ (f ^ (m + 1) * (f ^ j₂ * a₁ - f ^ j₁ * a₂)) =
          toRH Φ f * ((toRH Φ f) ^ m * ((toRH Φ f) ^ j₂ * toRH Φ a₁ -
            (toRH Φ f) ^ j₁ * toRH Φ a₂))
        simp only [map_mul, map_sub, map_pow]
        ring
      rw [e, hm, mul_zero]
    · rw [pow_succ', mul_assoc, comp0_mul, comp_of_pos_homog GA hf hd, zero_mul]

end OMA.X495
namespace OMA.X495

open OMA.S_mo_495475

structure PreGrad (R : Type) [CommRing R] where
  c : ℕ → R →+ R
  cc : ∀ d e x, c d (c e x) = if d = e then c e x else 0
  bound : ∀ x, ∃ N, (∀ d, N ≤ d → c d x = 0) ∧ ∑ i ∈ Finset.range N, c i x = x
  hmul : ∀ i j x y, c i x = x → c j y = y → c (i + j) (x * y) = x * y
  hone : c 0 1 = 1

theorem pre_ext {R : Type} [CommRing R] (P : PreGrad R) (x : R) (N M : ℕ)
    (h1 : ∀ d, N ≤ d → P.c d x = 0) (h2 : ∑ i ∈ Finset.range N, P.c i x = x) (hM : N ≤ M) :
    ∑ i ∈ Finset.range M, P.c i x = x := by
  rw [← Finset.sum_subset (s₁ := Finset.range N) (s₂ := Finset.range M) (f := fun i => P.c i x)]
  · exact h2
  · intro i hi; simp only [Finset.mem_range] at hi ⊢; omega
  · intro i _ hni; simp only [Finset.mem_range, not_lt] at hni; exact h1 i hni

theorem pre_mul {R : Type} [CommRing R] (P : PreGrad R) (d : ℕ) (x y : R) :
    P.c d (x * y) = ∑ i ∈ Finset.range (d + 1), P.c i x * P.c (d - i) y := by
  obtain ⟨N1, h1, s1⟩ := P.bound x
  obtain ⟨N2, h2, s2⟩ := P.bound y
  have e1 := pre_ext P x N1 ((d + 1) + (N1 + N2)) h1 s1 (by omega)
  have e2 := pre_ext P y N2 ((d + 1) + (N1 + N2)) h2 s2 (by omega)
  have hprod : ∀ i j, P.c d (P.c i x * P.c j y) =
      if d = i + j then P.c i x * P.c j y else 0 := by
    intro i j
    have hm := P.hmul i j (P.c i x) (P.c j y) (by rw [P.cc]; simp) (by rw [P.cc]; simp)
    rw [← hm, P.cc, hm]
  have inner : ∀ i, ∑ j ∈ Finset.range ((d + 1) + (N1 + N2)),
      (if d = i + j then P.c i x * P.c j y else 0) =
      if i ≤ d then P.c i x * P.c (d - i) y else 0 := by
    intro i
    split_ifs with hi
    · rw [Finset.sum_eq_single (d - i)]
      · rw [if_pos (by omega)]
      · intro j _ hj; rw [if_neg (by omega)]
      · intro hj; simp only [Finset.mem_range] at hj; omega
    · apply Finset.sum_eq_zero; intro j _; rw [if_neg (by omega)]
  conv_lhs => rw [← e1, ← e2]
  rw [Finset.sum_mul_sum, map_sum]
  simp only [map_sum, hprod, inner]
  rw [Finset.sum_range_add]
  rw [Finset.sum_eq_zero (s := Finset.range (N1 + N2)) (fun k _ => if_neg (by omega)), add_zero]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Finset.mem_range] at hi
  rw [if_pos (by omega)]

def ofPre {R : Type} [CommRing R] (P : PreGrad R) : NatGradedRing R where
  comp d x := P.c d x
  exists_degBound x := by
    obtain ⟨N, h1, h2⟩ := P.bound x
    exact ⟨N, h1, by rw [finSum_eq]; exact h2⟩
  comp_zero d := map_zero _
  comp_one d := by
    have := P.cc d 0 1
    rw [P.hone] at this
    exact this
  comp_add d x y := map_add _ x y
  comp_neg d x := map_neg _ x
  comp_mul d x y := by rw [finSum_eq]; exact pre_mul P d x y
  comp_comp := P.cc

def mkHom {A B : Type} [CommRing A] [CommRing B] (G1 : NatGradedRing A) (G2 : NatGradedRing B)
    (ψ : A →+* B) (h : ∀ d x, IsHomog G1 d x → IsHomog G2 d (ψ x)) : GradedRingHom G1 G2 where
  toFun := ψ
  map_zero := map_zero ψ
  map_one := map_one ψ
  map_add := map_add ψ
  map_mul := map_mul ψ
  map_comp d x := by
    obtain ⟨N, h1, h2⟩ := G1.exists_degBound x
    conv_lhs => rw [← h2]
    rw [finSum_mapR ψ, comp_finSum G2]
    have : ∀ i, G2.comp d (ψ (G1.comp i x)) = if d = i then ψ (G1.comp i x) else 0 :=
      fun i => homog_comp G2 (h i _ (comp_homog G1 i x)) d
    simp only [this]
    rw [finSum_ite]
    split_ifs with hd
    · rfl
    · rw [h1 d (by omega), map_zero]

theorem finSum_fst {T1 T2 : Type} [CommRing T1] [CommRing T2] (n : ℕ) (f : ℕ → T1 × T2) :
    (finSum n f).1 = finSum n (fun i => (f i).1) := finSum_mapR (RingHom.fst T1 T2) n f

theorem finSum_snd {T1 T2 : Type} [CommRing T1] [CommRing T2] (n : ℕ) (f : ℕ → T1 × T2) :
    (finSum n f).2 = finSum n (fun i => (f i).2) := finSum_mapR (RingHom.snd T1 T2) n f

def prodG {T1 T2 : Type} [CommRing T1] [CommRing T2] (G1 : NatGradedRing T1)
    (G2 : NatGradedRing T2) : NatGradedRing (T1 × T2) where
  comp d p := (G1.comp d p.1, G2.comp d p.2)
  exists_degBound p := by
    obtain ⟨N1, a1, b1⟩ := G1.exists_degBound p.1
    obtain ⟨N2, a2, b2⟩ := G2.exists_degBound p.2
    refine ⟨N1 + N2, fun d hd => ?_, ?_⟩
    · rw [a1 d (by omega), a2 d (by omega)]; rfl
    · ext
      · rw [finSum_fst, finSum_extend N1 (N1 + N2) (by omega) _ (fun i hi => a1 i hi)]
        exact b1
      · rw [finSum_snd, finSum_extend N2 (N1 + N2) (by omega) _ (fun i hi => a2 i hi)]
        exact b2
  comp_zero d := by ext <;> simp [G1.comp_zero, G2.comp_zero]
  comp_one d := by by_cases h : d = 0 <;> ext <;> simp [h, G1.comp_one, G2.comp_one]
  comp_add d x y := by ext <;> simp [G1.comp_add, G2.comp_add]
  comp_neg d x := by ext <;> simp [G1.comp_neg, G2.comp_neg]
  comp_mul d x y := by
    ext
    · rw [finSum_fst]; exact G1.comp_mul d x.1 y.1
    · rw [finSum_snd]; exact G2.comp_mul d x.2 y.2
  comp_comp d e x := by by_cases h : d = e <;> ext <;> simp [h, G1.comp_comp, G2.comp_comp]

theorem finSum_coe {T : Type} [CommRing T] (S : Subring T) (n : ℕ) (f : ℕ → S) :
    ((finSum n f : S) : T) = finSum n (fun i => (f i : T)) := finSum_mapR S.subtype n f

def subG {T : Type} [CommRing T] (G : NatGradedRing T) (S : Subring T)
    (hS : ∀ d x, x ∈ S → G.comp d x ∈ S) : NatGradedRing S where
  comp d x := ⟨G.comp d x, hS d x x.2⟩
  exists_degBound x := by
    obtain ⟨N, a, b⟩ := G.exists_degBound (x : T)
    refine ⟨N, fun d hd => Subtype.ext (a d hd), Subtype.ext ?_⟩
    rw [finSum_coe]; exact b
  comp_zero d := Subtype.ext (G.comp_zero d)
  comp_one d := by
    apply Subtype.ext
    by_cases h : d = 0 <;> simp [h, G.comp_one]
  comp_add d x y := Subtype.ext (G.comp_add d x y)
  comp_neg d x := Subtype.ext (G.comp_neg d x)
  comp_mul d x y := by
    apply Subtype.ext
    rw [finSum_coe]; exact G.comp_mul d x y
  comp_comp d e x := by
    apply Subtype.ext
    by_cases h : d = e <;> simp [h, G.comp_comp]

end OMA.X495
namespace OMA.X495

open OMA.S_mo_495475

noncomputable def PP : PreGrad (Polynomial ℚ) where
  c d := AddMonoidHom.mk' (fun f => Polynomial.monomial d (f.coeff d))
    (fun f g => by simp [Polynomial.coeff_add])
  cc d e x := by
    show Polynomial.monomial d ((Polynomial.monomial e (x.coeff e)).coeff d) =
      if d = e then Polynomial.monomial e (x.coeff e) else 0
    rw [Polynomial.coeff_monomial]
    by_cases h : d = e
    · subst h; simp
    · rw [if_neg (Ne.symm h), if_neg h, map_zero]
  bound x := ⟨x.natDegree + 1, fun d hd => by
      show Polynomial.monomial d (x.coeff d) = 0
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero],
    by
      show ∑ i ∈ Finset.range (x.natDegree + 1), Polynomial.monomial i (x.coeff i) = x
      exact (Polynomial.as_sum_range' x _ (by omega)).symm⟩
  hmul i j x y hx hy := by
    have hx' : Polynomial.monomial i (x.coeff i) = x := hx
    have hy' : Polynomial.monomial j (y.coeff j) = y := hy
    show Polynomial.monomial (i + j) ((x * y).coeff (i + j)) = x * y
    rw [← hx', ← hy', Polynomial.monomial_mul_monomial, Polynomial.coeff_monomial, if_pos rfl]
  hone := by
    show Polynomial.monomial 0 ((1 : Polynomial ℚ).coeff 0) = 1
    simp

noncomputable def GP : NatGradedRing (Polynomial ℚ) := ofPre PP

theorem GP_comp (d : ℕ) (f : Polynomial ℚ) : GP.comp d f = Polynomial.monomial d (f.coeff d) := rfl

theorem gp_mono (d : ℕ) (c : ℚ) : IsHomog GP d (Polynomial.monomial d c) := by
  show Polynomial.monomial d ((Polynomial.monomial d c).coeff d) = Polynomial.monomial d c
  simp

theorem gp_X : IsHomog GP 1 (Polynomial.X : Polynomial ℚ) := by
  have := gp_mono 1 1
  rwa [Polynomial.monomial_one_one_eq_X] at this

theorem gp_gen : GenInDegOne GP := by
  intro f
  refine Polynomial.induction_on f ?_ ?_ ?_
  · intro a
    exact InDegOneSubalg.deg0 (by
      show Polynomial.monomial 0 ((Polynomial.C a).coeff 0) = Polynomial.C a
      simp)
  · intro p q hp hq
    exact InDegOneSubalg.add hp hq
  · intro n a h
    rw [pow_succ, ← mul_assoc]
    exact InDegOneSubalg.mul h (InDegOneSubalg.deg1 gp_X)

def wt : Fin 2 → ℕ := ![1, 2]

noncomputable def PW : PreGrad (MvPolynomial (Fin 2) ℚ) where
  c d := (MvPolynomial.weightedHomogeneousComponent wt d).toAddMonoidHom
  cc d e x := by
    show MvPolynomial.weightedHomogeneousComponent wt d
        (MvPolynomial.weightedHomogeneousComponent wt e x) =
      if d = e then MvPolynomial.weightedHomogeneousComponent wt e x else 0
    have hh : (MvPolynomial.weightedHomogeneousComponent wt e x).IsWeightedHomogeneous wt e :=
      MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous e x
    split_ifs with h
    · subst h; exact hh.weightedHomogeneousComponent_same
    · exact hh.weightedHomogeneousComponent_ne d h
  bound x := ⟨MvPolynomial.weightedTotalDegree wt x + 1, fun d hd => by
      show MvPolynomial.weightedHomogeneousComponent wt d x = 0
      exact MvPolynomial.weightedHomogeneousComponent_eq_zero d x (by omega), by
      show ∑ i ∈ Finset.range _, MvPolynomial.weightedHomogeneousComponent wt i x = x
      ext s
      rw [MvPolynomial.coeff_sum]
      simp only [MvPolynomial.coeff_weightedHomogeneousComponent]
      rw [Finset.sum_ite_eq]
      split_ifs with h
      · rfl
      · by_contra hne
        apply h
        have := MvPolynomial.le_weightedTotalDegree wt (MvPolynomial.mem_support_iff.mpr (Ne.symm hne))
        simp only [Finset.mem_range]; omega⟩
  hmul i j x y hx hy := by
    have hx' : MvPolynomial.weightedHomogeneousComponent wt i x = x := hx
    have hy' : MvPolynomial.weightedHomogeneousComponent wt j y = y := hy
    have h1 : x.IsWeightedHomogeneous wt i := by
      rw [← hx']; exact MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous i x
    have h2 : y.IsWeightedHomogeneous wt j := by
      rw [← hy']; exact MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous j y
    show MvPolynomial.weightedHomogeneousComponent wt (i + j) (x * y) = x * y
    exact (h1.mul h2).weightedHomogeneousComponent_same
  hone := (MvPolynomial.isWeightedHomogeneous_one (R := ℚ) (w := wt)).weightedHomogeneousComponent_same

noncomputable def GW : NatGradedRing (MvPolynomial (Fin 2) ℚ) := ofPre PW

theorem gw_of {d : ℕ} {f : MvPolynomial (Fin 2) ℚ} (h : f.IsWeightedHomogeneous wt d) :
    IsHomog GW d f := h.weightedHomogeneousComponent_same

theorem gw_to {d : ℕ} {f : MvPolynomial (Fin 2) ℚ} (h : IsHomog GW d f) :
    f.IsWeightedHomogeneous wt d := by
  have h' : MvPolynomial.weightedHomogeneousComponent wt d f = f := h
  rw [← h']; exact MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous d f

theorem wt_eq (s : Fin 2 →₀ ℕ) : Finsupp.weight wt s = s 0 + 2 * s 1 := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [wt, Fin.sum_univ_two]
  ring

end OMA.X495
namespace OMA.X495

open OMA.S_mo_495475

theorem h4 : ∀ d x, IsHomog GP d x →
    IsHomog GW d ((Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ)).toRingHom x) := by
  intro d x hx
  obtain ⟨c, rfl⟩ : ∃ c, x = Polynomial.monomial d c := ⟨_, hx.symm⟩
  apply gw_of
  have := (MvPolynomial.isWeightedHomogeneous_C wt c).mul
    ((MvPolynomial.isWeightedHomogeneous_X ℚ wt 0).pow d)
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_monomial,
    MvPolynomial.algebraMap_eq]
  simpa [wt] using this

noncomputable def Φ4 : GradedRingHom GP GW :=
  mkHom GP GW (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ)).toRingHom h4

theorem Φ4_apply (f : Polynomial ℚ) :
    Φ4.toFun f = Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) f := rfl

theorem Φ4_inj : Function.Injective Φ4.toFun := by
  intro f g h
  let ρ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] Polynomial ℚ :=
    MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then Polynomial.X else 0)
  have hc : ρ.comp (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ)) =
      AlgHom.id ℚ (Polynomial ℚ) := by
    apply Polynomial.algHom_ext
    simp [ρ]
  have e1 := congrArg ρ h
  rw [Φ4_apply, Φ4_apply] at e1
  have ef := AlgHom.congr_fun hc f
  have eg := AlgHom.congr_fun hc g
  simp only [AlgHom.comp_apply, AlgHom.id_apply] at ef eg
  rw [← ef, ← eg, e1]

theorem wt_ne_zero (s : Fin 2 →₀ ℕ) (hs : s ≠ 0) : Finsupp.weight wt s ≠ 0 := by
  rw [wt_eq]
  intro h
  apply hs
  ext i
  fin_cases i <;> simp <;> omega

theorem wt_one (s : Fin 2 →₀ ℕ) (hs : Finsupp.weight wt s = 1) : s = Finsupp.single 0 1 := by
  rw [wt_eq] at hs
  ext i
  fin_cases i <;> simp <;> omega

theorem bij4_0 : BijOnDeg Φ4 0 := by
  refine ⟨?_, fun x₁ x₂ _ _ h => Φ4_inj h⟩
  intro y hy
  have hw := gw_to hy
  have hyc : y = MvPolynomial.C (MvPolynomial.coeff 0 y) := by
    ext s
    rw [MvPolynomial.coeff_C]
    split_ifs with h
    · subst h; rfl
    · exact hw.coeff_eq_zero s (wt_ne_zero s (Ne.symm h))
  refine ⟨Polynomial.C (MvPolynomial.coeff 0 y), ?_, ?_⟩
  · show Polynomial.monomial 0 ((Polynomial.C _).coeff 0) = Polynomial.C _
    simp
  · rw [Φ4_apply, Polynomial.aeval_C, MvPolynomial.algebraMap_eq, ← hyc]

theorem bij4_1 : BijOnDeg Φ4 1 := by
  refine ⟨?_, fun x₁ x₂ _ _ h => Φ4_inj h⟩
  intro y hy
  have hw := gw_to hy
  have hyc : y = MvPolynomial.C (MvPolynomial.coeff (Finsupp.single 0 1) y) * MvPolynomial.X 0 := by
    ext s
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    split_ifs with h
    · subst h; ring
    · rw [mul_zero]
      apply hw.coeff_eq_zero s
      intro h1
      exact h (wt_one s h1).symm
  refine ⟨Polynomial.monomial 1 (MvPolynomial.coeff (Finsupp.single 0 1) y), gp_mono 1 _, ?_⟩
  rw [Φ4_apply, Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq, pow_one, ← hyc]

theorem xdvd_iff (f : MvPolynomial (Fin 2) ℚ) :
    MvPolynomial.X 0 ∣ f ↔ ∀ s : Fin 2 →₀ ℕ, s 0 = 0 → MvPolynomial.coeff s f = 0 := by
  rw [MvPolynomial.X_dvd_iff_modMonomial_eq_zero]
  constructor
  · intro h s hs
    have := MvPolynomial.coeff_modMonomial_of_not_le (s := Finsupp.single 0 1) (s' := s) f
      (by rw [Finsupp.single_le_iff]; omega)
    rw [h, MvPolynomial.coeff_zero] at this
    exact this.symm
  · intro h
    ext s
    rw [MvPolynomial.coeff_zero]
    by_cases hle : Finsupp.single 0 1 ≤ s
    · exact MvPolynomial.coeff_modMonomial_of_le f hle
    · rw [MvPolynomial.coeff_modMonomial_of_not_le f hle]
      apply h
      rw [Finsupp.single_le_iff] at hle
      omega

noncomputable def q4 : HomogPrime GW where
  mem f := MvPolynomial.X 0 ∣ f
  zero_mem := dvd_zero _
  add_mem hx hy := dvd_add hx hy
  neg_mem hx := (dvd_neg).mpr hx
  mul_mem_left r _ hx := dvd_mul_of_dvd_right hx r
  one_not_mem h := by
    have := (xdvd_iff 1).mp h 0 rfl
    simp at this
  prime h := MvPolynomial.X_prime.dvd_or_dvd h
  homog {x} hx d := by
    rw [xdvd_iff] at hx ⊢
    intro s hs
    show MvPolynomial.coeff s (MvPolynomial.weightedHomogeneousComponent wt d x) = 0
    rw [MvPolynomial.coeff_weightedHomogeneousComponent, hx s hs]
    simp

theorem gw_X1 : IsHomog GW 2 (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) :=
  gw_of (MvPolynomial.isWeightedHomogeneous_X ℚ wt 1)

theorem not_dvd_X1 : ¬ (MvPolynomial.X 0 ∣ (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ)) := by
  intro h
  have := (xdvd_iff _).mp h (Finsupp.single 1 1) (by simp)
  simp [MvPolynomial.coeff_X] at this

noncomputable def q4P : ProjPoint GW := ⟨q4, 2, by norm_num, MvPolynomial.X 1, gw_X1, not_dvd_X1⟩

theorem notdom4 : ¬ InProjDom Φ4 q4P := by
  rintro ⟨d, hd, f, hf, hnf⟩
  apply hnf
  obtain ⟨c, rfl⟩ : ∃ c, f = Polynomial.monomial d c := ⟨_, hf.symm⟩
  show MvPolynomial.X 0 ∣ Φ4.toFun (Polynomial.monomial d c)
  rw [Φ4_apply, Polynomial.aeval_monomial]
  exact Dvd.dvd.mul_left (dvd_pow_self _ (by omega)) _

theorem notloc4 : ¬ IsLocSurj Φ4 1 Polynomial.X := by
  intro h
  obtain ⟨j, m, a, -, heq⟩ := h 2 (MvPolynomial.X 1) gw_X1
  let ρ1 : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
    MvPolynomial.aeval (fun i => if i = 0 then 1 else MvPolynomial.X 1)
  have key : ∀ p : Polynomial ℚ, ρ1 (Φ4.toFun p) = MvPolynomial.C (p.eval 1) := by
    intro p
    rw [Φ4_apply]
    refine Polynomial.induction_on p ?_ ?_ ?_
    · intro c; simp [ρ1]
    · intro p q hp hq; simp only [map_add, Polynomial.eval_add, hp, hq]
    · intro n c _; simp [ρ1]
  have hX : ρ1 (Φ4.toFun Polynomial.X) = 1 := by
    rw [key]; simp
  have hX1 : ρ1 (MvPolynomial.X 1) = MvPolynomial.X 1 := by simp [ρ1]
  have e := congrArg ρ1 heq
  simp only [map_mul, map_sub, map_pow, map_zero, hX, hX1, key, one_pow, one_mul] at e
  have e2 := congrArg (MvPolynomial.coeff (Finsupp.single 1 1)) (sub_eq_zero.mp e)
  simp [MvPolynomial.coeff_C, MvPolynomial.coeff_X] at e2
  have hne : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := by
    intro h0
    have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h0
    simp at this
  rw [if_neg hne] at e2
  exact zero_ne_one e2

theorem part4 : (∃ (A R : Type) (_ : CommRing A) (_ : CommRing R)
        (GA : NatGradedRing A) (GR : NatGradedRing R)
        (Φ : GradedRingHom GA GR),
        GenInDegOne GA ∧ BijOnDeg Φ 0 ∧ BijOnDeg Φ 1 ∧
        (∃ q : ProjPoint GR, ¬ InProjDom Φ q) ∧
        (∃ s : A, IsHomog GA 1 s ∧ ¬ IsLocSurj Φ 1 s)) :=
  ⟨Polynomial ℚ, MvPolynomial (Fin 2) ℚ, inferInstance, inferInstance, GP, GW, Φ4, gp_gen,
    bij4_0, bij4_1, ⟨q4P, notdom4⟩, ⟨Polynomial.X, gp_X, notloc4⟩⟩

end OMA.X495
namespace OMA.X495

open OMA.S_mo_495475

def S5 : Subring (Polynomial ℚ × Polynomial ℚ) where
  carrier := {p | Polynomial.X ^ 2 ∣ p.1 - p.2}
  mul_mem' {a b} ha hb := by
    show Polynomial.X ^ 2 ∣ a.1 * b.1 - a.2 * b.2
    have : a.1 * b.1 - a.2 * b.2 = a.1 * (b.1 - b.2) + (a.1 - a.2) * b.2 := by ring
    rw [this]
    exact dvd_add (dvd_mul_of_dvd_right hb _) (dvd_mul_of_dvd_left ha _)
  one_mem' := by
    show Polynomial.X ^ 2 ∣ (1 : Polynomial ℚ) - 1
    simp
  add_mem' {a b} ha hb := by
    show Polynomial.X ^ 2 ∣ (a.1 + b.1) - (a.2 + b.2)
    have : (a.1 + b.1) - (a.2 + b.2) = (a.1 - a.2) + (b.1 - b.2) := by ring
    rw [this]
    exact dvd_add ha hb
  zero_mem' := by
    show Polynomial.X ^ 2 ∣ (0 : Polynomial ℚ) - 0
    simp
  neg_mem' {a} ha := by
    show Polynomial.X ^ 2 ∣ -a.1 - -a.2
    have : -a.1 - -a.2 = -(a.1 - a.2) := by ring
    rw [this]
    exact (dvd_neg).mpr ha

theorem dvd_coeff {p : Polynomial ℚ} (h : Polynomial.X ^ 2 ∣ p) (n : ℕ) (hn : n < 2) :
    p.coeff n = 0 := by
  obtain ⟨k, rfl⟩ := h
  rw [Polynomial.coeff_X_pow_mul', if_neg (by omega)]

theorem hS5 : ∀ d x, x ∈ S5 → (prodG GP GP).comp d x ∈ S5 := by
  intro d x hx
  have hx' : Polynomial.X ^ 2 ∣ x.1 - x.2 := hx
  show Polynomial.X ^ 2 ∣ Polynomial.monomial d (x.1.coeff d) - Polynomial.monomial d (x.2.coeff d)
  rw [← map_sub, ← Polynomial.coeff_sub]
  by_cases hd : 2 ≤ d
  · rw [← Polynomial.C_mul_X_pow_eq_monomial]
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ hd) _
  · rw [dvd_coeff hx' d (by omega), map_zero]
    exact dvd_zero _

noncomputable def G5 : NatGradedRing S5 := subG (prodG GP GP) S5 hS5

noncomputable def ψ5 : Polynomial ℚ →+* S5 :=
  ((RingHom.id (Polynomial ℚ)).prod (RingHom.id (Polynomial ℚ))).codRestrict S5
    (fun a => by show Polynomial.X ^ 2 ∣ a - a; simp)

theorem h5 : ∀ d x, IsHomog GP d x → IsHomog G5 d (ψ5 x) := by
  intro d x hx
  apply Subtype.ext
  show (GP.comp d x, GP.comp d x) = (x, x)
  rw [show GP.comp d x = x from hx]

noncomputable def Φ5 : GradedRingHom GP G5 := mkHom GP G5 ψ5 h5

theorem Φ5_coe (a : Polynomial ℚ) :
    ((Φ5.toFun a : S5) : Polynomial ℚ × Polynomial ℚ) = (a, a) := rfl

theorem Φ5_inj : Function.Injective Φ5.toFun := by
  intro a b h
  have := congrArg (fun z : S5 => (z : Polynomial ℚ × Polynomial ℚ).1) h
  simpa [Φ5_coe] using this

noncomputable def π1 : S5 →+* Polynomial ℚ := (RingHom.fst _ _).comp S5.subtype
noncomputable def π2 : S5 →+* Polynomial ℚ := (RingHom.snd _ _).comp S5.subtype

theorem S5_ext (x y : S5) (h1 : π1 x = π1 y) (h2 : π2 x = π2 y) : x = y :=
  Subtype.ext (Prod.ext h1 h2)

theorem π1_Φ5 (a : Polynomial ℚ) : π1 (Φ5.toFun a) = a := rfl
theorem π2_Φ5 (a : Polynomial ℚ) : π2 (Φ5.toFun a) = a := rfl

theorem g5_fst {d : ℕ} {g : S5} (hg : IsHomog G5 d g) :
    (g : Polynomial ℚ × Polynomial ℚ).1 =
      Polynomial.monomial d ((g : Polynomial ℚ × Polynomial ℚ).1.coeff d) :=
  (congrArg (fun z : S5 => (z : Polynomial ℚ × Polynomial ℚ).1) hg).symm

theorem g5_snd {d : ℕ} {g : S5} (hg : IsHomog G5 d g) :
    (g : Polynomial ℚ × Polynomial ℚ).2 =
      Polynomial.monomial d ((g : Polynomial ℚ × Polynomial ℚ).2.coeff d) :=
  (congrArg (fun z : S5 => (z : Polynomial ℚ × Polynomial ℚ).2) hg).symm

theorem g5_mem (g : S5) : Polynomial.X ^ 2 ∣ (g : Polynomial ℚ × Polynomial ℚ).1 -
    (g : Polynomial ℚ × Polynomial ℚ).2 := g.2

theorem bij5 (d : ℕ) (hd : d < 2) : BijOnDeg Φ5 d := by
  refine ⟨?_, fun x₁ x₂ _ _ h => Φ5_inj h⟩
  intro y hy
  have h1 := g5_fst hy
  have h2 := g5_snd hy
  have hm := g5_mem y
  have hc : (y : Polynomial ℚ × Polynomial ℚ).1.coeff d = (y : Polynomial ℚ × Polynomial ℚ).2.coeff d := by
    have := dvd_coeff hm d hd
    rw [Polynomial.coeff_sub] at this
    exact sub_eq_zero.mp this
  refine ⟨Polynomial.monomial d ((y : Polynomial ℚ × Polynomial ℚ).1.coeff d), gp_mono d _, ?_⟩
  apply S5_ext
  · rw [π1_Φ5]; exact h1.symm
  · rw [π2_Φ5, hc]; exact h2.symm

theorem rad5 : RadGenInDegOne G5 := by
  intro d hd g hg
  have h1 := g5_fst hg
  have h2 := g5_snd hg
  set a := (g : Polynomial ℚ × Polynomial ℚ).1.coeff d
  set b := (g : Polynomial ℚ × Polynomial ℚ).2.coeff d
  have hcm : (Polynomial.monomial (3 * d - 1) (a ^ 3), Polynomial.monomial (3 * d - 1) (b ^ 3)) ∈ S5 := by
    show Polynomial.X ^ 2 ∣ Polynomial.monomial (3 * d - 1) (a ^ 3) - Polynomial.monomial (3 * d - 1) (b ^ 3)
    rw [← map_sub, ← Polynomial.C_mul_X_pow_eq_monomial]
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _
  refine ⟨3, by norm_num, 1, fun _ => Φ5.toFun Polynomial.X, fun _ => ⟨_, hcm⟩, ?_, ?_⟩
  · intro i _
    exact homog_map Φ5 gp_X
  · show 0 + Φ5.toFun Polynomial.X * ⟨_, hcm⟩ = g ^ 3
    rw [zero_add]
    have hmono : ∀ c : ℚ, Polynomial.X * Polynomial.monomial (3 * d - 1) (c ^ 3) =
        (Polynomial.monomial d c) ^ 3 := by
      intro c
      rw [Polynomial.monomial_pow, ← Polynomial.monomial_one_one_eq_X,
        Polynomial.monomial_mul_monomial, one_mul]
      rw [show 1 + (3 * d - 1) = d * 3 by omega]
    apply S5_ext
    · rw [map_mul, map_pow π1 g 3, π1_Φ5]
      show Polynomial.X * Polynomial.monomial (3 * d - 1) (a ^ 3) = (g : Polynomial ℚ × Polynomial ℚ).1 ^ 3
      rw [hmono, ← h1]
    · rw [map_mul, map_pow π2 g 3, π2_Φ5]
      show Polynomial.X * Polynomial.monomial (3 * d - 1) (b ^ 3) = (g : Polynomial ℚ × Polynomial ℚ).2 ^ 3
      rw [hmono, ← h2]

theorem dom5 (q : ProjPoint G5) : InProjDom Φ5 q := dom_of_rad Φ5 (bij5 1 (by norm_num)).1 rad5 q

def qsnd : HomogPrime G5 where
  mem g := (g : Polynomial ℚ × Polynomial ℚ).2 = 0
  zero_mem := rfl
  add_mem hx hy := by simp [hx, hy]
  neg_mem hx := by simp [hx]
  mul_mem_left r _ hx := by simp [hx]
  one_not_mem h := by simp at h
  prime h := by simpa [mul_eq_zero] using h
  homog {x} hx d := by
    show Polynomial.monomial d ((x : Polynomial ℚ × Polynomial ℚ).2.coeff d) = 0
    rw [hx]; simp

def qfst : HomogPrime G5 where
  mem g := (g : Polynomial ℚ × Polynomial ℚ).1 = 0
  zero_mem := rfl
  add_mem hx hy := by simp [hx, hy]
  neg_mem hx := by simp [hx]
  mul_mem_left r _ hx := by simp [hx]
  one_not_mem h := by simp at h
  prime h := by simpa [mul_eq_zero] using h
  homog {x} hx d := by
    show Polynomial.monomial d ((x : Polynomial ℚ × Polynomial ℚ).1.coeff d) = 0
    rw [hx]; simp

noncomputable def P1 : ProjPoint G5 :=
  ⟨qsnd, 1, le_rfl, Φ5.toFun Polynomial.X, homog_map Φ5 gp_X, by
    show ¬ ((Φ5.toFun Polynomial.X : S5) : Polynomial ℚ × Polynomial ℚ).2 = 0
    rw [Φ5_coe]; exact Polynomial.X_ne_zero⟩

noncomputable def P2 : ProjPoint G5 :=
  ⟨qfst, 1, le_rfl, Φ5.toFun Polynomial.X, homog_map Φ5 gp_X, by
    show ¬ ((Φ5.toFun Polynomial.X : S5) : Polynomial ℚ × Polynomial ℚ).1 = 0
    rw [Φ5_coe]; exact Polynomial.X_ne_zero⟩

theorem e5_mem : ((0 : Polynomial ℚ), (Polynomial.X ^ 2 : Polynomial ℚ)) ∈ S5 := by
  show Polynomial.X ^ 2 ∣ (0 : Polynomial ℚ) - Polynomial.X ^ 2
  rw [zero_sub]; exact (dvd_neg).mpr dvd_rfl

noncomputable def e5 : S5 := ⟨_, e5_mem⟩

theorem e5_homog : IsHomog G5 2 e5 := by
  apply Subtype.ext
  show (Polynomial.monomial 2 ((0 : Polynomial ℚ).coeff 2),
    Polynomial.monomial 2 ((Polynomial.X ^ 2 : Polynomial ℚ).coeff 2)) = (0, Polynomial.X ^ 2)
  simp [Polynomial.monomial_one_right_eq_X_pow]

theorem P12_ne : P1 ≠ P2 := by
  intro h
  have := congrArg (fun p : ProjPoint G5 => p.ideal.mem e5) h
  have h2 : P2.ideal.mem e5 := rfl
  rw [← this] at h2
  exact pow_ne_zero 2 Polynomial.X_ne_zero h2

theorem P12_eq : projMap Φ5 P1 (dom5 P1) = projMap Φ5 P2 (dom5 P2) := by
  apply pp_ext; apply hp_ext; funext a
  rfl

theorem notloc5 : ¬ IsLocSurj Φ5 1 Polynomial.X := by
  intro h
  obtain ⟨j, m, a, -, heq⟩ := h 2 e5 e5_homog
  have hf := congrArg π1 heq
  have hs := congrArg π2 heq
  have he1 : π1 e5 = 0 := rfl
  have he2 : π2 e5 = Polynomial.X ^ 2 := rfl
  simp only [map_mul, map_sub, map_pow, map_zero, π1_Φ5, π2_Φ5, he1, he2] at hf hs
  have ha : a = 0 := by
    simpa [Polynomial.X_ne_zero] using hf
  subst ha
  simp [Polynomial.X_ne_zero] at hs

theorem part5 : (∃ (A R : Type) (_ : CommRing A) (_ : CommRing R)
        (GA : NatGradedRing A) (GR : NatGradedRing R)
        (Φ : GradedRingHom GA GR),
        GenInDegOne GA ∧ RadGenInDegOne GR ∧ BijOnDeg Φ 0 ∧ BijOnDeg Φ 1 ∧
        (∀ q : ProjPoint GR, InProjDom Φ q) ∧
        (∃ (q₁ q₂ : ProjPoint GR) (h₁ : InProjDom Φ q₁) (h₂ : InProjDom Φ q₂),
          q₁ ≠ q₂ ∧ projMap Φ q₁ h₁ = projMap Φ q₂ h₂) ∧
        (∃ s : A, IsHomog GA 1 s ∧ ¬ IsLocSurj Φ 1 s)) :=
  ⟨Polynomial ℚ, S5, inferInstance, inferInstance, GP, G5, Φ5, gp_gen, rad5,
    bij5 0 (by norm_num), bij5 1 (by norm_num), dom5,
    ⟨P1, P2, dom5 P1, dom5 P2, P12_ne, P12_eq⟩, ⟨Polynomial.X, gp_X, notloc5⟩⟩

end OMA.X495

theorem OMA.solution : type_of% @OMA.S_mo_495475.main :=
  ⟨OMA.X495.part1, OMA.X495.part2, OMA.X495.part3, OMA.X495.part4, OMA.X495.part5⟩
