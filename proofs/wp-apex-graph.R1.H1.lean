import OMAReductions.R_wp_apex_graph_R1
import Mathlib
-- Adapted DartMap/Triangulate/Homology/StraightLine engine from proofs/wp-harborth-s-conjecture.R1.H1.lean (Credit: @carterleffen)
namespace FaryProof
abbrev Plane := EuclideanSpace ℝ (Fin 2)
def z9 {V : Type} (G : SimpleGraph V) (pos : V → Plane) : Prop :=
 Function.Injective pos ∧
  (∀ u v, G.Adj u v → ∀ w, pos w ∉ openSegment ℝ (pos u) (pos v)) ∧
  (∀ u v x y, G.Adj u v → G.Adj x y → s(u, v) ≠ s(x, y) →
   Disjoint (openSegment ℝ (pos u) (pos v)) (openSegment ℝ (pos x) (pos y)))
lemma qke {V : Type} [Fintype V] (G : SimpleGraph V)
  (qdu : Fintype.card V ≤ 2) :
  ∃ pos : V → Plane, z9 G pos := by
 classical
 let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
 let pos : V → Plane := fun v => WithLp.toLp 2 ![((e v).val : ℝ), 0]
 have hinj : Function.Injective pos := by
  intro u v h
  have h0 : ((e u).val : ℝ) = ((e v).val : ℝ) := congrArg (fun p : Plane => p 0) h
  exact e.injective (Fin.ext (by exact_mod_cast h0))
 refine ⟨pos, hinj, ?_, ?_⟩
 ·
  intro u v huv w hw
  have hwu : w ≠ u := by
   rintro rfl
   rcases hw with ⟨a, b, _, hb, hab, h⟩
   have h0 : a * ((e w).val : ℝ) + b * ((e v).val : ℝ) = ((e w).val : ℝ) := by
    simpa [pos] using congrArg (fun p : Plane => p 0) h
   have hne : ((e w).val : ℝ) ≠ ((e v).val : ℝ) := by
    intro heq; exact huv.ne (e.injective (Fin.ext (by exact_mod_cast heq)))
   rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
  have hwv : w ≠ v := by
   rintro rfl
   rcases hw with ⟨a, b, ha, _, hab, h⟩
   have h0 : a * ((e u).val : ℝ) + b * ((e w).val : ℝ) = ((e w).val : ℝ) := by
    simpa [pos] using congrArg (fun p : Plane => p 0) h
   have hne : ((e u).val : ℝ) ≠ ((e w).val : ℝ) := by
    intro heq; exact huv.ne (e.injective (Fin.ext (by exact_mod_cast heq)))
   rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
  have h3 : 3 ≤ Fintype.card V := by
   have hsub : ({u, v, w} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
   have hc : ({u, v, w} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hwv.symm]
    · simp [huv.ne, hwu.symm]
   omega
  omega
 ·
  intro u v x y huv hxy hne
  exfalso
  have heq : s(u, v) = s(x, y) := by
   have h2 : ∀ z : V, z = u ∨ z = v := by
    intro z
    by_contra hz
    push Not at hz
    have hsub : ({u, v, z} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
    have hc : ({u, v, z} : Finset V).card = 3 := by
     rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
     · simp [hz.2.symm]
     · simp [huv.ne, hz.1.symm]
    omega
   rcases h2 x with rfl | rfl <;> rcases h2 y with rfl | rfl
   · exact (hxy.ne rfl).elim
   · rfl
   · exact Sym2.eq_swap
   · exact (hxy.ne rfl).elim
  exact hne heq
lemma qi7 {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  (ι : V → W) (hι : Function.Injective ι) (hmap : ∀ u v, G.Adj u v → H.Adj (ι u) (ι v))
  {pos : W → Plane} (hpos : z9 H pos) :
  z9 G (pos ∘ ι) := by
 obtain ⟨hinj, hv, he⟩ := hpos
 refine ⟨hinj.comp hι, ?_, ?_⟩
 ·
  intro u v huv w
  exact hv (ι u) (ι v) (hmap u v huv) (ι w)
 ·
  intro u v x y huv hxy hne
  refine he (ι u) (ι v) (ι x) (ι y) (hmap u v huv) (hmap x y hxy) ?_
  intro hs
  rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hne (by rw [hι h1, hι h2])
  · exact hne (by rw [hι h1, hι h2, Sym2.eq_swap])
namespace PermCycles
noncomputable section
open scoped Classical
def qlr {D : Type} (π : Equiv.Perm D) : Setoid D where
 r := π.SameCycle
 iseqv := ⟨Equiv.Perm.SameCycle.refl π, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
abbrev zr {D : Type} (π : Equiv.Perm D) : Type := Quotient (qlr π)
def zb {D : Type} (π : Equiv.Perm D) (d : D) : zr π :=
 Quotient.mk (qlr π) d
lemma qa {D : Type} (π : Equiv.Perm D) (a b : D) :
  zb π a = zb π b ↔ π.SameCycle a b :=
 Quotient.eq
lemma qew {D : Type} (π : Equiv.Perm D) (d : D) :
  zb π (π d) = zb π d :=
 (qa π (π d) d).mpr ⟨-1, by simp⟩
lemma qp2 {D : Type} (π : Equiv.Perm D) (k : ℤ) (d : D) :
  zb π ((π ^ k) d) = zb π d :=
 (qa π _ d).mpr ⟨-k, by rw [← Equiv.Perm.mul_apply, ← zpow_add]; simp⟩
lemma q6 {D : Type} (π : Equiv.Perm D) (k : ℕ) (d : D) :
  zb π ((π ^ k) d) = zb π d := by
 simpa using qp2 π (k : ℤ) d
def qp {D : Type} (π : Equiv.Perm D) : ℕ :=
 Nat.card (zr π)
lemma qd {D : Type} [Fintype D] (π : Equiv.Perm D) :
  qp π = Fintype.card (zr π) :=
 Nat.card_eq_fintype_card
lemma q2 {D : Type} [Fintype D] (π : Equiv.Perm D) {a b : D}
  (h : π.SameCycle a b) : ∃ k : ℕ, 0 < k ∧ (π ^ k) a = b := by
 obtain ⟨m, hm⟩ := h
 have hord : 0 < orderOf π := orderOf_pos π
 let r : ℕ := Int.natMod m (orderOf π)
 have hrm : (π ^ r) a = b := by
  have h1 : (π ^ (r : ℤ)) = π ^ m := by
   have hmod : (r : ℤ) ≡ m [ZMOD (orderOf π : ℤ)] := by
    dsimp [r]; rw [Int.natMod, Int.toNat_of_nonneg (Int.emod_nonneg m (by omega))]
    exact Int.mod_modEq m _
   obtain ⟨q, hq⟩ := hmod.dvd
   have hmq : m = (r : ℤ) + (orderOf π : ℤ) * q := by linarith
   rw [hmq, zpow_add, zpow_mul, zpow_natCast, zpow_natCast, pow_orderOf_eq_one, one_zpow, mul_one]
  simpa [zpow_natCast] using congrArg (fun f : Equiv.Perm D => f a) h1 |>.trans hm
 by_cases hr : 0 < r
 · exact ⟨r, hr, hrm⟩
 ·
  have hr0 : r = 0 := by omega
  refine ⟨orderOf π, hord, ?_⟩
  rw [pow_orderOf_eq_one]; simpa [hr0] using hrm
lemma qb {D : Type} [Fintype D] (π : Equiv.Perm D) (a b : D) :
  π.SameCycle a b ↔ ∃ k : ℕ, (π ^ k) a = b := by
 constructor
 · intro h; obtain ⟨k, _, hk⟩ := q2 π h; exact ⟨k, hk⟩
 · rintro ⟨k, rfl⟩; exact ⟨k, by simp⟩
lemma zk {D : Type} [Fintype D] (π : Equiv.Perm D) {a b : D}
  (h : π.SameCycle a b) :
  ∃ k : ℕ, 0 < k ∧ (π ^ k) a = b ∧
   ∀ j, 0 < j → j < k → (π ^ j) a ≠ a ∧ (π ^ j) a ≠ b := by
 have hex : ∃ k : ℕ, 0 < k ∧ (π ^ k) a = b := q2 π h
 let k := Nat.find hex
 have hk : 0 < k ∧ (π ^ k) a = b := Nat.find_spec hex
 refine ⟨k, hk.1, hk.2, ?_⟩
 intro j hj0 hjk
 constructor
 ·
  intro hja
  have hlt : k - j < k := by omega
  have hpos : 0 < k - j := by omega
  have hkj : (π ^ (k - j)) a = b := by
   have := hk.2
   rw [show k = (k - j) + j by omega, pow_add, Equiv.Perm.mul_apply, hja] at this
   exact this
  exact Nat.find_min hex hlt ⟨hpos, hkj⟩
 ·
  intro hjb
  exact Nat.find_min hex hjk ⟨hj0, hjb⟩
private lemma qah {D : Type} (π : Equiv.Perm D) (a b x : D) (k : ℕ)
  (havoid : ∀ j, j < k → (π ^ j) x ≠ a ∧ (π ^ j) x ≠ b) :
  ((π * Equiv.swap a b) ^ k) x = (π ^ k) x := by
 induction k with
 | zero => simp
 | succ k ih =>
  have hk : ((π * Equiv.swap a b) ^ k) x = (π ^ k) x :=
   ih (fun j hj => havoid j (Nat.lt_succ_of_lt hj))
  rw [pow_succ', Equiv.Perm.mul_apply, hk, Equiv.Perm.mul_apply,
   Equiv.swap_apply_of_ne_of_ne (havoid k (Nat.lt_succ_self k)).1
    (havoid k (Nat.lt_succ_self k)).2,
   ← Equiv.Perm.mul_apply, ← pow_succ']
lemma qx {D : Type} [Fintype D] (π : Equiv.Perm D)
  {a b : D} (hnot : ¬ π.SameCycle a b) :
  qp (π * Equiv.swap a b) + 1 = qp π := by
 let π' := π * Equiv.swap a b
 have hab : a ≠ b := fun h => hnot (h ▸ Equiv.Perm.SameCycle.refl π a)
 have qp3 : ∀ k : ℕ, (π ^ k) b ≠ a := fun k hk => hnot ⟨-(k : ℤ), by
  rw [← hk, ← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add]; simp⟩
 have qp4 : ∀ k : ℕ, (π ^ k) a ≠ b := fun k hk => hnot ⟨k, by simpa using hk⟩
 obtain ⟨kb, hkb0, hkb, qls⟩ := zk π (Equiv.Perm.SameCycle.refl π b)
 obtain ⟨ka, hka0, hka, qlt⟩ := zk π (Equiv.Perm.SameCycle.refl π a)
 have qbh : ∀ j, j < kb → (π' ^ (j + 1)) a = (π ^ (j + 1)) b := by
  intro j hj
  rw [pow_succ, Equiv.Perm.mul_apply]
  have h1 : π' a = π b := by simp [π']
  rw [h1, pow_succ, Equiv.Perm.mul_apply]
  apply qah
  intro r hr
  refine ⟨?_, ?_⟩
  · rw [← Equiv.Perm.mul_apply, ← pow_succ]; exact qp3 (r + 1)
  · rw [← Equiv.Perm.mul_apply, ← pow_succ]; exact (qls (r + 1) (by omega) (by omega)).1
 have qi8 : (π' ^ kb) a = b := by
  have := qbh (kb - 1) (by omega)
  rw [show kb - 1 + 1 = kb by omega] at this
  exact this.trans hkb
 have qdi : ∀ j, j < ka → (π' ^ (j + 1)) b = (π ^ (j + 1)) a := by
  intro j hj
  rw [pow_succ, Equiv.Perm.mul_apply]
  have h1 : π' b = π a := by simp [π']
  rw [h1, pow_succ, Equiv.Perm.mul_apply]
  apply qah
  intro r hr
  refine ⟨?_, ?_⟩
  · rw [← Equiv.Perm.mul_apply, ← pow_succ]; exact (qlt (r + 1) (by omega) (by omega)).1
  · rw [← Equiv.Perm.mul_apply, ← pow_succ]; exact qp4 (r + 1)
 have qed : π'.SameCycle a b := (qb π' a b).mpr ⟨kb, qi8⟩
 have qdj : ∀ x, π.SameCycle a x → π'.SameCycle a x := by
  intro x hx
  obtain ⟨k, _, hk⟩ := q2 π hx
  have hmod : (π ^ (k % ka)) a = x := by
   rw [← hk]
   have hmul : ∀ q : ℕ, (π ^ (ka * q)) a = a := by
    intro q; induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hka, ih]
   conv_rhs => rw [← Nat.div_add_mod k ka, add_comm, pow_add, Equiv.Perm.mul_apply, hmul]
  by_cases hm : k % ka = 0
  ·
   have qoj : x = a := by simpa [hm] using hmod.symm
   rw [qoj]
  ·
   have hlt : k % ka < ka := Nat.mod_lt k hka0
   have zs := qdi (k % ka - 1) (by omega)
   rw [show k % ka - 1 + 1 = k % ka by omega, hmod] at zs
   exact qed.trans ((qb π' b x).mpr ⟨k % ka, zs⟩)
 have qc1 : ∀ x, π.SameCycle b x → π'.SameCycle a x := by
  intro x hx
  obtain ⟨k, _, hk⟩ := q2 π hx
  have hmod : (π ^ (k % kb)) b = x := by
   rw [← hk]
   have hmul : ∀ q : ℕ, (π ^ (kb * q)) b = b := by
    intro q; induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hkb, ih]
   conv_rhs => rw [← Nat.div_add_mod k kb, add_comm, pow_add, Equiv.Perm.mul_apply, hmul]
  by_cases hm : k % kb = 0
  ·
   have : x = b := by simpa [hm] using hmod.symm
   subst this; exact qed
  ·
   have hlt : k % kb < kb := Nat.mod_lt k hkb0
   have zs := qbh (k % kb - 1) (by omega)
   rw [show k % kb - 1 + 1 = k % kb by omega, hmod] at zs
   exact (qb π' a x).mpr ⟨k % kb, zs⟩
 have qcd : ∀ x, ¬ π.SameCycle a x → ¬ π.SameCycle b x →
   ∀ k : ℕ, (π' ^ k) x = (π ^ k) x := by
  intro x hxa hxb k
  apply qah
  intro j _
  constructor
  ·
   intro heq; exact hxa ⟨-(j : ℤ), by
    rw [← heq, ← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add]; simp⟩
  ·
   intro heq; exact hxb ⟨-(j : ℤ), by
    rw [← heq, ← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add]; simp⟩
 have q67 : ∀ x y, π'.SameCycle x y ↔
   π.SameCycle x y ∨
   ((π.SameCycle a x ∨ π.SameCycle b x) ∧ (π.SameCycle a y ∨ π.SameCycle b y)) := by
  intro x y
  constructor
  ·
   intro hxy
   by_cases hx : π.SameCycle a x ∨ π.SameCycle b x
   ·
    by_cases hy : π.SameCycle a y ∨ π.SameCycle b y
    · exact Or.inr ⟨hx, hy⟩
    ·
     push Not at hy
     obtain ⟨k, hk⟩ := (qb π' y x).mp hxy.symm
     rw [qcd y hy.1 hy.2 k] at hk
     have hpy : π.SameCycle y x := (qb π y x).mpr ⟨k, hk⟩
     rcases hx with hxa | hxb
     · exact (hy.1 (hxa.trans hpy.symm)).elim
     · exact (hy.2 (hxb.trans hpy.symm)).elim
   ·
    push Not at hx
    obtain ⟨k, hk⟩ := (qb π' x y).mp hxy
    rw [qcd x hx.1 hx.2 k] at hk
    exact Or.inl ((qb π x y).mpr ⟨k, hk⟩)
  ·
   rintro (hxy | ⟨hx, hy⟩)
   ·
    by_cases hxa : π.SameCycle a x
    · exact (qdj x hxa).symm.trans (qdj y (hxa.trans hxy))
    ·
     by_cases hxb : π.SameCycle b x
     · exact (qc1 x hxb).symm.trans (qc1 y (hxb.trans hxy))
     ·
      obtain ⟨k, hk⟩ := (qb π x y).mp hxy
      exact (qb π' x y).mpr ⟨k, (qcd x hxa hxb k).trans hk⟩
   ·
    have hx' : π'.SameCycle a x := hx.elim (qdj x) (qc1 x)
    have hy' : π'.SameCycle a y := hy.elim (qdj y) (qc1 y)
    exact hx'.symm.trans hy'
 let f : {o : zr π // o ≠ zb π b} → zr π' := fun o =>
  Quotient.liftOn o.1 (fun d => zb π' d) (fun x y hxy =>
   (qa π' x y).mpr ((q67 x y).mpr (Or.inl hxy)))
 have qi9 : Function.Bijective f := by
  constructor
  ·
   rintro ⟨o1, ho1⟩ ⟨o2, ho2⟩ heq
   induction o1 using Quotient.ind with
   | _ x =>
    induction o2 using Quotient.ind with
    | _ y =>
     apply Subtype.ext
     have hxy := (qa π' x y).mp heq
     rcases (q67 x y).mp hxy with h | ⟨hx, hy⟩
     · exact (qa π x y).mpr h
     ·
      have hxb : ¬ π.SameCycle b x := fun h => ho1 ((qa π x b).mpr h.symm)
      have hyb : ¬ π.SameCycle b y := fun h => ho2 ((qa π y b).mpr h.symm)
      have hxa := hx.resolve_right hxb
      have hya := hy.resolve_right hyb
      exact (qa π x y).mpr (hxa.symm.trans hya)
  ·
   intro o
   induction o using Quotient.ind with
   | _ x =>
    by_cases hxb : π.SameCycle b x
    ·
     refine ⟨⟨zb π a, fun h => hnot ((qa π a b).mp h)⟩, ?_⟩
     exact (qa π' a x).mpr (qc1 x hxb)
    · refine ⟨⟨zb π x, fun h => hxb ((qa π x b).mp h).symm⟩, rfl⟩
 have qdu := Fintype.card_of_bijective qi9
 rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq] at qdu
 have hpos : 1 ≤ Fintype.card (zr π) :=
  Fintype.card_pos_iff.mpr ⟨zb π a⟩
 rw [qd, qd]
 dsimp only [π'] at qdu
 omega
lemma zi {D : Type} [Fintype D] (π : Equiv.Perm D)
  {a b : D} (hab : a ≠ b) (qbz : π.SameCycle a b) :
  qp π + 1 = qp (π * Equiv.swap a b) := by
 let π' := π * Equiv.swap a b
 have hnot : ¬ π'.SameCycle a b := by
  obtain ⟨m, hm0, hm, qvi⟩ := zk π qbz.symm
  have q12 : ∀ j, j < m → (π' ^ (j + 1)) a = (π ^ (j + 1)) b := by
   intro j hj
   rw [pow_succ, Equiv.Perm.mul_apply]
   have h1 : π' a = π b := by simp [π']
   rw [h1, pow_succ, Equiv.Perm.mul_apply]
   apply qah
   intro r hr
   refine ⟨?_, ?_⟩
   · rw [← Equiv.Perm.mul_apply, ← pow_succ]; exact (qvi (r + 1) (by omega) (by omega)).2
   · rw [← Equiv.Perm.mul_apply, ← pow_succ]; exact (qvi (r + 1) (by omega) (by omega)).1
  have qlb : (π' ^ m) a = a := by
   have := q12 (m - 1) (by omega)
   rw [show m - 1 + 1 = m by omega] at this
   exact this.trans hm
  intro h
  obtain ⟨k, hk⟩ := (qb π' a b).mp h
  have hmod : (π' ^ (k % m)) a = b := by
   rw [← hk]
   have hmul : ∀ q : ℕ, (π' ^ (m * q)) a = a := by
    intro q; induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, qlb, ih]
   conv_rhs => rw [← Nat.div_add_mod k m, add_comm, pow_add, Equiv.Perm.mul_apply, hmul]
  by_cases h0 : k % m = 0
  · simp only [h0, pow_zero, Equiv.Perm.coe_one, id_eq] at hmod; exact hab hmod
  ·
   have hlt : k % m < m := Nat.mod_lt k hm0
   have hs := q12 (k % m - 1) (by omega)
   rw [show k % m - 1 + 1 = k % m by omega, hmod] at hs
   exact (qvi (k % m) (by omega) hlt).1 hs.symm
 have h := qx π' hnot
 have zbb : π' * Equiv.swap a b = π := by simp [π', mul_assoc]
 rwa [zbb] at h
lemma qhl {D : Type} [Fintype D] (π : Equiv.Perm D) (a b : D) :
  qp (π * Equiv.swap a b) ≤ qp π + 1 := by
 by_cases hab : a = b
 ·
  subst hab
  have h1 : Equiv.swap a a = (1 : Equiv.Perm D) := Equiv.swap_self a
  rw [h1, mul_one]; omega
 ·
  by_cases hs : π.SameCycle a b
  · have := zi π hab hs; omega
  · have := qx π hs; omega
lemma qe6 {D : Type} [Fintype D] (π α : Equiv.Perm D)
  (hα : ∀ d, α (α d) = d) :
  2 * qp (π * α) ≤ 2 * qp π + (Finset.univ.filter fun d => α d ≠ d).card := by
 generalize hk : (Finset.univ.filter fun d => α d ≠ d).card = k
 induction k using Nat.strong_induction_on generalizing α with
 | h k ih =>
  by_cases hk0 : k = 0
  ·
   subst hk0
   have hα1 : α = 1 := by
    ext d
    have hmem : d ∉ Finset.univ.filter (fun d => α d ≠ d) := by
     rw [Finset.card_eq_zero.mp hk]; simp
    simpa using hmem
   simp [hα1]
  ·
   have hne : (Finset.univ.filter fun d => α d ≠ d).Nonempty :=
    Finset.card_pos.mp (by omega)
   obtain ⟨d, hd⟩ := hne
   have hda : α d ≠ d := (Finset.mem_filter.mp hd).2
   let t := Equiv.swap d (α d)
   let α' := α * t
   have q3g : ∀ x, α' (α' x) = x := by
    intro x
    by_cases hx1 : x = d
    · subst hx1; simp [α', t, hα]
    ·
     by_cases hx2 : x = α d
     · subst hx2; simp [α', t]
     ·
      have zbc : α x ≠ d := fun h => hx2 (by rw [← h, hα])
      have zbd : α x ≠ α d := fun h => hx1 (α.injective h)
      simp [α', t, Equiv.swap_apply_of_ne_of_ne hx1 hx2,
       Equiv.swap_apply_of_ne_of_ne zbc zbd, hα]
   have hset : (Finset.univ.filter fun x => α' x ≠ x) =
     (Finset.univ.filter fun x => α x ≠ x) \ {d, α d} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
     Finset.mem_insert, Finset.mem_singleton, not_or]
    by_cases hx1 : x = d
    · subst hx1; simp [α', t, hα]
    ·
     by_cases hx2 : x = α d
     · subst hx2; simp [α', t, hα]
     · simp [α', t, Equiv.swap_apply_of_ne_of_ne hx1 hx2, hx1, hx2]
   have hsub : ({d, α d} : Finset D) ⊆ Finset.univ.filter fun x => α x ≠ x := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx with rfl | rfl
    · exact hda
    · rw [hα]; exact hda.symm
   have qky : ({d, α d} : Finset D).card = 2 := by
    rw [Finset.card_insert_of_notMem (by simp [hda.symm]), Finset.card_singleton]
   have q13 : (Finset.univ.filter fun x => α' x ≠ x).card = k - 2 := by
    rw [hset, Finset.card_sdiff_of_subset hsub, hk, qky]
   have h2le : 2 ≤ k := by rw [← hk, ← qky]; exact Finset.card_le_card hsub
   have hih := ih (k - 2) (by omega) α' q3g q13
   have hmul : π * α = (π * α') * Equiv.swap d (α d) := by simp [α', t, mul_assoc]
   have zs := qhl (π * α') d (α d)
   rw [hmul]
   omega
lemma qe7 {D : Type} [Fintype D] (α : Equiv.Perm D)
  (hsq : ∀ d, α (α d) = d) (hne : ∀ d, α d ≠ d) :
  2 * (Fintype.card D / 2) = Fintype.card D := by
 have zbe : Even (Fintype.card D) := by
  suffices ∀ s : Finset D, (∀ x ∈ s, α x ∈ s) → Even s.card from
   this Finset.univ (fun _ _ => Finset.mem_univ _)
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
   intro qkf
   by_cases hs : s = ∅
   · subst hs; simp
   ·
    obtain ⟨d, hd⟩ := Finset.nonempty_iff_ne_empty.mpr hs
    let s' := s \ {d, α d}
    have hsub : ({d, α d} : Finset D) ⊆ s := by
     intro x hx
     rcases Finset.mem_insert.mp hx with rfl | hx
     · exact hd
     · rw [Finset.mem_singleton.mp hx]; exact qkf d hd
    have hlt : s' ⊂ s := by
     refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, ?_⟩
     intro heq
     have : d ∈ s' := heq.symm ▸ hd
     simp [s'] at this
    have hcl' : ∀ x ∈ s', α x ∈ s' := by
     intro x hx
     simp only [s', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hx ⊢
     refine ⟨qkf x hx.1, fun h => hx.2.2 (by rw [← h, hsq]),
      fun h => hx.2.1 (α.injective h)⟩
    have hev' := ih s' hlt hcl'
    have qky : ({d, α d} : Finset D).card = 2 := by
     rw [Finset.card_insert_of_notMem (by simp [(hne d).symm]), Finset.card_singleton]
    have hcs : s'.card + 2 = s.card := by
     rw [← qky, Finset.card_sdiff_of_subset hsub]
     have := Finset.card_le_card hsub; omega
    rw [← hcs]
    exact hev'.add ⟨1, rfl⟩
 obtain ⟨m, hm⟩ := zbe
 omega
def q9 {D : Type} (π : Equiv.Perm D) (x : D) : Equiv.Perm {d : D // d ≠ x} where
 toFun d := ⟨if π d.1 = x then π x else π d.1, by
  split_ifs with h
  · intro hxx; exact d.2 (π.injective (h.trans hxx.symm))
  · exact h⟩
 invFun d := ⟨if π⁻¹ d.1 = x then π⁻¹ x else π⁻¹ d.1, by
  split_ifs with h
  · intro hxx; exact d.2 (π⁻¹.injective (h.trans hxx.symm))
  · exact h⟩
 left_inv d := by
  apply Subtype.ext
  dsimp only
  by_cases h1 : π d.1 = x
  ·
   simp only [h1, ite_true]
   have h2 : π⁻¹ (π x) = x := by simp
   simp only [h2, ite_true]
   exact π.injective (by simp [h1])
  ·
   simp only [h1, ite_false]
   have h2 : π⁻¹ (π d.1) = d.1 := by simp
   simp only [h2, d.2, ite_false]
 right_inv d := by
  apply Subtype.ext
  dsimp only
  by_cases h1 : π⁻¹ d.1 = x
  ·
   simp only [h1, ite_true]
   have h2 : π (π⁻¹ x) = x := by simp
   simp only [h2, ite_true]
   exact π⁻¹.injective (by simp [h1])
  ·
   simp only [h1, ite_false]
   have h2 : π (π⁻¹ d.1) = d.1 := by simp
   simp only [h2, d.2, ite_false]
@[local simp] lemma qbi {D : Type} (π : Equiv.Perm D) (x : D) (d : {d : D // d ≠ x}) :
  (q9 π x d).1 = if π d.1 = x then π x else π d.1 := rfl
lemma z3 {D : Type} [Fintype D] (π : Equiv.Perm D) (x : D)
  (a b : {d : D // d ≠ x}) :
  (q9 π x).SameCycle a b ↔ π.SameCycle a.1 b.1 := by
 constructor
 ·
  intro h
  obtain ⟨k, hk⟩ := (qb (q9 π x) a b).mp h
  suffices ∀ (n : ℕ) (u : {d : D // d ≠ x}), π.SameCycle u.1 ((q9 π x ^ n) u).1 by
   simpa [hk] using this k a
  intro n
  induction n with
  | zero => intro u; simp [Equiv.Perm.SameCycle.refl]
  | succ n ih =>
   intro u
   rw [pow_succ, Equiv.Perm.mul_apply]
   have zs : π.SameCycle u.1 (q9 π x u).1 := by
    dsimp [q9]
    split_ifs with h1
    · exact ⟨2, by simp [pow_two, h1]⟩
    · exact ⟨1, by simp⟩
   exact zs.trans (ih _)
 ·
  intro h
  obtain ⟨k, hk⟩ := (qb π a.1 b.1).mp h
  clear h
  induction k using Nat.strong_induction_on generalizing a with
  | h k ih =>
   cases k with
   | zero =>
    have : a = b := Subtype.ext (by simpa using hk)
    subst this; exact Equiv.Perm.SameCycle.refl _ _
   | succ k =>
    rw [pow_succ, Equiv.Perm.mul_apply] at hk
    by_cases hax : π a.1 = x
    ·
     cases k with
     | zero =>
      simp only [pow_zero, Equiv.Perm.coe_one, id_eq] at hk
      exact (b.2 (hk.symm.trans hax)).elim
     | succ k' =>
      rw [pow_succ, Equiv.Perm.mul_apply, hax] at hk
      let next : {d : D // d ≠ x} := ⟨π x, fun hxx => a.2 (π.injective (hax.trans hxx.symm))⟩
      have zs : (q9 π x).SameCycle a next :=
       ⟨1, by apply Subtype.ext; simp [q9, hax, next]⟩
      exact zs.trans (ih k' (by omega) next hk)
    ·
     let next : {d : D // d ≠ x} := ⟨π a.1, hax⟩
     have zs : (q9 π x).SameCycle a next :=
      ⟨1, by apply Subtype.ext; simp [q9, hax, next]⟩
     exact zs.trans (ih k (by omega) next hk)
lemma qbs {D : Type} [Fintype D] (π : Equiv.Perm D) (x : D)
  (hx : π x ≠ x) : qp (q9 π x) = qp π := by
 let f : zr (q9 π x) → zr π := fun o =>
  Quotient.liftOn o (fun d => zb π d.1) (fun a b hab =>
   (qa π a.1 b.1).mpr ((z3 π x a b).mp hab))
 have hf : Function.Bijective f := by
  constructor
  ·
   intro o1 o2 heq
   induction o1 using Quotient.ind with
   | _ a =>
    induction o2 using Quotient.ind with
    | _ b =>
     exact (qa (q9 π x) a b).mpr
      ((z3 π x a b).mpr ((qa π a.1 b.1).mp heq))
  ·
   intro o
   induction o using Quotient.ind with
   | _ d =>
    by_cases hdx : d = x
    ·
     subst hdx
     refine ⟨zb (q9 π d) ⟨π d, hx⟩, ?_⟩
     exact qew π d
    · exact ⟨zb (q9 π x) ⟨d, hdx⟩, rfl⟩
 rw [qd, qd]
 exact Fintype.card_of_bijective hf
lemma qgf {D : Type} [Fintype D] (π : Equiv.Perm D) (x : D)
  (hx : π x = x) : qp (q9 π x) + 1 = qp π := by
 let f : zr (q9 π x) → {o : zr π // o ≠ zb π x} := fun o =>
  Quotient.liftOn o (fun d => ⟨zb π d.1, by
   intro heq
   obtain ⟨k, hk⟩ := (qb π x d.1).mp ((qa π d.1 x).mp heq).symm
   have hfix : ∀ n : ℕ, (π ^ n) x = x := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hx]
   exact d.2 (hk.symm.trans (hfix k))⟩) (fun a b hab =>
   Subtype.ext ((qa π a.1 b.1).mpr ((z3 π x a b).mp hab)))
 have hf : Function.Bijective f := by
  constructor
  ·
   intro o1 o2 heq
   induction o1 using Quotient.ind with
   | _ a =>
    induction o2 using Quotient.ind with
    | _ b =>
     exact (qa (q9 π x) a b).mpr
      ((z3 π x a b).mpr
       ((qa π a.1 b.1).mp (congrArg Subtype.val heq)))
  ·
   rintro ⟨o, ho⟩
   induction o using Quotient.ind with
   | _ d =>
    have hdx : d ≠ x := fun h => ho (by subst h; rfl)
    exact ⟨zb (q9 π x) ⟨d, hdx⟩, Subtype.ext rfl⟩
 have hc := Fintype.card_of_bijective hf
 rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq] at hc
 have hpos : 1 ≤ Fintype.card (zr π) := Fintype.card_pos_iff.mpr ⟨zb π x⟩
 rw [qd, qd]
 omega
lemma qe8 {qb5 qb6 : Type} [Fintype qb5] [Fintype qb6]
  (e : qb5 ≃ qb6) (qbf : Equiv.Perm qb5) (qce : Equiv.Perm qb6)
  (he : ∀ d, e (qbf d) = qce (e d)) :
  qp qbf = qp qce := by
 have q68 : ∀ (n : ℕ) (d : qb5), e ((qbf ^ n) d) = (qce ^ n) (e d) := by
  intro n; induction n with
  | zero => intro d; rfl
  | succ n ih => intro d; rw [pow_succ', Equiv.Perm.mul_apply, he, ih, ← Equiv.Perm.mul_apply, ← pow_succ']
 have qbz : ∀ a b, qbf.SameCycle a b ↔ qce.SameCycle (e a) (e b) := by
  intro a b
  rw [qb, qb]
  constructor
  · rintro ⟨k, rfl⟩; exact ⟨k, (q68 k a).symm⟩
  · rintro ⟨k, hk⟩; exact ⟨k, e.injective ((q68 k a).trans hk)⟩
 let f : zr qbf → zr qce := fun o =>
  Quotient.liftOn o (fun d => zb qce (e d))
   (fun a b hab => (qa qce _ _).mpr ((qbz a b).mp hab))
 have hf : Function.Bijective f := by
  constructor
  ·
   intro o1 o2 h
   induction o1 using Quotient.ind with
   | _ a =>
    induction o2 using Quotient.ind with
    | _ b =>
     exact (qa qbf a b).mpr ((qbz a b).mpr ((qa qce _ _).mp h))
  ·
   intro o
   induction o using Quotient.ind with
   | _ y =>
    refine ⟨zb qbf (e.symm y), ?_⟩
    change zb qce (e (e.symm y)) = zb qce y
    simp
 rw [qd, qd]
 exact Fintype.card_of_bijective hf
def qac {D : Type} (π : Equiv.Perm D) (a b : D) (hab : b ≠ a) :
  Equiv.Perm {x : D // x ≠ a ∧ x ≠ b} :=
 let e : {x : D // x ≠ a ∧ x ≠ b} ≃ {y : {x : D // x ≠ a} // y ≠ ⟨b, hab⟩} :=
  {
   toFun := fun x => ⟨⟨x.1, x.2.1⟩, fun h => x.2.2 (congrArg Subtype.val h)⟩
   invFun := fun y => ⟨y.1.1, y.1.2, fun h => y.2 (Subtype.ext h)⟩
   left_inv := fun _ => rfl
   right_inv := fun _ => rfl }
 e.trans ((q9 (q9 π a) ⟨b, hab⟩).trans e.symm)
@[local simp] lemma z7 {D : Type} (π : Equiv.Perm D) (a b : D) (hab : b ≠ a)
  (d : {x : D // x ≠ a ∧ x ≠ b}) :
  (qac π a b hab d).1 =
   if (if π d.1 = a then π a else π d.1) = b
   then (if π b = a then π a else π b)
   else (if π d.1 = a then π a else π d.1) := by
 dsimp only [qac, Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
 rw [qbi]
 by_cases h : (if π d.1 = a then π a else π d.1) = b
 ·
  have h' : q9 π a ⟨d.1, d.2.1⟩ = ⟨b, hab⟩ := Subtype.ext (by rw [qbi]; exact h)
  rw [if_pos h', if_pos h, qbi]
 ·
  have h' : q9 π a ⟨d.1, d.2.1⟩ ≠ ⟨b, hab⟩ := fun heq =>
   h (by have := congrArg Subtype.val heq; rwa [qbi] at this)
  rw [if_neg h', if_neg h, qbi]
lemma qee {D : Type} [Fintype D] (π : Equiv.Perm D) (a b : D) (hab : b ≠ a)
  (u v : {x : D // x ≠ a ∧ x ≠ b}) :
  (qac π a b hab).SameCycle u v ↔ π.SameCycle u.1 v.1 := by
 let e : {x : D // x ≠ a ∧ x ≠ b} ≃ {y : {x : D // x ≠ a} // y ≠ ⟨b, hab⟩} :=
  {
   toFun := fun x => ⟨⟨x.1, x.2.1⟩, fun h => x.2.2 (congrArg Subtype.val h)⟩
   invFun := fun y => ⟨y.1.1, y.1.2, fun h => y.2 (Subtype.ext h)⟩
   left_inv := fun _ => rfl
   right_inv := fun _ => rfl }
 have hpow : ∀ (n : ℕ) (x : {x : D // x ≠ a ∧ x ≠ b}),
   e (((qac π a b hab) ^ n) x) = ((q9 (q9 π a) ⟨b, hab⟩) ^ n) (e x) := by
  intro n; induction n with
  | zero => intro x; rfl
  | succ n ih =>
   intro x
   rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply, ← ih]
   change e ((e.trans ((q9 (q9 π a) ⟨b, hab⟩).trans e.symm)) _) = _
   simp
 have h1 : (qac π a b hab).SameCycle u v ↔
   (q9 (q9 π a) ⟨b, hab⟩).SameCycle (e u) (e v) := by
  rw [qb, qb]
  constructor
  · rintro ⟨k, rfl⟩; exact ⟨k, (hpow k u).symm⟩
  · rintro ⟨k, hk⟩; exact ⟨k, e.injective ((hpow k u).trans hk)⟩
 rw [h1, z3, z3]
 rfl
lemma qa4 {D : Type} [Fintype D] (π : Equiv.Perm D) (a b : D) (hab : b ≠ a)
  (ha : π a ≠ a) (hb : q9 π a ⟨b, hab⟩ ≠ ⟨b, hab⟩) :
  qp (qac π a b hab) = qp π := by
 let e : {x : D // x ≠ a ∧ x ≠ b} ≃ {y : {x : D // x ≠ a} // y ≠ ⟨b, hab⟩} :=
  {
   toFun := fun x => ⟨⟨x.1, x.2.1⟩, fun h => x.2.2 (congrArg Subtype.val h)⟩
   invFun := fun y => ⟨y.1.1, y.1.2, fun h => y.2 (Subtype.ext h)⟩
   left_inv := fun _ => rfl
   right_inv := fun _ => rfl }
 have h1 : qp (qac π a b hab) = qp (q9 (q9 π a) ⟨b, hab⟩) :=
  qe8 e _ _ (fun x => by
   change e ((e.trans ((q9 (q9 π a) ⟨b, hab⟩).trans e.symm)) x) = _; simp)
 rw [h1, qbs _ _ hb, qbs _ _ ha]
def qc {D : Type} (π : Equiv.Perm D) (t : D) : Equiv.Perm (Option D) where
 toFun
  | none => some t
  | some d => if π d = t then none else some (π d)
 invFun
  | none => some (π⁻¹ t)
  | some d => if d = t then none else some (π⁻¹ d)
 left_inv o := by
  cases o with
  | none => simp
  | some d =>
   dsimp only
   by_cases h : π d = t
   · rw [if_pos h]; exact congrArg some (π.injective (by simp [h]))
   · rw [if_neg h]; simp [h]
 right_inv o := by
  cases o with
  | none => simp
  | some d =>
   dsimp only
   by_cases h : d = t
   · subst h; simp
   · rw [if_neg h]; simp [h]
lemma zc {D : Type} [Fintype D] (π : Equiv.Perm D) (t : D) :
  qp (qc π t) = qp π := by
 have hne : qc π t none ≠ none := by simp [qc]
 rw [← qbs (qc π t) none hne]
 let e : {o : Option D // o ≠ none} ≃ D :=
  {
   toFun := fun o => o.1.get (Option.isSome_iff_ne_none.mpr o.2)
   invFun := fun d => ⟨some d, Option.some_ne_none d⟩
   left_inv := fun o => by cases h : o.1 with
    | none => exact (o.2 h).elim
    | some d => apply Subtype.ext; simp [h]
   right_inv := fun d => rfl }
 apply qe8 e (q9 (qc π t) none) π
 rintro ⟨o, ho⟩
 cases o with
 | none => exact (ho rfl).elim
 | some d =>
  by_cases h1 : π d = t <;> simp [e, q9, qc, h1]
def qao {D : Type} (π : Equiv.Perm D) : Equiv.Perm (Option D) where
 toFun
  | none => none
  | some d => some (π d)
 invFun
  | none => none
  | some d => some (π⁻¹ d)
 left_inv o := by cases o <;> simp
 right_inv o := by cases o <;> simp
lemma qiv {D : Type} [Fintype D] (π : Equiv.Perm D) :
  qp (qao π) = qp π + 1 := by
 have heq : qao π none = none := rfl
 have h1 := qgf (qao π) none heq
 let e : {o : Option D // o ≠ none} ≃ D :=
  {
   toFun := fun o => o.1.get (Option.isSome_iff_ne_none.mpr o.2)
   invFun := fun d => ⟨some d, Option.some_ne_none d⟩
   left_inv := fun o => by cases h : o.1 with
    | none => exact (o.2 h).elim
    | some d => apply Subtype.ext; simp [h]
   right_inv := fun d => rfl }
 have h2 : qp (q9 (qao π) none) = qp π := by
  apply qe8 e (q9 (qao π) none) π
  rintro ⟨o, ho⟩
  cases o with
  | none => exact (ho rfl).elim
  | some d => simp [e, q9, qao]
 rw [h2] at h1
 exact h1.symm
end
end PermCycles
open PermCycles
structure DartMap (D : Type) where
 α : Equiv.Perm D
 σ : Equiv.Perm D
 α_sq : ∀ d, α (α d) = d
 α_ne : ∀ d, α d ≠ d
namespace DartMap
noncomputable section
open scoped Classical
variable {D : Type} (M : DartMap D)
def φ : Equiv.Perm D := M.σ * M.α
abbrev Vert : Type := zr M.σ
abbrev Face : Type := zr M.φ
def src (d : D) : M.Vert := zb M.σ d
def dst (d : D) : M.Vert := M.src (M.α d)
def face (d : D) : M.Face := zb M.φ d
def V : ℕ := qp M.σ
def F : ℕ := qp M.φ
def E : ℕ := let _ := M; Nat.card D / 2
lemma α_inv : M.α⁻¹ = M.α := by
 ext d; exact M.α.injective (by simp [M.α_sq])
lemma src_σ (d : D) : M.src (M.σ d) = M.src d := qew M.σ d
lemma face_φ (d : D) : M.face (M.φ d) = M.face d := qew M.φ d
lemma face_α (d : D) : M.face (M.α d) = M.face (M.σ d) := by
 have h : M.φ (M.α d) = M.σ d := by simp [φ, M.α_sq]
 rw [← h, M.face_φ]
def graph : SimpleGraph M.Vert where
 Adj u v := u ≠ v ∧ ∃ d : D, M.src d = u ∧ M.dst d = v
 symm := ⟨by
  rintro u v ⟨hne, d, h1, h2⟩
  exact ⟨hne.symm, M.α d, h2, by simpa [dst, M.α_sq] using h1⟩⟩
 loopless := ⟨by rintro u ⟨hne, _⟩; exact hne rfl⟩
def z4 : Prop := Nonempty D ∧ M.graph.Connected
def qj : Prop := M.z4 ∧ M.V + M.F = M.E + 2
def zf : Prop :=
 (∀ d : D, M.src d ≠ M.dst d) ∧
 (∀ d e : D, M.src d = M.src e → M.dst d = M.dst e → d = e)
def q8 : Prop :=
 M.qj ∧ M.zf ∧ (∀ d : D, (M.φ ^ 3) d = d)
variable [Fintype D]
lemma qad : 2 * M.E = Fintype.card D := by
 rw [E, Nat.card_eq_fintype_card]
 exact qe7 M.α M.α_sq M.α_ne
omit [Fintype D] in
lemma qkg {d : D} (h : M.src d ≠ M.dst d) : M.graph.Adj (M.src d) (M.dst d) :=
 ⟨h, d, rfl, rfl⟩
omit [Fintype D] in
lemma quk (d : D) : M.graph.Reachable (M.src d) (M.dst d) := by
 by_cases h : M.src d = M.dst d
 · rw [h]
 · exact (M.qkg h).reachable
def qy (d : D) : DartMap {x : D // x ≠ d ∧ x ≠ M.α d} where
 α :=
  {
   toFun := fun x => ⟨M.α x.1,
    ⟨fun h => x.2.2 (M.α.injective (h.trans (M.α_sq d).symm)),
    fun h => x.2.1 (M.α.injective h)⟩⟩
   invFun := fun x => ⟨M.α x.1,
    ⟨fun h => x.2.2 (M.α.injective (h.trans (M.α_sq d).symm)),
    fun h => x.2.1 (M.α.injective h)⟩⟩
   left_inv := fun x => Subtype.ext (M.α_sq x.1)
   right_inv := fun x => Subtype.ext (M.α_sq x.1) }
 σ := qac (M.σ * Equiv.swap d (M.α d)) d (M.α d) (M.α_ne d)
 α_sq := fun x => Subtype.ext (M.α_sq x.1)
 α_ne := fun x h => M.α_ne x.1 (congrArg Subtype.val h)
lemma qcl (d : D) :
  Fintype.card {x : D // x ≠ d ∧ x ≠ M.α d} + 2 = Fintype.card D := by
 have hsub : ({d, M.α d} : Finset D) ⊆ Finset.univ := Finset.subset_univ _
 have qky : ({d, M.α d} : Finset D).card = 2 := by
  rw [Finset.card_insert_of_notMem (by simp [(M.α_ne d).symm]), Finset.card_singleton]
 have heq : Fintype.card {x : D // x ≠ d ∧ x ≠ M.α d} =
   (Finset.univ \ ({d, M.α d} : Finset D)).card := by
  rw [Fintype.card_subtype]
  congr 1; ext x; simp [not_or]
 rw [heq, Finset.card_sdiff_of_subset hsub, Finset.card_univ, qky]
 have hle : 2 ≤ Fintype.card D := by
  rw [← qky, ← Finset.card_univ]; exact Finset.card_le_card hsub
 omega
lemma qik (d : D) : (M.qy d).E + 1 = M.E := by
 have h1 := M.qad
 have h2 := (M.qy d).qad
 have h3 := M.qcl d
 omega
omit [Fintype D] in
lemma qft (d : D) :
  (M.qy d).φ = qac M.φ d (M.α d) (M.α_ne d) := by
 ext ⟨x, hxd, hxαd⟩
 have qvj : M.α x ≠ d := fun h => hxαd (M.α.injective (h.trans (M.α_sq d).symm))
 have qrv : M.α x ≠ M.α d := fun h => hxd (M.α.injective h)
 have qy9 : (M.σ * Equiv.swap d (M.α d)) (M.α x) = M.φ x := by
  simp [φ, Equiv.swap_apply_of_ne_of_ne qvj qrv]
 have qvk : (M.σ * Equiv.swap d (M.α d)) d = M.φ d := by simp [φ]
 have qza : (M.σ * Equiv.swap d (M.α d)) (M.α d) = M.φ (M.α d) := by simp [φ, M.α_sq]
 change ((qac (M.σ * Equiv.swap d (M.α d)) d (M.α d) (M.α_ne d))
  ((M.qy d).α ⟨x, hxd, hxαd⟩)).1 = (qac M.φ d (M.α d) (M.α_ne d) ⟨x, hxd, hxαd⟩).1
 rw [z7, z7]
 change (if (if (M.σ * Equiv.swap d (M.α d)) (M.α x) = d then (M.σ * Equiv.swap d (M.α d)) d
   else (M.σ * Equiv.swap d (M.α d)) (M.α x)) = M.α d
  then if (M.σ * Equiv.swap d (M.α d)) (M.α d) = d then (M.σ * Equiv.swap d (M.α d)) d
   else (M.σ * Equiv.swap d (M.α d)) (M.α d)
  else if (M.σ * Equiv.swap d (M.α d)) (M.α x) = d then (M.σ * Equiv.swap d (M.α d)) d
   else (M.σ * Equiv.swap d (M.α d)) (M.α x)) = _
 simp only [qy9, qvk, qza]
lemma zg {D : Type} [Fintype D] (π : Equiv.Perm D) {d x : D}
  (hfix : π d = d) (hs : π.SameCycle d x) : x = d := by
 obtain ⟨k, hk⟩ := (qb π d x).mp hs
 have hpow : ∀ n : ℕ, (π ^ n) d = d := by
  intro n; induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hfix]
 exact hk.symm.trans (hpow k)
lemma qf6 (d : D) (qam : M.z4) (hne : M.src d ≠ M.dst d)
  (qdu : 4 ≤ Fintype.card D) :
  ¬ (M.σ (M.α d) = M.α d ∧ M.σ d = d) := by
 rintro ⟨h1, h2⟩
 have q13 := M.qcl d
 have hne' : Nonempty {x : D // x ≠ d ∧ x ≠ M.α d} := Fintype.card_pos_iff.mp (by omega)
 obtain ⟨⟨x, hxd, hxαd⟩⟩ := hne'
 have qzb : ∀ {a b : M.Vert}, M.graph.Walk a b →
   (a = M.src d ∨ a = M.dst d) → (b = M.src d ∨ b = M.dst d) := by
  intro a b w
  induction w with
  | nil => exact id
  | @cons u z _ hadj _ ih =>
   intro hu
   apply ih
   rcases hadj with ⟨_, e, heu, hez⟩
   rcases hu with rfl | rfl
   ·
    have hed : e = d := zg M.σ h2 ((qa M.σ d e).mp heu.symm)
    subst hed; exact Or.inr hez.symm
   ·
    have hed : e = M.α d := zg M.σ h1 ((qa M.σ (M.α d) e).mp heu.symm)
    subst hed; exact Or.inl (by simpa [dst, M.α_sq] using hez.symm)
 obtain ⟨w⟩ := qam.2 (M.src d) (M.src x)
 rcases qzb w (Or.inl rfl) with hx1 | hx2
 · exact hxd (zg M.σ h2 ((qa M.σ d x).mp hx1.symm))
 · exact hxαd (zg M.σ h1 ((qa M.σ (M.α d) x).mp hx2.symm))
lemma zh (d : D) (hne : M.src d ≠ M.dst d)
  (a b : {x : D // x ≠ d ∧ x ≠ M.α d}) :
  (M.qy d).σ.SameCycle a b ↔
   M.σ.SameCycle a.1 b.1 ∨
   ((M.σ.SameCycle d a.1 ∨ M.σ.SameCycle (M.α d) a.1) ∧
   (M.σ.SameCycle d b.1 ∨ M.σ.SameCycle (M.α d) b.1)) := by
 let qdh := M.σ * Equiv.swap d (M.α d)
 change (qac qdh d (M.α d) (M.α_ne d)).SameCycle a b ↔ _
 rw [qee]
 have qdk : ¬ M.σ.SameCycle d (M.α d) := fun h => hne ((qa M.σ _ _).mpr h)
 have qvl : ∀ x y : D, qdh.SameCycle x y ↔
   M.σ.SameCycle x y ∨
   ((M.σ.SameCycle d x ∨ M.σ.SameCycle (M.α d) x) ∧
   (M.σ.SameCycle d y ∨ M.σ.SameCycle (M.α d) y)) := by
  have qp3 : ∀ k : ℕ, (M.σ ^ k) (M.α d) ≠ d := fun k hk =>
   qdk (Equiv.Perm.SameCycle.symm ⟨k, by simpa using hk⟩)
  have qp4 : ∀ k : ℕ, (M.σ ^ k) d ≠ M.α d := fun k hk => qdk ⟨k, by simpa using hk⟩
  obtain ⟨kb, hkb0, hkb, qls⟩ := zk M.σ (Equiv.Perm.SameCycle.refl M.σ (M.α d))
  obtain ⟨ka, hka0, hka, qlt⟩ := zk M.σ (Equiv.Perm.SameCycle.refl M.σ d)
  have qbh : ∀ j, j < kb → (qdh ^ (j + 1)) d = (M.σ ^ (j + 1)) (M.α d) := by
   intro j hj
   rw [pow_succ, Equiv.Perm.mul_apply]
   have h1' : qdh d = M.σ (M.α d) := by simp [qdh]
   rw [h1', pow_succ, Equiv.Perm.mul_apply]
   apply qah
   intro r hr
   refine ⟨?_, ?_⟩
   · rw [← Equiv.Perm.mul_apply, ← pow_succ]; exact qp3 (r + 1)
   · rw [← Equiv.Perm.mul_apply, ← pow_succ]; exact (qls (r + 1) (by omega) (by omega)).1
  have qi8 : (qdh ^ kb) d = M.α d := by
   have := qbh (kb - 1) (by omega)
   rw [show kb - 1 + 1 = kb by omega] at this
   exact this.trans hkb
  have qdi : ∀ j, j < ka → (qdh ^ (j + 1)) (M.α d) = (M.σ ^ (j + 1)) d := by
   intro j hj
   rw [pow_succ, Equiv.Perm.mul_apply]
   have h1' : qdh (M.α d) = M.σ d := by simp [qdh]
   rw [h1', pow_succ, Equiv.Perm.mul_apply]
   apply qah
   intro r hr
   refine ⟨?_, ?_⟩
   · rw [← Equiv.Perm.mul_apply, ← pow_succ]; exact (qlt (r + 1) (by omega) (by omega)).1
   · rw [← Equiv.Perm.mul_apply, ← pow_succ]; exact qp4 (r + 1)
  have qed : qdh.SameCycle d (M.α d) := (qb qdh d (M.α d)).mpr ⟨kb, qi8⟩
  have qdj : ∀ x, M.σ.SameCycle d x → qdh.SameCycle d x := by
   intro x hx
   obtain ⟨k, _, hk⟩ := q2 M.σ hx
   have hmod : (M.σ ^ (k % ka)) d = x := by
    rw [← hk]
    have hmul : ∀ q : ℕ, (M.σ ^ (ka * q)) d = d := by
     intro q; induction q with
     | zero => simp
     | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hka, ih]
    conv_rhs => rw [← Nat.div_add_mod k ka, add_comm, pow_add, Equiv.Perm.mul_apply, hmul]
   by_cases hm : k % ka = 0
   ·
    have qoj : x = d := by simpa [hm] using hmod.symm
    rw [qoj]
   ·
    have hlt : k % ka < ka := Nat.mod_lt k hka0
    have zs := qdi (k % ka - 1) (by omega)
    rw [show k % ka - 1 + 1 = k % ka by omega, hmod] at zs
    exact qed.trans ((qb qdh (M.α d) x).mpr ⟨k % ka, zs⟩)
  have qc1 : ∀ x, M.σ.SameCycle (M.α d) x → qdh.SameCycle d x := by
   intro x hx
   obtain ⟨k, _, hk⟩ := q2 M.σ hx
   have hmod : (M.σ ^ (k % kb)) (M.α d) = x := by
    rw [← hk]
    have hmul : ∀ q : ℕ, (M.σ ^ (kb * q)) (M.α d) = M.α d := by
     intro q; induction q with
     | zero => simp
     | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hkb, ih]
    conv_rhs => rw [← Nat.div_add_mod k kb, add_comm, pow_add, Equiv.Perm.mul_apply, hmul]
   by_cases hm : k % kb = 0
   ·
    have : x = M.α d := by simpa [hm] using hmod.symm
    subst this; exact qed
   ·
    have hlt : k % kb < kb := Nat.mod_lt k hkb0
    have zs := qbh (k % kb - 1) (by omega)
    rw [show k % kb - 1 + 1 = k % kb by omega, hmod] at zs
    exact (qb qdh d x).mpr ⟨k % kb, zs⟩
  have qcd : ∀ x, ¬ M.σ.SameCycle d x → ¬ M.σ.SameCycle (M.α d) x →
    ∀ k : ℕ, (qdh ^ k) x = (M.σ ^ k) x := by
   intro x hxa hxb k
   apply qah
   intro j _
   constructor
   ·
    intro heq; exact hxa ⟨-(j : ℤ), by
     rw [← heq, ← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add]; simp⟩
   ·
    intro heq; exact hxb ⟨-(j : ℤ), by
     rw [← heq, ← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add]; simp⟩
  intro x y
  constructor
  ·
   intro hxy
   by_cases hx : M.σ.SameCycle d x ∨ M.σ.SameCycle (M.α d) x
   ·
    by_cases hy : M.σ.SameCycle d y ∨ M.σ.SameCycle (M.α d) y
    · exact Or.inr ⟨hx, hy⟩
    ·
     push Not at hy
     obtain ⟨k, hk⟩ := (qb qdh y x).mp hxy.symm
     rw [qcd y hy.1 hy.2 k] at hk
     have hpy : M.σ.SameCycle y x := (qb M.σ y x).mpr ⟨k, hk⟩
     rcases hx with hxa | hxb
     · exact (hy.1 (hxa.trans hpy.symm)).elim
     · exact (hy.2 (hxb.trans hpy.symm)).elim
   ·
    push Not at hx
    obtain ⟨k, hk⟩ := (qb qdh x y).mp hxy
    rw [qcd x hx.1 hx.2 k] at hk
    exact Or.inl ((qb M.σ x y).mpr ⟨k, hk⟩)
  ·
   rintro (hxy | ⟨hx, hy⟩)
   ·
    by_cases hxa : M.σ.SameCycle d x
    · exact (qdj x hxa).symm.trans (qdj y (hxa.trans hxy))
    ·
     by_cases hxb : M.σ.SameCycle (M.α d) x
     · exact (qc1 x hxb).symm.trans (qc1 y (hxb.trans hxy))
     ·
      obtain ⟨k, hk⟩ := (qb M.σ x y).mp hxy
      exact (qb qdh x y).mpr ⟨k, (qcd x hxa hxb k).trans hk⟩
   · exact (hx.elim (qdj x) (qc1 x)).symm.trans (hy.elim (qdj y) (qc1 y))
 exact qvl a.1 b.1
lemma qdl (d : D) (qam : M.z4) (hne : M.src d ≠ M.dst d)
  (qdu : 4 ≤ Fintype.card D) :
  (M.qy d).z4 ∧
  (M.qy d).V + 1 = M.V ∧
  (M.qy d).F = M.F ∧
  (M.qy d).E + 1 = M.E ∧
  ∃ (q : M.Vert → (M.qy d).Vert),
   Function.Surjective q ∧
   (∀ x : {x : D // x ≠ d ∧ x ≠ M.α d}, q (M.src x.1) = (M.qy d).src x) ∧
   (∀ u v : M.Vert, q u = q v ↔ u = v ∨ (u = M.src d ∧ v = M.dst d) ∨ (u = M.dst d ∧ v = M.src d)) := by
 have hE := M.qik d
 have qok := M.qf6 d qam hne qdu
 let qdh := M.σ * Equiv.swap d (M.α d)
 let ze0 := q9 qdh d
 have qdk : ¬ M.σ.SameCycle d (M.α d) := fun h => hne ((qa M.σ _ _).mpr h)
 have hV1 : qp qdh + 1 = M.V := qx M.σ qdk
 have qvk : qdh d ≠ d := by
  intro h; have : M.σ (M.α d) = d := by simpa [qdh] using h
  exact qdk (Equiv.Perm.SameCycle.symm ⟨1, by simpa using this⟩)
 have qzc : q9 qdh d ⟨M.α d, M.α_ne d⟩ ≠ ⟨M.α d, M.α_ne d⟩ := by
  intro h
  have hval := congrArg Subtype.val h
  rw [qbi] at hval
  split_ifs at hval with hif
  · exact qok ⟨by simpa [qdh] using hval, by simpa [qdh] using hif⟩
  · exact qdk ⟨1, by simpa [qdh] using hval⟩
 have qzd : (M.qy d).V = qp qdh :=
  qa4 qdh d (M.α d) (M.α_ne d) qvk qzc
 have hV : (M.qy d).V + 1 = M.V := by omega
 have qvm : M.φ d ≠ d := by
  intro h; apply hne
  have : M.src (M.σ (M.α d)) = M.src d := congrArg M.src h
  rw [M.src_σ] at this
  exact this.symm
 have qja : q9 M.φ d ⟨M.α d, M.α_ne d⟩ ≠ ⟨M.α d, M.α_ne d⟩ := by
  intro h
  have hval := congrArg Subtype.val h
  rw [qbi] at hval
  split_ifs at hval with hif
  · exact qok ⟨by simpa [φ] using hval, by simpa [φ, M.α_sq] using hif⟩
  · exact qdk ⟨1, by simpa [φ, M.α_sq] using hval⟩
 have hF : (M.qy d).F = M.F := by
  change qp (M.qy d).φ = qp M.φ
  rw [M.qft d]
  exact qa4 M.φ d (M.α d) (M.α_ne d) qvm qja
 have q69 : ∃ w : {x : D // x ≠ d ∧ x ≠ M.α d}, M.src w.1 = M.src d ∨ M.src w.1 = M.dst d := by
  by_cases h1 : M.σ d ≠ d
  · refine ⟨⟨M.σ d, h1, fun h => qdk ⟨1, by simpa using h⟩⟩, Or.inl (M.src_σ d)⟩
  ·
   push Not at h1
   have h2 : M.σ (M.α d) ≠ M.α d := fun h => qok ⟨h, h1⟩
   refine ⟨⟨M.σ (M.α d), fun h => qdk (Equiv.Perm.SameCycle.symm ⟨1, by simpa using h⟩), h2⟩,
    Or.inr (M.src_σ (M.α d))⟩
 obtain ⟨qck, qvn⟩ := q69
 let q : M.Vert → (M.qy d).Vert := fun u =>
  if u = M.src d ∨ u = M.dst d then (M.qy d).src qck
  else
   Quotient.liftOn u (fun x =>
    if h : x ≠ d ∧ x ≠ M.α d then (M.qy d).src ⟨x, h⟩ else (M.qy d).src qck)
    (fun x y hxy => by
     split_ifs with hx hy hy
     · exact (qa _ _ _).mpr ((M.zh d hne _ _).mpr (Or.inl hxy))
     ·
      push Not at hy
      have h1 : M.σ.SameCycle d x ∨ M.σ.SameCycle (M.α d) x := by
       rcases (by tauto : y = d ∨ y = M.α d) with rfl | rfl
       · exact Or.inl hxy.symm
       · exact Or.inr hxy.symm
      have h2 : M.σ.SameCycle d qck.1 ∨ M.σ.SameCycle (M.α d) qck.1 := by
       rcases qvn with h | h
       · exact Or.inl ((qa M.σ _ _).mp h.symm)
       · exact Or.inr ((qa M.σ _ _).mp h.symm)
      exact (qa _ _ _).mpr ((M.zh d hne _ _).mpr (Or.inr ⟨h1, h2⟩))
     ·
      push Not at hx
      have h1 : M.σ.SameCycle d y ∨ M.σ.SameCycle (M.α d) y := by
       rcases (by tauto : x = d ∨ x = M.α d) with rfl | rfl
       · exact Or.inl hxy
       · exact Or.inr hxy
      have h2 : M.σ.SameCycle d qck.1 ∨ M.σ.SameCycle (M.α d) qck.1 := by
       rcases qvn with h | h
       · exact Or.inl ((qa M.σ _ _).mp h.symm)
       · exact Or.inr ((qa M.σ _ _).mp h.symm)
      exact (qa _ _ _).mpr ((M.zh d hne _ _).mpr (Or.inr ⟨h2, h1⟩))
     · rfl)
 have qkz : ∀ x : {x : D // x ≠ d ∧ x ≠ M.α d}, q (M.src x.1) = (M.qy d).src x := by
  intro x
  dsimp [q]
  split_ifs with h
  ·
   apply (qa _ _ _).mpr
   rw [M.zh d hne]
   right
   constructor
   ·
    rcases qvn with h' | h'
    · exact Or.inl ((qa M.σ _ _).mp h'.symm)
    · exact Or.inr ((qa M.σ _ _).mp h'.symm)
   ·
    rcases h with h' | h'
    · exact Or.inl ((qa M.σ _ _).mp h'.symm)
    · exact Or.inr ((qa M.σ _ _).mp h'.symm)
  ·
   change (if h : x.1 ≠ d ∧ x.1 ≠ M.α d then (M.qy d).src ⟨x.1, h⟩
    else (M.qy d).src qck) = (M.qy d).src x
   simp [x.2]
 have qrw : Function.Surjective q := by
  intro v
  induction v using Quotient.ind with
  | _ x => exact ⟨M.src x.1, qkz x⟩
 have q3h : ∀ u v : M.Vert,
   q u = q v ↔ u = v ∨ (u = M.src d ∧ v = M.dst d) ∨ (u = M.dst d ∧ v = M.src d) := by
  intro u v
  induction u using Quotient.ind with
  | _ x =>
   induction v using Quotient.ind with
   | _ y =>
    change q (M.src x) = q (M.src y) ↔
     M.src x = M.src y ∨ (M.src x = M.src d ∧ M.src y = M.dst d) ∨ (M.src x = M.dst d ∧ M.src y = M.src d)
    have qjb : ∀ z : D, M.src z = M.src d ∨ M.src z = M.dst d →
      q (M.src z) = (M.qy d).src qck := fun z hz => by simp [q, hz]
    by_cases hx : M.src x = M.src d ∨ M.src x = M.dst d
    ·
     by_cases hy : M.src y = M.src d ∨ M.src y = M.dst d
     ·
      rw [qjb x hx, qjb y hy]
      constructor
      ·
       intro _; rcases hx with h1 | h1 <;> rcases hy with h2 | h2
       · exact Or.inl (h1.trans h2.symm)
       · exact Or.inr (Or.inl ⟨h1, h2⟩)
       · exact Or.inr (Or.inr ⟨h1, h2⟩)
       · exact Or.inl (h1.trans h2.symm)
      · intro _; rfl
     ·
      push Not at hy
      have qvo : y ≠ d ∧ y ≠ M.α d :=
       ⟨fun h => hy.1 (by subst h; rfl), fun h => hy.2 (by subst h; rfl)⟩
      rw [qjb x hx, qkz ⟨y, qvo⟩]
      constructor
      ·
       intro heq
       have hsc := (M.zh d hne qck ⟨y, qvo⟩).mp
        ((qa _ _ _).mp heq)
       rcases hsc with h1 | ⟨_, h2 | h2⟩
       ·
        rcases qvn with h' | h'
        · exact (hy.1 ((qa M.σ _ _).mpr h1.symm |>.trans h')).elim
        · exact (hy.2 ((qa M.σ _ _).mpr h1.symm |>.trans h')).elim
       · exact (hy.1 ((qa M.σ _ _).mpr h2.symm)).elim
       · exact (hy.2 ((qa M.σ _ _).mpr h2.symm)).elim
      ·
       rintro (h | ⟨_, h2⟩ | ⟨_, h2⟩)
       ·
        rcases hx with h1 | h1
        · exact (hy.1 (h.symm.trans h1)).elim
        · exact (hy.2 (h.symm.trans h1)).elim
       · exact (hy.2 h2).elim
       · exact (hy.1 h2).elim
    ·
     push Not at hx
     have qiw : x ≠ d ∧ x ≠ M.α d :=
      ⟨fun h => hx.1 (by subst h; rfl), fun h => hx.2 (by subst h; rfl)⟩
     by_cases hy : M.src y = M.src d ∨ M.src y = M.dst d
     ·
      rw [qkz ⟨x, qiw⟩, qjb y hy]
      constructor
      ·
       intro heq
       have hsc := (M.zh d hne ⟨x, qiw⟩ qck).mp
        ((qa _ _ _).mp heq)
       rcases hsc with h1 | ⟨h2 | h2, _⟩
       ·
        rcases qvn with h' | h'
        · exact (hx.1 ((qa M.σ _ _).mpr h1 |>.trans h')).elim
        · exact (hx.2 ((qa M.σ _ _).mpr h1 |>.trans h')).elim
       · exact (hx.1 ((qa M.σ _ _).mpr h2.symm)).elim
       · exact (hx.2 ((qa M.σ _ _).mpr h2.symm)).elim
      ·
       rintro (h | ⟨h1, _⟩ | ⟨h1, _⟩)
       ·
        rcases hy with h2 | h2
        · exact (hx.1 (h.trans h2)).elim
        · exact (hx.2 (h.trans h2)).elim
       · exact (hx.1 h1).elim
       · exact (hx.2 h1).elim
     ·
      push Not at hy
      have qvo : y ≠ d ∧ y ≠ M.α d :=
       ⟨fun h => hy.1 (by subst h; rfl), fun h => hy.2 (by subst h; rfl)⟩
      rw [qkz ⟨x, qiw⟩, qkz ⟨y, qvo⟩]
      constructor
      ·
       intro heq
       have hsc := (M.zh d hne ⟨x, qiw⟩ ⟨y, qvo⟩).mp
        ((qa _ _ _).mp heq)
       rcases hsc with h1 | ⟨h2 | h2, _⟩
       · exact Or.inl ((qa M.σ _ _).mpr h1)
       · exact (hx.1 ((qa M.σ _ _).mpr h2.symm)).elim
       · exact (hx.2 ((qa M.σ _ _).mpr h2.symm)).elim
      ·
       rintro (h | ⟨h1, _⟩ | ⟨h1, _⟩)
       ·
        exact (qa _ _ _).mpr ((M.zh d hne _ _).mpr
         (Or.inl ((qa M.σ _ _).mp h)))
       · exact (hx.1 h1).elim
       · exact (hx.2 h1).elim
 have qcs : (M.qy d).z4 := by
  have : Nonempty (M.qy d).Vert := ⟨(M.qy d).src qck⟩
  refine ⟨⟨qck⟩, ⟨?_⟩⟩
  intro u' v'
  obtain ⟨u, rfl⟩ := qrw u'
  obtain ⟨v, rfl⟩ := qrw v'
  obtain ⟨w⟩ := qam.2 u v
  induction w with
  | nil => exact .rfl
  | @cons a b _ hadj _ ih =>
   have hab : (M.qy d).graph.Reachable (q a) (q b) := by
    by_cases hqa : q a = q b
    · rw [hqa]
    ·
     rcases hadj with ⟨_, x, hxa, hxb⟩
     have qiw : x ≠ d ∧ x ≠ M.α d := by
      constructor
      · rintro rfl; exact hqa ((q3h a b).mpr (Or.inr (Or.inl ⟨hxa.symm, hxb.symm⟩)))
      ·
       rintro rfl; exact hqa ((q3h a b).mpr (Or.inr (Or.inr ⟨by simpa [dst] using hxa.symm,
        by simpa [dst, M.α_sq] using hxb.symm⟩)))
     have ha' : (M.qy d).src ⟨x, qiw⟩ = q a := (qkz ⟨x, qiw⟩).symm.trans (congrArg q hxa)
     have hb' : (M.qy d).dst ⟨x, qiw⟩ = q b := by
      have hα : (M.qy d).α ⟨x, qiw⟩ = ⟨M.α x,
        ⟨fun h => qiw.2 (M.α.injective (h.trans (M.α_sq d).symm)),
        fun h => qiw.1 (M.α.injective h)⟩⟩ := rfl
      change (M.qy d).src ((M.qy d).α ⟨x, qiw⟩) = q b
      rw [hα, ← qkz]
      exact congrArg q hxb
     exact SimpleGraph.Adj.reachable ⟨hqa, ⟨x, qiw⟩, ha', hb'⟩
   exact hab.trans ih
 exact ⟨qcs, hV, hF, hE, q, qrw, qkz, q3h⟩
theorem qk0 (qam : M.z4) : M.V + M.F ≤ M.E + 2 := by
 generalize hn : M.V = n
 induction n using Nat.strong_induction_on generalizing D with
 | h n ih =>
  by_cases hn1 : n ≤ 1
  ·
   have h1 : 2 * M.F ≤ 2 * M.V + (Finset.univ.filter fun d => M.α d ≠ d).card :=
    qe6 M.σ M.α M.α_sq
   have zbf : (Finset.univ.filter fun d => M.α d ≠ d).card = Fintype.card D := by
    rw [Finset.filter_true_of_mem (fun d _ => M.α_ne d), Finset.card_univ]
   have h2E := M.qad
   rw [zbf] at h1
   omega
  ·
   have h2V : 2 ≤ M.V := by omega
   obtain ⟨qk⟩ := qam.1
   have qlu : ∃ v : M.Vert, v ≠ M.src qk := by
    by_contra hall
    push Not at hall
    have hle1 : M.V ≤ 1 := by
     dsimp [V, qp]
     have : Fintype.card M.Vert ≤ Fintype.card ({M.src qk} : Set M.Vert) :=
      Fintype.card_le_of_injective (fun v => ⟨v, hall v⟩) (fun a b h => congrArg Subtype.val h)
     simpa using this
    omega
   obtain ⟨v, hv⟩ := qlu
   obtain ⟨w⟩ := qam.2 (M.src qk) v
   have q3i : ∃ d : D, M.src d ≠ M.dst d := by
    cases w with
    | nil => exact (hv rfl).elim
    | @cons _ b _ hadj _ =>
     rcases hadj with ⟨hne, d, h1, h2⟩
     exact ⟨d, by rw [h1, h2]; exact hne⟩
   obtain ⟨d, hne⟩ := q3i
   have h2E := M.qad
   have q7a : 2 ≤ Fintype.card D := by
    have : ({d, M.α d} : Finset D).card = 2 := by
     rw [Finset.card_insert_of_notMem (by simp [(M.α_ne d).symm]), Finset.card_singleton]
    rw [← this]; exact Finset.card_le_univ _
   by_cases qtf : 4 ≤ Fintype.card D
   ·
    obtain ⟨qcs, hV', hF', hE', _⟩ := M.qdl d qam hne qtf
    have hih := ih (M.qy d).V (by omega) (M.qy d) qcs rfl
    omega
   ·
    have qky : Fintype.card D = 2 := by omega
    have hE1 : M.E = 1 := by omega
    have q3j : ∀ x : D, x = d ∨ x = M.α d := by
     intro x
     by_contra hx
     push Not at hx
     have h3 : ({d, M.α d, x} : Finset D).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hx.2.symm]
      · simp [(M.α_ne d).symm, hx.1.symm]
     have := Finset.card_le_univ ({d, M.α d, x} : Finset D)
     omega
    have zbg : M.σ d = d := by
     rcases q3j (M.σ d) with h | h
     · exact h
     · exact (hne ((M.src_σ d).symm.trans (congrArg M.src h))).elim
    have qvp : M.σ (M.α d) = M.α d := by
     rcases q3j (M.σ (M.α d)) with h | h
     · exact (hne ((congrArg M.src h).symm.trans (M.src_σ (M.α d)))).elim
     · exact h
    have qze : M.φ d = M.α d := by simp [φ, qvp]
    have hF1 : M.F ≤ 1 := by
     have zbh : ∀ f : M.Face, f = M.face d := by
      intro f
      induction f using Quotient.ind with
      | _ x =>
       rcases q3j x with rfl | rfl
       · rfl
       · rw [← qze]; exact M.face_φ d
     have : Fintype.card M.Face ≤ Fintype.card ({M.face d} : Set M.Face) :=
      Fintype.card_le_of_injective (fun f => ⟨f, zbh f⟩) (fun a b h => congrArg Subtype.val h)
     rw [F, qd]; simpa using this
    have hV2 : M.V ≤ 2 := by
     rw [V, qd]
     have : Fintype.card M.Vert ≤ Fintype.card D :=
      Fintype.card_le_of_surjective M.src (fun v => by induction v using Quotient.ind with | _ x => exact ⟨x, rfl⟩)
     dsimp only [Vert] at this
     omega
    omega
def qw (d : D) : DartMap {x : D // x ≠ d ∧ x ≠ M.α d} where
 α :=
  {
   toFun := fun x => ⟨M.α x.1,
    ⟨fun h => x.2.2 (M.α.injective (h.trans (M.α_sq d).symm)),
    fun h => x.2.1 (M.α.injective h)⟩⟩
   invFun := fun x => ⟨M.α x.1,
    ⟨fun h => x.2.2 (M.α.injective (h.trans (M.α_sq d).symm)),
    fun h => x.2.1 (M.α.injective h)⟩⟩
   left_inv := fun x => Subtype.ext (M.α_sq x.1)
   right_inv := fun x => Subtype.ext (M.α_sq x.1) }
 σ := qac M.σ d (M.α d) (M.α_ne d)
 α_sq := fun x => Subtype.ext (M.α_sq x.1)
 α_ne := fun x h => M.α_ne x.1 (congrArg Subtype.val h)
lemma qfu (d : D) : (M.qw d).E + 1 = M.E := by
 have h1 := M.qad
 have h2 := (M.qw d).qad
 have h3 := M.qcl d
 omega
omit [Fintype D] in
lemma qcy (d : D) :
  (M.qw d).φ = qac (M.φ * Equiv.swap d (M.α d)) d (M.α d) (M.α_ne d) := by
 ext ⟨x, hxd, hxαd⟩
 have q7b : (M.φ * Equiv.swap d (M.α d)) x = M.σ (M.α x) := by
  simp [φ, Equiv.swap_apply_of_ne_of_ne hxd hxαd]
 have qp5 : (M.φ * Equiv.swap d (M.α d)) d = M.σ d := by simp [φ, M.α_sq]
 have qzf : (M.φ * Equiv.swap d (M.α d)) (M.α d) = M.σ (M.α d) := by simp [φ]
 change ((qac M.σ d (M.α d) (M.α_ne d)) ((M.qw d).α ⟨x, hxd, hxαd⟩)).1 =
  (qac (M.φ * Equiv.swap d (M.α d)) d (M.α d) (M.α_ne d) ⟨x, hxd, hxαd⟩).1
 rw [z7, z7]
 simp only [q7b, qp5, qzf]
 rfl
lemma qa5 (d : D) (a b : {x : D // x ≠ d ∧ x ≠ M.α d}) :
  (M.qw d).σ.SameCycle a b ↔ M.σ.SameCycle a.1 b.1 :=
 qee M.σ d (M.α d) (M.α_ne d) a b
lemma qcp (d : D) (hg0 : M.qj)
  (hkeep : M.src d = M.dst d ∨ ∃ e : D, e ≠ d ∧ e ≠ M.α d ∧ M.src e = M.src d ∧ M.dst e = M.dst d)
  (hV2 : 2 ≤ M.V) :
  (M.qw d).qj ∧
  ∃ (ι : (M.qw d).Vert ≃ M.Vert),
   (∀ x : {x : D // x ≠ d ∧ x ≠ M.α d}, ι ((M.qw d).src x) = M.src x.1) ∧
   (∀ u v : (M.qw d).Vert, (M.qw d).graph.Adj u v ↔ M.graph.Adj (ι u) (ι v)) := by
 have hE := M.qfu d
 have qnj : ∀ u : M.Vert, ∃ x : {x : D // x ≠ d ∧ x ≠ M.α d}, M.src x.1 = u := by
  intro u
  induction u using Quotient.ind with
  | _ y =>
   by_cases hy : y ≠ d ∧ y ≠ M.α d
   · exact ⟨⟨y, hy⟩, rfl⟩
   ·
    rcases hkeep with qlb | ⟨e, hed, qrx, hes, het⟩
    ·
     have hex : ∃ v : M.Vert, v ≠ M.src d := by
      by_contra hall; push Not at hall
      have : M.V ≤ 1 := by
       dsimp [V, qp]
       have hle := Fintype.card_le_of_injective
        (fun v : M.Vert => (⟨v, hall v⟩ : ({M.src d} : Set M.Vert)))
        (fun a b h => congrArg Subtype.val h)
       simpa using hle
      omega
     obtain ⟨v, hv⟩ := hex
     obtain ⟨w⟩ := hg0.1.2 (M.src d) v
     have zbi : ∃ e : D, M.src e = M.src d ∧ M.dst e ≠ M.src d := by
      cases w with
      | nil => exact (hv rfl).elim
      | @cons _ b _ hadj _ =>
       rcases hadj with ⟨hne, e, he1, he2⟩
       exact ⟨e, he1, he2.symm ▸ hne.symm⟩
     obtain ⟨e, hes, het⟩ := zbi
     have hed : e ≠ d := fun h => het (by subst h; exact qlb.symm)
     have qrx : e ≠ M.α d := fun h => het (by subst h; simp [dst, M.α_sq])
     refine ⟨⟨e, hed, qrx⟩, ?_⟩
     rcases (by tauto : y = d ∨ y = M.α d) with rfl | rfl
     · exact hes
     · exact hes.trans qlb
    ·
     rcases (by tauto : y = d ∨ y = M.α d) with rfl | rfl
     · exact ⟨⟨e, hed, qrx⟩, hes⟩
     ·
      refine ⟨⟨M.α e, fun h => qrx (M.α.injective (h.trans (M.α_sq d).symm)),
       fun h => hed (M.α.injective h)⟩, het⟩
 let f : (M.qw d).Vert → M.Vert := fun u =>
  Quotient.liftOn u (fun x => M.src x.1) (fun a b hab =>
   (qa M.σ a.1 b.1).mpr ((M.qa5 d a b).mp hab))
 have qi9 : Function.Bijective f := by
  constructor
  ·
   intro u v h
   induction u using Quotient.ind with
   | _ a =>
    induction v using Quotient.ind with
    | _ b =>
     exact (qa _ a b).mpr
      ((M.qa5 d a b).mpr ((qa M.σ a.1 b.1).mp h))
  ·
   intro u
   obtain ⟨x, hx⟩ := qnj u
   exact ⟨(M.qw d).src x, hx⟩
 let ι : (M.qw d).Vert ≃ M.Vert := Equiv.ofBijective f qi9
 have qlv : ∀ x : {x : D // x ≠ d ∧ x ≠ M.α d}, ι ((M.qw d).src x) = M.src x.1 := fun _ => rfl
 have qgv : ∀ u v : (M.qw d).Vert, (M.qw d).graph.Adj u v ↔ M.graph.Adj (ι u) (ι v) := by
  intro u v
  constructor
  ·
   rintro ⟨hne, x, rfl, rfl⟩
   exact ⟨fun h => hne (ι.injective h), x.1, rfl, rfl⟩
  ·
   rintro ⟨hne, x, h1, h2⟩
   refine ⟨fun h => hne (congrArg ι h), ?_⟩
   by_cases hx : x ≠ d ∧ x ≠ M.α d
   ·
    refine ⟨⟨x, hx⟩, ι.injective (by simpa [qlv] using h1),
     ι.injective ?_⟩
    change M.src (M.α x) = ι v
    exact h2
   ·
    rcases hkeep with qlb | ⟨e, hed, qrx, hes, het⟩
    ·
     exfalso
     rcases (by tauto : x = d ∨ x = M.α d) with rfl | rfl
     · exact hne (h1.symm.trans (qlb.trans h2))
     ·
      have h2' : M.src d = ι v := by simpa [dst, M.α_sq] using h2
      exact hne (h1.symm.trans (qlb.symm.trans h2'))
    ·
     rcases (by tauto : x = d ∨ x = M.α d) with rfl | rfl
     ·
      refine ⟨⟨e, hed, qrx⟩, ι.injective (by simpa [qlv] using hes.trans h1),
       ι.injective ?_⟩
      change M.src (M.α e) = ι v
      exact het.trans h2
     ·
      refine ⟨⟨M.α e, fun h => qrx (M.α.injective (h.trans (M.α_sq d).symm)),
       fun h => hed (M.α.injective h)⟩, ?_, ?_⟩
      · exact ι.injective (by change M.src (M.α e) = ι u; exact het.trans h1)
      ·
       apply ι.injective
       change M.src (M.α (M.α e)) = ι v
       rw [M.α_sq]
       exact hes.trans (by simpa [dst, M.α_sq] using h2)
 have qzd : (M.qw d).V = M.V := by
  dsimp only [V]; rw [qd, qd]; exact Fintype.card_congr ι
 have zbj : Nonempty {x : D // x ≠ d ∧ x ≠ M.α d} := by
  obtain ⟨qk⟩ := hg0.1.1
  obtain ⟨x, _⟩ := qnj (M.src qk)
  exact ⟨x⟩
 have qcs : (M.qw d).z4 := by
  refine ⟨zbj, ?_⟩
  let iso : (M.qw d).graph ≃g M.graph := ⟨ι, fun {a b} => (qgv a b).symm⟩
  exact iso.connected_iff.mpr hg0.1.2
 have hle2 := (M.qw d).qk0 qcs
 let qgg := M.φ * Equiv.swap d (M.α d)
 have qry : M.σ d ≠ d := by
  intro h
  obtain ⟨⟨x, hxd, _⟩, hx⟩ := qnj (M.src d)
  exact hxd (zg M.σ h ((qa M.σ d x).mp hx.symm))
 have qlw : M.σ (M.α d) ≠ M.α d := by
  intro h
  obtain ⟨⟨x, _, hxαd⟩, hx⟩ := qnj (M.dst d)
  exact hxαd (zg M.σ h ((qa M.σ (M.α d) x).mp hx.symm))
 have qp5 : qgg d ≠ d := by simpa [qgg, φ, M.α_sq] using qry
 have qja : q9 qgg d ⟨M.α d, M.α_ne d⟩ ≠ ⟨M.α d, M.α_ne d⟩ := by
  intro h
  have hval := congrArg Subtype.val h
  rw [qbi] at hval
  split_ifs at hval with hif
  ·
   have h1 : M.σ (M.α d) = d := by simpa [qgg, φ] using hif
   have h2 : M.σ d = M.α d := by simpa [qgg, φ, M.α_sq] using hval
   obtain ⟨⟨x, hxd, hxαd⟩, hx⟩ := qnj (M.src d)
   obtain ⟨k, hk⟩ := (qb M.σ d x).mp ((qa M.σ d x).mp hx.symm)
   have zbk : ∀ n : ℕ, (M.σ ^ n) d = d ∨ (M.σ ^ n) d = M.α d := by
    intro n; induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
     rw [pow_succ', Equiv.Perm.mul_apply]
     rcases ih with h' | h'
     · rw [h', h2]; exact Or.inr rfl
     · rw [h', h1]; exact Or.inl rfl
   rcases zbk k with h' | h'
   · exact hxd (hk.symm.trans h')
   · exact hxαd (hk.symm.trans h')
  · exact qlw (by simpa [qgg, φ] using hval)
 have qhm : (M.qw d).F = qp qgg := by
  change qp (M.qw d).φ = qp qgg
  rw [M.qcy d]
  exact qa4 qgg d (M.α d) (M.α_ne d) qp5 qja
 have q7c : (M.qw d).F + 1 = M.F := by
  have qvq := hg0.2
  dsimp only [qgg] at qhm
  dsimp only [F] at qhm qvq hle2 ⊢
  by_cases qbz : M.φ.SameCycle d (M.α d)
  ·
   have hinc := zi M.φ (M.α_ne d).symm qbz
   omega
  ·
   have hdec := qx M.φ qbz
   omega
 have hg0' : (M.qw d).qj := by
  refine ⟨qcs, ?_⟩
  have := hg0.2
  omega
 exact ⟨hg0', ι, qlv, qgv⟩
def q0 (d : D) : DartMap (Option (Option D)) where
 α :=
  {
   toFun
    | none => some none
    | some none => none
    | some (some x) => some (some (M.α x))
   invFun
    | none => some none
    | some none => none
    | some (some x) => some (some (M.α x))
   left_inv o := by rcases o with _ | (_ | x) <;> simp [M.α_sq]
   right_inv o := by rcases o with _ | (_ | x) <;> simp [M.α_sq] }
 σ := qao (qc M.σ d)
 α_sq o := by rcases o with _ | (_ | x) <;> simp [M.α_sq]
 α_ne o := by
  rcases o with _ | (_ | x)
  · simp
  · simp
  · simp [M.α_ne x]
def qg (qe qq : D) : DartMap (Option (Option D)) where
 α :=
  {
   toFun
    | none => some none
    | some none => none
    | some (some x) => some (some (M.α x))
   invFun
    | none => some none
    | some none => none
    | some (some x) => some (some (M.α x))
   left_inv o := by rcases o with _ | (_ | x) <;> simp [M.α_sq]
   right_inv o := by rcases o with _ | (_ | x) <;> simp [M.α_sq] }
 σ := qc (qc M.σ qe) (some qq)
 α_sq o := by rcases o with _ | (_ | x) <;> simp [M.α_sq]
 α_ne o := by
  rcases o with _ | (_ | x)
  · simp
  · simp
  · simp [M.α_ne x]
end
end DartMap
namespace DartMap
noncomputable section
open scoped Classical
variable {D : Type} [Fintype D] (M : DartMap D)
def qr (f : M.Face) : ℕ :=
 (Finset.univ.filter fun d : D => M.face d = f).card
lemma qe9 (f : M.Face) : 0 < M.qr f := by
 induction f using Quotient.ind with
 | _ d =>
  exact Finset.card_pos.mpr ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ d, rfl⟩⟩
lemma q5 (d : D) :
  (M.φ ^ M.qr (M.face d)) d = d ∧
  ∀ k, 0 < k → k < M.qr (M.face d) → (M.φ ^ k) d ≠ d := by
 obtain ⟨m, hm0, hmd, hmin⟩ := zk M.φ (Equiv.Perm.SameCycle.refl M.φ d)
 let s : Finset D := Finset.univ.filter fun x : D => M.face x = M.face d
 let g : Fin m → s := fun j => ⟨(M.φ ^ j.val) d, Finset.mem_filter.mpr
  ⟨Finset.mem_univ _, q6 M.φ j.val d⟩⟩
 have hg : Function.Bijective g := by
  constructor
  ·
   intro a b hab
   have hval : (M.φ ^ a.val) d = (M.φ ^ b.val) d := congrArg Subtype.val hab
   by_contra hne
   rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
   ·
    have qhn : (M.φ ^ (b.val - a.val)) d = d := by
     apply (M.φ ^ a.val).injective
     rw [← Equiv.Perm.mul_apply, ← pow_add, show a.val + (b.val - a.val) = b.val by omega]
     exact hval.symm
    exact (hmin (b.val - a.val) (by omega) (by omega)).1 qhn
   ·
    have qhn : (M.φ ^ (a.val - b.val)) d = d := by
     apply (M.φ ^ b.val).injective
     rw [← Equiv.Perm.mul_apply, ← pow_add, show b.val + (a.val - b.val) = a.val by omega]
     exact hval
    exact (hmin (a.val - b.val) (by omega) (by omega)).1 qhn
  ·
   rintro ⟨x, hx⟩
   have qbz : M.φ.SameCycle d x := ((qa M.φ x d).mp (Finset.mem_filter.mp hx).2).symm
   obtain ⟨k, _, hk⟩ := q2 M.φ qbz
   have hmul : ∀ q : ℕ, (M.φ ^ (m * q)) d = d := by
    intro q; induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hmd, ih]
   have hmod : (M.φ ^ (k % m)) d = x := by
    rw [← hk]
    conv_rhs => rw [← Nat.div_add_mod k m, add_comm, pow_add, Equiv.Perm.mul_apply, hmul]
   exact ⟨⟨k % m, Nat.mod_lt k hm0⟩, Subtype.ext hmod⟩
 have qdu : m = M.qr (M.face d) := by
  have := Fintype.card_of_bijective hg
  rw [Fintype.card_coe] at this
  simpa [s, qr] using this
 rw [← qdu]
 exact ⟨hmd, fun k hk0 hkm => (hmin k hk0 hkm).1⟩
lemma qbj (d : D) {i j : ℕ}
  (hi : i < M.qr (M.face d)) (hj : j < M.qr (M.face d)) :
  (M.φ ^ i) d = (M.φ ^ j) d ↔ i = j := by
 constructor
 ·
  intro heq
  have hmin := (M.q5 d).2
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  ·
   have qhn : (M.φ ^ (j - i)) d = d := by
    apply (M.φ ^ i).injective
    rw [← Equiv.Perm.mul_apply, ← pow_add, show i + (j - i) = j by omega]
    exact heq.symm
   exact hmin (j - i) (by omega) (by omega) qhn
  ·
   have qhn : (M.φ ^ (i - j)) d = d := by
    apply (M.φ ^ j).injective
    rw [← Equiv.Perm.mul_apply, ← pow_add, show j + (i - j) = i by omega]
    exact heq
   exact hmin (i - j) (by omega) (by omega) qhn
 · rintro rfl; rfl
omit [Fintype D] in
lemma src_φ (d : D) : M.src (M.φ d) = M.dst d := by
 change M.src (M.σ (M.α d)) = M.src (M.α d)
 exact M.src_σ (M.α d)
lemma qb0 (qam : M.z4) (zl : M.zf) (hV3 : 3 ≤ M.V)
  (f : M.Face) : 3 ≤ M.qr f := by
 induction f using Quotient.ind with
 | _ d =>
  change 3 ≤ M.qr (M.face d)
  have hpos := M.qe9 (M.face d)
  obtain ⟨hper, hmin⟩ := M.q5 d
  by_contra hlt
  have h12 : M.qr (M.face d) = 1 ∨ M.qr (M.face d) = 2 := by omega
  rcases h12 with h1 | h2
  ·
   rw [h1, pow_one] at hper
   have : M.src d = M.dst d := by rw [← M.src_φ d, hper]
   exact zl.1 d this
  ·
   rw [h2, pow_two, Equiv.Perm.mul_apply] at hper
   let d' := M.φ d
   have hs1 : M.src d' = M.dst d := M.src_φ d
   have hs2 : M.dst d' = M.src d := by
    rw [← M.src_φ d']; exact congrArg M.src hper
   have q14 : d' = M.α d :=
    zl.2 d' (M.α d) hs1 (by simpa [dst, M.α_sq] using hs2)
   have zbl : M.σ (M.α d) = M.α d := q14
   have hσd : M.σ d = d := by
    have : M.φ (M.α d) = d := q14 ▸ hper
    simpa [φ, M.α_sq] using this
   have qkf : ∀ {a b : M.Vert}, M.graph.Walk a b →
     (a = M.src d ∨ a = M.dst d) → (b = M.src d ∨ b = M.dst d) := by
    intro a b w
    induction w with
    | nil => exact id
    | @cons u z _ hadj _ ih =>
     intro hu; apply ih
     rcases hadj with ⟨_, e, heu, hez⟩
     rcases hu with rfl | rfl
     ·
      have hed : e = d := zg M.σ hσd ((qa M.σ d e).mp heu.symm)
      subst hed; exact Or.inr hez.symm
     ·
      have hed : e = M.α d := zg M.σ zbl ((qa M.σ (M.α d) e).mp heu.symm)
      subst hed; exact Or.inl (by simpa [dst, M.α_sq] using hez.symm)
   have hall : ∀ v : M.Vert, v = M.src d ∨ v = M.dst d := by
    intro v; obtain ⟨w⟩ := qam.2 (M.src d) v; exact qkf w (Or.inl rfl)
   have hV2 : M.V ≤ 2 := by
    rw [V, qd]
    have hsub : (Finset.univ : Finset M.Vert) ⊆ ({M.src d, M.dst d} : Finset M.Vert) := by
     intro v _; simp [hall v]
    have hle := Finset.card_le_card hsub
    have hle2 : ({M.src d, M.dst d} : Finset M.Vert).card ≤ 2 := Finset.card_le_two
    simpa [Vert] using hle.trans hle2
   omega
lemma qc2 (hg0 : M.qj) (zl : M.zf)
  (hV3 : 3 ≤ M.V) (hle : ∀ f : M.Face, M.qr f ≤ 3) : M.q8 := by
 refine ⟨hg0, zl, fun d => ?_⟩
 have hge := M.qb0 hg0.1 zl hV3 (M.face d)
 have hle' := hle (M.face d)
 have heq : M.qr (M.face d) = 3 := by omega
 simpa [heq] using (M.q5 d).1
lemma qn {A : Type} [Fintype A] (π : Equiv.Perm A) (t a b : A) :
  (qc π t).SameCycle (some a) (some b) ↔ π.SameCycle a b := by
 have h1 := z3 (qc π t) none
  ⟨some a, Option.some_ne_none a⟩ ⟨some b, Option.some_ne_none b⟩
 rw [← h1]
 let e : {o : Option A // o ≠ none} ≃ A :=
  {
   toFun := fun o => o.1.get (Option.isSome_iff_ne_none.mpr o.2)
   invFun := fun d => ⟨some d, Option.some_ne_none d⟩
   left_inv := fun o => by cases h : o.1 with
    | none => exact (o.2 h).elim
    | some d => apply Subtype.ext; simp [h]
   right_inv := fun _ => rfl }
 have zbm : ∀ u : {o : Option A // o ≠ none},
   e (q9 (qc π t) none u) = π (e u) := by
  rintro ⟨o, ho⟩
  cases o with
  | none => exact (ho rfl).elim
  | some x => by_cases h : π x = t <;> simp [e, q9, qc, h]
 have hpow : ∀ (n : ℕ) (u : {o : Option A // o ≠ none}),
   e (((q9 (qc π t) none) ^ n) u) = (π ^ n) (e u) := by
  intro n; induction n with
  | zero => intro u; rfl
  | succ n ih => intro u; rw [pow_succ', Equiv.Perm.mul_apply, zbm, ih, ← Equiv.Perm.mul_apply, ← pow_succ']
 rw [qb, qb]
 constructor
 · rintro ⟨k, hk⟩; exact ⟨k, by simpa [e] using (hpow k ⟨some a, Option.some_ne_none a⟩).symm.trans (congrArg e hk)⟩
 ·
  rintro ⟨k, hk⟩
  refine ⟨k, e.injective ?_⟩
  rw [hpow]; exact hk
lemma q1 {A : Type} (π : Equiv.Perm A) (t : A) :
  (qc π t).SameCycle none (some t) :=
 ⟨1, by simp [qc]⟩
lemma qaf {A : Type} [Fintype A] (π : Equiv.Perm A) (a b : A) :
  (qao π).SameCycle (some a) (some b) ↔ π.SameCycle a b := by
 have hpow : ∀ (n : ℕ) (x : A), ((qao π) ^ n) (some x) = some ((π ^ n) x) := by
  intro n; induction n with
  | zero => intro x; rfl
  | succ n ih =>
   intro x
   rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
   rfl
 rw [qb, qb]
 constructor
 · rintro ⟨k, hk⟩; rw [hpow] at hk; exact ⟨k, Option.some.inj hk⟩
 · rintro ⟨k, hk⟩; exact ⟨k, by rw [hpow, hk]⟩
lemma qdm {A : Type} [Fintype A] (π : Equiv.Perm A) (a : A) :
  ¬ (qao π).SameCycle none (some a) := by
 intro h
 have := zg (qao π) rfl h
 cases this
omit [Fintype D] in
lemma qdx (d : D) :
  (M.q0 d).φ = qc (qc M.φ d) (some d) := by
 apply Equiv.ext; intro o
 rcases o with _ | (_ | x)
 · simp [φ, q0, qc, qao]
 · simp [φ, q0, qc, qao]
 ·
  change (qao (qc M.σ d)) (some (some (M.α x))) = _
  dsimp only [qao, qc]
  by_cases h : M.σ (M.α x) = d
  ·
   have hφ : M.φ x = d := h
   simp [h, hφ]
  ·
   have hφ : M.φ x ≠ d := h
   simp [h, hφ]; rfl
lemma qvr (d : D) : (M.q0 d).E = M.E + 1 := by
 have h1 := M.qad
 have h2 := (M.q0 d).qad
 have qdu : Fintype.card (Option (Option D)) = Fintype.card D + 2 := by simp
 omega
lemma qjc (d : D) : (M.q0 d).V = M.V + 1 := by
 change qp (qao (qc M.σ d)) = qp M.σ + 1
 rw [qiv, zc]
lemma qvs (d : D) : (M.q0 d).F = M.F := by
 change qp (M.q0 d).φ = qp M.φ
 rw [M.qdx d, zc, zc]
lemma qb7 (d : D) (hg0 : M.qj) (zl : M.zf) :
  (M.q0 d).qj ∧
  (M.q0 d).zf ∧
  ∃ (ιV : M.Vert ↪ (M.q0 d).Vert) (ιF : M.Face ≃ (M.q0 d).Face),
   (∀ x : D, ιV (M.src x) = (M.q0 d).src (some (some x))) ∧
   (∀ u : M.Vert, ιV u ≠ (M.q0 d).src none) ∧
   (∀ u v : M.Vert, M.graph.Adj u v → (M.q0 d).graph.Adj (ιV u) (ιV v)) ∧
   (∀ u : M.Vert, (M.q0 d).graph.Adj ((M.q0 d).src none) (ιV u) ↔ u = M.src d) ∧
   (∀ x : D, ιF (M.face x) = (M.q0 d).face (some (some x))) ∧
   ((M.q0 d).face none = ιF (M.face d)) ∧
   ((M.q0 d).φ none = some (some d)) ∧
   (∀ f : M.Face, f ≠ M.face d → (M.q0 d).qr (ιF f) = M.qr f) ∧
   ((M.q0 d).qr (ιF (M.face d)) = M.qr (M.face d) + 2) := by
 have qfv : ∀ a b : D, (M.q0 d).σ.SameCycle (some (some a)) (some (some b)) ↔ M.σ.SameCycle a b := by
  intro a b
  change (qao (qc M.σ d)).SameCycle (some (some a)) (some (some b)) ↔ _
  rw [qaf, qn]
 have qb8 : (M.q0 d).src (some none) = (M.q0 d).src (some (some d)) := by
  apply (qa _ _ _).mpr
  change (qao (qc M.σ d)).SameCycle (some none) (some (some d))
  rw [qaf]
  exact q1 M.σ d
 have qex : ∀ o : Option D, (M.q0 d).src none ≠ (M.q0 d).src (some o) := by
  intro o h
  have hsc := (qa _ _ _).mp h
  exact qdm (qc M.σ d) o hsc
 let ιV : M.Vert ↪ (M.q0 d).Vert :=
  {
   toFun := fun u => Quotient.liftOn u (fun x => (M.q0 d).src (some (some x)))
    (fun a b hab => (qa _ _ _).mpr ((qfv a b).mpr hab))
   inj' := fun u v h => by
    induction u using Quotient.ind with
    | _ a =>
     induction v using Quotient.ind with
     | _ b => exact (qa M.σ a b).mpr ((qfv a b).mp ((qa _ _ _).mp h)) }
 have qea : ∀ x : D, ιV (M.src x) = (M.q0 d).src (some (some x)) := fun _ => rfl
 have qp6 : ∀ u : M.Vert, ιV u ≠ (M.q0 d).src none := by
  intro u; induction u using Quotient.ind with | _ x => exact (qex (some x)).symm
 have qjd : ∀ u v : M.Vert, M.graph.Adj u v → (M.q0 d).graph.Adj (ιV u) (ιV v) := by
  rintro u v ⟨hne, x, rfl, rfl⟩
  exact ⟨fun h => hne (ιV.injective h), some (some x), rfl, rfl⟩
 have q15 : ∀ u : M.Vert, (M.q0 d).graph.Adj ((M.q0 d).src none) (ιV u) ↔ u = M.src d := by
  intro u
  constructor
  ·
   rintro ⟨_, x, hx1, hx2⟩
   have hxn : x = none := zg (M.q0 d).σ rfl ((qa _ none x).mp hx1.symm)
   subst hxn
   have hdst : (M.q0 d).dst none = ιV (M.src d) := by
    change (M.q0 d).src (some none) = (M.q0 d).src (some (some d))
    exact qb8
   exact (ιV.injective (hdst.symm.trans hx2)).symm
  ·
   rintro rfl
   exact ⟨(qp6 (M.src d)).symm, none, rfl, qb8⟩
 have qcs : (M.q0 d).z4 := by
  have : Nonempty (M.q0 d).Vert := ⟨(M.q0 d).src none⟩
  refine ⟨⟨none⟩, ⟨?_⟩⟩
  have qdn : ∀ v : (M.q0 d).Vert, v = (M.q0 d).src none ∨ ∃ u : M.Vert, v = ιV u := by
   intro v; induction v using Quotient.ind with
   | _ o =>
    rcases o with _ | (_ | x)
    · exact Or.inl rfl
    · exact Or.inr ⟨M.src d, qb8⟩
    · exact Or.inr ⟨M.src x, rfl⟩
  have qcf : ∀ v : (M.q0 d).Vert,
    (M.q0 d).graph.Reachable ((M.q0 d).src none) v := by
   intro v
   rcases qdn v with rfl | ⟨u, rfl⟩
   · exact .rfl
   ·
    have h1 : (M.q0 d).graph.Reachable ((M.q0 d).src none) (ιV (M.src d)) :=
     ((q15 (M.src d)).mpr rfl).reachable
    let f : M.graph →g (M.q0 d).graph := ⟨ιV, fun h => qjd _ _ h⟩
    exact h1.trans ((hg0.1.2 (M.src d) u).map f)
  intro a b
  exact (qcf a).symm.trans (qcf b)
 have hg0' : (M.q0 d).qj := by
  refine ⟨qcs, ?_⟩
  have hV := M.qjc d
  have hF := M.qvs d
  have hE := M.qvr d
  have := hg0.2
  omega
 have qgh : (M.q0 d).zf := by
  constructor
  ·
   intro o
   rcases o with _ | (_ | x)
   · exact qex none
   · exact (qex none).symm
   · intro h; exact zl.1 x (ιV.injective h)
  ·
   intro a b hs ht
   rcases a with _ | (_ | x) <;> rcases b with _ | (_ | y)
   · rfl
   · exact (qex none hs).elim
   · exact (qex (some y) hs).elim
   · exact ((qex none).symm hs).elim
   · rfl
   · exact (qex (some (M.α y)) ht).elim
   · exact ((qex (some x)).symm hs).elim
   · exact ((qex (some (M.α x))).symm ht).elim
   ·
    have hx : M.src x = M.src y := ιV.injective hs
    have hy : M.dst x = M.dst y := ιV.injective ht
    exact congrArg (some ∘ some) (zl.2 x y hx hy)
 have qtg : ∀ a b : D, (M.q0 d).φ.SameCycle (some (some a)) (some (some b)) ↔ M.φ.SameCycle a b := by
  intro a b
  rw [M.qdx d, qn, qn]
 have qvt : (M.q0 d).face none = (M.q0 d).face (some (some d)) := by
  apply (qa _ _ _).mpr
  rw [M.qdx d]
  exact q1 _ (some d)
 have qvu : (M.q0 d).face (some none) = (M.q0 d).face (some (some d)) := by
  have h1 : (M.q0 d).φ (some none) = none := by simp [M.qdx d, qc]
  rw [← qvt, ← h1]; exact ((M.q0 d).face_φ (some none)).symm
 let ιF : M.Face ≃ (M.q0 d).Face :=
  Equiv.ofBijective
   (fun f => Quotient.liftOn f (fun x => (M.q0 d).face (some (some x)))
    (fun a b hab => (qa _ _ _).mpr ((qtg a b).mpr hab)))
   ⟨fun f1 f2 h => by
    induction f1 using Quotient.ind with
    | _ a =>
     induction f2 using Quotient.ind with
     | _ b => exact (qa M.φ a b).mpr ((qtg a b).mp ((qa _ _ _).mp h)),
   fun f => by
    induction f using Quotient.ind with
    | _ o =>
     rcases o with _ | (_ | x)
     · exact ⟨M.face d, qvt.symm⟩
     · exact ⟨M.face d, qvu.symm⟩
     · exact ⟨M.face x, rfl⟩⟩
 have qlx : ∀ x : D, ιF (M.face x) = (M.q0 d).face (some (some x)) := fun _ => rfl
 have qrz : ∀ f : M.Face, f ≠ M.face d → (M.q0 d).qr (ιF f) = M.qr f := by
  intro f hf
  let s1 := Finset.univ.filter fun x : D => M.face x = f
  let s2 := Finset.univ.filter fun o : Option (Option D) => (M.q0 d).face o = ιF f
  have hbij : s2 = s1.image (fun x => some (some x)) := by
   ext o
   simp only [s1, s2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
   rcases o with _ | (_ | x)
   ·
    constructor
    · intro h; exact (hf (ιF.injective (h.symm.trans qvt))).elim
    · rintro ⟨_, _, h⟩; cases h
   ·
    constructor
    · intro h; exact (hf (ιF.injective (h.symm.trans qvu))).elim
    · rintro ⟨_, _, h⟩; cases h
   ·
    constructor
    · intro h; exact ⟨x, ιF.injective h, rfl⟩
    · rintro ⟨y, hy, h⟩; cases h; exact congrArg ιF hy
  dsimp only [qr]
  change s2.card = s1.card
  rw [hbij, Finset.card_image_of_injective _ (fun a b h => Option.some.inj (Option.some.inj h))]
 have qr0 : (M.q0 d).qr (ιF (M.face d)) = M.qr (M.face d) + 2 := by
  let s1 := Finset.univ.filter fun x : D => M.face x = M.face d
  let s2 := Finset.univ.filter fun o : Option (Option D) => (M.q0 d).face o = ιF (M.face d)
  have hbij : s2 = insert none (insert (some none) (s1.image (fun x => some (some x)))) := by
   ext o
   simp only [s1, s2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image]
   rcases o with _ | (_ | x)
   · simp [qvt, qlx]
   · simp [qvu, qlx]
   ·
    constructor
    · intro h; right; right; exact ⟨x, ιF.injective h, rfl⟩
    ·
     rintro (h | h | ⟨y, hy, h⟩)
     · cases h
     · cases h
     · cases h; exact congrArg ιF hy
  dsimp only [qr]
  change s2.card = s1.card + 2
  rw [hbij, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
   Finset.card_image_of_injective _ (fun a b h => Option.some.inj (Option.some.inj h))]
  · simp
  · simp
 refine ⟨hg0', qgh, ιV, ιF, qea, qp6, qjd, q15, qlx, qvt,
  by simp [M.qdx d, qc], qrz, qr0⟩
lemma qct (d : D) (j : ℕ) (hj : j < M.qr (M.face d)) :
  ((M.q0 d).φ ^ (j + 1)) none = some (some ((M.φ ^ j) d)) := by
 induction j with
 | zero => simp [M.qdx d, qc]
 | succ j ih =>
  rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), M.qdx d]
  have hmin := (M.q5 d).2
  have hne : M.φ ((M.φ ^ j) d) ≠ d := by
   rw [← Equiv.Perm.mul_apply, ← pow_succ']
   exact hmin (j + 1) (by omega) hj
  simp [qc, hne, pow_succ', Equiv.Perm.mul_apply]
omit [Fintype D] in
lemma qfa (qe qq : D) (hne : qe ≠ qq) :
  (M.qg qe qq).φ =
   qc (qc M.φ qe) (some qq) * Equiv.swap none (some none) := by
 apply Equiv.ext; intro o
 rcases o with _ | (_ | x)
 · simp [φ, qg, qc, hne]
 · simp [φ, qg, qc]
 ·
  change (qc (qc M.σ qe) (some qq)) (some (some (M.α x))) =
   (qc (qc M.φ qe) (some qq)) (some (some x))
  dsimp only [qc]
  by_cases h1 : M.σ (M.α x) = qe
  ·
   have hφ : M.φ x = qe := h1
   simp [h1, hφ]
  ·
   have hφ : M.φ x ≠ qe := h1
   by_cases h2 : M.σ (M.α x) = qq
   ·
    have hφ2 : M.φ x = qq := h2
    simp [h2, hφ2]
   ·
    have hφ2 : M.φ x ≠ qq := h2
    simp [h1, hφ, h2, hφ2]; rfl
lemma qnr (qe qq : D) : (M.qg qe qq).E = M.E + 1 := by
 have h1 := M.qad
 have h2 := (M.qg qe qq).qad
 have qdu : Fintype.card (Option (Option D)) = Fintype.card D + 2 := by simp
 omega
lemma qcm (qe qq : D) : (M.qg qe qq).V = M.V := by
 change qp (qc (qc M.σ qe) (some qq)) = qp M.σ
 rw [zc, zc]
lemma qns (qe qq : D) (hne : qe ≠ qq) (qho : M.face qe = M.face qq) :
  (M.qg qe qq).F = M.F + 1 := by
 change qp (M.qg qe qq).φ = qp M.φ + 1
 rw [M.qfa qe qq hne]
 let π := qc (qc M.φ qe) (some qq)
 have qbz : π.SameCycle none (some none) := by
  have h1 : π.SameCycle none (some (some qq)) := q1 _ (some qq)
  have h2 : π.SameCycle (some none) (some (some qe)) := by
   rw [qn]
   exact q1 M.φ qe
  have h12 : π.SameCycle (some (some qq)) (some (some qe)) := by
   rw [qn, qn]
   exact ((qa M.φ qe qq).mp qho).symm
  exact (h1.trans h12).trans h2.symm
 have hinc := zi π (by simp) qbz
 have hπ : qp π = qp M.φ := by
  dsimp [π]; rw [zc, zc]
 rw [← hπ]
 convert hinc.symm
lemma z0 (qe qq : D) (hg0 : M.qj) (zl : M.zf)
  (qho : M.face qe = M.face qq) (hne : qe ≠ qq)
  (qdo : M.src qe ≠ M.src qq) (qp7 : ¬ M.graph.Adj (M.src qe) (M.src qq))
  {k₁ : ℕ} (zbn : 0 < k₁) (q16 : k₁ < M.qr (M.face qe))
  (qth : (M.φ ^ k₁) qe = qq) :
  (M.qg qe qq).qj ∧
  (M.qg qe qq).zf ∧
  ∃ (ιV : M.Vert ≃ (M.qg qe qq).Vert),
   (∀ x : D, ιV (M.src x) = (M.qg qe qq).src (some (some x))) ∧
   (ιV (M.src qe) = (M.qg qe qq).src (some none)) ∧
   (ιV (M.src qq) = (M.qg qe qq).src none) ∧
   (∀ u v : M.Vert, (M.qg qe qq).graph.Adj (ιV u) (ιV v) ↔
    M.graph.Adj u v ∨ (u = M.src qe ∧ v = M.src qq) ∨ (u = M.src qq ∧ v = M.src qe)) ∧
   ((M.qg qe qq).face none ≠ (M.qg qe qq).face (some none)) ∧
   ((M.qg qe qq).qr ((M.qg qe qq).face none) = k₁ + 1) ∧
   ((M.qg qe qq).qr ((M.qg qe qq).face (some none)) =
    M.qr (M.face qe) - k₁ + 1) ∧
   (∀ j, j < M.qr (M.face qe) - k₁ →
    ((M.qg qe qq).φ ^ (j + 1)) (some none) = some (some ((M.φ ^ (k₁ + j)) qe))) ∧
   (∀ (w : ℕ → ℕ),
    (∑ f : (M.qg qe qq).Face, w ((M.qg qe qq).qr f)) +
     w (M.qr (M.face qe)) =
    (∑ f : M.Face, w (M.qr f)) +
     w (k₁ + 1) + w (M.qr (M.face qe) - k₁ + 1)) := by
 have qfv : ∀ a b : D, (M.qg qe qq).σ.SameCycle (some (some a)) (some (some b)) ↔ M.σ.SameCycle a b := by
  intro a b
  change (qc (qc M.σ qe) (some qq)).SameCycle (some (some a)) (some (some b)) ↔ _
  rw [qn, qn]
 have qhf : (M.qg qe qq).src none = (M.qg qe qq).src (some (some qq)) :=
  (qa _ _ _).mpr (q1 _ (some qq))
 have qb8 : (M.qg qe qq).src (some none) = (M.qg qe qq).src (some (some qe)) := by
  apply (qa _ _ _).mpr
  change (qc (qc M.σ qe) (some qq)).SameCycle (some none) (some (some qe))
  rw [qn]
  exact q1 M.σ qe
 let ιV : M.Vert ≃ (M.qg qe qq).Vert :=
  Equiv.ofBijective
   (fun u => Quotient.liftOn u (fun x => (M.qg qe qq).src (some (some x)))
    (fun a b hab => (qa _ _ _).mpr ((qfv a b).mpr hab)))
   ⟨fun u v h => by
    induction u using Quotient.ind with
    | _ a =>
     induction v using Quotient.ind with
     | _ b => exact (qa M.σ a b).mpr ((qfv a b).mp ((qa _ _ _).mp h)),
   fun u => by
    induction u using Quotient.ind with
    | _ o =>
     rcases o with _ | (_ | x)
     · exact ⟨M.src qq, qhf.symm⟩
     · exact ⟨M.src qe, qb8.symm⟩
     · exact ⟨M.src x, rfl⟩⟩
 have qea : ∀ x : D, ιV (M.src x) = (M.qg qe qq).src (some (some x)) := fun _ => rfl
 have qjd : ∀ u v : M.Vert, (M.qg qe qq).graph.Adj (ιV u) (ιV v) ↔
   M.graph.Adj u v ∨ (u = M.src qe ∧ v = M.src qq) ∨ (u = M.src qq ∧ v = M.src qe) := by
  intro u v
  constructor
  ·
   rintro ⟨hne', o, ho1, ho2⟩
   rcases o with _ | (_ | x)
   ·
    right; right
    have h1 : (M.qg qe qq).src none = ιV (M.src qq) := qhf
    have h2 : (M.qg qe qq).dst none = ιV (M.src qe) := qb8
    exact ⟨ιV.injective (h1.symm.trans ho1) |>.symm, ιV.injective (h2.symm.trans ho2) |>.symm⟩
   ·
    right; left
    have h1 : (M.qg qe qq).src (some none) = ιV (M.src qe) := qb8
    have h2 : (M.qg qe qq).dst (some none) = ιV (M.src qq) := qhf
    exact ⟨ιV.injective (h1.symm.trans ho1) |>.symm, ιV.injective (h2.symm.trans ho2) |>.symm⟩
   ·
    left
    exact ⟨fun h => hne' (congrArg ιV h), x, ιV.injective ho1, ιV.injective ho2⟩
  ·
   rintro (⟨hne', x, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
   · exact ⟨fun h => hne' (ιV.injective h), some (some x), rfl, rfl⟩
   · exact ⟨fun h => qdo (ιV.injective h), some none, qb8, qhf⟩
   · exact ⟨fun h => qdo.symm (ιV.injective h), none, qhf, qb8⟩
 have qcs : (M.qg qe qq).z4 := by
  have : Nonempty (M.qg qe qq).Vert := ⟨ιV (M.src qe)⟩
  refine ⟨⟨none⟩, ⟨?_⟩⟩
  intro a b
  obtain ⟨u, rfl⟩ := ιV.surjective a
  obtain ⟨v, rfl⟩ := ιV.surjective b
  let f : M.graph →g (M.qg qe qq).graph :=
   ⟨ιV, fun h => (qjd _ _).mpr (Or.inl h)⟩
  exact (hg0.1.2 u v).map f
 have hg0' : (M.qg qe qq).qj := by
  refine ⟨qcs, ?_⟩
  have hV := M.qcm qe qq
  have hF := M.qns qe qq hne qho
  have hE := M.qnr qe qq
  have := hg0.2
  omega
 have qgh : (M.qg qe qq).zf := by
  constructor
  ·
   intro o
   rcases o with _ | (_ | x)
   · intro h; exact qdo.symm (ιV.injective (qhf.symm.trans (h.trans qb8)))
   · intro h; exact qdo (ιV.injective (qb8.symm.trans (h.trans qhf)))
   · intro h; exact zl.1 x (ιV.injective h)
  ·
   intro a b hs ht
   rcases a with _ | (_ | x) <;> rcases b with _ | (_ | y)
   · rfl
   · exact (qdo.symm (ιV.injective (qhf.symm.trans (hs.trans qb8)))).elim
   ·
    exfalso; apply qp7; apply SimpleGraph.Adj.symm
    exact ⟨qdo.symm, y, (ιV.injective (qhf.symm.trans hs)).symm,
     (ιV.injective (qb8.symm.trans ht)).symm⟩
   · exact (qdo (ιV.injective (qb8.symm.trans (hs.trans qhf)))).elim
   · rfl
   ·
    exfalso; apply qp7
    exact ⟨qdo, y, (ιV.injective (qb8.symm.trans hs)).symm,
     (ιV.injective (qhf.symm.trans ht)).symm⟩
   ·
    exfalso; apply qp7; apply SimpleGraph.Adj.symm
    exact ⟨qdo.symm, x, ιV.injective (hs.trans qhf),
     ιV.injective (show ιV (M.dst x) = ιV (M.src qe) from ht.trans qb8)⟩
   ·
    exfalso; apply qp7
    exact ⟨qdo, x, ιV.injective (hs.trans qb8),
     ιV.injective (show ιV (M.dst x) = ιV (M.src qq) from ht.trans qhf)⟩
   · exact congrArg (some ∘ some) (zl.2 x y (ιV.injective hs) (ιV.injective ht))
 let L := M.qr (M.face qe)
 let φ' := (M.qg qe qq).φ
 have qef : ∀ x : D, φ' (some (some x)) =
   if M.φ x = qe then some none else if M.φ x = qq then none else some (some (M.φ x)) := by
  intro x
  rw [show φ' = qc (qc M.φ qe) (some qq) * Equiv.swap none (some none) from
   M.qfa qe qq hne]
  have hsw : Equiv.swap (none : Option (Option D)) (some none) (some (some x)) = some (some x) :=
   Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
  rw [Equiv.Perm.mul_apply, hsw]
  dsimp only [qc]
  by_cases h1 : M.φ x = qe
  · simp [h1]
  · by_cases h2 : M.φ x = qq <;> simp [h1, h2, hne.symm]
 have qvv : φ' none = some (some qe) := by
  rw [show φ' = _ from M.qfa qe qq hne]; simp [qc, hne]
 have qul : φ' (some none) = some (some qq) := by
  rw [show φ' = _ from M.qfa qe qq hne]; simp [qc]
 have hper := (M.q5 qe).1
 have hmin := (M.q5 qe).2
 have qti : ∀ j, j < k₁ → (φ' ^ (j + 1)) none = some (some ((M.φ ^ j) qe)) := by
  intro j
  induction j with
  | zero => intro _; simpa using qvv
  | succ j ih =>
   intro hj
   rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), qef]
   have hne1 : M.φ ((M.φ ^ j) qe) ≠ qe := by
    rw [← Equiv.Perm.mul_apply, ← pow_succ']; exact hmin (j + 1) (by omega) (by omega)
   have hne2 : M.φ ((M.φ ^ j) qe) ≠ qq := by
    rw [← Equiv.Perm.mul_apply, ← pow_succ', ← qth]
    intro heq; have := (M.qbj qe (by omega) q16).mp heq; omega
   simp [hne1, hne2, pow_succ', Equiv.Perm.mul_apply]
 have q17 : (φ' ^ (k₁ + 1)) none = none := by
  rw [pow_succ', Equiv.Perm.mul_apply]
  have qii := qti (k₁ - 1) (by omega)
  rw [show k₁ - 1 + 1 = k₁ by omega] at qii
  rw [qii, qef]
  have hhit : M.φ ((M.φ ^ (k₁ - 1)) qe) = qq := by
   rw [← Equiv.Perm.mul_apply, ← pow_succ', show k₁ - 1 + 1 = k₁ by omega]; exact qth
  simp [hhit, hne.symm]
 have q7d : ∀ j, 0 < j → j < k₁ + 1 → (φ' ^ j) none ≠ none := by
  intro j hj0 hjl
  have := qti (j - 1) (by omega)
  rw [show j - 1 + 1 = j by omega] at this
  rw [this]; simp
 have q7e : (M.qg qe qq).qr ((M.qg qe qq).face none) = k₁ + 1 := by
  obtain ⟨hp, hm⟩ := (M.qg qe qq).q5 none
  have hpos := (M.qg qe qq).qe9 ((M.qg qe qq).face none)
  by_contra hne'
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · exact q7d _ hpos hlt hp
  · exact hm (k₁ + 1) (by omega) hgt q17
 have qtj : ∀ j, j < L - k₁ → (φ' ^ (j + 1)) (some none) = some (some ((M.φ ^ (k₁ + j)) qe)) := by
  intro j
  induction j with
  | zero => intro _; simpa [qth] using qul
  | succ j ih =>
   intro hj
   rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), qef]
   have hne1 : M.φ ((M.φ ^ (k₁ + j)) qe) ≠ qe := by
    rw [← Equiv.Perm.mul_apply, ← pow_succ']; exact hmin (k₁ + j + 1) (by omega) (by omega)
   have hne2 : M.φ ((M.φ ^ (k₁ + j)) qe) ≠ qq := by
    rw [← Equiv.Perm.mul_apply, ← pow_succ', ← qth]
    intro heq; have := (M.qbj qe (by omega) q16).mp heq; omega
   rw [if_neg hne1, if_neg hne2]
   congr 2; rw [← Equiv.Perm.mul_apply, ← pow_succ', show k₁ + j + 1 = k₁ + (j + 1) by omega]
 have q7f : (φ' ^ (L - k₁ + 1)) (some none) = some none := by
  rw [pow_succ', Equiv.Perm.mul_apply]
  have qii := qtj (L - k₁ - 1) (by omega)
  rw [show L - k₁ - 1 + 1 = L - k₁ by omega] at qii
  rw [qii, qef]
  have hhit : M.φ ((M.φ ^ (k₁ + (L - k₁ - 1))) qe) = qe := by
   rw [← Equiv.Perm.mul_apply, ← pow_succ', show k₁ + (L - k₁ - 1) + 1 = L by omega]; exact hper
  simp [hhit]
 have q7g : ∀ j, 0 < j → j < L - k₁ + 1 → (φ' ^ j) (some none) ≠ some none := by
  intro j hj0 hjl
  have := qtj (j - 1) (by omega)
  rw [show j - 1 + 1 = j by omega] at this
  rw [this]; simp
 have q7h : (M.qg qe qq).qr ((M.qg qe qq).face (some none)) = L - k₁ + 1 := by
  obtain ⟨hp, hm⟩ := (M.qg qe qq).q5 (some none)
  have hpos := (M.qg qe qq).qe9 ((M.qg qe qq).face (some none))
  by_contra hne'
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · exact q7g _ hpos hlt hp
  · exact hm (L - k₁ + 1) (by omega) hgt q7f
 have qp8 : (M.qg qe qq).face none ≠ (M.qg qe qq).face (some none) := by
  intro heq
  obtain ⟨m, _, hm⟩ := q2 φ' ((qa φ' _ _).mp heq)
  have hmul : ∀ q : ℕ, (φ' ^ ((k₁ + 1) * q)) none = none := by
   intro q; induction q with
   | zero => simp
   | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, q17, ih]
  have hmod : (φ' ^ (m % (k₁ + 1))) none = some none := by
   rw [← hm]
   conv_rhs => rw [← Nat.div_add_mod m (k₁ + 1), add_comm, pow_add, Equiv.Perm.mul_apply, hmul]
  by_cases h0 : m % (k₁ + 1) = 0
  · simp [h0] at hmod
  ·
   have hlt := Nat.mod_lt m (by omega : 0 < k₁ + 1)
   have hs := qti (m % (k₁ + 1) - 1) (by omega)
   rw [show m % (k₁ + 1) - 1 + 1 = m % (k₁ + 1) by omega, hmod] at hs
   cases hs
 have qdy : ∀ x : D, M.face x ≠ M.face qe →
   ∀ n : ℕ, (φ' ^ n) (some (some x)) = some (some ((M.φ ^ n) x)) := by
  intro x hx n
  induction n with
  | zero => rfl
  | succ n ih =>
   rw [pow_succ', Equiv.Perm.mul_apply, ih, qef]
   have hne1 : M.φ ((M.φ ^ n) x) ≠ qe := by
    intro h; apply hx
    have h1 := congrArg M.face h
    rw [M.face_φ] at h1
    exact (q6 M.φ n x).symm.trans h1
   have hne2 : M.φ ((M.φ ^ n) x) ≠ qq := by
    intro h; apply hx
    have h1 := (congrArg M.face h).trans qho.symm
    rw [M.face_φ] at h1
    exact (q6 M.φ n x).symm.trans h1
   simp [hne1, hne2, pow_succ', Equiv.Perm.mul_apply]
 have qgw : ∀ x y : D, M.face x ≠ M.face qe →
   (φ'.SameCycle (some (some x)) (some (some y)) ↔ M.φ.SameCycle x y) := by
  intro x y hx
  rw [qb, qb]
  constructor
  · rintro ⟨n, hn⟩; rw [qdy x hx n] at hn; exact ⟨n, Option.some.inj (Option.some.inj hn)⟩
  · rintro ⟨n, hn⟩; exact ⟨n, by rw [qdy x hx n, hn]⟩
 have qp9 : ∀ x : D, M.face x ≠ M.face qe →
   (M.qg qe qq).face (some (some x)) ≠ (M.qg qe qq).face none ∧
   (M.qg qe qq).face (some (some x)) ≠ (M.qg qe qq).face (some none) := by
  intro x hx
  constructor
  ·
   intro heq
   obtain ⟨n, _, hn⟩ := q2 φ' ((qa φ' _ _).mp heq)
   rw [qdy x hx n] at hn; cases hn
  ·
   intro heq
   obtain ⟨n, _, hn⟩ := q2 φ' ((qa φ' _ _).mp heq)
   rw [qdy x hx n] at hn; cases hn
 have qvw : ∀ x : D, M.face x = M.face qe →
   (M.qg qe qq).face (some (some x)) = (M.qg qe qq).face none ∨
   (M.qg qe qq).face (some (some x)) = (M.qg qe qq).face (some none) := by
  intro x hx
  have qbz : M.φ.SameCycle qe x := ((qa M.φ x qe).mp hx).symm
  obtain ⟨m, _, hm⟩ := q2 M.φ qbz
  have hmul : ∀ q : ℕ, (M.φ ^ (L * q)) qe = qe := by
   intro q; induction q with
   | zero => simp
   | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hper, ih]
  have hmod : (M.φ ^ (m % L)) qe = x := by
   rw [← hm]
   conv_rhs => rw [← Nat.div_add_mod m L, add_comm, pow_add, Equiv.Perm.mul_apply, hmul]
  have hlt : m % L < L := Nat.mod_lt m (M.qe9 (M.face qe))
  by_cases hk : m % L < k₁
  ·
   left
   have h1 := qti (m % L) hk
   rw [hmod] at h1
   rw [← h1]; exact q6 φ' (m % L + 1) none
  ·
   right
   have h1 := qtj (m % L - k₁) (by omega)
   rw [show k₁ + (m % L - k₁) = m % L by omega, hmod] at h1
   rw [← h1]; exact q6 φ' (m % L - k₁ + 1) (some none)
 let fA := (M.qg qe qq).face none
 let fB := (M.qg qe qq).face (some none)
 have qly : ∀ f : {f : M.Face // f ≠ M.face qe}, M.face f.1.out ≠ M.face qe := fun f => by
  simpa [face, zb] using f.2
 let eF : {f : M.Face // f ≠ M.face qe} ≃
   {f' : (M.qg qe qq).Face // f' ≠ fA ∧ f' ≠ fB} :=
  Equiv.ofBijective
   (fun f => ⟨(M.qg qe qq).face (some (some f.1.out)), qp9 f.1.out (qly f)⟩)
   ⟨by
    intro f1 f2 h
    apply Subtype.ext
    have hsc := (qgw f1.1.out f2.1.out (qly f1)).mp
     ((qa φ' _ _).mp (congrArg Subtype.val h))
    have h1 : M.face f1.1.out = f1.1 := Quotient.out_eq f1.1
    have h2 : M.face f2.1.out = f2.1 := Quotient.out_eq f2.1
    rw [← h1, ← h2]
    exact (qa M.φ _ _).mpr hsc,
   by
    rintro ⟨f', hfA, hfB⟩
    induction f' using Quotient.ind with
    | _ o =>
     rcases o with _ | (_ | x)
     · exact (hfA rfl).elim
     · exact (hfB rfl).elim
     ·
      have hx : M.face x ≠ M.face qe := fun h => by
       rcases qvw x h with h1 | h2
       · exact hfA h1
       · exact hfB h2
      refine ⟨⟨M.face x, hx⟩, Subtype.ext ?_⟩
      have qbz : M.φ.SameCycle (M.face x).out x :=
       (qa M.φ _ _).mp (Quotient.out_eq (M.face x))
      exact (qa φ' _ _).mpr ((qgw _ x (qly ⟨M.face x, hx⟩)).mpr qbz)⟩
 have q3k : ∀ f : {f : M.Face // f ≠ M.face qe},
   (M.qg qe qq).qr (eF f).1 = M.qr f.1 := by
  intro f
  have hfx : M.face f.1.out = f.1 := Quotient.out_eq f.1
  let s1 := Finset.univ.filter fun y : D => M.face y = f.1
  let s2 := Finset.univ.filter fun o : Option (Option D) => (M.qg qe qq).face o = (eF f).1
  have hbij : s2 = s1.image (fun y => some (some y)) := by
   ext o
   simp only [s1, s2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
   rcases o with _ | (_ | y)
   ·
    constructor
    · intro h; exact ((eF f).2.1 h.symm).elim
    · rintro ⟨_, _, h⟩; cases h
   ·
    constructor
    · intro h; exact ((eF f).2.2 h.symm).elim
    · rintro ⟨_, _, h⟩; cases h
   ·
    constructor
    ·
     intro h
     have hsc := (qgw f.1.out y (qly f)).mp ((qa φ' _ _).mp h.symm)
     exact ⟨y, ((qa M.φ _ _).mpr hsc.symm).trans hfx, rfl⟩
    ·
     rintro ⟨z, hz, h⟩; cases h
     have hsc : M.φ.SameCycle f.1.out y :=
      (qa M.φ _ _).mp (hfx.trans hz.symm)
     exact ((qa φ' _ _).mpr ((qgw f.1.out y (qly f)).mpr hsc)).symm
  dsimp only [qr]
  change s2.card = s1.card
  rw [hbij, Finset.card_image_of_injective _ (fun a b h => Option.some.inj (Option.some.inj h))]
 have hsum : ∀ (w : ℕ → ℕ),
   (∑ f : (M.qg qe qq).Face, w ((M.qg qe qq).qr f)) +
    w (M.qr (M.face qe)) =
   (∑ f : M.Face, w (M.qr f)) +
    w (k₁ + 1) + w (M.qr (M.face qe) - k₁ + 1) := by
  intro w
  have zbo : ∑ f : M.Face, w (M.qr f) =
    w (M.qr (M.face qe)) +
    ∑ f : {f : M.Face // f ≠ M.face qe}, w (M.qr f.1) := by
   rw [← Finset.add_sum_erase Finset.univ (fun f => w (M.qr f)) (Finset.mem_univ (M.face qe))]
   congr 1
   rw [Finset.sum_subtype (Finset.univ.erase (M.face qe))
    (p := fun f => f ≠ M.face qe) (fun x => by simp)]
  have zbp : ∑ f' : (M.qg qe qq).Face, w ((M.qg qe qq).qr f') =
    w ((M.qg qe qq).qr fA) + w ((M.qg qe qq).qr fB) +
    ∑ f' : {f' : (M.qg qe qq).Face // f' ≠ fA ∧ f' ≠ fB},
     w ((M.qg qe qq).qr f'.1) := by
   have q3l : fB ∈ (Finset.univ : Finset (M.qg qe qq).Face).erase fA :=
    Finset.mem_erase.mpr ⟨qp8.symm, Finset.mem_univ fB⟩
   rw [← Finset.add_sum_erase Finset.univ (fun f' => w ((M.qg qe qq).qr f')) (Finset.mem_univ fA),
    ← Finset.add_sum_erase _ (fun f' => w ((M.qg qe qq).qr f')) q3l, ← add_assoc]
   congr 1
   rw [Finset.sum_subtype ((Finset.univ.erase fA).erase fB)
    (p := fun f' => f' ≠ fA ∧ f' ≠ fB) (fun x => by simp [and_comm])]
  have q3m : ∑ f' : {f' : (M.qg qe qq).Face // f' ≠ fA ∧ f' ≠ fB},
     w ((M.qg qe qq).qr f'.1) =
    ∑ f : {f : M.Face // f ≠ M.face qe}, w (M.qr f.1) := by
   rw [← Equiv.sum_comp eF]
   exact Finset.sum_congr rfl (fun f _ => by rw [q3k f])
  rw [zbo, zbp, q3m]
  dsimp only [fA, fB]
  rw [q7e, q7h]
  dsimp only [L]
  omega
 refine ⟨hg0', qgh, ιV, qea, qb8.symm, qhf.symm, qjd, qp8, q7e, q7h, qtj, hsum⟩
end
end DartMap
namespace Triangulate
noncomputable section
open scoped Classical
open PermCycles DartMap
theorem qa6 {D : Type} [Fintype D] (M : DartMap D)
  (hg0 : M.qj) (hV3 : 3 ≤ M.V) :
  ∃ (D' : Type) (_ : Fintype D') (M' : DartMap D'),
   M'.qj ∧ M'.zf ∧
   ∃ (e : M.Vert ≃ M'.Vert), ∀ u v : M.Vert, M.graph.Adj u v ↔ M'.graph.Adj (e u) (e v) := by
 generalize hk : Fintype.card D = k
 induction k using Nat.strong_induction_on generalizing D with
 | h k ih =>
  by_cases zl : M.zf
  · exact ⟨D, inferInstance, M, hg0, zl, Equiv.refl _, fun _ _ => Iff.rfl⟩
  ·
   have q3n : ∃ d : D, M.src d = M.dst d ∨
     ∃ e : D, e ≠ d ∧ e ≠ M.α d ∧ M.src e = M.src d ∧ M.dst e = M.dst d := by
    by_contra hno
    push Not at hno
    apply zl
    refine ⟨fun d => (hno d).1, fun qe qq hs ht => ?_⟩
    by_contra hne
    by_cases hα : qq = M.α qe
    · exact (hno qe).1 (hs.trans (by rw [hα]; rfl))
    · exact (hno qe).2 qq (Ne.symm hne) hα hs.symm ht.symm
   obtain ⟨d, hkeep⟩ := q3n
   obtain ⟨qav, ι, _, qgv⟩ := M.qcp d hg0 hkeep (by omega)
   have qol : Fintype.card {x : D // x ≠ d ∧ x ≠ M.α d} < k := by
    have := M.qcl d; omega
   have qr1 : 3 ≤ (M.qw d).V := by
    rw [DartMap.V, qd, Fintype.card_congr ι]
    rw [DartMap.V, qd] at hV3
    exact hV3
   obtain ⟨D', hF', M', hg0', qgh, e', he'⟩ :=
    ih _ qol (M.qw d) qav qr1 rfl
   refine ⟨D', hF', M', hg0', qgh, ι.symm.trans e', fun u v => ?_⟩
   change M.graph.Adj u v ↔ M'.graph.Adj (e' (ι.symm u)) (e' (ι.symm v))
   rw [← he' (ι.symm u) (ι.symm v), qgv (ι.symm u) (ι.symm v),
    ι.apply_symm_apply, ι.apply_symm_apply]
def zj (L : ℕ) : ℕ := if L ≤ 3 then 0 else 3 ^ (L - 3)
def mapPot {D : Type} [Fintype D] (M : DartMap D) : ℕ :=
 ∑ f : M.Face, zj (M.qr f)
lemma qdv {D : Type} [Fintype D] (M : DartMap D) (d : D)
  (ιF : M.Face ≃ (M.q0 d).Face)
  (qrz : ∀ f : M.Face, f ≠ M.face d → (M.q0 d).qr (ιF f) = M.qr f)
  (qr0 : (M.q0 d).qr (ιF (M.face d)) = M.qr (M.face d) + 2)
  (w : ℕ → ℕ) :
  (∑ f' : (M.q0 d).Face, w ((M.q0 d).qr f')) + w (M.qr (M.face d)) =
   (∑ f : M.Face, w (M.qr f)) + w (M.qr (M.face d) + 2) := by
 rw [← Equiv.sum_comp ιF]
 rw [← Finset.add_sum_erase Finset.univ (fun f => w ((M.q0 d).qr (ιF f)))
  (Finset.mem_univ (M.face d))]
 rw [← Finset.add_sum_erase Finset.univ (fun f => w (M.qr f))
  (Finset.mem_univ (M.face d))]
 have zbq : ∑ f ∈ Finset.univ.erase (M.face d), w ((M.q0 d).qr (ιF f)) =
   ∑ f ∈ Finset.univ.erase (M.face d), w (M.qr f) :=
  Finset.sum_congr rfl fun f hf => by rw [qrz f (Finset.mem_erase.mp hf).1]
 rw [qr0, zbq]
 omega
theorem qdz {D : Type} [Fintype D] (M : DartMap D)
  (hg0 : M.qj) (zl : M.zf) (hV3 : 3 ≤ M.V) :
  ∃ (D' : Type) (_ : Fintype D') (T : DartMap D'),
   T.q8 ∧
   ∃ (ι : M.Vert ↪ T.Vert), ∀ u v : M.Vert, M.graph.Adj u v → T.graph.Adj (ι u) (ι v) := by
 generalize hp : mapPot M = P
 induction P using Nat.strong_induction_on generalizing D with
 | h P ih =>
  by_cases hall : ∀ f : M.Face, M.qr f ≤ 3
  ·
   exact ⟨D, inferInstance, M, M.qc2 hg0 zl hV3 hall,
    Function.Embedding.refl _, fun _ _ h => h⟩
  ·
   push Not at hall
   obtain ⟨q3o, zbr⟩ := hall
   have q7i : ∃ qk : D, M.face qk = q3o := by
    induction q3o using Quotient.ind with | _ x => exact ⟨x, rfl⟩
   obtain ⟨qk, qd0⟩ := q7i
   let L := M.qr q3o
   have hL4 : 4 ≤ L := zbr
   suffices zs : ∃ (qb5 : Type) (_ : Fintype qb5) (qh : DartMap qb5),
     qh.qj ∧ qh.zf ∧ 3 ≤ qh.V ∧ mapPot qh < mapPot M ∧
     ∃ (zt : M.Vert ↪ qh.Vert), ∀ u v : M.Vert, M.graph.Adj u v → qh.graph.Adj (zt u) (zt v) by
    obtain ⟨qb5, zbs, qh, qav, qas, qr1, qr2, zt, q7j⟩ := zs
    obtain ⟨D', hF', T, hT, ze, q7k⟩ := ih (mapPot qh) (by omega) qh qav qas qr1 rfl
    exact ⟨D', hF', T, hT, zt.trans ze, fun u v h => q7k _ _ (q7j u v h)⟩
   by_cases hL6 : 6 ≤ L
   ·
    have q7l : ∃ d' : D, M.face d' = q3o ∧ M.src d' ≠ M.src ((M.φ ^ 3) d') := by
     by_cases h03 : M.src qk ≠ M.src ((M.φ ^ 3) qk)
     · exact ⟨qk, qd0, h03⟩
     ·
      push Not at h03
      refine ⟨M.φ qk, (M.face_φ qk).trans qd0, ?_⟩
      intro h14
      have hsrc : M.src qk = M.src ((M.φ ^ 3) qk) := h03
      have hdst : M.dst qk = M.dst ((M.φ ^ 3) qk) := by
       rw [← M.src_φ qk, ← M.src_φ ((M.φ ^ 3) qk)]
       have heq : M.φ ((M.φ ^ 3) qk) = (M.φ ^ 3) (M.φ qk) := by
        rw [← Equiv.Perm.mul_apply, ← pow_succ', ← Equiv.Perm.mul_apply, ← pow_succ]
       rw [heq]; exact h14
      have q3p : qk = (M.φ ^ 3) qk := zl.2 qk ((M.φ ^ 3) qk) hsrc hdst
      have h30 := (M.qbj qk (i := 0) (j := 3) (by rw [qd0]; omega)
       (by rw [qd0]; omega)).mp (by simpa using q3p)
      omega
    obtain ⟨d', qje, q3q⟩ := q7l
    have hLd' : M.qr (M.face d') = L := by rw [qje]
    let qh := M.q0 d'
    obtain ⟨qav, qas, qai, qlz, qbb, qdc, qfb, qhp,
     qhq, qjf, _, qkh, qgi⟩ := M.qb7 d' hg0 zl
    have qr2 : mapPot qh + zj L = mapPot M + zj (L + 2) := by
     simpa [mapPot, hLd'] using qdv M d' qlz qkh qgi zj
    let qq : Option (Option D) := some (some ((M.φ ^ 3) d'))
    have qom : qh.face none = qh.face qq := by
     rw [qjf, ← qhq ((M.φ ^ 3) d')]
     exact congrArg qlz (q6 M.φ 3 d').symm
    have ql0 : (qh.φ ^ 4) none = qq := M.qct d' 3 (by omega)
    have qum : qh.src none ≠ qh.src qq := by
     rw [← qbb]; exact (qdc _).symm
    have qzg : ¬ qh.graph.Adj (qh.src none) (qh.src qq) := by
     rw [← qbb, qhp]; exact q3q.symm
    have qeg : qh.qr (qh.face none) = L + 2 := by
     rw [qjf, qgi, hLd']
    let qi := qh.qg none qq
    obtain ⟨qbr, qaw, qar, _, _, _, qfc, _, _, _, _, qr3⟩ :=
     qh.z0 none qq qav qas qom (by simp [qq]) qum qzg
      (k₁ := 4) (by omega) (by rw [qeg]; omega) ql0
    have q3r : mapPot qi + zj (L + 2) =
      mapPot qh + zj 5 + zj (L - 1) := by
     have h := qr3 zj
     rw [qeg, show L + 2 - 4 + 1 = L - 1 by omega] at h
     exact h
    have q7m : zj 5 + zj (L - 1) < zj L := by
     have hp5 : zj 5 = 9 := by decide
     have hpL1 : zj (L - 1) = 3 ^ (L - 4) := by
      simp [zj, show ¬ (L - 1 ≤ 3) by omega, show L - 1 - 3 = L - 4 by omega]
     have hpL : zj L = 3 ^ (L - 3) := by
      simp [zj, show ¬ (L ≤ 3) by omega]
     have h3eq : 3 ^ (L - 3) = 3 * 3 ^ (L - 4) := by
      rw [show L - 3 = (L - 4) + 1 by omega, pow_succ, mul_comm]
     have h9le : 9 ≤ 3 ^ (L - 4) := by
      calc
       9 = 3 ^ 2 := by norm_num
       _ ≤ 3 ^ (L - 4) := Nat.pow_le_pow_right (by omega) (by omega)
     omega
    have q7n : 3 ≤ qi.V := by
     rw [qh.qcm, M.qjc]; omega
    exact ⟨_, inferInstance, qi, qbr, qaw, q7n, by omega,
     qai.trans qar.toEmbedding,
     fun u v huv => (qfc _ _).mpr (Or.inl (qfb u v huv))⟩
   ·
    have hL45 : L = 4 ∨ L = 5 := by omega
    by_cases hrep : ∃ i : ℕ, i < L ∧ M.src ((M.φ ^ i) qk) = M.src ((M.φ ^ (i + 2)) qk)
    ·
     obtain ⟨i, _, hi⟩ := hrep
     let d' := (M.φ ^ i) qk
     have qje : M.face d' = q3o := (q6 M.φ i qk).trans qd0
     have hLd' : M.qr (M.face d') = L := by rw [qje]
     have q18 : M.src d' = M.src ((M.φ ^ 2) d') := by
      rw [add_comm, pow_add, Equiv.Perm.mul_apply] at hi
      exact hi
     let y := M.φ d'
     let z := (M.φ ^ 2) d'
     let u := (M.φ ^ 3) d'
     have q7o : y = M.α d' := by
      apply zl.2
      · exact M.src_φ d'
      ·
       change M.dst (M.φ d') = M.src (M.α (M.α d'))
       rw [M.α_sq, ← M.src_φ (M.φ d')]
       have h2 : M.φ (M.φ d') = (M.φ ^ 2) d' := by simp [pow_succ, Equiv.Perm.mul_apply]
       rw [h2]; exact q18.symm
     have hσy : M.σ y = y := by
      have : M.φ d' = M.σ (M.α d') := rfl
      rw [← q7o] at this
      exact this.symm
     have qvx : ∀ w : D, M.src w = M.src y → w = y := fun w hw =>
      zg M.σ hσy ((qa M.σ y w).mp hw.symm)
     have qr4 : M.face y = q3o := (M.face_φ d').trans qje
     have q3s : M.face u = q3o := (q6 M.φ 3 d').trans qje
     have qzh : M.face y = M.face u := qr4.trans q3s.symm
     have q3t : (M.φ ^ 2) y = u := by
      dsimp [y, u]; rw [← Equiv.Perm.mul_apply, ← pow_succ]
     have qvy : y ≠ u := by
      intro h
      have h13 := (M.qbj d' (i := 1) (j := 3) (by rw [hLd']; omega)
       (by rw [hLd']; omega)).mp (by simpa [y, u] using h)
      omega
     have q3u : M.src y ≠ M.src u := fun h => qvy (qvx u h.symm).symm
     have qzi : ¬ M.graph.Adj (M.src y) (M.src u) := by
      rintro ⟨_, w, hws, hwt⟩
      have hwy : w = y := qvx w hws
      subst hwy
      have q7p : M.dst y = M.src z := by
       rw [q7o, dst, M.α_sq]; exact q18
      have q7q : M.dst z = M.src u := by
       rw [← M.src_φ z]; rfl
      exact zl.1 z (q7p.symm.trans (hwt.trans q7q.symm))
     let qh := M.qg y u
     obtain ⟨qav, qas, qai, _, _, _, qfb, _, _, _, _, q3v⟩ :=
      M.z0 y u hg0 zl qzh qvy q3u qzi
       (k₁ := 2) (by omega) (by rw [qr4]; omega) q3t
     have qr2 : mapPot qh + zj L = mapPot M + zj 3 + zj (L - 1) := by
      have h := q3v zj
      rw [qr4] at h
      change mapPot qh + zj L = mapPot M + zj 3 + zj (L - 2 + 1) at h
      rw [show L - 2 + 1 = L - 1 by omega] at h
      exact h
     have q7m : zj 3 + zj (L - 1) < zj L := by
      rcases hL45 with hL | hL <;> simp [hL, zj]
     have qr1 : 3 ≤ qh.V := by rw [M.qcm]; omega
     exact ⟨_, inferInstance, qh, qav, qas, qr1, by omega,
      qai.toEmbedding, fun a b hab => (qfb a b).mpr (Or.inl hab)⟩
    ·
     push Not at hrep
     let v : ℕ → M.Vert := fun j => M.src ((M.φ ^ j) qk)
     have hper : (M.φ ^ L) qk = qk := by
      simpa [L, qd0] using (M.q5 qk).1
     have qon : ∀ j : ℕ, v j ≠ v (j + 1) := by
      intro j
      have hdst : M.dst ((M.φ ^ j) qk) = v (j + 1) := by
       rw [← M.src_φ ((M.φ ^ j) qk)]; simp [v, pow_succ', Equiv.Perm.mul_apply]
      rw [← hdst]; exact zl.1 _
     have hv01 : v 0 ≠ v 1 := qon 0
     have hv12 : v 1 ≠ v 2 := qon 1
     have hv23 : v 2 ≠ v 3 := qon 2
     have hv02 : v 0 ≠ v 2 := hrep 0 (by omega)
     have hv13 : v 1 ≠ v 3 := hrep 1 (by omega)
     have hv03 : v 0 ≠ v 3 := by
      rcases hL45 with hL | hL
      ·
       have hv4 : v 4 = v 0 := by simp [v, ← hL, hper]
       rw [← hv4]; exact (qon 3).symm
      ·
       have hv5 : v 5 = v 0 := by simp [v, ← hL, hper]
       rw [← hv5]; exact (hrep 3 (by omega)).symm
     let qh := M.q0 qk
     obtain ⟨qav, qas, qai, qlz, qbb, qdc, qfb, qhp,
      qhq, qjf, _, qkh, qgi⟩ := M.qb7 qk hg0 zl
     have hLd0 : M.qr (M.face qk) = L := by rw [qd0]
     have qr2 : mapPot qh + zj L = mapPot M + zj (L + 2) := by
      simpa [mapPot, hLd0] using qdv M qk qlz qkh qgi zj
     have qeg : qh.qr (qh.face none) = L + 2 := by rw [qjf, qgi, hLd0]
     have ql0 : ∀ j, j < L → (qh.φ ^ (j + 1)) none = some (some ((M.φ ^ j) qk)) :=
      fun j hj => M.qct qk j (by omega)
     let qvg : Option (Option D) := some (some ((M.φ ^ 1) qk))
     have qom : qh.face none = qh.face qvg := by
      rw [qjf, ← qhq]
      exact congrArg qlz (q6 M.φ 1 qk).symm
     let qi := qh.qg none qvg
     obtain ⟨qbr, qaw, qar, ql1, qun, _, qfc, _, _, qzj, qvz, qr3⟩ :=
      qh.z0 none qvg qav qas qom (by simp [qvg])
       (by rw [← qbb]; exact (qdc _).symm)
       (by rw [← qbb, qhp]; exact hv01.symm)
       (k₁ := 2) (by omega) (by rw [qeg]; omega) (ql0 1 (by omega))
     have qib : qi.qr (qi.face (some none)) = L + 1 := by
      rw [qzj, qeg]; omega
     have q3r : mapPot qi + zj (L + 2) =
       mapPot qh + zj 3 + zj (L + 1) := by
      have h := qr3 zj
      rw [qeg] at h
      simpa [mapPot, show L + 2 - 2 + 1 = L + 1 by omega] using h
     let qnt := some (some (some (some ((M.φ ^ 2) qk))))
     have qqa : (qi.φ ^ 2) (some none) = qnt := by
      have h := qvz 1 (by rw [qeg]; omega)
      rw [ql0 2 (by omega)] at h
      exact h
     have qv0 : (qi.φ ^ 3) (some none) = some (some (some (some ((M.φ ^ 3) qk)))) := by
      have h := qvz 2 (by rw [qeg]; omega)
      rw [ql0 3 (by omega)] at h
      exact h
     have qzk : qi.face (some none) = qi.face qnt := by
      rw [← qqa]; exact (q6 qi.φ 2 (some none)).symm
     have qki : qi.src (some none) = qar (qh.src none) := qun.symm
     have qic : qi.src qnt = qar (qai (v 2)) := by
      rw [← ql1, ← qbb]
     have qzl : ¬ qi.graph.Adj (qi.src (some none)) (qi.src qnt) := by
      rw [qki, qic, qfc]
      rintro (hadj | ⟨_, h2⟩ | ⟨h1, _⟩)
      · exact hv02.symm ((qhp (v 2)).mp hadj)
      · rw [← qbb] at h2; exact hv12 (qai.injective h2).symm
      · rw [← qbb] at h1; exact (qdc _ h1.symm).elim
     let qcu := qi.qg (some none) qnt
     obtain ⟨qil, qfw, qgj, qr5, quo, _, ql2, _, _, qzm, q3w, q3x⟩ :=
      qi.z0 (some none) qnt qbr qaw qzk (by simp [qnt])
       (by rw [qki, qic]; intro h; exact (qdc _ (qar.injective h).symm).elim)
       qzl (k₁ := 2) (by omega) (by rw [qib]; omega) qqa
     have qnu : qcu.qr (qcu.face (some none)) = L := by
      rw [qzm, qib]; omega
     have zbt : mapPot qcu + zj (L + 1) =
       mapPot qi + zj 3 + zj L := by
      have h := q3x zj
      rw [qib, show L + 1 - 2 + 1 = L by omega] at h
      exact h
     let q3y := some (some (some (some (some (some ((M.φ ^ 3) qk))))))
     have qqb : (qcu.φ ^ 2) (some none) = q3y := by
      have h := q3w 1 (by rw [qib]; omega)
      rw [qv0] at h
      exact h
     have qzn : qcu.face (some none) = qcu.face q3y := by
      rw [← qqb]; exact (q6 qcu.φ 2 (some none)).symm
     have qnv : qcu.src (some none) = qgj (qar (qh.src none)) := by
      rw [← quo, qki]
     have qnw : qcu.src q3y = qgj (qar (qai (v 3))) := by
      rw [← qr5, ← ql1, ← qbb]
     have qzo : ¬ qcu.graph.Adj (qcu.src (some none)) (qcu.src q3y) := by
      rw [qnv, qnw, ql2]
      rintro (hadj | ⟨_, h2⟩ | ⟨h1, _⟩)
      ·
       rw [qfc] at hadj
       rcases hadj with hadj1 | ⟨_, h2⟩ | ⟨h1, _⟩
       · exact hv03.symm ((qhp (v 3)).mp hadj1)
       · rw [← qbb] at h2; exact hv13 (qai.injective h2).symm
       · rw [← qbb] at h1; exact (qdc _ h1.symm).elim
      · rw [qic] at h2; exact hv23 (qai.injective (qar.injective h2)).symm
      · rw [qic] at h1; exact (qdc _ (qar.injective h1).symm).elim
     let q19 := qcu.qg (some none) q3y
     obtain ⟨qv1, qoo, q7r, _, _, _, qr6, _, _, _, _, q3z⟩ :=
      qcu.z0 (some none) q3y qil qfw qzn (by simp [q3y])
       (by rw [qnv, qnw]; intro h; exact (qdc _ (qar.injective (qgj.injective h)).symm).elim)
       qzo (k₁ := 2) (by omega) (by rw [qnu]; omega) qqb
     have zbu : mapPot q19 + zj L =
       mapPot qcu + zj 3 + zj (L - 1) := by
      have h := q3z zj
      rw [qnu] at h
      simpa [mapPot, show L - 2 + 1 = L - 1 by omega] using h
     have q7m : zj 3 + zj 3 + zj 3 + zj (L - 1) < zj L := by
      rcases hL45 with hL | hL <;> simp [hL, zj]
     have q30 : 3 ≤ q19.V := by
      rw [qcu.qcm, qi.qcm, qh.qcm, M.qjc]; omega
     exact ⟨_, inferInstance, q19, qv1, qoo, q30, by omega,
      ((qai.trans qar.toEmbedding).trans qgj.toEmbedding).trans q7r.toEmbedding,
      fun a b hab =>
       (qr6 _ _).mpr (Or.inl ((ql2 _ _).mpr (Or.inl
        ((qfc _ _).mpr (Or.inl (qfb a b hab))))))⟩
end
end Triangulate
namespace DartMap
noncomputable section
open scoped Classical
open PermCycles
section Homology
variable {D : Type} [Fintype D] (M : DartMap D)
omit [Fintype D] in
lemma qax (d : D) : M.face (M.α d) = M.face (M.σ d) := by
 have h : M.φ (M.α d) = M.σ d := by simp [DartMap.φ, M.α_sq]
 rw [← h, M.face_φ]
omit [Fintype D] in
lemma q4 (k : ℕ) (d : D) : M.src ((M.σ ^ k) d) = M.src d :=
 q6 M.σ k d
omit [Fintype D] in
lemma ql3 (k : ℕ) (d : D) : M.face ((M.φ ^ k) d) = M.face d :=
 q6 M.φ k d
def C1 : Submodule ℝ (D → ℝ) where
 carrier := {c : D → ℝ | ∀ d, c (M.α d) = - c d}
 add_mem' ha hb d := by simp [ha d, hb d]; ring
 zero_mem' d := by simp
 smul_mem' r _ ha d := by simp [ha d]
def cobdry : (M.Face → ℝ) →ₗ[ℝ] C1 M where
 toFun g := ⟨fun d => g (M.face d) - g (M.face (M.α d)), fun d => by
  simp only [M.α_sq]; ring⟩
 map_add' q31 q32 := Subtype.ext (funext fun d => by
  change (q31 (M.face d) + q32 (M.face d)) - (q31 (M.face (M.α d)) + q32 (M.face (M.α d))) =
   (q31 (M.face d) - q31 (M.face (M.α d))) + (q32 (M.face d) - q32 (M.face (M.α d)))
  ring)
 map_smul' r g := Subtype.ext (funext fun d => by
  change r * g (M.face d) - r * g (M.face (M.α d)) =
   r * (g (M.face d) - g (M.face (M.α d)))
  ring)
def bdry : C1 M →ₗ[ℝ] (M.Vert → ℝ) where
 toFun c v := ∑ d ∈ Finset.univ.filter (fun d => M.src d = v), c.1 d
 map_add' qvg qnt := by ext v; exact Finset.sum_add_distrib
 map_smul' r c := by ext v; exact (Finset.mul_sum _ _ _).symm
lemma qr7 (g : M.Face → ℝ) : bdry M (cobdry M g) = 0 := by
 ext v
 change ∑ d ∈ Finset.univ.filter (fun d => M.src d = v),
   (g (M.face d) - g (M.face (M.α d))) = 0
 have hrew : ∀ d : D, g (M.face d) - g (M.face (M.α d)) =
   g (M.face d) - g (M.face (M.σ d)) := fun d => by rw [M.qax d]
 simp_rw [hrew, Finset.sum_sub_distrib]
 have hbij : ∑ d ∈ Finset.univ.filter (fun d => M.src d = v), g (M.face (M.σ d)) =
   ∑ d ∈ Finset.univ.filter (fun d => M.src d = v), g (M.face d) := by
  refine Finset.sum_bij (fun d _ => M.σ d) ?_ ?_ ?_ ?_
  ·
   intro d hd
   simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
   rw [M.src_σ]; exact hd
  · intro a _ b _ h; exact M.σ.injective h
  ·
   intro d hd
   simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
   refine ⟨M.σ⁻¹ d, ?_, by simp⟩
   simp only [Finset.mem_filter, Finset.mem_univ, true_and]
   rw [← M.src_σ (M.σ⁻¹ d)]; simpa using hd
  · intro _ _; rfl
 rw [hbij, sub_self]
lemma qf7 (qam : M.z4) :
  Module.finrank ℝ (LinearMap.ker (cobdry M)) ≤ 1 := by
 obtain ⟨qk⟩ := qam.1
 have q2a : ∀ g : M.Face → ℝ, cobdry M g = 0 → ∀ f : M.Face, g f = g (M.face qk) := by
  intro g hg
  have hα : ∀ x : D, g (M.face (M.α x)) = g (M.face x) := fun x => by
   have hx : g (M.face x) - g (M.face (M.α x)) = 0 :=
    congrArg (fun c : C1 M => c.1 x) hg
   linarith
  have hσ : ∀ x : D, g (M.face (M.σ x)) = g (M.face x) := fun x => by
   rw [← M.qax x, hα x]
  have q33 : ∀ (n : ℕ) (x : D), g (M.face ((M.σ ^ n) x)) = g (M.face x) := by
   intro n; induction n with
   | zero => intro x; rfl
   | succ n ih => intro x; rw [pow_succ', Equiv.Perm.mul_apply, hσ, ih]
  have hsrc : ∀ x y : D, M.src x = M.src y → g (M.face x) = g (M.face y) := by
   intro x y hxy
   obtain ⟨k, hk⟩ := (qb M.σ x y).mp ((qa M.σ x y).mp hxy)
   rw [← hk, q33]
  have q34 : ∀ {u v : M.Vert}, M.graph.Walk u v →
    ∀ x y : D, M.src x = u → M.src y = v → g (M.face x) = g (M.face y) := by
   intro u v w
   induction w with
   | nil => intro x y hx hy; exact hsrc x y (hx.trans hy.symm)
   | @cons a b c hadj _ ih =>
    intro x y hx hy
    obtain ⟨_, e, hes, het⟩ := hadj
    have h1 : g (M.face x) = g (M.face e) := hsrc x e (hx.trans hes.symm)
    have h2 : g (M.face e) = g (M.face (M.α e)) := (hα e).symm
    have h3 : g (M.face (M.α e)) = g (M.face y) := ih (M.α e) y het hy
    exact h1.trans (h2.trans h3)
  intro f
  induction f using Quotient.ind with
  | _ x =>
   obtain ⟨w⟩ := qam.2 (M.src x) (M.src qk)
   exact q34 w x qk rfl rfl
 let zbv : LinearMap.ker (cobdry M) →ₗ[ℝ] ℝ :=
  {
   toFun := fun g => g.1 (M.face qk)
   map_add' := fun _ _ => rfl
   map_smul' := fun _ _ => rfl }
 have hinj : Function.Injective zbv := by
  intro q31 q32 h
  apply Subtype.ext; ext f
  rw [q2a q31.1 (LinearMap.mem_ker.mp q31.2) f,
   q2a q32.1 (LinearMap.mem_ker.mp q32.2) f]
  exact h
 calc
  Module.finrank ℝ (LinearMap.ker (cobdry M))
   ≤ Module.finrank ℝ ℝ := LinearMap.finrank_le_finrank_of_injective hinj
  _ = 1 := Module.finrank_self ℝ
lemma ql4 : Module.finrank ℝ (C1 M) ≤ M.E := by
 let q35 : C1 M →ₗ[ℝ] (zr M.α → ℝ) :=
  {
   toFun := fun c e => c.1 e.out
   map_add' := fun _ _ => rfl
   map_smul' := fun _ _ => rfl }
 have qtk : ∀ x y : D, M.α.SameCycle x y → y = x ∨ y = M.α x := by
  intro x y hxy
  obtain ⟨k, hk⟩ := (qb M.α x y).mp hxy
  subst hk
  clear hxy
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
   rw [pow_succ', Equiv.Perm.mul_apply]
   rcases ih with h | h
   · exact Or.inr (congrArg M.α h)
   · exact Or.inl (by rw [h, M.α_sq])
 have hinj : Function.Injective q35 := by
  intro qvg qnt h
  ext d
  have hout : qvg.1 (zb M.α d).out = qnt.1 (zb M.α d).out :=
   congrFun h (zb M.α d)
  have hsc : M.α.SameCycle d (zb M.α d).out :=
   (qa M.α d _).mp (Quotient.out_eq (zb M.α d)).symm
  rcases qtk d _ hsc with h1 | h1
  · rw [h1] at hout; exact hout
  · rw [h1, qvg.2 d, qnt.2 d] at hout; linarith
 have q7s : Fintype.card (zr M.α) = M.E := by
  have hsum : Fintype.card D = ∑ e : zr M.α,
    (Finset.univ.filter fun d : D => zb M.α d = e).card := by
   simpa using (Finset.card_eq_sum_card_fiberwise (f := zb M.α)
    (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _))
  have q7t : ∀ e : zr M.α,
    (Finset.univ.filter fun d : D => zb M.α d = e).card = 2 := by
   intro e
   have hset : (Finset.univ.filter fun d : D => zb M.α d = e) = {e.out, M.α e.out} := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
     Finset.mem_singleton]
    constructor
    ·
     intro hd
     have hsc : M.α.SameCycle e.out d :=
      (qa M.α _ d).mp ((Quotient.out_eq e).trans hd.symm)
     exact qtk e.out d hsc
    ·
     rintro (rfl | rfl)
     · exact Quotient.out_eq e
     · rw [qew]; exact Quotient.out_eq e
   rw [hset, Finset.card_insert_of_notMem (by simp [(M.α_ne e.out).symm]), Finset.card_singleton]
  simp_rw [q7t, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  have h2E := M.qad
  omega
 calc
  Module.finrank ℝ (C1 M)
   ≤ Module.finrank ℝ (zr M.α → ℝ) := LinearMap.finrank_le_finrank_of_injective hinj
  _ = Fintype.card (zr M.α) := by simp
  _ = M.E := q7s
def qae (d : D) : C1 M :=
 ⟨fun x => (if x = d then 1 else 0) - (if x = M.α d then 1 else 0), fun x => by
  have h1 : M.α x = d ↔ x = M.α d :=
   ⟨fun h => by rw [← h, M.α_sq], fun h => by rw [h, M.α_sq]⟩
  have h2 : M.α x = M.α d ↔ x = d := M.α.injective.eq_iff
  simp only [h1, h2]; ring⟩
lemma qbm (d : D) (v : M.Vert) :
  bdry M (qae M d) v = (if M.src d = v then 1 else 0) - (if M.dst d = v then 1 else 0) := by
 change ∑ x ∈ Finset.univ.filter (fun x => M.src x = v),
   ((if x = d then (1 : ℝ) else 0) - (if x = M.α d then 1 else 0)) = _
 rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
 simp only [Finset.mem_filter, Finset.mem_univ, true_and, DartMap.dst]
 rfl
lemma qhr (qam : M.z4) :
  M.V - 1 ≤ Module.finrank ℝ (LinearMap.range (bdry M)) := by
 obtain ⟨qk⟩ := qam.1
 let qcc := M.src qk
 let qqc : (M.Vert → ℝ) →ₗ[ℝ] ℝ :=
  {
   toFun := fun f => ∑ v : M.Vert, f v
   map_add' := fun _ _ => Finset.sum_add_distrib
   map_smul' := fun r f => by simpa using (Finset.mul_sum Finset.univ f r).symm }
 have qzp : ∀ {u v : M.Vert}, M.graph.Walk u v → ∃ c : C1 M,
   bdry M c = fun x => (if u = x then (1 : ℝ) else 0) - (if v = x then 1 else 0) := by
  intro u v w
  induction w with
  | nil => exact ⟨0, by ext x; simp⟩
  | @cons a b c hadj _ ih =>
   obtain ⟨_, e, hes, het⟩ := hadj
   obtain ⟨qvg, qv2⟩ := ih
   refine ⟨qae M e + qvg, ?_⟩
   ext x
   rw [map_add, Pi.add_apply, qbm, qv2, hes, het]
   ring
 have hle : LinearMap.ker qqc ≤ LinearMap.range (bdry M) := by
  intro f hf
  have zbw : ∑ v : M.Vert, f v = 0 := LinearMap.mem_ker.mp hf
  have qr8 : ∀ v : M.Vert, ∃ c : C1 M,
    bdry M c = fun x => (if qcc = x then (1 : ℝ) else 0) - (if v = x then 1 else 0) :=
   fun v => let ⟨w⟩ := qam.2 qcc v; qzp w
  choose cs hcs using qr8
  refine ⟨∑ v : M.Vert, (- f v) • cs v, ?_⟩
  rw [map_sum]
  ext x
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, hcs]
  calc
   ∑ v : M.Vert, (-f v) * ((if qcc = x then (1 : ℝ) else 0) - (if v = x then 1 else 0))
    = (∑ v : M.Vert, (-f v) * (if qcc = x then (1 : ℝ) else 0)) -
     (∑ v : M.Vert, (-f v) * (if v = x then (1 : ℝ) else 0)) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun v _ => by ring
   _ = (-(∑ v : M.Vert, f v)) * (if qcc = x then (1 : ℝ) else 0) - (-f x) := by
      congr 1
      · rw [← Finset.sum_mul, Finset.sum_neg_distrib]
      · simp
   _ = f x := by rw [zbw]; ring
 have qr9 : Function.Surjective qqc := fun r => by
  refine ⟨fun x => if x = qcc then r else 0, ?_⟩
  change ∑ x : M.Vert, (if x = qcc then r else 0) = r
  simp
 have qup : LinearMap.range qqc = ⊤ := LinearMap.range_eq_top.mpr qr9
 have hrk := LinearMap.finrank_range_add_finrank_ker qqc
 rw [qup, finrank_top] at hrk
 have ze1 : Module.finrank ℝ (M.Vert → ℝ) = M.V := by
  rw [DartMap.V, qd]; simp
 have ze2 : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
 have ze3 : Module.finrank ℝ (LinearMap.ker qqc) ≤
   Module.finrank ℝ (LinearMap.range (bdry M)) := Submodule.finrank_mono hle
 omega
theorem qcg (hg0 : M.qj)
  (c : D → ℝ) (q36 : ∀ d, c (M.α d) = - c d)
  (qsa : ∀ v : M.Vert, ∑ d ∈ Finset.univ.filter (fun d => M.src d = v), c d = 0) :
  ∃ g : M.Face → ℝ, ∀ d : D, g (M.face d) - g (M.face (M.α d)) = c d := by
 have hle : LinearMap.range (cobdry M) ≤ LinearMap.ker (bdry M) := by
  rintro _ ⟨g, rfl⟩
  exact LinearMap.mem_ker.mpr (qr7 M g)
 have zbx := LinearMap.finrank_range_add_finrank_ker (cobdry M)
 have zeg := LinearMap.finrank_range_add_finrank_ker (bdry M)
 have ze4 : Module.finrank ℝ (M.Face → ℝ) = M.F := by
  rw [DartMap.F, qd]; simp
 have za2 := qf7 M hg0.1
 have hC1 := ql4 M
 have q7u := qhr M hg0.1
 have zeh : 1 ≤ M.V := by
  obtain ⟨qk⟩ := hg0.1.1
  rw [DartMap.V, qd]
  exact Fintype.card_pos_iff.mpr ⟨M.src qk⟩
 have zei := hg0.2
 have q37 : Module.finrank ℝ (LinearMap.ker (bdry M)) ≤
   Module.finrank ℝ (LinearMap.range (cobdry M)) := by omega
 have heq : LinearMap.range (cobdry M) = LinearMap.ker (bdry M) :=
  Submodule.eq_of_le_of_finrank_le hle q37
 have hmem : (⟨c, q36⟩ : C1 M) ∈ LinearMap.range (cobdry M) := by
  rw [heq]
  exact LinearMap.mem_ker.mpr (funext qsa)
 obtain ⟨g, hg⟩ := hmem
 exact ⟨g, fun d => congrArg (fun x : C1 M => x.1 d) hg⟩
end Homology
section TriangulationStar
variable {D : Type} [Fintype D] (T : DartMap D)
def qs (v : T.Vert) : ℕ :=
 (Finset.univ.filter fun d : D => T.src d = v).card
def qaj (v : T.Vert) (f : T.Face) : Prop :=
 ∃ d : D, T.src d = v ∧ T.face d = f
lemma z8 (v : T.Vert) : 0 < T.qs v := by
 induction v using Quotient.ind with
 | _ d =>
  change 0 < T.qs (T.src d)
  exact Finset.card_pos.mpr ⟨d, by simp⟩
lemma qt (d : D) :
  (T.σ ^ T.qs (T.src d)) d = d ∧
  ∀ k : ℕ, 0 < k → k < T.qs (T.src d) → (T.σ ^ k) d ≠ d := by
 obtain ⟨k, hk0, hkeq, hkmin⟩ := zk T.σ (Equiv.Perm.SameCycle.refl T.σ d)
 have hmul : ∀ q : ℕ, (T.σ ^ (k * q)) d = d := by
  intro q; induction q with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hkeq, ih]
 have hbij : (Finset.univ.filter fun x : D => T.src x = T.src d) =
   (Finset.range k).image (fun i => (T.σ ^ i) d) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
  constructor
  ·
   intro hx
   have qbz : T.σ.SameCycle d x := ((qa T.σ x d).mp hx).symm
   obtain ⟨m, _, hm⟩ := q2 T.σ qbz
   refine ⟨m % k, Nat.mod_lt m hk0, ?_⟩
   rw [← hm]
   conv_rhs => rw [← Nat.div_add_mod m k, add_comm, pow_add, Equiv.Perm.mul_apply, hmul]
  ·
   rintro ⟨i, _, rfl⟩
   exact q6 T.σ i d
 have hinj : Set.InjOn (fun i => (T.σ ^ i) d) (Finset.range k : Set ℕ) := by
  intro i hi j hj hij
  simp only [Finset.coe_range, Set.mem_Iio] at hi hj
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  ·
   have qhn : (T.σ ^ (j - i)) d = d := by
    apply (T.σ ^ i).injective
    rw [← Equiv.Perm.mul_apply, ← pow_add, show i + (j - i) = j by omega]
    exact hij.symm
   exact (hkmin (j - i) (by omega) (by omega)).1 qhn
  ·
   have qhn : (T.σ ^ (i - j)) d = d := by
    apply (T.σ ^ j).injective
    rw [← Equiv.Perm.mul_apply, ← pow_add, show j + (i - j) = i by omega]
    exact hij
   exact (hkmin (i - j) (by omega) (by omega)).1 qhn
 have qdu : T.qs (T.src d) = k := by
  dsimp only [qs]
  rw [hbij, Finset.card_image_of_injOn hinj, Finset.card_range]
 rw [qdu]
 exact ⟨hkeq, fun j hj0 hjk => (hkmin j hj0 hjk).1⟩
lemma ql (d : D) {i j : ℕ}
  (hi : i < T.qs (T.src d)) (hj : j < T.qs (T.src d)) :
  (T.σ ^ i) d = (T.σ ^ j) d ↔ i = j := by
 constructor
 ·
  intro heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  ·
   have qhn : (T.σ ^ (j - i)) d = d := by
    apply (T.σ ^ i).injective
    rw [← Equiv.Perm.mul_apply, ← pow_add, show i + (j - i) = j by omega]
    exact heq.symm
   exact (T.qt d).2 (j - i) (by omega) (by omega) qhn
  ·
   have qhn : (T.σ ^ (i - j)) d = d := by
    apply (T.σ ^ j).injective
    rw [← Equiv.Perm.mul_apply, ← pow_add, show j + (i - j) = i by omega]
    exact heq
   exact (T.qt d).2 (i - j) (by omega) (by omega) qhn
 · rintro rfl; rfl
omit [Fintype D] in
lemma qk1 (hT : T.q8) (d : D) : T.φ (T.φ (T.φ d)) = d := by
 have h := hT.2.2 d
 simpa [pow_succ', Equiv.Perm.mul_apply] using h
omit [Fintype D] in
lemma qdd (hT : T.q8) (d : D) : (T.φ ^ 2) (T.σ d) = T.α d := by
 have h1 : T.φ (T.α d) = T.σ d := by simp [DartMap.φ, T.α_sq]
 rw [← h1, ← Equiv.Perm.mul_apply, ← pow_succ]
 exact hT.2.2 (T.α d)
lemma qru (hT : T.q8) (hV3 : 3 ≤ T.V) (f : T.Face) :
  T.qr f = 3 := by
 have hge := T.qb0 hT.1.1 hT.2.1 hV3 f
 induction f using Quotient.ind with
 | _ d =>
  change T.qr (T.face d) = 3
  change 3 ≤ T.qr (T.face d) at hge
  by_contra hne
  have hgt : 3 < T.qr (T.face d) := by omega
  exact (T.q5 d).2 3 (by omega) hgt (hT.2.2 d)
lemma qat (hT : T.q8) (d x : D) (hx : T.face x = T.face d) :
  x = d ∨ x = T.φ d ∨ x = (T.φ ^ 2) d := by
 have qbz : T.φ.SameCycle d x := ((qa T.φ x d).mp hx).symm
 obtain ⟨m, _, hm⟩ := q2 T.φ qbz
 have hmul : ∀ q : ℕ, (T.φ ^ (3 * q)) d = d := by
  intro q; induction q with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hT.2.2 d, ih]
 have hmod : (T.φ ^ (m % 3)) d = x := by
  rw [← hm]
  conv_rhs => rw [← Nat.div_add_mod m 3, add_comm, pow_add, Equiv.Perm.mul_apply, hmul]
 have hlt : m % 3 < 3 := Nat.mod_lt m (by omega)
 interval_cases h : m % 3
 · left; simpa [h] using hmod.symm
 · right; left; simpa [h] using hmod.symm
 · right; right; simpa [h] using hmod.symm
omit [Fintype D] in
lemma qd1 (hT : T.q8) (d : D) :
  T.src d ≠ T.dst d ∧ T.dst d ≠ T.dst (T.φ d) ∧ T.dst (T.φ d) ≠ T.src d := by
 have h1 : T.src d ≠ T.dst d := hT.2.1.1 d
 have h2 : T.src (T.φ d) ≠ T.dst (T.φ d) := hT.2.1.1 (T.φ d)
 rw [T.src_φ] at h2
 have h3 : T.src ((T.φ ^ 2) d) ≠ T.dst ((T.φ ^ 2) d) := hT.2.1.1 ((T.φ ^ 2) d)
 have hs2 : T.src ((T.φ ^ 2) d) = T.dst (T.φ d) := by
  rw [← T.src_φ (T.φ d)]; rfl
 have ht2 : T.dst ((T.φ ^ 2) d) = T.src d := by
  rw [← T.src_φ ((T.φ ^ 2) d)]
  have : T.φ ((T.φ ^ 2) d) = d := by rw [← Equiv.Perm.mul_apply, ← pow_succ']; exact hT.2.2 d
  rw [this]
 rw [hs2, ht2] at h3
 exact ⟨h1, h2, h3⟩
lemma qnk (hT : T.q8) (d : D) : T.face d ≠ T.face (T.α d) := by
 intro heq
 rcases qat T hT d (T.α d) heq.symm with h | h | h
 · exact T.α_ne d h
 ·
  have hsrc := congrArg T.src h
  rw [T.src_φ] at hsrc
  have hdst := congrArg T.dst h
  have h1 : T.dst (T.α d) = T.src d := by simp [DartMap.dst, T.α_sq]
  rw [h1] at hdst
  exact (qd1 T hT d).2.2 hdst.symm
 ·
  have hsrc := congrArg T.src h
  have hs2 : T.src ((T.φ ^ 2) d) = T.dst (T.φ d) := by rw [← T.src_φ (T.φ d)]; rfl
  rw [hs2] at hsrc
  exact (qd1 T hT d).2.1 hsrc
lemma qb9 (hT : T.q8) (v : T.Vert) : 2 ≤ T.qs v := by
 induction v using Quotient.ind with
 | _ d =>
  change 2 ≤ T.qs (T.src d)
  have hpos := T.z8 (T.src d)
  by_contra hlt
  have h1 : T.qs (T.src d) = 1 := by omega
  have hσd : T.σ d = d := by simpa [h1] using (T.qt d).1
  have hα : (T.φ ^ 2) d = T.α d := by simpa [hσd] using qdd T hT d
  have qlb : T.src (T.φ d) = T.dst (T.φ d) := by
   rw [T.src_φ, ← T.src_φ (T.φ d)]
   change T.dst d = T.src ((T.φ ^ 2) d)
   rw [hα]; rfl
  exact hT.2.1.1 (T.φ d) qlb
lemma qcq (hT : T.q8) (hV4 : 4 ≤ T.V) (v : T.Vert) :
  3 ≤ T.qs v := by
 induction v using Quotient.ind with
 | _ qk =>
  change 3 ≤ T.qs (T.src qk)
  have hge2 := qb9 T hT (T.src qk)
  by_contra hlt
  have h2 : T.qs (T.src qk) = 2 := by omega
  let qe := T.σ qk
  have zej : qe ≠ qk := (T.qt qk).2 1 (by omega) (by omega)
  have q7v : T.σ qe = qk := by
   have h := (T.qt qk).1
   rw [h2] at h; simpa [qe, pow_succ', Equiv.Perm.mul_apply] using h
  let qqd := T.φ qk
  let qf8 := T.φ qe
  have qsb : (T.φ ^ 2) qk = T.α qe := by
   simpa [q7v] using qdd T hT qe
  have qsc : (T.φ ^ 2) qe = T.α qk := by
   simpa [qe] using qdd T hT qk
  have q2b : qqd = T.α qf8 := by
   apply hT.2.1.2
   ·
    rw [T.src_φ]
    change T.dst qk = T.dst qf8
    rw [← T.src_φ qf8]
    change T.dst qk = T.src ((T.φ ^ 2) qe)
    rw [qsc]; rfl
   ·
    change T.dst qqd = T.src (T.α (T.α qf8))
    rw [T.α_sq, T.src_φ, ← T.src_φ qqd]
    change T.src ((T.φ ^ 2) qk) = T.dst qe
    rw [qsb]; rfl
  have qzq : T.σ (T.α qk) = qqd := by simp [qqd, DartMap.φ]
  have q7w : T.σ qqd = T.α qk := by
   rw [q2b]; change T.φ qf8 = T.α qk
   exact qsc
  have qzr : T.σ (T.α qe) = qf8 := by simp [qf8, DartMap.φ]
  have q7x : T.σ qf8 = T.α qe := by
   have q7y : qf8 = T.α qqd := by rw [q2b, T.α_sq]
   rw [q7y]; change T.φ qqd = T.α qe
   exact qsb
  have qv3 : ∀ {a b : D}, T.σ a = b → T.σ b = a → ∀ x : D, T.src x = T.src a → x = a ∨ x = b := by
   intro a b hab hba x hx
   obtain ⟨m, _, hm⟩ := q2 T.σ ((qa T.σ x a).mp hx).symm
   have hpow : ∀ n : ℕ, (T.σ ^ n) a = a ∨ (T.σ ^ n) a = b := by
    intro n; induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
     rw [pow_succ', Equiv.Perm.mul_apply]
     rcases ih with h | h
     · exact Or.inr (by rw [h, hab])
     · exact Or.inl (by rw [h, hba])
   rw [← hm]; exact hpow m
  have qkf : ∀ {a b : T.Vert}, T.graph.Walk a b →
    (a = T.src qk ∨ a = T.dst qk ∨ a = T.dst qe) →
    (b = T.src qk ∨ b = T.dst qk ∨ b = T.dst qe) := by
   intro a b w
   induction w with
   | nil => exact id
   | @cons u z _ hadj _ ih =>
    intro hu; apply ih
    obtain ⟨_, x, hxu, hxz⟩ := hadj
    rcases hu with rfl | rfl | rfl
    ·
     rcases qv3 (rfl : T.σ qk = qe) q7v x hxu with rfl | rfl
     · exact Or.inr (Or.inl hxz.symm)
     · exact Or.inr (Or.inr hxz.symm)
    ·
     rcases qv3 qzq q7w x hxu with rfl | rfl
     · exact Or.inl (by simpa [DartMap.dst, T.α_sq] using hxz.symm)
     ·
      right; right
      rw [← hxz, ← T.src_φ qqd]
      change T.src ((T.φ ^ 2) qk) = T.dst qe
      rw [qsb]; rfl
    ·
     rcases qv3 qzr q7x x hxu with rfl | rfl
     ·
      left
      rw [← hxz]; change T.src (T.α (T.α qe)) = T.src qk
      rw [T.α_sq]; exact T.src_σ qk
     ·
      right; left
      rw [← hxz, ← T.src_φ qf8]
      change T.src ((T.φ ^ 2) qe) = T.dst qk
      rw [qsc]; rfl
  have hall : ∀ u : T.Vert, u = T.src qk ∨ u = T.dst qk ∨ u = T.dst qe := fun u =>
   let ⟨w⟩ := hT.1.1.2 (T.src qk) u; qkf w (Or.inl rfl)
  have hV3 : T.V ≤ 3 := by
   rw [DartMap.V, qd]
   have hsub : (Finset.univ : Finset T.Vert) ⊆ {T.src qk, T.dst qk, T.dst qe} := by
    intro u _; simp [hall u]
   have hle := Finset.card_le_card hsub
   have hle3 : ({T.src qk, T.dst qk, T.dst qe} : Finset T.Vert).card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (by
     have : ({T.dst qk, T.dst qe} : Finset T.Vert).card ≤ 2 := Finset.card_le_two
     omega)
   simpa [Vert] using hle.trans hle3
  omega
lemma z6 (hT : T.q8) (qk : D) {r s : ℕ}
  (hr : r < T.qs (T.src qk)) (hs : s < T.qs (T.src qk))
  (heq : T.dst ((T.σ ^ r) qk) = T.dst ((T.σ ^ s) qk)) : r = s := by
 have hd : (T.σ ^ r) qk = (T.σ ^ s) qk :=
  hT.2.1.2 _ _ ((q6 T.σ r qk).trans (q6 T.σ s qk).symm) heq
 exact (T.ql qk hr hs).mp hd
lemma zq (hT : T.q8) (qk : D) {r s : ℕ}
  (hr : r < T.qs (T.src qk)) (hs : s < T.qs (T.src qk))
  (heq : T.face ((T.σ ^ r) qk) = T.face ((T.σ ^ s) qk)) : r = s := by
 rcases qat T hT ((T.σ ^ s) qk) ((T.σ ^ r) qk) heq with h | h | h
 · exact (T.ql qk hr hs).mp h
 ·
  exfalso
  have hsrc : T.src ((T.σ ^ r) qk) = T.dst ((T.σ ^ s) qk) := by rw [h, T.src_φ]
  rw [T.q4 r qk, ← T.q4 s qk] at hsrc
  exact hT.2.1.1 ((T.σ ^ s) qk) hsrc
 ·
  exfalso
  have hsrc : T.src ((T.σ ^ r) qk) = T.dst (T.φ ((T.σ ^ s) qk)) := by
   rw [h, ← T.src_φ (T.φ ((T.σ ^ s) qk))]; rfl
  rw [T.q4 r qk, ← T.q4 s qk] at hsrc
  exact (qd1 T hT ((T.σ ^ s) qk)).2.2 hsrc.symm
lemma qhs (hT : T.q8) (qk : D) (u : T.Vert) :
  T.graph.Adj (T.src qk) u ↔ ∃ r < T.qs (T.src qk), u = T.dst ((T.σ ^ r) qk) := by
 constructor
 ·
  rintro ⟨_, d, hds, hdt⟩
  have qbz : T.σ.SameCycle qk d := ((qa T.σ d qk).mp hds).symm
  obtain ⟨m, _, hm⟩ := q2 T.σ qbz
  let k := T.qs (T.src qk)
  have hper := (T.qt qk).1
  have hmul : ∀ q : ℕ, (T.σ ^ (k * q)) qk = qk := by
   intro q; induction q with
   | zero => simp
   | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hper, ih]
  have hmod : (T.σ ^ (m % k)) qk = d := by
   rw [← hm]
   conv_rhs => rw [← Nat.div_add_mod m k, add_comm, pow_add, Equiv.Perm.mul_apply, hmul]
  exact ⟨m % k, Nat.mod_lt m (T.z8 (T.src qk)), by rw [← hdt, hmod]⟩
 ·
  rintro ⟨r, _, rfl⟩
  refine ⟨?_, (T.σ ^ r) qk, T.q4 r qk, rfl⟩
  rw [← T.q4 r qk]
  exact hT.2.1.1 ((T.σ ^ r) qk)
lemma zm (hT : T.q8) (qk : D) (r : ℕ) (v : T.Vert) :
  T.qaj v (T.face ((T.σ ^ (r + 1)) qk)) ↔
   v = T.src qk ∨ v = T.dst ((T.σ ^ r) qk) ∨ v = T.dst ((T.σ ^ (r + 1)) qk) := by
 let dr := (T.σ ^ r) qk
 let dr1 := (T.σ ^ (r + 1)) qk
 have hdr1 : dr1 = T.σ dr := by simp [dr, dr1, pow_succ', Equiv.Perm.mul_apply]
 have hφ2 : (T.φ ^ 2) dr1 = T.α dr := by rw [hdr1]; exact qdd T hT dr
 constructor
 ·
  rintro ⟨x, rfl, hxf⟩
  rcases qat T hT dr1 x hxf with rfl | rfl | rfl
  · exact Or.inl (q6 T.σ (r + 1) qk)
  · exact Or.inr (Or.inr (T.src_φ dr1))
  · rw [hφ2]; exact Or.inr (Or.inl rfl)
 ·
  rintro (rfl | rfl | rfl)
  · exact ⟨dr1, q6 T.σ (r + 1) qk, rfl⟩
  · exact ⟨(T.φ ^ 2) dr1, by rw [hφ2]; rfl, q6 T.φ 2 dr1⟩
  · exact ⟨T.φ dr1, T.src_φ dr1, T.face_φ dr1⟩
lemma qer (qk : D) (f : T.Face) :
  T.qaj (T.src qk) f ↔ ∃ r < T.qs (T.src qk), f = T.face ((T.σ ^ r) qk) := by
 constructor
 ·
  rintro ⟨d, hds, rfl⟩
  have qbz : T.σ.SameCycle qk d := ((qa T.σ d qk).mp hds).symm
  obtain ⟨m, _, hm⟩ := q2 T.σ qbz
  let k := T.qs (T.src qk)
  have hper := (T.qt qk).1
  have hmul : ∀ q : ℕ, (T.σ ^ (k * q)) qk = qk := by
   intro q; induction q with
   | zero => simp
   | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hper, ih]
  have hmod : (T.σ ^ (m % k)) qk = d := by
   rw [← hm]
   conv_rhs => rw [← Nat.div_add_mod m k, add_comm, pow_add, Equiv.Perm.mul_apply, hmul]
  exact ⟨m % k, Nat.mod_lt m (T.z8 (T.src qk)), by rw [hmod]⟩
 ·
  rintro ⟨r, _, rfl⟩
  exact ⟨(T.σ ^ r) qk, q6 T.σ r qk, rfl⟩
theorem qey (hT : T.q8) (hV4 : 4 ≤ T.V) (qk : D) :
  ∃ i : ℕ, 1 ≤ i ∧ i < T.qs (T.src qk) - 1 ∧
   ∀ j : ℕ, j ≤ T.qs (T.src qk) - 1 →
    T.graph.Adj (T.dst ((T.σ ^ i) qk)) (T.dst ((T.σ ^ j) qk)) →
    j + 1 = i ∨ i + 1 = j := by
 let qcc := T.src qk
 have zby : 3 ≤ T.qs (T.src qk) := qcq T hT hV4 (T.src qk)
 let k := T.qs (T.src qk) - 1
 have q7z : k = T.qs (T.src qk) - 1 := rfl
 have hk2 : 2 ≤ k := by omega
 let d : ℕ → D := fun r => (T.σ ^ r) qk
 let w : ℕ → T.Vert := fun r => T.dst (d r)
 let h : ℕ → T.Face := fun r => T.face (d r)
 let Bad : ℕ → ℕ → Prop := fun a b =>
  a < b ∧ b ≤ k ∧ a + 2 ≤ b ∧ ¬ (a = 0 ∧ b = k) ∧ T.graph.Adj (w a) (w b)
 by_cases hex : ∃ m : ℕ, ∃ a b : ℕ, b - a = m ∧ Bad a b
 ·
  let m := Nat.find hex
  obtain ⟨a, b, hba, zek, hbk, ha2b, hnot0k, q38⟩ := Nat.find_spec hex
  have hmin : ∀ a' b', Bad a' b' → m ≤ b' - a' := fun a' b' hbad =>
   Nat.find_min' hex ⟨a', b', rfl, hbad⟩
  refine ⟨a + 1, by omega, by omega, ?_⟩
  intro j hjk qv4
  by_contra qzs
  push Not at qzs
  have zbz : j ≠ a + 1 := fun heq => qv4.ne (by rw [heq])
  have zb0 : j ≠ a := by omega
  have za3 : j ≠ a + 2 := by omega
  by_cases hmid : a + 2 < j ∧ j ≤ b
  ·
   have zb1 : Bad (a + 1) j := ⟨by omega, by omega, by omega, by omega, qv4⟩
   have := hmin (a + 1) j zb1
   omega
  ·
   have hout : j < a ∨ b < j := by omega
   obtain ⟨_, e_ab, qv5, qv6⟩ := q38
   let c : D → ℝ := fun x =>
    (qae T (d a)).1 x + (qae T e_ab).1 x + (qae T (T.α (d b))).1 x
   have q36 : ∀ x, c (T.α x) = - c x := fun x => by
    dsimp only [c]
    rw [(qae T (d a)).2 x, (qae T e_ab).2 x, (qae T (T.α (d b))).2 x]
    ring
   have qsa : ∀ v : T.Vert, ∑ x ∈ Finset.univ.filter (fun x => T.src x = v), c x = 0 := by
    intro v
    dsimp only [c]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    change bdry T (qae T (d a)) v + bdry T (qae T e_ab) v +
     bdry T (qae T (T.α (d b))) v = 0
    rw [qbm, qbm, qbm]
    have h1 : T.src (d a) = qcc := q6 T.σ a qk
    have h2 : T.dst (d a) = w a := rfl
    have h3 : T.src (T.α (d b)) = w b := rfl
    have h4 : T.dst (T.α (d b)) = qcc := by
     change T.src (T.α (T.α (d b))) = qcc
     rw [T.α_sq]; exact T.q4 b qk
    rw [h1, h2, qv5, qv6, h3, h4]
    ring
   obtain ⟨χ, hχ⟩ := qcg T hT.1 c q36 qsa
   have qht : ∀ x : D, χ (T.face x) - χ (T.face (T.σ x)) = c x := fun x => by
    rw [← qax]; exact hχ x
   have zy : ∀ r, w r ≠ qcc := fun r => by
    intro heq; apply hT.2.1.1 (d r)
    exact (q6 T.σ r qk).trans heq.symm
   have zb2 : ∀ r, r ≤ k → c (d r) = (if r = a then 1 else 0) - (if r = b then 1 else 0) := by
    intro r hrk
    have qtl : T.src (d r) = qcc := q6 T.σ r qk
    have hne1 : d r ≠ T.α (d a) := fun heq => zy a (by rw [← qtl, heq]; rfl)
    have hne2 : d r ≠ e_ab := fun heq => zy a (by rw [← qv5, ← heq, qtl])
    have hne3 : d r ≠ T.α e_ab := fun heq => zy b (by rw [← qv6, DartMap.dst, ← heq, qtl])
    have hne4 : d r ≠ T.α (d b) := fun heq => zy b (by rw [← qtl, heq]; rfl)
    have zb3 : d r = d a ↔ r = a := T.ql qk (by omega) (by omega)
    have zb4 : d r = d b ↔ r = b := T.ql qk (by omega) (by omega)
    dsimp only [c, qae]
    rw [T.α_sq]
    simp only [zb3, zb4, hne1, hne2, hne3, hne4, if_false]
    ring
   have q2c : ∀ r, r ≤ k → χ (h r) = χ (h 0) - (if a < r ∧ r ≤ b then 1 else 0) := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ r ih =>
     intro hrk
     have zs : χ (h r) - χ (h (r + 1)) = c (d r) := by
      have q39 : d (r + 1) = T.σ (d r) := by simp [d, pow_succ', Equiv.Perm.mul_apply]
      simpa [h, q39] using qht (d r)
     rw [ih (by omega), zb2 r (by omega)] at zs
     by_cases hra : r = a
     ·
      subst hra
      rw [if_neg (by omega), if_pos rfl, if_neg (by omega)] at zs
      rw [if_pos (by omega)]
      linarith
     ·
      by_cases hrb : r = b
      ·
       subst hrb
       rw [if_pos (by omega), if_neg hra, if_pos rfl] at zs
       rw [if_neg (by omega)]
       linarith
      ·
       by_cases q70 : a < r ∧ r ≤ b
       ·
        rw [if_pos q70, if_neg hra, if_neg hrb] at zs
        rw [if_pos (by omega)]
        linarith
       ·
        rw [if_neg q70, if_neg hra, if_neg hrb] at zs
        rw [if_neg (by omega)]
        linarith
   have qfx : ∀ u : T.Vert, u ≠ qcc → u ≠ w a → u ≠ w b →
     ∀ x y : D, T.src x = u → T.src y = u → χ (T.face x) = χ (T.face y) := by
    intro u hu0 hua hub
    have hc0 : ∀ x : D, T.src x = u → c x = 0 := by
     intro x hxu
     have h1 : x ≠ d a := fun heq => hu0 (by rw [← hxu, heq]; exact q6 T.σ a qk)
     have h2 : x ≠ T.α (d a) := fun heq => hua (by rw [← hxu, heq]; rfl)
     have h3 : x ≠ e_ab := fun heq => hua (by rw [← hxu, heq, qv5])
     have h4 : x ≠ T.α e_ab := fun heq => hub (by rw [← hxu, heq]; exact qv6)
     have h5 : x ≠ T.α (d b) := fun heq => hub (by rw [← hxu, heq]; rfl)
     have h6 : x ≠ d b := fun heq => hu0 (by rw [← hxu, heq]; exact q6 T.σ b qk)
     dsimp only [c, qae]
     rw [T.α_sq]
     simp [h1, h2, h3, h4, h5, h6]
    have ql5 : ∀ x : D, T.src x = u → χ (T.face (T.σ x)) = χ (T.face x) := fun x hx => by
     have := qht x
     rw [hc0 x hx] at this
     linarith
    have qqe : ∀ (n : ℕ) (x : D), T.src x = u → χ (T.face ((T.σ ^ n) x)) = χ (T.face x) := by
     intro n; induction n with
     | zero => intro x _; rfl
     | succ n ih =>
      intro x hx
      rw [pow_succ', Equiv.Perm.mul_apply, ql5 _ ((q6 T.σ n x).trans hx), ih x hx]
    intro x y hx hy
    obtain ⟨n, hn⟩ := (qb T.σ x y).mp
     ((qa T.σ x y).mp (hx.trans hy.symm))
    rw [← hn, qqe n x hx]
   obtain ⟨_, e, hes, het⟩ := qv4
   have qv7 : w (a + 1) ≠ w a := fun heq => by
    have := z6 T hT qk (r := a + 1) (s := a) (by omega) (by omega) heq; omega
   have qv8 : w (a + 1) ≠ w b := fun heq => by
    have := z6 T hT qk (r := a + 1) (s := b) (by omega) (by omega) heq; omega
   have qzt : w j ≠ w a := fun heq => by
    have := z6 T hT qk (r := j) (s := a) (by omega) (by omega) heq; omega
   have qzu : w j ≠ w b := fun heq => by
    have := z6 T hT qk (r := j) (s := b) (by omega) (by omega) heq; omega
   have ze5 : χ (T.face e) = χ (h (a + 1)) := by
    have := qfx (w (a + 1)) (zy (a + 1)) qv7 qv8
     e (T.φ (d (a + 1))) hes (T.src_φ (d (a + 1)))
    simpa [h, T.face_φ] using this
   have ze6 : χ (T.face e) = χ (h j) := by
    have := qfx (w j) (zy j) qzt qzu
     (T.φ e) (T.φ (d j)) (by rw [T.src_φ]; exact het) (T.src_φ (d j))
    simpa [h, T.face_φ] using this
   have hv1 := q2c (a + 1) (by omega)
   have hv2 := q2c j hjk
   rw [if_pos (by omega : a < a + 1 ∧ a + 1 ≤ b)] at hv1
   rw [if_neg (by omega : ¬ (a < j ∧ j ≤ b))] at hv2
   linarith
 ·
  push Not at hex
  refine ⟨1, by omega, by omega, ?_⟩
  intro j hjk hadj1
  by_contra hnot
  push Not at hnot
  have zel : j ≠ 1 := fun heq => hadj1.ne (by rw [heq])
  have hj3 : 3 ≤ j := by omega
  exact hex (j - 1) 1 j rfl ⟨by omega, hjk, by omega, by omega, hadj1⟩
end TriangulationStar
section TriangulationContraction
variable {D : Type} [Fintype D] (T : DartMap D)
set_option maxHeartbeats 800000 in
theorem qhu (hT : T.q8) (hV4 : 4 ≤ T.V) (qk : D) :
  ∃ (i : ℕ) (m : ℕ) (D' : Type) (_ : Fintype D') (T' : DartMap D') (zo : D'),
   1 ≤ i ∧ i < T.qs (T.src qk) - 1 ∧
   T'.q8 ∧
   T'.V + 1 = T.V ∧
   T'.qs (T'.src zo) - 1 = (T.qs (T.src qk) - 1) - 1 + m ∧
   ∃ (p : T.Vert → T'.Vert) (qF : T.Face → T'.Face),
    p (T.src qk) = T'.src zo ∧
    p (T.dst ((T.σ ^ i) qk)) = T'.src zo ∧
    (∀ a b : T.Vert, p a = p b ↔
     a = b ∨ (a = T.src qk ∧ b = T.dst ((T.σ ^ i) qk)) ∨
     (a = T.dst ((T.σ ^ i) qk) ∧ b = T.src qk)) ∧
    (∀ r, r ≤ i - 1 → T'.dst ((T'.σ ^ r) zo) = p (T.dst ((T.σ ^ r) qk))) ∧
    (∀ r, i + m ≤ r → r ≤ (T.qs (T.src qk) - 1) - 1 + m →
     T'.dst ((T'.σ ^ r) zo) = p (T.dst ((T.σ ^ (r + 1 - m)) qk))) ∧
    qF (T.face qk) = T'.face zo ∧
    (∀ f : T.Face, f ≠ T.face qk → qF f ≠ T'.face zo) ∧
    qF (T.face ((T.σ ^ i) qk)) = T'.face ((T'.σ ^ i) zo) ∧
    qF (T.face ((T.σ ^ (i + 1)) qk)) = T'.face ((T'.σ ^ (i + m)) zo) ∧
    (∀ r, r < i - 1 → qF (T.face ((T.σ ^ (r + 1)) qk)) = T'.face ((T'.σ ^ (r + 1)) zo)) ∧
    (∀ r, i < r → r < T.qs (T.src qk) - 1 →
     qF (T.face ((T.σ ^ (r + 1)) qk)) = T'.face ((T'.σ ^ (r + m)) zo)) ∧
    (∀ qv9 qwa : T.Face, qv9 ≠ T.face ((T.σ ^ i) qk) → qv9 ≠ T.face ((T.σ ^ (i + 1)) qk) →
     qwa ≠ T.face ((T.σ ^ i) qk) → qwa ≠ T.face ((T.σ ^ (i + 1)) qk) →
     qF qv9 = qF qwa → qv9 = qwa) ∧
    (∀ f' : T'.Face, f' ≠ T'.face zo →
     ∃ f : T.Face, f ≠ T.face qk ∧ f ≠ T.face ((T.σ ^ i) qk) ∧
      f ≠ T.face ((T.σ ^ (i + 1)) qk) ∧ qF f = f') ∧
    (∀ a : T.Vert, ∀ f : T.Face, T.qaj a f → T'.qaj (p a) (qF f)) ∧
    (∀ f : T.Face, T.qaj (T.dst ((T.σ ^ i) qk)) f →
     f ≠ T.face qk ∧
     ∃ r, i - 1 ≤ r ∧ r ≤ i - 1 + m ∧ qF f = T'.face ((T'.σ ^ (r + 1)) zo)) := by
 obtain ⟨i, hi1, hik, hcontr⟩ := T.qey hT hV4 qk
 let qcc := T.src qk
 let deg := T.qs (T.src qk)
 have zby : 3 ≤ deg := T.qcq hT hV4 (T.src qk)
 let k := deg - 1
 have q7z : k = deg - 1 := rfl
 let ds : ℕ → D := fun r => (T.σ ^ r) qk
 let w : ℕ → T.Vert := fun r => T.dst (ds r)
 let d := ds i
 let dL := ds (i - 1)
 let dR := ds (i + 1)
 let u := w i
 let eL := T.φ d
 let eR := T.φ dR
 have qwb : T.σ dL = d := by
  change T.σ ((T.σ ^ (i - 1)) qk) = (T.σ ^ i) qk
  rw [← Equiv.Perm.mul_apply, ← pow_succ', show i - 1 + 1 = i by omega]
 have qzv : T.σ d = dR := by
  change T.σ ((T.σ ^ i) qk) = (T.σ ^ (i + 1)) qk
  rw [← Equiv.Perm.mul_apply, ← pow_succ']
 have qc3 : ∀ r, T.src (ds r) = qcc := fun r => T.q4 r qk
 have zy : ∀ r, w r ≠ qcc := fun r heq => hT.2.1.1 (ds r) ((qc3 r).trans heq.symm)
 have qqf : (T.φ ^ 2) d = T.α dL := by rw [← qwb]; exact T.qdd hT dL
 have qkj : (T.φ ^ 2) dR = T.α d := by rw [← qzv]; exact T.qdd hT d
 have qg9 : T.src d = qcc := qc3 i
 have qqg : T.dst d = u := rfl
 have qjg : T.src (T.α d) = u := rfl
 have qlf : T.dst (T.α d) = qcc := by
  change T.src (T.α (T.α d)) = qcc; rw [T.α_sq]; exact qg9
 have qfd : T.src eL = u := T.src_φ d
 have ql6 : T.dst eL = w (i - 1) := by
  rw [← T.src_φ eL]; change T.src ((T.φ ^ 2) d) = w (i - 1); rw [qqf]; rfl
 have qbt : T.src (T.α eL) = w (i - 1) := ql6
 have qqh : T.dst (T.α eL) = u := by
  change T.src (T.α (T.α eL)) = u; rw [T.α_sq]; exact qfd
 have qhv : T.src eR = w (i + 1) := T.src_φ dR
 have qsd : T.dst eR = u := by
  rw [← T.src_φ eR]; change T.src ((T.φ ^ 2) dR) = u; rw [qkj]; rfl
 have qb1 : T.src (T.α eR) = u := qsd
 have qcv : T.dst (T.α eR) = w (i + 1) := by
  change T.src (T.α (T.α eR)) = w (i + 1); rw [T.α_sq]; exact qhv
 have qfy : u ≠ qcc := zy i
 have qgk : w (i - 1) ≠ qcc := zy (i - 1)
 have qjh : w (i + 1) ≠ qcc := zy (i + 1)
 have qcz : w (i - 1) ≠ u := fun h => by
  have := T.z6 hT qk (r := i - 1) (s := i) (by omega) (by omega) h; omega
 have qeb : w (i + 1) ≠ u := fun h => by
  have := T.z6 hT qk (r := i + 1) (s := i) (by omega) (by omega) h; omega
 have qgl : w (i - 1) ≠ w (i + 1) := fun h => by
  have := T.z6 hT qk (r := i - 1) (s := i + 1) (by omega) (by omega) h; omega
 have qtm : eL ≠ d := fun h => qfy (qfd.symm.trans ((congrArg T.src h).trans qg9))
 have qe4 : eL ≠ T.α d := fun h => qgk (ql6.symm.trans ((congrArg T.dst h).trans qlf))
 have q6y : T.α eL ≠ d := fun h => qgk (qbt.symm.trans ((congrArg T.src h).trans qg9))
 have qk2 : T.α eL ≠ T.α d := fun h => qcz (qbt.symm.trans ((congrArg T.src h).trans qjg))
 have qop : eR ≠ d := fun h => qjh (qhv.symm.trans ((congrArg T.src h).trans qg9))
 have quq : eR ≠ T.α d := fun h => qeb (qhv.symm.trans ((congrArg T.src h).trans qjg))
 have qd2 : T.α eR ≠ d := fun h => qfy (qb1.symm.trans ((congrArg T.src h).trans qg9))
 have qhw : T.α eR ≠ T.α d := fun h => qjh (qcv.symm.trans ((congrArg T.dst h).trans qlf))
 have qji : eR ≠ eL := fun h => qeb (qhv.symm.trans ((congrArg T.src h).trans qfd))
 have qgx : eR ≠ T.α eL := fun h =>
  qgl (qbt.symm.trans ((congrArg T.src h).symm.trans qhv))
 have qd3 : T.α eR ≠ eL := fun h => qgl (ql6.symm.trans ((congrArg T.dst h).symm.trans qcv))
 have qcn : T.α eR ≠ T.α eL := fun h => qcz (qbt.symm.trans ((congrArg T.src h).symm.trans qb1))
 have ql7 : T.σ (T.α d) = eL := by simp [eL, DartMap.φ]
 have qtn : T.σ (T.α eR) = T.α d := by
  have : T.σ (T.α eR) = T.φ eR := rfl
  rw [this]; change (T.φ ^ 2) dR = T.α d; exact qkj
 have hdu3 : 3 ≤ T.qs u := T.qcq hT hV4 u
 let m := T.qs u - 3
 have q71 : T.qs u = m + 3 := by omega
 let ys : ℕ → D := fun t => (T.σ ^ t) (T.α d)
 have q4a : ys 0 = T.α d := rfl
 have qur : ys 1 = eL := by simpa [ys] using ql7
 have qdp : ys (m + 2) = T.α eR := by
  apply T.σ.injective
  have h1 : T.σ (ys (m + 2)) = (T.σ ^ (m + 3)) (T.α d) := by
   simp [ys, pow_succ', Equiv.Perm.mul_apply]
  rw [h1, ← q71, show u = T.src (T.α d) from rfl, (T.qt (T.α d)).1, qtn]
 have qec : ∀ x : D, T.src x ≠ u → T.dst x ≠ u →
   x ≠ d ∧ x ≠ T.α d ∧ x ≠ eL ∧ x ≠ T.α eL ∧ x ≠ eR ∧ x ≠ T.α eR := by
  intro x hxs hxt
  refine ⟨fun h => hxt (h ▸ qqg), fun h => hxs (h ▸ qjg),
   fun h => hxs (h ▸ qfd), fun h => hxt (h ▸ qqh),
   fun h => hxt (h ▸ qsd), fun h => hxs (h ▸ qb1)⟩
 have qbu : ∀ r, r ≤ k → r ≠ i →
   ds r ≠ d ∧ ds r ≠ T.α d ∧ ds r ≠ eL ∧ ds r ≠ T.α eL ∧ ds r ≠ eR ∧ ds r ≠ T.α eR := by
  intro r hrk hri
  apply qec
  · rw [qc3]; exact qfy.symm
  · intro h; exact hri (T.z6 hT qk (by omega) (by omega) h)
 have ql8 : ∀ r, r ≤ k → r ≠ i →
   T.α (ds r) ≠ d ∧ T.α (ds r) ≠ T.α d ∧ T.α (ds r) ≠ eL ∧
   T.α (ds r) ≠ T.α eL ∧ T.α (ds r) ≠ eR ∧ T.α (ds r) ≠ T.α eR := by
  intro r hrk hri
  apply qec
  · intro h; exact hri (T.z6 hT qk (by omega) (by omega) h)
  · change T.src (T.α (T.α (ds r))) ≠ u; rw [T.α_sq, qc3]; exact qfy.symm
 have qfe : ∀ t, 2 ≤ t → t ≤ m + 1 →
   ys t ≠ d ∧ ys t ≠ T.α d ∧ ys t ≠ eL ∧ ys t ≠ T.α eL ∧ ys t ≠ eR ∧ ys t ≠ T.α eR := by
  intro t ht2 htm
  have q72 : T.src (ys t) = u := T.q4 t (T.α d)
  have ql9 : T.dst (ys t) ≠ u := fun h => hT.2.1.1 (ys t) (q72.trans h.symm)
  have hne0 : ys t ≠ T.α d := by
   rw [← q4a]; intro h
   have := (T.ql (T.α d) (i := t) (j := 0) (by change t < T.qs u; omega)
    (by change 0 < T.qs u; omega)).mp h
   omega
  have hne1 : ys t ≠ eL := by
   rw [← qur]; intro h
   have := (T.ql (T.α d) (i := t) (j := 1) (by change t < T.qs u; omega)
    (by change 1 < T.qs u; omega)).mp h
   omega
  have hneL : ys t ≠ T.α eR := by
   rw [← qdp]; intro h
   have := (T.ql (T.α d) (i := t) (j := m + 2) (by change t < T.qs u; omega)
    (by change m + 2 < T.qs u; omega)).mp h
   omega
  exact ⟨fun h => ql9 (h ▸ qqg), hne0, hne1,
   fun h => ql9 (h ▸ qqh), fun h => ql9 (h ▸ qsd), hneL⟩
 have qtf : 4 ≤ Fintype.card D := by
  have hle : Fintype.card T.Vert ≤ Fintype.card D :=
   Fintype.card_le_of_surjective T.src (fun v => by
    induction v using Quotient.ind with | _ x => exact ⟨x, rfl⟩)
  rw [DartMap.V, qd] at hV4
  change 4 ≤ Fintype.card T.Vert at hV4
  omega
 let qh := T.qy d
 obtain ⟨qjj, qr1, zbs, ze7, qp0, q6z, qdq, qoq⟩ :=
  T.qdl d hT.1.1 (hT.2.1.1 d) qtf
 have qav : qh.qj := ⟨qjj, by have := hT.1.2; dsimp only [qh]; omega⟩
 have qwc : 2 ≤ qh.V := by dsimp only [qh]; omega
 let zx : {x : D // x ≠ d ∧ x ≠ T.α d} := ⟨eL, qtm, qe4⟩
 have qzw : qh.src zx = qh.dst zx ∨ ∃ e : {x : D // x ≠ d ∧ x ≠ T.α d},
   e ≠ zx ∧ e ≠ qh.α zx ∧ qh.src e = qh.src zx ∧ qh.dst e = qh.dst zx := by
  right
  have qto := qbu (i - 1) (by omega) (by omega)
  refine ⟨⟨dL, qto.1, qto.2.1⟩, fun h => qto.2.2.1 (congrArg Subtype.val h),
   fun h => qto.2.2.2.1 (congrArg Subtype.val h), ?_, ?_⟩
  ·
   rw [← qdq, ← qdq, qc3 (i - 1), qfd]
   exact (qoq qcc u).mpr (Or.inr (Or.inl ⟨qg9.symm, rfl⟩))
  ·
   change qh.src (qh.α ⟨dL, _⟩) = qh.src (qh.α zx)
   rw [← qdq, ← qdq]; exact congrArg qp0 ql6.symm
 let qi := qh.qw zx
 obtain ⟨qbr, ze, qd4, _⟩ := qh.qcp zx qav qzw qwc
 have q7n : qi.V = qh.V := by
  rw [DartMap.V, DartMap.V, qd, qd, Fintype.card_congr ze]
 have qwd : 2 ≤ qi.V := by omega
 let zu : {x : {y : D // y ≠ d ∧ y ≠ T.α d} // x ≠ zx ∧ x ≠ qh.α zx} :=
  ⟨⟨eR, qop, quq⟩,
   fun h => qji (congrArg Subtype.val h),
   fun h => qgx (congrArg Subtype.val h)⟩
 have qzx : qi.src zu = qi.dst zu ∨
   ∃ e : {x : {y : D // y ≠ d ∧ y ≠ T.α d} // x ≠ zx ∧ x ≠ qh.α zx},
   e ≠ zu ∧ e ≠ qi.α zu ∧ qi.src e = qi.src zu ∧ qi.dst e = qi.dst zu := by
  right
  have qid := ql8 (i + 1) (by omega) (by omega)
  let q73 : {x : {y : D // y ≠ d ∧ y ≠ T.α d} // x ≠ zx ∧ x ≠ qh.α zx} :=
   ⟨⟨T.α dR, qid.1, qid.2.1⟩,
    fun h => qid.2.2.1 (congrArg Subtype.val h),
    fun h => qid.2.2.2.1 (congrArg Subtype.val h)⟩
  refine ⟨q73, fun h => qid.2.2.2.2.1 (congrArg (fun z => z.1.1) h),
   fun h => qid.2.2.2.2.2 (congrArg (fun z => z.1.1) h), ?_, ?_⟩
  ·
   apply ze.injective
   rw [qd4, qd4, ← qdq, ← qdq]
   exact congrArg qp0 qhv.symm
  ·
   apply ze.injective
   change ze (qi.src (qi.α q73)) = ze (qi.src (qi.α zu))
   rw [qd4, qd4, ← qdq, ← qdq]
   change qp0 (T.src (T.α (T.α dR))) = qp0 (T.src (T.α eR))
   rw [T.α_sq, qc3 (i + 1), qb1]
   exact (qoq qcc u).mpr (Or.inr (Or.inl ⟨qg9.symm, rfl⟩))
 let T' := qi.qw zu
 obtain ⟨hg0', qgm, qus, _⟩ := qi.qcp zu qbr qzx qwd
 let D' := {x : {y : {z : D // z ≠ d ∧ z ≠ T.α d} // y ≠ zx ∧ y ≠ qh.α zx} //
  x ≠ zu ∧ x ≠ qi.α zu}
 let val3 : D' → D := fun x => x.1.1.1
 have qan : Function.Injective val3 := fun a b h =>
  Subtype.ext (Subtype.ext (Subtype.ext h))
 let mkD' : ∀ (x : D), (x ≠ d ∧ x ≠ T.α d ∧ x ≠ eL ∧ x ≠ T.α eL ∧ x ≠ eR ∧ x ≠ T.α eR) → D' :=
  fun x hx => ⟨⟨⟨x, hx.1, hx.2.1⟩,
   fun h => hx.2.2.1 (congrArg Subtype.val h),
   fun h => hx.2.2.2.1 (congrArg Subtype.val h)⟩,
   fun h => hx.2.2.2.2.1 (congrArg (fun z => z.1.1) h),
   fun h => hx.2.2.2.2.2 (congrArg (fun z => z.1.1) h)⟩
 have z5 : ∀ x : D',
   val3 x ≠ d ∧ val3 x ≠ T.α d ∧ val3 x ≠ eL ∧ val3 x ≠ T.α eL ∧
   val3 x ≠ eR ∧ val3 x ≠ T.α eR := fun x =>
  ⟨x.1.1.2.1, x.1.1.2.2,
  fun h => x.1.2.1 (Subtype.ext h), fun h => x.1.2.2 (Subtype.ext h),
  fun h => x.2.1 (Subtype.ext (Subtype.ext h)), fun h => x.2.2 (Subtype.ext (Subtype.ext h))⟩
 have qlg : ∀ x : D', val3 (T'.α x) = T.α (val3 x) := fun _ => rfl
 let p : T.Vert → T'.Vert := fun v => qgm.symm (ze.symm (qp0 v))
 have qha : ∀ x : D', p (T.src (val3 x)) = T'.src x := fun x => by
  dsimp only [p, val3]
  rw [qdq, ← qd4, ze.symm_apply_apply, ← qus, qgm.symm_apply_apply]
 have qnx : ∀ x : D', p (T.dst (val3 x)) = T'.dst x := fun x => by
  change p (T.src (T.α (val3 x))) = T'.src (T'.α x)
  rw [← qlg x, qha]
 have qnl : ∀ a b : T.Vert, p a = p b ↔ a = b ∨ (a = qcc ∧ b = u) ∨ (a = u ∧ b = qcc) := by
  intro a b
  have h1 : p a = p b ↔ qp0 a = qp0 b := by
   constructor
   · intro h; exact ze.symm.injective (qgm.symm.injective h)
   · intro h; exact congrArg (fun z => qgm.symm (ze.symm z)) h
  rw [h1, qoq, qg9, qqg]
 have hV' : T'.V + 1 = T.V := by
  have hV3 : T'.V = qi.V := by
   rw [DartMap.V, DartMap.V, qd, qd, Fintype.card_congr qgm]
  have hV1' : qh.V + 1 = T.V := qr1
  omega
 have qgh : T'.zf := by
  constructor
  ·
   intro x qlb
   rw [← qha x, ← qnx x, qnl] at qlb
   have hx := z5 x
   rcases qlb with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
   · exact hT.2.1.1 (val3 x) h
   · exact hx.1 (hT.2.1.2 (val3 x) d (h1.trans qg9.symm) (h2.trans qqg.symm))
   · exact hx.2.1 (hT.2.1.2 (val3 x) (T.α d) (h1.trans qjg.symm) (h2.trans qlf.symm))
  ·
   intro x y hs ht
   rw [← qha x, ← qha y, qnl] at hs
   rw [← qnx x, ← qnx y, qnl] at ht
   have hx := z5 x
   have hy := z5 y
   have qjk : ∀ (a b : D'), T.src (val3 a) = qcc → T.src (val3 b) = u →
     T.dst (val3 a) = T.dst (val3 b) → False := by
    intro a b ha hb qor
    have q4b : T.graph.Adj qcc (T.dst (val3 a)) :=
     ⟨by rw [← ha]; exact hT.2.1.1 (val3 a), val3 a, ha, rfl⟩
    obtain ⟨j, hjd, hjeq⟩ := (T.qhs hT qk _).mp q4b
    have q74 : T.graph.Adj u (w j) :=
     ⟨by dsimp only [w, ds]; rw [← hb, ← hjeq, qor]; exact hT.2.1.1 (val3 b),
      val3 b, hb, qor.symm.trans hjeq⟩
    have zb5 := hcontr j (by omega) q74
    have hbR6 := z5 b
    rcases zb5 with hjL | hjR
    ·
     have q4c : j = i - 1 := by omega
     subst q4c
     exact hbR6.2.2.1 (hT.2.1.2 (val3 b) eL (hb.trans qfd.symm)
      ((qor.symm.trans hjeq).trans ql6.symm))
    ·
     have q4c : j = i + 1 := by omega
     subst q4c
     exact hbR6.2.2.2.2.2 (hT.2.1.2 (val3 b) (T.α eR) (hb.trans qb1.symm)
      ((qor.symm.trans hjeq).trans qcv.symm))
   rcases hs with hs0 | ⟨hs1, hs2⟩ | ⟨hs1, hs2⟩
   ·
    rcases ht with ht0 | ⟨ht1, ht2⟩ | ⟨ht1, ht2⟩
    · exact qan (hT.2.1.2 (val3 x) (val3 y) hs0 ht0)
    ·
     exfalso; exact qjk (T'.α x) (T'.α y) ht1 ht2
      (by simpa [DartMap.dst, qlg, T.α_sq] using hs0)
    ·
     exfalso; exact qjk (T'.α y) (T'.α x) ht2 ht1
      (by simpa [DartMap.dst, qlg, T.α_sq] using hs0.symm)
   ·
    rcases ht with ht0 | ⟨ht1, ht2⟩ | ⟨ht1, ht2⟩
    · exact (qjk x y hs1 hs2 ht0).elim
    · exact (hT.2.1.1 (val3 x) (hs1.trans ht1.symm)).elim
    · exact (hx.1 (hT.2.1.2 (val3 x) d (hs1.trans qg9.symm) (ht1.trans qqg.symm))).elim
   ·
    rcases ht with ht0 | ⟨ht1, ht2⟩ | ⟨ht1, ht2⟩
    · exact (qjk y x hs2 hs1 ht0.symm).elim
    · exact (hx.2.1 (hT.2.1.2 (val3 x) (T.α d) (hs1.trans qjg.symm) (ht1.trans qlf.symm))).elim
    · exact (hT.2.1.1 (val3 x) (hs1.trans ht1.symm)).elim
 have qjl : ∀ z : {y : D // y ≠ d ∧ y ≠ T.α d},
   (qh.σ z).1 =
    if (if T.σ z.1 = d then T.σ (T.α d) else if T.σ z.1 = T.α d then T.σ d else T.σ z.1) = T.α d
    then T.σ d
    else (if T.σ z.1 = d then T.σ (T.α d) else if T.σ z.1 = T.α d then T.σ d else T.σ z.1) := by
  intro z
  change (qac (T.σ * Equiv.swap d (T.α d)) d (T.α d) (T.α_ne d) z).1 = _
  rw [z7]
  have q4d : (T.σ * Equiv.swap d (T.α d)) z.1 = T.σ z.1 := by
   simp [Equiv.swap_apply_of_ne_of_ne z.2.1 z.2.2]
  have zb6 : (T.σ * Equiv.swap d (T.α d)) d = T.σ (T.α d) := by simp
  have q4e : (T.σ * Equiv.swap d (T.α d)) (T.α d) = T.σ d := by simp
  have q60 : T.σ (T.α d) ≠ d := by rw [ql7]; exact qtm
  have qzy : T.σ d ≠ d := by rw [qzv]; exact (qbu (i + 1) (by omega) (by omega)).1
  simp only [q4d, zb6, q4e, if_neg qzy]
  by_cases h1 : T.σ z.1 = d
  · rw [if_pos h1, if_pos h1, if_neg (by rw [ql7]; exact qe4)]
  ·
   rw [if_neg h1, if_neg h1]
   by_cases h2 : T.σ z.1 = T.α d
   · rw [if_pos h2]; simp
   · rw [if_neg h2, if_neg h2]
 have qny : (qh.σ zx).1 = T.σ eL := by
  rw [qjl zx]
  have hne1 : T.σ eL ≠ d := fun h => by
   have : T.src (T.σ eL) = T.src d := congrArg T.src h
   rw [T.src_σ, qfd, qg9] at this; exact qfy this
  have hne2 : T.σ eL ≠ T.α d := by
   rw [← qur, ← q4a]
   change (T.σ ^ 2) (T.α d) ≠ (T.σ ^ 0) (T.α d)
   intro h
   have := (T.ql (T.α d) (i := 2) (j := 0) (by change 2 < T.qs u; omega)
    (by change 0 < T.qs u; omega)).mp h
   omega
  simp [zx, hne1, hne2]
 have qk3 : (qh.σ ⟨T.α eR, qd2, qhw⟩).1 = dR := by
  rw [qjl]
  have h1 : T.σ (T.α eR) = T.α d := qtn
  have h2 : T.α d ≠ d := T.α_ne d
  simp [h1, h2, qzv]
 let zo : D' := mkD' qk (qbu 0 (by omega) (by omega))
 have qgy : ∀ x : D',
   T.σ (val3 x) ≠ d ∧ T.σ (val3 x) ≠ T.α d ∧ T.σ (val3 x) ≠ eL ∧
   T.σ (val3 x) ≠ T.α eL ∧ T.σ (val3 x) ≠ eR ∧ T.σ (val3 x) ≠ T.α eR →
   val3 (T'.σ x) = T.σ (val3 x) := by
  intro x hx
  have h1 : (qh.σ x.1.1).1 = T.σ (val3 x) := by
   rw [qjl]; simp [val3, hx.1, hx.2.1]
  have h2 : (qi.σ x.1).1.1 = T.σ (val3 x) := by
   change ((qac qh.σ zx (qh.α zx) (qh.α_ne zx) x.1).1).1 = _
   have hne1 : qh.σ x.1.1 ≠ zx := fun h => hx.2.2.1 (h1.symm.trans (congrArg Subtype.val h))
   have hne2 : qh.σ x.1.1 ≠ qh.α zx := fun h => hx.2.2.2.1 (h1.symm.trans (congrArg Subtype.val h))
   have qwe : (qac qh.σ zx (qh.α zx) (qh.α_ne zx) x.1).1 = qh.σ x.1.1 := by
    rw [z7]; simp [hne1, hne2]
   rw [qwe, h1]
  have h3 : (T'.σ x).1.1.1 = T.σ (val3 x) := by
   change (((qac qi.σ zu (qi.α zu) (qi.α_ne zu) x).1).1).1 = _
   have hne1 : qi.σ x.1 ≠ zu := fun h => hx.2.2.2.2.1 (h2.symm.trans (congrArg (fun z => z.1.1) h))
   have hne2 : qi.σ x.1 ≠ qi.α zu := fun h => hx.2.2.2.2.2 (h2.symm.trans (congrArg (fun z => z.1.1) h))
   have qwe : (qac qi.σ zu (qi.α zu) (qi.α_ne zu) x).1 = qi.σ x.1 := by
    rw [z7]; simp [hne1, hne2]
   rw [qwe, h2]
  exact h3
 have q4f : ∀ x : D', val3 x = dL →
   val3 (T'.σ x) = if m = 0 then dR else ys 2 := by
  intro x hx
  have h1 : qh.σ x.1.1 = zx := by
   apply Subtype.ext; rw [qjl]
   change _ = eL
   have : T.σ x.1.1.1 = d := by rw [show x.1.1.1 = dL from hx]; exact qwb
   rw [if_pos this, if_neg (by rw [ql7]; exact qe4), ql7]
  have h2 : (qi.σ x.1).1.1 = T.σ eL := by
   change ((qac qh.σ zx (qh.α zx) (qh.α_ne zx) x.1).1).1 = _
   have qos : qh.σ zx ≠ qh.α zx := fun h => by
    have hv : T.σ eL = T.α eL := qny.symm.trans (congrArg Subtype.val h)
    have : T.src (T.σ eL) = T.src (T.α eL) := congrArg T.src hv
    rw [T.src_σ, qfd, qbt] at this; exact qcz this.symm
   rw [z7, if_pos h1, if_neg qos, qny]
  have qnz : T.σ eL = ys 2 := by
   rw [← qur]; simp [ys, pow_succ', Equiv.Perm.mul_apply]
  by_cases hm0 : m = 0
  ·
   rw [if_pos hm0]
   have q4g : T.σ eL = T.α eR := by rw [qnz, ← qdp, hm0]
   have zb7 : qi.σ x.1 = qi.α zu := Subtype.ext (Subtype.ext (h2.trans q4g))
   have qjm : (qi.σ (qi.α zu)).1.1 = dR := by
    change ((qac qh.σ zx (qh.α zx) (qh.α_ne zx) (qi.α zu)).1).1 = dR
    have qgz : (qh.σ (qi.α zu).1).1 = dR := qk3
    have qfz := qbu (i + 1) (by omega) (by omega)
    have hne1 : qh.σ (qi.α zu).1 ≠ zx := fun h => qfz.2.2.1 (qgz.symm.trans (congrArg Subtype.val h))
    have hne2 : qh.σ (qi.α zu).1 ≠ qh.α zx := fun h => qfz.2.2.2.1 (qgz.symm.trans (congrArg Subtype.val h))
    have qwe : (qac qh.σ zx (qh.α zx) (qh.α_ne zx) (qi.α zu)).1 = qh.σ (qi.α zu).1 := by
     rw [z7]; simp [hne1, hne2]
    rw [qwe, qgz]
   have qix : qi.σ (qi.α zu) ≠ zu := fun h =>
    (qbu (i + 1) (by omega) (by omega)).2.2.2.2.1 (qjm.symm.trans (congrArg (fun z => z.1.1) h))
   change (((qac qi.σ zu (qi.α zu) (qi.α_ne zu) x).1).1).1 = dR
   rw [z7]
   simp [zb7, qi.α_ne zu, qix, qjm]
  ·
   rw [if_neg hm0]
   have hok2 := qfe 2 (by omega) (by omega)
   have h2' : (qi.σ x.1).1.1 = ys 2 := h2.trans qnz
   have hne1 : qi.σ x.1 ≠ zu := fun h => hok2.2.2.2.2.1 (h2'.symm.trans (congrArg (fun z => z.1.1) h))
   have hne2 : qi.σ x.1 ≠ qi.α zu := fun h => hok2.2.2.2.2.2 (h2'.symm.trans (congrArg (fun z => z.1.1) h))
   change (((qac qi.σ zu (qi.α zu) (qi.α_ne zu) x).1).1).1 = ys 2
   rw [z7]; simp [hne1, hne2, h2']
 have q4h : ∀ (hm1 : 1 ≤ m) (x : D'), val3 x = ys (m + 1) → val3 (T'.σ x) = dR := by
  intro hm1 x hx
  have zb8 : T.σ (val3 x) = T.α eR := by
   rw [hx, ← qdp]; simp [ys, pow_succ', Equiv.Perm.mul_apply]
  have h1 : (qh.σ x.1.1).1 = T.α eR := by
   rw [qjl]
   rw [show T.σ x.1.1.1 = T.α eR from zb8, if_neg qd2, if_neg qhw, if_neg qhw]
  have h2 : qi.σ x.1 = qi.α zu := by
   apply Subtype.ext; apply Subtype.ext
   change ((qac qh.σ zx (qh.α zx) (qh.α_ne zx) x.1).1).1 = T.α eR
   have hne1 : qh.σ x.1.1 ≠ zx := fun h => qd3 (h1.symm.trans (congrArg Subtype.val h))
   have hne2 : qh.σ x.1.1 ≠ qh.α zx := fun h => qcn (h1.symm.trans (congrArg Subtype.val h))
   rw [z7]; simp [hne1, hne2, h1]
  have qjm : (qi.σ (qi.α zu)).1.1 = dR := by
   change ((qac qh.σ zx (qh.α zx) (qh.α_ne zx) (qi.α zu)).1).1 = dR
   have qgz : (qh.σ (qi.α zu).1).1 = dR := qk3
   have qfz := qbu (i + 1) (by omega) (by omega)
   have hne1 : qh.σ (qi.α zu).1 ≠ zx := fun h => qfz.2.2.1 (qgz.symm.trans (congrArg Subtype.val h))
   have hne2 : qh.σ (qi.α zu).1 ≠ qh.α zx := fun h => qfz.2.2.2.1 (qgz.symm.trans (congrArg Subtype.val h))
   rw [z7]; simp [hne1, hne2, qgz]
  have qix : qi.σ (qi.α zu) ≠ zu := fun h =>
   (qbu (i + 1) (by omega) (by omega)).2.2.2.2.1 (qjm.symm.trans (congrArg (fun z => z.1.1) h))
  change (((qac qi.σ zu (qi.α zu) (qi.α_ne zu) x).1).1).1 = dR
  rw [z7]
  simp [h2, qi.α_ne zu, qix, qjm]
 have qb3 : ∀ r, r ≤ k - 1 + m →
   val3 ((T'.σ ^ r) zo) =
    if r ≤ i - 1 then ds r
    else if r < i + m then ys (r - i + 2)
    else ds (r + 1 - m) := by
  intro r
  induction r with
  | zero => intro _; simp [zo, mkD', val3, ds]
  | succ r ih =>
   intro hr
   rw [pow_succ', Equiv.Perm.mul_apply]
   have qii := ih (by omega)
   by_cases h1 : r + 1 ≤ i - 1
   ·
    rw [if_pos h1]; rw [if_pos (by omega)] at qii
    have zs : T.σ (val3 ((T'.σ ^ r) zo)) = ds (r + 1) := by
     rw [qii]; simp [ds, pow_succ', Equiv.Perm.mul_apply]
    rw [qgy _ (by rw [zs]; exact qbu (r + 1) (by omega) (by omega)), zs]
   ·
    by_cases h2 : r = i - 1
    ·
     rw [if_neg h1]
     rw [if_pos (by omega)] at qii
     rw [q4f _ (by simpa [h2, dL] using qii)]
     by_cases hm0 : m = 0
     ·
      rw [if_pos hm0, if_neg (by omega)]
      simp [dR, show r + 1 + 1 - m = i + 1 by omega]
     ·
      rw [if_neg hm0, if_pos (by omega)]
      simp [show r + 1 - i + 2 = 2 by omega]
    ·
     by_cases h3 : r + 1 < i + m
     ·
      rw [if_neg h1, if_pos h3]
      rw [if_neg (by omega), if_pos (by omega)] at qii
      have zs : T.σ (val3 ((T'.σ ^ r) zo)) = ys (r + 1 - i + 2) := by
       rw [qii, show r + 1 - i + 2 = (r - i + 2) + 1 by omega]
       simp [ys, pow_succ', Equiv.Perm.mul_apply]
      rw [qgy _ (by rw [zs]; exact qfe _ (by omega) (by omega)), zs]
     ·
      by_cases h4 : r + 1 = i + m
      ·
       rw [if_neg h1, if_neg h3]
       have hm1 : 1 ≤ m := by omega
       rw [if_neg (by omega), if_pos (by omega)] at qii
       rw [q4h hm1 _ (by simpa [show r - i + 2 = m + 1 by omega] using qii)]
       simp [dR, show r + 1 + 1 - m = i + 1 by omega]
      ·
       rw [if_neg h1, if_neg h3]
       rw [if_neg (by omega), if_neg (by omega)] at qii
       have zs : T.σ (val3 ((T'.σ ^ r) zo)) = ds (r + 1 + 1 - m) := by
        rw [qii, show r + 1 + 1 - m = (r + 1 - m) + 1 by omega]
        simp [ds, pow_succ', Equiv.Perm.mul_apply]
       rw [qgy _ (by rw [zs]; exact qbu _ (by omega) (by omega)), zs]
 have qut : (T'.σ ^ (k + m)) zo = zo := by
  apply qan
  rw [show k + m = (k - 1 + m) + 1 by omega, pow_succ', Equiv.Perm.mul_apply]
  have q75 := qb3 (k - 1 + m) le_rfl
  rw [if_neg (by omega), if_neg (by omega), show k - 1 + m + 1 - m = k by omega] at q75
  have zs : T.σ (val3 ((T'.σ ^ (k - 1 + m)) zo)) = qk := by
   rw [q75]
   have h1 : T.σ (ds k) = (T.σ ^ (k + 1)) qk := by simp [ds, pow_succ', Equiv.Perm.mul_apply]
   rw [h1, show k + 1 = T.qs (T.src qk) by omega]
   exact (T.qt qk).1
  rw [qgy _ (by rw [zs]; exact qbu 0 (by omega) (by omega)), zs]
 have quu : ∀ r, 0 < r → r < k + m → (T'.σ ^ r) zo ≠ zo := by
  intro r hr0 hrlt heq
  have hv := congrArg val3 heq
  rw [qb3 r (by omega)] at hv
  change _ = qk at hv
  by_cases h1 : r ≤ i - 1
  ·
   rw [if_pos h1] at hv
   have := (T.ql qk (i := r) (j := 0) (by omega) (by omega)).mp hv
   omega
  ·
   by_cases h2 : r < i + m
   ·
    rw [if_neg h1, if_pos h2] at hv
    have := congrArg T.src hv
    rw [T.q4] at this
    exact qfy this
   ·
    rw [if_neg h1, if_neg h2] at hv
    have := (T.ql qk (i := r + 1 - m) (j := 0) (by omega) (by omega)).mp hv
    omega
 have ze8 : T'.qs (T'.src zo) = k + m := by
  obtain ⟨hp, hm'⟩ := T'.qt zo
  have hpos := T'.z8 (T'.src zo)
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact quu _ hpos hlt hp
  · exact hm' (k + m) (by omega) hgt qut
 let aL := T.φ (T.α eL)
 let bL := (T.φ ^ 2) (T.α eL)
 let aR := T.φ (T.α eR)
 let bR := (T.φ ^ 2) (T.α eR)
 have qse : aL = T.σ eL := by simp [aL, DartMap.φ, T.α_sq]
 have qaa : aL = ys 2 := by
  rw [qse, ← qur]; simp [ys, pow_succ', Equiv.Perm.mul_apply]
 have qim : T.φ bL = T.α eL := by
  dsimp only [bL]; rw [← Equiv.Perm.mul_apply, ← pow_succ']; exact hT.2.2 (T.α eL)
 have qhx : T.φ bR = T.α eR := by
  dsimp only [bR]; rw [← Equiv.Perm.mul_apply, ← pow_succ']; exact hT.2.2 (T.α eR)
 have qlh : T.φ (T.α dL) = d := by
  rw [← qwb]; simp [DartMap.φ, T.α_sq]
 have qzz : T.φ d = eL := rfl
 have qtp : T.φ eL = T.α dL := qqf
 have qwf : T.φ dR = eR := rfl
 have qtq : T.φ eR = T.α d := qkj
 have qkk : T.φ (T.α d) = dR := by rw [← qzv]; simp [DartMap.φ, T.α_sq]
 have qdr : bL ≠ d ∧ bL ≠ T.α d ∧ bL ≠ eL ∧ bL ≠ T.α eL ∧ bL ≠ eR ∧ bL ≠ T.α eR := by
  apply qec
  ·
   have h1 : T.src bL = T.dst aL := by rw [← T.src_φ aL]; rfl
   rw [h1, qaa]
   intro h; exact hT.2.1.1 (ys 2) ((T.q4 2 (T.α d)).trans h.symm)
  · rw [← T.src_φ bL, qim, qbt]; exact qcz
 have qeh : aR ≠ d ∧ aR ≠ T.α d ∧ aR ≠ eL ∧ aR ≠ T.α eL ∧ aR ≠ eR ∧ aR ≠ T.α eR := by
  apply qec
  · rw [T.src_φ, qcv]; exact qeb
  ·
   rw [← T.src_φ aR]
   have h1 : T.src (T.φ aR) ≠ T.dst (T.φ aR) := hT.2.1.1 (T.φ aR)
   change T.src bR ≠ u
   have h2 : T.dst bR = u := by rw [← T.src_φ bR, qhx, qb1]
   rw [← h2]; exact hT.2.1.1 bR
 have q76 : 1 ≤ m →
   bR ≠ d ∧ bR ≠ T.α d ∧ bR ≠ eL ∧ bR ≠ T.α eL ∧ bR ≠ eR ∧ bR ≠ T.α eR := by
  intro hm1
  have zb9 : T.α bR = ys (m + 1) := by
   apply T.σ.injective
   have h1 : T.σ (T.α bR) = T.α eR := by change T.φ bR = T.α eR; exact qhx
   have h2 : T.σ (ys (m + 1)) = T.α eR := by
    rw [← qdp]; simp [ys, pow_succ', Equiv.Perm.mul_apply]
   exact h1.trans h2.symm
  have hok := qfe (m + 1) (by omega) (by omega)
  rw [← zb9] at hok
  exact ⟨fun h => hok.2.1 (by rw [h]), fun h => hok.1 (by rw [h, T.α_sq]),
   fun h => hok.2.2.2.1 (by rw [h]), fun h => hok.2.2.1 (by rw [h, T.α_sq]),
   fun h => hok.2.2.2.2.2 (by rw [h]), fun h => hok.2.2.2.2.1 (by rw [h, T.α_sq])⟩
 have qez := ql8 (i - 1) (by omega) (by omega)
 have qfz := qbu (i + 1) (by omega) (by omega)
 have qot : ∀ z : {y : D // y ≠ d ∧ y ≠ T.α d},
   (qh.φ z).1 = if z.1 = T.α dL then eL else if z.1 = eR then dR else T.φ z.1 := by
  intro z
  rw [T.qft d, z7]
  by_cases h1 : z.1 = T.α dL
  · rw [if_pos h1, h1, qlh, if_pos rfl, if_neg qe4, qzz]
  ·
   have zca : T.φ z.1 ≠ d := fun h => h1 (T.φ.injective (h.trans qlh.symm))
   rw [if_neg h1, if_neg zca]
   by_cases h2 : z.1 = eR
   · rw [if_pos h2, h2, qtq, if_pos rfl, qkk, if_neg qfz.1]
   ·
    have q4i : T.φ z.1 ≠ T.α d := fun h => h2 (T.φ.injective (h.trans qtq.symm))
    rw [if_neg h2, if_neg q4i]
 have qou : ∀ z : {y : {w : D // w ≠ d ∧ w ≠ T.α d} // y ≠ zx ∧ y ≠ qh.α zx},
   (qi.φ z).1.1 =
    if z.1.1 = T.α dL then aL
    else if z.1.1 = bL then T.α dL
    else if z.1.1 = eR then dR
    else T.φ z.1.1 := by
  intro z
  have hdel : qi.φ = qac (qh.φ * Equiv.swap zx (qh.α zx)) zx (qh.α zx) (qh.α_ne zx) := by
   convert qh.qcy zx
  rw [hdel]
  have q4d : (qh.φ * Equiv.swap zx (qh.α zx)) z.1 = qh.φ z.1 := by
   simp [Equiv.swap_apply_of_ne_of_ne z.2.1 z.2.2]
  have q77 : (qh.φ * Equiv.swap zx (qh.α zx)) zx = qh.φ (qh.α zx) := by simp
  have qz0 : (qh.φ * Equiv.swap zx (qh.α zx)) (qh.α zx) = qh.φ zx := by simp
  have q2d : (qh.φ zx).1 = T.α dL := by
   rw [qot]; simp [zx, qji.symm, qtp]
  have qtr : (qh.φ (qh.α zx)).1 = aL := by
   rw [qot]
   change (if T.α eL = T.α dL then eL else if T.α eL = eR then dR else T.φ (T.α eL)) = aL
   rw [if_neg qez.2.2.2.1.symm, if_neg qgx.symm]
  have q78 : aL ≠ eL := by
   rw [qaa, ← qur]
   intro h
   have := (T.ql (T.α d) (i := 2) (j := 1)
    (by change 2 < T.qs u; omega) (by change 1 < T.qs u; omega)).mp h
   omega
  have qsf : aL ≠ T.α eL := fun h => by
   have : T.src aL = T.src (T.α eL) := congrArg T.src h
   rw [qaa, T.q4, qbt] at this; exact qcz this.symm
  have qqi : (qh.φ z.1).1 = if z.1.1 = T.α dL then eL else if z.1.1 = eR then dR else T.φ z.1.1 :=
   qot z.1
  rw [z7]
  simp only [q4d, q77, qz0]
  by_cases h1 : z.1.1 = T.α dL
  ·
   rw [if_pos h1]
   have hme : qh.φ z.1 = zx := Subtype.ext (by rw [qqi, if_pos h1])
   have hne : qh.φ (qh.α zx) ≠ qh.α zx := fun h => qsf (qtr.symm.trans (congrArg Subtype.val h))
   rw [if_pos hme, if_neg hne, qtr]
  ·
   rw [if_neg h1]
   have q79 : qh.φ z.1 ≠ zx := by
    intro h
    have hv := qqi.symm.trans (congrArg Subtype.val h)
    rw [if_neg h1] at hv
    by_cases he : z.1.1 = eR
    · rw [if_pos he] at hv; exact qfz.2.2.1 hv
    ·
     rw [if_neg he] at hv
     exact z.1.2.1 (T.φ.injective (hv.trans qzz.symm))
   rw [if_neg q79]
   by_cases h2 : z.1.1 = bL
   ·
    rw [if_pos h2]
    have qwg : bL ≠ eR := qdr.2.2.2.2.1
    have hmα : qh.φ z.1 = qh.α zx := Subtype.ext (by
     rw [qqi, if_neg h1, if_neg (h2 ▸ qwg), h2, qim]; rfl)
    have q4j : qh.φ zx ≠ zx := fun h => qez.2.2.1 (q2d.symm.trans (congrArg Subtype.val h))
    rw [if_pos hmα, if_neg q4j, q2d]
   ·
    rw [if_neg h2]
    have qos : qh.φ z.1 ≠ qh.α zx := by
     intro h
     have hv := qqi.symm.trans (congrArg Subtype.val h)
     rw [if_neg h1] at hv
     by_cases he : z.1.1 = eR
     · rw [if_pos he] at hv; exact qfz.2.2.2.1 hv
     ·
      rw [if_neg he] at hv
      exact h2 (T.φ.injective (hv.trans qim.symm))
    rw [if_neg qos, qqi, if_neg h1]
 have zn : ∀ x : D',
   val3 (T'.φ x) =
    if m = 0 then
     if val3 x = T.α dL then dR
     else if val3 x = dR then bL
     else if val3 x = bL then T.α dL
     else T.φ (val3 x)
    else
     if val3 x = T.α dL then aL
     else if val3 x = bL then T.α dL
     else if val3 x = dR then aR
     else if val3 x = bR then dR
     else T.φ (val3 x) := by
  intro x
  have hdel : T'.φ = qac (qi.φ * Equiv.swap zu (qi.α zu)) zu (qi.α zu) (qi.α_ne zu) := by
   convert qi.qcy zu
  rw [hdel]
  have zcb : (qi.φ * Equiv.swap zu (qi.α zu)) x.1 = qi.φ x.1 := by
   simp [Equiv.swap_apply_of_ne_of_ne x.2.1 x.2.2]
  have q8a : (qi.φ * Equiv.swap zu (qi.α zu)) zu = qi.φ (qi.α zu) := by simp
  have qz1 : (qi.φ * Equiv.swap zu (qi.α zu)) (qi.α zu) = qi.φ zu := by simp
  have qwh : (qi.φ zu).1.1 = dR := by
   rw [qou]
   change (if eR = T.α dL then aL else if eR = bL then T.α dL else if eR = eR then dR else T.φ eR) = dR
   rw [if_neg qez.2.2.2.2.1.symm, if_neg qdr.2.2.2.2.1.symm, if_pos rfl]
  have qov : (qi.φ (qi.α zu)).1.1 = aR := by
   rw [qou]
   change (if T.α eR = T.α dL then aL else if T.α eR = bL then T.α dL else if T.α eR = eR then dR else T.φ (T.α eR)) = aR
   rw [if_neg qez.2.2.2.2.2.symm, if_neg qdr.2.2.2.2.2.symm, if_neg (T.α_ne eR)]
  have qf0 : (qi.φ x.1).1.1 =
    if val3 x = T.α dL then aL else if val3 x = bL then T.α dL else T.φ (val3 x) := by
   have h := qou x.1
   rw [if_neg (z5 x).2.2.2.2.1] at h
   exact h
  have qbn : T.α dL ≠ bL := fun h => by
   have : T.dst (T.α dL) = T.dst bL := congrArg T.dst h
   have h1 : T.dst (T.α dL) = qcc := by change T.src (T.α (T.α dL)) = qcc; rw [T.α_sq]; exact qc3 (i - 1)
   have h2 : T.dst bL = w (i - 1) := by rw [← T.src_φ bL, qim, qbt]
   rw [h1, h2] at this; exact qgk this.symm
  have qa0 : T.α dL ≠ dR := fun h => by
   have : T.src (T.α dL) = T.src dR := congrArg T.src h
   rw [qc3] at this; exact qgk this
  have qb2 : dR ≠ bL := fun h => by
   have : T.dst dR = T.dst bL := congrArg T.dst h
   have h2 : T.dst bL = w (i - 1) := by rw [← T.src_φ bL, qim, qbt]
   rw [h2] at this; exact qgl this.symm
  have qma : qi.φ x.1 = zu ↔ val3 x = dR := by
   constructor
   ·
    intro h
    have hv := qf0.symm.trans (congrArg (fun z => z.1.1) h)
    by_cases h1 : val3 x = T.α dL
    ·
     rw [if_pos h1] at hv
     have : T.src aL = T.src eR := congrArg T.src hv
     rw [qaa, T.q4, qhv] at this; exact (qeb this.symm).elim
    ·
     rw [if_neg h1] at hv
     by_cases h2 : val3 x = bL
     · rw [if_pos h2] at hv; exact (qez.2.2.2.2.1 hv).elim
     · rw [if_neg h2] at hv; exact T.φ.injective (hv.trans qwf.symm)
   ·
    intro h
    apply Subtype.ext; apply Subtype.ext
    rw [qf0, if_neg (h ▸ qa0.symm), if_neg (h ▸ qb2), h, qwf]
  dsimp only [val3]
  rw [z7]
  simp only [zcb, q8a, qz1]
  have qqj : qi.φ zu ≠ zu := fun h => qfz.2.2.2.2.1 (qwh.symm.trans (congrArg (fun z => z.1.1) h))
  have qjn : qi.φ (qi.α zu) ≠ qi.α zu := fun h =>
   qeh.2.2.2.2.2 (qov.symm.trans (congrArg (fun z => z.1.1) h))
  by_cases hm0 : m = 0
  ·
   rw [if_pos hm0]
   have qco : aL = T.α eR := by rw [qaa, ← qdp, hm0]
   have qmb : aR = bL := by
    dsimp only [aR, bL]; rw [← qco, show aL = T.φ (T.α eL) from rfl]
    simp [pow_succ', Equiv.Perm.mul_apply]
   by_cases h1 : val3 x = T.α dL
   ·
    rw [if_pos h1]
    have hne1 : qi.φ x.1 ≠ zu := fun h => qa0 (h1.symm.trans (qma.mp h))
    have hme2 : qi.φ x.1 = qi.α zu := Subtype.ext (Subtype.ext (by rw [qf0, if_pos h1, qco]; rfl))
    rw [if_neg hne1, if_pos hme2, if_neg qqj, qwh]
   ·
    rw [if_neg h1]
    by_cases h2 : val3 x = dR
    · rw [if_pos h2, if_pos (qma.mpr h2), if_neg qjn, qov, qmb]
    ·
     rw [if_neg h2, if_neg (fun h => h2 (qma.mp h))]
     by_cases h3 : val3 x = bL
     ·
      rw [if_pos h3]
      have hne2 : qi.φ x.1 ≠ qi.α zu := fun h =>
       qez.2.2.2.2.2 ((by rw [qf0, if_neg h1, if_pos h3] : (qi.φ x.1).1.1 = T.α dL).symm.trans
        (congrArg (fun z => z.1.1) h))
      rw [if_neg hne2, qf0, if_neg h1, if_pos h3]
     ·
      rw [if_neg h3]
      have hne2 : qi.φ x.1 ≠ qi.α zu := fun h => by
       have hv := (by rw [qf0, if_neg h1, if_neg h3] : (qi.φ x.1).1.1 = T.φ (val3 x)).symm.trans
        (congrArg (fun z => z.1.1) h)
       have qoj : val3 x = T.α eL := T.φ.injective (hv.trans qco.symm)
       exact (z5 x).2.2.2.1 qoj
      rw [if_neg hne2, qf0, if_neg h1, if_neg h3]
  ·
   rw [if_neg hm0]
   have hm1 : 1 ≤ m := by omega
   have qmc := qfe 2 (by omega) (by omega)
   rw [← qaa] at qmc
   by_cases h1 : val3 x = T.α dL
   ·
    rw [if_pos h1]
    have hne1 : qi.φ x.1 ≠ zu := fun h => qa0 (h1.symm.trans (qma.mp h))
    have hne2 : qi.φ x.1 ≠ qi.α zu := fun h =>
     qmc.2.2.2.2.2 ((by rw [qf0, if_pos h1] : (qi.φ x.1).1.1 = aL).symm.trans
      (congrArg (fun z => z.1.1) h))
    rw [if_neg hne1, if_neg hne2, qf0, if_pos h1]
   ·
    rw [if_neg h1]
    by_cases h2 : val3 x = bL
    ·
     rw [if_pos h2]
     have hne1 : qi.φ x.1 ≠ zu := fun h => qb2 ((qma.mp h).symm.trans h2)
     have hne2 : qi.φ x.1 ≠ qi.α zu := fun h =>
      qez.2.2.2.2.2 ((by rw [qf0, if_neg h1, if_pos h2] : (qi.φ x.1).1.1 = T.α dL).symm.trans
       (congrArg (fun z => z.1.1) h))
     rw [if_neg hne1, if_neg hne2, qf0, if_neg h1, if_pos h2]
    ·
     rw [if_neg h2]
     by_cases h3 : val3 x = dR
     · rw [if_pos h3, if_pos (qma.mpr h3), if_neg qjn, qov]
     ·
      rw [if_neg h3, if_neg (fun h => h3 (qma.mp h))]
      by_cases h4 : val3 x = bR
      ·
       rw [if_pos h4]
       have hmα : qi.φ x.1 = qi.α zu := Subtype.ext (Subtype.ext (by
        rw [qf0, if_neg h1, if_neg h2, h4, qhx]; rfl))
       rw [if_pos hmα, if_neg qqj, qwh]
      ·
       rw [if_neg h4]
       have hne2 : qi.φ x.1 ≠ qi.α zu := fun h => by
        have hv := (by rw [qf0, if_neg h1, if_neg h2] : (qi.φ x.1).1.1 = T.φ (val3 x)).symm.trans
         (congrArg (fun z => z.1.1) h)
        exact h4 (T.φ.injective (hv.trans qhx.symm))
       rw [if_neg hne2, qf0, if_neg h1, if_neg h2]
 have qbn : T.α dL ≠ bL := fun h => by
  have : T.dst (T.α dL) = T.dst bL := congrArg T.dst h
  have h1 : T.dst (T.α dL) = qcc := by change T.src (T.α (T.α dL)) = qcc; rw [T.α_sq]; exact qc3 (i - 1)
  have h2 : T.dst bL = w (i - 1) := by rw [← T.src_φ bL, qim, qbt]
  rw [h1, h2] at this; exact qgk this.symm
 have qa0 : T.α dL ≠ dR := fun h => by
  have : T.src (T.α dL) = T.src dR := congrArg T.src h
  rw [qc3] at this; exact qgk this
 have qb2 : dR ≠ bL := fun h => by
  have : T.dst dR = T.dst bL := congrArg T.dst h
  have h2 : T.dst bL = w (i - 1) := by rw [← T.src_φ bL, qim, qbt]
  rw [h2] at this; exact qgl this.symm
 have qts : T.φ aL = bL := by simp [aL, bL, pow_succ', Equiv.Perm.mul_apply]
 have qtt : T.φ aR = bR := by simp [aR, bR, pow_succ', Equiv.Perm.mul_apply]
 have quv : ∀ x : D', (T'.φ ^ 3) x = x := by
  intro x
  apply qan
  change val3 (T'.φ (T'.φ (T'.φ x))) = val3 x
  by_cases hm0 : m = 0
  ·
   by_cases h1 : val3 x = T.α dL
   ·
    have s1 : val3 (T'.φ x) = dR := by rw [zn, if_pos hm0, if_pos h1]
    have s2 : val3 (T'.φ (T'.φ x)) = bL := by
     rw [zn, if_pos hm0, if_neg (s1 ▸ qa0.symm), if_pos s1]
    rw [zn, if_pos hm0, if_neg (s2 ▸ qbn.symm), if_neg (s2 ▸ qb2.symm),
     if_pos s2, h1]
   ·
    by_cases h2 : val3 x = dR
    ·
     have s1 : val3 (T'.φ x) = bL := by rw [zn, if_pos hm0, if_neg h1, if_pos h2]
     have s2 : val3 (T'.φ (T'.φ x)) = T.α dL := by
      rw [zn, if_pos hm0, if_neg (s1 ▸ qbn.symm), if_neg (s1 ▸ qb2.symm), if_pos s1]
     rw [zn, if_pos hm0, if_pos s2, h2]
    ·
     by_cases h3 : val3 x = bL
     ·
      have s1 : val3 (T'.φ x) = T.α dL := by rw [zn, if_pos hm0, if_neg h1, if_neg h2, if_pos h3]
      have s2 : val3 (T'.φ (T'.φ x)) = dR := by rw [zn, if_pos hm0, if_pos s1]
      rw [zn, if_pos hm0, if_neg (s2 ▸ qa0.symm), if_pos s2, h3]
     ·
      have qc4 : ∀ y : D', val3 y ≠ T.α dL → val3 y ≠ dR → val3 y ≠ bL →
        val3 (T'.φ y) = T.φ (val3 y) ∧
        val3 (T'.φ y) ≠ T.α dL ∧ val3 (T'.φ y) ≠ dR ∧ val3 (T'.φ y) ≠ bL := by
       intro y hy1 hy2 hy3
       have hval : val3 (T'.φ y) = T.φ (val3 y) := by
        rw [zn, if_pos hm0, if_neg hy1, if_neg hy2, if_neg hy3]
       have qco : aL = T.α eR := by rw [qaa, ← qdp, hm0]
       have qmb : aR = bL := by
        dsimp only [aR, bL]; rw [← qco]; simp [aL, pow_succ', Equiv.Perm.mul_apply]
       refine ⟨hval, ?_, ?_, ?_⟩
       · rw [hval]; intro h; exact (z5 y).2.2.1 (T.φ.injective (h.trans qtp.symm))
       · rw [hval]; intro h; exact (z5 y).2.1 (T.φ.injective (h.trans qkk.symm))
       · rw [hval, ← qmb]; intro h; exact (z5 y).2.2.2.2.2 (T.φ.injective h)
      obtain ⟨s1, n11, n12, n13⟩ := qc4 x h1 h2 h3
      obtain ⟨s2, n21, n22, n23⟩ := qc4 (T'.φ x) n11 n12 n13
      obtain ⟨s3, _, _, _⟩ := qc4 (T'.φ (T'.φ x)) n21 n22 n23
      rw [s3, s2, s1]; exact T.qk1 hT (val3 x)
  ·
   have hm1 : 1 ≤ m := by omega
   have qmd : aL ≠ T.α dL := fun h => by
    have : T.src aL = T.src (T.α dL) := congrArg T.src h
    rw [qaa, T.q4] at this; exact qcz this.symm
   have qme : aL ≠ bL := fun h => by
    have : T.src aL = T.src bL := congrArg T.src h
    rw [qaa, T.q4] at this
    have h1 : T.src bL = T.dst (ys 2) := by rw [← qaa, ← T.src_φ aL]; rfl
    rw [h1] at this; exact hT.2.1.1 (ys 2) ((T.q4 2 (T.α d)).trans this)
   have qmf : aL ≠ dR := fun h => by
    have : T.src aL = T.src dR := congrArg T.src h
    rw [qaa, T.q4, qc3] at this; exact qfy this
   have qmg : aL ≠ bR := fun h => by
    have : T.src aL = T.src bR := congrArg T.src h
    rw [qaa, T.q4] at this
    have hdst : T.dst bR = u := by rw [← T.src_φ bR, qhx, qb1]
    exact hT.2.1.1 bR (this.symm.trans hdst.symm)
   have qmh : aR ≠ T.α dL := fun h => by
    have : T.src aR = T.src (T.α dL) := congrArg T.src h
    rw [T.src_φ, qcv] at this; exact qgl this.symm
   have qqk : aR ≠ bL := fun h => by
    have : T.src aR = T.src bL := congrArg T.src h
    rw [T.src_φ, qcv] at this
    have h1 : T.src bL = T.dst (ys 2) := by rw [← qaa, ← T.src_φ aL]; rfl
    rw [h1] at this
    have q8b : ys 2 = T.α eR := hT.2.1.2 (ys 2) (T.α eR)
     ((T.q4 2 (T.α d)).trans qb1.symm) (this.symm.trans qcv.symm)
    exact (qfe 2 (by omega) (by omega)).2.2.2.2.2 q8b
   have qql : aR ≠ dR := fun h => by
    have : T.src aR = T.src dR := congrArg T.src h
    rw [T.src_φ, qcv, qc3] at this; exact qjh this
   have qmi : aR ≠ bR := fun h => by
    have : T.dst aR = T.dst bR := congrArg T.dst h
    have h1 : T.dst aR = T.src bR := by rw [← T.src_φ aR]; rfl
    rw [h1] at this; exact hT.2.1.1 bR this
   have qmj : bR ≠ T.α dL := fun h => by
    have : T.dst bR = T.dst (T.α dL) := congrArg T.dst h
    have h1 : T.dst bR = u := by rw [← T.src_φ bR, qhx, qb1]
    have h2 : T.dst (T.α dL) = qcc := by change T.src (T.α (T.α dL)) = qcc; rw [T.α_sq]; exact qc3 (i - 1)
    rw [h1, h2] at this; exact qfy this
   have qqm : bR ≠ bL := fun h => by
    have : T.dst bR = T.dst bL := congrArg T.dst h
    have h1 : T.dst bR = u := by rw [← T.src_φ bR, qhx, qb1]
    have h2 : T.dst bL = w (i - 1) := by rw [← T.src_φ bL, qim, qbt]
    rw [h1, h2] at this; exact qcz this.symm
   have qqn : bR ≠ dR := fun h => by
    have : T.dst bR = T.dst dR := congrArg T.dst h
    have h1 : T.dst bR = u := by rw [← T.src_φ bR, qhx, qb1]
    rw [h1] at this; exact qeb this.symm
   by_cases h1 : val3 x = T.α dL
   ·
    have s1 : val3 (T'.φ x) = aL := by rw [zn, if_neg hm0, if_pos h1]
    have s2 : val3 (T'.φ (T'.φ x)) = bL := by
     rw [zn, if_neg hm0, if_neg (s1 ▸ qmd), if_neg (s1 ▸ qme),
      if_neg (s1 ▸ qmf), if_neg (s1 ▸ qmg), s1, qts]
    rw [zn, if_neg hm0, if_neg (s2 ▸ qbn.symm), if_pos s2, h1]
   ·
    by_cases h2 : val3 x = aL
    ·
     have s1 : val3 (T'.φ x) = bL := by
      rw [zn, if_neg hm0, if_neg h1, if_neg (h2 ▸ qme),
       if_neg (h2 ▸ qmf), if_neg (h2 ▸ qmg), h2, qts]
     have s2 : val3 (T'.φ (T'.φ x)) = T.α dL := by
      rw [zn, if_neg hm0, if_neg (s1 ▸ qbn.symm), if_pos s1]
     rw [zn, if_neg hm0, if_pos s2, h2]
    ·
     by_cases h3 : val3 x = bL
     ·
      have s1 : val3 (T'.φ x) = T.α dL := by rw [zn, if_neg hm0, if_neg h1, if_pos h3]
      have s2 : val3 (T'.φ (T'.φ x)) = aL := by rw [zn, if_neg hm0, if_pos s1]
      rw [zn, if_neg hm0, if_neg (s2 ▸ qmd), if_neg (s2 ▸ qme),
       if_neg (s2 ▸ qmf), if_neg (s2 ▸ qmg), s2, qts, h3]
     ·
      by_cases h4 : val3 x = dR
      ·
       have s1 : val3 (T'.φ x) = aR := by rw [zn, if_neg hm0, if_neg h1, if_neg h3, if_pos h4]
       have s2 : val3 (T'.φ (T'.φ x)) = bR := by
        rw [zn, if_neg hm0, if_neg (s1 ▸ qmh), if_neg (s1 ▸ qqk),
         if_neg (s1 ▸ qql), if_neg (s1 ▸ qmi), s1, qtt]
       rw [zn, if_neg hm0, if_neg (s2 ▸ qmj), if_neg (s2 ▸ qqm),
        if_neg (s2 ▸ qqn), if_pos s2, h4]
      ·
       by_cases h5 : val3 x = aR
       ·
        have s1 : val3 (T'.φ x) = bR := by
         rw [zn, if_neg hm0, if_neg h1, if_neg h3, if_neg h4,
          if_neg (h5 ▸ qmi), h5, qtt]
        have s2 : val3 (T'.φ (T'.φ x)) = dR := by
         rw [zn, if_neg hm0, if_neg (s1 ▸ qmj), if_neg (s1 ▸ qqm),
          if_neg (s1 ▸ qqn), if_pos s1]
        rw [zn, if_neg hm0, if_neg (s2 ▸ qa0.symm), if_neg (s2 ▸ qb2),
         if_pos s2, h5]
       ·
        by_cases h6 : val3 x = bR
        ·
         have s1 : val3 (T'.φ x) = dR := by
          rw [zn, if_neg hm0, if_neg h1, if_neg h3, if_neg h4, if_pos h6]
         have s2 : val3 (T'.φ (T'.φ x)) = aR := by
          rw [zn, if_neg hm0, if_neg (s1 ▸ qa0.symm), if_neg (s1 ▸ qb2), if_pos s1]
         rw [zn, if_neg hm0, if_neg (s2 ▸ qmh), if_neg (s2 ▸ qqk),
          if_neg (s2 ▸ qql), if_neg (s2 ▸ qmi), s2, qtt, h6]
        ·
         have qc4 : ∀ y : D',
           val3 y ≠ T.α dL → val3 y ≠ aL → val3 y ≠ bL →
           val3 y ≠ dR → val3 y ≠ aR → val3 y ≠ bR →
           val3 (T'.φ y) = T.φ (val3 y) ∧
           val3 (T'.φ y) ≠ T.α dL ∧ val3 (T'.φ y) ≠ aL ∧ val3 (T'.φ y) ≠ bL ∧
           val3 (T'.φ y) ≠ dR ∧ val3 (T'.φ y) ≠ aR ∧ val3 (T'.φ y) ≠ bR := by
          intro y n1 n2 n3 n4 n5 n6
          have hval : val3 (T'.φ y) = T.φ (val3 y) := by
           rw [zn, if_neg hm0, if_neg n1, if_neg n3, if_neg n4, if_neg n6]
          refine ⟨hval, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hval]; intro h; exact (z5 y).2.2.1 (T.φ.injective (h.trans qtp.symm))
          · rw [hval]; intro h; exact (z5 y).2.2.2.1 (T.φ.injective h)
          · rw [hval]; intro h; exact n2 (T.φ.injective (h.trans qts.symm))
          · rw [hval]; intro h; exact (z5 y).2.1 (T.φ.injective (h.trans qkk.symm))
          · rw [hval]; intro h; exact (z5 y).2.2.2.2.2 (T.φ.injective h)
          · rw [hval]; intro h; exact n5 (T.φ.injective (h.trans qtt.symm))
         obtain ⟨s1, n11, n12, n13, n14, n15, n16⟩ := qc4 x h1 h2 h3 h4 h5 h6
         obtain ⟨s2, n21, n22, n23, n24, n25, n26⟩ := qc4 (T'.φ x) n11 n12 n13 n14 n15 n16
         obtain ⟨s3, _, _, _, _, _, _⟩ := qc4 (T'.φ (T'.φ x)) n21 n22 n23 n24 n25 n26
         rw [s3, s2, s1]; exact T.qk1 hT (val3 x)
 have hT' : T'.q8 := ⟨hg0', qgh, quv⟩
 let qjo : D' := mkD' (T.α dL) qez
 let dR' : D' := mkD' dR qfz
 let bL' : D' := mkD' bL qdr
 let aR' : D' := mkD' aR qeh
 let qa7 : D → D' := fun x =>
  if hx : x ≠ d ∧ x ≠ T.α d ∧ x ≠ eL ∧ x ≠ T.α eL ∧ x ≠ eR ∧ x ≠ T.α eR
  then mkD' x hx
  else if x = d ∨ x = eL ∨ x = T.α eL then qjo
  else dR'
 have qn0 : ∀ x : D', qa7 (val3 x) = x := fun x => by
  dsimp only [qa7]; rw [dif_pos (z5 x)]
 have qnm : ∀ x : D, T'.face (qa7 (T.φ x)) = T'.face (qa7 x) := by
  intro x
  by_cases hx : x ≠ d ∧ x ≠ T.α d ∧ x ≠ eL ∧ x ≠ T.α eL ∧ x ≠ eR ∧ x ≠ T.α eR
  ·
   let x' : D' := mkD' x hx
   have hpx : qa7 x = x' := by dsimp only [qa7]; rw [dif_pos hx]
   rw [hpx]
   by_cases h1 : x = T.α dL
   ·
    have hfx : T.φ x = d := by rw [h1]; exact qlh
    have hpx' : x' = qjo := qan h1
    rw [hfx, hpx']
    dsimp only [qa7]; rw [dif_neg (by simp), if_pos (Or.inl rfl)]
   ·
    by_cases h2 : x = bL
    ·
     have hfx : T.φ x = T.α eL := by rw [h2]; exact qim
     have hpx' : x' = bL' := qan h2
     rw [hfx, hpx']
     dsimp only [qa7]; rw [dif_neg (by simp), if_pos (Or.inr (Or.inr rfl))]
     have zs : T'.φ bL' = qjo := qan (by
      rw [zn]; by_cases hm0 : m = 0
      · rw [if_pos hm0, if_neg qbn.symm, if_neg qb2.symm, if_pos rfl]
      · rw [if_neg hm0, if_neg qbn.symm, if_pos rfl])
     rw [← zs, T'.face_φ]
    ·
     by_cases h3 : x = dR
     ·
      have hfx : T.φ x = eR := by rw [h3]
      have hpx' : x' = dR' := qan h3
      rw [hfx, hpx']
      dsimp only [qa7]; rw [dif_neg (by simp), if_neg (by simp [qop, qji, qgx])]
     ·
      by_cases h4 : x = bR
      ·
       have hfx : T.φ x = T.α eR := by rw [h4]; exact qhx
       rw [hfx]
       dsimp only [qa7]
       rw [dif_neg (by simp), if_neg (by simp [qd2, qd3, qcn])]
       have qwi : m ≠ 0 := by
        intro hm0
        have qco : aL = T.α eR := by rw [qaa, ← qdp, hm0]
        have q8c : bR = T.α eL := T.φ.injective (qhx.trans qco.symm)
        exact hx.2.2.2.1 (h4.trans q8c)
       have zs : T'.φ x' = dR' := qan (by
        rw [zn, if_neg qwi]
        change (if x = T.α dL then aL else if x = bL then T.α dL else if x = dR then aR else if x = bR then dR else T.φ x) = dR
        rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4])
       rw [← zs, T'.face_φ]
      ·
       have qwj : T.φ x ≠ d ∧ T.φ x ≠ T.α d ∧ T.φ x ≠ eL ∧ T.φ x ≠ T.α eL ∧
         T.φ x ≠ eR ∧ T.φ x ≠ T.α eR :=
        ⟨fun h => h1 (T.φ.injective (h.trans qlh.symm)),
        fun h => hx.2.2.2.2.1 (T.φ.injective (h.trans qtq.symm)),
        fun h => hx.1 (T.φ.injective (h.trans qzz.symm)),
        fun h => h2 (T.φ.injective (h.trans qim.symm)),
        fun h => h3 (T.φ.injective (h.trans qwf.symm)),
        fun h => h4 (T.φ.injective (h.trans qhx.symm))⟩
       have zs : T'.φ x' = mkD' (T.φ x) qwj := qan (by
        rw [zn]
        by_cases hm0 : m = 0
        ·
         rw [if_pos hm0]; change (if x = T.α dL then dR else if x = dR then bL else if x = bL then T.α dL else T.φ x) = T.φ x
         rw [if_neg h1, if_neg h3, if_neg h2]
        ·
         rw [if_neg hm0]; change (if x = T.α dL then aL else if x = bL then T.α dL else if x = dR then aR else if x = bR then dR else T.φ x) = T.φ x
         rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4])
       dsimp only [qa7]; rw [dif_pos qwj, ← zs, T'.face_φ]
  ·
   push Not at hx
   by_cases h1 : x = d
   · subst h1; dsimp only [qa7]; rw [qzz, dif_neg (by simp), dif_neg (by simp), if_pos (Or.inl rfl), if_pos (Or.inr (Or.inl rfl))]
   ·
    by_cases h2 : x = T.α d
    · subst h2; dsimp only [qa7]; rw [qkk, dif_pos qfz, dif_neg (by simp), if_neg (by simp [T.α_ne d, qe4.symm, qk2.symm])]
    ·
     by_cases h3 : x = eL
     · subst h3; dsimp only [qa7]; rw [qtp, dif_pos qez, dif_neg (by simp), if_pos (Or.inr (Or.inl rfl))]
     ·
      by_cases h4 : x = T.α eL
      ·
       subst h4
       have hp1 : qa7 (T.α eL) = qjo := by
        dsimp only [qa7]; rw [dif_neg (by simp), if_pos (Or.inr (Or.inr rfl))]
       rw [hp1]
       by_cases hm0 : m = 0
       ·
        have qco : T.φ (T.α eL) = T.α eR := by
         change aL = T.α eR; rw [qaa, ← qdp, hm0]
        have hp2 : qa7 (T.φ (T.α eL)) = dR' := by
         rw [qco]; dsimp only [qa7]; rw [dif_neg (by simp), if_neg (by simp [qd2, qd3, qcn])]
        rw [hp2]
        have zs : T'.φ qjo = dR' := qan (by
         rw [zn, if_pos hm0]; dsimp only [qjo, dR', mkD', val3]; rw [if_pos rfl])
        rw [← zs, T'.face_φ]
       ·
        have qmc := qfe 2 (by omega) (by omega)
        rw [← qaa] at qmc
        have hp2 : qa7 (T.φ (T.α eL)) = mkD' aL qmc := by
         dsimp only [qa7]; rw [dif_pos qmc]
        rw [hp2]
        have zs : T'.φ qjo = mkD' aL qmc := qan (by
         rw [zn, if_neg hm0]; dsimp only [qjo, mkD', val3]; rw [if_pos rfl])
        rw [← zs, T'.face_φ]
      ·
       by_cases h5 : x = eR
       ·
        subst h5; dsimp only [qa7]
        rw [qtq, dif_neg (by simp), dif_neg (by simp),
         if_neg (by simp [T.α_ne d, qe4.symm, qk2.symm]),
         if_neg (by simp [qop, qji, qgx])]
       ·
        have h6 : x = T.α eR := hx h1 h2 h3 h4 h5
        subst h6
        have hp1 : qa7 (T.α eR) = dR' := by
         dsimp only [qa7]; rw [dif_neg (by simp), if_neg (by simp [qd2, qd3, qcn])]
        have hp2 : qa7 (T.φ (T.α eR)) = aR' := by
         dsimp only [qa7]; rw [dif_pos qeh]
        rw [hp1, hp2]
        have zs : T'.φ dR' = aR' := qan (by
         rw [zn]
         by_cases hm0 : m = 0
         ·
          have qco : aL = T.α eR := by rw [qaa, ← qdp, hm0]
          have qmb : aR = bL := by
           dsimp only [aR, bL]; rw [← qco]; simp [aL, pow_succ', Equiv.Perm.mul_apply]
          rw [if_pos hm0]; simp [dR', aR', mkD', val3, qa0.symm, qmb]
         · rw [if_neg hm0]; simp [dR', aR', mkD', val3, qa0.symm, qb2])
        rw [← zs, T'.face_φ]
 have qsg : ∀ x y : D, T.φ.SameCycle x y → T'.face (qa7 x) = T'.face (qa7 y) := by
  intro x y hxy
  obtain ⟨n, hn⟩ := (qb T.φ x y).mp hxy
  rw [← hn]
  clear hxy hn
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, qnm, ih]
 let qF : T.Face → T'.Face := fun f =>
  Quotient.liftOn f (fun x => T'.face (qa7 x)) qsg
 have qca : ∀ x : D, qF (T.face x) = T'.face (qa7 x) := fun _ => rfl
 have qmk : qF (T.face qk) = T'.face zo := by
  rw [qca, show qk = val3 zo from rfl, qn0]
 have qk4 : qF (T.face d) = T'.face ((T'.σ ^ i) zo) := by
  rw [qca]
  have hp_d : qa7 d = qjo := by dsimp only [qa7]; rw [dif_neg (by simp), if_pos (Or.inl rfl)]
  rw [hp_d]
  have hα : qjo = T'.α ((T'.σ ^ (i - 1)) zo) := qan (by
   rw [qlg, qb3 (i - 1) (by omega), if_pos le_rfl])
  rw [hα, T'.qax]
  congr 1
  have qwk : T'.σ ((T'.σ ^ (i - 1)) zo) = (T'.σ ^ ((i - 1) + 1)) zo := by
   rw [pow_succ', Equiv.Perm.mul_apply]
  exact qwk.trans (congrArg (fun r => (T'.σ ^ r) zo) (by omega))
 have qml : qF (T.face dR) = T'.face ((T'.σ ^ (i + m)) zo) := by
  rw [qca]
  have zcc : qa7 dR = dR' := by dsimp only [qa7]; rw [dif_pos qfz]
  rw [zcc]
  have qwl : dR' = (T'.σ ^ (i + m)) zo := qan (by
   rw [qb3 (i + m) (by omega), if_neg (by omega), if_neg (by omega)]
   simp [dR', dR, mkD', val3, show i + m + 1 - m = i + 1 by omega])
  rw [qwl]
 have qow : ∀ r, r < i - 1 → qF (T.face (ds (r + 1))) = T'.face ((T'.σ ^ (r + 1)) zo) := by
  intro r hr
  rw [qca]
  have heq : qa7 (ds (r + 1)) = (T'.σ ^ (r + 1)) zo := qan (by
   dsimp only [qa7]; rw [dif_pos (qbu (r + 1) (by omega) (by omega))]
   rw [qb3 (r + 1) (by omega), if_pos (by omega)])
  rw [heq]
 have qmm : ∀ r, i < r → r < k → qF (T.face (ds (r + 1))) = T'.face ((T'.σ ^ (r + m)) zo) := by
  intro r hr1 hr2
  rw [qca]
  have heq : qa7 (ds (r + 1)) = (T'.σ ^ (r + m)) zo := qan (by
   dsimp only [qa7]; rw [dif_pos (qbu (r + 1) (by omega) (by omega))]
   rw [qb3 (r + m) (by omega), if_neg (by omega), if_neg (by omega)]
   simp [mkD', val3, show r + m + 1 - m = r + 1 by omega])
  rw [heq]
 have qmn : T.face d ≠ T.face dR := fun h => by
  have := T.zq hT qk (r := i) (s := i + 1) (by omega) (by omega) h; omega
 have quw : T.face d ≠ T.face qk := fun h => by
  have := T.zq hT qk (r := i) (s := 0) (by omega) (by omega) h; omega
 have qux : T.face dR ≠ T.face qk := fun h => by
  have := T.zq hT qk (r := i + 1) (s := 0) (by omega) (by omega) h; omega
 have quy : T.face bL ≠ T.face d ∧ T.face bL ≠ T.face dR := by
  constructor
  ·
   intro h
   rcases T.qat hT d bL h with h1 | h1 | h1
   · exact qdr.1 h1
   · exact qdr.2.2.1 h1
   · exact qbn (h1.trans qqf).symm
  ·
   intro h
   rcases T.qat hT dR bL h with h1 | h1 | h1
   · exact qb2 h1.symm
   · exact qdr.2.2.2.2.1 h1
   · exact qdr.2.1 (h1.trans qkj)
 have quz : T.face aR ≠ T.face d ∧ T.face aR ≠ T.face dR := by
  constructor
  ·
   intro h
   rcases T.qat hT d aR h with h1 | h1 | h1
   · exact qeh.1 h1
   · exact qeh.2.2.1 h1
   ·
    rw [qqf] at h1
    have : T.src aR = T.src (T.α dL) := congrArg T.src h1
    rw [T.src_φ, qcv] at this; exact qgl this.symm
  ·
   intro h
   rcases T.qat hT dR aR h with h1 | h1 | h1
   ·
    have : T.src aR = T.src dR := congrArg T.src h1
    rw [T.src_φ, qcv, qc3] at this; exact qjh this
   · exact qeh.2.2.2.2.1 h1
   · exact qeh.2.1 (h1.trans qkj)
 have qin : Function.Surjective
   (fun f : {f : T.Face // f ≠ T.face d ∧ f ≠ T.face dR} => qF f.1) := by
  intro f'
  induction f' using Quotient.ind with
  | _ x' =>
   change ∃ f : {f : T.Face // f ≠ T.face d ∧ f ≠ T.face dR}, qF f.1 = T'.face x'
   by_cases hx1 : T.face (val3 x') = T.face d
   ·
    refine ⟨⟨T.face bL, quy⟩, ?_⟩
    rw [qca, show qa7 bL = bL' by dsimp only [qa7]; rw [dif_pos qdr]]
    have qoj : x' = qjo := qan (by
     rcases T.qat hT d (val3 x') hx1 with h | h | h
     · exact ((z5 x').1 h).elim
     · exact ((z5 x').2.2.1 h).elim
     · exact h.trans qqf)
    rw [qoj]
    have zs : T'.φ bL' = qjo := qan (by
     rw [zn]; by_cases hm0 : m = 0
     · rw [if_pos hm0, if_neg qbn.symm, if_neg qb2.symm, if_pos rfl]
     · rw [if_neg hm0, if_neg qbn.symm, if_pos rfl])
    rw [← zs, T'.face_φ]
   ·
    by_cases hx2 : T.face (val3 x') = T.face dR
    ·
     refine ⟨⟨T.face aR, quz⟩, ?_⟩
     rw [qca, show qa7 aR = aR' by dsimp only [qa7]; rw [dif_pos qeh]]
     have qoj : x' = dR' := qan (by
      rcases T.qat hT dR (val3 x') hx2 with h | h | h
      · exact h
      · exact ((z5 x').2.2.2.2.1 h).elim
      · exact ((z5 x').2.1 (h.trans qkj)).elim)
     rw [qoj]
     have zs : T'.φ dR' = aR' := qan (by
      rw [zn]; by_cases hm0 : m = 0
      ·
       have qco : aL = T.α eR := by rw [qaa, ← qdp, hm0]
       have qmb : aR = bL := by
        dsimp only [aR, bL]; rw [← qco]; simp [aL, pow_succ', Equiv.Perm.mul_apply]
       rw [if_pos hm0]; simp [dR', aR', mkD', val3, qa0.symm, qmb]
      · rw [if_neg hm0]; simp [dR', aR', mkD', val3, qa0.symm, qb2])
     rw [← zs, T'.face_φ]
    · exact ⟨⟨T.face (val3 x'), hx1, hx2⟩, by rw [qca, qn0]⟩
 have q4k : Fintype.card {f : T.Face // f ≠ T.face d ∧ f ≠ T.face dR} = Fintype.card T'.Face := by
  have hE' : T'.E + 3 = T.E := by
   have h1 := T.qik d
   have h2 := qh.qfu zx
   have h3 := qi.qfu zu
   dsimp only [qh, qi, T'] at h1 h2 h3 ⊢; omega
  have hF' : T'.F + 2 = T.F := by
   have hg1 : T.V + T.F = T.E + 2 := hT.1.2
   have hg2 : T'.V + T'.F = T'.E + 2 := hg0'.2
   omega
  have hsub : (Finset.univ.filter fun f : T.Face => f ≠ T.face d ∧ f ≠ T.face dR) =
    (Finset.univ.erase (T.face d)).erase (T.face dR) := by
   ext f; simp [and_comm]
  rw [Fintype.card_subtype, hsub, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨qmn.symm, Finset.mem_univ _⟩),
   Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  rw [DartMap.F, qd] at hF'
  rw [DartMap.F, qd] at hF'
  change Fintype.card T'.Face + 2 = Fintype.card T.Face at hF'
  omega
 have q4l : Function.Bijective (fun f : {f : T.Face // f ≠ T.face d ∧ f ≠ T.face dR} => qF f.1) :=
  (Fintype.bijective_iff_surjective_and_card _).mpr ⟨qin, q4k⟩
 have qsh : ∀ qv9 qwa : T.Face, qv9 ≠ T.face d → qv9 ≠ T.face dR →
   qwa ≠ T.face d → qwa ≠ T.face dR → qF qv9 = qF qwa → qv9 = qwa := fun qv9 qwa h1a h1b h2a h2b heq =>
  congrArg Subtype.val (q4l.1 (a₁ := ⟨qv9, h1a, h1b⟩) (a₂ := ⟨qwa, h2a, h2b⟩) heq)
 have qkl : ∀ f : T.Face, f ≠ T.face qk → qF f ≠ T'.face zo := by
  intro f hf heq
  by_cases h1 : f = T.face d
  ·
   rw [h1, qk4] at heq
   have := T'.zq hT' zo (r := i) (s := 0) (by omega) (by omega) heq; omega
  ·
   by_cases h2 : f = T.face dR
   ·
    rw [h2, qml] at heq
    have := T'.zq hT' zo (r := i + m) (s := 0) (by omega) (by omega) heq; omega
   · exact hf (qsh f (T.face qk) h1 h2 quw.symm qux.symm (heq.trans qmk.symm))
 have qjp : ∀ a : T.Vert, ∀ f : T.Face, T.qaj a f → T'.qaj (p a) (qF f) := by
  rintro a f ⟨x, rfl, rfl⟩
  by_cases hx : x ≠ d ∧ x ≠ T.α d ∧ x ≠ eL ∧ x ≠ T.α eL ∧ x ≠ eR ∧ x ≠ T.α eR
  ·
   refine ⟨mkD' x hx, (qha (mkD' x hx)).symm, ?_⟩
   rw [qca]; dsimp only [qa7]; rw [dif_pos hx]
  ·
   push Not at hx
   by_cases h1 : x = d
   ·
    subst h1
    refine ⟨(T'.σ ^ i) zo, ?_, qk4.symm⟩
    rw [T'.q4, ← qha zo]; exact congrArg p qg9.symm
   ·
    by_cases h2 : x = T.α d
    ·
     subst h2
     have qho : T.face (T.α d) = T.face dR := by rw [← qkk, T.face_φ]
     refine ⟨(T'.σ ^ (i + m)) zo, ?_, by rw [qho, qml]⟩
     rw [T'.q4, ← qha zo]
     exact (qnl qcc u).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    ·
     by_cases h3 : x = eL
     ·
      subst h3
      have qho : T.face eL = T.face d := T.face_φ d
      refine ⟨(T'.σ ^ i) zo, ?_, by rw [qho, qk4]⟩
      rw [T'.q4, ← qha zo, qfd]
      exact (qnl qcc u).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
     ·
      by_cases h4 : x = T.α eL
      ·
       subst h4
       refine ⟨qjo, ?_, ?_⟩
       · rw [← qha qjo]; exact congrArg p qbt.symm
       · rw [qca]; dsimp only [qa7]; rw [dif_neg (by simp), if_pos (Or.inr (Or.inr rfl))]
      ·
       by_cases h5 : x = eR
       ·
        subst h5
        have qho : T.face eR = T.face dR := T.face_φ dR
        refine ⟨T'.φ dR', ?_, ?_⟩
        · rw [T'.src_φ, ← qnx dR']; exact congrArg p qhv.symm
        ·
         rw [T'.face_φ, qho, qca]
         dsimp only [qa7]; rw [dif_pos qfz]
       ·
        have h6 : x = T.α eR := hx h1 h2 h3 h4 h5
        subst h6
        refine ⟨dR', ?_, ?_⟩
        ·
         rw [← qha dR', qc3, qb1]
         exact (qnl qcc u).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        ·
         rw [qca]; dsimp only [qa7]
         rw [dif_neg (by simp), if_neg (by simp [qd2, qd3, qcn])]
 have qwm : ∀ f : T.Face, T.qaj u f →
   f ≠ T.face qk ∧ ∃ r, i - 1 ≤ r ∧ r ≤ i - 1 + m ∧ qF f = T'.face ((T'.σ ^ (r + 1)) zo) := by
  intro f hfu
  obtain ⟨t, htlt, rfl⟩ := (T.qer (T.α d) f).mp hfu
  have ze9 : t ≤ m + 2 := by change t < T.qs u at htlt; omega
  have qu0 : ∃ r, i - 1 ≤ r ∧ r ≤ i - 1 + m ∧
    qF (T.face (ys t)) = T'.face ((T'.σ ^ (r + 1)) zo) := by
   by_cases ht0 : t = 0
   ·
    subst ht0
    have qho : T.face (T.α d) = T.face dR := by rw [← qkk, T.face_φ]
    exact ⟨i - 1 + m, by omega, le_rfl, by rw [q4a, qho, qml, show i - 1 + m + 1 = i + m by omega]⟩
   ·
    by_cases ht1 : t = 1
    ·
     subst ht1
     have qho : T.face eL = T.face d := T.face_φ d
     exact ⟨i - 1, le_rfl, by omega, by rw [qur, qho, qk4, show i - 1 + 1 = i by omega]⟩
    ·
     by_cases q8d : t = m + 2
     ·
      subst q8d
      refine ⟨i - 1 + m, by omega, le_rfl, ?_⟩
      rw [qdp, qca]
      have q4m : qa7 (T.α eR) = dR' := by
       dsimp only [qa7]; rw [dif_neg (by simp), if_neg (by simp [qd2, qd3, qcn])]
      have qwl : dR' = (T'.σ ^ (i + m)) zo := qan (by
       rw [qb3 (i + m) (by omega), if_neg (by omega), if_neg (by omega)]
       simp [dR', dR, mkD', val3, show i + m + 1 - m = i + 1 by omega])
      rw [q4m, qwl, show i - 1 + m + 1 = i + m by omega]
     ·
      refine ⟨i + t - 3, by omega, by omega, ?_⟩
      rw [qca]
      have heq : qa7 (ys t) = (T'.σ ^ (i + t - 2)) zo := qan (by
       dsimp only [qa7]; rw [dif_pos (qfe t (by omega) (by omega))]
       rw [qb3 (i + t - 2) (by omega), if_neg (by omega), if_pos (by omega)]
       simp [mkD', val3, show i + t - 2 - i + 2 = t by omega])
      rw [heq, show i + t - 3 + 1 = i + t - 2 by omega]
  obtain ⟨r, hr1, hr2, hrq⟩ := qu0
  refine ⟨?_, r, hr1, hr2, hrq⟩
  intro heq
  rw [heq, qmk] at hrq
  have := T'.zq hT' zo (r := 0) (s := r + 1) (by omega) (by omega) hrq
  omega
 refine ⟨i, m, D', inferInstance, T', zo, hi1, hik, hT', hV', ?_,
  p, qF, ?_, ?_, qnl, ?_, ?_, qmk, qkl, qk4, qml,
  qow, qmm, qsh, ?_, qjp, qwm⟩
 · omega
 · exact qha zo
 · rw [← qha zo]; exact (qnl u qcc).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))
 ·
  intro r hr
  rw [← qnx ((T'.σ ^ r) zo), qb3 r (by omega), if_pos hr]
 ·
  intro r hr1 hr2
  rw [← qnx ((T'.σ ^ r) zo), qb3 r (by omega), if_neg (by omega), if_neg (by omega)]
 ·
  intro f' hf'
  obtain ⟨⟨f, hf1, hf2⟩, rfl⟩ := qin f'
  exact ⟨f, fun h => hf' (h ▸ qmk), hf1, hf2, rfl⟩
end TriangulationContraction
end
end DartMap
namespace StraightLine
noncomputable section
open scoped Classical
open PermCycles DartMap
abbrev qab {D : Type} (T : DartMap D) (qk : D) : Type :=
 {f : T.Face // f ≠ T.face qk}
def regSet {D : Type} [Fintype D] {T : DartMap D} {qk : D}
  (reg : T.Vert → qab T qk → Fin 3) (z : T.Vert) (c : Fin 3) : Finset (qab T qk) :=
 Finset.univ.filter fun F => reg z F = c
lemma qo {D : Type} [Fintype D] {T : DartMap D} {qk : D}
  (reg : T.Vert → qab T qk → Fin 3) (z : T.Vert) (c : Fin 3) (F : qab T qk) :
  F ∈ regSet reg z c ↔ reg z F = c := by
 simp [regSet]
set_option maxHeartbeats 800000 in
theorem qjq {D : Type} [Fintype D] (T : DartMap D)
  (hT : T.q8) (hV3 : 3 ≤ T.V) (qk : D) :
  ∃ reg : T.Vert → qab T qk → Fin 3,
   (∀ F : qab T qk,
    reg (T.src qk) F = 0 ∧
    reg (T.dst qk) F = 1 ∧
    reg (T.dst ((T.σ ^ (T.qs (T.src qk) - 1)) qk)) F = 2) ∧
   (∀ r, r ≤ T.qs (T.src qk) - 1 →
    ∀ j (hj : j < T.qs (T.src qk) - 1),
     let Gj : qab T qk := ⟨T.face ((T.σ ^ (j + 1)) qk), fun heq => by
      have := T.zq hT qk (r := j + 1) (s := 0) (by omega) (by omega) heq; omega⟩
     (j < r → reg (T.dst ((T.σ ^ r) qk)) Gj = 2) ∧
     (r ≤ j → reg (T.dst ((T.σ ^ r) qk)) Gj = 1)) ∧
   (∀ z : T.Vert, z ≠ T.src qk →
    (∀ j (hj : j < T.qs (T.src qk) - 1),
     let Gj : qab T qk := ⟨T.face ((T.σ ^ (j + 1)) qk), fun heq => by
      have := T.zq hT qk (r := j + 1) (s := 0) (by omega) (by omega) heq; omega⟩
     reg z Gj ≠ 0) ∧
    (∀ r s (hr : r < T.qs (T.src qk) - 1) (hs : s < T.qs (T.src qk) - 1),
     let Gr : qab T qk := ⟨T.face ((T.σ ^ (r + 1)) qk), fun heq => by
      have := T.zq hT qk (r := r + 1) (s := 0) (by omega) (by omega) heq; omega⟩
     let Gs : qab T qk := ⟨T.face ((T.σ ^ (s + 1)) qk), fun heq => by
      have := T.zq hT qk (r := s + 1) (s := 0) (by omega) (by omega) heq; omega⟩
     r ≤ s → reg z Gr = 1 → reg z Gs = 1)) ∧
   (∀ (F : qab T qk) (a z : T.Vert),
    T.qaj a F.1 → z ≠ a → regSet reg a (reg z F) ⊂ regSet reg z (reg z F)) := by
 generalize hn : T.V = n
 induction n using Nat.strong_induction_on generalizing D with
 | h n ih =>
  let qcc := T.src qk
  let deg := T.qs (T.src qk)
  have qmo : 2 ≤ deg := T.qb9 hT (T.src qk)
  let k := deg - 1
  let w : ℕ → T.Vert := fun r => T.dst ((T.σ ^ r) qk)
  have zy : ∀ r, w r ≠ qcc := fun r h =>
   hT.2.1.1 ((T.σ ^ r) qk) ((T.q4 r qk).trans h.symm)
  have zcd : ∀ j, j < k → T.face ((T.σ ^ (j + 1)) qk) ≠ T.face qk := fun j hj heq => by
   have := T.zq hT qk (r := j + 1) (s := 0) (by omega) (by omega) heq; omega
  let G : ∀ j, j < k → qab T qk := fun j hj => ⟨T.face ((T.σ ^ (j + 1)) qk), zcd j hj⟩
  by_cases hV4 : 4 ≤ T.V
  ·
   obtain ⟨i, m, D', hF', T', zo, hi1, hik, hT', hV', hk', p, qF,
    qz2, hp_u, qnl, qox, qmp, qmk, qkl,
    qk4, qml, qow, qmm, qsh, qz3, qjp, qwm⟩ :=
    T.qhu hT hV4 qk
   obtain ⟨reg', qoy, qbo, qbk, qc0⟩ :=
    ih T'.V (by omega) T' hT' (by omega) zo rfl
   let q4n := T'.src zo
   let deg' := T'.qs (T'.src zo)
   have zem : 2 ≤ deg' := T'.qb9 hT' (T'.src zo)
   let k' := deg' - 1
   have zen : k' = k - 1 + m := hk'
   let w' : ℕ → T'.Vert := fun r => T'.dst ((T'.σ ^ r) zo)
   have q8e : ∀ j, j < k' → T'.face ((T'.σ ^ (j + 1)) zo) ≠ T'.face zo := fun j hj heq => by
    have := T'.zq hT' zo (r := j + 1) (s := 0) (by omega) (by omega) heq; omega
   let G' : ∀ j, j < k' → qab T' zo := fun j hj => ⟨T'.face ((T'.σ ^ (j + 1)) zo), q8e j hj⟩
   let qFi : qab T qk → qab T' zo := fun F => ⟨qF F.1, qkl F.1 F.2⟩
   let u := w i
   let FL : qab T qk := G (i - 1) (by omega)
   let FR : qab T qk := G i (by omega)
   have qoz : FL.1 = T.face ((T.σ ^ i) qk) := by
    change T.face ((T.σ ^ (i - 1 + 1)) qk) = _; rw [show i - 1 + 1 = i by omega]
   have qo0 : FR.1 = T.face ((T.σ ^ (i + 1)) qk) := rfl
   have qmn : FL ≠ FR := fun h => by
    have h1 : T.face ((T.σ ^ i) qk) = T.face ((T.σ ^ (i + 1)) qk) :=
     qoz.symm.trans ((congrArg Subtype.val h).trans qo0)
    have := T.zq hT qk (r := i) (s := i + 1) (by omega) (by omega) h1; omega
   have qmq : qFi FL = G' (i - 1) (by omega) := Subtype.ext (by
    change qF FL.1 = T'.face ((T'.σ ^ (i - 1 + 1)) zo)
    rw [qoz, qk4, show i - 1 + 1 = i by omega])
   have qmr : qFi FR = G' (i - 1 + m) (by omega) := Subtype.ext (by
    change qF FR.1 = T'.face ((T'.σ ^ (i - 1 + m + 1)) zo)
    rw [qo0, qml, show i - 1 + m + 1 = i + m by omega])
   have qms : ∀ j (hj : j < k),
     qFi (G j hj) = if hlt : j ≤ i - 1 then G' j (by omega) else G' (j - 1 + m) (by omega) := by
    intro j hj
    by_cases h1 : j < i - 1
    · rw [dif_pos (by omega)]; exact Subtype.ext (qow j h1)
    ·
     by_cases h2 : j = i - 1
     ·
      rw [dif_pos (by omega)]
      apply Subtype.ext
      change qF (T.face ((T.σ ^ (j + 1)) qk)) = T'.face ((T'.σ ^ (j + 1)) zo)
      rw [show j + 1 = i by omega, qk4]
     ·
      by_cases h3 : j = i
      ·
       rw [dif_neg (by omega)]
       apply Subtype.ext
       change qF (T.face ((T.σ ^ (j + 1)) qk)) = T'.face ((T'.σ ^ (j - 1 + m + 1)) zo)
       rw [h3, qml, show i - 1 + m + 1 = i + m by omega]
      ·
       rw [dif_neg (by omega)]
       apply Subtype.ext
       change qF (T.face ((T.σ ^ (j + 1)) qk)) = T'.face ((T'.σ ^ (j - 1 + m + 1)) zo)
       rw [qmm j (by omega) hj, show j - 1 + m + 1 = j + m by omega]
   let wL' := w' (i - 1)
   let wR' := w' (i + m)
   have qo1 : wL' = p (w (i - 1)) := qox (i - 1) le_rfl
   have qo2 : wR' = p (w (i + 1)) := by
    have h := qmp (i + m) le_rfl (by omega)
    simpa [wR', w', w, show i + m + 1 - m = i + 1 by omega] using h
   have qgn : ∀ a b : T.Vert, a ≠ u → b ≠ u → p a = p b → a = b := by
    intro a b ha hb h
    rcases (qnl a b).mp h with h1 | ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h1
    · exact (hb h2).elim
    · exact (ha h1).elim
   have qcz : w (i - 1) ≠ u := fun h => by
    have := T.z6 hT qk (r := i - 1) (s := i) (by omega) (by omega) h; omega
   have qeb : w (i + 1) ≠ u := fun h => by
    have := T.z6 hT qk (r := i + 1) (s := i) (by omega) (by omega) h; omega
   have qsi : wL' ≠ wR' := fun h => by
    have := T'.z6 hT' zo (r := i - 1) (s := i + m) (by omega) (by omega) h; omega
   have qei : ∀ F' : qab T' zo, ¬ (reg' wR' F' = 1 ∧ reg' wL' F' = 2) := by
    intro F' ⟨h1, h2⟩
    by_cases hi1' : i - 1 = 0
    ·
     have hw0 : wL' = T'.dst zo := by simp [wL', w', hi1']
     rw [hw0, (qoy F').2.1] at h2; cases h2
    ·
     have hinc : T'.qaj wL' (G' (i - 2) (by omega)).1 :=
      (T'.zm hT' zo (i - 2) wL').mpr
       (Or.inr (Or.inr (by simp [wL', w', show i - 2 + 1 = i - 1 by omega])))
     have zce : reg' wR' (G' (i - 2) (by omega)) = 2 :=
      (qbo (i + m) (by omega) (i - 2) (by omega)).1 (by omega)
     have hsub := qc0 (G' (i - 2) (by omega)) wL' wR' hinc qsi.symm
     rw [zce] at hsub
     have hmem : F' ∈ regSet reg' wR' 2 := hsub.1 ((qo reg' wL' 2 F').mpr h2)
     rw [qo] at hmem
     rw [hmem] at h1; cases h1
   let reg : T.Vert → qab T qk → Fin 3 := fun z F =>
    if z = u then
     if F = FL then 2
     else if F = FR then 1
     else if reg' wR' (qFi F) = 1 then 1
     else if reg' wL' (qFi F) = 2 then 2
     else 0
    else reg' (p z) (qFi F)
   have qa1 : ∀ z : T.Vert, z ≠ u → ∀ F : qab T qk, reg z F = reg' (p z) (qFi F) :=
    fun z hz F => by simp [reg, hz]
   have qgo : reg u FL = 2 := by simp [reg]
   have qhy : reg u FR = 1 := by simp [reg, qmn.symm]
   have qau : ∀ F : qab T qk, F ≠ FL → F ≠ FR →
     reg u F = if reg' wR' (qFi F) = 1 then 1 else if reg' wL' (qFi F) = 2 then 2 else 0 :=
    fun F h1 h2 => by simp [reg, h1, h2]
   have qie : ∀ F' : qab T' zo,
     ∃ F : qab T qk, F ≠ FL ∧ F ≠ FR ∧ qFi F = F' := by
    intro F'
    obtain ⟨f, hfo, hfL, hfR, hfq⟩ := qz3 F'.1 F'.2
    exact ⟨⟨f, hfo⟩, fun h => hfL ((congrArg Subtype.val h).trans qoz),
     fun h => hfR ((congrArg Subtype.val h).trans qo0), Subtype.ext hfq⟩
   have qkm : ∀ a b : T.Vert, a ≠ u → b ≠ u → ∀ c : Fin 3,
     regSet reg' (p a) c ⊂ regSet reg' (p b) c → regSet reg a c ⊂ regSet reg b c := by
    intro a b ha hb c hsub
    rw [Finset.ssubset_iff_of_subset]
    ·
     obtain ⟨F', hF'b, hF'a⟩ := Finset.exists_of_ssubset hsub
     obtain ⟨F, _, _, hFq⟩ := qie F'
     refine ⟨F, ?_, ?_⟩
     · rw [qo, qa1 b hb, hFq]; exact (qo _ _ _ _).mp hF'b
     · rw [qo, qa1 a ha, hFq]; exact mt (qo _ _ _ _).mpr hF'a
    ·
     intro F hF
     rw [qo, qa1 b hb]
     rw [qo, qa1 a ha] at hF
     exact (qo _ _ _ _).mp (hsub.1 ((qo _ _ _ _).mpr hF))
   have hU1 : regSet reg (w (i + 1)) 1 ⊂ regSet reg u 1 := by
    rw [Finset.ssubset_iff_of_subset]
    ·
     refine ⟨FR, (qo _ _ _ _).mpr qhy, ?_⟩
     rw [qo, qa1 _ qeb, ← qo2, qmr]
     have h2 := (qbo (i + m) (by omega) (i - 1 + m) (by omega)).1 (by omega)
     rw [h2]; decide
    ·
     intro F hF
     rw [qo, qa1 _ qeb, ← qo2] at hF
     rw [qo]
     have hneL : F ≠ FL := by
      rintro rfl; rw [qmq] at hF
      have h2 := (qbo (i + m) (by omega) (i - 1) (by omega)).1 (by omega)
      rw [h2] at hF; cases hF
     have hneR : F ≠ FR := by
      rintro rfl; rw [qmr] at hF
      have h2 := (qbo (i + m) (by omega) (i - 1 + m) (by omega)).1 (by omega)
      rw [h2] at hF; cases hF
     rw [qau F hneL hneR, if_pos hF]
   have hU2 : regSet reg (w (i - 1)) 2 ⊂ regSet reg u 2 := by
    rw [Finset.ssubset_iff_of_subset]
    ·
     refine ⟨FL, (qo _ _ _ _).mpr qgo, ?_⟩
     rw [qo, qa1 _ qcz, ← qo1, qmq]
     have h1 := (qbo (i - 1) (by omega) (i - 1) (by omega)).2 le_rfl
     rw [h1]; decide
    ·
     intro F hF
     rw [qo, qa1 _ qcz, ← qo1] at hF
     rw [qo]
     have hneL : F ≠ FL := by
      rintro rfl; rw [qmq] at hF
      have h1 := (qbo (i - 1) (by omega) (i - 1) (by omega)).2 le_rfl
      rw [h1] at hF; cases hF
     have hneR : F ≠ FR := by
      rintro rfl; rw [qmr] at hF
      have h1 := (qbo (i - 1) (by omega) (i - 1 + m) (by omega)).2 (by omega)
      rw [h1] at hF; cases hF
     have hne1 : reg' wR' (qFi F) ≠ 1 := fun h1 => qei (qFi F) ⟨h1, hF⟩
     rw [qau F hneL hneR, if_neg hne1, if_pos hF]
   have qk5 : ∀ F : qab T qk,
     reg qcc F = 0 ∧ reg (w 0) F = 1 ∧ reg (w k) F = 2 := by
    intro F
    have qz4 : qcc ≠ u := (zy i).symm
    have qz5 : w 0 ≠ u := fun h => by
     have := T.z6 hT qk (r := 0) (s := i) (by omega) (by omega) h; omega
    have qz6 : w k ≠ u := fun h => by
     have := T.z6 hT qk (r := k) (s := i) (by omega) (by omega) h; omega
    have zcf : p (w 0) = T'.dst zo := (qox 0 (by omega)).symm
    have zcg : p (w k) = w' k' := by
     have h := qmp k' (by omega) (by omega)
     simpa [w', w, show k' + 1 - m = k by omega] using h.symm
    rw [qa1 _ qz4, qa1 _ qz5, qa1 _ qz6, qz2, zcf, zcg]
    exact qoy (qFi F)
   have qqo : ∀ r, r ≤ k → ∀ j (hj : j < k),
     (j < r → reg (w r) (G j hj) = 2) ∧ (r ≤ j → reg (w r) (G j hj) = 1) := by
    intro r hrk j hjk
    by_cases hri : r = i
    ·
     rw [hri]
     constructor
     ·
      intro hjr
      by_cases hjL : j = i - 1
      · subst hjL; exact qgo
      ·
       have hneL : G j hjk ≠ FL := fun h => hjL (by
        have h1 := congrArg Subtype.val h
        have := T.zq hT qk (r := j + 1) (s := i - 1 + 1) (by omega) (by omega) h1
        omega)
       have hneR : G j hjk ≠ FR := fun h => by
        have h1 := congrArg Subtype.val h
        have := T.zq hT qk (r := j + 1) (s := i + 1) (by omega) (by omega) h1
        omega
       rw [qau _ hneL hneR, qms j hjk, dif_pos (by omega)]
       have hR2 : reg' wR' (G' j (by omega)) = 2 :=
        (qbo (i + m) (by omega) j (by omega)).1 (by omega)
       have hL2 : reg' wL' (G' j (by omega)) = 2 :=
        (qbo (i - 1) (by omega) j (by omega)).1 (by omega)
       rw [hR2, if_neg (by decide), if_pos hL2]
     ·
      intro hrj
      by_cases hjR : j = i
      · subst hjR; exact qhy
      ·
       have hneL : G j hjk ≠ FL := fun h => by
        have h1 := congrArg Subtype.val h
        have := T.zq hT qk (r := j + 1) (s := i - 1 + 1) (by omega) (by omega) h1
        omega
       have hneR : G j hjk ≠ FR := fun h => hjR (by
        have h1 := congrArg Subtype.val h
        have := T.zq hT qk (r := j + 1) (s := i + 1) (by omega) (by omega) h1
        omega)
       rw [qau _ hneL hneR, qms j hjk, dif_neg (by omega)]
       have hR1 : reg' wR' (G' (j - 1 + m) (by omega)) = 1 :=
        (qbo (i + m) (by omega) (j - 1 + m) (by omega)).2 (by omega)
       rw [if_pos hR1]
    ·
     have q8f : w r ≠ u := fun h => hri (T.z6 hT qk (by omega) (by omega) h)
     rw [qa1 _ q8f, qms j hjk]
     by_cases hlt : r < i
     ·
      have hpr : p (w r) = w' r := (qox r (by omega)).symm
      rw [hpr]
      split_ifs with hj1
      · exact qbo r (by omega) j (by omega)
      ·
       constructor
       · intro hjr; omega
       · intro _; exact (qbo r (by omega) (j - 1 + m) (by omega)).2 (by omega)
     ·
      have hpr : p (w r) = w' (r - 1 + m) := by
       have h := qmp (r - 1 + m) (by omega) (by omega)
       simpa [w', w, show r - 1 + m + 1 - m = r by omega] using h.symm
      rw [hpr]
      split_ifs with hj1
      ·
       constructor
       · intro _; exact (qbo (r - 1 + m) (by omega) j (by omega)).1 (by omega)
       · intro hrj; omega
      ·
       constructor
       · intro hjr; exact (qbo (r - 1 + m) (by omega) (j - 1 + m) (by omega)).1 (by omega)
       · intro hrj; exact (qbo (r - 1 + m) (by omega) (j - 1 + m) (by omega)).2 (by omega)
   have q4o : ∀ z : T.Vert, z ≠ qcc →
     (∀ j (hj : j < k), reg z (G j hj) ≠ 0) ∧
     (∀ r s (hr : r < k) (hs : s < k), r ≤ s → reg z (G r hr) = 1 → reg z (G s hs) = 1) := by
    intro z hzv0
    by_cases hzu : z = u
    ·
     subst hzu
     constructor
     ·
      intro j hj
      by_cases hji : j < i
      · rw [(qqo i (by omega) j hj).1 hji]; decide
      · rw [(qqo i (by omega) j hj).2 (by omega)]; decide
     ·
      intro r s hr hs hrs h1
      have hri : i ≤ r := by
       by_contra hlt
       rw [(qqo i (by omega) r hr).1 (by omega)] at h1; cases h1
      exact (qqo i (by omega) s hs).2 (by omega)
    ·
     have qio : p z ≠ q4n := fun h => hzv0 (qgn z qcc hzu (zy i).symm (h.trans qz2.symm))
     constructor
     ·
      intro j hj
      rw [qa1 z hzu, qms j hj]
      split_ifs with hj1
      · exact (qbk (p z) qio).1 j (by omega)
      · exact (qbk (p z) qio).1 (j - 1 + m) (by omega)
     ·
      intro r s hr hs hrs h1
      rw [qa1 z hzu, qms s hs]
      rw [qa1 z hzu, qms r hr] at h1
      by_cases hrc : r ≤ i - 1
      ·
       rw [dif_pos hrc] at h1
       by_cases hsc : s ≤ i - 1
       ·
        rw [dif_pos hsc]
        exact (qbk (p z) qio).2 r s (by omega) (by omega) hrs h1
       ·
        rw [dif_neg hsc]
        exact (qbk (p z) qio).2 r (s - 1 + m) (by omega) (by omega) (by omega) h1
      ·
       rw [dif_neg hrc] at h1
       rw [dif_neg (by omega)]
       exact (qbk (p z) qio).2 (r - 1 + m) (s - 1 + m) (by omega) (by omega) (by omega) h1
   have qkn : ∀ (F : qab T qk) (a z : T.Vert),
     T.qaj a F.1 → z ≠ a → regSet reg a (reg z F) ⊂ regSet reg z (reg z F) := by
    intro F a z hinc hza
    by_cases ha_u : a = u
    ·
     subst ha_u
     have hzu : z ≠ u := hza
     by_cases hzv0 : z = qcc
     ·
      subst hzv0
      rw [(qk5 F).1]
      rw [Finset.ssubset_iff_of_subset]
      ·
       refine ⟨FL, (qo _ _ _ _).mpr (qk5 FL).1, ?_⟩
       rw [qo, qgo]; decide
      · intro K _; exact (qo _ _ _ _).mpr (qk5 K).1
     ·
      have qio : p z ≠ q4n := fun h => hzv0 (qgn z qcc hzu (zy i).symm (h.trans qz2.symm))
      obtain ⟨_, r, hr1, hr2, hrq⟩ := qwm F.1 hinc
      have q8g : qFi F = G' r (by omega) := Subtype.ext hrq
      have qwn : reg z F = reg' (p z) (G' r (by omega)) := by rw [qa1 z hzu, q8g]
      have hne0 : reg z F ≠ 0 := by
       rw [qwn]; exact (qbk (p z) qio).1 r (by omega)
      have h12 : reg z F = 1 ∨ reg z F = 2 := by
       generalize hc : reg z F = c at hne0 ⊢
       fin_cases c
       · exact (hne0 rfl).elim
       · exact Or.inl rfl
       · exact Or.inr rfl
      rcases h12 with hc1 | hc2
      ·
       rw [hc1]
       have qqp : reg' (p z) (G' (i - 1 + m) (by omega)) = 1 :=
        (qbk (p z) qio).2 r (i - 1 + m) (by omega) (by omega) hr2 (qwn.symm.trans hc1)
       have qo3 : T'.qaj wR' (G' (i - 1 + m) (by omega)).1 :=
        (T'.zm hT' zo (i - 1 + m) wR').mpr
         (Or.inr (Or.inr (by simp [wR', w', show i - 1 + m + 1 = i + m by omega])))
       have qu1 : p z ≠ wR' := by
        intro h; rw [h] at qqp
        have h2 := (qbo (i + m) (by omega) (i - 1 + m) (by omega)).1 (by omega)
        rw [h2] at qqp; cases qqp
       have qff := qc0 (G' (i - 1 + m) (by omega)) wR' (p z) qo3 qu1
       rw [qqp] at qff
       rw [Finset.ssubset_iff_of_subset]
       ·
        obtain ⟨K', hK'z, hK'R⟩ := Finset.exists_of_ssubset qff
        obtain ⟨K, hKneL, hKneR, hKq⟩ := qie K'
        refine ⟨K, ?_, ?_⟩
        · rw [qo, qa1 z hzu, hKq]; exact (qo _ _ _ _).mp hK'z
        ·
         rw [qo, qau K hKneL hKneR]
         have hne1 : reg' wR' (qFi K) ≠ 1 := by
          rw [hKq]; exact mt (qo _ _ _ _).mpr hK'R
         rw [if_neg hne1]
         split_ifs <;> decide
       ·
        intro K hK
        rw [qo] at hK ⊢
        rw [qa1 z hzu]
        by_cases hKL : K = FL
        · subst hKL; rw [qgo] at hK; cases hK
        ·
         by_cases hKR : K = FR
         · subst hKR; rw [qmr]; exact qqp
         ·
          rw [qau K hKL hKR] at hK
          have hR1 : reg' wR' (qFi K) = 1 := by
           by_contra hne1
           rw [if_neg hne1] at hK
           split_ifs at hK <;> cases hK
          exact (qo _ _ _ _).mp (qff.1 ((qo _ _ _ _).mpr hR1))
      ·
       rw [hc2]
       have qqq : reg' (p z) (G' (i - 1) (by omega)) = 2 := by
        have zch : reg' (p z) (G' (i - 1) (by omega)) ≠ 0 :=
         (qbk (p z) qio).1 (i - 1) (by omega)
        have zci : reg' (p z) (G' (i - 1) (by omega)) ≠ 1 := fun h1 => by
         have := (qbk (p z) qio).2 (i - 1) r (by omega) (by omega) hr1 h1
         rw [← qwn, hc2] at this; cases this
        have hfin : ∀ c : Fin 3, c ≠ 0 → c ≠ 1 → c = 2 := by decide
        exact hfin _ zch zci
       have qo4 : T'.qaj wL' (G' (i - 1) (by omega)).1 :=
        (T'.zm hT' zo (i - 1) wL').mpr (Or.inr (Or.inl rfl))
       have qu2 : p z ≠ wL' := by
        intro h; rw [h] at qqq
        have h1 := (qbo (i - 1) (by omega) (i - 1) (by omega)).2 le_rfl
        rw [h1] at qqq; cases qqq
       have qff := qc0 (G' (i - 1) (by omega)) wL' (p z) qo4 qu2
       rw [qqq] at qff
       rw [Finset.ssubset_iff_of_subset]
       ·
        obtain ⟨K', hK'z, hK'L⟩ := Finset.exists_of_ssubset qff
        obtain ⟨K, hKneL, hKneR, hKq⟩ := qie K'
        refine ⟨K, ?_, ?_⟩
        · rw [qo, qa1 z hzu, hKq]; exact (qo _ _ _ _).mp hK'z
        ·
         rw [qo, qau K hKneL hKneR]
         have hne2 : reg' wL' (qFi K) ≠ 2 := by
          rw [hKq]; exact mt (qo _ _ _ _).mpr hK'L
         rw [if_neg hne2]
         split_ifs <;> decide
       ·
        intro K hK
        rw [qo] at hK ⊢
        rw [qa1 z hzu]
        by_cases hKL : K = FL
        · subst hKL; rw [qmq]; exact qqq
        ·
         by_cases hKR : K = FR
         · subst hKR; rw [qhy] at hK; cases hK
         ·
          rw [qau K hKL hKR] at hK
          have hL2 : reg' wL' (qFi K) = 2 := by
           by_cases h1 : reg' wR' (qFi K) = 1
           · rw [if_pos h1] at hK; cases hK
           ·
            rw [if_neg h1] at hK
            by_cases h2 : reg' wL' (qFi K) = 2
            · exact h2
            · rw [if_neg h2] at hK; cases hK
          exact (qo _ _ _ _).mp (qff.1 ((qo _ _ _ _).mpr hL2))
    ·
     by_cases hz_u : z = u
     ·
      subst hz_u
      have hau : a ≠ u := Ne.symm hza
      have qu3 : T'.qaj (p a) (qFi F).1 := qjp a F.1 hinc
      by_cases hFL : F = FL
      ·
       subst hFL
       rw [qgo]
       have qsj : a = qcc ∨ a = w (i - 1) := by
        have h1 := (T.zm hT qk (i - 1) a).mp hinc
        rcases h1 with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exfalso; apply hau; simpa [u, w, show i - 1 + 1 = i by omega] using h
       rcases qsj with rfl | rfl
       ·
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨FL, (qo _ _ _ _).mpr qgo, by rw [qo, (qk5 FL).1]; decide⟩
        · intro K hK; rw [qo, (qk5 K).1] at hK; cases hK
       · exact hU2
      ·
       by_cases hFR : F = FR
       ·
        subst hFR
        rw [qhy]
        have qsj : a = qcc ∨ a = w (i + 1) := by
         have h1 := (T.zm hT qk i a).mp hinc
         rcases h1 with h | h | h
         · exact Or.inl h
         · exact (hau h).elim
         · exact Or.inr h
        rcases qsj with rfl | rfl
        ·
         rw [Finset.ssubset_iff_of_subset]
         · exact ⟨FR, (qo _ _ _ _).mpr qhy, by rw [qo, (qk5 FR).1]; decide⟩
         · intro K hK; rw [qo, (qk5 K).1] at hK; cases hK
        · exact hU1
       ·
        rw [qau F hFL hFR]
        by_cases hR1 : reg' wR' (qFi F) = 1
        ·
         rw [if_pos hR1]
         by_cases hpa : p a = wR'
         ·
          have qwo : a = w (i + 1) := qgn a (w (i + 1)) hau qeb (hpa.trans qo2)
          rw [qwo]; exact hU1
         ·
          have qff := qc0 (qFi F) (p a) wR' qu3 (Ne.symm hpa)
          rw [hR1] at qff
          have zcj : regSet reg a 1 ⊂ regSet reg (w (i + 1)) 1 :=
           qkm a (w (i + 1)) hau qeb 1 (by rw [← qo2]; exact qff)
          exact zcj.trans hU1
        ·
         rw [if_neg hR1]
         by_cases hL2 : reg' wL' (qFi F) = 2
         ·
          rw [if_pos hL2]
          by_cases hpa : p a = wL'
          ·
           have qwo : a = w (i - 1) := qgn a (w (i - 1)) hau qcz (hpa.trans qo1)
           rw [qwo]; exact hU2
          ·
           have qff := qc0 (qFi F) (p a) wL' qu3 (Ne.symm hpa)
           rw [hL2] at qff
           have qsk : regSet reg a 2 ⊂ regSet reg (w (i - 1)) 2 :=
            qkm a (w (i - 1)) hau qcz 2 (by rw [← qo1]; exact qff)
           exact qsk.trans hU2
         ·
          rw [if_neg hL2]
          have qz7 : a ≠ qcc := by
           rintro rfl
           obtain ⟨r, hrdeg, hfr⟩ := (T.qer qk F.1).mp hinc
           have hr0 : r ≠ 0 := fun h => F.2 (hfr.trans (by simp [h]))
           have hri : r ≠ i := fun h => hFL (Subtype.ext (hfr.trans (by rw [h, qoz])))
           have hri1 : r ≠ i + 1 := fun h => hFR (Subtype.ext (hfr.trans (by rw [h, qo0])))
           have hFq : F = G (r - 1) (by omega) := Subtype.ext (by
            rw [hfr]; change _ = T.face ((T.σ ^ (r - 1 + 1)) qk); rw [show r - 1 + 1 = r by omega])
           rw [hFq, qms (r - 1) (by omega)] at hR1 hL2
           by_cases hlt : r - 1 ≤ i - 1
           ·
            rw [dif_pos hlt] at hL2
            exact hL2 ((qbo (i - 1) (by omega) (r - 1) (by omega)).1 (by omega))
           ·
            rw [dif_neg hlt] at hR1
            exact hR1 ((qbo (i + m) (by omega) (r - 1 - 1 + m) (by omega)).2 (by omega))
          have qde : p a ≠ q4n :=
           fun h => qz7 (qgn a qcc hau (zy i).symm (h.trans qz2.symm))
          have q4p : ∀ K' : qab T' zo, reg' (p a) K' = 0 → reg' wR' K' ≠ 1 := by
           intro K' hK'0
           by_cases hpa : p a = wR'
           · rw [← hpa, hK'0]; decide
           ·
            have qff := qc0 (qFi F) (p a) wR' qu3 (Ne.symm hpa)
            generalize hc1 : reg' wR' (qFi F) = c1 at hR1 qff
            fin_cases c1
            ·
             have hmem : K' ∈ regSet reg' wR' 0 := qff.1 ((qo _ _ _ _).mpr hK'0)
             rw [(qo _ _ _ _).mp hmem]; decide
            · exact (hR1 rfl).elim
            ·
             by_cases htop : i + m = k'
             ·
              have hw2 : wR' = w' k' := by simp [wR', htop]
              rw [hw2, (qoy K').2.2]; decide
             ·
              have q8h : reg' (p a) (G' (i - 1 + m) (by omega)) = 1 := by
               have hne0 : reg' (p a) (G' (i - 1 + m) (by omega)) ≠ 0 :=
                (qbk (p a) qde).1 (i - 1 + m) (by omega)
               have hne2 : reg' (p a) (G' (i - 1 + m) (by omega)) ≠ 2 := fun h2 => by
                have qo3 : T'.qaj wR' (G' (i - 1 + m) (by omega)).1 :=
                 (T'.zm hT' zo (i - 1 + m) wR').mpr
                  (Or.inr (Or.inr (by simp [wR', w', show i - 1 + m + 1 = i + m by omega])))
                have hrev := qc0 (G' (i - 1 + m) (by omega)) wR' (p a) qo3 hpa
                rw [h2] at hrev
                exact (qff.trans hrev).ne rfl
               have hfin : ∀ c : Fin 3, c ≠ 0 → c ≠ 2 → c = 1 := by decide
               exact hfin _ hne0 hne2
              have qz8 : reg' (p a) (G' (i + m) (by omega)) = 1 :=
               (qbk (p a) qde).2 (i - 1 + m) (i + m) (by omega) (by omega) (by omega) q8h
              have qwp : T'.qaj wR' (G' (i + m) (by omega)).1 :=
               (T'.zm hT' zo (i + m) wR').mpr (Or.inr (Or.inl rfl))
              have qsk := qc0 (G' (i + m) (by omega)) wR' (p a) qwp hpa
              rw [qz8] at qsk
              intro h1
              have hmem : K' ∈ regSet reg' (p a) 1 := qsk.1 ((qo _ _ _ _).mpr h1)
              rw [(qo _ _ _ _).mp hmem] at hK'0; cases hK'0
          have q4q : ∀ K' : qab T' zo, reg' (p a) K' = 0 → reg' wL' K' ≠ 2 := by
           intro K' hK'0
           by_cases hpa : p a = wL'
           · rw [← hpa, hK'0]; decide
           ·
            have qff := qc0 (qFi F) (p a) wL' qu3 (Ne.symm hpa)
            generalize hc2 : reg' wL' (qFi F) = c2 at hL2 qff
            fin_cases c2
            ·
             have hmem : K' ∈ regSet reg' wL' 0 := qff.1 ((qo _ _ _ _).mpr hK'0)
             rw [(qo _ _ _ _).mp hmem]; decide
            ·
             by_cases hbot : i - 1 = 0
             ·
              have hw1 : wL' = T'.dst zo := by simp [wL', w', hbot]
              rw [hw1, (qoy K').2.1]; decide
             ·
              have q8i : reg' (p a) (G' (i - 1) (by omega)) = 2 := by
               have hne0 : reg' (p a) (G' (i - 1) (by omega)) ≠ 0 :=
                (qbk (p a) qde).1 (i - 1) (by omega)
               have hne1 : reg' (p a) (G' (i - 1) (by omega)) ≠ 1 := fun h1 => by
                have qo4 : T'.qaj wL' (G' (i - 1) (by omega)).1 :=
                 (T'.zm hT' zo (i - 1) wL').mpr (Or.inr (Or.inl rfl))
                have hrev := qc0 (G' (i - 1) (by omega)) wL' (p a) qo4 hpa
                rw [h1] at hrev
                exact (qff.trans hrev).ne rfl
               have hfin : ∀ c : Fin 3, c ≠ 0 → c ≠ 1 → c = 2 := by decide
               exact hfin _ hne0 hne1
              have qz9 : reg' (p a) (G' (i - 2) (by omega)) = 2 := by
               have hne0 : reg' (p a) (G' (i - 2) (by omega)) ≠ 0 :=
                (qbk (p a) qde).1 (i - 2) (by omega)
               have hne1 : reg' (p a) (G' (i - 2) (by omega)) ≠ 1 := fun h1 => by
                have := (qbk (p a) qde).2 (i - 2) (i - 1) (by omega) (by omega) (by omega) h1
                rw [q8i] at this; cases this
               have hfin : ∀ c : Fin 3, c ≠ 0 → c ≠ 1 → c = 2 := by decide
               exact hfin _ hne0 hne1
              have qwq : T'.qaj wL' (G' (i - 2) (by omega)).1 :=
               (T'.zm hT' zo (i - 2) wL').mpr
                (Or.inr (Or.inr (by simp [wL', w', show i - 2 + 1 = i - 1 by omega])))
              have qsk := qc0 (G' (i - 2) (by omega)) wL' (p a) qwq hpa
              rw [qz9] at qsk
              intro h2
              have hmem : K' ∈ regSet reg' (p a) 2 := qsk.1 ((qo _ _ _ _).mpr h2)
              rw [(qo _ _ _ _).mp hmem] at hK'0; cases hK'0
            · exact (hL2 rfl).elim
          rw [Finset.ssubset_iff_of_subset]
          ·
           obtain ⟨zeo, hK0L, hK0R, hK0q⟩ := qie (G' (i - 1) (by omega))
           refine ⟨zeo, ?_, ?_⟩
           ·
            rw [qo, qau zeo hK0L hK0R, hK0q]
            have hR2 := (qbo (i + m) (by omega) (i - 1) (by omega)).1 (by omega)
            have hL1 := (qbo (i - 1) (by omega) (i - 1) (by omega)).2 le_rfl
            rw [hR2, hL1]; decide
           ·
            rw [qo, qa1 a hau, hK0q]
            exact (qbk (p a) qde).1 (i - 1) (by omega)
          ·
           intro K hK
           rw [qo, qa1 a hau] at hK
           have hKL : K ≠ FL := by
            rintro rfl; rw [qmq] at hK
            exact (qbk (p a) qde).1 (i - 1) (by omega) hK
           have hKR : K ≠ FR := by
            rintro rfl; rw [qmr] at hK
            exact (qbk (p a) qde).1 (i - 1 + m) (by omega) hK
           rw [qo, qau K hKL hKR,
            if_neg (q4p (qFi K) hK), if_neg (q4q (qFi K) hK)]
     ·
      have qwr : p z ≠ p a := fun h => hza (qgn z a hz_u ha_u h)
      have qu3 : T'.qaj (p a) (qFi F).1 := qjp a F.1 hinc
      have qff := qc0 (qFi F) (p a) (p z) qu3 qwr
      rw [qa1 z hz_u]
      exact qkm a z ha_u hz_u _ qff
   exact ⟨reg, qk5, qqo, q4o, qkn⟩
  ·
   have qtu : T.V = 3 := by omega
   have za4 : deg ≤ 2 := by
    by_contra hgt
    have h3 : 3 ≤ deg := by omega
    have h01 : w 0 ≠ w 1 := fun h => by
     have := T.z6 hT qk (r := 0) (s := 1) (by omega) (by omega) h; omega
    have h02 : w 0 ≠ w 2 := fun h => by
     have := T.z6 hT qk (r := 0) (s := 2) (by omega) (by omega) h; omega
    have h12 : w 1 ≠ w 2 := fun h => by
     have := T.z6 hT qk (r := 1) (s := 2) (by omega) (by omega) h; omega
    have qtf : ({qcc, w 0, w 1, w 2} : Finset T.Vert).card = 4 := by
     rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
     · simp [h12]
     · simp [h01, h02]
     · simp [(zy 0).symm, (zy 1).symm, (zy 2).symm]
    have hle := Finset.card_le_univ ({qcc, w 0, w 1, w 2} : Finset T.Vert)
    rw [DartMap.V, qd] at qtu
    change Fintype.card T.Vert = 3 at qtu
    omega
   have zck : deg = 2 := by omega
   have q4r : k = 1 := by omega
   have hw01 : w 0 ≠ w 1 := fun h => by
    have := T.z6 hT qk (r := 0) (s := 1) (by omega) (by omega) h; omega
   have q8j : ∀ z : T.Vert, z = qcc ∨ z = w 0 ∨ z = w 1 := by
    have q8k : ({qcc, w 0, w 1} : Finset T.Vert).card = 3 := by
     rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
     · simp [hw01]
     · simp [(zy 0).symm, (zy 1).symm]
    have qws : ({qcc, w 0, w 1} : Finset T.Vert) = Finset.univ := by
     apply Finset.eq_univ_of_card
     rw [q8k]
     rw [DartMap.V, qd] at qtu
     exact qtu.symm
    intro z
    have hz : z ∈ ({qcc, w 0, w 1} : Finset T.Vert) := by rw [qws]; exact Finset.mem_univ z
    simpa using hz
   let reg : T.Vert → qab T qk → Fin 3 := fun z _ =>
    if z = qcc then 0 else if z = w 0 then 1 else 2
   refine ⟨reg, ?_, ?_, ?_, ?_⟩
   ·
    intro F
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [reg]; change (if qcc = qcc then 0 else if qcc = w 0 then 1 else 2) = 0; simp
    ·
     dsimp only [reg]; change (if w 0 = qcc then 0 else if w 0 = w 0 then 1 else 2) = 1
     rw [if_neg (zy 0), if_pos rfl]
    ·
     dsimp only [reg]
     change (if w k = qcc then 0 else if w k = w 0 then 1 else 2) = 2
     rw [q4r, if_neg (zy 1), if_neg hw01.symm]
   ·
    intro r hr j hj
    have hj0 : j = 0 := by omega
    subst hj0
    constructor
    ·
     intro hlt
     have hr1 : r = 1 := by omega
     subst hr1
     dsimp only [reg]; change (if w 1 = qcc then 0 else if w 1 = w 0 then 1 else 2) = 2
     rw [if_neg (zy 1), if_neg hw01.symm]
    ·
     intro hle
     have hr0 : r = 0 := by omega
     subst hr0
     dsimp only [reg]; change (if w 0 = qcc then 0 else if w 0 = w 0 then 1 else 2) = 1
     rw [if_neg (zy 0), if_pos rfl]
   ·
    intro z hzv0
    refine ⟨fun j hj => ?_, fun r s hr hs _ h1 => ?_⟩
    · dsimp only [reg]; rw [if_neg hzv0]; split_ifs <;> decide
    · exact h1
   ·
    intro F a z _ hza
    have qa1 : reg a F ≠ reg z F := by
     rcases q8j a with rfl | rfl | rfl <;> rcases q8j z with rfl | rfl | rfl
     · exact (hza rfl).elim
     · simp [reg, zy 0]
     · simp [reg, zy 1, hw01.symm]
     · simp [reg, zy 0]
     · exact (hza rfl).elim
     · simp [reg, zy 0, zy 1, hw01.symm]
     · simp [reg, zy 1, hw01.symm]
     · simp [reg, zy 0, zy 1, hw01.symm]
     · exact (hza rfl).elim
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨F, (qo _ _ _ _).mpr rfl, by rw [qo]; exact qa1⟩
    · intro K _; exact (qo _ _ _ _).mpr rfl
theorem qc5 {D : Type} [Fintype D] (T : DartMap D)
  (hT : T.q8) (hV3 : 3 ≤ T.V) :
  ∃ pos : T.Vert → Plane, z9 T.graph pos := by
 obtain ⟨qk⟩ := hT.1.1.1
 obtain ⟨reg, _, _, _, qkn⟩ := qjq T hT hV3 qk
 have q4s : ∀ a b z : T.Vert, T.graph.Adj a b → z ≠ a → z ≠ b →
   ∃ c : Fin 3, regSet reg a c ⊂ regSet reg z c ∧ regSet reg b c ⊂ regSet reg z c := by
  rintro a b z ⟨_, e, rfl, rfl⟩ hza hzb
  have zcl := T.qnk hT e
  by_cases hf : T.face e ≠ T.face qk
  ·
   let F : qab T qk := ⟨T.face e, hf⟩
   refine ⟨reg z F, qkn F (T.src e) z ⟨e, rfl, rfl⟩ hza,
    qkn F (T.dst e) z ⟨T.φ e, T.src_φ e, T.face_φ e⟩ hzb⟩
  ·
   push Not at hf
   have hf' : T.face (T.α e) ≠ T.face qk := fun h => zcl (hf.trans h.symm)
   let F : qab T qk := ⟨T.face (T.α e), hf'⟩
   have q8l : T.qaj (T.src e) F.1 :=
    ⟨T.φ (T.α e), by rw [T.src_φ]; simp [DartMap.dst, T.α_sq], T.face_φ (T.α e)⟩
   refine ⟨reg z F, qkn F (T.src e) z q8l hza,
    qkn F (T.dst e) z ⟨T.α e, rfl, rfl⟩ hzb⟩
 let f : T.Vert → Fin 3 → ℝ := fun v c => ((regSet reg v c).card : ℝ)
 let C : ℝ := (Fintype.card (qab T qk) : ℝ)
 have qtv : ∀ v : T.Vert, f v 0 + f v 1 + f v 2 = C := by
  intro v
  have hnat : Fintype.card (qab T qk) = ∑ c : Fin 3, (regSet reg v c).card := by
   simpa [regSet] using (Finset.card_eq_sum_card_fiberwise (f := reg v)
    (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _))
  rw [Fin.sum_univ_three] at hnat
  dsimp only [f, C]
  exact_mod_cast hnat.symm
 have qqr : ∀ a b z : T.Vert, T.graph.Adj a b → z ≠ a → z ≠ b →
   ∃ c : Fin 3, f a c < f z c ∧ f b c < f z c := by
  intro a b z hab hza hzb
  obtain ⟨c, hca, hcb⟩ := q4s a b z hab hza hzb
  exact ⟨c, Nat.cast_lt.mpr (Finset.card_lt_card hca), Nat.cast_lt.mpr (Finset.card_lt_card hcb)⟩
 let pos : T.Vert → Plane := fun v => WithLp.toLp 2 ![f v 0, f v 1]
 have q8m : ∀ v : T.Vert, pos v 0 = f v 0 := fun _ => rfl
 have q8n : ∀ v : T.Vert, pos v 1 = f v 1 := fun _ => rfl
 have qif : ∀ (s t s' t' : ℝ) (u v x y : T.Vert),
   s + t = 1 → s' + t' = 1 →
   s • pos u + t • pos v = s' • pos x + t' • pos y →
   ∀ c : Fin 3, s * f u c + t * f v c = s' * f x c + t' * f y c := by
  intro s t s' t' u v x y hst hst' heq c
  have h0 : s * f u 0 + t * f v 0 = s' * f x 0 + t' * f y 0 := by
   have := congrArg (fun p : Plane => p 0) heq; simpa [q8m] using this
  have h1 : s * f u 1 + t * f v 1 = s' * f x 1 + t' * f y 1 := by
   have := congrArg (fun p : Plane => p 1) heq; simpa [q8n] using this
  fin_cases c
  · exact h0
  · exact h1
  ·
   have huC : s * (f u 0 + f u 1 + f u 2) = s * C := by rw [qtv u]
   have hvC : t * (f v 0 + f v 1 + f v 2) = t * C := by rw [qtv v]
   have hxC : s' * (f x 0 + f x 1 + f x 2) = s' * C := by rw [qtv x]
   have hyC : t' * (f y 0 + f y 1 + f y 2) = t' * C := by rw [qtv y]
   have hC1 : (s + t) * C = (s' + t') * C := by rw [hst, hst']
   change s * f u 2 + t * f v 2 = s' * f x 2 + t' * f y 2
   linarith
 have hinj : Function.Injective pos := by
  intro u v q4t
  by_contra huv
  have q4u : ∃ a : T.Vert, T.graph.Adj u a ∧ a ≠ v := by
   induction u using Quotient.ind with
   | _ du =>
    change ∃ a : T.Vert, T.graph.Adj (T.src du) a ∧ a ≠ v
    have qmo := T.qb9 hT (T.src du)
    have h01 : T.dst ((T.σ ^ 0) du) ≠ T.dst ((T.σ ^ 1) du) := fun h => by
     have := T.z6 hT du (r := 0) (s := 1) (by omega) (by omega) h; omega
    by_cases h0 : T.dst ((T.σ ^ 0) du) ≠ v
    · exact ⟨T.dst ((T.σ ^ 0) du), (T.qhs hT du _).mpr ⟨0, by omega, rfl⟩, h0⟩
    ·
     push Not at h0
     exact ⟨T.dst ((T.σ ^ 1) du), (T.qhs hT du _).mpr ⟨1, by omega, rfl⟩,
      fun h1 => h01 (h0.trans h1.symm)⟩
  obtain ⟨a, hua, hav⟩ := q4u
  obtain ⟨c, hcu, _⟩ := qqr u a v hua (Ne.symm huv) (Ne.symm hav)
  have hfc : f u c = f v c := by
   have := qif 1 0 1 0 u u v v (by ring) (by ring) (by simpa using q4t) c
   linarith
  linarith
 refine ⟨pos, hinj, ?_, ?_⟩
 ·
  rintro u v huv w ⟨s, t, hs, ht, hst, heq⟩
  have hwu : w ≠ u := by
   intro q8o; rw [q8o] at heq
   have hvu : pos v = pos u := by
    have h1 : t • (pos v - pos u) = 0 := by
     have : s • pos u + t • pos v - (s + t) • pos u = 0 := by rw [hst, one_smul, heq, sub_self]
     rw [add_smul] at this
     simpa [smul_sub] using this
    have h2 : pos v - pos u = 0 := (smul_eq_zero.mp h1).resolve_left (ne_of_gt ht)
    exact sub_eq_zero.mp h2
   exact huv.ne (hinj hvu.symm)
  have hwv : w ≠ v := by
   intro q8p; rw [q8p] at heq
   have huv' : pos u = pos v := by
    have h1 : s • (pos u - pos v) = 0 := by
     have : s • pos u + t • pos v - (s + t) • pos v = 0 := by rw [hst, one_smul, heq, sub_self]
     rw [add_smul] at this
     simpa [smul_sub] using this
    have h2 : pos u - pos v = 0 := (smul_eq_zero.mp h1).resolve_left (ne_of_gt hs)
    exact sub_eq_zero.mp h2
   exact huv.ne (hinj huv')
  obtain ⟨c, hcu, hcv⟩ := qqr u v w huv hwu hwv
  have hfc : s * f u c + t * f v c = f w c := by
   have := qif s t 1 0 u v w w hst (by ring) (by simpa using heq) c
   linarith
  have h1 : s * f u c < s * f w c := mul_lt_mul_of_pos_left hcu hs
  have h2 : t * f v c < t * f w c := mul_lt_mul_of_pos_left hcv ht
  have h3 : (s + t) * f w c = f w c := by rw [hst, one_mul]
  linarith
 ·
  intro u v x y huv hxy hne
  rw [Set.disjoint_left]
  rintro p ⟨s, t, hs, ht, hst, hp1⟩ ⟨s', t', hs', ht', hst', hp2⟩
  have heq : s • pos u + t • pos v = s' • pos x + t' • pos y := hp1.trans hp2.symm
  have qo5 : ∀ (a b c : T.Vert) (q2e qlc q2f qld : ℝ),
    T.graph.Adj a b → T.graph.Adj a c → b ≠ c →
    0 < q2e → 0 < qlc → q2e + qlc = 1 →
    0 < q2f → 0 < qld → q2f + qld = 1 →
    q2e • pos a + qlc • pos b = q2f • pos a + qld • pos c → False := by
   intro a b c q2e qlc q2f qld hab hac hbc hs1 ht1 hst1 hs2 ht2 hst2 heq'
   obtain ⟨c1, h1a, h1b⟩ := qqr a b c hab hac.ne.symm hbc.symm
   obtain ⟨c2, h2a, h2c⟩ := qqr a c b hac hab.ne.symm hbc
   have he1 := qif q2e qlc q2f qld a b a c hst1 hst2 heq' c1
   have he2 := qif q2e qlc q2f qld a b a c hst1 hst2 heq' c2
   have hlt1 : qld < qlc := by
    have h1 : qlc * (f b c1 - f a c1) = qld * (f c c1 - f a c1) := by
     have hs1' : q2e = 1 - qlc := by linarith
     have hs2' : q2f = 1 - qld := by linarith
     rw [hs1', hs2'] at he1; linarith
    have h2 : qlc * (f b c1 - f a c1) < qlc * (f c c1 - f a c1) :=
     mul_lt_mul_of_pos_left (by linarith) ht1
    have h3 : qld * (f c c1 - f a c1) < qlc * (f c c1 - f a c1) := by linarith
    exact lt_of_mul_lt_mul_right h3 (by linarith)
   have hlt2 : qlc < qld := by
    have h1 : qld * (f c c2 - f a c2) = qlc * (f b c2 - f a c2) := by
     have hs1' : q2e = 1 - qlc := by linarith
     have hs2' : q2f = 1 - qld := by linarith
     rw [hs1', hs2'] at he2; linarith
    have h2 : qld * (f c c2 - f a c2) < qld * (f b c2 - f a c2) :=
     mul_lt_mul_of_pos_left (by linarith) ht2
    have h3 : qlc * (f b c2 - f a c2) < qld * (f b c2 - f a c2) := by linarith
    exact lt_of_mul_lt_mul_right h3 (by linarith)
   linarith
  by_cases hux : u = x
  ·
   subst hux
   have hvy : v ≠ y := fun h => hne (by rw [h])
   exact qo5 u v y s t s' t' huv hxy hvy hs ht hst hs' ht' hst' heq
  ·
   by_cases huy : u = y
   ·
    subst huy
    have hvx : v ≠ x := fun h => hne (by rw [h, Sym2.eq_swap])
    exact qo5 u v x s t t' s' huv hxy.symm hvx hs ht hst ht' hs' (by linarith)
     (by rw [add_comm (t' • pos u)]; exact heq)
   ·
    by_cases hvx : v = x
    ·
     subst hvx
     have huy' : u ≠ y := fun h => hne (by rw [h, Sym2.eq_swap])
     exact qo5 v u y t s s' t' huv.symm hxy huy' ht hs (by linarith) hs' ht' hst'
      (by rw [add_comm (t • pos v)]; exact heq)
    ·
     by_cases hvy : v = y
     ·
      subst hvy
      have hux' : u ≠ x := fun h => hne (by rw [h])
      exact qo5 v u x t s t' s' huv.symm hxy.symm hux' ht hs (by linarith) ht' hs'
       (by linarith) (by rw [add_comm (t • pos v), add_comm (t' • pos v)]; exact heq)
     ·
      obtain ⟨cx, hxu, hxv⟩ := qqr u v x huv (Ne.symm hux) (Ne.symm hvx)
      obtain ⟨cy, hyu, hyv⟩ := qqr u v y huv (Ne.symm huy) (Ne.symm hvy)
      obtain ⟨cu, hux', huy'⟩ := qqr x y u hxy hux huy
      obtain ⟨cv, hvx', hvy'⟩ := qqr x y v hxy hvx hvy
      have hcxy : cx ≠ cy := by
       rintro rfl
       have h := qif s t s' t' u v x y hst hst' heq cx
       have h1 : s * f u cx < s * f x cx := mul_lt_mul_of_pos_left hxu hs
       have h2 : t * f v cx < t * f x cx := mul_lt_mul_of_pos_left hxv ht
       have h3 : s * f u cx < s * f y cx := mul_lt_mul_of_pos_left hyu hs
       have h4 : t * f v cx < t * f y cx := mul_lt_mul_of_pos_left hyv ht
       have hx1 : (s + t) * f x cx = f x cx := by rw [hst, one_mul]
       have hy1 : (s + t) * f y cx = f y cx := by rw [hst, one_mul]
       have zcm : s * f u cx + t * f v cx < f x cx := by linarith
       have zcn : s * f u cx + t * f v cx < f y cx := by linarith
       have h5 : s' * (s * f u cx + t * f v cx) < s' * f x cx :=
        mul_lt_mul_of_pos_left zcm hs'
       have h6 : t' * (s * f u cx + t * f v cx) < t' * f y cx :=
        mul_lt_mul_of_pos_left zcn ht'
       have h7 : (s' + t') * (s * f u cx + t * f v cx) = s * f u cx + t * f v cx := by
        rw [hst', one_mul]
       linarith
      have hcuv : cu ≠ cv := by
       rintro rfl
       have h := qif s t s' t' u v x y hst hst' heq cu
       have h1 : s' * f x cu < s' * f u cu := mul_lt_mul_of_pos_left hux' hs'
       have h2 : t' * f y cu < t' * f u cu := mul_lt_mul_of_pos_left huy' ht'
       have h3 : s' * f x cu < s' * f v cu := mul_lt_mul_of_pos_left hvx' hs'
       have h4 : t' * f y cu < t' * f v cu := mul_lt_mul_of_pos_left hvy' ht'
       have hu1 : (s' + t') * f u cu = f u cu := by rw [hst', one_mul]
       have hv1 : (s' + t') * f v cu = f v cu := by rw [hst', one_mul]
       have zco : s' * f x cu + t' * f y cu < f u cu := by linarith
       have zcp : s' * f x cu + t' * f y cu < f v cu := by linarith
       have h5 : s * (s' * f x cu + t' * f y cu) < s * f u cu :=
        mul_lt_mul_of_pos_left zco hs
       have h6 : t * (s' * f x cu + t' * f y cu) < t * f v cu :=
        mul_lt_mul_of_pos_left zcp ht
       have h7 : (s + t) * (s' * f x cu + t' * f y cu) = s' * f x cu + t' * f y cu := by
        rw [hst, one_mul]
       linarith
      have hcxu : cx ≠ cu := by rintro rfl; linarith
      have hcxv : cx ≠ cv := by rintro rfl; linarith
      have hcyu : cy ≠ cu := by rintro rfl; linarith
      have hcyv : cy ≠ cv := by rintro rfl; linarith
      fin_cases cx <;> fin_cases cy <;> fin_cases cu <;> fin_cases cv <;>
       first | exact hcxy rfl | exact hcuv rfl | exact hcxu rfl |
           exact hcxv rfl | exact hcyu rfl | exact hcyv rfl
end
end StraightLine
section BridgeToIsPlanar
open scoped unitInterval
private def qf9 : Plane →ₗ[ℝ] ℝ × ℝ where
 toFun p := (p 0, p 1)
 map_add' _ _ := rfl
 map_smul' _ _ := rfl
private lemma qay : Function.Injective qf9 := by
 intro p q h
 ext i
 fin_cases i
 · exact congrArg Prod.fst h
 · exact congrArg Prod.snd h
lemma qdf {V : Type} {G : SimpleGraph V} {qdg : V → Plane}
  (h : z9 G qdg) : OMA.S_wp_apex_graph.IsPlanar G := by
 classical
 obtain ⟨qwt, q8q, q4v⟩ := h
 let pos : V → ℝ × ℝ := fun v => qf9 (qdg v)
 have hinj : Function.Injective pos := qay.comp qwt
 let ep : G.edgeSet → V × V := fun e => Quot.out e.1
 have qtw : ∀ e : G.edgeSet, s((ep e).1, (ep e).2) = e.1 := fun e => Quot.out_eq e.1
 have qo6 : ∀ e : G.edgeSet, G.Adj (ep e).1 (ep e).2 := fun e => by
  have hmem : s((ep e).1, (ep e).2) ∈ G.edgeSet := by rw [qtw e]; exact e.2
  exact G.mem_edgeSet.mp hmem
 let arc : G.edgeSet → C(unitInterval, ℝ × ℝ) := fun e =>
  {
   toFun := fun t => (1 - (t : ℝ)) • pos (ep e).1 + (t : ℝ) • pos (ep e).2
   continuous_toFun :=
    ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
     (continuous_subtype_val.smul continuous_const) }
 have qjr : ∀ (e : G.edgeSet) (t : unitInterval),
   arc e t = qf9 ((1 - (t : ℝ)) • qdg (ep e).1 + (t : ℝ) • qdg (ep e).2) := by
  intro e t
  simp [arc, pos, map_add, map_smul]
 have qo7 : ∀ (e : G.edgeSet) (t : unitInterval), (t : ℝ) ∈ Set.Ioo 0 1 →
   (1 - (t : ℝ)) • qdg (ep e).1 + (t : ℝ) • qdg (ep e).2 ∈
    openSegment ℝ (qdg (ep e).1) (qdg (ep e).2) := by
  intro e t ht
  exact ⟨1 - (t : ℝ), (t : ℝ), by linarith [ht.2], ht.1, by ring, rfl⟩
 refine ⟨pos, arc, hinj, ?_, ?_, ?_, ?_⟩
 ·
  intro e s t hst
  have h1 := qay ((qjr e s).symm.trans (hst.trans (qjr e t)))
  have qhn : ((s : ℝ) - (t : ℝ)) • (qdg (ep e).2 - qdg (ep e).1) = 0 := by
   have h2 : ((1 - (s : ℝ)) • qdg (ep e).1 + (s : ℝ) • qdg (ep e).2) -
     ((1 - (t : ℝ)) • qdg (ep e).1 + (t : ℝ) • qdg (ep e).2) = 0 := sub_eq_zero.mpr h1
   calc
    ((s : ℝ) - (t : ℝ)) • (qdg (ep e).2 - qdg (ep e).1)
     = ((1 - (s : ℝ)) • qdg (ep e).1 + (s : ℝ) • qdg (ep e).2) -
      ((1 - (t : ℝ)) • qdg (ep e).1 + (t : ℝ) • qdg (ep e).2) := by module
    _ = 0 := h2
  rcases smul_eq_zero.mp qhn with hst0 | hp0
  · exact Subtype.ext (sub_eq_zero.mp hst0)
  · exact ((qo6 e).ne (qwt (sub_eq_zero.mp hp0)).symm).elim
 ·
  intro e
  have h0 : arc e 0 = pos (ep e).1 := by simp [arc]
  have h1 : arc e 1 = pos (ep e).2 := by simp [arc]
  rw [h0, h1, ← qtw e]
  rfl
 ·
  intro e t ht v heq
  have h1 := qay ((qjr e t).symm.trans heq)
  exact q8q (ep e).1 (ep e).2 (qo6 e) v (h1 ▸ qo7 e t ht)
 ·
  intro e f hef s t hs ht heq
  have h1 := qay ((qjr e s).symm.trans (heq.trans (qjr f t)))
  have q0a : s((ep e).1, (ep e).2) ≠ s((ep f).1, (ep f).2) := by
   rw [qtw e, qtw f]
   exact fun h => hef (Subtype.ext h)
  have hdis := q4v (ep e).1 (ep e).2 (ep f).1 (ep f).2 (qo6 e) (qo6 f) q0a
  exact Set.disjoint_left.mp hdis (qo7 e s hs) (h1.symm ▸ qo7 f t ht)
theorem qhz {V : Type} [Fintype V] (G : SimpleGraph V)
  (hV3 : 3 ≤ Fintype.card V) {D : Type} [Fintype D] (qh : DartMap D)
  (qav : qh.qj) (qf8 : V ≃ qh.Vert)
  (qu4 : ∀ u v, G.Adj u v → qh.graph.Adj (qf8 u) (qf8 v)) :
  OMA.S_wp_apex_graph.IsPlanar G := by
 classical
 have qwu : 3 ≤ qh.V := by
  rw [DartMap.V, PermCycles.qd, ← Fintype.card_congr qf8]
  exact hV3
 obtain ⟨qb6, _, qi, qbr, qaw, qip, qqs⟩ :=
  Triangulate.qa6 qh qav qwu
 have qwv : 3 ≤ qi.V := by
  rw [DartMap.V, PermCycles.qd, ← Fintype.card_congr qip]
  rw [DartMap.V, PermCycles.qd] at qwu
  exact qwu
 obtain ⟨q61, _, T, hT, ι, hι⟩ :=
  Triangulate.qdz qi qbr qaw qwv
 have hTV : 3 ≤ T.V := by
  rw [DartMap.V, PermCycles.qd]
  rw [DartMap.V, PermCycles.qd] at qwv
  exact qwv.trans (Fintype.card_le_of_injective ι ι.injective)
 obtain ⟨pos, hpos⟩ := StraightLine.qc5 T hT hTV
 let f : V → T.Vert := fun v => ι (qip (qf8 v))
 have q8r : Function.Injective f := ι.injective.comp (qip.injective.comp qf8.injective)
 have q8s : ∀ u v : V, G.Adj u v → T.graph.Adj (f u) (f v) := fun u v huv =>
  hι _ _ ((qqs _ _).mp (qu4 u v huv))
 exact qdf (qi7 f q8r q8s hpos)
end BridgeToIsPlanar
end FaryProof
namespace Wagner
noncomputable section
open scoped Classical
open SimpleGraph OMA.S_wp_apex_graph FaryProof FaryProof.PermCycles FaryProof.DartMap
abbrev K5 : SimpleGraph (Fin 5) := ⊤
abbrev K33 : SimpleGraph (Fin 3 ⊕ Fin 3) := completeBipartiteGraph (Fin 3) (Fin 3)
def zz {V : Type} (G : SimpleGraph V) : Prop :=
 ¬ IsMinor K5 G ∧ ¬ IsMinor K33 G
lemma qiq {V : Type} (G : SimpleGraph V) (S : Set V) :
  IsMinor (G.induce S) G := by
 refine ⟨fun u => {u.1}, fun u => ⟨u.1, rfl⟩, fun u v huv => ?_, fun u => ?_, fun u v huv => ⟨u.1, rfl, v.1, rfl, huv⟩⟩
 · rw [Set.disjoint_singleton]; exact fun h => huv (Subtype.ext h)
 ·
  have : Nonempty ({u.1} : Set V) := ⟨⟨u.1, rfl⟩⟩
  exact ⟨fun a b => by rw [show a = ⟨u.1, rfl⟩ from Subtype.ext a.2, show b = ⟨u.1, rfl⟩ from Subtype.ext b.2]⟩
lemma qjs {q4w q62 V : Type} {zep : SimpleGraph q4w} {zcq : SimpleGraph q62}
  {G : SimpleGraph V} (h12 : IsMinor zep zcq) (h23 : IsMinor zcq G) :
  IsMinor zep G := by
 obtain ⟨qmt, qn1, q0b, qjj, qd5⟩ := h12
 obtain ⟨q63, qn2, q0c, qo8, qbg⟩ := h23
 let B : q4w → Set V := fun w => ⋃ u ∈ qmt w, q63 u
 refine ⟨B, ?_, ?_, ?_, ?_⟩
 ·
  intro w
  obtain ⟨u, hu⟩ := qn1 w
  obtain ⟨v, hv⟩ := qn2 u
  exact ⟨v, Set.mem_biUnion hu hv⟩
 ·
  intro w w' hww'
  rw [Set.disjoint_left]
  intro v zcr zcs
  rcases Set.mem_iUnion₂.mp zcr with ⟨qfo, zct, zcu⟩
  rcases Set.mem_iUnion₂.mp zcs with ⟨qga, zcv, zcw⟩
  have q4x : qfo ≠ qga := fun h => Set.disjoint_left.mp (q0b w w' hww') zct (h ▸ zcv)
  exact Set.disjoint_left.mp (q0c qfo qga q4x) zcu zcw
 ·
  intro w
  obtain ⟨qqt, qle⟩ := qn1 w
  obtain ⟨qcc, qww⟩ := qn2 qqt
  have q8t : qcc ∈ B w := Set.mem_biUnion qle qww
  have qtx : ∀ (u : q62) (hu : u ∈ qmt w) (x y : V) (hx : x ∈ q63 u) (hy : y ∈ q63 u),
    (G.induce (B w)).Reachable ⟨x, Set.mem_biUnion hu hx⟩ ⟨y, Set.mem_biUnion hu hy⟩ := by
   intro u hu x y hx hy
   let hom : G.induce (q63 u) →g G.induce (B w) := ⟨fun z => ⟨z.1, Set.mem_biUnion hu z.2⟩, fun h => h⟩
   exact Reachable.map hom ((qo8 u).preconnected ⟨x, hx⟩ ⟨y, hy⟩)
  have q8u : ∀ {a b : qmt w}, (zcq.induce (qmt w)).Walk a b →
    ∀ (x y : V) (hx : x ∈ q63 a.1) (hy : y ∈ q63 b.1),
     (G.induce (B w)).Reachable ⟨x, Set.mem_biUnion a.2 hx⟩ ⟨y, Set.mem_biUnion b.2 hy⟩ := by
   intro a b wk
   induction wk with
   | @nil u => intro x y hx hy; exact qtx u.1 u.2 x y hx hy
   | @cons p q _ hpq _ ih =>
    intro x y hx hy
    obtain ⟨xp, hxp, xq, hxq, hpxq⟩ := qbg p.1 q.1 hpq
    have r2 : (G.induce (B w)).Reachable ⟨xp, Set.mem_biUnion p.2 hxp⟩ ⟨xq, Set.mem_biUnion q.2 hxq⟩ :=
     Adj.reachable (show (G.induce (B w)).Adj _ _ from hpxq)
    exact ((qtx p.1 p.2 x xp hx hxp).trans r2).trans (ih xq y hxq hy)
  have : Nonempty (B w) := ⟨⟨qcc, q8t⟩⟩
  refine ⟨fun p q => ?_⟩
  rcases Set.mem_iUnion₂.mp p.2 with ⟨up, hup, hvp⟩
  rcases Set.mem_iUnion₂.mp q.2 with ⟨uq, huq, hvq⟩
  obtain ⟨wk⟩ := (qjj w).preconnected ⟨up, hup⟩ ⟨uq, huq⟩
  exact q8u wk p.1 q.1 hvp hvq
 ·
  intro w w' hww'
  obtain ⟨u, hu, u', hu', huu'⟩ := qd5 w w' hww'
  obtain ⟨x, hx, y, hy, hxy⟩ := qbg u u' huu'
  exact ⟨x, Set.mem_biUnion hu hx, y, Set.mem_biUnion hu' hy, hxy⟩
lemma qa8 {W V : Type} {H : SimpleGraph W} {G : SimpleGraph V}
  (hm : IsMinor H G) (hg : zz G) : zz H :=
 ⟨fun h => hg.1 (qjs h hm), fun h => hg.2 (qjs h hm)⟩
def zv {V : Type} (a b : V) : SimpleGraph V :=
 SimpleGraph.fromEdgeSet {s(a, b)}
lemma qz {V : Type} {a b x y : V} (hab : a ≠ b) :
  (zv a b).Adj x y ↔ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
 rw [zv, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff]
 exact ⟨And.left, fun h => ⟨h, by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hab, hab.symm]⟩⟩
private lemma qes {W V : Type} {H : SimpleGraph W} {G : SimpleGraph V}
  {a b : V} (hab : a ≠ b) (B : W → Set V)
  (hne : ∀ w, (B w).Nonempty)
  (qei : ∀ qet qf1, qet ≠ qf1 → Disjoint (B qet) (B qf1))
  (qam : ∀ w, ((G ⊔ zv a b).induce (B w)).Connected)
  (hadj : ∀ qet qf1, H.Adj qet qf1 → ∃ x ∈ B qet, ∃ y ∈ B qf1, (G ⊔ zv a b).Adj x y)
  (T : Set V) (c d : V) (hc : c ∈ T) (hd : d ∉ T)
  (heb : s(c, d) = s(a, b))
  (hcrossT : ∀ x y, x ∈ T → y ∉ T → (G ⊔ zv a b).Adj x y → x = c ∧ y = d)
  (qck : W) (qmu : c ∈ B qck) (hallT : ∀ w, w ≠ qck → B w ⊆ T) :
  IsMinor H G := by
 let G' := G ⊔ zv a b
 have qsl : ∀ {x y : V}, x ∈ T → y ∈ T → G'.Adj x y → G.Adj x y := by
  intro x y hx hy hxy
  rcases hxy with hG | hE
  · exact hG
  ·
   exfalso
   have hmem : s(x, y) = s(c, d) := by
    rw [heb]
    rcases (qz hab).mp hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Sym2.eq_swap
   rcases Sym2.eq_iff.mp hmem with ⟨_, rfl⟩ | ⟨rfl, _⟩
   · exact hd hy
   · exact hd hx
 have q0d : (G.induce (B qck ∩ T)).Connected := by
  have q34 : ∀ {p q : B qck}, (G'.induce (B qck)).Walk p q →
    (∀ (hp : p.1 ∈ T) (hq : q.1 ∈ T),
     (G.induce (B qck ∩ T)).Reachable ⟨p.1, p.2, hp⟩ ⟨q.1, q.2, hq⟩) ∧
    (p.1 ∉ T → ∀ (hq : q.1 ∈ T),
     (G.induce (B qck ∩ T)).Reachable ⟨c, qmu, hc⟩ ⟨q.1, q.2, hq⟩) := by
   intro p q wk
   induction wk with
   | @nil _ => exact ⟨fun _ _ => .rfl, fun h1 h2 => (h1 h2).elim⟩
   | @cons x y _ hxy _ ih =>
    by_cases hx : x.1 ∈ T <;> by_cases hy : y.1 ∈ T
    ·
     refine ⟨fun hp hq => (Adj.reachable (show (G.induce (B qck ∩ T)).Adj
      ⟨x.1, x.2, hp⟩ ⟨y.1, y.2, hy⟩ from qsl hx hy hxy)).trans (ih.1 hy hq),
      fun hnx => (hnx hx).elim⟩
    ·
     obtain ⟨hxc, _⟩ := hcrossT x.1 y.1 hx hy hxy
     refine ⟨fun hp hq => by
      have hsub : (⟨x.1, x.2, hp⟩ : ↑(B qck ∩ T)) = ⟨c, qmu, hc⟩ := Subtype.ext hxc
      rw [hsub]; exact ih.2 hy hq, fun hnx => (hnx hx).elim⟩
    ·
     obtain ⟨hyc, _⟩ := hcrossT y.1 x.1 hy hx hxy.symm
     refine ⟨fun hp => (hx hp).elim, fun _ hq => by
      have hsub : (⟨y.1, y.2, hy⟩ : ↑(B qck ∩ T)) = ⟨c, qmu, hc⟩ := Subtype.ext hyc
      rw [← hsub]; exact ih.1 hy hq⟩
    · exact ⟨fun hp => (hx hp).elim, fun _ hq => ih.2 hy hq⟩
  have : Nonempty ↑(B qck ∩ T) := ⟨⟨c, qmu, hc⟩⟩
  refine ⟨fun p q => ?_⟩
  obtain ⟨wk⟩ := (qam qck).preconnected ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩
  exact (q34 wk).1 p.2.2 q.2.2
 let B' : W → Set V := fun w => if w = qck then B qck ∩ T else B w
 refine ⟨B', ?_, ?_, ?_, ?_⟩
 ·
  intro w; by_cases hw : w = qck
  · subst w; dsimp [B']; rw [if_pos rfl]; exact ⟨c, qmu, hc⟩
  · dsimp [B']; rw [if_neg hw]; exact hne w
 ·
  intro qet qf1 h12
  have q8v : ∀ w, B' w ⊆ B w := fun w => by
   by_cases h : w = qck <;> simp [B', h, Set.inter_subset_left]
  exact Set.disjoint_of_subset (q8v qet) (q8v qf1) (qei qet qf1 h12)
 ·
  intro w; by_cases hw : w = qck
  · subst w; dsimp only [B']; rw [if_pos rfl]; exact q0d
  ·
   dsimp only [B']; rw [if_neg hw]
   have hsub := hallT w hw
   have heq : G.induce (B w) = G'.induce (B w) := by
    ext x y; simp only [induce_adj]
    exact ⟨Or.inl, fun h => qsl (hsub x.2) (hsub y.2) h⟩
   rw [heq]; exact qam w
 ·
  intro qet qf1 hadj12
  obtain ⟨x, hx, y, hy, hxy⟩ := hadj qet qf1 hadj12
  have hxT : x ∈ T := by
   by_cases hw1 : qet = qck
   ·
    subst qet
    have hw2 : qf1 ≠ qck := hadj12.ne.symm
    have hyT : y ∈ T := hallT qf1 hw2 hy
    by_contra hnx
    obtain ⟨rfl, _⟩ := hcrossT y x hyT hnx hxy.symm
    exact Set.disjoint_left.mp (qei qf1 qck hw2) hy qmu
   · exact hallT qet hw1 hx
  have hyT : y ∈ T := by
   by_cases hw2 : qf1 = qck
   ·
    subst qf1
    have hw1 : qet ≠ qck := hadj12.ne
    by_contra hny
    obtain ⟨rfl, _⟩ := hcrossT x y hxT hny hxy
    exact Set.disjoint_left.mp (qei qet qck hw1) hx qmu
   · exact hallT qf1 hw2 hy
  refine ⟨x, ?_, y, ?_, qsl hxT hyT hxy⟩
  · by_cases h1 : qet = qck <;> [exact (by subst qet; simp [B', hx, hxT]); exact (by simp [B', h1, hx])]
  · by_cases h2 : qf1 = qck <;> [exact (by subst qf1; simp [B', hy, hyT]); exact (by simp [B', h2, hy])]
lemma qej {W V : Type} {H : SimpleGraph W} {G : SimpleGraph V}
  (qmo : ∀ w : W, ∃ qfo qga : W, qfo ≠ qga ∧ H.Adj w qfo ∧ H.Adj w qga)
  (h2conn : ∀ qck : W, (H.induce ({qck}ᶜ : Set W)).Connected)
  (S : Set V) (hsep : ∀ x ∈ S, ∀ y ∉ S, ¬ G.Adj x y)
  {a b : V} (ha : a ∈ S) (hb : b ∉ S)
  (hm : IsMinor H (G ⊔ zv a b)) : IsMinor H G := by
 have hab : a ≠ b := fun h => hb (h ▸ ha)
 let G' := G ⊔ zv a b
 have qqu : ∀ x y : V, x ∈ S → y ∉ S → G'.Adj x y → x = a ∧ y = b := by
  intro x y hx hy hxy
  rcases hxy with hG | hE
  · exact (hsep x hx y hy hG).elim
  ·
   rcases (qz hab).mp hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
   · exact ⟨rfl, rfl⟩
   · exact (hb hx).elim
 obtain ⟨B, hne, qei, qam, hadj⟩ := hm
 have qjt : ∀ w : W, (B w ∩ S).Nonempty → (B w ∩ Sᶜ).Nonempty → a ∈ B w ∧ b ∈ B w := by
  intro w ⟨x, hxB, hxS⟩ ⟨y, hyB, hyC⟩
  obtain ⟨wk⟩ := (qam w).preconnected ⟨x, hxB⟩ ⟨y, hyB⟩
  have qu5 : ∀ {p q : B w}, (G'.induce (B w)).Walk p q →
    p.1 ∈ S → q.1 ∉ S → a ∈ B w ∧ b ∈ B w := by
   intro p q wk'
   induction wk' with
   | @nil _ => intro h1 h2; exact (h2 h1).elim
   | @cons u v _ huv _ ih =>
    intro hu hvq
    by_cases hv : v.1 ∈ S
    · exact ih hv hvq
    ·
     obtain ⟨r1, r2⟩ := qqu u.1 v.1 hu hv huv
     exact ⟨r1 ▸ u.2, r2 ▸ v.2⟩
  exact qu5 wk hxS hyC
 by_cases qsm : ∃ qck : W, a ∈ B qck ∧ b ∈ B qck
 ·
  obtain ⟨qck, qwx, q8w⟩ := qsm
  have qmv : ∀ w : W, w ≠ qck → B w ⊆ S ∨ B w ⊆ Sᶜ := by
   intro w hw
   by_contra h; push Not at h
   obtain ⟨x, hxB, hxC⟩ := Set.not_subset.mp h.1
   obtain ⟨y, hyB, hynC⟩ := Set.not_subset.mp h.2
   obtain ⟨haw, _⟩ := qjt w ⟨y, hyB, by simpa using hynC⟩ ⟨x, hxB, hxC⟩
   exact Set.disjoint_left.mp (qei w qck hw) haw qwx
  have q0e : ∀ qet qf1 : W, qet ≠ qck → qf1 ≠ qck → B qet ⊆ S → B qf1 ⊆ Sᶜ → ¬ H.Adj qet qf1 := by
   intro qet qf1 hw1 _ h1 h2 hadj12
   obtain ⟨x, hx, y, hy, hxy⟩ := hadj qet qf1 hadj12
   obtain ⟨rfl, _⟩ := qqu x y (h1 hx) (h2 hy) hxy
   exact Set.disjoint_left.mp (qei qet qck hw1) hx qwx
  have qo9 : (∀ w, w ≠ qck → B w ⊆ S) ∨ (∀ w, w ≠ qck → B w ⊆ Sᶜ) := by
   by_contra h; push Not at h
   obtain ⟨⟨qet, hw1, hnw1⟩, ⟨qf1, hw2, hnw2⟩⟩ := h
   have hw1C : B qet ⊆ Sᶜ := (qmv qet hw1).resolve_left hnw1
   have hw2S : B qf1 ⊆ S := (qmv qf1 hw2).resolve_right hnw2
   obtain ⟨wk⟩ := (h2conn qck).preconnected ⟨qf1, hw2⟩ ⟨qet, hw1⟩
   have qu6 : ∀ {p q : ({qck}ᶜ : Set W)}, (H.induce ({qck}ᶜ : Set W)).Walk p q →
     B p.1 ⊆ S → B q.1 ⊆ S := by
    intro p q wk'
    induction wk' with
    | @nil _ => exact id
    | @cons u v _ huv _ ih =>
     intro hu
     rcases qmv v.1 v.2 with hvS | hvC
     · exact ih hvS
     · exact (q0e u.1 v.1 u.2 v.2 hu hvC huv).elim
   obtain ⟨x, hx⟩ := hne qet
   exact hw1C hx (qu6 wk hw2S hx)
  rcases qo9 with hallS | hallC
  · exact qes hab B hne qei qam hadj S a b ha hb rfl qqu qck qwx hallS
  ·
   exact qes hab B hne qei qam hadj Sᶜ b a hb (by simpa using ha)
    Sym2.eq_swap (fun x y hxC hynC hxy => by
     obtain ⟨r2, r1⟩ := qqu y x (by simpa using hynC) hxC hxy.symm
     exact ⟨r1, r2⟩) qck q8w hallC
 ·
  push Not at qsm
  have qmv : ∀ w : W, B w ⊆ S ∨ B w ⊆ Sᶜ := by
   intro w; by_contra h; push Not at h
   obtain ⟨x, hxB, hxC⟩ := Set.not_subset.mp h.1
   obtain ⟨y, hyB, hynC⟩ := Set.not_subset.mp h.2
   obtain ⟨haw, hbw⟩ := qjt w ⟨y, hyB, by simpa using hynC⟩ ⟨x, hxB, hxC⟩
   exact qsm w haw hbw
  have q8x : ∀ w : W, (G.induce (B w)).Connected := by
   intro w
   have heq : G.induce (B w) = G'.induce (B w) := by
    ext x y; simp only [induce_adj]
    refine ⟨Or.inl, fun h => ?_⟩
    rcases h with hG | hE
    · exact hG
    ·
     rcases qmv w with hwS | hwC <;>
      rcases (qz hab).mp hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
     exacts [(hb (hwS y.2)).elim, (hb (hwS x.2)).elim, (hwC x.2 ha).elim, (hwC y.2 ha).elim]
   rw [heq]; exact qam w
  by_cases qbz : (∀ w, B w ⊆ S) ∨ (∀ w, B w ⊆ Sᶜ)
  ·
   refine ⟨B, hne, qei, q8x, fun qet qf1 hadj12 => ?_⟩
   obtain ⟨x, hx, y, hy, hxy⟩ := hadj qet qf1 hadj12
   refine ⟨x, hx, y, hy, ?_⟩
   rcases hxy with hG | hE
   · exact hG
   ·
    rcases qbz with hallS | hallC <;>
     rcases (qz hab).mp hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [(hb (hallS qf1 hy)).elim, (hb (hallS qet hx)).elim, (hallC qet hx ha).elim, (hallC qf1 hy ha).elim]
  ·
   exfalso
   push Not at qbz
   obtain ⟨⟨w_c, hwc⟩, ⟨w_s, hws⟩⟩ := qbz
   have hwcC : B w_c ⊆ Sᶜ := (qmv w_c).resolve_left hwc
   have hwsS : B w_s ⊆ S := (qmv w_s).resolve_right hws
   have qli : ∀ qet qf1 : W, B qet ⊆ S → B qf1 ⊆ Sᶜ → H.Adj qet qf1 → a ∈ B qet ∧ b ∈ B qf1 := by
    intro qet qf1 h1 h2 hadj12
    obtain ⟨x, hx, y, hy, hxy⟩ := hadj qet qf1 hadj12
    obtain ⟨rfl, rfl⟩ := qqu x y (h1 hx) (h2 hy) hxy
    exact ⟨hx, hy⟩
   have qwy : ∃ wa wb : W, B wa ⊆ S ∧ B wb ⊆ Sᶜ ∧ H.Adj wa wb := by
    have q4y : ∀ x y : W, H.Reachable x y := by
     intro x y
     obtain ⟨qfo, _, _, hxu1, _⟩ := qmo x
     by_cases hy : y = qfo
     · exact hy ▸ hxu1.reachable
     ·
      let hom : H.induce ({qfo}ᶜ : Set W) →g H := ⟨Subtype.val, fun h => h⟩
      exact Reachable.map hom ((h2conn qfo).preconnected ⟨x, hxu1.ne⟩ ⟨y, hy⟩)
    obtain ⟨wk⟩ := q4y w_s w_c
    have q8y : ∀ {p q : W}, H.Walk p q → B p ⊆ S → B q ⊆ Sᶜ →
      ∃ wa wb : W, B wa ⊆ S ∧ B wb ⊆ Sᶜ ∧ H.Adj wa wb := by
     intro p q wk'
     induction wk' with
     | @nil u => intro h1 h2; obtain ⟨x, hx⟩ := hne u; exact (h2 hx (h1 hx)).elim
     | @cons u v _ huv _ ih =>
      intro hu hq
      rcases qmv v with hvS | hvC
      · exact ih hvS hq
      · exact ⟨u, v, hu, hvC, huv⟩
    exact q8y wk hwsS hwcC
   obtain ⟨wa, wb, hwaS, hwbC, hwab⟩ := qwy
   obtain ⟨_, zcx⟩ := qli wa wb hwaS hwbC hwab
   by_cases qu7 : ∃ u : W, u ≠ wb ∧ B u ⊆ Sᶜ
   ·
    obtain ⟨u, q4x, huC⟩ := qu7
    have qwz : wa ≠ wb := fun h => by
     obtain ⟨x, hx⟩ := hne wa; exact (h ▸ hwbC) hx (hwaS hx)
    obtain ⟨wk⟩ := (h2conn wb).preconnected ⟨wa, qwz⟩ ⟨u, q4x⟩
    have qpa : ∀ {p q : ({wb}ᶜ : Set W)}, (H.induce ({wb}ᶜ : Set W)).Walk p q →
      B p.1 ⊆ S → B q.1 ⊆ S := by
     intro p q wk'
     induction wk' with
     | @nil _ => exact id
     | @cons x y _ hxy _ ih =>
      intro hxS
      rcases qmv y.1 with hyS | hyC
      · exact ih hyS
      · exact (Set.disjoint_left.mp (qei y.1 wb y.2) (qli x.1 y.1 hxS hyC hxy).2 zcx).elim
    obtain ⟨x, hx⟩ := hne u
    exact huC hx (qpa wk hwaS hx)
   ·
    push Not at qu7
    obtain ⟨qfo, qga, hu12, h1, h2⟩ := qmo wb
    have hu1S : B qfo ⊆ S := (qmv qfo).resolve_right (qu7 qfo h1.ne.symm)
    have hu2S : B qga ⊆ S := (qmv qga).resolve_right (qu7 qga h2.ne.symm)
    exact Set.disjoint_left.mp (qei qfo qga hu12)
     (qli qfo wb hu1S hwbC h1.symm).1 (qli qga wb hu2S hwbC h2.symm).1
lemma q4z (w : Fin 5) : ∃ qfo qga : Fin 5, qfo ≠ qga ∧ K5.Adj w qfo ∧ K5.Adj w qga := by
 fin_cases w <;> first
  | exact ⟨1, 2, by decide, by decide, by decide⟩
  | exact ⟨0, 2, by decide, by decide, by decide⟩
  | exact ⟨0, 1, by decide, by decide, by decide⟩
lemma q0f (qck : Fin 5) : (K5.induce ({qck}ᶜ : Set (Fin 5))).Connected := by
 let qqt : Fin 5 := if qck = 0 then 1 else 0
 have qle : qqt ≠ qck := by fin_cases qck <;> decide
 have : Nonempty ({qck}ᶜ : Set (Fin 5)) := ⟨⟨qqt, qle⟩⟩
 have qgp : ∀ v : ({qck}ᶜ : Set (Fin 5)),
   (K5.induce ({qck}ᶜ : Set (Fin 5))).Reachable ⟨qqt, qle⟩ v := fun v =>
  if hv : v.1 = qqt then by rw [show v = ⟨qqt, qle⟩ from Subtype.ext hv]
  else Adj.reachable (show (K5.induce ({qck}ᶜ : Set (Fin 5))).Adj ⟨qqt, qle⟩ v from Ne.symm hv)
 exact ⟨fun a b => (qgp a).symm.trans (qgp b)⟩
lemma q0g (w : Fin 3 ⊕ Fin 3) :
  ∃ qfo qga : Fin 3 ⊕ Fin 3, qfo ≠ qga ∧ K33.Adj w qfo ∧ K33.Adj w qga := by
 rcases w with _ | _
 · exact ⟨Sum.inr 0, Sum.inr 1, by decide, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
 · exact ⟨Sum.inl 0, Sum.inl 1, by decide, Or.inr ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩
lemma qw0 (qck : Fin 3 ⊕ Fin 3) :
  (K33.induce ({qck}ᶜ : Set (Fin 3 ⊕ Fin 3))).Connected := by
 rcases qck with qw1 | qw2
 ·
  let qg0 : Fin 3 := if qw1 = 0 then 1 else 0
  have zcy : (Sum.inl qg0 : Fin 3 ⊕ Fin 3) ≠ Sum.inl qw1 := by fin_cases qw1 <;> decide
  let base : ({Sum.inl qw1}ᶜ : Set (Fin 3 ⊕ Fin 3)) := ⟨Sum.inl qg0, zcy⟩
  let mid : ({Sum.inl qw1}ᶜ : Set (Fin 3 ⊕ Fin 3)) := ⟨Sum.inr 0, by simp⟩
  have : Nonempty ({Sum.inl qw1}ᶜ : Set (Fin 3 ⊕ Fin 3)) := ⟨base⟩
  have hbm : (K33.induce ({Sum.inl qw1}ᶜ : Set (Fin 3 ⊕ Fin 3))).Adj base mid := Or.inl ⟨rfl, rfl⟩
  have qgp : ∀ v : ({Sum.inl qw1}ᶜ : Set (Fin 3 ⊕ Fin 3)),
    (K33.induce ({Sum.inl qw1}ᶜ : Set (Fin 3 ⊕ Fin 3))).Reachable base v := by
   rintro ⟨x | y, hv⟩
   ·
    exact hbm.reachable.trans (Adj.reachable
     (show (K33.induce ({Sum.inl qw1}ᶜ : Set (Fin 3 ⊕ Fin 3))).Adj mid ⟨Sum.inl x, hv⟩ from Or.inr ⟨rfl, rfl⟩))
   ·
    exact Adj.reachable
     (show (K33.induce ({Sum.inl qw1}ᶜ : Set (Fin 3 ⊕ Fin 3))).Adj base ⟨Sum.inr y, hv⟩ from Or.inl ⟨rfl, rfl⟩)
  exact ⟨fun a b => (qgp a).symm.trans (qgp b)⟩
 ·
  let qkc : Fin 3 := if qw2 = 0 then 1 else 0
  have zcz : (Sum.inr qkc : Fin 3 ⊕ Fin 3) ≠ Sum.inr qw2 := by fin_cases qw2 <;> decide
  let base : ({Sum.inr qw2}ᶜ : Set (Fin 3 ⊕ Fin 3)) := ⟨Sum.inr qkc, zcz⟩
  let mid : ({Sum.inr qw2}ᶜ : Set (Fin 3 ⊕ Fin 3)) := ⟨Sum.inl 0, by simp⟩
  have : Nonempty ({Sum.inr qw2}ᶜ : Set (Fin 3 ⊕ Fin 3)) := ⟨base⟩
  have hbm : (K33.induce ({Sum.inr qw2}ᶜ : Set (Fin 3 ⊕ Fin 3))).Adj base mid := Or.inr ⟨rfl, rfl⟩
  have qgp : ∀ v : ({Sum.inr qw2}ᶜ : Set (Fin 3 ⊕ Fin 3)),
    (K33.induce ({Sum.inr qw2}ᶜ : Set (Fin 3 ⊕ Fin 3))).Reachable base v := by
   rintro ⟨x | y, hv⟩
   ·
    exact Adj.reachable
     (show (K33.induce ({Sum.inr qw2}ᶜ : Set (Fin 3 ⊕ Fin 3))).Adj base ⟨Sum.inl x, hv⟩ from Or.inr ⟨rfl, rfl⟩)
   ·
    exact hbm.reachable.trans (Adj.reachable
     (show (K33.induce ({Sum.inr qw2}ᶜ : Set (Fin 3 ⊕ Fin 3))).Adj mid ⟨Sum.inr y, hv⟩ from Or.inl ⟨rfl, rfl⟩))
  exact ⟨fun a b => (qgp a).symm.trans (qgp b)⟩
private def qe5 {V : Type} [Fintype V] (G : SimpleGraph V) : Finset (V × V) :=
 Finset.univ.filter fun p : V × V => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2
lemma qfg {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V)
  (hwf : zz G) :
  ∃ G' : SimpleGraph V, G ≤ G' ∧ G'.Connected ∧ zz G' := by
 generalize hk : (qe5 G).card = k
 induction k using Nat.strong_induction_on generalizing G with
 | h k ih =>
  by_cases qam : G.Connected
  · exact ⟨G, le_rfl, qam, hwf⟩
  ·
   obtain ⟨qlj⟩ := ‹Nonempty V›
   let S : Set V := { x : V | G.Reachable qlj x }
   have q0h : qlj ∈ S := .rfl
   have qw3 : ∃ qnn : V, qnn ∉ S := by
    by_contra hall; push Not at hall
    exact qam ⟨fun x y => (hall x).symm.trans (hall y)⟩
   obtain ⟨qnn, q0i⟩ := qw3
   have hsep : ∀ x ∈ S, ∀ y ∉ S, ¬ G.Adj x y := fun x hx y hy hxy => hy (hx.trans hxy.reachable)
   have hab : qlj ≠ qnn := fun h => q0i (h ▸ q0h)
   let q0j := G ⊔ zv qlj qnn
   have q8z : zz q0j :=
    ⟨fun h => hwf.1 (qej q4z q0f S hsep q0h q0i h),
    fun h => hwf.2 (qej q0g qw0 S hsep q0h q0i h)⟩
   have q2g : G ≤ q0j := le_sup_left
   have qd5 : q0j.Adj qlj qnn := Or.inr ((qz hab).mpr (Or.inl ⟨rfl, rfl⟩))
   have zc0 : qe5 q0j ⊂ qe5 G := by
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨(qlj, qnn), by simp [qe5, hab, hsep qlj q0h qnn q0i], by simp [qe5, qd5]⟩
    ·
     intro p hp
     simp only [qe5, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
     exact ⟨hp.1, fun h => hp.2 (q2g h)⟩
   obtain ⟨G', hle', qcs, hwf'⟩ := ih _ (hk ▸ Finset.card_lt_card zc0) q0j q8z rfl
   exact ⟨G', q2g.trans hle', qcs, hwf'⟩
end
end Wagner
namespace FaryProof
namespace PermCycles
noncomputable section
open scoped Classical
private lemma qc6 {D : Type} (π : Equiv.Perm D) (a b x : D) (k : ℕ)
  (havoid : ∀ j, j < k → (π ^ j) x ≠ a ∧ (π ^ j) x ≠ b) :
  ((π * Equiv.swap a b) ^ k) x = (π ^ k) x := by
 induction k with
 | zero => simp
 | succ k ih =>
  have hk : ((π * Equiv.swap a b) ^ k) x = (π ^ k) x :=
   ih (fun j hj => havoid j (Nat.lt_succ_of_lt hj))
  rw [pow_succ', Equiv.Perm.mul_apply, hk, Equiv.Perm.mul_apply,
   Equiv.swap_apply_of_ne_of_ne (havoid k (Nat.lt_succ_self k)).1
    (havoid k (Nat.lt_succ_self k)).2,
   ← Equiv.Perm.mul_apply, ← pow_succ']
lemma z1 {D : Type} [Fintype D] (π : Equiv.Perm D)
  {a b : D} (hnot : ¬ π.SameCycle a b) (x y : D) :
  (π * Equiv.swap a b).SameCycle x y ↔
   π.SameCycle x y ∨
   ((π.SameCycle a x ∨ π.SameCycle b x) ∧ (π.SameCycle a y ∨ π.SameCycle b y)) := by
 let π' := π * Equiv.swap a b
 have qp3 : ∀ k : ℕ, (π ^ k) b ≠ a := fun k hk => hnot ⟨-(k : ℤ), by
  rw [← hk, ← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add]; simp⟩
 have qp4 : ∀ k : ℕ, (π ^ k) a ≠ b := fun k hk => hnot ⟨k, by simpa using hk⟩
 obtain ⟨kb, hkb0, hkb, qls⟩ := zk π (Equiv.Perm.SameCycle.refl π b)
 obtain ⟨ka, hka0, hka, qlt⟩ := zk π (Equiv.Perm.SameCycle.refl π a)
 have qbh : ∀ j, j < kb → (π' ^ (j + 1)) a = (π ^ (j + 1)) b := by
  intro j hj
  rw [pow_succ, Equiv.Perm.mul_apply]
  have h1 : π' a = π b := by simp [π']
  rw [h1, pow_succ, Equiv.Perm.mul_apply]
  apply qc6
  intro r hr
  refine ⟨?_, ?_⟩
  · rw [← Equiv.Perm.mul_apply, ← pow_succ]; exact qp3 (r + 1)
  · rw [← Equiv.Perm.mul_apply, ← pow_succ]; exact (qls (r + 1) (by omega) (by omega)).1
 have qi8 : (π' ^ kb) a = b := by
  have := qbh (kb - 1) (by omega)
  rw [show kb - 1 + 1 = kb by omega] at this
  exact this.trans hkb
 have qdi : ∀ j, j < ka → (π' ^ (j + 1)) b = (π ^ (j + 1)) a := by
  intro j hj
  rw [pow_succ, Equiv.Perm.mul_apply]
  have h1 : π' b = π a := by simp [π']
  rw [h1, pow_succ, Equiv.Perm.mul_apply]
  apply qc6
  intro r hr
  refine ⟨?_, ?_⟩
  · rw [← Equiv.Perm.mul_apply, ← pow_succ]; exact (qlt (r + 1) (by omega) (by omega)).1
  · rw [← Equiv.Perm.mul_apply, ← pow_succ]; exact qp4 (r + 1)
 have qed : π'.SameCycle a b := (qb π' a b).mpr ⟨kb, qi8⟩
 have qdj : ∀ u, π.SameCycle a u → π'.SameCycle a u := by
  intro u hu
  obtain ⟨k, _, hk⟩ := q2 π hu
  have hmod : (π ^ (k % ka)) a = u := by
   rw [← hk]
   have hmul : ∀ q : ℕ, (π ^ (ka * q)) a = a := by
    intro q; induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hka, ih]
   conv_rhs => rw [← Nat.div_add_mod k ka, add_comm, pow_add, Equiv.Perm.mul_apply, hmul]
  by_cases hm : k % ka = 0
  ·
   have qfh : u = a := by simpa [hm] using hmod.symm
   rw [qfh]
  ·
   have hlt : k % ka < ka := Nat.mod_lt k hka0
   have zs := qdi (k % ka - 1) (by omega)
   rw [show k % ka - 1 + 1 = k % ka by omega, hmod] at zs
   exact qed.trans ((qb π' b u).mpr ⟨k % ka, zs⟩)
 have qc1 : ∀ u, π.SameCycle b u → π'.SameCycle a u := by
  intro u hu
  obtain ⟨k, _, hk⟩ := q2 π hu
  have hmod : (π ^ (k % kb)) b = u := by
   rw [← hk]
   have hmul : ∀ q : ℕ, (π ^ (kb * q)) b = b := by
    intro q; induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hkb, ih]
   conv_rhs => rw [← Nat.div_add_mod k kb, add_comm, pow_add, Equiv.Perm.mul_apply, hmul]
  by_cases hm : k % kb = 0
  ·
   have : u = b := by simpa [hm] using hmod.symm
   subst this; exact qed
  ·
   have hlt : k % kb < kb := Nat.mod_lt k hkb0
   have zs := qbh (k % kb - 1) (by omega)
   rw [show k % kb - 1 + 1 = k % kb by omega, hmod] at zs
   exact (qb π' a u).mpr ⟨k % kb, zs⟩
 have qcd : ∀ u, ¬ π.SameCycle a u → ¬ π.SameCycle b u →
   ∀ k : ℕ, (π' ^ k) u = (π ^ k) u := by
  intro u hua hub k
  apply qc6
  intro j _
  constructor
  ·
   intro heq; exact hua ⟨-(j : ℤ), by
    rw [← heq, ← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add]; simp⟩
  ·
   intro heq; exact hub ⟨-(j : ℤ), by
    rw [← heq, ← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add]; simp⟩
 constructor
 ·
  intro hxy
  by_cases hx : π.SameCycle a x ∨ π.SameCycle b x
  ·
   by_cases hy : π.SameCycle a y ∨ π.SameCycle b y
   · exact Or.inr ⟨hx, hy⟩
   ·
    push Not at hy
    obtain ⟨k, hk⟩ := (qb π' y x).mp hxy.symm
    rw [qcd y hy.1 hy.2 k] at hk
    have hpy : π.SameCycle y x := (qb π y x).mpr ⟨k, hk⟩
    rcases hx with hxa | hxb
    · exact (hy.1 (hxa.trans hpy.symm)).elim
    · exact (hy.2 (hxb.trans hpy.symm)).elim
  ·
   push Not at hx
   obtain ⟨k, hk⟩ := (qb π' x y).mp hxy
   rw [qcd x hx.1 hx.2 k] at hk
   exact Or.inl ((qb π x y).mpr ⟨k, hk⟩)
 ·
  rintro (hxy | ⟨hx, hy⟩)
  ·
   by_cases hxa : π.SameCycle a x
   · exact (qdj x hxa).symm.trans (qdj y (hxa.trans hxy))
   ·
    by_cases hxb : π.SameCycle b x
    · exact (qc1 x hxb).symm.trans (qc1 y (hxb.trans hxy))
    ·
     obtain ⟨k, hk⟩ := (qb π x y).mp hxy
     exact (qb π' x y).mpr ⟨k, (qcd x hxa hxb k).trans hk⟩
  · exact (hx.elim (qdj x) (qc1 x)).symm.trans (hy.elim (qdj y) (qc1 y))
lemma qen {qb5 qb6 : Type} (qbf : Equiv.Perm qb5) (qce : Equiv.Perm qb6)
  (n : ℕ) (x : qb5) :
  ((Equiv.Perm.sumCongr qbf qce) ^ n) (Sum.inl x) = Sum.inl ((qbf ^ n) x) := by
 induction n with
 | zero => rfl
 | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, Equiv.Perm.sumCongr_apply, Sum.map_inl, ← Equiv.Perm.mul_apply, ← pow_succ']
lemma qhb {qb5 qb6 : Type} (qbf : Equiv.Perm qb5) (qce : Equiv.Perm qb6)
  (n : ℕ) (y : qb6) :
  ((Equiv.Perm.sumCongr qbf qce) ^ n) (Sum.inr y) = Sum.inr ((qce ^ n) y) := by
 induction n with
 | zero => rfl
 | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, Equiv.Perm.sumCongr_apply, Sum.map_inr, ← Equiv.Perm.mul_apply, ← pow_succ']
lemma za {qb5 qb6 : Type} [Fintype qb5] [Fintype qb6]
  (qbf : Equiv.Perm qb5) (qce : Equiv.Perm qb6) (a b : qb5) :
  (Equiv.Perm.sumCongr qbf qce).SameCycle (Sum.inl a) (Sum.inl b) ↔ qbf.SameCycle a b := by
 rw [qb, qb]
 constructor
 · rintro ⟨k, hk⟩; rw [qen] at hk; exact ⟨k, Sum.inl.inj hk⟩
 · rintro ⟨k, hk⟩; exact ⟨k, by rw [qen, hk]⟩
lemma q7 {qb5 qb6 : Type} [Fintype qb5] [Fintype qb6]
  (qbf : Equiv.Perm qb5) (qce : Equiv.Perm qb6) (a b : qb6) :
  (Equiv.Perm.sumCongr qbf qce).SameCycle (Sum.inr a) (Sum.inr b) ↔ qce.SameCycle a b := by
 rw [qb, qb]
 constructor
 · rintro ⟨k, hk⟩; rw [qhb] at hk; exact ⟨k, Sum.inr.inj hk⟩
 · rintro ⟨k, hk⟩; exact ⟨k, by rw [qhb, hk]⟩
lemma qf {qb5 qb6 : Type} [Fintype qb5] [Fintype qb6]
  (qbf : Equiv.Perm qb5) (qce : Equiv.Perm qb6) (a : qb5) (b : qb6) :
  ¬ (Equiv.Perm.sumCongr qbf qce).SameCycle (Sum.inl a) (Sum.inr b) := by
 rw [qb]
 rintro ⟨k, hk⟩
 rw [qen] at hk
 exact Sum.inl_ne_inr hk
lemma qcb {qb5 qb6 : Type} [Fintype qb5] [Fintype qb6]
  (qbf : Equiv.Perm qb5) (qce : Equiv.Perm qb6) :
  qp (Equiv.Perm.sumCongr qbf qce) = qp qbf + qp qce := by
 let π := Equiv.Perm.sumCongr qbf qce
 let f : zr qbf ⊕ zr qce → zr π := fun s =>
  match s with
  | Sum.inl qvh => Quotient.liftOn qvh (fun x => zb π (Sum.inl x))
    (fun a b hab => (qa π _ _).mpr ((za qbf qce a b).mpr hab))
  | Sum.inr q0k => Quotient.liftOn q0k (fun y => zb π (Sum.inr y))
    (fun a b hab => (qa π _ _).mpr ((q7 qbf qce a b).mpr hab))
 have hf : Function.Bijective f := by
  constructor
  ·
   rintro (qvh | q0k) (q80 | q81) h
   ·
    induction qvh using Quotient.ind with | _ a =>
    induction q80 using Quotient.ind with | _ b =>
    exact congrArg Sum.inl ((qa qbf a b).mpr
     ((za qbf qce a b).mp ((qa π _ _).mp h)))
   ·
    induction qvh using Quotient.ind with | _ a =>
    induction q81 using Quotient.ind with | _ b =>
    exact (qf qbf qce a b ((qa π _ _).mp h)).elim
   ·
    induction q0k using Quotient.ind with | _ a =>
    induction q80 using Quotient.ind with | _ b =>
    exact (qf qbf qce b a ((qa π _ _).mp h).symm).elim
   ·
    induction q0k using Quotient.ind with | _ a =>
    induction q81 using Quotient.ind with | _ b =>
    exact congrArg Sum.inr ((qa qce a b).mpr
     ((q7 qbf qce a b).mp ((qa π _ _).mp h)))
  ·
   intro o
   induction o using Quotient.ind with
   | _ s =>
    rcases s with x | y
    · exact ⟨Sum.inl (zb qbf x), rfl⟩
    · exact ⟨Sum.inr (zb qce y), rfl⟩
 rw [qd, qd, qd, ← Fintype.card_sum]
 exact (Fintype.card_of_bijective hf).symm
end
end PermCycles
namespace DartMap
noncomputable section
open scoped Classical
open PermCycles
lemma qfi {D : Type} [Fintype D] (M : DartMap D)
  (d : D) (hg0 : M.qj) (zl : M.zf) (hV3 : 3 ≤ M.V)
  (qqv : (M.graph \ Wagner.zv (M.src d) (M.dst d)).Connected) :
  (M.qw d).qj ∧ (M.qw d).zf ∧
  ∃ (ι : (M.qw d).Vert ≃ M.Vert),
   (∀ x : {x : D // x ≠ d ∧ x ≠ M.α d}, ι ((M.qw d).src x) = M.src x.1) ∧
   (∀ u v : (M.qw d).Vert, (M.qw d).graph.Adj u v ↔
    (M.graph.Adj (ι u) (ι v) ∧ s(ι u, ι v) ≠ s(M.src d, M.dst d))) := by
 have hE := M.qfu d
 let zc1 := M.graph \ Wagner.zv (M.src d) (M.dst d)
 have qnj : ∀ u : M.Vert, ∃ x : {x : D // x ≠ d ∧ x ≠ M.α d}, M.src x.1 = u := by
  intro u
  have q40 : ∃ v : M.Vert, v ≠ u := by
   by_contra hall; push Not at hall
   have hle1 : M.V ≤ 1 := by
    rw [V, qd]
    have := Fintype.card_le_of_injective
     (fun v : M.Vert => (⟨v, hall v⟩ : ({u} : Set M.Vert)))
     (fun a b h => congrArg Subtype.val h)
    simpa using this
   omega
  obtain ⟨v, hv⟩ := q40
  obtain ⟨wk⟩ := qqv.preconnected u v
  cases wk with
  | nil => exact (hv rfl).elim
  | @cons _ w _ hadj _ =>
   rw [SimpleGraph.sdiff_adj] at hadj
   obtain ⟨⟨_, x, hxs, hxt⟩, hnotE⟩ := hadj
   have hxd : x ≠ d := by
    rintro rfl
    apply hnotE
    exact (Wagner.qz (zl.1 x)).mpr (Or.inl ⟨hxs.symm, hxt.symm⟩)
   have hxα : x ≠ M.α d := by
    rintro rfl
    apply hnotE
    have hs1 : M.src (M.α d) = M.dst d := rfl
    have hs2 : M.dst (M.α d) = M.src d := by simp [dst, M.α_sq]
    exact (Wagner.qz (zl.1 d)).mpr
     (Or.inr ⟨hxs.symm.trans hs1, hxt.symm.trans hs2⟩)
   exact ⟨⟨x, hxd, hxα⟩, hxs⟩
 let f : (M.qw d).Vert → M.Vert := fun u =>
  Quotient.liftOn u (fun x => M.src x.1) (fun a b hab =>
   (qa M.σ a.1 b.1).mpr ((M.qa5 d a b).mp hab))
 have qi9 : Function.Bijective f :=
  ⟨fun u v h => by
   induction u using Quotient.ind with | _ a =>
   induction v using Quotient.ind with | _ b =>
   exact (qa _ a b).mpr
    ((M.qa5 d a b).mpr ((qa M.σ a.1 b.1).mp h)),
  fun u => let ⟨x, hx⟩ := qnj u; ⟨(M.qw d).src x, hx⟩⟩
 let ι : (M.qw d).Vert ≃ M.Vert := Equiv.ofBijective f qi9
 have qlv : ∀ x : {x : D // x ≠ d ∧ x ≠ M.α d}, ι ((M.qw d).src x) = M.src x.1 :=
  fun _ => rfl
 have qgv : ∀ u v : (M.qw d).Vert, (M.qw d).graph.Adj u v ↔
   (M.graph.Adj (ι u) (ι v) ∧ s(ι u, ι v) ≠ s(M.src d, M.dst d)) := by
  intro u v
  constructor
  ·
   rintro ⟨hne, x, rfl, rfl⟩
   refine ⟨⟨fun h => hne (ι.injective h), x.1, rfl, rfl⟩, ?_⟩
   intro hs
   rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
   · exact x.2.1 (zl.2 x.1 d h1 h2)
   ·
    exact x.2.2 (zl.2 x.1 (M.α d) h1 (by
     change M.dst x.1 = M.src (M.α (M.α d))
     rw [M.α_sq]; exact h2))
  ·
   rintro ⟨⟨hne, x, h1, h2⟩, q0a⟩
   have hx : x ≠ d ∧ x ≠ M.α d := by
    constructor
    · rintro rfl; exact q0a (by rw [← h1, ← h2])
    ·
     rintro rfl
     have h2' : M.src d = ι v := by simpa [dst, M.α_sq] using h2
     exact q0a (by rw [← h1, ← h2']; exact Sym2.eq_swap)
   exact ⟨fun h => hne (congrArg ι h), ⟨x, hx⟩,
    ι.injective (by change M.src x = ι u; exact h1),
    ι.injective (by change M.src (M.α x) = ι v; exact h2)⟩
 have qgh : (M.qw d).zf := by
  constructor
  ·
   intro x h
   exact zl.1 x.1 (congrArg ι h)
  ·
   intro x y hs ht
   apply Subtype.ext
   exact zl.2 x.1 y.1 (congrArg ι hs) (congrArg ι ht)
 have qcs : (M.qw d).z4 := by
  obtain ⟨qk⟩ := hg0.1.1
  obtain ⟨zfa, _⟩ := qnj (M.src qk)
  let iso : (M.qw d).graph ≃g zc1 :=
   ⟨ι, fun {a b} => by
    rw [SimpleGraph.sdiff_adj, Wagner.qz (zl.1 d), qgv, ne_eq, Sym2.eq_iff]⟩
  exact ⟨⟨zfa⟩, iso.connected_iff.mpr qqv⟩
 have qzd : (M.qw d).V = M.V := by
  dsimp only [V]; rw [qd, qd]; exact Fintype.card_congr ι
 have hle2 := (M.qw d).qk0 qcs
 let qgg := M.φ * Equiv.swap d (M.α d)
 have qry : M.σ d ≠ d := fun h => by
  obtain ⟨⟨x, hxd, _⟩, hx⟩ := qnj (M.src d)
  exact hxd (zg M.σ h ((qa M.σ d x).mp hx.symm))
 have qlw : M.σ (M.α d) ≠ M.α d := fun h => by
  obtain ⟨⟨x, _, hxαd⟩, hx⟩ := qnj (M.dst d)
  exact hxαd (zg M.σ h ((qa M.σ (M.α d) x).mp hx.symm))
 have qp5 : qgg d ≠ d := by simpa [qgg, φ, M.α_sq] using qry
 have qja : q9 qgg d ⟨M.α d, M.α_ne d⟩ ≠ ⟨M.α d, M.α_ne d⟩ := by
  intro h
  have hval := congrArg Subtype.val h
  rw [qbi] at hval
  split_ifs at hval with hif
  ·
   have h1 : M.σ (M.α d) = d := by simpa [qgg, φ] using hif
   exact (zl.1 d ((M.src_σ (M.α d)).symm.trans (congrArg M.src h1)).symm).elim
  · exact qlw (by simpa [qgg, φ] using hval)
 have qhm : (M.qw d).F = qp qgg := by
  change qp (M.qw d).φ = qp qgg
  rw [M.qcy d]
  exact qa4 qgg d (M.α d) (M.α_ne d) qp5 qja
 have q7c : (M.qw d).F + 1 = M.F := by
  have qvq := hg0.2
  dsimp only [qgg] at qhm
  dsimp only [F] at qhm qvq hle2 ⊢
  by_cases qbz : M.φ.SameCycle d (M.α d)
  ·
   have hinc := zi M.φ (M.α_ne d).symm qbz
   omega
  ·
   have hdec := qx M.φ qbz
   omega
 exact ⟨⟨qcs, by have := hg0.2; omega⟩, qgh, ι, qlv, qgv⟩
lemma qn3 {D : Type} [Fintype D] (M : DartMap D)
  (hg0 : M.qj) (zl : M.zf) (hV3 : 3 ≤ M.V)
  (qe : D) (qmo : M.σ qe ≠ qe) :
  ∃ (D' : Type) (_ : Fintype D') (M' : DartMap D'),
   M'.qj ∧ M'.zf ∧
   ∃ (ι : M.Vert ↪ M'.Vert) (x' : M'.Vert),
    (∀ u : M.Vert, ι u ≠ x') ∧
    (∀ v : M'.Vert, v = x' ∨ ∃ u : M.Vert, v = ι u) ∧
    (∀ u v : M.Vert, M'.graph.Adj (ι u) (ι v) ↔ M.graph.Adj u v) ∧
    (∀ u : M.Vert, M'.graph.Adj x' (ι u) ↔
     u = M.src qe ∨ u = M.dst qe ∨ u = M.dst (M.σ⁻¹ qe)) := by
 let z := M.src qe
 let qet := M.dst qe
 let qfj := M.σ⁻¹ qe
 let qqw := M.dst qfj
 have qqx : M.src qfj = z := by
  have h := M.src_σ qfj
  have h2 : M.σ qfj = qe := by simp [qfj]
  rw [h2] at h
  exact h.symm
 have qu8 : qfj ≠ qe := fun h => qmo (by
  have h2 : M.σ qfj = qe := by simp [qfj]
  rwa [h] at h2)
 have q41 : qqw ≠ qet := fun h => qu8 (zl.2 qfj qe qqx h)
 have q0l : qet ≠ z := (zl.1 qe).symm
 have q0m : qqw ≠ z := fun h => zl.1 qfj (qqx.trans h.symm)
 let L := M.qr (M.face qe)
 have hL3 : 3 ≤ L := M.qb0 hg0.1 zl hV3 (M.face qe)
 have q0n : (M.φ ^ (L - 1)) qe = M.α qfj := by
  apply M.φ.injective
  rw [← Equiv.Perm.mul_apply, ← pow_succ', show L - 1 + 1 = L by omega,
   (M.q5 qe).1]
  change qe = M.σ (M.α (M.α qfj))
  rw [M.α_sq]
  simp [qfj]
 obtain ⟨qav, qas, qai, qlz, qbl, qds, qju, qfk, _, qw4, _, _, qsn⟩ :=
  M.qb7 qe hg0 zl
 let qh := M.q0 qe
 have qso : ∀ u v : M.Vert, qh.graph.Adj (qai u) (qai v) ↔ M.graph.Adj u v := by
  intro u v
  refine ⟨?_, qju u v⟩
  rintro ⟨hne, o, ho1, ho2⟩
  rcases o with _ | (_ | c)
  · exact (qds u ho1.symm).elim
  · exact (qds v ho2.symm).elim
  ·
   exact ⟨fun h => hne (congrArg qai h), c,
    qai.injective ((qbl c).trans ho1),
    qai.injective ((qbl (M.α c)).trans ho2)⟩
 have qjv : ∀ v : qh.Vert, v = qh.src none ∨ ∃ u : M.Vert, v = qai u := by
  intro v; induction v using Quotient.ind with
  | _ o =>
   change qh.src o = qh.src none ∨ ∃ u : M.Vert, qh.src o = qai u
   rcases o with _ | (_ | c)
   · exact Or.inl rfl
   ·
    right; refine ⟨z, ?_⟩
    rw [qbl qe]
    exact (qa qh.σ _ _).mpr
     ((qaf _ _ _).mpr (q1 M.σ qe))
   · exact Or.inr ⟨M.src c, (qbl c).symm⟩
 have qw5 : qh.qr (qh.face none) = L + 2 := by rw [qw4, qsn]
 let qlc := (qh.φ ^ 2) none
 have q2h : qlc = some (some (M.φ qe)) := M.qct qe 1 (by omega)
 have qmw : qh.src qlc = qai qet := by
  rw [q2h, ← qbl (M.φ qe), M.src_φ]
 have q82 : qh.face none = qh.face qlc := (q6 qh.φ 2 none).symm
 have hne1 : (none : Option (Option D)) ≠ qlc := by rw [q2h]; simp
 have qjw : qh.src none ≠ qh.src qlc := by rw [qmw]; exact (qds qet).symm
 have qw6 : ¬ qh.graph.Adj (qh.src none) (qh.src qlc) := by
  rw [qmw, qfk]; exact q0l
 obtain ⟨qbr, qaw, qar, qjx, q0o, _, qh0, _, _, q0p, qw7, _⟩ :=
  qh.z0 none qlc qav qas q82 hne1 qjw qw6
   (k₁ := 2) (by omega) (by rw [qw5]; omega) rfl
 let qi := qh.qg none qlc
 let qld := (qi.φ ^ (L - 1)) (some none)
 have q2i : qld = some (some (some (some (M.α qfj)))) := by
  have hpow := qw7 (L - 2) (by rw [qw5]; omega)
  rw [show L - 2 + 1 = L - 1 by omega, show 2 + (L - 2) = L by omega] at hpow
  have q83 := M.qct qe (L - 1) (by omega)
  rw [show L - 1 + 1 = L by omega, q0n] at q83
  exact hpow.trans (congrArg (some ∘ some) q83)
 have qpb : qi.src qld = qar (qai qqw) := by
  rw [q2i, ← qjx, ← qbl (M.α qfj)]; rfl
 have q84 : qi.face (some none) = qi.face qld := (q6 qi.φ (L - 1) (some none)).symm
 have hne2 : (some none : Option (Option (Option (Option D)))) ≠ qld := by rw [q2i]; simp
 have qig : qi.src (some none) = qar (qh.src none) := q0o.symm
 have qlk : qi.src (some none) ≠ qi.src qld := by
  rw [qig, qpb]
  exact fun h => qds qqw (qar.injective h).symm
 have qw8 : ¬ qi.graph.Adj (qi.src (some none)) (qi.src qld) := by
  rw [qig, qpb, qh0]
  rintro (h1 | ⟨_, h2⟩ | ⟨h2, _⟩)
  · exact q0m ((qfk qqw).mp h1)
  · exact q41 (qai.injective (h2.trans qmw))
  · exact qjw h2
 obtain ⟨qil, qfw, qgj, _, za5, _, qqy, _, _, _, _, _⟩ :=
  qi.z0 (some none) qld qbr qaw q84 hne2 qlk qw8
   (k₁ := L - 1) (by omega) (by rw [q0p, qw5]; omega) rfl
 let qcu := qi.qg (some none) qld
 let ι : M.Vert ↪ qcu.Vert := qai.trans (qar.toEmbedding.trans qgj.toEmbedding)
 let x' : qcu.Vert := qgj (qar (qh.src none))
 refine ⟨_, inferInstance, qcu, qil, qfw, ι, x', ?_, ?_, ?_, ?_⟩
 ·
  intro u h
  exact qds u (qar.injective (qgj.injective h))
 ·
  intro v
  obtain ⟨qiy, rfl⟩ := qgj.surjective v
  obtain ⟨qh1, rfl⟩ := qar.surjective qiy
  rcases qjv qh1 with rfl | ⟨u, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨u, rfl⟩
 ·
  intro u v
  change qcu.graph.Adj (qgj (qar (qai u))) (qgj (qar (qai v))) ↔ M.graph.Adj u v
  rw [qqy, qh0, qso]
  constructor
  ·
   rintro ((h | ⟨h1, _⟩ | ⟨_, h1⟩) | ⟨h1, _⟩ | ⟨_, h1⟩)
   · exact h
   · exact (qds u h1).elim
   · exact (qds v h1).elim
   · exact (qds u (qar.injective (h1.trans qig))).elim
   · exact (qds v (qar.injective (h1.trans qig))).elim
  · exact fun h => Or.inl (Or.inl h)
 ·
  intro u
  change qcu.graph.Adj (qgj (qar (qh.src none))) (qgj (qar (qai u))) ↔ _
  rw [qqy, qh0, qfk]
  constructor
  ·
   rintro ((h | ⟨_, h2⟩ | ⟨h2, _⟩) | ⟨_, h2⟩ | ⟨h2, _⟩)
   · exact Or.inl h
   · exact Or.inr (Or.inl (qai.injective (h2.trans qmw)))
   · exact (qjw h2).elim
   · exact Or.inr (Or.inr (qai.injective (qar.injective (h2.trans qpb))))
   · exact (qlk (qig.trans h2)).elim
  ·
   rintro (rfl | rfl | rfl)
   · exact Or.inl (Or.inl rfl)
   · exact Or.inl (Or.inr (Or.inl ⟨rfl, qmw.symm⟩))
   · exact Or.inr (Or.inl ⟨qig.symm, qpb.symm⟩)
end
end DartMap
end FaryProof
namespace Wagner
noncomputable section
open scoped Classical
open SimpleGraph OMA.S_wp_apex_graph FaryProof FaryProof.PermCycles FaryProof.DartMap
def qm : DartMap (Fin 2) where
 α := Equiv.swap 0 1
 σ := 1
 α_sq x := by fin_cases x <;> decide
 α_ne x := by fin_cases x <;> decide
lemma qeu :
  qm.qj ∧ qm.zf ∧
  qm.src 0 ≠ qm.src 1 ∧
  ∀ u v : qm.Vert, qm.graph.Adj u v ↔ u ≠ v := by
 have h01 : qm.src 0 ≠ qm.src 1 := by
  intro h
  have hsc := (qa qm.σ 0 1).mp h
  have := zg qm.σ (d := 0) (x := 1) rfl hsc
  omega
 have qdn : ∀ u : qm.Vert, u = qm.src 0 ∨ u = qm.src 1 := by
  intro u; induction u using Quotient.ind with
  | _ x =>
   change qm.src x = qm.src 0 ∨ qm.src x = qm.src 1
   fin_cases x
   · exact Or.inl rfl
   · exact Or.inr rfl
 have q2j : qm.graph.Adj (qm.src 0) (qm.src 1) :=
  ⟨h01, 0, rfl, rfl⟩
 have qty : ∀ u v : qm.Vert, qm.graph.Adj u v ↔ u ≠ v := by
  intro u v
  refine ⟨fun h => h.1, fun hne => ?_⟩
  rcases qdn u with rfl | rfl <;> rcases qdn v with rfl | rfl
  · exact (hne rfl).elim
  · exact q2j
  · exact q2j.symm
  · exact (hne rfl).elim
 have qam : qm.z4 := by
  have : Nonempty qm.Vert := ⟨qm.src 0⟩
  refine ⟨⟨0⟩, ⟨fun u v => ?_⟩⟩
  by_cases huv : u = v
  · rw [huv]
  · exact ((qty u v).mpr huv).reachable
 have hV : qm.V = 2 := by
  rw [DartMap.V, qd]
  let f : Fin 2 → qm.Vert := fun i => qm.src i
  have hf : Function.Bijective f := by
   refine ⟨fun a b h => ?_, fun u => ?_⟩
   ·
    fin_cases a <;> fin_cases b
    · rfl
    · exact (h01 h).elim
    · exact (h01 h.symm).elim
    · rfl
   ·
    rcases qdn u with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  exact (Fintype.card_of_bijective hf).symm
 have hF : qm.F = 1 := by
  rw [DartMap.F, qd]
  have hφ0 : qm.φ 0 = 1 := rfl
  have hall : ∀ f : qm.Face, f = qm.face 0 := by
   intro f; induction f using Quotient.ind with
   | _ x =>
    change qm.face x = qm.face 0
    fin_cases x
    · rfl
    ·
     change qm.face 1 = qm.face 0
     rw [← hφ0]; exact qm.face_φ 0
  have hle : Fintype.card qm.Face ≤ 1 := by
   have := Fintype.card_le_of_injective
    (fun f : qm.Face => (⟨f, hall f⟩ : ({qm.face 0} : Set qm.Face)))
    (fun a b h => congrArg Subtype.val h)
   simpa using this
  have hpos : 1 ≤ Fintype.card qm.Face := Fintype.card_pos_iff.mpr ⟨qm.face 0⟩
  dsimp only [DartMap.Face] at hle hpos ⊢
  omega
 have hE : qm.E = 1 := by
  have := qm.qad
  have hc : Fintype.card (Fin 2) = 2 := rfl
  omega
 have zl : qm.zf := by
  refine ⟨fun x => ?_, fun x y hs _ => ?_⟩
  ·
   fin_cases x
   · exact h01
   · exact h01.symm
  ·
   fin_cases x <;> fin_cases y
   · rfl
   · exact (h01 hs).elim
   · exact (h01 hs.symm).elim
   · rfl
 exact ⟨⟨qam, by omega⟩, zl, h01, qty⟩
lemma qe0 {V : Type} [Fintype V] (G : SimpleGraph V)
  (qdu : Fintype.card V = 2) (qam : G.Connected) :
  ∃ (D : Type) (_ : Fintype D) (M : DartMap D),
   M.qj ∧ ∃ (e : V ≃ M.Vert), ∀ u v : V, G.Adj u v ↔ M.graph.Adj (e u) (e v) := by
 obtain ⟨hg0, _, h01, q42⟩ := qeu
 let ef : V ≃ Fin 2 := Fintype.equivOfCardEq qdu
 have hbij : Function.Bijective (fun i : Fin 2 => qm.src i) := by
  refine ⟨fun a b h => ?_, fun u => ?_⟩
  ·
   fin_cases a <;> fin_cases b
   · rfl
   · exact (h01 h).elim
   · exact (h01 h.symm).elim
   · rfl
  ·
   induction u using Quotient.ind with
   | _ x => exact ⟨x, rfl⟩
 let e : V ≃ qm.Vert := ef.trans (Equiv.ofBijective _ hbij)
 refine ⟨Fin 2, inferInstance, qm, hg0, e, fun u v => ?_⟩
 rw [q42, e.injective.ne_iff]
 refine ⟨fun h => h.ne, fun hne => ?_⟩
 obtain ⟨wk⟩ := qam.preconnected u v
 cases wk with
 | nil => exact (hne rfl).elim
 | @cons _ w _ hadj rest =>
  by_cases hvw : w = v
  · exact hvw ▸ hadj
  ·
   exfalso
   have h3 : ({u, v, w} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [Ne.symm hvw]
    · simp [hne, hadj.ne]
   have := Finset.card_le_univ ({u, v, w} : Finset V)
   omega
lemma qgq :
  ∃ (D : Type) (_ : Fintype D) (M : DartMap D),
   M.qj ∧ M.zf ∧ M.V = 3 ∧
   (∀ u v : M.Vert, M.graph.Adj u v ↔ u ≠ v) := by
 obtain ⟨qqz, q0q, h01, qw9⟩ := qeu
 obtain ⟨qav, qas, qai, qlz, qbl, qds, qju, qfk, _, qw4, _, _, qsn⟩ :=
  qm.qb7 0 qqz q0q
 let qh := qm.q0 0
 have hL0 : qm.qr (qm.face 0) = 2 := by
  have hle : qm.qr (qm.face 0) ≤ Fintype.card (Fin 2) :=
   Finset.card_le_univ _
  have hpos := qm.qe9 (qm.face 0)
  have hne1 : qm.qr (qm.face 0) ≠ 1 := by
   intro h1
   have hp := (qm.q5 0).1
   rw [h1, pow_one] at hp
   exact absurd hp (by decide)
  have hc2 : Fintype.card (Fin 2) = 2 := rfl
  omega
 have hL1 : qh.qr (qh.face none) = 4 := by rw [qw4, qsn, hL0]
 let t := (qh.φ ^ 2) none
 have q85 : t = some (some 1) := by
  have := qm.qct 0 1 (by omega)
  exact this
 have qtz : qh.src t = qai (qm.src 1) := by rw [q85]; exact (qbl 1).symm
 have qdo : qh.src none ≠ qh.src t := by rw [qtz]; exact (qds _).symm
 have qp7 : ¬ qh.graph.Adj (qh.src none) (qh.src t) := by
  rw [qtz, qfk]; exact h01.symm
 obtain ⟨qbr, qaw, qar, _, _, _, qh0, _, _, _, _, _⟩ :=
  qh.z0 none t qav qas (q6 qh.φ 2 none).symm
   (by rw [q85]; simp) qdo qp7 (k₁ := 2) (by omega) (by rw [hL1]; omega) rfl
 let qi := qh.qg none t
 have hV2 : qi.V = 3 := by
  have hVk2 : qm.V = 2 := by
   have hle : Fintype.card qm.Vert ≤ Fintype.card (Fin 2) :=
    Fintype.card_le_of_surjective qm.src
     (fun u => by induction u using Quotient.ind with | _ x => exact ⟨x, rfl⟩)
   have hge : 2 ≤ Fintype.card qm.Vert := by
    have hc : ({qm.src 0, qm.src 1} : Finset qm.Vert).card = 2 := by
     rw [Finset.card_insert_of_notMem (by simp [h01]), Finset.card_singleton]
    have hle' := Finset.card_le_univ ({qm.src 0, qm.src 1} : Finset qm.Vert)
    omega
   rw [DartMap.V, qd]
   dsimp only [DartMap.Vert] at hle hge ⊢
   have hc2 : Fintype.card (Fin 2) = 2 := rfl
   omega
  have h1 : qh.V = qm.V + 1 := qm.qjc 0
  have h2 : qi.V = qh.V := qh.qcm none t
  omega
 have qjv : ∀ v : qh.Vert, v = qh.src none ∨ v = qai (qm.src 0) ∨ v = qai (qm.src 1) := by
  intro v; induction v using Quotient.ind with
  | _ o =>
   change qh.src o = qh.src none ∨ qh.src o = qai (qm.src 0) ∨ qh.src o = qai (qm.src 1)
   rcases o with _ | (_ | x)
   · exact Or.inl rfl
   ·
    right; left
    rw [qbl 0]
    exact (qa qh.σ _ _).mpr
     ((qaf _ _ _).mpr (q1 qm.σ 0))
   ·
    fin_cases x
    · exact Or.inr (Or.inl (qbl 0).symm)
    · exact Or.inr (Or.inr (qbl 1).symm)
 refine ⟨_, inferInstance, qi, qbr, qaw, hV2, fun a b => ?_⟩
 refine ⟨fun h => h.1, fun hne => ?_⟩
 obtain ⟨u, rfl⟩ := qar.surjective a
 obtain ⟨v, rfl⟩ := qar.surjective b
 have huv : u ≠ v := fun h => hne (congrArg qar h)
 rw [qh0]
 rcases qjv u with rfl | rfl | rfl <;> rcases qjv v with rfl | rfl | rfl
 · exact (huv rfl).elim
 · exact Or.inl ((qfk _).mpr rfl)
 · exact Or.inr (Or.inl ⟨rfl, qtz.symm⟩)
 · exact Or.inl ((qfk _).mpr rfl).symm
 · exact (huv rfl).elim
 · exact Or.inl (qju _ _ ((qw9 _ _).mpr h01))
 · exact Or.inr (Or.inr ⟨qtz.symm, rfl⟩)
 · exact Or.inl (qju _ _ ((qw9 _ _).mpr h01.symm))
 · exact (huv rfl).elim
lemma qko :
  ∃ (D : Type) (_ : Fintype D) (M : DartMap D),
   M.qj ∧ M.zf ∧ M.V = 4 ∧
   (∀ u v : M.Vert, M.graph.Adj u v ↔ u ≠ v) := by
 obtain ⟨q61, _, qcu, qil, qfw, qu9, qg1⟩ := qgq
 obtain ⟨qe⟩ := qil.1.1
 have qmo : qcu.σ qe ≠ qe := by
  intro hfix
  have qlu : ∃ w : qcu.Vert, w ≠ qcu.src qe ∧ w ≠ qcu.dst qe := by
   by_contra hall; push Not at hall
   have hsub : (Finset.univ : Finset qcu.Vert) ⊆ {qcu.src qe, qcu.dst qe} := by
    intro w _
    by_cases hw : w = qcu.src qe
    · simp [hw]
    · simp [hall w hw]
   have hle2 : Fintype.card qcu.Vert ≤ 2 :=
    (Finset.card_le_card hsub).trans Finset.card_le_two
   rw [DartMap.V, qd] at qu9
   dsimp only [DartMap.Vert] at hle2 qu9
   omega
  obtain ⟨w, hw1, hw2⟩ := qlu
  obtain ⟨_, e, hes, het⟩ := (qg1 (qcu.src qe) w).mpr hw1.symm
  have hed : e = qe := zg qcu.σ hfix ((qa qcu.σ qe e).mp hes.symm)
  exact hw2 (het.symm.trans (congrArg qcu.dst hed))
 obtain ⟨zfb, _, q19, qv1, qoo, ι, x', qap, qdn, qgv, q2k⟩ :=
  qcu.qn3 qil qfw (by omega) qe qmo
 let z := qcu.src qe
 let qet := qcu.dst qe
 let qf1 := qcu.dst (qcu.σ⁻¹ qe)
 have qt0 : qcu.src (qcu.σ⁻¹ qe) = z := by
  have h := qcu.src_σ (qcu.σ⁻¹ qe)
  have h2 : qcu.σ (qcu.σ⁻¹ qe) = qe := by simp
  rw [h2] at h
  exact h.symm
 have qxa : qcu.σ⁻¹ qe ≠ qe := fun h => qmo (by
  have h2 : qcu.σ (qcu.σ⁻¹ qe) = qe := by simp
  rwa [h] at h2)
 have hw12 : qf1 ≠ qet := fun h => qxa (qfw.2 _ qe qt0 h)
 have hw1z : qet ≠ z := (qfw.1 qe).symm
 have hw2z : qf1 ≠ z := fun h => qfw.1 (qcu.σ⁻¹ qe) (qt0.trans h.symm)
 have zc2 : ({z, qet, qf1} : Finset qcu.Vert) = Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · rw [DartMap.V, qd] at qu9; exact qu9.symm
  · simp [hw12.symm]
  · simp [hw1z.symm, hw2z.symm]
 have q86 : ∀ u : qcu.Vert, u = z ∨ u = qet ∨ u = qf1 := by
  intro u
  have : u ∈ ({z, qet, qf1} : Finset qcu.Vert) := by rw [zc2]; exact Finset.mem_univ u
  simpa using this
 have q30 : q19.V = 4 := by
  rw [DartMap.V, qd]
  let s3 : Finset q19.Vert := Finset.univ.image ι
  have qws : (Finset.univ : Finset q19.Vert) = insert x' s3 := by
   ext v
   simp only [Finset.mem_univ, Finset.mem_insert, s3, Finset.mem_image, true_iff]
   rcases qdn v with rfl | ⟨u, rfl⟩
   · exact Or.inl rfl
   · exact Or.inr ⟨u, trivial, rfl⟩
  have q0r : x' ∉ s3 := by
   simp only [s3, Finset.mem_image]
   rintro ⟨u, _, hu⟩
   exact qap u hu
  rw [← Finset.card_univ, qws, Finset.card_insert_of_notMem q0r,
   Finset.card_image_of_injective _ ι.injective, Finset.card_univ]
  rw [DartMap.V, qd] at qu9
  dsimp only [DartMap.Vert] at qu9 ⊢
  omega
 refine ⟨zfb, inferInstance, q19, qv1, qoo, q30, fun a b => ?_⟩
 refine ⟨fun h => h.1, fun hne => ?_⟩
 rcases qdn a with rfl | ⟨u, rfl⟩ <;> rcases qdn b with rfl | ⟨v, rfl⟩
 · exact (hne rfl).elim
 · exact (q2k v).mpr (q86 v)
 · exact ((q2k u).mpr (q86 u)).symm
 · exact (qgv u v).mpr ((qg1 u v).mpr (fun h => hne (congrArg ι h)))
lemma qbw {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ)
  (qdu : Fintype.card V = k + 1) (qam : IsKVertexConnected G k)
  {u v : V} (hne : u ≠ v) : G.Adj u v := by
 let X : Finset V := Finset.univ \ {u, v}
 have q43 : ({u, v} : Finset V).card = 2 := by
  rw [Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton]
 have q87 : X.card < k := by
  have qei : Disjoint X {u, v} := Finset.sdiff_disjoint
  have q88 : X ∪ {u, v} = Finset.univ :=
   Finset.sdiff_union_of_subset (Finset.subset_univ _)
  have hc := Finset.card_union_of_disjoint qei
  rw [q88, Finset.card_univ, qdu, q43] at hc
  omega
 have hc := qam.2 X q87
 have hu : u ∈ ((X : Set V)ᶜ) := by simp [X]
 have hv : v ∈ ((X : Set V)ᶜ) := by simp [X]
 obtain ⟨wk⟩ := hc.preconnected ⟨u, hu⟩ ⟨v, hv⟩
 cases wk with
 | nil => exact (hne rfl).elim
 | @cons _ w _ hadj _ =>
  have hw : w.1 = u ∨ w.1 = v := by
   have hm := w.2
   simp only [X, Finset.coe_sdiff, Finset.coe_univ, Finset.coe_insert,
    Finset.coe_singleton, Set.mem_compl_iff, Set.mem_sdiff, Set.mem_univ, true_and,
    not_not, Set.mem_insert_iff, Set.mem_singleton_iff] at hm
   exact hm
  rcases hw with qmx | qmx
  · exact (hadj.ne (Subtype.ext qmx.symm)).elim
  · exact qmx ▸ hadj
lemma qcw {V : Type} [Fintype V] (G : SimpleGraph V)
  (qdu : Fintype.card V = 3) (h2conn : IsKVertexConnected G 2) :
  ∃ (D : Type) (_ : Fintype D) (M : DartMap D),
   M.qj ∧ ∃ (e : V ≃ M.Vert), ∀ u v : V, G.Adj u v ↔ M.graph.Adj (e u) (e v) := by
 obtain ⟨D, _, M, hg0, _, hMV, hadjM⟩ := qgq
 rw [DartMap.V, qd] at hMV
 let e : V ≃ M.Vert := Fintype.equivOfCardEq (qdu.trans hMV.symm)
 refine ⟨D, inferInstance, M, hg0, e, fun u v => ?_⟩
 rw [hadjM, e.injective.ne_iff]
 exact ⟨fun h => h.ne, qbw G 2 qdu h2conn⟩
lemma qc7 {V : Type} [Fintype V] (G : SimpleGraph V)
  (qdu : Fintype.card V = 4) (h3conn : IsKVertexConnected G 3) :
  ∃ (D : Type) (_ : Fintype D) (M : DartMap D),
   M.qj ∧ ∃ (e : V ≃ M.Vert), ∀ u v : V, G.Adj u v ↔ M.graph.Adj (e u) (e v) := by
 obtain ⟨D, _, M, hg0, _, hMV, hadjM⟩ := qko
 rw [DartMap.V, qd] at hMV
 let e : V ≃ M.Vert := Fintype.equivOfCardEq (qdu.trans hMV.symm)
 refine ⟨D, inferInstance, M, hg0, e, fun u v => ?_⟩
 rw [hadjM, e.injective.ne_iff]
 exact ⟨fun h => h.ne, qbw G 3 qdu h3conn⟩
end
end Wagner
namespace FaryProof
namespace DartMap
noncomputable section
open scoped Classical
open PermCycles
def oneSum {qb5 qb6 : Type} (qh : DartMap qb5) (qi : DartMap qb6) (qe : qb5) (qq : qb6) :
  DartMap (qb5 ⊕ qb6) where
 α := Equiv.Perm.sumCongr qh.α qi.α
 σ := Equiv.Perm.sumCongr qh.σ qi.σ * Equiv.swap (Sum.inl qe) (Sum.inr qq)
 α_sq s := by rcases s with x | y <;> simp [qh.α_sq, qi.α_sq]
 α_ne s := by rcases s with x | y <;> simp [qh.α_ne, qi.α_ne]
private lemma qb4 {A : Type} (inst1 inst2 : DecidableEq A) (a b : A) :
  @Equiv.swap A inst1 a b = @Equiv.swap A inst2 a b := by
 rw [Subsingleton.elim inst1 inst2]
lemma qxb {qb5 qb6 : Type} (qh : DartMap qb5) (qi : DartMap qb6) (qe : qb5) (qq : qb6) :
  (oneSum qh qi qe qq).φ =
   Equiv.Perm.sumCongr qh.φ qi.φ * Equiv.swap (Sum.inl (qh.α qe)) (Sum.inr (qi.α qq)) := by
 ext s
 rcases s with x | y
 ·
  by_cases hx : x = qh.α qe
  ·
   subst x
   change (Equiv.Perm.sumCongr qh.σ qi.σ)
    (Equiv.swap (Sum.inl qe) (Sum.inr qq) (Sum.inl (qh.α (qh.α qe)))) =
    (Equiv.Perm.sumCongr qh.φ qi.φ)
     (Equiv.swap (Sum.inl (qh.α qe)) (Sum.inr (qi.α qq)) (Sum.inl (qh.α qe)))
   rw [qh.α_sq, Equiv.swap_apply_left, Equiv.swap_apply_left]
   change Sum.inr (qi.σ qq) = Sum.inr (qi.σ (qi.α (qi.α qq)))
   rw [qi.α_sq]
  ·
   have hαx : qh.α x ≠ qe := fun h => hx (by rw [← h, qh.α_sq])
   change (Equiv.Perm.sumCongr qh.σ qi.σ)
    (Equiv.swap (Sum.inl qe) (Sum.inr qq) (Sum.inl (qh.α x))) =
    (Equiv.Perm.sumCongr qh.φ qi.φ)
     (Equiv.swap (Sum.inl (qh.α qe)) (Sum.inr (qi.α qq)) (Sum.inl x))
   rw [Equiv.swap_apply_of_ne_of_ne (fun h => hαx (Sum.inl.inj h)) Sum.inl_ne_inr,
     Equiv.swap_apply_of_ne_of_ne (fun h => hx (Sum.inl.inj h)) Sum.inl_ne_inr]
   rfl
 ·
  by_cases hy : y = qi.α qq
  ·
   subst y
   change (Equiv.Perm.sumCongr qh.σ qi.σ)
    (Equiv.swap (Sum.inl qe) (Sum.inr qq) (Sum.inr (qi.α (qi.α qq)))) =
    (Equiv.Perm.sumCongr qh.φ qi.φ)
     (Equiv.swap (Sum.inl (qh.α qe)) (Sum.inr (qi.α qq)) (Sum.inr (qi.α qq)))
   rw [qi.α_sq, Equiv.swap_apply_right, Equiv.swap_apply_right]
   change Sum.inl (qh.σ qe) = Sum.inl (qh.σ (qh.α (qh.α qe)))
   rw [qh.α_sq]
  ·
   have hαy : qi.α y ≠ qq := fun h => hy (by rw [← h, qi.α_sq])
   change (Equiv.Perm.sumCongr qh.σ qi.σ)
    (Equiv.swap (Sum.inl qe) (Sum.inr qq) (Sum.inr (qi.α y))) =
    (Equiv.Perm.sumCongr qh.φ qi.φ)
     (Equiv.swap (Sum.inl (qh.α qe)) (Sum.inr (qi.α qq)) (Sum.inr y))
   rw [Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (fun h => hαy (Sum.inr.inj h)),
     Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (fun h => hy (Sum.inr.inj h))]
   rfl
lemma qkp {qb5 qb6 : Type} [Fintype qb5] [Fintype qb6]
  (qh : DartMap qb5) (qi : DartMap qb6) (qe : qb5) (qq : qb6)
  (qav : qh.qj) (qbr : qi.qj) :
  (oneSum qh qi qe qq).qj ∧
  ∃ (zt : qh.Vert ↪ (oneSum qh qi qe qq).Vert)
   (ze : qi.Vert ↪ (oneSum qh qi qe qq).Vert),
   (∀ x : qb5, zt (qh.src x) = (oneSum qh qi qe qq).src (Sum.inl x)) ∧
   (∀ y : qb6, ze (qi.src y) = (oneSum qh qi qe qq).src (Sum.inr y)) ∧
   zt (qh.src qe) = ze (qi.src qq) ∧
   (∀ u : qh.Vert, ∀ v : qi.Vert, zt u = ze v ↔ u = qh.src qe ∧ v = qi.src qq) ∧
   (∀ w : (oneSum qh qi qe qq).Vert, (∃ u, w = zt u) ∨ (∃ v, w = ze v)) ∧
   (∀ qfo qga : qh.Vert, (oneSum qh qi qe qq).graph.Adj (zt qfo) (zt qga) ↔ qh.graph.Adj qfo qga) ∧
   (∀ qh1 qiy : qi.Vert, (oneSum qh qi qe qq).graph.Adj (ze qh1) (ze qiy) ↔ qi.graph.Adj qh1 qiy) ∧
   (∀ u : qh.Vert, ∀ v : qi.Vert, u ≠ qh.src qe → v ≠ qi.src qq →
    ¬ (oneSum qh qi qe qq).graph.Adj (zt u) (ze v)) := by
 let M := oneSum qh qi qe qq
 let qfp := Equiv.Perm.sumCongr qh.σ qi.σ
 have qxc := qf qh.σ qi.σ qe qq
 have hMσ : M.σ = qfp * @Equiv.swap (qb5 ⊕ qb6) (Classical.decEq _) (Sum.inl qe) (Sum.inr qq) := by
  dsimp [M, oneSum, qfp]; rw [qb4 _ (Classical.decEq _)]
 have hiff := z1 qfp qxc
 have qmy : ∀ a b : qb5, M.σ.SameCycle (Sum.inl a) (Sum.inl b) ↔ qh.σ.SameCycle a b := by
  intro a b
  rw [hMσ, hiff]
  simp only [qfp, za,
   show ∀ x : qb5, ¬ (Equiv.Perm.sumCongr qh.σ qi.σ).SameCycle (Sum.inr qq) (Sum.inl x) from
    fun x h => qf qh.σ qi.σ x qq h.symm, or_false]
  exact ⟨fun h => h.elim id (fun ⟨h1, h2⟩ => h1.symm.trans h2), fun h => Or.inl h⟩
 have qmz : ∀ a b : qb6, M.σ.SameCycle (Sum.inr a) (Sum.inr b) ↔ qi.σ.SameCycle a b := by
  intro a b
  rw [hMσ, hiff]
  simp only [qfp, q7, qf, false_or]
  exact ⟨fun h => h.elim id (fun ⟨h1, h2⟩ => h1.symm.trans h2), fun h => Or.inl h⟩
 have qxd : ∀ a : qb5, ∀ b : qb6, M.σ.SameCycle (Sum.inl a) (Sum.inr b) ↔
   qh.σ.SameCycle qe a ∧ qi.σ.SameCycle qq b := by
  intro a b
  rw [hMσ, hiff]
  simp only [qfp, qf, za,
   q7,
   show ¬ (Equiv.Perm.sumCongr qh.σ qi.σ).SameCycle (Sum.inr qq) (Sum.inl a) from
    fun h => qf qh.σ qi.σ a qq h.symm,
   or_false, false_or]
 let zt : qh.Vert ↪ M.Vert :=
  {
   toFun := fun u => Quotient.liftOn u (fun x => M.src (Sum.inl x))
    (fun a b hab => (qa M.σ _ _).mpr ((qmy a b).mpr hab))
   inj' := fun u v h => by
    induction u using Quotient.ind with | _ a =>
    induction v using Quotient.ind with | _ b =>
    exact (qa qh.σ a b).mpr ((qmy a b).mp ((qa M.σ _ _).mp h)) }
 let ze : qi.Vert ↪ M.Vert :=
  {
   toFun := fun u => Quotient.liftOn u (fun y => M.src (Sum.inr y))
    (fun a b hab => (qa M.σ _ _).mpr ((qmz a b).mpr hab))
   inj' := fun u v h => by
    induction u using Quotient.ind with | _ a =>
    induction v using Quotient.ind with | _ b =>
    exact (qa qi.σ a b).mpr ((qmz a b).mp ((qa M.σ _ _).mp h)) }
 have qva : ∀ x : qb5, zt (qh.src x) = M.src (Sum.inl x) := fun _ => rfl
 have qd4 : ∀ y : qb6, ze (qi.src y) = M.src (Sum.inr y) := fun _ => rfl
 have qfq : ∀ u : qh.Vert, ∀ v : qi.Vert, zt u = ze v ↔ u = qh.src qe ∧ v = qi.src qq := by
  intro u v
  induction u using Quotient.ind with | _ a =>
  induction v using Quotient.ind with | _ b =>
  change zb M.σ (Sum.inl a) = zb M.σ (Sum.inr b) ↔
   zb qh.σ a = zb qh.σ qe ∧ zb qi.σ b = zb qi.σ qq
  rw [qa, qxd, qa, qa]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
 have qll : zt (qh.src qe) = ze (qi.src qq) := (qfq _ _).mpr ⟨rfl, rfl⟩
 have qdn : ∀ w : M.Vert, (∃ u, w = zt u) ∨ (∃ v, w = ze v) := by
  intro w; induction w using Quotient.ind with
  | _ s =>
   rcases s with x | y
   · exact Or.inl ⟨qh.src x, rfl⟩
   · exact Or.inr ⟨qi.src y, rfl⟩
 have qd5 : ∀ qfo qga : qh.Vert, M.graph.Adj (zt qfo) (zt qga) ↔ qh.graph.Adj qfo qga := by
  intro qfo qga
  constructor
  ·
   rintro ⟨hne, x | y, hs, ht⟩
   ·
    exact ⟨fun h => hne (congrArg zt h), x,
     zt.injective (by change M.src (Sum.inl x) = zt qfo; exact hs),
     zt.injective (by change M.src (Sum.inl (qh.α x)) = zt qga; exact ht)⟩
   ·
    obtain ⟨hu1, _⟩ := (qfq qfo (qi.src y)).mp hs.symm
    obtain ⟨hu2, _⟩ := (qfq qga (qi.dst y)).mp ht.symm
    exact (hne (congrArg zt (hu1.trans hu2.symm))).elim
  ·
   rintro ⟨hne, x, rfl, rfl⟩
   exact ⟨fun h => hne (zt.injective h), Sum.inl x, rfl, rfl⟩
 have qbg : ∀ qh1 qiy : qi.Vert, M.graph.Adj (ze qh1) (ze qiy) ↔ qi.graph.Adj qh1 qiy := by
  intro qh1 qiy
  constructor
  ·
   rintro ⟨hne, x | y, hs, ht⟩
   ·
    obtain ⟨_, hv1⟩ := (qfq (qh.src x) qh1).mp hs
    obtain ⟨_, hv2⟩ := (qfq (qh.dst x) qiy).mp ht
    exact (hne (congrArg ze (hv1.trans hv2.symm))).elim
   ·
    exact ⟨fun h => hne (congrArg ze h), y,
     ze.injective (by change M.src (Sum.inr y) = ze qh1; exact hs),
     ze.injective (by change M.src (Sum.inr (qi.α y)) = ze qiy; exact ht)⟩
  ·
   rintro ⟨hne, y, rfl, rfl⟩
   exact ⟨fun h => hne (ze.injective h), Sum.inr y, rfl, rfl⟩
 have qfl : ∀ u : qh.Vert, ∀ v : qi.Vert, u ≠ qh.src qe → v ≠ qi.src qq →
   ¬ M.graph.Adj (zt u) (ze v) := by
  rintro u v hu hv ⟨_, x | y, hs, ht⟩
  · exact hv (((qfq (qh.dst x) v).mp ht).2)
  · exact hu (((qfq u (qi.src y)).mp hs.symm).1)
 have qam : M.z4 := by
  have : Nonempty M.Vert := ⟨zt (qh.src qe)⟩
  have qcf : ∀ w : M.Vert, M.graph.Reachable (zt (qh.src qe)) w := by
   intro w
   rcases qdn w with ⟨u, rfl⟩ | ⟨v, rfl⟩
   ·
    let qq0 : qh.graph →g M.graph := ⟨zt, fun h => (qd5 _ _).mpr h⟩
    exact SimpleGraph.Reachable.map qq0 (qav.1.2 (qh.src qe) u)
   ·
    rw [qll]
    let qq1 : qi.graph →g M.graph := ⟨ze, fun h => (qbg _ _).mpr h⟩
    exact SimpleGraph.Reachable.map qq1 (qbr.1.2 (qi.src qq) v)
  exact ⟨⟨Sum.inl qe⟩, ⟨fun a b => (qcf a).symm.trans (qcf b)⟩⟩
 have hE : M.E = qh.E + qi.E := by
  have h1 := qh.qad
  have h2 := qi.qad
  have h3 := M.qad
  have hc : Fintype.card (qb5 ⊕ qb6) = Fintype.card qb5 + Fintype.card qb6 := Fintype.card_sum
  omega
 have hV : M.V + 1 = qh.V + qi.V := by
  change qp M.σ + 1 = qh.V + qi.V
  rw [hMσ]
  have h1 := qx qfp qxc
  have h2 := qcb qh.σ qi.σ
  dsimp only [qfp, V] at h1 h2 ⊢
  omega
 have hF : M.F + 1 = qh.F + qi.F := by
  change qp M.φ + 1 = qh.F + qi.F
  have hMφ : M.φ = Equiv.Perm.sumCongr qh.φ qi.φ *
    @Equiv.swap (qb5 ⊕ qb6) (Classical.decEq _) (Sum.inl (qh.α qe)) (Sum.inr (qi.α qq)) := by
   rw [qxb]; congr 1; exact qb4 _ (Classical.decEq _) _ _
  rw [hMφ]
  have h1 := qx _
   (qf qh.φ qi.φ (qh.α qe) (qi.α qq))
  have h2 := qcb qh.φ qi.φ
  dsimp only [F] at h1 h2 ⊢
  omega
 have zc3 : 1 ≤ qh.V := by
  rw [DartMap.V, qd]; exact Fintype.card_pos_iff.mpr ⟨qh.src qe⟩
 have zc4 : 1 ≤ qh.F := by
  rw [DartMap.F, qd]; exact Fintype.card_pos_iff.mpr ⟨qh.face qe⟩
 have hg0 : M.qj := ⟨qam, by have := qav.2; have := qbr.2; omega⟩
 exact ⟨hg0, zt, ze, qva, qd4, qll, qfq, qdn, qd5, qbg, qfl⟩
def qbc {qb5 qb6 : Type} (qh : DartMap qb5) (qi : DartMap qb6) (qe : qb5) (qq : qb6) :
  DartMap (qb5 ⊕ qb6) where
 α := Equiv.Perm.sumCongr qh.α qi.α
 σ := Equiv.Perm.sumCongr qh.σ qi.σ *
   Equiv.swap (Sum.inl (qh.α qe)) (Sum.inr (qi.σ⁻¹ (qi.α qq))) *
   Equiv.swap (Sum.inr qq) (Sum.inl (qh.σ⁻¹ qe))
 α_sq s := by rcases s with x | y <;> simp [qh.α_sq, qi.α_sq]
 α_ne s := by rcases s with x | y <;> simp [qh.α_ne, qi.α_ne]
lemma qno {qb5 qb6 : Type} (qh : DartMap qb5) (qi : DartMap qb6) (qe : qb5) (qq : qb6)
  (qas : qh.zf) (qaw : qi.zf) :
  (qbc qh qi qe qq).φ =
   Equiv.Perm.sumCongr qh.φ qi.φ *
    Equiv.swap (Sum.inl qe) (Sum.inr (qi.φ⁻¹ (qi.α qq))) *
    Equiv.swap (Sum.inr (qi.α qq)) (Sum.inl (qh.φ⁻¹ qe)) := by
 have qpc : qh.α (qh.σ⁻¹ qe) = qh.φ⁻¹ qe := by
  apply qh.φ.injective; simp [DartMap.φ, qh.α_sq]
 have qpd : qi.α (qi.σ⁻¹ (qi.α qq)) = qi.φ⁻¹ (qi.α qq) := by
  apply qi.φ.injective; simp [DartMap.φ, qi.α_sq]
 have qn1 : qh.φ⁻¹ qe ≠ qe := by
  intro h
  have hd : qh.φ qe = qe := by have := congrArg qh.φ h; simpa using this.symm
  exact qas.1 qe (by rw [← qh.src_φ qe, hd])
 have qn2 : qi.φ⁻¹ (qi.α qq) ≠ qi.α qq := by
  intro h
  have hd : qi.φ (qi.α qq) = qi.α qq := by have := congrArg qi.φ h; simpa using this.symm
  exact qaw.1 (qi.α qq) (by rw [← qi.src_φ (qi.α qq), hd])
 have qq2 : qh.σ⁻¹ qe ≠ qh.α qe := fun h => qn1 (by rw [← qpc, h, qh.α_sq])
 have qq3 : qi.σ⁻¹ (qi.α qq) ≠ qq := fun h => qn2 (by rw [← qpd, h])
 ext s
 rcases s with x | y
 ·
  by_cases hx1 : x = qe
  ·
   subst x
   change (Equiv.Perm.sumCongr qh.σ qi.σ *
    Equiv.swap (Sum.inl (qh.α qe)) (Sum.inr (qi.σ⁻¹ (qi.α qq))) *
    Equiv.swap (Sum.inr qq) (Sum.inl (qh.σ⁻¹ qe))) (Sum.inl (qh.α qe)) = _
   simp only [Equiv.Perm.mul_apply]
   rw [Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr (fun h => qq2.symm (Sum.inl.inj h)),
     Equiv.swap_apply_left,
     Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr (fun h => qn1.symm (Sum.inl.inj h)),
     Equiv.swap_apply_left]
   change Sum.inr (qi.σ (qi.σ⁻¹ (qi.α qq))) = Sum.inr (qi.φ (qi.φ⁻¹ (qi.α qq)))
   simp
  ·
   by_cases hx2 : x = qh.φ⁻¹ qe
   ·
    subst x
    have hαx : qh.α (qh.φ⁻¹ qe) = qh.σ⁻¹ qe := by rw [← qpc, qh.α_sq]
    change (Equiv.Perm.sumCongr qh.σ qi.σ *
     Equiv.swap (Sum.inl (qh.α qe)) (Sum.inr (qi.σ⁻¹ (qi.α qq))) *
     Equiv.swap (Sum.inr qq) (Sum.inl (qh.σ⁻¹ qe))) (Sum.inl (qh.α (qh.φ⁻¹ qe))) = _
    rw [hαx]
    simp only [Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (fun h => qq3.symm (Sum.inr.inj h)),
      Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (fun h => qn2.symm (Sum.inr.inj h))]
    change Sum.inr (qi.σ qq) = Sum.inr (qi.σ (qi.α (qi.α qq)))
    rw [qi.α_sq]
   ·
    have hα1 : qh.α x ≠ qh.α qe := fun h => hx1 (qh.α.injective h)
    have hα2 : qh.α x ≠ qh.σ⁻¹ qe := fun h => hx2 (by rw [← qpc, ← h, qh.α_sq])
    change (Equiv.Perm.sumCongr qh.σ qi.σ *
     Equiv.swap (Sum.inl (qh.α qe)) (Sum.inr (qi.σ⁻¹ (qi.α qq))) *
     Equiv.swap (Sum.inr qq) (Sum.inl (qh.σ⁻¹ qe))) (Sum.inl (qh.α x)) = _
    simp only [Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr (fun h => hα2 (Sum.inl.inj h)),
      Equiv.swap_apply_of_ne_of_ne (fun h => hα1 (Sum.inl.inj h)) Sum.inl_ne_inr,
      Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr (fun h => hx2 (Sum.inl.inj h)),
      Equiv.swap_apply_of_ne_of_ne (fun h => hx1 (Sum.inl.inj h)) Sum.inl_ne_inr]
    rfl
 ·
  by_cases hy1 : y = qi.α qq
  ·
   subst y
   change (Equiv.Perm.sumCongr qh.σ qi.σ *
    Equiv.swap (Sum.inl (qh.α qe)) (Sum.inr (qi.σ⁻¹ (qi.α qq))) *
    Equiv.swap (Sum.inr qq) (Sum.inl (qh.σ⁻¹ qe))) (Sum.inr (qi.α (qi.α qq))) = _
   rw [qi.α_sq]
   simp only [Equiv.Perm.mul_apply]
   rw [Equiv.swap_apply_left,
     Equiv.swap_apply_of_ne_of_ne (fun h => qq2 (Sum.inl.inj h)) Sum.inl_ne_inr,
     Equiv.swap_apply_left,
     Equiv.swap_apply_of_ne_of_ne (fun h => qn1 (Sum.inl.inj h)) Sum.inl_ne_inr]
   change Sum.inl (qh.σ (qh.σ⁻¹ qe)) = Sum.inl (qh.φ (qh.φ⁻¹ qe))
   simp
  ·
   by_cases hy2 : y = qi.φ⁻¹ (qi.α qq)
   ·
    subst y
    have hαy : qi.α (qi.φ⁻¹ (qi.α qq)) = qi.σ⁻¹ (qi.α qq) := by rw [← qpd, qi.α_sq]
    change (Equiv.Perm.sumCongr qh.σ qi.σ *
     Equiv.swap (Sum.inl (qh.α qe)) (Sum.inr (qi.σ⁻¹ (qi.α qq))) *
     Equiv.swap (Sum.inr qq) (Sum.inl (qh.σ⁻¹ qe))) (Sum.inr (qi.α (qi.φ⁻¹ (qi.α qq)))) = _
    rw [hαy]
    simp only [Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (fun h => qq3 (Sum.inr.inj h)) Sum.inr_ne_inl,
      Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (fun h => qn2 (Sum.inr.inj h)) Sum.inr_ne_inl,
      Equiv.swap_apply_right]
    change Sum.inl (qh.σ (qh.α qe)) = Sum.inl (qh.φ qe)
    rfl
   ·
    have hα1 : qi.α y ≠ qq := fun h => hy1 (by rw [← h, qi.α_sq])
    have hα2 : qi.α y ≠ qi.σ⁻¹ (qi.α qq) := fun h => hy2 (by rw [← qpd, ← h, qi.α_sq])
    change (Equiv.Perm.sumCongr qh.σ qi.σ *
     Equiv.swap (Sum.inl (qh.α qe)) (Sum.inr (qi.σ⁻¹ (qi.α qq))) *
     Equiv.swap (Sum.inr qq) (Sum.inl (qh.σ⁻¹ qe))) (Sum.inr (qi.α y)) = _
    simp only [Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (fun h => hα1 (Sum.inr.inj h)) Sum.inr_ne_inl,
      Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (fun h => hα2 (Sum.inr.inj h)),
      Equiv.swap_apply_of_ne_of_ne (fun h => hy1 (Sum.inr.inj h)) Sum.inr_ne_inl,
      Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (fun h => hy2 (Sum.inr.inj h))]
    rfl
lemma qhg {qb5 qb6 : Type} [Fintype qb5] [Fintype qb6]
  (qh : DartMap qb5) (qi : DartMap qb6) (qe : qb5) (qq : qb6)
  (qav : qh.qj) (qas : qh.zf)
  (qbr : qi.qj) (qaw : qi.zf) :
  (qbc qh qi qe qq).qj ∧
  ∃ (zt : qh.Vert ↪ (qbc qh qi qe qq).Vert)
   (ze : qi.Vert ↪ (qbc qh qi qe qq).Vert),
   zt (qh.src qe) = ze (qi.src qq) ∧
   zt (qh.dst qe) = ze (qi.dst qq) ∧
   (∀ u : qh.Vert, ∀ v : qi.Vert, zt u = ze v ↔
    (u = qh.src qe ∧ v = qi.src qq) ∨ (u = qh.dst qe ∧ v = qi.dst qq)) ∧
   (∀ w : (qbc qh qi qe qq).Vert, (∃ u, w = zt u) ∨ (∃ v, w = ze v)) ∧
   (∀ qfo qga : qh.Vert, (qbc qh qi qe qq).graph.Adj (zt qfo) (zt qga) ↔ qh.graph.Adj qfo qga) ∧
   (∀ qh1 qiy : qi.Vert, (qbc qh qi qe qq).graph.Adj (ze qh1) (ze qiy) ↔ qi.graph.Adj qh1 qiy) ∧
   (∀ u : qh.Vert, ∀ v : qi.Vert,
    u ≠ qh.src qe → u ≠ qh.dst qe → v ≠ qi.src qq → v ≠ qi.dst qq →
    ¬ (qbc qh qi qe qq).graph.Adj (zt u) (ze v)) := by
 let M := qbc qh qi qe qq
 let a₁ := qh.α qe
 let qkq := qi.σ⁻¹ (qi.α qq)
 let a₂ := qh.σ⁻¹ qe
 let qm0 := qq
 have qq4 : qh.src a₁ = qh.dst qe := rfl
 have qq5 : qi.src qkq = qi.dst qq := by
  have h := qi.src_σ qkq
  have h2 : qi.σ qkq = qi.α qq := by simp [qkq]
  rw [h2] at h; exact h.symm
 have qq6 : qh.src a₂ = qh.src qe := by
  have h := qh.src_σ a₂
  have h2 : qh.σ a₂ = qe := by simp [a₂]
  rw [h2] at h; exact h.symm
 have qpe : qh.src qe ≠ qh.dst qe := qas.1 qe
 have qpf : qi.src qq ≠ qi.dst qq := qaw.1 qq
 have qm1 : ¬ qh.σ.SameCycle a₁ a₂ := fun h => by
  have hs : qh.src a₁ = qh.src a₂ := (qa qh.σ a₁ a₂).mpr h
  exact qpe ((qq6.symm.trans hs.symm).trans qq4)
 have qjy : ¬ qi.σ.SameCycle qkq qm0 := fun h => by
  have hs : qi.src qkq = qi.src qm0 := (qa qi.σ qkq qm0).mpr h
  exact qpf (hs.symm.trans qq5)
 let qfp := Equiv.Perm.sumCongr qh.σ qi.σ
 let qbf := qfp * @Equiv.swap (qb5 ⊕ qb6) (Classical.decEq _) (Sum.inl a₁) (Sum.inr qkq)
 have hMσ : M.σ = qbf * @Equiv.swap (qb5 ⊕ qb6) (Classical.decEq _) (Sum.inr qm0) (Sum.inl a₂) := by
  dsimp [M, qbc, qbf, qfp, a₁, qkq, a₂, qm0]
  congr 1
  · congr 1; exact qb4 _ (Classical.decEq _) _ _
  · exact qb4 _ (Classical.decEq _) _ _
 have qxe : ¬ qfp.SameCycle (Sum.inl a₁) (Sum.inr qkq) :=
  qf qh.σ qi.σ a₁ qkq
 have qeo := z1 qfp qxe
 have qxf : ¬ qbf.SameCycle (Sum.inr qm0) (Sum.inl a₂) := by
  rw [qeo]
  rintro (h | ⟨h1, _⟩)
  · exact qf qh.σ qi.σ a₂ qm0 h.symm
  ·
   rcases h1 with h1 | h1
   · exact qf qh.σ qi.σ a₁ qm0 h1
   · exact qjy ((q7 qh.σ qi.σ qkq qm0).mp h1)
 have qsp := z1 qbf qxf
 have qmy : ∀ x y : qb5, M.σ.SameCycle (Sum.inl x) (Sum.inl y) ↔ qh.σ.SameCycle x y := by
  intro x y
  rw [hMσ, qsp]
  have qxg : ∀ z : qb5, qbf.SameCycle (Sum.inr qm0) (Sum.inl z) ↔ False := by
   intro z; rw [qeo]
   simp [qfp, qf, q7, qjy,
    show ¬ (Equiv.Perm.sumCongr qh.σ qi.σ).SameCycle (Sum.inr qm0) (Sum.inl z) from
     fun h => qf qh.σ qi.σ z qm0 h.symm]
  have h_a2 : ∀ z : qb5, qbf.SameCycle (Sum.inl a₂) (Sum.inl z) ↔ qh.σ.SameCycle a₂ z := by
   intro z; rw [qeo]
   simp [qfp, za, qm1,
    show ¬ (Equiv.Perm.sumCongr qh.σ qi.σ).SameCycle (Sum.inr qkq) (Sum.inl a₂) from
     fun h => qf qh.σ qi.σ a₂ qkq h.symm]
  have h_xy : qbf.SameCycle (Sum.inl x) (Sum.inl y) ↔ qh.σ.SameCycle x y := by
   rw [qeo]
   simp only [qfp, za,
    show ∀ z : qb5, ¬ (Equiv.Perm.sumCongr qh.σ qi.σ).SameCycle (Sum.inr qkq) (Sum.inl z) from
     fun z h => qf qh.σ qi.σ z qkq h.symm, or_false]
   exact ⟨fun h => h.elim id (fun ⟨h1, h2⟩ => h1.symm.trans h2), fun h => Or.inl h⟩
  rw [h_xy, qxg x, qxg y, h_a2 x, h_a2 y]
  simp only [false_or]
  exact ⟨fun h => h.elim id (fun ⟨h1, h2⟩ => h1.symm.trans h2), fun h => Or.inl h⟩
 have qmz : ∀ x y : qb6, M.σ.SameCycle (Sum.inr x) (Sum.inr y) ↔ qi.σ.SameCycle x y := by
  intro x y
  rw [hMσ, qsp]
  have qxg : ∀ z : qb6, qbf.SameCycle (Sum.inl a₂) (Sum.inr z) ↔ False := by
   intro z; rw [qeo]
   simp [qfp, qf, za, qm1,
    show ¬ (Equiv.Perm.sumCongr qh.σ qi.σ).SameCycle (Sum.inr qkq) (Sum.inl a₂) from
     fun h => qf qh.σ qi.σ a₂ qkq h.symm]
  have h_b2 : ∀ z : qb6, qbf.SameCycle (Sum.inr qm0) (Sum.inr z) ↔ qi.σ.SameCycle qm0 z := by
   intro z; rw [qeo]
   simp [qfp, q7, qf, qjy]
  have h_xy : qbf.SameCycle (Sum.inr x) (Sum.inr y) ↔ qi.σ.SameCycle x y := by
   rw [qeo]
   simp only [qfp, q7, qf, false_or]
   exact ⟨fun h => h.elim id (fun ⟨h1, h2⟩ => h1.symm.trans h2), fun h => Or.inl h⟩
  rw [h_xy, qxg x, qxg y, h_b2 x, h_b2 y]
  simp only [or_false]
  exact ⟨fun h => h.elim id (fun ⟨h1, h2⟩ => h1.symm.trans h2), fun h => Or.inl h⟩
 have qxd : ∀ x : qb5, ∀ y : qb6, M.σ.SameCycle (Sum.inl x) (Sum.inr y) ↔
   (qh.σ.SameCycle a₂ x ∧ qi.σ.SameCycle qm0 y) ∨
   (qh.σ.SameCycle a₁ x ∧ qi.σ.SameCycle qkq y) := by
  intro x y
  rw [hMσ, qsp, qeo, qeo, qeo, qeo, qeo]
  simp only [qfp, qf, za,
   q7, qm1, qjy,
   show ∀ z : qb5, ¬ (Equiv.Perm.sumCongr qh.σ qi.σ).SameCycle (Sum.inr qkq) (Sum.inl z) from
    fun z h => qf qh.σ qi.σ z qkq h.symm,
   show ∀ z : qb5, ¬ (Equiv.Perm.sumCongr qh.σ qi.σ).SameCycle (Sum.inr qm0) (Sum.inl z) from
    fun z h => qf qh.σ qi.σ z qm0 h.symm]
  tauto
 let zt : qh.Vert ↪ M.Vert :=
  {
   toFun := fun u => Quotient.liftOn u (fun x => M.src (Sum.inl x))
    (fun a b hab => (qa M.σ _ _).mpr ((qmy a b).mpr hab))
   inj' := fun u v h => by
    induction u using Quotient.ind with | _ a =>
    induction v using Quotient.ind with | _ b =>
    exact (qa qh.σ a b).mpr ((qmy a b).mp ((qa M.σ _ _).mp h)) }
 let ze : qi.Vert ↪ M.Vert :=
  {
   toFun := fun u => Quotient.liftOn u (fun y => M.src (Sum.inr y))
    (fun a b hab => (qa M.σ _ _).mpr ((qmz a b).mpr hab))
   inj' := fun u v h => by
    induction u using Quotient.ind with | _ a =>
    induction v using Quotient.ind with | _ b =>
    exact (qa qi.σ a b).mpr ((qmz a b).mp ((qa M.σ _ _).mp h)) }
 have qfq : ∀ u : qh.Vert, ∀ v : qi.Vert, zt u = ze v ↔
   (u = qh.src qe ∧ v = qi.src qq) ∨ (u = qh.dst qe ∧ v = qi.dst qq) := by
  intro u v
  induction u using Quotient.ind with | _ x =>
  induction v using Quotient.ind with | _ y =>
  change zb M.σ (Sum.inl x) = zb M.σ (Sum.inr y) ↔
   (qh.src x = qh.src qe ∧ qi.src y = qi.src qq) ∨
   (qh.src x = qh.dst qe ∧ qi.src y = qi.dst qq)
  rw [qa, qxd, ← qq6, ← qq4, ← qq5]
  change _ ↔
   (zb qh.σ x = zb qh.σ a₂ ∧ zb qi.σ y = zb qi.σ qm0) ∨
   (zb qh.σ x = zb qh.σ a₁ ∧ zb qi.σ y = zb qi.σ qkq)
  simp only [qa]
  exact ⟨fun h => h.imp (fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩) (fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩),
     fun h => h.imp (fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩) (fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩)⟩
 have qjz : zt (qh.src qe) = ze (qi.src qq) := (qfq _ _).mpr (Or.inl ⟨rfl, rfl⟩)
 have qm2 : zt (qh.dst qe) = ze (qi.dst qq) := (qfq _ _).mpr (Or.inr ⟨rfl, rfl⟩)
 have qdn : ∀ w : M.Vert, (∃ u, w = zt u) ∨ (∃ v, w = ze v) := by
  intro w; induction w using Quotient.ind with
  | _ s =>
   rcases s with x | y
   · exact Or.inl ⟨qh.src x, rfl⟩
   · exact Or.inr ⟨qi.src y, rfl⟩
 have qd5 : ∀ qfo qga : qh.Vert, M.graph.Adj (zt qfo) (zt qga) ↔ qh.graph.Adj qfo qga := by
  intro qfo qga
  constructor
  ·
   rintro ⟨hne, x | y, hs, ht⟩
   ·
    exact ⟨fun h => hne (congrArg zt h), x,
     zt.injective (by change M.src (Sum.inl x) = zt qfo; exact hs),
     zt.injective (by change M.src (Sum.inl (qh.α x)) = zt qga; exact ht)⟩
   ·
    rcases (qfq qfo (qi.src y)).mp hs.symm with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
    rcases (qfq qga (qi.dst y)).mp ht.symm with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact (hne rfl).elim
    · exact ⟨qpe, qe, rfl, rfl⟩
    · exact ⟨qpe.symm, qh.α qe, rfl, by simp [DartMap.dst, qh.α_sq]⟩
    · exact (hne rfl).elim
  ·
   rintro ⟨hne, x, rfl, rfl⟩
   exact ⟨fun h => hne (zt.injective h), Sum.inl x, rfl, rfl⟩
 have qbg : ∀ qh1 qiy : qi.Vert, M.graph.Adj (ze qh1) (ze qiy) ↔ qi.graph.Adj qh1 qiy := by
  intro qh1 qiy
  constructor
  ·
   rintro ⟨hne, x | y, hs, ht⟩
   ·
    rcases (qfq (qh.src x) qh1).mp hs with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    rcases (qfq (qh.dst x) qiy).mp ht with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact (hne rfl).elim
    · exact ⟨qpf, qq, rfl, rfl⟩
    · exact ⟨qpf.symm, qi.α qq, rfl, by simp [DartMap.dst, qi.α_sq]⟩
    · exact (hne rfl).elim
   ·
    exact ⟨fun h => hne (congrArg ze h), y,
     ze.injective (by change M.src (Sum.inr y) = ze qh1; exact hs),
     ze.injective (by change M.src (Sum.inr (qi.α y)) = ze qiy; exact ht)⟩
  ·
   rintro ⟨hne, y, rfl, rfl⟩
   exact ⟨fun h => hne (ze.injective h), Sum.inr y, rfl, rfl⟩
 have qfl : ∀ u : qh.Vert, ∀ v : qi.Vert,
   u ≠ qh.src qe → u ≠ qh.dst qe → v ≠ qi.src qq → v ≠ qi.dst qq →
   ¬ M.graph.Adj (zt u) (ze v) := by
  rintro u v hu1 hu2 hv1 hv2 ⟨_, x | y, hs, ht⟩
  ·
   rcases (qfq (qh.dst x) v).mp ht with ⟨_, rfl⟩ | ⟨_, rfl⟩
   · exact hv1 rfl
   · exact hv2 rfl
  ·
   rcases (qfq u (qi.src y)).mp hs.symm with ⟨rfl, _⟩ | ⟨rfl, _⟩
   · exact hu1 rfl
   · exact hu2 rfl
 have qam : M.z4 := by
  have : Nonempty M.Vert := ⟨zt (qh.src qe)⟩
  have qcf : ∀ w : M.Vert, M.graph.Reachable (zt (qh.src qe)) w := by
   intro w
   rcases qdn w with ⟨u, rfl⟩ | ⟨v, rfl⟩
   ·
    let qq0 : qh.graph →g M.graph := ⟨zt, fun h => (qd5 _ _).mpr h⟩
    exact SimpleGraph.Reachable.map qq0 (qav.1.2 (qh.src qe) u)
   ·
    rw [qjz]
    let qq1 : qi.graph →g M.graph := ⟨ze, fun h => (qbg _ _).mpr h⟩
    exact SimpleGraph.Reachable.map qq1 (qbr.1.2 (qi.src qq) v)
  exact ⟨⟨Sum.inl qe⟩, ⟨fun a b => (qcf a).symm.trans (qcf b)⟩⟩
 have hE : M.E = qh.E + qi.E := by
  have h1 := qh.qad
  have h2 := qi.qad
  have h3 := M.qad
  have hc : Fintype.card (qb5 ⊕ qb6) = Fintype.card qb5 + Fintype.card qb6 := Fintype.card_sum
  omega
 have hV : M.V + 2 = qh.V + qi.V := by
  change qp M.σ + 2 = qh.V + qi.V
  rw [hMσ]
  have h1 := qx qbf qxf
  have h2 := qx qfp qxe
  have h3 := qcb qh.σ qi.σ
  dsimp only [qbf, qfp, V] at h1 h2 h3 ⊢
  omega
 let qvb := qi.α qq
 let qn4 := Equiv.Perm.sumCongr qh.φ qi.φ
 let qn5 := qn4 * @Equiv.swap (qb5 ⊕ qb6) (Classical.decEq _) (Sum.inl qe) (Sum.inr (qi.φ⁻¹ qvb))
 have qt1 : ¬ qn4.SameCycle (Sum.inl qe) (Sum.inr (qi.φ⁻¹ qvb)) :=
  qf qh.φ qi.φ qe (qi.φ⁻¹ qvb)
 have qxh : qn5.SameCycle (Sum.inr qvb) (Sum.inl (qh.φ⁻¹ qe)) := by
  dsimp only [qn5]
  rw [z1 qn4 qt1]
  right
  refine ⟨Or.inr ?_, Or.inl ?_⟩
  ·
   rw [q7]
   exact ⟨1, by simp⟩
  ·
   rw [za]
   exact ⟨-1, by simp⟩
 have hF : M.F = qh.F + qi.F := by
  change qp M.φ = qh.F + qi.F
  have hMφ : M.φ = qn5 * @Equiv.swap (qb5 ⊕ qb6) (Classical.decEq _)
    (Sum.inr qvb) (Sum.inl (qh.φ⁻¹ qe)) := by
   rw [qno qh qi qe qq qas qaw]
   dsimp [qn5, qn4, qvb]
   congr 1
   · congr 1; exact qb4 _ (Classical.decEq _) _ _
   · exact qb4 _ (Classical.decEq _) _ _
  rw [hMφ]
  have h1 := zi qn5 (Sum.inr_ne_inl) qxh
  have h2 := qx qn4 qt1
  have h3 := qcb qh.φ qi.φ
  dsimp only [qn5, qn4, F] at h1 h2 h3 ⊢
  omega
 have hg0 : M.qj := ⟨qam, by have := qav.2; have := qbr.2; omega⟩
 exact ⟨hg0, zt, ze, qjz, qm2, qfq, qdn, qd5, qbg, qfl⟩
end
end DartMap
end FaryProof
namespace Wagner
noncomputable section
open scoped Classical
open SimpleGraph OMA.S_wp_apex_graph FaryProof FaryProof.PermCycles FaryProof.DartMap
lemma qdt {V : Type} (G : SimpleGraph V) (A K : Set V)
  (hsep : ∀ x ∈ A, ∀ y, y ∉ A → y ∉ K → ¬ G.Adj x y)
  {x y : V} (hx : x ∈ A ∪ K) (hy : y ∈ K) (qgp : G.Reachable x y) :
  ∃ (z : V) (hz : z ∈ K), (G.induce (A ∪ K)).Reachable ⟨x, hx⟩ ⟨z, Or.inr hz⟩ := by
 obtain ⟨wk⟩ := qgp
 induction wk with
 | @nil u => exact ⟨u, hy, .rfl⟩
 | @cons u w t huw _ ih =>
  by_cases huK : u ∈ K
  · exact ⟨u, huK, .rfl⟩
  ·
   have huA : u ∈ A := hx.resolve_right huK
   by_cases hwK : w ∈ K
   ·
    exact ⟨w, hwK, SimpleGraph.Adj.reachable
     (show (G.induce (A ∪ K)).Adj ⟨u, hx⟩ ⟨w, Or.inr hwK⟩ from huw)⟩
   ·
    have hwA : w ∈ A := by_contra fun hnwA => hsep u huA w hnwA hwK huw
    obtain ⟨z, hzK, hrz⟩ := ih (Or.inl hwA) hy
    exact ⟨z, hzK, (SimpleGraph.Adj.reachable
     (show (G.induce (A ∪ K)).Adj ⟨u, hx⟩ ⟨w, Or.inl hwA⟩ from huw)).trans hrz⟩
private lemma qbp {V : Type} [Fintype V] (S : Set V) [Fintype S] {b : V} (hb : b ∉ S) :
  Fintype.card S < Fintype.card V := by
 have hss : Finset.univ.image (Subtype.val : S → V) ⊂ Finset.univ := by
  rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
  refine ⟨b, Finset.mem_univ b, ?_⟩
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  rintro ⟨x, hxb⟩; exact hb (hxb ▸ x.2)
 have := Finset.card_lt_card hss
 rwa [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ, Finset.card_univ] at this
lemma qfr {V : Type} [Fintype V] (G : SimpleGraph V)
  (hV3 : 3 ≤ Fintype.card V) (qam : G.Connected) (hn2 : ¬ IsKVertexConnected G 2)
  (hwf : zz G)
  (ih : ∀ (W : Type) [Fintype W] (H : SimpleGraph W),
   2 ≤ Fintype.card W → Fintype.card W < Fintype.card V → H.Connected → zz H →
   ∃ (D : Type) (_ : Fintype D) (M : DartMap D),
    M.qj ∧ ∃ (e : W ≃ M.Vert), ∀ u v : W, H.Adj u v ↔ M.graph.Adj (e u) (e v)) :
  ∃ (D : Type) (_ : Fintype D) (M : DartMap D),
   M.qj ∧ ∃ (e : V ≃ M.Vert), ∀ u v : V, G.Adj u v ↔ M.graph.Adj (e u) (e v) := by
 have qsq : ∃ v : V, ¬ (G.induce ({v}ᶜ : Set V)).Connected := by
  by_contra hall; push Not at hall; apply hn2
  refine ⟨by omega, fun X hX => ?_⟩
  by_cases h0 : X.card = 0
  ·
   rw [Finset.card_eq_zero] at h0; subst h0
   let iso : G ≃g G.induce ((↑(∅ : Finset V) : Set V)ᶜ) :=
    ⟨⟨fun u => ⟨u, by simp⟩, fun u => u.1, fun _ => rfl, fun _ => rfl⟩, Iff.rfl⟩
   exact iso.connected_iff.mp qam
  ·
   obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (by omega : X.card = 1)
   have hset : ((↑({v} : Finset V) : Set V)ᶜ) = ({v}ᶜ : Set V) := by ext x; simp
   rw [hset]; exact hall v
 obtain ⟨v, hncut⟩ := qsq
 have qq7 : Nonempty ({v}ᶜ : Set V) := by
  by_contra hno; rw [not_nonempty_iff] at hno
  have hle : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.mpr fun a b => by
   have ha : a = v := by_contra fun h => hno.false ⟨a, h⟩
   have hb : b = v := by_contra fun h => hno.false ⟨b, h⟩
   exact ha.trans hb.symm
  omega
 have : Nonempty ({v}ᶜ : Set V) := qq7
 obtain ⟨qlj⟩ := qq7
 let A : Set V := { x : V | ∃ hx : x ≠ v, (G.induce ({v}ᶜ : Set V)).Reachable qlj ⟨x, hx⟩ }
 let B : Set V := { x : V | x ≠ v ∧ x ∉ A }
 have qn6 : qlj.1 ∈ A := ⟨qlj.2, .rfl⟩
 have qw3 : ∃ qnn : V, qnn ∈ B := by
  by_contra hno; push Not at hno; apply hncut
  refine ⟨fun x y => ?_⟩
  have hx : x.1 ∈ A := by_contra fun hnx => hno x.1 ⟨x.2, hnx⟩
  have hy : y.1 ∈ A := by_contra fun hny => hno y.1 ⟨y.2, hny⟩
  exact hx.choose_spec.symm.trans hy.choose_spec
 obtain ⟨qnn, qgr⟩ := qw3
 have qk6 : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y := fun x ⟨hx, hrx⟩ y ⟨hy, hnyA⟩ hxy =>
  hnyA ⟨hy, hrx.trans (Adj.reachable (show (G.induce ({v}ᶜ : Set V)).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy))⟩
 have qq8 : ∀ (C : Set V) [Fintype (C ∪ {v} : Set V)] (c : V), c ∈ C → c ≠ v →
   (∀ p ∈ C, ∀ q, q ∉ C → q ∉ ({v} : Set V) → ¬ G.Adj p q) →
   2 ≤ Fintype.card (C ∪ {v} : Set V) ∧ (G.induce (C ∪ {v})).Connected := by
  intro C _ c hcC hcv hsepC
  let S : Set V := C ∪ {v}
  have h2 : 2 ≤ Fintype.card S := by
   have hne : (⟨c, Or.inl hcC⟩ : S) ≠ ⟨v, Or.inr rfl⟩ := fun h => hcv (congrArg Subtype.val h)
   have hc : ({(⟨c, Or.inl hcC⟩ : S), ⟨v, Or.inr rfl⟩} : Finset S).card = 2 := by
    rw [Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton]
   have := Finset.card_le_univ ({(⟨c, Or.inl hcC⟩ : S), ⟨v, Or.inr rfl⟩} : Finset S); omega
  have : Nonempty S := ⟨⟨v, Or.inr rfl⟩⟩
  have hr : ∀ x : S, (G.induce S).Reachable x ⟨v, Or.inr rfl⟩ := fun x => by
   obtain ⟨z, hz, hrz⟩ := qdt G C {v} hsepC x.2 (Set.mem_singleton v)
    (qam.preconnected x.1 v)
   rcases Set.mem_singleton_iff.mp hz with rfl; exact hrz
  exact ⟨h2, ⟨fun x y => (hr x).trans (hr y).symm⟩⟩
 let qgb : Set V := A ∪ {v}
 let qk7 : Set V := B ∪ {v}
 obtain ⟨qxi, qjj⟩ := qq8 A qlj.1 qn6 qlj.2
  (fun p hp q hnqA hnqK => qk6 p hp q ⟨by simpa using hnqK, hnqA⟩)
 obtain ⟨qxj, qo8⟩ := qq8 B qnn qgr qgr.1
  (fun p hp q hnqB hnqK hpq => qk6 q (by_contra fun hnqA => hnqB ⟨by simpa using hnqK, hnqA⟩) p hp hpq.symm)
 have qxk : Fintype.card qgb < Fintype.card V := qbp qgb (b := qnn) (by
  rintro (hbA | hbv); exacts [qgr.2 hbA, qgr.1 (Set.mem_singleton_iff.mp hbv)])
 have qxl : Fintype.card qk7 < Fintype.card V := qbp qk7 (b := qlj.1) (by
  rintro (haB | heq); exacts [haB.2 qn6, qlj.2 (Set.mem_singleton_iff.mp heq)])
 obtain ⟨qb5, _, qh, qav, qf8, qu4⟩ := ih qgb (G.induce qgb) qxi qxk qjj
  (qa8 (qiq G qgb) hwf)
 obtain ⟨qb6, _, qi, qbr, qip, qqs⟩ := ih qk7 (G.induce qk7) qxj qxl qo8
  (qa8 (qiq G qk7) hwf)
 let qh1 : qh.Vert := qf8 ⟨v, Or.inr rfl⟩
 let qiy : qi.Vert := qip ⟨v, Or.inr rfl⟩
 obtain ⟨qe, qj0⟩ : ∃ qe : qb5, qh.src qe = qh1 := by
  induction qh1 using Quotient.ind with | _ x => exact ⟨x, rfl⟩
 obtain ⟨qq, q44⟩ : ∃ qq : qb6, qi.src qq = qiy := by
  induction qiy using Quotient.ind with | _ y => exact ⟨y, rfl⟩
 obtain ⟨hg0, zt, ze, _, _, qll, qfq, qdn, qd5, qbg, qfl⟩ :=
  qkp qh qi qe qq qav qbr
 let M := oneSum qh qi qe qq
 let f : V → M.Vert := fun x =>
  if hx : x ∈ qgb then zt (qf8 ⟨x, hx⟩)
  else ze (qip ⟨x, Or.inl ⟨fun hxv => hx (Or.inr hxv), fun hxA => hx (Or.inl hxA)⟩⟩)
 have qq9 : ∀ (x : V) (hx : x ∈ qgb), f x = zt (qf8 ⟨x, hx⟩) := fun x hx => dif_pos hx
 have qpg : ∀ (x : V) (hx : x ∈ qk7), f x = ze (qip ⟨x, hx⟩) := by
  intro x hx; by_cases hx1 : x ∈ qgb
  ·
   have hxv : x = v := by
    rcases hx1 with hxA | hxv
    · rcases hx with hxB | hxv; exacts [(hxB.2 hxA).elim, Set.mem_singleton_iff.mp hxv]
    · exact Set.mem_singleton_iff.mp hxv
   subst x; rw [qq9 v (Or.inr rfl)]; change zt qh1 = ze qiy; rw [← qj0, ← q44]; exact qll
  · exact dif_neg hx1
 have qd6 : ∀ {x : V}, x ∉ qgb → x ∈ B := fun hx => ⟨fun h => hx (Or.inr h), fun h => hx (Or.inl h)⟩
 have qra : ∀ x y : V, (hx : x ∈ qgb) → (hy : y ∈ qk7) → f x = f y → x = v ∧ y = v := by
  intro x y hx hy hxy
  rw [qq9 x hx, qpg y hy] at hxy
  obtain ⟨h1, h2⟩ := (qfq _ _).mp hxy
  exact ⟨congrArg Subtype.val (qf8.injective (h1.trans qj0)),
     congrArg Subtype.val (qip.injective (h2.trans q44))⟩
 have qi9 : Function.Bijective f := by
  constructor
  ·
   intro x y hxy
   by_cases hx1 : x ∈ qgb <;> by_cases hy1 : y ∈ qgb
   · rw [qq9 x hx1, qq9 y hy1] at hxy; exact congrArg Subtype.val (qf8.injective (zt.injective hxy))
   · obtain ⟨hxv, hyv⟩ := qra x y hx1 (Or.inl (qd6 hy1)) hxy; exact hxv.trans hyv.symm
   · obtain ⟨hyv, hxv⟩ := qra y x hy1 (Or.inl (qd6 hx1)) hxy.symm; exact hxv.trans hyv.symm
   ·
    rw [qpg x (Or.inl (qd6 hx1)), qpg y (Or.inl (qd6 hy1))] at hxy
    exact congrArg Subtype.val (qip.injective (ze.injective hxy))
  ·
   intro w; rcases qdn w with ⟨u, rfl⟩ | ⟨u, rfl⟩
   · obtain ⟨⟨x, hx⟩, rfl⟩ := qf8.surjective u; exact ⟨x, qq9 x hx⟩
   · obtain ⟨⟨x, hx⟩, rfl⟩ := qip.surjective u; exact ⟨x, qpg x hx⟩
 have qn7 : ∀ x y : V, x ∈ qgb → y ∉ qgb → (G.Adj x y ↔ M.graph.Adj (f x) (f y)) := by
  intro x y hx1 hy1
  have hyB : y ∈ B := qd6 hy1
  by_cases hxv : x = v
  · subst x; rw [qpg v (Or.inr rfl), qpg y (Or.inl hyB), qbg, ← qqs]; rfl
  ·
   rw [qq9 x hx1, qpg y (Or.inl hyB)]
   refine ⟨fun h => (qk6 x (hx1.resolve_right hxv) y hyB h).elim, fun h => ?_⟩
   exfalso; refine qfl (qf8 ⟨x, hx1⟩) (qip ⟨y, Or.inl hyB⟩) ?_ ?_ h
   · exact fun heq => hxv (congrArg Subtype.val (qf8.injective (heq.trans qj0)))
   · exact fun heq => hyB.1 (congrArg Subtype.val (qip.injective (heq.trans q44)))
 refine ⟨qb5 ⊕ qb6, inferInstance, M, hg0, Equiv.ofBijective f qi9, fun x y => ?_⟩
 change G.Adj x y ↔ M.graph.Adj (f x) (f y)
 by_cases hx1 : x ∈ qgb <;> by_cases hy1 : y ∈ qgb
 · rw [qq9 x hx1, qq9 y hy1, qd5, ← qu4]; rfl
 · exact qn7 x y hx1 hy1
 · rw [G.adj_comm, M.graph.adj_comm]; exact qn7 y x hy1 hx1
 · rw [qpg x (Or.inl (qd6 hx1)), qpg y (Or.inl (qd6 hy1)), qbg, ← qqs]; rfl
lemma qfs {V : Type} [Fintype V] (G : SimpleGraph V)
  (hV4 : 4 ≤ Fintype.card V) (h2conn : IsKVertexConnected G 2) (hn3 : ¬ IsKVertexConnected G 3)
  (hwf : zz G)
  (ih : ∀ (W : Type) [Fintype W] (H : SimpleGraph W),
   2 ≤ Fintype.card W → Fintype.card W < Fintype.card V → H.Connected → zz H →
   ∃ (D : Type) (_ : Fintype D) (M : DartMap D),
    M.qj ∧ ∃ (e : W ≃ M.Vert), ∀ u v : W, H.Adj u v ↔ M.graph.Adj (e u) (e v)) :
  ∃ (D : Type) (_ : Fintype D) (M : DartMap D),
   M.qj ∧ ∃ (e : V ≃ M.Vert), ∀ u v : V, G.Adj u v ↔ M.graph.Adj (e u) (e v) := by
 have qsq : ∃ u v : V, u ≠ v ∧ ¬ (G.induce (({u, v} : Set V)ᶜ)).Connected := by
  by_contra hall; push Not at hall; apply hn3
  refine ⟨by omega, fun X hX => ?_⟩
  by_cases hlt2 : X.card < 2
  · exact h2conn.2 X hlt2
  ·
   obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (by omega : X.card = 2)
   have hset : ((↑({u, v} : Finset V) : Set V)ᶜ) = (({u, v} : Set V)ᶜ) := by ext x; simp
   rw [hset]; exact hall u v huv
 obtain ⟨u, v, huv, hncut⟩ := qsq
 let U : Set V := ({u, v} : Set V)ᶜ
 have qkr : ∀ x : V, x ∈ U ↔ x ≠ u ∧ x ≠ v := fun x => by
  simp [U, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
 have q89 : Nonempty U := by
  by_contra hno; rw [not_nonempty_iff] at hno
  have hsub : (Finset.univ : Finset V) ⊆ {u, v} := fun x _ => by
   by_cases hxu : x = u
   · simp [hxu]
   ·
    have hxv : x = v := by_contra fun hxv => hno.false ⟨x, (qkr x).mpr ⟨hxu, hxv⟩⟩
    simp [hxv]
  have := (Finset.card_le_card hsub).trans Finset.card_le_two
  rw [Finset.card_univ] at this; omega
 have : Nonempty U := q89
 obtain ⟨qlj⟩ := q89
 let A : Set V := { x : V | ∃ hx : x ∈ U, (G.induce U).Reachable qlj ⟨x, hx⟩ }
 let B : Set V := { x : V | x ∈ U ∧ x ∉ A }
 have qn6 : qlj.1 ∈ A := ⟨qlj.2, .rfl⟩
 have qw3 : ∃ qnn : V, qnn ∈ B := by
  by_contra hno; push Not at hno; apply hncut
  refine ⟨fun x y => ?_⟩
  have hx : x.1 ∈ A := by_contra fun hnx => hno x.1 ⟨x.2, hnx⟩
  have hy : y.1 ∈ A := by_contra fun hny => hno y.1 ⟨y.2, hny⟩
  exact hx.choose_spec.symm.trans hy.choose_spec
 obtain ⟨qnn, qgr⟩ := qw3
 let Cb : Set V := { x : V | ∃ hx : x ∈ U, (G.induce U).Reachable ⟨qnn, qgr.1⟩ ⟨x, hx⟩ }
 have q45 : qnn ∈ Cb := ⟨qgr.1, .rfl⟩
 have qrb : Cb ⊆ B := fun x ⟨hxU, hrx⟩ =>
  ⟨hxU, fun ⟨_, hra⟩ => qgr.2 ⟨qgr.1, hra.trans hrx.symm⟩⟩
 have qk6 : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y := fun x ⟨hx, hrx⟩ y ⟨hy, hnyA⟩ hxy =>
  hnyA ⟨hy, hrx.trans (Adj.reachable (show (G.induce U).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy))⟩
 have qk8 : ∀ (C : Set V), C ⊆ U → C.Nonempty →
   (∀ x ∈ C, ∀ y ∈ U, y ∉ C → ¬ G.Adj x y) →
   ∀ (t o : V), t ≠ o → t ∉ U → o ∉ U → (∀ x : V, x ≠ t → x ≠ o → x ∈ U) →
   ∃ x ∈ C, G.Adj x t := by
  intro C hCU ⟨qnp, q9a⟩ hclopen t o hto htU hoU hmkU
  let So : Set V := (↑({o} : Finset V) : Set V)ᶜ
  have hc1 : (G.induce So).Connected := h2conn.2 {o} (by simp)
  have q9b : qnp ∈ So := by simp only [So, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_singleton]; rintro rfl; exact hoU (hCU q9a)
  have zc5 : t ∈ So := by simp [So, hto]
  obtain ⟨wk⟩ := hc1.preconnected ⟨qnp, q9b⟩ ⟨t, zc5⟩
  have q9c : ∀ {p q : So}, (G.induce So).Walk p q → p.1 ∈ C → q.1 = t → ∃ x ∈ C, G.Adj x t := by
   intro p q wk'
   induction wk' with
   | @nil z => intro hzC hzt; exact (htU (hzt ▸ hCU hzC)).elim
   | @cons p w _ hpw _ ihw =>
    intro hpC hqt
    by_cases hwt : w.1 = t
    · exact ⟨p.1, hpC, hwt ▸ hpw⟩
    ·
     have hwU : w.1 ∈ U := hmkU w.1 hwt (by simpa [So] using w.2)
     exact ihw (by_contra fun hnwC => hclopen p.1 hpC w.1 hwU hnwC hpw) hqt
  exact q9c wk q9a rfl
 have qxm : u ∉ U := fun h => ((qkr u).mp h).1 rfl
 have qxn : v ∉ U := fun h => ((qkr v).mp h).2 rfl
 have qm3 : ∀ (C : Set V), C ⊆ U → C.Nonempty →
   (∀ x ∈ C, ∀ y ∈ U, y ∉ C → ¬ G.Adj x y) →
   (∃ x ∈ C, G.Adj x u) ∧ (∃ x ∈ C, G.Adj x v) := fun C hCU hne hcl =>
  ⟨qk8 C hCU hne hcl u v huv qxm qxn (fun x h1 h2 => (qkr x).mpr ⟨h1, h2⟩),
  qk8 C hCU hne hcl v u huv.symm qxn qxm (fun x h1 h2 => (qkr x).mpr ⟨h2, h1⟩)⟩
 obtain ⟨⟨xa_u, q2l, qrc⟩, ⟨xa_v, q2m, qrd⟩⟩ :=
  qm3 A (fun _ h => h.1) ⟨qlj.1, qn6⟩ (fun x hx y hy hny => qk6 x hx y ⟨hy, hny⟩)
 obtain ⟨⟨xb_u, qxo, qre⟩, ⟨xb_v, qxp, qrf⟩⟩ :=
  qm3 Cb (fun _ h => h.1) ⟨qnn, q45⟩ (fun x ⟨hxU, hrx⟩ y hyU hny hxy =>
   hny ⟨hyU, hrx.trans (Adj.reachable (show (G.induce U).Adj ⟨x, hxU⟩ ⟨y, hyU⟩ from hxy))⟩)
 have qrg : ∀ q46 : U,
   (G.induce { x : V | ∃ hx : x ∈ U, (G.induce U).Reachable q46 ⟨x, hx⟩ }).Connected := by
  intro q46
  let C := { x : V | ∃ hx : x ∈ U, (G.induce U).Reachable q46 ⟨x, hx⟩ }
  have qxq : q46.1 ∈ C := ⟨q46.2, .rfl⟩
  have : Nonempty C := ⟨⟨q46.1, qxq⟩⟩
  have hr : ∀ x : C, (G.induce C).Reachable ⟨q46.1, qxq⟩ x := by
   intro x; obtain ⟨_, ⟨wk⟩⟩ := x.2
   have lift : ∀ {p q : U}, (G.induce U).Walk p q →
     ∀ (hp : p.1 ∈ C) (hq : q.1 ∈ C), (G.induce C).Reachable ⟨p.1, hp⟩ ⟨q.1, hq⟩ := by
    intro p q wk'; induction wk' with
    | @nil _ => intro _ _; exact .rfl
    | @cons p w _ hpw _ ihw =>
     intro hpC hqC
     have hwC : w.1 ∈ C := ⟨w.2, hpC.choose_spec.trans (Adj.reachable hpw)⟩
     exact (Adj.reachable (show (G.induce C).Adj ⟨p.1, hpC⟩ ⟨w.1, hwC⟩ from hpw)).trans (ihw hwC hqC)
   exact lift wk qxq x.2
  exact ⟨fun x y => (hr x).symm.trans (hr y)⟩
 have qxr : (G.induce A).Connected := qrg qlj
 have qt2 : (G.induce Cb).Connected := qrg ⟨qnn, qgr.1⟩
 have qxs : G.Connected := by
  have : Nonempty V := ⟨u⟩
  let hom : G.induce ((↑(∅ : Finset V) : Set V)ᶜ) →g G := ⟨Subtype.val, fun h => h⟩
  exact ⟨fun p q => Reachable.map hom ((h2conn.2 ∅ (by simp)).preconnected ⟨p, by simp⟩ ⟨q, by simp⟩)⟩
 have qm4 : ∀ (C R Q : Set V) (qnp q64 xu xv qu qv : V),
   C ⊆ U → R ⊆ C → Q ⊆ U → Disjoint C Q →
   qnp ∈ C → q64 ∈ U → q64 ∉ C →
   (G.induce R).Connected → (G.induce Q).Connected →
   xu ∈ R → G.Adj xu u → xv ∈ R → G.Adj xv v →
   qu ∈ Q → G.Adj qu u → qv ∈ Q → G.Adj qv v →
   (∀ p ∈ C, ∀ q, q ∉ C → q ∉ ({u, v} : Set V) → ¬ G.Adj p q) →
   let S : Set V := C ∪ {u, v}
   let u_s : S := ⟨u, Or.inr (Or.inl rfl)⟩
   let v_s : S := ⟨v, Or.inr (Or.inr rfl)⟩
   let Gp : SimpleGraph S := G.induce S ⊔ zv u_s v_s
   ∃ (Ds : Type) (_ : Fintype Ds) (Ms : DartMap Ds),
    Ms.qj ∧ Ms.zf ∧
    ∃ (es : S ≃ Ms.Vert), ∀ a b : S, Gp.Adj a b ↔ Ms.graph.Adj (es a) (es b) := by
  intro C R Q qnp q64 xu xv qu qv hCU hRC hQU hCQ qhc q2n qxt q47 q48
   hxuR qm5 hxvR q49 hquQ q5a hqvQ qxu hsepC
  let S : Set V := C ∪ {u, v}
  let u_s : S := ⟨u, Or.inr (Or.inl rfl)⟩
  let v_s : S := ⟨v, Or.inr (Or.inr rfl)⟩
  let Gp : SimpleGraph S := G.induce S ⊔ zv u_s v_s
  have q0s : u_s ≠ v_s := fun h => huv (congrArg Subtype.val h)
  have q5b : (G.induce S).Connected := by
   have : Nonempty S := ⟨u_s⟩
   let homR : G.induce R →g G.induce S := ⟨fun z => ⟨z.1, Or.inl (hRC z.2)⟩, fun h => h⟩
   have q5c : (G.induce S).Reachable u_s v_s :=
    ((Adj.reachable (show (G.induce S).Adj u_s ⟨xu, Or.inl (hRC hxuR)⟩ from qm5.symm)).trans
     (Reachable.map homR (q47.preconnected ⟨xu, hxuR⟩ ⟨xv, hxvR⟩))).trans
     (Adj.reachable (show (G.induce S).Adj ⟨xv, Or.inl (hRC hxvR)⟩ v_s from q49))
   have hr : ∀ x : S, (G.induce S).Reachable x u_s := fun x => by
    obtain ⟨z, hz, hrz⟩ := qdt G C {u, v} hsepC x.2 (Or.inl rfl)
     (qxs.preconnected x.1 u)
    rcases hz with rfl | hzv
    · exact hrz
    · rcases Set.mem_singleton_iff.mp hzv with rfl; exact hrz.trans q5c.symm
   exact ⟨fun x y => (hr x).trans (hr y).symm⟩
  have q9d : IsMinor Gp G := by
   let Br : S → Set V := fun x => if x = u_s then insert u Q else {x.1}
   have q0t : (G.induce (insert u Q)).Connected := by
    have : Nonempty (insert u Q : Set V) := ⟨⟨u, Or.inl rfl⟩⟩
    let homQ : G.induce Q →g G.induce (insert u Q) := ⟨fun z => ⟨z.1, Or.inr z.2⟩, fun h => h⟩
    have hr : ∀ z : (insert u Q : Set V), (G.induce (insert u Q)).Reachable ⟨u, Or.inl rfl⟩ z := by
     intro z; rcases z.2 with hzu | hzQ
     · rw [show z = ⟨u, Or.inl rfl⟩ from Subtype.ext hzu]
     ·
      exact (Adj.reachable (show (G.induce (insert u Q)).Adj ⟨u, Or.inl rfl⟩ ⟨qu, Or.inr hquQ⟩ from q5a.symm)).trans
       (Reachable.map homQ (q48.preconnected ⟨qu, hquQ⟩ ⟨z.1, hzQ⟩))
    exact ⟨fun a b => (hr a).symm.trans (hr b)⟩
   have qxv : ∀ y : S, y ≠ u_s → Disjoint (insert u Q) {y.1} := by
    intro y hy
    rw [Set.disjoint_singleton_right]
    rintro (hyu | hyQ)
    · exact hy (Subtype.ext (show y.1 = u_s.1 from hyu))
    ·
     rcases y.2 with hyC | (hyu | hyv)
     · exact Set.disjoint_left.mp hCQ hyC hyQ
     · exact hy (Subtype.ext hyu)
     · exact ((qkr y.1).mp (hQU hyQ)).2 (Set.mem_singleton_iff.mp hyv)
   refine ⟨Br, ?_, ?_, ?_, ?_⟩
   · intro x; by_cases hx : x = u_s <;> [exact ⟨u, by simp [Br, hx]⟩; exact ⟨x.1, by simp [Br, hx]⟩]
   ·
    intro x y hxy
    by_cases hx : x = u_s <;> by_cases hy : y = u_s
    · exact (hxy (hx.trans hy.symm)).elim
    · dsimp only [Br]; rw [if_pos hx, if_neg hy]; exact qxv y hy
    · dsimp only [Br]; rw [if_neg hx, if_pos hy]; exact (qxv x hx).symm
    ·
     dsimp only [Br]; rw [if_neg hx, if_neg hy, Set.disjoint_singleton]
     exact fun h => hxy (Subtype.ext h)
   ·
    intro x; by_cases hx : x = u_s
    · dsimp only [Br]; rw [if_pos hx]; exact q0t
    ·
     dsimp only [Br]; rw [if_neg hx]
     have : Nonempty ({x.1} : Set V) := ⟨⟨x.1, rfl⟩⟩
     exact ⟨fun a b => by rw [show a = ⟨x.1, rfl⟩ from Subtype.ext a.2, show b = ⟨x.1, rfl⟩ from Subtype.ext b.2]⟩
   ·
    intro x y hxy
    rcases hxy with hG | hE
    ·
     refine ⟨x.1, ?_, y.1, ?_, hG⟩
     · by_cases hx : x = u_s <;> simp [Br, u_s, hx]
     · by_cases hy : y = u_s <;> simp [Br, u_s, hy]
    ·
     rcases (qz q0s).mp hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
     · exact ⟨qv, by simp [Br, hqvQ], v, by dsimp [Br]; rw [if_neg q0s.symm]; rfl, qxu⟩
     · exact ⟨v, by dsimp [Br]; rw [if_neg q0s.symm]; rfl, qv, by simp [Br, hqvQ], qxu.symm⟩
  have q0u : 3 ≤ Fintype.card S := by
   let c_s : S := ⟨qnp, Or.inl qhc⟩
   have h1 : c_s ≠ u_s := fun h => ((qkr qnp).mp (hCU qhc)).1 (congrArg Subtype.val h)
   have h2 : c_s ≠ v_s := fun h => ((qkr qnp).mp (hCU qhc)).2 (congrArg Subtype.val h)
   have hc : ({c_s, u_s, v_s} : Finset S).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h1, h2]),
      Finset.card_insert_of_notMem (by simp [q0s]), Finset.card_singleton]
   have := Finset.card_le_univ ({c_s, u_s, v_s} : Finset S); omega
  have qol : Fintype.card S < Fintype.card V := qbp S (b := q64) (by
   rintro (hqC | (hqu | hqv))
   · exact qxt hqC
   · exact ((qkr q64).mp q2n).1 hqu
   · exact ((qkr q64).mp q2n).2 (Set.mem_singleton_iff.mp hqv))
  obtain ⟨zfc, _, q9e, qqz, qqd, q5d⟩ := ih S Gp (by omega) qol
   (q5b.mono le_sup_left) (qa8 q9d hwf)
  have zc6 : 3 ≤ q9e.V := by rw [DartMap.V, qd, ← Fintype.card_congr qqd]; exact q0u
  obtain ⟨Ds, _, Ms, hg0s, hsimps, es, hes⟩ := Triangulate.qa6 q9e qqz zc6
  exact ⟨Ds, inferInstance, Ms, hg0s, hsimps, qqd.trans es, fun a b => (q5d a b).trans (hes _ _)⟩
 let qgb : Set V := A ∪ {u, v}
 let qk7 : Set V := B ∪ {u, v}
 let qfo : qgb := ⟨u, Or.inr (Or.inl rfl)⟩
 let qh1 : qgb := ⟨v, Or.inr (Or.inr rfl)⟩
 let qga : qk7 := ⟨u, Or.inr (Or.inl rfl)⟩
 let qiy : qk7 := ⟨v, Or.inr (Or.inr rfl)⟩
 have qt3 : qfo ≠ qh1 := fun h => huv (congrArg Subtype.val h)
 have qph : qga ≠ qiy := fun h => huv (congrArg Subtype.val h)
 have qc8 : ∀ {x : V}, x ∉ qgb → x ∈ B := fun {x} hx =>
  ⟨(qkr x).mpr ⟨fun h => hx (Or.inr (Or.inl h)),
   fun h => hx (Or.inr (Or.inr (Set.mem_singleton_iff.mpr h)))⟩,
  fun hxA => hx (Or.inl hxA)⟩
 obtain ⟨qb5, _, qh, qav, qas, qf8, qu4⟩ := qm4 A A Cb qlj.1 qnn xa_u xa_v xb_u xb_v
  (fun _ h => h.1) Set.Subset.rfl (fun _ h => h.1)
  (Set.disjoint_left.mpr fun _ hxA hxCb => (qrb hxCb).2 hxA)
  qn6 qgr.1 qgr.2 qxr qt2 q2l qrc q2m qrd qxo qre qxp qrf
  (fun p hp q hnqA hnqK => qk6 p hp q ⟨hnqK, hnqA⟩)
 obtain ⟨qb6, _, qi, qbr, qaw, qip, qqs⟩ := qm4 B Cb A qnn qlj.1 xb_u xb_v xa_u xa_v
  (fun _ h => h.1) qrb (fun _ h => h.1)
  (Set.disjoint_left.mpr fun _ hxB hxA => hxB.2 hxA)
  qgr qlj.2 (fun h => h.2 qn6) qt2 qxr qxo qre qxp qrf q2l qrc q2m qrd
  (fun p hp q hnqB hnqK hpq => qk6 q (by_contra fun hnqA => hnqB ⟨hnqK, hnqA⟩) p hp hpq.symm)
 obtain ⟨_, qe, qxw, qxx⟩ :=
  (qu4 qfo qh1).mp (Or.inr ((qz qt3).mpr (Or.inl ⟨rfl, rfl⟩)))
 obtain ⟨_, qq, qsr, qss⟩ :=
  (qqs qga qiy).mp (Or.inr ((qz qph).mpr (Or.inl ⟨rfl, rfl⟩)))
 obtain ⟨zc7, zt, ze, qjz, qm2, qfq, qdn, qd5, qbg, qfl⟩ :=
  qhg qh qi qe qq qav qas qbr qaw
 let Mb := qbc qh qi qe qq
 let fb : V → Mb.Vert := fun x =>
  if hx : x ∈ qgb then zt (qf8 ⟨x, hx⟩) else ze (qip ⟨x, Or.inl (qc8 hx)⟩)
 have qj1 : ∀ (x : V) (hx : x ∈ qgb), fb x = zt (qf8 ⟨x, hx⟩) := fun x hx => dif_pos hx
 have qj2 : ∀ (x : V) (hx : x ∈ qk7), fb x = ze (qip ⟨x, hx⟩) := by
  intro x hx; by_cases hx1 : x ∈ qgb
  ·
   have hxuv : x = u ∨ x = v := by
    rcases hx1 with hxA | (hxu | hxv)
    ·
     rcases hx with hxB | (hxu | hxv)
     exacts [(hxB.2 hxA).elim, Or.inl hxu, Or.inr (Set.mem_singleton_iff.mp hxv)]
    · exact Or.inl hxu
    · exact Or.inr (Set.mem_singleton_iff.mp hxv)
   rcases hxuv with hxu | hxv
   ·
    subst x; rw [qj1 u (Or.inr (Or.inl rfl))]; change zt (qf8 qfo) = ze (qip qga)
    rw [← qxw, ← qsr]; exact qjz
   ·
    subst x; rw [qj1 v (Or.inr (Or.inr (Set.mem_singleton v)))]; change zt (qf8 qh1) = ze (qip qiy)
    rw [← qxx, ← qss]; exact qm2
  · exact dif_neg hx1
 have qm6 : ∀ x y : V, x ∈ qgb → y ∉ qgb → fb x = fb y → False := by
  intro x y hx1 hy1 hxy
  rw [qj1 x hx1, qj2 y (Or.inl (qc8 hy1))] at hxy
  rcases (qfq _ _).mp hxy with ⟨_, h2⟩ | ⟨_, h2⟩
  · exact hy1 (Or.inr (Or.inl (congrArg Subtype.val (qip.injective (h2.trans qsr)))))
  · exact hy1 (Or.inr (Or.inr (Set.mem_singleton_iff.mpr (congrArg Subtype.val (qip.injective (h2.trans qss))))))
 have q5e : Function.Bijective fb := by
  constructor
  ·
   intro x y hxy
   by_cases hx1 : x ∈ qgb <;> by_cases hy1 : y ∈ qgb
   · rw [qj1 x hx1, qj1 y hy1] at hxy; exact congrArg Subtype.val (qf8.injective (zt.injective hxy))
   · exact (qm6 x y hx1 hy1 hxy).elim
   · exact (qm6 y x hy1 hx1 hxy.symm).elim
   ·
    rw [qj2 x (Or.inl (qc8 hx1)), qj2 y (Or.inl (qc8 hy1))] at hxy
    exact congrArg Subtype.val (qip.injective (ze.injective hxy))
  ·
   intro w; rcases qdn w with ⟨p, rfl⟩ | ⟨q, rfl⟩
   · obtain ⟨⟨x, hx⟩, rfl⟩ := qf8.surjective p; exact ⟨x, qj1 x hx⟩
   · obtain ⟨⟨x, hx⟩, rfl⟩ := qip.surjective q; exact ⟨x, qj2 x hx⟩
 let eb : V ≃ Mb.Vert := Equiv.ofBijective fb q5e
 have qrh : ∀ x y : V, x ∈ qgb → y ∉ qgb →
   ((G ⊔ zv u v).Adj x y ↔ Mb.graph.Adj (fb x) (fb y)) := by
  intro x y hx1 hy1
  have hyB : y ∈ B := qc8 hy1
  by_cases hxuv : x = u ∨ x = v
  ·
   have hx2 : x ∈ qk7 := hxuv.elim (fun h => Or.inr (Or.inl h))
    (fun h => Or.inr (Or.inr (Set.mem_singleton_iff.mpr h)))
   rw [qj2 x hx2, qj2 y (Or.inl hyB), qbg, ← qqs]
   change (G.Adj x y ∨ (zv u v).Adj x y) ↔
    (G.Adj x y ∨ (zv qga qiy).Adj ⟨x, hx2⟩ ⟨y, Or.inl hyB⟩)
   rw [qz huv, qz qph]
   simp [Subtype.ext_iff, qga, qiy]
  ·
   push Not at hxuv
   have hxA : x ∈ A := hx1.resolve_right (by simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hxuv)
   rw [qj1 x hx1, qj2 y (Or.inl hyB)]
   constructor
   ·
    rintro (hG | hE)
    · exact (qk6 x hxA y hyB hG).elim
    ·
     rcases (qz huv).mp hE with ⟨h1, _⟩ | ⟨h1, _⟩
     exacts [(hxuv.1 h1).elim, (hxuv.2 h1).elim]
   ·
    intro hM; exfalso
    refine qfl (qf8 ⟨x, hx1⟩) (qip ⟨y, Or.inl hyB⟩) ?_ ?_ ?_ ?_ hM
    · exact fun h => hxuv.1 (congrArg Subtype.val (qf8.injective (h.trans qxw)))
    · exact fun h => hxuv.2 (congrArg Subtype.val (qf8.injective (h.trans qxx)))
    · exact fun h => ((qkr y).mp hyB.1).1 (congrArg Subtype.val (qip.injective (h.trans qsr)))
    · exact fun h => ((qkr y).mp hyB.1).2 (congrArg Subtype.val (qip.injective (h.trans qss)))
 have q5f : ∀ x y : V, (G ⊔ zv u v).Adj x y ↔ Mb.graph.Adj (eb x) (eb y) := by
  intro x y
  change (G ⊔ zv u v).Adj x y ↔ Mb.graph.Adj (fb x) (fb y)
  by_cases hx1 : x ∈ qgb <;> by_cases hy1 : y ∈ qgb
  ·
   rw [qj1 x hx1, qj1 y hy1, qd5, ← qu4]
   change (G.Adj x y ∨ (zv u v).Adj x y) ↔
    (G.Adj x y ∨ (zv qfo qh1).Adj ⟨x, hx1⟩ ⟨y, hy1⟩)
   rw [qz huv, qz qt3]; simp [Subtype.ext_iff, qfo, qh1]
  · exact qrh x y hx1 hy1
  · rw [(G ⊔ zv u v).adj_comm, Mb.graph.adj_comm]; exact qrh y x hy1 hx1
  ·
   have hx2 : x ∈ qk7 := Or.inl (qc8 hx1)
   have hy2 : y ∈ qk7 := Or.inl (qc8 hy1)
   rw [qj2 x hx2, qj2 y hy2, qbg, ← qqs]
   change (G.Adj x y ∨ (zv u v).Adj x y) ↔
    (G.Adj x y ∨ (zv qga qiy).Adj ⟨x, hx2⟩ ⟨y, hy2⟩)
   rw [qz huv, qz qph]; simp [Subtype.ext_iff, qga, qiy]
 have hVb : 3 ≤ Mb.V := by rw [DartMap.V, qd, ← Fintype.card_congr eb]; omega
 obtain ⟨Ds, _, Ms, q9f, q5g, es, hes⟩ := Triangulate.qa6 Mb zc7 hVb
 let qh2 : V ≃ Ms.Vert := eb.trans es
 have qt4 : ∀ x y : V, (G ⊔ zv u v).Adj x y ↔ Ms.graph.Adj (qh2 x) (qh2 y) :=
  fun x y => (q5f x y).trans (hes _ _)
 by_cases q0v : G.Adj u v
 ·
  refine ⟨Ds, inferInstance, Ms, q9f, qh2, fun x y => ?_⟩
  rw [← qt4]; refine ⟨Or.inl, fun h => ?_⟩
  rcases h with hG | hE
  · exact hG
  · rcases (qz huv).mp hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [q0v, q0v.symm]
 ·
  obtain ⟨_, d_uv, q2o, q2p⟩ :=
   (qt4 u v).mp (Or.inr ((qz huv).mpr (Or.inl ⟨rfl, rfl⟩)))
  have hVs : 3 ≤ Ms.V := by rw [DartMap.V, qd, ← Fintype.card_congr qh2]; omega
  have q2q : ∀ x y : V, G.Adj x y ↔
    (G ⊔ zv u v).Adj x y ∧ ¬ ((x = u ∧ y = v) ∨ (x = v ∧ y = u)) := by
   intro x y
   change G.Adj x y ↔ (G.Adj x y ∨ (zv u v).Adj x y) ∧ _
   rw [qz huv]
   exact ⟨fun hG => ⟨Or.inl hG, by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); exacts [q0v hG, q0v hG.symm]⟩,
      fun ⟨h, hnot⟩ => h.resolve_right hnot⟩
  have q0w : G ≃g (Ms.graph \ zv (Ms.src d_uv) (Ms.dst d_uv)) :=
   ⟨qh2, fun {x y} => by
    rw [SimpleGraph.sdiff_adj, ← qt4, q2o, q2p,
     qz (qh2.injective.ne huv),
     qh2.injective.eq_iff, qh2.injective.eq_iff, qh2.injective.eq_iff, qh2.injective.eq_iff]
    exact (q2q x y).symm⟩
  obtain ⟨zc8, _, ι_f, _, qxy⟩ :=
   Ms.qfi d_uv q9f q5g hVs (q0w.connected_iff.mp qxs)
  refine ⟨_, inferInstance, Ms.qw d_uv, zc8, qh2.trans ι_f.symm, fun x y => ?_⟩
  change G.Adj x y ↔ (Ms.qw d_uv).graph.Adj (ι_f.symm (qh2 x)) (ι_f.symm (qh2 y))
  rw [qxy, ι_f.apply_symm_apply, ι_f.apply_symm_apply, ← qt4, q2o, q2p,
   ne_eq, Sym2.eq_iff, qh2.injective.eq_iff, qh2.injective.eq_iff,
   qh2.injective.eq_iff, qh2.injective.eq_iff]
  exact q2q x y
end
end Wagner
namespace Wagner
noncomputable section
open scoped Classical
open SimpleGraph OMA.S_wp_apex_graph FaryProof FaryProof.PermCycles FaryProof.DartMap
def zd {V : Type} (x y : V) (hxy : x ≠ y) (v : V) : { u : V // u ≠ y } :=
 if hv : v = y then ⟨x, hxy⟩ else ⟨v, hv⟩
def qa9 {V : Type} (G : SimpleGraph V) (x y : V) (hadj : G.Adj x y) :
  SimpleGraph { u : V // u ≠ y } where
 Adj a b := a ≠ b ∧ ∃ u w : V, zd x y hadj.ne u = a ∧ zd x y hadj.ne w = b ∧ G.Adj u w
 symm := ⟨fun _ _ ⟨hne, u, w, hu, hw, h⟩ => ⟨hne.symm, w, u, hw, hu, h.symm⟩⟩
 loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩
lemma qh3 {V : Type} (G : SimpleGraph V) (x y : V) (hadj : G.Adj x y) :
  IsMinor (qa9 G x y hadj) G := by
 let π := zd x y hadj.ne
 let B : { u : V // u ≠ y } → Set V := fun a => { v : V | π v = a }
 have qj3 : ∀ a : { u : V // u ≠ y }, π a.1 = a := fun a => by
  dsimp [π, zd]; rw [dif_neg a.2]
 have zfd : π y = ⟨x, hadj.ne⟩ := by dsimp [π, zd]; rw [dif_pos rfl]
 refine ⟨B, fun a => ⟨a.1, qj3 a⟩, ?_, ?_, ?_⟩
 ·
  intro a b hab
  rw [Set.disjoint_left]
  intro v hva hvb
  exact hab (hva.symm.trans hvb)
 ·
  intro a
  have : Nonempty (B a) := ⟨⟨a.1, qj3 a⟩⟩
  refine ⟨fun p q => ?_⟩
  have hp : p.1 = a.1 ∨ (a = ⟨x, hadj.ne⟩ ∧ p.1 = y) := by
   have hm : π p.1 = a := p.2
   dsimp [π, zd] at hm
   by_cases hpy : p.1 = y
   · rw [dif_pos hpy] at hm; exact Or.inr ⟨hm.symm, hpy⟩
   · rw [dif_neg hpy] at hm; exact Or.inl (congrArg Subtype.val hm)
  have hq : q.1 = a.1 ∨ (a = ⟨x, hadj.ne⟩ ∧ q.1 = y) := by
   have hm : π q.1 = a := q.2
   dsimp [π, zd] at hm
   by_cases hqy : q.1 = y
   · rw [dif_pos hqy] at hm; exact Or.inr ⟨hm.symm, hqy⟩
   · rw [dif_neg hqy] at hm; exact Or.inl (congrArg Subtype.val hm)
  have qxz : ∀ r : B a, r.1 = a.1 ∨ (a = ⟨x, hadj.ne⟩ ∧ r.1 = y) →
    (G.induce (B a)).Reachable ⟨a.1, qj3 a⟩ r := by
   intro r hr
   rcases hr with hra | ⟨qwo, hry⟩
   · have : r = ⟨a.1, qj3 a⟩ := Subtype.ext hra; rw [this]
   ·
    have q5h : (G.induce (B a)).Adj ⟨a.1, qj3 a⟩ r := by
     change G.Adj a.1 r.1
     rw [congrArg Subtype.val qwo, hry]; exact hadj
    exact q5h.reachable
  exact (qxz p hp).symm.trans (qxz q hq)
 ·
  rintro a b ⟨_, u, w, hu, hw, huw⟩
  exact ⟨u, hu, w, hw, huw⟩
private def qfm {V : Type} [Fintype V] (G : SimpleGraph V)
  (x y z : V) (C : Finset V) : Prop :=
 G.Adj x y ∧ z ≠ x ∧ z ≠ y ∧
 C.Nonempty ∧
 (∀ u ∈ C, u ≠ x ∧ u ≠ y ∧ u ≠ z) ∧
 (G.induce (C : Set V)).Connected ∧
 (∀ u ∈ C, ∀ w, w ∉ C → w ≠ x → w ≠ y → w ≠ z → ¬ G.Adj u w) ∧
 ∃ d : V, d ∉ C ∧ d ≠ x ∧ d ≠ y ∧ d ≠ z
theorem qek {V : Type} [Fintype V] (G : SimpleGraph V)
  (hV5 : 5 ≤ Fintype.card V) (h3conn : IsKVertexConnected G 3) :
  ∃ (x y : V) (hadj : G.Adj x y), IsKVertexConnected (qa9 G x y hadj) 3 := by
 by_contra qx0
 push Not at qx0
 have qir : ∀ (x y : V), G.Adj x y →
   ∃ z : V, z ≠ x ∧ z ≠ y ∧ ∃ C : Finset V, qfm G x y z C := by
  intro x y hxy
  have q5i : Fintype.card { u : V // u ≠ y } = Fintype.card V - 1 := by
   have hc := Finset.card_erase_of_mem (Finset.mem_univ y)
   rw [Finset.card_univ] at hc
   have hf : Fintype.card { u : V // u ≠ y } = (Finset.univ.erase y).card := by
    rw [Fintype.card_subtype]
    congr 1; ext u; simp [and_comm]
   omega
  let H := qa9 G x y hxy
  let π := zd x y hxy.ne
  let x' : { u : V // u ≠ y } := ⟨x, hxy.ne⟩
  have hn3 := qx0 x y hxy
  have q9g : ∃ X' : Finset { u : V // u ≠ y }, X'.card < 3 ∧
    ¬ (H.induce ((X' : Set { u : V // u ≠ y })ᶜ)).Connected := by
   by_contra hall; push Not at hall
   exact hn3 ⟨by omega, hall⟩
  obtain ⟨X', hX'lt, hnconn'⟩ := q9g
  have qx1 : x' ∈ X' := by
   by_contra qst
   let X : Finset V := X'.image Subtype.val
   have q5j : X.card < 3 := by
    rw [Finset.card_image_of_injective _ Subtype.val_injective]; exact hX'lt
   have hxX : x ∉ X := by
    simp only [X, Finset.mem_image]
    rintro ⟨u, hu, hux⟩
    have hux' : u = x' := Subtype.ext hux
    exact qst (hux' ▸ hu)
   have hyX : y ∉ X := by
    simp only [X, Finset.mem_image]
    rintro ⟨u, _, huy⟩; exact u.2 huy
   have hcG := h3conn.2 X q5j
   apply hnconn'
   have qh4 : ∀ v : V, v ∉ X → π v ∉ X' := by
    intro v hv hπ
    dsimp [π, zd] at hπ
    split_ifs at hπ with hvy
    · exact qst hπ
    · exact hv (Finset.mem_image.mpr ⟨⟨v, hvy⟩, hπ, rfl⟩)
   let SX' : Set { u : V // u ≠ y } := (X' : Set { u : V // u ≠ y })ᶜ
   have : Nonempty SX' := ⟨⟨x', qst⟩⟩
   refine ⟨fun a b => ?_⟩
   have haX : a.1.1 ∉ X := fun h => a.2 (by
    rcases Finset.mem_image.mp h with ⟨u, hu, qfh⟩
    exact Subtype.ext qfh ▸ hu)
   have hbX : b.1.1 ∉ X := fun h => b.2 (by
    rcases Finset.mem_image.mp h with ⟨u, hu, qfh⟩
    exact Subtype.ext qfh ▸ hu)
   obtain ⟨wk⟩ := hcG.preconnected ⟨a.1.1, haX⟩ ⟨b.1.1, hbX⟩
   have zc9 : ∀ {p q : ↑((X : Set V)ᶜ)}, (G.induce ((X : Set V)ᶜ)).Walk p q →
     (H.induce SX').Reachable
      ⟨π p.1, qh4 p.1 p.2⟩ ⟨π q.1, qh4 q.1 q.2⟩ := by
    intro p q wk'
    induction wk' with
    | @nil _ => exact .rfl
    | @cons p w _ hpw _ ihw =>
     by_cases heq : π p.1 = π w.1
     ·
      have hsub : (⟨π p.1, qh4 p.1 p.2⟩ : SX') = ⟨π w.1, qh4 w.1 w.2⟩ :=
       Subtype.ext heq
      rw [hsub]; exact ihw
     ·
      have q5k : (H.induce SX').Adj ⟨π p.1, qh4 p.1 p.2⟩ ⟨π w.1, qh4 w.1 w.2⟩ :=
       ⟨heq, p.1, w.1, rfl, rfl, hpw⟩
      exact q5k.reachable.trans ihw
   have hr := zc9 wk
   have zda : (⟨π a.1.1, qh4 a.1.1 haX⟩ : SX') = a := by
    apply Subtype.ext; dsimp [π, zd]; rw [dif_neg a.1.2]
   have zdb : (⟨π b.1.1, qh4 b.1.1 hbX⟩ : SX') = b := by
    apply Subtype.ext; dsimp [π, zd]; rw [dif_neg b.1.2]
   rwa [zda, zdb] at hr
  have q9h : ∃ z' ∈ X', z' ≠ x' := by
   by_contra hall; push Not at hall
   have q9i : X' = {x'} := by
    ext u; simp only [Finset.mem_singleton]
    exact ⟨hall u, fun h => h ▸ qx1⟩
   subst q9i
   have hc2 := h3conn.2 {x, y} (by
    have := Finset.card_le_two (a := x) (b := y); omega)
   apply hnconn'
   let iso : G.induce ((↑({x, y} : Finset V) : Set V)ᶜ) ≃g
     H.induce ((↑({x'} : Finset { u : V // u ≠ y }) : Set _)ᶜ) :=
    {
     toFun := fun u => ⟨⟨u.1, fun h => u.2 (by simp [h])⟩, by
      simp only [Finset.coe_singleton, Set.mem_compl_iff, Set.mem_singleton_iff]
      intro h
      have hux : u.1 = x := congrArg Subtype.val h
      exact u.2 (by simp [hux])⟩
     invFun := fun v => ⟨v.1.1, by
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_compl_iff,
       Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      refine ⟨fun h => ?_, v.1.2⟩
      have hvx' : v.1 = x' := Subtype.ext h
      exact v.2 (by simp [hvx'])⟩
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl
     map_rel_iff' := fun {a b} => by
      change H.Adj ⟨a.1, _⟩ ⟨b.1, _⟩ ↔ G.Adj a.1 b.1
      constructor
      ·
       rintro ⟨_, u, w, hu, hw, huw⟩
       have hau : u = a.1 := by
        dsimp [zd] at hu
        split_ifs at hu with huy
        ·
         exfalso
         have hax : x = a.1 := congrArg Subtype.val hu
         exact a.2 (by simp [← hax])
        · exact congrArg Subtype.val hu
       have hbw : w = b.1 := by
        dsimp [zd] at hw
        split_ifs at hw with hwy
        ·
         exfalso
         have hbx : x = b.1 := congrArg Subtype.val hw
         exact b.2 (by simp [← hbx])
        · exact congrArg Subtype.val hw
       rwa [hau, hbw] at huw
      ·
       intro hab
       refine ⟨fun h => (show G.Adj a.1 b.1 from hab).ne (Subtype.mk.inj h), a.1, b.1, ?_, ?_, hab⟩
       · dsimp [zd]; rw [dif_neg (fun h => a.2 (by simp [h]))]
       · dsimp [zd]; rw [dif_neg (fun h => b.2 (by simp [h]))] }
   exact iso.connected_iff.mp hc2
  obtain ⟨z', hz'X', hz'ne⟩ := q9h
  have q0x : X' = {x', z'} := by
   have hsub : ({x', z'} : Finset _) ⊆ X' := by
    intro u hu; rcases Finset.mem_insert.mp hu with rfl | hu
    · exact qx1
    · exact Finset.mem_singleton.mp hu ▸ hz'X'
   have hc2 : ({x', z'} : Finset _).card = 2 := by
    rw [Finset.card_insert_of_notMem (by simp [hz'ne.symm]), Finset.card_singleton]
   exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  let z := z'.1
  have hzx : z ≠ x := fun h => hz'ne (Subtype.ext h)
  have hzy : z ≠ y := z'.2
  let U3 : Set V := ({x, y, z} : Set V)ᶜ
  have qh5 : ∀ v : V, v ∈ U3 ↔ v ≠ x ∧ v ≠ y ∧ v ≠ z := fun v => by
   simp [U3, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  have qx2 : ¬ (G.induce U3).Connected := by
   intro hc3
   apply hnconn'
   rw [q0x]
   let iso : G.induce U3 ≃g H.induce ((↑({x', z'} : Finset _) : Set _)ᶜ) :=
    {
     toFun := fun u => ⟨⟨u.1, ((qh5 u.1).mp u.2).2.1⟩, by
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_compl_iff,
       Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨fun h => ((qh5 u.1).mp u.2).1 (congrArg Subtype.val h),
         fun h => ((qh5 u.1).mp u.2).2.2 (congrArg Subtype.val h)⟩⟩
     invFun := fun v => ⟨v.1.1, (qh5 v.1.1).mpr
      ⟨fun h => v.2 (by have hvx' : v.1 = x' := Subtype.ext h; simp [hvx']),
      v.1.2,
      fun h => v.2 (by have hvz' : v.1 = z' := Subtype.ext h; simp [hvz'])⟩⟩
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl
     map_rel_iff' := fun {a b} => by
      change H.Adj ⟨a.1, _⟩ ⟨b.1, _⟩ ↔ G.Adj a.1 b.1
      constructor
      ·
       rintro ⟨_, u, w, hu, hw, huw⟩
       have hau : u = a.1 := by
        dsimp [zd] at hu
        split_ifs at hu with huy
        · exact (((qh5 a.1).mp a.2).1 (congrArg Subtype.val hu).symm).elim
        · exact congrArg Subtype.val hu
       have hbw : w = b.1 := by
        dsimp [zd] at hw
        split_ifs at hw with hwy
        · exact (((qh5 b.1).mp b.2).1 (congrArg Subtype.val hw).symm).elim
        · exact congrArg Subtype.val hw
       rwa [hau, hbw] at huw
      ·
       intro hab
       refine ⟨fun h => (show G.Adj a.1 b.1 from hab).ne (Subtype.mk.inj h), a.1, b.1, ?_, ?_, hab⟩
       · dsimp [zd]; rw [dif_neg ((qh5 a.1).mp a.2).2.1]
       · dsimp [zd]; rw [dif_neg ((qh5 b.1).mp b.2).2.1] }
   exact iso.connected_iff.mp hc3
  have q9j : Nonempty U3 := by
   have hex : ∃ u : V, u ∉ ({x, y, z} : Finset V) := by
    by_contra hall; push Not at hall
    have hle3 : Fintype.card V ≤ 3 := by
     have hsub : (Finset.univ : Finset V) ⊆ {x, y, z} := fun u _ => hall u
     have hc3 : ({x, y, z} : Finset V).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
     exact (Finset.card_le_card hsub).trans hc3
    omega
   obtain ⟨u, hu⟩ := hex
   exact ⟨⟨u, by simpa [U3] using hu⟩⟩
  obtain ⟨qnp⟩ := q9j
  let C : Finset V := Finset.univ.filter fun u : V =>
   ∃ hu : u ∈ U3, (G.induce U3).Reachable qnp ⟨u, hu⟩
  have qhc : qnp.1 ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, qnp.2, .rfl⟩
  have zdc : ∃ d : U3, d.1 ∉ C := by
   by_contra hall; push Not at hall
   apply qx2
   have : Nonempty U3 := ⟨qnp⟩
   refine ⟨fun a b => ?_⟩
   obtain ⟨_, _, hra⟩ := Finset.mem_filter.mp (hall a)
   obtain ⟨_, _, hrb⟩ := Finset.mem_filter.mp (hall b)
   exact hra.symm.trans hrb
  obtain ⟨qk, qsu⟩ := zdc
  refine ⟨z, hzx, hzy, C, hxy, hzx, hzy, ⟨qnp.1, qhc⟩, ?_, ?_, ?_,
   ⟨qk.1, qsu, (qh5 qk.1).mp qk.2⟩⟩
  ·
   intro u hu
   obtain ⟨_, huU, _⟩ := Finset.mem_filter.mp hu
   exact (qh5 u).mp huU
  ·
   have : Nonempty (C : Set V) := ⟨⟨qnp.1, qhc⟩⟩
   have hr : ∀ p : (C : Set V), (G.induce (C : Set V)).Reachable ⟨qnp.1, qhc⟩ p := by
    intro p
    obtain ⟨_, hpU, ⟨wk⟩⟩ := Finset.mem_filter.mp p.2
    have zdd : ∀ {a b : U3}, (G.induce U3).Walk a b →
      ∀ (ha : a.1 ∈ C) (hb : b.1 ∈ C), (G.induce (C : Set V)).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
     intro a b wk'
     induction wk' with
     | @nil _ => intro _ _; exact .rfl
     | @cons a b _ hab _ ihw =>
      intro haC hbC
      obtain ⟨_, _, hra⟩ := Finset.mem_filter.mp haC
      have qri : b.1 ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2,
       hra.trans (SimpleGraph.Adj.reachable hab)⟩
      exact (SimpleGraph.Adj.reachable
       (show (G.induce (C : Set V)).Adj ⟨a.1, haC⟩ ⟨b.1, qri⟩ from hab)).trans
       (ihw qri hbC)
    exact zdd wk qhc p.2
   exact ⟨fun a b => (hr a).symm.trans (hr b)⟩
  ·
   intro u hu w hnw hwx hwy hwz huw
   obtain ⟨_, huU, hru⟩ := Finset.mem_filter.mp hu
   have hwU : w ∈ U3 := (qh5 w).mpr ⟨hwx, hwy, hwz⟩
   exact hnw (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwU,
    hru.trans (SimpleGraph.Adj.reachable (show (G.induce U3).Adj ⟨u, huU⟩ ⟨w, hwU⟩ from huw))⟩)
 have qsv : ∃ m : ℕ, ∃ x y z : V, ∃ C : Finset V, C.card = m ∧ qfm G x y z C := by
  have hc0 := h3conn.2 ∅ (by simp)
  have q0y : ∃ u v : V, u ≠ v := by
   obtain ⟨u⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
   have q40 : ∃ v : V, v ≠ u := by
    by_contra hall; push Not at hall
    have : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.mpr (fun a b => (hall a).trans (hall b).symm)
    omega
   obtain ⟨v, hv⟩ := q40
   exact ⟨u, v, hv.symm⟩
  obtain ⟨u, v, huv⟩ := q0y
  obtain ⟨wk⟩ := hc0.preconnected ⟨u, by simp⟩ ⟨v, by simp⟩
  cases wk with
  | nil => exact (huv rfl).elim
  | @cons _ w _ hadj _ =>
   obtain ⟨z, _, _, C, hsep⟩ := qir u w.1 hadj
   exact ⟨C.card, u, w.1, z, C, rfl, hsep⟩
 let m := Nat.find qsv
 obtain ⟨x, y, z, C, q71, hxy, hzx, hzy, zde, qpi, zdf, q2r, qk, qx3, q9k, q9l, zeq⟩ :=
  Nat.find_spec qsv
 have hmin : ∀ x' y' z' (C' : Finset V), qfm G x' y' z' C' → m ≤ C'.card :=
  fun x' y' z' C' h => Nat.find_min' qsv ⟨x', y', z', C', rfl, h⟩
 have q9m : ∃ v ∈ C, G.Adj z v := by
  by_contra q2s; push Not at q2s
  obtain ⟨qnp, qhc⟩ := zde
  have hc2 := h3conn.2 {x, y} (by have := Finset.card_le_two (a := x) (b := y); omega)
  have q5l : qnp ∈ ((↑({x, y} : Finset V) : Set V)ᶜ) := by
   simp [(qpi qnp qhc).1, (qpi qnp qhc).2.1]
  have q5m : qk ∈ ((↑({x, y} : Finset V) : Set V)ᶜ) := by simp [q9k, q9l]
  obtain ⟨wk⟩ := hc2.preconnected ⟨qnp, q5l⟩ ⟨qk, q5m⟩
  have zdg : ∀ {p q : ↑((↑({x, y} : Finset V) : Set V)ᶜ)},
    (G.induce ((↑({x, y} : Finset V) : Set V)ᶜ)).Walk p q → p.1 ∈ C → q.1 ∈ C := by
   intro p q wk'
   induction wk' with
   | @nil _ => exact id
   | @cons p q' _ hpq _ ihw =>
    intro hpC
    by_cases hqC : q'.1 ∈ C
    · exact ihw hqC
    ·
     exfalso
     by_cases hqz : q'.1 = z
     ·
      have hpz : G.Adj p.1 z := hqz ▸ (show G.Adj p.1 q'.1 from hpq)
      exact q2s p.1 hpC hpz.symm
     ·
      have hqx : q'.1 ≠ x := by
       intro h; exact q'.2 (by simp [h])
      have hqy : q'.1 ≠ y := by
       intro h; exact q'.2 (by simp [h])
      exact q2r p.1 hpC q'.1 hqC hqx hqy hqz hpq
  exact qx3 (zdg wk qhc)
 obtain ⟨v, hvC, hzv⟩ := q9m
 obtain ⟨w, hwz, hwv, qp1, _, _, _, ⟨qvg, qx4⟩, qn8, qvc, qj4,
  qnt, qk9, q2t, q2u, q2v⟩ := qir z v hzv
 let qhh : Set V := { u : V | u ∉ C ∧ u ≠ z ∧ u ≠ w }
 have qx5 : ∀ u ∈ qhh, u ≠ z ∧ u ≠ v ∧ u ≠ w := fun u ⟨hnotC, huz, huw⟩ =>
  ⟨huz, fun huv => hnotC (huv ▸ hvC), huw⟩
 have q9n : ∃ qnq : V, (qnq = x ∨ qnq = y) ∧ qnq ≠ w := by
  by_cases hxw : x = w
  · exact ⟨y, Or.inr rfl, fun hyw => hxy.ne (hxw.trans hyw.symm)⟩
  · exact ⟨x, Or.inl rfl, hxw⟩
 obtain ⟨qnq, qpj, q2w⟩ := q9n
 have qg2 : qnq ∈ qhh := by
  rcases qpj with rfl | rfl
  · exact ⟨fun h => (qpi qnq h).1 rfl, hzx.symm, q2w⟩
  · exact ⟨fun h => (qpi qnq h).2.1 rfl, hzy.symm, q2w⟩
 have qm7 : ∀ u : V, (u = x ∨ u = y) → (huS : u ∈ qhh) →
   (G.induce qhh).Reachable ⟨u, huS⟩ ⟨qnq, qg2⟩ := by
  intro u zdh huS
  by_cases huy0 : u = qnq
  · have : (⟨u, huS⟩ : qhh) = ⟨qnq, qg2⟩ := Subtype.ext huy0; rw [this]
  ·
   have q0z : G.Adj u qnq := by
    rcases zdh with rfl | rfl <;> rcases qpj with rfl | rfl
    · exact (huy0 rfl).elim
    · exact hxy
    · exact hxy.symm
    · exact (huy0 rfl).elim
   exact SimpleGraph.Adj.reachable (show (G.induce qhh).Adj ⟨u, huS⟩ ⟨qnq, qg2⟩ from q0z)
 have qlm : ∀ u : qhh, (G.induce qhh).Reachable u ⟨qnq, qg2⟩ := by
  intro u
  by_cases huxy : u.1 = x ∨ u.1 = y
  · exact qm7 u.1 huxy u.2
  ·
   have zdi := h3conn.2 {z, w} (by have := Finset.card_le_two (a := z) (b := w); omega)
   have zdj : u.1 ∈ ((↑({z, w} : Finset V) : Set V)ᶜ) := by
    simp [u.2.2.1, u.2.2.2]
   have q9o : qnq ∈ ((↑({z, w} : Finset V) : Set V)ᶜ) := by
    simp [qg2.2.1, qg2.2.2]
   obtain ⟨wk⟩ := zdi.preconnected ⟨u.1, zdj⟩ ⟨qnq, q9o⟩
   have q9p : ∀ {p q : ↑((↑({z, w} : Finset V) : Set V)ᶜ)},
     (G.induce ((↑({z, w} : Finset V) : Set V)ᶜ)).Walk p q →
     p.1 ∉ C → (q.1 = x ∨ q.1 = y) →
     ∀ (hpS : p.1 ∈ qhh), (G.induce qhh).Reachable ⟨p.1, hpS⟩ ⟨qnq, qg2⟩ := by
    intro p q wk'
    induction wk' with
    | @nil r => intro _ hrxy hrS; exact qm7 r.1 hrxy hrS
    | @cons p r _ hpr _ ihw =>
     intro hpnotC hqxy hpS
     by_cases pxy : p.1 = x ∨ p.1 = y
     · exact qm7 p.1 pxy hpS
     ·
      push Not at pxy
      have hrzw : r.1 ≠ z ∧ r.1 ≠ w := by
       simpa [Finset.mem_insert, Finset.mem_singleton, not_or] using r.2
      have q2x : r.1 ∉ C := fun hrC =>
       q2r r.1 hrC p.1 hpnotC pxy.1 pxy.2 hpS.2.1 hpr.symm
      have hrS : r.1 ∈ qhh := ⟨q2x, hrzw.1, hrzw.2⟩
      exact (SimpleGraph.Adj.reachable
       (show (G.induce qhh).Adj ⟨p.1, hpS⟩ ⟨r.1, hrS⟩ from hpr)).trans
       (ihw q2x hqxy hrS)
   exact q9p wk u.2.1 qpj u.2
 have qpk : (∀ u ∈ qhh, u ∈ qp1) ∨ (∀ u ∈ qhh, u ∉ qp1) := by
  by_cases q2y : qnq ∈ qp1
  ·
   left
   intro u huS
   obtain ⟨wk⟩ := (qlm ⟨u, huS⟩).symm
   have q5n : ∀ {p q : qhh}, (G.induce qhh).Walk p q → p.1 ∈ qp1 → q.1 ∈ qp1 := by
    intro p q wk'
    induction wk' with
    | @nil _ => exact id
    | @cons p r _ hpr _ ihw =>
     intro hp1
     by_cases hr1 : r.1 ∈ qp1
     · exact ihw hr1
     ·
      obtain ⟨hrz, hrv, hrw⟩ := qx5 r.1 r.2
      exact (qj4 p.1 hp1 r.1 hr1 hrz hrv hrw hpr).elim
   exact q5n wk q2y
  ·
   right
   intro u huS hu1
   obtain ⟨wk⟩ := qlm ⟨u, huS⟩
   have q5n : ∀ {p q : qhh}, (G.induce qhh).Walk p q → p.1 ∈ qp1 → q.1 ∈ qp1 := by
    intro p q wk'
    induction wk' with
    | @nil _ => exact id
    | @cons p r _ hpr _ ihw =>
     intro hp1
     by_cases hr1 : r.1 ∈ qp1
     · exact ihw hr1
     ·
      obtain ⟨hrz, hrv, hrw⟩ := qx5 r.1 r.2
      exact (qj4 p.1 hp1 r.1 hr1 hrz hrv hrw hpr).elim
   exact q2y (q5n wk hu1)
 rcases qpk with qx6 | qg3
 ·
  let U' : Set V := ({z, v, w} : Set V)ᶜ
  have qrj : ∀ u : V, u ∈ U' ↔ u ≠ z ∧ u ≠ v ∧ u ≠ w := fun u => by
   simp [U', Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  have qx7 : qnt ∈ U' := (qrj qnt).mpr ⟨q2t, q2u, q2v⟩
  let qt5 : Finset V := Finset.univ.filter fun u : V =>
   ∃ hu : u ∈ U', (G.induce U').Reachable ⟨qnt, qx7⟩ ⟨u, hu⟩
  have qj5 : qnt ∈ qt5 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, qx7, .rfl⟩
  have qh6 : ∀ u ∈ qt5, u ∉ qp1 := by
   intro u hu hu1
   obtain ⟨_, huU', ⟨wk⟩⟩ := Finset.mem_filter.mp hu
   have zdk : ∀ {p q : U'}, (G.induce U').Walk p q → q.1 ∈ qp1 → p.1 ∈ qp1 := by
    intro p q wk'
    induction wk' with
    | @nil _ => exact id
    | @cons p r _ hpr _ ihw =>
     intro hq1
     have hr1 : r.1 ∈ qp1 := ihw hq1
     by_cases hp1 : p.1 ∈ qp1
     · exact hp1
     ·
      obtain ⟨hpz, hpv, hpw'⟩ := (qrj p.1).mp p.2
      exact (qj4 r.1 hr1 p.1 hp1 hpz hpv hpw' hpr.symm).elim
   exact qk9 (zdk wk hu1)
  have qsw : qt5 ⊆ C.erase v := by
   intro u hu
   obtain ⟨_, huU', _⟩ := Finset.mem_filter.mp hu
   obtain ⟨huz, huv, huw⟩ := (qrj u).mp huU'
   refine Finset.mem_erase.mpr ⟨huv, ?_⟩
   by_contra qx8
   exact qh6 u hu (qx6 u ⟨qx8, huz, huw⟩)
  have q5o : qfm G z v w qt5 := by
   refine ⟨hzv, hwz, hwv, ⟨qnt, qj5⟩,
    fun u hu => (qrj u).mp (Finset.mem_filter.mp hu).2.1, ?_, ?_,
    ⟨qnq, fun hy02 => qh6 qnq hy02 (qx6 qnq qg2), qx5 qnq qg2⟩⟩
   ·
    have : Nonempty (qt5 : Set V) := ⟨⟨qnt, qj5⟩⟩
    have hr : ∀ p : (qt5 : Set V), (G.induce (qt5 : Set V)).Reachable ⟨qnt, qj5⟩ p := by
     intro p
     obtain ⟨_, _, ⟨wk⟩⟩ := Finset.mem_filter.mp p.2
     have zdl : ∀ {a b : U'}, (G.induce U').Walk a b →
       ∀ (ha : a.1 ∈ qt5) (hb : b.1 ∈ qt5), (G.induce (qt5 : Set V)).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
      intro a b wk'
      induction wk' with
      | @nil _ => intro _ _; exact .rfl
      | @cons a b _ hab _ ihw =>
       intro ha2 hb2
       obtain ⟨_, _, hra⟩ := Finset.mem_filter.mp ha2
       have qri : b.1 ∈ qt5 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2,
        hra.trans (SimpleGraph.Adj.reachable hab)⟩
       exact (SimpleGraph.Adj.reachable
        (show (G.induce (qt5 : Set V)).Adj ⟨a.1, ha2⟩ ⟨b.1, qri⟩ from hab)).trans
        (ihw qri hb2)
     exact zdl wk qj5 p.2
    exact ⟨fun a b => (hr a).symm.trans (hr b)⟩
   ·
    intro u hu r hnr hrz hrv hrw hur
    obtain ⟨_, huU', hru⟩ := Finset.mem_filter.mp hu
    have hrU' : r ∈ U' := (qrj r).mpr ⟨hrz, hrv, hrw⟩
    exact hnr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrU',
     hru.trans (SimpleGraph.Adj.reachable (show (G.induce U').Adj ⟨u, huU'⟩ ⟨r, hrU'⟩ from hur))⟩)
  have zdm := hmin z v w qt5 q5o
  have q00 : qt5.card < m := by
   have h1 := Finset.card_le_card qsw
   have h2 := Finset.card_erase_lt_of_mem hvC
   omega
  omega
 ·
  have qsx : qp1 ⊆ C.erase v := by
   intro u hu1
   obtain ⟨huz, huv, huw⟩ := qn8 u hu1
   refine Finset.mem_erase.mpr ⟨huv, ?_⟩
   by_contra qx8
   exact qg3 u ⟨qx8, huz, huw⟩ hu1
  have q5p : qfm G z v w qp1 :=
   ⟨hzv, hwz, hwv, ⟨qvg, qx4⟩, qn8, qvc, qj4,
   ⟨qnt, qk9, q2t, q2u, q2v⟩⟩
  have zdm := hmin z v w qp1 q5p
  have q00 : qp1.card < m := by
   have h1 := Finset.card_le_card qsx
   have h2 := Finset.card_erase_lt_of_mem hvC
   omega
  omega
end
end Wagner
namespace FaryProof
namespace DartMap
noncomputable section
open scoped Classical
open PermCycles
lemma qag {D : Type} [Fintype D] (M : DartMap D)
  (qe qq : D) (hg0 : M.qj) (hne : qe ≠ qq) (qho : M.face qe = M.face qq) :
  (M.qg qe qq).qj ∧
  ∃ (ιV : M.Vert ≃ (M.qg qe qq).Vert),
   (∀ x : D, ιV (M.src x) = (M.qg qe qq).src (some (some x))) ∧
   (M.qg qe qq).src (some none) = ιV (M.src qe) ∧
   (M.qg qe qq).src none = ιV (M.src qq) ∧
   (M.qg qe qq).dst (some none) = ιV (M.src qq) ∧
   (M.qg qe qq).dst none = ιV (M.src qe) ∧
   (∀ x : D, (M.qg qe qq).φ (some (some x)) =
    if M.φ x = qe then some none else if M.φ x = qq then none else some (some (M.φ x))) ∧
   (∀ x y : D, M.face x ≠ M.face qe →
    ((M.qg qe qq).face (some (some x)) = (M.qg qe qq).face (some (some y)) ↔
     M.face x = M.face y)) := by
 let M' := M.qg qe qq
 have qfv : ∀ a b : D, M'.σ.SameCycle (some (some a)) (some (some b)) ↔ M.σ.SameCycle a b := by
  intro a b
  change (qc (qc M.σ qe) (some qq)).SameCycle (some (some a)) (some (some b)) ↔ _
  rw [qn, qn]
 have qhf : M'.src none = M'.src (some (some qq)) :=
  (qa _ _ _).mpr (q1 _ (some qq))
 have qb8 : M'.src (some none) = M'.src (some (some qe)) := by
  apply (qa _ _ _).mpr
  change (qc (qc M.σ qe) (some qq)).SameCycle (some none) (some (some qe))
  rw [qn]
  exact q1 M.σ qe
 let ιV : M.Vert ≃ M'.Vert :=
  Equiv.ofBijective
   (fun u => Quotient.liftOn u (fun x => M'.src (some (some x)))
    (fun a b hab => (qa _ _ _).mpr ((qfv a b).mpr hab)))
   ⟨fun u v h => by
    induction u using Quotient.ind with | _ a =>
    induction v using Quotient.ind with | _ b =>
    exact (qa M.σ a b).mpr ((qfv a b).mp ((qa _ _ _).mp h)),
   fun u => by
    induction u using Quotient.ind with
    | _ o =>
     rcases o with _ | (_ | x)
     · exact ⟨M.src qq, qhf.symm⟩
     · exact ⟨M.src qe, qb8.symm⟩
     · exact ⟨M.src x, rfl⟩⟩
 have qea : ∀ x : D, ιV (M.src x) = M'.src (some (some x)) := fun _ => rfl
 have qcs : M'.z4 := by
  have : Nonempty M'.Vert := ⟨ιV (M.src qe)⟩
  refine ⟨⟨none⟩, ⟨fun a b => ?_⟩⟩
  obtain ⟨u, rfl⟩ := ιV.surjective a
  obtain ⟨v, rfl⟩ := ιV.surjective b
  let hom : M.graph →g M'.graph :=
   ⟨ιV, fun {p q} ⟨q9q, x, hps, hqt⟩ =>
    ⟨ιV.injective.ne q9q, some (some x),
     (qea x).symm.trans (congrArg ιV hps),
     (qea (M.α x)).symm.trans (congrArg ιV hqt)⟩⟩
  exact SimpleGraph.Reachable.map hom (hg0.1.2 u v)
 have hg0' : M'.qj := by
  refine ⟨qcs, ?_⟩
  have hV := M.qcm qe qq
  have hF := M.qns qe qq hne qho
  have hE := M.qnr qe qq
  have := hg0.2
  dsimp only [M']
  omega
 have qef : ∀ x : D, M'.φ (some (some x)) =
   if M.φ x = qe then some none else if M.φ x = qq then none else some (some (M.φ x)) := by
  intro x
  rw [show M'.φ = qc (qc M.φ qe) (some qq) * Equiv.swap none (some none) from
   M.qfa qe qq hne]
  have hsw : Equiv.swap (none : Option (Option D)) (some none) (some (some x)) = some (some x) :=
   Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
  rw [Equiv.Perm.mul_apply, hsw]
  dsimp only [qc]
  by_cases h1 : M.φ x = qe
  · simp [h1]
  · by_cases h2 : M.φ x = qq <;> simp [h1, h2, hne.symm]
 have qdy : ∀ x : D, M.face x ≠ M.face qe →
   ∀ n : ℕ, (M'.φ ^ n) (some (some x)) = some (some ((M.φ ^ n) x)) := by
  intro x hx n
  induction n with
  | zero => rfl
  | succ n ih =>
   rw [pow_succ', Equiv.Perm.mul_apply, ih, qef]
   have hne1 : M.φ ((M.φ ^ n) x) ≠ qe := fun h => hx
    ((q6 M.φ n x).symm.trans ((congrArg M.face h).symm.trans (M.face_φ _)).symm)
   have hne2 : M.φ ((M.φ ^ n) x) ≠ qq := fun h => hx
    ((q6 M.φ n x).symm.trans (((congrArg M.face h).trans qho.symm).symm.trans (M.face_φ _)).symm)
   simp [hne1, hne2, pow_succ', Equiv.Perm.mul_apply]
 have qsy : ∀ x y : D, M.face x ≠ M.face qe →
   (M'.face (some (some x)) = M'.face (some (some y)) ↔ M.face x = M.face y) := by
  intro x y hx
  simp only [face, qa, qb]
  constructor
  · rintro ⟨n, hn⟩; rw [qdy x hx n] at hn; exact ⟨n, Option.some.inj (Option.some.inj hn)⟩
  · rintro ⟨n, hn⟩; exact ⟨n, by rw [qdy x hx n, hn]⟩
 exact ⟨hg0', ιV, qea, qb8, qhf, qhf, qb8, qef, qsy⟩
end
end DartMap
end FaryProof
namespace Wagner
noncomputable section
open scoped Classical
open SimpleGraph OMA.S_wp_apex_graph FaryProof FaryProof.PermCycles FaryProof.DartMap
lemma z2 {D : Type} [Fintype D] (M : DartMap D) (zl : M.zf)
  (qk : D) {r s : ℕ} (hr : r < M.qs (M.src qk)) (hs : s < M.qs (M.src qk))
  (heq : M.dst ((M.σ ^ r) qk) = M.dst ((M.σ ^ s) qk)) : r = s := by
 have hd : (M.σ ^ r) qk = (M.σ ^ s) qk :=
  zl.2 _ _ ((M.q4 r qk).trans (M.q4 s qk).symm) heq
 exact (M.ql qk hr hs).mp hd
lemma qbx {D : Type} [Fintype D] (M : DartMap D) (zl : M.zf)
  (qk : D) (u : M.Vert) :
  M.graph.Adj (M.src qk) u ↔ ∃ r < M.qs (M.src qk), u = M.dst ((M.σ ^ r) qk) := by
 constructor
 ·
  rintro ⟨_, d, hds, hdt⟩
  have qbz : M.σ.SameCycle qk d := ((qa M.σ d qk).mp hds).symm
  obtain ⟨m, _, hm⟩ := q2 M.σ qbz
  let k := M.qs (M.src qk)
  have hper := (M.qt qk).1
  have hmul : ∀ q : ℕ, (M.σ ^ (k * q)) qk = qk := by
   intro q; induction q with
   | zero => simp
   | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hper, ih]
  have hmod : (M.σ ^ (m % k)) qk = d := by
   rw [← hm]
   conv_rhs => rw [← Nat.div_add_mod m k, add_comm, pow_add, Equiv.Perm.mul_apply, hmul]
  exact ⟨m % k, Nat.mod_lt m (M.z8 (M.src qk)), by rw [← hdt, hmod]⟩
 ·
  rintro ⟨r, _, rfl⟩
  exact ⟨by rw [← M.q4 r qk]; exact zl.1 ((M.σ ^ r) qk),
   (M.σ ^ r) qk, M.q4 r qk, rfl⟩
lemma qa2 {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ)
  (qam : IsKVertexConnected G k) (v : V) :
  k ≤ (Finset.univ.filter (G.Adj v)).card := by
 by_contra hlt
 let N : Finset V := Finset.univ.filter (G.Adj v)
 have zdn : N.card < k := by dsimp [N]; omega
 have qu7 : ∃ u : V, u ≠ v ∧ u ∉ N := by
  by_contra hall; push Not at hall
  have hsub : (Finset.univ : Finset V) ⊆ insert v N := by
   intro u _
   by_cases huv : u = v
   · simp [huv]
   · simp [hall u huv]
  have hle : Fintype.card V ≤ (insert v N).card := Finset.card_le_card hsub
  have hins : (insert v N).card ≤ N.card + 1 := Finset.card_insert_le v N
  have := qam.1
  omega
 obtain ⟨u, huv, huN⟩ := qu7
 have hc := qam.2 N zdn
 have zdo : v ∈ ((N : Set V)ᶜ) := by simp [N]
 have q5q : u ∈ ((N : Set V)ᶜ) := by simpa using huN
 obtain ⟨wk⟩ := hc.preconnected ⟨v, zdo⟩ ⟨u, q5q⟩
 cases wk with
 | nil => exact huv rfl
 | @cons _ w _ hvw _ =>
  exact w.2 (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw⟩))
lemma qbq {D : Type} [Fintype D] (M : DartMap D)
  (zl : M.zf) (h3conn : IsKVertexConnected M.graph 3) (z : M.Vert) :
  3 ≤ M.qs z := by
 induction z using Quotient.ind with
 | _ qk =>
  change 3 ≤ M.qs (M.src qk)
  have h3 := qa2 M.graph 3 h3conn (M.src qk)
  have hsub : Finset.univ.filter (M.graph.Adj (M.src qk)) ⊆
    (Finset.range (M.qs (M.src qk))).image (fun r => M.dst ((M.σ ^ r) qk)) := by
   intro u hu
   obtain ⟨r, hr, rfl⟩ := (qbx M zl qk u).mp (Finset.mem_filter.mp hu).2
   exact Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr hr, rfl⟩
  have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_range] at hle
  omega
lemma qc9 {D : Type} [Fintype D] (M : DartMap D)
  (hg0 : M.qj) (zl : M.zf) (h3conn : IsKVertexConnected M.graph 3)
  (qk : D) {a b : ℕ} (hab : a < b) (hb : b < M.qs (M.src qk)) :
  M.face ((M.σ ^ a) qk) ≠ M.face ((M.σ ^ b) qk) := by
 intro qln
 let z := M.src qk
 let k := M.qs (M.src qk)
 change b < k at hb
 let d : ℕ → D := fun r => (M.σ ^ r) qk
 let w : ℕ → M.Vert := fun r => M.dst (d r)
 have qiz : d a ≠ d b := fun h => by
  have := (M.ql qk (by omega) hb).mp h; omega
 obtain ⟨qav, ιV, qea, q5r, zer, q5s, zes, qj6, _⟩ :=
  M.qag (d a) (d b) hg0 qiz qln
 let qh := M.qg (d a) (d b)
 have qpl : M.src (d a) = z := M.q4 a qk
 have qpm : M.src (d b) = z := M.q4 b qk
 let ch := qae qh (some none)
 have qsa : ∀ v : qh.Vert,
   ∑ o ∈ Finset.univ.filter (fun o => qh.src o = v), ch.1 o = 0 := by
  intro v
  change bdry qh ch v = 0
  rw [qbm, q5r, q5s, qpl, qpm, sub_self]
 obtain ⟨χ, hχ⟩ := qcg qh qav ch.1 ch.2 qsa
 have qht : ∀ o : Option (Option D), χ (qh.face o) - χ (qh.face (qh.σ o)) = ch.1 o := fun o => by
  rw [← qh.qax]; exact hχ o
 have q01 : ∀ x : D, ch.1 (some (some x)) = 0 := fun x => by
  have hα : qh.α (some none) = none := rfl
  simp [ch, qae, hα]
 have q5t : ch.1 none = -1 := by
  have hα : qh.α (some none) = none := rfl
  simp [ch, qae, hα]
 have qx9 : ∀ r : ℕ, a ≤ r → r + 1 < b →
   χ (qh.face (some (some (d (r + 1))))) = χ (qh.face (some (some (d r)))) := by
  intro r har hrb
  have h1 : M.σ (d r) = d (r + 1) := by simp [d, pow_succ', Equiv.Perm.mul_apply]
  have qya : d (r + 1) ≠ d a := fun h => by
   have := (M.ql qk (by omega) (by omega)).mp h; omega
  have q5u : d (r + 1) ≠ d b := fun h => by
   have := (M.ql qk (by omega) hb).mp h; omega
  have hσ1 : qh.σ (some (some (d r))) = some (some (d (r + 1))) := by
   change (qc (qc M.σ (d a)) (some (d b))) (some (some (d r))) = _
   simp [qc, h1, qya, q5u]
  have eq := qht (some (some (d r)))
  rw [hσ1, q01] at eq; linarith
 have q02 : ∀ j : ℕ, j ≤ b - 1 - a →
   χ (qh.face (some (some (d (a + j))))) = χ (qh.face (some (some (d a)))) := by
  intro j; induction j with
  | zero => intro _; simp
  | succ j ih =>
   intro hj
   rw [show a + (j + 1) = (a + j) + 1 by omega, qx9 (a + j) (by omega) (by omega)]
   exact ih (by omega)
 have zdp : χ (qh.face (some (some (d (b - 1))))) = χ (qh.face (some (some (d a)))) := by
  have := q02 (b - 1 - a) le_rfl
  rwa [show a + (b - 1 - a) = b - 1 by omega] at this
 have q2z : χ (qh.face (some (some (d b)))) = χ (qh.face (some (some (d a)))) + 1 := by
  have h1 : M.σ (d (b - 1)) = d b := by
   change M.σ ((M.σ ^ (b - 1)) qk) = (M.σ ^ b) qk
   rw [← Equiv.Perm.mul_apply, ← pow_succ', show b - 1 + 1 = b by omega]
  have qya : d b ≠ d a := qiz.symm
  have q5v : qh.σ (some (some (d (b - 1)))) = none := by
   change (qc (qc M.σ (d a)) (some (d b))) (some (some (d (b - 1)))) = none
   simp [qc, h1, qya]
  have qpn : qh.σ none = some (some (d b)) := rfl
  have eq1 := qht (some (some (d (b - 1))))
  rw [q5v, q01] at eq1
  have eq2 := qht none
  rw [qpn, q5t] at eq2
  linarith
 have zw : ∀ r, w r ≠ z := fun r h => zl.1 (d r) ((M.q4 r qk).trans h.symm)
 have q9r : qh.face (some (some (M.φ (d a)))) = qh.face (some (some (d a))) := by
  have hne1 : M.φ (d a) ≠ d a := fun h => zw a ((M.src_φ (d a)).symm.trans (by rw [h, qpl]))
  have hne2 : M.φ (d a) ≠ d b := fun h => zw a ((M.src_φ (d a)).symm.trans (by rw [h, qpm]))
  have zs : qh.φ (some (some (d a))) = some (some (M.φ (d a))) := by
   rw [qj6]; simp [hne1, hne2]
  rw [← zs]; exact qh.face_φ _
 have q9s : qh.face (some (some (M.φ (d b)))) = qh.face (some (some (d b))) := by
  have hne1 : M.φ (d b) ≠ d a := fun h => zw b ((M.src_φ (d b)).symm.trans (by rw [h, qpl]))
  have hne2 : M.φ (d b) ≠ d b := fun h => zw b ((M.src_φ (d b)).symm.trans (by rw [h, qpm]))
  have zs : qh.φ (some (some (d b))) = some (some (M.φ (d b))) := by
   rw [qj6]; simp [hne1, hne2]
  rw [← zs]; exact qh.face_φ _
 have qfx : ∀ u : M.Vert, u ≠ z →
   ∀ x y : D, M.src x = u → M.src y = u →
    χ (qh.face (some (some x))) = χ (qh.face (some (some y))) := by
  intro u huz
  have ql5 : ∀ x : D, M.src x = u →
    χ (qh.face (some (some (M.σ x)))) = χ (qh.face (some (some x))) := by
   intro x hx
   have qya : M.σ x ≠ d a := fun h => huz (by rw [← hx, ← M.src_σ x, h, qpl])
   have q5u : M.σ x ≠ d b := fun h => huz (by rw [← hx, ← M.src_σ x, h, qpm])
   have hσ1 : qh.σ (some (some x)) = some (some (M.σ x)) := by
    change (qc (qc M.σ (d a)) (some (d b))) (some (some x)) = _
    simp [qc, qya, q5u]
   have eq := qht (some (some x))
   rw [hσ1, q01] at eq; linarith
  have qqe : ∀ (n : ℕ) (x : D), M.src x = u →
    χ (qh.face (some (some ((M.σ ^ n) x)))) = χ (qh.face (some (some x))) := by
   intro n; induction n with
   | zero => intro _ _; rfl
   | succ n ih =>
    intro x hx
    rw [pow_succ', Equiv.Perm.mul_apply, ql5 _ ((M.q4 n x).trans hx), ih x hx]
  intro x y hx hy
  obtain ⟨n, hn⟩ := (qb M.σ x y).mp ((qa M.σ x y).mp (hx.trans hy.symm))
  rw [← hn, qqe n x hx]
 let Sz : Set M.Vert := (↑({z} : Finset M.Vert) : Set M.Vert)ᶜ
 have zdq := h3conn.2 {z} (by simp)
 have q9t : w a ∈ Sz := by simp [Sz, zw a]
 have q9u : w b ∈ Sz := by simp [Sz, zw b]
 obtain ⟨wk⟩ := zdq.preconnected ⟨w a, q9t⟩ ⟨w b, q9u⟩
 have qks : ∀ {p q : Sz}, (M.graph.induce Sz).Walk p q →
   ∀ x y : D, M.src x = p.1 → M.src y = q.1 →
    χ (qh.face (some (some x))) = χ (qh.face (some (some y))) := by
  intro p q wk'
  induction wk' with
  | @nil u =>
   intro x y hx hy
   exact qfx u.1 (by simpa [Sz] using u.2) x y hx hy
  | @cons p q' r hpq _ ihw =>
   intro x y hx hy
   obtain ⟨_, e, hes, het⟩ := (show M.graph.Adj p.1 q'.1 from hpq)
   have r1 := qfx p.1 (by simpa [Sz] using p.2) x e hx hes
   have r2 : χ (qh.face (some (some e))) = χ (qh.face (some (some (M.α e)))) := by
    have eq := hχ (some (some e))
    rw [q01] at eq
    change χ (qh.face (some (some e))) - χ (qh.face (some (some (M.α e)))) = 0 at eq
    linarith
   exact (r1.trans r2).trans (ihw (M.α e) y het hy)
 have heq := qks wk (M.φ (d a)) (M.φ (d b)) (M.src_φ (d a)) (M.src_φ (d b))
 rw [q9r, q9s] at heq
 linarith
lemma qba {D : Type} [Fintype D] (M : DartMap D)
  (hg0 : M.qj) (zl : M.zf) (h3conn : IsKVertexConnected M.graph 3)
  (qk : D) {a b : ℕ} (hab : a < b) (hb : b < M.qs (M.src qk))
  {v : M.Vert} (hvz : v ≠ M.src qk)
  (q9v : M.qaj v (M.face ((M.σ ^ a) qk)))
  (q9w : M.qaj v (M.face ((M.σ ^ b) qk))) :
  (b = a + 1 ∧ v = M.dst ((M.σ ^ a) qk)) ∨
  (a = 0 ∧ b = M.qs (M.src qk) - 1 ∧ v = M.dst ((M.σ ^ (M.qs (M.src qk) - 1)) qk)) := by
 let z := M.src qk
 let k := M.qs (M.src qk)
 change b < k at hb
 have hk3 : 3 ≤ k := qbq M zl h3conn (M.src qk)
 let d : ℕ → D := fun r => (M.σ ^ r) qk
 let w : ℕ → M.Vert := fun r => M.dst (d r)
 have qch : ∀ r, M.src (d r) = z := fun r => M.q4 r qk
 have zw : ∀ r, w r ≠ z := fun r h => zl.1 (d r) ((qch r).trans h.symm)
 obtain ⟨xa, qkt, q03⟩ := q9v
 obtain ⟨xb, qm8, q04⟩ := q9w
 have q05 : M.face (d a) ≠ M.face (d b) := qc9 M hg0 zl h3conn qk hab hb
 have qyb : d a ≠ xa := fun h => hvz (qkt.symm.trans (h ▸ qch a))
 have qrk : d b ≠ xb := fun h => hvz (qm8.symm.trans (h ▸ qch b))
 obtain ⟨qav, qai, qbl, q06, q5w, za6, zdr, qj6, hother1⟩ :=
  M.qag (d a) xa hg0 qyb q03.symm
 let qh := M.qg (d a) xa
 have q07 : qh.face (some (some (d b))) = qh.face (some (some xb)) :=
  (hother1 (d b) xb q05.symm).mpr q04.symm
 have qsz : (some (some (d b)) : Option (Option D)) ≠ some (some xb) :=
  fun h => qrk (Option.some.inj (Option.some.inj h))
 obtain ⟨qbr, qar, qjx, za7, q5x, za8, q5y, qyc, _⟩ :=
  qh.qag (some (some (d b))) (some (some xb)) qav qsz q07
 let qi := qh.qg (some (some (d b))) (some (some xb))
 let o2 : D → Option (Option (Option (Option D))) := fun x => some (some (some (some x)))
 let qf8 : Option (Option (Option (Option D))) := some (some (some none))
 let qip : Option (Option (Option (Option D))) := none
 have q5z : qi.src qf8 = qar (qai z) := by
  rw [← qjx (some none), q06, qch a]
 have q50 : qi.dst qf8 = qar (qai v) := by
  change qi.src (some (some none)) = qar (qai v)
  rw [← qjx none, q5w, qkt]
 have q51 : qi.src qip = qar (qai v) := by
  rw [q5x, ← qbl xb, qm8]
 have q52 : qi.dst qip = qar (qai z) := by
  rw [q5y, ← qbl (d b), qch b]
 let ch := qae qi qf8 + qae qi qip
 have qsa : ∀ u : qi.Vert,
   ∑ o ∈ Finset.univ.filter (fun o => qi.src o = u), ch.1 o = 0 := by
  intro u
  change bdry qi ch u = 0
  rw [map_add, Pi.add_apply, qbm, qbm, q5z, q50, q51, q52]
  ring
 obtain ⟨χ, hχ⟩ := qcg qi qbr ch.1 ch.2 qsa
 have qht : ∀ o, χ (qi.face o) - χ (qi.face (qi.σ o)) = ch.1 o := fun o => by
  rw [← qi.qax]; exact hχ o
 have q53 : ∀ x : D, ch.1 (o2 x) = 0 := fun x => by
  have hα1 : qi.α qf8 = some (some none) := rfl
  have hα2 : qi.α qip = some none := rfl
  simp [ch, qae, o2, qf8, qip, hα1, hα2]
 have q9x : ch.1 (some none) = -1 := by
  have hα1 : qi.α qf8 = some (some none) := rfl
  have hα2 : qi.α qip = some none := rfl
  simp [ch, qae, qf8, qip, hα1, hα2]
 have qgs : ∀ x : D, M.σ x ≠ d a → M.σ x ≠ xa → M.σ x ≠ d b → M.σ x ≠ xb →
   χ (qi.face (o2 (M.σ x))) = χ (qi.face (o2 x)) := by
  intro x h1 h2 h3 h4
  have q9y : qh.σ (some (some x)) = some (some (M.σ x)) := by
   change (qc (qc M.σ (d a)) (some xa)) (some (some x)) = _
   simp [qc, h1, h2]
  have q9z : qi.σ (o2 x) = o2 (M.σ x) := by
   change (qc (qc qh.σ (some (some (d b)))) (some (some (some xb))))
    (some (some (some (some x)))) = _
   simp [qc, q9y, h3, h4, o2]
  have eq := qht (o2 x)
  rw [q9z, q53] at eq; linarith
 have qci : ∀ r, M.σ (d r) ≠ xa ∧ M.σ (d r) ≠ xb := fun r => by
  have hsrc : M.src (M.σ (d r)) = z := (M.src_σ (d r)).trans (qch r)
  exact ⟨fun h => hvz (qkt.symm.trans (h ▸ hsrc)),
     fun h => hvz (qm8.symm.trans (h ▸ hsrc))⟩
 have q20 : ∀ j : ℕ, j < b - a →
   χ (qi.face (o2 (d (a + j)))) = χ (qi.face (o2 (d a))) := by
  intro j; induction j with
  | zero => intro _; simp
  | succ j ih =>
   intro hj
   have h1 : M.σ (d (a + j)) = d (a + j + 1) := by simp [d, pow_succ', Equiv.Perm.mul_apply]
   have hna : M.σ (d (a + j)) ≠ d a := by
    rw [h1]; intro h; have := (M.ql qk (by omega) (by omega)).mp h; omega
   have hnb : M.σ (d (a + j)) ≠ d b := by
    rw [h1]; intro h; have := (M.ql qk (by omega) hb).mp h; omega
   rw [show a + (j + 1) = a + j + 1 by omega, ← h1,
    qgs (d (a + j)) hna (qci _).1 hnb (qci _).2]
   exact ih (by omega)
 have q2z : χ (qi.face (o2 (d b))) = χ (qi.face (o2 (d a))) + 1 := by
  have hbm1 := q20 (b - 1 - a) (by omega)
  rw [show a + (b - 1 - a) = b - 1 by omega] at hbm1
  have h1 : M.σ (d (b - 1)) = d b := by
   change M.σ ((M.σ ^ (b - 1)) qk) = (M.σ ^ b) qk
   rw [← Equiv.Perm.mul_apply, ← pow_succ', show b - 1 + 1 = b by omega]
  have hna : d b ≠ d a := fun h => by
   have := (M.ql qk hb (by omega)).mp h; omega
  have hnxa : d b ≠ xa := fun h => hvz (qkt.symm.trans (h ▸ qch b))
  have q08 : qh.σ (some (some (d (b - 1)))) = some (some (d b)) := by
   change (qc (qc M.σ (d a)) (some xa)) (some (some (d (b - 1)))) = _
   simp [qc, h1, hna, hnxa]
  have q09 : qi.σ (o2 (d (b - 1))) = some none := by
   change (qc (qc qh.σ (some (some (d b)))) (some (some (some xb))))
    (some (some (some (some (d (b - 1)))))) = some none
   simp [qc, q08]
  have q54 : qi.σ (some none) = o2 (d b) := by
   change (qc (qc qh.σ (some (some (d b)))) (some (some (some xb))))
    (some none) = o2 (d b)
   simp [qc, o2, qrk]
  have eq1 := qht (o2 (d (b - 1)))
  rw [q09, q53] at eq1
  have eq2 := qht (some none)
  rw [q54, q9x] at eq2
  linarith
 have qt6 : ∀ j : ℕ, j < k - b →
   χ (qi.face (o2 (d (b + j)))) = χ (qi.face (o2 (d a))) + 1 := by
  intro j; induction j with
  | zero => intro _; simpa using q2z
  | succ j ih =>
   intro hj
   have h1 : M.σ (d (b + j)) = d (b + j + 1) := by simp [d, pow_succ', Equiv.Perm.mul_apply]
   have hna : M.σ (d (b + j)) ≠ d a := by
    rw [h1]; intro h; have := (M.ql qk (by omega) (by omega)).mp h; omega
   have hnb : M.σ (d (b + j)) ≠ d b := by
    rw [h1]; intro h; have := (M.ql qk (by omega) hb).mp h; omega
   rw [show b + (j + 1) = b + j + 1 by omega, ← h1,
    qgs (d (b + j)) hna (qci _).1 hnb (qci _).2]
   exact ih (by omega)
 have q1a : ∀ s : ℕ, s < a →
   χ (qi.face (o2 (d s))) = χ (qi.face (o2 (d a))) + 1 := by
  intro s hsa
  have hkm1 := qt6 (k - 1 - b) (by omega)
  rw [show b + (k - 1 - b) = k - 1 by omega] at hkm1
  have q1b : M.σ (d (k - 1)) = d 0 := by
   change M.σ ((M.σ ^ (k - 1)) qk) = qk
   rw [← Equiv.Perm.mul_apply, ← pow_succ', show k - 1 + 1 = k by omega]
   exact (M.qt qk).1
  have zds : χ (qi.face (o2 (d 0))) = χ (qi.face (o2 (d a))) + 1 := by
   have hna : M.σ (d (k - 1)) ≠ d a := by
    rw [q1b]; intro h; have := (M.ql qk (by omega) (by omega)).mp h; omega
   have hnb : M.σ (d (k - 1)) ≠ d b := by
    rw [q1b]; intro h; have := (M.ql qk (by omega) hb).mp h; omega
   rw [← q1b, qgs (d (k - 1)) hna (qci _).1 hnb (qci _).2]
   exact hkm1
  clear hkm1 q1b
  induction s with
  | zero => exact zds
  | succ s ih =>
   have h1 : M.σ (d s) = d (s + 1) := by simp [d, pow_succ', Equiv.Perm.mul_apply]
   have hna : M.σ (d s) ≠ d a := by
    rw [h1]; intro h; have := (M.ql qk (by omega) (by omega)).mp h; omega
   have hnb : M.σ (d s) ≠ d b := by
    rw [h1]; intro h; have := (M.ql qk (by omega) hb).mp h; omega
   rw [← h1, qgs (d s) hna (qci _).1 hnb (qci _).2]
   exact ih (by omega)
 have q21 : ∀ r < k, w r ≠ v → qi.face (o2 (M.φ (d r))) = qi.face (o2 (d r)) := by
  intro r _ hwr
  have hne1 : M.φ (d r) ≠ d a := fun h => zw r ((M.src_φ (d r)).symm.trans (by rw [h, qch a]))
  have hne2 : M.φ (d r) ≠ xa := fun h => hwr ((M.src_φ (d r)).symm.trans (by rw [h, qkt]))
  have hne3 : M.φ (d r) ≠ d b := fun h => zw r ((M.src_φ (d r)).symm.trans (by rw [h, qch b]))
  have hne4 : M.φ (d r) ≠ xb := fun h => hwr ((M.src_φ (d r)).symm.trans (by rw [h, qm8]))
  have hφ1 : qh.φ (some (some (d r))) = some (some (M.φ (d r))) := by
   rw [qj6]; simp [hne1, hne2]
  have hφ2 : qi.φ (o2 (d r)) = o2 (M.φ (d r)) := by
   rw [qyc]; simp [hφ1, hne3, hne4, o2]
  rw [← hφ2]; exact qi.face_φ _
 have qfx : ∀ u : M.Vert, u ≠ z → u ≠ v →
   ∀ x y : D, M.src x = u → M.src y = u →
    χ (qi.face (o2 x)) = χ (qi.face (o2 y)) := by
  intro u huz huv
  have ql5 : ∀ x : D, M.src x = u → χ (qi.face (o2 (M.σ x))) = χ (qi.face (o2 x)) := by
   intro x hx
   have qs0 : M.src (M.σ x) = u := (M.src_σ x).trans hx
   exact qgs x
    (fun h => huz (qs0.symm.trans (h ▸ qch a)))
    (fun h => huv (qs0.symm.trans (h ▸ qkt)))
    (fun h => huz (qs0.symm.trans (h ▸ qch b)))
    (fun h => huv (qs0.symm.trans (h ▸ qm8)))
  have qqe : ∀ (n : ℕ) (x : D), M.src x = u →
    χ (qi.face (o2 ((M.σ ^ n) x))) = χ (qi.face (o2 x)) := by
   intro n; induction n with
   | zero => intro _ _; rfl
   | succ n ih =>
    intro x hx
    rw [pow_succ', Equiv.Perm.mul_apply, ql5 _ ((M.q4 n x).trans hx), ih x hx]
  intro x y hx hy
  obtain ⟨n, hn⟩ := (qb M.σ x y).mp ((qa M.σ x y).mp (hx.trans hy.symm))
  rw [← hn, qqe n x hx]
 let Szv : Set M.Vert := (↑({z, v} : Finset M.Vert) : Set M.Vert)ᶜ
 have q90 := h3conn.2 {z, v} (by have := Finset.card_le_two (a := z) (b := v); omega)
 have q1c : ∀ r s : ℕ, a ≤ r → r < b → s < k → ¬ (a ≤ s ∧ s < b) →
   w r ≠ v → w s ≠ v → False := by
  intro r s har hrb hsk hns hwr hws
  have q91 : w r ∈ Szv := by simp [Szv, zw r, hwr]
  have q92 : w s ∈ Szv := by simp [Szv, zw s, hws]
  obtain ⟨wk⟩ := q90.preconnected ⟨w r, q91⟩ ⟨w s, q92⟩
  have qks : ∀ {p q : Szv}, (M.graph.induce Szv).Walk p q →
    ∀ x y : D, M.src x = p.1 → M.src y = q.1 →
     χ (qi.face (o2 x)) = χ (qi.face (o2 y)) := by
   intro p q wk'
   induction wk' with
   | @nil u =>
    intro x y hx hy
    have hu : u.1 ≠ z ∧ u.1 ≠ v := by simpa [Szv, not_or] using u.2
    exact qfx u.1 hu.1 hu.2 x y hx hy
   | @cons p q' _ hpq _ ihw =>
    intro x y hx hy
    obtain ⟨_, e, hes, het⟩ := (show M.graph.Adj p.1 q'.1 from hpq)
    have hp : p.1 ≠ z ∧ p.1 ≠ v := by simpa [Szv, not_or] using p.2
    have r1 := qfx p.1 hp.1 hp.2 x e hx hes
    have r2 : χ (qi.face (o2 e)) = χ (qi.face (o2 (M.α e))) := by
     have eq := hχ (o2 e)
     rw [q53] at eq
     change χ (qi.face (o2 e)) - χ (qi.face (o2 (M.α e))) = 0 at eq
     linarith
    exact (r1.trans r2).trans (ihw (M.α e) y het hy)
  have heq := qks wk (M.φ (d r)) (M.φ (d s)) (M.src_φ (d r)) (M.src_φ (d s))
  rw [q21 r (by omega) hwr, q21 s hsk hws] at heq
  have zet : χ (qi.face (o2 (d r))) = χ (qi.face (o2 (d a))) := by
   have := q20 (r - a) (by omega)
   rwa [show a + (r - a) = r by omega] at this
  have zeu : χ (qi.face (o2 (d s))) = χ (qi.face (o2 (d a))) + 1 := by
   by_cases q1d : s < a
   · exact q1a s q1d
   ·
    have hbs : b ≤ s := by omega
    have := qt6 (s - b) (by omega)
    rwa [show b + (s - b) = s by omega] at this
  linarith
 by_cases qu0 : ∃ r : ℕ, a ≤ r ∧ r < b ∧ w r ≠ v
 ·
  obtain ⟨r, har, hrb, hwr⟩ := qu0
  have qg3 : ∀ s : ℕ, s < k → ¬ (a ≤ s ∧ s < b) → w s = v :=
   fun s hsk hns => by_contra fun hws => q1c r s har hrb hsk hns hwr hws
  have ha0 : a = 0 := by
   by_contra zev
   have hw0 := qg3 0 (by omega) (by omega)
   have hwb := qg3 b hb (by omega)
   have := z2 M zl qk (by omega : 0 < k) hb (hw0.trans hwb.symm)
   omega
  have hbk : b = k - 1 := by
   by_contra zdt
   have hwb := qg3 b hb (by omega)
   have zdu := qg3 (k - 1) (by omega) (by omega)
   have := z2 M zl qk hb (by omega : k - 1 < k) (hwb.trans zdu.symm)
   omega
  exact Or.inr ⟨ha0, hbk, (qg3 (k - 1) (by omega) (by omega)).symm⟩
 ·
  push Not at qu0
  have hwa : w a = v := qu0 a le_rfl hab
  have hba1 : b = a + 1 := by
   by_contra hne
   have q93 : a + 1 < b := by omega
   have hwa1 : w (a + 1) = v := qu0 (a + 1) (by omega) q93
   have := z2 M zl qk (by omega : a < k) (by omega : a + 1 < k) (hwa.trans hwa1.symm)
   omega
  exact Or.inl ⟨hba1, hwa.symm⟩
lemma qi0 {W : Type} {G : SimpleGraph W} {a b : W} (hab : a ≠ b)
  (p : G.Walk a b) (hp : p.IsPath) :
  let I : Set W := { x : W | x ∈ p.support ∧ x ≠ b }
  a ∈ I ∧ (G.induce I).Connected ∧ ∃ u ∈ I, G.Adj u b := by
 induction p with
 | nil => exact (hab rfl).elim
 | @cons u c b huc q ih =>
  have q22 := hp.support_nodup
  rw [Walk.support_cons, List.nodup_cons] at q22
  obtain ⟨za9, qt7⟩ := q22
  have q55 : q.IsPath := Walk.IsPath.of_cons hp
  by_cases hcb : c = b
  ·
   subst hcb
   have q94 : q = Walk.nil := by
    cases q with
    | nil => rfl
    | @cons _ w _ _ r =>
     exfalso
     rw [Walk.support_cons, List.nodup_cons] at qt7
     exact qt7.1 (Walk.end_mem_support r)
   subst q94
   let I : Set W := { x : W | x ∈ (Walk.cons huc Walk.nil).support ∧ x ≠ c }
   have huI : u ∈ I := ⟨by simp, hab⟩
   have q95 : ∀ x ∈ I, x = u := by
    rintro x ⟨q23, hxc⟩
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at q23
    exact q23.resolve_right hxc
   have : Nonempty I := ⟨⟨u, huI⟩⟩
   refine ⟨huI, ⟨fun x y => ?_⟩, u, huI, huc⟩
   have hx : x = ⟨u, huI⟩ := Subtype.ext (q95 x.1 x.2)
   have hy : y = ⟨u, huI⟩ := Subtype.ext (q95 y.1 y.2)
   rw [hx, hy]
  ·
   obtain ⟨hcIq, q56, qck, q57, q58⟩ := ih hcb q55
   let Iq : Set W := { x : W | x ∈ q.support ∧ x ≠ b }
   let Ip : Set W := { x : W | x ∈ (Walk.cons huc q).support ∧ x ≠ b }
   have huIp : u ∈ Ip := ⟨by simp, hab⟩
   have qpo : Iq ⊆ Ip := fun x ⟨hx, hxb⟩ => ⟨by simp [hx], hxb⟩
   have : Nonempty Ip := ⟨⟨u, huIp⟩⟩
   let hom : G.induce Iq →g G.induce Ip := ⟨fun z => ⟨z.1, qpo z.2⟩, fun h => h⟩
   have hr : ∀ z : Ip, (G.induce Ip).Reachable ⟨u, huIp⟩ z := by
    intro z
    rcases (by simpa [Ip] using z.2.1 : z.1 = u ∨ z.1 ∈ q.support) with hzu | hzq
    · have : z = ⟨u, huIp⟩ := Subtype.ext hzu; rw [this]
    ·
     have r1 : (G.induce Ip).Reachable ⟨u, huIp⟩ ⟨c, qpo hcIq⟩ :=
      SimpleGraph.Adj.reachable (show (G.induce Ip).Adj ⟨u, huIp⟩ ⟨c, qpo hcIq⟩ from huc)
     exact r1.trans (Reachable.map hom (q56.preconnected ⟨c, hcIq⟩ ⟨z.1, hzq, z.2.2⟩))
   exact ⟨huIp, ⟨fun x y => (hr x).symm.trans (hr y)⟩, qck, qpo q57, q58⟩
theorem qhi {D : Type} [Fintype D] (M : DartMap D)
  (hg0 : M.qj) (zl : M.zf) (hV4 : 4 ≤ M.V)
  (h3conn : IsKVertexConnected M.graph 3) (qk : D) :
  let k := M.qs (M.src qk)
  ∃ I : Fin k → Set M.Vert,
   (∀ r : Fin k, M.src qk ∉ I r) ∧
   (∀ r : Fin k, M.dst ((M.σ ^ r.1) qk) ∈ I r) ∧
   (∀ r s : Fin k, r ≠ s → Disjoint (I r) (I s)) ∧
   (∀ r : Fin k, (M.graph.induce (I r)).Connected) ∧
   (∀ r : Fin k, ∃ u ∈ I r, ∃ v ∈ I ⟨(r.1 + 1) % k, Nat.mod_lt _ (M.z8 _)⟩,
    M.graph.Adj u v) := by
 let z := M.src qk
 let k := M.qs (M.src qk)
 have hk3 : 3 ≤ k := qbq M zl h3conn (M.src qk)
 let d : ℕ → D := fun r => (M.σ ^ r) qk
 let w : ℕ → M.Vert := fun r => M.dst (d r)
 let h : ℕ → M.Face := fun r => M.face (d r)
 have zw : ∀ r, w r ≠ z := fun r heq => zl.1 (d r) ((M.q4 r qk).trans heq.symm)
 let S : ℕ → Set M.Vert := fun m => { v : M.Vert | v ≠ z ∧ M.qaj v (h m) }
 have qlm : ∀ r : Fin k,
   let rn := (r.1 + 1) % k
   ∃ (hw1 : w r.1 ∈ S rn) (hw2 : w rn ∈ S rn),
    (M.graph.induce (S rn)).Reachable ⟨w r.1, hw1⟩ ⟨w rn, hw2⟩ := by
  intro r
  let rn := (r.1 + 1) % k
  have qrl : rn < k := Nat.mod_lt _ (by omega)
  have zdv : d rn = M.σ (d r.1) := by
   by_cases hlt : r.1 + 1 < k
   ·
    have hm : rn = r.1 + 1 := Nat.mod_eq_of_lt hlt
    rw [hm]; simp [d, pow_succ', Equiv.Perm.mul_apply]
   ·
    have qku : r.1 = k - 1 := by omega
    have hm : rn = 0 := by
     dsimp [rn]; rw [show r.1 + 1 = k by omega, Nat.mod_self]
    rw [hm, qku]
    change qk = M.σ ((M.σ ^ (k - 1)) qk)
    rw [← Equiv.Perm.mul_apply, ← pow_succ', show k - 1 + 1 = k by omega]
    exact (M.qt qk).1.symm
  let L := M.qr (M.face (d rn))
  have hL3 : 3 ≤ L := M.qb0 hg0.1 zl (by omega) (M.face (d rn))
  have qg4 : ∀ j : ℕ, j < L - 1 → M.src ((M.φ ^ (j + 1)) (d rn)) ∈ S rn := by
   intro j hj
   let ej := (M.φ ^ (j + 1)) (d rn)
   have hfe : M.face ej = h rn := M.ql3 (j + 1) (d rn)
   refine ⟨?_, ej, rfl, hfe⟩
   intro hsz
   have qbz : M.σ.SameCycle qk ej := ((qa M.σ ej qk).mp hsz).symm
   obtain ⟨m, _, hm⟩ := q2 M.σ qbz
   have hper := (M.qt qk).1
   have hmul : ∀ q : ℕ, (M.σ ^ (k * q)) qk = qk := by
    intro q; induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hper, ih]
   have hmod : d (m % k) = ej := by
    dsimp [d]; rw [← hm]
    conv_rhs => rw [← Nat.div_add_mod m k, add_comm, pow_add, Equiv.Perm.mul_apply, hmul]
   have q1d : m % k < k := Nat.mod_lt m (by omega)
   have q96 : h (m % k) = h rn := by dsimp [h]; rw [hmod, hfe]
   have zdw : m % k = rn := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact qc9 M hg0 zl h3conn qk hlt qrl q96
    · exact qc9 M hg0 zl h3conn qk hgt q1d q96.symm
   rw [zdw] at hmod
   exact (M.q5 (d rn)).2 (j + 1) (by omega) (by omega) hmod.symm
  have qyd : M.src ((M.φ ^ 1) (d rn)) = w rn := by simp [M.src_φ, w]
  have q97 : (M.φ ^ (L - 1)) (d rn) = M.α (d r.1) := by
   apply M.φ.injective
   rw [← Equiv.Perm.mul_apply, ← pow_succ', show L - 1 + 1 = L by omega,
    (M.q5 (d rn)).1, zdv]
   change M.σ (d r.1) = M.σ (M.α (M.α (d r.1)))
   rw [M.α_sq]
  have qfd : M.src ((M.φ ^ (L - 1)) (d rn)) = w r.1 := by rw [q97]; rfl
  have qt8 : M.src ((M.φ ^ (L - 2 + 1)) (d rn)) = w r.1 := by
   rw [show L - 2 + 1 = L - 1 by omega]; exact qfd
  have q59 : w rn ∈ S rn := qyd ▸ qg4 0 (by omega)
  have q98 : w r.1 ∈ S rn := qt8 ▸ qg4 (L - 2) (by omega)
  have q99 : ∀ j : ℕ, (hj : j < L - 1) →
    (M.graph.induce (S rn)).Reachable ⟨w rn, q59⟩
     ⟨M.src ((M.φ ^ (j + 1)) (d rn)), qg4 j hj⟩ := by
   intro j; induction j with
   | zero =>
    intro hj
    have : (⟨M.src ((M.φ ^ 1) (d rn)), qg4 0 hj⟩ : S rn) = ⟨w rn, q59⟩ :=
     Subtype.ext qyd
    rw [this]
   | succ j ih =>
    intro hj
    let qn9 := (M.φ ^ (j + 1)) (d rn)
    have qye : M.dst qn9 = M.src ((M.φ ^ (j + 2)) (d rn)) := by
     rw [← M.src_φ qn9]
     change M.src (M.φ ((M.φ ^ (j + 1)) (d rn))) = _
     rw [← Equiv.Perm.mul_apply, ← pow_succ']
    by_cases zaa : M.src qn9 = M.src ((M.φ ^ (j + 2)) (d rn))
    ·
     have hsub : (⟨M.src ((M.φ ^ (j + 2)) (d rn)), qg4 (j + 1) hj⟩ : S rn) =
       ⟨M.src qn9, qg4 j (by omega)⟩ := Subtype.ext zaa.symm
     rw [hsub]; exact ih (by omega)
    ·
     have qyf : (M.graph.induce (S rn)).Adj
       ⟨M.src qn9, qg4 j (by omega)⟩
       ⟨M.src ((M.φ ^ (j + 2)) (d rn)), qg4 (j + 1) hj⟩ :=
      ⟨zaa, qn9, rfl, qye⟩
     exact (ih (by omega)).trans qyf.reachable
  have q24 := q99 (L - 2) (by omega)
  have q1e : (⟨M.src ((M.φ ^ (L - 2 + 1)) (d rn)), qg4 (L - 2) (by omega)⟩ : S rn) =
    ⟨w r.1, q98⟩ := Subtype.ext qt8
  rw [q1e] at q24
  exact ⟨q98, q59, q24.symm⟩
 have qr8 : ∀ r : Fin k,
   let rn := (r.1 + 1) % k
   ∃ Ir : Set M.Vert,
    Ir ⊆ S rn ∧ w rn ∉ Ir ∧ w r.1 ∈ Ir ∧
    (M.graph.induce Ir).Connected ∧ (∃ u ∈ Ir, M.graph.Adj u (w rn)) := by
  intro r
  let rn := (r.1 + 1) % k
  have qrl : rn < k := Nat.mod_lt _ (by omega)
  have q1f : r.1 ≠ rn := by
   dsimp only [rn]
   by_cases hlt : r.1 + 1 < k
   · rw [Nat.mod_eq_of_lt hlt]; omega
   · rw [show r.1 + 1 = k by omega, Nat.mod_self]; omega
  have q41 : w r.1 ≠ w rn := fun h => q1f (z2 M zl qk r.2 qrl h)
  obtain ⟨hw1, hw2, ⟨wk⟩⟩ := qlm r
  let p := wk.bypass
  have q6a : p.IsPath := Walk.bypass_isPath wk
  have q6b : (⟨w r.1, hw1⟩ : S rn) ≠ ⟨w rn, hw2⟩ := fun h => q41 (congrArg Subtype.val h)
  obtain ⟨zdx, q6c, qqt, q1g, q6d⟩ := qi0 q6b p q6a
  let Isub : Set (S rn) := { x : S rn | x ∈ p.support ∧ x ≠ ⟨w rn, hw2⟩ }
  let Ir : Set M.Vert := Subtype.val '' Isub
  refine ⟨Ir, ?_, ?_, ⟨⟨w r.1, hw1⟩, zdx, rfl⟩, ?_, qqt.1, ⟨qqt, q1g, rfl⟩, q6d⟩
  · rintro _ ⟨x, _, rfl⟩; exact x.2
  ·
   rintro ⟨x, ⟨_, qiw⟩, hxeq⟩
   exact qiw (Subtype.ext hxeq)
  ·
   let iso : (M.graph.induce (S rn)).induce Isub ≃g M.graph.induce Ir :=
    {
     toFun := fun x => ⟨x.1.1, x.1, x.2, rfl⟩
     invFun := fun y => ⟨y.2.choose, y.2.choose_spec.1⟩
     left_inv := fun x => Subtype.ext (Subtype.ext
      (Exists.choose_spec (⟨x.1, x.2, rfl⟩ : ∃ z ∈ Isub, z.1 = x.1.1)).2)
     right_inv := fun y => Subtype.ext y.2.choose_spec.2
     map_rel_iff' := by
      intro a b
      exact Iff.rfl }
   exact iso.connected_iff.mp q6c
 choose I qg5 using qr8
 refine ⟨I, ?_, ?_, ?_, ?_, ?_⟩
 ·
  intro r hz
  exact ((qg5 r).1 hz).1 rfl
 ·
  intro r
  exact (qg5 r).2.2.1
 ·
  intro r s hrs
  rw [Set.disjoint_left]
  intro v hvr hvs
  let rn := (r.1 + 1) % k
  let sn := (s.1 + 1) % k
  have zfe : r.1 < k := r.2
  have q1d : s.1 < k := s.2
  have qrl : rn < k := Nat.mod_lt _ (by omega)
  have q25 : sn < k := Nat.mod_lt _ (by omega)
  have qyg : rn ≠ sn := by
   intro heq
   dsimp only [rn, sn] at heq
   apply hrs; apply Fin.ext
   by_cases h1 : r.1 + 1 < k <;> by_cases h2 : s.1 + 1 < k
   · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at heq; omega
   · rw [Nat.mod_eq_of_lt h1, show s.1 + 1 = k by omega, Nat.mod_self] at heq; omega
   · rw [show r.1 + 1 = k by omega, Nat.mod_self, Nat.mod_eq_of_lt h2] at heq; omega
   · omega
  have qrm : v ∈ S rn := (qg5 r).1 hvr
  have qt9 : v ∈ S sn := (qg5 s).1 hvs
  have qkv : v ≠ w rn := fun h => (qg5 r).2.1 (h ▸ hvr)
  have qoa : v ≠ w sn := fun h => (qg5 s).2.1 (h ▸ hvs)
  rcases lt_or_gt_of_ne qyg with hlt | hgt
  ·
   rcases qba M hg0 zl h3conn qk hlt q25 qrm.1 qrm.2 qt9.2 with
    ⟨_, rfl⟩ | ⟨_, _, rfl⟩
   · exact qkv rfl
   ·
    have zab : sn = k - 1 := by
     rcases qba M hg0 zl h3conn qk hlt q25 qrm.1 qrm.2 qt9.2 with
      ⟨_, h'⟩ | ⟨_, hsn', _⟩
     · exact (qkv h').elim
     · exact hsn'
    exact qoa (congrArg w zab.symm)
  ·
   rcases qba M hg0 zl h3conn qk hgt qrl qt9.1 qt9.2 qrm.2 with
    ⟨_, rfl⟩ | ⟨h0, hrn', rfl⟩
   · exact qoa rfl
   · exact qkv (congrArg w hrn'.symm)
 · intro r; exact (qg5 r).2.2.2.1
 ·
  intro r
  obtain ⟨u, hu, hadj⟩ := (qg5 r).2.2.2.2
  let q26 : Fin k := ⟨(r.1 + 1) % k, Nat.mod_lt _ (M.z8 _)⟩
  exact ⟨u, hu, w q26.1, (qg5 q26).2.2.1, hadj⟩
end
end Wagner
namespace Wagner
noncomputable section
open scoped Classical
open SimpleGraph OMA.S_wp_apex_graph FaryProof FaryProof.PermCycles FaryProof.DartMap
lemma qhj {V : Type} {G : SimpleGraph V} {qgb qk7 : Set V}
  (qv2 : (G.induce qgb).Connected) (zdy : (G.induce qk7).Connected)
  (hadj : ∃ u ∈ qgb, ∃ v ∈ qk7, G.Adj u v) :
  (G.induce (qgb ∪ qk7)).Connected := by
 obtain ⟨qqt, qle, qcc, qww, zac⟩ := hadj
 have : Nonempty (qgb ∪ qk7 : Set V) := ⟨⟨qqt, Or.inl qle⟩⟩
 let qq0 : G.induce qgb →g G.induce (qgb ∪ qk7) := ⟨fun x => ⟨x.1, Or.inl x.2⟩, fun h => h⟩
 let qq1 : G.induce qk7 →g G.induce (qgb ∪ qk7) := ⟨fun x => ⟨x.1, Or.inr x.2⟩, fun h => h⟩
 have q6e : (G.induce (qgb ∪ qk7)).Reachable ⟨qqt, Or.inl qle⟩ ⟨qcc, Or.inr qww⟩ :=
  SimpleGraph.Adj.reachable (show (G.induce (qgb ∪ qk7)).Adj ⟨qqt, Or.inl qle⟩ ⟨qcc, Or.inr qww⟩ from zac)
 have qgp : ∀ z : (qgb ∪ qk7 : Set V), (G.induce (qgb ∪ qk7)).Reachable ⟨qqt, Or.inl qle⟩ z := by
  rintro ⟨z, hz | hz⟩
  · exact Reachable.map qq0 (qv2.preconnected ⟨qqt, qle⟩ ⟨z, hz⟩)
  · exact q6e.trans (Reachable.map qq1 (zdy.preconnected ⟨qcc, qww⟩ ⟨z, hz⟩))
 exact ⟨fun a b => (qgp a).symm.trans (qgp b)⟩
def qf2 {V : Type} (k : ℕ) (hk : 0 < k) (I : Fin k → Set V) (s : ℕ) : ℕ → Set V
 | 0 => I ⟨s % k, Nat.mod_lt _ hk⟩
 | m + 1 => qf2 k hk I s m ∪ I ⟨(s + m + 1) % k, Nat.mod_lt _ hk⟩
lemma qep {V : Type} (k : ℕ) (hk : 0 < k) (I : Fin k → Set V) (s m : ℕ) (v : V) :
  v ∈ qf2 k hk I s m ↔ ∃ j ≤ m, v ∈ I ⟨(s + j) % k, Nat.mod_lt _ hk⟩ := by
 induction m with
 | zero =>
  simp only [qf2, Nat.le_zero, exists_eq_left, add_zero]
 | succ m ih =>
  simp only [qf2, Set.mem_union, ih]
  constructor
  ·
   rintro (⟨j, hjm, hj⟩ | hm1)
   · exact ⟨j, by omega, hj⟩
   · exact ⟨m + 1, le_rfl, by simpa [Nat.add_assoc] using hm1⟩
  ·
   rintro ⟨j, hj, hv⟩
   by_cases hlt : j ≤ m
   · exact Or.inl ⟨j, hlt, hv⟩
   ·
    have hjeq : j = m + 1 := by omega
    subst hjeq
    exact Or.inr (by simpa [Nat.add_assoc] using hv)
lemma qak {V : Type} {G : SimpleGraph V} {k : ℕ} (hk : 0 < k)
  (I : Fin k → Set V)
  (qam : ∀ r : Fin k, (G.induce (I r)).Connected)
  (zs : ∀ r : Fin k, ∃ u ∈ I r, ∃ v ∈ I ⟨(r.1 + 1) % k, Nat.mod_lt _ hk⟩, G.Adj u v)
  (s m : ℕ) :
  (G.induce (qf2 k hk I s m)).Connected := by
 induction m with
 | zero => exact qam ⟨s % k, Nat.mod_lt _ hk⟩
 | succ m ih =>
  apply qhj ih (qam ⟨(s + m + 1) % k, Nat.mod_lt _ hk⟩)
  let qg6 : Fin k := ⟨(s + m) % k, Nat.mod_lt _ hk⟩
  obtain ⟨u, hu, v, hv, huv⟩ := zs qg6
  have q5q : u ∈ qf2 k hk I s m :=
   (qep k hk I s m u).mpr ⟨m, le_rfl, hu⟩
  have hmod : (qg6.1 + 1) % k = (s + m + 1) % k := by
   dsimp [qg6]
   rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
  have hfin : (⟨(qg6.1 + 1) % k, Nat.mod_lt _ hk⟩ : Fin k) =
    ⟨(s + m + 1) % k, Nat.mod_lt _ hk⟩ := Fin.ext hmod
  rw [hfin] at hv
  exact ⟨u, q5q, v, hv, huv⟩
def seg {V : Type} (k : ℕ) (hk : 0 < k) (I : Fin k → Set V) (a b : ℕ) : Set V :=
 qf2 k hk I a (b - 1 - a)
lemma q3 {V : Type} {k : ℕ} (hk : 0 < k) (I : Fin k → Set V)
  {a b : ℕ} (hab : a < b) (hb : b < k) (v : V) :
  v ∈ seg k hk I a b ↔ ∃ r : Fin k, a ≤ r.1 ∧ r.1 < b ∧ v ∈ I r := by
 rw [seg, qep]
 constructor
 ·
  rintro ⟨j, hj, hv⟩
  have hlt : a + j < k := by omega
  refine ⟨⟨a + j, hlt⟩, by simp, by simp; omega, ?_⟩
  have hfin : (⟨(a + j) % k, Nat.mod_lt _ hk⟩ : Fin k) = ⟨a + j, hlt⟩ :=
   Fin.ext (Nat.mod_eq_of_lt hlt)
  rwa [← hfin]
 ·
  rintro ⟨r, har, hrb, hv⟩
  refine ⟨r.1 - a, by omega, ?_⟩
  have heq : (a + (r.1 - a)) % k = r.1 := by
   rw [show a + (r.1 - a) = r.1 by omega, Nat.mod_eq_of_lt r.2]
  have hfin : (⟨(a + (r.1 - a)) % k, Nat.mod_lt _ hk⟩ : Fin k) = r := Fin.ext heq
  rwa [hfin]
def qkw {V : Type} (k : ℕ) (hk : 0 < k) (I : Fin k → Set V) (c a : ℕ) : Set V :=
 qf2 k hk I c ((k - 1 - c) + a)
lemma zp {V : Type} {k : ℕ} (hk : 0 < k) (I : Fin k → Set V)
  {c a : ℕ} (hac : a < c) (hc : c < k) (v : V) :
  v ∈ qkw k hk I c a ↔ ∃ r : Fin k, (c ≤ r.1 ∨ r.1 < a) ∧ v ∈ I r := by
 rw [qkw, qep]
 constructor
 ·
  rintro ⟨j, hj, hv⟩
  by_cases hlt : c + j < k
  ·
   refine ⟨⟨c + j, hlt⟩, Or.inl (by simp), ?_⟩
   have hfin : (⟨(c + j) % k, Nat.mod_lt _ hk⟩ : Fin k) = ⟨c + j, hlt⟩ :=
    Fin.ext (Nat.mod_eq_of_lt hlt)
   rwa [← hfin]
  ·
   have q6f : c + j - k < a := by omega
   have qyh : c + j - k < k := by omega
   refine ⟨⟨c + j - k, qyh⟩, Or.inr q6f, ?_⟩
   have heq : (c + j) % k = c + j - k := by
    conv_lhs => rw [show c + j = (c + j - k) + k by omega]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt qyh]
   have hfin : (⟨(c + j) % k, Nat.mod_lt _ hk⟩ : Fin k) = ⟨c + j - k, qyh⟩ := Fin.ext heq
   rwa [← hfin]
 ·
  rintro ⟨r, hcr | hra, hv⟩
  ·
   refine ⟨r.1 - c, by omega, ?_⟩
   have heq : (c + (r.1 - c)) % k = r.1 := by
    rw [show c + (r.1 - c) = r.1 by omega, Nat.mod_eq_of_lt r.2]
   have hfin : (⟨(c + (r.1 - c)) % k, Nat.mod_lt _ hk⟩ : Fin k) = r := Fin.ext heq
   rwa [hfin]
  ·
   refine ⟨(k - c) + r.1, by omega, ?_⟩
   have heq : (c + ((k - c) + r.1)) % k = r.1 := by
    rw [show c + ((k - c) + r.1) = r.1 + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt r.2]
   have hfin : (⟨(c + ((k - c) + r.1)) % k, Nat.mod_lt _ hk⟩ : Fin k) = r := Fin.ext heq
   rwa [hfin]
lemma qel {V : Type} {G : SimpleGraph V} {k : ℕ} (hk : 0 < k)
  (I : Fin k → Set V)
  (zs : ∀ r : Fin k, ∃ u ∈ I r, ∃ v ∈ I ⟨(r.1 + 1) % k, Nat.mod_lt _ hk⟩, G.Adj u v)
  {a b : ℕ} (hab : a < b) (hb : b < k) :
  ∃ u ∈ seg k hk I a b, ∃ v ∈ I ⟨b, hb⟩, G.Adj u v := by
 let qhd : Fin k := ⟨b - 1, by omega⟩
 obtain ⟨u, hu, v, hv, huv⟩ := zs qhd
 have zad : u ∈ seg k hk I a b :=
  (q3 hk I hab hb u).mpr ⟨qhd, by dsimp [qhd]; omega, by dsimp [qhd]; omega, hu⟩
 have hfin : (⟨(qhd.1 + 1) % k, Nat.mod_lt _ hk⟩ : Fin k) = ⟨b, hb⟩ := by
  apply Fin.ext; dsimp [qhd]
  rw [show b - 1 + 1 = b by omega, Nat.mod_eq_of_lt hb]
 rw [hfin] at hv
 exact ⟨u, zad, v, hv, huv⟩
lemma qhe {V : Type} {G : SimpleGraph V} {k : ℕ} (hk : 0 < k)
  (I : Fin k → Set V)
  (zs : ∀ r : Fin k, ∃ u ∈ I r, ∃ v ∈ I ⟨(r.1 + 1) % k, Nat.mod_lt _ hk⟩, G.Adj u v)
  {c a : ℕ} (hac : a < c) (hc : c < k) :
  ∃ u ∈ qkw k hk I c a, ∃ v ∈ I ⟨a, by omega⟩, G.Adj u v := by
 let qj7 : ℕ := if a = 0 then k - 1 else a - 1
 have zdz : qj7 < k := by dsimp [qj7]; split_ifs <;> omega
 let qhd : Fin k := ⟨qj7, zdz⟩
 obtain ⟨u, hu, v, hv, huv⟩ := zs qhd
 have q6g : u ∈ qkw k hk I c a := by
  refine (zp hk I hac hc u).mpr ⟨qhd, ?_, hu⟩
  dsimp [qhd, qj7]
  split_ifs with ha0
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)
 have hfin : (⟨(qhd.1 + 1) % k, Nat.mod_lt _ hk⟩ : Fin k) = ⟨a, by omega⟩ := by
  apply Fin.ext; dsimp [qhd, qj7]
  split_ifs with ha0
  · rw [ha0, show k - 1 + 1 = k by omega, Nat.mod_self]
  · rw [show a - 1 + 1 = a by omega, Nat.mod_eq_of_lt (by omega)]
 rw [hfin] at hv
 exact ⟨u, q6g, v, hv, huv⟩
lemma qgc {V : Type} {G : SimpleGraph V} {x y : V} (hadj : G.Adj x y)
  {k : ℕ} (hk3 : 3 ≤ k) (I : Fin k → Set V)
  (qda : ∀ r : Fin k, x ∉ I r ∧ y ∉ I r)
  (qei : ∀ r s : Fin k, r ≠ s → Disjoint (I r) (I s))
  (qam : ∀ r : Fin k, (G.induce (I r)).Connected)
  (zs : ∀ r : Fin k, ∃ u ∈ I r, ∃ v ∈ I ⟨(r.1 + 1) % k, Nat.mod_lt _ (by omega)⟩, G.Adj u v)
  (qkc qkd qh7 : Fin k) (h12 : qkc.1 < qkd.1) (h23 : qkd.1 < qh7.1)
  (hx1 : ∃ u ∈ I qkc, G.Adj x u) (hy1 : ∃ u ∈ I qkc, G.Adj y u)
  (hx2 : ∃ u ∈ I qkd, G.Adj x u) (hy2 : ∃ u ∈ I qkd, G.Adj y u)
  (hx3 : ∃ u ∈ I qh7, G.Adj x u) (hy3 : ∃ u ∈ I qh7, G.Adj y u) :
  IsMinor K5 G := by
 have hk0 : 0 < k := by omega
 have h13 : qkc.1 < qh7.1 := lt_trans h12 h23
 let qua := seg k hk0 I qkc.1 qkd.1
 let qub := seg k hk0 I qkd.1 qh7.1
 let quc := qkw k hk0 I qh7.1 qkc.1
 have qd7 : I qkc ⊆ qua := fun v hv =>
  (q3 hk0 I h12 qkd.2 v).mpr ⟨qkc, le_rfl, h12, hv⟩
 have qd8 : I qkd ⊆ qub := fun v hv =>
  (q3 hk0 I h23 qh7.2 v).mpr ⟨qkd, le_rfl, h23, hv⟩
 have qd9 : I qh7 ⊆ quc := fun v hv =>
  (zp hk0 I h13 qh7.2 v).mpr ⟨qh7, Or.inl le_rfl, hv⟩
 have qj8 : x ∉ qua ∧ y ∉ qua := by
  constructor <;> intro h
  · obtain ⟨r, _, _, hr⟩ := (q3 hk0 I h12 qkd.2 x).mp h; exact (qda r).1 hr
  · obtain ⟨r, _, _, hr⟩ := (q3 hk0 I h12 qkd.2 y).mp h; exact (qda r).2 hr
 have qj9 : x ∉ qub ∧ y ∉ qub := by
  constructor <;> intro h
  · obtain ⟨r, _, _, hr⟩ := (q3 hk0 I h23 qh7.2 x).mp h; exact (qda r).1 hr
  · obtain ⟨r, _, _, hr⟩ := (q3 hk0 I h23 qh7.2 y).mp h; exact (qda r).2 hr
 have qka : x ∉ quc ∧ y ∉ quc := by
  constructor <;> intro h
  · obtain ⟨r, _, hr⟩ := (zp hk0 I h13 qh7.2 x).mp h; exact (qda r).1 hr
  · obtain ⟨r, _, hr⟩ := (zp hk0 I h13 qh7.2 y).mp h; exact (qda r).2 hr
 have qm9 : Disjoint qua qub := by
  rw [Set.disjoint_left]; intro v hv1 hv2
  obtain ⟨r, _, hr2, hvr⟩ := (q3 hk0 I h12 qkd.2 v).mp hv1
  obtain ⟨s, hs1, _, hvs⟩ := (q3 hk0 I h23 qh7.2 v).mp hv2
  exact Set.disjoint_left.mp (qei r s (fun h => by subst h; omega)) hvr hvs
 have qna : Disjoint qua quc := by
  rw [Set.disjoint_left]; intro v hv1 hv3
  obtain ⟨r, hr1, hr2, hvr⟩ := (q3 hk0 I h12 qkd.2 v).mp hv1
  obtain ⟨s, hs, hvs⟩ := (zp hk0 I h13 qh7.2 v).mp hv3
  exact Set.disjoint_left.mp (qei r s (fun h => by subst h; omega)) hvr hvs
 have qnb : Disjoint qub quc := by
  rw [Set.disjoint_left]; intro v hv2 hv3
  obtain ⟨r, hr1, hr2, hvr⟩ := (q3 hk0 I h23 qh7.2 v).mp hv2
  obtain ⟨s, hs, hvs⟩ := (zp hk0 I h13 qh7.2 v).mp hv3
  exact Set.disjoint_left.mp (qei r s (fun h => by subst h; omega)) hvr hvs
 let B : Fin 5 → Set V
  | 0 => {x}
  | 1 => {y}
  | 2 => qua
  | 3 => qub
  | 4 => quc
 have qem : ∀ z : V, (G.induce ({z} : Set V)).Connected := fun z => by
  have : Nonempty ({z} : Set V) := ⟨⟨z, rfl⟩⟩
  exact ⟨fun a b => by
   have ha : a = ⟨z, rfl⟩ := Subtype.ext a.2
   have hb : b = ⟨z, rfl⟩ := Subtype.ext b.2
   rw [ha, hb]⟩
 obtain ⟨ux1, hux1, hax1⟩ := hx1
 obtain ⟨uy1, huy1, hay1⟩ := hy1
 obtain ⟨ux2, hux2, hax2⟩ := hx2
 obtain ⟨uy2, huy2, hay2⟩ := hy2
 obtain ⟨ux3, hux3, hax3⟩ := hx3
 obtain ⟨uy3, huy3, hay3⟩ := hy3
 obtain ⟨c12, hc12, d12, hd12, hadj12⟩ := qel hk0 I zs h12 qkd.2
 obtain ⟨c23, hc23, d23, hd23, hadj23⟩ := qel hk0 I zs h23 qh7.2
 obtain ⟨c31, hc31, d31, hd31, hadj31⟩ := qhe hk0 I zs h13 qh7.2
 refine ⟨B, ?_, ?_, ?_, ?_⟩
 ·
  intro i
  fin_cases i
  · exact ⟨x, rfl⟩
  · exact ⟨y, rfl⟩
  · exact ⟨ux1, qd7 hux1⟩
  · exact ⟨ux2, qd8 hux2⟩
  · exact ⟨ux3, qd9 hux3⟩
 ·
  intro i j hij
  have qis : x ≠ y := hadj.ne
  fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
  all_goals first
   | exact Set.disjoint_singleton_left.mpr (fun h => qis h)
   | exact Set.disjoint_singleton_left.mpr (fun h => qis h.symm)
   | exact Set.disjoint_singleton_left.mpr qj8.1
   | exact Set.disjoint_singleton_right.mpr qj8.1
   | exact Set.disjoint_singleton_left.mpr qj8.2
   | exact Set.disjoint_singleton_right.mpr qj8.2
   | exact Set.disjoint_singleton_left.mpr qj9.1
   | exact Set.disjoint_singleton_right.mpr qj9.1
   | exact Set.disjoint_singleton_left.mpr qj9.2
   | exact Set.disjoint_singleton_right.mpr qj9.2
   | exact Set.disjoint_singleton_left.mpr qka.1
   | exact Set.disjoint_singleton_right.mpr qka.1
   | exact Set.disjoint_singleton_left.mpr qka.2
   | exact Set.disjoint_singleton_right.mpr qka.2
   | exact qm9 | exact qm9.symm
   | exact qna | exact qna.symm
   | exact qnb | exact qnb.symm
 ·
  intro i
  fin_cases i
  · exact qem x
  · exact qem y
  · exact qak hk0 I qam zs qkc.1 (qkd.1 - 1 - qkc.1)
  · exact qak hk0 I qam zs qkd.1 (qh7.1 - 1 - qkd.1)
  · exact qak hk0 I qam zs qh7.1 ((k - 1 - qh7.1) + qkc.1)
 ·
  intro i j hij
  have zae : i ≠ j := hij.ne
  fin_cases i <;> fin_cases j <;> try exact (zae rfl).elim
  · exact ⟨x, rfl, y, rfl, hadj⟩
  · exact ⟨x, rfl, ux1, qd7 hux1, hax1⟩
  · exact ⟨x, rfl, ux2, qd8 hux2, hax2⟩
  · exact ⟨x, rfl, ux3, qd9 hux3, hax3⟩
  · exact ⟨y, rfl, x, rfl, hadj.symm⟩
  · exact ⟨y, rfl, uy1, qd7 huy1, hay1⟩
  · exact ⟨y, rfl, uy2, qd8 huy2, hay2⟩
  · exact ⟨y, rfl, uy3, qd9 huy3, hay3⟩
  · exact ⟨ux1, qd7 hux1, x, rfl, hax1.symm⟩
  · exact ⟨uy1, qd7 huy1, y, rfl, hay1.symm⟩
  · exact ⟨c12, hc12, d12, qd8 hd12, hadj12⟩
  · exact ⟨d31, qd7 hd31, c31, hc31, hadj31.symm⟩
  · exact ⟨ux2, qd8 hux2, x, rfl, hax2.symm⟩
  · exact ⟨uy2, qd8 huy2, y, rfl, hay2.symm⟩
  · exact ⟨d12, qd8 hd12, c12, hc12, hadj12.symm⟩
  · exact ⟨c23, hc23, d23, qd9 hd23, hadj23⟩
  · exact ⟨ux3, qd9 hux3, x, rfl, hax3.symm⟩
  · exact ⟨uy3, qd9 huy3, y, rfl, hay3.symm⟩
  · exact ⟨c31, hc31, d31, qd7 hd31, hadj31⟩
  · exact ⟨d23, qd9 hd23, c23, hc23, hadj23.symm⟩
lemma qf3 {V : Type} {G : SimpleGraph V} {x y : V} (hadj : G.Adj x y)
  {k : ℕ} (hk3 : 3 ≤ k) (I : Fin k → Set V)
  (qda : ∀ r : Fin k, x ∉ I r ∧ y ∉ I r)
  (qei : ∀ r s : Fin k, r ≠ s → Disjoint (I r) (I s))
  (qam : ∀ r : Fin k, (G.induce (I r)).Connected)
  (zs : ∀ r : Fin k, ∃ u ∈ I r, ∃ v ∈ I ⟨(r.1 + 1) % k, Nat.mod_lt _ (by omega)⟩, G.Adj u v)
  (qg0 qe1 qe2 qev : Fin k) (h12 : qg0.1 < qe1.1) (h23 : qe1.1 < qe2.1) (h34 : qe2.1 < qev.1)
  (hx1 : ∃ u ∈ I qg0, G.Adj x u) (hy2 : ∃ u ∈ I qe1, G.Adj y u)
  (hx3 : ∃ u ∈ I qe2, G.Adj x u) (hy4 : ∃ u ∈ I qev, G.Adj y u) :
  IsMinor K33 G := by
 have hk0 : 0 < k := by omega
 have h14 : qg0.1 < qev.1 := lt_trans (lt_trans h12 h23) h34
 let qua := seg k hk0 I qg0.1 qe1.1
 let qub := seg k hk0 I qe1.1 qe2.1
 let quc := seg k hk0 I qe2.1 qev.1
 let q6h := qkw k hk0 I qev.1 qg0.1
 have qd7 : I qg0 ⊆ qua := fun v hv =>
  (q3 hk0 I h12 qe1.2 v).mpr ⟨qg0, le_rfl, h12, hv⟩
 have qd8 : I qe1 ⊆ qub := fun v hv =>
  (q3 hk0 I h23 qe2.2 v).mpr ⟨qe1, le_rfl, h23, hv⟩
 have qd9 : I qe2 ⊆ quc := fun v hv =>
  (q3 hk0 I h34 qev.2 v).mpr ⟨qe2, le_rfl, h34, hv⟩
 have qnc : I qev ⊆ q6h := fun v hv =>
  (zp hk0 I h14 qev.2 v).mpr ⟨qev, Or.inl le_rfl, hv⟩
 have qj8 : x ∉ qua ∧ y ∉ qua := by
  constructor <;> intro h
  · obtain ⟨r, _, _, hr⟩ := (q3 hk0 I h12 qe1.2 x).mp h; exact (qda r).1 hr
  · obtain ⟨r, _, _, hr⟩ := (q3 hk0 I h12 qe1.2 y).mp h; exact (qda r).2 hr
 have qj9 : x ∉ qub ∧ y ∉ qub := by
  constructor <;> intro h
  · obtain ⟨r, _, _, hr⟩ := (q3 hk0 I h23 qe2.2 x).mp h; exact (qda r).1 hr
  · obtain ⟨r, _, _, hr⟩ := (q3 hk0 I h23 qe2.2 y).mp h; exact (qda r).2 hr
 have qka : x ∉ quc ∧ y ∉ quc := by
  constructor <;> intro h
  · obtain ⟨r, _, _, hr⟩ := (q3 hk0 I h34 qev.2 x).mp h; exact (qda r).1 hr
  · obtain ⟨r, _, _, hr⟩ := (q3 hk0 I h34 qev.2 y).mp h; exact (qda r).2 hr
 have qud : x ∉ q6h ∧ y ∉ q6h := by
  constructor <;> intro h
  · obtain ⟨r, _, hr⟩ := (zp hk0 I h14 qev.2 x).mp h; exact (qda r).1 hr
  · obtain ⟨r, _, hr⟩ := (zp hk0 I h14 qev.2 y).mp h; exact (qda r).2 hr
 have qm9 : Disjoint qua qub := by
  rw [Set.disjoint_left]; intro v hv1 hv2
  obtain ⟨r, _, _, hvr⟩ := (q3 hk0 I h12 qe1.2 v).mp hv1
  obtain ⟨s, _, _, hvs⟩ := (q3 hk0 I h23 qe2.2 v).mp hv2
  exact Set.disjoint_left.mp (qei r s (fun h => by subst h; omega)) hvr hvs
 have qna : Disjoint qua quc := by
  rw [Set.disjoint_left]; intro v hv1 hv3
  obtain ⟨r, _, _, hvr⟩ := (q3 hk0 I h12 qe1.2 v).mp hv1
  obtain ⟨s, _, _, hvs⟩ := (q3 hk0 I h34 qev.2 v).mp hv3
  exact Set.disjoint_left.mp (qei r s (fun h => by subst h; omega)) hvr hvs
 have qyi : Disjoint qua q6h := by
  rw [Set.disjoint_left]; intro v hv1 hv4
  obtain ⟨r, _, _, hvr⟩ := (q3 hk0 I h12 qe1.2 v).mp hv1
  obtain ⟨s, _, hvs⟩ := (zp hk0 I h14 qev.2 v).mp hv4
  exact Set.disjoint_left.mp (qei r s (fun h => by subst h; omega)) hvr hvs
 have qnb : Disjoint qub quc := by
  rw [Set.disjoint_left]; intro v hv2 hv3
  obtain ⟨r, _, _, hvr⟩ := (q3 hk0 I h23 qe2.2 v).mp hv2
  obtain ⟨s, _, _, hvs⟩ := (q3 hk0 I h34 qev.2 v).mp hv3
  exact Set.disjoint_left.mp (qei r s (fun h => by subst h; omega)) hvr hvs
 have qyj : Disjoint qub q6h := by
  rw [Set.disjoint_left]; intro v hv2 hv4
  obtain ⟨r, _, _, hvr⟩ := (q3 hk0 I h23 qe2.2 v).mp hv2
  obtain ⟨s, _, hvs⟩ := (zp hk0 I h14 qev.2 v).mp hv4
  exact Set.disjoint_left.mp (qei r s (fun h => by subst h; omega)) hvr hvs
 have qyk : Disjoint quc q6h := by
  rw [Set.disjoint_left]; intro v hv3 hv4
  obtain ⟨r, _, _, hvr⟩ := (q3 hk0 I h34 qev.2 v).mp hv3
  obtain ⟨s, _, hvs⟩ := (zp hk0 I h14 qev.2 v).mp hv4
  exact Set.disjoint_left.mp (qei r s (fun h => by subst h; omega)) hvr hvs
 let B : Fin 3 ⊕ Fin 3 → Set V
  | Sum.inl 0 => {x}
  | Sum.inl 1 => qub
  | Sum.inl 2 => q6h
  | Sum.inr 0 => {y}
  | Sum.inr 1 => qua
  | Sum.inr 2 => quc
 have qem : ∀ z : V, (G.induce ({z} : Set V)).Connected := fun z => by
  have : Nonempty ({z} : Set V) := ⟨⟨z, rfl⟩⟩
  exact ⟨fun a b => by
   have ha : a = ⟨z, rfl⟩ := Subtype.ext a.2
   have hb : b = ⟨z, rfl⟩ := Subtype.ext b.2
   rw [ha, hb]⟩
 obtain ⟨ux1, hux1, hax1⟩ := hx1
 obtain ⟨uy2, huy2, hay2⟩ := hy2
 obtain ⟨ux3, hux3, hax3⟩ := hx3
 obtain ⟨uy4, huy4, hay4⟩ := hy4
 obtain ⟨c12, hc12, d12, hd12, hadj12⟩ := qel hk0 I zs h12 qe1.2
 obtain ⟨c23, hc23, d23, hd23, hadj23⟩ := qel hk0 I zs h23 qe2.2
 obtain ⟨c34, hc34, d34, hd34, hadj34⟩ := qel hk0 I zs h34 qev.2
 obtain ⟨c41, hc41, d41, hd41, hadj41⟩ := qhe hk0 I zs h14 qev.2
 refine ⟨B, ?_, ?_, ?_, ?_⟩
 ·
  rintro (a | b)
  ·
   fin_cases a
   · exact ⟨x, rfl⟩
   · exact ⟨uy2, qd8 huy2⟩
   · exact ⟨uy4, qnc huy4⟩
  ·
   fin_cases b
   · exact ⟨y, rfl⟩
   · exact ⟨ux1, qd7 hux1⟩
   · exact ⟨ux3, qd9 hux3⟩
 ·
  have qis : x ≠ y := hadj.ne
  rintro (a | a) (b | b) hab
  ·
   fin_cases a <;> fin_cases b <;> try exact (hab rfl).elim
   all_goals first
    | exact Set.disjoint_singleton_left.mpr qj9.1
    | exact Set.disjoint_singleton_right.mpr qj9.1
    | exact Set.disjoint_singleton_left.mpr qud.1
    | exact Set.disjoint_singleton_right.mpr qud.1
    | exact qyj | exact qyj.symm
  ·
   fin_cases a <;> fin_cases b
   all_goals first
    | exact Set.disjoint_singleton_left.mpr (fun h => qis h)
    | exact Set.disjoint_singleton_left.mpr qj8.1
    | exact Set.disjoint_singleton_left.mpr qka.1
    | exact Set.disjoint_singleton_right.mpr qj9.2
    | exact Set.disjoint_singleton_right.mpr qud.2
    | exact qm9.symm | exact qnb | exact qyi.symm | exact qyk.symm
  ·
   fin_cases a <;> fin_cases b
   all_goals first
    | exact Set.disjoint_singleton_left.mpr (fun h => qis h.symm)
    | exact Set.disjoint_singleton_right.mpr qj8.1
    | exact Set.disjoint_singleton_right.mpr qka.1
    | exact Set.disjoint_singleton_left.mpr qj9.2
    | exact Set.disjoint_singleton_left.mpr qud.2
    | exact qm9 | exact qnb.symm | exact qyi | exact qyk
  ·
   fin_cases a <;> fin_cases b <;> try exact (hab rfl).elim
   all_goals first
    | exact Set.disjoint_singleton_left.mpr qj8.2
    | exact Set.disjoint_singleton_right.mpr qj8.2
    | exact Set.disjoint_singleton_left.mpr qka.2
    | exact Set.disjoint_singleton_right.mpr qka.2
    | exact qna | exact qna.symm
 ·
  rintro (a | b)
  ·
   fin_cases a
   · exact qem x
   · exact qak hk0 I qam zs qe1.1 (qe2.1 - 1 - qe1.1)
   · exact qak hk0 I qam zs qev.1 ((k - 1 - qev.1) + qg0.1)
  ·
   fin_cases b
   · exact qem y
   · exact qak hk0 I qam zs qg0.1 (qe1.1 - 1 - qg0.1)
   · exact qak hk0 I qam zs qe2.1 (qev.1 - 1 - qe2.1)
 ·
  rintro (a | a) (b | b) hab
  · simp [K33] at hab
  ·
   fin_cases a <;> fin_cases b
   · exact ⟨x, rfl, y, rfl, hadj⟩
   · exact ⟨x, rfl, ux1, qd7 hux1, hax1⟩
   · exact ⟨x, rfl, ux3, qd9 hux3, hax3⟩
   · exact ⟨uy2, qd8 huy2, y, rfl, hay2.symm⟩
   · exact ⟨d12, qd8 hd12, c12, hc12, hadj12.symm⟩
   · exact ⟨c23, hc23, d23, qd9 hd23, hadj23⟩
   · exact ⟨uy4, qnc huy4, y, rfl, hay4.symm⟩
   · exact ⟨c41, hc41, d41, qd7 hd41, hadj41⟩
   · exact ⟨d34, qnc hd34, c34, hc34, hadj34.symm⟩
  ·
   fin_cases a <;> fin_cases b
   · exact ⟨y, rfl, x, rfl, hadj.symm⟩
   · exact ⟨y, rfl, uy2, qd8 huy2, hay2⟩
   · exact ⟨y, rfl, uy4, qnc huy4, hay4⟩
   · exact ⟨ux1, qd7 hux1, x, rfl, hax1.symm⟩
   · exact ⟨c12, hc12, d12, qd8 hd12, hadj12⟩
   · exact ⟨d41, qd7 hd41, c41, hc41, hadj41.symm⟩
   · exact ⟨ux3, qd9 hux3, x, rfl, hax3.symm⟩
   · exact ⟨d23, qd9 hd23, c23, hc23, hadj23.symm⟩
   · exact ⟨c34, hc34, d34, qnc hd34, hadj34⟩
  · simp [K33] at hab
end
end Wagner
namespace FaryProof.DartMap
noncomputable section
open scoped Classical
open FaryProof.PermCycles
private lemma qby {A : Type} [Fintype A] (π : Equiv.Perm A)
  {a b : A} {P : ℕ} (hP : 0 < P) (hper : (π ^ P) a = a) (hs : π.SameCycle a b) :
  ∃ j < P, (π ^ j) a = b := by
 obtain ⟨n, _, hn⟩ := q2 π hs
 have hmul : ∀ q : ℕ, (π ^ (P * q)) a = a := by
  intro q; induction q with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hper, ih]
 refine ⟨n % P, Nat.mod_lt n hP, ?_⟩
 rw [← hn]
 conv_rhs => rw [← Nat.div_add_mod n P, add_comm, pow_add, Equiv.Perm.mul_apply, hmul]
def qcj {D : Type} (M : DartMap D) (qe qq : D) : DartMap (Option (Option D)) where
 α := (M.qg qe qq).α
 σ := qc (qc M.σ qe) (some qq) * Equiv.swap none (some none)
 α_sq := (M.qg qe qq).α_sq
 α_ne := (M.qg qe qq).α_ne
lemma qf4 {D : Type} (M : DartMap D) (qe qq : D) (hne : qe ≠ qq) :
  (M.qcj qe qq).φ = qc (qc M.φ qe) (some qq) := by
 apply Equiv.ext; intro o
 rcases o with _ | (_ | x)
 · simp [φ, qcj, qg, qc]
 · simp [φ, qcj, qg, qc, hne]
 ·
  change (qc (qc M.σ qe) (some qq))
   (Equiv.swap none (some none) (some (some (M.α x)))) =
   (qc (qc M.φ qe) (some qq)) (some (some x))
  have hsw : Equiv.swap (none : Option (Option D)) (some none) (some (some (M.α x))) =
    some (some (M.α x)) := Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
  rw [hsw]
  dsimp only [qc]
  by_cases h1 : M.σ (M.α x) = qe
  ·
   have hφ1 : M.φ x = qe := h1
   simp [h1, hφ1]
  ·
   have hφ1 : M.φ x ≠ qe := h1
   by_cases h2 : M.σ (M.α x) = qq
   ·
    have hφ2 : M.φ x = qq := h2
    simp [h2, hφ2]
   ·
    have hφ2 : M.φ x ≠ qq := h2
    simp [h1, hφ1, h2, hφ2]; rfl
lemma qs1 {D : Type} [Fintype D] (M : DartMap D) (qe qq : D) :
  (M.qcj qe qq).E = M.E + 1 := by
 have h1 := M.qad
 have h2 := (M.qcj qe qq).qad
 have qdu : Fintype.card (Option (Option D)) = Fintype.card D + 2 := by simp
 omega
lemma qs2 {D : Type} [Fintype D] (M : DartMap D) (qe qq : D) (hne : qe ≠ qq) :
  (M.qcj qe qq).F = M.F := by
 change qp (M.qcj qe qq).φ = qp M.φ
 rw [M.qf4 qe qq hne, zc, zc]
lemma qs3 {D : Type} [Fintype D] (M : DartMap D) (qe qq : D)
  (_hne : qe ≠ qq) (hsrc : M.src qe = M.src qq) :
  (M.qcj qe qq).V = M.V + 1 := by
 change qp (qc (qc M.σ qe) (some qq) * Equiv.swap none (some none)) =
  qp M.σ + 1
 let π := qc (qc M.σ qe) (some qq)
 have qbz : π.SameCycle none (some none) := by
  have h1 : π.SameCycle none (some (some qq)) := q1 _ (some qq)
  have h2 : π.SameCycle (some none) (some (some qe)) := by
   rw [qn]
   exact q1 M.σ qe
  have h12 : π.SameCycle (some (some qq)) (some (some qe)) := by
   rw [qn, qn]
   exact ((qa M.σ qe qq).mp hsrc).symm
  exact (h1.trans h12).trans h2.symm
 have hinc := zi π (by simp) qbz
 have hπ : qp π = qp M.σ := by
  dsimp [π]; rw [zc, zc]
 rw [← hπ]
 convert hinc.symm
lemma qij {D : Type} [Fintype D] (M : DartMap D)
  (hg0 : M.qj) (zl : M.zf)
  (qe : D) {qbd : ℕ} (qpp : 1 ≤ qbd) (que : qbd < M.qs (M.src qe)) :
  let qq := (M.σ ^ qbd) qe
  let M' := M.qcj qe qq
  let z := M.src qe
  M'.qj ∧ M'.zf ∧ M'.V = M.V + 1 ∧
  ∃ (ι : { u : M.Vert // u ≠ z } → M'.Vert),
   Function.Injective ι ∧
   M'.src none ≠ M'.src (some none) ∧
   (∀ u, ι u ≠ M'.src none ∧ ι u ≠ M'.src (some none)) ∧
   (∀ v : M'.Vert, v = M'.src none ∨ v = M'.src (some none) ∨ ∃ u, v = ι u) ∧
   (∀ x : D, (hx : M.src x ≠ z) → M'.src (some (some x)) = ι ⟨M.src x, hx⟩) ∧
   M'.graph.Adj (M'.src none) (M'.src (some none)) ∧
   (∀ u : { u : M.Vert // u ≠ z }, M'.graph.Adj (M'.src none) (ι u) ↔
    ∃ r < qbd, u.1 = M.dst ((M.σ ^ r) qe)) ∧
   (∀ u : { u : M.Vert // u ≠ z }, M'.graph.Adj (M'.src (some none)) (ι u) ↔
    ∃ r, qbd ≤ r ∧ r < M.qs (M.src qe) ∧ u.1 = M.dst ((M.σ ^ r) qe)) ∧
   (∀ u v : { u : M.Vert // u ≠ z }, M'.graph.Adj (ι u) (ι v) ↔ M.graph.Adj u.1 v.1) := by
 let z := M.src qe
 let k := M.qs (M.src qe)
 change qbd < k at que
 let d : ℕ → D := fun r => (M.σ ^ r) qe
 let w : ℕ → M.Vert := fun r => M.dst (d r)
 let qq := d qbd
 let M' := M.qcj qe qq
 have qiz : qe ≠ qq := fun h => by
  change (M.σ ^ 0) qe = (M.σ ^ qbd) qe at h
  have := (M.ql qe (by omega) que).mp h; omega
 have qch : ∀ r, M.src (d r) = z := fun r => M.q4 r qe
 have zw : ∀ r, w r ≠ z := fun r h => zl.1 (d r) ((qch r).trans h.symm)
 let x' := M'.src none
 let y' := M'.src (some none)
 have qpn : M'.σ none = some (some (d 0)) := by
  change (qc (qc M.σ qe) (some qq))
   (Equiv.swap none (some none) none) = some (some qe)
  simp [qc, qiz]
 have qb8 : M'.σ (some none) = some (some (d qbd)) := by
  change (qc (qc M.σ qe) (some qq))
   (Equiv.swap none (some none) (some none)) = some (some qq)
  simp [qc]
 have qrn : ∀ x : D, M'.σ (some (some x)) =
   if M.σ x = qe then some none else if M.σ x = qq then none else some (some (M.σ x)) := by
  intro x
  change (qc (qc M.σ qe) (some qq))
   (Equiv.swap none (some none) (some (some x))) = _
  have hsw : Equiv.swap (none : Option (Option D)) (some none) (some (some x)) = some (some x) :=
   Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
  rw [hsw]; dsimp only [qc]
  by_cases h1 : M.σ x = qe
  · simp [h1]
  · by_cases h2 : M.σ x = qq <;> simp [h1, h2, qiz.symm]
 have qyl : ∀ r < qbd, (M'.σ ^ (r + 1)) none = some (some (d r)) := by
  intro r; induction r with
  | zero => intro _; simpa using qpn
  | succ r ih =>
   intro hr
   rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), qrn]
   have h1 : M.σ (d r) = d (r + 1) := by simp [d, pow_succ', Equiv.Perm.mul_apply]
   have hne1 : d (r + 1) ≠ qe := fun h => by
    change (M.σ ^ (r + 1)) qe = (M.σ ^ 0) qe at h
    have := (M.ql qe (by omega) (by omega)).mp h; omega
   have hne2 : d (r + 1) ≠ qq := fun h => by
    have := (M.ql qe (by omega) que).mp h; omega
   simp [h1, hne1, hne2]
 have zaf : (M'.σ ^ (qbd + 1)) none = none := by
  rw [show qbd + 1 = (qbd - 1) + 1 + 1 by omega, pow_succ', Equiv.Perm.mul_apply,
   qyl (qbd - 1) (by omega), qrn]
  have h1 : M.σ (d (qbd - 1)) = qq := by
   change M.σ ((M.σ ^ (qbd - 1)) qe) = (M.σ ^ qbd) qe
   rw [← Equiv.Perm.mul_apply, ← pow_succ', show qbd - 1 + 1 = qbd by omega]
  simp [h1, qiz.symm]
 have qaq : ∀ o : Option (Option D),
   M'.src o = x' ↔ o = none ∨ ∃ r < qbd, o = some (some (d r)) := by
  intro o
  constructor
  ·
   intro ho
   have hs : M'.σ.SameCycle none o := ((qa M'.σ o none).mp ho).symm
   obtain ⟨j, hj, hjeq⟩ := qby M'.σ (by omega) zaf hs
   cases j with
   | zero => exact Or.inl hjeq.symm
   | succ r => exact Or.inr ⟨r, by omega, (qyl r (by omega)).symm.trans hjeq |>.symm⟩
  ·
   rintro (rfl | ⟨r, hr, rfl⟩)
   · rfl
   ·
    exact (qa M'.σ _ none).mpr
     (Equiv.Perm.SameCycle.symm ⟨(r + 1 : ℕ), qyl r hr⟩)
 have qym : ∀ j < k - qbd, (M'.σ ^ (j + 1)) (some none) = some (some (d (qbd + j))) := by
  intro j; induction j with
  | zero => intro _; simpa using qb8
  | succ j ih =>
   intro hj
   rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), qrn]
   have h1 : M.σ (d (qbd + j)) = d (qbd + j + 1) := by simp [d, pow_succ', Equiv.Perm.mul_apply]
   have hne1 : d (qbd + j + 1) ≠ qe := fun h => by
    change (M.σ ^ (qbd + j + 1)) qe = (M.σ ^ 0) qe at h
    have := (M.ql qe (by omega) (by omega)).mp h; omega
   have hne2 : d (qbd + j + 1) ≠ qq := fun h => by
    have := (M.ql qe (by omega) que).mp h; omega
   rw [show qbd + (j + 1) = qbd + j + 1 by omega]
   simp [h1, hne1, hne2]
 have zag : (M'.σ ^ (k - qbd + 1)) (some none) = some none := by
  rw [show k - qbd + 1 = (k - 1 - qbd) + 1 + 1 by omega, pow_succ', Equiv.Perm.mul_apply,
   qym (k - 1 - qbd) (by omega), show qbd + (k - 1 - qbd) = k - 1 by omega, qrn]
  have h1 : M.σ (d (k - 1)) = qe := by
   change M.σ ((M.σ ^ (k - 1)) qe) = qe
   rw [← Equiv.Perm.mul_apply, ← pow_succ', show k - 1 + 1 = k by omega]
   exact (M.qt qe).1
  simp [h1]
 have qaz : ∀ o : Option (Option D),
   M'.src o = y' ↔ o = some none ∨ ∃ r, qbd ≤ r ∧ r < k ∧ o = some (some (d r)) := by
  intro o
  constructor
  ·
   intro ho
   have hs : M'.σ.SameCycle (some none) o := ((qa M'.σ o (some none)).mp ho).symm
   obtain ⟨j, hj, hjeq⟩ := qby M'.σ (by omega) zag hs
   cases j with
   | zero => exact Or.inl hjeq.symm
   | succ s =>
    exact Or.inr ⟨qbd + s, by omega, by omega,
     ((qym s (by omega)).symm.trans hjeq).symm⟩
  ·
   rintro (rfl | ⟨r, hmr, hrk, rfl⟩)
   · rfl
   ·
    let t : ℕ := r - qbd + 1
    exact (qa M'.σ _ (some none)).mpr (Equiv.Perm.SameCycle.symm
     ⟨(t : ℤ), by
      rw [zpow_natCast]
      simpa [t, show qbd + (r - qbd) = r by omega] using qym (r - qbd) (by omega)⟩)
 have qis : x' ≠ y' := fun h => by
  rcases (qaq (some none)).mp h.symm with h1 | ⟨_, _, h2⟩
  · simp at h1
  · simp at h2
 have qob : ∀ (n : ℕ) (x : D), M.src x ≠ z →
   (M'.σ ^ n) (some (some x)) = some (some ((M.σ ^ n) x)) := by
  intro n; induction n with
  | zero => intro _ _; rfl
  | succ n ih =>
   intro x hx
   rw [pow_succ', Equiv.Perm.mul_apply, ih x hx, qrn]
   have qs0 : M.src (M.σ ((M.σ ^ n) x)) = M.src x :=
    (M.src_σ _).trans ((M.q4 n x).trans rfl)
   have hne1 : M.σ ((M.σ ^ n) x) ≠ qe := fun h => hx (qs0.symm.trans (h ▸ rfl))
   have hne2 : M.σ ((M.σ ^ n) x) ≠ qq := fun h => hx (qs0.symm.trans (h ▸ qch qbd))
   simp [hne1, hne2, pow_succ', Equiv.Perm.mul_apply]
 have qit : ∀ a b : D, M.src a ≠ z →
   (M'.src (some (some a)) = M'.src (some (some b)) ↔ M.src a = M.src b) := by
  intro a b ha
  dsimp only [DartMap.src]
  rw [qa, qa, qb, qb]
  constructor
  ·
   rintro ⟨n, hn⟩
   rw [qob n a ha] at hn
   exact ⟨n, Option.some.inj (Option.some.inj hn)⟩
  ·
   rintro ⟨n, hn⟩
   exact ⟨n, by rw [qob n a ha, hn]⟩
 let ι : { u : M.Vert // u ≠ z } → M'.Vert := fun u => M'.src (some (some (Quot.out u.1)))
 have qbv : ∀ (x : D) (hx : M.src x ≠ z), M'.src (some (some x)) = ι ⟨M.src x, hx⟩ := by
  intro x hx
  dsimp [ι]
  have hout : M.src (Quot.out (M.src x)) = M.src x := Quot.out_eq (M.src x)
  exact (qit x _ hx).mpr hout.symm
 have qeq : Function.Injective ι := by
  intro u v h
  have qro : M.src (Quot.out u.1) = u.1 := Quot.out_eq u.1
  have zah : M.src (Quot.out v.1) = v.1 := Quot.out_eq v.1
  have heq := (qit (Quot.out u.1) (Quot.out v.1) (qro.symm ▸ u.2)).mp h
  exact Subtype.ext (qro.symm.trans (heq.trans zah))
 have qap : ∀ u : { u : M.Vert // u ≠ z }, ι u ≠ x' ∧ ι u ≠ y' := by
  intro u
  have qro : M.src (Quot.out u.1) = u.1 := Quot.out_eq u.1
  constructor
  ·
   intro h
   rcases (qaq (some (some (Quot.out u.1)))).mp h with h1 | ⟨r, _, h2⟩
   · simp at h1
   · exact u.2 (qro.symm.trans ((Option.some.inj (Option.some.inj h2)) ▸ qch r))
  ·
   intro h
   rcases (qaz (some (some (Quot.out u.1)))).mp h with h1 | ⟨r, _, _, h2⟩
   · simp at h1
   · exact u.2 (qro.symm.trans ((Option.some.inj (Option.some.inj h2)) ▸ qch r))
 have qg7 : ∀ x : D, M.src x = z → ∃ r < k, x = d r := by
  intro x hx
  have hs : M.σ.SameCycle qe x := ((qa M.σ x qe).mp hx).symm
  obtain ⟨r, hr, hreq⟩ := qby M.σ (M.z8 _)
   (M.qt qe).1 hs
  exact ⟨r, hr, hreq.symm⟩
 have qr9 : ∀ v : M'.Vert, v = x' ∨ v = y' ∨ ∃ u, v = ι u := by
  intro v
  induction v using Quotient.ind with
  | _ o =>
   rcases o with _ | (_ | x)
   · exact Or.inl rfl
   · exact Or.inr (Or.inl rfl)
   ·
    by_cases hx : M.src x = z
    ·
     obtain ⟨r, hrk, rfl⟩ := qg7 x hx
     by_cases hrm : r < qbd
     · exact Or.inl ((qaq _).mpr (Or.inr ⟨r, hrm, rfl⟩))
     · exact Or.inr (Or.inl ((qaz _).mpr (Or.inr ⟨r, by omega, hrk, rfl⟩)))
    · exact Or.inr (Or.inr ⟨⟨M.src x, hx⟩, qbv x hx⟩)
 have qbe : ∀ x : D, M'.dst (some (some x)) = M'.src (some (some (M.α x))) := fun _ => rfl
 have qi1 : M'.graph.Adj x' y' := ⟨qis, none, rfl, rfl⟩
 have qm5 : ∀ u : { u : M.Vert // u ≠ z },
   M'.graph.Adj x' (ι u) ↔ ∃ r < qbd, u.1 = w r := by
  intro u
  constructor
  ·
   rintro ⟨_, o, hos, hod⟩
   rcases (qaq o).mp hos with rfl | ⟨r, hr, rfl⟩
   · exact ((qap u).2 hod.symm).elim
   ·
    rw [qbe, qbv (M.α (d r)) (zw r)] at hod
    exact ⟨r, hr, (congrArg Subtype.val (qeq hod)).symm⟩
  ·
   rintro ⟨r, hr, huw⟩
   refine ⟨(qap u).1.symm, some (some (d r)), (qaq _).mpr (Or.inr ⟨r, hr, rfl⟩), ?_⟩
   rw [qbe, qbv (M.α (d r)) (zw r)]
   exact congrArg ι (Subtype.ext huw.symm)
 have qs4 : ∀ u : { u : M.Vert // u ≠ z },
   M'.graph.Adj y' (ι u) ↔ ∃ r, qbd ≤ r ∧ r < k ∧ u.1 = w r := by
  intro u
  constructor
  ·
   rintro ⟨_, o, hos, hod⟩
   rcases (qaz o).mp hos with rfl | ⟨r, hmr, hrk, rfl⟩
   · exact ((qap u).1 hod.symm).elim
   ·
    rw [qbe, qbv (M.α (d r)) (zw r)] at hod
    exact ⟨r, hmr, hrk, (congrArg Subtype.val (qeq hod)).symm⟩
  ·
   rintro ⟨r, hmr, hrk, huw⟩
   refine ⟨(qap u).2.symm, some (some (d r)),
    (qaz _).mpr (Or.inr ⟨r, hmr, hrk, rfl⟩), ?_⟩
   rw [qbe, qbv (M.α (d r)) (zw r)]
   exact congrArg ι (Subtype.ext huw.symm)
 have qpq : ∀ u v : { u : M.Vert // u ≠ z },
   M'.graph.Adj (ι u) (ι v) ↔ M.graph.Adj u.1 v.1 := by
  intro u v
  constructor
  ·
   rintro ⟨hne, o, hos, hod⟩
   rcases o with _ | (_ | x)
   · exact ((qap u).1 hos.symm).elim
   · exact ((qap u).2 hos.symm).elim
   ·
    have hxs : M.src x ≠ z := fun h => by
     obtain ⟨r, hrk, rfl⟩ := qg7 x h
     by_cases hrm : r < qbd
     · exact (qap u).1 (hos.symm.trans ((qaq _).mpr (Or.inr ⟨r, hrm, rfl⟩)))
     · exact (qap u).2 (hos.symm.trans ((qaz _).mpr (Or.inr ⟨r, by omega, hrk, rfl⟩)))
    have hxd : M.dst x ≠ z := fun h => by
     obtain ⟨r, hrk, qku⟩ := qg7 (M.α x) h
     rw [qbe, qku] at hod
     by_cases hrm : r < qbd
     · exact (qap v).1 (hod.symm.trans ((qaq _).mpr (Or.inr ⟨r, hrm, rfl⟩)))
     · exact (qap v).2 (hod.symm.trans ((qaz _).mpr (Or.inr ⟨r, by omega, hrk, rfl⟩)))
    have hsu : M.src x = u.1 := congrArg Subtype.val (qeq ((qbv x hxs).symm.trans hos))
    have hdv : M.dst x = v.1 := congrArg Subtype.val (qeq ((qbv (M.α x) hxd).symm.trans hod))
    exact ⟨fun h => hne (congrArg ι (Subtype.ext h)), x, hsu, hdv⟩
  ·
   rintro ⟨hne, x, hxs, hxd⟩
   refine ⟨fun h => hne (congrArg Subtype.val (qeq h)), some (some x), ?_, ?_⟩
   · rw [qbv x (fun h => u.2 (hxs.symm.trans h))]; exact congrArg ι (Subtype.ext hxs)
   · rw [qbe, qbv (M.α x) (fun h => v.2 (hxd.symm.trans h))]; exact congrArg ι (Subtype.ext hxd)
 have qgh : M'.zf := by
  constructor
  ·
   intro o heq
   rcases o with _ | (_ | x)
   · exact qis heq
   · exact qis heq.symm
   ·
    by_cases hxs : M.src x = z
    ·
     have hxd : M.dst x ≠ z := fun h => zl.1 x (hxs.trans h.symm)
     rw [qbe, qbv (M.α x) hxd] at heq
     obtain ⟨r, hrk, rfl⟩ := qg7 x hxs
     by_cases hrm : r < qbd
     · exact (qap _).1 (heq.symm.trans ((qaq _).mpr (Or.inr ⟨r, hrm, rfl⟩)))
     · exact (qap _).2 (heq.symm.trans ((qaz _).mpr (Or.inr ⟨r, by omega, hrk, rfl⟩)))
    ·
     rw [qbv x hxs] at heq
     by_cases hxd : M.dst x = z
     ·
      obtain ⟨r, hrk, qku⟩ := qg7 (M.α x) hxd
      rw [qbe, qku] at heq
      by_cases hrm : r < qbd
      · exact (qap _).1 (heq.trans ((qaq _).mpr (Or.inr ⟨r, hrm, rfl⟩)))
      · exact (qap _).2 (heq.trans ((qaz _).mpr (Or.inr ⟨r, by omega, hrk, rfl⟩)))
     ·
      rw [qbe, qbv (M.α x) hxd] at heq
      exact zl.1 x (congrArg Subtype.val (qeq heq))
  ·
   intro qvh q0k hs hd
   by_cases hsx : M'.src qvh = x'
   ·
    rcases (qaq qvh).mp hsx with rfl | ⟨q1h, hr1, rfl⟩ <;>
    rcases (qaq q0k).mp (hs.symm.trans hsx) with rfl | ⟨q1i, hr2, rfl⟩
    · rfl
    ·
     rw [qbe, qbv (M.α (d q1i)) (zw q1i)] at hd
     exact ((qap _).2 hd.symm).elim
    ·
     rw [qbe, qbv (M.α (d q1h)) (zw q1h)] at hd
     exact ((qap _).2 hd).elim
    ·
     rw [qbe, qbe, qbv _ (zw q1h), qbv _ (zw q1i)] at hd
     have qmx : w q1h = w q1i := congrArg Subtype.val (qeq hd)
     have qku := Wagner.z2 M zl qe (by omega) (by omega) qmx
     rw [qku]
   ·
    by_cases hsy : M'.src qvh = y'
    ·
     rcases (qaz qvh).mp hsy with rfl | ⟨q1h, hm1, hr1, rfl⟩ <;>
     rcases (qaz q0k).mp (hs.symm.trans hsy) with rfl | ⟨q1i, hm2, hr2, rfl⟩
     · rfl
     ·
      rw [qbe, qbv (M.α (d q1i)) (zw q1i)] at hd
      exact ((qap _).1 hd.symm).elim
     ·
      rw [qbe, qbv (M.α (d q1h)) (zw q1h)] at hd
      exact ((qap _).1 hd).elim
     ·
      rw [qbe, qbe, qbv _ (zw q1h), qbv _ (zw q1i)] at hd
      have qmx : w q1h = w q1i := congrArg Subtype.val (qeq hd)
      have qku := Wagner.z2 M zl qe hr1 hr2 qmx
      rw [qku]
    ·
     rcases qr9 (M'.src qvh) with h1 | h2 | ⟨u, hu⟩
     · exact (hsx h1).elim
     · exact (hsy h2).elim
     ·
      have zai : ∃ qvd : D, qvh = some (some qvd) ∧ M.src qvd = u.1 := by
       rcases qvh with _ | (_ | qvd)
       · exact (hsx rfl).elim
       · exact (hsy rfl).elim
       ·
        have q6i : M.src qvd ≠ z := fun h => by
         obtain ⟨r, hrk, rfl⟩ := qg7 qvd h
         by_cases hrm : r < qbd
         · exact hsx ((qaq _).mpr (Or.inr ⟨r, hrm, rfl⟩))
         · exact hsy ((qaz _).mpr (Or.inr ⟨r, by omega, hrk, rfl⟩))
        exact ⟨qvd, rfl, congrArg Subtype.val (qeq ((qbv qvd q6i).symm.trans hu))⟩
      have zaj : ∃ quf : D, q0k = some (some quf) ∧ M.src quf = u.1 := by
       rcases q0k with _ | (_ | quf)
       · exact ((qap u).1 (hu.symm.trans hs)).elim
       · exact ((qap u).2 (hu.symm.trans hs)).elim
       ·
        have q6i : M.src quf ≠ z := fun h => by
         obtain ⟨r, hrk, rfl⟩ := qg7 quf h
         by_cases hrm : r < qbd
         · exact (qap u).1 (hu.symm.trans (hs.trans ((qaq _).mpr (Or.inr ⟨r, hrm, rfl⟩))))
         · exact (qap u).2 (hu.symm.trans (hs.trans ((qaz _).mpr (Or.inr ⟨r, by omega, hrk, rfl⟩))))
        exact ⟨quf, rfl, congrArg Subtype.val (qeq ((qbv quf q6i).symm.trans (hs.symm.trans hu)))⟩
      obtain ⟨qvd, rfl, hs1⟩ := zai
      obtain ⟨quf, rfl, hs2⟩ := zaj
      have q3p : M.dst qvd = M.dst quf := by
       by_cases hdz1 : M.dst qvd = z
       ·
        by_cases hdz2 : M.dst quf = z
        · exact hdz1.trans hdz2.symm
        ·
         exfalso
         rw [qbe, qbe, qbv (M.α quf) hdz2] at hd
         obtain ⟨r, hrk, qku⟩ := qg7 (M.α qvd) hdz1
         rw [qku] at hd
         by_cases hrm : r < qbd
         · exact (qap _).1 (hd.symm.trans ((qaq _).mpr (Or.inr ⟨r, hrm, rfl⟩)))
         · exact (qap _).2 (hd.symm.trans ((qaz _).mpr (Or.inr ⟨r, by omega, hrk, rfl⟩)))
       ·
        by_cases hdz2 : M.dst quf = z
        ·
         exfalso
         rw [qbe, qbe, qbv (M.α qvd) hdz1] at hd
         obtain ⟨r, hrk, qku⟩ := qg7 (M.α quf) hdz2
         rw [qku] at hd
         by_cases hrm : r < qbd
         · exact (qap _).1 (hd.trans ((qaq _).mpr (Or.inr ⟨r, hrm, rfl⟩)))
         · exact (qap _).2 (hd.trans ((qaz _).mpr (Or.inr ⟨r, by omega, hrk, rfl⟩)))
        ·
         rw [qbe, qbe, qbv _ hdz1, qbv _ hdz2] at hd
         exact congrArg Subtype.val (qeq hd)
      rw [zl.2 qvd quf (hs1.trans hs2.symm) q3p]
 let rep : M.Vert → M'.Vert := fun a => if ha : a = z then x' else ι ⟨a, ha⟩
 have q1j : ∀ {a b : M.Vert}, M.graph.Adj a b → M'.graph.Reachable (rep a) (rep b) := by
  intro a b hab
  by_cases haz : a = z
  ·
   subst haz
   have hbz : b ≠ z := hab.ne.symm
   dsimp only [rep]; rw [dif_pos rfl, dif_neg hbz]
   obtain ⟨r, hrk, hbr⟩ := (Wagner.qbx M zl qe b).mp hab
   by_cases hrm : r < qbd
   · exact ((qm5 ⟨b, hbz⟩).mpr ⟨r, hrm, hbr⟩).reachable
   ·
    exact qi1.reachable.trans
     (((qs4 ⟨b, hbz⟩).mpr ⟨r, by omega, hrk, hbr⟩).reachable)
  ·
   by_cases hbz : b = z
   ·
    subst hbz
    dsimp only [rep]; rw [dif_neg haz, dif_pos rfl]
    obtain ⟨r, hrk, har⟩ := (Wagner.qbx M zl qe a).mp hab.symm
    by_cases hrm : r < qbd
    · exact ((qm5 ⟨a, haz⟩).mpr ⟨r, hrm, har⟩).symm.reachable
    ·
     exact (((qs4 ⟨a, haz⟩).mpr ⟨r, by omega, hrk, har⟩).symm.reachable).trans
      qi1.symm.reachable
   ·
    dsimp only [rep]; rw [dif_neg haz, dif_neg hbz]
    exact ((qpq ⟨a, haz⟩ ⟨b, hbz⟩).mpr hab).reachable
 have qyn : ∀ {a b : M.Vert}, M.graph.Walk a b → M'.graph.Reachable (rep a) (rep b) := by
  intro a b wk; induction wk with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons h _ ih => exact (q1j h).trans ih
 have qcs : M'.z4 := by
  refine ⟨⟨none⟩, ?_⟩
  have : Nonempty M'.Vert := ⟨x'⟩
  have hr_x : ∀ v : M'.Vert, M'.graph.Reachable x' v := by
   intro v
   rcases qr9 v with rfl | rfl | ⟨u, rfl⟩
   · exact SimpleGraph.Reachable.refl _
   · exact qi1.reachable
   ·
    obtain ⟨wk⟩ := hg0.1.2.preconnected z u.1
    have hr := qyn wk
    dsimp only [rep] at hr
    rw [dif_pos rfl, dif_neg u.2] at hr
    exact hr
  exact ⟨fun a b => (hr_x a).symm.trans (hr_x b)⟩
 have qzd : M'.V = M.V + 1 := M.qs3 qe qq qiz (qch qbd).symm
 have q7c : M'.F = M.F := M.qs2 qe qq qiz
 have zff : M'.E = M.E + 1 := M.qs1 qe qq
 have hg0' : M'.qj := ⟨qcs, by have := hg0.2; omega⟩
 exact ⟨hg0', qgh, qzd, ι, qeq, qis, qap, qr9, qbv,
  qi1, qm5, qs4, qpq⟩
lemma qgt {D : Type} [Fintype D] (N : DartMap D)
  (hg0 : N.qj) (zl : N.zf) (hV3 : 3 ≤ N.V)
  (p q : D) (hφ2 : N.φ (N.φ p) = q)
  (qdo : N.src p ≠ N.src q) (qp7 : ¬ N.graph.Adj (N.src p) (N.src q)) :
  (N.qg p q).qj ∧
  (N.qg p q).zf ∧
  (N.qg p q).V = N.V ∧
  ∃ (ιV : N.Vert ≃ (N.qg p q).Vert),
   (∀ x : D, ιV (N.src x) = (N.qg p q).src (some (some x))) ∧
   (∀ u v : N.Vert, (N.qg p q).graph.Adj (ιV u) (ιV v) ↔
    N.graph.Adj u v ∨ (u = N.src p ∧ v = N.src q) ∨ (u = N.src q ∧ v = N.src p)) ∧
   (∀ a b c : D, N.φ a = b → N.φ b = c → b ≠ p → b ≠ q → c ≠ p → c ≠ q →
    (N.qg p q).φ ((N.qg p q).φ (some (some a))) = some (some c)) := by
 have q6j : (N.φ ^ 2) p = q := by simpa [pow_two, Equiv.Perm.mul_apply] using hφ2
 have hL3 : 3 ≤ N.qr (N.face p) := N.qb0 hg0.1 zl hV3 (N.face p)
 have q27 : p ≠ q := fun h => by
  have heq : (N.φ ^ 0) p = (N.φ ^ 2) p := by simpa [q6j] using h
  have := (N.qbj p (by omega) (by omega)).mp heq
  omega
 have qln : N.face p = N.face q := by rw [← q6j]; exact (N.ql3 2 p).symm
 obtain ⟨hg0', qgh, ιV, qea, _, _, q5k, _, _, _, _, _⟩ :=
  N.z0 p q hg0 zl qln q27 qdo qp7 (by omega) (by omega) q6j
 obtain ⟨_, _, _, _, _, _, _, qug, _⟩ :=
  N.qag p q hg0 q27 qln
 refine ⟨hg0', qgh, N.qcm p q, ιV, qea, q5k, ?_⟩
 intro a b c hab hbc hbp hbq hcp hcq
 have h1 : (N.qg p q).φ (some (some a)) = some (some b) := by
  rw [qug a]; simp [hab, hbp, hbq]
 have h2 : (N.qg p q).φ (some (some b)) = some (some c) := by
  rw [qug b]; simp [hbc, hcp, hcq]
 rw [h1, h2]
end
end FaryProof.DartMap
namespace Wagner
noncomputable section
open scoped Classical
open SimpleGraph OMA.S_wp_apex_graph FaryProof FaryProof.PermCycles FaryProof.DartMap
private lemma qdw (P : ℕ → Prop) (h0 : P 0) :
  ∀ T : ℕ, ¬ P T → ∃ t : ℕ, P t ∧ ¬ P (t + 1)
 | 0, hT => (hT h0).elim
 | T + 1, hT1 => by
  by_cases hT : P T
  · exact ⟨T, hT, hT1⟩
  · exact qdw P h0 T hT
lemma qgd {q4w q62 : Type} [Fintype q4w] [Fintype q62]
  {q0j : SimpleGraph q4w} {zd0 : SimpleGraph q62} (iso : q0j ≃g zd0) (k : ℕ)
  (hk : IsKVertexConnected q0j k) : IsKVertexConnected zd0 k := by
 refine ⟨by rw [← Fintype.card_congr iso.toEquiv]; exact hk.1, fun X hX => ?_⟩
 let zd1 : Finset q4w := X.image iso.symm
 have zd2 : zd1.card < k := Finset.card_image_le.trans_lt hX
 have qv2 := hk.2 zd1 zd2
 let zak : q0j.induce ((zd1 : Set q4w)ᶜ) ≃g zd0.induce ((X : Set q62)ᶜ) :=
  {
   toFun := fun u => ⟨iso u.1, fun hm => u.2 (Finset.mem_coe.mpr
    (Finset.mem_image.mpr ⟨iso u.1, Finset.mem_coe.mp hm, iso.left_inv u.1⟩))⟩
   invFun := fun v => ⟨iso.symm v.1, fun hm => v.2 (by
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hm) with ⟨w, hwX, qmx⟩
    have hwv : w = v.1 := iso.symm.injective qmx
    exact Finset.mem_coe.mpr (hwv ▸ hwX))⟩
   left_inv := fun u => Subtype.ext (iso.left_inv u.1)
   right_inv := fun v => Subtype.ext (iso.right_inv v.1)
   map_rel_iff' := by
    intro a b
    exact iso.map_rel_iff }
 exact zak.connected_iff.mp qv2
lemma qcr {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {x y : V} (hadj : G.Adj x y)
  {vx vy : W} (hvxy : vx ≠ vy) (qi1 : H.Adj vx vy)
  (φ : { u : V // u ≠ x ∧ u ≠ y } → W)
  (qi2 : Function.Injective φ)
  (qiu : ∀ u, φ u ≠ vx ∧ φ u ≠ vy)
  (qr9 : ∀ w : W, w = vx ∨ w = vy ∨ ∃ u, w = φ u)
  (q28 : ∀ u, H.Adj vx (φ u) ↔ G.Adj x u.1)
  (q29 : ∀ u, H.Adj vy (φ u) ↔ G.Adj y u.1)
  (qpq : ∀ u v, H.Adj (φ u) (φ v) ↔ G.Adj u.1 v.1) :
  ∃ e : V ≃ W, ∀ p q : V, G.Adj p q ↔ H.Adj (e p) (e q) := by
 have hxy : x ≠ y := hadj.ne
 let f : V → W := fun p =>
  if hpx : p = x then vx else if hpy : p = y then vy else φ ⟨p, hpx, hpy⟩
 have hf_x : f x = vx := by simp [f]
 have hf_y : f y = vy := by simp [f, hxy.symm]
 have qe3 : ∀ (p : V) (hpx : p ≠ x) (hpy : p ≠ y), f p = φ ⟨p, hpx, hpy⟩ :=
  fun p hpx hpy => by simp [f, hpx, hpy]
 have qi9 : Function.Bijective f := by
  constructor
  ·
   intro p q hpq
   by_cases hpx : p = x
   ·
    subst p; rw [hf_x] at hpq
    by_cases hqx : q = x
    · exact hqx.symm
    ·
     by_cases hqy : q = y
     · subst q; rw [hf_y] at hpq; exact (hvxy hpq).elim
     · rw [qe3 q hqx hqy] at hpq; exact ((qiu _).1 hpq.symm).elim
   ·
    by_cases hpy : p = y
    ·
     subst p; rw [hf_y] at hpq
     by_cases hqx : q = x
     · subst q; rw [hf_x] at hpq; exact (hvxy hpq.symm).elim
     ·
      by_cases hqy : q = y
      · exact hqy.symm
      · rw [qe3 q hqx hqy] at hpq; exact ((qiu _).2 hpq.symm).elim
    ·
     rw [qe3 p hpx hpy] at hpq
     by_cases hqx : q = x
     · subst q; rw [hf_x] at hpq; exact ((qiu _).1 hpq).elim
     ·
      by_cases hqy : q = y
      · subst q; rw [hf_y] at hpq; exact ((qiu _).2 hpq).elim
      ·
       rw [qe3 q hqx hqy] at hpq
       exact congrArg Subtype.val (qi2 hpq)
  ·
   intro w
   rcases qr9 w with rfl | rfl | ⟨u, rfl⟩
   · exact ⟨x, hf_x⟩
   · exact ⟨y, hf_y⟩
   · exact ⟨u.1, qe3 u.1 u.2.1 u.2.2⟩
 refine ⟨Equiv.ofBijective f qi9, fun p q => ?_⟩
 change G.Adj p q ↔ H.Adj (f p) (f q)
 by_cases hpx : p = x
 ·
  subst p; rw [hf_x]
  by_cases hqx : q = x
  ·
   subst q; rw [hf_x]
   exact ⟨fun h => (G.loopless.irrefl _ h).elim, fun h => (H.loopless.irrefl _ h).elim⟩
  ·
   by_cases hqy : q = y
   · subst q; rw [hf_y]; exact ⟨fun _ => qi1, fun _ => hadj⟩
   · rw [qe3 q hqx hqy, q28]
 ·
  by_cases hpy : p = y
  ·
   subst p; rw [hf_y]
   by_cases hqx : q = x
   · subst q; rw [hf_x]; exact ⟨fun _ => qi1.symm, fun _ => hadj.symm⟩
   ·
    by_cases hqy : q = y
    ·
     subst q; rw [hf_y]
     exact ⟨fun h => (G.loopless.irrefl _ h).elim, fun h => (H.loopless.irrefl _ h).elim⟩
    · rw [qe3 q hqx hqy, q29]
  ·
   rw [qe3 p hpx hpy]
   by_cases hqx : q = x
   · subst q; rw [hf_x, H.adj_comm, q28, G.adj_comm]
   ·
    by_cases hqy : q = y
    · subst q; rw [hf_y, H.adj_comm, q29, G.adj_comm]
    · rw [qe3 q hqx hqy, qpq]
private def starVR {V D : Type} [Fintype D] (M : DartMap D) {y : V}
  (e : { u : V // u ≠ y } ≃ M.Vert) (qe : D) (r : Fin (M.qs (M.src qe))) : V :=
 (e.symm (M.dst ((M.σ ^ r.1) qe))).1
private def qa3 {V D : Type} [Fintype D] (G : SimpleGraph V) (M : DartMap D) {y : V}
  (e : { u : V // u ≠ y } ≃ M.Vert) (qe : D) (v : V) : Finset (Fin (M.qs (M.src qe))) :=
 Finset.univ.filter (fun r => G.Adj v (starVR M e qe r))
private lemma qal {V : Type} (G : SimpleGraph V) {x y : V} (hadj : G.Adj x y)
  (a b : V) (hax : a ≠ x) (hay : a ≠ y) (hbx : b ≠ x) (hby : b ≠ y) :
  (qa9 G x y hadj).Adj ⟨a, hay⟩ ⟨b, hby⟩ ↔ G.Adj a b := by
 let π := zd x y hadj.ne
 have hp : ∀ (u c : V) (hcx : c ≠ x) (hcy : c ≠ y), π u = ⟨c, hcy⟩ ↔ u = c := by
  intro u c hcx hcy; dsimp [π, zd]
  by_cases huy : u = y
  · subst u; rw [dif_pos rfl]; simp [Subtype.ext_iff, hcx.symm, hcy.symm]
  · rw [dif_neg huy]; simp [Subtype.ext_iff]
 constructor
 ·
  rintro ⟨_, u', w', hu', hw', huw⟩
  rwa [(hp u' a hax hay).mp hu', (hp w' b hbx hby).mp hw'] at huw
 ·
  intro hab
  exact ⟨fun h => hab.ne (congrArg Subtype.val h),
   a, b, (hp a a hax hay).mpr rfl, (hp b b hbx hby).mpr rfl, hab⟩
private lemma qdb {V : Type} (G : SimpleGraph V) {x y : V} (hadj : G.Adj x y)
  (b : V) (hbx : b ≠ x) (hby : b ≠ y) :
  (qa9 G x y hadj).Adj ⟨x, hadj.ne⟩ ⟨b, hby⟩ ↔ (G.Adj x b ∨ G.Adj y b) := by
 let π := zd x y hadj.ne
 have hpz : ∀ u : V, π u = ⟨x, hadj.ne⟩ ↔ u = x ∨ u = y := by
  intro u; dsimp [π, zd]
  by_cases huy : u = y
  · subst u; simp [hadj.ne.symm]
  · rw [dif_neg huy]; simp [Subtype.ext_iff, huy]
 have hp : ∀ u : V, π u = ⟨b, hby⟩ ↔ u = b := by
  intro u; dsimp [π, zd]
  by_cases huy : u = y
  · subst u; rw [dif_pos rfl]; simp [Subtype.ext_iff, hbx.symm, hby.symm]
  · rw [dif_neg huy]; simp [Subtype.ext_iff]
 constructor
 ·
  rintro ⟨_, u', w', hu', hw', huw⟩
  rw [(hp w').mp hw'] at huw
  rcases (hpz u').mp hu' with rfl | rfl
  · exact Or.inl huw
  · exact Or.inr huw
 ·
  rintro (hxb | hyb)
  ·
   exact ⟨fun h => hbx (congrArg Subtype.val h).symm,
    x, b, (hpz x).mpr (Or.inl rfl), (hp b).mpr rfl, hxb⟩
  ·
   exact ⟨fun h => hbx (congrArg Subtype.val h).symm,
    y, b, (hpz y).mpr (Or.inr rfl), (hp b).mpr rfl, hyb⟩
private lemma qf5 {V : Type} [Fintype V] {G : SimpleGraph V}
  (h3conn : IsKVertexConnected G 3) (hwf : zz G)
  {x y : V} (hadj : G.Adj x y)
  {D : Type} [Fintype D] (M : DartMap D)
  (hg0 : M.qj) (zl : M.zf) (hV4 : 4 ≤ M.V)
  (qg8 : IsKVertexConnected M.graph 3)
  (e : { u : V // u ≠ y } ≃ M.Vert)
  (he : ∀ a b, (qa9 G x y hadj).Adj a b ↔ M.graph.Adj (e a) (e b))
  (qe : D) (qj0 : M.src qe = e ⟨x, hadj.ne⟩) :
  3 ≤ M.qs (M.src qe) ∧
  Function.Injective (starVR M e qe) ∧
  (∀ r, starVR M e qe r ≠ x ∧ starVR M e qe r ≠ y) ∧
  (∀ u : V, u ≠ x → u ≠ y →
   ((G.Adj x u ∨ G.Adj y u) ↔ ∃ r, u = starVR M e qe r)) ∧
  qa3 G M e qe x ∪ qa3 G M e qe y = Finset.univ ∧
  2 ≤ (qa3 G M e qe x).card ∧
  2 ≤ (qa3 G M e qe y).card ∧
  (qa3 G M e qe x ∩ qa3 G M e qe y).card ≤ 2 ∧
  (¬ ∃ qg0 qe1 qe2 qev : Fin (M.qs (M.src qe)),
   qg0.1 < qe1.1 ∧ qe1.1 < qe2.1 ∧ qe2.1 < qev.1 ∧
   qg0 ∈ qa3 G M e qe x ∧ qe1 ∈ qa3 G M e qe y ∧
   qe2 ∈ qa3 G M e qe x ∧ qev ∈ qa3 G M e qe y) ∧
  (¬ ∃ qg0 qe1 qe2 qev : Fin (M.qs (M.src qe)),
   qg0.1 < qe1.1 ∧ qe1.1 < qe2.1 ∧ qe2.1 < qev.1 ∧
   qg0 ∈ qa3 G M e qe y ∧ qe1 ∈ qa3 G M e qe x ∧
   qe2 ∈ qa3 G M e qe y ∧ qev ∈ qa3 G M e qe x) := by
 let z_H : { u : V // u ≠ y } := ⟨x, hadj.ne⟩
 let k := M.qs (M.src qe)
 have hk3 : 3 ≤ k := qbq M zl qg8 (M.src qe)
 let w : ℕ → M.Vert := fun r => M.dst ((M.σ ^ r) qe)
 have zw : ∀ r, w r ≠ M.src qe := fun r h =>
  zl.1 ((M.σ ^ r) qe) ((M.q4 r qe).trans h.symm)
 have qoc : ∀ r : Fin k, starVR M e qe r ≠ x ∧ starVR M e qe r ≠ y := by
  intro r
  refine ⟨fun hx => ?_, (e.symm (w r.1)).2⟩
  have hsub : e.symm (w r.1) = z_H := Subtype.ext hx
  exact zw r.1 ((e.apply_symm_apply (w r.1)).symm.trans ((congrArg e hsub).trans qj0.symm))
 have qyo : Function.Injective (starVR M e qe) := by
  intro r s hrs
  have hsub : e.symm (w r.1) = e.symm (w s.1) := Subtype.ext hrs
  have qmx : w r.1 = w s.1 := e.symm.injective hsub
  exact Fin.ext (z2 M zl qe r.2 s.2 qmx)
 have qi3 : ∀ (u : V), u ≠ x → u ≠ y →
   ((G.Adj x u ∨ G.Adj y u) ↔ ∃ r, u = starVR M e qe r) := by
  intro u hux huy
  rw [← qdb G hadj u hux huy, he z_H ⟨u, huy⟩, ← qj0,
   qbx M zl qe]
  constructor
  ·
   rintro ⟨r, hrk, heu⟩
   refine ⟨⟨r, hrk⟩, ?_⟩
   dsimp [starVR]
   rw [← heu, e.symm_apply_apply]
  ·
   rintro ⟨r, rfl⟩
   refine ⟨r.1, r.2, ?_⟩
   dsimp [starVR]
   have hsub : (⟨(e.symm (w r.1)).1, huy⟩ : { u : V // u ≠ y }) = e.symm (w r.1) :=
    Subtype.ext rfl
   rw [hsub, e.apply_symm_apply]
 let A := qa3 G M e qe x
 let B := qa3 G M e qe y
 have qkb : A ∪ B = Finset.univ := by
  ext r
  simp only [Finset.mem_union, Finset.mem_univ, iff_true, A, B, qa3, Finset.mem_filter, true_and]
  exact (qi3 (starVR M e qe r) (qoc r).1 (qoc r).2).mpr ⟨r, rfl⟩
 have q6k : 2 ≤ A.card := by
  have hdeg := qa2 G 3 h3conn x
  have hsub : Finset.univ.filter (G.Adj x) ⊆ insert y (A.image (starVR M e qe)) := by
   intro u hu
   have hxu : G.Adj x u := (Finset.mem_filter.mp hu).2
   by_cases huy : u = y
   · subst u; exact Finset.mem_insert_self y _
   ·
    obtain ⟨r, rfl⟩ := (qi3 u hxu.ne.symm huy).mp (Or.inl hxu)
    exact Finset.mem_insert_of_mem
     (Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hxu⟩, rfl⟩)
  have hle1 := Finset.card_le_card hsub
  have hle2 := Finset.card_insert_le y (A.image (starVR M e qe))
  have hle3 : (A.image (starVR M e qe)).card ≤ A.card := Finset.card_image_le
  omega
 have q6l : 2 ≤ B.card := by
  have hdeg := qa2 G 3 h3conn y
  have hsub : Finset.univ.filter (G.Adj y) ⊆ insert x (B.image (starVR M e qe)) := by
   intro u hu
   have hyu : G.Adj y u := (Finset.mem_filter.mp hu).2
   by_cases hux : u = x
   · subst u; exact Finset.mem_insert_self x _
   ·
    obtain ⟨r, rfl⟩ := (qi3 u hux hyu.ne.symm).mp (Or.inr hyu)
    exact Finset.mem_insert_of_mem
     (Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hyu⟩, rfl⟩)
  have hle1 := Finset.card_le_card hsub
  have hle2 := Finset.card_insert_le x (B.image (starVR M e qe))
  have hle3 : (B.image (starVR M e qe)).card ≤ B.card := Finset.card_image_le
  omega
 obtain ⟨IM, zal, zd3, q1k, q1l, q1m⟩ :=
  qhi M hg0 zl hV4 qg8 qe
 let IV : Fin k → Set V := fun r => { u : V | ∃ huy : u ≠ y, e ⟨u, huy⟩ ∈ IM r }
 have qla : ∀ r : Fin k, x ∉ IV r ∧ y ∉ IV r := by
  intro r; constructor
  ·
   rintro ⟨hxy', hmem⟩
   have hsub : (⟨x, hxy'⟩ : { u : V // u ≠ y }) = z_H := Subtype.ext rfl
   rw [hsub, ← qj0] at hmem
   exact zal r hmem
  · rintro ⟨hyy, _⟩; exact hyy rfl
 have qcx : ∀ r : Fin k, starVR M e qe r ∈ IV r := fun r => by
  refine ⟨(qoc r).2, ?_⟩
  have hsub : (⟨starVR M e qe r, (qoc r).2⟩ : { u : V // u ≠ y }) = e.symm (w r.1) :=
   Subtype.ext rfl
  rw [hsub, e.apply_symm_apply]
  exact zd3 r
 have qpr : ∀ r s : Fin k, r ≠ s → Disjoint (IV r) (IV s) := by
  intro r s hrs
  rw [Set.disjoint_left]
  rintro u ⟨_, hmr⟩ ⟨_, hms⟩
  exact Set.disjoint_left.mp (q1k r s hrs) hmr hms
 have qps : ∀ r : Fin k, (G.induce (IV r)).Connected := by
  intro r
  let zd4 : G.induce (IV r) ≃g M.graph.induce (IM r) :=
   {
    toFun := fun p => ⟨e ⟨p.1, p.2.choose⟩, p.2.choose_spec⟩
    invFun := fun q => ⟨(e.symm q.1).1, (e.symm q.1).2, by
     have hsub : (⟨(e.symm q.1).1, (e.symm q.1).2⟩ : { u : V // u ≠ y }) = e.symm q.1 :=
      Subtype.ext rfl
     rw [hsub, e.apply_symm_apply]; exact q.2⟩
    left_inv := fun p => by
     apply Subtype.ext; dsimp
     exact congrArg Subtype.val (e.symm_apply_apply ⟨p.1, p.2.choose⟩)
    right_inv := fun q => by
     apply Subtype.ext; dsimp
     exact e.apply_symm_apply q.1
    map_rel_iff' := by
     intro p q
     change M.graph.Adj (e ⟨p.1, p.2.choose⟩) (e ⟨q.1, q.2.choose⟩) ↔ G.Adj p.1 q.1
     rw [← he]
     have hpx : p.1 ≠ x := fun h => (qla r).1 (h ▸ p.2)
     have hqx : q.1 ≠ x := fun h => (qla r).1 (h ▸ q.2)
     exact qal G hadj p.1 q.1 hpx p.2.choose hqx q.2.choose }
  exact zd4.symm.connected_iff.mp (q1l r)
 have qpt : ∀ r : Fin k,
   ∃ u ∈ IV r, ∃ v ∈ IV ⟨(r.1 + 1) % k, Nat.mod_lt _ (by omega)⟩, G.Adj u v := by
  intro r
  obtain ⟨um, hum, vm, hvm, hadjm⟩ := q1m r
  let uH := e.symm um
  let vH := e.symm vm
  have huIV : uH.1 ∈ IV r := ⟨uH.2, by
   have hs : (⟨uH.1, uH.2⟩ : { u : V // u ≠ y }) = uH := Subtype.ext rfl
   rw [hs, e.apply_symm_apply]; exact hum⟩
  have hvIV : vH.1 ∈ IV ⟨(r.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ := ⟨vH.2, by
   have hs : (⟨vH.1, vH.2⟩ : { u : V // u ≠ y }) = vH := Subtype.ext rfl
   rw [hs, e.apply_symm_apply]; exact hvm⟩
  have hux : uH.1 ≠ x := fun h => (qla r).1 (h ▸ huIV)
  have hvx : vH.1 ≠ x := fun h => (qla _).1 (h ▸ hvIV)
  have zd5 : (qa9 G x y hadj).Adj uH vH := by
   rw [he]; simpa [uH, vH] using hadjm
  exact ⟨uH.1, huIV, vH.1, hvIV,
   (qal G hadj uH.1 vH.1 hux uH.2 hvx vH.2).mp zd5⟩
 have qyp : (A ∩ B).card ≤ 2 := by
  by_contra hgt
  have h3 : 3 ≤ (A ∩ B).card := by omega
  have hne1 : (A ∩ B).Nonempty := Finset.card_pos.mp (by omega)
  let qkc := (A ∩ B).min' hne1
  let qh7 := (A ∩ B).max' hne1
  have qs5 : qkc ∈ A ∩ B := Finset.min'_mem _ hne1
  have qs6 : qh7 ∈ A ∩ B := Finset.max'_mem _ hne1
  have q6m : qh7 ≠ qkc := fun heq => by
   have hsub : A ∩ B ⊆ {qkc} := fun u hu => by
    have h1 : qkc ≤ u := Finset.min'_le _ u hu
    have h2 : u ≤ qh7 := Finset.le_max' _ u hu
    rw [heq] at h2
    exact Finset.mem_singleton.mpr (le_antisymm h2 h1)
   have hle1 := (Finset.card_le_card hsub).trans (Finset.card_singleton qkc).le
   omega
  have zam : qh7 ∈ (A ∩ B).erase qkc := Finset.mem_erase.mpr ⟨q6m, qs6⟩
  have zan : (((A ∩ B).erase qkc).erase qh7).card = (A ∩ B).card - 2 := by
   rw [Finset.card_erase_of_mem zam, Finset.card_erase_of_mem qs5]
   omega
  obtain ⟨qkd, qrp⟩ := Finset.card_pos.mp (show 0 < (((A ∩ B).erase qkc).erase qh7).card by omega)
  have q6n : qkd ≠ qh7 := (Finset.mem_erase.mp qrp).1
  have qyq := (Finset.mem_erase.mp qrp).2
  have q6o : qkd ≠ qkc := (Finset.mem_erase.mp qyq).1
  have qpu : qkd ∈ A ∩ B := (Finset.mem_erase.mp qyq).2
  have h12 : qkc.1 < qkd.1 := lt_of_le_of_ne (Finset.min'_le _ qkd qpu)
   (fun h => q6o (Fin.ext h).symm)
  have h23 : qkd.1 < qh7.1 := lt_of_le_of_ne (Finset.le_max' _ qkd qpu)
   (fun h => q6n (Fin.ext h))
  have qod : ∀ j ∈ A ∩ B, (∃ u ∈ IV j, G.Adj x u) ∧ (∃ u ∈ IV j, G.Adj y u) := by
   intro j hj
   obtain ⟨hjA, hjB⟩ := Finset.mem_inter.mp hj
   exact ⟨⟨starVR M e qe j, qcx j, (Finset.mem_filter.mp hjA).2⟩,
      ⟨starVR M e qe j, qcx j, (Finset.mem_filter.mp hjB).2⟩⟩
  exact hwf.1 (qgc hadj hk3 IV qla qpr qps qpt
   qkc qkd qh7 h12 h23
   (qod qkc qs5).1 (qod qkc qs5).2
   (qod qkd qpu).1 (qod qkd qpu).2
   (qod qh7 qs6).1 (qod qh7 qs6).2)
 have q1n : ¬ ∃ qg0 qe1 qe2 qev : Fin k, qg0.1 < qe1.1 ∧ qe1.1 < qe2.1 ∧ qe2.1 < qev.1 ∧
   qg0 ∈ A ∧ qe1 ∈ B ∧ qe2 ∈ A ∧ qev ∈ B := by
  rintro ⟨qg0, qe1, qe2, qev, h12, h23, h34, h1A, h2B, h3A, h4B⟩
  exact hwf.2 (qf3 hadj hk3 IV qla qpr qps qpt
   qg0 qe1 qe2 qev h12 h23 h34
   ⟨starVR M e qe qg0, qcx qg0, (Finset.mem_filter.mp h1A).2⟩
   ⟨starVR M e qe qe1, qcx qe1, (Finset.mem_filter.mp h2B).2⟩
   ⟨starVR M e qe qe2, qcx qe2, (Finset.mem_filter.mp h3A).2⟩
   ⟨starVR M e qe qev, qcx qev, (Finset.mem_filter.mp h4B).2⟩)
 have q1o : ¬ ∃ qg0 qe1 qe2 qev : Fin k, qg0.1 < qe1.1 ∧ qe1.1 < qe2.1 ∧ qe2.1 < qev.1 ∧
   qg0 ∈ B ∧ qe1 ∈ A ∧ qe2 ∈ B ∧ qev ∈ A := by
  rintro ⟨qg0, qe1, qe2, qev, h12, h23, h34, h1B, h2A, h3B, h4A⟩
  have zao : ∀ r : Fin k, y ∉ IV r ∧ x ∉ IV r := fun r => ⟨(qla r).2, (qla r).1⟩
  exact hwf.2 (qf3 hadj.symm hk3 IV zao qpr qps qpt
   qg0 qe1 qe2 qev h12 h23 h34
   ⟨starVR M e qe qg0, qcx qg0, (Finset.mem_filter.mp h1B).2⟩
   ⟨starVR M e qe qe1, qcx qe1, (Finset.mem_filter.mp h2A).2⟩
   ⟨starVR M e qe qe2, qcx qe2, (Finset.mem_filter.mp h3B).2⟩
   ⟨starVR M e qe qev, qcx qev, (Finset.mem_filter.mp h4A).2⟩)
 exact ⟨hk3, qyo, qoc, qi3, qkb, q6k, q6l, qyp, q1n, q1o⟩
private lemma qfn {k : ℕ} (hk3 : 3 ≤ k) (S T : Finset (Fin k))
  (hST : S ⊆ T) (qws : S ∪ T = Finset.univ) (hS2 : S.card = 2)
  (hno1 : ¬ ∃ qg0 qe1 qe2 qev : Fin k, qg0.1 < qe1.1 ∧ qe1.1 < qe2.1 ∧ qe2.1 < qev.1 ∧
   qg0 ∈ S ∧ qe1 ∈ T ∧ qe2 ∈ S ∧ qev ∈ T)
  (hno2 : ¬ ∃ qg0 qe1 qe2 qev : Fin k, qg0.1 < qe1.1 ∧ qe1.1 < qe2.1 ∧ qe2.1 < qev.1 ∧
   qg0 ∈ T ∧ qe1 ∈ S ∧ qe2 ∈ T ∧ qev ∈ S) :
  T = Finset.univ ∧
  ∃ a₁ a₂ : Fin k, S = {a₁, a₂} ∧
   (a₂.1 = a₁.1 + 1 ∨ (a₁.1 = 0 ∧ a₂.1 = k - 1)) := by
 have qpv : T = Finset.univ := by
  rw [← Finset.union_eq_right.mpr hST, qws]
 refine ⟨qpv, ?_⟩
 obtain ⟨u, v, huv, hSuv⟩ := Finset.card_eq_two.mp hS2
 have q6p : ∃ a₁ a₂ : Fin k, a₁.1 < a₂.1 ∧ S = {a₁, a₂} := by
  rcases lt_or_gt_of_ne (fun h => huv (Fin.ext h)) with hlt | hgt
  · exact ⟨u, v, hlt, hSuv⟩
  · exact ⟨v, u, hgt, by rw [hSuv, Finset.pair_comm]⟩
 obtain ⟨a₁, a₂, h12, q6q⟩ := q6p
 refine ⟨a₁, a₂, q6q, ?_⟩
 by_contra hnot
 push Not at hnot
 have hgap : a₁.1 + 1 < a₂.1 := by omega
 let qyr : Fin k := ⟨a₁.1 + 1, by omega⟩
 have ha1S : a₁ ∈ S := by simp [q6q]
 have ha2S : a₂ ∈ S := by simp [q6q]
 have qys : qyr ∈ T := by simp [qpv]
 by_cases q1p : a₁.1 = 0
 ·
  have zew : a₂.1 < k - 1 := by have := hnot.2 q1p; omega
  let zap : Fin k := ⟨k - 1, by omega⟩
  exact hno1 ⟨a₁, qyr, a₂, zap, by dsimp [qyr]; omega, hgap, by dsimp [zap]; omega,
   ha1S, qys, ha2S, by simp [qpv]⟩
 ·
  let b_0 : Fin k := ⟨0, by omega⟩
  exact hno2 ⟨b_0, a₁, qyr, a₂, by dsimp [b_0]; omega, by dsimp [qyr]; omega, hgap,
   by simp [qpv], ha1S, qys, ha2S⟩
private lemma qh8 {V : Type} [Fintype V] {G : SimpleGraph V}
  (h3conn : IsKVertexConnected G 3) (hwf : zz G)
  {x y : V} (hadj : G.Adj x y)
  {D : Type} [Fintype D] (M : DartMap D)
  (hg0 : M.qj) (zl : M.zf) (hMV4 : 4 ≤ M.V)
  (qg8 : IsKVertexConnected M.graph 3)
  (e : { u : V // u ≠ y } ≃ M.Vert)
  (he : ∀ a b, (qa9 G x y hadj).Adj a b ↔ M.graph.Adj (e a) (e b))
  (qe : D) (qj0 : M.src qe = e ⟨x, hadj.ne⟩)
  (qnd : ⟨0, M.z8 (M.src qe)⟩ ∉ qa3 G M e qe y)
  (qih : ⟨M.qs (M.src qe) - 1,
   Nat.sub_lt (M.z8 (M.src qe)) Nat.one_pos⟩ ∈ qa3 G M e qe y) :
  ∃ (D' : Type) (_ : Fintype D') (M' : DartMap D'),
   M'.qj ∧ ∃ (e_G : V ≃ M'.Vert), ∀ u v : V, G.Adj u v ↔ M'.graph.Adj (e_G u) (e_G v) := by
 obtain ⟨hk3, qyo, qoc, qi3, qkb, hA_2, hB_2, _, zaq, _⟩ :=
  qf5 h3conn hwf hadj M hg0 zl hMV4 qg8 e he qe qj0
 let k := M.qs (M.src qe)
 let quh := qa3 G M e qe x
 let qmt := qa3 G M e qe y
 let r0 : Fin k := ⟨0, M.z8 (M.src qe)⟩
 let qg6 : Fin k := ⟨k - 1, Nat.sub_lt (M.z8 (M.src qe)) Nat.one_pos⟩
 change r0 ∉ qmt at qnd
 change qg6 ∈ qmt at qih
 have q3a : r0 ∈ quh := by
  have hm : r0 ∈ quh ∪ qmt := by rw [qkb]; exact Finset.mem_univ _
  exact (Finset.mem_union.mp hm).resolve_right qnd
 have q3b : qmt.Nonempty := Finset.card_pos.mp (by change 2 ≤ qmt.card at hB_2; omega)
 let qbd : Fin k := qmt.min' q3b
 have qpw : qbd ∈ qmt := Finset.min'_mem qmt q3b
 have qpp : 1 ≤ qbd.1 := by
  by_contra h0
  have hm0 : qbd = r0 := Fin.ext (by dsimp [r0]; omega)
  exact qnd (hm0 ▸ qpw)
 have q65 : qbd.1 < k - 1 := by
  by_contra hge
  have hsub : qmt ⊆ {qg6} := by
   intro b hb
   have hle : qbd.1 ≤ b.1 := Finset.min'_le qmt b hb
   have zdt : b.1 < k := b.2
   exact Finset.mem_singleton.mpr (Fin.ext (by dsimp [qg6]; omega))
  have hle1 := (Finset.card_le_card hsub).trans (Finset.card_singleton qg6).le
  change 2 ≤ qmt.card at hB_2
  omega
 have qs7 : ∀ r : Fin k, r ∈ qmt ↔ qbd.1 ≤ r.1 := by
  intro r; constructor
  · intro hr; exact Finset.min'_le qmt r hr
  ·
   intro hmr
   by_contra qne
   have zar : r ∈ quh := by
    have hm : r ∈ quh ∪ qmt := by rw [qkb]; exact Finset.mem_univ _
    exact (Finset.mem_union.mp hm).resolve_right qne
   have zas : qbd.1 < r.1 := lt_of_le_of_ne hmr (fun h => qne (Fin.ext h.symm ▸ qpw))
   have qyt : r.1 < k - 1 := lt_of_le_of_ne (by have := r.2; omega)
    (fun h => qne ((Fin.ext h : r = qg6) ▸ qih))
   exact zaq ⟨r0, qbd, r, qg6,
    qpp, zas, qyt, q3a, qpw, zar, qih⟩
 have qyu : ∀ r : Fin k,
   r ∈ quh ↔ r.1 < qbd.1 ∨ (r = qbd ∧ qbd ∈ quh) ∨ (r = qg6 ∧ qg6 ∈ quh) := by
  intro r; constructor
  ·
   intro hrA
   by_cases hlt : r.1 < qbd.1
   · exact Or.inl hlt
   ·
    by_cases hrm : r = qbd
    · exact Or.inr (Or.inl ⟨hrm, hrm ▸ hrA⟩)
    ·
     by_cases hrk : r = qg6
     · exact Or.inr (Or.inr ⟨hrk, hrk ▸ hrA⟩)
     ·
      exfalso
      have h1 : qbd.1 < r.1 := lt_of_le_of_ne (by omega) (fun h => hrm (Fin.ext h.symm))
      have h2 : r.1 < k - 1 := lt_of_le_of_ne (by have := r.2; omega)
       (fun h => hrk (Fin.ext h))
      exact zaq ⟨r0, qbd, r, qg6, qpp, h1, h2, q3a, qpw, hrA, qih⟩
  ·
   rintro (hlt | ⟨rfl, hmA⟩ | ⟨rfl, hkA⟩)
   ·
    have qne : r ∉ qmt := fun h => by have := (qs7 r).mp h; omega
    have hm : r ∈ quh ∪ qmt := by rw [qkb]; exact Finset.mem_univ _
    exact (Finset.mem_union.mp hm).resolve_right qne
   · exact hmA
   · exact hkA
 let qq := (M.σ ^ qbd.1) qe
 have qiz : qe ≠ qq := fun h => by
  change (M.σ ^ 0) qe = (M.σ ^ qbd.1) qe at h
  have := (M.ql qe (by omega) (by omega)).mp h; omega
 obtain ⟨qav, qas, zat, zt, qlo, qs8, qh9, q1q, qyv,
  q1r, qpx, q1s, q1t⟩ :=
  M.qij hg0 zl qe qpp (by omega : qbd.1 < k)
 let qh := M.qcj qe qq
 have zfg : 5 ≤ qh.V := by change qh.V = M.V + 1 at zat; omega
 let w : ℕ → M.Vert := fun r => M.dst ((M.σ ^ r) qe)
 have zw : ∀ r, w r ≠ M.src qe := fun r h =>
  zl.1 ((M.σ ^ r) qe) ((M.q4 r qe).trans h.symm)
 have qyw : ∀ x : D, qh.φ (some (some x)) =
   if M.φ x = qe then some none else if M.φ x = qq then none else some (some (M.φ x)) := by
  intro x
  rw [M.qf4 qe qq qiz]
  dsimp only [qc]
  by_cases h1 : M.φ x = qe
  · simp [h1]
  · by_cases h2 : M.φ x = qq <;> simp [h1, h2, qiz.symm]
 let qp0 : Option (Option D) := none
 let q1u : Option (Option D) := some (some (M.φ qq))
 have qgu : M.src (M.φ qq) = w qbd.1 := M.src_φ qq
 have q6r : qh.φ (qh.φ qp0) = q1u := by
  have hs1 : qh.φ qp0 = some (some qq) := by
   rw [M.qf4 qe qq qiz]; simp [qp0, qc]
  have hne1 : M.φ qq ≠ qe := fun h => zw qbd.1 (by rw [← qgu, h])
  have hne2 : M.φ qq ≠ qq := fun h =>
   zw qbd.1 (by rw [← qgu, h]; exact M.q4 qbd.1 qe)
  rw [hs1, qyw qq]; simp [hne1, hne2, q1u]
 have qs9 : qh.src q1u = zt ⟨w qbd.1, zw qbd.1⟩ := by
  have := qyv (M.φ qq) (by rw [qgu]; exact zw qbd.1)
  exact this.trans (congrArg zt (Subtype.ext qgu))
 let qoe : Option (Option D) := some (some (M.α ((M.σ ^ (k - 1)) qe)))
 let qnf : Option (Option D) := some none
 let qia : Option (Option D) := some (some qe)
 have q3c : qh.φ qoe = qnf := by
  rw [qyw]
  have zau : M.φ (M.α ((M.σ ^ (k - 1)) qe)) = qe := by
   change M.σ (M.α (M.α ((M.σ ^ (k - 1)) qe))) = qe
   rw [M.α_sq, ← Equiv.Perm.mul_apply, ← pow_succ', show k - 1 + 1 = k by omega]
   exact (M.qt qe).1
  simp [zau, qnf]
 have q3d : qh.φ qnf = qia := by
  rw [M.qf4 qe qq qiz]; simp [qnf, qia, qc, qiz]
 have qyx : qh.src qoe = zt ⟨w (k - 1), zw (k - 1)⟩ :=
  qyv (M.α ((M.σ ^ (k - 1)) qe)) (zw (k - 1))
 have qyy : qh.src qia = qh.src none := by
  have hσn : qh.σ none = some (some qe) := by
   change (qc (qc M.σ qe) (some qq))
    (Equiv.swap none (some none) none) = some (some qe)
   simp [qc, qiz]
  exact (qa qh.σ qia none).mpr
   (Equiv.Perm.SameCycle.symm ⟨1, by simpa [qia] using hσn⟩)
 have zd6 : ∃ (qb6 : Type) (_ : Fintype qb6) (qi : DartMap qb6) (ze : qh.Vert ≃ qi.Vert)
   (qng qnh : qb6),
   qi.qj ∧ qi.zf ∧ 3 ≤ qi.V ∧
   qi.φ (qi.φ qng) = qnh ∧
   qi.src qng = ze (zt ⟨w (k - 1), zw (k - 1)⟩) ∧
   qi.src qnh = ze (qh.src none) ∧
   (∀ u v : qh.Vert, qi.graph.Adj (ze u) (ze v) ↔
    qh.graph.Adj u v ∨
     (qbd ∈ quh ∧ ((u = qh.src none ∧ v = zt ⟨w qbd.1, zw qbd.1⟩) ∨
           (u = zt ⟨w qbd.1, zw qbd.1⟩ ∧ v = qh.src none)))) := by
  by_cases hmA : qbd ∈ quh
  ·
   have qw6 : ¬ qh.graph.Adj (qh.src qp0) (qh.src q1u) := by
    rw [qs9, qpx]
    rintro ⟨r, hr, hwr⟩
    have := z2 M zl qe (by omega : qbd.1 < k) (by omega : r < k) hwr
    omega
   have qjw : qh.src qp0 ≠ qh.src q1u := by
    rw [qs9]; exact (qh9 _).1.symm
   obtain ⟨qbr, qaw, zex, ze, qui, qbg, qyz⟩ :=
    qh.qgt qav qas (by omega) qp0 q1u q6r qjw qw6
   have qy0 : qia ≠ q1u := fun h => by
    have zav : qe = M.φ qq := Option.some.inj (Option.some.inj h)
    exact zw qbd.1 (by rw [← qgu, ← zav])
   refine ⟨Option (Option (Option (Option D))), inferInstance, qh.qg qp0 q1u, ze,
    some (some qoe), some (some qia), qbr, qaw, by omega,
    qyz qoe qnf qia q3c q3d (by simp [qnf, qp0]) (by simp [qnf, q1u])
     (by simp [qia, qp0]) qy0,
    (qui qoe).symm.trans (congrArg ze qyx),
    (qui qia).symm.trans (congrArg ze qyy),
    fun u v => ?_⟩
   rw [qbg u v, qs9]
   simp [qp0, hmA]
  ·
   refine ⟨Option (Option D), inferInstance, qh, Equiv.refl qh.Vert,
    qoe, qia, qav, qas, by omega,
    by rw [q3c, q3d], qyx, qyy, fun u v => ?_⟩
   simp [hmA]
 obtain ⟨qb6, _, qi, ze, qng, qnh, qbr, qaw, zd7, q6s, qta, qtb, qbg⟩ := zd6
 have zd8 : ∃ (q61 : Type) (_ : Fintype q61) (qcu : DartMap q61) (qgm : qi.Vert ≃ qcu.Vert),
   qcu.qj ∧
   (∀ u v : qi.Vert, qcu.graph.Adj (qgm u) (qgm v) ↔
    qi.graph.Adj u v ∨
     (qg6 ∈ quh ∧
      ((u = ze (qh.src none) ∧ v = ze (zt ⟨w (k - 1), zw (k - 1)⟩)) ∨
      (u = ze (zt ⟨w (k - 1), zw (k - 1)⟩) ∧ v = ze (qh.src none))))) := by
  by_cases hkA : qg6 ∈ quh
  ·
   have qrq : w (k - 1) ≠ w qbd.1 := fun h => by
    have := z2 M zl qe (by omega : k - 1 < k) (by omega : qbd.1 < k) h
    omega
   have qw8 : ¬ qi.graph.Adj (qi.src qng) (qi.src qnh) := by
    rw [qta, qtb, qi.graph.adj_comm, qbg]
    rintro (hadj1 | ⟨_, (⟨_, h2⟩ | ⟨h1, _⟩)⟩)
    ·
     obtain ⟨r, hr, hwr⟩ := (qpx ⟨w (k - 1), zw (k - 1)⟩).mp hadj1
     have := z2 M zl qe (by omega : k - 1 < k) (by omega : r < k) hwr
     omega
    ·
     have hval : w (k - 1) = w qbd.1 := congrArg Subtype.val (qlo h2)
     exact qrq hval
    · exact (qh9 _).1 h1.symm
   have qlk : qi.src qng ≠ qi.src qnh := by
    rw [qta, qtb, ze.injective.ne_iff]
    exact (qh9 _).1
   obtain ⟨qil, _, _, qgm, _, qg1, _⟩ :=
    qi.qgt qbr qaw zd7 qng qnh q6s qlk qw8
   refine ⟨Option (Option qb6), inferInstance, qi.qg qng qnh, qgm, qil, fun u v => ?_⟩
   rw [qg1 u v, qta, qtb]
   simp only [hkA, true_and]
   tauto
  ·
   refine ⟨qb6, inferInstance, qi, Equiv.refl qi.Vert, qbr, fun u v => ?_⟩
   simp [hkA]
 obtain ⟨q61, _, qcu, qgm, qil, qg1⟩ := zd8
 let vx : qcu.Vert := qgm (ze (qh.src none))
 let vy : qcu.Vert := qgm (ze (qh.src (some none)))
 have hvxy : vx ≠ vy := fun h => qs8 (ze.injective (qgm.injective h))
 let qof : { u : V // u ≠ x ∧ u ≠ y } → { m : M.Vert // m ≠ M.src qe } :=
  fun u => ⟨e ⟨u.1, u.2.2⟩, fun h =>
   u.2.1 (congrArg Subtype.val (e.injective (h.trans qj0)))⟩
 let φ : { u : V // u ≠ x ∧ u ≠ y } → qcu.Vert := fun u => qgm (ze (zt (qof u)))
 have qi2 : Function.Injective φ := fun u v h => by
  have hsub := qlo (ze.injective (qgm.injective h))
  have heq : (⟨u.1, u.2.2⟩ : { u : V // u ≠ y }) = ⟨v.1, v.2.2⟩ :=
   e.injective (congrArg Subtype.val hsub)
  exact Subtype.ext (congrArg (Subtype.val : { u : V // u ≠ y } → V) heq)
 have qiu : ∀ u, φ u ≠ vx ∧ φ u ≠ vy := fun u =>
  ⟨fun h => (qh9 (qof u)).1 (ze.injective (qgm.injective h)),
  fun h => (qh9 (qof u)).2 (ze.injective (qgm.injective h))⟩
 have q1v : ∀ v : qcu.Vert, v = vx ∨ v = vy ∨ ∃ u, v = φ u := by
  intro v
  let qh1 := ze.symm (qgm.symm v)
  have qtc : v = qgm (ze qh1) := by simp [qh1]
  rcases q1q qh1 with hvx1 | hvy1 | ⟨m, hm⟩
  ·
   change qh1 = qh.src none at hvx1
   exact Or.inl (qtc.trans (by rw [hvx1]))
  ·
   change qh1 = qh.src (some none) at hvy1
   exact Or.inr (Or.inl (qtc.trans (by rw [hvy1])))
  ·
   let uH := e.symm m.1
   have hux : uH.1 ≠ x := fun h => m.2 (by
    have hs : uH = ⟨x, hadj.ne⟩ := Subtype.ext h
    exact (e.apply_symm_apply m.1).symm.trans ((congrArg e hs).trans qj0.symm))
   refine Or.inr (Or.inr ⟨⟨uH.1, hux, uH.2⟩, ?_⟩)
   rw [qtc, hm]
   dsimp [φ, qof]
   congr 3
   exact Subtype.ext (by simp [uH])
 have q1w : qcu.graph.Adj vx vy := by
  dsimp [vx, vy]; rw [qg1, qbg]; exact Or.inl (Or.inl q1r)
 obtain ⟨e_G, he_G⟩ := qcr hadj hvxy q1w φ qi2 qiu q1v
  (fun u => by
   dsimp [vx, φ]
   rw [qg1, qbg, qpx]
   have zaw : ∀ m, zt m ≠ qh.src none := fun m => (qh9 m).1
   constructor
   ·
    rintro ((⟨r, hr, hwr⟩ | ⟨hmA, ⟨_, h2⟩ | ⟨h1, _⟩⟩) | ⟨hkA, ⟨_, h2⟩ | ⟨h1, _⟩⟩)
    ·
     have qkx : u.1 = starVR M e qe ⟨r, by omega⟩ := by
      dsimp [starVR, qof] at hwr ⊢; rw [← hwr, e.symm_apply_apply]
     have hrA : (⟨r, by omega⟩ : Fin k) ∈ quh := (qyu _).mpr (Or.inl hr)
     rw [qkx]; exact (Finset.mem_filter.mp hrA).2
    ·
     have hsub := qlo h2
     have qkx : u.1 = starVR M e qe qbd := by
      have qtc : e ⟨u.1, u.2.2⟩ = M.dst ((M.σ ^ qbd.1) qe) := congrArg Subtype.val hsub
      dsimp [starVR]; rw [← qtc, e.symm_apply_apply]
     rw [qkx]; exact (Finset.mem_filter.mp hmA).2
    · exact (zaw _ h1.symm).elim
    ·
     have hsub := qlo (ze.injective h2)
     have qkx : u.1 = starVR M e qe qg6 := by
      have qtc : e ⟨u.1, u.2.2⟩ = M.dst ((M.σ ^ (k - 1)) qe) := congrArg Subtype.val hsub
      dsimp [starVR, qg6]; rw [← qtc, e.symm_apply_apply]
     rw [qkx]; exact (Finset.mem_filter.mp hkA).2
    · exact (zaw _ (ze.injective h1).symm).elim
   ·
    intro hxu
    obtain ⟨r, qkx⟩ := (qi3 u.1 u.2.1 u.2.2).mp (Or.inl hxu)
    have hrA : r ∈ quh := Finset.mem_filter.mpr ⟨Finset.mem_univ r, qkx ▸ hxu⟩
    have qy1 : e ⟨u.1, u.2.2⟩ = w r.1 := by
     have hsub : (⟨u.1, u.2.2⟩ : { u : V // u ≠ y }) = e.symm (w r.1) := Subtype.ext qkx
     rw [hsub, e.apply_symm_apply]
    rcases (qyu r).mp hrA with hlt | ⟨rfl, hmA⟩ | ⟨rfl, hkA⟩
    · exact Or.inl (Or.inl ⟨r.1, hlt, qy1⟩)
    · exact Or.inl (Or.inr ⟨hmA, Or.inl ⟨rfl, congrArg zt (Subtype.ext qy1)⟩⟩)
    · exact Or.inr ⟨hkA, Or.inl ⟨rfl, congrArg (ze ∘ zt) (Subtype.ext qy1)⟩⟩)
  (fun u => by
   dsimp [vy, φ]
   rw [qg1, qbg, q1s]
   have qve : ze (qh.src (some none)) ≠ ze (qh.src none) :=
    ze.injective.ne qs8.symm
   have qog : ∀ m, qh.src (some none) ≠ zt m := fun m => (qh9 m).2.symm
   have qvf : ∀ m, ze (qh.src (some none)) ≠ ze (zt m) :=
    fun m => ze.injective.ne (qog m)
   constructor
   ·
    rintro ((⟨r, hmr, hrk, hwr⟩ | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩) | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩)
    ·
     have qkx : u.1 = starVR M e qe ⟨r, hrk⟩ := by
      dsimp [starVR, qof] at hwr ⊢; rw [← hwr, e.symm_apply_apply]
     have hrB : (⟨r, hrk⟩ : Fin k) ∈ qmt := (qs7 _).mpr hmr
     rw [qkx]; exact (Finset.mem_filter.mp hrB).2
    · exact (qs8 h1.symm).elim
    · exact (qog _ h1).elim
    · exact (qve h1).elim
    · exact (qvf _ h1).elim
   ·
    intro hyu
    obtain ⟨r, qkx⟩ := (qi3 u.1 u.2.1 u.2.2).mp (Or.inr hyu)
    have hrB : r ∈ qmt := Finset.mem_filter.mpr ⟨Finset.mem_univ r, qkx ▸ hyu⟩
    have qy1 : e ⟨u.1, u.2.2⟩ = w r.1 := by
     have hsub : (⟨u.1, u.2.2⟩ : { u : V // u ≠ y }) = e.symm (w r.1) := Subtype.ext qkx
     rw [hsub, e.apply_symm_apply]
    exact Or.inl (Or.inl ⟨r.1, (qs7 r).mp hrB, r.2, qy1⟩))
  (fun u v => by
   dsimp [φ]
   rw [qg1, qbg, q1t]
   have hne1 : ∀ m, zt m ≠ qh.src none := fun m => (qh9 m).1
   have hne2 : ∀ m, ze (zt m) ≠ ze (qh.src none) := fun m => ze.injective.ne (hne1 m)
   constructor
   ·
    rintro ((hM | ⟨_, ⟨h1, _⟩ | ⟨_, h2⟩⟩) | ⟨_, ⟨h1, _⟩ | ⟨_, h2⟩⟩)
    · exact (qal G hadj u.1 v.1 u.2.1 u.2.2 v.2.1 v.2.2).mp ((he _ _).mpr hM)
    · exact (hne1 _ h1).elim
    · exact (hne1 _ h2).elim
    · exact (hne2 _ h1).elim
    · exact (hne2 _ h2).elim
   ·
    intro huv
    exact Or.inl (Or.inl ((he _ _).mp
     ((qal G hadj u.1 v.1 u.2.1 u.2.2 v.2.1 v.2.2).mpr huv))))
 exact ⟨q61, inferInstance, qcu, qil, e_G, he_G⟩
lemma qge {V : Type} [Fintype V] (G : SimpleGraph V)
  (hV5 : 5 ≤ Fintype.card V) (h3conn : IsKVertexConnected G 3) (hwf : zz G)
  (ih : ∀ (W : Type) [Fintype W] (H : SimpleGraph W),
   2 ≤ Fintype.card W → Fintype.card W < Fintype.card V → H.Connected → zz H →
   ∃ (D : Type) (_ : Fintype D) (M : DartMap D),
    M.qj ∧ ∃ (e : W ≃ M.Vert), ∀ u v : W, H.Adj u v ↔ M.graph.Adj (e u) (e v)) :
  ∃ (D : Type) (_ : Fintype D) (M : DartMap D),
   M.qj ∧ ∃ (e : V ≃ M.Vert), ∀ u v : V, G.Adj u v ↔ M.graph.Adj (e u) (e v) := by
 obtain ⟨x, y, hadj, quj⟩ := qek G hV5 h3conn
 let H := qa9 G x y hadj
 have q5i : Fintype.card { u : V // u ≠ y } = Fintype.card V - 1 := by
  have hc := Finset.card_erase_of_mem (Finset.mem_univ y)
  rw [Finset.card_univ] at hc
  have hf : Fintype.card { u : V // u ≠ y } = (Finset.univ.erase y).card := by
   rw [Fintype.card_subtype]
   congr 1; ext u; simp [and_comm]
  omega
 have q6t : H.Connected := by
  have hc0 := quj.2 ∅ (by simp)
  let iso0 : H ≃g H.induce ((↑(∅ : Finset { u : V // u ≠ y }) : Set { u : V // u ≠ y })ᶜ) :=
   ⟨⟨fun u => ⟨u, by simp⟩, fun u => u.1, fun _ => rfl, fun _ => rfl⟩, Iff.rfl⟩
  exact iso0.connected_iff.mpr hc0
 have zd9 : zz H := qa8 (qh3 G x y hadj) hwf
 obtain ⟨zfc, _, q9e, qqz, qqd, q5d⟩ := ih { u : V // u ≠ y } H (by omega) (by omega) q6t zd9
 have zey : 4 ≤ q9e.V := by
  rw [DartMap.V, qd, ← Fintype.card_congr qqd]; omega
 obtain ⟨D, _, M, hg0, zl, e_s, he_s⟩ :=
  Triangulate.qa6 q9e qqz (by omega)
 let e : { u : V // u ≠ y } ≃ M.Vert := qqd.trans e_s
 have he : ∀ a b, H.Adj a b ↔ M.graph.Adj (e a) (e b) := fun a b =>
  (q5d a b).trans (he_s (qqd a) (qqd b))
 have hMV4 : 4 ≤ M.V := by
  rw [DartMap.V, qd, ← Fintype.card_congr e]; omega
 have qg8 : IsKVertexConnected M.graph 3 :=
  qgd ⟨e, fun {a b} => (he a b).symm⟩ 3 quj
 let z_H : { u : V // u ≠ y } := ⟨x, hadj.ne⟩
 let z : M.Vert := e z_H
 let qk : D := Quot.out z
 have qsu : M.src qk = z := Quot.out_eq z
 obtain ⟨zax, zba, zea, qlp, qrr, zeb, zec, qoh, q3e, q3f⟩ :=
  qf5 h3conn hwf hadj M hg0 zl hMV4 qg8 e he qk qsu
 let qi6 := M.qs (M.src qk)
 let qtd := qa3 G M e qk x
 let qrs := qa3 G M e qk y
 have qrt : ∀ (a₁ a₂ : Fin qi6),
   (a₂.1 = a₁.1 + 1 ∨ (a₁.1 = 0 ∧ a₂.1 = qi6 - 1)) →
   ∃ (D' : Type) (_ : Fintype D') (M' : DartMap D'),
    M'.qj ∧
    ∃ (ι : M.Vert ↪ M'.Vert) (v_new : M'.Vert),
     (∀ u : M.Vert, ι u ≠ v_new) ∧
     (∀ v : M'.Vert, v = v_new ∨ ∃ u : M.Vert, v = ι u) ∧
     (∀ u v : M.Vert, M'.graph.Adj (ι u) (ι v) ↔ M.graph.Adj u v) ∧
     (∀ u : M.Vert, M'.graph.Adj v_new (ι u) ↔
      u = z ∨ u = M.dst ((M.σ ^ a₁.1) qk) ∨ u = M.dst ((M.σ ^ a₂.1) qk)) := by
  intro a₁ a₂ hcons
  let qoi : ℕ := if a₂.1 = a₁.1 + 1 then a₂.1 else 0
  let d_ap : D := (M.σ ^ qoi) qk
  have qy2 : M.src d_ap = z := (M.q4 qoi qk).trans qsu
  have qmo : M.σ d_ap ≠ d_ap := fun h => by
   have qbz : (M.σ ^ 1) d_ap = (M.σ ^ 0) d_ap := by simpa using h
   have zfh : M.qs (M.src d_ap) = qi6 := by rw [qy2, ← qsu]
   have := (M.ql d_ap (by omega) (by omega)).mp qbz
   omega
  obtain ⟨D', _, M', hg0', _, ι, v_new, qap, hsurj', qi4, q1x⟩ :=
   qn3 M hg0 zl (by omega) d_ap qmo
  have q43 : ∀ u : M.Vert,
    (u = M.dst d_ap ∨ u = M.dst (M.σ⁻¹ d_ap)) ↔
     (u = M.dst ((M.σ ^ a₁.1) qk) ∨ u = M.dst ((M.σ ^ a₂.1) qk)) := by
   intro u
   rcases hcons with hsucc | ⟨ha10, ha2k⟩
   ·
    have hidx : qoi = a₁.1 + 1 := by simp [qoi, hsucc]
    have qlq : d_ap = (M.σ ^ a₂.1) qk := by simp [d_ap, hidx, hsucc]
    have qy3 : M.σ⁻¹ d_ap = (M.σ ^ a₁.1) qk := by
     apply M.σ.injective
     have qte : M.σ (M.σ⁻¹ d_ap) = d_ap := by simp
     rw [qte]
     simp [d_ap, hidx, pow_succ', Equiv.Perm.mul_apply]
    rw [qy3, qlq, or_comm]
   ·
    have q1y : a₂.1 ≠ a₁.1 + 1 := by omega
    have hidx : qoi = 0 := by simp [qoi, q1y]
    have qlq : d_ap = (M.σ ^ a₁.1) qk := by simp [d_ap, hidx, ha10]
    have qy3 : M.σ⁻¹ d_ap = (M.σ ^ a₂.1) qk := by
     apply M.σ.injective
     have qte : M.σ (M.σ⁻¹ d_ap) = d_ap := by simp
     rw [qte, qlq, ha10, pow_zero, ha2k,
      ← Equiv.Perm.mul_apply, ← pow_succ', show qi6 - 1 + 1 = qi6 by omega]
     exact (M.qt qk).1.symm
    rw [qy3, qlq]
  refine ⟨D', inferInstance, M', hg0', ι, v_new, qap, hsurj', qi4, fun u => ?_⟩
  rw [q1x u, qy2, q43 u]
 by_cases qy4 : qtd ⊆ qrs
 ·
  have q6u : qtd.card = 2 := by
   have zay : (qtd ∩ qrs).card = qtd.card := congrArg Finset.card (Finset.inter_eq_left.mpr qy4)
   change 2 ≤ qtd.card at zeb
   change (qtd ∩ qrs).card ≤ 2 at qoh
   omega
  obtain ⟨q1z, a₁, a₂, qpy, hcons⟩ :=
   qfn zax qtd qrs qy4 qrr q6u q3e q3f
  obtain ⟨D', _, M', hg0', ι, x', qap, hsurj', qi4, qy5⟩ := qrt a₁ a₂ hcons
  let φ : { u : V // u ≠ x ∧ u ≠ y } → M'.Vert := fun u => ι (e ⟨u.1, u.2.2⟩)
  have qi2 : Function.Injective φ := fun u v h => by
   have heq := e.injective (ι.injective h)
   exact Subtype.ext (congrArg (Subtype.val : { u : V // u ≠ y } → V) heq)
  have qiu : ∀ u, φ u ≠ x' ∧ φ u ≠ ι z := fun u =>
   ⟨qap _, fun h => u.2.1 (congrArg Subtype.val (e.injective (ι.injective h)))⟩
  have qni : ∀ w : M'.Vert, w = x' ∨ w = ι z ∨ ∃ u, w = φ u := by
   intro w
   rcases hsurj' w with rfl | ⟨m, rfl⟩
   · exact Or.inl rfl
   ·
    by_cases hmz : m = z
    · exact Or.inr (Or.inl (congrArg ι hmz))
    ·
     let uH := e.symm m
     have hux : uH.1 ≠ x := fun h => hmz (by
      have hs : uH = z_H := Subtype.ext h
      simpa [uH, z] using congrArg e hs)
     exact Or.inr (Or.inr ⟨⟨uH.1, hux, uH.2⟩, by simp [φ, uH]⟩)
  obtain ⟨e_G, he_G⟩ := qcr hadj
   (qap z).symm ((qy5 z).mpr (Or.inl rfl)) φ qi2 qiu qni
   (fun u => by
    dsimp [φ]
    rw [qy5]
    have hnez : e ⟨u.1, u.2.2⟩ ≠ z := fun h =>
     u.2.1 (congrArg Subtype.val (e.injective h))
    constructor
    ·
     rintro (hz | h1 | h2)
     · exact (hnez hz).elim
     ·
      have qfh : u.1 = starVR M e qk a₁ := by
       dsimp [starVR]; rw [← h1, e.symm_apply_apply]
      have ha1A : a₁ ∈ qtd := by simp [qpy]
      rw [qfh]; exact (Finset.mem_filter.mp ha1A).2
     ·
      have qfh : u.1 = starVR M e qk a₂ := by
       dsimp [starVR]; rw [← h2, e.symm_apply_apply]
      have ha2A : a₂ ∈ qtd := by simp [qpy]
      rw [qfh]; exact (Finset.mem_filter.mp ha2A).2
    ·
     intro hxu
     obtain ⟨r, qfh⟩ := (qlp u.1 u.2.1 u.2.2).mp (Or.inl hxu)
     have hrA : r ∈ qtd := Finset.mem_filter.mpr ⟨Finset.mem_univ r, qfh ▸ hxu⟩
     have qy6 : e ⟨u.1, u.2.2⟩ = M.dst ((M.σ ^ r.1) qk) := by
      have hsub : (⟨u.1, u.2.2⟩ : { u : V // u ≠ y }) = e.symm (M.dst ((M.σ ^ r.1) qk)) :=
       Subtype.ext qfh
      rw [hsub, e.apply_symm_apply]
     rcases (by simpa [qpy] using hrA : r = a₁ ∨ r = a₂) with rfl | rfl
     · exact Or.inr (Or.inl qy6)
     · exact Or.inr (Or.inr qy6))
   (fun u => by
    dsimp [φ]
    rw [qi4, ← he z_H ⟨u.1, u.2.2⟩, qdb G hadj u.1 u.2.1 u.2.2]
    constructor
    ·
     intro hor
     obtain ⟨r, qfh⟩ := (qlp u.1 u.2.1 u.2.2).mp hor
     have hrB : r ∈ qrs := by simp [q1z]
     rw [qfh]; exact (Finset.mem_filter.mp hrB).2
    · exact Or.inr)
   (fun u v => by
    dsimp [φ]; rw [qi4, ← he, qal G hadj u.1 v.1 u.2.1 u.2.2 v.2.1 v.2.2])
  exact ⟨D', inferInstance, M', hg0', e_G, he_G⟩
 ·
  by_cases qy7 : qrs ⊆ qtd
  ·
   have q6v : qrs.card = 2 := by
    have zay : (qtd ∩ qrs).card = qrs.card := congrArg Finset.card (Finset.inter_eq_right.mpr qy7)
    change 2 ≤ qrs.card at zec
    change (qtd ∩ qrs).card ≤ 2 at qoh
    omega
   obtain ⟨q10, qkq, qm0, qpz, hcons⟩ :=
    qfn zax qrs qtd qy7 (by rw [Finset.union_comm]; exact qrr)
     q6v q3f q3e
   obtain ⟨D', _, M', hg0', ι, y', qap, hsurj', qi4, qy8⟩ := qrt qkq qm0 hcons
   let φ : { u : V // u ≠ x ∧ u ≠ y } → M'.Vert := fun u => ι (e ⟨u.1, u.2.2⟩)
   have qi2 : Function.Injective φ := fun u v h => by
    have heq := e.injective (ι.injective h)
    exact Subtype.ext (congrArg (Subtype.val : { u : V // u ≠ y } → V) heq)
   have qiu : ∀ u, φ u ≠ ι z ∧ φ u ≠ y' := fun u =>
    ⟨fun h => u.2.1 (congrArg Subtype.val (e.injective (ι.injective h))), qap _⟩
   have qni : ∀ w : M'.Vert, w = ι z ∨ w = y' ∨ ∃ u, w = φ u := by
    intro w
    rcases hsurj' w with rfl | ⟨m, rfl⟩
    · exact Or.inr (Or.inl rfl)
    ·
     by_cases hmz : m = z
     · exact Or.inl (congrArg ι hmz)
     ·
      let uH := e.symm m
      have hux : uH.1 ≠ x := fun h => hmz (by
       have hs : uH = z_H := Subtype.ext h
       simpa [uH, z] using congrArg e hs)
      exact Or.inr (Or.inr ⟨⟨uH.1, hux, uH.2⟩, by simp [φ, uH]⟩)
   obtain ⟨e_G, he_G⟩ := qcr hadj
    (qap z) (((qy8 z).mpr (Or.inl rfl)).symm) φ qi2 qiu qni
    (fun u => by
     dsimp [φ]
     rw [qi4, ← he z_H ⟨u.1, u.2.2⟩, qdb G hadj u.1 u.2.1 u.2.2]
     constructor
     ·
      intro hor
      obtain ⟨r, qfh⟩ := (qlp u.1 u.2.1 u.2.2).mp hor
      have hrA : r ∈ qtd := by simp [q10]
      rw [qfh]; exact (Finset.mem_filter.mp hrA).2
     · exact Or.inl)
    (fun u => by
     dsimp [φ]
     rw [qy8]
     have hnez : e ⟨u.1, u.2.2⟩ ≠ z := fun h =>
      u.2.1 (congrArg Subtype.val (e.injective h))
     constructor
     ·
      rintro (hz | h1 | h2)
      · exact (hnez hz).elim
      ·
       have qfh : u.1 = starVR M e qk qkq := by
        dsimp [starVR]; rw [← h1, e.symm_apply_apply]
       have hb1B : qkq ∈ qrs := by simp [qpz]
       rw [qfh]; exact (Finset.mem_filter.mp hb1B).2
      ·
       have qfh : u.1 = starVR M e qk qm0 := by
        dsimp [starVR]; rw [← h2, e.symm_apply_apply]
       have hb2B : qm0 ∈ qrs := by simp [qpz]
       rw [qfh]; exact (Finset.mem_filter.mp hb2B).2
     ·
      intro hyu
      obtain ⟨r, qfh⟩ := (qlp u.1 u.2.1 u.2.2).mp (Or.inr hyu)
      have hrB : r ∈ qrs := Finset.mem_filter.mpr ⟨Finset.mem_univ r, qfh ▸ hyu⟩
      have qy6 : e ⟨u.1, u.2.2⟩ = M.dst ((M.σ ^ r.1) qk) := by
       have hsub : (⟨u.1, u.2.2⟩ : { u : V // u ≠ y }) = e.symm (M.dst ((M.σ ^ r.1) qk)) :=
        Subtype.ext qfh
       rw [hsub, e.apply_symm_apply]
      rcases (by simpa [qpz] using hrB : r = qkq ∨ r = qm0) with rfl | rfl
      · exact Or.inr (Or.inl qy6)
      · exact Or.inr (Or.inr qy6))
    (fun u v => by
     dsimp [φ]; rw [qi4, ← he, qal G hadj u.1 v.1 u.2.1 u.2.2 v.2.1 v.2.2])
   exact ⟨D', inferInstance, M', hg0', e_G, he_G⟩
  ·
   obtain ⟨r_out, _, zed⟩ := Finset.not_subset.mp qy4
   obtain ⟨r_in, zez, _⟩ := Finset.not_subset.mp qy7
   have qi5 : 0 < qi6 := by omega
   let P : ℕ → Prop := fun t => (⟨(r_in.1 + t) % qi6, Nat.mod_lt _ qi5⟩ : Fin qi6) ∈ qrs
   have hP0 : P 0 := by
    change (⟨(r_in.1 + 0) % qi6, Nat.mod_lt _ qi5⟩ : Fin qi6) ∈ qrs
    have hf : (⟨(r_in.1 + 0) % qi6, Nat.mod_lt _ qi5⟩ : Fin qi6) = r_in :=
     Fin.ext (Nat.mod_eq_of_lt r_in.2)
    rwa [hf]
   have hPT : ¬ P (r_out.1 + qi6 - r_in.1) := by
    dsimp [P]
    have hf : (⟨(r_in.1 + (r_out.1 + qi6 - r_in.1)) % qi6, Nat.mod_lt _ qi5⟩ : Fin qi6) = r_out := by
     apply Fin.ext; dsimp
     have hr1 := r_in.2; have hr2 := r_out.2
     rw [show r_in.1 + (r_out.1 + qi6 - r_in.1) = r_out.1 + qi6 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hr2]
    rwa [hf]
   obtain ⟨q66, zee, zaz⟩ := qdw P hP0 _ hPT
   let za0 : ℕ := (r_in.1 + (q66 + 1)) % qi6
   let qe : D := (M.σ ^ za0) qk
   have qj0 : M.src qe = z := (M.q4 za0 qk).trans qsu
   have q4r : M.qs (M.src qe) = qi6 := by rw [qj0, ← qsu]
   have q11 : ∀ n : ℕ, (M.σ ^ n) qk = (M.σ ^ (n % qi6)) qk := by
    intro n
    have hper := (M.qt qk).1
    have hmul : ∀ q : ℕ, (M.σ ^ (qi6 * q)) qk = qk := by
     intro q; induction q with
     | zero => simp
     | succ q ihq => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hper, ihq]
    conv_lhs => rw [← Nat.div_add_mod n qi6, add_comm, pow_add, Equiv.Perm.mul_apply, hmul]
   have qnd : ⟨0, M.z8 (M.src qe)⟩ ∉ qa3 G M e qe y := by
    intro hmem
    have za1 : G.Adj y (starVR M e qe ⟨0, M.z8 (M.src qe)⟩) :=
     (Finset.mem_filter.mp hmem).2
    have q6w : starVR M e qe ⟨0, M.z8 (M.src qe)⟩ =
      starVR M e qk ⟨za0, Nat.mod_lt _ qi5⟩ := by
     simp [starVR, qe]
    rw [q6w] at za1
    exact zaz (Finset.mem_filter.mpr ⟨Finset.mem_univ _, za1⟩)
   have qih : ⟨M.qs (M.src qe) - 1,
     Nat.sub_lt (M.z8 (M.src qe)) Nat.one_pos⟩ ∈ qa3 G M e qe y := by
    have zef : G.Adj y (starVR M e qk ⟨(r_in.1 + q66) % qi6, Nat.mod_lt _ qi5⟩) :=
     (Finset.mem_filter.mp zee).2
    have q6x : starVR M e qe ⟨M.qs (M.src qe) - 1,
      Nat.sub_lt (M.z8 (M.src qe)) Nat.one_pos⟩ =
      starVR M e qk ⟨(r_in.1 + q66) % qi6, Nat.mod_lt _ qi5⟩ := by
     dsimp [starVR, qe]
     congr 3
     rw [← Equiv.Perm.mul_apply, ← pow_add, q11]
     have hmod : (M.qs (M.src qe) - 1 + za0) % qi6 = (r_in.1 + q66) % qi6 := by
      dsimp [za0]
      rw [q4r, Nat.add_mod (qi6 - 1), Nat.mod_mod, ← Nat.add_mod,
       show (qi6 - 1) + (r_in.1 + (q66 + 1)) = (r_in.1 + q66) + qi6 by omega,
       Nat.add_mod_right]
     rw [hmod]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, q6x.symm ▸ zef⟩
   exact qh8 h3conn hwf hadj M hg0 zl hMV4 qg8 e he
    qe qj0 qnd qih
theorem qhk :
  ∀ (n : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V),
   Fintype.card V = n → 2 ≤ n → G.Connected → zz G →
   ∃ (D : Type) (_ : Fintype D) (M : DartMap D),
    M.qj ∧ ∃ (e : V ≃ M.Vert), ∀ u v : V, G.Adj u v ↔ M.graph.Adj (e u) (e v) := by
 intro n
 induction n using Nat.strong_induction_on with
 | h n ih =>
  intro V _ G qdu hn2 qam hwf
  have ih' : ∀ (W : Type) [Fintype W] (H : SimpleGraph W),
    2 ≤ Fintype.card W → Fintype.card W < Fintype.card V → H.Connected → zz H →
    ∃ (D : Type) (_ : Fintype D) (M : DartMap D),
     M.qj ∧ ∃ (e : W ≃ M.Vert), ∀ u v : W, H.Adj u v ↔ M.graph.Adj (e u) (e v) :=
   fun W _ H hW2 hWlt hHconn hHwf =>
    ih (Fintype.card W) (qdu ▸ hWlt) W H rfl hW2 hHconn hHwf
  by_cases h2 : n = 2
  · exact qe0 G (qdu.trans h2) qam
  ·
   have hV3 : 3 ≤ Fintype.card V := by omega
   by_cases hk2 : IsKVertexConnected G 2
   ·
    by_cases h3 : n = 3
    · exact qcw G (qdu.trans h3) hk2
    ·
     have hV4 : 4 ≤ Fintype.card V := by omega
     by_cases hk3 : IsKVertexConnected G 3
     ·
      by_cases h4 : n = 4
      · exact qc7 G (qdu.trans h4) hk3
      · exact qge G (by omega) hk3 hwf ih'
     · exact qfs G hV4 hk2 hk3 hwf ih'
   · exact qfr G hV3 qam hk2 hwf ih'
end
end Wagner
theorem OMA.solution : OMA.R_wp_apex_graph_R1.H1 := by
 intro V hfin G hnK5 hnK33
 classical
 let _ : Fintype V := Fintype.ofFinite V
 by_cases hle2 : Fintype.card V ≤ 2
 ·
  obtain ⟨pos, hpos⟩ := FaryProof.qke G hle2
  exact FaryProof.qdf hpos
 ·
  have hV3 : 3 ≤ Fintype.card V := by omega
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hwf : Wagner.zz G := ⟨hnK5, hnK33⟩
  obtain ⟨G', hle, qcs, hwf'⟩ := Wagner.qfg G hwf
  obtain ⟨D, _, M, hg0, e, he⟩ :=
   Wagner.qhk (Fintype.card V) V G' rfl (by omega) qcs hwf'
  exact FaryProof.qhz G hV3 M hg0 e (fun u v huv => (he u v).mp (hle huv))
