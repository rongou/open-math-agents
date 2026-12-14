import OMAStatements.S_mo_131639
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Basic

/- Crux:
∀ d r n m : Nat, 3 ≤ d → 1 ≤ r → r + 1 < n →
  ellipticSupportBool d r n m = true →
  ∃ n' m' ng mg : Nat, n' + ng = n ∧ m' + mg = m ∧ 1 ≤ ng ∧
    ng ≤ r + 1 ∧ mg ≤ d * (r + 1) ∧
    ellipticSupportBool d r ng mg = true ∧ ellipticSupportBool d r n' m' = true
-/

open OMA.S_mo_131639

private theorem elliptic_support_pos {d r n m : Nat} (hn : 0 < n) :
    ellipticSupportBool d r n m = true ↔
      m + 2 ≤ d * n ∨
      (m + 1 = d * n ∧ (r = 0 ∨ ¬ r ∣ n)) ∨
      (m = d * n ∧ 1 ≤ r ∧ r ∣ n) := by
  by_cases h₂ : m + 2 ≤ d * n
  · simp [ellipticSupportBool, hn.ne', h₂]
  by_cases h₁ : m + 1 = d * n
  · have h₀ : m ≠ d * n := by omega
    simp [ellipticSupportBool, hn.ne', h₂, h₁, h₀]
  · simp [ellipticSupportBool, hn.ne', h₂, h₁]

private theorem elliptic_split :
    ∀ d r n m : Nat, 3 ≤ d → 1 ≤ r → r + 1 < n →
      ellipticSupportBool d r n m = true →
      ∃ n' m' ng mg : Nat, n' + ng = n ∧ m' + mg = m ∧ 1 ≤ ng ∧
        ng ≤ r + 1 ∧ mg ≤ d * (r + 1) ∧
        ellipticSupportBool d r ng mg = true ∧ ellipticSupportBool d r n' m' = true := by
  intro d r n m hd hr hn hm
  by_cases hm' : d * r ≤ m
  · have hn' : n - r + r = n := Nat.sub_add_cancel (by omega)
    have hdeg : d * (n - r) + d * r = d * n := by rw [← Nat.mul_add, hn']
    have hdvd : r ∣ n - r ↔ r ∣ n := by
      conv_rhs => rw [← hn']
      exact Nat.dvd_add_iff_left (dvd_refl r)
    refine ⟨n - r, m - d * r, r, d * r, hn', Nat.sub_add_cancel hm', hr,
      by omega, Nat.mul_le_mul_left _ (by omega), ?_, ?_⟩
    · exact (elliptic_support_pos hr).2 (Or.inr (Or.inr ⟨rfl, hr, dvd_refl r⟩))
    · rw [elliptic_support_pos (by omega : 0 < n - r), hdvd]
      rcases (elliptic_support_pos (by omega : 0 < n)).1 hm with h | ⟨h, hdvd'⟩ |
        ⟨h, hr', hdvd'⟩
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl ⟨by omega, hdvd'⟩)
      · exact Or.inr (Or.inr ⟨by omega, hr', hdvd'⟩)
  · have hdeg : d * r + d ≤ d * (n - 1) := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ (by omega)
    refine ⟨n - 1, m, 1, 0, Nat.sub_add_cancel (by omega), rfl,
      le_rfl, by omega, Nat.zero_le _, ?_, ?_⟩
    · exact (elliptic_support_pos Nat.zero_lt_one).2 (Or.inl (by simpa using (show 2 ≤ d by omega)))
    · exact (elliptic_support_pos (by omega : 0 < n - 1)).2 (Or.inl (by omega))

private theorem ideal_nonzero_factor {R : Type} [CommRing R] {G : BigradedAlg R}
    (hG : IsValidBigradedAlg G) {gens : List (Σ p : Nat × Nat, G.Piece p.1 p.2)}
    {n m : Nat} {x : G.Piece n m} (hx : x ≠ G.zero n m)
    (hi : InHomogIdeal G gens n m x) :
    ∃ g ∈ gens, ∃ n' m', n' + g.1.1 = n ∧ m' + g.1.2 = m ∧ HasNonzeroPiece G n' m' := by
  induction gens generalizing x with
  | nil => exact False.elim (hx hi)
  | cons entry rest ih =>
    obtain ⟨⟨ng, mg⟩, g⟩ := entry
    rcases hi with hi | ⟨n', m', hn, hm, c, a, ha, hxa⟩
    · obtain ⟨e, he, h⟩ := ih hx hi
      exact ⟨e, List.mem_cons_of_mem _ he, h⟩
    · by_cases haz : a = G.zero n m
      · refine ⟨⟨⟨ng, mg⟩, g⟩, List.mem_cons_self, n', m', hn, hm, c, ?_⟩
        intro hc
        subst n
        subst m
        rw [haz, hc, hG.2.2.2.1, hG.1] at hxa
        exact hx hxa
      · obtain ⟨e, he, h⟩ := ih haz ha
        exact ⟨e, List.mem_cons_of_mem _ he, h⟩

private theorem finite_max {α : Type} (le : α → α → Prop)
    (total : ∀ a b, le a b ∨ le b a) (trans : ∀ a b c, le a b → le b c → le a c)
    {xs : List α} (hne : xs ≠ []) : ∃ a ∈ xs, ∀ b ∈ xs, le b a := by
  induction xs with
  | nil => exact False.elim (hne rfl)
  | cons x xs ih =>
    have refl : ∀ a, le a a := fun a => (total a a).elim id id
    by_cases h : xs = []
    · subst xs
      exact ⟨x, by simp, by simpa using refl x⟩
    · obtain ⟨y, hy, hmax⟩ := ih h
      rcases total x y with hxy | hyx
      · refine ⟨y, List.mem_cons_of_mem _ hy, ?_⟩
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact hxy
        · exact hmax b hb
      · refine ⟨x, List.mem_cons_self, ?_⟩
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact refl _
        · exact trans b y x (hmax b hb) hyx

private theorem support_max_slope (R : Type) [CommRing R] (G : BigradedAlg R)
    (hG : IsValidBigradedAlg G) (hf : HasFinGenIrrelIdeal G)
    (he : ∃ n m, 1 ≤ n ∧ HasNonzeroPiece G n m) :
    ∃ n0 m0, 1 ≤ n0 ∧ HasNonzeroPiece G n0 m0 ∧
      ∀ n m, 1 ≤ n → HasNonzeroPiece G n m → m * n0 ≤ m0 * n := by
  obtain ⟨gens, hgen, hall⟩ := hf
  obtain ⟨n, m, hn, x, hx⟩ := he
  obtain ⟨g, hg, _⟩ := ideal_nonzero_factor hG hx (hall n m hn x)
  let le (a b : {e // e ∈ gens}) := a.1.1.2 * b.1.1.1 ≤ b.1.1.2 * a.1.1.1
  have hne : gens.attach ≠ [] := by
    intro h
    have hga : (⟨g, hg⟩ : {e // e ∈ gens}) ∈ gens.attach := List.mem_attach _ _
    simpa [h] using hga
  obtain ⟨g0, _, hmax⟩ := finite_max le (fun _ _ => Nat.le_total ..) (by
    intro a b c hab hbc
    change a.1.1.2 * b.1.1.1 ≤ b.1.1.2 * a.1.1.1 at hab
    change b.1.1.2 * c.1.1.1 ≤ c.1.1.2 * b.1.1.1 at hbc
    change a.1.1.2 * c.1.1.1 ≤ c.1.1.2 * a.1.1.1
    apply Nat.le_of_mul_le_mul_right _ (hgen b.1 b.2).1
    calc
      _ = (a.1.1.2 * b.1.1.1) * c.1.1.1 := by ac_rfl
      _ ≤ (b.1.1.2 * a.1.1.1) * c.1.1.1 := Nat.mul_le_mul_right _ hab
      _ = (b.1.1.2 * c.1.1.1) * a.1.1.1 := by ac_rfl
      _ ≤ (c.1.1.2 * b.1.1.1) * a.1.1.1 := Nat.mul_le_mul_right _ hbc
      _ = _ := by ac_rfl) hne
  obtain ⟨hn0, hz0⟩ := hgen g0.1 g0.2
  refine ⟨g0.1.1.1, g0.1.1.2, hn0, ⟨g0.1.2, hz0⟩, ?_⟩
  clear hn x hx hg
  intro n m
  induction n using Nat.strong_induction_on generalizing m with
  | h n ih =>
    intro hn ⟨x, hx⟩
    obtain ⟨e, he, n', m', hne, hme, hc⟩ := ideal_nonzero_factor hG hx (hall n m hn x)
    have hgenle := hmax ⟨e, he⟩ (List.mem_attach _ _)
    have hp := (hgen e he).1
    have hcle : m' * g0.1.1.1 ≤ g0.1.1.2 * n' := by
      by_cases hz : n' = 0
      · subst n'
        cases m' with
        | zero => simp
        | succ k =>
          obtain ⟨c, hc⟩ := hc
          exact False.elim (hc (hG.2.2.2.2 k c))
      · exact ih n' (by omega) m' (by omega) hc
    change e.1.2 * g0.1.1.1 ≤ g0.1.1.2 * e.1.1 at hgenle
    rw [← hme, ← hne, Nat.add_mul, Nat.mul_add]
    exact Nat.add_le_add hcle hgenle

private theorem unbounded_slope (R : Type) [CommRing R] (G : BigradedAlg R) (d : Nat)
    (hG : IsValidBigradedAlg G) (hd : 1 ≤ d)
    (hupper : ∀ n m, 1 ≤ n → d * n ≤ m → ¬ HasNonzeroPiece G n m)
    (hedge : ∀ n, 1 ≤ n → HasNonzeroPiece G n (d * n - 1)) :
    ¬ HasFinGenIrrelIdeal G := by
  intro hf
  obtain ⟨n0, m0, hn0, hx, hmax⟩ := support_max_slope R G hG hf ⟨1, d * 1 - 1, le_rfl, hedge 1 le_rfl⟩
  have hstrict : m0 + 1 ≤ d * n0 := by
    by_contra hh
    exact hupper n0 m0 hn0 (by omega) hx
  let n := n0 + 1
  have hn : 1 ≤ n := by omega
  have hdpos : 1 ≤ d * n := Nat.mul_pos hd hn
  have hlow := hmax n (d * n - 1) hn (hedge n hn)
  have hhi := Nat.mul_le_mul_right n hstrict
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_comm n0 n, ← Nat.mul_assoc] at hhi
  have hEq : (d * n - 1) * n0 + n0 = (d * n) * n0 := by
    calc
      _ = (d * n - 1 + 1) * n0 := by simp [Nat.add_mul]
      _ = _ := by rw [Nat.sub_add_cancel hdpos]
  dsimp [n] at *
  omega

private theorem ideal_zero {R : Type} [CommRing R] {G : BigradedAlg R}
    (gens : List (Σ p : Nat × Nat, G.Piece p.1 p.2)) (n m : Nat) :
    InHomogIdeal G gens n m (G.zero n m) := by
  induction gens with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨⟨ng, mg⟩, g⟩ := entry
    exact Or.inl ih

private theorem ideal_single {R : Type} [CommRing R] {G : BigradedAlg R}
    (hG : IsValidBigradedAlg G) {gens : List (Σ p : Nat × Nat, G.Piece p.1 p.2)}
    {n' m' ng mg : Nat} (c : G.Piece n' m') (g : G.Piece ng mg)
    (hg : (⟨(ng, mg), g⟩ : Σ p : Nat × Nat, G.Piece p.1 p.2) ∈ gens) :
    InHomogIdeal G gens (n' + ng) (m' + mg) (G.mul c g) := by
  induction gens with
  | nil => exact False.elim (List.not_mem_nil hg)
  | cons entry rest ih =>
    rcases List.mem_cons.mp hg with rfl | h
    · exact Or.inr ⟨n', m', rfl, rfl, c, _, ideal_zero rest _ _, (hG.1 _).symm⟩
    · obtain ⟨⟨k, l⟩, e⟩ := entry
      exact Or.inl (ih h)

private theorem elliptic_dim (d r n m : Nat) :
    (ellipticGrDim d r n m = 1 ↔ ellipticSupportBool d r n m = true) ∧
    (ellipticGrDim d r n m = 0 ↔ ellipticSupportBool d r n m = false) := by
  by_cases hn : n = 0
  · subst n
    cases m <;> simp [ellipticGrDim, ellipticH0, ellipticSupportBool]
  have hn' : 0 < n := by omega
  by_cases h₂ : m + 2 ≤ d * n
  · have h₁ : m + 1 < d * n := by omega
    have h₀ : m < d * n := by omega
    have hdim : ellipticGrDim d r n m = 1 := by
      simp only [ellipticGrDim, ellipticH0, if_pos h₀, if_pos h₁]
      omega
    simp [hdim, ellipticSupportBool, hn, h₂]
  have hsub : m + 1 ≤ d * n → d * n - m = 1 := by omega
  by_cases h₁ : m + 1 = d * n
  · have h₀ : m < d * n := by omega
    have hlt : ¬ m + 1 < d * n := by omega
    by_cases hr : 1 ≤ r ∧ r ∣ n
    · have hr' : ¬ (r = 0 ∨ ¬ r ∣ n) := by rcases hr with ⟨hr1, hr2⟩; simp [hr2]; omega
      have hr0 : r ≠ 0 := by omega
      simp [ellipticGrDim, ellipticH0, ellipticSupportBool, hn, h₂, h₁, h₀, hlt,
        hsub h₁.le, hr, hr', hr0]
    · have hr' : r = 0 ∨ ¬ r ∣ n := by
        by_cases hr0 : r = 0
        · exact Or.inl hr0
        · exact Or.inr (fun h => hr ⟨by omega, h⟩)
      simp [ellipticGrDim, ellipticH0, ellipticSupportBool, hn, h₂, h₁, h₀, hlt,
        hsub h₁.le, hr, hr']
  · have hlt : ¬ m < d * n := by omega
    have hlt' : ¬ m + 1 < d * n := by omega
    have heq' : m + 1 ≠ d * n := h₁
    simp only [ellipticGrDim, ellipticH0, ellipticSupportBool, hn, h₂, h₁, hlt, hlt',
      heq', false_and, false_or, if_false, Nat.sub_zero]
    by_cases h : m = d * n ∧ 1 ≤ r ∧ r ∣ n
    · rcases h with ⟨hm, hr, hdvd⟩
      simp [hm, hr, hdvd]
    · by_cases hm : m = d * n
      · have h' : ¬ (1 ≤ r ∧ r ∣ n) := fun ht => h ⟨hm, ht⟩
        simp [hm, h']
      · simp [hm]

private theorem elliptic_trivial {R : Type} [CommRing R] {d r n m : Nat}
    (h : ellipticSupportBool d r n m ≠ true) (x : ReesEllipticPiece R d r n m) :
    x = reesEllipticZero R d r n m := by
  haveI : Subsingleton (ReesEllipticPiece R d r n m) := by
    unfold ReesEllipticPiece
    rw [if_neg h]
    infer_instance
  exact Subsingleton.elim _ _

private theorem elliptic_valid (R : Type) [CommRing R] (d r : Nat) :
    IsValidBigradedAlg (reesEllipticGrAlg R d r) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n m x
    change ReesEllipticPiece R d r n m at x
    by_cases h : ellipticSupportBool d r n m = true
    · simp [reesEllipticGrAlg, reesEllipticAdd, reesEllipticZero, h]
    · exact (elliptic_trivial h (reesEllipticAdd x (reesEllipticZero R d r n m))).trans
        (elliptic_trivial h x).symm
  · intro n m x
    change ReesEllipticPiece R d r n m at x
    by_cases h : ellipticSupportBool d r n m = true
    · simp [reesEllipticGrAlg, reesEllipticAdd, reesEllipticZero, h]
    · exact (elliptic_trivial h (reesEllipticAdd (reesEllipticZero R d r n m) x)).trans
        (elliptic_trivial h x).symm
  · intro n1 m1 n2 m2 x
    by_cases h1 : ellipticSupportBool d r n1 m1 = true <;>
      by_cases h2 : ellipticSupportBool d r n2 m2 = true <;>
      by_cases h12 : ellipticSupportBool d r (n1 + n2) (m1 + m2) = true <;>
      simp [reesEllipticGrAlg, reesEllipticMul, reesEllipticZero, h1, h2, h12]
  · intro n1 m1 n2 m2 y
    by_cases h1 : ellipticSupportBool d r n1 m1 = true <;>
      by_cases h2 : ellipticSupportBool d r n2 m2 = true <;>
      by_cases h12 : ellipticSupportBool d r (n1 + n2) (m1 + m2) = true <;>
      simp [reesEllipticGrAlg, reesEllipticMul, reesEllipticZero, h1, h2, h12]
  · intro m x
    exact elliptic_trivial (R := R) (d := d) (r := r) (n := 0) (m := m + 1)
      (by simp [ellipticSupportBool]) x

private def elliptic_from_ring {R : Type} {d r n m : Nat}
    (h : ellipticSupportBool d r n m = true) (x : R) : ReesEllipticPiece R d r n m :=
  cast (by unfold ReesEllipticPiece; rw [if_pos h]) x

private theorem elliptic_one_nonzero {R : Type} [CommRing R] (hR : (1 : R) ≠ 0)
    {d r n m : Nat} (h : ellipticSupportBool d r n m = true) :
    elliptic_from_ring h (1 : R) ≠ reesEllipticZero R d r n m := by
  simpa [elliptic_from_ring, reesEllipticZero, h] using hR

private theorem elliptic_factored {R : Type} [CommRing R] {d r n' m' ng mg : Nat}
    (hc : ellipticSupportBool d r n' m' = true) (hg : ellipticSupportBool d r ng mg = true)
    (hx : ellipticSupportBool d r (n' + ng) (m' + mg) = true)
    (x : ReesEllipticPiece R d r (n' + ng) (m' + mg)) :
    ∃ c : ReesEllipticPiece R d r n' m',
      reesEllipticMul c (elliptic_from_ring hg (1 : R)) = x := by
  let v : R := cast (by unfold ReesEllipticPiece; rw [if_pos hx]) x
  exact ⟨elliptic_from_ring hc v,
    by simp [v, elliptic_from_ring, reesEllipticMul, hc, hg, hx]⟩

private theorem elliptic_fg (R : Type) [CommRing R] (d r : Nat)
    (hR : (1 : R) ≠ 0) (hd : 3 ≤ d) (hr : 1 ≤ r) :
    HasFinGenIrrelIdeal (reesEllipticGrAlg R d r) := by
  let G := reesEllipticGrAlg R d r
  let gens : List (Σ p : Nat × Nat, G.Piece p.1 p.2) :=
    (List.range (r + 2)).flatMap fun ng =>
      (List.range (d * (r + 1) + 1)).filterMap fun mg =>
        if h : 1 ≤ ng ∧ ellipticSupportBool d r ng mg = true then
          some ⟨(ng, mg), elliptic_from_ring h.2 (1 : R)⟩
        else none
  have hmem (ng mg : Nat) (hn : 1 ≤ ng) (hng : ng ≤ r + 1) (hmg : mg ≤ d * (r + 1))
      (hg : ellipticSupportBool d r ng mg = true) :
      (⟨(ng, mg), elliptic_from_ring hg (1 : R)⟩ : Σ p : Nat × Nat, G.Piece p.1 p.2) ∈ gens := by
    apply List.mem_flatMap.mpr
    refine ⟨ng, List.mem_range.mpr (by omega), List.mem_filterMap.mpr ⟨mg, ?_, ?_⟩⟩
    · exact List.mem_range.mpr (by omega)
    · simp [hn, hg]
  refine ⟨gens, ?_, ?_⟩
  · intro entry he
    obtain ⟨ng, _, hh⟩ := List.mem_flatMap.mp he
    obtain ⟨mg, _, he⟩ := List.mem_filterMap.mp hh
    dsimp only at he
    split at he
    · rename_i hg
      obtain rfl := Option.some.inj he
      exact ⟨hg.1, elliptic_one_nonzero hR hg.2⟩
    · contradiction
  · intro n m hn x
    by_cases hx : ellipticSupportBool d r n m = true
    · have hsplit :
          ∃ n' m' ng mg : Nat, n' + ng = n ∧ m' + mg = m ∧ 1 ≤ ng ∧
            ng ≤ r + 1 ∧ mg ≤ d * (r + 1) ∧
            ellipticSupportBool d r ng mg = true ∧ ellipticSupportBool d r n' m' = true := by
        by_cases hn' : r + 1 < n
        · exact elliptic_split d r n m hd hr hn' hx
        · have hm : m ≤ d * n := by
            rcases (elliptic_support_pos hn).1 hx with h | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
          exact ⟨0, 0, n, m, Nat.zero_add _, Nat.zero_add _, hn, by omega,
            hm.trans (Nat.mul_le_mul_left _ (by omega)), hx, by simp [ellipticSupportBool]⟩
      obtain ⟨n', m', ng, mg, hn', hm', hng, hng', hmg, hg, hc⟩ := hsplit
      subst n
      subst m
      obtain ⟨c, rfl⟩ := elliptic_factored hc hg hx x
      exact ideal_single (elliptic_valid R d r) c _ (hmem ng mg hng hng' hmg hg)
    · have he : x = G.zero n m := elliptic_trivial hx x
      rw [he]
      exact ideal_zero gens n m

private theorem elliptic_not_fg (R : Type) [CommRing R] (d : Nat)
    (hR : (1 : R) ≠ 0) (hd : 3 ≤ d) :
    ¬ HasFinGenIrrelIdeal (reesEllipticGrAlg R d 0) := by
  apply unbounded_slope R _ d (elliptic_valid R d 0) (by omega)
  · intro n m hn hm ⟨x, hx⟩
    apply hx
    apply elliptic_trivial
    have h₂ : ¬ m + 2 ≤ d * n := by omega
    have h₁ : m + 1 ≠ d * n := by omega
    simp [ellipticSupportBool, show n ≠ 0 by omega, h₂, h₁]
  · intro n hn
    have hdpos : 1 ≤ d * n := Nat.mul_pos (by omega) hn
    have h : ellipticSupportBool d 0 n (d * n - 1) = true :=
      (elliptic_support_pos hn).2 (Or.inr (Or.inl ⟨Nat.sub_add_cancel hdpos, Or.inl rfl⟩))
    exact ⟨elliptic_from_ring h (1 : R), elliptic_one_nonzero hR h⟩

private theorem ideal_sublist {R : Type} [CommRing R] {G : BigradedAlg R}
    {as bs : List (Σ p : Nat × Nat, G.Piece p.1 p.2)} (hs : as.Sublist bs)
    {n m : Nat} {x : G.Piece n m} (hx : InHomogIdeal G as n m x) :
    InHomogIdeal G bs n m x := by
  induction hs generalizing x with
  | slnil => exact hx
  | cons entry hs ih =>
    obtain ⟨⟨ng, mg⟩, g⟩ := entry
    exact Or.inl (ih hx)
  | cons_cons entry hs ih =>
    obtain ⟨⟨ng, mg⟩, g⟩ := entry
    rcases hx with hx | ⟨n', m', hn, hm, c, a, ha, hxa⟩
    · exact Or.inl (ih hx)
    · exact Or.inr ⟨n', m', hn, hm, c, a, ih ha, hxa⟩

private theorem flatMap_block {α β : Type} (f : α → List β) {a : α} {l : List α}
    (ha : a ∈ l) : (f a).Sublist (l.flatMap f) := by
  induction l with
  | nil => exact False.elim (List.not_mem_nil ha)
  | cons b bs ih =>
    change (f a).Sublist (f b ++ bs.flatMap f)
    rcases List.mem_cons.mp ha with rfl | ha
    · exact List.sublist_append_left _ _
    · exact (ih ha).trans (List.sublist_append_right _ _)

private def ver_from_fun {R : Type} {d n m : Nat}
    (h : m ≤ d * n) (f : Fin (m + 1) → R) : Veronese2Piece R d n m :=
  cast (by unfold Veronese2Piece; rw [if_pos h]) f

private theorem ver_trivial {R : Type} [CommRing R] {d n m : Nat}
    (h : ¬ m ≤ d * n) (x : Veronese2Piece R d n m) :
    x = veronese2Zero R d n m := by
  haveI : Subsingleton (Veronese2Piece R d n m) := by
    unfold Veronese2Piece
    rw [if_neg h]
    infer_instance
  exact Subsingleton.elim _ _

private theorem ver_add_from_fun {R : Type} [CommRing R] {d n m : Nat}
    (h : m ≤ d * n) (f g : Fin (m + 1) → R) :
    veronese2Add (ver_from_fun h f) (ver_from_fun h g) =
      ver_from_fun h (fun k => f k + g k) := by
  simp [veronese2Add, ver_from_fun, h]

private theorem ver_mul_from_fun {R : Type} [CommRing R] {d n1 m1 n2 m2 : Nat}
    (h1 : m1 ≤ d * n1) (h2 : m2 ≤ d * n2) (h12 : m1 + m2 ≤ d * (n1 + n2))
    (f : Fin (m1 + 1) → R) (g : Fin (m2 + 1) → R) :
    veronese2Mul (ver_from_fun h1 f) (ver_from_fun h2 g) =
      ver_from_fun h12 (binPolyMul f g) := by
  simp [veronese2Mul, ver_from_fun, h1, h2, h12]

private theorem bin_mul_zero {R : Type} [CommRing R] {m1 m2 : Nat}
    (f : Fin (m1 + 1) → R) :
    binPolyMul f (fun _ : Fin (m2 + 1) => 0) = (fun _ => 0) := by
  funext k
  simp [binPolyMul, List.foldl_const]

private theorem bin_zero_mul {R : Type} [CommRing R] {m1 m2 : Nat}
    (g : Fin (m2 + 1) → R) :
    binPolyMul (fun _ : Fin (m1 + 1) => 0) g = (fun _ => 0) := by
  funext k
  simp [binPolyMul, List.foldl_const]

private theorem ver_valid (R : Type) [CommRing R] (d : Nat) :
    IsValidBigradedAlg (veronese2GrAlg R d) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n m x
    change Veronese2Piece R d n m at x
    by_cases h : m ≤ d * n
    · simp [veronese2GrAlg, veronese2Add, veronese2Zero, h]
    · exact (ver_trivial h (veronese2Add x (veronese2Zero R d n m))).trans
        (ver_trivial h x).symm
  · intro n m x
    change Veronese2Piece R d n m at x
    by_cases h : m ≤ d * n
    · simp [veronese2GrAlg, veronese2Add, veronese2Zero, h]
    · exact (ver_trivial h (veronese2Add (veronese2Zero R d n m) x)).trans
        (ver_trivial h x).symm
  · intro n1 m1 n2 m2 x
    by_cases h1 : m1 ≤ d * n1 <;>
      by_cases h2 : m2 ≤ d * n2 <;>
      by_cases h12 : m1 + m2 ≤ d * (n1 + n2) <;>
      simp [veronese2GrAlg, veronese2Mul, veronese2Zero, h1, h2, h12, bin_mul_zero]
  · intro n1 m1 n2 m2 y
    by_cases h1 : m1 ≤ d * n1 <;>
      by_cases h2 : m2 ≤ d * n2 <;>
      by_cases h12 : m1 + m2 ≤ d * (n1 + n2) <;>
      simp [veronese2GrAlg, veronese2Mul, veronese2Zero, h1, h2, h12, bin_zero_mul]
  · intro m x
    exact ver_trivial (R := R) (d := d) (n := 0) (m := m + 1) (by simp) x

private def monomial {R : Type} [CommRing R] {m : Nat} (j : Nat) :
    Fin (m + 1) → R := fun k => if k.val = j then 1 else 0

private theorem ver_monomial_nonzero {R : Type} [CommRing R] (hR : (1 : R) ≠ 0)
    {d n m j : Nat} (h : m ≤ d * n) (hj : j ≤ m) :
    ver_from_fun h (monomial (R := R) j) ≠ veronese2Zero R d n m := by
  intro he
  have hf : monomial (R := R) (m := m) j = (fun _ => 0) := by
    simpa [ver_from_fun, veronese2Zero, h] using he
  exact hR (by simpa [monomial] using congrFun hf ⟨j, by omega⟩)

private theorem foldl_at_index {R : Type} [CommRing R] (l : List Nat) (t : Nat) (v : R)
    (hn : l.Nodup) (a : R) :
    l.foldl (fun acc i => if i = t then acc + v else acc) a =
      a + if t ∈ l then v else 0 := by
  induction l generalizing a with
  | nil => simp
  | cons b bs ih =>
    obtain ⟨hb, hbs⟩ := List.nodup_cons.mp hn
    by_cases h : b = t
    · subst b
      simp [ih hbs, hb]
    · simp [ih hbs, h, Ne.symm h]

private theorem bin_mul_monomial {R : Type} [CommRing R] {p q j : Nat} (hj : j ≤ q)
    (f : Fin (p + 1) → R) (k : Fin (p + q + 1)) :
    binPolyMul f (monomial j) k =
      if h : j ≤ k.val ∧ k.val - j ≤ p then f ⟨k.val - j, by omega⟩ else 0 := by
  let t := k.val - j
  let v : R := if h : j ≤ k.val ∧ k.val - j ≤ p then f ⟨t, by dsimp [t]; omega⟩ else 0
  have hstep (a : R) (i : Nat) :
      (if h : i ≤ p ∧ i ≤ k.val ∧ k.val - i ≤ q then
        a + f ⟨i, by omega⟩ * monomial (m := q) j ⟨k.val - i, by omega⟩ else a) =
        (if i = t then a + v else a) := by
    by_cases hi : i = t
    · subst i
      by_cases h : j ≤ k.val ∧ k.val - j ≤ p
      · have h' : t ≤ p ∧ t ≤ k.val ∧ k.val - t ≤ q := by dsimp [t]; omega
        have hdiff : k.val - t = j := by dsimp [t]; omega
        rw [dif_pos h', if_pos rfl, show v = f ⟨t, by omega⟩ from dif_pos h]
        simp [monomial, hdiff]
      · have hv : v = 0 := dif_neg h
        rw [if_pos rfl, hv, add_zero]
        by_cases h' : t ≤ p ∧ t ≤ k.val ∧ k.val - t ≤ q
        · have hdiff : k.val - t ≠ j := by dsimp [t] at *; omega
          rw [dif_pos h']
          simp [monomial, hdiff]
        · rw [dif_neg h']
    · by_cases h : i ≤ p ∧ i ≤ k.val ∧ k.val - i ≤ q
      · have hdiff : k.val - i ≠ j := by dsimp [t] at hi; omega
        rw [dif_pos h, if_neg hi]
        simp [monomial, hdiff]
      · rw [dif_neg h, if_neg hi]
  unfold binPolyMul
  simp only [hstep, foldl_at_index _ _ _ List.nodup_range, zero_add, List.mem_range]
  change (if t < p + 1 then v else 0) = v
  by_cases ht : t < p + 1
  · rw [if_pos ht]
  · have h : ¬ (j ≤ k.val ∧ k.val - j ≤ p) := by dsimp [t] at ht; omega
    rw [if_neg ht, show v = 0 from dif_neg h]

private def ver_block {R : Type} [CommRing R] {d q : Nat} (hq : q ≤ d * 1) (t : Nat) :
    List (Σ a : Nat × Nat, (veronese2GrAlg R d).Piece a.1 a.2) :=
  ((List.range t).reverse).map fun j => ⟨(1, q), ver_from_fun hq (monomial j)⟩

private theorem ver_block_succ {R : Type} [CommRing R] {d q : Nat} (hq : q ≤ d * 1) (t : Nat) :
    ver_block (R := R) hq (t + 1) =
      ⟨(1, q), ver_from_fun hq (monomial t)⟩ :: ver_block hq t := by
  simp [ver_block, List.range_succ]

private theorem ver_block_rep {R : Type} [CommRing R] {d n p q : Nat}
    (hp : p ≤ d * n) (hq : q ≤ d * 1) (h : p + q ≤ d * (n + 1))
    (f : Fin (p + q + 1) → R) (t : Nat) (ht : t ≤ q + 1) :
    InHomogIdeal (veronese2GrAlg R d) (ver_block hq t) (n + 1) (p + q)
      (ver_from_fun h (fun k => if min k.val q < t then f k else 0)) := by
  induction t with
  | zero =>
    simpa [ver_block, ver_from_fun, veronese2GrAlg, veronese2Zero, h] using
      (ideal_zero (G := veronese2GrAlg R d) [] (n + 1) (p + q))
  | succ t ih =>
    have htq : t ≤ q := by omega
    let coeff (b : Fin (p + 1)) : R :=
      if min (b.val + t) q = t then f ⟨b.val + t, by have := b.isLt; omega⟩ else 0
    have heq (k : Fin (p + q + 1)) :
        (if min k.val q < t + 1 then f k else 0) =
          binPolyMul coeff (monomial t) k + (if min k.val q < t then f k else 0) := by
      have hkmin : min k.val q ≤ k.val := min_le_left _ _
      rw [bin_mul_monomial htq]
      by_cases hk : t ≤ k.val ∧ k.val - t ≤ p
      · have he : k.val - t + t = k.val := Nat.sub_add_cancel hk.1
        rw [dif_pos hk]
        by_cases hkt : min k.val q = t
        · simp [coeff, he, hkt]
        · have hiff : min k.val q < t + 1 ↔ min k.val q < t := by omega
          simp [coeff, he, hkt, hiff]
      · have hkt : min k.val q ≠ t := by
          intro he
          apply hk
          have hb := k.isLt
          by_cases hle : k.val ≤ q
          · rw [min_eq_left hle] at he
            omega
          · rw [min_eq_right (by omega : q ≤ k.val)] at he
            omega
        have hiff : min k.val q < t + 1 ↔ min k.val q < t := by omega
        simp only [dif_neg hk, zero_add, hiff]
    rw [ver_block_succ]
    refine Or.inr ⟨n, p, rfl, rfl, ver_from_fun hp coeff, _, ih (by omega), ?_⟩
    change _ = veronese2Add (veronese2Mul (ver_from_fun hp coeff) (ver_from_fun hq (monomial t))) _
    rw [ver_mul_from_fun hp hq h, ver_add_from_fun]
    exact congrArg (ver_from_fun h) (funext heq)

private theorem ver_fg (R : Type) [CommRing R] (d : Nat) (hR : (1 : R) ≠ 0) :
    HasFinGenIrrelIdeal (veronese2GrAlg R d) := by
  let G := veronese2GrAlg R d
  let deg (j : Fin (d + 1)) : j.val ≤ d * 1 :=
    by simpa using Nat.le_of_lt_succ j.isLt
  let block (j : Fin (d + 1)) := ver_block (R := R) (deg j) (j.val + 1)
  let gens := (List.finRange (d + 1)).flatMap block
  refine ⟨gens, ?_, ?_⟩
  · intro e he
    obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp he
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
    have hib : i ≤ j.val := by simpa [Nat.lt_succ_iff] using hi
    exact ⟨le_rfl, ver_monomial_nonzero hR (deg j) hib⟩
  · intro n m hn x
    by_cases h : m ≤ d * n
    · let q := min m d
      let p := m - q
      let a := n - 1
      have hq : q ≤ d := min_le_right _ _
      have hq' : q ≤ m := min_le_left _ _
      have hnEq : a + 1 = n := Nat.sub_add_cancel hn
      have hmEq : p + q = m := Nat.sub_add_cancel hq'
      have hdEq : d * a + d = d * n := by
        simpa [Nat.mul_add] using congrArg (d * ·) hnEq
      have hp : p ≤ d * a := by
        by_cases hm : m ≤ d
        · simp [p, q, min_eq_left hm]
        · have hqd : q = d := min_eq_right (by omega)
          omega
      have hv : p + q ≤ d * (a + 1) := by rwa [hmEq, hnEq]
      let j : Fin (d + 1) := ⟨q, by omega⟩
      have hblock : (block j).Sublist gens := flatMap_block block (by simp)
      have hall : ∀ y : G.Piece (a + 1) (p + q), InHomogIdeal G gens (a + 1) (p + q) y := by
        intro y
        apply ideal_sublist hblock
        change Veronese2Piece R d (a + 1) (p + q) at y
        let f : Fin (p + q + 1) → R := cast (by unfold Veronese2Piece; rw [if_pos hv]) y
        have hy : ver_from_fun hv f = y := by simp [ver_from_fun, f]
        rw [← hy]
        have hrep := ver_block_rep hp (deg j) hv f (q + 1) (by rfl)
        change InHomogIdeal G (block j) (a + 1) (p + q)
          (ver_from_fun hv (fun k => if min k.val q < q + 1 then f k else 0)) at hrep
        have hf : (fun k : Fin (p + q + 1) => if min k.val q < q + 1 then f k else 0) = f := by
          funext k
          exact if_pos (Nat.lt_succ_of_le (min_le_right _ _))
        rwa [hf] at hrep
      rw [hmEq, hnEq] at hall
      exact hall x
    · have hx : x = G.zero n m := ver_trivial h x
      rw [hx]
      exact ideal_zero gens n m

theorem OMA.solution : type_of% @OMA.S_mo_131639.main := by
  refine ⟨support_max_slope, unbounded_slope, ?_, ?_, ?_, ?_⟩
  · intro R _ d hR hd
    refine ⟨ver_valid R d, ver_fg R d hR, ?_, ?_⟩
    · intro _ n m _ ⟨x, hx⟩
      by_contra hm
      exact hx (ver_trivial (by simpa using hm) x)
    · intro hd'
      have hm : 2 ≤ d * 1 := by simpa using hd'
      refine ⟨⟨ver_from_fun hm (monomial 0), ver_monomial_nonzero hR hm (by omega)⟩, ?_⟩
      intro n1 n2 h1 h2
      omega
  · exact elliptic_dim
  · exact fun R _ d r hR hd hr => ⟨elliptic_valid R d r, elliptic_fg R d r hR hd hr⟩
  · exact fun R _ d hR hd => ⟨elliptic_valid R d 0, elliptic_not_fg R d hR hd⟩
