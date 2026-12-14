import OMAReductions.R_oeis_a351871_R1
import Mathlib

/-!
# Strict weights and arithmetic returns on a primitive ray

Reduction oeis-a351871.R1.H2.R3 of the mixed branch oeis-a351871.R1.H2.
Credit: @yxchen-leo. The parent dichotomy is due to @neurofoo.

This separates two mechanisms for escape. The first would defeat
bounded comparison weights for the actual gcd word, even starting at
a coprime pair. Under the weight bound, large values must repeatedly
come from steps whose two inputs have a small sum after normalization
by their gcd. The second mechanism would then have to be an exact
arithmetic progression on a single primitive ray.

* ray_segment and uniform_rays control all short transitions between
  such rays. A loss of primitive slope costs a factor of at least two.
* prefix_bound and tighten compare the orbit with the weights. In
  clustered_records, large record scales have nearby predecessors.
* matched_return follows predecessors until the primitive pair and
  residue match. The segment then works for every lap.
* escaping_hit allows H1 to be restricted to coprime starts.
* necessary proves the converse as a check on the two hypotheses.

This leaves both H1 and H2 open.
-/

namespace OMA.R_oeis_a351871_R1_H2_R3

open OMA.S_oeis_a351871

/-- For each mixed coprime start, the actual gcd word admits bounded
positive integer weights with unit slack. The least weights start at
1,1 and take 1 plus the ceiling of the sum divided by the current gcd. -/
def H1 : Prop := ∀ x y : ℕ, 0 < x → 0 < y → ¬(Odd x ∧ Odd y) → x.Coprime y →
  ∃ (B : ℕ) (w : ℕ → ℕ), ∀ i : ℕ,
    let g := (term x y i).gcd (term x y (i+1))
    0 < w i ∧ w i ≤ B ∧ w i+w (i+1)+g ≤ g*w (i+2)

/-- There is no mixed orbit that advances by a positive arithmetic
step along the same primitive ray at all multiples of a fixed period.
The gcd at the distinguished phase would increase without bound. -/
def H2 : Prop := ∀ a b t d P : ℕ, 0 < a → 0 < b → a.Coprime b →
  0 < t → 0 < d → 0 < P → ¬(Odd (a*t) ∧ Odd (b*t)) →
  (∀ k : ℕ, st (a*(t+k*d)) (b*(t+k*d)) P =
    (a*(t+(k+1)*d),b*(t+(k+1)*d))) → False

/- A finite uniform bound for monotone predicates. -/
lemma uniform_nat (B : ℕ) (P : ℕ → ℕ → Prop)
    (mono : ∀ i K L, K ≤ L → P i K → P i L)
    (ex : ∀ i ≤ B, ∃ K, P i K) : ∃ K, ∀ i ≤ B, P i K := by
  induction B with
  | zero =>
    obtain ⟨K,h⟩ := ex 0 le_rfl
    exact ⟨K,fun i hi => (Nat.eq_zero_of_le_zero hi).symm ▸ h⟩
  | succ B ih =>
    obtain ⟨K,hK⟩ := ih (fun i hi => ex i (by omega))
    obtain ⟨L,hL⟩ := ex (B+1) le_rfl
    refine ⟨K+L,?_⟩
    intro i hi
    by_cases h : i ≤ B
    · exact mono i K _ (by omega) (hK i h)
    obtain rfl : i = B+1 := by omega
    exact mono _ L _ (by omega) hL

lemma state_add (x y i j : ℕ) : st x y (i+j) = st (st x y i).1 (st x y i).2 j := by
  induction j with
  | zero => simp [st]
  | succ j ih => rw [Nat.add_succ, st, st, ih]

lemma state_first (x y i : ℕ) :
    st x y (i+1) = st y (x.gcd y + (x+y)/(x.gcd y)) i := by
  rw [Nat.add_comm, state_add]
  rfl

lemma state_pos {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (n : ℕ) :
    0 < term x y n ∧ 0 < term x y (n+1) := by
  induction n with
  | zero => exact ⟨hx,hy⟩
  | succ n ih => exact ⟨ih.2, Nat.add_pos_left (Nat.gcd_pos_of_pos_left _ ih.1) _⟩

lemma ray_det_bound {a b r s : ℕ} (hne : a*s ≠ b*r) (t : ℕ) :
    (a*t+r).gcd (b*t+s) ≤ a*s+b*r := by
  let g := (a*t+r).gcd (b*t+s)
  have ha : g ∣ a*(b*t+s) := dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _
  have hb : g ∣ b*(a*t+r) := dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _
  rw [show a*(b*t+s) = a*b*t+a*s by ring] at ha
  rw [show b*(a*t+r) = a*b*t+b*r by ring] at hb
  rcases lt_or_gt_of_ne hne with h|h
  · have hh := Nat.dvd_sub hb ha
    rw [Nat.add_sub_add_left] at hh
    have := Nat.le_of_dvd (by omega : 0 < b*r-a*s) hh
    exact le_trans this (by omega)
  · have hh := Nat.dvd_sub ha hb
    rw [Nat.add_sub_add_left] at hh
    have := Nat.le_of_dvd (by omega : 0 < a*s-b*r) hh
    exact le_trans this (by omega)

lemma ray_det_shift {a b r s t z : ℕ} (hne : a*s ≠ b*r)
    (hx : 0 < a*t+r) (hz : ∀ i ≤ a*s+b*r, 0 < i → i ∣ z) :
    (a*(t+z)+r).gcd (b*(t+z)+s) = (a*t+r).gcd (b*t+s) := by
  have h := hz _ (ray_det_bound hne t) (Nat.gcd_pos_of_pos_left _ hx)
  have h' := hz _ (ray_det_bound hne (t+z)) (Nat.gcd_pos_of_pos_left _ (by rw [Nat.mul_add]; omega))
  rw [show a*(t+z)+r=a*t+r+a*z by ring, show b*(t+z)+s=b*t+s+b*z by ring] at h' ⊢
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd
      ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_right h' a)).mpr (Nat.gcd_dvd_left _ _))
      ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_right h' b)).mpr (Nat.gcd_dvd_right _ _))
  · exact Nat.dvd_gcd
      (Nat.dvd_add (Nat.gcd_dvd_left _ _) (dvd_mul_of_dvd_right h a))
      (Nat.dvd_add (Nat.gcd_dvd_right _ _) (dvd_mul_of_dvd_right h b))

lemma ray_zero {a b r s : ℕ} (ha : 0 < a) (hc : a.Coprime b) (eq : a*s=b*r) :
    ∃ k, r=a*k ∧ s=b*k := by
  obtain ⟨k,hk⟩ := hc.dvd_of_dvd_mul_left (show a ∣ b*r from ⟨s,eq.symm⟩)
  refine ⟨k,hk,Nat.eq_of_mul_eq_mul_left ha ?_⟩
  rw [eq,hk]
  ring

lemma proportional_step {a b k t : ℕ} (hc : a.Coprime b) (hx : 0 < a*t+a*k) (n : ℕ) :
    st (a*t+a*k) (b*t+b*k) (n+1) = st (b*t+b*k) (1*t+(k+a+b)) n := by
  rw [state_first, ← Nat.mul_add, ← Nat.mul_add, Nat.gcd_mul_right,
    hc.gcd_eq_one,Nat.one_mul, ← Nat.add_mul]
  have ht : 0 < t+k := by rw [← Nat.mul_add] at hx; exact Nat.pos_of_mul_pos_left hx
  rw [Nat.mul_div_cancel _ ht]
  rw [Nat.one_mul,show t+k+(a+b)=t+(k+a+b) by omega,Nat.mul_add]

lemma constant_step {a b r s t g : ℕ} (hg : (a*t+r).gcd (b*t+s) = g)
    (pg : 0 < g) (hd : g ∣ a+b) (n : ℕ) :
    st (a*t+r) (b*t+s) (n+1) = st (b*t+s) ((a+b)/g*t+(g+(r+s)/g)) n := by
  rw [state_first,hg]
  have e : a*t+r+(b*t+s) = (r+s)+g*((a+b)/g*t) := by
    rw [← Nat.mul_assoc,Nat.mul_div_cancel' hd]
    ring
  rw [e,Nat.add_mul_div_left _ _ pg,show g+((r+s)/g+(a+b)/g*t)=(a+b)/g*t+(g+(r+s)/g) by omega]

lemma divided_step {a b r s t g : ℕ} (hg : (a*t+r).gcd (b*t+s) = g)
    (pg : 0 < g) (n : ℕ) :
    let m := t%g
    let h := (b*g).gcd (a+b)
    let v := h*(t/g)
    st (a*t+r) (b*t+s) (n+1) =
      st ((b*g)/h*v+(b*m+s)) ((a+b)/h*v+(g+((a+b)*m+(r+s))/g)) n := by
  dsimp only
  let h := (b*g).gcd (a+b)
  have first : b*t+s=b*g/h*(h*(t/g))+(b*(t%g)+s) := by
    rw [← Nat.mul_assoc, Nat.div_mul_cancel (show h ∣ b*g from Nat.gcd_dvd_left _ _)]
    conv_lhs => rw [← Nat.mod_add_div t g]
    ring
  have second : a*t+r+(b*t+s) = ((a+b)*(t%g)+(r+s)) + g*((a+b)*(t/g)) := by
    conv_lhs => rw [← Nat.mod_add_div t g]
    ring
  rw [state_first,hg,second,Nat.add_mul_div_left _ _ pg,first]
  rw [← Nat.mul_assoc ((a+b)/h), Nat.div_mul_cancel (show h ∣ a+b from Nat.gcd_dvd_right _ _)]
  congr 1
  omega

lemma normalized_halves {a b g : ℕ} (hc : a.Coprime b) (pg : 0 < g) (h : ¬g ∣ a+b) :
    2*((b*g).gcd (a+b)) ≤ g := by
  have hc' : b.Coprime (a+b) := by
    show b.gcd (a+b)=1
    rw [Nat.gcd_add_self_right, hc.symm.gcd_eq_one]
  rw [hc'.gcd_mul_left_cancel g]
  let d := g.gcd (a+b)
  have hn : d ≠ g := by intro e; exact h (e ▸ (show d ∣ a+b from Nat.gcd_dvd_right _ _))
  obtain ⟨k,hk⟩ := show d ∣ g from Nat.gcd_dvd_left _ _
  have hk2 : 2 ≤ k := by
    by_contra! hl
    rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl <;> simp at hk <;> omega
  change 2*d ≤ g
  exact (Nat.mul_le_mul_right _ hk2).trans_eq (by rw [Nat.mul_comm, ← hk])

lemma primitive_unique {a b c d : ℕ} (ha : 0 < a)
    (hab : a.Coprime b) (hcd : c.Coprime d) (e : a*d=b*c) : a=c ∧ b=d := by
  obtain ⟨k,hk,hl⟩ := ray_zero ha hab e
  have hg := hcd.gcd_eq_one
  rw [hk,hl,Nat.gcd_mul_right,hab.gcd_eq_one,Nat.one_mul] at hg
  rw [hg,Nat.mul_one] at hk hl
  exact ⟨hk.symm,hl.symm⟩

lemma ray_init {a b c d : ℕ} (r s : ℕ) (ha : 0 < a) (hc : 0 < c)
    (hab : a.Coprime b) (hcd : c.Coprime d) :
    ∃ K : ℕ, ∀ t u : ℕ, st (a*t+r) (b*t+s) 0 = (c*u,d*u) →
      2*u ≤ t+K ∨ (t ≤ u ∧ u ≤ t+K ∧ ∀ z : ℕ, (∀ i ≤ K, 0 < i → i ∣ z) →
        st (a*(t+z)+r) (b*(t+z)+s) 0 = (c*(u+z),d*(u+z))) := by
  refine ⟨2*(a*(d*r+c*s)+r),?_⟩
  intro t u h
  obtain ⟨hx,hy⟩ := Prod.mk.inj h
  by_cases he : a*d=b*c
  · obtain ⟨rfl,rfl⟩ := primitive_unique ha hab hcd he
    right
    refine ⟨Nat.le_of_mul_le_mul_left (by omega) ha, Nat.le_of_mul_le_mul_left ?_ ha,?_⟩
    · rw [Nat.mul_add, ← hx]
      have := Nat.le_mul_of_pos_left (2*(a*(b*r+a*s)+r)) ha
      omega
    · intro z _
      simp only [st,Nat.mul_add,Prod.mk.injEq]
      omega
  left
  have hrel : d*(a*t+r)=c*(b*t+s) := by rw [hx,hy]; ring
  have ht : t ≤ d*r+c*s := by
    rcases lt_or_gt_of_ne he with h|h
    · have hh := Nat.mul_le_mul_right t h
      nlinarith only [hh,hrel, Nat.zero_le (c*s)]
    · have hh := Nat.mul_le_mul_right t h
      nlinarith only [hh,hrel, Nat.zero_le (d*r)]
  have := Nat.mul_le_mul_left a ht
  have := Nat.le_mul_of_pos_left u hc
  omega

/-- For each bounded itinerary between primitive rays, either the output scale
is at most half the input scale up to a constant, or the whole segment can be
translated with unit slope by every multiple of a fixed integer. -/
lemma ray_segment (n a b r s c d : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hc : 0 < c) (hcd : c.Coprime d) :
    ∃ K : ℕ, ∀ t u : ℕ, 0 < a*t+r → 0 < b*t+s →
      st (a*t+r) (b*t+s) n = (c*u,d*u) →
      2*u ≤ t+K ∨ (t ≤ u ∧ u ≤ t+K ∧ ∀ z : ℕ, (∀ i ≤ K, 0 < i → i ∣ z) →
        st (a*(t+z)+r) (b*(t+z)+s) n = (c*(u+z),d*(u+z))) := by
  induction n generalizing a b r s with
  | zero =>
    obtain ⟨K,h⟩ := ray_init r s ha hc hab hcd
    exact ⟨K,fun t u _ _ => h t u⟩
  | succ n ih =>
    by_cases eq : a*s = b*r
    · obtain ⟨k,rfl,rfl⟩ := ray_zero ha hab eq
      obtain ⟨K,hK⟩ := ih b 1 (b*k) (k+a+b) hb (by omega) (Nat.coprime_one_right _)
      refine ⟨K,?_⟩
      intro t u hx hy h
      rw [proportional_step hab hx] at h
      rcases hK t u hy (by omega) h with hl | ⟨ht,hu,hs⟩
      · exact Or.inl hl
      right
      refine ⟨ht,hu,?_⟩
      intro z hz
      have hx' : 0 < a*(t+z)+a*k := by rw [Nat.mul_add]; omega
      rw [proportional_step hab hx']
      exact hs z hz
    let D := a*s+b*r
    let P (g m K : ℕ) := ∀ t u : ℕ, 0 < a*t+r → 0 < b*t+s →
      (a*t+r).gcd (b*t+s) = g → t%g=m →
      st (a*t+r) (b*t+s) (n+1) = (c*u,d*u) →
      2*u ≤ t+K ∨ (t ≤ u ∧ u ≤ t+K ∧ ∀ z : ℕ, (∀ i ≤ K, 0 < i → i ∣ z) →
        st (a*(t+z)+r) (b*(t+z)+s) (n+1) = (c*(u+z),d*(u+z)))
    have mono : ∀ g m K L, K ≤ L → P g m K → P g m L := by
      intro g m K L e h t u hx hy hg hm he
      rcases h t u hx hy hg hm he with hl | ⟨ht,hu,hs⟩
      · exact Or.inl (by omega)
      exact Or.inr ⟨ht,by omega,fun z hz => hs z (fun i hi => hz i (hi.trans e))⟩
    have ex : ∀ g ≤ D, ∀ m ≤ D, ∃ K, P g m K := by
      intro g _ m _
      by_cases pg : 0 < g
      · by_cases hd : g ∣ a+b
        · have ph := Nat.div_pos (Nat.le_of_dvd (by omega) hd) pg
          have cp : b.Coprime ((a+b)/g) := by
            apply Nat.Coprime.of_dvd_right (Nat.div_dvd_of_dvd hd)
            show b.gcd (a+b) = 1
            rw [Nat.gcd_add_self_right,hab.symm.gcd_eq_one]
          obtain ⟨K,hK⟩ := ih b ((a+b)/g) s (g+(r+s)/g) hb ph cp
          refine ⟨K+D,?_⟩
          intro t u hx hy hg _ h
          rw [constant_step hg pg hd] at h
          rcases hK t u hy (Nat.add_pos_right _ (Nat.add_pos_left pg _)) h with hl | ⟨ht,hu,hs⟩
          · exact Or.inl (by omega)
          refine Or.inr ⟨ht,by omega,?_⟩
          intro z hz
          have hg' := (ray_det_shift (z:=z) eq hx (fun i hi => hz i (by dsimp [D]; omega))).trans hg
          rw [constant_step hg' pg hd]
          exact hs z (fun i hi => hz i (by omega))
        · let h := (b*g).gcd (a+b)
          have pbg := Nat.mul_pos hb pg
          have ph : 0 < h := Nat.gcd_pos_of_pos_left _ pbg
          have fh : h ∣ b*g := Nat.gcd_dvd_left _ _
          have sh : h ∣ a+b := Nat.gcd_dvd_right _ _
          obtain ⟨K,hK⟩ := ih (b*g/h) ((a+b)/h) (b*m+s) (g+((a+b)*m+(r+s))/g)
            (Nat.div_pos (Nat.le_of_dvd pbg fh) ph)
            (Nat.div_pos (Nat.le_of_dvd (by omega) sh) ph)
            (Nat.coprime_div_gcd_div_gcd ph)
          refine ⟨2*K,?_⟩
          intro t u _ hy hg hm he
          subst m
          let v := h*(t/g)
          have hhalf : 2*v ≤ t := by
            rw [show 2*v=2*h*(t/g) by dsimp [v]; ring]
            exact (Nat.mul_le_mul_right _ (normalized_halves hab pg hd)).trans (Nat.mul_div_le _ _)
          have pp : 0 < b*g/h*v+(b*(t%g)+s) := by
            dsimp only [v]
            rw [← Nat.mul_assoc,Nat.div_mul_cancel fh]
            conv at hy => rhs; rw [← Nat.mod_add_div t g]
            convert hy using 1
            ring
          rw [divided_step hg pg] at he
          rcases hK v u pp (Nat.add_pos_right _ (Nat.add_pos_left pg _)) he with hl | ⟨_,hu,_⟩ <;> exact Or.inl (by omega)
      · refine ⟨0,?_⟩
        intro t u hx _ hg
        exact False.elim (pg (hg ▸ Nat.gcd_pos_of_pos_left (b*t+s) hx))
    obtain ⟨K,hK⟩ := uniform_nat D (fun g K => ∀ m ≤ D, P g m K)
      (fun g K L le h m hm => mono g m K L le (h m hm))
      (fun g hg => uniform_nat D (P g) (mono g) (ex g hg))
    refine ⟨K,?_⟩
    intro t u hx hy he
    have hD := ray_det_bound eq t
    exact hK _ hD _ ((Nat.mod_lt t (Nat.gcd_pos_of_pos_left _ hx)).le.trans hD) t u hx hy rfl rfl he

/-- Uniform constants over bounded lengths and both bounded ray directions. -/
lemma uniform_rays (H C : ℕ) :
    ∃ K : ℕ, ∀ n ≤ H, ∀ a ≤ C, ∀ b ≤ C, ∀ c ≤ C, ∀ d ≤ C,
      0 < a → 0 < b → a.Coprime b → 0 < c → c.Coprime d →
      ∀ t u : ℕ, 0 < t → st (a*t) (b*t) n = (c*u,d*u) →
      2*u ≤ t+K ∨ (t ≤ u ∧ u ≤ t+K ∧ ∀ z : ℕ, K.factorial ∣ z →
        st (a*(t+z)) (b*(t+z)) n = (c*(u+z),d*(u+z))) := by
  let F := Fin (H+1) × Fin (C+1) × Fin (C+1) × Fin (C+1) × Fin (C+1)
  have pick : ∀ j : F, ∃ K : ℕ,
      let n := j.1.val
      let a := j.2.1.val
      let b := j.2.2.1.val
      let c := j.2.2.2.1.val
      let d := j.2.2.2.2.val
      0 < a → 0 < b → a.Coprime b → 0 < c → c.Coprime d →
      ∀ t u : ℕ, 0 < t → st (a*t) (b*t) n = (c*u,d*u) →
      2*u ≤ t+K ∨ (t ≤ u ∧ u ≤ t+K ∧ ∀ z : ℕ, (∀ i ≤ K, 0 < i → i ∣ z) →
        st (a*(t+z)) (b*(t+z)) n = (c*(u+z),d*(u+z))) := by
    rintro ⟨⟨n,_⟩,⟨a,_⟩,⟨b,_⟩,⟨c,_⟩,⟨d,_⟩⟩
    dsimp only
    by_cases good : 0 < a ∧ 0 < b ∧ a.Coprime b ∧ 0 < c ∧ c.Coprime d
    · obtain ⟨ha,hb,hab,hc,hcd⟩ := good
      obtain ⟨K,hK⟩ := ray_segment n a b 0 0 c d ha hb hab hc hcd
      exact ⟨K,fun _ _ _ _ _ t u ht => hK t u (Nat.mul_pos ha ht) (Nat.mul_pos hb ht)⟩
    · exact ⟨0,fun ha hb hab hc hcd => False.elim (good ⟨ha,hb,hab,hc,hcd⟩)⟩
  choose f hf using pick
  let K := Finset.univ.sup f
  refine ⟨K,?_⟩
  intro n hn a ba b bb c bc d bd ha hb hab hc hcd t u ht e
  let j : F := (⟨n,by omega⟩,⟨a,by omega⟩,⟨b,by omega⟩,⟨c,by omega⟩,⟨d,by omega⟩)
  have le : f j ≤ K := Finset.le_sup (f:=f) (Finset.mem_univ j)
  rcases hf j ha hb hab hc hcd t u ht e with hl | ⟨h1,h2,h3⟩
  · exact Or.inl (by omega)
  exact Or.inr ⟨h1,by omega,fun z hz => h3 z (fun i hi ip => (Nat.dvd_factorial ip (hi.trans le)).trans hz)⟩

/-- Truncating a divisor at C preserves the strict weight inequality
when both input weights sum to at most C. -/
lemma clip_weight {p q r g C : ℕ} (hs : 0 < p+q) (hp : p+q ≤ C)
    (hw : p+q+g ≤ g*r) : p+q+min g C ≤ min g C*r := by
  rcases Nat.le_total g C with h|h
  · rwa [min_eq_left h]
  rw [min_eq_right h]
  have hr : 2 ≤ r := by
    by_contra! hh
    have := Nat.mul_le_mul_left g (show r ≤ 1 by omega)
    omega
  have := Nat.mul_le_mul_left C hr
  omega

lemma clip_value {x y z g C : ℕ} (hprod : (x+y)/g*g=x+y)
    (hz : z=g+(x+y)/g) (hbig : C ≤ (x+y)/g) :
    min g C*z ≤ x+y+min g C*C := by
  let e := min g C
  have he : e ≤ g := min_le_left _ _
  have ht : e ≤ C := min_le_right _ _
  have heq : e ≤ (x+y)/g := ht.trans hbig
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le he
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le heq
  change e*z ≤ x+y+e*C
  have hp : (e+l)*(e+k)=x+y := by rw [← hl, ← hk]; exact hprod
  have hzz : z = e+k+(e+l) := by rw [← hl,← hk,hz]
  rw [hzz,← hp]
  nlinarith only [Nat.zero_le (k*l),Nat.mul_le_mul_left e ht]

/-- Comparison for one step outside a primitive ray of small height. -/
lemma weight_step {x y z p q r g C D U : ℕ} (pg : 0 < g) (ps : 0 < p+q) (hp : p+q ≤ C)
    (hw : p+q+g ≤ g*r) (hprod : (x+y)/g*g=x+y) (hz : z=g+(x+y)/g) (hbig : C ≤ (x+y)/g)
    (hx : D*x ≤ U*p) (hy : D*y ≤ U*q) :
    D*z+U ≤ U*r+D*C := by
  have hw' := clip_weight ps hp hw
  have hz' := clip_value hprod hz hbig
  apply Nat.le_of_mul_le_mul_left (c:=min g C) _ (by omega)
  nlinarith only [Nat.mul_le_mul_left U hw',Nat.mul_le_mul_left D hz',hx,hy]

/-- Between exceptional steps, the weighted comparison is invariant.
At an exceptional step the new coordinate is at most the scale plus C. -/
lemma prefix_bound {f w g : ℕ → ℕ} {E : ℕ → Prop} {C D U T : ℕ}
    (pw : ∀ i, 0 < w i)
    (small : ∀ i, E i → f (i+2) ≤ g i+C)
    (large : ∀ i, ¬E i → ∀ D U : ℕ, D*f i ≤ U*w i → D*f (i+1) ≤ U*w (i+1) →
      D*f (i+2)+U ≤ U*w (i+2)+D*C)
    (start : D*f 0 ≤ U) (next : D*f 1 ≤ U) (bound : D*(T+C) ≤ U)
    (n : ℕ) (h : ∀ i < n, E i → g i ≤ T) :
    D*f n ≤ U*w n ∧ D*f (n+1) ≤ U*w (n+1) := by
  induction n with
  | zero =>
    exact ⟨start.trans (Nat.le_mul_of_pos_right _ (pw _)),
      next.trans (Nat.le_mul_of_pos_right _ (pw _))⟩
  | succ n ih =>
    obtain ⟨hx,hy⟩ := ih (fun i hi => h i (by omega))
    refine ⟨hy,?_⟩
    by_cases he : E n
    · have hh := small n he
      have hb := h n (by omega) he
      exact (Nat.mul_le_mul_left D (show f (n+2) ≤ T+C by omega)).trans
        (bound.trans (Nat.le_mul_of_pos_right _ (pw _)))
    have := large n he D U hx hy
    rw [Nat.mul_add] at bound
    change D*f (n+2) ≤ U*w (n+2)
    omega

lemma unbounded_scales {f w g : ℕ → ℕ} {E : ℕ → Prop} {B C : ℕ}
    (pw : ∀ i, 0 < w i) (bw : ∀ i, w i ≤ B)
    (small : ∀ i, E i → f (i+2) ≤ g i+C)
    (large : ∀ i, ¬E i → ∀ D U : ℕ, D*f i ≤ U*w i → D*f (i+1) ≤ U*w (i+1) →
      D*f (i+2)+U ≤ U*w (i+2)+D*C)
    (esc : ∀ L : ℕ, ∃ i, L < f i) (L : ℕ) :
    ∃ n, E n ∧ L < g n ∧ ∀ i ≤ n, E i → g i ≤ g n := by
  classical
  have hex : ∃ i, E i ∧ L < g i := by
    by_contra! neg
    let U := f 0+f 1+L+C
    obtain ⟨n,hn⟩ := esc (U*B)
    have h := (prefix_bound (D:=1) (U:=U) (T:=L) pw small large
      (by dsimp [U]; omega) (by dsimp [U]; omega) (by dsimp [U]; omega) n
      (fun i _ => neg i)).1
    have := Nat.mul_le_mul_left U (bw n)
    omega
  obtain ⟨h1,h2⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex,h1,h2,?_⟩
  intro i hi he
  rcases hi.eq_or_lt with rfl|hlt
  · exact le_rfl
  have := Nat.find_min hex hlt
  exact le_of_not_gt fun hgt => this ⟨he,h2.trans hgt⟩

/-- The strict unit of slack in the weight recurrence reduces a normalized
upper bound by one after two consecutive ordinary steps. -/
lemma tighten {f w : ℕ → ℕ} {B C D T : ℕ} {E : ℕ → Prop}
    (bw : ∀ i, w i ≤ B) (ht : D*C ≤ T)
    (large : ∀ i, ¬E i → ∀ D U : ℕ, D*f i ≤ U*w i → D*f (i+1) ≤ U*w (i+1) →
      D*f (i+2)+U ≤ U*w (i+2)+D*C)
    (k r j : ℕ) (hr : B ≤ r)
    (none : ∀ i, j ≤ i → i < j+2*k → ¬E i)
    (hx : D*f j ≤ (r+k)*T*w j) (hy : D*f (j+1) ≤ (r+k)*T*w (j+1)) :
    D*f (j+2*k) ≤ r*T*w (j+2*k) ∧ D*f (j+2*k+1) ≤ r*T*w (j+2*k+1) := by
  induction k generalizing r with
  | zero => simpa only [Nat.mul_zero,Nat.add_zero] using And.intro hx hy
  | succ k ih =>
    have idx : r+(k+1)=r+1+k := by omega
    rw [idx] at hx hy
    let n := j+2*k
    obtain ⟨h1,h2⟩ := ih (r+1) (by omega) (fun i h hi => none i h (by omega)) hx hy
    have step (i : ℕ) (hi : i=n ∨ i=n+1)
        (h1 : D*f i ≤ (r+1)*T*w i) (h2 : D*f (i+1) ≤ (r+1)*T*w (i+1)) :
        D*f (i+2) ≤ r*T*w (i+2) := by
      have hl := large i (none i (by dsimp [n] at hi; omega) (by dsimp [n] at hi; omega))
        D ((r+1)*T) h1 h2
      have hb := Nat.mul_le_mul_right T ((bw (i+2)).trans hr)
      nlinarith only [hl,hb,ht]
    have h3 := step n (Or.inl rfl) h1 h2
    have h4 := step (n+1) (Or.inr rfl) h2 (h3.trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (by omega : r ≤ r+1))))
    rw [show j+2*(k+1)=n+2 by dsimp [n]; omega]
    exact ⟨h3,h4⟩

/-- Once a record scale is sufficiently large, all scales above half
that record in its prefix have another exceptional step close behind. -/
lemma clustered_records {f w g : ℕ → ℕ} {E : ℕ → Prop} {B C : ℕ}
    (pw : ∀ i, 0 < w i) (bw : ∀ i, w i ≤ B) (bg : ∀ i, g i ≤ f i)
    (small : ∀ i, E i → f (i+2) ≤ g i+C)
    (large : ∀ i, ¬E i → ∀ D U : ℕ, D*f i ≤ U*w i → D*f (i+1) ≤ U*w (i+1) →
      D*f (i+2)+U ≤ U*w (i+2)+D*C)
    (esc : ∀ L : ℕ, ∃ i, L < f i) :
    ∃ H : ℕ, ∀ M : ℕ, ∃ n, E n ∧ M < g n ∧ (∀ i ≤ n, E i → g i ≤ g n) ∧
      ∀ i ≤ n, g n < 2*g i → ∃ j < i, i-j ≤ H ∧ E j := by
  let D := 2*(B*B)
  let R := 2*D
  let H := 2*R
  refine ⟨H,?_⟩
  intro M
  obtain ⟨L,hL⟩ := uniform_nat H (fun i l => g i ≤ l)
    (fun _ _ _ h1 h2 => h2.trans h1) (fun i _ => ⟨g i,le_rfl⟩)
  obtain ⟨n,en,ht,recn⟩ := unbounded_scales pw bw small large esc
    (M+2*L+f 0+f 1+C+D*C)
  refine ⟨n,en,by omega,recn,?_⟩
  intro i hi hg
  have hiH : H ≤ i := by
    by_contra! h
    have := hL i h.le
    omega
  let T := g n
  let j := i-H
  have ij : j+2*R=i := Nat.sub_add_cancel hiH
  have u : D*(T+C) ≤ (B+R)*T := by
    have hh : C ≤ T := by dsimp [T]; omega
    dsimp [R]
    nlinarith only [Nat.mul_le_mul_left D hh,Nat.zero_le (B*T)]
  have ht0 : D*f 0 ≤ (B+R)*T :=
    (Nat.mul_le_mul_left D (show f 0 ≤ T+C by dsimp [T]; omega)).trans u
  have ht1 : D*f 1 ≤ (B+R)*T :=
    (Nat.mul_le_mul_left D (show f 1 ≤ T+C by dsimp [T]; omega)).trans u
  obtain ⟨hx,hy⟩ := prefix_bound pw small large ht0 ht1 u j
    (fun l hl => recn l (by omega))
  by_contra no
  have hn : ∀ l, j ≤ l → l < j+2*R → ¬E l := by
    intro l hl hl' e
    exact no ⟨l,by omega,by dsimp [j,H] at *; omega,e⟩
  have h := (tighten bw (by dsimp [T]; omega : D*C ≤ T) large R B j le_rfl hn hx hy).1
  rw [ij] at h
  have hh := (Nat.mul_le_mul_left D (bg i)).trans (h.trans (Nat.mul_le_mul_left _ (bw i)))
  have hb := (pw 0).trans_le (bw 0)
  have lt := Nat.mul_lt_mul_of_pos_left hg (Nat.mul_pos hb hb)
  dsimp [D,T] at hh
  nlinarith only [hh,lt]

/-- Trace a long path backwards. If each edge loses at most K and can be
composed, two vertices of the path have the same color. -/
lemma repeated_color {α : Type} [Fintype α] (color : ℕ → α)
    {E : ℕ → Prop} {R : ℕ → ℕ → Prop} {g : ℕ → ℕ} {n K : ℕ}
    (en : E n) (comp : ∀ i j k, R i j → R j k → R i k)
    (pull : ∀ i ≤ n, E i → g n ≤ g i+Fintype.card α*K →
      ∃ j ≤ n, E j ∧ g i ≤ g j+K ∧ R j i) :
    ∃ i j, E i ∧ E j ∧ R i j ∧ color i = color j := by
  classical
  by_contra neg
  have new_col {i : ℕ} (hi : E i) {S : Finset α}
      (cover : ∀ a ∈ S, ∃ j, E j ∧ R i j ∧ color j = a) : color i ∉ S := by
    intro h
    obtain ⟨j,hj,hr,hc⟩ := cover _ h
    exact neg ⟨i,j,hi,hj,hr,hc.symm⟩
  have build : ∀ k ≤ Fintype.card α, ∃ i ≤ n, E i ∧ g n ≤ g i+k*K ∧
      ∃ S : Finset α, S.card = k ∧ ∀ a ∈ S, ∃ j, E j ∧ R i j ∧ color j = a := by
    intro k hk
    induction k with
    | zero => exact ⟨n,le_rfl,en,by simp,∅,by simp,by simp⟩
    | succ k ih =>
      obtain ⟨i,hin,hi,hg,S,hs,cover⟩ := ih (by omega)
      have := Nat.mul_le_mul_right K (show k ≤ Fintype.card α by omega)
      obtain ⟨j,hjn,hj,hd,hr⟩ := pull i hin hi (by omega)
      refine ⟨j,hjn,hj,by rw [Nat.succ_mul]; omega,insert (color i) S,?_,?_⟩
      · rw [Finset.card_insert_of_notMem (new_col hi cover),hs]
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl|hm
      · exact ⟨i,hi,hr,rfl⟩
      obtain ⟨l,hl,hil,he⟩ := cover a hm
      exact ⟨l,hl,comp _ _ _ hr hil,he⟩
  obtain ⟨i,_,hi,_,S,hs,cover⟩ := build _ le_rfl
  have := Finset.card_le_univ (insert (color i) S)
  rw [Finset.card_insert_of_notMem (new_col hi cover),hs] at this
  omega

/-- A large record leads to a chain of translations with matched directions
and matched residues. Composing the translations closes the chain. -/
lemma matched_return {E : ℕ → Prop} {a b g : ℕ → ℕ} {C : ℕ}
    (pg : ∀ i, 0 < g i)
    (ray : ∀ i, E i → 0 < a i ∧ 0 < b i ∧ (a i).Coprime (b i) ∧ a i ≤ C ∧ b i ≤ C)
    (run : ∀ i j, i < j → E i → E j →
      st (a i*g i) (b i*g i) (j-i) = (a j*g j,b j*g j))
    (records : ∃ H : ℕ, ∀ M : ℕ, ∃ n, E n ∧ M < g n ∧ (∀ i ≤ n, E i → g i ≤ g n) ∧
      ∀ i ≤ n, g n < 2*g i → ∃ j < i, i-j ≤ H ∧ E j) :
    ∃ i j, i < j ∧ E i ∧ E j ∧ a i = a j ∧ b i = b j ∧ g i ≤ g j ∧
      ∀ k : ℕ, st (a i*(g i+k*(g j-g i))) (b i*(g i+k*(g j-g i))) (j-i) =
        (a i*(g i+(k+1)*(g j-g i)),b i*(g i+(k+1)*(g j-g i))) := by
  obtain ⟨H,hH⟩ := records
  obtain ⟨K,hK⟩ := uniform_rays H C
  let M := K.factorial
  have pm : 0 < M := Nat.factorial_pos _
  let F := Fin (C+1) × Fin (C+1) × Fin M
  let color (i : ℕ) : F := (⟨a i%(C+1),Nat.mod_lt _ (by omega)⟩,
    ⟨b i%(C+1),Nat.mod_lt _ (by omega)⟩,⟨g i%M,Nat.mod_lt _ pm⟩)
  let R (i j : ℕ) := i < j ∧ g i ≤ g j ∧ ∀ z : ℕ, M ∣ z →
    st (a i*(g i+z)) (b i*(g i+z)) (j-i) = (a j*(g j+z),b j*(g j+z))
  have comp : ∀ i j k, R i j → R j k → R i k := by
    rintro i j k ⟨ij,gi,h1⟩ ⟨jk,gj,h2⟩
    refine ⟨ij.trans jk,gi.trans gj,?_⟩
    intro z hz
    rw [show k-i=(j-i)+(k-j) by omega,state_add,h1 z hz]
    exact h2 z hz
  obtain ⟨n,en,ht,recn,prev⟩ := hH (2*(Fintype.card F*K)+K)
  have pull : ∀ i ≤ n, E i → g n ≤ g i+Fintype.card F*K →
      ∃ j ≤ n, E j ∧ g i ≤ g j+K ∧ R j i := by
    intro i hi ei hg
    obtain ⟨j,ji,dt,ej⟩ := prev i hi (by omega)
    obtain ⟨aj,bj,cpj,u,v⟩ := ray j ej
    obtain ⟨ai,_,cpi,w,r⟩ := ray i ei
    rcases hK _ dt _ u _ v _ w _ r aj bj cpj ai cpi _ _ (pg j) (run j i ji ej ei) with
      hl | ⟨h1,h2,hs⟩
    · have := recn j (by omega) ej
      omega
    exact ⟨j,by omega,ej,h2,ji,h1,hs⟩
  obtain ⟨i,j,ei,ej,⟨ij,hg,hs⟩,he⟩ := repeated_color color en comp pull
  obtain ⟨_,_,_,ai,bi⟩ := ray i ei
  obtain ⟨_,_,_,aj,bj⟩ := ray j ej
  have ha : a i%(C+1) = a j%(C+1) := congrArg (fun x : F => x.1.val) he
  have hb : b i%(C+1) = b j%(C+1) := congrArg (fun x : F => x.2.1.val) he
  have hm : g i ≡ g j [MOD M] := congrArg (fun x : F => x.2.2.val) he
  rw [Nat.mod_eq_of_lt (by omega : a i < C+1),Nat.mod_eq_of_lt (by omega : a j < C+1)] at ha
  rw [Nat.mod_eq_of_lt (by omega : b i < C+1),Nat.mod_eq_of_lt (by omega : b j < C+1)] at hb
  refine ⟨i,j,ij,ei,ej,ha,hb,hg,?_⟩
  intro k
  have hv := (Nat.modEq_iff_dvd' hg).mp hm
  rw [hs _ (dvd_mul_of_dvd_right hv k),ha,hb,Nat.succ_mul]
  rw [show g i+(k*(g j-g i)+(g j-g i))=g j+k*(g j-g i) by omega]

lemma term_pair (x y i : ℕ) : st x y i = (term x y i,term x y (i+1)) := rfl

lemma term_shift (x y i j : ℕ) :
    term x y (i+j) = term (term x y i) (term x y (i+1)) j :=
  congrArg Prod.fst (state_add x y i j)

lemma preserves_mixed {x y : ℕ} (hm : ¬(Odd x ∧ Odd y)) (i : ℕ) :
    ¬(Odd (term x y i) ∧ Odd (term x y (i+1))) := by
  induction i with
  | zero => exact hm
  | succ i ih =>
    let a := term x y i
    let b := term x y (i+1)
    let g := a.gcd b
    let q := (a+b)/g
    rintro ⟨hb,hz⟩
    change Odd b at hb
    change Odd (g+q) at hz
    have hg : Odd g := hb.of_dvd_nat (Nat.gcd_dvd_right a b)
    have hp : q*g = a+b := Nat.div_mul_cancel (Nat.dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
    have hs : (a+b)%2 = 0 := by
      rw [← hp,Nat.mul_mod, Nat.odd_iff.mp hg,Nat.mul_one]
      have := Nat.odd_iff.mp hz
      have := Nat.odd_iff.mp hg
      omega
    exact ih ⟨Nat.odd_iff.mpr (show a%2=1 by have := Nat.odd_iff.mp hb; omega),hb⟩

/-- A large noncoprime step decreases this integer potential. When the
smaller factor is 2, the discrepancy is nonzero and halves. The capped
term pays for the increase of the linear part even at small discrepancy. -/
lemma nonunit_drop {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (big : 5000 ≤ x+y) (hu : x.gcd y ≠ 1) :
    let g := x.gcd y
    let z := g+(x+y)/g
    let T (a b : ℕ) := (3*(b:ℤ)-3*(a:ℤ)-4).natAbs
    let R (a b : ℕ) := 12*(a+2*b)+T a b+49*min (T a b) 96
    R y z < R x y := by
  let g := x.gcd y
  let q := (x+y)/g
  have pg : 0 < g := Nat.gcd_pos_of_pos_left _ hx
  have hg : 2 ≤ g := by dsimp [g] at *; omega
  have hp : g*q=x+y := Nat.mul_div_cancel' (Nat.dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
  have hq : 2 ≤ q := by
    have hl : g ≤ x := Nat.le_of_dvd hx (Nat.gcd_dvd_left _ _)
    have hr : g ≤ y := Nat.le_of_dvd hy (Nat.gcd_dvd_right _ _)
    exact (Nat.le_div_iff_mul_le pg).mpr (by omega)
  let T (a b : ℕ) := (3*(b:ℤ)-3*(a:ℤ)-4).natAbs
  change 12*(y+2*(g+q))+T y (g+q)+49*min (T y (g+q)) 96 <
    12*(x+2*y)+T x y+49*min (T x y) 96
  by_cases h : g=2 ∨ q=2
  · have eq : 2*(g+q)=x+y+4 := by
      rcases h with h|h <;> rw [h] at hp ⊢ <;> omega
    have ht : T x y = 2*T y (g+q) := by dsimp [T]; omega
    have hpos : 0 < T y (g+q) := by dsimp [T]; omega
    omega
  have hs : 3*(g+q) ≤ x+y+9 := by
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (show 3 ≤ g by omega)
    obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (show 3 ≤ q by omega)
    rw [hu,hv] at hp ⊢
    nlinarith only [hp,Nat.zero_le (u*v)]
  have hb : T y (g+q) ≤ 3*(x+y)+4 := by dsimp [T]; omega
  omega

lemma escaping_hit {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (esc : ∀ B : ℕ, ∃ N, ∀ n ≥ N, B ≤ term x y n) :
    ∃ n, (term x y n).Coprime (term x y (n+1)) := by
  obtain ⟨N,hN⟩ := esc 5000
  let T (a b : ℕ) := (3*(b:ℤ)-3*(a:ℤ)-4).natAbs
  let R (a b : ℕ) := 12*(a+2*b)+T a b+49*min (T a b) 96
  let f (i : ℕ) := R (term x y (N+i)) (term x y (N+i+1))
  by_contra! no
  have drop : ∀ i, f (i+1) < f i := by
    intro i
    obtain ⟨h1,h2⟩ := state_pos hx hy (N+i)
    have hb := hN (N+i) (by omega)
    exact nonunit_drop h1 h2 (hb.trans (Nat.le_add_right _ _)) (no (N+i))
  have bound (i : ℕ) : f i+i ≤ f 0 := by
    induction i with
    | zero => omega
    | succ i ih => have := drop i; omega
  have := bound (f 0+1)
  omega

lemma no_repeat_of_escape {x y : ℕ}
    (esc : ∀ B : ℕ, ∃ N, ∀ n ≥ N, B ≤ term x y n)
    {i j : ℕ} (lt : i < j) (he : st x y i = st x y j) : False := by
  have same (k : ℕ) : st x y (i+k*(j-i)) = st x y i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul,← Nat.add_assoc,state_add,ih,← state_add,
        Nat.add_sub_of_le lt.le,← he]
  obtain ⟨N,hN⟩ := esc (term x y i+1)
  have hn := Nat.le_mul_of_pos_right N (show 0 < j-i by omega)
  have h := hN (i+N*(j-i)) (by omega)
  have eq : term x y (i+N*(j-i)) = term x y i := congrArg Prod.fst (same N)
  omega

/-- Apply the comparison and translation arguments to the original orbit. -/
lemma contradiction_at_coprime (weights : H1) (no_drift : H2)
    {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (mixed : ¬(Odd x ∧ Odd y)) (cp : x.Coprime y)
    (esc : ∀ B : ℕ, ∃ N, ∀ n ≥ N, B ≤ term x y n) : False := by
  obtain ⟨B,w,hw⟩ := weights x y hx hy mixed cp
  let C := 2*B
  let f := term x y
  let g (i : ℕ) := (f i).gcd (f (i+1))
  let q (i : ℕ) := (f i+f (i+1))/g i
  let a (i : ℕ) := f i/g i
  let b (i : ℕ) := f (i+1)/g i
  let E (i : ℕ) := q i < C
  have pf (i : ℕ) : 0 < f i := (state_pos hx hy i).1
  have pg (i : ℕ) : 0 < g i := Nat.gcd_pos_of_pos_left _ (pf i)
  have eq (i : ℕ) : f (i+2)=g i+q i := rfl
  have f1 (i : ℕ) : a i*g i=f i := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have f2 (i : ℕ) : b i*g i=f (i+1) := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have prod (i : ℕ) : q i*g i=f i+f (i+1) :=
    Nat.div_mul_cancel (Nat.dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
  have pw (i : ℕ) : 0 < w i := (hw i).1
  have bw (i : ℕ) : w i ≤ B := (hw i).2.1
  have bg (i : ℕ) : g i ≤ f i := Nat.le_of_dvd (pf i) (Nat.gcd_dvd_left _ _)
  have small (i : ℕ) (e : E i) : f (i+2) ≤ g i+C :=
    (eq i).trans_le (Nat.add_le_add_left (le_of_lt e) _)
  have large (i : ℕ) (ne : ¬E i) (D U : ℕ) (h1 : D*f i ≤ U*w i) (h2 : D*f (i+1) ≤ U*w (i+1)) :
      D*f (i+2)+U ≤ U*w (i+2)+D*C :=
    weight_step (pg i) (Nat.add_pos_left (pw i) _)
      (by dsimp [C]; have := bw i; have := bw (i+1); omega)
      (hw i).2.2 (prod i) (eq i) (le_of_not_gt ne) h1 h2
  have ub (L : ℕ) : ∃ i, L < f i := by
    obtain ⟨N,hN⟩ := esc (L+1)
    exact ⟨N,hN N le_rfl⟩
  have records := clustered_records pw bw bg small large ub
  have ray (i : ℕ) (e : E i) :
      0 < a i ∧ 0 < b i ∧ (a i).Coprime (b i) ∧ a i ≤ C ∧ b i ≤ C := by
    have sum : a i+b i=q i := Nat.eq_of_mul_eq_mul_right (pg i) (by rw [Nat.add_mul,f1,f2,prod])
    have hq : q i < C := e
    exact ⟨Nat.div_pos (bg i) (pg i),
      Nat.div_pos (Nat.le_of_dvd (pf (i+1)) (Nat.gcd_dvd_right _ _)) (pg i),
      Nat.coprime_div_gcd_div_gcd (pg i),by omega,by omega⟩
  have run (i j : ℕ) (lt : i < j) (_ : E i) (_ : E j) :
      st (a i*g i) (b i*g i) (j-i) = (a j*g j,b j*g j) := by
    rw [f1,f2,f1,f2]
    change st (st x y i).1 (st x y i).2 (j-i) = st x y j
    rw [← state_add,Nat.add_sub_of_le lt.le]
  obtain ⟨i,j,lt,ei,_,ha,hb,hg,progress⟩ := matched_return pg ray run records
  have ht : 0 < g j-g i := by
    by_contra! neg
    have e : g i=g j := by omega
    apply no_repeat_of_escape esc lt
    change (f i,f (i+1)) = (f j,f (j+1))
    rw [← f1 i,← f2 i,← f1 j,← f2 j,ha,hb,e]
  obtain ⟨pa,pb,hc,_,_⟩ := ray i ei
  refine no_drift _ _ _ _ _ pa pb hc (pg i) ht (by omega : 0 < j-i) ?_ progress
  rw [f1,f2]
  exact preserves_mixed mixed i

lemma bounded_of_visits (x y B : ℕ) (vis : ∀ N, ∃ n ≥ N, term x y n ≤ B) :
    ∃ L, ∀ i, term x y i ≤ L := by
  obtain ⟨N,P,hP,per⟩ := OMA.R_oeis_a351871_R1.cycle_of_bounded_visits x y B vis
  obtain ⟨L,hL⟩ := uniform_nat (N+P) (fun i l => term x y i ≤ l)
    (fun _ _ _ h e => e.trans h) (fun i _ => ⟨term x y i,le_rfl⟩)
  refine ⟨L,?_⟩
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases low : i ≤ N+P
    · exact hL i low
    have h := per (i-P) (by omega)
    rw [Nat.sub_add_cancel (show P ≤ i by omega)] at h
    exact h.trans_le (ih (i-P) (by omega))

/-- Both conditions are also necessary. In particular this reduction makes
no extra assumption on the growth or periodicity of the gcd word. -/
theorem necessary (visits : OMA.R_oeis_a351871_R1.H2) : H1 ∧ H2 := by
  constructor
  · intro x y hx hy hm _
    obtain ⟨B,hB⟩ := visits x y hx hy hm
    obtain ⟨L,hL⟩ := bounded_of_visits x y B hB
    refine ⟨L,term x y,?_⟩
    intro i
    refine ⟨(state_pos hx hy i).1,hL i,?_⟩
    let a := term x y i
    let b := term x y (i+1)
    let g := a.gcd b
    change a+b+g ≤ g*(g+(a+b)/g)
    have pg : 0 < g := Nat.gcd_pos_of_pos_left _ (state_pos hx hy i).1
    have hp : g*((a+b)/g)=a+b :=
      Nat.mul_div_cancel' (Nat.dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
    rw [Nat.mul_add,hp]
    have := Nat.le_mul_of_pos_right g pg
    omega
  · intro a b t d P ha hb _ ht hd _ hm progress
    obtain ⟨B,hB⟩ := visits _ _ (Nat.mul_pos ha ht) (Nat.mul_pos hb ht) hm
    obtain ⟨L,hL⟩ := bounded_of_visits _ _ B hB
    have at_lap (k : ℕ) :
        st (a*t) (b*t) (k*P) = (a*(t+k*d),b*(t+k*d)) := by
      induction k with
      | zero => simp [st]
      | succ k ih =>
        rw [Nat.succ_mul,state_add,ih]
        exact progress k
    have h := hL (L*P)
    unfold term at h
    rw [at_lap] at h
    have := (Nat.le_mul_of_pos_left (t+L*d) ha).trans h
    have := Nat.le_mul_of_pos_right L hd
    omega

theorem main : H1 → H2 → OMA.R_oeis_a351871_R1.H2 := by
  intro hw hd x y hx hy mixed
  by_contra! neg
  have esc (B : ℕ) : ∃ N, ∀ n ≥ N, B ≤ term x y n := by
    obtain ⟨N,hN⟩ := neg B
    exact ⟨N,fun n hn => (hN n hn).le⟩
  obtain ⟨i,hi⟩ := escaping_hit hx hy esc
  obtain ⟨p,q⟩ := state_pos hx hy i
  apply contradiction_at_coprime hw hd p q (preserves_mixed mixed i) hi
  intro B
  obtain ⟨N,hN⟩ := esc B
  refine ⟨N,?_⟩
  intro n hn
  rw [← term_shift]
  exact hN _ (by omega)

end OMA.R_oeis_a351871_R1_H2_R3
