import OMAReductions.R_oeis_a279144_R1_H2_R1

-- Reduction oeis-a279144.R1.H2.R1.H2.R1 of step oeis-a279144.R1.H2.R1.H2
-- Credit: @Eloitor

/-!
We track a six-phase pattern on a finite region near the origin.
A birth at (14,1) after an even time is the only external event
that can disrupt the larger region. At phase four we look north, and at phases zero and
two we look east or south. The west neighbor is inside the region.

The certificate below proves more. It also recovers the other hypothesis
of the parent reduction, and gives a second sufficient condition using
only (13,2). That condition allows the cells nearest the tip of the
region to be discarded. Keeping the time horizon explicit shows that
a violation requires both sites to light up in sequence, separated by
at least three steps. A separate bitwise calculation excludes the
first signal through time 511, so the claims hold through time 522
without either hypothesis.
-/

namespace OMA.R_oeis_a279144_R1_H2_R1_H2_R1

open OMA.S_oeis_a279144
open OMA.R_oeis_a279144_R1_H2_R1 (transpose reflect_y)

/-- North of (14,1), a light in the phase when the two outer
neighbors along the axis are expected to be dark. -/
def H1 : Prop := ∀ t : ℕ, 512 ≤ t → t%6=4 → cell 137 t 14 2=true

/-- At the other even times, either of these lights prevents a birth. -/
def H2 : Prop := ∀ t : ℕ, 512 ≤ t → (t%6=0 ∨ t%6=2) →
    cell 137 t 14 0=true ∨ cell 137 t 15 1=true

-- The domination argument is adapted from the local rules of thehalvo
-- and Connor Anderson, also used in the imported transverse lemma.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a279144.R1.H2.R3.lean#L38-L154 (via LTS Wiki)
lemma odd_birth (t : ℕ) (x y : ℤ) (hp : (x+y)%2=1) :
    cell 137 (t+1) x y = true ↔
      cell 137 t (x+1) y=false ∧ cell 137 t (x-1) y=false ∧
      cell 137 t x (y+1)=false ∧ cell 137 t x (y-1)=false := by
  let step (f : ℤ → ℤ → Bool) (x y : ℤ) : Bool :=
    (137 : ℕ).testBit ((f x y).toNat + 2*((f (x+1) y).toNat +
      (f (x-1) y).toNat + (f x (y+1)).toNat + (f x (y-1)).toNat))

  /- A live odd site forces all of its even neighbors to be live. -/
  let dominated (f : ℤ → ℤ → Bool) : Prop :=
    ∀ x y : ℤ, (x+y)%2=1 → f x y=true →
      f (x+1) y=true ∧ f (x-1) y=true ∧ f x (y+1)=true ∧ f x (y-1)=true

  have dark_even_neighbors {f : ℤ → ℤ → Bool} (h : dominated f) (x y : ℤ)
      (hp : (x+y)%2=0) (hc : f x y=false) :
      f (x+1) y=false ∧ f (x-1) y=false ∧ f x (y+1)=false ∧ f x (y-1)=false := by
    have ea := h (x+1) y (by omega)
    have we := h (x-1) y (by omega)
    have no := h x (y+1) (by omega)
    have so := h x (y-1) (by omega)
    simp only [add_sub_cancel_right,sub_add_cancel,hc] at ea we no so
    grind

  have dark_even_birth {f : ℤ → ℤ → Bool} (h : dominated f) (x y : ℤ)
      (hp : (x+y)%2=0) (hc : f x y=false) : step f x y=true := by
    obtain ⟨e,w,n,s⟩ := dark_even_neighbors h x y hp hc
    simp only [step,hc,e,w,n,s]
    decide

  have odd_birth_neighbors {f : ℤ → ℤ → Bool} (h : dominated f) (x y : ℤ)
      (hp : (x+y)%2=1) : step f x y=true ↔
        f (x+1) y=false ∧ f (x-1) y=false ∧ f x (y+1)=false ∧ f x (y-1)=false := by
    cases hc : f x y with
    | false =>
      unfold step
      rw [hc]
      cases f (x+1) y <;> cases f (x-1) y <;> cases f x (y+1) <;> cases f x (y-1) <;> decide
    | true =>
      obtain ⟨e,w,n,s⟩ := h x y hp hc
      simp only [step,hc,e,w,n,s]
      decide

  have domination_preserved {f : ℤ → ℤ → Bool} (h : dominated f) : dominated (step f) := by
    intro x y hp hc
    obtain ⟨e,w,n,s⟩ := (odd_birth_neighbors h x y hp).mp hc
    exact ⟨dark_even_birth h _ _ (by omega) e,dark_even_birth h _ _ (by omega) w,
      dark_even_birth h _ _ (by omega) n,dark_even_birth h _ _ (by omega) s⟩

  have cell_dominated (t : ℕ) : dominated (cell 137 t) := by
    induction t with
    | zero =>
      intro x y hp on
      change decide (x=0 ∧ y=0)=true at on
      obtain ⟨rfl,rfl⟩ := of_decide_eq_true on
      norm_num at hp
    | succ t ih => exact domination_preserved ih

  exact odd_birth_neighbors (cell_dominated t) x y hp

lemma reflect_x (t : ℕ) (x y : ℤ) : cell 137 t (-x) y = cell 137 t x y := by
  rw [transpose t y (-x), reflect_y, transpose]

lemma backwards (t x : ℕ) (y : ℤ) :
    cell 137 t ((x : ℤ)-1) y = cell 137 t (↑(if x=0 then 1 else x-1) : ℤ) y := by
  cases x with
  | zero => simpa using reflect_x t 1 y
  | succ x => simp

lemma blocked (c e w n s : Bool) (hc : c = false)
    (h : e = true ∨ w = true ∨ n = true ∨ s = true) :
    (137 : ℕ).testBit (c.toNat + 2*(e.toNat+w.toNat+n.toNat+s.toNat)) = false := by
  subst c
  cases e <;> cases w <;> cases n <;> cases s <;> first | decide | simp at h

/- Either one of two boundary observations suffices. For the larger
region we only need the odd times at (14,1). For the smaller one we
only need the even times at (13,2). -/
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
lemma core_until (wide : Bool) (N : ℕ)
    (gate : ∀ t : ℕ, 21 ≤ t → t ≤ N → t % 2 = wide.toNat →
      cell 137 t (if wide then 14 else 13) (if wide then 1 else 2) = false) :
    (∀ t : ℕ, 12 ≤ t → t ≤ N+5 → t%3=2 →
      cell 137 t 9 1=true ∨ cell 137 t 10 0=true) ∧
    (wide=true → ∀ t : ℕ, 20 ≤ t → t ≤ N+1 → t%2=1 → cell 137 t 13 1=true) ∧
    (∀ t : ℕ, 12 ≤ t →
      (t ≤ N+11 → t%2=1 → cell 137 t 3 1=true) ∧
      (t ≤ N+9 → t%6=5 → cell 137 t 5 1=true) ∧
      (t ≤ N+7 → (t%6=2 ∨ t%6=5) → cell 137 t 7 1=false)) := by
  -- Snapshots on the canonical octant x ≥ y ≥ 0, bit 36*y + x.
  let masks : List ℕ := [
    0x1,
    0x600000000f00000001f80000003fc0000007fe000000fff000001fff800003fffc00007fffe0000fffff0001fffff8003fffffc007fffffe00fffffff01fffffff83fffffffc7fffffffeffffffffc,
    0x5,
    0x600000000f00000001f80000003fc0000007fe000000fff000001fff800003fffc00007fffe0000fffff0001fffff8003fffffc007fffffe00fffffff01fffffff83fffffffc7fffffffaffffffff0,
    0x15,
    0x600000000f00000001f80000003fc0000007fe000000fff000001fff800003fffc00007fffe0000fffff0001fffff8003fffffc007fffffe00fffffff01fffffff83fffffffc7ffffffeafffffffc0,
    0x10000000008000000055,
    0x600000000f00000001f80000003fc0000007fe000000fff000001fff800003fffc00007fffe0000fffff0001fffff8003fffffc007fffffe00fffffff01ffffffe83ffffffc47ffffffa2fffffff00,
    0x1000000000800000015d,
    0x600000000f00000001f80000003fc0000007fe000000fff000001fff800003fffc00007fffe0000fffff0001fffff8003fffffc007fffffe00fffffff01ffffffe83ffffffc47fffffeaaffffffc14,
    0x110000000080000000541,
    0x600000000f00000001f80000003fc0000007fe000000fff000001fff800003fffc00007fffe0000fffff0001fffff8003fffffc007fffffe00fffffff01fffffee83fffffc447fffffa2effffff01c,
    0x1000000000000000001500000000800000015d5,
    0x600000000f00000001f80000003fc0000007fe000000fff000001fff800003fffc00007fffe0000fffff0001fffff8003fffffc007ffffee00fffffc701fffffea83fffffc047ffffeaaafffffc140,
    0x100000000000000000500000000220000001150000000800000005415,
    0x600000000f00000001f80000003fc0000007fe000000fff000001fff800003fffc00007fffe0000fffff0001ffffe8003ffffc4007ffffae00fffff0501ffffe8883ffffc4047ffffa2aafffff01c0,
    0x100000000080000000540000000220000001150000000880000015d55,
    0x600000000f00000001f80000003fc0000007fe000000fff000001fff800003fffc00007fffe0000fffff0001ffffe8003ffffc4007ffffa200fffff0101ffffe8883ffffc4047fffeaa2affffc1400,
    0x1000000000800000005400000002200000111500000080800000541d5,
    0x600000000f00000001f80000003fc0000007fe000000fff000001fff800003fffc00007fffe0000fffff0001ffffe8003ffffc4007ffffa200fffff0101fffee8883fffc44047fffa2eaaffff01d40,
    0x10000000008000001054000000022000001555000000820000015d415,
    0x600000000f00000001f80000003fc0000007fe000000fff000001fff800003fffc00007fffe0000fffff0001ffffe8003ffffc4007ffefa200fffc70101fffea8883fffc00047ffeaa8aafffc141c0,
    0x10100000000080000050540000022220000115750000080280000541555,
    0x600000000f00000001f80000003fc0000007fe000000fff000001fff800003fffc00007fffe0000fffff0001ffefe8003ffc7c4007ffafa200fff050101ffe88a883ffc405047ffa2aa2afff01c000,
    0x1000000000000000001410000000a0800000555400000220200001150500000880800015d55d5,
    0x600000000f00000001f80000003fc0000007fe000000fff000001fff800003fffc00007fefe0000ffc7f0001ffebe8003ffc1c4007ffa0a200fff000101ffe88a883ffc407047feaa2aaaffc140140]
  let bit (q x y : ℕ) := (masks[q]?.getD 0).testBit (36 * min x y + max x y)
  let prev (x : ℕ) := if x=0 then 1 else x-1
  let next (q : ℕ) := if q=25 then 20 else q+1
  let phase (t : ℕ) := if t<20 then t else 20 + (t-20)%6
  let inside (b : Bool) (q x y : ℕ) : Bool :=
    if q<20 then decide (x+y+q≤35) else
    let u := max x y
    let v := min x y
    decide (x+y≤15) && (if b then decide (u<14 ∨ (u=14 ∧ v=1))
      else decide (u<12 ∨ (u=12 ∧ 0<v) ∨ (u=13 ∧ v=2)))
  let pin (b : Bool) (q x y : ℕ) : Bool :=
    decide (20≤q ∧ q%2=b.toNat ∧ max x y = (if b then 14 else 13) ∧
      min x y = (if b then 1 else 2))
  let update (c e w n s : Bool) :=
    (137 : ℕ).testBit (c.toNat + 2*(e.toNat+w.toNat+n.toNat+s.toNat))
  -- Every displayed output is forced either by five known inputs,
  -- by a dark center and a lit neighbor, or by the specified observation.
  have cert : ∀ b : Bool, ∀ k : Fin 26, ∀ i j : Fin 36,
      let q := k.val
      let x := i.val
      let y := j.val
      let ok := inside b q
      let f := bit q
      let z := bit (next q) x y
      inside b (next q) x y = true →
      ok x y = true ∧
      ((ok (x+1) y = true ∧ ok (prev x) y = true ∧ ok x (y+1) = true ∧
        ok x (prev y) = true ∧ update (f x y) (f (x+1) y) (f (prev x) y)
          (f x (y+1)) (f x (prev y)) = z) ∨
       (z = false ∧ f x y = false ∧
         ((ok (x+1) y = true ∧ f (x+1) y = true) ∨ (ok (prev x) y = true ∧ f (prev x) y = true) ∨
          (ok x (y+1) = true ∧ f x (y+1) = true) ∨ (ok x (prev y) = true ∧ f x (prev y) = true))) ∨
       (z = false ∧ 20 ≤ q ∧ pin b (next q) x y = true)) := by
    decide +kernel
  have bound (t : ℕ) : phase t < 26 := by unfold phase; split <;> omega
  have move (t : ℕ) : phase (t+1) = next (phase t) := by
    unfold phase next
    split_ifs <;> omega
  have pinned (t x y : ℕ) (late : 21 ≤ t) (limit : t+x+y ≤ N+15) (h : pin wide (phase t) x y = true) :
      cell 137 t x y = false := by
    obtain ⟨hl, hp, hx, hy⟩ := of_decide_eq_true h
    have xy : x+y=15 := by
      split_ifs at hx hy <;> omega
    have real : 21 ≤ t ∧ t%2=wide.toNat := by
      unfold phase at hl hp
      split_ifs at hl hp <;> omega
    have g := gate t real.1 (by omega) real.2
    have gx : ((max x y : ℕ) : ℤ) = (if wide then 14 else 13) := by rw [hx]; split <;> rfl
    have gy : ((min x y : ℕ) : ℤ) = (if wide then 1 else 2) := by rw [hy]; split <;> rfl
    rw [← gx, ← gy] at g
    rcases le_total x y with hxy | hyx
    · rw [max_eq_right hxy, min_eq_left hxy, transpose] at g
      exact g
    · rwa [max_eq_left hyx, min_eq_right hyx] at g
  have valid (t x y : ℕ) (limit : t+x+y ≤ N+15) (h : inside wide (phase t) x y = true) :
      cell 137 t x y = bit (phase t) x y := by
    induction t generalizing x y with
    | zero =>
      have start : ∀ i j : Fin 36, bit 0 i.val j.val = decide (i.val = 0 ∧ j.val = 0) := by
        decide +kernel
      change decide (x+y+0≤35) = true at h
      have hh := of_decide_eq_true h
      change cell 137 0 x y = bit 0 x y
      rw [start ⟨x,by omega⟩ ⟨y,by omega⟩]
      simp [cell]
    | succ t ih =>
      have lim : x+y≤35 := by
        unfold inside at h
        split at h
        · have := of_decide_eq_true h
          omega
        · have := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
          omega
      have pn : 20 ≤ phase t → pin wide (phase (t+1)) x y = true →
          cell 137 (t+1) x y = false := by
        intro late
        exact pinned (t+1) x y (by unfold phase at late; split at late <;> omega) limit
      rw [move] at h pn ⊢
      have c := cert wide ⟨phase t,bound t⟩ ⟨x,by omega⟩ ⟨y,by omega⟩ h
      have step : cell 137 (t+1) x y =
          update (cell 137 t x y) (cell 137 t (↑(x+1 : ℕ)) y) (cell 137 t (prev x) y)
            (cell 137 t x (↑(y+1 : ℕ))) (cell 137 t x (prev y)) := by
        have back : cell 137 t x ((y : ℤ)-1) = cell 137 t x (prev y) := by
          rw [transpose, backwards, transpose]
        simp only [cell, update, Nat.cast_add, Nat.cast_one, backwards, back, prev]
      have leprev (i : ℕ) : prev i ≤ i+1 := by unfold prev; split <;> omega
      have px := leprev x
      have py := leprev y
      obtain ⟨hc, hall | hoff | hpin⟩ := c
      · obtain ⟨he, hw, hn, hs, eq⟩ := hall
        rw [step, ih x y (by omega) hc, ih (x+1) y (by omega) he,
          ih (prev x) y (by omega) hw, ih x (y+1) (by omega) hn, ih x (prev y) (by omega) hs]
        exact eq
      · obtain ⟨hz, h0, lit⟩ := hoff
        rw [step, hz]
        apply blocked _ _ _ _ _ ((ih x y (by omega) hc).trans h0)
        rcases lit with ⟨he, e⟩ | ⟨hw, w⟩ | ⟨hn, n⟩ | ⟨hs, s⟩
        · exact Or.inl ((ih (x+1) y (by omega) he).trans e)
        · exact Or.inr (Or.inl ((ih (prev x) y (by omega) hw).trans w))
        · exact Or.inr (Or.inr (Or.inl ((ih x (y+1) (by omega) hn).trans n)))
        · exact Or.inr (Or.inr (Or.inr ((ih x (prev y) (by omega) hs).trans s)))
      · exact (pn hpin.2.1 hpin.2.2).trans hpin.1.symm
  have readout : ∀ b : Bool, ∀ k : Fin 26, let q := k.val
      12 ≤ q →
      inside b q 3 1=true ∧ inside b q 5 1=true ∧ inside b q 7 1=true ∧
      (q%2=1 → bit q 3 1=true) ∧ (q%6=5 → bit q 5 1=true) ∧
      ((q%6=2 ∨ q%6=5) → bit q 7 1=false) := by decide +kernel
  have endpoint : ∀ b : Bool, ∀ k : Fin 26, let q := k.val
      12 ≤ q → q%3=2 →
      inside b q 9 1=true ∧ inside b q 10 0=true ∧ (bit q 9 1=true ∨ bit q 10 0=true) := by
    decide +kernel
  have west : ∀ k : Fin 26, let q := k.val
      20 ≤ q → q%2=1 → inside true q 13 1=true ∧ bit q 13 1=true := by decide +kernel
  refine ⟨?_, ?_, ?_⟩
  · intro t ht limit hm
    have hh : 12 ≤ phase t ∧ phase t%3=2 := by unfold phase; split <;> omega
    obtain ⟨h9, h10, out⟩ := endpoint wide ⟨phase t,bound t⟩ hh.1 hh.2
    have v9 : cell 137 t 9 1 = bit (phase t) 9 1 := valid t 9 1 (by omega) h9
    have v10 : cell 137 t 10 0 = bit (phase t) 10 0 := valid t 10 0 (by omega) h10
    rw [v9, v10]
    exact out
  · intro hw t ht limit ho
    subst wide
    have hh : 20 ≤ phase t ∧ phase t%2=1 := by unfold phase; split <;> omega
    obtain ⟨hin, val⟩ := west ⟨phase t,bound t⟩ hh.1 hh.2
    exact (valid t 13 1 (by omega) hin).trans val
  intro t ht
  have congr : 12 ≤ phase t ∧ t%2=phase t%2 ∧ t%6=phase t%6 := by
    unfold phase
    split <;> omega
  obtain ⟨h3, h5, h7, out⟩ := readout wide ⟨phase t,bound t⟩ congr.1
  rw [congr.2.1, congr.2.2]
  refine ⟨?_, ?_, ?_⟩
  · intro limit h
    exact (valid t 3 1 (by omega) h3).trans (out.1 h)
  · intro limit h
    exact (valid t 5 1 (by omega) h5).trans (out.2.1 h)
  · intro limit h
    exact (valid t 7 1 (by omega) h7).trans (out.2.2 h)

/- We check the wide boundary through time 511 using a separate packed
simulation. The parity-dependent update on deviations from the uniform
background is adapted from i-qedaudit. Here each cell has a fixed index,
and only a shrinking square needs to decode correctly. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a940323db2da627117089ffd0895be86517d379/reductions/oeis-a279144.R1.H2.R2.H1.R2.lean#L57-L247 (via LTS Wiki)
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma boundary_prefix (t : ℕ) (lo : 21 ≤ t) (hi : t ≤ 511) (odd : t%2=1) :
    cell 137 t 14 1=false := by
  let deltaStep (even c e w n s : Bool) : Bool :=
    let parity := e ^^ w ^^ n ^^ s
    if even then (c || e || w || n || s) ^^ (c && parity)
    else (c && e && w && n && s) || (parity ^^ (c && parity))
  have raw_deviation (b c e w n s : Bool) :
      ((137:ℕ).testBit ((c ^^ b).toNat + 2*((e ^^ b).toNat+(w ^^ b).toNat+
        (n ^^ b).toNat+(s ^^ b).toNat)) ^^ !b) = deltaStep (!b) c e w n s := by
    cases b <;> cases c <;> cases e <;> cases w <;> cases n <;> cases s <;> decide
  let advance (t z : ℕ) :=
    let e := z >>> 1056
    let w := z <<< 1056
    let n := z >>> 1
    let s := z <<< 1
    let p := e ^^^ w ^^^ n ^^^ s
    if t%2=0 then (z ||| e ||| w ||| n ||| s) ^^^ (z &&& p)
    else (z &&& e &&& w &&& n &&& s) ||| (p ^^^ (z &&& p))
  let index (x y : ℤ) := (558096 + 1056*x + y).toNat
  let bg (k : ℕ) := decide (k%2=1)
  let sim (k : ℕ) := Nat.rec (motive := fun _ => ℕ) (2^558096) advance k
  have step (k z i : ℕ) (h : 1056 ≤ i) :
      (advance k z).testBit i = deltaStep (decide (k%2=0)) (z.testBit i)
        (z.testBit (i+1056)) (z.testBit (i-1056)) (z.testBit (i+1)) (z.testBit (i-1)) := by
    have h1 : 1 ≤ i := by omega
    by_cases he : k%2=0 <;>
      simp [advance, deltaStep, he, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or,
        Nat.testBit_shiftLeft, Nat.testBit_shiftRight, h, h1, Nat.add_comm]
  have correct (k : ℕ) (x y : ℤ)
      (hx : -526+k≤x ∧ x+k≤526) (hy : -526+k≤y ∧ y+k≤526) :
      cell 137 k x y = ((sim k).testBit (index x y) ^^ bg k) := by
    induction k generalizing x y with
    | zero =>
      have hi0 : 558096 = index x y ↔ x=0 ∧ y=0 := by unfold index; omega
      change decide (x=0 ∧ y=0) = ((2^558096 : ℕ).testBit (index x y) ^^ false)
      simp only [Bool.xor_false, Nat.testBit_two_pow, hi0]
    | succ k ih =>
      have ix : 1056 ≤ index x y := by unfold index; omega
      have e : index x y + 1056 = index (x+1) y := by unfold index; omega
      have w : index x y - 1056 = index (x-1) y := by unfold index; omega
      have n : index x y + 1 = index x (y+1) := by unfold index; omega
      have s : index x y - 1 = index x (y-1) := by unfold index; omega
      have flip : bg (k+1) = !bg k := by
        rcases (show k%2=0 ∨ k%2=1 by omega) with hk|hk <;>
          simp [bg,hk,show (k+1)%2=1-k%2 by omega]
      have even : decide (k%2=0) = !bg k := by
        rcases (show k%2=0 ∨ k%2=1 by omega) with hk|hk <;> simp [bg,hk]
      have adv : sim (k+1) = advance k (sim k) := rfl
      rw [adv, step k _ _ ix, e, w, n, s, even, flip]
      simp only [cell]
      rw [ih x y (by omega) (by omega), ih (x+1) y (by omega) (by omega),
        ih (x-1) y (by omega) (by omega), ih x (y+1) (by omega) (by omega),
        ih x (y-1) (by omega) (by omega)]
      rw [← raw_deviation]
      simp
  let check (k z : ℕ) := if 21≤k ∧ k%2=1 then z.testBit 572881 else true
  let states (n : ℕ) : ℕ × Bool :=
    Nat.rec (motive := fun _ => ℕ × Bool) (2^558096,true)
      (fun k a => (advance k a.1, a.2 && check k a.1)) n
  have eq (n : ℕ) : (states n).1 = sim n := by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg (advance n) ih
  have before (n : ℕ) (h : (states n).2=true) (ht : t<n) : check t (sim t)=true := by
    induction n with
    | zero => omega
    | succ n ih =>
      change ((states n).2 && check n (states n).1)=true at h
      obtain ⟨prior,last⟩ := Bool.and_eq_true_iff.mp h
      by_cases he : t=n
      · rw [he, ← eq]; exact last
      · exact ih prior (by omega)
  have out := before 512 (by decide +kernel) (by omega)
  dsimp only [check] at out
  rw [if_pos ⟨lo,odd⟩] at out
  rw [correct t 14 1 (by omega) (by omega), show index 14 1=572881 by decide, out]
  simp [bg,odd]

/-- The first possible influence from the exterior must pass both sites
in order. The two signals are at least three steps apart. -/
lemma cascade (t : ℕ) (ht : 12 ≤ t)
    (bad : ¬ ((t%2=1 → cell 137 t 3 1=true) ∧
      (t%6=5 → cell 137 t 5 1=true) ∧
      ((t%6=2 ∨ t%6=5) → cell 137 t 7 1=false))) :
    ∃ u v : ℕ, 21 ≤ u ∧ u%2=1 ∧ u+3 ≤ v ∧ v%2=0 ∧ v+7 ≤ t ∧
      cell 137 u 14 1=true ∧ cell 137 v 13 2=true := by
  have second : ∃ v : ℕ, 21 ≤ v ∧ v ≤ t-7 ∧ v%2=0 ∧ cell 137 v 13 2=true := by
    by_contra h
    have d := (core_until false (t-7) (fun v hv lim par =>
      Bool.eq_false_iff.mpr fun lit => h ⟨v,hv,lim,par,lit⟩)).2.2 t ht
    exact bad ⟨d.1 (by omega), d.2.1 (by omega), d.2.2 (by omega)⟩
  obtain ⟨v,hv,limit,even,lit⟩ := second
  have first : ∃ u : ℕ, 21 ≤ u ∧ u ≤ v-2 ∧ u%2=1 ∧ cell 137 u 14 1=true := by
    by_contra h
    have west := (core_until true (v-2) (fun u hu lim par =>
      Bool.eq_false_iff.mpr fun on => h ⟨u,hu,lim,par,on⟩)).2.1 rfl (v-1) (by omega) (by omega) (by omega)
    have birth := (odd_birth (v-1) 13 2 (by decide)).mp
    rw [show v-1+1=v by omega] at birth
    have dark : cell 137 (v-1) 13 1=false := (birth lit).2.2.2
    exact Bool.noConfusion (dark.symm.trans west)
  obtain ⟨u,hu,delay,odd,on⟩ := first
  exact ⟨u,v,hu,odd,by omega,even,by omega,on,lit⟩

lemma initial_segment (t : ℕ) (ht : 12 ≤ t) (lim : t ≤ 522) :
    (t%2=1 → cell 137 t 3 1=true) ∧
    (t%6=5 → cell 137 t 5 1=true) ∧
    ((t%6=2 ∨ t%6=5) → cell 137 t 7 1=false) := by
  by_contra bad
  obtain ⟨u,v,hu,odd,huv,_,hvt,on,_⟩ := cascade t ht bad
  exact Bool.noConfusion (on.symm.trans (boundary_prefix u hu (by omega) odd))

lemma outer_dark (north : H1) (edge : H2) (t : ℕ) (ht : 21 ≤ t) (ho : t%2=1) :
    cell 137 t 14 1=false := by
  by_cases small : t ≤ 511
  · exact boundary_prefix t ht small ho
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, t=k+1 := ⟨t-1, by omega⟩
  apply Bool.eq_false_iff.mpr
  intro lit
  obtain ⟨e, _, n, s⟩ := (odd_birth k 14 1 (by decide)).mp lit
  change cell 137 k 15 1=false at e
  change cell 137 k 14 2=false at n
  change cell 137 k 14 0=false at s
  by_cases h : k%6=4
  · exact Bool.noConfusion (n.symm.trans (north k (by omega) h))
  · rcases edge k (by omega) (by omega) with a | b
    · exact Bool.noConfusion (s.symm.trans a)
    · exact Bool.noConfusion (e.symm.trans b)

theorem main : H1 → H2 → OMA.R_oeis_a279144_R1_H2_R1.H2 := by
  intro north edge t ht
  by_contra bad
  obtain ⟨u,v,hu,odd,_,_,_,lit,_⟩ := cascade t ht bad
  exact Bool.noConfusion (lit.symm.trans (outer_dark north edge u hu odd))

end OMA.R_oeis_a279144_R1_H2_R1_H2_R1
