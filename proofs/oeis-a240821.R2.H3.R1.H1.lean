import OMAReductions.R_oeis_a240821_R2_H3_R1

/-!
# H1 band 2n<7k for OEIS A240821 (submit-shaped)

Step oeis-a240821.R2.H3.R1.H1 of reduction oeis-a240821.R2.H3.R1.
Goal: forall n k : Nat, 1 <= k -> k < n -> n.Coprime k ->
n != 2k -> n != 4k -> (k < 128 and n < k+5 or 26k < 25n) -> 2n < 7k ->
not Immortal n k, where Immortal is OMA.S_oeis_a240821.Immortal, available
through the import chain of the reduction above.

Covers ratio r=n/k in (26/25, 7/2), r != 2, via copied certificates:
- r<3/2: Lifetime.lowerBand (reduction oeis-a240821.R3.H2.R1, lines 20-1897).
  That theorem is private upstream, so the block is copied here in full.
- 3/2<=r<=9/4, r!=2: HofstadterMiddle/Strips (merged proof
  oeis-a240821.R3.H1, lines 7-783). Proof files are not importable modules.
- 9/4<r<=7/2: HofstadterMortality.upper_band (reduction oeis-a240821.R3,
  lines 12-957).
Credit: @Hiphex (R1/R3 certificates), Air-crypto (IntegerEvaluation interface).
The disjunction, coprimality, the n != 4k hypothesis and the 128-cutoff are
not needed: the three bands cover all of 2n<7k except n=2k and n=k, which
the hypotheses already exclude.
-/

-- ===== Copied: Lifetime namespace from OMAReductions oeis-a240821.R3.H2.R1 (lines 20-1897) =====
namespace Lifetime
open OMA.S_oeis_a240821

-- The trajectory conversion follows AlexxRussell, #171458 (Apache-2.0).
private theorem extendTrajectory {n k : ℕ} (hk : k ≤ n) (h : Immortal n k) :
    ∃ F : ℤ → ℤ, (∀ i : ℤ, 1 ≤ i → i ≤ n → F i = i) ∧
      (∀ i : ℤ, n < i → F (i-k) < i ∧ F (i-n) < i ∧ F i = F (i-F (i-k)) + F (i-F (i-n))) := by
  obtain ⟨f, init, step⟩ := h
  let F (i : ℤ) : ℤ := f i.toNat
  refine ⟨F, ?_, ?_⟩
  · intro i lo hi
    have eq := init i.toNat (by omega) (by omega)
    dsimp [F]
    omega
  · intro i hi
    have q := step i.toNat (by omega)
    obtain ⟨x,y,z⟩ := q
    have p : (i - (k:ℤ)).toNat = i.toNat - k := by omega
    have r : (i - (n:ℤ)).toNat = i.toNat - n := by omega
    dsimp [F]
    rw [p,r]
    have a : (i - (f (i.toNat - k) : ℤ)).toNat = i.toNat - f (i.toNat-k) := by omega
    have b : (i - (f (i.toNat - n) : ℤ)).toNat = i.toNat - f (i.toNat-n) := by omega
    rw [a,b,z]
    omega

private theorem machine (K D T : ℤ)
    (F : ℤ → ℤ)
    (init : ∀ i : ℤ, 1 ≤ i → i ≤ K+D → F i = i)
    (step : ∀ i : ℤ, K+D < i → F (i-K) < i ∧ F (i-(K+D)) < i ∧
      F i = F (i-F (i-K)) + F (i-F (i-(K+D)))) :
    let v := fun p : ℤ × ℤ × ℤ => p.1*K+p.2.1*D+p.2.2*T
    let R := fun i u => F (v i) = v u
    (∀ i, 1 ≤ v i ∧ v i ≤ K+D → R i i) ∧
    (∀ i z {a b c d x y u w}, K+D < v i →
      R a x → R b y → R c u → R d w →
      (i-(1,0,0),i-(1,1,0),i-x,i-y,u+w) = (a,b,c,d,z) → R i z) ∧
    (∀ i {a x}, R a x → i-(1,0,0) = a → K+D < v i ∧ v i ≤ v x → False) := by
  intro v R
  have sub (a b : ℤ × ℤ × ℤ) : v (a-b) = v a - v b := by simp [v]; ring
  have add (a b : ℤ × ℤ × ℤ) : v (a+b) = v a + v b := by simp [v]; ring
  have ek : v (1,0,0) = K := by simp [v]
  have en : v (1,1,0) = K+D := by simp [v]
  refine ⟨fun i h => init _ h.1 h.2, ?_, ?_⟩
  · intro i z a b c d x y u w hi ha hb hc hd h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
    unfold R at ha hb hc hd ⊢
    rw [sub,ek] at ha
    rw [sub,en] at hb
    rw [sub] at hc hd
    rw [(step _ hi).2.2,ha,hb,hc,hd,add]
  · intro i a x ha h1 h
    subst a
    unfold R at ha
    rw [sub,ek] at ha
    have z := (step _ h.1).1
    rw [ha] at z
    exact h.2.not_gt z

set_option maxHeartbeats 6400000 in
private theorem chart0 (K D T : ℤ)
    (_b0 : 0 < K) (_b1 : 0 ≤ D) (_b2 : 2*D < K) (_b3 : 28*K+15*D < 5*T) (_b4 : 41*T ≤ 232*K+96*D)
    (F : ℤ → ℤ)
    (init : ∀ i : ℤ, 1 ≤ i → i ≤ K+D → F i = i)
    (step : ∀ i : ℤ, K+D < i → F (i-K) < i ∧ F (i-(K+D)) < i ∧
      F i = F (i-F (i-K)) + F (i-F (i-(K+D)))) : False := by
  obtain ⟨s,e,stop⟩ := machine K D T F init step
  have r0 := s (-5,0,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r1 := s (-5,-1,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r2 := s (1,0,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r3 := s (1,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r4 := e (-4,0,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r0 r1 r2 r3 (by decide +kernel)
  have r5 := s (-5,-2,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r6 := e (-4,-1,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r1 r5 r2 r3 (by decide +kernel)
  have r7 := e (-3,0,1) (-10,-2,2) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r4 r6 r1 r1 (by decide +kernel)
  have r8 := s (-5,-3,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r9 := e (-4,-2,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r5 r8 r2 r3 (by decide +kernel)
  have r10 := e (-3,-1,1) (-10,-4,2) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r6 r9 r5 r5 (by decide +kernel)
  have r11 := s (6,2,-1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r12 := s (6,1,-1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r13 := e (7,2,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r11 r12 r2 r3 (by decide +kernel)
  have r14 := s (6,0,-1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r15 := e (7,1,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r12 r14 r2 r3 (by decide +kernel)
  have r16 := e (8,2,-1) (12,2,-2) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r13 r15 r12 r12 (by decide +kernel)
  have r17 := s (6,4,-1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r18 := s (6,3,-1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r19 := e (7,4,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r17 r18 r2 r3 (by decide +kernel)
  have r20 := e (7,3,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r18 r11 r2 r3 (by decide +kernel)
  have r21 := e (8,4,-1) (12,6,-2) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r19 r20 r18 r18 (by decide +kernel)
  have r22 := e (-2,0,1) (24,8,-4) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r7 r10 r16 r21 (by decide +kernel)
  have r23 := s (-5,-4,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r24 := e (-4,-3,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r8 r23 r2 r3 (by decide +kernel)
  have r25 := e (-3,-2,1) (-10,-6,2) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r9 r24 r8 r8 (by decide +kernel)
  have r26 := e (8,3,-1) (12,4,-2) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r20 r13 r11 r11 (by decide +kernel)
  have r27 := s (6,5,-1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r28 := e (7,5,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r27 r17 r2 r3 (by decide +kernel)
  have r29 := e (8,5,-1) (12,8,-2) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r28 r19 r17 r17 (by decide +kernel)
  have r30 := e (-2,-1,1) (24,12,-4) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r10 r25 r26 r29 (by decide +kernel)
  have r31 := s (-28,-8,5) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r32 := s (-28,-9,5) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r33 := e (-27,-8,5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r31 r32 r2 r3 (by decide +kernel)
  have r34 := s (-28,-10,5) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r35 := e (-27,-9,5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r32 r34 r2 r3 (by decide +kernel)
  have r36 := e (-26,-8,5) (-56,-18,10) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r33 r35 r32 r32 (by decide +kernel)
  have r37 := s (-28,-11,5) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r38 := e (-27,-10,5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r34 r37 r2 r3 (by decide +kernel)
  have r39 := e (-26,-9,5) (-56,-20,10) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r35 r38 r34 r34 (by decide +kernel)
  have r40 := s (29,10,-5) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r41 := s (29,9,-5) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r42 := e (30,10,-5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r40 r41 r2 r3 (by decide +kernel)
  have r43 := s (29,8,-5) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r44 := e (30,9,-5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r41 r43 r2 r3 (by decide +kernel)
  have r45 := e (31,10,-5) (58,18,-10) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r42 r44 r41 r41 (by decide +kernel)
  have r46 := s (29,12,-5) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r47 := s (29,11,-5) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r48 := e (30,12,-5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r46 r47 r2 r3 (by decide +kernel)
  have r49 := e (30,11,-5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r47 r40 r2 r3 (by decide +kernel)
  have r50 := e (31,12,-5) (58,22,-10) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r48 r49 r47 r47 (by decide +kernel)
  have r51 := e (-25,-8,5) (116,40,-20) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r36 r39 r45 r50 (by decide +kernel)
  have r52 := s (-28,-12,5) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r53 := s (-28,-13,5) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r54 := e (-27,-12,5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r52 r53 r2 r3 (by decide +kernel)
  have r55 := s (-28,-14,5) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r56 := e (-27,-13,5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r53 r55 r2 r3 (by decide +kernel)
  have r57 := e (-26,-12,5) (-56,-26,10) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r54 r56 r53 r53 (by decide +kernel)
  have r58 := s (-28,-15,5) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r59 := e (-27,-14,5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r55 r58 r2 r3 (by decide +kernel)
  have r60 := e (-26,-13,5) (-56,-28,10) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r56 r59 r55 r55 (by decide +kernel)
  have r61 := s (29,14,-5) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r62 := s (29,13,-5) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r63 := e (30,14,-5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r61 r62 r2 r3 (by decide +kernel)
  have r64 := e (30,13,-5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r62 r46 r2 r3 (by decide +kernel)
  have r65 := e (31,14,-5) (58,26,-10) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r63 r64 r62 r62 (by decide +kernel)
  have r66 := s (29,16,-5) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r67 := s (29,15,-5) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r68 := e (30,16,-5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r66 r67 r2 r3 (by decide +kernel)
  have r69 := e (30,15,-5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r67 r61 r2 r3 (by decide +kernel)
  have r70 := e (31,16,-5) (58,30,-10) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r68 r69 r67 r67 (by decide +kernel)
  have r71 := e (-25,-12,5) (116,56,-20) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r57 r60 r65 r70 (by decide +kernel)
  have r72 := e (-1,0,1) (232,96,-40) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r22 r30 r51 r71 (by decide +kernel)
  exact stop (0,0,1) r72 (by decide +kernel) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)

set_option maxHeartbeats 6400000 in
private theorem chart16 (K D T : ℤ)
    (_b0 : 0 < K) (_b1 : 0 ≤ D) (_b2 : 2*D < K) (_b3 : 28*K+14*D < 5*T) (_b4 : 5*T ≤ 28*K+15*D) (_b5 : 31*T ≤ 176*K+67*D)
    (F : ℤ → ℤ)
    (init : ∀ i : ℤ, 1 ≤ i → i ≤ K+D → F i = i)
    (step : ∀ i : ℤ, K+D < i → F (i-K) < i ∧ F (i-(K+D)) < i ∧
      F i = F (i-F (i-K)) + F (i-F (i-(K+D)))) : False := by
  obtain ⟨s,e,stop⟩ := machine K D T F init step
  have r0 := s (-5,0,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r1 := s (-5,-1,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r2 := s (1,0,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r3 := s (1,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r4 := e (-4,0,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r0 r1 r2 r3 (by decide +kernel)
  have r5 := s (-5,-2,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r6 := e (-4,-1,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r1 r5 r2 r3 (by decide +kernel)
  have r7 := e (-3,0,1) (-10,-2,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r4 r6 r1 r1 (by decide +kernel)
  have r8 := s (-5,-3,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r9 := e (-4,-2,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r5 r8 r2 r3 (by decide +kernel)
  have r10 := e (-3,-1,1) (-10,-4,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r6 r9 r5 r5 (by decide +kernel)
  have r11 := s (6,2,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r12 := s (6,1,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r13 := e (7,2,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r11 r12 r2 r3 (by decide +kernel)
  have r14 := s (6,0,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r15 := e (7,1,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r12 r14 r2 r3 (by decide +kernel)
  have r16 := e (8,2,-1) (12,2,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r13 r15 r12 r12 (by decide +kernel)
  have r17 := s (6,4,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r18 := s (6,3,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r19 := e (7,4,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r17 r18 r2 r3 (by decide +kernel)
  have r20 := e (7,3,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r18 r11 r2 r3 (by decide +kernel)
  have r21 := e (8,4,-1) (12,6,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r19 r20 r18 r18 (by decide +kernel)
  have r22 := e (-2,0,1) (24,8,-4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r7 r10 r16 r21 (by decide +kernel)
  have r23 := s (-5,-4,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r24 := e (-4,-3,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r8 r23 r2 r3 (by decide +kernel)
  have r25 := e (-3,-2,1) (-10,-6,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r9 r24 r8 r8 (by decide +kernel)
  have r26 := e (8,3,-1) (12,4,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r20 r13 r11 r11 (by decide +kernel)
  have r27 := s (6,5,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r28 := e (7,5,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r27 r17 r2 r3 (by decide +kernel)
  have r29 := e (8,5,-1) (12,8,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r28 r19 r17 r17 (by decide +kernel)
  have r30 := e (-2,-1,1) (24,12,-4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r10 r25 r26 r29 (by decide +kernel)
  have r31 := s (-28,-8,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r32 := s (-28,-9,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r33 := e (-27,-8,5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r31 r32 r2 r3 (by decide +kernel)
  have r34 := s (-28,-10,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r35 := e (-27,-9,5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r32 r34 r2 r3 (by decide +kernel)
  have r36 := e (-26,-8,5) (-56,-18,10) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r33 r35 r32 r32 (by decide +kernel)
  have r37 := s (-28,-11,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r38 := e (-27,-10,5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r34 r37 r2 r3 (by decide +kernel)
  have r39 := e (-26,-9,5) (-56,-20,10) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r35 r38 r34 r34 (by decide +kernel)
  have r40 := s (29,10,-5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r41 := s (29,9,-5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r42 := e (30,10,-5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r40 r41 r2 r3 (by decide +kernel)
  have r43 := s (29,8,-5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r44 := e (30,9,-5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r41 r43 r2 r3 (by decide +kernel)
  have r45 := e (31,10,-5) (58,18,-10) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r42 r44 r41 r41 (by decide +kernel)
  have r46 := s (29,12,-5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r47 := s (29,11,-5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r48 := e (30,12,-5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r46 r47 r2 r3 (by decide +kernel)
  have r49 := e (30,11,-5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r47 r40 r2 r3 (by decide +kernel)
  have r50 := e (31,12,-5) (58,22,-10) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r48 r49 r47 r47 (by decide +kernel)
  have r51 := e (-25,-8,5) (116,40,-20) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r36 r39 r45 r50 (by decide +kernel)
  have r52 := s (-28,-12,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r53 := s (-28,-13,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r54 := e (-27,-12,5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r52 r53 r2 r3 (by decide +kernel)
  have r55 := s (-28,-14,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r56 := e (-27,-13,5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r53 r55 r2 r3 (by decide +kernel)
  have r57 := e (-26,-12,5) (-56,-26,10) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r54 r56 r53 r53 (by decide +kernel)
  have r58 := s (-27,-14,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r59 := e (-26,-13,5) (-27,-13,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r56 r58 r55 r3 (by decide +kernel)
  have r60 := s (29,14,-5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r61 := s (29,13,-5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r62 := e (30,14,-5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r60 r61 r2 r3 (by decide +kernel)
  have r63 := e (30,13,-5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r61 r46 r2 r3 (by decide +kernel)
  have r64 := e (31,14,-5) (58,26,-10) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r62 r63 r61 r61 (by decide +kernel)
  have r65 := e (2,1,0) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r3 r2 r2 r3 (by decide +kernel)
  have r66 := e (-25,-12,5) (60,27,-10) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r57 r59 r64 r65 (by decide +kernel)
  have r67 := e (-1,0,1) (176,67,-30) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r22 r30 r51 r66 (by decide +kernel)
  exact stop (0,0,1) r67 (by decide +kernel) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)

set_option maxHeartbeats 6400000 in
private theorem chart41 (K D T : ℤ)
    (_b0 : 0 < K) (_b1 : 0 ≤ D) (_b2 : 2*D < K) (_b3 : 19*T < 124*K+42*D) (_b4 : 124*K+41*D ≤ 19*T) (_b5 : 9*T < 58*K+26*D) (_b6 : 58*K+25*D ≤ 9*T)
    (F : ℤ → ℤ)
    (init : ∀ i : ℤ, 1 ≤ i → i ≤ K+D → F i = i)
    (step : ∀ i : ℤ, K+D < i → F (i-K) < i ∧ F (i-(K+D)) < i ∧
      F i = F (i-F (i-K)) + F (i-F (i-(K+D)))) : False := by
  obtain ⟨s,e,stop⟩ := machine K D T F init step
  have r0 := s (-6,0,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r1 := s (-6,-1,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r2 := s (1,0,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r3 := s (1,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r4 := e (-5,0,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r0 r1 r2 r3 (by decide +kernel)
  have r5 := s (-6,-2,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r6 := e (-5,-1,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r1 r5 r2 r3 (by decide +kernel)
  have r7 := e (-4,0,1) (-12,-2,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r4 r6 r1 r1 (by decide +kernel)
  have r8 := s (-6,-3,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r9 := e (-5,-2,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r5 r8 r2 r3 (by decide +kernel)
  have r10 := e (-4,-1,1) (-12,-4,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r6 r9 r5 r5 (by decide +kernel)
  have r11 := s (7,2,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r12 := s (7,1,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r13 := e (8,2,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r11 r12 r2 r3 (by decide +kernel)
  have r14 := s (7,0,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r15 := e (8,1,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r12 r14 r2 r3 (by decide +kernel)
  have r16 := e (9,2,-1) (14,2,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r13 r15 r12 r12 (by decide +kernel)
  have r17 := s (7,4,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r18 := s (7,3,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r19 := e (8,4,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r17 r18 r2 r3 (by decide +kernel)
  have r20 := e (8,3,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r18 r11 r2 r3 (by decide +kernel)
  have r21 := e (9,4,-1) (14,6,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r19 r20 r18 r18 (by decide +kernel)
  have r22 := e (-3,0,1) (28,8,-4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r7 r10 r16 r21 (by decide +kernel)
  have r23 := s (-6,-4,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r24 := e (-5,-3,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r8 r23 r2 r3 (by decide +kernel)
  have r25 := e (-4,-2,1) (-12,-6,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r9 r24 r8 r8 (by decide +kernel)
  have r26 := e (9,3,-1) (14,4,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r20 r13 r11 r11 (by decide +kernel)
  have r27 := s (7,5,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r28 := e (8,5,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r27 r17 r2 r3 (by decide +kernel)
  have r29 := e (9,5,-1) (14,8,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r28 r19 r17 r17 (by decide +kernel)
  have r30 := e (-3,-1,1) (28,12,-4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r10 r25 r26 r29 (by decide +kernel)
  have r31 := s (-32,-8,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r32 := s (-32,-9,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r33 := e (-31,-8,5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r31 r32 r2 r3 (by decide +kernel)
  have r34 := s (-32,-10,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r35 := e (-31,-9,5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r32 r34 r2 r3 (by decide +kernel)
  have r36 := e (-30,-8,5) (-64,-18,10) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r33 r35 r32 r32 (by decide +kernel)
  have r37 := s (-32,-12,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r38 := s (-32,-13,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r39 := e (-31,-12,5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r37 r38 r2 r3 (by decide +kernel)
  have r40 := s (-32,-14,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r41 := e (-31,-13,5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r38 r40 r2 r3 (by decide +kernel)
  have r42 := e (-30,-12,5) (-64,-26,10) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r39 r41 r38 r38 (by decide +kernel)
  have r43 := e (-2,0,1) (-128,-44,20) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r22 r30 r36 r42 (by decide +kernel)
  have r44 := s (-6,-5,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r45 := e (-5,-4,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r23 r44 r2 r3 (by decide +kernel)
  have r46 := e (-4,-3,1) (-12,-8,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r24 r45 r23 r23 (by decide +kernel)
  have r47 := s (7,6,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r48 := e (8,6,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r47 r27 r2 r3 (by decide +kernel)
  have r49 := e (9,6,-1) (14,10,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r48 r28 r27 r27 (by decide +kernel)
  have r50 := e (-3,-2,1) (28,16,-4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r25 r46 r21 r49 (by decide +kernel)
  have r51 := s (-32,-15,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r52 := e (-31,-14,5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r40 r51 r2 r3 (by decide +kernel)
  have r53 := e (-30,-13,5) (-64,-28,10) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r41 r52 r40 r40 (by decide +kernel)
  have r54 := s (-31,-17,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r55 := s (-31,-18,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r56 := e (-30,-17,5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r54 r55 r2 r3 (by decide +kernel)
  have r57 := e (-2,-1,1) (-62,-27,10) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r30 r50 r53 r56 (by decide +kernel)
  have r58 := s (124,44,-19) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r59 := s (124,43,-19) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r60 := e (125,44,-19) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r58 r59 r2 r3 (by decide +kernel)
  have r61 := s (124,42,-19) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r62 := e (125,43,-19) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r59 r61 r2 r3 (by decide +kernel)
  have r63 := e (126,44,-19) (248,86,-38) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r60 r62 r59 r59 (by decide +kernel)
  have r64 := s (125,42,-19) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r65 := e (126,43,-19) (125,43,-19) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r62 r64 r61 r3 (by decide +kernel)
  have r66 := s (-123,-42,19) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r67 := s (-123,-43,19) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r68 := e (-122,-42,19) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r66 r67 r2 r3 (by decide +kernel)
  have r69 := s (-123,-44,19) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r70 := e (-122,-43,19) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r67 r69 r2 r3 (by decide +kernel)
  have r71 := e (-121,-42,19) (-246,-86,38) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r68 r70 r67 r67 (by decide +kernel)
  have r72 := e (2,1,0) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r3 r2 r2 r3 (by decide +kernel)
  have r73 := e (127,44,-19) (-244,-85,38) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r63 r65 r71 r72 (by decide +kernel)
  have r74 := s (58,27,-9) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r75 := s (58,26,-9) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r76 := e (59,27,-9) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r74 r75 r2 r3 (by decide +kernel)
  have r77 := s (59,26,-9) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r78 := e (60,27,-9) (59,27,-9) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r76 r77 r75 r3 (by decide +kernel)
  have r79 := s (59,25,-9) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r80 := e (60,26,-9) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r77 r79 r2 r3 (by decide +kernel)
  have r81 := s (1,-1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r82 := e (2,0,0) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r2 r81 r2 r3 (by decide +kernel)
  have r83 := e (61,27,-9) (61,27,-9) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r78 r80 r82 r77 (by decide +kernel)
  have r84 := e (-1,0,1) (-183,-58,29) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r43 r57 r73 r83 (by decide +kernel)
  exact stop (0,0,1) r84 (by decide +kernel) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)

set_option maxHeartbeats 6400000 in
private theorem chart43 (K D T : ℤ)
    (_b0 : 0 < K) (_b1 : 0 ≤ D) (_b2 : 2*D < K) (_b3 : 32*K+15*D < 5*T) (_b4 : 19*T < 124*K+42*D) (_b5 : 124*K+41*D ≤ 19*T) (_b6 : 9*T < 58*K+25*D)
    (F : ℤ → ℤ)
    (init : ∀ i : ℤ, 1 ≤ i → i ≤ K+D → F i = i)
    (step : ∀ i : ℤ, K+D < i → F (i-K) < i ∧ F (i-(K+D)) < i ∧
      F i = F (i-F (i-K)) + F (i-F (i-(K+D)))) : False := by
  obtain ⟨s,e,stop⟩ := machine K D T F init step
  have r0 := s (-6,0,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r1 := s (-6,-1,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r2 := s (1,0,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r3 := s (1,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r4 := e (-5,0,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r0 r1 r2 r3 (by decide +kernel)
  have r5 := s (-6,-2,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r6 := e (-5,-1,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r1 r5 r2 r3 (by decide +kernel)
  have r7 := e (-4,0,1) (-12,-2,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r4 r6 r1 r1 (by decide +kernel)
  have r8 := s (-6,-3,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r9 := e (-5,-2,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r5 r8 r2 r3 (by decide +kernel)
  have r10 := e (-4,-1,1) (-12,-4,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r6 r9 r5 r5 (by decide +kernel)
  have r11 := s (7,2,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r12 := s (7,1,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r13 := e (8,2,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r11 r12 r2 r3 (by decide +kernel)
  have r14 := s (7,0,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r15 := e (8,1,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r12 r14 r2 r3 (by decide +kernel)
  have r16 := e (9,2,-1) (14,2,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r13 r15 r12 r12 (by decide +kernel)
  have r17 := s (7,4,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r18 := s (7,3,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r19 := e (8,4,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r17 r18 r2 r3 (by decide +kernel)
  have r20 := e (8,3,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r18 r11 r2 r3 (by decide +kernel)
  have r21 := e (9,4,-1) (14,6,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r19 r20 r18 r18 (by decide +kernel)
  have r22 := e (-3,0,1) (28,8,-4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r7 r10 r16 r21 (by decide +kernel)
  have r23 := s (-6,-4,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r24 := e (-5,-3,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r8 r23 r2 r3 (by decide +kernel)
  have r25 := e (-4,-2,1) (-12,-6,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r9 r24 r8 r8 (by decide +kernel)
  have r26 := e (9,3,-1) (14,4,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r20 r13 r11 r11 (by decide +kernel)
  have r27 := s (7,5,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r28 := e (8,5,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r27 r17 r2 r3 (by decide +kernel)
  have r29 := e (9,5,-1) (14,8,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r28 r19 r17 r17 (by decide +kernel)
  have r30 := e (-3,-1,1) (28,12,-4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r10 r25 r26 r29 (by decide +kernel)
  have r31 := s (-32,-8,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r32 := s (-32,-9,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r33 := e (-31,-8,5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r31 r32 r2 r3 (by decide +kernel)
  have r34 := s (-32,-10,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r35 := e (-31,-9,5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r32 r34 r2 r3 (by decide +kernel)
  have r36 := e (-30,-8,5) (-64,-18,10) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r33 r35 r32 r32 (by decide +kernel)
  have r37 := s (-32,-12,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r38 := s (-32,-13,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r39 := e (-31,-12,5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r37 r38 r2 r3 (by decide +kernel)
  have r40 := s (-32,-14,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r41 := e (-31,-13,5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r38 r40 r2 r3 (by decide +kernel)
  have r42 := e (-30,-12,5) (-64,-26,10) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r39 r41 r38 r38 (by decide +kernel)
  have r43 := e (-2,0,1) (-128,-44,20) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r22 r30 r36 r42 (by decide +kernel)
  have r44 := s (-6,-5,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r45 := e (-5,-4,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r23 r44 r2 r3 (by decide +kernel)
  have r46 := e (-4,-3,1) (-12,-8,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r24 r45 r23 r23 (by decide +kernel)
  have r47 := s (7,6,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r48 := e (8,6,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r47 r27 r2 r3 (by decide +kernel)
  have r49 := e (9,6,-1) (14,10,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r48 r28 r27 r27 (by decide +kernel)
  have r50 := e (-3,-2,1) (28,16,-4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r25 r46 r21 r49 (by decide +kernel)
  have r51 := s (-32,-15,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r52 := e (-31,-14,5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r40 r51 r2 r3 (by decide +kernel)
  have r53 := e (-30,-13,5) (-64,-28,10) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r41 r52 r40 r40 (by decide +kernel)
  have r54 := s (-31,-17,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r55 := s (-31,-18,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r56 := e (-30,-17,5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r54 r55 r2 r3 (by decide +kernel)
  have r57 := e (-2,-1,1) (-62,-27,10) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r30 r50 r53 r56 (by decide +kernel)
  have r58 := s (124,44,-19) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r59 := s (124,43,-19) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r60 := e (125,44,-19) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r58 r59 r2 r3 (by decide +kernel)
  have r61 := s (124,42,-19) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r62 := e (125,43,-19) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r59 r61 r2 r3 (by decide +kernel)
  have r63 := e (126,44,-19) (248,86,-38) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r60 r62 r59 r59 (by decide +kernel)
  have r64 := s (125,42,-19) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r65 := e (126,43,-19) (125,43,-19) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r62 r64 r61 r3 (by decide +kernel)
  have r66 := s (-123,-42,19) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r67 := s (-123,-43,19) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r68 := e (-122,-42,19) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r66 r67 r2 r3 (by decide +kernel)
  have r69 := s (-123,-44,19) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r70 := e (-122,-43,19) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r67 r69 r2 r3 (by decide +kernel)
  have r71 := e (-121,-42,19) (-246,-86,38) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r68 r70 r67 r67 (by decide +kernel)
  have r72 := e (2,1,0) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r3 r2 r2 r3 (by decide +kernel)
  have r73 := e (127,44,-19) (-244,-85,38) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r63 r65 r71 r72 (by decide +kernel)
  have r74 := s (58,27,-9) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r75 := s (58,26,-9) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r76 := e (59,27,-9) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r74 r75 r2 r3 (by decide +kernel)
  have r77 := s (58,25,-9) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r78 := e (59,26,-9) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r75 r77 r2 r3 (by decide +kernel)
  have r79 := e (60,27,-9) (116,52,-18) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r76 r78 r75 r75 (by decide +kernel)
  have r80 := s (59,25,-9) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r81 := e (60,26,-9) (59,26,-9) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r78 r80 r77 r3 (by decide +kernel)
  have r82 := s (-57,-25,9) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r83 := s (-57,-26,9) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r84 := e (-56,-25,9) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r82 r83 r2 r3 (by decide +kernel)
  have r85 := s (-57,-27,9) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r86 := e (-56,-26,9) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r83 r85 r2 r3 (by decide +kernel)
  have r87 := e (-55,-25,9) (-114,-52,18) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r84 r86 r83 r83 (by decide +kernel)
  have r88 := e (61,27,-9) (-112,-51,18) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r79 r81 r87 r72 (by decide +kernel)
  have r89 := e (-1,0,1) (-356,-136,56) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r43 r57 r73 r88 (by decide +kernel)
  exact stop (0,0,1) r89 (by decide +kernel) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)

set_option maxHeartbeats 6400000 in
private theorem chart45 (K D T : ℤ)
    (_b0 : 0 < K) (_b1 : 0 ≤ D) (_b2 : 2*D < K) (_b3 : 5*T ≤ 33*K+9*D) (_b4 : 32*K+15*D < 5*T) (_b5 : 124*K+42*D ≤ 19*T) (_b6 : 9*T < 58*K+25*D)
    (F : ℤ → ℤ)
    (init : ∀ i : ℤ, 1 ≤ i → i ≤ K+D → F i = i)
    (step : ∀ i : ℤ, K+D < i → F (i-K) < i ∧ F (i-(K+D)) < i ∧
      F i = F (i-F (i-K)) + F (i-F (i-(K+D)))) : False := by
  obtain ⟨s,e,stop⟩ := machine K D T F init step
  have r0 := s (-6,0,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r1 := s (-6,-1,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r2 := s (1,0,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r3 := s (1,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r4 := e (-5,0,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r0 r1 r2 r3 (by decide +kernel)
  have r5 := s (-6,-2,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r6 := e (-5,-1,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r1 r5 r2 r3 (by decide +kernel)
  have r7 := e (-4,0,1) (-12,-2,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r4 r6 r1 r1 (by decide +kernel)
  have r8 := s (-6,-3,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r9 := e (-5,-2,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r5 r8 r2 r3 (by decide +kernel)
  have r10 := e (-4,-1,1) (-12,-4,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r6 r9 r5 r5 (by decide +kernel)
  have r11 := s (7,2,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r12 := s (7,1,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r13 := e (8,2,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r11 r12 r2 r3 (by decide +kernel)
  have r14 := s (7,0,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r15 := e (8,1,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r12 r14 r2 r3 (by decide +kernel)
  have r16 := e (9,2,-1) (14,2,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r13 r15 r12 r12 (by decide +kernel)
  have r17 := s (7,4,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r18 := s (7,3,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r19 := e (8,4,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r17 r18 r2 r3 (by decide +kernel)
  have r20 := e (8,3,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r18 r11 r2 r3 (by decide +kernel)
  have r21 := e (9,4,-1) (14,6,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r19 r20 r18 r18 (by decide +kernel)
  have r22 := e (-3,0,1) (28,8,-4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r7 r10 r16 r21 (by decide +kernel)
  have r23 := s (-6,-4,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r24 := e (-5,-3,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r8 r23 r2 r3 (by decide +kernel)
  have r25 := e (-4,-2,1) (-12,-6,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r9 r24 r8 r8 (by decide +kernel)
  have r26 := e (9,3,-1) (14,4,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r20 r13 r11 r11 (by decide +kernel)
  have r27 := s (7,5,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r28 := e (8,5,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r27 r17 r2 r3 (by decide +kernel)
  have r29 := e (9,5,-1) (14,8,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r28 r19 r17 r17 (by decide +kernel)
  have r30 := e (-3,-1,1) (28,12,-4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r10 r25 r26 r29 (by decide +kernel)
  have r31 := s (-32,-8,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r32 := s (-32,-9,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r33 := e (-31,-8,5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r31 r32 r2 r3 (by decide +kernel)
  have r34 := s (-32,-10,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r35 := e (-31,-9,5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r32 r34 r2 r3 (by decide +kernel)
  have r36 := e (-30,-8,5) (-64,-18,10) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r33 r35 r32 r32 (by decide +kernel)
  have r37 := s (-32,-12,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r38 := s (-32,-13,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r39 := e (-31,-12,5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r37 r38 r2 r3 (by decide +kernel)
  have r40 := s (-32,-14,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r41 := e (-31,-13,5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r38 r40 r2 r3 (by decide +kernel)
  have r42 := e (-30,-12,5) (-64,-26,10) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r39 r41 r38 r38 (by decide +kernel)
  have r43 := e (-2,0,1) (-128,-44,20) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r22 r30 r36 r42 (by decide +kernel)
  have r44 := s (-6,-5,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r45 := e (-5,-4,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r23 r44 r2 r3 (by decide +kernel)
  have r46 := e (-4,-3,1) (-12,-8,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r24 r45 r23 r23 (by decide +kernel)
  have r47 := s (7,6,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r48 := e (8,6,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r47 r27 r2 r3 (by decide +kernel)
  have r49 := e (9,6,-1) (14,10,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r48 r28 r27 r27 (by decide +kernel)
  have r50 := e (-3,-2,1) (28,16,-4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r25 r46 r21 r49 (by decide +kernel)
  have r51 := s (-32,-15,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r52 := e (-31,-14,5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r40 r51 r2 r3 (by decide +kernel)
  have r53 := e (-30,-13,5) (-64,-28,10) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r41 r52 r40 r40 (by decide +kernel)
  have r54 := s (-31,-17,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r55 := s (-31,-18,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r56 := e (-30,-17,5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r54 r55 r2 r3 (by decide +kernel)
  have r57 := e (-2,-1,1) (-62,-27,10) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r30 r50 r53 r56 (by decide +kernel)
  have r58 := s (124,44,-19) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r59 := s (124,43,-19) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r60 := e (125,44,-19) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r58 r59 r2 r3 (by decide +kernel)
  have r61 := s (125,43,-19) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r62 := e (126,44,-19) (125,44,-19) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r60 r61 r59 r3 (by decide +kernel)
  have r63 := s (125,42,-19) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r64 := e (126,43,-19) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r61 r63 r2 r3 (by decide +kernel)
  have r65 := s (1,-1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r66 := e (2,0,0) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r2 r65 r2 r3 (by decide +kernel)
  have r67 := e (127,44,-19) (127,44,-19) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r62 r64 r66 r61 (by decide +kernel)
  have r68 := s (58,27,-9) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r69 := s (58,26,-9) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r70 := e (59,27,-9) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r68 r69 r2 r3 (by decide +kernel)
  have r71 := s (58,25,-9) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r72 := e (59,26,-9) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r69 r71 r2 r3 (by decide +kernel)
  have r73 := e (60,27,-9) (116,52,-18) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r70 r72 r69 r69 (by decide +kernel)
  have r74 := s (59,25,-9) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r75 := e (60,26,-9) (59,26,-9) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r72 r74 r71 r3 (by decide +kernel)
  have r76 := s (-57,-25,9) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r77 := s (-57,-26,9) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r78 := e (-56,-25,9) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r76 r77 r2 r3 (by decide +kernel)
  have r79 := s (-57,-27,9) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r80 := e (-56,-26,9) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r77 r79 r2 r3 (by decide +kernel)
  have r81 := e (-55,-25,9) (-114,-52,18) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r78 r80 r77 r77 (by decide +kernel)
  have r82 := e (2,1,0) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r3 r2 r2 r3 (by decide +kernel)
  have r83 := e (61,27,-9) (-112,-51,18) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r73 r75 r81 r82 (by decide +kernel)
  have r84 := e (-1,0,1) (15,-7,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r43 r57 r67 r83 (by decide +kernel)
  exact stop (0,0,1) r84 (by decide +kernel) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)

set_option maxHeartbeats 6400000 in
private theorem chart85 (K D T : ℤ)
    (_b0 : 0 < K) (_b1 : 0 ≤ D) (_b2 : 2*D < K) (_b3 : T ≤ 7*K+5*D) (_b4 : 23*T < 172*K+47*D) (_b5 : 46*T < 345*K+88*D) (_b6 : 516*K+140*D ≤ 69*T)
    (F : ℤ → ℤ)
    (init : ∀ i : ℤ, 1 ≤ i → i ≤ K+D → F i = i)
    (step : ∀ i : ℤ, K+D < i → F (i-K) < i ∧ F (i-(K+D)) < i ∧
      F i = F (i-F (i-K)) + F (i-F (i-(K+D)))) : False := by
  obtain ⟨s,e,stop⟩ := machine K D T F init step
  have r0 := s (-7,0,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r1 := s (-7,-1,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r2 := s (1,0,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r3 := s (1,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r4 := e (-6,0,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r0 r1 r2 r3 (by decide +kernel)
  have r5 := s (-7,-2,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r6 := e (-6,-1,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r1 r5 r2 r3 (by decide +kernel)
  have r7 := e (-5,0,1) (-14,-2,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r4 r6 r1 r1 (by decide +kernel)
  have r8 := s (-7,-3,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r9 := e (-6,-2,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r5 r8 r2 r3 (by decide +kernel)
  have r10 := e (-5,-1,1) (-14,-4,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r6 r9 r5 r5 (by decide +kernel)
  have r11 := s (8,2,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r12 := s (8,1,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r13 := e (9,2,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r11 r12 r2 r3 (by decide +kernel)
  have r14 := s (8,0,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r15 := e (9,1,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r12 r14 r2 r3 (by decide +kernel)
  have r16 := e (10,2,-1) (16,2,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r13 r15 r12 r12 (by decide +kernel)
  have r17 := s (8,4,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r18 := s (8,3,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r19 := e (9,4,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r17 r18 r2 r3 (by decide +kernel)
  have r20 := e (9,3,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r18 r11 r2 r3 (by decide +kernel)
  have r21 := e (10,4,-1) (16,6,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r19 r20 r18 r18 (by decide +kernel)
  have r22 := e (-4,0,1) (32,8,-4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r7 r10 r16 r21 (by decide +kernel)
  have r23 := s (-7,-4,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r24 := e (-6,-3,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r8 r23 r2 r3 (by decide +kernel)
  have r25 := e (-5,-2,1) (-14,-6,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r9 r24 r8 r8 (by decide +kernel)
  have r26 := e (10,3,-1) (16,4,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r20 r13 r11 r11 (by decide +kernel)
  have r27 := s (8,5,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r28 := e (9,5,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r27 r17 r2 r3 (by decide +kernel)
  have r29 := e (10,5,-1) (16,8,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r28 r19 r17 r17 (by decide +kernel)
  have r30 := e (-4,-1,1) (32,12,-4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r10 r25 r26 r29 (by decide +kernel)
  have r31 := s (-37,-8,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r32 := s (-37,-9,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r33 := e (-36,-8,5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r31 r32 r2 r3 (by decide +kernel)
  have r34 := s (-37,-10,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r35 := e (-36,-9,5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r32 r34 r2 r3 (by decide +kernel)
  have r36 := e (-35,-8,5) (-74,-18,10) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r33 r35 r32 r32 (by decide +kernel)
  have r37 := s (-36,-12,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r38 := s (-36,-13,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r39 := e (-35,-12,5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r37 r38 r2 r3 (by decide +kernel)
  have r40 := e (-3,0,1) (-72,-17,10) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r22 r30 r36 r39 (by decide +kernel)
  have r41 := s (-6,-4,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r42 := e (-5,-3,1) (-6,-3,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r24 r41 r23 r3 (by decide +kernel)
  have r43 := e (2,1,0) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r3 r2 r2 r3 (by decide +kernel)
  have r44 := e (-4,-2,1) (18,7,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r25 r42 r21 r43 (by decide +kernel)
  have r45 := s (-36,-14,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r46 := e (-35,-13,5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r38 r45 r2 r3 (by decide +kernel)
  have r47 := s (-21,-8,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r48 := e (-3,-1,1) (-19,-7,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r30 r44 r46 r47 (by decide +kernel)
  have r49 := s (68,17,-9) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r50 := s (68,16,-9) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r51 := e (69,17,-9) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r49 r50 r2 r3 (by decide +kernel)
  have r52 := s (68,15,-9) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r53 := e (69,16,-9) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r50 r52 r2 r3 (by decide +kernel)
  have r54 := e (70,17,-9) (136,32,-18) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r51 r53 r50 r50 (by decide +kernel)
  have r55 := s (15,7,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r56 := s (15,6,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r57 := e (16,7,-2) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r55 r56 r2 r3 (by decide +kernel)
  have r58 := s (15,5,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r59 := e (16,6,-2) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r56 r58 r2 r3 (by decide +kernel)
  have r60 := e (17,7,-2) (30,12,-4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r57 r59 r56 r56 (by decide +kernel)
  have r61 := e (-2,0,1) (166,44,-22) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r40 r48 r54 r60 (by decide +kernel)
  have r62 := s (-6,-5,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r63 := e (-5,-4,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r41 r62 r2 r3 (by decide +kernel)
  have r64 := s (1,-1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r65 := e (2,0,0) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r2 r64 r2 r3 (by decide +kernel)
  have r66 := e (-4,-3,1) (-4,-3,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r42 r63 r65 r41 (by decide +kernel)
  have r67 := s (-21,-9,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r68 := e (-3,-2,1) (-20,-8,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r44 r66 r67 r3 (by decide +kernel)
  have r69 := s (15,4,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r70 := e (16,5,-2) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r58 r69 r2 r3 (by decide +kernel)
  have r71 := e (17,6,-2) (30,10,-4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r59 r70 r58 r58 (by decide +kernel)
  have r72 := s (-14,-5,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r73 := s (-14,-6,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r74 := e (-13,-5,2) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r72 r73 r2 r3 (by decide +kernel)
  have r75 := s (-14,-7,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r76 := e (-13,-6,2) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r73 r75 r2 r3 (by decide +kernel)
  have r77 := e (-12,-5,2) (-28,-12,4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r74 r76 r73 r73 (by decide +kernel)
  have r78 := s (-14,-3,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r79 := s (-14,-4,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r80 := e (-13,-3,2) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r78 r79 r2 r3 (by decide +kernel)
  have r81 := e (-13,-4,2) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r79 r72 r2 r3 (by decide +kernel)
  have r82 := e (-12,-3,2) (-28,-8,4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r80 r81 r79 r79 (by decide +kernel)
  have r83 := e (18,7,-2) (-56,-20,8) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r60 r71 r77 r82 (by decide +kernel)
  have r84 := e (-2,-1,1) (-26,-10,4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r48 r68 r71 r83 (by decide +kernel)
  have r85 := s (-172,-44,23) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r86 := s (-172,-45,23) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r87 := e (-171,-44,23) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r85 r86 r2 r3 (by decide +kernel)
  have r88 := s (-172,-46,23) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r89 := e (-171,-45,23) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r86 r88 r2 r3 (by decide +kernel)
  have r90 := e (-170,-44,23) (-344,-90,46) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r87 r89 r86 r86 (by decide +kernel)
  have r91 := s (-171,-46,23) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r92 := e (-170,-45,23) (-171,-45,23) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r89 r91 r88 r3 (by decide +kernel)
  have r93 := s (173,46,-23) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r94 := s (173,45,-23) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r95 := e (174,46,-23) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r93 r94 r2 r3 (by decide +kernel)
  have r96 := s (173,44,-23) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r97 := e (174,45,-23) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r94 r96 r2 r3 (by decide +kernel)
  have r98 := e (175,46,-23) (346,90,-46) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r95 r97 r94 r94 (by decide +kernel)
  have r99 := e (-169,-44,23) (348,91,-46) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r90 r92 r98 r43 (by decide +kernel)
  have r100 := s (-171,-47,23) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r101 := e (-170,-46,23) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r91 r100 r2 r3 (by decide +kernel)
  have r102 := e (-169,-45,23) (-169,-45,23) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r92 r101 r65 r91 (by decide +kernel)
  have r103 := s (-516,-135,69) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r104 := e (-168,-44,23) (-515,-134,69) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r99 r102 r103 r3 (by decide +kernel)
  have r105 := s (-171,-48,23) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r106 := e (-170,-47,23) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r100 r105 r2 r3 (by decide +kernel)
  have r107 := e (-169,-46,23) (-342,-94,46) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r101 r106 r100 r100 (by decide +kernel)
  have r108 := s (172,49,-23) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r109 := s (172,48,-23) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r110 := e (173,49,-23) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r108 r109 r2 r3 (by decide +kernel)
  have r111 := s (172,47,-23) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r112 := e (173,48,-23) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r109 r111 r2 r3 (by decide +kernel)
  have r113 := e (174,49,-23) (344,96,-46) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r110 r112 r109 r109 (by decide +kernel)
  have r114 := e (-168,-45,23) (345,96,-46) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r102 r107 r2 r113 (by decide +kernel)
  have r115 := s (345,90,-46) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r116 := s (345,89,-46) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r117 := e (346,90,-46) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r115 r116 r2 r3 (by decide +kernel)
  have r118 := s (345,88,-46) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r119 := e (346,89,-46) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r116 r118 r2 r3 (by decide +kernel)
  have r120 := e (347,90,-46) (690,178,-92) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r117 r119 r116 r116 (by decide +kernel)
  have r121 := s (346,88,-46) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r122 := e (347,89,-46) (346,89,-46) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r119 r121 r118 r3 (by decide +kernel)
  have r123 := s (-344,-88,46) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r124 := s (-344,-89,46) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r125 := e (-343,-88,46) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r123 r124 r2 r3 (by decide +kernel)
  have r126 := s (-344,-90,46) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r127 := e (-343,-89,46) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r124 r126 r2 r3 (by decide +kernel)
  have r128 := e (-342,-88,46) (-688,-178,92) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r125 r127 r124 r124 (by decide +kernel)
  have r129 := e (348,90,-46) (-686,-177,92) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r120 r122 r128 r43 (by decide +kernel)
  have r130 := s (-515,-140,69) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r131 := s (-515,-141,69) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r132 := e (-514,-140,69) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r130 r131 r2 r3 (by decide +kernel)
  have r133 := s (-515,-142,69) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r134 := e (-514,-141,69) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r131 r133 r2 r3 (by decide +kernel)
  have r135 := e (-513,-140,69) (-1030,-282,138) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r132 r134 r131 r131 (by decide +kernel)
  have r136 := s (-515,-143,69) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r137 := e (-514,-142,69) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r133 r136 r2 r3 (by decide +kernel)
  have r138 := e (-513,-141,69) (-1030,-284,138) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r134 r137 r133 r133 (by decide +kernel)
  have r139 := s (516,142,-69) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r140 := s (516,141,-69) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r141 := e (517,142,-69) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r139 r140 r2 r3 (by decide +kernel)
  have r142 := s (517,141,-69) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r143 := e (518,142,-69) (517,142,-69) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r141 r142 r140 r3 (by decide +kernel)
  have r144 := s (516,144,-69) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r145 := s (516,143,-69) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r146 := e (517,144,-69) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r144 r145 r2 r3 (by decide +kernel)
  have r147 := e (517,143,-69) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r145 r139 r2 r3 (by decide +kernel)
  have r148 := e (518,144,-69) (1032,286,-138) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r146 r147 r145 r145 (by decide +kernel)
  have r149 := e (-512,-140,69) (1549,428,-207) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r135 r138 r143 r148 (by decide +kernel)
  have r150 := e (-167,-44,23) (863,251,-115) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r104 r114 r129 r149 (by decide +kernel)
  have r151 := s (22,10,-3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r152 := s (22,9,-3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r153 := e (23,10,-3) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r151 r152 r2 r3 (by decide +kernel)
  have r154 := s (23,9,-3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r155 := e (24,10,-3) (23,10,-3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r153 r154 r152 r3 (by decide +kernel)
  have r156 := s (23,8,-3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r157 := e (24,9,-3) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r154 r156 r2 r3 (by decide +kernel)
  have r158 := e (25,10,-3) (25,10,-3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r155 r157 r65 r154 (by decide +kernel)
  have r159 := e (-1,0,1) (888,261,-118) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r61 r84 r150 r158 (by decide +kernel)
  exact stop (0,0,1) r159 (by decide +kernel) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)

set_option maxHeartbeats 6400000 in
private theorem chart138 (K D T : ℤ)
    (_b0 : 0 < K) (_b1 : 0 ≤ D) (_b2 : 2*D < K) (_b3 : T ≤ 7*K+5*D) (_b4 : 46*T < 345*K+88*D) (_b5 : 345*K+87*D ≤ 46*T) (_b6 : 515*K+143*D < 69*T) (_b7 : 69*T < 516*K+140*D) (_b8 : 22*K+8*D ≤ 3*T)
    (F : ℤ → ℤ)
    (init : ∀ i : ℤ, 1 ≤ i → i ≤ K+D → F i = i)
    (step : ∀ i : ℤ, K+D < i → F (i-K) < i ∧ F (i-(K+D)) < i ∧
      F i = F (i-F (i-K)) + F (i-F (i-(K+D)))) : False := by
  obtain ⟨s,e,stop⟩ := machine K D T F init step
  have r0 := s (-7,0,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r1 := s (-7,-1,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r2 := s (1,0,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r3 := s (1,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r4 := e (-6,0,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r0 r1 r2 r3 (by decide +kernel)
  have r5 := s (-7,-2,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r6 := e (-6,-1,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r1 r5 r2 r3 (by decide +kernel)
  have r7 := e (-5,0,1) (-14,-2,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r4 r6 r1 r1 (by decide +kernel)
  have r8 := s (-7,-3,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r9 := e (-6,-2,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r5 r8 r2 r3 (by decide +kernel)
  have r10 := e (-5,-1,1) (-14,-4,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r6 r9 r5 r5 (by decide +kernel)
  have r11 := s (8,2,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r12 := s (8,1,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r13 := e (9,2,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r11 r12 r2 r3 (by decide +kernel)
  have r14 := s (8,0,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r15 := e (9,1,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r12 r14 r2 r3 (by decide +kernel)
  have r16 := e (10,2,-1) (16,2,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r13 r15 r12 r12 (by decide +kernel)
  have r17 := s (8,4,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r18 := s (8,3,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r19 := e (9,4,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r17 r18 r2 r3 (by decide +kernel)
  have r20 := e (9,3,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r18 r11 r2 r3 (by decide +kernel)
  have r21 := e (10,4,-1) (16,6,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r19 r20 r18 r18 (by decide +kernel)
  have r22 := e (-4,0,1) (32,8,-4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r7 r10 r16 r21 (by decide +kernel)
  have r23 := s (-7,-4,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r24 := e (-6,-3,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r8 r23 r2 r3 (by decide +kernel)
  have r25 := e (-5,-2,1) (-14,-6,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r9 r24 r8 r8 (by decide +kernel)
  have r26 := e (10,3,-1) (16,4,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r20 r13 r11 r11 (by decide +kernel)
  have r27 := s (8,5,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r28 := e (9,5,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r27 r17 r2 r3 (by decide +kernel)
  have r29 := e (10,5,-1) (16,8,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r28 r19 r17 r17 (by decide +kernel)
  have r30 := e (-4,-1,1) (32,12,-4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r10 r25 r26 r29 (by decide +kernel)
  have r31 := s (-37,-8,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r32 := s (-37,-9,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r33 := e (-36,-8,5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r31 r32 r2 r3 (by decide +kernel)
  have r34 := s (-37,-10,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r35 := e (-36,-9,5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r32 r34 r2 r3 (by decide +kernel)
  have r36 := e (-35,-8,5) (-74,-18,10) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r33 r35 r32 r32 (by decide +kernel)
  have r37 := s (-36,-12,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r38 := s (-36,-13,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r39 := e (-35,-12,5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r37 r38 r2 r3 (by decide +kernel)
  have r40 := e (-3,0,1) (-72,-17,10) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r22 r30 r36 r39 (by decide +kernel)
  have r41 := s (-6,-4,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r42 := e (-5,-3,1) (-6,-3,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r24 r41 r23 r3 (by decide +kernel)
  have r43 := e (2,1,0) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r3 r2 r2 r3 (by decide +kernel)
  have r44 := e (-4,-2,1) (18,7,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r25 r42 r21 r43 (by decide +kernel)
  have r45 := s (-36,-14,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r46 := e (-35,-13,5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r38 r45 r2 r3 (by decide +kernel)
  have r47 := s (-21,-8,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r48 := e (-3,-1,1) (-19,-7,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r30 r44 r46 r47 (by decide +kernel)
  have r49 := s (68,17,-9) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r50 := s (68,16,-9) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r51 := e (69,17,-9) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r49 r50 r2 r3 (by decide +kernel)
  have r52 := s (68,15,-9) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r53 := e (69,16,-9) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r50 r52 r2 r3 (by decide +kernel)
  have r54 := e (70,17,-9) (136,32,-18) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r51 r53 r50 r50 (by decide +kernel)
  have r55 := s (15,7,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r56 := s (15,6,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r57 := e (16,7,-2) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r55 r56 r2 r3 (by decide +kernel)
  have r58 := s (15,5,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r59 := e (16,6,-2) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r56 r58 r2 r3 (by decide +kernel)
  have r60 := e (17,7,-2) (30,12,-4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r57 r59 r56 r56 (by decide +kernel)
  have r61 := e (-2,0,1) (166,44,-22) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r40 r48 r54 r60 (by decide +kernel)
  have r62 := s (-6,-5,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r63 := e (-5,-4,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r41 r62 r2 r3 (by decide +kernel)
  have r64 := s (1,-1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r65 := e (2,0,0) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r2 r64 r2 r3 (by decide +kernel)
  have r66 := e (-4,-3,1) (-4,-3,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r42 r63 r65 r41 (by decide +kernel)
  have r67 := s (-21,-9,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r68 := e (-3,-2,1) (-20,-8,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r44 r66 r67 r3 (by decide +kernel)
  have r69 := s (15,4,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r70 := e (16,5,-2) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r58 r69 r2 r3 (by decide +kernel)
  have r71 := e (17,6,-2) (30,10,-4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r59 r70 r58 r58 (by decide +kernel)
  have r72 := s (-14,-5,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r73 := s (-14,-6,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r74 := e (-13,-5,2) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r72 r73 r2 r3 (by decide +kernel)
  have r75 := s (-14,-7,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r76 := e (-13,-6,2) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r73 r75 r2 r3 (by decide +kernel)
  have r77 := e (-12,-5,2) (-28,-12,4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r74 r76 r73 r73 (by decide +kernel)
  have r78 := s (-14,-3,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r79 := s (-14,-4,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r80 := e (-13,-3,2) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r78 r79 r2 r3 (by decide +kernel)
  have r81 := e (-13,-4,2) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r79 r72 r2 r3 (by decide +kernel)
  have r82 := e (-12,-3,2) (-28,-8,4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r80 r81 r79 r79 (by decide +kernel)
  have r83 := e (18,7,-2) (-56,-20,8) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r60 r71 r77 r82 (by decide +kernel)
  have r84 := e (-2,-1,1) (-26,-10,4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r48 r68 r71 r83 (by decide +kernel)
  have r85 := s (-172,-44,23) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r86 := s (-172,-45,23) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r87 := e (-171,-44,23) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r85 r86 r2 r3 (by decide +kernel)
  have r88 := s (-172,-46,23) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r89 := e (-171,-45,23) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r86 r88 r2 r3 (by decide +kernel)
  have r90 := e (-170,-44,23) (-344,-90,46) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r87 r89 r86 r86 (by decide +kernel)
  have r91 := s (-171,-46,23) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r92 := e (-170,-45,23) (-171,-45,23) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r89 r91 r88 r3 (by decide +kernel)
  have r93 := s (173,46,-23) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r94 := s (173,45,-23) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r95 := e (174,46,-23) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r93 r94 r2 r3 (by decide +kernel)
  have r96 := s (173,44,-23) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r97 := e (174,45,-23) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r94 r96 r2 r3 (by decide +kernel)
  have r98 := e (175,46,-23) (346,90,-46) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r95 r97 r94 r94 (by decide +kernel)
  have r99 := e (-169,-44,23) (348,91,-46) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r90 r92 r98 r43 (by decide +kernel)
  have r100 := s (-171,-47,23) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r101 := e (-170,-46,23) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r91 r100 r2 r3 (by decide +kernel)
  have r102 := e (-169,-45,23) (-169,-45,23) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r92 r101 r65 r91 (by decide +kernel)
  have r103 := s (-516,-135,69) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r104 := e (-168,-44,23) (-515,-134,69) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r99 r102 r103 r3 (by decide +kernel)
  have r105 := s (-171,-48,23) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r106 := e (-170,-47,23) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r100 r105 r2 r3 (by decide +kernel)
  have r107 := e (-169,-46,23) (-342,-94,46) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r101 r106 r100 r100 (by decide +kernel)
  have r108 := s (172,49,-23) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r109 := s (172,48,-23) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r110 := e (173,49,-23) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r108 r109 r2 r3 (by decide +kernel)
  have r111 := s (172,47,-23) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r112 := e (173,48,-23) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r109 r111 r2 r3 (by decide +kernel)
  have r113 := e (174,49,-23) (344,96,-46) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r110 r112 r109 r109 (by decide +kernel)
  have r114 := e (-168,-45,23) (345,96,-46) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r102 r107 r2 r113 (by decide +kernel)
  have r115 := s (345,90,-46) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r116 := s (345,89,-46) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r117 := e (346,90,-46) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r115 r116 r2 r3 (by decide +kernel)
  have r118 := s (345,88,-46) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r119 := e (346,89,-46) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r116 r118 r2 r3 (by decide +kernel)
  have r120 := e (347,90,-46) (690,178,-92) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r117 r119 r116 r116 (by decide +kernel)
  have r121 := s (346,88,-46) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r122 := e (347,89,-46) (346,89,-46) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r119 r121 r118 r3 (by decide +kernel)
  have r123 := s (-344,-88,46) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r124 := s (-344,-89,46) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r125 := e (-343,-88,46) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r123 r124 r2 r3 (by decide +kernel)
  have r126 := s (-344,-90,46) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r127 := e (-343,-89,46) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r124 r126 r2 r3 (by decide +kernel)
  have r128 := e (-342,-88,46) (-688,-178,92) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r125 r127 r124 r124 (by decide +kernel)
  have r129 := e (348,90,-46) (-686,-177,92) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r120 r122 r128 r43 (by decide +kernel)
  have r130 := s (-515,-140,69) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r131 := s (-515,-141,69) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r132 := e (-514,-140,69) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r130 r131 r2 r3 (by decide +kernel)
  have r133 := s (-515,-142,69) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r134 := e (-514,-141,69) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r131 r133 r2 r3 (by decide +kernel)
  have r135 := e (-513,-140,69) (-1030,-282,138) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r132 r134 r131 r131 (by decide +kernel)
  have r136 := s (-515,-143,69) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r137 := e (-514,-142,69) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r133 r136 r2 r3 (by decide +kernel)
  have r138 := e (-513,-141,69) (-1030,-284,138) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r134 r137 r133 r133 (by decide +kernel)
  have r139 := s (516,142,-69) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r140 := s (516,141,-69) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r141 := e (517,142,-69) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r139 r140 r2 r3 (by decide +kernel)
  have r142 := s (516,140,-69) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r143 := e (517,141,-69) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r140 r142 r2 r3 (by decide +kernel)
  have r144 := e (518,142,-69) (1032,282,-138) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r141 r143 r140 r140 (by decide +kernel)
  have r145 := s (516,144,-69) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r146 := s (516,143,-69) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r147 := e (517,144,-69) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r145 r146 r2 r3 (by decide +kernel)
  have r148 := e (517,143,-69) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r146 r139 r2 r3 (by decide +kernel)
  have r149 := e (518,144,-69) (1032,286,-138) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r147 r148 r146 r146 (by decide +kernel)
  have r150 := e (-512,-140,69) (2064,568,-276) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r135 r138 r144 r149 (by decide +kernel)
  have r151 := e (-167,-44,23) (1378,391,-184) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r104 r114 r129 r150 (by decide +kernel)
  have r152 := s (22,10,-3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r153 := s (22,9,-3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r154 := e (23,10,-3) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r152 r153 r2 r3 (by decide +kernel)
  have r155 := s (23,9,-3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r156 := e (24,10,-3) (23,10,-3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r154 r155 r153 r3 (by decide +kernel)
  have r157 := s (23,8,-3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r158 := e (24,9,-3) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r155 r157 r2 r3 (by decide +kernel)
  have r159 := e (25,10,-3) (25,10,-3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r156 r158 r65 r155 (by decide +kernel)
  have r160 := e (-1,0,1) (1403,401,-187) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r61 r84 r151 r159 (by decide +kernel)
  exact stop (0,0,1) r160 (by decide +kernel) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)

set_option maxHeartbeats 6400000 in
private theorem chart50 (K D T : ℤ)
    (_b0 : 0 < K) (_b1 : 0 ≤ D) (_b2 : 2*D < K) (_b3 : 6*K+2*D < T) (_b4 : 2*T < 13*K) (_b5 : 3*T ≤ 17*K+11*D)
    (F : ℤ → ℤ)
    (init : ∀ i : ℤ, 1 ≤ i → i ≤ K+D → F i = i)
    (step : ∀ i : ℤ, K+D < i → F (i-K) < i ∧ F (i-(K+D)) < i ∧
      F i = F (i-F (i-K)) + F (i-F (i-(K+D)))) : False := by
  obtain ⟨s,e,stop⟩ := machine K D T F init step
  have r0 := s (-6,0,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r1 := s (-6,-1,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r2 := s (1,0,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r3 := s (1,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r4 := e (-5,0,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r0 r1 r2 r3 (by decide +kernel)
  have r5 := s (-6,-2,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r6 := e (-5,-1,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r1 r5 r2 r3 (by decide +kernel)
  have r7 := e (-4,0,1) (-12,-2,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r4 r6 r1 r1 (by decide +kernel)
  have r8 := s (-5,-2,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r9 := e (-4,-1,1) (-5,-1,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r6 r8 r5 r3 (by decide +kernel)
  have r10 := s (7,2,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r11 := s (7,1,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r12 := e (8,2,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r10 r11 r2 r3 (by decide +kernel)
  have r13 := s (7,0,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r14 := e (8,1,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r11 r13 r2 r3 (by decide +kernel)
  have r15 := e (9,2,-1) (14,2,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r12 r14 r11 r11 (by decide +kernel)
  have r16 := e (2,1,0) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r3 r2 r2 r3 (by decide +kernel)
  have r17 := e (-3,0,1) (16,3,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r7 r9 r15 r16 (by decide +kernel)
  have r18 := s (-5,-3,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r19 := e (-4,-2,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r8 r18 r2 r3 (by decide +kernel)
  have r20 := s (1,-1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r21 := e (2,0,0) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r2 r20 r2 r3 (by decide +kernel)
  have r22 := e (-3,-1,1) (-3,-1,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r9 r19 r21 r8 (by decide +kernel)
  have r23 := s (-18,-3,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r24 := e (-2,0,1) (-17,-2,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r17 r22 r23 r3 (by decide +kernel)
  have r25 := s (-5,-4,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r26 := e (-4,-3,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r18 r25 r2 r3 (by decide +kernel)
  have r27 := e (-3,-2,1) (-10,-6,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r19 r26 r18 r18 (by decide +kernel)
  have r28 := s (6,5,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r29 := s (6,4,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r30 := e (7,5,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r28 r29 r2 r3 (by decide +kernel)
  have r31 := s (6,3,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r32 := e (7,4,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r29 r31 r2 r3 (by decide +kernel)
  have r33 := e (8,5,-1) (12,8,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r30 r32 r29 r29 (by decide +kernel)
  have r34 := e (-2,-1,1) (13,8,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r22 r27 r2 r33 (by decide +kernel)
  have r35 := s (13,2,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r36 := s (13,1,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r37 := e (14,2,-2) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r35 r36 r2 r3 (by decide +kernel)
  have r38 := s (13,0,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r39 := e (14,1,-2) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r36 r38 r2 r3 (by decide +kernel)
  have r40 := e (15,2,-2) (26,2,-4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r37 r39 r36 r36 (by decide +kernel)
  have r41 := s (14,0,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r42 := e (15,1,-2) (14,1,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r39 r41 r38 r3 (by decide +kernel)
  have r43 := s (-12,0,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r44 := s (-12,-1,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r45 := e (-11,0,2) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r43 r44 r2 r3 (by decide +kernel)
  have r46 := s (-12,-2,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r47 := e (-11,-1,2) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r44 r46 r2 r3 (by decide +kernel)
  have r48 := e (-10,0,2) (-24,-2,4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r45 r47 r44 r44 (by decide +kernel)
  have r49 := e (16,2,-2) (-22,-1,4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r40 r42 r48 r16 (by decide +kernel)
  have r50 := s (-17,-8,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r51 := s (-17,-9,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r52 := e (-16,-8,3) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r50 r51 r2 r3 (by decide +kernel)
  have r53 := s (-17,-10,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r54 := e (-16,-9,3) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r51 r53 r2 r3 (by decide +kernel)
  have r55 := e (-15,-8,3) (-34,-18,6) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r52 r54 r51 r51 (by decide +kernel)
  have r56 := s (-16,-10,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r57 := e (-15,-9,3) (-16,-9,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r54 r56 r53 r3 (by decide +kernel)
  have r58 := s (18,10,-3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r59 := s (18,9,-3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r60 := e (19,10,-3) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r58 r59 r2 r3 (by decide +kernel)
  have r61 := s (18,8,-3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r62 := e (19,9,-3) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r59 r61 r2 r3 (by decide +kernel)
  have r63 := e (20,10,-3) (36,18,-6) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r60 r62 r59 r59 (by decide +kernel)
  have r64 := e (-14,-8,3) (38,19,-6) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r55 r57 r63 r16 (by decide +kernel)
  have r65 := e (-1,0,1) (16,18,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r24 r34 r49 r64 (by decide +kernel)
  exact stop (0,0,1) r65 (by decide +kernel) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)

set_option maxHeartbeats 6400000 in
private theorem chart51 (K D T : ℤ)
    (_b0 : 0 < K) (_b1 : 0 ≤ D) (_b2 : 2*D < K) (_b3 : 2*T < 13*K+D) (_b4 : 13*K ≤ 2*T) (_b5 : 17*K+10*D < 3*T) (_b6 : 3*T ≤ 17*K+11*D) (_b7 : 3*T ≤ 18*K+7*D)
    (F : ℤ → ℤ)
    (init : ∀ i : ℤ, 1 ≤ i → i ≤ K+D → F i = i)
    (step : ∀ i : ℤ, K+D < i → F (i-K) < i ∧ F (i-(K+D)) < i ∧
      F i = F (i-F (i-K)) + F (i-F (i-(K+D)))) : False := by
  obtain ⟨s,e,stop⟩ := machine K D T F init step
  have r0 := s (-6,0,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega)
  have r1 := s (-6,-1,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega)
  have r2 := s (1,0,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega)
  have r3 := s (1,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega)
  have r4 := e (-5,0,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega) r0 r1 r2 r3 (by decide +kernel)
  have r5 := s (-6,-2,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega)
  have r6 := e (-5,-1,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega) r1 r5 r2 r3 (by decide +kernel)
  have r7 := e (-4,0,1) (-12,-2,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega) r4 r6 r1 r1 (by decide +kernel)
  have r8 := s (-5,-2,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega)
  have r9 := e (-4,-1,1) (-5,-1,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega) r6 r8 r5 r3 (by decide +kernel)
  have r10 := s (7,2,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega)
  have r11 := s (7,1,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega)
  have r12 := e (8,2,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega) r10 r11 r2 r3 (by decide +kernel)
  have r13 := s (7,0,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega)
  have r14 := e (8,1,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega) r11 r13 r2 r3 (by decide +kernel)
  have r15 := e (9,2,-1) (14,2,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega) r12 r14 r11 r11 (by decide +kernel)
  have r16 := e (2,1,0) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega) r3 r2 r2 r3 (by decide +kernel)
  have r17 := e (-3,0,1) (16,3,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega) r7 r9 r15 r16 (by decide +kernel)
  have r18 := s (-5,-3,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega)
  have r19 := e (-4,-2,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega) r8 r18 r2 r3 (by decide +kernel)
  have r20 := s (1,-1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega)
  have r21 := e (2,0,0) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega) r2 r20 r2 r3 (by decide +kernel)
  have r22 := e (-3,-1,1) (-3,-1,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega) r9 r19 r21 r8 (by decide +kernel)
  have r23 := s (-18,-3,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega)
  have r24 := e (-2,0,1) (-17,-2,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega) r17 r22 r23 r3 (by decide +kernel)
  have r25 := s (-5,-4,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega)
  have r26 := e (-4,-3,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega) r18 r25 r2 r3 (by decide +kernel)
  have r27 := e (-3,-2,1) (-10,-6,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega) r19 r26 r18 r18 (by decide +kernel)
  have r28 := s (6,5,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega)
  have r29 := s (6,4,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega)
  have r30 := e (7,5,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega) r28 r29 r2 r3 (by decide +kernel)
  have r31 := s (6,3,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega)
  have r32 := e (7,4,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega) r29 r31 r2 r3 (by decide +kernel)
  have r33 := e (8,5,-1) (12,8,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega) r30 r32 r29 r29 (by decide +kernel)
  have r34 := e (-2,-1,1) (13,8,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega) r22 r27 r2 r33 (by decide +kernel)
  have r35 := s (13,2,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega)
  have r36 := s (13,1,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega)
  have r37 := e (14,2,-2) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega) r35 r36 r2 r3 (by decide +kernel)
  have r38 := s (14,1,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega)
  have r39 := e (15,2,-2) (14,2,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega) r37 r38 r36 r3 (by decide +kernel)
  have r40 := s (14,0,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega)
  have r41 := e (15,1,-2) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega) r38 r40 r2 r3 (by decide +kernel)
  have r42 := e (16,2,-2) (16,2,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega) r39 r41 r21 r38 (by decide +kernel)
  have r43 := s (-17,-8,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega)
  have r44 := s (-17,-9,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega)
  have r45 := e (-16,-8,3) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega) r43 r44 r2 r3 (by decide +kernel)
  have r46 := s (-17,-10,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega)
  have r47 := e (-16,-9,3) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega) r44 r46 r2 r3 (by decide +kernel)
  have r48 := e (-15,-8,3) (-34,-18,6) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega) r45 r47 r44 r44 (by decide +kernel)
  have r49 := s (-16,-10,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega)
  have r50 := e (-15,-9,3) (-16,-9,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega) r47 r49 r46 r3 (by decide +kernel)
  have r51 := s (18,10,-3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega)
  have r52 := s (18,9,-3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega)
  have r53 := e (19,10,-3) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega) r51 r52 r2 r3 (by decide +kernel)
  have r54 := s (18,8,-3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega)
  have r55 := e (19,9,-3) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega) r52 r54 r2 r3 (by decide +kernel)
  have r56 := e (20,10,-3) (36,18,-6) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega) r53 r55 r52 r52 (by decide +kernel)
  have r57 := e (-14,-8,3) (38,19,-6) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega) r48 r50 r56 r16 (by decide +kernel)
  have r58 := e (-1,0,1) (54,21,-8) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega) r24 r34 r42 r57 (by decide +kernel)
  exact stop (0,0,1) r58 (by decide +kernel) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega)

set_option maxHeartbeats 6400000 in
private theorem chart53 (K D T : ℤ)
    (_b0 : 0 < K) (_b1 : 0 ≤ D) (_b2 : 2*D < K) (_b3 : 6*K+2*D < T) (_b4 : 2*T < 13*K+D) (_b5 : 3*T ≤ 17*K+10*D)
    (F : ℤ → ℤ)
    (init : ∀ i : ℤ, 1 ≤ i → i ≤ K+D → F i = i)
    (step : ∀ i : ℤ, K+D < i → F (i-K) < i ∧ F (i-(K+D)) < i ∧
      F i = F (i-F (i-K)) + F (i-F (i-(K+D)))) : False := by
  obtain ⟨s,e,stop⟩ := machine K D T F init step
  have r0 := s (-6,0,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r1 := s (-6,-1,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r2 := s (1,0,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r3 := s (1,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r4 := e (-5,0,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r0 r1 r2 r3 (by decide +kernel)
  have r5 := s (-6,-2,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r6 := e (-5,-1,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r1 r5 r2 r3 (by decide +kernel)
  have r7 := e (-4,0,1) (-12,-2,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r4 r6 r1 r1 (by decide +kernel)
  have r8 := s (-5,-2,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r9 := e (-4,-1,1) (-5,-1,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r6 r8 r5 r3 (by decide +kernel)
  have r10 := s (7,2,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r11 := s (7,1,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r12 := e (8,2,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r10 r11 r2 r3 (by decide +kernel)
  have r13 := s (7,0,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r14 := e (8,1,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r11 r13 r2 r3 (by decide +kernel)
  have r15 := e (9,2,-1) (14,2,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r12 r14 r11 r11 (by decide +kernel)
  have r16 := e (2,1,0) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r3 r2 r2 r3 (by decide +kernel)
  have r17 := e (-3,0,1) (16,3,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r7 r9 r15 r16 (by decide +kernel)
  have r18 := s (-5,-3,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r19 := e (-4,-2,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r8 r18 r2 r3 (by decide +kernel)
  have r20 := s (1,-1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r21 := e (2,0,0) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r2 r20 r2 r3 (by decide +kernel)
  have r22 := e (-3,-1,1) (-3,-1,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r9 r19 r21 r8 (by decide +kernel)
  have r23 := s (-18,-3,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r24 := e (-2,0,1) (-17,-2,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r17 r22 r23 r3 (by decide +kernel)
  have r25 := s (-5,-4,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r26 := e (-4,-3,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r18 r25 r2 r3 (by decide +kernel)
  have r27 := e (-3,-2,1) (-10,-6,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r19 r26 r18 r18 (by decide +kernel)
  have r28 := s (6,5,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r29 := s (6,4,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r30 := e (7,5,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r28 r29 r2 r3 (by decide +kernel)
  have r31 := s (6,3,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r32 := e (7,4,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r29 r31 r2 r3 (by decide +kernel)
  have r33 := e (8,5,-1) (12,8,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r30 r32 r29 r29 (by decide +kernel)
  have r34 := e (-2,-1,1) (13,8,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r22 r27 r2 r33 (by decide +kernel)
  have r35 := s (13,2,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r36 := s (13,1,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r37 := e (14,2,-2) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r35 r36 r2 r3 (by decide +kernel)
  have r38 := s (14,1,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r39 := e (15,2,-2) (14,2,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r37 r38 r36 r3 (by decide +kernel)
  have r40 := s (14,0,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r41 := e (15,1,-2) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r38 r40 r2 r3 (by decide +kernel)
  have r42 := e (16,2,-2) (16,2,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r39 r41 r21 r38 (by decide +kernel)
  have r43 := s (-17,-8,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r44 := s (-17,-9,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r45 := e (-16,-8,3) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r43 r44 r2 r3 (by decide +kernel)
  have r46 := s (-16,-9,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r47 := e (-15,-8,3) (-16,-8,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r45 r46 r44 r3 (by decide +kernel)
  have r48 := s (-16,-10,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r49 := e (-15,-9,3) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r46 r48 r2 r3 (by decide +kernel)
  have r50 := e (-14,-8,3) (-14,-8,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r47 r49 r21 r46 (by decide +kernel)
  have r51 := e (-1,0,1) (2,-6,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r24 r34 r42 r50 (by decide +kernel)
  exact stop (0,0,1) r51 (by decide +kernel) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)

set_option maxHeartbeats 6400000 in
private theorem chart56 (K D T : ℤ)
    (_b0 : 0 < K) (_b1 : 0 ≤ D) (_b2 : 2*D < K) (_b3 : 55*K+27*D < 7*T) (_b4 : 2*T ≤ 15*K+10*D) (_b5 : 2*T < 16*K+7*D) (_b6 : 38*K+23*D ≤ 5*T)
    (F : ℤ → ℤ)
    (init : ∀ i : ℤ, 1 ≤ i → i ≤ K+D → F i = i)
    (step : ∀ i : ℤ, K+D < i → F (i-K) < i ∧ F (i-(K+D)) < i ∧
      F i = F (i-F (i-K)) + F (i-F (i-(K+D)))) : False := by
  obtain ⟨s,e,stop⟩ := machine K D T F init step
  have r0 := s (-8,0,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r1 := s (-8,-1,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r2 := s (1,0,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r3 := s (1,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r4 := e (-7,0,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r0 r1 r2 r3 (by decide +kernel)
  have r5 := s (-8,-2,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r6 := e (-7,-1,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r1 r5 r2 r3 (by decide +kernel)
  have r7 := e (-6,0,1) (-16,-2,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r4 r6 r1 r1 (by decide +kernel)
  have r8 := s (-8,-3,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r9 := e (-7,-2,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r5 r8 r2 r3 (by decide +kernel)
  have r10 := e (-6,-1,1) (-16,-4,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r6 r9 r5 r5 (by decide +kernel)
  have r11 := s (9,2,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r12 := s (9,1,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r13 := e (10,2,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r11 r12 r2 r3 (by decide +kernel)
  have r14 := s (10,1,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r15 := e (11,2,-1) (10,2,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r13 r14 r12 r3 (by decide +kernel)
  have r16 := s (9,4,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r17 := s (9,3,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r18 := e (10,4,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r16 r17 r2 r3 (by decide +kernel)
  have r19 := e (10,3,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r17 r11 r2 r3 (by decide +kernel)
  have r20 := e (11,4,-1) (18,6,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r18 r19 r17 r17 (by decide +kernel)
  have r21 := e (-5,0,1) (28,8,-3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r7 r10 r15 r20 (by decide +kernel)
  have r22 := s (-7,-3,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r23 := e (-6,-2,1) (-7,-2,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r9 r22 r8 r3 (by decide +kernel)
  have r24 := e (11,3,-1) (18,4,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r19 r13 r11 r11 (by decide +kernel)
  have r25 := e (2,1,0) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r3 r2 r2 r3 (by decide +kernel)
  have r26 := e (-5,-1,1) (20,5,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r10 r23 r24 r25 (by decide +kernel)
  have r27 := s (-33,-8,4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r28 := s (-33,-9,4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r29 := e (-32,-8,4) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r27 r28 r2 r3 (by decide +kernel)
  have r30 := s (-25,-5,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r31 := s (-25,-6,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r32 := e (-24,-5,3) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r30 r31 r2 r3 (by decide +kernel)
  have r33 := e (-4,0,1) (4,2,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r21 r26 r29 r32 (by decide +kernel)
  have r34 := s (-7,-4,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r35 := e (-6,-3,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r22 r34 r2 r3 (by decide +kernel)
  have r36 := s (1,-1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r37 := e (2,0,0) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r2 r36 r2 r3 (by decide +kernel)
  have r38 := e (-5,-2,1) (-5,-2,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r23 r35 r37 r22 (by decide +kernel)
  have r39 := s (-25,-7,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r40 := e (-24,-6,3) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r31 r39 r2 r3 (by decide +kernel)
  have r41 := e (-4,-1,1) (3,2,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r26 r38 r40 r3 (by decide +kernel)
  have r42 := e (-3,0,1) (-5,-1,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r33 r41 r9 r23 (by decide +kernel)
  have r43 := s (-7,-5,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r44 := e (-6,-4,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r34 r43 r2 r3 (by decide +kernel)
  have r45 := e (-5,-3,1) (-14,-8,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r35 r44 r34 r34 (by decide +kernel)
  have r46 := s (8,6,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r47 := s (8,5,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r48 := e (9,6,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r46 r47 r2 r3 (by decide +kernel)
  have r49 := s (8,4,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r50 := e (9,5,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r47 r49 r2 r3 (by decide +kernel)
  have r51 := e (10,6,-1) (16,10,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r48 r50 r47 r47 (by decide +kernel)
  have r52 := e (-4,-2,1) (17,10,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r38 r45 r2 r51 (by decide +kernel)
  have r53 := s (-23,-11,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r54 := s (-23,-12,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r55 := e (-22,-11,3) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r53 r54 r2 r3 (by decide +kernel)
  have r56 := s (-23,-13,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r57 := e (-22,-12,3) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r54 r56 r2 r3 (by decide +kernel)
  have r58 := e (-21,-11,3) (-46,-24,6) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r55 r57 r54 r54 (by decide +kernel)
  have r59 := s (-22,-13,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r60 := e (-21,-12,3) (-22,-12,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r57 r59 r56 r3 (by decide +kernel)
  have r61 := s (24,13,-3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r62 := s (24,12,-3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r63 := e (25,13,-3) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r61 r62 r2 r3 (by decide +kernel)
  have r64 := s (24,11,-3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r65 := e (25,12,-3) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r62 r64 r2 r3 (by decide +kernel)
  have r66 := e (26,13,-3) (48,24,-6) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r63 r65 r62 r62 (by decide +kernel)
  have r67 := e (-20,-11,3) (50,25,-6) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r58 r60 r66 r25 (by decide +kernel)
  have r68 := e (-3,-1,1) (52,26,-6) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r41 r52 r35 r67 (by decide +kernel)
  have r69 := e (3,1,0) (2,0,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r25 r37 r2 r2 (by decide +kernel)
  have r70 := s (-55,-26,7) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r71 := s (-55,-27,7) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r72 := e (-54,-26,7) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r70 r71 r2 r3 (by decide +kernel)
  have r73 := e (-2,0,1) (4,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r42 r68 r69 r72 (by decide +kernel)
  have r74 := s (-7,-6,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r75 := e (-6,-5,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r43 r74 r2 r3 (by decide +kernel)
  have r76 := e (-5,-4,1) (-14,-10,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r44 r75 r43 r43 (by decide +kernel)
  have r77 := e (10,5,-1) (9,5,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r50 r16 r49 r3 (by decide +kernel)
  have r78 := s (8,7,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r79 := e (9,7,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r78 r46 r2 r3 (by decide +kernel)
  have r80 := e (10,7,-1) (16,12,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r79 r48 r46 r46 (by decide +kernel)
  have r81 := e (-4,-3,1) (25,17,-3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r45 r76 r77 r80 (by decide +kernel)
  have r82 := s (-22,-14,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r83 := e (-21,-13,3) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r59 r82 r2 r3 (by decide +kernel)
  have r84 := e (-20,-12,3) (-20,-12,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r60 r83 r37 r59 (by decide +kernel)
  have r85 := s (-29,-19,4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r86 := s (-29,-20,4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r87 := e (-28,-19,4) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r85 r86 r2 r3 (by decide +kernel)
  have r88 := e (-3,-2,1) (-18,-11,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r52 r81 r84 r87 (by decide +kernel)
  have r89 := s (-54,-27,7) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r90 := s (16,10,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r91 := e (-2,-1,1) (-38,-17,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r68 r88 r89 r90 (by decide +kernel)
  have r92 := s (32,17,-4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r93 := s (32,16,-4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r94 := e (33,17,-4) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r92 r93 r2 r3 (by decide +kernel)
  have r95 := s (32,15,-4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r96 := e (33,16,-4) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r93 r95 r2 r3 (by decide +kernel)
  have r97 := e (34,17,-4) (64,32,-8) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r94 r96 r93 r93 (by decide +kernel)
  have r98 := s (32,14,-4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r99 := e (33,15,-4) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r95 r98 r2 r3 (by decide +kernel)
  have r100 := e (34,16,-4) (64,30,-8) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r96 r99 r95 r95 (by decide +kernel)
  have r101 := s (-31,-15,4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r102 := s (-31,-16,4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r103 := e (-30,-15,4) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r101 r102 r2 r3 (by decide +kernel)
  have r104 := s (-30,-16,4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r105 := e (-29,-15,4) (-30,-15,4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r103 r104 r102 r3 (by decide +kernel)
  have r106 := s (-31,-13,4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r107 := s (-31,-14,4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r108 := e (-30,-13,4) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r106 r107 r2 r3 (by decide +kernel)
  have r109 := e (-30,-14,4) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r107 r101 r2 r3 (by decide +kernel)
  have r110 := e (-29,-13,4) (-62,-28,8) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r108 r109 r107 r107 (by decide +kernel)
  have r111 := e (35,17,-4) (-92,-43,12) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r97 r100 r105 r110 (by decide +kernel)
  have r112 := s (33,14,-4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r113 := e (34,15,-4) (33,15,-4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r99 r112 r98 r3 (by decide +kernel)
  have r114 := e (-29,-14,4) (-62,-30,8) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r109 r103 r101 r101 (by decide +kernel)
  have r115 := e (35,16,-4) (-60,-29,8) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r100 r113 r114 r25 (by decide +kernel)
  have r116 := s (127,60,-16) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r117 := s (127,59,-16) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r118 := e (128,60,-16) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r116 r117 r2 r3 (by decide +kernel)
  have r119 := s (95,46,-12) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r120 := s (95,45,-12) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r121 := e (96,46,-12) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r119 r120 r2 r3 (by decide +kernel)
  have r122 := e (36,17,-4) (4,2,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r111 r115 r118 r121 (by decide +kernel)
  have r123 := s (33,13,-4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r124 := e (34,14,-4) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r112 r123 r2 r3 (by decide +kernel)
  have r125 := e (35,15,-4) (35,15,-4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r113 r124 r37 r112 (by decide +kernel)
  have r126 := s (96,45,-12) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r127 := e (36,16,-4) (97,46,-12) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r115 r125 r126 r3 (by decide +kernel)
  have r128 := s (-63,-29,8) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r129 := s (-63,-30,8) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r130 := e (-62,-29,8) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r128 r129 r2 r3 (by decide +kernel)
  have r131 := s (-62,-30,8) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r132 := e (-61,-29,8) (-62,-29,8) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r130 r131 r129 r3 (by decide +kernel)
  have r133 := s (-62,-31,8) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r134 := e (-61,-30,8) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r131 r133 r2 r3 (by decide +kernel)
  have r135 := e (-60,-29,8) (-60,-29,8) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r132 r134 r37 r131 (by decide +kernel)
  have r136 := e (37,17,-4) (-58,-28,8) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r122 r127 r99 r135 (by decide +kernel)
  have r137 := e (-1,0,1) (-38,-23,6) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r73 r91 r26 r136 (by decide +kernel)
  exact stop (0,0,1) r137 (by decide +kernel) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)

set_option maxHeartbeats 6400000 in
private theorem chart62 (K D T : ℤ)
    (_b0 : 0 < K) (_b1 : 0 ≤ D) (_b2 : 2*D < K) (_b3 : 2*T ≤ 13*K+5*D) (_b4 : 46*K+16*D ≤ 7*T) (_b5 : 7*K+D < T)
    (F : ℤ → ℤ)
    (init : ∀ i : ℤ, 1 ≤ i → i ≤ K+D → F i = i)
    (step : ∀ i : ℤ, K+D < i → F (i-K) < i ∧ F (i-(K+D)) < i ∧
      F i = F (i-F (i-K)) + F (i-F (i-(K+D)))) : False := by
  obtain ⟨s,e,stop⟩ := machine K D T F init step
  have r0 := s (-7,0,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r1 := s (-7,-1,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r2 := s (1,0,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r3 := s (1,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r4 := e (-6,0,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r0 r1 r2 r3 (by decide +kernel)
  have r5 := s (-6,-1,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r6 := e (-5,0,1) (-6,0,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r4 r5 r1 r3 (by decide +kernel)
  have r7 := s (-6,-2,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r8 := e (-5,-1,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r5 r7 r2 r3 (by decide +kernel)
  have r9 := s (1,-1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r10 := e (2,0,0) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r2 r9 r2 r3 (by decide +kernel)
  have r11 := e (-4,0,1) (-4,0,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r6 r8 r10 r5 (by decide +kernel)
  have r12 := s (-6,-3,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r13 := e (-5,-2,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r7 r12 r2 r3 (by decide +kernel)
  have r14 := e (-4,-1,1) (-12,-4,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r8 r13 r7 r7 (by decide +kernel)
  have r15 := s (7,4,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r16 := s (7,3,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r17 := e (8,4,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r15 r16 r2 r3 (by decide +kernel)
  have r18 := s (7,2,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r19 := e (8,3,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r16 r18 r2 r3 (by decide +kernel)
  have r20 := e (9,4,-1) (14,6,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r17 r19 r16 r16 (by decide +kernel)
  have r21 := e (-3,0,1) (15,6,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r11 r14 r2 r20 (by decide +kernel)
  have r22 := s (-5,-3,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r23 := e (-4,-2,1) (-5,-2,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r13 r22 r12 r3 (by decide +kernel)
  have r24 := s (8,2,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r25 := e (9,3,-1) (8,3,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r19 r24 r18 r3 (by decide +kernel)
  have r26 := e (2,1,0) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r3 r2 r2 r3 (by decide +kernel)
  have r27 := e (-3,-1,1) (10,4,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r14 r23 r25 r26 (by decide +kernel)
  have r28 := s (-19,-6,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r29 := s (-19,-7,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r30 := e (-18,-6,3) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r28 r29 r2 r3 (by decide +kernel)
  have r31 := s (-19,-8,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r32 := e (-18,-7,3) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r29 r31 r2 r3 (by decide +kernel)
  have r33 := e (-17,-6,3) (-38,-14,6) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r30 r32 r29 r29 (by decide +kernel)
  have r34 := s (-12,-4,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r35 := e (-2,0,1) (-50,-18,8) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r21 r27 r33 r34 (by decide +kernel)
  have r36 := s (-5,-4,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r37 := e (-4,-3,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r22 r36 r2 r3 (by decide +kernel)
  have r38 := e (-3,-2,1) (-3,-2,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r23 r37 r10 r22 (by decide +kernel)
  have r39 := s (-12,-5,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r40 := e (-2,-1,1) (-11,-4,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r27 r38 r39 r3 (by decide +kernel)
  have r41 := s (46,18,-7) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r42 := s (46,17,-7) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r43 := e (47,18,-7) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r41 r42 r2 r3 (by decide +kernel)
  have r44 := s (47,17,-7) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r45 := e (48,18,-7) (47,18,-7) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r43 r44 r42 r3 (by decide +kernel)
  have r46 := s (47,16,-7) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r47 := e (48,17,-7) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r44 r46 r2 r3 (by decide +kernel)
  have r48 := e (49,18,-7) (49,18,-7) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r45 r47 r10 r44 (by decide +kernel)
  have r49 := e (10,4,-1) (-3,-1,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r20 r25 r23 r26 (by decide +kernel)
  have r50 := e (-1,0,1) (46,17,-6) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r35 r40 r48 r49 (by decide +kernel)
  exact stop (0,0,1) r50 (by decide +kernel) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)

private theorem run0 (K D : ℤ) (ka : 0 < K) (da : 0 ≤ D) (db : 2*D < K)
    (band : 45*D+69 ≤ 4*K)
    (F : ℤ → ℤ)
    (init : ∀ i : ℤ, 1 ≤ i → i ≤ K+D → F i = i)
    (step : ∀ i : ℤ, K+D < i → F (i-K) < i ∧ F (i-(K+D)) < i ∧
      F i = F (i-F (i-K)) + F (i-F (i-(K+D)))) : False := by
  apply chart0 K D ((28*K+15*D+5) / 5) ka da db ?_ ?_ F init step
  all_goals clear * - ka da db band; omega

private theorem run16 (K D : ℤ) (ka : 0 < K) (da : 0 ≤ D) (db : 2*D < K)
    (band : 5 ≤ D ∧ 33*D+52 ≤ 4*K)
    (F : ℤ → ℤ)
    (init : ∀ i : ℤ, 1 ≤ i → i ≤ K+D → F i = i)
    (step : ∀ i : ℤ, K+D < i → F (i-K) < i ∧ F (i-(K+D)) < i ∧
      F i = F (i-F (i-K)) + F (i-F (i-(K+D)))) : False := by
  apply chart16 K D ((28*K+14*D+5) / 5) ka da db ?_ ?_ ?_ F init step
  all_goals clear * - ka da db band; omega

private theorem run41 (K D : ℤ) (ka : 0 < K) (da : 0 ≤ D) (db : 2*D < K)
    (band : 19 ≤ D ∧ 14*K+171 ≤ 125*D ∧ 97*D+161 ≤ 14*K ∧ 9 ≤ D)
    (F : ℤ → ℤ)
    (init : ∀ i : ℤ, 1 ≤ i → i ≤ K+D → F i = i)
    (step : ∀ i : ℤ, K+D < i → F (i-K) < i ∧ F (i-(K+D)) < i ∧
      F i = F (i-F (i-K)) + F (i-F (i-(K+D)))) : False := by
  apply chart41 K D (max ((124*K+41*D+18) / 19) ((58*K+25*D+8) / 9)) ka da db ?_ ?_ ?_ ?_ F init step
  all_goals clear * - ka da db band; omega

private theorem run43 (K D : ℤ) (ka : 0 < K) (da : 0 ≤ D) (db : 2*D < K)
    (band : 25*D+34 ≤ 4*K ∧ 5*D+25 ≤ K ∧ 19 ≤ D ∧ 7*K+86 ≤ 53*D)
    (F : ℤ → ℤ)
    (init : ∀ i : ℤ, 1 ≤ i → i ≤ K+D → F i = i)
    (step : ∀ i : ℤ, K+D < i → F (i-K) < i ∧ F (i-(K+D)) < i ∧
      F i = F (i-F (i-K)) + F (i-F (i-(K+D)))) : False := by
  apply chart43 K D (max ((32*K+15*D+5) / 5) ((124*K+41*D+18) / 19)) ka da db ?_ ?_ ?_ ?_ F init step
  all_goals clear * - ka da db band; omega

private theorem run45 (K D : ℤ) (ka : 0 < K) (da : 0 ≤ D) (db : 2*D < K)
    (band : 6*D+5 ≤ K ∧ 5*D+25 ≤ K ∧ 39*D+76 ≤ 7*K ∧ 14*K+171 ≤ 97*D)
    (F : ℤ → ℤ)
    (init : ∀ i : ℤ, 1 ≤ i → i ≤ K+D → F i = i)
    (step : ∀ i : ℤ, K+D < i → F (i-K) < i ∧ F (i-(K+D)) < i ∧
      F i = F (i-F (i-K)) + F (i-F (i-(K+D)))) : False := by
  apply chart45 K D (max ((32*K+15*D+5) / 5) ((124*K+42*D+18) / 19)) ka da db ?_ ?_ ?_ ?_ F init step
  all_goals clear * - ka da db band; omega

private theorem run85 (K D : ℤ) (ka : 0 < K) (da : 0 ≤ D) (db : 2*D < K)
    (band : 33*K ≤ 205*D ∧ 69 ≤ D ∧ 16*D+138 ≤ 3*K)
    (F : ℤ → ℤ)
    (init : ∀ i : ℤ, 1 ≤ i → i ≤ K+D → F i = i)
    (step : ∀ i : ℤ, K+D < i → F (i-K) < i ∧ F (i-(K+D)) < i ∧
      F i = F (i-F (i-K)) + F (i-F (i-(K+D)))) : False := by
  apply chart85 K D ((516*K+140*D+68) / 69) ka da db ?_ ?_ ?_ ?_ F init step
  all_goals clear * - ka da db band; omega

private theorem run138 (K D : ℤ) (ka : 0 < K) (da : 0 ≤ D) (db : 2*D < K)
    (band : 23*K ≤ 143*D ∧ 46 ≤ D ∧ 3*K+137 ≤ 19*D ∧ 16*K+1 ≤ 101*D ∧ 22*D+140 ≤ 5*K ∧ 3*D+70 ≤ K ∧ K ≤ 7*D ∧ 104*D+95 ≤ 23*K ∧ 22*D+24 ≤ 5*K)
    (F : ℤ → ℤ)
    (init : ∀ i : ℤ, 1 ≤ i → i ≤ K+D → F i = i)
    (step : ∀ i : ℤ, K+D < i → F (i-K) < i ∧ F (i-(K+D)) < i ∧
      F i = F (i-F (i-K)) + F (i-F (i-(K+D)))) : False := by
  apply chart138 K D (max (max ((345*K+87*D+45) / 46) ((515*K+143*D+69) / 69)) ((22*K+8*D+2) / 3)) ka da db ?_ ?_ ?_ ?_ ?_ ?_ F init step
  all_goals clear * - ka da db band; omega

private theorem run50 (K D : ℤ) (ka : 0 < K) (da : 0 ≤ D) (db : 2*D < K)
    (band : 4*D+3 ≤ K ∧ K+3 ≤ 5*D)
    (F : ℤ → ℤ)
    (init : ∀ i : ℤ, 1 ≤ i → i ≤ K+D → F i = i)
    (step : ∀ i : ℤ, K+D < i → F (i-K) < i ∧ F (i-(K+D)) < i ∧
      F i = F (i-F (i-K)) + F (i-F (i-(K+D)))) : False := by
  apply chart50 K D ((6*K+2*D+1)) ka da db ?_ ?_ ?_ F init step
  all_goals clear * - ka da db band; omega

private theorem run51 (K D : ℤ) (ka : 0 < K) (da : 0 ≤ D) (db : 2*D < K)
    (band : 2 ≤ D ∧ 5*K+3 ≤ 22*D ∧ 3*K+3 ≤ 14*D ∧ 17*D+8 ≤ 5*K ∧ 3 ≤ D ∧ 3*D+3 ≤ K)
    (F : ℤ → ℤ)
    (init : ∀ i : ℤ, 1 ≤ i → i ≤ K+D → F i = i)
    (step : ∀ i : ℤ, K+D < i → F (i-K) < i ∧ F (i-(K+D)) < i ∧
      F i = F (i-F (i-K)) + F (i-F (i-(K+D)))) : False := by
  apply chart51 K D (max ((13*K+1) / 2) ((17*K+10*D+3) / 3)) ka da db ?_ ?_ ?_ ?_ ?_ F init step
  all_goals clear * - ka da db band; omega

private theorem run53 (K D : ℤ) (ka : 0 < K) (da : 0 ≤ D) (db : 2*D < K)
    (band : 3*D+3 ≤ K ∧ K+3 ≤ 4*D)
    (F : ℤ → ℤ)
    (init : ∀ i : ℤ, 1 ≤ i → i ≤ K+D → F i = i)
    (step : ∀ i : ℤ, K+D < i → F (i-K) < i ∧ F (i-(K+D)) < i ∧
      F i = F (i-F (i-K)) + F (i-F (i-(K+D)))) : False := by
  apply chart53 K D ((6*K+2*D+1)) ka da db ?_ ?_ ?_ F init step
  all_goals clear * - ka da db band; omega

private theorem run56 (K D : ℤ) (ka : 0 < K) (da : 0 ≤ D) (db : 2*D < K)
    (band : 5*K+9 ≤ 16*D ∧ 5*D+16 ≤ 2*K ∧ K+5 ≤ 4*D ∧ 11*D+10 ≤ 4*K)
    (F : ℤ → ℤ)
    (init : ∀ i : ℤ, 1 ≤ i → i ≤ K+D → F i = i)
    (step : ∀ i : ℤ, K+D < i → F (i-K) < i ∧ F (i-(K+D)) < i ∧
      F i = F (i-F (i-K)) + F (i-F (i-(K+D)))) : False := by
  apply chart56 K D (max ((55*K+27*D+7) / 7) ((38*K+23*D+4) / 5)) ka da db ?_ ?_ ?_ ?_ F init step
  all_goals clear * - ka da db band; omega

private theorem run62 (K D : ℤ) (ka : 0 < K) (da : 0 ≤ D) (db : 2*D < K)
    (band : K+7 ≤ 3*D ∧ K+2 ≤ 3*D)
    (F : ℤ → ℤ)
    (init : ∀ i : ℤ, 1 ≤ i → i ≤ K+D → F i = i)
    (step : ∀ i : ℤ, K+D < i → F (i-K) < i ∧ F (i-(K+D)) < i ∧
      F i = F (i-F (i-K)) + F (i-F (i-(K+D)))) : False := by
  apply chart62 K D (max ((46*K+16*D+6) / 7) ((7*K+D+1))) ka da db ?_ ?_ ?_ F init step
  all_goals clear * - ka da db band; omega

set_option maxHeartbeats 4500000 in
private theorem broad (K D : ℤ) (ka : 0 < K) (da : 0 ≤ D) (db : 2*D < K)
    (big : 532 ≤ K)
    (F : ℤ → ℤ)
    (init : ∀ i : ℤ, 1 ≤ i → i ≤ K+D → F i = i)
    (step : ∀ i : ℤ, K+D < i → F (i-K) < i ∧ F (i-(K+D)) < i ∧
      F i = F (i-F (i-K)) + F (i-F (i-(K+D)))) : False := by
  by_cases p0 : 45*D+69 ≤ 4*K
  · exact run0 K D ka da db p0 F init step
  by_cases p16 : 5 ≤ D ∧ 33*D+52 ≤ 4*K
  · exact run16 K D ka da db p16 F init step
  by_cases p41 : 19 ≤ D ∧ 14*K+171 ≤ 125*D ∧ 97*D+161 ≤ 14*K ∧ 9 ≤ D
  · exact run41 K D ka da db p41 F init step
  by_cases p43 : 25*D+34 ≤ 4*K ∧ 5*D+25 ≤ K ∧ 19 ≤ D ∧ 7*K+86 ≤ 53*D
  · exact run43 K D ka da db p43 F init step
  by_cases p45 : 6*D+5 ≤ K ∧ 5*D+25 ≤ K ∧ 39*D+76 ≤ 7*K ∧ 14*K+171 ≤ 97*D
  · exact run45 K D ka da db p45 F init step
  by_cases p85 : 33*K ≤ 205*D ∧ 69 ≤ D ∧ 16*D+138 ≤ 3*K
  · exact run85 K D ka da db p85 F init step
  by_cases p138 : 23*K ≤ 143*D ∧ 46 ≤ D ∧ 3*K+137 ≤ 19*D ∧ 16*K+1 ≤ 101*D ∧ 22*D+140 ≤ 5*K ∧ 3*D+70 ≤ K ∧ K ≤ 7*D ∧ 104*D+95 ≤ 23*K ∧ 22*D+24 ≤ 5*K
  · exact run138 K D ka da db p138 F init step
  by_cases p50 : 4*D+3 ≤ K ∧ K+3 ≤ 5*D
  · exact run50 K D ka da db p50 F init step
  by_cases p51 : 2 ≤ D ∧ 5*K+3 ≤ 22*D ∧ 3*K+3 ≤ 14*D ∧ 17*D+8 ≤ 5*K ∧ 3 ≤ D ∧ 3*D+3 ≤ K
  · exact run51 K D ka da db p51 F init step
  by_cases p53 : 3*D+3 ≤ K ∧ K+3 ≤ 4*D
  · exact run53 K D ka da db p53 F init step
  by_cases p56 : 5*K+9 ≤ 16*D ∧ 5*D+16 ≤ 2*K ∧ K+5 ≤ 4*D ∧ 11*D+10 ≤ 4*K
  · exact run56 K D ka da db p56 F init step
  by_cases p62 : K+7 ≤ 3*D ∧ K+2 ≤ 3*D
  · exact run62 K D ka da db p62 F init step
  omega


-- A positive state stores the terms in base 8192, most recent first.
-- Zero is absorbing after the seed. Under immortality no digit can overflow:
-- the condition at index i + k gives the required upper bound on f i.
set_option maxHeartbeats 1400000 in
private theorem digitTest (k d : ℕ) (hk : 1 ≤ k) (hu : k < 532) (hd : 2*d < k)
    (test : (let n := k+d
     let row := fun (a L : ℕ) =>
        let i := a+1
        let get := fun j => L / 8192^(j-1) % 8192
        if i ≤ n then i + 8192*L
        else if L = 0 ∨ i ≤ get k then 0
        else get (get k) + get (get n) + 8192*L
     Nat.beq (Nat.rec (motive := fun _ => ℕ) 1 row (156+8*k)) 0) = true) :
    ¬ Immortal (k+d) k := by
  let n := k+d
  let row := fun (a L : ℕ) =>
        let i := a+1
        let get := fun j => L / 8192^(j-1) % 8192
        if i ≤ n then i + 8192*L
        else if L = 0 ∨ i ≤ get k then 0
        else get (get k) + get (get n) + 8192*L
  let L (a : ℕ) := Nat.rec (motive := fun _ => ℕ) 1 row a
  change Nat.beq (L (156+8*k)) 0 = true at test
  rintro ⟨f,init,step⟩
  have inv : ∀ a, a ≤ 156+8*k → L a ≠ 0 ∧ ∀ j : ℕ, 1 ≤ j → j ≤ a →
      L a / 8192^(j-1) % 8192 = f (a+1-j) ∧ 0 < f (a+1-j) := by
    intro a
    induction a with
    | zero =>
      intro _
      exact ⟨by change 1 ≠ 0; omega, by omega⟩
    | succ a ih =>
      intro bound
      obtain ⟨live,old⟩ := ih (by omega)
      have recL : L (a+1) = row a (L a) := by rfl
      have push : L (a+1) = f (a+1) + 8192*L a ∧ 0 < f (a+1) ∧ f (a+1) < 8192 := by
        rw [recL]
        by_cases h : a+1 ≤ n
        · have seed := init (a+1) (by omega) h
          rw [seed]
          exact ⟨by simp only [row,if_pos h],Nat.succ_pos _,by omega⟩
        have h' : k+d < a+1 := by omega
        obtain ⟨p,q,r⟩ := step (a+1) h'
        change f (a+1-n) < a+1 at q
        have high := (step (a+1+k) (by omega)).1
        rw [Nat.add_sub_cancel] at high
        obtain ⟨eqk,kp⟩ := old k hk (by omega)
        obtain ⟨eqn,np⟩ := old n (by omega) (by omega)
        obtain ⟨eq1,p1⟩ := old (f (a+1-k)) kp (by omega)
        obtain ⟨eq2,p2⟩ := old (f (a+1-n)) np (by omega)
        have pass : ¬(L a = 0 ∨ a+1 ≤ f (a+1-k)) := by omega
        simp only [row, if_neg h, eqk, eqn, if_neg pass, eq1, eq2]
        dsimp [n] at *
        omega
      obtain ⟨eq,pos,lt⟩ := push
      refine ⟨by omega,?_⟩
      intro j hj le
      rw [eq]
      by_cases one : j = 1
      · subst j
        simpa only [Nat.sub_self, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt lt, Nat.add_sub_cancel] using And.intro (Eq.refl (f (a+1))) pos
      have ep : 8192^(j-1) = 8192 * 8192^(j-1-1) := by
        have e : j-1 = (j-1-1)+1 := by omega
        conv => lhs; rw [e,pow_succ']
      rw [ep,← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt lt, zero_add]
      rw [show a+1+1-j = a+1-(j-1) by omega]
      exact old (j-1) (by omega) (by omega)
  exact (inv _ le_rfl).1 (Nat.eq_of_beq_eq_true test)

-- Each row first tries inexpensive affine tests. Only uncovered pairs reach digitTest.
-- The blocks keep the kernel's intermediate expressions bounded.
set_option maxRecDepth 18000 in
set_option maxHeartbeats 48000000 in
private theorem smallBand (k d : ℕ) (hk : 1 ≤ k) (hu : k < 532) (hd : 2*d < k) :
    let C := fun K D : ℕ =>
      (let T := ((28*K+15*D+5) / 5); Nat.ble (28*K+15*D+1) (5*T) && Nat.ble (41*T) (232*K+96*D)) ||
      (let T := ((28*K+14*D+5) / 5); Nat.ble (28*K+14*D+1) (5*T) && Nat.ble (5*T) (28*K+15*D) && Nat.ble (31*T) (176*K+67*D)) ||
      (let T := (max ((124*K+41*D+18) / 19) ((58*K+25*D+8) / 9)); Nat.ble (19*T+1) (124*K+42*D) && Nat.ble (124*K+41*D) (19*T) && Nat.ble (9*T+1) (58*K+26*D) && Nat.ble (58*K+25*D) (9*T)) ||
      (let T := (max ((32*K+15*D+5) / 5) ((124*K+41*D+18) / 19)); Nat.ble (32*K+15*D+1) (5*T) && Nat.ble (19*T+1) (124*K+42*D) && Nat.ble (124*K+41*D) (19*T) && Nat.ble (9*T+1) (58*K+25*D)) ||
      (let T := (max ((32*K+15*D+5) / 5) ((124*K+42*D+18) / 19)); Nat.ble (5*T) (33*K+9*D) && Nat.ble (32*K+15*D+1) (5*T) && Nat.ble (124*K+42*D) (19*T) && Nat.ble (9*T+1) (58*K+25*D)) ||
      (let T := ((516*K+140*D+68) / 69); Nat.ble (T) (7*K+5*D) && Nat.ble (23*T+1) (172*K+47*D) && Nat.ble (46*T+1) (345*K+88*D) && Nat.ble (516*K+140*D) (69*T)) ||
      (let T := (max (max ((345*K+87*D+45) / 46) ((515*K+143*D+69) / 69)) ((22*K+8*D+2) / 3)); Nat.ble (T) (7*K+5*D) && Nat.ble (46*T+1) (345*K+88*D) && Nat.ble (345*K+87*D) (46*T) && Nat.ble (515*K+143*D+1) (69*T) && Nat.ble (69*T+1) (516*K+140*D) && Nat.ble (22*K+8*D) (3*T)) ||
      (let T := ((6*K+2*D+1)); Nat.ble (6*K+2*D+1) (T) && Nat.ble (2*T+1) (13*K) && Nat.ble (3*T) (17*K+11*D)) ||
      (let T := (max ((13*K+1) / 2) ((17*K+10*D+3) / 3)); Nat.ble (2*T+1) (13*K+D) && Nat.ble (13*K) (2*T) && Nat.ble (17*K+10*D+1) (3*T) && Nat.ble (3*T) (17*K+11*D) && Nat.ble (3*T) (18*K+7*D)) ||
      (let T := ((6*K+2*D+1)); Nat.ble (6*K+2*D+1) (T) && Nat.ble (2*T+1) (13*K+D) && Nat.ble (3*T) (17*K+10*D)) ||
      (let T := (max ((55*K+27*D+7) / 7) ((38*K+23*D+4) / 5)); Nat.ble (55*K+27*D+1) (7*T) && Nat.ble (2*T) (15*K+10*D) && Nat.ble (2*T+1) (16*K+7*D) && Nat.ble (38*K+23*D) (5*T)) ||
      (let T := (max ((46*K+16*D+6) / 7) ((7*K+D+1))); Nat.ble (2*T) (13*K+5*D) && Nat.ble (46*K+16*D) (7*T) && Nat.ble (7*K+D+1) (T)) ||
      (let n := K+D
            let row := fun (a L : ℕ) =>
               let i := a+1
               let get := fun j => L / 8192^(j-1) % 8192
               if i ≤ n then i + 8192*L
               else if L = 0 ∨ i ≤ get K then 0
               else get (get K) + get (get n) + 8192*L
            Nat.beq (Nat.rec (motive := fun _ => ℕ) 1 row (156+8*K)) 0)
    C k d = true := by
  intro C
  let segment := fun base len : ℕ =>
    Nat.rec (motive := fun _ => Bool) true (fun a acc =>
       let K := base+a
       acc && Nat.rec (motive := fun _ => Bool) true (fun D b => b && C K D) ((K+1)/2)) len
  have pick (p : ℕ → Bool) (n i : ℕ) (hi : i < n)
      (h : Nat.rec (motive := fun _ => Bool) true (fun j b => b && p j) n = true) :
      p i = true := by
    induction n with
    | zero => omega
    | succ n ih =>
      change (_ && p n) = true at h
      obtain ⟨pre,last⟩ := Bool.and_eq_true _ _ |>.mp h
      by_cases he : i = n
      · rwa [he]
      exact ih (by omega) pre
  have extract (base len : ℕ) (yes : segment base len = true)
      (lt : base ≤ k) (rt : k < base+len) : C k d = true := by
    let part := fun K : ℕ =>
      Nat.rec (motive := fun _ => Bool) true (fun D b => b && C K D) ((K+1)/2)
    have sub := pick (fun a => part (base+a)) len (k-base) (by omega) yes
    rw [Nat.add_sub_of_le lt] at sub
    exact pick (C k) ((k+1)/2) d (by omega) sub
  by_cases h1 : k < 13
  · exact extract 1 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h13 : k < 25
  · exact extract 13 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h25 : k < 37
  · exact extract 25 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h37 : k < 49
  · exact extract 37 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h49 : k < 61
  · exact extract 49 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h61 : k < 73
  · exact extract 61 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h73 : k < 85
  · exact extract 73 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h85 : k < 97
  · exact extract 85 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h97 : k < 109
  · exact extract 97 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h109 : k < 121
  · exact extract 109 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h121 : k < 133
  · exact extract 121 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h133 : k < 145
  · exact extract 133 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h145 : k < 157
  · exact extract 145 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h157 : k < 169
  · exact extract 157 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h169 : k < 181
  · exact extract 169 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h181 : k < 193
  · exact extract 181 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h193 : k < 205
  · exact extract 193 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h205 : k < 217
  · exact extract 205 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h217 : k < 229
  · exact extract 217 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h229 : k < 241
  · exact extract 229 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h241 : k < 253
  · exact extract 241 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h253 : k < 265
  · exact extract 253 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h265 : k < 277
  · exact extract 265 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h277 : k < 289
  · exact extract 277 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h289 : k < 301
  · exact extract 289 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h301 : k < 313
  · exact extract 301 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h313 : k < 325
  · exact extract 313 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h325 : k < 337
  · exact extract 325 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h337 : k < 349
  · exact extract 337 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h349 : k < 361
  · exact extract 349 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h361 : k < 373
  · exact extract 361 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h373 : k < 385
  · exact extract 373 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h385 : k < 397
  · exact extract 385 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h397 : k < 409
  · exact extract 397 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h409 : k < 421
  · exact extract 409 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h421 : k < 433
  · exact extract 421 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h433 : k < 445
  · exact extract 433 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h445 : k < 457
  · exact extract 445 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h457 : k < 469
  · exact extract 457 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h469 : k < 481
  · exact extract 469 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h481 : k < 493
  · exact extract 481 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h493 : k < 505
  · exact extract 493 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h505 : k < 517
  · exact extract 505 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h517 : k < 529
  · exact extract 517 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  exact extract 529 3 (by unfold segment C; decide +kernel) (by omega) (by omega)

set_option maxHeartbeats 6500000 in
private theorem lowerBand (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (lo : 2*n < 3*k) :
    ¬ Immortal n k := by
  let d := n-k
  have hd : 2*d < k := by omega
  rw [show n = k+d by omega]
  intro h
  obtain ⟨F, init, step⟩ := extendTrajectory (show k ≤ k+d by omega) h
  push_cast at init step
  have ka : 0 < (k : ℤ) := by omega
  have da : 0 ≤ (d : ℤ) := by omega
  have db : 2*(d : ℤ) < k := by omega
  by_cases big : 532 ≤ k
  · exact broad k d ka da db (by omega) F init step
  have cases := smallBand k d hk (by omega) hd
  simp only [Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq,or_assoc] at cases
  rcases cases with c0 | c16 | c41 | c43 | c45 | c85 | c138 | c50 | c51 | c53 | c56 | c62 | last
  · apply chart0 k d (↑(((28*k+15*d+5) / 5) : ℕ)) ka da db ?_ ?_ F init step
    all_goals clear * - c0; omega
  · apply chart16 k d (↑(((28*k+14*d+5) / 5) : ℕ)) ka da db ?_ ?_ ?_ F init step
    all_goals clear * - c16; omega
  · apply chart41 k d (↑((max ((124*k+41*d+18) / 19) ((58*k+25*d+8) / 9)) : ℕ)) ka da db ?_ ?_ ?_ ?_ F init step
    all_goals clear * - c41; omega
  · apply chart43 k d (↑((max ((32*k+15*d+5) / 5) ((124*k+41*d+18) / 19)) : ℕ)) ka da db ?_ ?_ ?_ ?_ F init step
    all_goals clear * - c43; omega
  · apply chart45 k d (↑((max ((32*k+15*d+5) / 5) ((124*k+42*d+18) / 19)) : ℕ)) ka da db ?_ ?_ ?_ ?_ F init step
    all_goals clear * - c45; omega
  · apply chart85 k d (↑(((516*k+140*d+68) / 69) : ℕ)) ka da db ?_ ?_ ?_ ?_ F init step
    all_goals clear * - c85; omega
  · apply chart138 k d (↑((max (max ((345*k+87*d+45) / 46) ((515*k+143*d+69) / 69)) ((22*k+8*d+2) / 3)) : ℕ)) ka da db ?_ ?_ ?_ ?_ ?_ ?_ F init step
    all_goals clear * - c138; omega
  · apply chart50 k d (↑(((6*k+2*d+1)) : ℕ)) ka da db ?_ ?_ ?_ F init step
    all_goals clear * - c50; omega
  · apply chart51 k d (↑((max ((13*k+1) / 2) ((17*k+10*d+3) / 3)) : ℕ)) ka da db ?_ ?_ ?_ ?_ ?_ F init step
    all_goals clear * - c51; omega
  · apply chart53 k d (↑(((6*k+2*d+1)) : ℕ)) ka da db ?_ ?_ ?_ F init step
    all_goals clear * - c53; omega
  · apply chart56 k d (↑((max ((55*k+27*d+7) / 7) ((38*k+23*d+4) / 5)) : ℕ)) ka da db ?_ ?_ ?_ ?_ F init step
    all_goals clear * - c56; omega
  · apply chart62 k d (↑((max ((46*k+16*d+6) / 7) ((7*k+d+1))) : ℕ)) ka da db ?_ ?_ ?_ F init step
    all_goals clear * - c62; omega
  · exact digitTest k d hk (by omega) hd last h

set_option maxHeartbeats 6400000 in
private theorem top2 (K D T : ℤ)
    (_b0 : 0 < K) (_b1 : 5*K < 2*D) (_b2 : D+2 ≤ 3*K) (_b3 : 27*K+8*D < 3*T) (_b4 : 3*T < 30*K+7*D)
    (F : ℤ → ℤ)
    (init : ∀ i : ℤ, 1 ≤ i → i ≤ K+D → F i = i)
    (step : ∀ i : ℤ, K+D < i → F (i-K) < i ∧ F (i-(K+D)) < i ∧
      F i = F (i-F (i-K)) + F (i-F (i-(K+D)))) : False := by
  obtain ⟨s,e,stop⟩ := machine K D T F init step
  have r0 := s (-13,0,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r1 := s (-13,-1,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r2 := s (1,0,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r3 := s (1,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r4 := e (-12,0,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r0 r1 r2 r3 (by decide +kernel)
  have r5 := s (-12,-1,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r6 := e (-11,0,1) (-12,0,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r4 r5 r1 r3 (by decide +kernel)
  have r7 := s (-11,-1,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r8 := s (2,0,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r9 := e (-10,0,1) (3,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r6 r7 r8 r3 (by decide +kernel)
  have r10 := s (-10,-1,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r11 := e (-9,0,1) (-11,0,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r9 r10 r5 r3 (by decide +kernel)
  have r12 := s (-10,-2,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r13 := e (-9,-1,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r10 r12 r2 r3 (by decide +kernel)
  have r14 := s (3,0,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r15 := e (-8,0,1) (-7,-1,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r11 r13 r14 r10 (by decide +kernel)
  have r16 := s (-9,-2,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r17 := e (-8,-1,1) (-9,-1,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r13 r16 r12 r3 (by decide +kernel)
  have r18 := s (0,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r19 := e (2,1,0) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r3 r2 r2 r3 (by decide +kernel)
  have r20 := e (-7,0,1) (2,2,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r15 r17 r18 r19 (by decide +kernel)
  have r21 := s (-8,-2,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r22 := e (-7,-1,1) (3,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r17 r21 r8 r3 (by decide +kernel)
  have r23 := e (-6,0,1) (-6,-1,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r20 r22 r21 r13 (by decide +kernel)
  have r24 := s (-8,-3,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r25 := e (-7,-2,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r21 r24 r2 r3 (by decide +kernel)
  have r26 := e (-6,-1,1) (-17,-4,2) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r22 r25 r16 r21 (by decide +kernel)
  have r27 := s (9,4,-1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r28 := s (9,3,-1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r29 := e (10,4,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r27 r28 r2 r3 (by decide +kernel)
  have r30 := s (10,3,-1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r31 := e (11,4,-1) (10,4,-1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r29 r30 r28 r3 (by decide +kernel)
  have r32 := s (11,3,-1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r33 := e (12,4,-1) (3,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r31 r32 r8 r3 (by decide +kernel)
  have r34 := e (-5,0,1) (4,2,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r23 r26 r3 r33 (by decide +kernel)
  have r35 := s (-7,-3,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r36 := e (-6,-2,1) (-7,-2,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r25 r35 r24 r3 (by decide +kernel)
  have r37 := s (11,2,-1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r38 := e (12,3,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r32 r37 r2 r3 (by decide +kernel)
  have r39 := e (-5,-1,1) (4,2,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r26 r36 r38 r19 (by decide +kernel)
  have r40 := e (-4,0,1) (-16,-4,2) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r34 r39 r21 r21 (by decide +kernel)
  have r41 := s (-6,-3,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r42 := e (-5,-2,1) (3,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r36 r41 r8 r3 (by decide +kernel)
  have r43 := e (-4,-1,1) (-6,-2,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r39 r42 r24 r25 (by decide +kernel)
  have r44 := e (13,4,-1) (21,6,-2) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r33 r38 r30 r32 (by decide +kernel)
  have r45 := s (-2,2,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r46 := s (-2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r47 := e (-1,2,0) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r45 r46 r2 r3 (by decide +kernel)
  have r48 := s (-1,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r49 := e (0,2,0) (-1,2,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r47 r48 r46 r3 (by decide +kernel)
  have r50 := e (1,2,0) (3,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r49 r18 r8 r3 (by decide +kernel)
  have r51 := e (2,2,0) (0,2,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r50 r3 r48 r3 (by decide +kernel)
  have r52 := e (3,2,0) (4,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r51 r19 r14 r3 (by decide +kernel)
  have r53 := e (-3,0,1) (25,7,-2) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r40 r43 r44 r52 (by decide +kernel)
  have r54 := s (-5,-3,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r55 := e (-4,-2,1) (-6,-2,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r42 r54 r35 r3 (by decide +kernel)
  have r56 := e (3,1,0) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r19 r8 r2 r3 (by decide +kernel)
  have r57 := e (-3,-1,1) (4,2,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r43 r55 r56 r56 (by decide +kernel)
  have r58 := s (-27,-7,3) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r59 := e (-2,0,1) (-34,-9,4) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r53 r57 r58 r36 (by decide +kernel)
  have r60 := s (-5,-4,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r61 := e (-4,-3,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r54 r60 r2 r3 (by decide +kernel)
  have r62 := e (-3,-2,1) (-2,-3,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r55 r61 r14 r54 (by decide +kernel)
  have r63 := e (-2,-1,1) (-7,-1,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r57 r62 r41 r49 (by decide +kernel)
  have r64 := s (28,9,-3) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r65 := s (28,8,-3) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r66 := e (29,9,-3) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r64 r65 r2 r3 (by decide +kernel)
  have r67 := s (29,8,-3) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r68 := e (30,9,-3) (29,9,-3) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r66 r67 r65 r3 (by decide +kernel)
  have r69 := s (30,8,-3) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r70 := e (31,9,-3) (3,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r68 r69 r8 r3 (by decide +kernel)
  have r71 := s (30,7,-3) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r72 := e (31,8,-3) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r69 r71 r2 r3 (by decide +kernel)
  have r73 := e (32,9,-3) (59,16,-6) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r70 r72 r67 r69 (by decide +kernel)
  have r74 := s (31,7,-3) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r75 := e (32,8,-3) (31,8,-3) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r72 r74 r71 r3 (by decide +kernel)
  have r76 := s (-27,-8,3) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r77 := e (-26,-7,3) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r58 r76 r2 r3 (by decide +kernel)
  have r78 := e (33,9,-3) (4,2,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r73 r75 r77 r19 (by decide +kernel)
  have r79 := e (4,1,0) (3,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r56 r14 r8 r3 (by decide +kernel)
  have r80 := s (3,-1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r81 := e (4,0,0) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r14 r80 r2 r3 (by decide +kernel)
  have r82 := e (5,1,0) (5,0,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r79 r81 r8 r14 (by decide +kernel)
  have r83 := s (4,-1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r84 := e (5,0,0) (4,0,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r81 r83 r80 r3 (by decide +kernel)
  have r85 := e (6,1,0) (3,2,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r82 r84 r3 r19 (by decide +kernel)
  have r86 := e (-1,0,1) (7,4,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r59 r63 r78 r85 (by decide +kernel)
  exact stop (0,0,1) r86 (by decide +kernel) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)

set_option maxHeartbeats 6400000 in
private theorem top3 (K D T : ℤ)
    (_b0 : 0 < K) (_b1 : 5*K < 2*D) (_b2 : D+2 ≤ 3*K) (_b3 : 27*K+8*D = 3*T) (_b4 : 3*T < 30*K+7*D)
    (F : ℤ → ℤ)
    (init : ∀ i : ℤ, 1 ≤ i → i ≤ K+D → F i = i)
    (step : ∀ i : ℤ, K+D < i → F (i-K) < i ∧ F (i-(K+D)) < i ∧
      F i = F (i-F (i-K)) + F (i-F (i-(K+D)))) : False := by
  obtain ⟨s,e,stop⟩ := machine K D T F init step
  have r0 := s (-13,0,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r1 := s (-13,-1,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r2 := s (1,0,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r3 := s (1,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r4 := e (-12,0,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r0 r1 r2 r3 (by decide +kernel)
  have r5 := s (-12,-1,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r6 := e (-11,0,1) (-12,0,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r4 r5 r1 r3 (by decide +kernel)
  have r7 := s (-11,-1,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r8 := s (2,0,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r9 := e (-10,0,1) (3,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r6 r7 r8 r3 (by decide +kernel)
  have r10 := s (-10,-1,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r11 := e (-9,0,1) (-11,0,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r9 r10 r5 r3 (by decide +kernel)
  have r12 := s (-10,-2,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r13 := e (-9,-1,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r10 r12 r2 r3 (by decide +kernel)
  have r14 := s (3,0,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r15 := e (-8,0,1) (-7,-1,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r11 r13 r14 r10 (by decide +kernel)
  have r16 := s (-9,-2,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r17 := e (-8,-1,1) (-9,-1,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r13 r16 r12 r3 (by decide +kernel)
  have r18 := s (0,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r19 := e (2,1,0) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r3 r2 r2 r3 (by decide +kernel)
  have r20 := e (-7,0,1) (2,2,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r15 r17 r18 r19 (by decide +kernel)
  have r21 := s (-8,-2,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r22 := e (-7,-1,1) (3,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r17 r21 r8 r3 (by decide +kernel)
  have r23 := e (-6,0,1) (-6,-1,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r20 r22 r21 r13 (by decide +kernel)
  have r24 := s (-8,-3,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r25 := e (-7,-2,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r21 r24 r2 r3 (by decide +kernel)
  have r26 := e (-6,-1,1) (-17,-4,2) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r22 r25 r16 r21 (by decide +kernel)
  have r27 := s (9,4,-1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r28 := s (9,3,-1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r29 := e (10,4,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r27 r28 r2 r3 (by decide +kernel)
  have r30 := s (10,3,-1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r31 := e (11,4,-1) (10,4,-1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r29 r30 r28 r3 (by decide +kernel)
  have r32 := s (11,3,-1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r33 := e (12,4,-1) (3,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r31 r32 r8 r3 (by decide +kernel)
  have r34 := e (-5,0,1) (4,2,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r23 r26 r3 r33 (by decide +kernel)
  have r35 := s (-7,-3,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r36 := e (-6,-2,1) (-7,-2,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r25 r35 r24 r3 (by decide +kernel)
  have r37 := s (11,2,-1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r38 := e (12,3,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r32 r37 r2 r3 (by decide +kernel)
  have r39 := e (-5,-1,1) (4,2,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r26 r36 r38 r19 (by decide +kernel)
  have r40 := e (-4,0,1) (-16,-4,2) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r34 r39 r21 r21 (by decide +kernel)
  have r41 := s (-6,-3,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r42 := e (-5,-2,1) (3,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r36 r41 r8 r3 (by decide +kernel)
  have r43 := e (-4,-1,1) (-6,-2,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r39 r42 r24 r25 (by decide +kernel)
  have r44 := e (13,4,-1) (21,6,-2) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r33 r38 r30 r32 (by decide +kernel)
  have r45 := s (-2,2,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r46 := s (-2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r47 := e (-1,2,0) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r45 r46 r2 r3 (by decide +kernel)
  have r48 := s (-1,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r49 := e (0,2,0) (-1,2,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r47 r48 r46 r3 (by decide +kernel)
  have r50 := e (1,2,0) (3,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r49 r18 r8 r3 (by decide +kernel)
  have r51 := e (2,2,0) (0,2,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r50 r3 r48 r3 (by decide +kernel)
  have r52 := e (3,2,0) (4,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r51 r19 r14 r3 (by decide +kernel)
  have r53 := e (-3,0,1) (25,7,-2) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r40 r43 r44 r52 (by decide +kernel)
  have r54 := s (-5,-3,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r55 := e (-4,-2,1) (-6,-2,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r42 r54 r35 r3 (by decide +kernel)
  have r56 := e (3,1,0) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r19 r8 r2 r3 (by decide +kernel)
  have r57 := e (-3,-1,1) (4,2,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r43 r55 r56 r56 (by decide +kernel)
  have r58 := s (-27,-7,3) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r59 := e (-2,0,1) (-34,-9,4) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r53 r57 r58 r36 (by decide +kernel)
  have r60 := s (-5,-4,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r61 := e (-4,-3,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r54 r60 r2 r3 (by decide +kernel)
  have r62 := e (-3,-2,1) (-2,-3,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r55 r61 r14 r54 (by decide +kernel)
  have r63 := e (-2,-1,1) (-7,-1,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r57 r62 r41 r49 (by decide +kernel)
  have r64 := s (28,9,-3) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r65 := s (28,8,-3) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r66 := e (29,9,-3) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r64 r65 r2 r3 (by decide +kernel)
  have r67 := s (29,8,-3) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r68 := e (30,9,-3) (29,9,-3) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r66 r67 r65 r3 (by decide +kernel)
  have r69 := s (30,8,-3) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r70 := e (31,9,-3) (3,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r68 r69 r8 r3 (by decide +kernel)
  have r71 := s (30,7,-3) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r72 := e (31,8,-3) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r69 r71 r2 r3 (by decide +kernel)
  have r73 := e (32,9,-3) (59,16,-6) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r70 r72 r67 r69 (by decide +kernel)
  have r74 := s (31,7,-3) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r75 := e (32,8,-3) (31,8,-3) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r72 r74 r71 r3 (by decide +kernel)
  have r76 := s (-26,-7,3) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r77 := e (33,9,-3) (-24,-6,3) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r73 r75 r76 r19 (by decide +kernel)
  have r78 := e (4,1,0) (3,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r56 r14 r8 r3 (by decide +kernel)
  have r79 := s (3,-1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r80 := e (4,0,0) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r14 r79 r2 r3 (by decide +kernel)
  have r81 := e (5,1,0) (5,0,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r78 r80 r8 r14 (by decide +kernel)
  have r82 := s (4,-1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r83 := e (5,0,0) (4,0,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r80 r82 r79 r3 (by decide +kernel)
  have r84 := e (6,1,0) (3,2,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r81 r83 r3 r19 (by decide +kernel)
  have r85 := e (-1,0,1) (-21,-4,3) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r59 r63 r77 r84 (by decide +kernel)
  exact stop (0,0,1) r85 (by decide +kernel) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)

-- Just below 4k, the ceiling in the witness encounters two possible trajectories.
private theorem upperLeft (n k : ℕ) (hk : 1 ≤ k) (lo : 7*k < 2*n) (hi : n+2 ≤ 4*k) :
    ¬ Immortal n k := by
  let d := n-k
  rw [show n = k+d by omega]
  intro h
  obtain ⟨F, init, step⟩ := extendTrajectory (show k ≤ k+d by omega) h
  push_cast at init step
  let T : ℤ := (27*(k:ℤ)+8*d+2)/3
  have ht : 27*(k:ℤ)+8*d ≤ 3*T := by omega
  have hu : 3*T < 30*(k:ℤ)+7*d := by
    by_cases eq : (d : ℤ) = 3*k - 2
    · unfold T
      rw [eq]
      omega
    · omega
  rcases ht.eq_or_lt with he | hl
  · exact top3 k d T (by omega) (by omega) (by omega) he hu F init step
  · exact top2 k d T (by omega) (by omega) (by omega) hl hu F init step

end Lifetime

-- ===== Copied: HofstadterMiddle/Strips from merged proof oeis-a240821.R3.H1 (lines 7-783) =====
namespace HofstadterMiddle
open OMA.S_oeis_a240821

private theorem evalStep {n k : ℕ} {f : ℕ → ℕ}
    (step : ∀ i, n < i → f i = f (i-f (i-k)) + f (i-f (i-n)))
    {i a b x y A B X Y t : ℕ} (hni : n < i)
    (ha : f a=A) (hb : f b=B) (hx : f x=X) (hy : f y=Y)
    (ia : i-k=a) (ib : i-n=b) (ix : i-A=x) (iy : i-B=y) (v : X+Y=t) : f i=t := by
  rw [step i hni,ia,ib,ha,hb,ix,iy,hx,hy,v]


set_option maxHeartbeats 6000000 in
theorem cell1 (n k : ℕ) (hk : 0 < k) (lo : 3*k < 2*n) (hi : 7*n < 11*k) : ¬ Immortal n k := by
  rintro ⟨f, init, rec⟩
  have step := fun i hi => (rec i hi).2.2
  have hp1p0 : f (n) = n := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hp0p1 : f (k) = k := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hp1p1 : f (n+k) = n+k := by
    apply evalStep (i := n+k) step (by clear * - hk lo hi; omega) hp1p0 hp0p1 hp0p1 hp1p0 <;> (clear * - hk lo hi; omega)
  have hm1p2 : f (2*k-n) = 2*k-n := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hp0p2 : f (2*k) = n+k := by
    apply evalStep (i := 2*k) step (by clear * - hk lo hi; omega) hp0p1 hm1p2 hp0p1 hp1p0 <;> (clear * - hk lo hi; omega)
  have hp1p2 : f (n+2*k) = 2*k := by
    apply evalStep (i := n+2*k) step (by clear * - hk lo hi; omega) hp1p1 hp0p2 hp0p1 hp0p1 <;> (clear * - hk lo hi; omega)
  have hm1p3 : f (3*k-n) = 3*k-n := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hp0p3 : f (3*k) = 2*k := by
    apply evalStep (i := 3*k) step (by clear * - hk lo hi; omega) hp0p2 hm1p3 hm1p2 hp1p0 <;> (clear * - hk lo hi; omega)
  have hp1p3 : f (n+3*k) = 2*n+2*k := by
    apply evalStep (i := n+3*k) step (by clear * - hk lo hi; omega) hp1p2 hp0p3 hp1p1 hp1p1 <;> (clear * - hk lo hi; omega)
  have hm2p4 : f (4*k-2*n) = 4*k-2*n := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hm1p4 : f (4*k-n) = n+k := by
    apply evalStep (i := 4*k-n) step (by clear * - hk lo hi; omega) hm1p3 hm2p4 hp0p1 hp1p0 <;> (clear * - hk lo hi; omega)
  have hp0p4 : f (4*k) = 4*k := by
    apply evalStep (i := 4*k) step (by clear * - hk lo hi; omega) hp0p3 hm1p4 hp0p2 hm1p3 <;> (clear * - hk lo hi; omega)
  have hp1p4 : f (n+4*k) = 2*k := by
    apply evalStep (i := n+4*k) step (by clear * - hk lo hi; omega) hp1p3 hp0p4 hm1p2 hp1p0 <;> (clear * - hk lo hi; omega)
  have hm3p5 : f (5*k-3*n) = 5*k-3*n := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hm2p5 : f (5*k-2*n) = n+k := by
    apply evalStep (i := 5*k-2*n) step (by clear * - hk lo hi; omega) hm2p4 hm3p5 hp0p1 hp1p0 <;> (clear * - hk lo hi; omega)
  have hm1p5 : f (5*k-n) = 8*k-4*n := by
    apply evalStep (i := 5*k-n) step (by clear * - hk lo hi; omega) hm1p4 hm2p5 hm2p4 hm2p4 <;> (clear * - hk lo hi; omega)
  have hp4m5 : f (4*n-5*k) = 4*n-5*k := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hp3m4 : f (3*n-4*k) = 3*n-4*k := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hp4m4 : f (4*n-4*k) = n+k := by
    apply evalStep (i := 4*n-4*k) step (by clear * - hk lo hi; omega) hp4m5 hp3m4 hp0p1 hp1p0 <;> (clear * - hk lo hi; omega)
  have hp2m3 : f (2*n-3*k) = 2*n-3*k := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hp3m3 : f (3*n-3*k) = n+k := by
    apply evalStep (i := 3*n-3*k) step (by clear * - hk lo hi; omega) hp3m4 hp2m3 hp0p1 hp1p0 <;> (clear * - hk lo hi; omega)
  have hp4m3 : f (4*n-3*k) = 6*n-8*k := by
    apply evalStep (i := 4*n-3*k) step (by clear * - hk lo hi; omega) hp4m4 hp3m3 hp3m4 hp3m4 <;> (clear * - hk lo hi; omega)
  have hp0p5 : f (5*k) = 6*n-7*k := by
    apply evalStep (i := 5*k) step (by clear * - hk lo hi; omega) hp0p4 hm1p5 hp0p1 hp4m3 <;> (clear * - hk lo hi; omega)
  have hm5p9 : f (9*k-5*n) = 9*k-5*n := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hm6p10 : f (10*k-6*n) = 10*k-6*n := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hm5p10 : f (10*k-5*n) = n+k := by
    apply evalStep (i := 10*k-5*n) step (by clear * - hk lo hi; omega) hm5p9 hm6p10 hp0p1 hp1p0 <;> (clear * - hk lo hi; omega)
  have hm7p11 : f (11*k-7*n) = 11*k-7*n := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hm6p11 : f (11*k-6*n) = n+k := by
    apply evalStep (i := 11*k-6*n) step (by clear * - hk lo hi; omega) hm6p10 hm7p11 hp0p1 hp1p0 <;> (clear * - hk lo hi; omega)
  have hm5p11 : f (11*k-5*n) = 20*k-12*n := by
    apply evalStep (i := 11*k-5*n) step (by clear * - hk lo hi; omega) hm5p10 hm6p11 hm6p10 hm6p10 <;> (clear * - hk lo hi; omega)
  have hm7p12 : f (12*k-7*n) = 12*k-7*n := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hm6p12 : f (12*k-6*n) = 11*k-6*n := by
    apply evalStep (i := 12*k-6*n) step (by clear * - hk lo hi; omega) hm6p11 hm7p12 hm7p11 hp1p0 <;> (clear * - hk lo hi; omega)
  have hp7m10 : f (7*n-10*k) = 7*n-10*k := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hp6m9 : f (6*n-9*k) = 6*n-9*k := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hp7m9 : f (7*n-9*k) = n+k := by
    apply evalStep (i := 7*n-9*k) step (by clear * - hk lo hi; omega) hp7m10 hp6m9 hp0p1 hp1p0 <;> (clear * - hk lo hi; omega)
  have hp6m8 : f (6*n-8*k) = 6*n-8*k := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hp7m8 : f (7*n-8*k) = 7*n-9*k := by
    apply evalStep (i := 7*n-8*k) step (by clear * - hk lo hi; omega) hp7m9 hp6m8 hp6m9 hp1p0 <;> (clear * - hk lo hi; omega)
  have hm5p12 : f (12*k-5*n) = 8*n-8*k := by
    apply evalStep (i := 12*k-5*n) step (by clear * - hk lo hi; omega) hm5p11 hm6p12 hp7m8 hp1p1 <;> (clear * - hk lo hi; omega)
  have hp1p5 : f (n+5*k) = 10*n-6*k := by
    apply evalStep (i := n+5*k) step (by clear * - hk lo hi; omega) hp1p4 hp0p5 hp1p3 hm5p12 <;> (clear * - hk lo hi; omega)
  have safety := (rec (n+6*k) (by clear * - hk lo hi; omega)).1
  rw [show n+6*k-k = n+5*k by clear * - hk lo hi; omega,hp1p5] at safety
  clear * - hk lo hi safety
  omega

set_option maxHeartbeats 6000000 in
theorem cell2 (n k : ℕ) (hk : 0 < k) (lo : 11*k ≤ 7*n) (hi : 3*n < 5*k) : ¬ Immortal n k := by
  rintro ⟨f, init, rec⟩
  have step := fun i hi => (rec i hi).2.2
  have hp1p0 : f (n) = n := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hp0p1 : f (k) = k := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hp1p1 : f (n+k) = n+k := by
    apply evalStep (i := n+k) step (by clear * - hk lo hi; omega) hp1p0 hp0p1 hp0p1 hp1p0 <;> (clear * - hk lo hi; omega)
  have hm1p2 : f (2*k-n) = 2*k-n := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hp0p2 : f (2*k) = n+k := by
    apply evalStep (i := 2*k) step (by clear * - hk lo hi; omega) hp0p1 hm1p2 hp0p1 hp1p0 <;> (clear * - hk lo hi; omega)
  have hp1p2 : f (n+2*k) = 2*k := by
    apply evalStep (i := n+2*k) step (by clear * - hk lo hi; omega) hp1p1 hp0p2 hp0p1 hp0p1 <;> (clear * - hk lo hi; omega)
  have hm1p3 : f (3*k-n) = 3*k-n := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hp0p3 : f (3*k) = 2*k := by
    apply evalStep (i := 3*k) step (by clear * - hk lo hi; omega) hp0p2 hm1p3 hm1p2 hp1p0 <;> (clear * - hk lo hi; omega)
  have hp1p3 : f (n+3*k) = 2*n+2*k := by
    apply evalStep (i := n+3*k) step (by clear * - hk lo hi; omega) hp1p2 hp0p3 hp1p1 hp1p1 <;> (clear * - hk lo hi; omega)
  have hm2p4 : f (4*k-2*n) = 4*k-2*n := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hm1p4 : f (4*k-n) = n+k := by
    apply evalStep (i := 4*k-n) step (by clear * - hk lo hi; omega) hm1p3 hm2p4 hp0p1 hp1p0 <;> (clear * - hk lo hi; omega)
  have hp0p4 : f (4*k) = 4*k := by
    apply evalStep (i := 4*k) step (by clear * - hk lo hi; omega) hp0p3 hm1p4 hp0p2 hm1p3 <;> (clear * - hk lo hi; omega)
  have hp1p4 : f (n+4*k) = 2*k := by
    apply evalStep (i := n+4*k) step (by clear * - hk lo hi; omega) hp1p3 hp0p4 hm1p2 hp1p0 <;> (clear * - hk lo hi; omega)
  have hm3p5 : f (5*k-3*n) = 5*k-3*n := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hm2p5 : f (5*k-2*n) = n+k := by
    apply evalStep (i := 5*k-2*n) step (by clear * - hk lo hi; omega) hm2p4 hm3p5 hp0p1 hp1p0 <;> (clear * - hk lo hi; omega)
  have hm1p5 : f (5*k-n) = 8*k-4*n := by
    apply evalStep (i := 5*k-n) step (by clear * - hk lo hi; omega) hm1p4 hm2p5 hm2p4 hm2p4 <;> (clear * - hk lo hi; omega)
  have hp4m5 : f (4*n-5*k) = 4*n-5*k := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hp3m4 : f (3*n-4*k) = 3*n-4*k := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hp4m4 : f (4*n-4*k) = n+k := by
    apply evalStep (i := 4*n-4*k) step (by clear * - hk lo hi; omega) hp4m5 hp3m4 hp0p1 hp1p0 <;> (clear * - hk lo hi; omega)
  have hp2m3 : f (2*n-3*k) = 2*n-3*k := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hp3m3 : f (3*n-3*k) = n+k := by
    apply evalStep (i := 3*n-3*k) step (by clear * - hk lo hi; omega) hp3m4 hp2m3 hp0p1 hp1p0 <;> (clear * - hk lo hi; omega)
  have hp4m3 : f (4*n-3*k) = 6*n-8*k := by
    apply evalStep (i := 4*n-3*k) step (by clear * - hk lo hi; omega) hp4m4 hp3m3 hp3m4 hp3m4 <;> (clear * - hk lo hi; omega)
  have hp0p5 : f (5*k) = 6*n-7*k := by
    apply evalStep (i := 5*k) step (by clear * - hk lo hi; omega) hp0p4 hm1p5 hp0p1 hp4m3 <;> (clear * - hk lo hi; omega)
  have hm5p9 : f (9*k-5*n) = 9*k-5*n := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hm6p10 : f (10*k-6*n) = 10*k-6*n := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hm5p10 : f (10*k-5*n) = n+k := by
    apply evalStep (i := 10*k-5*n) step (by clear * - hk lo hi; omega) hm5p9 hm6p10 hp0p1 hp1p0 <;> (clear * - hk lo hi; omega)
  have hm6p11 : f (11*k-6*n) = 11*k-6*n := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hm5p11 : f (11*k-5*n) = 10*k-5*n := by
    apply evalStep (i := 11*k-5*n) step (by clear * - hk lo hi; omega) hm5p10 hm6p11 hm6p10 hp1p0 <;> (clear * - hk lo hi; omega)
  have hm7p12 : f (12*k-7*n) = 12*k-7*n := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hm6p12 : f (12*k-6*n) = n+k := by
    apply evalStep (i := 12*k-6*n) step (by clear * - hk lo hi; omega) hm6p11 hm7p12 hp0p1 hp1p0 <;> (clear * - hk lo hi; omega)
  have hm5p12 : f (12*k-5*n) = 12*k-5*n := by
    apply evalStep (i := 12*k-5*n) step (by clear * - hk lo hi; omega) hm5p11 hm6p12 hp0p2 hm6p11 <;> (clear * - hk lo hi; omega)
  have hp1p5 : f (n+5*k) = 14*k-3*n := by
    apply evalStep (i := n+5*k) step (by clear * - hk lo hi; omega) hp1p4 hp0p5 hp1p3 hm5p12 <;> (clear * - hk lo hi; omega)
  have safety := (rec (n+6*k) (by clear * - hk lo hi; omega)).1
  rw [show n+6*k-k = n+5*k by clear * - hk lo hi; omega,hp1p5] at safety
  clear * - hk lo hi safety
  omega

set_option maxHeartbeats 6000000 in
theorem cell3 (n k : ℕ) (hk : 0 < k) (lo : 5*k < 3*n) (hi : 4*n < 7*k) : ¬ Immortal n k := by
  rintro ⟨f, init, rec⟩
  have step := fun i hi => (rec i hi).2.2
  have hp4m6 : f (4*n-6*k) = 4*n-6*k := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hp3m5 : f (3*n-5*k) = 3*n-5*k := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hp0p1 : f (k) = k := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hp1p0 : f (n) = n := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hp4m5 : f (4*n-5*k) = n+k := by
    apply evalStep (i := 4*n-5*k) step (by clear * - hk lo hi; omega) hp4m6 hp3m5 hp0p1 hp1p0 <;> (clear * - hk lo hi; omega)
  have hp3m4 : f (3*n-4*k) = 3*n-4*k := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hp4m4 : f (4*n-4*k) = 4*n-5*k := by
    apply evalStep (i := 4*n-4*k) step (by clear * - hk lo hi; omega) hp4m5 hp3m4 hp3m5 hp1p0 <;> (clear * - hk lo hi; omega)
  have hp2m3 : f (2*n-3*k) = 2*n-3*k := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hp3m3 : f (3*n-3*k) = n+k := by
    apply evalStep (i := 3*n-3*k) step (by clear * - hk lo hi; omega) hp3m4 hp2m3 hp0p1 hp1p0 <;> (clear * - hk lo hi; omega)
  have hm1p2 : f (2*k-n) = 2*k-n := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hp0p2 : f (2*k) = n+k := by
    apply evalStep (i := 2*k) step (by clear * - hk lo hi; omega) hp0p1 hm1p2 hp0p1 hp1p0 <;> (clear * - hk lo hi; omega)
  have hp4m3 : f (4*n-3*k) = 4*n-3*k := by
    apply evalStep (i := 4*n-3*k) step (by clear * - hk lo hi; omega) hp4m4 hp3m3 hp0p2 hp3m4 <;> (clear * - hk lo hi; omega)
  have hp2m2 : f (2*n-2*k) = 2*n-2*k := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hp3m2 : f (3*n-2*k) = 3*n-3*k := by
    apply evalStep (i := 3*n-2*k) step (by clear * - hk lo hi; omega) hp3m3 hp2m2 hp2m3 hp1p0 <;> (clear * - hk lo hi; omega)
  have hp1p1 : f (n+k) = n+k := by
    apply evalStep (i := n+k) step (by clear * - hk lo hi; omega) hp1p0 hp0p1 hp0p1 hp1p0 <;> (clear * - hk lo hi; omega)
  have hp4m2 : f (4*n-2*k) = n+2*k := by
    apply evalStep (i := 4*n-2*k) step (by clear * - hk lo hi; omega) hp4m3 hp3m2 hp0p1 hp1p1 <;> (clear * - hk lo hi; omega)
  have hp1m1 : f (n-k) = n-k := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hp2m1 : f (2*n-k) = n+k := by
    apply evalStep (i := 2*n-k) step (by clear * - hk lo hi; omega) hp2m2 hp1m1 hp0p1 hp1p0 <;> (clear * - hk lo hi; omega)
  have hp3m1 : f (3*n-k) = 3*n-k := by
    apply evalStep (i := 3*n-k) step (by clear * - hk lo hi; omega) hp3m2 hp2m1 hp0p2 hp2m2 <;> (clear * - hk lo hi; omega)
  have hp4m1 : f (4*n-k) = 2*n+k := by
    apply evalStep (i := 4*n-k) step (by clear * - hk lo hi; omega) hp4m2 hp3m1 hp3m3 hp1p0 <;> (clear * - hk lo hi; omega)
  have hp2p0 : f (2*n) = 2*n-k := by
    apply evalStep (i := 2*n) step (by clear * - hk lo hi; omega) hp2m1 hp1p0 hp1m1 hp1p0 <;> (clear * - hk lo hi; omega)
  have hp3p0 : f (3*n) = n+2*k := by
    apply evalStep (i := 3*n) step (by clear * - hk lo hi; omega) hp3m1 hp2p0 hp0p1 hp1p1 <;> (clear * - hk lo hi; omega)
  have hp4p0 : f (4*n) = 4*n-2*k := by
    apply evalStep (i := 4*n) step (by clear * - hk lo hi; omega) hp4m1 hp3p0 hp2m1 hp3m2 <;> (clear * - hk lo hi; omega)
  have hp2p1 : f (2*n+k) = 2*n+k := by
    apply evalStep (i := 2*n+k) step (by clear * - hk lo hi; omega) hp2p0 hp1p1 hp0p2 hp1p0 <;> (clear * - hk lo hi; omega)
  have hp3p1 : f (3*n+k) = 2*n+k := by
    apply evalStep (i := 3*n+k) step (by clear * - hk lo hi; omega) hp3p0 hp2p1 hp2m1 hp1p0 <;> (clear * - hk lo hi; omega)
  have hm1p3 : f (3*k-n) = 3*k-n := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hp0p3 : f (3*k) = 2*k := by
    apply evalStep (i := 3*k) step (by clear * - hk lo hi; omega) hp0p2 hm1p3 hm1p2 hp1p0 <;> (clear * - hk lo hi; omega)
  have hp4p1 : f (4*n+k) = 2*n+k := by
    apply evalStep (i := 4*n+k) step (by clear * - hk lo hi; omega) hp4p0 hp3p1 hp0p3 hp2p0 <;> (clear * - hk lo hi; omega)
  have hp1p2 : f (n+2*k) = 2*k := by
    apply evalStep (i := n+2*k) step (by clear * - hk lo hi; omega) hp1p1 hp0p2 hp0p1 hp0p1 <;> (clear * - hk lo hi; omega)
  have hp2p2 : f (2*n+2*k) = 2*n := by
    apply evalStep (i := 2*n+2*k) step (by clear * - hk lo hi; omega) hp2p1 hp1p2 hp0p1 hp2p0 <;> (clear * - hk lo hi; omega)
  have hp3p2 : f (3*n+2*k) = n+3*k := by
    apply evalStep (i := 3*n+2*k) step (by clear * - hk lo hi; omega) hp3p1 hp2p2 hp1p1 hp1p2 <;> (clear * - hk lo hi; omega)
  have hp4p2 : f (4*n+2*k) = 5*n := by
    apply evalStep (i := 4*n+2*k) step (by clear * - hk lo hi; omega) hp4p1 hp3p2 hp2p1 hp3m1 <;> (clear * - hk lo hi; omega)
  have hp1p3 : f (n+3*k) = 2*n+2*k := by
    apply evalStep (i := n+3*k) step (by clear * - hk lo hi; omega) hp1p2 hp0p3 hp1p1 hp1p1 <;> (clear * - hk lo hi; omega)
  have hp2p3 : f (2*n+3*k) = 3*k := by
    apply evalStep (i := 2*n+3*k) step (by clear * - hk lo hi; omega) hp2p2 hp1p3 hp0p3 hp0p1 <;> (clear * - hk lo hi; omega)
  have hp3p3 : f (3*n+3*k) = 3*n+k := by
    apply evalStep (i := 3*n+3*k) step (by clear * - hk lo hi; omega) hp3p2 hp2p3 hp2p0 hp3p0 <;> (clear * - hk lo hi; omega)
  have hp4p3 : f (4*n+3*k) = 5*k-n := by
    apply evalStep (i := 4*n+3*k) step (by clear * - hk lo hi; omega) hp4p2 hp3p3 hm1p3 hp1p2 <;> (clear * - hk lo hi; omega)
  have hm2p4 : f (4*k-2*n) = 4*k-2*n := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hm1p4 : f (4*k-n) = n+k := by
    apply evalStep (i := 4*k-n) step (by clear * - hk lo hi; omega) hm1p3 hm2p4 hp0p1 hp1p0 <;> (clear * - hk lo hi; omega)
  have hp0p4 : f (4*k) = 4*k := by
    apply evalStep (i := 4*k) step (by clear * - hk lo hi; omega) hp0p3 hm1p4 hp0p2 hm1p3 <;> (clear * - hk lo hi; omega)
  have hp1p4 : f (n+4*k) = 2*k := by
    apply evalStep (i := n+4*k) step (by clear * - hk lo hi; omega) hp1p3 hp0p4 hm1p2 hp1p0 <;> (clear * - hk lo hi; omega)
  have hp2p4 : f (2*n+4*k) = 4*n+k := by
    apply evalStep (i := 2*n+4*k) step (by clear * - hk lo hi; omega) hp2p3 hp1p4 hp2p1 hp2p2 <;> (clear * - hk lo hi; omega)
  have hp3p4 : f (3*n+4*k) = 5*k-n := by
    apply evalStep (i := 3*n+4*k) step (by clear * - hk lo hi; omega) hp3p3 hp2p4 hp0p3 hm1p3 <;> (clear * - hk lo hi; omega)
  have hp5m7 : f (5*n-7*k) = 5*n-7*k := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hp5m6 : f (5*n-6*k) = n+k := by
    apply evalStep (i := 5*n-6*k) step (by clear * - hk lo hi; omega) hp5m7 hp4m6 hp0p1 hp1p0 <;> (clear * - hk lo hi; omega)
  have hp5m5 : f (5*n-5*k) = 8*n-12*k := by
    apply evalStep (i := 5*n-5*k) step (by clear * - hk lo hi; omega) hp5m6 hp4m5 hp4m6 hp4m6 <;> (clear * - hk lo hi; omega)
  have hm3p6 : f (6*k-3*n) = 6*k-3*n := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hm4p7 : f (7*k-4*n) = 7*k-4*n := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hm3p7 : f (7*k-3*n) = n+k := by
    apply evalStep (i := 7*k-3*n) step (by clear * - hk lo hi; omega) hm3p6 hm4p7 hp0p1 hp1p0 <;> (clear * - hk lo hi; omega)
  have hm4p8 : f (8*k-4*n) = 8*k-4*n := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hm3p8 : f (8*k-3*n) = 7*k-3*n := by
    apply evalStep (i := 8*k-3*n) step (by clear * - hk lo hi; omega) hm3p7 hm4p8 hm4p7 hp1p0 <;> (clear * - hk lo hi; omega)
  have hp5m4 : f (5*n-4*k) = 8*k-2*n := by
    apply evalStep (i := 5*n-4*k) step (by clear * - hk lo hi; omega) hp5m5 hp4m4 hm3p8 hp1p1 <;> (clear * - hk lo hi; omega)
  have hp7m11 : f (7*n-11*k) = 7*n-11*k := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hp5m3 : f (5*n-3*k) = 8*n-11*k := by
    apply evalStep (i := 5*n-3*k) step (by clear * - hk lo hi; omega) hp5m4 hp4m3 hp7m11 hp1p0 <;> (clear * - hk lo hi; omega)
  have hm5p9 : f (9*k-5*n) = 9*k-5*n := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hm4p9 : f (9*k-4*n) = n+k := by
    apply evalStep (i := 9*k-4*n) step (by clear * - hk lo hi; omega) hm4p8 hm5p9 hp0p1 hp1p0 <;> (clear * - hk lo hi; omega)
  have hm3p9 : f (9*k-3*n) = 9*k-3*n := by
    apply evalStep (i := 9*k-3*n) step (by clear * - hk lo hi; omega) hm3p8 hm4p9 hp0p2 hm4p8 <;> (clear * - hk lo hi; omega)
  have hp5m2 : f (5*n-2*k) = n+4*k := by
    apply evalStep (i := 5*n-2*k) step (by clear * - hk lo hi; omega) hp5m3 hp4m2 hm3p9 hp4m4 <;> (clear * - hk lo hi; omega)
  have hp5m1 : f (5*n-k) = 4*n-2*k := by
    apply evalStep (i := 5*n-k) step (by clear * - hk lo hi; omega) hp5m2 hp4m1 hp4m5 hp3m2 <;> (clear * - hk lo hi; omega)
  have hp4p4 : f (4*n+4*k) = 8*n-4*k := by
    apply evalStep (i := 4*n+4*k) step (by clear * - hk lo hi; omega) hp4p3 hp3p4 hp5m1 hp5m1 <;> (clear * - hk lo hi; omega)
  have hm2p5 : f (5*k-2*n) = 5*k-2*n := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hm1p5 : f (5*k-n) = 4*k-n := by
    apply evalStep (i := 5*k-n) step (by clear * - hk lo hi; omega) hm1p4 hm2p5 hm2p4 hp1p0 <;> (clear * - hk lo hi; omega)
  have hp0p5 : f (5*k) = n+2*k := by
    apply evalStep (i := 5*k) step (by clear * - hk lo hi; omega) hp0p4 hm1p5 hp0p1 hp1p1 <;> (clear * - hk lo hi; omega)
  have hp1p5 : f (n+5*k) = 2*n+4*k := by
    apply evalStep (i := n+5*k) step (by clear * - hk lo hi; omega) hp1p4 hp0p5 hp1p3 hp0p3 <;> (clear * - hk lo hi; omega)
  have hp2p5 : f (2*n+5*k) = 5*k-2*n := by
    apply evalStep (i := 2*n+5*k) step (by clear * - hk lo hi; omega) hp2p4 hp1p5 hm2p4 hp0p1 <;> (clear * - hk lo hi; omega)
  have hp5p0 : f (5*n) = 4*k := by
    apply evalStep (i := 5*n) step (by clear * - hk lo hi; omega) hp5m1 hp4p0 hp1p2 hp1p2 <;> (clear * - hk lo hi; omega)
  have hp3p5 : f (3*n+5*k) = 4*n+2*k := by
    apply evalStep (i := 3*n+5*k) step (by clear * - hk lo hi; omega) hp3p4 hp2p5 hp4p0 hp5p0 <;> (clear * - hk lo hi; omega)
  have hp4p5 : f (4*n+5*k) = n+3*k := by
    apply evalStep (i := 4*n+5*k) step (by clear * - hk lo hi; omega) hp4p4 hp3p5 hm4p9 hp0p3 <;> (clear * - hk lo hi; omega)
  have hm2p6 : f (6*k-2*n) = n+k := by
    apply evalStep (i := 6*k-2*n) step (by clear * - hk lo hi; omega) hm2p5 hm3p6 hp0p1 hp1p0 <;> (clear * - hk lo hi; omega)
  have hm1p6 : f (6*k-n) = 6*k-n := by
    apply evalStep (i := 6*k-n) step (by clear * - hk lo hi; omega) hm1p5 hm2p6 hp0p2 hm2p5 <;> (clear * - hk lo hi; omega)
  have hp0p6 : f (6*k) = 2*n+k := by
    apply evalStep (i := 6*k) step (by clear * - hk lo hi; omega) hp0p5 hm1p6 hm1p4 hp1p0 <;> (clear * - hk lo hi; omega)
  have hp1p6 : f (n+6*k) = 6*k-2*n := by
    apply evalStep (i := n+6*k) step (by clear * - hk lo hi; omega) hp1p5 hp0p6 hm1p2 hm1p5 <;> (clear * - hk lo hi; omega)
  have hp2p6 : f (2*n+6*k) = 6*n-k := by
    apply evalStep (i := 2*n+6*k) step (by clear * - hk lo hi; omega) hp2p5 hp1p6 hp4p1 hp4p0 <;> (clear * - hk lo hi; omega)
  have hp3p6 : f (3*n+6*k) = 2*n+2*k := by
    apply evalStep (i := 3*n+6*k) step (by clear * - hk lo hi; omega) hp3p5 hp2p6 hm1p4 hm3p7 <;> (clear * - hk lo hi; omega)
  have hp4p6 : f (4*n+6*k) = 7*n+2*k := by
    apply evalStep (i := 4*n+6*k) step (by clear * - hk lo hi; omega) hp4p5 hp3p6 hp3p3 hp2p4 <;> (clear * - hk lo hi; omega)
  have safety := (rec (4*n+7*k) (by clear * - hk lo hi; omega)).1
  rw [show 4*n+7*k-k = 4*n+6*k by clear * - hk lo hi; omega,hp4p6] at safety
  clear * - hk lo hi safety
  omega

set_option maxHeartbeats 3000000 in
private theorem threeHalves (d : ℕ) (hd : 0 < d) : ¬ Immortal (3*d) (2*d) := by
  rintro ⟨f, init, rec⟩
  have step := fun i hi => (rec i hi).2.2
  have h2 : f (2*d) = 2*d := init _ (by clear * - hd; omega) (by clear * - hd; omega)
  have h1 : f (1*d) = 1*d := init _ (by clear * - hd; omega) (by clear * - hd; omega)
  have h3 : f (3*d) = 3*d := init _ (by clear * - hd; omega) (by clear * - hd; omega)
  have h4 : f (4*d) = 5*d := by
    apply evalStep (i := 4*d) step (by clear * - hd; omega) h2 h1 h2 h3 <;> (clear * - hd; omega)
  have h6 : f (6*d) = 4*d := by
    apply evalStep (i := 6*d) step (by clear * - hd; omega) h4 h3 h1 h3 <;> (clear * - hd; omega)
  have h5 : f (5*d) = 5*d := by
    apply evalStep (i := 5*d) step (by clear * - hd; omega) h3 h2 h2 h3 <;> (clear * - hd; omega)
  have h8 : f (8*d) = 8*d := by
    apply evalStep (i := 8*d) step (by clear * - hd; omega) h6 h5 h4 h3 <;> (clear * - hd; omega)
  have h7 : f (7*d) = 4*d := by
    apply evalStep (i := 7*d) step (by clear * - hd; omega) h5 h4 h2 h2 <;> (clear * - hd; omega)
  have h10 : f (10*d) = 6*d := by
    apply evalStep (i := 10*d) step (by clear * - hd; omega) h8 h7 h2 h6 <;> (clear * - hd; omega)
  have h9 : f (9*d) = 10*d := by
    apply evalStep (i := 9*d) step (by clear * - hd; omega) h7 h6 h5 h5 <;> (clear * - hd; omega)
  have h12 : f (12*d) = 6*d := by
    apply evalStep (i := 12*d) step (by clear * - hd; omega) h10 h9 h6 h2 <;> (clear * - hd; omega)
  have h11 : f (11*d) = 4*d := by
    apply evalStep (i := 11*d) step (by clear * - hd; omega) h9 h8 h1 h3 <;> (clear * - hd; omega)
  have h14 : f (14*d) = 14*d := by
    apply evalStep (i := 14*d) step (by clear * - hd; omega) h12 h11 h8 h10 <;> (clear * - hd; omega)
  have h13 : f (13*d) = 14*d := by
    apply evalStep (i := 13*d) step (by clear * - hd; omega) h11 h10 h9 h7 <;> (clear * - hd; omega)
  have h16 : f (16*d) = 4*d := by
    apply evalStep (i := 16*d) step (by clear * - hd; omega) h14 h13 h2 h2 <;> (clear * - hd; omega)
  have h15 : f (15*d) = 11*d := by
    apply evalStep (i := 15*d) step (by clear * - hd; omega) h13 h12 h1 h9 <;> (clear * - hd; omega)
  have h18 : f (18*d) = 18*d := by
    apply evalStep (i := 18*d) step (by clear * - hd; omega) h16 h15 h14 h7 <;> (clear * - hd; omega)
  have h17 : f (17*d) = 7*d := by
    apply evalStep (i := 17*d) step (by clear * - hd; omega) h15 h14 h6 h3 <;> (clear * - hd; omega)
  have h20 : f (20*d) = 16*d := by
    apply evalStep (i := 20*d) step (by clear * - hd; omega) h18 h17 h2 h13 <;> (clear * - hd; omega)
  have h19 : f (19*d) = 17*d := by
    apply evalStep (i := 19*d) step (by clear * - hd; omega) h17 h16 h12 h15 <;> (clear * - hd; omega)
  have h22 : f (22*d) = 9*d := by
    apply evalStep (i := 22*d) step (by clear * - hd; omega) h20 h19 h6 h5 <;> (clear * - hd; omega)
  have h21 : f (21*d) = 8*d := by
    apply evalStep (i := 21*d) step (by clear * - hd; omega) h19 h18 h4 h3 <;> (clear * - hd; omega)
  have h24 : f (24*d) = 15*d := by
    apply evalStep (i := 24*d) step (by clear * - hd; omega) h22 h21 h15 h16 <;> (clear * - hd; omega)
  have h23 : f (23*d) = 15*d := by
    apply evalStep (i := 23*d) step (by clear * - hd; omega) h21 h20 h15 h7 <;> (clear * - hd; omega)
  have h26 : f (26*d) = 8*d := by
    apply evalStep (i := 26*d) step (by clear * - hd; omega) h24 h23 h11 h11 <;> (clear * - hd; omega)
  have h25 : f (25*d) = 10*d := by
    apply evalStep (i := 25*d) step (by clear * - hd; omega) h23 h22 h10 h16 <;> (clear * - hd; omega)
  have h28 : f (28*d) = 34*d := by
    apply evalStep (i := 28*d) step (by clear * - hd; omega) h26 h25 h20 h18 <;> (clear * - hd; omega)
  have safety := (rec (30*d) (by clear * - hd; omega)).1
  rw [show 30*d-2*d = 28*d by omega,h28] at safety
  clear * - safety hd
  omega

set_option maxHeartbeats 3000000 in
private theorem fiveThirds (d : ℕ) (hd : 0 < d) : ¬ Immortal (5*d) (3*d) := by
  rintro ⟨f, init, rec⟩
  have step := fun i hi => (rec i hi).2.2
  have h5 : f (5*d) = 5*d := init _ (by clear * - hd; omega) (by clear * - hd; omega)
  have h3 : f (3*d) = 3*d := init _ (by clear * - hd; omega) (by clear * - hd; omega)
  have h8 : f (8*d) = 8*d := by
    apply evalStep (i := 8*d) step (by clear * - hd; omega) h5 h3 h3 h5 <;> (clear * - hd; omega)
  have h1 : f (1*d) = 1*d := init _ (by clear * - hd; omega) (by clear * - hd; omega)
  have h6 : f (6*d) = 8*d := by
    apply evalStep (i := 6*d) step (by clear * - hd; omega) h3 h1 h3 h5 <;> (clear * - hd; omega)
  have h11 : f (11*d) = 6*d := by
    apply evalStep (i := 11*d) step (by clear * - hd; omega) h8 h6 h3 h3 <;> (clear * - hd; omega)
  have h4 : f (4*d) = 4*d := init _ (by clear * - hd; omega) (by clear * - hd; omega)
  have h9 : f (9*d) = 6*d := by
    apply evalStep (i := 9*d) step (by clear * - hd; omega) h6 h4 h1 h5 <;> (clear * - hd; omega)
  have h14 : f (14*d) = 16*d := by
    apply evalStep (i := 14*d) step (by clear * - hd; omega) h11 h9 h8 h8 <;> (clear * - hd; omega)
  have h2 : f (2*d) = 2*d := init _ (by clear * - hd; omega) (by clear * - hd; omega)
  have h7 : f (7*d) = 8*d := by
    apply evalStep (i := 7*d) step (by clear * - hd; omega) h4 h2 h3 h5 <;> (clear * - hd; omega)
  have h12 : f (12*d) = 12*d := by
    apply evalStep (i := 12*d) step (by clear * - hd; omega) h9 h7 h6 h4 <;> (clear * - hd; omega)
  have h17 : f (17*d) = 6*d := by
    apply evalStep (i := 17*d) step (by clear * - hd; omega) h14 h12 h1 h5 <;> (clear * - hd; omega)
  have h10 : f (10*d) = 7*d := by
    apply evalStep (i := 10*d) step (by clear * - hd; omega) h7 h5 h2 h5 <;> (clear * - hd; omega)
  have h15 : f (15*d) = 11*d := by
    apply evalStep (i := 15*d) step (by clear * - hd; omega) h12 h10 h3 h8 <;> (clear * - hd; omega)
  have h20 : f (20*d) = 22*d := by
    apply evalStep (i := 20*d) step (by clear * - hd; omega) h17 h15 h14 h9 <;> (clear * - hd; omega)
  have h13 : f (13*d) = 13*d := by
    apply evalStep (i := 13*d) step (by clear * - hd; omega) h10 h8 h6 h5 <;> (clear * - hd; omega)
  have h18 : f (18*d) = 13*d := by
    apply evalStep (i := 18*d) step (by clear * - hd; omega) h15 h13 h7 h5 <;> (clear * - hd; omega)
  have h23 : f (23*d) = 8*d := by
    apply evalStep (i := 23*d) step (by clear * - hd; omega) h20 h18 h1 h10 <;> (clear * - hd; omega)
  have h16 : f (16*d) = 10*d := by
    apply evalStep (i := 16*d) step (by clear * - hd; omega) h13 h11 h3 h10 <;> (clear * - hd; omega)
  have h21 : f (21*d) = 14*d := by
    apply evalStep (i := 21*d) step (by clear * - hd; omega) h18 h16 h8 h11 <;> (clear * - hd; omega)
  have h26 : f (26*d) = 25*d := by
    apply evalStep (i := 26*d) step (by clear * - hd; omega) h23 h21 h18 h12 <;> (clear * - hd; omega)
  have h19 : f (19*d) = 9*d := by
    apply evalStep (i := 19*d) step (by clear * - hd; omega) h16 h14 h9 h3 <;> (clear * - hd; omega)
  have h24 : f (24*d) = 18*d := by
    apply evalStep (i := 24*d) step (by clear * - hd; omega) h21 h19 h10 h15 <;> (clear * - hd; omega)
  have h29 : f (29*d) = 10*d := by
    apply evalStep (i := 29*d) step (by clear * - hd; omega) h26 h24 h4 h11 <;> (clear * - hd; omega)
  have h22 : f (22*d) = 23*d := by
    apply evalStep (i := 22*d) step (by clear * - hd; omega) h19 h17 h13 h16 <;> (clear * - hd; omega)
  have h27 : f (27*d) = 10*d := by
    apply evalStep (i := 27*d) step (by clear * - hd; omega) h24 h22 h9 h4 <;> (clear * - hd; omega)
  have h32 : f (32*d) = 46*d := by
    apply evalStep (i := 32*d) step (by clear * - hd; omega) h29 h27 h22 h22 <;> (clear * - hd; omega)
  have safety := (rec (35*d) (by clear * - hd; omega)).1
  rw [show 35*d-3*d = 32*d by omega,h32] at safety
  clear * - safety hd
  omega

theorem mortality_left_of_seven_fourths (n k : ℕ) (hk : 0 < k) (lo : 3*k ≤ 2*n) (hi : 4*n < 7*k) :
    ¬ Immortal n k := by
  rcases eq_or_lt_of_le lo with eq | down
  · have a : n=3*(k/2) := by omega
    have b : k=2*(k/2) := by omega
    simpa only [←a,←b] using threeHalves (k/2) (by omega)
  by_cases l : 7*n < 11*k
  · exact cell1 n k hk down l
  by_cases r : 3*n < 5*k
  · exact cell2 n k hk (by omega) r
  by_cases e : 3*n = 5*k
  · have a : n=5*(k/3) := by omega
    have b : k=3*(k/3) := by omega
    simpa only [←a,←b] using fiveThirds (k/3) (by omega)
  exact cell3 n k hk (by omega) hi

end HofstadterMiddle

/-!
# Mortality on both sides of the Hofstadter ray n = 2k

For `7k ≤ 4n ≤ 9k` with `n ≠ 2k`, assume a surviving sequence and write
`n = 2k − d` or `2k + d`. Each line of the finite calculation below uses
four previously computed terms, corresponding to the two lags and the two
resulting lookup indices. Every index and value is a linear form in `k,d`.

Below the ray with `4d < k`, the recurrence forces `f(11k−3d)=13k−6d`,
which is at least `12k−3d`. At `k=4d` it forces `f(41d)=46d`.
Above the ray it forces `f(13k+5d)=16k+3d`, at least `14k+5d`.
These are upper bounds on the first failure index. A sequence can fail earlier.
-/

namespace HofstadterStrips

open OMA.S_oeis_a240821

private theorem evalStep {k n stop : ℕ} {f : ℕ → ℕ}
    (step : ∀ i, n < i → i < stop → f i = f (i-f (i-k)) + f (i-f (i-n)))
    {i a b x y A B X Y t : ℕ} (hni : n < i) (hst : i < stop)
    (ha : f a=A) (hb : f b=B) (hx : f x=X) (hy : f y=Y)
    (ia : i-k=a) (ib : i-n=b) (ix : i-A=x) (iy : i-B=y) (v : X+Y=t) : f i=t := by
  rw [step i hni hst,ia,ib,ha,hb,ix,iy,hx,hy,v]

set_option maxHeartbeats 4000000 in
theorem lower_obstruction (k d : ℕ) (hd : 0 < d) (hk : 4*d < k) (f : ℕ → ℕ)
    (init : ∀ i, 1 ≤ i → i ≤ 2*k-d → f i = i)
    (step : ∀ i, 2*k-d < i → i < 12*k-3*d → f i = f (i-f (i-k)) + f (i-f (i-(2*k-d)))) :
    f (11*k-3*d) = 13*k-6*d := by
  have h2_m3 : f (2*k-3*d) = 2*k-3*d := init _ (by clear * - hd hk; omega) (by clear * - hd hk; omega)
  have h1_m2 : f (k-2*d) = k-2*d := init _ (by clear * - hd hk; omega) (by clear * - hd hk; omega)
  have h1_0 : f (k) = k := init _ (by clear * - hd hk; omega) (by clear * - hd hk; omega)
  have h2_m1 : f (2*k-d) = 2*k-d := init _ (by clear * - hd hk; omega) (by clear * - hd hk; omega)
  have h3_m3 : f (3*k-3*d) = 3*k-d := by
    apply evalStep (i := 3*k-3*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h2_m3 h1_m2 h1_0 h2_m1 <;> (clear * - hd hk; omega)
  have h2_m2 : f (2*k-2*d) = 2*k-2*d := init _ (by clear * - hd hk; omega) (by clear * - hd hk; omega)
  have h4_m3 : f (4*k-3*d) = 3*k-3*d := by
    apply evalStep (i := 4*k-3*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h3_m3 h2_m2 h1_m2 h2_m1 <;> (clear * - hd hk; omega)
  have h1_m1 : f (k-d) = k-d := init _ (by clear * - hd hk; omega) (by clear * - hd hk; omega)
  have h3_m2 : f (3*k-2*d) = 3*k-d := by
    apply evalStep (i := 3*k-2*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h2_m2 h1_m1 h1_0 h2_m1 <;> (clear * - hd hk; omega)
  have h0_1 : f (d) = d := init _ (by clear * - hd hk; omega) (by clear * - hd hk; omega)
  have h2_0 : f (2*k) = 3*k-d := by
    apply evalStep (i := 2*k) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h1_0 h0_1 h1_0 h2_m1 <;> (clear * - hd hk; omega)
  have h5_m3 : f (5*k-3*d) = 5*k-3*d := by
    apply evalStep (i := 5*k-3*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h4_m3 h3_m2 h2_0 h2_m2 <;> (clear * - hd hk; omega)
  have h4_m2 : f (4*k-2*d) = 3*k-2*d := by
    apply evalStep (i := 4*k-2*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h3_m2 h2_m1 h1_m1 h2_m1 <;> (clear * - hd hk; omega)
  have h3_m1 : f (3*k-d) = 3*k-d := by
    apply evalStep (i := 3*k-d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h2_m1 h1_0 h1_0 h2_m1 <;> (clear * - hd hk; omega)
  have h6_m3 : f (6*k-3*d) = 4*k-d := by
    apply evalStep (i := 6*k-3*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h5_m3 h4_m2 h1_0 h3_m1 <;> (clear * - hd hk; omega)
  have h5_m2 : f (5*k-2*d) = 5*k-2*d := by
    apply evalStep (i := 5*k-2*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h4_m2 h3_m1 h2_0 h2_m1 <;> (clear * - hd hk; omega)
  have h7_m3 : f (7*k-3*d) = 5*k-2*d := by
    apply evalStep (i := 7*k-3*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h6_m3 h5_m2 h3_m2 h2_m1 <;> (clear * - hd hk; omega)
  have h4_m1 : f (4*k-d) = 2*k := by
    apply evalStep (i := 4*k-d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h3_m1 h2_0 h1_0 h1_0 <;> (clear * - hd hk; omega)
  have h6_m2 : f (6*k-2*d) = 4*k-2*d := by
    apply evalStep (i := 6*k-2*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h5_m2 h4_m1 h1_0 h4_m2 <;> (clear * - hd hk; omega)
  have h8_m3 : f (8*k-3*d) = 5*k-d := by
    apply evalStep (i := 8*k-3*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h7_m3 h6_m2 h3_m1 h4_m1 <;> (clear * - hd hk; omega)
  have h1_1 : f (k+d) = k+d := init _ (by clear * - hd hk; omega) (by clear * - hd hk; omega)
  have h3_0 : f (3*k) = 2*k := by
    apply evalStep (i := 3*k) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h2_0 h1_1 h0_1 h2_m1 <;> (clear * - hd hk; omega)
  have h5_m1 : f (5*k-d) = 6*k-2*d := by
    apply evalStep (i := 5*k-d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h4_m1 h3_0 h3_m1 h3_m1 <;> (clear * - hd hk; omega)
  have h7_m2 : f (7*k-2*d) = 3*k := by
    apply evalStep (i := 7*k-2*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h6_m2 h5_m1 h3_0 h1_0 <;> (clear * - hd hk; omega)
  have h9_m3 : f (9*k-3*d) = 7*k-3*d := by
    apply evalStep (i := 9*k-3*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h8_m3 h7_m2 h4_m2 h6_m3 <;> (clear * - hd hk; omega)
  have h0_2 : f (2*d) = 2*d := init _ (by clear * - hd hk; omega) (by clear * - hd hk; omega)
  have h2_1 : f (2*k+d) = 3*k-d := by
    apply evalStep (i := 2*k+d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h1_1 h0_2 h1_0 h2_m1 <;> (clear * - hd hk; omega)
  have h4_0 : f (4*k) = 4*k := by
    apply evalStep (i := 4*k) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h3_0 h2_1 h2_0 h1_1 <;> (clear * - hd hk; omega)
  have h6_m1 : f (6*k-d) = 2*k := by
    apply evalStep (i := 6*k-d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h5_m1 h4_0 h0_1 h2_m1 <;> (clear * - hd hk; omega)
  have h8_m2 : f (8*k-2*d) = 9*k-4*d := by
    apply evalStep (i := 8*k-2*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h7_m2 h6_m1 h5_m2 h6_m2 <;> (clear * - hd hk; omega)
  have h10_m3 : f (10*k-3*d) = 3*k+d := by
    apply evalStep (i := 10*k-3*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h9_m3 h8_m2 h3_0 h1_1 <;> (clear * - hd hk; omega)
  have h1_2 : f (k+2*d) = k+2*d := init _ (by clear * - hd hk; omega) (by clear * - hd hk; omega)
  have h3_1 : f (3*k+d) = 2*k+d := by
    apply evalStep (i := 3*k+d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h2_1 h1_2 h0_2 h2_m1 <;> (clear * - hd hk; omega)
  have h5_0 : f (5*k) = 4*k-d := by
    apply evalStep (i := 5*k) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h4_0 h3_1 h1_0 h3_m1 <;> (clear * - hd hk; omega)
  have h7_m1 : f (7*k-d) = 8*k-2*d := by
    apply evalStep (i := 7*k-d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h6_m1 h5_0 h5_m1 h3_0 <;> (clear * - hd hk; omega)
  have h9_m2 : f (9*k-2*d) = k+2*d := by
    apply evalStep (i := 9*k-2*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h8_m2 h7_m1 h0_2 h1_0 <;> (clear * - hd hk; omega)
  have h2_m4 : f (2*k-4*d) = 2*k-4*d := init _ (by clear * - hd hk; omega) (by clear * - hd hk; omega)
  have h1_m3 : f (k-3*d) = k-3*d := init _ (by clear * - hd hk; omega) (by clear * - hd hk; omega)
  have h3_m4 : f (3*k-4*d) = 3*k-d := by
    apply evalStep (i := 3*k-4*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h2_m4 h1_m3 h1_0 h2_m1 <;> (clear * - hd hk; omega)
  have h4_m4 : f (4*k-4*d) = 3*k-4*d := by
    apply evalStep (i := 4*k-4*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h3_m4 h2_m3 h1_m3 h2_m1 <;> (clear * - hd hk; omega)
  have h5_m4 : f (5*k-4*d) = 5*k-4*d := by
    apply evalStep (i := 5*k-4*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h4_m4 h3_m3 h2_0 h2_m3 <;> (clear * - hd hk; omega)
  have h6_m4 : f (6*k-4*d) = 4*k-d := by
    apply evalStep (i := 6*k-4*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h5_m4 h4_m3 h1_0 h3_m1 <;> (clear * - hd hk; omega)
  have h7_m4 : f (7*k-4*d) = 5*k-2*d := by
    apply evalStep (i := 7*k-4*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h6_m4 h5_m3 h3_m3 h2_m1 <;> (clear * - hd hk; omega)
  have h8_m4 : f (8*k-4*d) = 6*k-4*d := by
    apply evalStep (i := 8*k-4*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h7_m4 h6_m3 h3_m2 h4_m3 <;> (clear * - hd hk; omega)
  have h2_m5 : f (2*k-5*d) = 2*k-5*d := init _ (by clear * - hd hk; omega) (by clear * - hd hk; omega)
  have h1_m4 : f (k-4*d) = k-4*d := init _ (by clear * - hd hk; omega) (by clear * - hd hk; omega)
  have h3_m5 : f (3*k-5*d) = 3*k-d := by
    apply evalStep (i := 3*k-5*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h2_m5 h1_m4 h1_0 h2_m1 <;> (clear * - hd hk; omega)
  have h4_m5 : f (4*k-5*d) = 3*k-5*d := by
    apply evalStep (i := 4*k-5*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h3_m5 h2_m4 h1_m4 h2_m1 <;> (clear * - hd hk; omega)
  have h5_m5 : f (5*k-5*d) = 5*k-5*d := by
    apply evalStep (i := 5*k-5*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h4_m5 h3_m4 h2_0 h2_m4 <;> (clear * - hd hk; omega)
  have h6_m5 : f (6*k-5*d) = 4*k-d := by
    apply evalStep (i := 6*k-5*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h5_m5 h4_m4 h1_0 h3_m1 <;> (clear * - hd hk; omega)
  have h7_m5 : f (7*k-5*d) = 5*k-2*d := by
    apply evalStep (i := 7*k-5*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h6_m5 h5_m4 h3_m4 h2_m1 <;> (clear * - hd hk; omega)
  have h8_m5 : f (8*k-5*d) = 6*k-5*d := by
    apply evalStep (i := 8*k-5*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h7_m5 h6_m4 h3_m3 h4_m4 <;> (clear * - hd hk; omega)
  have h9_m5 : f (9*k-5*d) = 5*k-3*d := by
    apply evalStep (i := 9*k-5*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h8_m5 h7_m4 h3_0 h4_m3 <;> (clear * - hd hk; omega)
  have h10_m5 : f (10*k-5*d) = 7*k-2*d := by
    apply evalStep (i := 10*k-5*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h9_m5 h8_m4 h5_m2 h4_m1 <;> (clear * - hd hk; omega)
  have h11_m3 : f (11*k-3*d) = 13*k-6*d := by
    apply evalStep (i := 11*k-3*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h10_m3 h9_m2 h8_m4 h10_m5 <;> (clear * - hd hk; omega)
  exact h11_m3

theorem lower_mortal (k d : ℕ) (hd : 0 < d) (hk : 4*d < k) : ¬ Immortal (2*k-d) k := by
  rintro ⟨f, init, rec⟩
  have bad := lower_obstruction k d hd hk f init (fun i hi _ => (rec i hi).2.2)
  have safety := (rec (12*k-3*d) (by omega)).1
  rw [show 12*k-3*d-k = 11*k-3*d by omega,bad] at safety
  omega

set_option maxHeartbeats 4000000 in
theorem upper_obstruction (k d : ℕ) (hd : 0 < d) (hk : 4*d ≤ k) (f : ℕ → ℕ)
    (init : ∀ i, 1 ≤ i → i ≤ 2*k+d → f i = i)
    (step : ∀ i, 2*k+d < i → i < 14*k+5*d → f i = f (i-f (i-k)) + f (i-f (i-(2*k+d)))) :
    f (13*k+5*d) = 16*k+3*d := by
  have h1_5 : f (k+5*d) = k+5*d := init _ (by clear * - hd hk; omega) (by clear * - hd hk; omega)
  have h0_4 : f (4*d) = 4*d := init _ (by clear * - hd hk; omega) (by clear * - hd hk; omega)
  have h1_0 : f (k) = k := init _ (by clear * - hd hk; omega) (by clear * - hd hk; omega)
  have h2_1 : f (2*k+d) = 2*k+d := init _ (by clear * - hd hk; omega) (by clear * - hd hk; omega)
  have h2_5 : f (2*k+5*d) = 3*k+d := by
    apply evalStep (i := 2*k+5*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h1_5 h0_4 h1_0 h2_1 <;> (clear * - hd hk; omega)
  have h1_4 : f (k+4*d) = k+4*d := init _ (by clear * - hd hk; omega) (by clear * - hd hk; omega)
  have h3_5 : f (3*k+5*d) = 2*k+5*d := by
    apply evalStep (i := 3*k+5*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h2_5 h1_4 h0_4 h2_1 <;> (clear * - hd hk; omega)
  have h0_3 : f (3*d) = 3*d := init _ (by clear * - hd hk; omega) (by clear * - hd hk; omega)
  have h2_4 : f (2*k+4*d) = 3*k+d := by
    apply evalStep (i := 2*k+4*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h1_4 h0_3 h1_0 h2_1 <;> (clear * - hd hk; omega)
  have h2_0 : f (2*k) = 2*k := init _ (by clear * - hd hk; omega) (by clear * - hd hk; omega)
  have h4_5 : f (4*k+5*d) = 3*k+4*d := by
    apply evalStep (i := 4*k+5*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h3_5 h2_4 h2_0 h1_4 <;> (clear * - hd hk; omega)
  have h1_3 : f (k+3*d) = k+3*d := init _ (by clear * - hd hk; omega) (by clear * - hd hk; omega)
  have h3_4 : f (3*k+4*d) = 2*k+4*d := by
    apply evalStep (i := 3*k+4*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h2_4 h1_3 h0_3 h2_1 <;> (clear * - hd hk; omega)
  have h3_1 : f (3*k+d) = 3*k+d := by
    apply evalStep (i := 3*k+d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h2_1 h1_0 h1_0 h2_1 <;> (clear * - hd hk; omega)
  have h5_5 : f (5*k+5*d) = 5*k+2*d := by
    apply evalStep (i := 5*k+5*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h4_5 h3_4 h2_1 h3_1 <;> (clear * - hd hk; omega)
  have h0_2 : f (2*d) = 2*d := init _ (by clear * - hd hk; omega) (by clear * - hd hk; omega)
  have h2_3 : f (2*k+3*d) = 3*k+d := by
    apply evalStep (i := 2*k+3*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h1_3 h0_2 h1_0 h2_1 <;> (clear * - hd hk; omega)
  have h4_4 : f (4*k+4*d) = 3*k+3*d := by
    apply evalStep (i := 4*k+4*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h3_4 h2_3 h2_0 h1_3 <;> (clear * - hd hk; omega)
  have h1_2 : f (k+2*d) = k+2*d := init _ (by clear * - hd hk; omega) (by clear * - hd hk; omega)
  have h0_1 : f (d) = d := init _ (by clear * - hd hk; omega) (by clear * - hd hk; omega)
  have h2_2 : f (2*k+2*d) = 3*k+d := by
    apply evalStep (i := 2*k+2*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h1_2 h0_1 h1_0 h2_1 <;> (clear * - hd hk; omega)
  have h1_1 : f (k+d) = k+d := init _ (by clear * - hd hk; omega) (by clear * - hd hk; omega)
  have h3_2 : f (3*k+2*d) = 2*k+2*d := by
    apply evalStep (i := 3*k+2*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h2_2 h1_1 h0_1 h2_1 <;> (clear * - hd hk; omega)
  have h6_5 : f (6*k+5*d) = 3*k+5*d := by
    apply evalStep (i := 6*k+5*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h5_5 h4_4 h1_3 h3_2 <;> (clear * - hd hk; omega)
  have h3_3 : f (3*k+3*d) = 2*k+3*d := by
    apply evalStep (i := 3*k+3*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h2_3 h1_2 h0_2 h2_1 <;> (clear * - hd hk; omega)
  have h5_4 : f (5*k+4*d) = 5*k+2*d := by
    apply evalStep (i := 5*k+4*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h4_4 h3_3 h2_1 h3_1 <;> (clear * - hd hk; omega)
  have h1_m1 : f (k-d) = k-d := init _ (by clear * - hd hk; omega) (by clear * - hd hk; omega)
  have h3_0 : f (3*k) = 3*k+d := by
    apply evalStep (i := 3*k) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h2_0 h1_m1 h1_0 h2_1 <;> (clear * - hd hk; omega)
  have h2_m1 : f (2*k-d) = 2*k-d := init _ (by clear * - hd hk; omega) (by clear * - hd hk; omega)
  have h4_0 : f (4*k) = 3*k := by
    apply evalStep (i := 4*k) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h3_0 h2_m1 h1_m1 h2_1 <;> (clear * - hd hk; omega)
  have h7_5 : f (7*k+5*d) = 6*k+d := by
    apply evalStep (i := 7*k+5*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h6_5 h5_4 h4_0 h2_3 <;> (clear * - hd hk; omega)
  have h4_3 : f (4*k+3*d) = 3*k+2*d := by
    apply evalStep (i := 4*k+3*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h3_3 h2_2 h2_0 h1_2 <;> (clear * - hd hk; omega)
  have h6_4 : f (6*k+4*d) = 3*k+4*d := by
    apply evalStep (i := 6*k+4*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h5_4 h4_3 h1_2 h3_2 <;> (clear * - hd hk; omega)
  have h4_1 : f (4*k+d) = 3*k+d := by
    apply evalStep (i := 4*k+d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h3_1 h2_0 h1_0 h2_1 <;> (clear * - hd hk; omega)
  have h5_1 : f (5*k+d) = 4*k := by
    apply evalStep (i := 5*k+d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h4_1 h3_0 h2_0 h2_0 <;> (clear * - hd hk; omega)
  have h8_5 : f (8*k+5*d) = 7*k+d := by
    apply evalStep (i := 8*k+5*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h7_5 h6_4 h2_4 h5_1 <;> (clear * - hd hk; omega)
  have h5_3 : f (5*k+3*d) = 5*k+2*d := by
    apply evalStep (i := 5*k+3*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h4_3 h3_2 h2_1 h3_1 <;> (clear * - hd hk; omega)
  have h7_4 : f (7*k+4*d) = 6*k+d := by
    apply evalStep (i := 7*k+4*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h6_4 h5_3 h4_0 h2_2 <;> (clear * - hd hk; omega)
  have h9_5 : f (9*k+5*d) = 5*k+5*d := by
    apply evalStep (i := 9*k+5*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h8_5 h7_4 h2_4 h3_4 <;> (clear * - hd hk; omega)
  have h4_2 : f (4*k+2*d) = 4*k+d := by
    apply evalStep (i := 4*k+2*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h3_2 h2_1 h2_0 h2_1 <;> (clear * - hd hk; omega)
  have h6_3 : f (6*k+3*d) = 4*k+2*d := by
    apply evalStep (i := 6*k+3*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h5_3 h4_2 h1_1 h2_2 <;> (clear * - hd hk; omega)
  have h8_4 : f (8*k+4*d) = 7*k+2*d := by
    apply evalStep (i := 8*k+4*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h7_4 h6_3 h2_3 h4_2 <;> (clear * - hd hk; omega)
  have h1_m2 : f (k-2*d) = k-2*d := init _ (by clear * - hd hk; omega) (by clear * - hd hk; omega)
  have h3_m1 : f (3*k-d) = 3*k+d := by
    apply evalStep (i := 3*k-d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h2_m1 h1_m2 h1_0 h2_1 <;> (clear * - hd hk; omega)
  have h5_0 : f (5*k) = 4*k-d := by
    apply evalStep (i := 5*k) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h4_0 h3_m1 h2_0 h2_m1 <;> (clear * - hd hk; omega)
  have h10_5 : f (10*k+5*d) = 6*k+2*d := by
    apply evalStep (i := 10*k+5*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h9_5 h8_4 h5_0 h3_3 <;> (clear * - hd hk; omega)
  have h5_2 : f (5*k+2*d) = 3*k+2*d := by
    apply evalStep (i := 5*k+2*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h4_2 h3_1 h1_1 h2_1 <;> (clear * - hd hk; omega)
  have h7_3 : f (7*k+3*d) = 6*k+2*d := by
    apply evalStep (i := 7*k+3*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h6_3 h5_2 h3_1 h4_1 <;> (clear * - hd hk; omega)
  have h9_4 : f (9*k+4*d) = 5*k+3*d := by
    apply evalStep (i := 9*k+4*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h8_4 h7_3 h2_2 h3_2 <;> (clear * - hd hk; omega)
  have h6_2 : f (6*k+2*d) = 6*k+2*d := by
    apply evalStep (i := 6*k+2*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h5_2 h4_1 h3_0 h3_1 <;> (clear * - hd hk; omega)
  have h11_5 : f (11*k+5*d) = 11*k+4*d := by
    apply evalStep (i := 11*k+5*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h10_5 h9_4 h5_3 h6_2 <;> (clear * - hd hk; omega)
  have h8_3 : f (8*k+3*d) = 4*k+2*d := by
    apply evalStep (i := 8*k+3*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h7_3 h6_2 h2_1 h2_1 <;> (clear * - hd hk; omega)
  have h10_4 : f (10*k+4*d) = 10*k+2*d := by
    apply evalStep (i := 10*k+4*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h9_4 h8_3 h5_1 h6_2 <;> (clear * - hd hk; omega)
  have h12_5 : f (12*k+5*d) = 4*k+2*d := by
    apply evalStep (i := 12*k+5*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h11_5 h10_4 h1_1 h2_3 <;> (clear * - hd hk; omega)
  have h7_2 : f (7*k+2*d) = 3*k+2*d := by
    apply evalStep (i := 7*k+2*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h6_2 h5_1 h1_0 h3_2 <;> (clear * - hd hk; omega)
  have h6_1 : f (6*k+d) = 5*k+2*d := by
    apply evalStep (i := 6*k+d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h5_1 h4_0 h2_1 h3_1 <;> (clear * - hd hk; omega)
  have h9_3 : f (9*k+3*d) = 9*k+2*d := by
    apply evalStep (i := 9*k+3*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h8_3 h7_2 h5_1 h6_1 <;> (clear * - hd hk; omega)
  have h11_4 : f (11*k+4*d) = 4*k+3*d := by
    apply evalStep (i := 11*k+4*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h10_4 h9_3 h1_2 h2_2 <;> (clear * - hd hk; omega)
  have h8_2 : f (8*k+2*d) = 7*k := by
    apply evalStep (i := 8*k+2*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h7_2 h6_1 h5_0 h3_0 <;> (clear * - hd hk; omega)
  have h7_1 : f (7*k+d) = 4*k+d := by
    apply evalStep (i := 7*k+d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h6_1 h5_0 h2_m1 h3_2 <;> (clear * - hd hk; omega)
  have h9_2 : f (9*k+2*d) = 7*k+d := by
    apply evalStep (i := 9*k+2*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h8_2 h7_1 h2_2 h5_1 <;> (clear * - hd hk; omega)
  have h13_5 : f (13*k+5*d) = 16*k+3*d := by
    apply evalStep (i := 13*k+5*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h12_5 h11_4 h9_3 h9_2 <;> (clear * - hd hk; omega)
  exact h13_5

theorem upper_mortal (k d : ℕ) (hd : 0 < d) (hk : 4*d ≤ k) : ¬ Immortal (2*k+d) k := by
  rintro ⟨f, init, rec⟩
  have bad := upper_obstruction k d hd hk f init (fun i hi _ => (rec i hi).2.2)
  have safety := (rec (14*k+5*d) (by omega)).1
  rw [show 14*k+5*d-k = 13*k+5*d by omega,bad] at safety
  omega


set_option maxHeartbeats 4000000 in
theorem lower_boundary_obstruction (d : ℕ) (hd : 0 < d) (f : ℕ → ℕ)
    (init : ∀ i, 1 ≤ i → i ≤ 7*d → f i=i)
    (step : ∀ i, 7*d < i → i < 45*d → f i = f (i-f (i-4*d)) + f (i-f (i-7*d))) :
    f (41*d) = 46*d := by
  have h5 : f (5*d) = 5*d := init _ (by clear * - hd; omega) (by clear * - hd; omega)
  have h2 : f (2*d) = 2*d := init _ (by clear * - hd; omega) (by clear * - hd; omega)
  have h4 : f (4*d) = 4*d := init _ (by clear * - hd; omega) (by clear * - hd; omega)
  have h7 : f (7*d) = 7*d := init _ (by clear * - hd; omega) (by clear * - hd; omega)
  have h9 : f (9*d) = 11*d := by
    apply evalStep (i := 9*d) step (by clear * - hd; omega) (by clear * - hd; omega) h5 h2 h4 h7 <;> (clear * - hd; omega)
  have h6 : f (6*d) = 6*d := init _ (by clear * - hd; omega) (by clear * - hd; omega)
  have h13 : f (13*d) = 9*d := by
    apply evalStep (i := 13*d) step (by clear * - hd; omega) (by clear * - hd; omega) h9 h6 h2 h7 <;> (clear * - hd; omega)
  have h3 : f (3*d) = 3*d := init _ (by clear * - hd; omega) (by clear * - hd; omega)
  have h10 : f (10*d) = 11*d := by
    apply evalStep (i := 10*d) step (by clear * - hd; omega) (by clear * - hd; omega) h6 h3 h4 h7 <;> (clear * - hd; omega)
  have h1 : f (1*d) = 1*d := init _ (by clear * - hd; omega) (by clear * - hd; omega)
  have h8 : f (8*d) = 11*d := by
    apply evalStep (i := 8*d) step (by clear * - hd; omega) (by clear * - hd; omega) h4 h1 h4 h7 <;> (clear * - hd; omega)
  have h17 : f (17*d) = 17*d := by
    apply evalStep (i := 17*d) step (by clear * - hd; omega) (by clear * - hd; omega) h13 h10 h8 h6 <;> (clear * - hd; omega)
  have h14 : f (14*d) = 10*d := by
    apply evalStep (i := 14*d) step (by clear * - hd; omega) (by clear * - hd; omega) h10 h7 h3 h7 <;> (clear * - hd; omega)
  have h11 : f (11*d) = 11*d := by
    apply evalStep (i := 11*d) step (by clear * - hd; omega) (by clear * - hd; omega) h7 h4 h4 h7 <;> (clear * - hd; omega)
  have h21 : f (21*d) = 15*d := by
    apply evalStep (i := 21*d) step (by clear * - hd; omega) (by clear * - hd; omega) h17 h14 h4 h11 <;> (clear * - hd; omega)
  have h18 : f (18*d) = 18*d := by
    apply evalStep (i := 18*d) step (by clear * - hd; omega) (by clear * - hd; omega) h14 h11 h8 h7 <;> (clear * - hd; omega)
  have h25 : f (25*d) = 18*d := by
    apply evalStep (i := 25*d) step (by clear * - hd; omega) (by clear * - hd; omega) h21 h18 h10 h7 <;> (clear * - hd; omega)
  have h15 : f (15*d) = 8*d := by
    apply evalStep (i := 15*d) step (by clear * - hd; omega) (by clear * - hd; omega) h11 h8 h4 h4 <;> (clear * - hd; omega)
  have h22 : f (22*d) = 14*d := by
    apply evalStep (i := 22*d) step (by clear * - hd; omega) (by clear * - hd; omega) h18 h15 h4 h14 <;> (clear * - hd; omega)
  have h29 : f (29*d) = 19*d := by
    apply evalStep (i := 29*d) step (by clear * - hd; omega) (by clear * - hd; omega) h25 h22 h11 h15 <;> (clear * - hd; omega)
  have h12 : f (12*d) = 8*d := by
    apply evalStep (i := 12*d) step (by clear * - hd; omega) (by clear * - hd; omega) h8 h5 h1 h7 <;> (clear * - hd; omega)
  have h19 : f (19*d) = 22*d := by
    apply evalStep (i := 19*d) step (by clear * - hd; omega) (by clear * - hd; omega) h15 h12 h11 h11 <;> (clear * - hd; omega)
  have h26 : f (26*d) = 12*d := by
    apply evalStep (i := 26*d) step (by clear * - hd; omega) (by clear * - hd; omega) h22 h19 h12 h4 <;> (clear * - hd; omega)
  have h33 : f (33*d) = 25*d := by
    apply evalStep (i := 33*d) step (by clear * - hd; omega) (by clear * - hd; omega) h29 h26 h14 h21 <;> (clear * - hd; omega)
  have h16 : f (16*d) = 16*d := by
    apply evalStep (i := 16*d) step (by clear * - hd; omega) (by clear * - hd; omega) h12 h9 h8 h5 <;> (clear * - hd; omega)
  have h23 : f (23*d) = 8*d := by
    apply evalStep (i := 23*d) step (by clear * - hd; omega) (by clear * - hd; omega) h19 h16 h1 h7 <;> (clear * - hd; omega)
  have h30 : f (30*d) = 32*d := by
    apply evalStep (i := 30*d) step (by clear * - hd; omega) (by clear * - hd; omega) h26 h23 h18 h22 <;> (clear * - hd; omega)
  have h37 : f (37*d) = 13*d := by
    apply evalStep (i := 37*d) step (by clear * - hd; omega) (by clear * - hd; omega) h33 h30 h12 h5 <;> (clear * - hd; omega)
  have h20 : f (20*d) = 15*d := by
    apply evalStep (i := 20*d) step (by clear * - hd; omega) (by clear * - hd; omega) h16 h13 h4 h11 <;> (clear * - hd; omega)
  have h27 : f (27*d) = 30*d := by
    apply evalStep (i := 27*d) step (by clear * - hd; omega) (by clear * - hd; omega) h23 h20 h19 h12 <;> (clear * - hd; omega)
  have h34 : f (34*d) = 6*d := by
    apply evalStep (i := 34*d) step (by clear * - hd; omega) (by clear * - hd; omega) h30 h27 h2 h4 <;> (clear * - hd; omega)
  have h24 : f (24*d) = 18*d := by
    apply evalStep (i := 24*d) step (by clear * - hd; omega) (by clear * - hd; omega) h20 h17 h9 h7 <;> (clear * - hd; omega)
  have h28 : f (28*d) = 20*d := by
    apply evalStep (i := 28*d) step (by clear * - hd; omega) (by clear * - hd; omega) h24 h21 h10 h13 <;> (clear * - hd; omega)
  have h31 : f (31*d) = 10*d := by
    apply evalStep (i := 31*d) step (by clear * - hd; omega) (by clear * - hd; omega) h27 h24 h1 h13 <;> (clear * - hd; omega)
  have h35 : f (35*d) = 26*d := by
    apply evalStep (i := 35*d) step (by clear * - hd; omega) (by clear * - hd; omega) h31 h28 h25 h15 <;> (clear * - hd; omega)
  have h41 : f (41*d) = 46*d := by
    apply evalStep (i := 41*d) step (by clear * - hd; omega) (by clear * - hd; omega) h37 h34 h28 h35 <;> (clear * - hd; omega)
  exact h41

theorem lower_boundary_mortal (d : ℕ) (hd : 0 < d) : ¬ Immortal (7*d) (4*d) := by
  rintro ⟨f, init, rec⟩
  have bad := lower_boundary_obstruction d hd f init (fun i hi _ => (rec i hi).2.2)
  have safety := (rec (45*d) (by omega)).1
  rw [show 45*d-4*d = 41*d by omega,bad] at safety
  omega

theorem mortality_near_two (n k : ℕ) (hk : 0 < k) (lo : 7*k ≤ 4*n) (hi : 4*n ≤ 9*k)
    (off : n ≠ 2*k) : ¬ Immortal n k := by
  rcases lt_or_gt_of_ne off with below | above
  · let d := 2*k-n
    have hd : 0 < d := by dsimp [d]; omega
    have hn : n = 2*k-d := by dsimp [d]; omega
    have kl : 4*d ≤ k := by dsimp [d]; omega
    obtain eq | lt := eq_or_lt_of_le kl
    · have e : n = 7*d := by omega
      rw [e, ← eq]
      exact lower_boundary_mortal d hd
    · rw [hn]
      exact lower_mortal k d hd lt
  · let d := n-2*k
    have hd : 0 < d := by dsimp [d]; omega
    have hn : n = 2*k+d := by dsimp [d]; omega
    have kl : 4*d ≤ k := by dsimp [d]; omega
    rw [hn]
    exact upper_mortal k d hd kl


end HofstadterStrips

-- ===== Copied: HofstadterMortality namespace from OMAReductions oeis-a240821.R3 (lines 12-957) =====
namespace HofstadterMortality

open OMA.S_oeis_a240821

/-- Extend a proposed infinite trajectory to integers to describe a finite collection of indices affine in both parameters. -/
private theorem extendTrajectory {n k : ℕ} (hk : k ≤ n) (h : Immortal n k) :
    ∃ F : ℤ → ℤ, (∀ i : ℤ, 1 ≤ i → i ≤ n → F i = i) ∧
      (∀ i : ℤ, n < i → F (i-k) < i ∧ F (i-n) < i ∧ F i = F (i-F (i-k)) + F (i-F (i-n))) := by
  obtain ⟨f, init, step⟩ := h
  let F (i : ℤ) : ℤ := f i.toNat
  refine ⟨F, ?_, ?_⟩
  · intro i lo hi
    have eq := init i.toNat (by omega) (by omega)
    dsimp [F]
    omega
  · intro i hi
    have q := step i.toNat (by omega)
    obtain ⟨x,y,z⟩ := q
    have p : (i - (k:ℤ)).toNat = i.toNat - k := by omega
    have r : (i - (n:ℤ)).toNat = i.toNat - n := by omega
    dsimp [F]
    rw [p,r]
    have a : (i - (f (i.toNat - k) : ℤ)).toNat = i.toNat - f (i.toNat-k) := by omega
    have b : (i - (f (i.toNat - n) : ℤ)).toNat = i.toNat - f (i.toNat-n) := by omega
    rw [a,b,z]
    omega


private theorem evalRow {N K : ℤ} {F : ℤ → ℤ}
    (step : ∀ i : ℤ, N < i → F (i-K) < i ∧ F (i-N) < i ∧ F i = F (i-F (i-K)) + F (i-F (i-N)))
    {i a b x y c d u v w : ℤ} (hi : N < i) (ha : F a = x) (hb : F b = y)
    (hc : F c = u) (hd : F d = v) (e1 : i-K=a) (e2 : i-N=b) (e3 : i-x=c)
    (e4 : i-y=d) (e5 : u+v=w) : F i = w := by
  have eq := (step i hi).2.2
  rw [e1,e2,ha,hb,e3,e4,hc,hd,e5] at eq
  exact eq

set_option maxHeartbeats 3500000 in
/-- The trace forces an illegal parent index in this range of parameters. -/
private theorem aboveTwo (N K : ℤ) (a : 2*K+2 ≤ N) (b : 2*N ≤ 5*K) (hk : 3 ≤ K)
    (F : ℤ → ℤ) (init : ∀ i, 1 ≤ i → i ≤ N → F i = i)
    (step : ∀ i : ℤ, N < i → F (i-K) < i ∧ F (i-N) < i ∧ F i = F (i-F (i-K)) + F (i-F (i-N))) : False := by
  have h0 : F (2*N - 3*K + 1) = (2*N - 3*K + 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h1 : F (N - 2*K + 1) = (N - 2*K + 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h2 : F (K) = (K) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h3 : F (N) = (N) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h4 : F (2*N - 2*K + 1) = (N + K) := evalRow (i := (2*N - 2*K + 1)) step (by clear * - a b hk; omega) h0 h1 h2 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h5 : F (N - K + 1) = (N - K + 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h6 : F (2*N - K + 1) = (2*N - 2*K + 1) := evalRow (i := (2*N - K + 1)) step (by clear * - a b hk; omega) h4 h5 h1 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h7 : F (1) = (1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h8 : F (N + 1) = (N + K) := evalRow (i := (N + 1)) step (by clear * - a b hk; omega) h5 h7 h2 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h9 : F (2*K) = (2*K) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h10 : F (2*N + 1) = (N + K + 1) := evalRow (i := (2*N + 1)) step (by clear * - a b hk; omega) h6 h8 h9 h5 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h11 : F (K + 1) = (K + 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h12 : F (N + K + 1) = (N + 1) := evalRow (i := (N + K + 1)) step (by clear * - a b hk; omega) h8 h11 h7 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h13 : F (N + K) = (N + K) := evalRow (i := (N + K)) step (by clear * - a b hk; omega) h3 h2 h2 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h14 : F (2*N + K + 1) = (2*N + K) := evalRow (i := (2*N + K + 1)) step (by clear * - a b hk; omega) h10 h12 h3 h13 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h15 : F (2*K + 1) = (2*K + 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h16 : F (N + 2*K + 1) = (N + 2*K) := evalRow (i := (N + 2*K + 1)) step (by clear * - a b hk; omega) h12 h15 h9 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h17 : F (2*N + 2*K + 1) = (N + 2*K + 1) := evalRow (i := (2*N + 2*K + 1)) step (by clear * - a b hk; omega) h14 h16 h11 h8 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h18 : F (-N + 3*K + 1) = (-N + 3*K + 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h19 : F (3*K + 1) = (N + K) := evalRow (i := (3*K + 1)) step (by clear * - a b hk; omega) h15 h18 h2 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h20 : F (N + 3*K + 1) = (3*K + 2) := evalRow (i := (N + 3*K + 1)) step (by clear * - a b hk; omega) h16 h19 h11 h15 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h21 : F (2*N - 3*K - 1) = (2*N - 3*K - 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h22 : F (N - 2*K - 1) = (N - 2*K - 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h23 : F (2*N - 2*K - 1) = (N + K) := evalRow (i := (2*N - 2*K - 1)) step (by clear * - a b hk; omega) h21 h22 h2 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h24 : F (N - K - 1) = (N - K - 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h25 : F (2*N - K - 1) = (2*N - 2*K - 1) := evalRow (i := (2*N - K - 1)) step (by clear * - a b hk; omega) h23 h24 h22 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h26 : F (N - 1) = (N - 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h27 : F (2*N - 1) = (N + 2*K) := evalRow (i := (2*N - 1)) step (by clear * - a b hk; omega) h25 h26 h9 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h28 : F (2*N + 3*K + 1) = (2*N + 3*K) := evalRow (i := (2*N + 3*K + 1)) step (by clear * - a b hk; omega) h17 h20 h13 h27 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h29 : F (-N + 4*K + 1) = (-N + 4*K + 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h30 : F (4*K + 1) = (3*K + 1) := evalRow (i := (4*K + 1)) step (by clear * - a b hk; omega) h19 h29 h18 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h31 : F (K - 1) = (K - 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h32 : F (N + K - 1) = (N + K) := evalRow (i := (N + K - 1)) step (by clear * - a b hk; omega) h26 h31 h2 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h33 : F (N + 4*K + 1) = (2*N + 2*K) := evalRow (i := (N + 4*K + 1)) step (by clear * - a b hk; omega) h20 h30 h32 h13 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h34 : F (2*N + 4*K + 1) = (3*K + 2) := evalRow (i := (2*N + 4*K + 1)) step (by clear * - a b hk; omega) h28 h33 h11 h15 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h35 : F (-2*N + 5*K + 1) = (-2*N + 5*K + 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h36 : F (-N + 5*K + 1) = (N + K) := evalRow (i := (-N + 5*K + 1)) step (by clear * - a b hk; omega) h29 h35 h2 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h37 : F (5*K + 1) = (-N + 6*K + 1) := evalRow (i := (5*K + 1)) step (by clear * - a b hk; omega) h30 h36 h9 h29 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h38 : F (2*N - 3*K) = (2*N - 3*K) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h39 : F (N - 2*K) = (N - 2*K) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h40 : F (2*N - 2*K) = (N + K) := evalRow (i := (2*N - 2*K)) step (by clear * - a b hk; omega) h38 h39 h2 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h41 : F (N - K) = (N - K) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h42 : F (2*N - K) = (2*N - 2*K) := evalRow (i := (2*N - K)) step (by clear * - a b hk; omega) h40 h41 h39 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h43 : F (N + 5*K + 1) = (N + K + 1) := evalRow (i := (N + 5*K + 1)) step (by clear * - a b hk; omega) h33 h37 h18 h42 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h44 : F (2*N + K - 1) = (2*N - K - 2) := evalRow (i := (2*N + K - 1)) step (by clear * - a b hk; omega) h27 h32 h24 h26 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h45 : F (2*K - 1) = (2*K - 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h46 : F (N + 2*K - 1) = (N + K - 1) := evalRow (i := (N + 2*K - 1)) step (by clear * - a b hk; omega) h32 h45 h31 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h47 : F (2*N + 2*K - 1) = (2*N + 2*K) := evalRow (i := (2*N + 2*K - 1)) step (by clear * - a b hk; omega) h44 h46 h19 h13 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h48 : F (N + 2*K) = (N + K) := evalRow (i := (N + 2*K)) step (by clear * - a b hk; omega) h13 h9 h2 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h49 : F (-N + 3*K) = (-N + 3*K) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h50 : F (3*K) = (N + K) := evalRow (i := (3*K)) step (by clear * - a b hk; omega) h9 h49 h2 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h51 : F (N + 3*K) = (4*K) := evalRow (i := (N + 3*K)) step (by clear * - a b hk; omega) h48 h50 h9 h9 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h52 : F (-N + 4*K) = (-N + 4*K) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h53 : F (4*K) = (3*K) := evalRow (i := (4*K)) step (by clear * - a b hk; omega) h50 h52 h49 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h54 : F (N + 4*K) = (2*N + K) := evalRow (i := (N + 4*K)) step (by clear * - a b hk; omega) h51 h53 h3 h13 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h55 : F (2*N + 5*K + 1) = (4*N + 3*K) := evalRow (i := (2*N + 5*K + 1)) step (by clear * - a b hk; omega) h34 h43 h47 h54 (by ring) (by ring) (by ring) (by ring) (by ring)
  have last := (step (2*N + 6*K + 1) (by clear * - a b hk; omega)).1
  rw [show (2*N + 6*K + 1) - K = (2*N + 5*K + 1) by ring, h55] at last
  clear * - a b hk last
  omega

set_option maxHeartbeats 3500000 in
/-- The trace forces an illegal parent index in this range of parameters. -/
private theorem belowThree (N K : ℤ) (a : 5*K < 2*N) (b : N < 3*K) (hk : 3 ≤ K)
    (F : ℤ → ℤ) (init : ∀ i, 1 ≤ i → i ≤ N → F i = i)
    (step : ∀ i : ℤ, N < i → F (i-K) < i ∧ F (i-N) < i ∧ F i = F (i-F (i-K)) + F (i-F (i-N))) : False := by
  have h0 : F (2*N - 3*K + 1) = (2*N - 3*K + 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h1 : F (N - 2*K + 1) = (N - 2*K + 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h2 : F (K) = (K) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h3 : F (N) = (N) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h4 : F (2*N - 2*K + 1) = (N + K) := evalRow (i := (2*N - 2*K + 1)) step (by clear * - a b hk; omega) h0 h1 h2 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h5 : F (N - K + 1) = (N - K + 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h6 : F (2*N - K + 1) = (2*N - 2*K + 1) := evalRow (i := (2*N - K + 1)) step (by clear * - a b hk; omega) h4 h5 h1 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h7 : F (1) = (1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h8 : F (N + 1) = (N + K) := evalRow (i := (N + 1)) step (by clear * - a b hk; omega) h5 h7 h2 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h9 : F (2*K) = (2*K) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h10 : F (2*N + 1) = (N + K + 1) := evalRow (i := (2*N + 1)) step (by clear * - a b hk; omega) h6 h8 h9 h5 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h11 : F (K + 1) = (K + 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h12 : F (N + K + 1) = (N + 1) := evalRow (i := (N + K + 1)) step (by clear * - a b hk; omega) h8 h11 h7 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h13 : F (N + K) = (N + K) := evalRow (i := (N + K)) step (by clear * - a b hk; omega) h3 h2 h2 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h14 : F (2*N + K + 1) = (2*N + K) := evalRow (i := (2*N + K + 1)) step (by clear * - a b hk; omega) h10 h12 h3 h13 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h15 : F (2*K + 1) = (2*K + 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h16 : F (N + 2*K + 1) = (N + 2*K) := evalRow (i := (N + 2*K + 1)) step (by clear * - a b hk; omega) h12 h15 h9 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h17 : F (2*N + 2*K + 1) = (N + 2*K + 1) := evalRow (i := (2*N + 2*K + 1)) step (by clear * - a b hk; omega) h14 h16 h11 h8 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h18 : F (-N + 3*K + 1) = (-N + 3*K + 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h19 : F (3*K + 1) = (N + K) := evalRow (i := (3*K + 1)) step (by clear * - a b hk; omega) h15 h18 h2 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h20 : F (N + 3*K + 1) = (3*K + 2) := evalRow (i := (N + 3*K + 1)) step (by clear * - a b hk; omega) h16 h19 h11 h15 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h21 : F (2*N - 3*K - 1) = (2*N - 3*K - 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h22 : F (N - 2*K - 1) = (N - 2*K - 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h23 : F (2*N - 2*K - 1) = (N + K) := evalRow (i := (2*N - 2*K - 1)) step (by clear * - a b hk; omega) h21 h22 h2 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h24 : F (N - K - 1) = (N - K - 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h25 : F (2*N - K - 1) = (2*N - 2*K - 1) := evalRow (i := (2*N - K - 1)) step (by clear * - a b hk; omega) h23 h24 h22 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h26 : F (N - 1) = (N - 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h27 : F (2*N - 1) = (N + 2*K) := evalRow (i := (2*N - 1)) step (by clear * - a b hk; omega) h25 h26 h9 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h28 : F (2*N + 3*K + 1) = (2*N + 3*K) := evalRow (i := (2*N + 3*K + 1)) step (by clear * - a b hk; omega) h17 h20 h13 h27 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h29 : F (-N + 4*K + 1) = (-N + 4*K + 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h30 : F (4*K + 1) = (3*K + 1) := evalRow (i := (4*K + 1)) step (by clear * - a b hk; omega) h19 h29 h18 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h31 : F (K - 1) = (K - 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h32 : F (N + K - 1) = (N + K) := evalRow (i := (N + K - 1)) step (by clear * - a b hk; omega) h26 h31 h2 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h33 : F (N + 4*K + 1) = (2*N + 2*K) := evalRow (i := (N + 4*K + 1)) step (by clear * - a b hk; omega) h20 h30 h32 h13 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h34 : F (2*N + 4*K + 1) = (3*K + 2) := evalRow (i := (2*N + 4*K + 1)) step (by clear * - a b hk; omega) h28 h33 h11 h15 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h35 : F (-N + 5*K + 1) = (-N + 5*K + 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h36 : F (5*K + 1) = (N + 2*K) := evalRow (i := (5*K + 1)) step (by clear * - a b hk; omega) h30 h35 h9 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h37 : F (N + 5*K + 1) = (4*K + 1) := evalRow (i := (N + 5*K + 1)) step (by clear * - a b hk; omega) h33 h36 h18 h19 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h38 : F (2*N + K - 1) = (2*N - K - 2) := evalRow (i := (2*N + K - 1)) step (by clear * - a b hk; omega) h27 h32 h24 h26 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h39 : F (2*K - 1) = (2*K - 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h40 : F (N + 2*K - 1) = (N + K - 1) := evalRow (i := (N + 2*K - 1)) step (by clear * - a b hk; omega) h32 h39 h31 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h41 : F (2*N + 2*K - 1) = (2*N + 2*K) := evalRow (i := (2*N + 2*K - 1)) step (by clear * - a b hk; omega) h38 h40 h19 h13 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h42 : F (2*N - 3*K) = (2*N - 3*K) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h43 : F (N - 2*K) = (N - 2*K) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h44 : F (2*N - 2*K) = (N + K) := evalRow (i := (2*N - 2*K)) step (by clear * - a b hk; omega) h42 h43 h2 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h45 : F (N - K) = (N - K) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h46 : F (2*N - K) = (2*N - 2*K) := evalRow (i := (2*N - K)) step (by clear * - a b hk; omega) h44 h45 h43 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h47 : F (2*N) = (N + 2*K) := evalRow (i := (2*N)) step (by clear * - a b hk; omega) h46 h3 h9 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h48 : F (2*N + K) = (2*N - K) := evalRow (i := (2*N + K)) step (by clear * - a b hk; omega) h47 h13 h45 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h49 : F (2*N + 5*K + 1) = (4*N + K) := evalRow (i := (2*N + 5*K + 1)) step (by clear * - a b hk; omega) h34 h37 h41 h48 (by ring) (by ring) (by ring) (by ring) (by ring)
  have last := (step (2*N + 6*K + 1) (by clear * - a b hk; omega)).1
  rw [show (2*N + 6*K + 1) - K = (2*N + 5*K + 1) by ring, h49] at last
  clear * - a b hk last
  omega

set_option maxHeartbeats 3500000 in
/-- The trace forces an illegal parent index in this range of parameters. -/
private theorem aboveThree (N K : ℤ) (a : 3*K < N) (b : 2*N+1 < 7*K) (hk : 3 ≤ K)
    (F : ℤ → ℤ) (init : ∀ i, 1 ≤ i → i ≤ N → F i = i)
    (step : ∀ i : ℤ, N < i → F (i-K) < i ∧ F (i-N) < i ∧ F i = F (i-F (i-K)) + F (i-F (i-N))) : False := by
  have h0 : F (3*N - 7*K + 1) = (3*N - 7*K + 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h1 : F (2*N - 6*K + 1) = (2*N - 6*K + 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h2 : F (K) = (K) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h3 : F (N) = (N) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h4 : F (3*N - 6*K + 1) = (N + K) := evalRow (i := (3*N - 6*K + 1)) step (by clear * - a b hk; omega) h0 h1 h2 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h5 : F (2*N - 5*K + 1) = (2*N - 5*K + 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h6 : F (3*N - 5*K + 1) = (3*N - 6*K + 1) := evalRow (i := (3*N - 5*K + 1)) step (by clear * - a b hk; omega) h4 h5 h1 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h7 : F (2*N - 4*K + 1) = (2*N - 4*K + 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h8 : F (2*K) = (2*K) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h9 : F (3*N - 4*K + 1) = (N + 2*K) := evalRow (i := (3*N - 4*K + 1)) step (by clear * - a b hk; omega) h6 h7 h8 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h10 : F (N - 3*K + 1) = (N - 3*K + 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h11 : F (2*N - 3*K + 1) = (N + K) := evalRow (i := (2*N - 3*K + 1)) step (by clear * - a b hk; omega) h7 h10 h2 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h12 : F (3*N - 3*K + 1) = (4*N - 9*K + 2) := evalRow (i := (3*N - 3*K + 1)) step (by clear * - a b hk; omega) h9 h11 h5 h7 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h13 : F (N - 2*K + 1) = (N - 2*K + 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h14 : F (2*N - 2*K + 1) = (2*N - 3*K + 1) := evalRow (i := (2*N - 2*K + 1)) step (by clear * - a b hk; omega) h11 h13 h10 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h15 : F (-N + 6*K - 1) = (-N + 6*K - 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h16 : F (-2*N + 7*K - 1) = (-2*N + 7*K - 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h17 : F (-N + 7*K - 1) = (N + K) := evalRow (i := (-N + 7*K - 1)) step (by clear * - a b hk; omega) h15 h16 h2 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h18 : F (N + K) = (N + K) := evalRow (i := (N + K)) step (by clear * - a b hk; omega) h3 h2 h2 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h19 : F (3*N - 2*K + 1) = (2*N + 2*K) := evalRow (i := (3*N - 2*K + 1)) step (by clear * - a b hk; omega) h12 h14 h17 h18 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h20 : F (N - K + 1) = (N - K + 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h21 : F (2*N - K + 1) = (N + 2*K) := evalRow (i := (2*N - K + 1)) step (by clear * - a b hk; omega) h14 h20 h8 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h22 : F (3*N - K + 1) = (2*N - 2*K + 1) := evalRow (i := (3*N - K + 1)) step (by clear * - a b hk; omega) h19 h21 h10 h11 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h23 : F (1) = (1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h24 : F (N + 1) = (N + K) := evalRow (i := (N + 1)) step (by clear * - a b hk; omega) h20 h23 h2 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h25 : F (2*N + 1) = (2*N - 3*K + 2) := evalRow (i := (2*N + 1)) step (by clear * - a b hk; omega) h21 h24 h13 h20 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h26 : F (N + 2*K) = (N + K) := evalRow (i := (N + 2*K)) step (by clear * - a b hk; omega) h18 h8 h2 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h27 : F (N - 1) = (N - 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h28 : F (K - 1) = (K - 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h29 : F (N + K - 1) = (N + K) := evalRow (i := (N + K - 1)) step (by clear * - a b hk; omega) h27 h28 h2 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h30 : F (2*K - 1) = (2*K - 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h31 : F (N + 2*K - 1) = (N + K - 1) := evalRow (i := (N + 2*K - 1)) step (by clear * - a b hk; omega) h29 h30 h28 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h32 : F (3*K - 1) = (3*K - 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h33 : F (N + 3*K - 1) = (N + 2*K) := evalRow (i := (N + 3*K - 1)) step (by clear * - a b hk; omega) h31 h32 h8 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h34 : F (3*N + 1) = (2*N + 3*K) := evalRow (i := (3*N + 1)) step (by clear * - a b hk; omega) h22 h25 h26 h33 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h35 : F (K + 1) = (K + 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h36 : F (N + K + 1) = (N + 1) := evalRow (i := (N + K + 1)) step (by clear * - a b hk; omega) h24 h35 h23 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h37 : F (-N + 4*K - 1) = (-N + 4*K - 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h38 : F (4*K - 1) = (N + K) := evalRow (i := (4*K - 1)) step (by clear * - a b hk; omega) h32 h37 h2 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h39 : F (2*N + K + 1) = (2*N + 2*K) := evalRow (i := (2*N + K + 1)) step (by clear * - a b hk; omega) h25 h36 h38 h18 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h40 : F (3*N + K + 1) = (2*N - 3*K + 2) := evalRow (i := (3*N + K + 1)) step (by clear * - a b hk; omega) h34 h39 h13 h20 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h41 : F (2*K + 1) = (2*K + 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h42 : F (N + 2*K + 1) = (N + 2*K) := evalRow (i := (N + 2*K + 1)) step (by clear * - a b hk; omega) h36 h41 h8 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h43 : F (2*N + 2*K + 1) = (N + K + 1) := evalRow (i := (2*N + 2*K + 1)) step (by clear * - a b hk; omega) h39 h42 h23 h24 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h44 : F (N + 4*K - 1) = (5*K - 2) := evalRow (i := (N + 4*K - 1)) step (by clear * - a b hk; omega) h33 h38 h30 h32 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h45 : F (-N + 5*K - 1) = (-N + 5*K - 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h46 : F (5*K - 1) = (4*K - 1) := evalRow (i := (5*K - 1)) step (by clear * - a b hk; omega) h38 h45 h37 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h47 : F (N + 5*K - 1) = (2*N + 2*K) := evalRow (i := (N + 5*K - 1)) step (by clear * - a b hk; omega) h44 h46 h24 h18 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h48 : F (2*N - 4*K) = (2*N - 4*K) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h49 : F (N - 3*K) = (N - 3*K) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h50 : F (2*N - 3*K) = (N + K) := evalRow (i := (2*N - 3*K)) step (by clear * - a b hk; omega) h48 h49 h2 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h51 : F (N - 2*K) = (N - 2*K) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h52 : F (2*N - 2*K) = (2*N - 3*K) := evalRow (i := (2*N - 2*K)) step (by clear * - a b hk; omega) h50 h51 h49 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h53 : F (N - K) = (N - K) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h54 : F (2*N - K) = (N + 2*K) := evalRow (i := (2*N - K)) step (by clear * - a b hk; omega) h52 h53 h8 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h55 : F (2*N) = (2*N - 2*K) := evalRow (i := (2*N)) step (by clear * - a b hk; omega) h54 h3 h51 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h56 : F (3*K) = (3*K) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h57 : F (2*N + K) = (N + 3*K) := evalRow (i := (2*N + K)) step (by clear * - a b hk; omega) h55 h18 h56 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h58 : F (3*N + 2*K + 1) = (3*N + 5*K) := evalRow (i := (3*N + 2*K + 1)) step (by clear * - a b hk; omega) h40 h43 h47 h57 (by ring) (by ring) (by ring) (by ring) (by ring)
  have last := (step (3*N + 3*K + 1) (by clear * - a b hk; omega)).1
  rw [show (3*N + 3*K + 1) - K = (3*N + 2*K + 1) by ring, h58] at last
  clear * - a b hk last
  omega



private theorem seedValue {N i : ℤ} {F : ℤ → ℤ} (init : ∀ j : ℤ, 1 ≤ j → j ≤ N → F j = j)
    (left : 1 ≤ i := by first | decide | (clear * - hq; omega)) (right : i ≤ N := by first | decide | (clear * - hq; omega)) : F i = i := init i left right

private theorem traceValue {N K : ℤ} {F : ℤ → ℤ}
    (step : ∀ i : ℤ, N < i → F (i-K) < i ∧ F (i-N) < i ∧ F i = F (i-F (i-K)) + F (i-F (i-N)))
    {i a b x y c d u v w : ℤ} (ha : F a = x) (hb : F b = y) (hc : F c = u) (hd : F d = v)
    (hi : N < i := by first | decide | (clear * - hq; omega)) (e1 : i-K=a := by ring) (e2 : i-N=b := by ring)
    (e3 : i-x=c := by ring) (e4 : i-y=d := by ring) (e5 : u+v=w := by ring) : F i = w :=
  evalRow step hi ha hb hc hd e1 e2 e3 e4 e5

set_option maxHeartbeats 3500000 in
private theorem threeLine (q : ℤ) (hq : 2 ≤ q) (F : ℤ → ℤ)
    (init : ∀ i : ℤ, 1 ≤ i → i ≤ 3*q → F i = i)
    (step : ∀ i : ℤ, 3*q < i → F (i-(q)) < i ∧ F (i-(3*q)) < i ∧
       F i = F (i-F (i-(q))) + F (i-F (i-(3*q)))) : False := by
  have h0 : F ((2*q+1)) = (2*q+1) := seedValue init
  have h1 : F (1) = 1 := seedValue init
  have h2 : F (q) = q := seedValue init
  have h3 : F (3*q) = 3*q := seedValue init
  have h4 : F ((3*q+1)) = 4*q := traceValue step h0 h1 h2 h3
  have h5 : F ((q+1)) = (q+1) := seedValue init
  have h6 : F ((4*q+1)) = (3*q+1) := traceValue step h4 h5 h1 h3
  have h7 : F (2*q) = 2*q := seedValue init
  have h8 : F ((5*q+1)) = 5*q := traceValue step h6 h0 h7 h3
  have h9 : F ((6*q+1)) = (3*q+2) := traceValue step h8 h4 h5 h0
  have h10 : F ((3*q-1)) = (3*q-1) := seedValue init
  have h11 : F ((q-1)) = (q-1) := seedValue init
  have h12 : F ((4*q-1)) = 4*q := traceValue step h10 h11 h2 h3
  have h13 : F (4*q) = 4*q := traceValue step h3 h2 h2 h3
  have h14 : F ((7*q+1)) = 8*q := traceValue step h9 h6 h12 h13
  have h15 : F ((8*q+1)) = (4*q+1) := traceValue step h14 h8 h1 h4
  have h16 : F (5*q) = 4*q := traceValue step h13 h7 h2 h3
  have h17 : F ((2*q-1)) = (2*q-1) := seedValue init
  have h18 : F ((5*q-1)) = (4*q-1) := traceValue step h12 h17 h11 h3
  have h19 : F ((6*q-1)) = 5*q := traceValue step h18 h10 h7 h3
  have h20 : F ((9*q+1)) = 9*q := traceValue step h15 h9 h16 h19
  have h21 : F ((10*q+1)) = (3*q+2) := traceValue step h20 h14 h5 h0
  have h22 : F ((7*q-1)) = (5*q-2) := traceValue step h19 h12 h17 h10
  have h23 : F ((8*q-1)) = 8*q := traceValue step h22 h18 h4 h13
  have h24 : F (6*q) = 5*q := traceValue step h16 h3 h7 h3
  have h25 : F (7*q) = 5*q := traceValue step h24 h13 h7 h3
  have h26 : F ((11*q+1)) = 13*q := traceValue step h21 h15 h23 h25
  have invalid := (step ((12*q+1)) (by clear * - hq; omega)).1
  rw [show ((12*q+1):ℤ)-(q) = (11*q+1) by ring, h26] at invalid
  clear * - invalid hq
  omega

set_option maxHeartbeats 3500000 in
private theorem upperOdd (q : ℤ) (hq : 1 ≤ q) (F : ℤ → ℤ)
    (init : ∀ i : ℤ, 1 ≤ i → i ≤ (7*q+3) → F i = i)
    (step : ∀ i : ℤ, (7*q+3) < i → F (i-((2*q+1))) < i ∧ F (i-((7*q+3))) < i ∧
       F i = F (i-F (i-((2*q+1)))) + F (i-F (i-((7*q+3))))) : False := by
  have h0 : F ((7*q+3)) = (7*q+3) := seedValue init
  have h1 : F ((2*q+1)) = (2*q+1) := seedValue init
  have h2 : F ((9*q+4)) = (9*q+4) := traceValue step h0 h1 h1 h0
  have h3 : F ((4*q+2)) = (4*q+2) := seedValue init
  have h4 : F ((11*q+5)) = (9*q+4) := traceValue step h2 h3 h1 h0
  have h5 : F ((6*q+3)) = (6*q+3) := seedValue init
  have h6 : F ((13*q+6)) = (11*q+5) := traceValue step h4 h5 h3 h0
  have h7 : F ((q+1)) = (q+1) := seedValue init
  have h8 : F ((8*q+4)) = (9*q+4) := traceValue step h5 h7 h1 h0
  have h9 : F ((15*q+7)) = (10*q+5) := traceValue step h6 h8 h3 h5
  have h10 : F ((3*q+2)) = (3*q+2) := seedValue init
  have h11 : F ((10*q+5)) = (8*q+4) := traceValue step h8 h10 h7 h0
  have h12 : F ((17*q+8)) = (16*q+7) := traceValue step h9 h11 h0 h2
  have h13 : F ((5*q+3)) = (5*q+3) := seedValue init
  have h14 : F ((12*q+6)) = (11*q+5) := traceValue step h11 h13 h3 h0
  have h15 : F ((19*q+9)) = (12*q+6) := traceValue step h12 h14 h10 h8
  have h16 : F (1) = 1 := seedValue init
  have h17 : F ((7*q+4)) = (9*q+4) := traceValue step h13 h16 h1 h0
  have h18 : F ((14*q+7)) = (8*q+5) := traceValue step h14 h17 h10 h13
  have h19 : F ((7*q+2)) = (7*q+2) := seedValue init
  have h20 : F (2*q) = 2*q := seedValue init
  have h21 : F ((9*q+3)) = (9*q+4) := traceValue step h19 h20 h1 h0
  have h22 : F ((4*q+1)) = (4*q+1) := seedValue init
  have h23 : F ((11*q+4)) = (9*q+3) := traceValue step h21 h22 h20 h0
  have h24 : F ((6*q+2)) = (6*q+2) := seedValue init
  have h25 : F ((13*q+5)) = (11*q+5) := traceValue step h23 h24 h3 h0
  have h26 : F ((21*q+10)) = (20*q+9) := traceValue step h15 h18 h2 h25
  have h27 : F ((2*q+2)) = (2*q+2) := seedValue init
  have h28 : F ((9*q+5)) = (7*q+4) := traceValue step h17 h27 h16 h0
  have h29 : F (q) = q := seedValue init
  have h30 : F ((8*q+3)) = (9*q+4) := traceValue step h24 h29 h1 h0
  have h31 : F ((16*q+8)) = (18*q+8) := traceValue step h18 h28 h30 h2
  have h32 : F ((23*q+11)) = (8*q+5) := traceValue step h26 h31 h10 h13
  have h33 : F ((4*q+3)) = (4*q+3) := seedValue init
  have h34 : F ((11*q+6)) = (11*q+5) := traceValue step h28 h33 h3 h0
  have h35 : F ((18*q+9)) = (9*q+5) := traceValue step h31 h34 h16 h17
  have h36 : F ((15*q+6)) = (10*q+3) := traceValue step h25 h30 h22 h24
  have h37 : F ((3*q+1)) = (3*q+1) := seedValue init
  have h38 : F ((10*q+4)) = (8*q+3) := traceValue step h30 h37 h29 h0
  have h39 : F ((17*q+7)) = (18*q+8) := traceValue step h36 h38 h17 h2
  have h40 : F ((5*q+2)) = (5*q+2) := seedValue init
  have h41 : F ((12*q+5)) = (11*q+5) := traceValue step h38 h40 h3 h0
  have h42 : F ((14*q+6)) = (10*q+4) := traceValue step h41 h0 h37 h0
  have h43 : F ((16*q+7)) = (13*q+6) := traceValue step h42 h2 h5 h0
  have h44 : F ((25*q+12)) = (31*q+14) := traceValue step h32 h35 h39 h43
  have invalid := (step ((27*q+13)) (by clear * - hq; omega)).1
  rw [show ((27*q+13):ℤ)-((2*q+1)) = (25*q+12) by ring, h44] at invalid
  clear * - invalid hq
  omega

set_option maxHeartbeats 3500000 in
private theorem upperSix (q : ℤ) (hq : 1 ≤ q) (F : ℤ → ℤ)
    (init : ∀ i : ℤ, 1 ≤ i → i ≤ 21*q → F i = i)
    (step : ∀ i : ℤ, 21*q < i → F (i-(6*q)) < i ∧ F (i-(21*q)) < i ∧
       F i = F (i-F (i-(6*q))) + F (i-F (i-(21*q)))) : False := by
  have h0 : F (16*q) = 16*q := seedValue init
  have h1 : F (q) = q := seedValue init
  have h2 : F (6*q) = 6*q := seedValue init
  have h3 : F (21*q) = 21*q := seedValue init
  have h4 : F (22*q) = 27*q := traceValue step h0 h1 h2 h3
  have h5 : F (7*q) = 7*q := seedValue init
  have h6 : F (28*q) = 22*q := traceValue step h4 h5 h1 h3
  have h7 : F (13*q) = 13*q := seedValue init
  have h8 : F (12*q) = 12*q := seedValue init
  have h9 : F (34*q) = 33*q := traceValue step h6 h7 h8 h3
  have h10 : F (19*q) = 19*q := seedValue init
  have h11 : F (40*q) = 28*q := traceValue step h9 h10 h5 h3
  have h12 : F (4*q) = 4*q := seedValue init
  have h13 : F (25*q) = 27*q := traceValue step h10 h12 h2 h3
  have h14 : F (18*q) = 18*q := seedValue init
  have h15 : F (46*q) = 37*q := traceValue step h11 h13 h14 h10
  have h16 : F (10*q) = 10*q := seedValue init
  have h17 : F (31*q) = 25*q := traceValue step h13 h16 h12 h3
  have h18 : F (15*q) = 15*q := seedValue init
  have h19 : F (27*q) = 27*q := traceValue step h3 h2 h2 h3
  have h20 : F (52*q) = 42*q := traceValue step h15 h17 h18 h19
  have h21 : F (37*q) = 33*q := traceValue step h17 h0 h8 h3
  have h22 : F (58*q) = 43*q := traceValue step h20 h21 h0 h13
  have h23 : F (43*q) = 26*q := traceValue step h21 h4 h16 h0
  have h24 : F (20*q) = 20*q := seedValue init
  have h25 : F (5*q) = 5*q := seedValue init
  have h26 : F (26*q) = 27*q := traceValue step h24 h25 h2 h3
  have h27 : F (11*q) = 11*q := seedValue init
  have h28 : F (32*q) = 26*q := traceValue step h26 h27 h25 h3
  have h29 : F (17*q) = 17*q := seedValue init
  have h30 : F (38*q) = 33*q := traceValue step h28 h29 h8 h3
  have h31 : F (64*q) = 54*q := traceValue step h22 h23 h3 h30
  have h32 : F (2*q) = 2*q := seedValue init
  have h33 : F (23*q) = 27*q := traceValue step h29 h32 h2 h3
  have h34 : F (49*q) = 54*q := traceValue step h23 h6 h33 h19
  have h35 : F (70*q) = 32*q := traceValue step h31 h34 h0 h0
  have h36 : F (55*q) = 28*q := traceValue step h34 h9 h1 h4
  have h37 : F (44*q) = 28*q := traceValue step h30 h33 h27 h29
  have h38 : F (3*q) = 3*q := seedValue init
  have h39 : F (24*q) = 27*q := traceValue step h14 h38 h2 h3
  have h40 : F (9*q) = 9*q := seedValue init
  have h41 : F (30*q) = 24*q := traceValue step h39 h40 h38 h3
  have h42 : F (36*q) = 33*q := traceValue step h41 h18 h8 h3
  have h43 : F (42*q) = 30*q := traceValue step h42 h3 h40 h3
  have h44 : F (48*q) = 39*q := traceValue step h43 h19 h14 h3
  have h45 : F (76*q) = 67*q := traceValue step h35 h36 h37 h44
  have h46 : F (33*q) = 27*q := traceValue step h19 h8 h2 h3
  have h47 : F (61*q) = 54*q := traceValue step h36 h11 h46 h46
  have h48 : F (82*q) = 37*q := traceValue step h45 h47 h18 h6
  have h49 : F (67*q) = 37*q := traceValue step h47 h15 h7 h41
  have h50 : F (39*q) = 33*q := traceValue step h46 h14 h8 h3
  have h51 : F (45*q) = 30*q := traceValue step h50 h39 h8 h14
  have h52 : F (51*q) = 48*q := traceValue step h51 h41 h3 h19
  have h53 : F (88*q) = 96*q := traceValue step h48 h49 h52 h52
  have invalid := (step (94*q) (by clear * - hq; omega)).1
  rw [show (94*q:ℤ)-(6*q) = 88*q by ring, h53] at invalid
  clear * - invalid hq
  omega

set_option maxHeartbeats 3500000 in
private theorem upperSixTwo (q : ℤ) (hq : 1 ≤ q) (F : ℤ → ℤ)
    (init : ∀ i : ℤ, 1 ≤ i → i ≤ (21*q+7) → F i = i)
    (step : ∀ i : ℤ, (21*q+7) < i → F (i-((6*q+2))) < i ∧ F (i-((21*q+7))) < i ∧
       F i = F (i-F (i-((6*q+2)))) + F (i-F (i-((21*q+7))))) : False := by
  have h0 : F ((16*q+6)) = (16*q+6) := seedValue init
  have h1 : F ((q+1)) = (q+1) := seedValue init
  have h2 : F ((6*q+2)) = (6*q+2) := seedValue init
  have h3 : F ((21*q+7)) = (21*q+7) := seedValue init
  have h4 : F ((22*q+8)) = (27*q+9) := traceValue step h0 h1 h2 h3
  have h5 : F ((7*q+3)) = (7*q+3) := seedValue init
  have h6 : F ((28*q+10)) = (22*q+8) := traceValue step h4 h5 h1 h3
  have h7 : F ((13*q+5)) = (13*q+5) := seedValue init
  have h8 : F ((12*q+4)) = (12*q+4) := seedValue init
  have h9 : F ((34*q+12)) = (33*q+11) := traceValue step h6 h7 h8 h3
  have h10 : F ((19*q+7)) = (19*q+7) := seedValue init
  have h11 : F ((40*q+14)) = (28*q+10) := traceValue step h9 h10 h5 h3
  have h12 : F ((4*q+2)) = (4*q+2) := seedValue init
  have h13 : F ((25*q+9)) = (27*q+9) := traceValue step h10 h12 h2 h3
  have h14 : F ((18*q+6)) = (18*q+6) := seedValue init
  have h15 : F ((46*q+16)) = (37*q+13) := traceValue step h11 h13 h14 h10
  have h16 : F ((10*q+4)) = (10*q+4) := seedValue init
  have h17 : F ((31*q+11)) = (25*q+9) := traceValue step h13 h16 h12 h3
  have h18 : F ((15*q+5)) = (15*q+5) := seedValue init
  have h19 : F ((27*q+9)) = (27*q+9) := traceValue step h3 h2 h2 h3
  have h20 : F ((52*q+18)) = (42*q+14) := traceValue step h15 h17 h18 h19
  have h21 : F ((37*q+13)) = (33*q+11) := traceValue step h17 h0 h8 h3
  have h22 : F ((58*q+20)) = (43*q+15) := traceValue step h20 h21 h0 h13
  have h23 : F ((43*q+15)) = (26*q+10) := traceValue step h21 h4 h16 h0
  have h24 : F ((20*q+6)) = (20*q+6) := seedValue init
  have h25 : F ((5*q+1)) = (5*q+1) := seedValue init
  have h26 : F ((26*q+8)) = (27*q+9) := traceValue step h24 h25 h2 h3
  have h27 : F ((11*q+3)) = (11*q+3) := seedValue init
  have h28 : F ((32*q+10)) = (26*q+8) := traceValue step h26 h27 h25 h3
  have h29 : F ((17*q+5)) = (17*q+5) := seedValue init
  have h30 : F ((38*q+12)) = (33*q+11) := traceValue step h28 h29 h8 h3
  have h31 : F ((64*q+22)) = (54*q+18) := traceValue step h22 h23 h3 h30
  have h32 : F (2*q) = 2*q := seedValue init
  have h33 : F ((23*q+7)) = (27*q+9) := traceValue step h29 h32 h2 h3
  have h34 : F ((49*q+17)) = (54*q+18) := traceValue step h23 h6 h33 h19
  have h35 : F ((70*q+24)) = (32*q+12) := traceValue step h31 h34 h0 h0
  have h36 : F ((55*q+19)) = (28*q+10) := traceValue step h34 h9 h1 h4
  have h37 : F ((44*q+14)) = (28*q+8) := traceValue step h30 h33 h27 h29
  have h38 : F ((3*q+1)) = (3*q+1) := seedValue init
  have h39 : F ((24*q+8)) = (27*q+9) := traceValue step h14 h38 h2 h3
  have h40 : F ((9*q+3)) = (9*q+3) := seedValue init
  have h41 : F ((30*q+10)) = (24*q+8) := traceValue step h39 h40 h38 h3
  have h42 : F ((36*q+12)) = (33*q+11) := traceValue step h41 h18 h8 h3
  have h43 : F ((42*q+14)) = (30*q+10) := traceValue step h42 h3 h40 h3
  have h44 : F ((48*q+16)) = (39*q+13) := traceValue step h43 h19 h14 h3
  have h45 : F ((76*q+26)) = (67*q+21) := traceValue step h35 h36 h37 h44
  have h46 : F ((33*q+11)) = (27*q+9) := traceValue step h19 h8 h2 h3
  have h47 : F ((61*q+21)) = (54*q+18) := traceValue step h36 h11 h46 h46
  have h48 : F ((15*q+7)) = (15*q+7) := seedValue init
  have h49 : F ((82*q+28)) = (37*q+15) := traceValue step h45 h47 h48 h6
  have h50 : F ((67*q+23)) = (37*q+13) := traceValue step h47 h15 h7 h41
  have h51 : F ((21*q+5)) = (21*q+5) := seedValue init
  have h52 : F (6*q) = 6*q := seedValue init
  have h53 : F ((27*q+7)) = (27*q+9) := traceValue step h51 h52 h2 h3
  have h54 : F ((12*q+2)) = (12*q+2) := seedValue init
  have h55 : F ((33*q+9)) = (27*q+7) := traceValue step h53 h54 h52 h3
  have h56 : F ((18*q+4)) = (18*q+4) := seedValue init
  have h57 : F ((39*q+11)) = (33*q+11) := traceValue step h55 h56 h8 h3
  have h58 : F ((3*q-1)) = (3*q-1) := seedValue init
  have h59 : F ((24*q+6)) = (27*q+9) := traceValue step h56 h58 h2 h3
  have h60 : F ((45*q+13)) = (30*q+6) := traceValue step h57 h59 h54 h56
  have h61 : F ((9*q+1)) = (9*q+1) := seedValue init
  have h62 : F ((30*q+8)) = (24*q+6) := traceValue step h59 h61 h58 h3
  have h63 : F (2) = 2 := seedValue init
  have h64 : F ((21*q+9)) = (27*q+9) := traceValue step h48 h63 h2 h3
  have h65 : F ((51*q+15)) = (54*q+18) := traceValue step h60 h62 h64 h19
  have h66 : F ((39*q+13)) = (33*q+11) := traceValue step h46 h14 h8 h3
  have h67 : F ((45*q+15)) = (30*q+10) := traceValue step h66 h39 h8 h14
  have h68 : F ((51*q+17)) = (48*q+16) := traceValue step h67 h41 h3 h19
  have h69 : F ((88*q+30)) = (102*q+34) := traceValue step h49 h50 h65 h68
  have invalid := (step ((94*q+32)) (by clear * - hq; omega)).1
  rw [show ((94*q+32):ℤ)-((6*q+2)) = (88*q+30) by ring, h69] at invalid
  clear * - invalid hq
  omega

set_option maxHeartbeats 3500000 in
private theorem upperSixFour (q : ℤ) (hq : 0 ≤ q) (F : ℤ → ℤ)
    (init : ∀ i : ℤ, 1 ≤ i → i ≤ (21*q+14) → F i = i)
    (step : ∀ i : ℤ, (21*q+14) < i → F (i-((6*q+4))) < i ∧ F (i-((21*q+14))) < i ∧
       F i = F (i-F (i-((6*q+4)))) + F (i-F (i-((21*q+14))))) : False := by
  have h0 : F ((16*q+11)) = (16*q+11) := seedValue init
  have h1 : F ((q+1)) = (q+1) := seedValue init
  have h2 : F ((6*q+4)) = (6*q+4) := seedValue init
  have h3 : F ((21*q+14)) = (21*q+14) := seedValue init
  have h4 : F ((22*q+15)) = (27*q+18) := traceValue step h0 h1 h2 h3
  have h5 : F ((7*q+5)) = (7*q+5) := seedValue init
  have h6 : F ((28*q+19)) = (22*q+15) := traceValue step h4 h5 h1 h3
  have h7 : F ((13*q+9)) = (13*q+9) := seedValue init
  have h8 : F ((12*q+8)) = (12*q+8) := seedValue init
  have h9 : F ((34*q+23)) = (33*q+22) := traceValue step h6 h7 h8 h3
  have h10 : F ((19*q+13)) = (19*q+13) := seedValue init
  have h11 : F ((40*q+27)) = (28*q+19) := traceValue step h9 h10 h5 h3
  have h12 : F ((4*q+3)) = (4*q+3) := seedValue init
  have h13 : F ((25*q+17)) = (27*q+18) := traceValue step h10 h12 h2 h3
  have h14 : F ((18*q+12)) = (18*q+12) := seedValue init
  have h15 : F ((46*q+31)) = (37*q+25) := traceValue step h11 h13 h14 h10
  have h16 : F ((10*q+7)) = (10*q+7) := seedValue init
  have h17 : F ((31*q+21)) = (25*q+17) := traceValue step h13 h16 h12 h3
  have h18 : F ((15*q+10)) = (15*q+10) := seedValue init
  have h19 : F ((27*q+18)) = (27*q+18) := traceValue step h3 h2 h2 h3
  have h20 : F ((52*q+35)) = (42*q+28) := traceValue step h15 h17 h18 h19
  have h21 : F ((37*q+25)) = (33*q+22) := traceValue step h17 h0 h8 h3
  have h22 : F ((58*q+39)) = (43*q+29) := traceValue step h20 h21 h0 h13
  have h23 : F ((43*q+29)) = (26*q+18) := traceValue step h21 h4 h16 h0
  have h24 : F ((20*q+13)) = (20*q+13) := seedValue init
  have h25 : F ((5*q+3)) = (5*q+3) := seedValue init
  have h26 : F ((26*q+17)) = (27*q+18) := traceValue step h24 h25 h2 h3
  have h27 : F ((11*q+7)) = (11*q+7) := seedValue init
  have h28 : F ((32*q+21)) = (26*q+17) := traceValue step h26 h27 h25 h3
  have h29 : F ((17*q+11)) = (17*q+11) := seedValue init
  have h30 : F ((38*q+25)) = (33*q+22) := traceValue step h28 h29 h8 h3
  have h31 : F ((64*q+43)) = (54*q+36) := traceValue step h22 h23 h3 h30
  have h32 : F ((2*q+1)) = (2*q+1) := seedValue init
  have h33 : F ((23*q+15)) = (27*q+18) := traceValue step h29 h32 h2 h3
  have h34 : F ((49*q+33)) = (54*q+36) := traceValue step h23 h6 h33 h19
  have h35 : F ((70*q+47)) = (32*q+22) := traceValue step h31 h34 h0 h0
  have h36 : F ((55*q+37)) = (28*q+19) := traceValue step h34 h9 h1 h4
  have h37 : F ((44*q+29)) = (28*q+18) := traceValue step h30 h33 h27 h29
  have h38 : F ((3*q+2)) = (3*q+2) := seedValue init
  have h39 : F ((24*q+16)) = (27*q+18) := traceValue step h14 h38 h2 h3
  have h40 : F ((9*q+6)) = (9*q+6) := seedValue init
  have h41 : F ((30*q+20)) = (24*q+16) := traceValue step h39 h40 h38 h3
  have h42 : F ((36*q+24)) = (33*q+22) := traceValue step h41 h18 h8 h3
  have h43 : F ((42*q+28)) = (30*q+20) := traceValue step h42 h3 h40 h3
  have h44 : F ((48*q+32)) = (39*q+26) := traceValue step h43 h19 h14 h3
  have h45 : F ((76*q+51)) = (67*q+44) := traceValue step h35 h36 h37 h44
  have h46 : F ((33*q+22)) = (27*q+18) := traceValue step h19 h8 h2 h3
  have h47 : F ((61*q+41)) = (54*q+36) := traceValue step h36 h11 h46 h46
  have h48 : F ((15*q+11)) = (15*q+11) := seedValue init
  have h49 : F ((82*q+55)) = (37*q+26) := traceValue step h45 h47 h48 h6
  have h50 : F ((67*q+45)) = (37*q+25) := traceValue step h47 h15 h7 h41
  have h51 : F ((21*q+13)) = (21*q+13) := seedValue init
  have h52 : F ((6*q+3)) = (6*q+3) := seedValue init
  have h53 : F ((27*q+17)) = (27*q+18) := traceValue step h51 h52 h2 h3
  have h54 : F ((12*q+7)) = (12*q+7) := seedValue init
  have h55 : F ((33*q+21)) = (27*q+17) := traceValue step h53 h54 h52 h3
  have h56 : F ((18*q+11)) = (18*q+11) := seedValue init
  have h57 : F ((39*q+25)) = (33*q+22) := traceValue step h55 h56 h8 h3
  have h58 : F ((3*q+1)) = (3*q+1) := seedValue init
  have h59 : F ((24*q+15)) = (27*q+18) := traceValue step h56 h58 h2 h3
  have h60 : F ((45*q+29)) = (30*q+18) := traceValue step h57 h59 h54 h56
  have h61 : F ((9*q+5)) = (9*q+5) := seedValue init
  have h62 : F ((30*q+19)) = (24*q+15) := traceValue step h59 h61 h58 h3
  have h63 : F (1) = 1 := seedValue init
  have h64 : F ((21*q+15)) = (27*q+18) := traceValue step h48 h63 h2 h3
  have h65 : F ((51*q+33)) = (54*q+36) := traceValue step h60 h62 h64 h19
  have h66 : F ((39*q+26)) = (33*q+22) := traceValue step h46 h14 h8 h3
  have h67 : F ((45*q+30)) = (30*q+20) := traceValue step h66 h39 h8 h14
  have h68 : F ((51*q+34)) = (48*q+32) := traceValue step h67 h41 h3 h19
  have h69 : F ((88*q+59)) = (102*q+68) := traceValue step h49 h50 h65 h68
  have invalid := (step ((94*q+63)) (by clear * - hq; omega)).1
  rw [show ((94*q+63):ℤ)-((6*q+4)) = (88*q+59) by ring, h69] at invalid
  clear * - invalid hq
  omega

set_option maxHeartbeats 3500000 in
private theorem seed3at1 (F : ℤ → ℤ)
    (init : ∀ i : ℤ, 1 ≤ i → i ≤ 3 → F i = i)
    (step : ∀ i : ℤ, 3 < i → F (i-(1)) < i ∧ F (i-(3)) < i ∧
       F i = F (i-F (i-(1))) + F (i-F (i-(3)))) : False := by
  have h0 : F (3) = 3 := seedValue init
  have h1 : F (1) = 1 := seedValue init
  have h2 : F (4) = 4 := traceValue step h0 h1 h1 h0
  have h3 : F (2) = 2 := seedValue init
  have h4 : F (5) = 4 := traceValue step h2 h3 h1 h0
  have h5 : F (6) = 5 := traceValue step h4 h0 h3 h0
  have h6 : F (7) = 5 := traceValue step h5 h2 h3 h0
  have h7 : F (8) = 7 := traceValue step h6 h4 h0 h2
  have h8 : F (9) = 6 := traceValue step h7 h5 h3 h2
  have h9 : F (10) = 8 := traceValue step h8 h6 h2 h4
  have h10 : F (11) = 7 := traceValue step h9 h7 h0 h2
  have h11 : F (12) = 9 := traceValue step h10 h8 h4 h5
  have h12 : F (13) = 8 := traceValue step h11 h9 h2 h4
  have h13 : F (14) = 10 := traceValue step h12 h10 h5 h6
  have h14 : F (15) = 9 := traceValue step h13 h11 h4 h5
  have h15 : F (16) = 12 := traceValue step h14 h12 h6 h7
  have h16 : F (17) = 9 := traceValue step h15 h13 h4 h6
  have h17 : F (18) = 12 := traceValue step h16 h14 h8 h8
  have h18 : F (19) = 10 := traceValue step h17 h15 h6 h6
  have h19 : F (20) = 15 := traceValue step h18 h16 h9 h10
  have h20 : F (21) = 11 := traceValue step h19 h17 h5 h8
  have h21 : F (22) = 16 := traceValue step h20 h18 h10 h11
  have h22 : F (23) = 12 := traceValue step h21 h19 h6 h7
  have h23 : F (24) = 17 := traceValue step h22 h20 h11 h12
  have h24 : F (25) = 13 := traceValue step h23 h21 h7 h8
  have h25 : F (26) = 18 := traceValue step h24 h22 h12 h13
  have h26 : F (27) = 14 := traceValue step h25 h23 h8 h9
  have h27 : F (28) = 19 := traceValue step h26 h24 h13 h14
  have h28 : F (29) = 15 := traceValue step h27 h25 h9 h10
  have h29 : F (30) = 21 := traceValue step h28 h26 h14 h15
  have h30 : F (31) = 17 := traceValue step h29 h27 h9 h11
  have h31 : F (32) = 18 := traceValue step h30 h28 h14 h16
  have h32 : F (33) = 18 := traceValue step h31 h29 h14 h11
  have h33 : F (34) = 21 := traceValue step h32 h30 h15 h16
  have h34 : F (35) = 19 := traceValue step h33 h31 h13 h16
  have h35 : F (36) = 21 := traceValue step h34 h32 h16 h17
  have h36 : F (37) = 24 := traceValue step h35 h33 h15 h15
  have h37 : F (38) = 20 := traceValue step h36 h34 h13 h18
  have h38 : F (39) = 22 := traceValue step h37 h35 h18 h17
  have h39 : F (40) = 24 := traceValue step h38 h36 h17 h15
  have h40 : F (41) = 20 := traceValue step h39 h37 h16 h20
  have h41 : F (42) = 31 := traceValue step h40 h38 h21 h19
  have h42 : F (43) = 19 := traceValue step h41 h39 h11 h18
  have h43 : F (44) = 30 := traceValue step h42 h40 h24 h23
  have h44 : F (45) = 19 := traceValue step h43 h41 h14 h13
  have h45 : F (46) = 28 := traceValue step h44 h42 h26 h26
  have h46 : F (47) = 19 := traceValue step h45 h43 h18 h16
  have h47 : F (48) = 30 := traceValue step h46 h44 h28 h28
  have h48 : F (49) = 21 := traceValue step h47 h45 h18 h20
  have h49 : F (50) = 32 := traceValue step h48 h46 h28 h30
  have h50 : F (51) = 21 := traceValue step h49 h47 h18 h20
  have h51 : F (52) = 34 := traceValue step h50 h48 h30 h30
  have h52 : F (53) = 21 := traceValue step h51 h49 h18 h20
  have h53 : F (54) = 36 := traceValue step h52 h50 h32 h32
  have h54 : F (55) = 21 := traceValue step h53 h51 h18 h20
  have h55 : F (56) = 38 := traceValue step h54 h52 h34 h34
  have h56 : F (57) = 21 := traceValue step h55 h53 h18 h20
  have h57 : F (58) = 48 := traceValue step h56 h54 h36 h36
  have h58 : F (59) = 18 := traceValue step h57 h55 h10 h20
  have h59 : F (60) = 53 := traceValue step h58 h56 h41 h38
  have h60 : F (61) = 15 := traceValue step h59 h57 h7 h12
  have h61 : F (62) = 49 := traceValue step h60 h58 h46 h43
  have h62 : F (63) = 18 := traceValue step h61 h59 h13 h9
  have h63 : F (64) = 49 := traceValue step h62 h60 h45 h48
  have h64 : F (65) = 24 := traceValue step h63 h61 h15 h15
  have h65 : F (66) = 61 := traceValue step h64 h62 h41 h47
  have h66 : F (67) = 17 := traceValue step h65 h63 h5 h17
  have h67 : F (68) = 51 := traceValue step h66 h64 h50 h43
  have h68 : F (69) = 19 := traceValue step h67 h65 h17 h7
  have h69 : F (70) = 42 := traceValue step h68 h66 h50 h52
  have h70 : F (71) = 30 := traceValue step h69 h67 h28 h19
  have h71 : F (72) = 52 := traceValue step h70 h68 h41 h52
  have h72 : F (73) = 28 := traceValue step h71 h69 h20 h30
  have h73 : F (74) = 58 := traceValue step h72 h70 h45 h43
  have h74 : F (75) = 21 := traceValue step h73 h71 h16 h22
  have h75 : F (76) = 51 := traceValue step h74 h72 h54 h47
  have h76 : F (77) = 28 := traceValue step h75 h73 h25 h18
  have h77 : F (78) = 53 := traceValue step h76 h74 h49 h56
  have h78 : F (79) = 37 := traceValue step h77 h75 h25 h27
  have h79 : F (80) = 53 := traceValue step h78 h76 h42 h51
  have h80 : F (81) = 38 := traceValue step h79 h77 h27 h27
  have h81 : F (82) = 49 := traceValue step h80 h78 h43 h44
  have h82 : F (83) = 42 := traceValue step h81 h79 h33 h29
  have h83 : F (84) = 59 := traceValue step h82 h80 h41 h45
  have h84 : F (85) = 39 := traceValue step h83 h81 h25 h35
  have h85 : F (86) = 49 := traceValue step h84 h82 h46 h43
  have h86 : F (87) = 39 := traceValue step h85 h83 h37 h27
  have h87 : F (88) = 42 := traceValue step h86 h84 h48 h48
  have h88 : F (89) = 43 := traceValue step h87 h85 h46 h39
  have h89 : F (90) = 40 := traceValue step h88 h86 h46 h50
  have h90 : F (91) = 42 := traceValue step h89 h87 h50 h48
  have h91 : F (92) = 53 := traceValue step h90 h88 h49 h48
  have h92 : F (93) = 45 := traceValue step h91 h89 h39 h52
  have h93 : F (94) = 55 := traceValue step h92 h90 h48 h51
  have h94 : F (95) = 55 := traceValue step h93 h91 h39 h41
  have h95 : F (96) = 41 := traceValue step h94 h92 h40 h50
  have h96 : F (97) = 69 := traceValue step h95 h93 h55 h41
  have h97 : F (98) = 34 := traceValue step h96 h94 h28 h42
  have h98 : F (99) = 72 := traceValue step h97 h95 h64 h57
  have h99 : F (100) = 36 := traceValue step h98 h96 h27 h30
  have h100 : F (101) = 41 := traceValue step h99 h97 h64 h66
  have h101 : F (102) = 36 := traceValue step h100 h98 h60 h29
  have h102 : F (103) = 34 := traceValue step h101 h99 h66 h66
  have h103 : F (104) = 60 := traceValue step h102 h100 h69 h62
  have h104 : F (105) = 38 := traceValue step h103 h101 h44 h68
  have h105 : F (106) = 103 := traceValue step h104 h102 h67 h71
  have h106 : F (107) = 23 := traceValue step h105 h103 h2 h46
  have h107 : F (108) = 81 := traceValue step h106 h104 h84 h69
  have h108 : F (109) = 24 := traceValue step h107 h105 h27 h5
  have h109 : F (110) = 88 := traceValue step h108 h106 h85 h86
  have h110 : F (111) = 33 := traceValue step h109 h107 h22 h29
  have h111 : F (112) = 79 := traceValue step h110 h108 h78 h87
  have h112 : F (113) = 34 := traceValue step h111 h109 h33 h24
  have h113 : F (114) = 91 := traceValue step h112 h110 h79 h80
  have h114 : F (115) = 38 := traceValue step h113 h111 h23 h35
  have h115 : F (116) = 102 := traceValue step h114 h112 h77 h81
  have h116 : F (117) = 27 := traceValue step h115 h113 h14 h25
  have h117 : F (118) = 95 := traceValue step h116 h114 h90 h79
  have h118 : F (119) = 26 := traceValue step h117 h115 h23 h16
  have h119 : F (120) = 100 := traceValue step h118 h116 h93 h92
  have h120 : F (121) = 29 := traceValue step h119 h117 h20 h25
  have h121 : F (122) = 86 := traceValue step h120 h118 h92 h95
  have h122 : F (123) = 36 := traceValue step h121 h119 h36 h22
  have h123 : F (124) = 97 := traceValue step h122 h120 h87 h94
  have h124 : F (125) = 41 := traceValue step h123 h121 h27 h38
  have h125 : F (126) = 79 := traceValue step h124 h122 h84 h89
  have h126 : F (127) = 51 := traceValue step h125 h123 h47 h29
  have h127 : F (128) = 67 := traceValue step h126 h124 h76 h86
  have h128 : F (129) = 81 := traceValue step h127 h125 h61 h49
  have h129 : F (130) = 58 := traceValue step h128 h126 h48 h78
  have h130 : F (131) = 77 := traceValue step h129 h127 h72 h63
  have h131 : F (132) = 42 := traceValue step h130 h128 h54 h50
  have h132 : F (133) = 63 := traceValue step h131 h129 h90 h74
  have h133 : F (134) = 51 := traceValue step h132 h130 h70 h56
  have h134 : F (135) = 104 := traceValue step h133 h131 h83 h92
  have h135 : F (136) = 46 := traceValue step h134 h132 h31 h72
  have h136 : F (137) = 91 := traceValue step h135 h133 h90 h85
  have h137 : F (138) = 40 := traceValue step h136 h134 h46 h33
  have h138 : F (139) = 117 := traceValue step h137 h135 h98 h92
  have h139 : F (140) = 33 := traceValue step h138 h136 h22 h48
  have h140 : F (141) = 122 := traceValue step h139 h137 h107 h100
  have h141 : F (142) = 28 := traceValue step h140 h138 h19 h24
  have h142 : F (143) = 126 := traceValue step h141 h139 h114 h109
  have h143 : F (144) = 28 := traceValue step h142 h140 h17 h21
  have h144 : F (145) = 54 := traceValue step h143 h141 h116 h116
  have h145 : F (146) = 68 := traceValue step h144 h142 h91 h19
  have h146 : F (147) = 63 := traceValue step h145 h143 h78 h118
  have h147 : F (148) = 94 := traceValue step h146 h144 h84 h93
  have h148 : F (149) = 59 := traceValue step h147 h145 h54 h80
  have h149 : F (150) = 81 := traceValue step h148 h146 h90 h86
  have h150 : F (151) = 63 := traceValue step h149 h147 h69 h56
  have h151 : F (152) = 88 := traceValue step h150 h148 h88 h92
  have h152 : F (153) = 76 := traceValue step h151 h149 h64 h71
  have h153 : F (154) = 95 := traceValue step h152 h150 h77 h90
  have h154 : F (155) = 70 := traceValue step h153 h151 h59 h66
  have h155 : F (156) = 102 := traceValue step h154 h152 h85 h79
  have h156 : F (157) = 70 := traceValue step h155 h153 h54 h61
  have h157 : F (158) = 84 := traceValue step h156 h154 h87 h87
  have h158 : F (159) = 42 := traceValue step h157 h155 h74 h56
  have h159 : F (160) = 135 := traceValue step h158 h156 h117 h89
  have h160 : F (161) = 46 := traceValue step h159 h157 h25 h76
  have h161 : F (162) = 202 := traceValue step h160 h158 h115 h119
  have invalid := (step (163) (by decide)).1
  rw [show (163:ℤ)-(1) = 162 by ring, h161] at invalid
  clear * - invalid
  omega

set_option maxHeartbeats 3500000 in
private theorem seed5at2 (F : ℤ → ℤ)
    (init : ∀ i : ℤ, 1 ≤ i → i ≤ 5 → F i = i)
    (step : ∀ i : ℤ, 5 < i → F (i-(2)) < i ∧ F (i-(5)) < i ∧
       F i = F (i-F (i-(2))) + F (i-F (i-(5)))) : False := by
  have h0 : F (4) = 4 := seedValue init
  have h1 : F (1) = 1 := seedValue init
  have h2 : F (2) = 2 := seedValue init
  have h3 : F (5) = 5 := seedValue init
  have h4 : F (6) = 7 := traceValue step h0 h1 h2 h3
  have h5 : F (3) = 3 := seedValue init
  have h6 : F (8) = 6 := traceValue step h4 h5 h1 h3
  have h7 : F (10) = 9 := traceValue step h6 h3 h0 h3
  have h8 : F (7) = 7 := traceValue step h3 h2 h2 h3
  have h9 : F (12) = 8 := traceValue step h7 h8 h5 h3
  have h10 : F (9) = 7 := traceValue step h8 h0 h2 h3
  have h11 : F (14) = 14 := traceValue step h9 h10 h4 h8
  have h12 : F (11) = 8 := traceValue step h10 h4 h0 h0
  have h13 : F (16) = 8 := traceValue step h11 h12 h2 h6
  have h14 : F (13) = 12 := traceValue step h12 h6 h3 h8
  have h15 : F (18) = 16 := traceValue step h13 h14 h7 h4
  have h16 : F (15) = 10 := traceValue step h14 h7 h5 h4
  have h17 : F (20) = 13 := traceValue step h15 h16 h0 h7
  have h18 : F (17) = 14 := traceValue step h16 h9 h8 h10
  have h19 : F (22) = 13 := traceValue step h17 h18 h10 h6
  have h20 : F (19) = 10 := traceValue step h18 h11 h3 h3
  have h21 : F (24) = 22 := traceValue step h19 h20 h12 h11
  have h22 : F (21) = 20 := traceValue step h20 h13 h12 h14
  have h23 : F (26) = 11 := traceValue step h21 h22 h0 h4
  have h24 : F (23) = 10 := traceValue step h22 h15 h5 h8
  have h25 : F (28) = 30 := traceValue step h23 h24 h18 h15
  have invalid := (step (30) (by decide)).1
  rw [show (30:ℤ)-(2) = 28 by ring, h25] at invalid
  clear * - invalid
  omega

set_option maxHeartbeats 3500000 in
private theorem seed7at2 (F : ℤ → ℤ)
    (init : ∀ i : ℤ, 1 ≤ i → i ≤ 7 → F i = i)
    (step : ∀ i : ℤ, 7 < i → F (i-(2)) < i ∧ F (i-(7)) < i ∧
       F i = F (i-F (i-(2))) + F (i-F (i-(7)))) : False := by
  have h0 : F (7) = 7 := seedValue init
  have h1 : F (2) = 2 := seedValue init
  have h2 : F (9) = 9 := traceValue step h0 h1 h1 h0
  have h3 : F (4) = 4 := seedValue init
  have h4 : F (11) = 9 := traceValue step h2 h3 h1 h0
  have h5 : F (6) = 6 := seedValue init
  have h6 : F (13) = 11 := traceValue step h4 h5 h3 h0
  have h7 : F (1) = 1 := seedValue init
  have h8 : F (8) = 9 := traceValue step h5 h7 h1 h0
  have h9 : F (15) = 10 := traceValue step h6 h8 h3 h5
  have h10 : F (3) = 3 := seedValue init
  have h11 : F (10) = 8 := traceValue step h8 h10 h7 h0
  have h12 : F (17) = 16 := traceValue step h9 h11 h0 h2
  have h13 : F (5) = 5 := seedValue init
  have h14 : F (12) = 11 := traceValue step h11 h13 h3 h0
  have h15 : F (19) = 12 := traceValue step h12 h14 h10 h8
  have h16 : F (14) = 10 := traceValue step h14 h0 h10 h0
  have h17 : F (21) = 18 := traceValue step h15 h16 h2 h4
  have h18 : F (16) = 13 := traceValue step h16 h2 h5 h0
  have h19 : F (23) = 13 := traceValue step h17 h18 h13 h11
  have h20 : F (18) = 14 := traceValue step h18 h4 h13 h2
  have h21 : F (25) = 20 := traceValue step h19 h20 h14 h4
  have h22 : F (20) = 15 := traceValue step h20 h6 h5 h2
  have h23 : F (27) = 18 := traceValue step h21 h22 h0 h14
  have h24 : F (22) = 18 := traceValue step h22 h9 h0 h14
  have h25 : F (29) = 18 := traceValue step h23 h24 h4 h4
  have h26 : F (24) = 15 := traceValue step h24 h12 h5 h8
  have h27 : F (31) = 24 := traceValue step h25 h26 h6 h18
  have h28 : F (26) = 19 := traceValue step h26 h15 h4 h16
  have h29 : F (33) = 19 := traceValue step h27 h28 h2 h16
  have h30 : F (28) = 17 := traceValue step h28 h17 h2 h11
  have h31 : F (35) = 27 := traceValue step h29 h30 h18 h20
  have h32 : F (30) = 27 := traceValue step h30 h19 h6 h12
  have h33 : F (37) = 16 := traceValue step h31 h32 h11 h11
  have h34 : F (32) = 16 := traceValue step h32 h21 h13 h14
  have h35 : F (39) = 26 := traceValue step h33 h34 h19 h19
  have h36 : F (34) = 27 := traceValue step h34 h23 h20 h18
  have h37 : F (41) = 20 := traceValue step h35 h36 h9 h16
  have h38 : F (36) = 23 := traceValue step h36 h25 h2 h20
  have h39 : F (43) = 28 := traceValue step h37 h38 h19 h22
  have h40 : F (38) = 20 := traceValue step h38 h27 h9 h16
  have h41 : F (45) = 36 := traceValue step h39 h40 h12 h21
  have h42 : F (40) = 33 := traceValue step h40 h29 h22 h17
  have h43 : F (47) = 19 := traceValue step h41 h42 h4 h16
  have h44 : F (42) = 19 := traceValue step h42 h31 h2 h9
  have h45 : F (49) = 54 := traceValue step h43 h44 h32 h32
  have invalid := (step (51) (by decide)).1
  rw [show (51:ℤ)-(2) = 49 by ring, h45] at invalid
  clear * - invalid
  omega


/-- The exact threefold line, the upper floor endpoint, and the remaining small point above 9k/4. -/
theorem mortality_upper_boundaries {n k : ℕ} (hk : 0 < k)
    (zone : n = 3*k ∨ n = (7*k)/2 ∨ (n = 5 ∧ k = 2)) : ¬ Immortal n k := by
  intro immort
  have hkn : k ≤ n := by omega
  obtain ⟨F,init,step⟩ := extendTrajectory hkn immort
  let N := (n:ℤ)
  let K := (k:ℤ)
  change ∀ i : ℤ, 1 ≤ i → i ≤ N → F i = i at init
  change ∀ i : ℤ, N < i → F (i-K) < i ∧ F (i-N) < i ∧
      F i = F (i-F (i-K)) + F (i-F (i-N)) at step
  have kpos : 0 < K := by dsimp [K]; exact_mod_cast hk
  have hz : N = 3*K ∨ (2*N ≤ 7*K ∧ 7*K ≤ 2*N+1) ∨ (N = 5 ∧ K = 2) := by
    dsimp [N,K]; omega
  have atOne (ha : K=1) (hb : N=3) : False :=
    seed3at1 F (by simpa only [hb] using init) (by simpa only [ha,hb] using step)
  rcases hz with hn | hend | ⟨hn,hk⟩
  · by_cases h1 : K=1
    · exact atOne h1 (by omega)
    exact threeLine K (by omega) F (by simpa only [hn] using init) (by simpa only [hn] using step)
  · by_cases h1 : K=1
    · exact atOne h1 (by omega)
    by_cases h2 : K=2
    · have h7 : N=7 := by omega
      exact seed7at2 F (by simpa only [h7] using init) (by simpa only [h2,h7] using step)
    by_cases odd : K % 2 = 1
    · let q := K/2
      have he : K=2*q+1 := by dsimp [q]; omega
      have ne : N=7*q+3 := by omega
      exact upperOdd q (by omega) F (by simpa only [ne] using init) (by simpa only [he,ne] using step)
    let q := K/6
    have eqs : K=6*q ∨ K=6*q+2 ∨ K=6*q+4 := by dsimp [q]; omega
    rcases eqs with e | e | e
    · have ne : N=21*q := by omega
      exact upperSix q (by omega) F (by simpa only [ne] using init) (by simpa only [e,ne] using step)
    · have ne : N=21*q+7 := by omega
      exact upperSixTwo q (by omega) F (by simpa only [ne] using init) (by simpa only [e,ne] using step)
    · have ne : N=21*q+14 := by omega
      exact upperSixFour q (by omega) F (by simpa only [ne] using init) (by simpa only [e,ne] using step)
  · exact seed5at2 F (by simpa only [hn] using init) (by simpa only [hk,hn] using step)


private theorem smallSeven : ¬ Immortal 7 3 := by
  intro inf
  obtain ⟨f,init,st⟩ := extendTrajectory (by decide) inf
  have step : ∀ i : ℤ, 7 < i → f (i-3) < i ∧ f (i-7) < i ∧ f i = f (i-f (i-3)) + f (i-f (i-7)) := st
  have h5 : f 5 = 5 := init 5 (by decide) (by decide)
  have h1 : f 1 = 1 := init 1 (by decide) (by decide)
  have h3 : f 3 = 3 := init 3 (by decide) (by decide)
  have h7 : f 7 = 7 := init 7 (by decide) (by decide)
  have h8 : f 8 = 10 := evalRow (i := (8 : ℤ)) step (by decide) h5 h1 h3 h7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4 : f 4 = 4 := init 4 (by decide) (by decide)
  have h11 : f 11 = 8 := evalRow (i := (11 : ℤ)) step (by decide) h8 h4 h1 h7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h6 : f 6 = 6 := init 6 (by decide) (by decide)
  have h14 : f 14 = 13 := evalRow (i := (14 : ℤ)) step (by decide) h11 h7 h6 h7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h10 : f 10 = 10 := evalRow (i := (10 : ℤ)) step (by decide) h7 h3 h3 h7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h17 : f 17 = 11 := evalRow (i := (17 : ℤ)) step (by decide) h14 h10 h4 h7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h13 : f 13 = 10 := evalRow (i := (13 : ℤ)) step (by decide) h10 h6 h3 h7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 : f 2 = 2 := init 2 (by decide) (by decide)
  have h9 : f 9 = 10 := evalRow (i := (9 : ℤ)) step (by decide) h6 h2 h3 h7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h20 : f 20 = 20 := evalRow (i := (20 : ℤ)) step (by decide) h17 h13 h9 h10 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h16 : f 16 = 12 := evalRow (i := (16 : ℤ)) step (by decide) h13 h9 h6 h6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h23 : f 23 = 11 := evalRow (i := (23 : ℤ)) step (by decide) h20 h16 h3 h11 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h12 : f 12 = 9 := evalRow (i := (12 : ℤ)) step (by decide) h9 h5 h2 h7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h19 : f 19 = 17 := evalRow (i := (19 : ℤ)) step (by decide) h16 h12 h7 h10 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h15 : f 15 = 11 := evalRow (i := (15 : ℤ)) step (by decide) h12 h8 h6 h5 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h26 : f 26 = 21 := evalRow (i := (26 : ℤ)) step (by decide) h23 h19 h15 h9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h22 : f 22 = 13 := evalRow (i := (22 : ℤ)) step (by decide) h19 h15 h5 h11 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h29 : f 29 = 22 := evalRow (i := (29 : ℤ)) step (by decide) h26 h22 h8 h16 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h18 : f 18 = 17 := evalRow (i := (18 : ℤ)) step (by decide) h15 h11 h7 h10 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h25 : f 25 = 19 := evalRow (i := (25 : ℤ)) step (by decide) h22 h18 h12 h8 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h32 : f 32 = 20 := evalRow (i := (32 : ℤ)) step (by decide) h29 h25 h10 h13 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h21 : f 21 = 14 := evalRow (i := (21 : ℤ)) step (by decide) h18 h14 h4 h8 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h28 : f 28 = 23 := evalRow (i := (28 : ℤ)) step (by decide) h25 h21 h9 h14 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h35 : f 35 = 20 := evalRow (i := (35 : ℤ)) step (by decide) h32 h28 h15 h12 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h24 : f 24 = 20 := evalRow (i := (24 : ℤ)) step (by decide) h21 h17 h10 h13 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h31 : f 31 = 18 := evalRow (i := (31 : ℤ)) step (by decide) h28 h24 h8 h11 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h38 : f 38 = 37 := evalRow (i := (38 : ℤ)) step (by decide) h35 h31 h18 h20 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h27 : f 27 = 14 := evalRow (i := (27 : ℤ)) step (by decide) h24 h20 h7 h7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h34 : f 34 = 32 := evalRow (i := (34 : ℤ)) step (by decide) h31 h27 h16 h20 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h41 : f 41 = 14 := evalRow (i := (41 : ℤ)) step (by decide) h38 h34 h4 h9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h30 : f 30 = 29 := evalRow (i := (30 : ℤ)) step (by decide) h27 h23 h16 h19 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h37 : f 37 = 15 := evalRow (i := (37 : ℤ)) step (by decide) h34 h30 h5 h8 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h44 : f 44 = 51 := evalRow (i := (44 : ℤ)) step (by decide) h41 h37 h30 h29 (by decide) (by decide) (by decide) (by decide) (by decide)
  have bad := (step 47 (by decide)).1
  change f 44 < 47 at bad
  rw [h44] at bad
  exact (by decide : ¬ (51 : ℤ) < 47) bad




/-- Every identity-seeded recurrence with 9k/4 < n ≤ 7k/2 has a forbidden parent
index. The two sides of 3k use different evaluations, and the boundary trace is
handled separately. These arguments give upper bounds on lifetimes. -/
theorem upper_band {n k : ℕ} (hk : 0 < k) (lo : 9*k < 4*n) (hi : 2*n ≤ 7*k) :
    ¬ Immortal n k := by
  by_cases endpt : n = 3*k ∨ n = (7*k)/2 ∨ (n = 5 ∧ k = 2)
  · exact mortality_upper_boundaries hk endpt
  by_cases small : n = 7 ∧ k = 3
  · obtain ⟨rfl,rfl⟩ := small
    exact smallSeven
  have klarge : 3 ≤ k := by
    by_contra! h
    interval_cases k <;> norm_num at * <;> omega
  have gap : 2*k+2 ≤ n := by
    by_cases four : 4 ≤ k
    · omega
    have three : k=3 := by omega
    subst k
    norm_num at *
    omega
  intro immort
  obtain ⟨F,init,step⟩ := extendTrajectory (by omega) immort
  by_cases a : 2*n ≤ 5*k
  · exact aboveTwo n k (by omega) (by omega) (by omega) F init step
  by_cases b : n < 3*k
  · exact belowThree n k (by omega) (by omega) (by omega) F init step
  exact aboveThree n k (by omega) (by omega) (by omega) F init step

end HofstadterMortality

-- ===== Glue: H1 band 2n<7k =====
/-- Copied target (verbatim shape from OMAReductions.R_oeis_a240821_R2_H3_R1.H1). -/
def H1Target : Prop := ∀ n k : ℕ, 1 ≤ k → k < n → n.Coprime k →
    n ≠ 2*k → n ≠ 4*k → (k < 128 ∧ n < k+5 ∨ 26*k < 25*n) → 2*n < 7*k → ¬ OMA.S_oeis_a240821.Immortal n k

/-- Ratio r<3/2: Lifetime.lowerBand. -/
theorem band_lt_three_halves (n k : ℕ) (hk : 1 ≤ k) (hkn : k < n)
    (h2 : n ≠ 2*k) (hr : 2*n < 3*k) : ¬ OMA.S_oeis_a240821.Immortal n k :=
  Lifetime.lowerBand n k hk (by omega) hr

/-- Ratio 3/2 ≤ r ≤ 9/4, r ≠ 2: HofstadterMiddle below 7/4, HofstadterStrips at/above. -/
theorem band_mid (n k : ℕ) (hk : 1 ≤ k) (h2 : n ≠ 2*k)
    (lo : 3*k ≤ 2*n) (hi : 4*n ≤ 9*k) : ¬ OMA.S_oeis_a240821.Immortal n k := by
  by_cases edge : 4*n < 7*k
  · exact HofstadterMiddle.mortality_left_of_seven_fourths n k (by omega) lo edge
  · exact HofstadterStrips.mortality_near_two n k (by omega) (by omega) hi h2

/-- Ratio 9/4 < r ≤ 7/2: HofstadterMortality.upper_band. -/
theorem band_upper (n k : ℕ) (hk : 1 ≤ k) (lo : 9*k < 4*n) (hi : 2*n < 7*k) :
    ¬ OMA.S_oeis_a240821.Immortal n k :=
  HofstadterMortality.upper_band (by omega) lo (by omega)

/-- The full H1 statement. The disjunction, coprimality, n≠4k and the
128-cutoff are not needed: the three ratio bands above cover
26k<25n and 2n<7k (in fact every case of 2n<7k except n=2k, already
excluded, and n=k, excluded by k<n; the n=3k, 5k/3, 7k/2 boundaries
are inside the copied theorems). -/
theorem H1_band : H1Target := by
  intro n k hk hkn _hcop h2 _h4 _hsplit hband
  by_cases r15 : 2*n < 3*k
  · exact band_lt_three_halves n k hk hkn h2 r15
  by_cases r225 : 4*n ≤ 9*k
  · exact band_mid n k hk h2 (by omega) r225
  exact band_upper n k hk (by omega) hband

/-- Solution of step oeis-a240821.R2.H3.R1.H1. The reduction hypothesis H1
unfolds to exactly H1Target above, with the same Immortal constant. -/
theorem OMA.solution : OMA.R_oeis_a240821_R2_H3_R1.H1 := H1_band
