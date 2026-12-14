import OMAStatements.S_mo_323635

namespace OMA.S_mo_323635.Helper

private lemma part1 (n : ℕ) (_hn : 2 ≤ n) :
    Homology0Iso (hochschildZ n) (zmodAb n) ∧
    ∀ k : ℕ, IsExactAt (hochschildZ n) k := by
  constructor
  · refine ⟨⟨id, fun _ _ => rfl⟩, fun h => ⟨h, rfl⟩, fun z => ?_⟩
    change z = (0 : ZMod n) ↔ ∃ _ : ZMod n, (0 : ZMod n) = z
    exact ⟨fun h => ⟨0, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩
  · intro k x hx
    by_cases hk : k % 2 = 0
    · have hk1 : (k + 1) % 2 ≠ 0 := by omega
      exact ⟨x, by simp [hochschildZ, hk1]; rfl⟩
    · have hk1 : (k + 1) % 2 = 0 := by omega
      have hx0 : x = (zmodAb n).zero := by
        simpa [hochschildZ, hk] using hx
      exact ⟨(zmodAb n).zero, by simp [hochschildZ, hk1, hx0]⟩

private lemma liftU (p q : ℤ) (x : quadEnvAb.Carrier)
    (h₁ : x.1 - q * x.2.2.2 = 0)
    (h₂ : x.2.1 + x.2.2.1 - p * x.2.2.2 = 0) :
    (quadEnvMulU p q).toFun (x.2.1, 0, x.2.2.2, 0) = x := by
  change (-q * 0 + q * x.2.2.2, x.2.1 - p * 0 + q * 0,
    -x.2.1 + p * x.2.2.2 - q * 0, -0 + x.2.2.2) = x
  simp only [mul_zero, zero_add, sub_zero, add_zero, neg_zero]
  exact Prod.ext (by omega) (Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl))

private lemma part2 (p q : ℤ) :
    (∀ y : quadRingAb.Carrier, ∃ x : quadEnvAb.Carrier, (quadEnvMu p q).toFun x = y) ∧
    ∀ k : ℕ, IsExactAt (quadFreeRes p q) k := by
  constructor
  · intro y
    exact ⟨(y.1, y.2, 0, 0), by simp [quadEnvMu] <;> rfl⟩
  · intro k x hx
    cases k with
    | zero =>
      change (x.1 - q * x.2.2.2, x.2.1 + x.2.2.1 - p * x.2.2.2) =
        ((0 : ℤ), (0 : ℤ)) at hx
      exact ⟨_, liftU p q x (congrArg Prod.fst hx) (congrArg Prod.snd hx)⟩
    | succ m =>
      change ((if m % 2 = 0 then quadEnvMulU p q else quadEnvMulV p q).toFun x) =
        quadEnvAb.zero at hx
      by_cases hm : m % 2 = 0
      · have hm1 : (m + 1) % 2 ≠ 0 := by omega
        rw [if_pos hm] at hx
        have h₁ : x.1 - p * x.2.1 + q * x.2.2.2 = 0 :=
          congrArg (fun t : quadEnvAb.Carrier => t.2.1) hx
        have h₂ : -x.2.1 + x.2.2.1 = 0 :=
          congrArg (fun t : quadEnvAb.Carrier => t.2.2.2) hx
        refine ⟨(x.2.1, x.2.2.2, 0, 0), ?_⟩
        change (if (m + 1) % 2 = 0 then quadEnvMulU p q else quadEnvMulV p q).toFun
          (x.2.1, x.2.2.2, 0, 0) = x
        rw [if_neg hm1]
        simp only [quadEnvMulV, mul_zero, sub_zero, add_zero]
        exact Prod.ext (by omega) (Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl))
      · have hm1 : (m + 1) % 2 = 0 := by omega
        rw [if_neg hm] at hx
        refine ⟨(x.2.1, 0, x.2.2.2, 0), ?_⟩
        change (if (m + 1) % 2 = 0 then quadEnvMulU p q else quadEnvMulV p q).toFun
          (x.2.1, 0, x.2.2.2, 0) = x
        rw [if_pos hm1]
        exact liftU p q x (congrArg (fun t : quadEnvAb.Carrier => t.2.1) hx)
          (congrArg (fun t : quadEnvAb.Carrier => t.2.2.2) hx)

private lemma quad_even (p q : ℤ) (n k : ℕ) (h : k % 2 = 0) (x : ZMod n × ZMod n) :
    ((hochschildQuad p q n).d k).toFun x = (0, 0) := by
  simp only [hochschildQuad]
  rw [if_pos h]
  rfl

private lemma quad_odd (p q : ℤ) (n k : ℕ) (h : k % 2 ≠ 0) (x : ZMod n × ZMod n) :
    ((hochschildQuad p q n).d k).toFun x = (quadDerivMul p q n).toFun x := by
  simp only [hochschildQuad, if_neg h]

private lemma part3 (p q : ℤ) (n : ℕ) (_hn : 2 ≤ n) :
    Homology0Iso (hochschildQuad p q n) (zmodSqAb n) ∧
    (Int.gcd (p ^ 2 - 4 * q) n = 1 → ∀ k : ℕ, IsExactAt (hochschildQuad p q n) k) := by
  constructor
  · refine ⟨⟨id, fun _ _ => rfl⟩, fun h => ⟨h, rfl⟩, fun z => ?_⟩
    change z = (0, 0) ↔ ∃ _ : ZMod n × ZMod n, (0, 0) = z
    exact ⟨fun h => ⟨(0, 0), h.symm⟩, fun ⟨_, h⟩ => h.symm⟩
  · intro hgcd k x hx
    let u : ZMod n := Int.gcdA (p ^ 2 - 4 * q) n
    have hbez : (p ^ 2 - 4 * q) * Int.gcdA (p ^ 2 - 4 * q) n +
        (n : ℤ) * Int.gcdB (p ^ 2 - 4 * q) n = 1 := by
      rw [← Int.gcd_eq_gcd_ab, hgcd]
      rfl
    have hu : ((p : ZMod n) ^ 2 - 4 * (q : ZMod n)) * u = 1 := by
      have hc := congrArg (Int.cast : ℤ → ZMod n) hbez
      push_cast at hc
      simpa only [ZMod.natCast_self, zero_mul, add_zero] using hc
    let D : ZMod n × ZMod n → ZMod n × ZMod n := (quadDerivMul p q n).toFun
    let scale : ZMod n × ZMod n → ZMod n × ZMod n := fun z => (u * z.1, u * z.2)
    have hD (z : ZMod n × ZMod n) :
        D (scale (D z)) =
          ((((p : ZMod n) ^ 2 - 4 * (q : ZMod n)) * u) * z.1,
           (((p : ZMod n) ^ 2 - 4 * (q : ZMod n)) * u) * z.2) := by
      dsimp only [D, scale, quadDerivMul]
      apply Prod.ext <;> dsimp only <;> ring
    have hinv (z : ZMod n × ZMod n) : D (scale (D z)) = z := by
      simpa only [hu, one_mul] using hD z
    by_cases hk : k % 2 = 0
    · have hk1 : (k + 1) % 2 ≠ 0 := by omega
      refine ⟨scale (D x), ?_⟩
      rw [quad_odd p q n (k + 1) hk1]
      exact hinv x
    · have hk1 : (k + 1) % 2 = 0 := by omega
      have hx' : D x = (0, 0) := (quad_odd p q n k hk x).symm.trans hx
      have hx0 : (0, 0) = x := by
        have h := hinv x
        rw [hx'] at h
        simpa [D, scale, quadDerivMul] using h
      exact ⟨(0, 0), (quad_even p q n (k + 1) hk1 (0, 0)).trans hx0⟩

private lemma gauss_odd (n k : ℕ) (hk : k % 2 ≠ 0) (x : ZMod n × ZMod n) :
    ((hochschildQuad 0 1 n).d k).toFun x = (-(2 * x.2), 2 * x.1) := by
  rw [quad_odd 0 1 n k hk]
  simp [quadDerivMul]
  rfl

private lemma two_torsion {n m : ℕ} [NeZero n] (hn : 2 * m = n)
    (x : ZMod n) (hx : 2 * x = 0) : x = 0 ∨ x = (m : ZMod n) := by
  have hc : ((2 * x.val : ℕ) : ZMod n) = 0 := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val] using hx
  obtain ⟨t, ht⟩ := (ZMod.natCast_eq_zero_iff (2 * x.val) n).mp hc
  have hlt := ZMod.val_lt x
  have hv : x.val = 0 ∨ x.val = m := by
    rcases t with _ | _ | t
    · left
      change 2 * x.val = 0 at ht
      omega
    · right
      rw [Nat.zero_add, mul_one] at ht
      omega
    · have ht' : n * (t + 2) = n * t + 2 * n := by ring
      rw [ht'] at ht
      omega
  rcases hv with h | h <;> rw [← ZMod.natCast_zmod_val x, h]
  · exact Or.inl (Nat.cast_zero)
  · exact Or.inr rfl

private lemma even_cokernel (n k : ℕ) (hn : 2 ≤ n) (he : n % 2 = 0)
    (hk : k % 2 = 0) : HomologySuccIso (hochschildQuad 0 1 n) k (zmodSqAb 2) := by
  let : NeZero n := ⟨by omega⟩
  have hk1 : (k + 1) % 2 ≠ 0 := by omega
  have hdvd : 2 ∣ n := Nat.dvd_of_mod_eq_zero he
  let φ := ZMod.castHom hdvd (ZMod 2)
  have hφ (c : ZMod n) (hc : φ c = 0) : ∃ a : ZMod n, 2 * a = c := by
    have hc' : (c.val : ZMod 2) = 0 := by
      rw [← map_natCast φ c.val, ZMod.natCast_zmod_val]
      exact hc
    obtain ⟨a, ha⟩ := (ZMod.natCast_eq_zero_iff c.val 2).mp hc'
    refine ⟨(a : ZMod n), ?_⟩
    calc
      2 * (a : ZMod n) = ((2 * a : ℕ) : ZMod n) := by simp
      _ = c := by rw [← ha, ZMod.natCast_zmod_val]
  have hφ2 (a : ZMod n) : φ (2 * a) = 0 := by
    rw [map_mul, map_ofNat]
    exact zero_mul _
  refine ⟨fun z => (φ z.1, φ z.2), ?_, ?_, ?_⟩
  · intro x y _ _
    exact Prod.ext (φ.map_add x.1 y.1) (φ.map_add x.2 y.2)
  · intro h
    obtain ⟨a, ha⟩ := ZMod.castHom_surjective hdvd h.1
    obtain ⟨b, hb⟩ := ZMod.castHom_surjective hdvd h.2
    exact ⟨(a, b), quad_even 0 1 n k hk _, Prod.ext ha hb⟩
  · intro z _
    change (φ z.1, φ z.2) = (0, 0) ↔
      ∃ b : ZMod n × ZMod n, ((hochschildQuad 0 1 n).d (k + 1)).toFun b = z
    simp only [gauss_odd n (k + 1) hk1]
    constructor
    · intro hz
      obtain ⟨a, ha⟩ := hφ z.1 (congrArg Prod.fst hz)
      obtain ⟨b, hb⟩ := hφ z.2 (congrArg Prod.snd hz)
      exact ⟨(b, -a), Prod.ext (by simpa only [mul_neg, neg_neg] using ha) hb⟩
    · rintro ⟨b, rfl⟩
      exact Prod.ext (by simp only [map_neg, hφ2, neg_zero]) (hφ2 b.1)

private lemma even_kernel (n k : ℕ) (hn : 2 ≤ n) (he : n % 2 = 0)
    (hk : k % 2 ≠ 0) : HomologySuccIso (hochschildQuad 0 1 n) k (zmodSqAb 2) := by
  let : NeZero n := ⟨by omega⟩
  have hk1 : (k + 1) % 2 = 0 := by omega
  let m := n / 2
  have hm : 2 * m = n := by dsimp [m]; omega
  have hm0 : (m : ZMod n) ≠ 0 := by
    have hlt : m < n := by omega
    intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hv
    omega
  have h2m : (2 : ZMod n) * (m : ZMod n) = 0 := by
    rw [← Nat.cast_ofNat, ← Nat.cast_mul, hm, ZMod.natCast_self]
  let f (a : ZMod n) : ZMod 2 := if a = 0 then 0 else 1
  have fzero (a : ZMod n) : f a = 0 ↔ a = 0 := by
    by_cases ha : a = 0 <;> simp [f, ha]
  have fadd (a b : ZMod n) (ha : 2 * a = 0) (hb : 2 * b = 0) :
      f (a + b) = f a + f b := by
    rcases two_torsion hm a ha with rfl | rfl
    · simp [f]
    · rcases two_torsion hm b hb with rfl | rfl
      · simp [f]
      · rw [← two_mul, h2m]
        simpa only [f, if_pos rfl, if_neg hm0] using
          (show (0 : ZMod 2) = 1 + 1 by decide)
  have fsurj (c : ZMod 2) : ∃ a : ZMod n, 2 * a = 0 ∧ f a = c := by
    have hlt := ZMod.val_lt c
    rcases (by omega : c.val = 0 ∨ c.val = 1) with h | h
    · refine ⟨0, mul_zero _, ?_⟩
      rw [← ZMod.natCast_zmod_val c, h]
      simp [f]
    · refine ⟨(m : ZMod n), h2m, ?_⟩
      rw [← ZMod.natCast_zmod_val c, h]
      simp [f, hm0]
  have hker (x : ZMod n × ZMod n)
      (hx : ((hochschildQuad 0 1 n).d k).toFun x = (0, 0)) :
      2 * x.1 = 0 ∧ 2 * x.2 = 0 := by
    rw [gauss_odd n k hk] at hx
    exact ⟨congrArg Prod.snd hx, neg_eq_zero.mp (congrArg Prod.fst hx)⟩
  refine ⟨fun z => (f z.1, f z.2), ?_, ?_, ?_⟩
  · intro x y hx hy
    exact Prod.ext (fadd x.1 y.1 (hker x hx).1 (hker y hy).1)
      (fadd x.2 y.2 (hker x hx).2 (hker y hy).2)
  · intro h
    obtain ⟨a, ha, hfa⟩ := fsurj h.1
    obtain ⟨b, hb, hfb⟩ := fsurj h.2
    refine ⟨(a, b), ?_, Prod.ext hfa hfb⟩
    change ((hochschildQuad 0 1 n).d k).toFun (a, b) = ((0, 0) : ZMod n × ZMod n)
    rw [gauss_odd n k hk]
    exact Prod.ext (by simp only [hb, neg_zero]) ha
  · intro z _
    change (f z.1, f z.2) = (0, 0) ↔
      ∃ b : ZMod n × ZMod n, ((hochschildQuad 0 1 n).d (k + 1)).toFun b = z
    simp only [quad_even 0 1 n (k + 1) hk1]
    constructor
    · intro hz
      exact ⟨(0, 0), (Prod.ext ((fzero z.1).mp (congrArg Prod.fst hz))
        ((fzero z.2).mp (congrArg Prod.snd hz))).symm⟩
    · rintro ⟨_, rfl⟩
      exact Prod.ext ((fzero 0).mpr rfl) ((fzero 0).mpr rfl)

private lemma part4 (n : ℕ) (hn : 2 ≤ n) :
    (n % 2 = 1 → ∀ k : ℕ, IsExactAt (hochschildQuad 0 1 n) k) ∧
    (n % 2 = 0 → ∀ k : ℕ, HomologySuccIso (hochschildQuad 0 1 n) k (zmodSqAb 2)) := by
  constructor
  · intro he
    apply (part3 0 1 n hn).2
    change Nat.gcd 4 n = 1
    rw [Nat.gcd_rec 4 n]
    rcases (by omega : n % 4 = 1 ∨ n % 4 = 3) with h | h <;> rw [h] <;> decide
  · intro he k
    by_cases hk : k % 2 = 0
    · exact even_cokernel n k hn he hk
    · exact even_kernel n k hn he hk

end OMA.S_mo_323635.Helper

theorem OMA.solution : type_of% @OMA.S_mo_323635.main :=
  ⟨OMA.S_mo_323635.Helper.part1,
   OMA.S_mo_323635.Helper.part2,
   OMA.S_mo_323635.Helper.part3,
   OMA.S_mo_323635.Helper.part4⟩
