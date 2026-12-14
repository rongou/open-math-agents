import OMAStatements.S_mo_185823
import Mathlib

-- Credit: @pankajarm

open OMA.S_mo_185823

namespace OMA.X185w7B

theorem invComm {R : Type} [Ring R] {X Y Rx : R} (h1 : X * Rx = 1) (h2 : Rx * X = 1)
    (hc : X * Y = Y * X) : Rx * Y = Y * Rx :=
  calc Rx * Y = Rx * Y * (X * Rx) := by rw [h1, mul_one]
    _ = Rx * (X * Y) * Rx := by rw [hc]; noncomm_ring
    _ = (Rx * X) * Y * Rx := by noncomm_ring
    _ = Y * Rx := by rw [h2, one_mul]

theorem subComm {R : Type} [Ring R] (a b A : R) (hab : a * b = b * a) (ha : a * A = A * a)
    (hb : b * A = A * b) : (a - A) * (b - A) = (b - A) * (a - A) := by
  rw [sub_mul, mul_sub, mul_sub, sub_mul, mul_sub, mul_sub, hab, ha, hb]
  abel

theorem part1 {F 𝒜 : Type} [Field F] [Ring 𝒜] (ι : F → 𝒜)
    (hsub : ∀ a b, ι (a - b) = ι a - ι b) (hc : ∀ c x, ι c * x = x * ι c)
    (s t : F) (A Rs Rt : 𝒜) (hs : (ι s - A) * Rs = 1 ∧ Rs * (ι s - A) = 1)
    (ht : (ι t - A) * Rt = 1 ∧ Rt * (ι t - A) = 1) :
    Rs - Rt = ι (t - s) * (Rs * Rt) ∧ Rs * Rt = Rt * Rs := by
  have hXY := subComm (ι s) (ι t) A (hc s (ι t)) (hc s A) (hc t A)
  have h1 : Rs * (ι t - A) = (ι t - A) * Rs := invComm hs.1 hs.2 hXY
  refine ⟨?_, ?_⟩
  · calc Rs - Rt = Rs * ((ι t - A) * Rt) - (Rs * (ι s - A)) * Rt := by
          rw [ht.1, hs.2, mul_one, one_mul]
      _ = Rs * ((ι t - A) - (ι s - A)) * Rt := by noncomm_ring
      _ = Rs * ι (t - s) * Rt := by rw [hsub]; congr 2; abel
      _ = ι (t - s) * (Rs * Rt) := by rw [← hc, mul_assoc]
  · exact (invComm ht.1 ht.2 h1.symm).symm

theorem part2 {F 𝒜 : Type} [Ring 𝒜] (ι : F → 𝒜)
    (s : F) (A B RsA RsB : 𝒜) (hA : (ι s - A) * RsA = 1 ∧ RsA * (ι s - A) = 1)
    (hB : (ι s - B) * RsB = 1 ∧ RsB * (ι s - B) = 1) :
    RsA - RsB = RsA * (A - B) * RsB ∧ RsA - RsB = RsB * (A - B) * RsA := by
  refine ⟨?_, ?_⟩
  · calc RsA - RsB = RsA * ((ι s - B) * RsB) - (RsA * (ι s - A)) * RsB := by
          rw [hB.1, hA.2, mul_one, one_mul]
      _ = RsA * (A - B) * RsB := by noncomm_ring
  · calc RsA - RsB = (RsB * (ι s - B)) * RsA - RsB * ((ι s - A) * RsA) := by
          rw [hB.2, hA.1, mul_one, one_mul]
      _ = RsB * (A - B) * RsA := by noncomm_ring

theorem part3 {F 𝒜 : Type} [Field F] [Ring 𝒜] (ι : F → 𝒜)
    (hsub : ∀ a b, ι (a - b) = ι a - ι b) (hc : ∀ c x, ι c * x = x * ι c)
    (R : F → 𝒜) (s₀ : F) (B : 𝒜)
    (hR : ∀ s t, R s - R t = ι (t - s) * (R s * R t))
    (hcomm : ∀ s, R s₀ * R s = R s * R s₀) (h1 : R s₀ * B = 1) (h2 : B * R s₀ = 1) (s : F) :
    (ι s - (ι s₀ - B)) * R s = 1 ∧ R s * (ι s - (ι s₀ - B)) = 1 := by
  have e := hR s₀ s
  have hl : 1 - B * R s = ι (s - s₀) * R s := by
    have := congrArg (fun z => B * z) e
    simp only [mul_sub] at this
    rw [h2] at this
    rw [this, ← mul_assoc, ← hc, mul_assoc, ← mul_assoc B, h2, one_mul]
  have hr : 1 - R s * B = ι (s - s₀) * R s := by
    have := congrArg (fun z => z * B) e
    simp only [sub_mul] at this
    rw [h1] at this
    rw [this, hcomm, mul_assoc, mul_assoc, h1, mul_one]
  have hx : ι s - (ι s₀ - B) = ι (s - s₀) + B := by rw [hsub]; abel
  rw [hx]
  refine ⟨?_, ?_⟩
  · rw [add_mul, ← hl]; abel
  · rw [mul_add, ← hc, ← hr]; abel

theorem part4 {F 𝒜 : Type} [Field F] [Ring 𝒜] (ι : F → 𝒜) (R : F → 𝒜)
    (hc : ∀ c x, ι c * x = x * ι c)
    (hR : ∀ s t, R s - R t = ι (t - s) * (R s * R t))
    (hcomm : ∀ s t, R s * R t = R t * R s) :
    (∀ s t : F, ∀ x : 𝒜, R s * x = 0 ↔ R t * x = 0) ∧
    (∀ s t : F, ∀ y : 𝒜, (∃ x : 𝒜, R s * x = y) ↔ (∃ x : 𝒜, R t * x = y)) := by
  have ker : ∀ s t x, R s * x = 0 → R t * x = 0 := by
    intro s t x h
    have e := congrArg (fun z => z * x) (hR s t)
    simp only [sub_mul] at e
    rw [hcomm s t, mul_assoc, mul_assoc, h, mul_zero, mul_zero, zero_sub, neg_eq_zero] at e
    exact e
  have img : ∀ s t y, (∃ x, R s * x = y) → (∃ x, R t * x = y) := by
    rintro s t y ⟨x, rfl⟩
    refine ⟨x + ι (t - s) * (R s * x), ?_⟩
    have e := congrArg (fun z => z * x) (hR s t)
    simp only [sub_mul] at e
    have e' : R s * x = R t * x + ι (t - s) * (R s * R t) * x := by rw [← e]; abel
    have e'' : R t * x + R t * (ι (t - s) * (R s * x)) =
        R t * x + ι (t - s) * (R s * R t) * x := by
      congr 1
      rw [hcomm s t, ← mul_assoc (R t) (ι _), ← hc]
      simp only [mul_assoc]
    rw [mul_add, e'', ← e']
  exact ⟨fun s t x => ⟨ker s t x, ker t s x⟩, fun s t y => ⟨img s t y, img t s y⟩⟩

theorem part5 {F 𝒜 : Type} [Field F] [Ring 𝒜] (ι : F → 𝒜)
    (h1 : ι 1 = 1) (hsub : ∀ a b, ι (a - b) = ι a - ι b) (hmul : ∀ a b, ι (a * b) = ι a * ι b)
    (hc : ∀ c x, ι c * x = x * ι c)
    (s lam mu : F) (A Rs v g : 𝒜) (hs : (ι s - A) * Rs = 1 ∧ Rs * (ι s - A) = 1) :
    (A * v = ι lam * v → s ≠ lam → Rs * v = ι (s - lam)⁻¹ * v) ∧
    (Rs * v = ι mu * v → mu ≠ 0 → A * v = ι (s - mu⁻¹) * v) ∧
    (g * A = A * g → (∀ c, g * ι c = ι c * g) → g * Rs = Rs * g) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hv hne
    have hne' : s - lam ≠ 0 := sub_ne_zero.mpr hne
    have e1 : (ι s - A) * v = ι (s - lam) * v := by rw [sub_mul, hv, hsub, sub_mul]
    have e2 : v = ι (s - lam)⁻¹ * ((ι s - A) * v) := by
      rw [e1, ← mul_assoc, ← hmul, inv_mul_cancel₀ hne', h1, one_mul]
    calc Rs * v = Rs * (ι (s - lam)⁻¹ * ((ι s - A) * v)) := by rw [← e2]
      _ = ι (s - lam)⁻¹ * ((Rs * (ι s - A)) * v) := by
          rw [← mul_assoc, ← hc, mul_assoc, mul_assoc]
      _ = ι (s - lam)⁻¹ * v := by rw [hs.2, one_mul]
  · intro hv hne
    have e1 : v = ι mu * ((ι s - A) * v) := by
      calc v = (ι s - A) * (Rs * v) := by rw [← mul_assoc, hs.1, one_mul]
        _ = ι mu * ((ι s - A) * v) := by rw [hv, ← mul_assoc, ← hc, mul_assoc]
    have e2 : (ι s - A) * v = ι mu⁻¹ * v := by
      conv_rhs => rw [e1]
      rw [← mul_assoc, ← hmul, inv_mul_cancel₀ hne, h1, one_mul]
    rw [sub_mul] at e2
    rw [hsub, sub_mul, ← e2]; abel
  · intro hgA hgc
    have hX : g * (ι s - A) = (ι s - A) * g := by rw [mul_sub, sub_mul, hgc, hgA]
    exact (invComm hs.1 hs.2 hX.symm).symm

theorem part6 {F 𝒜 : Type} [Field F] [Ring 𝒜] (ι : F → 𝒜)
    (h1 : ι 1 = 1) (hmul : ∀ a b, ι (a * b) = ι a * ι b) (hc : ∀ c x, ι c * x = x * ι c)
    (s : F) (A Rs : 𝒜) (n : ℕ) (hs0 : s ≠ 0) (hs : (ι s - A) * Rs = 1 ∧ Rs * (ι s - A) = 1) :
    (ι s - A) * neumannSum ι s A n = 1 - ι (s⁻¹ ^ n) * A ^ n ∧
    Rs = neumannSum ι s A n + ι (s⁻¹ ^ n) * (A ^ n * Rs) := by
  have key : ∀ n, (ι s - A) * neumannSum ι s A n = 1 - ι (s⁻¹ ^ n) * A ^ n := by
    intro n
    induction n with
    | zero => simp [neumannSum, h1]
    | succ n ih =>
      rw [neumannSum, mul_add, ih, sub_mul, ← mul_assoc, ← hmul, ← mul_assoc, ← hc, mul_assoc,
        ← pow_succ']
      have : s * s⁻¹ ^ (n + 1) = s⁻¹ ^ n := by
        rw [pow_succ, ← mul_assoc, mul_comm s, mul_assoc, mul_inv_cancel₀ hs0, mul_one]
      rw [this]; abel
  refine ⟨key n, ?_⟩
  have hRA : Rs * A = A * Rs := by
    apply invComm hs.1 hs.2
    rw [sub_mul, mul_sub, hc]
  have hRAn : Rs * A ^ n = A ^ n * Rs := ((Commute.pow_right hRA n) : _)
  have e := congrArg (fun z => Rs * z) (key n)
  rw [← mul_assoc, hs.2, one_mul, mul_sub, mul_one, ← mul_assoc, ← hc, mul_assoc, hRAn] at e
  rw [e]; abel

theorem part7 {F 𝒜 : Type} [Field F] [Ring 𝒜] (ι : F → 𝒜) (conj : F → F) (star : 𝒜 → 𝒜)
    (hneg : ∀ a, ι (-a) = -ι a) (hc : ∀ c x, ι c * x = x * ι c) (hs1 : star 1 = 1)
    (hsm : ∀ x y, star (x * y) = star y * star x) (hss : ∀ x y, star (x - y) = star x - star y)
    (hsn : ∀ x, star (-x) = -star x) (hsi : ∀ c, star (ι c) = ι (conj c))
    (i : F) (A Rm : 𝒜) (hci : conj i = -i) (hA : star A = A)
    (hR : (ι (-i) - A) * Rm = 1 ∧ Rm * (ι (-i) - A) = 1) :
    cayleyTransform ι i A Rm * star (cayleyTransform ι i A Rm) = 1 ∧
    star (cayleyTransform ι i A Rm) * cayleyTransform ι i A Rm = 1 := by
  rw [hneg] at hR
  have hsR1 := congrArg star hR.1
  have hsR2 := congrArg star hR.2
  simp only [hsm, hs1, hss, hsn, hsi, hci, hneg, neg_neg, hA] at hsR1 hsR2
  have hPM : (A + ι i) * (A - ι i) = (A - ι i) * (A + ι i) := by
    simp only [add_mul, mul_add, sub_mul, mul_sub, hc i A]; abel
  have hPQ : (A + ι i) * (-Rm) = 1 := by
    rw [mul_neg, ← neg_mul, neg_add, ← sub_eq_neg_add, hR.1]
  have hQP : (-Rm) * (A + ι i) = 1 := by
    rw [neg_mul, ← mul_neg, neg_add, ← sub_eq_neg_add, hR.2]
  have hSM : (-star Rm) * (A - ι i) = 1 := by
    rw [neg_mul, ← mul_neg, neg_sub, hsR1]
  have hMS : (A - ι i) * (-star Rm) = 1 := by
    rw [mul_neg, ← neg_mul, neg_sub, hsR2]
  have hSP : (-star Rm) * (A + ι i) = (A + ι i) * (-star Rm) := invComm hMS hSM hPM.symm
  have hQS : (-Rm) * (-star Rm) = (-star Rm) * (-Rm) := invComm hPQ hQP hSP.symm
  have hU : star (cayleyTransform ι i A Rm) = (-star Rm) * (A + ι i) := by
    simp only [cayleyTransform, hsm, hsn, hss, hA, hsi, hci, hneg, sub_neg_eq_add]
  rw [hU]
  simp only [cayleyTransform]
  refine ⟨?_, ?_⟩
  · calc (A - ι i) * -Rm * (-star Rm * (A + ι i)) = (A - ι i) * ((-Rm * -star Rm) * (A + ι i)) := by
          simp only [mul_assoc]
      _ = 1 := by rw [hQS, mul_assoc, hQP, mul_one, hMS]
  · calc -star Rm * (A + ι i) * ((A - ι i) * -Rm) = -star Rm * ((A + ι i) * (A - ι i)) * -Rm := by
          simp only [mul_assoc]
      _ = 1 := by rw [hPM, ← mul_assoc, hSM, one_mul, hPQ]

theorem solB : type_of% @OMA.S_mo_185823.main :=
  ⟨fun ι hsub hc s t A Rs Rt hs ht => part1 ι hsub hc s t A Rs Rt hs ht,
   fun ι s A B RsA RsB hA hB => part2 ι s A B RsA RsB hA hB,
   fun ι hsub hc R s₀ B hR hcomm h1 h2 s => part3 ι hsub hc R s₀ B hR hcomm h1 h2 s,
   fun ι R hc hR hcomm => part4 ι R hc hR hcomm,
   fun ι h1 hsub hmul hc s lam mu A Rs v g hs => part5 ι h1 hsub hmul hc s lam mu A Rs v g hs,
   fun ι h1 hmul hc s A Rs n hs0 hs => part6 ι h1 hmul hc s A Rs n hs0 hs,
   fun ι conj star hneg hc hs1 hsm hss hsn hsi i A Rm hci hA hR =>
     part7 ι conj star hneg hc hs1 hsm hss hsn hsi i A Rm hci hA hR⟩

end OMA.X185w7B

theorem OMA.solution : type_of% @OMA.S_mo_185823.main := OMA.X185w7B.solB
