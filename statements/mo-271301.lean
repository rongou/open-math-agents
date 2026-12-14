import Mathlib.Tactic.Ring

namespace OMA.S_mo_271301

def finSum {n : Nat} {K : Type*} [CommRing K] (f : Fin n → K) : K :=
  match n with
  | 0 => 0
  | m + 1 => finSum (fun i : Fin m => f i.castSucc) + f (Fin.last m)

def consWord {d n : Nat} (a : Fin d) (w : Fin n → Fin d) : Fin (n + 1) → Fin d :=
  fun k => match k with
    | ⟨0, _⟩ => a
    | ⟨j + 1, hj⟩ => w ⟨j, by omega⟩

def wordSum (d : Nat) : (n : Nat) → {K : Type*} → [CommRing K] → ((Fin n → Fin d) → K) → K
  | 0, _, _, F => F Fin.elim0
  | n + 1, _, _, F => finSum (fun a : Fin d => wordSum d n (fun w => F (consWord a w)))

def koszulSign {K : Type*} [CommRing K] (p q : Int) : K :=
  if (p * q) % 2 = 0 then 1 else -1

structure FinChainComplex (d : Nat) (K : Type*) [CommRing K] where
  deg : Fin d → Int
  diff : Fin d → Fin d → K
  diff_deg : ∀ a b : Fin d, diff b a ≠ 0 → deg b = deg a - 1
  diff_sq : ∀ a c : Fin d, finSum (fun b : Fin d => diff c b * diff b a) = 0

def wordDeg {d n : Nat} (deg : Fin d → Int) (w : Fin n → Fin d) : Int :=
  finSum (fun k : Fin n => deg (w k))

def prefixDeg {d n : Nat} (deg : Fin d → Int) (w : Fin n → Fin d) (r : Nat) (hr : r ≤ n) : Int :=
  finSum (fun k : Fin r => deg (w ⟨k.val, by omega⟩))

def coEndDeg {d n : Nat} (deg : Fin d → Int) (b : Fin d) (w : Fin n → Fin d) : Int :=
  wordDeg deg w - deg b

def endCDeg {d n : Nat} (deg : Fin d → Int) (w : Fin n → Fin d) (b : Fin d) : Int :=
  deg b - wordDeg deg w

def updateWord {d n : Nat} (w : Fin n → Fin d) (pos : Fin n) (x : Fin d) : Fin n → Fin d :=
  fun k => if k = pos then x else w k

def castWord {d m n : Nat} (h : m = n) (w : Fin m → Fin d) : Fin n → Fin d :=
  fun k => w (k.cast h.symm)

abbrev CoEnd (d n : Nat) (K : Type*) := Fin d → (Fin n → Fin d) → K

abbrev EndC (d n : Nat) (K : Type*) := (Fin n → Fin d) → Fin d → K

abbrev EndCTensor (d m n : Nat) (K : Type*) :=
  (Fin m → Fin d) → Fin d → (Fin n → Fin d) → Fin d → K

def castCoEnd {d m n : Nat} {K : Type*} (h : m = n) (f : CoEnd d m K) : CoEnd d n K :=
  fun b w => f b (castWord h.symm w)

def castEndC {d m n : Nat} {K : Type*} (h : m = n) (phi : EndC d m K) : EndC d n K :=
  fun w b => phi (castWord h.symm w) b

def coEndUnit (d : Nat) (K : Type*) [CommRing K] : CoEnd d 1 K :=
  fun b w => if w 0 = b then 1 else 0

def coEndComp {d : Nat} {K : Type*} [CommRing K] (deg : Fin d → Int)
    (l n r : Nat) (f : CoEnd d (l + 1 + r) K) (g : CoEnd d n K) :
    CoEnd d (l + n + r) K := fun b w =>
  finSum (fun c : Fin d =>
    let u : Fin (l + 1 + r) → Fin d := fun k =>
      if h1 : k.val < l then w ⟨k.val, by omega⟩
      else if h2 : k.val = l then c
      else w ⟨k.val - 1 + n, by omega⟩
    let v : Fin n → Fin d := fun k => w ⟨l + k.val, by omega⟩
    let pdeg := prefixDeg deg w l (by omega)
    let fdeg := coEndDeg deg b u
    let gdeg := coEndDeg deg c v
    koszulSign (fdeg + pdeg) gdeg * f b u * g c v)

def diffCoEnd {d : Nat} {K : Type*} [CommRing K] (V : FinChainComplex d K) (n : Nat)
    (f : CoEnd d n K) : CoEnd d n K := fun a w =>
  finSum (fun r : Fin n =>
    koszulSign (prefixDeg V.deg w r.val (by omega)) 1 *
      finSum (fun x : Fin d => V.diff (w r) x * f a (updateWord w r x))) -
  finSum (fun x : Fin d =>
    koszulSign (coEndDeg V.deg x w) 1 * V.diff x a * f x w)

def diffEndC {d : Nat} {K : Type*} [CommRing K] (V : FinChainComplex d K) (n : Nat)
    (phi : EndC d n K) : EndC d n K := fun w b =>
  finSum (fun x : Fin d => V.diff b x * phi w x) -
  finSum (fun r : Fin n =>
    koszulSign (prefixDeg V.deg w r.val (by omega)) 1 *
      finSum (fun x : Fin d =>
        koszulSign (endCDeg V.deg (updateWord w r x) b) 1 *
          V.diff x (w r) * phi (updateWord w r x) b))

def diffEndCTensor {d m n : Nat} {K : Type*} [CommRing K] (V : FinChainComplex d K)
    (T : EndCTensor d m n K) : EndCTensor d m n K := fun u b v c =>
  diffEndC V m (fun u' b' => T u' b' v c) u b +
  koszulSign (endCDeg V.deg u b) 1 * diffEndC V n (fun v' c' => T u b v' c') v c

def strPairing {d n : Nat} {K : Type*} [CommRing K] (deg : Fin d → Int)
    (phi : EndC d n K) (f : CoEnd d n K) : K :=
  wordSum d n (fun w => finSum (fun b : Fin d => koszulSign (deg b) 1 * phi w b * f b w))

def tensorStrPairing {d m n : Nat} {K : Type*} [CommRing K] (deg : Fin d → Int)
    (T : EndCTensor d m n K) (f : CoEnd d m K) (g : CoEnd d n K) : K :=
  wordSum d m (fun u => finSum (fun b : Fin d =>
    wordSum d n (fun v => finSum (fun c : Fin d =>
      koszulSign (endCDeg deg v c) (coEndDeg deg b u) *
        koszulSign (deg b) 1 * koszulSign (deg c) 1 *
        T u b v c * f b u * g c v))))

def IsHomCoEnd {d n : Nat} {K : Type*} [CommRing K] (deg : Fin d → Int)
    (p : Int) (f : CoEnd d n K) : Prop :=
  ∀ b w, coEndDeg deg b w ≠ p → f b w = 0

def IsHomEndC {d n : Nat} {K : Type*} [CommRing K] (deg : Fin d → Int)
    (p : Int) (phi : EndC d n K) : Prop :=
  ∀ w b, endCDeg deg w b ≠ p → phi w b = 0

def suspensionComplex (K : Type*) [CommRing K] : FinChainComplex 1 K where
  deg := fun _ => 1
  diff := fun _ _ => 0
  diff_deg := fun _ _ h => (h rfl).elim
  diff_sq := fun _ _ => by simp [finSum]

def suspensionBasis {K : Type*} [CommRing K] (n : Nat) : EndC 1 n K :=
  fun _ _ => 1

theorem main :
    ∀ (K : Type) [CommRing K],
      (∀ (d : Nat) (V : FinChainComplex d K),
        (∀ l₁ l₂ k r₂ r₁ (f : CoEnd d (l₁ + 1 + r₁) K)
            (g : CoEnd d (l₂ + 1 + r₂) K) (h : CoEnd d k K),
          castCoEnd (by omega)
            (coEndComp V.deg (l₁ + l₂) k (r₂ + r₁)
              (castCoEnd (by omega) (coEndComp V.deg l₁ (l₂ + 1 + r₂) r₁ f g)) h) =
          coEndComp V.deg l₁ (l₂ + k + r₂) r₁ f (coEndComp V.deg l₂ k r₂ g h)) ∧
        (∀ l n mid k r (dg dh : Int)
            (f : CoEnd d (l + 1 + mid + 1 + r) K)
            (g : CoEnd d n K) (h : CoEnd d k K),
          IsHomCoEnd V.deg dg g → IsHomCoEnd V.deg dh h →
          ∀ b w,
            coEndComp V.deg (l + n + mid) k r
              (castCoEnd (by omega) (coEndComp V.deg l n (mid + 1 + r)
                (castCoEnd (by omega) f) g)) h b w =
            koszulSign dg dh *
              castCoEnd (by omega)
                (coEndComp V.deg l n (mid + k + r)
                  (castCoEnd (by omega) (coEndComp V.deg (l + 1 + mid) k r f h)) g) b w) ∧
        (∀ (n : Nat) (f : CoEnd d n K),
          castCoEnd (by omega) (coEndComp V.deg 0 n 0 (coEndUnit d K) f) = f) ∧
        (∀ (l r : Nat) (f : CoEnd d (l + 1 + r) K),
          coEndComp V.deg l 1 r f (coEndUnit d K) = f) ∧
        (∀ l n r (df : Int) (f : CoEnd d (l + 1 + r) K) (g : CoEnd d n K),
          IsHomCoEnd V.deg df f →
          ∀ b w,
            diffCoEnd V (l + n + r) (coEndComp V.deg l n r f g) b w =
            coEndComp V.deg l n r (diffCoEnd V (l + 1 + r) f) g b w +
            koszulSign df 1 * coEndComp V.deg l n r f (diffCoEnd V n g) b w) ∧
        (∀ (n : Nat) (dp : Int) (phi : EndC d n K) (f : CoEnd d n K),
          IsHomEndC V.deg dp phi → IsHomCoEnd V.deg (1 - dp) f →
          strPairing V.deg (diffEndC V n phi) f =
          -(koszulSign dp 1) * strPairing V.deg phi (diffCoEnd V n f)) ∧
        (∃ (cocomp : ∀ l n r, EndC d (l + n + r) K → EndCTensor d (l + 1 + r) n K)
           (counit : EndC d 1 K → K),
          (∀ l n r phi f g,
            tensorStrPairing V.deg (cocomp l n r phi) f g =
            strPairing V.deg phi (coEndComp V.deg l n r f g)) ∧
          (∀ phi, counit phi = strPairing V.deg phi (coEndUnit d K)) ∧
          (∀ (cocomp' : ∀ l n r, EndC d (l + n + r) K → EndCTensor d (l + 1 + r) n K),
            (∀ l n r phi f g,
              tensorStrPairing V.deg (cocomp' l n r phi) f g =
              strPairing V.deg phi (coEndComp V.deg l n r f g)) →
            cocomp' = cocomp) ∧
          (∀ l₁ l₂ k r₂ r₁ (phi : EndC d (l₁ + (l₂ + k + r₂) + r₁) K)
              u b v c w e,
            (let step1 := cocomp (l₁ + l₂) k (r₂ + r₁) (castEndC (by omega) phi)
             cocomp l₁ (l₂ + 1 + r₂) r₁ (castEndC (by omega) (fun x y => step1 x y w e)) u b v c) =
            (let step1 := cocomp l₁ (l₂ + k + r₂) r₁ phi
             cocomp l₂ k r₂ (fun x y => step1 u b x y) v c w e)) ∧
          (∀ l n mid k r (phi : EndC d (l + n + mid + k + r) K)
              u b v c w e,
            (let step1 := cocomp (l + n + mid) k r phi
             cocomp l n (mid + 1 + r)
               (castEndC (by omega) (fun x y => step1 x y w e)) (castWord (by omega) u) b v c) =
            koszulSign (endCDeg V.deg v c) (endCDeg V.deg w e) *
              (let step1 := cocomp l n (mid + k + r) (castEndC (by omega) phi)
               cocomp (l + 1 + mid) k r
                 (castEndC (by omega) (fun x y => step1 x y v c)) u b w e)) ∧
          (∀ n (phi : EndC d n K) w b,
            counit (fun u a => cocomp 0 n 0 (castEndC (by omega) phi) u a w b) = phi w b) ∧
          (∀ l r (phi : EndC d (l + 1 + r) K) u b,
            counit (fun v c => cocomp l 1 r phi u b v c) = phi u b) ∧
          (∀ l n r phi,
            cocomp l n r (diffEndC V (l + n + r) phi) =
            diffEndCTensor V (cocomp l n r phi)))) ∧
      (∀ (cocomp : ∀ l n r, EndC 1 (l + n + r) K → EndCTensor 1 (l + 1 + r) n K)
         (counit : EndC 1 1 K → K),
        (∀ l n r phi f g,
          tensorStrPairing (suspensionComplex K).deg (cocomp l n r phi) f g =
          strPairing (suspensionComplex K).deg phi
            (coEndComp (suspensionComplex K).deg l n r f g)) →
        (∀ phi, counit phi = strPairing (suspensionComplex K).deg phi (coEndUnit 1 K)) →
        (∀ l n r u b v c,
          cocomp l n r (suspensionBasis (l + n + r)) u b v c =
          koszulSign (1 + ((n : Int) - 1) * (l : Int)) 1) ∧
        counit (suspensionBasis 1) = -1 ∧
        ((2 : K) ≠ 0 →
          cocomp 0 2 1 (suspensionBasis 3) (fun _ => 0) 0 (fun _ => 0) 0 ≠
          cocomp 1 2 0 (suspensionBasis 3) (fun _ => 0) 0 (fun _ => 0) 0)) := by
  sorry

end OMA.S_mo_271301
