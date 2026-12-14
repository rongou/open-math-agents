import OMAStatements.S_mo_509546

open OMA.S_mo_509546

namespace OMA.P_mo_509546

variable (H : HeytingAlg)

theorem swap_le {a b c : H.Carrier} (h : H.le (H.inf a b) c) :
    H.le (H.inf b a) c :=
  H.le_trans (H.le_inf (H.inf_le_right _ _) (H.inf_le_left _ _)) h

theorem mp {a b c : H.Carrier} (ha : H.le c a) (hb : H.le c (H.himp a b)) :
    H.le c b :=
  H.le_trans (H.le_inf hb ha) (H.himp_adj.mpr (H.le_refl _))

theorem imp_mono {a b c : H.Carrier} (h : H.le b c) :
    H.le (H.himp a b) (H.himp a c) :=
  H.himp_adj.mp (H.le_trans (H.himp_adj.mpr (H.le_refl _)) h)

theorem le_imp (a b : H.Carrier) : H.le b (H.himp a b) :=
  H.himp_adj.mp (H.inf_le_left _ _)

theorem split {c a b d : H.Carrier} (h : H.le c (H.sup a b))
    (ha : H.le (H.inf c a) d) (hb : H.le (H.inf c b) d) : H.le c d := by
  have h' := H.sup_le (H.himp_adj.mp (swap_le H ha)) (H.himp_adj.mp (swap_le H hb))
  exact mp H (H.le_refl c) (H.le_trans h h')

theorem ejp_mhc (op : H.Carrier → H.Carrier) (e : IsEJPBox H op) :
    ValidatesMHC H op :=
  ⟨fun p => (e p).2 p (fun q => H.le_trans (le_imp H q p) (H.le_sup_left _ _)),
    fun p q => (e p).1 q⟩

theorem ejp_mono (op : H.Carrier → H.Carrier) (e : IsEJPBox H op)
    {a b : H.Carrier} (h : H.le a b) : H.le (op a) (op b) :=
  (e b).2 _ (fun q => H.le_trans ((e a).1 q)
    (H.sup_le (H.le_trans (imp_mono H h) (H.le_sup_left _ _)) (H.le_sup_right _ _)))

theorem ejp_meet (op : H.Carrier → H.Carrier) (e : IsEJPBox H op)
    (p r : H.Carrier) : op (H.inf p r) = H.inf (op p) (op r) := by
  apply H.le_antisymm
  · exact H.le_inf (ejp_mono H op e (H.inf_le_left _ _))
      (ejp_mono H op e (H.inf_le_right _ _))
  · apply (e _).2
    intro q
    let c := H.inf (op p) (op r)
    have hp : H.le c (H.sup (H.himp q p) q) := H.le_trans (H.inf_le_left _ _) ((e p).1 q)
    have hr : H.le c (H.sup (H.himp q r) q) := H.le_trans (H.inf_le_right _ _) ((e r).1 q)
    apply split H hp
    · apply split H (H.le_trans (H.inf_le_left _ _) hr)
      · apply H.le_trans _ (H.le_sup_left _ _)
        apply H.himp_adj.mp
        apply H.le_inf
        · apply mp H (H.inf_le_right _ _)
          exact H.le_trans (H.inf_le_left _ _) (H.le_trans (H.inf_le_left _ _) (H.inf_le_right _ _))
        · apply mp H (H.inf_le_right _ _)
          exact H.le_trans (H.inf_le_left _ _) (H.inf_le_right _ _)
      · exact H.le_trans (H.inf_le_right _ _) (H.le_sup_right _ _)
    · exact H.le_trans (H.inf_le_right _ _) (H.le_sup_right _ _)

theorem sound (op : H.Carrier → H.Carrier) (m : ValidatesMHC H op)
    (s : ValidatesSLob H op) : ValidatesRKP H := by
  intro I p u g w hw
  apply H.le_trans (H.himp_adj.mp _) (s u)
  apply g.2
  intro i
  apply split H (H.le_trans (H.inf_le_right _ _) (m.2 u (p i)))
  · apply H.le_trans _ (g.1 i)
    apply mp H (H.inf_le_right _ _)
    exact H.le_trans (H.inf_le_left _ _) (H.le_trans (H.inf_le_left _ _) (hw i))
  · exact H.inf_le_right _ _

theorem converse (op : H.Carrier → H.Carrier) (e : IsEJPBox H op)
    (rk : ValidatesRKP H) : ValidatesSLob H op := by
  intro a
  let b := H.himp (op a) a
  let f := fun q : H.Carrier => H.inf b (H.sup (H.himp q a) q)
  have g : IsGLB H f a := by
    constructor
    · intro q
      exact H.le_inf (le_imp H _ _) (H.le_trans (le_imp H _ _) (H.le_sup_left _ _))
    · intro w hw
      have hb : H.le w b := H.le_trans (hw a) (H.inf_le_left _ _)
      have ho : H.le w (op a) := (e a).2 _ (fun q => H.le_trans (hw q) (H.inf_le_right _ _))
      exact mp H ho hb
  apply rk f a g b
  intro q
  apply H.himp_adj.mp
  let c := H.inf b (H.himp (f q) a)
  have hh : H.le (H.inf c (H.sup (H.himp q a) q)) a := by
    apply mp H _ (H.le_trans (H.inf_le_left _ _) (H.inf_le_right _ _))
    exact H.le_inf (H.le_trans (H.inf_le_left _ _) (H.inf_le_left _ _)) (H.inf_le_right _ _)
  have hq : H.le (H.inf c q) a :=
    H.le_trans (H.le_inf (H.inf_le_left _ _) (H.le_trans (H.inf_le_right _ _) (H.le_sup_right _ _))) hh
  have hi : H.le c (H.himp q a) := H.himp_adj.mp hq
  exact H.le_trans (H.le_inf (H.le_refl _) (H.le_trans hi (H.le_sup_left _ _))) hh

theorem h3_e : IsEJPBox heytingH3 h3Box := by
  intro p
  constructor
  · intro q
    cases p <;> cases q <;> trivial
  · intro w hw
    cases p
    · exact hw ThreeVal.mid
    · exact heytingH3.le_top w
    · exact heytingH3.le_top w

theorem h3_s : ValidatesSLob heytingH3 h3Box := by
  intro a
  cases a <;> trivial

theorem alex_e : IsEJPBox alexNatCHA.toHeytingAlg (ejpBox alexNatCHA) :=
  fun p => alexNatCHA.isGLB_iInf _

theorem alex_bot : ejpBox alexNatCHA alexNatCHA.bot = alexNatCHA.bot := by
  apply alexNatCHA.le_antisymm
  · intro n hn
    let q : UpNat := ⟨fun k => n + 1 ≤ k, fun h h' => Nat.le_trans h' h⟩
    change ∀ q : UpNat, (∀ m : Nat, n ≤ m → q.mem m → False) ∨ q.mem n at hn
    rcases hn q with h | h
    · exact h (n+1) (Nat.le_succ n) (Nat.le_refl _)
    · exact Nat.not_succ_le_self n h
  · exact alexNatCHA.bot_le _

end OMA.P_mo_509546

open OMA.P_mo_509546

theorem OMA.solution : type_of% @OMA.S_mo_509546.main := by
  refine ⟨?_, sound, ?_, ?_, ?_⟩
  · intro H op e
    refine ⟨ejp_mhc H op e, H.le_antisymm (H.le_top _) ((ejp_mhc H op e).1 _),
      ejp_meet H op e, fun op' h p => (e p).2 _ (h p)⟩
  · intro H op e
    exact ⟨⟨converse H op e, sound H op (ejp_mhc H op e)⟩,
      ⟨fun h => ⟨op, ejp_mhc H op e, converse H op e h⟩,
      fun ⟨box,m,s⟩ => sound H box m s⟩⟩
  · exact ⟨by change ThreeVal.mid ≠ ThreeVal.top; decide, h3_e, ⟨by decide, by decide⟩,
      sound _ _ (ejp_mhc _ _ h3_e) h3_s, h3_s⟩
  · have nr : ¬ ValidatesRKP alexNatCHA.toHeytingAlg := by
      intro r
      have h := converse _ _ alex_e r alexNatCHA.bot
      rw [alex_bot] at h
      exact h 0 (fun _ _ h => h)
    exact ⟨alex_e, alex_bot, nr, fun ⟨box,m,s⟩ => nr (sound _ box m s)⟩
