import ConLecheX86.F2.Prove.F11.RfvPolicy
import ConLecheX86.F2.Prove.F11.RfvC
import ConLecheX86.F2.Roots.Prove.F11.HoleMStable
import ConLecheX86.Prove.F11.HoleMStable

open Kraken.X64

namespace ConLecheX86.F2.Prove.F11.Rfv.HoleM

open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Link
open ConLecheX86.F2.Prove.F11.Replace ConLecheX86.F2.Prove.F11.Replace.RfvAux
open ConLecheX86.Prove.F11.Rfv.HoleM (Gr Gr.refl Gr.le Gr.trans Gr.antisymm bind_gr map_gr bind_split map_split)

/-! ## Interning -/

theorem internE_gr {s s1 : Store} {v : NodeE} {r : Handle} (h : s.internE2 v = some (r, s1)) : Gr s s1 :=
  intern_gr h

theorem internE_st {s s2 : Store} {v : NodeE} {r : Handle} (hw : s.WF2) (h : s.internE2 v = some (r, s))
    (hx : Ext s s2) (hw2 : s2.WF2) : s2.internE2 v = some (r, s2) := intern_st hw.toWF h hx hw2.toWF

theorem internL_gr {s s1 : Store} {v : NodeL} {r : Handle} (h : s.internL2 v = some (r, s1)) : Gr s s1 :=
  intern_gr h

theorem internL_st {s s2 : Store} {v : NodeL} {r : Handle} (hw : s.WF2) (h : s.internL2 v = some (r, s))
    (hx : Ext s s2) (hw2 : s2.WF2) : s2.internL2 v = some (r, s2) := intern_st hw.toWF h hx hw2.toWF

/-! ## `mkAppNWF2` -/

theorem mkAppNW_gr : ∀ (as : List Handle) (hd : Handle) (s : Store) (r : Handle) (s1 : Store),
    mkAppNWF2 s hd as = some (r, s1) → Gr s s1
  | [], hd, s, r, s1, h => by cases h; exact Gr.refl _
  | a :: as, hd, s, r, s1, h => by
    rw [mkAppNW_cons_b] at h
    exact bind_gr h (fun _ _ e => internE_gr e) (fun fa sa r s1 e => mkAppNW_gr as fa sa r s1 e)

theorem mkAppNW_st : ∀ (as : List Handle) (hd : Handle) (s : Store) (r : Handle), s.WF2 →
    mkAppNWF2 s hd as = some (r, s) → ∀ s2, Ext s s2 → s2.WF2 → mkAppNWF2 s2 hd as = some (r, s2)
  | [], hd, s, r, _, h, s2, _, _ => by cases h; rfl
  | a :: as, hd, s, r, hw, h, s2, hx, hw2 => by
    rw [mkAppNW_cons_b] at h
    obtain ⟨fa, e1, e2⟩ :=
      bind_split h (fun _ _ e => internE_gr e) (fun fa sa r s1 e => mkAppNW_gr as fa sa r s1 e)
    have e1' : s2.mkApp2 hd a = some (fa, s2) := internE_st hw e1 hx hw2
    rw [mkAppNW_cons_b, e1', Option.bind_some]
    exact mkAppNW_st as fa s r hw e2 s2 hx hw2

/-! ## The guards of `rfv` (no `WF2`: read from a success) -/

section Guards

variable {f : FvMap} {h : Handle} {s : Store} {p : Handle × Store}

theorem g_app {a b : Handle} (hv : s.viewE? h = some (.app a b)) (hp : rfv f h s = some p) : a < h ∧ b < h := by
  rw [rfv.eq_def f h s, hv] at hp
  dsimp only at hp
  by_cases ha : a < h
  · by_cases hb : b < h
    · exact ⟨ha, hb⟩
    · rw [ite_eq_left ha, ite_eq_right hb] at hp; cases hp
  · rw [ite_eq_right ha] at hp; cases hp

theorem g_lam {a b : Handle} (hv : s.viewE? h = some (.lam a b)) (hp : rfv f h s = some p) : a < h ∧ b < h := by
  rw [rfv.eq_def f h s, hv] at hp
  dsimp only at hp
  by_cases ha : a < h
  · by_cases hb : b < h
    · exact ⟨ha, hb⟩
    · rw [ite_eq_left ha, ite_eq_right hb] at hp; cases hp
  · rw [ite_eq_right ha] at hp; cases hp

theorem g_pi {a b : Handle} (hv : s.viewE? h = some (.forallE a b)) (hp : rfv f h s = some p) :
    a < h ∧ b < h := by
  rw [rfv.eq_def f h s, hv] at hp
  dsimp only at hp
  by_cases ha : a < h
  · by_cases hb : b < h
    · exact ⟨ha, hb⟩
    · rw [ite_eq_left ha, ite_eq_right hb] at hp; cases hp
  · rw [ite_eq_right ha] at hp; cases hp

theorem g_let {a b c : Handle} (hv : s.viewE? h = some (.letE a b c)) (hp : rfv f h s = some p) :
    a < h ∧ b < h ∧ c < h := by
  rw [rfv.eq_def f h s, hv] at hp
  dsimp only at hp
  by_cases ha : a < h
  · by_cases hb : b < h
    · by_cases hc : c < h
      · exact ⟨ha, hb, hc⟩
      · rw [ite_eq_left ha, ite_eq_left hb, ite_eq_right hc] at hp; cases hp
    · rw [ite_eq_left ha, ite_eq_right hb] at hp; cases hp
  · rw [ite_eq_right ha] at hp; cases hp

theorem g_proj {sn : Handle} {i : Nat} {x : Handle} (hv : s.viewE? h = some (.proj sn i x))
    (hp : rfv f h s = some p) : x < h := by
  rw [rfv.eq_def f h s, hv] at hp
  dsimp only at hp
  by_cases hx : x < h
  · exact hx
  · rw [ite_eq_right hx] at hp; cases hp

end Guards

/-! ## `Gr` for every run of the models -/

theorem rfv_gr_of (f : FvMap) (hfv : ∀ i s o s1, fvAt f i s = some (o, s1) → Gr s s1) :
    ∀ h s r s1, rfv f h s = some (r, s1) → Gr s s1 := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  intro s r s1 hrun
  cases hv : s.viewE? h with
  | none => rw [rfv_none hv] at hrun; cases hrun
  | some v =>
  cases v with
  | bvar i => rw [rfv_bvar hv] at hrun; cases hrun; exact Gr.refl _
  | sort u => rw [rfv_sort hv] at hrun; cases hrun; exact Gr.refl _
  | const n us => rw [rfv_const hv] at hrun; cases hrun; exact Gr.refl _
  | natLit k => rw [rfv_natLit hv] at hrun; cases hrun; exact Gr.refl _
  | strLit x => rw [rfv_strLit hv] at hrun; cases hrun; exact Gr.refl _
  | fvar i ty =>
    by_cases hi : i < 2 ^ 29
    case neg => rw [rfv_name hv hi] at hrun; cases hrun
    rw [rfv_fvar_b hv hi] at hrun
    exact map_gr (g := fun (o : Option Handle) => o.getD h) hrun (fun o so e => hfv i s o so e)
  | app a b =>
    obtain ⟨ha, hb⟩ := g_app hv hrun
    rw [rfv_app_b hv ha hb] at hrun
    exact bind_gr hrun (fun _ _ e => ih a ha s _ _ e) fun p sa r s1 e =>
      bind_gr e (fun _ _ e' => ih b hb sa _ _ e') fun _ _ _ _ e'' => internE_gr e''
  | lam a b =>
    obtain ⟨ha, hb⟩ := g_lam hv hrun
    rw [rfv_lam_b hv ha hb] at hrun
    exact bind_gr hrun (fun _ _ e => ih a ha s _ _ e) fun p sa r s1 e =>
      bind_gr e (fun _ _ e' => ih b hb sa _ _ e') fun _ _ _ _ e'' => internE_gr e''
  | forallE a b =>
    obtain ⟨ha, hb⟩ := g_pi hv hrun
    rw [rfv_pi_b hv ha hb] at hrun
    exact bind_gr hrun (fun _ _ e => ih a ha s _ _ e) fun p sa r s1 e =>
      bind_gr e (fun _ _ e' => ih b hb sa _ _ e') fun _ _ _ _ e'' => internE_gr e''
  | letE a b c =>
    obtain ⟨ha, hb, hc⟩ := g_let hv hrun
    rw [rfv_let_b hv ha hb hc] at hrun
    exact bind_gr hrun (fun _ _ e => ih a ha s _ _ e) fun p sa r s1 e =>
      bind_gr e (fun _ _ e' => ih b hb sa _ _ e') fun q sb r' s2 e' =>
        bind_gr e' (fun _ _ e'' => ih c hc sb _ _ e'') fun _ _ _ _ e''' => internE_gr e'''
  | proj sn i x =>
    have hx := g_proj hv hrun
    rw [rfv_proj_b hv hx] at hrun
    exact bind_gr hrun (fun _ _ e => ih x hx s _ _ e) fun _ _ _ _ e' => internE_gr e'

theorem rfvList_gr_of (f : FvMap) (hr : ∀ h s r s1, rfv f h s = some (r, s1) → Gr s s1) :
    ∀ xs s rs s1, rfvList f xs s = some (rs, s1) → Gr s s1
  | [], s, rs, s1, h => by rw [rfvList_nil] at h; cases h; exact Gr.refl _
  | x :: xs, s, rs, s1, h => by
    rw [rfvList_cons_b] at h
    exact bind_gr h (fun _ _ e => hr x s _ _ e) fun y sy r' s1' e =>
      map_gr (g := fun ys => y :: ys) e (fun _ _ e' => rfvList_gr_of f hr xs sy _ _ e')

theorem holeS_gr (ctx : NestCtx) (prog : List NestHole) :
    ∀ n i s o s1, holeS ctx prog n i s = some (o, s1) → Gr s s1 := by
  intro n
  induction n with
  | zero =>
    intro i s o s1 h
    by_cases c : ctx.nP ≤ i ∧ i < ctx.hiAt 0
    · rw [holeS_zero_pos c] at h
      exact bind_gr h (fun _ _ e => internE_gr e) fun hd sh r' s1' e =>
        map_gr (g := some) e (fun _ _ e' => mkAppNW_gr _ _ _ _ _ e')
    · rw [holeS_zero_neg c] at h; cases h; exact Gr.refl _
  | succ n ih =>
    intro i s o s1 h
    by_cases c : i = ctx.hiAt n
    · rw [holeS_succ_pos c] at h
      have hfv : ∀ i s o s1, fvAt (.holeImg ctx prog n) i s = some (o, s1) → Gr s s1 := by
        intro i s o s1 e; rw [fvAt_hole] at e; exact ih i s o s1 e
      exact bind_gr h (fun _ _ e => rfvList_gr_of _ (rfv_gr_of _ hfv) _ s _ _ e) fun ds sd r' s1' e =>
        bind_gr e (fun _ _ e' => internE_gr e') fun hd sh r'' s2 e' =>
          map_gr (g := some) e' (fun _ _ e'' => mkAppNW_gr _ _ _ _ _ e'')
    · rw [holeS_succ_neg c] at h; exact ih i s o s1 h

theorem fvAt_gr : ∀ (f : FvMap) (i : Nat) (s : Store) (o : Option Handle) (s1 : Store),
    fvAt f i s = some (o, s1) → Gr s s1
  | .holeImg ctx prog n, i, s, o, s1, h => by rw [fvAt_hole] at h; exact holeS_gr ctx prog n i s o s1 h
  | .keyMap ds holes, i, s, o, s1, h => by rw [fvAt_key] at h; cases h; exact Gr.refl _
  | .erase, i, s, o, s1, h => by
    rw [fvAt_erase_b] at h
    exact bind_gr h (fun _ _ e => internL_gr e) fun z sz r s1 e =>
      bind_gr e (fun _ _ e' => internE_gr e') fun so ss r' s2 e' =>
        map_gr (g := some) e' (fun _ _ e'' => internE_gr (mkFVar2_ok e'').2)
  | .canon pfvs, i, s, o, s1, h => by rw [fvAt_canon] at h; cases h; exact Gr.refl _

theorem rfv_gr (f : FvMap) : ∀ h s r s1, rfv f h s = some (r, s1) → Gr s s1 := rfv_gr_of f (fvAt_gr f)

theorem rfvList_gr (f : FvMap) : ∀ xs s rs s1, rfvList f xs s = some (rs, s1) → Gr s s1 :=
  rfvList_gr_of f (rfv_gr f)

/-! ## Stable runs re-run in every larger store -/

theorem rfv_st_of (f : FvMap)
    (hfv : ∀ i s o, s.WF2 → fvAt f i s = some (o, s) → ∀ s2, Ext s s2 → s2.WF2 → fvAt f i s2 = some (o, s2)) :
    ∀ h s r, s.WF2 → rfv f h s = some (r, s) → ∀ s2, Ext s s2 → s2.WF2 → rfv f h s2 = some (r, s2) := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  intro s r hw hrun s2 hx hw2
  cases hv : s.viewE? h with
  | none => rw [rfv_none hv] at hrun; cases hrun
  | some v =>
  have hv2 := hx.viewE? hv
  cases v with
  | bvar i => rw [rfv_bvar hv] at hrun; cases hrun; exact rfv_bvar hv2
  | sort u => rw [rfv_sort hv] at hrun; cases hrun; exact rfv_sort hv2
  | const n us => rw [rfv_const hv] at hrun; cases hrun; exact rfv_const hv2
  | natLit k => rw [rfv_natLit hv] at hrun; cases hrun; exact rfv_natLit hv2
  | strLit x => rw [rfv_strLit hv] at hrun; cases hrun; exact rfv_strLit hv2
  | fvar i ty =>
    by_cases hi : i < 2 ^ 29
    case neg => rw [rfv_name hv hi] at hrun; cases hrun
    rw [rfv_fvar_b hv hi] at hrun
    obtain ⟨o, e1, rfl⟩ := map_split (g := fun (o : Option Handle) => o.getD h) hrun
    rw [rfv_fvar_b hv2 hi, hfv i s o hw e1 s2 hx hw2]
    rfl
  | app a b =>
    obtain ⟨ha, hb⟩ := g_app hv hrun
    rw [rfv_app_b hv ha hb] at hrun
    obtain ⟨a2, e1, e2⟩ := bind_split hrun (fun _ _ e => rfv_gr f a s _ _ e) fun p sa r s1 e =>
      bind_gr e (fun _ _ e' => rfv_gr f b sa _ _ e') fun _ _ _ _ e'' => internE_gr e''
    obtain ⟨b2, e3, e4⟩ := bind_split e2 (fun _ _ e => rfv_gr f b s _ _ e) fun _ _ _ _ e'' => internE_gr e''
    rw [rfv_app_b hv2 ha hb, ih a ha s a2 hw e1 s2 hx hw2, Option.bind_some, ih b hb s b2 hw e3 s2 hx hw2,
      Option.bind_some]
    exact internE_st hw e4 hx hw2
  | lam a b =>
    obtain ⟨ha, hb⟩ := g_lam hv hrun
    rw [rfv_lam_b hv ha hb] at hrun
    obtain ⟨a2, e1, e2⟩ := bind_split hrun (fun _ _ e => rfv_gr f a s _ _ e) fun p sa r s1 e =>
      bind_gr e (fun _ _ e' => rfv_gr f b sa _ _ e') fun _ _ _ _ e'' => internE_gr e''
    obtain ⟨b2, e3, e4⟩ := bind_split e2 (fun _ _ e => rfv_gr f b s _ _ e) fun _ _ _ _ e'' => internE_gr e''
    rw [rfv_lam_b hv2 ha hb, ih a ha s a2 hw e1 s2 hx hw2, Option.bind_some, ih b hb s b2 hw e3 s2 hx hw2,
      Option.bind_some]
    exact internE_st hw e4 hx hw2
  | forallE a b =>
    obtain ⟨ha, hb⟩ := g_pi hv hrun
    rw [rfv_pi_b hv ha hb] at hrun
    obtain ⟨a2, e1, e2⟩ := bind_split hrun (fun _ _ e => rfv_gr f a s _ _ e) fun p sa r s1 e =>
      bind_gr e (fun _ _ e' => rfv_gr f b sa _ _ e') fun _ _ _ _ e'' => internE_gr e''
    obtain ⟨b2, e3, e4⟩ := bind_split e2 (fun _ _ e => rfv_gr f b s _ _ e) fun _ _ _ _ e'' => internE_gr e''
    rw [rfv_pi_b hv2 ha hb, ih a ha s a2 hw e1 s2 hx hw2, Option.bind_some, ih b hb s b2 hw e3 s2 hx hw2,
      Option.bind_some]
    exact internE_st hw e4 hx hw2
  | letE a b c =>
    obtain ⟨ha, hb, hc⟩ := g_let hv hrun
    rw [rfv_let_b hv ha hb hc] at hrun
    obtain ⟨a2, e1, e2⟩ := bind_split hrun (fun _ _ e => rfv_gr f a s _ _ e) fun p sa r s1 e =>
      bind_gr e (fun _ _ e' => rfv_gr f b sa _ _ e') fun q sb r' s2 e' =>
        bind_gr e' (fun _ _ e'' => rfv_gr f c sb _ _ e'') fun _ _ _ _ e''' => internE_gr e'''
    obtain ⟨b2, e3, e4⟩ := bind_split e2 (fun _ _ e => rfv_gr f b s _ _ e) fun q sb r' s2 e' =>
        bind_gr e' (fun _ _ e'' => rfv_gr f c sb _ _ e'') fun _ _ _ _ e''' => internE_gr e'''
    obtain ⟨c2, e5, e6⟩ := bind_split e4 (fun _ _ e => rfv_gr f c s _ _ e) fun _ _ _ _ e''' => internE_gr e'''
    rw [rfv_let_b hv2 ha hb hc, ih a ha s a2 hw e1 s2 hx hw2, Option.bind_some, ih b hb s b2 hw e3 s2 hx hw2,
      Option.bind_some, ih c hc s c2 hw e5 s2 hx hw2, Option.bind_some]
    exact internE_st hw e6 hx hw2
  | proj sn i x =>
    have hxl := g_proj hv hrun
    rw [rfv_proj_b hv hxl] at hrun
    obtain ⟨x2, e1, e2⟩ := bind_split hrun (fun _ _ e => rfv_gr f x s _ _ e) fun _ _ _ _ e' => internE_gr e'
    rw [rfv_proj_b hv2 hxl, ih x hxl s x2 hw e1 s2 hx hw2, Option.bind_some]
    exact internE_st hw e2 hx hw2

theorem rfvList_st_of (f : FvMap)
    (hr : ∀ h s r, s.WF2 → rfv f h s = some (r, s) → ∀ s2, Ext s s2 → s2.WF2 → rfv f h s2 = some (r, s2)) :
    ∀ xs s rs, s.WF2 → rfvList f xs s = some (rs, s) → ∀ s2, Ext s s2 → s2.WF2 → rfvList f xs s2 = some (rs, s2)
  | [], s, rs, _, h, s2, _, _ => by rw [rfvList_nil] at h; cases h; exact rfvList_nil
  | x :: xs, s, rs, hw, h, s2, hx, hw2 => by
    rw [rfvList_cons_b] at h
    obtain ⟨y, e1, e2⟩ := bind_split h (fun _ _ e => rfv_gr f x s _ _ e) fun y sy r' s1' e =>
      map_gr (g := fun ys => y :: ys) e (fun _ _ e' => rfvList_gr f xs sy _ _ e')
    obtain ⟨ys, e3, rfl⟩ := map_split (g := fun ys => y :: ys) e2
    rw [rfvList_cons_b, hr x s y hw e1 s2 hx hw2, Option.bind_some, rfvList_st_of f hr xs s ys hw e3 s2 hx hw2]
    rfl

theorem holeS_st (ctx : NestCtx) (prog : List NestHole) :
    ∀ n i s o, s.WF2 → holeS ctx prog n i s = some (o, s) → ∀ s2, Ext s s2 → s2.WF2 →
      holeS ctx prog n i s2 = some (o, s2) := by
  intro n
  induction n with
  | zero =>
    intro i s o hw h s2 hx hw2
    by_cases c : ctx.nP ≤ i ∧ i < ctx.hiAt 0
    · rw [holeS_zero_pos c] at h
      obtain ⟨hd, e1, e2⟩ := bind_split h (fun _ _ e => internE_gr e) fun hd sh r' s1' e =>
        map_gr (g := some) e (fun _ _ e' => mkAppNW_gr _ _ _ _ _ e')
      obtain ⟨r, e3, rfl⟩ := map_split (g := some) e2
      have e1' : s2.mkConst2 (ctx.names.getD (i - ctx.nP) default) ctx.lvls = some (hd, s2) :=
        internE_st hw e1 hx hw2
      rw [holeS_zero_pos c, e1', Option.bind_some, mkAppNW_st _ _ _ _ hw e3 s2 hx hw2]
      rfl
    · rw [holeS_zero_neg c] at h; cases h; exact holeS_zero_neg c
  | succ n ih =>
    intro i s o hw h s2 hx hw2
    by_cases c : i = ctx.hiAt n
    · rw [holeS_succ_pos c] at h
      have hfvg : ∀ i s o s1, fvAt (.holeImg ctx prog n) i s = some (o, s1) → Gr s s1 := fun i s o s1 e =>
        fvAt_gr _ i s o s1 e
      have hfv : ∀ i s o, s.WF2 → fvAt (.holeImg ctx prog n) i s = some (o, s) → ∀ s2, Ext s s2 → s2.WF2 →
          fvAt (.holeImg ctx prog n) i s2 = some (o, s2) := by
        intro i s o hw e s2 hx hw2; rw [fvAt_hole] at e ⊢; exact ih i s o hw e s2 hx hw2
      obtain ⟨ds, e1, e2⟩ := bind_split h (fun _ _ e => rfvList_gr _ _ s _ _ e) fun ds sd r' s1' e =>
        bind_gr e (fun _ _ e' => internE_gr e') fun hd sh r'' s2 e' =>
          map_gr (g := some) e' (fun _ _ e'' => mkAppNW_gr _ _ _ _ _ e'')
      obtain ⟨hd, e3, e4⟩ := bind_split e2 (fun _ _ e' => internE_gr e') fun hd sh r'' s2 e' =>
          map_gr (g := some) e' (fun _ _ e'' => mkAppNW_gr _ _ _ _ _ e'')
      obtain ⟨r, e5, rfl⟩ := map_split (g := some) e4
      have e3' : s2.mkConst2 (prog.getD n default).key.cname (prog.getD n default).key.lvls = some (hd, s2) :=
        internE_st hw e3 hx hw2
      rw [holeS_succ_pos c, rfvList_st_of _ (rfv_st_of _ hfv) _ s ds hw e1 s2 hx hw2, Option.bind_some,
        e3', Option.bind_some, mkAppNW_st _ _ _ _ hw e5 s2 hx hw2]
      rfl
    · rw [holeS_succ_neg c] at h ⊢; exact ih i s o hw h s2 hx hw2

theorem fvAt_st : ∀ (f : FvMap) (i : Nat) (s : Store) (o : Option Handle), s.WF2 → fvAt f i s = some (o, s) →
    ∀ s2, Ext s s2 → s2.WF2 → fvAt f i s2 = some (o, s2)
  | .holeImg ctx prog n, i, s, o, hw, h, s2, hx, hw2 => by
    rw [fvAt_hole] at h ⊢; exact holeS_st ctx prog n i s o hw h s2 hx hw2
  | .keyMap ds holes, i, s, o, _, h, s2, _, _ => by rw [fvAt_key] at h ⊢; cases h; rfl
  | .erase, i, s, o, hw, h, s2, hx, hw2 => by
    rw [fvAt_erase_b] at h
    obtain ⟨z, e1, e2⟩ := bind_split h (fun _ _ e => internL_gr e) fun z sz r s1 e =>
      bind_gr e (fun _ _ e' => internE_gr e') fun so ss r' s2 e' =>
        map_gr (g := some) e' (fun _ _ e'' => internE_gr (mkFVar2_ok e'').2)
    obtain ⟨so, e3, e4⟩ := bind_split e2 (fun _ _ e' => internE_gr e') fun so ss r' s2 e' =>
        map_gr (g := some) e' (fun _ _ e'' => internE_gr (mkFVar2_ok e'').2)
    obtain ⟨v, e5, rfl⟩ := map_split (g := some) e4
    rw [fvAt_erase_b]
    show (s2.mkLZero2.bind _) = _
    rw [show s2.mkLZero2 = some (z, s2) from internL_st hw e1 hx hw2, Option.bind_some]
    show ((s2.mkSort2 z).bind _) = _
    rw [show s2.mkSort2 z = some (so, s2) from internE_st hw e3 hx hw2, Option.bind_some]
    show (s2.mkFVar2 i so).map _ = _
    rw [show s2.mkFVar2 i so = some (v, s2) from by
      unfold Store.mkFVar2; rw [ite_eq_left (mkFVar2_ok e5).1]; exact internE_st hw (mkFVar2_ok e5).2 hx hw2]
    rfl
  | .canon pfvs, i, s, o, _, h, s2, _, _ => by rw [fvAt_canon] at h ⊢; cases h; rfl

theorem rfv_st (f : FvMap) :
    ∀ h s r, s.WF2 → rfv f h s = some (r, s) → ∀ s2, Ext s s2 → s2.WF2 → rfv f h s2 = some (r, s2) :=
  rfv_st_of f (fvAt_st f)

/-- **A stable visit stays stable as the store grows**, at every map (no `FvMapOK`). -/
theorem stable_mono {f : FvMap} {h r : Handle} {st st2 : Store} (hs : Stable f st h r) (hw : st.WF2)
    (hx : Ext st st2) (hw2 : st2.WF2) : Stable f st2 h r :=
  rfv_st f h st r hw hs st2 hx hw2

/-- **The memo invariant of kind 10 moves along `Ext`** (every level of the top map). -/
theorem rfvP_mono {F : FvMap} {st st2 : Store} (hw : st.WF2) (hx : Ext st st2) (hw2 : st2.WF2) :
    ∀ key res, RfvP F st key res → RfvP F st2 key res :=
  fun _ _ hp h n hh hn hk => stable_mono (hp h n hh hn hk) hw hx hw2

end ConLecheX86.F2.Prove.F11.Rfv.HoleM
