import ConLecheX86.F2.Compose.Supply.InstCells
import ConLecheX86.F2.Compose.Bridge.QuotWholeKept
import ConLecheX86.F2.Compose.Bridge.QuotWholeEnv
import ConLecheX86.F2.Compose.Bridge.InstallQuotWhole
import ConLecheX86.F2.Prove.View.LitInstall
import ConLecheX86.F2.Prove.View.LitWordHi
import ConLecheX86.F2.Prove.Env.Lit
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Push
import ConLecheX86.F2.Prove.Env.InstallQuot
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Lit
import ConLecheX86.Prove.View.LitInstall
import ConLecheX86.Prove.View.RBitsInst

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.F2.Prove.F9.IfaceWhole (St St.rs fvW Outer DG PureW GrowsW CW)
open ConLecheX86.Prove.View (LitBasisWk RBase hOKW)
open ConLecheX86.Prove.Store (StoreImg2 StoreImgOK2 StoreAcc2 LitResOK)
open ConLecheX86.Prove.Env (EnvImg EnvAcc)
open ConLecheX86.F2.Prove.Env (EnvRep nameImg setNW)
open ConLecheX86.Prove.Env.Block (instStep WkSlots)
open ConLecheX86.Prove.Env.LitRes (litSlots hsl isLit litNodes_of_wk isN_of_decodeN')
open ConLecheX86.F2.Compose.Supply.InstCells (instAfter)

namespace ConLecheX86.F2.Compose.Supply.InstWhole
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Supply

theorem lit_install {st : Store} {E : EnvT} {wk : Wk} {img img2 : StoreImg2} {e e2 : EnvImg}
    {hs : List (BitVec 32)} {lr : BitVec 64} {c : CInfoH} {v : NodeN}
    (hR : EnvRep st (EnvV.ofT E wk) img e) (hok : StoreImgOK2 st img)
    (hnode : st.node? c.cv.name = some (.n v)) (hdecl : E.declared st c.cv.name = false)
    (hwk : WkSlots hs wk) (hwkOK : WkOK st wk)
    (hpush : ConLecheX86.F2.Prove.Env.InstallQuot.PushOK img e c img2 e2)
    (hlit : LitBasisWk st (EnvV.ofT E wk) lr ∧ LitResOK st lr) :
    LitBasisWk (instStep wk (st, E) c).1 (EnvV.ofT (instStep wk (st, E) c).2 wk)
        (ConLecheX86.F2.Prove.Env.LitRes.litWord lr img2.us hs c.cv.name) ∧
      LitResOK (instStep wk (st, E) c).1 (ConLecheX86.F2.Prove.Env.LitRes.litWord lr img2.us hs c.cv.name) := by
  obtain ⟨hpimg, -, hlen, -, -, -, -, -, -, -, -, -, hbelow, het, hetl, hcrec, hc5, hL⟩ := hpush
  have himg2 : img2 = nameImg img c.cv.name e.et := hpimg
  by_cases hln : litNameH wk c.cv.name = true
  ·
    have hroom : e.et + ConLecheX86.Prove.Env.crecSize e2.ews e.et ≤ e.ews.length := by
      rw [← het]; exact hetl
    rw [het] at hcrec
    obtain ⟨-, hRP⟩ :=
      ConLecheX86.F2.Prove.Env.EnvRep.install hR hok hnode hdecl hroom hlen hbelow hcrec rfl hc5 hL.1 hL.2.1
    rw [← himg2] at hRP
    have hnodes0 : ∀ i ∈ litSlots, ∃ u, st.node? (hsl hs i) = some (.n u) :=
      litNodes_of_wk hwk hwkOK
    have hnodesP : ∀ i ∈ litSlots, ∃ u, (E.pushConst st c).1.node? (hsl hs i) = some (.n u) := hnodes0
    have hres : LitResOK (instStep wk (st, E) c).1
        (ConLecheX86.F2.Prove.Env.LitRes.litWord lr img2.us hs c.cv.name) :=
      ConLecheX86.F2.Prove.Env.LitRes.litWord_model_rep (n := c.cv.name) hwk hRP hnodesP
        (ConLecheX86.Prove.View.LitResOK.of_flags rfl rfl hlit.2)
    have hst2 : (instStep wk (st, E) c).1
        = (E.pushConst st c).1.setLitRes
            (natLitH (E.pushConst st c).1 (EnvV.ofT (E.pushConst st c).2 wk) wk)
            (litFlagsH (E.pushConst st c).1 (EnvV.ofT (E.pushConst st c).2 wk) wk) := by
      unfold ConLecheX86.Prove.Env.Block.instStep
      simp only [hln, ↓reduceIte]
    obtain ⟨h0, h1⟩ := ConLecheX86.Prove.F7.LitOk.litResOK_iff.mp hres
    refine ⟨⟨h0.trans ?_, h1.trans ?_⟩, hres⟩
    · rw [hst2]
      exact ConLecheX86.Prove.View.natLitH_eq_found (fe := EnvV.ofT (E.pushConst st c).2 wk) _ rfl rfl
    · rw [hst2]
      exact ConLecheX86.Prove.View.litFlagsH_eq_found (fe := EnvV.ofT (E.pushConst st c).2 wk) _ rfl rfl
  ·
    have hL : litNameH wk c.cv.name = false := by
      cases h : litNameH wk c.cv.name with
      | false => rfl
      | true => exact absurd h hln
    have hI : isLit hs c.cv.name = false := by
      rw [ConLecheX86.Prove.Env.Block.isLit_eq hwk]; exact hL
    have hlw : ConLecheX86.F2.Prove.Env.LitRes.litWord lr img2.us hs c.cv.name = lr := by
      unfold ConLecheX86.F2.Prove.Env.LitRes.litWord
      simp only [hI, Bool.false_eq_true, ↓reduceIte]
    have hst : (instStep wk (st, E) c).1 = (E.pushConst st c).1 := by
      unfold ConLecheX86.Prove.Env.Block.instStep
      simp only [hL, Bool.false_eq_true, ↓reduceIte]
    have h := ConLecheX86.F2.Prove.View.lit_of_install_other_rep
      (fe' := EnvV.ofT (E.pushConst st c).2 wk) (E := E) (c := c)
      hR rfl rfl rfl (ConLecheX86.Prove.View.ne_of_litNameH_false hL) hlit
    rw [← hst, ← hlw] at h
    exact h

theorem decCI_of_decD {st : Store} {r : DeclH} {c : CInfoH}
    (hd : (st.decD r).isSome = true) (hc : ConLecheX86.F2.Prove.F9.Arms.installCI r = some c) :
    ∃ ci, st.decCI c = some ci := by
  obtain ⟨d, hdv⟩ := Option.isSome_iff_exists.1 hd
  cases r with
  | axiomDecl cv =>
    simp only [ConLecheX86.F2.Prove.F9.Arms.installCI, Option.some.injEq] at hc
    subst hc
    simp only [ConLecheX86.Model.Store.decD, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at hdv
    obtain ⟨a, ha, -⟩ := hdv
    exact ⟨.axiomInfo a, by simp only [ConLecheX86.Model.Store.decCI, Option.bind_eq_bind,
      Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq]; exact ⟨a, ha, rfl⟩⟩
  | defnDecl cv v h =>
    simp only [ConLecheX86.F2.Prove.F9.Arms.installCI, Option.some.injEq] at hc
    subst hc
    simp only [ConLecheX86.Model.Store.decD, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at hdv
    obtain ⟨a, ha, b, hb, -⟩ := hdv
    exact ⟨.defnInfo a b h, by simp only [ConLecheX86.Model.Store.decCI, Option.bind_eq_bind,
      Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq]; exact ⟨a, ha, b, hb, rfl⟩⟩
  | thmDecl cv v =>
    simp only [ConLecheX86.F2.Prove.F9.Arms.installCI, Option.some.injEq] at hc
    subst hc
    simp only [ConLecheX86.Model.Store.decD, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at hdv
    obtain ⟨a, ha, b, hb, -⟩ := hdv
    exact ⟨.thmInfo a, by simp only [ConLecheX86.Model.Store.decCI, Option.bind_eq_bind,
      Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq]; exact ⟨a, ha, rfl⟩⟩
  | opaqueDecl cv v =>
    simp only [ConLecheX86.F2.Prove.F9.Arms.installCI, Option.some.injEq] at hc
    subst hc
    simp only [ConLecheX86.Model.Store.decD, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at hdv
    obtain ⟨a, ha, b, hb, -⟩ := hdv
    exact ⟨.axiomInfo a, by simp only [ConLecheX86.Model.Store.decCI, Option.bind_eq_bind,
      Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq]; exact ⟨a, ha, rfl⟩⟩
  | quotDecl k cv =>
    simp only [ConLecheX86.F2.Prove.F9.Arms.installCI] at hc
    cases hc
  | indDecl b nP =>
    simp only [ConLecheX86.F2.Prove.F9.Arms.installCI] at hc
    cases hc

variable [XHost] {L2 : Lim2} (O : Outer L2)

end ConLecheX86.F2.Compose.Supply.InstWhole
