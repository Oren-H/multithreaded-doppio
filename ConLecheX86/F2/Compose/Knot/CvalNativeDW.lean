import ConLecheX86Text.Version37
import ConLecheX86.F2.Prove.F5c.CvalAt
import ConLecheX86.F2.Prove.F5c.ILPGoMeets
import ConLecheX86.F2.Compose.Bridge.WTgParts
import ConLecheX86.F2.Compose.Bridge.DeclTKeep
import ConLecheX86.F2.Compose.Bridge.B11Makers
import ConLecheX86.F2.Compose.Bridge.B11Lvl
import ConLecheX86.F2.Compose.Bridge.B11ChunkH2
import ConLecheX86.F2.Prove.Store.GenMk2
import ConLecheX86.F2.Prove.Store.GenFixProof2
import ConLecheX86.F2.Prove.Store.GenVarProof2
import ConLecheX86.F2.Prove.Store.MkLet2
import ConLecheX86.F2.Prove.Store.MkProj2
import ConLecheX86.F2.Prove.Store.MkLListMeets2
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkLam
import ConLecheX86.F2.Prove.Store.MkPi
import ConLecheX86.F2.Prove.Store.MakersFull2
import ConLecheX86.F2.Prove.Lvl.Subst
import ConLecheX86.F2.Prove.Walk.Wrap
import ConLecheX86.F2.Prove.Env.EnvFind
import ConLecheX86.F2.Prove.Kept.CtGet
import ConLecheX86.F2.Prove.Kept.CtClosed
import ConLecheX86.F2.FlushCone.Cap16.LiftsPV
import ConLecheX86.Hand.Lx.CtAtX
import ConLecheX86.Hand.Lx.EnvFindP
import ConLecheX86.Hand.Lx.Sim
import ConLecheX86.F2.Prove.Store.GenFix0Proof2
import ConLecheX86.F2.Prove.F5c.CvalAtText
import ConLecheX86.Hand.Lx.EnvFindPText
import ConLecheX86.F2.Prove.Store.MkLamText
import ConLecheX86.F2.Prove.Store.MkProj2Text
import ConLecheX86.F2.Prove.Store.MkApp2Text
import ConLecheX86.F2.Prove.Kept.CtGetText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store
open ConLecheX86.F2.Compose.Bridge (wTg dwT genPartG mkVC_dw dw_internE dwT_keep wTg_keep)

namespace ConLecheX86.F2.Compose.Knot.CvalNativeDW

variable [XHost]

theorem ctCalleesX_dwT_of_texts
    {kef kcg kvg kcp kvp kfr krw : Nat}
    (p_ef : XInfixAt ConLecheX86.Text.F2.fn.env_find kef)
    (p_cg : XInfixAt ConLecheX86.Text.F2.fn.kr_ctty_get kcg)
    (p_vg : XInfixAt ConLecheX86.Text.F2.fn.kr_ctval_get kvg)
    (p_cp : XInfixAt ConLecheX86.Text.F2.fn.kr_ctty_put kcp)
    (p_vp : XInfixAt ConLecheX86.Text.F2.fn.kr_ctval_put kvp)
    (p_fr : XInfixAt ConLecheX86.Text.Version37.fn.kr_fresh kfr)
    (p_rw : XInfixAt ConLecheX86.Text.Version37.fn.res_walk krw) (i0 : StoreTImg)
    (h_ilpx : (ConLecheX86.Hand.Lx.ilpXC (dwT (wTg i0))).Meets 0 (Kraken.Labels.label! "inst_lparams_x")) :
    ConLecheX86.Hand.Lx.CtAtX.CtCalleesX (dwT (wTg i0)) where
  ctyGet := ConLecheX86.F2.Prove.Kept.kr_ctty_get_meets_f2 p_cg
  cvalGet := ConLecheX86.F2.Prove.Kept.kr_ctval_get_meets_f2 p_vg
  find := ConLecheX86.Hand.Lx.EnvFindP.env_find_meets_p p_ef
  ilp := h_ilpx
  ctyPut := ConLecheX86.F2.Prove.Kept.CtPut.kr_ctty_put_meets_f2 p_cp p_fr p_rw
  cvalPut := ConLecheX86.F2.Prove.Kept.CtPut.kr_ctval_put_meets_f2 p_vp p_fr p_rw

theorem cval_native_dw
    {kcv kef kcg kvg kcp kvp kfr krw : Nat}
    (p_cv : XInfixAt ConLecheX86.Text.Version37.fn.const_val_at kcv)
    (p_ef : XInfixAt ConLecheX86.Text.F2.fn.env_find kef)
    (p_cg : XInfixAt ConLecheX86.Text.F2.fn.kr_ctty_get kcg)
    (p_vg : XInfixAt ConLecheX86.Text.F2.fn.kr_ctval_get kvg)
    (p_cp : XInfixAt ConLecheX86.Text.F2.fn.kr_ctty_put kcp)
    (p_vp : XInfixAt ConLecheX86.Text.F2.fn.kr_ctval_put kvp)
    (p_fr : XInfixAt ConLecheX86.Text.Version37.fn.kr_fresh kfr)
    (p_rw : XInfixAt ConLecheX86.Text.Version37.fn.res_walk krw)
    (h_ilpx : ∀ i0, (ConLecheX86.Hand.Lx.ilpXC (dwT (wTg i0))).Meets 0 (Kraken.Labels.label! "inst_lparams_x")) :
    ∀ i0, (ConLecheX86.Hand.Lx.CtAtX.cvalAtCX (dwT (wTg i0))).Meets 0 (Kraken.Labels.label! "const_val_at") :=
  fun i0 => ConLecheX86.F2.Prove.F5c.CtAt.const_val_at_meets p_cv
    (ctCalleesX_dwT_of_texts p_ef p_cg p_vg p_cp p_vp p_fr p_rw i0 (h_ilpx i0))
    (fun R hwf h => ConLecheX86.Hand.Lx.LxOK.res R hwf h)

end ConLecheX86.F2.Compose.Knot.CvalNativeDW
