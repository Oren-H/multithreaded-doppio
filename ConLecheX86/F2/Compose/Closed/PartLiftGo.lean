import ConLecheX86.F2.Compose.Supply.ZeroWords
import ConLecheX86Text.Version30
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Compose.Bridge.WalkWk
import ConLecheX86.F2.Compose.Placed3.Part2
import ConLecheX86.F2.Compose.Placed3.Part3
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Prove.Walk.LiftGoMeets
import ConLecheX86.F2.Prove.Walk.GoMeets
import ConLecheX86.F2.Prove.Walk.GoText
import ConLecheX86.F2.Prove.Walk.Wrap
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkBVar2
import ConLecheX86.F2.Prove.Store.MkLam
import ConLecheX86.F2.Prove.Store.MkLet2
import ConLecheX86.F2.Prove.Store.MkPi
import ConLecheX86.F2.Prove.Store.MkProj2
import ConLecheX86.F2.Compose.Supply.ZeroWordsText
import ConLecheX86.F2.Prove.Walk.LiftCodeText
import ConLecheX86.F2.Prove.Store.MkLamText
import ConLecheX86.F2.Prove.Store.MkProj2Text
import ConLecheX86.F2.Prove.Store.MkBVar2Text
import ConLecheX86.F2.Prove.Store.MkApp2Text

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Compose.Closed.PartLiftGo

open ConLecheX86.Compose (HostOf)

theorem walkCallees_c3 {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version30.code ro]
    (i0 : StoreTImg) (st0 : Store) {dm : Nat} (hdm : dm < 2 ^ 32) :
    ConLecheX86.F2.Prove.Walk.Callees
      (ConLecheX86.F2.Compose.Bridge.freshT
        (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg i0)) st0) dm := by
  haveI : ConLecheX86.F2.Prove.Store.MkApp.FarOK := ConLecheX86.F2.Prove.Store.MkApp.farOK_of ro
  obtain ⟨_, ha⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_app
  obtain ⟨_, hl⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lam
  obtain ⟨_, hp⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_pi
  obtain ⟨_, hb⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_bvar
  obtain ⟨_, he⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_let
  obtain ⟨_, hj⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_proj
  obtain ⟨_, hw⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_walk_wrap
  exact ConLecheX86.F2.Compose.Bridge.walkCallees_wk i0 st0
    (ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_meets_f2 ha)
    (ConLecheX86.F2.Prove.Store.MkLam.mkLam_meets_code (ConLecheX86.F2.Prove.Store.MkLam.code_eq_text ▸ hl))
    (ConLecheX86.F2.Prove.Store.MkPi.mkForallE_meets_code (ConLecheX86.F2.Prove.Store.MkPi.code_eq_text ▸ hp))
    (ConLecheX86.F2.Prove.Store.MkBVar.st_mk_bvar_meets_f2 hb)
    (ConLecheX86.F2.Prove.Store.MkLet.st_mk_let_meets_f2 he)
    (ConLecheX86.F2.Prove.Store.MkProj.st_mk_proj_meets_f2 hj)
    (ConLecheX86.F2.Prove.Walk.Wrap.walk_wrap_meets_f2 hw) hdm

end ConLecheX86.F2.Compose.Closed.PartLiftGo
