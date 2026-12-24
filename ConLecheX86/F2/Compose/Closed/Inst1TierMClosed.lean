import ConLecheX86Text.F2
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Compose.Closed.NestCrestKM
import ConLecheX86.F2.Compose.Closed.NestKeepM
import ConLecheX86.F2.Compose.Bridge.Inst1MKnotM

open Kraken.X64

set_option autoImplicit false

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose.Closed.Inst1TierMClosed

theorem stmtInst1TierM_closed {ro : Program} :
    ConLecheX86.F2.Compose.Closed.NestCrestKM.StmtInst1TierM ro := by
  intro _ _ M Lb hM L2 Lw T _hV n hn32
  haveI : ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK := ConLecheX86.F2.Compose.Supply.ZeroWords.zeroOK_of ro
  haveI : ConLecheX86.F2.Prove.Store.MkApp.FarOK := ConLecheX86.F2.Prove.Store.MkApp.farOK_of ro
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F5B1_inst_rev_m
  obtain ⟨_, hka⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_app
  obtain ⟨_, hkl⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_lam
  obtain ⟨_, hkp⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_pi
  obtain ⟨_, hkb⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_bvar
  obtain ⟨_, hke⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_let
  obtain ⟨_, hkj⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_proj
  obtain ⟨_, hkw⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_walk_wrap
  exact ConLecheX86.F2.Compose.Bridge.L18M.inst1K_of_native_plainM hM Lw
    (ConLecheX86.F2.Compose.Bridge.DeclHDM.declWordOK_wholeM M Lw)
    (dm := 16) hn32 (by simp only [ConLecheX86.Prove.F7.cStackSlack]; omega)
    (fun st0 vi0 g dd =>
      ConLecheX86.F2.Compose.Supply.StepWalk.inst1M_wk hk hka hkl hkp hkb hke hkj hkw vi0 st0 g dd)

end ConLecheX86.F2.Compose.Closed.Inst1TierMClosed
