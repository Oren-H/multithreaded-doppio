import ConLecheX86.F2.Prove.UwL.RA1
import ConLecheX86.F2.Prove.UwL.RA2
import ConLecheX86.F2.Prove.UwL.RA3
import ConLecheX86.F2.Prove.UwL.RA4
import ConLecheX86.F2.Prove.UwL.RB1
import ConLecheX86.F2.Prove.UwL.RB2
import ConLecheX86.F2.Prove.UwL.RB3
import ConLecheX86.F2.Prove.UwL.RB4
import ConLecheX86.F2.Prove.UwL.RB5
import ConLecheX86.F2.Prove.UwL.RB6
import ConLecheX86.F2.Prove.UwL.RC1
import ConLecheX86.F2.Prove.UwL.RC2
import ConLecheX86.F2.Prove.UwL.RC3
import ConLecheX86.F2.Prove.UwL.RC4
import ConLecheX86.F2.Prove.UwL.RC5
import ConLecheX86.F2.Prove.UwL.RC6
import ConLecheX86.F2.Prove.UwL.RD2
import ConLecheX86.F2.Prove.UwL.RD4

open Kraken.X64

open ConLeche
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.Loop (HDL limW uwlC resUW costUW)

namespace ConLecheX86.F2.Prove.UwL

variable [XHost] {W : KView} {E : Env}

/-- **Every region.** -/
theorem regs {nc nd nm k : Nat} (hk : XInfixAt Code.code k) (hL : Laws W E) (hC : Callees W E nc nd nm) (hs : W.Stk) : ∀ c, Reg W E c
  | .entry => r_entry hk hL hC
  | .w2 cur A => r_w2 hk hL hC cur A
  | .wdone hd args => r_wdone hk hL hC hd args
  | .wback => r_wback hk hL hC
  | .sl cur m => r_sl hk hL hC cur m
  | .sldone hd m => r_sldone hk hL hC hd m
  | .ef0 hd nn m => r_ef0 hk hL hC hd nn m
  | .efk φ hd m => r_efk hk hL hC φ hd m
  | .wraw hd nn args => r_wraw hk hL hC hs hd nn args
  | .wgo g hd v b args => r_wgo hk hL hC g hd v b args
  | .cvk g lim v args => r_cvk hk hL hC g lim v args
  | .buf g lim v args => r_buf hk hL hC g lim v args
  | .lam g lim v b args => r_lam hk hL hC g lim v b args
  | .cp g lim v b args cur j => r_cp hk hL hC g lim v b args cur j
  | .lbody g lim v b args => r_lbody hk hL hC g lim v b args
  | .peel g lim v args raw b i => r_peel hk hL hC g lim v args raw b i
  | .pend g lim v args raw b i => r_pend hk hL hC g lim v args raw b i
  | .look g lim v args raw b i h => r_look hk hL hC g lim v args raw b i h
  | .lookh g lim v args raw b i h => r_lookh hk hL hC g lim v args raw b i h
  | .lookc g lim v args raw b i rk => r_lookc hk hL hC g lim v args raw b i rk
  | .go g lim v args none b i => r_go_none hk hC g lim v args b i
  | .go g lim v args (some c) b i => r_go_some hk hC g lim v args c b i
  | .inst g args none b i => r_inst_none hk hC g args b i
  | .inst g args (some c) b i => r_inst_some hk hC g args c b i
  | .insted g args raw a i => r_insted hk g args raw a i
  | .mk g args raw a i => r_mk hk hC g args raw a i
  | .lamfree g args raw a => r_lamfree hk g args raw a
  | .tailv g a => r_tailv hk hL hC g a
  | .core g args raw r => r_core hk g args raw r

/-- **`unfold_whnf_c` with a limit meets `uwlC`** at the unfolding `unfoldLimHF2`. -/
theorem uwl_meets {nc nd nm k : Nat} (hk : XInfixAt Code.code k) (hL : Laws W E) (hC : Callees W E nc nd nm) (hs : W.Stk) (h1 : 4096 ≤ E.nu) (h2 : E.nu ≤ 65536) :
    (uwlC (KView.withEnv W) E.K E.UW E.n E.nu).Meets 0 (Kraken.Labels.label! "unfold_whnf_c") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by decide) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  have G : Ent E x t := ⟨hargs, hacc, hal, hdf, h1, h2⟩
  refine (cuts W E x R ra t).runs_label (fun c => regs hk hL hC hs c x R ra t G hargs.2) .entry rfl rfl ?_
  show Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (Knot x (g0 x x.φ) t.regs.rsp.toBitVec ∗ R)) t.dmem
  refine Satisfies.mono ?_ hmem
  rw [memRegion_zero, emp_sepConj]
  simp only [uwlC, Loop.rmCJ, rmC, MachineData.noMem, Knot, g0]
  xent

end ConLecheX86.F2.Prove.UwL
