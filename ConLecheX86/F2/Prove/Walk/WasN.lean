import ConLecheX86.F2.Prove.Walk.WnG
import ConLecheX86.F2.Prove.Walk.WasNAsm
import ConLecheX86.F2.Prove.Walk.WasNEntry
import ConLecheX86.F2.Prove.Walk.WasNBvar
import ConLecheX86.F2.Prove.Walk.WasNMiss
import ConLecheX86.F2.Prove.Walk.WasNAppFc
import ConLecheX86.F2.Prove.Walk.WasNAppFw
import ConLecheX86.F2.Prove.Walk.WasNAppAv
import ConLecheX86.F2.Prove.Walk.WasNAppA
import ConLecheX86.F2.Prove.Walk.WasNAppT
import ConLecheX86.F2.Prove.Walk.WasNBinTop
import ConLecheX86.F2.Prove.Walk.WasNBinTv
import ConLecheX86.F2.Prove.Walk.WasNBinT
import ConLecheX86.F2.Prove.Walk.WasNBinBv
import ConLecheX86.F2.Prove.Walk.WasNBinB
import ConLecheX86.F2.Prove.Walk.WasNLetE
import ConLecheX86.F2.Prove.Walk.WasNLetT
import ConLecheX86.F2.Prove.Walk.WasNLetV
import ConLecheX86.F2.Prove.Walk.WasNLetB
import ConLecheX86.F2.Prove.Walk.WasNProj
import ConLecheX86.F2.Prove.Walk.WasNOut
import ConLecheX86.F2.Prove.Walk.WasB
import ConLecheX86.F2.Prove.Walk.WasNWay
import ConLecheX86.F2.Prove.Walk.GoM
import ConLecheX86.F2.Prove.Walk.GoE
import ConLecheX86.F2.Prove.Walk.GoInduct
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.Walk.WasNCuts
import ConLecheX86.F2.Prove.Walk.WasNBase
import ConLecheX86.F2.Prove.Walk.WnWasCode
import ConLecheX86.F2.Prove.Walk.WnBWasCode
open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

namespace ConLecheX86.F2.Prove.Walk.GoN.Was
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk.GoM

variable [XHost]

/-- The arguments at a smaller reservation of the makers. -/
theorem goMC_args_low {V : Tables2} {m dm dd : Nat} (h : m ≤ dm) {x : GoMArgs V} {t : MachineData} (ha : (goMC V dm true dd).args x t) : (goMC V m true dd).args x t := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, hlim, hrsp, h17⟩ := ha
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, by lia, fun h => by have := hrsp h; lia, h17⟩

theorem goN_regions {V : Tables2} {m dm dd : Nat} (hdm : classRoom m ≤ dm) (calm : CalleesM V m) (oldm : Older V m) (cal : CalleesM V dm) (old : Older V dm)
    (ih : GoBelow V dm dd) {k kb : Nat} (hkb : XInfixAt ConLecheX86.F2.Prove.Walk.WnBWasCode.code_inst_rev_was_b kb)
    (hk : XInfixAt ConLecheX86.F2.Prove.Walk.WnWasCode.code_inst_rev_was_n k)
    (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (hargs : (goMC V dm true dd).args x t.noMem) (hacc : (goMC V dm true dd).acc x t.noMem) (hstk : StackOK dd t) (hdd : dd < 2 ^ 64)
    (hrm : dm ≤ dd ∧ dm ≤ t.regs.rsp.toBitVec.toNat) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hpl : Wn.IsPlace x.pl) (c : Cut V) (hne : c ≠ .entry) :
    (cuts V dd x R ra t).Region (Post V dm dd x R ra t) c :=
  match c with
    | .entry => absurd rfl hne
    | .bvar => r_bvar hk x R ra t hargs hacc hstk hdd hal
    | .miss => r_miss hk ih x R ra t hargs hacc hstk hdd
        (fun _ hpre hm hc => B.goB_from_miss calm oldm hkb (goMC_args_low (by unfold classRoom at hdm; lia) hargs) hacc hstk hdd hal
          (ClassRoom.of_entry hc (Nat.le_trans hdm hrm.1) (Nat.le_trans hdm hrm.2)) hpl hpre hm)
        (deep_ok x R ra t hargs hacc hstk hdd hrm hal hpl) hal
    | .appFc f a => r_appFc hk ih x R ra t hargs hacc hstk hdd hal f a
    | .appFw f a c f' => r_appFw hk ih x R ra t hargs hacc hstk hdd hal f a c f'
    | .appAv a c f' => r_appAv hk x R ra t hargs hacc hstk hdd hal a c f'
    | .appA c f' a' => r_appA hk cal x R ra t hargs hacc hstk hdd hal hpl c f' a'
    | .appT c f' a' => r_appT hk cal x R ra t hargs hacc hstk hdd hal c f' a'
    | .bin lam ty b => r_bin hk ih x R ra t hargs hacc hstk hdd (deep_ok x R ra t hargs hacc hstk hdd hrm hal hpl) hal lam ty b
    | .binT lam ty b c ty' => r_binT hk ih old x R ra t hargs hacc hstk hdd hal lam ty b c ty'
    | .binB lam c ty' b' => r_binB hk cal x R ra t hargs hacc hstk hdd hal lam c ty' b'
    | .binTv lam ty b => r_binTv hk x R ra t hargs hacc hstk hdd hal lam ty b
    | .binBv lam b c ty' => r_binBv hk x R ra t hargs hacc hstk hdd hal lam b c ty'
    | .letE ty v b => r_letE hk ih x R ra t hargs hacc hstk hdd (deep_ok x R ra t hargs hacc hstk hdd hrm hal hpl) hal ty v b
    | .letT ty v b c ty' => r_letT hk ih x R ra t hargs hacc hstk hdd hal ty v b c ty'
    | .letV b c ty' v' => r_letV hk ih old x R ra t hargs hacc hstk hdd hal b c ty' v'
    | .letB c ty' v' b' => r_letB hk cal x R ra t hargs hacc hstk hdd hal c ty' v' b'
    | .proj sn i e => r_proj hk cal ih x R ra t hargs hacc hstk hdd (deep_ok x R ra t hargs hacc hstk hdd hrm hal hpl) hal sn i e
    | .out c r => r_out hk x R ra t hargs hacc hstk hdd hal hpl c r
    | .out3 c r => r_out3 hk x R ra t hargs hacc hstk hdd hal c r

/-- The walk at one reservation, from the walk at every smaller one. -/
theorem goN_meets_at {V : Tables2} {m dm dd : Nat} (hdm : classRoom m ≤ dm) (calm : CalleesM V m) (oldm : Older V m) (cal : CalleesM V dm) (old : Older V dm)
    (ih : GoBelow V dm dd) {k kb : Nat} (hkb : XInfixAt ConLecheX86.F2.Prove.Walk.WnBWasCode.code_inst_rev_was_b kb)
    (hk : XInfixAt ConLecheX86.F2.Prove.Walk.WnWasCode.code_inst_rev_was_n k) :
    (goRC V dm dd).Meets dd (Kraken.Labels.label! "inst_rev_was_n") :=
  goN_of_regions fun x R ra t hargs hacc hstk hdd hrm hal hpl c => by
    by_cases hc : c = .entry
    · subst hc
      exact r_entry hk x R ra t hargs hacc hstk hdd hal
    · exact goN_regions hdm calm oldm cal old ih hkb hk x R ra t hargs hacc hstk hdd hrm hal hpl c hc

theorem goRC_meets {V : Tables2} {m dm : Nat} (cal : CalleesM V m) (hdm : classRoom m ≤ dm) (hlt : dm < 2 ^ 64) {kn kb ko km kp : Nat}
    (hkn : XInfixAt WnWasCode.code_inst_rev_was_n kn) (hkb : XInfixAt WnBWasCode.code_inst_rev_was_b kb) (hko : XInfixAt WnCode.code_inst_rev_n_old ko)
    (hkm : XInfixAt GoCode.code_inst_rev_go_m km) (hkp : XInfixAt (GoCode.code_inst_rev_go_p ++ GoCode.code_inst_rev_go_e) kp) (dd : Nat) :
    (goRC V dm dd).Meets dd (Kraken.Labels.label! "inst_rev_was_n") :=
  have h : m ≤ dm := by unfold classRoom at hdm; lia
  have cal' := callees_up cal h hlt
  goN_induct (fun _ ih => goN_meets_at hdm cal (older cal cal.dm_ge hko hkm hkp) cal' (older cal' cal'.dm_ge hko hkm hkp) ih hkb hkn) dd

end ConLecheX86.F2.Prove.Walk.GoN.Was
