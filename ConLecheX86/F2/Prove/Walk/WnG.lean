import ConLecheX86.F2.Prove.Walk.WnGAsm
import ConLecheX86.F2.Prove.Walk.WnGEntry
import ConLecheX86.F2.Prove.Walk.WnGBvar
import ConLecheX86.F2.Prove.Walk.WnGMiss
import ConLecheX86.F2.Prove.Walk.WnGAppFc
import ConLecheX86.F2.Prove.Walk.WnGAppFw
import ConLecheX86.F2.Prove.Walk.WnGAppAv
import ConLecheX86.F2.Prove.Walk.WnGAppA
import ConLecheX86.F2.Prove.Walk.WnGAppT
import ConLecheX86.F2.Prove.Walk.WnGBinTop
import ConLecheX86.F2.Prove.Walk.WnGBinTv
import ConLecheX86.F2.Prove.Walk.WnGBinT
import ConLecheX86.F2.Prove.Walk.WnGBinBv
import ConLecheX86.F2.Prove.Walk.WnGBinB
import ConLecheX86.F2.Prove.Walk.WnGLetE
import ConLecheX86.F2.Prove.Walk.WnGLetT
import ConLecheX86.F2.Prove.Walk.WnGLetV
import ConLecheX86.F2.Prove.Walk.WnGLetB
import ConLecheX86.F2.Prove.Walk.WnGProj
import ConLecheX86.F2.Prove.Walk.WnGOut
import ConLecheX86.F2.Prove.Walk.WnB
import ConLecheX86.F2.Prove.Walk.WnWay
import ConLecheX86.F2.Prove.Walk.GoM
import ConLecheX86.F2.Prove.Walk.GoE
import ConLecheX86.F2.Prove.Walk.GoInduct
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

namespace ConLecheX86.F2.Prove.Walk.GoN
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk.GoM

variable [XHost]

/-- The arguments at a smaller reservation of the makers. -/
theorem goMC_args_low {V : Tables2} {m dm dd : Nat} (h : m ≤ dm) {x : GoMArgs V} {t : MachineData} (ha : (goMC V dm true dd).args x t) : (goMC V m true dd).args x t := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, hlim, hrsp, h17⟩ := ha
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, by omega, fun h => by have := hrsp h; omega, h17⟩

/-- `m` is what a visit of the walk without a guard needs beside its frames, `dm` the walk with the guard: 14 levels more. -/
theorem goN_meets_at {V : Tables2} {m dm dd : Nat} (hdm : classRoom m ≤ dm) (calm : CalleesM V m) (oldm : Older V m) (cal : CalleesM V dm) (old : Older V dm)
    (ih : GoBelow V dm dd) {k kb : Nat} (hkb : XInfixAt ConLecheX86.F2.Prove.Walk.WnBCode.code_inst_rev_go_b kb)
    (hk : XInfixAt ConLecheX86.F2.Prove.Walk.WnCode.code_inst_rev_go_n k) :
    (goRC V dm dd).Meets dd (Kraken.Labels.label! "inst_rev_go_n") :=
  goN_of_regions fun x R ra t hargs hacc hstk hdd hrm hal c => match c with
    | .entry => r_entry hk x R ra t hargs hacc hstk hdd hal
    | .bvar => r_bvar hk x R ra t hargs hacc hstk hdd hal
    | .miss => r_miss hk ih x R ra t hargs hacc hstk hdd
        (fun _ hpre hm hc => B.goB_from_miss calm oldm hkb (goMC_args_low (by unfold classRoom at hdm; omega) hargs) hacc hstk hdd hal
          (ClassRoom.of_entry hc (Nat.le_trans hdm hrm.1) (Nat.le_trans hdm hrm.2)) hpre hm) hal
    | .appFc f a => r_appFc hk ih x R ra t hargs hacc hstk hdd hal f a
    | .appFw f a c f' => r_appFw hk ih x R ra t hargs hacc hstk hdd hal f a c f'
    | .appAv a c f' => r_appAv hk x R ra t hargs hacc hstk hdd hal a c f'
    | .appA c f' a' => r_appA hk cal x R ra t hargs hacc hstk hdd hal c f' a'
    | .appT c f' a' => r_appT hk cal x R ra t hargs hacc hstk hdd hal c f' a'
    | .bin lam ty b => r_bin hk ih x R ra t hargs hacc hstk hdd hal lam ty b
    | .binT lam ty b c ty' => r_binT hk ih old x R ra t hargs hacc hstk hdd hal lam ty b c ty'
    | .binB lam c ty' b' => r_binB hk cal x R ra t hargs hacc hstk hdd hal lam c ty' b'
    | .binTv lam ty b => r_binTv hk x R ra t hargs hacc hstk hdd hal lam ty b
    | .binBv lam b c ty' => r_binBv hk x R ra t hargs hacc hstk hdd hal lam b c ty'
    | .letE ty v b => r_letE hk ih x R ra t hargs hacc hstk hdd hal ty v b
    | .letT ty v b c ty' => r_letT hk ih x R ra t hargs hacc hstk hdd hal ty v b c ty'
    | .letV b c ty' v' => r_letV hk ih old x R ra t hargs hacc hstk hdd hal b c ty' v'
    | .letB c ty' v' b' => r_letB hk cal x R ra t hargs hacc hstk hdd hal c ty' v' b'
    | .proj sn i e => r_proj hk cal ih x R ra t hargs hacc hstk hdd hal sn i e
    | .out c r => r_out hk x R ra t hargs hacc hstk hdd hal c r
    | .out3 c r => r_out3 hk x R ra t hargs hacc hstk hdd hal c r

/-- **What the numbered walk calls of the older ones**, from the makers. -/
theorem older {V : Tables2} {dm : Nat} (cal : CalleesM V dm) (h16 : 16 ≤ dm) {ko km kp : Nat}
    (hko : XInfixAt WnCode.code_inst_rev_n_old ko) (hkm : XInfixAt GoCode.code_inst_rev_go_m km)
    (hkp : XInfixAt (GoCode.code_inst_rev_go_p ++ GoCode.code_inst_rev_go_e) kp) : Older V dm where
  old := ConLecheX86.F2.Prove.Walk.Wn.old_meets hko cal.wrap
  goM := fun dd => ConLecheX86.F2.Prove.Walk.go_induct (fun _ ih => ConLecheX86.F2.Prove.Walk.GoM.goM_meets_at cal ih
      (fun dd' _ => ConLecheX86.F2.Prove.Walk.goE_meets cal hkp.append_right dd') hkm) dd
  goE := fun dd => ConLecheX86.F2.Prove.Walk.goE_meets cal hkp.append_right dd
  dm16 := h16

/-- The callees at a larger reservation. -/
theorem callees_up {V : Tables2} {m dm : Nat} (cal : CalleesM V m) (h : m ≤ dm) (hlt : dm < 2 ^ 64) : CalleesM V dm :=
  { cal with bvar := cal.bvar.mono_room h hlt, letE := cal.letE.mono_room h hlt, proj := cal.proj.mono_room h hlt, dm_lt := hlt, dm_ge := Nat.le_trans cal.dm_ge h }

/-- **`inst_rev_go_n` at every reservation**, `m` the makers' own room, `dm` the walk's: 14 levels of `inst_rev_go_b` and `m`. -/
theorem goRC_meets {V : Tables2} {m dm : Nat} (cal : CalleesM V m) (hdm : classRoom m ≤ dm) (hlt : dm < 2 ^ 64) {kn kb ko km kp : Nat}
    (hkn : XInfixAt WnCode.code_inst_rev_go_n kn) (hkb : XInfixAt WnBCode.code_inst_rev_go_b kb) (hko : XInfixAt WnCode.code_inst_rev_n_old ko)
    (hkm : XInfixAt GoCode.code_inst_rev_go_m km) (hkp : XInfixAt (GoCode.code_inst_rev_go_p ++ GoCode.code_inst_rev_go_e) kp) (dd : Nat) :
    (goRC V dm dd).Meets dd (Kraken.Labels.label! "inst_rev_go_n") :=
  have h : m ≤ dm := by unfold classRoom at hdm; omega
  have cal' := callees_up cal h hlt
  goN_induct (fun _ ih => goN_meets_at hdm cal (older cal cal.dm_ge hko hkm hkp) cal' (older cal' cal'.dm_ge hko hkm hkp) ih hkb hkn) dd

end ConLecheX86.F2.Prove.Walk.GoN
