import ConLecheX86.F2.Prove.Walk.GoMAsm
import ConLecheX86.F2.Prove.Walk.GoMEntry
import ConLecheX86.F2.Prove.Walk.GoMBvar
import ConLecheX86.F2.Prove.Walk.GoMMiss
import ConLecheX86.F2.Prove.Walk.GoMAppLem
import ConLecheX86.F2.Prove.Walk.GoMAppFc
import ConLecheX86.F2.Prove.Walk.GoMAppFv
import ConLecheX86.F2.Prove.Walk.GoMAppFw
import ConLecheX86.F2.Prove.Walk.GoMAppAv
import ConLecheX86.F2.Prove.Walk.GoMAppA
import ConLecheX86.F2.Prove.Walk.GoMAppT
import ConLecheX86.F2.Prove.Walk.GoMBin
import ConLecheX86.F2.Prove.Walk.GoMLet
import ConLecheX86.F2.Prove.Walk.GoMProj
import ConLecheX86.F2.Prove.Walk.GoMOut

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.Walk

namespace ConLecheX86.F2.Prove.Walk.GoM

variable [XHost]

theorem goM_meets_at {V : Tables2} {dm dd : Nat} (cal : CalleesM V dm) (ih : GoBelow V dm dd)
    (he : GoEBelow V dm dd)
    {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Walk.GoCode.code_inst_rev_go_m k) :
    (goMC V dm true dd).Meets dd (Kraken.Labels.label! "inst_rev_go_m") :=
  goM_of_regions fun x R ra t hargs hacc hstk hdd hal c => match c with
    | .entry => r_entry hk x R ra t hargs hacc hstk hdd hal
    | .bvar => r_bvar hk cal ih x R ra t hargs hacc hstk hdd hal
    | .miss => r_miss hk ih x R ra t hargs hacc hstk hdd hal
    | .appFc f a => r_appFc hk ih x R ra t hargs hacc hstk hdd hal f a
    | .appFv f a => r_appFv hk ih x R ra t hargs hacc hstk hdd hal f a
    | .appFw f a c f' => r_appFw hk ih x R ra t hargs hacc hstk hdd hal f a c f'
    | .appAv a c f' => r_appAv hk ih x R ra t hargs hacc hstk hdd hal a c f'
    | .appA c f' a' => r_appA hk cal x R ra t hargs hacc hstk hdd hal c f' a'
    | .appT c f' a' => r_appT hk cal x R ra t hargs hacc hstk hdd hal c f' a'
    | .bin lam ty b => r_bin hk ih x R ra t hargs hacc hstk hdd hal lam ty b
    | .binT lam ty b c ty' => r_binT hk ih he x R ra t hargs hacc hstk hdd hal lam ty b c ty'
    | .binB lam c ty' b' => r_binB hk cal x R ra t hargs hacc hstk hdd hal lam c ty' b'
    | .binTv lam ty b => r_binTv hk ih x R ra t hargs hacc hstk hdd hal lam ty b
    | .binBv lam b c ty' => r_binBv hk ih x R ra t hargs hacc hstk hdd hal lam b c ty'
    | .letE ty v b => r_letE hk ih x R ra t hargs hacc hstk hdd hal ty v b
    | .letT ty v b c ty' => r_letT hk ih x R ra t hargs hacc hstk hdd hal ty v b c ty'
    | .letV b c ty' v' => r_letV hk ih he x R ra t hargs hacc hstk hdd hal b c ty' v'
    | .letB c ty' v' b' => r_letB hk cal x R ra t hargs hacc hstk hdd hal c ty' v' b'
    | .proj sn i e => r_proj hk cal ih x R ra t hargs hacc hstk hdd hal sn i e
    | .out c r => r_out hk x R ra t hargs hacc hstk hdd hal c r
    | .out3 c r => r_out3 hk x R ra t hargs hacc hstk hdd hal c r

end ConLecheX86.F2.Prove.Walk.GoM
