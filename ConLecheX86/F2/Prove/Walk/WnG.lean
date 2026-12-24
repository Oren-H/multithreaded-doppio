import ConLecheX86.F2.Prove.Walk.WnGAsm
import ConLecheX86.F2.Prove.Walk.WnGEntry
import ConLecheX86.F2.Prove.Walk.WnOver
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
import ConLecheX86.F2.Prove.Walk.WnD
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
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, by lia, fun h => by have := hrsp h; lia, h17⟩

theorem goN_regions {V : Tables2} {m dm dd : Nat} (hdm : classRoom m ≤ dm) (calm : CalleesM V m) (oldm : Older V m) (cal : CalleesM V dm) (old : Older V dm)
    (look : Wn.Look.LookRuns) (ih : GoBelow V dm dd) (iq : GoQBelow V dm dd) (sr : B.SilentR V m) (hd : DeepOK V dm dd) {k kb kw : Nat} (hkb : XInfixAt ConLecheX86.F2.Prove.Walk.WnBCode.code_inst_rev_go_b kb)
    (hkw : XInfixAt ConLecheX86.F2.Prove.Walk.WkCode.code_wk_over_b kw) (hk : XInfixAt ConLecheX86.F2.Prove.Walk.WnCode.code_inst_rev_go_n k)
    (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (hargs : (goMC V dm true dd).args x t.noMem) (hacc : (goMC V dm true dd).acc x t.noMem) (hstk : StackOK dd t) (hdd : dd < 2 ^ 64)
    (hrm : dm ≤ dd ∧ dm ≤ t.regs.rsp.toBitVec.toNat) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hpl : Wn.IsPlace x.pl) (c : Cut V) (hne : c ≠ .entry) :
    (cuts V dd x R ra t).Region (Post V dm dd x R ra t) c :=
  match c with
    | .entry => absurd rfl hne
    | .bvar => r_bvar hk x R ra t hargs hacc hstk hdd hal
    | .miss => r_miss hk iq x R ra t hargs hacc hstk hdd
        (fun _ hpre hm hc => B.goB_from_miss calm oldm sr look hkb hkw (goMC_args_low (by unfold classRoom at hdm; lia) hargs) hacc hstk hdd hal
          (ClassRoom.of_entry hc (Nat.le_trans hdm hrm.1) (Nat.le_trans hdm hrm.2)) hpl hpre hm)
        (hd x R ra t hargs hacc hstk hdd hrm hal hpl) hal
    | .appFc f a => r_appFc hk ih x R ra t hargs hacc hstk hdd hal f a
    | .appFw f a c f' => r_appFw hk ih x R ra t hargs hacc hstk hdd hal f a c f'
    | .appAv a c f' => r_appAv hk x R ra t hargs hacc hstk hdd hal a c f'
    | .appA c f' a' => r_appA hk cal x R ra t hargs hacc hstk hdd hal hpl c f' a'
    | .appT c f' a' => r_appT hk cal x R ra t hargs hacc hstk hdd hal c f' a'
    | .bin lam ty b => r_bin hk ih x R ra t hargs hacc hstk hdd (hd x R ra t hargs hacc hstk hdd hrm hal hpl) hal lam ty b
    | .binT lam ty b c ty' => r_binT hk ih old x R ra t hargs hacc hstk hdd hal lam ty b c ty'
    | .binB lam c ty' b' => r_binB hk cal x R ra t hargs hacc hstk hdd hal lam c ty' b'
    | .binTv lam ty b => r_binTv hk x R ra t hargs hacc hstk hdd hal lam ty b
    | .binBv lam b c ty' => r_binBv hk x R ra t hargs hacc hstk hdd hal lam b c ty'
    | .letE ty v b => r_letE hk ih x R ra t hargs hacc hstk hdd (hd x R ra t hargs hacc hstk hdd hrm hal hpl) hal ty v b
    | .letT ty v b c ty' => r_letT hk ih x R ra t hargs hacc hstk hdd hal ty v b c ty'
    | .letV b c ty' v' => r_letV hk ih old x R ra t hargs hacc hstk hdd hal b c ty' v'
    | .letB c ty' v' b' => r_letB hk cal x R ra t hargs hacc hstk hdd hal c ty' v' b'
    | .proj sn i e => r_proj hk cal ih x R ra t hargs hacc hstk hdd (hd x R ra t hargs hacc hstk hdd hrm hal hpl) hal sn i e
    | .out c r => r_out hk x R ra t hargs hacc hstk hdd hal hpl c r
    | .out3 c r => r_out3 hk x R ra t hargs hacc hstk hdd hal c r

theorem goN_miss_at {V : Tables2} {m dm dd : Nat} (hdm : classRoom m ≤ dm) (calm : CalleesM V m) (oldm : Older V m) (cal : CalleesM V dm) (old : Older V dm)
    (look : Wn.Look.LookRuns) (ih : GoBelow V dm dd) (iq : GoQBelow V dm dd) (sr : B.SilentR V m) (hd : DeepOK V dm dd) {k kb kw : Nat} (hkb : XInfixAt ConLecheX86.F2.Prove.Walk.WnBCode.code_inst_rev_go_b kb)
    (hkw : XInfixAt ConLecheX86.F2.Prove.Walk.WkCode.code_wk_over_b kw) (hk : XInfixAt ConLecheX86.F2.Prove.Walk.WnCode.code_inst_rev_go_n k)
    {x : GoMArgs V} {R : SepProp} {ra : Int64} {t s : MachineData} (hargs : (goMC V dm true dd).args x t.noMem) (hacc : (goMC V dm true dd).acc x t.noMem) (hstk : StackOK dd t) (hdd : dd < 2 ^ 64)
    (hrm : dm ≤ dd ∧ dm ≤ t.regs.rsp.toBitVec.toNat) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hpl : Wn.IsPlace x.pl) (hpre : (cuts V dd x R ra t).pre .miss s)
    (hm : (cuts V dd x R ra t).mem .miss s s.dmem) : Runs (Kraken.Labels.label! "inst_rev_go_n__miss") s (Post V dm dd x R ra t) :=
  runs_below (cuts V dd x R ra t) (N := 30)
    (fun j s hp hlt m hm => goN_regions hdm calm oldm cal old look ih iq sr hd hkb hkw hk x R ra t hargs hacc hstk hdd hrm hal hpl j (by rintro rfl; exact Nat.lt_irrefl _ hlt) s hp m hm)
    (i := .miss) rfl hpre (by show 29 < 30; decide) hm

/-- The walk at one reservation, from the walk at every smaller one. -/
theorem goN_meets_at {V : Tables2} {m dm dd : Nat} (hdm : classRoom m ≤ dm) (calm : CalleesM V m) (oldm : Older V m) (cal : CalleesM V dm) (old : Older V dm)
    (look : Wn.Look.LookRuns) (ih : GoBelow V dm dd) (iq : GoQBelow V dm dd) (sr : B.SilentR V m) (hd : DeepOK V dm dd) {k kb kw : Nat} (hkb : XInfixAt ConLecheX86.F2.Prove.Walk.WnBCode.code_inst_rev_go_b kb)
    (hkw : XInfixAt ConLecheX86.F2.Prove.Walk.WkCode.code_wk_over_b kw) (hk : XInfixAt ConLecheX86.F2.Prove.Walk.WnCode.code_inst_rev_go_n k)
    {kn : Nat} (hkn : XInfixAt ConLecheX86.F2.Prove.Walk.WkCode.code_wk_over_n kn) :
    ConLecheX86.F2.Prove.Walk.Whole.MeetsW (goRC V dm dd) (Back dd) dd (Kraken.Labels.label! "inst_rev_go_n") :=
  goN_of_regions fun x R ra t hargs hacc hstk hdd hrm hal hpl c => by
    by_cases hc : c = .entry
    · subst hc
      have h16 := old.dm16
      exact r_entry hk x R ra t hargs hacc hstk hdd hal
        (over_n look hkn hargs hacc hstk hdd (by have := hrm.1; unfold classRoom at hdm; lia) hpl fun w i hi h1 h2 s' hp hm =>
          Runs.mono (goN_miss_at hdm calm oldm cal old look ih iq sr hd hkb hkw hk (args_far hargs h1 h2 i) hacc hstk hdd hrm hal hi hp hm) fun _ h => post_far h)
    · exact goN_regions hdm calm oldm cal old look ih iq sr hd hkb hkw hk x R ra t hargs hacc hstk hdd hrm hal hpl c hc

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
theorem goRC_meets {V : Tables2} {m dm : Nat} (cal : CalleesM V m) (sq : SilentQ V dm) (sr : B.SilentR V m) (look : Wn.Look.LookRuns) (ask : Wn.Look.LookRunsAt "wk_ask") (hdm : classRoom m ≤ dm) (hlt : dm < 2 ^ 64) {kn kb ko km kp ke kf kd kt : Nat}
    (hkn : XInfixAt WnCode.code_inst_rev_go_n kn) (hkb : XInfixAt WnBCode.code_inst_rev_go_b kb) (hko : XInfixAt WnCode.code_inst_rev_n_old ko)
    (hkm : XInfixAt GoCode.code_inst_rev_go_m km) (hkp : XInfixAt (GoCode.code_inst_rev_go_p ++ GoCode.code_inst_rev_go_e) kp) (hke : XInfixAt WkCode.code_wk_over_n ke) (hkf : XInfixAt WkCode.code_wk_over_b kf)
    (hkd : XInfixAt WkDeepCode.code_inst_rev_go_d kd) (hkt : XInfixAt WkDeepCode.code_wk_point kt) (dd : Nat) :
    ConLecheX86.F2.Prove.Walk.Whole.MeetsW (goRC V dm dd) (Back dd) dd (Kraken.Labels.label! "inst_rev_go_n") :=
  have h : m ≤ dm := by unfold classRoom at hdm; lia
  have cal' := callees_up cal h hlt
  goN_induct (fun _ ih => goN_meets_at hdm cal (older cal cal.dm_ge hko hkm hkp) cal' (older cal' cal'.dm_ge hko hkm hkp) look ih (sq.below ih) sr
    (D.goD_deep cal' (older cal' cal'.dm_ge hko hkm hkp) look ask (by have := cal.dm_ge; unfold classRoom at hdm; lia) ih hkd hkt) hkb hkf hkn hke) dd

end ConLecheX86.F2.Prove.Walk.GoN
