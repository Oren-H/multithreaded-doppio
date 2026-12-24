import ConLecheX86.F2.Prove.Walk.WnBEntry
import ConLecheX86.F2.Prove.Walk.WnOver
import ConLecheX86.F2.Prove.Walk.WnBBvar
import ConLecheX86.F2.Prove.Walk.WnBMiss
import ConLecheX86.F2.Prove.Walk.WnBAppFc
import ConLecheX86.F2.Prove.Walk.WnBAppFw
import ConLecheX86.F2.Prove.Walk.WnBAppAv
import ConLecheX86.F2.Prove.Walk.WnBAppA
import ConLecheX86.F2.Prove.Walk.WnBAppT
import ConLecheX86.F2.Prove.Walk.WnBBinTop
import ConLecheX86.F2.Prove.Walk.WnBBinT
import ConLecheX86.F2.Prove.Walk.WnBBinB
import ConLecheX86.F2.Prove.Walk.WnBBinTv
import ConLecheX86.F2.Prove.Walk.WnBBinBv
import ConLecheX86.F2.Prove.Walk.WnBLetE
import ConLecheX86.F2.Prove.Walk.WnBLetT
import ConLecheX86.F2.Prove.Walk.WnBLetV
import ConLecheX86.F2.Prove.Walk.WnBLetB
import ConLecheX86.F2.Prove.Walk.WnBProj
import ConLecheX86.F2.Prove.Walk.WnBOut
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

namespace ConLecheX86.F2.Prove.Walk.GoN.B
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk.GoM

variable [XHost]

theorem goB_regions {V : Tables2} {dm dd : Nat} (cal : CalleesM V dm) (old : Older V dm) (ih : GoBBelow V dm dd) (iq : GoRBelow V dm dd) {k : Nat}
    (hk : XInfixAt ConLecheX86.F2.Prove.Walk.WnBCode.code_inst_rev_go_b k) (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goMC V dm true dd).args x t.noMem) (hacc : (goMC V dm true dd).acc x t.noMem) (hstk : StackOK dd t) (hdd : dd < 2 ^ 64)
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hcr : ClassRoom dm dd t.regs.rsp.toBitVec.toNat x.img.us t.regs.rdi.toBitVec.toNat)
    (hpl : Wn.IsPlace x.pl) (c : Cut V) (hne : c ≠ .entry) :
    (cuts V dd x R ra t).Region (Post V dm dd x R ra t) c :=
  have hfr : 48 + dm ≤ dd ∧ 48 + dm ≤ t.regs.rsp.toBitVec.toNat := hcr.floor hargs.1 hargs.2.2.2.2.2.2.2.2.1
  match c with
    | .entry => absurd rfl hne
    | .bvar => r_bvar hk x R ra t hargs hacc hstk hdd hcr hfr hal
    | .miss => r_miss hk iq x R ra t hargs hacc hstk hdd hcr hfr hal
    | .appFc f a => r_appFc hk ih x R ra t hargs hacc hstk hdd hcr hfr hal f a
    | .appFw f a c f' => r_appFw hk ih x R ra t hargs hacc hstk hdd hcr hfr hal f a c f'
    | .appAv a c f' => r_appAv hk x R ra t hargs hacc hstk hdd hcr hfr hal a c f'
    | .appA c f' a' => r_appA hk cal x R ra t hargs hacc hstk hdd hcr hfr hal hpl c f' a'
    | .appT c f' a' => r_appT hk cal x R ra t hargs hacc hstk hdd hcr hfr hal c f' a'
    | .bin lam ty b => r_bin hk ih x R ra t hargs hacc hstk hdd hcr hfr hal lam ty b
    | .binT lam ty b c ty' => r_binT hk ih old x R ra t hargs hacc hstk hdd hcr hfr hal lam ty b c ty'
    | .binB lam c ty' b' => r_binB hk cal x R ra t hargs hacc hstk hdd hcr hfr hal lam c ty' b'
    | .binTv lam ty b => r_binTv hk x R ra t hargs hacc hstk hdd hcr hfr hal lam ty b
    | .binBv lam b c ty' => r_binBv hk x R ra t hargs hacc hstk hdd hcr hfr hal lam b c ty'
    | .letE ty v b => r_letE hk ih x R ra t hargs hacc hstk hdd hcr hfr hal ty v b
    | .letT ty v b c ty' => r_letT hk ih x R ra t hargs hacc hstk hdd hcr hfr hal ty v b c ty'
    | .letV b c ty' v' => r_letV hk ih old x R ra t hargs hacc hstk hdd hcr hfr hal b c ty' v'
    | .letB c ty' v' b' => r_letB hk cal x R ra t hargs hacc hstk hdd hcr hfr hal c ty' v' b'
    | .proj sn i e => r_proj hk cal ih x R ra t hargs hacc hstk hdd hcr hfr hal sn i e
    | .out c r => r_out hk x R ra t hargs hacc hstk hdd hcr hfr hal hpl c r
    | .out3 c r => r_out3 hk x R ra t hargs hacc hstk hdd hcr hfr hal c r

theorem goB_miss_at {V : Tables2} {dm dd : Nat} (cal : CalleesM V dm) (old : Older V dm) (ih : GoBBelow V dm dd) (iq : GoRBelow V dm dd) {k : Nat}
    (hk : XInfixAt ConLecheX86.F2.Prove.Walk.WnBCode.code_inst_rev_go_b k) {x : GoMArgs V} {R : SepProp} {ra : Int64} {t s : MachineData}
    (hargs : (goMC V dm true dd).args x t.noMem) (hacc : (goMC V dm true dd).acc x t.noMem) (hstk : StackOK dd t) (hdd : dd < 2 ^ 64)
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hcr : ClassRoom dm dd t.regs.rsp.toBitVec.toNat x.img.us t.regs.rdi.toBitVec.toNat)
    (hpl : Wn.IsPlace x.pl) (hpre : (cuts V dd x R ra t).pre .miss s) (hm : (cuts V dd x R ra t).mem .miss s s.dmem) :
    Runs (Kraken.Labels.label! "inst_rev_go_b__miss") s (Post V dm dd x R ra t) :=
  GoN.runs_below (cuts V dd x R ra t) (N := 30)
    (fun j s hp hlt m hm => goB_regions cal old ih iq hk x R ra t hargs hacc hstk hdd hal hcr hpl j (by rintro rfl; exact Nat.lt_irrefl _ hlt) s hp m hm)
    (i := .miss) rfl hpre (by show 29 < 30; decide) hm

theorem goB_meets_at {V : Tables2} {dm dd : Nat} (cal : CalleesM V dm) (old : Older V dm) (look : Wn.Look.LookRuns) (ih : GoBBelow V dm dd) (iq : GoRBelow V dm dd) {k kw : Nat}
    (hk : XInfixAt ConLecheX86.F2.Prove.Walk.WnBCode.code_inst_rev_go_b k) (hkw : XInfixAt ConLecheX86.F2.Prove.Walk.WkCode.code_wk_over_b kw) :
    ConLecheX86.F2.Prove.Walk.Whole.MeetsW (goBC V dm dd) (Back dd) dd (Kraken.Labels.label! "inst_rev_go_b") := by
  refine GoN.meets_ownW (fun _ _ _ => rfl) (fun _ _ _ h => h) (fun _ _ _ h => h) (fun _ _ _ _ => rfl) (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h) ?_
  rcases Nat.lt_or_ge dd (2 ^ 64) with hdd | hdd
  · intro x R ra t hcall hargs hacc hstk
    have hmem := sysv_call_heap (by lia) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    have hpl : Wn.IsPlace x.pl := hargs.2 ▸ Wn.isPlace_slot _
    have hcr : ClassRoom dm dd t.regs.rsp.toBitVec.toNat x.img.us t.regs.rdi.toBitVec.toNat := hargs.1.2
    have hfr : 48 + dm ≤ dd ∧ 48 + dm ≤ t.regs.rsp.toBitVec.toNat := hcr.floor hargs.1.1.1 hargs.1.1.2.2.2.2.2.2.2.2.1
    refine (cuts V dd x R ra t).runs_label (fun c => ?_) .entry rfl
      ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, hargs.2⟩ hmem
    by_cases hc : c = .entry
    · subst hc
      exact r_entry hk x R ra t hargs.1.1 hacc hstk hdd hcr hfr hal
        (GoN.over_b look hkw hargs.1.1 hacc hstk hdd (by lia) hpl fun w i hi h1 h2 s' hp hm =>
          Runs.mono (goB_miss_at cal old ih iq hk (GoN.args_far hargs.1.1 h1 h2 i) hacc hstk hdd hal hcr hi hp hm) fun _ h => GoN.post_far h)
    · exact goB_regions cal old ih iq hk x R ra t hargs.1.1 hacc hstk hdd hal hcr hpl c hc
  · exact ConLecheX86.F2.Prove.Walk.Whole.MeetsW.of_large hdd _

/-- **`inst_rev_go_b` meets its contract at every reservation.** -/
theorem goB_meets {V : Tables2} {dm : Nat} (cal : CalleesM V dm) (old : Older V dm) (sr : SilentR V dm) (look : Wn.Look.LookRuns) {k kw : Nat}
    (hk : XInfixAt ConLecheX86.F2.Prove.Walk.WnBCode.code_inst_rev_go_b k) (hkw : XInfixAt ConLecheX86.F2.Prove.Walk.WkCode.code_wk_over_b kw) (dd : Nat) :
    ConLecheX86.F2.Prove.Walk.Whole.MeetsW (goBC V dm dd) (Back dd) dd (Kraken.Labels.label! "inst_rev_go_b") := by
  induction dd using Nat.strongRecOn with
  | _ dd ih => exact goB_meets_at cal old look (fun dd' hd => ih dd' hd) (sr.below ih) hk hkw

/-- **The walk entered at its miss**: from the state in which `inst_rev_go_n` missed at a node of class below 15 with its room, to `inst_rev_go_n`'s outcome. -/
theorem goB_from_miss {V : Tables2} {dm dd : Nat} (cal : CalleesM V dm) (old : Older V dm) (sr : SilentR V dm) (look : Wn.Look.LookRuns) {k kw : Nat}
    (hk : XInfixAt ConLecheX86.F2.Prove.Walk.WnBCode.code_inst_rev_go_b k) (hkw : XInfixAt ConLecheX86.F2.Prove.Walk.WkCode.code_wk_over_b kw) {x : GoMArgs V} {R : SepProp}
    {ra : Int64} {t s : MachineData} (hargs : (goMC V dm true dd).args x t.noMem) (hacc : (goMC V dm true dd).acc x t.noMem) (hstk : StackOK dd t) (hdd : dd < 2 ^ 64)
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hcr : ClassRoom dm dd t.regs.rsp.toBitVec.toNat x.img.us t.regs.rdi.toBitVec.toNat)
    (hpl : Wn.IsPlace x.pl) (hpre : (cuts V dd x R ra t).pre .miss s) (hm : (cuts V dd x R ra t).mem .miss s s.dmem) :
    Runs (Kraken.Labels.label! "inst_rev_go_b__miss") s (Post V dm dd x R ra t) :=
  goB_miss_at cal old (fun dd' _ => goB_meets cal old sr look hk hkw dd') (sr.below fun dd' _ => goB_meets cal old sr look hk hkw dd') hk hargs hacc hstk hdd hal hcr hpl hpre hm

end ConLecheX86.F2.Prove.Walk.GoN.B
