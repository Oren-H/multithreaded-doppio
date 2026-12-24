import ConLecheX86.F2.Prove.Walk.LrAsm
import ConLecheX86.F2.Prove.Walk.LrBEnds
import ConLecheX86.F2.Prove.Walk.LrBMiss
import ConLecheX86.F2.Prove.Walk.LrBNotapp
import ConLecheX86.F2.Prove.Walk.LrBApp
import ConLecheX86.F2.Prove.Walk.LrBLet
import ConLecheX86.F2.Prove.Walk.LrBProj
import ConLecheX86.F2.Prove.Walk.LrBKnA
import ConLecheX86.F2.Prove.Walk.LrBKnB
import ConLecheX86.F2.Prove.Walk.LrBJoinF
import ConLecheX86.F2.Prove.Walk.LrBJoinT
import ConLecheX86.F2.Prove.Walk.LrBJoinU
import ConLecheX86.F2.Prove.Walk.LrBJoinV
import ConLecheX86.F2.Prove.Walk.LrBMkBin
import ConLecheX86.F2.Prove.Walk.LrBMkLet
import ConLecheX86.F2.Prove.Walk.LrBMkProj
import ConLecheX86.F2.Prove.Walk.LrBNtab

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Walk.Lr.B
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

variable {V : Tables2} {Λ : LvSide} [XHost]

theorem lrGoB_regions {k : Nat} (hk : XInfixAt LrBCode.code_inst_lr_go_b k) {dm dd : Nat} (cal : CalleesL V Λ dm) (ih : LrBelow V Λ dm dd) (iq : LrSBelow V Λ dm dd)
    (x : LrArgs V Λ) (R : SepProp) (ra : Int64) (t : MachineData) (G : Given V Λ dm dd x t) (c : Cut V Λ) (hne : c ≠ .entry) :
    (cuts V Λ dd x R ra t).Region (PostL V Λ dm dd x R ra t) c :=
  match c with
  | .entry => absurd rfl hne
  | .miss => r_miss hk iq x R ra t G
  | .notapp => r_notapp hk ih x R ra t G
  | .proj sn i e w0 w1 => r_proj hk ih x R ra t G sn i e w0 w1
  | .letE u v b w0 w1 => r_let hk ih x R ra t G u v b w0 w1
  | .ntab c f' a' => r_ntab hk cal x R ra t G c f' a'
  | .out c r => r_out hk x R ra t G c r
  | .kl σ κ c => r_kl hk cal x R ra t G σ κ c
  | .kn .f κ c => r_kn_f hk cal x R ra t G κ c (done_depth G)
  | .kn .a κ c => r_kn_a hk cal x R ra t G κ c (done_depth G)
  | .kn .t κ c => r_kn_t hk cal x R ra t G κ c (done_depth G)
  | .kn .b κ c => r_kn_b hk cal x R ra t G κ c (done_depth G)
  | .kn .u κ c => r_kn_u hk cal x R ra t G κ c (done_depth G)
  | .kn .v κ c => r_kn_v hk cal x R ra t G κ c (done_depth G)
  | .kn .w κ c => r_kn_w hk cal x R ra t G κ c (done_depth G)
  | .kn .x κ c => r_kn_x hk cal x R ra t G κ c (done_depth G)
  | .kw .f κ st c r => r_kwf hk ih x R ra t G κ st c r
  | .kw .a κ st c r => r_kwa hk cal x R ra t G κ st c r
  | .kw .t κ st c r => r_kwt hk ih x R ra t G κ st c r
  | .kw .b κ st c r => r_kwb hk cal x R ra t G κ st c r
  | .kw .u κ st c r => r_kwu hk ih x R ra t G κ st c r
  | .kw .v κ st c r => r_kwv hk ih x R ra t G κ st c r
  | .kw .w κ st c r => r_kww hk cal x R ra t G κ st c r
  | .kw .x κ st c r => r_kwx hk cal x R ra t G κ st c r

theorem lrGoB_miss_at {k : Nat} (hk : XInfixAt LrBCode.code_inst_lr_go_b k) {dm dd : Nat} (cal : CalleesL V Λ dm) (ih : LrBelow V Λ dm dd) (iq : LrSBelow V Λ dm dd)
    {x : LrArgs V Λ} {R : SepProp} {ra : Int64} {t s : MachineData} (G : Given V Λ dm dd x t) (hpre : (cuts V Λ dd x R ra t).pre .miss s)
    (hm : (cuts V Λ dd x R ra t).mem .miss s s.dmem) : Runs (Kraken.Labels.label! "inst_lr_go_b__miss") s (PostL V Λ dm dd x R ra t) :=
  GoN.runs_below (cuts V Λ dd x R ra t) (N := 60)
    (fun j s hp hlt m hm => lrGoB_regions hk cal ih iq x R ra t G j (by rintro rfl; exact Nat.lt_irrefl _ hlt) s hp m hm) (i := .miss) rfl hpre (by show 59 < 60; decide) hm

/-- The walk at one reservation, from the walk at every smaller one. -/
theorem lrGoB_meets_at (look : Wn.Look.LookRuns) {ko : Nat} (hko : XInfixAt WkCode.code_wk_over_m ko) {k : Nat} (hk : XInfixAt LrBCode.code_inst_lr_go_b k) {dm dd : Nat} (cal : CalleesL V Λ dm)
    (hsl : ConLecheX86.Prove.F7.cStackSlack ≤ 48 + dm) (ih : LrBelow V Λ dm dd) (iq : LrSBelow V Λ dm dd) :
    Whole.MeetsW (lrGoBC V Λ dm dd) (lrX dd) dd (Kraken.Labels.label! "inst_lr_go_b") := by
  refine Lr.meets_ownW (fun _ _ _ => rfl) (fun _ p _ h => ⟨h.1.at_pl p, h.2⟩) (fun _ _ _ h => h) (fun _ _ _ _ => Lr.lpost_pl) (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h) ?_
  rcases Nat.lt_or_ge dd (2 ^ 64) with hdd | hdd
  · intro x R ra t hcall hargs hacc hstk
    have hmem := sysv_call_heap (by lia) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    have G : Given V Λ dm dd x t := ⟨hargs.1, hacc, hstk, hdd, hal, hsl, hargs.2 ▸ Wn.isPlace_slot _⟩
    refine (cuts V Λ dd x R ra t).runs_label (fun c => ?_) .entry rfl
      ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, rfl, hargs.2⟩ hmem
    by_cases hc : c = .entry
    · subst hc
      exact r_entry hk x R ra t G (Lr.over_m look hko G (by have := G.dd48; lia) fun w i G' s' hp hm => lrGoB_miss_at hk cal ih iq G' hp hm)
    · exact lrGoB_regions hk cal ih iq x R ra t G c hc
  · exact Whole.MeetsW.of_large hdd _

theorem lrGoB_meets (look : Wn.Look.LookRuns) {ko : Nat} (hko : XInfixAt WkCode.code_wk_over_m ko) {k : Nat} (hk : XInfixAt LrBCode.code_inst_lr_go_b k) {dm : Nat} (cal : CalleesL V Λ dm)
    (ss : SilentS V Λ dm) (hsl : ConLecheX86.Prove.F7.cStackSlack ≤ 48 + dm) (dd : Nat) : Whole.MeetsW (lrGoBC V Λ dm dd) (lrX dd) dd (Kraken.Labels.label! "inst_lr_go_b") := by
  induction dd using Nat.strongRecOn with
  | _ dd ih => exact lrGoB_meets_at look hko hk cal hsl ih (ss.below ih)

/-- **The walk entered at its miss**: from the state in which `inst_lr_go` missed at a node of class below 15, to `inst_lr_go`'s outcome. The two facts of the room are
`inst_lr_go`'s own at its entry: the last guard is its caller's, at most 48 bytes higher. -/
theorem lrGoB_from_miss (look : Wn.Look.LookRuns) {ko : Nat} (hko : XInfixAt WkCode.code_wk_over_m ko) {k : Nat} (hk : XInfixAt LrBCode.code_inst_lr_go_b k) {dm dd : Nat} (cal : CalleesL V Λ dm) (ss : SilentS V Λ dm) {x : LrArgs V Λ} {R : SepProp} {ra : Int64}
    {t s : MachineData} (G : Lr.Given V Λ dm dd x t) (hc : cls x.img.us t.regs.rdi.toBitVec.toNat < 15) (hl : x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat + 48)
    (hr : t.regs.rsp.toBitVec.toNat + 48 + dm ≤ dd + x.lim.toNat) (hpre : (Lr.cuts V Λ dd x R ra t).pre .miss s)
    (hm : (Lr.cuts V Λ dd x R ra t).mem .miss s s.dmem) :
    Runs (Kraken.Labels.label! "inst_lr_go_b__miss") s (Lr.PostL V Λ dm dd x R ra t) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := id G.args
  have hr2 : x.lim.toNat + 48 * cls x.img.us t.regs.rdi.toBitVec.toNat ≤ t.regs.rsp.toBitVec.toNat + 720 := by lia
  have G' : Given V Λ dm dd x t := ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, hc, hr2, hr⟩, G.acc, G.stk, G.dd64, G.al, G.slack, G.pl⟩
  exact lrGoB_miss_at hk cal (fun dd' _ => lrGoB_meets look hko hk cal ss G.slack dd') (ss.below fun dd' _ => lrGoB_meets look hko hk cal ss G.slack dd') G' hpre hm

/-- **What `inst_lr_go` asks of its second walk**, at every reservation. -/
theorem missB (look : Wn.Look.LookRuns) {ko : Nat} (hko : XInfixAt WkCode.code_wk_over_m ko) {k : Nat} (hk : XInfixAt LrBCode.code_inst_lr_go_b k) {dm : Nat} (cal : CalleesL V Λ dm) (ss : SilentS V Λ dm) : MissB V Λ dm :=
  fun _ _ _ _ _ G _ hpre hm hc =>
    let ⟨_, _, _, _, _, _, _, _, hl, hr⟩ := G.args
    lrGoB_from_miss look hko hk cal ss G hc hl hr hpre hm

end ConLecheX86.F2.Prove.Walk.Lr.B
