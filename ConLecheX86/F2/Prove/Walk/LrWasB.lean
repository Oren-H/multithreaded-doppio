import ConLecheX86.F2.Prove.Walk.LrWasAsm
import ConLecheX86.F2.Prove.Walk.LrWasNtab
import ConLecheX86.F2.Prove.Walk.LrWasBEnds
import ConLecheX86.F2.Prove.Walk.LrWasBMiss
import ConLecheX86.F2.Prove.Walk.LrWasBNotapp
import ConLecheX86.F2.Prove.Walk.LrWasBApp
import ConLecheX86.F2.Prove.Walk.LrWasBLet
import ConLecheX86.F2.Prove.Walk.LrWasBProj
import ConLecheX86.F2.Prove.Walk.LrWasBKnA
import ConLecheX86.F2.Prove.Walk.LrWasBKnB
import ConLecheX86.F2.Prove.Walk.LrWasBJoinF
import ConLecheX86.F2.Prove.Walk.LrWasBJoinT
import ConLecheX86.F2.Prove.Walk.LrWasBJoinU
import ConLecheX86.F2.Prove.Walk.LrWasBJoinV
import ConLecheX86.F2.Prove.Walk.LrWasBMkBin
import ConLecheX86.F2.Prove.Walk.LrWasBMkLet
import ConLecheX86.F2.Prove.Walk.LrWasBMkProj
import ConLecheX86.F2.Prove.Walk.LrWasBNtab

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Walk.Lr.Was.B
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

variable {V : Tables2} {Λ : LvSide} [XHost]

theorem lrGoB_regions {k : Nat} (hk : XInfixAt LrBWasCode.code_inst_lr_was_b k) {dm dd : Nat} (cal : CalleesL V Λ dm) (ih : LrBelow V Λ dm dd)
    (x : LrArgs V Λ) (R : SepProp) (ra : Int64) (t : MachineData) (G : Given V Λ dm dd x t) (c : Cut V Λ) (hne : c ≠ .entry) :
    (cuts V Λ dd x R ra t).Region (PostL V Λ dm dd x R ra t) c :=
  match c with
  | .entry => absurd rfl hne
  | .miss => r_miss hk ih x R ra t G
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

theorem lrGoB_miss_at {k : Nat} (hk : XInfixAt LrBWasCode.code_inst_lr_was_b k) {dm dd : Nat} (cal : CalleesL V Λ dm) (ih : LrBelow V Λ dm dd)
    {x : LrArgs V Λ} {R : SepProp} {ra : Int64} {t s : MachineData} (G : Given V Λ dm dd x t) (hpre : (cuts V Λ dd x R ra t).pre .miss s)
    (hm : (cuts V Λ dd x R ra t).mem .miss s s.dmem) : Runs (Kraken.Labels.label! "inst_lr_was_b__miss") s (PostL V Λ dm dd x R ra t) :=
  GoN.runs_below (cuts V Λ dd x R ra t) (N := 60)
    (fun j s hp hlt m hm => lrGoB_regions hk cal ih x R ra t G j (by rintro rfl; exact Nat.lt_irrefl _ hlt) s hp m hm) (i := .miss) rfl hpre (by show 59 < 60; decide) hm

/-- The walk at one reservation, from the walk at every smaller one. -/
theorem lrGoB_meets_at {k : Nat} (hk : XInfixAt LrBWasCode.code_inst_lr_was_b k) {dm dd : Nat} (cal : CalleesL V Λ dm)
    (hsl : ConLecheX86.Prove.F7.cStackSlack ≤ 48 + dm) (ih : LrBelow V Λ dm dd) : (lrGoBC V Λ dm dd).Meets dd (Kraken.Labels.label! "inst_lr_was_b") := by
  refine meets_at placeL (fun _ _ _ => rfl) (fun _ p _ h => ⟨h.1.at_pl p, h.2⟩) (fun _ _ _ h => h) (fun _ _ _ _ => Lr.Was.lpost_pl) (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h) (fun _ _ _ => rfl) ?_
  rcases Nat.lt_or_ge dd (2 ^ 64) with hdd | hdd
  · intro x R ra t hcall hargs hacc hstk
    have hmem := sysv_call_heap (by lia) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    have G : Given V Λ dm dd x t := ⟨hargs.1, hacc, hstk, hdd, hal, hsl, hargs.2 ▸ Wn.slotW_lt _⟩
    refine (cuts V Λ dd x R ra t).runs_label (fun c => ?_) .entry rfl
      ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, rfl, hargs.2⟩ hmem
    by_cases hc : c = .entry
    · subst hc
      exact r_entry hk x R ra t G
    · exact lrGoB_regions hk cal ih x R ra t G c hc
  · exact Contract.Meets.of_large hdd _

theorem lrGoB_meets {k : Nat} (hk : XInfixAt LrBWasCode.code_inst_lr_was_b k) {dm : Nat} (cal : CalleesL V Λ dm)
    (hsl : ConLecheX86.Prove.F7.cStackSlack ≤ 48 + dm) (dd : Nat) : (lrGoBC V Λ dm dd).Meets dd (Kraken.Labels.label! "inst_lr_was_b") := by
  induction dd using Nat.strongRecOn with
  | _ dd ih => exact lrGoB_meets_at hk cal hsl ih

theorem missB {k : Nat} (hk : XInfixAt LrBWasCode.code_inst_lr_was_b k) {dm : Nat} (cal : CalleesL V Λ dm) : MissB V Λ dm := by
  intro dd x R ra t G s hpre hm hc
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, hl, hr⟩ := id G.args
  have hr2 : x.lim.toNat + 48 * cls x.img.us t.regs.rdi.toBitVec.toNat ≤ t.regs.rsp.toBitVec.toNat + 720 := by
    have hl' : x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat + 48 := hl
    lia
  have G' : Given V Λ dm dd x t := ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, hc, hr2, hr⟩, G.acc, G.stk, G.dd64, G.al, G.slack, G.pl⟩
  exact lrGoB_miss_at hk cal (fun dd' _ => lrGoB_meets hk cal G.slack dd') G' hpre hm

end ConLecheX86.F2.Prove.Walk.Lr.Was.B

namespace ConLecheX86.F2.Prove.Walk.Lr.Was

variable {V : Tables2} {Λ : LvSide} [XHost]

theorem was_meets {kg kb : Nat} (hkg : XInfixAt LrWasCode.code_inst_lr_was kg) (hkb : XInfixAt LrBWasCode.code_inst_lr_was_b kb) {dm : Nat} (cal : CalleesL V Λ dm) (calB : B.CalleesL V Λ dm)
    (hsl : ConLecheX86.Prove.F7.cStackSlack ≤ 48 + dm) (dd : Nat) : (Lr.lrWC V Λ dm dd).Meets dd (Kraken.Labels.label! "inst_lr_was") :=
  lrW_meets (lrGo_meets hkg cal hsl (ntabR hkg cal) (B.missB hkb calB) dd)

end ConLecheX86.F2.Prove.Walk.Lr.Was
