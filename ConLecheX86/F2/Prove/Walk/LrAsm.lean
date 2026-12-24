import ConLecheX86.F2.Prove.Walk.LrEnds
import ConLecheX86.F2.Prove.Walk.LrMiss
import ConLecheX86.F2.Prove.Walk.LrNotapp
import ConLecheX86.F2.Prove.Walk.LrProj
import ConLecheX86.F2.Prove.Walk.LrLet
import ConLecheX86.F2.Prove.Walk.LrKnA
import ConLecheX86.F2.Prove.Walk.LrKnB
import ConLecheX86.F2.Prove.Walk.LrJoinF
import ConLecheX86.F2.Prove.Walk.LrJoinT
import ConLecheX86.F2.Prove.Walk.LrJoinU
import ConLecheX86.F2.Prove.Walk.LrJoinV
import ConLecheX86.F2.Prove.Walk.LrApp
import ConLecheX86.F2.Prove.Walk.LrMkBin
import ConLecheX86.F2.Prove.Walk.LrMkLet
import ConLecheX86.F2.Prove.Walk.LrMkProj

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Walk.Lr
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

variable {V : Tables2} {Λ : LvSide} [XHost]

/-- The region of the table of applications, at every reservation. -/
def NtabR (V : Tables2) (Λ : LvSide) (dm : Nat) : Prop :=
  ∀ (dd : Nat) (x : LrArgs V Λ) (R : SepProp) (ra : Int64) (t : MachineData), Given V Λ dm dd x t →
    ∀ (c : LSt V Λ) (f' a' : Nat), (cuts V Λ dd x R ra t).Region (PostL V Λ dm dd x R ra t) (.ntab c f' a')

/-- **The walk without a guard takes over at the miss** of a node of height class below 15, at every reservation: what `inst_lr_go_b` gives (`B.lrGoB_from_miss`). -/
def MissB (V : Tables2) (Λ : LvSide) (dm : Nat) : Prop :=
  ∀ (dd : Nat) (x : LrArgs V Λ) (R : SepProp) (ra : Int64) (t : MachineData), Given V Λ dm dd x t →
    ∀ s, (cuts V Λ dd x R ra t).pre .miss s → (cuts V Λ dd x R ra t).mem .miss s s.dmem → cls x.img.us t.regs.rdi.toBitVec.toNat < 15 →
      Runs (Kraken.Labels.label! "inst_lr_go_b__miss") s (PostL V Λ dm dd x R ra t)

/-- The walk at one reservation, from the walk at every smaller one. -/
theorem lrGo_meets_at {k : Nat} (hk : XInfixAt LrCode.code_inst_lr_go k) {dm dd : Nat} (cal : CalleesL V Λ dm)
    (hsl : ConLecheX86.Prove.F7.cStackSlack ≤ 48 + dm) (hnt : NtabR V Λ dm) (hb : MissB V Λ dm) (ih : LrBelow V Λ dm dd) :
    (lrGoC V Λ dm dd).Meets dd (Kraken.Labels.label! "inst_lr_go") := by
  rcases Nat.lt_or_ge dd (2 ^ 64) with hdd | hdd
  · intro x R ra t hcall hargs hacc hstk
    have hmem := sysv_call_heap (by omega) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    have G : Given V Λ dm dd x t := ⟨hargs, hacc, hstk, hdd, hal, hsl⟩
    refine (cuts V Λ dd x R ra t).runs_label (fun c => ?_) .entry rfl
      ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, rfl⟩ hmem
    cases c with
    | entry => exact r_entry hk x R ra t G
    | miss => exact r_miss hk ih x R ra t G (hb dd x R ra t G)
    | notapp => exact r_notapp hk ih x R ra t G
    | proj sn i e w0 w1 => exact r_proj hk ih x R ra t G sn i e w0 w1
    | letE u v b w0 w1 => exact r_let hk ih x R ra t G u v b w0 w1
    | ntab c f' a' => exact hnt dd x R ra t G c f' a'
    | out c r => exact r_out hk x R ra t G c r
    | kl σ κ c => exact r_kl hk cal x R ra t G σ κ c
    | kn σ κ c =>
      cases σ with
      | f => exact r_kn_f hk cal x R ra t G κ c (done_depth G)
      | a => exact r_kn_a hk cal x R ra t G κ c (done_depth G)
      | t => exact r_kn_t hk cal x R ra t G κ c (done_depth G)
      | b => exact r_kn_b hk cal x R ra t G κ c (done_depth G)
      | u => exact r_kn_u hk cal x R ra t G κ c (done_depth G)
      | v => exact r_kn_v hk cal x R ra t G κ c (done_depth G)
      | w => exact r_kn_w hk cal x R ra t G κ c (done_depth G)
      | x => exact r_kn_x hk cal x R ra t G κ c (done_depth G)
    | kw σ κ st c r =>
      cases σ with
      | f => exact r_kwf hk ih x R ra t G κ st c r
      | a => exact r_kwa hk cal x R ra t G κ st c r
      | t => exact r_kwt hk ih x R ra t G κ st c r
      | b => exact r_kwb hk cal x R ra t G κ st c r
      | u => exact r_kwu hk ih x R ra t G κ st c r
      | v => exact r_kwv hk ih x R ra t G κ st c r
      | w => exact r_kww hk cal x R ra t G κ st c r
      | x => exact r_kwx hk cal x R ra t G κ st c r
  · exact Contract.Meets.of_large hdd _

/-- **`inst_lr_go` meets its contract at every reservation.** -/
theorem lrGo_meets {k : Nat} (hk : XInfixAt LrCode.code_inst_lr_go k) {dm : Nat} (cal : CalleesL V Λ dm)
    (hsl : ConLecheX86.Prove.F7.cStackSlack ≤ 48 + dm) (hnt : NtabR V Λ dm) (hb : MissB V Λ dm) (dd : Nat) :
    (lrGoC V Λ dm dd).Meets dd (Kraken.Labels.label! "inst_lr_go") := by
  induction dd using Nat.strongRecOn with
  | _ dd ih => exact lrGo_meets_at hk cal hsl hnt hb ih

end ConLecheX86.F2.Prove.Walk.Lr
