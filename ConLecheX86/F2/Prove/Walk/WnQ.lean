import ConLecheX86.F2.Prove.Walk.WnQEntry
import ConLecheX86.F2.Prove.Walk.WnQAppFc
import ConLecheX86.F2.Prove.Walk.WnQAppFw
import ConLecheX86.F2.Prove.Walk.WnQAppAv
import ConLecheX86.F2.Prove.Walk.WnQAppA
import ConLecheX86.F2.Prove.Walk.WnQAppT
import ConLecheX86.F2.Prove.Walk.WnREntry
import ConLecheX86.F2.Prove.Walk.WnRAppFc
import ConLecheX86.F2.Prove.Walk.WnRAppFw
import ConLecheX86.F2.Prove.Walk.WnRAppAv
import ConLecheX86.F2.Prove.Walk.WnRAppA
import ConLecheX86.F2.Prove.Walk.WnRAppT
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

namespace ConLecheX86.F2.Prove.Walk.GoN
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk.GoM
open ConLecheX86.F2.Prove.Walk.Whole (MeetsW)

variable [XHost]

theorem B.R.goR_meets {V : Tables2} {dm dd : Nat} (cal : CalleesM V dm) (hb : ∀ dd', dd' ≤ dd → MeetsW (B.goBC V dm dd') (Back dd') dd' (Kraken.Labels.label! "inst_rev_go_b")) {k : Nat}
    (hk : XInfixAt ConLecheX86.F2.Prove.Walk.SpineCode.code_inst_rev_go_r k) : MeetsW (B.goBC V dm dd) (Back dd) dd (Kraken.Labels.label! "inst_rev_go_r") := by
  rcases Nat.lt_or_ge dd (2 ^ 64) with hdd | hdd
  · intro x R ra t hcall hargs0 hacc hstk
    have hmem := sysv_call_heap (by lia) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    obtain ⟨hargs, hcr0⟩ := hargs0
    have hcr : ClassRoom dm dd t.regs.rsp.toBitVec.toNat x.img.us t.regs.rdi.toBitVec.toNat := hcr0
    have hfr : 48 + dm ≤ dd ∧ 48 + dm ≤ t.regs.rsp.toBitVec.toNat := hcr.floor hargs.1 hargs.2.2.2.2.2.2.2.2.1
    have ih : B.GoBBelow V dm dd := fun dd' h => hb dd' (Nat.le_of_lt h)
    refine (cuts V dd x R ra t).runs_label (post := Post V dm dd x R ra t) (fun c => ?_) .entry rfl
      ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩ hmem
    match c with
    | .entry =>
      exact r_entry hk ih x R ra t hargs hacc hstk hdd hcr hfr hal fun s hs hm =>
        Q.jmp_same (m := dm) (dm := dm) (A := fun x t => ClassRoom dm dd t.regs.rsp.toBitVec.toNat x.img.us t.regs.rdi.toBitVec.toNat) (hb dd (Nat.le_refl _))
          (fun x t s h ha => by obtain ⟨h1, -, -, -, h2, -⟩ := h; show ClassRoom dm dd s.regs.rsp.toBitVec.toNat x.img.us s.regs.rdi.toBitVec.toNat; rw [h1, h2]; exact ha) hs hargs hcr hacc hstk hdd hal hm
    | .appFc f a => exact r_appFc hk ih x R ra t hargs hacc hstk hdd hcr hfr hal f a
    | .appFw f a c f' => exact r_appFw hk ih x R ra t hargs hacc hstk hdd hcr hfr hal f a c f'
    | .appAv a c f' => exact r_appAv hk x R ra t hargs hacc hstk hdd hcr hfr hal a c f'
    | .appA c f' a' => exact r_appA hk cal x R ra t hargs hacc hstk hdd hcr hfr hal c f' a'
    | .appT c f' a' => exact r_appT hk cal x R ra t hargs hacc hstk hdd hcr hfr hal c f' a'
    | .out c r => exact r_out hk x R ra t hstk hdd hfr.1 c r
  · exact MeetsW.of_large hdd _

theorem Q.goQ_meets {V : Tables2} {m dm dd : Nat} (hdm : classRoom m ≤ dm) (cal : CalleesM V dm)
    (hn : ∀ dd', dd' ≤ dd → MeetsW (goRC V dm dd') (Back dd') dd' (Kraken.Labels.label! "inst_rev_go_n")) (hr : MeetsW (B.goBC V m dd) (Back dd) dd (Kraken.Labels.label! "inst_rev_go_r")) {k : Nat}
    (hk : XInfixAt ConLecheX86.F2.Prove.Walk.SpineCode.code_inst_rev_go_q k) : MeetsW (goRC V dm dd) (Back dd) dd (Kraken.Labels.label! "inst_rev_go_q") := by
  rcases Nat.lt_or_ge dd (2 ^ 64) with hdd | hdd
  · intro x R ra t hcall hargs0 hacc hstk
    have hmem := sysv_call_heap (by lia) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    obtain ⟨hargs, hrm0⟩ := hargs0
    have hrm : dm ≤ dd ∧ dm ≤ t.regs.rsp.toBitVec.toNat := hrm0
    have hmd : m ≤ dm := by unfold classRoom at hdm; lia
    have ih : GoBelow V dm dd := fun dd' h => hn dd' (Nat.le_of_lt h)
    refine (cuts V dd x R ra t).runs_label (post := Post V dm dd x R ra t) (fun c => ?_) .entry rfl
      ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩ hmem
    match c with
    | .entry =>
      exact r_entry hk ih x R ra t hargs hacc hstk hdd hal
        (fun s hs hm => jmp_same (m := dm) (dm := dm) (A := fun _ t => dm ≤ dd ∧ dm ≤ t.regs.rsp.toBitVec.toNat) (hn dd (Nat.le_refl _))
          (fun x t s h ha => by obtain ⟨h1, -, -, -, -, -⟩ := h; show dm ≤ dd ∧ dm ≤ s.regs.rsp.toBitVec.toNat; rw [h1]; exact ha) hs hargs hrm hacc hstk hdd hal hm)
        (fun s hs hm hc => jmp_same (m := m) (dm := dm) (A := fun x t => ClassRoom m dd t.regs.rsp.toBitVec.toNat x.img.us t.regs.rdi.toBitVec.toNat) hr
          (fun x t s h ha => by obtain ⟨h1, -, -, -, h2, -⟩ := h; show ClassRoom m dd s.regs.rsp.toBitVec.toNat x.img.us s.regs.rdi.toBitVec.toNat; rw [h1, h2]; exact ha) hs
          (args_low hmd hargs) (ClassRoom.of_entry hc (Nat.le_trans hdm hrm.1) (Nat.le_trans hdm hrm.2)) hacc hstk hdd hal hm)
    | .appFc f a => exact r_appFc hk ih x R ra t hargs hacc hstk hdd hal f a
    | .appFw f a c f' => exact r_appFw hk ih x R ra t hargs hacc hstk hdd hal f a c f'
    | .appAv a c f' => exact r_appAv hk x R ra t hargs hacc hstk hdd hal a c f'
    | .appA c f' a' => exact r_appA hk cal x R ra t hargs hacc hstk hdd hal c f' a'
    | .appT c f' a' => exact r_appT hk cal x R ra t hargs hacc hstk hdd hal c f' a'
    | .out c r => exact r_out hk x R ra t hargs hstk hdd c r
  · exact MeetsW.of_large hdd _

end ConLecheX86.F2.Prove.Walk.GoN
