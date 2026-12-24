import ConLecheX86.F2.Prove.Walk.LrQsCuts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Walk.Lr.B.S
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

variable {V : Tables2} {Λ : LvSide} [XHost] {dm dd : Nat} {x : LrArgs V Λ} {t : MachineData}

theorem go_room8 (G : Given V Λ dm dd x t) {s : MachineData} {σ : Site} {κ : Kd} {c : LSt V Λ} (hin : InL x t s 8 κ.rb κ.d)
    (hdi : s.regs.rdi.toBitVec.toNat = κ.c) (hc : LOK x t.regs.r15.toBitVec t.regs.r14.toBitVec c) (hD : Done x t c.st κ σ) :
    LRoom dm (dd - 8 - 8) (ownArgs x c κ) (callEntry s 0).noMem := by
  have hk : cls c.img.us κ.c < cls x.img.us t.regs.rdi.toBitVec.toNat := kid_cls (t := t) G.args.1.ok hc.grow G.room.1 G.cls_pos hD
  have h1 := G.r48
  have h2 := G.dd48
  have h3 := G.room
  have h4 := G.dm_ge
  have hrs : (s.regs.rsp.toBitVec - 8#64).toNat = t.regs.rsp.toBitVec.toNat - 8 - 8 := by rw [hin.1]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  show cls c.img.us s.regs.rdi.toBitVec.toNat < 15 ∧ x.lim.toNat + 48 * cls c.img.us s.regs.rdi.toBitVec.toNat ≤ (s.regs.rsp.toBitVec - 8#64).toNat + 720 ∧
    (s.regs.rsp.toBitVec - 8#64).toNat + 48 + dm ≤ dd - 8 - 8 + x.lim.toNat
  unfold LRoom at h3
  rw [hdi, hrs]
  lia

/-- **The room of the child at the call of `inst_rev_go_b`.** -/
theorem rev_room8 (G : Given V Λ dm dd x t) {s : MachineData} {σ : Site} {κ : Kd} {c : LSt V Λ} (hin : InL x t s 8 κ.rb κ.d)
    (hdi : s.regs.rdi.toBitVec.toNat = κ.c) (hc : LOK x t.regs.r15.toBitVec t.regs.r14.toBitVec c) (hD : Done x t c.st κ σ) :
    ClassRoom (dm - 672) (dd - 8 - 8) (s.regs.rsp.toBitVec - 8).toNat c.img.us s.regs.rdi.toBitVec.toNat := by
  have hk : cls c.img.us κ.c < cls x.img.us t.regs.rdi.toBitVec.toNat := kid_cls (t := t) G.args.1.ok hc.grow G.room.1 G.cls_pos hD
  have h1 := G.r48
  have h2 := G.lim_ge
  have h3 := G.room
  have h4 := G.dm_ge
  have hrs : (s.regs.rsp.toBitVec - 8).toNat = t.regs.rsp.toBitVec.toNat - 8 - 8 := by rw [hin.1]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  unfold LRoom at h3
  unfold ClassRoom
  rw [hdi, hrs]
  lia

end ConLecheX86.F2.Prove.Walk.Lr.B.S
