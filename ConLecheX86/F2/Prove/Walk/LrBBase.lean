import ConLecheX86.F2.Prove.Walk.LrKid
import ConLecheX86.F2.Prove.Walk.LrBCuts
import ConLecheX86.F2.Prove.Walk.LrBCall

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Walk.Lr.B
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

variable {V : Tables2} {Λ : LvSide} [XHost]

/-- What every region of the walk is given. -/
structure Given (V : Tables2) (Λ : LvSide) (dm dd : Nat) (x : LrArgs V Λ) (t : MachineData) : Prop where
  args : (lrGoBC V Λ dm dd).args x t.noMem
  acc : (lrGoBC V Λ dm dd).acc x t.noMem
  stk : StackOK dd t
  dd64 : dd < 2 ^ 64
  al : t.regs.rsp.toBitVec.toNat % 16 = 8
  slack : ConLecheX86.Prove.F7.cStackSlack ≤ 48 + dm
  pl : Wn.IsPlace x.pl

/-- The callees of the walk at every reservation. -/
structure CalleesL (V : Tables2) (Λ : LvSide) (dm : Nat) : Prop extends CalleesM V (dm - 672) where
  rev : ∀ dd, Whole.MeetsW (GoN.B.goBC V (dm - 672) dd) (GoN.Back dd) dd (Kraken.Labels.label! "inst_rev_go_b")
  lc : ∀ dd, (lcC V Λ dm dd).Meets dd (Kraken.Labels.label! "inst_lr_lc")

variable {dm dd : Nat} {x : LrArgs V Λ} {t : MachineData}

theorem Given.room (G : Given V Λ dm dd x t) : LRoom dm dd x t := G.args.2.2.2.2.2.2.2.2

theorem Given.cls_pos (G : Given V Λ dm dd x t) : 1 ≤ cls x.img.us t.regs.rdi.toBitVec.toNat := by
  have hd : x.st.decodeE t.regs.rdi.toBitVec.toNat = some x.E := G.args.2.2.1
  have h := (ClassRoom.floor (m := 0) (dd := 48 * cls x.img.us t.regs.rdi.toBitVec.toNat) (r := 48 * cls x.img.us t.regs.rdi.toBitVec.toNat)
    ⟨G.room.1, by lia, by lia⟩ G.args.1.ok hd).1
  lia

theorem Given.dm_ge (G : Given V Λ dm dd x t) : 672 + 48 ≤ dm := by
  have := G.slack; unfold ConLecheX86.Prove.F7.cStackSlack at this; lia

theorem Given.lim_ge (G : Given V Λ dm dd x t) : 48 + dm ≤ x.lim.toNat := G.args.2.2.2.2.2.2.2.1

/-- The limit is at most 14 levels above the stack pointer. -/
theorem Given.low (G : Given V Λ dm dd x t) : x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat + 672 := by
  have h1 := G.cls_pos
  have h2 := G.room.2.1
  lia

theorem Given.dd48 (G : Given V Λ dm dd x t) : 48 + (dm - 672) ≤ dd := by
  have h1 := G.low
  have h2 := G.room.2.2
  have h3 := G.dm_ge
  lia

theorem Given.r48 (G : Given V Λ dm dd x t) : 48 + (dm - 672) ≤ t.regs.rsp.toBitVec.toNat := by
  have h1 := G.low
  have h2 := G.lim_ge
  have h3 := G.dm_ge
  lia

/-- **The child at a place has a smaller class**, in every image grown from the entry's. -/
theorem kid_cls {img' : StoreImg2} {st : Store} {κ : Kd} {σ : Site} (hok : StoreImgOK2 x.st x.img) (hg : Grow2 x.img img')
    (h15 : cls x.img.us (hOf t) < 15) (h1 : 1 ≤ cls x.img.us (hOf t)) (hD : Done x t st κ σ) : cls img'.us κ.c < cls x.img.us (hOf t) := by
  have hr : ClassRoom 0 (48 * cls x.img.us (hOf t)) (48 * cls x.img.us (hOf t)) x.img.us (hOf t) := ⟨h15, by lia, by lia⟩
  have go : ClassRoom 0 (48 * cls x.img.us (hOf t) - 48) (48 * cls x.img.us (hOf t) - 48) img'.us κ.c := by
    cases σ with
    | f => obtain ⟨a, hv, -⟩ := hD; exact hr.app_f hok hg hv (by lia) (by lia)
    | a => obtain ⟨f, f', hv, -⟩ := hD; exact hr.app_a hok hg hv (by lia) (by lia)
    | t => obtain ⟨lam, b, hv, -⟩ := hD; exact hr.bin_t hok hg hv (by lia) (by lia)
    | b => obtain ⟨lam, ty, ty', hv, -⟩ := hD; exact hr.bin_b hok hg hv (by lia) (by lia)
    | u => obtain ⟨v, b, hv, -⟩ := hD; exact hr.let_t hok hg hv (by lia) (by lia)
    | v => obtain ⟨u, b, u', hv, -⟩ := hD; exact hr.let_v hok hg hv (by lia) (by lia)
    | w => obtain ⟨u, v, u', v', st1, hv, -⟩ := hD; exact hr.let_b hok hg hv (by lia) (by lia)
    | x => obtain ⟨sn, i, hv, -⟩ := hD; exact hr.proj_e hok hg hv (by lia) (by lia)
  have := go.2.1
  lia

/-- The stack pointer inside a call at a place. -/
theorem call_rsp {s : MachineData} {σ : Site} {b : BitVec 64} {d : Nat} (hin : InL x t s σ.depth b d) (h48 : 48 ≤ t.regs.rsp.toBitVec.toNat) :
    (s.regs.rsp.toBitVec - 8#64).toNat = t.regs.rsp.toBitVec.toNat - σ.depth - 8 := by
  have hj : σ.depth ≤ 40 := by cases σ <;> decide
  rw [hin.1]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

/-- **The room of the child at the walk's own call.** -/
theorem go_room (G : Given V Λ dm dd x t) {s : MachineData} {σ : Site} {κ : Kd} {c : LSt V Λ} (hin : InL x t s σ.depth κ.rb κ.d)
    (hdi : s.regs.rdi.toBitVec.toNat = κ.c) (hc : LOK x t.regs.r15.toBitVec t.regs.r14.toBitVec c) (hD : Done x t c.st κ σ) :
    LRoom dm (dd - σ.depth - 8) (ownArgs x c κ) (callEntry s 0).noMem := by
  have hk : cls c.img.us κ.c < cls x.img.us t.regs.rdi.toBitVec.toNat := kid_cls (t := t) G.args.1.ok hc.grow G.room.1 G.cls_pos hD
  have hj : σ.depth ≤ 40 := by cases σ <;> decide
  have h1 := G.r48
  have h2 := G.dd48
  have h3 := G.room
  have h4 := G.dm_ge
  have hrs := call_rsp hin (by lia)
  show cls c.img.us s.regs.rdi.toBitVec.toNat < 15 ∧ x.lim.toNat + 48 * cls c.img.us s.regs.rdi.toBitVec.toNat ≤ (s.regs.rsp.toBitVec - 8#64).toNat + 720 ∧
    (s.regs.rsp.toBitVec - 8#64).toNat + 48 + dm ≤ dd - σ.depth - 8 + x.lim.toNat
  unfold LRoom at h3
  rw [hdi, hrs]
  lia

/-- **The room of the child at the call of `inst_rev_go_b`.** -/
theorem rev_room (G : Given V Λ dm dd x t) {s : MachineData} {σ : Site} {κ : Kd} {c : LSt V Λ} (hin : InL x t s σ.depth κ.rb κ.d)
    (hdi : s.regs.rdi.toBitVec.toNat = κ.c) (hc : LOK x t.regs.r15.toBitVec t.regs.r14.toBitVec c) (hD : Done x t c.st κ σ) :
    ClassRoom (dm - 672) (dd - σ.depth - 8) (s.regs.rsp.toBitVec - 8).toNat c.img.us s.regs.rdi.toBitVec.toNat := by
  have hk : cls c.img.us κ.c < cls x.img.us t.regs.rdi.toBitVec.toNat := kid_cls (t := t) G.args.1.ok hc.grow G.room.1 G.cls_pos hD
  have hj : σ.depth ≤ 40 := by cases σ <;> decide
  have h1 := G.r48
  have h2 := G.lim_ge
  have h3 := G.room
  have h4 := G.dm_ge
  have hrs : (s.regs.rsp.toBitVec - 8).toNat = _ := call_rsp hin (by lia)
  unfold LRoom at h3
  unfold ClassRoom
  rw [hdi, hrs]
  lia

end ConLecheX86.F2.Prove.Walk.Lr.B
