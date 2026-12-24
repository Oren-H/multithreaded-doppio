import ConLecheX86.F2.Prove.F9.Sg.GatesCode

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.F9.Arms
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9.Decl (giveUpAt_of)
open ConLecheX86.Prove.F1.Decl (DeclRd DeclCells DeclImg)
open ConLecheX86.Model.StrGate
open ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPin (CoreLaws)

namespace ConLecheX86.F2.Prove.F9.Sg.OfList

noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.F2.Prove.F9.PinsC ConLecheX86.F2.Prove.F9.PinsC.C16

inductive Cut (S G : Type) | entry | char (g : G) | run (σ : S) (g : G) (q : Task) (fd : GateFld) (ls : LitFl)

variable [XHost] {A : ArmsIR}

def Fr (ra : Int64) (t : MachineData) (T : SepProp) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ T ∗ memRegion (t.regs.rsp.toBitVec - 80#64) 8 ∗
    memRegion (t.regs.rsp.toBitVec - 72#64) 64 ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec)

/-- The registers that every cut keeps. -/
structure Kept0 (t s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 104#64
  df : s.df = false
  rbp : s.regs.rbp = t.regs.rbp
  r12 : s.regs.r12 = t.regs.r12
  r13 : s.regs.r13 = t.regs.r13
  r14 : s.regs.r14 = t.regs.r14
  r15 : s.regs.r15 = t.regs.r15

/-- **The model's run is the loop's**, from the state `σ` with the task `k`. -/
structure Rest (x : AArgsR A RecK) (cv : CValH) (v : Handle) (hh : ReducibilityHint) (σ : DS A.C) (g : A.G) (q : Task)
    (fd : GateFld) (ls : LitFl) : Prop where
  f : q.f = 9 ∨ q.f = 10
  ok : TaskOK A σ q
  fldOK : FldOK q fd
  flOK : FlOK (stOR A σ) (A.fv σ g) ls
  core : σ = { x.σ with core := σ.core }
  grows : A.Grows x.σ x.g σ g
  lo : A.LoOK g x.lo
  run : ofListGateHF2 A.C x.σ.pins x.σ.pst x.σ.inl (fvxR A x) (.defnInfo cv v hh) cv.name x.σ.core =
    gateLoopHF2 A.C (A.fv σ g) ls q.s q.Q q.u fd σ.inl 0 σ.pst σ.pins σ.core

def cuts (x : AArgsR A RecK) (cv : CValH) (v : Handle) (hh : ReducibilityHint) (env : Env) (R : SepProp) (ra : Int64)
    (t : MachineData) : Cuts (Cut (DS A.C) A.G) where
  lab
    | .entry => "of_list_gate"
    | .char .. => "of_list_gate__char"
    | .run .. => "of_list_gate__run"
  pre
    | .entry => fun s => s = t ∧ s.df = false
    | .char g => fun s => Kept0 t s ∧ s.regs.rbx.toBitVec = x.d.db + BitVec.ofNat 64 (32 * x.a.k) ∧
        A.Grows x.σ x.g x.σ g ∧ A.LoOK g x.lo ∧ CharOK env ∧ cv.lps = [] ∧
        (stOR A x.σ).decodeN cv.name = some charOfNatName
    | .run σ g q fd ls => fun s => Kept0 t s ∧ s.regs.rax.toBitVec = BitVec.ofNat 64 q.f ∧
        Rest x cv v hh σ g q fd ls
  mem
    | .entry => fun s => Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((ofListGateA A).pre x t.noMem ∗ R))
    | .char g => fun _ => Satisfies (ACellsR A x.S x.B x.d x.σ g ∗
        memRegion x.lo ((t.regs.rsp.toBitVec - 104#64).toNat - x.lo.toNat) ∗
        (Fr ra t (((t.regs.rsp.toBitVec - 104#64) ↦₃₂ BitVec.ofNat 32 cv.name) ∗
          ((t.regs.rsp.toBitVec - 100#64) ↦₃₂ BitVec.ofNat 32 v) ∗ memRegion (t.regs.rsp.toBitVec - 96#64) 4 ∗
          memRegion (t.regs.rsp.toBitVec - 92#64) 4 ∗ memRegion (t.regs.rsp.toBitVec - 88#64) 8) ∗ R))
    | .run σ g q _ _ => fun _ => Satisfies (ACellsR A x.S x.B x.d σ g ∗
        memRegion x.lo ((t.regs.rsp.toBitVec - 104#64).toNat - x.lo.toNat) ∗
        (Fr ra t (TaskW t.regs.rsp.toBitVec (BitVec.ofNat 32 (sbC q.s)) (BitVec.ofNat 32 (sbV q.s))
          (BitVec.ofNat 32 (q.u.getD 0)) (BitVec.ofNat 32 q.Q.length) (slotAddr x.S q.i0)) ∗ R))
  meas
    | .entry => fun _ => 2
    | .char .. => fun _ => 1
    | .run .. => fun _ => 0

omit [XHost] in
/-- The frame's addresses from the `rsp` of a cut. -/
theorem fr_addr {r sp : BitVec 64} (h : sp = r - 104#64) :
    r - 104#64 = sp ∧ r - 100#64 = sp + 4#64 ∧ r - 96#64 = sp + 8#64 ∧ r - 92#64 = sp + 12#64 ∧ r - 88#64 = sp + 16#64 ∧
      r - 80#64 = sp + 24#64 ∧ r - 72#64 = sp + 32#64 ∧ r - 8#64 = sp + 96#64 ∧ r = sp + 104#64 := by
  subst h
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

omit [XHost] in
theorem rec_addr {db rdi : BitVec 64} {k : Nat} (hdi : rdi = BitVec.ofNat 64 k) (hk : k < 2 ^ 32) :
    db + BitVec.setWidth 64 (BitVec.setWidth 32 rdi) <<< 5 = db + BitVec.ofNat 64 (32 * k) := by
  rw [hdi]; congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.reducePow]
  lia

omit [XHost] in
/-- The op block's offset as the text computes it. -/
theorem off_mul {r : BitVec 64} {f : Nat} (hr : r = BitVec.ofNat 64 f) (hf : f = 9 ∨ f = 10) :
    r * 128#64 + 128#64 = BitVec.ofNat 64 (128 + 128 * f) := by
  subst hr
  rcases hf with rfl | rfl
  · decide
  · decide

section Regions

variable {k : Nat} (hk : XInfixAt code k) (hLp : ∀ S, (loopA A S).Meets 0 (Kraken.Labels.label! "sg_loop"))
  (x : AArgsR A RecK) (cv : CValH) (v : Handle) (hh : ReducibilityHint) (hrec : x.a.r = .defnDecl cv v hh) (env : Env)
  (R : SepProp) (ra : Int64) (t : MachineData) (hargs : (ofListGateA A).args x t.noMem)
  (hacc : (ofListGateA A).acc x t.noMem) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8)

include hk hLp hrec hargs hacc hal in
/-- From `of_list_gate__run`: the loop, then the return. -/
theorem r_run (σ : DS A.C) (g : A.G) (q : Task) (fd : GateFld) (ls : LitFl) :
    (cuts x cv v hh env R ra t).Region ((ofListGateA A).Outcome 0 x R ra t) (.run σ g q fd ls) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hbp, h12, h13, h14, h15⟩, hax, hR⟩ := hpre
  obtain ⟨h14t, h15t, -, -, hneed⟩ := hargs
  obtain ⟨hA, hsa⟩ := hacc
  change StackArea x.lo t.regs.rsp.toBitVec at hsa
  change t.regs.r14.toBitVec = x.S at h14t
  change t.regs.r15.toBitVec = x.B at h15t
  change x.lo.toNat + 2048 ≤ t.regs.rsp.toBitVec.toNat at hneed
  have hst : GStk x.lo t 104 (t.regs.rsp.toBitVec - 104#64) := g_stk rfl hal (by decide) hsa (by lia)
  have hrd := hst.rd
  have hwr := hst.wr
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := fr_addr hsp
  have hrd' := hrd
  have hwr' := hwr
  rw [a1] at hrd' hwr'
  have hX := loopX_eq t.regs.rsp.toBitVec x.S q fd ls
  obtain ⟨W, hW⟩ : ∃ W, W = TaskW t.regs.rsp.toBitVec (BitVec.ofNat 32 (sbC q.s)) (BitVec.ofNat 32 (sbV q.s))
      (BitVec.ofNat 32 (q.u.getD 0)) (BitVec.ofNat 32 q.Q.length) (slotAddr x.S q.i0) := ⟨_, rfl⟩
  rw [← hW] at hX ⊢
  unfold Fr
  rw [a6, a7, a8]
  xrun hk
  rw [off_mul hax hR.f, ← a6, ← a7, ← a8]
  refine g_loop (hLp x.S) X86WP.tgt_label ⟨t.regs.rsp.toBitVec - 104#64, q, fd, ls⟩
    ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec))
    (by rw [hX]; xent) hst hsp hdf h14 h15 h14t h15t hsp hR.ok hR.fldOK hR.flOK hR.lo
    (hwr.within (by rw [BitVec.sub_self]; decide)) (by lia) hA ?_
  intro s2 σ2 g2 hm2 hg2
  have c9 : (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) = ((s.regs.rsp.toBitVec + 104#64) ↦₆₄ ra.toBitVec) := by rw [← a9]
  rw [hX, a8, c9]
  xrun hk
  xend
  refine amC_retR A (v := ()) (σ' := σ2) (g' := g2) ?_ rfl ⟨rfl, hbp, h12, h13, h14, h15⟩ ⟨rfl, rfl, rfl, rfl⟩ ?_ trivial
    (A.grows_trans hR.grows hg2) ?_
  · show s.regs.rsp.toBitVec + 112#64 = _
    rw [a9]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · show ofListM A x = _
    unfold ofListM
    rw [hrec]
    exact pinC_of hR.core hR.run hm2
  · rw [frame_split x.lo t.regs.rsp.toBitVec (by lia)]
    rw [← a8, ← c9, hW] at hm
    unfold TaskW at hm
    xsep hm

end Regions

end

end ConLecheX86.F2.Prove.F9.Sg.OfList
