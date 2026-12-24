import ConLecheX86.F2.Prove.Walk.LrLcModel
import ConLecheX86.F2.Prove.Walk.LrBase
import ConLecheX86.Hand.Prove.F5c.GxEntry2
import ConLecheX86.Hand.Prove.F5c.ILPXTop2Npok
import ConLecheX86.F2.Prove.F5c.CtFacts
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.F7 (cStackSlack)
open ConLecheX86.Prove.F5c (LvOK u32Of StackCells StackFit)
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc CRecOK)
open ConLecheX86.Hand.Lx (LxOK LxCells LxAcc poolBase poolWs tblWs keyW keyAt slOf lxHit lxImg)

namespace ConLecheX86.F2.Prove.Walk.Lr
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

variable [XHost] {V : Tables2} {p : PinP}

/-- LX's words of a stage. -/
abbrev LSt.lxw (c : LSt V (lvSide p)) : List (BitVec 64) := c.li

/-- The cells of the substitution walk that the level walk does not touch. -/
def restMem (x : LrArgs V (lvSide p)) (S : BitVec 64) (m : GoN.MemN) : SepProp :=
  ((S + 448#64) ↦₆₄ x.top) ∗ (((S + 456#64) ↦₆₄ BitVec.ofNat 64 x.k) ∗
    (ConLecheX86.Prove.Store.pointsToWords32 (x.top - BitVec.ofNat 64 (4 * x.vs.length)) x.vs ∗ (((S + 3840#64) ↦₆₄ m.c48) ∗ Wn.NumCells S m.nst)))

/-- The walk's memory with LX's words in two pieces and the pins one by one. -/
def lcMem (x : LrArgs V (lvSide p)) (B S : BitVec 64) (img : StoreImg2) (vi : V.Img) (m : GoN.MemN) (pb : BitVec 64)
    (tws pws : List (BitVec 64)) : SepProp :=
  StoreCells2 B S img ∗ (V.cells S vi ∗ (((S + 56#64) ↦₆₄ x.lim) ∗
    ((((S + 532#64) ↦₃₂ m.gen) ∗ (((S + 928#64) ↦₆₄ x.wbase) ∗ (x.wbase ↦₆₄* m.ws))) ∗
      ((((S + 3632#64) ↦₆₄ p.lxb) ∗ (p.lxb ↦₆₄* tws)) ∗ ((pb ↦₆₄* pws) ∗
        (((p.pin ↦₆₄ p.w0) ∗ (((p.pin + 8#64) ↦₆₄ (B + BitVec.ofNat 64 (4 * (p.usn + 4)))) ∗
          (((p.pin + 16#64) ↦₆₄ keyW p.usn p.ks.length) ∗ ((p.pin + 24#64) ↦₆₄ BitVec.ofNat 64 p.L)))) ∗
          (EnvCells S p.e ∗ restMem x S m)))))))

omit [XHost] in
theorem pins_eq (B : BitVec 64) : (p.pin ↦₆₄* p.words B) = (p.pin ↦₆₄ p.w0) ∗ (((p.pin + 8#64) ↦₆₄ (B + BitVec.ofNat 64 (4 * (p.usn + 4)))) ∗
    (((p.pin + 16#64) ↦₆₄ keyW p.usn p.ks.length) ∗ ((p.pin + 24#64) ↦₆₄ BitVec.ofNat 64 p.L))) := by
  have e1 : p.pin + 8#64 + 8#64 = p.pin + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : p.pin + 16#64 + 8#64 = p.pin + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  simp only [PinP.words, pointsToWords64_cons, pointsToWords64_nil, sepConj_emp, e1, e2]

theorem lcMem_eq (x : LrArgs V (lvSide p)) (B S : BitVec 64) (c : LSt V (lvSide p)) (hl : c.lxw.length = 4194304) :
    lrCells x B S c = lcMem x B S c.img c.vi c.ws (poolBase p.lxb) (tblWs c.lxw) (poolWs c.lxw) := by
  show StoreCells2 B S c.img ∗ V.cells S c.vi ∗ ((((S + 56#64) ↦₆₄ x.lim) ∗ ((S + 448#64) ↦₆₄ x.top) ∗ ((S + 456#64) ↦₆₄ BitVec.ofNat 64 x.k)) ∗
      ((((S + 532#64) ↦₃₂ c.ws.gen) ∗ ((S + 928#64) ↦₆₄ x.wbase) ∗ (x.wbase ↦₆₄* c.ws.ws) ∗ ((S + 3840#64) ↦₆₄ c.ws.c48)) ∗ Wn.NumCells S c.ws.nst) ∗
      ConLecheX86.Prove.Store.pointsToWords32 (x.top - BitVec.ofNat 64 (4 * x.vs.length)) x.vs) ∗
      ((((S + 3632#64) ↦₆₄ p.lxb) ∗ (p.lxb ↦₆₄* c.lxw)) ∗ ((p.pin ↦₆₄* p.words B) ∗ EnvCells S p.e)) = _
  rw [pins_eq, ConLecheX86.Hand.Lx.lxCells_split _ hl]
  unfold lcMem restMem ConLecheX86.Hand.Lx.TblCells ConLecheX86.Hand.Lx.PoolCells
  ac_rfl

/-! ## The stack -/

/-- What every region is given. -/
structure LcG (dm dd : Nat) (x : LrArgs V (lvSide p)) (t : MachineData) : Prop where
  args : (lcC V (lvSide p) dm dd).args x t.noMem
  acc : (lcC V (lvSide p) dm dd).acc x t.noMem
  stk : StackOK dd t
  dd64 : dd < 2 ^ 64
  al : t.regs.rsp.toBitVec.toNat % 16 = 8
  slack : cStackSlack ≤ 48 + dm

/-- The lowest byte of the stack area the callees are given. -/
def lowB (dm : Nat) (x : LrArgs V (lvSide p)) : BitVec 64 := x.lim - BitVec.ofNat 64 (48 + dm)

/-- The part of the reservation below it. -/
def underB (dm dd : Nat) (x : LrArgs V (lvSide p)) (t : MachineData) : SepProp :=
  memRegion (lowB dm x - BitVec.ofNat 64 (dd - (t.regs.rsp.toBitVec.toNat - (lowB dm x).toNat))) (dd - (t.regs.rsp.toBitVec.toNat - (lowB dm x).toNat))

section
variable {dm dd : Nat} {x : LrArgs V (lvSide p)} {t : MachineData}

theorem LcG.low (G : LcG dm dd x t) : (lowB dm x).toNat = x.lim.toNat - (48 + dm) ∧ (lowB dm x).toNat + cStackSlack ≤ x.lim.toNat ∧
    (lowB dm x).toNat + 96 ≤ t.regs.rsp.toBitVec.toNat ∧ t.regs.rsp.toBitVec.toNat - (lowB dm x).toNat ≤ dd := by
  obtain ⟨-, -, -, -, h1, h2, h3⟩ := G.args
  have h1' : x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat + 720 := h1
  have h3' : t.regs.rsp.toBitVec.toNat + 48 + dm ≤ dd + x.lim.toNat := h3
  have hs := G.slack
  unfold cStackSlack at hs ⊢
  have e : (lowB dm x).toNat = x.lim.toNat - (48 + dm) := by
    have := x.lim.isLt
    unfold lowB; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e]; lia

/-- The reservation: the area the callees are given, and what lies below it. -/
theorem LcG.split (G : LcG dm dd x t) : memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd =
    StackCells (lowB dm x) t.regs.rsp.toBitVec ∗ underB dm dd x t := by
  obtain ⟨-, -, h3, h4⟩ := G.low
  rw [region_top_split (n := t.regs.rsp.toBitVec.toNat - (lowB dm x).toNat) h4 G.dd64]
  have e : t.regs.rsp.toBitVec - BitVec.ofNat 64 (t.regs.rsp.toBitVec.toNat - (lowB dm x).toNat) = lowB dm x := by
    apply BitVec.eq_of_toNat_eq
    have := t.regs.rsp.toBitVec.isLt
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e]; rfl

/-- The area may be written. -/
theorem LcG.area (G : LcG dm dd x t) : StackArea (lowB dm x) t.regs.rsp.toBitVec := by
  obtain ⟨-, -, h3, h4⟩ := G.low
  have hd := G.dd64
  have hal := G.al
  have hr := t.regs.rsp.toBitVec.isLt
  have hl := (lowB dm x).isLt
  refine ⟨by lia, by lia, G.stk.2.within ?_⟩
  have e : (lowB dm x - (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd)).toNat = dd - (t.regs.rsp.toBitVec.toNat - (lowB dm x).toNat) := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e]; lia

end

/-! ## The cuts -/

inductive LcCut | entry | new | gx

/-- The memory at every cut: that of the entry. -/
def lcAt (dm dd : Nat) (x : LrArgs V (lvSide p)) (R : SepProp) (ra : Int64) (t : MachineData) (img : StoreImg2) (vi : V.Img) (m : GoN.MemN)
    (pb : BitVec 64) (tws pws : List (BitVec 64)) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (StackCells (lowB dm x) t.regs.rsp.toBitVec ∗ (underB dm dd x t ∗
    (lcMem x t.regs.r15.toBitVec t.regs.r14.toBitVec img vi m pb tws pws ∗ R)))

/-- The contract's outcome. -/
abbrev PostLc (V : Tables2) (p : PinP) (dm dd : Nat) (x : LrArgs V (lvSide p)) (R : SepProp) (ra : Int64) (t : MachineData) : MachineState → Prop :=
  (lcC V (lvSide p) dm dd).Outcome dd x R ra t

/-- The registers at every cut: those of the entry. -/
def InC (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rbx = t.regs.rbx ∧ s.regs.rbp = t.regs.rbp ∧ s.regs.r12 = t.regs.r12 ∧
    s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false

def lcCuts (dm dd : Nat) (x : LrArgs V (lvSide p)) (R : SepProp) (ra : Int64) (t : MachineData) (pb : BitVec 64) (tws pws : List (BitVec 64)) :
    Cuts LcCut where
  lab | .entry => "inst_lr_lc" | .new => "inst_lr_lc__new" | .gx => "inst_lr_lc__gx"
  pre
    | .entry => fun s => InC t s
    | .new => fun s => InC t s ∧ p.pooled = false
    | .gx => fun s => InC t s ∧ p.pooled = true ∧ s.regs.rdx.toBitVec = keyW p.usn p.ks.length ^^^ s.regs.rdi.toBitVec ∧
        s.regs.rcx.toBitVec = BitVec.ofNat 64 (16 * slOf (keyAt pws p.usn p.ks.length p.pa) s.regs.rdi.toBitVec.toNat) ∧
        lxHit (slOf (keyAt pws p.usn p.ks.length p.pa)) (keyAt pws p.usn p.ks.length p.pa) (lxImg pb tws pws) s.regs.rdi.toBitVec.toNat = none
  mem _ := fun _ => Satisfies (lcAt dm dd x R ra t x.img x.vi x.ws pb tws pws)
  meas | .entry => fun _ => 2 | _ => fun _ => 1

/-! ## The ends -/

/-- **A return of `inst_lr_lc`.** -/
theorem lc_ret {dm dd : Nat} {x : LrArgs V (lvSide p)} {R : SepProp} {ra : Int64} {t st : MachineData} (G : LcG dm dd x t) (c : LSt V (lvSide p))
    {pb : BitVec 64} {tws pws : List (BitVec 64)} (hpb : poolBase p.lxb = pb) (htws : tblWs c.lxw = tws) (hpws : poolWs c.lxw = pws)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false) (hsaved : Kraken.X64.SysV.SavedRegs t st)
    (hrun : lpGo p.ks p.us t.regs.rdi.toBitVec.toNat x.st = some (st.regs.rax.toBitVec.toNat, c.st))
    (hfix : Fix (lpGo p.ks p.us t.regs.rdi.toBitVec.toNat) c.st st.regs.rax.toBitVec.toNat)
    (hdec : (c.st.decodeE st.regs.rax.toBitVec.toNat).isSome) (hok : LOK x t.regs.r15.toBitVec t.regs.r14.toBitVec c)
    (hm : st.dmem ⊨ lcAt dm dd x R ra t c.img c.vi c.ws pb tws pws) : PostLc V p dm dd x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, Kept.intro, trivial⟩
  refine sysv_ret_mem (Nat.le_of_lt G.dd64) (Satisfies.mono ?_ hm)
  have hl : c.lxw.length = 4194304 := (hok.lok.lx : LxOK c.st p.lxb c.lxw).1
  subst hpb htws hpws
  unfold lcAt
  rw [G.split, ← lcMem_eq x _ _ c hl, sepConj_assoc (StackCells _ _)]
  refine sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left ?_)))
  exact Entails.sepExists_right c (SepProp.pure_intro ⟨hrun, hfix, hdec, hok⟩)

/-- A give-up of a callee. -/
theorem lc_exh {dm dd : Nat} {x : LrArgs V (lvSide p)} {R : SepProp} {ra : Int64} {t st : MachineData} {a : Int64}
    (hg : ConLecheX86.Prove.Exit.GiveUp a)
    (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false) (hm : st.dmem ⊨ anyHeap ∗ R) :
    PostLc V p dm dd x R ra t ⟨st, a⟩ :=
  Or.inr ⟨⟨hg, h14, h15, hdf, Kept.intro⟩, hm⟩

/-! ## The facts of the entry -/

/-- LX's words and what the pool's side says of them. -/
theorem w0_zero_iff {ws : List (BitVec 64)} (h : PinOK p ws) (hp : p.pooled = true) : p.w0 ≠ 0#64 := by
  obtain ⟨h1, ⟨-, -, -, hne⟩, -, -⟩ := h hp
  intro h0
  apply hne
  rw [show 4 * (p.pa - 1) + 4 = 4 * p.pa by lia]
  unfold PinP.w0 at h0
  rw [if_pos hp] at h0
  rw [h0]; rfl

/-- The entry's stage. -/
theorem LcG.init {dm dd : Nat} {x : LrArgs V (lvSide p)} {t : MachineData} (G : LcG dm dd x t) :
    LOK x t.regs.r15.toBitVec t.regs.r14.toBitVec (LSt.init x) :=
  LOK.init G.args.1 G.acc.2.1 G.acc.2.2.2.2.2

theorem LcG.side {dm dd : Nat} {x : LrArgs V (lvSide p)} {t : MachineData} (G : LcG dm dd x t) : SideOK p x.st x.img x.li := G.args.1.lok

end ConLecheX86.F2.Prove.Walk.Lr
