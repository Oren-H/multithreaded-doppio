import ConLecheX86.F2.Prove.F9.CrSpec
import ConLecheX86.F2.Prove.F9.CrModel
import ConLecheX86.F2.Prove.Walk.WholeCall
import ConLecheX86.Prove.F9.LpFacts
import X86WP.Heap.Store
import ConLecheX86.Prove.Store.WordsAt
import X86WP.Loop.Tactic
import X86WP.Mech.CallRoom
import X86WP.Heap.Extra
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Env

namespace ConLecheX86.F2.Prove.F9.Cr
open_if_ns ConLecheX86.Prove.F9.Cr ConLecheX86.Prove.F9 ConLecheX86.Prove

open ConLecheX86.Prove.F9.Lp (andA)
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells Place IsPlace keyP)

def Compound : NodeE → Prop
  | .letE .. | .fvar .. | .proj .. => True
  | _ => False

def Compound3 : NodeE → Prop
  | .app .. | .lam .. | .forallE .. => True
  | _ => False

/-- The first child the text reads: unit `h + 1` of a 12-byte node, unit `h + 2` (the low half of word 1) of a
`letE`; a `proj`'s structure name (unit `h + 2`). -/
def kid1 : NodeE → Handle
  | .app f _ => f | .lam t _ => t | .forallE t _ => t | .letE t _ _ => t | .proj sn _ _ => sn | _ => 0

/-- The second child the text reads: unit `h + 2` of a 12-byte node (`cr_go__m3`), unit `h + 3` (the high half of
word 1) of the others (`cr_go__second`). -/
def kid2 : NodeE → Handle
  | .app _ a => a | .lam _ b => b | .forallE _ b => b | .letE _ w _ => w | .fvar _ ty => ty | .proj _ _ e => e
  | _ => 0

/-- The child the text reads from unit `h + 6` (the low half of word 3: a `let`'s body). -/
def kid3 : NodeE → Handle
  | .letE _ _ b => b | _ => 0

/-- The answer still to come at `cr_go__second`: a `let`'s value and body, otherwise the second child. -/
def rest2 (ans : Handle → Option Bool) : NodeE → Option Bool
  | .letE _ w b => andA (ans w) (ans b)
  | v => ans (kid2 v)

def AOKf (ans : Handle → Option Bool) (x : GArgs) (nst : NumSt) (f : Nat) : Prop :=
  AOK ans x nst ∧ f ≤ x.f

def packW (off e : BitVec 64) : BitVec 64 := off <<< 31 + e

def nodeW (w : BitVec 64) : BitVec 64 := BitVec.setWidth 64 (BitVec.setWidth 32 w)

theorem wkOff_even (p : Nat) : (ConLecheX86.Hand.Kept.WkTab.wkOff p).toNat % 2 = 0 := by
  unfold ConLecheX86.Hand.Kept.WkTab.wkOff
  split
  · rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; lia
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; lia

theorem off_even (i : Place) : i.off.toNat % 2 = 0 := by
  cases i with
  | own j => show (BitVec.ofNat 64 (2 * j)).toNat % 2 = 0; rw [BitVec.toNat_ofNat]; lia
  | far p => exact wkOff_even p

theorem nodeW_pack (i : Place) {e : BitVec 64} (he : e.toNat < 2 ^ 32) : nodeW (packW i.off e) = e := by
  have h := off_even i
  apply BitVec.eq_of_toNat_eq
  unfold nodeW packW
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  lia

/-- The stack area up to `r` is the return slot below `r` and the area below it. -/
theorem split_ret {lo r : BitVec 64} (hlo : lo.toNat + 8 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 8#64).toNat - lo.toNat) := by
  have hrl := r.isLt
  have hsub : (r - 8#64).toNat = r.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [memRegion_split_below (n := 8) hlo, hsub]

variable [XHost]

/-- The entry's facts, kept at every cut. -/
def Ent (ans : Handle → Option Bool) (x : GArgs) (t : MachineData) : Prop :=
  (crGoX ans).args x t ∧ (crGoX ans).acc x t ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
    x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧ RdOK t.regs.rsp.toBitVec 8

/-- The registers at a cut with nothing pushed (`cr_go__compound`, `cr_go__miss`). -/
def Fr0 (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
    s.regs.rdi = t.regs.rdi

def Fr1 (x : GArgs) (t s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 8#64 ∧ s.regs.rbx = t.regs.rbx ∧ s.regs.r12 = t.regs.r12 ∧
    s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
    (∃ i, IsPlace i ∧ s.regs.rbp.toBitVec = packW i.off t.regs.rdi.toBitVec) ∧ t.regs.rdi.toBitVec.toNat = x.h ∧ s.df = false ∧ Kept t s

def Mem0 (x : GArgs) (R : SepProp) (ra : Int64) (t : MachineData) (nst : NumSt) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
    (CrCells x nst x.f t.regs.rsp.toBitVec ∗ R)

def Mem1 (x : GArgs) (R : SepProp) (ra : Int64) (t : MachineData) (nst : NumSt) (f : Nat) :
    SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    (CrCells x nst f (t.regs.rsp.toBitVec - 8#64) ∗ R)

def Asked (x : GArgs) (s : MachineData) : Prop :=
  s.regs.rdx.toBitVec = keyP x.h 0 x.nst.num ∧ ∃ i, IsPlace i ∧ s.regs.rcx.toBitVec = i.off

/-- The cuts. -/
inductive Cut
  | entry
  /-- the memo probe of a compound node `v` that is not 12 bytes -/
  | compound (v : NodeE)
  | over (v : NodeE)
  | miss (v : NodeE) (nst : NumSt)
  | proj (v : NodeE) (nst : NumSt)
  | second (v : NodeE) (nst : NumSt) (f : Nat)
  /-- the put of a true answer at `v` -/
  | mark (v : NodeE) (nst : NumSt) (f : Nat)
  /-- the memo probe of a 12-byte node `v` -/
  | c3 (v : NodeE)
  | over3 (v : NodeE)
  | m3 (v : NodeE) (nst : NumSt)
  /-- the entry of `cr_go_set` -/
  | set
  | k1 (v : NodeE) (nst : NumSt) (f : Nat)

def cuts (ans : Handle → Option Bool) (x : GArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "cr_go" | .compound _ => "cr_go__compound" | .over _ => "cr_go__over" | .miss .. => "cr_go__miss"
    | .proj .. => "cr_go__proj" | .second .. => "cr_go__second" | .mark .. => "cr_go__mark"
    | .c3 _ => "cr_go__c3" | .over3 _ => "cr_go__over3" | .m3 .. => "cr_go__m3" | .set => "cr_go_set" | .k1 .. => "cr_go__k1"
  pre
    | .entry => fun s => s.regs = t.regs ∧ s.df = false ∧ Kept t s ∧
        (crGoX ans).args x t ∧ (crGoX ans).acc x t ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
        RdOK t.regs.rsp.toBitVec 8
    | .compound v => fun s => Fr0 t s ∧ Ent ans x t ∧ x.st.node? x.h = some (.e v) ∧ Compound v ∧
        ans x.h = stepC x.st x.V (litN x.st x.V x.hs) (litS x.st x.V x.hs) ans v ∧
        s.regs.rax.toBitVec = BitVec.setWidth 64 (x.img.us.getD x.h 0#32)
    | .over v => fun s => Fr0 t s ∧ Ent ans x t ∧ x.st.node? x.h = some (.e v) ∧ Compound v ∧
        ans x.h = stepC x.st x.V (litN x.st x.V x.hs) (litS x.st x.V x.hs) ans v ∧ Asked x s
    | .miss v nst => fun s => Fr0 t s ∧ Ent ans x t ∧ x.st.node? x.h = some (.e v) ∧ Compound v ∧
        ans x.h = stepC x.st x.V (litN x.st x.V x.hs) (litS x.st x.V x.hs) ans v ∧
        s.regs.rax.toBitVec = BitVec.setWidth 64 (x.img.us.getD x.h 0#32) ∧ (∃ i, IsPlace i ∧ s.regs.rcx.toBitVec = i.off) ∧ AOK ans x nst
    | .c3 v => fun s => Fr0 t s ∧ Ent ans x t ∧ x.st.node? x.h = some (.e v) ∧ Compound3 v ∧
        ans x.h = stepC x.st x.V (litN x.st x.V x.hs) (litS x.st x.V x.hs) ans v
    | .over3 v => fun s => Fr0 t s ∧ Ent ans x t ∧ x.st.node? x.h = some (.e v) ∧ Compound3 v ∧
        ans x.h = stepC x.st x.V (litN x.st x.V x.hs) (litS x.st x.V x.hs) ans v ∧ Asked x s
    | .m3 v nst => fun s => Fr0 t s ∧ Ent ans x t ∧ x.st.node? x.h = some (.e v) ∧ Compound3 v ∧
        ans x.h = stepC x.st x.V (litN x.st x.V x.hs) (litS x.st x.V x.hs) ans v ∧ (∃ i, IsPlace i ∧ s.regs.rcx.toBitVec = i.off) ∧ AOK ans x nst
    | .proj v nst => fun s => Fr1 x t s ∧ Ent ans x t ∧ x.st.node? x.h = some (.e v) ∧ Compound v ∧ tagOf (.e v) = 11 ∧
        ans x.h = stepC x.st x.V (litN x.st x.V x.hs) (litS x.st x.V x.hs) ans v ∧ AOK ans x nst
    | .second v nst f => fun s => Fr1 x t s ∧ Ent ans x t ∧ x.st.node? x.h = some (.e v) ∧ Compound v ∧
        ans x.h = rest2 ans v ∧ AOKf ans x nst f
    | .mark v nst f => fun s => Fr1 x t s ∧ Ent ans x t ∧ x.st.node? x.h = some (.e v) ∧
        ans x.h = some true ∧ AOKf ans x nst f
    | .set => fun s => s.regs = t.regs ∧ s.df = false ∧ Kept t s ∧
        (crGoX ans).args x t ∧ NotBase x ∧ (crGoX ans).acc x t ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
        RdOK t.regs.rsp.toBitVec 8
    | .k1 v nst f => fun s => Fr1 x t s ∧ Ent ans x t ∧ x.st.node? x.h = some (.e v) ∧ Compound3 v ∧
        ans x.h = stepC x.st x.V (litN x.st x.V x.hs) (litS x.st x.V x.hs) ans v ∧
        ans (kid1 v) = some true ∧ AOKf ans x nst f
  mem
    | .entry | .set => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((crGoX ans).pre x t.noMem ∗ R))
    | .compound _ | .over _ | .c3 _ | .over3 _ => fun _ => SepProp.Satisfies (Mem0 x R ra t x.nst)
    | .miss _ nst | .m3 _ nst => fun _ => SepProp.Satisfies (Mem0 x R ra t nst)
    | .proj _ nst => fun _ => SepProp.Satisfies (Mem1 x R ra t nst x.f)
    | .second _ nst f | .mark _ nst f | .k1 _ nst f => fun _ => SepProp.Satisfies (Mem1 x R ra t nst f)
  meas
    | .entry => fun _ => 7
    | .compound _ => fun _ => 6
    | .over _ => fun _ => 5
    | .miss .. => fun _ => 4
    | .proj .. => fun _ => 3
    | .second .. => fun _ => 2
    | .mark .. => fun _ => 1
    | .c3 _ => fun _ => 6
    | .over3 _ => fun _ => 5
    | .m3 .. => fun _ => 4
    | .set => fun _ => 7
    | .k1 .. => fun _ => 2

open ConLecheX86.F2.Prove.Walk.Whole (OutcomeW MeetsW)

def WholeC (ans : Handle → Option Bool) (x : GArgs) (rsp : BitVec 64) : SepProp :=
  StoreCells2 x.B x.S x.img ∗ EnvCells x.S x.e ∗ LitCell x.S x.lr ∗ (ConLecheX86.Prove.Store.pointsToWords32 (x.S + 8192#64) x.hs) ∗ ((x.S + 56#64) ↦₆₄ x.lim) ∗
    (∃∗ f : Nat, ⌜f ≤ x.f⌝ ∗ FuelCell x.S f) ∗ (∃∗ c : NumSt, ⌜AOK ans x c⌝ ∗ NumCells x.S c) ∗ memRegion x.lo (rsp.toNat - x.lo.toNat)

theorem wholeC_open (ans : Handle → Option Bool) (x : GArgs) (r : BitVec 64) :
    WholeC ans x r ⊢ ∃∗ y : NumSt × Nat, ⌜AOK ans x y.1 ∧ y.2 ≤ x.f⌝ ∗ CrCells x y.1 y.2 r := by
  unfold WholeC
  rintro _ ⟨a1, r1, d1, rfl, b1, a2, r2, d2, rfl, b2, a3, r3, d3, rfl, b3, a4, r4, d4, rfl, b4, a5, r5, d5, rfl, b5, a6, r6, d6, rfl, b6, a7, r7, d7, rfl, b7, b8⟩
  obtain ⟨f, b6⟩ := b6
  obtain ⟨c, b7⟩ := b7
  dsimp only at b6 b7
  rw [pure_sepConj] at b6 b7
  refine ⟨(c, f), ?_⟩
  dsimp only
  rw [pure_sepConj]
  refine ⟨⟨b7.1, b6.1⟩, ?_⟩
  have e : CrCells x c f r = StoreCells2 x.B x.S x.img ∗ (EnvCells x.S x.e ∗ (LitCell x.S x.lr ∗ ((ConLecheX86.Prove.Store.pointsToWords32 (x.S + 8192#64) x.hs) ∗ (((x.S + 56#64) ↦₆₄ x.lim) ∗
      (FuelCell x.S f ∗ (NumCells x.S c ∗ memRegion x.lo (r.toNat - x.lo.toNat))))))) := by
    unfold CrCells
    generalize NumCells x.S c = N
    ac_rfl
  rw [e]
  exact ⟨a1, _, d1, rfl, b1, a2, _, d2, rfl, b2, a3, _, d3, rfl, b3, a4, _, d4, rfl, b4, a5, _, d5, rfl, b5, a6, _, d6, rfl, b6.2, a7, _, d7, rfl, b7.2, b8⟩

def FullC (ans : Handle → Option Bool) (x : GArgs) (R : SepProp) (ra : Int64) (t : MachineData) (st : MachineState) : Prop :=
  st.pc = Kraken.Labels.label! "wk_own_full" ∧ st.data.regs.r14 = t.regs.r14 ∧ st.data.regs.r15 = t.regs.r15 ∧ st.data.df = false ∧ Kept t st.data ∧
    (st.data.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (WholeC ans x t.regs.rsp.toBitVec ∗ R))

abbrev OutC (ans : Handle → Option Bool) (x : GArgs) (R : SepProp) (ra : Int64) (t : MachineData) (st : MachineState) : Prop := OutcomeW (crGoX ans) (FullC ans) 0 x R ra t st

end ConLecheX86.F2.Prove.F9.Cr
