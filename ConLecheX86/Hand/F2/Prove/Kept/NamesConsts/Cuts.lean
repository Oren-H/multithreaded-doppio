import ConLecheX86.Hand.F2.Prove.Kept.NamesConsts.Calls
import ConLecheX86.Hand.F2.Prove.Kept.NamesConsts.Code
import ConLecheX86.Hand.F2.Prove.Kept.ResWalkE.Kids
import ConLecheX86.Hand.Prove.Lpu.C3

open Kraken.X64

open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Hand.Lp (UsedSpec LpInvU DictOK Claim stepU kidsU uAll cat2)
open ConLecheX86.Hand.Prove.Lpu (UArgs UCells RCells tOff tOff8 tWords uidx uslot)
open ConLecheX86.F2.Prove.Kept.Fresh (RArgs rwCells RwRes FreshW NameOK)
open ConLecheX86.F2.Prove.Kept.Fresh.E (Kid)
open ConLecheX86.Prove.Kept.Fresh (Bin nodes_of_viewE viewE_of_decodeE)

namespace ConLecheX86.Hand.F2.Prove.Kept.NamesConsts

/-- The names of a node with two children. -/
def Names2 (x : NArgs) (f a : Handle) : Prop := x.U x.r.h = cat2 (x.U f) (x.U a)

/-- An application, a lambda or an arrow at `h`, with its two children and the words that name them. -/
structure Two (x : NArgs) (f a : Handle) : Prop where
  bin : ∃ v, x.r.st.viewE? x.r.h = some v ∧ Bin v f a
  lf : f < x.r.h
  la : a < x.r.h
  df : (x.r.st.decodeE f).isSome = true
  da : (x.r.st.decodeE a).isSome = true
  uf : x.r.us.getD (x.r.h + 1) 0#32 = BitVec.ofNat 32 f
  ua : x.r.us.getD (x.r.h + 2) 0#32 = BitVec.ofNat 32 a
  names : Names2 x f a

variable [XHost]

/-- What an activation keeps from its entry `t`. -/
structure Stat (x : NArgs) (t : MachineData) : Prop where
  fix : Fix x t.regs.r14.toBitVec t.regs.r15.toBitVec
  good : Good x x.st0
  rbx : t.regs.rbx.toBitVec = x.R
  rdi : t.regs.rdi.toBitVec.toNat = x.r.h
  dec : (x.r.st.decodeE x.r.h).isSome = true
  area : StackArea x.r.lo t.regs.rsp.toBitVec
  ge : x.r.lim.toNat ≤ t.regs.rsp.toBitVec.toNat
  al : t.regs.rsp.toBitVec.toNat % 16 = 8
  lp : x.r.st.hasLP x.r.h = true
  new : x.r.vis.contains x.r.h = false

omit [XHost] in
/-- The registers with nothing pushed. -/
def R0 (t s : MachineData) : Prop := s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ s.regs.rdi = t.regs.rdi

omit [XHost] in
/-- The registers with the node pushed. -/
def R1 (t s : MachineData) : Prop := s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 8#64 ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false

/-- The memory with nothing pushed. -/
def OMem (x : NArgs) (R : SepProp) (ra : Int64) (t : MachineData) (v : NSt) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (NCells t.regs.r15.toBitVec t.regs.r14.toBitVec x v t.regs.rsp.toBitVec ∗ R)

/-- The memory with the node pushed. -/
def PMem (x : NArgs) (R : SepProp) (ra : Int64) (t : MachineData) (v : NSt) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rdi.toBitVec) ∗
    (NCells t.regs.r15.toBitVec t.regs.r14.toBitVec x v (t.regs.rsp.toBitVec - 8#64) ∗ R))

/-- A child that is looked at in place: `rdi` names it. -/
def Look (x : NArgs) (c : Handle) (s : MachineData) : Prop := s.regs.rdi.toBitVec.toNat = c ∧ (x.r.st.decodeE c).isSome = true ∧ c < x.r.h

inductive GCut
  | entry
  | two (f a : Handle)
  | awalk (f a : Handle) | anone (f a : Handle) | ares (f a : Handle) | akept (f a : Handle) (v : NSt)
  | b (f a : Handle) (v : NSt)
  | bwalk (f a : Handle) (v : NSt) | bnone (f a : Handle) (v : NSt) | bres (f a : Handle) (v : NSt) | bkept (f a : Handle) (v w : NSt)
  | put (v : NSt)
  | const (c us : Handle) | sort (u : Handle) | proj (sn i e : Handle) | lett (ty w b : Handle)
  | one (c : Handle)
  | missing (v : NSt)

/-- The first child is done. -/
def DoneA (x : NArgs) (f : Handle) (v : NSt) (m : BitVec 64) : Prop := Kid x.r f x.r.vis = some (true, v.vis) ∧ Good x v ∧ Claim v.D (x.U f) m

/-- The table of the cuts. -/
def gcuts (x : NArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts GCut where
  lab
    | .entry => "names_consts_go" | .two .. => "names_consts_go__two"
    | .awalk .. => "names_consts_go__a_walk" | .anone .. => "names_consts_go__a_none" | .ares .. => "names_consts_go__a_res" | .akept .. => "names_consts_go__a_kept"
    | .b .. => "names_consts_go__b"
    | .bwalk .. => "names_consts_go__b_walk" | .bnone .. => "names_consts_go__b_none" | .bres .. => "names_consts_go__b_res" | .bkept .. => "names_consts_go__b_kept"
    | .put .. => "names_consts_go__put" | .const .. => "names_consts_go__const" | .sort .. => "names_consts_go__sort" | .proj .. => "names_consts_go__proj"
    | .lett .. => "names_consts_go__let" | .one .. => "names_consts_go__one" | .missing .. => "names_consts_go__missing"
  pre
    | .entry => fun s => s.regs = t.regs ∧ s.df = false ∧ (x.r.lim.toNat ≤ t.regs.rsp.toBitVec.toNat → Stat x t) ∧ x.r.lo.toNat ≤ t.regs.rsp.toBitVec.toNat ∧ RdOK t.regs.r14.toBitVec 4096 ∧
        RdOK t.regs.r15.toBitVec (4 * x.r.us.length) ∧ x.r.st.WF2 ∧ ArenaOK2 { x.r.st with res := x.r.vis } x.r.us ∧ (x.r.st.decodeE x.r.h).isSome = true ∧ t.regs.rdi.toBitVec.toNat = x.r.h
    | .two f a => fun s => R0 t s ∧ Stat x t ∧ Two x f a
    | .awalk f a => fun s => R1 t s ∧ Stat x t ∧ Two x f a ∧ Look x f s ∧ s.regs.rcx.toBitVec = uidx s.regs.rdi.toBitVec ∧ x.r.st.hasLP f = true
    | .anone f a => fun s => R1 t s ∧ Stat x t ∧ Two x f a ∧ Look x f s ∧ x.r.st.hasLP f = false
    | .ares f a => fun s => R1 t s ∧ Stat x t ∧ Two x f a ∧ Look x f s ∧ x.r.vis.contains f = false ∧ x.ws.getD (2 * uslot s.regs.rdi.toBitVec) 0#64 = s.regs.rdi.toBitVec
    | .akept f a v => fun s => R1 t s ∧ Stat x t ∧ Two x f a ∧ Kid x.r f x.r.vis = some (true, v.vis) ∧ Good x v ∧
        ∃ c : BitVec 64, c.toNat = f ∧ s.regs.rcx.toBitVec = uidx c ∧ v.ws.getD (2 * uslot c) 0#64 = c
    | .b f a v => fun s => R1 t s ∧ Stat x t ∧ Two x f a ∧ DoneA x f v s.regs.rax.toBitVec
    | .bwalk f a v => fun s => R1 t s ∧ Stat x t ∧ Two x f a ∧ DoneA x f v s.regs.rax.toBitVec ∧ Look x a s ∧ s.regs.rcx.toBitVec = uidx s.regs.rdi.toBitVec ∧ x.r.st.hasLP a = true
    | .bnone f a v => fun s => R1 t s ∧ Stat x t ∧ Two x f a ∧ DoneA x f v s.regs.rax.toBitVec ∧ Look x a s ∧ x.r.st.hasLP a = false
    | .bres f a v => fun s => R1 t s ∧ Stat x t ∧ Two x f a ∧ DoneA x f v s.regs.rax.toBitVec ∧ Look x a s ∧ v.vis.contains a = false ∧
        v.ws.getD (2 * uslot s.regs.rdi.toBitVec) 0#64 = s.regs.rdi.toBitVec
    | .bkept f a v w => fun s => R1 t s ∧ Stat x t ∧ Two x f a ∧ DoneA x f v s.regs.rax.toBitVec ∧ Kid x.r a v.vis = some (true, w.vis) ∧ Good x w ∧ w.D = v.D ∧
        ∃ c : BitVec 64, c.toNat = a ∧ s.regs.rcx.toBitVec = uidx c ∧ w.ws.getD (2 * uslot c) 0#64 = c
    | .put v => fun s => R1 t s ∧ Stat x t ∧ RwRes x.r true (v.vis.insert x.r.h) ∧ Good x v ∧ Claim v.D (x.U x.r.h) s.regs.rax.toBitVec
    | .const c us => fun s => R0 t s ∧ Stat x t ∧ x.r.st.viewE? x.r.h = some (.const c us)
    | .sort u => fun s => R0 t s ∧ Stat x t ∧ x.r.st.viewE? x.r.h = some (.sort u)
    | .proj sn i e => fun s => R0 t s ∧ Stat x t ∧ x.r.st.viewE? x.r.h = some (.proj sn i e)
    | .lett ty w b => fun s => R0 t s ∧ Stat x t ∧ x.r.st.viewE? x.r.h = some (.letE ty w b)
    | .one c => fun s => R1 t s ∧ Stat x t ∧ s.regs.rdi = t.regs.rdi ∧ c < x.r.h ∧ (x.r.st.decodeE c).isSome = true ∧ x.r.h + 6 ≤ x.r.us.length ∧ x.r.us.getD (x.r.h + 3) 0#32 = BitVec.ofNat 32 c ∧
        x.U x.r.h = x.U c ∧ (∀ vis', Kid x.r c x.r.vis = some (true, vis') → RwRes x.r true (vis'.insert x.r.h)) ∧ (∀ vis', Kid x.r c x.r.vis = some (false, vis') → RwRes x.r false vis')
    | .missing v => fun s => Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ RwRes x.r false v.vis ∧ Good x v
  mem
    | .entry | .two .. | .const .. | .sort .. | .proj .. | .lett .. => fun _ => Satisfies (OMem x R ra t x.st0)
    | .awalk .. | .anone .. | .ares .. | .one .. => fun _ => Satisfies (PMem x R ra t x.st0)
    | .akept _ _ v | .b _ _ v | .bwalk _ _ v | .bnone _ _ v | .bres _ _ v | .bkept _ _ _ v | .put v => fun _ => Satisfies (PMem x R ra t v)
    | .missing v => fun _ => Satisfies (OMem x R ra t v)
  meas
    | .entry => fun _ => 9
    | .two .. | .const .. | .sort .. | .proj .. | .lett .. => fun _ => 8
    | .awalk .. | .anone .. | .ares .. => fun _ => 7
    | .akept .. => fun _ => 6
    | .one .. => fun _ => 5
    | .b .. => fun _ => 4
    | .bwalk .. | .bnone .. | .bres .. => fun _ => 3
    | .bkept .. => fun _ => 2
    | .put .. | .missing .. => fun _ => 1

/-! ## Facts of the cuts -/

omit [XHost] in
theorem crGo_two {x : NArgs} {f a : Handle} (h : Two x f a) (hn : x.r.vis.contains x.r.h = false) :
    crGo { x.r.st with res := {} } x.r.V x.r.lN x.r.lS {} x.r.h x.r.vis = seqW (Kid x.r f x.r.vis) fun vis => seqW (Kid x.r a vis) fun vis => some (true, vis.insert x.r.h) := by
  obtain ⟨v, hv, hb⟩ := h.bin
  exact ConLecheX86.Prove.Kept.Fresh.crGo_bin (st := { x.r.st with res := {} }) hn hv hb h.lf h.la

omit [XHost] in
theorem two_yes {x : NArgs} {f a : Handle} (h : Two x f a) (hn : x.r.vis.contains x.r.h = false) {v1 v2 : HSet} (h1 : Kid x.r f x.r.vis = some (true, v1)) (h2 : Kid x.r a v1 = some (true, v2)) :
    RwRes x.r true (v2.insert x.r.h) := by
  unfold RwRes
  rw [crGo_two h hn, h1, ConLecheX86.Prove.Kept.Fresh.seqW_true, h2, ConLecheX86.Prove.Kept.Fresh.seqW_true]

omit [XHost] in
theorem two_no1 {x : NArgs} {f a : Handle} (h : Two x f a) (hn : x.r.vis.contains x.r.h = false) {v1 : HSet} (h1 : Kid x.r f x.r.vis = some (false, v1)) : RwRes x.r false v1 := by
  unfold RwRes
  rw [crGo_two h hn, h1, ConLecheX86.Prove.Kept.Fresh.seqW_false]

omit [XHost] in
theorem two_no2 {x : NArgs} {f a : Handle} (h : Two x f a) (hn : x.r.vis.contains x.r.h = false) {v1 v2 : HSet} (h1 : Kid x.r f x.r.vis = some (true, v1)) (h2 : Kid x.r a v1 = some (false, v2)) :
    RwRes x.r false v2 := by
  unfold RwRes
  rw [crGo_two h hn, h1, ConLecheX86.Prove.Kept.Fresh.seqW_true, h2, ConLecheX86.Prove.Kept.Fresh.seqW_false]

end ConLecheX86.Hand.F2.Prove.Kept.NamesConsts
