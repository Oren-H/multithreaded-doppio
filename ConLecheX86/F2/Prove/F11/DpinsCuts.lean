import ConLecheX86.Prove.F11.DpinsOpen
import ConLecheX86.F2.Prove.F11.DpinsModel
import ConLecheX86.F2.Prove.F11.DpinsLemmas
import ConLecheX86.Prove.F11.DpinsDigits
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.Code.IbTargetPins
import ConLecheX86.Prove.F9.LpsEq
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.F11.DpinsCallees
import ConLecheX86.F2.Prove.F11.DpinsSpec
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenLemmas
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.DpinsCuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F1.Decl (BlockAt)
open ConLecheX86.Prove.F9 (pointsToWords32RO pointsToWords32RO_nil pointsToWords32RO_cons)

namespace ConLecheX86.F2.Prove.F11.Pins
open_if_ns ConLecheX86.Prove.F11.Pins
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Pins

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F11.Code.IbTargetPins (code)

/-! ## The model's pieces -/

/-! ## The frame -/

variable [XHost]

/-! ## The ghost -/

variable (T : TierI)

/-- The model and room ghost of a cut: the model state, the image, the fuel word, the room's top, the live list. -/
structure G where
  σ : RState
  x : KImg T.V
  φ : Nat
  top : BitVec 64
  L : BitVec 64
  lv : List (BitVec 32)

/-- The ghost at the entry: nothing made, nothing taken. -/
def G.init (a : IArgs T PinsA) : G T := ⟨a.σ, a.x, a.φ, a.rt, a.rt, []⟩

/-- **What every cut after the entry holds** (`r` = the current `rsp`): the frame's registers, the entry's facts,
the views' facts, the ghost's facts. -/
def Com (nd : Nat) (a : IArgs T PinsA) (w : W) (t s : MachineData) (g : G T) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 72#64 ∧ s.regs.rbx.toBitVec = a.a.pa ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
    t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧
    (∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (pinsC T nd).args a s0 ∧ (pinsC T nd).acc a s0) ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ W.ok a.a w ∧ W.acc a.a w ∧
    KRep T.V a.fe g.x g.σ ∧ IGeom T a.x g.x ∧ KAcc T.V a.S a.B g.x ∧ a.σ.store.Ext g.σ.store ∧ g.φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store g.σ.store a.x.img g.x.img ∧
    a.rt.toNat ≤ g.top.toNat ∧ IbRoomOK a.rb g.top a.rl ∧ ListsOK a.rt g.L g.lv g.top

/-- **The memory of a cut** at `rsp = r`. -/
def MemC (a : IArgs T PinsA) (w : W) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T)
    (o24 : Option (BitVec 64)) (o32 : Option (BitVec 32)) (ob : Option (List (BitVec 8))) (r : BitVec 64) :
    SepProp :=
  ConLecheX86.Prove.F11.Pins.FrameM t ra a.rt o24 o32 ob r ∗ ConLecheX86.F2.Prove.F7.KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗
    IbRoom a.S a.rb g.top a.rl ∗ W.cells a.a w ∗ Lists a.rt g.L g.lv g.top ∗
    memRegion a.lo (r.toNat - a.lo.toNat) ∗ R

/-! ## The stages' model facts -/

/-- Checks (1) and (2) passed: the pin of every recursor, no reserved name; the state as at the entry. -/
def St12 (a : IArgs T PinsA) : Prop :=
  blockRecLpsOk a.a.p = true ∧ @blockRecNamesUnreservedF2 RState T.I a.a.p.recs a.σ = .ok (true, a.σ)

/-- The `want` names made: `want` at `σ1`. -/
def St3 (a : IArgs T PinsA) (want : List Handle) (σ1 : RState) : Prop :=
  St12 T a ∧ a.a.p.members.mapM (fun ms => genName T ms.cvT.name "rec") a.σ = .ok (want, σ1)

/-- `n0` made (or read) after `want`: `σ2`. -/
def St4 (a : IArgs T PinsA) (want : List Handle) (σ1 : RState) (n0 : Handle) (σ2 : RState) : Prop :=
  St3 T a want σ1 ∧ ConLecheX86.Prove.F11.Pins.Chk3 a.a.p want ∧
    (match a.a.p.members with | [] => @internNNodeF2 RState T.I .anonymous | ms :: _ => pure ms.cvT.name) σ1 =
      .ok (n0, σ2) ∧ (σ2.store.decodeN n0).isSome

/-- The `wantAux` names made: `σ3` (with everything before). -/
def St5 (a : IArgs T PinsA) (wantAux : List Handle) (σ3 : RState) : Prop :=
  ∃ want σ1 n0 σ2, St4 T a want σ1 n0 σ2 ∧
    (List.range (ConLecheX86.Prove.F11.Pins.auxR a.a.p).length).mapM (fun i => genName T n0 s!"rec_{i + 1}") σ2 = .ok (wantAux, σ3)

/-! ## The cuts -/

/-- The ghost of each cut (loop indices, lists, made names). -/
inductive Cut
  | entry
  /-- check (1) at recursor `i` -/
  | lps (w : W) (i : Nat)
  /-- check (2) at recursor `i` -/
  | res (w : W) (i : Nat)
  /-- `want` after `i` members (`acc` made) -/
  | want (w : W) (g : G T) (i : Nat) (acc : List Handle)
  /-- `|own|` after `c` recursors -/
  | ownn (w : W) (g : G T) (want : List Handle) (c : Nat)
  /-- `want.all` after `j` names -/
  | wantall (w : W) (g : G T) (want : List Handle) (j : Nat)
  /-- `want.all`'s scan for name `j` at recursor `c` -/
  | wantscan (w : W) (g : G T) (want : List Handle) (j c : Nat)
  /-- `got.all` after `c` recursors -/
  | gotall (w : W) (g : G T) (want : List Handle) (c : Nat)
  /-- `got.all`'s scan for recursor `c` at name `q` -/
  | gotscan (w : W) (g : G T) (want : List Handle) (c q : Nat)
  /-- `wantAux` after `i` names (`acc` made; `n0`, `σ2` the start) -/
  | mk (w : W) (g : G T) (want : List Handle) (σ1 : RState) (n0 : Handle) (σ2 : RState) (i : Nat) (acc : List Handle)
  /-- the digits of `i + 1`: quotient `q`, the buffer `buf` written from byte `p` -/
  | dig (w : W) (g : G T) (want : List Handle) (σ1 : RState) (n0 : Handle) (σ2 : RState) (i : Nat)
      (acc : List Handle) (q p : Nat) (buf : List (BitVec 8))
  /-- `wantAux.all` after `j` names -/
  | auxall (w : W) (g : G T) (wantAux : List Handle) (n0 : Handle) (j : Nat)
  /-- its scan for name `j` at recursor `c` -/
  | auxscan (w : W) (g : G T) (wantAux : List Handle) (n0 : Handle) (j c : Nat)
  /-- `gotAux.all` after `c` recursors -/
  | gaall (w : W) (g : G T) (wantAux : List Handle) (n0 : Handle) (c : Nat)
  /-- its scan for recursor `c` at name `q` -/
  | gascan (w : W) (g : G T) (wantAux : List Handle) (n0 : Handle) (c q : Nat)
  /-- the name list for `nameNodup` after `q` names (`L2` the stale list slot) -/
  | nd (w : W) (g : G T) (wantAux : List Handle) (n0 : Handle) (L2 : BitVec 64) (q : Nat)
  /-- the constructor grouping after `j` constructors -/
  | ctor (w : W) (g : G T) (wantAux : List Handle) (n0 : Handle) (L2 : BitVec 64) (j : Nat)

section Facts

variable (nd : Nat) (a : IArgs T PinsA) (t s : MachineData)

/-- The RS entry pointer and the down-counter of the two first loops (`r12`, `ebp`). -/
def RsLoop (i : Nat) : Prop :=
  s.regs.r12.toBitVec = shRecs a.a.hdr + BitVec.ofNat 64 (48 * i) ∧
    s.regs.rbp.toBitVec.toNat = a.a.p.recs.length - i ∧ i ≤ a.a.p.recs.length

/-- The scan pointer over the RS entries (`rsi`) and its down-counter (`ecx`). -/
def RsScan (c : Nat) : Prop :=
  s.regs.rsi.toBitVec = shRecs a.a.hdr + BitVec.ofNat 64 (48 * c) ∧
    s.regs.rcx.toBitVec.toNat = a.a.p.recs.length - c ∧ c ≤ a.a.p.recs.length

end Facts

/-- The facts of the `want` list (made, kept in the live list) and the counts. -/
def WantOK (a : IArgs T PinsA) (g : G T) (want : List Handle) : Prop :=
  St3 T a want g.σ ∧ want.length = a.a.p.k ∧ g.lv.length = a.a.p.k ∧ ConLecheX86.Prove.F11.Pins.ListHolds g.lv want a.a.p.k

/-- The facts of the `wantAux` list (made, kept in the live list) and everything before. -/
def AuxOK (a : IArgs T PinsA) (g : G T) (wantAux : List Handle) (n0 : Handle) : Prop :=
  St5 T a wantAux g.σ ∧ wantAux.length = (ConLecheX86.Prove.F11.Pins.auxR a.a.p).length ∧ g.lv.length = (ConLecheX86.Prove.F11.Pins.auxR a.a.p).length ∧
    ConLecheX86.Prove.F11.Pins.ListHolds g.lv wantAux (ConLecheX86.Prove.F11.Pins.auxR a.a.p).length ∧ n0 < 2 ^ 32 ∧
    ((ConLecheX86.Prove.F11.Pins.ownR a.a.p).length = a.a.p.k ∧ a.a.p.k + (ConLecheX86.Prove.F11.Pins.auxR a.a.p).length = a.a.p.recs.length)

/-- The registers and facts of each cut (`t` the call, `s` the state at the cut). -/
def pre (nd : Nat) (a : IArgs T PinsA) (t : MachineData) : Cut T → MachineData → Prop
  | .entry, s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
      s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (pinsC T nd).args a s ∧ (pinsC T nd).acc a s
  | .lps w i, s => Com T nd a w t s (G.init T a) ∧ RsLoop T a s i ∧
      ∀ j (hj : j < a.a.p.recs.length), j < i → ConLecheX86.Prove.F11.Pins.LpsPin a.a.p a.a.p.recs[j]
  | .res w i, s => Com T nd a w t s (G.init T a) ∧ RsLoop T a s i ∧ blockRecLpsOk a.a.p = true ∧
      ∀ j (hj : j < a.a.p.recs.length), j < i → (resH a.x.hs).contains (a.a.p.recs[j]).cvR.name = false
  | .want w g i acc, s => Com T nd a w t s g ∧ St12 T a ∧
      s.regs.r12.toBitVec = shMembers a.a.hdr + BitVec.ofNat 64 (40 * i) ∧ s.regs.rbp.toBitVec.toNat = i ∧
      i ≤ a.a.p.k ∧ g.lv.length = a.a.p.k ∧
      (a.a.p.members.take i).mapM (fun ms => genName T ms.cvT.name "rec") a.σ = .ok (acc, g.σ) ∧
      ConLecheX86.Prove.F11.Pins.ListHolds g.lv acc i
  | .ownn w g want c, s => Com T nd a w t s g ∧ WantOK T a g want ∧ RsScan T a s c ∧
      s.regs.rdx.toBitVec.toNat = a.a.p.k ∧
      s.regs.rax.toBitVec.toNat = ((a.a.p.recs.take c).filter fun rc => rc.tgt < a.a.p.k).length
  | .wantall w g want j, s => Com T nd a w t s g ∧ WantOK T a g want ∧ (ConLecheX86.Prove.F11.Pins.ownR a.a.p).length = a.a.p.k ∧
      s.regs.rdi.toBitVec = g.L ∧ s.regs.rdx.toBitVec.toNat = a.a.p.k ∧ s.regs.r8.toBitVec.toNat = j ∧
      j ≤ a.a.p.k ∧ ∀ j', j' < j → want.getD j' 0 ∈ (ConLecheX86.Prove.F11.Pins.ownR a.a.p).map (·.cvR.name)
  | .wantscan w g want j c, s => Com T nd a w t s g ∧ WantOK T a g want ∧ (ConLecheX86.Prove.F11.Pins.ownR a.a.p).length = a.a.p.k ∧
      s.regs.rdi.toBitVec = g.L ∧ s.regs.rdx.toBitVec.toNat = a.a.p.k ∧ s.regs.r8.toBitVec.toNat = j ∧
      j < a.a.p.k ∧ (∀ j', j' < j → want.getD j' 0 ∈ (ConLecheX86.Prove.F11.Pins.ownR a.a.p).map (·.cvR.name)) ∧
      s.regs.rax.toBitVec.toNat = want.getD j 0 ∧ RsScan T a s c
  | .gotall w g want c, s => Com T nd a w t s g ∧ WantOK T a g want ∧ (ConLecheX86.Prove.F11.Pins.ownR a.a.p).length = a.a.p.k ∧
      (∀ n ∈ want, n ∈ (ConLecheX86.Prove.F11.Pins.ownR a.a.p).map (·.cvR.name)) ∧
      s.regs.rdi.toBitVec = g.L ∧ s.regs.rdx.toBitVec.toNat = a.a.p.k ∧ RsScan T a s c ∧
      ∀ c' (hc : c' < a.a.p.recs.length), c' < c → (a.a.p.recs[c']).tgt < a.a.p.k →
        (a.a.p.recs[c']).cvR.name ∈ want
  | .gotscan w g want c q, s => Com T nd a w t s g ∧ WantOK T a g want ∧ (ConLecheX86.Prove.F11.Pins.ownR a.a.p).length = a.a.p.k ∧
      (∀ n ∈ want, n ∈ (ConLecheX86.Prove.F11.Pins.ownR a.a.p).map (·.cvR.name)) ∧
      s.regs.rdi.toBitVec = g.L ∧ s.regs.rdx.toBitVec.toNat = a.a.p.k ∧ RsScan T a s c ∧
      (∀ c' (hc : c' < a.a.p.recs.length), c' < c → (a.a.p.recs[c']).tgt < a.a.p.k →
        (a.a.p.recs[c']).cvR.name ∈ want) ∧
      ∃ hc : c < a.a.p.recs.length, (a.a.p.recs[c]).tgt < a.a.p.k ∧
        s.regs.rax.toBitVec.toNat = (a.a.p.recs[c]).cvR.name ∧ s.regs.r8.toBitVec.toNat = q ∧ q ≤ a.a.p.k
  | .mk w g want σ1 n0 σ2 i acc, s => Com T nd a w t s g ∧ St4 T a want σ1 n0 σ2 ∧ n0 < 2 ^ 32 ∧
      (g.σ.store.decodeN n0).isSome ∧
      (ConLecheX86.Prove.F11.Pins.ownR a.a.p).length = a.a.p.k ∧ a.a.p.k + (ConLecheX86.Prove.F11.Pins.auxR a.a.p).length = a.a.p.recs.length ∧
      s.regs.r13.toBitVec.toNat = (ConLecheX86.Prove.F11.Pins.auxR a.a.p).length ∧ s.regs.rbp.toBitVec.toNat = i ∧
      i ≤ (ConLecheX86.Prove.F11.Pins.auxR a.a.p).length ∧ g.lv.length = (ConLecheX86.Prove.F11.Pins.auxR a.a.p).length ∧
      (List.range i).mapM (fun i => genName T n0 s!"rec_{i + 1}") σ2 = .ok (acc, g.σ) ∧ ConLecheX86.Prove.F11.Pins.ListHolds g.lv acc i
  | .dig w g want σ1 n0 σ2 i acc q p buf, s => Com T nd a w t s g ∧ St4 T a want σ1 n0 σ2 ∧ n0 < 2 ^ 32 ∧
      (g.σ.store.decodeN n0).isSome ∧
      (ConLecheX86.Prove.F11.Pins.ownR a.a.p).length = a.a.p.k ∧ a.a.p.k + (ConLecheX86.Prove.F11.Pins.auxR a.a.p).length = a.a.p.recs.length ∧
      s.regs.r13.toBitVec.toNat = (ConLecheX86.Prove.F11.Pins.auxR a.a.p).length ∧ s.regs.rbp.toBitVec.toNat = i ∧
      i < (ConLecheX86.Prove.F11.Pins.auxR a.a.p).length ∧ g.lv.length = (ConLecheX86.Prove.F11.Pins.auxR a.a.p).length ∧
      (List.range i).mapM (fun i => genName T n0 s!"rec_{i + 1}") σ2 = .ok (acc, g.σ) ∧ ConLecheX86.Prove.F11.Pins.ListHolds g.lv acc i ∧
      s.regs.rdi.toBitVec = s.regs.rsp.toBitVec + BitVec.ofNat 64 p ∧ p ≤ 16 ∧ buf.length = 16 ∧
      s.regs.rax.toBitVec.toNat = q ∧ 0 < q ∧ q ≤ i + 1 ∧ s.regs.rcx.toBitVec.toNat = 10 ∧
      decBytes (i + 1) = decBytes q ++ buf.drop p
  | .auxall w g wantAux n0 j, s => Com T nd a w t s g ∧ AuxOK T a g wantAux n0 ∧
      s.regs.rdi.toBitVec = g.L ∧ s.regs.rdx.toBitVec.toNat = a.a.p.k ∧
      s.regs.r13.toBitVec.toNat = (ConLecheX86.Prove.F11.Pins.auxR a.a.p).length ∧ s.regs.r8.toBitVec.toNat = j ∧ j ≤ (ConLecheX86.Prove.F11.Pins.auxR a.a.p).length ∧
      ∀ j', j' < j → wantAux.getD j' 0 ∈ (ConLecheX86.Prove.F11.Pins.auxR a.a.p).map (·.cvR.name)
  | .auxscan w g wantAux n0 j c, s => Com T nd a w t s g ∧ AuxOK T a g wantAux n0 ∧
      s.regs.rdi.toBitVec = g.L ∧ s.regs.rdx.toBitVec.toNat = a.a.p.k ∧
      s.regs.r13.toBitVec.toNat = (ConLecheX86.Prove.F11.Pins.auxR a.a.p).length ∧ s.regs.r8.toBitVec.toNat = j ∧ j < (ConLecheX86.Prove.F11.Pins.auxR a.a.p).length ∧
      (∀ j', j' < j → wantAux.getD j' 0 ∈ (ConLecheX86.Prove.F11.Pins.auxR a.a.p).map (·.cvR.name)) ∧
      s.regs.rax.toBitVec.toNat = wantAux.getD j 0 ∧ RsScan T a s c
  | .gaall w g wantAux n0 c, s => Com T nd a w t s g ∧ AuxOK T a g wantAux n0 ∧
      (∀ n ∈ wantAux, n ∈ (ConLecheX86.Prove.F11.Pins.auxR a.a.p).map (·.cvR.name)) ∧
      s.regs.rdi.toBitVec = g.L ∧ s.regs.rdx.toBitVec.toNat = a.a.p.k ∧
      s.regs.r13.toBitVec.toNat = (ConLecheX86.Prove.F11.Pins.auxR a.a.p).length ∧ RsScan T a s c ∧
      ∀ c' (hc : c' < a.a.p.recs.length), c' < c → ¬ (a.a.p.recs[c']).tgt < a.a.p.k →
        (a.a.p.recs[c']).cvR.name ∈ wantAux
  | .gascan w g wantAux n0 c q, s => Com T nd a w t s g ∧ AuxOK T a g wantAux n0 ∧
      (∀ n ∈ wantAux, n ∈ (ConLecheX86.Prove.F11.Pins.auxR a.a.p).map (·.cvR.name)) ∧
      s.regs.rdi.toBitVec = g.L ∧ s.regs.rdx.toBitVec.toNat = a.a.p.k ∧
      s.regs.r13.toBitVec.toNat = (ConLecheX86.Prove.F11.Pins.auxR a.a.p).length ∧ RsScan T a s c ∧
      (∀ c' (hc : c' < a.a.p.recs.length), c' < c → ¬ (a.a.p.recs[c']).tgt < a.a.p.k →
        (a.a.p.recs[c']).cvR.name ∈ wantAux) ∧
      ∃ hc : c < a.a.p.recs.length, ¬ (a.a.p.recs[c]).tgt < a.a.p.k ∧
        s.regs.rax.toBitVec.toNat = (a.a.p.recs[c]).cvR.name ∧ s.regs.r8.toBitVec.toNat = q ∧
        q ≤ (ConLecheX86.Prove.F11.Pins.auxR a.a.p).length
  | .nd w g wantAux n0 L2 q, s => Com T nd a w t s g ∧ St5 T a wantAux g.σ ∧ ConLecheX86.Prove.F11.Pins.Chk4 a.a.p wantAux ∧ n0 < 2 ^ 32 ∧
      s.regs.rax.toBitVec = g.L ∧ s.regs.rsi.toBitVec = shRecs a.a.hdr + BitVec.ofNat 64 (48 * q) ∧
      s.regs.rcx.toBitVec.toNat = a.a.p.recs.length ∧ s.regs.r8.toBitVec.toNat = q ∧ q ≤ a.a.p.recs.length ∧
      g.lv.length = a.a.p.recs.length ∧ ConLecheX86.Prove.F11.Pins.ListHolds g.lv (a.a.p.recs.map (·.cvR.name)) q
  | .ctor w g wantAux n0 L2 j, s => Com T nd a w t s g ∧ St5 T a wantAux g.σ ∧ ConLecheX86.Prove.F11.Pins.Chk4 a.a.p wantAux ∧
      n0 < 2 ^ 32 ∧ nameNodup (a.a.p.recs.map (·.cvR.name)) = true ∧
      (w.bw.getD w.bo 0#64).toNat % 2 ^ 16 = a.a.p.k ∧
      (w.bw.getD w.bo 0#64).toNat / 2 ^ 16 % 2 ^ 16 = a.a.p.numCtors ∧
      (w.bw.getD w.bo 0#64).toNat / 2 ^ 32 % 2 ^ 16 = a.a.p.recs.length ∧
      s.regs.rdi.toBitVec = shCtors a.a.hdr + BitVec.ofNat 64 (24 * j) ∧
      s.regs.rsi.toBitVec = w.bb + BitVec.ofNat 64 (8 * (w.bo + 1 + 4 * (a.a.p.k + j))) ∧
      s.regs.r10.toBitVec.toNat = 32 ∧ s.regs.rcx.toBitVec.toNat = j ∧
      s.regs.r9.toBitVec.toNat = a.a.p.numCtors ∧ j ≤ a.a.p.numCtors ∧
      ∀ j' (hj : j' < a.a.p.allCtors.length), j' < j →
        (a.a.p.allCtors[j']).1.name = (w.bw.getD (w.bo + 1 + 4 * (a.a.p.k + j') + 1) 0#64).toNat % 2 ^ 32

/-- The memory of each cut. -/
def mem (nd : Nat) (a : IArgs T PinsA) (R : SepProp) (ra : Int64) (t : MachineData) : Cut T → MachineData → DataMem → Prop
  | .entry, s => Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((pinsC T nd).pre a t.noMem ∗ R))
  | .lps w _, s => Satisfies (MemC T a w R ra t (G.init T a) none none none s.regs.rsp.toBitVec)
  | .res w _, s => Satisfies (MemC T a w R ra t (G.init T a) none none none s.regs.rsp.toBitVec)
  | .want w g _ _, s => Satisfies (MemC T a w R ra t g (some g.L) none none s.regs.rsp.toBitVec)
  | .ownn w g _ _, s => Satisfies (MemC T a w R ra t g (some g.L) none none s.regs.rsp.toBitVec)
  | .wantall w g _ _, s => Satisfies (MemC T a w R ra t g (some g.L) none none s.regs.rsp.toBitVec)
  | .wantscan w g _ _ _, s => Satisfies (MemC T a w R ra t g (some g.L) none none s.regs.rsp.toBitVec)
  | .gotall w g _ _, s => Satisfies (MemC T a w R ra t g (some g.L) none none s.regs.rsp.toBitVec)
  | .gotscan w g _ _ _, s => Satisfies (MemC T a w R ra t g (some g.L) none none s.regs.rsp.toBitVec)
  | .mk w g _ _ n0 _ _ _, s =>
      Satisfies (MemC T a w R ra t g (some g.L) (some (BitVec.ofNat 32 n0)) none s.regs.rsp.toBitVec)
  | .dig w g _ _ n0 _ _ _ _ _ buf, s =>
      Satisfies (MemC T a w R ra t g (some g.L) (some (BitVec.ofNat 32 n0)) (some buf) s.regs.rsp.toBitVec)
  | .auxall w g _ n0 _, s =>
      Satisfies (MemC T a w R ra t g (some g.L) (some (BitVec.ofNat 32 n0)) none s.regs.rsp.toBitVec)
  | .auxscan w g _ n0 _ _, s =>
      Satisfies (MemC T a w R ra t g (some g.L) (some (BitVec.ofNat 32 n0)) none s.regs.rsp.toBitVec)
  | .gaall w g _ n0 _, s =>
      Satisfies (MemC T a w R ra t g (some g.L) (some (BitVec.ofNat 32 n0)) none s.regs.rsp.toBitVec)
  | .gascan w g _ n0 _ _, s =>
      Satisfies (MemC T a w R ra t g (some g.L) (some (BitVec.ofNat 32 n0)) none s.regs.rsp.toBitVec)
  | .nd w g _ n0 L2 _, s =>
      Satisfies (MemC T a w R ra t g (some L2) (some (BitVec.ofNat 32 n0)) none s.regs.rsp.toBitVec)
  | .ctor w g _ n0 L2 _, s =>
      Satisfies (MemC T a w R ra t g (some L2) (some (BitVec.ofNat 32 n0)) none s.regs.rsp.toBitVec)

/-- The measure of each cut. -/
def meas (a : IArgs T PinsA) : Cut T → Nat
  | .entry => 2 ^ 90
  | .lps _ i => ConLecheX86.Prove.F11.Pins.stg 16 + (a.a.p.recs.length - i)
  | .res _ i => ConLecheX86.Prove.F11.Pins.stg 15 + (a.a.p.recs.length - i)
  | .want _ _ i _ => ConLecheX86.Prove.F11.Pins.stg 14 + (a.a.p.k - i)
  | .ownn _ _ _ c => ConLecheX86.Prove.F11.Pins.stg 13 + (a.a.p.recs.length - c)
  | .wantall _ _ _ j => ConLecheX86.Prove.F11.Pins.stg 12 + ((a.a.p.k - j) * (a.a.p.recs.length + 2) + a.a.p.recs.length + 1)
  | .wantscan _ _ _ j c => ConLecheX86.Prove.F11.Pins.stg 12 + ((a.a.p.k - j) * (a.a.p.recs.length + 2) + (a.a.p.recs.length - c))
  | .gotall _ _ _ c => ConLecheX86.Prove.F11.Pins.stg 11 + ((a.a.p.recs.length - c) * (a.a.p.k + 2) + a.a.p.k + 1)
  | .gotscan _ _ _ c q => ConLecheX86.Prove.F11.Pins.stg 11 + ((a.a.p.recs.length - c) * (a.a.p.k + 2) + (a.a.p.k - q))
  | .mk _ _ _ _ _ _ i _ => ConLecheX86.Prove.F11.Pins.stg 10 + ((ConLecheX86.Prove.F11.Pins.auxR a.a.p).length - i) * 16 + 15
  | .dig _ _ _ _ _ _ i _ q _ _ => ConLecheX86.Prove.F11.Pins.stg 10 + ((ConLecheX86.Prove.F11.Pins.auxR a.a.p).length - i) * 16 + (decBytes q).length
  | .auxall _ _ _ _ j => ConLecheX86.Prove.F11.Pins.stg 9 + (((ConLecheX86.Prove.F11.Pins.auxR a.a.p).length - j) * (a.a.p.recs.length + 2) + a.a.p.recs.length + 1)
  | .auxscan _ _ _ _ j c =>
      ConLecheX86.Prove.F11.Pins.stg 9 + (((ConLecheX86.Prove.F11.Pins.auxR a.a.p).length - j) * (a.a.p.recs.length + 2) + (a.a.p.recs.length - c))
  | .gaall _ _ _ _ c => ConLecheX86.Prove.F11.Pins.stg 8 + ((a.a.p.recs.length - c) * ((ConLecheX86.Prove.F11.Pins.auxR a.a.p).length + 2) + (ConLecheX86.Prove.F11.Pins.auxR a.a.p).length + 1)
  | .gascan _ _ _ _ c q =>
      ConLecheX86.Prove.F11.Pins.stg 8 + ((a.a.p.recs.length - c) * ((ConLecheX86.Prove.F11.Pins.auxR a.a.p).length + 2) + ((ConLecheX86.Prove.F11.Pins.auxR a.a.p).length - q))
  | .nd _ _ _ _ _ q => ConLecheX86.Prove.F11.Pins.stg 7 + (a.a.p.recs.length - q)
  | .ctor _ _ _ _ _ j => ConLecheX86.Prove.F11.Pins.stg 6 + (a.a.p.numCtors - j)

/-- The labels of the cuts. -/
def lab : Cut T → String
  | .entry => "ib_target_pins"
  | .lps .. => "ib_target_pins__lps"
  | .res .. => "ib_target_pins__res"
  | .want .. => "ib_target_pins__want"
  | .ownn .. => "ib_target_pins__ownn"
  | .wantall .. => "ib_target_pins__wantall"
  | .wantscan .. => "ib_target_pins__wantscan"
  | .gotall .. => "ib_target_pins__gotall"
  | .gotscan .. => "ib_target_pins__gotscan"
  | .mk .. => "ib_target_pins__mk"
  | .dig .. => "ib_target_pins__dig"
  | .auxall .. => "ib_target_pins__auxall"
  | .auxscan .. => "ib_target_pins__auxscan"
  | .gaall .. => "ib_target_pins__gaall"
  | .gascan .. => "ib_target_pins__gascan"
  | .nd .. => "ib_target_pins__nd"
  | .ctor .. => "ib_target_pins__ctor"

/-- **The hypotheses of the regions**: the stack bound of the callees, the view's reserved-name slots, the callees'
contracts. -/
structure Hyps (nd : Nat) : Prop where
  hnd : 16 ≤ nd
  hres : ResSlots T.V
  hlps : ConLecheX86.Prove.F9.LpsEq.lpsEqC.Meets 0 (Kraken.Labels.label! "lps_eq")
  hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc")
  hnn : nameNodupC.Meets 0 (Kraken.Labels.label! "ib_name_nodup")
  his : (internStrK T nd).Meets 0 (Kraken.Labels.label! "st_intern_str")
  hns : (mkNStrK T nd).Meets 0 (Kraken.Labels.label! "st_mk_nstr")
  hna : (mkNAnonK T nd).Meets 0 (Kraken.Labels.label! "st_mk_nanon")

end ConLecheX86.F2.Prove.F11.Pins
