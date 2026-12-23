import ConLecheX86.M4b.IotaRead
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.Iota.Contracts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.Env (EnvImg CRecAt CRecOK entOff)
open ConLecheX86.F2.Prove.F11.Leaf (EnvLink)

namespace ConLecheX86.F2.Prove.F11.Iota
open_if_ns ConLecheX86.Prove.F11.Iota
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota

variable (T : TierI)

/-! ## W_IB segments and the group's records -/

/-! ## The environment's image at an argument address -/

/-- What the environment's image says at a CREC address and at a rule's address. -/
structure CrecV where
  /-- the CREC at address `c` decodes to `ci` -/
  crec : T.V.Env → BitVec 64 → CInfoH → Prop
  /-- the rule `i` of the REC CREC `ci` at `c` (list base `rb`) is at address `a` and decodes to `rl` -/
  rule : T.V.Env → BitVec 64 → BitVec 64 → CInfoH → Nat → RecRuleH → Prop
  /-- the overlay entries `j0 .. j0 + |cs| - 1` hold the CRECs of `cs`, in push order -/
  ovl : T.V.Env → Nat → List CInfoH → Prop

/-! ## What the loop reads of the environment's image -/

/-- **The read data stands for the overlay entries `j0 .. j0 + |cs| - 1`** at the image `en` of the state block
`S`: the cells, their access, the bounds, and per entry the CREC at `rb + 8 off`, its kind byte, rule count, rules. -/
def ODOK [XHost] (CV : CrecV T) (S B : BitVec 64) (en : T.V.Env) (j0 : Nat) (cs : List CInfoH) (D : ConLecheX86.Prove.F11.Iota.OD) : Prop :=
  T.V.envCells S B en = ((((S + 1392#64) ↦₆₄ D.rb) ∗ ((S + 1400#64) ↦₆₄ D.ob)) ∗
    ((D.ob ↦₆₄* D.ows) ∗ (D.rb ↦₆₄* D.rws))) ∗ D.Q ∧
  RdOK D.ob (8 * D.ows.length) ∧ RdOK D.rb (8 * D.rws.length) ∧
  D.ob.toNat + 8 * D.ows.length ≤ 2 ^ 64 ∧ D.rb.toNat + 8 * D.rws.length ≤ 2 ^ 64 ∧
  (0 < cs.length → 2 * (j0 + cs.length) ≤ D.ows.length) ∧
  ∀ j (hj : j < cs.length), D.off (j0 + j) + 5 ≤ D.rws.length ∧
    CV.crec en (D.rb + BitVec.ofNat 64 (8 * D.off (j0 + j))) cs[j] ∧
    ((D.rws.getD (D.off (j0 + j)) 0#64).toNat % 256 = 6 ↔ ConLecheX86.Prove.F11.Iota.isRec cs[j]) ∧
    ∀ cvF2 mI rP k rulesF2, cs[j] = .recInfo cvF2 mI rP k rulesF2 →
      (D.rws.getD (D.off (j0 + j) + 4) 0#64).toNat % 2 ^ 32 = rulesF2.length ∧
      ∀ i (hi : i < rulesF2.length),
        CV.rule en (D.rb + BitVec.ofNat 64 (8 * D.off (j0 + j))) D.rb (.recInfo cvF2 mI rP k rulesF2) i rulesF2[i]

def OvlRead [XHost] (CV : CrecV T) : Prop :=
  ∀ S B en j0 cs, (∃ fe st im, T.V.envOK fe st im en) → CV.ovl en j0 cs → T.V.envAcc S B en →
    ∃ D : ConLecheX86.Prove.F11.Iota.OD, ODOK T CV S B en j0 cs D

variable [XHost]

/-- **`CrecV` at the image** (`OvlRead T (crecV T L)` follows from `EnvRep`'s `ovl` and `EnvCells`): a CREC as
`env_find` leaves it; a rule by `RuleSlot`; the overlay entries `j0 ..` by their records. -/
def crecV (L : EnvLink T.V) : CrecV T where
  crec en c ci := ∃ rb, CRecAt (L.img en) ci c rb
  rule en r rb ci i rl := ∃ rla, ConLecheX86.Prove.F11.Iota.RuleSlot (L.img en) r rb ci i rl rla
  ovl en j0 cs := j0 + cs.length ≤ (L.img en).n ∧
    ∀ j (hj : j < cs.length), CRecOK (L.img en).rws (L.img en).rt (entOff (L.img en) (j0 + j)) cs[j]

section Knot

variable (V : ConLecheX86.F2.Prove.F7.KView) [I : IndCtx RState]

def lvlEqC (n : Nat) : Contract (KArgs V ConLecheX86.Prove.F11.Iota.LE) :=
  rmC V ConLecheX86.Prove.F11.Iota.sigLE (fun x _ _ => (lvlEq x.F x.a x.b : AM RState Bool)) n

def HNames : Prop :=
  ∀ fe st hs, V.hOK fe st hs → st.WF2 → hs.length = 4096 ∧ ∀ σ : RState, IndCtx.store σ = st →
    (topNameF2 "optParam" : AM RState Handle) σ = .ok ((hs.getD 61 0#32).toNat, σ) ∧
    (topNameF2 "autoParam" : AM RState Handle) σ = .ok ((hs.getD 62 0#32).toNat, σ) ∧
    (topNameF2 "outParam" : AM RState Handle) σ = .ok ((hs.getD 63 0#32).toNat, σ) ∧
    (topNameF2 "semiOutParam" : AM RState Handle) σ = .ok ((hs.getD 64 0#32).toNat, σ)

/-- **`ib_ann_ident`** at rank `n`: M4b's `annIdent fe n arity` at the instance `I`. -/
def annIdentC (nd n : Nat) : Contract (KArgs V ConLecheX86.Prove.F11.Iota.AI) :=
  rmC V (ConLecheX86.Prove.F11.Iota.sigAI nd) (fun x fe _ => (annIdentF2 fe x.n x.ar : AM RState Bool)) n

/-- **`ib_ann_eq`** at rank `n`: M4b's `annEq fe F s c` at the instance `I`, `c < 3F`. -/
def annEqC (nd n : Nat) : Contract (KArgs V ConLecheX86.Prove.F11.Iota.AE) :=
  rmC V (ConLecheX86.Prove.F11.Iota.sigAE nd) (fun x fe _ => (annEqF2 fe x.F x.s x.c : AM RState Bool)) n

end Knot

/-! ## `ib_list_lvl_eq`, `ib_list_ann_eq` (ib_iota_parts_rel.s) -/

/-! ## `ib_iota_parts_rel` -/

/-- **`ib_iota_parts_rel`**: M4b `iotaPartsRel fe cnP cv rl p' p pd`, `cv` the REC CREC's
constant value; `ib_strip_pis`' list left in the room (dead). -/
def iotaPartsRelC (L : EnvLink T.V) (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.Iota.PR) :=
  ibKW T (ConLecheX86.Prove.F11.Iota.sigPR nd) (fun x fe => @iotaPartsRelF2 RState T.I fe x.cnP x.ci.cv x.rl x.p' x.p x.pd)
    (fun a => ∃ rb i, ConLecheX86.Prove.F11.Iota.RuleSlot (L.img a.x.env) a.a.r rb a.a.ci i a.a.rl a.a.rla)

/-! ## `ib_minors_from`, `ib_pi_tele` -/

/-- **`ib_minors_from`**: M4b `minorsFrom pre mot 0`: the positions at `rax` (= the old top),
`rdx` of them; the room grown by `round8 (4 n)`. -/
def minorsFromC (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.Iota.MF) :=
  ibKW T (ConLecheX86.Prove.F11.Iota.sigMF nd) (fun x _ => @minorsFromF2 RState T.I x.pre x.mot 0) (fun _ => True)

/-- **`ib_pi_tele`**: M4b `piTele coreWalkFuel e`; a leaf, nothing written. -/
def piTeleC : Contract (IArgs T ConLecheX86.Prove.F11.Iota.PT) :=
  ibKW T ConLecheX86.Prove.F11.Iota.sigPT (fun x _ => @piTele RState T.I coreWalkFuel x.e) (fun _ => True)

/-! ## `ib_iota_rec_of` -/

def iotaRecOfC (L : EnvLink T.V) (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.Iota.IR) :=
  ibKW T (ConLecheX86.Prove.F11.Iota.sigIR nd) (fun x _ => @iotaRecOfF2 RState T.I x.ci.cv (ConLecheX86.Prove.F11.Iota.IR.mI x.ci) (ConLecheX86.Prove.F11.Iota.IR.rP x.ci))
    (fun a => (∃ rb, CRecAt (L.img a.x.env) a.a.ci a.a.c rb) ∧ (∃ cvF2 mI rP k rs, a.a.ci = .recInfo cvF2 mI rP k rs) ∧
      0 < a.rt.toNat ∧ LiveE a.σ.store a.a.ci.cv.type)

/-! ## `ib_iota_parts_of`, `ib_iota_parts_at` -/

/-- **`ib_iota_parts_of`**: M4b `iotaPartsOfAt rr rP nIdx i rl`; the room's top is not 0. -/
def iotaPartsOfC (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.Iota.PO) :=
  ibKW T (ConLecheX86.Prove.F11.Iota.sigPO nd) (fun x _ => @iotaPartsOfAtF2 RState T.I x.rr x.rP x.nIdx x.i x.rl) (fun a => 0 < a.rt.toNat)

def iotaPartsAtL (L : EnvLink T.V) (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.Iota.PA) :=
  ibKW T (ConLecheX86.Prove.F11.Iota.sigPA nd)
    (fun x _ => @iotaPartsAtF2 RState T.I x.cij.cv (ConLecheX86.Prove.F11.Iota.PA.cnP x.cij) (ConLecheX86.Prove.F11.Iota.IR.mI x.ci) (ConLecheX86.Prove.F11.Iota.IR.rP x.ci) x.rl)
    (fun a => (CRecAt (L.img a.x.env) a.a.cij a.a.cj a.a.cb ∧ (∃ cvF2 np nf ind, a.a.cij = .ctorInfo cvF2 np nf ind) ∧
      ConLecheX86.Prove.F11.Iota.RuleSlot (L.img a.x.env) a.a.r a.a.rb a.a.ci a.a.i a.a.rl a.a.rla) ∧ ConLecheX86.Prove.F11.Iota.PALive a.σ.store a.a.cij a.a.rl ∧
      0 < a.rt.toNat)

/-! ## `ib_rule_reads`, `ib_block_reads` -/

def ruleReadsC (L : EnvLink T.V) (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.Iota.RR) :=
  ibKW T (ConLecheX86.Prove.F11.Iota.sigRR nd)
    (fun x fe => @ruleReadsF2 RState T.I fe x.ci.cv x.rr (ConLecheX86.Prove.F11.Iota.IR.mI x.ci) (ConLecheX86.Prove.F11.Iota.IR.rP x.ci) x.i x.rl)
    (fun a => (∃ rla, ConLecheX86.Prove.F11.Iota.RuleSlot (L.img a.x.env) a.a.r a.a.rb a.a.ci a.a.i a.a.rl rla) ∧ 0 < a.rt.toNat ∧
      (∀ r0, a.a.rr = some r0 → (∀ q ∈ r0.minors, q < r0.pre.length ∧ q ≤ ConLecheX86.Prove.F11.Iota.IR.rP a.a.ci) ∧
        ∀ d ∈ r0.pre, LiveE a.σ.store d) ∧
      a.a.base.toNat % 8 = 0 ∧ a.a.base.toNat + 8 * a.a.ws.length ≤ 2 ^ 64 ∧
      RbSize T a ∧
      a.a.ws.length ≤ 2 ^ 32 ∧
      (∀ cij c b, a.fe.findV a.σ.store a.a.rl.ctor = some cij →
        CRecAt (L.img a.x.env) cij c b → ConLecheX86.Prove.F11.Iota.PALive a.σ.store cij a.a.rl) ∧
      LiveE a.σ.store a.a.ci.cv.type)

/-- **`ib_block_reads`**: M4b `recsRead fe cs` over the constants on the overlay (a
non-recursor reads trivially: `recReads`' last arm), at the view of the call (`blockReadsAt`'s `feR`); the room's
top is not 0 (`ib_iota_rec_of` answers it). -/
def blockReadsC (CV : CrecV T) (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.Iota.BR) :=
  ibKW T (ConLecheX86.Prove.F11.Iota.sigBR nd) (fun x fe => @recsReadF2 RState T.I fe x.cs)
    (fun a => CV.ovl a.x.env a.a.j0 a.a.cs ∧ 0 < a.rt.toNat ∧
      (∀ c ∈ a.a.cs, ∀ rl ∈ ConLecheX86.Prove.F11.Iota.recRules c, ∃ v, a.σ.store.node? rl.ctor = some (.n v)) ∧
      (∀ c ∈ a.a.cs, LiveE a.σ.store c.cv.type) ∧
      RbSize T a ∧
      ∀ c ∈ a.a.cs, ∀ rl ∈ ConLecheX86.Prove.F11.Iota.recRules c, ∀ cij cc, a.fe.findV a.σ.store rl.ctor = some cij →
        CV.crec a.x.env cc cij → ConLecheX86.Prove.F11.Iota.PALive a.σ.store cij rl)

end ConLecheX86.F2.Prove.F11.Iota
