import ConLecheX86.Hand.Prove.F1.PgTmplEntryB
import ConLecheX86.Hand.Prove.F1.PgTmplInB
import ConLecheX86.Hand.Prove.F1.PgTmplInStrB
import ConLecheX86.Hand.Prove.F1.PgTmplIeB
import ConLecheX86.Hand.Prove.F1.PgTmplConstB
import ConLecheX86.Hand.Prove.F1.PgTmplThmB
import ConLecheX86.Hand.Prove.F1.PgTmplDefB
import ConLecheX86.F2.Prove.F1.PgViewCB

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines ConLecheX86.F2.Prove.F1.PsView ConLecheX86.F2.Prove.F1.PgView
open ConLeche
open ConLeche.Frontend hiding Field Field.of Field.check appFields axiomFields binderFields closeLine constFields cvFields decodeApp decodeAxiom decodeConst decodeDef decodeForall decodeIndCtor decodeIndRec decodeIndType decodeInductive decodeLam decodeLet decodeLine decodeLineMember decodeLineMembers decodeList decodeNumName decodeObject decodeOpaque decodeProj decodeQuot decodeRule decodeStrName decodeThm defFields indCtorFields indFields indRecFields indTypeFields letFields lineRecord_eq_some_iff numNameFields opaqueFields projFields quotFields ruleFields strNameFields thmFields

open ConLecheX86.Prove.F1.PgLine hiding W qw K pm FRegs FMem LInv R12 LAll PayPre OBase OVal LDone Cut cuts

namespace ConLecheX86.F2.Prove.F1.PgLineC16BTmpl
open ConLecheX86.F2.Prove.F10.FrMainC16.TwinB (BaseKeep LKeepCB LKeepCB.refl LKeepCB.trans LKeepCB.transC LKeepCB.toC lineFcB lineFcB_ro lineFcB_cells lineFcB_ok lineFcB_acc lineFcB_keep)
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PgLineC16
open ConLecheX86.Prove.F1.PgView (LImg)

variable {V : Tables2} {cap : Nat} {pre : Array DeclH} [XHost]

/-- The six templates' regions, whenever `ps_nat`, `ps_str`, `pi_bool` and `pi_natlist` meet their contracts. -/
theorem tmpl_all {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F1.PgTmplCode.code k) (room : Room) (dc : Nat)
    (hnat : PsNat.psNatC.Meets dc (Kraken.Labels.label! "ps_nat"))
    (hstr : PsStrC16.psStrC.Meets dc (Kraken.Labels.label! "ps_str"))
    (hbool : ConLecheX86.Prove.F1.piBoolC.Meets dc (Kraken.Labels.label! "pi_bool"))
    (hlist : NatList.natListC.Meets dc (Kraken.Labels.label! "pi_natlist"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) :
    TmplH (V := V) (cap := cap) (pre := pre) room dc x R ra t :=
  fun _ hlend hend hcs hcn hcc wi w16 w24 =>
    ⟨r_tin (V := V) (cap := cap) (pre := pre) hk room dc hnat hstr x R ra t hlend hend hcs wi w16 w24,
      fun i n => r_tnum (V := V) (cap := cap) (pre := pre) hk room dc hnat x R ra t hlend hend hcn wi w16 w24 i n,
      r_tconst (V := V) (cap := cap) (pre := pre) hk room dc hnat hlist x R ra t hlend hend hcc wi w16 w24,
      r_tthm (V := V) (cap := cap) (pre := pre) hk room dc hnat hlist x R ra t hlend hend wi w16 w24,
      r_tdef (V := V) (cap := cap) (pre := pre) hk room dc hnat hstr hlist x R ra t hlend hend wi w16 w24,
      r_tie (V := V) (cap := cap) (pre := pre) hk room dc hnat hbool x R ra t hlend hend wi w16 w24⟩

end ConLecheX86.F2.Prove.F1.PgLineC16BTmpl
