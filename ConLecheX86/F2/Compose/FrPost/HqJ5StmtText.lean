import ConLecheX86.F2.Compose.FrPost.HqJ5Stmt
import ConLecheX86.F2.Compose.ValuePreludeText

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Check (CallArgs SliceOk)
open ConLecheX86.Prove.F9.ClCheck (Wof Lof BootOK GrantAcc)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose.FrPost.PostJ (FrCallJ postFactsJ FrontPureJ)

namespace ConLecheX86.F2.Compose.FrPost.HqJ5

open_if_ns ConLecheX86.Compose.FrPost.HqJ5
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.FrPost
variable {L2 : ConLecheX86.Model.Lim2}
variable [XHost]

abbrev PF {T : F2.Prove.F10.BiInit.BiTabs} {c : Nat} {H : F2.Prove.F10.Prep.HoistSpec}
    (a : CallArgs) (x : XA T c H) (g : XO T c H) : Prop :=
  postFactsJ (fun _ _ => true) ConLecheX86.F2.Compose.Value.prelude3 x g (Wof a) (F2.Prove.F9.ClCheck.ELM.B a)

/-- The prelude's bytes, as the views at a call hold them. -/
abbrev preB3 : ByteArray := ⟨⟨ConLecheX86.Prove.F1.bytesU ConLecheX86.F2.Compose.Value.prelude3⟩⟩

def LoJS (code ro : _root_.Kraken.X64.Program) (k0 k1 : Nat) : Prop :=
  ∀ {T : F2.Prove.F10.BiInit.BiTabs} {c : Nat} {H : F2.Prove.F10.Prep.HoistSpec}
    (a : CallArgs) (x : XA T c H) (g : XO T c H),
    FrCallJ code ro k0 k1 a → XgJS a x → PF a x g →
    (F2.Prove.F9.ClCheck.ELM.lo a).toNat + ConLecheX86.Model.Layout.C_STACK_SLACK ≤
      (g.wi : ConLecheX86.Prove.F1.PgView.LImg).c.slim.toNat

def ObJS (code ro : _root_.Kraken.X64.Program) (k0 k1 : Nat) : Prop :=
  ∀ {T : F2.Prove.F10.BiInit.BiTabs} {c : Nat} {H : F2.Prove.F10.Prep.HoistSpec}
    (a : CallArgs) (x : XA T c H) (g : XO T c H),
    FrCallJ code ro k0 k1 a → XgJS a x → PF a x g →
    RdOK x.o.ob (4 * g.ord.length)

/-- **6. DECL does not wrap at the return**. -/
def HdbJS : Prop :=
  ∀ {T : F2.Prove.F10.BiInit.BiTabs} {c : Nat} {H : F2.Prove.F10.Prep.HoistSpec}
    (a : CallArgs) (x : XA T c H) (g : XO T c H),
    PF a x g →
    (g.wi : ConLecheX86.Prove.F1.PgView.LImg).d.db.toNat +
      8 * (g.wi : ConLecheX86.Prove.F1.PgView.LImg).d.dw.length < 2 ^ 64

/-- **7. The order's entries fit 32 bits**. -/
def Hord32JS : Prop :=
  ∀ {T : F2.Prove.F10.BiInit.BiTabs} {c : Nat} {H : F2.Prove.F10.Prep.HoistSpec}
    (a : CallArgs) (x : XA T c H) (g : XO T c H),
    PF a x g → ∀ c ∈ g.ord, c < 2 ^ 32

/-- **8. The order's length fits 32 bits**. -/
def Hlen32JS : Prop :=
  ∀ {T : F2.Prove.F10.BiInit.BiTabs} {c : Nat} {H : F2.Prove.F10.Prep.HoistSpec}
    (a : CallArgs) (x : XA T c H) (g : XO T c H),
    PF a x g → g.ord.length < 2 ^ 32

end ConLecheX86.F2.Compose.FrPost.HqJ5
