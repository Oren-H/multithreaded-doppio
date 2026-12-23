import ConLecheX86.F2.Prove.Head.KnotB
import ConLecheX86.F2.Prove.F9.M3RU5
import ConLecheX86.F2.Compose.Supply.TwinModelAt
import ConLecheX86.F2.Compose.Supply.InitAtEntry
import ConLecheX86.F2.Prove.F9.AcceptTAtAt
import ConLecheX86.F2.Prove.F9.FlushInstTheMAt
import ConLecheX86.Hand.Own.Claim
import ConLecheX86.Hand.Own.OwnF2
import ConLecheX86.Hand.Own.PreludeBytes
import ConLecheX86.Hand.F2.Compose.ViewsR
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeAtR
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR

open Kraken.X64

open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link
open ConLecheX86.Check (CallArgs)
open ConLecheX86.F2.Prove.F9.IfaceWhole (Outer IfaceWholeLaws IfaceWholeLawsR)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose.OuterCap (theOuterCM)
open ConLecheX86.F2.Prove.F9.FlushInst (DeclFacts2 DeclFacts2At)
open ConLecheX86.F2.Compose.ValueM (mapAtOf viewsAt capAt_range)

namespace ConLecheX86.F2.Compose.Supply.AcceptIdAt

section
variable [XHost] (M : LMap) {L2 : Lim2} (F11 Front : Outer L2) (Lw : Nat) {rd : ConLecheX86.Model.Parse.LineReader}
  {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB)

theorem acceptTAtIdAt_theFlushCMAt (DF : DeclFacts2 L2) (DFA : DeclFacts2At M L2)
    (hrd : ConLecheX86.Link.Renum.ReaderLinks rd) (h1 : 1 ≤ cap) (h2 : cap ≤ 2 ^ 32)
    (hinitS : ∀ n st, (knotCoreF2 L2 (knotBodiesF2 L2)).store
      (ConLecheX86.F2.Prove.F9.IfaceWholeAt.initOf M n st) = st)
    (hinit : InitOK (knotCoreF2 L2 (knotBodiesF2 L2)) KOKL (ConLecheX86.F2.Prove.F9.IfaceWholeAt.initOf M)) :
    ConLecheX86.Hand.Own.OwnF2.AcceptTAtIdAtOwn M (theOuterCM F11 Front M Lw) L
      (ConLecheX86.F2.Prove.F9.IfaceWholeAt.initOf M)
      (ConLecheX86.F2.Prove.F9.FlushInst.theFlushCMAt M F11 Front Lw L DFA) :=
  ConLecheX86.Hand.Own.OwnF2.acceptTAtIdAt_own_of hrd h1 h2 hinitS hinit
    (ConLecheX86.F2.Prove.F9.FlushInst.theFlushCMAt M F11 Front Lw L DFA)
    (ConLecheX86.F2.Prove.F9.FlushInst.theFlushCM_keepAtF M F11 Front Lw L DF DFA)

end

section
variable [XHost]

/-- The outer part at a call. -/
abbrev outerAt (a : CallArgs) : Outer ((mapAtOf a).M.lim2 a.b.size) :=
  ConLecheX86.F2.Compose.OuterCap.theOuterCM (ConLecheX86.F2.Compose.OuterF11M.outer (mapAtOf a).M)
    ConLecheX86.F2.Compose.OuterFront.outer (mapAtOf a).M (mapAtOf a).Lw

/-- The twin interface at a call. -/
noncomputable abbrev ifaceAt (a : CallArgs) : ConLecheX86.Prove.F9.Decl.Iface :=
  ConLecheX86.F2.Prove.F9.IfaceWholeAt.ifaceWholeMapAtR (mapAtOf a).M (outerAt a)
    (viewsAt (mapAtOf a).M (mapAtOf a).Lw (mapAtOf a).is a.b.size).LR

/-- Row 16's twin flush at a call, given the twin's two declaration-step facts at every call's map and limits. -/
noncomputable abbrev flushAt
    (DFA : ∀ a : CallArgs, DeclFacts2At (mapAtOf a).M ((mapAtOf a).M.lim2 a.b.size)) (a : CallArgs) :
    ConLecheX86.Prove.F9.Flush.FlushI (ifaceAt a) :=
  ConLecheX86.F2.Prove.F9.FlushInst.theFlushCMAt (mapAtOf a).M
    (ConLecheX86.F2.Compose.OuterF11M.outer (mapAtOf a).M) ConLecheX86.F2.Compose.OuterFront.outer (mapAtOf a).Lw
    (viewsAt (mapAtOf a).M (mapAtOf a).Lw (mapAtOf a).is a.b.size).LR (DFA a)

theorem lmAcceptAt_id (DF : ∀ a : CallArgs, DeclFacts2 ((mapAtOf a).M.lim2 a.b.size))
    (DFA : ∀ a : CallArgs, DeclFacts2At (mapAtOf a).M ((mapAtOf a).M.lim2 a.b.size)) (a : CallArgs) :
    ConLecheX86.Hand.Own.OwnF2.AcceptTAtIdAtOwn (mapAtOf a).M (outerAt a)
      (viewsAt (mapAtOf a).M (mapAtOf a).Lw (mapAtOf a).is a.b.size).LR
      (ConLecheX86.F2.Prove.F9.IfaceWholeAt.initOf (mapAtOf a).M) (flushAt DFA a) :=
  acceptTAtIdAt_theFlushCMAt (mapAtOf a).M (ConLecheX86.F2.Compose.OuterF11M.outer (mapAtOf a).M)
    ConLecheX86.F2.Compose.OuterFront.outer (mapAtOf a).Lw
    (viewsAt (mapAtOf a).M (mapAtOf a).Lw (mapAtOf a).is a.b.size).LR (DF a) (DFA a)
    ConLecheX86.Link.Renum.rdRen_links (capAt_range a).1 (capAt_range a).2
    (ConLecheX86.F2.Link.initAt_store_eq ((mapAtOf a).M.lim2 a.b.size) (knotBodiesF2 ((mapAtOf a).M.lim2 a.b.size))
      (mapAtOf a).M)
    (ConLecheX86.F2.Link.initAt_initOKL ((mapAtOf a).M.lim2 a.b.size) (knotBodiesF2 ((mapAtOf a).M.lim2 a.b.size))
      (mapAtOf a).M)

theorem acceptT_fullAt (DF : ∀ a : CallArgs, DeclFacts2 ((mapAtOf a).M.lim2 a.b.size))
    (DFA : ∀ a : CallArgs, DeclFacts2At (mapAtOf a).M ((mapAtOf a).M.lim2 a.b.size)) :
    ∀ (a : CallArgs), ConLecheX86.F2.Model.Layout.W_END ≤ (mapAtOf a).Lw →
    ∀ σ rs g0 σn gn, (ifaceAt a).P.front a.b a.pb = .ok (σ, rs) →
      (∀ r ∈ rs, (flushAt DFA a).LiveF σ g0 r) →
      ConLecheX86.Prove.F9.Decl.Cap16Fold.FoldF (ifaceAt a) (flushAt DFA a).Fl σ g0 rs σn gn →
      ConLecheX86.Hand.Own.Claim.AccPins a.b a.pb :=
  fun a _ σ rs g0 σn gn hf hl hfold =>
    ConLecheX86.Hand.Own.Claim.accPins_of_accOwnB ConLecheX86.Hand.Own.PreludeBytes.preludeText_bytes
      (lmAcceptAt_id DF DFA a a.b a.pb σ rs g0 σn gn hf hl hfold)

end

end ConLecheX86.F2.Compose.Supply.AcceptIdAt
