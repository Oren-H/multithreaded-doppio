import ConLecheX86.F2.Prove.Head.KnotB
import ConLecheX86.F2.Prove.F9.M3RU5
import ConLecheX86.F2.Prove.F9.FlushInstTheMAt0
import ConLecheX86.F2.Prove.F9.FlushInstTheM
import ConLecheX86.F2.Prove.F9.AcceptTAtAt
import ConLecheX86.Hand.Own.OwnF2
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeAtR
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR

open Kraken.X64

open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link
open ConLecheX86.F2.Prove.F9.IfaceWhole (St Outer DG IfaceWholeLaws IfaceWholeLawsR)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose.OuterCap (theOuterCM)

namespace ConLecheX86.F2.Prove.F9.FlushInst

section
variable [XHost] (M : LMap) {L2 : Lim2} (F11 Front : Outer L2) (Lw : Nat) {rd : ConLecheX86.Model.Parse.LineReader}
  {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB)

/-- **`flushWCM` at the twin**: the flush interface at the per-map cap outer part, for a flush relation whose
steps are `FlMoveW`, given the twin's two declaration-step facts. -/
def flushWCMAt (DFA : DeclFacts2At M L2)
    (Fl : St L2 → DG (theOuterCM F11 Front M Lw) → St L2 → DG (theOuterCM F11 Front M Lw) → Prop)
    (hFl : ∀ σ g σ' g', Fl σ g σ' g' → FlMoveW (capViewCM F11 Front M Lw) σ g σ' g') :
    ConLecheX86.Prove.F9.Flush.FlushI
      (ConLecheX86.F2.Prove.F9.IfaceWholeAt.ifaceWholeMapAtR M (theOuterCM F11 Front M Lw) L) :=
  flushWAt M (theOuterCM F11 Front M Lw) L DFA (capViewCM F11 Front M Lw)
    (bndSplitWAt M (theOuterCM F11 Front M Lw) L (capCellsCM F11 Front M Lw)) Fl hFl

def theFlushCMAt (DFA : DeclFacts2At M L2) :
    ConLecheX86.Prove.F9.Flush.FlushI
      (ConLecheX86.F2.Prove.F9.IfaceWholeAt.ifaceWholeMapAtR M (theOuterCM F11 Front M Lw) L) :=
  flushWCMAt M F11 Front Lw L DFA (FlTheCM M F11 Front Lw) (fun _ _ _ _ h => h.1)

theorem theFlushCM_keepAt (DF : DeclFacts2 L2) (DFA : DeclFacts2At M L2) :
    ∀ (σ : St L2) (g : DG (theOuterCM F11 Front M Lw)) (σ' : St L2) (g' : DG (theOuterCM F11 Front M Lw)),
      ConLecheX86.F2.Prove.F9.ClCheckCap.InvW σ → (theFlushCMAt M F11 Front Lw L DFA).Fl σ g σ' g' →
        ConLecheX86.F2.Prove.F9.ClCheckCap.InvW σ' ∧
          ConLecheX86.F2.Prove.F9.ClCheckCap.envW σ' = ConLecheX86.F2.Prove.F9.ClCheckCap.envW σ ∧
            σ'.pins = σ.pins ∧ ∀ y, (theFlushCMAt M F11 Front Lw L DFA).LiveF σ g y →
              (σ'.core.store.decD y).getD ConLecheX86.Link.dummyDecl =
                (σ.core.store.decD y).getD ConLecheX86.Link.dummyDecl :=
  theFlushCM_keep M F11 Front Lw L DF

/-- **The keep-law at the accept twin's own name** (`FlushKeepFAt` at `initOf M`): the same term. -/
theorem theFlushCM_keepAtF (DF : DeclFacts2 L2) (DFA : DeclFacts2At M L2) :
    ConLecheX86.F2.Prove.F9.AcceptTAtAt.FlushKeepFAt M (theOuterCM F11 Front M Lw) L
      (ConLecheX86.F2.Prove.F9.IfaceWholeAt.initOf M) (theFlushCMAt M F11 Front Lw L DFA) :=
  theFlushCM_keepAt M F11 Front Lw L DF DFA

theorem acceptTAt_theFlushCMAt [ConLecheX86.F2.Flush.Tiers.SecondRun] (DF : DeclFacts2 L2) (DFA : DeclFacts2At M L2)
    (hrd : ConLecheX86.Link.Renum.ReaderLinks rd) (h1 : 1 ≤ cap)
    (h2 : cap ≤ 2 ^ 32) (hW : M.arenaWords ≤ 2 ^ 32)
    (hinitS : ∀ n st, (knotCoreF2 L2 (knotBodiesF2 L2)).store (ConLecheX86.F2.Prove.F9.IfaceWholeAt.initOf M n st) = st)
    (hinit : InitOK (knotCoreF2 L2 (knotBodiesF2 L2)) (KOKB false) (ConLecheX86.F2.Prove.F9.IfaceWholeAt.initOf M)) :
    ConLecheX86.Hand.Own.OwnF2.AcceptTAtAtOwn M (theOuterCM F11 Front M Lw) L
      (ConLecheX86.F2.Prove.F9.IfaceWholeAt.initOf M) (theFlushCMAt M F11 Front Lw L DFA) :=
  ConLecheX86.Hand.Own.OwnF2.acceptTAtAt_own_of hrd h1 h2 hW hinitS hinit
    (theFlushCMAt M F11 Front Lw L DFA) (theFlushCM_keepAtF M F11 Front Lw L DF DFA)

end

end ConLecheX86.F2.Prove.F9.FlushInst
