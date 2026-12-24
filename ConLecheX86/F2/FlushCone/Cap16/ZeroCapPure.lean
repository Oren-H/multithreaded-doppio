import ConLecheX86.F2.FlushCone.Cap16.ZeroCMInst
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR

open Kraken.X64

namespace ConLecheX86.F2.Prove.Cap16.ZeroCap

open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.F1.Decl (DeclImg)
open ConLecheX86.F2.Prove.F9.IfaceWhole (St Outer DG IfaceWholeLaws IfaceWholeLawsR)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose.OuterCap (theOuterCM CapPure CapTie CapPureM)
open ConLecheX86.Cap16.BvarSweep (BvarView)
open ConLecheX86.F2.Flush.Rehash (RehashView2)
open ConLecheX86.F2.Prove.Cap16.PartZero (M3W M3Pure)
open ConLecheX86.F2.Prove.Cap16.Part119 (PromoData)
open ConLecheX86.F2.Prove.F9.FlushInst (theFlushCM DeclFacts2)
open ConLecheX86.F2.Prove.Cap16.PartStep (ICM)
open ConLecheX86.F2.Prove.Cap16.DataCM (dataCM)
open ConLecheX86.F2.Prove.Cap16.PartZeroCM (szOf gzOf)

section
variable [XHost] (M : LMap) {L2 : Lim2} (F11 Front : Outer L2) (Lw : Nat) {rd : ConLecheX86.Model.Parse.LineReader}
  {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB)
  (W : BvarView (ICM M F11 Front Lw L)) (DF : DeclFacts2 L2)
  {RV : RehashView2 (ICM M F11 Front Lw L) (theFlushCM M F11 Front Lw L DF) W}
  {promote : St L2 → DG (theOuterCM F11 Front M Lw) → St L2 → DG (theOuterCM F11 Front M Lw) → Prop}

/-- **The seventh conjunct of `AfterFacts`**: the cap words' pure part holds at the state and the cap ghost
after the zero step, from `M3Pure` alone.

`hpt` is the rehash view's promotion top, `rfl` at `rvC`; it is the one premise,
and it is needed because `PostPure` states the two bounds on the promoted top at `RV.pt`, which is opaque in
this section. -/
theorem capPureM_after
    {scan : BitVec 64 → BitVec 64 → St L2 → DG (theOuterCM F11 Front M Lw) → Nat}
    (hpt : ∀ S B s g, RV.pt S B s g = g.o.2.promoTop.toNat)
    (S B : BitVec 64) (d : DeclImg) (s' : St L2) (g' : DG (theOuterCM F11 Front M Lw))
    (w : M3W (ICM M F11 Front Lw L)) (gw : BitVec 32) (aw : List (BitVec 64))
    (h : M3Pure (theFlushCM M F11 Front Lw L DF) W RV (dataCM M F11 Front Lw L scan) promote S B s' g' w) :
    CapPureM M Lw (szOf M F11 Front Lw L S B d s' g' w)
      (gzOf M F11 Front Lw L S B d s' g' w gw aw).o.2 := by
  obtain ⟨hcap, htie⟩ := h.2.2.2.2.2.2.1.2
  have hT := h.2.2.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hP, -, hlim, -⟩ := h.2.2.2.2.2.1
  obtain ⟨-, hg⟩ := Prod.mk.inj h.2.1
  subst hg
  refine ⟨⟨?_, ?_⟩, ⟨htie.1, htie.2.1, ?_⟩⟩
  ·
    exact Nat.le_refl _
  · exact hcap.2
  ·
    intro hsm
    have hsm' : w.g.o.2.small = 0#64 := hsm
    have hC : ConLecheX86.Model.Layout.C_ARENA_WORDS = 2 ^ 32 := rfl
    have hC2 : ConLecheX86.F2.Model.Layout.C_ARENA_WORDS = 2 ^ 32 := rfl
    have hptn : w.g.o.2.promoTop.toNat = 2 ^ 32 := by
      rw [htie.2.2 hsm', hC2, BitVec.toNat_ofNat]
    have hP' : 2 ^ 32 ≤ w.st2.top := by
      rw [← hptn, ← hpt S B w.s w.g]; exact hP
    have hlim' : w.st2.top ≤ w.g.o.2.scrBase.toNat :=
      Nat.le_trans hlim (Nat.le_of_eq hT.pl_sb)
    have htop : w.st2.top = ConLecheX86.Model.Layout.C_ARENA_WORDS :=
      Nat.le_antisymm (hC ▸ Nat.le_trans hlim' hT.sb_lt) (hC ▸ hP')
    show BitVec.ofNat 64 w.st2.top = BitVec.ofNat 64 ConLecheX86.Model.Layout.C_ARENA_WORDS
    rw [htop]

end

end ConLecheX86.F2.Prove.Cap16.ZeroCap
