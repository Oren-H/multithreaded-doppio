import ConLecheX86.F2.FlushCone.Cap16.ZeroAfterTRel
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.F1.Decl (DeclImg)
open ConLecheX86.F2.Prove.F9.IfaceWhole (St Outer DG IfaceWholeLaws IfaceWholeLawsR)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose.OuterCap (theOuterCM)
open ConLecheX86.Cap16.BvarSweep (BvarView)
open ConLecheX86.F2.Flush.Rehash (RehashView2)
open ConLecheX86.Prove.Cap16 (cutTo WordCutF WordCutFLo)

namespace ConLecheX86.F2.Prove.Cap16.ZeroAfterTRelPost

open ConLecheX86.F2.Prove.View (T89Rel T11Rel)
open ConLecheX86.F2.Prove.Kept (T12Rel)
open ConLecheX86.F2.Prove.Cap16.PartZero (M3W M3Pure)
open ConLecheX86.F2.Prove.F9.FlushInst (theFlushCM DeclFacts2)
open ConLecheX86.F2.Prove.Cap16.PartStep (ICM)
open ConLecheX86.F2.Prove.Cap16.DataCM (dataCM)
open ConLecheX86.F2.Prove.Cap16.PartZeroCM (szOf gzOf)
open ConLecheX86.F2.Prove.Cap16.ZeroAfterTRel (zavTRel)

section
variable [XHost]
variable {M : LMap} {L2 : Lim2} {F11 Front : Outer L2} {Lw : Nat} {rd : ConLecheX86.Model.Parse.LineReader}
  {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray} {L : IfaceWholeLawsR L2 rd room cap preB}
  {W : BvarView (ICM M F11 Front Lw L)} {DF : DeclFacts2 L2}
  {RV : RehashView2 (ICM M F11 Front Lw L) (theFlushCM M F11 Front Lw L DF) W}
  {promote : St L2 → DG (theOuterCM F11 Front M Lw) → St L2 → DG (theOuterCM F11 Front M Lw) → Prop}
  {scan : BitVec 64 → BitVec 64 → St L2 → DG (theOuterCM F11 Front M Lw) → Nat}
  {S B : BitVec 64} {s' : St L2} {g' : DG (theOuterCM F11 Front M Lw)} {w : M3W (ICM M F11 Front Lw L)}

/-! ## The five links out of `M3Pure` -/

theorem hc2_of_post
    (hp : M3Pure (theFlushCM M F11 Front Lw L DF) W RV (dataCM M F11 Front Lw L scan) promote S B s' g' w) :
    ∀ (h : Handle) (n : NodeE), (cutTo (W.store w.s) (RV.pt S B w.s w.g)).node? h = some (.e n) →
      (Node.e n).small = false → h + 4 < RV.pt S B w.s w.g →
      WordCutF (W.scr S B w.s w.g).toNat (u64At (RV.img S B w.s w.g).us (h + 4)) (u64At w.img'.us (h + 4)) := by
  obtain ⟨-, -, -, -, hM2, -, -⟩ := hp
  obtain ⟨-, hAC, -⟩ := hM2
  exact fun h n hn hs hh => (hAC.nodes h).cache2 n hn hs hh

theorem hc2lo_of_post
    (hp : M3Pure (theFlushCM M F11 Front Lw L DF) W RV (dataCM M F11 Front Lw L scan) promote S B s' g' w) :
    ∀ (h : Handle) (l : NodeL), (cutTo (W.store w.s) (RV.pt S B w.s w.g)).node? h = some (.l l) →
      h + 4 < RV.pt S B w.s w.g →
      WordCutFLo (W.scr S B w.s w.g).toNat (u64At (RV.img S B w.s w.g).us (h + 4)) (u64At w.img'.us (h + 4)) := by
  obtain ⟨-, -, -, -, hM2, -, -⟩ := hp
  obtain ⟨-, hAC, -⟩ := hM2
  exact fun h l hn hh => (hAC.nodes h).cache2lo l hn hh

theorem hc3_of_post
    (hp : M3Pure (theFlushCM M F11 Front Lw L DF) W RV (dataCM M F11 Front Lw L scan) promote S B s' g' w) :
    ∀ (h : Handle) (nm us : Handle),
      (cutTo (W.store w.s) (RV.pt S B w.s w.g)).node? h = some (.e (.const nm us)) →
      h + 6 < RV.pt S B w.s w.g →
      WordCutF (W.scr S B w.s w.g).toNat (u64At (RV.img S B w.s w.g).us (h + 6)) (u64At w.img'.us (h + 6)) := by
  obtain ⟨-, -, -, -, hM2, -, -⟩ := hp
  obtain ⟨-, hAC, -⟩ := hM2
  exact fun h nm us hn hh => (hAC.nodes h).cache3 nm us hn hh

theorem hlow_of_post
    (hp : M3Pure (theFlushCM M F11 Front Lw L DF) W RV (dataCM M F11 Front Lw L scan) promote S B s' g' w) :
    ∀ j, j < RV.pt S B w.s w.g → w.img2.us.getD j 0#32 = w.img'.us.getD j 0#32 := by
  obtain ⟨-, -, -, -, -, hPP, -⟩ := hp
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hlow, -, -⟩ := hPP
  exact hlow

theorem hnew_of_post
    (hp : M3Pure (theFlushCM M F11 Front Lw L DF) W RV (dataCM M F11 Front Lw L scan) promote S B s' g' w) :
    ConLecheX86.F2.Flush.Promote.CacheZero2 w.st2 w.img2.us (RV.pt S B w.s w.g) := by
  obtain ⟨-, -, -, -, -, hPP, -⟩ := hp
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcz0, -⟩ := hPP
  exact hcz0

theorem hTRel_of_post
    (hWs : ∀ S B s g, (RV.img S B s g).us = g.w.img.us)
    (hpt : ∀ S B s g, RV.pt S B s g = g.o.2.promoTop.toNat)
    (hsb : ∀ S B s g, (W.scr S B s g).toNat = g.o.2.scrBase.toNat)
    (h2 : ∀ s : St L2, W.store s = s.core.store) :
    ∀ (S B : BitVec 64) (d : DeclImg) (s' : St L2) (g' : DG (theOuterCM F11 Front M Lw))
      (w : M3W (ICM M F11 Front Lw L)) (gw : BitVec 32) (aw : List (BitVec 64)),
      M3Pure (theFlushCM M F11 Front Lw L DF) W RV (dataCM M F11 Front Lw L scan) promote S B s' g' w →
      T12Rel L2 (szOf M F11 Front Lw L S B d s' g' w).rs (gzOf M F11 Front Lw L S B d s' g' w gw aw).w.img.us
          (gzOf M F11 Front Lw L S B d s' g' w gw aw).w.kept.t1m
          (gzOf M F11 Front Lw L S B d s' g' w gw aw).w.kept.t2m ∧
        T89Rel (szOf M F11 Front Lw L S B d s' g' w).rs (gzOf M F11 Front Lw L S B d s' g' w gw aw).w.img.us ∧
        T11Rel (szOf M F11 Front Lw L S B d s' g' w).rs (gzOf M F11 Front Lw L S B d s' g' w gw aw).w.img.us :=
  fun S B d s' g' w gw aw hp =>
    zavTRel M F11 Front Lw L W scan hWs hpt hsb S B d s' g' w gw aw h2 hp
      (hc2_of_post hp) (hc2lo_of_post hp) (hc3_of_post hp) (hlow_of_post hp) (hnew_of_post hp)

end

end ConLecheX86.F2.Prove.Cap16.ZeroAfterTRelPost
