import ConLecheX86.F2.FlushCone.Cap16.PromoteDataCM
import ConLecheX86.F2.FlushCone.Cap16.PromoteInstB
import ConLecheX86.F2.FlushCone.Prove.Cap16.RehashClaimCM
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR

open Kraken.X64

open X86WP (XHost)
open X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store
open ConLecheX86.Prove.Env (EnvImg EnvCells)
open ConLecheX86.Prove.F7 (LimitCell)
open ConLecheX86.F2.Prove.F9.IfaceWhole (St Outer DG IfaceWholeLaws IfaceWholeLawsR)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose.OuterCap (theOuterCM)
open ConLecheX86.F2.Prove.F9.FlushInst (theFlushCM DeclFacts2)
open ConLecheX86.F2.Prove.Cap16.Part119 (M2Pure ghost PostPure)
open ConLecheX86.F2.Prove.Cap16.PartStep (ICM afterSt)
open ConLecheX86.F2.Prove.Cap16.BvarCM (bvarViewCM)
open ConLecheX86.F2.Prove.Cap16.RehashLawsCM (rvCM rvCM_ok)
open ConLecheX86.F2.Prove.Cap16.ViewCM (vtCM v_tab_CM)
open ConLecheX86.F2.Prove.Cap16.DataCM (dataCM)
open ConLecheX86.Prove.Cap16 (ScanCell O_PROMO_LIMIT)

namespace ConLecheX86.F2.Prove.Cap16.PartLaws

section
variable [XHost] (M : LMap) {L2 : Lim2} (F11 Front : Outer L2) (Lw : Nat) {rd : ConLecheX86.Model.Parse.LineReader}
  {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB)
  (DF : DeclFacts2 L2)

/-- **The rest of the rehash view at `dataCM`**: the literal word, the environment cells, `S_PROMO_LIMIT`, the scan
mark, the stack limit, then `dataCM`'s rest. -/
def VTCM (scan : BitVec 64 → BitVec 64 → St L2 → DG (theOuterCM F11 Front M Lw) → Nat) (S B : BitVec 64)
    (s : St L2) (g : DG (theOuterCM F11 Front M Lw)) : SepProp :=
  LitCell S ((dataCM M F11 Front Lw L scan).lr S B s g) ∗ EnvCells S ((dataCM M F11 Front Lw L scan).e S B s g) ∗
    ((S + BitVec.ofNat 64 O_PROMO_LIMIT) ↦₆₄ BitVec.ofNat 64 ((dataCM M F11 Front Lw L scan).pl S B s g)) ∗
    ScanCell S ((dataCM M F11 Front Lw L scan).e S B s g) ((dataCM M F11 Front Lw L scan).ss S B s g) ∗
    LimitCell S ((dataCM M F11 Front Lw L scan).lim S B s g) ∗ (dataCM M F11 Front Lw L scan).VP S B s g

abbrev PadsCM : Prop :=
  ∀ (s : St L2) (g : DG (theOuterCM F11 Front M Lw)), (theFlushCM M F11 Front Lw L DF).Tiled s g →
    (ICM M F11 Front Lw L).Inv s g → ConLecheX86.Model.Store.EdgeZAt s.core.store g.w.img.us g.o.2.promoTop.toNat

abbrev rvC (hpads : PadsCM M F11 Front Lw L DF) :
    ConLecheX86.F2.Flush.Rehash.RehashView2 (ICM M F11 Front Lw L) (theFlushCM M F11 Front Lw L DF)
      (bvarViewCM M F11 Front Lw L) :=
  rvCM_ok M F11 Front Lw L DF (vtCM M F11 Front Lw) (v_tab_CM M F11 Front Lw L)
    (ConLecheX86.F2.Prove.Cap16.hpt_CM M F11 Front Lw L DF) hpads

/-- **The flush side of the scan facts** after the promotion: the scan mark is ENV's top, and every record of the
promoted ENV has its handles and its table's handles below the scratch base. -/
def ScanAfterCM (hpads : PadsCM M F11 Front Lw L DF)
    (scan : BitVec 64 → BitVec 64 → St L2 → DG (theOuterCM F11 Front M Lw) → Nat) : Prop :=
  ∀ S B s g img' g' lo img2 vi2 e2 st2 rho, (theFlushCM M F11 Front Lw L DF).Tiled s g →
    (ICM M F11 Front Lw L).Inv s g →
    M2Pure (bvarViewCM M F11 Front Lw L) (rvC M F11 Front Lw L DF hpads) S B s g img' g' →
    PostPure S (ghost (bvarViewCM M F11 Front Lw L) (rvC M F11 Front Lw L DF hpads) (dataCM M F11 Front Lw L scan)
      S B s g img' g' lo) img2 vi2 e2 st2 rho →
    ConLecheX86.F2.Prove.F9.FlushInst.ScanBelow (afterSt s g.o.2.promoTop.toNat st2 rho) e2 e2.et
      g.o.2.scrBase.toNat

theorem scanAfterCM_ok (hpads : PadsCM M F11 Front Lw L DF)
    (scan : BitVec 64 → BitVec 64 → St L2 → DG (theOuterCM F11 Front M Lw) → Nat) :
    ScanAfterCM M F11 Front Lw L DF hpads scan := by
  intro S B s g img' g' lo img2 vi2 e2 st2 rho hT _hI _hM hP
  have hT' : ConLecheX86.F2.Prove.F9.FlushInst.TiledW (ConLecheX86.F2.Prove.F9.FlushInst.capViewCM F11 Front M Lw) s g :=
    hT
  have hplsb : g.o.2.promoLimit.toNat = g.o.2.scrBase.toNat := hT'.pl_sb
  obtain ⟨-, hspec, hrep, -⟩ := hP
  have htop : st2.top ≤ g.o.2.scrBase.toNat := by rw [← hplsb]; exact hspec.top_le
  exact ConLecheX86.F2.Prove.F9.FlushInst.ScanBelow.top_of_rep hrep rfl
    (fun c hc h hh => Nat.lt_of_lt_of_le (hspec.persistent_c c hc h hh) htop)
    (fun t ht h hh => Nat.lt_of_lt_of_le (hspec.persistent_t t ht h hh) htop)

end

end ConLecheX86.F2.Prove.Cap16.PartLaws
