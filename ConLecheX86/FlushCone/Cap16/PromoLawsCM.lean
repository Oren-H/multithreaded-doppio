import ConLecheX86.FlushCone.Cap16.PromoteLawCM
import ConLecheX86.FlushCone.Prove.Cap16.PartRehashLawsCM
import ConLecheX86.FlushCone.Cap16.PromoteDataCM
import ConLecheX86.FlushCone.Cap16.PromoteEnvD5
import ConLecheX86.FlushCone.Cap16.PromoArgsInst
import ConLecheX86.FlushCone.Prove.Cap16.RehashViewCM

open Kraken.X64

open X86WP (XHost)
open X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Env (EnvImg EnvCells)
open ConLecheX86.Prove.F7 (LimitCell)
open ConLecheX86.Prove.F9.IfaceWhole (St Outer DG IfaceWholeLaws)
open ConLecheX86.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Compose.OuterCap (theOuterCM)
open ConLecheX86.Prove.F9.FlushInst (theFlushCM)
open ConLecheX86.Prove.Cap16.Part119 (PromoData PromoLaws M2Pure ghost PostPure)
open ConLecheX86.Prove.Cap16.PartStep (ICM promoteCM afterSt)
open ConLecheX86.Prove.Cap16.BvarCM (bvarViewCM)
open ConLecheX86.Prove.Cap16.RehashLawsCM (rvCM)
open ConLecheX86.Prove.Cap16.ViewCM (vtCM v_tab_CM)
open ConLecheX86.Prove.Cap16.DataCM (dataCM VPCM wOfCM dataCM_vq dataCM_lim_ok dataCM_acc dataCM_after dataCM_fe)
open ConLecheX86.Prove.Cap16 (PromoTopCell)
open ConLecheX86.Cap16.BvarSweep (BvarOKBelow sweepScr)

namespace ConLecheX86.Prove.Cap16.PartLaws

section
variable [XHost] (M : LMap) (F11 Front : Outer) (Lw : Nat) {rd : ConLecheX86.Model.Parse.LineReader}
  {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray} (L : IfaceWholeLaws rd room cap preB)

abbrev rvC : ConLecheX86.Prove.Cap16.RehashView (ICM M F11 Front Lw L) (theFlushCM M F11 Front Lw L)
    (bvarViewCM M F11 Front Lw L) :=
  rvCM M F11 Front Lw L (vtCM M F11 Front Lw) (v_tab_CM M F11 Front Lw L)

end

end ConLecheX86.Prove.Cap16.PartLaws
