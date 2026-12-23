import ConLecheX86.F2.Prove.F10.HoistKRR15vHitC16
import ConLecheX86.F2.Prove.F10.HoistKRR15vLeafC16
import ConLecheX86.F2.Prove.F10.HoistKRR15vAppC16
import ConLecheX86.F2.Prove.F10.HoistKRR15vConstC16
import ConLecheX86.F2.Prove.F10.HoistKRR15vLamC16
import ConLecheX86.F2.Prove.F10.HoistKRR15vPiC16
import ConLecheX86.F2.Prove.F10.HoistKRR15vLetC16
import ConLecheX86.F2.Prove.F10.HoistKRR15vProjC16
import ConLecheX86.F2.Prove.F10.HoistKRR15vFvarC16
import ConLecheX86.F2.Prove.F10.HoistKEndC16
import ConLecheX86.F2.Prove.F10.HoistCodeC16
import ConLecheX86.F2.Prove.F10.HoistCutsC16
import ConLecheX86.F2.Prove.F10.HoistPFC16
import ConLecheX86.F2.Prove.F10.HoistPUC16
import ConLecheX86.F2.Prove.F10.HoistSpecC16
import ConLecheX86.F2.Prove.F10.PrepC
import ConLecheX86.F2.Prove.F10.PrepCC16
import ConLecheX86.F2.Prove.F10.PartPrepTwinC16
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Prep ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Decl
open ConLecheX86.F2.Prove.F10.Prep
open ConLecheX86.Prove.F10.Prep (OrderImg OrderCells OrderAcc ofOrder)
open ConLecheX86.Prove.F1 (GiveUpAt)

namespace ConLecheX86.F2.Prove.F10.HoistC16
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F10 ConLecheX86.Prove.F10.HoistC16

open ConLecheX86.F2.Prove.F10.PrepTwinC16 (hoistTC hoistCK hiKeep16)

variable [XHost]

/-- **The region `vprobe`**: by the slot's generation, then by the node's tag byte. -/
theorem r_vprobeK {k : Nat} (hk : XInfixAt code k) (x : HArgs hoistV) (R : SepProp) (ra : Int64)
    (t : MachineData) (g : Geo) (im : FImg) (og : OpG) (w : WalkG) (e d : Nat) :
    (cuts x R ra t).Region (hoistTC.Outcome 664 x R ra t) (.vprobe g im og w e d) := by
  have hx34 : hxOf x ≤ 2 ^ 34 := hx34_of x
  by_cases hS : im.vs.getD (probeAt g.vlg e d) 0#64 >>> 32 = BitVec.ofNat 64 (genOf x.o.m (og.tg.insert w.k (opI x og.o)))
  · exact x15v_hitK hk x R ra t g im og w e d hS
  · by_cases h5 : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD e 0#32)) = 5#32
    · exact x15v_appK hk x R ra t g im og w e d hS h5
    · by_cases h4 : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD e 0#32)) = 4#32
      · exact x15v_constK hk x R ra t g im og w e d hS h4
      · by_cases h6 : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD e 0#32)) = 6#32
        · exact x15v_lamK hk x R ra t g im og w e d hS h6
        · by_cases h7 : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD e 0#32)) = 7#32
          · exact x15v_piK hk x R ra t g im og w e d hS h7
          · by_cases h8 : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD e 0#32)) = 8#32
            · exact x15v_letK hk x R ra t g im og w e d hS h8
            · by_cases h11 : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD e 0#32)) = 11#32
              · exact x15v_projK hk x R ra t g im og w e d hS h11
              · by_cases h2 : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD e 0#32)) = 2#32
                · exact x15v_fvarK hk x R ra t g im og w e d hS h2
                · exact x15v_leafK hk x R ra t g im og w e d hS h5 h4 h6 h7 h8 h11 h2

end ConLecheX86.F2.Prove.F10.HoistC16
