import ConLecheX86.F2.Prove.F11.HoleBCuts
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.Prove.F11.HoleMLib
import X86WP.Heap.LendContract
import ConLecheX86.F2.Prove.F11.HoleMLib

open Kraken.X64

open Kraken.X64
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
  ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit
namespace ConLecheX86.F2.Prove.F11.RfvB.HoleM

open ConLecheX86.Prove.F11.Rfv.HoleM (af_base af_cons sat_drop ld_lo grant_call24 sw64 lo32_toNat sum_m1 getD_map_toNat getD_mem' wpS_openE3 wpS_pure3 stack_top stk_sub)
open ConLecheX86.F2.Prove.F11.Replace
variable [XHost]

/-- The entry's ghost state keeps what every ghost state keeps. -/
theorem LS.OK.ofArgs {V : Tables2} {dm dd : Nat} {x : RA V} {t : MachineData} (he : EF V dm dd x t) :
    LS.OK x t.regs.r14.toBitVec (LS.ofArgs x) := by
  obtain ⟨⟨hok, hvok, -, -, -, hlen, -, hmemo, hst, -, -⟩, -, -⟩ := he.args
  obtain ⟨-, hva, -, -, -, -⟩ := he.acc
  exact ⟨hok, hvok, hva, Grow2.refl _, Store.Ext.refl _, hlen, hmemo, hst, fun k _ _ => LiveFrom.refl k x.gen x.ws⟩

omit [XHost] in
/-- After a maker: the store grew, the image and the other tables' image stand for it; the area unchanged. -/
theorem LS.OK.after_mk {V : Tables2} {x : RA V} {S : BitVec 64} {ls : LS V} (h : LS.OK x S ls) {st1 : Store}
    {img1 : StoreImg2} {vi1 : V.Img} (hx : Ext ls.st st1) (hok : StoreImgOK2 st1 img1) (hvok : V.ok st1 img1 vi1)
    (hva : V.acc S vi1) (hg : Grow2 ls.img img1) : LS.OK x S ⟨st1, img1, vi1, ls.ws⟩ :=
  ⟨hok, hvok, hva, ConLecheX86.F2.Prove.F11.Rfv.HoleM.growT h.grow hg, h.ext.trans hx, h.len,
    MemoOK.mono h.memo (rfvP_mono h.img.wf2 hx hok.wf2), h.stamps, h.live⟩

omit [XHost] in
/-- After a walk of the cycle (`ib_replace_fvars_go` at the ghost state `ls`): its `RAfter`. -/
theorem LS.OK.after_go {V : Tables2} {x : RA V} {S : BitVec 64} {ls : LS V} (h : LS.OK x S ls) {st1 : Store}
    {img1 : StoreImg2} {vi1 : V.Img} {ws1 : List (BitVec 64)} (hx : Ext ls.st st1)
    (ha : RAfter S (RA.sub x ls) st1 img1 vi1 ws1) : LS.OK x S ⟨st1, img1, vi1, ws1⟩ := by
  obtain ⟨hok, hvok, hva, hg, hlen, hmemo, hst, hlive⟩ := ha
  exact ⟨hok, hvok, hva, ConLecheX86.F2.Prove.F11.Rfv.HoleM.growT h.grow hg, h.ext.trans hx, hlen, hmemo, hst,
    fun k hk hne => LiveFrom.trans (h.live k hk hne) (hlive k hk hne)⟩

end ConLecheX86.F2.Prove.F11.RfvB.HoleM
