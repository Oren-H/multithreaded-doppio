import ConLecheX86.F2.Prove.F11.HoleMCuts
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.Prove.F11.HoleMLib
import X86WP.Heap.LendContract

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
  ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.F11.Rfv.HoleM

open ConLecheX86.Prove.F11.Rfv.HoleM (af_base af_cons sat_drop ld_lo grant_call24 sw64 lo32_toNat sum_m1
  getD_map_toNat getD_mem' wpS_ent wpS_eqm wpS_open wpS_openE3 wpS_pure3 stack_top stk_sub)
open ConLecheX86.F2.Prove.F11.Replace

/-! ## The model's facts -/

/-- `Grow2` composes. -/
theorem growT {a b c : StoreImg2} (h1 : Grow2 a b) (h2 : Grow2 b c) : Grow2 a c := Grow2.trans h1 h2

/-- The root's answer: the name's constant applied to the parameters. -/
theorem root_model {ctx : NestCtx} {prog : List NestHole} {st st1 st2 : Store} {i hd r : Nat}
    (c : ctx.nP ≤ i ∧ i < ctx.hiAt 0)
    (h1 : st.mkConst2 (ctx.names.getD (i - ctx.nP) default) ctx.lvls = some (hd, st1))
    (h2 : mkAppNWF2 st1 hd ctx.params = some (r, st2)) : holeS ctx prog 0 i st = some (some r, st2) := by
  rw [RfvAux.holeS_zero_pos c, h1]
  simp only [Option.bind_some, h2, Option.map_some]

/-- A frame's answer: the walked arguments, the hole's constant, the application. -/
theorem frame_model {ctx : NestCtx} {prog : List NestHole} {st st1 st2 st3 : Store} {i m' hd r : Nat}
    {ys : List Handle} (c : i = ctx.hiAt m')
    (h0 : rfvList (.holeImg ctx prog m') (prog.getD m' default).key.ds st = some (ys, st1))
    (h1 : st1.mkConst2 (prog.getD m' default).key.cname (prog.getD m' default).key.lvls = some (hd, st2))
    (h2 : mkAppNWF2 st2 hd ys = some (r, st3)) : holeS ctx prog (m' + 1) i st = some (some r, st3) := by
  rw [RfvAux.holeS_succ_pos c, h0]
  simp only [Option.bind_some, h1, h2, Option.map_some]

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
  ⟨hok, hvok, hva, growT h.grow hg, h.ext.trans hx, h.len,
    MemoOK.mono h.memo (rfvP_mono h.img.wf2 hx hok.wf2), h.stamps, h.live⟩

omit [XHost] in
/-- After a walk of the cycle (`ib_replace_fvars_go` at the ghost state `ls`): its `RAfter`. -/
theorem LS.OK.after_go {V : Tables2} {x : RA V} {S : BitVec 64} {ls : LS V} (h : LS.OK x S ls) {st1 : Store}
    {img1 : StoreImg2} {vi1 : V.Img} {ws1 : List (BitVec 64)} (hx : Ext ls.st st1)
    (ha : RAfter S (RA.sub x ls) st1 img1 vi1 ws1) : LS.OK x S ⟨st1, img1, vi1, ws1⟩ := by
  obtain ⟨hok, hvok, hva, hg, hlen, hmemo, hst, hlive⟩ := ha
  exact ⟨hok, hvok, hva, growT h.grow hg, h.ext.trans hx, hlen, hmemo, hst,
    fun k hk hne => LiveFrom.trans (h.live k hk hne) (hlive k hk hne)⟩

end ConLecheX86.F2.Prove.F11.Rfv.HoleM
