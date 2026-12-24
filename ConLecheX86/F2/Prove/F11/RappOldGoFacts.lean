import ConLecheX86.F2.Prove.F11.RappGoFacts
import ConLecheX86.F2.Prove.F11.RappOldGoCuts
import ConLecheX86.F2.Prove.F11.RappOldC
import ConLecheX86.F2.Roots.ViewE2
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.RfvC
import ConLecheX86.F2.Prove.F11.RfvPolicy
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Prove.Store.GenMakersVC
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.Walk.LiftModel
import ConLecheX86.F2.Prove.F10.HoistCodeC16
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp

open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store

open_if_ns ConLecheX86.F2.Prove.Store
  ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.F11.Rapp.Old.GoM
open ConLecheX86.F2.Prove.F11.Rapp.GoM

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Rapp ConLecheX86.Prove.F11.Rapp.GoM

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Replace ConLecheX86.F2.Prove.F11.Rapp

variable [XHost]

/-! ## The ghost state -/

omit [XHost] in
/-- `RappP` survives a growth of the store. -/
theorem RappP.mono {names : List Handle} {us : Handle} {n : Nat} {st st' : Store} (hwf : st.WF) (hx : Ext st st')
    (hwf' : st'.WF) {key : BitVec 64} {res : BitVec 32} (h : RappP names us n st key res) :
    RappP names us n st' key res :=
  fun e he hk => ConLecheX86.F2.Prove.F11.Replace.StableA.mono names us 0 n (h e he hk) hwf hx hwf'

/-- The entry's ghost state is OK. -/
theorem GS.OK.ofA {V : Tables2} {dm dd : Nat} {x : PA V} {t : MachineData} (hE : PEntry dm dd x t)
    (hacc : PAcc x t) : ConLecheX86.F2.Prove.F11.Rapp.Old.GoM.GS.OK x t.regs.r14.toBitVec (ConLecheX86.F2.Prove.F11.Rapp.Old.GoM.GS.ofA x) :=
  ⟨hE.1, hE.2.1, hacc.2.1, Grow2.refl _, Ext.refl _, hE.2.2.2.2.2.2.2.1, hE.2.2.2.2.2.2.2.2.2.1,
    hE.2.2.2.2.2.2.2.2.2.2.1, fun k _ _ => LiveFrom.refl k x.gen x.ws⟩

theorem GS.OK.after_go {V : Tables2} {x : PA V} {S : BitVec 64} {g : GS V} (hg : ConLecheX86.F2.Prove.F11.Rapp.Old.GoM.GS.OK x S g)
    {h r : Nat} {st' : Store} {img' : StoreImg2} {vi' : V.Img} {ws' : List (BitVec 64)}
    (hd : (g.st.decodeE h).isSome) (hrun : rapp x.names x.us 0 x.n h g.st = some (r, st'))
    (hp : PAfter S (ConLecheX86.F2.Prove.F11.Rapp.Old.GoM.PA.sub x g) st' img' vi' ws') :
    ConLecheX86.F2.Prove.F11.Rapp.Old.GoM.GS.OK x S ⟨st', img', vi', ws'⟩ ∧ (st'.decodeE r).isSome ∧ Ext g.st st' := by
  obtain ⟨hok, hvok, hvacc, hgr, hlen, hmemo, hst, hlive⟩ := hp
  have hG := rapp_grows x.names x.us 0 x.n h g.st r st' hg.img.wf hd hrun
  exact ⟨⟨hok, hvok, hvacc, grow_tr hg.grow hgr, Ext.trans hg.ext hG.2.1, hlen, hmemo, hst,
    fun k hk hne => (hg.live k hk hne).trans (hlive k hk hne)⟩, hG.2.2, hG.2.1⟩

omit [XHost] in
/-- **After a maker call** (or `ib_canon_sub`) from the ghost state `g` (the area untouched): the new ghost state
is OK. -/
theorem GS.OK.after_mk {V : Tables2} {x : PA V} {S : BitVec 64} {g : GS V} (hg : ConLecheX86.F2.Prove.F11.Rapp.Old.GoM.GS.OK x S g)
    {st' : Store} {img' : StoreImg2} {vi' : V.Img} (hx : Ext g.st st') (hok : StoreImgOK2 st' img')
    (hvok : V.ok st' img' vi') (hvacc : V.acc S vi') (hgr : Grow2 g.img img') :
    ConLecheX86.F2.Prove.F11.Rapp.Old.GoM.GS.OK x S ⟨st', img', vi', g.ws⟩ :=
  ⟨hok, hvok, hvacc, grow_tr hg.grow hgr, Ext.trans hg.ext hx, hg.len,
    hg.memo.mono (fun _ _ hp => RappP.mono hg.img.wf hx hok.wf hp), hg.stamps, hg.live⟩

/-! ## The put -/

theorem put_facts {V : Tables2} {x : PA V} {t : MachineData} {r : Nat} {g : GS V} {S : BitVec 64}
    (hiok : StoreImgOK2 x.st x.img) (hh32 : hOf t < 2 ^ 32)
    (hrun : rapp x.names x.us 0 x.n (hOf t) x.st = some (r, g.st)) (hr32 : r < 2 ^ 32) (hg : ConLecheX86.F2.Prove.F11.Rapp.Old.GoM.GS.OK x S g) :
    let res : BitVec 32 := BitVec.ofNat 32 r
    let j := kslot rappKind (slotOf t.regs.rdi.toBitVec)
    MemoOK (RappP x.names x.us x.n g.st) rappKind x.gen (wPut g.ws j t.regs.rdi.toBitVec x.gen res) ∧
    StampsLe x.gen (wPut g.ws j t.regs.rdi.toBitVec x.gen res) ∧
    (wPut g.ws j t.regs.rdi.toBitVec x.gen res).length = aWords ∧
    ∀ k, k < 16 → k ≠ rappKind → LiveFrom k x.gen x.ws x.gen (wPut g.ws j t.regs.rdi.toBitVec x.gen res) := by
  intro res j
  have hs := slotOf_lt t.regs.rdi.toBitVec
  have hj : 2 * j + 1 < g.ws.length := by
    rw [hg.len]; simp only [j, kslot, rappKind, kSlots, aWords, kWords] at *; lia
  refine ⟨memo_put hg.memo hg.len (by decide) hs ?_, stamps_put hg.stamps _ hj _ _,
    by rw [length_wPut, hg.len], fun k hk hne => (hg.live k hk hne).put_ne hne hs _ _ _⟩
  intro e he hk
  have hee : e = hOf t := by
    have := congrArg BitVec.toNat hk
    simp only [BitVec.toNat_ofNat] at this
    rw [Nat.mod_eq_of_lt (by lia)] at this
    exact this.symm
  subst hee
  have hres : res.toNat = r := by simp only [res, BitVec.toNat_ofNat]; lia
  rw [hres]
  exact ConLecheX86.F2.Prove.F11.Replace.StableA.self x.names x.us 0 x.n hiok.wf hrun

/-! ## The ends -/

/-- **A give-up of the walk**: the contract's end. -/
theorem go_end {V : Tables2} {dm dd : Nat} {x : PA V} {R : SepProp} {ra : Int64} {t st : MachineData}
    {a : Int64} (h : GiveUpAt t a st) {P : SepProp} (hm : st.dmem ⊨ P) (hP : P ⊢ anyHeap ∗ R) :
    (rgoC V dm dd).Outcome dd x R ra t ⟨st, a⟩ :=
  Or.inr ⟨h, SepProp.Satisfies.mono hP hm⟩

/-- **The post of the walk** from the ghost values, the facts and the cells. -/
theorem post_of {V : Tables2} {dm dd : Nat} {x : PA V} {t st : MachineData} (st' : Store) (img' : StoreImg2)
    (vi' : V.Img) (ws' : List (BitVec 64))
    (hp : rapp x.names x.us 0 x.n t.regs.rdi.toBitVec.toNat x.st = some (st.regs.rax.toBitVec.toNat, st') ∧
      PAfter t.regs.r14.toBitVec x st' img' vi' ws') :
    PCells t.regs.r14.toBitVec t.regs.r15.toBitVec t.regs.rbx.toBitVec x img' vi' ws' ⊢
      (rgoC V dm dd).post x t.noMem st.noMem :=
  Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right vi'
    (Entails.sepExists_right ws' (SepProp.pure_intro hp))))

/-- **A return of the walk**: the return cell and the reservation back, the post beside `R`. -/
theorem go_ret {V : Tables2} {dm dd : Nat} {x : PA V} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hdd : dd ≤ 2 ^ 64)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗ ((rgoC V dm dd).post x t.noMem st.noMem ∗ R))) :
    (rgoC V dm dd).Outcome dd x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem hdd
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.entails_refl _)) hm

end ConLecheX86.F2.Prove.F11.Rapp.Old.GoM
