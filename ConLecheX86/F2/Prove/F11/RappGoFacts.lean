import ConLecheX86.F2.Prove.F11.RappGoCuts
import ConLecheX86.F2.Roots.ViewE2
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.RappC
import ConLecheX86.F2.Prove.F11.RappPolicy
import ConLecheX86.F2.Prove.F11.RappsCode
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
import ConLecheX86.F2.Prove.Walk.Wrap
import ConLecheX86.F2.Prove.F10.HoistCodeC16
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
  ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.F11.Rapp.GoM
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Rapp ConLecheX86.Prove.F11.Rapp.GoM

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Replace ConLecheX86.F2.Prove.F11.Rapp

variable [XHost]

/-! ## The ghost state -/

omit [XHost] in
/-- `Grow` composes. -/
theorem grow_tr {a b c : StoreImg2} (h1 : Grow2 a b) (h2 : Grow2 b c) : Grow2 a c := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h1.tabs
  obtain ⟨b12, b22, b23, b24, b25, b26⟩ := h2.tabs
  exact ⟨h2.len.trans h1.len, fun j hj => (h2.old j (Nat.lt_of_lt_of_le hj h1.top)).trans (h1.old j hj),
    Nat.le_trans h1.top h2.top, ⟨b12.trans a1, b22.trans a2, b23.trans a3, b24.trans a4, b25.trans a5, b26.trans a6⟩⟩

omit [XHost] in
/-- `RappP` survives a growth of the store. -/
theorem RappP.mono {names : List Handle} {us : Handle} {n : Nat} {st st' : Store} (hwf : st.WF) (hx : Ext st st')
    (hwf' : st'.WF) {key : BitVec 64} {res : BitVec 32} (h : RappP names us n st key res) :
    RappP names us n st' key res :=
  fun e he hk => ConLecheX86.F2.Prove.F11.Replace.StableA.mono names us 0 n (h e he hk) hwf hx hwf'

/-- The entry's ghost state is OK. -/
theorem GS.OK.ofA {V : Tables2} {dm dd : Nat} {x : PA V} {t : MachineData} (hE : PEntry dm dd x t)
    (hacc : PAcc x t) : ConLecheX86.F2.Prove.F11.Rapp.GoM.GS.OK x t.regs.r14.toBitVec (ConLecheX86.F2.Prove.F11.Rapp.GoM.GS.ofA x) :=
  ⟨hE.1, hE.2.1, hacc.2.1, Grow2.refl _, Ext.refl _, hE.2.2.2.2.2.2.2.1, hE.2.2.2.2.2.2.2.2.2.1,
    hE.2.2.2.2.2.2.2.2.2.2.1, fun k _ _ => LiveFrom.refl k x.gen x.ws⟩

theorem GS.OK.after_go {V : Tables2} {x : PA V} {S : BitVec 64} {g : GS V} (hg : ConLecheX86.F2.Prove.F11.Rapp.GoM.GS.OK x S g)
    {h r : Nat} {st' : Store} {img' : StoreImg2} {vi' : V.Img} {ws' : List (BitVec 64)}
    (hd : (g.st.decodeE h).isSome) (hrun : rapp x.names x.us 0 x.n h g.st = some (r, st'))
    (hp : PAfter S (ConLecheX86.F2.Prove.F11.Rapp.GoM.PA.sub x g) st' img' vi' ws') :
    ConLecheX86.F2.Prove.F11.Rapp.GoM.GS.OK x S ⟨st', img', vi', ws'⟩ ∧ (st'.decodeE r).isSome ∧ Ext g.st st' := by
  obtain ⟨hok, hvok, hvacc, hgr, hlen, hmemo, hst, hlive⟩ := hp
  have hG := rapp_grows x.names x.us 0 x.n h g.st r st' hg.img.wf hd hrun
  exact ⟨⟨hok, hvok, hvacc, grow_tr hg.grow hgr, Ext.trans hg.ext hG.2.1, hlen, hmemo, hst,
    fun k hk hne => (hg.live k hk hne).trans (hlive k hk hne)⟩, hG.2.2, hG.2.1⟩

omit [XHost] in
/-- **After a maker call** (or `ib_canon_sub`) from the ghost state `g` (the area untouched): the new ghost state
is OK. -/
theorem GS.OK.after_mk {V : Tables2} {x : PA V} {S : BitVec 64} {g : GS V} (hg : ConLecheX86.F2.Prove.F11.Rapp.GoM.GS.OK x S g)
    {st' : Store} {img' : StoreImg2} {vi' : V.Img} (hx : Ext g.st st') (hok : StoreImgOK2 st' img')
    (hvok : V.ok st' img' vi') (hvacc : V.acc S vi') (hgr : Grow2 g.img img') :
    ConLecheX86.F2.Prove.F11.Rapp.GoM.GS.OK x S ⟨st', img', vi', g.ws⟩ :=
  ⟨hok, hvok, hvacc, grow_tr hg.grow hgr, Ext.trans hg.ext hx, hg.len,
    hg.memo.mono (fun _ _ hp => RappP.mono hg.img.wf hx hok.wf hp), hg.stamps, hg.live⟩

/-! ## The put -/

theorem put_facts {V : Tables2} {x : PA V} {t : MachineData} {r : Nat} {g : GS V} {S : BitVec 64}
    (hiok : StoreImgOK2 x.st x.img) (hh32 : hOf t < 2 ^ 32)
    (hrun : rapp x.names x.us 0 x.n (hOf t) x.st = some (r, g.st)) (hr32 : r < 2 ^ 32) (hg : ConLecheX86.F2.Prove.F11.Rapp.GoM.GS.OK x S g) :
    let res : BitVec 32 := BitVec.ofNat 32 r
    let j := kslot rappKind (slotOf t.regs.rdi.toBitVec)
    MemoOK (RappP x.names x.us x.n g.st) rappKind x.gen (wPut g.ws j t.regs.rdi.toBitVec x.gen res) ∧
    StampsLe x.gen (wPut g.ws j t.regs.rdi.toBitVec x.gen res) ∧
    (wPut g.ws j t.regs.rdi.toBitVec x.gen res).length = aWords ∧
    ∀ k, k < 16 → k ≠ rappKind → LiveFrom k x.gen x.ws x.gen (wPut g.ws j t.regs.rdi.toBitVec x.gen res) := by
  intro res j
  have hs := slotOf_lt t.regs.rdi.toBitVec
  have hj : 2 * j + 1 < g.ws.length := by
    rw [hg.len]; simp only [j, kslot, rappKind, kSlots, aWords, kWords] at *; omega
  refine ⟨memo_put hg.memo hg.len (by decide) hs ?_, stamps_put hg.stamps _ hj _ _,
    by rw [length_wPut, hg.len], fun k hk hne => (hg.live k hk hne).put_ne hne hs _ _ _⟩
  intro e he hk
  have hee : e = hOf t := by
    have := congrArg BitVec.toNat hk
    simp only [BitVec.toNat_ofNat] at this
    rw [Nat.mod_eq_of_lt (by omega)] at this
    exact this.symm
  subst hee
  have hres : res.toNat = r := by simp only [res, BitVec.toNat_ofNat]; omega
  rw [hres]
  exact ConLecheX86.F2.Prove.F11.Replace.StableA.self x.names x.us 0 x.n hiok.wf hrun

/-! ## The stack -/

omit [XHost] in
/-- **The reservation as a compound frame**: the words h and the slot address, the scratch word (two u32
regions), the callees' return cell and the `dd - 32` bytes below it. -/
theorem frame3 (r : BitVec 64) {dd : Nat} (h32 : 32 ≤ dd) (hd : dd < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 dd) dd =
      memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 24#64) 4 ∗ (memRegion (r - 20#64) 4 ∗
        (memRegion (r - 32#64) 8 ∗ memRegion (r - 32#64 - BitVec.ofNat 64 (dd - 32)) (dd - 32))))) := by
  rw [region_top_split (n := 8) (by omega) hd, show r - BitVec.ofNat 64 8 = r - 8#64 from rfl,
    region_top_split (r := r - 8#64) (n := 8) (by omega) (by omega), show r - 8#64 - BitVec.ofNat 64 8 = r - 16#64 by bv_omega,
    region_top_split (r := r - 16#64) (n := 8) (by omega) (by omega), show r - 16#64 - BitVec.ofNat 64 8 = r - 24#64 by bv_omega,
    region_top_split (r := r - 24#64) (n := 8) (by omega) (by omega), show r - 24#64 - BitVec.ofNat 64 8 = r - 32#64 by bv_omega,
    show dd - 8 - 8 - 8 - 8 = dd - 32 by omega]
  have hs := memRegion_split (r - 24#64) 4 4 (by decide)
  rw [show r - 24#64 + BitVec.ofNat 64 4 = r - 20#64 by bv_omega] at hs
  rw [show memRegion (r - 24#64) 8 = memRegion (r - 24#64) 4 ∗ memRegion (r - 20#64) 4 from hs]
  simp only [sepConj_assoc]

omit [XHost] in
/-- **The reservation with one word pushed** (the const arm): h, the callees' return cell, the `dd - 16` bytes
below it. -/
theorem frame1 (r : BitVec 64) {dd : Nat} (h16 : 16 ≤ dd) (hd : dd < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 dd) dd =
      memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ memRegion (r - 16#64 - BitVec.ofNat 64 (dd - 16)) (dd - 16)) := by
  rw [region_top_split (n := 8) (by omega) hd, show r - BitVec.ofNat 64 8 = r - 8#64 from rfl,
    region_top_split (r := r - 8#64) (n := 8) (by omega) (by omega), show r - 8#64 - BitVec.ofNat 64 8 = r - 16#64 by bv_omega,
    show dd - 8 - 8 = dd - 16 by omega]

/-- The top `n` bytes of a reservation and the return cell above them are readable and writable. -/
theorem stack_top {dd n : Nat} {r : BitVec 64} (h : StackAt dd r) (hn : n ≤ dd) :
    RdOK (r - BitVec.ofNat 64 n) (n + 8) ∧ WrOK (r - BitVec.ofNat 64 n) (n + 8) := by
  have key : ∀ j, j < n + 8 → ((r - BitVec.ofNat 64 dd).toNat + (dd - n + j)) % 2 ^ 64 =
      ((r - BitVec.ofNat 64 n).toNat + j) % 2 ^ 64 := by
    intro j _
    have := r.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · have := h.1 (dd - n + j) (by omega); rwa [key j hj] at this
  · have := h.2 (dd - n + j) (by omega); rwa [key j hj] at this

/-- A callee's stack `f` bytes below the entry's (`D + f ≤ dd`). -/
theorem stk_below {dd D f : Nat} {r : BitVec 64} (h : StackAt dd r) (hD : D + f ≤ dd) :
    StackAt D (r - BitVec.ofNat 64 f) := by
  have hr := r.isLt
  have key : ∀ j, j < D + 8 → ((r - BitVec.ofNat 64 dd).toNat + (dd - f - D + j)) % 2 ^ 64 =
      ((r - BitVec.ofNat 64 f - BitVec.ofNat 64 D).toNat + j) % 2 ^ 64 := by
    intro j _
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · have := h.1 (dd - f - D + j) (by omega); rwa [key j hj] at this
  · have := h.2 (dd - f - D + j) (by omega); rwa [key j hj] at this

/-! ## The ends -/

omit [XHost] in
theorem af_base (R : SepProp) : R ⊢ anyHeap ∗ R := by
  intro h hr; exact ⟨Heap.empty, h, Heap.empty_disjoint h, (Heap.empty_union h).symm, trivial, hr⟩

omit [XHost] in
theorem af_cons {A B R : SepProp} (h : B ⊢ anyHeap ∗ R) : A ∗ B ⊢ anyHeap ∗ R := by
  refine SepProp.entails_trans (SepProp.sepConj_mono_right h) ?_
  rw [← SepProp.sepConj_assoc]
  exact SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)

/-- `xaf`: `A₁ ∗ (A₂ ∗ (… ∗ R)) ⊢ anyHeap ∗ R`. -/
macro "xaf" : tactic => `(tactic| (repeat (first | exact af_base _ | refine af_cons ?_)))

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

/-! ## Node words -/

omit [XHost] in
theorem tag_lt (v : NodeE) : ConLecheX86.Prove.Store.tagOf (.e v) < 256 := by
  cases v <;> simp [ConLecheX86.Prove.Store.tagOf]

omit [XHost] in
/-- The low byte of the header word of a viewed node is its tag. -/
theorem tag_hdr {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v) : (img.us.getD h 0#32).setWidth 8 = BitVec.ofNat 8 (ConLecheX86.Prove.Store.tagOf (.e v)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (tag_lt v)]
  exact ConLecheX86.F2.Roots.ViewE.tag_word2 hok.arena hv

end ConLecheX86.F2.Prove.F11.Rapp.GoM
