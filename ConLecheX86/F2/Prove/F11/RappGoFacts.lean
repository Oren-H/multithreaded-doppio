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

open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells Place IsPlace wnWords oWn numW)
open ConLecheX86.F2.Prove.Walk.Wn (keyP)
open ConLecheX86.F2.Prove.Walk.Wn.Key (putK)
open ConLecheX86.Hand.Kept.WkTab (WkAcc WkSt WkOK)

variable [XHost]

/-! ## The ghost state -/

omit [XHost] in
/-- `Grow` composes. -/
theorem grow_tr {a b c : StoreImg2} (h1 : Grow2 a b) (h2 : Grow2 b c) : Grow2 a c := ConLecheX86.Prove.Store.Grow2.comp h1 h2

omit [XHost] in
theorem RappP.mono {names : List Handle} {us : Handle} {n : Nat} {st st' : Store} (hwf : st.WF) (hx : Ext st st')
    (hwf' : st'.WF) {e d : Nat} {res : BitVec 32} (h : RappP names us n st e d res) :
    RappP names us n st' e d res :=
  ConLecheX86.F2.Prove.F11.Replace.StableA.mono names us 0 n h hwf hx hwf'

/-- The entry's ghost state is OK. -/
theorem GS.OK.ofA {V : Tables2} {dm dd : Nat} {x : PA V} {t : MachineData} (hE : PEntry dm dd x t)
    (hacc : PAcc x t) : ConLecheX86.F2.Prove.F11.Rapp.GoM.GS.OK x t.regs.r14.toBitVec (ConLecheX86.F2.Prove.F11.Rapp.GoM.GS.ofA x) :=
  ⟨hE.1, hE.2.1, hacc.2.1, Grow2.refl _, Ext.refl _, hE.2.2.2.2.2.2.2.1, rfl, hE.2.2.2.2.2.2.2.2.1⟩

theorem GS.OK.after_go {V : Tables2} {x : PA V} {S : BitVec 64} {g : GS V} (hg : ConLecheX86.F2.Prove.F11.Rapp.GoM.GS.OK x S g)
    {h r : Nat} {st' : Store} {img' : StoreImg2} {vi' : V.Img} {ws' : NumSt}
    (hd : (g.st.decodeE h).isSome) (hrun : rapp x.names x.us 0 x.n h g.st = some (r, st'))
    (hp : PAfter S (ConLecheX86.F2.Prove.F11.Rapp.GoM.PA.sub x g) st' img' vi' ws') :
    ConLecheX86.F2.Prove.F11.Rapp.GoM.GS.OK x S ⟨st', img', vi', ws'⟩ ∧ (st'.decodeE r).isSome ∧ Ext g.st st' := by
  obtain ⟨hok, hvok, hvacc, hgr, hmemo, hol, hmk⟩ := hp
  have hG := rapp_grows x.names x.us 0 x.n h g.st r st' hg.img.wf hd hrun
  exact ⟨⟨hok, hvok, hvacc, grow_tr hg.grow hgr, Ext.trans hg.ext hG.2.1, hmemo, hol.trans hg.old, hmk⟩, hG.2.2, hG.2.1⟩

omit [XHost] in
theorem GS.OK.after_mk {V : Tables2} {x : PA V} {S : BitVec 64} {g : GS V} (hg : ConLecheX86.F2.Prove.F11.Rapp.GoM.GS.OK x S g)
    {st' : Store} {img' : StoreImg2} {vi' : V.Img} (hx : Ext g.st st') (hok : StoreImgOK2 st' img')
    (hvok : V.ok st' img' vi') (hvacc : V.acc S vi') (hgr : Grow2 g.img img') :
    ConLecheX86.F2.Prove.F11.Rapp.GoM.GS.OK x S ⟨st', img', vi', g.ws⟩ :=
  ⟨hok, hvok, hvacc, grow_tr hg.grow hgr, Ext.trans hg.ext hx,
    hg.memo.mono (ConLecheX86.F2.Prove.Walk.Wn.Key.Says.mono fun _ _ _ hq => RappP.mono hg.img.wf hx hok.wf hq), hg.old, hg.mark⟩

/-! ## The put -/

def GS.put {V : Tables2} (x : PA V) (t : MachineData) (g : GS V) (r : Nat) : NumSt := putK g.ws x.pl (keyA x t) (BitVec.ofNat 32 r)

theorem put_facts {V : Tables2} {x : PA V} {t : MachineData} {r : Nat} {g : GS V} {S : BitVec 64}
    (hiok : StoreImgOK2 x.st x.img) (hh32 : hOf t < 2 ^ 32) (hpl : IsPlace x.pl)
    (hrun : rapp x.names x.us 0 x.n (hOf t) x.st = some (r, g.st)) (hr32 : r < 2 ^ 32) (hg : ConLecheX86.F2.Prove.F11.Rapp.GoM.GS.OK x S g) :
    RappM x.names x.us x.n g.st x.num (GS.put x t g r) ∧ (GS.put x t g r).old = x.nst.old ∧ (GS.put x t g r).wk.mark = x.mark := by
  have hN := hg.memo.lt
  have hN1 := hg.memo.pos
  refine ⟨hg.memo.put hpl (ConLecheX86.F2.Prove.Walk.Wn.keyP_of hh32 (Nat.zero_le _) hN1 hN) (ConLecheX86.F2.Prove.Walk.Wn.Key.Says.mkP hh32 (Nat.zero_le _) hN1 hN ?_), (ConLecheX86.F2.Prove.Walk.Wn.Key.putK_old _ _ _ _).trans hg.old, (ConLecheX86.F2.Prove.Walk.Wn.Key.putK_mark _ _ _ _).trans hg.mark⟩
  have hres : (BitVec.ofNat 32 r).toNat = r := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hr32
  show rapp x.names x.us 0 x.n (hOf t) g.st = some ((BitVec.ofNat 32 r).toNat, g.st)
  rw [hres]
  exact ConLecheX86.F2.Prove.F11.Replace.StableA.self x.names x.us 0 x.n hiok.wf hrun

omit [XHost] in
theorem keyA_node {V : Tables2} {x : PA V} {t : MachineData} (hh32 : hOf t < 2 ^ 32) (hN1 : 1 ≤ x.num) (hN : x.num < 2 ^ 16) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (keyA x t)) = t.regs.rdi.toBitVec := by
  rw [ConLecheX86.F2.Prove.Walk.Wn.keyP_node hh32 (Nat.zero_le _) hN1 hN]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  simp only [hOf] at hh32 ⊢
  lia

/-! ## The stack -/

omit [XHost] in
/-- **The reservation as a compound frame**: the words h and the slot address, the scratch word (two u32
regions), the callees' return cell and the `dd - 32` bytes below it. -/
theorem frame3 (r : BitVec 64) {dd : Nat} (h32 : 32 ≤ dd) (hd : dd < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 dd) dd =
      memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 24#64) 4 ∗ (memRegion (r - 20#64) 4 ∗
        (memRegion (r - 32#64) 8 ∗ memRegion (r - 32#64 - BitVec.ofNat 64 (dd - 32)) (dd - 32))))) := by
  rw [region_top_split (n := 8) (by lia) hd, show r - BitVec.ofNat 64 8 = r - 8#64 from rfl,
    region_top_split (r := r - 8#64) (n := 8) (by lia) (by lia), show r - 8#64 - BitVec.ofNat 64 8 = r - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    region_top_split (r := r - 16#64) (n := 8) (by lia) (by lia), show r - 16#64 - BitVec.ofNat 64 8 = r - 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    region_top_split (r := r - 24#64) (n := 8) (by lia) (by lia), show r - 24#64 - BitVec.ofNat 64 8 = r - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show dd - 8 - 8 - 8 - 8 = dd - 32 by lia]
  have hs := memRegion_split (r - 24#64) 4 4 (by decide)
  rw [show r - 24#64 + BitVec.ofNat 64 4 = r - 20#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hs
  rw [show memRegion (r - 24#64) 8 = memRegion (r - 24#64) 4 ∗ memRegion (r - 20#64) 4 from hs]
  simp only [sepConj_assoc]

omit [XHost] in
/-- **The reservation with one word pushed** (the const arm): h, the callees' return cell, the `dd - 16` bytes
below it. -/
theorem frame1 (r : BitVec 64) {dd : Nat} (h16 : 16 ≤ dd) (hd : dd < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 dd) dd =
      memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ memRegion (r - 16#64 - BitVec.ofNat 64 (dd - 16)) (dd - 16)) := by
  rw [region_top_split (n := 8) (by lia) hd, show r - BitVec.ofNat 64 8 = r - 8#64 from rfl,
    region_top_split (r := r - 8#64) (n := 8) (by lia) (by lia), show r - 8#64 - BitVec.ofNat 64 8 = r - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show dd - 8 - 8 = dd - 16 by lia]

/-- The top `n` bytes of a reservation and the return cell above them are readable and writable. -/
theorem stack_top {dd n : Nat} {r : BitVec 64} (h : StackAt dd r) (hn : n ≤ dd) :
    RdOK (r - BitVec.ofNat 64 n) (n + 8) ∧ WrOK (r - BitVec.ofNat 64 n) (n + 8) := by
  have key : ∀ j, j < n + 8 → ((r - BitVec.ofNat 64 dd).toNat + (dd - n + j)) % 2 ^ 64 =
      ((r - BitVec.ofNat 64 n).toNat + j) % 2 ^ 64 := by
    intro j _
    have := r.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    lia
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · have := h.1 (dd - n + j) (by lia); rwa [key j hj] at this
  · have := h.2 (dd - n + j) (by lia); rwa [key j hj] at this

/-- A callee's stack `f` bytes below the entry's (`D + f ≤ dd`). -/
theorem stk_below {dd D f : Nat} {r : BitVec 64} (h : StackAt dd r) (hD : D + f ≤ dd) :
    StackAt D (r - BitVec.ofNat 64 f) := by
  have hr := r.isLt
  have key : ∀ j, j < D + 8 → ((r - BitVec.ofNat 64 dd).toNat + (dd - f - D + j)) % 2 ^ 64 =
      ((r - BitVec.ofNat 64 f - BitVec.ofNat 64 D).toNat + j) % 2 ^ 64 := by
    intro j _
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    lia
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · have := h.1 (dd - f - D + j) (by lia); rwa [key j hj] at this
  · have := h.2 (dd - f - D + j) (by lia); rwa [key j hj] at this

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
    RappOut V dm dd x R ra t ⟨st, a⟩ :=
  Or.inl (Or.inr ⟨h, SepProp.Satisfies.mono hP hm⟩)

/-- **The post of the walk** from the ghost values, the facts and the cells. -/
theorem post_of {V : Tables2} {dm dd : Nat} {x : PA V} {t st : MachineData} (st' : Store) (img' : StoreImg2)
    (vi' : V.Img) (ws' : NumSt)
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
    RappOut V dm dd x R ra t ⟨st, ra⟩ := by
  refine Or.inl (Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩)
  apply sysv_ret_mem hdd
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.entails_refl _)) hm

section Left

variable {names : List Handle} {us : Handle} {n : Nat} {h a b c a' b' : Handle} {st st1 st2 stp : Store}

omit [XHost] in
theorem _root_.ConLecheX86.F2.Prove.F11.Rapp.RappLeft.refl (hwf : st.WF) : RappLeft names us n h st st := ⟨hwf, Ext.refl _, rfl⟩

omit [XHost] in
theorem again (hwf : st.WF) (h1 : rapp names us 0 n a st = some (a', st1)) :
    st1.WF ∧ Ext st st1 ∧ ∀ stp : Store, stp.WF → Ext st1 stp → rapp names us 0 n a stp = some (a', stp) :=
  have g := rapp_grows names us 0 n a st a' st1 hwf (isSome_of_rapp names us 0 n hwf h1) h1
  ⟨g.1, g.2.1, fun _ hw hx => StableA.of_run names us 0 n hwf h1 hx hw⟩

omit [XHost] in
theorem left_one {K : Handle → NodeE} (hr : ∀ stp : Store, stp.WF → Ext st stp → rapp names us 0 n h stp = desc1 (rapp names us 0 n) K a stp) (hwf : st.WF) (hl : RappLeft names us n a st stp) :
    RappLeft names us n h st stp :=
  ⟨hl.wf, hl.ext, by rw [hr _ hl.wf hl.ext, hr _ hwf (Ext.refl _)]; simp only [desc1, hl.run]⟩

omit [XHost] in
theorem left_two1 {K : Handle → Handle → NodeE} (hr : ∀ stp : Store, stp.WF → Ext st stp → rapp names us 0 n h stp = desc2 (rapp names us 0 n) K a b stp) (hwf : st.WF)
    (hl : RappLeft names us n a st stp) : RappLeft names us n h st stp :=
  ⟨hl.wf, hl.ext, by rw [hr _ hl.wf hl.ext, hr _ hwf (Ext.refl _)]; simp only [desc2, hl.run]⟩

omit [XHost] in
theorem left_two2 {K : Handle → Handle → NodeE} (hr : ∀ stp : Store, stp.WF → Ext st stp → rapp names us 0 n h stp = desc2 (rapp names us 0 n) K a b stp) (hwf : st.WF)
    (h1 : rapp names us 0 n a st = some (a', st1)) (hl : RappLeft names us n b st1 stp) : RappLeft names us n h st stp := by
  obtain ⟨-, hx1, e1⟩ := again hwf h1
  refine ⟨hl.wf, hx1.trans hl.ext, ?_⟩
  rw [hr _ hl.wf (hx1.trans hl.ext), hr _ hwf (Ext.refl _)]
  simp only [desc2, e1 _ hl.wf hl.ext, h1, hl.run]

omit [XHost] in
theorem left_three1 {K : Handle → Handle → Handle → NodeE} (hr : ∀ stp : Store, stp.WF → Ext st stp → rapp names us 0 n h stp = desc3 (rapp names us 0 n) K a b c stp) (hwf : st.WF)
    (hl : RappLeft names us n a st stp) : RappLeft names us n h st stp :=
  ⟨hl.wf, hl.ext, by rw [hr _ hl.wf hl.ext, hr _ hwf (Ext.refl _)]; simp only [desc3, hl.run]⟩

omit [XHost] in
theorem left_three2 {K : Handle → Handle → Handle → NodeE} (hr : ∀ stp : Store, stp.WF → Ext st stp → rapp names us 0 n h stp = desc3 (rapp names us 0 n) K a b c stp) (hwf : st.WF)
    (h1 : rapp names us 0 n a st = some (a', st1)) (hl : RappLeft names us n b st1 stp) : RappLeft names us n h st stp := by
  obtain ⟨-, hx1, e1⟩ := again hwf h1
  refine ⟨hl.wf, hx1.trans hl.ext, ?_⟩
  rw [hr _ hl.wf (hx1.trans hl.ext), hr _ hwf (Ext.refl _)]
  simp only [desc3, e1 _ hl.wf hl.ext, h1, hl.run]

omit [XHost] in
theorem left_three3 {K : Handle → Handle → Handle → NodeE} (hr : ∀ stp : Store, stp.WF → Ext st stp → rapp names us 0 n h stp = desc3 (rapp names us 0 n) K a b c stp) (hwf : st.WF)
    (h1 : rapp names us 0 n a st = some (a', st1)) (h2 : rapp names us 0 n b st1 = some (b', st2)) (hl : RappLeft names us n c st2 stp) : RappLeft names us n h st stp := by
  obtain ⟨hwf1, hx1, e1⟩ := again hwf h1
  obtain ⟨-, hx2, e2⟩ := again hwf1 h2
  refine ⟨hl.wf, hx1.trans (hx2.trans hl.ext), ?_⟩
  rw [hr _ hl.wf (hx1.trans (hx2.trans hl.ext)), hr _ hwf (Ext.refl _)]
  simp only [desc3, e1 _ hl.wf (hx2.trans hl.ext), h1, e2 _ hl.wf hl.ext, h2, hl.run]

end Left

omit [XHost] in
theorem cell32_region (a : BitVec 64) (v : BitVec 32) : (a ↦₃₂ v) ⊢ memRegion a 4 := by
  have h := pointsToBytes_memRegion a (bytesW .W32 v)
  rw [← ptsW_eq] at h; simp only [bytesW_length, Width.bytes] at h; exact h

omit [XHost] in
theorem frame3_area {r q : BitVec 64} {dd : Nat} (hq : r = q + 24#64) (h32 : 32 ≤ dd) (hd : dd < 2 ^ 64) {ra k sl a : BitVec 64} {A B C R : SepProp} (hA : A ⊢ memRegion q 4)
    (hB : B ⊢ memRegion (q + 4#64) 4) :
    ((q - 8#64) ↦₆₄ a) ∗ (memRegion (q - 8#64 - BitVec.ofNat 64 (dd - 32)) (dd - 32) ∗ (C ∗ (((q + 24#64) ↦₆₄ ra) ∗ (((q + 16#64) ↦₆₄ k) ∗ (((q + 8#64) ↦₆₄ sl) ∗ (A ∗ (B ∗ R)))))))
      ⊢ (r ↦₆₄ ra) ∗ (memRegion (r - BitVec.ofNat 64 dd) dd ∗ (C ∗ R)) := by
  subst hq
  rw [frame3 (q + 24#64) h32 hd, show q + 24#64 - 8#64 = q + 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show q + 24#64 - 16#64 = q + 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show q + 24#64 - 24#64 = q by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show q + 24#64 - 20#64 = q + 4#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show q + 24#64 - 32#64 = q - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  refine SepProp.entails_trans (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono hA (sepConj_mono_left hB)))))))) ?_
  generalize memRegion (q - 8#64 - BitVec.ofNat 64 (dd - 32)) (dd - 32) = M
  exact Entails.of_eq (by ac_rfl)

theorem go_left {V : Tables2} {dm dd : Nat} {x : PA V} {R : SepProp} {ra ra' : Int64} {t t' : MachineData} {s : MachineState} {g : GS V} {q k sl : BitVec 64} {A B : SepProp} {c : Nat}
    (h : RappFull (dd - 32) (PA.sub x g) (((q + 24#64) ↦₆₄ ra.toBitVec) ∗ (((q + 16#64) ↦₆₄ k) ∗ (((q + 8#64) ↦₆₄ sl) ∗ (A ∗ (B ∗ R))))) ra' t' s)
    (h32 : 32 ≤ dd) (hd : dd < 2 ^ 64) (hg : GS.OK x t.regs.r14.toBitVec g) (hq : t.regs.rsp.toBitVec = q + 24#64) (hsp : t'.regs.rsp.toBitVec = q - 8#64) (hbx : t'.regs.rbx = t.regs.rbx)
    (h14 : t'.regs.r14 = t.regs.r14) (h15 : t'.regs.r15 = t.regs.r15) (hA : A ⊢ memRegion q 4) (hB : B ⊢ memRegion (q + 4#64) 4) (hc : t'.regs.rdi.toBitVec.toNat = c)
    (hl : ∀ stp, RappLeft x.names x.us x.n c g.st stp → RappLeft x.names x.us x.n (hOf t) x.st stp) : RappOut V dm dd x R ra t s := by
  obtain ⟨h1, h2, h3, h4, st', img', vi', ws', ⟨p1, p2, p3, p4, p5, p6, p7⟩, hlf, hm⟩ := h
  rw [hsp, hbx, h14, h15] at hm
  rw [h14] at p3
  rw [hc] at hlf
  exact Or.inr ⟨h1, h2.trans h14, h3.trans h15, h4, st', img', vi', ws', ⟨p1, p2, p3, grow_tr hg.grow p4, p5, p6.trans hg.old, p7⟩, hl _ hlf, Satisfies.mono (frame3_area hq h32 hd hA hB) hm⟩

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
