import ConLecheX86.F2.FlushCone.Cap16.PromoteLList
import ConLecheX86.F2.FlushCone.Cap16.PromoteGoTable2
import ConLecheX86.F2.FlushCone.Cap16.ScratchCarry
import ConLecheX86.F2.FlushCone.Cap16.PromoteCode2
import ConLecheX86.F2.FlushCone.Cap16.PartPromoteGo2
import ConLecheX86.F2.Flush.TiledS2Flush
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.GateKeep
import ConLecheX86.F2.Prove.Env.Push
import ConLecheX86.F2.Prove.Env.PushLemmas
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.FlushCone.Cap16.PromoteLeafHelpCZ
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.F2.FlushCone.Cap16.PromoteLListArm
import ConLecheX86.F2.FlushCone.Cap16.PromoteLListFold
import ConLecheX86.F2.FlushCone.Cap16.PromoteGoMakers
import ConLecheX86.F2.FlushCone.Cap16.PromoteGoEntry2
import ConLecheX86.F2.Roots.FlushCone.Cap16.PromoteLList
import ConLecheX86.F2.Flush.PromoteStmt

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.F5c (StackFit)

namespace ConLecheX86.F2.Prove.Cap16.LList120
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.LList120

open ConLecheX86.F2.Prove.Cap16.GoTable
open_if_ns ConLecheX86.F2.Prove.Cap16

variable [XHost]

omit [XHost] in
/-- The next 4-byte cell of the buffer's unwritten tail. -/
theorem peel4 (a : BitVec 64) (i b : Nat) (h : 4 * i + 4 ≤ b) (hb : b < 2 ^ 62) :
    memRegion (a + BitVec.ofNat 64 (4 * i)) (b - 4 * i) =
      memRegion (a + BitVec.ofNat 64 (4 * i)) 4 ∗
        memRegion (a + BitVec.ofNat 64 (4 * (i + 1))) (b - 4 * (i + 1)) := by
  rw [show b - 4 * i = 4 + (b - 4 * (i + 1)) by lia, memRegion_split _ 4 _ (by lia)]
  have ea : a + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 4 = a + BitVec.ofNat 64 (4 * (i + 1)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  rw [ea]

omit [XHost] in
theorem pts32_region (a : BitVec 64) (v : BitVec 32) : (a ↦₃₂ v) ⊢ memRegion a 4 := by
  have h := pointsToBytes_memRegion a (bytesW .W32 v)
  rw [← ptsW_eq] at h; simp only [bytesW_length, Width.bytes] at h; exact h

omit [XHost] in
theorem words32_region : ∀ (vs : List (BitVec 32)) (a : BitVec 64), 4 * vs.length ≤ 2 ^ 64 →
    ConLecheX86.Prove.Store.pointsToWords32 a vs ⊢ memRegion a (4 * vs.length)
  | [], a, _ => by
    rw [ConLecheX86.Prove.Store.pointsToWords32_nil, List.length_nil, Nat.mul_zero, memRegion_zero]
    exact SepProp.entails_refl _
  | v :: vs, a, h => by
    rw [ConLecheX86.Prove.Store.pointsToWords32_cons, List.length_cons,
      show 4 * (vs.length + 1) = 4 + 4 * vs.length by lia,
      memRegion_split a 4 (4 * vs.length) (by simp only [List.length_cons] at h; lia)]
    exact SepProp.sepConj_mono (pts32_region a v)
      (words32_region vs (a + 4#64) (by simp only [List.length_cons] at h; lia))

omit [XHost] in
theorem grow_trans {a b c : StoreImg2} (h1 : Grow2 a b) (h2 : Grow2 b c) : Grow2 a c := ConLecheX86.Prove.Store.Grow2.comp h1 h2

omit [XHost] in
theorem any_absorb' {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm
  exact Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

omit [XHost] in
theorem sat_open3 {α β γ : Type} {A B F : SepProp} {φ : α → β → γ → Prop} {C : α → β → γ → SepProp}
    {m : Mem 64} (hm : m ⊨ A ∗ B ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ F)) :
    ∃ a b c, φ a b c ∧ m ⊨ A ∗ B ∗ (C a b c ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, b, c, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a b c⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, b, c, hh.1, h, hh.2, hk⟩

theorem wpS_open3 {α β γ : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {φ : α → β → γ → Prop} {C : α → β → γ → SepProp}
    (h : ∀ a b c, φ a b c → wpS p Q E s (Satisfies (A ∗ B ∗ (C a b c ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ F))) :=
  fun m hm => let ⟨a, b, c, hφ, hm'⟩ := sat_open3 hm; h a b c hφ m hm'

omit [XHost] in
/-- The element read: byte `4 h + 16 + 4 i` of the arena, one 32-bit unit (`h + 4 + i`), is the list's
`us[i]`. -/
theorem ls_elem' {vs : List (BitVec 32)} {h : Nat} {us : List Nat} (hf : FieldsOK2 vs h (.ls us))
    {i : Nat} (hi : i < us.length) :
    (vs.getD ((4 * h + 16 + 4 * i) / 4) 0#32).toNat = us[i] := by
  rw [show (4 * h + 16 + 4 * i) / 4 = h + 4 + i by lia]
  exact hf.2 i hi

omit [XHost] in
theorem take_succ_get (l : List Nat) (i : Nat) (hi : i < l.length) : l.take (i + 1) = l.take i ++ [l[i]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi]; rfl

theorem wpS_rbp {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {M : DataMem → Prop} {v : BitVec 64} (h : s.regs.rbp.toBitVec = v)
    (hw : wpS p Q E { s with regs := { s.regs with rbp := UInt64.ofBitVec v } } M) : wpS p Q E s M := by
  subst h; exact hw

theorem wpS_r12 {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {M : DataMem → Prop} {v : BitVec 64} (h : s.regs.r12.toBitVec = v)
    (hw : wpS p Q E { s with regs := { s.regs with r12 := UInt64.ofBitVec v } } M) : wpS p Q E s M := by
  subst h; exact hw

theorem wpS_r13 {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {M : DataMem → Prop} {v : BitVec 64} (h : s.regs.r13.toBitVec = v)
    (hw : wpS p Q E { s with regs := { s.regs with r13 := UInt64.ofBitVec v } } M) : wpS p Q E s M := by
  subst h; exact hw

omit [XHost] in
theorem wds_region {P Q : SepProp} {a : BitVec 64} {ws : List (BitVec 32)} (hl : 4 * ws.length ≤ 2 ^ 64)
    (h : P ⊢ ConLecheX86.Prove.Store.pointsToWords32 a ws ∗ Q) : P ⊢ memRegion a (4 * ws.length) ∗ Q :=
  SepProp.entails_trans h (sepConj_mono_left (words32_region ws a hl))

omit [XHost] in
/-- What `st_mk_llist` asks of the promoted run: every element reads as a level. -/
theorem ll_need {st : Store} {ws : List (BitVec 32)} {lus : List ConLeche.Level}
    (h : st.decodeLList (ws.map (·.toNat)) = some lus) : ∀ w ∈ ws, (st.decodeL w.toNat).isSome := by
  have h0 := ConLecheX86.Link.decodeLList_isSome st (ws.map (·.toNat))
  rw [h] at h0
  intro w hw
  exact List.all_eq_true.mp h0.symm _ (List.mem_map_of_mem hw)

omit [XHost] in
/-- **What the arm hands to `out`**. -/
theorem goDone_intro' {V : Tables2} {x : GoArgs V} {t s : MachineData} {st' : Store} {img' : StoreImg2}
    {vi' : V.Img} {sus' : List (BitVec 32)}
    (hφ : Promoted x.src x.st st' x.sb t.regs.rdi.toBitVec.toNat s.regs.rax.toBitVec.toNat ∧ StoreImgOK2 st' img' ∧
      V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧ LitResOK st' x.lr ∧
      ScratchOK x.src img'.us x.old ∧ SrcAgree x.src st' x.sb ∧ st'.decl = x.st.decl ∧
      (∀ (h : Handle) (v : NodeN), st'.node? h = some (.n v) → x.st.node? h = none →
        F2.Prove.Env.nw img'.us h = 0) ∧
      ConLecheX86.F2.Flush.Promote.CacheZero2 st' img'.us x.st.top ∧ ConLecheX86.Model.Store.PadsOK2 st' img'.us ∧
      Moved.Marks x.src st' x.img.limit x.sb x.old sus' ∧ Moved.KeepFrom x.img.limit (t.regs.rdi.toBitVec.toNat + 2) x.sus sus') :
    ({ x with sus := sus' } : GoArgs V).cells t.regs.r15.toBitVec t.regs.r14.toBitVec img' vi' (t.regs.rsp.toBitVec - 8#64) ⊢ GoDone x t s :=
  fun h hp => ⟨st', img', vi', sus', (pure_intro hφ) h hp⟩

omit [XHost] in
theorem cz_internLsC2 {st1 st2 : Store} {img1 img2 : StoreImg2} {us : List Handle} {h' : Handle} {P : Nat}
    (hi : st1.internLsC2 us = some (h', st2)) (hwf1 : st1.WF) (hok1 : StoreImgOK2 st1 img1)
    (hgr : Grow2 img1 img2) (h1 : ConLecheX86.F2.Flush.Promote.CacheZero2 st1 img1.us P) :
    ConLecheX86.F2.Flush.Promote.CacheZero2 st2 img2.us P := by
  have h1' := GoLeafArms.cz_old hwf1 hok1 hgr h1
  have hback : ∀ (h : Handle) (w : Node), st2.node? h = some w → (∀ l, w ≠ .ls l) → st1.node? h = some w := by
    intro h w hn hw
    rcases Store.internC2_cases hi with ⟨-, ⟨-, rfl⟩ | ⟨-, -, -, rfl⟩⟩ | ⟨-, -, -, -, rfl⟩
    · exact hn
    · rw [Store.hitSt_node?] at hn; exact hn
    · rw [ConLecheX86.Link.addNode2_node?] at hn
      split at hn
      · cases hn; exact absurd rfl (hw _)
      · exact hn
  intro h hP _
  refine ⟨fun hk => ?_, fun hk => ?_⟩
  · have hk1 : (∃ e, st1.node? h = some (.e e) ∧ (Node.e e).small = false) ∨ (∃ l, st1.node? h = some (.l l)) ∨
        (∃ v, st1.node? h = some (.n v)) := by
      rcases hk with ⟨e, he, hs⟩ | ⟨l, hl⟩ | ⟨v, hv⟩
      · exact Or.inl ⟨e, hback _ _ he (fun _ hc => by cases hc), hs⟩
      · exact Or.inr (Or.inl ⟨l, hback _ _ hl (fun _ hc => by cases hc)⟩)
      · exact Or.inr (Or.inr ⟨v, hback _ _ hv (fun _ hc => by cases hc)⟩)
    have hlt : h < st1.top := by have := GoLeafArms.cz_below2 hok1.wf2 hk1; lia
    exact (h1' h hP hlt).1 hk1
  · obtain ⟨n, us0, hc⟩ := hk
    have hc1 := hback _ _ hc (fun _ he => by cases he)
    have hlt : h < st1.top := by have := GoLeafArms.cz_below3 hok1.wf2 hc1; lia
    exact (h1' h hP hlt).2 ⟨n, us0, hc1⟩

set_option maxHeartbeats 4000000 in
theorem r_llist {V : Tables2} {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Cap16.GoTable.code k) (n nw : Nat) (L : LoopCuts V)
    (hL : L.preL = (lcuts V (n + 1)).preL) (hM : L.memL = (lcuts V (n + 1)).memL)
    (hkid : (kidBelow V n).Meets 0 (Kraken.Labels.label! "cap_promote_kid")) (hmk : Makers V) (hnw : 2 ^ 32 ≤ nw)
    (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat) :
    (cuts V (n + 1) nw L x R ra t).Region ((goBelow V (n + 1)).Outcome 0 x R ra t) (.llist i) := by
  xenter hk
  rw [hL] at hpre
  obtain ⟨hsp, hr13, hbp, hr12, hbx, h14, h15, hdf, hkept, hal, hargs, hacc, hrd, hvl, hik, hroom, hwh0⟩ := hpre
  obtain ⟨⟨hok0, hvok0, hwf0, hsb, hlr0, hscr0, hsa0, hlimsb, hdi32, hsbh, htop, hlive, hfit, hpz0, hma0⟩, hlt⟩ := id hargs
  obtain ⟨hsacc, hvacc0, harea, hscacc⟩ := id hacc
  rw [hM]
  show wpS _ _ _ _ (fun m => ∃ g : LG V, LFacts V x t i g ∧ m ⊨ LCells V x R ra t i g)
  refine wpS_ghost (fun g hg => ?_)
  obtain ⟨hpl, hwsl, hok, hvok, hvacc, hgrow, hlr, hscr, hsa, hdecl, hnwf, hczf, hpzf, hmag, hkeg⟩ := hg
  simp only [LCells, bufOf, kOf, ConLecheX86.F2.Prove.Cap16.GoArgs.cells, StoreCells2, ConLecheX86.Prove.F7.LimitCell,
    show O_SCR_BASE = 2048 from rfl]
  simp only [bufOf, kOf] at hsp hr13 hbp hik hroom
  generalize hus : elems x t.regs.rdi.toBitVec.toNat = us at hvl hik hroom hpl hsp hr13 hbp hwh0 ⊢
  have hnd : x.src.node? t.regs.rdi.toBitVec.toNat = some (.ls us) := ConLecheX86.Link.node?_of_viewLs hvl
  have hk32 := ls_len hscr0.1 hnd
  obtain ⟨hspan, hwl⟩ := ls_span hscr hmag.len hnd
  have hspan' := hspan
  have hwl' := hwl
  rw [List.length_append] at hspan' hwl'
  have hlen : g.img.us.length = x.img.us.length := hgrow.len
  have hlimg : x.img.limit = g.img.us.length := by rw [hok0.limit, ← hok0.arena.len, hlen]
  have hglw : g.img.limit = g.img.us.length := by rw [hok.limit, hok.arena.len]
  have hglim : g.img.limit = x.img.limit := hglw.trans hlimg.symm
  have hacc1 : StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec g.img := StoreAcc2.of_grow hsacc hgrow
  have hslg : g.sus.length = x.sus.length := hmag.len.trans hma0.len.symm
  have hscg : ScratchAcc t.regs.r15.toBitVec g.img.limit g.sus := by rw [hglim]; unfold ScratchAcc; rw [hslg]; exact hscacc
  have hBw : RdOK t.regs.r15.toBitVec (4 * (g.img.us ++ g.sus).length) := GoEntry.joinAcc hok hacc1 hscg
  have hle : x.img.limit ≤ t.regs.rdi.toBitVec.toNat := Nat.le_trans hlimsb hsbh
  have hSw : WrOK t.regs.r14.toBitVec 4096 := hacc1.1
  have hslack : x.lo.toNat + ConLecheX86.Prove.F7.cStackSlack ≤ x.lim.toNat := hfit.1
  have hsl : ConLecheX86.Prove.F7.cStackSlack = 331776 := rfl
  have hb1 : 4 * us.length ≤ bufSize us.length ∧ bufSize us.length ≤ 4 * us.length + 15 ∧
      bufSize us.length % 16 = 0 := by unfold bufSize; lia
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 64 + bufSize us.length) (by lia)
  refine wpS_rsp hsp (wpS_rbx hbx (wpS_r1415 h14 h15 (wpS_rbp hbp (wpS_r12 hr12 (wpS_r13 hr13 ?_)))))
  have hTr := t.regs.rsp.toBitVec.isLt
  have eB16 : (t.regs.rsp.toBitVec - 40#64 - BitVec.ofNat 64 (bufSize us.length) - 16#64).toNat =
      t.regs.rsp.toBitVec.toNat - 56 - bufSize us.length := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have eB24 : t.regs.rsp.toBitVec - 40#64 - BitVec.ofNat 64 (bufSize us.length) - 16#64 - 8#64 =
      t.regs.rsp.toBitVec - BitVec.ofNat 64 (64 + bufSize us.length) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  by_cases hi : i < us.length
  · obtain ⟨lus, -, hdl, helt⟩ := ls_elems hscr0.1 hvl
    have hF := ls_fields hscr hnd (hwh0.kid hle hkeg) hlimg.symm hle
    obtain ⟨hu1, hu2, hu3⟩ := helt _ (List.getElem_mem hi)
    have hu1' : @LT.lt Nat _ us[i] t.regs.rdi.toBitVec.toNat := hu1
    have hu2' : @LT.lt Nat _ us[i] x.src.top := hu2
    have hoff : (BitVec.ofNat 64 (4 * t.regs.rdi.toBitVec.toNat + 16) + BitVec.ofNat 64 i * 4#64).toNat =
        4 * t.regs.rdi.toBitVec.toNat + 16 + 4 * i := by
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; lia
    have hrdi : (BitVec.setWidth 64
        ((g.img.us ++ g.sus).getD ((BitVec.ofNat 64 (4 * t.regs.rdi.toBitVec.toNat + 16) +
          BitVec.ofNat 64 i * 4#64).toNat / 4) 0#32)).toNat = us[i] := by
      rw [hoff, BitVec.toNat_setWidth, ls_elem' hF hi]
      lia
    rw [peel4 _ i (bufSize us.length) (by lia) (by lia),
      area1 x.lo (t.regs.rsp.toBitVec - 40#64 - BitVec.ofNat 64 (bufSize us.length) - 16#64)
        (by rw [eB16]; lia),
      join_scr t.regs.r15.toBitVec g.img.us g.sus x.img.limit hlimg]
    xstep 4
    all_goals try (exfalso; rename_i hb; simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt,
      BitVec.toNat_ofNat] at hb; lia)
    have hea : ((t.regs.r15.toBitVec + BitVec.ofNat 64 (4 * t.regs.rdi.toBitVec.toNat + 16) + BitVec.ofNat 64 i * 4#64) + 0#64 -
        t.regs.r15.toBitVec).toNat = (BitVec.ofNat 64 (4 * t.regs.rdi.toBitVec.toNat + 16) + BitVec.ofNat 64 i * 4#64).toNat := by
      rw [BitVec.add_zero, BitVec.add_assoc, X86WP.bv_add_sub_cancel_left]
    refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_idx_disp
      (X86WP.Heap.MemRd.of_words32_in (a := t.regs.r15.toBitVec) (vs := g.img.us ++ g.sus)
        (by xent) hea (by rw [hoff]; lia) (by rw [hoff, List.length_append]; lia))
      (X86WP.RdOK.within hBw (Nat.le_trans (Nat.le_of_eq (congrArg (· + 4) (hea.trans hoff))) (by rw [List.length_append]; lia))))) WrM.reg32 ?_
    xnormt
    xcallHe hkid with (⟨x.src, x.old, g.sus, g.st, g.img, g.vi, x.sb, x.lim, x.lo, x.lr⟩ : GoArgs V) (frame := Fkid)
    case Fkid =>
      exact (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗
        ((t.regs.rsp.toBitVec - 40#64) ↦₆₄ t.regs.r13.toBitVec) ∗
        memRegion (t.regs.rsp.toBitVec - 40#64 - BitVec.ofNat 64 (bufSize us.length) + BitVec.ofNat 64 (4 * i)) 4 ∗
        memRegion (t.regs.rsp.toBitVec - 40#64 - BitVec.ofNat 64 (bufSize us.length) +
          BitVec.ofNat 64 (4 * (i + 1))) (bufSize us.length - 4 * (i + 1)) ∗
        ((t.regs.rsp.toBitVec - 40#64 - BitVec.ofNat 64 (bufSize us.length) - 8#64) ↦₆₄ 0#64) ∗
        ((t.regs.rsp.toBitVec - 40#64 - BitVec.ofNat 64 (bufSize us.length) - 16#64) ↦₆₄ BitVec.ofNat 64 i) ∗
        ConLecheX86.Prove.Store.pointsToWords32 (t.regs.rsp.toBitVec - 40#64 - BitVec.ofNat 64 (bufSize us.length))
          g.ws ∗ R
    case hd => lia
    case hmem =>
      simp only [kidBelow, kidC, goC, ConLecheX86.F2.Prove.Cap16.GoArgs.cells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
        UInt64.toBitVec_ofBitVec, StoreCells2, ConLecheX86.Prove.F7.LimitCell, show O_SCR_BASE = 2048 from rfl]
      rw [memRegion_zero, SepProp.emp_sepConj, join_scr _ g.img.us g.sus g.img.limit hglw]
      first
        | (rw [show t.regs.rsp.toBitVec - 40#64 - BitVec.ofNat 64 (bufSize us.length) - 16#64 - 8 =
              t.regs.rsp.toBitVec - 40#64 - BitVec.ofNat 64 (bufSize us.length) - 24#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
           xent)
    case hal =>
      first
        | (xnormt; rw [eB16]; lia)
    case hdf => first | xn hdf
    case hargs =>
      simp only [kidBelow, kidC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec]
      first
        | (refine ⟨⟨hok, hvok, hok.wf2, hsb, hlr, hscr, hsa, by rw [hglim]; exact hlimsb, ?_, fun _ => ⟨?_, ?_⟩,
             ⟨hfit.1, ?_⟩, hpzf, by rw [hglim]; exact hmag⟩, ?_⟩
           · rw [hrdi]; lia
           · rw [hrdi]; exact hu2
           · rw [hrdi]; exact hu3
           · show x.lo.toNat + 0 ≤ _
             have : (t.regs.rsp.toBitVec - 40#64 - BitVec.ofNat 64 (bufSize us.length) - 16#64 - 8).toNat =
                 t.regs.rsp.toBitVec.toNat - 64 - bufSize us.length := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
             rw [this]; lia
           · rw [hrdi]; lia)
    case hacc =>
      simp only [kidBelow, kidC, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
        UInt64.toBitVec_ofBitVec]
      first
        | (refine ⟨hacc1, hvacc, ?_, hscg⟩
           rw [show t.regs.rsp.toBitVec - 40#64 - BitVec.ofNat 64 (bufSize us.length) - 16#64 - 8 =
              t.regs.rsp.toBitVec - BitVec.ofNat 64 (64 + bufSize us.length) from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
           exact harea.below (by lia))
    case hstk =>
      simp only [Reg64s.get64, UInt64.toBitVec_ofBitVec]
      first
        | (rw [show t.regs.rsp.toBitVec - 40#64 - BitVec.ofNat 64 (bufSize us.length) - 16#64 - 8 =
              t.regs.rsp.toBitVec - BitVec.ofNat 64 (64 + bufSize us.length) from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
           refine (harea.below (n := 64 + bufSize us.length) (by lia)).guard (slack := 0) ?_
           have : (t.regs.rsp.toBitVec - BitVec.ofNat 64 (64 + bufSize us.length)).toNat =
               t.regs.rsp.toBitVec.toNat - (64 + bufSize us.length) := by
             simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
           rw [this]; lia)
    case hend =>
      first
        | (intro ra' a' s'' hends hm'
           have hg := GiveUpAt.trans (t := t) hends rfl rfl
             ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩
           exact Runs.done (Or.inl (Or.inr ⟨hg, any_absorb' (any_absorb' (any_absorb' (any_absorb'
             (any_absorb' (any_absorb' (any_absorb' (any_absorb' (any_absorb' (any_absorb'
             (any_absorb' hm'))))))))))⟩)))
    case hret =>
      intro s'' hres
      simp only [kidBelow, kidC]
      first
        | (refine Moved.wpS_open4 (fun st1 img1 vi1 sus1 hφ => ?_)
           simp only [ConLecheX86.F2.Prove.Cap16.GoArgs.cells, callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64,
             UInt64.toBitVec_ofBitVec] at hφ hres ⊢
           obtain ⟨hpw, hok1, hvok1, hvacc1, hgrow1, hlr1, hscr1, hsa1, hdecl1, hnw1, hcz1, hpz1, hma1, hke1⟩ := hφ
           rw [hglim] at hma1 hke1
           have hkk : Moved.KeepFrom x.img.limit t.regs.rdi.toBitVec.toNat g.sus sus1 := Moved.keep_kid hscr0.1 hke1 hrdi hu3 hlive hu1
           rw [hrdi] at hpw
           have hres' : s''.regs.rax.toBitVec.toNat < 2 ^ 32 := hres
           rw [memRegion_zero, SepProp.emp_sepConj,
             show t.regs.rsp.toBitVec - 40#64 - BitVec.ofNat 64 (bufSize us.length) + BitVec.ofNat 64 (4 * i) = t.regs.rsp.toBitVec - 40#64 - BitVec.ofNat 64 (bufSize us.length) + BitVec.ofNat 64 i * 4#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
           xrunH hk
           xcut (.llist (i + 1))
           case pre =>
             rw [hL]
             show LRegs V (n + 1) x t (i + 1) _
             simp only [LRegs, bufOf, kOf, hus]
             first
               | exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, hkept, hal, hargs,
                   hacc, hrd, hvl, by lia, by lia, hwh0⟩
           case mem =>
             rw [hM]
             refine ⟨⟨st1, img1, vi1, g.ws ++ [BitVec.setWidth 32 s''.regs.rax.toBitVec], sus1⟩,
               ⟨?_, by simp [hwsl], hok1, hvok1, hvacc1, grow_trans hgrow hgrow1, hlr1, hscr1, hsa1,
                 hdecl1.trans hdecl, nw_chain hok (ConLecheX86.F2.Prove.Cap16.LList120.PromotedW.ext hpw) hgrow1 hnwf hnw1,
                 ConLecheX86.F2.Prove.Cap16.GoLeafArms.cz_trans hok.wf hok hgrow1 hok1.wf (ConLecheX86.F2.Prove.Cap16.LList120.PromotedW.keeps hpw) hczf hcz1, hpz1, hma1, hkeg.trans hkk⟩, ?_⟩
             · rw [hus, take_succ_get us i hi, List.map_append]
               simp only [List.map_cons, List.map_nil]
               refine ConLecheX86.F2.Prove.Cap16.LList120.PromotedList.snoc hpl ?_
               have hv : (BitVec.setWidth 32 s''.regs.rax.toBitVec).toNat = s''.regs.rax.toBitVec.toNat := by
                 simp only [BitVec.toNat_setWidth]; lia
               rw [hv]; exact hpw
             · simp only [LCells, bufOf, kOf, hus, ConLecheX86.F2.Prove.Cap16.GoArgs.cells, StoreCells2, ConLecheX86.Prove.F7.LimitCell,
                 show O_SCR_BASE = 2048 from rfl, ConLecheX86.Prove.Store.pointsToWords32_append, hwsl,
                 ConLecheX86.Prove.Store.pointsToWords32_cons, ConLecheX86.Prove.Store.pointsToWords32_nil,
                 SepProp.sepConj_emp]
               rw [area1 x.lo (t.regs.rsp.toBitVec - 40#64 - BitVec.ofNat 64 (bufSize us.length) - 16#64) (by rw [eB16]; lia),
                 show BitVec.ofNat 64 (i + 1) = BitVec.ofNat 64 i + 1#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
                 show t.regs.rsp.toBitVec - 40#64 - BitVec.ofNat 64 (bufSize us.length) - 16#64 - 8#64 = t.regs.rsp.toBitVec - 40#64 - BitVec.ofNat 64 (bufSize us.length) - 24#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
               simp only [StoreCells2, ConLecheX86.Prove.F7.LimitCell, show O_SCR_BASE = 2048 from rfl] at hm
               rw [hglim] at hm
               rw [show t.regs.rsp.toBitVec - 40#64 - BitVec.ofNat 64 (bufSize us.length) + BitVec.ofNat 64 i * 4#64 = t.regs.rsp.toBitVec - 40#64 - BitVec.ofNat 64 (bufSize us.length) + BitVec.ofNat 64 (4 * i) from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hm
               first
                 | xsep hm
           case meas => simp only [ConLecheX86.Prove.Cap16.GoCuts.GoCut.meas]; lia)
  · have hiu : i = us.length := by lia
    have hpl' : PromotedList x.sb x.src x.st g.st us (List.map (fun x => x.toNat) g.ws) := by
      rw [hiu, List.take_of_length_le (Nat.le_refl _)] at hpl; exact hpl
    obtain ⟨lus, -, hdl, -⟩ := ls_elems hscr0.1 hvl
    have hdl' := ConLecheX86.F2.Prove.Cap16.LList120.PromotedList.levels hpl' hsa0 hdl
    have hT8 : x.lo.toNat + 64 + bufSize us.length ≤ t.regs.rsp.toBitVec.toNat := by lia
    have hbi : 4 * i ≤ bufSize us.length := by lia
    have hb62 : bufSize us.length < 2 ^ 62 := by lia
    have hw64 : 4 * g.ws.length ≤ 2 ^ 64 := by lia
    rw [area1 x.lo (t.regs.rsp.toBitVec - 40#64 - BitVec.ofNat 64 (bufSize us.length) - 16#64) (by rw [eB16]; lia)]
    xrunH hk
    all_goals try (exfalso; rename_i hb; simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at hb; lia)
    xcallHe (hmk.llist g.ws) with (⟨g.st, g.img, g.vi⟩ : MkArgs2 V) (frame := F)
    case F =>
      exact (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗
        ((t.regs.rsp.toBitVec - 40#64) ↦₆₄ t.regs.r13.toBitVec) ∗
        memRegion (t.regs.rsp.toBitVec - 40#64 - BitVec.ofNat 64 (bufSize us.length) + BitVec.ofNat 64 (4 * i)) (bufSize us.length - 4 * i) ∗
        ((t.regs.rsp.toBitVec - 40#64 - BitVec.ofNat 64 (bufSize us.length) - 8#64) ↦₆₄ 0#64) ∗ ((t.regs.rsp.toBitVec - 40#64 - BitVec.ofNat 64 (bufSize us.length) - 16#64) ↦₆₄ BitVec.ofNat 64 i) ∗
        ConLecheX86.F2.Flush.Promote.ScratchCells2 t.regs.r15.toBitVec x.img.limit g.sus ∗
        ((t.regs.r14.toBitVec + 2048#64) ↦₆₄ BitVec.ofNat 64 x.sb) ∗ LitCell t.regs.r14.toBitVec x.lr ∗
        ((t.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
        memRegion x.lo ((t.regs.rsp.toBitVec - 40#64 - BitVec.ofNat 64 (bufSize us.length) - 24#64).toNat - x.lo.toNat) ∗ R
    case hd => lia
    case hmem =>
      simp only [ConLecheX86.F2.Prove.Store.mkLListVC, mkVC2, StoreCells2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [memRegion_zero, SepProp.emp_sepConj]
      first
        | (rw [show t.regs.rsp.toBitVec - 40#64 - BitVec.ofNat 64 (bufSize us.length) - 16#64 - 8 = t.regs.rsp.toBitVec - 40#64 - BitVec.ofNat 64 (bufSize us.length) - 24#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
           xent)
    case hal =>
      first
        | (xnormt; rw [eB16]; lia)
    case hdf => first | xn hdf
    case hargs =>
      simp only [ConLecheX86.F2.Prove.Store.mkLListVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      first
        | (refine ⟨hok, hvok, ll_need hdl', ?_⟩
           show (BitVec.ofNat 64 us.length).toNat = g.ws.length
           rw [BitVec.toNat_ofNat]; lia)
    case hacc =>
      simp only [ConLecheX86.F2.Prove.Store.mkLListVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      first
        | (refine ⟨hacc1, hvacc, ?_⟩
           show RdOK (t.regs.rsp.toBitVec - 40#64 - BitVec.ofNat 64 (bufSize us.length)) (4 * g.ws.length)
           refine RdOK.within hsr ?_
           have e : (t.regs.rsp.toBitVec - 40#64 - BitVec.ofNat 64 (bufSize us.length) - (t.regs.rsp.toBitVec - BitVec.ofNat 64 (64 + bufSize us.length))).toNat = 24 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
           rw [e]; lia)
    case hstk =>
      simp only [Reg64s.get64]
      first
        | (rw [show t.regs.rsp.toBitVec - 40#64 - BitVec.ofNat 64 (bufSize us.length) - 16#64 - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 (64 + bufSize us.length) from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
           refine (harea.below (n := 64 + bufSize us.length) (by lia)).guard (slack := 0) ?_
           have : (t.regs.rsp.toBitVec - BitVec.ofNat 64 (64 + bufSize us.length)).toNat = t.regs.rsp.toBitVec.toNat - (64 + bufSize us.length) := by
             simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
           rw [this]; lia)
    case hend =>
      first
        | (intro ra' a' s'' hends hm'
           obtain ⟨hga, -, h14', h15', hdf', hk'⟩ := hends
           have hg0 : GiveUpAt _ a' s'' := ⟨by rw [hga]; exact GiveUp.exhausted, h14', h15', hdf', hk'⟩
           have hg := GiveUpAt.trans (t := t) hg0 rfl rfl
             ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩
           repeat (replace hm' := any_absorb' hm')
           exact Runs.done (Or.inl (Or.inr ⟨hg, hm'⟩)))
    case hret =>
      intro s3 _
      simp only [ConLecheX86.F2.Prove.Store.mkLListVC, mkVC2]
      refine wpS_open3 (fun st3 img3 vi3 hφ3 => ?_)
      obtain ⟨hmk3, hok3, hvok3, hva3, hgr3, -, hpk3⟩ := hφ3
      have hmk3' : g.st.internLsC2 (g.ws.map (·.toNat)) = some (s3.regs.rax.toBitVec.toNat, st3) := hmk3
      have hP : Promoted x.src x.st st3 x.sb t.regs.rdi.toBitVec.toNat s3.regs.rax.toBitVec.toNat :=
        llist_promoted hscr0.1 hwf0 hsa0 hvl hpl' hmk3'
      have hx3 : Store.Ext g.st st3 := internLs_extC2 hok.wf hmk3'
      have hscr3 : ScratchOK x.src img3.us x.old :=
        ConLecheX86.F2.Prove.Cap16.Scratch.scratch_carry hscr hok hsa (by rw [hglim]; exact hlimsb) hgr3
      have hsa3 : SrcAgree x.src st3 x.sb := srcAgree_ext' hsa hx3
      have hdecl3 : st3.decl = x.st.decl := (internLs_declC2 hmk3').trans hdecl
      have hnw3 : ∀ (h : Handle) (v : NodeN), st3.node? h = some (.n v) → x.st.node? h = none →
          F2.Prove.Env.nw img3.us h = 0 :=
        nw_chain hok hx3 hgr3 hnwf (fun h v hn hno => (internLs_no_nameC2 hmk3' hn hno).elim)
      have hcz3 : ConLecheX86.F2.Flush.Promote.CacheZero2 st3 img3.us x.st.top :=
        cz_internLsC2 hmk3' hok.wf hok hgr3 hczf
      have hpz3 : ConLecheX86.Model.Store.PadsOK2 st3 img3.us := hpk3 hpzf
      have hlr3 : LitResOK st3 x.lr := internLs_litRes hmk3' hlr
      have hma3 : Moved.Marks x.src st3 x.img.limit x.sb x.old g.sus := Moved.Marks.internC2 (v := Node.ls (g.ws.map fun w : BitVec 32 => w.toNat)) hok.wf hmk3' hmag
      have hrax : s3.regs.rax.toBitVec.toNat < 2 ^ 32 :=
        Nat.lt_of_lt_of_le hP.live (Nat.le_trans hP.wf.top_le hP.wf.cap_le)
      have hgr : Grow2 x.img img3 := grow_trans hgrow hgr3
      have hr9 : (BitVec.ofNat 64 us.length <<< 2 + 15#64 &&& 18446744073709551600#64) =
          BitVec.ofNat 64 (bufSize us.length) := by
        apply BitVec.eq_of_toNat_eq
        rw [frame_toNat hk32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
      simp only [StoreCells2, callEntry, Reg64s.get64, Reg64s.set64] at hva3 ⊢
      rw [memRegion_zero, SepProp.emp_sepConj]
      xstep 6
      simp only [hr9]
      refine wpS_rsp (v := t.regs.rsp.toBitVec - 40#64) ?_ ?_
      · first
          | (show BitVec.ofNat 64 (bufSize us.length) +
                (t.regs.rsp.toBitVec - 40#64 - BitVec.ofNat 64 (bufSize us.length)) = t.regs.rsp.toBitVec - 40#64
             rw [BitVec.add_comm, BitVec.sub_add_cancel])
      xrunH hk
      xcut ConLecheX86.Prove.Cap16.GoCuts.GoCut.out
      case pre =>
        refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hal, hargs, hacc, hrd, by lia⟩, ?_, ?_⟩
        · first | ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia) | (xnormt; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
        · first | rfl
        · first | rfl
        · first | rfl
        · first | rfl
        · first | rfl
        · first | rfl | assumption | xn hdf
        · first | exact hkept | xn hkept
        · first | exact hrax
        · first | exact hbx | rfl | (xnormt; first | exact hbx | rfl)
      case mem =>
        refine SepProp.Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
          (goDone_intro' ⟨hP, hok3, hvok3, hva3, hgr, hlr3, hscr3, hsa3, hdecl3, hnw3, hcz3, hpz3, hma3, hkeg.mono (Nat.le_add_right _ _)⟩)))) ?_
        simp only [ConLecheX86.F2.Prove.Cap16.GoArgs.cells, StoreCells2, ConLecheX86.Prove.F7.LimitCell, show O_SCR_BASE = 2048 from rfl]
        rw [out_fold x.lo t.regs.rsp.toBitVec (bufSize us.length) i hbi hb62 hT8]
        try rw [sub16_8''] at hm
        have hm7 := SepProp.Satisfies.mono (wds_region (a := t.regs.rsp.toBitVec - 40#64 - BitVec.ofNat 64 (bufSize us.length)) (ws := g.ws) hw64 (by xent)) hm
        rw [hwsl] at hm7
        first
          | xsep hm7
      case meas => simp only [ConLecheX86.Prove.Cap16.GoCuts.GoCut.meas]; lia

end ConLecheX86.F2.Prove.Cap16.LList120
