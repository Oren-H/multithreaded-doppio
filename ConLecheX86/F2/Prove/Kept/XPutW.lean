import ConLecheX86.F2.Prove.Kept.XPutWFull
import ConLecheX86.F2.Prove.Kept.XPut
import ConLecheX86.Prove.Kept.Tail
import X86WP.Mech.Conseq

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept
open ConLecheX86.F2.Prove.Kept.KrFarX
open ConLecheX86.F2.Prove.Kept.Fresh (fCells)
open ConLecheX86.F2.Prove.Kept.TypePut (FreshOK)
open ConLecheX86.F2.Prove.Kept.XPut (Args PostN xAfterN lAfterN xPutNC)
open ConLecheX86.F2.Prove.Kept.SecondX (x2PutC)
open ConLecheX86.Prove.Exit (GiveUpAt)

namespace ConLecheX86.F2.Prove.Kept.XPutW

structure ArgsW extends Args where
  n : BitVec 64

def Straight (x : ArgsW) : Prop := x.e = false ∧ nres x.fx.img.us x.h = false

instance (x : ArgsW) : Decidable (Straight x) := inferInstanceAs (Decidable (_ ∧ _))

def xAfterW (x : ArgsW) (c : BitVec 64) (img' : StoreImg2) : XImg :=
  if Straight x then x.t.putKW (quietW x.fx.img.us x.h c x.n x.fx.ovl) x.h x.v else xAfterN x.toArgs img'

variable [XHost]

def xPutWC : Contract ArgsW where
  pre x t := xPutNC.pre x.toArgs t ∗ ((t.regs.r14.toBitVec + 3768#64) ↦₆₄ x.n)
  args x t := t.regs.rdi.toBitVec.toNat = x.h ∧ x.fx.h = x.h ∧ x.h < x.fx.img.us.length ∧ x.fx.img.us.length ≤ 2 ^ 32 ∧ x.f = 0 ∧
    t.regs.rdx.toBitVec.toNat % 2 ^ 32 = x.v ∧ FreshOK x.fx ∧ XOK x.t ∧ LOK x.l ∧ t.regs.rdx.toBitVec = x.q ∧
    x.fx.lo.toNat + 72 ≤ t.regs.rsp.toBitVec.toNat ∧ 0 < x.h ∧ 0 < x.v
  post x t _ := ∃∗ st' : Store, ∃∗ img' : StoreImg2, ⌜PostN x.toArgs st' img'⌝ ∗
    ((fCells t.regs.r15.toBitVec t.regs.r14.toBitVec x.fx img' (t.regs.rsp.toBitVec - 56#64) ∗
      (XCells t.regs.r14.toBitVec (xAfterW x t.regs.r11.toBitVec img') ∗ TowerCell t.regs.r14.toBitVec x.e ∗
        (LCells t.regs.r14.toBitVec (lAfterN x.toArgs img') ∗ ((t.regs.r14.toBitVec + 528#64) ↦₃₂ BitVec.ofNat 32 x.l.gen)))) ∗ ((t.regs.r14.toBitVec + 3768#64) ↦₆₄ x.n))
  ends _ t a s := GiveUpAt t a s
  acc x t := xPutNC.acc x.toArgs t ∧ WrOK x.t.base2 ConLecheX86.F2.Prove.Kept.SecondX.x2Bytes

theorem straight_runs {k : Nat} (hk : XInfixAt code k) (hfar : farXC.Meets 56 (Kraken.Labels.label! "kr_far_x")) (hput2 : x2PutC.Meets 0 (Kraken.Labels.label! "kr_x2_put"))
    {s : MachineData} {m : DataMem} {t : XImg} {h v : Nat} {us : List (BitVec 32)} {n ovl : BitVec 64} {F : SepProp} {ra : Int64}
    (hok : XOK t) (hdi : s.regs.rdi.toBitVec.toNat = h) (hh : h < 2 ^ 32) (h0 : 0 < h) (hv0 : 0 < v) (hlen : h < us.length) (hB : RdOK s.regs.r15.toBitVec (4 * us.length)) (h2 : WrOK t.base2 ConLecheX86.F2.Prove.Kept.SecondX.x2Bytes)
    (hdx : s.regs.rdx.toBitVec.toNat % 2 ^ 32 = v) (hr8 : s.regs.r8.toBitVec = t.mbase) (hax : s.regs.rax.toBitVec.toNat = 8 * t.place h 0)
    (hS : WrOK s.regs.r14.toBitVec 4096) (hM : WrOK t.mbase (8 * t.slots.length)) (hR : WrOK t.rbase (8 * t.recs.length)) (hstk : StackOK 72 s)
    (hal : Kraken.X64.Stack.EntryAligned s) (hdf : s.df = false)
    (hm : m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 72#64) 72 ∗
      (XCells s.regs.r14.toBitVec t ∗ (WCells s.regs.r14.toBitVec s.regs.r15.toBitVec us n ovl ∗ F))) :
    Runs (Kraken.Labels.label! "kr_x_put_w__probe") { s with dmem := m }
      (Done s ra (t.putKW (quietW us h s.regs.r11.toBitVec n ovl) h v) (WCells s.regs.r14.toBitVec s.regs.r15.toBitVec us n ovl ∗ F)) :=
  (pcuts s t h v (WCells s.regs.r14.toBitVec s.regs.r15.toBitVec us n ovl ∗ F) ra).runs_label
    (fun
      | .probe p far => r_probe hk hfar s _ ra hdf hok hh hM hR p far
      | .full => r_full hk (Contract.Meets.mono_room (d' := 72) hput2 (by decide) (by decide)) s F ra hdf hh h0 hv0 hlen hB h2)
    (.probe (t.place h 0) false) rfl
    ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, ⟨rfl, rfl, rfl, rfl⟩, hdi, rfl, hdx, hS, hstk.ret (by decide), hstk, hal⟩, hr8, hax, t.front_home h⟩ hm

/-! ## The entry -/

omit [XHost] in
theorem sub72 (r : BitVec 64) : r - 56#64 - 16#64 = r - 72#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

omit [XHost] in
theorem cells_eq (x : ArgsW) (r S B : BitVec 64) (C : SepProp) (t' : XImg) (R : SepProp) :
    (C ∗ memRegion (r - 72#64) 72 ∗ (((fCells B S x.fx x.fx.img (r - 56#64) ∗
        (XCells S t' ∗ TowerCell S x.e ∗ (LCells S x.l ∗ ((S + 528#64) ↦₃₂ BitVec.ofNat 32 x.l.gen)))) ∗ ((S + 3768#64) ↦₆₄ x.n)) ∗ R)) =
      (C ∗ memRegion (r - 72#64) 72 ∗ (XCells S t' ∗ (WCells S B x.fx.img.us x.n x.fx.ovl ∗
        (((S + 72#64) ↦₆₄ BitVec.ofNat 64 x.fx.img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 x.fx.img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (x.fx.img.limit - 3)) ∗
          HotCellsApp2 S x.fx.img.tapp ∗ HotCellsLam2 S x.fx.img.tlam ∗ HotCellsPi2 S x.fx.img.tpi ∗ ((S + 704#64) ↦₆₄ x.fx.lit) ∗ ((S + 56#64) ↦₆₄ x.fx.lim) ∗
          memRegion x.fx.lo ((r - 72#64).toNat - x.fx.lo.toNat) ∗ TowerCell S x.e ∗ LCells S x.l ∗ ((S + 528#64) ↦₃₂ BitVec.ofNat 32 x.l.gen) ∗ R)))) := by
  unfold fCells StoreCells2 WCells
  rw [sub72]
  ac_rfl

inductive Cut | entry

def cuts (x : ArgsW) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "kr_x_put_w"
  pre
    | .entry => fun s => s.regs = t.regs ∧ s.df = false ∧ xPutWC.args x s ∧ xPutWC.acc x s ∧ StackOK 72 s ∧ Kraken.X64.Stack.EntryAligned s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 72#64) 72 ∗ (xPutWC.pre x s ∗ R))
  meas
    | .entry => fun _ => 0

set_option maxHeartbeats 2000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (hfar : farXC.Meets 56 (Kraken.Labels.label! "kr_far_x")) (hput2 : x2PutC.Meets 0 (Kraken.Labels.label! "kr_x2_put"))
    (hput : xPutNC.Meets 72 (Kraken.Labels.label! "kr_x_put")) (x : ArgsW) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (xPutWC.Outcome 72 x R ra t) .entry := by
  xenter hk
  obtain ⟨hreg, hdf, ⟨hdi, hhh, hlen, hcap, hf0, hdx, hfok, hxok, hlok, hq, hlo, h0, hv0⟩, ⟨⟨⟨hSw, hBw, hAw, hLw, hPw⟩, harea, hM, hR, hL⟩, h2⟩, hstk, hal⟩ := hpre
  have hB : RdOK s.regs.r15.toBitVec (4 * x.fx.img.us.length) := hBw
  have hh : x.h < 2 ^ 32 := by lia
  have hdl : s.regs.rdi.toBitVec.toNat < x.fx.img.us.length := by rw [hdi]; exact hlen
  have hh60 : s.regs.rdi.toBitVec.toNat < 2 ^ 60 := by lia
  have hr0 := XGet.XB.raxN x.t (D := 15360#64) hxok.ord rfl (by decide) hdi hh hxok.lg_pos hxok.lg_le
  refine wpS_conseq (M' := SepProp.Satisfies _) (fun m hm => by simp only [xPutWC, xPutNC, MachineData.noMem] at hm; rw [cells_eq] at hm; exact hm) ?_
  simp only [WCells, XCells, TowerCell]
  xrun hk stops ["kr_x_put_w__probe"]
  ·
    have he : BitVec.setWidth 8 (BitVec.ofNat 64 x.e.toNat) = 0#8 := by assumption
    have hb : x.fx.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 1024#32 = 0#32 := by assumption
    have he : x.e = false := by
      rcases Bool.eq_false_or_eq_true x.e with h | h
      · rw [h] at he; exact absurd he (by decide)
      · exact h
    have hn : nres x.fx.img.us x.h = false := by
      rw [hdi] at hb
      have := guard_eq x.fx.img.us x.h; rw [hb] at this; simpa using this
    have hst : Straight x := ⟨he, hn⟩
    refine exit_runs (fun m hm => ?_)
    refine Runs.mono (straight_runs hk hfar hput2 (us := x.fx.img.us) (n := x.n) (ovl := x.fx.ovl) (F := _) (ra := ra) hxok hdi hh h0 hv0 hlen hB h2 hdx rfl hr0 hSw hM hR hstk hal hdf
      (by simp only [WCells, XCells, TowerCell]; exact hm)) ?_
    rintro ⟨st, pc⟩ ⟨hpc, hrsp, hsv, hdf', hk', hm'⟩
    dsimp only at hpc hrsp hsv hdf' hk' hm'
    replace hpc := hpc.symm
    subst hpc
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hsv
    refine Or.inl (Or.inl ⟨rfl, ⟨by rw [← hreg]; exact hrsp, hdf'.trans hdf, ⟨g1.trans (congrArg (·.rbx) hreg), g2.trans (congrArg (·.rbp) hreg), g3.trans (congrArg (·.r12) hreg),
      g4.trans (congrArg (·.r13) hreg), g5.trans (congrArg (·.r14) hreg), g6.trans (congrArg (·.r15) hreg)⟩, ?_⟩, Kept.intro, trivial⟩)
    apply sysv_ret_mem (by decide)
    simp only [xPutWC, MachineData.noMem]
    rw [← hreg]
    refine SepProp.Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left ?_))) (?_ : _ ⊨ memRegion s.regs.rsp.toBitVec 8 ∗
      memRegion (s.regs.rsp.toBitVec - 72#64) 72 ∗ (((fCells s.regs.r15.toBitVec s.regs.r14.toBitVec x.fx x.fx.img (s.regs.rsp.toBitVec - 56#64) ∗
        (XCells s.regs.r14.toBitVec (xAfterW x s.regs.r11.toBitVec x.fx.img) ∗ TowerCell s.regs.r14.toBitVec x.e ∗ (LCells s.regs.r14.toBitVec x.l ∗
          ((s.regs.r14.toBitVec + 528#64) ↦₃₂ BitVec.ofNat 32 x.l.gen)))) ∗ ((s.regs.r14.toBitVec + 3768#64) ↦₆₄ x.n)) ∗ R))
    · refine entails_trans ?_ (sepExists_intro x.fx.st)
      refine entails_trans ?_ (sepExists_intro x.fx.img)
      have hsl : x.sl = some 0 := by simp [XPut.Args.sl, XGet.slotN, XImg.xslot, he, hf0]
      have hla : lAfterN x.toArgs x.fx.img = x.l := by simp only [lAfterN, hsl, hn, Bool.false_eq_true, false_and, ↓reduceIte]
      rw [hla]
      exact pure_intro (by simp [PostN, hsl, hn])
    · rw [cells_eq]
      unfold xAfterW
      rw [ite_eq_left hst]
      exact hm'
  all_goals
    have hns : ¬ Straight x := by
      rintro ⟨he, hn⟩
      rename_i hw
      first
        | (rw [he] at hw; exact absurd hw (by decide))
        | (rw [hdi, guard_eq, hn] at hw; exact absurd hw (by decide))
    refine exit_runs (fun m hm => ?_)
    refine eventually_weaken _ _ _ _ (fun st hst => ?_) (hput x.toArgs (((s.regs.r14.toBitVec + 3768#64) ↦₆₄ x.n) ∗ R) ra _ ?_ ?_ ?_ hstk)
    rotate_left
    · refine Tail.call_of_heap hal hdf (by decide) ?_
      refine SepProp.Satisfies.mono (Entails.of_eq ?_) (show m ⊨ _ from hm)
      show _ = (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 72#64) 72 ∗ ((fCells s.regs.r15.toBitVec s.regs.r14.toBitVec x.fx x.fx.img (s.regs.rsp.toBitVec - 56#64) ∗
        (XCells s.regs.r14.toBitVec x.t ∗ TowerCell s.regs.r14.toBitVec x.e ∗ (LCells s.regs.r14.toBitVec x.l ∗ ((s.regs.r14.toBitVec + 528#64) ↦₃₂ BitVec.ofNat 32 x.l.gen)))) ∗
          (((s.regs.r14.toBitVec + 3768#64) ↦₆₄ x.n) ∗ R))
      unfold fCells StoreCells2 XCells TowerCell
      rw [sub72]
      ac_rfl
    · exact ⟨hdi, hhh, hlen, hcap, hf0.symm, hdx, hfok, hxok, hlok, hq, hlo⟩
    · exact ⟨⟨hSw, hBw, hAw, hLw, hPw⟩, harea, hM, hR, hL⟩
    · refine Or.inl (Tail.outcome_tail hst (congrArg (·.rsp) hreg) ⟨congrArg (·.rbx) hreg, congrArg (·.rbp) hreg, congrArg (·.r12) hreg, congrArg (·.r13) hreg, congrArg (·.r14) hreg, congrArg (·.r15) hreg⟩ Kept.intro ?_ (fun _ _ => trivial) (fun _ _ h => ?_))
      · intro s''
        simp only [xPutNC, xPutWC, MachineData.noMem]
        rw [← hreg, sepExists_sepConj]
        refine sepExists_elim fun st' => entails_trans ?_ (sepExists_intro st')
        rw [sepExists_sepConj]
        refine sepExists_elim fun img' => entails_trans ?_ (sepExists_intro img')
        unfold xAfterW
        rw [ite_eq_right hns, sepConj_assoc]
        exact entails_refl _
      · obtain ⟨e1, e2, e3, e4, -⟩ := h
        exact ⟨e1, e2.trans (congrArg (·.r14) hreg), e3.trans (congrArg (·.r15) hreg), e4, Kept.intro⟩

theorem xPutW_meets_code {k : Nat} (hk : XInfixAt code k) (hfar : farXC.Meets 56 (Kraken.Labels.label! "kr_far_x")) (hput2 : x2PutC.Meets 0 (Kraken.Labels.label! "kr_x2_put"))
    (hput : xPutNC.Meets 72 (Kraken.Labels.label! "kr_x_put")) : xPutWC.Meets 72 (Kraken.Labels.label! "kr_x_put_w") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by decide) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label (fun | .entry => r_entry hk hfar hput2 hput x R ra t) .entry rfl ⟨rfl, hdf, hargs, hacc, hstk, hal⟩ hmem

end ConLecheX86.F2.Prove.Kept.XPutW
