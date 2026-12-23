import ConLecheX86.F2.Prove.Walk.LiftGoECuts
import ConLecheX86.F2.Store.Facts2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Walk.LiftGoE
open ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.LiftGo ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.Walk.LiftGo
open ConLecheX86.F2.Prove.Walk.LiftCode

/-- The units of a `let` that hold its type and its value, as the text loads them into `rdi`; both lie inside the arena. -/
theorem let_units {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h ty v b : Nat}
    (hv : st.viewE? h = some (.letE ty v b)) {r : BitVec 64} (hr : r.toNat = h) :
    (BitVec.setWidth 64 (img.us.getD (r.toNat + 2) 0#32)).toNat = ty ∧
      (BitVec.setWidth 64 (img.us.getD (r.toNat + 3) 0#32)).toNat = v ∧ r.toNat + 8 ≤ img.us.length := by
  obtain ⟨-, hf, hlen, -⟩ := node_words hok hv
  obtain ⟨hkt, hkv, -⟩ := ConLecheX86.F2.Prove.Walk.kids_letE hok.wf hv
  have ht32 := (ConLecheX86.F2.Prove.Store.MkApp.kid_facts2 hok hkt).2.2
  have hv32 := (ConLecheX86.F2.Prove.Store.MkApp.kid_facts2 hok hkv).2.2
  obtain ⟨u2, u3⟩ := ConLecheX86.Prove.Store.u64At_pack hf.1 ht32 hv32
  have e0 : (0 : BitVec 32) = 0#32 := rfl
  rw [e0] at u2 u3
  rw [hr]
  refine ⟨?_, ?_, hlen⟩
  · rw [u2]; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  · rw [show h + 3 = h + 2 + 1 from rfl, u3]; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

variable [XHost]

set_option maxHeartbeats 1000000 in
/-- **The region of `lift_go_e__let`**: the type. -/
theorem r_lett {k : Nat} (hk : XInfixAt code k) {dd : Nat} (x : LiftEArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (hx : Ctx dd x t) (hw : WOK x x.ws) (ih : Below dd) (ty v b : Nat) :
    (cuts dd x R ra t).Region ((liftGoEC dd).Outcome dd x R ra t) (.lett ty v b) := by
  xenter hk
  obtain ⟨h3, hv⟩ := hpre
  obtain ⟨hwS, hwB, -, -, -⟩ := id hx.acc
  rw [← h3.r14] at hwS
  rw [← h3.r15] at hwB
  obtain ⟨hdt, -, -⟩ := ConLecheX86.F2.Prove.Walk.kids_letE hx.img.wf hv
  have hkf := (ConLecheX86.F2.Prove.Store.MkApp.kid_facts2 hx.img hdt).2.1
  obtain ⟨hty, -, hspan⟩ := let_units hx.img hv (r := s.regs.rbx.toBitVec) (by rw [h3.rbx])
  have hwj : s.regs.rbx.toBitVec.toNat + 2 < x.img.us.length := by omega
  have hfw : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat < x.img.us.length := by
    rw [hty]; omega
  simp only [Mem3, Cells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
  rw [← h3.r14, ← h3.r15]
  as_aux_lemma =>
    xrun hk
    ·
      have he : Edge x ty := edge_of_ne hx.img hdt (by rw [← hty]; assumption)
      xcut (.letV ty v b x.ws)
      · exact ⟨⟨h3.rsp, h3.rbp, h3.r12, h3.r13, h3.r14, h3.r15, h3.df, h3.kept, h3.lim, h3.rbx⟩, hv, he, hw⟩
      · simp only [Mem3, Cells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
        rw [← h3.r14, ← h3.r15]
        xsep hm
    ·
      refine ask_kid (x := x) (t := t) (R := R) (ra := ra) (ws := x.ws) (c := ty) ih hx
        ⟨h3.rsp, h3.rbp, h3.r12, h3.r13, h3.r14, h3.r15, h3.df, h3.kept, h3.lim, h3.rbx⟩ hw hty hdt (by xtgt) ?_ ?_ ?_
      · simp only [Mem3, Cells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
        rw [← h3.r14, ← h3.r15]
        xent
      · intro a' s' hends hm'
        exact Runs.done (Or.inl (e_end hends hm'))
      · intro s' ws' he hw'
        simp only [Mem3, Cells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
        xrun hk
        xcut (.letV ty v b ws')
        · exact ⟨⟨h3.rsp, h3.rbp, h3.r12, h3.r13, h3.r14, h3.r15, rfl, h3.kept, h3.lim, h3.rbx⟩, hv, he, hw'⟩
        · simp only [Mem3, Cells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
          xsep hm

set_option maxHeartbeats 1000000 in
/-- **The region of `lift_go_e__let_v`**: the value goes to `lift_go_e__last`. -/
theorem r_letV {k : Nat} (hk : XInfixAt code k) {dd : Nat} (x : LiftEArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (hx : Ctx dd x t) (ty v b : Nat) (ws : List (BitVec 64)) :
    (cuts dd x R ra t).Region ((liftGoEC dd).Outcome dd x R ra t) (.letV ty v b ws) := by
  xenter hk
  obtain ⟨h3, hv, het, hw⟩ := hpre
  obtain ⟨hwS, hwB, -, -, -⟩ := id hx.acc
  rw [← h3.r14] at hwS
  rw [← h3.r15] at hwB
  obtain ⟨-, hdv, -⟩ := ConLecheX86.F2.Prove.Walk.kids_letE hx.img.wf hv
  obtain ⟨-, hvv, hspan⟩ := let_units hx.img hv (r := s.regs.rbx.toBitVec) (by rw [h3.rbx])
  have hwj : s.regs.rbx.toBitVec.toNat + 3 < x.img.us.length := by omega
  simp only [Mem3, Cells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
  rw [← h3.r14, ← h3.r15]
  as_aux_lemma =>
    xrun hk
    xcut (.last v ws)
    · exact ⟨⟨h3.rsp, h3.rbp, h3.r12, h3.r13, h3.r14, h3.r15, h3.df, h3.kept, h3.lim, h3.rbx⟩, hvv, hdv,
        fun he => edge_letE hx.img.wf hv het he, hw⟩
    · simp only [Mem3, Cells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
      rw [← h3.r14, ← h3.r15]
      xsep hm

end ConLecheX86.F2.Prove.Walk.LiftGoE
