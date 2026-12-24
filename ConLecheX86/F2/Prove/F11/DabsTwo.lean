import ConLecheX86.F2.Prove.F11.DabsTa152
import ConLecheX86.F2.Prove.F11.DabsBSpec
import ConLecheX86.F2.Prove.Walk.TwoSt
import ConLecheX86.F2.Prove.Walk.TwoWays
import ConLecheX86.Compose.Bridge.RefineRes

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.Exit ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Compose.Bridge.RefineRes (meets_refine_res)

namespace ConLecheX86.F2.Prove.F11.TargetAbs.Both
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.TargetAbs

open_if_ns ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11.TargetAbs
open ConLecheX86.F2.Prove.F11.TargetAbs.Ta152 (Later)
open ConLecheX86.F2.Prove.Walk (testP two_ways TwoSt TwoOK TwoCells TwoWalk TwoAcc OldCells twoCells_mark)
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells NumAcc)
open ConLecheX86.F2.Prove.Walk.Whole (MeetsW Again meets_again)

variable [XHost]

structure TaB (V : Tables2) where
  st : Store
  img : StoreImg2
  vi : V.Img
  p : Ind.BlockShape
  lvls : Handle
  a : BitVec 64
  hdr : List (BitVec 64)
  msw : List (BitVec 64)
  hl : BitVec 64
  hv : List (BitVec 32)
  lim : BitVec 64
  c : TwoSt
  lo : BitVec 64

def TaB.new {V : Tables2} (x : TaB V) : TaArgs V := ⟨x.st, x.img, x.vi, x.p, x.lvls, x.a, x.hdr, x.msw, x.hl, x.hv, x.lim, x.c.n, x.lo⟩

def TaB.old {V : Tables2} (x : TaB V) : TargetAbsB.TaArgs V := ⟨x.st, x.img, x.vi, x.p, x.lvls, x.a, x.hdr, x.msw, x.hl, x.hv, x.lim, x.c.gen, x.c.wb, x.c.ws, x.lo⟩

def taBothC (V : Tables2) (dm : Nat) : Contract (TaB V) where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗ TwoWalk t.regs.r14.toBitVec x.lim x.c ∗
    ConLecheX86.Prove.F11.TargetAbs.ShapeCells x.a x.hdr x.msw x.hl x.hv ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)
  args x t := (taC V dm).args x.new t ∧ TwoOK x.c
  post x t s := ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ c' : TwoSt,
    ⌜taw x.p.memberNames x.lvls (IbList.hs x.hv) t.regs.rdi.toBitVec.toNat x.st = some (s.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧ TwoOK c' ∧ c'.wb = x.c.wb⌝ ∗
    (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗ TwoWalk t.regs.r14.toBitVec x.lim c' ∗
      ConLecheX86.Prove.F11.TargetAbs.ShapeCells x.a x.hdr x.msw x.hl x.hv ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat))
  res _ _ s := s.regs.rax.toBitVec.toNat < 2 ^ 32
  ends _ t a s := GiveUpAt t a s
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧ TwoAcc t.regs.r14.toBitVec x.c ∧
    RdOK x.a (8 * x.hdr.length) ∧ RdOK (shMembers x.hdr) (8 * x.msw.length) ∧ RdOK x.hl (4 * x.hv.length) ∧ StackArea x.lo t.regs.rsp.toBitVec

def Later2 {V : Tables2} (x : TaB V) (t : MachineData) (y : TaB V) (s : MachineData) : Prop :=
  (∃ (st' : Store) (img' : StoreImg2) (vi' : V.Img) (n : NumSt), y = { x with st := st', img := img', vi := vi', c := { x.c with n := n } } ∧ Grow2 x.img img' ∧
    AbsLeft x.p.memberNames x.lvls (IbList.hs x.hv) t.regs.rdi.toBitVec.toNat x.st st') ∧
    s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧ s.regs.rdx = t.regs.rdx ∧ s.regs.rcx = t.regs.rcx

theorem ta_of_door {V : Tables2} {dm : Nat} {e : Int64} (h : MeetsW (taC V dm) (Again (taC V dm) 0 Later (Kraken.Labels.label! "ib_target_abs_b")) 0 e) :
    MeetsW (taBothC V dm) (Again (taBothC V dm) 0 Later2 (Kraken.Labels.label! "ib_target_abs_b")) 0 e := by
  refine h.refine ?_
  intro x t _ R hargs hacc _
  obtain ⟨ha, hc⟩ := hargs
  obtain ⟨g1, g2, ⟨g3, g4, g5, g6⟩, g7, g8, g9, g10⟩ := hacc
  refine ⟨x.new, OldCells t.noMem.regs.r14.toBitVec x.c, ?_, ha, ⟨g1, g2, g3, g7, g8, g9, g10⟩, fun s => ?_, fun _ hr => hr, fun _ _ he => he, fun ra st hw => ?_⟩
  · refine Entails.of_eq ?_
    simp only [taBothC, taC, KWalkCells, TwoWalk, TwoCells, TaB.new]
    generalize NumCells t.noMem.regs.r14.toBitVec x.c.n = N
    ac_rfl
  · simp only [taBothC, taC, TaB.new, sepExists_sepConj]
    refine sepExists_elim fun st' => sepExists_elim fun img' => sepExists_elim fun vi' => sepExists_elim fun n' => ?_
    rw [sepConj_assoc]
    refine pure_elim fun hP => ?_
    obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hP
    refine Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right vi' (Entails.sepExists_right { x.c with n := n' }
      (entails_trans ?_ (SepProp.pure_intro ⟨p1, p2, p3, p4, p5, ⟨p6, hc.len, hc.fit, hc.stamps⟩, rfl⟩)))))
    refine Entails.of_eq ?_
    simp only [KWalkCells, TwoWalk, TwoCells]
    generalize NumCells t.noMem.regs.r14.toBitVec n' = N
    show _ = _ ∗ _ ∗ (_ ∗ N ∗ OldCells _ x.c ∗ _) ∗ _
    ac_rfl
  · refine hw.refine fun y s hup _ hsv ha' hac' => ?_
    obtain ⟨⟨st', img', vi', n, rfl, hgr, hl⟩, hregs⟩ := hup
    have hno : NumOK n := ha'.2.2.2.2.2.2.2.2.2.2.1
    have e14 : s.noMem.regs.r14.toBitVec = t.noMem.regs.r14.toBitVec := by show s.regs.r14.toBitVec = t.regs.r14.toBitVec; rw [hsv.2.2.2.2.1]
    refine ⟨{ x with st := st', img := img', vi := vi', c := { x.c with n := n } }, ⟨⟨st', img', vi', n, rfl, hgr, hl⟩, hregs⟩, ?_, ⟨ha', ⟨hno, hc.len, hc.fit, hc.stamps⟩⟩, ?_⟩
    · rw [← e14]
      refine Entails.of_eq ?_
      simp only [taBothC, taC, KWalkCells, TwoWalk, TwoCells, TaB.new]
      generalize NumCells s.noMem.regs.r14.toBitVec n = N
      show _ = _ ∗ _ ∗ (_ ∗ N ∗ OldCells _ x.c ∗ _) ∗ _
      ac_rfl
    · obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := hac'
      exact ⟨r1, r2, ⟨r3, by rw [e14]; exact g4, by rw [e14]; exact g5, g6⟩, r4, r5, r6, r7⟩

theorem ta_of_old {V : Tables2} {dm : Nat} {e : Int64} (h : (TargetAbsB.taC V dm).Meets 0 e) : (taBothC V dm).Meets 0 e := by
  refine meets_refine_res h ?_
  intro x t _ _ hargs hacc _
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩, hc⟩ := hargs
  obtain ⟨g1, g2, ⟨g3, g4, g5, g6⟩, g7, g8, g9, g10⟩ := hacc
  refine ⟨x.old, NumCells t.noMem.regs.r14.toBitVec x.c.n ∗ memRegion (t.noMem.regs.r14.toBitVec + 3920#64) 8, ?_,
    ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, hc.len, hc.fit, hc.stamps, a12, Nat.le_trans (Nat.add_le_add_left (by decide) _) a13⟩, ⟨g1, g2, g6, g7, g8, g9, g10⟩, fun s _ => ?_, fun _ hr => hr,
    fun _ _ he => he⟩
  · refine Entails.of_eq ?_
    simp only [taBothC, TargetAbsB.taC, ConLecheX86.Prove.F11.WalkCells, TwoWalk, TwoCells, OldCells, TaB.old]
    generalize NumCells t.noMem.regs.r14.toBitVec x.c.n = N
    ac_rfl
  · simp only [taBothC, TargetAbsB.taC, TaB.old, sepExists_sepConj]
    refine sepExists_elim fun st' => sepExists_elim fun img' => sepExists_elim fun vi' => sepExists_elim fun gen' => sepExists_elim fun ws' => ?_
    rw [sepConj_assoc]
    refine pure_elim fun hP => ?_
    obtain ⟨p1, p2, p3, p4, p5, p6, p7, -⟩ := hP
    refine Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right vi' (Entails.sepExists_right { x.c with gen := gen', ws := ws' }
      (entails_trans ?_ (SepProp.pure_intro ⟨p1, p2, p3, p4, p5, ⟨hc.num, p6, hc.fit, p7⟩, rfl⟩)))))
    refine Entails.of_eq ?_
    simp only [ConLecheX86.Prove.F11.WalkCells, TwoWalk, TwoCells, OldCells]
    generalize NumCells t.noMem.regs.r14.toBitVec x.c.n = N
    ac_rfl

theorem ta_closed {V : Tables2} {dm : Nat} {e : Int64} (hA : MeetsW (taC V dm) (Again (taC V dm) 0 Later (Kraken.Labels.label! "ib_target_abs_b")) 0 e)
    (hB : (TargetAbsB.taC V dm).Meets 0 (Kraken.Labels.label! "ib_target_abs_b")) : (taBothC V dm).Meets 0 e := by
  refine meets_again (ta_of_door hA) (ta_of_old hB) (fun x y t t' s hup hsp hsv _ _ => ?_) (fun _ _ _ _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ hsv he => ?_)
  · obtain ⟨⟨st', img', vi', n, rfl, hgr, hl⟩, e1, e2, e3, e4⟩ := hup
    obtain ⟨-, -, -, -, h14, h15⟩ := hsv
    simp only [taBothC, MachineData.noMem]
    rw [e1, h14, h15, hsp, hl.run]
    refine sepExists_elim fun st2 => sepExists_elim fun img2 => sepExists_elim fun vi2 => sepExists_elim fun c2 => pure_elim fun hP => ?_
    obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := hP
    exact Entails.sepExists_right st2 (Entails.sepExists_right img2 (Entails.sepExists_right vi2 (Entails.sepExists_right c2 (SepProp.pure_intro ⟨p1, p2, p3, p4, hgr.comp p5, p6, p7⟩))))
  · exact GiveUpAt.trans he hsv.2.2.2.2.1 hsv.2.2.2.2.2 Kept.intro

theorem ta_two {V : Tables2} {dm k : Nat} (hk : XInfixAt (testP "ib_target_abs" "ib_target_abs_b" "ib_target_abs__door") k)
    (hA : MeetsW (taC V dm) (Again (taC V dm) 0 Later (Kraken.Labels.label! "ib_target_abs_b")) 0 (Kraken.Labels.label! "ib_target_abs__door"))
    (hB : (TargetAbsB.taC V dm).Meets 0 (Kraken.Labels.label! "ib_target_abs_b")) : (taBothC V dm).Meets 0 (Kraken.Labels.label! "ib_target_abs") := by
  refine two_ways hk ⟨fun _ _ _ => rfl, fun _ _ _ h => h, fun _ _ _ h => h, fun _ _ _ _ => rfl, fun _ _ _ _ h => h, fun _ _ _ _ _ h => h⟩ (fun x t _ => ?_) (fun x t _ hc => ?_)
    (ta_closed hA hB) (ta_of_old hB)
  · obtain ⟨F, hF⟩ := twoCells_mark t.regs.r14.toBitVec x.c
    refine ⟨x.c.n.wk.mark, StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗ (((t.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ F) ∗
      ConLecheX86.Prove.F11.TargetAbs.ShapeCells x.a x.hdr x.msw x.hl x.hv ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat), Entails.of_eq ?_⟩
    simp only [taBothC, TwoWalk]
    rw [hF]
    ac_rfl
  · exact RdOK.of_wr (hc.1.1.sub 96 8 (by decide))

end ConLecheX86.F2.Prove.F11.TargetAbs.Both
