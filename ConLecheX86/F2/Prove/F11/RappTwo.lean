import ConLecheX86.F2.Prove.F11.RappTop
import ConLecheX86.F2.Prove.F11.RappOldTop
import ConLecheX86.F2.Prove.Walk.TwoSt
import ConLecheX86.F2.Prove.Walk.TwoWays
import ConLecheX86.Compose.Bridge.RefineRes

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
  ConLecheX86.Prove.Exit ConLecheX86.Prove.Walk
open ConLecheX86.Compose.Bridge.RefineRes (meets_refine_res)

namespace ConLecheX86.F2.Prove.F11.Rapp

open ConLecheX86.Prove.F11 (WalkCells HsRO)
open ConLecheX86.F2.Prove.Walk (testP two_ways TwoSt TwoOK TwoCells TwoWalk TwoAcc OldCells twoCells_mark)
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells NumAcc)
open ConLecheX86.F2.Prove.Walk.Whole (MeetsW Again meets_again)

variable [XHost]

structure PTB (V : Tables2) where
  st : Store
  img : StoreImg2
  vi : V.Img
  names : List Handle
  c : TwoSt
  lim : BitVec 64

def PTB.new {V : Tables2} (x : PTB V) : PTA V := ⟨x.st, x.img, x.vi, x.names, x.c.n, x.lim⟩

def PTB.old {V : Tables2} (x : PTB V) : Old.PTA V := ⟨x.st, x.img, x.vi, x.names, x.c.ws, x.c.wb, x.c.gen, x.lim⟩

def rappBothC (V : Tables2) (dm dd : Nat) : Contract (PTB V) where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗ TwoWalk t.regs.r14.toBitVec x.lim x.c ∗ HsRO t.regs.rdi.toBitVec x.names
  args x t := (rappTopC V dm dd).args x.new t ∧ TwoOK x.c
  post x t s := ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ c' : TwoSt,
    ⌜ConLecheX86.F2.Prove.F11.Replace.rapp x.names t.regs.rdx.toBitVec.toNat 0 t.regs.rcx.toBitVec.toNat t.regs.r8.toBitVec.toNat x.st = some (s.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧ TwoOK c' ∧ c'.wb = x.c.wb⌝ ∗
    (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗ TwoWalk t.regs.r14.toBitVec x.lim c' ∗ HsRO t.regs.rdi.toBitVec x.names)
  ends _ t a s := GiveUpAt t a s
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧ RdOK (t.regs.r14.toBitVec + 56#64) 8 ∧ TwoAcc t.regs.r14.toBitVec x.c

def Later2 {V : Tables2} (x : PTB V) (t : MachineData) (y : PTB V) (s : MachineData) : Prop :=
  (∃ (st' : Store) (img' : StoreImg2) (vi' : V.Img) (n : NumSt), y = { x with st := st', img := img', vi := vi', c := { x.c with n := n } } ∧ Grow2 x.img img' ∧
    RappLeft x.names t.regs.rdx.toBitVec.toNat t.regs.rcx.toBitVec.toNat t.regs.r8.toBitVec.toNat x.st st') ∧
    s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧ s.regs.rdx = t.regs.rdx ∧ s.regs.rcx = t.regs.rcx ∧ s.regs.r8 = t.regs.r8

theorem rapp_of_door {V : Tables2} {dm dd : Nat} {e : Int64} (h : MeetsW (rappTopC V dm dd) (Again (rappTopC V dm dd) (dd + 96) TopM.Later (Kraken.Labels.label! "ib_replace_apps_b")) (dd + 96) e) :
    MeetsW (rappBothC V dm dd) (Again (rappBothC V dm dd) (dd + 96) Later2 (Kraken.Labels.label! "ib_replace_apps_b")) (dd + 96) e := by
  refine h.refine ?_
  intro x t _ R hargs hacc _
  obtain ⟨ha, hc⟩ := hargs
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hacc
  refine ⟨x.new, OldCells t.noMem.regs.r14.toBitVec x.c, ?_, ha, ⟨g1, g2, g3, g4⟩, fun s => ?_, fun _ hr => hr, fun _ _ he => he, fun ra st hw => ?_⟩
  · refine Entails.of_eq ?_
    simp only [rappBothC, rappTopC, RCells, TwoWalk, TwoCells, PTB.new]
    generalize NumCells t.noMem.regs.r14.toBitVec x.c.n = N
    ac_rfl
  · simp only [rappBothC, rappTopC, PTB.new, sepExists_sepConj]
    refine sepExists_elim fun st' => sepExists_elim fun img' => sepExists_elim fun vi' => sepExists_elim fun n' => ?_
    rw [sepConj_assoc]
    refine pure_elim fun hP => ?_
    obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hP
    refine Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right vi' (Entails.sepExists_right { x.c with n := n' }
      (entails_trans ?_ (SepProp.pure_intro ⟨p1, p2, p3, p4, p5, ⟨p6, hc.len, hc.fit, hc.stamps⟩, rfl⟩)))))
    refine Entails.of_eq ?_
    simp only [RCells, TwoWalk, TwoCells]
    generalize NumCells t.noMem.regs.r14.toBitVec n' = N
    show _ = _ ∗ _ ∗ (_ ∗ N ∗ OldCells _ x.c ∗ _) ∗ _
    ac_rfl
  · refine hw.refine fun y s hup _ hsv ha' hac' => ?_
    obtain ⟨⟨st', img', vi', n, rfl, hgr, hl⟩, hregs⟩ := hup
    obtain ⟨-, -, -, -, -, -, -, q8, -⟩ := id ha'
    refine ⟨{ x with st := st', img := img', vi := vi', c := { x.c with n := n } }, ⟨⟨st', img', vi', n, rfl, hgr, hl⟩, hregs⟩, ?_, ⟨ha', ⟨q8, hc.len, hc.fit, hc.stamps⟩⟩, ?_⟩
    · rw [show t.noMem.regs.r14.toBitVec = s.noMem.regs.r14.toBitVec by show t.regs.r14.toBitVec = s.regs.r14.toBitVec; rw [hsv.2.2.2.2.1]]
      refine Entails.of_eq ?_
      simp only [rappBothC, rappTopC, RCells, TwoWalk, TwoCells, PTB.new]
      generalize NumCells s.noMem.regs.r14.toBitVec n = N
      show _ = _ ∗ _ ∗ (_ ∗ N ∗ OldCells _ x.c ∗ _) ∗ _
      ac_rfl
    · obtain ⟨r1, r2, r3, r4⟩ := hac'
      have e14 : s.noMem.regs.r14.toBitVec = t.noMem.regs.r14.toBitVec := by show s.regs.r14.toBitVec = t.regs.r14.toBitVec; rw [hsv.2.2.2.2.1]
      exact ⟨r1, r2, r3, r4, by rw [e14]; exact g5, by rw [e14]; exact g6, g7⟩

theorem rapp_of_old {V : Tables2} {dm dd : Nat} {e : Int64} (h : (Old.rappTopC V dm (dd + 48)).Meets (dd + 48 + 48) e) : (rappBothC V dm dd).Meets (dd + 96) e := by
  refine meets_refine_res h ?_
  intro x t _ _ hargs hacc _
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩, hc⟩ := hargs
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hacc
  refine ⟨x.old, NumCells t.noMem.regs.r14.toBitVec x.c.n ∗ memRegion (t.noMem.regs.r14.toBitVec + 3920#64) 8, ?_,
    ⟨a1, a2, a3, a4, a5, a6, a7, hc.len, hc.fit, hc.stamps, a9, fun hl => ?_, Nat.le_trans (by decide) a11⟩, ⟨g1, g2, g3, g5, g6, g7⟩, fun s _ => ?_, fun _ hr => hr, fun _ _ he => he⟩
  · refine Entails.of_eq ?_
    simp only [rappBothC, Old.rappTopC, WalkCells, TwoWalk, TwoCells, OldCells, PTB.old]
    generalize NumCells t.noMem.regs.r14.toBitVec x.c.n = N
    ac_rfl
  · have := a10 hl
    show t.noMem.regs.rsp.toBitVec.toNat + 48 + dm ≤ dd + 48 + x.lim.toNat
    have h2 : t.noMem.regs.rsp.toBitVec.toNat + dm ≤ dd + x.lim.toNat := this
    lia
  · simp only [rappBothC, Old.rappTopC, PTB.old, sepExists_sepConj]
    refine sepExists_elim fun st' => sepExists_elim fun img' => sepExists_elim fun vi' => sepExists_elim fun gen' => sepExists_elim fun ws' => ?_
    rw [sepConj_assoc]
    refine pure_elim fun hP => ?_
    obtain ⟨p1, p2, p3, p4, p5, p6, p7, -⟩ := hP
    refine Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right vi' (Entails.sepExists_right { x.c with gen := gen', ws := ws' }
      (entails_trans ?_ (SepProp.pure_intro ⟨p1, p2, p3, p4, p5, ⟨hc.num, p6, hc.fit, p7⟩, rfl⟩)))))
    refine Entails.of_eq ?_
    simp only [WalkCells, TwoWalk, TwoCells, OldCells]
    generalize NumCells t.noMem.regs.r14.toBitVec x.c.n = N
    ac_rfl

theorem rapp_closed {V : Tables2} {dm dd : Nat} {e : Int64}
    (hA : MeetsW (rappTopC V dm dd) (Again (rappTopC V dm dd) (dd + 96) TopM.Later (Kraken.Labels.label! "ib_replace_apps_b")) (dd + 96) e)
    (hB : (Old.rappTopC V dm (dd + 48)).Meets (dd + 48 + 48) (Kraken.Labels.label! "ib_replace_apps_b")) : (rappBothC V dm dd).Meets (dd + 96) e := by
  refine meets_again (rapp_of_door hA) (rapp_of_old hB) (fun x y t t' s hup hsp hsv _ _ => ?_) (fun _ _ _ _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ hsv he => ?_)
  · obtain ⟨⟨st', img', vi', n, rfl, hgr, hl⟩, e1, e2, e3, e4, e5⟩ := hup
    obtain ⟨-, -, -, -, h14, h15⟩ := hsv
    simp only [rappBothC, MachineData.noMem]
    rw [e1, e3, e4, e5, h14, h15, hl.run]
    refine sepExists_elim fun st2 => sepExists_elim fun img2 => sepExists_elim fun vi2 => sepExists_elim fun c2 => pure_elim fun hP => ?_
    obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := hP
    exact Entails.sepExists_right st2 (Entails.sepExists_right img2 (Entails.sepExists_right vi2 (Entails.sepExists_right c2 (SepProp.pure_intro ⟨p1, p2, p3, p4, hgr.comp p5, p6, p7⟩))))
  · exact GiveUpAt.trans he hsv.2.2.2.2.1 hsv.2.2.2.2.2 Kept.intro

theorem rapp_two {V : Tables2} {dm dd k : Nat} (hk : XInfixAt (testP "ib_replace_apps" "ib_replace_apps_b" "ib_replace_apps__door") k)
    (hA : MeetsW (rappTopC V dm dd) (Again (rappTopC V dm dd) (dd + 96) TopM.Later (Kraken.Labels.label! "ib_replace_apps_b")) (dd + 96) (Kraken.Labels.label! "ib_replace_apps__door"))
    (hB : (Old.rappTopC V dm (dd + 48)).Meets (dd + 48 + 48) (Kraken.Labels.label! "ib_replace_apps_b")) : (rappBothC V dm dd).Meets (dd + 96) (Kraken.Labels.label! "ib_replace_apps") := by
  refine two_ways hk ⟨fun _ _ _ => rfl, fun _ _ _ h => h, fun _ _ _ h => h, fun _ _ _ _ => rfl, fun _ _ _ _ h => h, fun _ _ _ _ _ h => h⟩ (fun x t _ => ?_) (fun x t _ hc => ?_)
    (rapp_closed hA hB) (rapp_of_old hB)
  · obtain ⟨F, hF⟩ := twoCells_mark t.regs.r14.toBitVec x.c
    refine ⟨x.c.n.wk.mark, StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗ (((t.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ F) ∗ HsRO t.regs.rdi.toBitVec x.names, Entails.of_eq ?_⟩
    simp only [rappBothC, TwoWalk]
    rw [hF]
    ac_rfl
  · exact RdOK.of_wr (hc.1.1.sub 96 8 (by decide))

end ConLecheX86.F2.Prove.F11.Rapp
