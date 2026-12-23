import ConLecheX86.F2.Prove.F11.DreadMinorI
import ConLecheX86.F2.Prove.F11.ClassOfMotiveVar
import ConLecheX86.F2.Prove.F11.Code.IbClassReadMinor
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.Store (StoreImg2 StoreImgOK2 ArenaOK2 pack HotCells StoreCells2 FieldsOK2)
open ConLecheX86.Prove.F11.G4T.MinorSlot (u32s ihWords SlotFits)

namespace ConLecheX86.F2.Prove.F11.Dread.MinorP
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Dread

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Dread
open ConLecheX86.F2.Prove.F11.Code.IbClassReadMinor (code code_eq_text)
open ConLecheX86.Prove.F11.ClassOfMotiveVar (comvC optReg Untouched)

variable (T : TierI) [XHost]

/-! ## The ih loop's step -/

theorem doneL_next {a : IArgs T MinorArgs} {g : G1 T} {kk : Nat} (hk0 : 0 < kk) (hkn : kk ≤ g.fvs.length) :
    doneL T a g (kk - 1) =
      doneL T a g kk ++ (ihP g.σ1.store a.a.nP (posOf a.a.ms) a.a.d (xOf T g kk)).toList := by
  unfold doneL
  rw [show g.fvs.length - (kk - 1) = (g.fvs.length - kk) + 1 by omega, List.take_succ,
    List.getElem?_eq_getElem (xOf_lt T hk0 hkn), List.filterMap_append, ← xOf_eq T hk0 hkn]
  cases h : ihP g.σ1.store a.a.nP (posOf a.a.ms) a.a.d (xOf T g kk) <;> simp [h]

/-- A binder without an ih: the list's next cell moves to the read part. -/
theorem memC_next {a : IArgs T MinorArgs} {R : SepProp} {ra : Int64} {t s : MachineData} {g : G1 T} {cn kk : Nat}
    (hk0 : 0 < kk) (hkn : kk ≤ g.fvs.length)
    (hn : ihP g.σ1.store a.a.nP (posOf a.a.ms) a.a.d (xOf T g kk) = none) :
    MemC T a R ra t s g cn kk ⊢ MemC T a R ra t s g cn (kk - 1) := by
  delta MemC
  rw [split_eq' a.rt (u32s g.fvs) (j := g.fvs.length - kk) (by simp [u32s]),
    split_eq' a.rt (u32s g.fvs) (j := g.fvs.length - (kk - 1)) (by simp [u32s]), doneL_next T hk0 hkn, hn]
  simp only [Option.toList, List.append_nil]
  exact SepProp.entails_refl _

/-- The model's `none` for an ih: the binder's telescope body has no `fvar` head. -/
theorem ihP_none_head {st : Store} {nP : Nat} {mp : List Nat} {d x : Nat}
    (h : fvarHeadP st (piResP st (fvarTyP st x)) = none) : ihP st nP mp d x = none := by
  unfold ihP; rw [h]

theorem ihP_none_cls {st : Store} {nP : Nat} {mp : List Nat} {d x p2 : Nat}
    (h : fvarHeadP st (piResP st (fvarTyP st x)) = some p2) (hc : classOfMotiveVar nP mp p2 = none) :
    ihP st nP mp d x = none := by
  unfold ihP; rw [h]; simp only []; rw [hc]

theorem ihP_none_last {st : Store} {nP : Nat} {mp : List Nat} {d x p2 tc : Nat}
    (h : fvarHeadP st (piResP st (fvarTyP st x)) = some p2) (hc : classOfMotiveVar nP mp p2 = some tc)
    (hl : lastArgP st (piResP st (fvarTyP st x)) = none) : ihP st nP mp d x = none := by
  unfold ihP; rw [h]; simp only []; rw [hc]; simp only []; rw [hl]

/-! ## Region `pr`: the binder type's telescope body -/

set_option maxHeartbeats 1600000 in
theorem r_pr {k : Nat} (hk : XInfixAt code k) (nd : Nat) (hnd : 96 ≤ nd) (a : IArgs T MinorArgs)
    (R : SepProp) (ra : Int64) (t : MachineData) (g : G1 T) (c cn kk h : Nat) :
    (cuts T nd a R ra t).Region ((minorC T nd).Outcome 0 a R ra t) (.pr g c cn kk h) := by
  xenter hk
  obtain ⟨hI, hk0, hax, hlh, hpr⟩ := hpre
  obtain ⟨⟨htsp, hdf, hkept, e14, e15, hal, hA, hC⟩, hP, -⟩ := id hI
  obtain ⟨⟨h14, h15, -, -, -, -, hneed, -⟩, -⟩ := id hA
  obtain ⟨-, -, -, harea⟩ := id hC
  have hneed' : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hok := hP.2.1.1
  have hka1 := hP.2.2.2.1
  obtain ⟨e, hv⟩ := Option.isSome_iff_exists.1 hlh
  obtain ⟨h0, h3, hwl, hhl, h32⟩ := live_facts hok hlh
  have htag := tag_val hok hv
  have hBs : s.regs.r15.toBitVec = a.B := by rw [e15]; exact h15
  have hBw : WrOK s.regs.r15.toBitVec (4 * g.x1.img.us.length) := by rw [hBs]; exact hka1.1.2.1
  obtain ⟨hfr, hfw⟩ := frame_acc htsp harea (by omega)
  delta MemC Frm
  xrun hk
  ·
    rename_i h7
    rw [hax, htag] at h7
    obtain ⟨ty, b, rfl⟩ := tag7 h7
    obtain ⟨⟨hty, -⟩, ⟨hb, hb3⟩⟩ := WalkPureAux.kids hok.wf hv
    have hbh := WalkPureAux.lt3 hb3
    have hw := kids_pi hok hv
    have hb32 := (live_facts hok hb).2.2.2.2
    have hty32 := (live_facts hok hty).2.2.2.2
    xcut (.pr g c cn kk b)
    · refine ⟨hI, hk0, ?_, hb, ?_⟩
      · rw [hax]; exact ConLecheX86.Prove.Store.unit_val hw.2 hb32
      · rw [← hpr, piResP_pi hv hbh]
    · delta MemC Frm; xnormt; xsep hm
    · show Rk T (.pr g c cn kk b) < Rk T (.pr g c cn kk h)
      simp only [Rk]; omega
  ·
    rename_i h7
    rw [hax, htag] at h7
    have hr : rOf T g kk = h := by rw [← hpr, piResP_not (not_pi hv (tag_ne h7))]
    xcut (.h3 g c cn kk h)
    · refine ⟨hI, hk0, hax, ?_, by rw [hr]; exact hlh, hlh, by rw [hr]⟩
      show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec)).toNat = rOf T g kk
      rw [hr]; simp only [BitVec.toNat_setWidth]; rw [hax]; omega
    · delta MemC Frm; xnormt; xsep hm
    · show Rk T (.h3 g c cn kk h) < Rk T (.pr g c cn kk h)
      simp only [Rk]; omega

end ConLecheX86.F2.Prove.F11.Dread.MinorP
