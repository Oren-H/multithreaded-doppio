import ConLecheX86.F2.Prove.F9.UcTopCuts
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.Prove.F0.GiveUp
import X86WP.Mech.CallRoom
import X86WP.Heap.Extra
import ConLecheX86.Prove.Kit.Atoms
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F9.CrCode
import ConLecheX86.F2.Prove.F9.CrSpec
import ConLecheX86.F2.Prove.F9.Lp
import ConLecheX86.F2.Prove.F9.UcCode
import ConLecheX86.Hand.F2.Prove.F9.UcCodeR
import ConLecheX86.F2.Prove.F9.UcCrForm
import ConLecheX86.F2.Prove.F9.UcSpec
import ConLecheX86.F2.Prove.F9.UcTopSpec
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.Prove.Env
open ConLecheX86.Prove.Exit
open_if_ns ConLecheX86.F2.Prove.Env
open X86WP (XHost XInfixAt)
open ConLecheX86.F2.Prove.F9.Uc.CrForm
open ConLecheX86.F2.Prove.F9.UcCode
open ConLecheX86.F2.Prove.F9.UcCodeR (code)
open ConLecheX86.Prove.Kit

namespace ConLecheX86.F2.Prove.F9.Uc.R2.Top
open ConLecheX86.F2.Prove.F9.Uc.Top ConLecheX86.F2.Prove.F9.Uc.R2.Top
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.Uc

namespace UcTopGo

theorem callEntry_rsp (s : MachineData) (ra : Int64) :
    (callEntry s ra).noMem.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

variable [XHost]

theorem wpS_callUcT {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {f : Int64}
    {ans : Handle → Option Bool}
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : (ucGoC ans).Meets 0 f) (y : UArgs) (aws : List (BitVec 64))
    (hmem : P ⊢ UcCells y aws s.regs.rsp.toBitVec ∗ F)
    (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B)
    (hbx : s.regs.rbx.toBitVec = y.A + 5242880#64) (h13 : s.regs.r13.toBitVec.toNat = y.md)
    (hdi : s.regs.rdi.toBitVec.toNat = y.h)
    (hmd : y.md < 2 ^ 32)
    (hwf : y.st.WF2) (har : ArenaOK2 y.st y.us) (hv : ∃ e, y.st.node? y.h = some (.e e))
    (hspec : UcSpec y.st y.md ans) (hal : aws.length = aWords) (hmo : MemoOK (UcP ans) ucKind y.gen aws)
    (hst : StampsLe y.gen aws) (hlo : y.lo.toNat + 16 ≤ y.lim.toNat) (hA : y.A.toNat + 8 * aWords ≤ 2 ^ 64)
    (hrB : RdOK y.B (4 * y.us.length)) (hrL : RdOK (y.S + 56#64) 8) (hrG : RdOK (y.S + 532#64) 4)
    (hwA : WrOK y.A (8 * aWords))
    (hneed : y.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat) (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64))
    (hal16 : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ (s' : MachineData) (b : Bool) (aws' : List (BitVec 64)),
      ans y.h = some b → (afterCall s s').regs.rax.toBitVec = (if b then 1#64 else 0#64) →
      aws'.length = aWords → MemoOK (UcP ans) ucKind y.gen aws' → StampsLe y.gen aws' →
      wpS rest Q E (afterCall s s') (SepProp.Satisfies (UcCells y aws' s.regs.rsp.toBitVec ∗ F)))
    (hend : ∀ (ra a' : Int64) (s' : MachineData),
      (ConLecheX86.Prove.Exit.GiveUpAt (callEntry s ra).noMem a' s'.noMem ∧
        a' = Kraken.Labels.label! "cl_exhausted") →
      (s'.dmem ⊨ SepProp.anyHeap ∗ F) → E a' s') :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  have hsp := callEntry_rsp s 0
  have hrl := s.regs.rsp.toBitVec.isLt
  have hsub : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hsplit : memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) =
      memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat) := by
    rw [memRegion_split_below (n := 8) (by lia), hsub]
  let y' : UArgs := { y with aws := aws }
  refine wpS_callR' htgt hc (x := y') (F := F) (D := 8) (by lia) (by decide) ?_ hal16 hdf ?_ ?_ ?_ ?_ ?_
  ·
    refine SepProp.entails_trans hmem ?_
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 ∗
      (UcCells y' aws (callEntry s 0).noMem.regs.rsp.toBitVec ∗ F)
    rw [hsp]
    simp only [UcCells, y']
    rw [hsplit]
    xent
  ·
    refine ⟨?_, ?_, ?_, ?_, ?_, hmd, hwf, har, hv, hspec, hal, hmo, hst, hlo, hA⟩
    · show (callEntry s 0).regs.r14.toBitVec = y.S
      simpa [callEntry, Reg64s.get64, Reg64s.set64] using h14
    · show (callEntry s 0).regs.r15.toBitVec = y.B
      simpa [callEntry, Reg64s.get64, Reg64s.set64] using h15
    · show (callEntry s 0).regs.rbx.toBitVec = y.A + 5242880#64
      simpa [callEntry, Reg64s.get64, Reg64s.set64] using hbx
    · show (callEntry s 0).regs.r13.toBitVec.toNat = y.md
      simpa [callEntry, Reg64s.get64, Reg64s.set64] using h13
    · show (callEntry s 0).regs.rdi.toBitVec.toNat = y.h
      simpa [callEntry, Reg64s.get64, Reg64s.set64] using hdi
  ·
    intro s' hres mm hmm
    obtain ⟨b, hb, hrax⟩ := hres
    obtain ⟨hh, hh1, hh2⟩ := hmm
    simp only [ucGoC, sepExists_sepConj_left, sepExists_sepConj_right] at hh1
    obtain ⟨aws', hh1⟩ := hh1
    dsimp only at hh1
    rw [sepConj_assoc (⌜_⌝), sepConj_pure_left_comm, pure_sepConj] at hh1
    obtain ⟨⟨hl', hm', hs', -⟩, hh1⟩ := hh1
    refine hret s' b aws' hb (by simpa [afterCall] using hrax) hl' hm' hs' mm ⟨hh, ?_, hh2⟩
    rw [hsp] at hh1
    refine (show _ ⊢ _ from ?_) hh hh1
    simp only [UcCells, y', Reg64s.get64]
    rw [hsplit]
    xent
  ·
    intro ra a' s' hg hm'
    exact hend ra a' s' hg hm'
  ·
    refine ⟨hrB, hrL, hrG, hwA, ?_⟩
    rw [hsp]; exact harea
  ·
    show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    exact StackArea.guard (slack := 0) harea (by lia)

end UcTopGo

namespace UcTopGo

/-- The ghost of the call of `uc_go` from `unres_class` at the mode `md`. -/
def yOf (x : CArgs) (md : Nat) (gen : BitVec 32) (aws : List (BitVec 64)) : UArgs :=
  ⟨x.S, x.B, x.st, x.img.us, md, x.A, aws, gen, x.lo, x.lim, x.h⟩

/-- The cells of `unres_class` that the call of `uc_go` does not take (beside the frame `UFrame`). -/
def GoF (x : CArgs) (f : Nat) : SepProp :=
  ((x.S + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗ ((x.S + 80#64) ↦₆₄ BitVec.ofNat 64 x.img.limit) ∗ ((x.S + 88#64) ↦₆₄ BitVec.ofNat 64 (x.img.limit - 3)) ∗
    HotCellsApp2 x.S x.img.tapp ∗
    HotCellsLam2 x.S x.img.tlam ∗
    HotCellsPi2 x.S x.img.tpi ∗
    EnvCells x.S x.e ∗ FuelCell x.S f ∗ LitCell x.S x.lr ∗ (ConLecheX86.Prove.Store.pointsToWords32 (x.S + 8192#64) x.hs) ∗ ((x.S + 928#64) ↦₆₄ x.A)

/-- The memory at `.go1` / `.go2` is `uc_go`'s cells and the rest. -/
theorem go_split (x : CArgs) (R : SepProp) (ra : Int64) (t : MachineData) (gen : BitVec 32)
    (aws : List (BitVec 64)) (f md : Nat) :
    UMem x R ra t gen aws f ⊢
      UcCells (yOf x md gen aws) aws (t.regs.rsp.toBitVec - 40#64) ∗ (GoF x f ∗ UFrame R ra t) := by
  simp only [UMem, TopCells, F2.Prove.F9.Cr.TopCells, UcCells, GoF, yOf, StoreCells2]
  xent

/-- After the call: the memory of the next cut (or of the end), with the area `aws'`. -/
theorem go_join (x : CArgs) (R : SepProp) (ra : Int64) (t : MachineData) (gen : BitVec 32)
    (aws aws' : List (BitVec 64)) (f md : Nat) :
    UcCells (yOf x md gen aws) aws' (t.regs.rsp.toBitVec - 40#64) ∗ (GoF x f ∗ UFrame R ra t) ⊢
      UMem x R ra t gen aws' f := by
  simp only [UMem, TopCells, F2.Prove.F9.Cr.TopCells, UcCells, GoF, yOf, StoreCells2]
  xent

/-- Everything but the caller's frame `R` dropped. -/
theorem go_drop (R : SepProp) (ra : Int64) (t : MachineData) (G P : SepProp) :
    P ∗ (G ∗ UFrame R ra t) ⊢ anyHeap ∗ R := by
  have h : P ∗ (G ∗ UFrame R ra t) ⊢ (P ∗ (G ∗ ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      memRegion (t.regs.rsp.toBitVec - 8#64) 8 ∗ memRegion (t.regs.rsp.toBitVec - 16#64) 8 ∗
      memRegion (t.regs.rsp.toBitVec - 24#64) 8 ∗ memRegion (t.regs.rsp.toBitVec - 32#64) 8 ∗
      memRegion (t.regs.rsp.toBitVec - 40#64) 8))) ∗ R := by
    simp only [UFrame]
    xent
  exact entails_trans h (sepConj_mono_left (entails_anyHeap _))

/-- `GoF` with the H area opened at slot 24 (the cell `movl 8288(%r14), %r13d` reads). -/
def GoF2 (x : CArgs) (f : Nat) : SepProp :=
  ((x.S + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗ ((x.S + 80#64) ↦₆₄ BitVec.ofNat 64 x.img.limit) ∗ ((x.S + 88#64) ↦₆₄ BitVec.ofNat 64 (x.img.limit - 3)) ∗
    HotCellsApp2 x.S x.img.tapp ∗
    HotCellsLam2 x.S x.img.tlam ∗
    HotCellsPi2 x.S x.img.tpi ∗
    EnvCells x.S x.e ∗ FuelCell x.S f ∗ LitCell x.S x.lr ∗
    ((x.S + 8288#64) ↦₃₂ x.hs.getD 24 0#32) ∗
    (ConLecheX86.Prove.Store.pointsToWords32 (x.S + 8192#64) (x.hs.take 24)) ∗
    (ConLecheX86.Prove.Store.pointsToWords32 (x.S + 8292#64) (x.hs.drop 25)) ∗ ((x.S + 928#64) ↦₆₄ x.A)

variable [XHost]

/-- **An end of `unres_class`** at a give-up whose label is in the model's class. -/
theorem top_end {x : CArgs} {R : SepProp} {ra : Int64} {t st : MachineData} {a : Int64}
    (hg : GiveUp a) (hcl : ClassAt (ucExit x) a) (h14 : st.regs.r14 = t.regs.r14)
    (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false) (hkept : Kept t st)
    (hm : st.dmem ⊨ anyHeap ∗ R) :
    ucTopC.Outcome 0 x R ra t ⟨st, a⟩ :=
  Or.inr ⟨⟨⟨hg, h14, h15, hdf, hkept⟩, hcl⟩, hm⟩

/-! ## The region `.go1`: the string-literal walk (`r13 = 0`) -/

theorem r_go1 {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F9.UcCodeR.code k)
    (hG : ∀ ans, (ucGoC ans).Meets 0 (Kraken.Labels.label! "uc_go"))
    (x : CArgs) (R : SepProp) (ra : Int64) (t : MachineData)
    (gen : BitVec 32) (aws : List (BitVec 64)) (f : Nat) :
    (cuts x R ra t).Region (ucTopC.Outcome 0 x R ra t) (.go1 gen aws f) := by
  xenter hk
  obtain ⟨⟨hsp, hbp, h12, hbx, h14, h15, hdf, hkept⟩, hent, hstr, hlen, hmo, hst, hf⟩ := hpre
  obtain ⟨hargs, hacc, hal, hretT⟩ := id hent
  obtain ⟨hS, hB, hdiT, hok, henv, hnode, hHN, hHW, hHS, hSL, hxal, hxst, hlolim, hlosp, hA, hxf⟩ := hargs
  obtain ⟨hsa, hea, hrH, hrL, hwG, hrW, hwA, harea⟩ := hacc
  have hrt := t.regs.rsp.toBitVec.isLt
  have hsp40 : (t.regs.rsp.toBitVec - 40#64).toNat = t.regs.rsp.toBitVec.toNat - 40 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hv : ∃ e, x.st.viewE? x.h = some e := by
    obtain ⟨v, hv⟩ := hnode; exact ⟨v, ConLecheX86.Prove.F9.Lp.viewE_of_node hv⟩
  have hlink := hasStrLitH_eq hok.wf hv
  have hex := ucExit_notStr hstr
  xrun hk
  refine wpS_callUcT (ans := ucAns x.st 0) (by xtgt) (hG _) (yOf x 0 gen aws) aws
    (F := GoF x f ∗ UFrame R ra t) ?_ ?_ ?_ ?_ ?_ ?_ (by show (0 : Nat) < 2 ^ 32; decide) hok.wf2 hok.arena
    hnode (ucAns_spec hok.wf) hlen hmo hst (by show x.lo.toNat + 16 ≤ x.lim.toNat; lia) hA
    hsa.2.1 hrL (RdOK.of_wr hwG) hwA ?_ ?_ ?_ hdf ?_ ?_
  ·
    show UMem x R ra t gen aws f ⊢ _
    rw [show s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 from hsp]
    exact go_split x R ra t gen aws f 0
  · show s.regs.r14.toBitVec = x.S
    rw [h14]; exact hS
  · show s.regs.r15.toBitVec = x.B
    rw [h15]; exact hB
  · exact hbx
  · rfl
  · exact hbp
  · show x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat
    rw [hsp, hsp40]; lia
  · have := harea.below (n := 48) (by lia)
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
    exact this
  · show s.regs.rsp.toBitVec.toNat % 16 = 0
    rw [hsp, hsp40]; lia
  ·
    intro s2 b aws' hb hrax2 hl' hm' hs'
    cases b
    ·
      have hr0 : s2.regs.rax.toBitVec = 0#64 := hrax2
      have hans : ucAns x.st 0 x.h = some false := hb
      xrun hk
      all_goals try (exfalso
                     have h : (BitVec.setWidth 32 s2.regs.rax.toBitVec == 0#32) = false := by assumption
                     rw [hr0] at h; exact absurd h (by decide))
      xatoms
      xend
      refine top_end GiveUp.decline (Or.inr ⟨.decline, ?_, rfl⟩) h14 h15 rfl hkept
        (Satisfies.mono (go_drop R ra t _ _) hm)
      rw [hex, hlink, hans]; rfl
    ·
      have hr1 : s2.regs.rax.toBitVec = 1#64 := hrax2
      have hans : ucAns x.st 0 x.h = some true := hb
      xrun hk
      all_goals try (exfalso
                     have h : BitVec.setWidth 32 s2.regs.rax.toBitVec = 0#32 := by assumption
                     rw [hr1] at h; exact absurd h (by decide))
      xatoms
      xcut (.men gen aws' f)
      · refine ⟨⟨hsp, hbp, h12, hbx, h14, h15, rfl, hkept⟩, hent, ?_, hl', hs', hf⟩
        rw [hex, hlink, hans]; rfl
      · rw [hsp] at hm
        exact Satisfies.mono (go_join x R ra t gen aws aws' f 0) hm
  ·
    intro ra' a' s' hg hm'
    exact Runs.done (Or.inl (top_end hg.1.1 (Or.inl hg.2) (hg.1.2.1.trans h14) (hg.1.2.2.1.trans h15)
      hg.1.2.2.2.1 (kept_trans hkept hg.1.2.2.2.2) (Satisfies.mono (go_drop R ra t _ _) hm')))

/-! ## The region `.go2`: the mention walk (`r13` = `sorryAx`'s name handle, H slot 24) -/

theorem r_go2 {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F9.UcCodeR.code k)
    (hG : ∀ ans, (ucGoC ans).Meets 0 (Kraken.Labels.label! "uc_go"))
    (x : CArgs) (R : SepProp) (ra : Int64) (t : MachineData)
    (gen : BitVec 32) (aws : List (BitVec 64)) (f : Nat) :
    (cuts x R ra t).Region (ucTopC.Outcome 0 x R ra t) (.go2 gen aws f) := by
  xenter hk
  obtain ⟨⟨hsp, hbp, h12, hbx, h14, h15, hdf, hkept⟩, hent, hexR, hlen, hmo, hst, hf⟩ := hpre
  obtain ⟨hargs, hacc, hal, hretT⟩ := id hent
  obtain ⟨hS, hB, hdiT, hok, henv, hnode, hHN, hHW, hHS, hSL, hxal, hxst, hlolim, hlosp, hA, hxf⟩ := hargs
  obtain ⟨hsa, hea, hrH, hrL, hwG, hrW, hwA, harea⟩ := hacc
  have hrt := t.regs.rsp.toBitVec.isLt
  have hsp40 : (t.regs.rsp.toBitVec - 40#64).toNat = t.regs.rsp.toBitVec.toNat - 40 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hv : ∃ e, x.st.viewE? x.h = some e := by
    obtain ⟨v, hv⟩ := hnode; exact ⟨v, ConLecheX86.Prove.F9.Lp.viewE_of_node hv⟩
  have hlink := mentionsSorryH_eq (md := sorryHOf x) hok.wf hSL.1 hv
  have hhs : 24 < x.hs.length := by have := hHS.1; lia
  have hS' : s.regs.r14.toBitVec = x.S := by rw [h14]; exact hS
  have hrd24 : RdOK (s.regs.r14.toBitVec + 8288#64) 4 := by
    have := hrH.sub 96 4 (by lia)
    rw [hS']; rwa [show x.S + 8192#64 + BitVec.ofNat 64 96 = x.S + 8288#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have hcell := ConLecheX86.Prove.Store.words32_cell (s.regs.r14.toBitVec + 8192#64) x.hs 24 hhs
  rw [show s.regs.r14.toBitVec + 8192#64 + BitVec.ofNat 64 (4 * 24) = s.regs.r14.toBitVec + 8288#64 by
    ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hcell
  simp only [UMem, TopCells, F2.Prove.F9.Cr.TopCells]
  rw [← hS', hcell]
  xrun hk
  xatoms
  refine wpS_callUcT (ans := ucAns x.st (sorryHOf x)) (by xtgt) (hG _) (yOf x (sorryHOf x) gen aws) aws
    (F := GoF2 x f ∗ UFrame R ra t) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hok.wf2 hok.arena
    hnode (ucAns_spec hok.wf) hlen hmo hst (by show x.lo.toNat + 16 ≤ x.lim.toNat; lia) hA
    hsa.2.1 hrL (RdOK.of_wr hwG) hwA ?_ ?_ ?_ hdf ?_ ?_
  ·
    show _ ⊢ UcCells (yOf x (sorryHOf x) gen aws) aws s.regs.rsp.toBitVec ∗ _
    rw [hS', hsp]
    simp only [UcCells, GoF2, yOf, StoreCells2]
    xent
  · exact hS'
  · show s.regs.r15.toBitVec = x.B
    rw [h15]; exact hB
  · exact hbx
  · show xv1.toNat = x.V.wk.get .sorryAxName
    have hlt := (x.hs.getD 24 0#32).isLt
    rw [← hxv1, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by lia)]
    exact hHS.2
  · exact hbp
  · show x.V.wk.get .sorryAxName < 2 ^ 32
    rw [← hHS.2]; exact (x.hs.getD 24 0#32).isLt
  · show x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat
    rw [hsp, hsp40]; lia
  · have := harea.below (n := 48) (by lia)
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
    exact this
  · show s.regs.rsp.toBitVec.toNat % 16 = 0
    rw [hsp, hsp40]; lia
  ·
    intro s2 b aws' hb hrax2 hl' hm' hs'
    cases b
    ·
      have hr0 : s2.regs.rax.toBitVec = 0#64 := hrax2
      have hans : ucAns x.st (sorryHOf x) x.h = some false := hb
      xrun hk
      all_goals try (exfalso
                     have h : (BitVec.setWidth 32 s2.regs.rax.toBitVec == 0#32) = false := by assumption
                     rw [hr0] at h; exact absurd h (by decide))
      xatoms
      xend
      refine top_end GiveUp.decline (Or.inr ⟨.decline, ?_, rfl⟩) h14 h15 rfl hkept
        (Satisfies.mono (go_drop R ra t _ _) hm)
      rw [hexR]; unfold restE; rw [hlink, hans]; rfl
    ·
      have hr1 : s2.regs.rax.toBitVec = 1#64 := hrax2
      have hans : ucAns x.st (sorryHOf x) x.h = some true := hb
      xrun hk
      all_goals try (exfalso
                     have h : BitVec.setWidth 32 s2.regs.rax.toBitVec = 0#32 := by assumption
                     rw [hr1] at h; exact absurd h (by decide))
      xatoms
      xend
      refine top_end GiveUp.reject (Or.inr ⟨.reject, ?_, rfl⟩) h14 h15 rfl hkept
        (Satisfies.mono (go_drop R ra t _ _) hm)
      rw [hexR]; unfold restE; rw [hlink, hans]; rfl
  ·
    intro ra' a' s' hg hm'
    exact Runs.done (Or.inl (top_end hg.1.1 (Or.inl hg.2) (hg.1.2.1.trans h14) (hg.1.2.2.1.trans h15)
      hg.1.2.2.2.1 (kept_trans hkept hg.1.2.2.2.2) (Satisfies.mono (go_drop R ra t _ _) hm')))

end UcTopGo

end ConLecheX86.F2.Prove.F9.Uc.R2.Top
