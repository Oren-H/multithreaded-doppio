import ConLecheX86.Prove.F9.ResolveC
import ConLecheX86.Compose.Bridge.RefinePost
import ConLecheX86.Prove.F9.PinsC.Iface
import ConLecheX86.M4a.Names
import ConLecheX86.M4a.ResWalk
import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86.Prove.Walk.Wrap
import ConLecheX86.Prove.F9.LpSpec
import ConLecheX86.Prove.Env.Contracts
import ConLecheX86.Prove.Walk.Memo
import ConLecheX86.Prove.F0.GiveUp
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Prove.F9.UcCrForm
import ConLecheX86.F2.Prove.F7.LitIface
import ConLecheX86.Prove.View.LitView
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.F2.Prove.F9.PinsC

namespace ConLecheX86.F2.Compose.Bridge.CrC

/-- The two spellings of a list of u32 cells are one. -/
theorem words32_eq (a : BitVec 64) (ws : List (BitVec 32)) :
    ConLecheX86.Prove.Store.pointsToWords32 a ws = X86WP.Heap.pointsToWords32 a ws :=
  (ConLecheX86.F2.Prove.F7.LitC.words32_eq a ws).symm

open ConLecheX86.F2.Prove.F9.Uc

/-- Under the pin view, the H slot `k.idx` of a well-known name `k` holds the view's handle of that name. -/
theorem slot_wk {st : Store} {hs : List (BitVec 32)} {wk : Wk} (hp : ConLecheX86.Prove.F9.Pin.PinsOK st hs) (hw : WkOK st wk)
    (hwf : st.WF) (k : WkN) : (hs.getD k.idx 0#32).toNat = wk.get k :=
  ConLecheX86.Link.decodeN_inj hwf (hp.name (ConLecheX86.Prove.F9.Pin.gN_wk k)) (hw k)

/-- `HWk` from the pin view and the view's well-known names. -/
theorem hwk_of {st : Store} {hs : List (BitVec 32)} {wk : Wk} (hp : ConLecheX86.Prove.F9.Pin.PinsOK st hs) (hw : WkOK st wk)
    (hwf : st.WF) : CrForm.HWk hs wk :=
  fun k _ => slot_wk hp hw hwf k

/-- `HNames` from the pin view and the literal word's basis. -/
theorem hnames_of {st : Store} {V : EnvV} {lr : BitVec 64} {hs : List (BitVec 32)}
    (hp : ConLecheX86.Prove.F9.Pin.PinsOK st hs) (hb : ConLecheX86.Prove.F7.LitOk.LitBasis st V lr hs) :
    CrForm.HNames st V lr hs := by
  refine ⟨by rw [hp.1]; decide, fun p hm => ?_, hb⟩
  rw [ConLecheX86.Prove.View.slotsOf_two_wk, ConLecheX86.Prove.View.wkSlots] at hm
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hm
  exact hp.name (ConLecheX86.Prove.F9.Pin.gN_wk k)

variable [XHost]

/-- **`crC` from `crTopC`**: the frame is the other tables' cells `T.cells`. -/
theorem crC_of_crTopC (T : Tables2)
    (h : CrForm.crTopC.Meets 0 (Kraken.Labels.label! "consts_resolve")) :
    (crC T).Meets 0 (Kraken.Labels.label! "consts_resolve") := by
  refine Contract.Meets.refine h ?_
  intro y t _ _ hargs hacc _
  obtain ⟨h14, h15, ⟨hrdi, w0, hnode⟩, hrep, hneed⟩ := hargs
  obtain ⟨⟨hsa, -, hea, hha, hwa⟩, -, hstk⟩ := hacc
  let c : CrForm.CArgs := ⟨y.x.S, y.x.B, y.x.st, y.x.img, y.x.V, y.x.e, y.x.f, y.x.lr, y.x.hs, y.x.lim, y.x.gen, y.x.wb,
    y.x.ws, y.x.lo, y.a, 0⟩
  refine ⟨c, T.cells y.x.S y.x.tv, ?_, ?_, ?_, ?_, fun _ hr => hr, fun _ _ he => he⟩
  ·
    show QCells y.x ∗ emp ∗ _ ⊢ CrForm.TopCells c c.gen c.aws c.f _ ∗ T.cells y.x.S y.x.tv
    simp only [QCells, ConLecheX86.Prove.F9.PinsC.WalkArea, ConLecheX86.Prove.F9.PinsB.LimitCell,
      ConLecheX86.Prove.F9.PinsB.HCells, CrForm.TopCells, ConLecheX86.F2.Prove.F9.Cr.TopCells, words32_eq,
      emp_sepConj, c]
    exact Entails.of_eq (by ac_rfl)
  ·
    refine ⟨h14, h15, hrdi, hrep.img, hrep.env, ⟨w0, hnode⟩, hnames_of hrep.pins hrep.lit,
      hwk_of hrep.pins hrep.okv.wk hrep.img.wf, hrep.wlen, hrep.stamps, ?_, hneed, hrep.wfit, hrep.fuel, hrep.res⟩
    have := hrep.slack
    simp only [ConLecheX86.Prove.F9.PinsB.cSlack] at this
    show y.x.lo.toNat + 64 ≤ y.x.lim.toNat
    lia
  ·
    exact ⟨hsa, hea, hha, RdOK.of_wr (hsa.state.sub 56 8 (by decide)), hsa.state.sub 532 4 (by decide),
      RdOK.of_wr (hsa.state.sub 928 8 (by decide)), hwa, hstk⟩
  ·
    intro s
    rintro hp ⟨h1, h2, hd, rfl, ⟨gen', aws', f', hh⟩, hT⟩
    dsimp only at hh
    rw [pure_sepConj] at hh
    obtain ⟨⟨hl, hsl, hf⟩, hc⟩ := hh
    refine ⟨{ y.x with gen := gen', ws := aws', f := f' }, ?_⟩
    show (⌜_⌝ ∗ _).holds _
    rw [pure_sepConj]
    refine ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hf, rfl, rfl, rfl, rfl⟩,
      ⟨hrep.img, hrep.tab, hrep.env, hrep.okv, hrep.pins, Nat.lt_of_le_of_lt hf hrep.fuel, hrep.slack, hl,
        hrep.wfit, hsl, hrep.lit, hrep.closed, hrep.res⟩⟩, ?_⟩
    have e : CrForm.TopCells c gen' aws' f' t.noMem.regs.rsp.toBitVec ∗ T.cells y.x.S y.x.tv ⊢
        QCells { y.x with gen := gen', ws := aws', f := f' } ∗ emp ∗
          memRegion y.x.lo (t.noMem.regs.rsp.toBitVec.toNat - y.x.lo.toNat) := by
      simp only [QCells, ConLecheX86.Prove.F9.PinsC.WalkArea, ConLecheX86.Prove.F9.PinsB.LimitCell,
        ConLecheX86.Prove.F9.PinsB.HCells, CrForm.TopCells, ConLecheX86.F2.Prove.F9.Cr.TopCells, words32_eq,
        emp_sepConj, c]
      exact Entails.of_eq (by ac_rfl)
    exact e _ ⟨h1, h2, hd, rfl, hc, hT⟩

end ConLecheX86.F2.Compose.Bridge.CrC
