import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.DivModPinGuards
import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.DivModPinModel
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.ArmsBase2
import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Bridge
import ConLecheX86.F2.Prove.F9.PinsC.DmGuardsIface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Prove.F9.PinsC.SubstAllIface
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.PinsV
import ConLecheX86.F2.Prove.PinsC16.ReadSpec
import ConLecheX86.F2.Prove.PinsC16.Spec
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.F9.PinsC.BridgeR
import ConLecheX86.Hand.F2.Prove.PinsC16.F9.PinsC.PinsVR

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLecheX86.Model.NatPins
open_if_ns ConLecheX86.F2.Prove.F9.Arms
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9.Decl (giveUpAt_of)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclRd RecAt)
open ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPin
namespace ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPinG

noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC ConLecheX86.Prove.F9.PinsC.C16

variable [XHost] {A : ArmsIR}

/-- **`dm_tp_check` with the stack need `n`** (`dmTpCheckC A W` is `aw_tpC A W ConLecheX86.Prove.F9.PinsC.C16.dmNeed`). -/
def aw_tpC (A : ArmsIR) (W : BitVec 64) (n : Nat) : Contract (AArgsR A ConLecheX86.Prove.F9.PinsC.C16.TCArgs) :=
  amCR A
    { regs := fun x t => t.regs.rdi.toBitVec = ConLecheX86.Prove.F9.PinsC.C16.blkAddr W x.a.k x.a.f ∧ x.a.k < 8 ∧ x.a.f < 11 ∧
        x.σ.pst.parsed[x.a.k]? = some x.a.q
      res := resZ, need := n }
    (fun x => liftC A.C (NatPins.checkTypePinsHF2 A.C (fvxR A x) (ConLecheX86.Prove.F9.PinsC.C16.tpsOf x.a.q x.a.f)) x.σ)

/-! ## Loads the region states itself (`xstep` takes a `MemRd` of the current memory by assumption) -/

/-- A load fact of the current memory, put in the context for the steps that follow. -/
theorem aw_wrd {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P : SepProp} {a : BitVec 64} {w : Width} {v : w.type} (hrd : X86WP.MemRd (Satisfies P) a w v)
    (k : X86WP.MemRd (Satisfies P) a w v → wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies P) := k hrd

omit [XHost] in
theorem aw_pick {P X Y F G : SepProp} (h1 : P ⊢ X ∗ G) (h2 : X ⊢ Y ∗ F) : P ⊢ Y ∗ (F ∗ G) :=
  entails_trans h1 (entails_trans (sepConj_mono_left h2) (Entails.of_eq (sepConj_assoc _ _ _)))

/-- The DECL words inside the arms' cells. -/
theorem aw_acells_dw (A : ArmsIR) (S B : BitVec 64) (d : DeclImg) (σ : DS A.C) (g : A.G) :
    ACellsR A S B d σ g ⊢ (d.db ↦₆₄* d.dw) ∗ ((((S + 1080#64) ↦₆₄ d.db) ∗ ((S + 1088#64) ↦₆₄ BitVec.ofNat 64 d.n) ∗
      ((S + 1096#64) ↦₆₄ BitVec.ofNat 64 d.cap) ∗ ((S + 1112#64) ↦₆₄ d.bb) ∗
      ((S + 1120#64) ↦₆₄ BitVec.ofNat 64 d.top) ∗ ((S + 1128#64) ↦₆₄ BitVec.ofNat 64 d.bcap) ∗
      (d.bb ↦₆₄* d.bw)) ∗ A.V S B σ g) := by
  unfold ACellsR DeclCells
  exact Entails.of_eq (by ac_rfl)

/-- A cell of the view inside the arms' cells. -/
theorem aw_acells_v (A : ArmsIR) (S B : BitVec 64) (d : DeclImg) (σ : DS A.C) (g : A.G) {Y F : SepProp}
    (h : A.V S B σ g ⊢ Y ∗ F) : ACellsR A S B d σ g ⊢ Y ∗ (F ∗ DeclCells S d) := by
  unfold ACellsR
  refine entails_trans (sepConj_mono_right h) (Entails.of_eq (by ac_rfl))

omit [XHost] in
/-- **The value word of DECL record `k`** (`movl 20(%rbx)`: the high half of word `4 k + 2`). -/
theorem aw_rd_val {Q F : SepProp} {d : DeclImg} (h : Q ⊢ (d.db ↦₆₄* d.dw) ∗ F) {kk v : Nat}
    (hj : 4 * kk + 2 < d.dw.length) (hv : (d.dw.getD (4 * kk + 2) 0#64).toNat / 2 ^ 32 = v) {addr : BitVec 64}
    (haddr : addr = d.db + BitVec.ofNat 64 (32 * kk) + 20#64) :
    X86WP.MemRd (Satisfies Q) addr .W32 (BitVec.ofNat 32 v) := by
  have hr := MemRd.of_words64_word (w := .W32) (j := 4 * kk + 2) (o := 4) h (by decide) hj
  have ea : d.db + BitVec.ofNat 64 (8 * (4 * kk + 2)) + BitVec.ofNat 64 4 = addr := by
    rw [haddr]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have ev : ((d.dw.getD (4 * kk + 2) 0#64 >>> (8 * 4)).setWidth (Width.W32).bits) = BitVec.ofNat 32 v := by
    apply BitVec.eq_of_toNat_eq
    have := (d.dw.getD (4 * kk + 2) 0#64).isLt
    simp only [Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      BitVec.toNat_ofNat]
    rw [← hv]
  rw [ea, ev] at hr
  exact hr

omit [XHost] in
/-- A u32 load at a 64-bit cell holding a number. -/
theorem aw_rd_lo {Q F : SepProp} {a w : BitVec 64} (h : Q ⊢ (a ↦₆₄ w) ∗ F) {n : Nat} (hw : w = BitVec.ofNat 64 n) :
    X86WP.MemRd (Satisfies Q) a .W32 (BitVec.ofNat 32 n) := by
  have hr := MemRd.of_pts64_low (w := .W32) h
  rw [hw] at hr
  have e : (BitVec.ofNat 64 n).setWidth (Width.W32).bits = BitVec.ofNat 32 n := by
    apply BitVec.eq_of_toNat_eq
    simp only [Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    exact Nat.mod_mod_of_dvd n (by decide)
  rw [e] at hr
  exact hr

omit [XHost] in
/-- A handle below `2^32` survives `movl` (zero-extended). -/
theorem aw_zext32 {n : Nat} (h : n < 2 ^ 32) : (BitVec.setWidth 64 (BitVec.ofNat 32 n)).toNat = n := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt h]; exact Nat.mod_eq_of_lt (by lia)

/-! ## The pin and the value are live -/

/-- The op `f`'s pin of a parsed variant is a node of the store. -/
theorem aw_pin_live {T : Tables2} (hP : PinsCIR A T) {σ : DS A.C} (hds : PinsDSOKR A σ) {kr f : Nat}
    {q : Pins.PinSetH} {N : Name} (hq : σ.pst.parsed[kr]? = some q) (hf : natDivModNames[f]? = some N) :
    A.LiveH σ (q.pins.getD f 0) := by
  obtain ⟨-, ⟨-, hsz, hdec⟩, -, hwf⟩ := hds
  have hk : kr < σ.pst.parsed.size := by
    rcases Nat.lt_or_ge kr σ.pst.parsed.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at hq; simp at hq
  have he : σ.pst.parsed[kr] = q := by
    rw [Array.getElem?_eq_getElem hk] at hq; exact Option.some.inj hq
  have hd := hdec kr hk
  rw [he] at hd
  obtain ⟨ps, hps⟩ : ∃ ps, (Pins.pinsOfBuf σ.pst.buf)[kr]? = some ps :=
    ⟨_, List.getElem?_eq_getElem (by lia)⟩
  rw [hps] at hd
  obtain ⟨hpin, -, -⟩ := DivModPinModel.decSet_op hd hf
  obtain ⟨w, hw⟩ := ConLecheX86.Link.dE_view hpin
  have hn := ConLecheX86.Link.node?_of_viewE hw
  refine hP.live_mpr σ _ hwf ?_
  simp only [Store.node?, Option.map_eq_some_iff] at hn
  obtain ⟨ent, hent, -⟩ := hn
  exact ⟨ent, hent⟩

/-- The pin of the op `f` is an expression node. -/
theorem aw_pin_dec {σ : DS A.C} (hds : PinsDSOKR A σ) {kr f : Nat} {q : Pins.PinSetH} {N : Name}
    (hq : σ.pst.parsed[kr]? = some q) (hf : natDivModNames[f]? = some N) :
    ((A.C.store σ.core).decodeE (q.pins.getD f 0)).isSome := by
  obtain ⟨-, ⟨-, hsz, hdec⟩, -, hwf⟩ := hds
  have hk : kr < σ.pst.parsed.size := by
    rcases Nat.lt_or_ge kr σ.pst.parsed.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at hq; simp at hq
  have he : σ.pst.parsed[kr] = q := by
    rw [Array.getElem?_eq_getElem hk] at hq; exact Option.some.inj hq
  have hd := hdec kr hk
  rw [he] at hd
  obtain ⟨ps, hps⟩ : ∃ ps, (Pins.pinsOfBuf σ.pst.buf)[kr]? = some ps :=
    ⟨_, List.getElem?_eq_getElem (by lia)⟩
  rw [hps] at hd
  obtain ⟨hpin, -, -⟩ := DivModPinModel.decSet_op hd hf
  obtain ⟨w, hw⟩ := ConLecheX86.Link.dE_view hpin
  exact ConLecheX86.Link.decodeE_isSome_of_view hwf.toWF hw

omit [XHost] in
/-- The op block `f` of the parsed record `k`. -/
theorem aw_opblk {ps : Pins.PinSt} {recs : List (BitVec 64)} {kr f : Nat} {q : Pins.PinSetH}
    (hR : ConLecheX86.Prove.F9.PinsC.C16.PinRecsOK ps recs) (hq : ps.parsed[kr]? = some q) (hf : f < 11) :
    ConLecheX86.Prove.Pins.OpBlockOK recs (256 * kr + 16 + 16 * f) (q.pins.getD f 0) (q.proofs.getD f [])
      (q.typePins.getD f []) := by
  obtain ⟨_, _, hrec⟩ := hR
  have hk : kr < ps.parsed.size := by
    rcases Nat.lt_or_ge kr ps.parsed.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at hq; simp at hq
  have he : ps.parsed[kr] = q := by
    rw [Array.getElem?_eq_getElem hk] at hq; exact Option.some.inj hq
  have := (hrec kr hk).2.2.2.2 f hf
  rw [he] at this
  exact this

theorem aw_pin_cell {T : Tables2} {W : BitVec 64} (hV : PinsVIR A T W) (S B : BitVec 64) (σ : DS A.C) (g : A.G)
    (lo : BitVec 64) (hlo : A.LoOK g lo) {kr f : Nat} {q : Pins.PinSetH} (hq : σ.pst.parsed[kr]? = some q)
    (hk8 : kr < 8) (hf : f < 11) (hA : A.Acc S B) (hH : VHeldR A S B σ g) :
    ∃ F, (A.V S B σ g ⊢ (ConLecheX86.Prove.F9.PinsC.C16.blkAddr W kr f ↦₆₄ BitVec.ofNat 64 (q.pins.getD f 0)) ∗ F) ∧ RdOK (ConLecheX86.Prove.F9.PinsC.C16.blkAddr W kr f) 4 := by
  obtain ⟨xq, recs, F, hsplit, hR, hWfit, hWacc, -⟩ := hV.splitR S B σ g lo hlo hH
  have hb := aw_opblk hR hq hf
  have hlen : recs.length = 2048 := hR.1
  have hj : 256 * kr + 16 + 16 * f < recs.length := by lia
  have ea : ConLecheX86.Prove.F9.PinsC.C16.blkAddr W kr f = W + BitVec.ofNat 64 (8 * (256 * kr + 16 + 16 * f)) := by
    unfold ConLecheX86.Prove.F9.PinsC.C16.blkAddr; congr 2; lia
  refine ⟨QCells xq ∗ ((W ↦₆₄* recs.take (256 * kr + 16 + 16 * f)) ∗
    ((W + BitVec.ofNat 64 (8 * (256 * kr + 16 + 16 * f)) + 8#64) ↦₆₄* recs.drop (256 * kr + 16 + 16 * f + 1))) ∗ F,
    entails_trans hsplit ?_, ?_⟩
  · rw [words_cell W recs _ hj, ← hb.1, ← ea]
    exact Entails.of_eq (by ac_rfl)
  · refine RdOK.within_wr (hWacc hA) ?_
    have e : (ConLecheX86.Prove.F9.PinsC.C16.blkAddr W kr f - W).toNat = 2048 * kr + 128 + 128 * f := by
      unfold ConLecheX86.Prove.F9.PinsC.C16.blkAddr
      have : 2048 * kr + 128 + 128 * f < 2 ^ 64 := by lia
      ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    lia

theorem aw_keep (hFL : FvLift A) {x : AArgsR A RecK} {cv : CValH} {v : Handle} {hh : ReducibilityHint} {N : Name}
    {f : Nat} {σ : DS A.C} {g : A.G} (hK : Keep A x cv v hh N f σ g) {σ' : DS A.C} {g' : A.G}
    (hs : σ' = { σ with core := σ'.core }) (hg : A.Grows σ g σ' g') : Keep A x cv v hh N f σ' g' := by
  obtain ⟨c, rfl⟩ : ∃ c, σ' = { σ with core := c } := ⟨_, hs⟩
  refine ⟨hK.hrec, hK.f8, hK.fN, hK.dN, hK.vD, hK.wf0, hK.env0, ?_, A.grows_trans hK.grows hg, A.lo_grows _ _ _ _ _ hg hK.lo,
    (hFL σ g c g' hg).trans hK.fv⟩
  have h2 := hK.same
  generalize σ.pst = p at *
  rw [h2]

section Regions

variable {T : Tables2} {W : BitVec 64} {k : Nat} (hk : XInfixAt code k)
  (x : AArgsR A RecK) (cv : CValH) (v : Handle) (hh : ReducibilityHint)
  (R : SepProp) (ra : Int64) (t : MachineData) (hargs : (divModCR A).args x t) (hacc : (divModCR A).acc x t)
  (hal : t.regs.rsp.toBitVec.toNat % 16 = 8)
  (hK : ∀ pins pst inl wk V ciF2, A.K.divModPinH pins pst inl wk V ciF2 =
      NatPins.checkDivModPinHF2 A.C pins pst inl V ciF2 ciF2.cv.name)

include hk hargs hacc hal in
/-- **The attempt**: `dm_tp_check` (0: the next round), `defeq(value', pin, 0)` (0: the next round), then the
certificate check loop from 0. -/
theorem r_attempt (hP : PinsCIR A T) (hV : PinsVIR A T W) (hFL : FvLift A) (hGE : GrowsExt A) (nT : Nat) (hnT : nT ≤ 1904)
    (hDTC : (aw_tpC A W nT).Meets 0 (Kraken.Labels.label! "dm_tp_check"))
    (hD : (defeqDCR A).Meets 0 (Kraken.Labels.label! "defeq"))
    (N : Name) (f : Nat) (σ : DS A.C) (g : A.G) (stS : List (List Handle × Handle)) (kr : Nat)
    (q : Pins.PinSetH) (sps : List Handle) (stw spw : List (BitVec 32)) :
    (cuts A T W x cv v hh R ra t).Region ((divModCR A).Outcome 0 x R ra t)
      (.attempt N f σ g stS kr q sps stw spw) := by
  xenter hk
  obtain ⟨⟨hsp, h14, h15, hdf, hkept, hbx⟩, hkp, ⟨hk8, hq, hbp, hst, hspo, hnp⟩, hlen, h13, hW, hEx⟩ := hpre
  obtain ⟨hsr, hsw, hsa8, hstk8, h1904⟩ := stk_of hargs hacc hsp
  obtain ⟨h14t, h15t, ⟨⟨-, -, hrecOK⟩, -⟩, -, -⟩ := hargs
  obtain ⟨⟨hA, hdacc⟩, -⟩ := hacc
  have h14S : s.regs.r14.toBitVec = x.S := by rw [h14]; exact h14t
  have h15B : s.regs.r15.toBitVec = x.B := by rw [h15]; exact h15t
  have ht : fpOf t = s.regs.rsp.toBitVec := hsp.symm
  simp only [MemC, StackCells, FrameCells, ACellsR]
  rw [ht]
  xrun hk
  xcallHe hDTC with (⟨x.S, x.B, x.d, σ, g, x.lo, ⟨kr, f, q⟩⟩ : AArgsR A ConLecheX86.Prove.F9.PinsC.C16.TCArgs) (frame := F)
  case hd => decide
  case hmem =>
    simp only [aw_tpC, amCR, ACellsR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero]
    xnormt
    xent
  case hal =>
    show s.regs.rsp.toBitVec.toNat % 16 = 0
    have := hal; rw [fp_eq hsp] at this; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs =>
    simp only [aw_tpC, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨h14S, h15B, ⟨hbp, hk8, Nat.lt_of_lt_of_le hkp.f8 (by decide), hq⟩, hkp.lo, ?_⟩
    show x.lo.toNat + nT ≤ (s.regs.rsp.toBitVec - 8#64).toNat
    lia
  case hacc =>
    simp only [aw_tpC, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨⟨hA, hdacc⟩, hsa8⟩
  case hstk => simp only [Reg64s.get64]; exact hstk8
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14 h15 hkept, by xdrop hm'⟩))
  case hret =>
  intro s2 _
  simp only [aw_tpC, amCR]
  refine wpS_open2 (fun bv p hp => ?_)
  obtain ⟨hm1, hres1, hg1⟩ := hp
  xrun hk
  ·
    rename_i _ hz
    have hbv : bv = false := by
      cases bv
      · rfl
      · exfalso
        exact absurd hz (hres1.2 rfl)
    subst hbv
    obtain ⟨e1, hs1⟩ := liftC_ok hm1
    have hk1 : Keep A x cv v hh N f p.1 p.2 := aw_keep hFL hkp hs1 hg1
    have hps : p.1.pst = σ.pst := by rw [hs1]
    have e1' : checkTypePinsHF2 A.C (fvxR A x) (ConLecheX86.Prove.F9.PinsC.C16.tpsOf q f) σ.core = .ok (false, p.1.core) := by
      rw [← hkp.fv]; exact e1
    xcut (.next N f p.1 p.2 stS kr stw spw (npW sps))
    · refine ⟨⟨hsp, h14, h15, rfl, hkept, hbx⟩, hk1, hk8, hst, hspo.1, hlen, ?_, (hEx.grows hGE hg1).stmts⟩
      rw [hW, hps]
      exact DivModPinModel.att_tp_false (mdOf A x cv v N stS) (rdOf kr σ.pst (x.σ.pins.drop (kr + 1)) q f) sps e1'
    · simp only [MemC, StackCells, FrameCells]
      rw [ht]
      xsep hm
    · simp only [rb]; lia
  ·
    rename_i _ hnz
    have hbv : bv = true := by
      cases bv
      · exfalso
        simp only [resZ, afterCall] at hres1
        have hne : BitVec.setWidth 32 s2.regs.rax.toBitVec ≠ 0#32 := by simpa using hnz
        exact absurd (hres1.1 hne) (by simp)
      · rfl
    subst hbv
    obtain ⟨e1, hs1⟩ := liftC_ok hm1
    have hk1 : Keep A x cv v hh N f p.1 p.2 := aw_keep hFL hkp hs1 hg1
    have hps : p.1.pst = σ.pst := by rw [hs1]
    have hq1 : p.1.pst.parsed[kr]? = some q := by rw [hps]; exact hq
    have e1' : checkTypePinsHF2 A.C (fvxR A x) (ConLecheX86.Prove.F9.PinsC.C16.tpsOf q f) σ.core = .ok (true, p.1.core) := by
      rw [← hkp.fv]; exact e1
    obtain ⟨hkn, hshape, hrecat, hrlive⟩ := hrecOK
    rw [hkp.hrec] at hrecat hrlive
    have hvw : (x.d.dw.getD (4 * x.a.k + 2) 0#64).toNat / 2 ^ 32 = v := hrecat.2.2.1
    have hj : 4 * x.a.k + 2 < x.d.dw.length := by have := hshape.1; have := hshape.2.1; lia
    have hlv : A.LiveH p.1 v := A.live_grows (A.grows_trans hkp.grows hg1) hrlive.2.1
    have hv32 : v < 2 ^ 32 := A.live_lt hlv
    have hlo1 : A.LoOK p.2 x.lo := hk1.lo
    refine wpS_held (V := A.V x.S x.B p.1 p.2) (Rest := ?restH1) ?entH1 (fun hH1 => ?_)
    case entH1 =>
      simp only [ACellsR]
      xent
    obtain ⟨_, _, -, -, -, -, -, -, -, -, hds1, -, -⟩ := hV.pv x.S x.B p.1 p.2 x.lo kr hlo1 hH1
    have hlp : A.LiveH p.1 (q.pins.getD f 0) := aw_pin_live hP hds1 hq1 hkp.fN
    have hp32 : q.pins.getD f 0 < 2 ^ 32 := A.live_lt hlp
    obtain ⟨Fp, hpc, hrdb⟩ := aw_pin_cell hV x.S x.B p.1 p.2 x.lo hlo1 hq1 hk8 (Nat.lt_of_lt_of_le hkp.f8 (by decide)) hA hH1
    have hrdp : RdOK s.regs.rbp.toBitVec 4 := by rw [hbp]; exact hrdb
    have hk64 : 32 * x.a.k + 20 < 2 ^ 64 := by have := hshape.2.1; have := hshape.2.2; lia
    have hrdv : RdOK (s.regs.rbx.toBitVec + 20#64) 4 := by
      refine RdOK.within hdacc.2.1 ?_
      have e : (s.regs.rbx.toBitVec + 20#64 - x.d.db).toNat = 32 * x.a.k + 20 := by
        rw [hbx]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      lia
    refine aw_wrd (a := s.regs.rbx.toBitVec + 20#64)
      (aw_rd_val (aw_pick (by xent) (aw_acells_dw A x.S x.B x.d p.1 p.2)) hj hvw (by rw [hbx])) (fun hr1 => ?_)
    refine aw_wrd (a := s.regs.rbp.toBitVec)
      (by rw [hbp]; exact aw_rd_lo (aw_pick (by xent) (aw_acells_v A x.S x.B x.d p.1 p.2 hpc)) rfl)
      (fun hr2 => ?_)
    xrun hk
    xcallHe hD with (⟨x.S, x.B, x.d, p.1, p.2, x.lo, ⟨0, v, q.pins.getD f 0⟩⟩ : AArgsR A DArgs) (frame := F2)
    case hd => decide
    case hmem =>
      simp only [defeqDCR, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero]
      xnormt
      xent
    case hal =>
      show s.regs.rsp.toBitVec.toNat % 16 = 0
      have := hal; rw [fp_eq hsp] at this; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => rfl
    case hargs =>
      simp only [defeqDCR, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨h14S, h15B, ⟨aw_zext32 hv32, aw_zext32 hp32, rfl,
        ⟨hlv, A.dec_grows (A.grows_trans hkp.grows hg1) hrlive.2.2⟩, ⟨hlp, aw_pin_dec hds1 hq1 hkp.fN⟩⟩, hlo1, ?_⟩
      show x.lo.toNat + 0 ≤ (s.regs.rsp.toBitVec - 8#64).toNat
      lia
    case hacc =>
      simp only [defeqDCR, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      exact ⟨⟨hA, hdacc⟩, hsa8⟩
    case hstk => simp only [Reg64s.get64]; exact hstk8
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14 h15 hkept, by xdrop hm'⟩))
    case hret =>
    intro s3 _
    simp only [defeqDCR, amCR]
    refine wpS_open2 (fun bd p2 hp => ?_)
    obtain ⟨hm2, hres2, hg2⟩ := hp
    obtain ⟨e2, hs2⟩ := liftC_ok hm2
    have hk2 : Keep A x cv v hh N f p2.1 p2.2 := aw_keep hFL hk1 hs2 hg2
    have hps2 : p2.1.pst = σ.pst := by rw [hs2]; exact hps
    have e2' : A.C.defeq (fvxR A x) 0 v (q.pins.getD f 0) p.1.core = .ok (bd, p2.1.core) := by
      rw [← hk1.fv]; exact e2
    xrun hk
    ·
      have hz : BitVec.setWidth 32 s3.regs.rax.toBitVec = 0#32 := by assumption
      have hbd : bd = false := by
        cases bd
        · rfl
        · exfalso
          exact absurd hz (hres2.2 rfl)
      subst hbd
      xcut (.next N f p2.1 p2.2 stS kr stw spw (npW sps))
      · refine ⟨⟨hsp, h14, h15, rfl, hkept, hbx⟩, hk2, hk8, hst, hspo.1, hlen, ?_,
          ((hEx.grows hGE hg1).grows hGE hg2).stmts⟩
        rw [hW, hps2]
        exact DivModPinModel.att_df_false (mdOf A x cv v N stS) (rdOf kr σ.pst (x.σ.pins.drop (kr + 1)) q f) sps
          e1' e2'
      · simp only [MemC, StackCells, FrameCells]
        rw [ht]
        xsep hm
      · simp only [rb]; lia
    ·
      have hnz : (BitVec.setWidth 32 s3.regs.rax.toBitVec == 0#32) = false := by assumption
      have hbd : bd = true := by
        cases bd
        · exfalso
          simp only [resZ, afterCall] at hres2
          have hne : BitVec.setWidth 32 s3.regs.rax.toBitVec ≠ 0#32 := by simpa using hnz
          exact absurd (hres2.1 hne) (by simp)
        · rfl
      subst hbd
      xcut (.cc N f p2.1 p2.2 stS kr q sps stw spw 0)
      · refine ⟨⟨hsp, h14, h15, rfl, hkept, hbx⟩, hk2, ⟨hk8, by rw [hps2]; exact hq, hbp, hst, hspo, hnp⟩, hlen,
          trivial, h13, Nat.zero_le _, ?_, (hEx.grows hGE hg1).grows hGE hg2⟩
        rw [hW, hps2]
        exact DivModPinModel.att_df_true (mdOf A x cv v N stS) (rdOf kr σ.pst (x.σ.pins.drop (kr + 1)) q f) sps
          e1' e2'
      · simp only [MemC, StackCells, FrameCells]
        rw [ht]
        xsep hm
      · simp only [rb]; lia

end Regions

end

end ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPinG
