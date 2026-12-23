import ConLecheX86.F2.Prove.F11.Blk.IndDeclH56
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockRep
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.GateKeep
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.InstallBlockV
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.Blk.CrecMakeForms
import ConLecheX86.F2.Prove.F11.Blk.CtorGroupsC
import ConLecheX86.F2.Prove.F11.Blk.IndDeclCode
import ConLecheX86.F2.Prove.F11.Blk.IndDeclOvl112
import ConLecheX86.F2.Prove.F11.Blk.IndDeclT4
import ConLecheX86.F2.Prove.F11.Blk.IndDeclT456
import ConLecheX86.F2.Prove.F11.Blk.IndDeclT5
import ConLecheX86.F2.Prove.F11.Blk.IndDeclT6
import ConLecheX86.F2.Prove.F11.Blk.IndDeclTail
import ConLecheX86.F2.Prove.F11.Blk.InstallFlagsX
import ConLecheX86.F2.Prove.F11.Blk.InstallForms
import ConLecheX86.F2.Prove.F11.Blk.InstallLemmas
import ConLecheX86.F2.Prove.F11.Blk.InstallLendF
import ConLecheX86.F2.Prove.F11.Blk.MemberCountsC
import ConLecheX86.F2.Prove.F11.DgenSpec
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G0.Contracts2
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.RoomLend
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.TierLendXW
import ConLecheX86.F2.Prove.F11.TierLendXWP
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.F2.Prove.F9.LpsEq
import ConLecheX86.F2.Prove.F9.LpsHas
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Model2.Copy1

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.Prove.F11.G2
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G2

namespace ConLecheX86.F2.Prove.F11.Blk
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Blk

variable [XHost]

/-- **The cells of two word records appended are the two records' cells.** -/
theorem wrCells_append : ∀ (W₁ W₂ : WR), WRCells (W₁ ++ W₂) = WRCells W₁ ∗ WRCells W₂
  | [], W₂ => by simp only [List.nil_append, WRCells, emp_sepConj]
  | c :: W₁, W₂ => by
    rw [List.cons_append, WRCells, WRCells, wrCells_append W₁ W₂, sepConj_assoc]

/-- **One entry's cells.** -/
theorem wrCells_one (a : BitVec 64) (es : List (BitVec 64)) : WRCells [(a, es)] = (a ↦₆₄* es) := by
  simp only [WRCells, sepConj_emp]

theorem inPay_entails_ipPay {T : TierI} (y : IArgs T InA) (cs : List CInfoH) (σ' : RState) (s : MachineData)
    (ovlN : BitVec 64) (s' : MachineData) (rt' : BitVec 64) :
    inPay T y cs σ' s ovlN s' rt' ⊢
      ∃∗ dws : List (BitVec 64), ∃∗ rws : List (BitVec 64), ∃∗ W : WR, ∃∗ fvs : List RecRuleFireH,
        ⌜((afterCall (atInstall s ovlN) s').noMem).regs.rax.toBitVec = y.rt ∧
          (∃ tbs, y.a.ts = tbs.filterMap id ∧
            DLAt y.a.b y.a.R (W ++ [(y.a.q, y.a.qws)]) cs tbs fvs dws) ∧
          WRLay (y.rt + BitVec.ofNat 64 (8 * dws.length)) W rws ∧
          y.rt.toNat + 8 * dws.length + 8 * rws.length = rt'.toNat ∧
          ∀ fv ∈ fvs, ConLecheX86.Prove.F7.FireLive σ'.store fv⌝ ∗
        (WRCells y.a.R ∗ ((y.rt ↦₆₄* dws) ∗ WRCells (W ++ [(y.a.q, y.a.qws)]))) := by
  simp only [inPay, inOutL, inOutF, sepConj_sepExists]
  refine sepExists_elim fun fvs => sepExists_elim fun dws => sepExists_elim fun rws => sepExists_elim fun W => ?_
  rw [sepConj_left_comm (inWr T y), sepConj_left_comm (WRCells y.a.R)]
  refine pure_elim fun hfl => ?_
  rw [sepConj_left_comm (inWr T y), sepConj_left_comm (WRCells y.a.R)]
  refine pure_elim fun hpu => ?_
  obtain ⟨hrax, htbs, hlay, htop⟩ := hpu
  refine entails_trans ?_ (sepExists_intro dws)
  refine entails_trans ?_ (sepExists_intro rws)
  refine entails_trans ?_ (sepExists_intro W)
  refine entails_trans ?_ (sepExists_intro fvs)
  refine entails_trans ?_ (pure_intro ⟨hrax, htbs, hlay, htop, hfl⟩)
  rw [wrCells_append, wrCells_one, inWr, wrLay_cells W _ rws hlay]
  xent

/-- **A record that tiles a readable run is readable, entry by entry.** -/
theorem wrAcc_of_wrLay : ∀ (W : WR) (base : BitVec 64) (ws : List (BitVec 64)),
    WRLay base W ws → RdOK base (8 * ws.length) → WRAcc W
  | [], _, _, _, _ => trivial
  | (a, es) :: rest, base, ws, h, hrd => by
    obtain ⟨rfl, tl, rfl, hrest⟩ := h
    refine ⟨hrd.within ?_, wrAcc_of_wrLay rest _ tl hrest (hrd.sub (8 * es.length) (8 * tl.length) ?_)⟩
    · simp only [BitVec.sub_self, BitVec.toNat_ofNat, List.length_append]
      omega
    · simp only [List.length_append]; omega

/-- **Two records appended are readable when both are.** -/
theorem wrAcc_append : ∀ (W₁ W₂ : WR), WRAcc W₁ → WRAcc W₂ → WRAcc (W₁ ++ W₂)
  | [], _, _, h₂ => by simpa using h₂
  | _ :: W₁, W₂, h₁, h₂ => ⟨h₁.1, wrAcc_append W₁ W₂ h₁.2 h₂⟩

/-- **The bridge under a frame**: hop 2 holds `IAt`'s whole assertion, so the heap satisfies `inPay` only beside
some rest `Q`. The witnesses and the pure facts are the same; the rest rides along untouched. -/
theorem sat_inPay_ipPay_frame {T : TierI} (y : IArgs T InA) (cs : List CInfoH) (σ' : RState) (s : MachineData)
    (ovlN : BitVec 64) (s' : MachineData) (rt' : BitVec 64) (Q : SepProp) {m : Mem 64}
    (h : m ⊨ inPay T y cs σ' s ovlN s' rt' ∗ Q) :
    ∃ (dws rws : List (BitVec 64)) (W : WR) (fvs : List RecRuleFireH),
      ((afterCall (atInstall s ovlN) s').noMem).regs.rax.toBitVec = y.rt ∧
      (∃ tbs, y.a.ts = tbs.filterMap id ∧
        DLAt y.a.b y.a.R (W ++ [(y.a.q, y.a.qws)]) cs tbs fvs dws) ∧
      WRLay (y.rt + BitVec.ofNat 64 (8 * dws.length)) W rws ∧
      y.rt.toNat + 8 * dws.length + 8 * rws.length = rt'.toNat ∧
      (∀ fv ∈ fvs, ConLecheX86.Prove.F7.FireLive σ'.store fv) ∧
      m ⊨ (WRCells y.a.R ∗ ((y.rt ↦₆₄* dws) ∗ WRCells (W ++ [(y.a.q, y.a.qws)]))) ∗ Q := by
  have h' := Satisfies.mono (sepConj_mono_left (inPay_entails_ipPay y cs σ' s ovlN s' rt')) h
  simp only [sepExists_sepConj] at h'
  obtain ⟨hp, ⟨dws, rws, W, fvs, hh⟩, hkm⟩ := h'
  obtain ⟨hA, hB, hdAB, rfl, ⟨h₁, h₂, _hd, rfl, ⟨rfl, hpu⟩, hcells⟩, hQ⟩ := hh
  refine ⟨dws, rws, W, fvs, hpu.1, hpu.2.1, hpu.2.2.1, hpu.2.2.2.1, hpu.2.2.2.2,
    ⟨h₂.union hB, ⟨h₂, hB, ?_, rfl, hcells, hQ⟩, by simpa using hkm⟩⟩
  simpa using hdAB

/-! ## `hpay`: hop 2's whole first half, for the ghost the heap names -/

theorem inPay_hpay {T : TierI} (y : IArgs T InA) (cs : List CInfoH) (σ' : RState) (s : MachineData)
    (ovlN : BitVec 64) (s' : MachineData) (rt' : BitVec 64)
    (z : IArgs T Iota.BR) (E : EnvT) (wk : Wk)
    (hzfe : z.fe = EnvV.pushAll cs (EnvV.ofT E wk))
    (hblk : (y.a.b.bb, y.a.b.bw) ∈ y.a.R)
    (htopb : y.a.b.top ≤ y.a.b.bw.length)
    (hroacc : ROAcc y.a.R) (hbacc : y.a.b.acc)
    (hqacc : RdOK y.a.q (8 * y.a.qws.length))
    (hracc : IbRoomAcc y.S y.rt y.rl) (hrtle : rt'.toNat ≤ y.rl.toNat)
    (hlive : ∀ σ₂ : RState, z.σ.store.Ext σ₂.store →
      (∀ ciF2 ∈ cs, CInfoLive σ₂.store ciF2) ∧ (∀ tb ∈ y.a.ts, TabLive σ₂.store tb) ∧
        ∀ ciF2 ∈ cs, RhsLive σ₂.store ciF2)
    (hzs : σ'.store.Ext z.σ.store)
    (m : Mem 64) (Q : SepProp) (hm : m ⊨ inPay T y cs σ' s ovlN s' rt' ∗ Q) :
    ∃ a6 : IpA,
      ((a6.b.bb, a6.b.bw) ∈ a6.R ∧
        (afterCall (atInstall s ovlN) s').regs.rax.toBitVec = a6.dl ∧
        DLAt a6.b a6.R a6.W a6.cs a6.tbs a6.fvs a6.dws ∧ a6.b.top ≤ a6.b.bw.length ∧
        (∀ σ₂ : RState, z.σ.store.Ext σ₂.store →
          (∀ ciF2 ∈ a6.cs, CInfoLive σ₂.store ciF2) ∧
            (∀ tb ∈ a6.tbs.filterMap id, TabLive σ₂.store tb) ∧
              (∀ ciF2 ∈ a6.cs, RhsLive σ₂.store ciF2) ∧
                ∀ fv ∈ a6.fvs, ConLecheX86.Prove.F7.FireLive σ₂.store fv) ∧
        z.fe = EnvV.pushAll a6.cs (EnvV.ofT a6.E a6.wk) ∧
        a6.cs = cs ∧ a6.tbs.filterMap id = y.a.ts ∧
        (a6.dl = y.rt ∧
          ∃ W' rws, a6.W = W' ++ [(y.a.q, y.a.qws)] ∧
            WRLay (a6.dl + BitVec.ofNat 64 (8 * a6.dws.length)) W' rws ∧
            a6.dl.toNat + 8 * a6.dws.length + 8 * rws.length = rt'.toNat) ∧
        a6.toShA = y.a.toShA ∧
        (ROAcc a6.R ∧ a6.b.acc ∧ RdOK a6.dl (8 * a6.dws.length) ∧ WRAcc a6.W)) ∧
      m ⊨ (WRCells a6.R ∗ ((a6.dl ↦₆₄* a6.dws) ∗ WRCells a6.W)) ∗ Q := by
  obtain ⟨dws, rws, W, fvs, hrax, ⟨tbs, hts, hdl⟩, hlay, hlen, hfl, hcells⟩ :=
    sat_inPay_ipPay_frame y cs σ' s ovlN s' rt' Q hm
  have h0 : (y.rt - y.rt).toNat = 0 := by simp
  have hwr : WrOK y.rt (8 * dws.length + 8 * rws.length) := by
    refine hracc.2.2.2.within ?_
    rw [h0]
    have h1 := y.rt.isLt
    have h2 := y.rl.isLt
    omega
  have hrddl : RdOK y.rt (8 * dws.length) := RdOK.within_wr hwr (by rw [h0]; omega)
  have hrdrws : RdOK (y.rt + BitVec.ofNat 64 (8 * dws.length)) (8 * rws.length) :=
    RdOK.of_wr (hwr.sub (8 * dws.length) (8 * rws.length) (by omega))
  refine
    ⟨{ toShA := y.a.toShA, dl := y.rt, dws := dws, W := W ++ [(y.a.q, y.a.qws)],
       cs := cs, tbs := tbs, fvs := fvs, E := E, wk := wk },
      ⟨hblk, by simpa using hrax, hdl, htopb, ?_, hzfe, rfl, hts.symm,
        ⟨rfl, W, rws, rfl, hlay, hlen⟩, rfl,
        ⟨hroacc, hbacc, hrddl, wrAcc_append W [(y.a.q, y.a.qws)]
          (wrAcc_of_wrLay W _ rws hlay hrdrws) ⟨hqacc, trivial⟩⟩⟩, hcells⟩
  intro σ₂ hext
  obtain ⟨hc, htab, hrhs⟩ := hlive σ₂ hext
  exact ⟨hc, by rw [← hts]; exact htab, hrhs,
    fun fv hfv => ConLecheX86.Prove.F7.FireLive.ext (hzs.trans hext) (hfl fv hfv)⟩

end ConLecheX86.F2.Prove.F11.Blk
