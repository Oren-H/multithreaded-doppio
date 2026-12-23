import ConLecheX86.F2.Prove.F11.G4T.FieldsOf
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G4T.Code.IbClassFieldsOf
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G4T.FieldsOfJudge
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4T.FieldsOf.Judge
open_if_ns ConLecheX86.Prove.F11.G4T.FieldsOf.Judge
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.FieldsOf

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G4T.FieldsOf
open ConLecheX86.F2.Prove.F11.G4T.Code.IbClassFieldsOf (code code_eq_text)

/-! ## The model: an ordinary field -/

section Model

variable {I : IndCtx RState}

end Model

/-! ## The loop's facts after an ordinary field -/

section Loop

variable [XHost] (T : TierI)

def gOrd (g : G T) (h : H T) : G T :=
  { i := g.i + 1, σ := h.σ, x := h.x, φ := h.φ, ks := g.ks ++ [.ordinary], top := g.top }

/-- **The loop's facts at `i + 1`** after an ordinary field (NEXT [77-79]: `rbx = i + 1`, `r12 = KINDS + 8 (i+1)`). -/
theorem loopRegs_ord {nd : Nat} {a : IArgs T Args} {t s s' : MachineData} {g : G T} {h : H T} {w : Handle}
    (hL : LoopRegs T nd a t s g) (hB : Base T nd a t s') (hi : g.i < nF T a)
    (hbx : s'.regs.rbx.toBitVec.toNat = g.i + 1)
    (h12 : s'.regs.r12.toBitVec = a.rt + BitVec.ofNat 64 (8 * (g.i + 1)))
    (hw : @fvarTypeD RState T.I (a.a.fvs.getD g.i 0) g.σ = .ok (w, g.σ))
    (ho : @nestOcc RState T.I a.a.p.memberNames 0 0 w g.σ = .ok (false, h.σ))
    (hh : (a.a.ihs.filter (·.1 == g.i)).length = 0)
    (hrep : KRep T.V a.fe h.x h.σ) (hgeo : KGeom T.V g.x h.x) (hext : g.σ.store.Ext h.σ.store) (hφ : h.φ ≤ g.φ) (hext_pk : ConLecheX86.F2.Prove.F7.KPadsKept g.σ.store h.σ.store g.x.img h.x.img) :
    LoopRegs T nd a t s' (gOrd T g h) := by
  obtain ⟨-, -, hksl, hks, -, -, hpfx, -, hgeo0, hext0, hφ0, hext0_pk, hroom, htop⟩ := hL
  refine ⟨hB, hi, ?_, ConLecheX86.Prove.F11.G4T.FieldsOf.Judge.kindsOK_ord hks, hbx, h12, ConLecheX86.Prove.F11.G4T.FieldsOf.Judge.prefix_ord hpfx hi hw ho hh, hrep, hgeo0.trans hgeo,
    hext0.trans hext, Nat.le_trans hφ hφ0, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext0 hext hext0_pk hext_pk), hroom, htop⟩
  show (g.ks ++ [ClassField.ordinary]).length = g.i + 1
  rw [List.length_append, hksl]; rfl

end Loop

/-! ## The region `judge` -/

section Region

variable [XHost] (T : TierI)

set_option maxHeartbeats 4000000 in
/-- **Region `judge`** [62-68], [77-79]: `occ ≠ 0` to the cut `occ`; `occ = 0` and a pair names the field:
`cl_reject`; `occ = 0` and no pair: KIND i := 0 (`kindWord .ordinary`) and the cut `loop` at `i + 1`. -/
theorem r_judge {k : Nat} (hk : XInfixAt code k) (nd : Nat) (hnd : 96 ≤ nd)
    (a : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) (h : H T) :
    (cuts T nd a R ra t).Region ((fieldsOfC T nd).Outcome 0 a R ra t) (.judge g h) := by
  xenter hk
  obtain ⟨hlr, hjr⟩ := hpre
  have hlr0 := hlr
  have hjr0 := hjr
  obtain ⟨hbase, hi, hksl, hks, hbx, h12, hpfx, hrep, hgeo, hext, hφ, hext_pk, hroom, htop⟩ := hlr
  have hbase0 := hbase
  obtain ⟨hiF, h13, hfw, hocc, hrepH, hgeoH, hextH, hφH, hextH_pk, hlw, hbp, h8, h9⟩ := hjr
  obtain ⟨htsp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hrpA, hrmw, hih, hrfv, hrl, hf32⟩ := hbase
  obtain ⟨-, -, ⟨-, -, -, -, -, hhl, hshk, hms, hnf, hni, hq, hlive⟩, -, hφt, hlim, hneed, -⟩ := id hargs
  obtain ⟨hka, hra, -, harea⟩ := id hacc
  have hnf' : nF T a < 2 ^ 32 := hnf
  have hrl64 := a.rl.isLt
  have hrt8 : a.rt.toNat + 8 * nF T a < 2 ^ 64 := by omega
  have hwr : WrOK s.regs.r12.toBitVec 8 := by
    rw [h12]; exact hra.2.2.2.sub (8 * g.i) 8 (by omega)
  simp only [loopMem, frameM, ro] at hmem ⊢
  rw [kind_cell_split a.rt g.i (nF T a) hiF hrt8, ← h12]
  xrun hk
  ·
    have hoT : h.occ = true := occ_of_ne hbp (beq_eq_false_iff_ne.1 ‹(BitVec.setWidth 32 s.regs.rbp.toBitVec == 0#32) = false›)
    xcut (.occ g h)
    · exact ⟨hlr0, hjr0, hoT⟩
    · simp only [loopMem, frameM, ro]
      rw [kind_cell_split a.rt g.i (nF T a) hiF hrt8, ← h12]
      xsep hm
    · show (nF T a - g.i) * (nI T a + 5) < (nF T a - g.i) * (nI T a + 5) + 1
      omega
  ·
    xend
    refine ConLecheX86.F2.Prove.F11.ibC.out_end T (sig := sig nd) (m := model T) ConLecheX86.Prove.Exit.GiveUp.reject h14 h15 hdf hkept ?_
    simp only [← sepConj_assoc] at hm
    exact any_frame hm
  ·
    have hoF : h.occ = false := occ_of_eq hbp ‹BitVec.setWidth 32 s.regs.rbp.toBitVec = 0#32›
    have hh : (a.a.ihs.filter (·.1 == g.i)).length = 0 := by
      rw [← h8, ‹s.regs.r8.toBitVec = 0#64›]; rfl
    rw [hoF] at hocc
    xcut (.loop (gOrd T g h))
    · refine loopRegs_ord T hlr0 hbase0 hiF ?_ ?_ hfw hocc hh hrepH hgeoH hextH hφH hextH_pk
      · show (s.regs.rbx.toBitVec + 1#64).toNat = g.i + 1
        rw [BitVec.toNat_add, hbx]; simp only [BitVec.toNat_ofNat]; omega
      · show s.regs.r12.toBitVec + 8#64 = a.rt + BitVec.ofNat 64 (8 * (g.i + 1))
        rw [h12]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · simp only [loopMem, frameM, ro, gOrd]
      rw [kinds_ord, hksl, ← h12]
      xsep hm
    · show (nF T a - (g.i + 1)) * (nI T a + 5) + nI T a + 4 < (nF T a - g.i) * (nI T a + 5) + 1
      have e : (nF T a - g.i) * (nI T a + 5) = (nF T a - (g.i + 1)) * (nI T a + 5) + (nI T a + 5) := by
        rw [show nF T a - g.i = (nF T a - (g.i + 1)) + 1 by omega, Nat.succ_mul]
      omega

end Region

end ConLecheX86.F2.Prove.F11.G4T.FieldsOf.Judge
