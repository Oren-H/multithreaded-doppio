import ConLecheX86.F2.Prove.F11.Tbl.CheckTablesTail81Base
import ConLecheX86.Prove.F11.Tbl.CheckTablesTail81Sat
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tbl.Code
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F5.HasLooseBVarK
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Prove.F11.G2
open_if_ns ConLecheX86.F2.Prove.F11.G2

namespace ConLecheX86.F2.Prove.F11.Tbl.CheckTablesTail81
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Tbl

open_if_ns ConLecheX86.F2.Prove.F11.Tbl
open ConLecheX86.F2.Prove.F11.Tbl.CheckTablesCode (code code_eq_text)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.Env.Halves (halves words_halves)
open ConLecheX86.Prove.F11.Tbl.CheckTablesAux (allM_cons_true allM_nil hlb_run halves_getD tq_split lo_putW and_ne)
open ConLecheX86.F2.Prove.F11.Tbl.CheckTablesAux
open ConLecheX86.Prove.F11.Tbl.CheckTablesHdr (live_ent hdrD_of_ent bit8_toNat fld8_lt hi16_toNat fld16_lt hi16_eq_iff hi16_shr liveNm_ext)
open ConLecheX86.F2.Prove.F11.Tbl.CheckTablesHdr
open ConLecheX86.Prove.F11.Tbl.CheckTables151 (TQes tqes_of Frame W frame7 wpS_ent ro_rd frame_weak any_frame any_absorb)
open ConLecheX86.F2.Prove.F11.Tbl.CheckTables151
open ConLecheX86.Prove.F11.Tbl.CheckTablesTail81 (exitS_ent81 flag0_81 flag1_81 flag2_81 lo32_put81 u_eq81 sat81w_ge sat81w_inc sat81w_lt)

variable [XHost] (T : TierI)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- **`ib_check_tables__bound`.** `s`: the state at the cut (ghost `g`, `j < numFields`); `u`: the state at the
label, its loop registers `s`'s; `fc`: the flag word; `x' σ' φ'`: the image, model state and fuel after body
`j`'s checks. -/
theorem at_bound {k : Nat} (hk : XInfixAt code k) (nd : Nat) (es : List (Option ProjTableH))
    (hdr : List (BitVec 64)) (a : IArgs T CtA) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (checkTablesC T nd).args a t.noMem) (hacc : (checkTablesC T nd).acc a t.noMem) (g : BG T)
    (s : MachineData) (hpre : (cuts T nd es hdr a R ra t).pre (.body g) s)
    (hjlt : g.j < g.t.numFields) (hjb : g.j < g.t.bodies.size)
    (σ' : RState) (x' : KImg T.V) (φ' : Nat) (bw fc : BitVec 64)
    (hrep' : KRep T.V a.fe x' σ') (hG' : KGeom T.V g.x x') (hX' : g.σ.store.Ext σ'.store) (hΦ' : φ' ≤ g.φ) (hX'_pk : ConLecheX86.F2.Prove.F7.KPadsKept g.σ.store σ'.store g.x.img x'.img)
    (hfc : BitVec.setWidth 32 fc ≠ 0#32 →
      @CtModel.bodyCheck RState T.I a.fe g.t g.t.bodies[g.j] g.σ = .ok (true, σ'))
    (u : MachineData)
    (hursp : u.regs.rsp = s.regs.rsp) (hurbx : u.regs.rbx = s.regs.rbx) (hurbp : u.regs.rbp = s.regs.rbp)
    (hur12 : u.regs.r12 = s.regs.r12) (hur13 : u.regs.r13 = s.regs.r13) (hur14 : u.regs.r14 = s.regs.r14)
    (hur15 : u.regs.r15 = s.regs.r15) (hudf : u.df = false) (hukept : Kept t u) :
    ExitS (fun a' s' => Runs a' s'
        ((cuts T nd es hdr a R ra t).Tgt ((checkTablesC T nd).Outcome 0 a R ra t)
          ((a.a.p.members.length - g.i) * W + (g.t.numFields - g.j))))
      (Kraken.Labels.label! "ib_check_tables__bound") u
      (SepProp.Satisfies (((s.regs.rsp.toBitVec + 8#64) ↦₆₄ fc) ∗
        KCells T.V a.S a.B x' ∗ KnotWords a.S a.lim φ' false ∗ ROCells a.a.R ∗
        memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ bw) ∗
        Frame ra t s.regs.rsp.toBitVec ∗
        (s.regs.rsp.toBitVec ↦₆₄ BitVec.ofNat 64 g.j) ∗
        IbRoom a.S a.rb a.rt a.rl ∗
        (s.regs.rbx.toBitVec ↦₆₄* a.a.ws.take g.o) ∗
        X86WP.Heap.pointsToWords32 s.regs.r13.toBitVec (halves ((a.a.ws.drop g.o).take (tabWords g.t.numFields))) ∗
        ((s.regs.r13.toBitVec + BitVec.ofNat 64 (8 * tabWords g.t.numFields)) ↦₆₄*
          a.a.ws.drop (g.o + tabWords g.t.numFields)) ∗
        (s.regs.rbp.toBitVec ↦₆₄ᵣ* hdr) ∗ R)) := by
  obtain ⟨⟨htsp, hrbx, hrbp, h14, h15, hdf, hkept⟩, hi12, hlt, hr13, ⟨hil, htb⟩, hwo, hob, hjn, hdone, hbd,
    hrep, hgeo, hka, hext, hφ, hext_pk⟩ := id hpre
  obtain ⟨hS, hB, -, hrep0, hφt, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hka0, hra, ⟨hrR, hrQ⟩, harea⟩ := id hacc
  have hneed' : a.lo.toNat + (64 + nd) ≤ t.regs.rsp.toBitVec.toNat := hneed
  replace harea : StackArea a.lo t.regs.rsp.toBitVec := harea
  have hs56 : s.regs.rsp.toBitVec.toNat + 56 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 56) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := t.regs.rsp.toBitVec.isLt
    have := harea.2.1
    omega
  have hts56 : t.regs.rsp.toBitVec - 56#64 = s.regs.rsp.toBitVec := by
    rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 56) (by omega)
  rw [hts56] at hsr hsw
  have hj1 : BitVec.ofNat 64 g.j + 1#64 = BitVec.ofNat 64 (g.j + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hM : (BitVec.setWidth 32 fc ≠ 0#32 →
      @CtModel.bodyCheck RState T.I a.fe g.t g.t.bodies[g.j] g.σ = .ok (true, σ')) ∧
      BodyDone T.I a.fe g.t g.σi g.j g.σ ∧ TabDone T.I a.fe a.a.ts es a.σ g.i g.σi := ⟨hfc, hbd, hdone⟩
  clear hfc hbd hdone
  refine ExitS_congr rfl (u_eq81 hursp hurbx hurbp hur12 hur13 hur14 hur15 hudf) rfl ?_
  simp only [Frame]
  xrun hk stops ["ib_check_tables__fail"]
  case ht =>
    refine at_fail T hk nd es hdr a R ra t _ _ _ ?_ ?_ ?_ ?_ ?_
    · exact h14
    · exact h15
    · rfl
    · exact hukept
    · intro m hm
      xdrop81 hm
  case h.hf.h =>
    rename_i hz
    have hnz : BitVec.setWidth 32 fc ≠ 0#32 := beq_eq_false_iff_ne.mp hz
    xcut (.body ⟨g.i, g.σi, g.t, g.o, g.j + 1, σ', x', φ'⟩)
    · refine ⟨⟨htsp, hrbx, hrbp, h14, h15, ?_, hukept⟩, hi12, hlt, hr13, ⟨hil, htb⟩, hwo, hob, by omega,
        hM.2.2, body_step81 hjb hM.2.1 (hM.1 hnz), hrep', ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hG'),
        hka.of_geom hG', hext.trans hX', Nat.le_trans hΦ' hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hX' hext_pk hX'_pk)⟩
      first | rfl | exact hdf
    · rw [← hj1]
      simp only [Frame]
      have hm1 := Satisfies.mono (sepConj_mono_right (sepConj_mono_left (pointsTo64_memRegion _ _))) hm
      have hm2 := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
        (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
          (sepConj_mono_left (pointsTo64_memRegion _ _)))))))) hm1
      first | xsep hm2 | (xnormt; xsep hm2)
    · first | omega | (unfold W; omega) | (simp only [W]; omega)

end ConLecheX86.F2.Prove.F11.Tbl.CheckTablesTail81
