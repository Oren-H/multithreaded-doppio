import ConLecheX86.F2.Prove.F11.G4T.FieldsAgree
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.G4T.K53ESpec
import ConLecheX86.F2.Prove.F11.PiDomsEC
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.Code.IbClassFieldsAgree
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G4T.FieldsAgreeNodesE
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F9 (pointsToWords32RO)

namespace ConLecheX86.F2.Prove.F11.G4T.FieldsAgree
open_if_ns ConLecheX86.Prove.F11.G4T.FieldsAgree
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.FieldsAgree

open_if_ns ConLecheX86.F2.Prove.F11

variable (T : TierI)

def nodesAgreeEC [XHost] (nd : Nat) : Contract (IArgs T Na) :=
  ibEC T (naSig nd) (fun x fe =>
    @classNodesAgreeF2 RState T.I x.c.mode fe x.c.p x.c.formerTys x.M x.tele x.leaf x.c.fvs x.i x.c.es)
    (fun _ => True) (fun a _ _ x' => x'.env = a.x.env)

namespace NodesE

open_if_ns ConLecheX86.Prove.F11.G4T.FieldsAgree.NodesE
open ConLecheX86.F2.Prove.F11.G4T.Code.IbClassFieldsAgree
open ConLecheX86.F2.Prove.F11.G4T.ACallees
open ConLecheX86.Prove.F11.G4T.MinorSlot (u32s)
open ConLecheX86.Prove.F11.G4T.ACallees (PdArgs pdOut pdRes)

variable [XHost]

/-- The loop's model facts (`NOk`) and the environment's image of the entry kept. -/
def NOkE (a : IArgs T Na) (g : NG T) : Prop :=
  NOk T a g ∧ g.x.env = a.x.env

/-- A give-up of an `ibEC` function (as `ibC.out_end`; the same `ends`). -/
theorem out_endE {α β : Type} {sig : ISig α β} {m : α → EnvV → RM β} {xargs : IArgs T α → Prop}
    {xpost : IArgs T α → β → MachineData → KImg T.V → Prop} {a : IArgs T α}
    {F : SepProp} {ra : Int64} {t st : MachineData} {pc : Int64}
    (ha : ConLecheX86.Prove.Exit.GiveUp pc) (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15)
    (hdf : st.df = false) (hkept : Kept t st) (hm : st.dmem ⊨ anyHeap ∗ F) :
    (ibEC T sig m xargs xpost).Outcome 0 a F ra t ⟨st, pc⟩ :=
  Or.inr ⟨⟨ha, h14, h15, hdf, hkept⟩, hm⟩

def ncutsE (nd : Nat) (a : IArgs T Na) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (NCut T) where
  lab
    | .entry => "ib_class_nodes_agree"
    | .loop .. => "ib_class_nodes_agree__eloop"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (nodesAgreeEC T nd).args a s ∧ (nodesAgreeEC T nd).acc a s
    | .loop as nws pk g => fun s => NRegs T a t s g ∧ NOkE T a g ∧ NFix T nd a t as nws pk
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((nodesAgreeEC T nd).pre a t.noMem ∗ R))
    | .loop as nws pk g => fun s => SepProp.Satisfies (
        ((s.regs.rsp.toBitVec + 56#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 48#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ pk) ∗
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ BitVec.ofNat 64 a.a.i) ∗ (s.regs.rsp.toBitVec ↦₆₄ a.a.c.cx) ∗
        KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb g.rt a.rl ∗
        (a.a.c.cells ∗ TmajROw a.a.mt a.a.M a.a.tm ∗ HsRO a.a.L a.a.tele) ∗
        (a.a.c.cx ↦₆₄ᵣ* a.a.c.cw) ∗ (s.regs.r12.toBitVec ↦₆₄ᵣ* as.drop g.q) ∗
        nfsOpenRO (as.drop g.q) (nws.drop g.q) ∗
        memRegion a.rt (g.rt.toNat - a.rt.toNat) ∗ memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R)
  meas
    | .entry => fun _ => 2 ^ 64
    | .loop _ _ _ g => fun _ => a.a.c.es.length - g.q

theorem nrE_entry {k : Nat} (hk : XInfixAt naCode k) (nd : Nat) (hnd : 64 ≤ nd) (a : IArgs T Na)
    (R : SepProp) (ra : Int64) (t : MachineData) :
    (ncutsE T nd a R ra t).Region ((nodesAgreeEC T nd).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨⟨h14, h15, ⟨hdi, hsi, hdx, hcx, hr8, hr9, hok, hlive, hi, htl, hlf, hleaf, htele, htm⟩, hrep, hφ,
    hlim, hneed, hroom⟩, -⟩ := id hargs
  obtain ⟨hka, hra, -, harea⟩ := id hacc
  have hneed' : a.lo.toNat + nd ≤ s.regs.rsp.toBitVec.toNat := hneed
  have h56 : a.lo.toNat + 56 ≤ s.regs.rsp.toBitVec.toNat := by omega
  simp only [nodesAgreeEC, naSig]
  delta ibEC ibC MachineData.noMem
  dsimp only
  rw [← hsp, frame7 h56]
  refine wpS_intro_ex (X := fun w : List (BitVec 64) × List (List (BitVec 64)) =>
      ((a.a.c.cx ↦₆₄ᵣ* a.a.c.cw) ∗ ((cxEs a.a.c.cw ↦₆₄ᵣ* w.1) ∗ nfsOpenRO w.1 w.2)))
    (φ := fun w => w.1.length = a.a.c.es.length ∧ NfsW w.1 a.a.c.es w.2 ∧ RdOK a.a.c.cx (8 * a.a.c.cw.length) ∧
      RdOK (cxEs a.a.c.cw) (8 * w.1.length)) (fun m hm => ?_) (fun w hw => ?_)
  · obtain ⟨w, hw, h⟩ := ConLecheX86.Prove.F11.G4T.FieldsAgree.NodesE.cx_reads (c := a.a.c) (Satisfies.mono (by xent) hm)
    exact ⟨w, hw, Satisfies.mono (by xent) h⟩
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 56) h56
  have hcwl : a.a.c.cw.length = 8 := hok.len
  obtain ⟨hwl, hwn, hrdcx, hrdt⟩ := hw
  rw [hcwl] at hrdcx
  rw [← hdi] at hrdcx ⊢
  obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
  xrun hk
  xcut (.loop w.1 w.2 (s.regs.rcx.toBitVec ||| s.regs.r8.toBitVec <<< 32) ⟨0, a.σ, a.x, a.φ, a.rt⟩)
  · refine ⟨⟨?_, hsi, hdx, ?_, ?_, Nat.zero_le _, ?_, ?_, hdf, hkept⟩,
      ⟨⟨ConLecheX86.F2.Prove.F11.G4T.FieldsAgree.NDone.zero _ _ _ _ _ _ _ _ _ _ _ _, hrep, ConLecheX86.F2.Prove.F11.IGeom.refl T _, hka, ⟨fun _ _ h => h, Nat.le_refl _, rfl⟩,
        Nat.le_refl _, fun _ _ _ => rfl, Nat.le_refl _, hroom⟩, rfl⟩, ?_⟩
    · dsimp only; rw [← hsp]; exact (BitVec.sub_add_cancel _ _).symm
    · dsimp only; simp
    · dsimp only; rw [Nat.sub_zero]; exact hok.nes
    · dsimp only; exact h14'
    · dsimp only; exact h15'
    · exact ⟨by rw [← h14']; exact h14, by rw [← h15']; exact h15, hok, hlive, hi, htl, hlf, hleaf, htele, htm, hφ,
        hlim, by rw [← hsp]; exact hneed', hroom, hka, hra, by rw [← hsp]; exact harea, by rw [← hsp]; exact hal,
        hwl, hwn, by rw [← hdi]; exact hrdcx, hrdt, by rw [or_shl32 (by rw [hcx]; exact htl) (by rw [hr8]; exact hlf), hcx, hr8]⟩
  · have hr9' : s.regs.r9.toBitVec = BitVec.ofNat 64 a.a.i := BitVec.eq_of_toNat_eq (by
      rw [hr9, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
      have := hok.nf; have := (cxNF a.a.c.cw).isLt; omega)
    rw [hbx, hbp, h12, h13, hr9', hdi] at hm
    rw [Nat.sub_self, memRegion_zero]
    xsep hm
  · have := (cxNEs a.a.c.cw).isLt
    have := hok.nes
    omega

set_option maxHeartbeats 4000000 in
theorem nrE_loop {k : Nat} (hk : XInfixAt naCode k) (nd nd1 nd2 : Nat) (hnd1 : 64 + nd1 ≤ nd)
    (hnd2 : 64 + nd2 ≤ nd)
    (hpd : (piDomsEC T nd1).Meets 0 (Kraken.Labels.label! "ib_target_pi_doms_with"))
    (hk53 : (ConLecheX86.F2.Prove.F11.G4T.K53.k53EC T nd2).Meets 0 (Kraken.Labels.label! "ib_target_k53"))
    (a : IArgs T Na) (R : SepProp) (ra : Int64) (t : MachineData) (as : List (BitVec 64))
    (nws : List (List (BitVec 64))) (pk : BitVec 64) (g : NG T) :
    (ncutsE T nd a R ra t).Region ((nodesAgreeEC T nd).Outcome 0 a R ra t) (.loop as nws pk g) := by
  xenter hk
  obtain ⟨⟨htsp, hrbx, hrbp, hr12, hr13, hq, h14, h15, hdf, hkept⟩,
    ⟨⟨hdone, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩, henv⟩, hfix⟩ := hpre
  have hneed := hfix.need
  have hs56 : s.regs.rsp.toBitVec.toNat + 56 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 56) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    omega
  have hts : t.regs.rsp.toBitVec - 56#64 = s.regs.rsp.toBitVec := by
    rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := hfix.area.guard (slack := 56) (by omega)
  rw [hts] at hsr hsw
  have hcwl : a.a.c.cw.length = 8 := hfix.ok.len
  have hrdcx := hfix.rdcx
  xrun hk
  case h.hf =>
    rename_i hnz
    have hne : (s.regs.r13.toBitVec == 0#64) = false := by assumption
    have hpos : 0 < s.regs.r13.toBitVec.toNat := by
      have := beq_eq_false_iff_ne.1 hne
      rcases Nat.eq_zero_or_pos s.regs.r13.toBitVec.toNat with h | h
      · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) this
      · exact h
    have hqe : g.q < a.a.c.es.length := by omega
    have hqa : g.q < as.length := by rw [hfix.tlen]; exact hqe
    have hqn : g.q < nws.length := by rw [hfix.nfs.1]; exact hqe
    obtain ⟨hnok, hnrd⟩ := hfix.nfs.2 g.q hqe hqn hqa
    have hrd12 : RdOK s.regs.r12.toBitVec 8 := by
      rw [hr12]; exact hfix.rdt.sub _ _ (by omega)
    have hnwl : (nws[g.q]).length = 5 := hnok.len
    rw [List.drop_eq_getElem_cons hqa, List.drop_eq_getElem_cons hqn, pointsToWords64RO_cons]
    simp only [nfsOpenRO]
    xrun hk
    have harea8 : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
      have := hfix.area.below (n := 64) (by omega)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; bv_omega]
        at this
    have hnf := hfix.ok.nf
    have hnf32 := (cxNF a.a.c.cw).isLt
    refine F2.Prove.F11.wpS_callIE _ (F := ?F1) (by xtgt) hpd (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, a.lo, a.lim,
        a.rb, g.rt, a.rl, ⟨cxFvs a.a.c.cw, a.a.c.fvs, (a.a.c.es[g.q]).ty⟩⟩ : IArgs T PdArgs) ?hmem ?h14 ?h15 ?hregs
      ?hxargs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend
    case hxargs => trivial
    case hmem =>
      delta IAt
      dsimp only
      simp only [Cx.cells]
      xent
    case h14 => rw [h14]; exact hfix.S
    case h15 => rw [h15]; exact hfix.B
    case hregs =>
      refine ⟨rfl, ?_, ?_, LiveE.ext hext (hfix.live.2.1 _ (List.getElem_mem hqe)),
        fun h hm => LiveE.ext hext (hfix.live.1 h hm), show 4 * a.a.c.fvs.length < 2 ^ 62 by omega⟩
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.c.cw.getD 2 0#64 >>> 32))).toNat = a.a.c.fvs.length
        rw [← hnf]; simp only [cxNF, hi32, BitVec.toNat_setWidth]; omega
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 (nws[g.q].getD 4 0#64 >>> 0))).toNat = (a.a.c.es[g.q]).ty
        have h1 := hnok.ty
        simp only [lo32, BitVec.toNat_setWidth, BitVec.ushiftRight_zero] at h1 ⊢
        omega
    case hrep => exact hrep
    case htop => exact Nat.le_trans hφ hfix.top
    case hlo => exact hfix.slack
    case hneed => show a.lo.toNat + nd1 + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
    case hroom => exact hroom
    case hacc => exact hka
    case hracc => exact hfix.racc.mono hrt hroom.le2
    case hxacc => trivial
    case harea => exact harea8
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; have := hfix.al; omega
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept (sat_end_any hm' (by xent))))
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
    case hret =>
      intro s1 v σ1 x1 φ1 rt1 hM1 hres1 hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1 hxe1
      delta IAt
      dsimp only at hM1 hres1 hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1 hxe1 ⊢
      have hext' : a.σ.store.Ext σ1.store := ConLecheX86.Model.Store.Ext.trans hext hext1
      have hext'_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk)
      cases v with
      | none =>
        obtain ⟨hrax, -⟩ := hres1
        have hrax' : s1.regs.rax.toBitVec = 0#64 := hrax
        clear hrax hM1 hrep1 hgeo1 hka1 hext1 hext' hφ1 hext'_pk hrt1 hroom1
        simp only [pdOut]
        xrun hk
        xend
        exact out_endE T ConLecheX86.Prove.Exit.GiveUp.reject h14 h15 (by first | rfl | exact hdf) hkept (sat_end_any hm (by xent))
      | some ds =>
        obtain ⟨hrax, hdsl⟩ := hres1
        have hdsn : ds.length = a.a.c.fvs.length := pdw_length _ _ hM1
        have hi' : a.a.i < ds.length := by rw [hdsn]; exact hfix.hi
        simp only [pdOut]
        refine wpS_pure_x (by xent) (fun hpo => ?_)
        obtain ⟨hrdx, hrt1e, hds32⟩ := hpo
        have hrdx' : s1.regs.rdx.toBitVec = g.rt := hrdx
        have hrax' : s1.regs.rax.toBitVec = 1#64 := hrax
        clear hrax hrdx
        rw [show IbList g.rt (u32s ds) = IbList s1.regs.rdx.toBitVec (u32s ds) by rw [hrdx']]
        have hul : a.a.i < (u32s ds).length := by simp only [u32s, List.length_map]; omega
        have hi64 : a.a.i < 2 ^ 64 := by have := hfix.ok.nf; omega
        have hul' : (BitVec.ofNat 64 a.a.i).toNat < (u32s ds).length := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64]; exact hul
        have hrdl : RdOK s1.regs.rdx.toBitVec (4 * ds.length) := by
          rw [hrdx']
          refine RdOK.within_wr hfix.racc.2.2.2 ?_
          have h1 := hroom1.le2
          have h2 := g.rt.isLt
          have h3 := a.rt.isLt
          have h4 := hrt1e
          simp only [round8] at h4
          rw [BitVec.toNat_sub]
          omega
        simp only [IbList]
        xrun hk
        case ht =>
          exfalso
          rename_i hz
          rw [hrax'] at hz
          exact absurd hz (by decide)
        have hgd : (u32s ds).getD (BitVec.ofNat 64 a.a.i).toNat 0#32 = BitVec.ofNat 32 ds[a.a.i] := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64]
          simp only [u32s, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi',
            Option.map_some, Option.getD_some]
        have hdi32 : ds[a.a.i] < 2 ^ 32 := hds32 _ (List.getElem_mem hi')
        have hpk := pack_lo_hi hdi32 (pk := pk) (lf := a.a.leaf) (by have := hfix.pkv; have := hfix.tl; omega)
          hfix.lf
        refine F2.Prove.F11.wpS_callIE _ (F := ?F2) (by xtgt) hk53 (⟨a.S, a.B, a.fe, x1, σ1, φ1, a.lo, a.lim,
            a.rb, rt1, a.rl,
            ⟨a.a.c.mode, a.a.c.p, a.a.c.lv, cxP a.a.c.cw, a.a.c.hdr, a.a.c.mws, cxFT a.a.c.cw, a.a.c.formerTys,
              a.a.mt, a.a.M, a.a.tm, a.a.L, a.a.tele, a.a.leaf, ds[a.a.i]⟩⟩ : IArgs T K53.Args) ?hmem ?h14 ?h15 ?hregs
          ?hxargs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend
        case hxargs => trivial
        case hmem =>
          delta IAt
          dsimp only
          simp only [K53.sig, K53.cells]
          xent
        case h14 => rw [h14]; exact hfix.S
        case h15 => rw [h15]; exact hfix.B
        case hregs =>
          have hTm := TmLive.ext hext' hfix.tml
          refine ⟨rfl, rfl, hrbx, hrbp, ?_, hfix.tl, ?_, ?_, ⟨hfix.ok.shl, hfix.ok.shk, hfix.ok.shlv, hfix.ok.names⟩,
            hfix.ok.nft, ParamLvlsAt.ext hext' hfix.live.2.2.2.1, hTm.1, LiveE.ext hext' hfix.leafl,
            hdsl _ (List.getElem_mem hi'), fun h hm => LiveE.ext hext' (hfix.telel h hm),
            fun h hm => LiveE.ext hext' (hfix.live.2.2.1 h hm), hTm.2.1, hTm.2.2.1⟩
          · show (BitVec.setWidth 64 (BitVec.setWidth 32 pk)).toNat = a.a.tele.length
            simp only [BitVec.toNat_setWidth]
            have := hfix.pkv; have := hfix.tl
            omega
          · show (BitVec.setWidth 32 (BitVec.setWidth 64 ((u32s ds).getD (BitVec.ofNat 64 a.a.i).toNat 0#32) <<< 32 |||
              pk >>> 32)).toNat = a.a.leaf
            rw [hgd]; exact hpk.1
          · show ((BitVec.setWidth 64 ((u32s ds).getD (BitVec.ofNat 64 a.a.i).toNat 0#32) <<< 32 |||
              pk >>> 32) >>> 32).toNat = ds[a.a.i]
            rw [hgd]; exact hpk.2
        case hrep => exact hrep1
        case htop => exact Nat.le_trans hφ1 (Nat.le_trans hφ hfix.top)
        case hlo => exact hfix.slack
        case hneed => show a.lo.toNat + nd2 + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
        case hroom => exact hroom1
        case hacc => exact hka1
        case hracc => exact hfix.racc.mono (Nat.le_trans hrt hrt1) hroom1.le2
        case hxacc => trivial
        case harea => exact harea8
        case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; have := hfix.al; omega
        case hdf => first | rfl | exact hdf
        case hend =>
          intro ra' a' s' hg' hm'
          refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept (sat_end_any hm' (by xent))))
          · rw [F7.callEntry_r14]; exact h14
          · rw [F7.callEntry_r15]; exact h15
        case hret =>
          intro s2 v σ2 x2 φ2 rt2 hM2 hres2 hrep2 hgeo2 hka2 hext2 hφ2 hext2_pk hrt2 hroom2 hxe2
          delta IAt
          dsimp only at hM2 hres2 hrep2 hgeo2 hka2 hext2 hφ2 hext2_pk hrt2 hroom2 hxe2 ⊢
          simp only [K53.sig]
          refine wpS_pure_x (by xent) (fun hrt2e => ?_)
          have hres2' : s2.regs.rax.toBitVec.toNat = v.toNat := hres2
          clear hres2
          xrun hk
          case ht =>
            xend
            exact out_endE T ConLecheX86.Prove.Exit.GiveUp.reject h14 h15 (by first | rfl | exact hdf) hkept
              (sat_end_any hm (by xent))
          rename_i hb
          have hv := resB_true hres2' (by assumption)
          subst hv
          xcut (.loop as nws pk ⟨g.q + 1, σ2, x2, φ2, rt2⟩)
          · refine ⟨⟨htsp, hrbx, hrbp, ?_, ?_, hqe, h14, h15, ?_, hkept⟩,
              ⟨⟨ConLecheX86.F2.Prove.F11.G4T.FieldsAgree.NDone.step hqe hdone hM1 (List.getElem?_eq_getElem hi') hM2, hrep2,
                ConLecheX86.F2.Prove.F11.IGeom.trans T (ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo hgeo1) hgeo2, hka2, ConLecheX86.Model.Store.Ext.trans hext' hext2,
                Nat.le_trans hφ2 (Nat.le_trans hφ1 hφ), (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext' hext2 hext'_pk hext2_pk), by rw [hrt2e]; exact Nat.le_trans hrt hrt1, hroom2⟩,
                hxe2.trans (hxe1.trans henv)⟩, hfix⟩
            · show s.regs.r12.toBitVec + 8#64 = cxEs a.a.c.cw + BitVec.ofNat 64 (8 * (g.q + 1))
              rw [hr12, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
            · show (s.regs.r13.toBitVec - 1#64).toNat = a.a.c.es.length - (g.q + 1)
              rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]
              have := s.regs.r13.toBitVec.isLt
              omega
            · first | rfl | exact hdf
          · have hm1 := sat_drop ((s.regs.r12.toBitVec ↦₆₄ᵣ as[g.q]) ∗ (as[g.q] ↦₆₄ᵣ* nws[g.q])) hm (by xent)
            rw [hrdx'] at hm1
            have hw := words32_region g.rt (u32s ds) (by
              simp only [u32s, List.length_map]; have := hfix.ok.nf; omega)
            have hm2 := sat_repl hm1 (by xent) hw
            simp only [u32s, List.length_map, K53.cells] at hm2
            rw [hrt2e] at hm2
            show m ⊨ _
            rw [hrt2e, ← room_join hrt hrt1e (n := 4 * ds.length) (by rw [hdsn]; simp only [round8]; omega)]
            simp only [Cx.cells]
            xsep hm2
          · show a.a.c.es.length - (g.q + 1) < a.a.c.es.length - g.q; omega
  case ht =>
    rename_i hz
    have hz' : s.regs.r13.toBitVec = 0#64 := by assumption
    have hqN : g.q = a.a.c.es.length := by
      have : s.regs.r13.toBitVec.toNat = 0 := by rw [hz']; rfl
      omega
    xend
    have hd' : NDone T.I a.a.c.mode a.fe a.a.c.p a.a.c.formerTys a.a.M a.a.tele a.a.leaf a.a.c.fvs a.a.i a.a.c.es
        a.σ a.a.c.es.length g.σ := hqN ▸ hdone
    have hqa : as.drop g.q = [] := List.drop_eq_nil_of_le (by rw [hfix.tlen]; omega)
    have hqn : nws.drop g.q = [] := List.drop_eq_nil_of_le (by rw [hfix.nfs.1]; omega)
    rw [hqa, hqn, pointsToWords64RO_nil] at hm
    have hm1 := sat_drop (a.a.c.cx ↦₆₄ᵣ* a.a.c.cw) hm (by simp only [nfsOpenRO]; xent)
    refine ConLecheX86.F2.Prove.F11.ibEC.out_ret T () g.σ g.x g.φ g.rt ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
      ⟨ConLecheX86.F2.Prove.F11.G4T.FieldsAgree.NDone.last hd', trivial, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩ henv ?_
    · rw [htsp]; bv_omega
    · have h56 : a.lo.toNat + 56 ≤ (s.regs.rsp.toBitVec + 56#64).toNat := by rw [← htsp]; omega
      rw [htsp, frame7 h56]
      have e0 : s.regs.rsp.toBitVec + 56#64 - 56#64 = s.regs.rsp.toBitVec := by bv_omega
      have e1 : s.regs.rsp.toBitVec + 56#64 - 48#64 = s.regs.rsp.toBitVec + 8#64 := by bv_omega
      have e2 : s.regs.rsp.toBitVec + 56#64 - 40#64 = s.regs.rsp.toBitVec + 16#64 := by bv_omega
      have e3 : s.regs.rsp.toBitVec + 56#64 - 32#64 = s.regs.rsp.toBitVec + 24#64 := by bv_omega
      have e4 : s.regs.rsp.toBitVec + 56#64 - 24#64 = s.regs.rsp.toBitVec + 32#64 := by bv_omega
      have e5 : s.regs.rsp.toBitVec + 56#64 - 16#64 = s.regs.rsp.toBitVec + 40#64 := by bv_omega
      have e6 : s.regs.rsp.toBitVec + 56#64 - 8#64 = s.regs.rsp.toBitVec + 48#64 := by bv_omega
      rw [e0, e1, e2, e3, e4, e5, e6]
      simp only [naSig]
      xsep hm1

theorem naE_meets_code {k : Nat} (hk : XInfixAt naCode k) (nd nd1 nd2 : Nat) (hnd1 : 64 + nd1 ≤ nd)
    (hnd2 : 64 + nd2 ≤ nd)
    (hpd : (piDomsEC T nd1).Meets 0 (Kraken.Labels.label! "ib_target_pi_doms_with"))
    (hk53 : (ConLecheX86.F2.Prove.F11.G4T.K53.k53EC T nd2).Meets 0 (Kraken.Labels.label! "ib_target_k53")) :
    (nodesAgreeEC T nd).Meets 0 (Kraken.Labels.label! "ib_class_nodes_agree") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (ncutsE T nd x R ra t).runs_label
    (fun | .entry => nrE_entry T hk nd (by omega) x R ra t
         | .loop as nws pk g => nrE_loop T hk nd nd1 nd2 hnd1 hnd2 hpd hk53 x R ra t as nws pk g)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

end NodesE

open ConLecheX86.F2.Prove.F11.G4T.Code.IbClassFieldsAgree in
theorem ib_class_nodes_agree_meetsE [XHost] {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_class_fields_agree k) (nd nd1 nd2 : Nat)
    (hnd1 : 64 + nd1 ≤ nd) (hnd2 : 64 + nd2 ≤ nd)
    (hpd : (ConLecheX86.F2.Prove.F11.G4T.ACallees.piDomsEC T nd1).Meets 0 (Kraken.Labels.label! "ib_target_pi_doms_with"))
    (hk53 : (ConLecheX86.F2.Prove.F11.G4T.K53.k53EC T nd2).Meets 0 (Kraken.Labels.label! "ib_target_k53")) :
    (nodesAgreeEC T nd).Meets 0 (Kraken.Labels.label! "ib_class_nodes_agree") :=
  NodesE.naE_meets_code T (XInfixAt.append_right (a := faCode) (code_split ▸ code_eq_text ▸ hk)) nd nd1 nd2
    hnd1 hnd2 hpd hk53

end ConLecheX86.F2.Prove.F11.G4T.FieldsAgree
