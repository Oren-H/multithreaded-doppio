import ConLecheX86.Prove.F11.G4.P1Lists
import ConLecheX86.F2.Prove.F11.G4.PiecesCode
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.KArm
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.P1
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P1

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.G4.PiecesCode (code code_eq_text)

theorem any_absorb' {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm; exact any_frame hm

theorem decodeL_lt32 {st : Store} {u : Handle} (hwf : st.WF) (h : (st.decodeL u).isSome) :
    u < 2 ^ 32 := by
  rcases hn : st.node? u with _ | v
  · exfalso
    rw [ConLecheX86.Model.Store.decodeL] at h
    simp [ConLecheX86.Model.Store.viewL?, hn] at h
  · exact (handle_bounds hwf hn).2

variable [XHost] (T : TierI)

inductive CutS | entry

def cutsS (nm : Nat) (a : IArgs T GA) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts CutS where
  lab | .entry => "ib_gen_slot_var"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (slotVarC T nm).args a s ∧ (slotVarC T nm).acc a s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((slotVarC T nm).pre a t.noMem ∗ R))
  meas
    | .entry => fun _ => 0

theorem slot_entry {k : Nat} (hk : XInfixAt code k) (nm : Nat)
    (hlz : (ConLecheX86.F2.Prove.F11.G4.mkLZeroK T nm).Meets 0 (Kraken.Labels.label! "st_mk_lzero"))
    (hso : (ConLecheX86.F2.Prove.F11.G4.mkSortK T nm).Meets 0 (Kraken.Labels.label! "st_mk_sort"))
    (hfv : (mkFVarK T.V nm).Meets 0 (Kraken.Labels.label! "st_mk_fvar"))
    (a : IArgs T GA) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cutsS T nm a R ra t).Region ((slotVarC T nm).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨h14, h15, ⟨hdi, hsi, hn32⟩, hrep, hφ, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hka, hra, -, harea⟩ := id hacc
  have hneed' : a.lo.toNat + (nm + 16) ≤ s.regs.rsp.toBitVec.toNat := hneed
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 16) (by omega)
  have hf : GOK a.a.g a.a.q.gw ∧ RdOK a.a.G 64 ∧ a.a.q.rd.slots = a.a.g.slots ∧ ConLecheX86.Prove.F11.G4T.MinorSlot.RdFits a.a.q.rd a.a.q.Ps ∧
      RdOK (gRD a.a.q.gw) 24 ∧ RdOK a.a.q.SA (24 * a.a.q.rd.slots.length) := by
    simp only [slotVarC, slotVarSig, GRO, GROw] at hmem
    delta ibC MachineData.noMem at hmem
    dsimp only at hmem
    simp only [sepConj_assoc, sepConj_pure_left_comm] at hmem
    exact (sat_pure_sepConj.1 hmem).1
  obtain ⟨w0, ws, hgw⟩ : ∃ w0 ws, a.a.q.gw = w0 :: ws := by
    have := hf.1.len
    cases h : a.a.q.gw with
    | nil => rw [h] at this; simp at this
    | cons w0 ws => exact ⟨w0, ws, rfl⟩
  have hnp : (BitVec.setWidth 32 w0).toNat = a.a.g.nP := by
    have := hf.1.np; simp only [lo32, hgw, List.getD_cons_zero] at this; exact this
  have hrdG : RdOK s.regs.rdi.toBitVec 64 := hdi ▸ hf.2.1
  have hsub : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hsplit : memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) =
      memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion a.lo ((s.regs.rsp.toBitVec - 8#64).toNat - a.lo.toNat) := by
    rw [memRegion_split_below (n := 8) (by omega), hsub]
  have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64 - 8#64) := by
    have := harea.below (n := 16) (by omega)
    rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 16 = s.regs.rsp.toBitVec - 8#64 - 8#64 by bv_omega] at this
  have hr8 : RdOK s.regs.rsp.toBitVec 8 := RdOK.within hsr (by
    rw [show s.regs.rsp.toBitVec - (s.regs.rsp.toBitVec - 16#64) = 16#64 by bv_omega]; decide)
  generalize hO : (slotVarC T nm).Outcome 0 a R ra t = O
  simp only [slotVarC, slotVarSig, GRO, GROw]
  delta ibC MachineData.noMem
  dsimp only
  rw [pure_sepConj_of_true hf, hgw, pointsToWords64RO_cons, ← hdi, ← hsp, hsplit]
  xrun hk
  xcallK hlz with (ConLecheX86.F2.Prove.F11.IArgs.k T a ()) (frame := F1)
  case hmem => delta ConLecheX86.F2.Prove.F7.KAt; dsimp only [ConLecheX86.F2.Prove.F11.IArgs.k]; xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs => trivial
  case hrep => exact hrep
  case hn => exact hφ
  case htop => exact hφ
  case hlo => exact hlim
  case hneed => show a.lo.toNat + nm + 8 ≤ (s.regs.rsp.toBitVec - 8#64).toNat; omega
  case hacc => exact hka
  case hxacc => trivial
  case harea => exact harea'
  case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; omega
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl ?_)
    rw [← hO]
    refine ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_
    · rw [F7.callEntry_r14]; exact hsaved.2.2.2.2.1
    · rw [F7.callEntry_r15]; exact hsaved.2.2.2.2.2
    · repeat (first | exact hm' | apply any_absorb')
  case hret =>
    intro s1 u σ1 x1 φ1 hM1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    delta ConLecheX86.F2.Prove.F7.KAt
    dsimp only [ConLecheX86.F2.Prove.F11.IArgs.k]
    xrun hk
    have hφ1' : φ1 ≤ a.φ := hφ1
    have hu32 : u < 2 ^ 32 := decodeL_lt32 hrep1.1.wf hres1.2
    have hka1 : KAcc T.V a.S a.B x1 := ConLecheX86.F2.Prove.F7.KAcc.of_geom hka hgeo1
    xcallK hso with (⟨a.S, a.B, a.fe, x1, σ1, φ1, false, a.lo, a.lim, ⟨u⟩⟩ : KArgs T.V G4.U1) (frame := F2)
    case hmem => delta ConLecheX86.F2.Prove.F7.KAt; dsimp only; xent
    case h14 => exact h14
    case h15 => exact h15
    case hregs =>
      refine ⟨?_, hres1.2⟩
      have hr1 : s1.regs.rax.toBitVec.toNat = u := hres1.1
      show (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat = u
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hr1, Nat.mod_eq_of_lt hu32]
      exact Nat.mod_eq_of_lt (Nat.lt_trans hu32 (by decide))
    case hrep => exact hrep1
    case hn => exact Nat.le_trans hφ1' hφ
    case htop => exact Nat.le_trans hφ1' hφ
    case hlo => exact hlim
    case hneed => show a.lo.toNat + nm + 8 ≤ (s.regs.rsp.toBitVec - 8#64).toNat; omega
    case hacc => exact hka1
    case hxacc => trivial
    case harea => exact harea'
    case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; omega
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl ?_)
      rw [← hO]
      refine ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_
      · rw [F7.callEntry_r14]; exact hsaved.2.2.2.2.1
      · rw [F7.callEntry_r15]; exact hsaved.2.2.2.2.2
      · repeat (first | exact hm' | apply any_absorb')
    case hret =>
      intro s2 z σ2 x2 φ2 hM2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
      delta ConLecheX86.F2.Prove.F7.KAt
      dsimp only
      xrun hk
      have hz32 : z < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep2.1.wf2 hres2.2
      have hka2 : KAcc T.V a.S a.B x2 := ConLecheX86.F2.Prove.F7.KAcc.of_geom hka1 hgeo2
      have hφ2' : φ2 ≤ a.φ := Nat.le_trans hφ2 hφ1'
      xcallK hfv with (⟨a.S, a.B, a.fe, x2, σ2, φ2, false, a.lo, a.lim, ⟨a.a.g.nP + a.a.n, z⟩⟩ : KArgs T.V NH)
        (frame := F3)
      case hmem => delta ConLecheX86.F2.Prove.F7.KAt; dsimp only; xent
      case h14 => exact h14
      case h15 => exact h15
      case hregs =>
        refine ⟨?_, ?_, hres2.2⟩
        · show (s.regs.rsi.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 w0)).toNat = _
          have hnp' : w0.toNat % 2 ^ 32 = a.a.g.nP := by rw [← BitVec.toNat_setWidth]; exact hnp
          simp only [BitVec.toNat_add, BitVec.toNat_setWidth, hsi]
          omega
        · have hr2 : s2.regs.rax.toBitVec.toNat = z := hres2.1
          show (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec)).toNat = z
          rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hr2, Nat.mod_eq_of_lt hz32]
          exact Nat.mod_eq_of_lt (Nat.lt_trans hz32 (by decide))
      case hrep => exact hrep2
      case hn => exact Nat.le_trans hφ2' hφ
      case htop => exact Nat.le_trans hφ2' hφ
      case hlo => exact hlim
      case hneed => show a.lo.toNat + nm + 8 ≤ (s.regs.rsp.toBitVec - 8#64).toNat; omega
      case hacc => exact hka2
      case hxacc => trivial
      case harea => exact harea'
      case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; omega
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        refine Runs.done (Or.inl ?_)
        rw [← hO]
        refine ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_
        · rw [F7.callEntry_r14]; exact hsaved.2.2.2.2.1
        · rw [F7.callEntry_r15]; exact hsaved.2.2.2.2.2
        · repeat (first | exact hm' | apply any_absorb')
      case hret =>
        intro s3 v σ3 x3 φ3 hM3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
        delta ConLecheX86.F2.Prove.F7.KAt
        dsimp only
        xrun hk
        xend
        rw [← hO]
        have hφ3' : φ3 ≤ a.φ := Nat.le_trans hφ3 hφ2'
        have hgeo : KGeom T.V a.x x3 := (hgeo1.trans hgeo2).trans hgeo3
        have hm' := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
          (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (pointsTo64_memRegion _ _)))))) hm
        have h1 : @zeroLevelF2 RState T.I a.σ = .ok (u, σ1) := hM1
        have h2 : @internEF2 RState T.I (.sort u) σ1 = .ok (z, σ2) := hM2
        have h3 : @internEF2 RState T.I (.fvar (a.a.g.nP + a.a.n) z) σ2 = .ok (v, σ3) := by
          rw [tier_internE T]; exact hM3
        refine ConLecheX86.F2.Prove.F11.ibC.out_ret T v σ3 x3 φ3 a.rt ?_ (by first | rfl | exact hdf) hsaved hkept
          ⟨?_, hres3, hrep3, ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo, ConLecheX86.F2.Prove.F7.KAcc.of_geom hka hgeo, (hext1.trans hext2).trans hext3, hφ3', (ConLecheX86.F2.Prove.F7.KPadsKept.trans (hext1.trans hext2) hext3 (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk) hext3_pk),
            Nat.le_refl _, hroom⟩ ?_
        · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64
          rw [hsp]
        · simp only [ClassGen.slotVarF2, bind, StateT.bind, Except.bind, h1, h2, h3]
        · simp only [slotVarSig, GRO, GROw, Nat.sub_self, memRegion_zero, emp_sepConj]
          rw [pure_sepConj_of_true hf, hgw, pointsToWords64RO_cons, ← hdi, ← hsp, hsplit]
          xsep hm'

theorem slotVar_meets_code {k : Nat} (hk : XInfixAt code k) (nm : Nat)
    (hlz : (ConLecheX86.F2.Prove.F11.G4.mkLZeroK T nm).Meets 0 (Kraken.Labels.label! "st_mk_lzero"))
    (hso : (ConLecheX86.F2.Prove.F11.G4.mkSortK T nm).Meets 0 (Kraken.Labels.label! "st_mk_sort"))
    (hfv : (mkFVarK T.V nm).Meets 0 (Kraken.Labels.label! "st_mk_fvar")) :
    (slotVarC T nm).Meets 0 (Kraken.Labels.label! "ib_gen_slot_var") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cutsS T nm x R ra t).runs_label (fun | .entry => slot_entry T hk nm hlz hso hfv x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

theorem ib_gen_slot_var_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_class_gen_pieces k)
    (nm : Nat)
    (hlz : (ConLecheX86.F2.Prove.F11.G4.mkLZeroK T nm).Meets 0 (Kraken.Labels.label! "st_mk_lzero"))
    (hso : (ConLecheX86.F2.Prove.F11.G4.mkSortK T nm).Meets 0 (Kraken.Labels.label! "st_mk_sort"))
    (hfv : (mkFVarK T.V nm).Meets 0 (Kraken.Labels.label! "st_mk_fvar")) :
    (slotVarC T nm).Meets 0 (Kraken.Labels.label! "ib_gen_slot_var") :=
  slotVar_meets_code T (code_eq_text ▸ hk) nm hlz hso hfv

end ConLecheX86.F2.Prove.F11.G4.P1
