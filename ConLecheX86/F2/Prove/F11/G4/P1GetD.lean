import ConLecheX86.Prove.F11.G4.P1Lists
import ConLecheX86.F2.Prove.F11.G4.PiecesCode
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F7.KArm
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F9 (pointsToWords32RO words32RO_splitB)

namespace ConLecheX86.F2.Prove.F11.G4.P1
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P1

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.G4.PiecesCode (code code_eq_text)

variable [XHost] (T : TierI)

inductive CutD | entry

def cutsD (nb : Nat) (a : IArgs T GetDA) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts CutD where
  lab | .entry => "ib_gen_get_d"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (getDC T nb).args a s ∧ (getDC T nb).acc a s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((getDC T nb).pre a t.noMem ∗ R))
  meas
    | .entry => fun _ => 0

theorem getD_entry {k : Nat} (hk : XInfixAt code k) (nb : Nat)
    (hbv : (mkBVarK T nb).Meets 0 (Kraken.Labels.label! "st_mk_bvar"))
    (a : IArgs T GetDA) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cutsD T nb a R ra t).Region ((getDC T nb).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨h14, h15, ⟨hdi, hsi, hdx, hlive⟩, hrep, hφ, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hka, hra, -, harea⟩ := id hacc
  have hneed' : a.lo.toNat + (nb + 16) ≤ s.regs.rsp.toBitVec.toNat := hneed
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 16) (by omega)
  have hr8 : RdOK s.regs.rsp.toBitVec 8 := RdOK.within hsr (by
    rw [show s.regs.rsp.toBitVec - (s.regs.rsp.toBitVec - 16#64) = 16#64 by bv_omega]; decide)
  have hfacts : (∀ x ∈ a.a.xs, x < 2 ^ 32) ∧ RdOK a.a.L (4 * a.a.xs.length) := by
    simp only [getDC, getDSig] at hmem
    delta ibC MachineData.noMem at hmem
    dsimp only at hmem
    rw [hsRO_eq] at hmem
    simp only [sepConj_assoc, sepConj_pure_left_comm] at hmem
    exact (sat_pure_sepConj.1 hmem).1
  have hE : HsRO a.a.L a.a.xs = (a.a.L ↦₃₂ᵣ* u32l a.a.xs) := by
    rw [hsRO_eq, pure_sepConj_of_true hfacts]
  generalize hO : (getDC T nb).Outcome 0 a R ra t = O
  simp only [getDC, getDSig]
  delta ibC MachineData.noMem
  dsimp only
  rw [hE, ← hdi]
  xrun hk
  case h.hf =>
    rename_i hult
    have hiN : a.a.i < a.a.xs.length := by
      simp only [BitVec.ult, decide_eq_true_eq] at hult; omega
    have hsl : s.regs.rdx.toBitVec.toNat < (u32l a.a.xs).length := by simp only [u32l, List.length_map]; omega
    rw [words32RO_splitB _ _ _ hsl]
    have hrd : RdOK s.regs.rdi.toBitVec (4 * a.a.xs.length) := hdi ▸ hfacts.2
    xrun hk
    xend
    rw [← hO]
    rw [← words32RO_splitB _ _ _ hsl, hdi, ← hE, hsp] at hm
    have hb : a.a.xs[a.a.i] < 2 ^ 32 := hfacts.1 _ (List.getElem_mem hiN)
    have hv : ((u32l a.a.xs).getD s.regs.rdx.toBitVec.toNat 0#32) = BitVec.ofNat 32 a.a.xs[a.a.i] := by
      simp only [u32l, hdx, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hiN,
        Option.map_some, Option.getD_some]
    refine ConLecheX86.F2.Prove.F11.ibC.out_ret T a.a.xs[a.a.i] a.σ a.x a.φ a.rt ?_ hdf hsaved hkept
      ⟨?_, ⟨?_, hlive _ (List.getElem_mem hiN)⟩, hrep, ConLecheX86.F2.Prove.F11.IGeom.refl T _, hka, ⟨fun _ _ h => h, Nat.le_refl _, rfl⟩,
        Nat.le_refl _, fun _ _ _ => rfl, Nat.le_refl _, hroom⟩ ?_
    · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64
      rw [hsp]
    · simp only [exprGetDF2, List.getElem?_eq_getElem hiN]
      rfl
    · show (BitVec.setWidth 64 ((u32l a.a.xs).getD s.regs.rdx.toBitVec.toNat 0#32)).toNat = _
      rw [hv, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]
      exact Nat.mod_eq_of_lt (Nat.lt_trans hb (by decide))
    · simp only [getDSig, Nat.sub_self, memRegion_zero, emp_sepConj]
      exact Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion _ _)) hm
  case ht.h.h =>
    rename_i hge _
    have hge' : a.a.xs.length ≤ a.a.i := by
      simp only [BitVec.ult, decide_eq_false_iff_not] at hge; omega
    have hsub : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have hsplit : memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) =
        memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
          memRegion a.lo ((s.regs.rsp.toBitVec - 8#64).toNat - a.lo.toNat) := by
      rw [memRegion_split_below (n := 8) (by omega), hsub]
    have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64 - 8#64) := by
      have := harea.below (n := 16) (by omega)
      rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 16 = s.regs.rsp.toBitVec - 8#64 - 8#64 by bv_omega] at this
    rw [← hsp, hsplit]
    xcallK hbv with (ConLecheX86.F2.Prove.F11.IArgs.k T a (⟨0⟩ : N1)) (frame := F1)
    case hmem =>
      delta ConLecheX86.F2.Prove.F7.KAt
      dsimp only [ConLecheX86.F2.Prove.F11.IArgs.k]
      xent
    case h14 => exact h14
    case h15 => exact h15
    case hregs => rfl
    case hrep => exact hrep
    case hn => exact hφ
    case htop => exact hφ
    case hlo => exact hlim
    case hneed => show a.lo.toNat + nb + 8 ≤ (s.regs.rsp.toBitVec - 8#64).toNat; omega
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
      · rw [← sepConj_assoc, ← sepConj_assoc] at hm'
        exact any_frame hm'
    case hret =>
      intro s1 v σ1 x1 φ1 hM1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      delta ConLecheX86.F2.Prove.F7.KAt
      dsimp only [ConLecheX86.F2.Prove.F11.IArgs.k]
      xrun hk
      xend
      rw [← hO]
      have hm' := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
        (sepConj_mono_left (pointsTo64_memRegion _ _))))) hm
      refine ConLecheX86.F2.Prove.F11.ibC.out_ret T v σ1 x1 φ1 a.rt ?_ (by first | rfl | exact hdf) hsaved hkept
        ⟨?_, hres1, hrep1, ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo1, ConLecheX86.F2.Prove.F7.KAcc.of_geom hka hgeo1, hext1, hφ1, hext1_pk, Nat.le_refl _, hroom⟩ ?_
      · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64
        rw [hsp]
      · simp only [exprGetDF2, List.getElem?_eq_none hge']
        exact hM1
      · simp only [getDSig, Nat.sub_self, memRegion_zero, emp_sepConj]
        rw [← hsp, hsplit, hE, ← hdi]
        xsep hm'

theorem getD_meets_code {k : Nat} (hk : XInfixAt code k) (nb : Nat)
    (hbv : (mkBVarK T nb).Meets 0 (Kraken.Labels.label! "st_mk_bvar")) :
    (getDC T nb).Meets 0 (Kraken.Labels.label! "ib_gen_get_d") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cutsD T nb x R ra t).runs_label (fun | .entry => getD_entry T hk nb hbv x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

theorem ib_gen_get_d_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_class_gen_pieces k) (nb : Nat)
    (hbv : (mkBVarK T nb).Meets 0 (Kraken.Labels.label! "st_mk_bvar")) :
    (getDC T nb).Meets 0 (Kraken.Labels.label! "ib_gen_get_d") :=
  getD_meets_code T (code_eq_text ▸ hk) nb hbv

end ConLecheX86.F2.Prove.F11.G4.P1
