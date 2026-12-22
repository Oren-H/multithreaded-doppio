import ConLecheX86Text.Version9
import ConLecheX86.Prove.F5.MkAppNC
import ConLecheX86.Prove.Store.AccGrow
import AsmRead
import ConLecheX86.Prove.View.RBitsIntern
import ConLecheX86.Prove.F7.WhnfCoreBase
import ConLecheX86.Compose.Bridge.Room
import X86WP.Heap.LendContract
import ConLecheX86.M3a.RedLink
import ConLecheX86.Prove.F7.UnfoldDefC
import ConLecheX86.Prove.F11.G4.Calls
import ConLecheX86.Prove.F11.RfvPolicy
import ConLecheX86.Compose.Bridge.MentAnyI
import ConLecheX86.F2.Prove.F5.MkAppNKUnfold
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.RfvPolicy
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F5c.ConstAtC
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.UnfoldDefC
import ConLecheX86.F2.Prove.F7.Whnf
import ConLecheX86.F2.Prove.F7.WhnfCoreBase
import ConLecheX86.F2.Prove.F7.WhnfCoreCode
import ConLecheX86.F2.Prove.F7.WhnfCoreModel
import ConLecheX86.F2.Prove.F7.WhnfModel
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Kept.XGet
import ConLecheX86.F2.Prove.Nat.NatNode
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.PinsC16.ReadSpec
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.Insert
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.Store.StoreTables
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.Store.MkApp2C
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Compose.Bridge (withArea meets_area)

namespace ConLecheX86.F2.Prove.F5.MkAppNK
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F5 ConLecheX86.Prove.F5.MkAppNK

open ConLecheX86.F2.Prove.F5.MkAppN (Args mkAppNC cellAt)
open ConLecheX86.F2.Prove.F11 (TierI)
open ConLecheX86.Prove.F11 (HsRO)
open ConLecheX86.Prove.F11.G4 (AnA)
open ConLecheX86.Prove.F11.Leaf (u32s)

local notation:70 a " ↦w* " l => ConLecheX86.Prove.Store.pointsToWords32 a l

section G4

variable [XHost]

/-- The native's ghost at a call of group 4's form. -/
def argsG (T : TierI) (y : KArgs T.V AnA) : Args T.V.T :=
  ⟨y.σ.store, y.x.img, y.x.tv, u32s y.a.cs⟩

/-- What the native does not touch: the environment's cells, the H area, the kept tables, the knot's words. -/
def frameG (T : TierI) (y : KArgs T.V AnA) : SepProp :=
  T.V.envCells y.S y.B y.x.env ∗ ((y.S + 8192#64) ↦w* y.x.hs) ∗ T.V.keptCells y.S y.B y.x.kept ∗
    KnotWords y.S y.lim y.φ y.e

/-- The native with the stack area (no lend: its cells are read-only on both sides). -/
abbrev natG (T : TierI) (dg : Nat) : Contract (Args T.V.T × BitVec 64) := withArea (mkAppNC T.V.T) (dg + 32)

/-- The knot's memory, `HsRO` opened, is the native's plus the frame. -/
theorem preG_eq (T : TierI) (dg : Nat) (y : KArgs T.V AnA) (t : MachineData)
    (h14 : t.regs.r14.toBitVec = y.S) (h15 : t.regs.r15.toBitVec = y.B) (hsi : t.regs.rsi.toBitVec = y.a.base)
    (hdx : t.regs.rdx.toBitVec.toNat = y.a.i) :
    (KCells T.V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ y.e ∗
        ((y.a.base + BitVec.ofNat 64 (4 * y.a.i)) ↦₃₂ᵣ* u32s y.a.cs) ∗
        memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)) =
      ((natG T dg).pre (argsG T y, y.lo) t ∗ frameG T y) := by
  simp only [natG, withArea, mkAppNC, argsG, frameG, ConLecheX86.F2.Prove.F7.KCells, cellAt, cellAt_eq hsi hdx, h14, h15]
  simp only [sepConj_assoc]
  ac_nf

omit [XHost] in
theorem postG_eq (T : TierI) (y : KArgs T.V AnA) (t : MachineData) (img' : StoreImg2)
    (h14 : t.regs.r14.toBitVec = y.S) (h15 : t.regs.r15.toBitVec = y.B) (hsi : t.regs.rsi.toBitVec = y.a.base)
    (hdx : t.regs.rdx.toBitVec.toNat = y.a.i) :
    (((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ T.V.T.cells t.regs.r14.toBitVec y.x.tv ∗
        (cellAt t ↦₃₂ᵣ* u32s y.a.cs)) ∗ memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗
      frameG T y) =
    (KCells T.V y.S y.B (imgOf T.V y.x img') ∗ KnotWords y.S y.lim y.φ y.e ∗
      ((y.a.base + BitVec.ofNat 64 (4 * y.a.i)) ↦₃₂ᵣ* u32s y.a.cs) ∗
      memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)) := by
  simp only [frameG, ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.F2.Prove.F5.MkAppNK.imgOf, cellAt, cellAt_eq hsi hdx, h14, h15]
  simp only [sepConj_assoc]
  ac_nf

/-- **`mk_app_n` meets group 4's knot form** `G4.mkAppNK T nd` at every tier `T` wherever the native meets
`mkAppNC T.V.T` with reservation `dg + 32 ≤ nd`. -/
theorem mkAppNK_g4_of_meets {T : TierI} {nd dg : Nat} (hroom : dg + 32 ≤ nd)
    (hc : (mkAppNC T.V.T).Meets (dg + 32) (Kraken.Labels.label! "mk_app_n")) :
    (ConLecheX86.F2.Prove.F11.G4.mkAppNK T nd).Meets 0 (Kraken.Labels.label! "mk_app_n") := by
  have hstI : ∀ s, T.I.store s = s.store := T.store_eq
  have hssI : ∀ s st, T.I.setStore s st = { s with store := st } := T.setStore_eq
  refine Contract.Meets.refine (meets_area hc) ?_
  intro y t m R hargs hacc hm
  obtain ⟨h14, h15, ⟨hdi, hsi, hdx, hcx, hlf, hla⟩, hrep, _, _, _, hneed⟩ := hargs
  obtain ⟨hka, _, harea⟩ := hacc
  have hlt : ∀ a ∈ y.a.cs, a < 2 ^ 32 := fun a ha => ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep.1.wf2 (hla a ha)
  have hmap : (u32s y.a.cs).map BitVec.toNat = y.a.cs := map_ofNat_toNat hlt
  obtain ⟨vs, hvs, hrd⟩ := ConLecheX86.Compose.Bridge.MentAnyI.hsRO_facts
    (P := (ConLecheX86.F2.Prove.F11.G4.mkAppNK T nd).pre y t.noMem)
    (L := y.a.base + BitVec.ofNat 64 (4 * y.a.i)) (hs := y.a.cs)
    (Q := KCells T.V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ y.e ∗
      memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat))
    (by
      simp only [ConLecheX86.F2.Prove.F11.G4.mkAppNK, ConLecheX86.F2.Prove.F7.rmC]
      exact X86WP.Heap.Entails.of_eq (by ac_rfl)) hm
  have hlen : vs.length = y.a.cs.length := by rw [← hvs, List.length_map]
  rw [hlen] at hrd
  refine ⟨(argsG T y, y.lo), frameG T y, ?_, ?_, ?_, ?_, fun _ _ => trivial, fun _ _ h => h⟩
  ·
    refine entails_trans ?_ (Entails.of_eq (preG_eq T dg y t.noMem h14 h15 hsi hdx))
    simp only [ConLecheX86.F2.Prove.F11.G4.mkAppNK, ConLecheX86.F2.Prove.F7.rmC]
    exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
      (ConLecheX86.Compose.Bridge.MentAnyI.hsRO_elim _ _)))
  ·
    refine ⟨⟨hrep.1, hrep.2.1, ?_, ?_, ?_⟩, by simp only at hneed ⊢; omega⟩
    · show (y.σ.store.decodeE t.regs.rdi.toBitVec.toNat).isSome
      rw [hdi]; exact decode_of_live hrep.1.wf hlf
    · intro c hc
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc
      show (y.σ.store.decodeE (BitVec.ofNat 32 a).toNat).isSome
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hlt a ha)]
      exact decode_of_live hrep.1.wf (hla a ha)
    · show (u32s y.a.cs).length = t.regs.rcx.toBitVec.toNat - t.regs.rdx.toBitVec.toNat
      rw [List.length_map]; exact hcx
  ·
    refine ⟨⟨?_, ?_, ?_⟩, harea⟩
    · show StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec y.x.img
      rw [h14, h15]; exact hka.1
    · show T.V.T.acc t.regs.r14.toBitVec y.x.tv
      rw [h14]; exact hka.2.1
    · show RdOK (t.regs.rsi.toBitVec + t.regs.rdx.toBitVec * 4#64) (4 * (u32s y.a.cs).length)
      rw [cellAt_eq hsi hdx, List.length_map]
      exact hrd
  ·
    intro s
    simp only [withArea, mkAppNC, argsG]
    simp only [sepExists_sepConj]
    refine sepExists_elim fun st' => sepExists_elim fun img' => sepExists_elim fun vi' => ?_
    simp only [sepConj_assoc]
    refine pure_elim fun ⟨hW, hok', hT', _, hstep, hext, hlive, hvi⟩ => ?_
    subst hvi
    have hrun := ConLecheX86.F2.Prove.F11.Replace.RfvAux.mkAppN_run'F2 T.I hstI hssI y.a.cs y.a.f y.σ
      s.regs.rax.toBitVec.toNat st' (by rw [← hdi, ← hmap]; exact hW)
    have hkrep : KRep T.V y.fe (imgOf T.V y.x img') { y.σ with store := st' } :=
      ⟨hok', hT', T.V.env_step hrep.2.2.1 hrep.1 hext hstep, T.V.h_step hrep.2.2.2.1 hext,
        (by first
          | exact T.V.kept_step hrep.2.2.2.2 hrep.1 hext hstep
          | exact T.V.kept_step hrep.2.2.2.2 hext hstep)⟩
    have hgeom : KGeom T.V y.x (imgOf T.V y.x img') :=
      ⟨⟨hstep.1.len, hstep.1.top, hstep.1.tabs⟩, T.V.tGeom_refl _, rfl, rfl, T.V.keptGeom_refl _⟩
    refine Entails.sepExists_right s.regs.rax.toBitVec.toNat (Entails.sepExists_right { y.σ with store := st' }
      (Entails.sepExists_right (imgOf T.V y.x img') (Entails.sepExists_right y.φ ?_)))
    have hm2 := postG_eq T y t.noMem img' h14 h15 hsi hdx
    simp only [cellAt, sepConj_assoc] at hm2
    rw [hm2]
    refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
      (ConLecheX86.Compose.Bridge.MentAnyI.hsRO_intro hlt hrd)))) ?_
    exact pure_intro ⟨hrun, ⟨rfl, hlive⟩, hkrep, hgeom, hext, Nat.le_refl _,
      ConLecheX86.F2.Prove.F7.KPadsKept.of_old hrep.1.top hstep.1.old⟩

end G4

end ConLecheX86.F2.Prove.F5.MkAppNK
